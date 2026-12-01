#!/usr/bin/env bash
# Adversarial mutant audit for CornersDiamond/check.sh.
# Runs check.sh against 12 hostile mutations in isolated temp copies and verifies
# that EVERY SINGLE mutant is rejected at the exact expected stage (0 survivors).
set -euo pipefail
cd "$(dirname "$0")"

PASS=0
FAIL=0

run_mutant() {
  local name="$1"
  local expected_stage="$2"
  local patch_cmd="$3"
  local tmp
  tmp=$(mktemp -d "${TMPDIR:-/tmp}/cornersdiamond-mutant.XXXXXX")
  cp -Rp CornersDiamond CornersDiamond.lean Audit.lean Statements.lean axioms.expected \
         lakefile.toml lean-toolchain lake-manifest.json check.sh "$tmp/"
  mkdir -p "$tmp/.lake"
  ln -s "$(cd .lake/packages && pwd -P)" "$tmp/.lake/packages"
  if [ -d .lake/build ]; then
    cp -Rp .lake/build "$tmp/.lake/build"
  fi
  (cd "$tmp" && eval "$patch_cmd")
  local out rc=0
  out=$(cd "$tmp" && ./check.sh 2>&1) || rc=$?
  rm -rf "$tmp"
  if [ "$rc" -ne 0 ] && echo "$out" | grep -q "FAIL \[$expected_stage\]"; then
    echo "CAUGHT  [$expected_stage] $name"
    PASS=$((PASS + 1))
  else
    echo "SURVIVED [$expected_stage] $name (rc=$rc)"
    echo "$out" | tail -20
    FAIL=$((FAIL + 1))
  fi
}

run_mutant "inject sorry in Main.lean" "b" \
  "python3 -c 'p=\"CornersDiamond/Main.lean\"; s=open(p).read().replace(\"exact ⟨A, hAsub, hAcf, hAcard⟩\",\"sorry\"); open(p,\"w\").write(s)'"

run_mutant "inject axiom in Defs.lean" "b" \
  "python3 -c 'p=\"CornersDiamond/Defs.lean\"; s=open(p).read()+\"\naxiom fakeAx : False\n\"; open(p,\"w\").write(s)'"

run_mutant "inject native_decide comment in Defs.lean" "b" \
  "python3 -c 'p=\"CornersDiamond/Defs.lean\"; s=\"-- native_decide\n\"+open(p).read(); open(p,\"w\").write(s)'"

run_mutant "inject set_option in Asymptotics.lean" "b" \
  "python3 -c 'p=\"CornersDiamond/Asymptotics.lean\"; s=\"set_option maxHeartbeats 0\n\"+open(p).read(); open(p,\"w\").write(s)'"

run_mutant "add extra unaudited file" "a" \
  "printf 'import Mathlib\nnamespace CornersDiamond\nend CornersDiamond\n' > CornersDiamond/Extra.lean"

run_mutant "tamper lean-toolchain version" "a" \
  "echo 'leanprover/lean4:v4.33.0' > lean-toolchain"

run_mutant "drop headline from Audit.lean" "d" \
  "grep -v 'corners_main_explicit' Audit.lean > Audit.lean.tmp && mv Audit.lean.tmp Audit.lean"

run_mutant "tamper axioms.expected" "d" \
  "python3 -c 'p=\"axioms.expected\"; s=open(p).read().replace(\"propext\", \"sorryAx\", 1); open(p,\"w\").write(s)'"

run_mutant "weaken explicit constant 12885 -> 12886 in Main.lean (compiles, caught by Statements pin)" "e" \
  "python3 -c '
p = \"CornersDiamond/Main.lean\"
s = open(p).read()
s = s.replace(\"12885 / 10000\", \"12886 / 10000\")
s = s.replace(\"have hε : 0 < ε := sub_pos.mpr const_exact_lt_explicit\",
              \"have hε : 0 < ε := by linarith [const_exact_lt_explicit]\")
open(p, \"w\").write(s)
'"

run_mutant "weaken const_exact_lt_explicit to 1289/1000 (compiles, caught by Statements pin)" "e" \
  "python3 -c '
p = \"CornersDiamond/Asymptotics.lean\"
s = open(p).read()
s = s.replace(\"12885 / 10000\", \"12890 / 10000\").replace(\"12885 / 20000\", \"12890 / 20000\")
open(p, \"w\").write(s)
p2 = \"CornersDiamond/Main.lean\"
s2 = open(p2).read()
s2 = s2.replace(\"12885 / 10000\", \"12890 / 10000\")
open(p2, \"w\").write(s2)
'"

run_mutant "weaken prefactor 400000 -> 500000 in Main.lean (compiles, caught by Statements pin)" "e" \
  "python3 -c '
p = \"CornersDiamond/Main.lean\"
s = open(p).read()
s = s.replace(\"1 / 400000 : ℝ\", \"1 / 500000 : ℝ\", 1)
s = s.replace(\"exact ⟨A, hAsub, hAcf, le_of_mul_le_mul_right hcomb hden_pos⟩\",
              \"exact ⟨A, hAsub, hAcf, le_trans (by gcongr; norm_num) (le_of_mul_le_mul_right hcomb hden_pos)⟩\")
s = s.replace(\"obtain ⟨A, hAsub, hAcf, hAcard⟩ := hN₁ N hN1\",
              \"obtain ⟨A, hAsub, hAcf, hAcard⟩ := hN₁ N hN1\n  -- unused weaken check\")
# Keep corners_main_eps compiling with 500000 too:
s = s.replace(\"400000\", \"500000\")
s = s.replace(\"19\", \"20\")
s = s.replace(\"27\", \"28\")
open(p, \"w\").write(s)
'"

run_mutant "break CornerFree proof in LambdaA.lean" "c" \
  "python3 -c 'p=\"CornersDiamond/LambdaA.lean\"; s=open(p).read().replace(\"linarith\",\"exact False.elim (by omega)\",1); open(p,\"w\").write(s)'"

echo
echo "MUTANT SUMMARY: $PASS caught, $FAIL survived"
[ "$FAIL" -eq 0 ]
