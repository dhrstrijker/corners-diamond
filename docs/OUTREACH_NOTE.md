# Verification Note for Ben Green / Zach Hunter

**Recipients (verified from arXiv primary `.tex` sources):**
- **Zach Hunter:** `zach.hunter@math.ethz.ch` (ETH Zürich, `arXiv:2507.05231`)
- **Ben Green:** `ben.green@maths.ox.ac.uk` (University of Oxford, `arXiv:2102.11702`)

**Attachment:** `paper/main.pdf` (6-page standalone PDF)

**Subject:** Elementary √2-improvement for corner-free sets in [N]^2 (10-line proof + Lean 4)

---

Dear Prof. Green / Zach,

I am writing to ask if you might spare a few minutes to glance at a short, self-contained construction that improves the leading constant in the lower bound for corner-free subsets of $[N]^2$ from $2\sqrt{2\log_2(4/3)} \approx 1.8222$ to $2\sqrt{\log_2(4/3)} \approx 1.2885$ — an exact factor of $\sqrt{2}$ (matching the Euclidean-ball exponent that Zach recently obtained for the triangle removal lemma in arXiv:2507.05231, while avoiding the $2^D$ embedding loss noted in Section 4.1 of that paper).

The core argument takes about ten lines:

1. **Continuous version (Siegel + Voronoi):** Let $\Lambda \subset \mathbb{R}^D$ ($D \ge 2$) be a unimodular lattice with open Voronoi cell $V(\Lambda)$, and set $T_\Lambda = \{(u,v) \in V(\Lambda)^2 : u+v \in V(\Lambda)\}$. Since $\pi : \mathbb{R}^D \to \mathbb{T}_\Lambda = \mathbb{R}^D/\Lambda$ is injective on $V(\Lambda)$, any corner in $\pi^2(T_\Lambda)$ has lifts satisfying $u'+v = u+v'$ in $\mathbb{R}^D$, so $f(u,v) = \|u-v\|_2^2$ obeys the exact parallelogram gain $f(u',v) + f(u,v') - 2f(u,v) = 2\|\Delta\|_2^2 \ge 2\|\delta\|_{\mathbb{T}_\Lambda}^2$. By Siegel's mean value theorem applied to $\overline{B(u,\|u\|)} \cup \overline{B(v,\|v\|)} \cup \overline{B(u+v,\|u+v\|)}$ with $\omega_D r^D = 2/9$, there exists a covolume-$1$ lattice $\Lambda$ for which $T'_\Lambda = T_\Lambda \cap \{(u,v): \|u\|,\|v\|,\|u+v\| < r\}$ has volume $\ge \frac{4}{243} I_2(B_D) \gg D^{-1/2}(\sqrt{3}/2)^D$. Running the torus averaging argument with $(N-1)\omega_D R^D = \frac{1}{2}$ cancels $\omega_D$ identically in $4r^2/R^2 \le 4 N^{2/D}$, giving $r_\angle(N) \gg N^2 (\log_2 N)^{-1/4} 2^{-2\sqrt{\log_2(4/3)}\sqrt{\log_2 N}}$.
2. **Completely elementary version (no Siegel, no Voronoi cells):** Pick a prime $p \in (N, 2N]$, let $B = B_{\mathbb{Z}}(D, R) \subset \mathbb{Z}^D$ with $|B| \le \frac{2}{9}p$ and $2R < p$, and average over random nonzero linear maps $\phi_a : \mathbb{Z}^D \to \mathbb{Z}/p\mathbb{Z}$. Calling $u \in B$ *isolated* if no other $w \in B$ collides with $u$ under $\phi_a$, every triple $(u,v,u+v) \in B^3$ is isolated with probability $\ge 1 - 3|B|/p \ge 1/3$, and $\phi_a$ is injective on the isolated set by definition. Shifting into $[N]^2$ and taking the largest level set of the integer potential $\|u-v\|_2^2 \in \{0,\dots,4R^2\}$ yields a corner-free subset directly, giving $r_\angle(N) \ge \frac{1}{400000}\frac{N^2}{\log_2 N} 2^{-2\sqrt{\log_2(4/3)}\sqrt{\log_2 N}}$ (formalized end-to-end in Lean 4 + Mathlib with zero `sorry`, replayed through `leanchecker` on GitHub Actions CI).

Attached is a 6-page standalone PDF containing both proofs in full, and the Lean 4 verification repository (with passing `leanchecker` CI) is at:
https://github.com/dhrstrijker/corners-diamond (Zenodo DOI: https://doi.org/10.5281/zenodo.24733795)

**Transparency & trust boundary:** This preprint and repository were prepared with AI assistance, are not yet peer-reviewed, and are still undergoing my own final human verification. The main $[N]^2$ asymptotic and explicit theorems pinned in `lean/Statements.lean` are purely Lean 4 kernel-verified (`leanchecker`-replayed, zero `sorry`, standard axioms only — depending solely on the Lean 4 kernel, Mathlib, and the two-line `CornerFree` definition in `Defs.lean`), whereas the prose exposition in `paper/main.pdf` and literature audit remain subject to human review.

I would be very grateful if you could let me know whether you see any gap in the argument or whether this observation is already known in the literature.

*(P.S. A companion repository and Lean 4 formalization transferring the same Euclidean-ball mechanism to finite abelian groups — giving rate $2\sqrt{3} \approx 3.4641$ over $\mathbb{F}_2^n$ beyond FunSearch's $137^{1/4}$ and $r_\angle(\mathbb{Z}_m^n) \ge (\sqrt{3}/2)^n m^{2n-2}/(25500\,n^{5/2})$ — is available at https://github.com/dhrstrijker/finite-corners-diamond, Zenodo DOI: https://doi.org/10.5281/zenodo.24733799.)*

Best regards,
Dylan Strijker
