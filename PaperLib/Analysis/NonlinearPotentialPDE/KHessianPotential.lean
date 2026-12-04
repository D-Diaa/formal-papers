/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianPotential.Witnesses
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.NonlinearPotentialPDE.CollarBarrier
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianWolff
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianComparison
import PaperLib.Analysis.NonlinearPotentialPDE.TrudingerWangMeasure

/-!
# Nonlinear Potential Theory of $k$-Hessian Measures, Wolff Bounds, and Monotone Iteration

The unconditional (under standard Lean axioms) Trudinger–Wang $k$-Hessian Radon measure theorem
together with three
canonical proved megatheorems and their standard `@[megatheorem_corollary]` consequences for fully
nonlinear $k$-Hessian potential theory on uniformly $(k - 1)$-convex $C^2$ domains
$\Omega \subseteq \mathbb{R}^N$, re-exporting (under standard Lean axioms) calculus helpers,
base-case witnesses, and
hypothesis-sharpness counterexamples from
`PaperLib.Analysis.NonlinearPotentialPDE.KHessianPotential.Witnesses`:

1. **Under standard Lean axioms, calculus and witnesses**
   (`PaperLib.Analysis.NonlinearPotentialPDE.KHessianPotential.Witnesses`): middle-dimensional
   Wolff exponent identities ($N = 2k$), boundary collar continuity of `TauCeti.PDE.radialTorsion`,
   $L^1$-to-vague convergence for density measures, degree-$0$ and non-tautology witnesses,
   middle-dimensional ($N = 2, 4$) radial torsion witnesses, trivial-addition base cases,
   constant-sequence collar witnesses, and sharpness counterexamples for the Trudinger–Wang measure
   theorem and all three $k$-Hessian megatheorems.
2. **Proved Trudinger–Wang measure theorem (under standard Lean axioms) and three canonical proved
   `megatheorem`s**:
   * `TauCeti.PDE.trudingerWang_kHessianMeasure` (Trudinger–Wang 1997, 1999, 2002; proved
     unconditionally under standard Lean axioms via
     `PaperLib.Analysis.NonlinearPotentialPDE.TrudingerWangMeasure`): existence of a Radon
     $k$-Hessian measure operator on every uniformly $(k - 1)$-convex $C^2$ domain.
   * `TauCeti.PDE.labutin_phucVerbitsky_kHessianWolffBound` (`megatheorem`; Labutin 2002;
     Phuc–Verbitsky 2008): uniform truncated Wolff potential upper bound for $k$-Hessian Dirichlet
     solutions.
   * `TauCeti.PDE.phucVerbitsky_kHessianComparison` (`megatheorem`; Phuc–Verbitsky 2008, 2009):
     additive-measure Dirichlet existence and comparison $F_k[-w] = \mu + \nu$ with $w \ge u$.
   * `TauCeti.PDE.trudingerWang_boundaryCollarContinuity` (`megatheorem`; Trudinger–Wang 1997,
     1999): uniform boundary collar continuity for dominated monotone sequences of $k$-Hessian
     Dirichlet solutions.
3. **Canonical extractors and `@[megatheorem_corollary]` consequences**: proved in Lean with
   standard axioms, canonical
   Trudinger–Wang operator extractor (`TauCeti.PDE.trudingerWangMeasureOpOf`), together with
   `@[megatheorem_corollary]` consequences including the dimensional Wolff constant extractor,
   ambient-measure, `ENNReal`, subcritical ($2k \le N$), middle-dimensional ($N = 2k$), finiteness,
   and real-valued Wolff bounds, base existence, additive and density-increment comparison,
   monotone-limit Dirichlet solutions for `iSup` and `monotoneEnvelopeOn`, monotone Wolff-barrier
   iteration, and nonlinear fixed-point Dirichlet existence for
   $F_k[-u] = (\Phi(u_{\mathbb{R}})\,dx)|_\Omega + \mu$.

## Main declarations

* `TauCeti.PDE.trudingerWang_kHessianMeasure`,
  `TauCeti.PDE.labutin_phucVerbitsky_kHessianWolffBound`,
  `TauCeti.PDE.phucVerbitsky_kHessianComparison`,
  `TauCeti.PDE.trudingerWang_boundaryCollarContinuity`.
* `TauCeti.PDE.trudingerWangMeasureOpOf`,
  `TauCeti.PDE.isTrudingerWangMeasureOp_trudingerWangMeasureOpOf`,
  `TauCeti.PDE.labutinPhucVerbitskyConstOf`,
  `TauCeti.PDE.le_truncatedWolffPotential_restrict_of_labutinPhucVerbitsky`,
  `TauCeti.PDE.le_truncatedWolffPotential_of_labutinPhucVerbitsky`,
  `TauCeti.PDE.toENNReal_le_truncatedWolffPotential_of_labutinPhucVerbitsky`,
  `TauCeti.PDE.le_subcritical_truncatedWolffPotential_of_labutinPhucVerbitsky`,
  `TauCeti.PDE.le_middle_dim_truncatedWolffPotential_of_labutinPhucVerbitsky`,
  `TauCeti.PDE.lt_top_of_labutinPhucVerbitsky`,
  `TauCeti.PDE.toReal_le_truncatedWolffPotential_of_labutinPhucVerbitsky`,
  `TauCeti.PDE.exists_kHessianDirichletSol_of_phucVerbitsky`,
  `TauCeti.PDE.exists_ge_kHessianDirichletSol_add`,
  `TauCeti.PDE.exists_ge_kHessianDirichletSol_of_density_le`,
  `TauCeti.PDE.continuousNearBoundaryZero_iSup_of_trudingerWangCollar`,
  `TauCeti.PDE.isKHessianDirichletSol_iSup_of_trudingerWangCollar`,
  `TauCeti.PDE.isKHessianDirichletSol_monotoneEnvelopeOn_of_trudingerWangCollar`,
  `TauCeti.PDE.exists_monotone_barrier_seq_of_phucVerbitsky_labutin`,
  `TauCeti.PDE.exists_nonlinear_kHessianDirichletSol`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Proved Trudinger–Wang Measure Theorem and Three $k$-Hessian Megatheorems -/

section CoreTheorems

/-- **Trudinger–Wang $k$-Hessian Radon Measure Theorem (1997, 1999, 2002)** (proved
unconditionally under standard Lean axioms via
`PaperLib.Analysis.NonlinearPotentialPDE.TrudingerWangMeasure`):
on every bounded uniformly $(k - 1)$-convex $C^2$ domain $\Omega \subseteq \mathbb{R}^N$
($1 \le k \le N$), there exists a Radon $k$-Hessian measure operator $\mu_{\mathrm{op}}$ satisfying
`IsTrudingerWangMeasureOp k Ω μOp`.

Published proof: N. S. Trudinger & X.-J. Wang, Ann. Scuola Norm. Sup. Pisa 27 (1997), 565–579;
Amer. J. Math. 121 (1999), 139–152; Ann. of Math. 150 (1999), 579–604;
Calc. Var. PDE 15 (2002), 183–204. -/
theorem trudingerWang_kHessianMeasure
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) :
    ∃ μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N)),
      IsTrudingerWangMeasureOp k Ω μOp :=
  trudingerWang_kHessianMeasure_proof hk1 hkN hΩ

/-- **Labutin–Phuc–Verbitsky $k$-Hessian Wolff Potential Upper Bound (2002, 2008)**
(`megatheorem`): for integers $1 \le k \le N$, there exists a dimensional constant $K(N, k) > 0$
such that for every bounded uniformly $(k - 1)$-convex $C^2$ domain $\Omega \subseteq \mathbb{R}^N$,
every Trudinger–Wang $k$-Hessian measure operator $\mu_{\mathrm{op}}$, every Borel measure $\mu$
with $\mu(\Omega) < \infty$, and every Dirichlet solution $u$ of $F_k[-u] = \mu$ in $\Omega$,
$u(x) \le K(N, k)\,\mathcal{W}_{2k/(k+1),\, k+1,\, N}^{\mu|_\Omega,\, 2\,\mathrm{diam}(\Omega)}(x)$
for all $x \in \Omega$.

Published proof: D. A. Labutin, J. Funct. Anal. 189 (2002), 205–231 (and Duke Math. J. 111 (2002),
1–49); N. C. Phuc & I. E. Verbitsky, Ann. of Math. 168 (2008), 859–914. -/
theorem labutin_phucVerbitsky_kHessianWolffBound
    (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin N))),
        IsUniformlyKMinusOneConvexDomain k Ω →
        ∀ (μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))),
          IsTrudingerWangMeasureOp k Ω μOp →
          ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))), μ Ω < ⊤ →
            ∀ (u : EuclideanSpace ℝ (Fin N) → EReal),
              IsKHessianDirichletSol k Ω μOp μ u →
              ∀ x ∈ Ω,
                u x ≤ ((ENNReal.ofReal K *
                  TauCeti.truncatedWolffPotential (μ.restrict Ω)
                    (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
                    (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) :=
  labutin_phucVerbitsky_kHessianWolffBound_proof N k hk1 hkN

/-- **Phuc–Verbitsky Additive-Measure $k$-Hessian Comparison and Existence Theorem (2008, 2009)**
(`megatheorem`): on a bounded uniformly $(k - 1)$-convex $C^2$ domain
$\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$) with Trudinger–Wang measure operator
$\mu_{\mathrm{op}}$, if $\mu(\Omega) < \infty$, $u$ solves $F_k[-u] = \mu$, and
$\nu|_\Omega \le \bar{\nu}|_\Omega$ for a Borel measure $\bar{\nu}$ with
$\bar{\nu}(\Omega) < \infty$ admitting a Dirichlet solution on $\Omega$, then there exists a
Dirichlet solution $w$ of $F_k[-w] = \mu + \nu$ with $u \le w$ on $\Omega$.

Published proof: N. C. Phuc & I. E. Verbitsky, Ann. of Math. 168 (2008), 859–914;
J. Funct. Anal. 256 (2009), 1378–1416 (and 1875–1906). -/
theorem phucVerbitsky_kHessianComparison
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {μ ν νBar : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    (hμ : μ Ω < ⊤) (hνBar : νBar Ω < ⊤) (hν_le : ν.restrict Ω ≤ νBar.restrict Ω)
    (hu : IsKHessianDirichletSol k Ω μOp μ u)
    (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar) :
    ∃ w, IsKHessianDirichletSol k Ω μOp (μ + ν) w ∧ ∀ x ∈ Ω, u x ≤ w x :=
  phucVerbitsky_kHessianComparison_proved hk1 hkN hΩ hTW hμ hνBar hν_le hu hνBar_sol

/-- **Trudinger–Wang Uniform Boundary Collar Continuity Theorem (1997, 1999)** (`megatheorem`):
on a bounded uniformly $(k - 1)$-convex $C^2$ domain $\Omega \subseteq \mathbb{R}^N$
($1 \le k \le N$) with Trudinger–Wang measure operator $\mu_{\mathrm{op}}$, if a nondecreasing
sequence $(u_m)$ of Dirichlet solutions of $F_k[-u_m] = \nu_m$ has measures dominated on $\Omega$
by a Borel measure $\bar{\nu}$ with $\bar{\nu}(\Omega) < \infty$ admitting a Dirichlet solution on
$\Omega$, and satisfies $\sup_m u_m(x_0) < +\infty$ at some $x_0 \in \Omega$, then
`monotoneEnvelopeOn Ω uSeq` satisfies `ContinuousNearBoundaryZero Ω`.

Published proof: N. S. Trudinger & X.-J. Wang, Ann. Scuola Norm. Sup. Pisa 27 (1997), 565–579;
Amer. J. Math. 121 (1999), 139–152. -/
theorem trudingerWang_boundaryCollarContinuity
    {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
    {νBar : Measure (EuclideanSpace ℝ (Fin N))}
    {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    (hνBar : νBar Ω < ⊤) (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m))
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x)
    (hfin : ∃ x₀ ∈ Ω, (⨆ m, uSeq m x₀) < ⊤) :
    ContinuousNearBoundaryZero Ω (monotoneEnvelopeOn Ω uSeq) :=
  trudingerWang_boundaryCollarContinuity_proof hk1 hkN hΩ hTW hνBar hνBar_sol hdom hsol hmono
    hfin

end CoreTheorems

/-! ### 2. Canonical Extractors and Standard `@[megatheorem_corollary]` Consequences -/

section Corollaries

variable {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μOp : (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N))}
  {μ ν : Measure (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}

/-! #### 2a. Canonical Trudinger–Wang Operator and Labutin–Phuc–Verbitsky Constant -/

/-- Canonical Trudinger–Wang $k$-Hessian measure operator on a uniformly $(k - 1)$-convex $C^2$
domain $\Omega \subseteq \mathbb{R}^N$ ($1 \le k \le N$), extracted under standard Lean axioms
from
`trudingerWang_kHessianMeasure`. -/
def trudingerWangMeasureOpOf (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) :
    (EuclideanSpace ℝ (Fin N) → EReal) → Measure (EuclideanSpace ℝ (Fin N)) :=
  (trudingerWang_kHessianMeasure hk1 hkN hΩ).choose

/-- Specification of `trudingerWangMeasureOpOf`: it satisfies `IsTrudingerWangMeasureOp k Ω`. -/
theorem isTrudingerWangMeasureOp_trudingerWangMeasureOpOf (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) :
    IsTrudingerWangMeasureOp k Ω (trudingerWangMeasureOpOf hk1 hkN hΩ) :=
  (trudingerWang_kHessianMeasure hk1 hkN hΩ).choose_spec

/-- Dimensional Wolff constant $K(N, k) > 0$ from `labutin_phucVerbitsky_kHessianWolffBound`. -/
def labutinPhucVerbitskyConstOf (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) : ℝ :=
  (labutin_phucVerbitsky_kHessianWolffBound N k hk1 hkN).choose

/-- Positivity of `labutinPhucVerbitskyConstOf`. -/
theorem labutinPhucVerbitskyConstOf_pos (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 < labutinPhucVerbitskyConstOf N k hk1 hkN :=
  (labutin_phucVerbitsky_kHessianWolffBound N k hk1 hkN).choose_spec.1

/-- Nonnegativity of `labutinPhucVerbitskyConstOf`. -/
theorem labutinPhucVerbitskyConstOf_nonneg (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    0 ≤ labutinPhucVerbitskyConstOf N k hk1 hkN :=
  (labutinPhucVerbitskyConstOf_pos N k hk1 hkN).le

/-! #### 2b. Truncated Wolff Potential Upper Bounds and Specializations -/

/-- Pointwise truncated Wolff potential upper bound with respect to $\mu|_\Omega$. -/
theorem le_truncatedWolffPotential_restrict_of_labutinPhucVerbitsky
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    (hsol : IsKHessianDirichletSol k Ω μOp μ u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    u x ≤ ((ENNReal.ofReal (labutinPhucVerbitskyConstOf N k hk1 hkN) *
      TauCeti.truncatedWolffPotential (μ.restrict Ω)
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
        (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) :=
  (labutin_phucVerbitsky_kHessianWolffBound N k hk1 hkN).choose_spec.2 Ω hΩ μOp hTW μ hμ u hsol
    x hx

/-- Pointwise truncated Wolff potential upper bound with respect to the ambient measure $\mu$. -/
theorem le_truncatedWolffPotential_of_labutinPhucVerbitsky
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    (hsol : IsKHessianDirichletSol k Ω μOp μ u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    u x ≤ ((ENNReal.ofReal (labutinPhucVerbitskyConstOf N k hk1 hkN) *
      TauCeti.truncatedWolffPotential μ
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
        (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) := by
  have hp : (1 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hk1]
  have hmono := TauCeti.truncatedWolffPotential_mono (μ₁ := μ.restrict Ω) (μ₂ := μ)
    Measure.restrict_le_self (2 * (k : ℝ) / ((k : ℝ) + 1)) hp (N : ℝ) (2 * Metric.diam Ω) x
  exact (le_truncatedWolffPotential_restrict_of_labutinPhucVerbitsky
    hk1 hkN hΩ hTW hμ hsol hx).trans
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (mul_le_mul_of_nonneg_left hmono zero_le))

/-- Pointwise truncated Wolff potential upper bound in $[0, +\infty]$ via `EReal.toENNReal`. -/
theorem toENNReal_le_truncatedWolffPotential_of_labutinPhucVerbitsky
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    (hsol : IsKHessianDirichletSol k Ω μOp μ u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    (u x).toENNReal ≤ ENNReal.ofReal (labutinPhucVerbitskyConstOf N k hk1 hkN) *
      TauCeti.truncatedWolffPotential μ
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) (2 * Metric.diam Ω) x := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.coe_toENNReal (((isKHessianDirichletSol_iff ..).mp hsol).1 x hx)]
  exact le_truncatedWolffPotential_of_labutinPhucVerbitsky hk1 hkN hΩ hTW hμ hsol hx

/-- Subcritical and critical range ($1 \le k$, $2k \le N$) truncated Wolff potential upper bound.
-/
theorem le_subcritical_truncatedWolffPotential_of_labutinPhucVerbitsky
    (hk1 : 1 ≤ k) (h2k : 2 * k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    (hsol : IsKHessianDirichletSol k Ω μOp μ u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    u x ≤ ((ENNReal.ofReal (labutinPhucVerbitskyConstOf N k hk1 (by omega)) *
      TauCeti.truncatedWolffPotential (μ.restrict Ω)
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ)
        (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) :=
  le_truncatedWolffPotential_restrict_of_labutinPhucVerbitsky hk1 (by omega) hΩ hTW hμ hsol hx

/-- Middle-dimensional ($N = 2k$, $k \ge 1$) truncated Wolff potential upper bound with parameters
$(\frac{2N}{N + 2}, \frac{N + 2}{2}, N)$. -/
theorem le_middle_dim_truncatedWolffPotential_of_labutinPhucVerbitsky
    (hk1 : 1 ≤ k) (hN : N = 2 * k) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    (hsol : IsKHessianDirichletSol k Ω μOp μ u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    u x ≤ ((ENNReal.ofReal (labutinPhucVerbitskyConstOf N k hk1 (by omega)) *
      TauCeti.truncatedWolffPotential μ
        (2 * (N : ℝ) / ((N : ℝ) + 2)) (((N : ℝ) + 2) / 2) (N : ℝ)
        (2 * Metric.diam Ω) x : ℝ≥0∞) : EReal) := by
  rw [← middle_dim_wolff_alpha_eq hN, ← middle_dim_wolff_p_eq hN]
  exact le_truncatedWolffPotential_of_labutinPhucVerbitsky hk1 (by omega) hΩ hTW hμ hsol hx

/-- Pointwise finiteness $u(x) < +\infty$ wherever the truncated Wolff potential is finite. -/
theorem lt_top_of_labutinPhucVerbitsky
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    (hsol : IsKHessianDirichletSol k Ω μOp μ u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    (hfin : TauCeti.truncatedWolffPotential μ
      (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) (2 * Metric.diam Ω) x < ⊤) :
    u x < ⊤ :=
  (le_truncatedWolffPotential_of_labutinPhucVerbitsky hk1 hkN hΩ hTW hμ hsol hx).trans_lt
    (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))

/-- Finiteness-guarded real-valued Wolff potential upper bound
$(u(x))_{\mathbb{R}} \le K(N, k)\,(\mathcal{W}^{\mu, 2\,\mathrm{diam}(\Omega)}(x))_{\mathbb{R}}$. -/
theorem toReal_le_truncatedWolffPotential_of_labutinPhucVerbitsky
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    (hsol : IsKHessianDirichletSol k Ω μOp μ u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    (hfin : TauCeti.truncatedWolffPotential μ
      (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) (2 * Metric.diam Ω) x < ⊤) :
    (u x).toReal ≤ labutinPhucVerbitskyConstOf N k hk1 hkN *
      (TauCeti.truncatedWolffPotential μ
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) (2 * Metric.diam Ω) x).toReal := by
  have hle := toReal_le_toReal_of_nonneg (((isKHessianDirichletSol_iff ..).mp hsol).1 x hx)
    (le_truncatedWolffPotential_of_labutinPhucVerbitsky hk1 hkN hΩ hTW hμ hsol hx)
    (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
  rwa [EReal.toReal_coe_ennreal, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (labutinPhucVerbitskyConstOf_nonneg N k hk1 hkN)] at hle

/-! #### 2c. Base Existence, Additive & Density Comparison, and Monotone Limit Solutions -/

/-- Base Dirichlet existence via comparison against $\mu = 0, u = 0$: every Borel measure $\nu$
with $\nu|_\Omega \le \bar{\nu}|_\Omega$ for a Borel measure $\bar{\nu}$ satisfying
$\bar{\nu}(\Omega) < \infty$ and admitting a Dirichlet solution admits a Dirichlet solution of
$F_k[-w] = \nu$ in $\Omega$. -/
theorem exists_kHessianDirichletSol_of_phucVerbitsky
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure (EuclideanSpace ℝ (Fin N))} (hνBar : νBar Ω < ⊤)
    (hν_le : ν.restrict Ω ≤ νBar.restrict Ω)
    (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar) :
    ∃ w, IsKHessianDirichletSol k Ω μOp ν w := by
  obtain ⟨w, hw, _⟩ := phucVerbitsky_kHessianComparison (μ := 0) (u := 0) hk1 hkN hΩ hTW
    (by simp) hνBar hν_le (isKHessianDirichletSol_zero hk1 hkN hΩ.nonempty hTW) hνBar_sol
  rw [zero_add] at hw
  exact ⟨w, hw⟩

/-- Self-barrier additive comparison: if $u$ solves $F_k[-u] = \mu$ and $\nu$ admits a Dirichlet
solution ($\mu(\Omega) < \infty$, $\nu(\Omega) < \infty$), there exists $w \ge u$ solving
$F_k[-w] = \mu + \nu$. -/
theorem exists_ge_kHessianDirichletSol_add
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤) (hν : ν Ω < ⊤)
    (hu : IsKHessianDirichletSol k Ω μOp μ u)
    (hν_sol : ∃ v, IsKHessianDirichletSol k Ω μOp ν v) :
    ∃ w, IsKHessianDirichletSol k Ω μOp (μ + ν) w ∧ ∀ x ∈ Ω, u x ≤ w x :=
  phucVerbitsky_kHessianComparison hk1 hkN hΩ hTW hμ hν le_rfl hu hν_sol

private lemma withDensity_restrict_apply_lt_top (hΩm : MeasurableSet Ω)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : IntegrableOn g Ω volume) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).restrict Ω) Ω < ⊤ := by
  rw [Measure.restrict_apply_self, withDensity_apply _ hΩm]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hg.2
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self (g x))

/-- Density-increment comparison: if $\mu(\Omega) < \infty$, $0 \le g_1 \le g_2$ on $\Omega$ with
$g_1 \in L^1(\Omega)$, and $((g_2 - g_1)\,dx)|_\Omega \le \bar{\nu}|_\Omega$ for a Borel measure
$\bar{\nu}$ with $\bar{\nu}(\Omega) < \infty$ admitting a Dirichlet solution, and $u_1$ solves
$F_k[-u_1] = (g_1\,dx)|_\Omega + \mu$, then there exists $u_2 \ge u_1$ on $\Omega$ solving
$F_k[-u_2] = (g_2\,dx)|_\Omega + \mu$. -/
theorem exists_ge_kHessianDirichletSol_of_density_le
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ} {u₁ : EuclideanSpace ℝ (Fin N) → EReal}
    {νBar : Measure (EuclideanSpace ℝ (Fin N))}
    (hg₁_nn : ∀ x ∈ Ω, 0 ≤ g₁ x) (hg₁₂ : ∀ x ∈ Ω, g₁ x ≤ g₂ x)
    (hg₁_int : IntegrableOn g₁ Ω volume) (hνBar : νBar Ω < ⊤)
    (hdiff_le : (volume.withDensity fun x ↦ ENNReal.ofReal (g₂ x - g₁ x)).restrict Ω ≤
      νBar.restrict Ω)
    (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hsol₁ : IsKHessianDirichletSol k Ω μOp
      ((volume.withDensity fun x ↦ ENNReal.ofReal (g₁ x)).restrict Ω + μ) u₁) :
    ∃ u₂ : EuclideanSpace ℝ (Fin N) → EReal,
      IsKHessianDirichletSol k Ω μOp
        ((volume.withDensity fun x ↦ ENNReal.ofReal (g₂ x)).restrict Ω + μ) u₂ ∧
      ∀ x ∈ Ω, u₁ x ≤ u₂ x := by
  have hΩm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  let d : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ g₂ x - g₁ x
  have hd_nn : ∀ x ∈ Ω, 0 ≤ d x := fun x hx ↦ sub_nonneg.mpr (hg₁₂ x hx)
  have hμ₁_lt : ((volume.withDensity fun x ↦ ENNReal.ofReal (g₁ x)).restrict Ω + μ) Ω < ⊤ := by
    simp only [FunLike.coe_add, Pi.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨withDensity_restrict_apply_lt_top hΩm hg₁_int, hμ⟩
  have hdiff_le' : ((volume.withDensity fun x ↦ ENNReal.ofReal (d x)).restrict Ω).restrict Ω ≤
      νBar.restrict Ω := by
    rwa [Measure.restrict_restrict hΩm, inter_self]
  obtain ⟨u₂, hu₂, hle⟩ := phucVerbitsky_kHessianComparison hk1 hkN hΩ hTW hμ₁_lt hνBar hdiff_le'
    hsol₁ hνBar_sol
  have hdens_sum : (volume.withDensity fun x ↦ ENNReal.ofReal (g₂ x)).restrict Ω =
      (volume.withDensity fun x ↦ ENNReal.ofReal (g₁ x)).restrict Ω +
        (volume.withDensity fun x ↦ ENNReal.ofReal (d x)).restrict Ω := by
    let g₁m := hg₁_int.aestronglyMeasurable.mk g₁
    have hg₁m_eq : (fun x ↦ ENNReal.ofReal (g₁ x)) =ᵐ[volume.restrict Ω]
        fun x ↦ ENNReal.ofReal (g₁m x) :=
      hg₁_int.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ congrArg ENNReal.ofReal hx
    have hg₁m_meas : Measurable fun x ↦ ENNReal.ofReal (g₁m x) :=
      hg₁_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.ennreal_ofReal
    rw [restrict_withDensity hΩm, restrict_withDensity hΩm, restrict_withDensity hΩm,
      withDensity_congr_ae hg₁m_eq, ← withDensity_add_left hg₁m_meas]
    refine withDensity_congr_ae ?_
    filter_upwards [hg₁m_eq.symm, (ae_restrict_iff' hΩm).mpr
      (Eventually.of_forall fun x hx ↦ ENNReal.ofReal_add (hg₁_nn x hx) (hd_nn x hx))]
      with x hx1 hadd
    dsimp only [Pi.add_apply, d] at hadd ⊢
    rw [add_sub_cancel] at hadd; rw [hadd, ← hx1]
  have hmeas_eq : (((volume.withDensity fun x ↦ ENNReal.ofReal (g₁ x)).restrict Ω + μ) +
        (volume.withDensity fun x ↦ ENNReal.ofReal (d x)).restrict Ω).restrict Ω =
      ((volume.withDensity fun x ↦ ENNReal.ofReal (g₂ x)).restrict Ω + μ).restrict Ω := by
    rw [Measure.restrict_add, Measure.restrict_add, Measure.restrict_add, hdens_sum,
      Measure.restrict_add]
    abel
  exact ⟨u₂, hu₂.congr_measure hmeas_eq, hle⟩

/-- Boundary collar continuity for the pointwise supremum $x \mapsto \sup_m u_m(x)$. -/
theorem continuousNearBoundaryZero_iSup_of_trudingerWangCollar
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure (EuclideanSpace ℝ (Fin N))}
    {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hνBar : νBar Ω < ⊤) (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m))
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x)
    (hfin : ∃ x₀ ∈ Ω, (⨆ m, uSeq m x₀) < ⊤) :
    ContinuousNearBoundaryZero Ω (fun x ↦ ⨆ m, uSeq m x) := by
  have hfr : ∀ m, ∀ x ∈ frontier Ω, uSeq m x = 0 := fun m ↦
    ((continuousNearBoundaryZero_iff _ _).mp
      ((isKHessianDirichletSol_iff ..).mp (hsol m)).2.2.1).choose_spec.2.2.2.2
  exact (continuousNearBoundaryZero_congr_closure
    (eqOn_monotoneEnvelopeOn_iSup_closure hΩ.isOpen hfr)).mp
    (trudingerWang_boundaryCollarContinuity hk1 hkN hΩ hTW hνBar hνBar_sol hdom hsol hmono hfin)

/-- Monotone-limit Dirichlet solution theorem for $x \mapsto \sup_m u_m(x)$: if $\nu_m \to \nu$
vaguely on $\Omega$ with $\nu(\Omega) < \infty$, the pointwise supremum solves $F_k[-u] = \nu$. -/
theorem isKHessianDirichletSol_iSup_of_trudingerWangCollar
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure (EuclideanSpace ℝ (Fin N))}
    {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hνBar : νBar Ω < ⊤) (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hν_fin : ν Ω < ⊤)
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m))
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x)
    (hfin : ∃ x₀ ∈ Ω, (⨆ m, uSeq m x₀) < ⊤) (hν_lim : TendstoVaguelyOn Ω νSeq ν) :
    IsKHessianDirichletSol k Ω μOp ν (fun x ↦ ⨆ m, uSeq m x) := by
  rw [isKHessianDirichletSol_iff]
  exact ⟨fun x hx ↦ (((isKHessianDirichletSol_iff ..).mp (hsol 0)).1 x hx).trans
      (le_iSup (fun m ↦ uSeq m x) 0),
    neg_iSup_mem_phiKSubharmonic_of_monotone
      (fun m ↦ ((isKHessianDirichletSol_iff ..).mp (hsol m)).2.1) hmono hfin,
    continuousNearBoundaryZero_iSup_of_trudingerWangCollar
      hk1 hkN hΩ hTW hνBar hνBar_sol hdom hsol hmono hfin,
    hTW.restrict_neg_iSup_eq_of_monotoneOn hΩ.isOpen
      (fun _ _ hKΩ ↦ (measure_mono hKΩ).trans_lt hν_fin)
      (fun m ↦ ((isKHessianDirichletSol_iff ..).mp (hsol m)).2.1) hmono hfin
      (fun m ↦ ((isKHessianDirichletSol_iff ..).mp (hsol m)).2.2.2) hν_lim⟩

/-- Monotone-limit Dirichlet solution theorem for `monotoneEnvelopeOn Ω uSeq`: if $\nu_m \to \nu$
vaguely on $\Omega$ with $\nu(\Omega) < \infty$, the monotone envelope solves $F_k[-u] = \nu$. -/
theorem isKHessianDirichletSol_monotoneEnvelopeOn_of_trudingerWangCollar
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {νBar : Measure (EuclideanSpace ℝ (Fin N))}
    {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (hνBar : νBar Ω < ⊤) (hνBar_sol : ∃ vBar, IsKHessianDirichletSol k Ω μOp νBar vBar)
    (hν_fin : ν Ω < ⊤)
    (hdom : ∀ m, (νSeq m).restrict Ω ≤ νBar.restrict Ω)
    (hsol : ∀ m, IsKHessianDirichletSol k Ω μOp (νSeq m) (uSeq m))
    (hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x)
    (hfin : ∃ x₀ ∈ Ω, (⨆ m, uSeq m x₀) < ⊤) (hν_lim : TendstoVaguelyOn Ω νSeq ν) :
    IsKHessianDirichletSol k Ω μOp ν (monotoneEnvelopeOn Ω uSeq) := by
  have hiSup := (isKHessianDirichletSol_iff ..).mp
    (isKHessianDirichletSol_iSup_of_trudingerWangCollar
      hk1 hkN hΩ hTW hνBar hνBar_sol hν_fin hdom hsol hmono hfin hν_lim)
  have heq_neg : EqOn (-(monotoneEnvelopeOn Ω uSeq)) (-(fun x ↦ ⨆ m, uSeq m x)) Ω :=
    fun x hx ↦ congrArg Neg.neg (monotoneEnvelopeOn_of_mem hx)
  have hneg_phi := (mem_phiKSubharmonic_congr heq_neg).mpr hiSup.2.1
  rw [isKHessianDirichletSol_iff]
  refine ⟨fun x hx ↦ (monotoneEnvelopeOn_of_mem hx).symm ▸ hiSup.1 x hx, hneg_phi,
    trudingerWang_boundaryCollarContinuity hk1 hkN hΩ hTW hνBar hνBar_sol hdom hsol hmono hfin,
    ?_⟩
  rw [hTW.restrict_congr_of_eqOn hΩ.isOpen hneg_phi hiSup.2.1 heq_neg]
  exact hiSup.2.2.2

/-! #### 2d. Nonlinear Monotone Wolff-Barrier Iteration and Fixed-Point Existence -/

private lemma restrict_withDensity_restrict_add (hΩm : MeasurableSet Ω)
    (f : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (η : Measure (EuclideanSpace ℝ (Fin N))) :
    ((volume.withDensity f).restrict Ω + η).restrict Ω =
      (volume.restrict Ω).withDensity f + η.restrict Ω := by
  rw [Measure.restrict_add, Measure.restrict_restrict hΩm, inter_self, restrict_withDensity hΩm]

/-- Inductive construction of a nondecreasing sequence $(u_m)$ solving $F_k[-u_0] = \mu$ and
$F_k[-u_{m+1}] = (\Phi((u_m)_{\mathbb{R}})\,dx)|_\Omega + \mu$ with $u_m \le B$ on $\Omega$. -/
theorem exists_monotone_barrier_seq_of_phucVerbitsky_labutin
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t)
    (hΦ_mono : MonotoneOn Φ (Ici 0))
    {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hG_nn : ∀ x ∈ Ω, 0 ≤ G x) (hG_int : IntegrableOn G Ω volume)
    (hμG_sol : ∃ vG, IsKHessianDirichletSol k Ω μOp
      ((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ) vG)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    (hB_step : ∀ x ∈ Ω,
      ENNReal.ofReal (labutinPhucVerbitskyConstOf N k hk1 hkN) *
        TauCeti.truncatedWolffPotential
          (((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ).restrict Ω)
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) (2 * Metric.diam Ω) x ≤
        B x) :
    ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal,
      IsKHessianDirichletSol k Ω μOp μ (uSeq 0) ∧
      (∀ m, IsKHessianDirichletSol k Ω μOp
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (uSeq m x).toReal)).restrict Ω + μ)
        (uSeq (m + 1))) ∧
      (∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x) ∧
      ∀ m, ∀ x ∈ Ω, uSeq m x ≤ (B x : EReal) := by
  have hΩm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  obtain ⟨Z, hEZ, hZm, hZ0⟩ :=
    exists_measurable_superset_of_null (mem_ae_iff.mp (hB_fin.and hΦB_le))
  let M : Set (EuclideanSpace ℝ (Fin N)) := Zᶜ
  have hMm : MeasurableSet M := hZm.compl
  have hME : M ⊆ {x | B x < ⊤ ∧ Φ (B x).toReal ≤ G x} := compl_subset_comm.mp hEZ
  have hMae : ∀ᵐ x ∂(volume.restrict Ω), x ∈ M := ae_iff.mpr (by simpa [M] using hZ0)
  let dens : (EuclideanSpace ℝ (Fin N) → EReal) → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun v ↦ M.indicator fun x ↦ Φ (max (v x).toReal 0)
  have hdens_nn : ∀ v x, 0 ≤ dens v x :=
    fun v x ↦ indicator_nonneg (fun _ _ ↦ hΦ_nn _ (le_max_right _ _)) x
  have hdens_le_G : ∀ {v : EuclideanSpace ℝ (Fin N) → EReal},
      (∀ x ∈ Ω, (0 : EReal) ≤ v x) → (∀ x ∈ Ω, v x ≤ (B x : EReal)) →
      ∀ x ∈ Ω, dens v x ≤ G x := fun {v} hv0 hvB x hx ↦ by
    by_cases hxM : x ∈ M
    · rcases hME hxM with ⟨hBx, hΦBx⟩
      have hv_nn := EReal.toReal_nonneg (hv0 x hx)
      dsimp only [dens]; rw [indicator_of_mem hxM, max_eq_left hv_nn]
      exact (hΦ_mono hv_nn ENNReal.toReal_nonneg (EReal.toReal_coe_ennreal ▸
        toReal_le_toReal_of_nonneg (hv0 x hx) (hvB x hx)
          (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx))).trans hΦBx
    · dsimp only [dens]; rw [indicator_of_notMem hxM]; exact hG_nn x hx
  have hdens_mono : ∀ {v₁ v₂ : EuclideanSpace ℝ (Fin N) → EReal},
      (∀ x ∈ Ω, (0 : EReal) ≤ v₁ x) → (∀ x ∈ Ω, v₁ x ≤ v₂ x) →
      (∀ x ∈ Ω, v₂ x ≤ (B x : EReal)) → ∀ x ∈ Ω, dens v₁ x ≤ dens v₂ x :=
    fun {v₁ v₂} hv₁0 hv₁₂ hv₂B x hx ↦ by
      by_cases hxM : x ∈ M
      · rcases hME hxM with ⟨hBx, _⟩
        have hv₂_lt := (hv₂B x hx).trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx)
        have hv₁_nn := EReal.toReal_nonneg (hv₁0 x hx)
        have hv₂_nn := EReal.toReal_nonneg ((hv₁0 x hx).trans (hv₁₂ x hx))
        dsimp only [dens]
        rw [indicator_of_mem hxM, indicator_of_mem hxM, max_eq_left hv₁_nn, max_eq_left hv₂_nn]
        exact hΦ_mono hv₁_nn hv₂_nn (toReal_le_toReal_of_nonneg (hv₁0 x hx) (hv₁₂ x hx) hv₂_lt)
      · simp [dens, hxM]
  have hdens_int : ∀ {v : EuclideanSpace ℝ (Fin N) → EReal},
      (-v) ∈ PhiKSubharmonic k Ω → (∀ x ∈ Ω, (0 : EReal) ≤ v x) →
      (∀ x ∈ Ω, v x ≤ (B x : EReal)) → IntegrableOn (dens v) Ω volume :=
    fun {v} hphi hv0 hvB ↦ by
      have hmeas : AEStronglyMeasurable (dens v) (volume.restrict Ω) :=
        ((hΦ_cont.comp (continuous_id.max continuous_const)).comp_aestronglyMeasurable
          (aestronglyMeasurable_toReal_of_neg_mem_phiKSubharmonic hΩm hphi)).indicator hMm
      refine hG_int.mono' hmeas ((ae_restrict_iff' hΩm).mpr (Eventually.of_forall fun x hx ↦ ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (hdens_nn v x)]
      exact hdens_le_G hv0 hvB x hx
  set μG : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ
  have hμG_lt : μG Ω < ⊤ := by
    simp only [μG, FunLike.coe_add, Pi.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨withDensity_restrict_apply_lt_top hΩm hG_int, hμ⟩
  have hbound_of_le : ∀ {η : Measure (EuclideanSpace ℝ (Fin N))}
      {v : EuclideanSpace ℝ (Fin N) → EReal},
      η Ω < ⊤ → η.restrict Ω ≤ μG.restrict Ω →
      IsKHessianDirichletSol k Ω μOp η v → ∀ x ∈ Ω, v x ≤ (B x : EReal) :=
    fun {η v} hη hη_le hv x hx ↦ by
      have hp : (1 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hk1]
      have hmono_w := TauCeti.truncatedWolffPotential_mono hη_le
        (2 * (k : ℝ) / ((k : ℝ) + 1)) hp (N : ℝ) (2 * Metric.diam Ω) x
      refine (le_truncatedWolffPotential_restrict_of_labutinPhucVerbitsky
        hk1 hkN hΩ hTW hη hv hx).trans ?_
      rw [EReal.coe_ennreal_le_coe_ennreal_iff]
      exact (mul_le_mul_of_nonneg_left hmono_w zero_le).trans (hB_step x hx)
  have hμ_le_μG : μ.restrict Ω ≤ μG.restrict Ω := fun s ↦ by
    rw [Measure.restrict_add, FunLike.coe_add, Pi.add_apply]; exact le_add_self
  obtain ⟨u₀, hu₀_sol⟩ := exists_kHessianDirichletSol_of_phucVerbitsky
    hk1 hkN hΩ hTW hμG_lt hμ_le_μG hμG_sol
  have hu₀_B : ∀ x ∈ Ω, u₀ x ≤ (B x : EReal) := hbound_of_le hμ hμ_le_μG hu₀_sol
  have hstep : ∀ (gPrev : EuclideanSpace ℝ (Fin N) → ℝ)
      (vPrev : EuclideanSpace ℝ (Fin N) → EReal),
      (∀ x ∈ Ω, 0 ≤ gPrev x) → IntegrableOn gPrev Ω volume →
      IsKHessianDirichletSol k Ω μOp
        ((volume.withDensity fun x ↦ ENNReal.ofReal (gPrev x)).restrict Ω + μ) vPrev →
      (∀ x ∈ Ω, gPrev x ≤ dens vPrev x) → (∀ x ∈ Ω, vPrev x ≤ (B x : EReal)) →
      ∃ vNext : EuclideanSpace ℝ (Fin N) → EReal,
        IsKHessianDirichletSol k Ω μOp
          ((volume.withDensity fun x ↦ ENNReal.ofReal (dens vPrev x)).restrict Ω + μ) vNext ∧
        (∀ x ∈ Ω, vPrev x ≤ vNext x) ∧ ∀ x ∈ Ω, vNext x ≤ (B x : EReal) := by
    intro gPrev vPrev hg_nn hg_int hv_sol hg_le hv_B
    have hv_unp := (isKHessianDirichletSol_iff ..).mp hv_sol
    have hd_int := hdens_int hv_unp.2.1 hv_unp.1 hv_B
    have hdiff_le : (volume.withDensity fun x ↦
        ENNReal.ofReal (dens vPrev x - gPrev x)).restrict Ω ≤ μG.restrict Ω := by
      rw [restrict_withDensity hΩm, restrict_withDensity_restrict_add hΩm]
      refine (withDensity_mono ((ae_restrict_iff' hΩm).mpr (Eventually.of_forall fun x hx ↦
        ENNReal.ofReal_le_ofReal ?_))).trans (Measure.le_add_right le_rfl)
      linarith [hg_nn x hx, hdens_le_G hv_unp.1 hv_B x hx]
    obtain ⟨vNext, hvNext_sol, hvNext_ge⟩ :=
      exists_ge_kHessianDirichletSol_of_density_le hk1 hkN hΩ hTW hμ hg_nn hg_le hg_int
        hμG_lt hdiff_le hμG_sol hv_sol
    have hd_lt : ((volume.withDensity fun x ↦ ENNReal.ofReal (dens vPrev x)).restrict Ω + μ) Ω <
        ⊤ := by
      simp only [FunLike.coe_add, Pi.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨withDensity_restrict_apply_lt_top hΩm hd_int, hμ⟩
    have hd_le_G : ((volume.withDensity fun x ↦ ENNReal.ofReal (dens vPrev x)).restrict Ω +
        μ).restrict Ω ≤ μG.restrict Ω := by
      rw [restrict_withDensity_restrict_add hΩm, restrict_withDensity_restrict_add hΩm]
      exact add_le_add_left (withDensity_mono ((ae_restrict_iff' hΩm).mpr
        (Eventually.of_forall fun x hx ↦
          ENNReal.ofReal_le_ofReal (hdens_le_G hv_unp.1 hv_B x hx)))) _
    exact ⟨vNext, hvNext_sol, hvNext_ge, hbound_of_le hd_lt hd_le_G hvNext_sol⟩
  have hu₀_zero_sol : IsKHessianDirichletSol k Ω μOp
      ((volume.withDensity fun _ : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal 0).restrict Ω + μ)
      u₀ := by
    refine hu₀_sol.congr_measure ?_
    rw [ENNReal.ofReal_zero,
      show (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ≥0∞)) = 0 from rfl, withDensity_zero,
      Measure.restrict_zero, zero_add]
  let State := {p : (EuclideanSpace ℝ (Fin N) → ℝ) × (EuclideanSpace ℝ (Fin N) → EReal) //
    (∀ x ∈ Ω, 0 ≤ p.1 x) ∧ IntegrableOn p.1 Ω volume ∧
    IsKHessianDirichletSol k Ω μOp
      ((volume.withDensity fun x ↦ ENNReal.ofReal (p.1 x)).restrict Ω + μ) p.2 ∧
    (∀ x ∈ Ω, p.1 x ≤ dens p.2 x) ∧ ∀ x ∈ Ω, p.2 x ≤ (B x : EReal)}
  let s₀ : State := ⟨(0, u₀), fun _ _ ↦ le_rfl, integrableOn_zero, hu₀_zero_sol,
    fun x _ ↦ hdens_nn u₀ x, hu₀_B⟩
  let nextState : State → State := fun st ↦
    let hex := hstep st.1.1 st.1.2 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2
    have hvNext := hex.choose_spec
    have hst_unp := (isKHessianDirichletSol_iff ..).mp st.2.2.2.1
    ⟨(dens st.1.2, hex.choose), fun x _ ↦ hdens_nn st.1.2 x,
      hdens_int hst_unp.2.1 hst_unp.1 st.2.2.2.2.2, hvNext.1,
      hdens_mono hst_unp.1 hvNext.2.1 hvNext.2.2, hvNext.2.2⟩
  let chain : ℕ → State := fun m ↦ Nat.rec s₀ (fun _ st ↦ nextState st) m
  let uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal := fun m ↦ (chain m).1.2
  have hstep_le : ∀ m, ∀ x ∈ Ω, uSeq m x ≤ uSeq (m + 1) x := fun m ↦
    (hstep (chain m).1.1 (chain m).1.2 (chain m).2.1 (chain m).2.2.1 (chain m).2.2.2.1
      (chain m).2.2.2.2.1 (chain m).2.2.2.2.2).choose_spec.2.1
  have hmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uSeq m x ≤ uSeq n x :=
    fun _ _ hmn x hx ↦ monotone_nat_of_le_succ (fun l ↦ hstep_le l x hx) hmn
  refine ⟨uSeq, hu₀_sol, fun m ↦ ?_, hmono, fun m ↦ (chain m).2.2.2.2.2⟩
  have hsol_m1 : IsKHessianDirichletSol k Ω μOp
      ((volume.withDensity fun x ↦ ENNReal.ofReal (dens (uSeq m) x)).restrict Ω + μ)
      (uSeq (m + 1)) := (chain (m + 1)).2.2.2.1
  refine hsol_m1.congr_measure ?_
  rw [restrict_withDensity_restrict_add hΩm, restrict_withDensity_restrict_add hΩm]
  refine congrArg (· + μ.restrict Ω) (withDensity_congr_ae ?_)
  filter_upwards [hMae, (ae_restrict_iff' hΩm).mpr
    (Eventually.of_forall ((isKHessianDirichletSol_iff ..).mp (chain m).2.2.2.1).1)]
    with x hxM hx0
  dsimp only [dens]
  rw [indicator_of_mem hxM, max_eq_left (EReal.toReal_nonneg hx0)]

/-- Nonlinear monotone-iteration Dirichlet existence and Wolff barrier bound for
$F_k[-u] = (\Phi(u_{\mathbb{R}})\,dx)|_\Omega + \mu$ in $\Omega$ with $u = 0$ on $\partial\Omega$
and $u \le B$ on $\Omega$. -/
theorem exists_nonlinear_kHessianDirichletSol
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    (hTW : IsTrudingerWangMeasureOp k Ω μOp) (hμ : μ Ω < ⊤)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ t, 0 ≤ t → 0 ≤ Φ t)
    (hΦ_mono : MonotoneOn Φ (Ici 0))
    {B : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} {G : EuclideanSpace ℝ (Fin N) → ℝ}
    (hB_fin : ∀ᵐ x ∂(volume.restrict Ω), B x < ⊤)
    (hG_nn : ∀ x ∈ Ω, 0 ≤ G x) (hG_int : IntegrableOn G Ω volume)
    (hμG_sol : ∃ vG, IsKHessianDirichletSol k Ω μOp
      ((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ) vG)
    (hΦB_le : ∀ᵐ x ∂(volume.restrict Ω), Φ (B x).toReal ≤ G x)
    (hB_step : ∀ x ∈ Ω,
      ENNReal.ofReal (labutinPhucVerbitskyConstOf N k hk1 hkN) *
        TauCeti.truncatedWolffPotential
          (((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ).restrict Ω)
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (N : ℝ) (2 * Metric.diam Ω) x ≤
        B x) :
    ∃ u : EuclideanSpace ℝ (Fin N) → EReal,
      IsKHessianDirichletSol k Ω μOp
        ((volume.withDensity fun x ↦ ENNReal.ofReal (Φ (u x).toReal)).restrict Ω + μ) u ∧
      ∀ x ∈ Ω, u x ≤ (B x : EReal) := by
  have hΩm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  obtain ⟨uSeq, hu₀, hu_succ, hmono, hu_B⟩ := exists_monotone_barrier_seq_of_phucVerbitsky_labutin
    hk1 hkN hΩ hTW hμ hΦ_cont hΦ_nn hΦ_mono hB_fin hG_nn hG_int hμG_sol hΦB_le hB_step
  let uShifted : ℕ → EuclideanSpace ℝ (Fin N) → EReal := fun m ↦ uSeq (m + 1)
  have hmono_sh : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x ∈ Ω, uShifted m x ≤ uShifted n x :=
    fun _ _ hmn x hx ↦ hmono (Nat.add_le_add_right hmn 1) x hx
  have hiSup_eq : ∀ x ∈ Ω, (⨆ m, uShifted m x) = ⨆ m, uSeq m x := fun x hx ↦
    le_antisymm (iSup_le fun m ↦ le_iSup (fun n ↦ uSeq n x) (m + 1))
      (iSup_le fun m ↦ by
        rcases m with _ | m
        · exact (hmono (Nat.zero_le 1) x hx).trans (le_iSup (fun n ↦ uShifted n x) 0)
        · exact le_iSup (fun n ↦ uShifted n x) m)
  have hex_fin : ∃ x₀ ∈ Ω, B x₀ < ⊤ := by
    by_contra! hall
    have hnull : (volume.restrict Ω) {x | ¬ B x < ⊤} = 0 := mem_ae_iff.mp hB_fin
    rw [Measure.restrict_apply' hΩm] at hnull
    have hsub : Ω ⊆ {x | ¬ B x < ⊤} ∩ Ω := fun x hx ↦ ⟨not_lt.mpr (hall x hx), hx⟩
    exact (hΩ.isOpen.measure_pos volume hΩ.nonempty).ne' (measure_mono_null hsub hnull)
  rcases hex_fin with ⟨x₀, hx₀, hBx₀⟩
  have hfin_pt : ∃ x₁ ∈ Ω, (⨆ m, uShifted m x₁) < ⊤ :=
    ⟨x₀, hx₀, (iSup_le fun m ↦ hu_B (m + 1) x₀ hx₀).trans_lt
      (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx₀)⟩
  let uLim : EuclideanSpace ℝ (Fin N) → EReal := fun x ↦ ⨆ m, uShifted m x
  have hu_le_B : ∀ x ∈ Ω, uLim x ≤ (B x : EReal) := fun x hx ↦
    iSup_le fun m ↦ hu_B (m + 1) x hx
  have hu_nn : ∀ m, ∀ x ∈ Ω, (0 : EReal) ≤ uSeq m x := fun m ↦ by
    rcases m with _ | m
    · exact ((isKHessianDirichletSol_iff ..).mp hu₀).1
    · exact ((isKHessianDirichletSol_iff ..).mp (hu_succ m)).1
  have hu_phi : ∀ m, (-uSeq m) ∈ PhiKSubharmonic k Ω := fun m ↦ by
    rcases m with _ | m
    · exact ((isKHessianDirichletSol_iff ..).mp hu₀).2.1
    · exact ((isKHessianDirichletSol_iff ..).mp (hu_succ m)).2.1
  have hu_lim_nn : ∀ x ∈ Ω, (0 : EReal) ≤ uLim x := fun x hx ↦
    (((isKHessianDirichletSol_iff ..).mp (hu_succ 0)).1 x hx).trans
      (le_iSup (fun m ↦ uShifted m x) 0)
  have hu_lim_phi : (-uLim) ∈ PhiKSubharmonic k Ω :=
    neg_iSup_mem_phiKSubharmonic_of_monotone
      (fun m ↦ ((isKHessianDirichletSol_iff ..).mp (hu_succ m)).2.1) hmono_sh hfin_pt
  have hae_le_G : ∀ {v : EuclideanSpace ℝ (Fin N) → EReal},
      (∀ x ∈ Ω, (0 : EReal) ≤ v x) → (∀ x ∈ Ω, v x ≤ (B x : EReal)) →
      ∀ᵐ x ∂(volume.restrict Ω), Φ (v x).toReal ≤ G x := fun {v} hv0 hvB ↦ by
    filter_upwards [(ae_restrict_iff' hΩm).mpr (Eventually.of_forall fun _ hx ↦ hx),
      hB_fin, hΦB_le] with x hx hBx hΦBx
    exact (hΦ_mono (EReal.toReal_nonneg (hv0 x hx)) ENNReal.toReal_nonneg
      (EReal.toReal_coe_ennreal ▸ toReal_le_toReal_of_nonneg (hv0 x hx) (hvB x hx)
        (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx))).trans hΦBx
  have hf_int_of : ∀ {v : EuclideanSpace ℝ (Fin N) → EReal},
      (-v) ∈ PhiKSubharmonic k Ω → (∀ x ∈ Ω, (0 : EReal) ≤ v x) →
      (∀ x ∈ Ω, v x ≤ (B x : EReal)) → IntegrableOn (fun x ↦ Φ (v x).toReal) Ω volume :=
    fun {v} hphi hv0 hvB ↦ by
      refine hG_int.mono' (hΦ_cont.comp_aestronglyMeasurable
        (aestronglyMeasurable_toReal_of_neg_mem_phiKSubharmonic hΩm hphi)) ?_
      filter_upwards [(ae_restrict_iff' hΩm).mpr (Eventually.of_forall hv0),
        hae_le_G hv0 hvB] with x hx0 hle
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nn _ (EReal.toReal_nonneg hx0))]
      exact hle
  have hfSeq_int := fun m ↦ hf_int_of (hu_phi m) (hu_nn m) (hu_B m)
  have hfLim_int := hf_int_of hu_lim_phi hu_lim_nn hu_le_B
  have hae_u_lt : ∀ᵐ x ∂(volume.restrict Ω), (⨆ m, uSeq m x) < ⊤ := by
    filter_upwards [(ae_restrict_iff' hΩm).mpr (Eventually.of_forall fun _ hx ↦ hx), hB_fin]
      with x hx hBx
    exact (iSup_le fun m ↦ hu_B m x hx).trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hBx)
  have hae_diff_zero : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun m ↦ |Φ (uSeq m x).toReal - Φ (uLim x).toReal|) atTop (𝓝 0) := by
    filter_upwards [(ae_restrict_iff' hΩm).mpr (Eventually.of_forall fun _ hx ↦ hx),
      ae_tendsto_toReal_iSup_of_monotoneOn hΩm hmono hae_u_lt] with x hx htend
    have hu_eq : (uLim x).toReal = (⨆ m, uSeq m x).toReal := by
      dsimp only [uLim]; rw [hiSup_eq x hx]
    rw [hu_eq, ← abs_zero, ← sub_self (Φ (⨆ m, uSeq m x).toReal)]
    exact ((hΦ_cont.continuousAt.tendsto.comp htend).sub tendsto_const_nhds).abs
  have hl1 : Tendsto (fun m ↦ ∫ x in Ω, |Φ (uSeq m x).toReal - Φ (uLim x).toReal|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in Ω, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * G x)
      (fun m ↦ ((hfSeq_int m).sub hfLim_int).abs.aestronglyMeasurable)
      (hG_int.const_mul 2) (fun m ↦ ?_) hae_diff_zero
    filter_upwards [(ae_restrict_iff' hΩm).mpr (Eventually.of_forall (hu_nn m)),
      (ae_restrict_iff' hΩm).mpr (Eventually.of_forall hu_lim_nn),
      hae_le_G (hu_nn m) (hu_B m), hae_le_G hu_lim_nn hu_le_B] with x hm0 hu0 hmG huG
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := hΦ_nn _ (EReal.toReal_nonneg hm0)
    have h2 := hΦ_nn _ (EReal.toReal_nonneg hu0)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set μf : ℕ → Measure (EuclideanSpace ℝ (Fin N)) :=
    fun m ↦ (volume.withDensity fun x ↦ ENNReal.ofReal (Φ (uSeq m x).toReal)).restrict Ω
  set μfLim : Measure (EuclideanSpace ℝ (Fin N)) :=
    (volume.withDensity fun x ↦ ENNReal.ofReal (Φ (uLim x).toReal)).restrict Ω
  have hwd_lim : TendstoVaguelyOn Ω μf μfLim :=
    tendstoVaguelyOn_withDensity_of_tendsto_setIntegral_abs hΩm
      (fun m x hx ↦ hΦ_nn _ (EReal.toReal_nonneg (hu_nn m x hx)))
      (fun x hx ↦ hΦ_nn _ (EReal.toReal_nonneg (hu_lim_nn x hx)))
      hfSeq_int hfLim_int hl1
  have hν_lim : TendstoVaguelyOn Ω (fun m ↦ μf m + μ) (μfLim + μ) :=
    hwd_lim.add_const_of_lt_top (fun m ↦ withDensity_restrict_apply_lt_top hΩm (hfSeq_int m))
      (withDensity_restrict_apply_lt_top hΩm hfLim_int) hμ
  have hμG_lt : ((volume.withDensity fun y ↦ ENNReal.ofReal (G y)).restrict Ω + μ) Ω < ⊤ := by
    simp only [FunLike.coe_add, Pi.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨withDensity_restrict_apply_lt_top hΩm hG_int, hμ⟩
  have hν_fin : (μfLim + μ) Ω < ⊤ := by
    simp only [FunLike.coe_add, Pi.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨withDensity_restrict_apply_lt_top hΩm hfLim_int, hμ⟩
  have hdom : ∀ m, (μf m + μ).restrict Ω ≤
      ((volume.withDensity fun x ↦ ENNReal.ofReal (G x)).restrict Ω + μ).restrict Ω := fun m ↦ by
    rw [restrict_withDensity_restrict_add hΩm, restrict_withDensity_restrict_add hΩm]
    exact add_le_add_left (withDensity_mono
      ((hae_le_G (hu_nn m) (hu_B m)).mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)) _
  exact ⟨uLim, isKHessianDirichletSol_iSup_of_trudingerWangCollar
    hk1 hkN hΩ hTW hμG_lt hμG_sol hν_fin hdom hu_succ hmono_sh hfin_pt hν_lim, hu_le_B⟩

end Corollaries

end TauCeti.PDE

end
