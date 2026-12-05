/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Generalized Fractional Programming and Dinkelbach's Parametric Method

Universe-polymorphic theory of **generalized fractional programming** (maximizing
$\min_{i \in I} f_i(x) / g_i(x)$ over $X$ with strictly positive denominators $g_i(x) > 0$) via
$F(\lambda) = \sup_{x \in X} \min_{i \in I} (f_i(x) - \lambda g_i(x))$, following W. Dinkelbach
(1967, *Management Science* 13, 492–498) and J.-P. Crouzeix, J. A. Ferland, and S. Schaible
(1985, *J. Optim. Theory Appl.* 47, 35–49):

1. **Core carriers and API**: `Optimization.minRatio`, `Optimization.dinkelbachMargin`,
   `Optimization.genFracOptVal`, and `Optimization.dinkelbachAuxVal`.
2. **Sign equivalences, monotonicity, and increment bounds**: exact sign duality between
   `dinkelbachMargin` and `minRatio`, antitonicity, and two-sided linear increment bounds.
3. **Supremum duality and optimality**: antitonicity of $F(\lambda)$, threshold duality
   $F(\lambda) \le 0 \iff \lambda^* \le \lambda$, and global optimality characterization.
4. **Step progress, tolerance certificates, and convergence**: two-sided step bounds, primal
   suboptimality bound $\lambda^* - \lambda \le \eta / g_{\min}$, finite-step $\eta$-tolerance
   attainment for $\eta > 0$, monotone convergence $\lambda_k \to \lambda^*$, and finite-image
   exact termination.
5. **Non-vacuity and sharpness witnesses**: one-step exact termination on a finite two-point set,
   and a continuous two-ratio box with $\lambda^* = \sqrt{2}$ whose unique exact Dinkelbach
   trajectory from $\lambda_0 = 1$ stays rational with $0 < F(\lambda_k)$ for all
   $k \in \mathbb{N}$.

## Main declarations

* `Optimization.minRatio`, `Optimization.dinkelbachMargin`, `Optimization.genFracOptVal`,
  `Optimization.dinkelbachAuxVal`.
* `Optimization.dinkelbachMargin_nonneg_iff`, `Optimization.dinkelbachMargin_pos_iff`,
  `Optimization.dinkelbachMargin_eq_zero_iff`, `Optimization.dinkelbachMargin_antitone`,
  `Optimization.mul_le_dinkelbachMargin_sub`, `Optimization.dinkelbachMargin_sub_le_mul`.
* `Optimization.dinkelbachAuxVal_antitone`, `Optimization.dinkelbachAuxVal_nonpos_iff`,
  `Optimization.pos_dinkelbachAuxVal_iff`, `Optimization.isGreatest_minRatio_iff_dinkelbachMargin`.
* `Optimization.dinkelbach_step_sub_ge`, `Optimization.dinkelbach_step_sub_le`,
  `Optimization.genFracOptVal_sub_le_of_dinkelbachMargin_le`,
  `Optimization.genFracOptVal_sub_le_of_dinkelbachAuxVal_le`,
  `Optimization.exists_dinkelbach_le_tol`, `Optimization.exists_dinkelbachAuxVal_le_tol`,
  `Optimization.tendsto_dinkelbach_seq`, `Optimization.exists_dinkelbach_eq_zero_of_finite`.
* `Optimization.exists_finite_dinkelbach_one_step_eq_zero`,
  `Optimization.genFracOptVal_box_two_ratio`,
  `Optimization.maximizer_dinkelbachMargin_box_two_ratio`,
  `Optimization.exists_continuous_dinkelbach_pos_auxVal_forall`.
-/

public section

namespace Optimization

universe u v

section Core

variable {α : Type u} {ι : Type v}

/-- Pointwise minimum ratio $\min_{i \in I} f_i(x) / g_i(x)$ over a finite nonempty set $I$. -/
noncomputable def minRatio (I : Finset ι) (hI : I.Nonempty) (f g : ι → α → ℝ) (x : α) : ℝ :=
  I.inf' hI fun i ↦ f i x / g i x

/-- Explicit unfolding equation for `minRatio`. -/
theorem minRatio_def (I : Finset ι) (hI : I.Nonempty) (f g : ι → α → ℝ) (x : α) :
    minRatio I hI f g x = I.inf' hI fun i ↦ f i x / g i x := by rfl

/-- Pointwise upper bound on `minRatio` by each ratio $f_i(x) / g_i(x)$ for $i \in I$. -/
theorem minRatio_le {I : Finset ι} (hI : I.Nonempty) (f g : ι → α → ℝ) (x : α)
    {i : ι} (hi : i ∈ I) : minRatio I hI f g x ≤ f i x / g i x := by
  rw [minRatio_def]; exact Finset.inf'_le (fun j ↦ f j x / g j x) hi

/-- Lower-bound characterization for `minRatio`. -/
theorem le_minRatio_iff {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ} {x : α} {c : ℝ} :
    c ≤ minRatio I hI f g x ↔ ∀ i ∈ I, c ≤ f i x / g i x := by
  rw [minRatio_def, Finset.le_inf'_iff]

/-- Strict lower-bound characterization for `minRatio`. -/
theorem lt_minRatio_iff {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ} {x : α} {c : ℝ} :
    c < minRatio I hI f g x ↔ ∀ i ∈ I, c < f i x / g i x := by
  rw [minRatio_def, Finset.lt_inf'_iff]

/-- Attainment of `minRatio` at some active index $i \in I$. -/
theorem exists_mem_eq_minRatio (I : Finset ι) (hI : I.Nonempty) (f g : ι → α → ℝ) (x : α) :
    ∃ i ∈ I, minRatio I hI f g x = f i x / g i x := by
  rw [minRatio_def]; exact Finset.exists_mem_eq_inf' hI (fun i ↦ f i x / g i x)

/-- Pointwise Dinkelbach parametric margin $\min_{i \in I} (f_i(x) - \lambda g_i(x))$. -/
noncomputable def dinkelbachMargin (I : Finset ι) (hI : I.Nonempty) (f g : ι → α → ℝ)
    (lam : ℝ) (x : α) : ℝ :=
  I.inf' hI fun i ↦ f i x - lam * g i x

/-- Explicit unfolding equation for `dinkelbachMargin`. -/
theorem dinkelbachMargin_def (I : Finset ι) (hI : I.Nonempty) (f g : ι → α → ℝ)
    (lam : ℝ) (x : α) :
    dinkelbachMargin I hI f g lam x = I.inf' hI fun i ↦ f i x - lam * g i x := by rfl

/-- Pointwise upper bound on `dinkelbachMargin` by each term $f_i(x) - \lambda g_i(x)$. -/
theorem dinkelbachMargin_le {I : Finset ι} (hI : I.Nonempty) (f g : ι → α → ℝ)
    (lam : ℝ) (x : α) {i : ι} (hi : i ∈ I) :
    dinkelbachMargin I hI f g lam x ≤ f i x - lam * g i x := by
  rw [dinkelbachMargin_def]; exact Finset.inf'_le (fun j ↦ f j x - lam * g j x) hi

/-- Lower-bound characterization for `dinkelbachMargin`. -/
theorem le_dinkelbachMargin_iff {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {lam : ℝ} {x : α} {c : ℝ} :
    c ≤ dinkelbachMargin I hI f g lam x ↔ ∀ i ∈ I, c ≤ f i x - lam * g i x := by
  rw [dinkelbachMargin_def, Finset.le_inf'_iff]

/-- Strict lower-bound characterization for `dinkelbachMargin`. -/
theorem lt_dinkelbachMargin_iff {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {lam : ℝ} {x : α} {c : ℝ} :
    c < dinkelbachMargin I hI f g lam x ↔ ∀ i ∈ I, c < f i x - lam * g i x := by
  rw [dinkelbachMargin_def, Finset.lt_inf'_iff]

/-- Attainment of `dinkelbachMargin` at some active index $i \in I$. -/
theorem exists_mem_eq_dinkelbachMargin (I : Finset ι) (hI : I.Nonempty) (f g : ι → α → ℝ)
    (lam : ℝ) (x : α) : ∃ i ∈ I, dinkelbachMargin I hI f g lam x = f i x - lam * g i x := by
  rw [dinkelbachMargin_def]; exact Finset.exists_mem_eq_inf' hI (fun i ↦ f i x - lam * g i x)

/-- Primal supremum value $\sup_{x \in X} \min_{i \in I} f_i(x) / g_i(x)$ over $X$. -/
noncomputable def genFracOptVal (X : Set α) (I : Finset ι) (hI : I.Nonempty)
    (f g : ι → α → ℝ) : ℝ :=
  sSup (minRatio I hI f g '' X)

/-- Explicit unfolding equation for `genFracOptVal`. -/
theorem genFracOptVal_def (X : Set α) (I : Finset ι) (hI : I.Nonempty) (f g : ι → α → ℝ) :
    genFracOptVal X I hI f g = sSup (minRatio I hI f g '' X) := by rfl

/-- Every feasible point's ratio is at most `genFracOptVal` when ratios are bounded above. -/
theorem le_genFracOptVal {X : Set α} {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    (hbdd : BddAbove (minRatio I hI f g '' X)) {x : α} (hx : x ∈ X) :
    minRatio I hI f g x ≤ genFracOptVal X I hI f g :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `genFracOptVal` on a nonempty feasible set. -/
theorem genFracOptVal_le_iff {X : Set α} {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    (hX : X.Nonempty) (hbdd : BddAbove (minRatio I hI f g '' X)) {c : ℝ} :
    genFracOptVal X I hI f g ≤ c ↔ ∀ x ∈ X, minRatio I hI f g x ≤ c := by
  rw [genFracOptVal_def, csSup_le_iff hbdd (hX.image _)]; simp

/-- Value function $F(\lambda) = \sup_{x \in X} \min_{i \in I} (f_i(x) - \lambda g_i(x))$. -/
noncomputable def dinkelbachAuxVal (X : Set α) (I : Finset ι) (hI : I.Nonempty)
    (f g : ι → α → ℝ) (lam : ℝ) : ℝ :=
  sSup (dinkelbachMargin I hI f g lam '' X)

/-- Explicit unfolding equation for `dinkelbachAuxVal`. -/
theorem dinkelbachAuxVal_def (X : Set α) (I : Finset ι) (hI : I.Nonempty) (f g : ι → α → ℝ)
    (lam : ℝ) :
    dinkelbachAuxVal X I hI f g lam = sSup (dinkelbachMargin I hI f g lam '' X) := by rfl

/-- Every feasible point's margin is at most `dinkelbachAuxVal` when margins are bounded above. -/
theorem le_dinkelbachAuxVal {X : Set α} {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {lam : ℝ} (hbdd : BddAbove (dinkelbachMargin I hI f g lam '' X)) {x : α} (hx : x ∈ X) :
    dinkelbachMargin I hI f g lam x ≤ dinkelbachAuxVal X I hI f g lam :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `dinkelbachAuxVal` on a nonempty feasible set. -/
theorem dinkelbachAuxVal_le_iff {X : Set α} {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {lam : ℝ} (hX : X.Nonempty) (hbdd : BddAbove (dinkelbachMargin I hI f g lam '' X)) {c : ℝ} :
    dinkelbachAuxVal X I hI f g lam ≤ c ↔ ∀ x ∈ X, dinkelbachMargin I hI f g lam x ≤ c := by
  rw [dinkelbachAuxVal_def, csSup_le_iff hbdd (hX.image _)]; simp

/-! ### Pointwise sign equivalences, monotonicity, and two-sided increment bounds -/

/-- Under strictly positive denominators at $x$, nonnegativity of `dinkelbachMargin` at $\lambda$
is equivalent to $\lambda \le \min_{i \in I} f_i(x) / g_i(x)$. -/
theorem dinkelbachMargin_nonneg_iff {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {lam : ℝ} {x : α} (hg : ∀ i ∈ I, 0 < g i x) :
    0 ≤ dinkelbachMargin I hI f g lam x ↔ lam ≤ minRatio I hI f g x := by
  rw [le_dinkelbachMargin_iff, le_minRatio_iff]
  exact forall₂_congr fun i hi ↦ by rw [sub_nonneg, le_div_iff₀ (hg i hi)]

/-- Under strictly positive denominators at $x$, strict positivity of `dinkelbachMargin` at
$\lambda$ is equivalent to $\lambda < \min_{i \in I} f_i(x) / g_i(x)$. -/
theorem dinkelbachMargin_pos_iff {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {lam : ℝ} {x : α} (hg : ∀ i ∈ I, 0 < g i x) :
    0 < dinkelbachMargin I hI f g lam x ↔ lam < minRatio I hI f g x := by
  rw [lt_dinkelbachMargin_iff, lt_minRatio_iff]
  exact forall₂_congr fun i hi ↦ by rw [sub_pos, lt_div_iff₀ (hg i hi)]

/-- Under strictly positive denominators at $x$, nonpositivity of `dinkelbachMargin` at $\lambda$
is equivalent to $\min_{i \in I} f_i(x) / g_i(x) \le \lambda$. -/
theorem dinkelbachMargin_nonpos_iff {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {lam : ℝ} {x : α} (hg : ∀ i ∈ I, 0 < g i x) :
    dinkelbachMargin I hI f g lam x ≤ 0 ↔ minRatio I hI f g x ≤ lam := by
  rw [← not_lt, dinkelbachMargin_pos_iff hg, not_lt]

/-- Under strictly positive denominators at $x$, negativity of `dinkelbachMargin` at $\lambda$ is
equivalent to $\min_{i \in I} f_i(x) / g_i(x) < \lambda$. -/
theorem dinkelbachMargin_neg_iff {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {lam : ℝ} {x : α} (hg : ∀ i ∈ I, 0 < g i x) :
    dinkelbachMargin I hI f g lam x < 0 ↔ minRatio I hI f g x < lam := by
  rw [← not_le, dinkelbachMargin_nonneg_iff hg, not_le]

/-- Under strictly positive denominators at $x$, `dinkelbachMargin` vanishes at $\lambda$ if and
only if $\min_{i \in I} f_i(x) / g_i(x) = \lambda$. -/
theorem dinkelbachMargin_eq_zero_iff {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {lam : ℝ} {x : α} (hg : ∀ i ∈ I, 0 < g i x) :
    dinkelbachMargin I hI f g lam x = 0 ↔ minRatio I hI f g x = lam := by
  rw [le_antisymm_iff, dinkelbachMargin_nonpos_iff hg, dinkelbachMargin_nonneg_iff hg,
    le_antisymm_iff]

/-- Evaluating `dinkelbachMargin` at $\lambda = \min_{i \in I} f_i(x) / g_i(x)$ gives zero. -/
theorem dinkelbachMargin_self {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {x : α} (hg : ∀ i ∈ I, 0 < g i x) :
    dinkelbachMargin I hI f g (minRatio I hI f g x) x = 0 :=
  (dinkelbachMargin_eq_zero_iff hg).mpr rfl

/-- When all denominators at $x$ are nonnegative, `dinkelbachMargin` is antitone in $\lambda$. -/
theorem dinkelbachMargin_antitone {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {x : α} (hg : ∀ i ∈ I, 0 ≤ g i x) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    dinkelbachMargin I hI f g lam₂ x ≤ dinkelbachMargin I hI f g lam₁ x := by
  rw [le_dinkelbachMargin_iff]
  intro i hi
  linarith [dinkelbachMargin_le hI f g lam₂ x hi, mul_le_mul_of_nonneg_right hlam (hg i hi)]

/-- Lower bound on the decrease of `dinkelbachMargin` under $g_{\min} \le g_i(x)$. -/
theorem mul_le_dinkelbachMargin_sub {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {x : α} {gmin : ℝ} (hg : ∀ i ∈ I, gmin ≤ g i x) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    (lam₂ - lam₁) * gmin ≤
      dinkelbachMargin I hI f g lam₁ x - dinkelbachMargin I hI f g lam₂ x := by
  suffices h : dinkelbachMargin I hI f g lam₂ x + (lam₂ - lam₁) * gmin ≤
      dinkelbachMargin I hI f g lam₁ x by linarith
  rw [le_dinkelbachMargin_iff]
  intro i hi
  linarith [dinkelbachMargin_le hI f g lam₂ x hi,
    mul_le_mul_of_nonneg_left (hg i hi) (sub_nonneg.mpr hlam)]

/-- Upper bound on the decrease of `dinkelbachMargin` under $g_i(x) \le g_{\max}$. -/
theorem dinkelbachMargin_sub_le_mul {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {x : α} {gmax : ℝ} (hg : ∀ i ∈ I, g i x ≤ gmax) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    dinkelbachMargin I hI f g lam₁ x - dinkelbachMargin I hI f g lam₂ x ≤
      (lam₂ - lam₁) * gmax := by
  obtain ⟨i₀, hi₀, heq⟩ := exists_mem_eq_dinkelbachMargin I hI f g lam₂ x
  linarith [dinkelbachMargin_le hI f g lam₁ x hi₀,
    mul_le_mul_of_nonneg_left (hg i₀ hi₀) (sub_nonneg.mpr hlam)]

/-! ### Supremum duality and Crouzeix–Ferland–Schaible optimality characterization -/

private lemma minRatio_le_add_div_of_dinkelbachMargin_le {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {x : α} {gmin lam η : ℝ} (hgmin : 0 < gmin)
    (hg : ∀ i ∈ I, gmin ≤ g i x) (hη : 0 ≤ η) (hM : dinkelbachMargin I hI f g lam x ≤ η) :
    minRatio I hI f g x ≤ lam + η / gmin := by
  obtain ⟨i₀, hi₀, heq⟩ := exists_mem_eq_dinkelbachMargin I hI f g lam x
  have hgi₀ : 0 < g i₀ x := hgmin.trans_le (hg i₀ hi₀)
  have hdiv : f i₀ x / g i₀ x ≤ lam + η / g i₀ x := by
    rw [div_le_iff₀ hgi₀]
    have hcalc : (lam + η / g i₀ x) * g i₀ x = lam * g i₀ x + η := by field_simp [hgi₀.ne']
    linarith [heq ▸ hM]
  have hηdiv : η / g i₀ x ≤ η / gmin := div_le_div_of_nonneg_left hη hgmin (hg i₀ hi₀)
  exact (minRatio_le hI f g x hi₀).trans (hdiv.trans (by linarith))

/-- Uniform positive lower bounds on denominators transfer upper boundedness of
`dinkelbachMargin` at any $\lambda$ to upper boundedness of `minRatio` on $X$. -/
theorem bddAbove_minRatio_of_bddAbove_dinkelbachMargin {X : Set α} {I : Finset ι}
    {hI : I.Nonempty} {f g : ι → α → ℝ} {gmin lam : ℝ} (hgmin : 0 < gmin)
    (hg : ∀ x ∈ X, ∀ i ∈ I, gmin ≤ g i x)
    (hbdd : BddAbove (dinkelbachMargin I hI f g lam '' X)) :
    BddAbove (minRatio I hI f g '' X) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨lam + max B 0 / gmin, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact minRatio_le_add_div_of_dinkelbachMargin_le hgmin (hg x hx) (le_max_right B 0)
    ((hB ⟨x, hx, rfl⟩).trans (le_max_left B 0))

/-- Uniform upper bounds on positive denominators transfer upper boundedness of `minRatio` on $X$
to upper boundedness of `dinkelbachMargin` on $X$ at every $\lambda \in \mathbb{R}$. -/
theorem bddAbove_dinkelbachMargin_of_bddAbove_minRatio {X : Set α} {I : Finset ι}
    {hI : I.Nonempty} {f g : ι → α → ℝ} {gmax : ℝ}
    (hg : ∀ x ∈ X, ∀ i ∈ I, 0 < g i x ∧ g i x ≤ gmax)
    (hbdd : BddAbove (minRatio I hI f g '' X)) (lam : ℝ) :
    BddAbove (dinkelbachMargin I hI f g lam '' X) := by
  obtain ⟨R, hR⟩ := hbdd
  refine ⟨max (R - lam) 0 * max gmax 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i₀, hi₀, heq⟩ := exists_mem_eq_minRatio I hI f g x
  have hgi₀ := hg x hx i₀ hi₀
  have hfx : f i₀ x ≤ R * g i₀ x := by
    rw [← div_le_iff₀ hgi₀.1, ← heq]; exact hR ⟨x, hx, rfl⟩
  have h1 : dinkelbachMargin I hI f g lam x ≤ (R - lam) * g i₀ x := by
    linarith [dinkelbachMargin_le hI f g lam x hi₀]
  have h2 : (R - lam) * g i₀ x ≤ max (R - lam) 0 * max gmax 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hgi₀.1.le).trans
      (mul_le_mul_of_nonneg_left (hgi₀.2.trans (le_max_left _ _)) (le_max_right _ _))
  exact h1.trans h2

/-- When $X$ is nonempty and denominators are nonnegative on $X$, $F(\lambda)$ is antitone. -/
theorem dinkelbachAuxVal_antitone {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} (hX : X.Nonempty) (hg : ∀ x ∈ X, ∀ i ∈ I, 0 ≤ g i x)
    {lam₁ lam₂ : ℝ} (hbdd₁ : BddAbove (dinkelbachMargin I hI f g lam₁ '' X))
    (hlam : lam₁ ≤ lam₂) :
    dinkelbachAuxVal X I hI f g lam₂ ≤ dinkelbachAuxVal X I hI f g lam₁ := by
  rw [dinkelbachAuxVal_def]
  refine csSup_le (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (dinkelbachMargin_antitone (hg x hx) hlam).trans (le_dinkelbachAuxVal hbdd₁ hx)

/-- Supremum duality threshold equivalence: $F(\lambda) \le 0$ if and only if
$\lambda^* \le \lambda$. -/
theorem dinkelbachAuxVal_nonpos_iff {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {lam : ℝ} (hX : X.Nonempty) (hg : ∀ x ∈ X, ∀ i ∈ I, 0 < g i x)
    (hbddR : BddAbove (minRatio I hI f g '' X))
    (hbddM : BddAbove (dinkelbachMargin I hI f g lam '' X)) :
    dinkelbachAuxVal X I hI f g lam ≤ 0 ↔ genFracOptVal X I hI f g ≤ lam := by
  rw [dinkelbachAuxVal_le_iff hX hbddM, genFracOptVal_le_iff hX hbddR]
  exact forall₂_congr fun x hx ↦ dinkelbachMargin_nonpos_iff (hg x hx)

/-- Strict positivity duality: $0 < F(\lambda)$ if and only if $\lambda < \lambda^*$. -/
theorem pos_dinkelbachAuxVal_iff {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {lam : ℝ} (hX : X.Nonempty) (hg : ∀ x ∈ X, ∀ i ∈ I, 0 < g i x)
    (hbddR : BddAbove (minRatio I hI f g '' X))
    (hbddM : BddAbove (dinkelbachMargin I hI f g lam '' X)) :
    0 < dinkelbachAuxVal X I hI f g lam ↔ lam < genFracOptVal X I hI f g := by
  rw [← not_le, dinkelbachAuxVal_nonpos_iff hX hg hbddR hbddM, not_le]

/-- Global optimality characterization: $\lambda^*$ is the greatest value of `minRatio` on $X$
attained at $x^* \in X$ if and only if `dinkelbachMargin` at $\lambda^*$ vanishes at $x^*$ and is
nonpositive throughout $X$. -/
theorem isGreatest_minRatio_iff_dinkelbachMargin {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {x_star : α} {lam_star : ℝ} (hx_star : x_star ∈ X)
    (hg : ∀ x ∈ X, ∀ i ∈ I, 0 < g i x) :
    IsGreatest (minRatio I hI f g '' X) lam_star ∧ minRatio I hI f g x_star = lam_star ↔
      dinkelbachMargin I hI f g lam_star x_star = 0 ∧
        ∀ x ∈ X, dinkelbachMargin I hI f g lam_star x ≤ 0 := by
  constructor
  · rintro ⟨⟨_, hUb⟩, hEq⟩
    exact ⟨(dinkelbachMargin_eq_zero_iff (hg x_star hx_star)).mpr hEq,
      fun x hx ↦ (dinkelbachMargin_nonpos_iff (hg x hx)).mpr (hUb ⟨x, hx, rfl⟩)⟩
  · rintro ⟨hZero, hLe⟩
    have hEq : minRatio I hI f g x_star = lam_star :=
      (dinkelbachMargin_eq_zero_iff (hg x_star hx_star)).mp hZero
    refine ⟨⟨⟨x_star, hx_star, hEq⟩, ?_⟩, hEq⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (dinkelbachMargin_nonpos_iff (hg x hx)).mp (hLe x hx)

/-! ### Dinkelbach step progress, tolerance certificates, and iterate convergence -/

/-- Lower bound on the single-step ratio improvement when $0 < g_i(x) \le g_{\max}$ and
`dinkelbachMargin` at $\lambda$ is nonnegative. -/
theorem dinkelbach_step_sub_ge {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {x : α} {gmax lam : ℝ} (hg : ∀ i ∈ I, 0 < g i x ∧ g i x ≤ gmax)
    (hM : 0 ≤ dinkelbachMargin I hI f g lam x) :
    dinkelbachMargin I hI f g lam x / gmax ≤ minRatio I hI f g x - lam := by
  have ⟨i₀, hi₀⟩ := hI
  have hgmax : 0 < gmax := (hg i₀ hi₀).1.trans_le (hg i₀ hi₀).2
  have hgpos : ∀ i ∈ I, 0 < g i x := fun i hi ↦ (hg i hi).1
  have hlam : lam ≤ minRatio I hI f g x := (dinkelbachMargin_nonneg_iff hgpos).mp hM
  have hsub := dinkelbachMargin_sub_le_mul (hI := hI) (f := f) (fun i hi ↦ (hg i hi).2) hlam
  rw [dinkelbachMargin_self hgpos, sub_zero] at hsub
  rwa [div_le_iff₀ hgmax]

/-- Upper bound on the single-step ratio improvement when $0 < g_{\min} \le g_i(x)$ and
`dinkelbachMargin` at $\lambda$ is nonnegative. -/
theorem dinkelbach_step_sub_le {I : Finset ι} {hI : I.Nonempty} {f g : ι → α → ℝ}
    {x : α} {gmin lam : ℝ} (hgmin : 0 < gmin) (hg : ∀ i ∈ I, gmin ≤ g i x)
    (hM : 0 ≤ dinkelbachMargin I hI f g lam x) :
    minRatio I hI f g x - lam ≤ dinkelbachMargin I hI f g lam x / gmin := by
  have hgpos : ∀ i ∈ I, 0 < g i x := fun i hi ↦ hgmin.trans_le (hg i hi)
  have hlam : lam ≤ minRatio I hI f g x := (dinkelbachMargin_nonneg_iff hgpos).mp hM
  have hsub := mul_le_dinkelbachMargin_sub (hI := hI) (f := f) hg hlam
  rw [dinkelbachMargin_self hgpos, sub_zero] at hsub
  rwa [le_div_iff₀ hgmin]

/-- Primal suboptimality bound $\lambda^* - \lambda \le \eta / g_{\min}$ from a uniform margin
bound on a nonempty feasible set $X$. -/
theorem genFracOptVal_sub_le_of_dinkelbachMargin_le {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {gmin lam η : ℝ} (hX : X.Nonempty) (hgmin : 0 < gmin)
    (hg : ∀ x ∈ X, ∀ i ∈ I, gmin ≤ g i x) (hη : 0 ≤ η)
    (hM : ∀ x ∈ X, dinkelbachMargin I hI f g lam x ≤ η) :
    genFracOptVal X I hI f g - lam ≤ η / gmin := by
  suffices h : genFracOptVal X I hI f g ≤ lam + η / gmin by linarith
  rw [genFracOptVal_def]
  refine csSup_le (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact minRatio_le_add_div_of_dinkelbachMargin_le hgmin (hg x hx) hη (hM x hx)

/-- Primal suboptimality bound $\lambda^* - \lambda \le \eta / g_{\min}$ from
$F(\lambda) \le \eta$. -/
theorem genFracOptVal_sub_le_of_dinkelbachAuxVal_le {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {gmin lam η : ℝ} (hX : X.Nonempty) (hgmin : 0 < gmin)
    (hg : ∀ x ∈ X, ∀ i ∈ I, gmin ≤ g i x)
    (hbddM : BddAbove (dinkelbachMargin I hI f g lam '' X))
    (hη : 0 ≤ η) (hAux : dinkelbachAuxVal X I hI f g lam ≤ η) :
    genFracOptVal X I hI f g - lam ≤ η / gmin :=
  genFracOptVal_sub_le_of_dinkelbachMargin_le hX hgmin hg hη fun _ hx ↦
    (le_dinkelbachAuxVal hbddM hx).trans hAux

/-- Finite-step $\eta$-tolerance attainment along any feasible ratio-update sequence
$\lambda_{k+1} = \min_{i \in I} f_i(x_k) / g_i(x_k)$ for $\eta > 0$. -/
theorem exists_dinkelbach_le_tol {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {gmax η : ℝ} {x : ℕ → α} {lam : ℕ → ℝ}
    (hg : ∀ k, ∀ i ∈ I, 0 < g i (x k) ∧ g i (x k) ≤ gmax)
    (hbdd : BddAbove (minRatio I hI f g '' X)) (hx : ∀ k, x k ∈ X)
    (hlam : ∀ k, lam (k + 1) = minRatio I hI f g (x k)) (hη : 0 < η) :
    ∃ k, dinkelbachMargin I hI f g (lam k) (x k) ≤ η := by
  by_contra! hgt
  have ⟨i₀, hi₀⟩ := hI
  have hgmax : 0 < gmax := (hg 0 i₀ hi₀).1.trans_le (hg 0 i₀ hi₀).2
  have hδ : 0 < η / gmax := div_pos hη hgmax
  have hstep : ∀ k, η / gmax ≤ lam (k + 1) - lam k := fun k ↦ by
    have hk := hgt k
    have hge := dinkelbach_step_sub_ge (hI := hI) (hg k) (hη.trans hk).le
    rw [hlam k]
    exact (div_le_div_of_nonneg_right hk.le hgmax.le).trans hge
  have hind : ∀ k : ℕ, lam 0 + (k : ℝ) * (η / gmax) ≤ lam k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => push_cast; linarith [hstep k]
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - lam 0) / (η / gmax))
  have hBN : B < lam 0 + ((N + 1 : ℕ) : ℝ) * (η / gmax) := by
    have hmul : B - lam 0 < (N : ℝ) * (η / gmax) := (div_lt_iff₀ hδ).mp hN
    push_cast; linarith
  have hleB : lam (N + 1) ≤ B := (hlam N).trans_le (hB ⟨x N, hx N, rfl⟩)
  linarith [hind (N + 1)]

/-- Finite-step $\eta$-tolerance attainment for $F(\lambda_k)$ when each $x_k \in X$ maximizes
`dinkelbachMargin` at $\lambda_k$ over $X$. -/
theorem exists_dinkelbachAuxVal_le_tol {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {gmax η : ℝ} {x : ℕ → α} {lam : ℕ → ℝ}
    (hg : ∀ y ∈ X, ∀ i ∈ I, 0 < g i y ∧ g i y ≤ gmax)
    (hbdd : BddAbove (minRatio I hI f g '' X)) (hx : ∀ k, x k ∈ X)
    (hmax : ∀ k, ∀ y ∈ X,
      dinkelbachMargin I hI f g (lam k) y ≤ dinkelbachMargin I hI f g (lam k) (x k))
    (hlam : ∀ k, lam (k + 1) = minRatio I hI f g (x k)) (hη : 0 < η) :
    ∃ k, dinkelbachAuxVal X I hI f g (lam k) ≤ η := by
  obtain ⟨k, hk⟩ := exists_dinkelbach_le_tol (fun k ↦ hg (x k) (hx k)) hbdd hx hlam hη
  refine ⟨k, ?_⟩
  rw [dinkelbachAuxVal_def]
  refine csSup_le ⟨dinkelbachMargin I hI f g (lam k) (x 0), x 0, hx 0, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hmax k y hy).trans hk

private lemma monotone_dinkelbach_succ {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {x : ℕ → α} {lam : ℕ → ℝ}
    (hg : ∀ y ∈ X, ∀ i ∈ I, 0 < g i y) (hx : ∀ k, x k ∈ X)
    (hmax : ∀ k, ∀ y ∈ X,
      dinkelbachMargin I hI f g (lam k) y ≤ dinkelbachMargin I hI f g (lam k) (x k))
    (hlam : ∀ k, lam (k + 1) = minRatio I hI f g (x k)) :
    Monotone (fun k ↦ lam (k + 1)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hzero : dinkelbachMargin I hI f g (lam (k + 1)) (x k) = 0 := by
    rw [hlam k]; exact dinkelbachMargin_self (hg (x k) (hx k))
  have hnn : 0 ≤ dinkelbachMargin I hI f g (lam (k + 1)) (x (k + 1)) :=
    hzero.symm.trans_le (hmax (k + 1) (x k) (hx k))
  rw [hlam (k + 1)]
  exact (dinkelbachMargin_nonneg_iff (hg (x (k + 1)) (hx (k + 1)))).mp hnn

/-- Monotone convergence of exact Dinkelbach iterates under uniform positive denominator bounds
$0 < g_{\min} \le g_i(y) \le g_{\max}$ and bounded-above ratios on $X$. -/
theorem tendsto_dinkelbach_seq {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {gmin gmax : ℝ} {x : ℕ → α} {lam : ℕ → ℝ}
    (hgmin : 0 < gmin) (hg : ∀ y ∈ X, ∀ i ∈ I, gmin ≤ g i y ∧ g i y ≤ gmax)
    (hbdd : BddAbove (minRatio I hI f g '' X)) (hx : ∀ k, x k ∈ X)
    (hmax : ∀ k, ∀ y ∈ X,
      dinkelbachMargin I hI f g (lam k) y ≤ dinkelbachMargin I hI f g (lam k) (x k))
    (hlam : ∀ k, lam (k + 1) = minRatio I hI f g (x k)) :
    Monotone (fun k ↦ lam (k + 1)) ∧
      Filter.Tendsto lam Filter.atTop (nhds (genFracOptVal X I hI f g)) := by
  have hgpos : ∀ y ∈ X, ∀ i ∈ I, 0 < g i y := fun y hy i hi ↦ hgmin.trans_le (hg y hy i hi).1
  have hmono : Monotone (fun k ↦ lam (k + 1)) := monotone_dinkelbach_succ hgpos hx hmax hlam
  refine ⟨hmono, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop_isLUB hmono ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rw [hlam k]
    exact le_genFracOptVal hbdd (hx k)
  · intro b hb
    by_contra! hlt
    set ε := genFracOptVal X I hI f g - b
    have hη : 0 < (ε / 2) * gmin := mul_pos (half_pos (sub_pos.mpr hlt)) hgmin
    obtain ⟨k, hk⟩ := exists_dinkelbach_le_tol
      (x := fun j ↦ x (j + 1)) (lam := fun j ↦ lam (j + 1))
      (fun j i hi ↦ ⟨hgpos (x (j + 1)) (hx (j + 1)) i hi, (hg (x (j + 1)) (hx (j + 1)) i hi).2⟩)
      hbdd (fun j ↦ hx (j + 1)) (fun j ↦ hlam (j + 1)) hη
    have hsub := genFracOptVal_sub_le_of_dinkelbachMargin_le ⟨x 0, hx 0⟩ hgmin
      (fun y hy i hi ↦ (hg y hy i hi).1) hη.le (fun y hy ↦ (hmax (k + 1) y hy).trans hk)
    rw [mul_div_cancel_right₀ (ε / 2) hgmin.ne'] at hsub
    have hbk : lam (k + 1) ≤ b := hb ⟨k, rfl⟩
    linarith

/-- Finite-image exact termination: when `minRatio` takes finitely many values on $X$ and all
denominators on $X$ are strictly positive, any exact Dinkelbach sequence attains zero margin and
the exact primal optimal value in finitely many steps. -/
theorem exists_dinkelbach_eq_zero_of_finite {X : Set α} {I : Finset ι} {hI : I.Nonempty}
    {f g : ι → α → ℝ} {x : ℕ → α} {lam : ℕ → ℝ}
    (hfin : (minRatio I hI f g '' X).Finite) (hg : ∀ y ∈ X, ∀ i ∈ I, 0 < g i y)
    (hx : ∀ k, x k ∈ X)
    (hmax : ∀ k, ∀ y ∈ X,
      dinkelbachMargin I hI f g (lam k) y ≤ dinkelbachMargin I hI f g (lam k) (x k))
    (hlam : ∀ k, lam (k + 1) = minRatio I hI f g (x k)) :
    ∃ k, dinkelbachMargin I hI f g (lam k) (x k) = 0 ∧
      lam k = genFracOptVal X I hI f g := by
  have hmono : Monotone (fun k ↦ lam (k + 1)) := monotone_dinkelbach_succ hg hx hmax hlam
  have ⟨k, hk⟩ : ∃ k, lam (k + 1) = lam (k + 2) := by
    by_contra! hne
    have hstrict : StrictMono (fun k ↦ lam (k + 1)) :=
      strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_ne (hmono (Nat.le_succ k)) (hne k)
    have hsub : Set.range (fun k ↦ lam (k + 1)) ⊆ minRatio I hI f g '' X := by
      rintro _ ⟨k, rfl⟩; exact ⟨x k, hx k, (hlam k).symm⟩
    exact (hfin.subset hsub).not_infinite (Set.infinite_range_of_injective hstrict.injective)
  have hzero : dinkelbachMargin I hI f g (lam (k + 1)) (x (k + 1)) = 0 :=
    (dinkelbachMargin_eq_zero_iff (hg (x (k + 1)) (hx (k + 1)))).mpr
      ((hlam (k + 1)).symm.trans hk.symm)
  have hGreat := ((isGreatest_minRatio_iff_dinkelbachMargin (hx (k + 1)) hg).mpr
    ⟨hzero, fun y hy ↦ (hmax (k + 1) y hy).trans hzero.le⟩).1
  exact ⟨k + 1, hzero, by rw [genFracOptVal_def, hGreat.csSup_eq]⟩

end Core

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma minRatio_fin2 {α : Type u} (f g : Fin 2 → α → ℝ) (x : α) :
    minRatio Finset.univ Finset.univ_nonempty f g x = min (f 0 x / g 0 x) (f 1 x / g 1 x) := by
  apply le_antisymm
  · exact le_min (minRatio_le Finset.univ_nonempty f g x (Finset.mem_univ 0))
      (minRatio_le Finset.univ_nonempty f g x (Finset.mem_univ 1))
  · rw [le_minRatio_iff]; intro i _; fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma dinkelbachMargin_fin2 {α : Type u} (f g : Fin 2 → α → ℝ) (lam : ℝ) (x : α) :
    dinkelbachMargin Finset.univ Finset.univ_nonempty f g lam x =
      min (f 0 x - lam * g 0 x) (f 1 x - lam * g 1 x) := by
  apply le_antisymm
  · exact le_min (dinkelbachMargin_le Finset.univ_nonempty f g lam x (Finset.mem_univ 0))
      (dinkelbachMargin_le Finset.univ_nonempty f g lam x (Finset.mem_univ 1))
  · rw [le_dinkelbachMargin_iff]; intro i _; fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Non-vacuity witness on a two-element set $X = \{1, 2\}$ with non-constant positive ratios:
starting from $\lambda_0 = 0$, the exact Dinkelbach sequence has strictly positive initial margin
and attains zero margin and the optimal value $\lambda_1 = \lambda^* = 2$ in one step. -/
theorem exists_finite_dinkelbach_one_step_eq_zero :
    ∃ (X : Set ℝ) (f g : Fin 2 → ℝ → ℝ) (x lam : ℕ → ℝ),
      X.Finite ∧ (∀ y ∈ X, ∀ i, 0 < g i y) ∧ (∀ k, x k ∈ X) ∧
      (∀ k, ∀ y ∈ X,
        dinkelbachMargin Finset.univ Finset.univ_nonempty f g (lam k) y ≤
          dinkelbachMargin Finset.univ Finset.univ_nonempty f g (lam k) (x k)) ∧
      (∀ k, lam (k + 1) = minRatio Finset.univ Finset.univ_nonempty f g (x k)) ∧
      0 < dinkelbachMargin Finset.univ Finset.univ_nonempty f g (lam 0) (x 0) ∧
      (dinkelbachMargin Finset.univ Finset.univ_nonempty f g (lam 1) (x 1) = 0 ∧
        lam 1 = genFracOptVal X Finset.univ Finset.univ_nonempty f g) := by
  let X : Set ℝ := {1, 2}
  let f : Fin 2 → ℝ → ℝ := fun i y ↦ if i = 0 then 3 * y else 6
  let g : Fin 2 → ℝ → ℝ := fun i y ↦ if i = 0 then y + 1 else y
  let x : ℕ → ℝ := fun _ ↦ 2
  let lam : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 2
  have hg : ∀ y ∈ X, ∀ i, 0 < g i y := by
    intro y hy i
    rcases hy with rfl | rfl <;> fin_cases i <;> norm_num [g]
  have hM2_2 : dinkelbachMargin Finset.univ Finset.univ_nonempty f g 2 2 = 0 := by
    rw [dinkelbachMargin_fin2]; norm_num [f, g]
  have hGreat := ((isGreatest_minRatio_iff_dinkelbachMargin (x_star := 2) (lam_star := 2)
    (Or.inr rfl) (fun y hy i _ ↦ hg y hy i)).mpr ⟨hM2_2, fun y hy ↦ by
      rcases hy with rfl | rfl <;> rw [dinkelbachMargin_fin2] <;> norm_num [f, g]⟩).1
  refine ⟨X, f, g, x, lam, (Set.finite_singleton 2).insert 1, hg, fun _ ↦ Or.inr rfl, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k y hy
    by_cases hk : k = 0 <;> rcases hy with rfl | rfl <;>
      norm_num [lam, hk, x, dinkelbachMargin_fin2, f, g]
  · intro k; norm_num [lam, x, minRatio_fin2, f, g]
  · norm_num [lam, x, dinkelbachMargin_fin2, f, g]
  · simpa [lam, x] using hM2_2
  · simp [lam, genFracOptVal_def, hGreat.csSup_eq]

private def boxSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ 10 ∧ 1 ≤ p.2 ∧ p.2 ≤ 10}

private def boxNum : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.2 else 2 * p.1

private def boxDen : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.2

private lemma boxNum_zero (p : ℝ × ℝ) : boxNum 0 p = p.2 := rfl

private lemma boxNum_one (p : ℝ × ℝ) : boxNum 1 p = 2 * p.1 := rfl

private lemma boxDen_zero (p : ℝ × ℝ) : boxDen 0 p = p.1 := rfl

private lemma boxDen_one (p : ℝ × ℝ) : boxDen 1 p = p.2 := rfl

private lemma boxDen_bounds {p : ℝ × ℝ} (hp : p ∈ boxSet) (i : Fin 2) :
    1 ≤ boxDen i p ∧ boxDen i p ≤ 10 := by
  fin_cases i
  · exact ⟨hp.1, hp.2.1⟩
  · exact ⟨hp.2.2.1, hp.2.2.2⟩

/-- On the compact two-ratio box $X = [1, 10]^2$ with ratios $p_2 / p_1$ and $2 p_1 / p_2$, the
generalized fractional optimal value is $\sqrt{2}$, attained at $(5 \sqrt{2}, 10) \in X$. -/
theorem genFracOptVal_box_two_ratio :
    let X : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ 10 ∧ 1 ≤ p.2 ∧ p.2 ≤ 10}
    let f : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.2 else 2 * p.1
    let g : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.2
    (5 * Real.sqrt 2, (10 : ℝ)) ∈ X ∧
      IsGreatest (minRatio Finset.univ Finset.univ_nonempty f g '' X) (Real.sqrt 2) ∧
      minRatio Finset.univ Finset.univ_nonempty f g (5 * Real.sqrt 2, 10) = Real.sqrt 2 ∧
      genFracOptVal X Finset.univ Finset.univ_nonempty f g = Real.sqrt 2 := by
  change (5 * Real.sqrt 2, (10 : ℝ)) ∈ boxSet ∧
    IsGreatest (minRatio Finset.univ Finset.univ_nonempty boxNum boxDen '' boxSet) (Real.sqrt 2) ∧
    minRatio Finset.univ Finset.univ_nonempty boxNum boxDen (5 * Real.sqrt 2, 10) = Real.sqrt 2 ∧
    genFracOptVal boxSet Finset.univ Finset.univ_nonempty boxNum boxDen = Real.sqrt 2
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp_mem : (5 * Real.sqrt 2, (10 : ℝ)) ∈ boxSet := by
    refine ⟨by nlinarith [Real.sqrt_nonneg 2], by nlinarith [Real.sqrt_nonneg 2],
      by norm_num, by norm_num⟩
  have hM_zero : dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen
      (Real.sqrt 2) (5 * Real.sqrt 2, 10) = 0 := by
    rw [dinkelbachMargin_fin2, boxNum_zero, boxDen_zero, boxNum_one, boxDen_one]
    have h0 : (10 : ℝ) - Real.sqrt 2 * (5 * Real.sqrt 2) = 0 := by nlinarith
    have h1 : 2 * (5 * Real.sqrt 2) - Real.sqrt 2 * 10 = 0 := by ring
    rw [h0, h1, min_self]
  have hM_le : ∀ p ∈ boxSet,
      dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen (Real.sqrt 2) p ≤ 0 := by
    intro p _
    have h0 := dinkelbachMargin_le Finset.univ_nonempty boxNum boxDen (Real.sqrt 2) p
      (Finset.mem_univ 0)
    have h1 := dinkelbachMargin_le Finset.univ_nonempty boxNum boxDen (Real.sqrt 2) p
      (Finset.mem_univ 1)
    rw [boxNum_zero, boxDen_zero] at h0
    rw [boxNum_one, boxDen_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
    have hlin : Real.sqrt 2 * (2 * p.1 - Real.sqrt 2 * p.2) = 2 * (Real.sqrt 2 * p.1) - 2 * p.2 :=
      by ring_nf; rw [hsq]; ring
    nlinarith [Real.sqrt_nonneg 2]
  have hG := (isGreatest_minRatio_iff_dinkelbachMargin hp_mem
    (fun p hp i _ ↦ lt_of_lt_of_le zero_lt_one (boxDen_bounds hp i).1)).mpr ⟨hM_zero, hM_le⟩
  exact ⟨hp_mem, hG.1, hG.2, by rw [genFracOptVal_def, hG.1.csSup_eq]⟩

/-- On $X = [1, 10]^2$, for every $\lambda \in [0, \sqrt{2})$ the point
$(10 (1 + \lambda) / (2 + \lambda), 10) \in X$ maximizes `dinkelbachMargin` over $X$ (uniquely
when $0 < \lambda$) and yields next iterate $2 (1 + \lambda) / (2 + \lambda)$. -/
theorem maximizer_dinkelbachMargin_box_two_ratio {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam2 : lam < Real.sqrt 2) :
    let X : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ 10 ∧ 1 ≤ p.2 ∧ p.2 ≤ 10}
    let f : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.2 else 2 * p.1
    let g : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.2
    let p_opt : ℝ × ℝ := (10 * (1 + lam) / (2 + lam), 10)
    p_opt ∈ X ∧
      dinkelbachMargin Finset.univ Finset.univ_nonempty f g lam p_opt =
        10 * (2 - lam ^ 2) / (2 + lam) ∧
      (∀ p ∈ X, dinkelbachMargin Finset.univ Finset.univ_nonempty f g lam p ≤
        dinkelbachMargin Finset.univ Finset.univ_nonempty f g lam p_opt) ∧
      (0 < lam → ∀ p ∈ X,
        dinkelbachMargin Finset.univ Finset.univ_nonempty f g lam p =
          dinkelbachMargin Finset.univ Finset.univ_nonempty f g lam p_opt → p = p_opt) ∧
      minRatio Finset.univ Finset.univ_nonempty f g p_opt = 2 * (1 + lam) / (2 + lam) := by
  change let p_opt : ℝ × ℝ := (10 * (1 + lam) / (2 + lam), 10)
    p_opt ∈ boxSet ∧
      dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p_opt =
        10 * (2 - lam ^ 2) / (2 + lam) ∧
      (∀ p ∈ boxSet, dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p ≤
        dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p_opt) ∧
      (0 < lam → ∀ p ∈ boxSet,
        dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p =
          dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p_opt → p = p_opt) ∧
      minRatio Finset.univ Finset.univ_nonempty boxNum boxDen p_opt = 2 * (1 + lam) / (2 + lam)
  intro p_opt
  have hden : 0 < 2 + lam := by linarith
  have hden1 : 0 < 1 + lam := by linarith
  have hsq : lam ^ 2 < 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hp_mem : p_opt ∈ boxSet :=
    ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith),
      by norm_num, by norm_num⟩
  have hM_opt : dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p_opt =
      10 * (2 - lam ^ 2) / (2 + lam) := by
    rw [dinkelbachMargin_fin2, boxNum_zero, boxDen_zero, boxNum_one, boxDen_one]
    have hm0 : p_opt.2 - lam * p_opt.1 = 10 * (2 - lam ^ 2) / (2 + lam) := by
      simp only [p_opt]; field_simp [hden.ne']; ring
    have hm1 : 2 * p_opt.1 - lam * p_opt.2 = 10 * (2 - lam ^ 2) / (2 + lam) := by
      simp only [p_opt]; field_simp [hden.ne']; ring
    rw [hm0, hm1, min_self]
  have hMax : ∀ p ∈ boxSet, dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p ≤
      dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p_opt := by
    intro p hp
    have h0 := dinkelbachMargin_le Finset.univ_nonempty boxNum boxDen lam p (Finset.mem_univ 0)
    have h1 := dinkelbachMargin_le Finset.univ_nonempty boxNum boxDen lam p (Finset.mem_univ 1)
    rw [boxNum_zero, boxDen_zero] at h0
    rw [boxNum_one, boxDen_one] at h1
    rw [hM_opt, le_div_iff₀ hden]
    nlinarith [hp.2.2.2]
  have hUniq : 0 < lam → ∀ p ∈ boxSet,
      dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p =
        dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen lam p_opt → p = p_opt := by
    intro hlam_pos p hp heq
    have h0 := dinkelbachMargin_le Finset.univ_nonempty boxNum boxDen lam p (Finset.mem_univ 0)
    have h1 := dinkelbachMargin_le Finset.univ_nonempty boxNum boxDen lam p (Finset.mem_univ 1)
    rw [boxNum_zero, boxDen_zero, heq, hM_opt] at h0
    rw [boxNum_one, boxDen_one, heq, hM_opt] at h1
    have hcomb : (2 + lam) * (10 * (2 - lam ^ 2) / (2 + lam)) ≤ (2 - lam ^ 2) * p.2 := by
      nlinarith
    have hcancel : (2 + lam) * (10 * (2 - lam ^ 2) / (2 + lam)) = 10 * (2 - lam ^ 2) :=
      mul_div_cancel₀ _ hden.ne'
    have hp2_eq : p.2 = 10 := by nlinarith [hp.2.2.2]
    have h0' : 10 * (2 - lam ^ 2) ≤ (p.2 - lam * p.1) * (2 + lam) := (div_le_iff₀ hden).mp h0
    have h1' : 10 * (2 - lam ^ 2) ≤ (2 * p.1 - lam * p.2) * (2 + lam) := (div_le_iff₀ hden).mp h1
    have hp1_eq : p.1 = 10 * (1 + lam) / (2 + lam) := (eq_div_iff hden.ne').mpr (by nlinarith)
    exact Prod.ext hp1_eq hp2_eq
  have hRatio : minRatio Finset.univ Finset.univ_nonempty boxNum boxDen p_opt =
      2 * (1 + lam) / (2 + lam) := by
    rw [minRatio_fin2, boxNum_zero, boxDen_zero, boxNum_one, boxDen_one]
    have hr0 : p_opt.2 / p_opt.1 = (2 + lam) / (1 + lam) := by
      simp only [p_opt]; field_simp [hden.ne', hden1.ne']
    have hr1 : 2 * p_opt.1 / p_opt.2 = 2 * (1 + lam) / (2 + lam) := by
      simp only [p_opt]; field_simp [hden.ne']
    rw [hr0, hr1, min_eq_right ((div_le_div_iff₀ hden hden1).mpr (by nlinarith))]
  exact ⟨hp_mem, hM_opt, hMax, hUniq, hRatio⟩

private def boxRatSeq : ℕ → ℚ
  | 0 => 1
  | k + 1 => 2 * (1 + boxRatSeq k) / (2 + boxRatSeq k)

private lemma boxRatSeq_pos (k : ℕ) : 0 < boxRatSeq k := by
  induction k with
  | zero => norm_num [boxRatSeq]
  | succ k ih => simp only [boxRatSeq]; positivity

private lemma boxRatSeq_sq_lt_two (k : ℕ) : (boxRatSeq k : ℝ) ^ 2 < 2 := by
  induction k with
  | zero => simp [boxRatSeq]
  | succ k ih =>
    have hpos : (0 : ℝ) < (boxRatSeq k : ℝ) := Rat.cast_pos.mpr (boxRatSeq_pos k)
    have hden : (0 : ℝ) < 2 + (boxRatSeq k : ℝ) := by linarith
    have hcast : (boxRatSeq (k + 1) : ℝ) =
        2 * (1 + (boxRatSeq k : ℝ)) / (2 + (boxRatSeq k : ℝ)) := by simp [boxRatSeq]
    rw [hcast, div_pow, div_lt_iff₀ (sq_pos_of_pos hden)]
    nlinarith

/-- Sharpness of $\eta > 0$ for finite-step Dinkelbach termination on continuous generalized
fractional programs: on $X = [1, 10]^2$ starting at $\lambda_0 = 1$, the unique exact Dinkelbach
sequence satisfies $\lambda_k \to \sqrt{2}$, while every $\lambda_k$ is rational with
$\lambda_k < \sqrt{2}$ and $0 < F(\lambda_k)$ for all $k \in \mathbb{N}$. -/
theorem exists_continuous_dinkelbach_pos_auxVal_forall :
    let X : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ 10 ∧ 1 ≤ p.2 ∧ p.2 ≤ 10}
    let f : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.2 else 2 * p.1
    let g : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.2
    ∃ (x : ℕ → ℝ × ℝ) (lam : ℕ → ℝ),
      lam 0 = 1 ∧
      (∀ k, lam (k + 1) = 2 * (1 + lam k) / (2 + lam k)) ∧
      (∀ k, x k ∈ X ∧ ∀ p ∈ X,
        dinkelbachMargin Finset.univ Finset.univ_nonempty f g (lam k) p ≤
          dinkelbachMargin Finset.univ Finset.univ_nonempty f g (lam k) (x k)) ∧
      (∀ k, lam (k + 1) = minRatio Finset.univ Finset.univ_nonempty f g (x k)) ∧
      Filter.Tendsto lam Filter.atTop (nhds (Real.sqrt 2)) ∧
      ∀ k, (∃ q : ℚ, lam k = q) ∧ lam k < Real.sqrt 2 ∧
        0 < dinkelbachAuxVal X Finset.univ Finset.univ_nonempty f g (lam k) := by
  change ∃ (x : ℕ → ℝ × ℝ) (lam : ℕ → ℝ),
    lam 0 = 1 ∧ (∀ k, lam (k + 1) = 2 * (1 + lam k) / (2 + lam k)) ∧
    (∀ k, x k ∈ boxSet ∧ ∀ p ∈ boxSet,
      dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen (lam k) p ≤
        dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen (lam k) (x k)) ∧
    (∀ k, lam (k + 1) = minRatio Finset.univ Finset.univ_nonempty boxNum boxDen (x k)) ∧
    Filter.Tendsto lam Filter.atTop (nhds (Real.sqrt 2)) ∧
    ∀ k, (∃ q : ℚ, lam k = q) ∧ lam k < Real.sqrt 2 ∧
      0 < dinkelbachAuxVal boxSet Finset.univ Finset.univ_nonempty boxNum boxDen (lam k)
  let lam : ℕ → ℝ := fun k ↦ (boxRatSeq k : ℝ)
  let x : ℕ → ℝ × ℝ := fun k ↦ (10 * (1 + lam k) / (2 + lam k), 10)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ Rat.cast_pos.mpr (boxRatSeq_pos k)
  have hlam_lt : ∀ k, lam k < Real.sqrt 2 := fun k ↦ by
    have hsq := boxRatSeq_sq_lt_two k
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    exact lt_of_le_of_ne (by nlinarith [Real.sqrt_nonneg 2])
      (irrational_sqrt_two.ne_rat (boxRatSeq k)).symm
  have hstep : ∀ k, lam (k + 1) = 2 * (1 + lam k) / (2 + lam k) := fun k ↦ by simp [lam, boxRatSeq]
  have hBox := genFracOptVal_box_two_ratio
  have hMemStar : (5 * Real.sqrt 2, (10 : ℝ)) ∈ boxSet := hBox.1
  have hbddR : BddAbove (minRatio Finset.univ Finset.univ_nonempty boxNum boxDen '' boxSet) :=
    hBox.2.1.bddAbove
  have hOpt : genFracOptVal boxSet Finset.univ Finset.univ_nonempty boxNum boxDen = Real.sqrt 2 :=
    hBox.2.2.2
  have hStepMax : ∀ k, x k ∈ boxSet ∧
      (∀ p ∈ boxSet, dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen (lam k) p ≤
        dinkelbachMargin Finset.univ Finset.univ_nonempty boxNum boxDen (lam k) (x k)) ∧
      minRatio Finset.univ Finset.univ_nonempty boxNum boxDen (x k) =
        2 * (1 + lam k) / (2 + lam k) := fun k ↦ by
    have hM := maximizer_dinkelbachMargin_box_two_ratio (hlam_pos k).le (hlam_lt k)
    exact ⟨hM.1, hM.2.2.1, hM.2.2.2.2⟩
  have hlam_ratio : ∀ k,
      lam (k + 1) = minRatio Finset.univ Finset.univ_nonempty boxNum boxDen (x k) :=
    fun k ↦ (hstep k).trans (hStepMax k).2.2.symm
  have htendsto : Filter.Tendsto lam Filter.atTop (nhds (Real.sqrt 2)) := by
    have hconv := (tendsto_dinkelbach_seq (gmin := 1) (gmax := 10) zero_lt_one
      (fun p hp i _ ↦ boxDen_bounds hp i) hbddR (fun k ↦ (hStepMax k).1)
      (fun k p hp ↦ (hStepMax k).2.1 p hp) hlam_ratio).2
    rwa [hOpt] at hconv
  refine ⟨x, lam, by simp [lam, boxRatSeq], hstep, fun k ↦ ⟨(hStepMax k).1, (hStepMax k).2.1⟩,
    hlam_ratio, htendsto, fun k ↦ ⟨⟨boxRatSeq k, rfl⟩, hlam_lt k, ?_⟩⟩
  have hbddM := bddAbove_dinkelbachMargin_of_bddAbove_minRatio (gmax := 10)
    (fun p hp i _ ↦ ⟨lt_of_lt_of_le zero_lt_one (boxDen_bounds hp i).1, (boxDen_bounds hp i).2⟩)
    hbddR (lam k)
  rw [pos_dinkelbachAuxVal_iff ⟨(5 * Real.sqrt 2, 10), hMemStar⟩
    (fun p hp i _ ↦ lt_of_lt_of_le zero_lt_one (boxDen_bounds hp i).1) hbddR hbddM, hOpt]
  exact hlam_lt k

end Witnesses

end Optimization
