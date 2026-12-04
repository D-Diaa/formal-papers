module

public import PaperLib.Geometry.Finsler.NormalComparison

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Reversibility, Dual-Norm Subadditivity, and the Finsler Gradient

Reversibility constants and reversible Minkowski norms, the triangle inequality for Minkowski norms
and their dual norms, two-sided Cauchy--Schwarz and homogeneous-quotient characterizations of
`dualNorm`, and the nonlinear Finsler gradient `finslerGradient` on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Reversibility**: `reversibility`, `IsReversible`, `IsReversible.div_neg_eq_one`,
  `isReversible_norm`, `IsMinkowskiNorm.reversibility_eq_one_of_isReversible`,
  `IsMinkowskiNorm.bddAbove_reversibility_image`, `IsMinkowskiNorm.div_neg_le_reversibility`,
  `IsMinkowskiNorm.apply_neg_le_reversibility_mul`, `IsMinkowskiNorm.one_le_reversibility`,
  `IsMinkowskiNorm.reversibility_pos`, `IsMinkowskiNorm.reversibility_eq_one_iff`,
  `reversibility_norm`, `not_isReversible_minkowskiMatsumotoNorm_quarter`,
  `one_lt_reversibility_minkowskiMatsumotoNorm_quarter`.
- **Triangle inequality & dual norm complements**: `IsMinkowskiNorm.add_le`,
  `IsMinkowskiNorm.abs_inner_le_dualNorm_mul_max`, `IsMinkowskiNorm.dualNorm_smul_nonneg`,
  `IsMinkowskiNorm.dualNorm_add_le`, `IsMinkowskiNorm.continuous_dualNorm`,
  `IsMinkowskiNorm.dualNorm_eq_sSup_div`.
- **Inverse Legendre scaling & Finsler gradient**: `IsMinkowskiNorm.legendreInv_smul_nonneg`,
  `legendreInv_norm`, `finslerGradient`, `finslerGradient_def`, `finslerGradient_apply`,
  `IsMinkowskiNorm.apply_finslerGradient`, `IsMinkowskiNorm.finslerGradient_eq_of_legendreMap`,
  `finslerGradient_eq_zero_of_gradient_eq_zero`, `finslerGradient_euclidean`,
  `IsMinkowskiNorm.inner_gradient_le_apply_finslerGradient`,
  `IsMinkowskiNorm.fderiv_apply_le_apply_finslerGradient`,
  `IsMinkowskiNorm.abs_fderiv_apply_le_apply_finslerGradient_mul_max`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace FinslerGeometry

/-! ### 1. Reversibility of a Minkowski Norm -/

section ReversibilityBasic

variable {E : Type*} [Zero E] [Neg E]

/-- The *reversibility constant* `λ_F = sup_{y ≠ 0} F(-y) / F(y)` of a functional `F : E → ℝ`. -/
noncomputable def reversibility (F : E → ℝ) : ℝ :=
  sSup ((fun y ↦ F (-y) / F y) '' ({(0 : E)}ᶜ : Set E))

/-- Definitional formula for `FinslerGeometry.reversibility`. -/
theorem reversibility_def (F : E → ℝ) :
    reversibility F = sSup ((fun y ↦ F (-y) / F y) '' ({(0 : E)}ᶜ : Set E)) := rfl

end ReversibilityBasic

section IsReversibleBasic

variable {E : Type*} [Neg E]

/-- A functional `F : E → ℝ` is *reversible* if `F (-y) = F y` for all `y : E`. -/
def IsReversible (F : E → ℝ) : Prop := ∀ y : E, F (-y) = F y

/-- Definitional formula for `FinslerGeometry.IsReversible`. -/
theorem isReversible_def (F : E → ℝ) : IsReversible F = (∀ y : E, F (-y) = F y) := rfl

/-- Characterization of `FinslerGeometry.IsReversible`. -/
@[simp, grind =]
theorem isReversible_iff {F : E → ℝ} : IsReversible F ↔ ∀ y : E, F (-y) = F y := Iff.rfl

/-- For a reversible functional `F`, every vector `y` with `F y ≠ 0` satisfies
`F (-y) / F y = 1`. -/
theorem IsReversible.div_neg_eq_one {F : E → ℝ} (hrev : IsReversible F) {y : E} (hy : F y ≠ 0) :
    F (-y) / F y = 1 := by
  rw [hrev y, div_self hy]

end IsReversibleBasic

section ReversibilityNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- The norm on any real normed additive group is reversible. -/
theorem isReversible_norm : IsReversible (fun y : E ↦ ‖y‖) := norm_neg

/-- For a reversible Minkowski norm on a nontrivial real normed space, `reversibility F = 1`. -/
theorem IsMinkowskiNorm.reversibility_eq_one_of_isReversible [NormedSpace ℝ E] [Nontrivial E]
    {F : E → ℝ} (hF : IsMinkowskiNorm F) (hrev : IsReversible F) : reversibility F = 1 := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  have hmem : (1 : ℝ) ∈ (fun y ↦ F (-y) / F y) '' ({(0 : E)}ᶜ : Set E) :=
    ⟨y₀, hy₀, hrev.div_neg_eq_one (hF.pos_of_ne_zero hy₀).ne'⟩
  have hle : ∀ r ∈ (fun y ↦ F (-y) / F y) '' ({(0 : E)}ᶜ : Set E), r ≤ 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hrev.div_neg_eq_one (hF.pos_of_ne_zero hy).ne').le
  rw [reversibility_def]
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hle) (le_csSup ⟨1, hle⟩ hmem)

end ReversibilityNormed

section ReversibilityEuclidean

variable {n : ℕ}

private lemma exists_nonzero_euclidean (hn : 1 ≤ n) :
    ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, fun h0 ↦ ?_⟩
  have h := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
  simp [EuclideanSpace.single] at h

/-- For a Minkowski norm `F` on `EuclideanSpace ℝ (Fin n)`, the set of directional ratios
`{F (-y) / F y | y ≠ 0}` is bounded above. -/
theorem IsMinkowskiNorm.bddAbove_reversibility_image {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    BddAbove ((fun y ↦ F (-y) / F y) '' ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  obtain ⟨c₁, c₂, hc₁, _, hb⟩ := hF.exists_norm_bounds
  refine ⟨c₂ / c₁, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hFy : 0 < F y := hF.pos_of_ne_zero hy
  have h1 : F (-y) ≤ c₂ * ‖y‖ := by simpa only [norm_neg] using (hb (-y)).2
  have h2 : c₁ * ‖y‖ ≤ F y := (hb y).1
  rw [div_le_div_iff₀ hFy hc₁]
  nlinarith

/-- For a Minkowski norm `F` on `EuclideanSpace ℝ (Fin n)` and `y ≠ 0`,
`F (-y) / F y ≤ reversibility F`. -/
theorem IsMinkowskiNorm.div_neg_le_reversibility {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    F (-y) / F y ≤ reversibility F :=
  le_csSup hF.bddAbove_reversibility_image ⟨y, hy, rfl⟩

/-- For a Minkowski norm `F` on `EuclideanSpace ℝ (Fin n)` and every `y`,
`F (-y) ≤ reversibility F * F y`. -/
theorem IsMinkowskiNorm.apply_neg_le_reversibility_mul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (y : EuclideanSpace ℝ (Fin n)) :
    F (-y) ≤ reversibility F * F y := by
  by_cases hy : y = 0
  · subst hy; simp [hF.map_zero]
  · exact (div_le_iff₀ (hF.pos_of_ne_zero hy)).mp (hF.div_neg_le_reversibility hy)

/-- In dimension `n ≥ 1`, every Minkowski norm `F` satisfies `1 ≤ reversibility F`. -/
theorem IsMinkowskiNorm.one_le_reversibility (hn : 1 ≤ n) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : 1 ≤ reversibility F := by
  obtain ⟨y, hy⟩ := exists_nonzero_euclidean hn
  have h1 : F (-y) / F y ≤ reversibility F := hF.div_neg_le_reversibility hy
  have h2 : F y / F (-y) ≤ reversibility F := by
    simpa only [neg_neg] using hF.div_neg_le_reversibility (neg_ne_zero.mpr hy)
  have hFy : 0 < F y := hF.pos_of_ne_zero hy
  have hFny : 0 < F (-y) := hF.pos_of_ne_zero (neg_ne_zero.mpr hy)
  have hmul : 1 ≤ reversibility F ^ 2 := by
    have hprod : (F (-y) / F y) * (F y / F (-y)) = 1 := by field_simp
    calc
      (1 : ℝ) = (F (-y) / F y) * (F y / F (-y)) := hprod.symm
      _ ≤ reversibility F * reversibility F :=
        mul_le_mul h1 h2 (div_pos hFy hFny).le (le_trans (div_pos hFny hFy).le h1)
      _ = reversibility F ^ 2 := (sq _).symm
  have hnn : 0 ≤ reversibility F := le_trans (div_pos hFny hFy).le h1
  nlinarith

/-- In dimension `n ≥ 1`, every Minkowski norm `F` has strictly positive reversibility. -/
theorem IsMinkowskiNorm.reversibility_pos (hn : 1 ≤ n) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : 0 < reversibility F :=
  lt_of_lt_of_le zero_lt_one (hF.one_le_reversibility hn)

/-- In dimension `n ≥ 1`, a Minkowski norm `F` has `reversibility F = 1` if and only if it is
reversible. -/
theorem IsMinkowskiNorm.reversibility_eq_one_iff (hn : 1 ≤ n) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : reversibility F = 1 ↔ IsReversible F := by
  constructor
  · intro h1 y
    have hle1 : F (-y) ≤ F y := by
      simpa only [h1, one_mul] using hF.apply_neg_le_reversibility_mul y
    have hle2 : F y ≤ F (-y) := by
      simpa only [h1, one_mul, neg_neg] using hF.apply_neg_le_reversibility_mul (-y)
    exact le_antisymm hle1 hle2
  · intro hrev
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      let ⟨y, hy⟩ := exists_nonzero_euclidean hn; ⟨⟨y, 0, hy⟩⟩
    exact hF.reversibility_eq_one_of_isReversible hrev

/-- In dimension `n ≥ 1`, the Euclidean norm has reversibility `1`. -/
theorem reversibility_norm (hn : 1 ≤ n) :
    reversibility (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) = 1 :=
  (isMinkowskiNorm_norm.reversibility_eq_one_iff hn).mpr isReversible_norm

/-- Negative witness: `minkowskiMatsumotoNorm 2 (1 / 4)` is not reversible. -/
theorem not_isReversible_minkowskiMatsumotoNorm_quarter :
    ¬ IsReversible (minkowskiMatsumotoNorm 2 (1 / 4)) := fun hrev ↦
  minkowskiMatsumotoNorm_quarter_nonreversible (hrev (EuclideanSpace.single (2 : Fin 3) 1)).symm

/-- Strict asymmetry witness: `1 < reversibility (minkowskiMatsumotoNorm 2 (1 / 4))`. -/
theorem one_lt_reversibility_minkowskiMatsumotoNorm_quarter :
    1 < reversibility (minkowskiMatsumotoNorm 2 (1 / 4)) := by
  have hF : IsMinkowskiNorm (minkowskiMatsumotoNorm 2 (1 / 4)) :=
    (isMinkowskiNorm_minkowskiMatsumotoNorm_iff (n := 2) (by omega) (1 / 4)).mpr (by norm_num)
  exact lt_of_le_of_ne (hF.one_le_reversibility (by omega)) fun heq ↦
    not_isReversible_minkowskiMatsumotoNorm_quarter
      ((hF.reversibility_eq_one_iff (by omega)).mp heq.symm)

end ReversibilityEuclidean

/-! ### 2. Triangle Inequality and Dual Minkowski Norm Complements -/

section DualNormComplements

variable {n : ℕ}

private lemma indicatrix_nonempty {k : ℕ} {F : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hF : IsMinkowskiNorm F) : ({y : EuclideanSpace ℝ (Fin (k + 1)) | F y = 1}).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := exists_nonzero_euclidean (n := k + 1) (by omega)
  have hFy₀ : 0 < F y₀ := hF.pos_of_ne_zero hy₀
  exact ⟨(F y₀)⁻¹ • y₀, by
    rw [mem_ofPred_eq, hF.smul_pos (inv_pos.mpr hFy₀), inv_mul_cancel₀ hFy₀.ne']⟩

/-- **Triangle Inequality for Minkowski Norms.** Every Minkowski norm `F` on
`EuclideanSpace ℝ (Fin n)` is subadditive: `F (u + v) ≤ F u + F v`. -/
theorem IsMinkowskiNorm.add_le {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    (u v : EuclideanSpace ℝ (Fin n)) : F (u + v) ≤ F u + F v := by
  by_cases huv : u + v = 0
  · rw [huv, hF.map_zero]; exact add_nonneg (hF.nonneg u) (hF.nonneg v)
  have hFuv : 0 < F (u + v) := hF.pos_of_ne_zero huv
  have hsq : F (u + v) ^ 2 ≤ F (u + v) * (F u + F v) := by
    calc
      F (u + v) ^ 2 = ⟪legendreMap F (u + v), u + v⟫ := (hF.inner_legendreMap_self huv).symm
      _ = ⟪legendreMap F (u + v), u⟫ + ⟪legendreMap F (u + v), v⟫ := inner_add_right _ _ _
      _ ≤ F (u + v) * F u + F (u + v) * F v :=
        add_le_add (hF.inner_legendreMap_le huv u) (hF.inner_legendreMap_le huv v)
      _ = F (u + v) * (F u + F v) := by ring
  exact le_of_mul_le_mul_left (by simpa only [sq] using hsq) hFuv

/-- Two-sided Cauchy--Schwarz bound: `|⟪ξ, y⟫| ≤ dualNorm F ξ * max (F y) (F (-y))`. -/
theorem IsMinkowskiNorm.abs_inner_le_dualNorm_mul_max {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ y : EuclideanSpace ℝ (Fin n)) :
    |⟪ξ, y⟫| ≤ dualNorm F ξ * max (F y) (F (-y)) := by
  have hnn : 0 ≤ dualNorm F ξ := hF.dualNorm_nonneg ξ
  rw [abs_le]
  constructor
  · have hneg := hF.inner_le_dualNorm_mul ξ (-y)
    rw [inner_neg_right] at hneg
    have hmax : dualNorm F ξ * F (-y) ≤ dualNorm F ξ * max (F y) (F (-y)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hnn
    linarith
  · exact (hF.inner_le_dualNorm_mul ξ y).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hnn)

/-- Positive `1`-homogeneity of the dual Minkowski norm for nonnegative scalars. -/
theorem IsMinkowskiNorm.dualNorm_smul_nonneg {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm F (t • ξ) = t * dualNorm F ξ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact hF.dualNorm_pos_smul ht_pos ξ

/-- **Subadditivity (Triangle Inequality) of the Dual Norm.** -/
theorem IsMinkowskiNorm.dualNorm_add_le {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ η : EuclideanSpace ℝ (Fin n)) :
    dualNorm F (ξ + η) ≤ dualNorm F ξ + dualNorm F η := by
  cases n with
  | zero =>
    rw [Subsingleton.elim ξ 0, Subsingleton.elim η 0, add_zero, dualNorm_zero, add_zero]
  | succ k =>
    have hne := indicatrix_nonempty hF
    rw [dualNorm_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [inner_add_left]
    exact add_le_add (le_csSup (hF.dualNorm_bddAbove ξ) ⟨y, hy, rfl⟩)
      (le_csSup (hF.dualNorm_bddAbove η) ⟨y, hy, rfl⟩)

/-- Every dual Minkowski norm on `ℝⁿ` is globally continuous (in fact Lipschitz). -/
theorem IsMinkowskiNorm.continuous_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : Continuous (dualNorm F) := by
  obtain ⟨c₁, c₂, hc₁, hle, hb⟩ := hF.dualNorm_bounds
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hle
  rw [Metric.continuous_iff]
  intro ξ ε hε
  refine ⟨ε / c₂, div_pos hε hc₂, fun η hη ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : dualNorm F η - dualNorm F ξ ≤ c₂ * ‖η - ξ‖ := by
    have htri := hF.dualNorm_add_le ξ (η - ξ)
    rw [add_sub_cancel] at htri
    linarith [(hb (η - ξ)).2]
  have h2 : dualNorm F ξ - dualNorm F η ≤ c₂ * ‖ξ - η‖ := by
    have htri := hF.dualNorm_add_le η (ξ - η)
    rw [add_sub_cancel] at htri
    linarith [(hb (ξ - η)).2]
  rw [dist_eq_norm] at hη
  have hlt : c₂ * ‖η - ξ‖ < ε := (lt_div_iff₀' hc₂).mp hη
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- Homogeneous quotient representation of the dual norm:
`dualNorm F ξ = sSup ((fun y ↦ ⟪ξ, y⟫ / F y) '' {0}ᶜ)`. -/
theorem IsMinkowskiNorm.dualNorm_eq_sSup_div {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm F ξ =
      sSup ((fun y ↦ ⟪ξ, y⟫ / F y) '' ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  rw [dualNorm_def]
  congr 1
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := fun h0 ↦ by rw [mem_ofPred_eq, h0, hF.map_zero] at hy; norm_num at hy
    exact ⟨y, hy0, by dsimp only; rw [show F y = 1 from hy, div_one]⟩
  · rintro ⟨y, hy, rfl⟩
    have hFy : 0 < F y := hF.pos_of_ne_zero hy
    refine ⟨(F y)⁻¹ • y, ?_, ?_⟩
    · rw [mem_ofPred_eq, hF.smul_pos (inv_pos.mpr hFy), inv_mul_cancel₀ hFy.ne']
    · dsimp only; rw [real_inner_smul_right, inv_mul_eq_div]

end DualNormComplements

/-! ### 3. Inverse Legendre Scaling and the Finsler Gradient -/

section FinslerGradient

variable {n : ℕ}

/-- Positive `1`-homogeneity of the inverse Legendre map for nonnegative scalars. -/
theorem IsMinkowskiNorm.legendreInv_smul_nonneg {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreInv F (t • ξ) = t • legendreInv F ξ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact hF.legendreInv_pos_smul ht_pos ξ

/-- For the Euclidean norm, the inverse Legendre map is the identity. -/
theorem legendreInv_norm (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreInv (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ξ = ξ := by
  rw [isMinkowskiNorm_norm.legendreInv_eq_iff]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_legendreMap,
    show halfSq (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) = (1 / 2 : ℝ) • fun z ↦ ‖z‖ ^ 2 from
      funext fun _ ↦ by simp [halfSq_apply],
    fderiv_const_smul_field, fderiv_norm_sq]
  simp [smul_eq_mul]

/-- The *Finsler gradient* `∇_F f(x) = ℒ_{F_x}⁻¹(df_x)` of a scalar function `f` with respect to
a Finsler metric family `F` at `x`. -/
noncomputable def finslerGradient
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  legendreInv (F x) (gradient f x)

/-- Definitional formula for `FinslerGeometry.finslerGradient`. -/
theorem finslerGradient_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    finslerGradient F f x = legendreInv (F x) (gradient f x) := rfl

/-- Pointwise evaluation of `FinslerGeometry.finslerGradient`. -/
@[simp, grind =]
theorem finslerGradient_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    finslerGradient F f x = legendreInv (F x) (gradient f x) := rfl

/-- The Finsler length of `finslerGradient F f x` equals the dual norm of `gradient f x`. -/
theorem IsMinkowskiNorm.apply_finslerGradient
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    F x (finslerGradient F f x) = dualNorm (F x) (gradient f x) :=
  hFx.apply_legendreInv_eq_dualNorm (gradient f x)

/-- Uniqueness characterization of `finslerGradient F f x` via `legendreMap (F x)`. -/
theorem IsMinkowskiNorm.finslerGradient_eq_of_legendreMap
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hL : legendreMap (F x) v = gradient f x) :
    finslerGradient F f x = v := by
  rw [finslerGradient_apply, ← hL, hFx.legendreInv_legendreMap]

/-- At any critical point (`gradient f x = 0`), the Finsler gradient vanishes. -/
theorem finslerGradient_eq_zero_of_gradient_eq_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (h : gradient f x = 0) : finslerGradient F f x = 0 := by
  rw [finslerGradient_apply, h, legendreInv_zero]

/-- For the Euclidean metric `(x, y) ↦ ‖y‖`, `finslerGradient` coincides with the Euclidean
gradient. -/
theorem finslerGradient_euclidean (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finslerGradient (fun _ y ↦ ‖y‖) f x = gradient f x :=
  legendreInv_norm (gradient f x)

/-- **Finsler Gradient Directional Pairing Inequality.** For any vector `v`,
`⟪gradient f x, v⟫ ≤ F x (finslerGradient F f x) * F x v`. -/
theorem IsMinkowskiNorm.inner_gradient_le_apply_finslerGradient
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient f x, v⟫ ≤ F x (finslerGradient F f x) * F x v := by
  rw [hFx.apply_finslerGradient]
  exact hFx.inner_le_dualNorm_mul (gradient f x) v

/-- **Directional Derivative Bound via the Finsler Gradient.** For any `f : ℝⁿ → ℝ` and vector
`v : ℝⁿ`, `fderiv ℝ f x v ≤ F x (finslerGradient F f x) * F x v`. -/
theorem IsMinkowskiNorm.fderiv_apply_le_apply_finslerGradient
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f x v ≤ F x (finslerGradient F f x) * F x v := by
  have hgrad : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by simp [gradient]
  rw [← hgrad]
  exact hFx.inner_gradient_le_apply_finslerGradient f v

/-- **Two-Sided Directional Derivative Bound via the Finsler Gradient.** For any `f : ℝⁿ → ℝ` and
vector `v : ℝⁿ`, `|fderiv ℝ f x v| ≤ F x (finslerGradient F f x) * max (F x v) (F x (-v))`. -/
theorem IsMinkowskiNorm.abs_fderiv_apply_le_apply_finslerGradient_mul_max
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    |fderiv ℝ f x v| ≤ F x (finslerGradient F f x) * max (F x v) (F x (-v)) := by
  have hgrad : ⟪gradient f x, v⟫ = fderiv ℝ f x v := by simp [gradient]
  rw [← hgrad, hFx.apply_finslerGradient]
  exact hFx.abs_inner_le_dualNorm_mul_max (gradient f x) v

end FinslerGradient

end FinslerGeometry
