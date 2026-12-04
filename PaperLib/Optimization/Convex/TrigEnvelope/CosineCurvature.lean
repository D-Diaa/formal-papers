module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cosine Curvature Regimes and Tangent-Boundary Roots

Reusable curvature-classification and tangent-boundary infrastructure for `Real.cos` on intervals
`[L, U]` of length `U - L ≤ π`.

## Main definitions

- `PaperLib.Optimization.cosTangent`, `PaperLib.Optimization.cosSecant`,
  `PaperLib.Optimization.unifGrid`: cosine tangent line, secant chord, and uniform grid primitives.
- `PaperLib.Optimization.IsCosConvexConcave`, `PaperLib.Optimization.IsCosConcaveConvex`:
  convex-then-concave and concave-then-convex inflection-point predicates.
- `PaperLib.Optimization.cosUpperBoundRoot`, `PaperLib.Optimization.cosLowerBoundRoot`: unique
  upper- and lower-envelope tangent-boundary roots in the convex-then-concave inflection regime.

## Main results

- `PaperLib.Optimization.cosTangent_self`, `PaperLib.Optimization.cosTangent_neg`,
  `PaperLib.Optimization.cosSecant_left`, `PaperLib.Optimization.cosSecant_right`,
  `PaperLib.Optimization.cosSecant_neg`, `PaperLib.Optimization.unifGrid_mem_Icc`,
  `PaperLib.Optimization.unifGrid_zero`, `PaperLib.Optimization.unifGrid_last`,
  `PaperLib.Optimization.unifGrid_neg_rev`: endpoint, containment, and reflection symmetries.
- `PaperLib.Optimization.strictConcaveOn_cos_of_nonneg`,
  `PaperLib.Optimization.strictConvexOn_cos_of_nonpos`,
  `PaperLib.Optimization.cos_eq_zero_unique_of_sub_le_pi`,
  `PaperLib.Optimization.isCosConvexConcave_iff_sign`,
  `PaperLib.Optimization.isCosConcaveConvex_iff_sign`,
  `PaperLib.Optimization.isCosConcaveConvex_neg_iff`,
  `PaperLib.Optimization.cos_curvature_classification`, and mutual exclusivity lemmas: exhaustive
  four-regime curvature classification of `Real.cos` on `[L, U]` (`U - L ≤ π`).
- `PaperLib.Optimization.cos_le_cosTangent_of_concaveOn`,
  `PaperLib.Optimization.cosTangent_le_cos_of_convexOn`,
  `PaperLib.Optimization.cos_le_affine_of_convexOn`,
  `PaperLib.Optimization.affine_le_cos_of_concaveOn`,
  `PaperLib.Optimization.existsUnique_cosUpperBoundRoot`,
  `PaperLib.Optimization.cos_le_cosTangent_of_mem_Icc_cosUpperBoundRoot`,
  `PaperLib.Optimization.cos_le_cosSecant_of_convexConcave`,
  `PaperLib.Optimization.existsUnique_cosLowerBoundRoot`,
  `PaperLib.Optimization.cosTangent_le_cos_of_mem_Icc_cosLowerBoundRoot`,
  `PaperLib.Optimization.cosSecant_le_cos_of_convexConcave`,
  `PaperLib.Optimization.existsUnique_cosUpperBoundRoot_concaveConvex`,
  `PaperLib.Optimization.existsUnique_cosLowerBoundRoot_concaveConvex`: existence, uniqueness, and
  full-interval tangent and secant envelope inequalities across inflection points.

## References

- Mohit Tawarmalani and Nikolaos V. Sahinidis, *Convexification and Global Optimization in
  Continuous and Mixed-Integer Nonlinear Programming*, Springer, 2002,
  DOI `10.1007/978-1-4757-3532-1`, ISBN `9781441952356`.
- Barry Simon, *Convexity*, Cambridge University Press, 2011, DOI `10.1017/cbo9780511910135`.
- Hassan Hijazi, Carleton Coffrin, and Pascal Van Hentenryck, "Convex quadratic relaxations for
  mixed-integer nonlinear programs in power systems", *Mathematical Programming Computation* 9
  (2016), 321–367, DOI `10.1007/s12532-016-0112-z`.
- Carleton Coffrin, Hassan L. Hijazi, and Pascal Van Hentenryck, "The QC Relaxation: A Theoretical
  and Computational Study on Optimal Power Flow", *IEEE Transactions on Power Systems* 31 (2015),
  3008–3018, DOI `10.1109/tpwrs.2015.2463111`.
-/

public section

namespace PaperLib.Optimization

private lemma affine_combo_curv {a b m x₀ y₀ x₁ x₂ : ℝ} (hab : a + b = 1) :
    a * (m * (x₁ - x₀) + y₀) + b * (m * (x₂ - x₀) + y₀) =
      m * ((a * x₁ + b * x₂) - x₀) + y₀ := by
  calc
    a * (m * (x₁ - x₀) + y₀) + b * (m * (x₂ - x₀) + y₀)
        = m * (a * x₁ + b * x₂) + (a + b) * (y₀ - m * x₀) := by ring
    _ = m * ((a * x₁ + b * x₂) - x₀) + y₀ := by rw [hab]; ring

/-! ### Tangent, secant, and grid primitives -/

section Primitives

/-- Tangent line to `Real.cos` at point `t`, evaluated at `x`: `-sin t * (x - t) + cos t`. -/
@[expose] noncomputable def cosTangent (t x : ℝ) : ℝ := -Real.sin t * (x - t) + Real.cos t

/-- Definitional unfolding lemma for `cosTangent`. -/
theorem cosTangent_def (t x : ℝ) :
    cosTangent t x = -Real.sin t * (x - t) + Real.cos t :=
  rfl

/-- Evaluation of the cosine tangent line at the tangency point `t`. -/
@[simp, grind =]
theorem cosTangent_self (t : ℝ) : cosTangent t t = Real.cos t := by
  simp [cosTangent]

/-- Reflection symmetry of the cosine tangent line under negation of both point and argument. -/
theorem cosTangent_neg (t x : ℝ) : cosTangent (-t) (-x) = cosTangent t x := by
  simp only [cosTangent, Real.sin_neg, Real.cos_neg]; ring

/-- Secant chord of `Real.cos` joining `(L, cos L)` and `(U, cos U)`, evaluated at `x`. -/
@[expose] noncomputable def cosSecant (L U x : ℝ) : ℝ :=
  ((Real.cos U - Real.cos L) / (U - L)) * (x - L) + Real.cos L

/-- Definitional unfolding lemma for `cosSecant`. -/
theorem cosSecant_def (L U x : ℝ) :
    cosSecant L U x = ((Real.cos U - Real.cos L) / (U - L)) * (x - L) + Real.cos L :=
  rfl

/-- Evaluation of the cosine secant chord at its left endpoint `L`. -/
@[simp, grind =]
theorem cosSecant_left (L U : ℝ) : cosSecant L U L = Real.cos L := by
  simp [cosSecant]

/-- Evaluation of the cosine secant chord at its right endpoint `U` when `L ≠ U`. -/
theorem cosSecant_right {L U : ℝ} (h : L ≠ U) : cosSecant L U U = Real.cos U := by
  have hne : U - L ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [cosSecant]; field_simp; ring

/-- Reflection symmetry of the cosine secant chord under `x ↦ -x` and `[L, U] ↦ [-U, -L]`. -/
theorem cosSecant_neg (L U x : ℝ) : cosSecant (-U) (-L) (-x) = cosSecant L U x := by
  simp only [cosSecant, Real.cos_neg]
  by_cases h : U = L
  · subst h; simp
  · have h1 : -L - -U ≠ 0 := sub_ne_zero.mpr fun h' ↦ h (by linarith)
    have h2 : U - L ≠ 0 := sub_ne_zero.mpr h
    field_simp; ring

/-- Uniform grid of `Ntan` points on `[a, b]`; returns the midpoint `(a + b) / 2` when
`Ntan ≤ 1`, and endpoints `a`, `b` at indices `0` and `Ntan - 1` when `2 ≤ Ntan`. -/
@[expose] noncomputable def unifGrid (a b : ℝ) (Ntan : ℕ) (i : Fin Ntan) : ℝ :=
  if Ntan ≤ 1 then (a + b) / 2 else a + ((i : ℝ) / ((Ntan : ℝ) - 1)) * (b - a)

/-- Definitional unfolding lemma for `unifGrid`. -/
theorem unifGrid_def (a b : ℝ) (Ntan : ℕ) (i : Fin Ntan) :
    unifGrid a b Ntan i =
      if Ntan ≤ 1 then (a + b) / 2 else a + ((i : ℝ) / ((Ntan : ℝ) - 1)) * (b - a) :=
  rfl

/-- Every point of `unifGrid a b Ntan` lies in `[a, b]` whenever `a ≤ b`. -/
theorem unifGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) {Ntan : ℕ} (i : Fin Ntan) :
    unifGrid a b Ntan i ∈ Set.Icc a b := by
  rw [unifGrid_def]
  split_ifs with hN
  · exact ⟨by linarith, by linarith⟩
  · have hN2 : 2 ≤ Ntan := by omega
    have hden : (0 : ℝ) < (Ntan : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Ntan := by exact_mod_cast hN2
      linarith
    have hi_le : (i : ℝ) ≤ (Ntan : ℝ) - 1 := by
      have hi_cast : ((i : ℕ) : ℝ) ≤ ((Ntan - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_pred_of_lt i.isLt)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hi_cast
    have hratio0 : 0 ≤ (i : ℝ) / ((Ntan : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hden.le
    have hratio1 : (i : ℝ) / ((Ntan : ℝ) - 1) ≤ 1 := (div_le_one hden).mpr hi_le
    have _hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
    exact ⟨by nlinarith, by nlinarith⟩

/-- The initial point of `unifGrid a b Ntan` equals `a` whenever `2 ≤ Ntan`. -/
theorem unifGrid_zero (a b : ℝ) {Ntan : ℕ} (hN : 2 ≤ Ntan) :
    unifGrid a b Ntan ⟨0, by omega⟩ = a := by
  rw [unifGrid_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  simp

/-- The final point of `unifGrid a b Ntan` equals `b` whenever `2 ≤ Ntan`. -/
theorem unifGrid_last (a b : ℝ) {Ntan : ℕ} (hN : 2 ≤ Ntan) :
    unifGrid a b Ntan ⟨Ntan - 1, by omega⟩ = b := by
  rw [unifGrid_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hden : (Ntan : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Ntan := by exact_mod_cast hN
    linarith
  have hcast : ((Ntan - 1 : ℕ) : ℝ) = (Ntan : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [hcast, div_self hden, one_mul]; ring

/-- Reversal symmetry of `unifGrid` under negation of the interval endpoints. -/
theorem unifGrid_neg_rev (a b : ℝ) {Ntan : ℕ} (i : Fin Ntan) :
    -unifGrid (-b) (-a) Ntan i.rev = unifGrid a b Ntan i := by
  rw [unifGrid_def, unifGrid_def]
  split_ifs with hN
  · ring
  · have hN2 : 2 ≤ Ntan := by omega
    have hden : (Ntan : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ Ntan := by exact_mod_cast hN2
      linarith
    have hrev : ((i.rev : ℕ) : ℝ) = (Ntan : ℝ) - 1 - (i : ℝ) := by
      rw [Fin.val_rev, show Ntan - (i.val + 1) = Ntan - 1 - i.val by omega,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hrev]; field_simp; ring

end Primitives

/-! ### Four-regime curvature classification -/

section CurvatureClassification

private lemma iter_deriv_two_cos (x : ℝ) : deriv^[2] Real.cos x = -Real.cos x := by
  have h1 : deriv Real.cos = fun y ↦ -Real.sin y :=
    funext fun y ↦ (Real.hasDerivAt_cos y).deriv
  change deriv (deriv Real.cos) x = -Real.cos x
  rw [h1]
  exact (Real.hasDerivAt_sin x).neg.deriv

private lemma cos_eq_neg_sin_mul_sin_sub {r : ℝ} (hcr : Real.cos r = 0) (x : ℝ) :
    Real.cos x = -Real.sin r * Real.sin (x - r) := by
  conv_lhs => rw [show x = r + (x - r) by ring, Real.cos_add, hcr]
  ring

private lemma sin_eq_neg_one_or_one_of_cos_eq_zero {r : ℝ} (hcr : Real.cos r = 0) :
    Real.sin r = -1 ∨ Real.sin r = 1 := by
  have h := Real.sin_sq_add_cos_sq r
  rw [hcr, zero_pow two_ne_zero, add_zero] at h
  exact (sq_eq_one_iff.mp h).symm

/-- Any two zeros of `Real.cos` inside `(L, U)` coincide when `U - L ≤ π`. -/
theorem cos_eq_zero_unique_of_sub_le_pi {L U r₁ r₂ : ℝ} (hpi : U - L ≤ Real.pi)
    (hr₁ : r₁ ∈ Set.Ioo L U) (hr₂ : r₂ ∈ Set.Ioo L U)
    (h₁ : Real.cos r₁ = 0) (h₂ : Real.cos r₂ = 0) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hcos := cos_eq_neg_sin_mul_sin_sub h₁ r₂
    rw [h₂] at hcos
    have hsin1 : Real.sin r₁ ≠ 0 := by
      rcases sin_eq_neg_one_or_one_of_cos_eq_zero h₁ with hs | hs <;> simp [hs]
    have hsin2 : Real.sin (r₂ - r₁) = 0 := by
      rcases mul_eq_zero.mp hcos.symm with h | h
      · exact absurd (neg_eq_zero.mp h) hsin1
      · exact h
    exact absurd hsin2 (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
      (by linarith [hr₁.1, hr₂.2])).ne'
  · rfl
  · have hcos := cos_eq_neg_sin_mul_sin_sub h₂ r₁
    rw [h₁] at hcos
    have hsin2 : Real.sin r₂ ≠ 0 := by
      rcases sin_eq_neg_one_or_one_of_cos_eq_zero h₂ with hs | hs <;> simp [hs]
    have hsin1 : Real.sin (r₁ - r₂) = 0 := by
      rcases mul_eq_zero.mp hcos.symm with h | h
      · exact absurd (neg_eq_zero.mp h) hsin2
      · exact h
    exact absurd hsin1 (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt)
      (by linarith [hr₂.1, hr₁.2])).ne'

private lemma cos_pos_of_nonneg_on_Ioo {L U x : ℝ} (hpi : U - L ≤ Real.pi)
    (hnonneg : ∀ t ∈ Set.Icc L U, 0 ≤ Real.cos t) (hx : x ∈ Set.Ioo L U) :
    0 < Real.cos x := by
  refine (hnonneg x ⟨hx.1.le, hx.2.le⟩).lt_of_ne' fun hzero ↦ ?_
  rcases sin_eq_neg_one_or_one_of_cos_eq_zero hzero with hsin | hsin
  · set y : ℝ := (L + x) / 2
    have hy_cos : Real.cos y = -Real.sin (x - y) := by
      rw [cos_eq_neg_sin_mul_sin_sub hzero y, hsin, show y - x = -(x - y) by ring, Real.sin_neg]
      ring
    have hpos : 0 < Real.sin (x - y) :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp only [y]; linarith [hx.1])
        (by dsimp only [y]; linarith [hx.1, hx.2])
    have hy : y ∈ Set.Icc L U :=
      ⟨by dsimp only [y]; linarith [hx.1, hx.2], by dsimp only [y]; linarith [hx.1, hx.2]⟩
    linarith [hnonneg y hy]
  · set y : ℝ := (x + U) / 2
    have hy_cos : Real.cos y = -Real.sin (y - x) := by
      rw [cos_eq_neg_sin_mul_sin_sub hzero y, hsin]; ring
    have hpos : 0 < Real.sin (y - x) :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp only [y]; linarith [hx.2])
        (by dsimp only [y]; linarith [hx.1, hx.2])
    have hy : y ∈ Set.Icc L U :=
      ⟨by dsimp only [y]; linarith [hx.1, hx.2], by dsimp only [y]; linarith [hx.1, hx.2]⟩
    linarith [hnonneg y hy]

private lemma cos_neg_of_nonpos_on_Ioo {L U x : ℝ} (hpi : U - L ≤ Real.pi)
    (hnonpos : ∀ t ∈ Set.Icc L U, Real.cos t ≤ 0) (hx : x ∈ Set.Ioo L U) :
    Real.cos x < 0 := by
  have hnonneg : ∀ t ∈ Set.Icc (L + Real.pi) (U + Real.pi), 0 ≤ Real.cos t := fun t ht ↦ by
    have h := hnonpos (t - Real.pi) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcos : Real.cos (t - Real.pi) = -Real.cos t := by rw [Real.cos_sub_pi]
    linarith
  have hpos := cos_pos_of_nonneg_on_Ioo (L := L + Real.pi) (U := U + Real.pi) (x := x + Real.pi)
    (by linarith) hnonneg ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Real.cos_add_pi] at hpos
  linarith

/-- `Real.cos` is strictly concave on any interval `[L, U]` of length `≤ π` on which `0 ≤ cos`. -/
theorem strictConcaveOn_cos_of_nonneg {L U : ℝ} (hLU : L ≤ U) (hpi : U - L ≤ Real.pi)
    (hnonneg : ∀ t ∈ Set.Icc L U, 0 ≤ Real.cos t) :
    StrictConcaveOn ℝ (Set.Icc L U) Real.cos := by
  rcases eq_or_lt_of_le hLU with rfl | _hlt
  · exact ⟨convex_Icc L L, fun x hx y hy hxy ↦
      absurd (by linarith [hx.1, hx.2, hy.1, hy.2]) hxy⟩
  · refine strictConcaveOn_of_deriv2_neg (convex_Icc L U) Real.continuous_cos.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [iter_deriv_two_cos]
    exact neg_lt_zero.mpr (cos_pos_of_nonneg_on_Ioo hpi hnonneg hx)

/-- `Real.cos` is strictly convex on any interval `[L, U]` of length `≤ π` on which `cos ≤ 0`. -/
theorem strictConvexOn_cos_of_nonpos {L U : ℝ} (hLU : L ≤ U) (hpi : U - L ≤ Real.pi)
    (hnonpos : ∀ t ∈ Set.Icc L U, Real.cos t ≤ 0) :
    StrictConvexOn ℝ (Set.Icc L U) Real.cos := by
  rcases eq_or_lt_of_le hLU with rfl | _hlt
  · exact ⟨convex_Icc L L, fun x hx y hy hxy ↦
      absurd (by linarith [hx.1, hx.2, hy.1, hy.2]) hxy⟩
  · refine strictConvexOn_of_deriv2_pos (convex_Icc L U) Real.continuous_cos.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [iter_deriv_two_cos]
    exact neg_pos.mpr (cos_neg_of_nonpos_on_Ioo hpi hnonpos hx)

/-- Convex-then-concave inflection regime for `Real.cos` on `[L, U]` with interior root `r`:
`r ∈ (L, U)`, `cos r = 0`, and `sin r = -1`. -/
@[expose] def IsCosConvexConcave (L U r : ℝ) : Prop :=
  r ∈ Set.Ioo L U ∧ Real.cos r = 0 ∧ Real.sin r = -1

/-- Definitional unfolding lemma for `IsCosConvexConcave`. -/
theorem isCosConvexConcave_def (L U r : ℝ) :
    IsCosConvexConcave L U r = (r ∈ Set.Ioo L U ∧ Real.cos r = 0 ∧ Real.sin r = -1) :=
  rfl

/-- Logical equivalence unfolding `IsCosConvexConcave`. -/
@[grind =]
theorem isCosConvexConcave_iff (L U r : ℝ) :
    IsCosConvexConcave L U r ↔ r ∈ Set.Ioo L U ∧ Real.cos r = 0 ∧ Real.sin r = -1 :=
  Iff.rfl

/-- Concave-then-convex inflection regime for `Real.cos` on `[L, U]` with interior root `r`:
`r ∈ (L, U)`, `cos r = 0`, and `sin r = 1`. -/
@[expose] def IsCosConcaveConvex (L U r : ℝ) : Prop :=
  r ∈ Set.Ioo L U ∧ Real.cos r = 0 ∧ Real.sin r = 1

/-- Definitional unfolding lemma for `IsCosConcaveConvex`. -/
theorem isCosConcaveConvex_def (L U r : ℝ) :
    IsCosConcaveConvex L U r = (r ∈ Set.Ioo L U ∧ Real.cos r = 0 ∧ Real.sin r = 1) :=
  rfl

/-- Logical equivalence unfolding `IsCosConcaveConvex`. -/
@[grind =]
theorem isCosConcaveConvex_iff (L U r : ℝ) :
    IsCosConcaveConvex L U r ↔ r ∈ Set.Ioo L U ∧ Real.cos r = 0 ∧ Real.sin r = 1 :=
  Iff.rfl

/-- Reflection equivalence between concave-then-convex and convex-then-concave regimes. -/
theorem isCosConcaveConvex_neg_iff (L U r : ℝ) :
    IsCosConcaveConvex L U r ↔ IsCosConvexConcave (-U) (-L) (-r) := by
  simp only [isCosConcaveConvex_iff, isCosConvexConcave_iff, Set.mem_Ioo, Real.cos_neg,
    Real.sin_neg]
  exact ⟨fun ⟨⟨_h1, _h2⟩, h3, _h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩,
    fun ⟨⟨_h1, _h2⟩, h3, _h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩⟩

/-- In the convex-then-concave regime (`U - L ≤ π`), `cos x ≤ 0` on `[L, r]`. -/
theorem IsCosConvexConcave.cos_nonpos_left {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) {x : ℝ} (hx : x ∈ Set.Icc L r) :
    Real.cos x ≤ 0 := by
  rw [cos_eq_neg_sin_mul_sin_sub hcc.2.1 x, hcc.2.2, show x - r = -(r - x) by ring, Real.sin_neg]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.2)
    (by linarith [hx.1, hcc.1.2])
  linarith

/-- In the convex-then-concave regime (`U - L ≤ π`), `0 ≤ cos x` on `[r, U]`. -/
theorem IsCosConvexConcave.cos_nonneg_right {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) {x : ℝ} (hx : x ∈ Set.Icc r U) :
    0 ≤ Real.cos x := by
  rw [cos_eq_neg_sin_mul_sin_sub hcc.2.1 x, hcc.2.2]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1)
    (by linarith [hx.2, hcc.1.1])
  linarith

/-- Strict convexity of `Real.cos` on `[L, r]` in the convex-then-concave regime. -/
theorem IsCosConvexConcave.strictConvexOn_left {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) :
    StrictConvexOn ℝ (Set.Icc L r) Real.cos :=
  strictConvexOn_cos_of_nonpos hcc.1.1.le (by linarith [hcc.1.2])
    fun _ hx ↦ hcc.cos_nonpos_left hpi hx

/-- Strict concavity of `Real.cos` on `[r, U]` in the convex-then-concave regime. -/
theorem IsCosConvexConcave.strictConcaveOn_right {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) :
    StrictConcaveOn ℝ (Set.Icc r U) Real.cos :=
  strictConcaveOn_cos_of_nonneg hcc.1.2.le (by linarith [hcc.1.1])
    fun _ hx ↦ hcc.cos_nonneg_right hpi hx

/-- Sign characterization of `IsCosConvexConcave` when `U - L ≤ π`. -/
theorem isCosConvexConcave_iff_sign {L U r : ℝ} (hpi : U - L ≤ Real.pi) :
    IsCosConvexConcave L U r ↔
      r ∈ Set.Ioo L U ∧ Real.cos r = 0 ∧
      (∀ x ∈ Set.Icc L r, Real.cos x ≤ 0) ∧ (∀ x ∈ Set.Icc r U, 0 ≤ Real.cos x) := by
  constructor
  · intro hcc
    exact ⟨hcc.1, hcc.2.1, fun _ hx ↦ hcc.cos_nonpos_left hpi hx,
      fun _ hx ↦ hcc.cos_nonneg_right hpi hx⟩
  · rintro ⟨hr, hcr, _, hge⟩
    refine ⟨hr, hcr, ?_⟩
    rcases sin_eq_neg_one_or_one_of_cos_eq_zero hcr with hs | hs
    · exact hs
    · exfalso
      set y : ℝ := (r + U) / 2
      have hcy : Real.cos y = -Real.sin (y - r) := by
        rw [cos_eq_neg_sin_mul_sin_sub hcr y, hs]; ring
      have hpos : 0 < Real.sin (y - r) :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp only [y]; linarith [hr.2])
          (by dsimp only [y]; linarith [hr.1, hr.2])
      linarith [hge y ⟨by dsimp only [y]; linarith [hr.2], by dsimp only [y]; linarith [hr.2]⟩]

/-- Sign characterization of `IsCosConcaveConvex` when `U - L ≤ π`. -/
theorem isCosConcaveConvex_iff_sign {L U r : ℝ} (hpi : U - L ≤ Real.pi) :
    IsCosConcaveConvex L U r ↔
      r ∈ Set.Ioo L U ∧ Real.cos r = 0 ∧
      (∀ x ∈ Set.Icc L r, 0 ≤ Real.cos x) ∧ (∀ x ∈ Set.Icc r U, Real.cos x ≤ 0) := by
  rw [isCosConcaveConvex_neg_iff, isCosConvexConcave_iff_sign (by linarith)]
  constructor
  · rintro ⟨⟨h1, h2⟩, hcr, hle, hge⟩
    refine ⟨⟨by linarith, by linarith⟩, by simpa using hcr,
      fun x hx ↦ by simpa using hge (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun x hx ↦ by simpa using hle (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  · rintro ⟨⟨h1, h2⟩, hcr, hge, hle⟩
    refine ⟨⟨by linarith, by linarith⟩, by simpa using hcr,
      fun x hx ↦ by simpa using hle (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      fun x hx ↦ by simpa using hge (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩

/-- Exhaustive four-regime curvature classification of `Real.cos` on `[L, U]` for
`U - L ≤ π`. -/
theorem cos_curvature_classification {L U : ℝ} (hpi : U - L ≤ Real.pi) :
    (∀ x ∈ Set.Icc L U, 0 ≤ Real.cos x) ∨
    (∀ x ∈ Set.Icc L U, Real.cos x ≤ 0) ∨
    (∃! r, IsCosConvexConcave L U r) ∨
    (∃! r, IsCosConcaveConvex L U r) := by
  by_cases hzero : ∃ r ∈ Set.Ioo L U, Real.cos r = 0
  · obtain ⟨r, hr, hcr⟩ := hzero
    rcases sin_eq_neg_one_or_one_of_cos_eq_zero hcr with hsin | hsin
    · exact Or.inr <| Or.inr <| Or.inl ⟨r, ⟨hr, hcr, hsin⟩,
        fun r' hr' ↦ (cos_eq_zero_unique_of_sub_le_pi hpi hr hr'.1 hcr hr'.2.1).symm⟩
    · exact Or.inr <| Or.inr <| Or.inr ⟨r, ⟨hr, hcr, hsin⟩,
        fun r' hr' ↦ (cos_eq_zero_unique_of_sub_le_pi hpi hr hr'.1 hcr hr'.2.1).symm⟩
  · by_cases hpos : ∀ x ∈ Set.Icc L U, 0 ≤ Real.cos x
    · exact Or.inl hpos
    · by_cases hneg : ∀ x ∈ Set.Icc L U, Real.cos x ≤ 0
      · exact Or.inr (Or.inl hneg)
      · exfalso
        push Not at hpos hneg
        obtain ⟨a, ha, hca⟩ := hpos
        obtain ⟨b, hb, hcb⟩ := hneg
        have hne : a ≠ b := fun h ↦ by subst h; linarith
        rcases lt_or_gt_of_ne hne with hab | hba
        · obtain ⟨r, hr_mem, hcr⟩ := intermediate_value_Icc hab.le
            Real.continuous_cos.continuousOn ⟨hca.le, hcb.le⟩
          exact hzero ⟨r, ⟨ha.1.trans_lt (lt_of_le_of_ne hr_mem.1 fun h ↦ by subst h; linarith),
            (lt_of_le_of_ne hr_mem.2 fun h ↦ by subst h; linarith).trans_le hb.2⟩, hcr⟩
        · obtain ⟨r, hr_mem, hcr⟩ := intermediate_value_Icc' hba.le
            Real.continuous_cos.continuousOn ⟨hca.le, hcb.le⟩
          exact hzero ⟨r, ⟨hb.1.trans_lt (lt_of_le_of_ne hr_mem.1 fun h ↦ by subst h; linarith),
            (lt_of_le_of_ne hr_mem.2 fun h ↦ by subst h; linarith).trans_le ha.2⟩, hcr⟩

/-- Mutual exclusivity between the `0 ≤ cos` and `cos ≤ 0` regimes on `[L, U]` (`L < U`). -/
theorem not_cos_nonneg_and_nonpos {L U : ℝ} (hLU : L < U) (hpi : U - L ≤ Real.pi)
    (h1 : ∀ x ∈ Set.Icc L U, 0 ≤ Real.cos x) (h2 : ∀ x ∈ Set.Icc L U, Real.cos x ≤ 0) :
    False := by
  set m : ℝ := (L + U) / 2
  have hm : m ∈ Set.Ioo L U := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hpos := cos_pos_of_nonneg_on_Ioo hpi h1 hm
  linarith [h2 m ⟨hm.1.le, hm.2.le⟩]

/-- Mutual exclusivity between `0 ≤ cos` everywhere and `IsCosConvexConcave`. -/
theorem not_cos_nonneg_of_isCosConvexConcave {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (h1 : ∀ x ∈ Set.Icc L U, 0 ≤ Real.cos x) (hcc : IsCosConvexConcave L U r) : False := by
  set y : ℝ := (L + r) / 2
  have hy_oo : y ∈ Set.Ioo L r :=
    ⟨by dsimp only [y]; linarith [hcc.1.1], by dsimp only [y]; linarith [hcc.1.1]⟩
  have hneg := cos_neg_of_nonpos_on_Ioo (by linarith [hcc.1.2])
    (fun _ hx ↦ hcc.cos_nonpos_left hpi hx) hy_oo
  linarith [h1 y ⟨hy_oo.1.le, hy_oo.2.le.trans hcc.1.2.le⟩]

/-- Mutual exclusivity between `cos ≤ 0` everywhere and `IsCosConvexConcave`. -/
theorem not_cos_nonpos_of_isCosConvexConcave {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (h1 : ∀ x ∈ Set.Icc L U, Real.cos x ≤ 0) (hcc : IsCosConvexConcave L U r) : False := by
  set y : ℝ := (r + U) / 2
  have hy_oo : y ∈ Set.Ioo r U :=
    ⟨by dsimp only [y]; linarith [hcc.1.2], by dsimp only [y]; linarith [hcc.1.2]⟩
  have hpos := cos_pos_of_nonneg_on_Ioo (by linarith [hcc.1.1])
    (fun _ hx ↦ hcc.cos_nonneg_right hpi hx) hy_oo
  linarith [h1 y ⟨hcc.1.1.le.trans hy_oo.1.le, hy_oo.2.le⟩]

/-- Mutual exclusivity between `IsCosConvexConcave` and `IsCosConcaveConvex`. -/
theorem not_isCosConvexConcave_and_concaveConvex {L U r₁ r₂ : ℝ} (hpi : U - L ≤ Real.pi)
    (h1 : IsCosConvexConcave L U r₁) (h2 : IsCosConcaveConvex L U r₂) : False := by
  have heq := cos_eq_zero_unique_of_sub_le_pi hpi h1.1 h2.1 h1.2.1 h2.2.1
  subst heq; linarith [h1.2.2, h2.2.2]

end CurvatureClassification

/-! ### Tangent-root boundaries and inflection-regime bounds -/

section RootsAndBounds

/-- On any set `S` where `Real.cos` is concave, every tangent line `cosTangent t x` bounds
`Real.cos x` from above. -/
theorem cos_le_cosTangent_of_concaveOn {S : Set ℝ} (hc : ConcaveOn ℝ S Real.cos)
    {t x : ℝ} (ht : t ∈ S) (hx : x ∈ S) : Real.cos x ≤ cosTangent t x := by
  rw [cosTangent_def]
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hs := hc.le_slope_of_hasDerivAt hx ht hlt (Real.hasDerivAt_cos t)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hs; linarith
  · simp
  · have hs := hc.slope_le_of_hasDerivAt ht hx hgt (Real.hasDerivAt_cos t)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hs; linarith

private lemma cos_lt_cosTangent_of_strictConcaveOn {S : Set ℝ}
    (hc : StrictConcaveOn ℝ S Real.cos) {t x : ℝ} (ht : t ∈ S) (hx : x ∈ S) (hne : x ≠ t) :
    Real.cos x < cosTangent t x := by
  rw [cosTangent_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := hc.lt_slope_of_hasDerivAt hx ht hlt (Real.hasDerivAt_cos t)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hs; linarith
  · have hs := hc.slope_lt_of_hasDerivAt ht hx hgt (Real.hasDerivAt_cos t)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hs; linarith

/-- On any set `S` where `Real.cos` is convex, every tangent line `cosTangent t x` bounds
`Real.cos x` from below. -/
theorem cosTangent_le_cos_of_convexOn {S : Set ℝ} (hc : ConvexOn ℝ S Real.cos)
    {t x : ℝ} (ht : t ∈ S) (hx : x ∈ S) : cosTangent t x ≤ Real.cos x := by
  rw [cosTangent_def]
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hs := hc.slope_le_of_hasDerivAt hx ht hlt (Real.hasDerivAt_cos t)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs; linarith
  · simp
  · have hs := hc.le_slope_of_hasDerivAt ht hx hgt (Real.hasDerivAt_cos t)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hs; linarith

private lemma cosTangent_lt_cos_of_strictConvexOn {S : Set ℝ}
    (hc : StrictConvexOn ℝ S Real.cos) {t x : ℝ} (ht : t ∈ S) (hx : x ∈ S) (hne : x ≠ t) :
    cosTangent t x < Real.cos x := by
  rw [cosTangent_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := hc.slope_lt_of_hasDerivAt hx ht hlt (Real.hasDerivAt_cos t)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hs; linarith
  · have hs := hc.lt_slope_of_hasDerivAt ht hx hgt (Real.hasDerivAt_cos t)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hs; linarith

/-- Endpoint affine majorization on `[a, b]` when `Real.cos` is convex on `[a, b]`. -/
theorem cos_le_affine_of_convexOn {a b m x₀ y₀ : ℝ} (hab : a ≤ b)
    (hc : ConvexOn ℝ (Set.Icc a b) Real.cos)
    (ha : Real.cos a ≤ m * (a - x₀) + y₀) (hb : Real.cos b ≤ m * (b - x₀) + y₀)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : Real.cos x ≤ m * (x - x₀) + y₀ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · obtain rfl : x = a := by linarith [hx.1, hx.2]
    exact ha
  · set t : ℝ := (x - a) / (b - a)
    have hdiff : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hx.2 a)
    have hcombo : (1 - t) • a + t • b = x := by simp only [smul_eq_mul, t]; field_simp; ring
    have hconv := hc.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0
      (sub_add_cancel 1 t)
    rw [hcombo] at hconv
    have hid := affine_combo_curv (m := m) (x₀ := x₀) (y₀ := y₀) (x₁ := a) (x₂ := b)
      (sub_add_cancel 1 t)
    rw [show (1 - t) * a + t * b = x by simpa [smul_eq_mul] using hcombo] at hid
    simp only [smul_eq_mul] at hconv
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht1), mul_le_mul_of_nonneg_left hb ht0]

/-- Endpoint affine minorization on `[a, b]` when `Real.cos` is concave on `[a, b]`. -/
theorem affine_le_cos_of_concaveOn {a b m x₀ y₀ : ℝ} (hab : a ≤ b)
    (hc : ConcaveOn ℝ (Set.Icc a b) Real.cos)
    (ha : m * (a - x₀) + y₀ ≤ Real.cos a) (hb : m * (b - x₀) + y₀ ≤ Real.cos b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : m * (x - x₀) + y₀ ≤ Real.cos x := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · obtain rfl : x = a := by linarith [hx.1, hx.2]
    exact ha
  · set t : ℝ := (x - a) / (b - a)
    have hdiff : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hx.2 a)
    have hcombo : (1 - t) • a + t • b = x := by simp only [smul_eq_mul, t]; field_simp; ring
    have hconc := hc.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0
      (sub_add_cancel 1 t)
    rw [hcombo] at hconc
    have hid := affine_combo_curv (m := m) (x₀ := x₀) (y₀ := y₀) (x₁ := a) (x₂ := b)
      (sub_add_cancel 1 t)
    rw [show (1 - t) * a + t * b = x by simpa [smul_eq_mul] using hcombo] at hid
    simp only [smul_eq_mul] at hconc
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht1), mul_le_mul_of_nonneg_left hb ht0]

private lemma strictMonoOn_cosTangent_left {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) :
    StrictMonoOn (fun t ↦ cosTangent t L) (Set.Icc r U) := by
  have hconc := hcc.strictConcaveOn_right hpi
  have hanti := hconc.strictAntiOn_deriv fun y _ ↦ Real.differentiableAt_cos
  intro t₁ ht₁ t₂ ht₂ hlt
  have htan := cos_lt_cosTangent_of_strictConcaveOn hconc ht₂ ht₁ hlt.ne
  have hderiv : -Real.sin t₂ < -Real.sin t₁ := by
    have hd := hanti ht₁ ht₂ hlt
    rwa [(Real.hasDerivAt_cos t₁).deriv, (Real.hasDerivAt_cos t₂).deriv] at hd
  have hmul := mul_lt_mul_of_neg_right hderiv (by linarith [hcc.1.1, ht₁.1] : L - t₁ < 0)
  have hexp2 : cosTangent t₂ L = cosTangent t₂ t₁ + (-Real.sin t₂) * (L - t₁) := by
    simp only [cosTangent]; ring
  have hexp1 : cosTangent t₁ L = Real.cos t₁ + (-Real.sin t₁) * (L - t₁) := by
    simp only [cosTangent]; ring
  linarith

private lemma strictMonoOn_cosTangent_right {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) :
    StrictMonoOn (fun t ↦ cosTangent t U) (Set.Icc L r) := by
  have hconv := hcc.strictConvexOn_left hpi
  have hmono := hconv.strictMonoOn_deriv fun y _ ↦ Real.differentiableAt_cos
  intro t₁ ht₁ t₂ ht₂ hlt
  have htan := cosTangent_lt_cos_of_strictConvexOn hconv ht₁ ht₂ hlt.ne'
  have hderiv : -Real.sin t₁ < -Real.sin t₂ := by
    have hd := hmono ht₁ ht₂ hlt
    rwa [(Real.hasDerivAt_cos t₁).deriv, (Real.hasDerivAt_cos t₂).deriv] at hd
  have hmul := mul_lt_mul_of_pos_right hderiv (by linarith [hcc.1.2, ht₂.2] : 0 < U - t₂)
  have hexp1 : cosTangent t₁ U = cosTangent t₁ t₂ + (-Real.sin t₁) * (U - t₂) := by
    simp only [cosTangent]; ring
  have hexp2 : cosTangent t₂ U = Real.cos t₂ + (-Real.sin t₂) * (U - t₂) := by
    simp only [cosTangent]; ring
  linarith

/-- In the convex-then-concave regime (`U - L ≤ π`), if `cos L ≤ cosTangent U L`, there exists
a unique tangent root `Rhi ∈ (r, U]` satisfying `cosTangent Rhi L = cos L`. -/
theorem existsUnique_cosUpperBoundRoot {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hUL : Real.cos L ≤ cosTangent U L) :
    ∃! Rhi, Rhi ∈ Set.Ioc r U ∧ cosTangent Rhi L = Real.cos L := by
  have hconv := hcc.strictConvexOn_left hpi
  have hr_lt : cosTangent r L < Real.cos L :=
    cosTangent_lt_cos_of_strictConvexOn hconv ⟨hcc.1.1.le, le_rfl⟩ ⟨le_rfl, hcc.1.1.le⟩ hcc.1.1.ne
  have hcont : ContinuousOn (fun t ↦ cosTangent t L) (Set.Icc r U) := by
    unfold cosTangent; fun_prop
  obtain ⟨Rhi, hRhi_mem, hRhi_eq⟩ := intermediate_value_Icc hcc.1.2.le hcont ⟨hr_lt.le, hUL⟩
  have hRhi_ne : Rhi ≠ r := fun h ↦ by subst h; linarith
  have hmono := strictMonoOn_cosTangent_left hpi hcc
  refine ⟨Rhi, ⟨⟨lt_of_le_of_ne hRhi_mem.1 hRhi_ne.symm, hRhi_mem.2⟩, hRhi_eq⟩, fun R' hR' ↦ ?_⟩
  rcases lt_trichotomy R' Rhi with hlt | rfl | hgt
  · exact absurd (hR'.2.trans hRhi_eq.symm) (hmono ⟨hR'.1.1.le, hR'.1.2⟩ hRhi_mem hlt).ne
  · rfl
  · exact absurd (hRhi_eq.trans hR'.2.symm) (hmono hRhi_mem ⟨hR'.1.1.le, hR'.1.2⟩ hgt).ne

/-- Unique upper-envelope tangent boundary root `Rhi ∈ (r, U]` in the convex-then-concave regime
when `cos L ≤ cosTangent U L`. -/
@[expose] noncomputable def cosUpperBoundRoot {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hUL : Real.cos L ≤ cosTangent U L) : ℝ :=
  Classical.choose (existsUnique_cosUpperBoundRoot hpi hcc hUL).exists

/-- Membership of `cosUpperBoundRoot` in `(r, U]`. -/
theorem cosUpperBoundRoot_mem {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hUL : Real.cos L ≤ cosTangent U L) :
    cosUpperBoundRoot hpi hcc hUL ∈ Set.Ioc r U :=
  (Classical.choose_spec (existsUnique_cosUpperBoundRoot hpi hcc hUL).exists).1

/-- Defining tangent equation `cosTangent Rhi L = cos L` for `cosUpperBoundRoot`. -/
theorem cosUpperBoundRoot_spec {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hUL : Real.cos L ≤ cosTangent U L) :
    cosTangent (cosUpperBoundRoot hpi hcc hUL) L = Real.cos L :=
  (Classical.choose_spec (existsUnique_cosUpperBoundRoot hpi hcc hUL).exists).2

/-- Uniqueness equality characterizing `cosUpperBoundRoot`. -/
theorem cosUpperBoundRoot_eq {L U r Rhi : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hUL : Real.cos L ≤ cosTangent U L)
    (hmem : Rhi ∈ Set.Ioc r U) (heq : cosTangent Rhi L = Real.cos L) :
    Rhi = cosUpperBoundRoot hpi hcc hUL :=
  (existsUnique_cosUpperBoundRoot hpi hcc hUL).unique ⟨hmem, heq⟩
    ⟨cosUpperBoundRoot_mem hpi hcc hUL, cosUpperBoundRoot_spec hpi hcc hUL⟩

/-- Every tangent line at `t ∈ [cosUpperBoundRoot, U]` bounds `Real.cos` from above across
`[L, U]` in the convex-then-concave regime. -/
theorem cos_le_cosTangent_of_mem_Icc_cosUpperBoundRoot {L U r t x : ℝ}
    (hpi : U - L ≤ Real.pi) (hcc : IsCosConvexConcave L U r) (hUL : Real.cos L ≤ cosTangent U L)
    (ht : t ∈ Set.Icc (cosUpperBoundRoot hpi hcc hUL) U) (hx : x ∈ Set.Icc L U) :
    Real.cos x ≤ cosTangent t x := by
  set Rhi := cosUpperBoundRoot hpi hcc hUL
  have hRhi_mem := cosUpperBoundRoot_mem hpi hcc hUL
  have hRhi_eq := cosUpperBoundRoot_spec hpi hcc hUL
  have hconc := (hcc.strictConcaveOn_right hpi).concaveOn
  have hconv := (hcc.strictConvexOn_left hpi).convexOn
  rcases le_or_gt r x with hrx | hxr
  · exact cos_le_cosTangent_of_concaveOn hconc ⟨hRhi_mem.1.le.trans ht.1, ht.2⟩ ⟨hrx, hx.2⟩
  · have hr_bd := cos_le_cosTangent_of_concaveOn hconc ⟨hRhi_mem.1.le, hRhi_mem.2⟩
      ⟨le_rfl, hcc.1.2.le⟩
    have hcos_x : Real.cos x ≤ cosTangent Rhi x :=
      cos_le_affine_of_convexOn hcc.1.1.le hconv hRhi_eq.ge hr_bd ⟨hx.1, hxr.le⟩
    have hconc_Rhi : Real.cos Rhi ≤ cosTangent t Rhi :=
      cos_le_cosTangent_of_concaveOn hconc ⟨hRhi_mem.1.le.trans ht.1, ht.2⟩
        ⟨hRhi_mem.1.le, hRhi_mem.2⟩
    have hanti := hconc.antitoneOn_deriv fun y _ ↦ Real.differentiableAt_cos
    have hderiv : -Real.sin t ≤ -Real.sin Rhi := by
      have hd := hanti ⟨hRhi_mem.1.le, hRhi_mem.2⟩ ⟨hRhi_mem.1.le.trans ht.1, ht.2⟩ ht.1
      rwa [(Real.hasDerivAt_cos Rhi).deriv, (Real.hasDerivAt_cos t).deriv] at hd
    have hmul := mul_le_mul_of_nonpos_right hderiv (by linarith [hxr, hRhi_mem.1] : x - Rhi ≤ 0)
    have htan_Rhi : cosTangent Rhi x = Real.cos Rhi + (-Real.sin Rhi) * (x - Rhi) := by
      simp only [cosTangent]; ring
    have htan_t : cosTangent t x = cosTangent t Rhi + (-Real.sin t) * (x - Rhi) := by
      simp only [cosTangent]; ring
    linarith

/-- In the convex-then-concave regime (`U - L ≤ π`), if `cosTangent U L < cos L`, then the
secant chord `cosSecant L U` bounds `Real.cos` from above on `[L, U]`. -/
theorem cos_le_cosSecant_of_convexConcave {L U x : ℝ} (hpi : U - L ≤ Real.pi)
    {r : ℝ} (hcc : IsCosConvexConcave L U r) (hUL : cosTangent U L < Real.cos L)
    (hx : x ∈ Set.Icc L U) : Real.cos x ≤ cosSecant L U x := by
  have hLU : L < U := hcc.1.1.trans hcc.1.2
  have hconc := (hcc.strictConcaveOn_right hpi).concaveOn
  have hconv := (hcc.strictConvexOn_left hpi).convexOn
  have htan_lt_sec : ∀ y ∈ Set.Ico L U, cosTangent U y < cosSecant L U y := by
    intro y hy
    set t : ℝ := (y - L) / (U - L)
    have hdiff : U - L ≠ 0 := (sub_pos.mpr hLU).ne'
    have ht1 : 0 < 1 - t := by
      rw [sub_pos, div_lt_one (sub_pos.mpr hLU)]; exact sub_lt_sub_right hy.2 L
    have hy_eq : (1 - t) * L + t * U = y := by simp only [t]; field_simp; ring
    have htan_comb : cosTangent U y = (1 - t) * cosTangent U L + t * cosTangent U U := by
      have hid := affine_combo_curv (m := -Real.sin U) (x₀ := U) (y₀ := Real.cos U)
        (x₁ := L) (x₂ := U) (sub_add_cancel 1 t)
      rw [hy_eq] at hid
      simpa [cosTangent_def] using hid.symm
    have hsec_comb : cosSecant L U y = (1 - t) * Real.cos L + t * Real.cos U := by
      have hid := affine_combo_curv (m := (Real.cos U - Real.cos L) / (U - L))
        (x₀ := L) (y₀ := Real.cos L) (x₁ := L) (x₂ := U) (sub_add_cancel 1 t)
      rw [hy_eq] at hid
      have hsec_L : ((Real.cos U - Real.cos L) / (U - L)) * (L - L) + Real.cos L = Real.cos L := by
        simp
      have hsec_U : ((Real.cos U - Real.cos L) / (U - L)) * (U - L) + Real.cos L = Real.cos U := by
        simpa [cosSecant_def] using cosSecant_right hLU.ne
      rw [hsec_L, hsec_U] at hid
      rw [cosSecant_def, hid]
    rw [htan_comb, hsec_comb, cosTangent_self]
    linarith [mul_lt_mul_of_pos_left hUL ht1]
  have hr_bd : Real.cos r ≤ cosSecant L U r :=
    (cos_le_cosTangent_of_concaveOn hconc ⟨hcc.1.2.le, le_rfl⟩ ⟨le_rfl, hcc.1.2.le⟩).trans
      (htan_lt_sec r ⟨hcc.1.1.le, hcc.1.2⟩).le
  rcases le_or_gt r x with hrx | hxr
  · rcases eq_or_lt_of_le hx.2 with rfl | hxU
    · rw [cosSecant_right hLU.ne]
    · exact (cos_le_cosTangent_of_concaveOn hconc ⟨hcc.1.2.le, le_rfl⟩ ⟨hrx, hxU.le⟩).trans
        (htan_lt_sec x ⟨hx.1, hxU⟩).le
  · refine cos_le_affine_of_convexOn hcc.1.1.le hconv ?_ ?_ ⟨hx.1, hxr.le⟩
    · simp
    · exact hr_bd

/-- In the convex-then-concave regime (`U - L ≤ π`), if `cosTangent L U ≤ cos U`, there exists
a unique tangent root `Rlo ∈ [L, r)` satisfying `cosTangent Rlo U = cos U`. -/
theorem existsUnique_cosLowerBoundRoot {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hLU_tan : cosTangent L U ≤ Real.cos U) :
    ∃! Rlo, Rlo ∈ Set.Ico L r ∧ cosTangent Rlo U = Real.cos U := by
  have hconc := hcc.strictConcaveOn_right hpi
  have hr_gt : Real.cos U < cosTangent r U :=
    cos_lt_cosTangent_of_strictConcaveOn hconc ⟨le_rfl, hcc.1.2.le⟩ ⟨hcc.1.2.le, le_rfl⟩
      hcc.1.2.ne'
  have hcont : ContinuousOn (fun t ↦ cosTangent t U) (Set.Icc L r) := by
    unfold cosTangent; fun_prop
  obtain ⟨Rlo, hRlo_mem, hRlo_eq⟩ := intermediate_value_Icc hcc.1.1.le hcont ⟨hLU_tan, hr_gt.le⟩
  have hRlo_ne : Rlo ≠ r := fun h ↦ by subst h; linarith
  have hmono := strictMonoOn_cosTangent_right hpi hcc
  refine ⟨Rlo, ⟨⟨hRlo_mem.1, lt_of_le_of_ne hRlo_mem.2 hRlo_ne⟩, hRlo_eq⟩, fun R' hR' ↦ ?_⟩
  rcases lt_trichotomy R' Rlo with hlt | rfl | hgt
  · exact absurd (hR'.2.trans hRlo_eq.symm) (hmono ⟨hR'.1.1, hR'.1.2.le⟩ hRlo_mem hlt).ne
  · rfl
  · exact absurd (hRlo_eq.trans hR'.2.symm) (hmono hRlo_mem ⟨hR'.1.1, hR'.1.2.le⟩ hgt).ne

/-- Unique lower-envelope tangent boundary root `Rlo ∈ [L, r)` in the convex-then-concave regime
when `cosTangent L U ≤ cos U`. -/
@[expose] noncomputable def cosLowerBoundRoot {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hLU_tan : cosTangent L U ≤ Real.cos U) : ℝ :=
  Classical.choose (existsUnique_cosLowerBoundRoot hpi hcc hLU_tan).exists

/-- Membership of `cosLowerBoundRoot` in `[L, r)`. -/
theorem cosLowerBoundRoot_mem {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hLU_tan : cosTangent L U ≤ Real.cos U) :
    cosLowerBoundRoot hpi hcc hLU_tan ∈ Set.Ico L r :=
  (Classical.choose_spec (existsUnique_cosLowerBoundRoot hpi hcc hLU_tan).exists).1

/-- Defining tangent equation `cosTangent Rlo U = cos U` for `cosLowerBoundRoot`. -/
theorem cosLowerBoundRoot_spec {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hLU_tan : cosTangent L U ≤ Real.cos U) :
    cosTangent (cosLowerBoundRoot hpi hcc hLU_tan) U = Real.cos U :=
  (Classical.choose_spec (existsUnique_cosLowerBoundRoot hpi hcc hLU_tan).exists).2

/-- Uniqueness equality characterizing `cosLowerBoundRoot`. -/
theorem cosLowerBoundRoot_eq {L U r Rlo : ℝ} (hpi : U - L ≤ Real.pi)
    (hcc : IsCosConvexConcave L U r) (hLU_tan : cosTangent L U ≤ Real.cos U)
    (hmem : Rlo ∈ Set.Ico L r) (heq : cosTangent Rlo U = Real.cos U) :
    Rlo = cosLowerBoundRoot hpi hcc hLU_tan :=
  (existsUnique_cosLowerBoundRoot hpi hcc hLU_tan).unique ⟨hmem, heq⟩
    ⟨cosLowerBoundRoot_mem hpi hcc hLU_tan, cosLowerBoundRoot_spec hpi hcc hLU_tan⟩

/-- Every tangent line at `t ∈ [L, cosLowerBoundRoot]` bounds `Real.cos` from below across
`[L, U]` in the convex-then-concave regime. -/
theorem cosTangent_le_cos_of_mem_Icc_cosLowerBoundRoot {L U r t x : ℝ}
    (hpi : U - L ≤ Real.pi) (hcc : IsCosConvexConcave L U r)
    (hLU_tan : cosTangent L U ≤ Real.cos U)
    (ht : t ∈ Set.Icc L (cosLowerBoundRoot hpi hcc hLU_tan)) (hx : x ∈ Set.Icc L U) :
    cosTangent t x ≤ Real.cos x := by
  set Rlo := cosLowerBoundRoot hpi hcc hLU_tan
  have hRlo_mem := cosLowerBoundRoot_mem hpi hcc hLU_tan
  have hRlo_eq := cosLowerBoundRoot_spec hpi hcc hLU_tan
  have hconv := (hcc.strictConvexOn_left hpi).convexOn
  have hconc := (hcc.strictConcaveOn_right hpi).concaveOn
  rcases le_or_gt x r with hxr | hrx
  · exact cosTangent_le_cos_of_convexOn hconv ⟨ht.1, ht.2.trans hRlo_mem.2.le⟩ ⟨hx.1, hxr⟩
  · have hr_bd := cosTangent_le_cos_of_convexOn hconv ⟨hRlo_mem.1, hRlo_mem.2.le⟩
      ⟨hcc.1.1.le, le_rfl⟩
    have hcos_x : cosTangent Rlo x ≤ Real.cos x :=
      affine_le_cos_of_concaveOn hcc.1.2.le hconc hr_bd hRlo_eq.le ⟨hrx.le, hx.2⟩
    have hconv_Rlo := cosTangent_le_cos_of_convexOn hconv ⟨ht.1, ht.2.trans hRlo_mem.2.le⟩
      ⟨hRlo_mem.1, hRlo_mem.2.le⟩
    have hmono := hconv.monotoneOn_deriv fun y _ ↦ Real.differentiableAt_cos
    have hderiv : -Real.sin t ≤ -Real.sin Rlo := by
      have hd := hmono ⟨ht.1, ht.2.trans hRlo_mem.2.le⟩ ⟨hRlo_mem.1, hRlo_mem.2.le⟩ ht.2
      rwa [(Real.hasDerivAt_cos t).deriv, (Real.hasDerivAt_cos Rlo).deriv] at hd
    have hmul := mul_le_mul_of_nonneg_right hderiv (by linarith [hrx, hRlo_mem.2] : 0 ≤ x - Rlo)
    have htan_Rlo : cosTangent Rlo x = Real.cos Rlo + (-Real.sin Rlo) * (x - Rlo) := by
      simp only [cosTangent]; ring
    have htan_t : cosTangent t x = cosTangent t Rlo + (-Real.sin t) * (x - Rlo) := by
      simp only [cosTangent]; ring
    linarith

/-- In the convex-then-concave regime (`U - L ≤ π`), if `cos U < cosTangent L U`, then the
secant chord `cosSecant L U` bounds `Real.cos` from below on `[L, U]`. -/
theorem cosSecant_le_cos_of_convexConcave {L U x : ℝ} (hpi : U - L ≤ Real.pi)
    {r : ℝ} (hcc : IsCosConvexConcave L U r) (hLU_tan : Real.cos U < cosTangent L U)
    (hx : x ∈ Set.Icc L U) : cosSecant L U x ≤ Real.cos x := by
  have hLU : L < U := hcc.1.1.trans hcc.1.2
  have hconv := (hcc.strictConvexOn_left hpi).convexOn
  have hconc := (hcc.strictConcaveOn_right hpi).concaveOn
  have hsec_lt_tan : ∀ y ∈ Set.Ioc L U, cosSecant L U y < cosTangent L y := by
    intro y hy
    set t : ℝ := (y - L) / (U - L)
    have hdiff : U - L ≠ 0 := (sub_pos.mpr hLU).ne'
    have ht0 : 0 < t := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hLU)
    have hy_eq : (1 - t) * L + t * U = y := by simp only [t]; field_simp; ring
    have htan_comb : cosTangent L y = (1 - t) * cosTangent L L + t * cosTangent L U := by
      have hid := affine_combo_curv (m := -Real.sin L) (x₀ := L) (y₀ := Real.cos L)
        (x₁ := L) (x₂ := U) (sub_add_cancel 1 t)
      rw [hy_eq] at hid; simpa [cosTangent_def] using hid.symm
    have hsec_comb : cosSecant L U y = (1 - t) * Real.cos L + t * Real.cos U := by
      have hid := affine_combo_curv (m := (Real.cos U - Real.cos L) / (U - L))
        (x₀ := L) (y₀ := Real.cos L) (x₁ := L) (x₂ := U) (sub_add_cancel 1 t)
      rw [hy_eq] at hid
      have hsec_L : ((Real.cos U - Real.cos L) / (U - L)) * (L - L) + Real.cos L = Real.cos L := by
        simp
      have hsec_U : ((Real.cos U - Real.cos L) / (U - L)) * (U - L) + Real.cos L = Real.cos U := by
        simpa [cosSecant_def] using cosSecant_right hLU.ne
      rw [hsec_L, hsec_U] at hid
      rw [cosSecant_def, hid]
    rw [htan_comb, hsec_comb, cosTangent_self]
    linarith [mul_lt_mul_of_pos_left hLU_tan ht0]
  have hr_bd : cosSecant L U r ≤ Real.cos r :=
    (hsec_lt_tan r ⟨hcc.1.1, hcc.1.2.le⟩).le.trans
      (cosTangent_le_cos_of_convexOn hconv ⟨le_rfl, hcc.1.1.le⟩ ⟨hcc.1.1.le, le_rfl⟩)
  rcases le_or_gt x r with hxr | hrx
  · rcases eq_or_lt_of_le hx.1 with rfl | hLx
    · rw [cosSecant_left]
    · exact (hsec_lt_tan x ⟨hLx, hx.2⟩).le.trans
        (cosTangent_le_cos_of_convexOn hconv ⟨le_rfl, hcc.1.1.le⟩ ⟨hLx.le, hxr⟩)
  · refine affine_le_cos_of_concaveOn hcc.1.2.le hconc hr_bd ?_ ⟨hrx.le, hx.2⟩
    simpa [cosSecant_def] using (cosSecant_right hLU.ne).le

/-- Unique upper-envelope tangent root `Rhi ∈ [L, r)` in the concave-then-convex regime
when `cos U ≤ cosTangent L U`. -/
theorem existsUnique_cosUpperBoundRoot_concaveConvex {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcv : IsCosConcaveConvex L U r) (hLU_tan : Real.cos U ≤ cosTangent L U) :
    ∃! Rhi, Rhi ∈ Set.Ico L r ∧ cosTangent Rhi U = Real.cos U := by
  have hcc := (isCosConcaveConvex_neg_iff L U r).mp hcv
  have hUL' : Real.cos (-U) ≤ cosTangent (-L) (-U) := by
    simpa [Real.cos_neg, cosTangent_neg] using hLU_tan
  obtain ⟨R', hR'_mem, hR'_uniq⟩ := existsUnique_cosUpperBoundRoot (by linarith) hcc hUL'
  refine ⟨-R', ⟨⟨by linarith [hR'_mem.1.2], by linarith [hR'_mem.1.1]⟩, ?_⟩, fun R'' hR'' ↦ ?_⟩
  · have h := hR'_mem.2
    rw [Real.cos_neg] at h
    rw [← cosTangent_neg (-R') U, neg_neg, h]
  · have hspec'' : cosTangent (-R'') (-U) = Real.cos (-U) := by
      rw [cosTangent_neg, Real.cos_neg]
      exact hR''.2
    have hneg := hR'_uniq (-R'') ⟨⟨by linarith [hR''.1.2], by linarith [hR''.1.1]⟩, hspec''⟩
    linarith

/-- Unique lower-envelope tangent root `Rlo ∈ (r, U]` in the concave-then-convex regime
when `cosTangent U L ≤ cos L`. -/
theorem existsUnique_cosLowerBoundRoot_concaveConvex {L U r : ℝ} (hpi : U - L ≤ Real.pi)
    (hcv : IsCosConcaveConvex L U r) (hUL_tan : cosTangent U L ≤ Real.cos L) :
    ∃! Rlo, Rlo ∈ Set.Ioc r U ∧ cosTangent Rlo L = Real.cos L := by
  have hcc := (isCosConcaveConvex_neg_iff L U r).mp hcv
  have hLU' : cosTangent (-U) (-L) ≤ Real.cos (-L) := by
    simpa [Real.cos_neg, cosTangent_neg] using hUL_tan
  obtain ⟨R', hR'_mem, hR'_uniq⟩ := existsUnique_cosLowerBoundRoot (by linarith) hcc hLU'
  refine ⟨-R', ⟨⟨by linarith [hR'_mem.1.2], by linarith [hR'_mem.1.1]⟩, ?_⟩, fun R'' hR'' ↦ ?_⟩
  · have h := hR'_mem.2
    rw [Real.cos_neg] at h
    rw [← cosTangent_neg (-R') L, neg_neg, h]
  · have hspec'' : cosTangent (-R'') (-L) = Real.cos (-L) := by
      rw [cosTangent_neg, Real.cos_neg]
      exact hR''.2
    have hneg := hR'_uniq (-R'') ⟨⟨by linarith [hR''.1.2], by linarith [hR''.1.1]⟩, hspec''⟩
    linarith

end RootsAndBounds

end PaperLib.Optimization
