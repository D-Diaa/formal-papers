/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SubRiemannian.ACHorizontalCurve

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global Triangular Horizontal Lifting of Planar Curves

Rank-two triangular horizontal distributions
`D_x = span{∂_{x₀}, ∂_{x₁} + ∑_{j ≥ 2} a_j(x₀, x₁) ∂_{x_j}}` on `Fin n → ℝ` (`2 ≤ n`),
integral-equation characterization of almost-everywhere horizontal absolutely continuous curves,
global existence and uniqueness of horizontal lifts of planar absolutely continuous curves, and the
parabolic horizontal lift on the three-dimensional Heisenberg model (`namespace Manifold`). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Manifold.triangularX₁`, `Manifold.triangularY₂`: rank-two triangular vector fields on
  `Fin n → ℝ` (`2 ≤ n`).
- `Manifold.triangularDist`: rank-two triangular distribution spanned by `triangularX₁` and
  `triangularY₂`.
- `Manifold.triangularHorizontalLift`: canonical global triangular horizontal lift of a planar
  curve `κ : ℝ → ℝ × ℝ`.
- `Manifold.heisenbergTriangularCoeff`: Heisenberg triangular coefficient `a₂(x, y) = x` on
  `Fin 3 → ℝ`.

## Main results

- `Manifold.triangularX₁_def`, `Manifold.triangularX₁_apply`, `Manifold.triangularY₂_def`,
  `Manifold.triangularY₂_apply_zero`, `Manifold.triangularY₂_apply_one`,
  `Manifold.triangularY₂_apply_of_two_le`, `Manifold.triangularDist_def`,
  `Manifold.mem_triangularDist_iff`, `Manifold.eq_smul_triangularX₁_add_smul_triangularY₂`:
  definitional, coordinatewise, and Pfaffian membership API for `Manifold.triangularDist`.
- `Manifold.isAEHorizontalCurveOn_triangularDist_iff`,
  `Manifold.ae_deriv_eq_of_isAEHorizontalCurveOn_triangularDist`: integral characterization and
  a.e. velocity decomposition along `Manifold.triangularDist`.
- `Manifold.triangularHorizontalLift_def`, `Manifold.triangularHorizontalLift_zero`,
  `Manifold.triangularHorizontalLift_one`, `Manifold.triangularHorizontalLift_proj`,
  `Manifold.triangularHorizontalLift_of_two_le`, `Manifold.triangularHorizontalLift_initial`,
  `Manifold.absolutelyContinuousOnInterval_triangularHorizontalLift`,
  `Manifold.isAEHorizontalCurveOn_triangularHorizontalLift`,
  `Manifold.eqOn_triangularHorizontalLift_of_isAEHorizontalCurveOn`,
  `Manifold.exists_unique_triangularHorizontalLift`: global existence and uniqueness of a.e.
  horizontal lifts of planar absolutely continuous curves.
- `Manifold.heisenbergTriangularCoeff_def`, `Manifold.heisenbergParabolicLift_apply`,
  `Manifold.heisenbergParabolicLift_isAEHorizontalCurveOn`,
  `Manifold.heisenbergParabolicLift_eval_one`: explicit parabolic horizontal lift on the
  three-dimensional Heisenberg model.

## References

- R. Montgomery, *A Tour of Subriemannian Geometries, Their Geodesics and Applications*,
  Mathematical Surveys and Monographs, Vol. 91, Amer. Math. Soc., Providence, RI, 2006,
  `doi:10.1090/surv/091`.
- A. Agrachev, D. Barilari, and U. Boscain, *A Comprehensive Introduction to Sub-Riemannian
  Geometry*, Cambridge Studies in Advanced Mathematics, Vol. 181, Cambridge Univ. Press, 2019,
  `doi:10.1017/9781108677325`.
- H. Hermes, *Nilpotent and High-Order Approximations of Vector Field Systems*, SIAM Review
  (1991), `doi:10.1137/1033050`.
- L. Rifford, *Sub-Riemannian Geometry and Optimal Transport*, SpringerBriefs in Mathematics,
  Springer, 2014, `doi:10.1007/978-3-319-04804-8`.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

open PaperLib.Manifold

section PrivateHelpers

private lemma fin_mk_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := by
  simp [Fin.ext_iff, hab]

private lemma fin_ne_mk {n a : ℕ} {j : Fin n} (ha : a < n) (h : j.val ≠ a) :
    j ≠ ⟨a, ha⟩ :=
  fun hj ↦ h (congrArg Fin.val hj)

private lemma ae_mem_Ioo_of_mem_uIoc (a b : ℝ) :
    ∀ᵐ t, t ∈ uIoc a b → t ∈ Ioo (min a b) (max a b) :=
  (volume.ae_ne (max a b)).mono fun _ ht hmem ↦ ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩

private lemma absolutelyContinuousOnInterval_pi_iff {n : ℕ} {f : ℝ → Fin n → ℝ} {a b : ℝ} :
    AbsolutelyContinuousOnInterval f a b ↔
      ∀ j : Fin n, AbsolutelyContinuousOnInterval (fun t ↦ f t j) a b := by
  refine ⟨fun hf j ↦ (LipschitzWith.of_dist_le_mul (K := 1) (f := fun x : Fin n → ℝ ↦ x j)
      fun x y ↦ by simpa using dist_le_pi_dist x y j).comp_absolutelyContinuousOnInterval hf,
    fun hf ↦ ?_⟩
  rw [absolutelyContinuousOnInterval_iff]; intro ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun E _ _ ↦ ?_⟩
    rwa [Finset.sum_eq_zero fun i _ ↦ dist_eq_zero.mpr (funext fun j ↦ Fin.elim0 j)]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    choose δ hδ_pos hδ using fun j : Fin n ↦
      (absolutelyContinuousOnInterval_iff _ a b).mp (hf j) (ε / (n : ℝ))
        (div_pos hε (Nat.cast_pos.mpr hn))
    let S := Finset.univ.image δ
    have hS : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    refine ⟨S.min' hS, ?_, fun E hE hlen ↦ ?_⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem S hS); exact hj ▸ hδ_pos j
    · calc ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)
          ≤ ∑ i ∈ Finset.range E.1, ∑ j : Fin n, dist (f (E.2 i).1 j) (f (E.2 i).2 j) :=
            Finset.sum_le_sum fun i _ ↦ (dist_pi_le_iff
              (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)).mpr fun j ↦
                Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ j)
        _ = ∑ j : Fin n, ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1 j) (f (E.2 i).2 j) :=
            Finset.sum_comm
        _ < ∑ _j : Fin n, (ε / (n : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
              hδ j E hE (lt_of_lt_of_le hlen
                (Finset.min'_le S _ (Finset.mem_image_of_mem δ (Finset.mem_univ j))))
        _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

end PrivateHelpers

/-! ### Unique Global Triangular Horizontal Lifting -/

section TriangularLift

/-- The first coordinate vector field `∂_{x₀}` on `Fin n → ℝ` for `2 ≤ n`. -/
def triangularX₁ (n : ℕ) (hn : 2 ≤ n) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun _ ↦ Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)

/-- Definitional unfolding of `Manifold.triangularX₁`. -/
lemma triangularX₁_def (n : ℕ) (hn : 2 ≤ n) :
    triangularX₁ n hn = fun _ ↦ Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) := by rfl

/-- Coordinatewise evaluation of `Manifold.triangularX₁`. -/
@[simp]
theorem triangularX₁_apply {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    triangularX₁ n hn x i = if i = ⟨0, by omega⟩ then 1 else 0 := by
  simp [triangularX₁, Pi.single_apply]

/-- The sheared second generator `Y₂(x) = ∂_{x₁} + ∑_{j ≥ 2} a_j(x₀, x₁) ∂_{x_j}` on `Fin n → ℝ`
for `2 ≤ n`. -/
def triangularY₂ {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨1, by omega⟩ 1 +
    ∑ j : Fin n,
      if 2 ≤ j.val then
        a j (x ⟨0, by omega⟩, x ⟨1, by omega⟩) • Pi.single (M := fun _ : Fin n ↦ ℝ) j 1
      else 0

/-- Definitional unfolding of `Manifold.triangularY₂`. -/
lemma triangularY₂_def {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ) (x : Fin n → ℝ) :
    triangularY₂ hn a x =
      Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨1, by omega⟩ 1 +
        ∑ j : Fin n,
          if 2 ≤ j.val then
            a j (x ⟨0, by omega⟩, x ⟨1, by omega⟩) • Pi.single (M := fun _ : Fin n ↦ ℝ) j 1
          else 0 := by rfl

/-- First coordinate of `Manifold.triangularY₂` vanishes. -/
@[simp]
theorem triangularY₂_apply_zero {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ) (x : Fin n → ℝ) :
    triangularY₂ hn a x ⟨0, by omega⟩ = 0 := by
  simp only [triangularY₂, Pi.add_apply, Finset.sum_apply]
  rw [Pi.single_eq_of_ne (fin_mk_ne (by omega) (by omega) (by omega)), zero_add, Finset.sum_eq_zero]
  intro j _
  split_ifs with hj
  · simp [(fin_ne_mk (by omega) (by omega : j.val ≠ 0)).symm]
  · rfl

/-- Second coordinate of `Manifold.triangularY₂` equals `1`. -/
@[simp]
theorem triangularY₂_apply_one {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ) (x : Fin n → ℝ) :
    triangularY₂ hn a x ⟨1, by omega⟩ = 1 := by
  simp only [triangularY₂, Pi.add_apply, Finset.sum_apply, Pi.single_eq_same]
  rw [Finset.sum_eq_zero, add_zero]
  intro j _
  split_ifs with hj
  · simp [(fin_ne_mk (by omega) (by omega : j.val ≠ 1)).symm]
  · rfl

/-- Higher coordinates (`j ≥ 2`) of `Manifold.triangularY₂` equal `a j (x 0, x 1)`. -/
theorem triangularY₂_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ)
    (x : Fin n → ℝ) {j : Fin n} (hj : 2 ≤ j.val) :
    triangularY₂ hn a x j = a j (x ⟨0, by omega⟩, x ⟨1, by omega⟩) := by
  simp only [triangularY₂, Pi.add_apply, Finset.sum_apply]
  rw [Pi.single_eq_of_ne (fin_ne_mk (by omega) (by omega)), zero_add, Finset.sum_eq_single j]
  · simp [hj]
  · intro k _ hkj
    split_ifs with hk
    · simp [hkj.symm]
    · rfl
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The rank-two triangular distribution spanned by `triangularX₁` and `triangularY₂` on
`Fin n → ℝ`. -/
def triangularDist {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ) (x : Fin n → ℝ) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :=
  Submodule.span ℝ {triangularX₁ n hn x, triangularY₂ hn a x}

/-- Definitional unfolding of `Manifold.triangularDist`. -/
lemma triangularDist_def {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ) (x : Fin n → ℝ) :
    triangularDist hn a x = Submodule.span ℝ {triangularX₁ n hn x, triangularY₂ hn a x} := by rfl

private lemma eq_smul_triangularX₁_add_smul_triangularY₂_of_rel {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → (ℝ × ℝ) → ℝ) {x v : Fin n → ℝ}
    (hrel : ∀ j : Fin n, 2 ≤ j.val →
      v j = a j (x ⟨0, by omega⟩, x ⟨1, by omega⟩) * v ⟨1, by omega⟩) :
    v = v ⟨0, by omega⟩ • triangularX₁ n hn x + v ⟨1, by omega⟩ • triangularY₂ hn a x := by
  have hne10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fin_mk_ne (by omega) (by omega) (by omega)
  ext j
  rcases lt_or_ge j.val 2 with hj | hj
  · cases j with | mk val isLt => interval_cases val <;> simp [hne10]
  · have hne : j ≠ ⟨0, by omega⟩ := fin_ne_mk (by omega) (by omega)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, triangularX₁_apply, hne, ↓reduceIte,
      mul_zero, zero_add, triangularY₂_apply_of_two_le hn a x hj, hrel j hj]
    ring

/-- Membership in `Manifold.triangularDist` is equivalent to the triangular Pfaffian relations
`v j = a j (x 0, x 1) * v 1` for all `2 ≤ j.val`. -/
theorem mem_triangularDist_iff {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ)
    (x v : Fin n → ℝ) :
    v ∈ triangularDist hn a x ↔
      ∀ j : Fin n, 2 ≤ j.val → v j = a j (x ⟨0, by omega⟩, x ⟨1, by omega⟩) * v ⟨1, by omega⟩ := by
  change v ∈ Submodule.span ℝ ({triangularX₁ n hn x, triangularY₂ hn a x} : Set (Fin n → ℝ)) ↔ _
  rw [Submodule.mem_span_pair]
  have hne10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fin_mk_ne (by omega) (by omega) (by omega)
  constructor
  · rintro ⟨c₁, c₂, rfl⟩ j hj
    have h1 : (c₁ • triangularX₁ n hn x + c₂ • triangularY₂ hn a x) ⟨1, by omega⟩ = c₂ := by
      simp [hne10]
    have hne : j ≠ ⟨0, by omega⟩ := fin_ne_mk (by omega) (by omega)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, triangularX₁_apply, hne, ↓reduceIte,
      mul_zero, zero_add, triangularY₂_apply_of_two_le hn a x hj, h1]
    ring
  · intro hv
    exact ⟨v ⟨0, by omega⟩, v ⟨1, by omega⟩,
      (eq_smul_triangularX₁_add_smul_triangularY₂_of_rel hn a hv).symm⟩

/-- Every vector in `triangularDist hn a x` decomposes as
`v 0 • triangularX₁ n hn x + v 1 • triangularY₂ hn a x`. -/
theorem eq_smul_triangularX₁_add_smul_triangularY₂ {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → (ℝ × ℝ) → ℝ) {x v : Fin n → ℝ} (hv : v ∈ triangularDist hn a x) :
    v = v ⟨0, by omega⟩ • triangularX₁ n hn x + v ⟨1, by omega⟩ • triangularY₂ hn a x :=
  eq_smul_triangularX₁_add_smul_triangularY₂_of_rel hn a ((mem_triangularDist_iff hn a x v).mp hv)

/-- Characterization of a.e. horizontal curves for `Manifold.triangularDist` on `[a₀, b₀]` via
explicit integral equations for the vertical coordinates `j ≥ 2`. -/
theorem isAEHorizontalCurveOn_triangularDist_iff {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → (ℝ × ℝ) → ℝ} {U₂ : Set (ℝ × ℝ)}
    (ha : ∀ j : Fin n, 2 ≤ j.val → ContinuousOn (a j) U₂)
    {γ : ℝ → Fin n → ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hγU : ∀ t ∈ Icc a₀ b₀, (γ t ⟨0, by omega⟩, γ t ⟨1, by omega⟩) ∈ U₂) :
    IsAEHorizontalCurveOn 𝓘(ℝ, Fin n → ℝ) (triangularDist hn a) γ a₀ b₀ ↔
      AbsolutelyContinuousOnInterval γ a₀ b₀ ∧
        ∀ j : Fin n, 2 ≤ j.val → ∀ t ∈ Icc a₀ b₀,
          γ t j = γ a₀ j +
            ∫ s in a₀..t,
              a j (γ s ⟨0, by omega⟩, γ s ⟨1, by omega⟩) *
                deriv (fun u ↦ γ u ⟨1, by omega⟩) s := by
  rw [isAEHorizontalCurveOn_model_iff]; refine and_congr_right fun hAC ↦ ?_
  -- Step 1: reduce to coordinatewise AC curves and establish coordinate derivative / integrability.
  have hAC_coord := absolutelyContinuousOnInterval_pi_iff.mp hAC
  have hae_coord : ∀ᵐ s, s ∈ uIoc a₀ b₀ → ∀ j : Fin n, deriv γ s j = deriv (fun u ↦ γ u j) s := by
    filter_upwards [hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hmem j
    exact (((proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt (x := γ s)).comp_hasDerivAt s
      (hs (uIoc_subset_uIcc hmem)).hasDerivAt).deriv.symm
  have hint_rhs : ∀ j : Fin n, 2 ≤ j.val → IntervalIntegrable
      (fun s ↦ a j (γ s ⟨0, by omega⟩, γ s ⟨1, by omega⟩) * deriv (fun u ↦ γ u ⟨1, by omega⟩) s)
      volume a₀ b₀ := fun j hj ↦
    (hAC_coord ⟨1, by omega⟩).intervalIntegrable_deriv.continuousOn_mul
      ((ha j hj).comp ((hAC_coord ⟨0, by omega⟩).continuousOn.prodMk
        (hAC_coord ⟨1, by omega⟩).continuousOn) (by rwa [uIcc_of_le hab]))
  constructor
  · -- Step 2: forward direction via FTC on `[a₀, t]` and Pfaffian membership.
    intro hhor j hj t ht
    have hsub : uIcc a₀ t ⊆ uIcc a₀ b₀ := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2
    have hftc := ((hAC_coord j).mono hsub).integral_deriv_eq_sub
    have heq : ∫ s in a₀..t, deriv (fun u ↦ γ u j) s =
        ∫ s in a₀..t, a j (γ s ⟨0, by omega⟩, γ s ⟨1, by omega⟩) *
          deriv (fun u ↦ γ u ⟨1, by omega⟩) s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hhor, hae_coord] with s hhor_s hcoord_s hmem
      have hm := uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub hmem
      rw [← hcoord_s hm j, ← hcoord_s hm ⟨1, by omega⟩]
      exact (mem_triangularDist_iff hn a (γ s) (deriv γ s)).mp (hhor_s hm) j hj
    linarith
  · -- Step 3: converse via Lebesgue differentiation of the indefinite integrals on `(a₀, b₀)`.
    intro hint_eq
    have hae_j : ∀ j : Fin n, 2 ≤ j.val → ∀ᵐ s, s ∈ uIoc a₀ b₀ →
        deriv (fun u ↦ γ u j) s =
          a j (γ s ⟨0, by omega⟩, γ s ⟨1, by omega⟩) * deriv (fun u ↦ γ u ⟨1, by omega⟩) s :=
      fun j hj ↦ by
        filter_upwards [(hint_rhs j hj).ae_hasDerivAt_integral,
          ae_mem_Ioo_of_mem_uIoc a₀ b₀] with s hs hIoo hmem
        have hIO : s ∈ Ioo a₀ b₀ := by simpa [min_eq_left hab, max_eq_right hab] using hIoo hmem
        have hder : HasDerivAt (fun t ↦ γ a₀ j + ∫ u in a₀..t,
              a j (γ u ⟨0, by omega⟩, γ u ⟨1, by omega⟩) * deriv (fun r ↦ γ r ⟨1, by omega⟩) u)
            (a j (γ s ⟨0, by omega⟩, γ s ⟨1, by omega⟩) * deriv (fun r ↦ γ r ⟨1, by omega⟩) s) s :=
          by simpa using (hs (uIoc_subset_uIcc hmem) a₀ left_mem_uIcc).const_add (γ a₀ j)
        exact (hder.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hIO)
          fun t ht ↦ hint_eq j hj t (Ioo_subset_Icc_self ht))).deriv
    have hae_all : ∀ᵐ s, ∀ j : Fin n, 2 ≤ j.val → s ∈ uIoc a₀ b₀ →
        deriv (fun u ↦ γ u j) s =
          a j (γ s ⟨0, by omega⟩, γ s ⟨1, by omega⟩) * deriv (fun u ↦ γ u ⟨1, by omega⟩) s :=
      ae_all_iff.mpr fun j ↦ by
        by_cases hj : 2 ≤ j.val
        · exact (hae_j j hj).mono fun _ hs _ hm ↦ hs hm
        · exact Eventually.of_forall fun _ h ↦ absurd h hj
    filter_upwards [hae_all, hae_coord] with s hs hcoord hmem
    rw [mem_triangularDist_iff]; intro j hj
    rw [hcoord hmem j, hcoord hmem ⟨1, by omega⟩]; exact hs j hj hmem

/-- Along an a.e. horizontal curve for `Manifold.triangularDist`,
`deriv γ t = (deriv γ t 0) • X₁(γ t) + (deriv γ t 1) • Y₂(γ t)` for a.e. `t ∈ uIoc a₀ b₀`. -/
theorem ae_deriv_eq_of_isAEHorizontalCurveOn_triangularDist {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → (ℝ × ℝ) → ℝ} {γ : ℝ → Fin n → ℝ} {a₀ b₀ : ℝ}
    (hγ : IsAEHorizontalCurveOn 𝓘(ℝ, Fin n → ℝ) (triangularDist hn a) γ a₀ b₀) :
    ∀ᵐ t, t ∈ uIoc a₀ b₀ →
      deriv γ t = deriv γ t ⟨0, by omega⟩ • triangularX₁ n hn (γ t) +
        deriv γ t ⟨1, by omega⟩ • triangularY₂ hn a (γ t) :=
  (isAEHorizontalCurveOn_model_iff.mp hγ).2.mono fun _ ht hm ↦
    eq_smul_triangularX₁_add_smul_triangularY₂ hn a (ht hm)

/-- The canonical global triangular horizontal lift of a planar curve `κ : ℝ → ℝ × ℝ` starting at
`p : Fin n → ℝ` at time `a₀`. -/
def triangularHorizontalLift {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ)
    (κ : ℝ → ℝ × ℝ) (a₀ : ℝ) (p : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun j ↦
    if j = ⟨0, by omega⟩ then (κ t).1
    else if j = ⟨1, by omega⟩ then (κ t).2
    else p j + ∫ s in a₀..t, a j (κ s) * deriv (fun u ↦ (κ u).2) s

/-- Definitional unfolding of `Manifold.triangularHorizontalLift`. -/
lemma triangularHorizontalLift_def {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ)
    (κ : ℝ → ℝ × ℝ) (a₀ : ℝ) (p : Fin n → ℝ) (t : ℝ) :
    triangularHorizontalLift hn a κ a₀ p t = fun j ↦
      if j = ⟨0, by omega⟩ then (κ t).1
      else if j = ⟨1, by omega⟩ then (κ t).2
      else p j + ∫ s in a₀..t, a j (κ s) * deriv (fun u ↦ (κ u).2) s := by rfl

/-- First coordinate of `Manifold.triangularHorizontalLift` equals `(κ t).1`. -/
@[simp]
theorem triangularHorizontalLift_zero {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ)
    (κ : ℝ → ℝ × ℝ) (a₀ : ℝ) (p : Fin n → ℝ) (t : ℝ) :
    triangularHorizontalLift hn a κ a₀ p t ⟨0, by omega⟩ = (κ t).1 := by
  simp [triangularHorizontalLift]

/-- Second coordinate of `Manifold.triangularHorizontalLift` equals `(κ t).2`. -/
@[simp]
theorem triangularHorizontalLift_one {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ)
    (κ : ℝ → ℝ × ℝ) (a₀ : ℝ) (p : Fin n → ℝ) (t : ℝ) :
    triangularHorizontalLift hn a κ a₀ p t ⟨1, by omega⟩ = (κ t).2 := by
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  simp [triangularHorizontalLift, hne]

/-- Planar projection of `Manifold.triangularHorizontalLift` recovers `κ t`. -/
theorem triangularHorizontalLift_proj {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ)
    (κ : ℝ → ℝ × ℝ) (a₀ : ℝ) (p : Fin n → ℝ) (t : ℝ) :
    (triangularHorizontalLift hn a κ a₀ p t ⟨0, by omega⟩,
      triangularHorizontalLift hn a κ a₀ p t ⟨1, by omega⟩) = κ t := by simp

/-- Vertical coordinates (`j ≥ 2`) of `Manifold.triangularHorizontalLift`. -/
theorem triangularHorizontalLift_of_two_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ)
    (κ : ℝ → ℝ × ℝ) (a₀ : ℝ) (p : Fin n → ℝ) (t : ℝ) {j : Fin n} (hj : 2 ≤ j.val) :
    triangularHorizontalLift hn a κ a₀ p t j =
      p j + ∫ s in a₀..t, a j (κ s) * deriv (fun u ↦ (κ u).2) s := by
  have h0 : j ≠ ⟨0, by omega⟩ := fin_ne_mk (by omega) (by omega)
  have h1 : j ≠ ⟨1, by omega⟩ := fin_ne_mk (by omega) (by omega)
  simp [triangularHorizontalLift, h0, h1]

/-- Initial condition `triangularHorizontalLift hn a κ a₀ p a₀ = p` when `(p 0, p 1) = κ a₀`. -/
theorem triangularHorizontalLift_initial {n : ℕ} (hn : 2 ≤ n) (a : Fin n → (ℝ × ℝ) → ℝ)
    (κ : ℝ → ℝ × ℝ) (a₀ : ℝ) (p : Fin n → ℝ)
    (hp0 : p ⟨0, by omega⟩ = (κ a₀).1) (hp1 : p ⟨1, by omega⟩ = (κ a₀).2) :
    triangularHorizontalLift hn a κ a₀ p a₀ = p := by
  ext j; rcases lt_or_ge j.val 2 with hj | hj
  · cases j with | mk val isLt =>
      interval_cases val
      · simpa using hp0.symm
      · simpa using hp1.symm
  · rw [triangularHorizontalLift_of_two_le hn a κ a₀ p a₀ hj, intervalIntegral.integral_same,
      add_zero]

/-- The triangular horizontal lift of an AC planar curve staying in `U₂` is AC on `[a₀, b₀]`. -/
theorem absolutelyContinuousOnInterval_triangularHorizontalLift {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → (ℝ × ℝ) → ℝ} {U₂ : Set (ℝ × ℝ)}
    (ha : ∀ j : Fin n, 2 ≤ j.val → ContinuousOn (a j) U₂)
    {κ : ℝ → ℝ × ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hκ : AbsolutelyContinuousOnInterval κ a₀ b₀) (hκU : MapsTo κ (Icc a₀ b₀) U₂)
    (p : Fin n → ℝ) :
    AbsolutelyContinuousOnInterval (triangularHorizontalLift hn a κ a₀ p) a₀ b₀ := by
  have hκ1 : AbsolutelyContinuousOnInterval (fun t ↦ (κ t).1) a₀ b₀ :=
    LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval hκ
  have hκ2 : AbsolutelyContinuousOnInterval (fun t ↦ (κ t).2) a₀ b₀ :=
    LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval hκ
  rw [absolutelyContinuousOnInterval_pi_iff]; intro j
  rcases lt_or_ge j.val 2 with hj | hj
  · cases j with | mk val isLt =>
      interval_cases val
      · simpa using hκ1
      · simpa using hκ2
  · have hint : IntervalIntegrable (fun s ↦ a j (κ s) * deriv (fun u ↦ (κ u).2) s) volume a₀ b₀ :=
      hκ2.intervalIntegrable_deriv.continuousOn_mul
        ((ha j hj).comp hκ.continuousOn (by rwa [uIcc_of_le hab]))
    exact (((LipschitzWith.const (p j)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
        fun t _ ↦ (triangularHorizontalLift_of_two_le hn a κ a₀ p t hj).symm

/-- The triangular horizontal lift of an AC planar curve staying in `U₂` is a.e. horizontal for
`Manifold.triangularDist` on `[a₀, b₀]`. -/
theorem isAEHorizontalCurveOn_triangularHorizontalLift {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → (ℝ × ℝ) → ℝ} {U₂ : Set (ℝ × ℝ)}
    (ha : ∀ j : Fin n, 2 ≤ j.val → ContinuousOn (a j) U₂)
    {κ : ℝ → ℝ × ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hκ : AbsolutelyContinuousOnInterval κ a₀ b₀) (hκU : MapsTo κ (Icc a₀ b₀) U₂)
    (p : Fin n → ℝ) :
    IsAEHorizontalCurveOn 𝓘(ℝ, Fin n → ℝ) (triangularDist hn a)
      (triangularHorizontalLift hn a κ a₀ p) a₀ b₀ := by
  rw [isAEHorizontalCurveOn_triangularDist_iff hn ha hab fun _ ht ↦ by simpa using hκU ht]
  refine ⟨absolutelyContinuousOnInterval_triangularHorizontalLift hn ha hab hκ hκU p,
    fun j hj t _ ↦ ?_⟩
  rw [triangularHorizontalLift_of_two_le hn a κ a₀ p t hj,
    triangularHorizontalLift_of_two_le hn a κ a₀ p a₀ hj, intervalIntegral.integral_same, add_zero]
  simp only [triangularHorizontalLift_zero, triangularHorizontalLift_one, Prod.mk.eta]

/-- Uniqueness of the triangular horizontal lift on `[a₀, b₀]`. -/
theorem eqOn_triangularHorizontalLift_of_isAEHorizontalCurveOn {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → (ℝ × ℝ) → ℝ} {U₂ : Set (ℝ × ℝ)}
    (ha : ∀ j : Fin n, 2 ≤ j.val → ContinuousOn (a j) U₂)
    {κ : ℝ → ℝ × ℝ} {γ : ℝ → Fin n → ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hκU : MapsTo κ (Icc a₀ b₀) U₂) {p : Fin n → ℝ}
    (hγ : IsAEHorizontalCurveOn 𝓘(ℝ, Fin n → ℝ) (triangularDist hn a) γ a₀ b₀)
    (hinit : γ a₀ = p)
    (hproj : ∀ t ∈ Icc a₀ b₀, (γ t ⟨0, by omega⟩, γ t ⟨1, by omega⟩) = κ t) :
    EqOn γ (triangularHorizontalLift hn a κ a₀ p) (Icc a₀ b₀) := by
  have hγ_int := ((isAEHorizontalCurveOn_triangularDist_iff hn ha hab
    fun t ht ↦ by rw [hproj t ht]; exact hκU ht).mp hγ).2
  intro t ht; ext j; rcases lt_or_ge j.val 2 with hj | hj
  · cases j with | mk val isLt =>
      interval_cases val
      · simpa using congrArg Prod.fst (hproj t ht)
      · simpa using congrArg Prod.snd (hproj t ht)
  · rw [hγ_int j hj t ht, hinit, triangularHorizontalLift_of_two_le hn a κ a₀ p t hj]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc a₀ t] with s hIoo hmem
    have hIO' := hIoo hmem
    rw [min_eq_left ht.1, max_eq_right ht.1] at hIO'
    have hIO : s ∈ Ioo a₀ b₀ := ⟨hIO'.1, hIO'.2.trans_le ht.2⟩
    have hgerm : (fun u ↦ γ u ⟨1, by omega⟩) =ᶠ[𝓝 s] (fun u ↦ (κ u).2) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hIO)
        fun u hu ↦ congrArg Prod.snd (hproj u (Ioo_subset_Icc_self hu))
    rw [hproj s (Ioo_subset_Icc_self hIO), hgerm.deriv_eq]

/-- **Unique global triangular horizontal lifting**: every planar absolutely continuous curve
`κ ∈ AC([a₀, b₀]; U₂)` and compatible initial point `p` admit a unique a.e. horizontal lift
`γ ∈ AC([a₀, b₀]; ℝⁿ)` on `[a₀, b₀]` for `Manifold.triangularDist`. -/
theorem exists_unique_triangularHorizontalLift {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → (ℝ × ℝ) → ℝ} {U₂ : Set (ℝ × ℝ)}
    (ha : ∀ j : Fin n, 2 ≤ j.val → ContinuousOn (a j) U₂)
    {κ : ℝ → ℝ × ℝ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (hκ : AbsolutelyContinuousOnInterval κ a₀ b₀) (hκU : MapsTo κ (Icc a₀ b₀) U₂)
    {p : Fin n → ℝ} (hp0 : p ⟨0, by omega⟩ = (κ a₀).1) (hp1 : p ⟨1, by omega⟩ = (κ a₀).2) :
    ∃ γ : ℝ → Fin n → ℝ,
      IsAEHorizontalCurveOn 𝓘(ℝ, Fin n → ℝ) (triangularDist hn a) γ a₀ b₀ ∧
      γ a₀ = p ∧
      (∀ t ∈ Icc a₀ b₀, (γ t ⟨0, by omega⟩, γ t ⟨1, by omega⟩) = κ t) ∧
      ∀ γ' : ℝ → Fin n → ℝ,
        IsAEHorizontalCurveOn 𝓘(ℝ, Fin n → ℝ) (triangularDist hn a) γ' a₀ b₀ →
        γ' a₀ = p →
        (∀ t ∈ Icc a₀ b₀, (γ' t ⟨0, by omega⟩, γ' t ⟨1, by omega⟩) = κ t) →
        EqOn γ' γ (Icc a₀ b₀) :=
  ⟨triangularHorizontalLift hn a κ a₀ p,
    isAEHorizontalCurveOn_triangularHorizontalLift hn ha hab hκ hκU p,
    triangularHorizontalLift_initial hn a κ a₀ p hp0 hp1,
    fun t _ ↦ triangularHorizontalLift_proj hn a κ a₀ p t,
    fun _ hγ' hinit' hproj' ↦
      eqOn_triangularHorizontalLift_of_isAEHorizontalCurveOn hn ha hab hκU hγ' hinit' hproj'⟩

/-! ### Parabolic Heisenberg Example on `Fin 3 → ℝ` -/

/-- The Heisenberg triangular coefficient `a₂(x, y) = x` on `Fin 3 → ℝ`. -/
def heisenbergTriangularCoeff : Fin 3 → (ℝ × ℝ) → ℝ :=
  fun j xy ↦ if j.val = 2 then xy.1 else 0

/-- Definitional unfolding of `Manifold.heisenbergTriangularCoeff`. -/
lemma heisenbergTriangularCoeff_def :
    heisenbergTriangularCoeff = fun j xy ↦ if j.val = 2 then xy.1 else 0 := by rfl

/-- Explicit formula for the Heisenberg triangular horizontal lift of the parabolic planar curve
`κ(t) = (t, t²)` starting at the origin: `γ(t) = (t, t², (2 / 3) t³)`. -/
theorem heisenbergParabolicLift_apply (t : ℝ) :
    triangularHorizontalLift (by omega : 2 ≤ 3) heisenbergTriangularCoeff
        (fun s ↦ (s, s ^ 2)) 0 0 t =
      ![t, t ^ 2, (2 / 3 : ℝ) * t ^ 3] := by
  ext j; fin_cases j
  · simp [triangularHorizontalLift]
  · simp [triangularHorizontalLift]
  · change triangularHorizontalLift (by omega : 2 ≤ 3) heisenbergTriangularCoeff
        (fun s ↦ (s, s ^ 2)) 0 0 t ⟨2, by omega⟩ = (2 / 3 : ℝ) * t ^ 3
    rw [triangularHorizontalLift_of_two_le (by omega : 2 ≤ 3) heisenbergTriangularCoeff
      (fun s ↦ (s, s ^ 2)) 0 0 t (by decide : 2 ≤ (⟨2, by omega⟩ : Fin 3).val)]
    simp only [Pi.zero_apply, zero_add, heisenbergTriangularCoeff, ↓reduceIte]
    have hderiv : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ u ^ 2) s) = fun s ↦ 2 * s :=
      funext fun s ↦ by rw [(hasDerivAt_pow 2 s).deriv]; ring
    have hprim : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * u ^ 3) (s * (2 * s)) s := fun s _ ↦ by
      convert (hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ) using 1; ring
    simpa [hderiv] using intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun s : ℝ ↦ s * (2 * s)).intervalIntegrable 0 t)

/-- The parabolic Heisenberg lift is an a.e. horizontal absolutely continuous curve on `[0, 1]`
for `Manifold.triangularDist`. -/
theorem heisenbergParabolicLift_isAEHorizontalCurveOn :
    IsAEHorizontalCurveOn 𝓘(ℝ, Fin 3 → ℝ)
      (triangularDist (by omega : 2 ≤ 3) heisenbergTriangularCoeff)
      (triangularHorizontalLift (by omega : 2 ≤ 3) heisenbergTriangularCoeff
        (fun s ↦ (s, s ^ 2)) 0 0) 0 1 := by
  have ha : ∀ j : Fin 3, 2 ≤ j.val → ContinuousOn (heisenbergTriangularCoeff j) univ :=
    fun j hj ↦ by
      have heq : heisenbergTriangularCoeff j = Prod.fst :=
        funext fun xy ↦ by simp [heisenbergTriangularCoeff, show j.val = 2 by omega]
      rw [heq]; exact continuous_fst.continuousOn
  have hκ : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (s, s ^ 2)) 0 1 :=
    (by fun_prop : ContDiffOn ℝ 1 (fun s : ℝ ↦ (s, s ^ 2)) (uIcc (0 : ℝ) 1)
      ).absolutelyContinuousOnInterval
  exact isAEHorizontalCurveOn_triangularHorizontalLift (by omega : 2 ≤ 3) ha zero_le_one hκ
    (mapsTo_univ _ _) 0

/-- At `t = 1`, the parabolic Heisenberg horizontal lift attains `(1, 1, 2 / 3)`. -/
theorem heisenbergParabolicLift_eval_one :
    triangularHorizontalLift (by omega : 2 ≤ 3) heisenbergTriangularCoeff
        (fun s ↦ (s, s ^ 2)) 0 0 1 =
      ![1, 1, (2 / 3 : ℝ)] := by
  rw [heisenbergParabolicLift_apply 1]; ext j; fin_cases j <;> norm_num

end TriangularLift

end Manifold
