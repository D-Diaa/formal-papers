/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ExteriorCalculus.KoszulTrimmed
public import PaperLib.Geometry.ExteriorCalculus.PolynomialInverse
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Uniform $L^2$-Stability of the Arnold–Falk–Winther Koszul Isomorphism

Scale-covariant $L^2$-stability bounds for the Arnold–Falk–Winther Koszul direct-sum isomorphism
`polyFormKoszulEquiv` (and its trimmed counterpart `trimmedPolyFormKoszulEquiv`) on $\theta$-chunky
star-shaped open domains `U ⊆ V`, together with the resulting $L^2$ dual-pairing estimate for
polynomial differential forms tested against `extDeriv μ + ν`.

## Main declarations

* `ExteriorCalculus.extDeriv_comp_add_smul`: scaling law for `extDeriv` under an affine homothety
  `y ↦ x₀ + h • y`.
* `ExteriorCalculus.comp_add_smul_mem_koszulSpace`: invariance of `koszulSpace` under centering at
  `x₀` and rescaling by `h`.
* `ExteriorCalculus.exists_polyFormKoszulEquiv_l2_le_of_chunky`: uniform `h_U`-scaled
  $L^2$-boundedness of `polyFormKoszulEquiv` on $\theta$-chunky star-shaped domains `U` with
  basepoint `x₀ ∈ closure U`.
* `ExteriorCalculus.exists_trimmedPolyFormKoszulEquiv_l2_le_of_chunky`: uniform `h_U`-scaled
  $L^2$-boundedness of `trimmedPolyFormKoszulEquiv`.
* `ExteriorCalculus.exists_polyForm_l2_le_of_koszul_pairing`: $L^2$-norm control of a polynomial
  `k`-form from wedge pairings against `extDeriv μ + ν`.
* `ExteriorCalculus.exists_nontrivial_koszul_stability_euclideanFin2`: concrete 2D unit-disk
  non-vacuity witness with simultaneously nonzero `μ`, `extDeriv μ`, `ν`, and `extDeriv μ + ν`.
-/

public section

noncomputable section

namespace ExteriorCalculus

open MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped RealInnerProductSpace

/-! ### Section 1: Affine Homothety Scaling of `extDeriv` and `koszulSpace` -/

section HomothetyScaling

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Precomposing a differential `ℓ`-form with the affine homothety `y ↦ x₀ + h • y` scales its
exterior derivative by `h`. -/
theorem extDeriv_comp_add_smul (x₀ : V) (h : ℝ) {ℓ : ℕ} (ω : DiffForm V ℓ) (y : V) :
    extDeriv (fun z ↦ ω (x₀ + h • z)) y = h • extDeriv ω (x₀ + h • y) := by
  rw [extDeriv, fderiv_comp_add_smul, ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  rfl

/-- Precomposing a form in `koszulSpace V x₀ r ℓ` with `y ↦ x₀ + h • y` lands in
`koszulSpace V 0 r ℓ`. -/
theorem comp_add_smul_mem_koszulSpace (x₀ : V) (h : ℝ) {r ℓ : ℕ}
    {μ : DiffForm V ℓ} (hμ : μ ∈ koszulSpace V x₀ r ℓ) :
    (fun y ↦ μ (x₀ + h • y)) ∈ koszulSpace V 0 r ℓ := by
  cases r with
  | zero =>
    rw [koszulSpace_zero_left, Submodule.mem_bot] at hμ ⊢
    subst hμ
    rfl
  | succ r =>
    obtain ⟨ω, hω, rfl⟩ := mem_koszulSpace_succ_iff.mp hμ
    refine mem_koszulSpace_succ_iff.mpr
      ⟨h • fun z ↦ ω (x₀ + h • z), Submodule.smul_mem _ h (comp_add_smul_mem_polyForm x₀ h hω), ?_⟩
    funext y
    simp [koszulDiff_apply]

end HomothetyScaling

/-! ### Section 2: Finite-Dimensional $L^2$ Bounds and Change of Variables -/

section FiniteDimL2

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- Opaque copy of a finite-dimensional subspace used to equip it with an $L^2$ inner-product
norm without conflicting with its subspace topology. -/
private def L2NormCarrier (X : Type*) : Type _ := X

/-- Every linear map between two `$L^2$-admissible` subspaces of differential forms is uniformly
bounded between their respective `$L^2$` norms. -/
private theorem exists_l2_map_le_of_isL2Admissible {k₁ k₂ : ℕ} {B₁ B₂ : Set V}
    {X : Submodule ℝ (DiffForm V k₁)} {Y : Submodule ℝ (DiffForm V k₂)}
    (hX : IsL2Admissible B₁ X) (hY : IsL2Admissible B₂ Y) (T : X →ₗ[ℝ] Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      Real.sqrt (formL2Inner B₂ k₂ (T x).1 (T x).1) ≤
        C * Real.sqrt (formL2Inner B₁ k₁ x.1 x.1) := by
  let _ : AddCommGroup (L2NormCarrier X) := inferInstanceAs (AddCommGroup X)
  let _ : Module ℝ (L2NormCarrier X) := inferInstanceAs (Module ℝ X)
  let _ : AddCommGroup (L2NormCarrier Y) := inferInstanceAs (AddCommGroup Y)
  let _ : Module ℝ (L2NormCarrier Y) := inferInstanceAs (Module ℝ Y)
  have _ : FiniteDimensional ℝ (L2NormCarrier X) := hX.finiteDimensional
  let coreX : InnerProductSpace.Core ℝ (L2NormCarrier X) :=
    { inner x y := formL2Inner B₁ k₁ (x : X).1 (y : X).1
      conj_inner_symm x y := formL2Inner_symm B₁ k₁ (y : X).1 (x : X).1
      re_inner_nonneg x := formL2Inner_self_nonneg B₁ k₁ (x : X).1
      definite x hx := Subtype.ext (hX.eq_zero_of_inner_self_eq_zero (x : X).1 (x : X).2 hx)
      add_left x y z := formL2Inner_add_left B₁ (hX.integrableOn (x : X).1 (x : X).2 _ (z : X).2)
        (hX.integrableOn (y : X).1 (y : X).2 _ (z : X).2)
      smul_left x y c := formL2Inner_smul_left B₁ k₁ c (x : X).1 (y : X).1 }
  let coreY : InnerProductSpace.Core ℝ (L2NormCarrier Y) :=
    { inner x y := formL2Inner B₂ k₂ (x : Y).1 (y : Y).1
      conj_inner_symm x y := formL2Inner_symm B₂ k₂ (y : Y).1 (x : Y).1
      re_inner_nonneg x := formL2Inner_self_nonneg B₂ k₂ (x : Y).1
      definite x hx := Subtype.ext (hY.eq_zero_of_inner_self_eq_zero (x : Y).1 (x : Y).2 hx)
      add_left x y z := formL2Inner_add_left B₂ (hY.integrableOn (x : Y).1 (x : Y).2 _ (z : Y).2)
        (hY.integrableOn (y : Y).1 (y : Y).2 _ (z : Y).2)
      smul_left x y c := formL2Inner_smul_left B₂ k₂ c (x : Y).1 (y : Y).1 }
  let _ : NormedAddCommGroup (L2NormCarrier X) := coreX.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (L2NormCarrier X) := InnerProductSpace.ofCore coreX.toCore
  let _ : NormedAddCommGroup (L2NormCarrier Y) := coreY.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (L2NormCarrier Y) := InnerProductSpace.ofCore coreY.toCore
  let T' : L2NormCarrier X →ₗ[ℝ] L2NormCarrier Y := T
  let TL : L2NormCarrier X →L[ℝ] L2NormCarrier Y := T'.toContinuousLinearMap
  refine ⟨‖TL‖ + 1, by positivity, fun x ↦ ?_⟩
  let x' : L2NormCarrier X := x
  have hnormX : ‖x'‖ = Real.sqrt (formL2Inner B₁ k₁ x.1 x.1) :=
    norm_eq_sqrt_real_inner x'
  have hnormY : ‖TL x'‖ = Real.sqrt (formL2Inner B₂ k₂ (T x).1 (T x).1) :=
    norm_eq_sqrt_real_inner (TL x')
  rw [← hnormY, ← hnormX]
  calc ‖TL x'‖ ≤ ‖TL‖ * ‖x'‖ := TL.le_opNorm x'
    _ ≤ (‖TL‖ + 1) * ‖x'‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x')

/-- Change of variables for `formL2Inner` under an affine homothety `y ↦ x₀ + h • y` (`h > 0`). -/
private theorem formL2Inner_preimage_add_smul (x₀ : V) {h : ℝ} (hh : 0 < h)
    {U : Set V} (hU : MeasurableSet U) (k : ℕ) (ω : DiffForm V k) :
    formL2Inner U k ω ω =
      h ^ finrank ℝ V *
        formL2Inner ((fun y ↦ x₀ + h • y) ⁻¹' U) k
          (fun y ↦ ω (x₀ + h • y)) (fun y ↦ ω (x₀ + h • y)) := by
  rw [formL2Inner_def, formL2Inner_def]
  have hU_pre : MeasurableSet ((fun y ↦ x₀ + h • y) ⁻¹' U) :=
    hU.preimage (by fun_prop)
  set g : V → ℝ := U.indicator fun x ↦ alternatingFormInner V k (ω x) (ω x)
  have htrans : ∫ x, g x = ∫ z, g (x₀ + z) := (integral_add_left_eq_self g x₀).symm
  have hsub : ∫ z, g (x₀ + z) = h ^ finrank ℝ V * ∫ y, g (x₀ + h • y) := by
    have hsmul' := Measure.integral_comp_smul (μ := (volume : Measure V)) (fun z ↦ g (x₀ + z)) h
    rw [abs_of_pos (inv_pos.mpr (pow_pos hh _)), smul_eq_mul] at hsmul'
    have hcancel :
        h ^ finrank ℝ V * ((h ^ finrank ℝ V)⁻¹ * ∫ z, g (x₀ + z)) = ∫ z, g (x₀ + z) := by
      field_simp
    rw [← hcancel, ← hsmul']
  have hind : (fun y ↦ g (x₀ + h • y)) =
      ((fun y ↦ x₀ + h • y) ⁻¹' U).indicator fun y ↦
        alternatingFormInner V k (ω (x₀ + h • y)) (ω (x₀ + h • y)) := by
    ext y
    by_cases hy : y ∈ (fun y ↦ x₀ + h • y) ⁻¹' U
    · have hx : x₀ + h • y ∈ U := hy
      simp [g, hy, hx]
    · have hx : x₀ + h • y ∉ U := hy
      simp [g, hy, hx]
  rw [← integral_indicator hU, htrans, hsub, hind, integral_indicator hU_pre]

/-- Translation invariance of `formL2Inner` on balls. -/
private theorem formL2Inner_ball_translate (y₀ : V) (ρ : ℝ) (k : ℕ) (ω : DiffForm V k) :
    formL2Inner (ball y₀ ρ) k ω ω =
      formL2Inner (ball (0 : V) ρ) k (fun z ↦ ω (y₀ + z)) (fun z ↦ ω (y₀ + z)) := by
  have h := formL2Inner_preimage_add_smul y₀ one_pos (U := ball y₀ ρ) measurableSet_ball k ω
  have hpre : (fun z : V ↦ y₀ + z) ⁻¹' ball y₀ ρ = ball (0 : V) ρ := by
    ext z
    simp [mem_ball]
  simpa only [one_pow, one_mul, one_smul, hpre] using h

/-- Monotonicity of `formL2Inner` for a polynomial differential form on bounded measurable sets. -/
private theorem sqrt_formL2Inner_mono_set_of_mem_polyForm {r k : ℕ} {η : DiffForm V k}
    (hη : η ∈ polyForm V r k) {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) (hS₂m : MeasurableSet S₂)
    (hS₂b : Bornology.IsBounded S₂) :
    Real.sqrt (formL2Inner S₁ k η η) ≤ Real.sqrt (formL2Inner S₂ k η η) := by
  refine Real.sqrt_le_sqrt ?_
  rw [formL2Inner_def, formL2Inner_def]
  have hint : IntegrableOn (fun x ↦ alternatingFormInner V k (η x) (η x)) S₂ volume :=
    (continuousOn_alternatingFormInner
      (contDiff_of_mem_polyForm hη).continuous.continuousOn
      (contDiff_of_mem_polyForm hη).continuous.continuousOn).integrableOn_of_subset_isCompact
      hS₂b.isCompact_closure hS₂m subset_closure hS₂b.measure_lt_top.ne
  exact setIntegral_mono_set hint (ae_of_all _ fun x ↦ alternatingFormInner_self_nonneg (η x))
    (Filter.Eventually.of_forall hsub)

/-- Reference-ball $L^2$-boundedness of `polyFormKoszulEquiv V 0 r ℓ` on `ball 0 2`. -/
private theorem exists_polyFormKoszulEquiv_ball_two_le (r ℓ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (μ : koszulSpace V 0 (r + 1) ℓ) (ν : koszulSpace V 0 r (ℓ + 1)),
        let τ : DiffForm V (ℓ + 1) := extDeriv μ.1 + ν.1
        Real.sqrt (formL2Inner (ball (0 : V) 2) ℓ μ.1 μ.1) ≤
          C * Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) τ τ) ∧
        Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) (extDeriv μ.1) (extDeriv μ.1)) ≤
          C * Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) τ τ) ∧
        Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) ν.1 ν.1) ≤
          C * Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) τ τ) := by
  let B₂ : Set V := ball (0 : V) 2
  have hB₂_adm1 : IsL2Admissible B₂ (polyForm V r (ℓ + 1)) :=
    isL2Admissible_polyForm isOpen_ball ⟨0, mem_ball_self two_pos⟩ isBounded_ball r (ℓ + 1)
  have hB₂_adm2 : IsL2Admissible B₂ (polyForm V (r + 1) ℓ) :=
    isL2Admissible_polyForm isOpen_ball ⟨0, mem_ball_self two_pos⟩ isBounded_ball (r + 1) ℓ
  let e := (polyFormKoszulEquiv V 0 r ℓ).symm
  let T₁ : polyForm V r (ℓ + 1) →ₗ[ℝ] polyForm V (r + 1) ℓ :=
    { toFun τ := ⟨(e τ).1.1, koszulSpace_le_polyForm 0 (r + 1) ℓ (e τ).1.2⟩
      map_add' τ₁ τ₂ := Subtype.ext (by simp [e])
      map_smul' c τ := Subtype.ext (by simp [e]) }
  let T₂ : polyForm V r (ℓ + 1) →ₗ[ℝ] polyForm V r (ℓ + 1) :=
    { toFun τ := ⟨extDeriv (e τ).1.1, extDeriv_mem_polyForm (T₁ τ).2⟩
      map_add' τ₁ τ₂ := Subtype.ext <| funext fun x ↦ by
        simp only [map_add, Prod.fst_add, Submodule.coe_add, Pi.add_apply]
        exact extDeriv_add
          ((contDiff_of_mem_polyForm (T₁ τ₁).2).differentiable (by simp) x)
          ((contDiff_of_mem_polyForm (T₁ τ₂).2).differentiable (by simp) x)
      map_smul' c τ := Subtype.ext <| funext fun _ ↦ by
        simp only [map_smul, Prod.smul_fst, SetLike.val_smul, RingHom.id_apply, extDeriv_smul]
        rfl }
  let T₃ : polyForm V r (ℓ + 1) →ₗ[ℝ] polyForm V r (ℓ + 1) :=
    { toFun τ := ⟨(e τ).2.1, koszulSpace_le_polyForm 0 r (ℓ + 1) (e τ).2.2⟩
      map_add' τ₁ τ₂ := Subtype.ext (by simp [e])
      map_smul' c τ := Subtype.ext (by simp [e]) }
  obtain ⟨C₁, hC₁, hT₁⟩ := exists_l2_map_le_of_isL2Admissible hB₂_adm1 hB₂_adm2 T₁
  obtain ⟨C₂, hC₂, hT₂⟩ := exists_l2_map_le_of_isL2Admissible hB₂_adm1 hB₂_adm1 T₂
  obtain ⟨C₃, hC₃, hT₃⟩ := exists_l2_map_le_of_isL2Admissible hB₂_adm1 hB₂_adm1 T₃
  let C : ℝ := max C₁ (max C₂ C₃)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC, fun μ ν ↦ ?_⟩
  let τp : polyForm V r (ℓ + 1) := polyFormKoszulEquiv V 0 r ℓ (μ, ν)
  have hτp_val : τp.1 = extDeriv μ.1 + ν.1 := polyFormKoszulEquiv_apply 0 r ℓ (μ, ν)
  have he_inv : e τp = (μ, ν) := (polyFormKoszulEquiv V 0 r ℓ).symm_apply_apply (μ, ν)
  have h1 := hT₁ τp
  have h2 := hT₂ τp
  have h3 := hT₃ τp
  have hT₁_val : (T₁ τp).1 = μ.1 := by simp [T₁, he_inv]
  have hT₂_val : (T₂ τp).1 = extDeriv μ.1 := by simp [T₂, he_inv]
  have hT₃_val : (T₃ τp).1 = ν.1 := by simp [T₃, he_inv]
  rw [hT₁_val, hτp_val] at h1
  rw [hT₂_val, hτp_val] at h2
  rw [hT₃_val, hτp_val] at h3
  have hnn : 0 ≤ Real.sqrt (formL2Inner B₂ (ℓ + 1) (extDeriv μ.1 + ν.1) (extDeriv μ.1 + ν.1)) :=
    Real.sqrt_nonneg _
  exact
    ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn),
     h2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hnn),
     h3.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hnn)⟩

/-- Uniform ball-comparison bound on `polyForm V r k` between `ball 0 3` and `ball 0 (θ / 2)`. -/
private theorem exists_polyForm_ball_three_le_ball_half_theta {θ : ℝ} (hθ : 0 < θ) (r k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ polyForm V r k,
      Real.sqrt (formL2Inner (ball (0 : V) 3) k η η) ≤
        C * Real.sqrt (formL2Inner (ball (0 : V) (θ / 2)) k η η) := by
  have hAdm₁ : IsL2Admissible (ball (0 : V) (θ / 2)) (polyForm V r k) :=
    isL2Admissible_polyForm isOpen_ball ⟨0, mem_ball_self (half_pos hθ)⟩ isBounded_ball r k
  have hAdm₂ : IsL2Admissible (ball (0 : V) 3) (polyForm V r k) :=
    isL2Admissible_polyForm isOpen_ball ⟨0, mem_ball_self (by norm_num)⟩ isBounded_ball r k
  obtain ⟨C, hC, hmap⟩ := exists_l2_map_le_of_isL2Admissible hAdm₁ hAdm₂ LinearMap.id
  exact ⟨C, hC, fun η hη ↦ hmap ⟨η, hη⟩⟩

end FiniteDimL2

/-! ### Section 3: Uniform Chunky Star-Shaped Koszul Stability and Dual-Pairing Bounds -/

section KoszulStability

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- **Uniform `h_U`-scaled $L^2$-stability of the Arnold–Falk–Winther Koszul isomorphism**:
for any chunkiness parameter `θ > 0` and degrees `r, ℓ : ℕ`, there exists `C > 0` (depending only
on `θ`, `V`, `r`, `ℓ`) such that on every `θ`-chunky star-shaped open domain `U` with basepoint
`x₀ ∈ closure U`, decomposing `τ = extDeriv μ + ν` (`μ ∈ koszulSpace V x₀ (r + 1) ℓ`,
`ν ∈ koszulSpace V x₀ r (ℓ + 1)`) satisfies `‖μ‖_{L²(U)} ≤ C h_U ‖τ‖_{L²(U)}`,
`‖extDeriv μ‖_{L²(U)} ≤ C ‖τ‖_{L²(U)}`, and `‖ν‖_{L²(U)} ≤ C ‖τ‖_{L²(U)}`. -/
theorem exists_polyFormKoszulEquiv_l2_le_of_chunky {θ : ℝ} (hθ : 0 < θ) (r ℓ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V), IsChunkyStarShaped θ U →
      ∀ (x₀ : V), x₀ ∈ closure (U : Set V) →
      ∀ (μ : koszulSpace V x₀ (r + 1) ℓ) (ν : koszulSpace V x₀ r (ℓ + 1)),
        let τ : DiffForm V (ℓ + 1) := extDeriv μ.1 + ν.1
        Real.sqrt (formL2Inner (U : Set V) ℓ μ.1 μ.1) ≤
          C * diam (U : Set V) * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ) ∧
        Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) (extDeriv μ.1) (extDeriv μ.1)) ≤
          C * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ) ∧
        Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) ν.1 ν.1) ≤
          C * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ) := by
  rcases Nat.eq_zero_or_pos (finrank ℝ V) with hd0 | hd_pos
  · refine ⟨1, one_pos, fun U _ x₀ _ μ ν ↦ ?_⟩
    dsimp only
    have hμ0 : μ.1 = 0 := by
      have hmem : μ.1 ∈ (⊥ : Submodule ℝ (DiffForm V ℓ)) :=
        koszulSpace_eq_bot_of_finrank_le (V := V) x₀ (r := r + 1) (ℓ := ℓ) (by omega) ▸ μ.2
      exact (Submodule.mem_bot ℝ).mp hmem
    have hν0 : ν.1 = 0 := by
      have hmem : ν.1 ∈ (⊥ : Submodule ℝ (DiffForm V (ℓ + 1))) :=
        koszulSpace_eq_bot_of_finrank_le (V := V) x₀ (r := r) (ℓ := ℓ + 1) (by omega) ▸ ν.2
      exact (Submodule.mem_bot ℝ).mp hmem
    have hd0_ext : extDeriv (0 : DiffForm V ℓ) = 0 := by
      ext x v
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp only [hμ0, hν0, hd0_ext, formL2Inner_zero_left, Real.sqrt_zero]
    exact ⟨mul_nonneg (mul_nonneg zero_le_one diam_nonneg) (Real.sqrt_nonneg _),
      mul_nonneg zero_le_one (Real.sqrt_nonneg _),
      mul_nonneg zero_le_one (Real.sqrt_nonneg _)⟩
  · obtain ⟨C_ref, hC_ref, href⟩ := exists_polyFormKoszulEquiv_ball_two_le (V := V) r ℓ
    obtain ⟨C_ball, hC_ball, hball_cmp⟩ :=
      exists_polyForm_ball_three_le_ball_half_theta (V := V) hθ r (ℓ + 1)
    refine ⟨C_ref * C_ball, mul_pos hC_ref hC_ball, fun U hU x₀ hx₀ μ ν ↦ ?_⟩
    dsimp only
    set h : ℝ := diam (U : Set V)
    have hh : 0 < h := hU.diam_pos hd_pos
    obtain ⟨x_c, hBU, -⟩ := hU.exists_ball_starConvex hd_pos
    have hxcU : x_c ∈ (U : Set V) := hBU (mem_ball_self (by positivity))
    let φ : V → V := fun y ↦ x₀ + h • y
    let Uhat : Set V := φ ⁻¹' (U : Set V)
    have hUhat_meas : MeasurableSet Uhat := U.isOpen.measurableSet.preimage (by fun_prop)
    have hUhat_sub_B2 : Uhat ⊆ ball (0 : V) 2 := fun y hy ↦ by
      have hxy : dist (φ y) x₀ ≤ h := by
        calc dist (φ y) x₀ ≤ diam (closure (U : Set V)) :=
              dist_le_diam_of_mem hU.isBounded.closure (subset_closure hy) hx₀
          _ = h := Metric.diam_closure (U : Set V)
      have hnorm : h * ‖y‖ ≤ h := by
        simpa only [φ, dist_self_add_left, norm_smul, Real.norm_of_nonneg hh.le] using hxy
      have hy1 : ‖y‖ ≤ 1 := by nlinarith
      rw [mem_ball_zero_iff]
      linarith
    have hUhat_bdd : Bornology.IsBounded Uhat := isBounded_ball.subset hUhat_sub_B2
    let yhat : V := h⁻¹ • (x_c - x₀)
    have hyhat_norm : ‖yhat‖ ≤ 1 := by
      have hxc_dist : dist x_c x₀ ≤ h := by
        calc dist x_c x₀ ≤ diam (closure (U : Set V)) :=
              dist_le_diam_of_mem hU.isBounded.closure (subset_closure hxcU) hx₀
          _ = h := Metric.diam_closure (U : Set V)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← dist_eq_norm]
      exact (inv_mul_le_one₀ hh).mpr hxc_dist
    have hByhat_sub_Uhat : ball yhat (θ / 2) ⊆ Uhat := fun y hy ↦ by
      have hdist : dist (φ y) x_c = h * dist y yhat := by
        have hsub : φ y - x_c = h • (y - yhat) := by
          simp only [φ, yhat, smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
          abel
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hh.le, ← dist_eq_norm]
      refine hBU ?_
      rw [mem_ball, hdist]
      have hy' : dist y yhat < θ / 2 := mem_ball.mp hy
      have hmul := mul_lt_mul_of_pos_left hy' hh
      linarith
    have hB2_sub_Byhat3 : ball (0 : V) 2 ⊆ ball yhat 3 := fun y hy ↦ by
      rw [mem_ball]
      calc dist y yhat ≤ dist y 0 + dist 0 yhat := dist_triangle y 0 yhat
        _ = ‖y‖ + ‖yhat‖ := by rw [dist_zero_right, dist_zero_left]
        _ < 2 + 1 := add_lt_add_of_lt_of_le (mem_ball_zero_iff.mp hy) hyhat_norm
        _ = 3 := by norm_num
    let μhat : koszulSpace V 0 (r + 1) ℓ :=
      ⟨fun y ↦ μ.1 (φ y), comp_add_smul_mem_koszulSpace x₀ h μ.2⟩
    let νhat : koszulSpace V 0 r (ℓ + 1) :=
      ⟨fun y ↦ h • ν.1 (φ y),
        Submodule.smul_mem _ h (comp_add_smul_mem_koszulSpace x₀ h ν.2)⟩
    let τ : DiffForm V (ℓ + 1) := extDeriv μ.1 + ν.1
    let τhat : DiffForm V (ℓ + 1) := extDeriv μhat.1 + νhat.1
    have hdμhat_eq : extDeriv μhat.1 = h • fun y ↦ extDeriv μ.1 (φ y) :=
      funext fun y ↦ extDeriv_comp_add_smul x₀ h μ.1 y
    have hνhat_eq : νhat.1 = h • fun y ↦ ν.1 (φ y) := rfl
    have hτhat_eq : τhat = h • fun y ↦ τ (φ y) := by
      funext y
      simp only [τhat, τ, Pi.add_apply, Pi.smul_apply, hdμhat_eq, hνhat_eq, smul_add]
    have hτhat_poly : τhat ∈ polyForm V r (ℓ + 1) :=
      (polyFormKoszulEquiv V 0 r ℓ (μhat, νhat)).2
    have hτhat_B2_le_Uhat :
        Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) τhat τhat) ≤
          C_ball * Real.sqrt (formL2Inner Uhat (ℓ + 1) τhat τhat) := by
      let τtilde : DiffForm V (ℓ + 1) := fun z ↦ τhat (yhat + z)
      have hτtilde_poly : τtilde ∈ polyForm V r (ℓ + 1) := by
        simpa only [one_smul] using comp_add_smul_mem_polyForm yhat (1 : ℝ) hτhat_poly
      calc Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) τhat τhat)
          ≤ Real.sqrt (formL2Inner (ball yhat 3) (ℓ + 1) τhat τhat) :=
            sqrt_formL2Inner_mono_set_of_mem_polyForm hτhat_poly hB2_sub_Byhat3
              measurableSet_ball isBounded_ball
        _ = Real.sqrt (formL2Inner (ball (0 : V) 3) (ℓ + 1) τtilde τtilde) := by
            rw [formL2Inner_ball_translate yhat 3 (ℓ + 1) τhat]
        _ ≤ C_ball * Real.sqrt (formL2Inner (ball (0 : V) (θ / 2)) (ℓ + 1) τtilde τtilde) :=
            hball_cmp τtilde hτtilde_poly
        _ = C_ball * Real.sqrt (formL2Inner (ball yhat (θ / 2)) (ℓ + 1) τhat τhat) := by
            rw [← formL2Inner_ball_translate yhat (θ / 2) (ℓ + 1) τhat]
        _ ≤ C_ball * Real.sqrt (formL2Inner Uhat (ℓ + 1) τhat τhat) :=
            mul_le_mul_of_nonneg_left
              (sqrt_formL2Inner_mono_set_of_mem_polyForm hτhat_poly hByhat_sub_Uhat
                hUhat_meas hUhat_bdd) hC_ball.le
    obtain ⟨href1, href2, href3⟩ := href μhat νhat
    have hscale_sqrt : ∀ (m : ℕ) (η : DiffForm V m),
        Real.sqrt (formL2Inner (U : Set V) m η η) =
          Real.sqrt (h ^ finrank ℝ V) *
            Real.sqrt (formL2Inner Uhat m (fun y ↦ η (φ y)) (fun y ↦ η (φ y))) := fun m η ↦ by
      rw [formL2Inner_preimage_add_smul x₀ hh U.isOpen.measurableSet m η,
        Real.sqrt_mul (pow_nonneg hh.le _)]
    have hsmul_sqrt : ∀ (m : ℕ) (η : DiffForm V m),
        Real.sqrt (formL2Inner Uhat m (h • η) (h • η)) =
          h * Real.sqrt (formL2Inner Uhat m η η) := fun m η ↦ by
      rw [formL2Inner_smul_left, formL2Inner_smul_right, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
    have hτhat_Uhat :
        Real.sqrt (h ^ finrank ℝ V) * Real.sqrt (formL2Inner Uhat (ℓ + 1) τhat τhat) =
          h * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ) := by
      rw [hτhat_eq, hsmul_sqrt, hscale_sqrt (ℓ + 1) τ]
      ring
    have hhd_nn : 0 ≤ Real.sqrt (h ^ finrank ℝ V) := Real.sqrt_nonneg _
    have hμhat_poly : μhat.1 ∈ polyForm V (r + 1) ℓ :=
      koszulSpace_le_polyForm 0 (r + 1) ℓ μhat.2
    have hdμhat_poly : extDeriv μhat.1 ∈ polyForm V r (ℓ + 1) :=
      extDeriv_mem_polyForm hμhat_poly
    have hνhat_poly : νhat.1 ∈ polyForm V r (ℓ + 1) :=
      koszulSpace_le_polyForm 0 r (ℓ + 1) νhat.2
    refine ⟨?_, ?_, ?_⟩
    · calc Real.sqrt (formL2Inner (U : Set V) ℓ μ.1 μ.1)
          = Real.sqrt (h ^ finrank ℝ V) * Real.sqrt (formL2Inner Uhat ℓ μhat.1 μhat.1) :=
            hscale_sqrt ℓ μ.1
        _ ≤ Real.sqrt (h ^ finrank ℝ V) *
              Real.sqrt (formL2Inner (ball (0 : V) 2) ℓ μhat.1 μhat.1) :=
            mul_le_mul_of_nonneg_left
              (sqrt_formL2Inner_mono_set_of_mem_polyForm hμhat_poly hUhat_sub_B2
                measurableSet_ball isBounded_ball) hhd_nn
        _ ≤ Real.sqrt (h ^ finrank ℝ V) *
              (C_ref * Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) τhat τhat)) :=
            mul_le_mul_of_nonneg_left href1 hhd_nn
        _ ≤ Real.sqrt (h ^ finrank ℝ V) *
              (C_ref * (C_ball * Real.sqrt (formL2Inner Uhat (ℓ + 1) τhat τhat))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hτhat_B2_le_Uhat hC_ref.le) hhd_nn
        _ = C_ref * C_ball *
              (Real.sqrt (h ^ finrank ℝ V) *
                Real.sqrt (formL2Inner Uhat (ℓ + 1) τhat τhat)) := by ring
        _ = C_ref * C_ball * h * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ) := by
            rw [hτhat_Uhat]; ring
    · have hmul :
          h * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) (extDeriv μ.1) (extDeriv μ.1)) ≤
            h * (C_ref * C_ball * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ)) := by
        calc h * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) (extDeriv μ.1) (extDeriv μ.1))
            = Real.sqrt (h ^ finrank ℝ V) *
                Real.sqrt (formL2Inner Uhat (ℓ + 1) (extDeriv μhat.1) (extDeriv μhat.1)) := by
              rw [hdμhat_eq, hsmul_sqrt, hscale_sqrt (ℓ + 1) (extDeriv μ.1)]; ring
          _ ≤ Real.sqrt (h ^ finrank ℝ V) *
                Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1)
                  (extDeriv μhat.1) (extDeriv μhat.1)) :=
              mul_le_mul_of_nonneg_left
                (sqrt_formL2Inner_mono_set_of_mem_polyForm hdμhat_poly hUhat_sub_B2
                  measurableSet_ball isBounded_ball) hhd_nn
          _ ≤ Real.sqrt (h ^ finrank ℝ V) *
                (C_ref * Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) τhat τhat)) :=
              mul_le_mul_of_nonneg_left href2 hhd_nn
          _ ≤ Real.sqrt (h ^ finrank ℝ V) *
                (C_ref * (C_ball * Real.sqrt (formL2Inner Uhat (ℓ + 1) τhat τhat))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hτhat_B2_le_Uhat hC_ref.le) hhd_nn
          _ = C_ref * C_ball *
                (Real.sqrt (h ^ finrank ℝ V) *
                  Real.sqrt (formL2Inner Uhat (ℓ + 1) τhat τhat)) := by ring
          _ = h * (C_ref * C_ball * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ)) := by
              rw [hτhat_Uhat]; ring
      exact le_of_mul_le_mul_left hmul hh
    · have hmul :
          h * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) ν.1 ν.1) ≤
            h * (C_ref * C_ball * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ)) := by
        calc h * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) ν.1 ν.1)
            = Real.sqrt (h ^ finrank ℝ V) *
                Real.sqrt (formL2Inner Uhat (ℓ + 1) νhat.1 νhat.1) := by
              rw [hνhat_eq, hsmul_sqrt, hscale_sqrt (ℓ + 1) ν.1]; ring
          _ ≤ Real.sqrt (h ^ finrank ℝ V) *
                Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) νhat.1 νhat.1) :=
              mul_le_mul_of_nonneg_left
                (sqrt_formL2Inner_mono_set_of_mem_polyForm hνhat_poly hUhat_sub_B2
                  measurableSet_ball isBounded_ball) hhd_nn
          _ ≤ Real.sqrt (h ^ finrank ℝ V) *
                (C_ref * Real.sqrt (formL2Inner (ball (0 : V) 2) (ℓ + 1) τhat τhat)) :=
              mul_le_mul_of_nonneg_left href3 hhd_nn
          _ ≤ Real.sqrt (h ^ finrank ℝ V) *
                (C_ref * (C_ball * Real.sqrt (formL2Inner Uhat (ℓ + 1) τhat τhat))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hτhat_B2_le_Uhat hC_ref.le) hhd_nn
          _ = C_ref * C_ball *
                (Real.sqrt (h ^ finrank ℝ V) *
                  Real.sqrt (formL2Inner Uhat (ℓ + 1) τhat τhat)) := by ring
          _ = h * (C_ref * C_ball * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ)) := by
              rw [hτhat_Uhat]; ring
      exact le_of_mul_le_mul_left hmul hh

/-- **Uniform `h_U`-scaled $L^2$-stability of `trimmedPolyFormKoszulEquiv`**: immediate restriction
of `exists_polyFormKoszulEquiv_l2_le_of_chunky` using `koszulSpace_mono`. -/
theorem exists_trimmedPolyFormKoszulEquiv_l2_le_of_chunky {θ : ℝ} (hθ : 0 < θ) (r ℓ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V), IsChunkyStarShaped θ U →
      ∀ (x₀ : V), x₀ ∈ closure (U : Set V) →
      ∀ (μ : koszulSpace V x₀ r ℓ) (ν : koszulSpace V x₀ r (ℓ + 1)),
        let τ : DiffForm V (ℓ + 1) := extDeriv μ.1 + ν.1
        Real.sqrt (formL2Inner (U : Set V) ℓ μ.1 μ.1) ≤
          C * diam (U : Set V) * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ) ∧
        Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) (extDeriv μ.1) (extDeriv μ.1)) ≤
          C * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ) ∧
        Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) ν.1 ν.1) ≤
          C * Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) τ τ) := by
  obtain ⟨C, hC, hbound⟩ := exists_polyFormKoszulEquiv_l2_le_of_chunky (V := V) hθ r ℓ
  exact ⟨C, hC, fun U hU x₀ hx₀ μ ν ↦
    hbound U hU x₀ hx₀ ⟨μ.1, koszulSpace_mono x₀ (Nat.le_succ r) ℓ μ.2⟩ ν⟩

/-- **$L^2$-norm control from Koszul wedge pairings**: if `ω ∈ polyForm V r k` (`k + (ℓ + 1) = d`)
satisfies `|∫_U ω ∧ (dμ + ν)| ≤ M₁ ‖μ‖_{L²(U)} + M₂ (‖dμ‖_{L²(U)} + ‖ν‖_{L²(U)})` for all
`(μ, ν) ∈ koszulSpace V x₀ (r + 1) ℓ × koszulSpace V x₀ r (ℓ + 1)` with `M₁, M₂ ≥ 0`, then
`‖ω‖_{L²(U)} ≤ C (h_U M₁ + M₂)` with `C > 0` depending only on `(θ, V, r, ℓ)`. -/
theorem exists_polyForm_l2_le_of_koszul_pairing {d : ℕ} [Fact (finrank ℝ V = d)]
    (o : Orientation ℝ V (Fin d)) {θ : ℝ} (hθ : 0 < θ) (r k ℓ : ℕ)
    (hkl : k + (ℓ + 1) = finrank ℝ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Opens V), IsChunkyStarShaped θ U →
      ∀ (x₀ : V), x₀ ∈ closure (U : Set V) →
      ∀ {ω : DiffForm V k}, ω ∈ polyForm V r k →
      ∀ {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ (μ : koszulSpace V x₀ (r + 1) ℓ) (ν : koszulSpace V x₀ r (ℓ + 1)),
        |formIntegral o (U : Set V) hkl (DiffForm.wedge ω (extDeriv μ.1 + ν.1))| ≤
          M₁ * Real.sqrt (formL2Inner (U : Set V) ℓ μ.1 μ.1) +
            M₂ * (Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) (extDeriv μ.1) (extDeriv μ.1)) +
              Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) ν.1 ν.1))) →
      Real.sqrt (formL2Inner (U : Set V) k ω ω) ≤ C * (diam (U : Set V) * M₁ + M₂) := by
  obtain ⟨C₀, hC₀, hkos⟩ := exists_polyFormKoszulEquiv_l2_le_of_chunky (V := V) hθ r ℓ
  refine ⟨2 * C₀, by positivity, fun U hU x₀ hx₀ {ω} hω {M₁ M₂} hM₁ hM₂ hpair ↦ ?_⟩
  let S : ℝ := Real.sqrt (formL2Inner (U : Set V) k ω ω)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (formL2Inner (U : Set V) k ω ω)) with hS0 | hS_pos
  · change S ≤ _
    dsimp only [S]
    rw [← hS0]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg diam_nonneg hM₁) hM₂)
  · let τ : DiffForm V (ℓ + 1) := DiffForm.hodgeStar o hkl ω
    have hτ_mem : τ ∈ polyForm V r (ℓ + 1) := by
      rw [show τ = fun x ↦ o.formHodgeStar hkl (ω x) from DiffForm.hodgeStar_def o hkl ω]
      exact formHodgeStar_mem_polyForm o hkl hω
    let p := (polyFormKoszulEquiv V x₀ r ℓ).symm ⟨τ, hτ_mem⟩
    have hp_eq : extDeriv p.1.1 + p.2.1 = τ := by
      have h := congrArg Subtype.val
        ((polyFormKoszulEquiv V x₀ r ℓ).apply_symm_apply ⟨τ, hτ_mem⟩)
      simpa only [polyFormKoszulEquiv_apply] using h
    obtain ⟨hb1, hb2, hb3⟩ := hkos U hU x₀ hx₀ p.1 p.2
    have hτ_norm : Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) (extDeriv p.1.1 + p.2.1)
        (extDeriv p.1.1 + p.2.1)) = S := by
      rw [hp_eq, formL2Inner_hodgeStar]
    rw [hτ_norm] at hb1 hb2 hb3
    have hS_sq : S * S =
        |formIntegral o (U : Set V) hkl (DiffForm.wedge ω (extDeriv p.1.1 + p.2.1))| := by
      rw [hp_eq, formIntegral_wedge_hodgeStar,
        abs_of_nonneg (formL2Inner_self_nonneg (U : Set V) k ω), ← sq,
        Real.sq_sqrt (formL2Inner_self_nonneg (U : Set V) k ω)]
    have hcomb : S * S ≤ (2 * C₀ * (diam (U : Set V) * M₁ + M₂)) * S := by
      calc S * S
          = |formIntegral o (U : Set V) hkl (DiffForm.wedge ω (extDeriv p.1.1 + p.2.1))| := hS_sq
        _ ≤ M₁ * Real.sqrt (formL2Inner (U : Set V) ℓ p.1.1 p.1.1) +
              M₂ * (Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) (extDeriv p.1.1) (extDeriv p.1.1)) +
                Real.sqrt (formL2Inner (U : Set V) (ℓ + 1) p.2.1 p.2.1)) := hpair p.1 p.2
        _ ≤ M₁ * (C₀ * diam (U : Set V) * S) + M₂ * (C₀ * S + C₀ * S) :=
            add_le_add (mul_le_mul_of_nonneg_left hb1 hM₁)
              (mul_le_mul_of_nonneg_left (add_le_add hb2 hb3) hM₂)
        _ ≤ (2 * C₀ * (diam (U : Set V) * M₁ + M₂)) * S := by
            have hterm : 0 ≤ C₀ * diam (U : Set V) * M₁ * S :=
              mul_nonneg (mul_nonneg (mul_nonneg hC₀.le diam_nonneg) hM₁) hS_pos.le
            linarith
    exact le_of_mul_le_mul_right hcomb hS_pos

end KoszulStability

/-! ### Section 4: Concrete 2D Unit-Disk Non-Vacuity Witness -/

section Witness

/-- Active non-vacuity witness on the 2D open unit disk `U = ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`
for `r = 1`, `ℓ = 0`, and `x₀ = 0 ∈ closure U`: there exist `(μ, ν)` in the Arnold–Falk–Winther
Koszul decomposition such that `μ`, `extDeriv μ`, `ν`, and `extDeriv μ + ν` all have strictly
positive $L^2(U)$ norms simultaneously. -/
theorem exists_nontrivial_koszul_stability_euclideanFin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let U : Opens E := ⟨ball 0 1, isOpen_ball⟩
    IsChunkyStarShaped 1 U ∧ (0 : E) ∈ closure (U : Set E) ∧
    ∃ (μ : koszulSpace E 0 2 0) (ν : koszulSpace E 0 1 1),
      0 < Real.sqrt (formL2Inner (U : Set E) 0 μ.1 μ.1) ∧
      0 < Real.sqrt (formL2Inner (U : Set E) 1 (extDeriv μ.1) (extDeriv μ.1)) ∧
      0 < Real.sqrt (formL2Inner (U : Set E) 1 ν.1 ν.1) ∧
      0 < Real.sqrt (formL2Inner (U : Set E) 1 (extDeriv μ.1 + ν.1) (extDeriv μ.1 + ν.1)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let U : Opens E := ⟨ball 0 1, isOpen_ball⟩
  have hU : IsChunkyStarShaped 1 U := isChunkyStarShaped_ball (0 : E) one_pos
  have hx₀ : (0 : E) ∈ closure (U : Set E) := subset_closure (mem_ball_self one_pos)
  refine ⟨hU, hx₀, ?_⟩
  let e₀ : E := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : E := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let dx₀ : E [⋀^Fin 1]→L[ℝ] ℝ :=
    alternatingFormEquiv E 1 (exteriorPower.ιMulti ℝ 1 ![e₀])
  let ω₂ : E [⋀^Fin 2]→L[ℝ] ℝ :=
    alternatingFormEquiv E 2 (exteriorPower.ιMulti ℝ 2 ![e₀, e₁])
  let μ₀ : DiffForm E 0 := koszulDiff (0 : E) (fun _ ↦ dx₀)
  have hμ₀_mem : μ₀ ∈ koszulSpace E 0 2 0 :=
    mem_koszulSpace_succ_iff.mpr ⟨fun _ ↦ dx₀, const_mem_polyForm 1 dx₀, rfl⟩
  let ν₀ : DiffForm E 1 := koszulDiff (0 : E) (fun _ ↦ ω₂)
  have hν₀_mem : ν₀ ∈ koszulSpace E 0 1 1 :=
    mem_koszulSpace_succ_iff.mpr ⟨fun _ ↦ ω₂, const_mem_polyForm 0 ω₂, rfl⟩
  have hpos_of_ne : ∀ {r' k' : ℕ} {η : DiffForm E k'}, η ∈ polyForm E r' k' → η ≠ 0 →
      0 < Real.sqrt (formL2Inner (U : Set E) k' η η) := fun {r' k' η} hη hne ↦ by
    have hAdm := hU.isL2Admissible_polyForm r' k'
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (formL2Inner_self_nonneg (U : Set E) k' η) ?_)
    intro h0
    exact hne (hAdm.eq_zero_of_inner_self_eq_zero η hη h0.symm)
  have horth := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have hn0 : ‖e₀‖ = 1 := horth.1 0
  have hn1 : ‖e₁‖ = 1 := horth.1 1
  have h01 : ⟪e₀, e₁⟫ = 0 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪e₁, e₀⟫ = 0 := horth.2 (by decide : (1 : Fin 2) ≠ 0)
  have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦ by
    have heval : μ₀ e₀ Fin.elim0 = 0 := by rw [h0]; rfl
    have hval : μ₀ e₀ Fin.elim0 = 1 := by
      have hcons : Matrix.vecCons e₀ Fin.elim0 = ![e₀] := by
        funext i; fin_cases i; rfl
      rw [show μ₀ e₀ Fin.elim0 = dx₀ ![e₀] by simp [μ₀, koszulDiff_apply, hcons],
        show dx₀ = alternatingFormEquiv E 1 (exteriorPower.ιMulti ℝ 1 ![e₀]) from rfl,
        alternatingFormEquiv_ιMulti_apply, Matrix.det_unique]
      simp [hn0]
    linarith
  have hdμ₀_ne : extDeriv μ₀ ≠ 0 := fun h0 ↦
    hμ₀_ne (eq_zero_of_mem_koszulSpace_of_extDeriv_eq_zero hμ₀_mem h0)
  have hν₀_ne : ν₀ ≠ 0 := fun h0 ↦ by
    have heval : ν₀ e₀ ![e₁] = 0 := by rw [h0]; rfl
    have hval : ν₀ e₀ ![e₁] = 1 := by
      have hcons : Matrix.vecCons e₀ ![e₁] = ![e₀, e₁] := by
        funext i; fin_cases i <;> rfl
      rw [show ν₀ e₀ ![e₁] = ω₂ ![e₀, e₁] by simp [ν₀, koszulDiff_apply, hcons],
        show ω₂ = alternatingFormEquiv E 2 (exteriorPower.ιMulti ℝ 2 ![e₀, e₁]) from rfl,
        alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two]
      simp [hn0, hn1, h01, h10]
    linarith
  let μ : koszulSpace E 0 2 0 := ⟨μ₀, hμ₀_mem⟩
  let ν : koszulSpace E 0 1 1 := ⟨ν₀, hν₀_mem⟩
  have hτ_ne : extDeriv μ.1 + ν.1 ≠ 0 := fun h0 ↦ by
    have hker : polyFormKoszulEquiv E 0 1 0 (μ, ν) = 0 := Subtype.ext h0
    have hpair0 : (μ, ν) = 0 := (polyFormKoszulEquiv E 0 1 0).injective (by simpa using hker)
    exact hμ₀_ne (congrArg (fun p : koszulSpace E 0 2 0 × koszulSpace E 0 1 1 ↦ p.1.1) hpair0)
  refine ⟨μ, ν,
    hpos_of_ne (koszulSpace_le_polyForm 0 2 0 μ.2) hμ₀_ne,
    hpos_of_ne (extDeriv_mem_polyForm (koszulSpace_le_polyForm 0 2 0 μ.2)) hdμ₀_ne,
    hpos_of_ne (koszulSpace_le_polyForm 0 1 1 ν.2) hν₀_ne,
    hpos_of_ne (polyFormKoszulEquiv E 0 1 0 (μ, ν)).2 hτ_ne⟩

end Witness

end ExteriorCalculus
