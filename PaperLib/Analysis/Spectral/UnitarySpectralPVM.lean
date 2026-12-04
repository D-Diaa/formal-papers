/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.SpectralMultiplicity
public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.Unitary

/-!
# Unitary Spectral Projection-Valued Measures and Circle Multiplication

Projection-valued spectral measure bridge for surjective complex-linear isometries
`U : H ≃ₗᵢ[ℂ] H` on a complex Hilbert space `H` via `MeasureTheory.unitaryEquivSpectralPVM U`
on `Metric.sphere (0 : ℂ) 1`, integer-power unitary group actions (`unitaryEquivZPow`), unitary
conjugacy invariance of spectral PVMs, unit-modulus `L²`-multiplication operators
(`mulUnitModulusEquiv`), and the canonical circle multiplication operator `mulCircleEquiv`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Section VII.2.
* M. Queffélec, *Substitution Dynamical Systems — Spectral Analysis*, 2nd ed., LNM 1294,
  Springer (2010), Chapter 2.
-/

public section

noncomputable section

open Filter Function Set Topology TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace MeasureTheory

/-! ### Private Circle Helpers -/

private local instance instFactTwoPiPosUSP : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma sphere_coe_ne_zero (z : Metric.sphere (0 : ℂ) 1) : (z : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero)

private lemma sphere_coe_norm (z : Metric.sphere (0 : ℂ) 1) : ‖(z : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.2

private lemma sphere_coe_inv_eq_star (z : Metric.sphere (0 : ℂ) 1) :
    (z : ℂ)⁻¹ = star (z : ℂ) := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, sphere_coe_norm z, one_pow, inv_one,
    Complex.ofReal_one, mul_one, Complex.star_def]

private def circleIdCMap : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def circleZPowCMap (k : ℤ) : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
  ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtype_val.zpow₀ k fun z ↦ Or.inl (sphere_coe_ne_zero z)⟩

private lemma homeomorphCircle'_zpow_eq_fourier (k : ℤ) (x : AddCircle (2 * π)) :
    ((AddCircle.homeomorphCircle' x : Circle) : ℂ) ^ k = fourier (T := 2 * π) k x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp, ← Complex.exp_int_mul,
      fourier_coe_apply]
    congr 1
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]

private lemma span_circleZPowCMap_closure_eq_top :
    (Submodule.span ℂ (Set.range circleZPowCMap)).topologicalClosure = ⊤ := by
  let h : AddCircle (2 * π) ≃ₜ Metric.sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  let Φ : C(Metric.sphere (0 : ℂ) 1, ℂ) ≃ₗᵢ[ℂ] C(AddCircle (2 * π), ℂ) :=
    { toFun := fun f ↦ f.comp ⟨h, h.continuous⟩
      invFun := fun g ↦ g.comp ⟨h.symm, h.symm.continuous⟩
      left_inv := fun f ↦ by ext z; simp
      right_inv := fun g ↦ by ext x; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun f ↦ by
        rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
        exact h.surjective.iSup_comp (fun z ↦ ‖f z‖) }
  rw [eq_top_iff]; intro f _
  have hmem :
      Φ f ∈ (Submodule.span ℂ (Set.range (fourier (T := 2 * π)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  have himg_sub : (Submodule.span ℂ (Set.range circleZPowCMap)).map Φ.toLinearMap =
      Submodule.span ℂ (Set.range (fourier (T := 2 * π))) := by
    rw [Submodule.map_span]; congr 1; ext g
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ ContinuousMap.ext fun x ↦
        (homeomorphCircle'_zpow_eq_fourier k x).symm⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ ContinuousMap.ext fun x ↦ homeomorphCircle'_zpow_eq_fourier k x⟩⟩
  have himg : Φ '' (Submodule.span ℂ (Set.range circleZPowCMap) : Set _) =
      (Submodule.span ℂ (Set.range (fourier (T := 2 * π))) : Set _) := by
    rw [← himg_sub]; rfl
  have hmem' : Φ f ∈ Φ '' closure (Submodule.span ℂ (Set.range circleZPowCMap) : Set _) := by
    have hcl :=
      Φ.toHomeomorph.image_closure (Submodule.span ℂ (Set.range circleZPowCMap) : Set _)
    change Φ '' closure _ = closure (Φ '' _) at hcl
    rw [hcl, himg]; exact hmem
  rcases hmem' with ⟨f', hf', hff'⟩
  rwa [← Φ.injective hff']

private lemma starAlgHom_circle_ext_of_continuous {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] (φ ψ : C(Metric.sphere (0 : ℂ) 1, ℂ) →⋆ₐ[ℂ] A)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hid : φ circleIdCMap = ψ circleIdCMap) :
    φ = ψ := by
  let W : Submodule ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) :=
    { carrier := {g | φ g = ψ g}
      add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change φ (g₁ + g₂) = ψ (g₁ + g₂); rw [map_add, map_add, h₁, h₂]
      zero_mem' := by change φ 0 = ψ 0; rw [map_zero, map_zero]
      smul_mem' := fun c {g} hg ↦ by change φ (c • g) = ψ (c • g); rw [map_smul, map_smul, hg] }
  have hsub : Submodule.span ℂ (Set.range circleZPowCMap) ≤ W := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
    change φ (circleZPowCMap k) = ψ (circleZPowCMap k)
    induction k using Int.induction_on with
    | zero =>
      rw [show circleZPowCMap 0 = 1 by ext z; simp [circleZPowCMap], map_one, map_one]
    | succ n _ =>
      rw [show circleZPowCMap (n + 1 : ℤ) = circleIdCMap ^ (n + 1) by
        ext z; simp [circleZPowCMap, circleIdCMap]; norm_cast, map_pow, map_pow, hid]
    | pred n _ =>
      have hp : circleZPowCMap (-(n : ℤ) - 1) = (star circleIdCMap) ^ (n + 1) := by
        ext z; rw [show (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by omega]
        simp only [circleZPowCMap, circleIdCMap, ContinuousMap.coe_mk, ContinuousMap.coe_pow,
          Pi.pow_apply, ContinuousMap.star_apply, zpow_neg, zpow_natCast, ← inv_pow,
          sphere_coe_inv_eq_star]
      rw [hp, map_pow, map_pow, map_star, map_star, hid]
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← span_circleZPowCMap_closure_eq_top]
    exact Submodule.topologicalClosure_minimal _ hsub (isClosed_eq hφ hψ)
  refine StarAlgHom.ext fun g ↦ ?_
  have hg : g ∈ W := by rw [htop]; trivial
  exact hg

/-! ### 1. Unit-Modulus Multiplication Operators on `L²` -/

section MulUnitModulus

private lemma memLp_mul_unit_modulus {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {φ : α → ℂ} (hφ : Measurable φ) (hnorm : ∀ x, ‖φ x‖ = 1) (f : Lp ℂ 2 μ) :
    MemLp (fun x ↦ φ x * f x) 2 μ :=
  (Lp.memLp f).norm.mono' (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x ↦ by rw [norm_mul, hnorm x, one_mul])

private def mulUnitModulusLI {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℂ) (hφ : Measurable φ) (hnorm : ∀ x, ‖φ x‖ = 1) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_mul_unit_modulus μ hφ hnorm f).toLp (fun x ↦ φ x * f x)
  map_add' f g := Lp.ext <| by
    filter_upwards [(memLp_mul_unit_modulus μ hφ hnorm (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_mul_unit_modulus μ hφ hnorm f).toLp _)
        ((memLp_mul_unit_modulus μ hφ hnorm g).toLp _),
      (memLp_mul_unit_modulus μ hφ hnorm f).coeFn_toLp,
      (memLp_mul_unit_modulus μ hφ hnorm g).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_mul_unit_modulus μ hφ hnorm (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_mul_unit_modulus μ hφ hnorm f).toLp _),
      (memLp_mul_unit_modulus μ hφ hnorm f).coeFn_toLp] with x h1 h2 h3 h4
    simp only [RingHom.id_apply] at h3 ⊢
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]; ring
  norm_map' f := by
    change ‖(memLp_mul_unit_modulus μ hφ hnorm f).toLp (fun x ↦ φ x * f x)‖ = ‖f‖
    have hnorm_eq : eLpNorm (fun x ↦ φ x * f x) 2 μ = eLpNorm (f : α → ℂ) 2 μ :=
      eLpNorm_congr_norm_ae (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
        (Lp.aestronglyMeasurable f)
        (Eventually.of_forall fun x ↦ by rw [norm_mul, hnorm x, one_mul])
    rw [Lp.norm_toLp, Lp.norm_def, hnorm_eq]

private lemma coeFn_mulUnitModulusLI {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℂ) (hφ : Measurable φ) (hnorm : ∀ x, ‖φ x‖ = 1) (f : Lp ℂ 2 μ) :
    ⇑(mulUnitModulusLI μ φ hφ hnorm f) =ᵐ[μ] fun x ↦ φ x * f x :=
  (memLp_mul_unit_modulus μ hφ hnorm f).coeFn_toLp

/-- The unitary multiplication operator `f ↦ φ * f` on `Lp ℂ 2 μ` associated with a measurable
unit-modulus function `φ : α → ℂ` (`‖φ x‖ = 1` for all `x`). -/
def mulUnitModulusEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℂ) (hφ : Measurable φ) (hnorm : ∀ x, ‖φ x‖ = 1) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  let ψ : α → ℂ := fun x ↦ (φ x)⁻¹
  have hψ_norm : ∀ x, ‖ψ x‖ = 1 := fun x ↦ by simp [ψ, hnorm x]
  LinearIsometryEquiv.ofLinearIsometry (mulUnitModulusLI μ φ hφ hnorm)
    (mulUnitModulusLI μ ψ hφ.inv hψ_norm).toLinearMap
    (LinearMap.ext fun f ↦ Lp.ext <| by
      change ⇑(mulUnitModulusLI μ φ hφ hnorm (mulUnitModulusLI μ ψ hφ.inv hψ_norm f)) =ᵐ[μ] ⇑f
      filter_upwards [coeFn_mulUnitModulusLI μ φ hφ hnorm _,
        coeFn_mulUnitModulusLI μ ψ hφ.inv hψ_norm f] with x h1 h2
      rw [h1, h2,
        mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hnorm x]; exact one_ne_zero))])
    (LinearMap.ext fun f ↦ Lp.ext <| by
      change ⇑(mulUnitModulusLI μ ψ hφ.inv hψ_norm (mulUnitModulusLI μ φ hφ hnorm f)) =ᵐ[μ] ⇑f
      filter_upwards [coeFn_mulUnitModulusLI μ ψ hφ.inv hψ_norm _,
        coeFn_mulUnitModulusLI μ φ hφ hnorm f] with x h1 h2
      rw [h1, h2,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hnorm x]; exact one_ne_zero))])

/-- Almost-everywhere pointwise action of `MeasureTheory.mulUnitModulusEquiv`. -/
theorem coeFn_mulUnitModulusEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℂ) (hφ : Measurable φ) (hnorm : ∀ x, ‖φ x‖ = 1) (f : Lp ℂ 2 μ) :
    ⇑(mulUnitModulusEquiv μ φ hφ hnorm f) =ᵐ[μ] fun x ↦ φ x * f x :=
  coeFn_mulUnitModulusLI μ φ hφ hnorm f

/-- Definitional characterization of `MeasureTheory.mulUnitModulusEquiv`. -/
lemma mulUnitModulusEquiv_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℂ) (hφ : Measurable φ) (hnorm : ∀ x, ‖φ x‖ = 1) (f : Lp ℂ 2 μ)
    (hf : MemLp (fun x ↦ φ x * f x) 2 μ) :
    mulUnitModulusEquiv μ φ hφ hnorm f = hf.toLp (fun x ↦ φ x * f x) :=
  Lp.ext ((coeFn_mulUnitModulusEquiv μ φ hφ hnorm f).trans hf.coeFn_toLp.symm)

/-- Almost-everywhere pointwise action of `(MeasureTheory.mulUnitModulusEquiv μ φ hφ hnorm).symm`.
-/
theorem coeFn_mulUnitModulusEquiv_symm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℂ) (hφ : Measurable φ) (hnorm : ∀ x, ‖φ x‖ = 1) (f : Lp ℂ 2 μ) :
    ⇑((mulUnitModulusEquiv μ φ hφ hnorm).symm f) =ᵐ[μ] fun x ↦ (φ x)⁻¹ * f x :=
  coeFn_mulUnitModulusLI μ (fun x ↦ (φ x)⁻¹) hφ.inv (fun x ↦ by simp [hnorm x]) f

end MulUnitModulus

/-! ### 2. Unitary `LinearIsometryEquiv` Spectral PVM Bridge -/

section UnitaryEquivBridge

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Every surjective linear isometry `U : H ≃ₗᵢ[ℂ] H` defines a unitary element of `H →L[ℂ] H`.
-/
theorem linearIsometryEquiv_toCLM_mem_unitary (U : H ≃ₗᵢ[ℂ] H) :
    (U : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
  let u := Unitary.linearIsometryEquiv.symm U
  have hu : (u : H →L[ℂ] H) = (U : H →L[ℂ] H) := Unitary.coe_symm_linearIsometryEquiv_apply U
  exact hu ▸ u.property

/-- The projection-valued spectral measure on `Metric.sphere (0 : ℂ) 1` associated with a unitary
operator `U : H ≃ₗᵢ[ℂ] H`. -/
def unitaryEquivSpectralPVM (U : H ≃ₗᵢ[ℂ] H) :
    ProjValMeasure (Metric.sphere (0 : ℂ) 1) H :=
  unitarySpectralPVM (U : H →L[ℂ] H) (linearIsometryEquiv_toCLM_mem_unitary U)

/-- Definitional unfolding of `MeasureTheory.unitaryEquivSpectralPVM`. -/
lemma unitaryEquivSpectralPVM_def (U : H ≃ₗᵢ[ℂ] H) :
    unitaryEquivSpectralPVM U =
      unitarySpectralPVM (U : H →L[ℂ] H) (linearIsometryEquiv_toCLM_mem_unitary U) := by rfl

/-- Total mass of the diagonal spectral measure of `unitaryEquivSpectralPVM U` at `ξ` equals
`‖ξ‖ₑ ^ 2`. -/
theorem unitaryEquivSpectralPVM_diag_univ (U : H ≃ₗᵢ[ℂ] H) (ξ : H) :
    (unitaryEquivSpectralPVM U).diag ξ Set.univ = ‖ξ‖ₑ ^ 2 :=
  (unitaryEquivSpectralPVM U).diag_univ ξ

/-- Integrating the circle inclusion `Subtype.val` against `unitaryEquivSpectralPVM U` recovers
`(U : H →L[ℂ] H)`. -/
theorem unitaryEquivSpectralPVM_integral_id (U : H ≃ₗᵢ[ℂ] H) :
    (unitaryEquivSpectralPVM U).integral
      (BoundedBorelFunction.ofContinuousMap ⟨Subtype.val, continuous_subtype_val⟩) =
      (U : H →L[ℂ] H) :=
  unitarySpectralPVM_integral_id (U : H →L[ℂ] H) (linearIsometryEquiv_toCLM_mem_unitary U)

/-- Integer powers `U^k` (`k : ℤ`) of a unitary operator `U : H ≃ₗᵢ[ℂ] H` as a group action by
linear isometric equivalences. -/
def unitaryEquivZPow (U : H ≃ₗᵢ[ℂ] H) (k : ℤ) : H ≃ₗᵢ[ℂ] H :=
  Unitary.linearIsometryEquiv ((Unitary.linearIsometryEquiv.symm U) ^ k)

/-- Definitional unfolding of `MeasureTheory.unitaryEquivZPow`. -/
lemma unitaryEquivZPow_def (U : H ≃ₗᵢ[ℂ] H) (k : ℤ) :
    unitaryEquivZPow U k =
      Unitary.linearIsometryEquiv ((Unitary.linearIsometryEquiv.symm U) ^ k) := by rfl

/-- At exponent `0`, `unitaryEquivZPow U 0` is the identity equivalence. -/
@[simp] lemma unitaryEquivZPow_zero (U : H ≃ₗᵢ[ℂ] H) :
    unitaryEquivZPow U 0 = LinearIsometryEquiv.refl ℂ H := by
  rw [unitaryEquivZPow_def, zpow_zero, map_one]; rfl

/-- At exponent `1`, `unitaryEquivZPow U 1` equals `U`. -/
@[simp] lemma unitaryEquivZPow_one (U : H ≃ₗᵢ[ℂ] H) : unitaryEquivZPow U 1 = U := by
  rw [unitaryEquivZPow_def, zpow_one, MulEquiv.apply_symm_apply]

/-- At exponent `-1`, `unitaryEquivZPow U (-1)` equals `U.symm`. -/
@[simp] lemma unitaryEquivZPow_neg_one (U : H ≃ₗᵢ[ℂ] H) : unitaryEquivZPow U (-1) = U.symm := by
  ext v
  have hclm : (unitaryEquivZPow U (-1) : H →L[ℂ] H) = (U.symm : H →L[ℂ] H) := by
    rw [unitaryEquivZPow_def, Unitary.coe_linearIsometryEquiv_apply, zpow_neg_one,
      ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_symm_linearIsometryEquiv_apply,
      LinearIsometryEquiv.star_eq_symm]
  exact congrArg (fun T : H →L[ℂ] H ↦ T v) hclm

/-- Group action law `U^{m + n} v = U^m (U^n v)` for `MeasureTheory.unitaryEquivZPow`. -/
theorem unitaryEquivZPow_add (U : H ≃ₗᵢ[ℂ] H) (m n : ℤ) (v : H) :
    unitaryEquivZPow U (m + n) v = unitaryEquivZPow U m (unitaryEquivZPow U n v) := by
  have hmul : unitaryEquivZPow U (m + n) = unitaryEquivZPow U m * unitaryEquivZPow U n := by
    rw [unitaryEquivZPow_def, zpow_add, map_mul]; rfl
  rw [hmul]; rfl

/-- Negating the exponent of `unitaryEquivZPow` yields the inverse linear isometry equivalence. -/
theorem unitaryEquivZPow_neg (U : H ≃ₗᵢ[ℂ] H) (k : ℤ) :
    unitaryEquivZPow U (-k) = (unitaryEquivZPow U k).symm := by
  refine LinearIsometryEquiv.ext fun v ↦ (unitaryEquivZPow U k).injective ?_
  rw [← unitaryEquivZPow_add, add_neg_cancel, unitaryEquivZPow_zero,
    LinearIsometryEquiv.apply_symm_apply]; rfl

/-- Multiplicative exponent law `(U^m)^k = U^{m * k}` for `MeasureTheory.unitaryEquivZPow`. -/
theorem unitaryEquivZPow_zpow (U : H ≃ₗᵢ[ℂ] H) (m k : ℤ) :
    unitaryEquivZPow (unitaryEquivZPow U m) k = unitaryEquivZPow U (m * k) := by
  rw [unitaryEquivZPow_def, unitaryEquivZPow_def, unitaryEquivZPow_def,
    MulEquiv.symm_apply_apply, ← zpow_mul]

/-- Agreement of `unitaryEquivZPow U (n : ℤ)` with `n`-fold forward iteration `U^[n]`. -/
theorem unitaryEquivZPow_natCast (U : H ≃ₗᵢ[ℂ] H) (n : ℕ) (v : H) :
    unitaryEquivZPow U (n : ℤ) v = (U^[n]) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm (n : ℤ) 1, unitaryEquivZPow_add, unitaryEquivZPow_one,
      Function.iterate_succ_apply', ih]

/-- Agreement of `unitaryEquivZPow U (-(n : ℤ))` with `n`-fold inverse iteration `U.symm^[n]`.
-/
theorem unitaryEquivZPow_neg_natCast (U : H ≃ₗᵢ[ℂ] H) (n : ℕ) (v : H) :
    unitaryEquivZPow U (-(n : ℤ)) v = (U.symm^[n]) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, neg_add, add_comm (-(n : ℤ)) (-1), unitaryEquivZPow_add,
      unitaryEquivZPow_neg_one, Function.iterate_succ_apply', ih]

/-- Coercing `unitaryEquivZPow U k` to continuous linear maps agrees with the `k`-th unitary
group power of `(U : H →L[ℂ] H)`. -/
theorem unitaryEquivZPow_toCLM (U : H ≃ₗᵢ[ℂ] H) (k : ℤ) :
    (unitaryEquivZPow U k : H →L[ℂ] H) =
      (((⟨(U : H →L[ℂ] H), linearIsometryEquiv_toCLM_mem_unitary U⟩ :
        unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  rw [unitaryEquivZPow_def, Unitary.coe_linearIsometryEquiv_apply,
    show Unitary.linearIsometryEquiv.symm U =
      ⟨(U : H →L[ℂ] H), linearIsometryEquiv_toCLM_mem_unitary U⟩ from
      Subtype.ext (Unitary.coe_symm_linearIsometryEquiv_apply U)]

/-- Integrating `z ↦ (z : ℂ) ^ k` against `unitaryEquivSpectralPVM U` recovers
`(unitaryEquivZPow U k : H →L[ℂ] H)`. -/
theorem unitaryEquivSpectralPVM_integral_zpow (U : H ≃ₗᵢ[ℂ] H) (k : ℤ) :
    (unitaryEquivSpectralPVM U).integral
      (BoundedBorelFunction.ofContinuousMap
        ⟨fun z : Metric.sphere (0 : ℂ) 1 ↦ (z : ℂ) ^ k,
          continuous_subtype_val.zpow₀ k fun z ↦
            Or.inl (norm_ne_zero_iff.mp
              (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero))⟩) =
      (unitaryEquivZPow U k : H →L[ℂ] H) := by
  rw [unitaryEquivSpectralPVM_def, unitarySpectralPVM_integral_zpow, ← unitaryEquivZPow_toCLM]

/-- Integer-power moment identity in the second slot:
`⟪ξ, unitaryEquivZPow U k ξ⟫_ℂ = ∫ z, (z : ℂ) ^ k ∂((unitaryEquivSpectralPVM U).diag ξ)`. -/
theorem inner_unitaryEquivZPow_right (U : H ≃ₗᵢ[ℂ] H) (k : ℤ) (ξ : H) :
    ⟪ξ, unitaryEquivZPow U k ξ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂((unitaryEquivSpectralPVM U).diag ξ) := by
  have h := inner_unitary_zpow_right (U : H →L[ℂ] H) (linearIsometryEquiv_toCLM_mem_unitary U) k ξ
  rwa [← unitaryEquivZPow_toCLM U k] at h

/-- Integer-power moment identity in the first slot:
`⟪unitaryEquivZPow U k ξ, ξ⟫_ℂ = ∫ z, star (z : ℂ) ^ k ∂((unitaryEquivSpectralPVM U).diag ξ)`.
-/
theorem inner_unitaryEquivZPow_left (U : H ≃ₗᵢ[ℂ] H) (k : ℤ) (ξ : H) :
    ⟪unitaryEquivZPow U k ξ, ξ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1,
        star (z : ℂ) ^ k ∂((unitaryEquivSpectralPVM U).diag ξ) := by
  have h := inner_unitary_zpow_left (U : H →L[ℂ] H) (linearIsometryEquiv_toCLM_mem_unitary U) k ξ
  rwa [← unitaryEquivZPow_toCLM U k] at h

private lemma unitaryCircleRep_intertwines {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v)) :
    unitaryCircleRep (V : K →L[ℂ] K) (linearIsometryEquiv_toCLM_mem_unitary V) =
      W.conjStarAlgEquiv.toStarAlgHom.comp
        (unitaryCircleRep (U : H →L[ℂ] H) (linearIsometryEquiv_toCLM_mem_unitary U)) := by
  refine starAlgHom_circle_ext_of_continuous _ _
    (by rw [unitaryCircleRep_def]; exact cfcHomSuperset_continuous _ _)
    (by rw [unitaryCircleRep_def]
        exact W.continuous_conjStarAlgEquiv.comp (cfcHomSuperset_continuous _ _)) ?_
  rw [StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply, circleIdCMap,
    unitaryCircleRep_id, unitaryCircleRep_id]
  ext y; change V y = W (U (W.symm y)); rw [hW (W.symm y), W.apply_symm_apply]

/-- **Unitary conjugacy invariance of spectral PVMs**: if `W : H ≃ₗᵢ[ℂ] K` intertwines `U` and
`V`, then `unitaryEquivSpectralPVM V` equals `(unitaryEquivSpectralPVM U).unitaryConj W`. -/
theorem unitaryEquivSpectralPVM_eq_unitaryConj {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v)) :
    unitaryEquivSpectralPVM V = (unitaryEquivSpectralPVM U).unitaryConj W := by
  refine ProjValMeasure.ext fun B hB ↦ ?_
  rw [unitaryEquivSpectralPVM_def, unitarySpectralPVM_def, unitaryCircleRep_intertwines W hW,
    StarAlgHom.ofRepresentation_proj_conj, ProjValMeasure.unitaryConj_proj]; rfl

/-- If `W : H ≃ₗᵢ[ℂ] K` intertwines `U` and `V`, then `W` preserves diagonal spectral measures.
-/
theorem unitaryEquivSpectralPVM_diag_of_intertwines {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v)) (ξ : H) :
    (unitaryEquivSpectralPVM V).diag (W ξ) = (unitaryEquivSpectralPVM U).diag ξ := by
  rw [unitaryEquivSpectralPVM_eq_unitaryConj W hW, ProjValMeasure.unitaryConj_diag,
    W.symm_apply_apply]

/-- If `W : H ≃ₗᵢ[ℂ] K` intertwines `U` and `V`, then `W` intertwines their spectral
projections. -/
theorem unitaryEquivSpectralPVM_proj_of_intertwines {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v))
    {B : Set (Metric.sphere (0 : ℂ) 1)} (hB : MeasurableSet B) (ξ : H) :
    (unitaryEquivSpectralPVM V).proj B hB (W ξ) =
      W ((unitaryEquivSpectralPVM U).proj B hB ξ) := by
  rw [unitaryEquivSpectralPVM_eq_unitaryConj W hW, ProjValMeasure.unitaryConj_proj,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.symm_apply_apply]

end UnitaryEquivBridge

/-! ### 3. Circle Multiplication Operator and Its Spectral PVM -/

section MulCircle

/-- The unitary multiplication operator `(M_z f)(z) = z * f(z)` on `Lp ℂ 2 σ` for any Borel
measure `σ` on the complex unit circle `Metric.sphere (0 : ℂ) 1`. -/
def mulCircleEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1)) : Lp ℂ 2 σ ≃ₗᵢ[ℂ] Lp ℂ 2 σ :=
  mulUnitModulusEquiv σ (fun z : Metric.sphere (0 : ℂ) 1 ↦ (z : ℂ))
    continuous_subtype_val.measurable sphere_coe_norm

/-- Almost-everywhere pointwise action of `MeasureTheory.mulCircleEquiv σ`. -/
theorem coeFn_mulCircleEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1)) (f : Lp ℂ 2 σ) :
    ⇑(mulCircleEquiv σ f) =ᵐ[σ] fun z ↦ (z : ℂ) * f z :=
  coeFn_mulUnitModulusEquiv σ _ continuous_subtype_val.measurable sphere_coe_norm f

/-- Almost-everywhere pointwise action of `(MeasureTheory.mulCircleEquiv σ).symm`. -/
theorem coeFn_mulCircleEquiv_symm (σ : Measure (Metric.sphere (0 : ℂ) 1)) (f : Lp ℂ 2 σ) :
    ⇑((mulCircleEquiv σ).symm f) =ᵐ[σ] fun z ↦ (z : ℂ)⁻¹ * f z :=
  coeFn_mulUnitModulusEquiv_symm σ _ continuous_subtype_val.measurable sphere_coe_norm f

/-- Almost-everywhere pointwise action of integer powers of `MeasureTheory.mulCircleEquiv σ`. -/
theorem coeFn_mulCircleEquiv_zpow (σ : Measure (Metric.sphere (0 : ℂ) 1)) (k : ℤ)
    (f : Lp ℂ 2 σ) :
    ⇑(unitaryEquivZPow (mulCircleEquiv σ) k f) =ᵐ[σ] fun z ↦ (z : ℂ) ^ k * f z := by
  induction k using Int.induction_on with
  | zero => rw [unitaryEquivZPow_zero]; filter_upwards with z; simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, unitaryEquivZPow_add, unitaryEquivZPow_one]
    filter_upwards [coeFn_mulCircleEquiv σ (unitaryEquivZPow (mulCircleEquiv σ) n f), ih]
      with z h1 h2
    rw [h1, h2, zpow_add₀ (sphere_coe_ne_zero z), zpow_one, mul_assoc]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by ring, unitaryEquivZPow_add,
      unitaryEquivZPow_neg_one]
    filter_upwards [coeFn_mulCircleEquiv_symm σ (unitaryEquivZPow (mulCircleEquiv σ) (-n) f), ih]
      with z h1 h2
    rw [h1, h2, zpow_add₀ (sphere_coe_ne_zero z), zpow_neg_one, mul_assoc]

/-- The spectral PVM of `MeasureTheory.mulCircleEquiv σ` is the canonical multiplication PVM
`TauCeti.ProjValMeasure.mulIndicator σ`. -/
theorem unitaryEquivSpectralPVM_mulCircleEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1)) :
    unitaryEquivSpectralPVM (mulCircleEquiv σ) = ProjValMeasure.mulIndicator σ := by
  symm; rw [unitaryEquivSpectralPVM_def, unitarySpectralPVM_def]
  refine (ProjValMeasure.eq_ofRepresentation_iff _ _ fun _ ↦ inferInstance).mpr ?_
  let φ : C(Metric.sphere (0 : ℂ) 1, ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ) :=
    (ProjValMeasure.mulIndicator σ).integral.comp BoundedBorelFunction.ofContinuousMap
  have hid : φ circleIdCMap =
      unitaryCircleRep (mulCircleEquiv σ : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ)
        (linearIsometryEquiv_toCLM_mem_unitary (mulCircleEquiv σ)) circleIdCMap := by
    rw [circleIdCMap, unitaryCircleRep_id]; ext f : 1; refine Lp.ext ?_
    filter_upwards [PaperLib.SpectralMultiplicity.coeFn_mulIndicator_integral σ
        (BoundedBorelFunction.ofContinuousMap ⟨Subtype.val, continuous_subtype_val⟩) f,
      coeFn_mulCircleEquiv σ f] with z h1 h2
    rw [BoundedBorelFunction.ofContinuousMap_apply] at h1; exact h1.trans h2.symm
  have heq := starAlgHom_circle_ext_of_continuous φ _
    ((ProjValMeasure.mulIndicator σ).continuous_integral.comp
      BoundedBorelFunction.isometry_ofContinuousMap.continuous)
    (by rw [unitaryCircleRep_def]; exact cfcHomSuperset_continuous _ _) hid
  intro g; simpa only [φ, StarAlgHom.comp_apply] using DFunLike.congr_fun heq g

/-- Exact diagonal spectral measure of `MeasureTheory.mulCircleEquiv σ` at `f : Lp ℂ 2 σ`. -/
theorem unitaryEquivSpectralPVM_mulCircleEquiv_diag (σ : Measure (Metric.sphere (0 : ℂ) 1))
    (f : Lp ℂ 2 σ) :
    (unitaryEquivSpectralPVM (mulCircleEquiv σ)).diag f =
      σ.withDensity
        (fun z ↦ ENNReal.ofReal (‖(f : Metric.sphere (0 : ℂ) 1 → ℂ) z‖ ^ 2)) := by
  rw [unitaryEquivSpectralPVM_mulCircleEquiv, ProjValMeasure.mulIndicator_diag]

/-- For a finite Borel measure `σ` on `Metric.sphere (0 : ℂ) 1`, the diagonal spectral measure of
`mulCircleEquiv σ` at the constant function `1` is `σ` itself. -/
theorem unitaryEquivSpectralPVM_mulCircleEquiv_diag_const_one
    (σ : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure σ] :
    (unitaryEquivSpectralPVM (mulCircleEquiv σ)).diag (Lp.const 2 σ (1 : ℂ)) = σ := by
  rw [unitaryEquivSpectralPVM_mulCircleEquiv_diag]
  have hae : (fun z : Metric.sphere (0 : ℂ) 1 ↦
      ENNReal.ofReal
        (‖(Lp.const 2 σ (1 : ℂ) : Metric.sphere (0 : ℂ) 1 → ℂ) z‖ ^ 2)) =ᵐ[σ] 1 := by
    filter_upwards [Lp.coeFn_const 2 σ (1 : ℂ)] with z hz
    change ENNReal.ofReal (‖(Lp.const 2 σ (1 : ℂ) : Metric.sphere (0 : ℂ) 1 → ℂ) z‖ ^ 2) = 1
    rw [hz, Function.const_apply, norm_one, one_pow, ENNReal.ofReal_one]
  rw [withDensity_congr_ae hae, withDensity_one]

end MulCircle

end MeasureTheory

end
