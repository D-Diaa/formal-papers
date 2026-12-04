module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WignerQuantization
public import TauCeti.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Exact Metaplectic Symmetries and Coordinate Slicing of Weyl Quantization

This module establishes the exact unitary symmetries of the Weyl (`τ = 1/2`) and `τ`-Wigner
quadratic forms on Schwartz space, together with the coordinate-slicing identity used for
dimension induction in the Fefferman–Phong lower bound:

* Phase-space translations and modulations (`schwartzTranslateMod`)
* Spatial orthogonal rotations (`schwartzOrth`)
* Fourier transform (`wignerHalf_fourier`, `quadHalf_fourier`)
* Quadratic chirps (`schwartzChirp`)
* Symplectic dilations (`schwartzDilate`)
* Dimension-reduction slicing (`quadHalf_of_indep_snd_zero`, `norm_toLp_sq_eq_integral_sliceZero`)
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal Topology

namespace TauCeti.Symbol

section Helpers

private theorem hasTemperateGrowth_fourierChar_inner {n : ℕ} (ξ : CoordinateSpace n) :
    (fun x : CoordinateSpace n ↦ (𝐞 (⟪x, ξ⟫) : ℂ)).HasTemperateGrowth := by
  have heq : (fun x : CoordinateSpace n ↦ (𝐞 (⟪x, ξ⟫) : ℂ)) =
      fun x ↦ Complex.exp (((2 * π) * ⟪x, ξ⟫ : ℝ) * Complex.I) := by
    ext x
    rw [Real.fourierChar_apply]
  rw [heq]
  have hlin : (fun x : CoordinateSpace n ↦ (2 * π) * ⟪x, ξ⟫).HasTemperateGrowth := by
    have : (fun x : CoordinateSpace n ↦ (2 * π) * ⟪x, ξ⟫) =
        fun x ↦ ((2 * π) • (innerSL ℝ (E := CoordinateSpace n) ξ)) x := by
      ext x; simp [real_inner_comm]
    rw [this]
    exact ((2 * π) • (innerSL ℝ (E := CoordinateSpace n) ξ)).hasTemperateGrowth
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hlin

private theorem norm_toLp_eq_of_quadTau_half_one {n : ℕ} {u v : 𝓢(CoordinateSpace n, ℂ)}
    (h : quadTau (1 / 2) (fun _ ↦ 1) u u = quadTau (1 / 2) (fun _ ↦ 1) v v) :
    ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ =
      ‖v.toLp 2 (volume : Measure (CoordinateSpace n))‖ := by
  rw [quadTau_half_one_self, quadTau_half_one_self] at h
  have hsq : ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 =
      ‖v.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h)
  nlinarith [norm_nonneg (u.toLp 2 (volume : Measure (CoordinateSpace n))),
    norm_nonneg (v.toLp 2 (volume : Measure (CoordinateSpace n)))]

end Helpers

section TranslateMod

/-- Phase-space translation and modulation `U_w u(x) = 𝐞 ⟪x, ζ₀⟫ u(x - x₀)`. -/
def schwartzTranslateMod {n : ℕ} (w : CoordinateSpace (n + n))
    (u : 𝓢(CoordinateSpace n, ℂ)) : 𝓢(CoordinateSpace n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : CoordinateSpace n ↦ (𝐞 (⟪x, phaseSnd w⟫) : ℂ))
    (SchwartzMap.compCLMOfAntilipschitz ℂ
      (g := fun x : CoordinateSpace n ↦ x - phaseFst w)
      (by fun_prop)
      (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]).antilipschitzWith u)

@[simp]
theorem schwartzTranslateMod_apply {n : ℕ} (w : CoordinateSpace (n + n))
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    schwartzTranslateMod w u x = (𝐞 (⟪x, phaseSnd w⟫) : ℂ) * u (x - phaseFst w) := by
  have hg := hasTemperateGrowth_fourierChar_inner (phaseSnd w)
  rw [schwartzTranslateMod, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp [smul_eq_mul]

/-- Phase-space covariance of `wignerTau` under translation/modulation `U_w`. -/
theorem wignerTau_schwartzTranslateMod {n : ℕ} (τ : ℝ) (w : CoordinateSpace (n + n))
    (u v : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace (n + n)) :
    wignerTau τ (schwartzTranslateMod w u) (schwartzTranslateMod w v) z =
      wignerTau τ u v (z - w) := by
  rw [wignerTau_def, wignerTau_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [schwartzTranslateMod_apply, map_mul, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, phaseFst_sub, phaseSnd_sub]
  have h1 : (phaseFst z + τ • t) - phaseFst w = (phaseFst z - phaseFst w) + τ • t := by module
  have h2 : (phaseFst z - (1 - τ) • t) - phaseFst w =
      (phaseFst z - phaseFst w) - (1 - τ) • t := by module
  rw [h1, h2]
  have hchar : (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
      (𝐞 (⟪phaseFst z + τ • t, phaseSnd w⟫) : ℂ) *
      (𝐞 (-⟪phaseFst z - (1 - τ) • t, phaseSnd w⟫) : ℂ) =
      (𝐞 (-⟪t, phaseSnd z - phaseSnd w⟫) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_right]
    simp only [conj_trivial]
    ring
  calc (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
        ((𝐞 (⟪phaseFst z + τ • t, phaseSnd w⟫) : ℂ) *
            u (phaseFst z - phaseFst w + τ • t) *
          ((𝐞 (-⟪phaseFst z - (1 - τ) • t, phaseSnd w⟫) : ℂ) *
            starRingEnd ℂ (v (phaseFst z - phaseFst w - (1 - τ) • t))))
      = ((𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
          (𝐞 (⟪phaseFst z + τ • t, phaseSnd w⟫) : ℂ) *
          (𝐞 (-⟪phaseFst z - (1 - τ) • t, phaseSnd w⟫) : ℂ)) *
        (u (phaseFst z - phaseFst w + τ • t) *
          starRingEnd ℂ (v (phaseFst z - phaseFst w - (1 - τ) • t))) := by ring
    _ = _ := by rw [hchar]

/-- Exact translation covariance of `quadTau`. -/
theorem quadTau_schwartzTranslateMod {n : ℕ} (τ : ℝ) (w : CoordinateSpace (n + n))
    (f : CoordinateSpace (n + n) → ℂ) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ f (schwartzTranslateMod w u) (schwartzTranslateMod w v) =
      quadTau τ (fun z ↦ f (z + w)) u v := by
  rw [quadTau_def, quadTau_def]
  simp_rw [wignerTau_schwartzTranslateMod]
  have h := MeasureTheory.integral_add_right_eq_self
    (μ := (volume : Measure (CoordinateSpace (n + n))))
    (fun z : CoordinateSpace (n + n) ↦ f z * wignerTau τ u v (z - w)) w
  simpa [add_sub_cancel_right] using h.symm

/-- `schwartzTranslateMod w` is unitary on `L²`. -/
theorem norm_toLp_schwartzTranslateMod {n : ℕ} (w : CoordinateSpace (n + n))
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    ‖(schwartzTranslateMod w u).toLp 2 (volume : Measure (CoordinateSpace n))‖ =
      ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ :=
  norm_toLp_eq_of_quadTau_half_one (quadTau_schwartzTranslateMod (1 / 2) w (fun _ ↦ 1) u u)

end TranslateMod

section Orthogonal

/-- Lift an orthogonal map `O` on `ℝⁿ` to `(x, ζ) ↦ (O x, O ζ)` on phase space. -/
def phaseOrth {n : ℕ} (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n) :
    CoordinateSpace (n + n) ≃ₗᵢ[ℝ] CoordinateSpace (n + n) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun z ↦ phaseJoin n (O (phaseFst z), O (phaseSnd z))
      invFun := fun z ↦ phaseJoin n (O.symm (phaseFst z), O.symm (phaseSnd z))
      map_add' := fun z w ↦ by
        rw [phaseFst_add, phaseSnd_add, map_add, map_add, ← map_add (phaseJoin n)]; rfl
      map_smul' := fun c z ↦ by
        rw [phaseFst_smul, phaseSnd_smul, map_smul, map_smul, RingHom.id_apply,
          ← map_smul (phaseJoin n)]; rfl
      left_inv := fun z ↦ by
        simp [phaseFst_phaseJoin, phaseSnd_phaseJoin, phaseJoin_phaseFst_phaseSnd]
      right_inv := fun z ↦ by
        simp [phaseFst_phaseJoin, phaseSnd_phaseJoin, phaseJoin_phaseFst_phaseSnd] }
    (fun z ↦ by
      have hsq : ‖phaseJoin n (O (phaseFst z), O (phaseSnd z))‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [phaseJoin_norm_sq, phaseFst_phaseJoin, phaseSnd_phaseJoin,
          O.norm_map, O.norm_map, ← phaseJoin_norm_sq]
      have h1 : ‖phaseJoin n (O (phaseFst z), O (phaseSnd z))‖ = ‖z‖ := by
        nlinarith [norm_nonneg (phaseJoin n (O (phaseFst z), O (phaseSnd z))), norm_nonneg z]
      simpa [one_mul] using h1.le)
    (fun z ↦ by
      have hsq :
          ‖phaseJoin n (O.symm (phaseFst z), O.symm (phaseSnd z))‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [phaseJoin_norm_sq, phaseFst_phaseJoin, phaseSnd_phaseJoin,
          O.symm.norm_map, O.symm.norm_map, ← phaseJoin_norm_sq]
      have h1 : ‖phaseJoin n (O.symm (phaseFst z), O.symm (phaseSnd z))‖ = ‖z‖ := by
        nlinarith [norm_nonneg (phaseJoin n (O.symm (phaseFst z), O.symm (phaseSnd z))),
          norm_nonneg z]
      simpa [one_mul] using h1.le)

@[simp]
theorem phaseFst_phaseOrth {n : ℕ} (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n)
    (z : CoordinateSpace (n + n)) :
    phaseFst (phaseOrth O z) = O (phaseFst z) := by
  change phaseFst (phaseJoin n (O (phaseFst z), O (phaseSnd z))) = O (phaseFst z)
  exact phaseFst_phaseJoin _

@[simp]
theorem phaseSnd_phaseOrth {n : ℕ} (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n)
    (z : CoordinateSpace (n + n)) :
    phaseSnd (phaseOrth O z) = O (phaseSnd z) := by
  change phaseSnd (phaseJoin n (O (phaseFst z), O (phaseSnd z))) = O (phaseSnd z)
  exact phaseSnd_phaseJoin _

/-- Spatial orthogonal rotation `U_O u(x) = u(O⁻¹ x)` on Schwartz space. -/
def schwartzOrth {n : ℕ} (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, ℂ)) : 𝓢(CoordinateSpace n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.symm.toContinuousLinearEquiv u

@[simp]
theorem schwartzOrth_apply {n : ℕ} (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    schwartzOrth O u x = u (O.symm x) := by
  simp [schwartzOrth]

/-- Orthogonal covariance of `wignerTau`. -/
theorem wignerTau_schwartzOrth {n : ℕ} (τ : ℝ)
    (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace (n + n)) :
    wignerTau τ (schwartzOrth O u) (schwartzOrth O v) (phaseOrth O z) =
      wignerTau τ u v z := by
  rw [wignerTau_def, wignerTau_def]
  have hmp : MeasurePreserving O volume volume := O.measurePreserving
  rw [← hmp.integral_comp O.toHomeomorph.measurableEmbedding
    (g := fun t : CoordinateSpace n ↦
      (𝐞 (-⟪t, phaseSnd (phaseOrth O z)⟫) : ℂ) *
        (schwartzOrth O u (phaseFst (phaseOrth O z) + τ • t) *
          starRingEnd ℂ (schwartzOrth O v (phaseFst (phaseOrth O z) - (1 - τ) • t))))]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [phaseFst_phaseOrth, phaseSnd_phaseOrth, schwartzOrth_apply, O.inner_map_map,
    map_add, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]

/-- Orthogonal covariance of `quadTau`. -/
theorem quadTau_schwartzOrth {n : ℕ} (τ : ℝ)
    (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n)
    (f : CoordinateSpace (n + n) → ℂ) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ f (schwartzOrth O u) (schwartzOrth O v) =
      quadTau τ (fun z ↦ f (phaseOrth O z)) u v := by
  rw [quadTau_def, quadTau_def]
  have hmp : MeasurePreserving (phaseOrth O) volume volume := (phaseOrth O).measurePreserving
  rw [← hmp.integral_comp (phaseOrth O).toHomeomorph.measurableEmbedding
    (g := fun z ↦
      f z * wignerTau τ (schwartzOrth O u) (schwartzOrth O v) z)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [wignerTau_schwartzOrth]

/-- `schwartzOrth O` is unitary on `L²`. -/
theorem norm_toLp_schwartzOrth {n : ℕ} (O : CoordinateSpace n ≃ₗᵢ[ℝ] CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    ‖(schwartzOrth O u).toLp 2 (volume : Measure (CoordinateSpace n))‖ =
      ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ :=
  norm_toLp_eq_of_quadTau_half_one (quadTau_schwartzOrth (1 / 2) O (fun _ ↦ 1) u u)

end Orthogonal

section FourierSymmetry

/-- Exact symplectic covariance of the Weyl Wigner distribution under the Fourier transform:
`W_{1/2}(𝓕 u, 𝓕 v)(z) = W_{1/2}(u, v)(J z)` where `J(x, ζ) = (-ζ, x)`. -/
theorem wignerHalf_fourier {n : ℕ} (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2) (𝓕 u) (𝓕 v) z = wignerTau (1 / 2) u v (sympJ n z) := by
  let x := phaseFst z
  let ζ := phaseSnd z
  let F : 𝓢(CoordinateSpace n, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun y : CoordinateSpace n ↦ (𝐞 (⟪y, -x⟫) : ℂ))
      (SchwartzMap.compCLMOfAntilipschitz ℂ
        (g := fun y : CoordinateSpace n ↦ y - ζ)
        (by fun_prop)
        (Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm]).antilipschitzWith u)
  let G : 𝓢(CoordinateSpace n, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun y : CoordinateSpace n ↦ (𝐞 (⟪y, x⟫) : ℂ))
      (SchwartzMap.compCLMOfAntilipschitz ℂ
        (g := fun y : CoordinateSpace n ↦ -ζ - y)
        (by fun_prop)
        (Isometry.of_dist_eq fun a b ↦ by
          rw [dist_eq_norm, dist_eq_norm,
            show (-ζ - a) - (-ζ - b) = -(a - b) by module, norm_neg]).antilipschitzWith v)
  have hF_apply (y : CoordinateSpace n) : F y = (𝐞 (-⟪y, x⟫) : ℂ) * u (y - ζ) := by
    have hg := hasTemperateGrowth_fourierChar_inner (-x)
    rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    simp [smul_eq_mul, inner_neg_right]
  have hG_apply (y : CoordinateSpace n) : G y = (𝐞 (⟪y, x⟫) : ℂ) * v (-ζ - y) := by
    have hg := hasTemperateGrowth_fourierChar_inner x
    rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    simp [smul_eq_mul]
  have h𝓕F (ξ : CoordinateSpace n) :
      𝓕 F ξ = (𝐞 (-⟪ζ, x + ξ⟫) : ℂ) * 𝓕 u (x + ξ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq,
      ← integral_const_mul]
    have hshift := MeasureTheory.integral_sub_right_eq_self
      (μ := (volume : Measure (CoordinateSpace n)))
      (fun y : CoordinateSpace n ↦ (𝐞 (-⟪y, ξ⟫) : ℂ) * F y) (-ζ)
    have hlhs : ∫ y : CoordinateSpace n, 𝐞 (-⟪y, ξ⟫) • F y =
        ∫ y : CoordinateSpace n, (𝐞 (-⟪y + ζ, ξ⟫) : ℂ) * F (y + ζ) := by
      simpa [Circle.smul_def, smul_eq_mul, sub_neg_eq_add] using hshift.symm
    rw [hlhs]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [hF_apply, add_sub_cancel_right, Circle.smul_def, smul_eq_mul, ← mul_assoc, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 3
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right]
    ring
  have h𝓕G (ξ : CoordinateSpace n) :
      𝓕 G ξ = (𝐞 (⟪ζ, ξ - x⟫) : ℂ) * 𝓕 v (x - ξ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq,
      ← integral_const_mul]
    have hneg := MeasureTheory.integral_sub_left_eq_self
      (fun y : CoordinateSpace n ↦ (𝐞 (-⟪y, ξ⟫) : ℂ) * G y) volume (-ζ)
    have hlhs : ∫ y : CoordinateSpace n, 𝐞 (-⟪y, ξ⟫) • G y =
        ∫ s : CoordinateSpace n, (𝐞 (-⟪-ζ - s, ξ⟫) : ℂ) * G (-ζ - s) := by
      simpa [Circle.smul_def, smul_eq_mul] using hneg.symm
    rw [hlhs]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [hG_apply, sub_sub_cancel, Circle.smul_def, smul_eq_mul, ← mul_assoc, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 3
    rw [inner_sub_left, inner_sub_left, inner_neg_left, inner_neg_left, inner_sub_right,
      inner_sub_right]
    ring
  have hplanch := SchwartzMap.integral_inner_fourier_fourier G F
  have hinner_eq : ∀ a b : ℂ, ⟪a, b⟫_ℂ = b * starRingEnd ℂ a := fun a b ↦ by
    rw [RCLike.inner_apply, mul_comm]
  simp_rw [hinner_eq] at hplanch
  -- LHS of Plancherel = `2⁻ⁿ * W_{1/2}(𝓕 u, 𝓕 v) z`
  have hlhs_eq : ∫ ξ : CoordinateSpace n, 𝓕 F ξ * starRingEnd ℂ (𝓕 G ξ) =
      ((2 : ℝ)⁻¹ ^ n : ℂ) * wignerTau (1 / 2) (𝓕 u) (𝓕 v) z := by
    have hprod : ∀ ξ : CoordinateSpace n, 𝓕 F ξ * starRingEnd ℂ (𝓕 G ξ) =
        (𝐞 (-⟪(2 : ℝ) • ξ, ζ⟫) : ℂ) *
          (𝓕 u (x + ξ) * starRingEnd ℂ (𝓕 v (x - ξ))) := fun ξ ↦ by
      rw [h𝓕F, h𝓕G, map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
      have hc : (𝐞 (-⟪ζ, x + ξ⟫) : ℂ) * (𝐞 (-⟪ζ, ξ - x⟫) : ℂ) =
          (𝐞 (-⟪(2 : ℝ) • ξ, ζ⟫) : ℂ) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 2
        rw [inner_add_right, inner_sub_right, inner_smul_left, real_inner_comm ξ ζ]
        simp only [conj_trivial]; ring
      calc (𝐞 (-⟪ζ, x + ξ⟫) : ℂ) * 𝓕 u (x + ξ) *
            ((𝐞 (-⟪ζ, ξ - x⟫) : ℂ) * starRingEnd ℂ (𝓕 v (x - ξ)))
          = ((𝐞 (-⟪ζ, x + ξ⟫) : ℂ) * (𝐞 (-⟪ζ, ξ - x⟫) : ℂ)) *
              (𝓕 u (x + ξ) * starRingEnd ℂ (𝓕 v (x - ξ))) := by ring
        _ = _ := by rw [hc]
    simp_rw [hprod]
    rw [wignerTau_def]
    have hsc := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (CoordinateSpace n)))
      (fun t : CoordinateSpace n ↦ (𝐞 (-⟪t, ζ⟫) : ℂ) *
        (𝓕 u (x + (1 / 2 : ℝ) • t) * starRingEnd ℂ (𝓕 v (x - (1 - 1 / 2 : ℝ) • t))))
      (2 : ℝ) (hR := by norm_num)
    simp only [finrank_euclideanSpace_fin, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, show (1 - 1 / 2 : ℝ) * 2 = 1 by norm_num,
      one_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat] at hsc
    simpa [x, ζ] using hsc
  -- RHS of Plancherel = `2⁻ⁿ * W_{1/2}(u, v) (sympJ n z)`
  have hrhs_eq : ∫ y : CoordinateSpace n, F y * starRingEnd ℂ (G y) =
      ((2 : ℝ)⁻¹ ^ n : ℂ) * wignerTau (1 / 2) u v (sympJ n z) := by
    have hprod : ∀ y : CoordinateSpace n, F y * starRingEnd ℂ (G y) =
        (𝐞 (-⟪(2 : ℝ) • y, x⟫) : ℂ) *
          (u (-ζ + y) * starRingEnd ℂ (v (-ζ - y))) := fun y ↦ by
      rw [hF_apply, hG_apply, map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
      have hc : (𝐞 (-⟪y, x⟫) : ℂ) * (𝐞 (-⟪y, x⟫) : ℂ) =
          (𝐞 (-⟪(2 : ℝ) • y, x⟫) : ℂ) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 2; rw [inner_smul_left]; simp only [conj_trivial]; ring
      have hy : y - ζ = -ζ + y := by module
      rw [hy]
      calc (𝐞 (-⟪y, x⟫) : ℂ) * u (-ζ + y) *
            ((𝐞 (-⟪y, x⟫) : ℂ) * starRingEnd ℂ (v (-ζ - y)))
          = ((𝐞 (-⟪y, x⟫) : ℂ) * (𝐞 (-⟪y, x⟫) : ℂ)) *
              (u (-ζ + y) * starRingEnd ℂ (v (-ζ - y))) := by ring
        _ = _ := by rw [hc]
    simp_rw [hprod]
    rw [wignerTau_def]
    have hsc := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (CoordinateSpace n)))
      (fun t : CoordinateSpace n ↦ (𝐞 (-⟪t, x⟫) : ℂ) *
        (u (-ζ + (1 / 2 : ℝ) • t) * starRingEnd ℂ (v (-ζ - (1 - 1 / 2 : ℝ) • t))))
      (2 : ℝ) (hR := by norm_num)
    simp only [finrank_euclideanSpace_fin, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, show (1 - 1 / 2 : ℝ) * 2 = 1 by norm_num,
      one_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat] at hsc
    simpa [phaseFst_sympJ, phaseSnd_sympJ, x, ζ] using hsc
  rw [hlhs_eq, hrhs_eq] at hplanch
  exact mul_left_cancel₀ (by norm_cast; positivity : ((2 : ℝ)⁻¹ ^ n : ℂ) ≠ 0) hplanch

/-- Exact symplectic covariance of the Weyl quadratic form under the Fourier transform. -/
theorem quadHalf_fourier {n : ℕ} (f : CoordinateSpace (n + n) → ℂ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) f (𝓕 u) (𝓕 v) = quadTau (1 / 2) (fun z ↦ f ((sympJ n).symm z)) u v := by
  rw [quadTau_def, quadTau_def]
  simp_rw [wignerHalf_fourier]
  have hmp : MeasurePreserving (sympJ n).symm volume volume := (sympJ n).symm.measurePreserving
  rw [← hmp.integral_comp (sympJ n).symm.toHomeomorph.measurableEmbedding
    (g := fun z ↦ f z * wignerTau (1 / 2) u v (sympJ n z))]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp

/-- Exact symplectic covariance of the Weyl quadratic form under the inverse Fourier transform. -/
theorem quadHalf_fourierInv {n : ℕ} (f : CoordinateSpace (n + n) → ℂ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) f (𝓕⁻ u) (𝓕⁻ v) = quadTau (1 / 2) (fun z ↦ f (sympJ n z)) u v := by
  have h := quadHalf_fourier (fun z ↦ f (sympJ n z)) (𝓕⁻ u) (𝓕⁻ v)
  simp only [FourierTransform.fourier_fourierInv_eq, LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

end FourierSymmetry

section Chirp

/-- The symplectic shear `(x, ζ) ↦ (x, ζ + S x)` associated to `S : ℝⁿ →L[ℝ] ℝⁿ`. -/
def phaseChirp {n : ℕ} (S : CoordinateSpace n →L[ℝ] CoordinateSpace n) :
    CoordinateSpace (n + n) ≃L[ℝ] CoordinateSpace (n + n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ phaseJoin n (phaseFst z, phaseSnd z + S (phaseFst z))
      invFun := fun z ↦ phaseJoin n (phaseFst z, phaseSnd z - S (phaseFst z))
      map_add' := fun z w ↦ by
        rw [phaseFst_add, phaseSnd_add, map_add S, ← map_add (phaseJoin n)]
        congr 1; exact Prod.ext rfl (by dsimp only [Prod.snd_add]; module)
      map_smul' := fun c z ↦ by
        rw [phaseFst_smul, phaseSnd_smul, map_smul S, RingHom.id_apply, ← map_smul (phaseJoin n)]
        congr 1; exact Prod.ext rfl (by dsimp only [Prod.smul_snd]; module)
      left_inv := fun z ↦ by
        simp [phaseFst_phaseJoin, phaseSnd_phaseJoin, phaseJoin_phaseFst_phaseSnd]
      right_inv := fun z ↦ by
        simp [phaseFst_phaseJoin, phaseSnd_phaseJoin, phaseJoin_phaseFst_phaseSnd] }

@[simp]
theorem phaseFst_phaseChirp {n : ℕ} (S : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (z : CoordinateSpace (n + n)) :
    phaseFst (phaseChirp S z) = phaseFst z := by
  change phaseFst (phaseJoin n (phaseFst z, phaseSnd z + S (phaseFst z))) = phaseFst z
  exact phaseFst_phaseJoin _

@[simp]
theorem phaseSnd_phaseChirp {n : ℕ} (S : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (z : CoordinateSpace (n + n)) :
    phaseSnd (phaseChirp S z) = phaseSnd z + S (phaseFst z) := by
  change phaseSnd (phaseJoin n (phaseFst z, phaseSnd z + S (phaseFst z))) = _
  exact phaseSnd_phaseJoin _

private theorem phaseJoin_symm_eq {n : ℕ} (z : CoordinateSpace (n + n)) :
    (phaseJoin n).symm z = (phaseFst z, phaseSnd z) := by
  conv_lhs => rw [← phaseJoin_phaseFst_phaseSnd z]
  exact (phaseJoin n).symm_apply_apply _

theorem measurePreserving_phaseChirp {n : ℕ} (S : CoordinateSpace n →L[ℝ] CoordinateSpace n) :
    MeasurePreserving (phaseChirp S) volume volume := by
  let shear : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
    fun p ↦ (p.1, p.2 + S p.1)
  have hshear_mp : MeasurePreserving shear volume volume := by
    refine ⟨(by fun_prop : Continuous shear).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (by fun_prop : Continuous shear).measurable hs,
      Measure.volume_eq_prod,
      ← lintegral_indicator_one (hs.preimage (by fun_prop : Continuous shear).measurable),
      ← lintegral_indicator_one hs,
      MeasureTheory.lintegral_prod _ (measurable_one.indicator
        (hs.preimage (by fun_prop : Continuous shear).measurable)).aemeasurable,
      MeasureTheory.lintegral_prod _ (measurable_one.indicator hs).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hshift := MeasureTheory.lintegral_add_right_eq_self
      (μ := (volume : Measure (CoordinateSpace n)))
      (fun ζ : CoordinateSpace n ↦
        s.indicator (1 : CoordinateSpace n × CoordinateSpace n → ℝ≥0∞) (x, ζ)) (S x)
    refine (lintegral_congr fun ζ ↦ ?_).trans hshift
    simp only [Set.indicator, Pi.one_apply, shear]
    rfl
  have hcomp : (phaseChirp S : CoordinateSpace (n + n) → CoordinateSpace (n + n)) =
      (phaseJoin n) ∘ shear ∘ (phaseJoin n).symm := by
    funext z
    simp only [Function.comp_apply, phaseJoin_symm_eq, shear]
    rfl
  rw [hcomp]
  exact (measurePreserving_phaseJoin n).comp (hshear_mp.comp (measurePreserving_phaseJoin_symm n))

private theorem hasTemperateGrowth_chirp {n : ℕ}
    (S : CoordinateSpace n →L[ℝ] CoordinateSpace n) :
    (fun x : CoordinateSpace n ↦
      Complex.exp (((π * ⟪S x, x⟫ : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth := by
  have hq : (fun x : CoordinateSpace n ↦ π * ⟪S x, x⟫).HasTemperateGrowth := by
    have hinner : (fun x : CoordinateSpace n ↦ ⟪S x, x⟫).HasTemperateGrowth :=
      (innerSL ℝ (E := CoordinateSpace n)).bilinear_hasTemperateGrowth
        S.hasTemperateGrowth (ContinuousLinearMap.id ℝ _).hasTemperateGrowth
    exact (Function.HasTemperateGrowth.const π).mul hinner
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hq

/-- Quadratic chirp `C_S u(x) = exp(i π ⟪S x, x⟫) u(x)` on Schwartz space. -/
def schwartzChirp {n : ℕ} (S : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, ℂ)) : 𝓢(CoordinateSpace n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun x : CoordinateSpace n ↦ Complex.exp (((π * ⟪S x, x⟫ : ℝ) : ℂ) * Complex.I)) u

@[simp]
theorem schwartzChirp_apply {n : ℕ} (S : CoordinateSpace n →L[ℝ] CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    schwartzChirp S u x = (𝐞 ((1 / 2 : ℝ) * ⟪S x, x⟫) : ℂ) * u x := by
  have hg := hasTemperateGrowth_chirp S
  rw [schwartzChirp, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, Real.fourierChar_apply]
  congr 2; push_cast; ring

/-- Exact shear covariance of the Weyl Wigner distribution under a symmetric quadratic chirp. -/
theorem wignerHalf_schwartzChirp {n : ℕ} {S : CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2) (schwartzChirp S u) (schwartzChirp S v) (phaseChirp S z) =
      wignerTau (1 / 2) u v z := by
  rw [wignerTau_def, wignerTau_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  set x := phaseFst z
  set ζ := phaseSnd z
  simp only [phaseFst_phaseChirp, phaseSnd_phaseChirp, schwartzChirp_apply, map_mul,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hphase : (𝐞 (-⟪t, ζ + S x⟫) : ℂ) *
      (𝐞 ((1 / 2 : ℝ) * ⟪S (x + (1 / 2 : ℝ) • t), x + (1 / 2 : ℝ) • t⟫) : ℂ) *
      (𝐞 (-((1 / 2 : ℝ) * ⟪S (x - (1 / 2 : ℝ) • t), x - (1 / 2 : ℝ) • t⟫)) : ℂ) =
      (𝐞 (-⟪t, ζ⟫) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    have hsym : ⟪S t, x⟫ = ⟪t, S x⟫ := hS t x
    have hsym2 : ⟪S x, t⟫ = ⟪t, S x⟫ := (real_inner_comm (S x) t).symm
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, hsym, hsym2]
    ring
  calc (𝐞 (-⟪t, ζ + S x⟫) : ℂ) *
        ((𝐞 ((1 / 2 : ℝ) * ⟪S (x + (1 / 2 : ℝ) • t), x + (1 / 2 : ℝ) • t⟫) : ℂ) *
            u (x + (1 / 2 : ℝ) • t) *
          ((𝐞 (-((1 / 2 : ℝ) *
              ⟪S (x - (1 / 2 : ℝ) • t), x - (1 / 2 : ℝ) • t⟫)) : ℂ) *
            starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t))))
      = ((𝐞 (-⟪t, ζ + S x⟫) : ℂ) *
          (𝐞 ((1 / 2 : ℝ) *
              ⟪S (x + (1 / 2 : ℝ) • t), x + (1 / 2 : ℝ) • t⟫) : ℂ) *
          (𝐞 (-((1 / 2 : ℝ) *
              ⟪S (x - (1 / 2 : ℝ) • t), x - (1 / 2 : ℝ) • t⟫)) : ℂ)) *
          (u (x + (1 / 2 : ℝ) • t) * starRingEnd ℂ (v (x - (1 / 2 : ℝ) • t))) := by ring
    _ = _ := by rw [hphase]

/-- Exact shear covariance of the Weyl quadratic form under a symmetric quadratic chirp. -/
theorem quadHalf_schwartzChirp {n : ℕ} {S : CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (f : CoordinateSpace (n + n) → ℂ)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) f (schwartzChirp S u) (schwartzChirp S v) =
      quadTau (1 / 2) (fun z ↦ f (phaseChirp S z)) u v := by
  rw [quadTau_def, quadTau_def]
  have hmp := measurePreserving_phaseChirp S
  rw [← hmp.integral_comp (phaseChirp S).toHomeomorph.measurableEmbedding
    (g := fun z ↦
      f z * wignerTau (1 / 2) (schwartzChirp S u) (schwartzChirp S v) z)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [wignerHalf_schwartzChirp hS]

/-- `schwartzChirp S` is unitary on `L²`. -/
theorem norm_toLp_schwartzChirp {n : ℕ} {S : CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (u : 𝓢(CoordinateSpace n, ℂ)) :
    ‖(schwartzChirp S u).toLp 2 (volume : Measure (CoordinateSpace n))‖ =
      ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ :=
  norm_toLp_eq_of_quadTau_half_one (quadHalf_schwartzChirp hS (fun _ ↦ 1) u u)

end Chirp

section Dilate

/-- The symplectic dilation `(x, ζ) ↦ (r⁻¹ • x, r • ζ)` on phase space for `r ≠ 0`. -/
def phaseDilate {n : ℕ} {r : ℝ} (hr : r ≠ 0) :
    CoordinateSpace (n + n) ≃L[ℝ] CoordinateSpace (n + n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ phaseJoin n (r⁻¹ • phaseFst z, r • phaseSnd z)
      invFun := fun z ↦ phaseJoin n (r • phaseFst z, r⁻¹ • phaseSnd z)
      map_add' := fun z w ↦ by
        simp only [phaseFst_add, phaseSnd_add, smul_add, ← map_add]; rfl
      map_smul' := fun c z ↦ by
        rw [phaseFst_smul, phaseSnd_smul, RingHom.id_apply, ← map_smul (phaseJoin n)]
        congr 1; exact Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)
      left_inv := fun z ↦ by
        simp [phaseFst_phaseJoin, phaseSnd_phaseJoin, smul_smul, hr, phaseJoin_phaseFst_phaseSnd]
      right_inv := fun z ↦ by
        simp [phaseFst_phaseJoin, phaseSnd_phaseJoin, smul_smul, hr, phaseJoin_phaseFst_phaseSnd] }

@[simp]
theorem phaseFst_phaseDilate {n : ℕ} {r : ℝ} (hr : r ≠ 0) (z : CoordinateSpace (n + n)) :
    phaseFst (phaseDilate hr z) = r⁻¹ • phaseFst z := by
  change phaseFst (phaseJoin n (r⁻¹ • phaseFst z, r • phaseSnd z)) = _
  exact phaseFst_phaseJoin _

@[simp]
theorem phaseSnd_phaseDilate {n : ℕ} {r : ℝ} (hr : r ≠ 0) (z : CoordinateSpace (n + n)) :
    phaseSnd (phaseDilate hr z) = r • phaseSnd z := by
  change phaseSnd (phaseJoin n (r⁻¹ • phaseFst z, r • phaseSnd z)) = _
  exact phaseSnd_phaseJoin _

theorem measurePreserving_phaseDilate (n : ℕ) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (phaseDilate (n := n) hr.ne') volume volume := by
  let dil : CoordinateSpace n × CoordinateSpace n → CoordinateSpace n × CoordinateSpace n :=
    Prod.map (r⁻¹ • ·) (r • ·)
  have hdil_mp : MeasurePreserving dil volume volume := by
    refine ⟨(by fun_prop : Continuous dil).measurable, ?_⟩
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map volume volume
      (by fun_prop : Continuous fun x : CoordinateSpace n ↦ r⁻¹ • x).measurable
      (by fun_prop : Continuous fun ζ : CoordinateSpace n ↦ r • ζ).measurable]
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
      Measure.map_addHaar_smul volume hr.ne']
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr n),
      abs_inv]
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_smul]
  have hcomp : (phaseDilate (n := n) hr.ne' :
        CoordinateSpace (n + n) → CoordinateSpace (n + n)) =
      (phaseJoin n) ∘ dil ∘ (phaseJoin n).symm := by
    funext z
    simp only [Function.comp_apply, phaseJoin_symm_eq, dil, Prod.map_apply]
    rfl
  rw [hcomp]
  exact (measurePreserving_phaseJoin n).comp (hdil_mp.comp (measurePreserving_phaseJoin_symm n))

/-- Unitary `L²`-dilation `D_r u(x) = r^{n/2} u(r • x)` on Schwartz space for `r > 0`. -/
def schwartzDilate {n : ℕ} {r : ℝ} (hr : 0 < r) (u : 𝓢(CoordinateSpace n, ℂ)) :
    𝓢(CoordinateSpace n, ℂ) :=
  (r ^ ((n : ℝ) / 2)) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')) u

@[simp]
theorem schwartzDilate_apply {n : ℕ} {r : ℝ} (hr : 0 < r) (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    schwartzDilate hr u x = (r ^ ((n : ℝ) / 2) : ℝ) • u (r • x) := by
  simp [schwartzDilate]

/-- Exact symplectic dilation covariance of `wignerTau` for every `τ : ℝ`. -/
theorem wignerTau_schwartzDilate {n : ℕ} (τ : ℝ) {r : ℝ} (hr : 0 < r)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace (n + n)) :
    wignerTau τ (schwartzDilate hr u) (schwartzDilate hr v) (phaseDilate hr.ne' z) =
      wignerTau τ u v z := by
  rw [wignerTau_def, wignerTau_def]
  have hscale : ∀ t : CoordinateSpace n,
      (𝐞 (-⟪t, phaseSnd (phaseDilate hr.ne' z)⟫) : ℂ) *
        (schwartzDilate hr u (phaseFst (phaseDilate hr.ne' z) + τ • t) *
          starRingEnd ℂ
            (schwartzDilate hr v (phaseFst (phaseDilate hr.ne' z) - (1 - τ) • t))) =
      ((r ^ n : ℝ) : ℂ) * ((𝐞 (-⟪r • t, phaseSnd z⟫) : ℂ) *
        (u (phaseFst z + τ • (r • t)) *
          starRingEnd ℂ (v (phaseFst z - (1 - τ) • (r • t))))) := fun t ↦ by
    simp only [phaseFst_phaseDilate, phaseSnd_phaseDilate, schwartzDilate_apply,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    have hip : ⟪t, r • phaseSnd z⟫ = ⟪r • t, phaseSnd z⟫ := by
      rw [inner_smul_right, inner_smul_left]; simp
    have h1 : r • (r⁻¹ • phaseFst z + τ • t) = phaseFst z + τ • (r • t) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_comm]
    have h2 : r • (r⁻¹ • phaseFst z - (1 - τ) • t) =
        phaseFst z - (1 - τ) • (r • t) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_comm]
    have hrpow : (r ^ ((n : ℝ) / 2)) * (r ^ ((n : ℝ) / 2)) = r ^ n := by
      rw [← Real.rpow_add hr, add_halves, Real.rpow_natCast]
    rw [hip, h1, h2]
    calc (𝐞 (-⟪r • t, phaseSnd z⟫) : ℂ) *
          (((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) * u (phaseFst z + τ • (r • t)) *
            (((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
              starRingEnd ℂ (v (phaseFst z - (1 - τ) • (r • t)))))
        = (((r ^ ((n : ℝ) / 2) * r ^ ((n : ℝ) / 2) : ℝ) : ℂ)) *
            ((𝐞 (-⟪r • t, phaseSnd z⟫) : ℂ) *
              (u (phaseFst z + τ • (r • t)) *
                starRingEnd ℂ (v (phaseFst z - (1 - τ) • (r • t))))) := by push_cast; ring
      _ = _ := by rw [hrpow]
  simp_rw [hscale, integral_const_mul]
  have hsc := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (CoordinateSpace n)))
    (fun s : CoordinateSpace n ↦ (𝐞 (-⟪s, phaseSnd z⟫) : ℂ) *
      (u (phaseFst z + τ • s) * starRingEnd ℂ (v (phaseFst z - (1 - τ) • s))))
    r (hR := hr.le)
  simp only [finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow] at hsc
  rw [hsc, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- Exact symplectic dilation covariance of `quadTau` for every `τ : ℝ`. -/
theorem quadTau_schwartzDilate {n : ℕ} (τ : ℝ) {r : ℝ} (hr : 0 < r)
    (f : CoordinateSpace (n + n) → ℂ) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ f (schwartzDilate hr u) (schwartzDilate hr v) =
      quadTau τ (fun z ↦ f (phaseDilate hr.ne' z)) u v := by
  rw [quadTau_def, quadTau_def]
  have hmp := measurePreserving_phaseDilate n hr
  rw [← hmp.integral_comp
    (phaseDilate (n := n) hr.ne').toHomeomorph.measurableEmbedding
    (g := fun z ↦
      f z * wignerTau τ (schwartzDilate hr u) (schwartzDilate hr v) z)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [wignerTau_schwartzDilate]

/-- `schwartzDilate hr` is unitary on `L²`. -/
theorem norm_toLp_schwartzDilate {n : ℕ} {r : ℝ} (hr : 0 < r)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    ‖(schwartzDilate hr u).toLp 2 (volume : Measure (CoordinateSpace n))‖ =
      ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ :=
  norm_toLp_eq_of_quadTau_half_one (quadTau_schwartzDilate (1 / 2) hr (fun _ ↦ 1) u u)

end Dilate

section CoordinateSlicing

/-- Fix the first spatial coordinate to `x₀ : ℝ`, yielding an `m`-dimensional Schwartz map. -/
def schwartzSliceZero {m : ℕ} (x₀ : ℝ) (u : 𝓢(CoordinateSpace (m + 1), ℂ)) :
    𝓢(CoordinateSpace m, ℂ) :=
  SchwartzMap.sliceRightCLM ℂ x₀
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.consEquivL ℝ m) u)

@[simp]
theorem schwartzSliceZero_apply {m : ℕ} (x₀ : ℝ) (u : 𝓢(CoordinateSpace (m + 1), ℂ))
    (x' : CoordinateSpace m) :
    schwartzSliceZero x₀ u x' = u (EuclideanSpace.consEquivL ℝ m (x₀, x')) := by
  simp [schwartzSliceZero]

/-- Drop the `0`-th position and `0`-th frequency coordinates from `CoordinateSpace ((m+1)+(m+1))`
to obtain a phase-space point in `CoordinateSpace (m + m)`. -/
def phaseTail {m : ℕ} (z : CoordinateSpace ((m + 1) + (m + 1))) : CoordinateSpace (m + m) :=
  phaseJoin m
    (((EuclideanSpace.consEquivL ℝ m).symm (phaseFst z)).2,
     ((EuclideanSpace.consEquivL ℝ m).symm (phaseSnd z)).2)

@[simp]
theorem phaseTail_phaseJoin_cons {m : ℕ} (x₀ ζ₀ : ℝ) (x' ζ' : CoordinateSpace m) :
    phaseTail (phaseJoin (m + 1)
      (EuclideanSpace.consEquivL ℝ m (x₀, x'), EuclideanSpace.consEquivL ℝ m (ζ₀, ζ'))) =
    phaseJoin m (x', ζ') := by
  simp [phaseTail]

private theorem inner_consEquivL {m : ℕ} (a b : ℝ) (x y : CoordinateSpace m) :
    ⟪EuclideanSpace.consEquivL ℝ m (a, x), EuclideanSpace.consEquivL ℝ m (b, y)⟫ =
      a * b + ⟪x, y⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [EuclideanSpace.consEquivL_apply_zero, EuclideanSpace.consEquivL_apply_succ,
    RCLike.inner_apply, conj_trivial, PiLp.inner_apply, mul_comm]

/-- Integrating the `(m + 1)`-dimensional Weyl Wigner distribution over the `0`-th frequency `ζ₀`
recovers the `m`-dimensional Weyl Wigner distribution of the `x₀`-slices. -/
theorem integral_wignerHalf_snd_zero {m : ℕ} (u v : 𝓢(CoordinateSpace (m + 1), ℂ))
    (x₀ : ℝ) (x' ζ' : CoordinateSpace m) :
    ∫ ζ₀ : ℝ, wignerTau (1 / 2) u v
      (phaseJoin (m + 1)
        (EuclideanSpace.consEquivL ℝ m (x₀, x'),
          EuclideanSpace.consEquivL ℝ m (ζ₀, ζ'))) =
      wignerTau (1 / 2) (schwartzSliceZero x₀ u) (schwartzSliceZero x₀ v)
        (phaseJoin m (x', ζ')) := by
  let x := EuclideanSpace.consEquivL ℝ m (x₀, x')
  let Φ : 𝓢(ℝ × CoordinateSpace m, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.consEquivL ℝ m)
      (SchwartzMap.sliceRightCLM ℂ x (wignerKernelSchwartz (1 / 2) u v))
  have hΦ_apply (t₀ : ℝ) (t' : CoordinateSpace m) :
      Φ (t₀, t') =
        u (EuclideanSpace.consEquivL ℝ m
            (x₀ + (1 / 2 : ℝ) * t₀, x' + (1 / 2 : ℝ) • t')) *
          starRingEnd ℂ (v (EuclideanSpace.consEquivL ℝ m
            (x₀ - (1 / 2 : ℝ) * t₀, x' - (1 / 2 : ℝ) • t'))) := by
    have h1 : x + (1 / 2 : ℝ) • EuclideanSpace.consEquivL ℝ m (t₀, t') =
        EuclideanSpace.consEquivL ℝ m
          (x₀ + (1 / 2 : ℝ) * t₀, x' + (1 / 2 : ℝ) • t') := by
      simp [x, ← map_smul, ← map_add]
    have h2 : x - (1 - 1 / 2 : ℝ) • EuclideanSpace.consEquivL ℝ m (t₀, t') =
        EuclideanSpace.consEquivL ℝ m
          (x₀ - (1 / 2 : ℝ) * t₀, x' - (1 / 2 : ℝ) • t') := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      simp [x, ← map_smul, ← map_sub]
    simp only [Φ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      SchwartzMap.sliceRightCLM_apply, wignerKernelSchwartz_apply, h1, h2]
  let Ψ : ℝ → ℂ := fun t₀ ↦
    ∫ t' : CoordinateSpace m, (𝐞 (-⟪t', ζ'⟫) : ℂ) * Φ (t₀, t')
  -- `Ψ` is continuous by dominated convergence
  have hΨ_cont : Continuous Ψ := by
    let p : ℕ := (volume : Measure (CoordinateSpace m)).integrablePower
    let M : ℝ := 2 ^ p * ∑ q ∈ Finset.Iic (p, 0), SchwartzMap.seminorm ℝ q.1 q.2 Φ
    have hbd : ∀ (t₀ : ℝ) (t' : CoordinateSpace m),
        ‖(𝐞 (-⟪t', ζ'⟫) : ℂ) * Φ (t₀, t')‖ ≤
          M * (1 + ‖t'‖) ^ (-(p : ℝ)) := fun t₀ t' ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul]
      have hpos : (0 : ℝ) < (1 + ‖t'‖) ^ (p : ℝ) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_natCast]
      have h1 : ‖t'‖ ≤ ‖(t₀, t')‖ := le_max_right _ _
      have h2 := Φ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, 0))
        le_rfl le_rfl (t₀, t')
      rw [norm_iteratedFDeriv_zero] at h2
      have hsup : (Finset.Iic (p, 0)).sup
            (fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ q.1 q.2) Φ ≤
          ∑ q ∈ Finset.Iic (p, 0), SchwartzMap.seminorm ℝ q.1 q.2 Φ := by
        classical
        induction (Finset.Iic (p, 0)) using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
          exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))
            (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
      calc ‖Φ (t₀, t')‖ * (1 + ‖t'‖) ^ p
          = (1 + ‖t'‖) ^ p * ‖Φ (t₀, t')‖ := mul_comm _ _
        _ ≤ (1 + ‖(t₀, t')‖) ^ p * ‖Φ (t₀, t')‖ := by gcongr
        _ ≤ 2 ^ p * (Finset.Iic (p, 0)).sup
              (fun q : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ q.1 q.2) Φ := h2
        _ ≤ M := by dsimp only [M]; gcongr
    exact continuous_of_dominated
      (fun t₀ ↦ (by fun_prop : Continuous fun t' : CoordinateSpace m ↦
        (𝐞 (-⟪t', ζ'⟫) : ℂ) * Φ (t₀, t')).aestronglyMeasurable)
      (fun t₀ ↦ .of_forall (hbd t₀))
      ((Measure.integrable_pow_neg_integrablePower volume).const_mul M)
      (.of_forall fun t' ↦ by fun_prop)
  -- `Ψ` is integrable since `Φ` is integrable on `ℝ × ℝᵐ`
  have hΦ_int : Integrable (fun p : ℝ × CoordinateSpace m ↦
      (𝐞 (-⟪p.2, ζ'⟫) : ℂ) * Φ p) (volume.prod volume) := by
    have h := Φ.integrable (μ := volume.prod volume)
    exact h.norm.mono' (by fun_prop : Continuous fun p : ℝ × CoordinateSpace m ↦
      (𝐞 (-⟪p.2, ζ'⟫) : ℂ) * Φ p).aestronglyMeasurable (.of_forall fun p ↦ by simp)
  have hΨ_int : Integrable Ψ := hΦ_int.integral_prod_left
  -- `𝓕 Ψ ζ₀ = W_{1/2}(u, v)((x₀, x'), (ζ₀, ζ'))`
  have h𝓕Ψ (ζ₀ : ℝ) : 𝓕 Ψ ζ₀ = wignerTau (1 / 2) u v
      (phaseJoin (m + 1)
        (EuclideanSpace.consEquivL ℝ m (x₀, x'),
          EuclideanSpace.consEquivL ℝ m (ζ₀, ζ'))) := by
    rw [Real.fourier_eq, wignerTau_def]
    have hmp := EuclideanSpace.measurePreserving_consEquivL m
    rw [← hmp.integral_comp
      (EuclideanSpace.consEquivL ℝ m).toHomeomorph.measurableEmbedding
      (g := fun t : CoordinateSpace (m + 1) ↦
        (𝐞 (-⟪t, phaseSnd (phaseJoin (m + 1)
            (x, EuclideanSpace.consEquivL ℝ m (ζ₀, ζ')))⟫) : ℂ) *
          (u (phaseFst (phaseJoin (m + 1) (x, EuclideanSpace.consEquivL ℝ m (ζ₀, ζ'))) +
              (1 / 2 : ℝ) • t) *
            starRingEnd ℂ (v (phaseFst (phaseJoin (m + 1)
              (x, EuclideanSpace.consEquivL ℝ m (ζ₀, ζ'))) - (1 - 1 / 2 : ℝ) • t))))]
    rw [Measure.volume_eq_prod]
    have hprod_int : Integrable (fun p : ℝ × CoordinateSpace m ↦
        (𝐞 (-(p.1 * ζ₀ + ⟪p.2, ζ'⟫)) : ℂ) * Φ p) (volume.prod volume) := by
      have h := Φ.integrable (μ := volume.prod volume)
      exact h.norm.mono' (by fun_prop : Continuous fun p : ℝ × CoordinateSpace m ↦
        (𝐞 (-(p.1 * ζ₀ + ⟪p.2, ζ'⟫)) : ℂ) * Φ p).aestronglyMeasurable
        (.of_forall fun p ↦ by simp)
    have hrhs_eq : (fun p : ℝ × CoordinateSpace m ↦
        (𝐞 (-⟪EuclideanSpace.consEquivL ℝ m p, phaseSnd (phaseJoin (m + 1)
            (x, EuclideanSpace.consEquivL ℝ m (ζ₀, ζ')))⟫) : ℂ) *
          (u (phaseFst (phaseJoin (m + 1) (x, EuclideanSpace.consEquivL ℝ m (ζ₀, ζ'))) +
              (1 / 2 : ℝ) • EuclideanSpace.consEquivL ℝ m p) *
            starRingEnd ℂ (v (phaseFst (phaseJoin (m + 1)
              (x, EuclideanSpace.consEquivL ℝ m (ζ₀, ζ'))) -
              (1 - 1 / 2 : ℝ) • EuclideanSpace.consEquivL ℝ m p)))) =
        fun p : ℝ × CoordinateSpace m ↦
          (𝐞 (-(p.1 * ζ₀ + ⟪p.2, ζ'⟫)) : ℂ) * Φ p := by
      ext ⟨t₀, t'⟩
      simp only [phaseFst_phaseJoin, phaseSnd_phaseJoin, inner_consEquivL, hΦ_apply]
      congr 2
      · congr 1; simp [x, ← map_smul, ← map_add]
      · congr 2
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        simp [x, ← map_smul, ← map_sub]
    rw [hrhs_eq, MeasureTheory.integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun t₀ ↦ ?_)
    dsimp only [Ψ]
    rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t' ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 3; simp only [RCLike.inner_apply, conj_trivial]; ring
  -- `𝓕 Ψ` is integrable since `W_{1/2}(u, v)` decays rapidly on phase space
  have h𝓕Ψ_int : Integrable (𝓕 Ψ) := by
    obtain ⟨C, hC0, hC⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le (1 / 2) u v 2
    have hcont : Continuous (𝓕 Ψ) := by
      have heq : 𝓕 Ψ = fun ζ₀ : ℝ ↦ wignerTau (1 / 2) u v
          (phaseJoin (m + 1) (x, EuclideanSpace.consEquivL ℝ m (ζ₀, ζ'))) := funext h𝓕Ψ
      rw [heq]; fun_prop
    refine ((integrable_inv_one_add_sq.const_mul (2 * C)).mono' hcont.aestronglyMeasurable
      (.of_forall fun ζ₀ ↦ ?_))
    rw [h𝓕Ψ]
    set w := phaseJoin (m + 1) (x, EuclideanSpace.consEquivL ℝ m (ζ₀, ζ'))
    have hnorm : |ζ₀| ≤ ‖w‖ := by
      calc |ζ₀| = ‖(EuclideanSpace.consEquivL ℝ m (ζ₀, ζ')) 0‖ := by simp
        _ ≤ ‖EuclideanSpace.consEquivL ℝ m (ζ₀, ζ')‖ := PiLp.norm_apply_le _ 0
        _ ≤ ‖w‖ := by simpa [w] using norm_phaseSnd_le w
    have hsq : 1 + ζ₀ ^ 2 ≤ 2 * (1 + ‖w‖) ^ 2 := by
      have habs : ζ₀ ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs ζ₀]; gcongr
      nlinarith [norm_nonneg w]
    have hpos : (0 : ℝ) < 1 + ζ₀ ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc ‖wignerTau (1 / 2) u v w‖ * (1 + ζ₀ ^ 2)
        ≤ ‖wignerTau (1 / 2) u v w‖ * (2 * (1 + ‖w‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      _ = 2 * ((1 + ‖w‖) ^ 2 * ‖wignerTau (1 / 2) u v w‖) := by ring
      _ ≤ 2 * C := mul_le_mul_of_nonneg_left (hC w) (by norm_num)
  have hinv := congrFun (hΨ_cont.fourierInv_fourier_eq hΨ_int h𝓕Ψ_int) 0
  rw [Real.fourierInv_eq] at hinv
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at hinv
  simp_rw [← h𝓕Ψ]
  rw [hinv]
  dsimp only [Ψ]
  rw [wignerTau_def]
  refine integral_congr_ae (.of_forall fun t' ↦ ?_)
  dsimp only
  rw [hΦ_apply, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  simp [phaseFst_phaseJoin, phaseSnd_phaseJoin]

/-- Dimension-reduction formula for `quadTau (1/2)`: if a symbol `f(z) = g (x₀) (x', ζ')` is
independent of `ζ₀`, then `Q_{1/2}(f; u, v) = ∫ x₀, Q_{1/2}(g x₀; u_{x₀}, v_{x₀})`. -/
theorem quadHalf_of_indep_snd_zero {m : ℕ}
    {g : ℝ → CoordinateSpace (m + m) → ℂ}
    (hg_cont : Continuous (Function.uncurry g))
    {C : ℝ} {M : ℕ} (hg_bd : ∀ x₀ z', ‖g x₀ z'‖ ≤ C * (1 + |x₀| + ‖z'‖) ^ M)
    (u v : 𝓢(CoordinateSpace (m + 1), ℂ)) :
    quadTau (1 / 2) (fun z ↦ g (phaseFst z 0) (phaseTail z)) u v =
      ∫ x₀ : ℝ,
        quadTau (1 / 2) (g x₀) (schwartzSliceZero x₀ u) (schwartzSliceZero x₀ v) := by
  have htail_le : ∀ z : CoordinateSpace ((m + 1) + (m + 1)),
      |phaseFst z 0| + ‖phaseTail z‖ ≤ 2 * ‖z‖ := fun z ↦ by
    have h0 : |phaseFst z 0| ≤ ‖z‖ :=
      (PiLp.norm_apply_le (phaseFst z) 0).trans (norm_phaseFst_le z)
    have htail_sq : ‖phaseTail z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [phaseTail, phaseJoin_norm_sq, phaseFst_phaseJoin, phaseSnd_phaseJoin]
      have hz : ‖z‖ ^ 2 = ‖phaseFst z‖ ^ 2 + ‖phaseSnd z‖ ^ 2 := phaseJoin_norm_sq z
      have h1 : ‖((EuclideanSpace.consEquivL ℝ m).symm (phaseFst z)).2‖ ^ 2 ≤
          ‖phaseFst z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [EuclideanSpace.consEquivL_symm_apply_snd]
        linarith [sq_nonneg ‖phaseFst z 0‖]
      have h2 : ‖((EuclideanSpace.consEquivL ℝ m).symm (phaseSnd z)).2‖ ^ 2 ≤
          ‖phaseSnd z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [EuclideanSpace.consEquivL_symm_apply_snd]
        linarith [sq_nonneg ‖phaseSnd z 0‖]
      linarith
    have htail : ‖phaseTail z‖ ≤ ‖z‖ := by
      nlinarith [norm_nonneg (phaseTail z), norm_nonneg z]
    linarith
  have hf_cont : Continuous (fun z : CoordinateSpace ((m + 1) + (m + 1)) ↦
      g (phaseFst z 0) (phaseTail z)) := by
    have h0 : Continuous (fun z : CoordinateSpace ((m + 1) + (m + 1)) ↦ phaseFst z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.comp continuous_phaseFst
    have ht : Continuous (phaseTail (m := m)) := by
      unfold phaseTail
      exact (phaseJoin m).continuous.comp
        ((continuous_snd.comp ((EuclideanSpace.consEquivL ℝ m).symm.continuous.comp
          continuous_phaseFst)).prodMk
          (continuous_snd.comp ((EuclideanSpace.consEquivL ℝ m).symm.continuous.comp
            continuous_phaseSnd)))
    exact hg_cont.comp (h0.prodMk ht)
  have hf_bd : ∀ z : CoordinateSpace ((m + 1) + (m + 1)),
      ‖g (phaseFst z 0) (phaseTail z)‖ ≤ (max C 0 * 2 ^ M) * (1 + ‖z‖) ^ M := fun z ↦ by
    have h1 : 1 + |phaseFst z 0| + ‖phaseTail z‖ ≤ 2 * (1 + ‖z‖) := by
      linarith [htail_le z]
    calc ‖g (phaseFst z 0) (phaseTail z)‖
        ≤ C * (1 + |phaseFst z 0| + ‖phaseTail z‖) ^ M := hg_bd _ _
      _ ≤ max C 0 * (2 * (1 + ‖z‖)) ^ M := by
          gcongr
          exact le_max_left _ _
      _ = (max C 0 * 2 ^ M) * (1 + ‖z‖) ^ M := by rw [mul_pow]; ring
  have hint : Integrable (fun z ↦ g (phaseFst z 0) (phaseTail z) * wignerTau (1 / 2) u v z) :=
    integrable_mul_wignerTau_of_poly (1 / 2) u v hf_cont.aestronglyMeasurable hf_bd
  -- Pull back along `(x₀, (x', ζ'), ζ₀) ↦ phaseJoin (cons(x₀, x'), cons(ζ₀, ζ'))`
  let e : ((ℝ × CoordinateSpace (m + m)) × ℝ) ≃L[ℝ]
      CoordinateSpace ((m + 1) + (m + 1)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ phaseJoin (m + 1)
          (EuclideanSpace.consEquivL ℝ m (p.1.1, phaseFst p.1.2),
           EuclideanSpace.consEquivL ℝ m (p.2, phaseSnd p.1.2))
        invFun := fun z ↦
          ((phaseFst z 0, phaseTail z), phaseSnd z 0)
        map_add' := fun p q ↦ by
          rw [Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add,
            phaseFst_add, phaseSnd_add, ← map_add (phaseJoin (m + 1))]
          congr 1
          exact Prod.ext
            (by dsimp only [Prod.fst_add]; rw [← map_add]; rfl)
            (by dsimp only [Prod.snd_add]; rw [← map_add]; rfl)
        map_smul' := fun (c : ℝ) p ↦ by
          rw [Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd,
            phaseFst_smul, phaseSnd_smul, RingHom.id_apply, ← map_smul (phaseJoin (m + 1))]
          congr 1
          exact Prod.ext
            (by dsimp only [Prod.smul_fst]; rw [← map_smul]; rfl)
            (by dsimp only [Prod.smul_snd]; rw [← map_smul]; rfl)
        left_inv := fun ⟨⟨x₀, z'⟩, ζ₀⟩ ↦ by
          simp [phaseFst_phaseJoin, phaseSnd_phaseJoin, phaseTail_phaseJoin_cons,
            phaseJoin_phaseFst_phaseSnd]
        right_inv := fun z ↦ by
          have h1 : EuclideanSpace.consEquivL ℝ m (phaseFst z 0, phaseFst (phaseTail z)) =
              phaseFst z := by
            ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [phaseTail]
          have h2 : EuclideanSpace.consEquivL ℝ m (phaseSnd z 0, phaseSnd (phaseTail z)) =
              phaseSnd z := by
            ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [phaseTail]
          change phaseJoin (m + 1)
            (EuclideanSpace.consEquivL ℝ m (phaseFst z 0, phaseFst (phaseTail z)),
             EuclideanSpace.consEquivL ℝ m (phaseSnd z 0, phaseSnd (phaseTail z))) = z
          rw [h1, h2, phaseJoin_phaseFst_phaseSnd] }
  have he_mp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving (fun p : (ℝ × CoordinateSpace (m + m)) × ℝ ↦
        ((p.1.1, phaseFst p.1.2), (p.2, phaseSnd p.1.2))) volume volume := by
      -- Compose `phaseJoin.symm` on `p.1.2` with coordinate permutation of product measures
      let φ₁ : (ℝ × CoordinateSpace (m + m)) × ℝ ≃ᵐ
          (ℝ × (CoordinateSpace m × CoordinateSpace m)) × ℝ :=
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (phaseJoin m).symm.toHomeomorph.toMeasurableEquiv).prodCongr (MeasurableEquiv.refl ℝ)
      let φ₂ : (ℝ × (CoordinateSpace m × CoordinateSpace m)) × ℝ ≃ᵐ
          (ℝ × CoordinateSpace m) × (ℝ × CoordinateSpace m) :=
        { toFun := fun q ↦ ((q.1.1, q.1.2.1), (q.2, q.1.2.2))
          invFun := fun r ↦ ((r.1.1, (r.1.2, r.2.2)), r.2.1)
          left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          measurable_toFun := by dsimp; fun_prop
          measurable_invFun := by dsimp; fun_prop }
      have hφ₁ : MeasurePreserving φ₁ volume volume := by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.volume_eq_prod,
          Measure.volume_eq_prod]
        exact ((MeasurePreserving.id _).prod (measurePreserving_phaseJoin_symm m)).prod
          (MeasurePreserving.id _)
      have hφ₂ : MeasurePreserving φ₂ volume volume := by
        let μR : Measure ℝ := volume
        let μC : Measure (CoordinateSpace m) := volume
        have hstep1 : MeasurePreserving
            (Prod.map (MeasurableEquiv.prodAssoc (α := ℝ) (β := CoordinateSpace m)
              (γ := CoordinateSpace m)).symm id)
            ((μR.prod (μC.prod μC)).prod μR)
            (((μR.prod μC).prod μC).prod μR) :=
          ((MeasureTheory.measurePreserving_prodAssoc μR μC μC).symm).prod (MeasurePreserving.id _)
        have hstep2 : MeasurePreserving
            (MeasurableEquiv.prodAssoc (α := ℝ × CoordinateSpace m)
              (β := CoordinateSpace m) (γ := ℝ))
            (((μR.prod μC).prod μC).prod μR)
            ((μR.prod μC).prod (μC.prod μR)) :=
          MeasureTheory.measurePreserving_prodAssoc _ _ _
        have hstep3 : MeasurePreserving
            (Prod.map id (Prod.swap : CoordinateSpace m × ℝ → ℝ × CoordinateSpace m))
            ((μR.prod μC).prod (μC.prod μR))
            ((μR.prod μC).prod (μR.prod μC)) :=
          (MeasurePreserving.id _).prod Measure.measurePreserving_swap
        have hcomp := hstep3.comp (hstep2.comp hstep1)
        have hfn : (⇑φ₂ : (ℝ × CoordinateSpace m × CoordinateSpace m) × ℝ →
            (ℝ × CoordinateSpace m) × ℝ × CoordinateSpace m) =
            Prod.map id Prod.swap ∘ ⇑MeasurableEquiv.prodAssoc ∘
              Prod.map (⇑MeasurableEquiv.prodAssoc.symm) id := by
          funext ⟨⟨_, ⟨_, _⟩⟩, _⟩; rfl
        rw [hfn]
        simpa only [μR, μC, Measure.volume_eq_prod] using hcomp
      have hcomp_eq : (fun p : (ℝ × CoordinateSpace (m + m)) × ℝ ↦
          ((p.1.1, phaseFst p.1.2), (p.2, phaseSnd p.1.2))) = ⇑φ₂ ∘ ⇑φ₁ := by
        funext ⟨⟨x₀, z'⟩, ζ₀⟩
        change ((x₀, phaseFst z'), (ζ₀, phaseSnd z')) =
          ((x₀, ((phaseJoin m).symm z').1), (ζ₀, ((phaseJoin m).symm z').2))
        rw [phaseJoin_symm_eq]
      rw [hcomp_eq]
      exact hφ₂.comp hφ₁
    have h2 : MeasurePreserving
        (fun p : (ℝ × CoordinateSpace m) × (ℝ × CoordinateSpace m) ↦
          (EuclideanSpace.consEquivL ℝ m p.1, EuclideanSpace.consEquivL ℝ m p.2))
        volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact (EuclideanSpace.measurePreserving_consEquivL m).prod
        (EuclideanSpace.measurePreserving_consEquivL m)
    exact (measurePreserving_phaseJoin (m + 1)).comp (h2.comp h1)
  rw [quadTau_def, ← he_mp.integral_comp e.toHomeomorph.measurableEmbedding
    (g := fun z ↦ g (phaseFst z 0) (phaseTail z) * wignerTau (1 / 2) u v z)]
  have hint_e : Integrable (fun p : (ℝ × CoordinateSpace (m + m)) × ℝ ↦
      g (phaseFst (e p) 0) (phaseTail (e p)) * wignerTau (1 / 2) u v (e p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (he_mp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).2 hint
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_e]
  have hint_outer : Integrable (fun p : ℝ × CoordinateSpace (m + m) ↦
      ∫ ζ₀ : ℝ, g (phaseFst (e (p, ζ₀)) 0) (phaseTail (e (p, ζ₀))) *
        wignerTau (1 / 2) u v (e (p, ζ₀))) (volume.prod volume) :=
    hint_e.integral_prod_left
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_outer]
  refine integral_congr_ae (.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [quadTau_def]
  refine integral_congr_ae (.of_forall fun z' ↦ ?_)
  dsimp only
  have hval : ∀ ζ₀ : ℝ,
      g (phaseFst (e ((x₀, z'), ζ₀)) 0) (phaseTail (e ((x₀, z'), ζ₀))) =
        g x₀ z' := fun ζ₀ ↦ by
    have h1 : phaseFst (e ((x₀, z'), ζ₀)) 0 = x₀ := by simp [e]
    have h2 : phaseTail (e ((x₀, z'), ζ₀)) = z' := by
      simp [e, phaseTail_phaseJoin_cons, phaseJoin_phaseFst_phaseSnd]
    rw [h1, h2]
  simp_rw [hval, integral_const_mul]
  congr 1
  have hw := integral_wignerHalf_snd_zero u v x₀ (phaseFst z') (phaseSnd z')
  simpa [e, phaseJoin_phaseFst_phaseSnd] using hw

/-- Fubini `L²` norm slicing along the `0`-th coordinate. -/
theorem norm_toLp_sq_eq_integral_sliceZero {m : ℕ}
    (u : 𝓢(CoordinateSpace (m + 1), ℂ)) :
    ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2 =
      ∫ x₀ : ℝ,
        ‖(schwartzSliceZero x₀ u).toLp 2 (volume : Measure (CoordinateSpace m))‖ ^ 2 := by
  have h := quadHalf_of_indep_snd_zero (g := fun _ _ ↦ (1 : ℂ)) continuous_const
    (C := 1) (M := 0) (fun _ _ ↦ by simp) u u
  have hre := congrArg Complex.re h
  rw [quadTau_half_one_self, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  simp_rw [quadTau_half_one_self, ← Complex.ofReal_pow] at hre
  rw [hre]
  have hof := congrArg Complex.re
    (integral_ofReal (f := fun x₀ : ℝ ↦
      ‖(schwartzSliceZero x₀ u).toLp 2 (volume : Measure (CoordinateSpace m))‖ ^ 2)
      (μ := (volume : Measure ℝ)))
  exact hof.trans (Complex.ofReal_re _)

end CoordinateSlicing

end TauCeti.Symbol
