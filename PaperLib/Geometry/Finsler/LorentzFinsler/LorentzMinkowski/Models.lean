module

public import PaperLib.Geometry.Finsler.LorentzFinsler.LorentzMinkowski.Basic
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

/-!
# Minkowski Model, Lorentzian Randers Perturbations, and Separation Witnesses

This module constructs concrete Lorentz--Finsler conic Lagrangians and separation witnesses:

- **Minkowski model**: `LorentzFinsler.minkowskiLagrangian` bridged to `TauCeti.minkowskiNormSq`,
  `TauCeti.lorentzForm`, `TauCeti.hyperboloid`, and `TauCeti.hyperboloidNormalize`, proved to be a
  Lorentz--Finsler conic Lagrangian on `TauCeti.futureCone E₀` for any real inner product space
  `E₀`.
- **Magnetic Randers perturbations**: `LorentzFinsler.randersLagrangian`, general perturbation
  invariance `LorentzFinsler.IsLorentzFinslerConeLagrangian.randers`, and the subluminal Minkowski
  Randers criterion `LorentzFinsler.isLorentzFinslerConeLagrangian_randers_minkowskiLagrangian`.
- **Separation witnesses**: a genuinely non-Riemannian asymmetric Randers witness violating both
  the quadratic parallelogram law and spatial parity symmetry, and a Euclidean energy witness
  separating Lorentz--Finsler conic Lagrangians from positive-definite quadratic energies.

## Main declarations

- `LorentzFinsler.minkowskiLagrangian`, `LorentzFinsler.randersLagrangian`,
  `LorentzFinsler.isLorentzFinslerConeLagrangian_minkowskiLagrangian`,
  `LorentzFinsler.IsLorentzFinslerConeLagrangian.randers`,
  `LorentzFinsler.isLorentzFinslerConeLagrangian_randers_minkowskiLagrangian`,
  `LorentzFinsler.exists_nonRiemannian_randers_lorentzFinslerConeLagrangian`,
  `LorentzFinsler.not_isLorentzFinslerConeLagrangian_euclideanEnergy`,
  `LorentzFinsler.exists_not_isLorentzFinslerConeLagrangian`.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace PaperLib.LorentzFinsler

/-! ### 4. Minkowski Model and Lorentzian Randers Magnetic Perturbations -/

section MinkowskiNormed
variable {E₀ : Type*} [NormedAddCommGroup E₀]

/-- The standard *Minkowski Lagrangian* `L_Mink(t, x) = (1/2) * (t^2 - ‖x‖^2)` on `ℝ × E₀`. -/
@[expose] noncomputable def minkowskiLagrangian (v : ℝ × E₀) : ℝ := 2⁻¹ * TauCeti.minkowskiNormSq v

/-- Definitional function-level formula for `LorentzFinsler.minkowskiLagrangian`. -/
theorem minkowskiLagrangian_def :
    (minkowskiLagrangian : ℝ × E₀ → ℝ) = fun v ↦ 2⁻¹ * TauCeti.minkowskiNormSq v := rfl

/-- Pointwise evaluation `minkowskiLagrangian v = 2⁻¹ * TauCeti.minkowskiNormSq v`. -/
@[simp, grind =]
theorem minkowskiLagrangian_apply (v : ℝ × E₀) :
    minkowskiLagrangian v = 2⁻¹ * TauCeti.minkowskiNormSq v := rfl

/-- `finslerLength minkowskiLagrangian v` simplifies to `√(TauCeti.minkowskiNormSq v)`. -/
theorem finslerLength_minkowskiLagrangian (v : ℝ × E₀) :
    finslerLength (minkowskiLagrangian (E₀ := E₀)) v = Real.sqrt (TauCeti.minkowskiNormSq v) := by
  rw [finslerLength_apply, minkowskiLagrangian_apply]; ring_nf

/-- The future unit indicatrix of `minkowskiLagrangian` on `TauCeti.futureCone E₀` equals
`TauCeti.hyperboloid E₀`. -/
theorem futureIndicatrix_minkowskiLagrangian_eq_hyperboloid :
    futureIndicatrix (TauCeti.futureCone E₀) (minkowskiLagrangian (E₀ := E₀)) =
      TauCeti.hyperboloid E₀ := by
  ext v; rw [mem_futureIndicatrix_iff, finslerLength_minkowskiLagrangian]
  refine ⟨fun ⟨hv, hsqrt⟩ ↦ ?_, fun hv ↦ ⟨TauCeti.hyperboloid_subset_futureCone hv, ?_⟩⟩
  · have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt
    rw [Real.sq_sqrt (TauCeti.minkowskiNormSq_pos hv).le, one_pow] at hsq
    exact TauCeti.mem_hyperboloid.mpr
      ⟨(norm_nonneg v.2).trans_lt (TauCeti.mem_futureCone.mp hv), hsq⟩
  · rw [(TauCeti.mem_hyperboloid.mp hv).2, Real.sqrt_one]

/-- Radial proper-time normalization for `minkowskiLagrangian` equals
`TauCeti.hyperboloidNormalize`. -/
theorem finslerLength_inv_smul_minkowskiLagrangian_eq_hyperboloidNormalize [NormedSpace ℝ E₀]
    (v : ℝ × E₀) :
    (finslerLength (minkowskiLagrangian (E₀ := E₀)) v)⁻¹ • v = TauCeti.hyperboloidNormalize v := by
  rw [finslerLength_minkowskiLagrangian, TauCeti.hyperboloidNormalize_def]

end MinkowskiNormed

section MinkowskiInner
variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]

/-- The Fréchet derivative of `minkowskiLagrangian` at `p` is `-TauCeti.lorentzForm p`. -/
theorem hasFDerivAt_minkowskiLagrangian (p : ℝ × E₀) :
    HasFDerivAt (minkowskiLagrangian (E₀ := E₀)) (-TauCeti.lorentzForm p) p := by
  rw [minkowskiLagrangian_def]
  refine ((TauCeti.hasFDerivAt_minkowskiNormSq p).const_mul (2⁻¹ : ℝ)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; simp

/-- Explicit evaluation `fderiv ℝ minkowskiLagrangian p v = p.1 * v.1 - ⟪p.2, v.2⟫_ℝ`. -/
@[simp, grind =]
theorem fderiv_minkowskiLagrangian_apply (p v : ℝ × E₀) :
    fderiv ℝ (minkowskiLagrangian (E₀ := E₀)) p v = p.1 * v.1 - ⟪p.2, v.2⟫_ℝ := by
  rw [(hasFDerivAt_minkowskiLagrangian p).fderiv, neg_apply, TauCeti.lorentzForm_apply, neg_sub]

/-- The fundamental tensor of `minkowskiLagrangian` at every `p` equals `-TauCeti.lorentzForm`. -/
theorem fundamentalTensor_minkowskiLagrangian (p : ℝ × E₀) :
    fundamentalTensor (minkowskiLagrangian (E₀ := E₀)) p = -(TauCeti.lorentzForm (E := E₀)) := by
  have hdf : fderiv ℝ (minkowskiLagrangian (E₀ := E₀)) =
      (-(TauCeti.lorentzForm (E := E₀)) : (ℝ × E₀) →L[ℝ] (ℝ × E₀) →L[ℝ] ℝ) :=
    funext fun q ↦ (hasFDerivAt_minkowskiLagrangian q).fderiv
  rw [fundamentalTensor_def, hdf, ContinuousLinearMap.fderiv]

private lemma contDiff_minkowskiLagrangian : ContDiff ℝ 2 (minkowskiLagrangian (E₀ := E₀)) := by
  rw [show (minkowskiLagrangian (E₀ := E₀)) = fun v ↦ 2⁻¹ * (v.1 ^ 2 - ‖v.2‖ ^ 2) from
    funext fun v ↦ by rw [minkowskiLagrangian_apply, TauCeti.minkowskiNormSq_def]]
  exact contDiff_const.mul ((contDiff_fst.pow 2).sub ((contDiff_norm_sq ℝ).comp contDiff_snd))

/-- **Minkowski Conic Lagrangian Theorem.** On any real inner product space `E₀`,
`minkowskiLagrangian` is a Lorentz--Finsler conic Lagrangian on `TauCeti.futureCone E₀`. -/
theorem isLorentzFinslerConeLagrangian_minkowskiLagrangian :
    IsLorentzFinslerConeLagrangian (TauCeti.futureCone E₀) (minkowskiLagrangian (E₀ := E₀)) := by
  refine ⟨isOpen_futureCone, isPosCone_futureCone, contDiff_minkowskiLagrangian.contDiffOn, ?_,
    fun v hv ↦ mul_pos (by positivity) (TauCeti.minkowskiNormSq_pos hv), fun v hv w hw hw0 ↦ ?_⟩
  · rw [isPosHomogeneousOn_iff]; intro v hv t ht
    rw [minkowskiLagrangian_apply, minkowskiLagrangian_apply,
      isPosHomogeneousOn_minkowskiNormSq (TauCeti.futureCone E₀) hv ht, smul_eq_mul, smul_eq_mul]
    ring
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_minkowskiLagrangian_apply,
      sub_eq_zero] at hw
    rw [TauCeti.mem_futureCone] at hv
    have hv1 : 0 < v.1 := (norm_nonneg v.2).trans_lt hv
    have hw2_ne : w.2 ≠ 0 := fun hw2 ↦ hw0 <| Prod.ext
      ((mul_eq_zero.mp (by rw [hw2, inner_zero_right] at hw; exact hw)).resolve_left hv1.ne') hw2
    have hcs : (v.1 * w.1) ^ 2 ≤ ‖v.2‖ ^ 2 * ‖w.2‖ ^ 2 := by
      have hinner := real_inner_mul_inner_self_le v.2 w.2
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← hw] at hinner; linarith
    have hstrict : ‖v.2‖ ^ 2 * ‖w.2‖ ^ 2 < v.1 ^ 2 * ‖w.2‖ ^ 2 :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hv (norm_nonneg v.2) two_ne_zero)
        (pow_pos (norm_pos_iff.mpr hw2_ne) 2)
    have hlt_sq : w.1 ^ 2 < ‖w.2‖ ^ 2 :=
      lt_of_mul_lt_mul_left (a := v.1 ^ 2) (by nlinarith) (sq_nonneg v.1)
    rw [fundamentalTensor_minkowskiLagrangian, neg_apply, neg_apply, TauCeti.lorentzForm_self,
      neg_neg, TauCeti.minkowskiNormSq_def]; linarith

end MinkowskiInner

section Randers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *Lorentzian Randers Lagrangian* `L_β(v) = (1/2) * (F_{L₀}(v) + β(v))^2`. -/
@[expose] noncomputable def randersLagrangian (L₀ : E → ℝ) (β : E →L[ℝ] ℝ) (v : E) : ℝ :=
  2⁻¹ * (finslerLength L₀ v + β v) ^ 2

/-- Definitional function-level formula for `LorentzFinsler.randersLagrangian L₀ β`. -/
theorem randersLagrangian_def (L₀ : E → ℝ) (β : E →L[ℝ] ℝ) :
    randersLagrangian L₀ β = fun v ↦ 2⁻¹ * (finslerLength L₀ v + β v) ^ 2 := rfl

/-- Pointwise evaluation `randersLagrangian L₀ β v = 2⁻¹ * (finslerLength L₀ v + β v) ^ 2`. -/
@[simp, grind =]
theorem randersLagrangian_apply (L₀ : E → ℝ) (β : E →L[ℝ] ℝ) (v : E) :
    randersLagrangian L₀ β v = 2⁻¹ * (finslerLength L₀ v + β v) ^ 2 := rfl

/-- Whenever `0 ≤ finslerLength L₀ v + β v`, `finslerLength (randersLagrangian L₀ β) v` recovers
`finslerLength L₀ v + β v`. -/
theorem finslerLength_randersLagrangian {L₀ : E → ℝ} {β : E →L[ℝ] ℝ} {v : E}
    (hpos : 0 ≤ finslerLength L₀ v + β v) :
    finslerLength (randersLagrangian L₀ β) v = finslerLength L₀ v + β v := by
  rw [finslerLength_apply, randersLagrangian_apply,
    show 2 * (2⁻¹ * (finslerLength L₀ v + β v) ^ 2) = (finslerLength L₀ v + β v) ^ 2 by ring,
    Real.sqrt_sq hpos]

private lemma fderiv_half_sq {C : Set E} {h : E → ℝ} (hC : IsOpen C) (hh : ContDiffOn ℝ 2 h C)
    {v : E} (hv : v ∈ C) : fderiv ℝ (fun x ↦ 2⁻¹ * h x ^ 2) v = h v • fderiv ℝ h v := by
  have hdx := (hh.differentiableOn two_ne_zero v hv).differentiableAt (hC.mem_nhds hv)
  refine (((hdx.hasFDerivAt.pow 2).const_mul (2⁻¹ : ℝ)).congr_fderiv ?_).fderiv
  ext u; simp; ring

private lemma fundamentalTensor_half_sq {C : Set E} {h : E → ℝ} (hC : IsOpen C)
    (hh : ContDiffOn ℝ 2 h C) {v : E} (hv : v ∈ C) (w : E) :
    fundamentalTensor (fun x ↦ 2⁻¹ * h x ^ 2) v w w =
      (fderiv ℝ h v w) ^ 2 + h v * fundamentalTensor h v w w := by
  have hdf : fderiv ℝ (fun y ↦ 2⁻¹ * h y ^ 2) =ᶠ[𝓝 v] fun x ↦ h x • fderiv ℝ h x := by
    filter_upwards [hC.mem_nhds hv] with x hx using fderiv_half_sq hC hh hx
  have hdh := (hh.differentiableOn two_ne_zero v hv).differentiableAt (hC.mem_nhds hv)
  have hddh := ((hh.fderiv_of_isOpen hC (m := 1) (by norm_num)).differentiableOn one_ne_zero v
    hv).differentiableAt (hC.mem_nhds hv)
  have h2 : HasFDerivAt (fun x ↦ h x • fderiv ℝ h x)
      (h v • fderiv ℝ (fderiv ℝ h) v + (fderiv ℝ h v).smulRight (fderiv ℝ h v)) v :=
    hdh.hasFDerivAt.smul hddh.hasFDerivAt
  rw [fundamentalTensor_apply, hdf.fderiv_eq, h2.fderiv]; simp [pow_two, add_comm]

private lemma fundamentalTensor_add_clm {C : Set E} {F₀ : E → ℝ} (hC : IsOpen C)
    (hF₀ : ContDiffOn ℝ 2 F₀ C) (β : E →L[ℝ] ℝ) {v : E} (hv : v ∈ C) :
    fundamentalTensor (fun x ↦ F₀ x + β x) v = fundamentalTensor F₀ v := by
  rw [fundamentalTensor_add (hF₀.contDiffAt (hC.mem_nhds hv)) β.contDiff.contDiffAt]
  have hβ2 : fundamentalTensor (fun x ↦ β x) v = 0 := by
    rw [fundamentalTensor_def, show fderiv ℝ (fun x ↦ β x) = fun _ ↦ β from funext fun _ ↦ β.fderiv,
      fderiv_const_apply]
  rw [hβ2]; ext u w; simp

/-- **General Lorentzian Randers Perturbation Invariance.** If `L₀` is a Lorentz--Finsler conic
Lagrangian on `C` and `0 < finslerLength L₀ v + β v` on `C`, then `randersLagrangian L₀ β` is a
Lorentz--Finsler conic Lagrangian on `C`. -/
theorem IsLorentzFinslerConeLagrangian.randers {C : Set E} {L₀ : E → ℝ}
    (hL₀ : IsLorentzFinslerConeLagrangian C L₀) (β : E →L[ℝ] ℝ)
    (hβ : ∀ v ∈ C, 0 < finslerLength L₀ v + β v) :
    IsLorentzFinslerConeLagrangian C (randersLagrangian L₀ β) := by
  set F₀ := finslerLength L₀
  set Fβ : E → ℝ := fun x ↦ F₀ x + β x
  have hF₀_c2 : ContDiffOn ℝ 2 F₀ C := hL₀.contDiffOn_finslerLength
  have hFβ_c2 : ContDiffOn ℝ 2 Fβ C := hF₀_c2.add β.contDiff.contDiffOn
  have hLβ_eq : randersLagrangian L₀ β = fun x ↦ 2⁻¹ * Fβ x ^ 2 :=
    randersLagrangian_def L₀ β
  have hL₀_eq : EqOn L₀ (fun x ↦ 2⁻¹ * F₀ x ^ 2) C := fun v hv ↦ by
    dsimp only; rw [sq_finslerLength (hL₀.pos hv).le]; ring
  have hLβ_c2 : ContDiffOn ℝ 2 (randersLagrangian L₀ β) C := by
    rw [hLβ_eq]; exact contDiffOn_const.mul (hFβ_c2.pow 2)
  have hLβ_hom : IsPosHomogeneousOn 2 C (randersLagrangian L₀ β) := by
    rw [hLβ_eq]
    have hsq :=
      (hL₀.isPosHomogeneousOn_finslerLength.add
        (isPosHomogeneousOn_one_continuousLinearMap β C)).sq
    rw [mul_one] at hsq; simpa only [smul_eq_mul] using hsq.const_smul (2⁻¹ : ℝ)
  have hLβ_pos : ∀ v ∈ C, 0 < randersLagrangian L₀ β v := fun v hv ↦ by
    rw [randersLagrangian_apply]; exact mul_pos (by positivity) (pow_pos (hβ v hv) 2)
  refine ⟨hL₀.isOpen, hL₀.isPosCone, hLβ_c2, hLβ_hom, hLβ_pos, fun v hv w hw hw0 ↦ ?_⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  have hdFβ_w : fderiv ℝ Fβ v w = 0 := by
    have hfderiv_Lβ : fderiv ℝ (randersLagrangian L₀ β) v = Fβ v • fderiv ℝ Fβ v := by
      rw [hLβ_eq]; exact fderiv_half_sq hL₀.isOpen hFβ_c2 hv
    rwa [hfderiv_Lβ, smul_apply, smul_eq_mul, mul_eq_zero_iff_left (hβ v hv).ne'] at hw
  have hw_not_span : w ∉ Submodule.span ℝ {v} := by
    rw [Submodule.mem_span_singleton]; rintro ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun hc ↦ hw0 (by simp [hc])
    have hself := hLβ_hom.fderiv_apply_self_real hv
      ((hLβ_c2.differentiableOn two_ne_zero v hv).differentiableAt (hL₀.isOpen.mem_nhds hv))
    rw [map_smul, hself, smul_eq_mul] at hw
    exact mul_ne_zero hc0 (mul_pos two_pos (hLβ_pos v hv)).ne' hw
  have hg_L₀ : fundamentalTensor L₀ v w w =
      (fderiv ℝ F₀ v w) ^ 2 + F₀ v * fundamentalTensor F₀ v w w := by
    have hdf_eq : fderiv ℝ L₀ =ᶠ[𝓝 v] fderiv ℝ (fun x ↦ 2⁻¹ * F₀ x ^ 2) := by
      filter_upwards [hL₀.isOpen.mem_nhds hv] with x hx
      exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨C, hL₀.isOpen.mem_nhds hx, hL₀_eq⟩).fderiv_eq
    rw [fundamentalTensor_apply, hdf_eq.fderiv_eq, ← fundamentalTensor_apply]
    exact fundamentalTensor_half_sq hL₀.isOpen hF₀_c2 hv w
  have hdF₀_w : fderiv ℝ F₀ v w = (F₀ v)⁻¹ * fderiv ℝ L₀ v w := by
    rw [fderiv_finslerLength (hL₀.differentiableAt hv) (hL₀.pos hv), smul_apply, smul_eq_mul]
  have hF₀_pos : 0 < F₀ v := hL₀.finslerLength_pos hv
  have hhess_F₀ : F₀ v ^ 3 * fundamentalTensor F₀ v w w =
      2 * L₀ v * fundamentalTensor L₀ v w w - (fderiv ℝ L₀ v w) ^ 2 := by
    have hmul := congrArg (fun t : ℝ ↦ F₀ v ^ 2 * t) hg_L₀
    simp only [hdF₀_w] at hmul
    have hsimp : F₀ v ^ 2 * (((F₀ v)⁻¹ * fderiv ℝ L₀ v w) ^ 2 +
        F₀ v * fundamentalTensor F₀ v w w) =
        (fderiv ℝ L₀ v w) ^ 2 + F₀ v ^ 3 * fundamentalTensor F₀ v w w := by field_simp [hF₀_pos.ne']
    rw [hsimp, sq_finslerLength (hL₀.pos hv).le] at hmul; linarith
  have hhess_neg : fundamentalTensor F₀ v w w < 0 := by
    have hdef_neg : F₀ v ^ 3 * fundamentalTensor F₀ v w w < 0 := by
      rw [hhess_F₀]; exact (hL₀.two_mul_fundamentalTensor_sub_sq_neg_iff hv).mpr hw_not_span
    nlinarith [pow_pos hF₀_pos 3]
  rw [hLβ_eq, fundamentalTensor_half_sq hL₀.isOpen hFβ_c2 hv w, hdFβ_w,
    fundamentalTensor_add_clm hL₀.isOpen hF₀_c2 β hv, sq, mul_zero, zero_add]
  exact mul_neg_of_pos_of_neg (hβ v hv) hhess_neg

end Randers

section MinkowskiRanders
variable {E₀ : Type*} [NormedAddCommGroup E₀]

/-- **Subluminal Minkowski Randers Positivity.** For `0 < α` and `‖η‖ ≤ α`, `β(t, x) = α * t + η(x)`
satisfies `0 < finslerLength minkowskiLagrangian v + β v` on `TauCeti.futureCone E₀`. -/
theorem finslerLength_minkowskiLagrangian_add_pos_of_norm_le [NormedSpace ℝ E₀]
    {α : ℝ} (hα : 0 < α) {η : E₀ →L[ℝ] ℝ} (hη : ‖η‖ ≤ α)
    {v : ℝ × E₀} (hv : v ∈ TauCeti.futureCone E₀) :
    0 < finslerLength (minkowskiLagrangian (E₀ := E₀)) v +
      (α • ContinuousLinearMap.fst ℝ ℝ E₀ + η.comp (ContinuousLinearMap.snd ℝ ℝ E₀)) v := by
  rw [TauCeti.mem_futureCone] at hv
  have hη_le : |η v.2| ≤ α * ‖v.2‖ :=
    (η.le_opNorm v.2).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg v.2))
  have hβ_pos : 0 < α * v.1 + η v.2 := by nlinarith [(abs_le.mp hη_le).1]
  have hF_pos : 0 < finslerLength (minkowskiLagrangian (E₀ := E₀)) v := by
    rw [finslerLength_minkowskiLagrangian]
    exact Real.sqrt_pos.mpr (TauCeti.minkowskiNormSq_pos (TauCeti.mem_futureCone.mpr hv))
  simpa using add_pos hF_pos hβ_pos

/-- **Subluminal Minkowski Randers Criterion.** On `ℝ × E₀` for any real inner product space `E₀`,
if `0 < α` and `‖η‖ ≤ α`, then the Randers perturbation by `β(t, x) = α * t + η(x)` is a
Lorentz--Finsler conic Lagrangian on `TauCeti.futureCone E₀`. -/
theorem isLorentzFinslerConeLagrangian_randers_minkowskiLagrangian [InnerProductSpace ℝ E₀]
    {α : ℝ} (hα : 0 < α) {η : E₀ →L[ℝ] ℝ} (hη : ‖η‖ ≤ α) :
    IsLorentzFinslerConeLagrangian (TauCeti.futureCone E₀)
      (randersLagrangian (minkowskiLagrangian (E₀ := E₀))
        (α • ContinuousLinearMap.fst ℝ ℝ E₀ + η.comp (ContinuousLinearMap.snd ℝ ℝ E₀))) :=
  isLorentzFinslerConeLagrangian_minkowskiLagrangian.randers _ fun _ hv ↦
    finslerLength_minkowskiLagrangian_add_pos_of_norm_le hα hη hv

end MinkowskiRanders

/-! ### 5. Non-Riemannian Asymmetry and Non-Lorentzian Separation Witnesses -/

section Witnesses
variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]

/-- **Positive Non-Riemannian Lorentz--Finsler Randers Witness.** On any nontrivial real inner
product space `E₀`, there exists a Lorentz--Finsler conic Randers Lagrangian `L` on
`TauCeti.futureCone E₀` violating both the quadratic parallelogram law and spatial parity symmetry
inside `TauCeti.futureCone E₀`. -/
theorem exists_nonRiemannian_randers_lorentzFinslerConeLagrangian [Nontrivial E₀] :
    ∃ (L : ℝ × E₀ → ℝ) (u v : ℝ × E₀) (x : E₀),
      IsLorentzFinslerConeLagrangian (TauCeti.futureCone E₀) L ∧
      u ∈ TauCeti.futureCone E₀ ∧ v ∈ TauCeti.futureCone E₀ ∧
      u + v ∈ TauCeti.futureCone E₀ ∧ u - v ∈ TauCeti.futureCone E₀ ∧
      L (u + v) + L (u - v) ≠ 2 * L u + 2 * L v ∧
      ((2 : ℝ), x) ∈ TauCeti.futureCone E₀ ∧ ((2 : ℝ), -x) ∈ TauCeti.futureCone E₀ ∧
      L ((2 : ℝ), x) ≠ L ((2 : ℝ), -x) := by
  obtain ⟨e, he⟩ := exists_norm_eq E₀ zero_le_one
  let η : E₀ →L[ℝ] ℝ := (2⁻¹ : ℝ) • innerSL ℝ e
  have hη : ‖η‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm, he]; norm_num
  let β : (ℝ × E₀) →L[ℝ] ℝ :=
    (1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E₀ + η.comp (ContinuousLinearMap.snd ℝ ℝ E₀)
  let L := randersLagrangian (minkowskiLagrangian (E₀ := E₀)) β
  have hLF : IsLorentzFinslerConeLagrangian (TauCeti.futureCone E₀) L :=
    isLorentzFinslerConeLagrangian_randers_minkowskiLagrangian one_pos hη
  let x : E₀ := (2⁻¹ : ℝ) • e
  have hx_norm : ‖x‖ = 2⁻¹ := by rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
  have hηx : η x = 4⁻¹ := by
    have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    simp only [η, x, smul_apply, innerSL_apply_apply, real_inner_smul_right, hee, smul_eq_mul]
    norm_num
  let u : ℝ × E₀ := (3, 0); let v : ℝ × E₀ := (1, x)
  have heval : ∀ t : ℝ, ∀ y : E₀,
      L (t, y) = 2⁻¹ * (Real.sqrt (t ^ 2 - ‖y‖ ^ 2) + (t + η y)) ^ 2 := fun t y ↦ by
    simp [L, β, TauCeti.minkowskiNormSq_def]
  have hLu : L u = 18 := by
    rw [heval 3 0, norm_zero, map_zero, show (3 : ℝ) ^ 2 - 0 ^ 2 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]; norm_num
  have hLv : L v = (2 * Real.sqrt 3 + 5) ^ 2 / 32 := by
    rw [heval 1 x, hx_norm, hηx, show (1 : ℝ) ^ 2 - (2⁻¹ : ℝ) ^ 2 = 3 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hLadd : L (u + v) = (6 * Real.sqrt 7 + 17) ^ 2 / 32 := by
    change L (3 + 1, 0 + x) = _; rw [zero_add, heval, hx_norm, hηx,
      show ((3 : ℝ) + 1) ^ 2 - (2⁻¹ : ℝ) ^ 2 = (3 ^ 2 * 7) / 2 ^ 2 by norm_num,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hLsub : L (u - v) = (2 * Real.sqrt 15 + 7) ^ 2 / 32 := by
    change L (3 - 1, 0 - x) = _; rw [zero_sub, heval, norm_neg, hx_norm, map_neg, hηx,
      show ((3 : ℝ) - 1) ^ 2 - (2⁻¹ : ℝ) ^ 2 = 15 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hpar_lhs : L (u + v) + L (u - v) = (650 + 204 * Real.sqrt 7 + 28 * Real.sqrt 15) / 32 := by
    rw [hLadd, hLsub]
    linear_combination (9 / 8) * Real.sq_sqrt (show (0 : ℝ) ≤ 7 by positivity) +
      (1 / 8) * Real.sq_sqrt (show (0 : ℝ) ≤ 15 by positivity)
  have hpar_rhs : 2 * L u + 2 * L v = (613 + 20 * Real.sqrt 3) / 16 := by
    rw [hLu, hLv]; linear_combination (Real.sq_sqrt (show (0 : ℝ) ≤ 3 by positivity)) / 4
  have hpar_ne : L (u + v) + L (u - v) ≠ 2 * L u + 2 * L v := by
    rw [hpar_lhs, hpar_rhs]; intro heq
    have h3 : Real.sqrt 3 < (1733 : ℝ) / 1000 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
    have h7 : (2645 : ℝ) / 1000 < Real.sqrt 7 := by rw [Real.lt_sqrt (by positivity)]; norm_num
    have h15 : (3872 : ℝ) / 1000 < Real.sqrt 15 := by rw [Real.lt_sqrt (by positivity)]; norm_num
    linarith
  have hpar_asym : L ((2 : ℝ), x) ≠ L ((2 : ℝ), -x) := by
    rw [heval 2 x, heval 2 (-x), norm_neg, hx_norm, map_neg, hηx]
    have hs : 0 < Real.sqrt (2 ^ 2 - (2⁻¹ : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    intro heq; nlinarith
  exact ⟨L, u, v, x, hLF, by simp [u, TauCeti.mem_futureCone],
    by rw [TauCeti.mem_futureCone]; simp [v, hx_norm]; norm_num,
    by rw [TauCeti.mem_futureCone]; simp [u, v, hx_norm]; norm_num,
    by rw [TauCeti.mem_futureCone]; simp [u, v, hx_norm]; norm_num, hpar_ne,
    by rw [TauCeti.mem_futureCone]; simp [hx_norm]; norm_num,
    by rw [TauCeti.mem_futureCone]; simp [hx_norm]; norm_num, hpar_asym⟩

/-- **Negative Euclidean Energy Separation Witness.** On any nontrivial real inner product space
`E₀`, `fun v : ℝ × E₀ ↦ 2⁻¹ * (v.1 ^ 2 + ‖v.2‖ ^ 2)` is smooth, positively `2`-homogeneous, and
strictly positive on `TauCeti.futureCone E₀`, yet fails `IsLorentzFinslerConeLagrangian`. -/
theorem not_isLorentzFinslerConeLagrangian_euclideanEnergy [Nontrivial E₀] :
    ContDiffOn ℝ 2 (fun v : ℝ × E₀ ↦ 2⁻¹ * (v.1 ^ 2 + ‖v.2‖ ^ 2)) (TauCeti.futureCone E₀) ∧
    IsPosHomogeneousOn 2 (TauCeti.futureCone E₀) (fun v : ℝ × E₀ ↦ 2⁻¹ * (v.1 ^ 2 + ‖v.2‖ ^ 2)) ∧
    (∀ v ∈ TauCeti.futureCone E₀, 0 < 2⁻¹ * (v.1 ^ 2 + ‖v.2‖ ^ 2)) ∧
    ¬ IsLorentzFinslerConeLagrangian (TauCeti.futureCone E₀)
      (fun v : ℝ × E₀ ↦ 2⁻¹ * (v.1 ^ 2 + ‖v.2‖ ^ 2)) := by
  let L_eucl : ℝ × E₀ → ℝ := fun v ↦ 2⁻¹ * (v.1 ^ 2 + ‖v.2‖ ^ 2)
  let q_fst : ℝ × E₀ → ℝ := fun v ↦ v.1 ^ 2
  have heq : L_eucl = fun v ↦ q_fst v - minkowskiLagrangian v := by
    ext v; dsimp only [L_eucl, q_fst]; rw [minkowskiLagrangian_apply, TauCeti.minkowskiNormSq_def]
    ring
  have hq_fderiv : ∀ p : ℝ × E₀,
      HasFDerivAt q_fst ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ E₀) p := fun p ↦ by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp [mul_comm]
  have hq_c2 : ContDiff ℝ 2 q_fst := contDiff_fst.pow 2
  have hc2 : ContDiffOn ℝ 2 L_eucl (TauCeti.futureCone E₀) := by
    rw [heq]; exact (hq_c2.sub contDiff_minkowskiLagrangian).contDiffOn
  have hhom : IsPosHomogeneousOn 2 (TauCeti.futureCone E₀) L_eucl := by
    rw [isPosHomogeneousOn_iff]; intro v _ t ht; dsimp only [L_eucl]
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le,
      Real.rpow_two, smul_eq_mul]; ring
  have hpos : ∀ v ∈ TauCeti.futureCone E₀, 0 < L_eucl v := fun v hv ↦ by
    have hv1 : 0 < v.1 := (norm_nonneg v.2).trans_lt (TauCeti.mem_futureCone.mp hv)
    dsimp only [L_eucl]; positivity
  refine ⟨hc2, hhom, hpos, fun hLF ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_norm_eq E₀ zero_le_one
  let v₀ : ℝ × E₀ := (1, 0); let w₀ : ℝ × E₀ := (0, e)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have he0 : e = 0 := congrArg Prod.snd h0; rw [he0, norm_zero] at he; norm_num at he
  have hdf_v₀ : fderiv ℝ L_eucl v₀ = ContinuousLinearMap.fst ℝ ℝ E₀ := by
    have hd : HasFDerivAt L_eucl
        ((2 * v₀.1) • ContinuousLinearMap.fst ℝ ℝ E₀ - -TauCeti.lorentzForm v₀) v₀ := by
      rw [heq]; exact (hq_fderiv v₀).sub (hasFDerivAt_minkowskiLagrangian v₀)
    rw [hd.fderiv]; apply ContinuousLinearMap.ext; intro z; simp [v₀]; ring
  have hw₀_ker : w₀ ∈ LinearMap.ker (fderiv ℝ L_eucl v₀).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdf_v₀]; simp [w₀]
  have hhess_q : fundamentalTensor q_fst v₀ w₀ w₀ = 0 := by
    let Q_clm : (ℝ × E₀) →L[ℝ] (ℝ × E₀) →L[ℝ] ℝ :=
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E₀).smulRight (ContinuousLinearMap.fst ℝ ℝ E₀)
    have hf : fderiv ℝ q_fst = Q_clm := by
      funext p; apply ContinuousLinearMap.ext; intro z
      rw [(hq_fderiv p).fderiv]; simp [Q_clm, mul_comm]
    rw [fundamentalTensor_apply, hf, Q_clm.fderiv]; simp [w₀, Q_clm]
  have hhess_eucl : fundamentalTensor L_eucl v₀ w₀ w₀ = 1 := by
    rw [heq, fundamentalTensor_sub hq_c2.contDiffAt contDiff_minkowskiLagrangian.contDiffAt,
      sub_apply, sub_apply, hhess_q, fundamentalTensor_minkowskiLagrangian, neg_apply, neg_apply,
      TauCeti.lorentzForm_self, zero_sub, neg_neg, TauCeti.minkowskiNormSq_def]; simp [w₀, he]
  have hneg := hLF.transverse_neg one_zero_mem_futureCone hw₀_ker hw₀_ne
  change fundamentalTensor L_eucl v₀ w₀ w₀ < 0 at hneg; linarith

/-- Non-tautology witness: on any nontrivial real inner product space `E₀`, there exists a smooth,
positively `2`-homogeneous, strictly positive functional on `TauCeti.futureCone E₀` failing
`IsLorentzFinslerConeLagrangian`. -/
theorem exists_not_isLorentzFinslerConeLagrangian [Nontrivial E₀] :
    ∃ L : ℝ × E₀ → ℝ, ContDiffOn ℝ 2 L (TauCeti.futureCone E₀) ∧
      IsPosHomogeneousOn 2 (TauCeti.futureCone E₀) L ∧
      (∀ v ∈ TauCeti.futureCone E₀, 0 < L v) ∧
      ¬ IsLorentzFinslerConeLagrangian (TauCeti.futureCone E₀) L :=
  ⟨fun v ↦ 2⁻¹ * (v.1 ^ 2 + ‖v.2‖ ^ 2), not_isLorentzFinslerConeLagrangian_euclideanEnergy⟩

end Witnesses

end PaperLib.LorentzFinsler
