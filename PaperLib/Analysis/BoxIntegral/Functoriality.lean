module

public import TauCeti.Analysis.BoxIntegral.Examples.GaugeFTC

/-!
# Continuous Linear Functoriality, Cartesian Products, and Uniform Convergence for Box Integrals

This module develops continuous `ℝ`-linear functoriality, continuous linear equivalence invariance,
binary Cartesian product characterizations, sharpness of integrability guards on totalized integral
values, and uniform convergence theorems across all eight `BoxIntegral.IntegrationParams` regimes
as well as oriented one-dimensional Henstock--Kurzweil interval integrals (`TauCeti.BoxIntegral`).

## Main declarations

- `BoxIntegral.BoxAdditiveMap.postcomp`: continuous `ℝ`-linear postcomposition of an
  operator-valued box-additive volume.
- `BoxIntegral.integralSum_postcomp`, `BoxIntegral.HasIntegral.postcomp`,
  `BoxIntegral.Integrable.postcomp`, `ContinuousLinearMap.integral_postcomp`,
  `ContinuousLinearEquiv.hasIntegral_postcomp_iff`, `BoxIntegral.integrable_postcomp_iff`,
  `BoxIntegral.integral_postcomp_equiv`: functoriality and equivalence invariance under volume
  postcomposition.
- `BoxIntegral.integralSum_comp_continuousLinearMap`,
  `BoxIntegral.HasIntegral.map_continuousLinearMap`,
  `BoxIntegral.HasIntegral.map_continuousLinearMap_volume`,
  `BoxIntegral.Integrable.map_continuousLinearMap`, `ContinuousLinearMap.integral_comp`,
  `ContinuousLinearEquiv.hasIntegral_comp_iff`, `BoxIntegral.integrable_comp_iff`,
  `BoxIntegral.integral_comp_equiv`: integrand postcomposition for scalar box-additive volumes.
- `TauCeti.BoxIntegral.HasHenstockIntervalIntegral.map_continuousLinearMap`,
  `TauCeti.BoxIntegral.HenstockIntervalIntegrable.map_continuousLinearMap`,
  `ContinuousLinearEquiv.hasHenstockIntervalIntegral_comp_iff`,
  `TauCeti.BoxIntegral.henstockIntervalIntegrable_comp_iff`: functoriality for oriented
  Henstock--Kurzweil interval integrals.
- `BoxIntegral.hasIntegral_prod_iff`, `BoxIntegral.integrable_prod_iff`,
  `BoxIntegral.integral_prod`, `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_prod_iff`,
  `TauCeti.BoxIntegral.henstockIntervalIntegrable_prod_iff`: Cartesian product characterizations.
- `BoxIntegral.integral_comp_snd_ne_of_not_integrable`,
  `BoxIntegral.exists_continuousLinearMap_integral_comp_ne`: sharpness of the `Integrable` guard on
  totalized `BoxIntegral.integral`.
- `BoxIntegral.norm_integralSum_le_of_le_const`, `BoxIntegral.HasIntegral.norm_le_of_le_const`,
  `BoxIntegral.HasIntegral.of_tendstoUniformlyOn`, `BoxIntegral.hasIntegral_of_tendstoUniformlyOn`,
  `BoxIntegral.integrable_of_tendstoUniformlyOn`,
  `BoxIntegral.tendsto_integral_of_tendstoUniformlyOn`,
  `TauCeti.BoxIntegral.HasHenstockIntervalIntegral.of_tendstoUniformlyOn`,
  `TauCeti.BoxIntegral.hasHenstockIntervalIntegral_of_tendstoUniformlyOn`,
  `TauCeti.BoxIntegral.henstockIntervalIntegrable_of_tendstoUniformlyOn`: norm bounds and uniform
  convergence theorems.
-/

public section

open scoped Topology NNReal ENNReal Uniformity BoxIntegral
open Set Finset Filter Metric MeasureTheory TauCeti.BoxIntegral

noncomputable section

/-! ### Operator-valued box-additive volume postcomposition -/

namespace BoxIntegral.BoxAdditiveMap

section Postcomp

variable {ι E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {I₀ : WithTop (Box ι)}

/-- Continuous `ℝ`-linear postcomposition of an `(E →L[ℝ] F)`-valued box-additive map below `I₀`
with `L : F →L[ℝ] G`, sending each box `J` to `L.comp (vol J)`. -/
def postcomp (vol : ι →ᵇᵃ[I₀] E →L[ℝ] F) (L : F →L[ℝ] G) : ι →ᵇᵃ[I₀] E →L[ℝ] G :=
  vol.map { toFun := L.comp, map_zero' := L.comp_zero, map_add' := L.comp_add }

/-- Explicit `BoxAdditiveMap.map` presentation of `BoxAdditiveMap.postcomp`. -/
theorem postcomp_def (vol : ι →ᵇᵃ[I₀] E →L[ℝ] F) (L : F →L[ℝ] G) :
    vol.postcomp L =
      vol.map { toFun := L.comp, map_zero' := L.comp_zero, map_add' := L.comp_add } := by rfl

/-- Evaluation of `vol.postcomp L` at a box `J` and vector `e`. -/
@[simp, grind =]
theorem postcomp_apply (vol : ι →ᵇᵃ[I₀] E →L[ℝ] F) (L : F →L[ℝ] G) (J : Box ι) (e : E) :
    vol.postcomp L J e = L (vol J e) := by rfl

/-- Operator-level evaluation of `vol.postcomp L` at a box `J`. -/
theorem postcomp_apply_clm (vol : ι →ᵇᵃ[I₀] E →L[ℝ] F) (L : F →L[ℝ] G) (J : Box ι) :
    vol.postcomp L J = L.comp (vol J) := by rfl

/-- Postcomposing an operator-valued box-additive volume with the identity map is the identity. -/
@[simp]
theorem postcomp_id (vol : ι →ᵇᵃ[I₀] E →L[ℝ] F) :
    vol.postcomp (ContinuousLinearMap.id ℝ F) = vol := by ext J e; simp

/-- Postcomposition of operator-valued box-additive volumes is associative under composition of
continuous `ℝ`-linear maps. -/
theorem postcomp_comp (vol : ι →ᵇᵃ[I₀] E →L[ℝ] F) (L' : G →L[ℝ] H) (L : F →L[ℝ] G) :
    (vol.postcomp L).postcomp L' = vol.postcomp (L'.comp L) := by ext J e; simp

/-- Postcomposing an operator-valued box-additive volume with `0` yields `0`. -/
@[simp]
theorem postcomp_zero (vol : ι →ᵇᵃ[I₀] E →L[ℝ] F) :
    vol.postcomp (0 : F →L[ℝ] G) = 0 := by ext J e; simp

/-- Postcomposing the zero operator-valued box-additive volume with `L` yields `0`. -/
@[simp]
theorem zero_postcomp (L : F →L[ℝ] G) :
    (0 : ι →ᵇᵃ[I₀] E →L[ℝ] F).postcomp L = 0 := by ext J e; simp

/-- Postcomposition of an operator-valued box-additive volume is additive in the linear map. -/
theorem postcomp_add (vol : ι →ᵇᵃ[I₀] E →L[ℝ] F) (L₁ L₂ : F →L[ℝ] G) :
    vol.postcomp (L₁ + L₂) = vol.postcomp L₁ + vol.postcomp L₂ := by ext J e; simp

/-- Postcomposition with a continuous linear map is additive in the operator-valued volume. -/
theorem add_postcomp (vol₁ vol₂ : ι →ᵇᵃ[I₀] E →L[ℝ] F) (L : F →L[ℝ] G) :
    (vol₁ + vol₂).postcomp L = vol₁.postcomp L + vol₂.postcomp L := by ext J e; simp

/-- Compatibility of `BoxAdditiveMap.postcomp` with scalar multiplication volumes `v.toSMul`:
postcomposing `v.toSMul` with `T : E →L[ℝ] F` acts on `e : E` as `v.toSMul J (T e)`. -/
theorem toSMul_postcomp_apply (v : ι →ᵇᵃ[I₀] ℝ) (T : E →L[ℝ] F) (J : Box ι) (e : E) :
    (v.toSMul (E := E)).postcomp T J e = v.toSMul J (T e) := by simp

end Postcomp

end BoxIntegral.BoxAdditiveMap

/-! ### Functoriality of Riemann--Stieltjes box sums and box integrals -/

namespace BoxIntegral

section IntegralSum

variable {ι E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {I : Box ι}

/-- Riemann--Stieltjes box sums preserve subtraction of integrands. -/
@[simp]
theorem integralSum_sub (f g : (ι → ℝ) → E) (vol : ι →ᵇᵃ E →L[ℝ] F) (π : TaggedPrepartition I) :
    integralSum (f - g) vol π = integralSum f vol π - integralSum g vol π := by
  simp only [sub_eq_add_neg, integralSum_add, integralSum_neg]

/-- Continuous `ℝ`-linear postcomposition of an operator-valued volume commutes with
Riemann--Stieltjes box sums on any tagged prepartition. -/
theorem integralSum_postcomp (L : F →L[ℝ] G) (f : (ι → ℝ) → E) (vol : ι →ᵇᵃ E →L[ℝ] F)
    (π : TaggedPrepartition I) :
    integralSum f (vol.postcomp L) π = L (integralSum f vol π) := by
  simp only [integralSum, BoxAdditiveMap.postcomp_apply, map_sum]

/-- Continuous `ℝ`-linear integrand postcomposition commutes with Riemann--Stieltjes box sums
against any scalar box-additive volume `v.toSMul`. -/
theorem integralSum_comp_continuousLinearMap (T : E →L[ℝ] E') (f : (ι → ℝ) → E) (v : ι →ᵇᵃ ℝ)
    (π : TaggedPrepartition I) :
    integralSum (fun x ↦ T (f x)) v.toSMul π = T (integralSum f v.toSMul π) := by
  rw [← integralSum_postcomp]
  exact Finset.sum_congr rfl fun J _ ↦ (BoxAdditiveMap.toSMul_postcomp_apply v T J _).symm

end IntegralSum

section PostcompFun

variable {ι E E' F G : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {I : Box ι} {l : IntegrationParams}

/-- Postcomposing an operator-valued box-additive volume with `L : F →L[ℝ] G` maps an `l`-box
integral `y` to `L y`. -/
theorem HasIntegral.postcomp {f : (ι → ℝ) → E} {vol : ι →ᵇᵃ E →L[ℝ] F} {y : F}
    (h : HasIntegral I l f vol y) (L : F →L[ℝ] G) :
    HasIntegral I l f (vol.postcomp L) (L y) := by
  simpa only [HasIntegral, Function.comp_def, ← integralSum_postcomp] using
    (L.continuous.tendsto y).comp h

/-- Postcomposing an operator-valued box-additive volume with `L : F →L[ℝ] G` preserves
`l`-box integrability. -/
theorem Integrable.postcomp {f : (ι → ℝ) → E} {vol : ι →ᵇᵃ E →L[ℝ] F}
    (h : Integrable I l f vol) (L : F →L[ℝ] G) : Integrable I l f (vol.postcomp L) :=
  let ⟨y, hy⟩ := h; ⟨L y, hy.postcomp L⟩

/-- For an `l`-integrable function `f` with respect to `vol`, continuous `ℝ`-linear postcomposition
of `vol` commutes with `BoxIntegral.integral`. -/
theorem _root_.ContinuousLinearMap.integral_postcomp {f : (ι → ℝ) → E} {vol : ι →ᵇᵃ E →L[ℝ] F}
    (L : F →L[ℝ] G) (hf : Integrable I l f vol) :
    integral I l f (vol.postcomp L) = L (integral I l f vol) :=
  (hf.hasIntegral.postcomp L).integral_eq

/-- Under a continuous `ℝ`-linear equivalence `e : F ≃L[ℝ] G`, `f` has `l`-box integral `e y` with
respect to `vol.postcomp e` if and only if `f` has `l`-box integral `y` with respect to `vol`. -/
theorem _root_.ContinuousLinearEquiv.hasIntegral_postcomp_iff (e : F ≃L[ℝ] G)
    {f : (ι → ℝ) → E} {vol : ι →ᵇᵃ E →L[ℝ] F} {y : F} :
    HasIntegral I l f (vol.postcomp (e : F →L[ℝ] G)) (e y) ↔ HasIntegral I l f vol y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.postcomp (e : F →L[ℝ] G)⟩
  have h' := h.postcomp (e.symm : G →L[ℝ] F)
  have heq : vol.postcomp ((e.symm : G →L[ℝ] F).comp (e : F →L[ℝ] G)) = vol := by ext J x; simp
  rwa [BoxAdditiveMap.postcomp_comp, heq, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h'

/-- Invariance of `BoxIntegral.Integrable` under postcomposing `vol` with `e : F ≃L[ℝ] G`. -/
theorem integrable_postcomp_iff (e : F ≃L[ℝ] G) {f : (ι → ℝ) → E} {vol : ι →ᵇᵃ E →L[ℝ] F} :
    Integrable I l f (vol.postcomp (e : F →L[ℝ] G)) ↔ Integrable I l f vol := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨e.symm z, ?_⟩, fun h ↦ h.postcomp (e : F →L[ℝ] G)⟩
  rw [← e.hasIntegral_postcomp_iff]
  simpa only [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using hz

/-- Unconditional commutation of `BoxIntegral.integral` with operator-volume postcomposition by a
continuous `ℝ`-linear equivalence `e : F ≃L[ℝ] G`. -/
@[simp]
theorem integral_postcomp_equiv (e : F ≃L[ℝ] G) (I : Box ι) (l : IntegrationParams)
    (f : (ι → ℝ) → E) (vol : ι →ᵇᵃ E →L[ℝ] F) :
    integral I l f (vol.postcomp (e : F →L[ℝ] G)) = e (integral I l f vol) := by
  by_cases hf : Integrable I l f vol
  · exact (e : F →L[ℝ] G).integral_postcomp hf
  · have hf' : ¬ Integrable I l f (vol.postcomp (e : F →L[ℝ] G)) := by rwa [integrable_postcomp_iff]
    simp [integral, hf, hf']

/-- Continuous `ℝ`-linear postcomposition of an integrand maps an `l`-box integral `y` with respect
to a scalar box-additive volume `v.toSMul` to `T y`. -/
theorem HasIntegral.map_continuousLinearMap {f : (ι → ℝ) → E} {v : ι →ᵇᵃ ℝ} {y : E}
    (h : HasIntegral I l f v.toSMul y) (T : E →L[ℝ] E') :
    HasIntegral I l (fun x ↦ T (f x)) v.toSMul (T y) := by
  simpa only [HasIntegral, Function.comp_def, ← integralSum_comp_continuousLinearMap] using
    (T.continuous.tendsto y).comp h

/-- Specialization of `HasIntegral.map_continuousLinearMap` to `BoxAdditiveMap.volume`. -/
theorem HasIntegral.map_continuousLinearMap_volume {f : (ι → ℝ) → E} {y : E}
    (h : HasIntegral I l f BoxAdditiveMap.volume y) (T : E →L[ℝ] E') :
    HasIntegral I l (fun x ↦ T (f x)) BoxAdditiveMap.volume (T y) :=
  HasIntegral.map_continuousLinearMap (v := (volume : Measure (ι → ℝ)).toBoxAdditive) h T

/-- Continuous `ℝ`-linear postcomposition of an integrand preserves `l`-box integrability with
respect to a scalar box-additive volume `v.toSMul`. -/
theorem Integrable.map_continuousLinearMap {f : (ι → ℝ) → E} {v : ι →ᵇᵃ ℝ}
    (h : Integrable I l f v.toSMul) (T : E →L[ℝ] E') :
    Integrable I l (fun x ↦ T (f x)) v.toSMul :=
  let ⟨y, hy⟩ := h; ⟨T y, hy.map_continuousLinearMap T⟩

/-- For an `l`-integrable function `f` with respect to `v.toSMul`, continuous `ℝ`-linear
postcomposition commutes with `BoxIntegral.integral`. -/
theorem _root_.ContinuousLinearMap.integral_comp {f : (ι → ℝ) → E} {v : ι →ᵇᵃ ℝ}
    (T : E →L[ℝ] E') (hf : Integrable I l f v.toSMul) :
    integral I l (fun x ↦ T (f x)) v.toSMul = T (integral I l f v.toSMul) :=
  (hf.hasIntegral.map_continuousLinearMap T).integral_eq

/-- Under a continuous `ℝ`-linear equivalence `e : E ≃L[ℝ] E'`, `x ↦ e (f x)` has `l`-box integral
`e y` with respect to `v.toSMul` if and only if `f` has `l`-box integral `y`. -/
theorem _root_.ContinuousLinearEquiv.hasIntegral_comp_iff (e : E ≃L[ℝ] E')
    {f : (ι → ℝ) → E} {v : ι →ᵇᵃ ℝ} {y : E} :
    HasIntegral I l (fun x ↦ e (f x)) v.toSMul (e y) ↔ HasIntegral I l f v.toSMul y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_continuousLinearMap (e : E →L[ℝ] E')⟩
  simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
    h.map_continuousLinearMap (e.symm : E' →L[ℝ] E)

/-- Invariance of `BoxIntegral.Integrable` under integrand postcomposition by `e : E ≃L[ℝ] E'`. -/
theorem integrable_comp_iff (e : E ≃L[ℝ] E') {f : (ι → ℝ) → E} {v : ι →ᵇᵃ ℝ} :
    Integrable I l (fun x ↦ e (f x)) v.toSMul ↔ Integrable I l f v.toSMul := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_continuousLinearMap (e : E →L[ℝ] E')⟩
  simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
    h.map_continuousLinearMap (e.symm : E' →L[ℝ] E)

/-- Unconditional commutation of `BoxIntegral.integral` with integrand postcomposition by a
continuous `ℝ`-linear equivalence `e : E ≃L[ℝ] E'` against `v.toSMul`. -/
theorem integral_comp_equiv (e : E ≃L[ℝ] E') (I : Box ι) (l : IntegrationParams)
    (f : (ι → ℝ) → E) (v : ι →ᵇᵃ ℝ) :
    integral I l (fun x ↦ e (f x)) v.toSMul = e (integral I l f v.toSMul) := by
  by_cases hf : Integrable I l f v.toSMul
  · exact (e : E →L[ℝ] E').integral_comp hf
  · have hf' : ¬ Integrable I l (fun x ↦ e (f x)) v.toSMul := by rwa [integrable_comp_iff]
    simp [integral, hf, hf']

end PostcompFun

end BoxIntegral

/-! ### Functoriality for oriented Henstock--Kurzweil interval integrals -/

namespace TauCeti.BoxIntegral

section OrientedPostcomp

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Continuous `ℝ`-linear maps transport oriented Henstock--Kurzweil interval integrals across
arbitrary endpoint orientations (including `a = b` and `b < a`). -/
theorem HasHenstockIntervalIntegral.map_continuousLinearMap {g : ℝ → E} {a b : ℝ} {y : E}
    (h : HasHenstockIntervalIntegral g a b y) (T : E →L[ℝ] E') :
    HasHenstockIntervalIntegral (fun t ↦ T (g t)) a b (T y) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [hasHenstockIntervalIntegral_iff_of_lt hab] at h ⊢
    exact h.map_continuousLinearMap_volume T
  · rw [hasHenstockIntervalIntegral_same] at h ⊢
    rw [h, map_zero]
  · rw [hasHenstockIntervalIntegral_iff_of_gt hba] at h ⊢
    rw [← map_neg]
    exact h.map_continuousLinearMap_volume T

/-- Continuous `ℝ`-linear maps preserve oriented Henstock--Kurzweil interval integrability. -/
theorem HenstockIntervalIntegrable.map_continuousLinearMap {g : ℝ → E} {a b : ℝ}
    (h : HenstockIntervalIntegrable g a b) (T : E →L[ℝ] E') :
    HenstockIntervalIntegrable (fun t ↦ T (g t)) a b := by
  obtain ⟨y, hy⟩ := henstockIntervalIntegrable_iff.mp h
  exact (hy.map_continuousLinearMap T).henstockIntervalIntegrable

/-- Under a continuous `ℝ`-linear equivalence `e : E ≃L[ℝ] E'`, `t ↦ e (g t)` has oriented
Henstock--Kurzweil interval integral `e y` from `a` to `b` if and only if `g` has oriented
Henstock--Kurzweil interval integral `y` from `a` to `b`. -/
theorem _root_.ContinuousLinearEquiv.hasHenstockIntervalIntegral_comp_iff (e : E ≃L[ℝ] E')
    {g : ℝ → E} {a b : ℝ} {y : E} :
    HasHenstockIntervalIntegral (fun t ↦ e (g t)) a b (e y) ↔
      HasHenstockIntervalIntegral g a b y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_continuousLinearMap (e : E →L[ℝ] E')⟩
  simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
    h.map_continuousLinearMap (e.symm : E' →L[ℝ] E)

/-- Invariance of `HenstockIntervalIntegrable` under integrand postcomposition by `e : E ≃L[ℝ] E'`.
-/
theorem henstockIntervalIntegrable_comp_iff (e : E ≃L[ℝ] E') {g : ℝ → E} {a b : ℝ} :
    HenstockIntervalIntegrable (fun t ↦ e (g t)) a b ↔ HenstockIntervalIntegrable g a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_continuousLinearMap (e : E →L[ℝ] E')⟩
  simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
    h.map_continuousLinearMap (e.symm : E' →L[ℝ] E)

end OrientedPostcomp

end TauCeti.BoxIntegral

/-! ### Binary Cartesian products and sharpness of integrability guards -/

namespace BoxIntegral

section Prod

variable {ι E₁ E₂ : Type*} [Fintype ι]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {I : Box ι} {l : IntegrationParams}

/-- Componentwise characterization of `BoxIntegral.HasIntegral` on a binary Cartesian product
`E₁ × E₂` with respect to a scalar box-additive volume `v.toSMul`. -/
theorem hasIntegral_prod_iff {f₁ : (ι → ℝ) → E₁} {f₂ : (ι → ℝ) → E₂} {v : ι →ᵇᵃ ℝ}
    {y : E₁ × E₂} :
    HasIntegral I l (fun x ↦ (f₁ x, f₂ x)) v.toSMul y ↔
      HasIntegral I l f₁ v.toSMul y.1 ∧ HasIntegral I l f₂ v.toSMul y.2 := by
  refine ⟨fun h ↦ ⟨h.map_continuousLinearMap (ContinuousLinearMap.fst ℝ E₁ E₂),
    h.map_continuousLinearMap (ContinuousLinearMap.snd ℝ E₁ E₂)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hin₁ := h₁.map_continuousLinearMap (ContinuousLinearMap.inl ℝ E₁ E₂)
  have hin₂ := h₂.map_continuousLinearMap (ContinuousLinearMap.inr ℝ E₁ E₂)
  simpa only [Pi.add_def, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using hin₁.add hin₂

/-- Componentwise characterization of `BoxIntegral.Integrable` on `E₁ × E₂` against `v.toSMul`. -/
theorem integrable_prod_iff {f₁ : (ι → ℝ) → E₁} {f₂ : (ι → ℝ) → E₂} {v : ι →ᵇᵃ ℝ} :
    Integrable I l (fun x ↦ (f₁ x, f₂ x)) v.toSMul ↔
      Integrable I l f₁ v.toSMul ∧ Integrable I l f₂ v.toSMul := by
  refine ⟨fun ⟨⟨y₁, y₂⟩, hy⟩ ↦ ?_, fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦
    ⟨(y₁, y₂), hasIntegral_prod_iff.mpr ⟨hy₁, hy₂⟩⟩⟩
  rw [hasIntegral_prod_iff] at hy
  exact ⟨hy.1.integrable, hy.2.integrable⟩

/-- When both `f₁` and `f₂` are `l`-integrable on `I` with respect to `v.toSMul`, the box integral
of `x ↦ (f₁ x, f₂ x)` equals the pair of component box integrals. -/
theorem integral_prod {f₁ : (ι → ℝ) → E₁} {f₂ : (ι → ℝ) → E₂} {v : ι →ᵇᵃ ℝ}
    (hf₁ : Integrable I l f₁ v.toSMul) (hf₂ : Integrable I l f₂ v.toSMul) :
    integral I l (fun x ↦ (f₁ x, f₂ x)) v.toSMul =
      (integral I l f₁ v.toSMul, integral I l f₂ v.toSMul) :=
  (hasIntegral_prod_iff.mpr ⟨hf₁.hasIntegral, hf₂.hasIntegral⟩).integral_eq

end Prod

end BoxIntegral

namespace TauCeti.BoxIntegral

section OrientedProd

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Componentwise characterization of `HasHenstockIntervalIntegral` on `E₁ × E₂`. -/
theorem hasHenstockIntervalIntegral_prod_iff {g₁ : ℝ → E₁} {g₂ : ℝ → E₂} {a b : ℝ}
    {z : E₁ × E₂} :
    HasHenstockIntervalIntegral (fun t ↦ (g₁ t, g₂ t)) a b z ↔
      HasHenstockIntervalIntegral g₁ a b z.1 ∧ HasHenstockIntervalIntegral g₂ a b z.2 := by
  refine ⟨fun h ↦ ⟨h.map_continuousLinearMap (ContinuousLinearMap.fst ℝ E₁ E₂),
    h.map_continuousLinearMap (ContinuousLinearMap.snd ℝ E₁ E₂)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hin₁ := h₁.map_continuousLinearMap (ContinuousLinearMap.inl ℝ E₁ E₂)
  have hin₂ := h₂.map_continuousLinearMap (ContinuousLinearMap.inr ℝ E₁ E₂)
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using hin₁.add hin₂

/-- Componentwise characterization of `HenstockIntervalIntegrable` on `E₁ × E₂`. -/
theorem henstockIntervalIntegrable_prod_iff {g₁ : ℝ → E₁} {g₂ : ℝ → E₂} {a b : ℝ} :
    HenstockIntervalIntegrable (fun t ↦ (g₁ t, g₂ t)) a b ↔
      HenstockIntervalIntegrable g₁ a b ∧ HenstockIntervalIntegrable g₂ a b := by
  constructor
  · intro h
    obtain ⟨⟨z₁, z₂⟩, hz⟩ := henstockIntervalIntegrable_iff.mp h
    rw [hasHenstockIntervalIntegral_prod_iff] at hz
    exact ⟨hz.1.henstockIntervalIntegrable, hz.2.henstockIntervalIntegrable⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨z₁, hz₁⟩ := henstockIntervalIntegrable_iff.mp h₁
    obtain ⟨z₂, hz₂⟩ := henstockIntervalIntegrable_iff.mp h₂
    exact ((hasHenstockIntervalIntegral_prod_iff (z := (z₁, z₂))).mpr
      ⟨hz₁, hz₂⟩).henstockIntervalIntegrable

end OrientedProd

end TauCeti.BoxIntegral

namespace BoxIntegral

section Sharpness

/-- **General sharpness of the `Integrable` guard on `BoxIntegral.integral`.** Given any
integration regime `l : IntegrationParams` and `h : ℝ → ℝ` whose pullback `x ↦ h (x 0)` is not
`l`-integrable on `(0, 1]`, the pair map `f x = (h (x 0), 1)` is not `l`-integrable (so
`snd (integral ... f) = 0`), whereas `snd ∘ f ≡ 1` has `l`-box integral `1 ≠ 0`. -/
theorem integral_comp_snd_ne_of_not_integrable (l : IntegrationParams) {h : ℝ → ℝ}
    (hh : ¬ Integrable (intervalBox 0 1 zero_lt_one) l (fun x ↦ h (x 0)) BoxAdditiveMap.volume) :
    ¬ Integrable (intervalBox 0 1 zero_lt_one) l (fun x ↦ (h (x 0), (1 : ℝ)))
        BoxAdditiveMap.volume ∧
      integral (intervalBox 0 1 zero_lt_one) l
        (fun x ↦ ContinuousLinearMap.snd ℝ ℝ ℝ (h (x 0), (1 : ℝ))) BoxAdditiveMap.volume = 1 ∧
      ContinuousLinearMap.snd ℝ ℝ ℝ
        (integral (intervalBox 0 1 zero_lt_one) l (fun x ↦ (h (x 0), (1 : ℝ)))
          BoxAdditiveMap.volume) = 0 := by
  have hnot : ¬ Integrable (intervalBox 0 1 zero_lt_one) l (fun x ↦ (h (x 0), (1 : ℝ)))
      BoxAdditiveMap.volume := fun hp ↦
    hh ((integrable_prod_iff (v := (volume : Measure (Fin 1 → ℝ)).toBoxAdditive)).mp hp).1
  exact ⟨hnot, by simp [BoxAdditiveMap.volume_apply], by simp [integral, hnot]⟩

private lemma continuousOn_deriv_oscillatoryPrimitive_Ioc :
    ContinuousOn (deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive) (Ioc 0 1) := by
  have heq : EqOn (fun t : ℝ ↦ 2 * t * Real.sin ((t ^ 2)⁻¹) - 2 * t⁻¹ * Real.cos ((t ^ 2)⁻¹))
      (deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive) (Ioc 0 1) :=
    fun t _ ↦ (TauCeti.BoxIntegral.Examples.hasDerivAt_oscillatoryPrimitive t).deriv.symm
  refine ContinuousOn.congr ?_ heq.symm
  intro t ht
  have ht0 : t ≠ 0 := ht.1.ne'
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  fun_prop (disch := assumption)

private lemma not_integrable_abs_deriv_oscillatoryPrimitive (l : IntegrationParams) :
    ¬ Integrable (intervalBox 0 1 zero_lt_one) l
        (fun x ↦ |deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 0)|)
        BoxAdditiveMap.volume := by
  intro hint
  let I₁ : Box (Fin 1) := intervalBox 0 1 zero_lt_one
  obtain ⟨Y, hY⟩ := hint.mono (bot_le : (⊥ : IntegrationParams) ≤ l)
  let g : (Fin 1 → ℝ) → ℝ :=
    fun x ↦ deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive (x 0)
  have hg_cont : ContinuousOn g I₁ :=
    continuousOn_deriv_oscillatoryPrimitive_Ioc.comp (continuous_apply 0).continuousOn
      fun _ hx ↦ mem_intervalBox.mp hx
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (I₁ : Set (Fin 1 → ℝ))) :=
    hg_cont.aestronglyMeasurable I₁.measurableSet_coe
  have hfin : IsFiniteMeasure (volume.restrict (I₁ : Set (Fin 1 → ℝ))) :=
    ⟨by simpa using I₁.measure_coe_lt_top volume⟩
  have hfN_int (N : ℕ) : IntegrableOn (fun x ↦ min |g x| (N : ℝ)) I₁ volume := by
    have hcontN : ContinuousOn (fun x ↦ min |g x| (N : ℝ)) I₁ :=
      ContinuousOn.inf (continuous_abs.comp_continuousOn hg_cont) continuousOn_const
    refine Integrable.of_bound (hcontN.aestronglyMeasurable I₁.measurableSet_coe) (N : ℝ)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg N))]
    exact min_le_right _ _
  have hle_Y (N : ℕ) : ∫ x in (I₁ : Set (Fin 1 → ℝ)), min |g x| (N : ℝ) ≤ Y := by
    have hboxN : HasIntegral I₁ ⊥ (fun x ↦ min |g x| (N : ℝ)) BoxAdditiveMap.volume
        (∫ x in (I₁ : Set (Fin 1 → ℝ)), min |g x| (N : ℝ)) :=
      (hfN_int N).hasBoxIntegral ⊥ rfl
    have hnn : 0 ≤ Y - ∫ x in (I₁ : Set (Fin 1 → ℝ)), min |g x| (N : ℝ) :=
      ge_of_tendsto' (hY.sub hboxN) fun π ↦ Finset.sum_nonneg fun J _ ↦
        mul_nonneg measureReal_nonneg (sub_nonneg.mpr (min_le_left _ _))
    linarith
  have hlint_N (N : ℕ) :
      ∫⁻ x in (I₁ : Set (Fin 1 → ℝ)), ENNReal.ofReal (min |g x| (N : ℝ)) ≤
        ENNReal.ofReal Y := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfN_int N)
      (Eventually.of_forall fun x ↦ le_min (abs_nonneg _) (Nat.cast_nonneg N))]
    exact ENNReal.ofReal_le_ofReal (hle_Y N)
  have hmono : Monotone (fun N : ℕ ↦ fun x ↦ ENNReal.ofReal (min |g x| (N : ℝ))) :=
    fun _ _ hmn _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
  have haemeas (N : ℕ) :
      AEMeasurable (fun x ↦ ENNReal.ofReal (min |g x| (N : ℝ)))
        (volume.restrict (I₁ : Set (Fin 1 → ℝ))) :=
    (hfN_int N).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlint : ∫⁻ x in (I₁ : Set (Fin 1 → ℝ)), ‖g x‖ₑ ≤ ENNReal.ofReal Y := by
    calc
      ∫⁻ x in (I₁ : Set (Fin 1 → ℝ)), ‖g x‖ₑ
        ≤ ∫⁻ x in (I₁ : Set (Fin 1 → ℝ)),
            ⨆ N : ℕ, ENNReal.ofReal (min |g x| (N : ℝ)) := by
          refine lintegral_mono fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs]
          simpa only [min_eq_left (Nat.le_ceil |g x|)] using
            le_iSup (fun N : ℕ ↦ ENNReal.ofReal (min |g x| (N : ℝ))) ⌈|g x|⌉₊
      _ = ⨆ N : ℕ, ∫⁻ x in (I₁ : Set (Fin 1 → ℝ)), ENNReal.ofReal (min |g x| (N : ℝ)) :=
          lintegral_iSup' haemeas (Eventually.of_forall fun x m n hmn ↦ hmono hmn x)
      _ ≤ ENNReal.ofReal Y := iSup_le hlint_N
  have hg_intOn : IntegrableOn g I₁ volume :=
    ⟨hg_aesm, hlint.trans_lt ENNReal.ofReal_lt_top⟩
  exact TauCeti.BoxIntegral.Examples.not_intervalIntegrable_deriv_oscillatoryPrimitive
    ((integrableOn_intervalBox_iff zero_lt_one).mp hg_intOn)

/-- **Unconditional non-vacuity of the `Integrable` guard on `ContinuousLinearMap.integral_comp`.**
For every integration regime `l : IntegrationParams` (including `GP`, `Henstock`, `McShane`, and
`Riemann`), there exist `f : (Fin 1 → ℝ) → ℝ × ℝ` and `L : ℝ × ℝ →L[ℝ] ℝ` on `(0, 1]` such that
`f` is not `l`-integrable, `L ∘ f` is `l`-integrable with integral `1`, and
`L (integral ... f) = 0 ≠ 1`. -/
theorem exists_continuousLinearMap_integral_comp_ne (l : IntegrationParams) :
    ∃ (f : (Fin 1 → ℝ) → ℝ × ℝ) (L : ℝ × ℝ →L[ℝ] ℝ),
      ¬ Integrable (intervalBox 0 1 zero_lt_one) l f BoxAdditiveMap.volume ∧
      Integrable (intervalBox 0 1 zero_lt_one) l (fun x ↦ L (f x)) BoxAdditiveMap.volume ∧
      integral (intervalBox 0 1 zero_lt_one) l (fun x ↦ L (f x)) BoxAdditiveMap.volume = 1 ∧
      L (integral (intervalBox 0 1 zero_lt_one) l f BoxAdditiveMap.volume) = 0 ∧
      integral (intervalBox 0 1 zero_lt_one) l (fun x ↦ L (f x)) BoxAdditiveMap.volume ≠
        L (integral (intervalBox 0 1 zero_lt_one) l f BoxAdditiveMap.volume) := by
  let h : ℝ → ℝ := fun t ↦ |deriv TauCeti.BoxIntegral.Examples.oscillatoryPrimitive t|
  obtain ⟨hnot, hint_snd, hsnd_int⟩ :=
    integral_comp_snd_ne_of_not_integrable (h := h) l
      (not_integrable_abs_deriv_oscillatoryPrimitive l)
  refine ⟨fun x ↦ (h (x 0), (1 : ℝ)), ContinuousLinearMap.snd ℝ ℝ ℝ, hnot,
    integrable_const (1 : ℝ), hint_snd, hsnd_int, ?_⟩
  dsimp only
  rw [hint_snd, hsnd_int]
  exact one_ne_zero

end Sharpness

/-! ### Norm estimates and uniform convergence across all integration regimes -/

section NormBounds

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Box ι}

/-- Norm bound for a Riemann--Stieltjes box sum over a tagged prepartition `π` with respect to a
nonnegative scalar box-additive volume `v`: if `‖f x‖ ≤ C` on `Box.Icc I`, then
`‖integralSum f v.toSMul π‖ ≤ (∑ J ∈ π.boxes, v J) * C`. -/
theorem norm_integralSum_le_of_le_const {f : (ι → ℝ) → E} {v : ι →ᵇᵃ ℝ} {C : ℝ}
    (hv : ∀ J, 0 ≤ v J) (hC : ∀ x ∈ Box.Icc I, ‖f x‖ ≤ C) (π : TaggedPrepartition I) :
    ‖integralSum f v.toSMul π‖ ≤ (∑ J ∈ π.boxes, v J) * C := by
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le π.boxes fun J _ ↦ ?_
  rw [BoxAdditiveMap.toSMul_apply, norm_smul, Real.norm_of_nonneg (hv J)]
  exact mul_le_mul_of_nonneg_left (hC (π.tag J) (π.tag_mem_Icc J)) (hv J)

/-- When `π` is a tagged partition of `I` and `v` is a nonnegative scalar box-additive volume,
`‖integralSum f v.toSMul π‖ ≤ v I * C` whenever `‖f x‖ ≤ C` on `Box.Icc I`. -/
theorem norm_integralSum_le_of_le_const_of_isPartition {f : (ι → ℝ) → E} {v : ι →ᵇᵃ ℝ} {C : ℝ}
    {π : TaggedPrepartition I} (hv : ∀ J, 0 ≤ v J) (hC : ∀ x ∈ Box.Icc I, ‖f x‖ ≤ C)
    (hπ : π.IsPartition) :
    ‖integralSum f v.toSMul π‖ ≤ v I * C := by
  simpa only [v.sum_partition_boxes le_top hπ] using norm_integralSum_le_of_le_const hv hC π

/-- If `f` has `l`-box integral `y` on `I` with respect to a nonnegative scalar box-additive volume
`v` and `‖f x‖ ≤ C` on `Box.Icc I`, then `‖y‖ ≤ v I * C`. -/
theorem HasIntegral.norm_le_of_le_const [Fintype ι] {l : IntegrationParams} {f : (ι → ℝ) → E}
    {v : ι →ᵇᵃ ℝ} {y : E} {C : ℝ} (h : HasIntegral I l f v.toSMul y) (hv : ∀ J, 0 ≤ v J)
    (hC : ∀ x ∈ Box.Icc I, ‖f x‖ ≤ C) : ‖y‖ ≤ v I * C :=
  le_of_tendsto h.norm <|
    (l.eventually_isPartition I).mono fun _ hπ ↦
      norm_integralSum_le_of_le_const_of_isPartition hv hC hπ

end NormBounds

section UniformConvergence

variable {ι E α : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Box ι} {l : IntegrationParams} {v : ι →ᵇᵃ ℝ} {ℱ : Filter α}

/-- If `F` converges uniformly to `f` on `Box.Icc I` along a proper filter `ℱ`, eventually `F a`
has `l`-box integral `y a` with respect to a nonnegative scalar volume `v`, and `y` tends to `y₀`
along `ℱ`, then `f` has `l`-box integral `y₀` on `I` (without requiring completeness of `E`). -/
theorem HasIntegral.of_tendstoUniformlyOn [NeBot ℱ] {F : α → (ι → ℝ) → E} {f : (ι → ℝ) → E}
    {y : α → E} {y₀ : E} (hv : ∀ J, 0 ≤ v J) (hF : TendstoUniformlyOn F f ℱ (Box.Icc I))
    (hint : ∀ᶠ a in ℱ, HasIntegral I l (F a) v.toSMul (y a)) (hy : Tendsto y ℱ (𝓝 y₀)) :
    HasIntegral I l f v.toSMul y₀ := by
  refine HasIntegral.of_mul (v I + 2) fun δ hδ ↦ ?_
  have hFδ : ∀ᶠ a in ℱ, ∀ x ∈ Box.Icc I, ‖(f - F a) x‖ ≤ δ :=
    (Metric.tendstoUniformlyOn_iff.mp hF δ hδ).mono fun a ha x hx ↦
      (dist_eq_norm (f x) (F a x)) ▸ (ha x hx).le
  have hyδ : ∀ᶠ a in ℱ, dist (y a) y₀ ≤ δ :=
    (Metric.tendsto_nhds.mp hy δ hδ).mono fun _ ha ↦ ha.le
  obtain ⟨a, ⟨ha_int, ha_unif⟩, ha_y⟩ := ((hint.and hFδ).and hyδ).exists
  obtain ⟨r, hr, Hr⟩ := hasIntegral_iff.mp ha_int δ hδ
  refine ⟨r, hr, fun c π hπ hπp ↦ ?_⟩
  have hsum_diff : dist (integralSum f v.toSMul π) (integralSum (F a) v.toSMul π) ≤ v I * δ := by
    rw [dist_eq_norm, ← integralSum_sub]
    exact norm_integralSum_le_of_le_const_of_isPartition hv ha_unif hπp
  calc
    dist (integralSum f v.toSMul π) y₀
      ≤ dist (integralSum f v.toSMul π) (integralSum (F a) v.toSMul π) +
          dist (integralSum (F a) v.toSMul π) (y a) + dist (y a) y₀ :=
        dist_triangle4 _ _ _ _
    _ ≤ v I * δ + δ + δ := add_le_add_three hsum_diff (Hr c π hπ hπp) ha_y
    _ = (v I + 2) * δ := by ring

variable [CompleteSpace E]

/-- **Uniform convergence theorem for general box integrals.** In a complete real normed space `E`,
if `F` converges uniformly to `f` on `Box.Icc I` along a proper filter `ℱ` and eventually `F a` has
`l`-box integral `y a` on `I` with respect to a nonnegative scalar box-additive volume `v`, then
there exists a unique `y₀ : E` such that `y` tends to `y₀` along `ℱ` and `f` has `l`-box integral
`y₀` on `I`. -/
theorem hasIntegral_of_tendstoUniformlyOn [NeBot ℱ] {F : α → (ι → ℝ) → E} {f : (ι → ℝ) → E}
    {y : α → E} (hv : ∀ J, 0 ≤ v J) (hF : TendstoUniformlyOn F f ℱ (Box.Icc I))
    (hint : ∀ᶠ a in ℱ, HasIntegral I l (F a) v.toSMul (y a)) :
    ∃! y₀ : E, Tendsto y ℱ (𝓝 y₀) ∧ HasIntegral I l f v.toSMul y₀ := by
  have hcauchy : Cauchy (ℱ.map y) := by
    rw [cauchy_map_iff']
    refine Metric.uniformity_basis_dist_le.tendsto_right_iff.mpr fun ε hε ↦ ?_
    obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt hε (2 * v I)
    have hU : {a : α | HasIntegral I l (F a) v.toSMul (y a) ∧
        ∀ x ∈ Box.Icc I, ‖f x - F a x‖ ≤ η} ∈ ℱ :=
      hint.and <| (Metric.tendstoUniformlyOn_iff.mp hF η hη).mono fun a ha x hx ↦
        (dist_eq_norm (f x) (F a x)) ▸ (ha x hx).le
    refine Filter.mem_of_superset (Filter.prod_mem_prod hU hU) ?_
    rintro ⟨a, b⟩ ⟨⟨ha_int, ha_u⟩, ⟨hb_int, hb_u⟩⟩
    have hdiff : ∀ x ∈ Box.Icc I, ‖(F a - F b) x‖ ≤ 2 * η := fun x hx ↦
      calc
        ‖F a x - F b x‖ = ‖(f x - F b x) - (f x - F a x)‖ := by abel_nf
        _ ≤ ‖f x - F b x‖ + ‖f x - F a x‖ := norm_sub_le _ _
        _ ≤ η + η := add_le_add (hb_u x hx) (ha_u x hx)
        _ = 2 * η := by ring
    have hy_diff : ‖y a - y b‖ ≤ v I * (2 * η) :=
      (ha_int.sub hb_int).norm_le_of_le_const hv hdiff
    change dist (y a) (y b) ≤ ε
    rw [dist_eq_norm]
    linarith
  obtain ⟨y₀, hy₀⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  exact ⟨y₀, ⟨hy₀, HasIntegral.of_tendstoUniformlyOn hv hF hint hy₀⟩,
    fun _ ⟨hy₁, _⟩ ↦ tendsto_nhds_unique hy₁ hy₀⟩

/-- Uniform limit of eventually `l`-integrable functions on `Box.Icc I` in a complete space `E` is
`l`-integrable with respect to any nonnegative scalar box-additive volume `v`. -/
theorem integrable_of_tendstoUniformlyOn [NeBot ℱ] {F : α → (ι → ℝ) → E} {f : (ι → ℝ) → E}
    (hv : ∀ J, 0 ≤ v J) (hF : TendstoUniformlyOn F f ℱ (Box.Icc I))
    (hint : ∀ᶠ a in ℱ, Integrable I l (F a) v.toSMul) :
    Integrable I l f v.toSMul := by
  have hhas : ∀ᶠ a in ℱ, HasIntegral I l (F a) v.toSMul (integral I l (F a) v.toSMul) :=
    hint.mono fun _ ha ↦ ha.hasIntegral
  obtain ⟨y₀, ⟨_, hf₀⟩, _⟩ := hasIntegral_of_tendstoUniformlyOn hv hF hhas
  exact ⟨y₀, hf₀⟩

/-- Under uniform convergence on `Box.Icc I` and eventual `l`-integrability in a complete space
`E`, `BoxIntegral.integral` commutes with the limit along `ℱ`. -/
theorem tendsto_integral_of_tendstoUniformlyOn {F : α → (ι → ℝ) → E} {f : (ι → ℝ) → E}
    (hv : ∀ J, 0 ≤ v J) (hF : TendstoUniformlyOn F f ℱ (Box.Icc I))
    (hint : ∀ᶠ a in ℱ, Integrable I l (F a) v.toSMul) :
    Tendsto (fun a ↦ integral I l (F a) v.toSMul) ℱ (𝓝 (integral I l f v.toSMul)) := by
  rcases eq_or_neBot ℱ with rfl | hℱ
  · exact tendsto_bot
  · have hhas : ∀ᶠ a in ℱ, HasIntegral I l (F a) v.toSMul (integral I l (F a) v.toSMul) :=
      hint.mono fun _ ha ↦ ha.hasIntegral
    obtain ⟨y₀, ⟨hy₀, hf₀⟩, _⟩ := hasIntegral_of_tendstoUniformlyOn hv hF hhas
    rwa [hf₀.integral_eq]

end UniformConvergence

end BoxIntegral

/-! ### Uniform convergence for oriented Henstock--Kurzweil interval integrals -/

namespace TauCeti.BoxIntegral

section OrientedUniformConvergence

variable {E α : Type*} [NormedAddCommGroup E] {ℱ : Filter α}

private lemma tendstoUniformlyOn_intervalBox_of_uIcc {G : α → ℝ → E} {g : ℝ → E} {a b c d : ℝ}
    (hcd : c < d) (hsub : Icc c d ⊆ uIcc a b) (hG : TendstoUniformlyOn G g ℱ (uIcc a b)) :
    TendstoUniformlyOn (fun i (x : Fin 1 → ℝ) ↦ G i (x 0)) (fun x ↦ g (x 0)) ℱ
      (BoxIntegral.Box.Icc (intervalBox c d hcd)) := by
  rw [Metric.tendstoUniformlyOn_iff] at hG ⊢
  exact fun ε hε ↦ (hG ε hε).mono fun _ hi x hx ↦ hi (x 0) (hsub (mem_Icc_intervalBox.mp hx))

variable [NormedSpace ℝ E]

/-- If `G` converges uniformly to `g` on `uIcc a b` along a proper filter `ℱ`, eventually `G i`
has oriented Henstock--Kurzweil interval integral `z i` from `a` to `b`, and `z` tends to `z₀`
along `ℱ`, then `g` has oriented Henstock--Kurzweil interval integral `z₀` from `a` to `b`
(without requiring completeness of `E`). -/
theorem HasHenstockIntervalIntegral.of_tendstoUniformlyOn [NeBot ℱ] {G : α → ℝ → E} {g : ℝ → E}
    {z : α → E} {z₀ : E} {a b : ℝ} (hG : TendstoUniformlyOn G g ℱ (uIcc a b))
    (hint : ∀ᶠ i in ℱ, HasHenstockIntervalIntegral (G i) a b (z i)) (hz : Tendsto z ℱ (𝓝 z₀)) :
    HasHenstockIntervalIntegral g a b z₀ := by
  have hv : ∀ J, 0 ≤ (volume : Measure (Fin 1 → ℝ)).toBoxAdditive J := fun _ ↦ measureReal_nonneg
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [hasHenstockIntervalIntegral_iff_of_lt hab]
    have hsub : Icc a b ⊆ uIcc a b := by rw [uIcc_of_le hab.le]
    have hint' : ∀ᶠ i in ℱ, BoxIntegral.HasIntegral (intervalBox a b hab)
        BoxIntegral.IntegrationParams.Henstock (fun x ↦ G i (x 0))
        BoxIntegral.BoxAdditiveMap.volume (z i) :=
      hint.mono fun _ hi ↦ (hasHenstockIntervalIntegral_iff_of_lt hab).mp hi
    exact BoxIntegral.HasIntegral.of_tendstoUniformlyOn hv
      (tendstoUniformlyOn_intervalBox_of_uIcc hab hsub hG) hint' hz
  · have hz0 : Tendsto z ℱ (𝓝 0) :=
      tendsto_const_nhds.congr' <|
        hint.mono fun _ hi ↦ (hasHenstockIntervalIntegral_same.mp hi).symm
    rw [hasHenstockIntervalIntegral_same]
    exact tendsto_nhds_unique hz hz0
  · rw [hasHenstockIntervalIntegral_iff_of_gt hba]
    have hsub : Icc b a ⊆ uIcc a b := by rw [uIcc_of_ge hba.le]
    have hint' : ∀ᶠ i in ℱ, BoxIntegral.HasIntegral (intervalBox b a hba)
        BoxIntegral.IntegrationParams.Henstock (fun x ↦ G i (x 0))
        BoxIntegral.BoxAdditiveMap.volume (-z i) :=
      hint.mono fun _ hi ↦ (hasHenstockIntervalIntegral_iff_of_gt hba).mp hi
    exact BoxIntegral.HasIntegral.of_tendstoUniformlyOn hv
      (tendstoUniformlyOn_intervalBox_of_uIcc hba hsub hG) hint' hz.neg

variable [CompleteSpace E]

/-- **Uniform convergence theorem for oriented Henstock--Kurzweil interval integrals.** In a
complete real normed space `E`, if `G` converges uniformly to `g` on `uIcc a b` along a proper
filter `ℱ` and eventually `G i` has oriented Henstock--Kurzweil integral `z i` from `a` to `b`,
then there exists a unique `z₀ : E` such that `z` tends to `z₀` along `ℱ` and `g` has oriented
Henstock--Kurzweil integral `z₀` from `a` to `b`. -/
theorem hasHenstockIntervalIntegral_of_tendstoUniformlyOn [NeBot ℱ] {G : α → ℝ → E} {g : ℝ → E}
    {z : α → E} {a b : ℝ} (hG : TendstoUniformlyOn G g ℱ (uIcc a b))
    (hint : ∀ᶠ i in ℱ, HasHenstockIntervalIntegral (G i) a b (z i)) :
    ∃! z₀ : E, Tendsto z ℱ (𝓝 z₀) ∧ HasHenstockIntervalIntegral g a b z₀ := by
  have hv : ∀ J, 0 ≤ (volume : Measure (Fin 1 → ℝ)).toBoxAdditive J := fun _ ↦ measureReal_nonneg
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hsub : Icc a b ⊆ uIcc a b := by rw [uIcc_of_le hab.le]
    have hint' : ∀ᶠ i in ℱ, BoxIntegral.HasIntegral (intervalBox a b hab)
        BoxIntegral.IntegrationParams.Henstock (fun x ↦ G i (x 0))
        BoxIntegral.BoxAdditiveMap.volume (z i) :=
      hint.mono fun _ hi ↦ (hasHenstockIntervalIntegral_iff_of_lt hab).mp hi
    obtain ⟨z₀, ⟨hz₀, hg₀⟩, huniq⟩ := BoxIntegral.hasIntegral_of_tendstoUniformlyOn hv
      (tendstoUniformlyOn_intervalBox_of_uIcc hab hsub hG) hint'
    exact ⟨z₀, ⟨hz₀, (hasHenstockIntervalIntegral_iff_of_lt hab).mpr hg₀⟩,
      fun z₁ ⟨hz₁, hg₁⟩ ↦ huniq z₁ ⟨hz₁, (hasHenstockIntervalIntegral_iff_of_lt hab).mp hg₁⟩⟩
  · have hz0 : Tendsto z ℱ (𝓝 0) :=
      tendsto_const_nhds.congr' <|
        hint.mono fun _ hi ↦ (hasHenstockIntervalIntegral_same.mp hi).symm
    exact ⟨0, ⟨hz0, hasHenstockIntervalIntegral_refl g a⟩,
      fun _ ⟨hz₁, _⟩ ↦ tendsto_nhds_unique hz₁ hz0⟩
  · have hsub : Icc b a ⊆ uIcc a b := by rw [uIcc_of_ge hba.le]
    have hint' : ∀ᶠ i in ℱ, BoxIntegral.HasIntegral (intervalBox b a hba)
        BoxIntegral.IntegrationParams.Henstock (fun x ↦ G i (x 0))
        BoxIntegral.BoxAdditiveMap.volume (-z i) :=
      hint.mono fun _ hi ↦ (hasHenstockIntervalIntegral_iff_of_gt hba).mp hi
    obtain ⟨w₀, ⟨hw₀, hg₀⟩, _⟩ := BoxIntegral.hasIntegral_of_tendstoUniformlyOn hv
      (tendstoUniformlyOn_intervalBox_of_uIcc hba hsub hG) hint'
    have hz_neg : Tendsto z ℱ (𝓝 (-w₀)) := by simpa only [neg_neg] using hw₀.neg
    refine ⟨-w₀, ⟨hz_neg, ?_⟩, fun _ ⟨hz₁, _⟩ ↦ tendsto_nhds_unique hz₁ hz_neg⟩
    rw [hasHenstockIntervalIntegral_iff_of_gt hba, neg_neg]
    exact hg₀

/-- Uniform limit of eventually oriented-Henstock-integrable functions on `uIcc a b` in a complete
space `E` is oriented-Henstock-integrable from `a` to `b`. -/
theorem henstockIntervalIntegrable_of_tendstoUniformlyOn [NeBot ℱ] {G : α → ℝ → E} {g : ℝ → E}
    {a b : ℝ} (hG : TendstoUniformlyOn G g ℱ (uIcc a b))
    (hint : ∀ᶠ i in ℱ, HenstockIntervalIntegrable (G i) a b) :
    HenstockIntervalIntegrable g a b := by
  classical
  let z (i : α) : E :=
    if h : HenstockIntervalIntegrable (G i) a b then
      (henstockIntervalIntegrable_iff.mp h).choose
    else 0
  have hz : ∀ᶠ i in ℱ, HasHenstockIntervalIntegral (G i) a b (z i) := by
    refine hint.mono fun i hi ↦ ?_
    dsimp only [z]
    rw [dite_eq_left hi]
    exact (henstockIntervalIntegrable_iff.mp hi).choose_spec
  obtain ⟨z₀, ⟨_, hg₀⟩, _⟩ := hasHenstockIntervalIntegral_of_tendstoUniformlyOn hG hz
  exact hg₀.henstockIntervalIntegrable

end OrientedUniformConvergence

end TauCeti.BoxIntegral
