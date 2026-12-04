module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Lebesgue
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Symmetry
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ToLp

/-!
# Functoriality, Diagonal Identification, and Products for the Complex Method

This module develops structural functoriality for Calderón's complex interpolation space
`[X₀, X₁]_θ` (`TauCeti.CompatibleCouple.ComplexMethodSpace`):

1. **Equivalence and isometry functoriality**: continuous linear equivalences (respectively,
   linear isometry equivalences) between endpoints of two compatible couples that agree on the
   intersections in both directions induce a continuous linear equivalence (respectively, linear
   isometry equivalence) between the complex interpolation spaces, together with convenience
   constructors when the endpoint equivalences are intertwined by an injective ambient map.
2. **Self-couple isometric identification**: for `θ ∈ [0, 1]`, the diagonal couple `(X, X)`
   identifies `[X, X]_θ` isometrically with `X`.
3. **Finite products / direct sums**: the product `C.prod D` of two compatible couples has sum
   space continuously linearly equivalent to `C.SumSpace × D.SumSpace` and complex interpolation
   space isometrically isomorphic to `C.ComplexMethodSpace θ × D.ComplexMethodSpace θ` for
   `θ ∈ [0, 1]`, yielding `[X₀ × Y, X₁ × Y]_θ ≃ₗᵢ[ℂ] [X₀, X₁]_θ × Y` for a constant factor `Y`.

## Main declarations

- `TauCeti.CompatibleCouple.embed₀_apply_interFst_eq_of_ambient`,
  `TauCeti.CompatibleCouple.embed₀_symm_interFst_eq_of_ambient`
- `TauCeti.CompatibleCouple.ComplexMethodSpace.congrEquiv`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_congrEquiv_le`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.opNorm_congrEquiv_le`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.congrIsometry`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.congrEquivOfAmbient`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.congrIsometryOfAmbient`
- `TauCeti.CompatibleCouple.ComplexMethodSpace.reflIsometry`
- `TauCeti.CompatibleCouple.prod`, `TauCeti.CompatibleCouple.prodSumEquiv`
- `TauCeti.CompatibleCouple.ComplexMethodSpace.prodIsometry`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.prodReflIsometry`
- `TauCeti.CompatibleCouple.ComplexMethodSpace.prodReflComplexHalfIsometry`,
  `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_prodReflComplexHalfIsometry_symm_one_two`
-/

public noncomputable section

open Complex Filter Set Topology
open scoped ZeroAtInfty

namespace TauCeti.CompatibleCouple

/-! ### 1. Ambient-Intertwined Compatibility Helpers -/

section AmbientCompat

variable {𝕜 X₀ X₁ V Y₀ Y₁ W : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {D : CompatibleCouple 𝕜 Y₀ Y₁ W}

/-- Endpoint maps intertwined with the ambient embeddings by a common ambient map `j : V → W`
automatically agree on the intersection `C.inter`. -/
theorem embed₀_apply_interFst_eq_of_ambient {T₀ : X₀ → Y₀} {T₁ : X₁ → Y₁} (j : V → W)
    (h₀ : ∀ x, D.embed₀ (T₀ x) = j (C.embed₀ x)) (h₁ : ∀ x, D.embed₁ (T₁ x) = j (C.embed₁ x))
    (x : C.inter) : D.embed₀ (T₀ (C.interFst x)) = D.embed₁ (T₁ (C.interSnd x)) := by
  rw [h₀, h₁, C.embed₀_interFst x]

/-- Inverses of endpoint continuous linear equivalences intertwined by an injective ambient map
`j : V → W` automatically agree on `D.inter`. -/
theorem embed₀_symm_interFst_eq_of_ambient (e₀ : X₀ ≃L[𝕜] Y₀) (e₁ : X₁ ≃L[𝕜] Y₁)
    (j : V → W) (hj : Function.Injective j)
    (h₀ : ∀ x, D.embed₀ (e₀ x) = j (C.embed₀ x)) (h₁ : ∀ x, D.embed₁ (e₁ x) = j (C.embed₁ x))
    (y : D.inter) :
    C.embed₀ (e₀.symm (D.interFst y)) = C.embed₁ (e₁.symm (D.interSnd y)) := by
  apply hj
  rw [← h₀, ← h₁, e₀.apply_symm_apply, e₁.apply_symm_apply, D.embed₀_interFst y]

end AmbientCompat

/-! ### 2. Equivalence and Isometry Functoriality of `ComplexMethodSpace` -/

namespace ComplexMethodSpace

section Congr

variable {X₀ X₁ V Y₀ Y₁ W : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  {C : CompatibleCouple ℂ X₀ X₁ V} {D : CompatibleCouple ℂ Y₀ Y₁ W}

private theorem map_congr {θ : ℝ} {T₀ T₀' : X₀ →L[ℂ] Y₀} {T₁ T₁' : X₁ →L[ℂ] Y₁}
    (h₀ : T₀ = T₀') (h₁ : T₁ = T₁')
    (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))
    (h' : ∀ x : C.inter, D.fstToSum (T₀' (C.interFst x)) = D.sndToSum (T₁' (C.interSnd x))) :
    map (C := C) (D := D) θ T₀ T₁ h = map (C := C) (D := D) θ T₀' T₁' h' := by
  subst h₀; subst h₁; rfl

private theorem map_comp_eq_id {θ : ℝ}
    (T₀ : X₀ →L[ℂ] Y₀) (T₁ : X₁ →L[ℂ] Y₁) (S₀ : Y₀ →L[ℂ] X₀) (S₁ : Y₁ →L[ℂ] X₁)
    (hT : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))
    (hS : ∀ y : D.inter, C.fstToSum (S₀ (D.interFst y)) = C.sndToSum (S₁ (D.interSnd y)))
    (h₀ : S₀.comp T₀ = ContinuousLinearMap.id ℂ X₀)
    (h₁ : S₁.comp T₁ = ContinuousLinearMap.id ℂ X₁) :
    (map (C := D) (D := C) θ S₀ S₁ hS).comp (map (C := C) (D := D) θ T₀ T₁ hT) =
      ContinuousLinearMap.id ℂ (C.ComplexMethodSpace θ) := by
  have hcomp : ∀ x : C.inter,
      C.fstToSum ((S₀.comp T₀) (C.interFst x)) = C.sndToSum ((S₁.comp T₁) (C.interSnd x)) :=
    fun x ↦ by rw [h₀, h₁]; exact C.fstToSum_interFst x
  have hid : ∀ x : C.inter,
      C.fstToSum (ContinuousLinearMap.id ℂ X₀ (C.interFst x)) =
        C.sndToSum (ContinuousLinearMap.id ℂ X₁ (C.interSnd x)) :=
    fun x ↦ C.fstToSum_interFst x
  rw [← map_comp T₀ T₁ hT S₀ S₁ hS hcomp]
  exact (map_congr h₀ h₁ hcomp hid).trans (map_id hid)

section Equiv

variable (θ : ℝ) (e₀ : X₀ ≃L[ℂ] Y₀) (e₁ : X₁ ≃L[ℂ] Y₁)
  (h_fwd : ∀ x : C.inter, D.embed₀ (e₀ (C.interFst x)) = D.embed₁ (e₁ (C.interSnd x)))
  (h_bwd : ∀ y : D.inter,
    C.embed₀ (e₀.symm (D.interFst y)) = C.embed₁ (e₁.symm (D.interSnd y)))

/-- Continuous linear equivalences `e₀ : X₀ ≃L[ℂ] Y₀` and `e₁ : X₁ ≃L[ℂ] Y₁` agreeing on the
intersections in both directions induce a continuous linear equivalence
`C.ComplexMethodSpace θ ≃L[ℂ] D.ComplexMethodSpace θ`. -/
def congrEquiv : C.ComplexMethodSpace θ ≃L[ℂ] D.ComplexMethodSpace θ :=
  let h_fwd' : ∀ x : C.inter,
      D.fstToSum (e₀.toContinuousLinearMap (C.interFst x)) =
        D.sndToSum (e₁.toContinuousLinearMap (C.interSnd x)) :=
    fun x ↦ D.sumSpace_ext (by simpa using h_fwd x)
  let h_bwd' : ∀ y : D.inter,
      C.fstToSum (e₀.symm.toContinuousLinearMap (D.interFst y)) =
        C.sndToSum (e₁.symm.toContinuousLinearMap (D.interSnd y)) :=
    fun y ↦ C.sumSpace_ext (by simpa using h_bwd y)
  let fwd := map (C := C) (D := D) θ e₀.toContinuousLinearMap e₁.toContinuousLinearMap h_fwd'
  let bwd := map (C := D) (D := C) θ e₀.symm.toContinuousLinearMap e₁.symm.toContinuousLinearMap
    h_bwd'
  { fwd.toLinearMap with
    invFun := bwd
    left_inv := fun u ↦ DFunLike.congr_fun
      (map_comp_eq_id e₀.toContinuousLinearMap e₁.toContinuousLinearMap
        e₀.symm.toContinuousLinearMap e₁.symm.toContinuousLinearMap h_fwd' h_bwd'
        (ContinuousLinearMap.ext fun x ↦ e₀.symm_apply_apply x)
        (ContinuousLinearMap.ext fun x ↦ e₁.symm_apply_apply x)) u
    right_inv := fun v ↦ DFunLike.congr_fun
      (map_comp_eq_id e₀.symm.toContinuousLinearMap e₁.symm.toContinuousLinearMap
        e₀.toContinuousLinearMap e₁.toContinuousLinearMap h_bwd' h_fwd'
        (ContinuousLinearMap.ext fun y ↦ e₀.apply_symm_apply y)
        (ContinuousLinearMap.ext fun y ↦ e₁.apply_symm_apply y)) v
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

theorem congrEquiv_def :
    (congrEquiv θ e₀ e₁ h_fwd h_bwd : C.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ) =
      map θ e₀.toContinuousLinearMap e₁.toContinuousLinearMap
        (fun x ↦ D.sumSpace_ext (by simpa using h_fwd x)) := by
  rfl

@[simp, grind =]
theorem toSum_congrEquiv (u : C.ComplexMethodSpace θ) :
    toSum (congrEquiv θ e₀ e₁ h_fwd h_bwd u) =
      C.sumLift (D.fstToSum.comp e₀.toContinuousLinearMap)
        (D.sndToSum.comp e₁.toContinuousLinearMap)
        (fun x ↦ D.sumSpace_ext (by simpa using h_fwd x)) (toSum u) :=
  toSum_map e₀.toContinuousLinearMap e₁.toContinuousLinearMap _ u

@[simp, grind =]
theorem congrEquiv_symm :
    (congrEquiv θ e₀ e₁ h_fwd h_bwd).symm =
      congrEquiv θ e₀.symm e₁.symm h_bwd (fun x ↦ by simpa using h_fwd x) := by
  ext u; rfl

variable {θ}

@[simp, grind =]
theorem congrEquiv_ofInter (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    congrEquiv θ e₀ e₁ h_fwd h_bwd (ofInter θ x) =
      ofInter θ ⟨(e₀ (C.interFst x), e₁ (C.interSnd x)), D.mem_inter_iff.2 (h_fwd x)⟩ :=
  map_ofInter e₀.toContinuousLinearMap e₁.toContinuousLinearMap _ hθ (by simp)

/-- Interpolation norm bound for `congrEquiv` on `θ ∈ [0, 1]`. -/
theorem norm_congrEquiv_le (hθ : θ ∈ Icc 0 1) (u : C.ComplexMethodSpace θ) :
    ‖congrEquiv θ e₀ e₁ h_fwd h_bwd u‖ ≤
      ‖(e₀ : X₀ →L[ℂ] Y₀)‖ ^ (1 - θ) * ‖(e₁ : X₁ →L[ℂ] Y₁)‖ ^ θ * ‖u‖ :=
  norm_map_le e₀.toContinuousLinearMap e₁.toContinuousLinearMap _ hθ
    (norm_nonneg _) (norm_nonneg _) e₀.toContinuousLinearMap.le_opNorm
    e₁.toContinuousLinearMap.le_opNorm u

/-- Operator-norm form of `norm_congrEquiv_le`. -/
theorem opNorm_congrEquiv_le (hθ : θ ∈ Icc 0 1) :
    ‖(congrEquiv θ e₀ e₁ h_fwd h_bwd : C.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ)‖ ≤
      ‖(e₀ : X₀ →L[ℂ] Y₀)‖ ^ (1 - θ) * ‖(e₁ : X₁ →L[ℂ] Y₁)‖ ^ θ :=
  opNorm_map_le_opNorm e₀.toContinuousLinearMap e₁.toContinuousLinearMap _ hθ

end Equiv

@[simp, grind =]
theorem congrEquiv_refl (θ : ℝ) :
    congrEquiv (C := C) (D := C) θ
        (ContinuousLinearEquiv.refl ℂ X₀) (ContinuousLinearEquiv.refl ℂ X₁)
        (fun x ↦ C.embed₀_interFst x) (fun x ↦ C.embed₀_interFst x) =
      ContinuousLinearEquiv.refl ℂ (C.ComplexMethodSpace θ) :=
  DFunLike.ext _ _ fun u ↦
    DFunLike.congr_fun (map_id (C := C) (θ := θ) (fun x ↦ C.fstToSum_interFst x)) u

section Isometry

variable (θ : ℝ) (e₀ : X₀ ≃ₗᵢ[ℂ] Y₀) (e₁ : X₁ ≃ₗᵢ[ℂ] Y₁)
  (h_fwd : ∀ x : C.inter, D.embed₀ (e₀ (C.interFst x)) = D.embed₁ (e₁ (C.interSnd x)))
  (h_bwd : ∀ y : D.inter,
    C.embed₀ (e₀.symm (D.interFst y)) = C.embed₁ (e₁.symm (D.interSnd y)))

/-- Linear isometry equivalences `e₀ : X₀ ≃ₗᵢ[ℂ] Y₀` and `e₁ : X₁ ≃ₗᵢ[ℂ] Y₁` agreeing on the
intersections in both directions induce a linear isometry equivalence
`C.ComplexMethodSpace θ ≃ₗᵢ[ℂ] D.ComplexMethodSpace θ`. -/
def congrIsometry : C.ComplexMethodSpace θ ≃ₗᵢ[ℂ] D.ComplexMethodSpace θ :=
  let e := congrEquiv θ e₀.toContinuousLinearEquiv e₁.toContinuousLinearEquiv h_fwd h_bwd
  { e.toLinearEquiv with
    norm_map' := fun u ↦ by
      by_cases hθ : θ ∈ Icc 0 1
      · refine le_antisymm ?_ ?_
        · have hle := norm_map_le e₀.toContinuousLinearEquiv.toContinuousLinearMap
            e₁.toContinuousLinearEquiv.toContinuousLinearMap
            (fun x ↦ D.sumSpace_ext (by simpa using h_fwd x)) hθ zero_le_one zero_le_one
            (fun x ↦ by simp) (fun x ↦ by simp) u
          have heu := DFunLike.congr_fun
            (congrEquiv_def θ e₀.toContinuousLinearEquiv e₁.toContinuousLinearEquiv h_fwd h_bwd) u
          rw [← heu] at hle
          simpa [e] using hle
        · have hle := norm_map_le e₀.toContinuousLinearEquiv.symm.toContinuousLinearMap
            e₁.toContinuousLinearEquiv.symm.toContinuousLinearMap
            (fun y ↦ C.sumSpace_ext (by simpa using h_bwd y)) hθ zero_le_one zero_le_one
            (fun y ↦ by simp) (fun y ↦ by simp) (e u)
          have hsymm := DFunLike.congr_fun
            (congrEquiv_symm θ e₀.toContinuousLinearEquiv e₁.toContinuousLinearEquiv h_fwd h_bwd)
            (e u)
          rw [e.symm_apply_apply] at hsymm
          have hdef := DFunLike.congr_fun
            (congrEquiv_def θ e₀.toContinuousLinearEquiv.symm e₁.toContinuousLinearEquiv.symm
              h_bwd (fun x ↦ by simpa using h_fwd x)) (e u)
          rw [hdef.symm.trans hsymm.symm] at hle
          simpa [e] using hle
      · simp [eq_zero_of_notMem hθ] }

theorem congrIsometry_def :
    (congrIsometry θ e₀ e₁ h_fwd h_bwd).toContinuousLinearEquiv =
      congrEquiv θ e₀.toContinuousLinearEquiv e₁.toContinuousLinearEquiv h_fwd h_bwd := by
  ext u; rfl

@[simp, grind =]
theorem toSum_congrIsometry (u : C.ComplexMethodSpace θ) :
    toSum (congrIsometry θ e₀ e₁ h_fwd h_bwd u) =
      C.sumLift (D.fstToSum.comp e₀.toContinuousLinearEquiv.toContinuousLinearMap)
        (D.sndToSum.comp e₁.toContinuousLinearEquiv.toContinuousLinearMap)
        (fun x ↦ D.sumSpace_ext (by simpa using h_fwd x)) (toSum u) :=
  toSum_congrEquiv θ e₀.toContinuousLinearEquiv e₁.toContinuousLinearEquiv h_fwd h_bwd u

@[simp, grind =]
theorem congrIsometry_symm :
    (congrIsometry θ e₀ e₁ h_fwd h_bwd).symm =
      congrIsometry θ e₀.symm e₁.symm h_bwd (fun x ↦ by simpa using h_fwd x) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem congrIsometry_ofInter {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    congrIsometry θ e₀ e₁ h_fwd h_bwd (ofInter θ x) =
      ofInter θ ⟨(e₀ (C.interFst x), e₁ (C.interSnd x)), D.mem_inter_iff.2 (h_fwd x)⟩ :=
  congrEquiv_ofInter e₀.toContinuousLinearEquiv e₁.toContinuousLinearEquiv h_fwd h_bwd hθ x

end Isometry

@[simp, grind =]
theorem congrIsometry_refl (θ : ℝ) :
    congrIsometry (C := C) (D := C) θ
        (LinearIsometryEquiv.refl ℂ X₀) (LinearIsometryEquiv.refl ℂ X₁)
        (fun x ↦ C.embed₀_interFst x) (fun x ↦ C.embed₀_interFst x) =
      LinearIsometryEquiv.refl ℂ (C.ComplexMethodSpace θ) :=
  LinearIsometryEquiv.ext fun u ↦ DFunLike.congr_fun (congrEquiv_refl (C := C) θ) u

section AmbientEquiv

variable (θ : ℝ) (e₀ : X₀ ≃L[ℂ] Y₀) (e₁ : X₁ ≃L[ℂ] Y₁)
  (j : V → W) (hj : Function.Injective j)
  (h₀ : ∀ x, D.embed₀ (e₀ x) = j (C.embed₀ x)) (h₁ : ∀ x, D.embed₁ (e₁ x) = j (C.embed₁ x))

/-- Convenience constructor for `congrEquiv` when `e₀` and `e₁` are intertwined with the ambient
embeddings by an injective ambient map `j : V → W`. -/
def congrEquivOfAmbient : C.ComplexMethodSpace θ ≃L[ℂ] D.ComplexMethodSpace θ :=
  congrEquiv θ e₀ e₁
    (embed₀_apply_interFst_eq_of_ambient j h₀ h₁)
    (embed₀_symm_interFst_eq_of_ambient e₀ e₁ j hj h₀ h₁)

theorem congrEquivOfAmbient_def :
    congrEquivOfAmbient θ e₀ e₁ j hj h₀ h₁ =
      congrEquiv θ e₀ e₁ (embed₀_apply_interFst_eq_of_ambient j h₀ h₁)
        (embed₀_symm_interFst_eq_of_ambient e₀ e₁ j hj h₀ h₁) := by
  rfl

@[simp, grind =]
theorem toSum_congrEquivOfAmbient (u : C.ComplexMethodSpace θ) :
    toSum (congrEquivOfAmbient θ e₀ e₁ j hj h₀ h₁ u) =
      C.sumLift (D.fstToSum.comp e₀.toContinuousLinearMap)
        (D.sndToSum.comp e₁.toContinuousLinearMap)
        (fun x ↦ D.sumSpace_ext (by simpa using embed₀_apply_interFst_eq_of_ambient j h₀ h₁ x))
        (toSum u) :=
  toSum_congrEquiv θ e₀ e₁ _ _ u

@[simp, grind =]
theorem congrEquivOfAmbient_ofInter {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    congrEquivOfAmbient θ e₀ e₁ j hj h₀ h₁ (ofInter θ x) =
      ofInter θ ⟨(e₀ (C.interFst x), e₁ (C.interSnd x)),
        D.mem_inter_iff.2 (embed₀_apply_interFst_eq_of_ambient j h₀ h₁ x)⟩ :=
  congrEquiv_ofInter e₀ e₁ _ _ hθ x

end AmbientEquiv

section AmbientIsometry

variable (θ : ℝ) (e₀ : X₀ ≃ₗᵢ[ℂ] Y₀) (e₁ : X₁ ≃ₗᵢ[ℂ] Y₁)
  (j : V → W) (hj : Function.Injective j)
  (h₀ : ∀ x, D.embed₀ (e₀ x) = j (C.embed₀ x)) (h₁ : ∀ x, D.embed₁ (e₁ x) = j (C.embed₁ x))

/-- Convenience constructor for `congrIsometry` when `e₀` and `e₁` are intertwined with the ambient
embeddings by an injective ambient map `j : V → W`. -/
def congrIsometryOfAmbient : C.ComplexMethodSpace θ ≃ₗᵢ[ℂ] D.ComplexMethodSpace θ :=
  congrIsometry θ e₀ e₁ (embed₀_apply_interFst_eq_of_ambient j h₀ h₁)
    (embed₀_symm_interFst_eq_of_ambient e₀.toContinuousLinearEquiv e₁.toContinuousLinearEquiv
      j hj h₀ h₁)

theorem congrIsometryOfAmbient_def :
    congrIsometryOfAmbient θ e₀ e₁ j hj h₀ h₁ =
      congrIsometry θ e₀ e₁ (embed₀_apply_interFst_eq_of_ambient j h₀ h₁)
        (embed₀_symm_interFst_eq_of_ambient e₀.toContinuousLinearEquiv
          e₁.toContinuousLinearEquiv j hj h₀ h₁) := by
  rfl

@[simp, grind =]
theorem toSum_congrIsometryOfAmbient (u : C.ComplexMethodSpace θ) :
    toSum (congrIsometryOfAmbient θ e₀ e₁ j hj h₀ h₁ u) =
      C.sumLift (D.fstToSum.comp e₀.toContinuousLinearEquiv.toContinuousLinearMap)
        (D.sndToSum.comp e₁.toContinuousLinearEquiv.toContinuousLinearMap)
        (fun x ↦ D.sumSpace_ext (by simpa using embed₀_apply_interFst_eq_of_ambient j h₀ h₁ x))
        (toSum u) :=
  toSum_congrIsometry θ e₀ e₁ _ _ u

@[simp, grind =]
theorem congrIsometryOfAmbient_ofInter {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    congrIsometryOfAmbient θ e₀ e₁ j hj h₀ h₁ (ofInter θ x) =
      ofInter θ ⟨(e₀ (C.interFst x), e₁ (C.interSnd x)),
        D.mem_inter_iff.2 (embed₀_apply_interFst_eq_of_ambient j h₀ h₁ x)⟩ :=
  congrIsometry_ofInter e₀ e₁ _ _ hθ x

end AmbientIsometry

section Trans

variable {Z₀ Z₁ U : Type*}
  [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] [NormedAddCommGroup Z₁] [NormedSpace ℂ Z₁]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [ContinuousAdd U] [T1Space U]
  {E : CompatibleCouple ℂ Z₀ Z₁ U}

/-- Composition law for `congrEquiv`. -/
theorem congrEquiv_trans (θ : ℝ)
    (e₀ : X₀ ≃L[ℂ] Y₀) (e₁ : X₁ ≃L[ℂ] Y₁) (f₀ : Y₀ ≃L[ℂ] Z₀) (f₁ : Y₁ ≃L[ℂ] Z₁)
    (h_fwd : ∀ x : C.inter, D.embed₀ (e₀ (C.interFst x)) = D.embed₁ (e₁ (C.interSnd x)))
    (h_bwd : ∀ y : D.inter,
      C.embed₀ (e₀.symm (D.interFst y)) = C.embed₁ (e₁.symm (D.interSnd y)))
    (h_fwd' : ∀ y : D.inter, E.embed₀ (f₀ (D.interFst y)) = E.embed₁ (f₁ (D.interSnd y)))
    (h_bwd' : ∀ z : E.inter,
      D.embed₀ (f₀.symm (E.interFst z)) = D.embed₁ (f₁.symm (E.interSnd z))) :
    (congrEquiv θ e₀ e₁ h_fwd h_bwd).trans (congrEquiv θ f₀ f₁ h_fwd' h_bwd') =
      congrEquiv θ (e₀.trans f₀) (e₁.trans f₁)
        (fun x ↦ by
          simpa using h_fwd' ⟨(e₀ (C.interFst x), e₁ (C.interSnd x)), D.mem_inter_iff.2 (h_fwd x)⟩)
        (fun z ↦ by
          simpa using h_bwd ⟨(f₀.symm (E.interFst z), f₁.symm (E.interSnd z)),
            D.mem_inter_iff.2 (h_bwd' z)⟩) := by
  refine DFunLike.ext _ _ fun u ↦ ?_
  change (map θ f₀.toContinuousLinearMap f₁.toContinuousLinearMap _).comp
      (map θ e₀.toContinuousLinearMap e₁.toContinuousLinearMap _) u =
    map θ (f₀.toContinuousLinearMap.comp e₀.toContinuousLinearMap)
      (f₁.toContinuousLinearMap.comp e₁.toContinuousLinearMap) _ u
  rw [← map_comp]
  intro x
  exact E.sumSpace_ext (by
    simpa using h_fwd' ⟨(e₀ (C.interFst x), e₁ (C.interSnd x)), D.mem_inter_iff.2 (h_fwd x)⟩)

/-- Composition law for `congrIsometry`. -/
theorem congrIsometry_trans (θ : ℝ)
    (e₀ : X₀ ≃ₗᵢ[ℂ] Y₀) (e₁ : X₁ ≃ₗᵢ[ℂ] Y₁) (f₀ : Y₀ ≃ₗᵢ[ℂ] Z₀) (f₁ : Y₁ ≃ₗᵢ[ℂ] Z₁)
    (h_fwd : ∀ x : C.inter, D.embed₀ (e₀ (C.interFst x)) = D.embed₁ (e₁ (C.interSnd x)))
    (h_bwd : ∀ y : D.inter,
      C.embed₀ (e₀.symm (D.interFst y)) = C.embed₁ (e₁.symm (D.interSnd y)))
    (h_fwd' : ∀ y : D.inter, E.embed₀ (f₀ (D.interFst y)) = E.embed₁ (f₁ (D.interSnd y)))
    (h_bwd' : ∀ z : E.inter,
      D.embed₀ (f₀.symm (E.interFst z)) = D.embed₁ (f₁.symm (E.interSnd z))) :
    (congrIsometry θ e₀ e₁ h_fwd h_bwd).trans (congrIsometry θ f₀ f₁ h_fwd' h_bwd') =
      congrIsometry θ (e₀.trans f₀) (e₁.trans f₁)
        (fun x ↦ by
          simpa using h_fwd' ⟨(e₀ (C.interFst x), e₁ (C.interSnd x)), D.mem_inter_iff.2 (h_fwd x)⟩)
        (fun z ↦ by
          simpa using h_bwd ⟨(f₀.symm (E.interFst z), f₁.symm (E.interSnd z)),
            D.mem_inter_iff.2 (h_bwd' z)⟩) :=
  LinearIsometryEquiv.ext fun u ↦ DFunLike.congr_fun
    (congrEquiv_trans θ e₀.toContinuousLinearEquiv e₁.toContinuousLinearEquiv
      f₀.toContinuousLinearEquiv f₁.toContinuousLinearEquiv h_fwd h_bwd h_fwd' h_bwd') u

end Trans

end Congr

/-! ### 3. Self-Couple Isometric Identification -/

section Refl

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] {θ : ℝ} (hθ : θ ∈ Icc 0 1)

/-- For `θ ∈ [0, 1]`, the complex interpolation space of the diagonal couple `(X, X)` is
isometrically isomorphic to `X`. -/
def reflIsometry : (CompatibleCouple.refl ℂ X).ComplexMethodSpace θ ≃ₗᵢ[ℂ] X where
  toFun u := (CompatibleCouple.refl ℂ X).sumSpaceEmbed (toSum u)
  invFun x :=
    ofInter θ ⟨(x, x), (CompatibleCouple.refl ℂ X).mem_inter_iff.2
      (by simp only [refl_embed₀, refl_embed₁])⟩
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv u := by ext; simp [toSum_ofInter hθ]
  right_inv x := by simp [toSum_ofInter hθ]
  norm_map' u := by
    change ‖(CompatibleCouple.refl ℂ X).sumSpaceEmbed (toSum u)‖ = ‖u‖
    rw [norm_refl_sumSpaceEmbed, norm_refl]

theorem reflIsometry_def (u : (CompatibleCouple.refl ℂ X).ComplexMethodSpace θ) :
    reflIsometry X hθ u = (CompatibleCouple.refl ℂ X).sumSpaceEmbed (toSum u) := by
  rfl

@[simp, grind =]
theorem reflIsometry_ofInter (x : (CompatibleCouple.refl ℂ X).inter) :
    reflIsometry X hθ (ofInter θ x) = (CompatibleCouple.refl ℂ X).interFst x := by
  simp [reflIsometry_def, toSum_ofInter hθ]

@[simp, grind =]
theorem reflIsometry_symm_apply (x : X) :
    (reflIsometry X hθ).symm x =
      ofInter θ ⟨(x, x), (CompatibleCouple.refl ℂ X).mem_inter_iff.2
        (by simp only [refl_embed₀, refl_embed₁])⟩ := by
  rfl

@[simp, grind =]
theorem fstToSum_reflIsometry (u : (CompatibleCouple.refl ℂ X).ComplexMethodSpace θ) :
    (CompatibleCouple.refl ℂ X).fstToSum (reflIsometry X hθ u) = toSum u :=
  refl_fstToSum_sumSpaceEmbed (toSum u)

/-- Evaluating `toSum` on `(reflIsometry X hθ).symm x` gives `fstToSum x`. -/
theorem toSum_reflIsometry_symm (x : X) :
    toSum ((reflIsometry X hθ).symm x) = (CompatibleCouple.refl ℂ X).fstToSum x := by
  simp [toSum_ofInter hθ]

end Refl

end ComplexMethodSpace

/-! ### 4. Finite Products of Compatible Couples and Sum Spaces -/

section ProdCouple

variable {𝕜 X₀ X₁ V Y₀ Y₁ W : Type*} [Semiring 𝕜]
  [AddCommMonoid X₀] [Module 𝕜 X₀] [TopologicalSpace X₀]
  [AddCommMonoid X₁] [Module 𝕜 X₁] [TopologicalSpace X₁]
  [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V]
  [AddCommMonoid Y₀] [Module 𝕜 Y₀] [TopologicalSpace Y₀]
  [AddCommMonoid Y₁] [Module 𝕜 Y₁] [TopologicalSpace Y₁]
  [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ W)

/-- The product of two compatible couples `C` and `D`, with endpoint spaces `X₀ × Y₀` and
`X₁ × Y₁` embedded componentwise into `V × W`. -/
def prod : CompatibleCouple 𝕜 (X₀ × Y₀) (X₁ × Y₁) (V × W) where
  embed₀ := C.embed₀.prodMap D.embed₀
  embed₁ := C.embed₁.prodMap D.embed₁
  embed₀_injective := C.embed₀_injective.prodMap D.embed₀_injective
  embed₁_injective := C.embed₁_injective.prodMap D.embed₁_injective

theorem prod_def :
    C.prod D =
      ⟨C.embed₀.prodMap D.embed₀, C.embed₁.prodMap D.embed₁,
        C.embed₀_injective.prodMap D.embed₀_injective,
        C.embed₁_injective.prodMap D.embed₁_injective⟩ := by
  rfl

@[simp, grind =]
theorem prod_embed₀ : (C.prod D).embed₀ = C.embed₀.prodMap D.embed₀ := by rfl

@[simp, grind =]
theorem prod_embed₁ : (C.prod D).embed₁ = C.embed₁.prodMap D.embed₁ := by rfl

end ProdCouple

section ProdSum

variable {𝕜 X₀ X₁ V Y₀ Y₁ W : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ W)

/-- Membership in the intersection of a product couple splits componentwise. -/
theorem mem_prod_inter_iff {p : (X₀ × Y₀) × (X₁ × Y₁)} :
    p ∈ (C.prod D).inter ↔ (p.1.1, p.2.1) ∈ C.inter ∧ (p.1.2, p.2.2) ∈ D.inter := by
  simp [mem_inter_iff, Prod.ext_iff]

variable [ContinuousAdd V] [ContinuousAdd W]

private theorem prodSumEquiv_compat (z : (C.prod D).inter) :
    (C.fstToSum.prodMap D.fstToSum) ((C.prod D).interFst z) =
      (C.sndToSum.prodMap D.sndToSum) ((C.prod D).interSnd z) := by
  have hz := (mem_prod_inter_iff C D).1 z.2
  refine Prod.ext ?_ ?_
  · simpa using C.fstToSum_interFst ⟨((z : (X₀ × Y₀) × (X₁ × Y₁)).1.1,
      (z : (X₀ × Y₀) × (X₁ × Y₁)).2.1), hz.1⟩
  · simpa using D.fstToSum_interFst ⟨((z : (X₀ × Y₀) × (X₁ × Y₁)).1.2,
      (z : (X₀ × Y₀) × (X₁ × Y₁)).2.2), hz.2⟩

/-- The sum space `(C.prod D).SumSpace` is continuously linearly equivalent to
`C.SumSpace × D.SumSpace`. -/
def prodSumEquiv : (C.prod D).SumSpace ≃L[𝕜] C.SumSpace × D.SumSpace :=
  let fwd := (C.prod D).sumLift (C.fstToSum.prodMap D.fstToSum)
    (C.sndToSum.prodMap D.sndToSum) (prodSumEquiv_compat C D)
  let inlSum : C.SumSpace →L[𝕜] (C.prod D).SumSpace :=
    C.sumLift ((C.prod D).fstToSum.comp (ContinuousLinearMap.inl 𝕜 X₀ Y₀))
      ((C.prod D).sndToSum.comp (ContinuousLinearMap.inl 𝕜 X₁ Y₁))
      fun x ↦ (C.prod D).sumSpace_ext (by simp [C.mem_inter_iff.1 x.2])
  let inrSum : D.SumSpace →L[𝕜] (C.prod D).SumSpace :=
    D.sumLift ((C.prod D).fstToSum.comp (ContinuousLinearMap.inr 𝕜 X₀ Y₀))
      ((C.prod D).sndToSum.comp (ContinuousLinearMap.inr 𝕜 X₁ Y₁))
      fun y ↦ (C.prod D).sumSpace_ext (by simp [D.mem_inter_iff.1 y.2])
  let bwd := inlSum.coprod inrSum
  { fwd.toLinearMap with
    invFun := bwd
    left_inv := fun w ↦ by
      have hcomp : bwd.comp fwd = ContinuousLinearMap.id 𝕜 (C.prod D).SumSpace := by
        apply (C.prod D).sumSpace_hom_ext
        · exact ContinuousLinearMap.ext fun ⟨x₀, y₀⟩ ↦ by
            simp [fwd, bwd, inlSum, inrSum, ← map_add]
        · exact ContinuousLinearMap.ext fun ⟨x₁, y₁⟩ ↦ by
            simp [fwd, bwd, inlSum, inrSum, ← map_add]
      exact DFunLike.congr_fun hcomp w
    right_inv := fun ⟨u, v⟩ ↦ by
      obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
      obtain ⟨y₀, y₁, rfl⟩ := D.exists_fstToSum_add_sndToSum_eq v
      simp [fwd, bwd, inlSum, inrSum, Prod.mk_add_mk]
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

theorem prodSumEquiv_def (w : (C.prod D).SumSpace) :
    C.prodSumEquiv D w =
      (C.prod D).sumLift (C.fstToSum.prodMap D.fstToSum) (C.sndToSum.prodMap D.sndToSum)
        (fun z ↦ by
          have hz := (mem_prod_inter_iff C D).1 z.2
          refine Prod.ext ?_ ?_
          · simpa using C.fstToSum_interFst ⟨((z : (X₀ × Y₀) × (X₁ × Y₁)).1.1,
              (z : (X₀ × Y₀) × (X₁ × Y₁)).2.1), hz.1⟩
          · simpa using D.fstToSum_interFst ⟨((z : (X₀ × Y₀) × (X₁ × Y₁)).1.2,
              (z : (X₀ × Y₀) × (X₁ × Y₁)).2.2), hz.2⟩)
        w := by
  rfl

@[simp, grind =]
theorem prodSumEquiv_fstToSum (x : X₀ × Y₀) :
    C.prodSumEquiv D ((C.prod D).fstToSum x) = (C.fstToSum x.1, D.fstToSum x.2) := by
  rw [prodSumEquiv_def, sumLift_fstToSum]; rfl

@[simp, grind =]
theorem prodSumEquiv_sndToSum (x : X₁ × Y₁) :
    C.prodSumEquiv D ((C.prod D).sndToSum x) = (C.sndToSum x.1, D.sndToSum x.2) := by
  rw [prodSumEquiv_def, sumLift_sndToSum]; rfl

@[simp, grind =]
theorem prodSumEquiv_symm_fstToSum (x₀ : X₀) (y₀ : Y₀) :
    (C.prodSumEquiv D).symm (C.fstToSum x₀, D.fstToSum y₀) = (C.prod D).fstToSum (x₀, y₀) := by
  apply (C.prodSumEquiv D).injective; simp

@[simp, grind =]
theorem prodSumEquiv_symm_sndToSum (x₁ : X₁) (y₁ : Y₁) :
    (C.prodSumEquiv D).symm (C.sndToSum x₁, D.sndToSum y₁) = (C.prod D).sndToSum (x₁, y₁) := by
  apply (C.prodSumEquiv D).injective; simp

@[simp, grind =]
theorem sumSpaceEmbed_prodSumEquiv_symm (p : C.SumSpace × D.SumSpace) :
    (C.prod D).sumSpaceEmbed ((C.prodSumEquiv D).symm p) =
      (C.sumSpaceEmbed p.1, D.sumSpaceEmbed p.2) := by
  rcases p with ⟨u, v⟩
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
  obtain ⟨y₀, y₁, rfl⟩ := D.exists_fstToSum_add_sndToSum_eq v
  have hpair : (C.fstToSum x₀ + C.sndToSum x₁, D.fstToSum y₀ + D.sndToSum y₁) =
      (C.fstToSum x₀, D.fstToSum y₀) + (C.sndToSum x₁, D.sndToSum y₁) := rfl
  rw [hpair, map_add, prodSumEquiv_symm_fstToSum, prodSumEquiv_symm_sndToSum]
  simp

end ProdSum

/-! ### 5. Exact Product Isometry for `ComplexMethodSpace` -/

namespace ComplexMethodSpace

section ProdSumHelpers

variable {X₀ X₁ V Y₀ Y₁ W : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {C : CompatibleCouple ℂ X₀ X₁ V} {D : CompatibleCouple ℂ Y₀ Y₁ W}

private theorem prod_fst_compat [ContinuousAdd V] (z : (C.prod D).inter) :
    C.fstToSum (ContinuousLinearMap.fst ℂ X₀ Y₀ ((C.prod D).interFst z)) =
      C.sndToSum (ContinuousLinearMap.fst ℂ X₁ Y₁ ((C.prod D).interSnd z)) := by
  simpa using C.fstToSum_interFst ⟨_, ((mem_prod_inter_iff C D).1 z.2).1⟩

private theorem prod_snd_compat [ContinuousAdd W] (z : (C.prod D).inter) :
    D.fstToSum (ContinuousLinearMap.snd ℂ X₀ Y₀ ((C.prod D).interFst z)) =
      D.sndToSum (ContinuousLinearMap.snd ℂ X₁ Y₁ ((C.prod D).interSnd z)) := by
  simpa using D.fstToSum_interFst ⟨_, ((mem_prod_inter_iff C D).1 z.2).2⟩

variable [ContinuousAdd V] [ContinuousAdd W]

private theorem prod_inl_compat (x : C.inter) :
    (C.prod D).fstToSum (ContinuousLinearMap.inl ℂ X₀ Y₀ (C.interFst x)) =
      (C.prod D).sndToSum (ContinuousLinearMap.inl ℂ X₁ Y₁ (C.interSnd x)) :=
  (C.prod D).sumSpace_ext (by simp [C.mem_inter_iff.1 x.2])

private theorem prod_inr_compat (y : D.inter) :
    (C.prod D).fstToSum (ContinuousLinearMap.inr ℂ X₀ Y₀ (D.interFst y)) =
      (C.prod D).sndToSum (ContinuousLinearMap.inr ℂ X₁ Y₁ (D.interSnd y)) :=
  (C.prod D).sumSpace_ext (by simp [D.mem_inter_iff.1 y.2])

private theorem prod_fst_sumLift_eq (w : (C.prod D).SumSpace) :
    (C.prod D).sumLift (C.fstToSum.comp (ContinuousLinearMap.fst ℂ X₀ Y₀))
        (C.sndToSum.comp (ContinuousLinearMap.fst ℂ X₁ Y₁))
        (fun z ↦ by simpa using prod_fst_compat z) w = (C.prodSumEquiv D w).1 := by
  have heq : (C.prod D).sumLift (C.fstToSum.comp (ContinuousLinearMap.fst ℂ X₀ Y₀))
      (C.sndToSum.comp (ContinuousLinearMap.fst ℂ X₁ Y₁))
      (fun z ↦ by simpa using prod_fst_compat z) =
      (ContinuousLinearMap.fst ℂ C.SumSpace D.SumSpace).comp
        (C.prodSumEquiv D).toContinuousLinearMap := by
    apply (C.prod D).sumSpace_hom_ext
    · rw [sumLift_comp_fstToSum]; exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
    · rw [sumLift_comp_sndToSum]; exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
  exact DFunLike.congr_fun heq w

private theorem prod_snd_sumLift_eq (w : (C.prod D).SumSpace) :
    (C.prod D).sumLift (D.fstToSum.comp (ContinuousLinearMap.snd ℂ X₀ Y₀))
        (D.sndToSum.comp (ContinuousLinearMap.snd ℂ X₁ Y₁))
        (fun z ↦ by simpa using prod_snd_compat z) w = (C.prodSumEquiv D w).2 := by
  have heq : (C.prod D).sumLift (D.fstToSum.comp (ContinuousLinearMap.snd ℂ X₀ Y₀))
      (D.sndToSum.comp (ContinuousLinearMap.snd ℂ X₁ Y₁))
      (fun z ↦ by simpa using prod_snd_compat z) =
      (ContinuousLinearMap.snd ℂ C.SumSpace D.SumSpace).comp
        (C.prodSumEquiv D).toContinuousLinearMap := by
    apply (C.prod D).sumSpace_hom_ext
    · rw [sumLift_comp_fstToSum]; exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
    · rw [sumLift_comp_sndToSum]; exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
  exact DFunLike.congr_fun heq w

private theorem prodSumEquiv_inl_sumLift (u : C.SumSpace) :
    C.prodSumEquiv D
        (C.sumLift ((C.prod D).fstToSum.comp (ContinuousLinearMap.inl ℂ X₀ Y₀))
          ((C.prod D).sndToSum.comp (ContinuousLinearMap.inl ℂ X₁ Y₁))
          (fun x ↦ by simpa using prod_inl_compat x) u) = (u, 0) := by
  have heq : (C.prodSumEquiv D).toContinuousLinearMap.comp
      (C.sumLift ((C.prod D).fstToSum.comp (ContinuousLinearMap.inl ℂ X₀ Y₀))
        ((C.prod D).sndToSum.comp (ContinuousLinearMap.inl ℂ X₁ Y₁))
        (fun x ↦ by simpa using prod_inl_compat x)) =
      ContinuousLinearMap.inl ℂ C.SumSpace D.SumSpace := by
    apply C.sumSpace_hom_ext
    · rw [ContinuousLinearMap.comp_assoc, sumLift_comp_fstToSum]
      exact ContinuousLinearMap.ext fun _ ↦ by simp
    · rw [ContinuousLinearMap.comp_assoc, sumLift_comp_sndToSum]
      exact ContinuousLinearMap.ext fun _ ↦ by simp
  exact DFunLike.congr_fun heq u

private theorem prodSumEquiv_inr_sumLift (v : D.SumSpace) :
    C.prodSumEquiv D
        (D.sumLift ((C.prod D).fstToSum.comp (ContinuousLinearMap.inr ℂ X₀ Y₀))
          ((C.prod D).sndToSum.comp (ContinuousLinearMap.inr ℂ X₁ Y₁))
          (fun y ↦ by simpa using prod_inr_compat y) v) = (0, v) := by
  have heq : (C.prodSumEquiv D).toContinuousLinearMap.comp
      (D.sumLift ((C.prod D).fstToSum.comp (ContinuousLinearMap.inr ℂ X₀ Y₀))
        ((C.prod D).sndToSum.comp (ContinuousLinearMap.inr ℂ X₁ Y₁))
        (fun y ↦ by simpa using prod_inr_compat y)) =
      ContinuousLinearMap.inr ℂ C.SumSpace D.SumSpace := by
    apply D.sumSpace_hom_ext
    · rw [ContinuousLinearMap.comp_assoc, sumLift_comp_fstToSum]
      exact ContinuousLinearMap.ext fun _ ↦ by simp
    · rw [ContinuousLinearMap.comp_assoc, sumLift_comp_sndToSum]
      exact ContinuousLinearMap.ext fun _ ↦ by simp
  exact DFunLike.congr_fun heq v

end ProdSumHelpers

section ProdIsometry

variable {X₀ X₁ V Y₀ Y₁ W : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  {C : CompatibleCouple ℂ X₀ X₁ V} {D : CompatibleCouple ℂ Y₀ Y₁ W}

private def c0ProdMk {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : C₀(ℝ, E)) (g : C₀(ℝ, F)) : C₀(ℝ, E × F) :=
  ⟨⟨fun t ↦ (f t, g t), (map_continuous f).prodMk (map_continuous g)⟩,
    (ZeroAtInftyContinuousMapClass.zero_at_infty f).prodMk_nhds
      (ZeroAtInftyContinuousMapClass.zero_at_infty g)⟩

private theorem norm_c0ProdMk_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : C₀(ℝ, E)) (g : C₀(ℝ, F)) : ‖c0ProdMk f g‖ ≤ max ‖f‖ ‖g‖ :=
  (ZeroAtInftyContinuousMap.norm_le (le_max_of_le_left (norm_nonneg f))).2 fun t ↦
    norm_prod_le_iff.2
      ⟨(ZeroAtInftyContinuousMap.norm_coe_le_norm f t).trans (le_max_left _ _),
       (ZeroAtInftyContinuousMap.norm_coe_le_norm g t).trans (le_max_right _ _)⟩

private def prodTracePair (g : C.stripTraces) (h : D.stripTraces) :
    C₀(ℝ, X₀ × Y₀) × C₀(ℝ, X₁ × Y₁) :=
  (c0ProdMk (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).1 (h : C₀(ℝ, Y₀) × C₀(ℝ, Y₁)).1,
   c0ProdMk (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).2 (h : C₀(ℝ, Y₀) × C₀(ℝ, Y₁)).2)

private theorem norm_prodTracePair_le (g : C.stripTraces) (h : D.stripTraces) :
    ‖prodTracePair g h‖ ≤ max ‖g‖ ‖h‖ :=
  norm_prod_le_iff.2
    ⟨(norm_c0ProdMk_le _ _).trans (max_le_max (norm_fst_le _) (norm_fst_le _)),
     (norm_c0ProdMk_le _ _).trans (max_le_max (norm_snd_le _) (norm_snd_le _))⟩

private theorem isStripFunction_prodPair (g : C.stripTraces) (h : D.stripTraces) :
    (C.prod D).IsStripFunction
      (fun z ↦ (C.prodSumEquiv D).symm (C.stripFunction g z, D.stripFunction h z))
      (prodTracePair g h) where
  diffContOnCl :=
    (C.prodSumEquiv D).symm.toContinuousLinearMap.differentiable.comp_diffContOnCl
      ⟨(C.isStripFunction_stripFunction g).diffContOnCl.differentiableOn.prodMk
          (D.isStripFunction_stripFunction h).diffContOnCl.differentiableOn,
       (C.isStripFunction_stripFunction g).diffContOnCl.continuousOn.prodMk
          (D.isStripFunction_stripFunction h).diffContOnCl.continuousOn⟩
  isBounded := by
    refine isBounded_iff_forall_norm_le.2
      ⟨‖(C.prodSumEquiv D).symm.toContinuousLinearMap‖ * max ‖g‖ ‖h‖, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    refine ((C.prodSumEquiv D).symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact norm_prod_le_iff.2
      ⟨(C.norm_stripFunction_le g z).trans (le_max_left _ _),
       (D.norm_stripFunction_le h z).trans (le_max_right _ _)⟩
  apply_mul_I t := by simp [prodTracePair, c0ProdMk]
  apply_one_add_mul_I t := by simp [prodTracePair, c0ProdMk]

/-- For `θ ∈ [0, 1]`, the complex interpolation space of the product couple `C.prod D` is
isometrically isomorphic to `C.ComplexMethodSpace θ × D.ComplexMethodSpace θ`. -/
def prodIsometry {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    (C.prod D).ComplexMethodSpace θ ≃ₗᵢ[ℂ]
      C.ComplexMethodSpace θ × D.ComplexMethodSpace θ :=
  let proj₀ := map (C := C.prod D) (D := C) θ
    (ContinuousLinearMap.fst ℂ X₀ Y₀) (ContinuousLinearMap.fst ℂ X₁ Y₁) prod_fst_compat
  let proj₁ := map (C := C.prod D) (D := D) θ
    (ContinuousLinearMap.snd ℂ X₀ Y₀) (ContinuousLinearMap.snd ℂ X₁ Y₁) prod_snd_compat
  let fwd := proj₀.prod proj₁
  let incl₀ := map (C := C) (D := C.prod D) θ
    (ContinuousLinearMap.inl ℂ X₀ Y₀) (ContinuousLinearMap.inl ℂ X₁ Y₁) prod_inl_compat
  let incl₁ := map (C := D) (D := C.prod D) θ
    (ContinuousLinearMap.inr ℂ X₀ Y₀) (ContinuousLinearMap.inr ℂ X₁ Y₁) prod_inr_compat
  let bwd := incl₀.coprod incl₁
  have htoSum_fwd : ∀ w : (C.prod D).ComplexMethodSpace θ,
      (toSum (proj₀ w), toSum (proj₁ w)) = C.prodSumEquiv D (toSum w) := fun w ↦
    Prod.ext ((toSum_map _ _ _ w).trans (prod_fst_sumLift_eq (toSum w)))
      ((toSum_map _ _ _ w).trans (prod_snd_sumLift_eq (toSum w)))
  have htoSum_bwd : ∀ p : C.ComplexMethodSpace θ × D.ComplexMethodSpace θ,
      toSum (bwd p) = (C.prodSumEquiv D).symm (toSum p.1, toSum p.2) := fun ⟨u, v⟩ ↦ by
    apply (C.prodSumEquiv D).injective
    rw [(C.prodSumEquiv D).apply_symm_apply]
    have hleft : C.prodSumEquiv D (toSum (incl₀ u)) = (toSum u, 0) := by
      rw [toSum_map]; exact prodSumEquiv_inl_sumLift (toSum u)
    have hright : C.prodSumEquiv D (toSum (incl₁ v)) = (0, toSum v) := by
      rw [toSum_map]; exact prodSumEquiv_inr_sumLift (toSum v)
    simp [bwd, map_add, hleft, hright]
  have hleft_inv : ∀ w, bwd (fwd w) = w := fun w ↦ by
    ext
    rw [htoSum_bwd]
    change (C.prodSumEquiv D).symm (toSum (proj₀ w), toSum (proj₁ w)) = toSum w
    rw [htoSum_fwd, (C.prodSumEquiv D).symm_apply_apply]
  have hright_inv : ∀ p, fwd (bwd p) = p := fun ⟨u, v⟩ ↦ by
    have h := htoSum_fwd (bwd (u, v))
    rw [htoSum_bwd, (C.prodSumEquiv D).apply_symm_apply] at h
    exact Prod.ext (ext (congrArg Prod.fst h)) (ext (congrArg Prod.snd h))
  { fwd.toLinearMap with
    invFun := bwd
    left_inv := hleft_inv
    right_inv := hright_inv
    norm_map' := fun w ↦ by
      refine le_antisymm (norm_prod_le_iff.2 ⟨?_, ?_⟩) (le_of_forall_gt fun r hr ↦ ?_)
      · simpa [fwd, proj₀] using norm_map_le (ContinuousLinearMap.fst ℂ X₀ Y₀)
          (ContinuousLinearMap.fst ℂ X₁ Y₁) prod_fst_compat hθ zero_le_one zero_le_one
          (fun x ↦ by simpa using norm_fst_le x) (fun x ↦ by simpa using norm_fst_le x) w
      · simpa [fwd, proj₁] using norm_map_le (ContinuousLinearMap.snd ℂ X₀ Y₀)
          (ContinuousLinearMap.snd ℂ X₁ Y₁) prod_snd_compat hθ zero_le_one zero_le_one
          (fun x ↦ by simpa using norm_snd_le x) (fun x ↦ by simpa using norm_snd_le x) w
      · change ‖fwd w‖ < r at hr
        set p := fwd w
        obtain ⟨g, hg_eq, hg_lt⟩ := norm_lt_iff.1 ((norm_fst_le p).trans_lt hr)
        obtain ⟨h, hh_eq, hh_lt⟩ := norm_lt_iff.1 ((norm_snd_le p).trans_lt hr)
        have hEval : toSum (bwd p) =
            (C.prodSumEquiv D).symm (C.stripFunction g θ, D.stripFunction h θ) := by
          rw [htoSum_bwd, ← hg_eq, ← hh_eq, toSum_mk, toSum_mk, stripEval_apply, stripEval_apply]
        have hnorm := norm_le_of_toSum_eq hθ (isStripFunction_prodPair g h) hEval
        rw [hleft_inv w] at hnorm
        exact hnorm.trans_lt ((norm_prodTracePair_le g h).trans_lt (max_lt hg_lt hh_lt)) }

theorem prodIsometry_def {θ : ℝ} (hθ : θ ∈ Icc 0 1) (u : (C.prod D).ComplexMethodSpace θ) :
    prodIsometry hθ u =
      (map θ (ContinuousLinearMap.fst ℂ X₀ Y₀) (ContinuousLinearMap.fst ℂ X₁ Y₁)
          (fun z ↦ by
            simpa using C.fstToSum_interFst ⟨_, ((mem_prod_inter_iff C D).1 z.2).1⟩) u,
       map θ (ContinuousLinearMap.snd ℂ X₀ Y₀) (ContinuousLinearMap.snd ℂ X₁ Y₁)
          (fun z ↦ by
            simpa using D.fstToSum_interFst ⟨_, ((mem_prod_inter_iff C D).1 z.2).2⟩) u) := by
  rfl

@[simp, grind =]
theorem toSum_prodIsometry_fst {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (u : (C.prod D).ComplexMethodSpace θ) :
    toSum (prodIsometry hθ u).1 = (C.prodSumEquiv D (toSum u)).1 := by
  rw [prodIsometry_def]
  exact (toSum_map _ _ _ u).trans (prod_fst_sumLift_eq (toSum u))

@[simp, grind =]
theorem toSum_prodIsometry_snd {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (u : (C.prod D).ComplexMethodSpace θ) :
    toSum (prodIsometry hθ u).2 = (C.prodSumEquiv D (toSum u)).2 := by
  rw [prodIsometry_def]
  exact (toSum_map _ _ _ u).trans (prod_snd_sumLift_eq (toSum u))

@[simp, grind =]
theorem toSum_prodIsometry_symm {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (p : C.ComplexMethodSpace θ × D.ComplexMethodSpace θ) :
    toSum ((prodIsometry hθ).symm p) = (C.prodSumEquiv D).symm (toSum p.1, toSum p.2) := by
  apply (C.prodSumEquiv D).injective
  rw [(C.prodSumEquiv D).apply_symm_apply]
  have h1 := toSum_prodIsometry_fst hθ ((prodIsometry hθ).symm p)
  have h2 := toSum_prodIsometry_snd hθ ((prodIsometry hθ).symm p)
  simp only [LinearIsometryEquiv.apply_symm_apply] at h1 h2
  exact Prod.ext h1.symm h2.symm

@[simp, grind =]
theorem prodIsometry_ofInter {θ : ℝ} (hθ : θ ∈ Icc 0 1) (z : (C.prod D).inter) :
    prodIsometry hθ (ofInter θ z) =
      (ofInter θ ⟨(((C.prod D).interFst z).1, ((C.prod D).interSnd z).1),
          by simpa using ((mem_prod_inter_iff C D).1 z.2).1⟩,
       ofInter θ ⟨(((C.prod D).interFst z).2, ((C.prod D).interSnd z).2),
          by simpa using ((mem_prod_inter_iff C D).1 z.2).2⟩) := by
  refine Prod.ext (ext ?_) (ext ?_) <;> simp [toSum_ofInter hθ]

@[simp, grind =]
theorem prodIsometry_symm_ofInter {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : C.inter) (y : D.inter) :
    (prodIsometry hθ).symm (ofInter θ x, ofInter θ y) =
      ofInter θ ⟨((C.interFst x, D.interFst y), (C.interSnd x, D.interSnd y)),
        (mem_prod_inter_iff C D).2 ⟨by simp, by simp⟩⟩ := by
  ext; simp [toSum_ofInter hθ]

end ProdIsometry

section ProdRefl

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ} (hθ : θ ∈ Icc 0 1)
  (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- For `θ ∈ [0, 1]` and any complex normed space `Y`, taking the product with the diagonal couple
`(Y, Y)` identifies `[X₀ × Y, X₁ × Y]_θ` isometrically with `[X₀, X₁]_θ × Y`. -/
def prodReflIsometry :
    (C.prod (CompatibleCouple.refl ℂ Y)).ComplexMethodSpace θ ≃ₗᵢ[ℂ]
      C.ComplexMethodSpace θ × Y :=
  (prodIsometry hθ).trans
    { (LinearEquiv.refl ℂ (C.ComplexMethodSpace θ)).prodCongr
        (reflIsometry Y hθ).toLinearEquiv with
      norm_map' := fun p ↦ by simp [Prod.norm_def] }

theorem prodReflIsometry_def (u : (C.prod (CompatibleCouple.refl ℂ Y)).ComplexMethodSpace θ) :
    prodReflIsometry hθ Y u =
      ((prodIsometry hθ u).1, reflIsometry Y hθ (prodIsometry hθ u).2) := by
  rfl

@[simp, grind =]
theorem prodReflIsometry_fst (u : (C.prod (CompatibleCouple.refl ℂ Y)).ComplexMethodSpace θ) :
    (prodReflIsometry hθ Y u).1 = (prodIsometry hθ u).1 := by
  rfl

@[simp, grind =]
theorem prodReflIsometry_snd (u : (C.prod (CompatibleCouple.refl ℂ Y)).ComplexMethodSpace θ) :
    (prodReflIsometry hθ Y u).2 = reflIsometry Y hθ (prodIsometry hθ u).2 := by
  rfl

@[simp, grind =]
theorem prodReflIsometry_symm_apply (p : C.ComplexMethodSpace θ × Y) :
    (prodReflIsometry hθ Y).symm p =
      (prodIsometry hθ).symm (p.1, (reflIsometry Y hθ).symm p.2) := by
  rfl

/-- `prodReflIsometry` sends an intersection element `((x₀, y), (x₁, y))` to
`(ofInter θ (x₀, x₁), y)`. -/
theorem prodReflIsometry_ofInter (z : (C.prod (CompatibleCouple.refl ℂ Y)).inter) :
    prodReflIsometry hθ Y (ofInter θ z) =
      (ofInter θ ⟨(((C.prod (CompatibleCouple.refl ℂ Y)).interFst z).1,
          ((C.prod (CompatibleCouple.refl ℂ Y)).interSnd z).1),
          by simpa using ((mem_prod_inter_iff C (CompatibleCouple.refl ℂ Y)).1 z.2).1⟩,
        ((C.prod (CompatibleCouple.refl ℂ Y)).interFst z).2) := by
  refine Prod.ext ?_ ?_ <;> simp

end ProdRefl

/-! ### 6. Concrete Nontrivial Witness -/

section Witness

/-- Concrete linear isometry equivalence identifying
`[ℂ × ℂ, ℂ × ℂ]_{1/2}` with `ℂ × ℂ`. -/
def prodReflComplexHalfIsometry :
    ((CompatibleCouple.refl ℂ ℂ).prod (CompatibleCouple.refl ℂ ℂ)).ComplexMethodSpace (1 / 2)
      ≃ₗᵢ[ℂ] ℂ × ℂ :=
  (prodReflIsometry (C := CompatibleCouple.refl ℂ ℂ)
      (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) ℂ).trans
    { (reflIsometry ℂ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)).toLinearEquiv.prodCongr
        (LinearEquiv.refl ℂ ℂ) with
      norm_map' := fun p ↦ by simp [Prod.norm_def] }

/-- Non-vacuity norm witness on the nontrivial product complex interpolation space
`[ℂ × ℂ, ℂ × ℂ]_{1/2}`: the element corresponding to `(1, 2) ∈ ℂ × ℂ` has norm `2`. -/
theorem norm_prodReflComplexHalfIsometry_symm_one_two :
    ‖prodReflComplexHalfIsometry.symm (1, 2)‖ = 2 := by
  rw [LinearIsometryEquiv.norm_map]
  norm_num [Prod.norm_def]

/-- `[ℂ × ℂ, ℂ × ℂ]_{1/2}` is nontrivial. -/
theorem nontrivial_prodReflComplexHalf :
    Nontrivial
      (((CompatibleCouple.refl ℂ ℂ).prod (CompatibleCouple.refl ℂ ℂ)).ComplexMethodSpace (1 / 2)) :=
  prodReflComplexHalfIsometry.symm.injective.nontrivial

end Witness

end ComplexMethodSpace

end TauCeti.CompatibleCouple
