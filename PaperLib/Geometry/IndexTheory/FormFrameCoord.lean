/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.FormKernelOps
public import PaperLib.Geometry.IndexTheory.TransportFamily

/-!
# Exterior Matrix Action and Local Frame Coordinates for Form Kernels

Provides the smooth polynomial exterior-minor action `extMatrixAction` for orthonormal frame
changes, local orthonormal-frame kernel coordinates `frameKernelCoord` and `kernelInFrame` on a
`NormalFramePatch`, and the local frame criterion `isSmoothForm_of_forall_frame` for `C^n`
differential forms.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

namespace TauCeti

open PaperLib (NormalFramePatch)

/-! ### 1. Exterior matrix action and orthonormal frame changes -/

section ExteriorMatrixAction

/-- Minor determinant entry `det (Q_{u_T i, u_S j})` for subsets `T, S ⊆ Fin n` of equal card. -/
def extMinor (n : ℕ) (Q : Fin n → Fin n → ℝ) (T S : Finset (Fin n)) : ℝ :=
  if h : S.card = T.card then
    (Matrix.of fun i j : Fin T.card ↦
      Q (Set.powersetCard.ofFinEmbEquiv.symm ⟨T, rfl⟩ i)
        (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, h⟩ j)).det
  else 0

/-- Smooth polynomial action of an `n × n` matrix `Q` on `ExteriorSpace n` via its `p × p` minors.
For orthonormal bases `e, e'` with `Q b a = ⟪e' b, e a⟫`, this maps `e`-coordinates to
`e'`-coordinates on every exterior degree simultaneously. -/
def extMatrixAction (n : ℕ) (Q : Fin n → Fin n → ℝ) :
    ExteriorSpace n →L[ℝ] ExteriorSpace n :=
  ∑ T : Finset (Fin n), ∑ S : Finset (Fin n),
    extMinor n Q T S •
      ContinuousLinearMap.smulRight (innerSL ℝ (extBasis S)) (extBasis T)

/-- Orthogonal projection of `ExteriorSpace n` onto the homogeneous degree-`p` subspace. -/
def extDegProj (n p : ℕ) : ExteriorSpace n →L[ℝ] ExteriorSpace n :=
  ∑ S : Finset (Fin n),
    if S.card = p then
      ContinuousLinearMap.smulRight (innerSL ℝ (extBasis S)) (extBasis S)
    else 0

theorem extMinor_def (n : ℕ) (Q : Fin n → Fin n → ℝ) (T S : Finset (Fin n)) :
    extMinor n Q T S =
      if h : S.card = T.card then
        (Matrix.of fun i j : Fin T.card ↦
          Q (Set.powersetCard.ofFinEmbEquiv.symm ⟨T, rfl⟩ i)
            (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, h⟩ j)).det
      else 0 := by rfl

@[simp]
theorem extMatrixAction_apply_extBasis (n : ℕ) (Q : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) :
    extMatrixAction n Q (extBasis S) =
      ∑ T : Finset (Fin n), extMinor n Q T S • extBasis T := by
  simp only [extMatrixAction, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply ℝ, inner_extBasis]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.sum_eq_single S (fun R _ hne ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

theorem inner_extBasis_extMatrixAction (n : ℕ) (Q : Fin n → Fin n → ℝ)
    (T S : Finset (Fin n)) :
    ⟪extBasis T, extMatrixAction n Q (extBasis S)⟫_ℝ = extMinor n Q T S := by
  rw [extMatrixAction_apply_extBasis, inner_sum, Finset.sum_eq_single T
    (fun R _ hne ↦ by rw [real_inner_smul_right, inner_extBasis]; simp [hne.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim), real_inner_smul_right, inner_extBasis]
  simp

theorem extMatrixAction_preserves_degree (n : ℕ) (Q : Fin n → Fin n → ℝ)
    {S₁ S₂ : Finset (Fin n)} (h : S₁.card ≠ S₂.card) :
    ⟪extBasis S₂, extMatrixAction n Q (extBasis S₁)⟫_ℝ = 0 := by
  rw [inner_extBasis_extMatrixAction, extMinor, dite_eq_right_iff.mpr (fun hc ↦ (h hc).elim)]

@[simp]
theorem extDegProj_apply_extBasis (n p : ℕ) (S : Finset (Fin n)) :
    extDegProj n p (extBasis S) = if S.card = p then extBasis S else 0 := by
  simp only [extDegProj, FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single S]
  · split_ifs
    · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_extBasis]; simp
    · simp
  · intro R _ hne
    split_ifs
    · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_extBasis]; simp [hne]
    · simp
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem extMinor_one (n : ℕ) (T S : Finset (Fin n)) :
    extMinor n (fun i j ↦ if i = j then (1 : ℝ) else 0) T S = if S = T then 1 else 0 := by
  unfold extMinor
  split_ifs with hcard hEq hEq
  · subst hEq
    have hM : (Matrix.of fun i j : Fin S.card ↦
        if Set.powersetCard.ofFinEmbEquiv.symm ⟨S, rfl⟩ i =
          Set.powersetCard.ofFinEmbEquiv.symm ⟨S, rfl⟩ j then (1 : ℝ) else 0) = 1 := by
      ext i j; simp only [Matrix.of_apply, Matrix.one_apply]
      simp [(Set.powersetCard.ofFinEmbEquiv.symm ⟨S, rfl⟩).injective.eq_iff]
    rw [hM, Matrix.det_one]
  · have hnot : ∃ i : Fin T.card, Set.powersetCard.ofFinEmbEquiv.symm ⟨T, rfl⟩ i ∉ S := by
      by_contra hall; push Not at hall
      have hsub : T ⊆ S := fun a ha ↦ by
        obtain ⟨i, rfl⟩ :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨T, rfl⟩ a).mpr ha
        exact hall i
      exact hEq (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    obtain ⟨i₀, hi₀⟩ := hnot
    refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
    simp only [Matrix.of_apply]
    have hne : Set.powersetCard.ofFinEmbEquiv.symm ⟨T, rfl⟩ i₀ ≠
        Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hcard⟩ j := fun h ↦
      hi₀ (h ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem ⟨S, hcard⟩ _).mp
        (Set.mem_range_self j))
    simp [hne]
  · exact False.elim (hcard (congrArg Finset.card hEq))
  · rfl

private theorem ext_eq_sum_extBasis {n : ℕ} (v : ExteriorSpace n) :
    v = ∑ R : Finset (Fin n), v R • extBasis R := by
  ext U
  simp_rw [← inner_extBasis_left, inner_sum, real_inner_smul_right, inner_extBasis]
  rw [Finset.sum_eq_single U (fun R _ hne ↦ by simp [hne.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

@[simp]
theorem extMatrixAction_one (n : ℕ) :
    extMatrixAction n (fun i j ↦ if i = j then (1 : ℝ) else 0) =
      ContinuousLinearMap.id ℝ (ExteriorSpace n) := by
  ext v S
  conv_lhs => rw [ext_eq_sum_extBasis v]
  simp only [map_sum, map_smul, extMatrixAction_apply_extBasis, extMinor_one,
    ContinuousLinearMap.id_apply]
  rw [← inner_extBasis_left, inner_sum]
  simp_rw [real_inner_smul_right, inner_sum, real_inner_smul_right, inner_extBasis]
  rw [Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single S (fun T _ hne ↦ by simp [hne.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · intro R _ hne
    have h0 : ∑ T : Finset (Fin n), (if R = T then (1 : ℝ) else 0) *
        (if S = T then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun T _ ↦ by
        split_ifs with h1 h2
        · exact False.elim (hne (h1.trans h2.symm))
        · simp
        · simp
        · simp
    rw [h0, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem contDiff_extMinor (n : ℕ) (T S : Finset (Fin n)) :
    ContDiff ℝ ∞ (fun Q : Fin n → Fin n → ℝ ↦ extMinor n Q T S) := by
  unfold extMinor
  split_ifs with h
  · have hEq : (fun Q : Fin n → Fin n → ℝ ↦
        (Matrix.of fun i j : Fin T.card ↦
          Q (Set.powersetCard.ofFinEmbEquiv.symm ⟨T, rfl⟩ i)
            (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, h⟩ j)).det) =
        fun Q ↦ ∑ σ : Equiv.Perm (Fin T.card),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin T.card,
              Q (Set.powersetCard.ofFinEmbEquiv.symm ⟨T, rfl⟩ (σ i))
                (Set.powersetCard.ofFinEmbEquiv.symm ⟨S, h⟩ i) := by
      funext Q; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
    exact contDiff_apply_apply ℝ _ _
  · exact contDiff_const

theorem contDiff_extMatrixAction (n : ℕ) :
    ContDiff ℝ ∞ (extMatrixAction n) := by
  unfold extMatrixAction
  exact ContDiff.sum fun T _ ↦ ContDiff.sum fun S _ ↦
    (contDiff_extMinor n T S).smul contDiff_const

section OrthonormalFrameChange

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem formToExt_extToForm {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (v : ExteriorSpace n) :
    formToExt e p (extToForm e p v) = extDegProj n p v := by
  rw [ext_eq_sum_extBasis v, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, map_smul, map_smul, extDegProj_apply_extBasis, extToForm_extBasis]
  split_ifs with hS
  · exact congrArg (v S • ·) (formToExt_basis e p ⟨S, hS⟩)
  · simp

theorem formToExt_extToForm_of_pure_degree {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    {v : ExteriorSpace n} (hv : ∀ S : Finset (Fin n), S.card ≠ p → v S = 0) :
    formToExt e p (extToForm e p v) = v := by
  rw [formToExt_extToForm]
  conv_lhs => rw [ext_eq_sum_extBasis v, map_sum]
  conv_rhs => rw [ext_eq_sum_extBasis v]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, extDegProj_apply_extBasis]
  split_ifs with hS
  · rfl
  · rw [hv S hS, zero_smul, zero_smul]

theorem extToForm_eq_extMatrixAction {n : ℕ} (e e' : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (v : ExteriorSpace n) :
    extToForm e p v =
      extToForm e' p (extMatrixAction n (fun b a ↦ ⟪e' b, e a⟫_ℝ) v) := by
  rw [ext_eq_sum_extBasis v, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, map_smul, map_smul]
  congr 1
  have hinj : Function.Injective (formToExt e' p) := fun a b h ↦ by
    have h' := congrArg (extToForm e' p) h
    simpa only [extToForm_formToExt] using h'
  apply hinj
  rw [formToExt_extToForm]
  ext T
  rw [formToExt_apply_coord, extMatrixAction_apply_extBasis, map_sum]
  simp_rw [map_smul, extDegProj_apply_extBasis]
  rw [← inner_extBasis_left, inner_sum]
  simp_rw [real_inner_smul_right]
  split_ifs with hT
  · rw [Finset.sum_eq_single T]
    · simp only [hT, ↓reduceIte, inner_extBasis, mul_one, extToForm_extBasis]
      split_ifs with hS
      · have hs : e.exteriorPower p ⟨S, hS⟩ =
            exteriorPower.ιMulti ℝ p
              (e ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨S, hS⟩) := by
          rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
            exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
        rw [hs, alternatingFormEquiv_ιMulti_apply]
        unfold extMinor
        split_ifs with hc
        · subst hT
          congr 1; ext i j
          simp only [Matrix.of_apply, Function.comp_apply, real_inner_comm]
        · exact False.elim (hc (hS.trans hT.symm))
      · change (0 : ℝ) = extMinor n (fun b a ↦ ⟪e' b, e a⟫_ℝ) T S
        unfold extMinor
        split_ifs with hc
        · exact False.elim (hS (hc.trans hT))
        · rfl
    · intro R _ hne
      split_ifs with hR
      · rw [inner_extBasis]; simp [hne.symm]
      · simp
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · symm
    refine Finset.sum_eq_zero fun R _ ↦ ?_
    split_ifs with hR
    · rw [inner_extBasis]
      have hne : T ≠ R := fun h ↦ hT (h ▸ hR)
      simp [hne]
    · simp

theorem formToExt_eq_extMatrixAction {n : ℕ} (e e' : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    formToExt e' p α = extMatrixAction n (fun b a ↦ ⟪e' b, e a⟫_ℝ) (formToExt e p α) := by
  have h1 : α =
      extToForm e' p (extMatrixAction n (fun b a ↦ ⟪e' b, e a⟫_ℝ) (formToExt e p α)) := by
    rw [← extToForm_eq_extMatrixAction e e' p, extToForm_formToExt]
  conv_lhs => rw [h1]
  refine formToExt_extToForm_of_pure_degree e' p fun S hS ↦ ?_
  have hw : formToExt e p α = ∑ R : Finset (Fin n), formToExt e p α R • extBasis R := by
    ext U
    simp_rw [← inner_extBasis_left, inner_sum, real_inner_smul_right, inner_extBasis]
    rw [Finset.sum_eq_single U]
    · simp
    · intro R _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [← inner_extBasis_left, hw, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun R _ ↦ ?_
  rw [map_smul, real_inner_smul_right]
  by_cases hR : R.card = p
  · rw [extMatrixAction_preserves_degree n _ (by omega : R.card ≠ S.card), mul_zero]
  · rw [formToExt_apply_coord, dite_eq_right_iff.mpr (fun hc ↦ (hR hc).elim), zero_mul]

theorem extEndToFormKernel_eq_extMatrixAction_left {n : ℕ}
    (eW eW' : OrthonormalBasis (Fin n) ℝ W) (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (T : ExteriorSpace n →L[ℝ] ExteriorSpace n) :
    extEndToFormKernel eW eV p T =
      extEndToFormKernel eW' eV p
        ((extMatrixAction n (fun b a ↦ ⟪eW' b, eW a⟫_ℝ)).comp T) := by
  ext α v
  rw [extEndToFormKernel_apply, extEndToFormKernel_apply, ContinuousLinearMap.comp_apply]
  exact congrArg (fun f ↦ f v) (extToForm_eq_extMatrixAction eW eW' p (T (formToExt eV p α)))

theorem extEndToFormKernel_eq_extMatrixAction_right {n : ℕ}
    (eW : OrthonormalBasis (Fin n) ℝ W) (eV eV' : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (T : ExteriorSpace n →L[ℝ] ExteriorSpace n) :
    extEndToFormKernel eW eV p T =
      extEndToFormKernel eW eV' p
        (T.comp (extMatrixAction n (fun b a ↦ ⟪eV b, eV' a⟫_ℝ))) := by
  ext α v
  rw [extEndToFormKernel_apply, extEndToFormKernel_apply, ContinuousLinearMap.comp_apply,
    formToExt_eq_extMatrixAction eV' eV p α]

end OrthonormalFrameChange

end ExteriorMatrixAction

/-! ### 2. Frame coordinates for form kernels and smoothness criterion -/

section ManifoldCoverAndParametrix

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Express a fiberwise kernel `A : Λ^{2k}_y → Λ^{2k}_x` as an endomorphism of
`ExteriorSpace (4 * k)` in the local orthonormal frames of patches `Qx` (at `x`) and `Py`
(at `y`). -/
def frameKernelCoord (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  (formToExt (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap.comp
    (A.comp (extToForm (Py.frameBasisAt hy) (2 * k)).toContinuousLinearMap)

theorem frameKernelCoord_def (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    frameKernelCoord Qx Py hx hy A =
      (formToExt (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap.comp
        (A.comp (extToForm (Py.frameBasisAt hy) (2 * k)).toContinuousLinearMap) := by
  rfl

theorem extEndToFormKernel_frameKernelCoord (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    extEndToFormKernel (Qx.frameBasisAt hx) (Py.frameBasisAt hy) (2 * k)
      (frameKernelCoord Qx Py hx hy A) = A := by
  ext α v
  rw [extEndToFormKernel_apply]
  simp only [frameKernelCoord, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', extToForm_formToExt]

theorem frameKernelCoord_extEndToFormKernel (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (T : ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :
    frameKernelCoord Qx Py hx hy
      (extEndToFormKernel (Qx.frameBasisAt hx) (Py.frameBasisAt hy) (2 * k) T) =
      (extDegProj (4 * k) (2 * k)).comp (T.comp (extDegProj (4 * k) (2 * k))) := by
  ext v S
  simp only [frameKernelCoord, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', extEndToFormKernel_apply, formToExt_extToForm]

theorem formKernelHSNorm_le_of_frameKernelCoord (Qx Py : NormalFramePatch hdim o)
    {x y : M} (hx : x ∈ Qx.frameSet) (hy : y ∈ Py.frameSet)
    (A : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y) :
    formKernelHSNorm A ≤
      Real.sqrt (Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k))) *
        ‖frameKernelCoord Qx Py hx hy A‖ := by
  conv_lhs => rw [← extEndToFormKernel_frameKernelCoord Qx Py hx hy A]
  exact formKernelHSNorm_extEndToFormKernel_le (Qx.frameBasisAt hx) (Py.frameBasisAt hy)
    (p := 2 * k) _

end ManifoldCoverAndParametrix

end TauCeti

namespace PaperLib

open TauCeti

section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Coordinate-space image of `P.frameSet` under `P.chartToV`. -/
def NormalFramePatch.frameCoord (P : NormalFramePatch hdim o) :
    Set (EuclideanSpace ℝ (Fin (4 * k))) :=
  P.toV '' (chartAt E P.center '' P.frameSet)

theorem NormalFramePatch.isOpen_frameCoord (P : NormalFramePatch hdim o) :
    IsOpen P.frameCoord := by
  have h1 : IsOpen (chartAt E P.center '' P.frameSet) :=
    (chartAt E P.center).isOpen_image_of_subset_source P.isOpen_frameSet P.frameSet_subset_chart
  exact P.toV.toHomeomorph.isOpenMap _ h1

theorem NormalFramePatch.chartToV_mem_frameCoord (P : NormalFramePatch hdim o)
    {x : M} (hx : x ∈ P.frameSet) : P.chartToV x ∈ P.frameCoord := by
  change P.toV (chartAt E P.center x) ∈ P.frameCoord
  exact ⟨chartAt E P.center x, ⟨x, hx, rfl⟩, rfl⟩

theorem NormalFramePatch.chartFromV_mem_frameSet (P : NormalFramePatch hdim o)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ P.frameCoord) :
    P.chartFromV u ∈ P.frameSet := by
  rcases hu with ⟨e, ⟨x, hx, rfl⟩, rfl⟩
  have h : P.chartFromV (P.chartToV x) = x := P.chartFromV_chartToV hx
  change P.chartFromV (P.toV (chartAt E P.center x)) = x at h
  rwa [h]

theorem NormalFramePatch.chartToV_chartFromV_of_frameCoord (P : NormalFramePatch hdim o)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ P.frameCoord) :
    P.chartToV (P.chartFromV u) = u := by
  rcases hu with ⟨e, ⟨x, hx, rfl⟩, rfl⟩
  have h : P.chartFromV (P.chartToV x) = x := P.chartFromV_chartToV hx
  change P.chartFromV (P.toV (chartAt E P.center x)) = x at h
  change P.toV (chartAt E P.center (P.chartFromV (P.toV (chartAt E P.center x)))) =
    P.toV (chartAt E P.center x)
  rw [h]

theorem NormalFramePatch.contMDiffOn_chartFromV_frameCoord (P : NormalFramePatch hdim o) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) ∞
      P.chartFromV P.frameCoord := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (chartAt E P.center).symm (chartAt E P.center).target :=
    contMDiffOn_chart_symm
  have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) ∞
      P.toV.symm P.frameCoord :=
    P.toV.symm.contDiff.contMDiff.contMDiffOn
  have hEq : P.chartFromV = (chartAt E P.center).symm ∘ P.toV.symm := rfl
  rw [hEq]
  refine h1.comp h2 fun u hu ↦ ?_
  rcases hu with ⟨e, ⟨x, hx, rfl⟩, rfl⟩
  change P.toV.symm (P.toV (chartAt E P.center x)) ∈ (chartAt E P.center).target
  rw [P.toV.symm_apply_apply]
  exact (chartAt E P.center).map_source (P.frameSet_subset_chart hx)

theorem NormalFramePatch.snd_mem_frameSet_of_mem_dom (P : NormalFramePatch hdim o)
    {x y : M} (h : (y, x) ∈ P.dom) : x ∈ P.frameSet := by
  rcases (P.mem_dom_iff (y, x)).mp h with ⟨hy, v, hv, hxv⟩
  change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
  rw [← hxv]
  exact P.exp_mapsTo y hy v hv

end

end PaperLib

namespace TauCeti

open PaperLib (NormalFramePatch)

section ManifoldCoverAndParametrix

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

theorem frameOrthonormalBasis_eq_frameBasisAt (P : NormalFramePatch hdim o)
    {x : M} (hx : x ∈ P.frameSet) :
    frameOrthonormalBasis P.isLocalFrame P.orthonormal hx = P.frameBasisAt hx := by
  change OrthonormalBasis.ofRepr (frameOrthonormalBasis P.isLocalFrame P.orthonormal hx).repr =
    OrthonormalBasis.ofRepr (P.frameBasisAt hx).repr
  congr 1; ext v a
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    frameOrthonormalBasis_apply, NormalFramePatch.frameBasisAt_apply]

/-- Express a kernel `A` in chart coordinates `u ∈ Qx.frameCoord` and `y ∈ Py.frameSet`. -/
def kernelInFrame (Qx Py : NormalFramePatch hdim o)
    (A : (x y : M) → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y)
    (u : EuclideanSpace ℝ (Fin (4 * k))) (y : M) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  @dite _ (u ∈ Qx.frameCoord ∧ y ∈ Py.frameSet) (Classical.propDecidable _)
    (fun h ↦ frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet h.1) h.2 (A (Qx.chartFromV u) y))
    (fun _ ↦ 0)

theorem kernelInFrame_of_mem (Qx Py : NormalFramePatch hdim o)
    (A : (x y : M) → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y)
    {u : EuclideanSpace ℝ (Fin (4 * k))} {y : M}
    (hu : u ∈ Qx.frameCoord) (hy : y ∈ Py.frameSet) :
    kernelInFrame Qx Py A u y =
      frameKernelCoord Qx Py (Qx.chartFromV_mem_frameSet hu) hy (A (Qx.chartFromV u) y) := by
  classical
  unfold kernelInFrame
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hu, hy⟩)

theorem kernelInFrame_of_not_mem (Qx Py : NormalFramePatch hdim o)
    (A : (x y : M) → FormKernelFiber 𝓘(ℝ, E) (2 * k) x y)
    {u : EuclideanSpace ℝ (Fin (4 * k))} {y : M}
    (h : ¬ (u ∈ Qx.frameCoord ∧ y ∈ Py.frameSet)) :
    kernelInFrame Qx Py A u y = 0 := by
  simp [kernelInFrame, h]

/-- Local smoothness criterion for rough `p`-forms via local orthonormal frames:
if around every `x₀ : M` there is a normal frame patch `P` with `x₀ ∈ P.frameSet` on which
`formToExtFrame P.frame p α` is `C^n` at `x₀` (`n ≤ ∞`), then
`IsSmoothForm 𝓘(ℝ, E) n α`. -/
theorem isSmoothForm_of_forall_frame {p : ℕ} {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {α : RoughForm 𝓘(ℝ, E) M ℝ p}
    (hloc : ∀ x₀ : M, ∃ P : NormalFramePatch hdim o, x₀ ∈ P.frameSet ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) n
        (formToExtFrame P.frame p α) x₀) :
    IsSmoothForm 𝓘(ℝ, E) n α := by
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  obtain ⟨P, hx₀, hα_sm⟩ := hloc x₀
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hbase : e.baseSet ∈ 𝓝 x₀ :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  have hfr : P.frameSet ∈ 𝓝 x₀ := P.isOpen_frameSet.mem_nhds hx₀
  have hcoeff : ∀ (i : Fin p) (a : Fin (4 * k)),
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n
        (fun y ↦ ⟪P.frame a y, e.symmL ℝ y (v i)⟫_ℝ) x₀ := fun i a ↦ by
    have hFa : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y ↦ TotalSpace.mk' E
          (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) y (P.frame a y)) x₀ :=
      (P.isLocalFrame.contMDiffOn a).contMDiffAt hfr
    have hvi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y ↦ TotalSpace.mk' E (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) y
          (e.symmL ℝ y (v i))) x₀ := by
      rw [contMDiffAt_section_iff]
      refine (contMDiffAt_const (c := v i)).congr_of_eventuallyEq ?_
      filter_upwards [hbase] with y hy
      change (e ⟨y, e.symmL ℝ y (v i)⟩).2 = v i
      rw [e.symmL_apply hy, e.apply_mk_symm hy]
    have hinner := ContMDiffAt.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
      (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) hFa hvi
    exact hinner.of_le hn
  have hcoord : ∀ (f : Fin p → Fin (4 * k)),
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n
        (fun y ↦ α y (fun i ↦ P.frame (f i) y)) x₀ := fun f ↦ by
    by_cases hinj : Function.Injective f
    · let S : Finset (Fin (4 * k)) := Finset.univ.image f
      have hScard : S.card = p := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let s₀ : Set.powersetCard (Fin (4 * k)) p := ⟨S, hScard⟩
      let u := Set.powersetCard.ofFinEmbEquiv.symm s₀
      have hrange : Set.range u = Set.range f := by
        ext a; rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
        change a ∈ S ↔ a ∈ Set.range f
        simp [S]
      have hσ_ex : ∃ σ : Equiv.Perm (Fin p), f = u ∘ σ := by
        have hmem : ∀ i, ∃ j, u j = f i := fun i ↦ by
          have hi : f i ∈ Set.range u := by rw [hrange]; exact Set.mem_range_self i
          exact hi
        choose g hg using hmem
        have hginj : Function.Injective g := fun i₁ i₂ h ↦
          hinj (by rw [← hg i₁, ← hg i₂, h])
        exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
          funext fun i ↦ (hg i).symm⟩
      obtain ⟨σ, hσ⟩ := hσ_ex
      have hsm_s : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n
          (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ⟪extBasis s₀.1, formToExtFrame P.frame p α y⟫_ℝ) x₀ :=
        contMDiffAt_const.mul ((innerSL ℝ (extBasis s₀.1)).contDiff.contMDiff.contMDiffAt.comp
          x₀ hα_sm)
      refine hsm_s.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [inner_extBasis_left, formToExtFrame_apply_coord]
      split_ifs with hS
      · rw [hσ]
        have hperm := (α y).toAlternatingMap.map_perm (fun j ↦ P.frame (u j) y) σ
        change α y (fun i ↦ P.frame (u (σ i)) y) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * α y (fun j ↦ P.frame (u j) y)
        simpa [Function.comp_def, Units.smul_def, zsmul_eq_mul] using hperm
      · exact False.elim (hS s₀.2)
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ?_)
      exact ContinuousAlternatingMap.map_eq_zero_of_eq (α y) _ (by simp [hij]) hne
  have hsum_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n
      (fun y ↦ ∑ f : Fin p → Fin (4 * k),
        (∏ i : Fin p, ⟪P.frame (f i) y, e.symmL ℝ y (v i)⟫_ℝ) *
          α y (fun i ↦ P.frame (f i) y)) x₀ := by
    have hsum : ∀ (s : Finset (Fin p → Fin (4 * k))) (F : _ → M → ℝ),
        (∀ f ∈ s, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (F f) x₀) →
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (fun y ↦ ∑ f ∈ s, F f y) x₀ := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simpa using contMDiffAt_const
      | insert a s ha ih =>
        exact ((hF a (by simp)).add (ih fun f hf ↦ hF f (by simp [hf]))).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ Finset.sum_insert (f := fun f ↦ F f y) ha)
    have hprod : ∀ (s : Finset (Fin p)) (G : Fin p → M → ℝ),
        (∀ i ∈ s, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (G i) x₀) →
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (fun y ↦ ∏ i ∈ s, G i y) x₀ := by
      intro s G hG
      induction s using Finset.induction_on with
      | empty => simpa using contMDiffAt_const
      | insert a s ha ih =>
        exact ((hG a (by simp)).mul (ih fun i hi ↦ hG i (by simp [hi]))).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ Finset.prod_insert (f := fun i ↦ G i y) ha)
    exact hsum Finset.univ _ fun f _ ↦
      (hprod Finset.univ _ fun i _ ↦ hcoeff i (f i)).mul (hcoord f)
  refine hsum_sm.congr_of_eventuallyEq ?_
  filter_upwards [hfr] with y hy
  have hv_eq : (e.symmL ℝ y ∘ v) = fun i ↦ ∑ a : Fin (4 * k),
      ⟪P.frame a y, e.symmL ℝ y (v i)⟫_ℝ • P.frame a y := funext fun i ↦ by
    simpa only [Function.comp_apply, NormalFramePatch.frameBasisAt_apply] using
      ((P.frameBasisAt hy).sum_repr' (e.symmL ℝ y (v i))).symm
  conv_lhs => rw [hv_eq]
  rw [ContinuousAlternatingMap.map_sum_finset]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [ContinuousAlternatingMap.map_smul_univ]; rfl

end ManifoldCoverAndParametrix

end TauCeti

end
