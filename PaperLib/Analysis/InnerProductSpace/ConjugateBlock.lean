/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.CowenDouglas
public import PaperLib.Analysis.InnerProductSpace.StrictPositiveForm
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conjugate Bi-Geometric Block Operators and Explicit Hamiltonian Inversion

Theory of conjugate bi-geometric upper-triangular `2 × 2` block operators
`blockOp A C 0 (A†)` with `A† ∈ B_1(O_δ)` and pointwise strictly positive `C`, diagonal phase
unitary `hamiltonianPhaseUnitary`, explicit two-sided block inverse `conjugateBlockInv`, and
unitary reduction of `-i • T⁻¹` to a Hamiltonian operator matrix `blockOp K Q P (-K†)` with
`0 ≤ P` and `0 ≤ Q`.

## Main declarations

* `PaperLib.ContinuousLinearMap.HasConjugateBiGeometricForm`,
  `PaperLib.ContinuousLinearMap.hasConjugateBiGeometricForm_iff`,
  `PaperLib.ContinuousLinearMap.hasConjugateBiGeometricForm_blockOp`,
  `PaperLib.ContinuousLinearMap.hasConjugateBiGeometricForm_unitary_conj_iff`: conjugate
  bi-geometric block form, upper-triangular construction, and unitary invariance.
* `PaperLib.ContinuousLinearMap.hamiltonianPhaseUnitary`,
  `PaperLib.ContinuousLinearMap.hamiltonianPhaseUnitary_apply`,
  `PaperLib.ContinuousLinearMap.hamiltonianPhaseUnitary_symm_apply`,
  `PaperLib.ContinuousLinearMap.toContinuousLinearMap_hamiltonianPhaseUnitary`,
  `PaperLib.ContinuousLinearMap.toContinuousLinearMap_hamiltonianPhaseUnitary_symm`,
  `PaperLib.ContinuousLinearMap.hamiltonianPhaseUnitary_conj_neg_I_smul_blockOp`: diagonal phase
  unitary `diag(i I, I)` and conjugation of `-i • [[L, -Q], [P, L†]]`.
* `PaperLib.ContinuousLinearMap.conjugateBlockP`,
  `PaperLib.ContinuousLinearMap.conjugateBlockL`,
  `PaperLib.ContinuousLinearMap.conjugateBlockQ`,
  `PaperLib.ContinuousLinearMap.conjugateBlockInv`,
  `PaperLib.ContinuousLinearMap.conjugateBlockP_nonneg`,
  `PaperLib.ContinuousLinearMap.conjugateBlockL_comp_self`,
  `PaperLib.ContinuousLinearMap.conjugateBlockL_apply_map`,
  `PaperLib.ContinuousLinearMap.self_comp_conjugateBlockL`,
  `PaperLib.ContinuousLinearMap.adjoint_comp_conjugateBlockP`,
  `PaperLib.ContinuousLinearMap.conjugateBlockP_comp_self`,
  `PaperLib.ContinuousLinearMap.conjugateBlockQ_nonneg`,
  `PaperLib.ContinuousLinearMap.blockOp_comp_conjugateBlockInv`,
  `PaperLib.ContinuousLinearMap.conjugateBlockInv_comp_blockOp`,
  `PaperLib.ContinuousLinearMap.isUnit_blockOp_conjugate`,
  `PaperLib.ContinuousLinearMap.ringInverse_blockOp_conjugate`,
  `PaperLib.ContinuousLinearMap.hamiltonianPhaseUnitary_conj_neg_I_smul_inv_blockOp`,
  `PaperLib.ContinuousLinearMap.exists_hamiltonian_reduction_of_isCowenDouglas`: explicit
  block inversion and Hamiltonian reduction.
* `PaperLib.ContinuousLinearMap.hasConjugateBiGeometricForm_shift_block`,
  `PaperLib.ContinuousLinearMap.not_hasConjugateBiGeometricForm_zero_finTwo`: concrete
  shift-block positive witness and finite-dimensional negative witness.
-/

public section

noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Conjugate bi-geometric form -/

section

variable {H H' H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- A bounded operator `T` on a complete complex Hilbert space `H` has a *conjugate bi-geometric
form* if there exist a nontrivial closed subspace `M` (`M ≠ ⊥`, `M ≠ ⊤`), `δ > 0`, and
`T₁ : M →L[ℂ] M`, `T₁₂ : Mᗮ →L[ℂ] M`, `T₂ : Mᗮ →L[ℂ] Mᗮ` such that under
`H ≃ₗᵢ[ℂ] WithLp 2 (M × Mᗮ)`, `T` corresponds to `blockOp T₁ T₁₂ 0 T₂` with
`T₁† ∈ B_1(O_δ)` and `T₂ ∈ B_1(O_δ)`. -/
def HasConjugateBiGeometricForm (T : H →L[ℂ] H) : Prop :=
  ∃ (M : ClosedSubmodule ℂ H) (δ : ℝ)
    (T₁ : M →L[ℂ] M) (T₁₂ : (M.toSubmodule)ᗮ →L[ℂ] M)
    (T₂ : (M.toSubmodule)ᗮ →L[ℂ] (M.toSubmodule)ᗮ),
    M ≠ ⊥ ∧ M ≠ ⊤ ∧ 0 < δ ∧
    (M.toSubmodule.orthogonalDecomposition : H →L[ℂ] _) ∘L T ∘L
      (M.toSubmodule.orthogonalDecomposition.symm : _ →L[ℂ] H) = blockOp T₁ T₁₂ 0 T₂ ∧
    IsCowenDouglas 1 (Metric.ball 0 δ) (T₁†) ∧
    IsCowenDouglas 1 (Metric.ball 0 δ) T₂

/-- Equational characterization of `HasConjugateBiGeometricForm`. -/
@[grind =]
theorem hasConjugateBiGeometricForm_iff {T : H →L[ℂ] H} :
    HasConjugateBiGeometricForm T ↔
      ∃ (M : ClosedSubmodule ℂ H) (δ : ℝ)
        (T₁ : M →L[ℂ] M) (T₁₂ : (M.toSubmodule)ᗮ →L[ℂ] M)
        (T₂ : (M.toSubmodule)ᗮ →L[ℂ] (M.toSubmodule)ᗮ),
        M ≠ ⊥ ∧ M ≠ ⊤ ∧ 0 < δ ∧
        (M.toSubmodule.orthogonalDecomposition : H →L[ℂ] _) ∘L T ∘L
          (M.toSubmodule.orthogonalDecomposition.symm : _ →L[ℂ] H) =
            blockOp T₁ T₁₂ 0 T₂ ∧
        IsCowenDouglas 1 (Metric.ball 0 δ) (T₁†) ∧
        IsCowenDouglas 1 (Metric.ball 0 δ) T₂ := Iff.rfl

private lemma adjoint_conj_lie {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (u : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    ((u : E →L[ℂ] F) ∘L A ∘L (u.symm : F →L[ℂ] E))† =
      (u : E →L[ℂ] F) ∘L A† ∘L (u.symm : F →L[ℂ] E) := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  change ⟪u ((A†) (u.symm x)), y⟫_ℂ = ⟪x, u (A (u.symm y))⟫_ℂ
  rw [← u.apply_symm_apply y, u.inner_map_map, adjoint_inner_left, ← u.inner_map_map,
    u.apply_symm_apply, u.apply_symm_apply]

private lemma starProjection_eq_of_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] {u a b : E}
    (ha : a ∈ K) (hb : b ∈ Kᗮ) (hsum : a + b = u) : K.starProjection u = a := by
  rw [← hsum, map_add, K.starProjection_eq_self_iff.mpr ha,
    (Submodule.starProjection_apply_eq_zero_iff K).mpr hb, add_zero]

/-- An upper-triangular block operator `blockOp A C 0 B` on `WithLp 2 (H₁ × H₂)` with
nontrivial factors, `A† ∈ B_1(O_δ)`, and `B ∈ B_1(O_δ)` has a conjugate bi-geometric
form. -/
theorem hasConjugateBiGeometricForm_blockOp [Nontrivial H₁] [Nontrivial H₂]
    {δ : ℝ} (hδ : 0 < δ) {A : H₁ →L[ℂ] H₁} (C : H₂ →L[ℂ] H₁)
    {B : H₂ →L[ℂ] H₂}
    (hA : IsCowenDouglas 1 (Metric.ball 0 δ) (A†))
    (hB : IsCowenDouglas 1 (Metric.ball 0 δ) B) :
    HasConjugateBiGeometricForm (blockOp A C 0 B) := by
  let Msub : Submodule ℂ (WithLp 2 (H₁ × H₂)) :=
    LinearMap.range ((WithLp.inlL 2 ℂ H₁ H₂) : H₁ →ₗ[ℂ] WithLp 2 (H₁ × H₂))
  have hMsub_mem (x : WithLp 2 (H₁ × H₂)) : x ∈ Msub ↔ x.snd = 0 :=
    ⟨fun ⟨_, hx⟩ ↦ hx ▸ rfl,
      fun hx ↦ ⟨x.fst, WithLp.ofLp_injective 2 <| Prod.ext rfl hx.symm⟩⟩
  have hMsub_orth (x : WithLp 2 (H₁ × H₂)) : x ∈ Msubᗮ ↔ x.fst = 0 := by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h ↦ ?_, fun hx y hy ↦ ?_⟩
    · have h0 := h (WithLp.toLp 2 (x.fst, (0 : H₂))) ((hMsub_mem _).mpr rfl)
      rw [WithLp.prod_inner_apply] at h0; simp only [inner_zero_left, add_zero] at h0
      exact inner_self_eq_zero.mp h0
    · have hy2 : y.ofLp.2 = 0 := (hMsub_mem y).mp hy; have hx1 : x.ofLp.1 = 0 := hx
      rw [WithLp.prod_inner_apply, hy2, hx1, inner_zero_right, inner_zero_left, add_zero]
  have hMclosed : IsClosed (Msub : Set (WithLp 2 (H₁ × H₂))) := by
    rw [show (Msub : Set (WithLp 2 (H₁ × H₂))) =
        (WithLp.sndL 2 ℂ H₁ H₂) ⁻¹' {(0 : H₂)} by
      ext x; exact hMsub_mem x]
    exact isClosed_singleton.preimage (WithLp.sndL 2 ℂ H₁ H₂).continuous
  let M : ClosedSubmodule ℂ (WithLp 2 (H₁ × H₂)) := ⟨Msub, hMclosed⟩
  let e₁ : H₁ ≃ₗᵢ[ℂ] M :=
    { toFun := fun x₁ ↦ ⟨WithLp.toLp 2 (x₁, 0), (hMsub_mem _).mpr rfl⟩
      invFun := fun y ↦ y.1.fst
      map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext <| WithLp.ofLp_injective 2 <|
        Prod.ext rfl ((hMsub_mem y.1).mp y.2).symm
      norm_map' := fun x₁ ↦ WithLp.norm_toLp_fst 2 H₁ H₂ x₁ }
  let e₂ : H₂ ≃ₗᵢ[ℂ] (M.toSubmodule)ᗮ :=
    { toFun := fun x₂ ↦ ⟨WithLp.toLp 2 (0, x₂), (hMsub_orth _).mpr rfl⟩
      invFun := fun y ↦ y.1.snd
      map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective 2 (by simp))
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext <| WithLp.ofLp_injective 2 <|
        Prod.ext ((hMsub_orth y.1).mp y.2).symm rfl
      norm_map' := fun x₂ ↦ WithLp.norm_toLp_snd 2 H₁ H₂ x₂ }
  let T₁ : M →L[ℂ] M := (e₁ : H₁ →L[ℂ] M) ∘L A ∘L (e₁.symm : M →L[ℂ] H₁)
  let T₁₂ : (M.toSubmodule)ᗮ →L[ℂ] M :=
    (e₁ : H₁ →L[ℂ] M) ∘L C ∘L (e₂.symm : _ →L[ℂ] H₂)
  let T₂ : (M.toSubmodule)ᗮ →L[ℂ] (M.toSubmodule)ᗮ :=
    (e₂ : H₂ →L[ℂ] _) ∘L B ∘L (e₂.symm : _ →L[ℂ] H₂)
  have hM_ne_bot : M ≠ ⊥ := fun hbot ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : H₁)
    have hmem : WithLp.toLp 2 (v, (0 : H₂)) ∈ M := (hMsub_mem _).mpr rfl
    rw [hbot] at hmem
    exact hv (by simpa using congrArg WithLp.fst (show WithLp.toLp 2 (v, (0 : H₂)) = 0 from hmem))
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ by
    obtain ⟨w, hw⟩ := exists_ne (0 : H₂)
    exact hw ((hMsub_mem _).mp (show WithLp.toLp 2 ((0 : H₁), w) ∈ M by rw [htop]; trivial))
  have hproj1 (u : WithLp 2 (H₁ × H₂)) :
      (M.toSubmodule.orthogonalProjectionOnto u : WithLp 2 (H₁ × H₂)) =
        WithLp.toLp 2 (u.fst, 0) :=
    starProjection_eq_of_add M.toSubmodule (a := WithLp.toLp 2 (u.fst, 0))
      (b := WithLp.toLp 2 (0, u.snd)) ((hMsub_mem _).mpr rfl) ((hMsub_orth _).mpr rfl)
      (WithLp.ofLp_injective 2 <| Prod.ext (add_zero _) (zero_add _))
  have hproj2 (u : WithLp 2 (H₁ × H₂)) :
      ((M.toSubmodule)ᗮ.orthogonalProjectionOnto u : WithLp 2 (H₁ × H₂)) =
        WithLp.toLp 2 (0, u.snd) :=
    starProjection_eq_of_add (M.toSubmodule)ᗮ (a := WithLp.toLp 2 (0, u.snd))
      (b := WithLp.toLp 2 (u.fst, 0)) ((hMsub_orth _).mpr rfl)
      (by rw [Submodule.orthogonal_orthogonal]; exact (hMsub_mem _).mpr rfl)
      (WithLp.ofLp_injective 2 <| Prod.ext (zero_add _) (add_zero _))
  have hblk : (M.toSubmodule.orthogonalDecomposition : WithLp 2 (H₁ × H₂) →L[ℂ] _) ∘L
      blockOp A C 0 B ∘L
      (M.toSubmodule.orthogonalDecomposition.symm : _ →L[ℂ] WithLp 2 (H₁ × H₂)) =
      blockOp T₁ T₁₂ 0 T₂ := by
    ext z
    have hdecomp : (M.toSubmodule.orthogonalDecomposition.symm z : WithLp 2 (H₁ × H₂)) =
        (z.fst : WithLp 2 (H₁ × H₂)) + (z.snd : WithLp 2 (H₁ × H₂)) := by simp
    have hf1 : (z.fst : WithLp 2 (H₁ × H₂)).snd = 0 := (hMsub_mem z.fst.1).mp z.fst.2
    have hf2 : (z.snd : WithLp 2 (H₁ × H₂)).fst = 0 := (hMsub_orth z.snd.1).mp z.snd.2
    refine WithLp.ofLp_injective 2 <| Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (M.toSubmodule.orthogonalProjectionOnto
          (blockOp A C 0 B (M.toSubmodule.orthogonalDecomposition.symm z)) :
            WithLp 2 (H₁ × H₂)) = (T₁ z.fst + T₁₂ z.snd : M).1
      rw [hproj1, blockOp_apply, WithLp.toLp_fst, hdecomp, WithLp.add_fst, WithLp.add_snd,
        hf1, hf2, add_zero, zero_add]
      exact WithLp.ofLp_injective 2 <| Prod.ext rfl (add_zero 0).symm
    · have hfst : ((M.toSubmodule.orthogonalDecomposition
          (blockOp A C 0 B (M.toSubmodule.orthogonalDecomposition.symm z))).snd :
            WithLp 2 (H₁ × H₂)) =
          WithLp.toLp 2 ((0 : H₁),
            (blockOp A C 0 B (M.toSubmodule.orthogonalDecomposition.symm z)).snd) := by
        rw [Submodule.snd_orthogonalDecomposition_apply, hproj2]
      change ((M.toSubmodule.orthogonalDecomposition
          (blockOp A C 0 B (M.toSubmodule.orthogonalDecomposition.symm z))).snd :
            WithLp 2 (H₁ × H₂)) =
          ((0 : M →L[ℂ] (M.toSubmodule)ᗮ) z.fst + T₂ z.snd : (M.toSubmodule)ᗮ).1
      rw [hfst, blockOp_apply, WithLp.toLp_snd, hdecomp, WithLp.add_snd, hf1, zero_add,
        zero_apply, zero_add]
      exact WithLp.ofLp_injective 2 <| Prod.ext (zero_add 0).symm (zero_add _).symm
  exact ⟨M, δ, T₁, T₁₂, T₂, hM_ne_bot, hM_ne_top, hδ, hblk,
    by rw [adjoint_conj_lie e₁ A]; exact (isCowenDouglas_unitary_conj_iff e₁).mpr hA,
    (isCowenDouglas_unitary_conj_iff e₂).mpr hB⟩

private lemma hasConjugateBiGeometricForm_unitary_conj_of
    {T : H →L[ℂ] H} (U : H ≃ₗᵢ[ℂ] H') (hT : HasConjugateBiGeometricForm T) :
    HasConjugateBiGeometricForm ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) := by
  obtain ⟨M, δ, T₁, T₁₂, T₂, hbot, htop, hδ, hblk, hT₁, hT₂⟩ := hT
  let M'sub : Submodule ℂ H' := M.toSubmodule.map U.toLinearEquiv.toLinearMap
  have hM'closed : IsClosed (M'sub : Set H') := by
    rw [show (M'sub : Set H') = (U.toHomeomorph : H → H') '' (M.toSubmodule : Set H) by
      ext y; simp [M'sub], U.toHomeomorph.isClosed_image]
    exact M.isClosed'
  let M' : ClosedSubmodule ℂ H' := ⟨M'sub, hM'closed⟩
  let u₁ : M ≃ₗᵢ[ℂ] M' :=
    { toFun := fun x ↦ ⟨U x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦
        ⟨U.symm y.1, by obtain ⟨x, hx, hy⟩ := y.2; simpa [← hy] using hx⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add U _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul U _ _)
      left_inv := fun x ↦ Subtype.ext (U.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (U.apply_symm_apply y.1)
      norm_map' := fun x ↦ U.norm_map x.1 }
  let u₂ : (M.toSubmodule)ᗮ ≃ₗᵢ[ℂ] (M'.toSubmodule)ᗮ :=
    { toFun := fun x ↦ ⟨U x.1, by
        rw [Submodule.mem_orthogonal]; rintro _ ⟨v, hv, rfl⟩
        change ⟪U v, U x.1⟫_ℂ = 0; rw [U.inner_map_map]
        exact (Submodule.mem_orthogonal _ _).mp x.2 v hv⟩
      invFun := fun y ↦ ⟨U.symm y.1, by
        rw [Submodule.mem_orthogonal]; intro v hv
        have := (Submodule.mem_orthogonal _ _).mp y.2 (U v) ⟨v, hv, rfl⟩
        simpa [U.inner_map_eq_flip] using this⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add U _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul U _ _)
      left_inv := fun x ↦ Subtype.ext (U.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (U.apply_symm_apply y.1)
      norm_map' := fun x ↦ U.norm_map x.1 }
  let S₁ : M' →L[ℂ] M' := (u₁ : M →L[ℂ] M') ∘L T₁ ∘L (u₁.symm : M' →L[ℂ] M)
  let S₁₂ : (M'.toSubmodule)ᗮ →L[ℂ] M' :=
    (u₁ : M →L[ℂ] M') ∘L T₁₂ ∘L
      (u₂.symm : (M'.toSubmodule)ᗮ →L[ℂ] (M.toSubmodule)ᗮ)
  let S₂ : (M'.toSubmodule)ᗮ →L[ℂ] (M'.toSubmodule)ᗮ :=
    (u₂ : _ →L[ℂ] _) ∘L T₂ ∘L (u₂.symm : _ →L[ℂ] _)
  have hM'_ne_bot : M' ≠ ⊥ := fun h0 ↦ hbot <| by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem M⟩
    have hmem : U x ∈ M' := ⟨x, hx, rfl⟩
    rw [h0] at hmem; exact U.injective (hmem.trans (map_zero U).symm)
  have hM'_ne_top : M' ≠ ⊤ := fun h1 ↦ htop <| by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨v, hv, hvx⟩ := (show U x ∈ M' by rw [h1]; trivial); rwa [← U.injective hvx]
  let decM : H →L[ℂ] WithLp 2 (M × (M.toSubmodule)ᗮ) :=
    M.toSubmodule.orthogonalDecomposition.toContinuousLinearEquiv.toContinuousLinearMap
  let decM' : H' →L[ℂ] WithLp 2 (M' × (M'.toSubmodule)ᗮ) :=
    M'.toSubmodule.orthogonalDecomposition.toContinuousLinearEquiv.toContinuousLinearMap
  let decMsymm : WithLp 2 (M × (M.toSubmodule)ᗮ) →L[ℂ] H :=
    M.toSubmodule.orthogonalDecomposition.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let decM'symm : WithLp 2 (M' × (M'.toSubmodule)ᗮ) →L[ℂ] H' :=
    M'.toSubmodule.orthogonalDecomposition.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomm : decM' ∘L (U : H →L[ℂ] H') =
      blockOp (u₁ : M →L[ℂ] M') 0 0 (u₂ : _ →L[ℂ] _) ∘L decM := by
    ext x
    let p₁ : M := M.toSubmodule.orthogonalProjectionOnto x
    let p₂ : (M.toSubmodule)ᗮ := (M.toSubmodule)ᗮ.orthogonalProjectionOnto x
    have hx_sum : (p₁ : H) + (p₂ : H) = x := by
      simpa only [Submodule.starProjection_apply] using
        M.toSubmodule.starProjection_add_starProjection_orthogonal x
    have hUx : (u₁ p₁ : H') + (u₂ p₂ : H') = U x := by
      change U p₁.1 + U p₂.1 = U x; rw [← map_add, hx_sum]
    have h1 : (M'.toSubmodule.orthogonalProjectionOnto (U x) : H') = (u₁ p₁ : H') :=
      starProjection_eq_of_add M'.toSubmodule (u₁ p₁).2 (u₂ p₂).2 hUx
    have h2 : ((M'.toSubmodule)ᗮ.orthogonalProjectionOnto (U x) : H') = (u₂ p₂ : H') :=
      starProjection_eq_of_add (M'.toSubmodule)ᗮ (u₂ p₂).2
        (by rw [Submodule.orthogonal_orthogonal]; exact (u₁ p₁).2)
        ((add_comm (u₂ p₂ : H') (u₁ p₁ : H')).trans hUx)
    refine WithLp.ofLp_injective 2 <| Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [WithLp.ofLp_fst, comp_apply, comp_apply]
      change ((M'.toSubmodule.orthogonalDecomposition (U x)).fst : H') =
        (u₁ (M.toSubmodule.orthogonalDecomposition x).fst + 0 : M').1
      rw [Submodule.fst_orthogonalDecomposition_apply, Submodule.fst_orthogonalDecomposition_apply,
        h1, add_zero]
    · rw [WithLp.ofLp_snd, comp_apply, comp_apply]
      change ((M'.toSubmodule.orthogonalDecomposition (U x)).snd : H') =
        (0 + u₂ (M.toSubmodule.orthogonalDecomposition x).snd : (M'.toSubmodule)ᗮ).1
      rw [Submodule.snd_orthogonalDecomposition_apply, Submodule.snd_orthogonalDecomposition_apply,
        h2, zero_add]
  have hcomm_symm : (U.symm : H' →L[ℂ] H) ∘L decM'symm =
      decMsymm ∘L blockOp (u₁.symm : M' →L[ℂ] M) 0 0 (u₂.symm : _ →L[ℂ] _) := by
    ext z
    change U.symm ((z.fst : H') + (z.snd : H')) =
      ((u₁.symm z.fst + 0 : M) : H) + ((0 + u₂.symm z.snd : (M.toSubmodule)ᗮ) : H)
    rw [map_add, add_zero, zero_add]; rfl
  have hS_blk :
      decM' ∘L ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) ∘L decM'symm =
      blockOp S₁ S₁₂ 0 S₂ := by
    calc decM' ∘L ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) ∘L decM'symm
        = (decM' ∘L (U : H →L[ℂ] H')) ∘L T ∘L
            ((U.symm : H' →L[ℂ] H) ∘L decM'symm) := by
          simp only [comp_assoc]
      _ = blockOp (u₁ : M →L[ℂ] M') 0 0 (u₂ : _ →L[ℂ] _) ∘L
            blockOp T₁ T₁₂ 0 T₂ ∘L
            blockOp (u₁.symm : M' →L[ℂ] M) 0 0 (u₂.symm : _ →L[ℂ] _) := by
          rw [hcomm, hcomm_symm,
            ← show decM ∘L T ∘L decMsymm = blockOp T₁ T₁₂ 0 T₂ from hblk]
          simp only [comp_assoc]
      _ = blockOp S₁ S₁₂ 0 S₂ := by
          simp only [blockOp_comp_blockOp, zero_comp, comp_zero, add_zero, zero_add,
            S₁, S₁₂, S₂]
  exact ⟨M', δ, S₁, S₁₂, S₂, hM'_ne_bot, hM'_ne_top, hδ, hS_blk,
    by rw [adjoint_conj_lie u₁ T₁]; exact (isCowenDouglas_unitary_conj_iff u₁).mpr hT₁,
    (isCowenDouglas_unitary_conj_iff u₂).mpr hT₂⟩

/-- Having a conjugate bi-geometric form is invariant under unitary equivalence. -/
theorem hasConjugateBiGeometricForm_unitary_conj_iff {T : H →L[ℂ] H} (U : H ≃ₗᵢ[ℂ] H') :
    HasConjugateBiGeometricForm ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) ↔
      HasConjugateBiGeometricForm T := by
  refine ⟨fun h ↦ ?_, hasConjugateBiGeometricForm_unitary_conj_of U⟩
  have h' := hasConjugateBiGeometricForm_unitary_conj_of U.symm h
  have hEq : (U.symm : H' →L[ℂ] H) ∘L
      ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) ∘L
      (U.symm.symm : H →L[ℂ] H') = T := by
    ext x; simp
  rwa [hEq] at h'

end

/-! ### Diagonal phase unitary and explicit conjugate-block inversion -/

section

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The diagonal phase unitary `S = diag(i I, I)` on `WithLp 2 (H × H)`. -/
@[expose]
def hamiltonianPhaseUnitary : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun x := WithLp.toLp 2 (Complex.I • x.fst, x.snd)
  invFun x := WithLp.toLp 2 ((-Complex.I) • x.fst, x.snd)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext (smul_add _ _ _) rfl
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext (smul_comm _ _ _) rfl
  left_inv x := WithLp.ofLp_injective 2 <| Prod.ext (by simp [smul_smul]) rfl
  right_inv x := WithLp.ofLp_injective 2 <| Prod.ext (by simp [smul_smul]) rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (Complex.I • x.fst, x.snd)‖ = ‖x‖
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change Real.sqrt (‖Complex.I • x.fst‖ ^ 2 + ‖x.snd‖ ^ 2) =
      Real.sqrt (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2)
    rw [norm_smul, Complex.norm_I, one_mul]

variable {H}

@[simp, grind =]
theorem hamiltonianPhaseUnitary_apply (x : WithLp 2 (H × H)) :
    hamiltonianPhaseUnitary H x = WithLp.toLp 2 (Complex.I • x.fst, x.snd) := rfl

@[simp, grind =]
theorem hamiltonianPhaseUnitary_symm_apply (x : WithLp 2 (H × H)) :
    (hamiltonianPhaseUnitary H).symm x = WithLp.toLp 2 ((-Complex.I) • x.fst, x.snd) := rfl

/-- Underlying continuous linear map of `hamiltonianPhaseUnitary H`. -/
theorem toContinuousLinearMap_hamiltonianPhaseUnitary :
    (hamiltonianPhaseUnitary H : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) =
      blockOp (Complex.I • (1 : H →L[ℂ] H)) 0 0 1 := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

/-- Underlying continuous linear map of `(hamiltonianPhaseUnitary H).symm`. -/
theorem toContinuousLinearMap_hamiltonianPhaseUnitary_symm :
    ((hamiltonianPhaseUnitary H).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) =
      blockOp ((-Complex.I) • (1 : H →L[ℂ] H)) 0 0 1 := by
  ext x; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

/-- Conjugating `-i • [[L, -Q], [P, L†]]` by `S = diag(i I, I)` yields `[[K, Q], [P, -K†]]`
with `K = -i • L`. -/
theorem hamiltonianPhaseUnitary_conj_neg_I_smul_blockOp [CompleteSpace H] (L Q P : H →L[ℂ] H) :
    ((hamiltonianPhaseUnitary H).symm : _ →L[ℂ] _) ∘L
        ((-Complex.I) • blockOp L (-Q) P (L†)) ∘L
        (hamiltonianPhaseUnitary H : _ →L[ℂ] _) =
      blockOp ((-Complex.I) • L) Q P (-((-Complex.I) • L)†) := by
  have hKadj : -((-Complex.I) • L)† = (-Complex.I) • L† := by
    rw [map_smulₛₗ, starRingEnd_apply, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      neg_smul]
  rw [hKadj]; ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
    simp [hamiltonianPhaseUnitary_symm_apply, hamiltonianPhaseUnitary_apply, smul_add, smul_smul,
      map_smul, add_comm]

section

/-- The `(2, 1)` block `P = d⁻¹ • (e ⊗ e)` of the explicit inverse of
`blockOp A C 0 (A†)`. -/
@[expose]
def conjugateBlockP (C : H →L[ℂ] H) (e : H) : H →L[ℂ] H :=
  ((RCLike.re ⟪C e, e⟫_ℂ : ℂ)⁻¹) • InnerProductSpace.rankOne ℂ e e

/-- `0 ≤ conjugateBlockP C e` whenever `0 < re ⟪C e, e⟫_ℂ`. -/
theorem conjugateBlockP_nonneg {C : H →L[ℂ] H} {e : H} (hd : 0 < RCLike.re ⟪C e, e⟫_ℂ) :
    0 ≤ conjugateBlockP C e := by
  dsimp [conjugateBlockP]
  rw [nonneg_iff_isPositive, ← Complex.ofReal_inv]
  refine (InnerProductSpace.isPositive_rankOne_self e).smul_of_nonneg ?_
  rw [Complex.le_def]; exact ⟨by simpa using inv_nonneg.mpr hd.le, by simp⟩

private lemma comp_conjugateBlockP {C : H →L[ℂ] H} (e : H) :
    C ∘L conjugateBlockP C e =
      ((RCLike.re ⟪C e, e⟫_ℂ : ℂ)⁻¹) • InnerProductSpace.rankOne ℂ (C e) e := by
  ext x; simp [conjugateBlockP, InnerProductSpace.rankOne_apply, map_smul]

private lemma conjugateBlockP_comp_pos {C : H →L[ℂ] H} (hC : 0 ≤ C) (e : H) :
    conjugateBlockP C e ∘L C =
      ((RCLike.re ⟪C e, e⟫_ℂ : ℂ)⁻¹) • InnerProductSpace.rankOne ℂ e (C e) := by
  have hsym := (nonneg_iff_isPositive.mp hC).isSymmetric
  ext x; simp [conjugateBlockP, InnerProductSpace.rankOne_apply, hsym]

private lemma inner_eq_re_of_nonneg {C : H →L[ℂ] H} (hC : 0 ≤ C) (e : H) :
    ⟪e, C e⟫_ℂ = (RCLike.re ⟪C e, e⟫_ℂ : ℂ) := by
  have hsym := (nonneg_iff_isPositive.mp hC).isSymmetric
  have h1 : ⟪e, C e⟫_ℂ = ⟪C e, e⟫_ℂ := (hsym e e).symm
  rw [h1]; exact (hsym.coe_re_inner_apply_self e).symm

variable [CompleteSpace H]

/-- The `(1, 1)` block `L = A_L ∘L (1 - d⁻¹ • (C e ⊗ e))` of the explicit inverse of
`blockOp A C 0 (A†)`, where `d = re ⟪C e, e⟫_ℂ`. -/
@[expose]
def conjugateBlockL (A C : H →L[ℂ] H) (e : H) : H →L[ℂ] H :=
  canonicalLeftInverse A ∘L
    (1 - ((RCLike.re ⟪C e, e⟫_ℂ : ℂ)⁻¹) • InnerProductSpace.rankOne ℂ (C e) e)

/-- The negated `(1, 2)` block `Q = L ∘L C ∘L L†` of the explicit inverse of
`blockOp A C 0 (A†)`. -/
@[expose]
def conjugateBlockQ (A C : H →L[ℂ] H) (e : H) : H →L[ℂ] H :=
  conjugateBlockL A C e ∘L C ∘L (conjugateBlockL A C e)†

/-- The explicit inverse candidate `F = [[L, -Q], [P, L†]]` for `blockOp A C 0 (A†)`. -/
@[expose]
def conjugateBlockInv (A C : H →L[ℂ] H) (e : H) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  blockOp (conjugateBlockL A C e) (-conjugateBlockQ A C e)
    (conjugateBlockP C e) ((conjugateBlockL A C e)†)

/-- `conjugateBlockL A C e` is a left inverse of `A`. -/
theorem conjugateBlockL_comp_self {A C : H →L[ℂ] H} {e : H}
    (hsurj : LinearMap.range ((A†) : H →ₗ[ℂ] H) = ⊤) (he_ker : (A†) e = 0) :
    conjugateBlockL A C e ∘L A = 1 := by
  ext x
  have hinner : ⟪e, A x⟫_ℂ = 0 := by rw [← adjoint_inner_left, he_ker, inner_zero_left]
  simp only [conjugateBlockL, comp_apply, sub_apply, one_apply_eq_self, smul_apply,
    InnerProductSpace.rankOne_apply, hinner, zero_smul, smul_zero, sub_zero]
  exact DFunLike.congr_fun (canonicalLeftInverse_comp_self hsurj) x

/-- `conjugateBlockL A C e` annihilates `C e`. -/
theorem conjugateBlockL_apply_map {A C : H →L[ℂ] H} {e : H}
    (hC : 0 ≤ C) (hd : 0 < RCLike.re ⟪C e, e⟫_ℂ) : conjugateBlockL A C e (C e) = 0 := by
  have hd_ne : (RCLike.re ⟪C e, e⟫_ℂ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show conjugateBlockL A C e = canonicalLeftInverse A ∘L
      (1 - ((RCLike.re ⟪C e, e⟫_ℂ : ℂ)⁻¹) • InnerProductSpace.rankOne ℂ (C e) e) from rfl,
    comp_apply, sub_apply, one_apply_eq_self, smul_apply,
    InnerProductSpace.rankOne_apply, inner_eq_re_of_nonneg hC e, smul_smul,
    inv_mul_cancel₀ hd_ne, one_smul, sub_self, map_zero]

/-- Explicit formula `A ∘L L = 1 - d⁻¹ • (C e ⊗ e)`. -/
theorem self_comp_conjugateBlockL {A C : H →L[ℂ] H} {e : H}
    (hsurj : LinearMap.range ((A†) : H →ₗ[ℂ] H) = ⊤)
    (he : ‖e‖ = 1) (hker : LinearMap.ker ((A†) : H →ₗ[ℂ] H) = ℂ ∙ e)
    (hC : 0 ≤ C) (hd : 0 < RCLike.re ⟪C e, e⟫_ℂ) :
    A ∘L conjugateBlockL A C e =
      1 - ((RCLike.re ⟪C e, e⟫_ℂ : ℂ)⁻¹) • InnerProductSpace.rankOne ℂ (C e) e := by
  have hd_ne : (RCLike.re ⟪C e, e⟫_ℂ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show conjugateBlockL A C e = canonicalLeftInverse A ∘L
      (1 - ((RCLike.re ⟪C e, e⟫_ℂ : ℂ)⁻¹) • InnerProductSpace.rankOne ℂ (C e) e) from rfl,
    ← comp_assoc, self_comp_canonicalLeftInverse_eq_one_sub_rankOne hsurj he hker]
  ext x
  simp only [comp_apply, sub_apply, one_apply_eq_self, smul_apply, InnerProductSpace.rankOne_apply,
    inner_sub_right, inner_smul_right, inner_eq_re_of_nonneg hC e]
  set d : ℂ := (RCLike.re ⟪C e, e⟫_ℂ : ℂ)
  have hmul : d⁻¹ * (⟪e, x⟫_ℂ * d) = ⟪e, x⟫_ℂ := by
    rw [mul_comm ⟪e, x⟫_ℂ, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
  change x - d⁻¹ • ⟪e, x⟫_ℂ • C e - (⟪e, x⟫_ℂ - d⁻¹ * (⟪e, x⟫_ℂ * d)) • e =
    x - d⁻¹ • ⟪e, x⟫_ℂ • C e
  rw [hmul, sub_self, zero_smul, sub_zero]

/-- `A† ∘L conjugateBlockP C e = 0`. -/
theorem adjoint_comp_conjugateBlockP {A C : H →L[ℂ] H} {e : H} (he_ker : (A†) e = 0) :
    A† ∘L conjugateBlockP C e = 0 := by
  ext x; simp [conjugateBlockP, InnerProductSpace.rankOne_apply, map_smul, he_ker]

/-- `conjugateBlockP C e ∘L A = 0`. -/
theorem conjugateBlockP_comp_self {A C : H →L[ℂ] H} {e : H} (he_ker : (A†) e = 0) :
    conjugateBlockP C e ∘L A = 0 := by
  ext x
  have hinner : ⟪e, A x⟫_ℂ = 0 := by rw [← adjoint_inner_left, he_ker, inner_zero_left]
  simp [conjugateBlockP, InnerProductSpace.rankOne_apply, hinner]

/-- `0 ≤ conjugateBlockQ A C e` whenever `0 ≤ C`. -/
theorem conjugateBlockQ_nonneg {A C : H →L[ℂ] H} {e : H} (hC : 0 ≤ C) :
    0 ≤ conjugateBlockQ A C e := by
  dsimp [conjugateBlockQ]
  rw [nonneg_iff_isPositive]
  exact (nonneg_iff_isPositive.mp hC).conj_adjoint (conjugateBlockL A C e)

/-- Right inverse identity `blockOp A C 0 (A†) ∘L conjugateBlockInv A C e = 1`. -/
theorem blockOp_comp_conjugateBlockInv {A C : H →L[ℂ] H} {e : H}
    (hsurj : LinearMap.range ((A†) : H →ₗ[ℂ] H) = ⊤)
    (he : ‖e‖ = 1) (hker : LinearMap.ker ((A†) : H →ₗ[ℂ] H) = ℂ ∙ e)
    (hC : 0 ≤ C) (hd : 0 < RCLike.re ⟪C e, e⟫_ℂ) :
    blockOp A C 0 (A†) ∘L conjugateBlockInv A C e = 1 := by
  have he_ker : (A†) e = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self e)
  have hLA := conjugateBlockL_comp_self (C := C) hsurj he_ker
  have hAL := self_comp_conjugateBlockL hsurj he hker hC hd
  have hLCe := conjugateBlockL_apply_map (A := A) hC hd
  have hLCP : conjugateBlockL A C e ∘L C ∘L conjugateBlockP C e = 0 := by
    ext x; simp [conjugateBlockP, InnerProductSpace.rankOne_apply, map_smul, hLCe]
  have hPCL : conjugateBlockP C e ∘L C ∘L (conjugateBlockL A C e)† = 0 := by
    have hPsa : (conjugateBlockP C e)† = conjugateBlockP C e :=
      (nonneg_iff_isPositive.mp (conjugateBlockP_nonneg hd)).isSelfAdjoint.adjoint_eq
    have hCsa : C† = C := (nonneg_iff_isPositive.mp hC).isSelfAdjoint.adjoint_eq
    simpa only [adjoint_comp, map_zero, hPsa, hCsa, comp_assoc] using
      congrArg (fun T : H →L[ℂ] H ↦ T†) hLCP
  have hAadjLadj : (A†) ∘L (conjugateBlockL A C e)† = 1 := by
    simpa only [adjoint_comp, adjoint_one] using congrArg (fun T : H →L[ℂ] H ↦ T†) hLA
  dsimp [conjugateBlockInv]
  rw [blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
  refine ⟨by rw [hAL, comp_conjugateBlockP, sub_add_cancel], ?_,
    by rw [zero_comp, zero_add, adjoint_comp_conjugateBlockP he_ker],
    by rw [zero_comp, zero_add, hAadjLadj]⟩
  calc A ∘L (-conjugateBlockQ A C e) + C ∘L (conjugateBlockL A C e)†
      = -((A ∘L conjugateBlockL A C e) ∘L C ∘L (conjugateBlockL A C e)†) +
          C ∘L (conjugateBlockL A C e)† := by
        simp only [comp_neg, conjugateBlockQ, comp_assoc]
    _ = -((1 - C ∘L conjugateBlockP C e) ∘L C ∘L (conjugateBlockL A C e)†) +
          C ∘L (conjugateBlockL A C e)† := by rw [hAL, ← comp_conjugateBlockP]
    _ = -(C ∘L (conjugateBlockL A C e)† -
          C ∘L (conjugateBlockP C e ∘L C ∘L (conjugateBlockL A C e)†)) +
          C ∘L (conjugateBlockL A C e)† := by rw [sub_comp, one_def, id_comp, comp_assoc]
    _ = 0 := by rw [hPCL, comp_zero, sub_zero, neg_add_cancel]

/-- Left inverse identity `conjugateBlockInv A C e ∘L blockOp A C 0 (A†) = 1`. -/
theorem conjugateBlockInv_comp_blockOp {A C : H →L[ℂ] H} {e : H}
    (hsurj : LinearMap.range ((A†) : H →ₗ[ℂ] H) = ⊤)
    (he : ‖e‖ = 1) (hker : LinearMap.ker ((A†) : H →ₗ[ℂ] H) = ℂ ∙ e)
    (hC : 0 ≤ C) (hd : 0 < RCLike.re ⟪C e, e⟫_ℂ) :
    conjugateBlockInv A C e ∘L blockOp A C 0 (A†) = 1 := by
  have he_ker : (A†) e = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_span_singleton_self e)
  have hLA := conjugateBlockL_comp_self (C := C) hsurj he_ker
  have hAL := self_comp_conjugateBlockL hsurj he hker hC hd
  have hLCe := conjugateBlockL_apply_map (A := A) hC hd
  have hLCP : conjugateBlockL A C e ∘L C ∘L conjugateBlockP C e = 0 := by
    ext x; simp [conjugateBlockP, InnerProductSpace.rankOne_apply, map_smul, hLCe]
  have hLadjAadj : (conjugateBlockL A C e)† ∘L A† = 1 - conjugateBlockP C e ∘L C := by
    have h := congrArg (fun T : H →L[ℂ] H ↦ T†) hAL
    rw [adjoint_comp, map_sub, adjoint_one, map_smulₛₗ, starRingEnd_apply,
      InnerProductSpace.adjoint_rankOne, ← Complex.ofReal_inv, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_inv, ← conjugateBlockP_comp_pos hC e] at h
    exact h
  dsimp [conjugateBlockInv]
  rw [blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
  refine ⟨by rw [comp_zero, add_zero, hLA], ?_,
    by rw [comp_zero, add_zero, conjugateBlockP_comp_self he_ker],
    by rw [hLadjAadj, add_sub_cancel]⟩
  calc conjugateBlockL A C e ∘L C + (-conjugateBlockQ A C e) ∘L A†
      = conjugateBlockL A C e ∘L C +
          -(conjugateBlockL A C e ∘L C ∘L ((conjugateBlockL A C e)† ∘L A†)) := by
        rw [neg_comp, conjugateBlockQ, comp_assoc, comp_assoc]
    _ = conjugateBlockL A C e ∘L C +
          -(conjugateBlockL A C e ∘L C ∘L (1 - conjugateBlockP C e ∘L C)) := by rw [hLadjAadj]
    _ = conjugateBlockL A C e ∘L C +
          -(conjugateBlockL A C e ∘L C -
            (conjugateBlockL A C e ∘L C ∘L conjugateBlockP C e) ∘L C) := by
        rw [comp_sub, one_def, comp_id, comp_sub, comp_assoc, comp_assoc]
    _ = 0 := by rw [hLCP, zero_comp, sub_zero, add_neg_cancel]

/-- Invertibility of `blockOp A C 0 (A†)` under `range A† = ⊤`, `ker A† = ℂ ∙ e` with
`‖e‖ = 1`, `0 ≤ C`, and `0 < re ⟪C e, e⟫_ℂ`. -/
theorem isUnit_blockOp_conjugate {A C : H →L[ℂ] H} {e : H}
    (hsurj : LinearMap.range ((A†) : H →ₗ[ℂ] H) = ⊤)
    (he : ‖e‖ = 1) (hker : LinearMap.ker ((A†) : H →ₗ[ℂ] H) = ℂ ∙ e)
    (hC : 0 ≤ C) (hd : 0 < RCLike.re ⟪C e, e⟫_ℂ) : IsUnit (blockOp A C 0 (A†)) :=
  isUnit_iff_exists.mpr ⟨conjugateBlockInv A C e,
    blockOp_comp_conjugateBlockInv hsurj he hker hC hd,
    conjugateBlockInv_comp_blockOp hsurj he hker hC hd⟩

/-- Explicit formula `Ring.inverse (blockOp A C 0 (A†)) = conjugateBlockInv A C e`. -/
theorem ringInverse_blockOp_conjugate {A C : H →L[ℂ] H} {e : H}
    (hsurj : LinearMap.range ((A†) : H →ₗ[ℂ] H) = ⊤)
    (he : ‖e‖ = 1) (hker : LinearMap.ker ((A†) : H →ₗ[ℂ] H) = ℂ ∙ e)
    (hC : 0 ≤ C) (hd : 0 < RCLike.re ⟪C e, e⟫_ℂ) :
    Ring.inverse (blockOp A C 0 (A†)) = conjugateBlockInv A C e := by
  let u : (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))ˣ :=
    ⟨blockOp A C 0 (A†), conjugateBlockInv A C e,
      blockOp_comp_conjugateBlockInv hsurj he hker hC hd,
      conjugateBlockInv_comp_blockOp hsurj he hker hC hd⟩
  exact Ring.inverse_unit u

/-- Explicit unitary reduction of `-i • (blockOp A C 0 (A†))⁻¹` to a Hamiltonian-form block
operator `blockOp K Q P (-K†)` with positive off-diagonal entries `P, Q ≥ 0`. -/
theorem hamiltonianPhaseUnitary_conj_neg_I_smul_inv_blockOp {A C : H →L[ℂ] H} {e : H}
    (hsurj : LinearMap.range ((A†) : H →ₗ[ℂ] H) = ⊤)
    (he : ‖e‖ = 1) (hker : LinearMap.ker ((A†) : H →ₗ[ℂ] H) = ℂ ∙ e)
    (hC : 0 ≤ C) (hd : 0 < RCLike.re ⟪C e, e⟫_ℂ) :
    ((hamiltonianPhaseUnitary H).symm : _ →L[ℂ] _) ∘L
        ((-Complex.I) • Ring.inverse (blockOp A C 0 (A†))) ∘L
        (hamiltonianPhaseUnitary H : _ →L[ℂ] _) =
      blockOp ((-Complex.I) • conjugateBlockL A C e) (conjugateBlockQ A C e)
        (conjugateBlockP C e) (-((-Complex.I) • conjugateBlockL A C e)†) ∧
      0 ≤ conjugateBlockP C e ∧ 0 ≤ conjugateBlockQ A C e := by
  refine ⟨?_, conjugateBlockP_nonneg hd, conjugateBlockQ_nonneg (A := A) (e := e) hC⟩
  rw [ringInverse_blockOp_conjugate hsurj he hker hC hd]
  dsimp [conjugateBlockInv]
  exact hamiltonianPhaseUnitary_conj_neg_I_smul_blockOp _ _ _

/-- Cowen–Douglas specialization: if `A† ∈ B_1(O_δ)` for `δ > 0` and `C` is pointwise
strictly positive, then `T = blockOp A C 0 (A†)` is invertible and `-i • T⁻¹` is unitarily
equivalent to a Hamiltonian-form block operator `blockOp K Q P (-K†)` with `0 ≤ P` and
`0 ≤ Q`. -/
theorem exists_hamiltonian_reduction_of_isCowenDouglas {δ : ℝ} (hδ : 0 < δ)
    {A C : H →L[ℂ] H} (hA : IsCowenDouglas 1 (Metric.ball 0 δ) (A†))
    (hC : IsStrictPositiveForm C) :
    IsUnit (blockOp A C 0 (A†)) ∧
      ∃ (K P Q : H →L[ℂ] H), 0 ≤ P ∧ 0 ≤ Q ∧
        ((hamiltonianPhaseUnitary H).symm : _ →L[ℂ] _) ∘L
            ((-Complex.I) • Ring.inverse (blockOp A C 0 (A†))) ∘L
            (hamiltonianPhaseUnitary H : _ →L[ℂ] _) = blockOp K Q P (-K†) := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have hsurj := hA.range_adjoint_eq_top_of_zero_mem h0
  obtain ⟨e, he, hker⟩ := hA.exists_unit_span_ker_adjoint_of_zero_mem h0
  have hd : 0 < RCLike.re ⟪C e, e⟫_ℂ :=
    hC.re_inner_pos (fun h ↦ by rw [h, norm_zero] at he; exact zero_ne_one he)
  exact ⟨isUnit_blockOp_conjugate hsurj he hker hC.nonneg hd,
    (-Complex.I) • conjugateBlockL A C e, conjugateBlockP C e, conjugateBlockQ A C e,
    conjugateBlockP_nonneg hd, conjugateBlockQ_nonneg hC.nonneg,
    (hamiltonianPhaseUnitary_conj_neg_I_smul_inv_blockOp hsurj he hker hC.nonneg hd).1⟩

end

end

/-! ### Shift-block and finite-dimensional witnesses -/

section

/-- Positive witness: `blockOp forwardShift 1 0 backwardShift` has a conjugate bi-geometric
form. -/
theorem hasConjugateBiGeometricForm_shift_block :
    HasConjugateBiGeometricForm
      (blockOp forwardShift (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        0 backwardShift) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
      have := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h; simp at this⟩⟩
  refine hasConjugateBiGeometricForm_blockOp zero_lt_one 1 ?_ isCowenDouglas_backwardShift
  rw [adjoint_forwardShift]; exact isCowenDouglas_backwardShift

/-- Negative witness: `0` on `EuclideanSpace ℂ (Fin 2)` has no conjugate bi-geometric form. -/
theorem not_hasConjugateBiGeometricForm_zero_finTwo :
    ¬ HasConjugateBiGeometricForm
      (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rintro ⟨M, δ, T₁, T₁₂, T₂, _, htop, hδ, hblk, _, hT₂⟩
  have hzero : blockOp T₁ T₁₂ 0 T₂ = 0 := by rw [← hblk]; ext x; simp
  have hT₂0 : T₂ = 0 := by
    have h := congrArg blockEntry22 hzero
    rw [blockEntry22_blockOp] at h; exact h.trans (by ext x; simp [blockEntry22_def])
  have horth_ne : (M.toSubmodule)ᗮ ≠ ⊥ := fun hbot ↦ htop <| by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have h := Submodule.orthogonal_orthogonal M.toSubmodule
    rw [hbot, Submodule.bot_orthogonal_eq_top] at h; exact h ▸ Submodule.mem_top
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  obtain ⟨x, hx⟩ := hT₂.surjective_sub_smul (Metric.mem_ball_self hδ) ⟨v, hv⟩
  have hval : (0 : (M.toSubmodule)ᗮ) = ⟨v, hv⟩ := by simpa [hT₂0] using hx
  exact hv0 (congrArg Subtype.val hval).symm

end

end PaperLib.ContinuousLinearMap
