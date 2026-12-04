module

public import PaperLib.Analysis.BanachAlgebra.ContinuousMorphism
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Algebra.Unitization.Basic

/-!
# Topological Non-Unital Operator Algebras and Permanence Properties

This module defines the class of (topological) **operator algebras**
(`BanachAlgebra.IsOperatorAlgebra 𝕜 A`) over `𝕜` (`[RCLike 𝕜]`): non-unital seminormed
`𝕜`-algebras that are topologically isomorphic via a `ContinuousNonUnitalAlgEquiv` (`A ≃ₙA[𝕜] S`)
to a closed non-unital `𝕜`-subalgebra `S` of bounded linear operators `H →L[𝕜] H` on some Hilbert
space `H` over `𝕜`.

We establish completeness of every topological operator algebra and prove full permanence under:
- topological non-unital algebra isomorphisms (`A ≃ₙA[𝕜] B`),
- closed non-unital subalgebras (`S : NonUnitalSubalgebra 𝕜 A` with `IsClosed (S : Set A)`),
- binary direct products `A × B` (via isometric block-diagonal operator embeddings on the Hilbert
  direct sum `WithLp 2 (H₁ × H₂)`), and
- external $\ell^1$-unitizations `WithLp 1 (Unitization 𝕜 A)` (via bottom-right corner isometric
  embedding into `WithLp 2 (𝕜 × H)` so that the ambient identity operator is omitted regardless of
  whether `1 ∈ S`, followed by `NonUnitalSubalgebra.unitizationContinuousAlgEquiv`).

We also prove that for every topological space `X`, `C₀(X, 𝕜)` is a non-unital operator algebra
via pointwise multiplication on `lp (fun _ : X ↦ 𝕜) 2`, whereas its dense non-closed subalgebra
`ZeroAtInftyContinuousMap.finitelySupportedSubalgebra 𝕜` (`c₀₀(ℕ, 𝕜)`) is incomplete and hence not
an operator algebra.

## Main declarations

- `BanachAlgebra.IsOperatorAlgebra`: existence of a Hilbert space `H`, a closed
  `S : NonUnitalSubalgebra 𝕜 (H →L[𝕜] H)`, and a topological isomorphism `A ≃ₙA[𝕜] S`.
- `BanachAlgebra.isOperatorAlgebra_continuousLinearMap`: `H →L[𝕜] H` is an operator algebra for
  every Hilbert space `H`.
- `BanachAlgebra.IsOperatorAlgebra.completeSpace`: every operator algebra is complete.
- `BanachAlgebra.IsOperatorAlgebra.of_continuousNonUnitalAlgEquiv`,
  `BanachAlgebra.isOperatorAlgebra_iff_of_continuousNonUnitalAlgEquiv`: isomorphism invariance.
- `BanachAlgebra.IsOperatorAlgebra.closedNonUnitalSubalgebra`: heredity to closed non-unital
  subalgebras.
- `BanachAlgebra.IsOperatorAlgebra.prod`: stability under binary direct products `A × B`.
- `BanachAlgebra.IsOperatorAlgebra.unitization`: stability under external $\ell^1$-unitization
  `WithLp 1 (Unitization 𝕜 A)`.
- `ZeroAtInftyContinuousMap.isOperatorAlgebra`: `C₀(X, 𝕜)` is an operator algebra for every
  topological space `X`.
- `ZeroAtInftyContinuousMap.finitelySupportedSubalgebra`,
  `ZeroAtInftyContinuousMap.not_isOperatorAlgebra_finitelySupportedSubalgebra`: the incomplete
  normed subalgebra `c₀₀(ℕ, 𝕜)` is not an operator algebra.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Set Topology
open scoped ContinuousNonUnitalAlg ENNReal ZeroAtInfty

namespace BanachAlgebra

universe v u u₁ u₂ w

/-- A non-unital seminormed `𝕜`-algebra `A` is a (topological) **operator algebra** over `𝕜` if it
is topologically isomorphic via `≃ₙA[𝕜]` to a closed non-unital `𝕜`-subalgebra of `H →L[𝕜] H` for
some Hilbert space `H` over `𝕜`. -/
@[expose] def IsOperatorAlgebra (𝕜 : Type v) (A : Type u) [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] : Prop :=
  ∃ (H : Type (max v u)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
    (_ : CompleteSpace H) (S : NonUnitalSubalgebra 𝕜 (H →L[𝕜] H)),
    IsClosed (S : Set (H →L[𝕜] H)) ∧ Nonempty (A ≃ₙA[𝕜] S)

theorem isOperatorAlgebra_def (𝕜 : Type v) (A : Type u) [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] :
    IsOperatorAlgebra 𝕜 A =
      ∃ (H : Type (max v u)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H) (S : NonUnitalSubalgebra 𝕜 (H →L[𝕜] H)),
        IsClosed (S : Set (H →L[𝕜] H)) ∧ Nonempty (A ≃ₙA[𝕜] S) := rfl

@[simp, grind =]
theorem isOperatorAlgebra_iff {𝕜 : Type v} {A : Type u} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] :
    IsOperatorAlgebra 𝕜 A ↔
      ∃ (H : Type (max v u)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H) (S : NonUnitalSubalgebra 𝕜 (H →L[𝕜] H)),
        IsClosed (S : Set (H →L[𝕜] H)) ∧ Nonempty (A ≃ₙA[𝕜] S) := Iff.rfl

/-- For any Hilbert space `H` over `𝕜`, the full bounded operator algebra `H →L[𝕜] H` is an
operator algebra. -/
theorem isOperatorAlgebra_continuousLinearMap (𝕜 : Type v) (H : Type (max v u)) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    IsOperatorAlgebra 𝕜 (H →L[𝕜] H) := by
  refine ⟨H, inferInstance, inferInstance, inferInstance, ⊤, isClosed_univ, ⟨?_⟩⟩
  exact
    { toFun T := ⟨T, trivial⟩
      invFun T := T.1
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }

/-- Every topological operator algebra is complete as a uniform/normed space. -/
theorem IsOperatorAlgebra.completeSpace {𝕜 : Type v} {A : Type u} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] (hA : IsOperatorAlgebra 𝕜 A) :
    CompleteSpace A := by
  obtain ⟨H, _, _, _, S, hS, ⟨e⟩⟩ := hA
  have : CompleteSpace S := hS.completeSpace_coe
  let cle : A ≃L[𝕜] S := e.toContinuousLinearEquiv
  let ue : A ≃ᵤ S :=
    { cle.toLinearEquiv.toEquiv with
      uniformContinuous_toFun := cle.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := cle.symm.toContinuousLinearMap.uniformContinuous }
  exact (completeSpace_congr ue.isUniformEmbedding).mpr inferInstance

/-- Permanence of `IsOperatorAlgebra` under topological non-unital `𝕜`-algebra isomorphisms. -/
theorem IsOperatorAlgebra.of_continuousNonUnitalAlgEquiv {𝕜 : Type v} {A B : Type u} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    (e : A ≃ₙA[𝕜] B) (hA : IsOperatorAlgebra 𝕜 A) : IsOperatorAlgebra 𝕜 B := by
  obtain ⟨H, hN, hIP, hC, S, hS, ⟨eS⟩⟩ := hA
  exact ⟨H, hN, hIP, hC, S, hS, ⟨e.symm.trans eS⟩⟩

/-- Two topologically isomorphic non-unital normed `𝕜`-algebras in the same universe are
simultaneously operator algebras. -/
theorem isOperatorAlgebra_iff_of_continuousNonUnitalAlgEquiv {𝕜 : Type v} {A B : Type u}
    [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    (e : A ≃ₙA[𝕜] B) : IsOperatorAlgebra 𝕜 A ↔ IsOperatorAlgebra 𝕜 B :=
  ⟨IsOperatorAlgebra.of_continuousNonUnitalAlgEquiv e,
    IsOperatorAlgebra.of_continuousNonUnitalAlgEquiv e.symm⟩

/-- Every closed non-unital subalgebra of a topological operator algebra is a topological operator
algebra. -/
theorem IsOperatorAlgebra.closedNonUnitalSubalgebra {𝕜 : Type v} {A : Type u} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] (hA : IsOperatorAlgebra 𝕜 A)
    (T : NonUnitalSubalgebra 𝕜 A) (hT : IsClosed (T : Set A)) :
    IsOperatorAlgebra 𝕜 T := by
  obtain ⟨H, hN, hIP, hC, S, hS, ⟨e⟩⟩ := hA
  let T_S : NonUnitalSubalgebra 𝕜 S := T.map e.toNonUnitalAlgEquiv.toNonUnitalAlgHom
  have hT_S_closed : IsClosed (T_S : Set S) := (e.isClosed_subalgebraMap_iff T).mpr hT
  have : CompleteSpace S := hS.completeSpace_coe
  have : CompleteSpace T_S := hT_S_closed.completeSpace_coe
  let j : T_S →ₙA[𝕜] (H →L[𝕜] H) := S.subtypeContinuous.comp T_S.subtypeContinuous
  have hj_iso : Isometry j := isometry_subtype_coe.comp isometry_subtype_coe
  exact ⟨H, hN, hIP, hC, j.toNonUnitalAlgHom.range, j.isClosed_range_of_isometry hj_iso,
    ⟨(e.subalgebraMap T).trans (ContinuousNonUnitalAlgEquiv.ofIsometry j hj_iso)⟩⟩

/-! ### Block-diagonal isometric operator embedding on `WithLp 2 (H₁ × H₂)` -/

section BlockDiagonal

variable {𝕜 : Type v} [RCLike 𝕜]
  {H₁ : Type u₁} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  {H₂ : Type u₂} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

private def l2Fst : WithLp 2 (H₁ × H₂) →L[𝕜] H₁ :=
  LinearMap.mkContinuous
    { toFun x := (WithLp.ofLp x).1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun x ↦ by
      change ‖(WithLp.ofLp x).1‖ ≤ 1 * ‖x‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)

private def l2Snd : WithLp 2 (H₁ × H₂) →L[𝕜] H₂ :=
  LinearMap.mkContinuous
    { toFun x := (WithLp.ofLp x).2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun x ↦ by
      change ‖(WithLp.ofLp x).2‖ ≤ 1 * ‖x‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)

private def l2Inl : H₁ →L[𝕜] WithLp 2 (H₁ × H₂) :=
  LinearMap.mkContinuous
    { toFun x₁ := WithLp.toLp 2 (x₁, 0)
      map_add' x y := by apply (WithLp.equiv 2 _).injective; simp
      map_smul' c x := by apply (WithLp.equiv 2 _).injective; simp }
    1 fun x₁ ↦ by
      change ‖(WithLp.toLp 2 (x₁, (0 : H₂)) : WithLp 2 (H₁ × H₂))‖ ≤ 1 * ‖x₁‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp

private def l2Inr : H₂ →L[𝕜] WithLp 2 (H₁ × H₂) :=
  LinearMap.mkContinuous
    { toFun x₂ := WithLp.toLp 2 (0, x₂)
      map_add' x y := by apply (WithLp.equiv 2 _).injective; simp
      map_smul' c x := by apply (WithLp.equiv 2 _).injective; simp }
    1 fun x₂ ↦ by
      change ‖(WithLp.toLp 2 ((0 : H₁), x₂) : WithLp 2 (H₁ × H₂))‖ ≤ 1 * ‖x₂‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp

private lemma norm_l2Inl_apply (x₁ : H₁) :
    ‖(l2Inl (𝕜 := 𝕜) (H₂ := H₂) x₁)‖ = ‖x₁‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp [l2Inl]

private lemma norm_l2Inr_apply (x₂ : H₂) :
    ‖(l2Inr (𝕜 := 𝕜) (H₁ := H₁) x₂)‖ = ‖x₂‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp [l2Inr]

private def blockDiagCLM (T : (H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂)) :
    WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂) :=
  (l2Inl.comp (T.1.comp l2Fst)) + (l2Inr.comp (T.2.comp l2Snd))

@[simp]
private lemma fst_blockDiagCLM_apply (T : (H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂))
    (x : WithLp 2 (H₁ × H₂)) :
    (blockDiagCLM T x).fst = T.1 x.fst := by
  simp [blockDiagCLM, l2Inl, l2Inr, l2Fst, l2Snd]

@[simp]
private lemma snd_blockDiagCLM_apply (T : (H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂))
    (x : WithLp 2 (H₁ × H₂)) :
    (blockDiagCLM T x).snd = T.2 x.snd := by
  simp [blockDiagCLM, l2Inl, l2Inr, l2Fst, l2Snd]

private lemma norm_blockDiagCLM (T : (H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂)) :
    ‖blockDiagCLM T‖ = ‖T‖ := by
  apply le_antisymm
  · refine opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      mul_pow, WithLp.prod_norm_sq_eq_of_L2, fst_blockDiagCLM_apply, snd_blockDiagCLM_apply,
      mul_add]
    apply add_le_add
    · calc ‖T.1 x.fst‖ ^ 2
          ≤ (‖T.1‖ * ‖x.fst‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (T.1.le_opNorm _) 2
        _ = ‖T.1‖ ^ 2 * ‖x.fst‖ ^ 2 := mul_pow _ _ 2
        _ ≤ ‖T‖ ^ 2 * ‖x.fst‖ ^ 2 := by
            gcongr
            exact le_max_left ‖T.1‖ ‖T.2‖
    · calc ‖T.2 x.snd‖ ^ 2
          ≤ (‖T.2‖ * ‖x.snd‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (T.2.le_opNorm _) 2
        _ = ‖T.2‖ ^ 2 * ‖x.snd‖ ^ 2 := mul_pow _ _ 2
        _ ≤ ‖T‖ ^ 2 * ‖x.snd‖ ^ 2 := by
            gcongr
            exact le_max_right ‖T.1‖ ‖T.2‖
  · refine max_le ?_ ?_
    · refine opNorm_le_bound _ (norm_nonneg _) fun x₁ ↦ ?_
      let v₁ : WithLp 2 (H₁ × H₂) := l2Inl (𝕜 := 𝕜) (H₂ := H₂) x₁
      have h_eq : ‖T.1 x₁‖ = ‖blockDiagCLM T v₁‖ := by
        have h_pt : blockDiagCLM T v₁ = l2Inl (𝕜 := 𝕜) (H₂ := H₂) (T.1 x₁) := by
          apply (WithLp.equiv 2 _).injective
          ext <;> simp [v₁, l2Inl]
        rw [h_pt, norm_l2Inl_apply]
      rw [h_eq]
      exact ((blockDiagCLM T).le_opNorm v₁).trans_eq (by simp [v₁, norm_l2Inl_apply])
    · refine opNorm_le_bound _ (norm_nonneg _) fun x₂ ↦ ?_
      let v₂ : WithLp 2 (H₁ × H₂) := l2Inr (𝕜 := 𝕜) (H₁ := H₁) x₂
      have h_eq : ‖T.2 x₂‖ = ‖blockDiagCLM T v₂‖ := by
        have h_pt : blockDiagCLM T v₂ = l2Inr (𝕜 := 𝕜) (H₁ := H₁) (T.2 x₂) := by
          apply (WithLp.equiv 2 _).injective
          ext <;> simp [v₂, l2Inr]
        rw [h_pt, norm_l2Inr_apply]
      rw [h_eq]
      exact ((blockDiagCLM T).le_opNorm v₂).trans_eq (by simp [v₂, norm_l2Inr_apply])

private def blockDiagHom :
    (H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂) →ₙA[𝕜]
      (WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :=
  have h_add : ∀ T U : (H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂),
      blockDiagCLM (T + U) = blockDiagCLM T + blockDiagCLM U := fun T U ↦ by
    ext1 x
    apply (WithLp.equiv 2 _).injective
    ext <;> simp
  have h_iso : Isometry (blockDiagCLM (𝕜 := 𝕜) (H₁ := H₁) (H₂ := H₂)) :=
    AddMonoidHomClass.isometry_of_norm
      (AddMonoidHom.mk' blockDiagCLM h_add) norm_blockDiagCLM
  { toFun := blockDiagCLM
    map_smul' c T := by
      ext1 x
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
    map_zero' := by
      ext1 x
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
    map_add' := h_add
    map_mul' T U := by
      ext1 x
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
    cont := h_iso.continuous }

@[simp]
private lemma fst_blockDiagHom_apply (T : (H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂))
    (x : WithLp 2 (H₁ × H₂)) :
    (blockDiagHom T x).fst = T.1 x.fst :=
  fst_blockDiagCLM_apply T x

@[simp]
private lemma snd_blockDiagHom_apply (T : (H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂))
    (x : WithLp 2 (H₁ × H₂)) :
    (blockDiagHom T x).snd = T.2 x.snd :=
  snd_blockDiagCLM_apply T x

private lemma isometry_blockDiagHom :
    Isometry (blockDiagHom (𝕜 := 𝕜) (H₁ := H₁) (H₂ := H₂)) :=
  AddMonoidHomClass.isometry_of_norm
    (blockDiagHom (𝕜 := 𝕜) (H₁ := H₁) (H₂ := H₂)).toNonUnitalAlgHom.toAddMonoidHom
    norm_blockDiagCLM

end BlockDiagonal

/-- Binary direct product of two topological operator algebras is a topological operator algebra. -/
theorem IsOperatorAlgebra.prod {𝕜 : Type v} {A : Type u₁} {B : Type u₂} [RCLike 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalSeminormedRing B] [NormedSpace 𝕜 B]
    (hA : IsOperatorAlgebra 𝕜 A) (hB : IsOperatorAlgebra 𝕜 B) :
    IsOperatorAlgebra 𝕜 (A × B) := by
  obtain ⟨H₁, _, _, _, S₁, hS₁, ⟨e₁⟩⟩ := hA
  obtain ⟨H₂, _, _, _, S₂, hS₂, ⟨e₂⟩⟩ := hB
  let subProd : NonUnitalSubalgebra 𝕜 ((H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂)) := S₁.prod S₂
  have h_subProd_closed : IsClosed (subProd : Set ((H₁ →L[𝕜] H₁) × (H₂ →L[𝕜] H₂))) :=
    hS₁.prod hS₂
  have : CompleteSpace subProd := h_subProd_closed.completeSpace_coe
  let f : subProd →ₙA[𝕜] (WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :=
    (blockDiagHom (𝕜 := 𝕜) (H₁ := H₁) (H₂ := H₂)).comp subProd.subtypeContinuous
  have hf_iso : Isometry f := isometry_blockDiagHom.comp isometry_subtype_coe
  have h_closed : IsClosed (f.toNonUnitalAlgHom.range :
      Set (WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂))) :=
    f.isClosed_range_of_isometry hf_iso
  let e_prod_sub : (S₁ × S₂) ≃ₙA[𝕜] subProd :=
    { toFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun q := (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  let e_total : (A × B) ≃ₙA[𝕜] f.toNonUnitalAlgHom.range :=
    ((e₁.prodCongr e₂).trans e_prod_sub).trans (ContinuousNonUnitalAlgEquiv.ofIsometry f hf_iso)
  exact ⟨WithLp 2 (H₁ × H₂), inferInstance, inferInstance, inferInstance,
    f.toNonUnitalAlgHom.range, h_closed, ⟨e_total⟩⟩

/-- Embed `(H →L[𝕜] H)` into the bottom-right corner on `WithLp 2 (𝕜 × H)`. -/
private def bottomRightCLM {𝕜 : Type v} {H : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) :
    WithLp 2 (𝕜 × H) →L[𝕜] WithLp 2 (𝕜 × H) :=
  (l2Inr (𝕜 := 𝕜) (H₁ := 𝕜) (H₂ := H)).comp (T.comp (l2Snd (𝕜 := 𝕜) (H₁ := 𝕜) (H₂ := H)))

@[simp]
private lemma fst_bottomRightCLM_apply {𝕜 : Type v} {H : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) (x : WithLp 2 (𝕜 × H)) :
    (bottomRightCLM T x).fst = 0 := by
  simp [bottomRightCLM, l2Inr]

@[simp]
private lemma snd_bottomRightCLM_apply {𝕜 : Type v} {H : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) (x : WithLp 2 (𝕜 × H)) :
    (bottomRightCLM T x).snd = T x.snd := by
  simp [bottomRightCLM, l2Inr, l2Snd]

private lemma bottomRightCLM_eq_blockDiag {𝕜 : Type v} {H : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) :
    bottomRightCLM T = blockDiagCLM ((0 : 𝕜 →L[𝕜] 𝕜), T) := by
  ext1 x
  apply (WithLp.equiv 2 _).injective
  ext <;> simp

private lemma norm_bottomRightCLM {𝕜 : Type v} {H : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) :
    ‖bottomRightCLM T‖ = ‖T‖ := by
  rw [bottomRightCLM_eq_blockDiag, norm_blockDiagCLM]
  simp [Prod.norm_def]

private def bottomRightHom {𝕜 : Type v} {H : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    (H →L[𝕜] H) →ₙA[𝕜] (WithLp 2 (𝕜 × H) →L[𝕜] WithLp 2 (𝕜 × H)) :=
  have h_add : ∀ T U : H →L[𝕜] H,
      bottomRightCLM (T + U) = bottomRightCLM T + bottomRightCLM U := fun T U ↦ by
    ext1 x
    apply (WithLp.equiv 2 _).injective
    ext <;> simp
  have h_iso : Isometry (bottomRightCLM (𝕜 := 𝕜) (H := H)) :=
    AddMonoidHomClass.isometry_of_norm (AddMonoidHom.mk' bottomRightCLM h_add) norm_bottomRightCLM
  { toFun := bottomRightCLM
    map_smul' c T := by
      ext1 x
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
    map_zero' := by
      ext1 x
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
    map_add' := h_add
    map_mul' T U := by
      ext1 x
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
    cont := h_iso.continuous }

@[simp]
private lemma fst_bottomRightHom_apply {𝕜 : Type v} {H : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) (x : WithLp 2 (𝕜 × H)) :
    (bottomRightHom T x).fst = 0 :=
  fst_bottomRightCLM_apply T x

private lemma isometry_bottomRightHom {𝕜 : Type v} {H : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    Isometry (bottomRightHom (𝕜 := 𝕜) (H := H)) :=
  AddMonoidHomClass.isometry_of_norm
    (bottomRightHom (𝕜 := 𝕜) (H := H)).toNonUnitalAlgHom.toAddMonoidHom norm_bottomRightCLM

private noncomputable def nonUnitalUnitizationEquiv {𝕜 : Type v} {B : Type w}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]
    (S : NonUnitalSubalgebra 𝕜 B) (hS : IsClosed (S : Set B)) (h1 : (1 : B) ∉ S) :
    { U : NonUnitalSubalgebra 𝕜 B //
      IsClosed (U : Set B) ∧ Nonempty (WithLp 1 (Unitization 𝕜 S) ≃ₙA[𝕜] U) } := by
  let U : NonUnitalSubalgebra 𝕜 B :=
    { carrier := (Algebra.adjoin 𝕜 (S : Set B) : Set B)
      zero_mem' := zero_mem _
      add_mem' := add_mem
      mul_mem' := mul_mem
      smul_mem' := SMulMemClass.smul_mem }
  have hU : IsClosed (U : Set B) := S.isClosed_adjoin hS
  let e_adj : WithLp 1 (Unitization 𝕜 S) ≃A[𝕜] Algebra.adjoin 𝕜 (S : Set B) :=
    S.unitizationContinuousAlgEquiv hS h1
  let e_id : Algebra.adjoin 𝕜 (S : Set B) ≃ₙA[𝕜] U :=
    { toFun x := ⟨x.1, x.2⟩
      invFun x := ⟨x.1, x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact ⟨U, hU, ⟨e_adj.toContinuousNonUnitalAlgEquiv.trans e_id⟩⟩

private lemma bottomRightRangeNotMemOne {𝕜 : Type v} {K : Type w} [RCLike 𝕜]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (S : NonUnitalSubalgebra 𝕜 (K →L[𝕜] K)) (hS : IsClosed (S : Set (K →L[𝕜] K))) :
    let corner : S →ₙA[𝕜] (WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K)) :=
      (bottomRightHom (𝕜 := 𝕜) (H := K)).comp S.subtypeContinuous
    Isometry corner ∧
      IsClosed (corner.toNonUnitalAlgHom.range :
        Set (WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K))) ∧
      (1 : WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K)) ∉ corner.toNonUnitalAlgHom.range := by
  have : CompleteSpace S := hS.completeSpace_coe
  intro corner
  have hcorner_iso : Isometry corner :=
    isometry_bottomRightHom.comp isometry_subtype_coe
  refine ⟨hcorner_iso, corner.isClosed_range_of_isometry hcorner_iso, ?_⟩
  rintro ⟨T, hT⟩
  let v₀ : WithLp 2 (𝕜 × K) := WithLp.toLp 2 (1, 0)
  have h_eval : (corner T v₀).fst =
      ((1 : WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K)) v₀).fst :=
    congrArg (fun W : WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K) ↦ (W v₀).fst) hT
  have h_lhs : (corner T v₀).fst = 0 := by
    change (bottomRightHom (T : K →L[𝕜] K) v₀).fst = 0
    exact fst_bottomRightHom_apply (T : K →L[𝕜] K) v₀
  have h_rhs : ((1 : WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K)) v₀).fst = 1 := rfl
  rw [h_lhs, h_rhs] at h_eval
  exact zero_ne_one h_eval

private lemma unitizationConclude {𝕜 : Type v} {A : Type u} {B : Type w}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]
    (S' : NonUnitalSubalgebra 𝕜 B) (hS'_closed : IsClosed (S' : Set B)) (h1 : (1 : B) ∉ S')
    (e_A_S' : A ≃ₙA[𝕜] S') :
    ∃ U : NonUnitalSubalgebra 𝕜 B,
      IsClosed (U : Set B) ∧ Nonempty (WithLp 1 (Unitization 𝕜 A) ≃ₙA[𝕜] U) := by
  let e_unit_congr : WithLp 1 (Unitization 𝕜 A) ≃ₙA[𝕜] WithLp 1 (Unitization 𝕜 S') :=
    (WithLp.unitizationContinuousAlgEquivCongr e_A_S').toContinuousNonUnitalAlgEquiv
  obtain ⟨U, hU_closed, ⟨e_U⟩⟩ := nonUnitalUnitizationEquiv S' hS'_closed h1
  exact ⟨U, hU_closed, ⟨e_unit_congr.trans e_U⟩⟩

private lemma unitizationOfClosedSubalgebra {𝕜 : Type v} {K : Type w} [RCLike 𝕜]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (S : NonUnitalSubalgebra 𝕜 (K →L[𝕜] K)) (hS : IsClosed (S : Set (K →L[𝕜] K)))
    (e : A ≃ₙA[𝕜] S) :
    ∃ (S'' : NonUnitalSubalgebra 𝕜 (WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K))),
      IsClosed (S'' : Set (WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K))) ∧
        Nonempty (WithLp 1 (Unitization 𝕜 A) ≃ₙA[𝕜] S'') := by
  obtain ⟨hcorner_iso, hS'_closed, h1_not_mem⟩ := bottomRightRangeNotMemOne S hS
  let corner : S →ₙA[𝕜] (WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K)) :=
    (bottomRightHom (𝕜 := 𝕜) (H := K)).comp S.subtypeContinuous
  let e_A_S' : A ≃ₙA[𝕜] corner.toNonUnitalAlgHom.range :=
    e.trans (ContinuousNonUnitalAlgEquiv.ofIsometry corner hcorner_iso)
  exact unitizationConclude (B := WithLp 2 (𝕜 × K) →L[𝕜] WithLp 2 (𝕜 × K))
    corner.toNonUnitalAlgHom.range hS'_closed h1_not_mem e_A_S'

/-- If `A` is a topological operator algebra, then its external $\ell^1$-unitization
`WithLp 1 (Unitization 𝕜 A)` is a topological operator algebra. -/
theorem IsOperatorAlgebra.unitization {𝕜 : Type v} {A : Type u} [RCLike 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (hA : IsOperatorAlgebra 𝕜 A) :
    IsOperatorAlgebra 𝕜 (WithLp 1 (Unitization 𝕜 A)) := by
  obtain ⟨H, _, _, _, S, hS, ⟨e⟩⟩ := hA
  obtain ⟨U, hU_closed, ⟨e_U⟩⟩ := unitizationOfClosedSubalgebra S hS e
  exact ⟨WithLp 2 (𝕜 × H), inferInstance, inferInstance, inferInstance, U, hU_closed, ⟨e_U⟩⟩

end BanachAlgebra

/-! ### Positive witness `C₀(ι, 𝕜)` and incomplete counterexample `c₀₀(ℕ, 𝕜)` -/

namespace ZeroAtInftyContinuousMap

section OperatorWitness

private lemma memℓp_two_mul {𝕜 ι : Type*} [RCLike 𝕜] [TopologicalSpace ι]
    (f : C₀(ι, 𝕜)) (x : lp (fun _ : ι ↦ 𝕜) 2) :
    Memℓp (fun i : ι ↦ f i * x i) 2 := by
  have hx : Summable (fun i : ι ↦ ‖x i‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) (hx.mul_left (‖f‖ ^ (2 : ℝ)))
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  gcongr
  exact norm_coe_le_norm f i

private def diagL2CLM {𝕜 ι : Type*} [RCLike 𝕜] [TopologicalSpace ι]
    (f : C₀(ι, 𝕜)) : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun i ↦ f i * x i, memℓp_two_mul f x⟩
      map_add' x y := by
        ext i
        change f i * (x i + y i) = f i * x i + f i * y i
        exact mul_add (f i) (x i) (y i)
      map_smul' c x := by
        ext i
        change f i * (c * x i) = c * (f i * x i)
        exact mul_left_comm (f i) c (x i) }
    ‖f‖ fun x ↦ by
      refine lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (mul_nonneg (norm_nonneg f) (norm_nonneg x)) fun s ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
      calc ∑ i ∈ s, ‖f i * x i‖ ^ 2
          ≤ ∑ i ∈ s, ‖f‖ ^ 2 * ‖x i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul, mul_pow]
            gcongr
            exact norm_coe_le_norm f i
        _ = ‖f‖ ^ 2 * ∑ i ∈ s, ‖x i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖f‖ ^ 2 * ‖x‖ ^ 2 := by
            gcongr
            simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (by norm_num) x s

private lemma norm_diagL2CLM_apply_le {𝕜 ι : Type*} [RCLike 𝕜] [TopologicalSpace ι]
    (f : C₀(ι, 𝕜)) (x : lp (fun _ : ι ↦ 𝕜) 2) :
    ‖diagL2CLM f x‖ ≤ ‖f‖ * ‖x‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (mul_nonneg (norm_nonneg f) (norm_nonneg x)) fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
  calc ∑ i ∈ s, ‖(diagL2CLM f x) i‖ ^ 2
      = ∑ i ∈ s, ‖f i * x i‖ ^ 2 := rfl
    _ ≤ ∑ i ∈ s, ‖f‖ ^ 2 * ‖x i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, mul_pow]
        gcongr
        exact norm_coe_le_norm f i
    _ = ‖f‖ ^ 2 * ∑ i ∈ s, ‖x i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖f‖ ^ 2 * ‖x‖ ^ 2 := by
        gcongr
        simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (by norm_num) x s

private lemma norm_diagL2CLM {𝕜 ι : Type*} [RCLike 𝕜]
    [TopologicalSpace ι] (f : C₀(ι, 𝕜)) :
    ‖diagL2CLM f‖ = ‖f‖ := by
  classical
  apply le_antisymm
  · exact opNorm_le_bound _ (norm_nonneg f) (norm_diagL2CLM_apply_le f)
  · refine (norm_le (norm_nonneg _)).mpr fun i ↦ ?_
    let v : lp (fun _ : ι ↦ 𝕜) 2 := lp.single 2 i 1
    have hv_norm : ‖v‖ = 1 := by
      simp [v, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    have h_act : diagL2CLM f v = lp.single 2 i (f i) := by
      ext j
      change f j * (v : ι → 𝕜) j = ((lp.single 2 i (f i) : lp (fun _ : ι ↦ 𝕜) 2) : ι → 𝕜) j
      simp only [v, lp.single_apply, Pi.single_apply]
      split_ifs with hji
      · subst hji; simp
      · simp
    calc ‖f i‖
        = ‖(lp.single 2 i (f i) : lp (fun _ : ι ↦ 𝕜) 2)‖ := by
          rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      _ = ‖diagL2CLM f v‖ := by rw [h_act]
      _ ≤ ‖diagL2CLM f‖ * ‖v‖ := (diagL2CLM f).le_opNorm v
      _ = ‖diagL2CLM f‖ := by rw [hv_norm, mul_one]

private def diagL2Hom (𝕜 ι : Type*) [RCLike 𝕜] [TopologicalSpace ι] :
    C₀(ι, 𝕜) →ₙA[𝕜] (lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2) :=
  have h_add : ∀ f g : C₀(ι, 𝕜), diagL2CLM (f + g) = diagL2CLM f + diagL2CLM g := fun f g ↦ by
    ext x i
    change (f i + g i) * x i = f i * x i + g i * x i
    exact add_mul (f i) (g i) (x i)
  have h_iso : Isometry (diagL2CLM (𝕜 := 𝕜) (ι := ι)) :=
    AddMonoidHomClass.isometry_of_norm (AddMonoidHom.mk' diagL2CLM h_add) norm_diagL2CLM
  { toFun := diagL2CLM
    map_smul' c f := by
      ext x i
      change (c * f i) * x i = c * (f i * x i)
      exact mul_assoc c (f i) (x i)
    map_zero' := by
      ext x i
      change (0 : 𝕜) * x i = 0
      exact zero_mul (x i)
    map_add' := h_add
    map_mul' f g := by
      ext x i
      change (f i * g i) * x i = f i * (g i * x i)
      exact mul_assoc (f i) (g i) (x i)
    cont := h_iso.continuous }

/-- For every topological space `X` and `[RCLike 𝕜]`, the non-unital Banach algebra `C₀(X, 𝕜)` is a
topological operator algebra (isometrically realized via pointwise multiplication on
`lp (fun _ : X ↦ 𝕜) 2`). -/
theorem isOperatorAlgebra (𝕜 X : Type*) [RCLike 𝕜] [TopologicalSpace X] :
    BanachAlgebra.IsOperatorAlgebra 𝕜 C₀(X, 𝕜) := by
  let φ := diagL2Hom 𝕜 X
  have hφ_iso : Isometry φ :=
    AddMonoidHomClass.isometry_of_norm φ.toNonUnitalAlgHom.toAddMonoidHom norm_diagL2CLM
  exact ⟨lp (fun _ : X ↦ 𝕜) 2, inferInstance, inferInstance, inferInstance,
    φ.toNonUnitalAlgHom.range, φ.isClosed_range_of_isometry hφ_iso,
    ⟨ContinuousNonUnitalAlgEquiv.ofIsometry φ hφ_iso⟩⟩

/-- The dense normed non-unital subalgebra `c₀₀(ℕ, 𝕜) ≤ C₀(ℕ, 𝕜)` of finitely supported scalar
sequences. -/
@[expose]
def finitelySupportedSubalgebra (𝕜 : Type*) [RCLike 𝕜] : NonUnitalSubalgebra 𝕜 C₀(ℕ, 𝕜) where
  carrier := { f : C₀(ℕ, 𝕜) | (Function.support (f : ℕ → 𝕜)).Finite }
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine (hf.union hg).subset ?_
    intro n hn
    simp only [Set.mem_union, Function.mem_support] at hn ⊢
    by_contra! h
    exact hn (by simp [h.1, h.2])
  mul_mem' {f g} hf _ := by
    refine hf.subset ?_
    intro n hn
    simp only [Function.mem_support] at hn ⊢
    intro hfn
    exact hn (by simp [hfn])
  smul_mem' c {f} hf := by
    refine hf.subset ?_
    intro n hn
    simp only [Function.mem_support] at hn ⊢
    intro hfn
    exact hn (by simp [hfn])

@[simp, grind =]
theorem mem_finitelySupportedSubalgebra_iff {𝕜 : Type*} [RCLike 𝕜] {f : C₀(ℕ, 𝕜)} :
    f ∈ finitelySupportedSubalgebra 𝕜 ↔ (Function.support (f : ℕ → 𝕜)).Finite := by
  rfl

/-- `finitelySupportedSubalgebra 𝕜` (`c₀₀(ℕ, 𝕜)`) is not complete under the supremum norm. -/
theorem not_completeSpace_finitelySupportedSubalgebra (𝕜 : Type*) [RCLike 𝕜] :
    ¬ CompleteSpace (finitelySupportedSubalgebra 𝕜) := by
  intro hC
  have h_closed : IsClosed ((finitelySupportedSubalgebra 𝕜 : NonUnitalSubalgebra 𝕜 C₀(ℕ, 𝕜)) :
      Set C₀(ℕ, 𝕜)) := by
    have h_range : ((finitelySupportedSubalgebra 𝕜 : NonUnitalSubalgebra 𝕜 C₀(ℕ, 𝕜)) :
        Set C₀(ℕ, 𝕜)) = Set.range (Subtype.val : finitelySupportedSubalgebra 𝕜 → C₀(ℕ, 𝕜)) :=
      Subtype.range_coe_subtype.symm
    rw [h_range]
    exact ((completeSpace_iff_isComplete_range isometry_subtype_coe.isUniformInducing).mp
      hC).isClosed
  have h_dense : Dense ((finitelySupportedSubalgebra 𝕜 : NonUnitalSubalgebra 𝕜 C₀(ℕ, 𝕜)) :
      Set C₀(ℕ, 𝕜)) := by
    have h_set : ((finitelySupportedSubalgebra 𝕜 : NonUnitalSubalgebra 𝕜 C₀(ℕ, 𝕜)) :
        Set C₀(ℕ, 𝕜)) = { f : C₀(ℕ, 𝕜) | (Function.support (f : ℕ → 𝕜)).Finite } := by
      ext f
      exact mem_finitelySupportedSubalgebra_iff
    rw [h_set]
    exact dense_setOf_finite_support
  have h_univ : ((finitelySupportedSubalgebra 𝕜 : NonUnitalSubalgebra 𝕜 C₀(ℕ, 𝕜)) :
      Set C₀(ℕ, 𝕜)) = Set.univ := by
    rw [← h_closed.closure_eq, h_dense.closure_eq]
  have h_norm_half : ‖((2 : 𝕜)⁻¹)‖ < 1 := by
    rw [norm_inv, RCLike.norm_ofNat]
    norm_num
  let g : C₀(ℕ, 𝕜) :=
    mkOfDiscrete (fun n : ℕ ↦ ((2 : 𝕜)⁻¹) ^ n) <| by
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one h_norm_half
  have hg_mem : g ∈ finitelySupportedSubalgebra 𝕜 := by
    have : g ∈ (Set.univ : Set C₀(ℕ, 𝕜)) := trivial
    rwa [← h_univ] at this
  have hg_supp : Function.support (g : ℕ → 𝕜) = Set.univ := by
    ext n
    simp [g]
  rw [mem_finitelySupportedSubalgebra_iff, hg_supp] at hg_mem
  exact Set.infinite_univ hg_mem

/-- Because `finitelySupportedSubalgebra 𝕜` is incomplete, it is not a topological operator
algebra over `𝕜`. -/
theorem not_isOperatorAlgebra_finitelySupportedSubalgebra (𝕜 : Type*) [RCLike 𝕜] :
    ¬ BanachAlgebra.IsOperatorAlgebra 𝕜 (finitelySupportedSubalgebra 𝕜) :=
  fun h ↦ not_completeSpace_finitelySupportedSubalgebra 𝕜 h.completeSpace

end OperatorWitness

end ZeroAtInftyContinuousMap
