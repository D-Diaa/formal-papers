/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.RingTheory.Idempotents.Equivalence

import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# Halmos Two-Projection Cosine–Sine Decomposition and Kato Similarity Perturbation

Establishes Halmos's two-projection canonical decomposition and Kato's norm-`< 1` projection
similarity and unitary equivalence on normed spaces and Hilbert spaces, proved under standard Lean
axioms.

## Main definitions

* `PaperLib.LinearAlgebra.Projection.halmosSubspace00`,
  `PaperLib.LinearAlgebra.Projection.halmosSubspace10`,
  `PaperLib.LinearAlgebra.Projection.halmosSubspace01`,
  `PaperLib.LinearAlgebra.Projection.halmosSubspace11`: the four trivial intersection subspaces
  `P.range ⊓ Q.range`, `P.range ⊓ Q.rangeᗮ`, `P.rangeᗮ ⊓ Q.range`, `P.rangeᗮ ⊓ Q.rangeᗮ`.
* `PaperLib.LinearAlgebra.Projection.halmosTrivialSubspace`: the trivial Halmos subspace
  `(P - Q).ker ⊔ (1 - P - Q).ker`.
* `PaperLib.LinearAlgebra.Projection.halmosGenericSubspace`,
  `PaperLib.LinearAlgebra.Projection.halmosGenericFactor`: the generic orthogonal complement and
  cosine–sine factor `P.range ⊓ halmosGenericSubspace P Q`.

## Main results

* `PaperLib.LinearAlgebra.Projection.ker_sub_eq_sup_halmos00_halmos11`,
  `PaperLib.LinearAlgebra.Projection.ker_one_sub_sub_eq_sup_halmos10_halmos01`,
  `PaperLib.LinearAlgebra.Projection.halmosTrivialSubspace_eq_sup_four`: four-summand splitting of
  `halmosTrivialSubspace P Q`.
* `PaperLib.LinearAlgebra.Projection.halmosTwoProjections_fourSummand_csBlock`: Halmos's
  four-summand orthogonal splitting and generic cosine–sine block decomposition on
  `WithLp 2 (↥E₄ × ↥E₄)`.
* `PaperLib.LinearAlgebra.Projection.katoIdempotentPair_isUnit_similar`: algebraic Kato
  similarity unit `Ring.katoIntertwiner Q P` in any unital ring.
* `PaperLib.LinearAlgebra.Projection.katoProjectionPair_normLtOne_similarIso`,
  `PaperLib.LinearAlgebra.Projection.katoProjectionPair_rangeKerIso`,
  `PaperLib.LinearAlgebra.Projection.katoStarProjectionPair_unitaryEquiv`: Kato's `‖P - Q‖ < 1`
  similarity with Neumann inverse series, Banach range/kernel isomorphisms, and Sz.-Nagy–Kato
  polar unitary equivalence.

## References

* P. R. Halmos, *Two subspaces*, Trans. Amer. Math. Soc. **144** (1969), 381–389.
* T. Kato, *Perturbation Theory for Linear Operators*, Grundlehren der mathematischen
  Wissenschaften **132**, Springer-Verlag, 1966, Ch. I, §4.6 and §6.8.
* B. Sz.-Nagy, *Perturbations des transformations autoadjointes dans l'espace de Hilbert*,
  Comment. Math. Helv. **19** (1947), 347–366.
* [J. B. Conway, *A Course in Functional Analysis*][conway1990] (1990), 2nd ed., Graduate Texts
  in Mathematics **96**, Springer-Verlag, ISBN 0-387-97245-5, Zbl 0706.46003.

## Tags

Halmos decomposition, two projections, cosine-sine form, Kato intertwiner, projection similarity,
unitary equivalence
-/

public section
noncomputable section
open scoped InnerProductSpace

namespace PaperLib.LinearAlgebra.Projection

/-! ### Section 1: Halmos Four-Summand and Generic Cosine–Sine Decomposition -/

section HalmosSubspaces

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `(1, 1)` trivial Halmos intersection block `P.range ⊓ Q.range` (`M ∩ N`). -/
def halmosSubspace00 (P Q : H →L[𝕜] H) : Submodule 𝕜 H := P.range ⊓ Q.range

/-- The `(1, 0)` trivial Halmos intersection block `P.range ⊓ Q.rangeᗮ` (`M ∩ Nᗮ`). -/
def halmosSubspace10 (P Q : H →L[𝕜] H) : Submodule 𝕜 H := P.range ⊓ Q.rangeᗮ

/-- The `(0, 1)` trivial Halmos intersection block `P.rangeᗮ ⊓ Q.range` (`Mᗮ ∩ N`). -/
def halmosSubspace01 (P Q : H →L[𝕜] H) : Submodule 𝕜 H := P.rangeᗮ ⊓ Q.range

/-- The `(0, 0)` trivial Halmos intersection block `P.rangeᗮ ⊓ Q.rangeᗮ` (`Mᗮ ∩ Nᗮ`). -/
def halmosSubspace11 (P Q : H →L[𝕜] H) : Submodule 𝕜 H := P.rangeᗮ ⊓ Q.rangeᗮ

/-- The trivial Halmos subspace `ker (P - Q) ⊔ ker (1 - P - Q)`. -/
def halmosTrivialSubspace (P Q : H →L[𝕜] H) : Submodule 𝕜 H := (P - Q).ker ⊔ (1 - P - Q).ker

/-- The generic Halmos subspace `(halmosTrivialSubspace P Q)ᗮ`. -/
def halmosGenericSubspace (P Q : H →L[𝕜] H) : Submodule 𝕜 H := (halmosTrivialSubspace P Q)ᗮ

/-- The generic Halmos factor `E₄ = P.range ⊓ halmosGenericSubspace P Q`. -/
def halmosGenericFactor (P Q : H →L[𝕜] H) : Submodule 𝕜 H := P.range ⊓ halmosGenericSubspace P Q

/-- Definitional unfolding of `halmosSubspace00`. -/
theorem halmosSubspace00_def (P Q : H →L[𝕜] H) : halmosSubspace00 P Q = P.range ⊓ Q.range := by rfl

/-- Definitional unfolding of `halmosSubspace10`. -/
theorem halmosSubspace10_def (P Q : H →L[𝕜] H) :
    halmosSubspace10 P Q = P.range ⊓ Q.rangeᗮ := by rfl

/-- Definitional unfolding of `halmosSubspace01`. -/
theorem halmosSubspace01_def (P Q : H →L[𝕜] H) :
    halmosSubspace01 P Q = P.rangeᗮ ⊓ Q.range := by rfl

/-- Definitional unfolding of `halmosSubspace11`. -/
theorem halmosSubspace11_def (P Q : H →L[𝕜] H) :
    halmosSubspace11 P Q = P.rangeᗮ ⊓ Q.rangeᗮ := by rfl

/-- Definitional unfolding of `halmosTrivialSubspace`. -/
theorem halmosTrivialSubspace_def (P Q : H →L[𝕜] H) :
    halmosTrivialSubspace P Q = (P - Q).ker ⊔ (1 - P - Q).ker := by rfl

/-- Definitional unfolding of `halmosGenericSubspace`. -/
theorem halmosGenericSubspace_def (P Q : H →L[𝕜] H) :
    halmosGenericSubspace P Q = (halmosTrivialSubspace P Q)ᗮ := by rfl

/-- Definitional unfolding of `halmosGenericFactor`. -/
theorem halmosGenericFactor_def (P Q : H →L[𝕜] H) :
    halmosGenericFactor P Q = P.range ⊓ halmosGenericSubspace P Q := by rfl

/-- Membership characterization for `halmosSubspace00`. -/
theorem mem_halmosSubspace00_iff (P Q : H →L[𝕜] H) (x : H) :
    x ∈ halmosSubspace00 P Q ↔ x ∈ P.range ∧ x ∈ Q.range := Iff.rfl

/-- Membership characterization for `halmosSubspace10`. -/
theorem mem_halmosSubspace10_iff (P Q : H →L[𝕜] H) (x : H) :
    x ∈ halmosSubspace10 P Q ↔ x ∈ P.range ∧ x ∈ Q.rangeᗮ := Iff.rfl

/-- Membership characterization for `halmosSubspace01`. -/
theorem mem_halmosSubspace01_iff (P Q : H →L[𝕜] H) (x : H) :
    x ∈ halmosSubspace01 P Q ↔ x ∈ P.rangeᗮ ∧ x ∈ Q.range := Iff.rfl

/-- Membership characterization for `halmosSubspace11`. -/
theorem mem_halmosSubspace11_iff (P Q : H →L[𝕜] H) (x : H) :
    x ∈ halmosSubspace11 P Q ↔ x ∈ P.rangeᗮ ∧ x ∈ Q.rangeᗮ := Iff.rfl

/-- Membership characterization for `halmosGenericFactor`. -/
theorem mem_halmosGenericFactor_iff (P Q : H →L[𝕜] H) (x : H) :
    x ∈ halmosGenericFactor P Q ↔ x ∈ P.range ∧ x ∈ halmosGenericSubspace P Q := Iff.rfl

/-- Self-pair `(1, 1)` Halmos subspace simplifies to `P.range`. -/
@[simp]
theorem halmosSubspace00_self (P : H →L[𝕜] H) : halmosSubspace00 P P = P.range :=
  inf_idem _

/-- Self-pair `(1, 0)` Halmos subspace vanishes. -/
@[simp]
theorem halmosSubspace10_self (P : H →L[𝕜] H) : halmosSubspace10 P P = ⊥ :=
  P.range.inf_orthogonal_eq_bot

/-- Self-pair `(0, 1)` Halmos subspace vanishes. -/
@[simp]
theorem halmosSubspace01_self (P : H →L[𝕜] H) : halmosSubspace01 P P = ⊥ :=
  (inf_comm _ _).trans P.range.inf_orthogonal_eq_bot

/-- Self-pair `(0, 0)` Halmos subspace simplifies to `P.rangeᗮ`. -/
@[simp]
theorem halmosSubspace11_self (P : H →L[𝕜] H) : halmosSubspace11 P P = P.rangeᗮ :=
  inf_idem _

/-- Self-pair trivial Halmos subspace equals `⊤`. -/
@[simp]
theorem halmosTrivialSubspace_self (P : H →L[𝕜] H) : halmosTrivialSubspace P P = ⊤ := by
  simp [halmosTrivialSubspace]

/-- Self-pair generic Halmos subspace vanishes. -/
@[simp]
theorem halmosGenericSubspace_self (P : H →L[𝕜] H) : halmosGenericSubspace P P = ⊥ := by
  simp [halmosGenericSubspace]

/-- Self-pair generic Halmos factor vanishes. -/
@[simp]
theorem halmosGenericFactor_self (P : H →L[𝕜] H) : halmosGenericFactor P P = ⊥ := by
  simp [halmosGenericFactor]

end HalmosSubspaces

section HalmosPrivateHelpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma mem_range_iff_isStarProjection {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    {P : H₁ →L[𝕜] H₁} (hP : IsStarProjection P) {x : H₁} : x ∈ P.range ↔ P x = x :=
  LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP.isIdempotentElem)

private lemma comp_one_sub_of_add_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]
    {A : E₁ →L[𝕜] E₁} {X Y : E₁ →L[𝕜] E₂} (h : X ∘L A + Y = X) : Y = X ∘L (1 - A) := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    eq_sub_iff_add_eq, add_comm]
  exact h

variable [CompleteSpace H]

private lemma mem_orthogonal_range_iff_apply_eq_zero {P : H →L[𝕜] H} (hP : IsStarProjection P)
    (x : H) : x ∈ P.rangeᗮ ↔ P x = 0 := by
  rw [P.orthogonal_range, hP.isSelfAdjoint.adjoint_eq]
  rfl

private lemma isStarProjection_restrict {P : H →L[𝕜] H} (hP : IsStarProjection P)
    {K : Submodule 𝕜 H} [CompleteSpace K] (hK : ∀ x ∈ K, P x ∈ K) :
    IsStarProjection (P.restrict hK) := by
  refine ⟨?_, ?_⟩
  · ext x
    simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hP.isIdempotentElem.eq (x : H)
  · rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm,
      ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change ⟪P (x : H), (y : H)⟫_𝕜 = ⟪(x : H), P (y : H)⟫_𝕜
    rw [← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq]

private lemma inner_starProj_coe_eq {Q : H →L[𝕜] H} (hQ : IsStarProjection Q)
    (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] (v : K) :
    ⟪Q (v : H), Q (v : H)⟫_𝕜 = ⟪v, K.orthogonalProjectionOnto (Q (v : H))⟫_𝕜 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hQ.isSelfAdjoint.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hQ.isIdempotentElem.eq,
    ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v _]

private lemma polarUnitaryOfKerEqBot {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    (T : E₁ →L[𝕜] E₂) (hT : T.ker = ⊥) (hTadj : T.adjoint.ker = ⊥) :
    ∃ V : E₁ ≃ₗᵢ[𝕜] E₂, (V : E₁ →L[𝕜] E₂) ∘L T.modulus = T ∧
      (V.symm : E₂ →L[𝕜] E₁) ∘L (V : E₁ →L[𝕜] E₂) = 1 ∧
      (V : E₁ →L[𝕜] E₂) ∘L (V.symm : E₂ →L[𝕜] E₁) = 1 ∧ DenseRange (T.modulus : E₁ → E₁) := by
  have hT_inj : Function.Injective T := LinearMap.ker_eq_bot.mp hT
  have hT_dense : DenseRange (T : E₁ → E₂) := denseRange_iff_closure_range.mpr <| by
    rw [show Set.range (T : E₁ → E₂) = (T.range : Set E₂) from rfl,
      ← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure,
      T.orthogonal_range, hTadj, Submodule.bot_orthogonal_eq_top, Submodule.top_coe]
  have hMod_dense : DenseRange (T.modulus : E₁ → E₁) := denseRange_iff_closure_range.mpr <| by
    rw [show Set.range (T.modulus : E₁ → E₁) = (T.modulus.range : Set E₁) from rfl,
      ← Submodule.topologicalClosure_coe, T.topologicalClosure_range_modulus, hT,
      Submodule.bot_orthogonal_eq_top, Submodule.top_coe]
  let V : E₁ ≃ₗᵢ[𝕜] E₂ :=
    { toFun := T.polarFactor, invFun := T.polarFactor.adjoint,
      map_add' := T.polarFactor.map_add, map_smul' := T.polarFactor.map_smul,
      left_inv := DFunLike.congr_fun (T.adjoint_polarFactor_comp_polarFactor_of_injective hT_inj),
      right_inv :=
        DFunLike.congr_fun (T.polarFactor_comp_adjoint_polarFactor_of_denseRange hT_dense),
      norm_map' := T.norm_polarFactor_apply_of_injective hT_inj }
  exact ⟨V, T.polarFactor_comp_modulus,
    T.adjoint_polarFactor_comp_polarFactor_of_injective hT_inj,
    T.polarFactor_comp_adjoint_polarFactor_of_denseRange hT_dense, hMod_dense⟩

private lemma withLpProdCongr_conj_blockOp {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    (e₁ : E₁ ≃ₗᵢ[𝕜] F₁) (e₂ : E₂ ≃ₗᵢ[𝕜] F₂)
    (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (C : E₁ →L[𝕜] E₂) (D : E₂ →L[𝕜] E₂) :
    (LinearIsometryEquiv.withLpProdCongr 2 e₁ e₂ : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)) ∘L
      ContinuousLinearMap.blockOp A B C D ∘L
      ((LinearIsometryEquiv.withLpProdCongr 2 e₁ e₂).symm : _ →L[𝕜] _) =
      ContinuousLinearMap.blockOp
        ((e₁ : E₁ →L[𝕜] F₁) ∘L A ∘L (e₁.symm : F₁ →L[𝕜] E₁))
        ((e₁ : E₁ →L[𝕜] F₁) ∘L B ∘L (e₂.symm : F₂ →L[𝕜] E₂))
        ((e₂ : E₂ →L[𝕜] F₂) ∘L C ∘L (e₁.symm : F₁ →L[𝕜] E₁))
        ((e₂ : E₂ →L[𝕜] F₂) ∘L D ∘L (e₂.symm : F₂ →L[𝕜] E₂)) := by
  ext p; apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_ <;>
    simp [LinearIsometryEquiv.withLpProdCongr_apply, LinearIsometryEquiv.withLpProdCongr_symm_apply,
      map_add]

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower in
private lemma isPositive_comp_of_commute {A B : H →L[𝕜] H} (hA : 0 ≤ A)
    (hB : B.IsPositive) (hAB : Commute A B) : (A ∘L B).IsPositive := by
  let R : H →L[𝕜] H := CFC.sqrt A
  have hRB : Commute R B := by dsimp [R]; rw [CFC.sqrt_eq_cfc]; exact hAB.cfc_nnreal NNReal.sqrt
  have hR_sa : R.adjoint = R :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint.adjoint_eq
  rw [(CFC.sqrt_mul_sqrt_self A hA).symm, show CFC.sqrt A = R from rfl,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.mul_def R B, hRB.eq, ContinuousLinearMap.mul_def]
  nth_rw 1 [← hR_sa]; exact hB.adjoint_conj R

private lemma ker_conjStarAlgEquiv_eq_bot {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[𝕜] E₂) {A : E₁ →L[𝕜] E₁} (hA : A.ker = ⊥) : (e.conjStarAlgEquiv A).ker = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] at hx
    have h1 : e.symm x = 0 := (Submodule.mem_bot (R := 𝕜)).mp
      (hA ▸ LinearMap.mem_ker.mpr (e.injective (by simpa using hx)))
    simpa using congrArg e h1

open ContinuousLinearMap (blockOp blockOp_eq_iff blockOp_mul_blockOp blockOp_one blockOp_sub
  mul_def) in
private lemma halmos_cs_block_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {C S : E →L[𝕜] E} (hcomm : Commute C S) (hcs : C ^ 2 + S ^ 2 = 1) :
    (blockOp (1 : E →L[𝕜] E) 0 0 0 - blockOp (C ^ 2) (C ∘L S) (C ∘L S) (S ^ 2)) ^ 2 =
      blockOp (S ^ 2) 0 0 (S ^ 2) ∧
    (1 - blockOp (1 : E →L[𝕜] E) 0 0 0 - blockOp (C ^ 2) (C ∘L S) (C ∘L S) (S ^ 2)) ^ 2 =
      blockOp (C ^ 2) 0 0 (C ^ 2) := by
  have h1mC2 : 1 - C ^ 2 = S ^ 2 := sub_eq_of_eq_add' hcs.symm
  have h1mS2 : 1 - S ^ 2 = C ^ 2 := sub_eq_of_eq_add hcs.symm
  refine ⟨?_, ?_⟩
  · rw [← blockOp_sub, sq, blockOp_mul_blockOp, blockOp_eq_iff]
    simp only [zero_sub, h1mC2, ← mul_def, mul_neg, neg_mul, neg_neg]
    exact ⟨by rw [← sq (C * S), hcomm.mul_pow, ← add_mul, add_comm (S ^ 2), hcs, one_mul],
      by rw [((hcomm.symm.mul_right (Commute.refl S)).pow_left 2).eq, neg_add_cancel],
      by rw [((hcomm.mul_left (Commute.refl S)).pow_right 2).eq, neg_add_cancel],
      by rw [← sq (C * S), hcomm.mul_pow, ← add_mul, hcs, one_mul]⟩
  · rw [← blockOp_one, ← blockOp_sub, ← blockOp_sub, sq, blockOp_mul_blockOp, blockOp_eq_iff]
    simp only [sub_self, sub_zero, zero_sub, h1mS2, ← mul_def, mul_neg, neg_mul, neg_neg]
    exact ⟨by rw [← sq (C * S), hcomm.mul_pow, ← mul_add, hcs, mul_one],
      by rw [(((Commute.refl C).mul_right hcomm).pow_left 2).eq, add_neg_cancel],
      by rw [(((Commute.refl C).mul_left hcomm.symm).pow_right 2).eq, add_neg_cancel],
      by rw [← sq (C * S), hcomm.mul_pow, ← mul_add, add_comm (S ^ 2), hcs, mul_one]⟩

end HalmosPrivateHelpers

section HalmosTheorem

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Kernel of `P - Q` equals `(P.range ⊓ Q.range) ⊔ (P.rangeᗮ ⊓ Q.rangeᗮ)`. -/
theorem ker_sub_eq_sup_halmos00_halmos11 {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (P - Q).ker = halmosSubspace00 P Q ⊔ halmosSubspace11 P Q := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro x hx
    have hPQ : P x = Q x := sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using hx)
    have hP2 : P (P x) = P x := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hP.isIdempotentElem.eq x
    have hQ2 : Q (Q x) = Q x := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hQ.isIdempotentElem.eq x
    have hp00 : P x ∈ halmosSubspace00 P Q :=
      ⟨(mem_range_iff_isStarProjection hP).mpr hP2,
        hPQ ▸ (mem_range_iff_isStarProjection hQ).mpr hQ2⟩
    have hx11 : x - P x ∈ halmosSubspace11 P Q :=
      ⟨(mem_orthogonal_range_iff_apply_eq_zero hP _).mpr (by rw [map_sub, hP2, sub_self]),
        (mem_orthogonal_range_iff_apply_eq_zero hQ _).mpr (by rw [map_sub, hPQ, hQ2, sub_self])⟩
    exact (by simpa only [add_sub_cancel] using Submodule.add_mem_sup hp00 hx11)
  · rintro x ⟨hxP, hxQ⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      (mem_range_iff_isStarProjection hP).mp hxP, (mem_range_iff_isStarProjection hQ).mp hxQ,
      sub_self]
  · rintro x ⟨hxP, hxQ⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      (mem_orthogonal_range_iff_apply_eq_zero hP x).mp hxP,
      (mem_orthogonal_range_iff_apply_eq_zero hQ x).mp hxQ, sub_self]

/-- Kernel of `1 - P - Q` equals `(P.range ⊓ Q.rangeᗮ) ⊔ (P.rangeᗮ ⊓ Q.range)`. -/
theorem ker_one_sub_sub_eq_sup_halmos10_halmos01 {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (1 - P - Q).ker = halmosSubspace10 P Q ⊔ halmosSubspace01 P Q := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro x hx
    have hPQ : x - P x = Q x := sub_eq_zero.mp (by
      simpa [LinearMap.mem_ker, sub_apply, one_apply_eq_self] using hx)
    have hQP : x - Q x = P x :=
      sub_eq_iff_eq_add.mpr (add_comm (Q x) (P x) ▸ sub_eq_iff_eq_add.mp hPQ)
    have hP2 : P (P x) = P x := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hP.isIdempotentElem.eq x
    have hQ2 : Q (Q x) = Q x := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hQ.isIdempotentElem.eq x
    have hp10 : P x ∈ halmosSubspace10 P Q :=
      ⟨(mem_range_iff_isStarProjection hP).mpr hP2,
        (mem_orthogonal_range_iff_apply_eq_zero hQ _).mpr (by rw [← hQP, map_sub, hQ2, sub_self])⟩
    have hq01 : Q x ∈ halmosSubspace01 P Q :=
      ⟨(mem_orthogonal_range_iff_apply_eq_zero hP _).mpr (by rw [← hPQ, map_sub, hP2, sub_self]),
        (mem_range_iff_isStarProjection hQ).mpr hQ2⟩
    exact (by rw [← hPQ, add_sub_cancel] : P x + Q x = x) ▸ Submodule.add_mem_sup hp10 hq01
  · rintro x ⟨hxP, hxQ⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_apply, one_apply_eq_self,
      (mem_range_iff_isStarProjection hP).mp hxP,
      (mem_orthogonal_range_iff_apply_eq_zero hQ x).mp hxQ, sub_self, sub_zero]
  · rintro x ⟨hxP, hxQ⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_apply, one_apply_eq_self,
      (mem_orthogonal_range_iff_apply_eq_zero hP x).mp hxP,
      (mem_range_iff_isStarProjection hQ).mp hxQ, sub_zero, sub_self]

/-- The trivial Halmos subspace equals `H₀₀ ⊔ H₁₀ ⊔ H₀₁ ⊔ H₁₁`. -/
theorem halmosTrivialSubspace_eq_sup_four {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    halmosTrivialSubspace P Q = halmosSubspace00 P Q ⊔ halmosSubspace10 P Q ⊔
      halmosSubspace01 P Q ⊔ halmosSubspace11 P Q := by
  rw [halmosTrivialSubspace_def, ker_sub_eq_sup_halmos00_halmos11 hP hQ,
    ker_one_sub_sub_eq_sup_halmos10_halmos01 hP hQ]
  ac_rfl

omit [CompleteSpace H] in
private lemma halmos_four_isOrtho {P Q : H →L[𝕜] H} :
    (halmosSubspace00 P Q).IsOrtho (halmosSubspace10 P Q) ∧
    (halmosSubspace00 P Q).IsOrtho (halmosSubspace01 P Q) ∧
    (halmosSubspace00 P Q).IsOrtho (halmosSubspace11 P Q) ∧
    (halmosSubspace10 P Q).IsOrtho (halmosSubspace01 P Q) ∧
    (halmosSubspace10 P Q).IsOrtho (halmosSubspace11 P Q) ∧
    (halmosSubspace01 P Q).IsOrtho (halmosSubspace11 P Q) :=
  ⟨(Submodule.isOrtho_orthogonal_right Q.range).mono inf_le_right inf_le_right,
   (Submodule.isOrtho_orthogonal_right P.range).mono inf_le_left inf_le_left,
   (Submodule.isOrtho_orthogonal_right P.range).mono inf_le_left inf_le_left,
   (Submodule.isOrtho_orthogonal_right P.range).mono inf_le_left inf_le_left,
   (Submodule.isOrtho_orthogonal_right P.range).mono inf_le_left inf_le_left,
   (Submodule.isOrtho_orthogonal_right Q.range).mono inf_le_right inf_le_right⟩

private lemma halmos_generic_subspace_invariant {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (∀ x ∈ halmosGenericSubspace P Q, P x ∈ halmosGenericSubspace P Q) ∧
    (∀ x ∈ halmosGenericSubspace P Q, Q x ∈ halmosGenericSubspace P Q) := by
  have htriv : ∀ u ∈ halmosTrivialSubspace P Q,
      P u ∈ halmosTrivialSubspace P Q ∧ Q u ∈ halmosTrivialSubspace P Q := by
    intro u hu
    rw [halmosTrivialSubspace_eq_sup_four hP hQ] at hu ⊢
    rcases Submodule.mem_sup.mp hu with ⟨a, ha, b11, hb11, rfl⟩
    rcases Submodule.mem_sup.mp ha with ⟨c, hc, b01, hb01, rfl⟩
    rcases Submodule.mem_sup.mp hc with ⟨b00, hb00, b10, hb10, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [map_add, (mem_range_iff_isStarProjection hP).mp hb00.1,
        (mem_range_iff_isStarProjection hP).mp hb10.1,
        (mem_orthogonal_range_iff_apply_eq_zero hP _).mp hb01.1,
        (mem_orthogonal_range_iff_apply_eq_zero hP _).mp hb11.1, add_zero]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.add_mem_sup hb00 hb10))
    · simp only [map_add, (mem_range_iff_isStarProjection hQ).mp hb00.2,
        (mem_orthogonal_range_iff_apply_eq_zero hQ _).mp hb10.2,
        (mem_range_iff_isStarProjection hQ).mp hb01.2,
        (mem_orthogonal_range_iff_apply_eq_zero hQ _).mp hb11.2, add_zero]
      exact Submodule.mem_sup_left (Submodule.add_mem_sup (Submodule.mem_sup_left hb00) hb01)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
  · rw [halmosGenericSubspace_def, Submodule.mem_orthogonal]
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left]
    first | rw [hP.isSelfAdjoint.adjoint_eq]
            exact Submodule.inner_right_of_mem_orthogonal (htriv u hu).1 hx
          | rw [hQ.isSelfAdjoint.adjoint_eq]
            exact Submodule.inner_right_of_mem_orthogonal (htriv u hu).2 hx

omit [CompleteSpace H] in
private lemma halmos_generic_ker_eq_bot {P Q : H →L[𝕜] H}
    (hPg : ∀ x ∈ halmosGenericSubspace P Q, P x ∈ halmosGenericSubspace P Q)
    (hQg : ∀ x ∈ halmosGenericSubspace P Q, Q x ∈ halmosGenericSubspace P Q) :
    (P.restrict hPg - Q.restrict hQg).ker = ⊥ ∧ (1 - P.restrict hPg - Q.restrict hQg).ker = ⊥ := by
  refine ⟨eq_bot_iff.mpr fun x hx ↦ Subtype.ext (inner_self_eq_zero (𝕜 := 𝕜).mp ?_),
    eq_bot_iff.mpr fun x hx ↦ Subtype.ext (inner_self_eq_zero (𝕜 := 𝕜).mp ?_)⟩
  · exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_left (by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero]
      exact congrArg Subtype.val (sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using hx)))) x.2
  · exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_sup_right (by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_apply, one_apply_eq_self,
        sub_eq_zero]
      exact congrArg Subtype.val (sub_eq_zero.mp (by
        simpa [LinearMap.mem_ker, sub_apply, one_apply_eq_self] using hx)))) x.2

private lemma halmos_generic_mem_range_zero {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    {P_g Q_g : H₁ →L[𝕜] H₁} (hPg : IsStarProjection P_g)
    (hker_sub : (P_g - Q_g).ker = ⊥) (hker_one : (1 - P_g - Q_g).ker = ⊥) :
    (∀ x ∈ P_g.range, Q_g x = 0 → x = 0) ∧ (∀ x ∈ P_g.range, (1 - Q_g) x = 0 → x = 0) ∧
    (∀ x ∈ P_g.rangeᗮ, Q_g x = 0 → x = 0) ∧ (∀ x ∈ P_g.rangeᗮ, (1 - Q_g) x = 0 → x = 0) := by
  have h_sub (x : H₁) (h : (P_g - Q_g) x = 0) : x = 0 :=
    (Submodule.mem_bot (R := 𝕜)).mp (hker_sub ▸ (h : x ∈ (P_g - Q_g).ker))
  have h_one (x : H₁) (h : (1 - P_g - Q_g) x = 0) : x = 0 :=
    (Submodule.mem_bot (R := 𝕜)).mp (hker_one ▸ (h : x ∈ (1 - P_g - Q_g).ker))
  have h1Q (x : H₁) (h : (1 - Q_g) x = 0) : Q_g x = x :=
    (sub_eq_zero.mp (by simpa [sub_apply, one_apply_eq_self] using h)).symm
  refine ⟨fun x hx hQ0 ↦ h_one x ?_, fun x hx hQ1 ↦ h_sub x ?_,
      fun x hx hQ0 ↦ h_sub x ?_, fun x hx hQ1 ↦ h_one x ?_⟩
  · rw [sub_apply, sub_apply, one_apply_eq_self, (mem_range_iff_isStarProjection hPg).mp hx,
      hQ0, sub_self, sub_zero]
  · rw [sub_apply, (mem_range_iff_isStarProjection hPg).mp hx, h1Q x hQ1, sub_self]
  · rw [sub_apply, (mem_orthogonal_range_iff_apply_eq_zero hPg x).mp hx, hQ0, sub_self]
  · rw [sub_apply, sub_apply, one_apply_eq_self,
      (mem_orthogonal_range_iff_apply_eq_zero hPg x).mp hx, h1Q x hQ1, sub_zero, sub_self]

private lemma ker_projBlock_eq_bot_aux {H₁ E_out : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup E_out] [InnerProductSpace 𝕜 E_out]
    {Q_g : H₁ →L[𝕜] H₁} (hQg : IsStarProjection Q_g) (K : Submodule 𝕜 H₁) [CompleteSpace K]
    {B : ↥K →L[𝕜] ↥K} (hB_proj : ∀ u : ↥K, K.orthogonalProjectionOnto (Q_g (u : H₁)) = B u)
    {C_op : ↥K →L[𝕜] E_out} {D_op : E_out →L[𝕜] ↥K} (hcomp : D_op ∘L C_op = B ∘L (1 - B))
    (hzero1 : ∀ v : ↥K, Q_g (v : H₁) = 0 → v = 0)
    (hzero2 : ∀ u : ↥K, (1 - Q_g) (u : H₁) = 0 → u = 0) : C_op.ker = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
  have hBv : B ((1 - B) u) = 0 := by
    simpa [ContinuousLinearMap.comp_apply, hu] using (DFunLike.congr_fun hcomp u).symm
  have hv0 : (1 - B) u = 0 := hzero1 ((1 - B) u) (inner_self_eq_zero.mp (by
    rw [inner_starProj_coe_eq hQg K ((1 - B) u), hB_proj, hBv, inner_zero_right]))
  have huB : B u = u := (sub_eq_zero.mp (by simpa [sub_apply, one_apply_eq_self] using hv0)).symm
  exact hzero2 u (inner_self_eq_zero.mp (by
    rw [inner_starProj_coe_eq hQg.one_sub K u]
    have hsub : K.orthogonalProjectionOnto ((1 - Q_g) (u : H₁)) = u - B u := by
      rw [sub_apply, one_apply_eq_self, map_sub,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, hB_proj]
    rw [hsub, huB, sub_self, inner_zero_right]))

section HalmosGenericSplit

open ContinuousLinearMap (blockOp blockOp_eq_iff blockOp_mul_blockOp
  conj_orthogonalDecomposition_eq_blockOp subspaceBlock11_apply subspaceBlock22_apply
  subspaceBlock12_def subspaceBlock21_def subspaceBlock12_eq_zero_iff subspaceBlock21_eq_zero_iff
  comp_assoc comp_apply mul_def one_def id_comp comp_id adjoint_comp comp_zero zero_comp
  sub_comp comp_sub nonneg_iff_isPositive modulus_comp_modulus ker_modulus
  commute_modulus_of_commute eq_modulus_iff)

private lemma lie_conj_sub_sq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) (A B : E →L[𝕜] E) :
    (U : E →L[𝕜] F) ∘L ((A - B) ^ 2) ∘L (U.symm : F →L[𝕜] E) =
      ((U : E →L[𝕜] F) ∘L A ∘L (U.symm : F →L[𝕜] E) -
        (U : E →L[𝕜] F) ∘L B ∘L (U.symm : F →L[𝕜] E)) ^ 2 ∧
    (U : E →L[𝕜] F) ∘L ((1 - A - B) ^ 2) ∘L (U.symm : F →L[𝕜] E) =
      (1 - (U : E →L[𝕜] F) ∘L A ∘L (U.symm : F →L[𝕜] E) -
        (U : E →L[𝕜] F) ∘L B ∘L (U.symm : F →L[𝕜] E)) ^ 2 := by
  have hu_inv : (U.symm : F →L[𝕜] E) ∘L (U : E →L[𝕜] F) = 1 :=
    ContinuousLinearMap.ext fun x ↦ U.symm_apply_apply x
  have hu_id : (U : E →L[𝕜] F) ∘L 1 ∘L (U.symm : F →L[𝕜] E) = 1 :=
    ContinuousLinearMap.ext fun y ↦ U.apply_symm_apply y
  have hconj (X : E →L[𝕜] E) : (U : E →L[𝕜] F) ∘L (X ^ 2) ∘L (U.symm : F →L[𝕜] E) =
      ((U : E →L[𝕜] F) ∘L X ∘L (U.symm : F →L[𝕜] E)) ^ 2 := by
    rw [sq, sq, mul_def, mul_def]
    simp only [comp_assoc]
    rw [← comp_assoc (U.symm : F →L[𝕜] E), hu_inv, one_def, id_comp]
  exact ⟨by rw [hconj, sub_comp, comp_sub],
    by rw [hconj, sub_comp, sub_comp, comp_sub, comp_sub, hu_id]⟩

private lemma eq_of_comp_denseRange {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    {M : E₁ →L[𝕜] E₁} (hM : DenseRange (M : E₁ → E₁)) {A B : E₁ →L[𝕜] E₂}
    (h : A ∘L M = B ∘L M) : A = B :=
  DFunLike.coe_injective <| hM.equalizer A.continuous B.continuous <|
    funext fun x ↦ DFunLike.congr_fun h x

private lemma halmos_cs_on_equiv {H₁ E₄ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup E₄] [InnerProductSpace 𝕜 E₄] [CompleteSpace E₄]
    {P_g Q_g : H₁ →L[𝕜] H₁} (hPg : IsStarProjection P_g) (hQg : IsStarProjection Q_g)
    (hker_sub : (P_g - Q_g).ker = ⊥) (hker_one : (1 - P_g - Q_g).ker = ⊥)
    (e : ↥P_g.range ≃ₗᵢ[𝕜] E₄) :
    ∃ (U : H₁ ≃ₗᵢ[𝕜] WithLp 2 (E₄ × E₄)) (C S : E₄ →L[𝕜] E₄),
      C.IsPositive ∧ S.IsPositive ∧ 0 ≤ C ∧ 0 ≤ S ∧ Commute C S ∧
      C ^ 2 + S ^ 2 = 1 ∧ C.ker = ⊥ ∧ S.ker = ⊥ ∧
      (U : H₁ →L[𝕜] WithLp 2 (E₄ × E₄)) ∘L P_g ∘L
        (U.symm : WithLp 2 (E₄ × E₄) →L[𝕜] H₁) = blockOp 1 0 0 0 ∧
      (U : H₁ →L[𝕜] WithLp 2 (E₄ × E₄)) ∘L Q_g ∘L
        (U.symm : WithLp 2 (E₄ × E₄) →L[𝕜] H₁) = blockOp (C ^ 2) (C ∘L S) (C ∘L S) (S ^ 2) ∧
      (U : H₁ →L[𝕜] WithLp 2 (E₄ × E₄)) ∘L ((P_g - Q_g) ^ 2) ∘L
        (U.symm : WithLp 2 (E₄ × E₄) →L[𝕜] H₁) = blockOp (S ^ 2) 0 0 (S ^ 2) ∧
      (U : H₁ →L[𝕜] WithLp 2 (E₄ × E₄)) ∘L ((1 - P_g - Q_g) ^ 2) ∘L
        (U.symm : WithLp 2 (E₄ × E₄) →L[𝕜] H₁) = blockOp (C ^ 2) 0 0 (C ^ 2) := by
  -- Step 1: Decompose `H₁` along `M₀ = P_g.range` and derive block idempotence identities
  let M₀ := P_g.range
  have : CompleteSpace ↥M₀ :=
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range hPg.isIdempotentElem).completeSpace_coe
  have : CompleteSpace ↥M₀ᗮ := M₀.isClosed_orthogonal.completeSpace_coe
  let Q₁₁ := Q_g.subspaceBlock11 M₀
  let Q₁₂ := Q_g.subspaceBlock12 M₀
  let Q₂₁ := Q_g.subspaceBlock21 M₀
  let Q₂₂ := Q_g.subspaceBlock22 M₀
  have hQ_b := conj_orthogonalDecomposition_eq_blockOp Q_g M₀
  have hP_b : (M₀.orthogonalDecomposition : H₁ →L[𝕜] WithLp 2 (↥M₀ × ↥M₀ᗮ)) ∘L P_g ∘L
      (M₀.orthogonalDecomposition.symm : WithLp 2 (↥M₀ × ↥M₀ᗮ) →L[𝕜] H₁) = blockOp 1 0 0 0 := by
    rw [conj_orthogonalDecomposition_eq_blockOp P_g M₀,
      show P_g.subspaceBlock11 M₀ = 1 by
        ext u
        simp [subspaceBlock11_apply, (mem_range_iff_isStarProjection hPg).mp u.2],
      (subspaceBlock12_eq_zero_iff P_g M₀).mpr fun x hx ↦
        (mem_orthogonal_range_iff_apply_eq_zero hPg x).mp hx ▸ zero_mem _,
      (subspaceBlock21_eq_zero_iff P_g M₀).mpr fun x _ ↦ ⟨x, rfl⟩,
      show P_g.subspaceBlock22 M₀ = 0 by
        ext v
        simp [subspaceBlock22_apply, (mem_orthogonal_range_iff_apply_eq_zero hPg v.1).mp v.2]]
  have hQ_sq : blockOp Q₁₁ Q₁₂ Q₂₁ Q₂₂ * blockOp Q₁₁ Q₁₂ Q₂₁ Q₂₂ = blockOp Q₁₁ Q₁₂ Q₂₁ Q₂₂ := by
    rw [← hQ_b, mul_def]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    change (M₀.orthogonalDecomposition : _) (Q_g (M₀.orthogonalDecomposition.symm
      (M₀.orthogonalDecomposition (Q_g (M₀.orthogonalDecomposition.symm z))))) = _
    rw [M₀.orthogonalDecomposition.symm_apply_apply, ← comp_apply, ← mul_def,
      hQg.isIdempotentElem.eq]
    rfl
  rw [blockOp_mul_blockOp, blockOp_eq_iff] at hQ_sq
  rcases hQ_sq with ⟨hb11, -, hb21, hb22⟩
  have hQ12_Q21 := comp_one_sub_of_add_eq hb11
  have hQ21_Q12 := comp_one_sub_of_add_eq ((add_comm _ _).trans hb22)
  have hT_adj : Q₂₁.adjoint = Q₁₂ := by
    dsimp only [Q₂₁, Q₁₂]
    rw [subspaceBlock21_def Q_g M₀, subspaceBlock12_def, adjoint_comp, adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hQg.isSelfAdjoint.adjoint_eq, comp_assoc]
  -- Step 2: Construct polar unitary `V : M₀ ≃ₗᵢ[𝕜] M₀ᗮ` for the off-diagonal block `Q₂₁`
  obtain ⟨hz1, hz2, hz3, hz4⟩ := halmos_generic_mem_range_zero hPg hker_sub hker_one
  have hQ21_ker := ker_projBlock_eq_bot_aux hQg M₀ (fun u ↦ (Q_g.subspaceBlock11_apply M₀ u).symm)
    hQ12_Q21 (fun v hv ↦ Subtype.ext (hz1 v.1 v.2 hv)) (fun u hu ↦ Subtype.ext (hz2 u.1 u.2 hu))
  have hQ12_ker := ker_projBlock_eq_bot_aux hQg M₀ᗮ (fun v ↦ (Q_g.subspaceBlock22_apply M₀ v).symm)
    hQ21_Q12 (fun z hz ↦ Subtype.ext (hz3 z.1 z.2 hz)) (fun w hw ↦ Subtype.ext (hz4 w.1 w.2 hw))
  let T : ↥M₀ →L[𝕜] ↥M₀ᗮ := Q₂₁
  have hT_gram : T.adjoint ∘L T = Q₁₁ ∘L (1 - Q₁₁) := by rw [hT_adj, hQ12_Q21]
  obtain ⟨V, hV_comp_mod, hV_adj_V, _, hMod_dense⟩ :=
    polarUnitaryOfKerEqBot T hQ21_ker (hT_adj.symm ▸ hQ12_ker)
  -- Step 3: Form commuting moduli `C₀, S₀` on `M₀` and identify conjugated blocks of `Q_g`
  have hM₀_sub_adj : M₀.subtypeL.adjoint ∘L M₀.subtypeL = 1 := ContinuousLinearMap.ext fun u ↦ by
    rw [comp_apply, Submodule.adjoint_subtypeL]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u
  have hQ11_gram : (Q_g ∘L M₀.subtypeL).adjoint ∘L (Q_g ∘L M₀.subtypeL) = Q₁₁ := by
    rw [adjoint_comp, comp_assoc, ← comp_assoc Q_g.adjoint, hQg.isSelfAdjoint.adjoint_eq,
      ← mul_def Q_g, hQg.isIdempotentElem.eq]
    rfl
  have h1mQ11_gram : ((1 - Q_g) ∘L M₀.subtypeL).adjoint ∘L ((1 - Q_g) ∘L M₀.subtypeL) =
      1 - Q₁₁ := by
    rw [adjoint_comp, comp_assoc, ← comp_assoc (1 - Q_g).adjoint,
      hQg.one_sub.isSelfAdjoint.adjoint_eq, ← mul_def (1 - Q_g),
      hQg.one_sub.isIdempotentElem.eq, sub_comp, one_def, id_comp, comp_sub, hM₀_sub_adj]
    rfl
  let C₀ := (Q_g ∘L M₀.subtypeL).modulus
  let S₀ := ((1 - Q_g) ∘L M₀.subtypeL).modulus
  have hC₀_2 : C₀ ∘L C₀ = Q₁₁ := by rw [modulus_comp_modulus, hQ11_gram]
  have hS₀_2 : S₀ ∘L S₀ = 1 - Q₁₁ := by rw [modulus_comp_modulus, h1mQ11_gram]
  have hcs : Commute C₀ S₀ := commute_modulus_of_commute (by
    rw [h1mQ11_gram]
    exact (commute_modulus_of_commute (by
      rw [hQ11_gram]
      exact (Commute.one_left Q₁₁).sub_left (Commute.refl Q₁₁))).symm)
  have hC₀S₀_mod : C₀ ∘L S₀ = T.modulus := by
    refine eq_modulus_iff.mpr ⟨isPositive_comp_of_commute
      (Q_g ∘L M₀.subtypeL).modulus_nonneg ((1 - Q_g) ∘L M₀.subtypeL).isPositive_modulus hcs, ?_⟩
    rw [comp_assoc, ← comp_assoc S₀ C₀ S₀, ← mul_def S₀ C₀, hcs.symm.eq, mul_def,
      comp_assoc C₀ S₀ S₀, ← comp_assoc C₀ C₀ (S₀ ∘L S₀), hC₀_2, hS₀_2, hT_gram]
  have h22 : (V.symm : ↥M₀ᗮ →L[𝕜] ↥M₀) ∘L Q₂₂ ∘L (V : ↥M₀ →L[𝕜] ↥M₀ᗮ) = 1 - Q₁₁ := by
    have hc : (1 - Q₁₁) ∘L T.modulus = T.modulus ∘L (1 - Q₁₁) := by
      simpa only [mul_def] using (commute_modulus_of_commute (T := T) (by
        rw [hT_gram]
        exact ((Commute.one_left _).sub_left (Commute.refl _)).mul_right
          (Commute.refl _))).eq
    have hQ22_V : Q₂₂ ∘L (V : ↥M₀ →L[𝕜] ↥M₀ᗮ) = (V : ↥M₀ →L[𝕜] ↥M₀ᗮ) ∘L (1 - Q₁₁) := by
      refine eq_of_comp_denseRange hMod_dense ?_
      rw [comp_assoc, hV_comp_mod]
      change Q₂₂ ∘L Q₂₁ = _
      rw [comp_one_sub_of_add_eq hb21]
      change T ∘L (1 - Q₁₁) = _
      conv_lhs => rw [← hV_comp_mod, comp_assoc, ← hc, ← comp_assoc]
    rw [hQ22_V, ← comp_assoc, hV_adj_V, one_def, id_comp]
  have h21 : (V.symm : ↥M₀ᗮ →L[𝕜] ↥M₀) ∘L Q₂₁ = C₀ ∘L S₀ := by
    change (V.symm : ↥M₀ᗮ →L[𝕜] ↥M₀) ∘L T = C₀ ∘L S₀
    rw [← hV_comp_mod, ← comp_assoc, hV_adj_V, one_def, id_comp, hC₀S₀_mod]
  have h12 : Q₁₂ ∘L (V : ↥M₀ →L[𝕜] ↥M₀ᗮ) = C₀ ∘L S₀ := by
    have hadj := congrArg ContinuousLinearMap.adjoint h21
    rw [adjoint_comp, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
      LinearIsometryEquiv.symm_symm, hT_adj, ((1 - Q_g) ∘L M₀.subtypeL).adjoint_modulus,
      (Q_g ∘L M₀.subtypeL).adjoint_modulus] at hadj
    rw [← mul_def C₀ S₀, hcs.eq, mul_def]
    exact hadj
  -- Step 4: Conjugate along `e : M₀ ≃ₗᵢ[𝕜] E₄` and derive `(P_g - Q_g)²` and `(1 - P_g - Q_g)²`
  let e₂ := V.symm.trans e
  let U₂ := LinearIsometryEquiv.withLpProdCongr 2 e e₂
  let U := M₀.orthogonalDecomposition.trans U₂
  let C := e.conjStarAlgEquiv C₀
  let S := e.conjStarAlgEquiv S₀
  have hpos {X : ↥M₀ →L[𝕜] ↥M₀} (hX : X.IsPositive) : (e.conjStarAlgEquiv X).IsPositive := by
    rw [e.conjStarAlgEquiv_apply X, ← LinearIsometryEquiv.adjoint_eq_symm]
    exact hX.conj_adjoint (e : ↥M₀ →L[𝕜] E₄)
  have hC_pos := hpos (Q_g ∘L M₀.subtypeL).isPositive_modulus
  have hS_pos := hpos ((1 - Q_g) ∘L M₀.subtypeL).isPositive_modulus
  have hC_comm_S := hcs.map e.conjStarAlgEquiv
  have hC2S2 : C ^ 2 + S ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add,
      show C₀ ^ 2 + S₀ ^ 2 = 1 by rw [sq, sq, mul_def, mul_def, hC₀_2, hS₀_2, add_sub_cancel],
      map_one]
  have hconj_d (X : H₁ →L[𝕜] H₁) : (U : H₁ →L[𝕜] WithLp 2 (E₄ × E₄)) ∘L X ∘L
      (U.symm : WithLp 2 (E₄ × E₄) →L[𝕜] H₁) =
      (U₂ : WithLp 2 (↥M₀ × ↥M₀ᗮ) →L[𝕜] WithLp 2 (E₄ × E₄)) ∘L
        ((M₀.orthogonalDecomposition : H₁ →L[𝕜] WithLp 2 (↥M₀ × ↥M₀ᗮ)) ∘L X ∘L
          (M₀.orthogonalDecomposition.symm : WithLp 2 (↥M₀ × ↥M₀ᗮ) →L[𝕜] H₁)) ∘L
        (U₂.symm : WithLp 2 (E₄ × E₄) →L[𝕜] WithLp 2 (↥M₀ × ↥M₀ᗮ)) := rfl
  have hU_P : (U : H₁ →L[𝕜] WithLp 2 (E₄ × E₄)) ∘L P_g ∘L
      (U.symm : WithLp 2 (E₄ × E₄) →L[𝕜] H₁) = blockOp 1 0 0 0 := by
    rw [hconj_d, hP_b, withLpProdCongr_conj_blockOp, blockOp_eq_iff]
    simp only [one_def, comp_zero, zero_comp]
    exact ⟨ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x, trivial, trivial, trivial⟩
  have hU_Q : (U : H₁ →L[𝕜] WithLp 2 (E₄ × E₄)) ∘L Q_g ∘L
      (U.symm : WithLp 2 (E₄ × E₄) →L[𝕜] H₁) = blockOp (C ^ 2) (C ∘L S) (C ∘L S) (S ^ 2) := by
    rw [hconj_d, hQ_b, withLpProdCongr_conj_blockOp, blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change e.conjStarAlgEquiv Q₁₁ = (e.conjStarAlgEquiv C₀) ^ 2
      rw [← hC₀_2, ← mul_def, ← sq, map_pow]
    · change (e : ↥M₀ →L[𝕜] E₄) ∘L Q₁₂ ∘L ((V : ↥M₀ →L[𝕜] ↥M₀ᗮ) ∘L (e.symm : E₄ →L[𝕜] ↥M₀)) = _
      rw [← comp_assoc Q₁₂, h12]
      exact map_mul e.conjStarAlgEquiv C₀ S₀
    · change ((e : ↥M₀ →L[𝕜] E₄) ∘L (V.symm : ↥M₀ᗮ →L[𝕜] ↥M₀)) ∘L Q₂₁ ∘L
          (e.symm : E₄ →L[𝕜] ↥M₀) = _
      rw [comp_assoc (e : ↥M₀ →L[𝕜] E₄), ← comp_assoc (V.symm : ↥M₀ᗮ →L[𝕜] ↥M₀), h21]
      exact map_mul e.conjStarAlgEquiv C₀ S₀
    · change ((e : ↥M₀ →L[𝕜] E₄) ∘L (V.symm : ↥M₀ᗮ →L[𝕜] ↥M₀)) ∘L Q₂₂ ∘L
          ((V : ↥M₀ →L[𝕜] ↥M₀ᗮ) ∘L (e.symm : E₄ →L[𝕜] ↥M₀)) = _
      rw [comp_assoc (e : ↥M₀ →L[𝕜] E₄), ← comp_assoc Q₂₂,
        ← comp_assoc (V.symm : ↥M₀ᗮ →L[𝕜] ↥M₀), h22, ← hS₀_2]
      exact map_pow e.conjStarAlgEquiv S₀ 2
  have hC₀_k := (ker_modulus (Q_g ∘L M₀.subtypeL)).trans
    (eq_bot_iff.mpr fun u hu ↦ Subtype.ext (hz1 u.1 u.2 hu))
  have hS₀_k := (ker_modulus ((1 - Q_g) ∘L M₀.subtypeL)).trans
    (eq_bot_iff.mpr fun u hu ↦ Subtype.ext (hz2 u.1 u.2 hu))
  have hsq := halmos_cs_block_sq hC_comm_S hC2S2
  have hconj := lie_conj_sub_sq U P_g Q_g
  exact ⟨U, C, S, hC_pos, hS_pos, nonneg_iff_isPositive.mpr hC_pos,
    nonneg_iff_isPositive.mpr hS_pos, hC_comm_S, hC2S2, ker_conjStarAlgEquiv_eq_bot e hC₀_k,
    ker_conjStarAlgEquiv_eq_bot e hS₀_k, hU_P, hU_Q,
    by rw [hconj.1, hU_P, hU_Q, hsq.1], by rw [hconj.2, hU_P, hU_Q, hsq.2]⟩

end HalmosGenericSplit

omit [CompleteSpace H] in
private lemma starProjection_fourBlock_decomp {R : H →L[𝕜] H}
    {S₁ S₂ T₁ T₂ H_gen : Submodule 𝕜 H} [S₁.HasOrthogonalProjection]
    [S₂.HasOrthogonalProjection] [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection]
    [H_gen.HasOrthogonalProjection]
    (hsum : S₁.starProjection + S₂.starProjection + T₁.starProjection +
      T₂.starProjection + H_gen.starProjection = 1)
    (hS₁ : ∀ x ∈ S₁, R x = x) (hS₂ : ∀ x ∈ S₂, R x = x)
    (hT₁ : ∀ x ∈ T₁, R x = 0) (hT₂ : ∀ x ∈ T₂, R x = 0)
    (hG : ∀ x ∈ H_gen, R x ∈ H_gen) :
    R = S₁.starProjection + S₂.starProjection +
      H_gen.starProjection ∘L R ∘L H_gen.starProjection := by
  ext x
  have hx := DFunLike.congr_fun hsum x
  rw [one_apply_eq_self] at hx
  conv_lhs => arg 2; rw [← hx]
  simp only [map_add, add_apply, ContinuousLinearMap.comp_apply,
    hS₁ _ (S₁.starProjection_apply_mem x), hS₂ _ (S₂.starProjection_apply_mem x),
    hT₁ _ (T₁.starProjection_apply_mem x), hT₂ _ (T₂.starProjection_apply_mem x), add_zero]
  rw [Submodule.starProjection_eq_self_iff.mpr (hG _ (H_gen.starProjection_apply_mem x))]

/-- **Halmos Two-Projection Decomposition**: Orthogonal projections `P, Q : H →L[𝕜] H` split `H`
into four trivial blocks (`ker (P - Q) ⊔ ker (1 - P - Q)`) and a generic complement
`H_gen ≃ₗᵢ[𝕜] WithLp 2 (E₄ × E₄)` reducing `P, Q` to cosine–sine block operators. -/
theorem halmosTwoProjections_fourSummand_csBlock {P Q : H →L[𝕜] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∃ (H₀₀ H₁₀ H₀₁ H₁₁ H_gen E₄ : Submodule 𝕜 H)
      (_ : CompleteSpace H₀₀) (_ : CompleteSpace H₁₀) (_ : CompleteSpace H₀₁)
        (_ : CompleteSpace H₁₁)
      (_ : CompleteSpace H_gen) (_ : CompleteSpace E₄)
      (hPg : ∀ x ∈ H_gen, P x ∈ H_gen) (hQg : ∀ x ∈ H_gen, Q x ∈ H_gen)
      (U : ↥H_gen ≃ₗᵢ[𝕜] WithLp 2 (↥E₄ × ↥E₄)) (C S : ↥E₄ →L[𝕜] ↥E₄),
      H₀₀ = P.range ⊓ Q.range ∧ H₁₀ = P.range ⊓ Q.rangeᗮ ∧
      H₀₁ = P.rangeᗮ ⊓ Q.range ∧ H₁₁ = P.rangeᗮ ⊓ Q.rangeᗮ ∧
      H_gen = (H₀₀ ⊔ H₁₀ ⊔ H₀₁ ⊔ H₁₁)ᗮ ∧ E₄ = P.range ⊓ H_gen ∧
      H₀₀.IsOrtho H₁₀ ∧ H₀₀.IsOrtho H₀₁ ∧ H₀₀.IsOrtho H₁₁ ∧ H₀₀.IsOrtho H_gen ∧
      H₁₀.IsOrtho H₀₁ ∧ H₁₀.IsOrtho H₁₁ ∧ H₁₀.IsOrtho H_gen ∧
      H₀₁.IsOrtho H₁₁ ∧ H₀₁.IsOrtho H_gen ∧ H₁₁.IsOrtho H_gen ∧
      H₀₀ ⊔ H₁₀ ⊔ H₀₁ ⊔ H₁₁ ⊔ H_gen = ⊤ ∧
      H₀₀ ⊔ H₁₁ = (P - Q).ker ∧ H₁₀ ⊔ H₀₁ = (1 - P - Q).ker ∧
      H₀₀.starProjection + H₁₀.starProjection + H₀₁.starProjection +
        H₁₁.starProjection + H_gen.starProjection = 1 ∧
      (∀ x ∈ H₀₀, P x = x ∧ Q x = x) ∧ (∀ x ∈ H₁₀, P x = x ∧ Q x = 0) ∧
      (∀ x ∈ H₀₁, P x = 0 ∧ Q x = x) ∧ (∀ x ∈ H₁₁, P x = 0 ∧ Q x = 0) ∧
      P = H₀₀.starProjection + H₁₀.starProjection +
        H_gen.starProjection ∘L P ∘L H_gen.starProjection ∧
      Q = H₀₀.starProjection + H₀₁.starProjection +
        H_gen.starProjection ∘L Q ∘L H_gen.starProjection ∧
      C.IsPositive ∧ S.IsPositive ∧ 0 ≤ C ∧ 0 ≤ S ∧ Commute C S ∧
      C ^ 2 + S ^ 2 = 1 ∧ C.ker = ⊥ ∧ S.ker = ⊥ ∧
      (U : ↥H_gen →L[𝕜] WithLp 2 (↥E₄ × ↥E₄)) ∘L P.restrict hPg ∘L
        (U.symm : WithLp 2 (↥E₄ × ↥E₄) →L[𝕜] ↥H_gen) = ContinuousLinearMap.blockOp 1 0 0 0 ∧
      (U : ↥H_gen →L[𝕜] WithLp 2 (↥E₄ × ↥E₄)) ∘L Q.restrict hQg ∘L
        (U.symm : WithLp 2 (↥E₄ × ↥E₄) →L[𝕜] ↥H_gen) =
        ContinuousLinearMap.blockOp (C ^ 2) (C ∘L S) (C ∘L S) (S ^ 2) ∧
      (U : ↥H_gen →L[𝕜] WithLp 2 (↥E₄ × ↥E₄)) ∘L ((P.restrict hPg - Q.restrict hQg) ^ 2) ∘L
        (U.symm : WithLp 2 (↥E₄ × ↥E₄) →L[𝕜] ↥H_gen) =
        ContinuousLinearMap.blockOp (S ^ 2) 0 0 (S ^ 2) ∧
      (U : ↥H_gen →L[𝕜] WithLp 2 (↥E₄ × ↥E₄)) ∘L ((1 - P.restrict hPg - Q.restrict hQg) ^ 2) ∘L
        (U.symm : WithLp 2 (↥E₄ × ↥E₄) →L[𝕜] ↥H_gen) =
        ContinuousLinearMap.blockOp (C ^ 2) 0 0 (C ^ 2) := by
  -- Step 1: Establish completeness and pairwise orthogonality of the five subspaces
  let H₀₀ := halmosSubspace00 P Q
  let H₁₀ := halmosSubspace10 P Q
  let H₀₁ := halmosSubspace01 P Q
  let H₁₁ := halmosSubspace11 P Q
  let H_triv := halmosTrivialSubspace P Q
  let H_gen := halmosGenericSubspace P Q
  let E₄ := halmosGenericFactor P Q
  have hP_cl := ContinuousLinearMap.IsIdempotentElem.isClosed_range hP.isIdempotentElem
  have hQ_cl := ContinuousLinearMap.IsIdempotentElem.isClosed_range hQ.isIdempotentElem
  have : CompleteSpace H₀₀ := (hP_cl.inter hQ_cl).completeSpace_coe
  have : CompleteSpace H₁₀ := (hP_cl.inter Q.range.isClosed_orthogonal).completeSpace_coe
  have : CompleteSpace H₀₁ := (P.range.isClosed_orthogonal.inter hQ_cl).completeSpace_coe
  have : CompleteSpace H₁₁ :=
    (P.range.isClosed_orthogonal.inter Q.range.isClosed_orthogonal).completeSpace_coe
  have : CompleteSpace H_gen := H_triv.isClosed_orthogonal.completeSpace_coe
  obtain ⟨ho00_10, ho00_01, ho00_11, ho10_01, ho10_11, ho01_11⟩ :=
    halmos_four_isOrtho (P := P) (Q := Q)
  have h_sup4 : H_triv = H₀₀ ⊔ H₁₀ ⊔ H₀₁ ⊔ H₁₁ := halmosTrivialSubspace_eq_sup_four hP hQ
  have hH_gen_eq : H_gen = (H₀₀ ⊔ H₁₀ ⊔ H₀₁ ⊔ H₁₁)ᗮ := by rw [← h_sup4]; rfl
  have ho_sub (K : Submodule 𝕜 H) (hK : K ≤ H_triv) : K.IsOrtho H_gen :=
    (Submodule.isOrtho_orthogonal_right H_triv).mono_left hK
  have ho00_g := ho_sub H₀₀ (h_sup4.symm ▸ le_sup_left.trans (le_sup_left.trans le_sup_left))
  have ho10_g := ho_sub H₁₀ (h_sup4.symm ▸ le_sup_right.trans (le_sup_left.trans le_sup_left))
  have ho01_g := ho_sub H₀₁ (h_sup4.symm ▸ le_sup_right.trans le_sup_left)
  have ho11_g := ho_sub H₁₁ (h_sup4.symm ▸ le_sup_right)
  -- Step 2: Build orthogonal projections and the five-term resolution of the identity
  have : (H₀₀ ⊔ H₁₀).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_sup_of_isOrtho ho00_10
  have ho_012 : (H₀₀ ⊔ H₁₀).IsOrtho H₀₁ := Submodule.isOrtho_sup_left.mpr ⟨ho00_01, ho10_01⟩
  have : (H₀₀ ⊔ H₁₀ ⊔ H₀₁).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_sup_of_isOrtho ho_012
  have ho_0123 : (H₀₀ ⊔ H₁₀ ⊔ H₀₁).IsOrtho H₁₁ :=
    Submodule.isOrtho_sup_left.mpr ⟨Submodule.isOrtho_sup_left.mpr ⟨ho00_11, ho10_11⟩, ho01_11⟩
  have : (H₀₀ ⊔ H₁₀ ⊔ H₀₁ ⊔ H₁₁).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_sup_of_isOrtho ho_0123
  have : H_triv.HasOrthogonalProjection := h_sup4.symm ▸ inferInstance
  have htop : H₀₀ ⊔ H₁₀ ⊔ H₀₁ ⊔ H₁₁ ⊔ H_gen = ⊤ := by
    rw [← h_sup4]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hproj_sum : H₀₀.starProjection + H₁₀.starProjection + H₀₁.starProjection +
      H₁₁.starProjection + H_gen.starProjection = 1 := by
    have h_sp_eq {K₁ K₂ : Submodule 𝕜 H} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
        (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection := by subst h; rfl
    have htot := (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := H_triv)).symm
    rw [h_sp_eq h_sup4, Submodule.starProjection_sup_of_isOrtho ho_0123,
      Submodule.starProjection_sup_of_isOrtho ho_012,
      Submodule.starProjection_sup_of_isOrtho ho00_10] at htot
    rwa [ContinuousLinearMap.one_def]
  -- Step 3: Restrict `P, Q` to `H_gen` and apply `halmos_cs_on_equiv`
  obtain ⟨hPg, hQg⟩ := halmos_generic_subspace_invariant hP hQ
  have hE4_complete : CompleteSpace ↥E₄ :=
    (hP_cl.inter H_triv.isClosed_orthogonal).completeSpace_coe
  let P_g := P.restrict hPg
  let Q_g := Q.restrict hQg
  have hPg_star := isStarProjection_restrict hP hPg
  have hQg_star := isStarProjection_restrict hQ hQg
  obtain ⟨hker_sub, hker_one_sub⟩ := halmos_generic_ker_eq_bot hPg hQg
  let e_E4 : ↥P_g.range ≃ₗᵢ[𝕜] ↥E₄ :=
    { toFun := fun u ↦ ⟨(u.1 : H), (mem_range_iff_isStarProjection hP).mpr
        (congrArg Subtype.val ((mem_range_iff_isStarProjection hPg_star).mp u.2)), u.1.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.2⟩, (mem_range_iff_isStarProjection hPg_star).mpr
        (Subtype.ext ((mem_range_iff_isStarProjection hP).mp v.2.1))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  obtain ⟨U, C, S, hC_pos, hS_pos, hC_nonneg, hS_nonneg, hC_comm_S, hC2S2,
    hC_ker, hS_ker, hU_P, hU_Q, hU_PQ_sq, hU_1PQ_sq⟩ :=
    halmos_cs_on_equiv (H₁ := ↥H_gen) (E₄ := ↥E₄) (P_g := P_g) (Q_g := Q_g)
      hPg_star hQg_star hker_sub hker_one_sub e_E4
  -- Step 4: Recover pointwise block actions and the additive decompositions of `P` and `Q`
  have hp1 {x : H} (hx : x ∈ P.range) : P x = x := (mem_range_iff_isStarProjection hP).mp hx
  have hq1 {x : H} (hx : x ∈ Q.range) : Q x = x := (mem_range_iff_isStarProjection hQ).mp hx
  have hp0 {x} := (mem_orthogonal_range_iff_apply_eq_zero hP x).mp
  have hq0 {x} := (mem_orthogonal_range_iff_apply_eq_zero hQ x).mp
  have h00_act : ∀ x ∈ H₀₀, P x = x ∧ Q x = x := fun _ hx ↦ ⟨hp1 hx.1, hq1 hx.2⟩
  have h10_act : ∀ x ∈ H₁₀, P x = x ∧ Q x = 0 := fun _ hx ↦ ⟨hp1 hx.1, hq0 hx.2⟩
  have h01_act : ∀ x ∈ H₀₁, P x = 0 ∧ Q x = x := fun _ hx ↦ ⟨hp0 hx.1, hq1 hx.2⟩
  have h11_act : ∀ x ∈ H₁₁, P x = 0 ∧ Q x = 0 := fun _ hx ↦ ⟨hp0 hx.1, hq0 hx.2⟩
  have hP_decomp := starProjection_fourBlock_decomp hproj_sum
    (fun x hx ↦ (h00_act x hx).1) (fun x hx ↦ (h10_act x hx).1)
    (fun x hx ↦ (h01_act x hx).1) (fun x hx ↦ (h11_act x hx).1) hPg
  have hQ_decomp : Q = H₀₀.starProjection + H₀₁.starProjection +
      H_gen.starProjection ∘L Q ∘L H_gen.starProjection := by
    have hsum' : H₀₀.starProjection + H₀₁.starProjection + H₁₀.starProjection +
        H₁₁.starProjection + H_gen.starProjection = 1 := by
      simpa only [add_right_comm H₀₀.starProjection H₁₀.starProjection H₀₁.starProjection]
        using hproj_sum
    exact starProjection_fourBlock_decomp hsum'
      (fun x hx ↦ (h00_act x hx).2) (fun x hx ↦ (h01_act x hx).2)
      (fun x hx ↦ (h10_act x hx).2) (fun x hx ↦ (h11_act x hx).2) hQg
  refine ⟨H₀₀, H₁₀, H₀₁, H₁₁, H_gen, E₄, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hE4_complete, hPg, hQg, U, C, S, rfl, rfl, rfl, rfl, hH_gen_eq, rfl, ho00_10,
    ho00_01, ho00_11, ho00_g, ho10_01, ho10_11, ho10_g, ho01_11, ho01_g, ho11_g, htop,
    (ker_sub_eq_sup_halmos00_halmos11 hP hQ).symm,
    (ker_one_sub_sub_eq_sup_halmos10_halmos01 hP hQ).symm, hproj_sum, h00_act, h10_act, h01_act,
    h11_act, hP_decomp, hQ_decomp, hC_pos, hS_pos, hC_nonneg, hS_nonneg, hC_comm_S, hC2S2,
    hC_ker, hS_ker, hU_P, hU_Q, hU_PQ_sq, hU_1PQ_sq⟩

end HalmosTheorem

/-! ### Section 2: Kato's Similarity Unit, Intertwiner, and Polar Unitary Equivalence -/

section KatoPerturbation

private lemma sub_sq_comm {R : Type*} [Ring R] (P Q : R) : (P - Q) ^ 2 = (Q - P) ^ 2 := by
  noncomm_ring

private lemma units_conj_rev {R : Type*} [Ring R] {U : Rˣ} {P Q : R}
    (h : (U : R) * P * ↑U⁻¹ = Q) : ↑U⁻¹ * Q * (U : R) = P := by
  rw [← h, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]

/-- **Algebraic Kato similarity unit**: In any unital ring `R`, if idempotents `P, Q : R` satisfy
`IsUnit (1 - (P - Q) ^ 2)`, then `U = Ring.katoIntertwiner Q P = Q * P + (1 - Q) * (1 - P)` is
a unit intertwining `U * P = Q * U` and conjugating `P` to `Q`. -/
theorem katoIdempotentPair_isUnit_similar {R : Type*} [Ring R] {P Q : R}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hu : IsUnit (1 - (P - Q) ^ 2)) :
    ∃ U : Rˣ,
      (U : R) = Ring.katoIntertwiner Q P ∧ (U : R) * P = Q * (U : R) ∧
      (U : R) * P * ↑U⁻¹ = Q ∧ ↑U⁻¹ * Q * (U : R) = P ∧
      (U : R) * (1 - P) = (1 - Q) * (U : R) := by
  have hu' : IsUnit (1 - (Q - P) ^ 2) := (sub_sq_comm P Q) ▸ hu
  let U := hq.katoUnit hp hu'
  have hU_val : (U : R) = Ring.katoIntertwiner Q P := hq.val_katoUnit hp hu'
  refine ⟨U, hU_val,
    by rw [hU_val]; exact (hq.mul_katoIntertwiner_eq_katoIntertwiner_mul hp).symm,
    hq.katoUnit_conj hp hu', units_conj_rev (hq.katoUnit_conj hp hu'),
    by rw [hU_val]; exact (hq.one_sub_mul_katoIntertwiner_eq hp).symm⟩

/-- **Kato's norm-`< 1` similarity theorem**: In any complete normed ring `R` (covering unital
Banach algebras and `H →L[𝕜] H`), idempotents `P, Q : R` with `‖P - Q‖ < 1` are unit-conjugate
via Kato's unit `U = Ring.katoIntertwiner Q P` intertwining `U * P = Q * U`, with explicit
even-power Neumann inverse series. -/
theorem katoProjectionPair_normLtOne_similarIso {R : Type*} [NormedRing R] [CompleteSpace R]
    {P Q : R} (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    ∃ U : Rˣ,
      (U : R) = Ring.katoIntertwiner Q P ∧ (U : R) * P = Q * (U : R) ∧
      (U : R) * P * ↑U⁻¹ = Q ∧ ↑U⁻¹ * Q * (U : R) = P ∧
      (U : R) * (1 - P) = (1 - Q) * (U : R) ∧
      (↑U⁻¹ : R) = Ring.katoIntertwiner P Q * ∑' m : ℕ, (P - Q) ^ (2 * m) := by
  have hsq_lt : ‖(P - Q) ^ 2‖ < 1 := by
    rw [sq]; exact (norm_mul_le (P - Q) (P - Q)).trans_lt (by nlinarith [norm_nonneg (P - Q)])
  have hu' : IsUnit (1 - (Q - P) ^ 2) := (sub_sq_comm P Q) ▸ isUnit_one_sub_of_norm_lt_one hsq_lt
  let U := hq.katoUnit hp hu'
  have hU_val : (U : R) = Ring.katoIntertwiner Q P := hq.val_katoUnit hp hu'
  have hU_inv : (↑U⁻¹ : R) = Ring.katoIntertwiner P Q * ∑' m : ℕ, (P - Q) ^ (2 * m) := by
    rw [hq.val_inv_katoUnit hp hu', ← Ring.inverse_unit hu'.unit,
      show (hu'.unit : R) = 1 - (P - Q) ^ 2 by rw [IsUnit.unit_spec, sub_sq_comm P Q],
      show Ring.inverse (1 - (P - Q) ^ 2) = ∑' m : ℕ, (P - Q) ^ (2 * m) by
        simpa only [← pow_mul] using (geom_series_eq_inverse ((P - Q) ^ 2) hsq_lt).symm]
  refine ⟨U, hU_val,
    by rw [hU_val]; exact (hq.mul_katoIntertwiner_eq_katoIntertwiner_mul hp).symm,
    hq.katoUnit_conj hp hu', units_conj_rev (hq.katoUnit_conj hp hu'),
    by rw [hU_val]; exact (hq.one_sub_mul_katoIntertwiner_eq hp).symm, hU_inv⟩

/-- **Banach-space range and kernel isomorphism for nearby projections**: When `P, Q : X →L[𝕜] X`
are idempotents on a Banach space `X` with `‖P - Q‖ < 1`, Kato's intertwiner induces topological
linear isomorphisms `P.range ≃L[𝕜] Q.range` and `P.ker ≃L[𝕜] Q.ker`. -/
theorem katoProjectionPair_rangeKerIso {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {P Q : X →L[𝕜] X} (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q)
    (hPQ : ‖P - Q‖ < 1) :
    ∃ (eR : P.range ≃L[𝕜] Q.range) (eK : P.ker ≃L[𝕜] Q.ker),
      (∀ x : P.range, (eR x : X) = Ring.katoIntertwiner Q P x) ∧
      (∀ x : P.ker, (eK x : X) = Ring.katoIntertwiner Q P x) ∧
      Module.rank 𝕜 (LinearMap.range P.toLinearMap) =
        Module.rank 𝕜 (LinearMap.range Q.toLinearMap) := by
  obtain ⟨U, hU_val, -, -, -, -, -⟩ := katoProjectionPair_normLtOne_similarIso hp hq hPQ
  have hU : IsUnit (Q * P + (1 - Q) * (1 - P)) := by
    rw [← Ring.katoIntertwiner_def, ← hU_val]
    exact U.isUnit
  have hU' : IsUnit ((1 - Q) * (1 - P) + (1 - (1 - Q)) * (1 - (1 - P))) := by
    simpa only [← Ring.katoIntertwiner_def, Ring.katoIntertwiner_one_sub] using
      (hU_val ▸ U.isUnit)
  have hPker : P.ker = (1 - P).range := by
    simpa [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one] using
      LinearMap.IsIdempotentElem.ker_eq_range_one_sub
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap hp)
  have hQker : Q.ker = (1 - Q).range := by
    simpa [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one] using
      LinearMap.IsIdempotentElem.ker_eq_range_one_sub
        (ContinuousLinearMap.IsIdempotentElem.toLinearMap hq)
  let eRng : P.range ≃L[𝕜] Q.range := ContinuousLinearMap.IsIdempotentElem.rangeEquiv hp hq hU
  let eKer : P.ker ≃L[𝕜] Q.ker :=
    ((ContinuousLinearEquiv.ofEq _ _ hPker).trans
      (ContinuousLinearMap.IsIdempotentElem.rangeEquiv hp.one_sub hq.one_sub hU')).trans
        (ContinuousLinearEquiv.ofEq _ _ hQker.symm)
  refine ⟨eRng, eKer, fun x ↦ ?_, fun x ↦ ?_, eRng.toLinearEquiv.rank_eq⟩
  · rw [ContinuousLinearMap.IsIdempotentElem.coe_rangeEquiv_apply, Ring.katoIntertwiner_def]
  · change ((ContinuousLinearMap.IsIdempotentElem.rangeEquiv hp.one_sub hq.one_sub hU'
      (ContinuousLinearEquiv.ofEq _ _ hPker x) : (1 - Q).range) : X) = _
    rw [ContinuousLinearMap.IsIdempotentElem.coe_rangeEquiv_apply,
      ← Ring.katoIntertwiner_def, Ring.katoIntertwiner_one_sub]
    rfl

/-- **Sz.-Nagy–Kato unitary equivalence**: Polar factor `W : H ≃ₗᵢ[𝕜] H` of Kato's intertwiner
satisfies `W ∘L P = Q ∘L W` and `W ∘L P ∘L W.symm = Q` whenever `‖P - Q‖ < 1`. -/
theorem katoStarProjectionPair_unitaryEquiv {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {P Q : H →L[𝕜] H} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : ‖P - Q‖ < 1) :
    ∃ W : H ≃ₗᵢ[𝕜] H,
      (W : H →L[𝕜] H) ∘L P = Q ∘L (W : H →L[𝕜] H) ∧
      (W : H →L[𝕜] H) ∘L P ∘L (W.symm : H →L[𝕜] H) = Q := by
  obtain ⟨U, hU_val, hU_inter, -, -, -, -⟩ :=
    katoProjectionPair_normLtOne_similarIso hP.isIdempotentElem hQ.isIdempotentElem hPQ
  let U_op : H →L[𝕜] H := Ring.katoIntertwiner Q P
  have h_ker {A : H →L[𝕜] H} {u : (H →L[𝕜] H)ˣ} (hu : (u : H →L[𝕜] H) = A) : A.ker = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
      have hx' : (↑u⁻¹ : H →L[𝕜] H) (A x) = 0 := by rw [hx, map_zero]
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← hu,
        Units.inv_mul, one_apply_eq_self] at hx'
  have hU_adj : U_op.adjoint = Ring.katoIntertwiner P Q := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    simp only [U_op, Ring.katoIntertwiner_def, star_add, star_mul, star_sub, star_one,
      hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
  have hU_adj_ker : U_op.adjoint.ker = ⊥ := by
    obtain ⟨U', hU', -, -, -, -, -⟩ := katoProjectionPair_normLtOne_similarIso
      hQ.isIdempotentElem hP.isIdempotentElem (norm_sub_rev P Q ▸ hPQ)
    exact h_ker (hU'.trans hU_adj.symm)
  obtain ⟨W, hW_mod, _, hW_W_adj, hMod_dense⟩ :=
    polarUnitaryOfKerEqBot U_op (h_ker hU_val) hU_adj_ker
  have hc : P ∘L U_op.modulus = U_op.modulus ∘L P := by
    simpa only [ContinuousLinearMap.mul_def] using
      (ContinuousLinearMap.commute_modulus_of_commute
        (by rw [hU_adj, ← ContinuousLinearMap.mul_def,
              hP.isIdempotentElem.katoIntertwiner_mul_swap hQ.isIdempotentElem]
            exact ((Commute.one_left P).sub_left
              (hP.isIdempotentElem.commute_sub_sq_left hQ.isIdempotentElem)).symm)).eq
  have hUop_inter : U_op ∘L P = Q ∘L U_op := by
    change Ring.katoIntertwiner Q P ∘L P = Q ∘L Ring.katoIntertwiner Q P
    rw [← hU_val]
    simpa only [ContinuousLinearMap.mul_def] using hU_inter
  have h_on_mod : ((W : H →L[𝕜] H) ∘L P) ∘L U_op.modulus =
      (Q ∘L (W : H →L[𝕜] H)) ∘L U_op.modulus := by
    conv_lhs => rw [ContinuousLinearMap.comp_assoc, hc, ← ContinuousLinearMap.comp_assoc,
      hW_mod, hUop_inter, ← hW_mod, ← ContinuousLinearMap.comp_assoc]
  have hW_inter := eq_of_comp_denseRange hMod_dense h_on_mod
  exact ⟨W, hW_inter, by rw [← ContinuousLinearMap.comp_assoc, hW_inter,
    ContinuousLinearMap.comp_assoc, hW_W_adj, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id]⟩

end KatoPerturbation

/-! ### Section 3: Halmos & Kato `Fin 2` Concrete Non-Vacuity Examples -/

section HalmosKatoExamples

private lemma halmos_example_unit_vec_norm {𝕜 : Type*} [RCLike 𝕜] :
    let b := EuclideanSpace.basisFun (Fin 2) 𝕜
    ‖(3 / 5 : 𝕜) • b 0 + (4 / 5 : 𝕜) • b 1‖ = 1 := by
  intro b
  set v : EuclideanSpace 𝕜 (Fin 2) := (3 / 5 : 𝕜) • b 0 + (4 / 5 : 𝕜) • b 1
  rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hv0 : v 0 = 3 / 5 := by simp [v, b, EuclideanSpace.basisFun_apply]
  have hv1 : v 1 = 4 / 5 := by simp [v, b, EuclideanSpace.basisFun_apply]
  have h35 : ‖(3 / 5 : 𝕜)‖ = 3 / 5 := by
    rw [show (3 / 5 : 𝕜) = ((3 / 5 : ℝ) : 𝕜) by push_cast; norm_num, RCLike.norm_ofReal]
    norm_num
  have h45 : ‖(4 / 5 : 𝕜)‖ = 4 / 5 := by
    rw [show (4 / 5 : 𝕜) = ((4 / 5 : ℝ) : 𝕜) by push_cast; norm_num, RCLike.norm_ofReal]
    norm_num
  rw [hv0, hv1, h35, h45]
  norm_num

private lemma halmosTwoProjections_finTwo_example (𝕜 : Type*) [RCLike 𝕜] :
    ∃ P Q : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      IsStarProjection P ∧ IsStarProjection Q ∧ P * Q ≠ Q * P ∧
      halmosTrivialSubspace P Q = ⊥ ∧ halmosGenericSubspace P Q = ⊤ ∧
      (P - Q) ^ 2 = ((16 / 25 : 𝕜) • (1 : _ →L[𝕜] _)) ∧
      (1 - P - Q) ^ 2 = ((9 / 25 : 𝕜) • (1 : _ →L[𝕜] _)) ∧
      ‖P - Q‖ = 4 / 5 ∧ ‖P - Q‖ < 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) 𝕜
  let v : EuclideanSpace 𝕜 (Fin 2) := (3 / 5 : 𝕜) • b 0 + (4 / 5 : 𝕜) • b 1
  let P := InnerProductSpace.rankOne 𝕜 (b 0) (b 0)
  let Q := InnerProductSpace.rankOne 𝕜 v v
  have hP := InnerProductSpace.isStarProjection_rankOne_self (𝕜 := 𝕜) (b.orthonormal.1 0)
  have hQ := InnerProductSpace.isStarProjection_rankOne_self (𝕜 := 𝕜)
    (halmos_example_unit_vec_norm (𝕜 := 𝕜))
  have hvb0 : ⟪v, b 0⟫_𝕜 = 3 / 5 := by simp [v, inner_add_left, inner_smul_left, map_ofNat]
  have hvb1 : ⟪v, b 1⟫_𝕜 = 4 / 5 := by simp [v, inner_add_left, inner_smul_left, map_ofNat]
  have hPb0 : P (b 0) = b 0 := by simp [P, InnerProductSpace.rankOne_apply]
  have hPb1 : P (b 1) = 0 := by simp [P, InnerProductSpace.rankOne_apply]
  have hQb0 : Q (b 0) = (9 / 25 : 𝕜) • b 0 + (12 / 25 : 𝕜) • b 1 := by
    simp only [Q, InnerProductSpace.rankOne_apply, hvb0, v, smul_add, smul_smul]
    norm_num
  have hQb1 : Q (b 1) = (12 / 25 : 𝕜) • b 0 + (16 / 25 : 𝕜) • b 1 := by
    simp only [Q, InnerProductSpace.rankOne_apply, hvb1, v, smul_add, smul_smul]
    norm_num
  have hPQ_ne : P * Q ≠ Q * P := fun heq ↦ by
    have h1 := DFunLike.congr_fun heq (b 1)
    simp only [mul_apply_eq_comp, hQb1, hPb1, map_add, map_smul, hPb0, smul_zero, add_zero,
      map_zero] at h1
    have hc := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) ↦ x 0) h1
    simp [b, EuclideanSpace.basisFun_apply] at hc
  have hPQ_sq : (P - Q) ^ 2 = ((16 / 25 : 𝕜) • (1 : _ →L[𝕜] _)) := by
    refine ContinuousLinearMap.coe_inj.mp (b.toBasis.ext fun j ↦ ?_)
    rw [OrthonormalBasis.coe_toBasis]
    fin_cases j <;>
    · change ((P - Q) ^ 2) (b _) = ((16 / 25 : 𝕜) • (1 : _ →L[𝕜] _)) (b _)
      rw [sq, mul_apply_eq_comp, smul_apply, one_apply_eq_self]
      simp only [sub_apply, Fin.zero_eta, Fin.mk_one]
      first | rw [hPb0, hQb0] | rw [hPb1, hQb1]
      simp only [map_sub, map_add, map_smul, hPb0, hPb1, hQb0, hQb1]
      refine PiLp.ext fun i ↦ ?_
      fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply] <;> ring
  have h1PQ_sq : (1 - P - Q) ^ 2 = ((9 / 25 : 𝕜) • (1 : _ →L[𝕜] _)) := by
    have hsum_id : (P - Q) ^ 2 + (1 - P - Q) ^ 2 = 1 := by
      rw [(by noncomm_ring : (P - Q) ^ 2 = P * P - P * Q - Q * P + Q * Q),
        (by noncomm_ring : (1 - P - Q) ^ 2 = 1 - P - Q - P + P * P + P * Q - Q + Q * P + Q * Q),
        hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
      abel
    rw [hPQ_sq] at hsum_id
    rw [eq_sub_of_add_eq' hsum_id]
    nth_rw 1 [← one_smul 𝕜 (1 : _ →L[𝕜] _)]
    rw [← sub_smul]
    norm_num
  have htriv_bot : halmosTrivialSubspace P Q = ⊥ := by
    have hk {c : 𝕜} (hc : c ≠ 0) {T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)}
        (hT : T ^ 2 = c • (1 : _ →L[𝕜] _)) : T.ker = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      have h2 : (c • (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))) x = 0 := by
        rw [← hT, sq, mul_apply_eq_comp, show T x = 0 from hx, map_zero]
      rw [smul_apply, one_apply_eq_self] at h2
      exact (Submodule.mem_bot (R := 𝕜)).mpr ((smul_eq_zero.mp h2).resolve_left hc)
    rw [halmosTrivialSubspace_def, hk (by norm_num) hPQ_sq, hk (by norm_num) h1PQ_sq, sup_idem]
  have hnorm_apply (x : EuclideanSpace 𝕜 (Fin 2)) : ‖(P - Q) x‖ = 4 / 5 * ‖x‖ := by
    have hadj : (P - Q).adjoint = P - Q := (hP.isSelfAdjoint.sub hQ.isSelfAdjoint).adjoint_eq
    have hsq_norm : ‖(P - Q) x‖ ^ 2 = (4 / 5 * ‖x‖) ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← ContinuousLinearMap.adjoint_inner_right, hadj,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← sq, hPQ_sq,
        smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜),
        show (16 / 25 : 𝕜) * (‖x‖ : 𝕜) ^ 2 = ((16 / 25 * ‖x‖ ^ 2 : ℝ) : 𝕜) by push_cast; norm_num,
        RCLike.ofReal_re]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq_norm
  have hnorm_eq : ‖P - Q‖ = 4 / 5 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ (hnorm_apply x).le)
    (by
      have h0 := (P - Q).le_opNorm (b 0)
      rw [hnorm_apply (b 0), b.orthonormal.1 0, mul_one, mul_one] at h0
      exact h0)
  exact ⟨P, Q, hP, hQ, hPQ_ne, htriv_bot,
    by rw [halmosGenericSubspace_def, htriv_bot, Submodule.bot_orthogonal_eq_top],
    hPQ_sq, h1PQ_sq, hnorm_eq, by linarith [hnorm_eq]⟩

example (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (P Q : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (U : (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))ˣ)
      (W : EuclideanSpace 𝕜 (Fin 2) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin 2)),
      IsStarProjection P ∧ IsStarProjection Q ∧ P * Q ≠ Q * P ∧ (P - Q) ^ 2 ≠ 0 ∧ ‖P - Q‖ < 1 ∧
      (U : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) * P = Q * (U : _) ∧
      (W : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) ∘L P ∘L
        (W.symm : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) = Q := by
  obtain ⟨P, Q, hP, hQ, hPQ_ne, -, -, hPQ_sq, -, -, hPQ_lt⟩ :=
    halmosTwoProjections_finTwo_example 𝕜
  have hsq_ne : (P - Q) ^ 2 ≠ 0 := fun h0 ↦ by
    have hb0 := DFunLike.congr_fun (hPQ_sq ▸ h0) (EuclideanSpace.basisFun (Fin 2) 𝕜 0)
    rw [smul_apply, one_apply_eq_self, zero_apply, smul_eq_zero] at hb0
    exact (EuclideanSpace.basisFun (Fin 2) 𝕜).orthonormal.ne_zero 0
      (hb0.resolve_left (by norm_num))
  obtain ⟨U, -, hUP, -, -, -, -⟩ :=
    katoProjectionPair_normLtOne_similarIso hP.isIdempotentElem hQ.isIdempotentElem hPQ_lt
  obtain ⟨W, -, hWP⟩ := katoStarProjectionPair_unitaryEquiv hP hQ hPQ_lt
  exact ⟨P, Q, U, W, hP, hQ, hPQ_ne, hsq_ne, hPQ_lt, hUP, hWP⟩

end HalmosKatoExamples

end PaperLib.LinearAlgebra.Projection
