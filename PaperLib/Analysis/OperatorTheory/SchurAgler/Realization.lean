/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.SchurAgler.CompletelyPositiveKernel
public import PaperLib.Analysis.OperatorTheory.SchurAgler.Colligation

import PaperLib.Analysis.OperatorTheory.SchurAgler.ConeSeparation

/-!
# $\Psi$-Schur--Agler Realization Theorem on Subsets

Realization theory for operator-valued and scalar-valued $\Psi$-Schur--Agler functions on an
abstract set `Ω : Type*` equipped with a collection of test functions `Ψ : Set (Ω → ℂ)`,
following Dritschel--McCullough (2007), Ball--Guerra Huamán (2013), and
Bhattacharyya--Biswas--Chandel (2020):

1. **Subset realization predicates**: `HasAglerDecompositionOn`,
   `HasScalarAglerDecompositionOn`, `HasColligationRealizationOn`, and
   `HasAdjointColligationRealizationOn` for functions defined on a subset `Ω₀ : Set Ω`.
2. **Colligation transfer functions lie in $\mathcal{S}\mathcal{A}_\Psi(\mathcal{U},
   \mathcal{Y})$**:
   `PsiColligation.isSchurAgler_transferFunction` via the transfer-function defect identity and
   Takesaki positive-matrix factorization over $C_b(\Psi)$.
3. **Agler decomposition implies $\Psi$-unitary colligation realization**:
   `HasAglerDecompositionOn.hasColligationRealizationOn` via Kolmogorov--Stinespring
   factorization and the lurking-isometry unitary extension.
4. **Four-way realization theorem**: `isSchurAgler_on_tfae`, combining cone-separation Agler
   decomposition (`PaperLib.Analysis.OperatorTheory.SchurAgler.ConeSeparation`) with colligation
   realization.

## Main declarations

* `PaperLib.SchurAgler.HasAglerDecompositionOn`,
  `PaperLib.SchurAgler.HasScalarAglerDecompositionOn`,
  `PaperLib.SchurAgler.HasColligationRealizationOn`,
  `PaperLib.SchurAgler.HasAdjointColligationRealizationOn`,
  `PaperLib.SchurAgler.hasScalarAglerDecompositionOn_iff_hasAglerDecompositionOn`
* `PaperLib.SchurAgler.PsiColligation.isSchurAgler_transferFunction`,
  `PaperLib.SchurAgler.HasColligationRealizationOn.exists_isSchurAgler_extension`
* `PaperLib.SchurAgler.HasAglerDecompositionOn.hasColligationRealizationOn`,
  `PaperLib.SchurAgler.hasColligationRealizationOn_iff_hasAdjointColligationRealizationOn`
* `PaperLib.SchurAgler.IsSchurAgler.hasAglerDecompositionOn`,
  `PaperLib.SchurAgler.IsScalarSchurAgler.hasScalarAglerDecompositionOn`
* `PaperLib.SchurAgler.isSchurAgler_on_tfae`,
  `PaperLib.SchurAgler.exists_isSchurAgler_extension_iff_hasAglerDecompositionOn`,
  `PaperLib.SchurAgler.exists_isScalarSchurAgler_extension_iff_hasScalarAglerDecompositionOn`
-/

public section

universe u₁ u₂ u₃

namespace PaperLib.SchurAgler

open Complex ContinuousLinearMap Filter InnerProductSpace Matrix Set Topology
open scoped BoundedContinuousFunction ComplexOrder ENNReal InnerProduct

section SubsetPredicates

variable {Ω : Type u₁} {U : Type u₂} {Y : Type u₃}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- A function `S₀ : Ω₀ → (U →L[ℂ] Y)` on `Ω₀ : Set Ω` has an **Agler decomposition** on `Ω₀` if
there exists a completely positive kernel `Γ : Ω₀ → Ω₀ → ((Ψ →ᵇ ℂ) →L[ℂ] (Y →L[ℂ] Y))` such that
`id_Y - S₀ x ∘L (S₀ y)† = Γ x y (1 - E x * star (E y))` for all `x, y : Ω₀`. -/
@[expose] def HasAglerDecompositionOn {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    (Ω₀ : Set Ω) (S₀ : Ω₀ → (U →L[ℂ] Y)) : Prop :=
  ∃ Γ : Ω₀ → Ω₀ → ((Ψ →ᵇ ℂ) →L[ℂ] (Y →L[ℂ] Y)),
    IsCompletelyPositiveKernel Γ ∧
      ∀ x y : Ω₀,
        ContinuousLinearMap.id ℂ Y - (S₀ x).comp (S₀ y).adjoint =
          Γ x y (1 - evalElt hΨ x.1 * star (evalElt hΨ y.1))

/-- Definitional characterization of `PaperLib.SchurAgler.HasAglerDecompositionOn`. -/
@[grind =]
theorem hasAglerDecompositionOn_def {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    (Ω₀ : Set Ω) (S₀ : Ω₀ → (U →L[ℂ] Y)) :
    HasAglerDecompositionOn hΨ Ω₀ S₀ ↔
      ∃ Γ : Ω₀ → Ω₀ → ((Ψ →ᵇ ℂ) →L[ℂ] (Y →L[ℂ] Y)),
        IsCompletelyPositiveKernel Γ ∧
          ∀ x y : Ω₀,
            ContinuousLinearMap.id ℂ Y - (S₀ x).comp (S₀ y).adjoint =
              Γ x y (1 - evalElt hΨ x.1 * star (evalElt hΨ y.1)) :=
  Iff.rfl

/-- A scalar function `s₀ : Ω₀ → ℂ` on `Ω₀ : Set Ω` has a **scalar Agler decomposition** on `Ω₀`
if there exists a scalar completely positive kernel `Γ : Ω₀ → Ω₀ → ((Ψ →ᵇ ℂ) →L[ℂ] ℂ)` such that
`1 - s₀ x * star (s₀ y) = Γ x y (1 - E x * star (E y))` for all `x, y : Ω₀`. -/
@[expose] def HasScalarAglerDecompositionOn {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    (Ω₀ : Set Ω) (s₀ : Ω₀ → ℂ) : Prop :=
  ∃ Γ : Ω₀ → Ω₀ → ((Ψ →ᵇ ℂ) →L[ℂ] ℂ),
    IsScalarCompletelyPositiveKernel Γ ∧
      ∀ x y : Ω₀,
        1 - s₀ x * star (s₀ y) =
          Γ x y (1 - evalElt hΨ x.1 * star (evalElt hΨ y.1))

/-- Definitional characterization of `PaperLib.SchurAgler.HasScalarAglerDecompositionOn`. -/
@[grind =]
theorem hasScalarAglerDecompositionOn_def {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    (Ω₀ : Set Ω) (s₀ : Ω₀ → ℂ) :
    HasScalarAglerDecompositionOn hΨ Ω₀ s₀ ↔
      ∃ Γ : Ω₀ → Ω₀ → ((Ψ →ᵇ ℂ) →L[ℂ] ℂ),
        IsScalarCompletelyPositiveKernel Γ ∧
          ∀ x y : Ω₀,
            1 - s₀ x * star (s₀ y) =
              Γ x y (1 - evalElt hΨ x.1 * star (evalElt hΨ y.1)) :=
  Iff.rfl

/-- A function `S₀ : Ω₀ → (U →L[ℂ] Y)` has a **$\Psi$-unitary colligation realization** on `Ω₀`
if there exists `C : PsiColligation Ψ U Y` whose transfer function restricts to `S₀` on `Ω₀`. -/
@[expose] def HasColligationRealizationOn {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    (Ω₀ : Set Ω) (S₀ : Ω₀ → (U →L[ℂ] Y)) : Prop :=
  ∃ C : PsiColligation.{u₁, u₂, u₃, max u₁ u₂ u₃} Ψ U Y,
    ∀ x : Ω₀, C.transferFunction hΨ x.1 = S₀ x

/-- Definitional characterization of `PaperLib.SchurAgler.HasColligationRealizationOn`. -/
@[grind =]
theorem hasColligationRealizationOn_def {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    (Ω₀ : Set Ω) (S₀ : Ω₀ → (U →L[ℂ] Y)) :
    HasColligationRealizationOn hΨ Ω₀ S₀ ↔
      ∃ C : PsiColligation.{u₁, u₂, u₃, max u₁ u₂ u₃} Ψ U Y,
        ∀ x : Ω₀, C.transferFunction hΨ x.1 = S₀ x :=
  Iff.rfl

/-- Invertibility of `1 - A_W ∘L ρ_W(star (E x))` for any unitary $\Psi$-colligation `W`. -/
theorem PsiColligation.isUnit_one_sub_blockA_comp_rep_star_evalElt
    {Ψ : Set (Ω → ℂ)} (W : PsiColligation Ψ Y U) (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    IsUnit (1 - W.blockA.comp (W.rep (star (evalElt hΨ x)))) := by
  refine isUnit_one_sub_of_norm_lt_one ?_
  calc ‖W.blockA.comp (W.rep (star (evalElt hΨ x)))‖
      ≤ ‖W.blockA‖ * ‖W.rep (star (evalElt hΨ x))‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖star (evalElt hΨ x)‖ :=
        mul_le_mul W.norm_blockA_le_one (W.norm_rep_le _) (norm_nonneg _) zero_le_one
    _ = ‖evalElt hΨ x‖ := by rw [one_mul, norm_star]
    _ < 1 := norm_evalElt_lt_one hΨ x

/-- A function `S₀ : Ω₀ → (U →L[ℂ] Y)` has an **adjoint $\Psi$-unitary colligation realization**
on `Ω₀` if there exists `W : PsiColligation Ψ Y U` such that
`(S₀ x)† = D_W + C_W ∘L ρ_W(E x*) ∘L (1 - A_W ∘L ρ_W(E x*))⁻¹ ∘L B_W` for all `x : Ω₀`. -/
@[expose] def HasAdjointColligationRealizationOn {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    (Ω₀ : Set Ω) (S₀ : Ω₀ → (U →L[ℂ] Y)) : Prop :=
  ∃ W : PsiColligation.{u₁, u₃, u₂, max u₁ u₂ u₃} Ψ Y U,
    ∀ x : Ω₀,
      (S₀ x).adjoint =
        W.blockD + W.blockC.comp ((W.rep (star (evalElt hΨ x.1))).comp
          ((W.isUnit_one_sub_blockA_comp_rep_star_evalElt hΨ x.1).unit⁻¹.val.comp W.blockB))

/-- Definitional characterization of `PaperLib.SchurAgler.HasAdjointColligationRealizationOn`. -/
@[grind =]
theorem hasAdjointColligationRealizationOn_def {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    (Ω₀ : Set Ω) (S₀ : Ω₀ → (U →L[ℂ] Y)) :
    HasAdjointColligationRealizationOn hΨ Ω₀ S₀ ↔
      ∃ W : PsiColligation.{u₁, u₃, u₂, max u₁ u₂ u₃} Ψ Y U,
        ∀ x : Ω₀,
          (S₀ x).adjoint =
            W.blockD + W.blockC.comp ((W.rep (star (evalElt hΨ x.1))).comp
              ((W.isUnit_one_sub_blockA_comp_rep_star_evalElt hΨ x.1).unit⁻¹.val.comp W.blockB)) :=
  Iff.rfl

private lemma mul_one_adjoint_eq (c : ℂ) :
    (ContinuousLinearMap.mul ℂ ℂ c).adjoint = ContinuousLinearMap.mul ℂ ℂ (star c) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [ContinuousLinearMap.mul_apply']
  ring

/-- Bridge between scalar Agler decomposition and operator Agler decomposition on `ℂ →L[ℂ] ℂ`. -/
theorem hasScalarAglerDecompositionOn_iff_hasAglerDecompositionOn {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) (Ω₀ : Set Ω) (s₀ : Ω₀ → ℂ) :
    HasScalarAglerDecompositionOn hΨ Ω₀ s₀ ↔
      HasAglerDecompositionOn hΨ Ω₀ (fun x ↦ ContinuousLinearMap.mul ℂ ℂ (s₀ x)) := by
  constructor
  · rintro ⟨Γ, hΓ_cp, hΓ_eq⟩
    refine ⟨fun x y ↦ (ContinuousLinearMap.mul ℂ ℂ).comp (Γ x y),
      isScalarCompletelyPositiveKernel_iff_isCompletelyPositiveKernel_mul.mp hΓ_cp, fun x y ↦ ?_⟩
    have h1 := congrArg (ContinuousLinearMap.mul ℂ ℂ) (hΓ_eq x y)
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simpa [ContinuousLinearMap.mul_apply', mul_one_adjoint_eq, mul_assoc] using
      congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T z) h1
  · rintro ⟨Γ, hΓ_cp, hΓ_eq⟩
    let Γ₀ : Ω₀ → Ω₀ → ((Ψ →ᵇ ℂ) →L[ℂ] ℂ) :=
      fun x y ↦ (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp (Γ x y)
    have hΓ₀_cp : IsScalarCompletelyPositiveKernel Γ₀ := by
      rw [isScalarCompletelyPositiveKernel_iff_isCompletelyPositiveKernel_mul]
      have heq : (fun x y ↦ (ContinuousLinearMap.mul ℂ ℂ).comp (Γ₀ x y)) = Γ := by
        funext x y
        refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun z ↦ ?_
        have hz : z = z • (1 : ℂ) := by simp
        conv_rhs => rw [hz, map_smul]
        simp [Γ₀, ContinuousLinearMap.mul_apply', mul_comm]
      rwa [heq]
    refine ⟨Γ₀, hΓ₀_cp, fun x y ↦ ?_⟩
    have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) (hΓ_eq x y)
    simpa [Γ₀, ContinuousLinearMap.mul_apply', mul_one_adjoint_eq] using h1

end SubsetPredicates

section ColligationToSchurAgler

variable {Ω U Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
private lemma fin_sum_tmul_rep_nonneg {Ψ : Set (Ω → ℂ)} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : (Ψ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
    {K : Ω → Ω → (Y →L[ℂ] Y)} (hK : IsAdmissibleKernel Ψ K)
    {n R : ℕ} (x : Fin n → Ω) (s : Fin n → Fin R → H) (y : Fin n → Fin R → Y)
    (A : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ))
    (hA : ∀ (i j : Fin n) (ψ : Ψ), A i j ψ = 1 - ψ.1 (x i) * star (ψ.1 (x j))) :
    (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n,
      ⟪∑ r : Fin R, HilbertTensor.tmul ℂ (s i r) (y i r),
        HilbertTensor.mapL (ρ (A i j)) (K (x i) (x j))
          (∑ q : Fin R, HilbertTensor.tmul ℂ (s j q) (y j q))⟫_ℂ := by
  let M : Matrix (Fin (n * R)) (Fin (n * R)) (Ψ →ᵇ ℂ) :=
    Matrix.of fun a b ↦
      let p := finProdFinEquiv.symm a
      let q := finProdFinEquiv.symm b
      A p.1 q.1 * algebraMap ℂ (Ψ →ᵇ ℂ) ⟪y p.1 p.2, K (x p.1) (x q.1) (y q.1 q.2)⟫_ℂ
  have hM_psd : ∀ ψ : Ψ, (M.map (fun g ↦ g ψ)).PosSemidef := by
    intro ψ
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
    · ext a b
      let p := finProdFinEquiv.symm a
      let q := finProdFinEquiv.symm b
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, M, Matrix.of_apply,
        mul_apply, hA, BoundedContinuousFunction.algebraMap_apply,
        star_mul', star_sub, star_one, star_star, star_smul]
      have hKsymm := hK.1.inner_symm (x p.1) (x q.1) (y p.1 p.2) (y q.1 q.2)
      rw [← hKsymm]
      ring
    · have hform : star c ⬝ᵥ (M.map (fun g ↦ g ψ)) *ᵥ c =
          ∑ a : Fin (n * R), ∑ b : Fin (n * R),
            ⟪c a • y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2,
              ((1 - ψ.1 (x (finProdFinEquiv.symm a).1) *
                star (ψ.1 (x (finProdFinEquiv.symm b).1))) •
                  K (x (finProdFinEquiv.symm a).1) (x (finProdFinEquiv.symm b).1))
                (c b • y (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2)⟫_ℂ := by
        simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, M, Matrix.of_apply,
          mul_apply, hA, BoundedContinuousFunction.algebraMap_apply,
          Pi.star_apply, Finset.mul_sum, _root_.smul_apply, map_smul, inner_smul_left,
          inner_smul_right, RCLike.star_def]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hform]
      exact hK.2 ψ.1 ψ.2 (n * R) (fun a ↦ x (finProdFinEquiv.symm a).1)
        (fun a ↦ c a • y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
  obtain ⟨B, hB⟩ := exists_entrywise_sum_star_mul_of_forall_posSemidef M hM_psd
  have hexp : (∑ i : Fin n, ∑ j : Fin n,
      ⟪∑ r : Fin R, HilbertTensor.tmul ℂ (s i r) (y i r),
        HilbertTensor.mapL (ρ (A i j)) (K (x i) (x j))
          (∑ q : Fin R, HilbertTensor.tmul ℂ (s j q) (y j q))⟫_ℂ) =
      ∑ m : Fin (n * R),
        ((‖∑ a : Fin (n * R),
            ρ (B m a) (s (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)‖ ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ i j : Fin n,
        ⟪∑ r : Fin R, HilbertTensor.tmul ℂ (s i r) (y i r),
          HilbertTensor.mapL (ρ (A i j)) (K (x i) (x j))
            (∑ q : Fin R, HilbertTensor.tmul ℂ (s j q) (y j q))⟫_ℂ =
        ∑ r : Fin R, ∑ q : Fin R,
          ⟪s i r, ρ (M (finProdFinEquiv (i, r)) (finProdFinEquiv (j, q))) (s j q)⟫_ℂ := by
      intro i j
      simp only [map_sum, sum_inner, inner_sum, HilbertTensor.mapL_tmul, HilbertTensor.inner_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hM_rep : ρ (M (finProdFinEquiv (i, r)) (finProdFinEquiv (j, q))) =
          ⟪y i r, K (x i) (x j) (y j q)⟫_ℂ • ρ (A i j) := by
        simp only [M, Matrix.of_apply, Equiv.symm_apply_apply]
        rw [map_mul, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      rw [hM_rep, _root_.smul_apply, inner_smul_right, mul_comm]
    simp_rw [hinner]
    have hprod_sum : (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin R, ∑ q : Fin R,
        ⟪s i r, ρ (M (finProdFinEquiv (i, r)) (finProdFinEquiv (j, q))) (s j q)⟫_ℂ) =
        ∑ a : Fin (n * R), ∑ b : Fin (n * R),
          ⟪s (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2,
            ρ (M a b) (s (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2)⟫_ℂ := by
      conv_rhs =>
        rw [← Equiv.sum_comp finProdFinEquiv]
        arg 2; ext p; rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [Finset.sum_comm]
    rw [hprod_sum]
    have hterm : ∀ a b : Fin (n * R),
        ⟪s (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2,
          ρ (M a b) (s (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2)⟫_ℂ =
        ∑ m : Fin (n * R),
          ⟪ρ (B m a) (s (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2),
            ρ (B m b) (s (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2)⟫_ℂ := by
      intro a b
      rw [hB a b, map_sum, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, map_star, _root_.mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp_rw [hterm]
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => arg 2; ext a; rw [← sum_inner]
    rw [← inner_sum, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
    exact (Complex.ofReal_pow _ 2).symm
  rw [hexp]
  exact Finset.sum_nonneg fun _ _ ↦ Complex.zero_le_real.mpr (sq_nonneg _)

private lemma exists_fin_tmul_approx {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {n : ℕ} (η : Fin n → HilbertTensor ℂ H F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ) (s : Fin n → Fin R → H) (y : Fin n → Fin R → F),
      ∀ i : Fin n, ‖η i - ∑ r : Fin R, HilbertTensor.tmul ℂ (s i r) (y i r)‖ < ε := by
  let S_set : Set (HilbertTensor ℂ H F) :=
    {z | ∃ (u : H) (v : F), HilbertTensor.tmul ℂ u v = z}
  have happrox : ∀ i : Fin n, ∃ (k : ℕ) (s₀ : Fin k → H) (y₀ : Fin k → F),
      ‖η i - ∑ r : Fin k, HilbertTensor.tmul ℂ (s₀ r) (y₀ r)‖ < ε := by
    intro i
    have hmem : η i ∈ (Submodule.span ℂ S_set).topologicalClosure := by
      rw [HilbertTensor.topologicalClosure_span_tmul]; trivial
    obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
    change w ∈ Submodule.span ℂ S_set at hw
    rw [Submodule.mem_span_set] at hw
    obtain ⟨c, hc_supp, rfl⟩ := hw
    let l := c.support.equivFin
    refine ⟨c.support.card,
      fun r ↦ c (l.symm r).1 • Classical.choose (hc_supp (l.symm r).2),
      fun r ↦ Classical.choose (Classical.choose_spec (hc_supp (l.symm r).2)), ?_⟩
    have hsum : (∑ r : Fin c.support.card,
        HilbertTensor.tmul ℂ
          (c (l.symm r).1 • Classical.choose (hc_supp (l.symm r).2))
          (Classical.choose (Classical.choose_spec (hc_supp (l.symm r).2)))) =
        c.sum fun z a ↦ a • z := by
      simp only [Finsupp.sum]
      rw [← Finset.sum_coe_sort c.support, ← Equiv.sum_comp l.symm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [HilbertTensor.smul_tmul',
        Classical.choose_spec (Classical.choose_spec (hc_supp (l.symm r).2))]
    rw [hsum, ← dist_eq_norm]
    exact hdist
  choose k s₀ y₀ hbound using happrox
  let R : ℕ := Finset.univ.sup k
  refine ⟨R,
    fun i r ↦ if hr : r.1 < k i then s₀ i ⟨r.1, hr⟩ else 0,
    fun i r ↦ if hr : r.1 < k i then y₀ i ⟨r.1, hr⟩ else 0,
    fun i ↦ ?_⟩
  have hki : k i ≤ R := Finset.le_sup (Finset.mem_univ i)
  have hsum_eq : (∑ r : Fin R,
      HilbertTensor.tmul ℂ
        (if hr : r.1 < k i then s₀ i ⟨r.1, hr⟩ else 0)
        (if hr : r.1 < k i then y₀ i ⟨r.1, hr⟩ else 0)) =
      ∑ r : Fin (k i), HilbertTensor.tmul ℂ (s₀ i r) (y₀ i r) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.filter (fun r : Fin R ↦ r.1 < k i)
      Finset.univ))]
    · refine Finset.sum_bij (fun (r : Fin R) (hr : r ∈ Finset.filter (fun r : Fin R ↦ r.1 < k i)
          Finset.univ) ↦ (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin (k i)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 hki⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2])
    · intro r _ hr
      have hnot : ¬ r.1 < k i := fun hlt ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp [hnot]
  rw [hsum_eq]
  exact hbound i

/-- Every unitary $\Psi$-colligation has transfer function in the $\Psi$-Schur--Agler class
$\mathcal{S}\mathcal{A}_\Psi(\mathcal{U}, \mathcal{Y})$. -/
theorem PsiColligation.isSchurAgler_transferFunction {Ψ : Set (Ω → ℂ)}
    (C : PsiColligation Ψ U Y) (hΨ : IsTestFunctionFamily Ψ) :
    IsSchurAgler Ψ (C.transferFunction hΨ) := by
  intro K hK n x ξ
  let A : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ) :=
    Matrix.of fun i j ↦ 1 - evalElt hΨ (x i) * star (evalElt hΨ (x j))
  have hA : ∀ (i j : Fin n) (ψ : Ψ), A i j ψ = 1 - ψ.1 (x i) * star (ψ.1 (x j)) := by
    intro i j ψ; simp [A]
  let η : Fin n → HilbertTensor ℂ C.State Y := fun i ↦
    HilbertTensor.mapL (C.leftDefectOp hΨ (x i)) (ContinuousLinearMap.id ℂ Y) (ξ i)
  have hrew : (∑ i : Fin n, ∑ j : Fin n,
      ⟪ξ i, schurTensorProd (fun a b ↦ ContinuousLinearMap.id ℂ Y -
        (C.transferFunction hΨ a).comp (C.transferFunction hΨ b).adjoint) K (x i) (x j) (ξ j)⟫_ℂ) =
      ∑ i : Fin n, ∑ j : Fin n,
        ⟪η i, HilbertTensor.mapL (C.rep (A i j)) (K (x i) (x j)) (η j)⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [schurTensorProd_def, C.one_sub_transferFunction_comp_adjoint hΨ (x i) (x j)]
    change ⟪ξ i,
        HilbertTensor.mapL
          ((C.leftDefectOp hΨ (x i)).adjoint.comp
            ((C.rep (A i j)).comp (C.leftDefectOp hΨ (x j))))
          (K (x i) (x j)) (ξ j)⟫_ℂ =
      ⟪η i, HilbertTensor.mapL (C.rep (A i j)) (K (x i) (x j)) (η j)⟫_ℂ
    have hcomp : HilbertTensor.mapL
        ((C.leftDefectOp hΨ (x i)).adjoint.comp
          ((C.rep (A i j)).comp (C.leftDefectOp hΨ (x j))))
        (K (x i) (x j)) =
        (HilbertTensor.mapL (C.leftDefectOp hΨ (x i)) (ContinuousLinearMap.id ℂ Y)).adjoint.comp
          ((HilbertTensor.mapL (C.rep (A i j)) (K (x i) (x j))).comp
            (HilbertTensor.mapL (C.leftDefectOp hΨ (x j)) (ContinuousLinearMap.id ℂ Y))) := by
      rw [HilbertTensor.adjoint_mapL, ContinuousLinearMap.adjoint_id,
        ← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hrew]
  let q : (Fin n → HilbertTensor ℂ C.State Y) → ℂ := fun ζ ↦
    ∑ i : Fin n, ∑ j : Fin n,
      ⟪ζ i, HilbertTensor.mapL (C.rep (A i j)) (K (x i) (x j)) (ζ j)⟫_ℂ
  have hsum_cont : ∀ (s : Finset (Fin n))
      (f : Fin n → (Fin n → HilbertTensor ℂ C.State Y) → ℂ),
      (∀ k ∈ s, Continuous (f k)) → Continuous (fun ζ ↦ ∑ k ∈ s, f k ζ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simpa using continuous_const
    | insert a s ha ih =>
      intro f hf
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
  have hcont : Continuous q := by
    refine hsum_cont Finset.univ
      (fun i ζ ↦ ∑ j : Fin n, ⟪ζ i, HilbertTensor.mapL (C.rep (A i j)) (K (x i) (x j)) (ζ j)⟫_ℂ)
      (fun i _ ↦ hsum_cont Finset.univ
        (fun j ζ ↦ ⟪ζ i, HilbertTensor.mapL (C.rep (A i j)) (K (x i) (x j)) (ζ j)⟫_ℂ)
        (fun j _ ↦ ?_))
    exact (continuous_apply i).inner
      ((HilbertTensor.mapL (C.rep (A i j)) (K (x i) (x j))).continuous.comp (continuous_apply j))
  have hclosed : IsClosed {z : ℂ | (0 : ℂ) ≤ z} := by
    have hset : {z : ℂ | (0 : ℂ) ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [Complex.le_def, Complex.zero_re, Complex.zero_im, eq_comm]
    rw [hset]
    exact IsClosed.inter (isClosed_le continuous_const Complex.continuous_re)
      (isClosed_eq Complex.continuous_im continuous_const)
  have hmem : q η ∈ closure {z : ℂ | (0 : ℂ) ≤ z} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hq_cont := hcont.continuousAt (x := η)
    rw [Metric.continuousAt_iff] at hq_cont
    obtain ⟨δ, hδ, hδ_bound⟩ := hq_cont ε hε
    obtain ⟨R, s, y, happrox⟩ := exists_fin_tmul_approx η hδ
    let ζ₀ : Fin n → HilbertTensor ℂ C.State Y :=
      fun i ↦ ∑ r : Fin R, HilbertTensor.tmul ℂ (s i r) (y i r)
    have hdist_ζ : dist ζ₀ η < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      rw [dist_comm, dist_eq_norm]
      exact happrox i
    refine ⟨q ζ₀, ?_, by rw [dist_comm]; exact hδ_bound hdist_ζ⟩
    exact fin_sum_tmul_rep_nonneg C.rep hK x s y A hA
  change q η ∈ {z : ℂ | (0 : ℂ) ≤ z}
  rwa [← hclosed.closure_eq]

/-- Any function on `Ω₀ : Set Ω` realized by a unitary $\Psi$-colligation extends to a function in
$\mathcal{S}\mathcal{A}_\Psi(\mathcal{U}, \mathcal{Y})$ on all of `Ω`. -/
theorem HasColligationRealizationOn.exists_isSchurAgler_extension {Ψ : Set (Ω → ℂ)}
    {hΨ : IsTestFunctionFamily Ψ} {Ω₀ : Set Ω} {S₀ : Ω₀ → (U →L[ℂ] Y)}
    (h : HasColligationRealizationOn hΨ Ω₀ S₀) :
    ∃ S : Ω → (U →L[ℂ] Y), IsSchurAgler Ψ S ∧ ∀ x : Ω₀, S x.1 = S₀ x := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C.transferFunction hΨ, C.isSchurAgler_transferFunction hΨ, hC⟩

end ColligationToSchurAgler

section AglerDecompositionToColligation

variable {Ω : Type u₁} {U : Type u₂} {Y : Type u₃}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private lemma exists_colligation_of_isometry_extension {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) {Ω₀ : Set Ω} {S₀ : Ω₀ → (U →L[ℂ] Y)}
    {H : Type (max u₁ u₃)} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {H' : Type (max u₁ u₂ u₃)} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (π : (Ψ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (L : Ω₀ → (Y →L[ℂ] H))
    (M₀ : Submodule ℂ (WithLp 2 (H × Y)))
    (V₀ : M₀ →ₗᵢ[ℂ] WithLp 2 (H × U))
    (W : WithLp 2 (WithLp 2 (H × H') × Y) ≃ₗᵢ[ℂ] WithLp 2 (WithLp 2 (H × H') × U))
    (hW_ext : ∀ w : M₀,
      W (WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp w.1).1, (0 : H')), (WithLp.ofLp w.1).2)) =
        WithLp.toLp 2
          (WithLp.toLp 2 ((WithLp.ofLp (V₀ w)).1, (0 : H')), (WithLp.ofLp (V₀ w)).2))
    (hρ'_ext : ∀ (π₀ : (Ψ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)), ((Ψ →ᵇ ℂ) →⋆ₐ[ℂ] ℂ) →
      ∃ ρ' : (Ψ →ᵇ ℂ) →⋆ₐ[ℂ] (WithLp 2 (H × H') →L[ℂ] WithLp 2 (H × H')),
        ∀ (a : Ψ →ᵇ ℂ) (h : H),
          ρ' a (WithLp.toLp 2 (h, (0 : H'))) = WithLp.toLp 2 (π₀ a h, (0 : H')))
    (hV₀_gen : ∀ p : Ω₀ × Y,
      ∃ hw : WithLp.toLp 2 (π (star (evalElt hΨ p.1.1)) (L p.1 p.2), p.2) ∈ M₀,
        V₀ ⟨WithLp.toLp 2 (π (star (evalElt hΨ p.1.1)) (L p.1 p.2), p.2), hw⟩ =
          WithLp.toLp 2 (L p.1 p.2, (S₀ p.1).adjoint p.2)) :
    HasColligationRealizationOn hΨ Ω₀ S₀ := by
  obtain ⟨ψ₀, hψ₀⟩ := hΨ.1
  let χ : (Ψ →ᵇ ℂ) →⋆ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f ⟨ψ₀, hψ₀⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  obtain ⟨ρ', hρ'⟩ := hρ'_ext π χ
  let C : PsiColligation.{u₁, u₂, u₃, max u₁ u₂ u₃} Ψ U Y := ⟨_, ρ', W.symm⟩
  have hadj_inj : ∀ S₁ S₂ : U →L[ℂ] Y, S₁.adjoint = S₂.adjoint → S₁ = S₂ := fun S₁ S₂ hadj ↦ by
    simpa [ContinuousLinearMap.adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint hadj
  refine ⟨C, fun x ↦ hadj_inj _ _ ?_⟩
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  obtain ⟨hw, hVw⟩ := hV₀_gen (x, ξ)
  have hW_p := hW_ext ⟨_, hw⟩
  rw [hVw] at hW_p
  let hx : C.State := WithLp.toLp 2 (L x ξ, (0 : H'))
  have hρ'_hx : ρ' (star (evalElt hΨ x.1)) hx =
      WithLp.toLp 2 (π (star (evalElt hΨ x.1)) (L x ξ), (0 : H')) :=
    hρ' (star (evalElt hΨ x.1)) (L x ξ)
  have hW_hx : W (WithLp.toLp 2 (ρ' (star (evalElt hΨ x.1)) hx, ξ)) =
      WithLp.toLp 2 (hx, (S₀ x).adjoint ξ) := by
    rw [hρ'_hx]
    simpa [hx] using hW_p
  have hadj_W : (C.unitaryOp.toContinuousLinearEquiv.toContinuousLinearMap).adjoint =
      W.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [C.adjoint_unitaryOp_toCLM]
    ext z
    simp [C]
  have hW_action : W (WithLp.toLp 2 (ρ' (star (evalElt hΨ x.1)) hx, ξ)) =
      WithLp.toLp 2
        (C.blockA.adjoint (ρ' (star (evalElt hΨ x.1)) hx) + C.blockC.adjoint ξ,
         C.blockB.adjoint (ρ' (star (evalElt hΨ x.1)) hx) + C.blockD.adjoint ξ) := by
    apply WithLp.ofLp_injective 2
    ext1
    · have h1 := congrArg (fun T : WithLp 2 (C.State × Y) →L[ℂ] WithLp 2 (C.State × U) ↦
          (WithLp.ofLp (T (WithLp.toLp 2 (ρ' (star (evalElt hΨ x.1)) hx, ξ)))).1) hadj_W
      simp only [C.adjoint_blockA, C.adjoint_blockC,
        ContinuousLinearMap.comp_apply, WithLp.fstL_apply] at h1 ⊢
      have hsplit : WithLp.toLp 2 (ρ' (star (evalElt hΨ x.1)) hx, ξ) =
          inlL C.State Y (ρ' (star (evalElt hΨ x.1)) hx) + inrL C.State Y ξ := by
        apply WithLp.ofLp_injective 2; ext <;> simp
      rw [hsplit, map_add, map_add] at h1
      rw [hsplit, map_add]
      simp [C]
    · have h1 := congrArg (fun T : WithLp 2 (C.State × Y) →L[ℂ] WithLp 2 (C.State × U) ↦
          (WithLp.ofLp (T (WithLp.toLp 2 (ρ' (star (evalElt hΨ x.1)) hx, ξ)))).2) hadj_W
      simp only [C.adjoint_blockB, C.adjoint_blockD,
        ContinuousLinearMap.comp_apply, WithLp.sndL_apply] at h1 ⊢
      have hsplit : WithLp.toLp 2 (ρ' (star (evalElt hΨ x.1)) hx, ξ) =
          inlL C.State Y (ρ' (star (evalElt hΨ x.1)) hx) + inrL C.State Y ξ := by
        apply WithLp.ofLp_injective 2; ext <;> simp
      rw [hsplit, map_add, map_add] at h1
      rw [hsplit, map_add]
      simp [C]
  rw [hW_action] at hW_hx
  have h1_eq : C.blockA.adjoint (ρ' (star (evalElt hΨ x.1)) hx) + C.blockC.adjoint ξ = hx :=
    congrArg (fun z : WithLp 2 (C.State × U) ↦ (WithLp.ofLp z).1) hW_hx
  have h2_eq : C.blockB.adjoint (ρ' (star (evalElt hΨ x.1)) hx) + C.blockD.adjoint ξ =
      (S₀ x).adjoint ξ :=
    congrArg (fun z : WithLp 2 (C.State × U) ↦ (WithLp.ofLp z).2) hW_hx
  have hres : (1 - C.blockA.adjoint.comp (C.rep (star (evalElt hΨ x.1)))) hx =
      C.blockC.adjoint ξ := by
    change hx - C.blockA.adjoint (ρ' (star (evalElt hΨ x.1)) hx) = C.blockC.adjoint ξ
    nth_rw 1 [← h1_eq]
    abel
  have hhx_sol : hx =
      (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x.1).unit⁻¹.val
        (C.blockC.adjoint ξ) := by
    rw [← hres]
    have hinv := Units.inv_mul (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x.1).unit
    exact (congrArg (fun T : C.State →L[ℂ] C.State ↦ T hx) hinv).symm
  rw [C.adjoint_transferFunction hΨ x.1]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ← hhx_sol]
  rw [add_comm]
  exact h2_eq

/-- Every function on `Ω₀ : Set Ω` admitting an Agler decomposition on `Ω₀` is realized by a
unitary $\Psi$-colligation. -/
theorem HasAglerDecompositionOn.hasColligationRealizationOn {Ψ : Set (Ω → ℂ)}
    {hΨ : IsTestFunctionFamily Ψ} {Ω₀ : Set Ω} {S₀ : Ω₀ → (U →L[ℂ] Y)}
    (h : HasAglerDecompositionOn hΨ Ω₀ S₀) :
    HasColligationRealizationOn hΨ Ω₀ S₀ := by
  obtain ⟨Γ, hΓ_cp, hΓ_eq⟩ := h
  obtain ⟨H, _, _, _, π, L, hKS⟩ := hΓ_cp.exists_kolmogorovStinespring
  let gen₁ : Ω₀ × Y → WithLp 2 (H × Y) := fun p ↦
    WithLp.toLp 2 (π (star (evalElt hΨ p.1.1)) (L p.1 p.2), p.2)
  let gen₂ : Ω₀ × Y → WithLp 2 (H × U) := fun p ↦
    WithLp.toLp 2 (L p.1 p.2, (S₀ p.1).adjoint p.2)
  have hinner_gen : ∀ p q : Ω₀ × Y, ⟪gen₁ p, gen₁ q⟫_ℂ = ⟪gen₂ p, gen₂ q⟫_ℂ := by
    intro ⟨x, ξ⟩ ⟨y, η⟩
    simp only [gen₁, gen₂, WithLp.prod_inner_apply]
    have h1 := congrArg (fun T : Y →L[ℂ] Y ↦ ⟪ξ, T η⟫_ℂ) (hΓ_eq x y)
    rw [sub_apply, inner_sub_right, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      hKS x y, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, map_sub, map_one, map_mul,
      sub_apply, one_apply_eq_self, _root_.mul_apply_eq_comp, map_sub, inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_right (S₀ y),
      ContinuousLinearMap.adjoint_inner_right (L x),
      ContinuousLinearMap.adjoint_inner_right (L x)] at h1
    have hadj : ⟪π (star (evalElt hΨ x.1)) (L x ξ), π (star (evalElt hΨ y.1)) (L y η)⟫_ℂ =
        ⟪L x ξ, π (evalElt hΨ x.1) (π (star (evalElt hΨ y.1)) (L y η))⟫_ℂ := by
      have hstar : (π (star (evalElt hΨ x.1))).adjoint = π (evalElt hΨ x.1) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star]
      rw [← ContinuousLinearMap.adjoint_inner_right, hstar]
    rw [hadj]
    linear_combination h1
  let M₀ : Submodule ℂ (WithLp 2 (H × Y)) := Submodule.span ℂ (Set.range gen₁)
  let Φ₁ : (Ω₀ × Y →₀ ℂ) →ₗ[ℂ] WithLp 2 (H × Y) := Finsupp.linearCombination ℂ gen₁
  let Φ₂ : (Ω₀ × Y →₀ ℂ) →ₗ[ℂ] WithLp 2 (H × U) := Finsupp.linearCombination ℂ gen₂
  have hinner_comb : ∀ c d : Ω₀ × Y →₀ ℂ, ⟪Φ₁ c, Φ₁ d⟫_ℂ = ⟪Φ₂ c, Φ₂ d⟫_ℂ := by
    intro c d
    simp only [Φ₁, Φ₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun q _ ↦ congrArg (d q * ·) ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hinner_gen p q]
  have hnorm_comb : ∀ c : Ω₀ × Y →₀ ℂ, ‖Φ₂ c‖ = ‖Φ₁ c‖ := by
    intro c
    have hsq : ‖Φ₂ c‖ ^ 2 = ‖Φ₁ c‖ ^ 2 := by
      have h1 := congrArg Complex.re (hinner_comb c c)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      norm_cast at h1
      exact h1.symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hker_le : LinearMap.ker Φ₁ ≤ LinearMap.ker Φ₂ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, hnorm_comb, hc, norm_zero]
  have hrange : LinearMap.range Φ₁ = M₀ := Finsupp.range_linearCombination ℂ (v := gen₁)
  let eM := (Φ₁.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hrange)
  let V₀_lin : M₀ →ₗ[ℂ] WithLp 2 (H × U) :=
    (Submodule.liftQ (LinearMap.ker Φ₁) Φ₂ hker_le).comp eM.symm.toLinearMap
  have hV₀_apply : ∀ c : Ω₀ × Y →₀ ℂ,
      V₀_lin ⟨Φ₁ c, hrange ▸ LinearMap.mem_range_self Φ₁ c⟩ = Φ₂ c := by
    intro c
    have hq : eM.symm ⟨Φ₁ c, hrange ▸ LinearMap.mem_range_self Φ₁ c⟩ =
        Submodule.Quotient.mk c := by
      apply eM.injective
      ext
      simp [eM]
    dsimp only [V₀_lin]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply]
  let V₀ : M₀ →ₗᵢ[ℂ] WithLp 2 (H × U) :=
    { toLinearMap := V₀_lin
      norm_map' := fun w ↦ by
        have hw1 : w.1 ∈ LinearMap.range Φ₁ := by rw [hrange]; exact w.2
        obtain ⟨c, hc⟩ := hw1
        have hw : w = ⟨Φ₁ c, hrange ▸ LinearMap.mem_range_self Φ₁ c⟩ := Subtype.ext hc.symm
        rw [hw, hV₀_apply c, hnorm_comb c]
        rfl }
  obtain ⟨W, hW_ext, hρ'_ext⟩ := exists_unitary_extension_of_isometry M₀ V₀
  refine exists_colligation_of_isometry_extension hΨ π L M₀ V₀ W hW_ext hρ'_ext fun p ↦ ?_
  refine ⟨Submodule.subset_span ⟨p, rfl⟩, ?_⟩
  have h1 := hV₀_apply (Finsupp.single p 1)
  simpa [V₀, Φ₁, Φ₂, gen₁, gen₂] using h1

/-- Equivalence between `HasColligationRealizationOn` and `HasAdjointColligationRealizationOn`. -/
theorem hasColligationRealizationOn_iff_hasAdjointColligationRealizationOn {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) (Ω₀ : Set Ω) (S₀ : Ω₀ → (U →L[ℂ] Y)) :
    HasColligationRealizationOn hΨ Ω₀ S₀ ↔ HasAdjointColligationRealizationOn hΨ Ω₀ S₀ := by
  constructor
  · rintro ⟨C, hC⟩
    let W : PsiColligation.{u₁, u₃, u₂, max u₁ u₂ u₃} Ψ Y U := ⟨C.State, C.rep, C.unitaryOp.symm⟩
    refine ⟨W, fun x ↦ ?_⟩
    rw [← hC x, C.adjoint_transferFunction hΨ x.1]
    have hA : W.blockA = C.blockA.adjoint := by
      refine ContinuousLinearMap.ext fun h₁ ↦ ext_inner_right ℂ fun h₂ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 : ⟪W.unitaryOp (WithLp.toLp 2 (h₁, (0 : Y))), WithLp.toLp 2 (h₂, (0 : U))⟫_ℂ =
          ⟪WithLp.toLp 2 (h₁, (0 : Y)), C.unitaryOp (WithLp.toLp 2 (h₂, (0 : U)))⟫_ℂ := by
        simpa [W] using (C.unitaryOp.inner_map_map (C.unitaryOp.symm (WithLp.toLp 2 (h₁, (0 : Y))))
          (WithLp.toLp 2 (h₂, (0 : U)))).symm
      simpa [W.blockA_apply, C.blockA_apply, WithLp.prod_inner_apply] using h1
    have hB : W.blockB = C.blockC.adjoint := by
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun h₂ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 : ⟪W.unitaryOp (WithLp.toLp 2 ((0 : C.State), y)), WithLp.toLp 2 (h₂, (0 : U))⟫_ℂ =
          ⟪WithLp.toLp 2 ((0 : C.State), y), C.unitaryOp (WithLp.toLp 2 (h₂, (0 : U)))⟫_ℂ := by
        simpa [W] using (C.unitaryOp.inner_map_map
          (C.unitaryOp.symm (WithLp.toLp 2 ((0 : C.State), y)))
          (WithLp.toLp 2 (h₂, (0 : U)))).symm
      simpa [W.blockB_apply, C.blockC_apply, WithLp.prod_inner_apply] using h1
    have hC' : W.blockC = C.blockB.adjoint := by
      refine ContinuousLinearMap.ext fun h₁ ↦ ext_inner_right ℂ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 : ⟪W.unitaryOp (WithLp.toLp 2 (h₁, (0 : Y))), WithLp.toLp 2 ((0 : C.State), u)⟫_ℂ =
          ⟪WithLp.toLp 2 (h₁, (0 : Y)), C.unitaryOp (WithLp.toLp 2 ((0 : C.State), u))⟫_ℂ := by
        simpa [W] using (C.unitaryOp.inner_map_map
          (C.unitaryOp.symm (WithLp.toLp 2 (h₁, (0 : Y))))
          (WithLp.toLp 2 ((0 : C.State), u))).symm
      simpa [W.blockC_apply, C.blockB_apply, WithLp.prod_inner_apply] using h1
    have hD : W.blockD = C.blockD.adjoint := by
      refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 : ⟪W.unitaryOp (WithLp.toLp 2 ((0 : C.State), y)),
          WithLp.toLp 2 ((0 : C.State), u)⟫_ℂ =
          ⟪WithLp.toLp 2 ((0 : C.State), y), C.unitaryOp (WithLp.toLp 2 ((0 : C.State), u))⟫_ℂ := by
        simpa [W] using (C.unitaryOp.inner_map_map
          (C.unitaryOp.symm (WithLp.toLp 2 ((0 : C.State), y)))
          (WithLp.toLp 2 ((0 : C.State), u))).symm
      simpa [W.blockD_apply, C.blockD_apply, WithLp.prod_inner_apply] using h1
    have hu : (W.isUnit_one_sub_blockA_comp_rep_star_evalElt hΨ x.1).unit =
        (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x.1).unit := by
      ext1; simp [W, hA]
    simp only [W, hB, hC', hD, hu]
  · rintro ⟨W, hW⟩
    let C : PsiColligation.{u₁, u₂, u₃, max u₁ u₂ u₃} Ψ U Y := ⟨W.State, W.rep, W.unitaryOp.symm⟩
    have hadj_inj : ∀ S₁ S₂ : U →L[ℂ] Y, S₁.adjoint = S₂.adjoint → S₁ = S₂ := fun S₁ S₂ hadj ↦ by
      simpa [ContinuousLinearMap.adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint hadj
    refine ⟨C, fun x ↦ hadj_inj _ _ ?_⟩
    rw [hW x, C.adjoint_transferFunction hΨ x.1]
    have hA : C.blockA = W.blockA.adjoint := by
      refine ContinuousLinearMap.ext fun h₁ ↦ ext_inner_right ℂ fun h₂ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 : ⟪C.unitaryOp (WithLp.toLp 2 (h₁, (0 : U))), WithLp.toLp 2 (h₂, (0 : Y))⟫_ℂ =
          ⟪WithLp.toLp 2 (h₁, (0 : U)), W.unitaryOp (WithLp.toLp 2 (h₂, (0 : Y)))⟫_ℂ := by
        simpa [C] using (W.unitaryOp.inner_map_map (W.unitaryOp.symm (WithLp.toLp 2 (h₁, (0 : U))))
          (WithLp.toLp 2 (h₂, (0 : Y)))).symm
      simpa [C.blockA_apply, W.blockA_apply, WithLp.prod_inner_apply] using h1
    have hB : C.blockB = W.blockC.adjoint := by
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun h₂ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 : ⟪C.unitaryOp (WithLp.toLp 2 ((0 : W.State), u)), WithLp.toLp 2 (h₂, (0 : Y))⟫_ℂ =
          ⟪WithLp.toLp 2 ((0 : W.State), u), W.unitaryOp (WithLp.toLp 2 (h₂, (0 : Y)))⟫_ℂ := by
        simpa [C] using (W.unitaryOp.inner_map_map
          (W.unitaryOp.symm (WithLp.toLp 2 ((0 : W.State), u)))
          (WithLp.toLp 2 (h₂, (0 : Y)))).symm
      simpa [C.blockB_apply, W.blockC_apply, WithLp.prod_inner_apply] using h1
    have hC' : C.blockC = W.blockB.adjoint := by
      refine ContinuousLinearMap.ext fun h₁ ↦ ext_inner_right ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 : ⟪C.unitaryOp (WithLp.toLp 2 (h₁, (0 : U))), WithLp.toLp 2 ((0 : W.State), y)⟫_ℂ =
          ⟪WithLp.toLp 2 (h₁, (0 : U)), W.unitaryOp (WithLp.toLp 2 ((0 : W.State), y))⟫_ℂ := by
        simpa [C] using (W.unitaryOp.inner_map_map
          (W.unitaryOp.symm (WithLp.toLp 2 (h₁, (0 : U))))
          (WithLp.toLp 2 ((0 : W.State), y))).symm
      simpa [C.blockC_apply, W.blockB_apply, WithLp.prod_inner_apply] using h1
    have hD : C.blockD = W.blockD.adjoint := by
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 : ⟪C.unitaryOp (WithLp.toLp 2 ((0 : W.State), u)),
          WithLp.toLp 2 ((0 : W.State), y)⟫_ℂ =
          ⟪WithLp.toLp 2 ((0 : W.State), u), W.unitaryOp (WithLp.toLp 2 ((0 : W.State), y))⟫_ℂ := by
        simpa [C] using (W.unitaryOp.inner_map_map
          (W.unitaryOp.symm (WithLp.toLp 2 ((0 : W.State), u)))
          (WithLp.toLp 2 ((0 : W.State), y))).symm
      simpa [C.blockD_apply, W.blockD_apply, WithLp.prod_inner_apply] using h1
    have hu : (C.isUnit_one_sub_blockA_adjoint_comp_rep_star_evalElt hΨ x.1).unit =
        (W.isUnit_one_sub_blockA_comp_rep_star_evalElt hΨ x.1).unit := by
      ext1
      simp [C, hA, ContinuousLinearMap.adjoint_adjoint]
    simp only [C, hB, hC', hD, hu, ContinuousLinearMap.adjoint_adjoint]

end AglerDecompositionToColligation

section RealizationTheorem

variable {Ω U Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Every `S ∈ IsSchurAgler Ψ` admits an Agler decomposition on any subset `Ω₀ : Set Ω`. -/
theorem IsSchurAgler.hasAglerDecompositionOn {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) {S : Ω → (U →L[ℂ] Y)} (hS : IsSchurAgler Ψ S)
    (Ω₀ : Set Ω) :
    HasAglerDecompositionOn hΨ Ω₀ (fun x : Ω₀ ↦ S x.1) := by
  let J : Ω → Ω → (Y →L[ℂ] Y) := fun x y ↦
    ContinuousLinearMap.id ℂ Y - (S x).comp (S y).adjoint
  have hJ_adj : ∀ x y : Ω, (J x y).adjoint = J y x := fun x y ↦ by
    simp [J, map_sub, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  obtain ⟨Γ, hΓ_cp, hΓ_eq⟩ := exists_completelyPositiveKernel_aglerDecomposition hΨ hJ_adj hS
  exact ⟨fun x y ↦ Γ x.1 y.1, hΓ_cp.comap Subtype.val, fun x y ↦ hΓ_eq x.1 y.1⟩

/-- Every `s ∈ IsScalarSchurAgler Ψ` admits a scalar Agler decomposition on any subset
`Ω₀ : Set Ω`. -/
theorem IsScalarSchurAgler.hasScalarAglerDecompositionOn {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) {s : Ω → ℂ} (hs : IsScalarSchurAgler Ψ s)
    (Ω₀ : Set Ω) :
    HasScalarAglerDecompositionOn hΨ Ω₀ (fun x : Ω₀ ↦ s x.1) := by
  let j : Ω → Ω → ℂ := fun x y ↦ 1 - s x * star (s y)
  have hj_symm : ∀ x y : Ω, star (j x y) = j y x := fun x y ↦ by
    simp [j, mul_comm]
  obtain ⟨Γ, hΓ_cp, hΓ_eq⟩ :=
    exists_scalarCompletelyPositiveKernel_aglerDecomposition hΨ hj_symm hs
  exact ⟨fun x y ↦ Γ x.1 y.1, hΓ_cp.comap Subtype.val, fun x y ↦ hΓ_eq x.1 y.1⟩

/-- **$\Psi$-Schur--Agler Realization Theorem (`\label{thm:sa-realization}`)**: for any subset
`Ω₀ : Set Ω` and `S₀ : Ω₀ → (U →L[ℂ] Y)`, extension to `IsSchurAgler Ψ`, Agler decomposition on
`Ω₀`, $\Psi$-unitary colligation realization on `Ω₀`, and adjoint $\Psi$-unitary colligation
realization on `Ω₀` are all equivalent. -/
theorem isSchurAgler_on_tfae {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) (Ω₀ : Set Ω) (S₀ : Ω₀ → (U →L[ℂ] Y)) :
    List.TFAE
      [ ∃ S : Ω → (U →L[ℂ] Y), IsSchurAgler Ψ S ∧ ∀ x : Ω₀, S x.1 = S₀ x,
        HasAglerDecompositionOn hΨ Ω₀ S₀,
        HasColligationRealizationOn hΨ Ω₀ S₀,
        HasAdjointColligationRealizationOn hΨ Ω₀ S₀ ] := by
  tfae_have 1 → 2 := by
    rintro ⟨S, hS, hS_eq⟩
    have hdec := hS.hasAglerDecompositionOn hΨ Ω₀
    have hfun : (fun x : Ω₀ ↦ S x.1) = S₀ := funext hS_eq
    rwa [hfun] at hdec
  tfae_have 2 → 3 := HasAglerDecompositionOn.hasColligationRealizationOn
  tfae_have 3 ↔ 4 := hasColligationRealizationOn_iff_hasAdjointColligationRealizationOn hΨ Ω₀ S₀
  tfae_have 3 → 1 := HasColligationRealizationOn.exists_isSchurAgler_extension
  tfae_finish

/-- Equivalence between `IsSchurAgler` extension from `Ω₀` and `HasAglerDecompositionOn`. -/
theorem exists_isSchurAgler_extension_iff_hasAglerDecompositionOn {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) (Ω₀ : Set Ω) (S₀ : Ω₀ → (U →L[ℂ] Y)) :
    (∃ S : Ω → (U →L[ℂ] Y), IsSchurAgler Ψ S ∧ ∀ x : Ω₀, S x.1 = S₀ x) ↔
      HasAglerDecompositionOn hΨ Ω₀ S₀ :=
  (isSchurAgler_on_tfae hΨ Ω₀ S₀).out 1 2

/-- Equivalence between `IsScalarSchurAgler` extension from `Ω₀` and
`HasScalarAglerDecompositionOn`. -/
theorem exists_isScalarSchurAgler_extension_iff_hasScalarAglerDecompositionOn {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) (Ω₀ : Set Ω) (s₀ : Ω₀ → ℂ) :
    (∃ s : Ω → ℂ, IsScalarSchurAgler Ψ s ∧ ∀ x : Ω₀, s x.1 = s₀ x) ↔
      HasScalarAglerDecompositionOn hΨ Ω₀ s₀ := by
  rw [hasScalarAglerDecompositionOn_iff_hasAglerDecompositionOn,
    ← exists_isSchurAgler_extension_iff_hasAglerDecompositionOn hΨ Ω₀]
  constructor
  · rintro ⟨s, hs, hs_eq⟩
    refine ⟨fun z ↦ ContinuousLinearMap.mul ℂ ℂ (s z),
      isScalarSchurAgler_iff_isSchurAgler_mul.mp hs, fun x ↦ ?_⟩
    simp [hs_eq x]
  · rintro ⟨S, hS, hS_eq⟩
    refine ⟨fun z ↦ S z 1, ?_, fun x ↦ ?_⟩
    · rw [isScalarSchurAgler_iff_isSchurAgler_mul]
      have hmul : (fun z ↦ ContinuousLinearMap.mul ℂ ℂ (S z 1)) = S := by
        funext z; ext; simp [ContinuousLinearMap.mul_apply', mul_comm]
      rwa [hmul]
    · have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) (hS_eq x)
      simpa [ContinuousLinearMap.mul_apply'] using h1

end RealizationTheorem

end PaperLib.SchurAgler
