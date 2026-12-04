module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.DVRQuotientDuality
public import PaperLib.NumberTheory.ReducibleGMARibetExtension.ProfinitePartitionExtraction

import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Divisible-Quotient Adjoint Cohomology, Schur Vanishing, and Quotient-Dual Embeddings

Injectivity of passing from mod-`ϖ^m` adjoint coefficients `Ad(O ⧸ ϖ^m)` to divisible
coefficients `Ad(K_O ⧸ O)` across `FirstCohomology`, `TauCeti.ContCohomology.H1`, and
`continuousCohomology 1`, DVR-quotient and divisible Schur `H^0` vanishing, and composite
injective `O`-linear embeddings `(Q ⊗[T] B) ↪ H¹(G, Ad(K_O ⧸ O))` for two-block and multi-block
GMAs, proved under standard Lean axioms.

## Main declarations

* `GaloisDeformation.dvrModRep`, `GaloisDeformation.dvrDivisibleQuotient`,
  `GaloisDeformation.dvrQuotientToDivisibleQuotient`,
  `GaloisDeformation.dvrQuotientToDivisibleQuotient_def`,
  `GaloisDeformation.dvrQuotientToDivisibleQuotient_mk`,
  `GaloisDeformation.dvrQuotientToDivisibleQuotient_injective`,
  `GaloisDeformation.mem_range_dvrQuotientToDivisibleQuotient_iff`.
* `GaloisDeformation.subsingleton_fixedPoints_blockGMAAdjoint_of_char_ne`,
  `GaloisDeformation.blockGMAAdjointCoeffMap`,
  `GaloisDeformation.blockGMAAdjointCoeffMap_toMatrix`,
  `GaloisDeformation.subsingleton_fixedPoints_blockGMAAdjoint_dvrQuotient`,
  `GaloisDeformation.subsingleton_fixedPoints_blockGMAAdjoint_divisibleQuotient`.
* `GaloisDeformation.firstCohomologyQuotientToDivisible`,
  `GaloisDeformation.firstCohomologyQuotientToDivisible_apply`,
  `GaloisDeformation.firstCohomologyQuotientToDivisible_injective`,
  `GaloisDeformation.contH1QuotientToDivisible`,
  `GaloisDeformation.contH1QuotientToDivisible_injective`,
  `GaloisDeformation.continuousCohomologyQuotientToDivisible`,
  `GaloisDeformation.continuousCohomologyQuotientToDivisible_injective`.
* `GaloisDeformation.blockGMAAdjointCongrOfEq`,
  `GaloisDeformation.firstCohomologyBlockAdjointCongrOfEq`,
  `GaloisDeformation.blockGMAQuotientDualEmbedding`,
  `GaloisDeformation.multiBlockGMAQuotientDualEmbedding`.
-/

universe u

public section

open IsLocalRing Matrix NumberTheory
open scoped MonoidAlgebra TensorProduct

namespace GaloisDeformation
open Representation (ofMatrixGL ofMatrixGL_apply_apply)

/-! ### 1. Divisible quotients, DVR/divisible Schur `H^0` vanishing, and `H^1` injectivity -/

section DivisibleQuotientCohomology

/-- Reduction of an `O`-valued matrix representation modulo `maximalIdeal O ^ m`. -/
abbrev dvrModRep {O G d : Type*} [CommRing O] [IsLocalRing O] [Group G] [Fintype d]
    [DecidableEq d] (m : ℕ) (ρ : G →* Matrix.GeneralLinearGroup d O) :
    G →* Matrix.GeneralLinearGroup d (O ⧸ maximalIdeal O ^ m) :=
  (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal O ^ m))).comp ρ

/-- The `O`-divisible quotient `K_O ⧸ O` attached to an `O`-fraction field `K_O`. -/
abbrev dvrDivisibleQuotient (O K_O : Type*) [CommRing O] [Field K_O] [Algebra O K_O] : Type _ :=
  K_O ⧸ LinearMap.range (Algebra.linearMap O K_O)

section DivisibleMap
variable {O : Type*} (K_O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K_O] [Algebra O K_O] [IsFractionRing O K_O] {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ)

/-- Canonical `O`-linear embedding `O ⧸ maximalIdeal O ^ m →ₗ[O] (K_O ⧸ O)` sending
`mk o ↦ mk (o / ϖ ^ m)`. -/
@[expose]
noncomputable def dvrQuotientToDivisibleQuotient :
    (O ⧸ maximalIdeal O ^ m) →ₗ[O] dvrDivisibleQuotient O K_O :=
  Submodule.liftQ (maximalIdeal O ^ m)
    { toFun := fun o ↦ Submodule.mkQ (LinearMap.range (Algebra.linearMap O K_O))
        ((algebraMap O K_O (ϖ ^ m))⁻¹ * algebraMap O K_O o)
      map_add' := fun a b ↦ by rw [map_add, mul_add, map_add]
      map_smul' := fun r o ↦ by
        change Submodule.mkQ _ ((algebraMap O K_O (ϖ ^ m))⁻¹ * algebraMap O K_O (r * o)) =
          r • Submodule.mkQ _ ((algebraMap O K_O (ϖ ^ m))⁻¹ * algebraMap O K_O o)
        rw [← (LinearMap.range (Algebra.linearMap O K_O)).mkQ.map_smul r]
        congr 1; rw [map_mul, mul_left_comm, Algebra.smul_def] }
    (fun o ho ↦ by
      rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ho
      obtain ⟨u, rfl⟩ := ho
      have hne : algebraMap O K_O (ϖ ^ m) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective O K_O)).mpr (pow_ne_zero m hϖ.ne_zero)
      refine ⟨u, ?_⟩
      change algebraMap O K_O u = (algebraMap O K_O (ϖ ^ m))⁻¹ * algebraMap O K_O (ϖ ^ m * u)
      rw [map_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul])

/-- Definitional formula for `dvrQuotientToDivisibleQuotient`. -/
theorem dvrQuotientToDivisibleQuotient_def (o : O) :
    dvrQuotientToDivisibleQuotient K_O hϖ m (Ideal.Quotient.mk (maximalIdeal O ^ m) o) =
      Submodule.mkQ (LinearMap.range (Algebra.linearMap O K_O))
        ((algebraMap O K_O (ϖ ^ m))⁻¹ * algebraMap O K_O o) :=
  rfl

/-- Pointwise application formula for `dvrQuotientToDivisibleQuotient`. -/
@[simp, grind =]
theorem dvrQuotientToDivisibleQuotient_mk (o : O) :
    dvrQuotientToDivisibleQuotient K_O hϖ m (Ideal.Quotient.mk (maximalIdeal O ^ m) o) =
      Submodule.Quotient.mk ((algebraMap O K_O (ϖ ^ m))⁻¹ * algebraMap O K_O o) :=
  rfl

/-- `dvrQuotientToDivisibleQuotient K_O hϖ m` is injective. -/
theorem dvrQuotientToDivisibleQuotient_injective :
    Function.Injective (dvrQuotientToDivisibleQuotient K_O hϖ m) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [dvrQuotientToDivisibleQuotient_mk, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hq
  obtain ⟨u, hu⟩ := hq
  have hne : algebraMap O K_O (ϖ ^ m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K_O)).mpr (pow_ne_zero m hϖ.ne_zero)
  have ho : algebraMap O K_O o = algebraMap O K_O (ϖ ^ m * u) := by
    rw [map_mul, Algebra.linearMap_apply] at *
    rw [hu, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨u, IsFractionRing.injective O K_O ho⟩)

/-- The range of `dvrQuotientToDivisibleQuotient K_O hϖ m` is the `(ϖ ^ m)`-torsion of
`K_O ⧸ O`. -/
theorem mem_range_dvrQuotientToDivisibleQuotient_iff {y : dvrDivisibleQuotient O K_O} :
    y ∈ LinearMap.range (dvrQuotientToDivisibleQuotient K_O hϖ m) ↔ (ϖ ^ m) • y = 0 := by
  constructor
  · rintro ⟨q, rfl⟩; obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [← map_smul]
    have h0 : (ϖ ^ m) • Ideal.Quotient.mk (maximalIdeal O ^ m) o = 0 := by
      change Ideal.Quotient.mk (maximalIdeal O ^ m) (ϖ ^ m * o) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [h0, map_zero]
  · intro hy
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (Algebra.linearMap O K_O)) y
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at hy
    obtain ⟨o, ho⟩ := hy
    have hne : algebraMap O K_O (ϖ ^ m) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O K_O)).mpr (pow_ne_zero m hϖ.ne_zero)
    refine ⟨Ideal.Quotient.mk (maximalIdeal O ^ m) o, ?_⟩
    rw [dvrQuotientToDivisibleQuotient_mk]; congr 1
    rw [Algebra.linearMap_apply, Algebra.smul_def] at ho
    rw [ho, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end DivisibleMap

private lemma isIrreducible_ofMatrixGL_finOne {k G : Type*} [Field k] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 1) k) :
    (ofMatrixGL ρ).IsIrreducible := by
  have : Nontrivial (Subrepresentation (ofMatrixGL ρ)) :=
    ⟨⟨⊥, ⊤, fun h ↦ one_ne_zero (by
      have hv : (fun _ : Fin 1 ↦ (1 : k)) ∈ (⊥ : Subrepresentation
          (ofMatrixGL ρ)) := by rw [h]; trivial
      exact congrFun ((Submodule.mem_bot k).mp hv) (0 : Fin 1))⟩⟩
  refine IsSimpleOrder.mk fun S ↦ ?_
  by_cases hS : ∃ v : Fin 1 → k, v ∈ S ∧ v ≠ 0
  · obtain ⟨v, hvS, hv0⟩ := hS; right; refine eq_top_iff.mpr fun w _ ↦ ?_
    have hv0' : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun r ↦ by fin_cases r; exact h0)
    exact (funext fun r ↦ by fin_cases r; simp [mul_assoc, inv_mul_cancel₀ hv0'] :
      (w 0 * (v 0)⁻¹) • v = w) ▸ S.toSubmodule.smul_mem _ hvS
  · left; exact eq_bot_iff.mpr fun v hv ↦ by_contra fun hv0 ↦ hS ⟨v, hv, hv0⟩

/-- Schur `H^0` vanishing for distinct `1`-dimensional matrix representations over a field `k`. -/
theorem subsingleton_fixedPoints_blockGMAAdjoint_of_char_ne {k G M : Type*} [Field k] [Group G]
    {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 1) k} [AddCommGroup M] [Module k M]
    (hne : ρ₁ ≠ ρ₂) :
    Subsingleton (NumberTheory.fixedPointsSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ M)) := by
  have heq_empty : IsEmpty ((ofMatrixGL ρ₂).Equiv (ofMatrixGL ρ₁)) := by
    refine ⟨fun e ↦ hne (MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ ?_)⟩
    fin_cases i; fin_cases j; let u : Fin 1 → k := fun _ ↦ 1
    have h0 : e u 0 ≠ 0 := fun hzero ↦ one_ne_zero (congrFun (e.injective
      ((funext fun r ↦ by fin_cases r; exact hzero : e u = 0).trans (map_zero e).symm)) 0)
    have hint := congrFun (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) u) 0
    simp only [LinearMap.coe_comp, Function.comp_apply, ofMatrixGL_apply_apply,
      Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one, Fin.isValue] at hint
    have hvec : ((ρ₂ g : Matrix (Fin 1) (Fin 1) k) *ᵥ u) =
        ((ρ₂ g : Matrix (Fin 1) (Fin 1) k) 0 0) • u :=
      funext fun r ↦ by fin_cases r; simp [Matrix.mulVec_apply, dotProduct, u]
    rw [hvec, map_smul] at hint
    exact mul_right_cancel₀ h0 (by simpa [u] using hint.symm)
  rw [subsingleton_fixedPoints_blockGMAAdjoint_of_isEmpty_equiv (M := M)
    (isIrreducible_ofMatrixGL_finOne ρ₁)
    (isIrreducible_ofMatrixGL_finOne ρ₂) heq_empty]
  infer_instance

/-- `O`-linear map on `BlockGMAAdjoint` induced by `f : M₁ →ₗ[O] M₂`. -/
@[expose]
noncomputable def blockGMAAdjointCoeffMap {O S₁ S₂ G : Type*} [CommRing O] [CommRing S₁]
    [CommRing S₂] [Group G] {d₁ d₂ : Type*} [Fintype d₁]
    [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S₁} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S₁}
    {σ₁ : G →* Matrix.GeneralLinearGroup d₁ S₂} {σ₂ : G →* Matrix.GeneralLinearGroup d₂ S₂}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂] [Module O M₂]
    (f : M₁ →ₗ[O] M₂) :
    BlockGMAAdjoint ρ₁ ρ₂ M₁ →ₗ[O] BlockGMAAdjoint σ₁ σ₂ M₂ where
  toFun X := ⟨X.toMatrix.map f⟩
  map_add' _ _ := BlockGMAAdjoint.ext <| by ext p q; simp
  map_smul' _ _ := BlockGMAAdjoint.ext <| by ext p q; simp

@[simp, grind =]
theorem blockGMAAdjointCoeffMap_toMatrix {O S₁ S₂ G : Type*} [CommRing O] [CommRing S₁]
    [CommRing S₂] [Group G] {d₁ d₂ : Type*} [Fintype d₁]
    [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S₁} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S₁}
    {σ₁ : G →* Matrix.GeneralLinearGroup d₁ S₂} {σ₂ : G →* Matrix.GeneralLinearGroup d₂ S₂}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module O M₁] [AddCommGroup M₂] [Module O M₂]
    (f : M₁ →ₗ[O] M₂) (X : BlockGMAAdjoint ρ₁ ρ₂ M₁) :
    (blockGMAAdjointCoeffMap (ρ₁ := ρ₁) (ρ₂ := ρ₂) (σ₁ := σ₁) (σ₂ := σ₂) f X).toMatrix =
      X.toMatrix.map f :=
  rfl

private lemma blockGMAAdjointCoeffMap_smul_group {O S G : Type*} [CommRing O] [CommRing S]
    [Algebra O S] [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O}
    {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O} {σ₁ : G →* Matrix.GeneralLinearGroup d₁ S}
    {σ₂ : G →* Matrix.GeneralLinearGroup d₂ S} {M₁ M₂ : Type*} [AddCommGroup M₁] [Module S M₁]
    [Module O M₁] [IsScalarTower O S M₁] [AddCommGroup M₂] [Module O M₂]
    (hσ₁ : ∀ (g : G) (p q : d₁),
      (σ₁ g : Matrix d₁ d₁ S) p q = algebraMap O S ((ρ₁ g : Matrix d₁ d₁ O) p q))
    (hσ₂ : ∀ (g : G) (p q : d₂),
      (σ₂ g : Matrix d₂ d₂ S) p q = algebraMap O S ((ρ₂ g : Matrix d₂ d₂ O) p q))
    (f : M₁ →ₗ[O] M₂) (g : G) (X : BlockGMAAdjoint σ₁ σ₂ M₁) :
    blockGMAAdjointCoeffMap (ρ₁ := σ₁) (ρ₂ := σ₂) (σ₁ := ρ₁) (σ₂ := ρ₂) f (g • X) =
      g • blockGMAAdjointCoeffMap (ρ₁ := σ₁) (ρ₂ := σ₂) (σ₁ := ρ₁) (σ₂ := ρ₂) f X := by
  have hσ₂_inv : ∀ k q : d₂,
      (↑(σ₂ g)⁻¹ : Matrix d₂ d₂ S) k q = algebraMap O S ((↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ O) k q) := by
    intro k q; rw [show (↑(σ₂ g)⁻¹ : Matrix d₂ d₂ S) = (σ₂ g⁻¹ : Matrix d₂ d₂ S) by rw [map_inv],
      show (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ O) = (ρ₂ g⁻¹ : Matrix d₂ d₂ O) by rw [map_inv]]
    exact hσ₂ g⁻¹ k q
  apply BlockGMAAdjoint.ext; ext p q
  simp only [blockGMAAdjointCoeffMap_toMatrix, BlockGMAAdjoint.toMatrix_smul_group,
    Matrix.map_apply, matMulRight_apply, matMulLeft_apply, map_sum, hσ₁, hσ₂_inv, algebraMap_smul,
    map_smul]

private noncomputable def dvrMulUniformizerPow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    ResidueField O →ₗ[O] (O ⧸ maximalIdeal O ^ (n + 1)) :=
  let π := Ideal.Quotient.mk (maximalIdeal O ^ (n + 1))
  Submodule.liftQ (maximalIdeal O)
    { toFun := fun o ↦ ϖ ^ n • π o, map_add' := fun a b ↦ by rw [map_add, smul_add]
      map_smul' := fun r o ↦ by
        change ϖ ^ n • (π r * π o) = r • (ϖ ^ n • π o)
        rw [show π r * π o = r • π o from (Algebra.smul_def r (π o)).symm, smul_comm] }
    (fun o ho ↦ by
      rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (hϖ.maximalIdeal_eq ▸ ho)
      change π (ϖ ^ n) * π (ϖ * u) = 0
      rw [← map_mul, show ϖ ^ n * (ϖ * u) = ϖ ^ (n + 1) * u by rw [pow_succ']; ring,
        Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

private lemma dvrMulUniformizerPow_injective {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    Function.Injective (dvrMulUniformizerPow hϖ n) := by
  rw [injective_iff_map_eq_zero]; intro r hr
  obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective r
  change Ideal.Quotient.mk (maximalIdeal O ^ (n + 1)) (ϖ ^ n * o) = 0 at hr
  rw [Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hr
  obtain ⟨u, hu⟩ := hr; rw [pow_succ, mul_assoc] at hu
  exact (Irreducible.residue_eq_zero_iff_dvd hϖ o).mpr
    ⟨u, mul_left_cancel₀ (pow_ne_zero n hϖ.ne_zero) hu⟩

private lemma mem_range_dvrMulUniformizerPow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ)
    {q : O ⧸ maximalIdeal O ^ (n + 1)} (hq : ϖ • q = 0) :
    q ∈ LinearMap.range (dvrMulUniformizerPow hϖ n) := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (maximalIdeal O ^ (n + 1)) (ϖ * o) = 0 at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hq
  obtain ⟨u, hu⟩ := hq; rw [pow_succ', mul_assoc] at hu
  refine ⟨residue O u, ?_⟩
  change ϖ ^ n • Ideal.Quotient.mk (maximalIdeal O ^ (n + 1)) u = _
  rw [mul_left_cancel₀ hϖ.ne_zero hu]; rfl

/-- **DVR-Quotient Schur `H^0` Vanishing**: if `ρ₁_Q, ρ₂_Q` reduce mod `maximalIdeal O` to
non-isomorphic irreducible representations `ρbar₁, ρbar₂`, then
`H^0(G, BlockGMAAdjoint ρ₁_Q ρ₂_Q Q) = 0`. -/
theorem subsingleton_fixedPoints_blockGMAAdjoint_dvrQuotient {O G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Group G] {m : ℕ} (hm : 0 < m)
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {ρ₁_Q : G →* Matrix.GeneralLinearGroup d₁ (O ⧸ maximalIdeal O ^ m)}
    {ρ₂_Q : G →* Matrix.GeneralLinearGroup d₂ (O ⧸ maximalIdeal O ^ m)}
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O)}
    (hcompat₁ : ∀ (g : G) (p q : d₁) (o : O),
      (ρ₁_Q g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q =
        Ideal.Quotient.mk (maximalIdeal O ^ m) o →
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q = residue O o)
    (hcompat₂ : ∀ (g : G) (p q : d₂) (o : O),
      (ρ₂_Q g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q =
        Ideal.Quotient.mk (maximalIdeal O ^ m) o →
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q = residue O o)
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    Subsingleton (NumberTheory.fixedPointsSubmodule O G
      (BlockGMAAdjoint ρ₁_Q ρ₂_Q (O ⧸ maximalIdeal O ^ m))) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let Q := O ⧸ maximalIdeal O ^ (n + 1); let π : O →+* Q :=
    Ideal.Quotient.mk (maximalIdeal O ^ (n + 1))
  let mulϖn := dvrMulUniformizerPow hϖ n
  have hind : ∀ (t : ℕ) (W : BlockGMAAdjoint ρ₁_Q ρ₂_Q Q),
      W ∈ NumberTheory.fixedPointsSubmodule O G (BlockGMAAdjoint ρ₁_Q ρ₂_Q Q) →
      ϖ ^ t • W = 0 → W = 0 := by
    intro t; induction t with
    | zero => intro W _ hW; simpa using hW
    | succ t ih =>
      intro W hW hWt; apply ih W hW; let Y := ϖ ^ t • W
      have hY_fixed := (NumberTheory.fixedPointsSubmodule O G _).smul_mem (ϖ ^ t) hW
      have hY_kill : ϖ • Y = 0 := by
        change ϖ • (ϖ ^ t • W) = 0; rw [← mul_smul, ← pow_succ']; exact hWt
      choose r₀ hr₀ using fun p q ↦ mem_range_dvrMulUniformizerPow hϖ n
        (congrArg (fun M : Matrix d₁ d₂ Q ↦ M p q) (congrArg BlockGMAAdjoint.toMatrix hY_kill))
      let Ybar : BlockGMAAdjoint ρbar₁ ρbar₂ (ResidueField O) := ⟨Matrix.of r₀⟩
      have hlift : blockGMAAdjointCoeffMap (ρ₁ := ρbar₁) (ρ₂ := ρbar₂) (σ₁ := ρ₁_Q) (σ₂ := ρ₂_Q)
          mulϖn Ybar = Y := BlockGMAAdjoint.ext <| Matrix.ext hr₀
      have hYbar_fixed : Ybar ∈ NumberTheory.fixedPointsSubmodule (ResidueField O) G
          (BlockGMAAdjoint ρbar₁ ρbar₂ (ResidueField O)) := by
        rw [NumberTheory.mem_fixedPointsSubmodule_iff]; intro g
        apply BlockGMAAdjoint.ext; ext p q; apply dvrMulUniformizerPow_injective hϖ n
        have heq_mul : mulϖn ((g • Ybar).toMatrix p q) = (g • Y).toMatrix p q := by
          rw [← hlift]
          simp only [BlockGMAAdjoint.toMatrix_smul_group, matMulRight_apply, matMulLeft_apply,
            map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          let o₂ := (Ideal.Quotient.mk_surjective ((ρ₂_Q g⁻¹ : Matrix d₂ d₂ Q) k q)).choose
          have ho₂ : π o₂ = (ρ₂_Q g⁻¹ : Matrix d₂ d₂ Q) k q :=
            (Ideal.Quotient.mk_surjective _).choose_spec
          have h2 : (↑(ρbar₂ g)⁻¹ : Matrix d₂ d₂ (ResidueField O)) k q = residue O o₂ := by
            rw [show (↑(ρbar₂ g)⁻¹ : Matrix d₂ d₂ (ResidueField O)) =
              (ρbar₂ g⁻¹ : Matrix d₂ d₂ (ResidueField O)) by rw [map_inv]]
            exact hcompat₂ g⁻¹ k q o₂ ho₂.symm
          have hinv₂ : (↑(ρ₂_Q g)⁻¹ : Matrix d₂ d₂ Q) k q = π o₂ := by
            rw [show (↑(ρ₂_Q g)⁻¹ : Matrix d₂ d₂ Q) = (ρ₂_Q g⁻¹ : Matrix d₂ d₂ Q) by rw [map_inv]]
            exact ho₂.symm
          rw [h2, hinv₂, show ∀ z : ResidueField O, residue O o₂ • z = o₂ • z from fun z ↦
            (Algebra.smul_def o₂ z).symm, show ∀ z : Q, π o₂ • z = o₂ • z from fun z ↦
            (Algebra.smul_def o₂ z).symm, map_smul]
          congr 1; rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          let o₁ := (Ideal.Quotient.mk_surjective ((ρ₁_Q g : Matrix d₁ d₁ Q) p l)).choose
          have ho₁ : π o₁ = (ρ₁_Q g : Matrix d₁ d₁ Q) p l :=
            (Ideal.Quotient.mk_surjective _).choose_spec
          simp only [Ybar, Matrix.of_apply, blockGMAAdjointCoeffMap_toMatrix, Matrix.map_apply,
            hcompat₁ g p l o₁ ho₁.symm, ← ho₁]
          rw [show residue O o₁ • r₀ l k = o₁ • r₀ l k from (Algebra.smul_def o₁ _).symm,
            show π o₁ • mulϖn (r₀ l k) = o₁ • mulϖn (r₀ l k) from (Algebra.smul_def o₁ _).symm]
          exact map_smul mulϖn o₁ (r₀ l k)
        calc mulϖn ((g • Ybar).toMatrix p q) = (g • Y).toMatrix p q := heq_mul
          _ = Y.toMatrix p q := congrArg (fun M : Matrix d₁ d₂ Q ↦ M p q)
            (congrArg BlockGMAAdjoint.toMatrix (NumberTheory.mem_fixedPointsSubmodule_iff.mp
              hY_fixed g))
          _ = mulϖn (Ybar.toMatrix p q) := (hr₀ p q).symm
      have hbar0 : Ybar = 0 := (Submodule.mem_bot _).mp
        ((subsingleton_fixedPoints_blockGMAAdjoint_of_isEmpty_equiv (M := ResidueField O)
          hirr₁ hirr₂ hne) ▸ hYbar_fixed)
      change Y = 0; rw [← hlift, hbar0, map_zero]
  refine ⟨fun ⟨X, hX⟩ ⟨Y, hY⟩ ↦ Subtype.ext ?_⟩
  have hkill : ∀ Z : BlockGMAAdjoint ρ₁_Q ρ₂_Q Q, ϖ ^ (n + 1) • Z = 0 := fun Z ↦ by
    apply BlockGMAAdjoint.ext; ext p q
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (Z.toMatrix p q)
    change ϖ ^ (n + 1) • Z.toMatrix p q = 0; rw [← ho]; change π (ϖ ^ (n + 1) * o) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  exact (hind (n + 1) X hX (hkill X)).trans (hind (n + 1) Y hY (hkill Y)).symm

private lemma residue_eq_of_quotient_pow_mk_eq {O : Type*} [CommRing O] [IsLocalRing O]
    {m : ℕ} (hm : 0 < m) {a b : O}
    (h : Ideal.Quotient.mk (maximalIdeal O ^ m) a = Ideal.Quotient.mk (maximalIdeal O ^ m) b) :
    residue O a = residue O b :=
  (Ideal.Quotient.eq).mpr ((Ideal.pow_le_self hm.ne') (Ideal.Quotient.eq.mp h))

/-- **Divisible `K_O ⧸ O` Schur `H^0` Vanishing**: if `ρ₁, ρ₂` reduce mod `maximalIdeal O` to
non-isomorphic irreducible representations `ρbar₁, ρbar₂`, then
`H^0(G, BlockGMAAdjoint ρ₁ ρ₂ (K_O ⧸ O)) = 0`. -/
theorem subsingleton_fixedPoints_blockGMAAdjoint_divisibleQuotient {O K_O G : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O]
    [IsFractionRing O K_O] [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O}
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O)}
    (hcompat₁ : ∀ (g : G) (p q : d₁),
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q = residue O ((ρ₁ g : Matrix d₁ d₁ O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d₂),
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q = residue O ((ρ₂ g : Matrix d₂ d₂ O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    Subsingleton (NumberTheory.fixedPointsSubmodule O G
      (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let Mdiv := dvrDivisibleQuotient O K_O
  have hzero : ∀ X : BlockGMAAdjoint ρ₁ ρ₂ Mdiv,
      X ∈ NumberTheory.fixedPointsSubmodule O G (BlockGMAAdjoint ρ₁ ρ₂ Mdiv) → X = 0 := by
    intro X hX
    have hent : ∀ pq : d₁ × d₂, ∃ k : ℕ, ϖ ^ k • X.toMatrix pq.1 pq.2 = 0 := fun ⟨p, q⟩ ↦ by
      obtain ⟨z, hz⟩ := Submodule.mkQ_surjective (LinearMap.range (Algebra.linearMap O K_O))
        (X.toMatrix p q)
      obtain ⟨a, s, hs, hdiv⟩ := IsFractionRing.div_surjective O z
      obtain ⟨k, u, hus⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (mem_nonZeroDivisors_iff_ne_zero.mp hs) hϖ
      refine ⟨k, ?_⟩
      rw [← hz, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        LinearMap.mem_range]
      refine ⟨a * (↑u⁻¹ : O), ?_⟩
      have hne0 : algebraMap O K_O (ϖ ^ k) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective O K_O)).mpr (pow_ne_zero k hϖ.ne_zero)
      have hu0 : algebraMap O K_O (u : O) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective O K_O)).mpr u.ne_zero
      rw [Algebra.linearMap_apply, Algebra.smul_def, ← hdiv, hus, map_mul, map_mul,
        show (algebraMap O K_O ↑u⁻¹ : K_O) = (algebraMap O K_O (u : O))⁻¹ from
          map_units_inv (algebraMap O K_O) u]
      field_simp [hne0, hu0]
    choose k hk using hent
    let m : ℕ := Finset.univ.sup k + 1; have hm : 0 < m := Nat.succ_pos _
    let Q := O ⧸ maximalIdeal O ^ m; let f := dvrQuotientToDivisibleQuotient K_O hϖ m
    have hX_mem : ∀ p q, X.toMatrix p q ∈ LinearMap.range f := fun p q ↦ by
      rw [mem_range_dvrQuotientToDivisibleQuotient_iff]
      have hle : k (p, q) ≤ m := Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ (p, q)))
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hk (p, q), smul_zero]
    choose x₀ hx₀ using hX_mem
    let ρ₁_Q := dvrModRep m ρ₁; let ρ₂_Q := dvrModRep m ρ₂
    let X_Q : BlockGMAAdjoint ρ₁_Q ρ₂_Q Q := ⟨Matrix.of x₀⟩
    have hlift : blockGMAAdjointCoeffMap (ρ₁ := ρ₁_Q) (ρ₂ := ρ₂_Q) (σ₁ := ρ₁) (σ₂ := ρ₂)
        f X_Q = X := BlockGMAAdjoint.ext <| Matrix.ext hx₀
    have hX_Q_fixed : X_Q ∈ NumberTheory.fixedPointsSubmodule O G
        (BlockGMAAdjoint ρ₁_Q ρ₂_Q Q) := by
      rw [NumberTheory.mem_fixedPointsSubmodule_iff]; intro g
      apply BlockGMAAdjoint.ext; ext p q; apply dvrQuotientToDivisibleQuotient_injective K_O hϖ m
      have hfg := blockGMAAdjointCoeffMap_smul_group (ρ₁ := ρ₁) (ρ₂ := ρ₂) (σ₁ := ρ₁_Q)
        (σ₂ := ρ₂_Q) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) f g X_Q
      calc f ((g • X_Q).toMatrix p q) = (blockGMAAdjointCoeffMap (ρ₁ := ρ₁_Q) (ρ₂ := ρ₂_Q)
            (σ₁ := ρ₁) (σ₂ := ρ₂) f (g • X_Q)).toMatrix p q := rfl
        _ = (g • X).toMatrix p q := by rw [hfg, hlift]
        _ = X.toMatrix p q := congrArg (fun M : Matrix d₁ d₂ Mdiv ↦ M p q)
            (congrArg BlockGMAAdjoint.toMatrix (NumberTheory.mem_fixedPointsSubmodule_iff.mp hX g))
        _ = f (X_Q.toMatrix p q) := (hx₀ p q).symm
    have hsub := subsingleton_fixedPoints_blockGMAAdjoint_dvrQuotient (ρ₁_Q := ρ₁_Q) (ρ₂_Q := ρ₂_Q)
      hm
      (fun g p q o ho ↦ (hcompat₁ g p q).trans (residue_eq_of_quotient_pow_mk_eq hm (by
        simpa only [ρ₁_Q, dvrModRep, MonoidHom.comp_apply,
          Matrix.GeneralLinearGroup.map_apply] using ho)))
      (fun g p q o ho ↦ (hcompat₂ g p q).trans (residue_eq_of_quotient_pow_mk_eq hm (by
        simpa only [ρ₂_Q, dvrModRep, MonoidHom.comp_apply,
          Matrix.GeneralLinearGroup.map_apply] using ho)))
      hirr₁ hirr₂ hne
    have hX_Q0 : X_Q = 0 := congrArg Subtype.val
      (Subsingleton.elim (⟨X_Q, hX_Q_fixed⟩ : NumberTheory.fixedPointsSubmodule O G _) 0)
    rw [← hlift, hX_Q0, map_zero]
  exact ⟨fun ⟨X, hX⟩ ⟨Y, hY⟩ ↦ Subtype.ext ((hzero X hX).trans (hzero Y hY).symm)⟩

private noncomputable def firstCohomologyCoeffMap {O G M₁ M₂ : Type*} [Ring O] [Monoid G]
    [AddCommGroup M₁] [Module O M₁] [DistribMulAction G M₁] [SMulCommClass G O M₁]
    [AddCommGroup M₂] [Module O M₂] [DistribMulAction G M₂] [SMulCommClass G O M₂]
    (F : M₁ →ₗ[O] M₂) (hF : ∀ (g : G) (x : M₁), F (g • x) = g • F x) :
    NumberTheory.FirstCohomology G M₁ →ₗ[O] NumberTheory.FirstCohomology G M₂ :=
  let mapZ1 : NumberTheory.oneCocycleSubmodule O G M₁ →ₗ[O]
      NumberTheory.oneCocycleSubmodule O G M₂ :=
    { toFun := fun c ↦ ⟨fun g ↦ F (c.1 g), by
        rw [NumberTheory.mem_oneCocycleSubmodule_iff]; intro g h
        change F (c.1 (g * h)) = F (c.1 g) + g • F (c.1 h); rw [c.2 g h, map_add, hF]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ map_add F _ _
      map_smul' := fun r _ ↦ Subtype.ext <| funext fun _ ↦ map_smul F r _ }
  let mk₁ := NumberTheory.firstCohomologyLinearMk O G M₁
  let mk₂ := NumberTheory.firstCohomologyLinearMk O G M₂
  (Submodule.liftQ (LinearMap.ker mk₁) (mk₂.comp mapZ1) fun c hc ↦ by
    rw [NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
      Submodule.coe_subtype, NumberTheory.mem_oneCoboundarySubmodule_iff] at hc
    obtain ⟨m₀, hm₀⟩ := hc; rw [LinearMap.mem_ker, LinearMap.comp_apply]
    change NumberTheory.firstCohomologyMk G M₂ ⟨fun g ↦ F (c.1 g), _⟩ = 0
    rw [NumberTheory.firstCohomologyMk_eq_zero_iff_exists]; refine ⟨F m₀, fun g ↦ ?_⟩
    have hcg := congrFun hm₀ g; rw [NumberTheory.principalOneCoboundary_apply] at hcg
    change F (c.1 g) = g • F m₀ - F m₀; rw [← hcg, map_sub, hF]).comp
    (LinearMap.quotKerEquivOfSurjective mk₁
      NumberTheory.firstCohomologyLinearMk_surjective).symm.toLinearMap

private lemma firstCohomologyCoeffMap_apply {O G M₁ M₂ : Type*} [Ring O] [Monoid G]
    [AddCommGroup M₁] [Module O M₁] [DistribMulAction G M₁] [SMulCommClass G O M₁]
    [AddCommGroup M₂] [Module O M₂] [DistribMulAction G M₂] [SMulCommClass G O M₂]
    (F : M₁ →ₗ[O] M₂) (hF : ∀ (g : G) (x : M₁), F (g • x) = g • F x)
    (c : NumberTheory.oneCocycleAddSubgroup G M₁) :
    firstCohomologyCoeffMap F hF (NumberTheory.firstCohomologyMk G _ c) =
      NumberTheory.firstCohomologyMk G _
        ⟨fun g ↦ F (c.1 g), by
          intro g h; change F (c.1 (g * h)) = F (c.1 g) + g • F (c.1 h)
          rw [c.2 g h, map_add, hF]⟩ := by
  dsimp only [firstCohomologyCoeffMap]
  have hmk : NumberTheory.firstCohomologyMk G _ c =
      NumberTheory.firstCohomologyLinearMk O G _ ⟨c.1, c.2⟩ := rfl
  have heq : (NumberTheory.firstCohomologyLinearMk O G M₁).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective (Submodule.Quotient.mk ⟨c.1, c.2⟩) =
      NumberTheory.firstCohomologyLinearMk O G _ ⟨c.1, c.2⟩ :=
    LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _
  rw [hmk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← heq, LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply]
  rfl

section FirstCohomologyQuotient
variable {O : Type*} (K_O : Type*) {G : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O] [Group G]
  {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
  {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ)

/-- Canonical `O`-linear map `H^1(G, Ad(O/ϖ^m)) →ₗ[O] H^1(G, Ad(K_O/O))`. -/
noncomputable def firstCohomologyQuotientToDivisible :
    NumberTheory.FirstCohomology G
      (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m)) →ₗ[O]
    NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)) :=
  firstCohomologyCoeffMap
    (blockGMAAdjointCoeffMap (dvrQuotientToDivisibleQuotient K_O hϖ m))
    (blockGMAAdjointCoeffMap_smul_group (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (dvrQuotientToDivisibleQuotient K_O hϖ m))

@[simp, grind =]
theorem firstCohomologyQuotientToDivisible_apply
    (c : NumberTheory.oneCocycleAddSubgroup G
      (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m))) :
    firstCohomologyQuotientToDivisible K_O ρ₁ ρ₂ hϖ m (NumberTheory.firstCohomologyMk G _ c) =
      NumberTheory.firstCohomologyMk G _
        ⟨fun g ↦ blockGMAAdjointCoeffMap (dvrQuotientToDivisibleQuotient K_O hϖ m) (c.1 g), by
          intro g h; change blockGMAAdjointCoeffMap _ (c.1 (g * h)) =
            blockGMAAdjointCoeffMap _ (c.1 g) + g • blockGMAAdjointCoeffMap _ (c.1 h)
          rw [c.2 g h, map_add,
            blockGMAAdjointCoeffMap_smul_group (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]⟩ := by
  rw [firstCohomologyQuotientToDivisible]
  exact firstCohomologyCoeffMap_apply _ _ c

/-- **Injectivity of `firstCohomologyQuotientToDivisible`**: whenever `H^0(G, BlockGMAAdjoint ρ₁ ρ₂
(K_O ⧸ O)) = 0`, `H^1(G, Ad(O/ϖ^m)) → H^1(G, Ad(K_O/O))` is injective. -/
theorem firstCohomologyQuotientToDivisible_injective
    (hH0 : Subsingleton (NumberTheory.fixedPointsSubmodule O G
      (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) :
    Function.Injective (firstCohomologyQuotientToDivisible K_O ρ₁ ρ₂ hϖ m) := by
  rw [injective_iff_map_eq_zero]; intro ξ hξ
  obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyMk_surjective (G := G) (M := _) ξ
  rw [firstCohomologyQuotientToDivisible_apply,
    NumberTheory.firstCohomologyMk_eq_zero_iff_exists] at hξ
  obtain ⟨Y, hY⟩ := hξ
  let F := blockGMAAdjointCoeffMap (ρ₁ := dvrModRep m ρ₁) (ρ₂ := dvrModRep m ρ₂)
    (σ₁ := ρ₁) (σ₂ := ρ₂) (dvrQuotientToDivisibleQuotient K_O hϖ m)
  have hY_tor : ϖ ^ m • Y ∈ NumberTheory.fixedPointsSubmodule O G _ := by
    rw [NumberTheory.mem_fixedPointsSubmodule_iff]; intro g
    have hcg0 : ϖ ^ m • c.1 g = 0 := by
      apply BlockGMAAdjoint.ext; ext p q
      obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective ((c.1 g).toMatrix p q)
      change ϖ ^ m • (c.1 g).toMatrix p q = 0; rw [← ho]
      change Ideal.Quotient.mk (maximalIdeal O ^ m) (ϖ ^ m * o) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    have hFg0 : ϖ ^ m • (F (c.1 g)) = 0 := by rw [← map_smul, hcg0, map_zero]
    have hFsub := congrArg (fun Z ↦ ϖ ^ m • Z) (hY g)
    change ϖ ^ m • F (c.1 g) = ϖ ^ m • (g • Y - Y) at hFsub
    rw [hFg0, smul_sub, ← smul_comm g (ϖ ^ m) Y] at hFsub
    exact sub_eq_zero.mp hFsub.symm
  have hY0 : ϖ ^ m • Y = 0 := congrArg Subtype.val
    (Subsingleton.elim (⟨ϖ ^ m • Y, hY_tor⟩ : NumberTheory.fixedPointsSubmodule O G _) 0)
  choose y₀ hy₀ using fun p q ↦ (mem_range_dvrQuotientToDivisibleQuotient_iff K_O hϖ m).mpr
    (congrArg (fun M : Matrix d₁ d₂ _ ↦ M p q) (congrArg BlockGMAAdjoint.toMatrix hY0))
  let Y₀ : BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m) :=
    ⟨Matrix.of y₀⟩
  have hFY₀ : F Y₀ = Y := BlockGMAAdjoint.ext <| Matrix.ext hy₀
  rw [NumberTheory.firstCohomologyMk_eq_zero_iff_exists]; refine ⟨Y₀, fun g ↦ ?_⟩
  apply BlockGMAAdjoint.ext; ext p q; apply dvrQuotientToDivisibleQuotient_injective K_O hϖ m
  have hYg : F (c.1 g) = g • Y - Y := hY g
  change (F (c.1 g)).toMatrix p q = (F (g • Y₀ - Y₀)).toMatrix p q
  rw [hYg, map_sub, blockGMAAdjointCoeffMap_smul_group (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl), hFY₀]

end FirstCohomologyQuotient

private noncomputable def blockGMAAdjointQuotientActionHom {O : Type*} (K_O : Type*) {G : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O]
    [IsFractionRing O K_O] [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
    {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ) :
    BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m) →+[G]
      BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O) where
  toFun := blockGMAAdjointCoeffMap (dvrQuotientToDivisibleQuotient K_O hϖ m)
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := blockGMAAdjointCoeffMap_smul_group (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (dvrQuotientToDivisibleQuotient K_O hϖ m)

section ContH1Quotient
variable {O : Type*} (K_O : Type*) {G : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O] [Group G]
  [TopologicalSpace G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
  {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ)
  [TopologicalSpace (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
    (O ⧸ maximalIdeal O ^ m))]
  [DiscreteTopology (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
    (O ⧸ maximalIdeal O ^ m))]
  [ContinuousSMul G (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
    (O ⧸ maximalIdeal O ^ m))]
  [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
  [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
  [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]

/-- Profinite `TauCeti.ContCohomology.H1` version of `firstCohomologyQuotientToDivisible`. -/
noncomputable def contH1QuotientToDivisible :
    TauCeti.ContCohomology.H1 G
      (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m)) →+
    TauCeti.ContCohomology.H1 G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)) :=
  TauCeti.ContCohomology.explicitCoeff1 G _ (blockGMAAdjointQuotientActionHom K_O ρ₁ ρ₂ hϖ m)
    continuous_of_discreteTopology

@[simp, grind =]
theorem contH1QuotientToDivisible_mk
    (c : TauCeti.ContCohomology.Z1 G
      (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m))) :
    contH1QuotientToDivisible K_O ρ₁ ρ₂ hϖ m (c : TauCeti.ContCohomology.H1 G _) =
      ((⟨fun g ↦ blockGMAAdjointCoeffMap (dvrQuotientToDivisibleQuotient K_O hϖ m) (c.1 g),
        TauCeti.ContCohomology.mem_Z1_iff.mpr
          ⟨continuous_of_discreteTopology.comp (TauCeti.ContCohomology.mem_Z1_iff.mp c.2).1,
            NumberTheory.isOneCocycle_iff_isCocycle₁.mp fun g h ↦ by
              have h1 := NumberTheory.isOneCocycle_iff_isCocycle₁.mpr
                (TauCeti.ContCohomology.mem_Z1_iff.mp c.2).2 g h
              change blockGMAAdjointCoeffMap (dvrQuotientToDivisibleQuotient K_O hϖ m)
                  (c.1 (g * h)) =
                blockGMAAdjointCoeffMap (dvrQuotientToDivisibleQuotient K_O hϖ m) (c.1 g) +
                  g • blockGMAAdjointCoeffMap (dvrQuotientToDivisibleQuotient K_O hϖ m) (c.1 h)
              rw [h1, map_add]
              exact congrArg
                (blockGMAAdjointCoeffMap (dvrQuotientToDivisibleQuotient K_O hϖ m) (c.1 g) + ·)
                ((blockGMAAdjointQuotientActionHom K_O ρ₁ ρ₂ hϖ m).map_smul g (c.1 h))⟩⟩ :
        TauCeti.ContCohomology.Z1 G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))) :
        TauCeti.ContCohomology.H1 G _) := by
  rw [contH1QuotientToDivisible, TauCeti.ContCohomology.explicitCoeff1_mk]
  congr 1; apply Subtype.ext; funext g
  exact TauCeti.ContCohomology.cocyclesMap1_apply G _ G _ (ContinuousMonoidHom.id G) _ _ _ c g

/-- Injectivity of `contH1QuotientToDivisible` whenever `H^0(G, Ad(K_O ⧸ O)) = 0`. -/
theorem contH1QuotientToDivisible_injective
    (hH0 : Subsingleton (NumberTheory.fixedPointsSubmodule O G
      (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) :
    Function.Injective (contH1QuotientToDivisible K_O ρ₁ ρ₂ hϖ m) := by
  rw [injective_iff_map_eq_zero]; intro ξ hξ
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ ξ
  have hξ' : TauCeti.ContCohomology.explicitCoeff1 G _
      (blockGMAAdjointQuotientActionHom K_O ρ₁ ρ₂ hϖ m) continuous_of_discreteTopology
      (c : TauCeti.ContCohomology.H1 G _) = 0 := hξ
  rw [TauCeti.ContCohomology.explicitCoeff1_mk,
    TauCeti.ContCohomology.H1pi_eq_zero_iff, TauCeti.ContCohomology.mem_B1_iff] at hξ'
  obtain ⟨Y, hY⟩ := hξ'
  let c₀ : NumberTheory.oneCocycleAddSubgroup G
      (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m)) :=
    ⟨c.1, NumberTheory.isOneCocycle_iff_isCocycle₁.mpr (TauCeti.ContCohomology.mem_Z1_iff.mp c.2).2⟩
  have hfc0 : firstCohomologyQuotientToDivisible K_O ρ₁ ρ₂ hϖ m
      (NumberTheory.firstCohomologyMk G _ c₀) = 0 := by
    rw [firstCohomologyQuotientToDivisible_apply, NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨Y, fun g ↦ ?_⟩
    have hYg := hY g; erw [TauCeti.ContCohomology.cocyclesMap1_apply] at hYg; exact hYg.symm
  have hc0 : NumberTheory.firstCohomologyMk G _ c₀ = 0 :=
    firstCohomologyQuotientToDivisible_injective K_O ρ₁ ρ₂ hϖ m hH0 (hfc0.trans (map_zero _).symm)
  rw [NumberTheory.firstCohomologyMk_eq_zero_iff_exists] at hc0
  obtain ⟨Y₀, hY₀⟩ := hc0
  exact TauCeti.ContCohomology.H1pi_eq_zero_iff.mpr
    (TauCeti.ContCohomology.mem_B1_iff.mpr ⟨Y₀, fun g ↦ (hY₀ g).symm⟩)

end ContH1Quotient

section ContinuousCohomologyQuotient
variable {O : Type u} (K_O : Type u) {G d₁ d₂ : Type u} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
  [DecidableEq d₂] (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O)
  (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O) {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ)
  [TopologicalSpace (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
    (O ⧸ maximalIdeal O ^ m))]
  [DiscreteTopology (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
    (O ⧸ maximalIdeal O ^ m))]
  [ContinuousSMul G (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂)
    (O ⧸ maximalIdeal O ^ m))]
  [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
  [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]
  [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))]

/-- `continuousCohomology 1` map from mod-`ϖ^m` adjoint coefficients to `K_O ⧸ O` coefficients. -/
noncomputable def continuousCohomologyQuotientToDivisible :
    continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
      (BlockGMAAdjoint (dvrModRep m ρ₁) (dvrModRep m ρ₂) (O ⧸ maximalIdeal O ^ m))) →+
    continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
      (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O))) :=
  (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).toAddMonoidHom.comp
    ((contH1QuotientToDivisible K_O ρ₁ ρ₂ hϖ m).comp
      (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).symm.toAddMonoidHom)

/-- Injectivity of `continuousCohomologyQuotientToDivisible` whenever `H^0(G, Ad(K_O ⧸ O)) = 0`. -/
theorem continuousCohomologyQuotientToDivisible_injective
    (hH0 : Subsingleton (NumberTheory.fixedPointsSubmodule O G
      (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)))) :
    Function.Injective (continuousCohomologyQuotientToDivisible K_O ρ₁ ρ₂ hϖ m) :=
  (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).injective.comp
    ((contH1QuotientToDivisible_injective K_O ρ₁ ρ₂ hϖ m hH0).comp
      (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G _).symm.injective)

end ContinuousCohomologyQuotient

end DivisibleQuotientCohomology

/-! ### 2. Representation transport and composite `(Q ⊗[T] B) ↪ H¹(G, Ad(K_O ⧸ O))` embeddings -/

section DivisibleBridge

/-- `R`-linear congruence on `BlockGMAAdjoint` exchanging matrix representations on the same
dimensions and base ring. -/
@[expose]
noncomputable def blockGMAAdjointCongrOfEq {R S G : Type*} [CommRing R] [CommRing S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {ρ₁ ρ₁' : G →* Matrix.GeneralLinearGroup d₁ S}
    {ρ₂ ρ₂' : G →* Matrix.GeneralLinearGroup d₂ S}
    (M : Type*) [AddCommGroup M] [Module R M] :
    BlockGMAAdjoint ρ₁ ρ₂ M ≃ₗ[R] BlockGMAAdjoint ρ₁' ρ₂' M where
  toFun X := ⟨X.toMatrix⟩
  invFun X := ⟨X.toMatrix⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma blockGMAAdjointCongrOfEq_smul_group {R S G : Type*} [CommRing R] [CommRing S]
    [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] {ρ₁ ρ₁' : G →* Matrix.GeneralLinearGroup d₁ S}
    {ρ₂ ρ₂' : G →* Matrix.GeneralLinearGroup d₂ S}
    (h₁ : ∀ (g : G) (p q : d₁), (ρ₁ g : Matrix d₁ d₁ S) p q = (ρ₁' g : Matrix d₁ d₁ S) p q)
    (h₂ : ∀ (g : G) (p q : d₂), (ρ₂ g : Matrix d₂ d₂ S) p q = (ρ₂' g : Matrix d₂ d₂ S) p q)
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] (g : G) (X : BlockGMAAdjoint ρ₁ ρ₂ M) :
    blockGMAAdjointCongrOfEq (R := R) (ρ₁' := ρ₁') (ρ₂' := ρ₂') M (g • X) =
      g • blockGMAAdjointCongrOfEq (R := R) (ρ₁' := ρ₁') (ρ₂' := ρ₂') M X := by
  have hρ₁_eq : ρ₁ g = ρ₁' g := Units.ext <| Matrix.ext fun p q ↦ h₁ g p q
  have hρ₂_eq : ρ₂ g = ρ₂' g := Units.ext <| Matrix.ext fun p q ↦ h₂ g p q
  apply BlockGMAAdjoint.ext; ext p q
  change (g • X).toMatrix p q =
    (g • (blockGMAAdjointCongrOfEq (R := R) (ρ₁' := ρ₁') (ρ₂' := ρ₂') M X)).toMatrix p q
  rw [BlockGMAAdjoint.toMatrix_smul_group, BlockGMAAdjoint.toMatrix_smul_group, hρ₁_eq, hρ₂_eq]
  rfl

/-- `R`-linear isomorphism on `FirstCohomology` induced by pointwise-equal matrix
representations. -/
noncomputable def firstCohomologyBlockAdjointCongrOfEq {R S G : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] {ρ₁ ρ₁' : G →* Matrix.GeneralLinearGroup d₁ S}
    {ρ₂ ρ₂' : G →* Matrix.GeneralLinearGroup d₂ S}
    (h₁ : ∀ (g : G) (p q : d₁), (ρ₁ g : Matrix d₁ d₁ S) p q = (ρ₁' g : Matrix d₁ d₁ S) p q)
    (h₂ : ∀ (g : G) (p q : d₂), (ρ₂ g : Matrix d₂ d₂ S) p q = (ρ₂' g : Matrix d₂ d₂ S) p q)
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] :
    NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ M) ≃ₗ[R]
      NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁' ρ₂' M) :=
  let e := blockGMAAdjointCongrOfEq (R := R) (ρ₁' := ρ₁') (ρ₂' := ρ₂') M
  let h₁' : ∀ g p q, (ρ₁' g : Matrix d₁ d₁ S) p q = (ρ₁ g : Matrix d₁ d₁ S) p q :=
    fun g p q ↦ (h₁ g p q).symm
  let h₂' : ∀ g p q, (ρ₂' g : Matrix d₂ d₂ S) p q = (ρ₂ g : Matrix d₂ d₂ S) p q :=
    fun g p q ↦ (h₂ g p q).symm
  let he : ∀ (g : G) (x : BlockGMAAdjoint ρ₁ ρ₂ M), e (g • x) = g • e x :=
    blockGMAAdjointCongrOfEq_smul_group (R := R) h₁ h₂ M
  let he_symm : ∀ (g : G) (x : BlockGMAAdjoint ρ₁' ρ₂' M), e.symm (g • x) = g • e.symm x :=
    fun g x ↦ blockGMAAdjointCongrOfEq_smul_group (R := R) h₁' h₂' M g x
  LinearEquiv.ofLinearMap
    (firstCohomologyCoeffMap e.toLinearMap he)
    (firstCohomologyCoeffMap e.symm.toLinearMap he_symm)
    (LinearMap.ext fun ξ ↦ by
      obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyMk_surjective (G := G) (M := _) ξ
      rw [LinearMap.comp_apply, firstCohomologyCoeffMap_apply, firstCohomologyCoeffMap_apply,
        LinearMap.id_apply]
      congr 1)
    (LinearMap.ext fun ξ ↦ by
      obtain ⟨c, rfl⟩ := NumberTheory.firstCohomologyMk_surjective (G := G) (M := _) ξ
      rw [LinearMap.comp_apply, firstCohomologyCoeffMap_apply, firstCohomologyCoeffMap_apply,
        LinearMap.id_apply]
      congr 1)

/-- **Two-Block GMA Quotient-Dual Embedding into Divisible Adjoint Cohomology**:
combines DVR-quotient self-duality `Q ⊗[T] B ≃ₗ Hom_Q(Q ⊗[T] B, Q)`, Hom–tensor adjunction
`Hom_Q(Q ⊗[T] B, Q) ≃ₗ Hom_T(B, Q)`, Burnside–Nakayama `gmaCocycleClass` injectivity,
and DVR-to-divisible `H^1` injectivity into an injective `O`-linear embedding
`Q ⊗[T] B ↪ H^1(G, Ad(ρ₁, ρ₂; K_O ⧸ O))` landing in `ϖ^m`-torsion. -/
theorem blockGMAQuotientDualEmbedding {O K_O T K G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule T K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap T K)}
    [Module.Finite T B] {I : Ideal T} (hI : reducibilityIdeal B C ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Group G] (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (blockGMA d₁ d₂ B C hBC) G
      ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ O) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d₁),
      π (blockGMADiagLeftMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d₂),
      π (blockGMADiagRightMod hinj hI (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d₁),
      (ρbar₁ g : Matrix d₁ d₁ (ResidueField O)) p q = residue O ((ρ₁ g : Matrix d₁ d₁ O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d₂),
      (ρbar₂ g : Matrix d₂ d₂ (ResidueField O)) p q = residue O ((ρ₂ g : Matrix d₂ d₂ O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    let _ : Algebra T (O ⧸ maximalIdeal O ^ m) :=
      (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
    ∃ f : ((O ⧸ maximalIdeal O ^ m) ⊗[T] B) →ₗ[O]
        NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)),
      Function.Injective f ∧ ∀ x, (ϖ ^ m) • f x = 0 := by
  let Q := O ⧸ maximalIdeal O ^ m
  let _ : Algebra T Q := (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
  have hcomp : ∀ o : O, algebraMap T Q (algebraMap O T o) = algebraMap O Q o := fun o ↦ by
    change π (Ideal.Quotient.mk I (algebraMap O T o)) = _
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply O T (T ⧸ I),
      π.commutes]
  have hIQ : ∀ r ∈ I, algebraMap T Q r = 0 := fun r hr ↦ by
    change π (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  obtain ⟨eDual⟩ := dvrQuotient_linearEquiv_dual_of_finite (O := O) (N := Q ⊗[T] B) m
  let eDualO : (Q ⊗[T] B) ≃ₗ[O] ((Q ⊗[T] B) →ₗ[Q] Q) := eDual.restrictScalars O
  let eAdjO : ((Q ⊗[T] B) →ₗ[Q] Q) ≃ₗ[O] (B →ₗ[T] Q) :=
    (homAlgebraQuotientEquivDualTensor (T := T) (Q := Q) (B := B)).symm.restrictScalars O
  let cocClassT := gmaCocycleClass Q hinj hI hIQ ρ
  let cocO : (B →ₗ[T] Q) →ₗ[O] NumberTheory.FirstCohomology G
      (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
        (blockGMADiagRightRep hinj hI hIQ ρ) Q) :=
    { toFun := cocClassT
      map_add' := cocClassT.map_add
      map_smul' := fun o φ ↦ by
        change cocClassT (o • φ) = o • cocClassT φ
        have hsm : o • φ = (algebraMap O T o) • φ := LinearMap.ext fun b ↦ by
          change o • φ b = (algebraMap T Q (algebraMap O T o)) * φ b
          rw [hcomp o, ← Algebra.smul_def]
        rw [hsm, cocClassT.map_smul]
        obtain ⟨c, hc⟩ := NumberTheory.firstCohomologyMk_surjective (G := G) (M := _)
          (cocClassT φ)
        rw [← hc]
        have hL : (algebraMap O T o) • NumberTheory.firstCohomologyMk G _ c =
            NumberTheory.firstCohomologyLinearMk T G _ ((algebraMap O T o) • ⟨c.1, c.2⟩) :=
          ((NumberTheory.firstCohomologyLinearMk T G _).map_smul (algebraMap O T o)
            ⟨c.1, c.2⟩).symm
        have hR : o • NumberTheory.firstCohomologyMk G _ c =
            NumberTheory.firstCohomologyLinearMk O G _ (o • ⟨c.1, c.2⟩) :=
          ((NumberTheory.firstCohomologyLinearMk O G _).map_smul o ⟨c.1, c.2⟩).symm
        rw [hL, hR]
        change NumberTheory.firstCohomologyMk G _ ⟨fun g ↦ (algebraMap O T o) • c.1 g, _⟩ =
          NumberTheory.firstCohomologyMk G _ ⟨fun g ↦ o • c.1 g, _⟩
        congr 1; apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext; ext p q
        change (algebraMap T Q (algebraMap O T o)) * (c.1 g).toMatrix p q =
          o • (c.1 g).toMatrix p q
        rw [hcomp o, ← Algebra.smul_def] }
  have hcoc_inj : Function.Injective cocO :=
    gmaCocycleClass_injective (M := Q) hinj hI hIQ ρ hsurj
  have hEq₁ : ∀ (g : G) (p q : d₁),
      (blockGMADiagLeftRep hinj hI hIQ ρ g : Matrix d₁ d₁ Q) p q =
        (dvrModRep m ρ₁ g : Matrix d₁ d₁ Q) p q := fun g p q ↦ by
    rw [coe_blockGMADiagLeftRep]
    change π (Ideal.Quotient.mk I (blockGMADiagLeft (ρ g).1 p q)) = _
    rw [← blockGMADiagLeftMod_apply hinj hI]
    exact hdiag₁ g p q
  have hEq₂ : ∀ (g : G) (p q : d₂),
      (blockGMADiagRightRep hinj hI hIQ ρ g : Matrix d₂ d₂ Q) p q =
        (dvrModRep m ρ₂ g : Matrix d₂ d₂ Q) p q := fun g p q ↦ by
    rw [coe_blockGMADiagRightRep]
    change π (Ideal.Quotient.mk I (blockGMADiagRight (ρ g).1 p q)) = _
    rw [← blockGMADiagRightMod_apply hinj hI]
    exact hdiag₂ g p q
  let eCongr := firstCohomologyBlockAdjointCongrOfEq (R := O) hEq₁ hEq₂ Q
  have hH0 := subsingleton_fixedPoints_blockGMAAdjoint_divisibleQuotient (K_O := K_O)
    hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  let divMap := firstCohomologyQuotientToDivisible K_O ρ₁ ρ₂ hϖ m
  have hdiv_inj := firstCohomologyQuotientToDivisible_injective K_O ρ₁ ρ₂ hϖ m hH0
  let f : (Q ⊗[T] B) →ₗ[O]
      NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)) :=
    divMap.comp (eCongr.toLinearMap.comp (cocO.comp (eAdjO.toLinearMap.comp eDualO.toLinearMap)))
  refine ⟨f, hdiv_inj.comp (eCongr.injective.comp (hcoc_inj.comp
    (eAdjO.injective.comp eDualO.injective))), fun x ↦ ?_⟩
  rw [← map_smul]
  have hx0 : (ϖ ^ m) • x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul q b =>
      rw [TensorProduct.smul_tmul']
      obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hq0 : (ϖ ^ m) • Ideal.Quotient.mk (maximalIdeal O ^ m) o = 0 := by
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      rw [hq0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  rw [hx0, map_zero]

/-- **Multi-Block GMA Quotient-Dual Embedding into Divisible Adjoint Cohomology**:
embeds `Q ⊗[T] (Aij i j ⧸ J_{i,j})` injectively into `H^1(G, Ad(ρ₁, ρ₂; K_O ⧸ O))`
inside `ϖ^m`-torsion. -/
theorem multiBlockGMAQuotientDualEmbedding {O K_O T K G : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    [CommRing T] [Algebra O T] [CommRing K] [Algebra T K]
    (hinj : Function.Injective (algebraMap T K))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    {Aij : ι → ι → Submodule T K}
    {hdiag : ∀ k, Aij k k = LinearMap.range (Algebra.linearMap T K)}
    {hmul : ∀ a b c, Aij a b * Aij b c ≤ Aij a c}
    {i j : ι} (hij : i ≠ j) [Nonempty (d i)] [Nonempty (d j)]
    [Module.Finite T (Aij i j ⧸ compositeSubmodule Aij i j)]
    {I : Ideal T} (hIi : blockReducibilityIdeal Aij i ≤ I)
    (hIj : blockReducibilityIdeal Aij j ≤ I)
    (π : (T ⧸ I) →ₐ[O] (O ⧸ maximalIdeal O ^ m))
    [Group G] (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (hsurj : Function.Surjective (MonoidAlgebra.lift T (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)))
    (ρ₁ : G →* Matrix.GeneralLinearGroup (d i) O)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (d j) O)
    {ρbar₁ : G →* Matrix.GeneralLinearGroup (d i) (ResidueField O)}
    {ρbar₂ : G →* Matrix.GeneralLinearGroup (d j) (ResidueField O)}
    (hdiag₁ : ∀ (g : G) (p q : d i),
      π (multiBlockGMADiagMod hinj i hIi (ρ g).1 p q) =
        (dvrModRep m ρ₁ g : Matrix (d i) (d i) (O ⧸ maximalIdeal O ^ m)) p q)
    (hdiag₂ : ∀ (g : G) (p q : d j),
      π (multiBlockGMADiagMod hinj j hIj (ρ g).1 p q) =
        (dvrModRep m ρ₂ g : Matrix (d j) (d j) (O ⧸ maximalIdeal O ^ m)) p q)
    (hcompat₁ : ∀ (g : G) (p q : d i),
      (ρbar₁ g : Matrix (d i) (d i) (ResidueField O)) p q =
        residue O ((ρ₁ g : Matrix (d i) (d i) O) p q))
    (hcompat₂ : ∀ (g : G) (p q : d j),
      (ρbar₂ g : Matrix (d j) (d j) (ResidueField O)) p q =
        residue O ((ρ₂ g : Matrix (d j) (d j) O) p q))
    (hirr₁ : (ofMatrixGL ρbar₁).IsIrreducible)
    (hirr₂ : (ofMatrixGL ρbar₂).IsIrreducible)
    (hne : IsEmpty ((ofMatrixGL ρbar₂).Equiv (ofMatrixGL ρbar₁))) :
    let _ : Algebra T (O ⧸ maximalIdeal O ^ m) :=
      (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
    ∃ f : ((O ⧸ maximalIdeal O ^ m) ⊗[T] (Aij i j ⧸ compositeSubmodule Aij i j)) →ₗ[O]
        NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)),
      Function.Injective f ∧ ∀ x, (ϖ ^ m) • f x = 0 := by
  let Q := O ⧸ maximalIdeal O ^ m
  let _ : Algebra T Q := (π.toRingHom.comp (Ideal.Quotient.mk I)).toAlgebra
  have hcomp : ∀ o : O, algebraMap T Q (algebraMap O T o) = algebraMap O Q o := fun o ↦ by
    change π (Ideal.Quotient.mk I (algebraMap O T o)) = _
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply O T (T ⧸ I),
      π.commutes]
  have hIQ : ∀ r ∈ I, algebraMap T Q r = 0 := fun r hr ↦ by
    change π (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  let Bbar := Aij i j ⧸ compositeSubmodule Aij i j
  obtain ⟨eDual⟩ := dvrQuotient_linearEquiv_dual_of_finite (O := O) (N := Q ⊗[T] Bbar) m
  let eDualO : (Q ⊗[T] Bbar) ≃ₗ[O] ((Q ⊗[T] Bbar) →ₗ[Q] Q) := eDual.restrictScalars O
  let eAdjO : ((Q ⊗[T] Bbar) →ₗ[Q] Q) ≃ₗ[O] (Bbar →ₗ[T] Q) :=
    (homAlgebraQuotientEquivDualTensor (T := T) (Q := Q) (B := Bbar)).symm.restrictScalars O
  let cocClassT := multiBlockGMACocycleClass Q hinj hij hIi hIj hIQ ρ
  let cocO : (Bbar →ₗ[T] Q) →ₗ[O] NumberTheory.FirstCohomology G
      (BlockGMAAdjoint (multiBlockGMADiagRep hinj i hIi hIQ ρ)
        (multiBlockGMADiagRep hinj j hIj hIQ ρ) Q) :=
    { toFun := cocClassT
      map_add' := cocClassT.map_add
      map_smul' := fun o φ ↦ by
        change cocClassT (o • φ) = o • cocClassT φ
        have hsm : o • φ = (algebraMap O T o) • φ := LinearMap.ext fun b ↦ by
          change o • φ b = (algebraMap T Q (algebraMap O T o)) * φ b
          rw [hcomp o, ← Algebra.smul_def]
        rw [hsm, cocClassT.map_smul]
        obtain ⟨c, hc⟩ := NumberTheory.firstCohomologyMk_surjective (G := G) (M := _)
          (cocClassT φ)
        rw [← hc]
        have hL : (algebraMap O T o) • NumberTheory.firstCohomologyMk G _ c =
            NumberTheory.firstCohomologyLinearMk T G _ ((algebraMap O T o) • ⟨c.1, c.2⟩) :=
          ((NumberTheory.firstCohomologyLinearMk T G _).map_smul (algebraMap O T o)
            ⟨c.1, c.2⟩).symm
        have hR : o • NumberTheory.firstCohomologyMk G _ c =
            NumberTheory.firstCohomologyLinearMk O G _ (o • ⟨c.1, c.2⟩) :=
          ((NumberTheory.firstCohomologyLinearMk O G _).map_smul o ⟨c.1, c.2⟩).symm
        rw [hL, hR]
        change NumberTheory.firstCohomologyMk G _ ⟨fun g ↦ (algebraMap O T o) • c.1 g, _⟩ =
          NumberTheory.firstCohomologyMk G _ ⟨fun g ↦ o • c.1 g, _⟩
        congr 1; apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext; ext p q
        change (algebraMap T Q (algebraMap O T o)) * (c.1 g).toMatrix p q =
          o • (c.1 g).toMatrix p q
        rw [hcomp o, ← Algebra.smul_def] }
  have hcoc_inj : Function.Injective cocO :=
    multiBlockGMACocycleClass_injective (M := Q) hinj hij hIi hIj hIQ ρ hsurj
  have hEq₁ : ∀ (g : G) (p q : d i),
      (multiBlockGMADiagRep hinj i hIi hIQ ρ g : Matrix (d i) (d i) Q) p q =
        (dvrModRep m ρ₁ g : Matrix (d i) (d i) Q) p q := fun g p q ↦ by
    rw [coe_multiBlockGMADiagRep]
    change π (Ideal.Quotient.mk I (multiBlockGMADiag (ρ g).1 i p q)) = _
    rw [← multiBlockGMADiagMod_apply hinj i hIi]
    exact hdiag₁ g p q
  have hEq₂ : ∀ (g : G) (p q : d j),
      (multiBlockGMADiagRep hinj j hIj hIQ ρ g : Matrix (d j) (d j) Q) p q =
        (dvrModRep m ρ₂ g : Matrix (d j) (d j) Q) p q := fun g p q ↦ by
    rw [coe_multiBlockGMADiagRep]
    change π (Ideal.Quotient.mk I (multiBlockGMADiag (ρ g).1 j p q)) = _
    rw [← multiBlockGMADiagMod_apply hinj j hIj]
    exact hdiag₂ g p q
  let eCongr := firstCohomologyBlockAdjointCongrOfEq (R := O) hEq₁ hEq₂ Q
  have hH0 := subsingleton_fixedPoints_blockGMAAdjoint_divisibleQuotient (K_O := K_O)
    hcompat₁ hcompat₂ hirr₁ hirr₂ hne
  let divMap := firstCohomologyQuotientToDivisible K_O ρ₁ ρ₂ hϖ m
  have hdiv_inj := firstCohomologyQuotientToDivisible_injective K_O ρ₁ ρ₂ hϖ m hH0
  let f : (Q ⊗[T] Bbar) →ₗ[O]
      NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient O K_O)) :=
    divMap.comp (eCongr.toLinearMap.comp (cocO.comp (eAdjO.toLinearMap.comp eDualO.toLinearMap)))
  refine ⟨f, hdiv_inj.comp (eCongr.injective.comp (hcoc_inj.comp
    (eAdjO.injective.comp eDualO.injective))), fun x ↦ ?_⟩
  rw [← map_smul]
  have hx0 : (ϖ ^ m) • x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul q b =>
      rw [TensorProduct.smul_tmul']
      obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hq0 : (ϖ ^ m) • Ideal.Quotient.mk (maximalIdeal O ^ m) o = 0 := by
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      rw [hq0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  rw [hx0, map_zero]

end DivisibleBridge

end GaloisDeformation
