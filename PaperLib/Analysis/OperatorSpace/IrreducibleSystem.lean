module

public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import PaperLib.Analysis.VonNeumannAlgebra.SpatialDecomposition
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import TauCeti.Analysis.InnerProductSpace.RankOne

/-!
# Irreducibly Acting Operator Subsystems and Concrete Multiplier Algebras

This module develops the concrete theory of reducing subspaces, irreducibly acting operator
subsystems, concrete multiplier algebras, and the multiplicity-one spatial decomposition of the
generated C⋆-algebra:

1. **Reducing subspaces and restriction maps**: for a closed reducing subspace `L` of an operator
   subsystem `S : OperatorSubsystem (H →L[ℂ] H)`, we construct the restriction continuous linear map
   `restrictSubspaceCLM`, the restriction `⋆`-homomorphism `restrictCStarClosure` on
   `S.cstarClosure`, and the unital completely positive restriction `restrictSubspace`, and prove
   that `restrictSubspaceCLM` is a complete linear isometry if and only if `restrictSubspace` is a
   complete order embedding.
2. **Irreducibly acting operator subsystems**: `S.ActsIrreducibly` asserts that no nontrivial closed
   reducing subspace `L` yields a completely isometric restriction of `S`. Any operator subsystem
   generating `H →L[ℂ] H` (`S.cstarClosure = ⊤`) acts irreducibly.
3. **Concrete multiplier algebra**: `S.multiplierAlgebra` is the `⋆`-subalgebra of `S.cstarClosure`
   whose elements multiply `S` into `S` from both sides (equivalently, left multiplication by `a`
   and `star a`, or right multiplication by `a` and `star a`). In finite dimensions, both
   `S.multiplierAlgebra` and `S.cstarClosure` form concrete von Neumann algebras.
4. **Multiplicity-one spatial decomposition**: if `H` is finite-dimensional and `S.ActsIrreducibly`,
   then `S.cstarClosure` is unitarily equivalent to a multiplicity-one block-matrix algebra
   `⨁ᵢ B(ℂ^{αᵢ}) ⊗ I₁`.

## Main declarations

- `OperatorSubsystem.IsReducingSubspace`, `OperatorSubsystem.restrictSubspaceCLM`,
  `OperatorSubsystem.restrictCStarClosure`, `OperatorSubsystem.restrictSubspace`,
  `OperatorSubsystem.isCompleteLinearIsometry_restrictSubspaceCLM_iff_isCompleteOrderEmbedding`.
- `OperatorSubsystem.ActsIrreducibly`, `OperatorSubsystem.actsIrreducibly_of_cstarClosure_eq_top`.
- `OperatorSubsystem.multiplierAlgebra`, `OperatorSubsystem.mem_multiplierAlgebra_iff_right`,
  `OperatorSubsystem.mem_multiplierAlgebra_iff_two_sided`,
  `OperatorSubsystem.multiplierVonNeumannAlgebra`, `OperatorSubsystem.cstarVonNeumannAlgebra`.
- `OperatorSubsystem.exists_multiplicityOne_decomp_of_actsIrreducibly`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule InnerProductSpace Matrix Topology

namespace OperatorSubsystem

/-! ### Auxiliary Order and Matrix Helpers -/

section AuxHelpers

private lemma algebraMap_real_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {x y : ℝ} (hxy : x ≤ y) : algebraMap ℝ A x ≤ algebraMap ℝ A y := by
  refine sub_nonneg.mp ?_
  rw [← map_sub, ← Real.mul_self_sqrt (sub_nonneg.mpr hxy), map_mul]
  have hst : star (algebraMap ℝ A (Real.sqrt (y - x))) = algebraMap ℝ A (Real.sqrt (y - x)) := by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]
  simpa [hst] using star_mul_self_nonneg (algebraMap ℝ A (Real.sqrt (y - x)))

private lemma nonneg_of_map_nonneg_of_injective {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f) {a : A} (hfa : 0 ≤ f a) : 0 ≤ a := by
  have hsa_fa : IsSelfAdjoint (f a) := .of_nonneg hfa
  have hsa : IsSelfAdjoint a := hf (by rw [map_star, hsa_fa.star_eq])
  set r : ℝ := ‖a‖
  have hr_nonneg : 0 ≤ r := norm_nonneg a
  have hnorm_fa : ‖f a‖ = r := NonUnitalStarAlgHom.norm_map f hf a
  have hfa_le_r : f a ≤ algebraMap ℝ B r := by
    rw [← hnorm_fa]; exact hsa_fa.le_algebraMap_norm_self
  have hf1_sa : IsSelfAdjoint (f 1) := by
    change star (f 1) = f 1; rw [← map_star, star_one]
  have hf1_mul : f 1 * f 1 = f 1 := by rw [← map_mul, one_mul]
  have hf1_fa : f 1 * f a * f 1 = f a := by rw [← map_mul, ← map_mul, one_mul, mul_one]
  have hfa_le : f a ≤ r • f 1 := by
    have hc := star_left_conjugate_le_conjugate hfa_le_r (f 1)
    rwa [hf1_sa.star_eq, hf1_fa, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc, hf1_mul] at hc
  have hsub_nonneg : 0 ≤ r • f 1 - f a := sub_nonneg.mpr hfa_le
  have hsub_le : r • f 1 - f a ≤ r • f 1 := sub_le_self _ hfa
  have hf1_norm_le : ‖f 1‖ ≤ 1 := by
    rw [NonUnitalStarAlgHom.norm_map f hf 1]
    rcases subsingleton_or_nontrivial A with _ | _
    · rw [Subsingleton.elim (1 : A) 0, norm_zero]; exact zero_le_one
    · simp
  have hnorm_sub : ‖r • f 1 - f a‖ ≤ r := by
    calc ‖r • f 1 - f a‖ ≤ ‖r • f 1‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hsub_le hsub_nonneg
      _ = r * ‖f 1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hf1_norm_le hr_nonneg
      _ = r := mul_one r
  have hf_sub : f (r • (1 : A) - a) = r • f 1 - f a := by
    rw [map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul]
  have hnorm_a : ‖r • (1 : A) - a‖ ≤ r := by
    rwa [← NonUnitalStarAlgHom.norm_map f hf, hf_sub]
  have hsa_sub : IsSelfAdjoint (r • (1 : A) - a) := by
    refine IsSelfAdjoint.sub ?_ hsa
    rw [isSelfAdjoint_iff, star_smul, star_trivial, star_one]
  have hle : r • (1 : A) - a ≤ r • (1 : A) := by
    calc r • (1 : A) - a ≤ algebraMap ℝ A ‖r • (1 : A) - a‖ := hsa_sub.le_algebraMap_norm_self
      _ ≤ algebraMap ℝ A r := algebraMap_real_le hnorm_a
      _ = r • (1 : A) := Algebra.algebraMap_eq_smul_one r
  have h1 : r • (1 : A) ≤ r • (1 : A) + a := by
    simpa [sub_add_cancel] using add_le_add_right hle a
  simpa using add_le_add_left h1 (-(r • (1 : A)))

private lemma map_nonneg_of_nonUnitalStarAlgHom {A B : Type*}
    [NonUnitalRing A] [StarRing A] [PartialOrder A] [StarOrderedRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [PartialOrder B] [StarOrderedRing B] [Module ℂ B]
    (f : A →⋆ₙₐ[ℂ] B) {a : A} (ha : 0 ≤ a) : 0 ≤ f a := by
  rw [StarOrderedRing.nonneg_iff] at ha ⊢
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨s, rfl⟩
    exact AddSubmonoid.subset_closure ⟨f s, by rw [map_mul, map_star]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

private lemma map_cstarMatrix_nonneg_iff_of_injective {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f) {n : Type*} [Fintype n]
    (M : CStarMatrix n n A) : 0 ≤ M.map f ↔ 0 ≤ M := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ map_nonneg (CStarMatrix.mapₙₐ (n := n) f) h⟩
  have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := n) f) := fun X Y hXY ↦ by
    ext i j; exact hf (CStarMatrix.ext_iff.mpr hXY i j)
  exact nonneg_of_map_nonneg_of_injective (CStarMatrix.mapₙₐ (n := n) f) hinj h

private def finTwoProdEquiv (d : ℕ) : Fin 2 × Fin d ≃ Fin (d + d) :=
  (finProdFinEquiv (m := 2) (n := d)).trans (finCongr (two_mul d))

private def cstarMatrixTwoByTwoEquiv (d : ℕ) (A : Type*) [CStarAlgebra A] :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin d) (Fin d) A) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (d + d)) (Fin (d + d)) A := by
  let e : Fin 2 × Fin d ≃ Fin (d + d) := finTwoProdEquiv d
  let toFun : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin d) (Fin d) A) →
      CStarMatrix (Fin (d + d)) (Fin (d + d)) A := fun M ↦
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      M (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2)
  let invFun : CStarMatrix (Fin (d + d)) (Fin (d + d)) A →
      CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin d) (Fin d) A) := fun N ↦
    CStarMatrix.ofMatrix (Matrix.of fun a b ↦
      CStarMatrix.ofMatrix (Matrix.of fun r s ↦ N (e (a, r)) (e (b, s))))
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun M ↦ by ext a b r s; simp [toFun, invFun]
      right_inv := fun N ↦ by ext i j; simp [toFun, invFun]
      map_mul' := fun M N ↦ by
        ext i j
        simp only [toFun, CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
        rw [← Fintype.sum_equiv e (fun x ↦ M (e.symm i).1 x.1 (e.symm i).2 x.2 *
          N x.1 (e.symm j).1 x.2 (e.symm j).2)
          (fun k ↦ M (e.symm i).1 (e.symm k).1 (e.symm i).2 (e.symm k).2 *
            N (e.symm k).1 (e.symm j).1 (e.symm k).2 (e.symm j).2)
          (fun x ↦ by simp)]
        rw [Fintype.sum_prod_type]
        simp [CStarMatrix.sum_apply, CStarMatrix.mul_apply]
      map_add' := fun M N ↦ by ext i j; simp [toFun]
      map_smul' := fun c M ↦ by ext i j; simp [toFun]
      map_star' := fun M ↦ by ext i j; simp [toFun, CStarMatrix.star_apply] }

private lemma cstarMatrixTwoByTwoEquiv_apply {d : ℕ} {A : Type*} [CStarAlgebra A]
    (M : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin d) (Fin d) A))
    (i j : Fin (d + d)) :
    cstarMatrixTwoByTwoEquiv d A M i j =
      M ((finTwoProdEquiv d).symm i).1 ((finTwoProdEquiv d).symm j).1
        ((finTwoProdEquiv d).symm i).2 ((finTwoProdEquiv d).symm j).2 := rfl

private lemma starProjection_range_eq_of_isStarProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : H →L[ℂ] H} (hp : IsStarProjection p)
    [CompleteSpace (LinearMap.range p.toLinearMap)] :
    (LinearMap.range p.toLinearMap).starProjection = p := by
  let L : Submodule ℂ H := LinearMap.range p.toLinearMap
  have hp_idem : ∀ x : H, p (p x) = p x := DFunLike.congr_fun hp.isIdempotentElem.eq
  have hp_adj : p.adjoint = p := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq]
  ext x
  have hmem : p x ∈ L := ⟨x, rfl⟩
  have horth : x - p x ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    change ⟪p z, x - p x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, hp_adj, map_sub, hp_idem, sub_self,
      inner_zero_right]
  have h1 : L.starProjection (p x) = p x := Submodule.starProjection_eq_self_iff.mpr hmem
  have h2 : L.starProjection (x - p x) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff L).mpr horth
  calc L.starProjection x = L.starProjection (p x + (x - p x)) := by rw [add_sub_cancel]
    _ = L.starProjection (p x) + L.starProjection (x - p x) := map_add _ _ _
    _ = p x := by rw [h1, h2, add_zero]

private lemma isClosed_range_of_isStarProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsClosed (LinearMap.range p.toLinearMap : Set H) := by
  have heq : (LinearMap.range p.toLinearMap : Set H) = {x : H | p x = x} := by
    ext x; refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
    rintro ⟨y, rfl⟩; exact DFunLike.congr_fun hp.isIdempotentElem.eq y
  rw [heq]
  exact isClosed_eq p.continuous continuous_id

private lemma cstarMatrix_norm_padSquare {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    {m n : ℕ} (X : Matrix (Fin m) (Fin n) A) :
    let pad : Matrix (Fin (m + n)) (Fin (m + n)) A :=
      Matrix.of fun i j ↦
        if hi : i.1 < m then
          if hj : j.1 < n then X ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else 0
    ‖(CStarMatrix.ofMatrix pad : CStarMatrix (Fin (m + n)) (Fin (m + n)) A)‖ =
      ‖(CStarMatrix.ofMatrix X : CStarMatrix (Fin m) (Fin n) A)‖ := by
  intro pad
  have hpad_eq : pad = Matrix.reindex (Equiv.refl (Fin (m + n))) (finCongr (add_comm n m))
      (Matrix.finBlockDiag X (0 : Matrix (Fin n) (Fin m) A)) := by
    ext i j
    simp only [pad, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
      Matrix.submatrix_apply, Matrix.of_apply]
    by_cases hi : i.1 < m
    · have hi' : i = Fin.castAdd n ⟨i.1, hi⟩ := Fin.ext rfl
      by_cases hj : j.1 < n
      · have hj' : (finCongr (add_comm n m)).symm j = Fin.castAdd m ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hi', hj', Matrix.finBlockDiag_castAdd_castAdd]; simp [hi, hj]
      · have hj' : (finCongr (add_comm n m)).symm j = Fin.natAdd n ⟨j.1 - n, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hi', hj', Matrix.finBlockDiag_castAdd_natAdd]; simp [hi, hj]
    · have hi' : i = Fin.natAdd m ⟨i.1 - m, by omega⟩ := Fin.ext (by simp; omega)
      by_cases hj : j.1 < n
      · have hj' : (finCongr (add_comm n m)).symm j = Fin.castAdd m ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hi', hj', Matrix.finBlockDiag_natAdd_castAdd]; simp
      · have hj' : (finCongr (add_comm n m)).symm j = Fin.natAdd n ⟨j.1 - n, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hi', hj', Matrix.finBlockDiag_natAdd_natAdd]; simp
  rw [← CStarAlgebra.cstar_matrixNorm_eq, ← CStarAlgebra.cstar_matrixNorm_eq, hpad_eq,
    OperatorSpace.matrixNorm_reindex, OperatorSpace.matrixNorm_finBlockDiag_zero]

end AuxHelpers

/-! ### Section 1: Reducing Subspaces and Irreducibly Acting Operator Subsystems -/

section ReducingSubspace

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A closed subspace `L : Submodule ℂ H` is a **reducing subspace** for a concrete operator
subsystem `S : OperatorSubsystem (H →L[ℂ] H)` when `L` is closed and reduces every operator
`s ∈ S` (equivalently, `L.starProjection` commutes with every `s ∈ S`). -/
def IsReducingSubspace (S : OperatorSubsystem (H →L[ℂ] H)) (L : Submodule ℂ H) : Prop :=
  IsClosed (L : Set H) ∧ ∀ s ∈ S, L.IsReducing s.toLinearMap

theorem isReducingSubspace_def (S : OperatorSubsystem (H →L[ℂ] H)) (L : Submodule ℂ H) :
    S.IsReducingSubspace L = (IsClosed (L : Set H) ∧ ∀ s ∈ S, L.IsReducing s.toLinearMap) := rfl

@[simp, grind =] theorem isReducingSubspace_iff {S : OperatorSubsystem (H →L[ℂ] H)}
    {L : Submodule ℂ H} :
    S.IsReducingSubspace L ↔ IsClosed (L : Set H) ∧ ∀ s ∈ S, L.IsReducing s.toLinearMap := Iff.rfl

/-- A complete subspace `L` reduces `S` if and only if its orthogonal projection commutes with
every operator in `S`. -/
theorem isReducingSubspace_iff_commute_starProjection {S : OperatorSubsystem (H →L[ℂ] H)}
    {L : Submodule ℂ H} [CompleteSpace L] :
    S.IsReducingSubspace L ↔ ∀ s ∈ S, Commute L.starProjection s := by
  have hcl : IsClosed (L : Set H) := (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  simp only [isReducingSubspace_iff, hcl, true_and]
  exact forall₂_congr fun _ _ ↦ Submodule.isReducing_coe_iff_commute_starProjection

/-- Every closed reducing subspace for `S` also reduces every operator in `S.cstarClosure`. -/
theorem IsReducingSubspace.isReducing_cstarClosure {S : OperatorSubsystem (H →L[ℂ] H)}
    {L : Submodule ℂ H} (hL : S.IsReducingSubspace L) :
    ∀ c ∈ S.cstarClosure, L.IsReducing c.toLinearMap := by
  have _ : CompleteSpace L := hL.1.completeSpace_coe
  let C : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {T : H →L[ℂ] H | Commute L.starProjection T}
      mul_mem' := fun ha hb ↦ ha.mul_right hb
      one_mem' := Commute.one_right _
      add_mem' := fun ha hb ↦ ha.add_right hb
      zero_mem' := Commute.zero_right _
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (Commute.one_right _).smul_right c
      star_mem' := fun {a} ha ↦ by
        have h := congrArg star ha.eq
        have hsp : star L.starProjection = L.starProjection :=
          (isStarProjection_starProjection (U := L)).isSelfAdjoint.star_eq
        rw [star_mul, star_mul, hsp] at h
        exact h.symm }
  have hC_closed : IsClosed (C : Set (H →L[ℂ] H)) :=
    isClosed_eq (continuous_const_mul L.starProjection) (continuous_mul_const L.starProjection)
  have hSC : (S : Set (H →L[ℂ] H)) ⊆ C := fun s hs ↦
    Submodule.isReducing_coe_iff_commute_starProjection.mp (hL.2 s hs)
  intro c hc
  exact Submodule.isReducing_coe_iff_commute_starProjection.mpr
    (S.cstarClosure_minimal hSC hC_closed hc)

/-- Restriction of `S.cstarClosure` to a complete reducing subspace `L` as a unital
`⋆`-algebra homomorphism `S.cstarClosure →⋆ₐ[ℂ] (L →L[ℂ] L)`. -/
def restrictCStarClosure (S : OperatorSubsystem (H →L[ℂ] H)) (L : Submodule ℂ H)
    [CompleteSpace L] (hL : S.IsReducingSubspace L) :
    S.cstarClosure →⋆ₐ[ℂ] (L →L[ℂ] L) where
  toFun c := c.1.restrict fun x hx ↦ (hL.isReducing_cstarClosure c.1 c.2).mem_invtSubmodule hx
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  commutes' _ := by ext x; simp [Algebra.algebraMap_eq_smul_one]
  map_star' c := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    have hinv : ∀ x ∈ L, c.1 x ∈ L :=
      fun x hx ↦ (hL.isReducing_cstarClosure c.1 c.2).mem_invtSubmodule hx
    have hadj : ∀ x ∈ L, c.1.adjoint x ∈ L := fun x hx ↦
      (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp
        (hL.isReducing_cstarClosure c.1 c.2)).2 hx
    exact (ContinuousLinearMap.adjoint_restrict hinv hadj).symm

@[simp, grind =] theorem restrictCStarClosure_apply (S : OperatorSubsystem (H →L[ℂ] H))
    (L : Submodule ℂ H) [CompleteSpace L] (hL : S.IsReducingSubspace L)
    (c : S.cstarClosure) (x : L) :
    (S.restrictCStarClosure L hL c x : H) = c.1 x := rfl

/-- Restriction of an operator subsystem `S` to a reducing subspace `L` as a contractive continuous
linear map `S →L[ℂ] (L →L[ℂ] L)`. -/
def restrictSubspaceCLM (S : OperatorSubsystem (H →L[ℂ] H)) (L : Submodule ℂ H)
    (hL : S.IsReducingSubspace L) : S →L[ℂ] (L →L[ℂ] L) :=
  LinearMap.mkContinuous
    { toFun := fun s ↦ s.1.restrict fun x hx ↦ (hL.2 s.1 s.2).mem_invtSubmodule hx
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1
    (fun s ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg s) fun x ↦ ?_
      change ‖s.1 x‖ ≤ ‖s.1‖ * ‖(x : H)‖
      exact s.1.le_opNorm x)

theorem restrictSubspaceCLM_def (S : OperatorSubsystem (H →L[ℂ] H)) (L : Submodule ℂ H)
    (hL : S.IsReducingSubspace L) (s : S) :
    S.restrictSubspaceCLM L hL s = s.1.restrict (p := L) (q := L)
      (fun _ hx ↦ (hL.2 s.1 s.2).mem_invtSubmodule hx) := by
  ext _; rfl

@[simp, grind =] theorem restrictSubspaceCLM_apply (S : OperatorSubsystem (H →L[ℂ] H))
    (L : Submodule ℂ H) (hL : S.IsReducingSubspace L) (s : S) (x : L) :
    (S.restrictSubspaceCLM L hL s x : H) = s.1 x := rfl

/-- The restriction map `S.restrictSubspaceCLM L hL` has operator norm at most `1`. -/
theorem norm_restrictSubspaceCLM_le (S : OperatorSubsystem (H →L[ℂ] H)) (L : Submodule ℂ H)
    (hL : S.IsReducingSubspace L) : ‖S.restrictSubspaceCLM L hL‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Restriction of an operator subsystem `S` to a complete reducing subspace `L` as a linear map
into `(⊤ : OperatorSubsystem (L →L[ℂ] L))`. -/
def restrictSubspace (S : OperatorSubsystem (H →L[ℂ] H)) (L : Submodule ℂ H)
    [CompleteSpace L] (hL : S.IsReducingSubspace L) :
    S →ₗ[ℂ] (⊤ : OperatorSubsystem (L →L[ℂ] L)) where
  toFun s := ⟨S.restrictSubspaceCLM L hL s, trivial⟩
  map_add' _ _ := Subtype.ext (map_add (S.restrictSubspaceCLM L hL) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (S.restrictSubspaceCLM L hL) _ _)

theorem restrictSubspace_def (S : OperatorSubsystem (H →L[ℂ] H)) (L : Submodule ℂ H)
    [CompleteSpace L] (hL : S.IsReducingSubspace L) (s : S) :
    S.restrictSubspace L hL s = ⟨S.restrictSubspaceCLM L hL s, trivial⟩ := rfl

@[simp, grind =] theorem coe_restrictSubspace (S : OperatorSubsystem (H →L[ℂ] H))
    (L : Submodule ℂ H) [CompleteSpace L] (hL : S.IsReducingSubspace L) (s : S) :
    (S.restrictSubspace L hL s : L →L[ℂ] L) = S.restrictSubspaceCLM L hL s := rfl

/-- The restriction `S.restrictSubspace L hL` is unital. -/
theorem isUnital_restrictSubspace (S : OperatorSubsystem (H →L[ℂ] H)) (L : Submodule ℂ H)
    [CompleteSpace L] (hL : S.IsReducingSubspace L) :
    IsUnital (S.restrictSubspace L hL) := by
  ext x; rfl

/-- The restriction `S.restrictSubspace L hL` is completely positive. -/
theorem isCompletelyPositive_restrictSubspace (S : OperatorSubsystem (H →L[ℂ] H))
    (L : Submodule ℂ H) [CompleteSpace L] (hL : S.IsReducingSubspace L) :
    IsCompletelyPositive (S.restrictSubspace L hL) := by
  intro k M hM
  let Mc : CStarMatrix (Fin k) (Fin k) S.cstarClosure :=
    M.map fun s ↦ ⟨s.1, S.subset_cstarClosure s.2⟩
  have hMc_val : Mc.map S.cstarClosure.subtype.toNonUnitalStarAlgHom = M.map S.subtype := by
    ext i j; rfl
  have hMc_pos : 0 ≤ Mc :=
    (map_cstarMatrix_nonneg_iff_of_injective S.cstarClosure.subtype.toNonUnitalStarAlgHom
      Subtype.coe_injective Mc).mp (hMc_val.symm ▸ hM)
  have heq : (M.map (S.restrictSubspace L hL)).map (⊤ : OperatorSubsystem (L →L[ℂ] L)).subtype =
      CStarMatrix.mapₙₐ (S.restrictCStarClosure L hL).toNonUnitalStarAlgHom Mc := by
    ext i j x; rfl
  rw [heq]
  exact map_nonneg (CStarMatrix.mapₙₐ (S.restrictCStarClosure L hL).toNonUnitalStarAlgHom) hMc_pos

/-- For a complete reducing subspace `L` of `S`, the restriction map `s ↦ s|_L` is a complete
linear isometry if and only if it is a complete order embedding. -/
theorem isCompleteLinearIsometry_restrictSubspaceCLM_iff_isCompleteOrderEmbedding
    {S : OperatorSubsystem (H →L[ℂ] H)} {L : Submodule ℂ H} [CompleteSpace L]
    (hL : S.IsReducingSubspace L) :
    (S.restrictSubspaceCLM L hL).IsCompleteLinearIsometry ℂ ↔
      IsCompleteOrderEmbedding (S.restrictSubspace L hL) := by
  have hcp := S.isCompletelyPositive_restrictSubspace L hL
  have hstar : ∀ s : S, S.restrictSubspaceCLM L hL (star s) =
      star (S.restrictSubspaceCLM L hL s) := fun s ↦ by
    have h := congrArg Subtype.val (hcp.isPositive.map_star s)
    simpa [coe_restrictSubspace] using h
  refine ⟨fun hcli k M ↦ ⟨fun hM ↦ hcp k M hM, fun hML ↦ ?_⟩, fun hcoe m n X ↦ ?_⟩
  · set MA : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) := M.map S.subtype
    set MB : CStarMatrix (Fin k) (Fin k) (L →L[ℂ] L) :=
      (M.map (S.restrictSubspace L hL)).map (⊤ : OperatorSubsystem (L →L[ℂ] L)).subtype
    have hnorm_eq : ∀ N : CStarMatrix (Fin k) (Fin k) S,
        ‖(N.map (S.restrictSubspaceCLM L hL) : CStarMatrix (Fin k) (Fin k) (L →L[ℂ] L))‖ =
          ‖(N.map S.subtype : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H))‖ := fun N ↦ by
      have h := hcli k k (CStarMatrix.ofMatrix.symm N)
      rw [CStarAlgebra.cstar_matrixNorm_eq, matrixNorm_apply, CStarAlgebra.cstar_matrixNorm_eq] at h
      have h1 : (CStarMatrix.ofMatrix
          ((CStarMatrix.ofMatrix.symm N).map (S.restrictSubspaceCLM L hL)) :
          CStarMatrix (Fin k) (Fin k) (L →L[ℂ] L)) = N.map (S.restrictSubspaceCLM L hL) := by
        exact CStarMatrix.ext fun _ _ ↦ rfl
      have h2 : (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm N).map S.subtype) :
          CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) = N.map S.subtype :=
        CStarMatrix.ext fun _ _ ↦ rfl
      rwa [h1, h2] at h
    have hMB_sa : IsSelfAdjoint MB := .of_nonneg hML
    have hM_sa : star M = M := by
      refine CStarMatrix.ext fun i j ↦ ?_
      have hdiff : S.restrictSubspaceCLM L hL (star (M j i) - M i j) = 0 := by
        rw [map_sub, hstar, sub_eq_zero]
        have hij := CStarMatrix.ext_iff.mpr hMB_sa.star_eq i j
        simpa [MB, CStarMatrix.star_apply] using hij
      have hnorm0 : ‖star (M j i) - M i j‖ = 0 := by
        rw [← hcli.norm_map, hdiff, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hMA_sa : IsSelfAdjoint MA := by
      rw [isSelfAdjoint_iff]
      refine CStarMatrix.ext fun i j ↦ ?_
      have hij := congrArg Subtype.val (CStarMatrix.ext_iff.mpr hM_sa i j)
      simpa [MA, CStarMatrix.star_apply] using hij
    set r : ℝ := ‖MA‖
    have hr_nonneg : 0 ≤ r := norm_nonneg MA
    have hMB_eq : MB = M.map (S.restrictSubspaceCLM L hL) := CStarMatrix.ext fun _ _ ↦ rfl
    have hMB_norm : ‖MB‖ = r := by rw [hMB_eq]; exact hnorm_eq M
    have hMB_le : MB ≤ algebraMap ℝ _ r := by
      rw [← hMB_norm]; exact hMB_sa.le_algebraMap_norm_self
    have hsubB_nonneg : 0 ≤ algebraMap ℝ _ r - MB := sub_nonneg.mpr hMB_le
    have hsubB_le : algebraMap ℝ _ r - MB ≤ algebraMap ℝ _ r := sub_le_self _ hML
    have hsubB_norm : ‖algebraMap ℝ _ r - MB‖ ≤ r :=
      (CStarAlgebra.norm_le_iff_le_algebraMap _ hr_nonneg hsubB_nonneg).mpr hsubB_le
    let N : CStarMatrix (Fin k) (Fin k) S :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = j then (r : ℂ) • (1 : S) - M i j else -M i j)
    have hNA : N.map S.subtype = algebraMap ℝ _ r - MA := by
      refine CStarMatrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [N, MA, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
      · simp [N, MA, hij, Algebra.algebraMap_eq_smul_one]
    have hNB : N.map (S.restrictSubspaceCLM L hL) = algebraMap ℝ _ r - MB := by
      refine CStarMatrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        have h1 : S.restrictSubspaceCLM L hL 1 = 1 := by ext x; rfl
        simp [N, MB, h1, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
      · simp [N, MB, hij, Algebra.algebraMap_eq_smul_one]
    have hsubA_norm : ‖algebraMap ℝ _ r - MA‖ ≤ r := by
      rw [← hNA, ← hnorm_eq N, hNB]; exact hsubB_norm
    have hsubA_sa : IsSelfAdjoint (algebraMap ℝ _ r - MA) :=
      (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all r)).sub hMA_sa
    have hle : algebraMap ℝ _ r - MA ≤ algebraMap ℝ _ r :=
      hsubA_sa.le_algebraMap_norm_self.trans (algebraMap_real_le hsubA_norm)
    have h1 : algebraMap ℝ (CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) r ≤
        algebraMap ℝ _ r + MA := by
      simpa [sub_add_cancel] using add_le_add_right hle MA
    simpa using add_le_add_left h1 (-algebraMap ℝ _ r)
  · rw [CStarAlgebra.cstar_matrixNorm_eq, matrixNorm_apply, CStarAlgebra.cstar_matrixNorm_eq]
    have hle : ‖(CStarMatrix.ofMatrix (X.map (S.restrictSubspaceCLM L hL)) :
        CStarMatrix (Fin m) (Fin n) (L →L[ℂ] L))‖ ≤
        ‖(CStarMatrix.ofMatrix (X.map S.subtype) : CStarMatrix (Fin m) (Fin n) (H →L[ℂ] H))‖ := by
      have hcc := (S.restrictCStarClosure L hL).toNonUnitalStarAlgHom
        |>.isCompleteContraction_toContinuousLinearMap
      rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le] at hcc
      let Xc : Matrix (Fin m) (Fin n) S.cstarClosure :=
        X.map fun s ↦ ⟨s.1, S.subset_cstarClosure s.2⟩
      have h := hcc m n Xc
      rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq] at h
      have h1 : (CStarMatrix.ofMatrix
          (Xc.map (S.restrictCStarClosure L hL).toNonUnitalStarAlgHom.toContinuousLinearMap) :
          CStarMatrix (Fin m) (Fin n) (L →L[ℂ] L)) =
          CStarMatrix.ofMatrix (X.map (S.restrictSubspaceCLM L hL)) := by ext i j x; rfl
      have h2 : ‖(CStarMatrix.ofMatrix Xc : CStarMatrix (Fin m) (Fin n) S.cstarClosure)‖ =
          ‖(CStarMatrix.ofMatrix (X.map S.subtype) : CStarMatrix (Fin m) (Fin n) (H →L[ℂ] H))‖ := by
        have hiso := S.cstarClosure.subtype.toNonUnitalStarAlgHom
          |>.isCompleteLinearIsometry_toContinuousLinearMap Subtype.coe_injective m n Xc
        rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq] at hiso
        have hXc_eq : Xc.map S.cstarClosure.subtype.toNonUnitalStarAlgHom.toContinuousLinearMap =
            X.map S.subtype := by ext i j; rfl
        rw [hXc_eq] at hiso
        exact hiso.symm
      rw [h1, h2] at h; exact h
    refine le_antisymm hle ?_
    let d := m + n
    let padS : Matrix (Fin d) (Fin d) S := Matrix.of fun i j ↦
      if hi : i.1 < m then if hj : j.1 < n then X ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
    have hpadA : ‖(CStarMatrix.ofMatrix (padS.map S.subtype) :
        CStarMatrix (Fin d) (Fin d) (H →L[ℂ] H))‖ =
        ‖(CStarMatrix.ofMatrix (X.map S.subtype) : CStarMatrix (Fin m) (Fin n) (H →L[ℂ] H))‖ := by
      have heq : padS.map S.subtype = Matrix.of fun i j ↦
          if hi : i.1 < m then if hj : j.1 < n then (X ⟨i.1, hi⟩ ⟨j.1, hj⟩ : H →L[ℂ] H) else 0
          else 0 := by
        ext i j; simp only [padS, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> rfl
      rw [heq]; exact cstarMatrix_norm_padSquare (X.map S.subtype)
    have hpadB : ‖(CStarMatrix.ofMatrix (padS.map (S.restrictSubspaceCLM L hL)) :
        CStarMatrix (Fin d) (Fin d) (L →L[ℂ] L))‖ =
        ‖(CStarMatrix.ofMatrix (X.map (S.restrictSubspaceCLM L hL)) :
          CStarMatrix (Fin m) (Fin n) (L →L[ℂ] L))‖ := by
      have heq : padS.map (S.restrictSubspaceCLM L hL) = Matrix.of fun i j ↦
          if hi : i.1 < m then
            if hj : j.1 < n then S.restrictSubspaceCLM L hL (X ⟨i.1, hi⟩ ⟨j.1, hj⟩) else 0
          else 0 := by
        ext i j; simp only [padS, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
      rw [heq]; exact cstarMatrix_norm_padSquare (X.map (S.restrictSubspaceCLM L hL))
    rw [← hpadA, ← hpadB]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set r : ℝ := ‖(CStarMatrix.ofMatrix (padS.map (S.restrictSubspaceCLM L hL)) :
      CStarMatrix (Fin d) (Fin d) (L →L[ℂ] L))‖ + ε
    have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
    have hr_le : ‖(CStarMatrix.ofMatrix (padS.map (S.restrictSubspaceCLM L hL)) :
        CStarMatrix (Fin d) (Fin d) (L →L[ℂ] L))‖ ≤ r := le_add_of_nonneg_right hε.le
    let e2 : Fin 2 × Fin d ≃ Fin (d + d) := finTwoProdEquiv d
    let blkS : CStarMatrix (Fin (d + d)) (Fin (d + d)) S :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        if (e2.symm i).1 = 0 then
          if (e2.symm j).1 = 0 then
            if (e2.symm i).2 = (e2.symm j).2 then (r : ℂ) • (1 : S) else 0
          else padS (e2.symm i).2 (e2.symm j).2
        else
          if (e2.symm j).1 = 0 then star (padS (e2.symm j).2 (e2.symm i).2)
          else if (e2.symm i).2 = (e2.symm j).2 then (r : ℂ) • (1 : S) else 0)
    set PA : CStarMatrix (Fin d) (Fin d) (H →L[ℂ] H) := CStarMatrix.ofMatrix (padS.map S.subtype)
    set PB : CStarMatrix (Fin d) (Fin d) (L →L[ℂ] L) :=
      CStarMatrix.ofMatrix (padS.map (S.restrictSubspaceCLM L hL))
    have hblkA : blkS.map S.subtype = cstarMatrixTwoByTwoEquiv d (H →L[ℂ] H)
        (CStarMatrix.twoByTwo (r • 1) PA (star PA) (r • 1)) := by
      refine CStarMatrix.ext fun i j ↦ ?_
      rw [CStarMatrix.map_apply, cstarMatrixTwoByTwoEquiv_apply]
      simp only [blkS, e2, CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.twoByTwo_apply]
      split_ifs <;> simp [PA, CStarMatrix.star_apply, Complex.coe_smul, *]
    have hblkB : (blkS.map (S.restrictSubspace L hL)).map
        (⊤ : OperatorSubsystem (L →L[ℂ] L)).subtype = cstarMatrixTwoByTwoEquiv d (L →L[ℂ] L)
        (CStarMatrix.twoByTwo (r • 1) PB (star PB) (r • 1)) := by
      have h1 : S.restrictSubspaceCLM L hL 1 = 1 := by ext x; rfl
      refine CStarMatrix.ext fun i j ↦ ?_
      rw [CStarMatrix.map_apply, CStarMatrix.map_apply, cstarMatrixTwoByTwoEquiv_apply]
      simp only [blkS, e2, CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.twoByTwo_apply,
        OperatorSubsystem.subtype_apply, coe_restrictSubspace]
      split_ifs with hi hj hij hj' hij'
      · rw [map_smul, h1]
        simp [hij, Complex.coe_smul]
      · simp [hij]
      · simp [PB]
      · rw [hstar]
        simp [PB, CStarMatrix.star_apply]
      · rw [map_smul, h1]
        simp [hij', Complex.coe_smul]
      · simp [hij']
    have hPB_nonneg : 0 ≤ CStarMatrix.twoByTwo (r • 1) PB (star PB) (r • 1) :=
      (CStarMatrix.nonneg_twoByTwo_smul_one_iff_norm_le hr_pos PB).mpr hr_le
    have hblkB_nonneg : 0 ≤ (blkS.map (S.restrictSubspace L hL)).map
        (⊤ : OperatorSubsystem (L →L[ℂ] L)).subtype := by
      rw [hblkB]
      exact map_nonneg_of_nonUnitalStarAlgHom
        (cstarMatrixTwoByTwoEquiv d (L →L[ℂ] L)).toNonUnitalStarAlgHom hPB_nonneg
    have hblkA_nonneg : 0 ≤ blkS.map S.subtype := (hcoe (d + d) blkS).mpr hblkB_nonneg
    have hPA_nonneg : 0 ≤ CStarMatrix.twoByTwo (r • 1) PA (star PA) (r • 1) := by
      have heq : CStarMatrix.twoByTwo (r • 1) PA (star PA) (r • 1) =
          (cstarMatrixTwoByTwoEquiv d (H →L[ℂ] H)).symm.toNonUnitalStarAlgHom
            (blkS.map S.subtype) :=
        ((cstarMatrixTwoByTwoEquiv d (H →L[ℂ] H)).symm_apply_apply _).symm.trans
          (congrArg (cstarMatrixTwoByTwoEquiv d (H →L[ℂ] H)).symm hblkA.symm)
      rw [heq]
      exact map_nonneg_of_nonUnitalStarAlgHom
        (cstarMatrixTwoByTwoEquiv d (H →L[ℂ] H)).symm.toNonUnitalStarAlgHom hblkA_nonneg
    exact (CStarMatrix.nonneg_twoByTwo_smul_one_iff_norm_le hr_pos PA).mp hPA_nonneg

/-- An operator subsystem `S : OperatorSubsystem (H →L[ℂ] H)` **acts irreducibly** on `H` when
no nontrivial proper closed reducing subspace `L` yields a completely isometric restriction
`s ↦ s|_L` of `S`. -/
def ActsIrreducibly (S : OperatorSubsystem (H →L[ℂ] H)) : Prop :=
  ∀ (L : Submodule ℂ H) (hL : S.IsReducingSubspace L),
    L ≠ ⊥ → L ≠ ⊤ → ¬ (S.restrictSubspaceCLM L hL).IsCompleteLinearIsometry ℂ

theorem actsIrreducibly_def (S : OperatorSubsystem (H →L[ℂ] H)) :
    S.ActsIrreducibly = ∀ (L : Submodule ℂ H) (hL : S.IsReducingSubspace L),
      L ≠ ⊥ → L ≠ ⊤ → ¬ (S.restrictSubspaceCLM L hL).IsCompleteLinearIsometry ℂ := rfl

@[simp, grind =] theorem actsIrreducibly_iff {S : OperatorSubsystem (H →L[ℂ] H)} :
    S.ActsIrreducibly ↔ ∀ (L : Submodule ℂ H) (hL : S.IsReducingSubspace L),
      L ≠ ⊥ → L ≠ ⊤ → ¬ (S.restrictSubspaceCLM L hL).IsCompleteLinearIsometry ℂ := Iff.rfl

/-- Characterization of `ActsIrreducibly` in terms of complete order embeddings. -/
theorem actsIrreducibly_iff_not_isCompleteOrderEmbedding {S : OperatorSubsystem (H →L[ℂ] H)} :
    S.ActsIrreducibly ↔ ∀ (L : Submodule ℂ H) [CompleteSpace L] (hL : S.IsReducingSubspace L),
      L ≠ ⊥ → L ≠ ⊤ → ¬ IsCompleteOrderEmbedding (S.restrictSubspace L hL) := by
  refine ⟨fun hS L _ hL hbot htop hcoe ↦ ?_, fun hS L hL hbot htop hcli ↦ ?_⟩
  · exact hS L hL hbot htop
      ((isCompleteLinearIsometry_restrictSubspaceCLM_iff_isCompleteOrderEmbedding hL).mpr hcoe)
  · have _ : CompleteSpace L := hL.1.completeSpace_coe
    exact hS L hL hbot htop
      ((isCompleteLinearIsometry_restrictSubspaceCLM_iff_isCompleteOrderEmbedding hL).mp hcli)

/-- If `S.cstarClosure = ⊤`, then `S` has no nontrivial proper closed reducing subspace and
therefore acts irreducibly. -/
theorem actsIrreducibly_of_cstarClosure_eq_top {S : OperatorSubsystem (H →L[ℂ] H)}
    (hgen : S.cstarClosure = ⊤) : S.ActsIrreducibly := by
  intro L hL hbot htop _
  have _ : CompleteSpace L := hL.1.completeSpace_coe
  have hcomm_all : ∀ T : H →L[ℂ] H, Commute L.starProjection T := fun T ↦
    Submodule.isReducing_coe_iff_commute_starProjection.mp
      (hL.isReducing_cstarClosure T (hgen.symm ▸ trivial))
  obtain ⟨x, hxL, hx0⟩ : ∃ x ∈ L, x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hbot (eq_bot_iff.mpr fun v hv ↦ hall v hv)
  obtain ⟨y, hyO, hy0⟩ : ∃ y ∈ Lᗮ, y ≠ 0 := by
    by_contra hall; push Not at hall
    have hO : Lᗮ = ⊥ := eq_bot_iff.mpr fun v hv ↦ hall v hv
    have htop' : L = ⊤ := by rw [← L.orthogonal_orthogonal, hO, Submodule.bot_orthogonal_eq_top]
    exact htop htop'
  let T : H →L[ℂ] H := InnerProductSpace.rankOne ℂ y x
  have hcomm := DFunLike.congr_fun (hcomm_all T).eq x
  change L.starProjection (T x) = T (L.starProjection x) at hcomm
  rw [Submodule.starProjection_eq_self_iff.mpr hxL] at hcomm
  have hTx : T x = ⟪x, x⟫_ℂ • y := by simp [T, InnerProductSpace.rankOne_apply]
  have hP_y : L.starProjection y = 0 := (Submodule.starProjection_apply_eq_zero_iff L).mpr hyO
  rw [hTx, map_smul, hP_y, smul_zero] at hcomm
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := fun h ↦ hx0 (inner_self_eq_zero.mp h)
  exact hy0 ((smul_eq_zero.mp hcomm.symm).resolve_left hxx)

end ReducingSubspace

/-! ### Section 2: Concrete Multiplier Algebra -/

section MultiplierAlgebra

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **concrete multiplier algebra** `𝒜_S` of `S : OperatorSubsystem (H →L[ℂ] H)`: the
`⋆`-subalgebra of `S.cstarClosure` consisting of operators `a` such that `a * s ∈ S` and
`star a * s ∈ S` for all `s ∈ S`. -/
def multiplierAlgebra (S : OperatorSubsystem (H →L[ℂ] H)) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {a : H →L[ℂ] H | a ∈ S.cstarClosure ∧ (∀ s ∈ S, a * s ∈ S) ∧
    (∀ s ∈ S, star a * s ∈ S)}
  mul_mem' {_ _} ha hb :=
    ⟨S.cstarClosure.mul_mem ha.1 hb.1,
     fun s hs ↦ by rw [mul_assoc]; exact ha.2.1 _ (hb.2.1 s hs),
     fun s hs ↦ by rw [star_mul, mul_assoc]; exact hb.2.2 _ (ha.2.2 s hs)⟩
  one_mem' := ⟨S.cstarClosure.one_mem, fun _ hs ↦ by simpa using hs, fun _ hs ↦ by simpa using hs⟩
  add_mem' {_ _} ha hb :=
    ⟨S.cstarClosure.add_mem ha.1 hb.1,
     fun s hs ↦ by rw [add_mul]; exact add_mem (ha.2.1 s hs) (hb.2.1 s hs),
     fun s hs ↦ by rw [star_add, add_mul]; exact add_mem (ha.2.2 s hs) (hb.2.2 s hs)⟩
  zero_mem' := ⟨S.cstarClosure.zero_mem, fun _ _ ↦ by simp [zero_mem],
    fun _ _ ↦ by simp [zero_mem]⟩
  algebraMap_mem' c :=
    ⟨S.cstarClosure.algebraMap_mem c,
     fun s hs ↦ by
       rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact S.carrier.smul_mem c hs,
     fun s hs ↦ by
       rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_assoc, one_mul]
       exact S.carrier.smul_mem _ hs⟩
  star_mem' {_} ha := ⟨StarMemClass.star_mem ha.1, ha.2.2, fun s hs ↦ by simpa using ha.2.1 s hs⟩

@[simp, grind =] theorem mem_multiplierAlgebra_iff {S : OperatorSubsystem (H →L[ℂ] H)}
    {a : H →L[ℂ] H} :
    a ∈ S.multiplierAlgebra ↔
      a ∈ S.cstarClosure ∧ (∀ s ∈ S, a * s ∈ S) ∧ (∀ s ∈ S, star a * s ∈ S) := Iff.rfl

/-- Right-multiplication characterization of `S.multiplierAlgebra`. -/
theorem mem_multiplierAlgebra_iff_right {S : OperatorSubsystem (H →L[ℂ] H)} {a : H →L[ℂ] H} :
    a ∈ S.multiplierAlgebra ↔
      a ∈ S.cstarClosure ∧ (∀ s ∈ S, s * a ∈ S) ∧ (∀ s ∈ S, s * star a ∈ S) := by
  rw [mem_multiplierAlgebra_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hl, hsl⟩ ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩,
    fun ⟨hr, hsr⟩ ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
  · simpa [star_mul] using star_mem (hsl (star s) (star_mem hs))
  · simpa [star_mul] using star_mem (hl (star s) (star_mem hs))
  · simpa [star_mul] using star_mem (hsr (star s) (star_mem hs))
  · simpa [star_mul] using star_mem (hr (star s) (star_mem hs))

/-- Two-sided multiplication characterization of `S.multiplierAlgebra`. -/
theorem mem_multiplierAlgebra_iff_two_sided {S : OperatorSubsystem (H →L[ℂ] H)} {a : H →L[ℂ] H} :
    a ∈ S.multiplierAlgebra ↔
      a ∈ S.cstarClosure ∧ (∀ s ∈ S, a * s ∈ S) ∧ (∀ s ∈ S, s * a ∈ S) := by
  rw [mem_multiplierAlgebra_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hsl s hs ↦ ?_, fun hr s hs ↦ ?_⟩
  · simpa [star_mul] using star_mem (hsl (star s) (star_mem hs))
  · simpa [star_mul] using star_mem (hr (star s) (star_mem hs))

/-- The multiplier algebra is a `⋆`-subalgebra of `S.cstarClosure`. -/
theorem multiplierAlgebra_le_cstarClosure (S : OperatorSubsystem (H →L[ℂ] H)) :
    S.multiplierAlgebra ≤ S.cstarClosure := fun _ ha ↦ ha.1

/-- Every element of `S.multiplierAlgebra` belongs to `S` (since `1 ∈ S`). -/
theorem multiplierAlgebra_subset_carrier (S : OperatorSubsystem (H →L[ℂ] H)) :
    (S.multiplierAlgebra : Set (H →L[ℂ] H)) ⊆ S := fun _ ha ↦ by
  simpa using ha.2.1 1 S.one_mem'

/-- Left multiplication by an element of `S.multiplierAlgebra` preserves `S`. -/
theorem mul_mem_of_mem_multiplierAlgebra_left {S : OperatorSubsystem (H →L[ℂ] H)}
    {a s : H →L[ℂ] H} (ha : a ∈ S.multiplierAlgebra) (hs : s ∈ S) : a * s ∈ S := ha.2.1 s hs

/-- Right multiplication by an element of `S.multiplierAlgebra` preserves `S`. -/
theorem mul_mem_of_mem_multiplierAlgebra_right {S : OperatorSubsystem (H →L[ℂ] H)}
    {a s : H →L[ℂ] H} (ha : a ∈ S.multiplierAlgebra) (hs : s ∈ S) : s * a ∈ S :=
  (mem_multiplierAlgebra_iff_two_sided.mp ha).2.2 s hs

/-- If `S` is norm-closed, then `S.multiplierAlgebra` is norm-closed. -/
theorem isClosed_multiplierAlgebra {S : OperatorSubsystem (H →L[ℂ] H)}
    (hS : IsClosed (S : Set (H →L[ℂ] H))) : IsClosed (S.multiplierAlgebra : Set (H →L[ℂ] H)) := by
  have heq : (S.multiplierAlgebra : Set (H →L[ℂ] H)) =
      (S.cstarClosure : Set (H →L[ℂ] H)) ∩
        (⋂ s ∈ (S : Set (H →L[ℂ] H)), {a | a * s ∈ S}) ∩
        (⋂ s ∈ (S : Set (H →L[ℂ] H)), {a | s * a ∈ S}) := by
    ext a
    change a ∈ S.multiplierAlgebra ↔ _
    rw [mem_multiplierAlgebra_iff_two_sided]
    simp [and_assoc]
  rw [heq]
  exact (S.isClosed_cstarClosure.inter
    (isClosed_biInter fun s _ ↦ hS.preimage (continuous_mul_const s))).inter
    (isClosed_biInter fun s _ ↦ hS.preimage (continuous_const_mul s))

/-- The concrete multiplier algebra of `S` viewed as a von Neumann algebra when `H` is
finite-dimensional. -/
def multiplierVonNeumannAlgebra [FiniteDimensional ℂ H] (S : OperatorSubsystem (H →L[ℂ] H)) :
    VonNeumannAlgebra H :=
  have _ : FiniteDimensional ℂ S.multiplierAlgebra :=
    FiniteDimensional.of_injective S.multiplierAlgebra.toSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  S.multiplierAlgebra.toVonNeumannAlgebraOfFiniteDimensional

theorem multiplierVonNeumannAlgebra_def [FiniteDimensional ℂ H]
    (S : OperatorSubsystem (H →L[ℂ] H)) :
    S.multiplierVonNeumannAlgebra.toStarSubalgebra = S.multiplierAlgebra := rfl

@[simp, grind =] theorem mem_multiplierVonNeumannAlgebra [FiniteDimensional ℂ H]
    {S : OperatorSubsystem (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ S.multiplierVonNeumannAlgebra ↔ T ∈ S.multiplierAlgebra := Iff.rfl

/-- The C⋆-algebra `S.cstarClosure` viewed as a von Neumann algebra when `H` is
finite-dimensional. -/
def cstarVonNeumannAlgebra [FiniteDimensional ℂ H] (S : OperatorSubsystem (H →L[ℂ] H)) :
    VonNeumannAlgebra H :=
  have _ : FiniteDimensional ℂ S.cstarClosure :=
    FiniteDimensional.of_injective S.cstarClosure.toSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  S.cstarClosure.toVonNeumannAlgebraOfFiniteDimensional

theorem cstarVonNeumannAlgebra_def [FiniteDimensional ℂ H]
    (S : OperatorSubsystem (H →L[ℂ] H)) :
    S.cstarVonNeumannAlgebra.toStarSubalgebra = S.cstarClosure := rfl

@[simp, grind =] theorem mem_cstarVonNeumannAlgebra [FiniteDimensional ℂ H]
    {S : OperatorSubsystem (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ S.cstarVonNeumannAlgebra ↔ T ∈ S.cstarClosure := Iff.rfl

end MultiplierAlgebra

/-! ### Section 3: Multiplicity-One Spatial Decomposition -/

section MultiplicityOne

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Multiplicity-one spatial decomposition**: if `H` is finite-dimensional and
`S : OperatorSubsystem (H →L[ℂ] H)` acts irreducibly, then `S.cstarClosure` is unitarily
equivalent to a multiplicity-one block-matrix algebra
`⨁ᵢ (B(ℂ^{αᵢ}) ⊗ I₁)`. -/
theorem exists_multiplicityOne_decomp_of_actsIrreducibly [FiniteDimensional ℂ H]
    {S : OperatorSubsystem (H →L[ℂ] H)} (hS : S.ActsIrreducibly) :
    ∃ (k : ℕ) (α : Fin k → ℕ)
      (U : H ≃ₗᵢ[ℂ] VonNeumannAlgebra.BlockHilbertSpace k α (fun _ ↦ 1)),
      (∀ i, 0 < α i) ∧
      (∀ T : H →L[ℂ] H, T ∈ S.cstarClosure ↔
        VonNeumannAlgebra.conjStarAlgEquiv U T ∈
          VonNeumannAlgebra.blockMatrixAlgebra k α (fun _ ↦ 1)) := by
  obtain ⟨k, α, n, U, hαn, hM, hComm, -⟩ :=
    VonNeumannAlgebra.exists_spatialDecomposition_of_finiteDimensional S.cstarVonNeumannAlgebra
  have hn1 : ∀ i : Fin k, n i = 1 := by
    intro i₀
    by_contra hne1
    have hn2 : 2 ≤ n i₀ := by have := (hαn i₀).2; omega
    let e0 : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) :=
      fun i ↦ EuclideanSpace.basisFun (Fin (n i)) ℂ ⟨0, (hαn i).2⟩
    let Q : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i)) :=
      fun i ↦ InnerProductSpace.rankOne ℂ (e0 i) (e0 i)
    have hQ_apply : ∀ (i : Fin k) (v : EuclideanSpace ℂ (Fin (n i))),
        Q i v = ⟪e0 i, v⟫_ℂ • e0 i := fun i v ↦ by simp [Q, InnerProductSpace.rankOne_apply]
    have hQ_e0 : ∀ i : Fin k, Q i (e0 i) = e0 i := fun i ↦ by
      rw [hQ_apply, orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (n i)) ℂ).orthonormal]
      simp
    have hQ_proj : ∀ i : Fin k, IsStarProjection (Q i) := fun i ↦ by
      refine ⟨?_, ?_⟩
      · refine ContinuousLinearMap.ext fun v ↦ ?_
        change Q i (Q i v) = Q i v
        rw [hQ_apply, hQ_apply, inner_smul_right,
          orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (n i)) ℂ).orthonormal]
        simp
      · rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
        refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
        rw [hQ_apply, hQ_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
        ring
    let P : VonNeumannAlgebra.BlockHilbertSpace k α n →L[ℂ]
        VonNeumannAlgebra.BlockHilbertSpace k α n :=
      VonNeumannAlgebra.blockDiagOp k α n (fun i ↦ (Q i).lTensor (EuclideanSpace ℂ (Fin (α i))))
    have hP_comm : P ∈ VonNeumannAlgebra.blockCommutantAlgebra k α n := ⟨Q, rfl⟩
    have hP_proj : IsStarProjection P := by
      refine ⟨?_, ?_⟩
      · change P * P = P
        rw [VonNeumannAlgebra.blockDiagOp_mul]
        congr 1; funext i
        rw [← ContinuousLinearMap.lTensor_mul, (hQ_proj i).isIdempotentElem.eq]
      · rw [isSelfAdjoint_iff, VonNeumannAlgebra.blockDiagOp_star]
        congr 1; funext i
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_lTensor,
          ← ContinuousLinearMap.star_eq_adjoint, (hQ_proj i).isSelfAdjoint.star_eq]
    let p : H →L[ℂ] H := (VonNeumannAlgebra.conjStarAlgEquiv U).symm P
    have hUp : VonNeumannAlgebra.conjStarAlgEquiv U p = P :=
      (VonNeumannAlgebra.conjStarAlgEquiv U).apply_symm_apply P
    have hp_comm : p ∈ S.cstarVonNeumannAlgebra.commutant := by
      rw [hComm p, hUp]; exact hP_comm
    have hp_proj : IsStarProjection p := hP_proj.map (VonNeumannAlgebra.conjStarAlgEquiv U).symm
    let L : Submodule ℂ H := LinearMap.range p.toLinearMap
    have hL_closed : IsClosed (L : Set H) := isClosed_range_of_isStarProjection hp_proj
    have _ : CompleteSpace L := hL_closed.completeSpace_coe
    have hL_starProj : L.starProjection = p := starProjection_range_eq_of_isStarProjection hp_proj
    have hL_red : S.IsReducingSubspace L := by
      rw [isReducingSubspace_iff_commute_starProjection, hL_starProj]
      intro s hs
      exact (VonNeumannAlgebra.mem_commutant_iff.mp hp_comm s
        (S.subset_cstarClosure hs)).symm
    let a0 : EuclideanSpace ℂ (Fin (α i₀)) :=
      EuclideanSpace.basisFun (Fin (α i₀)) ℂ ⟨0, (hαn i₀).1⟩
    let v0 : VonNeumannAlgebra.BlockHilbertSpace k α n :=
      VonNeumannAlgebra.BlockHilbertSpace.single k α n i₀ (a0 ⊗ₜ[ℂ] e0 i₀)
    have hPv0 : P v0 = v0 := by
      ext j
      rw [VonNeumannAlgebra.blockDiagOp_apply]
      by_cases hji : j = i₀
      · subst j
        rw [VonNeumannAlgebra.BlockHilbertSpace.single_apply_same,
          ContinuousLinearMap.lTensor_tmul, hQ_e0]
      · simp [v0, VonNeumannAlgebra.BlockHilbertSpace.single_apply_of_ne k α n hji]
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      have hi := congrArg (fun w : VonNeumannAlgebra.BlockHilbertSpace k α n ↦ w i₀) h0
      rw [VonNeumannAlgebra.BlockHilbertSpace.single_apply_same,
        VonNeumannAlgebra.BlockHilbertSpace.zero_apply] at hi
      have hnn := congrArg (fun z ↦ ⟪z, z⟫_ℂ) hi
      rw [TensorProduct.inner_tmul, orthonormal_iff_ite.mp
        (EuclideanSpace.basisFun (Fin (α i₀)) ℂ).orthonormal,
        orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (n i₀)) ℂ).orthonormal] at hnn
      simp at hnn
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have hmem : U.symm v0 ∈ L := ⟨U.symm v0, by
        change (VonNeumannAlgebra.conjStarAlgEquiv U).symm P (U.symm v0) = U.symm v0
        rw [VonNeumannAlgebra.conjStarAlgEquiv_symm,
          VonNeumannAlgebra.conjStarAlgEquiv_apply_apply]
        simp [hPv0]⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv0_ne (by simpa using congrArg U hmem)
    let e1 : EuclideanSpace ℂ (Fin (n i₀)) :=
      EuclideanSpace.basisFun (Fin (n i₀)) ℂ ⟨1, by omega⟩
    let v1 : VonNeumannAlgebra.BlockHilbertSpace k α n :=
      VonNeumannAlgebra.BlockHilbertSpace.single k α n i₀ (a0 ⊗ₜ[ℂ] e1)
    have hPv1 : P v1 = 0 := by
      ext j
      rw [VonNeumannAlgebra.blockDiagOp_apply, VonNeumannAlgebra.BlockHilbertSpace.zero_apply]
      by_cases hji : j = i₀
      · subst j
        rw [VonNeumannAlgebra.BlockHilbertSpace.single_apply_same,
          ContinuousLinearMap.lTensor_tmul, hQ_apply,
          orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (n _)) ℂ).orthonormal]
        simp [Fin.ext_iff]
      · simp [v1, VonNeumannAlgebra.BlockHilbertSpace.single_apply_of_ne k α n hji]
    have hv1_ne : v1 ≠ 0 := by
      intro h0
      have hi := congrArg (fun w : VonNeumannAlgebra.BlockHilbertSpace k α n ↦ w i₀) h0
      rw [VonNeumannAlgebra.BlockHilbertSpace.single_apply_same,
        VonNeumannAlgebra.BlockHilbertSpace.zero_apply] at hi
      have hnn := congrArg (fun z ↦ ⟪z, z⟫_ℂ) hi
      rw [TensorProduct.inner_tmul, orthonormal_iff_ite.mp
        (EuclideanSpace.basisFun (Fin (α i₀)) ℂ).orthonormal,
        orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (n i₀)) ℂ).orthonormal] at hnn
      simp at hnn
    have hL_ne_top : L ≠ ⊤ := by
      intro htop
      have hmem : U.symm v1 ∈ L := htop.symm ▸ trivial
      have hfix : p (U.symm v1) = U.symm v1 := by
        rw [← hL_starProj]; exact Submodule.starProjection_eq_self_iff.mpr hmem
      have hzero : p (U.symm v1) = 0 := by
        change (VonNeumannAlgebra.conjStarAlgEquiv U).symm P (U.symm v1) = 0
        rw [VonNeumannAlgebra.conjStarAlgEquiv_symm,
          VonNeumannAlgebra.conjStarAlgEquiv_apply_apply]
        simp [hPv1]
      exact hv1_ne (by simpa using congrArg U (hfix.symm.trans hzero))
    have hinj : Function.Injective (S.restrictCStarClosure L hL_red) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      apply Subtype.ext
      have hcp0 : c.1 * p = 0 := by
        ext x
        have hpx : p x ∈ L := ⟨x, rfl⟩
        have hval := congrArg (fun f : L →L[ℂ] L ↦ (f ⟨p x, hpx⟩ : H)) hc
        simpa [restrictCStarClosure_apply] using hval
      obtain ⟨A, hA⟩ := (hM c.1).mp c.2
      have hAP : VonNeumannAlgebra.conjStarAlgEquiv U c.1 * P = 0 := by
        have h := congrArg (VonNeumannAlgebra.conjStarAlgEquiv U) hcp0
        rw [map_mul, map_zero, hUp] at h
        exact h
      have hA0 : ∀ i : Fin k, A i = 0 := fun i ↦ by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        have hval := congrArg (fun T : VonNeumannAlgebra.BlockHilbertSpace k α n →L[ℂ]
            VonNeumannAlgebra.BlockHilbertSpace k α n ↦
          T (VonNeumannAlgebra.BlockHilbertSpace.single k α n i (x ⊗ₜ[ℂ] e0 i)) i) hAP
        rw [hA, VonNeumannAlgebra.blockDiagOp_mul, VonNeumannAlgebra.blockDiagOp_apply,
          VonNeumannAlgebra.BlockHilbertSpace.single_apply_same] at hval
        change ((A i).rTensor (EuclideanSpace ℂ (Fin (n i))))
          (((Q i).lTensor (EuclideanSpace ℂ (Fin (α i)))) (x ⊗ₜ[ℂ] e0 i)) = 0 at hval
        rw [ContinuousLinearMap.lTensor_tmul, hQ_e0, ContinuousLinearMap.rTensor_tmul] at hval
        have hnn := congrArg (fun z ↦ ⟪z, z⟫_ℂ) hval
        rw [TensorProduct.inner_tmul, orthonormal_iff_ite.mp
          (EuclideanSpace.basisFun (Fin (n i)) ℂ).orthonormal] at hnn
        simp only [↓reduceIte, mul_one, inner_zero_right] at hnn
        exact inner_self_eq_zero.mp hnn
      have hUc0 : VonNeumannAlgebra.conjStarAlgEquiv U c.1 = 0 := by
        rw [hA]
        have : (fun i ↦ (A i).rTensor (EuclideanSpace ℂ (Fin (n i)))) = fun _ ↦ 0 := by
          funext i; rw [hA0 i]; simp
        rw [this, VonNeumannAlgebra.blockDiagOp_zero]
      exact (VonNeumannAlgebra.conjStarAlgEquiv U).injective (by simpa using hUc0)
    have hcli : (S.restrictSubspaceCLM L hL_red).IsCompleteLinearIsometry ℂ := by
      have hfull := (S.restrictCStarClosure L hL_red).toNonUnitalStarAlgHom
        |>.isCompleteLinearIsometry_toContinuousLinearMap hinj
      intro a b X
      let Xc : Matrix (Fin a) (Fin b) S.cstarClosure :=
        X.map fun s ↦ ⟨s.1, S.subset_cstarClosure s.2⟩
      have h1 := hfull a b Xc
      have h2 := S.cstarClosure.subtype.toNonUnitalStarAlgHom
        |>.isCompleteLinearIsometry_toContinuousLinearMap Subtype.coe_injective a b Xc
      rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq] at h1 h2
      rw [CStarAlgebra.cstar_matrixNorm_eq, matrixNorm_apply, CStarAlgebra.cstar_matrixNorm_eq]
      let fL := (S.restrictCStarClosure L hL_red).toNonUnitalStarAlgHom.toContinuousLinearMap
      have hL_eq : Xc.map fL = X.map (S.restrictSubspaceCLM L hL_red) := by ext i j x; rfl
      have hH_eq : Xc.map S.cstarClosure.subtype.toNonUnitalStarAlgHom.toContinuousLinearMap =
          X.map S.subtype := by ext i j; rfl
      rw [hL_eq] at h1; rw [hH_eq] at h2
      exact h1.trans h2.symm
    exact hS L hL_red hL_ne_bot hL_ne_top hcli
  have hn_eq : n = fun _ ↦ 1 := funext hn1
  subst hn_eq
  exact ⟨k, α, U, fun i ↦ (hαn i).1, hM⟩

end MultiplicityOne

end OperatorSubsystem
