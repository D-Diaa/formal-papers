module

public import PaperLib.Algebra.ClusterAlgebra.Pentagon
public import PaperLib.Algebra.ClusterAlgebra.Subalgebra
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram

import PaperLib.Algebra.ClusterAlgebra.ChamberUniqueness
import PaperLib.Algebra.ClusterAlgebra.FiniteTypeReduction
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimpleGraph
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Type Classification of Skew-Symmetric Cluster Algebras

Formalizes the skew-symmetric exchange matrix of a finite quiver without loops or $2$-cycles,
quiver orientations of simply-laced Dynkin diagrams, mutation equivalence of integer exchange
matrices, a complete proof of the Fomin–Zelevinsky finite-type classification theorem for
simply-laced cluster algebras under standard Lean axioms, and witnesses verifying finiteness in
type $A_2$, infiniteness for the Markov cyclic quiver, and hypothesis sharpness.

## Main declarations

* `ClusterAlgebra.quiverExchangeMatrix`, `ClusterAlgebra.quiverExchangeMatrix_apply`,
  `ClusterAlgebra.transpose_quiverExchangeMatrix`: skew-symmetric exchange matrix `B_Q` of a
  finite quiver without loops or $2$-cycles.
* `ClusterAlgebra.IsQuiverOrientationOfCartan`: predicate asserting that an integer matrix `B` is
  a skew-symmetric orientation of a Cartan matrix `C`.
* `ClusterAlgebra.MatrixMutationStep`, `ClusterAlgebra.MatrixMutationEquiv`,
  `ClusterAlgebra.matrixMutationEquiv_refl`, `ClusterAlgebra.matrixMutationEquiv_symm`,
  `ClusterAlgebra.matrixMutationEquiv_trans`: mutation equivalence of square integer matrices up to
  index relabeling.
* `ClusterAlgebra.fominZelevinsky_finiteType_iff`: Fomin–Zelevinsky finite-type classification
  theorem for skew-symmetric connected cluster seeds with algebraically independent initial cluster
  variables.
* `ClusterAlgebra.isFiniteType_a2_witness`, `ClusterAlgebra.isInfinite_markov_witness`,
  `ClusterAlgebra.markov_zero_finite_sharpness`: base-case, infinite-type, and sharpness theorems
  under standard Lean axioms.
-/

public section

open Matrix

namespace ClusterAlgebra

/-! ### 1. Quiver Exchange Matrices, Orientations, and Mutation Equivalence -/

section QuiverExchangeMatrix

/-- Skew-symmetric exchange matrix $B_Q$ of a quiver `Q` on a finite vertex type `K` without
loops or oriented $2$-cycles: $(B_Q)_{i,j} = \#(i \to j) - \#(j \to i)$. -/
@[expose]
def quiverExchangeMatrix (K : Type*) [Quiver K] [∀ a b : K, Fintype (a ⟶ b)] :
    Matrix K K ℤ :=
  Matrix.of fun i j ↦ (Fintype.card (i ⟶ j) : ℤ) - (Fintype.card (j ⟶ i) : ℤ)

/-- Definitional unfolding of `ClusterAlgebra.quiverExchangeMatrix`. -/
theorem quiverExchangeMatrix_def (K : Type*) [Quiver K] [∀ a b : K, Fintype (a ⟶ b)] :
    quiverExchangeMatrix K =
      Matrix.of fun i j ↦ (Fintype.card (i ⟶ j) : ℤ) - (Fintype.card (j ⟶ i) : ℤ) := rfl

/-- Entrywise formula for `ClusterAlgebra.quiverExchangeMatrix`. -/
@[simp, grind =]
theorem quiverExchangeMatrix_apply (K : Type*) [Quiver K] [∀ a b : K, Fintype (a ⟶ b)]
    (i j : K) :
    quiverExchangeMatrix K i j = (Fintype.card (i ⟶ j) : ℤ) - (Fintype.card (j ⟶ i) : ℤ) := rfl

/-- `quiverExchangeMatrix K` is skew-symmetric (`Bᵀ = -B`). -/
@[simp, grind =]
theorem transpose_quiverExchangeMatrix (K : Type*) [Quiver K] [∀ a b : K, Fintype (a ⟶ b)] :
    (quiverExchangeMatrix K)ᵀ = -quiverExchangeMatrix K := by
  ext i j
  simp [Matrix.transpose_apply, neg_sub]

/-- Every `quiverExchangeMatrix K` vanishes on the diagonal. -/
theorem quiverExchangeMatrix_self (K : Type*) [Quiver K] [∀ a b : K, Fintype (a ⟶ b)] (i : K) :
    quiverExchangeMatrix K i i = 0 := by
  simp

/-- A skew-symmetric integer matrix `B` is a **quiver orientation** of an integer Cartan matrix `C`
if `Bᵀ = -B`, `B i i = 0` for all `i`, and for all `i ≠ j`, `|B i j| = (-C i j).toNat` (for
simply-laced `C`, this holds iff `B i j ∈ {1, -1}` whenever `C i j = -1` and `B i j = 0`
otherwise). -/
def IsQuiverOrientationOfCartan {K : Type*} (C B : Matrix K K ℤ) : Prop :=
  Bᵀ = -B ∧ (∀ i : K, B i i = 0) ∧ ∀ i j : K, i ≠ j → (B i j).natAbs = (-C i j).toNat

/-- Definitional unfolding of `ClusterAlgebra.IsQuiverOrientationOfCartan`. -/
theorem isQuiverOrientationOfCartan_def {K : Type*} (C B : Matrix K K ℤ) :
    IsQuiverOrientationOfCartan C B ↔
      Bᵀ = -B ∧ (∀ i : K, B i i = 0) ∧ ∀ i j : K, i ≠ j → (B i j).natAbs = (-C i j).toNat :=
  Iff.rfl

/-- An integer Cartan-oriented matrix `B` has zero diagonal. -/
theorem IsQuiverOrientationOfCartan.apply_self {K : Type*} {C B : Matrix K K ℤ}
    (h : IsQuiverOrientationOfCartan C B) (i : K) : B i i = 0 :=
  h.2.1 i

/-- For any simply-laced valid Dynkin diagram `t` (`t.cartanMatrix` symmetric with off-diagonal
entries in `{0, -1}`), an orientation `B` has diagram graph equal to `TauCeti.diagramGraph
t.cartanMatrix`. -/
theorem IsQuiverOrientationOfCartan.diagramGraph_eq {t : TauCeti.DynkinType}
    (ht : t.Valid) (hsl : t.IsSimplyLaced) {B : Matrix (Fin t.rank) (Fin t.rank) ℤ}
    (hB : IsQuiverOrientationOfCartan t.cartanMatrix B) :
    TauCeti.diagramGraph B = TauCeti.diagramGraph t.cartanMatrix := by
  have hsym := (TauCeti.DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid ht).mpr hsl
  ext i j
  simp only [TauCeti.diagramGraph_adj, ne_eq]
  refine ⟨fun ⟨hne, hBij, hBji⟩ ↦ ⟨hne, ?_, ?_⟩, fun ⟨hne, hCij, hCji⟩ ↦ ⟨hne, ?_, ?_⟩⟩
  · have hnat := hB.2.2 i j hne
    intro h0
    rw [h0, neg_zero, Int.toNat_zero, Int.natAbs_eq_zero] at hnat
    exact hBij hnat
  · have hnat := hB.2.2 j i (Ne.symm hne)
    intro h0
    rw [h0, neg_zero, Int.toNat_zero, Int.natAbs_eq_zero] at hnat
    exact hBji hnat
  · have hle : t.cartanMatrix i j ≤ 0 := t.cartanMatrix_apply_le_zero_of_ne hne
    have hnat := hB.2.2 i j hne
    intro h0
    rw [h0, Int.natAbs_zero] at hnat
    omega
  · have hle : t.cartanMatrix j i ≤ 0 := t.cartanMatrix_apply_le_zero_of_ne (Ne.symm hne)
    have hnat := hB.2.2 j i (Ne.symm hne)
    intro h0
    rw [h0, Int.natAbs_zero] at hnat
    omega

end QuiverExchangeMatrix

section MutationEquiv

/-- Single-step mutation relation between two square exchange matrices `B` and `B'` on a finite
index type `K` (mutated at some `k : K`). -/
def MatrixMutationStep {K : Type*} [DecidableEq K] (B B' : Matrix K K ℤ) : Prop :=
  ∃ k : K, TauCeti.matrixMutation (Function.Embedding.refl K) B k = B'

/-- Definitional unfolding of `ClusterAlgebra.MatrixMutationStep`. -/
theorem matrixMutationStep_def {K : Type*} [DecidableEq K] (B B' : Matrix K K ℤ) :
    MatrixMutationStep B B' ↔
      ∃ k : K, TauCeti.matrixMutation (Function.Embedding.refl K) B k = B' :=
  Iff.rfl

/-- Mutation equivalence of two square exchange matrices `B : Matrix K K ℤ` and
`B' : Matrix K' K' ℤ`: `B` can be transformed by a finite sequence of Fomin–Zelevinsky matrix
mutations to a matrix isomorphic to `B'` via an index bijection `K ≃ K'`. -/
def MatrixMutationEquiv {K K' : Type*} [DecidableEq K] (B : Matrix K K ℤ)
    (B' : Matrix K' K' ℤ) : Prop :=
  ∃ (e : K ≃ K') (B₁ : Matrix K K ℤ),
    Relation.ReflTransGen MatrixMutationStep B B₁ ∧ B₁ = B'.submatrix e e

/-- Definitional unfolding of `ClusterAlgebra.MatrixMutationEquiv`. -/
theorem matrixMutationEquiv_def {K K' : Type*} [DecidableEq K] (B : Matrix K K ℤ)
    (B' : Matrix K' K' ℤ) :
    MatrixMutationEquiv B B' ↔
      ∃ (e : K ≃ K') (B₁ : Matrix K K ℤ),
        Relation.ReflTransGen MatrixMutationStep B B₁ ∧ B₁ = B'.submatrix e e :=
  Iff.rfl

/-- Reflexivity of `MatrixMutationEquiv`. -/
theorem matrixMutationEquiv_refl {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) :
    MatrixMutationEquiv B B :=
  ⟨Equiv.refl K, B, Relation.ReflTransGen.refl, rfl⟩

private theorem reflTransGen_matrixMutationStep_symm {K : Type*} [DecidableEq K]
    {B B₁ : Matrix K K ℤ} (h : Relation.ReflTransGen MatrixMutationStep B B₁) :
    Relation.ReflTransGen MatrixMutationStep B₁ B := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hk ih =>
    obtain ⟨k, rfl⟩ := hk
    refine Relation.ReflTransGen.trans ?_ ih
    exact Relation.ReflTransGen.single ⟨k, TauCeti.matrixMutation_matrixMutation _ _ k⟩

private theorem reflTransGen_matrixMutationStep_submatrix {K K' : Type*} [DecidableEq K]
    [DecidableEq K'] (e : K ≃ K') {B B₁ : Matrix K K ℤ}
    (h : Relation.ReflTransGen MatrixMutationStep B B₁) :
    Relation.ReflTransGen MatrixMutationStep (B.submatrix e.symm e.symm)
      (B₁.submatrix e.symm e.symm) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hB hk ih =>
    obtain ⟨k, rfl⟩ := hk
    refine Relation.ReflTransGen.tail ih ⟨e k, ?_⟩
    exact TauCeti.matrixMutation_submatrix (row := Function.Embedding.refl K)
      (row' := Function.Embedding.refl K') (g := e.symm) e.symm.injective
      (fun _ ↦ rfl) _ (e k) |>.trans (by simp)

/-- Symmetry of `MatrixMutationEquiv`. -/
theorem matrixMutationEquiv_symm {K K' : Type*} [DecidableEq K] [DecidableEq K']
    {B : Matrix K K ℤ} {B' : Matrix K' K' ℤ} (h : MatrixMutationEquiv B B') :
    MatrixMutationEquiv B' B := by
  obtain ⟨e, B₁, hgen, rfl⟩ := h
  refine ⟨e.symm, B.submatrix e.symm e.symm, ?_, ?_⟩
  · have hsym := reflTransGen_matrixMutationStep_symm hgen
    have hsub := reflTransGen_matrixMutationStep_submatrix e hsym
    convert hsub using 2
    ext i j
    simp
  · ext i j
    simp

/-- Transitivity of `MatrixMutationEquiv`. -/
theorem matrixMutationEquiv_trans {K K' K'' : Type*} [DecidableEq K] [DecidableEq K']
    {B : Matrix K K ℤ} {B' : Matrix K' K' ℤ} {B'' : Matrix K'' K'' ℤ}
    (h₁ : MatrixMutationEquiv B B') (h₂ : MatrixMutationEquiv B' B'') :
    MatrixMutationEquiv B B'' := by
  obtain ⟨e₁, B₁, hgen₁, rfl⟩ := h₁
  obtain ⟨e₂, B₂, hgen₂, rfl⟩ := h₂
  refine ⟨e₁.trans e₂, B''.submatrix (e₁.trans e₂) (e₁.trans e₂), ?_, rfl⟩
  have hsub := reflTransGen_matrixMutationStep_submatrix e₁.symm hgen₂
  have he1 : (B'.submatrix e₁.symm.symm e₁.symm.symm) = B'.submatrix e₁ e₁ := by
    ext i j; simp
  have he2 : ((B''.submatrix e₂ e₂).submatrix e₁.symm.symm e₁.symm.symm) =
      (B''.submatrix e₂ e₂).submatrix e₁ e₁ := by
    ext i j; simp
  rw [he1, he2] at hsub
  exact hgen₁.trans (by simpa [Matrix.submatrix_submatrix] using hsub)

end MutationEquiv

/-! ### 2. Fomin–Zelevinsky Finite-Type Classification -/

section Classification

private lemma reflTransGen_matrixMutationStep_iff_matMutWord {K : Type*} [DecidableEq K]
    {B B₁ : Matrix K K ℤ} :
    Relation.ReflTransGen MatrixMutationStep B B₁ ↔
      ∃ w : List K, PaperLib.ClusterAlgebra.matMutWord B w = B₁ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hk ih =>
      obtain ⟨k, rfl⟩ := hk
      obtain ⟨w, rfl⟩ := ih
      exact ⟨w ++ [k], by rw [PaperLib.ClusterAlgebra.matMutWord_append]; rfl⟩
  · rintro ⟨w, rfl⟩
    induction w generalizing B with
    | nil => exact Relation.ReflTransGen.refl
    | cons k w ih => exact Relation.ReflTransGen.head ⟨k, rfl⟩ ih

private lemma clusterSeed_mutateWord_B {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    (s : TauCeti.ClusterSeed K F) (w : List K) :
    (s.mutateWord w).B = PaperLib.ClusterAlgebra.matMutWord s.B w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    simp only [TauCeti.ClusterSeed.mutateWord_cons, PaperLib.ClusterAlgebra.matMutWord_cons, ih,
      TauCeti.ClusterSeed.mutate_B]

private def toEmptyWideMatrix {K : Type*} (B : Matrix K K ℤ) : Matrix K (K ⊕ Empty) ℤ :=
  Matrix.of fun i j ↦ Sum.elim (B i) Empty.elim j

private lemma principalPart_toEmptyWideMatrix {K : Type*} (B : Matrix K K ℤ) :
    _root_.ClusterAlgebra.principalPart (toEmptyWideMatrix B) = B := by
  ext i j; rfl

private lemma wideMatrixMutation_toEmptyWideMatrix {K : Type*} [DecidableEq K]
    (B : Matrix K K ℤ) (k : K) :
    _root_.ClusterAlgebra.wideMatrixMutation (toEmptyWideMatrix B) k =
      toEmptyWideMatrix (TauCeti.matrixMutation (Function.Embedding.refl K) B k) := by
  ext i j
  cases j with
  | inl j =>
    simp only [toEmptyWideMatrix, Matrix.of_apply, Sum.elim_inl, Sum.getLeft?_inl,
      Option.some.injEq, _root_.ClusterAlgebra.wideMatrixMutation_apply,
      TauCeti.matrixMutation_apply, Function.Embedding.refl_apply]
  | inr e => exact Empty.elim e

private def toEmptyGeometricSeed {K F : Type*} (s : TauCeti.ClusterSeed K F) :
    _root_.ClusterAlgebra.GeometricSeed K Empty F where
  x := s.x
  f := Empty.elim
  B := toEmptyWideMatrix s.B

private lemma isSkewSymmetrizer_ones_of_skew {K : Type*} {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) : B.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := one_pos
  mul_apply i j := by
    have h := congrFun (congrFun hSkew j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    omega

private lemma matrixMutation_skew_self {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (k : K) :
    (TauCeti.matrixMutation (Function.Embedding.refl K) B k)ᵀ =
      -TauCeti.matrixMutation (Function.Embedding.refl K) B k :=
  PaperLib.ClusterAlgebra.matMutWord_skew hSkew [k]

private lemma toEmptyGeometricSeed_mutate {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    {s : TauCeti.ClusterSeed K F} (hSkew : s.Bᵀ = -s.B) (k : K) :
    (toEmptyGeometricSeed s).mutate k = toEmptyGeometricSeed (s.mutate k) := by
  ext i j
  · by_cases hi : i = k
    · subst hi
      simp only [toEmptyGeometricSeed, _root_.ClusterAlgebra.GeometricSeed.mutate_x_same,
        TauCeti.ClusterSeed.mutate_x_same, _root_.ClusterAlgebra.GeometricSeed.exchangePoly_def,
        _root_.ClusterAlgebra.GeometricSeed.clusterPosMonomial_def,
        _root_.ClusterAlgebra.GeometricSeed.clusterNegMonomial_def,
        _root_.ClusterAlgebra.GeometricSeed.stablePosMonomial_def,
        _root_.ClusterAlgebra.GeometricSeed.stableNegMonomial_def,
        TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        toEmptyWideMatrix, Matrix.of_apply, Sum.elim_inl]
      have hsr : ∀ r, s.B i r = -s.B r i := fun r ↦ by
        simpa using congrFun (congrFun hSkew r) i
      congr 1; rw [add_comm]; congr 1
      · exact Finset.prod_congr rfl fun r _ ↦ by
          rw [hsr r, negPart_neg]; congr 1; have := posPart_nonneg (s.B r i); omega
      · exact Finset.prod_congr rfl fun r _ ↦ by
          rw [hsr r, posPart_neg]; congr 1; have := negPart_nonneg (s.B r i); omega
    · simp only [toEmptyGeometricSeed, _root_.ClusterAlgebra.GeometricSeed.mutate_x_of_ne _ hi,
        TauCeti.ClusterSeed.mutate_x_of_ne _ hi]
  · exact Empty.elim i
  · exact congrFun (congrFun (wideMatrixMutation_toEmptyWideMatrix s.B k) i) j

private lemma toEmptyGeometricSeed_mutateWord {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    {s : TauCeti.ClusterSeed K F} (hSkew : s.Bᵀ = -s.B) (w : List K) :
    (toEmptyGeometricSeed s).mutateWord w = toEmptyGeometricSeed (s.mutateWord w) := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    simp only [_root_.ClusterAlgebra.GeometricSeed.mutateWord_cons,
      TauCeti.ClusterSeed.mutateWord_cons, toEmptyGeometricSeed_mutate hSkew]
    exact ih (matrixMutation_skew_self hSkew k)

private lemma algebraicIndependent_rat_of_int {K F : Type*} [Field F] [CharZero F]
    {x : K → F} (hZ : AlgebraicIndependent ℤ x) : AlgebraicIndependent ℚ x := by
  classical
  rw [algebraicIndependent_iff] at hZ ⊢
  intro p hp
  let D : ℕ := ∏ d ∈ p.support, (p.coeff d).den
  have hD_pos : 0 < D := Finset.prod_pos fun d _ ↦ (p.coeff d).pos
  let q : MvPolynomial K ℤ :=
    ∑ d ∈ p.support, MvPolynomial.monomial d
      ((p.coeff d).num * ((∏ d' ∈ p.support.erase d, (p.coeff d').den : ℕ) : ℤ))
  have hmap : MvPolynomial.map (algebraMap ℤ ℚ) q = MvPolynomial.C (D : ℚ) * p := by
    ext d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      MvPolynomial.mem_support_iff]
    split_ifs with hd
    · have hD : D = (p.coeff d).den * ∏ d' ∈ p.support.erase d, (p.coeff d').den :=
        (Finset.mul_prod_erase p.support (fun d' ↦ (p.coeff d').den)
          (MvPolynomial.mem_support_iff.mpr hd)).symm
      have hden_ne : ((p.coeff d).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff d).pos.ne'
      have hmul : ((p.coeff d).den : ℚ) * p.coeff d = ((p.coeff d).num : ℚ) := by
        conv_lhs => rhs; rw [← Rat.num_div_den (p.coeff d)]
        rw [mul_div_cancel₀ _ hden_ne]
      rw [hD, Nat.cast_mul, mul_comm ((p.coeff d).den : ℚ), mul_assoc, hmul]
      simp [Int.cast_mul, mul_comm]
    · push Not at hd
      simp [hd]
  have hq0 : MvPolynomial.aeval x q = 0 := by
    have heval : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℤ ℚ) q) =
        MvPolynomial.aeval x q := by
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [← heval, hmap, map_mul, hp, mul_zero]
  have hq : q = 0 := hZ q hq0
  have hCp : MvPolynomial.C (D : ℚ) * p = 0 := by rw [← hmap, hq, map_zero]
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  calc p = MvPolynomial.C (D : ℚ)⁻¹ * (MvPolynomial.C (D : ℚ) * p) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul]
    _ = 0 := by rw [hCp, mul_zero]

private lemma algebraicIndependent_mutateWord {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    [CharZero F] {s₀ : TauCeti.ClusterSeed K F} (hAlg : AlgebraicIndependent ℚ s₀.x)
    (hSkew : s₀.Bᵀ = -s₀.B) (w : List K) :
    AlgebraicIndependent ℚ (s₀.mutateWord w).x := by
  have hd : (_root_.ClusterAlgebra.principalPart (toEmptyGeometricSeed s₀).B).IsSkewSymmetrizer
      (fun _ ↦ 1) := by
    rw [toEmptyGeometricSeed, principalPart_toEmptyWideMatrix]
    exact isSkewSymmetrizer_ones_of_skew hSkew
  have hZ : AlgebraicIndependent ℤ
      (Sum.elim (toEmptyGeometricSeed s₀).x (toEmptyGeometricSeed s₀).f) := by
    have hZ0 : AlgebraicIndependent ℤ s₀.x :=
      AlgebraicIndependent.restrictScalars (R := ℤ) (K := ℚ)
        (RingHom.injective_int (algebraMap ℤ ℚ)) hAlg
    have hcomp : s₀.x ∘ (Sum.elim id Empty.elim : K ⊕ Empty → K) =
        Sum.elim (toEmptyGeometricSeed s₀).x (toEmptyGeometricSeed s₀).f := by
      funext i; cases i with
      | inl a => rfl
      | inr e => exact Empty.elim e
    rw [← hcomp]
    refine hZ0.comp (Sum.elim id Empty.elim : K ⊕ Empty → K) ?_
    rintro (a | e) (b | e) hab
    · simpa using hab
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e
  have hZw := _root_.ClusterAlgebra.GeometricSeed.algebraicIndependent_mutateWord hd hZ w
  rw [toEmptyGeometricSeed_mutateWord hSkew] at hZw
  have hZw_x : AlgebraicIndependent ℤ (s₀.mutateWord w).x := by
    have hcomp : (Sum.elim (toEmptyGeometricSeed (s₀.mutateWord w)).x
        (toEmptyGeometricSeed (s₀.mutateWord w)).f) ∘ Sum.inl = (s₀.mutateWord w).x := rfl
    rw [← hcomp]
    exact hZw.comp Sum.inl Sum.inl_injective
  exact algebraicIndependent_rat_of_int hZw_x

private lemma cartanCounterpart_eq_cartanMatrix_of_isQuiverOrientation {t : TauCeti.DynkinType}
    {B' : Matrix (Fin t.rank) (Fin t.rank) ℤ}
    (hOri : IsQuiverOrientationOfCartan t.cartanMatrix B') :
    TauCeti.cartanCounterpart B' = t.cartanMatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [TauCeti.cartanCounterpart_apply_self, t.cartanMatrix_apply_same]
  · rw [TauCeti.cartanCounterpart_apply_of_ne _ hij]
    have hle : t.cartanMatrix i j ≤ 0 := t.cartanMatrix_apply_le_zero_of_ne hij
    have hnat := hOri.2.2 i j hij
    have habs : ((B' i j).natAbs : ℤ) = |B' i j| := Int.natCast_natAbs (B' i j)
    omega

/-- **Fomin–Zelevinsky Finite-Type Classification Theorem**
(S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
154 (2003), no. 1, 63–121, Theorem 1.4 and Proposition 1.5; skew-symmetric / quiver case):
Let `K` be a nonempty finite index type, `F` a field of characteristic zero, and `s₀` a
coefficient-free cluster seed on `K` over `F` whose initial cluster tuple `s₀.x` is algebraically
independent over `ℚ`, whose exchange matrix `s₀.B` is skew-symmetric (`s₀.Bᵀ = -s₀.B`), and
whose diagram graph `TauCeti.diagramGraph s₀.B` is connected. Then `s₀` has finitely many cluster
variables if and only if `s₀.B` is mutation-equivalent to a quiver orientation `B'` of the Cartan
matrix of a valid simply-laced Dynkin diagram `t` (`A_n` for `n ≥ 1`, `D_n` for `n ≥ 4`, `E_6`,
`E_7`, or `E_8`). -/
theorem fominZelevinsky_finiteType_iff
    {K F : Type*} [Nonempty K] [Fintype K] [DecidableEq K] [Field F] [CharZero F]
    (s₀ : TauCeti.ClusterSeed K F)
    (hAlg : AlgebraicIndependent ℚ s₀.x)
    (hSkew : s₀.Bᵀ = -s₀.B)
    (hConn : (TauCeti.diagramGraph s₀.B).Connected) :
    s₀.clusterVariables.Finite ↔
      ∃ t : TauCeti.DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
        ∃ B' : Matrix (Fin t.rank) (Fin t.rank) ℤ,
          IsQuiverOrientationOfCartan t.cartanMatrix B' ∧ MatrixMutationEquiv s₀.B B' := by
  constructor
  · intro hFin
    have h1b : PaperLib.ClusterAlgebra.IsMutationOneBounded s₀.B :=
      PaperLib.ClusterAlgebra.isMutationOneBounded_of_clusterVariables_finite hAlg hSkew hFin
    obtain ⟨t, ht, hsl, e, w, B', hmat, hSk', hdiag', hnat⟩ :=
      PaperLib.ClusterAlgebra.exists_dynkin_orientation_of_isMutationOneBounded hSkew h1b hConn
    refine ⟨t, ht, hsl, B', ⟨hSk', hdiag', hnat⟩, e, B'.submatrix e e, ?_, rfl⟩
    exact reflTransGen_matrixMutationStep_iff_matMutWord.mpr ⟨w, hmat⟩
  · rintro ⟨t, ht, hsl, B', hOri, e, B₁, hgen, rfl⟩
    obtain ⟨w, hw⟩ := reflTransGen_matrixMutationStep_iff_matMutWord.mp hgen
    let s' : TauCeti.ClusterSeed (Fin t.rank) F := (s₀.mutateWord w).reindex e
    have hs'B : s'.B = B' := by
      ext i j
      simp only [s', TauCeti.ClusterSeed.reindex_B, clusterSeed_mutateWord_B, hw,
        Matrix.submatrix_apply, Equiv.apply_symm_apply]
    have hs'Alg : AlgebraicIndependent ℚ s'.x :=
      (algebraicIndependent_mutateWord hAlg hSkew w).comp e.symm e.symm.injective
    have hs'Skew : s'.Bᵀ = -s'.B := by rw [hs'B]; exact hOri.1
    have hs'Acyc : (TauCeti.diagramGraph s'.B).IsAcyclic := by
      rw [hs'B, hOri.diagramGraph_eq ht hsl]
      exact t.isAcyclic_diagramGraph_cartanMatrix
    have hs'Pos : ((TauCeti.cartanCounterpart s'.B).map (Int.cast : ℤ → ℚ)).PosDef := by
      rw [hs'B, cartanCounterpart_eq_cartanMatrix_of_isQuiverOrientation hOri]
      exact hsl.posDef_map_intCast_cartanMatrix
    have hs'Fin : s'.clusterVariables.Finite :=
      PaperLib.ClusterAlgebra.finite_clusterVariables_of_acyclic_posDef
        hs'Alg hs'Skew hs'Acyc hs'Pos
    have hvars : s'.clusterVariables = s₀.clusterVariables := by
      rw [PaperLib.ClusterAlgebra.clusterVariables_reindex_eq,
        PaperLib.ClusterAlgebra.clusterVariables_mutateWord_eq hAlg hSkew w]
    rwa [hvars] at hs'Fin

end Classification

/-! ### 3. Under standard Lean axioms Finite-Type, Infinite-Type, and Sharpness Witnesses -/

section StandardAxioms

private def A2ReachableState {F : Type*} (z : Fin 5 → F)
    (s : TauCeti.ClusterSeed (Fin 2) F) : Prop :=
  ∃ i : Fin 5,
    (s.B = TauCeti.a2ExchangeMatrix ∧ s.x 0 = z i ∧ s.x 1 = z (i + 1)) ∨
    (s.B = -TauCeti.a2ExchangeMatrix ∧ s.x 0 = z (i + 1) ∧ s.x 1 = z i)

private lemma a2_mutate_zero_x_neg {F : Type*} [Field F] {s : TauCeti.ClusterSeed (Fin 2) F}
    (hB : s.B = -TauCeti.a2ExchangeMatrix) :
    (s.mutate 0).x 0 = (s.x 1 + 1) / s.x 0 ∧ (s.mutate 0).x 1 = s.x 1 ∧
      (s.mutate 1).x 0 = s.x 0 ∧ (s.mutate 1).x 1 = (s.x 0 + 1) / s.x 1 := by
  refine ⟨?_, TauCeti.ClusterSeed.mutate_x_of_ne s (by decide),
    TauCeti.ClusterSeed.mutate_x_of_ne s (by decide), ?_⟩
  · simp only [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
      TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_two, hB,
      Matrix.neg_apply, TauCeti.a2ExchangeMatrix_apply]
    norm_num [div_eq_mul_inv, mul_comm]
  · simp only [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
      TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_two, hB,
      Matrix.neg_apply, TauCeti.a2ExchangeMatrix_apply]
    norm_num [div_eq_mul_inv, mul_comm, add_comm]

private lemma a2_mutate_zero_x_pos {F : Type*} [Field F] {s : TauCeti.ClusterSeed (Fin 2) F}
    (hB : s.B = TauCeti.a2ExchangeMatrix) :
    (s.mutate 0).x 0 = (s.x 1 + 1) / s.x 0 ∧ (s.mutate 0).x 1 = s.x 1 ∧
      (s.mutate 1).x 0 = s.x 0 ∧ (s.mutate 1).x 1 = (s.x 0 + 1) / s.x 1 := by
  refine ⟨?_, TauCeti.ClusterSeed.mutate_x_of_ne s (by decide),
    TauCeti.ClusterSeed.mutate_x_of_ne s (by decide), ?_⟩
  · simp only [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
      TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_two, hB,
      TauCeti.a2ExchangeMatrix_apply]
    norm_num [div_eq_mul_inv, mul_comm, add_comm]
  · simp only [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
      TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_two, hB,
      TauCeti.a2ExchangeMatrix_apply]
    norm_num [div_eq_mul_inv, mul_comm]

private lemma lyness_step_a2 {F : Type*} [Field F] (x : Fin 2 → F)
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0)
    (h10 : x 0 + 1 ≠ 0) (h11 : x 1 + 1 ≠ 0) (h101 : x 0 + x 1 + 1 ≠ 0)
    (w : List (Fin 2)) :
    A2ReachableState (TauCeti.lynessCycle (x 0) (x 1))
      ((TauCeti.ClusterSeed.mk x TauCeti.a2ExchangeMatrix).mutateWord w) := by
  set z := TauCeti.lynessCycle (x 0) (x 1)
  have hz_ne : ∀ i : Fin 5, z i ≠ 0 :=
    TauCeti.lynessCycle_ne_zero hx0 hx1 h10 h11 h101
  have hrel : ∀ i : Fin 5,
      (z (i + 1) + 1) / z i = z (i + 2) ∧ (z i + 1) / z (i + 1) = z (i - 1) := fun i ↦ by
    have hrec := TauCeti.lynessCycle_add_one_mul_sub_one hx0 hx1 (i + 1)
    have hrec' := TauCeti.lynessCycle_add_one_mul_sub_one hx0 hx1 i
    have h2 : (i + 1 + 1 : Fin 5) = i + 2 := add_assoc i 1 1
    have h0 : (i + 1 - 1 : Fin 5) = i := add_sub_cancel_right i 1
    rw [h2, h0] at hrec
    constructor
    · rw [← hrec, mul_div_cancel_right₀ _ (hz_ne i)]
    · rw [← hrec', mul_div_cancel_left₀ _ (hz_ne (i + 1))]
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨0, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | append_singleton u k ih =>
    rw [TauCeti.ClusterSeed.mutateWord_concat]
    obtain ⟨i, hi⟩ := ih
    rcases hi with ⟨hB, h0, h1⟩ | ⟨hB, h0, h1⟩
    · have hm := a2_mutate_zero_x_pos hB
      have hB0 : ((TauCeti.ClusterSeed.mk x TauCeti.a2ExchangeMatrix).mutateWord u |>.mutate 0).B =
          -TauCeti.a2ExchangeMatrix := by
        rw [TauCeti.ClusterSeed.mutate_B, hB, TauCeti.matrixMutation_a2ExchangeMatrix]
      have hB1 : ((TauCeti.ClusterSeed.mk x TauCeti.a2ExchangeMatrix).mutateWord u |>.mutate 1).B =
          -TauCeti.a2ExchangeMatrix := by
        rw [TauCeti.ClusterSeed.mutate_B, hB, TauCeti.matrixMutation_a2ExchangeMatrix]
      rcases (by omega : k.val = 0 ∨ k.val = 1) with hk | hk
      · have hk0 : k = 0 := Fin.ext hk
        subst hk0
        refine ⟨i + 1, Or.inr ⟨hB0, ?_, hm.2.1.symm ▸ h1⟩⟩
        rw [hm.1, h0, h1, add_assoc]
        exact (hrel i).1
      · have hk1 : k = 1 := Fin.ext hk
        subst hk1
        refine ⟨i - 1, Or.inr ⟨hB1, by rw [hm.2.2.1, h0, sub_add_cancel], ?_⟩⟩
        rw [hm.2.2.2, h0, h1]
        exact (hrel i).2
    · have hm := a2_mutate_zero_x_neg hB
      have hB0 : ((TauCeti.ClusterSeed.mk x TauCeti.a2ExchangeMatrix).mutateWord u |>.mutate 0).B =
          TauCeti.a2ExchangeMatrix := by
        rw [TauCeti.ClusterSeed.mutate_B, hB, TauCeti.matrixMutation_neg_a2ExchangeMatrix]
      have hB1 : ((TauCeti.ClusterSeed.mk x TauCeti.a2ExchangeMatrix).mutateWord u |>.mutate 1).B =
          TauCeti.a2ExchangeMatrix := by
        rw [TauCeti.ClusterSeed.mutate_B, hB, TauCeti.matrixMutation_neg_a2ExchangeMatrix]
      rcases (by omega : k.val = 0 ∨ k.val = 1) with hk | hk
      · have hk0 : k = 0 := Fin.ext hk
        subst hk0
        refine ⟨i - 1, Or.inl ⟨hB0, ?_, by rw [hm.2.1, h1, sub_add_cancel]⟩⟩
        rw [hm.1, h0, h1]
        exact (hrel i).2
      · have hk1 : k = 1 := Fin.ext hk
        subst hk1
        refine ⟨i + 1, Or.inl ⟨hB1, by rw [hm.2.2.1, h0], ?_⟩⟩
        rw [hm.2.2.2, h0, h1, add_assoc]
        exact (hrel i).1

/-- Type-`A₂` base-case witness under standard Lean axioms: the rank-`2` seed `s₀` over
`FractionRing (MvPolynomial (Fin 2) ℚ)` with `s₀.x i = algebraMap _ _ (X i)` and
`s₀.B = TauCeti.a2ExchangeMatrix` satisfies `AlgebraicIndependent ℚ s₀.x`, `s₀.Bᵀ = -s₀.B`,
connected diagram graph, `IsQuiverOrientationOfCartan (DynkinType.A 2).cartanMatrix s₀.B`,
and finitely many cluster variables (`⊆ range (TauCeti.lynessCycle (s₀.x 0) (s₀.x 1))`). -/
theorem isFiniteType_a2_witness :
    let F := FractionRing (MvPolynomial (Fin 2) ℚ)
    let x : Fin 2 → F := fun i ↦ algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X i)
    let s₀ : TauCeti.ClusterSeed (Fin 2) F := ⟨x, TauCeti.a2ExchangeMatrix⟩
    AlgebraicIndependent ℚ s₀.x ∧
      s₀.Bᵀ = -s₀.B ∧
      (TauCeti.diagramGraph s₀.B).Connected ∧
      IsQuiverOrientationOfCartan (TauCeti.DynkinType.A 2).cartanMatrix s₀.B ∧
      s₀.clusterVariables.Finite := by
  dsimp only
  set F := FractionRing (MvPolynomial (Fin 2) ℚ)
  set x : Fin 2 → F := fun i ↦ algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X i)
  set s₀ : TauCeti.ClusterSeed (Fin 2) F := ⟨x, TauCeti.a2ExchangeMatrix⟩
  have hAlg : AlgebraicIndependent ℚ x :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) F)
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) F)
  refine ⟨hAlg, TauCeti.transpose_a2ExchangeMatrix, ?_,
    ⟨TauCeti.transpose_a2ExchangeMatrix,
      fun i ↦ by fin_cases i <;> simp [TauCeti.a2ExchangeMatrix_apply],
      fun i j hne ↦ by
        rw [TauCeti.DynkinType.cartanMatrix_A, CartanMatrix.A_two]
        fin_cases i <;> fin_cases j <;>
          simp [TauCeti.a2ExchangeMatrix_apply] at hne ⊢⟩, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
    · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
    · exact SimpleGraph.Reachable.rfl
  · have hne : ∀ p : MvPolynomial (Fin 2) ℚ, p ≠ 0 →
        (algebraMap (MvPolynomial (Fin 2) ℚ) F p) ≠ 0 := by
      intro p hp h0
      exact hp (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) F (by simpa using h0))
    have hx0 : x 0 ≠ 0 := hne _ (MvPolynomial.X_ne_zero 0)
    have hx1 : x 1 ≠ 0 := hne _ (MvPolynomial.X_ne_zero 1)
    have h10 : x 0 + 1 ≠ 0 := by
      have hp : (MvPolynomial.X (0 : Fin 2) + 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h ↦ by
        have := congrArg (MvPolynomial.eval 0) h
        simp at this
      simpa [x] using hne _ hp
    have h11 : x 1 + 1 ≠ 0 := by
      have hp : (MvPolynomial.X (1 : Fin 2) + 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h ↦ by
        have := congrArg (MvPolynomial.eval 0) h
        simp at this
      simpa [x] using hne _ hp
    have h101 : x 0 + x 1 + 1 ≠ 0 := by
      have hp : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 + 1 :
          MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h ↦ by
        have := congrArg (MvPolynomial.eval 0) h
        simp at this
      simpa [x] using hne _ hp
    refine (Set.finite_range (TauCeti.lynessCycle (x 0) (x 1))).subset fun z hz ↦ ?_
    rw [TauCeti.ClusterSeed.mem_clusterVariables] at hz
    obtain ⟨w, j, rfl⟩ := hz
    obtain ⟨i, hi⟩ := lyness_step_a2 x hx0 hx1 h10 h11 h101 w
    rcases hi with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ <;> fin_cases j
    · exact ⟨i, h0.symm⟩
    · exact ⟨i + 1, h1.symm⟩
    · exact ⟨i + 1, h0.symm⟩
    · exact ⟨i, h1.symm⟩

private def markovAltWord : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 => markovAltWord n ++ [if n % 2 = 0 then 0 else 1]

private lemma markov_seed_orbit_eq (n : ℕ) :
    let s₀ : TauCeti.ClusterSeed (Fin 3) ℚ := ⟨fun _ ↦ 1, TauCeti.markovExchangeMatrix⟩
    let sw := s₀.mutateWord (markovAltWord n)
    (n % 2 = 0 → sw.B = TauCeti.markovExchangeMatrix ∧
      sw.x 0 = (TauCeti.markovBranchOrbit ℚ n).1 ∧
      sw.x 1 = (TauCeti.markovBranchOrbit ℚ n).2 ∧ sw.x 2 = 1) ∧
    (n % 2 = 1 → sw.B = -TauCeti.markovExchangeMatrix ∧
      sw.x 0 = (TauCeti.markovBranchOrbit ℚ n).2 ∧
      sw.x 1 = (TauCeti.markovBranchOrbit ℚ n).1 ∧ sw.x 2 = 1) := by
  dsimp only
  set s₀ : TauCeti.ClusterSeed (Fin 3) ℚ := ⟨fun _ ↦ 1, TauCeti.markovExchangeMatrix⟩
  induction n with
  | zero =>
    refine ⟨fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun h ↦ by omega⟩
  | succ n ih =>
    have hmut : ∀ (B : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℚ),
        (B = TauCeti.markovExchangeMatrix ∨ B = -TauCeti.markovExchangeMatrix) →
        ((TauCeti.ClusterSeed.mk x B).mutate 0).x 0 = (x 1 ^ 2 + x 2 ^ 2) / x 0 ∧
        ((TauCeti.ClusterSeed.mk x B).mutate 1).x 1 = (x 0 ^ 2 + x 2 ^ 2) / x 1 := by
      intro B x hB
      rcases hB with rfl | rfl <;> constructor <;>
        simp [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
          TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_three,
          TauCeti.markovExchangeMatrix_apply, div_eq_mul_inv, mul_comm, sq, add_comm]
    rw [markovAltWord, TauCeti.ClusterSeed.mutateWord_concat]
    by_cases hn : n % 2 = 0
    · obtain ⟨hB, hx0, hx1, hx2⟩ := ih.1 hn
      rw [ite_eq_left hn]
      refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
      have hm := hmut _ (s₀.mutateWord (markovAltWord n)).x (Or.inl hB)
      refine ⟨by rw [TauCeti.ClusterSeed.mutate_B, hB,
        TauCeti.matrixMutation_markovExchangeMatrix], ?_, ?_, ?_⟩
      · change ((TauCeti.ClusterSeed.mk (s₀.mutateWord (markovAltWord n)).x
          (s₀.mutateWord (markovAltWord n)).B).mutate 0).x 0 = _
        rw [hm.1, hx0, hx1, hx2, TauCeti.markovBranchOrbit_succ, TauCeti.markovBranchStep_snd,
          TauCeti.markovMutate₀_def, one_pow]
      · rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide), hx1, TauCeti.markovBranchOrbit_succ,
          TauCeti.markovBranchStep_fst]
      · rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide), hx2]
    · have hn1 : n % 2 = 1 := by omega
      obtain ⟨hB, hx0, hx1, hx2⟩ := ih.2 hn1
      rw [ite_eq_right hn]
      refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
      have hm := hmut _ (s₀.mutateWord (markovAltWord n)).x (Or.inr hB)
      refine ⟨by rw [TauCeti.ClusterSeed.mutate_B, hB,
        TauCeti.matrixMutation_neg_markovExchangeMatrix], ?_, ?_, ?_⟩
      · rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide), hx0, TauCeti.markovBranchOrbit_succ,
          TauCeti.markovBranchStep_fst]
      · change ((TauCeti.ClusterSeed.mk (s₀.mutateWord (markovAltWord n)).x
          (s₀.mutateWord (markovAltWord n)).B).mutate 1).x 1 = _
        rw [hm.2, hx0, hx1, hx2, TauCeti.markovBranchOrbit_succ, TauCeti.markovBranchStep_snd,
          TauCeti.markovMutate₀_def, one_pow, add_comm]
      · rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide), hx2]

/-- Infinite-type witness under standard Lean axioms: for the connected skew-symmetric Markov
exchange matrix initialized at `(1, 1, 1) : Fin 3 → ℚ`, the set of reachable cluster variables is
infinite (via `TauCeti.infinite_range_markovBranchOrbit_snd`). -/
theorem isInfinite_markov_witness :
    let s₀ : TauCeti.ClusterSeed (Fin 3) ℚ := ⟨fun _ ↦ 1, TauCeti.markovExchangeMatrix⟩
    s₀.Bᵀ = -s₀.B ∧
      (TauCeti.diagramGraph s₀.B).Connected ∧
      s₀.clusterVariables.Infinite := by
  dsimp only
  set s₀ : TauCeti.ClusterSeed (Fin 3) ℚ := ⟨fun _ ↦ 1, TauCeti.markovExchangeMatrix⟩
  refine ⟨TauCeti.transpose_markovExchangeMatrix, ?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
    · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
    · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
    · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
    · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
    · exact SimpleGraph.Reachable.rfl
  · refine TauCeti.infinite_range_markovBranchOrbit_snd.mono ?_
    rintro y ⟨n, rfl⟩
    by_cases hn : n % 2 = 0
    · exact ⟨markovAltWord n, 1, (markov_seed_orbit_eq n).1 hn |>.2.2.1⟩
    · have hn1 : n % 2 = 1 := by omega
      exact ⟨markovAltWord n, 0, (markov_seed_orbit_eq n).2 hn1 |>.2.1⟩

/-- Hypothesis-sharpness witness under standard Lean axioms: for the same connected skew-symmetric
Markov exchange matrix initialized at `0 : Fin 3 → ℚ` (violating `AlgebraicIndependent`), all
cluster variables collapse to `{0}` and `clusterVariables.Finite` holds even though
`markovExchangeMatrix` is not mutation-equivalent to a Cartan orientation. -/
theorem markov_zero_finite_sharpness :
    let s₀ : TauCeti.ClusterSeed (Fin 3) ℚ := ⟨0, TauCeti.markovExchangeMatrix⟩
    s₀.Bᵀ = -s₀.B ∧
      (TauCeti.diagramGraph s₀.B).Connected ∧
      s₀.clusterVariables ⊆ ({0} : Set ℚ) ∧
      s₀.clusterVariables.Finite := by
  dsimp only
  set s₀ : TauCeti.ClusterSeed (Fin 3) ℚ := ⟨0, TauCeti.markovExchangeMatrix⟩
  have hzero : ∀ w : List (Fin 3), (s₀.mutateWord w).x = 0 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton u k ih =>
      rw [TauCeti.ClusterSeed.mutateWord_concat]
      ext i
      by_cases hik : i = k
      · subst hik
        rw [TauCeti.ClusterSeed.mutate_x_same, ih]
        simp
      · rw [TauCeti.ClusterSeed.mutate_x_of_ne _ hik, ih]
  have hsub : s₀.clusterVariables ⊆ ({0} : Set ℚ) := by
    rintro z ⟨w, i, rfl⟩
    rw [hzero w]
    exact Set.mem_singleton 0
  refine ⟨TauCeti.transpose_markovExchangeMatrix, ?_, hsub, (Set.finite_singleton 0).subset hsub⟩
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
  · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
  · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
  · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
  · exact SimpleGraph.Adj.reachable (by rw [TauCeti.diagramGraph_adj]; decide)
  · exact SimpleGraph.Reachable.rfl

end StandardAxioms

end ClusterAlgebra
