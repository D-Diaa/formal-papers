module

public import PaperLib.Algebra.ClusterAlgebra.Subalgebra
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Algebra.ClusterAlgebra.GeometricLaurent
import TauCeti.RepresentationTheory.Quiver.FiniteRepType.AffineSubgraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forward Direction of the Fomin--Zelevinsky Finite-Type Classification

Proves the forward direction of the Fomin--Zelevinsky finite-type classification for
coefficient-free, connected, skew-symmetric cluster seeds over fields of characteristic zero
with algebraically independent initial cluster variables, under standard Lean axioms.

## Main definitions

* `PaperLib.ClusterAlgebra.IsMutationOneBounded`: every exchange matrix mutation-equivalent to `B`
  has entries in `{-1, 0, 1}`.

## Main results

* `PaperLib.ClusterAlgebra.clusterVariables_mutate_eq` and
  `PaperLib.ClusterAlgebra.clusterVariables_mutateWord_eq`: mutation invariance of
  `clusterVariables` for skew-symmetric algebraically independent seeds.
* `PaperLib.ClusterAlgebra.clusterVariables_reindex_eq`: reindexing invariance of
  `clusterVariables`.
* `PaperLib.ClusterAlgebra.isMutationOneBounded_of_clusterVariables_finite`: finiteness of
  `clusterVariables` implies `IsMutationOneBounded s₀.B`.
* `PaperLib.ClusterAlgebra.exists_dynkin_of_isTree_of_isMutationOneBounded`: every
  mutation-$1$-bounded tree is isomorphic to a valid simply-laced Dynkin diagram.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Theorem 1.4, Theorem 1.8, and Section 9.
  DOI: `10.1007/s00222-003-0302-y`.
-/

public section

open Matrix TauCeti

namespace PaperLib.ClusterAlgebra

/-! ### 1. Mutation Invariance and Unit-Seed Specialization -/

section UnitSpecialization

private def toWideMatrix {K : Type*} (B : Matrix K K ℤ) : Matrix K (K ⊕ Empty) ℤ :=
  Matrix.of fun i j ↦ Sum.elim (B i) Empty.elim j

private lemma principalPart_toWideMatrix {K : Type*} (B : Matrix K K ℤ) :
    _root_.ClusterAlgebra.principalPart (toWideMatrix B) = B := by
  ext i j; rfl

private lemma wideMatrixMutation_toWideMatrix {K : Type*} [DecidableEq K]
    (B : Matrix K K ℤ) (k : K) :
    _root_.ClusterAlgebra.wideMatrixMutation (toWideMatrix B) k =
      toWideMatrix (TauCeti.matrixMutation (Function.Embedding.refl K) B k) := by
  ext i j
  cases j with
  | inl j =>
    simp only [toWideMatrix, Matrix.of_apply, Sum.elim_inl, Sum.getLeft?_inl, Option.some.injEq,
      _root_.ClusterAlgebra.wideMatrixMutation_apply, TauCeti.matrixMutation_apply,
      Function.Embedding.refl_apply]
  | inr e => exact Empty.elim e

private def toGeometricSeed {K F : Type*} (s : ClusterSeed K F) :
    _root_.ClusterAlgebra.GeometricSeed K Empty F where
  x := s.x
  f := Empty.elim
  B := toWideMatrix s.B

private lemma isSkewSymmetrizer_of_skew {K : Type*} {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) : B.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := one_pos
  mul_apply i j := by
    have h := congrFun (congrFun hSkew j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    omega

private lemma matrixMutation_skew {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (k : K) :
    (TauCeti.matrixMutation (Function.Embedding.refl K) B k)ᵀ =
      -TauCeti.matrixMutation (Function.Embedding.refl K) B k := by
  ext i j
  have hji : ∀ a b, B b a = -B a b := fun a b ↦ by
    have h := congrFun (congrFun hSkew a) b
    simpa using h
  simp only [Matrix.transpose_apply, Matrix.neg_apply, TauCeti.matrixMutation_apply,
    Function.Embedding.refl_apply]
  split_ifs with h1 h2
  · rw [hji i j]
  · tauto
  · tauto
  · rw [hji i j, hji k j, hji i k, posPart_neg, negPart_neg, posPart_neg, negPart_neg]
    ring

private lemma toGeometricSeed_mutate {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    {s : ClusterSeed K F} (hSkew : s.Bᵀ = -s.B) (k : K) :
    (toGeometricSeed s).mutate k = toGeometricSeed (s.mutate k) := by
  ext i j
  · by_cases hi : i = k
    · subst hi
      simp only [toGeometricSeed, _root_.ClusterAlgebra.GeometricSeed.mutate_x_same,
        ClusterSeed.mutate_x_same, _root_.ClusterAlgebra.GeometricSeed.exchangePoly_def,
        _root_.ClusterAlgebra.GeometricSeed.clusterPosMonomial_def,
        _root_.ClusterAlgebra.GeometricSeed.clusterNegMonomial_def,
        _root_.ClusterAlgebra.GeometricSeed.stablePosMonomial_def,
        _root_.ClusterAlgebra.GeometricSeed.stableNegMonomial_def,
        TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        toWideMatrix, Matrix.of_apply, Sum.elim_inl]
      have hsr : ∀ r, s.B i r = -s.B r i := fun r ↦ by
        simpa using congrFun (congrFun hSkew r) i
      congr 1; rw [add_comm]; congr 1
      · exact Finset.prod_congr rfl fun r _ ↦ by
          rw [hsr r, negPart_neg]; congr 1; have := posPart_nonneg (s.B r i); omega
      · exact Finset.prod_congr rfl fun r _ ↦ by
          rw [hsr r, posPart_neg]; congr 1; have := negPart_nonneg (s.B r i); omega
    · simp only [toGeometricSeed, _root_.ClusterAlgebra.GeometricSeed.mutate_x_of_ne _ hi,
        ClusterSeed.mutate_x_of_ne _ hi]
  · exact Empty.elim i
  · exact congrFun (congrFun (wideMatrixMutation_toWideMatrix s.B k) i) j

private lemma toGeometricSeed_mutateWord {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    {s : ClusterSeed K F} (hSkew : s.Bᵀ = -s.B) (w : List K) :
    (toGeometricSeed s).mutateWord w = toGeometricSeed (s.mutateWord w) := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    simp only [_root_.ClusterAlgebra.GeometricSeed.mutateWord_cons, ClusterSeed.mutateWord_cons,
      toGeometricSeed_mutate hSkew]
    exact ih (matrixMutation_skew hSkew k)

/-- Iterated matrix mutation of a square matrix along a word `w : List K`. -/
@[expose] def matMutWord {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (w : List K) :
    Matrix K K ℤ :=
  w.foldl (fun M k ↦ TauCeti.matrixMutation (Function.Embedding.refl K) M k) B

@[simp] theorem matMutWord_nil {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) :
    matMutWord B [] = B := rfl

@[simp] theorem matMutWord_cons {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (k : K)
    (w : List K) :
    matMutWord B (k :: w) =
      matMutWord (TauCeti.matrixMutation (Function.Embedding.refl K) B k) w := rfl

theorem matMutWord_append {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) (w₁ w₂ : List K) :
    matMutWord B (w₁ ++ w₂) = matMutWord (matMutWord B w₁) w₂ :=
  List.foldl_append

theorem matMutWord_skew {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (w : List K) : (matMutWord B w)ᵀ = -matMutWord B w := by
  induction w generalizing B with
  | nil => exact hSkew
  | cons k w ih => exact ih (matrixMutation_skew hSkew k)

private lemma clusterSeed_mutateWord_B {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    (s : ClusterSeed K F) (w : List K) :
    (s.mutateWord w).B = matMutWord s.B w := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    simp only [ClusterSeed.mutateWord_cons, matMutWord_cons, ih, ClusterSeed.mutate_B]

private lemma algebraicIndependent_int_sumEmpty {K F : Type*} [Field F] [CharZero F]
    {x : K → F} (hAlg : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℤ (Sum.elim x Empty.elim) := by
  have hZ : AlgebraicIndependent ℤ x :=
    AlgebraicIndependent.restrictScalars (R := ℤ) (K := ℚ)
      (RingHom.injective_int (algebraMap ℤ ℚ)) hAlg
  have hcomp : x ∘ (Sum.elim id Empty.elim : K ⊕ Empty → K) = Sum.elim x Empty.elim := by
    funext i; cases i with
    | inl a => rfl
    | inr e => exact Empty.elim e
  rw [← hcomp]
  refine hZ.comp (Sum.elim id Empty.elim : K ⊕ Empty → K) ?_
  rintro (a | e) (b | e) hab
  · simpa using hab
  · exact Empty.elim e
  · exact Empty.elim e
  · exact Empty.elim e

/-- Word-mutation invariance of `clusterVariables` for a skew-symmetric cluster seed
whose initial cluster tuple is algebraically independent over `ℚ`. -/
theorem clusterVariables_mutateWord_eq {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    [CharZero F] {s₀ : ClusterSeed K F} (hAlg : AlgebraicIndependent ℚ s₀.x)
    (hSkew : s₀.Bᵀ = -s₀.B) (w : List K) :
    (s₀.mutateWord w).clusterVariables = s₀.clusterVariables := by
  have hd : (_root_.ClusterAlgebra.principalPart (toGeometricSeed s₀).B).IsSkewSymmetrizer
      (fun _ ↦ 1) := by
    rw [toGeometricSeed, principalPart_toWideMatrix]; exact isSkewSymmetrizer_of_skew hSkew
  have hZ : AlgebraicIndependent ℤ (Sum.elim (toGeometricSeed s₀).x (toGeometricSeed s₀).f) :=
    algebraicIndependent_int_sumEmpty hAlg
  have hrev := _root_.ClusterAlgebra.GeometricSeed.mutateWord_reverse_of_algebraicIndependent
    hd hZ w
  rw [toGeometricSeed_mutateWord hSkew,
    toGeometricSeed_mutateWord (by rw [clusterSeed_mutateWord_B]; exact matMutWord_skew hSkew w)]
    at hrev
  have hmut : (s₀.mutateWord w).mutateWord w.reverse = s₀ :=
    ClusterSeed.ext (congrArg _root_.ClusterAlgebra.GeometricSeed.x hrev) (by
      have hB' := congrArg _root_.ClusterAlgebra.principalPart
        (congrArg _root_.ClusterAlgebra.GeometricSeed.B hrev)
      simpa only [toGeometricSeed, principalPart_toWideMatrix] using hB')
  ext z; simp only [ClusterSeed.mem_clusterVariables]
  exact ⟨fun ⟨u, i, h⟩ ↦ ⟨w ++ u, i, by rw [ClusterSeed.mutateWord_append, h]⟩,
    fun ⟨u, i, h⟩ ↦ ⟨w.reverse ++ u, i, by rw [ClusterSeed.mutateWord_append, hmut, h]⟩⟩

/-- Single-step mutation invariance of `clusterVariables` for a skew-symmetric cluster seed
whose initial cluster tuple is algebraically independent over `ℚ`. -/
theorem clusterVariables_mutate_eq {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    [CharZero F] {s₀ : ClusterSeed K F} (hAlg : AlgebraicIndependent ℚ s₀.x)
    (hSkew : s₀.Bᵀ = -s₀.B) (k : K) :
    (s₀.mutate k).clusterVariables = s₀.clusterVariables :=
  clusterVariables_mutateWord_eq hAlg hSkew [k]

/-- Reindexing a `ClusterSeed` preserves its set of cluster variables. -/
theorem clusterVariables_reindex_eq {K K' F : Type*} [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] [Field F] (e : K ≃ K') (s₀ : ClusterSeed K F) :
    (s₀.reindex e).clusterVariables = s₀.clusterVariables := by
  have hword : ∀ w : List K,
      (s₀.reindex e).mutateWord (w.map e) = (s₀.mutateWord w).reindex e := by
    intro w
    induction w generalizing s₀ with
    | nil => rfl
    | cons k w ih =>
      simp only [List.map_cons, ClusterSeed.mutateWord_cons, ClusterSeed.mutate_reindex, ih]
  ext z
  simp only [ClusterSeed.mem_clusterVariables]
  constructor
  · rintro ⟨w', i', rfl⟩
    refine ⟨w'.map e.symm, e.symm i', ?_⟩
    have hw : (w'.map e.symm).map e = w' := by simp [List.map_map]
    have h := hword (w'.map e.symm)
    rw [hw] at h
    rw [h]
    simp
  · rintro ⟨w, i, rfl⟩
    refine ⟨w.map e, e i, ?_⟩
    rw [hword w]
    simp

/-- The all-ones rational cluster seed associated to a square integer exchange matrix `B`. -/
def onesSeed {K : Type*} (B : Matrix K K ℤ) : ClusterSeed K ℚ where
  x := fun _ ↦ 1
  B := B

private lemma onesSeed_mutateWord_pos {K : Type*} [Fintype K] [DecidableEq K]
    (B : Matrix K K ℤ) (w : List K) : ∀ i : K, 0 < ((onesSeed B).mutateWord w).x i := by
  suffices h : ∀ (s : ClusterSeed K ℚ), (∀ i, 0 < s.x i) →
      ∀ (u : List K) (i : K), 0 < (s.mutateWord u).x i by
    exact h (onesSeed B) (fun _ ↦ one_pos) w
  intro s hs u
  induction u generalizing s with
  | nil => exact hs
  | cons k u ih =>
    refine ih (s.mutate k) fun i ↦ ?_
    by_cases hi : i = k
    · subst hi
      rw [ClusterSeed.mutate_x_same]
      refine mul_pos (inv_pos.mpr (hs i)) ?_
      rw [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def]
      exact add_pos (Finset.prod_pos fun j _ ↦ pow_pos (hs j) _)
        (Finset.prod_pos fun j _ ↦ pow_pos (hs j) _)
    · rw [ClusterSeed.mutate_x_of_ne _ hi]; exact hs i

private lemma exists_evalOne_of_intIndep {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    {s₁ : ClusterSeed K F}
    (hZ : AlgebraicIndependent ℤ (Sum.elim (toGeometricSeed s₁).x (toGeometricSeed s₁).f))
    (hSkew : s₁.Bᵀ = -s₁.B) :
    ∃ ev : ((toGeometricSeed s₁).laurentSubalgebra ℤ) →+* ℚ,
      ∀ (u : List K) (i : K),
        ∃ hmem : (s₁.mutateWord u).x i ∈ (toGeometricSeed s₁).laurentSubalgebra ℤ,
          ev ⟨(s₁.mutateWord u).x i, hmem⟩ = ((onesSeed s₁.B).mutateWord u).x i := by
  set g₁ := toGeometricSeed s₁
  have hd : (_root_.ClusterAlgebra.principalPart g₁.B).IsSkewSymmetrizer (fun _ ↦ 1) := by
    rw [show g₁ = toGeometricSeed s₁ from rfl, toGeometricSeed, principalPart_toWideMatrix]
    exact isSkewSymmetrizer_of_skew hSkew
  have hmemAll : ∀ (u : List K) (i : K),
      (s₁.mutateWord u).x i ∈ g₁.laurentSubalgebra ℤ := fun u i ↦ by
    have h := g₁.mutateWord_x_mem_laurentSubalgebra ℤ hd hZ u i
    rwa [show g₁.mutateWord u = toGeometricSeed (s₁.mutateWord u) from
      toGeometricSeed_mutateWord hSkew u] at h
  let aug : AddMonoidAlgebra ℤ ((K ⊕ Empty) →₀ ℤ) →+* ℚ :=
    AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℚ)
      (1 : Multiplicative ((K ⊕ Empty) →₀ ℤ) →* ℚ) (fun _ _ ↦ Commute.all _ _)
  let ev : (g₁.laurentSubalgebra ℤ) →+* ℚ :=
    aug.comp (g₁.laurentAlgEquiv hZ).symm.toRingHom
  refine ⟨ev, fun u i ↦ ⟨hmemAll u i, ?_⟩⟩
  suffices h : ∀ u : List K, ∀ i : K,
      ev ⟨(s₁.mutateWord u).x i, hmemAll u i⟩ = ((onesSeed s₁.B).mutateWord u).x i by
    exact h u i
  intro u; induction u using List.reverseRecOn with
  | nil =>
    intro i
    have hsingle : (g₁.laurentAlgEquiv hZ)
        (AddMonoidAlgebra.single (Finsupp.single (Sum.inl i) (1 : ℤ)) (1 : ℤ)) =
        ⟨s₁.x i, hmemAll [] i⟩ := by
      apply Subtype.ext
      change g₁.laurentEval ℤ
        (fun k h ↦ MvPolynomial.X_ne_zero (Sum.inl k)
          (algebraicIndependent_iff.mp hZ (MvPolynomial.X (Sum.inl k))
            (by simpa [g₁, toGeometricSeed] using h)))
        (fun m ↦ Empty.elim m)
        (AddMonoidAlgebra.single (Finsupp.single (Sum.inl i) (1 : ℤ)) (1 : ℤ)) = s₁.x i
      simp [_root_.ClusterAlgebra.GeometricSeed.laurentEval, g₁, toGeometricSeed,
        Finsupp.single_apply]
    have hsymm : (g₁.laurentAlgEquiv hZ).symm ⟨s₁.x i, hmemAll [] i⟩ =
        AddMonoidAlgebra.single (Finsupp.single (Sum.inl i) (1 : ℤ)) (1 : ℤ) := by
      rw [← hsingle, AlgEquiv.symm_apply_apply]
    change aug ((g₁.laurentAlgEquiv hZ).symm ⟨s₁.x i, hmemAll [] i⟩) = (onesSeed s₁.B).x i
    rw [hsymm]; simp [aug, onesSeed]
  | append_singleton u k ih =>
    intro i
    let su := s₁.mutateWord u; let ou := (onesSeed s₁.B).mutateWord u
    have hstep_s : (s₁.mutateWord (u ++ [k])).x i = (su.mutate k).x i := by
      rw [ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton]
    have hstep_o : ((onesSeed s₁.B).mutateWord (u ++ [k])).x i = (ou.mutate k).x i := by
      rw [ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton]
    rw [hstep_o]
    have hsub_eq : (⟨(s₁.mutateWord (u ++ [k])).x i, hmemAll (u ++ [k]) i⟩ :
          g₁.laurentSubalgebra ℤ) =
        ⟨(su.mutate k).x i, hstep_s ▸ hmemAll (u ++ [k]) i⟩ := Subtype.ext hstep_s
    rw [hsub_eq]
    by_cases hi : i = k
    · subst hi
      have hB : su.B = ou.B := by simp only [su, ou, clusterSeed_mutateWord_B, onesSeed]
      have hxk_ne : su.x i ≠ 0 := by
        have hZu := g₁.algebraicIndependent_mutateWord hd hZ u
        rw [show g₁.mutateWord u = toGeometricSeed su from toGeometricSeed_mutateWord hSkew u]
          at hZu
        exact (toGeometricSeed su).x_ne_zero_of_algebraicIndependent hZu i
      have hmul_F : su.x i * (su.mutate i).x i = TauCeti.clusterExchangeBinomial su.x su.B i := by
        rw [ClusterSeed.mutate_x_same, ← mul_assoc, mul_inv_cancel₀ hxk_ne, one_mul]
      let L := g₁.laurentSubalgebra ℤ
      have hmul_sub : (⟨su.x i, hmemAll u i⟩ : L) *
            ⟨(su.mutate i).x i, hstep_s ▸ hmemAll (u ++ [i]) i⟩ =
          (∏ j : K, (⟨su.x j, hmemAll u j⟩ : L) ^ (su.B j i)⁺.toNat) +
          (∏ j : K, (⟨su.x j, hmemAll u j⟩ : L) ^ (su.B j i)⁻.toNat) := by
        apply Subtype.ext; push_cast
        simpa [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
          TauCeti.clusterNegMonomial_def] using hmul_F
      have hev_mul := congrArg ev hmul_sub
      simp only [map_mul, map_add, map_prod, map_pow] at hev_mul
      have hprod1 : (∏ j : K, ev ⟨su.x j, hmemAll u j⟩ ^ (su.B j i)⁺.toNat) =
          TauCeti.clusterPosMonomial ou.x ou.B i := by
        rw [TauCeti.clusterPosMonomial_def, ← hB]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [ih j]
      have hprod2 : (∏ j : K, ev ⟨su.x j, hmemAll u j⟩ ^ (su.B j i)⁻.toNat) =
          TauCeti.clusterNegMonomial ou.x ou.B i := by
        rw [TauCeti.clusterNegMonomial_def, ← hB]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [ih j]
      rw [ih i, hprod1, hprod2, ← TauCeti.clusterExchangeBinomial_def] at hev_mul
      have hou_pos : 0 < ou.x i := onesSeed_mutateWord_pos s₁.B u i
      rw [ClusterSeed.mutate_x_same (s := ou), ← hev_mul, inv_mul_cancel_left₀ hou_pos.ne']
    · have h1 : (su.mutate k).x i = su.x i := ClusterSeed.mutate_x_of_ne _ hi
      have h2 : (ou.mutate k).x i = ou.x i := ClusterSeed.mutate_x_of_ne _ hi
      rw [h2, ← ih i]; exact congrArg ev (Subtype.ext h1)

private lemma onesSeed_finite_of_mutateWord_finite {K F : Type*} [Fintype K] [DecidableEq K]
    [Field F] [CharZero F] {s₀ : ClusterSeed K F} (hAlg : AlgebraicIndependent ℚ s₀.x)
    (hSkew : s₀.Bᵀ = -s₀.B) (hFin : s₀.clusterVariables.Finite) (w : List K) :
    (onesSeed (matMutWord s₀.B w)).clusterVariables.Finite := by
  let s₁ := s₀.mutateWord w
  have hd : (_root_.ClusterAlgebra.principalPart (toGeometricSeed s₀).B).IsSkewSymmetrizer
      (fun _ ↦ 1) := by
    rw [toGeometricSeed, principalPart_toWideMatrix]; exact isSkewSymmetrizer_of_skew hSkew
  have hZ₀ :
      AlgebraicIndependent ℤ (Sum.elim (toGeometricSeed s₀).x (toGeometricSeed s₀).f) :=
    algebraicIndependent_int_sumEmpty hAlg
  have hZ₁ :
      AlgebraicIndependent ℤ (Sum.elim (toGeometricSeed s₁).x (toGeometricSeed s₁).f) := by
    simpa [s₁, toGeometricSeed_mutateWord hSkew] using
      (toGeometricSeed s₀).algebraicIndependent_mutateWord hd hZ₀ w
  have hSkew₁ : s₁.Bᵀ = -s₁.B := by
    rw [show s₁.B = matMutWord s₀.B w from clusterSeed_mutateWord_B s₀ w]
    exact matMutWord_skew hSkew w
  obtain ⟨ev, hev⟩ := exists_evalOne_of_intIndep hZ₁ hSkew₁
  have hFin₁ : s₁.clusterVariables.Finite := by
    rw [show s₁.clusterVariables = s₀.clusterVariables from
      clusterVariables_mutateWord_eq hAlg hSkew w]
    exact hFin
  let S : Set ((toGeometricSeed s₁).laurentSubalgebra ℤ) :=
    Subtype.val ⁻¹' s₁.clusterVariables
  have hS_fin : S.Finite := hFin₁.preimage (Subtype.val_injective.injOn)
  have hsub : (onesSeed s₁.B).clusterVariables ⊆ ev '' S := by
    rintro q ⟨u, i, rfl⟩
    obtain ⟨hmem, hval⟩ := hev u i
    exact ⟨⟨(s₁.mutateWord u).x i, hmem⟩, ⟨u, i, rfl⟩, hval⟩
  rw [← clusterSeed_mutateWord_B s₀ w]
  exact (hS_fin.image ev).subset hsub

end UnitSpecialization

/-! ### 2. Rank-2 Obstruction and `IsMutationOneBounded` -/

section RankTwoObstruction

/-- A square integer matrix `B` is **mutation-$1$-bounded** if every matrix obtained from `B` by
a finite sequence of Fomin--Zelevinsky mutations has all entries in `{-1, 0, 1}`. -/
@[expose] def IsMutationOneBounded {K : Type*} [DecidableEq K] (B : Matrix K K ℤ) : Prop :=
  ∀ (w : List K) (i j : K), |(matMutWord B w) i j| ≤ 1

/-- Alternating mutation word of length `n` on two vertices `i, j`: `i, j, i, j, ...`. -/
private def altWord {K : Type*} (i j : K) : ℕ → List K
  | 0 => []
  | n + 1 => altWord i j n ++ [if n % 2 = 0 then i else j]

private lemma onesSeed_altWord_outside {K : Type*} [Fintype K] [DecidableEq K]
    (B : Matrix K K ℤ) (i j : K) (n : ℕ) {r : K} (hri : r ≠ i) (hrj : r ≠ j) :
    ((onesSeed B).mutateWord (altWord i j n)).x r = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [altWord, ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton]
    split_ifs with h
    · rw [ClusterSeed.mutate_x_of_ne _ hri, ih]
    · rw [ClusterSeed.mutate_x_of_ne _ hrj, ih]

private lemma matMutWord_altWord_ij {K : Type*} [DecidableEq K]
    (B : Matrix K K ℤ) (i j : K) (n : ℕ) :
    (matMutWord B (altWord i j n)) i j = (-1 : ℤ) ^ n * B i j := by
  induction n with
  | zero => simp [altWord]
  | succ n ih =>
    rw [altWord, matMutWord_append, matMutWord_cons, matMutWord_nil]
    split_ifs <;> simp [TauCeti.matrixMutation_apply, ih, pow_succ']

private lemma onesSeed_altWord_step {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) {i j : K} (hij : i ≠ j) :
    ∀ n : ℕ,
      let s := (onesSeed B).mutateWord (altWord i j n)
      let s' := (onesSeed B).mutateWord (altWord i j (n + 1))
      (if n % 2 = 0 then
        s'.x i = (s.x j ^ (B i j).natAbs + 1) / s.x i ∧ s'.x j = s.x j
      else
        s'.x j = (s.x i ^ (B i j).natAbs + 1) / s.x j ∧ s'.x i = s.x i) := by
  intro n
  set s := (onesSeed B).mutateWord (altWord i j n)
  have hBs : s.B = matMutWord B (altWord i j n) := clusterSeed_mutateWord_B (onesSeed B) _
  have hSk : s.Bᵀ = -s.B := hBs ▸ matMutWord_skew hSkew _
  have hdiag : ∀ r, s.B r r = 0 := fun r ↦ by
    have h := congrFun (congrFun hSk r) r; simp at h; omega
  have hout : ∀ r, r ≠ i → r ≠ j → s.x r = 1 :=
    fun r hri hrj ↦ onesSeed_altWord_outside B i j n hri hrj
  have hBij : |s.B i j| = |B i j| := by
    rw [hBs, matMutWord_altWord_ij B i j n, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul]
  have hBji : |s.B j i| = |B i j| := by
    have h := congrFun (congrFun hSk i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [h, abs_neg, hBij]
  have hprod_pos_neg : ∀ (a b : K), a ≠ b → (∀ r, r ≠ a → r ≠ b → s.x r = 1) →
      TauCeti.clusterExchangeBinomial s.x s.B a = s.x b ^ (s.B b a).natAbs + 1 := by
    intro a b hab h1
    rw [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def]
    have hba0 : s.B a a = 0 := hdiag a
    have hp1 : ∏ r : K, s.x r ^ (s.B r a)⁺.toNat = s.x b ^ (s.B b a)⁺.toNat := by
      rw [Finset.prod_eq_single b]
      · intro r _ hrb
        by_cases hra : r = a
        · subst hra; simp [hba0]
        · rw [h1 r hra hrb, one_pow]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hp2 : ∏ r : K, s.x r ^ (s.B r a)⁻.toNat = s.x b ^ (s.B b a)⁻.toNat := by
      rw [Finset.prod_eq_single b]
      · intro r _ hrb
        by_cases hra : r = a
        · subst hra; simp [hba0]
        · rw [h1 r hra hrb, one_pow]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hp1, hp2]
    rcases le_or_gt 0 (s.B b a) with hge | hlt
    · have hpos : (s.B b a)⁺ = s.B b a := by rw [posPart_def]; exact max_eq_left hge
      have hneg : (s.B b a)⁻ = 0 := by rw [negPart_def]; exact max_eq_right (by omega)
      rw [hpos, hneg, show (s.B b a).toNat = (s.B b a).natAbs by omega]
      simp
    · have hpos : (s.B b a)⁺ = 0 := by rw [posPart_def]; exact max_eq_right (by omega)
      have hneg : (s.B b a)⁻ = -s.B b a := by rw [negPart_def]; exact max_eq_left (by omega)
      rw [hpos, hneg, show (-s.B b a).toNat = (s.B b a).natAbs by omega]
      simp [add_comm]
  have habs_ji : (s.B j i).natAbs = (B i j).natAbs := by
    have h1 : ((s.B j i).natAbs : ℤ) = |s.B j i| := Int.natCast_natAbs _
    have h2 : ((B i j).natAbs : ℤ) = |B i j| := Int.natCast_natAbs _
    omega
  have habs_ij : (s.B i j).natAbs = (B i j).natAbs := by
    have h1 : ((s.B i j).natAbs : ℤ) = |s.B i j| := Int.natCast_natAbs _
    have h2 : ((B i j).natAbs : ℤ) = |B i j| := Int.natCast_natAbs _
    omega
  split_ifs with heven
  · constructor
    · rw [altWord, ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton,
        ite_eq_left heven, ClusterSeed.mutate_x_same, hprod_pos_neg i j hij hout, habs_ji,
        div_eq_inv_mul]
    · rw [altWord, ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton,
        ite_eq_left heven, ClusterSeed.mutate_x_of_ne _ hij.symm]
  · constructor
    · rw [altWord, ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton,
        ite_eq_right heven, ClusterSeed.mutate_x_same,
        hprod_pos_neg j i hij.symm (fun r hrj hri ↦ hout r hri hrj), habs_ij, div_eq_inv_mul]
    · rw [altWord, ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton,
        ite_eq_right heven, ClusterSeed.mutate_x_of_ne _ hij]

private def rankTwoSeq (b : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 => (rankTwoSeq b (n + 1) ^ b + 1) / rankTwoSeq b n

private lemma rankTwoSeq_strictMono {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, 1 ≤ rankTwoSeq b (n + 1) ∧ rankTwoSeq b (n + 1) < rankTwoSeq b (n + 2) := by
  intro n; induction n with
  | zero => simp only [rankTwoSeq, one_pow, div_one]; norm_num
  | succ n ih =>
    obtain ⟨h1, hlt⟩ := ih
    refine ⟨by linarith, ?_⟩
    rw [show rankTwoSeq b (n + 1 + 2) = (rankTwoSeq b (n + 2) ^ b + 1) / rankTwoSeq b (n + 1)
      from rfl, lt_div_iff₀ (by linarith)]
    have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ rankTwoSeq b (n + 2)) hb
    have hmul : rankTwoSeq b (n + 2) * rankTwoSeq b (n + 1) < rankTwoSeq b (n + 2) ^ 2 := by
      rw [sq]; exact mul_lt_mul_of_pos_left hlt (by linarith)
    linarith

private lemma onesSeed_infinite_of_two_le_abs {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) {i j : K} (h2 : 2 ≤ |B i j|) :
    ¬ (onesSeed B).clusterVariables.Finite := by
  have hij : i ≠ j := by
    rintro rfl
    have h := congrFun (congrFun hSkew i) i; have h0 : B i i = 0 := by simp at h; omega
    rw [h0, abs_zero] at h2; omega
  set b := (B i j).natAbs
  have hb : 2 ≤ b := by have hcast : (b : ℤ) = |B i j| := Int.natCast_natAbs _; omega
  have hpair : ∀ n : ℕ,
      (if n % 2 = 0 then
        ((onesSeed B).mutateWord (altWord i j n)).x i = rankTwoSeq b n ∧
        ((onesSeed B).mutateWord (altWord i j n)).x j = rankTwoSeq b (n + 1)
      else
        ((onesSeed B).mutateWord (altWord i j n)).x j = rankTwoSeq b n ∧
        ((onesSeed B).mutateWord (altWord i j n)).x i = rankTwoSeq b (n + 1)) := by
    intro n; induction n with
    | zero => simp [altWord, onesSeed, rankTwoSeq]
    | succ n ih =>
      have hstep := onesSeed_altWord_step hSkew hij n
      by_cases he : n % 2 = 0
      · have ho : (n + 1) % 2 ≠ 0 := by omega
        simp only [he, ho, ↓reduceIte] at ih hstep ⊢
        exact ⟨hstep.2.trans ih.2, by rw [hstep.1, ih.1, ih.2, rankTwoSeq]⟩
      · have he' : (n + 1) % 2 = 0 := by omega
        simp only [he, he', ↓reduceIte] at ih hstep ⊢
        exact ⟨hstep.2.trans ih.2, by rw [hstep.1, ih.1, ih.2, rankTwoSeq]⟩
  have hmem : ∀ n : ℕ, rankTwoSeq b (n + 1) ∈ (onesSeed B).clusterVariables := fun n ↦ by
    have hp := hpair n; split_ifs at hp with h
    · exact ⟨altWord i j n, j, hp.2⟩
    · exact ⟨altWord i j n, i, hp.2⟩
  have hsm : StrictMono (fun n : ℕ ↦ rankTwoSeq b (n + 1)) :=
    strictMono_nat_of_lt_succ fun n ↦ (rankTwoSeq_strictMono hb n).2
  exact fun hFin ↦ Set.infinite_range_of_injective hsm.injective
    (hFin.subset (Set.range_subset_iff.mpr hmem))

/-- If a skew-symmetric, algebraically independent coefficient-free cluster seed over a field
of characteristic zero has finitely many cluster variables, then its exchange matrix is
mutation-$1$-bounded. -/
theorem isMutationOneBounded_of_clusterVariables_finite {K F : Type*} [Fintype K] [DecidableEq K]
    [Field F] [CharZero F] {s₀ : ClusterSeed K F} (hAlg : AlgebraicIndependent ℚ s₀.x)
    (hSkew : s₀.Bᵀ = -s₀.B) (hFin : s₀.clusterVariables.Finite) :
    IsMutationOneBounded s₀.B := fun w i j ↦ by
  by_contra hlt; push Not at hlt
  exact onesSeed_infinite_of_two_le_abs (matMutWord_skew hSkew w) (i := i) (j := j) (by omega)
    (onesSeed_finite_of_mutateWord_finite hAlg hSkew hFin w)

end RankTwoObstruction

/-! ### 3. Induced Submatrices, Tree Reorientation, and Affine Tree Obstructions -/

section TreeObstructions

/-- Matrix mutation commutes with restriction to an induced submatrix along an embedding `f`,
when mutating at `f k`. -/
private lemma matrixMutation_submatrix_emb {K K' : Type*} [DecidableEq K] [DecidableEq K']
    (f : K' ↪ K) (B : Matrix K K ℤ) (k : K') :
    (TauCeti.matrixMutation (Function.Embedding.refl K) B (f k)).submatrix f f =
      TauCeti.matrixMutation (Function.Embedding.refl K') (B.submatrix f f) k := by
  ext i j
  simp only [Matrix.submatrix_apply, TauCeti.matrixMutation_apply, Function.Embedding.refl_apply,
    f.injective.eq_iff]

/-- Iterated matrix mutation along a word mapped through an embedding `f : K' ↪ K` restricts
to iterated mutation of the induced submatrix `B.submatrix f f`. -/
private lemma matMutWord_submatrix_emb {K K' : Type*} [DecidableEq K] [DecidableEq K']
    (f : K' ↪ K) (B : Matrix K K ℤ) (w : List K') :
    (matMutWord B (w.map f)).submatrix f f = matMutWord (B.submatrix f f) w := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    rw [List.map_cons, matMutWord_cons, matMutWord_cons, ih, matrixMutation_submatrix_emb]

/-- Mutation-$1$-boundedness is inherited by every induced submatrix. -/
theorem isMutationOneBounded_submatrix_emb {K K' : Type*} [DecidableEq K] [DecidableEq K']
    (f : K' ↪ K) {B : Matrix K K ℤ} (hB : IsMutationOneBounded B) :
    IsMutationOneBounded (B.submatrix f f) := by
  intro w i j
  rw [← matMutWord_submatrix_emb f B w, Matrix.submatrix_apply]
  exact hB (w.map f) (f i) (f j)

/-- Mutation-$1$-boundedness is preserved by matrix mutation along any word. -/
theorem isMutationOneBounded_matMutWord {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hB : IsMutationOneBounded B) (w : List K) :
    IsMutationOneBounded (matMutWord B w) := by
  intro u i j
  rw [← matMutWord_append]
  exact hB (w ++ u) i j

/-- For a skew-symmetric matrix `B`, `B i j ≠ 0` iff `i` and `j` are adjacent in
`TauCeti.diagramGraph B`. -/
theorem diagramGraph_adj_iff_ne_zero {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B)
    {i j : K} : (TauCeti.diagramGraph B).Adj i j ↔ B i j ≠ 0 := by
  have hji : B j i = -B i j := by
    have h := congrFun (congrFun hSkew i) j; simpa using h
  have hdiag : B i i = 0 := by
    have h := congrFun (congrFun hSkew i) i; simp at h; omega
  rw [TauCeti.diagramGraph_adj]
  refine ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨fun heq ↦ h (heq ▸ hdiag), h, by omega⟩⟩

/-- Mutating a skew-symmetric matrix at a **source** (`∀ j, 0 ≤ B k j`) or **sink**
(`∀ j, B k j ≤ 0`) flips row `k` and column `k` and leaves all other entries unchanged. -/
theorem matrixMutation_source_or_sink {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) {k : K} (hss : (∀ j, 0 ≤ B k j) ∨ (∀ j, B k j ≤ 0)) :
    ∀ i j : K,
      TauCeti.matrixMutation (Function.Embedding.refl K) B k i j =
        if i = k ∨ j = k then -B i j else B i j := by
  intro i j
  have hji : ∀ a b, B b a = -B a b := fun a b ↦ by
    have h := congrFun (congrFun hSkew a) b; simpa using h
  rw [TauCeti.matrixMutation_apply]
  simp only [Function.Embedding.refl_apply]
  split_ifs with h
  · rfl
  · simp only [posPart_def, negPart_def]
    rcases hss with hs | ht
    · have h1 := hs i; have h2 := hs j; have hik : B i k = -B k i := hji k i
      have hmax1 : B i k ⊔ 0 = 0 := sup_eq_right.mpr (by omega)
      have hmax2 : (-B k j) ⊔ 0 = 0 := sup_eq_right.mpr (by omega)
      simp [hmax1, hmax2]
    · have h1 := ht i; have h2 := ht j; have hik : B i k = -B k i := hji k i
      have hmax1 : (-B i k) ⊔ 0 = 0 := sup_eq_right.mpr (by omega)
      have hmax2 : B k j ⊔ 0 = 0 := sup_eq_right.mpr (by omega)
      simp [hmax1, hmax2]

/-- Walk of length `k` following iterates of a step function `f` in a graph `G`. -/
private def iterWalk {V : Type*} {G : SimpleGraph V} {f : V → V}
    (hadj : ∀ u, G.Adj u (f u)) (x : V) : (k : ℕ) → G.Walk x (f^[k] x)
  | 0 => SimpleGraph.Walk.nil
  | k + 1 =>
    SimpleGraph.Walk.cons (hadj x)
      ((iterWalk hadj (f x) k).copy rfl (Function.iterate_succ_apply f k x).symm)

private lemma iterWalk_support {V : Type*} {G : SimpleGraph V} {f : V → V}
    (hadj : ∀ u, G.Adj u (f u)) (x : V) (k : ℕ) :
    (iterWalk hadj x k).support = (List.range (k + 1)).map (fun r ↦ f^[r] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, ih (f x)]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      Function.iterate_zero_apply, ← Function.iterate_succ_apply]

private lemma iterWalk_edges {V : Type*} {G : SimpleGraph V} {f : V → V}
    (hadj : ∀ u, G.Adj u (f u)) (x : V) (k : ℕ) :
    (iterWalk hadj x k).edges = (List.range k).map (fun r ↦ s(f^[r] x, f^[r + 1] x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy, ih (f x)]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      Function.iterate_zero_apply, Function.iterate_one, Nat.zero_add,
      ← Function.iterate_succ_apply, Nat.succ_eq_add_one]

private lemma exists_topological_order_of_acyclic {K : Type*}
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (S : Finset K)
    (hAcyc : (TauCeti.diagramGraph
      (B.submatrix (Subtype.val : {x // x ∈ S} → K) Subtype.val)).IsAcyclic) :
    ∃ L : List K, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
      ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a < b → 0 ≤ B (L[a]) (L[b]) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (S : Finset K), S.card = n →
      (TauCeti.diagramGraph
        (B.submatrix (Subtype.val : {x // x ∈ S} → K) Subtype.val)).IsAcyclic →
      ∃ L : List K, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
        ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
          a < b → 0 ≤ B (L[a]) (L[b]) from h S.card S rfl hAcyc
  intro n; induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard; subst hS
    exact ⟨[], List.nodup_nil, by simp, fun ha _ _ ↦ by simp at ha⟩
  | succ n ih =>
    intro S hcard hAcyc
    have hsrc : ∃ x ∈ S, ∀ y ∈ S, 0 ≤ B x y := by
      by_contra hno; push Not at hno
      have hex : ∀ x : {z // z ∈ S}, ∃ y : {z // z ∈ S}, B x.1 y.1 < 0 := fun x ↦ by
        obtain ⟨y, hyS, hlt⟩ := hno x.1 x.2; exact ⟨⟨y, hyS⟩, hlt⟩
      choose f hf using hex
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let x₀' : {z // z ∈ S} := ⟨x₀, hx₀⟩
      have hnotinj : ¬ Function.Injective (fun m : ℕ ↦ f^[m] x₀') := fun hinj ↦
        (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ))
          (@Finite.of_injective ℕ {z // z ∈ S} (Finite.of_fintype _) _ hinj)
      rw [Function.Injective] at hnotinj; push Not at hnotinj
      obtain ⟨i, j, hij, hneij⟩ := hnotinj
      have hex_d : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℕ, f^[a + d] x₀' = f^[a] x₀' := by
        rcases lt_or_gt_of_ne hneij with hlt | hgt
        · exact ⟨j - i, by omega, i, by rw [Nat.add_sub_of_le hlt.le]; exact hij.symm⟩
        · exact ⟨i - j, by omega, j, by rw [Nat.add_sub_of_le hgt.le]; exact hij⟩
      let d := Nat.find hex_d
      obtain ⟨hd1, a, ha⟩ := Nat.find_spec hex_d
      let G := TauCeti.diagramGraph (B.submatrix (Subtype.val : {z // z ∈ S} → K) Subtype.val)
      have hSkS : (B.submatrix (Subtype.val : {z // z ∈ S} → K) Subtype.val)ᵀ =
          -(B.submatrix (Subtype.val : {z // z ∈ S} → K) Subtype.val) := by
        ext u v; simpa using congrFun (congrFun hSkew u.1) v.1
      have hadj : ∀ u : {z // z ∈ S}, G.Adj u (f u) := fun u ↦ by
        rw [diagramGraph_adj_iff_ne_zero hSkS]; simpa using (hf u).ne
      let y₀ : {z // z ∈ S} := f^[a] x₀'
      have hy_per : f^[d] y₀ = y₀ := by
        simp only [y₀, ← Function.iterate_add_apply, add_comm d a]; exact ha
      have hd2 : 2 ≤ d := by
        by_contra hlt2; have hd_eq : d = 1 := by omega
        rw [hd_eq, Function.iterate_one] at hy_per
        have h1 := hf y₀; rw [hy_per] at h1
        have hdiag := congrFun (congrFun hSkew y₀.1) y₀.1; simp at hdiag; omega
      have hd3 : 3 ≤ d := by
        by_contra hlt3; have hd_eq : d = 2 := by omega
        rw [hd_eq] at hy_per
        have h2 : f (f y₀) = y₀ := by simpa [Function.iterate_succ_apply'] using hy_per
        have hlt1 := hf y₀; have hlt2 := hf (f y₀); rw [h2] at hlt2
        have hskew := congrFun (congrFun hSkew y₀.1) (f y₀).1; simp at hskew; omega
      have hy_inj : ∀ {s t : ℕ}, s < d → t < d → f^[s] y₀ = f^[t] y₀ → s = t := by
        intro s t hs ht heq; by_contra hne
        rcases lt_or_gt_of_ne hne with hst | hts
        · exact Nat.find_min hex_d (show t - s < d by omega) ⟨by omega, a + s, by
            rw [show a + s + (t - s) = a + t by omega, add_comm a t, Function.iterate_add_apply,
              add_comm a s, Function.iterate_add_apply]; exact heq.symm⟩
        · exact Nat.find_min hex_d (show s - t < d by omega) ⟨by omega, a + t, by
            rw [show a + t + (s - t) = a + s by omega, add_comm a s, Function.iterate_add_apply,
              add_comm a t, Function.iterate_add_apply]; exact heq⟩
      have hadj_last : G.Adj (f^[d - 1] y₀) y₀ := by
        have h1 : f (f^[d - 1] y₀) = y₀ := by
          rw [← Function.iterate_succ_apply' f (d - 1) y₀, show (d - 1).succ = d by omega]
          exact hy_per
        have h2 := hadj (f^[d - 1] y₀); rwa [h1] at h2
      let p : G.Walk y₀ (f^[d - 1] y₀) := iterWalk hadj y₀ (d - 1)
      have hp_path : p.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, iterWalk_support,
          List.nodup_map_iff_inj_on List.nodup_range]
        intro r hr s hs heq; rw [List.mem_range] at hr hs
        exact hy_inj (by omega) (by omega) heq
      have hne_edge : s(f^[d - 1] y₀, y₀) ∉ p.edges := by
        intro hmem
        rw [show p = iterWalk hadj y₀ (d - 1) from rfl, iterWalk_edges, List.mem_map] at hmem
        obtain ⟨r, hr, heq⟩ := hmem
        rw [List.mem_range] at hr; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hy_inj (by omega) (by omega) h1
          have := hy_inj (by omega) (by omega) (h2.trans (Function.iterate_zero_apply f y₀).symm)
          omega
        · have := hy_inj (by omega) (by omega) (h1.trans (Function.iterate_zero_apply f y₀).symm)
          have := hy_inj (by omega) (by omega) h2; omega
      exact hAcyc (SimpleGraph.Walk.cons hadj_last.symm p.reverse)
        ((SimpleGraph.Walk.cons_isCycle_iff p.reverse hadj_last.symm).mpr ⟨hp_path.reverse,
          by simpa [SimpleGraph.Walk.edges_reverse, Sym2.eq_swap] using hne_edge⟩)
    obtain ⟨x, hxS, hx_src⟩ := hsrc
    let S' := S.erase x
    have hAcyc' : (TauCeti.diagramGraph
        (B.submatrix (Subtype.val : {z // z ∈ S'} → K) Subtype.val)).IsAcyclic := by
      intro a p hp
      let f : {z // z ∈ S'} → {z // z ∈ S} := fun z ↦ ⟨z.1, Finset.mem_of_mem_erase z.2⟩
      exact hAcyc (p.map ⟨f, fun huv ↦ by simpa [TauCeti.diagramGraph_adj, f] using huv⟩)
        (hp.map fun u v huv ↦ Subtype.ext (congrArg (Subtype.val : {z // z ∈ S} → K) huv))
    obtain ⟨L', hnd', hmem', hord'⟩ :=
      ih S' (by rw [Finset.card_erase_of_mem hxS, hcard]; omega) hAcyc'
    refine ⟨x :: L', List.nodup_cons.mpr ⟨by rw [hmem']; exact Finset.notMem_erase x S, hnd'⟩,
      fun z ↦ ?_, fun {a b} ha hb hab ↦ ?_⟩
    · simp only [List.mem_cons, hmem', S', Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ hxS) fun h ↦ h.2,
        fun hz ↦ if hzx : z = x then Or.inl hzx else Or.inr ⟨hzx, hz⟩⟩
    · cases a with
      | zero => cases b with
        | zero => omega
        | succ b =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact hx_src _ (Finset.mem_of_mem_erase
            ((hmem' _).mp (List.getElem_mem (by simp at hb; omega))))
      | succ a => cases b with
        | zero => omega
        | succ b =>
          simp only [List.getElem_cons_succ]
          exact hord' (by simp at ha; omega) (by simp at hb; omega) (by omega)

/-- Mutating a skew-symmetric matrix along a nodup list `L` whose elements are sequentially
sources (at the time each is mutated) flips every edge with exactly one endpoint in `L` and
leaves all other edges unchanged. -/
private lemma matMutWord_of_sources {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (L : List K) (hnd : L.Nodup)
    (hord : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a < b → 0 ≤ B (L[a]) (L[b]))
    (hout : ∀ x ∈ L, ∀ y, y ∉ L → 0 ≤ B x y) :
    ∀ i j : K,
      (matMutWord B L) i j =
        if (i ∈ L) ≠ (j ∈ L) then -B i j else B i j := by
  induction L generalizing B with
  | nil => intro i j; simp
  | cons k L ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hkL, hndL⟩ := hnd
    have hk_src : ∀ j : K, 0 ≤ B k j := by
      intro j
      by_cases hj : j ∈ k :: L
      · rcases List.mem_cons.mp hj with rfl | hjL
        · have h := congrFun (congrFun hSkew j) j; simp at h; omega
        · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hjL
          have h := hord (a := 0) (b := b + 1) (by simp) (by simp [hb]) (by omega)
          simpa using h
      · exact hout k (List.mem_cons_self ..) j hj
    let B₁ := TauCeti.matrixMutation (Function.Embedding.refl K) B k
    have hB₁ : ∀ i j, B₁ i j = if i = k ∨ j = k then -B i j else B i j :=
      matrixMutation_source_or_sink hSkew (Or.inl hk_src)
    have hSk₁ : B₁ᵀ = -B₁ := matrixMutation_skew hSkew k
    have hord₁ : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        a < b → 0 ≤ B₁ (L[a]) (L[b]) := by
      intro a b ha hb hab
      have hna : L[a] ≠ k := fun h ↦ hkL (h ▸ List.getElem_mem ha)
      have hnb : L[b] ≠ k := fun h ↦ hkL (h ▸ List.getElem_mem hb)
      rw [hB₁]
      simp only [hna, hnb, or_self, ↓reduceIte]
      have h := hord (a := a + 1) (b := b + 1) (by simp [ha]) (by simp [hb]) (by omega)
      simpa using h
    have hout₁ : ∀ x ∈ L, ∀ y, y ∉ L → 0 ≤ B₁ x y := by
      intro x hx y hy
      have hxk : x ≠ k := fun h ↦ hkL (h ▸ hx)
      by_cases hyk : y = k
      · subst hyk
        rw [hB₁]
        simp only [or_true, ↓reduceIte]
        have h := congrFun (congrFun hSkew x) y; simp at h
        have hpos := hk_src x
        omega
      · rw [hB₁]
        simp only [hxk, hyk, or_self, ↓reduceIte]
        exact hout x (List.mem_cons_of_mem k hx) y (by simp [hyk, hy])
    intro i j
    have hdiag_k : B k k = 0 := by
      have h := congrFun (congrFun hSkew k) k; simp at h; omega
    rw [matMutWord_cons, ih hSk₁ hndL hord₁ hout₁ i j, hB₁]
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj; simp [hkL, hdiag_k]
    · subst hi
      by_cases hjL : j ∈ L <;> simp [hkL, hj, hjL]
    · subst hj
      by_cases hiL : i ∈ L <;> simp [hkL, hi, hiL]
    · by_cases hiL : i ∈ L <;> by_cases hjL : j ∈ L <;> simp [hi, hj, hiL, hjL]

/-- **Single-Edge Bridge Flip Lemma**: If `S : Finset K` is an acyclic subset of `diagramGraph B`
attached to `K \ S` by at most one edge `(u, v)` (`v ∈ S`, `u ∉ S`), then a mutation word
`w` supported ONLY inside `S` flips `(u, v)` and leaves every other entry of `B` unchanged. -/
theorem exists_flip_bridge_edge {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (S : Finset K)
    (hAcyc : (TauCeti.diagramGraph
      (B.submatrix (Subtype.val : {x // x ∈ S} → K) Subtype.val)).IsAcyclic)
    (v u : K) (hv : v ∈ S) (hu : u ∉ S)
    (hbridge : ∀ x ∈ S, ∀ y, y ∉ S → B x y ≠ 0 → x = v ∧ y = u) :
    ∃ w : List K, (∀ k ∈ w, k ∈ S) ∧
      ∀ i j : K, (matMutWord B w) i j =
        if (i = v ∧ j = u) ∨ (i = u ∧ j = v) then -B i j else B i j := by
  obtain ⟨L, hnd, hmem, hord⟩ := exists_topological_order_of_acyclic hSkew S hAcyc
  have hji : ∀ a b, B b a = -B a b := fun a b ↦ by
    have h := congrFun (congrFun hSkew a) b; simpa using h
  have hbridge_ite : ∀ (w : List K), (∀ x, x ∈ w ↔ x ∈ S) →
      ∀ i j : K, (if (i ∈ w) ≠ (j ∈ w) then -B i j else B i j) =
        if (i = v ∧ j = u) ∨ (i = u ∧ j = v) then -B i j else B i j := by
    intro w hw i j
    by_cases hcond : (i = v ∧ j = u) ∨ (i = u ∧ j = v)
    · simp only [hcond, ↓reduceIte]
      rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hw, hv, hu]
    · simp only [hcond, ↓reduceIte]
      split_ifs with hdiff
      · by_cases hi : i ∈ w
        · have hj : j ∉ w := fun hj ↦ hdiff (by simp [hi, hj])
          by_cases h0 : B i j = 0; · simp [h0]
          · obtain ⟨rfl, rfl⟩ := hbridge i ((hw i).mp hi) j (by rwa [← hw]) h0
            exact absurd (Or.inl ⟨rfl, rfl⟩) hcond
        · have hj : j ∈ w := by by_contra hj; exact hdiff (by simp [hi, hj])
          by_cases h0 : B i j = 0; · simp [h0]
          · obtain ⟨rfl, rfl⟩ :=
              hbridge j ((hw j).mp hj) i (by rwa [← hw]) (by rw [hji]; omega)
            exact absurd (Or.inr ⟨rfl, rfl⟩) hcond
      · rfl
  rcases le_or_gt 0 (B v u) with hge | hlt
  · refine ⟨L, fun k hk ↦ (hmem k).mp hk, fun i j ↦ ?_⟩
    have hout : ∀ x ∈ L, ∀ y, y ∉ L → 0 ≤ B x y := fun x hx y hy ↦ by
      by_cases h0 : B x y = 0; · omega
      · obtain ⟨rfl, rfl⟩ := hbridge x ((hmem x).mp hx) y (by rwa [← hmem]) h0; exact hge
    rw [matMutWord_of_sources hSkew L hnd hord hout i j]; exact hbridge_ite L hmem i j
  · have hmut_neg : ∀ (M : Matrix K K ℤ) (w : List K),
        matMutWord (-M) w = -matMutWord M w := by
      intro M w; induction w generalizing M with
      | nil => rfl
      | cons k w ih =>
        rw [matMutWord_cons, matMutWord_cons, ← ih]; congr 1; ext i j
        simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, Matrix.neg_apply]
        split_ifs
        · ring
        · simp only [posPart_neg, negPart_neg]; ring
    refine ⟨L.reverse, fun k hk ↦ (hmem k).mp (List.mem_reverse.mp hk), fun i j ↦ ?_⟩
    have hord_rev : ∀ {a b : ℕ} (ha : a < L.reverse.length) (hb : b < L.reverse.length),
        a < b → 0 ≤ (-B) (L.reverse[a]) (L.reverse[b]) := fun {a b} ha hb hab ↦ by
      rw [List.getElem_reverse, List.getElem_reverse]; simp only [Matrix.neg_apply]
      have hlen : L.reverse.length = L.length := List.length_reverse
      have h := hord (a := L.length - 1 - b) (b := L.length - 1 - a)
        (by omega) (by omega) (by omega)
      have hsk := hji (L[L.length - 1 - b]'(by omega)) (L[L.length - 1 - a]'(by omega)); omega
    have hout_rev : ∀ x ∈ L.reverse, ∀ y, y ∉ L.reverse → 0 ≤ (-B) x y := by
      intro x hx y hy; simp only [Matrix.neg_apply]
      by_cases h0 : B x y = 0; · omega
      · obtain ⟨rfl, rfl⟩ := hbridge x ((hmem x).mp (List.mem_reverse.mp hx))
          y (fun hyS ↦ hy (List.mem_reverse.mpr ((hmem y).mpr hyS))) h0; omega
    have hres := matMutWord_of_sources (by rw [Matrix.transpose_neg, hSkew]) L.reverse
      (List.nodup_reverse.mpr hnd) hord_rev hout_rev i j
    rw [hmut_neg] at hres; simp only [Matrix.neg_apply, neg_neg] at hres
    rw [show (matMutWord B L.reverse) i j =
        if (i ∈ L.reverse) ≠ (j ∈ L.reverse) then -B i j else B i j by
      split_ifs at hres ⊢ <;> omega]
    exact hbridge_ite L.reverse (fun x ↦ by rw [List.mem_reverse, hmem]) i j

/-- Any two skew-symmetric `{-1, 0, 1}`-orientations of the same finite tree are
mutation-equivalent. -/
theorem exists_tree_reorient {K : Type*} [Finite K] [DecidableEq K]
    {B B' : Matrix K K ℤ} (hSk : Bᵀ = -B) (hSk' : B'ᵀ = -B')
    (h1 : ∀ i j, |B i j| ≤ 1) (h1' : ∀ i j, |B' i j| ≤ 1)
    (hTree : (TauCeti.diagramGraph B).IsTree)
    (hGeq : TauCeti.diagramGraph B = TauCeti.diagramGraph B') :
    ∃ w : List K, matMutWord B w = B' := by
  classical
  let univK : Finset K := (Set.toFinite (Set.univ : Set K)).toFinset
  have hmem_univK : ∀ x : K, x ∈ univK := fun x ↦ by simp [univK]
  let diffSet : Matrix K K ℤ → Finset (K × K) :=
    fun M ↦ (univK ×ˢ univK).filter fun p : K × K ↦ M p.1 p.2 ≠ B' p.1 p.2
  suffices h : ∀ m : ℕ, ∀ {M : Matrix K K ℤ}, Mᵀ = -M → (∀ i j, |M i j| ≤ 1) →
      TauCeti.diagramGraph M = TauCeti.diagramGraph B' → (diffSet M).card ≤ m →
      ∃ w : List K, matMutWord M w = B' from h (diffSet B).card hSk h1 hGeq le_rfl
  intro m
  induction m with
  | zero =>
    intro M _ _ _ hcard
    refine ⟨[], ?_⟩
    simp only [matMutWord_nil]; ext i j; by_contra hne
    have hmem : (i, j) ∈ diffSet M :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_univK i, hmem_univK j⟩, hne⟩
    have hpos := Finset.card_pos.mpr ⟨(i, j), hmem⟩; omega
  | succ m ih =>
    intro M hSkM h1M hGM hcard
    by_cases h0 : (diffSet M).card = 0
    · exact ih hSkM h1M hGM (by omega)
    · obtain ⟨⟨v, u⟩, hvu_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      simp only [diffSet, Finset.mem_filter, Finset.mem_product, hmem_univK, true_and] at hvu_mem
      have hTreeM : (TauCeti.diagramGraph M).IsTree := by rw [hGM, ← hGeq]; exact hTree
      have hMvu_ne : M v u ≠ 0 := by
        intro hzero
        have hadj : ¬ (TauCeti.diagramGraph M).Adj v u := by
          rw [diagramGraph_adj_iff_ne_zero hSkM]; exact not_not.mpr hzero
        rw [hGM, diagramGraph_adj_iff_ne_zero hSk'] at hadj; push Not at hadj
        exact hvu_mem (hzero.trans hadj.symm)
      have hhadj : (TauCeti.diagramGraph M).Adj v u :=
        (diagramGraph_adj_iff_ne_zero hSkM).mpr hMvu_ne
      let G := TauCeti.diagramGraph M
      let G' := G.deleteEdges {s(v, u)}
      let S : Finset K := univK.filter fun x ↦ G'.Reachable v x
      have hvS : v ∈ S := by simp [S, hmem_univK]
      have huS : u ∉ S := by
        simp only [S, Finset.mem_filter, hmem_univK, true_and]; rintro ⟨p⟩
        let hp_G : G.Walk v u := p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
        have hnotmem : s(v, u) ∉ hp_G.edges := by
          intro hmem; rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
          obtain ⟨e, he, heq⟩ := hmem
          simp only [SimpleGraph.Hom.ofLE_apply, Sym2.map_id'] at heq
          have hsub : s(v, u) ∈ G'.edgeSet := heq ▸ p.edges_subset_edgeSet he
          rw [SimpleGraph.edgeSet_deleteEdges] at hsub; exact hsub.2 (Set.mem_singleton _)
        have heq := (hTreeM.existsUnique_path v u).unique hp_G.toPath.2
          (by simp [G.ne_of_adj hhadj] : (SimpleGraph.Walk.cons hhadj SimpleGraph.Walk.nil).IsPath)
        have hmem_e : s(v, u) ∈ (SimpleGraph.Walk.cons hhadj SimpleGraph.Walk.nil).edges := by
          simp
        rw [← heq] at hmem_e
        exact hnotmem (SimpleGraph.Walk.edges_toPath_subset_edges hp_G hmem_e)
      have hAcycS : (TauCeti.diagramGraph
          (M.submatrix (Subtype.val : {x // x ∈ S} → K) Subtype.val)).IsAcyclic := by
        intro a p hp
        exact hTreeM.isAcyclic (p.map ⟨Subtype.val, fun hab ↦ by
          simpa [G, TauCeti.diagramGraph_adj] using hab⟩) (hp.map Subtype.val_injective)
      have hbridge : ∀ x ∈ S, ∀ y, y ∉ S → M x y ≠ 0 → x = v ∧ y = u := by
        intro x hx y hy hne; by_contra hnot
        have hxy' : G'.Adj x y := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨(diagramGraph_adj_iff_ne_zero hSkM).mpr hne, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnot ⟨rfl, rfl⟩
          · exact huS hx
        exact hy (Finset.mem_filter.mpr
          ⟨hmem_univK y, (Finset.mem_filter.mp hx).2.trans hxy'.reachable⟩)
      obtain ⟨w₁, _, hw₁⟩ := exists_flip_bridge_edge hSkM S hAcycS v u hvS huS hbridge
      set M₁ := matMutWord M w₁
      have hSkM₁ : M₁ᵀ = -M₁ := matMutWord_skew hSkM w₁
      have h1M₁ : ∀ i j, |M₁ i j| ≤ 1 := fun i j ↦ by
        rw [hw₁ i j]; split_ifs
        · exact (abs_neg (M i j)).symm ▸ h1M i j
        · exact h1M i j
      have hGM₁ : TauCeti.diagramGraph M₁ = TauCeti.diagramGraph B' := by
        rw [← hGM]; ext i j
        rw [diagramGraph_adj_iff_ne_zero hSkM₁, diagramGraph_adj_iff_ne_zero hSkM, hw₁ i j]
        split_ifs <;> simp
      have hM₁_vu : M₁ v u = B' v u := by
        rw [hw₁ v u]; simp only [true_and, true_or, ↓reduceIte]
        have h1a := abs_le.mp (h1M v u); have h1b := abs_le.mp (h1' v u)
        have hB'ne : B' v u ≠ 0 := by
          rw [← diagramGraph_adj_iff_ne_zero hSk', ← hGM, diagramGraph_adj_iff_ne_zero hSkM]
          exact hMvu_ne
        omega
      have hM₁_uv : M₁ u v = B' u v := by
        have h1 := congrFun (congrFun hSkM₁ v) u; have h2 := congrFun (congrFun hSk' v) u
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1 h2; omega
      have hsub : diffSet M₁ ⊂ diffSet M := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨(v, u), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hmem_univK v, hmem_univK u⟩, hvu_mem⟩,
            by simp [diffSet, hM₁_vu]⟩
        · intro ⟨i, j⟩ hij
          simp only [diffSet, Finset.mem_filter, Finset.mem_product, hmem_univK,
            true_and] at hij ⊢
          by_cases hcond : (i = v ∧ j = u) ∨ (i = u ∧ j = v)
          · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd hM₁_vu hij
            · exact absurd hM₁_uv hij
          · rw [hw₁ i j] at hij; simp only [hcond, ↓reduceIte] at hij; exact hij
      have hcard₁ : (diffSet M₁).card ≤ m := by
        have hlt := Finset.card_lt_card hsub; omega
      obtain ⟨w₂, hw₂⟩ := ih hSkM₁ h1M₁ hGM₁ hcard₁
      exact ⟨w₁ ++ w₂, by rw [matMutWord_append]; exact hw₂⟩

private def mkQuiverMat (n : ℕ) (arrows : List (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if (i, j) ∈ arrows then 1 else if (j, i) ∈ arrows then -1 else 0

private def mutStepFin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i = k ∨ j = k then -M i j
    else M i j + (M i k ⊔ 0) * (M k j ⊔ 0) - ((-M i k) ⊔ 0) * ((-M k j) ⊔ 0)

private def mutStepsFin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    List (Fin n) → Matrix (Fin n) (Fin n) ℤ
  | [] => M
  | k :: w => mutStepsFin (mutStepFin M k) w

private lemma mutStepsFin_append {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (w₁ w₂ : List (Fin n)) :
    mutStepsFin M (w₁ ++ w₂) = mutStepsFin (mutStepsFin M w₁) w₂ := by
  induction w₁ generalizing M with
  | nil => rfl
  | cons k w₁ ih => exact ih (mutStepFin M k)

private lemma matMutWord_eq_mutStepsFin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (w : List (Fin n)) : matMutWord M w = mutStepsFin M w := by
  induction w generalizing M with
  | nil => rfl
  | cons k w ih =>
    rw [matMutWord_cons, mutStepsFin, ← ih]
    congr 1; ext i j
    simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, mutStepFin,
      Matrix.of_apply, posPart_def, negPart_def]

private lemma isAcyclic_of_unique_lt_adj {m : ℕ} {G : SimpleGraph (Fin m)}
    (h : ∀ v a b : Fin m, G.Adj v a → G.Adj v b → a < v → b < v → a = b) :
    G.IsAcyclic := by
  intro u p hp
  obtain ⟨v, hv_mem, hv_max⟩ := p.support.toFinset.exists_max_image id
    ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  have hv_supp : v ∈ p.support := List.mem_toFinset.mp hv_mem
  let q := p.rotate v hv_supp
  have hq : q.IsCycle := hp.rotate hv_supp
  have hq_supp : ∀ w ∈ q.support, w ≤ v := fun w hw ↦
    hv_max w (List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff p v hv_supp).mp hw))
  cases hq_eq : q with
  | nil => exact hq.ne_nil hq_eq
  | cons hadj₁ r =>
    rename_i a
    cases hr_eq : r with
    | nil => exact G.ne_of_adj hadj₁ rfl
    | cons hadj₂ r' =>
      cases hqr_eq : q.reverse with
      | nil => exact hq.reverse.ne_nil hqr_eq
      | cons hadj_b s =>
        rename_i b
        have ha_lt : a < v :=
          lt_of_le_of_ne (hq_supp a (by rw [hq_eq]; simp)) (G.ne_of_adj hadj₁).symm
        have hb_lt : b < v := lt_of_le_of_ne
          (hq_supp b (by simpa [SimpleGraph.Walk.support_reverse] using
            (show b ∈ q.reverse.support by rw [hqr_eq]; simp))) (G.ne_of_adj hadj_b).symm
        have hab : a = b := h v a b hadj₁ hadj_b ha_lt hb_lt
        have hlen3 : 3 ≤ q.length := hq.three_le_length
        have hq_tail_head : q.support.tail[0]'(by simp [hq_eq, hr_eq]) = a := by simp [hq_eq]
        have hrev_idx : q.reverse.support[1]'(by
            rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) =
            q.support[q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
          simp only [SimpleGraph.Walk.support_reverse, List.getElem_reverse]
          congr 1; rw [SimpleGraph.Walk.length_support]; omega
        have hrev_penult : q.reverse.support[1]'(by
            rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_reverse]; omega) = b := by
          simp [hqr_eq]
        have htail_idx : q.support.tail[q.length - 2]'(by
            simp [SimpleGraph.Walk.length_support]; omega) = b := by
          rw [List.getElem_tail]
          convert hrev_idx.symm.trans hrev_penult using 2; omega
        have hidx_eq := (List.Nodup.getElem_inj_iff hq.support_nodup).mp
          (hq_tail_head.trans (hab.trans htail_idx.symm))
        omega

private lemma isTree_affineD {n : ℕ} (hn : 4 ≤ n) : (AffineDynkinType.D n).graph.IsTree := by
  refine ⟨AffineDynkinType.graph_connected (AffineDynkinType.valid_D.mpr hn),
    isAcyclic_of_unique_lt_adj fun v a b hva hvb hav hbv ↦ ?_⟩
  have ha := (AffineDynkinType.graph_D_adj hn).mp hva
  have hb := (AffineDynkinType.graph_D_adj hn).mp hvb; ext; omega

private lemma isTree_affineE6 : AffineDynkinType.E6.graph.IsTree := by
  refine ⟨AffineDynkinType.graph_connected AffineDynkinType.valid_E6,
    isAcyclic_of_unique_lt_adj fun v a b ↦ ?_⟩
  simp only [AffineDynkinType.graph_E6_adj]; revert v a b; decide

private lemma isTree_affineE7 : AffineDynkinType.E7.graph.IsTree := by
  refine ⟨AffineDynkinType.graph_connected AffineDynkinType.valid_E7,
    isAcyclic_of_unique_lt_adj fun v a b ↦ ?_⟩
  simp only [AffineDynkinType.graph_E7_adj]; revert v a b; decide

private lemma isTree_affineE8 : AffineDynkinType.E8.graph.IsTree := by
  refine ⟨AffineDynkinType.graph_connected AffineDynkinType.valid_E8,
    isAcyclic_of_unique_lt_adj fun v a b ↦ ?_⟩
  simp only [AffineDynkinType.graph_E8_adj]; revert v a b; decide

private lemma not_isMutationOneBounded_of_tree_witness {n : ℕ} {G : SimpleGraph (Fin n)}
    (hTree : G.IsTree) (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (hSk₀ : B₀ᵀ = -B₀) (h1₀ : ∀ i j, |B₀ i j| ≤ 1)
    (hG₀ : TauCeti.diagramGraph B₀ = G) (w : List (Fin n)) (i j : Fin n)
    (hbad : 2 ≤ |(mutStepsFin B₀ w) i j|) :
    ∀ B : Matrix (Fin n) (Fin n) ℤ,
      Bᵀ = -B → TauCeti.diagramGraph B = G → ¬ IsMutationOneBounded B := by
  intro B hSk hG hB
  obtain ⟨u, hu⟩ := exists_tree_reorient hSk hSk₀ (fun a b ↦ hB [] a b) h1₀
    (hG ▸ hTree) (hG.trans hG₀.symm)
  have hle := (hu ▸ isMutationOneBounded_matMutWord hB u) w i j
  rw [matMutWord_eq_mutStepsFin] at hle; omega

private def canonicalAffineDFun (n a b : ℕ) : ℤ :=
  if a + 1 = b ∧ b ≤ n - 2 then 1
  else if b + 1 = a ∧ a ≤ n - 2 then -1
  else if a = 1 ∧ b = n - 1 then 1
  else if b = 1 ∧ a = n - 1 then -1
  else if a = n - 3 ∧ b = n then 1
  else if b = n - 3 ∧ a = n then -1
  else 0

private def canonicalAffineD (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦ canonicalAffineDFun n i j

private lemma canonicalAffineD_skew {n : ℕ} (hn : 4 ≤ n) :
    (canonicalAffineD n)ᵀ = -canonicalAffineD n := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, canonicalAffineD, canonicalAffineDFun,
    Matrix.of_apply]
  split_ifs <;> omega

private lemma canonicalAffineD_abs_le_one (n : ℕ) (i j : Fin (n + 1)) :
    |canonicalAffineD n i j| ≤ 1 := by
  simp only [canonicalAffineD, canonicalAffineDFun, Matrix.of_apply]; split_ifs <;> decide

private lemma canonicalAffineD_graph {n : ℕ} (hn : 4 ≤ n) :
    TauCeti.diagramGraph (canonicalAffineD n) = (AffineDynkinType.D n).graph := by
  ext i j
  rw [diagramGraph_adj_iff_ne_zero (canonicalAffineD_skew hn), AffineDynkinType.graph_D_adj hn]
  simp only [canonicalAffineD, canonicalAffineDFun, Matrix.of_apply]; split_ifs <;> omega

private lemma canonicalAffineDFun_vals {n a b : ℕ} (hn : 4 ≤ n) :
    (canonicalAffineDFun n a b = 1 ↔
      (a + 1 = b ∧ b ≤ n - 2) ∨ (a = 1 ∧ b = n - 1) ∨ (a = n - 3 ∧ b = n)) ∧
    (canonicalAffineDFun n a b = -1 ↔
      (b + 1 = a ∧ a ≤ n - 2) ∨ (b = 1 ∧ a = n - 1) ∨ (b = n - 3 ∧ a = n)) ∧
    (canonicalAffineDFun n a b = 1 ∨ canonicalAffineDFun n a b = -1 ∨
      canonicalAffineDFun n a b = 0) := by
  unfold canonicalAffineDFun
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> (constructor <;> intro h <;> by_contra hc <;> omega)
  · split_ifs <;> (constructor <;> intro h <;> by_contra hc <;> omega)
  · split_ifs <;> simp

private lemma canonicalAffineDFun_skew {n a b : ℕ} (hn : 4 ≤ n) :
    canonicalAffineDFun n b a = -canonicalAffineDFun n a b := by
  unfold canonicalAffineDFun; split_ifs <;> omega

private lemma canonicalAffineDFun_step_k {n a a' : ℕ} (hn : 4 ≤ n) (ha : a < n + 1)
    (ha' : (a < n - 2 ∧ a' = a) ∨ (n - 2 ≤ a ∧ a' = a + 1)) :
    canonicalAffineDFun (n + 1) a' (n - 2) =
      if a = n - 3 then 1 else if a = n - 2 ∨ a = n then -1 else 0 := by
  rcases ha' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
  · obtain ⟨h1, hm1, hv⟩ :=
      canonicalAffineDFun_vals (n := n + 1) (a := _) (b := n - 2) (by omega)
    split_ifs with h₁ h₂
    · exact h1.mpr (Or.inl ⟨by omega, by omega⟩)
    · rcases h₂ with rfl | rfl
      · exact hm1.mpr (Or.inl ⟨by omega, by omega⟩)
      · exact hm1.mpr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · rcases hv with h | h | h
      · have := h1.mp h; omega
      · have := hm1.mp h; omega
      · exact h

private lemma canonicalAffineDFun_step_one_iff {n a b a' b' : ℕ} (hn : 4 ≤ n)
    (ha' : (a < n - 2 ∧ a' = a) ∨ (n - 2 ≤ a ∧ a' = a + 1))
    (hb' : (b < n - 2 ∧ b' = b) ∨ (n - 2 ≤ b ∧ b' = b + 1))
    (hnc : ¬ (a = n - 3 ∧ (b = n - 2 ∨ b = n))) :
    canonicalAffineDFun (n + 1) a' b' = 1 ↔ canonicalAffineDFun n a b = 1 := by
  rw [(canonicalAffineDFun_vals (by omega)).1, (canonicalAffineDFun_vals hn).1]
  rcases ha' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hb' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    (constructor <;> rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
      first | exact Or.inl ⟨by omega, by omega⟩
            | exact Or.inr (Or.inl ⟨by omega, by omega⟩))

private lemma canonicalAffineDFun_step_ab {n a b a' b' : ℕ} (hn : 4 ≤ n)
    (ha' : (a < n - 2 ∧ a' = a) ∨ (n - 2 ≤ a ∧ a' = a + 1))
    (hb' : (b < n - 2 ∧ b' = b) ∨ (n - 2 ≤ b ∧ b' = b + 1)) :
    canonicalAffineDFun (n + 1) a' b' =
      if (a = n - 3 ∧ (b = n - 2 ∨ b = n)) ∨ ((a = n - 2 ∨ a = n) ∧ b = n - 3) then 0
      else canonicalAffineDFun n a b := by
  obtain ⟨_, _, hv'⟩ := canonicalAffineDFun_vals (n := n + 1) (a := a') (b := b') (by omega)
  obtain ⟨_, _, hv⟩ := canonicalAffineDFun_vals (n := n) (a := a) (b := b) hn
  split_ifs with hcond
  · have hzero : ∀ x y : ℕ, x = n - 3 ∧ (y = n - 1 ∨ y = n + 1) →
        canonicalAffineDFun (n + 1) x y = 0 := fun x y ⟨hx, hy⟩ ↦ by
      unfold canonicalAffineDFun; split_ifs <;> omega
    rcases hcond with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact hzero _ _ ⟨by rcases ha' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega,
        Or.inl (by rcases hb' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)⟩
    · exact hzero _ _ ⟨by rcases ha' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega,
        Or.inr (by rcases hb' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)⟩
    · rw [← neg_eq_zero, ← canonicalAffineDFun_skew (by omega)]
      exact hzero _ _ ⟨by rcases hb' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega,
        Or.inl (by rcases ha' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)⟩
    · rw [← neg_eq_zero, ← canonicalAffineDFun_skew (by omega)]
      exact hzero _ _ ⟨by rcases hb' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega,
        Or.inr (by rcases ha' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)⟩
  · have h1iff := canonicalAffineDFun_step_one_iff hn ha' hb' (fun h ↦ hcond (Or.inl h))
    have hm1iff :
        canonicalAffineDFun (n + 1) a' b' = -1 ↔ canonicalAffineDFun n a b = -1 := by
      have h := canonicalAffineDFun_step_one_iff hn hb' ha'
        (fun h ↦ hcond (Or.inr ⟨h.2, h.1⟩))
      rw [canonicalAffineDFun_skew (by omega), canonicalAffineDFun_skew hn] at h
      exact ⟨fun hx ↦ by have := h.mp (by omega); omega,
        fun hx ↦ by have := h.mpr (by omega); omega⟩
    rcases hv with h | h | h
    · exact h.symm ▸ h1iff.mpr h
    · exact h.symm ▸ hm1iff.mpr h
    · rcases hv' with h' | h' | h'
      · have := h1iff.mp h'; omega
      · have := hm1iff.mp h'; omega
      · exact h'.trans h.symm

private lemma canonicalAffineDFun_step {n a b a' b' : ℕ} (hn : 4 ≤ n) (ha : a < n + 1)
    (hb : b < n + 1) (ha' : (a < n - 2 ∧ a' = a) ∨ (n - 2 ≤ a ∧ a' = a + 1))
    (hb' : (b < n - 2 ∧ b' = b) ∨ (n - 2 ≤ b ∧ b' = b + 1)) :
    canonicalAffineDFun (n + 1) a' b' +
      (canonicalAffineDFun (n + 1) a' (n - 2))⁺ * (canonicalAffineDFun (n + 1) (n - 2) b')⁺ -
      (canonicalAffineDFun (n + 1) a' (n - 2))⁻ * (canonicalAffineDFun (n + 1) (n - 2) b')⁻ =
      canonicalAffineDFun n a b := by
  have hak := canonicalAffineDFun_step_k hn ha ha'
  have hkb : canonicalAffineDFun (n + 1) (n - 2) b' =
      -(if b = n - 3 then 1 else if b = n - 2 ∨ b = n then -1 else 0) := by
    rw [canonicalAffineDFun_skew (by omega), canonicalAffineDFun_step_k hn hb hb']
  rw [hak, hkb, canonicalAffineDFun_step_ab hn ha' hb']
  obtain ⟨h1, hm1, _⟩ := canonicalAffineDFun_vals (n := n) (a := a) (b := b) hn
  have hvals :
      (1 : ℤ)⁺ = 1 ∧ (1 : ℤ)⁻ = 0 ∧ (-1 : ℤ)⁺ = 0 ∧ (-1 : ℤ)⁻ = 1 := by decide
  rcases hvals with ⟨h1p, h1n, hm1p, hm1n⟩
  by_cases ha1 : a = n - 3
  · by_cases hb1 : b = n - 3
    · have : ¬ (n - 3 = n - 2 ∨ n - 3 = n) := by omega
      simp [ha1, hb1, this]
    · by_cases hb2 : b = n - 2 ∨ b = n
      · trans (1 : ℤ)
        · simp only [ha1, hb1, hb2, ↓reduceIte, neg_neg, h1p, h1n, mul_one, mul_zero,
            zero_add, sub_zero, true_and, true_or]
        · rcases hb2 with rfl | rfl
          · exact (h1.mpr (Or.inl ⟨by omega, by omega⟩)).symm
          · exact (h1.mpr (Or.inr (Or.inr ⟨by omega, by omega⟩))).symm
      · simp [ha1, hb1, hb2]
  · by_cases ha2 : a = n - 2 ∨ a = n
    · by_cases hb1 : b = n - 3
      · trans (-1 : ℤ)
        · simp only [ha1, ha2, hb1, ↓reduceIte, hm1p, hm1n, mul_one, mul_zero,
            zero_add, zero_sub, true_and, or_true]
        · rcases ha2 with rfl | rfl
          · exact (hm1.mpr (Or.inl ⟨by omega, by omega⟩)).symm
          · exact (hm1.mpr (Or.inr (Or.inr ⟨by omega, by omega⟩))).symm
      · by_cases hb2 : b = n - 2 ∨ b = n <;> simp [ha1, ha2, hb1, hb2]
    · by_cases hb1 : b = n - 3
      · simp [ha1, ha2, hb1]
      · by_cases hb2 : b = n - 2 ∨ b = n <;> simp [ha1, ha2, hb1, hb2]

private lemma not_isMutationOneBounded_affineD4 :
    ∀ B : Matrix (Fin (AffineDynkinType.D 4).nodes) (Fin (AffineDynkinType.D 4).nodes) ℤ,
      Bᵀ = -B → TauCeti.diagramGraph B = (AffineDynkinType.D 4).graph →
      ¬ IsMutationOneBounded B := by
  let B₀ : Matrix (Fin 5) (Fin 5) ℤ := mkQuiverMat 5 [(0, 1), (2, 1), (1, 3), (1, 4)]
  have hSk₀ : B₀ᵀ = -B₀ := by decide
  have hG₀ : TauCeti.diagramGraph B₀ = (AffineDynkinType.D 4).graph := by
    ext (i : Fin 5) (j : Fin 5)
    rw [diagramGraph_adj_iff_ne_zero hSk₀, AffineDynkinType.graph_D_adj (n := 4) (by omega)]
    simp only [B₀, mkQuiverMat, Matrix.of_apply]; revert i j; decide
  exact not_isMutationOneBounded_of_tree_witness (isTree_affineD (by omega)) B₀ hSk₀
    (by decide) hG₀ [1, 0, 3, 4] 0 2 (by decide)

private lemma not_isMutationOneBounded_affineD :
    ∀ n : ℕ, 4 ≤ n →
      ∀ B : Matrix (Fin (AffineDynkinType.D n).nodes) (Fin (AffineDynkinType.D n).nodes) ℤ,
        Bᵀ = -B → TauCeti.diagramGraph B = (AffineDynkinType.D n).graph →
        ¬ IsMutationOneBounded B := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base => exact not_isMutationOneBounded_affineD4
  | succ n hn ih =>
    intro B hSk hG hB
    obtain ⟨w, hw⟩ := exists_tree_reorient hSk (canonicalAffineD_skew (by omega))
      (fun i j ↦ hB [] i j) (canonicalAffineD_abs_le_one (n + 1))
      (hG ▸ isTree_affineD (by omega)) (hG.trans (canonicalAffineD_graph (by omega)).symm)
    let k : Fin (n + 2) := ⟨n - 2, by omega⟩
    let M := TauCeti.matrixMutation (Function.Embedding.refl _) (canonicalAffineD (n + 1)) k
    let emb : Fin (n + 1) ↪ Fin (n + 2) := Fin.succAboveEmb k
    have hsub_eq : M.submatrix emb emb = canonicalAffineD n := by
      ext i j
      simp only [Matrix.submatrix_apply, M, TauCeti.matrixMutation_apply,
        Function.Embedding.refl_apply]
      have hne_or : ¬ (emb i = k ∨ emb j = k) := by
        rintro (h | h)
        · exact Fin.succAbove_ne k i h
        · exact Fin.succAbove_ne k j h
      simp only [hne_or, ↓reduceIte, canonicalAffineD, Matrix.of_apply]
      have he_val : ∀ r : Fin (n + 1),
          ((r : ℕ) < n - 2 ∧ (emb r : ℕ) = (r : ℕ)) ∨
          (n - 2 ≤ (r : ℕ) ∧ (emb r : ℕ) = (r : ℕ) + 1) := fun r ↦ by
        by_cases hlt : (r : ℕ) < n - 2
        · left; refine ⟨hlt, ?_⟩
          change (k.succAbove r : ℕ) = _
          rw [Fin.succAbove_of_castSucc_lt k r (by exact hlt)]; rfl
        · right; refine ⟨not_lt.mp hlt, ?_⟩
          change (k.succAbove r : ℕ) = _
          rw [Fin.succAbove_of_le_castSucc k r (by exact not_lt.mp hlt)]; rfl
      exact canonicalAffineDFun_step hn i.isLt j.isLt (he_val i) (he_val j)
    exact ih (canonicalAffineD n) (canonicalAffineD_skew hn) (canonicalAffineD_graph hn)
      (hsub_eq ▸ isMutationOneBounded_submatrix_emb emb
        (isMutationOneBounded_matMutWord (hw ▸ isMutationOneBounded_matMutWord hB w) [k]))

private lemma not_isMutationOneBounded_affineE6 :
    ∀ B : Matrix (Fin AffineDynkinType.E6.nodes) (Fin AffineDynkinType.E6.nodes) ℤ,
      Bᵀ = -B → TauCeti.diagramGraph B = AffineDynkinType.E6.graph →
      ¬ IsMutationOneBounded B := by
  let B₀ : Matrix (Fin 7) (Fin 7) ℤ :=
    mkQuiverMat 7 [(1, 0), (2, 1), (0, 3), (3, 4), (0, 5), (5, 6)]
  have hSk₀ : B₀ᵀ = -B₀ := by decide
  have hG₀ : TauCeti.diagramGraph B₀ = AffineDynkinType.E6.graph := by
    ext i j
    rw [show (TauCeti.diagramGraph B₀).Adj i j ↔ B₀ i j ≠ 0 from
      diagramGraph_adj_iff_ne_zero hSk₀ (i := i) (j := j)]
    simp only [B₀, mkQuiverMat, Matrix.of_apply]
    have hE := AffineDynkinType.graph_E6_adj (i := i) (j := j)
    rw [hE]; clear hE; revert i j; decide
  exact not_isMutationOneBounded_of_tree_witness isTree_affineE6 B₀ hSk₀
    (by decide) hG₀ [0, 5, 3, 1, 0, 6, 4] 1 2 (by decide)

private lemma not_isMutationOneBounded_affineE7 :
    ∀ B : Matrix (Fin AffineDynkinType.E7.nodes) (Fin AffineDynkinType.E7.nodes) ℤ,
      Bᵀ = -B → TauCeti.diagramGraph B = AffineDynkinType.E7.graph →
      ¬ IsMutationOneBounded B := by
  let B₀ : Matrix (Fin 8) (Fin 8) ℤ :=
    mkQuiverMat 8 [(1, 0), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)]
  have hSk₀ : B₀ᵀ = -B₀ := by decide
  have hG₀ : TauCeti.diagramGraph B₀ = AffineDynkinType.E7.graph := by
    ext i j
    rw [show (TauCeti.diagramGraph B₀).Adj i j ↔ B₀ i j ≠ 0 from
      diagramGraph_adj_iff_ne_zero hSk₀ (i := i) (j := j)]
    simp only [B₀, mkQuiverMat, Matrix.of_apply]
    have hE := AffineDynkinType.graph_E7_adj (i := i) (j := j)
    rw [hE]; clear hE; revert i j; decide
  exact not_isMutationOneBounded_of_tree_witness isTree_affineE7 B₀ hSk₀
    (by decide) hG₀ [5, 0, 2, 3, 6, 0, 5, 1, 4, 0, 3] 4 7 (by decide)

private lemma not_isMutationOneBounded_affineE8 :
    ∀ B : Matrix (Fin AffineDynkinType.E8.nodes) (Fin AffineDynkinType.E8.nodes) ℤ,
      Bᵀ = -B → TauCeti.diagramGraph B = AffineDynkinType.E8.graph →
      ¬ IsMutationOneBounded B := by
  let B₀ : Matrix (Fin 9) (Fin 9) ℤ :=
    mkQuiverMat 9 [(1, 0), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
  let B₁ : Matrix (Fin 9) (Fin 9) ℤ := mkQuiverMat 9
    [(0, 1), (0, 5), (1, 3), (1, 6), (2, 0), (3, 2), (4, 0), (5, 2), (6, 4), (6, 7), (7, 8)]
  let B₂ : Matrix (Fin 9) (Fin 9) ℤ := mkQuiverMat 9
    [(0, 5), (0, 8), (1, 0), (1, 4), (2, 3), (3, 1), (3, 6), (4, 3), (4, 7), (5, 2),
      (6, 2), (7, 1), (8, 7)]
  let B₃ : Matrix (Fin 9) (Fin 9) ℤ := mkQuiverMat 9
    [(0, 5), (0, 8), (1, 0), (2, 5), (3, 6), (4, 1), (4, 3), (4, 7), (5, 6), (6, 2),
      (6, 4), (7, 8), (8, 4)]
  have hSk₀ : B₀ᵀ = -B₀ := by decide
  have hG₀ : TauCeti.diagramGraph B₀ = AffineDynkinType.E8.graph := by
    ext i j
    rw [show (TauCeti.diagramGraph B₀).Adj i j ↔ B₀ i j ≠ 0 from
      diagramGraph_adj_iff_ne_zero hSk₀ (i := i) (j := j)]
    simp only [B₀, mkQuiverMat, Matrix.of_apply]
    have hE := AffineDynkinType.graph_E8_adj (i := i) (j := j)
    rw [hE]; clear hE; revert i j; decide
  have h1 : mutStepsFin B₀ [5, 0, 2, 4, 0] = B₁ := by decide
  have h2 : mutStepsFin B₁ [6, 1, 3, 7, 1] = B₂ := by decide
  have h3 : mutStepsFin B₂ [4, 7, 6, 2, 3] = B₃ := by decide
  have h4 : 2 ≤ |(mutStepsFin B₃ [6, 5, 6, 8]) 0 4| := by decide
  have hbad : 2 ≤ |(mutStepsFin B₀
      ([5, 0, 2, 4, 0] ++ [6, 1, 3, 7, 1] ++ [4, 7, 6, 2, 3] ++ [6, 5, 6, 8])) 0 4| := by
    simpa only [mutStepsFin_append, h1, h2, h3] using h4
  exact not_isMutationOneBounded_of_tree_witness isTree_affineE8 B₀ hSk₀
    (by decide) hG₀ _ 0 4 hbad

private lemma adj_iff_of_isContained_isTree {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (hH : H.Connected) (hG : G.IsTree) (f : H →g G) (hf : Function.Injective f) (i j : U) :
    G.Adj (f i) (f j) ↔ H.Adj i j := by
  refine ⟨fun hGadj ↦ ?_, fun hHadj ↦ f.map_rel hHadj⟩
  by_contra hnot
  obtain ⟨p, hp⟩ := (hH i j).exists_isPath
  have hlen : 2 ≤ p.length := by
    cases p with
    | nil => exact absurd rfl (G.ne_of_adj hGadj)
    | cons hadj₁ r => cases r with
      | nil => exact absurd hadj₁ hnot
      | cons _ _ => simp
  have heq := (hG.existsUnique_path (f i) (f j)).unique (hp.map hf)
    (by simp [G.ne_of_adj hGadj] : (SimpleGraph.Walk.cons hGadj SimpleGraph.Walk.nil).IsPath)
  have hlen_eq : (p.map f).length = 1 := by rw [heq]; rfl
  simp only [SimpleGraph.Walk.length_map] at hlen_eq; omega

/-- **Tree Dynkin Classification**: Every mutation-`1`-bounded skew-symmetric exchange matrix whose
underlying diagram is a finite tree is isomorphic as a graph to a valid simply-laced Dynkin
diagram. -/
theorem exists_dynkin_of_isTree_of_isMutationOneBounded {K : Type*} [Finite K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B)
    (hTree : (TauCeti.diagramGraph B).IsTree) (h1b : IsMutationOneBounded B) :
    ∃ t : TauCeti.DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
      Nonempty (TauCeti.diagramGraph B ≃g TauCeti.diagramGraph t.cartanMatrix) := by
  rw [SimpleGraph.exists_valid_isSimplyLaced_dynkinType_iso_iff]
  by_contra hno
  have hpull : ∀ {t : AffineDynkinType}, t.Valid →
      t.graph.IsContained (TauCeti.diagramGraph B) →
      ∃ M : Matrix (Fin t.nodes) (Fin t.nodes) ℤ,
        Mᵀ = -M ∧ TauCeti.diagramGraph M = t.graph ∧ IsMutationOneBounded M := by
    intro t ht ⟨f, hf⟩
    let emb : Fin t.nodes ↪ K := ⟨f, hf⟩
    have hSkM : (B.submatrix emb emb)ᵀ = -(B.submatrix emb emb) := by
      ext a b; simpa [Matrix.submatrix_apply] using congrFun (congrFun hSkew (emb a)) (emb b)
    refine ⟨B.submatrix emb emb, hSkM, ?_, isMutationOneBounded_submatrix_emb emb h1b⟩
    ext i j
    rw [diagramGraph_adj_iff_ne_zero hSkM, Matrix.submatrix_apply,
      ← diagramGraph_adj_iff_ne_zero hSkew]
    exact adj_iff_of_isContained_isTree (AffineDynkinType.graph_connected ht) hTree f hf i j
  rcases hTree.isContained_affineDynkinType_of_not_exists_dynkinType_iso hno with
    ⟨n, hn, hD⟩ | hE6 | hE7 | hE8
  · obtain ⟨M, hSkM, hGM, h1M⟩ := hpull (AffineDynkinType.valid_D.mpr hn) hD
    exact not_isMutationOneBounded_affineD n hn M hSkM hGM h1M
  · obtain ⟨M, hSkM, hGM, h1M⟩ := hpull AffineDynkinType.valid_E6 hE6
    exact not_isMutationOneBounded_affineE6 M hSkM hGM h1M
  · obtain ⟨M, hSkM, hGM, h1M⟩ := hpull AffineDynkinType.valid_E7 hE7
    exact not_isMutationOneBounded_affineE7 M hSkM hGM h1M
  · obtain ⟨M, hSkM, hGM, h1M⟩ := hpull AffineDynkinType.valid_E8 hE8
    exact not_isMutationOneBounded_affineE8 M hSkM hGM h1M

end TreeObstructions

end PaperLib.ClusterAlgebra
