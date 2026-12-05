module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.CartanMatrix
public import TauCeti.RingTheory.CentralIdempotent
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Module.Projective.Top
import TauCeti.Algebra.Module.ProjectiveCover.Multiplicity
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.Algebra.Module.Submodule.Superfluous
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Resolution.Basic
import TauCeti.RepresentationTheory.GrothendieckGroup.ProjectiveBasis
import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Idempotents.Hom
import TauCeti.RingTheory.Idempotents.Primitive.Basic
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Idempotents.Simple.Basic
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Artin Algebra Block Decomposition, Symmetric Cartan Matrices, and Global Dimension

This module (paired 1-to-1 with `ArtinBlockCartan.tex`) formalizes central primitive idempotent
block decomposition and `Ext¹`-linkage (`artinAlgebra_centralPrimitiveIdemp_blocks`),
Hom-dimension identities and symmetric Frobenius Cartan symmetry
(`cartanMatrix_basicSymmetricAlg_symmetric`), Cartan unimodularity under finite global dimension
(`globalDimFinite_cartanMatrix_unimodularDet`), and a concrete symmetric Frobenius witness over
`DualNumber k` (`blockCartan_dualNumber_symmFrob_witness`). See
`CellularCartanFactorization.lean` for quasi-hereditary cellular BGG factorization `C = Dᵀ * D`.
All proofs use standard Lean axioms.
-/

public section

namespace RepresentationTheory.AzumayaCartanCoxeter

open CategoryTheory CategoryTheory.ObjectProperty TauCeti
open Module (finrank)
open scoped Matrix

universe u v

/-! ### Section 1: Artin Algebras, Central Block Decomposition, and `Ext¹`-Linkage -/

private lemma towerNA (R A M : Type*) [Semiring R] [Ring A] [SMul R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] [IsNoetherian R M] [IsArtinian R M] :
    IsNoetherian A M ∧ IsArtinian A M :=
  ⟨isNoetherian_of_tower R inferInstance, isArtinian_of_tower R inferInstance⟩

private lemma blockCartan_isArtinianRing_of_finite (R A : Type*) [CommRing R] [IsArtinianRing R]
    [Ring A] [Algebra R A] [Module.Finite R A] : IsArtinianRing A := IsArtinianRing.of_finite R A

private lemma blockCartan_isNoetherianRing_of_finite (R A : Type*) [CommRing R] [IsArtinianRing R]
    [Ring A] [Algebra R A] [Module.Finite R A] : IsNoetherianRing A :=
  have := blockCartan_isArtinianRing_of_finite R A; inferInstance

private lemma oneSubMem {A : Type*} [Ring A] {z : A} (hz : z ∈ centralIdempotents A) :
    1 - z ∈ centralIdempotents A :=
  let ⟨hi, hc⟩ := mem_centralIdempotents.mp hz
  mem_centralIdempotents.mpr ⟨by rw [IsIdempotentElem, sub_mul, one_mul, mul_sub, mul_one, hi.eq,
    sub_self, sub_zero], Subring.sub_mem _ (Subring.one_mem _) hc⟩

private lemma centIdem_mul_prim {A : Type*} [Ring A] {z e : A} (hz : z ∈ centralIdempotents A)
    (he : IsPrimitiveIdempotent e) : z * e = 0 ∨ z * e = e := by
  have hm {w₁ w₂ : A} (hw : w₂ ∈ centralIdempotents A) : w₁ * e * (w₂ * e) = w₁ * w₂ * e := by
    rw [mul_assoc, ← mul_assoc e w₂ e, ← mul_comm_of_mem_centralIdempotents hw e, mul_assoc,
      he.isIdempotentElem.eq, ← mul_assoc]
  have hz' := oneSubMem hz; have hze := (isIdempotentElem_of_mem_centralIdempotents hz).eq
  have hs : z * e + (1 - z) * e = e := by rw [← add_mul, add_sub_cancel, one_mul]
  exact (he.eq_zero_or_eq_zero_of_add (by rw [IsIdempotentElem, hm hz, hze])
    (by rw [IsIdempotentElem, hm hz', (isIdempotentElem_of_mem_centralIdempotents hz').eq])
    (by rw [hm hz', mul_sub, mul_one, hze, sub_self, zero_mul])
    (by rw [hm hz, sub_mul, one_mul, hze, sub_self, zero_mul]) hs).imp
    id fun h0 ↦ by rwa [h0, add_zero] at hs

private lemma cornerVal_mem_cent {A : Type*} [Ring A] {e : A} (he : e ∈ centralIdempotents A)
    {c : (isIdempotentElem_of_mem_centralIdempotents he).Corner}
    (hc : c ∈ centralIdempotents (isIdempotentElem_of_mem_centralIdempotents he).Corner) :
    c.1 ∈ centralIdempotents A := by
  have hi := isIdempotentElem_of_mem_centralIdempotents he
  have hca (a : A) := (mul_comm_of_mem_centralIdempotents he a).symm
  refine mem_centralIdempotents.mpr ⟨congrArg Subtype.val
    (isIdempotentElem_of_mem_centralIdempotents hc).eq, Subring.mem_center_iff.mpr fun a ↦ ?_⟩
  have hv := congrArg Subtype.val (mul_comm_of_mem_centralIdempotents hc (hi.compress a)).symm
  simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress] at hv
  rw [show a * c.1 = e * a * e * c.1 by rw [mul_assoc, mul_assoc, hi.mul_corner_val c,
    ← mul_assoc, ← hca a, mul_assoc, hi.mul_corner_val c], hv, show c.1 * (e * a * e) = c.1 * a by
    rw [← mul_assoc, ← mul_assoc, hi.corner_val_mul c, mul_assoc, hca a, ← mul_assoc,
      hi.corner_val_mul c]]

private lemma primEqv_mul_const {A : Type*} [Ring A] {m : ℕ} {e : Fin m → A}
    (he : CompleteOrthogonalIdempotents e) (hprim : ∀ a, IsPrimitiveIdempotent (e a))
    {z : A} (hz : z ∈ centralIdempotents A) {u v : Fin m}
    (huv : Relation.EqvGen (fun a b ↦ Nonempty (Nontrivial
      ((Ideal.span {e a} : Ideal A) →ₗ[A] (Ideal.span {e b} : Ideal A)))) u v) :
    z * e u = e u ↔ z * e v = e v := by
  induction huv with
  | rel a b hab =>
    have := hab.some
    obtain ⟨φ, hφ0⟩ :=
      exists_ne (0 : (Ideal.span {e a} : Ideal A) →ₗ[A] (Ideal.span {e b} : Ideal A))
    let x : A := (φ (spanSingletonGenerator (e a)) : A)
    have hxm := apply_generator_mem_cornerSubmodule (k := ℕ) (he.idem a) φ
    have hx0 : x ≠ 0 := fun hx ↦ hφ0 <| (spanSingletonHomEquivCorner (k := ℕ)
      (he.idem a)).injective <| Subtype.ext <| by
        rw [coe_spanSingletonHomEquivCorner_apply, map_zero, ZeroMemClass.coe_zero]; exact hx
    have hxa : e a * x = x := mul_eq_self_of_mem_cornerSubmodule (he.idem a) hxm
    have hxb : x * e b = x := mul_eq_self_of_mem_cornerSubmodule_right (he.idem b) hxm
    have hswap : z * e a * x * e b = e a * (x * (z * e b)) := by
      rw [mul_comm_of_mem_centralIdempotents hz (e a)]; simp only [mul_assoc]
      rw [← mul_assoc z x, mul_comm_of_mem_centralIdempotents hz x, mul_assoc]
    refine ⟨fun h ↦ (centIdem_mul_prim hz (hprim b)).resolve_left fun h0 ↦ hx0 ?_,
      fun h ↦ (centIdem_mul_prim hz (hprim a)).resolve_left fun h0 ↦ hx0 ?_⟩
    · rw [← hxb, ← hxa, ← h, hswap, h0, mul_zero, mul_zero]
    · rw [← hxa, ← hxb, ← h, ← hswap, h0, zero_mul, zero_mul]
  | refl => exact .rfl | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

/-- **Block decomposition from primitive idempotents.** Every left Artinian ring `A` admits a
finite complete orthogonal family of central idempotents `b : Fin r → A` whose corner rings
`(hb.idem k).Corner` are nontrivial and centrally indecomposable (`{0, 1}`). -/
theorem blockCartan_exists_centralPrimitiveBlocks {A : Type*} [Ring A] [IsArtinianRing A] :
    ∃ (r : ℕ) (b : Fin r → A) (hb : CompleteOrthogonalIdempotents b),
      (∀ k, b k ∈ TauCeti.centralIdempotents A) ∧
      (∀ k, b k ≠ 0 ∧ ∀ c₁ c₂ : A, c₁ ∈ TauCeti.centralIdempotents A →
        c₂ ∈ TauCeti.centralIdempotents A → c₁ * c₂ = 0 → c₁ + c₂ = b k → c₁ = 0 ∨ c₂ = 0) ∧
      (∀ k, Nontrivial (hb.idem k).Corner ∧
        TauCeti.centralIdempotents (hb.idem k).Corner = {0, 1}) ∧
      ∃ (m : ℕ) (e : Fin m → A) (_he : CompleteOrthogonalIdempotents e)
        (_hprim : ∀ a, TauCeti.IsPrimitiveIdempotent (e a)) (blk : Fin m → Fin r),
        (∀ a, b (blk a) * e a = e a) ∧
        (∀ a₁ a₂, blk a₁ = blk a₂ ↔ Relation.EqvGen (fun u v ↦ Nonempty (Nontrivial
          ((Ideal.span {e u} : Ideal A) →ₗ[A] (Ideal.span {e v} : Ideal A)))) a₁ a₂) := by
  classical
  obtain ⟨m, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
  let s : Setoid (Fin m) := ⟨Relation.EqvGen (fun u v ↦ Nonempty (Nontrivial
    ((Ideal.span {e u} : Ideal A) →ₗ[A] (Ideal.span {e v} : Ideal A)))),
    Relation.EqvGen.is_equivalence _⟩
  let r₀ := Fintype.card (Quotient s); let σQ : Fin r₀ ≃ Quotient s := (Fintype.equivFin _).symm
  let blk : Fin m → Fin r₀ := fun a ↦ σQ.symm (Quotient.mk s a)
  let b : Fin r₀ → A := fun k ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ blk a = k), e a
  have hblk (a₁ a₂ : Fin m) : blk a₁ = blk a₂ ↔ Quotient.mk s a₁ = Quotient.mk s a₂ := by
    simp [blk]
  have hb_idem (k : Fin r₀) : IsIdempotentElem (b k) := by
    dsimp only [b]; rw [IsIdempotentElem, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha ↦ (Finset.sum_eq_single a
      (fun _ _ hne ↦ he.ortho hne.symm) fun hna ↦ (hna ha).elim).trans (he.idem a).eq
  have hb_ortho : Pairwise fun k l ↦ b k * b l = 0 := fun k l hne ↦ by
    dsimp only [b]; rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun u hu ↦ (Finset.mul_sum _ _ _).trans <| Finset.sum_eq_zero
      fun v hv ↦ he.ortho fun h ↦
        hne ((Finset.mem_filter.mp hu).2.symm.trans (h ▸ (Finset.mem_filter.mp hv).2))
  have hb : CompleteOrthogonalIdempotents b := CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨hb_ortho, (Finset.sum_fiberwise Finset.univ blk e).trans he.complete⟩
  have hcent (k : Fin r₀) : b k ∈ centralIdempotents A := by
    refine mem_centralIdempotents.mpr ⟨hb_idem k, Subring.mem_center_iff.mpr fun x ↦ ?_⟩
    have hcross (l₁ l₂ : Fin r₀) (hne : l₁ ≠ l₂) : b l₁ * x * b l₂ = 0 := by
      dsimp only [b]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero fun u hu ↦ (Finset.mul_sum _ _ _).trans <|
        Finset.sum_eq_zero fun v hv ↦ ?_
      have : Subsingleton ((Ideal.span {e u} : Ideal A) →ₗ[A] Ideal.span {e v}) :=
        not_nontrivial_iff_subsingleton.mp fun hnt ↦ hne <| by
          rw [← (Finset.mem_filter.mp hu).2, ← (Finset.mem_filter.mp hv).2, hblk]
          exact Quotient.sound (.rel u v ⟨hnt⟩)
      have : Subsingleton (cornerSubmodule ℕ (e u) (e v)) :=
        (spanSingletonHomEquivCorner (k := ℕ) (he.idem u)).symm.injective.subsingleton
      exact congrArg Subtype.val (Subsingleton.elim (⟨e u * x * e v,
        mul_mul_mem_cornerSubmodule (k := ℕ) (e u) (e v) x⟩ : cornerSubmodule ℕ (e u) (e v)) 0)
    have hw1 : (∑ i, b i) * x * b k = b k * x * b k := by
      simpa only [Finset.sum_mul] using
        Finset.sum_eq_single k (fun _ _ h ↦ hcross _ k h) fun h ↦ (h (Finset.mem_univ k)).elim
    have hw2 : b k * x * (∑ i, b i) = b k * x * b k := by
      simpa only [Finset.mul_sum] using
        Finset.sum_eq_single k (fun _ _ h ↦ hcross k _ h.symm) fun h ↦ (h (Finset.mem_univ k)).elim
    rw [show x * b k = (∑ i, b i) * x * b k by rw [hb.complete, one_mul], hw1, ← hw2,
      hb.complete, mul_one]
  have hmul_blk (a : Fin m) : b (blk a) * e a = e a := by
    dsimp only [b]; rw [Finset.sum_mul]
    refine (Finset.sum_eq_single a (fun _ _ hne ↦ he.ortho hne) fun h ↦ ?_).trans (he.idem a).eq
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)).elim
  have hrep (k : Fin r₀) : ∃ a, blk a = k :=
    let ⟨a, ha⟩ := Quotient.exists_rep (σQ k); ⟨a, by simp [blk, ha]⟩
  have hne0 (k : Fin r₀) : b k ≠ 0 :=
    let ⟨a, ha⟩ := hrep k; fun hb0 ↦ (hprim a).ne_zero (by rw [← hmul_blk a, ha, hb0, zero_mul])
  have hsplit (k : Fin r₀) (c₁ c₂ : A) (hc₁ : c₁ ∈ centralIdempotents A)
      (_ : c₂ ∈ centralIdempotents A) (hmul : c₁ * c₂ = 0) (hadd : c₁ + c₂ = b k) :
      c₁ = 0 ∨ c₂ = 0 := by
    obtain ⟨a₀, ha₀⟩ := hrep k
    have hconst (a : Fin m) (ha : blk a = k) : c₁ * e a = e a ↔ c₁ * e a₀ = e a₀ :=
      primEqv_mul_const he hprim hc₁ (Quotient.exact ((hblk a a₀).mp (ha.trans ha₀.symm)))
    have hc₁_mul : c₁ * b k = c₁ := by
      rw [← hadd, mul_add, (isIdempotentElem_of_mem_centralIdempotents hc₁).eq, hmul, add_zero]
    rcases centIdem_mul_prim hc₁ (hprim a₀) with h0 | h1
    · left; rw [← hc₁_mul]; simp only [b, Finset.mul_sum]
      exact Finset.sum_eq_zero fun a ha ↦ (centIdem_mul_prim hc₁ (hprim a)).resolve_right
        fun heq ↦ (hprim a₀).ne_zero
          ((h0.symm.trans ((hconst a (Finset.mem_filter.mp ha).2).mp heq)).symm)
    · right; have hc₁_eq : c₁ = b k := by
        rw [← hc₁_mul]; simp only [b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a ha ↦ (hconst a (Finset.mem_filter.mp ha).2).mpr h1
      rw [hc₁_eq] at hadd; exact add_left_cancel (by rw [hadd, add_zero])
  have hcorner (k : Fin r₀) : Nontrivial (hb.idem k).Corner ∧
      centralIdempotents (hb.idem k).Corner = {0, 1} :=
    ⟨⟨⟨1, 0, fun h10 ↦ hne0 k (congrArg Subtype.val h10)⟩⟩,
     Set.eq_of_subset_of_subset (fun c hc ↦ by
       have hc_c := cornerVal_mem_cent (hcent k) hc
       rcases hsplit k c.1 (1 - c).1 hc_c (cornerVal_mem_cent (hcent k) (oneSubMem hc))
         (by rw [show (1 - c).1 = b k - c.1 from rfl, mul_sub,
           (isIdempotentElem_of_mem_centralIdempotents hc_c).eq, (hb.idem k).corner_val_mul c,
           sub_self]) (by change c.1 + (b k - c.1) = b k; abel) with h0 | h0
       · exact Set.mem_insert_iff.mpr (.inl (Subtype.ext h0))
       · exact Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr
           (Subtype.ext (sub_eq_zero.mp h0).symm))))
       (by rintro c (rfl | rfl); exacts [zero_mem_centralIdempotents, one_mem_centralIdempotents])⟩
  exact ⟨r₀, b, hb, hcent, fun k ↦ ⟨hne0 k, hsplit k⟩, hcorner, m, e, he, hprim, blk,
    hmul_blk, fun a₁ a₂ ↦ (hblk a₁ a₂).trans Quotient.eq⟩

private noncomputable def blockAlgEquiv (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {r : ℕ} {b : Fin r → A} (hb : CompleteOrthogonalIdempotents b)
    (hcent : ∀ k, b k ∈ centralIdempotents A) : A ≃ₐ[R] ∀ k, (hb.idem k).Corner where
  toRingEquiv := hb.ringEquivOfIsMulCentral fun k ↦
    ⟨fun x ↦ mul_comm_of_mem_centralIdempotents (hcent k) x, fun _ _ ↦ (mul_assoc _ _ _).symm,
     fun _ _ ↦ mul_assoc _ _ _⟩
  commutes' c := funext fun k ↦ Subtype.ext <| by
    change b k * algebraMap R A c * b k = c • b k
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, (hb.idem k).eq]

/-- **Block algebra decomposition for Artin algebras.** -/
theorem blockCartan_exists_blockAlgEquiv (R A : Type*) [CommRing R] [IsArtinianRing R]
    [Ring A] [Algebra R A] [Module.Finite R A] :
    ∃ (r : ℕ) (b : Fin r → A) (hb : CompleteOrthogonalIdempotents b),
      (∀ k, b k ∈ TauCeti.centralIdempotents A) ∧
      (∀ k, Nontrivial (hb.idem k).Corner ∧
        TauCeti.centralIdempotents (hb.idem k).Corner = {0, 1}) ∧
      Nonempty (A ≃ₐ[R] ∀ k, (hb.idem k).Corner) :=
  have := blockCartan_isArtinianRing_of_finite R A
  let ⟨r, b, hb, hcent, _, hcorner, _⟩ := blockCartan_exists_centralPrimitiveBlocks (A := A)
  ⟨r, b, hb, hcent, hcorner, ⟨blockAlgEquiv R hb hcent⟩⟩

/-- Every indecomposable `A`-module lies in a unique block of a complete orthogonal central
idempotent family. -/
theorem blockCartan_existsUnique_blockIdx_of_isIndecomposable {A : Type*} [Ring A]
    {r : ℕ} {b : Fin r → A} (hb : CompleteOrthogonalIdempotents b)
    (hcent : ∀ k, b k ∈ TauCeti.centralIdempotents A) (M : Type*) [AddCommGroup M] [Module A M]
    (hM : TauCeti.IsIndecomposableModule A M) : ∃! k : Fin r, ∀ m : M, b k • m = m := by
  let f : Fin r → Module.End A M := fun k ↦ ⟨⟨fun m ↦ b k • m, fun _ _ ↦ smul_add _ _ _⟩,
    fun a m ↦ by dsimp; rw [smul_smul, smul_smul, mul_comm_of_mem_centralIdempotents (hcent k) a]⟩
  have hf_sum : ∑ k, f k = 1 := LinearMap.ext fun m ↦ by
    simp only [LinearMap.coe_sum, Finset.sum_apply, one_apply_eq_self]
    change ∑ k, b k • m = m; rw [← Finset.sum_smul, hb.complete, one_smul]
  have : Nontrivial M := hM.nontrivial; obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  obtain ⟨k, hk⟩ : ∃ k : Fin r, f k = 1 := by
    by_contra hne; replace hne := not_exists.mp hne; refine hm₀ ?_
    have h10 : (1 : Module.End A M) = 0 := hf_sum ▸ Finset.sum_eq_zero fun k _ ↦
      (hM.eq_zero_or_eq_one_of_isIdempotentElem (LinearMap.ext fun m ↦ by
        change b k • (b k • m) = b k • m; rw [smul_smul, (hb.idem k).eq])).resolve_right (hne k)
    simpa using LinearMap.congr_fun h10 m₀
  exact ⟨k, fun m ↦ LinearMap.congr_fun hk m, fun k' hk' ↦ by_contra fun hne ↦ hm₀ <| by
    rw [← hk' m₀, ← show b k • m₀ = m₀ from LinearMap.congr_fun hk m₀, smul_smul,
      hb.ortho hne, zero_smul]⟩

theorem blockCartan_same_block_of_surjective {A : Type*} [Ring A] {r : ℕ} {b : Fin r → A}
    {P S : Type*} [AddCommGroup P] [Module A P] [AddCommGroup S] [Module A S]
    {f : P →ₗ[A] S} (hf : Function.Surjective f) {k : Fin r} (hP : ∀ p : P, b k • p = p) :
    ∀ s : S, b k • s = s := fun s ↦ by obtain ⟨p, rfl⟩ := hf s; rw [← map_smul, hP p]

theorem blockCartan_subsingleton_hom_of_ne_block {A : Type*} [Ring A] {r : ℕ} {b : Fin r → A}
    (hb : CompleteOrthogonalIdempotents b)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {k l : Fin r} (hne : k ≠ l) (hM : ∀ m : M, b k • m = m) (hN : ∀ n : N, b l • n = n) :
    Subsingleton (M →ₗ[A] N) :=
  subsingleton_of_forall_eq 0 fun φ ↦ LinearMap.ext fun m ↦ by
    dsimp; rw [← hM m, map_smul, ← hN (φ m), smul_smul, hb.ortho hne, zero_smul]

private lemma extClass_eq0_iff_splitEpi {C : Type*} [Category C] [Abelian C] [HasExt C]
    {S : ShortComplex C} (hS : S.ShortExact) : hS.extClass = 0 ↔ IsSplitEpi S.g := by
  rw [← hS.isSplitMono_f_iff_isSplitEpi_g]; refine ⟨fun hz ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS S.X₁
      (Abelian.Ext.mk₀ (𝟙 S.X₁)) (n₁ := 1) rfl (by simp [hz])
    refine IsSplitMono.mk' ⟨Abelian.Ext.addEquiv₀ x, Abelian.Ext.homEquiv₀.symm.injective ?_⟩
    rwa [← Abelian.Ext.mk₀_addEquiv₀_apply x, Abelian.Ext.mk₀_comp_mk₀] at hx
  · have h := hS.extClass_comp_assoc (Abelian.Ext.mk₀ (retraction S.f)) (h := add_zero 1)
    rwa [Abelian.Ext.mk₀_comp_mk₀, IsSplitMono.id S.f, Abelian.Ext.comp_mk₀_id] at h

private lemma ext_sub_ne_blk {A : Type u} [Ring A] {r : ℕ} {b : Fin r → A}
    (hb : CompleteOrthogonalIdempotents b) {P S₁ S₂ : ModuleCat.{u} A} [Projective P]
    (f : P ⟶ S₁) (hf : Function.Surjective f.hom) {k l : Fin r} (hne : k ≠ l)
    (hP : ∀ p : P, b k • p = p) (hS₂ : ∀ s : S₂, b l • s = s) :
    Subsingleton (Abelian.Ext.{u} S₁ S₂ 1) := by
  let SC := f.hom.shortComplexKer; have hSC := f.hom.shortExact_shortComplexKer hf
  have hsub := blockCartan_subsingleton_hom_of_ne_block hb hne
    (fun x : SC.X₁ ↦ Subtype.ext (show (b k • x).1 = x.1 from hP x.1)) hS₂
  have : Subsingleton (SC.X₁ ⟶ S₂) := subsingleton_of_forall_eq 0 fun φ ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ LinearMap.congr_fun (hsub.elim φ.hom 0) x)
  have : Subsingleton (Abelian.Ext.{u} SC.X₁ S₂ 0) := Abelian.Ext.homEquiv₀.injective.subsingleton
  exact subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₃ hSC S₂ x
      (Abelian.Ext.eq_zero_of_projective _) (n₀ := 0) (zero_add 1)
    rw [← hy, Subsingleton.elim y 0, Abelian.Ext.comp_zero]

theorem blockCartan_isIndecomposable_of_isProjectiveCover {A : Type u} [Ring A]
    {I : Type v} (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (f : ∀ i, (P i).obj →ₗ[A] (S i).obj) (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) :
    ∀ i, TauCeti.IsIndecomposableModule A (P i).obj := fun i ↦ (hf i).isIndecomposableModule

private lemma ker_projCover_eq_rad {A : Type u} [Ring A] [IsArtinianRing A]
    {P S : Type u} [AddCommGroup P] [Module A P] [AddCommGroup S] [Module A S]
    [IsSimpleModule A S] {f : P →ₗ[A] S} (hf : IsProjectiveCover f) :
    LinearMap.ker f = Ring.jacobson A • (⊤ : Submodule A P) :=
  have := hf.finite; have := hf.projective; have := IsSimpleModule.nontrivial A S
  have := hf.isIndecomposableModule.isSimpleModule_quotient_jacobson_smul_top
    (isFiniteLength_of_finite A P)
  ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective hf.surjective)

theorem blockCartan_pairwise_noniso_projective_of_isProjectiveCover
    {A : Type u} [Ring A] [IsArtinianRing A]
    {I : Type v} (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (f : ∀ i, (P i).obj →ₗ[A] (S i).obj) (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) :
    Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj) := fun i j hij ↦
  ⟨fun e ↦ (hSnoniso hij).false <| ((f i).quotKerEquivOfSurjective (hf i).surjective).symm.trans
    ((Submodule.Quotient.equiv _ _ e (by rw [ker_projCover_eq_rad (hf i),
      ker_projCover_eq_rad (hf j), Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective])).trans
      ((f j).quotKerEquivOfSurjective (hf j).surjective))⟩

theorem blockCartan_isExhaustiveProjective_of_isProjectiveCover
    {A : Type u} [Ring A] [IsArtinianRing A]
    {I : Type v} (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    (f : ∀ i, (P i).obj →ₗ[A] (S i).obj) (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) :
    TauCeti.IsExhaustiveIndecomposableProjectiveFamily P := by
  rw [isExhaustiveIndecomposableProjectiveFamily_iff]; intro X hX
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp X.property
  have := hX.isSimpleModule_quotient_jacobson_smul_top (isFiniteLength_of_finite A X.obj)
  have : Module.Finite A (X.obj ⧸ Ring.jacobson A • (⊤ : Submodule A X.obj)) :=
    Module.Finite.quotient A _
  obtain ⟨i, ⟨eS⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive
    (FGModuleCat.of A (X.obj ⧸ Ring.jacobson A • (⊤ : Submodule A X.obj))) inferInstance
  have := IsSimpleModule.nontrivial A (S i)
  obtain ⟨φ, -⟩ := (IsIndecomposableModule.isProjectiveCover_of_surjective hX (S i).obj
    (eS.toLinearMap ∘ₗ (Ring.jacobson A • (⊤ : Submodule A X.obj)).mkQ)
    (eS.surjective.comp (Submodule.mkQ_surjective _))).exists_linearEquiv (hf i)
  exact ⟨i, ⟨φ⟩⟩

/-- **Hom-Cartan equivalence for projective covers.** -/
theorem blockCartan_nontrivial_hom_iff_cartanMatrix_ne_zero {A : Type u} [Ring A] [IsArtinianRing A]
    {I : Type v} [Fintype I] (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hind : ∀ i, TauCeti.IsIndecomposableModule A (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
    (hPexhaustive : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    (f : ∀ i, (P i).obj →ₗ[A] (S i).obj) (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) (i j : I) :
    Nontrivial ((P i).obj →ₗ[A] (P j).obj) ↔
      TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j ≠ 0 := by
  rw [cartanMatrix_apply]; obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp (P i).2
  have := (finiteProjectiveModules_iff.mp (P j).property).1
  obtain ⟨_, _⟩ := towerNA A A (P j).obj; obtain ⟨_, _⟩ := towerNA A A (S i).obj
  have := IsSimpleModule.nontrivial A (S i); constructor
  · intro _; obtain ⟨φ, hφ0⟩ := exists_ne (0 : (P i).obj →ₗ[A] (P j).obj)
    have hloc := (isIndecomposableModule_iff_isLocalRing_end
      (isFiniteLength_of_finite A (P i).obj)).mp (hind i)
    let π : LinearMap.range φ →ₗ[A] (S i).obj := ((LinearMap.ker φ).liftQ (f i)
      ((le_jacobson_of_ne_top_of_isLocalRing_end (fun h ↦ hφ0 (LinearMap.ker_eq_top.mp h))).trans
        (IsSemisimpleModule.jacobson_le_ker (f := f i)))).comp φ.quotKerEquivRange.symm.toLinearMap
    obtain ⟨_, _⟩ := towerNA A A (LinearMap.range φ)
    have h1 := jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv
      (S i).obj (LinearEquiv.refl A (S i).obj)
    have hle1 := jordanHolderMultiplicity_le_of_surjective (S := (S i).obj) π
      fun y ↦ let ⟨x, hx⟩ := (hf i).surjective y; ⟨⟨φ x, LinearMap.mem_range_self φ x⟩, by
        simp [π, LinearMap.quotKerEquivRange_symm_apply_image, hx]⟩
    have hle2 := jordanHolderMultiplicity_le_of_injective (S := (S i).obj)
      (LinearMap.range φ).subtype Subtype.val_injective
    exact Int.natCast_ne_zero.mpr
      (by omega : 0 < jordanHolderMultiplicity A (P j).obj (S i).obj).ne'
  · intro hne
    obtain ⟨cs, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A (P j).obj
    obtain ⟨t, ht⟩ := (jordanHolderMultiplicity_ne_zero_iff (R := A) (M := (P j).obj)
      cs hbot htop (S i).obj).mp (Int.natCast_ne_zero.mp hne)
    obtain ⟨e⟩ := isCompositionFactorAt_iff.mp ht
    obtain ⟨g, hg⟩ := Module.projective_lifting_property
      (e.toLinearMap ∘ₗ (Submodule.comap (cs t.succ).subtype (cs t.castSucc)).mkQ) (f i)
      (e.surjective.comp (Submodule.mkQ_surjective _))
    have hg0 : g ≠ 0 := fun h0 ↦
      LinearMap.ne_zero_of_surjective (hf i).surjective (by rw [← hg, h0, LinearMap.comp_zero])
    exact ⟨⟨(cs t.succ).subtype.comp g, 0, fun heq ↦
      hg0 (LinearMap.ext fun x ↦ Subtype.val_injective (LinearMap.congr_fun heq x))⟩⟩

private lemma ex_surj_ss {A : Type u} [Ring A] {N S : Type u} [AddCommGroup N] [Module A N]
    [IsSemisimpleModule A N] [IsNoetherian A N] [IsArtinian A N] [AddCommGroup S] [Module A S]
    (hm : jordanHolderMultiplicity A N S ≠ 0) :
    ∃ π : N →ₗ[A] S, Function.Surjective π := by
  obtain ⟨cs, hbot, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A N
  obtain ⟨t, ht⟩ := (jordanHolderMultiplicity_ne_zero_iff (R := A) (M := N) cs hbot htop S).mp hm
  obtain ⟨e⟩ := isCompositionFactorAt_iff.mp ht; obtain ⟨C, hKC⟩ := exists_isCompl (cs t.succ)
  exact ⟨e.toLinearMap.comp (((Submodule.comap (cs t.succ).subtype (cs t.castSucc)).mkQ).comp
    (LinearMap.linearProjOfIsCompl C (cs t.succ).subtype Subtype.val_injective
      (by simpa [Submodule.range_subtype] using hKC))),
    e.surjective.comp ((Submodule.mkQ_surjective _).comp fun x ↦
      ⟨x.1, LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ x⟩)⟩

private lemma ex_simple_ext {A : Type u} [Ring A] {I : Type v}
    (S : I → FGModuleCat.{u} A) (hSe : IsExhaustiveSimpleFamily S)
    {M : Type u} [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M] (w : I)
    (hnt : Nontrivial (Abelian.Ext.{u} (ModuleCat.of A M) (S w).obj 1)) :
    ∃ z : I, jordanHolderMultiplicity A M (S z).obj ≠ 0 ∧
      Nontrivial (Abelian.Ext.{u} (S z).obj (S w).obj 1) := by
  have hfl := isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨‹_›, ‹_›⟩; revert hnt
  refine IsFiniteLength.rec (motive := fun (M : Type u) _ _ _ ↦
    ∀ [IsNoetherian A M] [IsArtinian A M],
      Nontrivial (Abelian.Ext.{u} (ModuleCat.of A M) (S w).obj 1) →
      ∃ z : I, jordanHolderMultiplicity A M (S z).obj ≠ 0 ∧
        Nontrivial (Abelian.Ext.{u} (S z).obj (S w).obj 1))
    (fun {M} _ _ _ _ _ hnt ↦ False.elim <| not_nontrivial_iff_subsingleton.mpr
      (have : Projective (ModuleCat.of A M) := ((Limits.IsZero.iff_id_eq_zero _).mpr
        (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))).projective
       subsingleton_of_forall_eq 0 fun x ↦ Abelian.Ext.eq_zero_of_projective x) hnt)
    (fun {M} _ _ {N} _ _ ih _ _ hnt ↦ ?_) hfl
  obtain ⟨_, _⟩ := towerNA A A N; obtain ⟨_, _⟩ := towerNA A A (M ⧸ N)
  have : Module.Finite A (M ⧸ N) := ⟨IsNoetherian.noetherian _⟩
  obtain ⟨z₀, ⟨ez₀⟩⟩ :=
    (isExhaustiveSimpleFamily_iff S).mp hSe (FGModuleCat.of A (M ⧸ N)) inferInstance
  let p : ModuleCat.of A M ⟶ (S z₀).obj := ModuleCat.ofHom (ez₀.toLinearMap.comp N.mkQ)
  let SC := p.hom.shortComplexKer
  have hSC := p.hom.shortExact_shortComplexKer (ez₀.surjective.comp (Submodule.mkQ_surjective _))
  let iso : SC.X₁ ≅ ModuleCat.of A N := (LinearEquiv.ofEq _ N (by
    rw [ModuleCat.hom_ofHom, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot,
      Submodule.ker_mkQ])).toModuleIso
  by_cases htop : Nontrivial (Abelian.Ext.{u} (S z₀).obj (S w).obj 1)
  · exact ⟨z₀, (by rw [jordanHolderMultiplicity_eq_submodule_add_quotient (S := (S z₀).obj) N,
      jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ ez₀]; omega), htop⟩
  · have := not_nontrivial_iff_subsingleton.mp htop
    by_cases hN : Nontrivial (Abelian.Ext.{u} (ModuleCat.of A N) (S w).obj 1)
    · obtain ⟨z, hzm, hze⟩ := ih hN
      exact ⟨z, (by
        rw [jordanHolderMultiplicity_eq_submodule_add_quotient (S := (S z).obj) N]
        omega), hze⟩
    · have := not_nontrivial_iff_subsingleton.mp hN
      have : Subsingleton (Abelian.Ext.{u} SC.X₁ (S w).obj 1) :=
        subsingleton_of_forall_eq 0 fun x ↦ by
          simpa [← Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀] using congrArg
            (fun z ↦ (Abelian.Ext.mk₀ iso.hom).comp z (zero_add 1))
            (Subsingleton.elim ((Abelian.Ext.mk₀ iso.inv).comp x (zero_add 1)) 0)
      exact False.elim <|
        not_nontrivial_iff_subsingleton.mpr (subsingleton_of_forall_eq 0 fun x ↦ (by
          obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₂ hSC (S w).obj x
            (Subsingleton.elim _ 0)
          rw [← hy, Subsingleton.elim y 0, Abelian.Ext.comp_zero])) hnt

private lemma rad_link {A : Type u} [Ring A] [IsArtinianRing A] {I : Type v}
    (P : I → (finiteProjectiveModules A).FullSubcategory) (S : I → FGModuleCat.{u} A)
    [∀ i, IsSimpleModule A (S i)] (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSe : IsExhaustiveSimpleFamily S) (f : ∀ i, (P i).obj →ₗ[A] (S i).obj)
    (hf : ∀ i, IsProjectiveCover (f i)) (v : I) : ∀ r : ℕ, ∀ w : I,
    jordanHolderMultiplicity A ((P v).obj ⧸ ((Ring.jacobson A ^ r) •
      (⊤ : Submodule A (P v).obj))) (S w).obj ≠ 0 →
    Relation.EqvGen (fun x y ↦ Nontrivial (Abelian.Ext.{u} (S x).obj (S y).obj 1)) w v := by
  let Q := (P v).obj; let J := Ring.jacobson A; let F : ℕ → Submodule A Q := fun r ↦ (J ^ r) • ⊤
  have := (finiteProjectiveModules_iff.mp (P v).property).1; obtain ⟨_, _⟩ := towerNA A A Q
  intro r; induction r with
  | zero =>
    intro w hm; have : Subsingleton (Q ⧸ F 0) := Submodule.Quotient.subsingleton_iff.mpr
      (by dsimp only [F]; rw [Submodule.pow_zero, Submodule.one_smul])
    exact (hm (jordanHolderMultiplicity_eq_zero_of_subsingleton (S w).obj)).elim
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · intro w hm
      let eQ : (Q ⧸ F 1) ≃ₗ[A] (S v).obj := ((F 1).quotEquivOfEq (LinearMap.ker (f v))
        ((by dsimp only [F]; rw [Submodule.pow_one] : F 1 = J • (⊤ : Submodule A Q)).trans
          (ker_projCover_eq_rad (hf v)).symm)).trans
          ((f v).quotKerEquivOfSurjective (hf v).surjective)
      have : IsSimpleModule A (Q ⧸ F 1) := IsSimpleModule.congr eQ
      by_cases hwv : w = v
      · subst hwv; exact .refl _
      · exact (hm (jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule
          (S w).obj ⟨fun e ↦ (hSnoniso hwv).false (e.symm.trans eQ)⟩)).elim
    · intro w hm; let N : Submodule A (Q ⧸ F (r + 1)) := (F r).map (F (r + 1)).mkQ
      obtain ⟨_, _⟩ := towerNA A A (Q ⧸ F (r + 1)); obtain ⟨_, _⟩ := towerNA A A N
      obtain ⟨_, _⟩ := towerNA A A ((Q ⧸ F (r + 1)) ⧸ N)
      rw [jordanHolderMultiplicity_eq_submodule_add_quotient (S := (S w).obj) N,
        jordanHolderMultiplicity_eq_of_linearEquiv (Submodule.quotientQuotientEquivQuotient
          (F (r + 1)) (F r) (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ r))))
          (S w).obj] at hm
      by_cases htop : jordanHolderMultiplicity A (Q ⧸ F r) (S w).obj ≠ 0
      · exact ih w htop
      · have hlayer : jordanHolderMultiplicity A N (S w).obj ≠ 0 := by omega
        let gL : F r →ₗ[A] N := ((F (r + 1)).mkQ.comp (F r).subtype).codRestrict N
          fun x ↦ Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩
        have hg_surj : Function.Surjective gL := fun y ↦ by
          obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
        have hJ_bot : J • (⊤ : Submodule A N) = ⊥ := eq_bot_iff.mpr fun z hz ↦
          Submodule.smul_induction_on hz (fun a ha x _ ↦ Subtype.ext <| by
            obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp x.2; change a • x.1 = 0
            rw [← hyx, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            have hmem : a • y ∈ J • F r := Submodule.smul_mem_smul ha hy
            rwa [← Submodule.mul_smul, ← Submodule.pow_succ' J hr0] at hmem)
            fun _ _ ↦ Submodule.add_mem _
        have := isSemisimpleModule_quotient_jacobson_smul_top (R := A) (M := N)
        have : IsSemisimpleModule A N :=
          IsSemisimpleModule.congr (Submodule.quotEquivOfEqBot _ hJ_bot).symm
        obtain ⟨π, hπ_surj⟩ := ex_surj_ss hlayer
        let q : F r →ₗ[A] (S w).obj := π.comp gL
        let K : Submodule A Q := (LinearMap.ker q).map (F r).subtype
        have hKF : K ≤ F r := fun _ hy ↦
          let ⟨⟨_, hx⟩, _, h⟩ := Submodule.mem_map.mp hy; h ▸ hx
        let p : ModuleCat.of A (Q ⧸ K) ⟶ ModuleCat.of A (Q ⧸ F r) :=
          ModuleCat.ofHom (Submodule.factor hKF)
        let SC := p.hom.shortComplexKer
        have hSC := p.hom.shortExact_shortComplexKer (Submodule.factor_surjective hKF)
        let g0 : F r →ₗ[A] SC.X₁ := (K.mkQ.comp (F r).subtype).codRestrict _ fun x ↦ by
          simp [p, LinearMap.mem_ker, x.2]
        have hg0s : Function.Surjective g0 := fun y ↦ by
          obtain ⟨z, hz⟩ := K.mkQ_surjective y.1
          exact ⟨⟨z, by simpa [p, LinearMap.mem_ker, ← hz] using y.2⟩, Subtype.ext hz⟩
        have hg0k : LinearMap.ker g0 = LinearMap.ker q := by
          ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
          change K.mkQ x.1 = 0 ↔ q x = 0; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨fun ⟨⟨z, hz⟩, hy', h⟩ ↦ (show (⟨z, hz⟩ : F r) = x from Subtype.ext h) ▸ hy',
            fun hx ↦ ⟨x, hx, rfl⟩⟩
        let eKer : SC.X₁ ≃ₗ[A] (S w).obj := (g0.quotKerEquivOfSurjective hg0s).symm.trans
          ((Submodule.quotEquivOfEq _ _ hg0k).trans (q.quotKerEquivOfSurjective
            (hπ_surj.comp hg_surj)))
        have hExt_ne : hSC.extClass ≠ 0 := (extClass_eq0_iff_splitEpi hSC).not.mpr fun _ ↦ by
          let s := section_ p
          have h1 (b : Q ⧸ F r) : p.hom (s.hom b) = b :=
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (IsSplitEpi.id p)) b
          have hsup : LinearMap.ker p.hom ⊔ LinearMap.range s.hom = ⊤ := eq_top_iff.mpr fun z _ ↦ by
            simpa using Submodule.add_mem_sup (show z - s.hom (p.hom z) ∈ LinearMap.ker p.hom by
              simp [h1]) (LinearMap.mem_range_self s.hom (p.hom z))
          have hker_J : LinearMap.ker p.hom ≤ J • (⊤ : Submodule A (Q ⧸ K)) := fun z hz ↦ by
            obtain ⟨y, rfl⟩ := K.mkQ_surjective z
            rw [← Submodule.range_mkQ K, ← Submodule.map_top, ← Submodule.map_smul'']
            exact Submodule.mem_map_of_mem (Submodule.smul_mono_left (Ideal.pow_le_self hr0)
              (by simpa [p, LinearMap.mem_ker] using hz))
          have hs_surj : Function.Surjective s.hom := LinearMap.range_eq_top.mp
            (((isSuperfluous_smul_top_of_isNilpotent (IsArtinianRing.isNilpotent_jacobson
              (R := A))).mono hker_J).eq_top_of_sup_eq_top hsup)
          have hsub : Subsingleton SC.X₁ := subsingleton_of_forall_eq 0 fun a ↦ Subtype.ext <| by
            obtain ⟨b, hb⟩ := hs_surj a.1
            rw [← hb, show b = 0 from by rw [← h1 b, hb, LinearMap.mem_ker.mp a.2], map_zero]; rfl
          exact not_nontrivial_iff_subsingleton.mpr (eKer.toEquiv.subsingleton_congr.mp hsub)
            (IsSimpleModule.nontrivial A (S w))
        let iso : SC.X₁ ≅ (S w).obj := eKer.toModuleIso
        have hnt_ext : Nontrivial (Abelian.Ext.{u} (ModuleCat.of A (Q ⧸ F r)) (S w).obj 1) :=
          ⟨⟨hSC.extClass.comp (Abelian.Ext.mk₀ iso.hom) (add_zero 1), 0, fun heq ↦ hExt_ne <| by
            simpa [Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀] using
              congrArg (fun z ↦ z.comp (Abelian.Ext.mk₀ iso.inv) (add_zero 1)) heq⟩⟩
        obtain ⟨_, _⟩ := towerNA A A (Q ⧸ F r)
        obtain ⟨z, hzm, hze⟩ := ex_simple_ext S hSe w hnt_ext
        exact .trans _ z _ (.symm _ _ (.rel z w hze)) (ih z hzm)

private lemma eqv_of_rel {α : Type*} {r s : α → α → Prop} (hs : Equivalence s)
    (hrs : ∀ a b, r a b → s a b) {a b : α} (h : Relation.EqvGen r a b) : s a b := by
  induction h with
  | rel _ _ h => exact hrs _ _ h | refl _ => exact hs.refl _
  | symm _ _ _ ih => exact hs.symm ih | trans _ _ _ _ _ h1 h2 => exact hs.trans h1 h2

/-- **Block decomposition and `Ext¹`-linkage theorem for Artin algebras.** -/
theorem artinAlgebra_centralPrimitiveIdemp_blocks {R : Type*} {A : Type u}
    [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A]
    {I : Type v} [Fintype I]
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (f : ∀ i, (P i).obj →ₗ[A] (S i).obj) (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) :
    let _ : IsArtinianRing A := IsArtinianRing.of_finite R A
    IsArtinianRing A ∧ IsNoetherianRing A ∧
    ∃ (r : ℕ) (b : Fin r → A) (hb : CompleteOrthogonalIdempotents b),
      (∀ k, b k ∈ TauCeti.centralIdempotents A) ∧
      (∀ k, b k ≠ 0 ∧ ∀ c₁ c₂ : A, c₁ ∈ TauCeti.centralIdempotents A →
        c₂ ∈ TauCeti.centralIdempotents A → c₁ * c₂ = 0 → c₁ + c₂ = b k → c₁ = 0 ∨ c₂ = 0) ∧
      (∀ k, Nontrivial (hb.idem k).Corner ∧
        TauCeti.centralIdempotents (hb.idem k).Corner = {0, 1}) ∧
      Nonempty (A ≃ₐ[R] ∀ k, (hb.idem k).Corner) ∧
      (∀ i : I, ∃! k : Fin r,
        (∀ x : (S i).obj, b k • x = x) ∧ (∀ y : (P i).obj, b k • y = y)) ∧
      (∀ i j : I,
        (∃ k : Fin r, (∀ x : (S i).obj, b k • x = x) ∧ (∀ y : (S j).obj, b k • y = y)) ↔
          Relation.EqvGen (fun u v ↦ Nontrivial (Abelian.Ext.{u} (S u).obj (S v).obj 1)) i j) ∧
      (∀ i j : I,
        (∃ k : Fin r, (∀ x : (S i).obj, b k • x = x) ∧ (∀ y : (S j).obj, b k • y = y)) ↔
          Relation.EqvGen (fun u v ↦ TauCeti.cartanMatrix P S
            (blockCartan_isIndecomposable_of_isProjectiveCover P S f hf)
            (blockCartan_pairwise_noniso_projective_of_isProjectiveCover P S hSnoniso f hf)
            (blockCartan_isExhaustiveProjective_of_isProjectiveCover P S hSexhaustive f hf)
            hSnoniso hSexhaustive u v ≠ 0) i j) ∧
      (∀ i j : I,
        (∃ k : Fin r, (∀ x : (S i).obj, b k • x = x) ∧ (∀ y : (S j).obj, b k • y = y)) ↔
          Relation.EqvGen (fun u v ↦ Nonempty (Nontrivial ((P u).obj →ₗ[A] (P v).obj))) i j) := by
  classical
  have hArt := blockCartan_isArtinianRing_of_finite R A
  have hNoeth := blockCartan_isNoetherianRing_of_finite R A
  have hind := blockCartan_isIndecomposable_of_isProjectiveCover P S f hf
  have hPnoniso := blockCartan_pairwise_noniso_projective_of_isProjectiveCover P S hSnoniso f hf
  have hPexh := blockCartan_isExhaustiveProjective_of_isProjectiveCover P S hSexhaustive f hf
  let C := cartanMatrix P S hind hPnoniso hPexh hSnoniso hSexhaustive
  obtain ⟨r, b, hb, hcent, hsplit, hcorner, m, e, he, hprim, blk, hmul_blk, hblk_eqv⟩ :=
    blockCartan_exists_centralPrimitiveBlocks (A := A)
  have hassign (i : I) :
      ∃! k : Fin r, (∀ x : (S i).obj, b k • x = x) ∧ (∀ y : (P i).obj, b k • y = y) :=
    let ⟨k, hk, hu⟩ :=
      blockCartan_existsUnique_blockIdx_of_isIndecomposable hb hcent (P i).obj (hind i)
    ⟨k, ⟨blockCartan_same_block_of_surjective (hf i).surjective hk, hk⟩, fun k' ⟨_, hP⟩ ↦ hu k' hP⟩
  choose κ hκ using fun a : Fin m ↦
    have : Module.Finite A (Ideal.span {e a} : Ideal A) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
    have : Module.Projective A (Ideal.span {e a} : Ideal A) := (he.idem a).projective_span_singleton
    (isExhaustiveIndecomposableProjectiveFamily_iff P).mp hPexh
      ⟨ModuleCat.of A (Ideal.span {e a} : Ideal A), finiteProjectiveModules_iff.mpr
        ⟨inferInstance, inferInstance⟩⟩ (hprim a).isIndecomposableModule
  have hκ_surj : Function.Surjective κ := fun i ↦ by
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp (P i).property
    obtain ⟨a, ⟨φ⟩⟩ := he.exists_nonempty_linearEquiv_span_singleton hprim (P i).obj (hind i)
    exact ⟨a, by_contra fun hne ↦ (hPnoniso (Ne.symm hne)).false (φ.trans (hκ a).some)⟩
  have hκ_S (a : Fin m) : ∀ s : (S (κ a)).obj, b (blk a) • s = s :=
    blockCartan_same_block_of_surjective (hf (κ a)).surjective fun x ↦ by
      obtain ⟨φ⟩ := hκ a
      have hsp (y : (Ideal.span {e a} : Ideal A)) : b (blk a) • y = y := Subtype.ext <| by
        obtain ⟨r₀, hr₀⟩ := Ideal.mem_span_singleton'.mp y.2; change b (blk a) * y.1 = y.1
        rw [← hr₀, ← mul_assoc, mul_comm_of_mem_centralIdempotents (hcent _) r₀, mul_assoc,
          hmul_blk a]
      simpa [map_smul] using congrArg φ (hsp (φ.symm x))
  have hS_u {i : I} {k l : Fin r} (hk : ∀ x : (S i).obj, b k • x = x)
      (hl : ∀ x : (S i).obj, b l • x = x) : k = l := by_contra fun hne ↦
    have : Nontrivial (S i).obj := IsSimpleModule.nontrivial A (S i)
    let ⟨x, hx⟩ := exists_ne (0 : (S i).obj)
    hx (by rw [← hk x, ← hl x, smul_smul, hb.ortho hne, zero_smul])
  let sameBlk : I → I → Prop := fun i j ↦
    ∃ k : Fin r, (∀ x : (S i).obj, b k • x = x) ∧ (∀ y : (S j).obj, b k • y = y)
  have hsame_eqv : Equivalence sameBlk :=
    ⟨fun i ↦ let ⟨k, hk, _⟩ := (hassign i).exists; ⟨k, hk, hk⟩, fun ⟨k, h1, h2⟩ ↦ ⟨k, h2, h1⟩,
     fun ⟨k₁, h1, h2⟩ ⟨_, h2', h3⟩ ↦ ⟨k₁, h1, (hS_u h2 h2') ▸ h3⟩⟩
  have hExt_same : ∀ i j,
      Relation.EqvGen (fun u v ↦ Nontrivial (Abelian.Ext.{u} (S u).obj (S v).obj 1)) i j →
      sameBlk i j := fun i j ↦ eqv_of_rel hsame_eqv fun u v huv ↦ by
    obtain ⟨k, hkS, hkP⟩ := (hassign u).exists; obtain ⟨l, hlS, _⟩ := (hassign v).exists
    exact ⟨k, hkS, (by_contra fun hne ↦ not_nontrivial_iff_subsingleton.mpr
      (ext_sub_ne_blk hb (ModuleCat.ofHom (f u)) (hf u).surjective hne hkP hlS) huv) ▸ hlS⟩
  have hsame_Hom : ∀ i j, sameBlk i j →
      Relation.EqvGen (fun u v ↦ Nonempty (Nontrivial ((P u).obj →ₗ[A] (P v).obj))) i j := by
    intro i j ⟨k, hki, hkj⟩; obtain ⟨a₁, rfl⟩ := hκ_surj i; obtain ⟨a₂, rfl⟩ := hκ_surj j
    have heqv := (hblk_eqv a₁ a₂).mp ((hS_u (hκ_S a₁) hki).trans (hS_u hkj (hκ_S a₂)))
    clear hki hkj; induction heqv with
    | rel u v huv =>
      have := huv.some; obtain ⟨φu⟩ := hκ u; obtain ⟨φv⟩ := hκ v
      obtain ⟨ψ, hψ0⟩ := exists_ne (0 : (Ideal.span {e u} : Ideal A) →ₗ[A] Ideal.span {e v})
      exact .rel _ _ ⟨⟨φv.toLinearMap.comp (ψ.comp φu.symm.toLinearMap), 0, fun h0 ↦ hψ0
        (LinearMap.ext fun x ↦ φv.injective (by simpa using LinearMap.congr_fun h0 (φu x)))⟩⟩
    | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂
  have hHC (i j : I) : Relation.EqvGen (fun u v ↦
      Nonempty (Nontrivial ((P u).obj →ₗ[A] (P v).obj))) i j ↔
      Relation.EqvGen (fun u v ↦ C u v ≠ 0) i j :=
    have hstep (u v : I) := nonempty_prop.trans (blockCartan_nontrivial_hom_iff_cartanMatrix_ne_zero
      P S hind hPnoniso hPexh hSnoniso hSexhaustive f hf u v)
    ⟨.mono (fun u v ↦ (hstep u v).mp) _ _, .mono (fun u v ↦ (hstep u v).mpr) _ _⟩
  have hCE : ∀ i j, Relation.EqvGen (fun u v ↦ C u v ≠ 0) i j →
      Relation.EqvGen (fun u v ↦ Nontrivial (Abelian.Ext.{u} (S u).obj (S v).obj 1)) i j := by
    obtain ⟨mJ, hmJ⟩ := IsArtinianRing.isNilpotent_jacobson (R := A)
    exact fun i j ↦ eqv_of_rel (Relation.EqvGen.is_equivalence _) fun u v h ↦ by
      dsimp only [C] at h; rw [cartanMatrix_apply] at h; obtain ⟨_, _⟩ := towerNA A A (P v).obj
      obtain ⟨_, _⟩ := towerNA A A ((P v).obj ⧸ ((Ring.jacobson A ^ mJ) •
        (⊤ : Submodule A (P v).obj)))
      let eb : ((P v).obj ⧸ ((Ring.jacobson A ^ mJ) • (⊤ : Submodule A (P v).obj))) ≃ₗ[A]
          (P v).obj :=
        (Submodule.quotEquivOfEq _ ⊥ (by rw [hmJ, Ideal.zero_eq_bot, Submodule.bot_smul])).trans
          (Submodule.quotEquivOfEqBot _ rfl)
      exact rad_link P S hSnoniso hSexhaustive f hf v mJ u
        (by rw [jordanHolderMultiplicity_eq_of_linearEquiv eb]; exact Int.natCast_ne_zero.mp h)
  exact ⟨blockCartan_isArtinianRing_of_finite R A, blockCartan_isNoetherianRing_of_finite R A,
    r, b, hb, hcent, hsplit, hcorner, ⟨blockAlgEquiv R hb hcent⟩, hassign,
    fun i j ↦ ⟨fun h ↦ hCE i j ((hHC i j).mp (hsame_Hom i j h)), hExt_same i j⟩,
    fun i j ↦ ⟨fun h ↦ (hHC i j).mp (hsame_Hom i j h), fun h ↦ hExt_same i j (hCE i j h)⟩,
    fun i j ↦ ⟨hsame_Hom i j, fun h ↦ hExt_same i j (hCE i j ((hHC i j).mp h))⟩⟩

/-! ### Section 2: Hom-Dimension Identity and Symmetric Frobenius Algebras -/

private def lmCongr {k A M₁ M₂ N₁ N₂ : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module k M₂] [Module A M₂] [IsScalarTower k A M₂]
    [AddCommGroup N₁] [Module A N₁]
    [AddCommGroup N₂] [Module k N₂] [Module A N₂] [IsScalarTower k A N₂]
    (e₁ : M₁ ≃ₗ[A] N₁) (e₂ : M₂ ≃ₗ[A] N₂) : (M₁ →ₗ[A] M₂) ≃ₗ[k] (N₁ →ₗ[A] N₂) :=
  { toFun := fun g ↦ e₂.toLinearMap.comp (g.comp e₁.symm.toLinearMap),
    invFun := fun h ↦ e₂.symm.toLinearMap.comp (h.comp e₁.toLinearMap),
    left_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp,
    right_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp,
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp,
    map_smul' := fun c g ↦ LinearMap.ext fun n ↦ by
      change e₂ (c • g (e₁.symm n)) = c • e₂ (g (e₁.symm n))
      rw [← algebraMap_smul A c, ← algebraMap_smul A c, map_smul] }

private lemma pcComp {A P' P M : Type*} [Ring A] [AddCommGroup P'] [Module A P']
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M] {f : P →ₗ[A] M}
    (hf : IsProjectiveCover f) (e : P' ≃ₗ[A] P) : IsProjectiveCover (f.comp e.toLinearMap) := by
  have hk : LinearMap.ker (f.comp e.toLinearMap) = (LinearMap.ker f).map e.symm.toLinearMap := by
    ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.mem_map]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨_, hy, hyx⟩ ↦ by subst hyx; simpa⟩
  have := hf.projective
  exact ⟨Module.Projective.of_equiv e.symm, fun m ↦ let ⟨p, hp⟩ := hf.surjective m
    ⟨e.symm p, by simp [hp]⟩, hk ▸ hf.isSuperfluous_ker.map e.symm.toLinearMap⟩

/-- **Hom-dimension Cartan entry identity.** For a finite-dimensional `k`-algebra `A`,
`C_{i,j} * dim_k End_A(S_i) = dim_k Hom_A(P_i, P_j)`. -/
theorem blockCartan_cartanMatrix_mul_finrank_end {k : Type*} {A : Type u}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] {I : Type v} [Fintype I]
    (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    [∀ i, Module k (P i).obj] [∀ i, IsScalarTower k A (P i).obj]
    [∀ i, Module k (S i).obj] [∀ i, IsScalarTower k A (S i).obj]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    (f : ∀ i, (P i).obj →ₗ[A] (S i).obj) (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) (i j : I) :
    let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
    TauCeti.cartanMatrix P S
      (blockCartan_isIndecomposable_of_isProjectiveCover P S f hf)
      (blockCartan_pairwise_noniso_projective_of_isProjectiveCover P S hSnoniso f hf)
      (blockCartan_isExhaustiveProjective_of_isProjectiveCover P S hSexhaustive f hf)
      hSnoniso hSexhaustive i j * (Module.finrank k (Module.End A (S i).obj) : ℤ) =
      (Module.finrank k ((P i).obj →ₗ[A] (P j).obj) : ℤ) := by
  dsimp only; have := blockCartan_isArtinianRing_of_finite k A
  have := (finiteProjectiveModules_iff.mp (P j).property).1
  have : FiniteDimensional k (P j).obj := Module.Finite.trans A (P j).obj
  obtain ⟨_, _⟩ := towerNA A A (P j).obj; rw [cartanMatrix_apply]
  exact_mod_cast ((hf i).finrank_linearMap_eq_jordanHolderMultiplicity_mul_finrank_end (k := k)
    (P j).obj).symm

/-- **Split-field Hom-dimension identity.** Over a splitting field where
`dim_k End_A(S_i) = 1`, `C_{i,j} = dim_k Hom_A(P_i, P_j)`. -/
theorem blockCartan_cartanMatrix_eq_finrank_hom {k : Type*} {A : Type u}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] {I : Type v} [Fintype I]
    (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    [∀ i, Module k (P i).obj] [∀ i, IsScalarTower k A (P i).obj]
    [∀ i, Module k (S i).obj] [∀ i, IsScalarTower k A (S i).obj]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    (f : ∀ i, (P i).obj →ₗ[A] (S i).obj) (hf : ∀ i, TauCeti.IsProjectiveCover (f i))
    (hsplit : ∀ i, Module.finrank k (Module.End A (S i).obj) = 1) (i j : I) :
    let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
    TauCeti.cartanMatrix P S
      (blockCartan_isIndecomposable_of_isProjectiveCover P S f hf)
      (blockCartan_pairwise_noniso_projective_of_isProjectiveCover P S hSnoniso f hf)
      (blockCartan_isExhaustiveProjective_of_isProjectiveCover P S hSexhaustive f hf)
      hSnoniso hSexhaustive i j =
      (Module.finrank k ((P i).obj →ₗ[A] (P j).obj) : ℤ) := by
  dsimp only
  have h := blockCartan_cartanMatrix_mul_finrank_end (k := k) P S hSnoniso hSexhaustive f hf i j
  dsimp only at h; rwa [hsplit i, Nat.cast_one, mul_one] at h

/-- **Symmetric Frobenius corner pairing.** Given a symmetric Frobenius functional `φ : A →ₗ[k] k`
and idempotents `e, f : A`, the pairing `(x, y) ↦ φ (x * y)` between `e A f` and `f A e` is
perfect, whence `dim_k (e A f) = dim_k (f A e)`. -/
def symmFrobCornerPairing {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (φ : A →ₗ[k] k) (e f : A) :
    TauCeti.cornerSubmodule k e f →ₗ[k] TauCeti.cornerSubmodule k f e →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y ↦ φ (x.1 * y.1))
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, add_mul, map_add])
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, mul_add, map_add])
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, mul_smul_comm, map_smul, smul_eq_mul])

theorem symmFrobCornerPairing_def {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (φ : A →ₗ[k] k) (e f : A) :
    symmFrobCornerPairing φ e f =
      LinearMap.mk₂ k (fun x y ↦ φ (x.1 * y.1))
        (fun _ _ _ ↦ by simp only [Submodule.coe_add, add_mul, map_add])
        (fun _ _ _ ↦ by simp only [SetLike.val_smul, smul_mul_assoc, map_smul, smul_eq_mul])
        (fun _ _ _ ↦ by simp only [Submodule.coe_add, mul_add, map_add])
        (fun _ _ _ ↦ by simp only [SetLike.val_smul, mul_smul_comm, map_smul, smul_eq_mul]) := by
  rw [symmFrobCornerPairing]

@[simp, grind =]
theorem symmFrobCornerPairing_apply {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (φ : A →ₗ[k] k) (e f : A) (x : TauCeti.cornerSubmodule k e f)
    (y : TauCeti.cornerSubmodule k f e) :
    symmFrobCornerPairing φ e f x y = φ (x.1 * y.1) := by
  rw [symmFrobCornerPairing, LinearMap.mk₂_apply]

theorem symmFrobCornerPairing_isPerfPair {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] {φ : A →ₗ[k] k} (hφ : φ.IsSymmetricFrobeniusFunctional)
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (symmFrobCornerPairing φ e f).IsPerfPair := by
  have hl {u v : A} (hu : IsIdempotentElem u) (hv : IsIdempotentElem v)
      (x : cornerSubmodule k u v) (hx : ∀ y : cornerSubmodule k v u, φ (x.1 * y.1) = 0) :
      x = 0 := Subtype.ext <| hφ.isFrobeniusFunctional.eq_zero_of_forall_left fun a ↦ by
    have h0 := hx ⟨v * a * u, mul_mul_mem_cornerSubmodule (k := k) v u a⟩
    rwa [← mul_assoc, ← mul_assoc, mul_eq_self_of_mem_cornerSubmodule_right hv x.2,
      ← hφ.apply_mul_comm, ← mul_assoc, mul_eq_self_of_mem_cornerSubmodule hu x.2] at h0
  exact LinearMap.IsPerfPair.of_injective
    (fun x y hxy ↦ sub_eq_zero.mp (hl he hf (x - y) fun z ↦ by
      rw [Submodule.coe_sub, sub_mul, map_sub, sub_eq_zero]; exact LinearMap.congr_fun hxy z))
    (fun x y hxy ↦ sub_eq_zero.mp (hl hf he (x - y) fun z ↦ by
      rw [Submodule.coe_sub, sub_mul, map_sub, sub_eq_zero]
      have h1 := LinearMap.congr_fun hxy z; change φ (z.1 * x.1) = φ (z.1 * y.1) at h1
      rwa [hφ.apply_mul_comm z.1 x.1, hφ.apply_mul_comm z.1 y.1] at h1))

theorem blockCartan_finrank_cornerSubmodule_symm {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] {φ : A →ₗ[k] k} (hφ : φ.IsSymmetricFrobeniusFunctional)
    {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Module.finrank k (TauCeti.cornerSubmodule k e f) =
      Module.finrank k (TauCeti.cornerSubmodule k f e) :=
  let _ := symmFrobCornerPairing_isPerfPair hφ he hf
  Module.finrank_of_isPerfPair (symmFrobCornerPairing φ e f)

/-- **Cartan matrix symmetry for split symmetric Frobenius algebras.** If `A` is a
finite-dimensional symmetric Frobenius algebra over a field `k` splitting every simple `A`-module
(`dim_k End_A(S_i) = 1`), then its Cartan matrix is symmetric: `Cᵀ = C`. -/
theorem cartanMatrix_basicSymmetricAlg_symmetric (k : Type*) {A : Type u}
    [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] {I : Type v} [Fintype I]
    (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    [∀ i, Module k (S i).obj] [∀ i, IsScalarTower k A (S i).obj]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    (f : ∀ i, (P i).obj →ₗ[A] (S i).obj) (hf : ∀ i, TauCeti.IsProjectiveCover (f i))
    (φ : A →ₗ[k] k) (hφ : φ.IsSymmetricFrobeniusFunctional)
    (hsplit : ∀ i, Module.finrank k (Module.End A (S i).obj) = 1) :
    let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
    let C := TauCeti.cartanMatrix P S
      (blockCartan_isIndecomposable_of_isProjectiveCover P S f hf)
      (blockCartan_pairwise_noniso_projective_of_isProjectiveCover P S hSnoniso f hf)
      (blockCartan_isExhaustiveProjective_of_isProjectiveCover P S hSexhaustive f hf)
      hSnoniso hSexhaustive
    Cᵀ = C := by
  dsimp only; have : IsArtinianRing A := blockCartan_isArtinianRing_of_finite k A
  obtain ⟨m, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
  choose a ha using fun i : I ↦ show ∃ a : Fin m,
      Nonempty ((Ideal.span {e a} : Ideal A) ≃ₗ[A] (P i).obj) from by
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp (P i).property
    obtain ⟨a, ⟨ψ⟩⟩ :=
      he.exists_nonempty_linearEquiv_span_singleton hprim (P i).obj (hf i).isIndecomposableModule
    exact ⟨a, ⟨ψ.symm⟩⟩
  have hcov (i : I) := pcComp (hf i) (ha i).some
  have hcol (i j : I) : TauCeti.cartanMatrix P S
      (blockCartan_isIndecomposable_of_isProjectiveCover P S f hf)
      (blockCartan_pairwise_noniso_projective_of_isProjectiveCover P S hSnoniso f hf)
      (blockCartan_isExhaustiveProjective_of_isProjectiveCover P S hSexhaustive f hf)
      hSnoniso hSexhaustive i j =
      (finrank k (cornerSubmodule k (e (a i)) (e (a j))) : ℤ) := by
    rw [cartanMatrix_apply]; have := (finiteProjectiveModules_iff.mp (P j).2).1
    have : Module.Finite A (Ideal.span {e (a j)} : Ideal A) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
    have : FiniteDimensional k (Ideal.span {e (a j)} : Ideal A) := Module.Finite.trans A _
    obtain ⟨_, _⟩ := towerNA A A (P j).obj; obtain ⟨_, _⟩ :=
      towerNA A A (Ideal.span {e (a j)} : Ideal A)
    change (jordanHolderMultiplicity A (P j).obj (S i).obj : ℤ) = _
    rw [jordanHolderMultiplicity_eq_of_linearEquiv (ha j).some.symm _,
      ← (hcov i).finrank_linearMap_eq_jordanHolderMultiplicity (hsplit i) _,
      (spanSingletonHomEquivCorner (k := k) (he.idem (a i)) (f := e (a j))).finrank_eq]
  ext i j; rw [Matrix.transpose_apply, hcol j i, hcol i j,
    blockCartan_finrank_cornerSubmodule_symm hφ (he.idem (a j)) (he.idem (a i))]

/-! ### Section 3: Finite Global Dimension and Unimodularity of the Cartan Matrix -/

private lemma admitsFinRes {A : Type u} [Ring A] [IsNoetherianRing A] : ∀ (n : ℕ)
    (M : ModuleCat.{u} A), Module.Finite A M → HasProjectiveDimensionLE M n →
    (ExactStructure.abelian (ModuleCat.{u} A)).admitsFiniteResolution (finiteProjectiveModules A) M
  | 0, M, hfin, hpd =>
    have : Module.Projective A M := @ModuleCat.projective_of_module_projective A _ M _
      ((projective_iff_hasProjectiveDimensionLE_zero M).mpr hpd)
    ExactStructure.le_admitsFiniteResolution _ _ M
      (finiteProjectiveModules_iff.mpr ⟨hfin, inferInstance⟩)
  | n + 1, M, _, hpd => by
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' A M
    have : IsNoetherian A (Fin m → A) := isNoetherian_of_tower A inferInstance
    exact ExactStructure.admitsFiniteResolution_of_conflation
      (E := ExactStructure.abelian (ModuleCat.{u} A)) (P := finiteProjectiveModules A)
      (finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩)
      ((ExactStructure.abelian_conflation _).mpr
        ((ModuleCat.ofHom p).hom.shortExact_shortComplexKer hp))
      (admitsFinRes n _ ⟨IsNoetherian.noetherian _⟩
        ((LinearMap.hasProjectiveDimensionLE_succ_iff_ker (R := A) hp n).mp hpd))

/-- **Unimodularity of the Cartan matrix under finite global dimension.** If an Artinian ring `A`
has finite global dimension `TauCeti.globalDimension.{u} A < ⊤`, then every finitely generated
`A`-module admits a finite resolution by finitely generated projectives, the Cartan map
`K₀(proj A) → G₀(mod A)` is bijective, and every Cartan matrix `C` of `A` is unimodular:
`IsUnit C` and `C.det = 1 ∨ C.det = -1`. -/
theorem globalDimFinite_cartanMatrix_unimodularDet {A : Type u} [Ring A] [IsArtinianRing A]
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : I → (TauCeti.finiteProjectiveModules A).FullSubcategory)
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hind : ∀ i, TauCeti.IsIndecomposableModule A (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
    (hPexh : TauCeti.IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    (hgd : TauCeti.globalDimension.{u} A < ⊤) :
    Function.Bijective (TauCeti.cartanMap A) ∧
      IsUnit (TauCeti.cartanMatrix P S hind hPnoniso hPexh hSnoniso hSexhaustive) ∧
      ((TauCeti.cartanMatrix P S hind hPnoniso hPexh hSnoniso hSexhaustive).det = 1 ∨
        (TauCeti.cartanMatrix P S hind hPnoniso hPexh hSnoniso hSexhaustive).det = -1) := by
  have : IsNoetherianRing A := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, globalDimension.{u} A ≤ (n : WithBot ℕ∞) := by
    cases hd : globalDimension.{u} A with
    | bot => exact ⟨0, bot_le⟩
    | coe d => cases d with
      | top => exact absurd (hd ▸ hgd) (lt_irrefl _) | coe n => exact ⟨n, le_rfl⟩
  have hbij := cartanMap_bijective A fun M hM ↦ admitsFinRes n M ((ModuleCat.isFG_iff M).mp hM)
    ((globalDimension_le_iff_hasProjectiveDimensionLE (R := A) n).mp hn M)
  let eLin := LinearEquiv.ofBijective (cartanMap A).toIntLinearMap hbij
  let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexh
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  let C := cartanMatrix P S hind hPnoniso hPexh hSnoniso hSexhaustive
  have hC_eq : C = LinearMap.toMatrix bP bS eLin.toLinearMap :=
    cartanMatrix_eq_toMatrix P S hind hPnoniso hPexh hSnoniso hSexhaustive
  have hunitC : IsUnit C := ⟨⟨C, LinearMap.toMatrix bS bP eLin.symm.toLinearMap,
    by rw [hC_eq, ← LinearMap.toMatrix_comp bS bP bS, show eLin.toLinearMap.comp
      eLin.symm.toLinearMap = LinearMap.id from LinearMap.ext fun _ ↦ eLin.apply_symm_apply _,
      LinearMap.toMatrix_id],
    by rw [hC_eq, ← LinearMap.toMatrix_comp bP bS bP, show eLin.symm.toLinearMap.comp
      eLin.toLinearMap = LinearMap.id from LinearMap.ext fun _ ↦ eLin.symm_apply_apply _,
      LinearMap.toMatrix_id]⟩, rfl⟩
  exact ⟨hbij, hunitC, Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det C).mp hunitC)⟩

/-! ### Section 4: Non-Vacuity Witness -/

/-- **Symmetric Frobenius witness over `DualNumber k`.** The dual-number functional `x ↦ x.snd`
is symmetric Frobenius, induces a perfect corner pairing on `1 A 1` of dimension `2`, and `1` is
the unique nonzero central idempotent. -/
theorem blockCartan_dualNumber_symmFrob_witness (k : Type*) [Field k] :
    ∃ φ : DualNumber k →ₗ[k] k, φ.IsSymmetricFrobeniusFunctional ∧
      (symmFrobCornerPairing φ (1 : DualNumber k) 1).IsPerfPair ∧
      Module.finrank k (TauCeti.cornerSubmodule k (1 : DualNumber k) 1) = 2 ∧
      TauCeti.centralIdempotents (DualNumber k) = {0, 1} := by
  let φ : DualNumber k →ₗ[k] k := ⟨⟨fun x ↦ x.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hφ : φ.IsSymmetricFrobeniusFunctional :=
    ⟨LinearMap.IsFrobeniusFunctional.of_left fun a ha ↦ by
      have h1 : (a * DualNumber.eps).snd = 0 := ha DualNumber.eps
      have h2 : (a * 1).snd = 0 := ha 1
      rw [TrivSqZeroExt.snd_mul] at h1 h2
      simp only [DualNumber.eps, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, smul_eq_mul,
        mul_one, MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.snd_one, mul_zero, MulOpposite.op_one, one_smul, zero_add] at h1 h2
      exact TrivSqZeroExt.ext h1 h2, fun a b ↦ by rw [mul_comm]⟩
  have e : cornerSubmodule k (1 : DualNumber k) 1 ≃ₗ[k] DualNumber k :=
    { toFun := Subtype.val, invFun :=
        fun x ↦ ⟨x, by simpa using mul_mul_mem_cornerSubmodule k (1 : DualNumber k) 1 x⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine ⟨φ, hφ, symmFrobCornerPairing_isPerfPair hφ IsIdempotentElem.one IsIdempotentElem.one,
    by rw [e.finrank_eq, Module.finrank_eq_card_basis (dualNumberBasis k), Fintype.card_fin], ?_⟩
  ext x; simp only [mem_centralIdempotents, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hi, _⟩ ↦ ?_, fun h ↦ h.elim
    (fun h0 ↦ h0 ▸ mem_centralIdempotents.mp zero_mem_centralIdempotents)
    (fun h1 ↦ h1 ▸ mem_centralIdempotents.mp one_mem_centralIdempotents)⟩
  have hfst : x.fst * (x.fst - 1) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero]; exact congrArg TrivSqZeroExt.fst hi.eq
  have hsnd : x.fst * x.snd + x.snd * x.fst = x.snd := by
    simpa [TrivSqZeroExt.snd_mul, mul_comm] using congrArg TrivSqZeroExt.snd hi.eq
  rcases mul_eq_zero.mp hfst with h0 | h1'
  · exact Or.inl (TrivSqZeroExt.ext h0 (by simpa [h0] using hsnd.symm))
  · have h1 : x.fst = 1 := sub_eq_zero.mp h1'
    exact Or.inr (TrivSqZeroExt.ext h1 (add_left_cancel (show x.snd + x.snd =
      x.snd + 0 by simpa [h1] using hsnd)))

end RepresentationTheory.AzumayaCartanCoxeter
