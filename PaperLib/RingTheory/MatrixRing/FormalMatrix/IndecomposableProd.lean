module

public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RingTheory.CentralIdempotent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.Idempotents.Matrix
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing

/-!
# Indecomposable Rings, Products, and Matrix-Size Invariance

This module develops two foundational tools for decomposing rings into products of matrix rings:

1. **Centrally indecomposable rings and their arbitrary direct products**:
   A ring `S` is *indecomposable* (`PaperLib.Ring.IsIndecomposable S`) if it is nontrivial and its
   only central idempotents are `0` and `1` (`TauCeti.centralIdempotents S = {0, 1}`). Matrix rings
   over nonempty finite index types preserve indecomposability
   (`PaperLib.Ring.isIndecomposable_matrix_iff`), and any ring isomorphism between arbitrary
   products of indecomposable rings acts coordinatewise through an equivalence of index sets and
   matched factor isomorphisms (`PaperLib.RingEquiv.exists_equiv_factors_of_isIndecomposable`).
2. **The `(n, m)`-condition (`PaperLib.Ring.IsMatrixSizeInvariant`)**:
   A semiring `R` satisfies matrix-size invariance if `Matrix (Fin n) (Fin n) R ≃+*
   Matrix (Fin m) (Fin m) R` for positive `n, m` forces `m = n`. We prove that nontrivial
   commutative rings, noncommutative local rings, and left or right principal ideal domains all
   satisfy matrix-size invariance.

## Main declarations

* `PaperLib.Ring.IsIndecomposable`, `PaperLib.Ring.isIndecomposable_iff`,
  `PaperLib.Ring.isIndecomposable_matrix_iff`.
* `PaperLib.RingEquiv.exists_equiv_factors_of_isIndecomposable`,
  `PaperLib.RingEquiv.card_eq_of_pi_of_isIndecomposable`,
  `PaperLib.RingEquiv.blocks_unique_of_isIndecomposable_of_isMatrixSizeInvariant`.
* `PaperLib.Ring.IsMatrixSizeInvariant`, `PaperLib.Ring.isMatrixSizeInvariant_iff`,
  `PaperLib.Ring.isMatrixSizeInvariant_of_commRing`,
  `PaperLib.Ring.isMatrixSizeInvariant_of_isLocalRing`,
  `PaperLib.Ring.isMatrixSizeInvariant_of_isPrincipalIdealRing`,
  `PaperLib.Ring.isMatrixSizeInvariant_of_isPrincipalIdealRing_op`.
-/

public section

namespace PaperLib

namespace Ring

open TauCeti

section Indecomposable

/-- A ring `S` is *indecomposable* if it is nontrivial and its only central idempotents are `0`
and `1`. -/
class IsIndecomposable (S : Type*) [Ring S] : Prop where
  /-- The ring `S` is nontrivial. -/
  nontrivial' : Nontrivial S
  /-- Every central idempotent of `S` is `0` or `1`. -/
  eq_zero_or_one_of_mem_centralIdempotents' : ∀ e ∈ TauCeti.centralIdempotents S, e = 0 ∨ e = 1

/-- Every indecomposable ring is nontrivial. -/
scoped instance (priority := 100) IsIndecomposable.toNontrivial {S : Type*}
    [Ring S] [hS : IsIndecomposable S] : Nontrivial S :=
  hS.nontrivial'

/-- Definitional characterization of `PaperLib.Ring.IsIndecomposable`. -/
theorem isIndecomposable_def (S : Type*) [Ring S] :
    IsIndecomposable S ↔
      Nontrivial S ∧ ∀ e ∈ TauCeti.centralIdempotents S, e = 0 ∨ e = 1 :=
  ⟨fun h ↦ ⟨h.nontrivial', h.eq_zero_or_one_of_mem_centralIdempotents'⟩,
    fun ⟨hnt, h⟩ ↦ { nontrivial' := hnt, eq_zero_or_one_of_mem_centralIdempotents' := h }⟩

/-- A ring `S` is indecomposable if and only if it is nontrivial and
`TauCeti.centralIdempotents S = {0, 1}`. -/
@[grind =]
theorem isIndecomposable_iff {S : Type*} [Ring S] :
    IsIndecomposable S ↔ Nontrivial S ∧ TauCeti.centralIdempotents S = {0, 1} := by
  rw [isIndecomposable_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.eq_of_subset_of_subset h ?_, fun h e he ↦ ?_⟩
  · rintro e (rfl | rfl)
    · exact zero_mem_centralIdempotents
    · exact one_mem_centralIdempotents
  · rw [h] at he
    exact he

/-- Every central idempotent of an indecomposable ring is `0` or `1`. -/
theorem IsIndecomposable.eq_zero_or_one {S : Type*} [Ring S] [hS : IsIndecomposable S] {e : S}
    (he : e ∈ TauCeti.centralIdempotents S) : e = 0 ∨ e = 1 :=
  hS.eq_zero_or_one_of_mem_centralIdempotents' e he

/-- Ring isomorphisms transfer `PaperLib.Ring.IsIndecomposable`. -/
theorem IsIndecomposable.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (f : R ≃+* S)
    [IsIndecomposable R] : IsIndecomposable S := by
  refine @IsIndecomposable.mk _ _ f.injective.nontrivial fun e he ↦ ?_
  have hpre : f.symm e ∈ centralIdempotents R := f.symm.map_mem_centralIdempotents he
  rcases IsIndecomposable.eq_zero_or_one hpre with h | h
  · left; simpa using congrArg f h
  · right; simpa using congrArg f h

/-- Every simple ring is indecomposable. -/
theorem isIndecomposable_of_isSimpleRing {S : Type*} [Ring S] [IsSimpleRing S] :
    IsIndecomposable S :=
  isIndecomposable_iff.mpr ⟨inferInstance, centralIdempotents_eq_pair S⟩

/-- For any nonempty finite index type `n`, `Matrix n n R` is indecomposable if and only if `R`
is indecomposable. -/
theorem isIndecomposable_matrix_iff {R n : Type*} [Ring R] [Fintype n] [Nonempty n]
    [DecidableEq n] :
    IsIndecomposable (Matrix n n R) ↔ IsIndecomposable R := by
  rw [isIndecomposable_def, isIndecomposable_def]
  have hnt : Nontrivial (Matrix n n R) ↔ Nontrivial R := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
    refine nontrivial_iff.mpr ⟨(0 : R), 1, fun h ↦ ?_⟩
    have hm : (0 : Matrix n n R) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [h.symm]
      · simp [Matrix.one_apply_ne hab]
    exact zero_ne_one hm
  refine and_congr hnt ⟨fun h e he ↦ ?_, fun h E hE ↦ ?_⟩
  · have hsc : Matrix.scalar n e ∈ centralIdempotents (Matrix n n R) := by
      rw [mem_centralIdempotents] at he ⊢
      refine ⟨he.1.map (Matrix.scalar n), ?_⟩
      rw [Matrix.subringCenter_eq_scalar_map]
      exact Subring.mem_map.mpr ⟨e, he.2, rfl⟩
    obtain ⟨i⟩ := ‹Nonempty n›
    rcases h (Matrix.scalar n e) hsc with h0 | h1
    · left; simpa using congrFun (congrFun h0 i) i
    · right; simpa using congrFun (congrFun h1 i) i
  · rw [mem_centralIdempotents, Matrix.subringCenter_eq_scalar_map] at hE
    obtain ⟨z, hz, rfl⟩ := Subring.mem_map.mp hE.2
    have hzd : IsIdempotentElem z := by
      obtain ⟨i⟩ := ‹Nonempty n›
      simpa [IsIdempotentElem] using congrFun (congrFun hE.1.eq i) i
    rcases h z (mem_centralIdempotents.mpr ⟨hzd, hz⟩) with rfl | rfl
    · left; simp
    · right; simp

end Indecomposable

section MatrixSizeInvariant

/-- A semiring `R` satisfies the *(n, m)-condition* (`IsMatrixSizeInvariant R`) if whenever
`Matrix (Fin n) (Fin n) R` and `Matrix (Fin m) (Fin m) R` are ring-isomorphic for positive
`n, m`, we have `m = n`. -/
class IsMatrixSizeInvariant (R : Type*) [Semiring R] : Prop where
  /-- Matrix ring isomorphism for positive dimensions forces equal matrix sizes. -/
  eq_of_matrix_ringEquiv :
    ∀ {n m : ℕ}, 0 < n → 0 < m →
      Nonempty (Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m) (Fin m) R) → m = n

/-- Definitional unfolding of `PaperLib.Ring.IsMatrixSizeInvariant`. -/
theorem isMatrixSizeInvariant_def (R : Type*) [Semiring R] :
    IsMatrixSizeInvariant R ↔
      ∀ {n m : ℕ}, 0 < n → 0 < m →
        Nonempty (Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m) (Fin m) R) → m = n :=
  ⟨fun h _ _ ↦ h.eq_of_matrix_ringEquiv, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.Ring.IsMatrixSizeInvariant`. -/
@[grind =]
theorem isMatrixSizeInvariant_iff {R : Type*} [Semiring R] :
    IsMatrixSizeInvariant R ↔
      ∀ ⦃n m : ℕ⦄, 0 < n → 0 < m →
        Nonempty (Matrix (Fin n) (Fin n) R ≃+* Matrix (Fin m) (Fin m) R) → m = n :=
  isMatrixSizeInvariant_def R

/-- Every matrix-size-invariant semiring is nontrivial. -/
scoped instance (priority := 100) IsMatrixSizeInvariant.instNontrivial {R : Type*}
    [Semiring R] [hR : IsMatrixSizeInvariant R] : Nontrivial R := by
  by_contra htriv
  rw [not_nontrivial_iff_subsingleton] at htriv
  have e : Matrix (Fin 1) (Fin 1) R ≃+* Matrix (Fin 2) (Fin 2) R :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  exact absurd (hR.eq_of_matrix_ringEquiv Nat.one_pos (by decide) ⟨e⟩) (by decide)

/-- Ring equivalence of matrix rings over a matrix-size-invariant semiring implies equal
cardinalities of nonempty finite index types. -/
theorem IsMatrixSizeInvariant.card_eq_of_ringEquiv {R ι κ : Type*} [Semiring R]
    [hR : IsMatrixSizeInvariant R] [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (e : Matrix ι ι R ≃+* Matrix κ κ R) :
    Fintype.card ι = Fintype.card κ := by
  classical
  have h1 : 0 < Fintype.card ι := Fintype.card_pos
  have h2 : 0 < Fintype.card κ := Fintype.card_pos
  let e' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R ≃+*
      Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) R :=
    (Matrix.reindexRingEquiv R (Fintype.equivFin ι).symm).trans <|
      e.trans (Matrix.reindexRingEquiv R (Fintype.equivFin κ))
  exact (hR.eq_of_matrix_ringEquiv h1 h2 ⟨e'⟩).symm

/-- Matrix-size invariance is preserved by ring isomorphisms. -/
theorem IsMatrixSizeInvariant.of_ringEquiv {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    [hR : IsMatrixSizeInvariant R] : IsMatrixSizeInvariant S := by
  refine ⟨fun {n m} hn hm ⟨f⟩ ↦ hR.eq_of_matrix_ringEquiv hn hm ⟨?_⟩⟩
  exact (e.mapMatrix.trans f).trans e.symm.mapMatrix

/-- Matrix-size invariance passes to the opposite ring. -/
theorem IsMatrixSizeInvariant.mulOpposite {R : Type*} [Ring R] [hR : IsMatrixSizeInvariant R] :
    IsMatrixSizeInvariant Rᵐᵒᵖ := by
  refine ⟨fun {n m} hn hm ⟨f⟩ ↦ hR.eq_of_matrix_ringEquiv hn hm ⟨?_⟩⟩
  exact RingEquiv.op.symm (RingEquiv.mopMatrix.symm.trans (f.trans RingEquiv.mopMatrix))

@[instance_reducible]
private noncomputable def divisionRingOfForallIsUnit {D : Type*} [Ring D] [Nontrivial D]
    (h : ∀ x : D, x ≠ 0 → IsUnit x) : DivisionRing D := by
  classical
  let invFn : D → D := fun x ↦ if hx : x = 0 then 0 else ↑(h x hx).unit⁻¹
  refine
    { __ := ‹Ring D›
      __ := ‹Nontrivial D›
      inv := invFn
      mul_inv_cancel := fun a ha ↦ by
        change a * invFn a = 1
        dsimp only [invFn]
        split_ifs with ha0
        · exact absurd ha0 ha
        · exact (h a ha0).unit.mul_inv
      inv_zero := by simp [invFn]
      nnqsmul := _
      qsmul := _ }

private noncomputable def matrixQuotientEquiv {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
    (I : TwoSidedIdeal R) :
    Matrix ι ι R ⧸ I.matrix ι ≃+* Matrix ι ι (R ⧸ I) := by
  classical
  let φ : Matrix ι ι R →ₙ+* Matrix ι ι (R ⧸ I) :=
    { toFun := fun M ↦ M.map (TwoSidedIdeal.Quotient.mk I)
      map_zero' := by ext i j; simp
      map_add' := fun A B ↦ by ext i j; simp
      map_mul' := fun A B ↦ by ext i j; simp [Matrix.mul_apply, map_sum] }
  have hker_mem : ∀ M : Matrix ι ι R, φ M = 0 ↔ M ∈ I.matrix ι := fun M ↦ by
    rw [TwoSidedIdeal.mem_matrix]
    refine ⟨fun h i j ↦ ?_, fun h ↦ by
      ext i j
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (h i j)⟩
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun h i) j)
  have hker : TwoSidedIdeal.ker φ = I.matrix ι := by
    ext M
    exact (TwoSidedIdeal.mem_ker φ).trans (hker_mem M)
  let g : Matrix ι ι (R ⧸ I) → Matrix ι ι R := fun M ↦
    Matrix.of fun i j ↦ Classical.choose (TwoSidedIdeal.Quotient.mk_surjective I (M i j))
  have hg : Function.RightInverse g φ := fun M ↦ by
    ext i j
    exact Classical.choose_spec (TwoSidedIdeal.Quotient.mk_surjective I (M i j))
  exact (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
    (TwoSidedIdeal.quotientKerEquivOfRightInverse hg)

private theorem isMaximal_map_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B)
    {I : TwoSidedIdeal A} (hI : I.IsMaximal) : (I.map f).IsMaximal := by
  have hker : TwoSidedIdeal.ker f = ⊥ := by
    ext x
    simp [TwoSidedIdeal.mem_ker]
  rw [TwoSidedIdeal.isMaximal_iff] at hI ⊢
  refine ⟨fun htop ↦ hI.1 ?_, fun K hJK ↦ ?_⟩
  · have hcomap : (I.map f).comap f = (⊤ : TwoSidedIdeal B).comap f := congrArg (·.comap f) htop
    rwa [TwoSidedIdeal.comap_map_eq_self_of_ker_le f f.surjective
      (hker.le.trans bot_le), TwoSidedIdeal.comap_top] at hcomap
  · have hlt : I < K.comap f := by
      refine lt_of_le_of_ne ?_ fun hEq ↦ hJK.ne ?_
      · rw [← TwoSidedIdeal.comap_map_eq_self_of_ker_le f f.surjective
          (hker.le.trans bot_le) (I := I)]
        exact TwoSidedIdeal.comap_le_comap f hJK.le
      · rw [← TwoSidedIdeal.map_comap_of_surjective f f.surjective K, ← hEq]
    have hK : K.comap f = ⊤ := hI.2 (K.comap f) hlt
    have hmap := congrArg (TwoSidedIdeal.map f) hK
    rwa [TwoSidedIdeal.map_comap_of_surjective f f.surjective,
      TwoSidedIdeal.map_top_of_surjective f f.surjective] at hmap

/-- Every nontrivial commutative ring satisfies the `(n, m)`-condition (`IsMatrixSizeInvariant`). -/
instance (priority := 100) isMatrixSizeInvariant_of_commRing {R : Type*} [CommRing R]
    [Nontrivial R] : IsMatrixSizeInvariant R := by
  refine ⟨fun {n m} hn hm ⟨f⟩ ↦ ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨M, hM⟩ := TwoSidedIdeal.exists_isMaximal R
  let IM : TwoSidedIdeal (Matrix (Fin n) (Fin n) R) := M.matrix (Fin n)
  have hIM : IM.IsMaximal := TwoSidedIdeal.matrix_isMaximal_iff.mpr hM
  let JN : TwoSidedIdeal (Matrix (Fin m) (Fin m) R) := IM.map f
  have hJN : JN.IsMaximal := isMaximal_map_of_ringEquiv f hIM
  let eMat : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix (Fin m) (Fin m) R) :=
    TwoSidedIdeal.orderIsoMatrix
  let N : TwoSidedIdeal R := eMat.symm JN
  have hJN_eq : JN = N.matrix (Fin m) := (eMat.apply_symm_apply JN).symm
  have hN : N.IsMaximal :=
    TwoSidedIdeal.matrix_isMaximal_iff.mp (hJN_eq ▸ hJN)
  have hker :
      TwoSidedIdeal.ker ((TwoSidedIdeal.Quotient.mk JN).comp f.toNonUnitalRingHom) = IM := by
    ext A
    rw [TwoSidedIdeal.mem_ker, NonUnitalRingHom.comp_apply,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem,
      TwoSidedIdeal.mem_map_iff_of_surjective f f.surjective]
    exact ⟨fun ⟨B, hB, hBA⟩ ↦ (f.injective hBA) ▸ hB, fun hA ↦ ⟨A, hA, rfl⟩⟩
  have hq : Matrix (Fin n) (Fin n) R ⧸ IM ≃+* Matrix (Fin m) (Fin m) R ⧸ JN :=
    (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
      (TwoSidedIdeal.quotientKerEquivOfSurjective
        ((TwoSidedIdeal.Quotient.mk JN).comp f.toNonUnitalRingHom)
        ((TwoSidedIdeal.Quotient.mk_surjective JN).comp f.surjective))
  have g : Matrix (Fin n) (Fin n) (R ⧸ M) ≃+* Matrix (Fin m) (Fin m) (R ⧸ N) :=
    (matrixQuotientEquiv M).symm.trans <|
      hq.trans <| (TwoSidedIdeal.quotEquivOfEq hJN_eq).trans (matrixQuotientEquiv N)
  have : IsSimpleRing (R ⧸ M) := hM.isCoatom |> fun hc ↦
    TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp ⟨hc⟩
  have : IsSimpleRing (R ⧸ N) := hN.isCoatom |> fun hc ↦
    TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp ⟨hc⟩
  have hcomm1 : IsField (R ⧸ M) := (isSimpleRing_iff_isField (R ⧸ M)).mp inferInstance
  have hcomm2 : IsField (R ⧸ N) := (isSimpleRing_iff_isField (R ⧸ N)).mp inferInstance
  let : DivisionRing (R ⧸ M) := hcomm1.toField.toDivisionRing
  let : DivisionRing (R ⧸ N) := hcomm2.toField.toDivisionRing
  have hcard := (TauCeti.nonempty_ringEquiv_matrix_iff
    (ι := Fin n) (κ := Fin m) (D := R ⧸ M) (E := R ⧸ N)).mp ⟨g⟩
  simpa using hcard.1.symm

private theorem isLocalRing_mul_eq_one_comm {R : Type*} [Ring R] [IsLocalRing R]
    {a b : R} (hab : a * b = 1) : b * a = 1 := by
  let e : R := b * a
  have he : e * e = e := by
    calc e * e = b * (a * b) * a := by simp only [e, mul_assoc]
      _ = e := by rw [hab, mul_one]
  have hsum : IsUnit (e + (1 - e)) := by
    rw [add_sub_cancel]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with hu | hv
  · exact hu.mul_left_cancel (he.trans (mul_one e).symm)
  · have hzero : e * (1 - e) = 0 := by
      rw [mul_sub, mul_one, he, sub_self]
    have he0 : e = 0 := hv.mul_right_cancel (hzero.trans (zero_mul _).symm)
    have ha0 : a = 0 := by
      calc a = (a * b) * a := by rw [hab, one_mul]
        _ = a * e := by simp only [e, mul_assoc]
        _ = 0 := by rw [he0, mul_zero]
    have h01 : (0 : R) = 1 := by
      calc (0 : R) = a * b := by rw [ha0, zero_mul]
        _ = 1 := hab
    exact False.elim (zero_ne_one h01)

@[instance_reducible]
private noncomputable def isLocalRingDivisionRingQuotientJacobson {R : Type*} [Ring R]
    [IsLocalRing R] :
    DivisionRing (R ⧸ (⊥ : TwoSidedIdeal R).jacobson) := by
  let J : TwoSidedIdeal R := (⊥ : TwoSidedIdeal R).jacobson
  have hJas : J.asIdeal = Ring.jacobson R := by
    rw [TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot]
  have hJnt : Nontrivial (R ⧸ J) := by
    rw [TwoSidedIdeal.nontrivial_quotient_iff]
    intro htop
    have htop' : Ring.jacobson R = ⊤ := by
      rw [← hJas, htop, TwoSidedIdeal.top_asIdeal]
    exact (Ring.jacobson_lt_top R).ne htop'
  refine divisionRingOfForallIsUnit fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective J q
  have hxJ : x ∉ J := fun hx ↦ hq (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx)
  have hxunit : IsUnit x := by
    by_contra hxnu
    have hmem : x ∈ Ring.jacobson R := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
      intro y
      have hyx_nu : -(y * x) ∈ nonunits R := by
        rw [mem_nonunits_iff]
        intro hyu
        rcases hyu with ⟨u, hu⟩
        have hleft : (-(↑u⁻¹ * y)) * x = 1 := by
          calc (-(↑u⁻¹ * y)) * x = ↑u⁻¹ * (-(y * x)) := by
                rw [neg_mul, mul_neg, mul_assoc]
            _ = ↑u⁻¹ * (u : R) := by rw [hu]
            _ = 1 := u.inv_mul
        have hright : x * (-(↑u⁻¹ * y)) = 1 := isLocalRing_mul_eq_one_comm hleft
        exact hxnu ⟨⟨x, -(↑u⁻¹ * y), hright, hleft⟩, rfl⟩
      have hsub := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(y * x)) hyx_nu
      simpa only [sub_neg_eq_add] using hsub
    exact hxJ (TwoSidedIdeal.mem_asIdeal.mp (hJas.symm ▸ hmem))
  simpa only [TwoSidedIdeal.Quotient.coe_mkRingHom] using
    hxunit.map (TwoSidedIdeal.Quotient.mkRingHom J)

private theorem mem_jacobson_bot_iff {S : Type*} [Ring S] (x : S) :
    x ∈ (⊥ : TwoSidedIdeal S).jacobson ↔ ∀ y : S, IsUnit (1 + y * x) := by
  rw [← TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.asIdeal_jacobson,
    TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]

/-- Every local ring (not necessarily commutative) satisfies the `(n, m)`-condition
(`IsMatrixSizeInvariant`). -/
instance (priority := 100) isMatrixSizeInvariant_of_isLocalRing {R : Type*} [Ring R]
    [IsLocalRing R] : IsMatrixSizeInvariant R := by
  refine ⟨fun {n m} hn hm ⟨f⟩ ↦ ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  let J : TwoSidedIdeal R := (⊥ : TwoSidedIdeal R).jacobson
  let Jn : TwoSidedIdeal (Matrix (Fin n) (Fin n) R) := (⊥ : TwoSidedIdeal _).jacobson
  let Jm : TwoSidedIdeal (Matrix (Fin m) (Fin m) R) := (⊥ : TwoSidedIdeal _).jacobson
  have hJn : Jn = J.matrix (Fin n) := by
    change ((⊥ : TwoSidedIdeal (Matrix (Fin n) (Fin n) R))).jacobson =
      (⊥ : TwoSidedIdeal R).jacobson.matrix (Fin n)
    rw [← TwoSidedIdeal.matrix_bot (Fin n) (R := R), TwoSidedIdeal.jacobson_matrix]
  have hJm : Jm = J.matrix (Fin m) := by
    change ((⊥ : TwoSidedIdeal (Matrix (Fin m) (Fin m) R))).jacobson =
      (⊥ : TwoSidedIdeal R).jacobson.matrix (Fin m)
    rw [← TwoSidedIdeal.matrix_bot (Fin m) (R := R), TwoSidedIdeal.jacobson_matrix]
  have hf_map : ∀ A : Matrix (Fin n) (Fin n) R, A ∈ Jn ↔ f A ∈ Jm := by
    intro A
    rw [mem_jacobson_bot_iff (S := Matrix (Fin n) (Fin n) R) A,
      mem_jacobson_bot_iff (S := Matrix (Fin m) (Fin m) R) (f A)]
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have hu := (h (f.symm y)).map (f : Matrix (Fin n) (Fin n) R →+* Matrix (Fin m) (Fin m) R)
      simpa only [map_add, map_one, map_mul, RingEquiv.coe_toRingHom, f.apply_symm_apply] using hu
    · have hu := (h (f x)).map (f.symm : Matrix (Fin m) (Fin m) R →+* Matrix (Fin n) (Fin n) R)
      simpa only [map_add, map_one, map_mul, RingEquiv.coe_toRingHom, f.symm_apply_apply] using hu
  have hker :
      TwoSidedIdeal.ker ((TwoSidedIdeal.Quotient.mk Jm).comp f.toNonUnitalRingHom) = Jn := by
    ext A
    rw [TwoSidedIdeal.mem_ker, NonUnitalRingHom.comp_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    change f A ∈ Jm ↔ A ∈ Jn
    exact (hf_map A).symm
  have hq : Matrix (Fin n) (Fin n) R ⧸ Jn ≃+* Matrix (Fin m) (Fin m) R ⧸ Jm :=
    (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
      (TwoSidedIdeal.quotientKerEquivOfSurjective
        ((TwoSidedIdeal.Quotient.mk Jm).comp f.toNonUnitalRingHom)
        ((TwoSidedIdeal.Quotient.mk_surjective Jm).comp f.surjective))
  have g : Matrix (Fin n) (Fin n) (R ⧸ J) ≃+* Matrix (Fin m) (Fin m) (R ⧸ J) :=
    (matrixQuotientEquiv J).symm.trans <|
      (TwoSidedIdeal.quotEquivOfEq hJn.symm).trans <|
        hq.trans <| (TwoSidedIdeal.quotEquivOfEq hJm).trans (matrixQuotientEquiv J)
  let : DivisionRing (R ⧸ J) := isLocalRingDivisionRingQuotientJacobson
  have hcard := (TauCeti.nonempty_ringEquiv_matrix_iff
    (ι := Fin n) (κ := Fin m) (D := R ⧸ J) (E := R ⧸ J)).mp ⟨g⟩
  simpa using hcard.1.symm

private theorem submoduleFinEquivFunOfPID {R : Type*} [Ring R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∀ (m : ℕ) (P : Submodule R (Fin m → R)), ∃ r : ℕ, Nonempty (P ≃ₗ[R] (Fin r → R))
  | 0, P => ⟨0, ⟨
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩
  | m + 1, P => by
    classical
    let π : (Fin (m + 1) → R) →ₗ[R] R := LinearMap.proj (Fin.last m)
    let initMap : (Fin (m + 1) → R) →ₗ[R] (Fin m → R) :=
      { toFun := fun v i ↦ v i.castSucc
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let snocMap : (Fin m → R) →ₗ[R] (Fin (m + 1) → R) :=
      { toFun := fun v ↦ Fin.snoc v 0
        map_add' := fun u v ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        map_smul' := fun r v ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
    have hinit_snoc : ∀ v : Fin m → R, initMap (snocMap v) = v := fun v ↦ by
      ext i
      simp [initMap, snocMap, Fin.snoc_castSucc]
    have hsnoc_init : ∀ v ∈ LinearMap.ker π, snocMap (initMap v) = v := fun v hv ↦ by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [snocMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
        exact (LinearMap.mem_ker.mp hv).symm
      · intro j
        simp [snocMap, initMap, Fin.snoc_castSucc]
    let kerEquiv : LinearMap.ker π ≃ₗ[R] (Fin m → R) :=
      { toFun := fun v ↦ initMap v.1
        invFun := fun v ↦ ⟨snocMap v, by simp [LinearMap.mem_ker, π, snocMap]⟩
        left_inv := fun v ↦ Subtype.ext (hsnoc_init v.1 v.2)
        right_inv := fun v ↦ hinit_snoc v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let P₀ : Submodule R (Fin (m + 1) → R) := P ⊓ LinearMap.ker π
    let P₀' : Submodule R (Fin m → R) :=
      P₀.comap ((LinearMap.ker π).subtype.comp kerEquiv.symm.toLinearMap)
    obtain ⟨r₀, ⟨e₀⟩⟩ := submoduleFinEquivFunOfPID m P₀'
    let eP₀ : P₀ ≃ₗ[R] (Fin r₀ → R) :=
      ({ toFun := fun x ↦ ⟨kerEquiv ⟨x.1, (Submodule.mem_inf.mp x.2).2⟩, by
           change (kerEquiv.symm (kerEquiv ⟨x.1, (Submodule.mem_inf.mp x.2).2⟩)).1 ∈ P₀
           rw [kerEquiv.symm_apply_apply]
           exact x.2⟩
         invFun := fun y ↦ ⟨(kerEquiv.symm y.1).1, y.2⟩
         left_inv := fun x ↦ Subtype.ext <| by
           change (kerEquiv.symm (kerEquiv ⟨x.1, (Submodule.mem_inf.mp x.2).2⟩)).1 = x.1
           rw [kerEquiv.symm_apply_apply]
         right_inv := fun y ↦ Subtype.ext (kerEquiv.apply_symm_apply y.1)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : P₀ ≃ₗ[R] P₀').trans e₀
    let I : Ideal R := P.map π
    let a : R := Submodule.IsPrincipal.generator I
    by_cases ha : a = 0
    · have hIbot : I = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr ha
      have hP_le : P ≤ LinearMap.ker π := fun x hx ↦ by
        have hxI : π x ∈ I := ⟨x, hx, rfl⟩
        rw [hIbot, Submodule.mem_bot] at hxI
        exact hxI
      have hPP₀ : P = P₀ := le_antisymm (le_inf le_rfl hP_le) inf_le_left
      exact ⟨r₀, ⟨(LinearEquiv.ofEq P P₀ hPP₀).trans eP₀⟩⟩
    · have haI : a ∈ I := Submodule.IsPrincipal.generator_mem I
      obtain ⟨x₀, hx₀, hπx₀⟩ := haI
      have hmem_I : ∀ z : P, ∃ s : R, π z.1 = s * a := fun z ↦
        (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp ⟨z.1, z.2, rfl⟩
      choose s_of hs_of using hmem_I
      have hs_unique : ∀ {s₁ s₂ : R}, s₁ * a = s₂ * a → s₁ = s₂ := fun {s₁ s₂} h ↦ by
        have hsub : (s₁ - s₂) * a = 0 := by rw [sub_mul, h, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right ha)
      let eProd : P ≃ₗ[R] (Fin r₀ → R) × R :=
        { toFun := fun z ↦
            (eP₀ ⟨z.1 - s_of z • x₀, Submodule.mem_inf.mpr
              ⟨P.sub_mem z.2 (P.smul_mem (s_of z) hx₀), by
                simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hπx₀, hs_of z,
                  sub_self]⟩⟩,
              s_of z)
          invFun := fun p ↦ ⟨(eP₀.symm p.1).1 + p.2 • x₀,
            P.add_mem (Submodule.mem_inf.mp (eP₀.symm p.1).2).1 (P.smul_mem p.2 hx₀)⟩
          left_inv := fun z ↦ Subtype.ext <| by
            simp only [LinearEquiv.symm_apply_apply, sub_add_cancel]
          right_inv := fun ⟨v, s⟩ ↦ by
            have hmemP : (eP₀.symm v).1 + s • x₀ ∈ P :=
              P.add_mem (Submodule.mem_inf.mp (eP₀.symm v).2).1 (P.smul_mem s hx₀)
            have hπ : π ((eP₀.symm v).1 + s • x₀) = s * a := by
              have hv0 : π (eP₀.symm v).1 = 0 := (Submodule.mem_inf.mp (eP₀.symm v).2).2
              simp [map_add, map_smul, smul_eq_mul, hv0, hπx₀]
            have hs_eq : s_of ⟨(eP₀.symm v).1 + s • x₀, hmemP⟩ = s :=
              hs_unique ((hs_of ⟨(eP₀.symm v).1 + s • x₀, hmemP⟩).symm.trans hπ)
            refine Prod.ext ?_ hs_eq
            refine (congrArg eP₀ (Subtype.ext ?_)).trans (eP₀.apply_symm_apply v)
            change (eP₀.symm v).1 + s • x₀ -
                s_of ⟨(eP₀.symm v).1 + s • x₀, hmemP⟩ • x₀ = (eP₀.symm v).1
            rw [hs_eq, add_sub_cancel_right]
          map_add' := fun z₁ z₂ ↦ by
            have hsum : π (z₁.1 + z₂.1) = (s_of z₁ + s_of z₂) * a := by
              rw [map_add, hs_of z₁, hs_of z₂, add_mul]
            have hs_eq : s_of (z₁ + z₂) = s_of z₁ + s_of z₂ :=
              hs_unique ((hs_of (z₁ + z₂)).symm.trans hsum)
            refine Prod.ext ?_ hs_eq
            change eP₀ _ = eP₀ _ + eP₀ _
            rw [← map_add]
            congr 1
            apply Subtype.ext
            change (z₁.1 + z₂.1) - s_of (z₁ + z₂) • x₀ =
              (z₁.1 - s_of z₁ • x₀) + (z₂.1 - s_of z₂ • x₀)
            rw [hs_eq, add_smul]
            abel
          map_smul' := fun c z ↦ by
            have hsmul : π (c • z.1) = (c * s_of z) * a := by
              rw [map_smul, smul_eq_mul, hs_of z, mul_assoc]
            have hs_eq : s_of (c • z) = c * s_of z :=
              hs_unique ((hs_of (c • z)).symm.trans hsmul)
            refine Prod.ext ?_ hs_eq
            change eP₀ _ = c • eP₀ _
            rw [← map_smul eP₀]
            congr 1
            apply Subtype.ext
            change c • z.1 - s_of (c • z) • x₀ = c • (z.1 - s_of z • x₀)
            rw [hs_eq, mul_smul, smul_sub] }
      let eSnoc : ((Fin r₀ → R) × R) ≃ₗ[R] (Fin (r₀ + 1) → R) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun v ↦ (fun i ↦ v i.castSucc, v (Fin.last r₀))
          left_inv := fun ⟨v, s⟩ ↦ by simp
          right_inv := fun v ↦ funext (Fin.lastCases (by simp) (by simp [Fin.snoc_castSucc]))
          map_add' := fun p₁ p₂ ↦ funext (Fin.lastCases (by simp) (by simp [Fin.snoc_castSucc]))
          map_smul' := fun c p ↦ funext (Fin.lastCases (by simp) (by simp [Fin.snoc_castSucc])) }
      exact ⟨r₀ + 1, ⟨eProd.trans eSnoc⟩⟩

private def vecMulEnd {R : Type*} [Ring R] (m : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    Module.End R (Fin m → R) where
  toFun v := Matrix.vecMul v A
  map_add' u v := by
    ext j
    simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
      RingHom.id_apply]

private lemma vecMulEnd_apply {R : Type*} [Ring R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (v : Fin m → R) : vecMulEnd m A v = Matrix.vecMul v A :=
  rfl

private def matrixEquivEndVecOp {R : Type*} [Ring R] (m : ℕ) :
    Matrix (Fin m) (Fin m) R ≃+* (Module.End R (Fin m → R))ᵐᵒᵖ where
  toFun A := MulOpposite.op (vecMulEnd m A)
  invFun f := Matrix.of fun i j ↦ f.unop (Pi.single i 1) j
  left_inv A := by
    ext i j
    simp [vecMulEnd_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
  right_inv f := MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : R) := by
      ext j
      simp [Pi.single_apply, Finset.sum_apply]
    ext j
    calc
      (vecMulEnd m (Matrix.of fun i j ↦ f.unop (Pi.single i 1) j) v) j
        = ∑ i : Fin m, v i * f.unop (Pi.single i 1) j := by
          simp [vecMulEnd_apply, Matrix.vecMul, dotProduct]
      _ = (f.unop (∑ i : Fin m, v i • Pi.single i (1 : R))) j := by
          rw [map_sum]
          simp [Finset.sum_apply, map_smul, smul_eq_mul]
      _ = f.unop v j := by rw [← hv]
  map_mul' A B := MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_apply_eq_comp, vecMulEnd_apply,
      Matrix.vecMul_vecMul]
  map_add' A B := MulOpposite.unop_injective <| LinearMap.ext fun v ↦ by
    simp only [MulOpposite.unop_add, MulOpposite.unop_op, LinearMap.add_apply, vecMulEnd_apply,
      Matrix.vecMul_add]

private noncomputable def cornerEquivEndRangeOp {R : Type*} [Ring R] {m : ℕ}
    {f : Matrix (Fin m) (Fin m) R} (hf : IsIdempotentElem f) :
    hf.Corner ≃+* (Module.End R (LinearMap.range (vecMulEnd m f)))ᵐᵒᵖ := by
  let P := LinearMap.range (vecMulEnd m f)
  let p : Module.End R (Fin m → R) := vecMulEnd m f
  have hp : p ∘ₗ p = p := by
    apply LinearMap.ext
    intro v
    apply funext
    intro j
    simp only [LinearMap.comp_apply, p, vecMulEnd_apply, Matrix.vecMul_vecMul, hf.eq]
  have hp_mem : ∀ x ∈ P, p x = x := by
    rintro x ⟨v, rfl⟩
    exact LinearMap.congr_fun hp v
  have hmem_P : ∀ v : Fin m → R, p v ∈ P := fun v ↦ ⟨v, rfl⟩
  let toFun : hf.Corner →+* (Module.End R P)ᵐᵒᵖ :=
    { toFun := fun a ↦ MulOpposite.op
        { toFun := fun x ↦ ⟨vecMulEnd m a.1 x.1, by
            have ha : a.1 = a.1 * f := (hf.corner_val_mul a).symm
            rw [ha]
            refine ⟨vecMulEnd m a.1 x.1, ?_⟩
            simp [vecMulEnd_apply, Matrix.vecMul_vecMul]⟩
          map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x.1) }
      map_one' := MulOpposite.unop_injective <| LinearMap.ext fun x ↦ Subtype.ext (hp_mem x.1 x.2)
      map_mul' := fun a b ↦ MulOpposite.unop_injective <| LinearMap.ext fun x ↦ Subtype.ext <| by
        simp [vecMulEnd_apply, Matrix.vecMul_vecMul]
      map_zero' := MulOpposite.unop_injective <| LinearMap.ext fun x ↦ Subtype.ext <| by
        simp [vecMulEnd_apply]
      map_add' := fun a b ↦ MulOpposite.unop_injective <| LinearMap.ext fun x ↦ Subtype.ext <| by
        simp [vecMulEnd_apply, Matrix.vecMul_add] }
  let liftEnd (g : Module.End R P) : Module.End R (Fin m → R) :=
    (Submodule.subtype P).comp (g.comp (LinearMap.codRestrict P p hmem_P))
  let invFun : (Module.End R P)ᵐᵒᵖ → hf.Corner := fun g ↦
    ⟨(matrixEquivEndVecOp m).symm (MulOpposite.op (liftEnd g.unop)),
      (Subsemigroup.mem_corner_iff hf).mpr ⟨by
        apply (matrixEquivEndVecOp m).injective
        rw [map_mul, (matrixEquivEndVecOp m).apply_symm_apply]
        apply MulOpposite.unop_injective
        apply LinearMap.ext
        intro v
        apply funext
        intro j
        have hsub : LinearMap.codRestrict P p hmem_P (p v) = LinearMap.codRestrict P p hmem_P v :=
          Subtype.ext (hp_mem (p v) (hmem_P v))
        change ((liftEnd g.unop) (p v)) j = ((liftEnd g.unop) v) j
        simp only [liftEnd, LinearMap.comp_apply, Submodule.coe_subtype]
        rw [hsub], by
        apply (matrixEquivEndVecOp m).injective
        rw [map_mul, (matrixEquivEndVecOp m).apply_symm_apply]
        apply MulOpposite.unop_injective
        apply LinearMap.ext
        intro v
        apply funext
        intro j
        change p (liftEnd g.unop v) j = liftEnd g.unop v j
        exact congrFun (hp_mem _ (g.unop ⟨p v, hmem_P v⟩).2) j⟩⟩
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun a ↦ Subtype.ext <| (matrixEquivEndVecOp m).injective <| by
        rw [(matrixEquivEndVecOp m).apply_symm_apply]
        apply MulOpposite.unop_injective
        apply LinearMap.ext
        intro v
        apply funext
        intro j
        have ha : f * a.1 = a.1 := hf.mul_corner_val a
        change vecMulEnd m a.1 (p v) j = vecMulEnd m a.1 v j
        simp only [p, vecMulEnd_apply, Matrix.vecMul_vecMul, ha]
      right_inv := fun g ↦ MulOpposite.unop_injective <| LinearMap.ext fun x ↦ Subtype.ext <| by
        have hre : vecMulEnd m ((matrixEquivEndVecOp m).symm (MulOpposite.op (liftEnd g.unop))) =
            liftEnd g.unop :=
          congrArg MulOpposite.unop
            ((matrixEquivEndVecOp m).apply_symm_apply (MulOpposite.op (liftEnd g.unop)))
        change (vecMulEnd m ((matrixEquivEndVecOp m).symm (MulOpposite.op (liftEnd g.unop))) x.1) =
          (g.unop x).1
        rw [hre]
        simp only [liftEnd, LinearMap.comp_apply, Submodule.coe_subtype]
        have hx : LinearMap.codRestrict P p hmem_P x.1 = x := Subtype.ext (hp_mem x.1 x.2)
        rw [hx]
      map_mul' := toFun.map_mul'
      map_add' := toFun.map_add' }

/-- Every principal left ideal domain (possibly noncommutative) satisfies the `(n, m)`-condition
(`IsMatrixSizeInvariant`). -/
instance (priority := 100) isMatrixSizeInvariant_of_isPrincipalIdealRing {R : Type*} [Ring R]
    [IsDomain R] [IsPrincipalIdealRing R] : IsMatrixSizeInvariant R := by
  refine ⟨fun {n m} _ _ ⟨e⟩ ↦ ?_⟩
  let f : Fin n → Matrix (Fin m) (Fin m) R := fun i ↦ e (Matrix.single i i 1)
  have hf_idem : ∀ i, IsIdempotentElem (f i) := fun i ↦
    (Matrix.isIdempotentElem_single_one (α := R) i).map e
  have hf_ortho : ∀ i j, i ≠ j → f i * f j = 0 := fun i j hij ↦ by
    rw [← map_mul]
    have h0 : Matrix.single i i (1 : R) * Matrix.single j j 1 = 0 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simp [hij]
      · simp [hjk]
    rw [h0, map_zero]
  have hf_sum : ∑ i : Fin n, f i = 1 := by
    rw [← map_sum, Matrix.sum_single_one, map_one]
  let P : Fin n → Submodule R (Fin m → R) := fun i ↦ LinearMap.range (vecMulEnd m (f i))
  have hr : ∀ i, ∃ r : ℕ, Nonempty (P i ≃ₗ[R] (Fin r → R)) := fun i ↦
    submoduleFinEquivFunOfPID m (P i)
  choose r hr_equiv using hr
  have hr_one : ∀ i, r i = 1 := fun i ↦ by
    have hcr : (hf_idem i).Corner ≃+* R :=
      (IsIdempotentElem.cornerEquiv (Matrix.isIdempotentElem_single_one i) e).symm.trans
        (Matrix.cornerSingleOneEquiv i)
    have hEnd : (Module.End R (Fin (r i) → R))ᵐᵒᵖ ≃+* R :=
      (RingEquiv.op ((Classical.choice (hr_equiv i)).symm.conjRingEquiv)).trans <|
        (cornerEquivEndRangeOp (hf_idem i)).symm.trans hcr
    rcases Nat.lt_trichotomy (r i) 1 with h0 | h1 | hgt
    · have hr0 : r i = 0 := Nat.lt_one_iff.mp h0
      have : Subsingleton (Fin (r i) → R) := by rw [hr0]; infer_instance
      have : Subsingleton R := hEnd.symm.injective.subsingleton
      exact False.elim (zero_ne_one (Subsingleton.elim (0 : R) 1))
    · exact h1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hgt)
      let M01 : Matrix (Fin (r i)) (Fin (r i)) R :=
        Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1
      let g01 : (Module.End R (Fin (r i) → R))ᵐᵒᵖ := matrixEquivEndVecOp (r i) M01
      have hg_ne : hEnd g01 ≠ 0 := by
        intro h0
        have h0' : hEnd g01 = hEnd 0 := h0.trans (map_zero hEnd).symm
        have hg0 : g01 = 0 := hEnd.injective h0'
        have hm0 : M01 = 0 := (matrixEquivEndVecOp (r i)).injective
          (hg0.trans (map_zero (matrixEquivEndVecOp (r i))).symm)
        have h01 := congrFun (congrFun hm0 ⟨0, by omega⟩) ⟨1, by omega⟩
        simp [M01, Matrix.single] at h01
      have hg_sq : hEnd g01 * hEnd g01 = 0 := by
        rw [← map_mul]
        have hsq : M01 * M01 = 0 := by
          ext a b
          simp only [M01, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          split_ifs with h1 h2
          · have hval := congrArg Fin.val (h1.2.trans h2.1.symm)
            simp at hval
          · simp
          · simp
          · simp
        rw [show g01 * g01 = 0 by simp [g01, ← map_mul, hsq]]
        exact map_zero hEnd
      exact False.elim (hg_ne ((mul_eq_zero.mp hg_sq).elim id id))
  have hpi : (Fin m → R) ≃ₗ[R] (i : Fin n) → P i :=
    { toFun := fun v i ↦ ⟨vecMulEnd m (f i) v, ⟨v, rfl⟩⟩
      invFun := fun w ↦ ∑ i : Fin n, (w i).1
      left_inv := fun v ↦ by
        change ∑ i : Fin n, vecMulEnd m (f i) v = v
        ext j
        simp only [Finset.sum_apply, vecMulEnd_apply, Matrix.vecMul, dotProduct]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have hrow : ∀ k, ∑ i : Fin n, f i k j = (1 : Matrix (Fin m) (Fin m) R) k j := fun k ↦ by
          simpa only [Matrix.sum_apply] using congrFun (congrFun hf_sum k) j
        simp [hrow, Matrix.one_apply]
      right_inv := fun w ↦ funext fun i ↦ Subtype.ext <| by
        change vecMulEnd m (f i) (∑ k : Fin n, (w k).1) = (w i).1
        rw [map_sum, Finset.sum_eq_single i]
        · obtain ⟨v, hv⟩ := (w i).2
          rw [← hv]
          simp [vecMulEnd_apply, Matrix.vecMul_vecMul, (hf_idem i).eq]
        · intro k _ hki
          obtain ⟨v, hv⟩ := (w k).2
          rw [← hv]
          simp [vecMulEnd_apply, Matrix.vecMul_vecMul, hf_ortho k i hki]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      map_add' := fun u v ↦ funext fun i ↦ Subtype.ext (map_add _ u v)
      map_smul' := fun c v ↦ funext fun i ↦ Subtype.ext (map_smul _ c v) }
  let eOne (i : Fin n) : P i ≃ₗ[R] R :=
    (Classical.choice (hr_equiv i)).trans
      { toFun := fun v ↦ v ⟨0, by rw [hr_one i]; exact Nat.one_pos⟩
        invFun := fun r _ ↦ r
        left_inv := fun v ↦ funext fun j ↦ by
          have hlt : (j : ℕ) < 1 := hr_one i ▸ j.isLt
          have hj : j = ⟨0, by rw [hr_one i]; exact Nat.one_pos⟩ :=
            Fin.ext (by change (j : ℕ) = 0; omega)
          rw [hj]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let eFin : (Fin m → R) ≃ₗ[R] (Fin n → R) := hpi.trans (LinearEquiv.piCongrRight eOne)
  exact eq_of_fin_equiv R eFin

/-- Every principal right ideal domain (possibly noncommutative) satisfies the `(n, m)`-condition
(`IsMatrixSizeInvariant`). -/
theorem isMatrixSizeInvariant_of_isPrincipalIdealRing_op {R : Type*} [Ring R] [IsDomain R]
    [IsPrincipalIdealRing Rᵐᵒᵖ] : IsMatrixSizeInvariant R := by
  have h1 : IsMatrixSizeInvariant Rᵐᵒᵖ := isMatrixSizeInvariant_of_isPrincipalIdealRing
  have h2 : IsMatrixSizeInvariant (Rᵐᵒᵖ)ᵐᵒᵖ := h1.mulOpposite
  exact h2.of_ringEquiv (RingEquiv.opOp R).symm

end MatrixSizeInvariant

end Ring

namespace RingEquiv

open TauCeti PaperLib.Ring
open scoped PaperLib.Ring.IsIndecomposable PaperLib.Ring.IsMatrixSizeInvariant

section IndecomposableProducts

variable {ι κ : Type*} {A : ι → Type*} {B : κ → Type*}
  [∀ i, Ring (A i)] [∀ i, Ring.IsIndecomposable (A i)]
  [∀ j, Ring (B j)] [∀ j, Ring.IsIndecomposable (B j)]

section Helpers

variable [DecidableEq ι] [DecidableEq κ]

omit [∀ i, Ring.IsIndecomposable (A i)] [DecidableEq κ] in
private theorem image_coordinate_eq_zero_or_one_of_indec
    (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) (j : κ) :
    f (Pi.single i (1 : A i)) j = 0 ∨ f (Pi.single i (1 : A i)) j = 1 := by
  have hsingle : Pi.single i (1 : A i) ∈ centralIdempotents (∀ i, A i) := by
    rw [mem_centralIdempotents_pi]
    intro k
    by_cases h : k = i
    · subst h
      simpa using (one_mem_centralIdempotents (R := A k))
    · simpa [Pi.single_eq_of_ne h] using (zero_mem_centralIdempotents (R := A k))
  have hmem := (mem_centralIdempotents_pi B).mp (f.map_mem_centralIdempotents hsingle) j
  exact IsIndecomposable.eq_zero_or_one hmem

private theorem image_single_one_of_coord_eq_one_of_indec
    (f : (∀ i, A i) ≃+* (∀ j, B j)) {i : ι} {j : κ}
    (h : f (Pi.single i (1 : A i)) j = 1) :
    f (Pi.single i (1 : A i)) = Pi.single j (1 : B j) := by
  have hmul : Pi.single j (1 : B j) * f (Pi.single i (1 : A i)) =
      Pi.single j (1 : B j) := by rw [← Pi.single_mul_left, h, one_mul]
  have hpre := congrArg f.symm hmul
  rw [map_mul, f.symm_apply_apply, ← Pi.single_mul_right, mul_one] at hpre
  have hcoord : f.symm (Pi.single j (1 : B j)) i = 1 := by
    rcases image_coordinate_eq_zero_or_one_of_indec f.symm j i with hz | ho
    · rw [hz, Pi.single_zero] at hpre
      have hz' := congrArg f hpre
      have := congrFun hz' j
      simp at this
    · exact ho
  rw [hcoord] at hpre
  exact (congrArg f hpre).trans (f.apply_symm_apply _)

private theorem exists_image_single_one_of_indec (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) :
    ∃ j : κ, f (Pi.single i (1 : A i)) = Pi.single j (1 : B j) := by
  have himage : f (Pi.single i (1 : A i)) ≠ 0 := by simp
  obtain ⟨j, hj⟩ := Function.ne_iff.mp himage
  exact ⟨j, image_single_one_of_coord_eq_one_of_indec f
    ((image_coordinate_eq_zero_or_one_of_indec f i j).resolve_left hj)⟩

private noncomputable def indecTargetIndex (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) : κ :=
  (exists_image_single_one_of_indec f i).choose

private theorem image_single_one_indecTargetIndex (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) :
    f (Pi.single i (1 : A i)) = Pi.single (indecTargetIndex f i) (1 : B (indecTargetIndex f i)) :=
  (exists_image_single_one_of_indec f i).choose_spec

private theorem indecTargetIndex_bijective (f : (∀ i, A i) ≃+* (∀ j, B j)) :
    Function.Bijective (indecTargetIndex f) := by
  constructor
  · intro i i' h
    have hsingle : Pi.single i (1 : A i) = Pi.single i' (1 : A i') := f.injective (by
      rw [image_single_one_indecTargetIndex, image_single_one_indecTargetIndex, h])
    by_contra hi
    have := congrFun hsingle i
    simp [Pi.single_eq_of_ne hi] at this
  · intro j
    obtain ⟨i, hi⟩ := exists_image_single_one_of_indec f.symm j
    refine ⟨i, ?_⟩
    have hsingle :
        Pi.single (indecTargetIndex f i) (1 : B (indecTargetIndex f i)) =
          Pi.single j (1 : B j) := by
      rw [← image_single_one_indecTargetIndex, ← hi, f.apply_symm_apply]
    by_contra hj
    have := congrFun hsingle j
    simp [Pi.single_eq_of_ne (Ne.symm hj)] at this

private noncomputable def indecBlockEquiv (f : (∀ i, A i) ≃+* (∀ j, B j)) : ι ≃ κ :=
  Equiv.ofBijective (indecTargetIndex f) (indecTargetIndex_bijective f)

private theorem image_single_one_indecBlockEquiv (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) :
    f (Pi.single i (1 : A i)) = Pi.single (indecBlockEquiv f i) (1 : B (indecBlockEquiv f i)) :=
  image_single_one_indecTargetIndex f i

private theorem map_single_eq_single_indec (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) (x : A i) :
    f (Pi.single i x) =
      Pi.single (indecBlockEquiv f i) (f (Pi.single i x) (indecBlockEquiv f i)) := by
  have hmul : Pi.single i (1 : A i) * Pi.single i x = Pi.single i x := by
    rw [← Pi.single_mul, one_mul]
  have h := congrArg f hmul
  rw [map_mul, image_single_one_indecBlockEquiv, ← Pi.single_mul_left, one_mul] at h
  exact h.symm

private theorem symm_map_single_eq_single_indec (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι)
    (y : B (indecBlockEquiv f i)) :
    f.symm (Pi.single (indecBlockEquiv f i) y) =
      Pi.single i (f.symm (Pi.single (indecBlockEquiv f i) y) i) := by
  have hcoord : f.symm (Pi.single (indecBlockEquiv f i) (1 : B (indecBlockEquiv f i))) =
      Pi.single i (1 : A i) := by rw [← image_single_one_indecBlockEquiv, f.symm_apply_apply]
  have hmul : Pi.single (indecBlockEquiv f i) (1 : B (indecBlockEquiv f i)) *
      Pi.single (indecBlockEquiv f i) y = Pi.single (indecBlockEquiv f i) y := by
    rw [← Pi.single_mul, one_mul]
  have h := congrArg f.symm hmul
  rw [map_mul, hcoord, ← Pi.single_mul_left, one_mul] at h
  exact h.symm

private noncomputable def indecFactorRingEquiv (f : (∀ i, A i) ≃+* (∀ j, B j)) (i : ι) :
    A i ≃+* B (indecBlockEquiv f i) where
  toFun x := f (Pi.single i x) (indecBlockEquiv f i)
  invFun y := f.symm (Pi.single (indecBlockEquiv f i) y) i
  map_add' x y := by rw [Pi.single_add, map_add]; rfl
  map_mul' x y := by rw [Pi.single_mul, map_mul]; rfl
  left_inv x := by
    have h := congrFun (congrArg f.symm (map_single_eq_single_indec f i x)) i
    rw [f.symm_apply_apply, Pi.single_eq_same] at h
    exact h.symm
  right_inv y := by
    have h := congrFun (congrArg f (symm_map_single_eq_single_indec f i y)) (indecBlockEquiv f i)
    rw [f.apply_symm_apply, Pi.single_eq_same] at h
    exact h.symm

end Helpers

/-- **A ring isomorphism between arbitrary products of indecomposable rings permutes their factors**
through an index bijection and matched factor isomorphisms acting coordinatewise. -/
theorem exists_equiv_factors_of_isIndecomposable (f : (∀ i, A i) ≃+* (∀ j, B j)) :
    ∃ σ : ι ≃ κ, ∀ i, ∃ e : A i ≃+* B (σ i), ∀ a, f a (σ i) = e (a i) := by
  classical
  refine ⟨indecBlockEquiv f, fun i ↦ ⟨indecFactorRingEquiv f i, fun a ↦ ?_⟩⟩
  have hmul : Pi.single i (1 : A i) * a = Pi.single i (a i) := by
    rw [← Pi.single_mul_left, one_mul]
  have h := congrFun (congrArg f hmul) (indecBlockEquiv f i)
  change f a (indecBlockEquiv f i) = f (Pi.single i (a i)) (indecBlockEquiv f i)
  simpa only [map_mul, image_single_one_indecBlockEquiv, Pi.mul_apply, Pi.single_eq_same, one_mul]
    using h

/-- If a ring isomorphism `f : (∀ i, A i) ≃+* (∀ j, B j)` acts coordinatewise via `σ` and `e`, then
`f` sends each coordinate unit `Pi.single i 1` to `Pi.single (σ i) 1`. -/
theorem map_single_one_of_forall_apply_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {A : ι → Type*} {B : κ → Type*} [∀ i, Ring (A i)] [∀ j, Ring (B j)]
    (f : (∀ i, A i) ≃+* (∀ j, B j)) (σ : ι ≃ κ)
    (he : ∀ i, ∃ e : A i ≃+* B (σ i), ∀ a, f a (σ i) = e (a i)) (i : ι) :
    f (Pi.single i (1 : A i)) = Pi.single (σ i) (1 : B (σ i)) := by
  ext j
  obtain ⟨k, rfl⟩ := σ.surjective j
  obtain ⟨ek, hfk⟩ := he k
  rw [hfk (Pi.single i 1)]
  by_cases hki : k = i
  · subst hki
    simp
  · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne (σ.injective.ne hki)]

end IndecomposableProducts

section CardAndBlocks

/-- Two presentations of a ring as products of indecomposable rings have equal `Nat.card` of their
index sets. -/
theorem card_eq_of_pi_of_isIndecomposable {R : Type*} [Ring R]
    {ι κ : Type*} {A : ι → Type*} {B : κ → Type*}
    [∀ i, Ring (A i)] [∀ i, Ring.IsIndecomposable (A i)]
    [∀ j, Ring (B j)] [∀ j, Ring.IsIndecomposable (B j)]
    (f : R ≃+* ∀ i, A i) (g : R ≃+* ∀ j, B j) : Nat.card ι = Nat.card κ := by
  obtain ⟨σ, -⟩ := exists_equiv_factors_of_isIndecomposable (f.symm.trans g)
  exact Nat.card_congr σ

/-- **Block uniqueness for products of matrix rings over an indecomposable ring with the
`(n, m)`-condition**: any ring isomorphism `∏ i, M_{d₁ i}(R) ≃+* ∏ j, M_{d₂ j}(R)` induces an
index bijection `σ : ι ≃ κ` preserving block sizes (`d₁ i = d₂ (σ i)`) and carrying coordinate
central idempotents `Pi.single i 1` to `Pi.single (σ i) 1`. -/
theorem blocks_unique_of_isIndecomposable_of_isMatrixSizeInvariant {R : Type*} [Ring R]
    [Ring.IsIndecomposable R] [Ring.IsMatrixSizeInvariant R]
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {d₁ : ι → ℕ} {d₂ : κ → ℕ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j)
    (f : (∀ i, Matrix (Fin (d₁ i)) (Fin (d₁ i)) R) ≃+*
      (∀ j, Matrix (Fin (d₂ j)) (Fin (d₂ j)) R)) :
    ∃ σ : ι ≃ κ,
      (∀ i, d₁ i = d₂ (σ i)) ∧
      (∀ i, f (Pi.single i 1) = Pi.single (σ i) 1) := by
  have : ∀ i, Nonempty (Fin (d₁ i)) := fun i ↦ Fin.pos_iff_nonempty.mp (hd₁ i)
  have : ∀ j, Nonempty (Fin (d₂ j)) := fun j ↦ Fin.pos_iff_nonempty.mp (hd₂ j)
  have : ∀ i, Ring.IsIndecomposable (Matrix (Fin (d₁ i)) (Fin (d₁ i)) R) :=
    fun i ↦ Ring.isIndecomposable_matrix_iff.mpr inferInstance
  have : ∀ j, Ring.IsIndecomposable (Matrix (Fin (d₂ j)) (Fin (d₂ j)) R) :=
    fun j ↦ Ring.isIndecomposable_matrix_iff.mpr inferInstance
  obtain ⟨σ, hσ⟩ := exists_equiv_factors_of_isIndecomposable f
  refine ⟨σ, fun i ↦ ?_, fun i ↦ map_single_one_of_forall_apply_eq f σ hσ i⟩
  obtain ⟨e, -⟩ := hσ i
  exact (Ring.IsMatrixSizeInvariant.eq_of_matrix_ringEquiv (hd₁ i) (hd₂ (σ i)) ⟨e⟩).symm

end CardAndBlocks

end RingEquiv

end PaperLib

end
