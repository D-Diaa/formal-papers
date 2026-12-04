module

public import PaperLib.RingTheory.MatrixRing.FormalMatrix.BlockStructure
public import PaperLib.RingTheory.MatrixRing.FormalMatrix.IndecomposableProd
public import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Quotient
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Prime Radicals of `(01)`- and `(s1)`-Formal Matrix Rings

This module computes the Baer–McCoy prime radical
`(⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical` for `(01)`- and `(s1)`-formal
matrix rings over an arbitrary unital associative ring `R` and establishes the block-matrix
quotient decomposition of `MultiplierFormalMatrix s ⧸ P(K)`:

1. **General prime-radical kernel and quotient compatibility**:
   For any multiplier family `s` over `[Ring R]` and finite `[Fintype ι]`, the entrywise ideal
   `PaperLib.Ring.MultiplierFormalMatrix.entrywiseIdeal s (⊥ : TwoSidedIdeal R).primeRadical` is
   contained in `(⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical`
   (`PaperLib.Ring.MultiplierFormalMatrix.entrywiseIdeal_primeRadical_le`), and surjective ring
   homomorphisms whose kernel lies in `(⊥ : TwoSidedIdeal A).primeRadical` pull back
   `(⊥).primeRadical` strictly (`PaperLib.TwoSidedIdeal.primeRadical_bot_eq_comap_of_surjective`).
2. **`(01)`-prime radical and block-matrix quotient**:
   Over a semiprime ring `R'`, the prime radical of `MultiplierFormalMatrix s'` for a
   `(01)`-multiplier family `s'` equals `PaperLib.Ring.MultiplierFormalMatrix.offBlockIdeal hs'`
   (`PaperLib.Ring.MultiplierFormalMatrix.primeRadical_bot_eq_offBlockIdeal`), proved via
   semiprimality of the block-diagonal quotient
   `PaperLib.Ring.MultiplierFormalMatrix.quotientOffBlockIdealEquiv` and nilpotence
   `PaperLib.Ring.MultiplierFormalMatrix.offBlockIdeal_pow_card_add_one_eq_bot`. Descending along
   `R →+* R ⧸ P(R)` yields
   `PaperLib.Ring.MultiplierFormalMatrix.mem_primeRadical_bot_iff_of_reduce`,
   `PaperLib.Ring.MultiplierFormalMatrix.mem_primeRadical_bot_iff_of_isZeroOne`,
   `PaperLib.Ring.MultiplierFormalMatrix.mem_primeRadical_bot_iff_of_isSOne`, and the
   product-of-matrix-rings quotient isomorphism
   `PaperLib.Ring.MultiplierFormalMatrix.quotientPrimeRadicalEquivPiMatrixOfSetoid`.

## Main declarations

* `PaperLib.TwoSidedIdeal.primeRadical_map_ringEquiv`,
  `PaperLib.TwoSidedIdeal.primeRadical_bot_eq_comap_of_surjective`,
  `PaperLib.RingEquiv.primeRadicalQuotientEquiv`, `PaperLib.Ring.isSemiprimeRing_pi`.
* `PaperLib.Ring.FormalMatrixMultipliers.map`,
  `PaperLib.Ring.FormalMatrixMultipliers.mapOfSurjective`,
  `PaperLib.Ring.MultiplierFormalMatrix.mapRingHom`,
  `PaperLib.Ring.MultiplierFormalMatrix.entrywiseIdeal`,
  `PaperLib.Ring.MultiplierFormalMatrix.entrywiseIdeal_primeRadical_le`.
* `PaperLib.Ring.FormalMatrixMultipliers.IsZeroOne.setoid`,
  `PaperLib.Ring.FormalMatrixMultipliers.IsZeroOne.coeff_congr`,
  `PaperLib.Ring.MultiplierFormalMatrix.offBlockIdeal`,
  `PaperLib.Ring.MultiplierFormalMatrix.quotientOffBlockIdealEquiv`,
  `PaperLib.Ring.MultiplierFormalMatrix.offBlockIdeal_pow_card_add_one_eq_bot`,
  `PaperLib.Ring.MultiplierFormalMatrix.primeRadical_bot_eq_offBlockIdeal`.
* `PaperLib.Ring.MultiplierFormalMatrix.mem_primeRadical_bot_iff_of_reduce`,
  `PaperLib.Ring.MultiplierFormalMatrix.mem_primeRadical_bot_iff_of_isZeroOne`,
  `PaperLib.Ring.MultiplierFormalMatrix.mem_primeRadical_bot_iff_of_isSOne`,
  `PaperLib.Ring.MultiplierFormalMatrix.quotientPrimeRadicalEquivPiMatrixOfSetoid`.
-/

public section

namespace PaperLib

namespace TwoSidedIdeal

open _root_.TwoSidedIdeal

section PrimeRadicalEquiv

variable {A B : Type*} [Ring A] [Ring B]

/-- Pushforward of the prime radical along a ring isomorphism equals the prime radical of the
pushforward ideal. -/
theorem primeRadical_map_ringEquiv (f : A ≃+* B) (I : TwoSidedIdeal A) :
    I.primeRadical.map f = (I.map f).primeRadical := by
  have hker : ker f = ⊥ := by
    ext x
    simp [mem_ker]
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [mem_map_iff_of_surjective f f.surjective] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mem_primeRadical_iff] at hx ⊢
    intro Q hQ hIQ
    have hQ' : (Q.comap f).IsPrime :=
      (comap_isPrime_iff_of_surjective f f.surjective).mpr hQ
    have hIQ' : I ≤ Q.comap f := by
      have h' := comap_le_comap f hIQ
      rwa [comap_map_eq_self_of_ker_le f f.surjective (hker.le.trans bot_le)] at h'
    exact (mem_comap f).mp (hx (Q.comap f) hQ' hIQ')
  · intro y hy
    rw [mem_map_iff_of_surjective f f.surjective]
    refine ⟨f.symm y, mem_primeRadical_iff.mpr fun P hP hIP ↦ ?_, f.apply_symm_apply y⟩
    have hPm : (P.map f).IsPrime := by
      rw [← comap_isPrime_iff_of_surjective f f.surjective,
        comap_map_eq_self_of_ker_le f f.surjective (hker.le.trans bot_le)]
      exact hP
    have hyP := mem_primeRadical_iff.mp hy (P.map f) hPm (map_mono f hIP)
    rw [mem_map_iff_of_surjective f f.surjective] at hyP
    obtain ⟨x, hxP, hxy⟩ := hyP
    have hx' : f.symm y = x := by rw [← hxy, f.symm_apply_apply]
    rwa [hx']

/-- Pushforward along a surjective ring homomorphism commutes with natural powers of ideals. -/
theorem map_pow_of_surjective {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    (f : F) (hf : Function.Surjective f) (I : TwoSidedIdeal A) :
    ∀ k : ℕ, (I ^ k).map f = (I.map f) ^ k
  | 0 => by rw [pow_zero, pow_zero, one_eq_top, one_eq_top, map_top_of_surjective f hf]
  | k + 1 => by
    rw [pow_succ, pow_succ, map_mul_of_surjective f hf, map_pow_of_surjective f hf I k]

/-- If `φ : A →+* B` is surjective and `ker φ ≤ (⊥ : TwoSidedIdeal A).primeRadical`, then the
prime radical of `⊥` in `A` is the pullback of the prime radical of `⊥` in `B`. -/
theorem primeRadical_bot_eq_comap_of_surjective (φ : A →+* B) (hφ : Function.Surjective φ)
    (hker : ker φ ≤ (⊥ : TwoSidedIdeal A).primeRadical) :
    (⊥ : TwoSidedIdeal A).primeRadical = (⊥ : TwoSidedIdeal B).primeRadical.comap φ := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_comap, mem_primeRadical_iff]
    intro Q hQ _
    have hQ' : (Q.comap φ).IsPrime := (comap_isPrime_iff_of_surjective φ hφ).mpr hQ
    exact (mem_comap φ).mp (mem_primeRadical_iff.mp hx (Q.comap φ) hQ' bot_le)
  · intro x hx
    rw [mem_comap, mem_primeRadical_iff] at hx
    rw [mem_primeRadical_iff]
    intro P hP _
    have hkerP : ker φ ≤ P := hker.trans (primeRadical_le_of_isPrime hP bot_le)
    have hPm : (P.map φ).IsPrime := by
      rw [← comap_isPrime_iff_of_surjective φ hφ, comap_map_eq_self_of_ker_le φ hφ hkerP]
      exact hP
    have hφx : φ x ∈ P.map φ := hx (P.map φ) hPm bot_le
    rwa [← comap_map_eq_self_of_ker_le φ hφ hkerP, mem_comap]

/-- If `R` is nontrivial, then `(⊥ : TwoSidedIdeal R).primeRadical ≠ ⊤`, so `R ⧸ P(R)` is
nontrivial. -/
theorem nontrivial_quotient_primeRadical_bot (R : Type*) [Ring R] [Nontrivial R] :
    Nontrivial (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) := by
  rw [nontrivial_quotient_iff]
  obtain ⟨M, hM⟩ := exists_isMaximal R
  intro htop
  have hle : (⊥ : TwoSidedIdeal R).primeRadical ≤ M :=
    primeRadical_le_of_isPrime hM.isPrime bot_le
  rw [htop] at hle
  exact hM.ne_top (top_le_iff.mp hle)

end PrimeRadicalEquiv

end TwoSidedIdeal

namespace RingEquiv

/-- A ring isomorphism `f : A ≃+* B` induces a ring isomorphism between prime-radical quotients
`A ⧸ P(A) ≃+* B ⧸ P(B)`. -/
def primeRadicalQuotientEquiv {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B) :
    (A ⧸ (⊥ : TwoSidedIdeal A).primeRadical) ≃+* (B ⧸ (⊥ : TwoSidedIdeal B).primeRadical) where
  toFun := TwoSidedIdeal.Quotient.lift _
    ((TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal B).primeRadical).comp
      f.toNonUnitalRingHom) fun a ha ↦ by
    rw [NonUnitalRingHom.comp_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    have hmap := TwoSidedIdeal.primeRadical_map_ringEquiv f (⊥ : TwoSidedIdeal A)
    rw [TwoSidedIdeal.map_bot] at hmap
    rw [← hmap]
    exact TwoSidedIdeal.subset_span ⟨a, ha, rfl⟩
  invFun := TwoSidedIdeal.Quotient.lift _
    ((TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal A).primeRadical).comp
      f.symm.toNonUnitalRingHom) fun b hb ↦ by
    rw [NonUnitalRingHom.comp_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    have hmap := TwoSidedIdeal.primeRadical_map_ringEquiv f.symm (⊥ : TwoSidedIdeal B)
    rw [TwoSidedIdeal.map_bot] at hmap
    rw [← hmap]
    exact TwoSidedIdeal.subset_span ⟨b, hb, rfl⟩
  left_inv := TwoSidedIdeal.Quotient.forall.mpr fun a ↦ by
    change TwoSidedIdeal.Quotient.lift _ _ _
      (TwoSidedIdeal.Quotient.lift _ _ _ (TwoSidedIdeal.Quotient.mk _ a)) = _
    rw [TwoSidedIdeal.Quotient.lift_mk, NonUnitalRingHom.comp_apply,
      TwoSidedIdeal.Quotient.lift_mk, NonUnitalRingHom.comp_apply]
    simp
  right_inv := TwoSidedIdeal.Quotient.forall.mpr fun b ↦ by
    change TwoSidedIdeal.Quotient.lift _ _ _
      (TwoSidedIdeal.Quotient.lift _ _ _ (TwoSidedIdeal.Quotient.mk _ b)) = _
    rw [TwoSidedIdeal.Quotient.lift_mk, NonUnitalRingHom.comp_apply,
      TwoSidedIdeal.Quotient.lift_mk, NonUnitalRingHom.comp_apply]
    simp
  map_mul' := map_mul _
  map_add' := map_add _

/-- Evaluation of `PaperLib.RingEquiv.primeRadicalQuotientEquiv` on quotient cosets. -/
@[simp, grind =]
theorem primeRadicalQuotientEquiv_mk {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B) (a : A) :
    primeRadicalQuotientEquiv f (TwoSidedIdeal.Quotient.mk _ a) =
      TwoSidedIdeal.Quotient.mk _ (f a) := by
  change TwoSidedIdeal.Quotient.lift _ _ _ (TwoSidedIdeal.Quotient.mk _ a) = _
  rw [TwoSidedIdeal.Quotient.lift_mk, NonUnitalRingHom.comp_apply]
  rfl

end RingEquiv

namespace Ring

/-- An arbitrary product of semiprime rings is semiprime. -/
theorem isSemiprimeRing_pi {ι : Type*} {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, IsSemiprimeRing (A i)] :
    IsSemiprimeRing (∀ i, A i) := by
  classical
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  ext i
  exact (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A i)).mp inferInstance (a i)
    fun r ↦ by simpa using congrFun (ha (Pi.single i r)) i

namespace FormalMatrixMultipliers

section Map

variable {ι R S : Type*} [Ring R] [Ring S]

/-- Push a multiplier family `s : FormalMatrixMultipliers ι R` forward along `φ : R →+* S`,
given that all images `φ (s i j k)` lie in `Subring.center S`. -/
@[expose] def map (s : FormalMatrixMultipliers ι R) (φ : R →+* S)
    (hcent : ∀ i j k, φ (s i j k) ∈ Subring.center S) : FormalMatrixMultipliers ι S where
  coeff i j k := φ (s i j k)
  mem_center' := hcent
  self_left' i k := by rw [s.self_left, map_one]
  self_right' i k := by rw [s.self_right, map_one]
  assoc' i j k l := by simp only [← map_mul, s.assoc i j k l]

/-- Entrywise evaluation of `FormalMatrixMultipliers.map`. -/
@[simp, grind =]
theorem map_apply (s : FormalMatrixMultipliers ι R) (φ : R →+* S)
    (hcent : ∀ i j k, φ (s i j k) ∈ Subring.center S) (i j k : ι) :
    s.map φ hcent i j k = φ (s i j k) :=
  rfl

/-- Push a multiplier family forward along a surjective ring homomorphism `φ : R →+* S`. -/
@[expose] def mapOfSurjective (s : FormalMatrixMultipliers ι R) (φ : R →+* S)
    (hφ : Function.Surjective φ) : FormalMatrixMultipliers ι S :=
  s.map φ fun i j k ↦ Subring.mem_center_iff.mpr fun y ↦ by
    obtain ⟨x, rfl⟩ := hφ y
    rw [← map_mul, ← map_mul, s.mul_comm_right i j k x]

/-- Entrywise evaluation of `FormalMatrixMultipliers.mapOfSurjective`. -/
@[simp, grind =]
theorem mapOfSurjective_apply (s : FormalMatrixMultipliers ι R) (φ : R →+* S)
    (hφ : Function.Surjective φ) (i j k : ι) :
    s.mapOfSurjective φ hφ i j k = φ (s i j k) :=
  rfl

end Map

section ZeroOneQuotient

variable {ι R : Type*} [Ring R]

/-- In any `(01)`-multiplier family, `s i j k` depends only on the `IsZeroOne.rel_equivalence`
classes of `i`, `j`, and `k`. -/
theorem IsZeroOne.coeff_congr {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    {i i' j j' k k' : ι} (hi : s i i' i = 1) (hj : s j j' j = 1) (hk : s k k' k = 1) :
    s i j k = s i' j' k' := by
  have h1 : s i j k = s i' j k := by
    have ha := s.assoc i i' j k
    rw [hs.eq_one_of_principal_eq_one_left hi j, hs.eq_one_of_principal_eq_one_left hi k,
      one_mul, one_mul] at ha
    exact ha
  have h2 : s i' j k = s i' j' k := by
    have ha := s.assoc i' j j' k
    rw [hs.eq_one_of_principal_eq_one_right hj i', hs.eq_one_of_principal_eq_one_left hj k,
      one_mul, mul_one] at ha
    exact ha.symm
  have h3 : s i' j' k = s i' j' k' := by
    have ha := s.assoc i' j' k k'
    rw [hs.eq_one_of_principal_eq_one_right hk i', hs.eq_one_of_principal_eq_one_right hk j',
      mul_one, mul_one] at ha
    exact ha
  exact h1.trans (h2.trans h3)

/-- The `Setoid` on `ι` determined by `s i j i = 1` for a `(01)`-multiplier family `s`. -/
@[expose] def IsZeroOne.setoid {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne) : Setoid ι :=
  ⟨fun i j ↦ s i j i = 1, hs.rel_equivalence⟩

/-- Entrywise characterization of `IsZeroOne.setoid`. -/
theorem IsZeroOne.setoid_iff {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne) (i j : ι) :
    hs.setoid i j ↔ s i j i = 1 :=
  Iff.rfl

/-- Descent of a `(01)`-multiplier family `s` to the quotient set of diagonal blocks
`Quotient hs.setoid`. -/
@[expose] def IsZeroOne.blockCoeff {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne) :
    Quotient hs.setoid → Quotient hs.setoid → Quotient hs.setoid → R :=
  fun u v w ↦
    Quotient.lift
      (fun i ↦ Quotient.lift₂ (s i)
        (fun _ _ _ _ hj hk ↦ hs.coeff_congr (hs.rel_equivalence.refl i) hj hk) v w)
      (fun i i' hi ↦ by
        induction v using Quotient.inductionOn with | h j =>
        induction w using Quotient.inductionOn with | h k =>
        exact hs.coeff_congr hi (hs.rel_equivalence.refl j) (hs.rel_equivalence.refl k))
      u

/-- Evaluation of `IsZeroOne.blockCoeff` on quotient representatives. -/
@[simp, grind =]
theorem IsZeroOne.blockCoeff_mk {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    (i j k : ι) :
    hs.blockCoeff (Quotient.mk hs.setoid i) (Quotient.mk hs.setoid j)
      (Quotient.mk hs.setoid k) = s i j k :=
  rfl

private lemma IsZeroOne.blockCoeff_eq_zero_or_one {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) (u v w : Quotient hs.setoid) :
    hs.blockCoeff u v w = 0 ∨ hs.blockCoeff u v w = 1 := by
  induction u using Quotient.inductionOn with | h i =>
  induction v using Quotient.inductionOn with | h j =>
  induction w using Quotient.inductionOn with | h k =>
  exact hs i j k

private lemma IsZeroOne.blockCoeff_self_right {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) (u w : Quotient hs.setoid) : hs.blockCoeff u w w = 1 := by
  induction u using Quotient.inductionOn with | h i =>
  induction w using Quotient.inductionOn with | h k =>
  exact s.self_right i k

private lemma IsZeroOne.blockCoeff_self_outer {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) {u v : Quotient hs.setoid} (huv : u ≠ v) :
    hs.blockCoeff u v u = 0 := by
  induction u using Quotient.inductionOn with | h i =>
  induction v using Quotient.inductionOn with | h j =>
  exact (hs i j i).resolve_right fun h1 ↦ huv (Quotient.sound h1)

private lemma IsZeroOne.blockCoeff_assoc {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) (u v w z : Quotient hs.setoid) :
    hs.blockCoeff u v w * hs.blockCoeff u w z = hs.blockCoeff u v z * hs.blockCoeff v w z := by
  induction u using Quotient.inductionOn with | h i =>
  induction v using Quotient.inductionOn with | h j =>
  induction w using Quotient.inductionOn with | h k =>
  induction z using Quotient.inductionOn with | h l =>
  exact s.assoc i j k l

end ZeroOneQuotient

end FormalMatrixMultipliers

namespace MultiplierFormalMatrix

section HomAndEntrywise

variable {ι R S : Type*} [Ring R] [Ring S] [Fintype ι] [DecidableEq ι]

/-- Entrywise ring homomorphism
`MultiplierFormalMatrix s →+* MultiplierFormalMatrix (s.map φ hcent)` induced by a ring
homomorphism `φ : R →+* S` keeping all multipliers central. -/
@[expose] def mapRingHom (s : FormalMatrixMultipliers ι R) (φ : R →+* S)
    (hcent : ∀ i j k, φ (s i j k) ∈ Subring.center S) :
    MultiplierFormalMatrix s →+* MultiplierFormalMatrix (s.map φ hcent) where
  toFun A := ofMatrix (A.toMatrix.map φ)
  map_one' := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp
  map_mul' A B := by
    ext i j
    simp [toMatrix_mul_apply, map_sum, map_mul]

/-- Entrywise evaluation of `MultiplierFormalMatrix.mapRingHom`. -/
@[simp, grind =]
theorem toMatrix_mapRingHom (s : FormalMatrixMultipliers ι R) (φ : R →+* S)
    (hcent : ∀ i j k, φ (s i j k) ∈ Subring.center S) (A : MultiplierFormalMatrix s) (i j : ι) :
    (mapRingHom s φ hcent A).toMatrix i j = φ (A.toMatrix i j) :=
  rfl

/-- `MultiplierFormalMatrix.mapRingHom` is surjective whenever `φ : R →+* S` is surjective. -/
theorem mapRingHom_surjective (s : FormalMatrixMultipliers ι R) (φ : R →+* S)
    (hφ : Function.Surjective φ) (hcent : ∀ i j k, φ (s i j k) ∈ Subring.center S) :
    Function.Surjective (mapRingHom s φ hcent) := by
  intro B
  refine ⟨ofMatrix (Matrix.of fun i j ↦ Classical.choose (hφ (B.toMatrix i j))), ?_⟩
  ext i j
  exact Classical.choose_spec (hφ (B.toMatrix i j))

omit [DecidableEq ι] in
/-- Cast equivalence `MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂` along `s₁ = s₂`. -/
@[expose] def castRingEquiv {s₁ s₂ : FormalMatrixMultipliers ι R} (h : s₁ = s₂) :
    MultiplierFormalMatrix s₁ ≃+* MultiplierFormalMatrix s₂ where
  toFun A := ofMatrix A.toMatrix
  invFun B := ofMatrix B.toMatrix
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' A B := by subst h; rfl
  map_add' _ _ := rfl

omit [DecidableEq ι] in
/-- Entrywise evaluation of `MultiplierFormalMatrix.castRingEquiv`. -/
@[simp, grind =]
theorem toMatrix_castRingEquiv {s₁ s₂ : FormalMatrixMultipliers ι R} (h : s₁ = s₂)
    (A : MultiplierFormalMatrix s₁) (i j : ι) :
    (castRingEquiv h A).toMatrix i j = A.toMatrix i j :=
  rfl

/-- The two-sided ideal of `MultiplierFormalMatrix s` consisting of matrices whose entries all lie
in a two-sided ideal `I` of `R`. -/
def entrywiseIdeal (s : FormalMatrixMultipliers ι R) (I : TwoSidedIdeal R) :
    TwoSidedIdeal (MultiplierFormalMatrix s) :=
  TwoSidedIdeal.mk' {A : MultiplierFormalMatrix s | ∀ i j, A.toMatrix i j ∈ I}
    (fun _ _ ↦ by simp)
    (fun hA hB i j ↦ I.add_mem (hA i j) (hB i j))
    (fun hA i j ↦ I.neg_mem (hA i j))
    (fun {B A} hA i j ↦ by
      rw [toMatrix_mul_apply]
      refine Finset.sum_induction _ (· ∈ I) (fun _ _ ha hb ↦ I.add_mem ha hb) I.zero_mem ?_
      intro k _
      exact I.mul_mem_left _ _ (I.mul_mem_left _ _ (hA k j)))
    (fun {A B} hA i j ↦ by
      rw [toMatrix_mul_apply]
      refine Finset.sum_induction _ (· ∈ I) (fun _ _ ha hb ↦ I.add_mem ha hb) I.zero_mem ?_
      intro k _
      exact I.mul_mem_left _ _ (I.mul_mem_right _ _ (hA i k)))

/-- Membership characterization for `MultiplierFormalMatrix.entrywiseIdeal`. -/
@[simp, grind =]
theorem mem_entrywiseIdeal (s : FormalMatrixMultipliers ι R) (I : TwoSidedIdeal R)
    (A : MultiplierFormalMatrix s) :
    A ∈ entrywiseIdeal s I ↔ ∀ i j, A.toMatrix i j ∈ I :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ A

/-- Kernel of the entrywise quotient homomorphism `MultiplierFormalMatrix.mapRingHom` along
`TwoSidedIdeal.Quotient.mkRingHom I` equals `MultiplierFormalMatrix.entrywiseIdeal s I`. -/
theorem ker_mapRingHom_quotientMk (s : FormalMatrixMultipliers ι R) (I : TwoSidedIdeal R)
    (hcent : ∀ i j k,
      TwoSidedIdeal.Quotient.mkRingHom I (s i j k) ∈ Subring.center (R ⧸ I)) :
    TwoSidedIdeal.ker (mapRingHom s (TwoSidedIdeal.Quotient.mkRingHom I) hcent) =
      entrywiseIdeal s I := by
  ext A
  rw [TwoSidedIdeal.mem_ker, mem_entrywiseIdeal]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hij := congrFun (congrFun (congrArg MultiplierFormalMatrix.toMatrix h) i) j
    simpa [TwoSidedIdeal.Quotient.eq_zero_iff_mem] using hij
  · ext i j
    simpa [TwoSidedIdeal.Quotient.eq_zero_iff_mem] using h i j

private lemma single_diag_mul_mul_single_diag (s : FormalMatrixMultipliers ι R) (i : ι)
    (a b : R) (X : MultiplierFormalMatrix s) :
    (single i i a : MultiplierFormalMatrix s) * X * single i i b =
      single i i (a * X.toMatrix i i * b) := by
  ext p q
  simp only [toMatrix_mul_apply, toMatrix_single, Matrix.single_apply]
  by_cases hp : p = i <;> by_cases hq : q = i
  · subst hp hq; simp
  · subst hp; simp [Ne.symm hq]
  · subst hq; simp [Ne.symm hp]
  · simp [Ne.symm hp, Ne.symm hq]

/-- For any multiplier family `s`, every formal matrix whose entries all lie in the prime radical
`(⊥ : TwoSidedIdeal R).primeRadical` belongs to
`(⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical`. -/
theorem entrywiseIdeal_primeRadical_le (s : FormalMatrixMultipliers ι R) :
    entrywiseIdeal s (⊥ : TwoSidedIdeal R).primeRadical ≤
      (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical := by
  intro A hA
  rw [TwoSidedIdeal.mem_primeRadical_iff]
  intro P hP _
  have hdiag : ∀ i : ι, ∀ r ∈ (⊥ : TwoSidedIdeal R).primeRadical,
      (single i i r : MultiplierFormalMatrix s) ∈ P := by
    intro i r hr
    let Q : TwoSidedIdeal R :=
      TwoSidedIdeal.mk' {x : R | (single i i x : MultiplierFormalMatrix s) ∈ P}
        (by simp [P.zero_mem])
        (fun ha hb ↦ by
          change (single i i (_ + _) : MultiplierFormalMatrix s) ∈ P
          rw [single_add]
          exact P.add_mem ha hb)
        (fun ha ↦ by
          change (single i i (-_) : MultiplierFormalMatrix s) ∈ P
          rw [← single_neg]
          exact P.neg_mem ha)
        (fun {c x} hx ↦ by
          change (single i i (c * x) : MultiplierFormalMatrix s) ∈ P
          have heq : (single i i (c * x) : MultiplierFormalMatrix s) =
            single i i c * single i i x := by
            simp [single_mul_single_same]
          rw [heq]
          exact P.mul_mem_left _ _ hx)
        (fun {x c} hx ↦ by
          change (single i i (x * c) : MultiplierFormalMatrix s) ∈ P
          have heq : (single i i (x * c) : MultiplierFormalMatrix s) =
            single i i x * single i i c := by
            simp [single_mul_single_same]
          rw [heq]
          exact P.mul_mem_right _ _ hx)
    have hmemQ : ∀ x, x ∈ Q ↔ (single i i x : MultiplierFormalMatrix s) ∈ P :=
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _
    have hPR : (⊥ : TwoSidedIdeal R).primeRadical ≤ Q := by
      by_cases htop : Q = ⊤
      · rw [htop]
        exact le_top
      · refine TwoSidedIdeal.primeRadical_le_of_isPrime ?_ bot_le
        rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
        refine ⟨htop, fun a b hab ↦ ?_⟩
        rw [hmemQ, hmemQ]
        refine hP.mem_or_mem_of_forall_mul_mul_mem fun X ↦ ?_
        rw [single_diag_mul_mul_single_diag]
        exact (hmemQ _).mp (hab (X.toMatrix i i))
    exact (hmemQ r).mp (hPR hr)
  rw [eq_sum_single A]
  refine Finset.sum_induction _ (· ∈ P) (fun _ _ ha hb ↦ P.add_mem ha hb) P.zero_mem ?_
  intro i _
  refine Finset.sum_induction _ (· ∈ P) (fun _ _ ha hb ↦ P.add_mem ha hb) P.zero_mem ?_
  intro j _
  have hij : (single i j (A.toMatrix i j) : MultiplierFormalMatrix s) =
      single i i (A.toMatrix i j) * single i j 1 := by
    simp [single_mul_single_same]
  rw [hij]
  exact P.mul_mem_right _ _ (hdiag i _ ((mem_entrywiseIdeal _ _ _).mp hA i j))

end HomAndEntrywise

section ZeroOnePrimeRadical

variable {ι R : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

/-- For a `(01)`-multiplier family `s`, the two-sided ideal of formal matrices vanishing on all
diagonal blocks (`s i j i = 1`). -/
def offBlockIdeal {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne) :
    TwoSidedIdeal (MultiplierFormalMatrix s) :=
  TwoSidedIdeal.mk' {A : MultiplierFormalMatrix s | ∀ i j, s i j i = 1 → A.toMatrix i j = 0}
    (fun _ _ _ ↦ rfl)
    (fun hA hB i j hij ↦ by simp [hA i j hij, hB i j hij])
    (fun hA i j hij ↦ by simp [hA i j hij])
    (fun {B A} hA i j hij ↦ by
      rw [toMatrix_mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases hs i k i with hik | hik
      · have h0 : s i k j = 0 := (hs.eq_principal_of_principal_eq_one_outer hij).trans hik
        rw [h0, zero_mul]
      · have hkj : s k j k = 1 :=
          hs.rel_equivalence.trans (hs.rel_equivalence.symm hik) hij
        rw [hA k j hkj, mul_zero, mul_zero])
    (fun {A B} hA i j hij ↦ by
      rw [toMatrix_mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases hs i k i with hik | hik
      · have h0 : s i k j = 0 := (hs.eq_principal_of_principal_eq_one_outer hij).trans hik
        rw [h0, zero_mul]
      · rw [hA i k hik, zero_mul, mul_zero])

/-- Membership characterization for `MultiplierFormalMatrix.offBlockIdeal`. -/
@[simp, grind =]
theorem mem_offBlockIdeal {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    (A : MultiplierFormalMatrix s) :
    A ∈ offBlockIdeal hs ↔ ∀ i j, s i j i = 1 → A.toMatrix i j = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ A

/-- Block-diagonal quotient homomorphism mapping `MultiplierFormalMatrix s` onto the product of
matrix rings indexed by blocks `Quotient S` whenever `S i j ↔ s i j i = 1`. -/
@[expose] def blockDiagHom {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    (S : Setoid ι) [DecidableEq (Quotient S)] (hS : ∀ i j, S i j ↔ s i j i = 1) :
    MultiplierFormalMatrix s →+*
      ∀ c : Quotient S,
        Matrix {i : ι // Quotient.mk S i = c} {i : ι // Quotient.mk S i = c} R where
  toFun A c := Matrix.of fun i j ↦ A.toMatrix i.1 j.1
  map_one' := by
    ext c i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply]
    · have hne : (i : ι) ≠ (j : ι) := fun h ↦ hij (Subtype.ext h)
      simp [Matrix.one_apply, hij, hne]
  map_zero' := by
    ext c i j
    rfl
  map_add' A B := by
    ext c i j
    rfl
  map_mul' A B := by
    ext c i j
    simp only [Pi.mul_apply, Matrix.mul_apply, Matrix.of_apply, toMatrix_mul_apply]
    have hij : s i.1 j.1 i.1 = 1 := (hS i.1 j.1).mp (Quotient.exact (i.2.trans j.2.symm))
    have hsum : (∑ k : ι, s i.1 k j.1 * (A.toMatrix i.1 k * B.toMatrix k j.1)) =
        ∑ k : ι,
          if Quotient.mk S k = c then A.toMatrix i.1 k * B.toMatrix k j.1 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hkc
      · have hik : s i.1 k i.1 = 1 := (hS i.1 k).mp (Quotient.exact (i.2.trans hkc.symm))
        rw [hs.eq_one_of_principal_eq_one_left hik j.1, one_mul]
      · have hik0 : s i.1 k i.1 = 0 :=
          (hs i.1 k i.1).resolve_right fun h1 ↦
            hkc (((Quotient.sound ((hS i.1 k).mpr h1)).symm).trans i.2)
        rw [(hs.eq_principal_of_principal_eq_one_outer hij).trans hik0, zero_mul]
    rw [hsum, ← Finset.sum_filter,
      ← Finset.sum_subtype (Finset.univ.filter fun k ↦ Quotient.mk S k = c)
        (fun x ↦ Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ x, h⟩⟩)
        (fun k ↦ A.toMatrix i.1 k * B.toMatrix k j.1)]

/-- Coordinate evaluation of `MultiplierFormalMatrix.blockDiagHom`. -/
@[simp, grind =]
theorem blockDiagHom_apply {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    (S : Setoid ι) [DecidableEq (Quotient S)] (hS : ∀ i j, S i j ↔ s i j i = 1)
    (A : MultiplierFormalMatrix s) (c : Quotient S) (i j : {x : ι // Quotient.mk S x = c}) :
    blockDiagHom hs S hS A c i j = A.toMatrix i.1 j.1 :=
  rfl

/-- `MultiplierFormalMatrix.blockDiagHom` is surjective onto the product of full block matrix
rings. -/
theorem blockDiagHom_surjective {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    (S : Setoid ι) [DecidableEq (Quotient S)] (hS : ∀ i j, S i j ↔ s i j i = 1) :
    Function.Surjective (blockDiagHom hs S hS) := by
  intro M
  let liftM : MultiplierFormalMatrix s :=
    ofMatrix (Matrix.of fun i j ↦
      if h : Quotient.mk S i = Quotient.mk S j then
        M (Quotient.mk S i) ⟨i, rfl⟩ ⟨j, h.symm⟩
      else 0)
  refine ⟨liftM, ?_⟩
  ext c i j
  have hc : Quotient.mk S i.1 = Quotient.mk S j.1 := i.2.trans j.2.symm
  simp only [blockDiagHom_apply, liftM, toMatrix_ofMatrix, Matrix.of_apply, dite_eq_left hc]
  cases i with | mk i hi =>
  cases j with | mk j hj =>
  subst hi
  rfl

/-- Kernel of `MultiplierFormalMatrix.blockDiagHom` equals
`MultiplierFormalMatrix.offBlockIdeal hs`. -/
theorem ker_blockDiagHom {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    (S : Setoid ι) [DecidableEq (Quotient S)] (hS : ∀ i j, S i j ↔ s i j i = 1) :
    TwoSidedIdeal.ker (blockDiagHom hs S hS) = offBlockIdeal hs := by
  ext A
  rw [TwoSidedIdeal.mem_ker, mem_offBlockIdeal]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrFun (congrArg (fun f ↦ f (Quotient.mk S i)) h) ⟨i, rfl⟩
    have h0 := congrFun hc ⟨j, (Quotient.sound ((hS i j).mpr hij)).symm⟩
    simpa using h0
  · ext c i j
    exact h i.1 j.1 ((hS i.1 j.1).mp (Quotient.exact (i.2.trans j.2.symm)))

/-- Quotient of `MultiplierFormalMatrix s` by `offBlockIdeal hs` is ring-isomorphic to the product
of full block matrix rings over `R`. -/
noncomputable def quotientOffBlockIdealEquiv {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) (S : Setoid ι) [DecidableEq (Quotient S)]
    (hS : ∀ i j, S i j ↔ s i j i = 1) :
    (MultiplierFormalMatrix s ⧸ offBlockIdeal hs) ≃+*
      ∀ c : Quotient S,
        Matrix {i : ι // Quotient.mk S i = c} {i : ι // Quotient.mk S i = c} R :=
  (TwoSidedIdeal.quotEquivOfEq (ker_blockDiagHom hs S hS).symm).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      (blockDiagHom hs S hS).toNonUnitalRingHom (blockDiagHom_surjective hs S hS))

/-- Evaluation of `MultiplierFormalMatrix.quotientOffBlockIdealEquiv` on quotient cosets. -/
@[simp, grind =]
theorem quotientOffBlockIdealEquiv_mk {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) (S : Setoid ι) [DecidableEq (Quotient S)]
    (hS : ∀ i j, S i j ↔ s i j i = 1)
    (A : MultiplierFormalMatrix s) (c : Quotient S) (i j : {x : ι // Quotient.mk S x = c}) :
    quotientOffBlockIdealEquiv hs S hS (TwoSidedIdeal.Quotient.mk _ A) c i j =
      A.toMatrix i.1 j.1 := by
  have h1 : TwoSidedIdeal.quotEquivOfEq (ker_blockDiagHom hs S hS).symm
      (TwoSidedIdeal.Quotient.mk _ A) =
      TwoSidedIdeal.Quotient.mk
        (TwoSidedIdeal.ker (blockDiagHom hs S hS).toNonUnitalRingHom) A :=
    TwoSidedIdeal.quotEquivOfEq_mk (ker_blockDiagHom hs S hS).symm A
  have h2 : TwoSidedIdeal.quotientKerEquivOfSurjective
      (blockDiagHom hs S hS).toNonUnitalRingHom (blockDiagHom_surjective hs S hS)
      (TwoSidedIdeal.Quotient.mk
        (TwoSidedIdeal.ker (blockDiagHom hs S hS).toNonUnitalRingHom) A) =
      (blockDiagHom hs S hS).toNonUnitalRingHom A :=
    TwoSidedIdeal.quotientKerEquivOfSurjective_mk
      (blockDiagHom hs S hS).toNonUnitalRingHom (blockDiagHom_surjective hs S hS) A
  have h3 : quotientOffBlockIdealEquiv hs S hS (TwoSidedIdeal.Quotient.mk _ A) =
      (blockDiagHom hs S hS).toNonUnitalRingHom A := by
    change (TwoSidedIdeal.quotientKerEquivOfSurjective
      (blockDiagHom hs S hS).toNonUnitalRingHom (blockDiagHom_surjective hs S hS))
      (TwoSidedIdeal.quotEquivOfEq (ker_blockDiagHom hs S hS).symm
        (TwoSidedIdeal.Quotient.mk _ A)) = _
    rw [h1, h2]
  exact congrFun (congrFun (congrFun h3 c) i) j

/-- Over a semiprime ring `R`, `offBlockIdeal hs` is a semiprime two-sided ideal. -/
theorem isSemiprime_offBlockIdeal {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    [IsSemiprimeRing R] : (offBlockIdeal hs).IsSemiprime := by
  classical
  rw [TwoSidedIdeal.isSemiprime_iff_isSemiprimeRing_quotient]
  let e := quotientOffBlockIdealEquiv hs hs.setoid fun _ _ ↦ Iff.rfl
  have hnonempty : ∀ c : Quotient hs.setoid, Nonempty {i : ι // Quotient.mk hs.setoid i = c} :=
    fun c ↦ let ⟨i, hi⟩ := Quotient.exists_rep c; ⟨⟨i, hi⟩⟩
  have hsemi : ∀ c : Quotient hs.setoid,
      IsSemiprimeRing (Matrix {i : ι // Quotient.mk hs.setoid i = c}
        {i : ι // Quotient.mk hs.setoid i = c} R) := fun c ↦
    matrix_isSemiprimeRing_iff.mpr inferInstance
  have hpi : IsSemiprimeRing (∀ c : Quotient hs.setoid,
      Matrix {i : ι // Quotient.mk hs.setoid i = c}
        {i : ι // Quotient.mk hs.setoid i = c} R) :=
    isSemiprimeRing_pi
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  apply e.injective
  rw [map_zero]
  refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp hpi) (e a) fun r ↦ ?_
  have hpre := congrArg e (ha (e.symm r))
  simpa only [map_mul, e.apply_symm_apply, map_zero] using hpre

private lemma zeroOne_pow_chain {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    [Nontrivial R] :
    ∀ k : ℕ, ∀ M ∈ (offBlockIdeal hs) ^ (k + 1), ∀ i j : ι, M.toMatrix i j ≠ 0 →
      ∃ c : Fin (k + 2) → Quotient hs.setoid,
        Function.Injective c ∧ c 0 = Quotient.mk hs.setoid i ∧
          c (Fin.last (k + 1)) = Quotient.mk hs.setoid j ∧
          ∀ a b d : Fin (k + 2), a ≤ b → b ≤ d → hs.blockCoeff (c a) (c b) (c d) = 1
  | 0, M, hM, i, j, hMij => by
    rw [pow_one, mem_offBlockIdeal] at hM
    have hij : Quotient.mk hs.setoid i ≠ Quotient.mk hs.setoid j :=
      fun heq ↦ hMij (hM i j (Quotient.exact heq))
    let c : Fin 2 → Quotient hs.setoid := fun t ↦ if t = 0 then Quotient.mk hs.setoid i
      else Quotient.mk hs.setoid j
    refine ⟨c, ?_, rfl, rfl, fun a b d hab hbd ↦ ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp only [c, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte] at hab ⊢
      · exact False.elim (hij hab)
      · exact False.elim (hij hab.symm)
    · have hcases : ∀ a b d : Fin 2, a ≤ b → b ≤ d → a = b ∨ b = d := by decide
      rcases hcases a b d hab hbd with rfl | rfl
      · obtain ⟨x, hx⟩ := Quotient.exists_rep (c a)
        obtain ⟨y, hy⟩ := Quotient.exists_rep (c d)
        rw [← hx, ← hy]
        exact s.self_left x y
      · exact hs.blockCoeff_self_right _ _
  | k + 1, M, hM, i, j, hMij => by
    rw [pow_succ] at hM
    revert i j hMij
    refine TwoSidedIdeal.mul_induction_on hM (fun X hX Y hY i j hXY ↦ ?_)
      (fun i j h0 ↦ False.elim (h0 rfl))
      (fun A B ihA ihB i j hAB ↦ ?_) (fun A ihA i j hA ↦ ?_)
    · rw [toMatrix_mul_apply] at hXY
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hXY
      have hs1 : s i m j = 1 := (hs i m j).resolve_left fun h0 ↦ hm (by rw [h0, zero_mul])
      have hXim : X.toMatrix i m ≠ 0 := fun h0 ↦ hm (by rw [h0, zero_mul, mul_zero])
      have hYmj : Y.toMatrix m j ≠ 0 := fun h0 ↦ hm (by rw [h0, mul_zero, mul_zero])
      have hmj : Quotient.mk hs.setoid m ≠ Quotient.mk hs.setoid j :=
        fun heq ↦ hYmj ((mem_offBlockIdeal hs Y).mp hY m j (Quotient.exact heq))
      obtain ⟨c, hcInj, hc0, hcLast, hcTrip⟩ := zeroOne_pow_chain hs k X hX i m hXim
      let c' : Fin (k + 3) → Quotient hs.setoid := Fin.snoc c (Quotient.mk hs.setoid j)
      have h_right : ∀ a : Fin (k + 2),
          hs.blockCoeff (c a) (Quotient.mk hs.setoid m) (Quotient.mk hs.setoid j) = 1 := by
        intro a
        by_cases ha0 : a = 0
        · rw [ha0, hc0]
          exact hs1
        · have h0a : (0 : Fin (k + 2)) ≤ a := Fin.zero_le a
          have hal : a ≤ Fin.last (k + 1) := Fin.le_last a
          have hiam : hs.blockCoeff (Quotient.mk hs.setoid i) (c a) (Quotient.mk hs.setoid m) =
              1 := by
            simpa [hc0, hcLast] using hcTrip 0 a (Fin.last (k + 1)) h0a hal
          have hassoc := hs.blockCoeff_assoc (Quotient.mk hs.setoid i) (c a)
            (Quotient.mk hs.setoid m) (Quotient.mk hs.setoid j)
          have himj : hs.blockCoeff (Quotient.mk hs.setoid i) (Quotient.mk hs.setoid m)
              (Quotient.mk hs.setoid j) = 1 := hs1
          rw [hiam, himj, one_mul] at hassoc
          exact (hs.blockCoeff_eq_zero_or_one (c a) (Quotient.mk hs.setoid m)
            (Quotient.mk hs.setoid j)).resolve_left fun h0 ↦ by
              rw [h0, mul_zero] at hassoc
              exact zero_ne_one hassoc.symm
      have hTrip : ∀ a b d : Fin (k + 3), a ≤ b → b ≤ d →
          hs.blockCoeff (c' a) (c' b) (c' d) = 1 := by
        intro a b d hab hbd
        revert hab hbd
        refine Fin.lastCases ?_ (fun d' ↦ ?_) d
        · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
          · intro _ _
            simp [c', hs.blockCoeff_self_right]
          · refine Fin.lastCases ?_ (fun a' ↦ ?_) a
            · intro hab _
              exact False.elim
                ((Fin.lt_last_iff_ne_last.mpr (Fin.castSucc_ne_last b')).not_ge hab)
            · intro hab _
              have h0 : a' ≤ b' := Fin.castSucc_le_castSucc_iff.mp hab
              have h1 := hcTrip a' b' (Fin.last (k + 1)) h0 (Fin.le_last b')
              rw [hcLast] at h1
              have hassoc := hs.blockCoeff_assoc (c a') (c b')
                (Quotient.mk hs.setoid m) (Quotient.mk hs.setoid j)
              rw [h1, h_right a', one_mul] at hassoc
              have hres := (hs.blockCoeff_eq_zero_or_one (c a') (c b')
                (Quotient.mk hs.setoid j)).resolve_left fun h0' ↦ by
                  rw [h0', zero_mul] at hassoc
                  exact zero_ne_one hassoc.symm
              simpa [c', Fin.snoc_castSucc, Fin.snoc_last] using hres
        · intro hab hbd
          have hb_lt : b ≤ d'.castSucc := hbd
          have ha_lt : a ≤ d'.castSucc := hab.trans hb_lt
          obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr
            (lt_of_le_of_lt hb_lt (Fin.castSucc_lt_last d')).ne
          obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr
            (lt_of_le_of_lt ha_lt (Fin.castSucc_lt_last d')).ne
          simpa [c', Fin.snoc_castSucc] using
            hcTrip a' b' d' (Fin.castSucc_le_castSucc_iff.mp hab)
              (Fin.castSucc_le_castSucc_iff.mp hbd)
      refine ⟨c', ?_, ?_, Fin.snoc_last _ _, hTrip⟩
      · intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hbeq ↦ ?_) b
          have h1 := h_right b'
          have hbe : c b' = Quotient.mk hs.setoid j := by
            simpa [c', Fin.snoc_last, Fin.snoc_castSucc] using hbeq.symm
          rw [hbe, hs.blockCoeff_self_outer hmj.symm] at h1
          exact False.elim (zero_ne_one h1)
        · refine Fin.lastCases (fun hbeq ↦ ?_) (fun b' hbeq ↦ ?_) b
          · have h1 := h_right a'
            have hae : c a' = Quotient.mk hs.setoid j := by
              simpa [c', Fin.snoc_last, Fin.snoc_castSucc] using hbeq
            rw [hae, hs.blockCoeff_self_outer hmj.symm] at h1
            exact False.elim (zero_ne_one h1)
          · have heq : c a' = c b' := by
              simpa [c', Fin.snoc_castSucc] using hbeq
            exact congrArg Fin.castSucc (hcInj heq)
      · change c' (Fin.castSucc (0 : Fin (k + 2))) = Quotient.mk hs.setoid i
        simp [c', hc0]
    · by_cases hA0 : A.toMatrix i j = 0
      · exact ihB i j fun hB0 ↦ hAB (by simp [hA0, hB0])
      · exact ihA i j hA0
    · exact ihA i j fun h0 ↦ hA (by simp [h0])

/-- The two-sided ideal `MultiplierFormalMatrix.offBlockIdeal hs` is nilpotent of index at most
`Fintype.card ι + 1`. -/
theorem offBlockIdeal_pow_card_add_one_eq_bot {s : FormalMatrixMultipliers ι R}
    (hs : s.IsZeroOne) : (offBlockIdeal hs) ^ (Fintype.card ι + 1) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro M hM
  rw [TwoSidedIdeal.mem_bot]
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · ext i j
    exact Subsingleton.elim _ _
  · ext i j
    by_contra hMij
    obtain ⟨c, hcInj, -⟩ := zeroOne_pow_chain hs (Fintype.card ι) M hM i j hMij
    have hcard1 : Fintype.card ι + 2 ≤ Fintype.card (Quotient hs.setoid) := by
      simpa using Fintype.card_le_of_injective c hcInj
    have hcard2 : Fintype.card (Quotient hs.setoid) ≤ Fintype.card ι :=
      Fintype.card_le_of_surjective (Quotient.mk hs.setoid) Quotient.mk_surjective
    omega

/-- For any `(01)`-multiplier family `s`, `offBlockIdeal hs` is contained in the prime radical
`(⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical`. -/
theorem offBlockIdeal_le_primeRadical {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne) :
    offBlockIdeal hs ≤ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical :=
  TwoSidedIdeal.le_primeRadical_of_pow_le (Nat.succ_ne_zero _)
    (offBlockIdeal_pow_card_add_one_eq_bot hs).le

/-- Over a semiprime ring `R`, the prime radical of a `(01)`-formal matrix ring coincides with
`MultiplierFormalMatrix.offBlockIdeal hs`. -/
theorem primeRadical_bot_eq_offBlockIdeal {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne)
    [IsSemiprimeRing R] :
    (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical = offBlockIdeal hs := by
  refine le_antisymm ?_ (offBlockIdeal_le_primeRadical hs)
  have hsemi := isSemiprime_offBlockIdeal hs
  rw [TwoSidedIdeal.isSemiprime_iff_primeRadical_eq_self] at hsemi
  exact (TwoSidedIdeal.primeRadical_mono bot_le).trans hsemi.le

end ZeroOnePrimeRadical

section PrimeRadicalDescent

variable {ι R : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma quotient_primeRadical_map_isZeroOne (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical) :
    (s.mapOfSurjective (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal R).primeRadical)
      (by
        rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
        exact TwoSidedIdeal.Quotient.mk_surjective _)).IsZeroOne := by
  intro i j k
  rcases hred i j k with h1 | hmem
  · right
    simp [h1]
  · left
    rw [FormalMatrixMultipliers.mapOfSurjective_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hmem

omit [Fintype ι] [DecidableEq ι] in
private lemma quotient_primeRadical_map_eq_one_iff [Nontrivial R]
    (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical) (i j k : ι) :
    s.mapOfSurjective (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal R).primeRadical)
      (by
        rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
        exact TwoSidedIdeal.Quotient.mk_surjective _) i j k = 1 ↔ s i j k = 1 := by
  have : Nontrivial (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
    TwoSidedIdeal.nontrivial_quotient_primeRadical_bot R
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases hred i j k with h1 | hmem
  · exact h1
  · have h0 : TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal R).primeRadical (s i j k) = 0 :=
      TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [FormalMatrixMultipliers.mapOfSurjective_apply, TwoSidedIdeal.Quotient.coe_mkRingHom,
      h0] at h
    exact False.elim (zero_ne_one h)

private noncomputable abbrev primeRadicalQuotientHom :
    R →+* (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
  TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal R).primeRadical

private lemma primeRadicalQuotientHom_surjective :
    Function.Surjective (primeRadicalQuotientHom (R := R)) := by
  rw [primeRadicalQuotientHom, TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact TwoSidedIdeal.Quotient.mk_surjective (⊥ : TwoSidedIdeal R).primeRadical

omit [Fintype ι] [DecidableEq ι] in
private lemma primeRadicalQuotientHom_mem_center (s : FormalMatrixMultipliers ι R) (i j k : ι) :
    primeRadicalQuotientHom (s i j k) ∈
      Subring.center (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
  Subring.mem_center_iff.mpr fun y ↦ by
    obtain ⟨x, rfl⟩ := primeRadicalQuotientHom_surjective (R := R) y
    rw [← map_mul, ← map_mul, s.mul_comm_right i j k x]

omit [Fintype ι] [DecidableEq ι] in
private noncomputable abbrev primeRadicalReducedMultipliers (s : FormalMatrixMultipliers ι R) :
    FormalMatrixMultipliers ι (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
  s.mapOfSurjective (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal R).primeRadical)
    primeRadicalQuotientHom_surjective

omit [Fintype ι] [DecidableEq ι] in
private lemma primeRadicalMap_isZeroOne (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical) :
    (s.map (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal R).primeRadical)
      (primeRadicalQuotientHom_mem_center s)).IsZeroOne :=
  quotient_primeRadical_map_isZeroOne s hred

private noncomputable def primeRadicalMapRingHom (s : FormalMatrixMultipliers ι R) :
    MultiplierFormalMatrix s →+*
      MultiplierFormalMatrix
        (s.map (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal R).primeRadical)
          (primeRadicalQuotientHom_mem_center s)) :=
  mapRingHom s (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal R).primeRadical)
    (primeRadicalQuotientHom_mem_center s)

private lemma primeRadicalMapRingHom_surjective (s : FormalMatrixMultipliers ι R) :
    Function.Surjective (primeRadicalMapRingHom s) :=
  mapRingHom_surjective s primeRadicalQuotientHom
    primeRadicalQuotientHom_surjective (primeRadicalQuotientHom_mem_center s)

private lemma primeRadical_bot_eq_comap_mapRingHom
    (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical) :
    (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical =
      TwoSidedIdeal.comap (primeRadicalMapRingHom s)
        (offBlockIdeal (primeRadicalMap_isZeroOne s hred)) := by
  have hker : TwoSidedIdeal.ker (primeRadicalMapRingHom s) ≤
      (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical := by
    rw [primeRadicalMapRingHom, ker_mapRingHom_quotientMk]
    exact entrywiseIdeal_primeRadical_le s
  have hpr := TwoSidedIdeal.primeRadical_bot_eq_comap_of_surjective
    (primeRadicalMapRingHom s) (primeRadicalMapRingHom_surjective s) hker
  have : IsSemiprimeRing (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) := inferInstance
  rw [hpr, primeRadical_bot_eq_offBlockIdeal (primeRadicalMap_isZeroOne s hred)]

/-- Elementwise characterization of `(⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical`
whenever `[Nontrivial R]` and every multiplier `s i j k` equals `1` or belongs to
`(⊥ : TwoSidedIdeal R).primeRadical`. -/
theorem mem_primeRadical_bot_iff_of_reduce [Nontrivial R] (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical)
    (A : MultiplierFormalMatrix s) :
    A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical ↔
      ∀ i j, s i j i = 1 → A.toMatrix i j ∈ (⊥ : TwoSidedIdeal R).primeRadical := by
  rw [primeRadical_bot_eq_comap_mapRingHom s hred, TwoSidedIdeal.mem_comap, mem_offBlockIdeal]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have hbar_eq : (s.map (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal R).primeRadical)
        (primeRadicalQuotientHom_mem_center s)) i j i = 1 :=
      (quotient_primeRadical_map_eq_one_iff s hred i j i).mpr hij
    have h0 := h i j hbar_eq
    rw [primeRadicalMapRingHom, toMatrix_mapRingHom,
      TwoSidedIdeal.Quotient.coe_mkRingHom,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem] at h0
    exact h0
  · have hij' : s i j i = 1 := (quotient_primeRadical_map_eq_one_iff s hred i j i).mp hij
    rw [primeRadicalMapRingHom, toMatrix_mapRingHom,
      TwoSidedIdeal.Quotient.coe_mkRingHom,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact h i j hij'

/-- Elementwise characterization of `(⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical`
for a `(01)`-multiplier family `s` over a nontrivial ring `R`. -/
theorem mem_primeRadical_bot_iff_of_isZeroOne [Nontrivial R]
    {s : FormalMatrixMultipliers ι R} (hs : s.IsZeroOne) (A : MultiplierFormalMatrix s) :
    A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical ↔
      ∀ i j, s i j i = 1 → A.toMatrix i j ∈ (⊥ : TwoSidedIdeal R).primeRadical :=
  mem_primeRadical_bot_iff_of_reduce s
    (fun i j k ↦ (hs i j k).elim (fun h0 ↦ Or.inr (h0 ▸ TwoSidedIdeal.zero_mem _)) Or.inl) A

/-- Elementwise characterization of `(⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical`
for an `(s1)`-multiplier family `s` with central parameter
`c ∈ (⊥ : TwoSidedIdeal R).primeRadical`. -/
theorem mem_primeRadical_bot_iff_of_isSOne {c : R}
    {s : FormalMatrixMultipliers ι R} (hs : s.IsSOne c)
    (hc : c ∈ (⊥ : TwoSidedIdeal R).primeRadical) (A : MultiplierFormalMatrix s) :
    A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical ↔
      ∀ i j, s i j i = 1 → A.toMatrix i j ∈ (⊥ : TwoSidedIdeal R).primeRadical :=
  @mem_primeRadical_bot_iff_of_reduce _ _ _ _ _ hs.nontrivial s
    (fun i j k ↦ (hs.2.2.2 i j k).elim Or.inl (fun hcs ↦ Or.inr (hcs ▸ hc))) A

private noncomputable def primeRadicalPiHom [Nontrivial R]
    (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical)
    (S : Setoid ι) [DecidableEq (Quotient S)] (hS : ∀ i j, S i j ↔ s i j i = 1) :
    MultiplierFormalMatrix s →+*
      ∀ c : Quotient S,
        Matrix {i : ι // Quotient.mk S i = c} {i : ι // Quotient.mk S i = c}
          (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
  (blockDiagHom (primeRadicalMap_isZeroOne s hred) S fun i j ↦
    (hS i j).trans (quotient_primeRadical_map_eq_one_iff s hred i j i).symm).comp
      (primeRadicalMapRingHom s)

private lemma primeRadicalPiHom_surjective [Nontrivial R]
    (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical)
    (S : Setoid ι) [DecidableEq (Quotient S)] (hS : ∀ i j, S i j ↔ s i j i = 1) :
    Function.Surjective (primeRadicalPiHom s hred S hS) :=
  (blockDiagHom_surjective (primeRadicalMap_isZeroOne s hred) S fun i j ↦
    (hS i j).trans (quotient_primeRadical_map_eq_one_iff s hred i j i).symm).comp
      (primeRadicalMapRingHom_surjective s)

private lemma ker_primeRadicalPiHom [Nontrivial R]
    (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical)
    (S : Setoid ι) [DecidableEq (Quotient S)] (hS : ∀ i j, S i j ↔ s i j i = 1) :
    TwoSidedIdeal.ker (primeRadicalPiHom s hred S hS) =
      (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical := by
  let hsbar := primeRadicalMap_isZeroOne s hred
  let hSbar : ∀ i j, S i j ↔
      (s.map (TwoSidedIdeal.Quotient.mkRingHom (⊥ : TwoSidedIdeal R).primeRadical)
        (primeRadicalQuotientHom_mem_center s)) i j i = 1 := fun i j ↦
    (hS i j).trans (quotient_primeRadical_map_eq_one_iff s hred i j i).symm
  ext A
  rw [TwoSidedIdeal.mem_ker]
  change blockDiagHom hsbar S hSbar (primeRadicalMapRingHom s A) = 0 ↔
    A ∈ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical
  rw [← TwoSidedIdeal.mem_ker, ker_blockDiagHom hsbar S hSbar,
    primeRadical_bot_eq_comap_mapRingHom s hred, TwoSidedIdeal.mem_comap]

/-- Canonical ring isomorphism from `MultiplierFormalMatrix s ⧸ P(MultiplierFormalMatrix s)` to the
direct product of diagonal block matrix rings over `R ⧸ P(R)`, whenever every multiplier is `1` or
in `P(R)`. -/
noncomputable def quotientPrimeRadicalEquivPiMatrixOfSetoid [Nontrivial R]
    (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical)
    (S : Setoid ι) [DecidableEq (Quotient S)] (hS : ∀ i j, S i j ↔ s i j i = 1) :
    (MultiplierFormalMatrix s ⧸ (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical) ≃+*
      ∀ c : Quotient S,
        Matrix {i : ι // Quotient.mk S i = c} {i : ι // Quotient.mk S i = c}
          (R ⧸ (⊥ : TwoSidedIdeal R).primeRadical) :=
  (TwoSidedIdeal.quotEquivOfEq (ker_primeRadicalPiHom s hred S hS).symm).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      (primeRadicalPiHom s hred S hS).toNonUnitalRingHom
      (primeRadicalPiHom_surjective s hred S hS))

/-- Evaluation of `MultiplierFormalMatrix.quotientPrimeRadicalEquivPiMatrixOfSetoid` on quotient
cosets. -/
@[simp, grind =]
theorem quotientPrimeRadicalEquivPiMatrixOfSetoid_mk [Nontrivial R]
    (s : FormalMatrixMultipliers ι R)
    (hred : ∀ i j k, s i j k = 1 ∨ s i j k ∈ (⊥ : TwoSidedIdeal R).primeRadical)
    (S : Setoid ι) [DecidableEq (Quotient S)] (hS : ∀ i j, S i j ↔ s i j i = 1)
    (A : MultiplierFormalMatrix s) (c : Quotient S) (i j : {x : ι // Quotient.mk S x = c}) :
    quotientPrimeRadicalEquivPiMatrixOfSetoid s hred S hS
        (TwoSidedIdeal.Quotient.mk
          (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical A) c i j =
      TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal R).primeRadical (A.toMatrix i.1 j.1) := by
  have h1 : TwoSidedIdeal.quotEquivOfEq (ker_primeRadicalPiHom s hred S hS).symm
      (TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical A) =
      TwoSidedIdeal.Quotient.mk
        (TwoSidedIdeal.ker (primeRadicalPiHom s hred S hS).toNonUnitalRingHom) A :=
    TwoSidedIdeal.quotEquivOfEq_mk (ker_primeRadicalPiHom s hred S hS).symm A
  have h2 : TwoSidedIdeal.quotientKerEquivOfSurjective
      (primeRadicalPiHom s hred S hS).toNonUnitalRingHom
      (primeRadicalPiHom_surjective s hred S hS)
      (TwoSidedIdeal.Quotient.mk
        (TwoSidedIdeal.ker (primeRadicalPiHom s hred S hS).toNonUnitalRingHom) A) =
      (primeRadicalPiHom s hred S hS).toNonUnitalRingHom A :=
    TwoSidedIdeal.quotientKerEquivOfSurjective_mk
      (primeRadicalPiHom s hred S hS).toNonUnitalRingHom
      (primeRadicalPiHom_surjective s hred S hS) A
  have h3 : quotientPrimeRadicalEquivPiMatrixOfSetoid s hred S hS
      (TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical A) =
      (primeRadicalPiHom s hred S hS).toNonUnitalRingHom A := by
    change (TwoSidedIdeal.quotientKerEquivOfSurjective
      (primeRadicalPiHom s hred S hS).toNonUnitalRingHom
      (primeRadicalPiHom_surjective s hred S hS))
      (TwoSidedIdeal.quotEquivOfEq (ker_primeRadicalPiHom s hred S hS).symm
        (TwoSidedIdeal.Quotient.mk (⊥ : TwoSidedIdeal (MultiplierFormalMatrix s)).primeRadical A)) =
          _
    rw [h1, h2]
  have h4 := congrFun (congrFun (congrFun h3 c) i) j
  simp only [primeRadicalPiHom, blockDiagHom, primeRadicalMapRingHom, mapRingHom,
    RingHom.toNonUnitalRingHom, TwoSidedIdeal.Quotient.coe_mkRingHom] at h4
  exact h4

end PrimeRadicalDescent

end MultiplierFormalMatrix

end Ring

end PaperLib
