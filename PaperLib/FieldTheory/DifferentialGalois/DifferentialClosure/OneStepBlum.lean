module

public import PaperLib.FieldTheory.DifferentialGalois.DifferentialClosure.Algebraic

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# One-Step Generic Blum Differential Field Extension

This module establishes the foundational one-step differential field extension for Kolchin's
existence theorem in characteristic zero:

1. **Generic Blum derivation** (`PaperLib.Derivation.genericBlumBaseDerivation`): given a
   differential field `(K, D)` and an irreducible differential polynomial `P` of order `n` over `K`
   with separant `S = ∂P/∂y_n` and nonzero differential polynomial `Q` of strictly lower order in
   `y_n`, endows the localization `K{y}_{S * Q}` with the unique derivation shifting `y_k ↦ y_{k+1}`
   for `k < n` and `y_n ↦ -(R_P / S)` so that `D(P) = 0`.
2. **One-step generic Blum extension** (`PaperLib.Derivation.exists_oneStep_blum_extension`):
   quotienting `K{y}_{S * Q}` by the differential ideal `(P)` and a maximal differential ideal and
   passing to the fraction field produces a differential field extension `(L, D_L)` in the same
   universe admitting a root `a : L` with `evalDiffPoly D_L P a = 0` and
   `evalDiffPoly D_L Q a ≠ 0`, and introducing no new constants whenever `D.constantSubfield` is
   algebraically closed.
3. **Pushing Blum pairs across extensions** (`PaperLib.Derivation.exists_blumPair_of_extension`):
   given an irreducible Blum pair `(P, Q)` over `K` and an extension `K →+* K₀` in characteristic
   zero, extracts a squarefree irreducible factor `F` of the base-changed polynomial `P₀` together
   with a coprime remainder `Q_F` satisfying `L_F ^ k * Q₀ = A_F * F + Q_F` and `ord_{y_n}(Q_F) <
   ord_{y_n}(F)`.

## Main declarations

- `PaperLib.Derivation.exists_oneStep_blum_extension`: one-step generic Blum differential field
  extension.
- `PaperLib.Derivation.exists_blumPair_of_extension`: reduction of a Blum pair `(P, Q)` over a
  field extension in characteristic zero.
-/

public section

universe u

open scoped Polynomial nonZeroDivisors

namespace PaperLib.Derivation

open _root_.Derivation

/-! ### One-step generic Blum differential field extension -/

section OneStepBlum

private noncomputable def genericBlumBaseDerivation {R K B : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K)
    [CommRing B] [Algebra R B] [Algebra (MvPolynomial (Fin (n + 1)) K) B]
    [IsScalarTower R (MvPolynomial (Fin (n + 1)) K) B] (sInv : B) :
    Derivation R (MvPolynomial (Fin (n + 1)) K) B :=
  let B₀ := MvPolynomial (Fin (n + 1)) K
  let R_P : B₀ := MvPolynomial.coeffDerivation (Fin (n + 1)) D P +
    ∑ j : Fin n,
      MvPolynomial.pderiv j.castSucc P * MvPolynomial.X ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
  let v : Fin (n + 1) → B := fun i ↦
    if h : i.1 < n then algebraMap B₀ B (MvPolynomial.X ⟨i.1 + 1, Nat.succ_lt_succ h⟩)
    else -(algebraMap B₀ B R_P) * sInv
  (Algebra.linearMap B₀ B).compDer (MvPolynomial.coeffDerivation (Fin (n + 1)) D) +
    ∑ i : Fin (n + 1), (v i • Algebra.linearMap B₀ B).compDer
      ((MvPolynomial.pderiv i).restrictScalars R)

private lemma genericBlumBaseDerivation_C {R K B : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K)
    [CommRing B] [Algebra R B] [Algebra (MvPolynomial (Fin (n + 1)) K) B]
    [IsScalarTower R (MvPolynomial (Fin (n + 1)) K) B] (sInv : B) (c : K) :
    genericBlumBaseDerivation D P sInv (MvPolynomial.C c) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) B (MvPolynomial.C (D c)) := by
  simp [genericBlumBaseDerivation, MvPolynomial.coeffDerivation_C]

private lemma derivation_sum_apply {R A M ι : Type*} [CommRing R] [CommRing A]
    [AddCommMonoid M] [Algebra R A] [Module A M] [Module R M]
    (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, FunLike.coe_add, Pi.add_apply]
    exact congrArg (f i a + ·) ih

private lemma genericBlumBaseDerivation_apply {R K B : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K)
    [CommRing B] [Algebra R B] [Algebra (MvPolynomial (Fin (n + 1)) K) B]
    [IsScalarTower R (MvPolynomial (Fin (n + 1)) K) B] (sInv : B)
    (F : MvPolynomial (Fin (n + 1)) K) :
    genericBlumBaseDerivation D P sInv F =
      algebraMap (MvPolynomial (Fin (n + 1)) K) B (MvPolynomial.coeffDerivation (Fin (n + 1)) D F) +
        ∑ i : Fin (n + 1),
          (if h : i.1 < n then
              algebraMap (MvPolynomial (Fin (n + 1)) K) B
                (MvPolynomial.X ⟨i.1 + 1, Nat.succ_lt_succ h⟩)
            else
              -(algebraMap (MvPolynomial (Fin (n + 1)) K) B
                (MvPolynomial.coeffDerivation (Fin (n + 1)) D P +
                  ∑ m : Fin n, MvPolynomial.pderiv m.castSucc P *
                    MvPolynomial.X ⟨m.1 + 1, Nat.succ_lt_succ m.isLt⟩)) * sInv) *
            algebraMap (MvPolynomial (Fin (n + 1)) K) B (MvPolynomial.pderiv i F) := by
  dsimp only [genericBlumBaseDerivation]
  rw [FunLike.coe_add, Pi.add_apply, derivation_sum_apply]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ smul_eq_mul _ _)

private lemma genericBlumBaseDerivation_X {R K B : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K)
    [CommRing B] [Algebra R B] [Algebra (MvPolynomial (Fin (n + 1)) K) B]
    [IsScalarTower R (MvPolynomial (Fin (n + 1)) K) B] (sInv : B) (j : Fin (n + 1)) :
    genericBlumBaseDerivation D P sInv (MvPolynomial.X j) =
      if h : j.1 < n then
        algebraMap (MvPolynomial (Fin (n + 1)) K) B (MvPolynomial.X ⟨j.1 + 1, Nat.succ_lt_succ h⟩)
      else
        -(algebraMap (MvPolynomial (Fin (n + 1)) K) B
          (MvPolynomial.coeffDerivation (Fin (n + 1)) D P +
            ∑ m : Fin n, MvPolynomial.pderiv m.castSucc P *
              MvPolynomial.X ⟨m.1 + 1, Nat.succ_lt_succ m.isLt⟩)) * sInv := by
  classical
  let B₀ := MvPolynomial (Fin (n + 1)) K
  let R_P : B₀ := MvPolynomial.coeffDerivation (Fin (n + 1)) D P +
    ∑ m : Fin n,
      MvPolynomial.pderiv m.castSucc P * MvPolynomial.X ⟨m.1 + 1, Nat.succ_lt_succ m.isLt⟩
  let v : Fin (n + 1) → B := fun i ↦
    if h : i.1 < n then algebraMap B₀ B (MvPolynomial.X ⟨i.1 + 1, Nat.succ_lt_succ h⟩)
    else -(algebraMap B₀ B R_P) * sInv
  rw [genericBlumBaseDerivation_apply, MvPolynomial.coeffDerivation_X, map_zero, zero_add]
  have hterm : ∀ i : Fin (n + 1),
      v i * algebraMap B₀ B (MvPolynomial.pderiv i (MvPolynomial.X j)) =
        if i = j then v i else 0 := fun i ↦ by
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hij : j = i
    · subst hij
      simp
    · have hij' : i ≠ j := fun h ↦ hij h.symm
      simp [hij, hij']
  have hsum : (∑ i : Fin (n + 1), if i = j then v i else 0) = v j := by simp
  exact (Finset.sum_congr rfl fun i _ ↦ hterm i).trans hsum

private lemma genericBlumBaseDerivation_self {R K B : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K)
    [CommRing B] [Algebra R B] [Algebra (MvPolynomial (Fin (n + 1)) K) B]
    [IsScalarTower R (MvPolynomial (Fin (n + 1)) K) B] {sInv : B}
    (hsInv : algebraMap (MvPolynomial (Fin (n + 1)) K) B
      (MvPolynomial.pderiv (Fin.last n) P) * sInv = 1) :
    genericBlumBaseDerivation D P sInv P = 0 := by
  let B₀ := MvPolynomial (Fin (n + 1)) K
  let R_P : B₀ := MvPolynomial.coeffDerivation (Fin (n + 1)) D P +
    ∑ j : Fin n,
      MvPolynomial.pderiv j.castSucc P * MvPolynomial.X ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
  let v : Fin (n + 1) → B := fun i ↦
    if h : i.1 < n then algebraMap B₀ B (MvPolynomial.X ⟨i.1 + 1, Nat.succ_lt_succ h⟩)
    else -(algebraMap B₀ B R_P) * sInv
  rw [genericBlumBaseDerivation_apply]
  change algebraMap B₀ B (MvPolynomial.coeffDerivation (Fin (n + 1)) D P) +
    ∑ i : Fin (n + 1), v i * algebraMap B₀ B (MvPolynomial.pderiv i P) = 0
  rw [Fin.sum_univ_castSucc]
  have hlow : ∑ j : Fin n, v j.castSucc * algebraMap B₀ B (MvPolynomial.pderiv j.castSucc P) =
      ∑ j : Fin n, algebraMap B₀ B
        (MvPolynomial.pderiv j.castSucc P * MvPolynomial.X ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : v j.castSucc =
        algebraMap B₀ B (MvPolynomial.X ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩) := by
      change (if h : j.castSucc.1 < n then
          algebraMap B₀ B (MvPolynomial.X ⟨j.1 + 1, Nat.succ_lt_succ h⟩)
        else -(algebraMap B₀ B R_P) * sInv) = _
      split_ifs with h
      · rfl
      · exact absurd j.isLt h
    rw [hj, map_mul, mul_comm]
  have hlast : v (Fin.last n) = -(algebraMap B₀ B R_P) * sInv := by
    change (if h : (Fin.last n).1 < n then
        algebraMap B₀ B (MvPolynomial.X ⟨n + 1, Nat.succ_lt_succ h⟩)
      else -(algebraMap B₀ B R_P) * sInv) = _
    split_ifs with h
    · exact absurd h (Nat.lt_irrefl n)
    · rfl
  rw [hlow, hlast, ← map_sum, ← add_assoc, ← map_add]
  change algebraMap B₀ B R_P + (-(algebraMap B₀ B R_P) * sInv) *
    algebraMap B₀ B (MvPolynomial.pderiv (Fin.last n) P) = 0
  calc algebraMap B₀ B R_P + (-(algebraMap B₀ B R_P) * sInv) *
        algebraMap B₀ B (MvPolynomial.pderiv (Fin.last n) P)
      = algebraMap B₀ B R_P - algebraMap B₀ B R_P *
          (algebraMap B₀ B (MvPolynomial.pderiv (Fin.last n) P) * sInv) := by ring
    _ = algebraMap B₀ B R_P - algebraMap B₀ B R_P * 1 := by rw [hsInv]
    _ = 0 := by ring

private lemma not_dvd_of_natDegree_lt {K : Type*} [Field K] {n : ℕ}
    {P Q : MvPolynomial (Fin (n + 1)) K} (hQ : Q ≠ 0)
    (hdegQ : (MvPolynomial.finSuccEquiv' K (Fin.last n) Q).natDegree <
      (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree) :
    ¬ (P ∣ Q) := by
  rintro ⟨G, rfl⟩
  let e := MvPolynomial.finSuccEquiv' K (Fin.last n)
  have hP0 : P ≠ 0 := fun h0 ↦ hQ (by rw [h0, zero_mul])
  have hG0 : G ≠ 0 := fun h0 ↦ hQ (by rw [h0, mul_zero])
  have hdeg_eq : (e (P * G)).natDegree = (e P).natDegree + (e G).natDegree :=
    (congrArg Polynomial.natDegree (map_mul (f := e) P G)).trans
      (Polynomial.natDegree_mul ((map_ne_zero_iff e e.injective).mpr hP0)
        ((map_ne_zero_iff e e.injective).mpr hG0))
  have hdegQ' : (e (P * G)).natDegree < (e P).natDegree := hdegQ
  omega

private noncomputable def BlumBaseRing {K : Type u} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin (n + 1)) K) : Type u :=
  Localization.Away (MvPolynomial.pderiv (Fin.last n) P * Q)

private noncomputable instance {K : Type u} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin (n + 1)) K) :
    CommRing (BlumBaseRing P Q) :=
  inferInstanceAs (CommRing (Localization.Away _))

private noncomputable instance {K : Type u} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin (n + 1)) K) :
    Algebra (MvPolynomial (Fin (n + 1)) K) (BlumBaseRing P Q) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin (n + 1)) K) (Localization.Away _))

private noncomputable instance {K : Type u} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin (n + 1)) K) :
    Algebra K (BlumBaseRing P Q) :=
  Algebra.compHom (BlumBaseRing P Q) (algebraMap K (MvPolynomial (Fin (n + 1)) K))

private instance {K : Type u} [Field K] {n : ℕ} (P Q : MvPolynomial (Fin (n + 1)) K) :
    IsScalarTower K (MvPolynomial (Fin (n + 1)) K) (BlumBaseRing P Q) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private noncomputable instance {R : Type*} {K : Type u} [CommRing R] [Field K] [Algebra R K]
    {n : ℕ} (P Q : MvPolynomial (Fin (n + 1)) K) :
    Algebra R (BlumBaseRing P Q) :=
  Algebra.compHom (BlumBaseRing P Q) (algebraMap R (MvPolynomial (Fin (n + 1)) K))

private instance {R : Type*} {K : Type u} [CommRing R] [Field K] [Algebra R K]
    {n : ℕ} (P Q : MvPolynomial (Fin (n + 1)) K) :
    IsScalarTower R (MvPolynomial (Fin (n + 1)) K) (BlumBaseRing P Q) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private instance {R : Type*} {K : Type u} [CommRing R] [Field K] [Algebra R K]
    {n : ℕ} (P Q : MvPolynomial (Fin (n + 1)) K) :
    IsScalarTower R K (BlumBaseRing P Q) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap (MvPolynomial (Fin (n + 1)) K) (BlumBaseRing P Q)
        (algebraMap R (MvPolynomial (Fin (n + 1)) K) r) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) (BlumBaseRing P Q)
        (algebraMap K (MvPolynomial (Fin (n + 1)) K) (algebraMap R K r))
    rw [IsScalarTower.algebraMap_apply R K (MvPolynomial (Fin (n + 1)) K) r]

private lemma blumBaseRing_isLocalization {K : Type u} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin (n + 1)) K) :
    IsLocalization.Away (MvPolynomial.pderiv (Fin.last n) P * Q) (BlumBaseRing P Q) :=
  @Localization.isLocalization _ _ (Submonoid.powers _)

private lemma blumBaseRing_finiteType {K : Type u} [Field K] {n : ℕ}
    (P Q : MvPolynomial (Fin (n + 1)) K) :
    Algebra.FiniteType K (BlumBaseRing P Q) := by
  classical
  let B₀ := MvPolynomial (Fin (n + 1)) K
  let x := MvPolynomial.pderiv (Fin.last n) P * Q
  let B := BlumBaseRing P Q
  let _ : IsLocalization.Away x B := blumBaseRing_isLocalization P Q
  let gens : Finset B :=
    insert (IsLocalization.Away.invSelf x)
      (Finset.univ.image fun i : Fin (n + 1) ↦ algebraMap B₀ B (MvPolynomial.X i))
  refine ⟨⟨gens, eq_top_iff.mpr fun b _ ↦ ?_⟩⟩
  have hX : ∀ i : Fin (n + 1),
      algebraMap B₀ B (MvPolynomial.X i) ∈ Algebra.adjoin K (gens : Set B) :=
    fun i ↦ Algebra.subset_adjoin
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hadj : ∀ p : B₀, algebraMap B₀ B p ∈ Algebra.adjoin K (gens : Set B) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hC : algebraMap B₀ B (MvPolynomial.C c) = algebraMap K B c := rfl
      rw [hC]
      exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (hX i)
  obtain ⟨⟨z, ⟨m, k, rfl⟩⟩, hbz⟩ := IsLocalization.surj (Submonoid.powers x) b
  have hinv : algebraMap B₀ B x * IsLocalization.Away.invSelf x = 1 :=
    IsLocalization.Away.mul_invSelf x
  have hpow : (algebraMap B₀ B x * IsLocalization.Away.invSelf x) ^ k = 1 := by
    rw [hinv, one_pow]
  rw [mul_pow, ← map_pow] at hpow
  have hbz' : b * algebraMap B₀ B (x ^ k) = algebraMap B₀ B z := hbz
  have hb_eq : b = algebraMap B₀ B z * IsLocalization.Away.invSelf x ^ k := by
    calc b = b * (algebraMap B₀ B (x ^ k) * IsLocalization.Away.invSelf x ^ k) := by
          rw [hpow, mul_one]
      _ = (b * algebraMap B₀ B (x ^ k)) * IsLocalization.Away.invSelf x ^ k := by rw [mul_assoc]
      _ = algebraMap B₀ B z * IsLocalization.Away.invSelf x ^ k := by rw [hbz']
  rw [hb_eq]
  exact Subalgebra.mul_mem _ (hadj z)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Finset.mem_insert_self _ _)) k)

/-- **One-step generic Blum differential field extension**: given a characteristic-zero differential
field `(K, D)` and an irreducible Blum pair `(P, Q)` of order `n` over `K`, there exists a
differential field extension `(L, D_L)` in the same universe admitting a root `a : L` with
`evalDiffPoly D_L P a = 0` and `evalDiffPoly D_L Q a ≠ 0`, and introducing no new constants whenever
`D.constantSubfield` is algebraically closed. -/
theorem exists_oneStep_blum_extension {R : Type*} {K : Type u} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] (D : Derivation R K K) (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) K)
    (hP : Irreducible P) (hdegP : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree)
    (hQ : Q ≠ 0)
    (hdegQ : (MvPolynomial.finSuccEquiv' K (Fin.last n) Q).natDegree <
      (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree) :
    ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (_ : Algebra R L) (_ : Algebra K L)
      (_ : IsScalarTower R K L) (D_L : Derivation R L L),
      (∀ x : K, D_L (algebraMap K L x) = algebraMap K L (D x)) ∧
      (IsAlgClosed D.constantSubfield → HasNoNewConstants D D_L) ∧
      ∃ a : L,
        evalDiffPoly D_L (MvPolynomial.map (algebraMap K L) P) a = 0 ∧
        evalDiffPoly D_L (MvPolynomial.map (algebraMap K L) Q) a ≠ 0 := by
  let B₀ := MvPolynomial (Fin (n + 1)) K
  have : Algebra ℚ B₀ := Algebra.compHom B₀ (algebraMap ℚ K)
  let S : B₀ := MvPolynomial.pderiv (Fin.last n) P
  have hS0 : S ≠ 0 := pderiv_last_ne_zero hdegP
  have hSQ0 : S * Q ≠ 0 := mul_ne_zero hS0 hQ
  have hPdvdSQ : ¬ (P ∣ S * Q) := fun h ↦
    (hP.prime.dvd_or_dvd h).elim (not_dvd_pderiv_last hdegP) (not_dvd_of_natDegree_lt hQ hdegQ)
  let B := BlumBaseRing P Q
  let _ : IsLocalization.Away (S * Q) B := blumBaseRing_isLocalization P Q
  let sInv : B := IsLocalization.Away.invSelf (S * Q) * algebraMap B₀ B Q
  have hsInv : algebraMap B₀ B S * sInv = 1 := by
    calc algebraMap B₀ B S * (IsLocalization.Away.invSelf (S * Q) * algebraMap B₀ B Q)
        = (algebraMap B₀ B S * algebraMap B₀ B Q) * IsLocalization.Away.invSelf (S * Q) := by ring
      _ = algebraMap B₀ B (S * Q) * IsLocalization.Away.invSelf (S * Q) := by rw [← map_mul]
      _ = 1 := IsLocalization.Away.mul_invSelf (S * Q)
  let D_B₀ : Derivation R B₀ B := genericBlumBaseDerivation D P sInv
  let D_B : Derivation R B B := D_B₀.extendOfIsLocalization (Submonoid.powers (S * Q))
  have hDB_alg : ∀ p : B₀, D_B (algebraMap B₀ B p) = D_B₀ p := fun p ↦ by
    simp [D_B]
  have hDBP : D_B (algebraMap B₀ B P) = 0 :=
    (hDB_alg P).trans (genericBlumBaseDerivation_self D P hsInv)
  have hDB_K : ∀ x : K, D_B (algebraMap K B x) = algebraMap K B (D x) := fun x ↦ by
    change D_B (algebraMap B₀ B (MvPolynomial.C x)) = algebraMap B₀ B (MvPolynomial.C (D x))
    rw [hDB_alg, genericBlumBaseDerivation_C]
  let I_P : Ideal B := Ideal.span {algebraMap B₀ B P}
  have hIP_diff : I_P.IsDifferential D_B :=
    Ideal.isDifferential_span_singleton_of_apply_eq_zero hDBP
  have hIP_ne_top : I_P ≠ ⊤ := by
    intro htop
    have h1 : (1 : B) ∈ Ideal.span {algebraMap B₀ B P} := (Ideal.eq_top_iff_one I_P).mp htop
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨⟨z, ⟨m, k, rfl⟩⟩, hbz⟩ := IsLocalization.surj (Submonoid.powers (S * Q)) b
    have hmul : algebraMap B₀ B (P * z) = algebraMap B₀ B ((S * Q) ^ k) := by
      calc algebraMap B₀ B (P * z) = algebraMap B₀ B P * (b * algebraMap B₀ B ((S * Q) ^ k)) := by
            rw [map_mul, hbz]
        _ = (algebraMap B₀ B P * b) * algebraMap B₀ B ((S * Q) ^ k) := by ring
        _ = 1 * algebraMap B₀ B ((S * Q) ^ k) := by rw [hb]
        _ = algebraMap B₀ B ((S * Q) ^ k) := one_mul _
    obtain ⟨⟨c, m₀, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (S * Q)) B).mp hmul
    have hc0 : (S * Q) ^ m₀ ≠ 0 := pow_ne_zero m₀ hSQ0
    have hPz : P * z = (S * Q) ^ k := mul_left_cancel₀ hc0 hc
    exact hPdvdSQ (hP.prime.dvd_of_dvd_pow ⟨z, hPz.symm⟩)
  let A := B ⧸ I_P
  let D_A : Derivation R A A := D_B.quotient I_P hIP_diff
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hIP_ne_top
  obtain ⟨m, hm⟩ := Ideal.exists_isMaximalDifferential D_A
  let R_alg := A ⧸ m
  let D_R : Derivation R R_alg R_alg := D_A.quotient m hm.isDifferential
  have hsimp : D_R.IsSimpleDifferentialRing :=
    (Ideal.Quotient.isSimpleDifferentialRing_quotient_iff hm.isDifferential).mpr hm
  have : IsDomain R_alg := hsimp.isDomain
  have : CharZero R_alg := hsimp.charZero
  let L := FractionRing R_alg
  let _ : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R_alg L (algebraMap R R_alg r) =
      algebraMap R_alg L (algebraMap K R_alg (algebraMap R K r))
    rw [IsScalarTower.algebraMap_apply R K R_alg r]
  let D_L : Derivation R L L := D_R.localization (nonZeroDivisors R_alg) L
  have hDA_K : ∀ x : K, D_A (algebraMap K A x) = algebraMap K A (D x) := fun x ↦ by
    change D_A (Ideal.Quotient.mk I_P (algebraMap K B x)) =
      Ideal.Quotient.mk I_P (algebraMap K B (D x))
    rw [D_B.quotient_mk I_P hIP_diff, hDB_K]
  have hDR_K : ∀ x : K, D_R (algebraMap K R_alg x) = algebraMap K R_alg (D x) := fun x ↦ by
    change D_R (Ideal.Quotient.mk m (algebraMap K A x)) =
      Ideal.Quotient.mk m (algebraMap K A (D x))
    rw [D_A.quotient_mk m hm.isDifferential, hDA_K]
  have hDL_K : ∀ x : K, D_L (algebraMap K L x) = algebraMap K L (D x) := fun x ↦ by
    change D_L (algebraMap R_alg L (algebraMap K R_alg x)) =
      algebraMap R_alg L (algebraMap K R_alg (D x))
    rw [D_R.localization_algebraMap (nonZeroDivisors R_alg) L, hDR_K]
  have hnnc : IsAlgClosed D.constantSubfield → HasNoNewConstants D D_L := fun _ ↦ by
    have hFT_B : Algebra.FiniteType K B := blumBaseRing_finiteType P Q
    have hFT_A : Algebra.FiniteType K A := Algebra.FiniteType.quotient K I_P
    have hFT_R : Algebra.FiniteType K R_alg := Algebra.FiniteType.quotient K m
    rw [hasNoNewConstants_iff]
    intro c hc
    have hcL : c ∈ D_L.constantSubfield := mem_constantSubfield_iff.mpr hc
    obtain ⟨cR, hcR, rfl⟩ :=
      IsSimpleDifferentialRing.exists_mem_constantSubring_of_mem_constantSubfield
        (K := L) hsimp hcL
    obtain ⟨cK, hcK, hcKR⟩ :=
      hsimp.mem_range_constantSubfield_of_finiteType hDR_K (mem_constantSubring_iff.mp hcR)
    exact ⟨cK, hcK, by change algebraMap R_alg L (algebraMap K R_alg cK) = _; rw [hcKR]⟩
  let q_BA : B →+* A := Ideal.Quotient.mk I_P
  let q_AR : A →+* R_alg := Ideal.Quotient.mk m
  let ι_RL : R_alg →+* L := algebraMap R_alg L
  let π : B₀ →+* L := ι_RL.comp (q_AR.comp (q_BA.comp (algebraMap B₀ B)))
  have hπ_K : ∀ x : K, π (MvPolynomial.C x) = algebraMap K L x := fun _ ↦ rfl
  have hπ_step : ∀ (j : Fin (n + 1)) (hj : j.1 < n),
      D_L (π (MvPolynomial.X j)) = π (MvPolynomial.X ⟨j.1 + 1, Nat.succ_lt_succ hj⟩) :=
    fun j hj ↦ by
      change D_L (algebraMap R_alg L (Ideal.Quotient.mk m (Ideal.Quotient.mk I_P
          (algebraMap B₀ B (MvPolynomial.X j))))) =
        algebraMap R_alg L (Ideal.Quotient.mk m (Ideal.Quotient.mk I_P
          (algebraMap B₀ B (MvPolynomial.X ⟨j.1 + 1, Nat.succ_lt_succ hj⟩))))
      rw [D_R.localization_algebraMap (nonZeroDivisors R_alg) L,
        D_A.quotient_mk m hm.isDifferential, D_B.quotient_mk I_P hIP_diff,
        hDB_alg (MvPolynomial.X j), genericBlumBaseDerivation_X]
      split_ifs; rfl
  let α : L := π (MvPolynomial.X 0)
  have hα_iter : ∀ (k : ℕ) (i : Fin (n + 1)), i.1 = k → D_L^[k] α = π (MvPolynomial.X i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi0 : i = 0 := Fin.ext hi
      subst hi0
      rfl
    | succ k ih =>
      intro i hi
      have hik : k + 1 < n + 1 := hi ▸ i.isLt
      let j : Fin (n + 1) := ⟨k, Nat.lt_of_succ_lt hik⟩
      have hj_lt : j.1 < n := Nat.succ_lt_succ_iff.mp hik
      have hidx : (⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩ : Fin (n + 1)) = i := Fin.ext hi.symm
      rw [Function.iterate_succ_apply', ih j rfl, hπ_step j hj_lt, hidx]
  have hπ_eval : ∀ F : MvPolynomial (Fin (n + 1)) K,
      evalDiffPoly D_L (MvPolynomial.map (algebraMap K L) F) α = π F := fun F ↦ by
    rw [evalDiffPoly_def, MvPolynomial.eval_map]
    induction F using MvPolynomial.induction_on with
    | C c => simp [hπ_K]
    | add F₁ F₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X F i hF => simp [hF, hα_iter i.1 i rfl]
  have hP_root : evalDiffPoly D_L (MvPolynomial.map (algebraMap K L) P) α = 0 := by
    rw [hπ_eval P]
    have hmem : algebraMap B₀ B P ∈ I_P := Ideal.subset_span (Set.mem_singleton _)
    have hzero : q_BA (algebraMap B₀ B P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp [π, hzero]
  have hQ_ne : evalDiffPoly D_L (MvPolynomial.map (algebraMap K L) Q) α ≠ 0 := by
    rw [hπ_eval Q]
    have hQ_unit : IsUnit (algebraMap B₀ B Q) :=
      IsUnit.of_mul_eq_one (algebraMap B₀ B S * IsLocalization.Away.invSelf (S * Q)) <| by
        calc algebraMap B₀ B Q * (algebraMap B₀ B S * IsLocalization.Away.invSelf (S * Q))
            = algebraMap B₀ B (S * Q) * IsLocalization.Away.invSelf (S * Q) := by
                rw [map_mul]; ring
          _ = 1 := IsLocalization.Away.mul_invSelf (S * Q)
    exact (hQ_unit.map (ι_RL.comp (q_AR.comp q_BA))).ne_zero
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    D_L, hDL_K, hnnc, α, hP_root, hQ_ne⟩

end OneStepBlum

/-! ### Pushing Blum pairs across field extensions in characteristic zero -/

section PushBlumPair

private lemma exists_sq_not_dvd_of_irreducible_map {K K₀ : Type*} [Field K] [Field K₀]
    [CharZero K₀] (φ : K →+* K₀) {n : ℕ} {P : MvPolynomial (Fin (n + 1)) K} (hP : Irreducible P)
    (hdegP : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree) :
    ∀ F : MvPolynomial (Fin (n + 1)) K₀,
      0 < (MvPolynomial.finSuccEquiv' K₀ (Fin.last n) F).natDegree →
      ¬ (F ^ 2 ∣ MvPolynomial.map φ P) := by
  have : CharZero K := φ.charZero
  let B_K := MvPolynomial (Fin n) K
  let e_K := MvPolynomial.finSuccEquiv' K (Fin.last n)
  let p := e_K P
  have hp_irr : Irreducible p := (MulEquiv.irreducible_iff e_K.toMulEquiv).mpr hP
  have hp_prim : p.IsPrimitive := hp_irr.isPrimitive hdegP.ne'
  let E_K := FractionRing B_K
  have hp_EK : Irreducible (p.map (algebraMap B_K E_K)) :=
    hp_prim.irreducible_iff_irreducible_map_fraction_map.mp hp_irr
  obtain ⟨u, v, huv⟩ := hp_EK.separable
  obtain ⟨c₁, hc₁0, hc₁⟩ := IsLocalization.integerNormalization_spec (M := B_K⁰) u
  obtain ⟨c₂, hc₂0, hc₂⟩ := IsLocalization.integerNormalization_spec (M := B_K⁰) v
  let u₀ := IsLocalization.integerNormalization (M := B_K⁰) u
  let v₀ := IsLocalization.integerNormalization (M := B_K⁰) v
  have hc₁' : Polynomial.C (algebraMap B_K E_K c₁) * u =
      Polynomial.map (algebraMap B_K E_K) u₀ := by
    rw [hc₁]
    exact (Algebra.smul_def (c₁ : B_K) u).symm
  have hc₂' : Polynomial.C (algebraMap B_K E_K c₂) * v =
      Polynomial.map (algebraMap B_K E_K) v₀ := by
    rw [hc₂]
    exact (Algebra.smul_def (c₂ : B_K) v).symm
  have hbez_poly : (Polynomial.C c₂ * u₀) * p + (Polynomial.C c₁ * v₀) * p.derivative =
      Polynomial.C (c₁ * c₂) := by
    apply Polynomial.map_injective (algebraMap B_K E_K) (IsFractionRing.injective B_K E_K)
    have hmul := congrArg (fun f : E_K[X] ↦ Polynomial.C (algebraMap B_K E_K (c₁ * c₂)) * f) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.derivative_map,
      map_mul, mul_add, mul_one] at hmul ⊢
    rw [← hc₁', ← hc₂']
    convert hmul using 1
    ring
  have hc12 : c₁ * c₂ ≠ 0 :=
    mul_ne_zero (nonZeroDivisors.ne_zero hc₁0) (nonZeroDivisors.ne_zero hc₂0)
  let A_S := e_K.symm (Polynomial.C c₂ * u₀)
  let B_S := e_K.symm (Polynomial.C c₁ * v₀)
  let H_S : MvPolynomial (Fin (n + 1)) K := e_K.symm (Polynomial.C (c₁ * c₂))
  have hH_ne : H_S ≠ 0 := fun h0 ↦ hc12 <| by
    have h1 := congrArg e_K h0
    simp only [H_S, e_K.apply_symm_apply, map_zero] at h1
    exact Polynomial.C_eq_zero.mp h1
  have hbez_mv : A_S * P + B_S * MvPolynomial.pderiv (Fin.last n) P = H_S := by
    apply e_K.injective
    have hpderiv : e_K (MvPolynomial.pderiv (Fin.last n) P) = p.derivative :=
      MvPolynomial.finSuccEquiv'_pderiv P (Fin.last n)
    change e_K (A_S * P + B_S * MvPolynomial.pderiv (Fin.last n) P) = e_K H_S
    rw [map_add, map_mul, map_mul, hpderiv]
    simp only [A_S, B_S, H_S, e_K.apply_symm_apply]
    exact hbez_poly
  let P₀ := MvPolynomial.map φ P
  let H₀ := MvPolynomial.map φ H_S
  have hbez₀ : MvPolynomial.map φ A_S * P₀ +
      MvPolynomial.map φ B_S * MvPolynomial.pderiv (Fin.last n) P₀ = H₀ := by
    have hm := congrArg (MvPolynomial.map φ) hbez_mv
    simpa only [map_add, map_mul, P₀, H₀, MvPolynomial.pderiv_map] using hm
  have hH₀_ne : H₀ ≠ 0 :=
    (map_ne_zero_iff (MvPolynomial.map φ) (MvPolynomial.map_injective φ φ.injective)).mpr hH_ne
  let e₀ := MvPolynomial.finSuccEquiv' K₀ (Fin.last n)
  have hH₀_deg : (e₀ H₀).natDegree = 0 := by
    have hpderiv : (e₀ H₀).derivative = 0 := by
      have h1 : (e₀ H₀).derivative = e₀ (MvPolynomial.pderiv (Fin.last n) H₀) :=
        (MvPolynomial.finSuccEquiv'_pderiv H₀ (Fin.last n)).symm
      rw [h1]
      change e₀ (MvPolynomial.pderiv (Fin.last n) (MvPolynomial.map φ H_S)) = 0
      rw [MvPolynomial.pderiv_map]
      have hpHS : MvPolynomial.pderiv (Fin.last n) H_S = 0 := by
        apply e_K.injective
        rw [map_zero, MvPolynomial.finSuccEquiv'_pderiv, e_K.apply_symm_apply,
          Polynomial.derivative_C]
      rw [hpHS, map_zero, map_zero]
    exact Polynomial.derivative_eq_zero.mp hpderiv
  intro F hdegF ⟨G, hP₀⟩
  have hFP : F ∣ P₀ := ⟨F * G, by change MvPolynomial.map φ P = _; rw [hP₀, sq, mul_assoc]⟩
  have hFS : F ∣ MvPolynomial.pderiv (Fin.last n) P₀ := by
    refine ⟨2 * MvPolynomial.pderiv (Fin.last n) F * G + F * MvPolynomial.pderiv (Fin.last n) G, ?_⟩
    change MvPolynomial.pderiv (Fin.last n) (MvPolynomial.map φ P) = _
    rw [hP₀, sq]
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have hFH : F ∣ H₀ := hbez₀ ▸ dvd_add (dvd_mul_of_dvd_right hFP _) (dvd_mul_of_dvd_right hFS _)
  exact not_dvd_of_natDegree_lt hH₀_ne (hH₀_deg ▸ hdegF) hFH

private lemma exists_multiset_irreducible_factorization {K : Type*} [Field K] {n : ℕ}
    (M : MvPolynomial (Fin (n + 1)) K) (hM0 : M ≠ 0) :
    ∃ (s : Multiset (MvPolynomial (Fin (n + 1)) K)) (G : MvPolynomial (Fin (n + 1)) K),
      (∀ F ∈ s, Irreducible F ∧ 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) F).natDegree) ∧
      (MvPolynomial.finSuccEquiv' K (Fin.last n) G).natDegree = 0 ∧
      M = s.prod * G := by
  classical
  let e := MvPolynomial.finSuccEquiv' K (Fin.last n)
  induction M using
      WellFounded.induction (wellFounded_dvdNotUnit (α := MvPolynomial (Fin (n + 1)) K)) with
  | h M ih =>
    by_cases hdeg0 : (e M).natDegree = 0
    · exact ⟨0, M, fun _ h ↦ (Multiset.notMem_zero _ h).elim, hdeg0, by simp⟩
    have hdeg_pos : 0 < (e M).natDegree := Nat.pos_of_ne_zero hdeg0
    by_cases hM_irr : Irreducible M
    · exact ⟨{M}, 1, fun F hF ↦ (Multiset.mem_singleton.mp hF) ▸ ⟨hM_irr, hdeg_pos⟩,
        by simp, by simp⟩
    have hM_nu : ¬ IsUnit M := fun hU ↦
      hdeg0 (Polynomial.natDegree_eq_zero_of_isUnit (hU.map e.toRingHom))
    have hnot : ¬ (¬ IsUnit M ∧ ∀ A B, M = A * B → IsUnit A ∨ IsUnit B) :=
      fun h ↦ hM_irr (irreducible_iff.mpr h)
    rw [not_and_or, not_not] at hnot
    rcases hnot with hU | hAB
    · exact absurd hU hM_nu
    push Not at hAB
    obtain ⟨A, B, hM_eq, hA_nu, hB_nu⟩ := hAB
    have hA0 : A ≠ 0 := fun h ↦ hM0 (by rw [hM_eq, h, zero_mul])
    have hB0 : B ≠ 0 := fun h ↦ hM0 (by rw [hM_eq, h, mul_zero])
    obtain ⟨s₁, G₁, hs₁, hG₁, hA_fac⟩ := ih A ⟨hA0, B, hB_nu, hM_eq⟩ hA0
    obtain ⟨s₂, G₂, hs₂, hG₂, hB_fac⟩ := ih B ⟨hB0, A, hA_nu, hM_eq.trans (mul_comm A B)⟩ hB0
    have hG10 : G₁ ≠ 0 := fun h ↦ hA0 (by rw [hA_fac, h, mul_zero])
    have hG20 : G₂ ≠ 0 := fun h ↦ hB0 (by rw [hB_fac, h, mul_zero])
    have hG12_deg : (e (G₁ * G₂)).natDegree = 0 := by
      have hmul : e (G₁ * G₂) = e G₁ * e G₂ := map_mul (f := e) G₁ G₂
      rw [hmul, Polynomial.natDegree_mul ((map_ne_zero_iff e e.injective).mpr hG10)
        ((map_ne_zero_iff e e.injective).mpr hG20), hG₁, hG₂]
    refine ⟨s₁ + s₂, G₁ * G₂, fun F hF ↦ ?_, hG12_deg, ?_⟩
    · rcases Multiset.mem_add.mp hF with hF₁ | hF₂
      · exact hs₁ F hF₁
      · exact hs₂ F hF₂
    · rw [Multiset.prod_add, hM_eq, hA_fac, hB_fac]; ring

private lemma multiset_prod_dvd_of_squarefree_dvd {R : Type*} [CommRing R] [IsDomain R]
    [DecompositionMonoid R] {P Q : R} (s : Multiset R) (h_irr : ∀ F ∈ s, Irreducible F)
    (h_sq : ∀ F ∈ s, ¬ (F ^ 2 ∣ P)) (h_dvdP : s.prod ∣ P) (h_dvdQ : ∀ F ∈ s, F ∣ Q) :
    s.prod ∣ Q := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F t ih =>
    rw [Multiset.prod_cons]
    have hFsP : F * t.prod ∣ P := by simpa [Multiset.prod_cons] using h_dvdP
    have htP : t.prod ∣ P := dvd_trans (dvd_mul_left t.prod F) hFsP
    have htQ : t.prod ∣ Q := ih (fun G hG ↦ h_irr G (Multiset.mem_cons_of_mem hG))
      (fun G hG ↦ h_sq G (Multiset.mem_cons_of_mem hG)) htP
      (fun G hG ↦ h_dvdQ G (Multiset.mem_cons_of_mem hG))
    have hF_irr : Irreducible F := h_irr F (Multiset.mem_cons_self F t)
    have hF_not_dvd : ¬ (F ∣ t.prod) := fun hFs ↦
      h_sq F (Multiset.mem_cons_self F t)
        (dvd_trans (by rw [sq]; exact mul_dvd_mul_left F hFs) hFsP)
    obtain ⟨W, rfl⟩ := h_dvdQ F (Multiset.mem_cons_self F t)
    have htW : t.prod ∣ W := by
      have hirr_t : ∀ G ∈ t, Irreducible G := fun G hG ↦ h_irr G (Multiset.mem_cons_of_mem hG)
      clear ih hFsP htP h_sq h_dvdQ h_dvdP h_irr
      induction t using Multiset.induction_on generalizing W with
      | empty => simp
      | cons G u iht =>
        rw [Multiset.prod_cons] at hF_not_dvd htQ ⊢
        have hFG : ¬ (F ∣ G) := fun h ↦ hF_not_dvd (dvd_mul_of_dvd_left h u.prod)
        have hFu : ¬ (F ∣ u.prod) := fun h ↦ hF_not_dvd (dvd_mul_of_dvd_right h G)
        have hGu : G * u.prod ∣ F * W := htQ
        have hGFW : G ∣ F * W := dvd_trans (dvd_mul_right G u.prod) hGu
        have hG_irr : Irreducible G := hirr_t G (Multiset.mem_cons_self G u)
        have hGW : G ∣ W := by
          rcases hG_irr.prime.dvd_or_dvd hGFW with hGF | hGW
          · exact (hFG (hG_irr.associated_of_dvd hF_irr hGF).symm.dvd).elim
          · exact hGW
        obtain ⟨W₁, rfl⟩ := hGW
        have huW₁ : u.prod ∣ F * W₁ := by
          obtain ⟨Z, hZ⟩ := hGu
          refine ⟨Z, mul_left_cancel₀ hG_irr.ne_zero ?_⟩
          calc G * (F * W₁) = F * (G * W₁) := by ring
            _ = G * u.prod * Z := hZ
            _ = G * (u.prod * Z) := by ring
        obtain ⟨W₂, rfl⟩ :=
          iht (W := W₁) hFu huW₁ (fun H hH ↦ hirr_t H (Multiset.mem_cons_of_mem hH))
        exact ⟨W₂, by ring⟩
    obtain ⟨U, rfl⟩ := htW
    exact ⟨U, by ring⟩

private lemma exists_pow_leadingCoeff_mul_eq_add {B : Type*} [CommRing B]
    (p q : B[X]) :
    ∃ (k : ℕ) (a r : B[X]),
      Polynomial.C (p.leadingCoeff ^ k) * q = a * p + r ∧
        (r = 0 ∨ r.natDegree < p.natDegree) := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind d ih =>
    by_cases hq0 : q = 0
    · exact ⟨0, 0, 0, by simp [hq0], Or.inl rfl⟩
    by_cases hlt : q.natDegree < p.natDegree
    · exact ⟨0, 0, q, by simp, Or.inr hlt⟩
    have hle : p.natDegree ≤ q.natDegree := Nat.le_of_not_lt hlt
    let q₁ : B[X] :=
      Polynomial.C p.leadingCoeff * q -
        Polynomial.C q.leadingCoeff * Polynomial.X ^ (q.natDegree - p.natDegree) * p
    have hq₁_lt : q₁ = 0 ∨ q₁.natDegree < q.natDegree := by
      by_cases hq₁0 : q₁ = 0
      · exact Or.inl hq₁0
      right
      refine (Polynomial.natDegree_lt_iff_degree_lt hq₁0).mpr ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      dsimp only [q₁]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul']
      split_ifs with hsub
      · rcases eq_or_lt_of_le hm with rfl | hlt_m
        · have hsub_eq : q.natDegree - (q.natDegree - p.natDegree) = p.natDegree :=
            Nat.sub_sub_self hle
          rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hsub_eq, mul_comm, sub_self]
        · have hgt_m : q.natDegree < m := hlt_m
          have hgt2 : p.natDegree < m - (q.natDegree - p.natDegree) := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt_m,
            Polynomial.coeff_eq_zero_of_natDegree_lt hgt2, mul_zero, mul_zero, sub_zero]
      · have hgt_m : q.natDegree < m := lt_of_le_of_lt hm (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt_m, mul_zero]
        simp
    rcases hq₁_lt with hq₁0 | hq₁_deg
    · refine ⟨1, Polynomial.C q.leadingCoeff * Polynomial.X ^ (q.natDegree - p.natDegree), 0,
        ?_, Or.inl rfl⟩
      calc Polynomial.C (p.leadingCoeff ^ 1) * q
          = Polynomial.C p.leadingCoeff * q := by simp
        _ = q₁ + Polynomial.C q.leadingCoeff * Polynomial.X ^ (q.natDegree - p.natDegree) * p :=
            by dsimp [q₁]; ring
        _ = Polynomial.C q.leadingCoeff * Polynomial.X ^ (q.natDegree - p.natDegree) * p + 0 :=
            by rw [hq₁0, zero_add, add_zero]
    · obtain ⟨k, a, r, hk, hr⟩ := ih q₁.natDegree (hd ▸ hq₁_deg) q₁ rfl
      refine ⟨k + 1,
        Polynomial.C (p.leadingCoeff ^ k) *
          (Polynomial.C q.leadingCoeff * Polynomial.X ^ (q.natDegree - p.natDegree)) + a,
        r, ?_, hr⟩
      have hmul : Polynomial.C (p.leadingCoeff ^ (k + 1)) * q =
          Polynomial.C (p.leadingCoeff ^ k) * (Polynomial.C p.leadingCoeff * q) := by
        rw [pow_succ', map_mul]
        ring
      have hq₁_eq : Polynomial.C p.leadingCoeff * q =
          q₁ + Polynomial.C q.leadingCoeff * Polynomial.X ^ (q.natDegree - p.natDegree) * p := by
        dsimp [q₁]; ring
      rw [hmul, hq₁_eq, mul_add, hk]
      ring

/-- **Pushing Blum pairs across extensions**: given an irreducible Blum pair `(P, Q)` of order
`n` over `K` and a field homomorphism `φ : K →+* K₀` with `CharZero K₀`, there exist an
irreducible polynomial `F` and a nonzero remainder `Q_F` over `K₀` of strictly smaller degree in
`y_n` such that `F ∣ map φ P` and `L_F ^ k * map φ Q = A_F * F + Q_F` for some `L_F, A_F, k`. -/
lemma exists_blumPair_of_extension {K K₀ : Type*} [Field K] [Field K₀] [CharZero K₀]
    (φ : K →+* K₀) {n : ℕ} (P Q : MvPolynomial (Fin (n + 1)) K) (hP : Irreducible P)
    (hdegP : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree)
    (hQ : Q ≠ 0)
    (hdegQ : (MvPolynomial.finSuccEquiv' K (Fin.last n) Q).natDegree <
      (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree) :
    ∃ F Q_F : MvPolynomial (Fin (n + 1)) K₀,
      Irreducible F ∧
      0 < (MvPolynomial.finSuccEquiv' K₀ (Fin.last n) F).natDegree ∧
      Q_F ≠ 0 ∧
      (MvPolynomial.finSuccEquiv' K₀ (Fin.last n) Q_F).natDegree <
        (MvPolynomial.finSuccEquiv' K₀ (Fin.last n) F).natDegree ∧
      F ∣ MvPolynomial.map φ P ∧
      ∃ (L_F A_F : MvPolynomial (Fin (n + 1)) K₀) (k : ℕ),
        L_F ^ k * MvPolynomial.map φ Q = A_F * F + Q_F := by
  let P₀ := MvPolynomial.map φ P
  let Q₀ := MvPolynomial.map φ Q
  have hP₀0 : P₀ ≠ 0 :=
    (map_ne_zero_iff (MvPolynomial.map φ) (MvPolynomial.map_injective φ φ.injective)).mpr hP.ne_zero
  have hQ₀0 : Q₀ ≠ 0 :=
    (map_ne_zero_iff (MvPolynomial.map φ) (MvPolynomial.map_injective φ φ.injective)).mpr hQ
  let e_K := MvPolynomial.finSuccEquiv' K (Fin.last n)
  let e₀ := MvPolynomial.finSuccEquiv' K₀ (Fin.last n)
  have hinj_n : Function.Injective (MvPolynomial.map φ :
      MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K₀) :=
    MvPolynomial.map_injective φ φ.injective
  have hdegP₀ : (e₀ P₀).natDegree = (e_K P).natDegree := by
    have hm : (e₀ P₀).natDegree = ((e_K P).map (MvPolynomial.map φ)).natDegree :=
      congrArg Polynomial.natDegree (MvPolynomial.finSuccEquiv'_map φ (Fin.last n) P)
    exact hm.trans (Polynomial.natDegree_map_eq_of_injective hinj_n _)
  have hdegQ₀ : (e₀ Q₀).natDegree = (e_K Q).natDegree := by
    have hm : (e₀ Q₀).natDegree = ((e_K Q).map (MvPolynomial.map φ)).natDegree :=
      congrArg Polynomial.natDegree (MvPolynomial.finSuccEquiv'_map φ (Fin.last n) Q)
    exact hm.trans (Polynomial.natDegree_map_eq_of_injective hinj_n _)
  obtain ⟨s, G, hs, hG, hP₀_fac⟩ := exists_multiset_irreducible_factorization P₀ hP₀0
  have hs0 : s.prod ≠ 0 := fun h ↦ hP₀0 (by rw [hP₀_fac, h, zero_mul])
  have hG0 : G ≠ 0 := fun h ↦ hP₀0 (by rw [hP₀_fac, h, mul_zero])
  have hdeg_s : (e₀ s.prod).natDegree = (e₀ P₀).natDegree := by
    have hmul : e₀ P₀ = e₀ s.prod * e₀ G :=
      (congrArg e₀ hP₀_fac).trans (map_mul (f := e₀) s.prod G)
    rw [congrArg Polynomial.natDegree hmul,
      Polynomial.natDegree_mul ((map_ne_zero_iff e₀ e₀.injective).mpr hs0)
        ((map_ne_zero_iff e₀ e₀.injective).mpr hG0), hG, add_zero]
  have hnot_all : ¬ (∀ F ∈ s, F ∣ Q₀) := by
    intro hall
    have hdvdQ₀ : s.prod ∣ Q₀ := multiset_prod_dvd_of_squarefree_dvd s
      (fun F hF ↦ (hs F hF).1)
      (fun F hF ↦ exists_sq_not_dvd_of_irreducible_map φ hP hdegP F (hs F hF).2)
      ⟨G, hP₀_fac⟩ hall
    obtain ⟨U, hU⟩ := hdvdQ₀
    have hU0 : U ≠ 0 := fun h ↦ hQ₀0 (by rw [hU, h, mul_zero])
    have hdeg_le : (e₀ s.prod).natDegree ≤ (e₀ Q₀).natDegree := by
      have hmul : e₀ Q₀ = e₀ s.prod * e₀ U :=
        (congrArg e₀ hU).trans (map_mul (f := e₀) s.prod U)
      rw [congrArg Polynomial.natDegree hmul,
        Polynomial.natDegree_mul ((map_ne_zero_iff e₀ e₀.injective).mpr hs0)
          ((map_ne_zero_iff e₀ e₀.injective).mpr hU0)]
      exact Nat.le_add_right _ _
    have _h1 : (e₀ s.prod).natDegree = (e_K P).natDegree := hdeg_s.trans hdegP₀
    have _h2 : (e₀ Q₀).natDegree = (e_K Q).natDegree := hdegQ₀
    have h3 : (e_K Q).natDegree < (e_K P).natDegree := hdegQ
    omega
  push Not at hnot_all
  obtain ⟨F, hFs, hFdvdQ⟩ := hnot_all
  obtain ⟨hF_irr, hdegF⟩ := hs F hFs
  have hFP₀ : F ∣ P₀ := dvd_trans (Multiset.dvd_prod hFs) ⟨G, hP₀_fac⟩
  let p := e₀ F
  let q := e₀ Q₀
  have hp0 : p ≠ 0 := e₀.map_ne_zero_iff.mpr hF_irr.ne_zero
  obtain ⟨k, a, r, heq, hr⟩ := exists_pow_leadingCoeff_mul_eq_add p q
  let L_F := e₀.symm (Polynomial.C p.leadingCoeff)
  let A_F := e₀.symm a
  let Q_F := e₀.symm r
  have hid : L_F ^ k * Q₀ = A_F * F + Q_F := by
    apply e₀.injective
    rw [map_mul (f := e₀), map_pow (f := e₀), map_add (f := e₀), map_mul (f := e₀)]
    simp only [L_F, A_F, Q_F, e₀.apply_symm_apply]
    change Polynomial.C p.leadingCoeff ^ k * q = a * p + r
    rw [← map_pow, ← heq]
  have hQF0 : Q_F ≠ 0 := by
    intro h0
    have hdvd : F ∣ L_F ^ k * Q₀ := ⟨A_F, by rw [hid, h0, add_zero, mul_comm]⟩
    rcases hF_irr.prime.dvd_or_dvd hdvd with hLk | hFQ
    · obtain ⟨U, hU⟩ := hF_irr.prime.dvd_of_dvd_pow hLk
      have heU : Polynomial.C p.leadingCoeff = p * e₀ U := by
        simpa [L_F, p] using congrArg e₀ hU
      have hlc0 : Polynomial.C p.leadingCoeff ≠ 0 :=
        Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      have heU0 : e₀ U ≠ 0 := fun h ↦ hlc0 (by rw [heU, h, mul_zero])
      have hdeg_eq : (Polynomial.C p.leadingCoeff).natDegree = (p * e₀ U).natDegree :=
        congrArg Polynomial.natDegree heU
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp0 heU0] at hdeg_eq
      have hdegF' : 0 < p.natDegree := hdegF
      omega
    · exact hFdvdQ hFQ
  have hr0 : r ≠ 0 := fun h ↦ hQF0 (by dsimp [Q_F]; rw [h, map_zero])
  have hdegQF : (e₀ Q_F).natDegree < (e₀ F).natDegree := by
    simpa [Q_F, p] using hr.resolve_left hr0
  exact ⟨F, Q_F, hF_irr, hdegF, hQF0, hdegQF, hFP₀, L_F, A_F, k, hid⟩

end PushBlumPair

end PaperLib.Derivation
