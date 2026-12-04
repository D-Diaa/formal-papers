module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Symmetric Matrix Normal Forms over Odd Finite Fields

Develops congruence normal forms, square-class uniqueness, and the hyperbolic/elliptic/parabolic
classification for symmetric matrices over finite fields of odd characteristic.

## Main declarations

* `Matrix.canonicalDiagVec`: canonical diagonal vector `(1, ..., 1, δ, 0, ..., 0)` of rank `r`.
* `Matrix.exists_mul_sq_add_mul_sq_eq_one`: every binary diagonal form `a x^2 + b y^2` with
  `a ≠ 0`, `b ≠ 0` represents `1` over an odd finite field.
* `Matrix.IsSymm.exists_isUnit_congr_canonicalDiag`: congruence of any symmetric matrix over an odd
  finite field to `diagonal (canonicalDiagVec m A.rank δ)`.
* `Matrix.isSquare_mul_of_congr_canonicalDiag`: invariance of the square class of `δ` under matrix
  congruence.
* `Matrix.IsHyperbolicSymm`, `Matrix.IsEllipticSymm`, `Matrix.IsParabolicSymm`: classification of
  symmetric matrices over odd finite fields into hyperbolic, elliptic, and parabolic types, together
  with congruence, scaling, and trichotomy lemmas.
* `Matrix.standardParabolicMatrix`, `Matrix.standardHyperbolicMatrix`,
  `Matrix.standardEllipticMatrix`: canonical standard-form matrices and their type invariants.
-/

public section

namespace Matrix

section FiniteFieldParity

/-- Over a field with invertible `2`, `ringChar F ≠ 2`. -/
theorem ringChar_ne_two_of_invertible {F : Type*} [Field F] [Invertible (2 : F)] :
    ringChar F ≠ 2 := by
  intro h
  have hdvd : ringChar F ∣ 2 := by rw [h]
  have h2 : ((2 : ℕ) : F) = 0 := (ringChar.spec F 2).mpr hdvd
  exact Invertible.ne_zero (2 : F) (by simpa using h2)

/-- Over a finite field with invertible `2`, the cardinality of `F` is odd. -/
theorem odd_card_of_invertible_two {F : Type*} [Field F] [Fintype F] [Invertible (2 : F)] :
    Odd (Fintype.card F) := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have hp_eq : ringChar F = p := ringChar.eq_iff.mpr hchar
  have hp2 : p ≠ 2 := hp_eq ▸ ringChar_ne_two_of_invertible (F := F)
  have hp_odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  rw [hcard]
  exact hp_odd.pow

/-- Construct `Invertible (2 : F)` from `Odd (Fintype.card F)`. -/
@[instance_reducible]
noncomputable def invertibleTwoOfOddCard {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : Invertible (2 : F) := by
  refine invertibleOfNonzero fun h2 ↦ ?_
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h2)
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have hp_eq : ringChar F = p := ringChar.eq_iff.mpr hchar
  rw [hp_eq] at hdvd
  have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one
  rw [hcard, hp2] at hq
  have hev : Even (2 ^ (n : ℕ)) := even_two.pow_of_ne_zero (Nat.pos_iff_ne_zero.mp n.2)
  exact (Nat.not_even_iff_odd.mpr hq) hev

/-- In an odd finite field, `IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b)` for `a ≠ 0`, `b ≠ 0`.
-/
theorem isSquare_mul_iff_of_ne_zero {F : Type*} [Field F] [Finite F] [Invertible (2 : F)]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  let _ := Fintype.ofFinite F
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_invertible
  have hq : Odd (Fintype.card F) := odd_card_of_invertible_two
  have hpow : ∀ x : F, x ≠ 0 →
      x ^ (Fintype.card F / 2) = 1 ∨ x ^ (Fintype.card F / 2) = -1 := by
    intro x hx
    have hxpow : x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
    have h2 : 2 * (Fintype.card F / 2) = Fintype.card F - 1 := by
      rcases hq with ⟨k, hk⟩
      omega
    have hsq : (x ^ (Fintype.card F / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2, hxpow]
    exact sq_eq_one_iff.mp hsq
  have h1ne : (1 : F) ≠ -1 := by
    intro h
    have h2 : (2 : F) = 0 := calc
      (2 : F) = 1 + 1 := by ring
      _ = 1 + (-1) := by conv_lhs => rhs; rw [h]
      _ = 0 := by ring
    exact Invertible.ne_zero (2 : F) h2
  rw [FiniteField.isSquare_iff hF (mul_ne_zero ha hb),
    FiniteField.isSquare_iff hF ha, FiniteField.isSquare_iff hF hb, mul_pow]
  rcases hpow a ha with ha1 | ha1 <;> rcases hpow b hb with hb1 | hb1 <;>
    simp [ha1, hb1, h1ne, eq_comm]

/-- In an odd finite field, the number of nonzero squares equals `(q - 1) / 2`. -/
theorem natCard_ne_zero_isSquare {F : Type*} [Field F] [Fintype F] [Invertible (2 : F)] :
    Nat.card {x : F // x ≠ 0 ∧ IsSquare x} = (Fintype.card F - 1) / 2 := by
  classical
  let S : Finset F := Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x
  let U : Finset F := Finset.univ.erase 0
  have hU : U.card = Fintype.card F - 1 := by simp [U]
  have hmap : U = S.biUnion (fun y ↦ U.filter fun x ↦ x ^ 2 = y) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      ne_eq, true_and, and_true, S, U]
    constructor
    · intro hx0
      exact ⟨x ^ 2, ⟨pow_ne_zero 2 hx0, x, by ring⟩, hx0, rfl⟩
    · rintro ⟨_, _, hx0, _⟩
      exact hx0
  have hdisj : Set.PairwiseDisjoint (S : Set F) (fun y ↦ U.filter fun x ↦ x ^ 2 = y) := by
    intro y₁ _ y₂ _ hyz
    exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Finset.mem_filter] at hx1 hx2
      exact hyz (hx1.2.symm.trans hx2.2)
  have hfib : ∀ y ∈ S, (U.filter fun x ↦ x ^ 2 = y).card = 2 := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, ⟨x, hxy⟩⟩
    have hyx : y = x ^ 2 := by rw [hxy]; ring
    subst hyx
    have hx0 : x ≠ 0 := fun h ↦ hy0 (by simp [h])
    have hx_ne : x ≠ -x := fun h ↦ hx0 (by
      have h2 : (2 : F) * x = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero 2))
    have heq : (U.filter fun z : F ↦ z ^ 2 = x ^ 2) = {x, -x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true,
        Finset.mem_insert, Finset.mem_singleton, U]
      constructor
      · rintro ⟨_, hz⟩
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hz
      · rintro (rfl | rfl)
        · exact ⟨hx0, rfl⟩
        · exact ⟨neg_ne_zero.mpr hx0, by ring⟩
    rw [heq, Finset.card_pair hx_ne]
  have h2U : U.card = 2 * S.card := by
    conv_lhs => rw [hmap]
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hq : Odd (Fintype.card F) := odd_card_of_invertible_two
  rcases hq with ⟨k, hk⟩
  have hsub : Fintype.card F - 1 = 2 * k := by omega
  have hcardS : S.card = k := by omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hsub, Nat.mul_div_right _ (by decide)]
  exact hcardS

/-- In an odd finite field, the number of non-squares equals `(q - 1) / 2`. -/
theorem natCard_not_isSquare {F : Type*} [Field F] [Fintype F] [Invertible (2 : F)] :
    Nat.card {x : F // ¬ IsSquare x} = (Fintype.card F - 1) / 2 := by
  classical
  have hsplit : (Finset.univ.filter fun x : F ↦ x ≠ 0) =
      (Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x) ∪
        (Finset.univ.filter fun x : F ↦ ¬ IsSquare x) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_cases hsq : IsSquare x
      · exact Or.inl ⟨hx, hsq⟩
      · exact Or.inr hsq
    · rintro (⟨hx, _⟩ | hnsq)
      · exact hx
      · intro hx0
        subst hx0
        exact hnsq ⟨0, by ring⟩
  have hdisj : Disjoint (Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x)
      (Finset.univ.filter fun x : F ↦ ¬ IsSquare x) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact hx2.2 hx1.2.2
  have hU : (Finset.univ.filter fun x : F ↦ x ≠ 0).card = Fintype.card F - 1 := by
    have : (Finset.univ.filter fun x : F ↦ x ≠ 0) = Finset.univ.erase (0 : F) := by
      ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hsq : (Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x).card =
      (Fintype.card F - 1) / 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using natCard_ne_zero_isSquare (F := F)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hsq] at hU
  have hq : Odd (Fintype.card F) := odd_card_of_invertible_two
  rcases hq with ⟨k, hk⟩
  have hsub : Fintype.card F - 1 = 2 * k := by omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hsub, Nat.mul_div_right _ (by decide)]
  omega

/-- Over an odd finite field, there exists a non-square element. -/
theorem exists_not_isSquare {F : Type*} [Field F] [Finite F] [Invertible (2 : F)] :
    ∃ e : F, ¬ IsSquare e := by
  classical
  let _ := Fintype.ofFinite F
  have hq : Odd (Fintype.card F) := odd_card_of_invertible_two
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hpos : 0 < Nat.card {x : F // ¬ IsSquare x} := by
    rw [natCard_not_isSquare]
    rcases hq with ⟨k, hk⟩
    omega
  obtain ⟨e⟩ := Nat.card_pos_iff.mp hpos |>.1
  exact ⟨e.1, e.2⟩

/-- Over an odd finite field, for any nonzero `a, b`, `a * x ^ 2 + b * y ^ 2 = 1` has a solution.
-/
theorem exists_mul_sq_add_mul_sq_eq_one {F : Type*} [Field F] [Finite F] [Invertible (2 : F)]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : F, a * x ^ 2 + b * y ^ 2 = 1 := by
  classical
  let _ := Fintype.ofFinite F
  let S₁ : Finset F := Finset.univ.image fun x : F ↦ a * x ^ 2
  let S₂ : Finset F := Finset.univ.image fun y : F ↦ 1 - b * y ^ 2
  have hS₁ : Fintype.card F < 2 * S₁.card := by
    have hmap : S₁ = insert 0 ((Finset.univ.filter fun z : F ↦ z ≠ 0 ∧ IsSquare z).image
        fun z ↦ a * z) := by
      ext w
      simp only [S₁, Finset.mem_image, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x = 0
        · left; simp [hx]
        · right; exact ⟨x ^ 2, ⟨pow_ne_zero 2 hx, x, by ring⟩, rfl⟩
      · rintro (rfl | ⟨z, ⟨_, x, rfl⟩, rfl⟩)
        · exact ⟨0, by ring⟩
        · exact ⟨x, by ring⟩
    have h0 : (0 : F) ∉ (Finset.univ.filter fun z : F ↦ z ≠ 0 ∧ IsSquare z).image
        fun z ↦ a * z := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and]
      rintro z ⟨hz, _⟩ hmul
      exact hz ((mul_eq_zero.mp hmul).resolve_left ha)
    have hsq : (Finset.univ.filter fun z : F ↦ z ≠ 0 ∧ IsSquare z).card =
        (Fintype.card F - 1) / 2 := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using natCard_ne_zero_isSquare (F := F)
    rw [hmap, Finset.card_insert_of_notMem h0,
      Finset.card_image_of_injective _ (mul_right_injective₀ ha), hsq]
    have hq : Odd (Fintype.card F) := odd_card_of_invertible_two
    rcases hq with ⟨k, hk⟩
    have hsub : Fintype.card F - 1 = 2 * k := by omega
    rw [hsub, Nat.mul_div_right _ (by decide)]
    omega
  have hS₂ : Fintype.card F < 2 * S₂.card := by
    have hmap : S₂ = (Finset.univ.image fun y : F ↦ (-b) * y ^ 2).image (fun z ↦ 1 + z) := by
      ext w
      simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨(-b) * y ^ 2, ⟨y, rfl⟩, by ring⟩
      · rintro ⟨z, ⟨y, rfl⟩, rfl⟩
        exact ⟨y, by ring⟩
    have hcard_b : (Finset.univ.image fun y : F ↦ (-b) * y ^ 2).card = S₁.card := by
      have hinj : Function.Injective (fun w : F ↦ (-b) * a⁻¹ * w) :=
        mul_right_injective₀ (mul_ne_zero (neg_ne_zero.mpr hb) (inv_ne_zero ha))
      have himg : S₁.image (fun w : F ↦ (-b) * a⁻¹ * w) =
          Finset.univ.image fun y : F ↦ (-b) * y ^ 2 := by
        ext w
        simp only [Finset.mem_image, S₁, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, by field_simp⟩
        · rintro ⟨y, rfl⟩
          exact ⟨a * y ^ 2, ⟨y, rfl⟩, by field_simp⟩
      rw [← himg, Finset.card_image_of_injective _ hinj]
    rw [hmap, Finset.card_image_of_injective _ (add_right_injective (1 : F)), hcard_b]
    exact hS₁
  have hle : (S₁ ∪ S₂).card ≤ Fintype.card F := Finset.card_le_univ _
  have hnotdisj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hsum := Finset.card_union_of_disjoint hdisj
    omega
  obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnotdisj
  obtain ⟨x, _, hxw⟩ := Finset.mem_image.mp hw1
  obtain ⟨y, _, hyw⟩ := Finset.mem_image.mp hw2
  exact ⟨x, y, by linear_combination hxw - hyw⟩

end FiniteFieldParity

section CanonicalDiagCongruence

variable {F : Type*}

/-- Canonical diagonal vector `(1, ..., 1, δ, 0, ..., 0)` with `r - 1` ones followed by `δ`
at index `r - 1` (if `r ≥ 1`), and `0` elsewhere. -/
def canonicalDiagVec [Zero F] [One F] (m r : ℕ) (δ : F) (i : Fin m) : F :=
  if (i : ℕ) + 1 < r then 1 else if (i : ℕ) + 1 = r then δ else 0

/-- Definitional equation for `Matrix.canonicalDiagVec`. -/
theorem canonicalDiagVec_def [Zero F] [One F] (m r : ℕ) (δ : F) (i : Fin m) :
    canonicalDiagVec m r δ i =
      if (i : ℕ) + 1 < r then 1 else if (i : ℕ) + 1 = r then δ else 0 := by
  unfold canonicalDiagVec; rfl

@[simp]
theorem canonicalDiagVec_zero [Zero F] [One F] (m : ℕ) (δ : F) (i : Fin m) :
    canonicalDiagVec m 0 δ i = 0 := by
  simp [canonicalDiagVec_def]

@[simp]
theorem canonicalDiagVec_one_zero [Zero F] [One F] {m : ℕ} (hm : 0 < m) (δ : F) :
    canonicalDiagVec m 1 δ ⟨0, hm⟩ = δ := by
  simp [canonicalDiagVec_def]

theorem canonicalDiagVec_eq_zero_of_le [Zero F] [One F] {m r : ℕ} (δ : F) {i : Fin m}
    (hi : r ≤ i) : canonicalDiagVec m r δ i = 0 := by
  have h1 : ¬ ((i : ℕ) + 1 < r) := by omega
  have h2 : ¬ ((i : ℕ) + 1 = r) := by omega
  simp [canonicalDiagVec_def, h1, h2]

theorem canonicalDiagVec_ne_zero_iff [Zero F] [One F] [NeZero (1 : F)] {m r : ℕ} {δ : F}
    (hδ : δ ≠ 0) (i : Fin m) :
    canonicalDiagVec m r δ i ≠ 0 ↔ (i : ℕ) < r := by
  rw [canonicalDiagVec_def]
  split_ifs with h1 h2
  · simp [one_ne_zero]; omega
  · simp [hδ]; omega
  · simp; omega

theorem rank_diagonal_canonicalDiagVec [Field F] {m r : ℕ} (hr : r ≤ m) {δ : F} (hδ : δ ≠ 0) :
    (diagonal (canonicalDiagVec m r δ)).rank = r := by
  classical
  rw [rank_diagonal]
  have heq : {i : Fin m // canonicalDiagVec m r δ i ≠ 0} ≃ Fin r :=
    { toFun := fun i ↦ ⟨i.1, (canonicalDiagVec_ne_zero_iff hδ i.1).mp i.2⟩
      invFun := fun j ↦ ⟨⟨j, lt_of_lt_of_le j.2 hr⟩,
        (canonicalDiagVec_ne_zero_iff hδ ⟨j, lt_of_lt_of_le j.2 hr⟩).mpr j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

private lemma sum_eq_add_of_eq_zero {m : ℕ} [AddCommMonoid F] (f : Fin m → F)
    {i j : Fin m} (hij : i ≠ j) (hf : ∀ k : Fin m, k ≠ i → k ≠ j → f k = 0) :
    ∑ k : Fin m, f k = f i + f j := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase i) f hj, Finset.sum_eq_zero, add_zero]
  intro k hk
  have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
  have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  exact hf k hk2 hk1

private noncomputable def twoCoordUnitMatrix [CommRing F] {m : ℕ} (i j : Fin m)
    (a b x y : F) : Matrix (Fin m) (Fin m) F :=
  of fun r c ↦
    if r = i then (if c = i then x else if c = j then -b * y else 0)
    else if r = j then (if c = i then y else if c = j then a * x else 0)
    else if r = c then 1 else 0

private lemma isUnit_twoCoordUnitMatrix [Field F] {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    {a b x y : F} (hxy : a * x ^ 2 + b * y ^ 2 = 1) :
    IsUnit (twoCoordUnitMatrix i j a b x y) := by
  classical
  let U := twoCoordUnitMatrix i j a b x y
  let V := of (fun r c : Fin m ↦
    if r = i then (if c = i then a * x else if c = j then b * y else 0)
    else if r = j then (if c = i then -y else if c = j then x else 0)
    else if r = c then 1 else 0)
  have hU_i : ∀ c, U i c = if c = i then x else if c = j then -b * y else 0 :=
    fun c ↦ by simp [U, twoCoordUnitMatrix]
  have hU_j : ∀ c, U j c = if c = i then y else if c = j then a * x else 0 :=
    fun c ↦ by simp [U, twoCoordUnitMatrix, hij.symm]
  have hU_o : ∀ r c, r ≠ i → r ≠ j → U r c = if r = c then 1 else 0 :=
    fun r c hri hrj ↦ by simp [U, twoCoordUnitMatrix, hri, hrj]
  have hV_i : ∀ c, V i c = if c = i then a * x else if c = j then b * y else 0 :=
    fun c ↦ by simp [V]
  have hV_j : ∀ c, V j c = if c = i then -y else if c = j then x else 0 :=
    fun c ↦ by simp [V, hij.symm]
  have hV_o : ∀ r c, r ≠ i → r ≠ j → V r c = if r = c then 1 else 0 :=
    fun r c hri hrj ↦ by simp [V, hri, hrj]
  have hVU : V * U = 1 := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hri : r = i
    · rw [hri, sum_eq_add_of_eq_zero _ hij
        (fun k hki hkj ↦ by simp [hV_i, hki, hkj])]
      rw [hV_i i, hV_i j, hU_i c, hU_j c]
      by_cases hci : c = i
      · simp [hci, hij.symm, Matrix.one_apply]
        linear_combination hxy
      · by_cases hcj : c = j
        · simp [hcj, hij, hij.symm]
          ring
        · simp [hci, hcj, Ne.symm hci]
    · by_cases hrj : r = j
      · rw [hrj, sum_eq_add_of_eq_zero _ hij
          (fun k hki hkj ↦ by simp [hV_j, hki, hkj])]
        rw [hV_j i, hV_j j, hU_i c, hU_j c]
        by_cases hci : c = i
        · simp [hci, hij.symm]
          ring
        · by_cases hcj : c = j
          · simp [hcj, hij.symm, Matrix.one_apply]
            linear_combination hxy
          · simp [hci, hcj, Ne.symm hcj]
      · rw [Finset.sum_eq_single r
          (fun k _ hkr ↦ by simp [hV_o r k hri hrj, hkr.symm])
          (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
        rw [hV_o r r hri hrj, hU_o r c hri hrj, Matrix.one_apply]
        simp
  have hUV : U * V = 1 := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hri : r = i
    · rw [hri, sum_eq_add_of_eq_zero _ hij
        (fun k hki hkj ↦ by simp [hU_i, hki, hkj])]
      rw [hU_i i, hU_i j, hV_i c, hV_j c]
      by_cases hci : c = i
      · simp [hci, hij.symm, Matrix.one_apply]
        linear_combination hxy
      · by_cases hcj : c = j
        · simp [hcj, hij, hij.symm]
          ring
        · simp [hci, hcj, Ne.symm hci]
    · by_cases hrj : r = j
      · rw [hrj, sum_eq_add_of_eq_zero _ hij
          (fun k hki hkj ↦ by simp [hU_j, hki, hkj])]
        rw [hU_j i, hU_j j, hV_i c, hV_j c]
        by_cases hci : c = i
        · simp [hci, hij.symm]
          ring
        · by_cases hcj : c = j
          · simp [hcj, hij.symm, Matrix.one_apply]
            linear_combination hxy
          · simp [hci, hcj, Ne.symm hcj]
      · rw [Finset.sum_eq_single r
          (fun k _ hkr ↦ by simp [hU_o r k hri hrj, hkr.symm])
          (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
        rw [hU_o r r hri hrj, hV_o r c hri hrj, Matrix.one_apply]
        simp
  exact ⟨⟨U, V, hUV, hVU⟩, rfl⟩

private lemma twoCoordUnitMatrix_congr_diagonal [CommRing F] {m : ℕ} {i j : Fin m}
    (hij : i ≠ j) (d : Fin m → F) {x y : F} (hxy : d i * x ^ 2 + d j * y ^ 2 = 1) :
    (twoCoordUnitMatrix i j (d i) (d j) x y)ᵀ * diagonal d *
        twoCoordUnitMatrix i j (d i) (d j) x y =
      diagonal (Function.update (Function.update d i 1) j (d i * d j)) := by
  classical
  let U := twoCoordUnitMatrix i j (d i) (d j) x y
  have hU_i : ∀ c, U i c = if c = i then x else if c = j then -d j * y else 0 :=
    fun c ↦ by simp [U, twoCoordUnitMatrix]
  have hU_j : ∀ c, U j c = if c = i then y else if c = j then d i * x else 0 :=
    fun c ↦ by simp [U, twoCoordUnitMatrix, hij.symm]
  have hU_o : ∀ r c, r ≠ i → r ≠ j → U r c = if r = c then 1 else 0 :=
    fun r c hri hrj ↦ by simp [U, twoCoordUnitMatrix, hri, hrj]
  ext r c
  rw [Matrix.mul_apply]
  have hform : (∑ x_1 : Fin m, (Uᵀ * diagonal d) r x_1 * U x_1 c) =
      ∑ l : Fin m, d l * U l r * U l c := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_apply]
    simp only [transpose_apply, diagonal_apply]
    rw [Finset.sum_eq_single l
      (fun k _ hkl ↦ by simp [hkl])
      (fun hl ↦ (hl (Finset.mem_univ l)).elim)]
    simp [mul_comm, mul_assoc]
  rw [hform]
  by_cases hri : r = i
  · rw [hri, sum_eq_add_of_eq_zero _ hij
      (fun k hki hkj ↦ by simp [hU_o k i hki hkj, hki])]
    rw [hU_i i, hU_j i]
    by_cases hci : c = i
    · rw [hci, hU_i i, hU_j i]
      simp [hij]
      linear_combination hxy
    · by_cases hcj : c = j
      · rw [hcj, hU_i j, hU_j j]
        simp [hij, hij.symm]
        ring
      · rw [hU_i c, hU_j c]
        simp [hci, hcj, Ne.symm hci]
  · by_cases hrj : r = j
    · rw [hrj, sum_eq_add_of_eq_zero _ hij
        (fun k hki hkj ↦ by simp [hU_o k j hki hkj, hkj])]
      rw [hU_i j, hU_j j]
      by_cases hci : c = i
      · rw [hci, hU_i i, hU_j i]
        simp [hij.symm]
        ring
      · by_cases hcj : c = j
        · rw [hcj, hU_i j, hU_j j]
          simp [hij.symm]
          linear_combination d i * d j * hxy
        · rw [hU_i c, hU_j c]
          simp [hci, hcj, Ne.symm hcj]
    · rw [Finset.sum_eq_single r
        (fun k _ hkr ↦ by
          by_cases hki : k = i
          · simp [hki, hU_i r, hri, hrj]
          · by_cases hkj : k = j
            · simp [hkj, hU_j r, hri, hrj]
            · simp [hU_o k r hki hkj, hkr])
        (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
      rw [hU_o r r hri hrj]
      by_cases hrc : r = c
      · rw [hrc, hU_o c c (hrc ▸ hri) (hrc ▸ hrj)]
        simp [hrc ▸ hri, hrc ▸ hrj]
      · rw [hU_o r c hri hrj]
        simp [hrc]

private lemma congr_diagonal_prefix_ones [Field F] [Finite F] [Invertible (2 : F)]
    {m : ℕ} : ∀ (k r : ℕ), k + 1 ≤ r → r ≤ m → ∀ (d : Fin m → F),
      (∀ i : Fin m, (i : ℕ) < r → d i ≠ 0) →
      (∀ i : Fin m, (i : ℕ) < k → d i = 1) →
      (∀ i : Fin m, r ≤ (i : ℕ) → d i = 0) →
      ∃ (P : Matrix (Fin m) (Fin m) F) (δ : F), δ ≠ 0 ∧ IsUnit P ∧
        Pᵀ * diagonal d * P = diagonal (canonicalDiagVec m r δ) := by
  suffices h : ∀ (rem k r : ℕ), k + 1 + rem = r → r ≤ m → ∀ (d : Fin m → F),
      (∀ i : Fin m, (i : ℕ) < r → d i ≠ 0) →
      (∀ i : Fin m, (i : ℕ) < k → d i = 1) →
      (∀ i : Fin m, r ≤ (i : ℕ) → d i = 0) →
      ∃ (P : Matrix (Fin m) (Fin m) F) (δ : F), δ ≠ 0 ∧ IsUnit P ∧
        Pᵀ * diagonal d * P = diagonal (canonicalDiagVec m r δ) by
    intro k r hk hr d hnz hones hzero
    exact h (r - 1 - k) k r (by omega) hr d hnz hones hzero
  intro rem
  induction rem with
  | zero =>
    intro k r hkr hr d hnz hones hzero
    have hk_eq : k + 1 = r := by omega
    refine ⟨1, d ⟨k, by omega⟩, hnz ⟨k, by omega⟩ (by simp; omega), isUnit_one, ?_⟩
    simp only [transpose_one, one_mul, mul_one]
    congr 1
    ext i
    rw [canonicalDiagVec_def]
    by_cases h1 : (i : ℕ) + 1 < r
    · simp [h1, hones i (by omega)]
    · by_cases h2 : (i : ℕ) + 1 = r
      · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi_eq]
        simp [hk_eq]
      · have hi_ge : r ≤ (i : ℕ) := by omega
        simp [h1, h2, hzero i hi_ge]
  | succ rem ih =>
    intro k r hkr hr d hnz hones hzero
    let i₀ : Fin m := ⟨k, by omega⟩
    let j₀ : Fin m := ⟨k + 1, by omega⟩
    have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
    have hdi : d i₀ ≠ 0 := hnz i₀ (by simp [i₀]; omega)
    have hdj : d j₀ ≠ 0 := hnz j₀ (by simp [j₀]; omega)
    obtain ⟨x, y, hxy⟩ := exists_mul_sq_add_mul_sq_eq_one hdi hdj
    let U := twoCoordUnitMatrix i₀ j₀ (d i₀) (d j₀) x y
    have hU : IsUnit U := isUnit_twoCoordUnitMatrix hij hxy
    let d' := Function.update (Function.update d i₀ 1) j₀ (d i₀ * d j₀)
    have hcongr : Uᵀ * diagonal d * U = diagonal d' :=
      twoCoordUnitMatrix_congr_diagonal hij d hxy
    have hnz' : ∀ i : Fin m, (i : ℕ) < r → d' i ≠ 0 := by
      intro i hi
      by_cases h1 : i = j₀
      · subst h1; simp [d', mul_ne_zero hdi hdj]
      · by_cases h2 : i = i₀
        · subst h2; simp [d', hij]
        · simp [d', h1, h2, hnz i hi]
    have hones' : ∀ i : Fin m, (i : ℕ) < k + 1 → d' i = 1 := by
      intro i hi
      have hne_j : i ≠ j₀ := by simp [j₀, Fin.ext_iff]; omega
      by_cases h2 : i = i₀
      · subst h2; simp [d', hij]
      · simp [d', hne_j, h2, hones i (by
          have hi0 : (i : ℕ) ≠ k := fun h ↦ h2 (Fin.ext h)
          omega)]
    have hzero' : ∀ i : Fin m, r ≤ (i : ℕ) → d' i = 0 := by
      intro i hi
      have hne_j : i ≠ j₀ := by simp [j₀, Fin.ext_iff]; omega
      have hne_i : i ≠ i₀ := by simp [i₀, Fin.ext_iff]; omega
      simp [d', hne_j, hne_i, hzero i hi]
    obtain ⟨P', δ, hδ, hP', hP'eq⟩ := ih (k + 1) r (by omega) hr d' hnz' hones' hzero'
    refine ⟨U * P', δ, hδ, hU.mul hP', ?_⟩
    calc
      (U * P')ᵀ * diagonal d * (U * P')
          = P'ᵀ * (Uᵀ * diagonal d * U) * P' := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = P'ᵀ * diagonal d' * P' := by rw [hcongr]
      _ = diagonal (canonicalDiagVec m r δ) := hP'eq

private lemma congr_permMatrix_diagonal [CommRing F] {m : ℕ} (σ : Equiv.Perm (Fin m))
    (d : Fin m → F) :
    let Q : Matrix (Fin m) (Fin m) F := of fun i j ↦ if σ i = j then 1 else 0
    IsUnit Q ∧ Qᵀ * diagonal d * Q = diagonal (fun i ↦ d (σ.symm i)) := by
  classical
  let Q : Matrix (Fin m) (Fin m) F := of fun i j ↦ if σ i = j then 1 else 0
  let R : Matrix (Fin m) (Fin m) F := of fun i j ↦ if σ.symm i = j then 1 else 0
  have hQR : Q * R = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ i)
      (fun k _ hk ↦ by simp [Q, hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Q, R, σ.symm_apply_apply, Matrix.one_apply, eq_comm]
  have hRQ : R * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ.symm i)
      (fun k _ hk ↦ by simp [R, hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Q, R, σ.apply_symm_apply, Matrix.one_apply, eq_comm]
  refine ⟨⟨⟨Q, R, hQR, hRQ⟩, rfl⟩, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hrow : ∀ l : Fin m, (Qᵀ * diagonal d) i l = (if σ l = i then 1 else 0) * d l := by
    intro l
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single l
      (fun k _ hk ↦ by simp [hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Q]
  have hform : (∑ x : Fin m, (Qᵀ * diagonal d) i x * Q x j) =
      ∑ x : Fin m, (if σ x = i then (1 : F) else 0) * d x * Q x j := by
    refine Finset.sum_congr rfl fun x _ ↦ by rw [hrow x]
  rw [hform]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (σ.symm i)
      (fun k _ hk ↦ by
        have : σ k ≠ i := fun h ↦ hk (by simpa [h] using (σ.symm_apply_apply k).symm)
        simp [this])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Q, σ.apply_symm_apply]
  · have hzero : ∀ k : Fin m, (if σ k = i then (1 : F) else 0) * d k * Q k j = 0 := by
      intro k
      by_cases hk : σ k = i
      · have hkj : σ k ≠ j := hk.symm ▸ hij
        have hQ0 : Q k j = 0 := by simp [Q, hkj]
        rw [hQ0, mul_zero]
      · simp [hk]
    rw [Finset.sum_eq_zero (fun k _ ↦ hzero k)]
    simp [hij]

/-- **Congruence normal form over an odd finite field**: every symmetric `m × m` matrix `A` of
rank `r` over an odd finite field is congruent to `diag(1, ..., 1, δ, 0, ..., 0)` with `δ ≠ 0`.
-/
theorem IsSymm.exists_isUnit_congr_canonicalDiag [Field F] [Finite F] [Invertible (2 : F)]
    {m : ℕ} {A : Matrix (Fin m) (Fin m) F} (hA : A.IsSymm) :
    ∃ (P : Matrix (Fin m) (Fin m) F) (δ : F), δ ≠ 0 ∧ IsUnit P ∧
      Pᵀ * A * P = diagonal (canonicalDiagVec m A.rank δ) := by
  classical
  obtain ⟨P₀, d, hP₀, hD⟩ := hA.exists_isUnit_transpose_mul_mul_eq_diagonal
  have hP₀t : IsUnit P₀ᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _).mp hP₀
  have hrank : A.rank = Fintype.card {i : Fin m // d i ≠ 0} := by
    have hA_eq : (P₀ᵀ * A * P₀).rank = A.rank := by
      rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hP₀),
        rank_mul_eq_right_of_isUnit_det _ _ hP₀t]
    rw [← hA_eq, hD, rank_diagonal]
  by_cases hr0 : A.rank = 0
  · have hd0 : d = 0 := by
      ext i
      by_contra hi
      have hpos : 0 < Fintype.card {i : Fin m // d i ≠ 0} :=
        Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
      omega
    refine ⟨1, 1, one_ne_zero, isUnit_one, ?_⟩
    have h1 : P₀ᵀ * A * P₀ = 0 := by rw [hD, hd0]; ext i j; simp
    have hA0 : A = 0 := by
      rcases hP₀ with ⟨u₀, rfl⟩
      let Q₀ : Matrix (Fin m) (Fin m) F := (u₀⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ)
      have hL : Q₀ᵀ * (u₀ : Matrix _ _ _)ᵀ = 1 := by
        rw [← transpose_mul, show (u₀ : Matrix _ _ _) * Q₀ = 1 from Units.mul_inv u₀, transpose_one]
      have hR : (u₀ : Matrix _ _ _) * Q₀ = 1 := Units.mul_inv u₀
      calc
        A = 1 * A * 1 := by simp
        _ = (Q₀ᵀ * (u₀ : Matrix _ _ _)ᵀ) * A * ((u₀ : Matrix _ _ _) * Q₀) := by rw [hL, hR]
        _ = Q₀ᵀ * ((u₀ : Matrix _ _ _)ᵀ * A * (u₀ : Matrix _ _ _)) * Q₀ := by
          simp only [Matrix.mul_assoc]
        _ = Q₀ᵀ * 0 * Q₀ := by rw [h1]
        _ = 0 := by simp
    rw [hr0, hA0]
    ext i j
    simp [Matrix.diagonal]
  · have hr_pos : 1 ≤ A.rank := Nat.one_le_iff_ne_zero.mpr hr0
    have hr_le : A.rank ≤ m := by simpa using A.rank_le_width
    have hcard_nz : Fintype.card {i : Fin m // d i ≠ 0} =
        Fintype.card {j : Fin m // (j : ℕ) < A.rank} := by
      rw [← hrank]
      have heq : {j : Fin m // (j : ℕ) < A.rank} ≃ Fin A.rank :=
        { toFun := fun j ↦ ⟨j.1, j.2⟩
          invFun := fun k ↦ ⟨⟨k, lt_of_lt_of_le k.2 hr_le⟩, k.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_fin]
    have hcard_z : Fintype.card {i : Fin m // ¬ (d i ≠ 0)} =
        Fintype.card {j : Fin m // ¬ ((j : ℕ) < A.rank)} := by
      have h1 := Fintype.card_subtype_compl (fun i : Fin m ↦ d i ≠ 0)
      have h2 := Fintype.card_subtype_compl (fun j : Fin m ↦ (j : ℕ) < A.rank)
      omega
    let e_nz : {i : Fin m // d i ≠ 0} ≃ {j : Fin m // (j : ℕ) < A.rank} :=
      Fintype.equivOfCardEq hcard_nz
    let e_z : {i : Fin m // ¬ (d i ≠ 0)} ≃ {j : Fin m // ¬ ((j : ℕ) < A.rank)} :=
      Fintype.equivOfCardEq hcard_z
    let σ : Equiv.Perm (Fin m) :=
      ((Equiv.sumCompl (fun i : Fin m ↦ d i ≠ 0)).symm.trans (Equiv.sumCongr e_nz e_z)).trans
        (Equiv.sumCompl (fun j : Fin m ↦ (j : ℕ) < A.rank))
    obtain ⟨hQ, hQd⟩ := congr_permMatrix_diagonal (F := F) σ d
    let Q : Matrix (Fin m) (Fin m) F := of fun i j ↦ if σ i = j then 1 else 0
    have hσ_nz : ∀ j : Fin m, (j : ℕ) < A.rank → d (σ.symm j) ≠ 0 := by
      intro j hj
      have h1 : (Equiv.sumCompl (fun k : Fin m ↦ (k : ℕ) < A.rank)).symm j =
          Sum.inl ⟨j, hj⟩ := by
        rw [Equiv.symm_apply_eq]
        rfl
      have h2 : σ.symm j = (e_nz.symm ⟨j, hj⟩).1 := by simp [σ, h1]
      rw [h2]
      exact (e_nz.symm ⟨j, hj⟩).2
    have hσ_z : ∀ j : Fin m, A.rank ≤ (j : ℕ) → d (σ.symm j) = 0 := by
      intro j hj
      have hj' : ¬ ((j : ℕ) < A.rank) := by omega
      have h1 : (Equiv.sumCompl (fun k : Fin m ↦ (k : ℕ) < A.rank)).symm j =
          Sum.inr ⟨j, hj'⟩ := by
        rw [Equiv.symm_apply_eq]
        rfl
      have h2 : σ.symm j = (e_z.symm ⟨j, hj'⟩).1 := by simp [σ, h1]
      rw [h2]
      by_contra hne
      exact (e_z.symm ⟨j, hj'⟩).2 hne
    obtain ⟨P₁, δ, hδ, hP₁, hP₁eq⟩ := congr_diagonal_prefix_ones 0 A.rank hr_pos hr_le
      (fun j ↦ d (σ.symm j)) hσ_nz (fun i hi ↦ (Nat.not_lt_zero _ hi).elim) hσ_z
    refine ⟨P₀ * Q * P₁, δ, hδ, (hP₀.mul hQ).mul hP₁, ?_⟩
    calc
      (P₀ * Q * P₁)ᵀ * A * (P₀ * Q * P₁)
          = P₁ᵀ * (Qᵀ * (P₀ᵀ * A * P₀) * Q) * P₁ := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = P₁ᵀ * (Qᵀ * diagonal d * Q) * P₁ := by rw [hD]
      _ = P₁ᵀ * diagonal (fun j ↦ d (σ.symm j)) * P₁ := by
        have hQd' : Qᵀ * diagonal d * Q = diagonal (fun j ↦ d (σ.symm j)) := hQd
        rw [hQd']
      _ = diagonal (canonicalDiagVec m A.rank δ) := hP₁eq

end CanonicalDiagCongruence

section CongruenceAndUniqueness

variable {F : Type*}

private lemma isUnit_congr_inv [CommRing F] {n : Type*} [Fintype n] [DecidableEq n]
    {A B P : Matrix n n F} (hP : IsUnit P) (h : Pᵀ * A * P = B) :
    ∃ Q : Matrix n n F, IsUnit Q ∧ Qᵀ * B * Q = A := by
  obtain ⟨u, rfl⟩ := hP
  let Q : Matrix n n F := (u⁻¹ : (Matrix n n F)ˣ)
  have hQ : IsUnit Q := u⁻¹.isUnit
  have hL : Qᵀ * (u : Matrix n n F)ᵀ = 1 := by
    rw [← transpose_mul, show (u : Matrix n n F) * Q = 1 from Units.mul_inv u, transpose_one]
  have hR : (u : Matrix n n F) * Q = 1 := Units.mul_inv u
  refine ⟨Q, hQ, ?_⟩
  calc
    Qᵀ * B * Q = Qᵀ * ((u : Matrix n n F)ᵀ * A * (u : Matrix n n F)) * Q := by rw [← h]
    _ = (Qᵀ * (u : Matrix n n F)ᵀ) * A * ((u : Matrix n n F) * Q) := by
      simp only [Matrix.mul_assoc]
    _ = A := by rw [hL, hR, one_mul, mul_one]

private lemma isSymm_congr [CommSemiring F] {n : Type*} [Fintype n] {A P : Matrix n n F}
    (hA : A.IsSymm) : (Pᵀ * A * P).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Invertible congruence preserves matrix rank. -/
theorem rank_congr_of_isUnit [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n F} (hP : IsUnit P) : (Pᵀ * A * P).rank = A.rank := by
  have hPt : IsUnit Pᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _).mp hP
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hP),
    rank_mul_eq_right_of_isUnit_det _ _ hPt]

/-- Top-left `r × r` block extraction commutes with congruence when `M` vanishes outside the
top-left `r × r` block. -/
theorem submatrix_congr_eq_of_eq_zero_of_le [CommRing F] {m r : ℕ} (hr : r ≤ m)
    {M P : Matrix (Fin m) (Fin m) F}
    (hM : ∀ i j : Fin m, r ≤ (i : ℕ) ∨ r ≤ (j : ℕ) → M i j = 0) :
    (Pᵀ * M * P).submatrix (Fin.castLE hr) (Fin.castLE hr) =
      (P.submatrix (Fin.castLE hr) (Fin.castLE hr))ᵀ *
        (M.submatrix (Fin.castLE hr) (Fin.castLE hr)) *
        (P.submatrix (Fin.castLE hr) (Fin.castLE hr)) := by
  classical
  have hsum : ∀ f : Fin m → F, (∀ k : Fin m, r ≤ (k : ℕ) → f k = 0) →
      ∑ k : Fin m, f k = ∑ k : Fin r, f (Fin.castLE hr k) := by
    intro f hf
    have hfilt : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < r), f k =
        ∑ k : Fin m, f k :=
      Finset.sum_filter_of_ne fun k _ hk ↦ by_contra fun h ↦ hk (hf k (Nat.not_lt.mp h))
    rw [← hfilt]
    symm
    refine Finset.sum_bij (fun (k : Fin r) _ ↦ Fin.castLE hr k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, transpose_apply]
  rw [hsum _ (fun k hk ↦ by
    have hz : (∑ l : Fin m, P l (Fin.castLE hr i) * M l k) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [hM l k (Or.inr hk)]
    simp [hz])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [hsum _ (fun l hl ↦ by simp [hM l (Fin.castLE hr k) (Or.inl hl)])]

/-- Determinant of the top-left `r × r` submatrix of `diagonal (canonicalDiagVec m r δ)` for
`0 < r`. -/
theorem det_submatrix_diagonal_canonicalDiagVec [CommRing F] {m r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ m) (δ : F) :
    ((diagonal (canonicalDiagVec m r δ)).submatrix (Fin.castLE hr) (Fin.castLE hr)).det = δ := by
  classical
  have hdiag : (diagonal (canonicalDiagVec m r δ)).submatrix (Fin.castLE hr) (Fin.castLE hr) =
      diagonal fun i : Fin r ↦ canonicalDiagVec m r δ (Fin.castLE hr i) := by
    ext i j; simp [diagonal_apply, Fin.ext_iff]
  rw [hdiag, det_diagonal]
  let ilast : Fin r := ⟨r - 1, Nat.sub_lt hr0 zero_lt_one⟩
  rw [Finset.prod_eq_single ilast]
  · have h2 : (ilast : ℕ) + 1 = r := by simp [ilast]; omega
    rw [canonicalDiagVec_def, Fin.val_castLE, h2]
    simp
  · intro i _ hi
    have hne : (i : ℕ) ≠ r - 1 := fun h ↦ hi (Fin.ext h)
    have hlt : (i : ℕ) + 1 < r := by omega
    simp [canonicalDiagVec_def, hlt]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- If `M` is supported on the top-left `r × r` block and `Pᵀ * M * P` equals
`diagonal (canonicalDiagVec m r δ)` (`0 < r`), then `δ` differs from the top-left `r × r`
determinant of `M` by a square factor. -/
theorem exists_sq_mul_det_eq_of_congr_canonicalDiag [CommRing F] {m r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ m) {M P : Matrix (Fin m) (Fin m) F}
    (hM : ∀ i j : Fin m, r ≤ (i : ℕ) ∨ r ≤ (j : ℕ) → M i j = 0) {δ : F}
    (hcongr : Pᵀ * M * P = diagonal (canonicalDiagVec m r δ)) :
    ∃ c : F, c ^ 2 * (M.submatrix (Fin.castLE hr) (Fin.castLE hr)).det = δ := by
  let P₁₁ := P.submatrix (Fin.castLE hr) (Fin.castLE hr)
  let M₁₁ := M.submatrix (Fin.castLE hr) (Fin.castLE hr)
  have hsub : P₁₁ᵀ * M₁₁ * P₁₁ =
      (diagonal (canonicalDiagVec m r δ)).submatrix (Fin.castLE hr) (Fin.castLE hr) := by
    rw [← submatrix_congr_eq_of_eq_zero_of_le hr hM, hcongr]
  have hdet := congrArg Matrix.det hsub
  rw [det_mul, det_mul, det_transpose, det_submatrix_diagonal_canonicalDiagVec hr0 hr] at hdet
  exact ⟨P₁₁.det, by linear_combination hdet⟩

/-- **Square-class invariance under canonical diagonalization**: for `0 < r ≤ m`, if
`diagonal (canonicalDiagVec m r δ₁)` and `diagonal (canonicalDiagVec m r δ₂)` are congruent,
then `δ₁ * δ₂` is a square. -/
theorem isSquare_mul_of_congr_canonicalDiag [CommRing F] {m r : ℕ} (hr0 : 0 < r) (hr : r ≤ m)
    {P : Matrix (Fin m) (Fin m) F} {δ₁ δ₂ : F}
    (hcongr : Pᵀ * diagonal (canonicalDiagVec m r δ₁) * P =
      diagonal (canonicalDiagVec m r δ₂)) :
    IsSquare (δ₁ * δ₂) := by
  have hsupp : ∀ i j : Fin m, r ≤ (i : ℕ) ∨ r ≤ (j : ℕ) →
      (diagonal (canonicalDiagVec m r δ₁)) i j = 0 := by
    intro i j hij
    by_cases heq : i = j
    · subst heq; simp [canonicalDiagVec_eq_zero_of_le δ₁ (hij.elim id id)]
    · simp [heq]
  obtain ⟨c, hc⟩ := exists_sq_mul_det_eq_of_congr_canonicalDiag hr0 hr hsupp hcongr
  rw [det_submatrix_diagonal_canonicalDiagVec hr0 hr] at hc
  refine ⟨c * δ₁, ?_⟩
  calc
    δ₁ * δ₂ = δ₁ * (c ^ 2 * δ₁) := by rw [hc]
    _ = (c * δ₁) * (c * δ₁) := by ring

/-- Congruence between `diagonal (canonicalDiagVec m r δ₁)` and `diagonal (canonicalDiagVec m r δ₂)`
with `δ₁ ≠ 0`, `δ₂ ≠ 0`, and `0 < r ≤ m` implies `IsSquare (a * δ₁) ↔ IsSquare (a * δ₂)` for all
`a : F`. -/
theorem isSquare_mul_iff_of_congr_canonicalDiag [Field F] {m r : ℕ} (hr0 : 0 < r) (hr : r ≤ m)
    {P : Matrix (Fin m) (Fin m) F} {δ₁ δ₂ : F} (hδ₁ : δ₁ ≠ 0) (hδ₂ : δ₂ ≠ 0)
    (hcongr : Pᵀ * diagonal (canonicalDiagVec m r δ₁) * P =
      diagonal (canonicalDiagVec m r δ₂)) (a : F) :
    IsSquare (a * δ₁) ↔ IsSquare (a * δ₂) := by
  have hsupp : ∀ i j : Fin m, r ≤ (i : ℕ) ∨ r ≤ (j : ℕ) →
      (diagonal (canonicalDiagVec m r δ₁)) i j = 0 := by
    intro i j hij
    by_cases heq : i = j
    · subst heq; simp [canonicalDiagVec_eq_zero_of_le δ₁ (hij.elim id id)]
    · simp [heq]
  obtain ⟨c, hc⟩ := exists_sq_mul_det_eq_of_congr_canonicalDiag hr0 hr hsupp hcongr
  rw [det_submatrix_diagonal_canonicalDiagVec hr0 hr] at hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0] at hc
    simp at hc
    exact hδ₂ hc.symm
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨c * x, ?_⟩
    calc
      a * δ₂ = c ^ 2 * (a * δ₁) := by rw [← hc]; ring
      _ = c ^ 2 * (x * x) := by rw [hx]
      _ = (c * x) * (c * x) := by ring
  · rintro ⟨y, hy⟩
    refine ⟨c⁻¹ * y, ?_⟩
    have hmul : a * δ₁ = (c⁻¹) ^ 2 * (a * δ₂) := by
      rw [← hc]; field_simp [hc0]
    calc
      a * δ₁ = (c⁻¹) ^ 2 * (a * δ₂) := hmul
      _ = (c⁻¹) ^ 2 * (y * y) := by rw [hy]
      _ = (c⁻¹ * y) * (c⁻¹ * y) := by ring

end CongruenceAndUniqueness

section TypeClassification

variable {F : Type*}

/-- A symmetric matrix `A` is of **parabolic type** when its rank is odd. -/
def IsParabolicSymm [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) : Prop :=
  A.IsSymm ∧ Odd A.rank

/-- Definitional equation for `Matrix.IsParabolicSymm`. -/
theorem isParabolicSymm_def [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) :
    IsParabolicSymm A ↔ A.IsSymm ∧ Odd A.rank := Iff.rfl

/-- A symmetric matrix `A` of even rank `2t` is of **hyperbolic type** when `A = 0` or every
canonical diagonalization `diag(1, ..., 1, δ, 0, ..., 0)` satisfies `IsSquare ((-1)^t * δ)`. -/
def IsHyperbolicSymm [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) : Prop :=
  A.IsSymm ∧ Even A.rank ∧
    ∀ P : Matrix (Fin m) (Fin m) F, ∀ δ : F, δ ≠ 0 → IsUnit P →
      Pᵀ * A * P = diagonal (canonicalDiagVec m A.rank δ) →
      A.rank = 0 ∨ IsSquare ((-1 : F) ^ (A.rank / 2) * δ)

/-- Definitional equation for `Matrix.IsHyperbolicSymm`. -/
theorem isHyperbolicSymm_def [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) :
    IsHyperbolicSymm A ↔
      A.IsSymm ∧ Even A.rank ∧
        ∀ P : Matrix (Fin m) (Fin m) F, ∀ δ : F, δ ≠ 0 → IsUnit P →
          Pᵀ * A * P = diagonal (canonicalDiagVec m A.rank δ) →
          A.rank = 0 ∨ IsSquare ((-1 : F) ^ (A.rank / 2) * δ) := Iff.rfl

/-- A symmetric matrix `A` of nonzero even rank `2t` is of **elliptic type** when every
canonical diagonalization `diag(1, ..., 1, δ, 0, ..., 0)` satisfies `¬ IsSquare ((-1)^t * δ)`. -/
def IsEllipticSymm [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) : Prop :=
  A.IsSymm ∧ Even A.rank ∧ A.rank ≠ 0 ∧
    ∀ P : Matrix (Fin m) (Fin m) F, ∀ δ : F, δ ≠ 0 → IsUnit P →
      Pᵀ * A * P = diagonal (canonicalDiagVec m A.rank δ) →
      ¬ IsSquare ((-1 : F) ^ (A.rank / 2) * δ)

/-- Definitional equation for `Matrix.IsEllipticSymm`. -/
theorem isEllipticSymm_def [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) :
    IsEllipticSymm A ↔
      A.IsSymm ∧ Even A.rank ∧ A.rank ≠ 0 ∧
        ∀ P : Matrix (Fin m) (Fin m) F, ∀ δ : F, δ ≠ 0 → IsUnit P →
          Pᵀ * A * P = diagonal (canonicalDiagVec m A.rank δ) →
          ¬ IsSquare ((-1 : F) ^ (A.rank / 2) * δ) := Iff.rfl

/-- The zero matrix is hyperbolic. -/
theorem isHyperbolicSymm_zero [Field F] {m : ℕ} :
    IsHyperbolicSymm (0 : Matrix (Fin m) (Fin m) F) := by
  refine ⟨isSymm_zero, by simp, fun _ _ _ _ _ ↦ Or.inl rank_zero⟩

/-- The zero matrix is not elliptic. -/
theorem not_isEllipticSymm_zero [Field F] {m : ℕ} :
    ¬ IsEllipticSymm (0 : Matrix (Fin m) (Fin m) F) := by
  rintro ⟨_, _, hne, _⟩
  exact hne rank_zero

theorem IsHyperbolicSymm.isSymm [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : IsHyperbolicSymm A) : A.IsSymm := h.1

theorem IsHyperbolicSymm.even_rank [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : IsHyperbolicSymm A) : Even A.rank := h.2.1

theorem IsEllipticSymm.isSymm [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : IsEllipticSymm A) : A.IsSymm := h.1

theorem IsEllipticSymm.even_rank [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : IsEllipticSymm A) : Even A.rank := h.2.1

theorem IsEllipticSymm.rank_ne_zero [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : IsEllipticSymm A) : A.rank ≠ 0 := h.2.2.1

theorem IsParabolicSymm.isSymm [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : IsParabolicSymm A) : A.IsSymm := h.1

theorem IsParabolicSymm.odd_rank [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : IsParabolicSymm A) : Odd A.rank := h.2

/-- A symmetric matrix of even rank over an odd finite field cannot be both hyperbolic and
elliptic. -/
theorem IsHyperbolicSymm.not_isEllipticSymm [Field F] [Finite F] [Invertible (2 : F)] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (h : IsHyperbolicSymm A) : ¬ IsEllipticSymm A := by
  intro he
  obtain ⟨P, δ, hδ, hP, hcongr⟩ := h.isSymm.exists_isUnit_congr_canonicalDiag
  rcases h.2.2 P δ hδ hP hcongr with hr0 | hsq
  · exact he.rank_ne_zero hr0
  · exact (he.2.2.2 P δ hδ hP hcongr) hsq

theorem IsHyperbolicSymm.not_isParabolicSymm [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : IsHyperbolicSymm A) : ¬ IsParabolicSymm A :=
  fun hp ↦ (Nat.not_odd_iff_even.mpr h.even_rank) hp.odd_rank

theorem IsEllipticSymm.not_isParabolicSymm [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (h : IsEllipticSymm A) : ¬ IsParabolicSymm A :=
  fun hp ↦ (Nat.not_odd_iff_even.mpr h.even_rank) hp.odd_rank

private lemma isSquare_iff_of_two_congr_canonicalDiag [Field F] {m : ℕ}
    {A P₀ P : Matrix (Fin m) (Fin m) F} (hr0 : A.rank ≠ 0) {δ₀ δ : F}
    (hδ₀ : δ₀ ≠ 0) (hδ : δ ≠ 0) (hP₀ : IsUnit P₀)
    (hcongr₀ : P₀ᵀ * A * P₀ = diagonal (canonicalDiagVec m A.rank δ₀))
    (hcongr : Pᵀ * A * P = diagonal (canonicalDiagVec m A.rank δ)) (a : F) :
    IsSquare (a * δ₀) ↔ IsSquare (a * δ) := by
  obtain ⟨Q₀, _, hQ₀⟩ := isUnit_congr_inv hP₀ hcongr₀
  have hQeq : (Q₀ * P)ᵀ * diagonal (canonicalDiagVec m A.rank δ₀) * (Q₀ * P) =
      diagonal (canonicalDiagVec m A.rank δ) := by
    calc
      (Q₀ * P)ᵀ * diagonal (canonicalDiagVec m A.rank δ₀) * (Q₀ * P)
          = Pᵀ * (Q₀ᵀ * diagonal (canonicalDiagVec m A.rank δ₀) * Q₀) * P := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * A * P := by rw [hQ₀]
      _ = diagonal (canonicalDiagVec m A.rank δ) := hcongr
  have hr0' : 0 < A.rank := Nat.pos_of_ne_zero hr0
  have hr_le : A.rank ≤ m := by simpa using A.rank_le_width
  exact isSquare_mul_iff_of_congr_canonicalDiag hr0' hr_le hδ₀ hδ hQeq a

/-- Existential characterization of `IsHyperbolicSymm`. -/
theorem isHyperbolicSymm_of_congr_canonicalDiag [Field F] {m : ℕ}
    {A P₀ : Matrix (Fin m) (Fin m) F} (hA : A.IsSymm) (hev : Even A.rank) {δ₀ : F}
    (hδ₀ : δ₀ ≠ 0) (hP₀ : IsUnit P₀)
    (hcongr₀ : P₀ᵀ * A * P₀ = diagonal (canonicalDiagVec m A.rank δ₀))
    (hsq₀ : IsSquare ((-1 : F) ^ (A.rank / 2) * δ₀)) :
    IsHyperbolicSymm A := by
  refine ⟨hA, hev, fun P δ hδ _ hcongr ↦ ?_⟩
  by_cases hr0 : A.rank = 0
  · exact Or.inl hr0
  · right
    exact (isSquare_iff_of_two_congr_canonicalDiag hr0 hδ₀ hδ hP₀ hcongr₀ hcongr
      ((-1 : F) ^ (A.rank / 2))).mp hsq₀

/-- Existential characterization of `IsEllipticSymm`. -/
theorem isEllipticSymm_of_congr_canonicalDiag [Field F] {m : ℕ}
    {A P₀ : Matrix (Fin m) (Fin m) F} (hA : A.IsSymm) (hev : Even A.rank) (hr0 : A.rank ≠ 0)
    {δ₀ : F} (hδ₀ : δ₀ ≠ 0) (hP₀ : IsUnit P₀)
    (hcongr₀ : P₀ᵀ * A * P₀ = diagonal (canonicalDiagVec m A.rank δ₀))
    (hnsq₀ : ¬ IsSquare ((-1 : F) ^ (A.rank / 2) * δ₀)) :
    IsEllipticSymm A := by
  refine ⟨hA, hev, hr0, fun P δ hδ _ hcongr hsq ↦ ?_⟩
  exact hnsq₀ ((isSquare_iff_of_two_congr_canonicalDiag hr0 hδ₀ hδ hP₀ hcongr₀ hcongr
    ((-1 : F) ^ (A.rank / 2))).mpr hsq)

/-- Every symmetric matrix of even rank over an odd finite field is either hyperbolic or
elliptic. -/
theorem isHyperbolicSymm_or_isEllipticSymm_of_even [Field F] [Finite F] [Invertible (2 : F)]
    {m : ℕ} {A : Matrix (Fin m) (Fin m) F} (hA : A.IsSymm) (hev : Even A.rank) :
    IsHyperbolicSymm A ∨ IsEllipticSymm A := by
  by_cases hr0 : A.rank = 0
  · left
    exact ⟨hA, hev, fun _ _ _ _ _ ↦ Or.inl hr0⟩
  · obtain ⟨P, δ, hδ, hP, hcongr⟩ := hA.exists_isUnit_congr_canonicalDiag
    by_cases hsq : IsSquare ((-1 : F) ^ (A.rank / 2) * δ)
    · left; exact isHyperbolicSymm_of_congr_canonicalDiag hA hev hδ hP hcongr hsq
    · right; exact isEllipticSymm_of_congr_canonicalDiag hA hev hr0 hδ hP hcongr hsq

/-- Over an odd finite field, an even-rank symmetric matrix is hyperbolic iff it is not
elliptic. -/
theorem isHyperbolicSymm_iff_not_isEllipticSymm [Field F] [Finite F] [Invertible (2 : F)]
    {m : ℕ} {A : Matrix (Fin m) (Fin m) F} (hA : A.IsSymm) (hev : Even A.rank) :
    IsHyperbolicSymm A ↔ ¬ IsEllipticSymm A :=
  ⟨fun h ↦ h.not_isEllipticSymm,
    fun hne ↦ (isHyperbolicSymm_or_isEllipticSymm_of_even hA hev).resolve_right hne⟩

/-- Trichotomy: every symmetric matrix over an odd finite field is hyperbolic, elliptic, or
parabolic. -/
theorem IsSymm.trichotomy [Field F] [Finite F] [Invertible (2 : F)] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (hA : A.IsSymm) :
    IsHyperbolicSymm A ∨ IsEllipticSymm A ∨ IsParabolicSymm A := by
  by_cases hev : Even A.rank
  · rcases isHyperbolicSymm_or_isEllipticSymm_of_even hA hev with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hA, Nat.not_even_iff_odd.mp hev⟩)

/-- Canonical diagonal matrix `diag(1, ..., 1, δ, 0, ..., 0)` of even rank `0 < r ≤ m` is
hyperbolic iff `(-1)^(r/2) * δ` is a square. -/
theorem isHyperbolicSymm_diagonal_canonicalDiagVec_iff [Field F] {m r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ m) (hev : Even r) {δ : F} (hδ : δ ≠ 0) :
    IsHyperbolicSymm (diagonal (canonicalDiagVec m r δ)) ↔ IsSquare ((-1 : F) ^ (r / 2) * δ) := by
  have hrank : (diagonal (canonicalDiagVec m r δ)).rank = r :=
    rank_diagonal_canonicalDiagVec hr hδ
  constructor
  · intro h
    have h1 := h.2.2 1 δ hδ isUnit_one (by rw [hrank]; simp)
    rw [hrank] at h1
    exact h1.resolve_left (Nat.ne_of_gt hr0)
  · intro hsq
    refine isHyperbolicSymm_of_congr_canonicalDiag (isSymm_diagonal _)
      (by simpa [hrank] using hev) hδ isUnit_one (by rw [hrank]; simp)
      (by simpa [hrank] using hsq)

/-- Canonical diagonal matrix `diag(1, ..., 1, δ, 0, ..., 0)` of even rank `0 < r ≤ m` is
elliptic iff `(-1)^(r/2) * δ` is a non-square. -/
theorem isEllipticSymm_diagonal_canonicalDiagVec_iff [Field F] [Finite F] [Invertible (2 : F)]
    {m r : ℕ} (hr0 : 0 < r) (hr : r ≤ m) (hev : Even r) {δ : F} (hδ : δ ≠ 0) :
    IsEllipticSymm (diagonal (canonicalDiagVec m r δ)) ↔
      ¬ IsSquare ((-1 : F) ^ (r / 2) * δ) := by
  have hsymm : (diagonal (canonicalDiagVec m r δ)).IsSymm := isSymm_diagonal _
  have hev' : Even (diagonal (canonicalDiagVec m r δ)).rank := by
    simpa [rank_diagonal_canonicalDiagVec hr hδ] using hev
  rw [← not_not (a := IsEllipticSymm _), ← isHyperbolicSymm_iff_not_isEllipticSymm hsymm hev']
  exact (isHyperbolicSymm_diagonal_canonicalDiagVec_iff hr0 hr hev hδ).not

/-- Invertible congruence preserves symmetry. -/
theorem isSymm_congr_iff [Field F] {m : ℕ} {A P : Matrix (Fin m) (Fin m) F} (hP : IsUnit P) :
    (Pᵀ * A * P).IsSymm ↔ A.IsSymm := by
  constructor
  · intro h
    obtain ⟨Q, _, hQ⟩ := isUnit_congr_inv hP rfl
    have h1 := isSymm_congr h (P := Q)
    rwa [hQ] at h1
  · exact isSymm_congr

/-- Invertible congruence preserves parabolic type. -/
theorem isParabolicSymm_congr_iff [Field F] {m : ℕ} {A P : Matrix (Fin m) (Fin m) F}
    (hP : IsUnit P) : IsParabolicSymm (Pᵀ * A * P) ↔ IsParabolicSymm A := by
  simp only [isParabolicSymm_def, isSymm_congr_iff hP, rank_congr_of_isUnit hP]

/-- Invertible congruence preserves hyperbolic type. -/
theorem isHyperbolicSymm_congr_iff [Field F] {m : ℕ} {A P : Matrix (Fin m) (Fin m) F}
    (hP : IsUnit P) : IsHyperbolicSymm (Pᵀ * A * P) ↔ IsHyperbolicSymm A := by
  obtain ⟨Q, hQ, hQinv⟩ := isUnit_congr_inv hP rfl
  constructor
  · intro h
    refine ⟨(isSymm_congr_iff hP).mp h.isSymm,
      by simpa [rank_congr_of_isUnit hP] using h.even_rank, fun R δ hδ hR hcongr ↦ ?_⟩
    have hcongr' : (Q * R)ᵀ * (Pᵀ * A * P) * (Q * R) =
        diagonal (canonicalDiagVec m (Pᵀ * A * P).rank δ) := by
      rw [rank_congr_of_isUnit hP]
      calc
        (Q * R)ᵀ * (Pᵀ * A * P) * (Q * R)
            = Rᵀ * (Qᵀ * (Pᵀ * A * P) * Q) * R := by
          simp only [transpose_mul, Matrix.mul_assoc]
        _ = Rᵀ * A * R := by rw [hQinv]
        _ = diagonal (canonicalDiagVec m A.rank δ) := hcongr
    simpa [rank_congr_of_isUnit hP] using h.2.2 (Q * R) δ hδ (hQ.mul hR) hcongr'
  · intro h
    refine ⟨isSymm_congr h.isSymm, by simpa [rank_congr_of_isUnit hP] using h.even_rank,
      fun R δ hδ hR hcongr ↦ ?_⟩
    rw [rank_congr_of_isUnit hP] at hcongr ⊢
    exact h.2.2 (P * R) δ hδ (hP.mul hR) (by simpa [transpose_mul, Matrix.mul_assoc] using hcongr)

/-- Invertible congruence preserves elliptic type. -/
theorem isEllipticSymm_congr_iff [Field F] {m : ℕ} {A P : Matrix (Fin m) (Fin m) F}
    (hP : IsUnit P) : IsEllipticSymm (Pᵀ * A * P) ↔ IsEllipticSymm A := by
  obtain ⟨Q, hQ, hQinv⟩ := isUnit_congr_inv hP rfl
  constructor
  · intro h
    refine ⟨(isSymm_congr_iff hP).mp h.isSymm,
      by simpa [rank_congr_of_isUnit hP] using h.even_rank,
      by simpa [rank_congr_of_isUnit hP] using h.rank_ne_zero, fun R δ hδ hR hcongr ↦ ?_⟩
    have hcongr' : (Q * R)ᵀ * (Pᵀ * A * P) * (Q * R) =
        diagonal (canonicalDiagVec m (Pᵀ * A * P).rank δ) := by
      rw [rank_congr_of_isUnit hP]
      calc
        (Q * R)ᵀ * (Pᵀ * A * P) * (Q * R)
            = Rᵀ * (Qᵀ * (Pᵀ * A * P) * Q) * R := by
          simp only [transpose_mul, Matrix.mul_assoc]
        _ = Rᵀ * A * R := by rw [hQinv]
        _ = diagonal (canonicalDiagVec m A.rank δ) := hcongr
    simpa [rank_congr_of_isUnit hP] using h.2.2.2 (Q * R) δ hδ (hQ.mul hR) hcongr'
  · intro h
    refine ⟨isSymm_congr h.isSymm, by simpa [rank_congr_of_isUnit hP] using h.even_rank,
      by simpa [rank_congr_of_isUnit hP] using h.rank_ne_zero, fun R δ hδ hR hcongr ↦ ?_⟩
    rw [rank_congr_of_isUnit hP] at hcongr ⊢
    exact h.2.2.2 (P * R) δ hδ (hP.mul hR)
      (by simpa [transpose_mul, Matrix.mul_assoc] using hcongr)

/-- Nonzero scalar multiplication `c • A` preserves matrix rank. -/
theorem rank_smul_of_ne_zero [Field F] {m : ℕ} (A : Matrix (Fin m) (Fin m) F) {c : F}
    (hc : c ≠ 0) : (c • A).rank = A.rank := by
  have hsm : c • A = diagonal (fun _ ↦ c) * A := by ext i j; simp
  have hdet : IsUnit (diagonal (fun _ : Fin m ↦ c)).det := by
    rw [det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_ne_zero m hc).isUnit
  rw [hsm, rank_mul_eq_right_of_isUnit_det _ _ hdet]

/-- Nonzero scalar multiplication `c • A` preserves parabolic type. -/
theorem isParabolicSymm_smul_iff [Field F] {m : ℕ} {A : Matrix (Fin m) (Fin m) F} {c : F}
    (hc : c ≠ 0) : IsParabolicSymm (c • A) ↔ IsParabolicSymm A := by
  have hsymm : (c • A).IsSymm ↔ A.IsSymm := by
    have _ : Invertible c := invertibleOfNonzero hc
    exact isSymm_smul_iff c
  simp only [isParabolicSymm_def, hsymm, rank_smul_of_ne_zero A hc]

private lemma eq_zero_of_rank_eq_zero [Field F] {m n : ℕ} {A : Matrix (Fin m) (Fin n) F}
    (hr : A.rank = 0) : A = 0 := by
  have _ : Subsingleton (LinearMap.range A.mulVecLin) :=
    (Module.finrank_zero_iff (R := F)).mp hr
  ext i j
  have hv : (⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩ :
      LinearMap.range A.mulVecLin) = 0 := Subsingleton.elim _ 0
  have hi := congrFun (congrArg Subtype.val hv) i
  simpa [mulVec_single] using hi

/-- Nonzero scalar multiplication `c • A` on an even-rank symmetric matrix over an odd finite
field preserves hyperbolic type. -/
theorem IsSymm.isHyperbolicSymm_smul_iff [Field F] [Finite F] [Invertible (2 : F)] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (hA : A.IsSymm) (hev : Even A.rank) {c : F} (hc : c ≠ 0) :
    IsHyperbolicSymm (c • A) ↔ IsHyperbolicSymm A := by
  have hrank : (c • A).rank = A.rank := rank_smul_of_ne_zero A hc
  by_cases hr0 : A.rank = 0
  · have hA0 : A = 0 := eq_zero_of_rank_eq_zero hr0
    subst hA0
    simp [smul_zero]
  · obtain ⟨P, δ, hδ, hP, hcongr⟩ := hA.exists_isUnit_congr_canonicalDiag
    have hAc_symm : (c • A).IsSymm := hA.smul c
    obtain ⟨Pc, δc, hδc, hPc, hcongrc⟩ := hAc_symm.exists_isUnit_congr_canonicalDiag
    rw [hrank] at hcongrc
    obtain ⟨Q₀, _, hQ₀⟩ := isUnit_congr_inv hP hcongr
    have hQeq : (Q₀ * Pc)ᵀ * (c • diagonal (canonicalDiagVec m A.rank δ)) * (Q₀ * Pc) =
        diagonal (canonicalDiagVec m A.rank δc) := by
      calc
        (Q₀ * Pc)ᵀ * (c • diagonal (canonicalDiagVec m A.rank δ)) * (Q₀ * Pc)
            = c • (Pcᵀ * (Q₀ᵀ * diagonal (canonicalDiagVec m A.rank δ) * Q₀) * Pc) := by
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = Pcᵀ * (c • A) * Pc := by rw [hQ₀, Matrix.mul_smul, Matrix.smul_mul]
        _ = diagonal (canonicalDiagVec m A.rank δc) := hcongrc
    have hr0' : 0 < A.rank := Nat.pos_of_ne_zero hr0
    have hr_le : A.rank ≤ m := by simpa using A.rank_le_width
    have hsupp : ∀ i j : Fin m, A.rank ≤ (i : ℕ) ∨ A.rank ≤ (j : ℕ) →
        (c • diagonal (canonicalDiagVec m A.rank δ)) i j = 0 := by
      intro i j hij
      by_cases heq : i = j
      · subst heq; simp [canonicalDiagVec_eq_zero_of_le δ (hij.elim id id)]
      · simp [heq]
    obtain ⟨d, hd⟩ := exists_sq_mul_det_eq_of_congr_canonicalDiag hr0' hr_le hsupp hQeq
    have hsub : (c • diagonal (canonicalDiagVec m A.rank δ)).submatrix
        (Fin.castLE hr_le) (Fin.castLE hr_le) =
        c • (diagonal (canonicalDiagVec m A.rank δ)).submatrix
          (Fin.castLE hr_le) (Fin.castLE hr_le) := by
      ext i j; simp
    rw [hsub, det_smul, Fintype.card_fin,
      det_submatrix_diagonal_canonicalDiagVec hr0' hr_le] at hd
    rcases hev with ⟨t, ht⟩
    have hct : c ^ A.rank = (c ^ t) * (c ^ t) := by rw [ht]; ring
    have hd_sq : (d * c ^ t) ^ 2 * δ = δc := by
      calc
        (d * c ^ t) ^ 2 * δ = d ^ 2 * ((c ^ t) * (c ^ t) * δ) := by ring
        _ = d ^ 2 * (c ^ A.rank * δ) := by rw [← hct]
        _ = δc := hd
    have hx0 : d * c ^ t ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), zero_mul] at hd_sq
      exact hδc hd_sq.symm
    have hd0 : d ≠ 0 := left_ne_zero_of_mul hx0
    have hiff : IsSquare ((-1 : F) ^ (A.rank / 2) * δc) ↔
        IsSquare ((-1 : F) ^ (A.rank / 2) * δ) := by
      have hmul : (-1 : F) ^ (A.rank / 2) * δc =
          (d * c ^ t) ^ 2 * ((-1 : F) ^ (A.rank / 2) * δ) := by
        rw [← hd_sq]; ring
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨(d * c ^ t)⁻¹ * y, ?_⟩
        calc
          (-1 : F) ^ (A.rank / 2) * δ
              = ((d * c ^ t)⁻¹) ^ 2 * ((-1 : F) ^ (A.rank / 2) * δc) := by
            rw [hmul]; field_simp [hx0, hd0]
          _ = ((d * c ^ t)⁻¹ * y) * ((d * c ^ t)⁻¹ * y) := by rw [hy]; ring
      · rintro ⟨z, hz⟩
        refine ⟨(d * c ^ t) * z, ?_⟩
        rw [hmul, hz]; ring
    constructor
    · intro hc_hyp
      have h1 := hc_hyp.2.2 Pc δc hδc hPc (by simpa [hrank] using hcongrc)
      rw [hrank] at h1
      exact isHyperbolicSymm_of_congr_canonicalDiag hA ⟨t, ht⟩ hδ hP hcongr
        (hiff.mp (h1.resolve_left hr0))
    · intro h_hyp
      have h1 := h_hyp.2.2 P δ hδ hP hcongr
      exact isHyperbolicSymm_of_congr_canonicalDiag hAc_symm (by simpa [hrank] using ⟨t, ht⟩)
        hδc hPc (by simpa [hrank] using hcongrc)
        (by simpa [hrank] using hiff.mpr (h1.resolve_left hr0))

/-- Nonzero scalar multiplication `c • A` on an even-rank symmetric matrix over an odd finite
field preserves elliptic type. -/
theorem IsSymm.isEllipticSymm_smul_iff [Field F] [Finite F] [Invertible (2 : F)] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (hA : A.IsSymm) (hev : Even A.rank) {c : F} (hc : c ≠ 0) :
    IsEllipticSymm (c • A) ↔ IsEllipticSymm A := by
  have hrank : (c • A).rank = A.rank := rank_smul_of_ne_zero A hc
  have hAc : (c • A).IsSymm := hA.smul c
  have hevc : Even (c • A).rank := by simpa [hrank] using hev
  rw [← not_not (a := IsEllipticSymm (c • A)), ← not_not (a := IsEllipticSymm A),
    ← isHyperbolicSymm_iff_not_isEllipticSymm hAc hevc,
    ← isHyperbolicSymm_iff_not_isEllipticSymm hA hev,
    hA.isHyperbolicSymm_smul_iff hev hc]

/-- Reindexing a matrix by an equivalence `e : Fin m ≃ Fin n` preserves congruence up to equality
of dimensions. -/
theorem reindex_congr_perm [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin m) F) (e : Fin m ≃ Fin n) :
    ∃ (hm : m = n) (P : Matrix (Fin m) (Fin m) F),
      IsUnit P ∧ A.reindex e e = (hm ▸ (Pᵀ * A * P)) := by
  have hm : m = n := by simpa using Fintype.card_congr e
  subst hm
  classical
  let Q : Matrix (Fin m) (Fin m) F := of fun i j ↦ if e i = j then 1 else 0
  let R : Matrix (Fin m) (Fin m) F := of fun i j ↦ if e.symm i = j then 1 else 0
  have hQR : Q * R = 1 := by
    ext i j; rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (e i) (fun k _ hk ↦ by simp [Q, hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Q, R, e.symm_apply_apply, Matrix.one_apply, eq_comm]
  have hRQ : R * Q = 1 := by
    ext i j; rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (e.symm i) (fun k _ hk ↦ by simp [R, hk.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Q, R, e.apply_symm_apply, Matrix.one_apply, eq_comm]
  refine ⟨rfl, Q, ⟨⟨Q, R, hQR, hRQ⟩, rfl⟩, ?_⟩
  dsimp only
  ext i j
  rw [reindex_apply, submatrix_apply, Matrix.mul_apply]
  have hrow : ∀ l : Fin m, (Qᵀ * A) i l = A (e.symm i) l := by
    intro l
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (e.symm i)
      (fun k _ hk ↦ by
        have : e k ≠ i := fun h ↦ hk (by simpa [h] using (e.symm_apply_apply k).symm)
        simp [Q, this])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Q, e.apply_symm_apply]
  have hform : (∑ x : Fin m, (Qᵀ * A) i x * Q x j) = ∑ x : Fin m, A (e.symm i) x * Q x j :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hrow x]
  rw [hform]
  rw [Finset.sum_eq_single (e.symm j)
    (fun k _ hk ↦ by
      have : e k ≠ j := fun h ↦ hk (by simpa [h] using (e.symm_apply_apply k).symm)
      simp [Q, this])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [Q, e.apply_symm_apply]

theorem isHyperbolicSymm_reindex_iff [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (e : Fin m ≃ Fin n) : IsHyperbolicSymm (A.reindex e e) ↔ IsHyperbolicSymm A := by
  obtain ⟨rfl, P, hP, h⟩ := reindex_congr_perm A e
  simpa [h] using isHyperbolicSymm_congr_iff hP

theorem isEllipticSymm_reindex_iff [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (e : Fin m ≃ Fin n) : IsEllipticSymm (A.reindex e e) ↔ IsEllipticSymm A := by
  obtain ⟨rfl, P, hP, h⟩ := reindex_congr_perm A e
  simpa [h] using isEllipticSymm_congr_iff hP

theorem isParabolicSymm_reindex_iff [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (e : Fin m ≃ Fin n) : IsParabolicSymm (A.reindex e e) ↔ IsParabolicSymm A := by
  obtain ⟨rfl, P, hP, h⟩ := reindex_congr_perm A e
  simpa [h] using isParabolicSymm_congr_iff hP

end TypeClassification

section StandardForms

variable {F : Type*}

/-- Standard parabolic symmetric matrix of size `m` and rank `2t + 1` with quadratic form
`c x₀^2 + ∑ k < t, x_{2k+1} x_{2k+2}`. -/
def standardParabolicMatrix [Field F] (m t : ℕ) (c : F) : Matrix (Fin m) (Fin m) F :=
  of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c
    else if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 2 * t ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 2 * t ∧
        ((((i : ℕ) % 2 = 1 ∧ (j : ℕ) = (i : ℕ) + 1) ∨
          ((j : ℕ) % 2 = 1 ∧ (i : ℕ) = (j : ℕ) + 1)))
    then (2 : F)⁻¹ else 0

theorem standardParabolicMatrix_apply [Field F] (m t : ℕ) (c : F) (i j : Fin m) :
    standardParabolicMatrix (F := F) m t c i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then c
      else if 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 2 * t ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 2 * t ∧
          ((((i : ℕ) % 2 = 1 ∧ (j : ℕ) = (i : ℕ) + 1) ∨
            ((j : ℕ) % 2 = 1 ∧ (i : ℕ) = (j : ℕ) + 1)))
      then (2 : F)⁻¹ else 0 := by
  unfold standardParabolicMatrix; rfl

/-- Standard hyperbolic symmetric matrix of size `m` and rank `2t` with quadratic form
`∑ k < t, x_{2k} x_{2k+1}`. -/
def standardHyperbolicMatrix [Field F] (m t : ℕ) : Matrix (Fin m) (Fin m) F :=
  of fun i j ↦
    if (i : ℕ) < 2 * t ∧ (j : ℕ) < 2 * t ∧
        (((i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) ∨
         ((j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1))
    then (2 : F)⁻¹ else 0

theorem standardHyperbolicMatrix_apply [Field F] (m t : ℕ) (i j : Fin m) :
    standardHyperbolicMatrix (F := F) m t i j =
      if (i : ℕ) < 2 * t ∧ (j : ℕ) < 2 * t ∧
          (((i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) ∨
           ((j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1))
      then (2 : F)⁻¹ else 0 := by
  unfold standardHyperbolicMatrix; rfl

/-- Standard elliptic symmetric matrix of size `m` and rank `2t` (`t ≥ 1`) with quadratic form
`x₀^2 - a x₁^2 + ∑ k = 1..t-1, x_{2k} x_{2k+1}`. -/
def standardEllipticMatrix [Field F] (m t : ℕ) (a : F) : Matrix (Fin m) (Fin m) F :=
  if t = 0 then 0 else
  of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -a
    else if 2 ≤ (i : ℕ) ∧ (i : ℕ) < 2 * t ∧ 2 ≤ (j : ℕ) ∧ (j : ℕ) < 2 * t ∧
        (((i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) ∨
         ((j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1))
    then (2 : F)⁻¹ else 0

theorem standardEllipticMatrix_apply [Field F] (m t : ℕ) (a : F) (i j : Fin m) :
    standardEllipticMatrix (F := F) m t a i j =
      if t = 0 then 0
      else if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -a
      else if 2 ≤ (i : ℕ) ∧ (i : ℕ) < 2 * t ∧ 2 ≤ (j : ℕ) ∧ (j : ℕ) < 2 * t ∧
          (((i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) ∨
           ((j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1))
      then (2 : F)⁻¹ else 0 := by
  unfold standardEllipticMatrix
  split_ifs with ht <;> simp [*]

theorem isSymm_standardHyperbolicMatrix [Field F] (m t : ℕ) :
    (standardHyperbolicMatrix (F := F) m t).IsSymm := by
  ext i j
  simp only [transpose_apply, standardHyperbolicMatrix, of_apply]
  congr 1; simp only [eq_iff_iff]; tauto

theorem isSymm_standardEllipticMatrix [Field F] (m t : ℕ) (a : F) :
    (standardEllipticMatrix (F := F) m t a).IsSymm := by
  unfold standardEllipticMatrix
  split_ifs
  · exact isSymm_zero
  · ext i j
    simp only [transpose_apply, of_apply]
    by_cases h00 : (i : ℕ) = 0 ∧ (j : ℕ) = 0
    · simp [h00]
    · by_cases h11 : (i : ℕ) = 1 ∧ (j : ℕ) = 1
      · simp [h11]
      · have h00' : ¬ ((j : ℕ) = 0 ∧ (i : ℕ) = 0) := fun h ↦ h00 h.symm
        have h11' : ¬ ((j : ℕ) = 1 ∧ (i : ℕ) = 1) := fun h ↦ h11 h.symm
        simp only [h00, h00', h11, h11', ↓reduceIte]
        congr 1; simp only [eq_iff_iff]; tauto

theorem isSymm_standardParabolicMatrix [Field F] (m t : ℕ) (c : F) :
    (standardParabolicMatrix (F := F) m t c).IsSymm := by
  ext i j
  simp only [transpose_apply, standardParabolicMatrix, of_apply]
  by_cases h00 : (i : ℕ) = 0 ∧ (j : ℕ) = 0
  · simp [h00]
  · have h00' : ¬ ((j : ℕ) = 0 ∧ (i : ℕ) = 0) := fun h ↦ h00 h.symm
    simp only [h00, h00', ↓reduceIte]
    congr 1; simp only [eq_iff_iff]; tauto

end StandardForms

end Matrix
