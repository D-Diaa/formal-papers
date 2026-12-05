module

public import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Basic
public import TauCeti.Probability.FreeProbability.RDiagonal.Basic

import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Associative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Even Random Variables, Square Free Cumulants, and R-Diagonal Adjoint Products

Parity-symmetric (even) noncommutative random variables over commutative rings, their odd-cumulant
characterization, closure under scaling, negation, and free sums, and the rotated interval-pairing
bijection on `NC(2 * n)` evaluating cumulants of `a * star a` (`R`-diagonal `a`) and `a ^ 2` (even
`a`, without `StarRing`).

## Main declarations

* `ProbabilityTheory.IsEvenElement`, `ProbabilityTheory.evenFreeCumulantSeries`,
  `TauCeti.rDiagonalSeries`: even elements, even cumulant series, and `R`-diagonal series.
* `ProbabilityTheory.isEvenElement_iff_freeCumulant_two_mul_add_one`,
  `TauCeti.IsFreelyIndependent.isEvenElement_sum`: odd-cumulant criterion and free-sum closure.
* `TauCeti.NoncrossingPartition.pairComap`, `TauCeti.NoncrossingPartition.evenBlockSupPairEquiv`,
  `TauCeti.freeCumulant_mul_pair_eq_sum`: adjacent-pair pullback, product-of-pairs cumulant formula,
  and rotated bijection `{σ ∈ NC(2 * n) // σ ⊔ τ_n = ⊤ ∧ ∀ D ∈ σ.1.parts, Even #D} ≃ NC(n)`.
* `TauCeti.IsRDiagonal.freeCumulantSeries_mul_star`, `TauCeti.IsRDiagonal.rDiagonalSeries_eq_iff`:
  cumulants, series, and symmetry of `a * star a` and `star a * a` for `R`-diagonal `a`.
* `ProbabilityTheory.IsEvenElement.freeCumulantSeries_sq`,
  `ProbabilityTheory.IsEvenElement.momentSeries_sq`, `TauCeti.IsSemicircular.freeCumulant_sq_const`,
  `TauCeti.isRDiagonal_iff_of_isSelfAdjoint`: square boxed-convolution formulas, semicircular square
  cumulants, and selfadjoint `R`-diagonal degeneracy.
-/

public section

open Finset PowerSeries TauCeti TauCeti.NoncrossingPartition

private lemma exists_mem_parts_odd_of_odd {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) (hs : Odd #s) : ∃ B ∈ P.parts, Odd #B := by
  by_contra! h
  exact (Nat.not_even_iff_odd.2 hs)
    (P.sum_card_parts ▸ P.parts.even_sum card fun B hB ↦ h B hB)

namespace ProbabilityTheory

/-! ### Even random variables and even free cumulant series -/

section EvenSemiring
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- `a : A` is *even* for `φ : A →ₗ[R] R` if `φ 1 = 1` and `∀ k, φ (a ^ (2 * k + 1)) = 0`. -/
def IsEvenElement (φ : A →ₗ[R] R) (a : A) : Prop := φ 1 = 1 ∧ ∀ k : ℕ, φ (a ^ (2 * k + 1)) = 0

/-- Unfolds `IsEvenElement φ a` into normalization `φ 1 = 1` and vanishing of odd-order moments. -/
@[simp, grind =] theorem isEvenElement_iff {φ : A →ₗ[R] R} {a : A} :
    IsEvenElement φ a ↔ φ 1 = 1 ∧ ∀ k : ℕ, φ (a ^ (2 * k + 1)) = 0 := Iff.rfl

namespace IsEvenElement
variable {φ : A →ₗ[R] R} {ψ : B →ₗ[R] R} {a : A} {b : B}

/-- A functional admitting an even element is normalized. -/
theorem apply_one (h : IsEvenElement φ a) : φ 1 = 1 := h.1

/-- Every odd-order moment `φ (a ^ (2 * k + 1))` of an even element vanishes. -/
theorem apply_pow_two_mul_add_one (h : IsEvenElement φ a) (k : ℕ) : φ (a ^ (2 * k + 1)) = 0 := h.2 k

/-- Every odd-degree power of an even element has zero expectation. -/
theorem apply_pow_of_odd (h : IsEvenElement φ a) {n : ℕ} (hn : Odd n) : φ (a ^ n) = 0 := by
  obtain ⟨k, rfl⟩ := hn; exact h.apply_pow_two_mul_add_one k

/-- An even element is centered (`φ a = 0`). -/
theorem apply_self (h : IsEvenElement φ a) : φ a = 0 := by simpa using h.apply_pow_two_mul_add_one 0

/-- Evenness transfers across matching scalar moments. -/
theorem of_apply_pow_eq (h : IsEvenElement φ a) (hmom : ∀ n : ℕ, φ (a ^ n) = ψ (b ^ n)) :
    IsEvenElement ψ b :=
  ⟨by have h0 := hmom 0; rw [pow_zero, pow_zero, h.apply_one] at h0; exact h0.symm,
    fun k ↦ (hmom (2 * k + 1)).symm.trans (h.apply_pow_two_mul_add_one k)⟩

/-- Evenness transfers across equal moment series. -/
theorem of_momentSeries_eq (h : IsEvenElement φ a) (hm : momentSeries φ a = momentSeries ψ b) :
    IsEvenElement ψ b :=
  h.of_apply_pow_eq fun n ↦ by simpa using congrArg (coeff n) hm

/-- Evenness transfers across equal single-variable algebraic distributions. -/
theorem of_jointDistribution_eq (h : IsEvenElement φ a)
    (hd : jointDistribution φ (fun _ : Unit ↦ a) = jointDistribution ψ (fun _ : Unit ↦ b)) :
    IsEvenElement ψ b :=
  h.of_apply_pow_eq fun n ↦ by
    simpa [List.map_replicate, List.prod_replicate] using
      jointDistribution_eq_iff.1 hd (List.replicate n ())

/-- Scalar multiplication preserves evenness (`φ ((c • a) ^ (2 * k + 1)) = 0`). -/
theorem smul (h : IsEvenElement φ a) (c : R) : IsEvenElement φ (c • a) :=
  ⟨h.apply_one, fun k ↦ by rw [smul_pow, map_smul, h.apply_pow_two_mul_add_one k, smul_zero]⟩

end IsEvenElement

/-- For a normalized functional (`φ 1 = 1`), the zero element is even. -/
theorem isEvenElement_zero {φ : A →ₗ[R] R} (hφ : φ 1 = 1) : IsEvenElement φ (0 : A) :=
  ⟨hφ, fun _ ↦ by simp⟩

/-- Every symmetric Rademacher element (`φ 1 = 1`, `u ^ 2 = 1`, `φ u = 0`) is even. -/
theorem isEvenElement_of_sq_eq_one {φ : A →ₗ[R] R} {u : A}
    (hφ : φ 1 = 1) (hu2 : u ^ 2 = 1) (hu0 : φ u = 0) : IsEvenElement φ u :=
  ⟨hφ, fun _ ↦ by rw [pow_add, pow_mul, hu2, one_pow, one_mul, pow_one, hu0]⟩

end EvenSemiring

/-- Non-vacuity witness: on `ℚ × ℚ`, `(1, -1) ≠ 0` is even under `(x, y) ↦ 2⁻¹ * (x + y)`. -/
theorem exists_isEvenElement_prod :
    ∃ (φ : (ℚ × ℚ) →ₗ[ℚ] ℚ) (a : ℚ × ℚ), a ≠ 0 ∧ IsEvenElement φ a := by
  let φ : (ℚ × ℚ) →ₗ[ℚ] ℚ := (2⁻¹ : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)
  exact ⟨φ, (1, -1), by simp, isEvenElement_of_sq_eq_one (by simp [φ]; norm_num)
    (by ext <;> norm_num) (by simp [φ])⟩

/-- Non-tautology witness: on `ℚ × ℚ`, `(1, 2)` is not even under `(x, y) ↦ 2⁻¹ * (x + y)`. -/
theorem exists_not_isEvenElement_prod :
    ∃ (φ : (ℚ × ℚ) →ₗ[ℚ] ℚ) (a : ℚ × ℚ), φ 1 = 1 ∧ ¬IsEvenElement φ a := by
  let φ : (ℚ × ℚ) →ₗ[ℚ] ℚ := (2⁻¹ : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)
  refine ⟨φ, (1, 2), by simp [φ]; norm_num, fun h ↦ ?_⟩
  have h0 := h.apply_self; simp [φ] at h0; norm_num at h0

section EvenSeries
variable {R A : Type*} [CommRing R]

/-- The *even free cumulant series* `1 + ∑_{n ≥ 1} κ_{2n}^φ(a, …, a) X^n` of `a` for `φ`. -/
noncomputable def evenFreeCumulantSeries [Monoid A] (φ : A → R) (a : A) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ freeCumulant φ (fun _ : Fin (2 * n) ↦ a) univ

/-- Definitional unfolding of `ProbabilityTheory.evenFreeCumulantSeries`. -/
theorem evenFreeCumulantSeries_def [Monoid A] (φ : A → R) (a : A) : evenFreeCumulantSeries φ a =
    PowerSeries.mk fun n ↦ freeCumulant φ (fun _ : Fin (2 * n) ↦ a) univ := by
  rw [evenFreeCumulantSeries]

/-- The `n`-th coefficient of `evenFreeCumulantSeries φ a` is the `(2 * n)`-th free cumulant of
`a`. -/
@[simp, grind =] theorem coeff_evenFreeCumulantSeries [Monoid A] (φ : A → R) (a : A) (n : ℕ) :
    coeff n (evenFreeCumulantSeries φ a) = freeCumulant φ (fun _ : Fin (2 * n) ↦ a) univ := by
  rw [evenFreeCumulantSeries, coeff_mk]

/-- The constant coefficient of `evenFreeCumulantSeries φ a` is `1`. -/
@[simp, grind =] theorem constantCoeff_evenFreeCumulantSeries [Monoid A] (φ : A → R) (a : A) :
    constantCoeff (evenFreeCumulantSeries φ a) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, freeCumulant_empty]

/-- The linear coefficient of `evenFreeCumulantSeries φ a` is `κ₂(a, a) = φ (a ^ 2) - φ a ^ 2`. -/
theorem coeff_one_evenFreeCumulantSeries [Monoid A] (φ : A → R) (a : A) :
    coeff 1 (evenFreeCumulantSeries φ a) = φ (a ^ 2) - φ a ^ 2 := by
  rw [coeff_evenFreeCumulantSeries, ← coeff_freeCumulantSeries, coeff_two_freeCumulantSeries]

/-- Rescaling `a` by `c : R` rescales `evenFreeCumulantSeries φ a` by `c ^ 2`. -/
theorem evenFreeCumulantSeries_smul [Semiring A] [Algebra R A] (φ : A →ₗ[R] R) (c : R) (a : A) :
    evenFreeCumulantSeries φ (c • a) = rescale (c ^ 2) (evenFreeCumulantSeries φ a) := by
  ext n; rw [coeff_evenFreeCumulantSeries, coeff_rescale, coeff_evenFreeCumulantSeries,
    ← coeff_freeCumulantSeries, ← coeff_freeCumulantSeries, freeCumulantSeries_smul,
    coeff_rescale, pow_mul]

/-- Odd-cardinality constant-tuple free cumulants of an even element vanish. -/
theorem IsEvenElement.freeCumulant_const_of_odd [Semiring A] [Algebra R A]
    {φ : A →ₗ[R] R} {a : A} (h : IsEvenElement φ a)
    {α : Type*} [LinearOrder α] {s : Finset α} (hs : Odd #s) :
    freeCumulant φ (fun _ ↦ a) s = 0 := by
  rw [freeCumulant_eq_sum_mu_mul_partitionMoment]; refine sum_eq_zero fun π _ ↦ ?_
  obtain ⟨B, hB, hBodd⟩ := exists_mem_parts_odd_of_odd π.1 hs
  rw [partitionMoment_const, prod_eq_zero hB (h.apply_pow_of_odd hBodd), mul_zero]

/-- Under `φ 1 = 1`, `a` is even iff all odd-order free cumulants `κ_{2k + 1}^φ(a, …, a)` vanish. -/
theorem isEvenElement_iff_freeCumulant_two_mul_add_one [Semiring A] [Algebra R A]
    {φ : A →ₗ[R] R} {a : A} (hφ : φ 1 = 1) :
    IsEvenElement φ a ↔ ∀ k : ℕ, freeCumulant φ (fun _ : Fin (2 * k + 1) ↦ a) univ = 0 := by
  refine ⟨fun h k ↦ h.freeCumulant_const_of_odd ⟨k, by simp⟩, fun h ↦ ⟨hφ, fun k ↦ ?_⟩⟩
  have hm := apply_pow_eq_sum_prod_coeff_freeCumulantSeries a hφ (univ : Finset (Fin (2 * k + 1)))
  rw [card_univ, Fintype.card_fin] at hm; rw [hm]; refine sum_eq_zero fun π _ ↦ ?_
  obtain ⟨B, hB, m, hmB⟩ := exists_mem_parts_odd_of_odd π.1 ⟨k, by simp⟩
  exact prod_eq_zero hB (by rw [hmB, coeff_freeCumulantSeries, h m])

end EvenSeries

section Negation
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {φ : A →ₗ[R] R} {a : A}

/-- Negating an even element preserves evenness. -/
theorem IsEvenElement.neg (h : IsEvenElement φ a) : IsEvenElement φ (-a) := by
  simpa using h.smul (-1 : R)

/-- Negating an even element leaves its moment series unchanged. -/
theorem IsEvenElement.momentSeries_neg (h : IsEvenElement φ a) :
    momentSeries φ (-a) = momentSeries φ a := by
  ext n; rw [coeff_momentSeries, coeff_momentSeries]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Even.neg_pow ⟨k, Nat.two_mul k⟩]
  · rw [h.neg.apply_pow_two_mul_add_one k, h.apply_pow_two_mul_add_one k]

/-- Negating an even element leaves its free cumulant series unchanged. -/
theorem IsEvenElement.freeCumulantSeries_neg (h : IsEvenElement φ a) :
    freeCumulantSeries φ (-a) = freeCumulantSeries φ a :=
  freeCumulantSeries_congr φ (-a) h.momentSeries_neg

end Negation
end ProbabilityTheory

namespace TauCeti

/-! ### Formal R-diagonal determining series and stability of even elements -/

section RDiagonalSeries
variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] [StarRing A]

/-- Formal *R-diagonal determining series* `1 + ∑_{n ≥ 1} α_{n - 1} X^n` (`false` starts at `a`). -/
noncomputable def rDiagonalSeries (φ : A →ₗ[R] R) (a : A) (c : Bool) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else rDiagonalDeterminingSequence φ a c (n - 1)

/-- Definitional unfolding of `TauCeti.rDiagonalSeries`. -/
theorem rDiagonalSeries_def (φ : A →ₗ[R] R) (a : A) (c : Bool) : rDiagonalSeries φ a c =
    PowerSeries.mk fun n ↦ if n = 0 then 1 else rDiagonalDeterminingSequence φ a c (n - 1) := by
  rw [rDiagonalSeries]

/-- The constant coefficient of `TauCeti.rDiagonalSeries φ a c` is `1`. -/
@[simp, grind =] theorem constantCoeff_rDiagonalSeries (φ : A →ₗ[R] R) (a : A) (c : Bool) :
    constantCoeff (rDiagonalSeries φ a c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, rDiagonalSeries, coeff_mk, ite_eq_left rfl]

/-- The `(n + 1)`-st coefficient of `rDiagonalSeries φ a c` is
`rDiagonalDeterminingSequence φ a c n`. -/
@[simp, grind =] theorem coeff_succ_rDiagonalSeries (φ : A →ₗ[R] R) (a : A) (c : Bool) (n : ℕ) :
    coeff (n + 1) (rDiagonalSeries φ a c) = rDiagonalDeterminingSequence φ a c n := by
  rw [rDiagonalSeries, coeff_mk, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]

/-- Taking the adjoint exchanges the two formal `R`-diagonal determining series. -/
@[simp, grind =] theorem rDiagonalSeries_star (φ : A →ₗ[R] R) (a : A) (c : Bool) :
    rDiagonalSeries φ (star a) c = rDiagonalSeries φ a (!c) := by
  ext (_ | n) <;> simp [coeff_zero_eq_constantCoeff_apply]

end RDiagonalSeries

section Stability
variable {R A ι : Type*} [CommRing R] [Semiring A] [Algebra R A] {φ : A →ₗ[R] R}

/-- Every semicircular element of variance `v : R` with respect to `φ` is even. -/
theorem IsSemicircular.isEvenElement {a : A} {v : R} (h : IsSemicircular φ a v) :
    ProbabilityTheory.IsEvenElement φ a := ⟨h.apply_one, h.apply_pow_two_mul_add_one⟩

/-- For semicircular `a` of variance `v`, its even free cumulant series is `1 + C v * X`. -/
theorem IsSemicircular.evenFreeCumulantSeries {a : A} {v : R} (h : IsSemicircular φ a v) :
    ProbabilityTheory.evenFreeCumulantSeries φ a = 1 + PowerSeries.C v * X := by
  ext (_ | _ | n) <;> rw [ProbabilityTheory.coeff_evenFreeCumulantSeries]
  · simp [freeCumulant_empty]
  · simpa [coeff_one] using h.freeCumulant_const (univ_nonempty (α := Fin 2))
  · simpa [show 2 * (n + 2) ≠ 2 by omega, coeff_one] using
      h.freeCumulant_const (univ_nonempty (α := Fin (2 * (n + 2))))

/-- Sums of even elements in freely independent subalgebras for a normalized functional are even. -/
theorem IsFreelyIndependent.isEvenElement_sum {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) (hφ : φ 1 = 1) {T : Finset ι} {a : ι → A}
    (haB : ∀ i ∈ T, a i ∈ B i) (ha : ∀ i ∈ T, ProbabilityTheory.IsEvenElement φ (a i)) :
    ProbabilityTheory.IsEvenElement φ (∑ i ∈ T, a i) := by
  refine (ProbabilityTheory.isEvenElement_iff_freeCumulant_two_mul_add_one hφ).2 fun k ↦ ?_
  rw [h.freeCumulant_sum hφ (fun i hi _ _ ↦ haB i hi) univ_nonempty]
  exact sum_eq_zero fun i hi ↦ (ha i hi).freeCumulant_const_of_odd ⟨k, by simp⟩

/-- The sum of two even elements in distinct freely independent subalgebras is even. -/
theorem IsFreelyIndependent.isEvenElement_add {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) {i j : ι} (hij : i ≠ j) {a b : A} (haB : a ∈ B i) (hbB : b ∈ B j)
    (ha : ProbabilityTheory.IsEvenElement φ a) (hb : ProbabilityTheory.IsEvenElement φ b) :
    ProbabilityTheory.IsEvenElement φ (a + b) := by
  classical
  simpa [sum_pair hij, hij.symm] using
    h.isEvenElement_sum ha.apply_one (T := {i, j}) (a := fun k ↦ if k = i then a else b)
      (by simpa [hij.symm] using ⟨haB, hbB⟩) (by simpa [hij.symm] using ⟨ha, hb⟩)

/-- The sum of a finite subfamily of freely independent even elements is even. -/
theorem IsFreelyIndependentElements.isEvenElement_sum {a : ι → A}
    (h : IsFreelyIndependentElements φ a) (hφ : φ 1 = 1) {T : Finset ι}
    (ha : ∀ i ∈ T, ProbabilityTheory.IsEvenElement φ (a i)) :
    ProbabilityTheory.IsEvenElement φ (∑ i ∈ T, a i) :=
  (isFreelyIndependentElements_iff.1 h).isEvenElement_sum hφ
    (fun i _ ↦ Algebra.self_mem_adjoin_singleton R (a i)) ha

/-- The sum of two distinct freely independent even elements is even. -/
theorem IsFreelyIndependentElements.isEvenElement_add {a : ι → A}
    (h : IsFreelyIndependentElements φ a) {i j : ι} (hij : i ≠ j)
    (hi : ProbabilityTheory.IsEvenElement φ (a i)) (hj : ProbabilityTheory.IsEvenElement φ (a j)) :
    ProbabilityTheory.IsEvenElement φ (a i + a j) :=
  (isFreelyIndependentElements_iff.1 h).isEvenElement_add hij
    (Algebra.self_mem_adjoin_singleton R _) (Algebra.self_mem_adjoin_singleton R _) hi hj

end Stability

/-! ### Even-block parity alternation and rotated interval-pairing bijection on `NC(2 * n)` -/

namespace NoncrossingPartition
section EvenBijection

private def divTwo (n : ℕ) (i : Fin (2 * n)) : Fin n := ⟨(i : ℕ) / 2, by omega⟩

private lemma monotone_divTwo (n : ℕ) : Monotone (divTwo n) :=
  fun _ _ hij ↦ Fin.le_def.2 (Nat.div_le_div_right (Fin.le_def.1 hij))

private lemma image_univ_divTwo (n : ℕ) :
    (univ : Finset (Fin (2 * n))).image (divTwo n) = univ := by
  ext k; exact ⟨fun _ ↦ mem_univ k, fun _ ↦ mem_image.2
    ⟨⟨2 * k.1, by omega⟩, mem_univ _, Fin.ext (by dsimp [divTwo]; omega)⟩⟩

private def copyOrderIso {α : Type*} [LinearOrder α] {s t : Finset α} (h : s = t) :
    NoncrossingPartition s ≃o NoncrossingPartition t where
  toFun π := ⟨π.1.copy h, by subst h; exact π.2⟩
  invFun π := ⟨π.1.copy h.symm, by subst h; exact π.2⟩
  left_inv _ := Subtype.ext <| Finpartition.ext rfl
  right_inv _ := Subtype.ext <| Finpartition.ext rfl
  map_rel_iff' := Finpartition.le_def.trans Finpartition.le_def.symm

/-- The interval-pairing embedding `NC(n) ↪o NC(2 * n)` pulling back along `i ↦ i / 2`. -/
def pairComap (n : ℕ) : NoncrossingPartition (univ : Finset (Fin n)) ↪o
    NoncrossingPartition (univ : Finset (Fin (2 * n))) :=
  (copyOrderIso (image_univ_divTwo n)).symm.toOrderEmbedding.trans
    (comap ((monotone_divTwo n).monotoneOn _))

/-- Block-set formula for `TauCeti.NoncrossingPartition.pairComap`. -/
theorem parts_pairComap (n : ℕ) (π : NoncrossingPartition (univ : Finset (Fin n))) :
    (pairComap n π).1.parts = π.1.parts.image fun B ↦
      {x ∈ (univ : Finset (Fin (2 * n))) | ⟨(x : ℕ) / 2, by omega⟩ ∈ B} := by
  rw [pairComap, RelEmbedding.trans_apply, coe_comap, Finpartition.parts_comap]
  change (π.1.copy (image_univ_divTwo n).symm).parts.image _ = _
  rw [Finpartition.copy_parts]; rfl

/-- Cyclically rotated preimage embedding `NC(n) ↪o NC(2 * n)` via `(rotate (2 * n)).symm`. -/
def rotatedPairComap (n : ℕ) : NoncrossingPartition (univ : Finset (Fin n)) ↪o
    NoncrossingPartition (univ : Finset (Fin (2 * n))) :=
  (pairComap n).trans (rotate (2 * n)).symm.toOrderEmbedding

/-- Definitional unfolding of `TauCeti.NoncrossingPartition.rotatedPairComap`. -/
theorem rotatedPairComap_def (n : ℕ) (π : NoncrossingPartition (univ : Finset (Fin n))) :
    rotatedPairComap n π = (rotate (2 * n)).symm (pairComap n π) := by
  rw [rotatedPairComap, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding]

private def rotBlock {n : ℕ} (B : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  ({x ∈ (univ : Finset (Fin (2 * n))) | divTwo n x ∈ B}).map (finRotate (2 * n)).symm.toEmbedding

private lemma parts_rotatedPairComap (n : ℕ) (π : NoncrossingPartition (univ : Finset (Fin n))) :
    (rotatedPairComap n π).1.parts = π.1.parts.image rotBlock := by
  rw [rotatedPairComap_def, parts_rotate_symm, parts_pairComap, image_image]; rfl

private lemma val_finRotate {m : ℕ} (z : Fin m) :
    (finRotate m z : ℕ) = if (z : ℕ) + 1 = m then 0 else (z : ℕ) + 1 := by
  cases m with
  | zero => exact z.elim0
  | succ m => rw [coe_finRotate]; simp [Fin.ext_iff, Fin.val_last]

private lemma even_card_of_part_closed {α : Type*} [DecidableEq α] {s U : Finset α}
    {P : Finpartition s} (heven : ∀ D ∈ P.parts, Even #D)
    (hU : U ⊆ s) (hclosed : ∀ z ∈ U, P.part z ⊆ U) : Even #U := by
  by_contra hodd
  obtain ⟨B, hB, hBodd⟩ := exists_mem_parts_odd_of_odd
    (P.restrict hU) (Nat.not_even_iff_odd.1 hodd)
  rw [Finpartition.parts_restrict, mem_erase, mem_image] at hB
  obtain ⟨hBne, E, hEp, rfl⟩ := hB
  obtain ⟨z, hz⟩ := nonempty_of_ne_empty hBne; obtain ⟨hzE, hzU⟩ := mem_inter.1 hz
  exact (Nat.not_even_iff_odd.2
    (inter_eq_left.2 (P.part_eq_of_mem hEp hzE ▸ hclosed z hzU) ▸ hBodd)) (heven E hEp)

/-- In a noncrossing partition `σ`, any point `z'` in the block of an element `z ∈ (x, y)` lying
outside a block `D` containing `x` and `y` remains strictly between `x` and `y`. -/
theorem mem_Ioo_of_mem_part_of_notMem {α : Type*} [LinearOrder α] {s : Finset α}
    {σ : NoncrossingPartition s} {D : Finset α} (hD : D ∈ σ.1.parts) {x y z z' : α}
    (hx : x ∈ D) (hy : y ∈ D) (hxz : x < z) (hzy : z < y) (hzs : z ∈ s) (hzD : z ∉ D)
    (hz' : z' ∈ σ.1.part z) : x < z' ∧ z' < y := by
  have hxD := σ.1.part_eq_of_mem hD hx; have hyD := σ.1.part_eq_of_mem hD hy
  have hxs := σ.1.le hD hx; have hz's := σ.1.part_subset z hz'
  have hzz' := ((σ.1.mem_part_iff_part_eq_part hz's hzs).1 hz').symm
  have hne : σ.1.part z ≠ D := fun h ↦ hzD (h ▸ σ.1.mem_part_self.2 hzs)
  exact ⟨lt_of_not_ge fun h ↦ hne <| h.eq_or_lt.elim (fun e ↦ hzz'.trans (e ▸ hxD)) fun h ↦
      hzz'.trans ((σ.2.part_eq_part hz's hxs hzz'.symm (hxD.trans hyD.symm)
        h hxz hzy).trans hxD),
    lt_of_not_ge fun h ↦ hne <| h.eq_or_lt.elim (fun e ↦ hzz'.trans (e.symm ▸ hyD)) fun h ↦
      (σ.2.part_eq_part hxs hzs (hxD.trans hyD.symm) hzz' hxz hzy h).symm.trans hxD⟩

/-- In a noncrossing partition `σ` on a locally finite linear order, the open interval `Ioo x y`
between consecutive elements `x < y` of a block `D ∈ σ.1.parts` is closed under blocks of `σ`. -/
theorem part_subset_Ioo_of_consecutive {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    {s : Finset α} {σ : NoncrossingPartition s} {D : Finset α} (hD : D ∈ σ.1.parts)
    {x y : α} (hx : x ∈ D) (hy : y ∈ D) (hcons : ∀ z ∈ D, ¬(x < z ∧ z < y))
    {z : α} (hz : z ∈ Ioo x y) (hzs : z ∈ s) : σ.1.part z ⊆ Ioo x y := fun _ hz' ↦
  mem_Ioo.2 (mem_Ioo_of_mem_part_of_notMem hD hx hy (mem_Ioo.1 hz).1 (mem_Ioo.1 hz).2 hzs
    (fun hzD ↦ hcons z hzD (mem_Ioo.1 hz)) hz')

/-- *Even-block parity alternation*: in `σ ∈ NC(2 * n)` with only even-sized blocks, consecutive
elements `x < y` of any block `D ∈ σ.1.parts` have opposite parities. -/
theorem not_even_iff_even_of_consecutive {n : ℕ}
    {σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))}
    (heven : ∀ D ∈ σ.1.parts, Even #D) {D : Finset (Fin (2 * n))} (hD : D ∈ σ.1.parts)
    {x y : Fin (2 * n)} (hx : x ∈ D) (hy : y ∈ D) (hxy : x < y)
    (hcons : ∀ z ∈ D, ¬(x < z ∧ z < y)) : Even (x : ℕ) ↔ ¬Even (y : ℕ) := by
  obtain ⟨k, hk⟩ := even_card_of_part_closed heven (subset_univ _) fun z hz ↦
    part_subset_Ioo_of_consecutive hD hx hy hcons hz (mem_univ z)
  rw [Fin.card_Ioo] at hk; rw [Fin.lt_def] at hxy; rw [Nat.even_iff, Nat.even_iff]; omega

private lemma even_iff_even_of_mem_part_kreweras {n : ℕ}
    {σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))}
    (heven : ∀ D ∈ σ.1.parts, Even #D) {x y : Fin (2 * n)}
    (hK : y ∈ (kreweras σ).1.part x) : Even (x : ℕ) ↔ Even (y : ℕ) := by
  have key {u v : Fin (2 * n)} (huv : u ≤ v) (huvK : v ∈ (kreweras σ).1.part u) :
      Even (u : ℕ) ↔ Even (v : ℕ) := by
    rw [coe_kreweras] at huvK
    have hclosed : ∀ z ∈ Ioc u v, σ.1.part z ⊆ Ioc u v := fun z hz w hw ↦ by
      have hrel := (Finpartition.mem_part_kreweras_iff.1 huvK).2.2 z w hw
      rw [Set.uIoc_of_le huv, Set.mem_Ioc, Set.mem_Ioc] at hrel
      exact mem_Ioc.2 (hrel (mem_Ioc.1 hz))
    obtain ⟨k, hk⟩ := even_card_of_part_closed heven (subset_univ _) hclosed
    rw [Fin.card_Ioc] at hk; rw [Fin.le_def] at huv; rw [Nat.even_iff, Nat.even_iff]; omega
  exact (le_total x y).elim (fun hxy ↦ key hxy hK) fun hyx ↦
    (key hyx (Finpartition.mem_part_comm.1 hK)).symm

private lemma mem_part_pairComap (n : ℕ) (π : NoncrossingPartition (univ : Finset (Fin n)))
    (i j : Fin (2 * n)) :
    j ∈ (pairComap n π).1.part i ↔ divTwo n j ∈ π.1.part (divTwo n i) := by
  rw [pairComap, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, coe_comap,
    Finpartition.mem_part_comap (mem_univ i)]
  obtain ⟨B, hB, hkB⟩ := π.1.exists_mem (mem_univ (divTwo n i))
  have hBc : B ∈ (π.1.copy (image_univ_divTwo n).symm).parts := by rwa [Finpartition.copy_parts]
  have hcopy : ((copyOrderIso (image_univ_divTwo n)).symm π).1.part (divTwo n i) =
      π.1.part (divTwo n i) :=
    (Finpartition.part_eq_of_mem _ hBc hkB).trans (π.1.part_eq_of_mem hB hkB).symm
  rw [hcopy]; exact ⟨And.right, fun h ↦ ⟨mem_univ j, h⟩⟩

/-- Two indices belong to the same block of `pairComap n ⊥` iff they share the same quotient
by `2`. -/
@[simp, grind =] theorem mem_part_pairComap_bot (n : ℕ) (i j : Fin (2 * n)) :
    j ∈ (pairComap n ⊥).1.part i ↔ (j : ℕ) / 2 = (i : ℕ) / 2 := by
  rw [mem_part_pairComap, coe_bot, Finpartition.part_bot (mem_univ _), mem_singleton]
  simp [divTwo, Fin.ext_iff]

private lemma mem_part_kreweras_pairComap_bot {n : ℕ} {x y : Fin (2 * n)} :
    y ∈ (kreweras (pairComap n ⊥)).1.part x ↔ x = y ∨ (¬Even (x : ℕ) ∧ ¬Even (y : ℕ)) := by
  rw [coe_kreweras, Finpartition.mem_part_kreweras_iff]; simp only [mem_univ, true_and]
  have key {u v : Fin (2 * n)} (huv : u < v) :
      (∀ a, ∀ b ∈ (pairComap n ⊥).1.part a, a ∈ Set.uIoc u v → b ∈ Set.uIoc u v) ↔
        ¬Even (u : ℕ) ∧ ¬Even (v : ℕ) := by
    simp only [Set.uIoc_of_le huv.le, Set.mem_Ioc, mem_part_pairComap_bot, Fin.lt_def, Fin.le_def]
    rw [Fin.lt_def] at huv; have := u.is_lt; have := v.is_lt
    refine ⟨fun h ↦ ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩,
      fun ⟨hu, hv⟩ a b _ ⟨_, _⟩ ↦ by rw [Nat.even_iff] at hu hv; omega⟩
    · have hb := h ⟨(u : ℕ) + 1, by omega⟩ u (by dsimp; omega) ⟨by dsimp; omega, by dsimp; omega⟩
      omega
    · have hb := h v ⟨(v : ℕ) + 1, by omega⟩ (by dsimp; omega) ⟨huv, le_rfl⟩; dsimp at hb; omega
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [key hxy]; exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd h' hxy.ne) id⟩
  · simp [Set.uIoc_of_le]
  · simp_rw [Set.uIoc_comm x y]; rw [key hyx, and_comm]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd h' hyx.ne') id⟩

private lemma rotatedPairComap_bot_le_of_sup_pairComap_bot_eq_top
    {n : ℕ} {σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))}
    (htop : σ ⊔ pairComap n ⊥ = ⊤) (heven : ∀ D ∈ σ.1.parts, Even #D) :
    rotatedPairComap n ⊥ ≤ σ := by
  have hKinf : kreweras σ ⊓ kreweras (pairComap n ⊥) = ⊥ := by
    rw [← kreweras_sup, htop, kreweras_top]
  rw [← kreweras_le_kreweras_iff, rotatedPairComap_def,
    ← kreweras_kreweras (pairComap n ⊥), kreweras_kreweras]
  refine Subtype.coe_le_coe.1 (Finpartition.le_iff_forall_part_subset.2 fun x y hy ↦ ?_)
  have hpar := even_iff_even_of_mem_part_kreweras heven hy
  by_cases hx_ev : Even (x : ℕ)
  · rw [mem_part_rotate_symm, mem_part_kreweras_pairComap_bot]
    have hodd {z : Fin (2 * n)} (hz : Even (z : ℕ)) : ¬Even (finRotate (2 * n) z : ℕ) := by
      obtain ⟨k, hk⟩ := hz; have := z.is_lt; rw [val_finRotate, Nat.even_iff]; split_ifs <;> omega
    exact Or.inr ⟨hodd hx_ev, hodd (hpar.1 hx_ev)⟩
  · have hyK2 := mem_part_kreweras_pairComap_bot.2 (Or.inr ⟨hx_ev, mt hpar.2 hx_ev⟩)
    have hy_bot : y ∈ ((kreweras σ ⊓ kreweras (pairComap n ⊥)) :
        NoncrossingPartition (univ : Finset (Fin (2 * n)))).1.part x := by
      rw [coe_inf, Finpartition.part_inf]; exact mem_inter.2 ⟨hy, hyK2⟩
    rw [hKinf, coe_bot, Finpartition.part_bot (mem_univ x), mem_singleton] at hy_bot
    rw [hy_bot]
    exact ((rotate (2 * n)).symm (kreweras (pairComap n ⊥))).1.mem_part_self.2 (mem_univ x)

private lemma rotatedPairComap_bot_sup_pairComap_bot (n : ℕ) :
    rotatedPairComap n ⊥ ⊔ pairComap n ⊥ = ⊤ := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact le_antisymm le_top ((bot_eq_top_iff_card_le_one.2 (by simp)).symm.trans_le bot_le)
  set R := rotatedPairComap n ⊥ ⊔ pairComap n ⊥; let z0 : Fin (2 * n) := ⟨0, by omega⟩
  have hstep {m : ℕ} (hm : m + 1 < 2 * n) :
      (⟨m + 1, hm⟩ : Fin (2 * n)) ∈ R.1.part ⟨m, by omega⟩ := by
    by_cases hev : m % 2 = 0
    · refine Finpartition.part_mono (Subtype.coe_le_coe.2 (le_sup_right : pairComap n ⊥ ≤ R)) _ ?_
      rw [mem_part_pairComap_bot]; dsimp; omega
    · refine Finpartition.part_mono
        (Subtype.coe_le_coe.2 (le_sup_left : rotatedPairComap n ⊥ ≤ R)) _ ?_
      rw [rotatedPairComap_def, mem_part_rotate_symm, mem_part_pairComap_bot,
        val_finRotate, val_finRotate]; dsimp; split_ifs <;> omega
  have hall (m : ℕ) (hm : m < 2 * n) : (⟨m, hm⟩ : Fin (2 * n)) ∈ R.1.part z0 := by
    induction m with
    | zero => exact R.1.mem_part_self.2 (mem_univ z0)
    | succ m ih =>
      have hm' : m < 2 * n := by omega
      rw [← (R.1.mem_part_iff_part_eq_part (mem_univ ⟨m, hm'⟩) (mem_univ z0)).1 (ih hm')]
      exact hstep hm
  have hz0_mem : R.1.part z0 ∈ R.1.parts := R.1.part_mem.2 (mem_univ z0)
  rw [Subset.antisymm (R.1.part_subset z0) fun x _ ↦ hall x.1 x.is_lt] at hz0_mem
  exact Subtype.ext (Finpartition.eq_top_of_mem_parts hz0_mem)

private lemma card_rotBlock {n : ℕ} (B : Finset (Fin n)) : #(rotBlock B) = 2 * #B := by
  have hcard : #{x ∈ (univ : Finset (Fin (2 * n))) | divTwo n x ∈ B} =
      #(B ×ˢ (univ : Finset (Fin 2))) :=
    card_bij (fun x _ ↦ (divTwo n x, ⟨(x : ℕ) % 2, by omega⟩))
      (fun x hx ↦ mem_product.2 ⟨(mem_filter.1 hx).2, mem_univ _⟩)
      (fun x1 _ x2 _ h ↦ Fin.ext (by
        have h1 : (x1 : ℕ) / 2 = (x2 : ℕ) / 2 := congrArg (fun p ↦ p.1.1) h
        have h2 : (x1 : ℕ) % 2 = (x2 : ℕ) % 2 := congrArg (fun p ↦ p.2.1) h
        omega))
      fun ⟨k, b⟩ hkb ↦ by
        have := b.is_lt; let x : Fin (2 * n) := ⟨2 * k.1 + b.1, by omega⟩
        have hxdiv : divTwo n x = k := Fin.ext (by dsimp [divTwo, x]; omega)
        exact ⟨x, mem_filter.2 ⟨mem_univ _, hxdiv ▸ (mem_product.1 hkb).1⟩,
          Prod.ext hxdiv (Fin.ext (by dsimp [x]; omega))⟩
  rw [rotBlock, card_map, hcard, card_product, card_univ, Fintype.card_fin, mul_comm]

private lemma even_card_of_mem_parts_rotatedPairComap {n : ℕ}
    (π : NoncrossingPartition (univ : Finset (Fin n)))
    {D : Finset (Fin (2 * n))} (hD : D ∈ (rotatedPairComap n π).1.parts) : Even #D := by
  rw [parts_rotatedPairComap] at hD; obtain ⟨B, -, rfl⟩ := mem_image.1 hD
  rw [card_rotBlock]; exact ⟨#B, Nat.two_mul #B⟩

private def restrictEven (n : ℕ) (σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))) :
    NoncrossingPartition (univ : Finset (Fin n)) :=
  let dbl : Fin n → Fin (2 * n) := fun k ↦ ⟨2 * k.1, by omega⟩
  have hsub : (univ : Finset (Fin n)).image dbl ≤ univ := subset_univ _
  comap ((StrictMono.monotone fun _ _ hab ↦ Fin.lt_def.2
    (by have := Fin.lt_def.1 hab; dsimp [dbl]; omega)).monotoneOn _)
    ⟨σ.1.restrict hsub, σ.2.restrict hsub⟩

private lemma restrictEven_rotatedPairComap {n : ℕ}
    (π : NoncrossingPartition (univ : Finset (Fin n))) :
    restrictEven n (rotatedPairComap n π) = π := by
  refine Subtype.ext <| Finpartition.ext_of_part fun a _ ↦ Finset.ext fun b ↦ ?_
  rw [restrictEven, coe_comap, Finpartition.mem_part_comap (mem_univ a),
    Finpartition.part_restrict _ _ (mem_image_of_mem _ (mem_univ a))]
  simp only [mem_univ, true_and, mem_inter, mem_image_of_mem _ (mem_univ b), and_true]
  rw [rotatedPairComap_def, mem_part_rotate_symm, mem_part_pairComap]
  have hdiv (k : Fin n) : divTwo n (finRotate (2 * n) ⟨2 * k.1, by omega⟩) = k := by
    ext; dsimp [divTwo]; rw [val_finRotate]; dsimp; have := k.is_lt; split_ifs <;> omega
  rw [hdiv a, hdiv b]

private lemma rotatedPairComap_restrictEven_of_le {n : ℕ}
    {σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))}
    (hle : rotatedPairComap n ⊥ ≤ σ) : rotatedPairComap n (restrictEven n σ) = σ := by
  have hrot_le : pairComap n ⊥ ≤ rotate (2 * n) σ := by
    simpa [rotatedPairComap_def] using (rotate (2 * n)).monotone hle
  obtain ⟨ρ₀, hρ₀⟩ := exists_comap_eq_iff.2
    (show comap ((monotone_divTwo n).monotoneOn _) ⊥ ≤ rotate (2 * n) σ by
      simpa [pairComap, OrderIso.map_bot] using hrot_le)
  have hσ : rotatedPairComap n (copyOrderIso (image_univ_divTwo n) ρ₀) = σ := by
    rw [rotatedPairComap_def]; apply (rotate (2 * n)).injective
    rw [OrderIso.apply_symm_apply]; simpa [pairComap] using hρ₀
  rw [← hσ, restrictEven_rotatedPairComap]

/-- *Bijection `{σ ∈ NC(2 * n) // σ ⊔ pairComap n ⊥ = ⊤ ∧ ∀ D ∈ σ.1.parts, Even #D} ≃ NC(n)`* via
`rotatedPairComap n`. -/
def evenBlockSupPairEquiv (n : ℕ) :
    {σ : NoncrossingPartition (univ : Finset (Fin (2 * n))) //
      σ ⊔ pairComap n ⊥ = ⊤ ∧ ∀ D ∈ σ.1.parts, Even #D} ≃
      NoncrossingPartition (univ : Finset (Fin n)) where
  toFun σ := restrictEven n σ.1
  invFun π := ⟨rotatedPairComap n π,
    top_le_iff.1 <| rotatedPairComap_bot_sup_pairComap_bot n ▸
      sup_le_sup_right ((rotatedPairComap n).monotone bot_le) _,
    fun _ hD ↦ even_card_of_mem_parts_rotatedPairComap π hD⟩
  left_inv σ := Subtype.ext <| rotatedPairComap_restrictEven_of_le
    (rotatedPairComap_bot_le_of_sup_pairComap_bot_eq_top σ.2.1 σ.2.2)
  right_inv π := restrictEven_rotatedPairComap π

/-- Two indices `a, b : Fin n` lie in the same block of `evenBlockSupPairEquiv n σ` iff `2 * a` and
`2 * b` lie in the same block of `σ`. -/
@[simp, grind =] theorem mem_part_evenBlockSupPairEquiv_apply (n : ℕ)
    (σ : {σ : NoncrossingPartition (univ : Finset (Fin (2 * n))) //
      σ ⊔ pairComap n ⊥ = ⊤ ∧ ∀ D ∈ σ.1.parts, Even #D}) (a b : Fin n) :
    b ∈ (evenBlockSupPairEquiv n σ).1.part a ↔
      (⟨2 * b.1, by omega⟩ : Fin (2 * n)) ∈ σ.1.1.part ⟨2 * a.1, by omega⟩ := by
  rw [evenBlockSupPairEquiv, Equiv.coe_fn_mk, restrictEven, coe_comap,
    Finpartition.mem_part_comap (mem_univ a),
    Finpartition.part_restrict _ _ (mem_image_of_mem _ (mem_univ a))]
  simp [mem_image_of_mem _ (mem_univ b)]

/-- Underlying partition of `(evenBlockSupPairEquiv n).symm π` is `rotatedPairComap n π`. -/
@[simp, grind =] theorem evenBlockSupPairEquiv_symm_apply_coe (n : ℕ)
    (π : NoncrossingPartition (univ : Finset (Fin n))) :
    ((evenBlockSupPairEquiv n).symm π).1 = rotatedPairComap n π := by
  rw [evenBlockSupPairEquiv]; rfl

end EvenBijection
end NoncrossingPartition

/-! ### Adjoint-product cumulants of R-diagonal elements and square cumulants of even elements -/

section ProductHelper

/-- *Product-of-pairs cumulant formula*: expanding `κ_n(w_{2k} * w_{2k + 1})` over all
`σ ∈ NC(2 * n)` complementary to the adjacent-pair partition `pairComap n ⊥`. -/
theorem freeCumulant_mul_pair_eq_sum {R A : Type*} [CommRing R] [Monoid A] (φ : A → R)
    {n : ℕ} (w : Fin (2 * n) → A) :
    freeCumulant φ (fun k : Fin n ↦ w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩) univ =
      ∑ σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))
        with σ ⊔ NoncrossingPartition.pairComap n ⊥ = ⊤,
        ∏ D ∈ σ.1.parts, freeCumulant φ w D := by
  have hf := (NoncrossingPartition.monotone_divTwo n).monotoneOn (univ : Finset (Fin (2 * n)))
  have himg := NoncrossingPartition.image_univ_divTwo n
  have hfib (k : Fin n) : fiberProd w univ (NoncrossingPartition.divTwo n) k =
      w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩ := by
    let i0 : Fin (2 * n) := ⟨2 * k.1, by omega⟩; let i1 : Fin (2 * n) := ⟨2 * k.1 + 1, by omega⟩
    have hset : {z ∈ (univ : Finset (Fin (2 * n))) | NoncrossingPartition.divTwo n z = k} =
        {i0, i1} := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
        NoncrossingPartition.divTwo, i0, i1]; omega
    have hlt : i0 < i1 := by rw [Fin.lt_def]; dsimp [i0, i1]; omega
    rw [fiberProd_def, hset, sort_pair _ hlt.le hlt.ne]; simp [i0, i1]
  have hbot : NoncrossingPartition.comap hf ⊥ = NoncrossingPartition.pairComap n ⊥ := by
    refine Subtype.ext <| Finpartition.ext ?_
    rw [NoncrossingPartition.coe_comap, NoncrossingPartition.coe_bot,
      NoncrossingPartition.parts_pairComap, Finpartition.parts_comap]
    have hb : (⊥ : Finpartition ((univ : Finset (Fin (2 * n))).image
          (NoncrossingPartition.divTwo n))).parts =
        (⊥ : Finpartition (univ : Finset (Fin n))).parts := by rw [himg]
    rw [hb]; rfl
  conv_lhs => rw [← himg]
  rw [freeCumulant_congr φ (b := fiberProd w univ (NoncrossingPartition.divTwo n))
      (fun k _ ↦ (hfib k).symm), freeCumulant_fiberProd_eq_sum_prod φ w hf, hbot]

private lemma freeCumulant_mul_eq_sum_rotBlock {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) {n : ℕ} (x y : Fin n → A)
    (hodd : ∀ D : Finset (Fin (2 * n)), Odd #D →
      freeCumulant φ (fun i : Fin (2 * n) ↦
        if Even (i : ℕ) then x ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩) D = 0) :
    freeCumulant φ (fun k : Fin n ↦ x k * y k) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        ∏ B ∈ π.1.parts, freeCumulant φ (fun i : Fin (2 * n) ↦
          if Even (i : ℕ) then x ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩)
          (NoncrossingPartition.rotBlock B) := by
  classical
  let w : Fin (2 * n) → A := fun i ↦
    if Even (i : ℕ) then x ⟨(i : ℕ) / 2, by omega⟩ else y ⟨(i : ℕ) / 2, by omega⟩
  have hpair : (fun k : Fin n ↦ x k * y k) =
      fun k : Fin n ↦ w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩ := funext fun k ↦ by
    have hev0 : Even (2 * k.1) := ⟨k.1, by omega⟩
    have hodd1 : ¬Even (2 * k.1 + 1) := by rw [Nat.even_iff]; omega
    have hk1 : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    simp [w, hev0, hodd1, hk1]
  rw [hpair, freeCumulant_mul_pair_eq_sum]
  have hsplit : ∑ σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))
        with σ ⊔ NoncrossingPartition.pairComap n ⊥ = ⊤, ∏ D ∈ σ.1.parts, freeCumulant φ w D =
      ∑ σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))
        with σ ⊔ NoncrossingPartition.pairComap n ⊥ = ⊤ ∧ ∀ D ∈ σ.1.parts, Even #D,
          ∏ D ∈ σ.1.parts, freeCumulant φ w D := by
    refine (sum_subset (fun σ hσ ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hσ).2.1⟩)
      fun σ hσ hnot ↦ ?_).symm
    have hneven : ¬∀ D ∈ σ.1.parts, Even #D :=
      fun hev ↦ hnot (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hσ).2, hev⟩)
    push Not at hneven; obtain ⟨D, hD, hDodd⟩ := hneven
    exact prod_eq_zero hD (hodd D hDodd)
  rw [hsplit, sum_subtype _ fun σ ↦ by rw [mem_filter, and_iff_right (mem_univ σ)]]
  refine Fintype.sum_equiv (NoncrossingPartition.evenBlockSupPairEquiv n) _ _ fun σ ↦ ?_
  conv_lhs =>
    rw [← (NoncrossingPartition.evenBlockSupPairEquiv n).symm_apply_apply σ,
      NoncrossingPartition.evenBlockSupPairEquiv_symm_apply_coe]
  rw [NoncrossingPartition.parts_rotatedPairComap, prod_image fun B _ C _ hBC ↦ by
    have h' := map_injective (finRotate (2 * n)).symm.toEmbedding hBC
    ext k; have hk := Finset.ext_iff.1 h' ⟨2 * k.1, by omega⟩
    have hd : NoncrossingPartition.divTwo n ⟨2 * k.1, by omega⟩ = k :=
      Fin.ext (by dsimp [NoncrossingPartition.divTwo]; omega)
    simpa only [mem_filter, mem_univ, true_and, hd] using hk]

private lemma boxedConvolution_mk_one_subst_eq {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : constantCoeff g = 1) :
    g.subst (X * g.boxedConvolution (PowerSeries.mk 1)) =
      g.boxedConvolution (PowerSeries.mk 1) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_polynomial_freeCumulantSeries_eq g hg
  rw [boxedConvolution_freeCumulantSeries_mk_one Polynomial.X hφ]
  exact freeCumulantSeries_subst_X_mul_momentSeries Polynomial.X hφ

private lemma firstPartSumAux_eq_coeff_subst {R α : Type*} [CommRing R] [LinearOrder α]
    {C M : R⟦X⟧} (hZ : ∀ u : Finset α,
      ∑ P : NoncrossingPartition u, ∏ B ∈ P.1.parts, coeff #B C = coeff #u M)
    (t : Finset α) (m : α) (hm : ∀ y ∈ t, m ≤ y) (hmt : t.Nonempty → m ∈ t) (f : R⟦X⟧) :
    (∑ P : NoncrossingPartition t,
      coeff #(P.1.part m) f * ∏ B ∈ P.1.parts with m ∉ B, coeff #B C) =
      coeff #t (f.subst (X * M)) := by
  induction hk : #t using Nat.strong_induction_on generalizing t f with
  | _ k ih =>
  obtain rfl | hne := t.eq_empty_or_nonempty
  · have h0 : coeff 0 (f.subst (X * M)) = coeff 0 f := by
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
      exact constantCoeff_subst_of_constantCoeff_zero (S := R) (by simp [← constantCoeff_eq]) f
    rw [← hk, card_empty, h0, Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 rfl,
      filter_empty, prod_empty, mul_one,
      (default : NoncrossingPartition _).1.part_eq_empty.2 (notMem_empty m), card_empty]
  have hmin : t.min' hne = m := le_antisymm (min'_le t m (hmt hne)) (le_min' t hne m hm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (hk ▸ hne.card_pos.ne')
  have hlt {x : α} (hx : x ∈ t) {p : α → Prop} [DecidablePred p] (hp : ¬p x) :
      #{y ∈ t | p y} < k + 1 := hk ▸ card_lt_card (filter_ssubset.2 ⟨x, hx, hp⟩)
  set S := (mk fun p ↦ coeff (p + 1) f).subst (X * M)
  have h := Finset.sum_card_filter_lt_card_filter_gt t fun i j ↦ coeff i S * coeff j M
  rw [hk, Nat.add_sub_cancel] at h
  rw [← hmin,
    NoncrossingPartition.sum_mul_prod_eq_sum_mul_sum hne (fun B ↦ coeff #B f) fun B ↦ coeff #B C,
    coeff_succ_subst_X_mul, mul_comm M, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ coeff i S * coeff j M, ← h]
  refine sum_congr rfl fun x hx ↦ ?_
  have hshift (L : NoncrossingPartition {y ∈ t | y < x}) :
      coeff #(insert x (L.1.part m)) f = coeff #(L.1.part m) (mk fun p ↦ coeff (p + 1) f) := by
    rw [card_insert_of_notMem fun h ↦ lt_irrefl x (mem_filter.1 (L.1.part_subset m h)).2, coeff_mk]
  simp_rw [hmin, hshift]; rw [hZ {y ∈ t | x < y}]; congr 1
  exact ih _ (hlt (p := (· < x)) hx (lt_irrefl x)) {z ∈ t | z < x}
    (fun y hy ↦ hm y (mem_filter.1 hy).1)
    (fun ⟨y, hy⟩ ↦ mem_filter.2
      ⟨hmt hne, (hm y (mem_filter.1 hy).1).trans_lt (mem_filter.1 hy).2⟩) _ rfl
end ProductHelper

section RDiagonalAdjointProduct
variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] [StarRing A]
  {φ : A →ₗ[R] R} {a : A}

/-- *Adjoint-product free cumulants of an `R`-diagonal element*: for `n ≠ 0`, `κ_n(a * star a)`
sums over `π ∈ NC(n)` weighting `π(0)` by `α_{#π(0) - 1}` and other blocks `B` by `β_{#B - 1}`. -/
theorem IsRDiagonal.freeCumulant_mul_star_const (h : IsRDiagonal φ a) {n : ℕ} (hn : n ≠ 0) :
    freeCumulant φ (fun _ : Fin n ↦ a * Star.star a) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        rDiagonalDeterminingSequence φ a false (#(π.1.part ⟨0, Nat.pos_of_ne_zero hn⟩) - 1) *
          ∏ B ∈ π.1.parts with (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∉ B,
            rDiagonalDeterminingSequence φ a true (#B - 1) := by
  classical
  let w : Fin (2 * n) → A := fun i ↦ if Even (i : ℕ) then a else Star.star a
  have hodd (D : Finset (Fin (2 * n))) (hD : Odd #D) : freeCumulant φ w D = 0 := by
    obtain ⟨k, hk⟩ := hD
    rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin, Function.comp_def,
      show (fun i : Fin #D ↦ w (D.orderEmbOfFin rfl i)) = fun i : Fin #D ↦
        if !decide (Even ((D.orderEmbOfFin rfl i : Fin (2 * n)) : ℕ)) then Star.star a else a from
        funext fun i ↦ by
          dsimp [w]; by_cases hev : Even ((D.orderEmbOfFin rfl i : Fin (2 * n)) : ℕ) <;> simp [hev]]
    exact h.freeCumulant_eq_zero (by omega) _ fun ⟨m, _, hm, _⟩ ↦ by omega
  rw [freeCumulant_mul_eq_sum_rotBlock φ (fun _ ↦ a) (fun _ ↦ Star.star a) hodd]
  refine sum_congr rfl fun π _ ↦ ?_
  let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  rw [π.1.prod_parts_eq_mul_prod_filter_notMem (mem_univ k0)]
  have heval {B : Finset (Fin n)} (hB : B ∈ π.1.parts) :
      freeCumulant φ w (NoncrossingPartition.rotBlock B) =
        rDiagonalDeterminingSequence φ a (!decide (k0 ∈ B)) (#B - 1) := by
    set D := NoncrossingPartition.rotBlock B
    have hD_mem : D ∈ (NoncrossingPartition.rotatedPairComap n π).1.parts :=
      (NoncrossingPartition.parts_rotatedPairComap n π).symm ▸ mem_image_of_mem _ hB
    have hBne := π.1.nonempty_of_mem_parts hB
    have hcardD : #D = 2 * (#B - 1 + 1) := by
      have hc : #D = 2 * #B := NoncrossingPartition.card_rotBlock B
      have := hBne.card_pos; omega
    have hDne : D.Nonempty := by rw [← card_pos, hcardD]; omega
    let e := D.orderEmbOfFin rfl
    have he_surj {z : Fin (2 * n)} (hz : z ∈ D) : ∃ j, e j = z := by
      simpa using (show z ∈ univ.image e by rwa [image_orderEmbOfFin_univ])
    have hpar0 : Even ((e ⟨0, hDne.card_pos⟩ : Fin (2 * n)) : ℕ) ↔ k0 ∈ B := by
      have hmem (z : Fin (2 * n)) :
          z ∈ D ↔ NoncrossingPartition.divTwo n (finRotate (2 * n) z) ∈ B := by
        dsimp [D]; rw [NoncrossingPartition.rotBlock, mem_map_equiv]; simp
      have he0_le (z : Fin (2 * n)) (hz : z ∈ D) : e ⟨0, hDne.card_pos⟩ ≤ z := by
        obtain ⟨j, rfl⟩ := he_surj hz; exact e.monotone (Fin.le_def.2 (Nat.zero_le _))
      by_cases hk0 : k0 ∈ B
      · have hz0 : (⟨0, by omega⟩ : Fin (2 * n)) ∈ D := (hmem _).2 <| by
          convert hk0; ext; dsimp [NoncrossingPartition.divTwo, k0]
          rw [NoncrossingPartition.val_finRotate]; dsimp; split_ifs <;> omega
        rw [le_antisymm (he0_le _ hz0) (Fin.le_def.2 (Nat.zero_le _))]
        exact iff_of_true Even.zero hk0
      · refine iff_of_false ?_ hk0
        let k := B.min' hBne; have hkB := B.min'_mem hBne
        have : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hk0 ((Fin.ext h0 : k = k0) ▸ hkB)
        let m : Fin (2 * n) := ⟨2 * k.1 - 1, by omega⟩
        have hm_in : m ∈ D := (hmem m).2 <| by
          convert hkB; ext; dsimp [NoncrossingPartition.divTwo, m]
          rw [NoncrossingPartition.val_finRotate]; dsimp; have := k.is_lt; split_ifs <;> omega
        have hm_le : m ≤ e ⟨0, hDne.card_pos⟩ := by
          let w0 := e ⟨0, hDne.card_pos⟩
          have hkle : k ≤ NoncrossingPartition.divTwo n (finRotate (2 * n) w0) :=
            B.min'_le _ ((hmem w0).1 (orderEmbOfFin_mem D rfl _))
          rw [Fin.le_def] at hkle ⊢; dsimp [NoncrossingPartition.divTwo] at hkle
          rw [NoncrossingPartition.val_finRotate] at hkle; dsimp [m]; split_ifs at hkle <;> omega
        rw [le_antisymm (he0_le _ hm_in) hm_le]; dsimp [m]; rw [Nat.even_iff]; omega
    have hj_par (val : ℕ) (hval : val < #D) :
        Even ((e ⟨val, hval⟩ : Fin (2 * n)) : ℕ) ↔ (k0 ∈ B ↔ Even val) := by
      induction val with
      | zero => simpa using hpar0
      | succ r ihr =>
        let ir : Fin #D := ⟨r, by omega⟩; let ir1 : Fin #D := ⟨r + 1, hval⟩
        have hstep : ∀ z ∈ D, ¬(e ir < z ∧ z < e ir1) := fun z hz ⟨h1, h2⟩ ↦ by
          obtain ⟨j, rfl⟩ := he_surj hz
          have hj1 := Fin.lt_def.1 (e.lt_iff_lt.1 h1); have hj2 := Fin.lt_def.1 (e.lt_iff_lt.1 h2)
          dsimp [ir, ir1] at hj1 hj2; omega
        have hcons := NoncrossingPartition.not_even_iff_even_of_consecutive
          (fun E hE ↦ NoncrossingPartition.even_card_of_mem_parts_rotatedPairComap π hE) hD_mem
          (orderEmbOfFin_mem D rfl ir) (orderEmbOfFin_mem D rfl ir1)
          (e.strictMono (by rw [Fin.lt_def]; dsimp [ir, ir1]; omega)) hstep
        have ih' := ihr (by omega); rw [Nat.even_add_one]; tauto
    let f : Fin (2 * (#B - 1 + 1)) ↪o Fin (2 * n) :=
      (Fin.castOrderIso hcardD.symm).toOrderEmbedding.trans e
    have himg_f : (univ : Finset (Fin (2 * (#B - 1 + 1)))).image f = D := by
      ext z; simp only [f, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, mem_image,
        mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ orderEmbOfFin_mem D rfl _, fun hz ↦ ?_⟩
      obtain ⟨j, rfl⟩ := he_surj hz; exact ⟨Fin.castOrderIso hcardD j, by simp⟩
    rw [← himg_f, ← freeCumulant_comp_of_strictMonoOn φ (f.strictMono.strictMonoOn _),
      rDiagonalDeterminingSequence_def]
    congr 1; funext i; simp only [Function.comp_apply, f, RelEmbedding.trans_apply,
      OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, rDiagonalWord_apply]
    have hip := hj_par i.1 (hcardD.symm ▸ i.is_lt); dsimp [w]
    change (if Even ((e ⟨i.1, _⟩ : Fin (2 * n)) : ℕ) then a else Star.star a) =
      if (if Even (i : ℕ) then !decide (k0 ∈ B) else !!decide (k0 ∈ B)) then Star.star a else a
    by_cases hk0B : k0 ∈ B <;> by_cases hi_ev : Even (i : ℕ) <;> simp [hk0B, hi_ev, hip]
  rw [heval (π.1.part_mem.2 (mem_univ k0)), decide_eq_true (π.1.mem_part_self.2 (mem_univ k0)),
    Bool.not_true]
  congr 1; refine prod_congr rfl fun B hB ↦ ?_
  rw [heval (mem_filter.1 hB).1, decide_eq_false (mem_filter.1 hB).2, Bool.not_false]

/-- *Free cumulant series of `a * star a` for an `R`-diagonal element*:
`C_{φ, a * star a}(X) = f_a(X * (f_{star a} ⊠ ζ)(X))`. -/
theorem IsRDiagonal.freeCumulantSeries_mul_star (h : IsRDiagonal φ a) :
    freeCumulantSeries φ (a * Star.star a) = (rDiagonalSeries φ a false).subst
      (X * (rDiagonalSeries φ a true).boxedConvolution (PowerSeries.mk 1)) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_freeCumulantSeries,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero (S := R) (by simp [← constantCoeff_eq]),
      constantCoeff_rDiagonalSeries, Algebra.algebraMap_self_apply]
  · have hg0 := constantCoeff_rDiagonalSeries φ a true
    have hsub := firstPartSumAux_eq_coeff_subst (C := rDiagonalSeries φ a true)
      (M := (rDiagonalSeries φ a true).boxedConvolution (PowerSeries.mk 1))
      (NoncrossingPartition.sum_prod_coeff_eq_coeff_of_subst_eq hg0
        (boxedConvolution_mk_one_subst_eq hg0))
      (univ : Finset (Fin n)) ⟨0, Nat.pos_of_ne_zero hn⟩
      (fun _ _ ↦ Fin.le_def.2 (Nat.zero_le _)) (fun _ ↦ mem_univ _) (rDiagonalSeries φ a false)
    rw [card_univ, Fintype.card_fin] at hsub
    rw [coeff_freeCumulantSeries, h.freeCumulant_mul_star_const hn, ← hsub]
    refine sum_congr rfl fun π _ ↦ ?_
    let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hpos {B : Finset (Fin n)} (hB : B ∈ π.1.parts) : #B = #B - 1 + 1 := by
      have := (π.1.nonempty_of_mem_parts hB).card_pos; omega
    congr 1
    · conv_rhs => rw [hpos (π.1.part_mem.2 (mem_univ k0)), coeff_succ_rDiagonalSeries]
    · exact prod_congr rfl fun B hB ↦ by
        conv_rhs => rw [hpos (mem_filter.1 hB).1, coeff_succ_rDiagonalSeries]

/-- *Free cumulant series of `star a * a` for an `R`-diagonal element*. -/
theorem IsRDiagonal.freeCumulantSeries_star_mul (h : IsRDiagonal φ a) :
    freeCumulantSeries φ (Star.star a * a) = (rDiagonalSeries φ a true).subst
      (X * (rDiagonalSeries φ a false).boxedConvolution (PowerSeries.mk 1)) := by
  simpa using h.star.freeCumulantSeries_mul_star

/-- When `f_a = f_{star a}`, the cumulant series of `a * star a` simplifies to `f_a ⊠ ζ`. -/
theorem IsRDiagonal.freeCumulantSeries_mul_star_of_rDiagonalSeries_eq (h : IsRDiagonal φ a)
    (heq : rDiagonalSeries φ a false = rDiagonalSeries φ a true) :
    freeCumulantSeries φ (a * Star.star a) =
      (rDiagonalSeries φ a false).boxedConvolution (PowerSeries.mk 1) := by
  rw [h.freeCumulantSeries_mul_star, ← heq,
    boxedConvolution_mk_one_subst_eq (constantCoeff_rDiagonalSeries φ a false)]

/-- For `R`-diagonal `a`, `f_a = f_{star a}` iff `a * star a` and `star a * a` share cumulants. -/
theorem IsRDiagonal.rDiagonalSeries_eq_iff (h : IsRDiagonal φ a) :
    rDiagonalSeries φ a false = rDiagonalSeries φ a true ↔
      freeCumulantSeries φ (a * Star.star a) = freeCumulantSeries φ (Star.star a * a) := by
  refine ⟨fun heq ↦ by rw [h.freeCumulantSeries_mul_star, h.freeCumulantSeries_star_mul, heq],
    fun hC ↦ ?_⟩
  suffices ∀ m : ℕ, rDiagonalDeterminingSequence φ a false m =
      rDiagonalDeterminingSequence φ a true m by
    ext (_ | m) <;> simp [coeff_zero_eq_constantCoeff_apply, this]
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hn : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hc := congrArg (coeff (m + 1)) hC
    rw [coeff_freeCumulantSeries, coeff_freeCumulantSeries, h.freeCumulant_mul_star_const hn] at hc
    have hc' := h.star.freeCumulant_mul_star_const hn
    simp only [star_star, rDiagonalDeterminingSequence_star, Bool.not_false, Bool.not_true] at hc'
    rw [hc'] at hc; classical
    let k0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let topNC : NoncrossingPartition (univ : Finset (Fin (m + 1))) := ⊤
    rw [← add_sum_erase univ _ (mem_univ topNC), ← add_sum_erase univ _ (mem_univ topNC)] at hc
    have hsub_eq :
        ∑ π ∈ univ.erase topNC,
          rDiagonalDeterminingSequence φ a false (#(π.1.part k0) - 1) *
            (∏ B ∈ π.1.parts with k0 ∉ B, rDiagonalDeterminingSequence φ a true (#B - 1)) =
        ∑ π ∈ univ.erase topNC,
          rDiagonalDeterminingSequence φ a true (#(π.1.part k0) - 1) *
            (∏ B ∈ π.1.parts with k0 ∉ B, rDiagonalDeterminingSequence φ a false (#B - 1)) := by
      refine sum_congr rfl fun π hπ ↦ ?_
      have hlt_part {B : Finset (Fin (m + 1))} (hB : B ∈ π.1.parts) : #B - 1 < m := by
        have := (π.1.nonempty_of_mem_parts hB).card_pos
        have hBlt : #B < m + 1 := by
          simpa using card_lt_card (ssubset_of_subset_of_ne (π.1.le hB) fun hBu ↦
            (mem_erase.1 hπ).1 (Subtype.ext <| Finpartition.eq_top_of_mem_parts (hBu ▸ hB)))
        omega
      rw [ih _ (hlt_part (π.1.part_mem.2 (mem_univ k0)))]
      exact congrArg _ (prod_congr rfl fun B hBf ↦ (ih _ (hlt_part (mem_filter.1 hBf).1)).symm)
    rw [hsub_eq] at hc
    have hcancel := add_right_cancel hc
    have hflt : ({B ∈ ({univ} : Finset (Finset (Fin (m + 1)))) | k0 ∉ B}) = ∅ := by
      ext B; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl; exact not_not.2 (mem_univ k0)
    simpa [show (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin (m + 1)) = k0 from rfl, topNC,
      Finpartition.part_top (mem_univ k0),
      Finpartition.parts_top (univ_nonempty (α := Fin (m + 1))).ne_empty, hflt] using hcancel

/-- For `R`-diagonal `a`, `f_a = f_{star a}` iff `a * star a` and `star a * a` share all moments. -/
theorem IsRDiagonal.rDiagonalSeries_eq_iff_apply_pow_eq (h : IsRDiagonal φ a) :
    rDiagonalSeries φ a false = rDiagonalSeries φ a true ↔
      ∀ n : ℕ, φ ((a * Star.star a) ^ n) = φ ((Star.star a * a) ^ n) := by
  rw [h.rDiagonalSeries_eq_iff, freeCumulantSeries_eq_iff_momentSeries_eq _ h.apply_one h.apply_one]
  exact ⟨fun hm n ↦ by simpa using congrArg (coeff n) hm,
    fun hm ↦ PowerSeries.ext fun n ↦ by simpa using hm n⟩

/-- *Selfadjoint `R`-diagonal degeneracy*: for `IsSelfAdjoint a`, `IsRDiagonal φ a` iff `φ 1 = 1`
and `∀ m ≠ 0, φ (a ^ m) = 0`. -/
theorem isRDiagonal_iff_of_isSelfAdjoint (ha : IsSelfAdjoint a) :
    IsRDiagonal φ a ↔ φ 1 = 1 ∧ ∀ m : ℕ, m ≠ 0 → φ (a ^ m) = 0 := by
  have hword {m : ℕ} (w : Fin m → Bool) :
      (fun i : Fin m ↦ if w i then star a else a) = fun _ ↦ a := by
    funext i; cases w i <;> simp [ha.star_eq]
  have hnot_alt {m : ℕ} :
      ¬∃ k c, m = 2 * (k + 1) ∧ ∀ i : Fin m, false = rDiagonalWord c m i := by
    rintro ⟨k, c, rfl, hc⟩
    have h0 := hc ⟨0, by omega⟩; have h1 := hc ⟨1, by omega⟩
    rw [rDiagonalWord_apply, ite_eq_left Even.zero] at h0
    rw [rDiagonalWord_apply, ite_eq_right (by decide : ¬Even (1 : ℕ))] at h1
    cases c <;> [cases h1; cases h0]
  refine ⟨fun h ↦ ⟨h.apply_one, fun m hm ↦ ?_⟩, fun ⟨h1, hm⟩ ↦ ⟨h1, fun {m} hm0 w _ ↦ ?_⟩⟩
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    rw [← Fintype.card_fin m, ← card_univ,
      apply_pow_card_eq_sum_prod_freeCumulant φ a (univ_nonempty (α := Fin m))]
    refine sum_eq_zero fun π _ ↦ ?_
    obtain ⟨B, hB⟩ := π.1.parts_nonempty (univ_nonempty (α := Fin m)).ne_empty
    refine prod_eq_zero hB ?_
    rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin, Function.comp_def]
    have hz := h.freeCumulant_eq_zero (π.1.nonempty_of_mem_parts hB).card_pos.ne'
      (fun _ ↦ false) hnot_alt
    rwa [hword] at hz
  · rw [hword, freeCumulant_eq_sum_mu_mul_partitionMoment]
    refine sum_eq_zero fun π _ ↦ ?_
    have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
    obtain ⟨B, hB⟩ := π.1.parts_nonempty (univ_nonempty (α := Fin m)).ne_empty
    rw [partitionMoment_const, prod_eq_zero hB (hm #B (π.1.nonempty_of_mem_parts hB).card_pos.ne'),
      mul_zero]

end RDiagonalAdjointProduct
end TauCeti

namespace ProbabilityTheory
section EvenSquare
variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {φ : A →ₗ[R] R} {a : A}

/-- *Square free cumulants of an even element* (no `StarRing` required): the `n`-th free cumulant
of `a ^ 2` is `∑_{π ∈ NC(n)} ∏_{B ∈ π} κ_{2 * #B}^φ(a, …, a)`. -/
theorem IsEvenElement.freeCumulant_sq_const (h : IsEvenElement φ a) (n : ℕ) :
    freeCumulant φ (fun _ : Fin n ↦ a ^ 2) univ =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        ∏ B ∈ π.1.parts, freeCumulant φ (fun _ : Fin (2 * #B) ↦ a) univ := by
  have hsq : (fun _ : Fin n ↦ a ^ 2) = fun _ : Fin n ↦ a * a := funext fun _ ↦ sq a
  rw [hsq, TauCeti.freeCumulant_mul_eq_sum_rotBlock φ (fun _ ↦ a) (fun _ ↦ a)
    (fun D hD ↦ by simp only [ite_self]; exact h.freeCumulant_const_of_odd hD)]
  simp only [ite_self]
  refine sum_congr rfl fun π _ ↦ prod_congr rfl fun B _ ↦ ?_
  rw [freeCumulant_const_eq_coeff_freeCumulantSeries,
    TauCeti.NoncrossingPartition.card_rotBlock B, coeff_freeCumulantSeries]

/-- *Free cumulant series of the square of an even element*: `f_{φ, a}^{\mathrm{even}} ⊠ ζ`. -/
theorem IsEvenElement.freeCumulantSeries_sq (h : IsEvenElement φ a) : freeCumulantSeries φ (a ^ 2) =
    (evenFreeCumulantSeries φ a).boxedConvolution (PowerSeries.mk 1) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff_apply]
  · simp [coeff_freeCumulantSeries, h.freeCumulant_sq_const n, coeff_boxedConvolution hn, coeff_mk]

/-- *Moment series of the square of an even element*: `f_{φ, a}^{\mathrm{even}} ⊠ (ζ ⊠ ζ)`. -/
theorem IsEvenElement.momentSeries_sq (h : IsEvenElement φ a) : momentSeries φ (a ^ 2) =
    (evenFreeCumulantSeries φ a).boxedConvolution
      ((PowerSeries.mk 1).boxedConvolution (PowerSeries.mk 1)) := by
  rw [← boxedConvolution_freeCumulantSeries_mk_one (a ^ 2) h.apply_one,
    h.freeCumulantSeries_sq, boxedConvolution_assoc]

end EvenSquare
end ProbabilityTheory

namespace TauCeti
section SemicircularSquare
variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {φ : A →ₗ[R] R} {a : A} {v : R}

/-- *Square free cumulants of a semicircular element*: for semicircular `a` of variance `v`,
`κ_n^φ(a ^ 2, …, a ^ 2) = v ^ n` for every `n : ℕ`. -/
theorem IsSemicircular.freeCumulant_sq_const (h : IsSemicircular φ a v) (n : ℕ) :
    freeCumulant φ (fun _ : Fin n ↦ a ^ 2) univ = v ^ n := by
  rw [h.isEvenElement.freeCumulant_sq_const n, Fintype.sum_eq_single ⊥]
  · have hbot (B : Finset (Fin n))
        (hB : B ∈ (⊥ : NoncrossingPartition (univ : Finset (Fin n))).1.parts) :
        freeCumulant φ (fun _ : Fin (2 * #B) ↦ a) univ = v := by
      rw [NoncrossingPartition.coe_bot] at hB
      have hcard : #B = 1 := Finpartition.eq_bot_iff_forall_card_eq_one.1 rfl B hB
      have : Nonempty (Fin (2 * #B)) := ⟨⟨0, by omega⟩⟩
      simpa [hcard] using h.freeCumulant_const (univ_nonempty (α := Fin (2 * #B)))
    rw [prod_congr rfl hbot, prod_const, NoncrossingPartition.coe_bot, Finpartition.card_bot,
      card_univ, Fintype.card_fin]
  · intro π hπ
    have hnot : ¬∀ B ∈ π.1.parts, #B = 1 := fun hall ↦
      hπ (Subtype.ext (Finpartition.eq_bot_iff_forall_card_eq_one.2 hall))
    push Not at hnot; obtain ⟨B, hB, hBne⟩ := hnot
    have hpos : 0 < #B := (π.1.nonempty_of_mem_parts hB).card_pos
    have : Nonempty (Fin (2 * #B)) := ⟨⟨0, by omega⟩⟩
    exact prod_eq_zero hB <| by
      simpa [show 2 * #B ≠ 2 by omega] using
        h.freeCumulant_const (univ_nonempty (α := Fin (2 * #B)))

end SemicircularSquare
end TauCeti
