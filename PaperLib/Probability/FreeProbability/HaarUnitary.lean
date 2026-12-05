module

public import PaperLib.Probability.FreeProbability.Even
public import Mathlib.Algebra.Ring.Action.ConjAct
public import TauCeti.Probability.FreeProbability.StarIndependence

import TauCeti.Algebra.Star.Unitary
import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Associative

/-!
# Haar Unitary Elements, Group Symmetries, Polar R-Diagonality, and Conjugation Freeness

Haar unitaries in unital `⋆`-algebras over commutative semirings and rings, universal `⋆`-word laws,
group symmetries, Laurent models on `AddMonoidAlgebra R ℤ`, `R`-diagonality with signed Catalan
cumulants, polar `R`-diagonality, and `ℤ`-freeness of conjugates without traciality.

## Main declarations
- `ProbabilityTheory.IsHaarUnitary`, `ProbabilityTheory.IsHaarUnitary.toUnitary`,
  `ProbabilityTheory.IsHaarUnitary.toUnits`, `Unitary.prod_map_bool_ite`,
  `ProbabilityTheory.IsHaarUnitary.starDistribution_eq`: Haar unitaries and universal `⋆`-law.
- `ProbabilityTheory.IsHaarUnitary.star`, `ProbabilityTheory.IsHaarUnitary.zpow_of_ne_zero`,
  `TauCeti.IsFreelyIndependent.isHaarUnitary_mul_of_mem_unitary`, `AddMonoidAlgebra.groupStarRing`,
  `ProbabilityTheory.laurentIdFunctional`, `ProbabilityTheory.exists_isHaarUnitary_and_not`:
  group permanence and Laurent witnesses.
- `ProbabilityTheory.IsHaarUnitary.isRDiagonal`, `ProbabilityTheory.IsHaarUnitary.rDiagonalSeries`,
  `ProbabilityTheory.IsHaarUnitary.rDiagonalDeterminingSequence`,
  `TauCeti.IsFreelyIndependent.isRDiagonal_mul_right`,
  `TauCeti.IsFreelyIndependent.rDiagonalSeries_mul_of_isSelfAdjoint`: `R`-diagonality and polar
  products.
- `ProbabilityTheory.conjUnitPowSubalgebra`, `TauCeti.IsFreelyIndependent.apply_zpow_mul_zpow_neg`,
  `TauCeti.IsFreelyIndependent.conjUnitPowSubalgebra`: expectation invariance and `ℤ`-freeness of
  integer-power conjugated subalgebras without traciality.
-/
public section
open Finset PowerSeries TauCeti TauCeti.NoncrossingPartition

private lemma map_withStar_unit {A : Type*} [Star A] (u : A) (w : List (Unit × Bool)) :
    w.map (StarPolynomial.withStar fun _ : Unit ↦ u) =
      (w.map Prod.snd).map fun b ↦ if b then star u else u := by
  rw [List.map_map]; exact congrArg (List.map · w) (funext fun p ↦ StarPolynomial.withStar_def _ p)
namespace Unitary
section WordReduction
variable {A : Type*} [Monoid A] [StarMul A] {u : A}
/-- Ordered products in `{u, star u}` for `u ∈ unitary A` equal `toUnits ⟨u, hu⟩ ^ (p - q)`. -/
theorem prod_map_bool_ite_eq_zpow (hu : u ∈ unitary A) (w : List Bool) : (w.map fun b ↦ if b then
    star u else u).prod = ((toUnits ⟨u, hu⟩ ^ ((w.count false : ℤ) - w.count true) : Aˣ) : A) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, List.prod_cons, ih]
    · rw [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true), show
        ((w.count false + 1 : ℕ) : ℤ) - w.count true = 1 + (w.count false - w.count true) by omega,
        zpow_add, zpow_one, Units.val_mul]; rfl
    · rw [List.count_cons_of_ne (by decide : true ≠ false), List.count_cons_self, show
        (w.count false : ℤ) - (w.count true + 1 : ℕ) = -1 + (w.count false - w.count true) by omega,
        zpow_add, zpow_neg_one, Units.val_mul]; rfl

/-- For `u ∈ unitary A`, a word in `{u, star u}` reduces to `u ^ (p - q)` or `star u ^ (q - p)`. -/
theorem prod_map_bool_ite (hu : u ∈ unitary A) (w : List Bool) :
    (w.map fun b ↦ if b then star u else u).prod = if w.count true ≤ w.count false then
      u ^ (w.count false - w.count true) else star u ^ (w.count true - w.count false) := by
  rw [prod_map_bool_ite_eq_zpow hu w]; by_cases hle : w.count true ≤ w.count false
  · rw [ite_eq_left hle, show (w.count false : ℤ) - w.count true = ((w.count false - w.count true :
      ℕ) : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  · rw [ite_eq_right hle, show (w.count false : ℤ) - w.count true = -((w.count true -
      w.count false : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl

/-- Single-variable `withStar` words for `u ∈ unitary A` reduce to powers of `u` or `star u`. -/
theorem prod_map_withStar_unit (hu : u ∈ unitary A) (w : List (Unit × Bool)) :
    (w.map (StarPolynomial.withStar fun _ : Unit ↦ u)).prod = if (w.map Prod.snd).count true ≤
      (w.map Prod.snd).count false then u ^ ((w.map Prod.snd).count false -
        (w.map Prod.snd).count true) else star u ^ ((w.map Prod.snd).count true -
          (w.map Prod.snd).count false) := by rw [map_withStar_unit, prod_map_bool_ite hu]
end WordReduction
end Unitary
namespace ProbabilityTheory
section Defs
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
/-- `u : A` is a *Haar unitary* for `φ : A →ₗ[R] R` if `u ∈ unitary A`, `φ 1 = 1`, and
`φ (u ^ k) = 0` and `φ (star u ^ k) = 0` for every nonzero `k : ℕ`. -/
def IsHaarUnitary (φ : A →ₗ[R] R) (u : A) : Prop :=
  u ∈ unitary A ∧ φ 1 = 1 ∧ ∀ k : ℕ, k ≠ 0 → φ (u ^ k) = 0 ∧ φ (star u ^ k) = 0

/-- Unfolds `IsHaarUnitary φ u` into unitarity, normalization `φ 1 = 1`, and vanishing of nonzero
powers of `u` and `star u`. -/
@[simp, grind =] theorem isHaarUnitary_iff {φ : A →ₗ[R] R} {u : A} : IsHaarUnitary φ u ↔
    u ∈ unitary A ∧ φ 1 = 1 ∧ ∀ k : ℕ, k ≠ 0 → φ (u ^ k) = 0 ∧ φ (star u ^ k) = 0 := Iff.rfl

/-- Characterization of `IsHaarUnitary` via `star u * u = 1` and `u * star u = 1`. -/
theorem isHaarUnitary_iff_star_mul_self {φ : A →ₗ[R] R} {u : A} : IsHaarUnitary φ u ↔
    (star u * u = 1 ∧ u * star u = 1) ∧ φ 1 = 1 ∧ ∀ k : ℕ, k ≠ 0 → φ (u ^ k) = 0 ∧
      φ (star u ^ k) = 0 := by rw [isHaarUnitary_iff, Unitary.mem_iff]
namespace IsHaarUnitary
variable {φ : A →ₗ[R] R} {u : A}
/-- A Haar unitary belongs to `unitary A`. -/
theorem mem_unitary (h : IsHaarUnitary φ u) : u ∈ unitary A := h.1

/-- For a Haar unitary `u`, `star u * u = 1`. -/
theorem star_mul_self (h : IsHaarUnitary φ u) : star u * u = 1 :=
  Unitary.star_mul_self_of_mem h.1

/-- For a Haar unitary `u`, `u * star u = 1`. -/
theorem mul_star_self (h : IsHaarUnitary φ u) : u * star u = 1 :=
  Unitary.mul_star_self_of_mem h.1

/-- A functional admitting a Haar unitary is normalized (`φ 1 = 1`). -/
theorem apply_one (h : IsHaarUnitary φ u) : φ 1 = 1 := h.2.1

/-- Positive power `u ^ k` (`k ≠ 0`) of a Haar unitary has zero expectation. -/
theorem apply_pow_of_ne_zero (h : IsHaarUnitary φ u) {k : ℕ} (hk : k ≠ 0) : φ (u ^ k) = 0 :=
  (h.2.2 k hk).1

/-- Positive adjoint power `star u ^ k` (`k ≠ 0`) of a Haar unitary has zero expectation. -/
theorem apply_star_pow_of_ne_zero (h : IsHaarUnitary φ u) {k : ℕ} (hk : k ≠ 0) :
    φ (star u ^ k) = 0 := (h.2.2 k hk).2

/-- A Haar unitary is centered (`φ u = 0`). -/
theorem apply_self (h : IsHaarUnitary φ u) : φ u = 0 := by
  simpa using h.apply_pow_of_ne_zero one_ne_zero

/-- The adjoint of a Haar unitary is centered (`φ (star u) = 0`). -/
theorem apply_star (h : IsHaarUnitary φ u) : φ (star u) = 0 := by
  simpa using h.apply_star_pow_of_ne_zero one_ne_zero

/-- Every Haar unitary is an even element (`ProbabilityTheory.IsEvenElement φ u`). -/
theorem isEvenElement (h : IsHaarUnitary φ u) : IsEvenElement φ u :=
  isEvenElement_iff.2 ⟨h.apply_one, fun _ ↦ h.apply_pow_of_ne_zero (by omega)⟩

/-- Bundled element of `unitary A` associated to `h : IsHaarUnitary φ u`. -/
def toUnitary (h : IsHaarUnitary φ u) : unitary A := ⟨u, h.mem_unitary⟩

/-- Coercion of `h.toUnitary` back to `A` is `u`. -/
@[simp, grind =] theorem coe_toUnitary (h : IsHaarUnitary φ u) : (h.toUnitary : A) = u := by
  rw [toUnitary]

/-- Bundled two-sided unit `Aˣ` associated to `h : IsHaarUnitary φ u`, with inverse `star u`. -/
def toUnits (h : IsHaarUnitary φ u) : Aˣ := Unitary.toUnits h.toUnitary

/-- Definitional unfolding of `IsHaarUnitary.toUnits`. -/
theorem toUnits_def (h : IsHaarUnitary φ u) : h.toUnits = Unitary.toUnits h.toUnitary := by
  rw [toUnits]

/-- Coercion of `h.toUnits` to `A` is `u`. -/
@[simp, grind =] theorem val_toUnits (h : IsHaarUnitary φ u) : (h.toUnits : A) = u := by
  rw [toUnits_def, Unitary.val_toUnits_apply, coe_toUnitary]

/-- Coercion of `h.toUnits⁻¹` to `A` is `star u`. -/
@[simp, grind =] theorem val_inv_toUnits (h : IsHaarUnitary φ u) : (↑h.toUnits⁻¹ : A) = star u := by
  rw [toUnits_def, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star,
    coe_toUnitary]

/-- Evaluating `φ` on `(u_unit ^ m : Aˣ)` gives `1` when `m = 0` and `0` when `m ≠ 0`. -/
theorem apply_zpow (h : IsHaarUnitary φ u) {u_unit : Aˣ} (hu_val : (u_unit : A) = u)
    (hu_inv : (↑u_unit⁻¹ : A) = star u) (m : ℤ) : φ (u_unit ^ m : Aˣ) = if m = 0 then 1 else 0 := by
  rcases m with (_ | k) | k
  · simp [h.apply_one]
  · rw [Int.ofNat_eq_natCast, ite_eq_right (by positivity), zpow_natCast, Units.val_pow_eq_pow_val,
      hu_val]; exact h.apply_pow_of_ne_zero (Nat.succ_ne_zero k)
  · rw [ite_eq_right (Int.negSucc_ne_zero k), zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val,
      hu_inv]; exact h.apply_star_pow_of_ne_zero (Nat.succ_ne_zero k)

/-- Evaluating `φ` on `(h.toUnits ^ m : Aˣ)` gives `1` when `m = 0` and `0` when `m ≠ 0`. -/
theorem apply_toUnits_zpow (h : IsHaarUnitary φ u) (m : ℤ) :
    φ (h.toUnits ^ m : Aˣ) = if m = 0 then 1 else 0 := h.apply_zpow rfl rfl m

/-- *Expectation of `⋆`-words in a Haar unitary*: `1` on balanced words and `0` otherwise. -/
theorem apply_prod_map_bool_ite (h : IsHaarUnitary φ u) (w : List Bool) :
    φ (w.map fun b ↦ if b then star u else u).prod =
      if w.count false = w.count true then 1 else 0 := by
  rw [Unitary.prod_map_bool_ite h.mem_unitary]
  rcases lt_trichotomy (w.count false) (w.count true) with hlt | heq | hgt
  · rw [ite_eq_right (not_le.2 hlt), ite_eq_right hlt.ne]
    exact h.apply_star_pow_of_ne_zero (by omega)
  · simp [heq, h.apply_one]
  · rw [ite_eq_left hgt.le, ite_eq_right hgt.ne']; exact h.apply_pow_of_ne_zero (by omega)

/-- Single-variable `withStar` moments of a Haar unitary equal `1` on balanced words, `0` else. -/
theorem apply_prod_map_withStar_unit (h : IsHaarUnitary φ u) (w : List (Unit × Bool)) :
    φ (w.map (StarPolynomial.withStar fun _ : Unit ↦ u)).prod =
      if (w.map Prod.snd).count false = (w.map Prod.snd).count true then 1 else 0 := by
  rw [map_withStar_unit, h.apply_prod_map_bool_ite]

/-- The adjoint `star u` of a Haar unitary `u` is a Haar unitary. -/
protected theorem star (h : IsHaarUnitary φ u) : IsHaarUnitary φ (star u) :=
  ⟨Unitary.star_mem h.mem_unitary, h.apply_one, fun _ hk ↦
    ⟨h.apply_star_pow_of_ne_zero hk, by rw [star_star]; exact h.apply_pow_of_ne_zero hk⟩⟩

/-- Every nonzero integer power `(u_unit ^ k : Aˣ)` (`k ≠ 0`) of a Haar unitary is Haar. -/
theorem zpow_of_ne_zero (h : IsHaarUnitary φ u) {u_unit : Aˣ} (hu_val : (u_unit : A) = u)
    (hu_inv : (↑u_unit⁻¹ : A) = star u) {k : ℤ} (hk : k ≠ 0) :
    IsHaarUnitary φ (u_unit ^ k : Aˣ) := by
  have hst (m : ℤ) : star ((u_unit ^ m : Aˣ) : A) = (u_unit ^ (-m) : Aˣ) := by
    rcases m with n | n
    · rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hu_val, star_pow, zpow_neg,
        zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hu_inv]
    · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hu_inv, ← star_pow, star_star,
        Int.neg_negSucc, zpow_natCast, Units.val_pow_eq_pow_val, hu_val]
  refine isHaarUnitary_iff_star_mul_self.2 ⟨⟨?_, ?_⟩, h.apply_one, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rw [hst k, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one]
  · rw [hst k, ← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one]
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, h.apply_zpow hu_val hu_inv _,
      ite_eq_right (mul_ne_zero hk (by positivity))]
  · rw [hst k, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      h.apply_zpow hu_val hu_inv _, ite_eq_right (mul_ne_zero (neg_ne_zero.2 hk) (by positivity))]

/-- Specialization of `zpow_of_ne_zero` to `h.toUnits`. -/
theorem toUnits_zpow_of_ne_zero (h : IsHaarUnitary φ u) {k : ℤ} (hk : k ≠ 0) :
    IsHaarUnitary φ (h.toUnits ^ k : Aˣ) := h.zpow_of_ne_zero rfl rfl hk
end IsHaarUnitary
/-- `star u` is a Haar unitary if and only if `u` is a Haar unitary. -/
@[grind =] theorem isHaarUnitary_star_iff {φ : A →ₗ[R] R} {u : A} :
    IsHaarUnitary φ (star u) ↔ IsHaarUnitary φ u := ⟨(star_star u ▸ ·.star), IsHaarUnitary.star⟩
end Defs
section StarDistribution
variable {R A B : Type*} [CommSemiring R] [StarRing R] [Semiring A] [Algebra R A] [StarRing A]
  [StarModule R A] [Semiring B] [Algebra R B] [StarRing B] [StarModule R B]
/-- *Universal `⋆`-distribution*: any two Haar unitaries over `R` have equal `⋆`-distributions. -/
theorem IsHaarUnitary.starDistribution_eq {φ : A →ₗ[R] R} {ψ : B →ₗ[R] R} {u : A} {v : B}
    (hu : IsHaarUnitary φ u) (hv : IsHaarUnitary ψ v) :
    starDistribution φ (fun _ : Unit ↦ u) = starDistribution ψ (fun _ : Unit ↦ v) := by
  rw [starDistribution_eq_iff]; intro w
  rw [hu.apply_prod_map_withStar_unit w, hv.apply_prod_map_withStar_unit w]

/-- Given `hu : IsHaarUnitary φ u`, `v ∈ unitary B` is Haar iff its `⋆`-law matches that of `u`. -/
theorem IsHaarUnitary.isHaarUnitary_iff_starDistribution_eq {φ : A →ₗ[R] R} {ψ : B →ₗ[R] R}
    {u : A} {v : B} (hu : IsHaarUnitary φ u) (hv_unit : v ∈ unitary B) : IsHaarUnitary ψ v ↔
      starDistribution φ (fun _ : Unit ↦ u) = starDistribution ψ (fun _ : Unit ↦ v) := by
  refine ⟨hu.starDistribution_eq, fun hd ↦ ⟨hv_unit, ?_, fun k hk ↦ ⟨?_, ?_⟩⟩⟩
  · simpa [hu.apply_one] using ((starDistribution_eq_iff.1 hd) []).symm
  · have hk1 := (starDistribution_eq_iff.1 hd) (List.replicate k ((), false))
    simp only [StarPolynomial.withStar_def, List.map_replicate, Bool.false_eq_true, ↓reduceIte,
      List.prod_replicate] at hk1; exact hk1.symm.trans (hu.apply_pow_of_ne_zero hk)
  · have hk2 := (starDistribution_eq_iff.1 hd) (List.replicate k ((), true))
    simp only [StarPolynomial.withStar_def, List.map_replicate, ↓reduceIte,
      List.prod_replicate] at hk2; exact hk2.symm.trans (hu.apply_star_pow_of_ne_zero hk)
end StarDistribution
end ProbabilityTheory
namespace TauCeti
section FreeUnitaryProduct
variable {R A ι : Type*} [CommRing R] [Semiring A] [Algebra R A]
private lemma apply_pow_mul_eq_zero_of_free {φ : A →ₗ[R] R} {B : ι → Subalgebra R A}
    (h : IsFreelyIndependent φ B) (hφ : φ 1 = 1) {i j : ι} (hij : i ≠ j) {u v : A} (huB : u ∈ B i)
    (hvB : v ∈ B j) (hu0 : ∀ k : ℕ, k ≠ 0 → φ (u ^ k) = 0) {m : ℕ} (hm0 : m ≠ 0) :
    φ ((u * v) ^ m) = 0 ∧ φ ((v * u) ^ m) = 0 := by
  have hm : momentSeries φ u = 1 := PowerSeries.ext fun
    | 0 => by simp [hφ]
    | k + 1 => by simp [hu0 (k + 1) (Nat.succ_ne_zero k)]
  have hC := (eq_freeCumulantSeries_of_subst_eq u hφ (C := 1) (by rw [hm, mul_one]; simp)).symm
  have hz (g : R⟦X⟧) {n : ℕ} (hn : n ≠ 0) : coeff n ((1 : R⟦X⟧).boxedConvolution g) = 0 := by
    rw [coeff_boxedConvolution hn]; refine sum_eq_zero fun π _ ↦ ?_
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨D, hD⟩ := π.1.parts_nonempty univ_nonempty.ne_empty
    rw [prod_eq_zero hD (by simp [coeff_one, (π.1.nonempty_of_mem_parts hD).card_pos.ne']),
      zero_mul]
  have hvu : freeCumulantSeries φ (v * u) = 1 := PowerSeries.ext fun
    | 0 => by simp
    | k + 1 => by rw [h.freeCumulantSeries_mul hφ hij.symm hvB huB, hC, boxedConvolution_comm,
        hz _ (Nat.succ_ne_zero k), coeff_one, ite_eq_right (Nat.succ_ne_zero k)]
  exact ⟨by rw [← coeff_momentSeries φ _ m, h.momentSeries_mul hφ hij huB hvB, hC, hz _ hm0], by
    rw [← coeff_momentSeries φ _ m, ← boxedConvolution_freeCumulantSeries_mk_one (v * u) hφ, hvu,
      hz _ hm0]⟩

/-- *Free unitary product (`u * v`)*: if `u` is Haar (`u, star u ∈ B i`) and `v ∈ unitary A`
satisfies `v, star v ∈ B j` (`i ≠ j`, no centering or Haar hypothesis on `v`), `u * v` is Haar. -/
theorem IsFreelyIndependent.isHaarUnitary_mul_of_mem_unitary [StarRing A] {φ : A →ₗ[R] R}
    {B : ι → Subalgebra R A} (h : IsFreelyIndependent φ B) {i j : ι} (hij : i ≠ j) {u v : A}
    (hu : ProbabilityTheory.IsHaarUnitary φ u) (huB : u ∈ B i) (hsuB : star u ∈ B i)
    (hv : v ∈ unitary A) (hvB : v ∈ B j) (hsvB : star v ∈ B j) :
    ProbabilityTheory.IsHaarUnitary φ (u * v) := ⟨mul_mem hu.mem_unitary hv, hu.apply_one,
  fun _ hk ↦ ⟨(apply_pow_mul_eq_zero_of_free h hu.apply_one hij huB hvB
    (fun _ hm ↦ hu.apply_pow_of_ne_zero hm) hk).1, star_mul u v ▸
    (apply_pow_mul_eq_zero_of_free h hu.apply_one hij hsuB hsvB
      (fun _ hm ↦ hu.apply_star_pow_of_ne_zero hm) hk).2⟩⟩

/-- *Free unitary product (`v * u`)*: under the hypotheses of `isHaarUnitary_mul_of_mem_unitary`,
`v * u` is also a Haar unitary for `φ`. -/
theorem IsFreelyIndependent.isHaarUnitary_mul_left_of_mem_unitary [StarRing A] {φ : A →ₗ[R] R}
    {B : ι → Subalgebra R A} (h : IsFreelyIndependent φ B) {i j : ι} (hij : i ≠ j) {u v : A}
    (hu : ProbabilityTheory.IsHaarUnitary φ u) (huB : u ∈ B i) (hsuB : star u ∈ B i)
    (hv : v ∈ unitary A) (hvB : v ∈ B j) (hsvB : star v ∈ B j) :
    ProbabilityTheory.IsHaarUnitary φ (v * u) := ProbabilityTheory.isHaarUnitary_star_iff.1 <|
  star_mul v u ▸ h.isHaarUnitary_mul_of_mem_unitary hij hu.star hsuB (by simpa using huB)
    (Unitary.star_mem hv) hsvB (by simpa using hvB)

/-- For `⋆`-freely independent `a : ι → A` (`i ≠ j`), if `a i` is Haar and `a j ∈ unitary A`, then
`a i * a j` is a Haar unitary. -/
theorem IsStarFreelyIndependentElements.isHaarUnitary_mul_of_mem_unitary [StarRing R] [StarRing A]
    [StarModule R A] {φ : A →ₗ[R] R} {a : ι → A} (h : IsStarFreelyIndependentElements φ a) {i j : ι}
    (hij : i ≠ j) (hi : ProbabilityTheory.IsHaarUnitary φ (a i)) (hj : a j ∈ unitary A) :
    ProbabilityTheory.IsHaarUnitary φ (a i * a j) :=
  (isStarFreelyIndependentElements_iff.1 h).isHaarUnitary_mul_of_mem_unitary hij hi
    (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _))
    (star_mem (s := StarAlgebra.adjoin R {a i}) (StarAlgebra.subset_adjoin R _
      (Set.mem_singleton _))) hj (StarAlgebra.subset_adjoin R _ (Set.mem_singleton _))
    (star_mem (s := StarAlgebra.adjoin R {a j}) (StarAlgebra.subset_adjoin R _
      (Set.mem_singleton _)))

/-- The product of two distinct `⋆`-freely independent Haar unitaries is a Haar unitary. -/
theorem IsStarFreelyIndependentElements.isHaarUnitary_mul [StarRing R] [StarRing A] [StarModule R A]
    {φ : A →ₗ[R] R} {a : ι → A} (h : IsStarFreelyIndependentElements φ a) {i j : ι} (hij : i ≠ j)
    (hi : ProbabilityTheory.IsHaarUnitary φ (a i)) (hj : ProbabilityTheory.IsHaarUnitary φ (a j)) :
    ProbabilityTheory.IsHaarUnitary φ (a i * a j) :=
  h.isHaarUnitary_mul_of_mem_unitary hij hi hj.mem_unitary
end FreeUnitaryProduct
end TauCeti
namespace AddMonoidAlgebra
section GroupStar
/-- Group-inversion involution `(∑ c_g [g])⋆ = ∑ c_g [-g]` on `AddMonoidAlgebra R G`. -/
noncomputable def groupStar {R G : Type*} [Semiring R] [Neg G] (x : AddMonoidAlgebra R G) :
    AddMonoidAlgebra R G := mapDomain (- ·) x

/-- Definitional unfolding of `AddMonoidAlgebra.groupStar`. -/
theorem groupStar_def {R G : Type*} [Semiring R] [Neg G] (x : AddMonoidAlgebra R G) :
    groupStar x = mapDomain (- ·) x := by rw [groupStar]

/-- `groupStar` maps a basis element `single g c` to `single (-g) c`. -/
@[simp, grind =] theorem groupStar_single {R G : Type*} [Semiring R] [Neg G] (g : G) (c : R) :
    groupStar (single g c) = single (-g) c := mapDomain_single

/-- `groupStar` maps `0` to `0`. -/
@[simp, grind =] theorem groupStar_zero {R G : Type*} [Semiring R] [Neg G] :
    groupStar (0 : AddMonoidAlgebra R G) = 0 := mapDomain_zero _

/-- `groupStar` is additive on `AddMonoidAlgebra R G`. -/
theorem groupStar_add {R G : Type*} [Semiring R] [Neg G] (x y : AddMonoidAlgebra R G) :
    groupStar (x + y) = groupStar x + groupStar y := mapDomain_add _ x y

/-- The `g`-coefficient of `groupStar x` equals the `(-g)`-coefficient of `x`. -/
@[simp, grind =] theorem coeff_groupStar {R G : Type*} [Semiring R] [InvolutiveNeg G]
    (x : AddMonoidAlgebra R G) (g : G) : (groupStar x).coeff g = x.coeff (-g) := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu hv => simp [groupStar_add, hu, hv]
  | single h c =>
    rw [groupStar_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr ⟨fun e ↦ neg_inj.1 (e.trans (neg_neg g).symm), (· ▸ neg_neg g)⟩ rfl rfl

/-- Scoped `StarRing` instance on `AddMonoidAlgebra R G` acting by `single g c ↦ single (-g) c`. -/
@[instance_reducible] noncomputable def groupStarRing (R G : Type*) [CommSemiring R] [AddGroup G] :
    StarRing (AddMonoidAlgebra R G) where
  star := groupStar
  star_involutive x := by ext g; simp
  star_mul x y := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp [groupStar]
    | add _ _ hu hv => simp only [add_mul, groupStar_add] at hu hv ⊢; rw [hu, hv, mul_add]
    | single g c => induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp [groupStar]
      | add _ _ hu hv => simp only [mul_add, groupStar_add] at hu hv ⊢; rw [hu, hv, add_mul]
      | single h d => simp [groupStar, single_mul_single, neg_add_rev, mul_comm]
  star_add := groupStar_add
attribute [scoped instance] groupStarRing
/-- Under `groupStarRing`, `star (single g c)` equals `single (-g) c`. -/
@[simp, grind =] theorem star_single_group {R G : Type*} [CommSemiring R] [AddGroup G] (g : G)
    (c : R) : star (single g c : AddMonoidAlgebra R G) = single (-g) c := groupStar_single g c

/-- Under `groupStarRing`, the `g`-coefficient of `star x` equals the `(-g)`-coefficient of `x`. -/
@[simp, grind =] theorem coeff_star_group {R G : Type*} [CommSemiring R] [AddGroup G]
    (x : AddMonoidAlgebra R G) (g : G) : (star x : AddMonoidAlgebra R G).coeff g = x.coeff (-g) :=
  coeff_groupStar x g
end GroupStar
end AddMonoidAlgebra
namespace ProbabilityTheory
section LaurentModel
open scoped AddMonoidAlgebra
/-- The identity-coefficient functional `τ(∑ c_m [m]) = c_0` on `AddMonoidAlgebra R ℤ`. -/
noncomputable def laurentIdFunctional (R : Type*) [CommSemiring R] : AddMonoidAlgebra R ℤ →ₗ[R] R :=
  (Finsupp.lapply (0 : ℤ)).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Definitional unfolding of `laurentIdFunctional`. -/
theorem laurentIdFunctional_def (R : Type*) [CommSemiring R] : laurentIdFunctional R =
    (Finsupp.lapply (0 : ℤ)).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := by
  rw [laurentIdFunctional]

/-- Evaluates `laurentIdFunctional R x` as the degree-`0` coefficient `x.coeff 0`. -/
@[simp, grind =] theorem laurentIdFunctional_apply {R : Type*} [CommSemiring R]
    (x : AddMonoidAlgebra R ℤ) : laurentIdFunctional R x = x.coeff 0 := by
  rw [laurentIdFunctional]; rfl

/-- `laurentIdFunctional R` is normalized (`laurentIdFunctional R 1 = 1`). -/
@[grind =] theorem laurentIdFunctional_one (R : Type*) [CommSemiring R] :
    laurentIdFunctional R 1 = 1 := by simp

/-- Evaluation of `laurentIdFunctional R` on `AddMonoidAlgebra.single m c`. -/
@[grind =] theorem laurentIdFunctional_single {R : Type*} [CommSemiring R] (m : ℤ) (c : R) :
    laurentIdFunctional R (AddMonoidAlgebra.single m c) = if m = 0 then c else 0 := by
  rw [laurentIdFunctional_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- On `AddMonoidAlgebra R ℤ`, `[1] = single 1 1` is a Haar unitary for `laurentIdFunctional R`. -/
theorem isHaarUnitary_laurentIdFunctional_single_one (R : Type*) [CommSemiring R] :
    IsHaarUnitary (laurentIdFunctional R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)) := by
  have hpow (m : ℤ) (k : ℕ) : (AddMonoidAlgebra.single m (1 : R)) ^ k =
      AddMonoidAlgebra.single ((k : ℤ) * m) 1 := by
    induction k with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ k ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]; congr 1; push_cast; ring
  refine isHaarUnitary_iff_star_mul_self.2 ⟨⟨by simp [AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.one_def], by simp [AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.one_def]⟩, laurentIdFunctional_one R, fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [hpow 1 k, mul_one, laurentIdFunctional_single, ite_eq_right (by positivity)]
  · rw [AddMonoidAlgebra.star_single_group, hpow (-1) k, mul_neg_one, laurentIdFunctional_single,
      ite_eq_right (neg_ne_zero.2 (by positivity))]

/-- Over nontrivial `R`, `1 = [0] ∈ AddMonoidAlgebra R ℤ` is unitary yet not a Haar unitary. -/
theorem not_isHaarUnitary_laurentIdFunctional_one (R : Type*) [CommSemiring R] [Nontrivial R] :
    (1 : AddMonoidAlgebra R ℤ) ∈ unitary (AddMonoidAlgebra R ℤ) ∧
      ¬IsHaarUnitary (laurentIdFunctional R) (1 : AddMonoidAlgebra R ℤ) :=
  ⟨one_mem _, fun h ↦ one_ne_zero (α := R) (laurentIdFunctional_one R ▸ h.apply_self)⟩

/-- Positive and negative witnesses on `AddMonoidAlgebra R ℤ` for any nontrivial `R`. -/
theorem exists_isHaarUnitary_and_not (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∃ u v, IsHaarUnitary (laurentIdFunctional R) u ∧ v ∈ unitary (AddMonoidAlgebra R ℤ) ∧
      ¬IsHaarUnitary (laurentIdFunctional R) v := ⟨AddMonoidAlgebra.single 1 1, 1,
  isHaarUnitary_laurentIdFunctional_single_one R, not_isHaarUnitary_laurentIdFunctional_one R⟩
end LaurentModel
end ProbabilityTheory
section Combinatorics
private lemma bool_eq_not_of_even_succ (b : Bool) (n : ℕ) :
    (if Even (n + 1) then b else !b) = !(if Even n then b else !b) := by
  simp only [Nat.even_add_one]; by_cases h : Even n <;> simp [h]

private lemma decide_even_of_even_sub {a b : ℕ} (hab : a < b) (h : Even (b - a - 1)) :
    decide (Even b) = !decide (Even a) := by
  obtain ⟨q, hq⟩ := h; by_cases ha : Even a
  · have hb : ¬Even b := by obtain ⟨r, hr⟩ := ha; rw [Nat.even_iff]; omega
    simp [ha, hb]
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 ha; simp [ha, show Even b from ⟨b / 2, by omega⟩]

private lemma isAltWord_iff {m : ℕ} (hm : m ≠ 0) (w : Fin m → Bool) :
    (∃ k c, m = 2 * (k + 1) ∧ ∀ i, w i = rDiagonalWord c m i) ↔
      Even m ∧ ∀ i : Fin m, (h : i.1 + 1 < m) → w ⟨i.1 + 1, h⟩ = !w i := by
  refine ⟨fun ⟨k, _, _, hw⟩ ↦ ⟨⟨k + 1, by omega⟩, fun i hi ↦ ?_⟩, fun ⟨⟨k, hmk⟩, halt⟩ ↦ ?_⟩
  · rw [hw ⟨i.1 + 1, hi⟩, hw i, rDiagonalWord_apply, rDiagonalWord_apply]
    exact bool_eq_not_of_even_succ _ _
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by omega)
    refine ⟨k', w ⟨0, by omega⟩, by omega, fun ⟨val, hval⟩ ↦ ?_⟩
    induction val with
    | zero => simp [rDiagonalWord_apply]
    | succ r ih => rw [halt ⟨r, by omega⟩ hval, ih (by omega), rDiagonalWord_apply,
        rDiagonalWord_apply]; exact (bool_eq_not_of_even_succ _ _).symm

private lemma alt_finset_props {m : ℕ} {B : Finset (Fin m)} (hBne : B.Nonempty) {w : Fin m → Bool}
    (h : ∃ k c, #B = 2 * (k + 1) ∧ ∀ i : Fin #B, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i) :
    Even #B ∧ w (B.max' hBne) = !w (B.min' hBne) ∧
      ∀ x ∈ B, ∀ y ∈ B, x < y → (∀ z ∈ B, ¬(x < z ∧ z < y)) → w y = !w x := by
  obtain ⟨k, c, hcard, hw⟩ := h; let e := B.orderEmbOfFin rfl; have hpos := hBne.card_pos
  refine ⟨⟨k + 1, by omega⟩, ?_, fun x hx y hy hxy hcons ↦ ?_⟩
  · rw [← orderEmbOfFin_last rfl hpos, ← orderEmbOfFin_zero rfl hpos, hw, hw, rDiagonalWord_apply,
      rDiagonalWord_apply, ite_eq_right (by dsimp; rw [Nat.even_iff]; omega), ite_eq_left (by simp)]
  · obtain ⟨i, rfl⟩ : x ∈ Set.range e := (range_orderEmbOfFin B rfl) ▸ hx
    obtain ⟨j, rfl⟩ : y ∈ Set.range e := (range_orderEmbOfFin B rfl) ▸ hy
    have hij := Fin.lt_def.1 (e.lt_iff_lt.1 hxy)
    have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext <| by_contra fun hne ↦ by
      have hne' : j.1 ≠ i.1 + 1 := hne
      exact hcons (e ⟨i.1 + 1, by omega⟩) (orderEmbOfFin_mem B rfl _)
        ⟨e.strictMono (Fin.lt_def.2 (by dsimp; omega)),
          e.strictMono (Fin.lt_def.2 (by dsimp; omega))⟩
    rw [hjeq, hw, hw, rDiagonalWord_apply, rDiagonalWord_apply]; exact bool_eq_not_of_even_succ _ _

private lemma const_of_consec_on_finset {m : ℕ} {B : Finset (Fin m)} {α : Type*} {f : Fin m → α}
    (hstep : ∀ x ∈ B, ∀ y ∈ B, x < y → (∀ z ∈ B, ¬(x < z ∧ z < y)) → f x = f y)
    {x y : Fin m} (hx : x ∈ B) (hy : y ∈ B) : f x = f y := by
  have key (a b : Fin m) (ha : a ∈ B) (hb : b ∈ B) (hab : a ≤ b) : f a = f b := by
    induction hd : b.1 - a.1 using Nat.strong_induction_on generalizing a with
    | _ d ih =>
      rcases hab.eq_or_lt with rfl | hlt; · rfl
      let S := {z ∈ B | a < z}; have hSne : S.Nonempty := ⟨b, mem_filter.2 ⟨hb, hlt⟩⟩
      obtain ⟨hsB, has⟩ := mem_filter.1 (S.min'_mem hSne)
      have hsb : S.min' hSne ≤ b := S.min'_le b (mem_filter.2 ⟨hb, hlt⟩)
      exact (hstep a ha _ hsB has fun z hz ⟨h1, h2⟩ ↦
        (S.min'_le z (mem_filter.2 ⟨hz, h1⟩)).not_gt h2).trans
        (ih _ (by have := Fin.lt_def.1 has; have := Fin.le_def.1 hsb; omega) _ hsB hsb rfl)
  exact (le_total x y).elim (key x y hx hy) fun hyx ↦ (key y x hy hx hyx).symm

private lemma xor_const_on_alt_parts {m : ℕ} {π : NoncrossingPartition (univ : Finset (Fin m))}
    {w : Fin m → Bool} (halt : ∀ B ∈ π.1.parts, ∃ k c, #B = 2 * (k + 1) ∧
      ∀ i : Fin #B, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i)
    {B : Finset (Fin m)} (hB : B ∈ π.1.parts) {x y : Fin m} (hx : x ∈ B) (hy : y ∈ B) :
    xor (w x) (decide (Even (x : ℕ))) = xor (w y) (decide (Even (y : ℕ))) :=
  const_of_consec_on_finset (f := fun r : Fin m ↦ xor (w r) (decide (Even (r : ℕ))))
    (fun a ha b hb hab hc ↦ by
      let P := π.1.restrict (subset_univ (Ioo a b))
      have hev : Even #(Ioo a b) := P.sum_card_parts ▸ P.parts.even_sum card fun C hC ↦ by
        rw [Finpartition.parts_restrict, mem_erase, mem_image] at hC
        obtain ⟨hCne, E, hEp, rfl⟩ := hC; obtain ⟨z, hz⟩ := nonempty_of_ne_empty hCne
        rw [inter_eq_left.2 (π.1.part_eq_of_mem hEp (mem_inter.1 hz).1 ▸
          part_subset_Ioo_of_consecutive hB ha hb hc (mem_inter.1 hz).2 (mem_univ z))]
        exact (alt_finset_props (π.1.nonempty_of_mem_parts hEp) (halt E hEp)).1
      rw [Fin.card_Ioo] at hev
      change xor (w a) (decide (Even (a : ℕ))) = xor (w b) (decide (Even (b : ℕ)))
      rw [(alt_finset_props ⟨a, ha⟩ (halt B hB)).2.2 a ha b hb hab hc,
        decide_even_of_even_sub (Fin.lt_def.1 hab) hev]
      cases w a <;> cases decide (Even (a : ℕ)) <;> rfl) hx hy

private lemma exists_adj_ne {n : ℕ} (f : Fin n → Bool) (hnc : ¬∀ i j, f i = f j) :
    ∃ (j : ℕ) (hj : j + 1 < n), f ⟨j, by omega⟩ ≠ f ⟨j + 1, hj⟩ := by_contra fun H ↦ by
  push Not at H; rcases eq_or_ne n 0 with rfl | hn; · exact hnc fun i ↦ Fin.elim0 i
  have h0 (k : ℕ) (hk : k < n) : f ⟨k, hk⟩ = f ⟨0, by omega⟩ := by
    induction k with | zero => rfl | succ k ih => exact (H k hk).symm.trans (ih (by omega))
  exact hnc fun i j ↦ (h0 i.1 i.is_lt).trans (h0 j.1 j.is_lt).symm

private lemma exists_good_cut {m : ℕ} (w : Fin m → Bool) (hnonconst : ¬∀ i j : Fin m, w i = w j)
    (hnotalt : ¬(Even m ∧ ∀ i : Fin m, (h : i.1 + 1 < m) → w ⟨i.1 + 1, h⟩ = !w i)) :
    2 < m ∧ ∃ (k : Fin m) (hk : k.1 + 1 < m), w k ≠ w ⟨k.1 + 1, hk⟩ ∧
      ∀ σ : NoncrossingPartition (univ : Finset (Fin m)), σ ≠ ⊤ →
        σ.1.part k ∪ σ.1.part ⟨k.1 + 1, hk⟩ = univ → ∃ B ∈ σ.1.parts, #B < m ∧
          ¬∃ r c, #B = 2 * (r + 1) ∧ ∀ i, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i := by
  obtain ⟨j, hj, hkdiff⟩ := exists_adj_ne w hnonconst; let k : Fin m := ⟨j, by omega⟩
  have hm2 : 2 < m := by_contra fun hmle ↦ by
    obtain rfl : m = 2 := by omega
    obtain rfl : j = 0 := by omega
    refine hnotalt ⟨⟨1, rfl⟩, fun i hi ↦ ?_⟩; obtain rfl : i = 0 := Fin.ext (by omega)
    change w 1 = !w 0; dsimp at hkdiff; cases h0 : w 0 <;> cases h1 : w 1 <;> simp_all
  let k1 : Fin m := ⟨j + 1, hj⟩; refine ⟨hm2, k, hj, hkdiff, fun σ hσ hun ↦ by_contra fun Hall ↦ ?_⟩
  push Not at Hall
  have halt : ∀ B ∈ σ.1.parts, ∃ r c, #B = 2 * (r + 1) ∧
      ∀ i, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i := fun B hB ↦ Hall B hB <| by
    simpa using card_lt_card (ssubset_of_subset_of_ne (σ.1.le hB) fun hBu ↦
      hσ (Subtype.ext <| Finpartition.eq_top_of_mem_parts (hBu ▸ hB)))
  have hkk1 : xor (w k) (decide (Even (k : ℕ))) = xor (w k1) (decide (Even (k1 : ℕ))) := by
    rw [decide_even_of_even_sub (a := j) (b := j + 1) (by omega) ⟨0, by omega⟩]
    dsimp [k, k1] at hkdiff ⊢; cases h0 : w ⟨j, by omega⟩ <;> cases h1' : w ⟨j + 1, hj⟩ <;>
      cases decide (Even j) <;> simp_all
  have hall_xor (x : Fin m) :
      xor (w x) (decide (Even (x : ℕ))) = xor (w k) (decide (Even (k : ℕ))) :=
    (mem_union.1 (hun.symm ▸ mem_univ x)).elim
      (xor_const_on_alt_parts halt (σ.1.part_mem.2 (mem_univ k)) ·
        (σ.1.mem_part_self.2 (mem_univ k)))
      fun hx ↦ (xor_const_on_alt_parts halt (σ.1.part_mem.2 (mem_univ k1)) hx
        (σ.1.mem_part_self.2 (mem_univ k1))).trans hkk1.symm
  have hevm : Even m := by
    have hc := σ.1.sum_card_parts; rw [card_univ, Fintype.card_fin] at hc
    exact hc ▸ σ.1.parts.even_sum card fun B hB ↦
      (alt_finset_props (σ.1.nonempty_of_mem_parts hB) (halt B hB)).1
  refine hnotalt ⟨hevm, fun i hi ↦ ?_⟩
  have heq := (hall_xor ⟨i.1 + 1, hi⟩).trans (hall_xor i).symm
  rw [decide_even_of_even_sub (a := i.1) (b := i.1 + 1) (by omega) ⟨0, by omega⟩] at heq
  cases hw1 : w i <;> cases hw2 : w ⟨i.1 + 1, hi⟩ <;> cases decide (Even i.1) <;>
    simp [hw1, hw2] at heq ⊢

private def uPos {m : ℕ} (w : Fin m → Bool) (r : Fin m) : Fin (2 * m) :=
  ⟨2 * r.1 + if w r then 1 else 0, by have := r.is_lt; split_ifs <;> omega⟩

private lemma strictMono_uPos {m : ℕ} (w : Fin m → Bool) : StrictMono (uPos w) :=
  fun r1 r2 h ↦ by rw [Fin.lt_def] at h ⊢; dsimp [uPos]; split_ifs <;> omega

private lemma div_two_uPos {m : ℕ} (w : Fin m → Bool) (r : Fin m) :
    (⟨(uPos w r : ℕ) / 2, by omega⟩ : Fin m) = r :=
  Fin.ext (by dsimp [uPos]; split_ifs <;> omega)

private lemma not_interval_closed_of_sup_pairComap_bot {m : ℕ}
    {σ : NoncrossingPartition (univ : Finset (Fin (2 * m)))}
    (htop : σ ⊔ pairComap m ⊥ = ⊤) {a b : Fin (2 * m)}
    (hab : a ≤ b) (hne_univ : Icc a b ≠ univ) (hσ_cl : ∀ z ∈ Icc a b, σ.1.part z ⊆ Icc a b)
    (hτ_cl : ∀ z ∈ Icc a b, ∀ y : Fin (2 * m), (y : ℕ) / 2 = (z : ℕ) / 2 → y ∈ Icc a b) :
    False := by
  have : Nonempty (Fin (2 * m)) := ⟨a⟩; have haS : a ∈ Icc a b := mem_Icc.2 ⟨le_rfl, hab⟩
  have haS_ne : (Icc a b).Nonempty := ⟨a, haS⟩
  let Q : NoncrossingPartition (univ : Finset (Fin (2 * m))) :=
    ⟨Finpartition.splitPartition univ (Icc a b) haS_ne (subset_univ _),
      Finpartition.isNoncrossing_splitPartition fun _ hx _ hz _ _ hxy hyz ↦
        mem_Icc.2 ⟨(mem_Icc.1 hx).1.trans hxy.le, hyz.le.trans (mem_Icc.1 hz).2⟩⟩
  have hQ (x y : Fin (2 * m)) (h : x ∈ Icc a b ↔ y ∈ Icc a b) : y ∈ Q.1.part x := by
    change y ∈ (Finpartition.splitPartition univ (Icc a b) haS_ne (subset_univ _)).part x
    by_cases hx : x ∈ Icc a b
    · rw [Finpartition.part_splitPartition_of_mem hx]; exact h.1 hx
    · rw [Finpartition.part_splitPartition_of_notMem (mem_univ x) hx]
      exact mem_sdiff.2 ⟨mem_univ y, hx ∘ h.2⟩
  have hle : σ ⊔ pairComap m ⊥ ≤ Q := sup_le
    (Finpartition.le_iff_forall_part_subset.2 fun x y hy ↦ hQ x y
      ⟨fun hx ↦ hσ_cl x hx hy, fun hyS ↦ hσ_cl y hyS (Finpartition.mem_part_comm.1 hy)⟩)
    (Finpartition.le_iff_forall_part_subset.2 fun x y hy ↦ by
      rw [mem_part_pairComap_bot] at hy
      exact hQ x y ⟨fun hx ↦ hτ_cl x hx y hy, fun hyS ↦ hτ_cl y hyS x hy.symm⟩)
  obtain ⟨w0, hw0⟩ := sdiff_nonempty.2 fun h ↦ hne_univ (Subset.antisymm (subset_univ _) h)
  have hpart : (Finpartition.splitPartition univ (Icc a b) haS_ne (subset_univ _)).part a =
      (⊤ : NoncrossingPartition _).1.part a :=
    congrArg (fun P : NoncrossingPartition _ ↦ P.1.part a) (top_le_iff.1 (htop ▸ hle))
  rw [Finpartition.part_splitPartition_of_mem haS, coe_top, Finpartition.part_top (mem_univ a)]
    at hpart
  exact (mem_sdiff.1 hw0).2 (hpart.symm ▸ mem_univ w0)

private lemma polar_word_combinatorics {m : ℕ} (hm : m ≠ 0) (w : Fin m → Bool)
    (σ : NoncrossingPartition (univ : Finset (Fin (2 * m))))
    (htop : σ ⊔ pairComap m ⊥ = ⊤)
    (hpure : ∀ D ∈ σ.1.parts, ∀ a ∈ D, ∀ b ∈ D,
      (Even (a : ℕ) ↔ !w ⟨(a : ℕ) / 2, by omega⟩) ↔ (Even (b : ℕ) ↔ !w ⟨(b : ℕ) / 2, by omega⟩))
    (hB_alt : ∀ B : Finset (Fin m), B.Nonempty → B.image (uPos w) ∈ σ.1.parts →
      ∃ k c, #B = 2 * (k + 1) ∧ ∀ i : Fin #B, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i) :
    ∃ k c, m = 2 * (k + 1) ∧ ∀ i, w i = rDiagonalWord c m i := by
  let isU (z : Fin (2 * m)) : Prop := Even (z : ℕ) ↔ !w ⟨(z : ℕ) / 2, by omega⟩
  have huPos_isU (r : Fin m) : isU (uPos w r) := by
    dsimp [isU]; rw [div_two_uPos]; dsimp [uPos]; by_cases hw : w r <;> simp [hw]
  have hmem_U (z : Fin (2 * m)) : z ∈ univ.image (uPos w) ↔ isU z := by
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ huPos_isU r, fun hz ↦ ⟨⟨(z : ℕ) / 2, by omega⟩, Fin.ext ?_⟩⟩
    have := z.is_lt; dsimp [isU] at hz; dsimp only [uPos]
    by_cases hw : w ⟨(z : ℕ) / 2, by omega⟩ <;>
      simp only [hw, Bool.not_true, Bool.not_false, Bool.false_eq_true, iff_false, iff_true,
        Nat.even_iff, ↓reduceIte] at hz ⊢ <;> omega
  let π : NoncrossingPartition (univ : Finset (Fin m)) := comap
    ((strictMono_uPos w).monotone.monotoneOn _)
    ⟨σ.1.restrict (subset_univ _), σ.2.restrict (subset_univ _)⟩
  have hπ_part (r1 r2 : Fin m) : r2 ∈ π.1.part r1 ↔ uPos w r2 ∈ σ.1.part (uPos w r1) := by
    rw [coe_comap, Finpartition.mem_part_comap (mem_univ r1),
      Finpartition.part_restrict _ _ (mem_image_of_mem _ (mem_univ r1))]; simp
  have hπ_map {B : Finset (Fin m)} (hB : B ∈ π.1.parts) : B.image (uPos w) ∈ σ.1.parts := by
    obtain ⟨r0, hr0⟩ := π.1.nonempty_of_mem_parts hB; have hBeq := π.1.part_eq_of_mem hB hr0
    refine (show B.image (uPos w) = σ.1.part (uPos w r0) from Finset.ext fun z ↦ ?_) ▸
      σ.1.part_mem.2 (mem_univ _)
    simp only [mem_image]; refine ⟨fun ⟨r, hr, hrz⟩ ↦ hrz ▸ (hπ_part r0 r).1 (hBeq ▸ hr), fun hz ↦
      let ⟨r, _, hr⟩ := mem_image.1 ((hmem_U z).2 ((hpure _ (σ.1.part_mem.2 (mem_univ _)) _
        (σ.1.mem_part_self.2 (mem_univ _)) z hz).1 (huPos_isU r0)))
      ⟨r, hBeq.symm ▸ (hπ_part r0 r).2 (hr.symm ▸ hz), hr⟩⟩
  have halt_π : ∀ B ∈ π.1.parts, ∃ k c, #B = 2 * (k + 1) ∧
      ∀ i : Fin #B, w (B.orderEmbOfFin rfl i) = rDiagonalWord c #B i :=
    fun B hB ↦ hB_alt B (π.1.nonempty_of_mem_parts hB) (hπ_map hB)
  have hπ_pr {B : Finset (Fin m)} (hB : B ∈ π.1.parts) :=
    alt_finset_props (π.1.nonempty_of_mem_parts hB) (halt_π B hB)
  have hrule1 {B : Finset (Fin m)} (hB : B ∈ π.1.parts) {r1 r2 : Fin m} (hr1 : r1 ∈ B)
      (hr2 : r2 ∈ B) (hr12 : r1 < r2) (hcons : ∀ r ∈ B, ¬(r1 < r ∧ r < r2)) (hw1 : w r1 = true)
      (hw2 : w r2 = false) : r2.1 = r1.1 + 1 := by_contra fun hne ↦ by
    have := Fin.lt_def.1 hr12; have := r2.is_lt
    let a : Fin (2 * m) := ⟨2 * (r1.1 + 1), by omega⟩
    let b : Fin (2 * m) := ⟨2 * r2.1 - 1, by omega⟩
    have hIoo_eq : Ioo (uPos w r1) (uPos w r2) = Icc a b := Finset.ext fun z ↦ by
      rw [mem_Ioo, mem_Icc, Fin.lt_def, Fin.lt_def, Fin.le_def, Fin.le_def]
      dsimp [uPos, a, b]; rw [ite_eq_left hw1, ite_eq_right (by simp [hw2])]; omega
    exact not_interval_closed_of_sup_pairComap_bot htop (Fin.le_def.2 (by dsimp [a, b]; omega))
      (fun hu ↦ lt_irrefl _ ((mem_Ioo.1 (hIoo_eq ▸ hu.symm ▸ mem_univ (uPos w r1))).1))
      (hIoo_eq ▸ fun z hz ↦ part_subset_Ioo_of_consecutive (hπ_map hB) (mem_image_of_mem _ hr1)
        (mem_image_of_mem _ hr2) (fun z hz ⟨h1, h2⟩ ↦ by
          obtain ⟨r, hr, rfl⟩ := mem_image.1 hz
          exact hcons r hr ⟨(strictMono_uPos w).lt_iff_lt.1 h1,
            (strictMono_uPos w).lt_iff_lt.1 h2⟩) hz (mem_univ z))
      fun z hz y hy ↦ by
        have hz' := mem_Icc.1 hz; rw [Fin.le_def, Fin.le_def] at hz'
        rw [mem_Icc, Fin.le_def, Fin.le_def]; dsimp [a, b] at *; omega
  have hrule2 {B : Finset (Fin m)} (hB : B ∈ π.1.parts) (hBne : B.Nonempty)
      (hwp : w (B.min' hBne) = false) : (B.min' hBne).1 = 0 ∧ (B.max' hBne).1 = m - 1 := by
    set p := B.min' hBne; set q := B.max' hBne; set D := B.image (uPos w); have hD := hπ_map hB
    have hwq : w q = true := by rw [(hπ_pr hB).2.1, hwp]; rfl
    have hup_val : (uPos w p : ℕ) = 2 * p.1 := by dsimp [uPos]; simp [hwp]
    have huq_val : (uPos w q : ℕ) = 2 * q.1 + 1 := by dsimp [uPos]; simp [hwq]
    have huniv : Icc (uPos w p) (uPos w q) = univ := by_contra fun hne_u ↦
      not_interval_closed_of_sup_pairComap_bot htop
        ((strictMono_uPos w).monotone (B.min'_le q (B.max'_mem hBne))) hne_u
        (fun z hz _ hz' ↦ by
          by_cases hzD : z ∈ D
          · obtain ⟨r, hr, rfl⟩ := mem_image.1 ((σ.1.part_eq_of_mem hD hzD) ▸ hz')
            exact mem_Icc.2 ⟨(strictMono_uPos w).monotone (B.min'_le r hr),
              (strictMono_uPos w).monotone (B.le_max' r hr)⟩
          · obtain ⟨h1, h2⟩ := mem_Ioo_of_mem_part_of_notMem hD
              (mem_image_of_mem _ (B.min'_mem hBne)) (mem_image_of_mem _ (B.max'_mem hBne))
              ((mem_Icc.1 hz).1.lt_of_ne fun h ↦ hzD (h ▸ mem_image_of_mem _ (B.min'_mem hBne)))
              ((mem_Icc.1 hz).2.lt_of_ne fun h ↦
                hzD (h.symm ▸ mem_image_of_mem _ (B.max'_mem hBne))) (mem_univ z) hzD hz'
            exact mem_Icc.2 ⟨h1.le, h2.le⟩)
        fun z hz y hy ↦ by
          have hz' := mem_Icc.1 hz; rw [Fin.le_def, Fin.le_def, hup_val, huq_val] at hz'
          rw [mem_Icc, Fin.le_def, Fin.le_def, hup_val, huq_val]; omega
    have := q.is_lt; have := p.is_lt
    have h0_mem : (⟨0, by omega⟩ : Fin (2 * m)) ∈ Icc (uPos w p) (uPos w q) :=
      huniv.symm ▸ mem_univ _
    have hlast : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈ Icc (uPos w p) (uPos w q) :=
      huniv.symm ▸ mem_univ _
    rw [mem_Icc, Fin.le_def, Fin.le_def, hup_val, huq_val] at h0_mem hlast
    dsimp at h0_mem hlast; omega
  have hxor {B : Finset (Fin m)} (hB : B ∈ π.1.parts) {x y : Fin m} (hx : x ∈ B) (hy : y ∈ B) :=
    xor_const_on_alt_parts halt_π hB hx hy
  let r0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hh_all (p : ℕ) (hp : p < m) :
      xor (w ⟨p, hp⟩) (decide (Even p)) = xor (w r0) (decide (Even (r0 : ℕ))) := by
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      rcases eq_or_ne p 0 with rfl | hp0; · rfl
      by_contra hne; let rp : Fin m := ⟨p, hp⟩; let pm1 : Fin m := ⟨p - 1, by omega⟩
      have hpm1_eq := ih (p - 1) (by omega) (by omega)
      let E := π.1.part rp; have hEp := π.1.part_mem.2 (mem_univ rp)
      have hrpE := π.1.mem_part_self.2 (mem_univ rp); have hEne : E.Nonempty := ⟨rp, hrpE⟩
      have hEmin : E.min' hEne = rp := le_antisymm (E.min'_le rp hrpE)
        (by_contra fun hlt ↦ hne ((hxor hEp hrpE (E.min'_mem hEne)).trans
          (ih (E.min' hEne).1 (Fin.lt_def.1 (lt_of_not_ge hlt)) (E.min' hEne).is_lt)))
      have hwrp : w rp = true := by_contra fun hwf ↦ by
        have h0 := (hrule2 hEp hEne (by rw [hEmin]; simpa using hwf)).1
        rw [hEmin] at h0; exact hp0 h0
      have hwpm1 : w pm1 = true := by
        have hne' : xor (w pm1) (decide (Even (pm1 : ℕ))) ≠ xor (w rp) (decide (Even p)) :=
          fun heq ↦ hne (heq.symm.trans hpm1_eq)
        rw [hwrp, decide_even_of_even_sub (a := pm1.1) (b := p) (by dsimp [pm1]; omega)
          ⟨0, by dsimp [pm1]; omega⟩] at hne'
        cases hw' : w pm1 <;> cases decide (Even (pm1 : ℕ)) <;> simp [hw'] at hne' ⊢
      set F := π.1.part pm1; have hFp : F ∈ π.1.parts := π.1.part_mem.2 (mem_univ pm1)
      have hpm1F : pm1 ∈ F := π.1.mem_part_self.2 (mem_univ pm1)
      have hFne : F.Nonempty := ⟨pm1, hpm1F⟩
      have hSne : {z ∈ F | pm1 < z}.Nonempty := ⟨F.max' hFne, mem_filter.2 ⟨F.max'_mem hFne,
        (F.le_max' pm1 hpm1F).lt_of_ne fun hmax ↦ by
          have hwf0 : w (F.min' hFne) = false := by simpa [← hmax, hwpm1] using (hπ_pr hFp).2.1
          have hm1 := (hrule2 hFp hFne hwf0).2
          rw [← hmax] at hm1; dsimp [pm1] at hm1; omega⟩⟩
      let s := {z ∈ F | pm1 < z}.min' hSne
      obtain ⟨hsF, hlt_s⟩ := mem_filter.1 ({z ∈ F | pm1 < z}.min'_mem hSne)
      have hcons_s : ∀ z ∈ F, ¬(pm1 < z ∧ z < s) := fun z hz ⟨h1, h2⟩ ↦
        ({z ∈ F | pm1 < z}.min'_le z (mem_filter.2 ⟨hz, h1⟩)).not_gt h2
      have hs_eq := hrule1 hFp hpm1F hsF hlt_s hcons_s hwpm1
        (by rw [(hπ_pr hFp).2.2 pm1 hpm1F s hsF hlt_s hcons_s, hwpm1]; rfl)
      have hs_rp : s = rp := Fin.ext (by
        have : s.1 = (pm1 : ℕ) + 1 := hs_eq; dsimp [pm1, rp] at *; omega)
      exact hne ((hxor hFp (hs_rp ▸ hsF : rp ∈ F) hpm1F).trans hpm1_eq)
  have hm_even : Even m := by
    have hc := π.1.sum_card_parts; rw [card_univ, Fintype.card_fin] at hc
    exact hc ▸ π.1.parts.even_sum card fun B hB ↦ (hπ_pr hB).1
  rw [isAltWord_iff hm]; refine ⟨hm_even, fun r hr ↦ ?_⟩
  have heq := (hh_all (r.1 + 1) hr).trans (hh_all r.1 r.is_lt).symm
  rw [decide_even_of_even_sub (Nat.lt_succ_self r.1) ⟨0, by omega⟩,
    show (⟨r.1, r.is_lt⟩ : Fin m) = r from rfl] at heq
  cases hw1 : w r <;> cases hw2 : w ⟨r.1 + 1, hr⟩ <;> cases decide (Even r.1) <;>
    simp [hw1, hw2] at heq ⊢
end Combinatorics
namespace ProbabilityTheory
section RDiagonalHaar
variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
private lemma collapse_adjacent_eq_zero {φ : A →ₗ[R] R} (hφ : φ 1 = 1) {m : ℕ} (hm2 : 2 < m)
    (a : Fin m → A) (k : Fin m) (hk : k.1 + 1 < m) (hunit : a k * a ⟨k.1 + 1, hk⟩ = 1)
    (hsub : ∀ σ : NoncrossingPartition (univ : Finset (Fin m)), σ ≠ ⊤ →
      σ.1.part k ∪ σ.1.part ⟨k.1 + 1, hk⟩ = univ → ∏ B ∈ σ.1.parts, freeCumulant φ a B = 0) :
    freeCumulant φ a univ = 0 := by
  let k1 : Fin m := ⟨k.1 + 1, hk⟩; let f : Fin m → Fin m := fun z ↦ if z = k1 then k else z
  have hkk1 : k < k1 := Fin.lt_def.2 (by dsimp [k1]; omega)
  have hadj : ∀ z ∈ (univ : Finset (Fin m)), z ≤ k ∨ k1 ≤ z := fun z _ ↦ by
    simp only [Fin.le_def]; dsimp [k1]; omega
  obtain ⟨hf, hfeq, -⟩ := Finset.collapse_adjacent_spec (mem_univ k) (mem_univ k1) hkk1 hadj
  have hfib_k : fiberProd a univ f k = 1 := by
    rw [fiberProd_def, show {z ∈ (univ : Finset (Fin m)) | f z = k} = {k, k1} by
      ext z; by_cases hz : z = k1 <;> simp [f, hz], sort_pair _ hkk1.le hkk1.ne]; simpa using hunit
  have himg_eq : (univ : Finset (Fin m)).image f = univ.erase k1 := Finset.ext fun z ↦ by
    simp only [mem_image, mem_univ, true_and, mem_erase, f]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨hz, _⟩ ↦ ⟨z, ite_eq_right_iff.2 fun h ↦ absurd h hz⟩⟩
    by_cases hw1 : w = k1 <;> rw [← hw]
    · rw [ite_eq_left hw1]; exact ⟨hkk1.ne, trivial⟩
    · rw [ite_eq_right hw1]; exact ⟨hw1, trivial⟩
  have hzero : freeCumulant φ (fiberProd a univ f) (univ.image f) = 0 :=
    freeCumulant_eq_zero_of_apply_eq_one φ _ hφ hfib_k (mem_image.2 ⟨k, mem_univ k, by simp [f]⟩)
      (by rw [himg_eq, card_erase_of_mem (mem_univ k1), card_univ, Fintype.card_fin]; omega)
  rw [freeCumulant_fiberProd_eq_sum_prod φ a hf, sum_eq_single_of_mem ⊤ (by simp) ?_,
    ← partitionCumulant_eq_prod_freeCumulant, ← freeCumulant_def] at hzero
  · exact hzero
  · exact fun σ hσ hσtop ↦ hsub σ hσtop <| Subset.antisymm (subset_univ _) fun z hz ↦
      mem_part_union_part_of_sup_comap_bot_eq_top hf (mem_univ k) (mem_univ k1) hkk1.le hadj
        (fun _ _ ↦ hfeq) (mem_filter.1 hσ).2 hz

/-- *Every Haar unitary is `R`-diagonal* (`TauCeti.IsRDiagonal φ u`). -/
theorem IsHaarUnitary.isRDiagonal [StarRing A] {φ : A →ₗ[R] R} {u : A} (h : IsHaarUnitary φ u) :
    IsRDiagonal φ u where
  apply_one := h.apply_one
  freeCumulant_eq_zero := by
    suffices H : ∀ m : ℕ, m ≠ 0 → ∀ w : Fin m → Bool,
        (¬∃ k c, m = 2 * (k + 1) ∧ ∀ i, w i = rDiagonalWord c m i) →
          freeCumulant φ (fun i ↦ if w i then Star.star u else u) univ = 0 from
      fun {n} hn w hw ↦ H n hn w hw
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm w hw; by_cases hconst : ∀ i j : Fin m, w i = w j
      · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
        let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
        rw [show (fun i : Fin m ↦ if w i then Star.star u else u) =
          fun _ ↦ if w i0 then Star.star u else u from funext fun i ↦ by rw [hconst i i0],
          freeCumulant_eq_sum_mu_mul_partitionMoment]
        refine sum_eq_zero fun π _ ↦ ?_
        obtain ⟨B, hB⟩ := π.1.parts_nonempty (univ_nonempty (α := Fin m)).ne_empty
        have hBne := (π.1.nonempty_of_mem_parts hB).card_pos.ne'
        rw [partitionMoment_const, prod_eq_zero hB ?_, mul_zero]
        cases w i0 <;> simp [h.apply_pow_of_ne_zero hBne, h.apply_star_pow_of_ne_zero hBne]
      · obtain ⟨hm2, k, hk, hkdiff, hcut⟩ := exists_good_cut w hconst (mt (isAltWord_iff hm w).2 hw)
        refine collapse_adjacent_eq_zero h.apply_one hm2 _ k hk (by
          cases h1 : w k <;> cases h2 : w ⟨k.1 + 1, hk⟩ <;>
            simp_all [h.mul_star_self, h.star_mul_self]) fun σ hσ hun ↦ ?_
        obtain ⟨B, hB, hBlt, hBnot⟩ := hcut σ hσ hun; refine prod_eq_zero hB ?_
        rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin, Function.comp_def]
        exact ih #B hBlt (σ.1.nonempty_of_mem_parts hB).card_pos.ne'
          (fun i ↦ w (B.orderEmbOfFin rfl i)) hBnot

/-- Both formal `R`-diagonal determining series of a Haar unitary equal the noncrossing Möbius
series `1 + ∑_{n ≥ 1} (-1)^{n - 1} C_{n - 1} X^n`. -/
theorem IsHaarUnitary.rDiagonalSeries [StarRing A] {φ : A →ₗ[R] R} {u : A}
    (h : IsHaarUnitary φ u) (c : Bool) : TauCeti.rDiagonalSeries φ u c =
      PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : R) := by
  have heq := h.isRDiagonal.rDiagonalSeries_eq_iff_apply_pow_eq.2 fun _ ↦ by
    rw [h.mul_star_self, h.star_mul_self]
  have h1 : freeCumulantSeries φ (1 : A) = 1 + X := by
    have hinv := boxedConvolution_momentSeries_mobius (1 : A) h.apply_one
    rw [show momentSeries φ (1 : A) = PowerSeries.mk 1 by ext n; simp [h.apply_one],
      boxedConvolution_mk_one_mobius] at hinv; exact hinv.symm
  have hbox := h.isRDiagonal.freeCumulantSeries_mul_star_of_rDiagonalSeries_eq heq
  rw [h.mul_star_self] at hbox
  have hf : TauCeti.rDiagonalSeries φ u false =
      PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : R) := by
    rw [← boxedConvolution_one_add_X (TauCeti.rDiagonalSeries φ u false),
      ← boxedConvolution_mk_one_mobius (R := R), ← boxedConvolution_assoc, ← hbox, h1,
      one_add_X_boxedConvolution]
  cases c; exacts [hf, heq.symm.trans hf]

/-- *Signed Catalan determining cumulants*: both `R`-diagonal determining sequences of a Haar
unitary equal `n ↦ (-1) ^ n * catalan n`. -/
theorem IsHaarUnitary.rDiagonalDeterminingSequence [StarRing A] {φ : A →ₗ[R] R} {u : A}
    (h : IsHaarUnitary φ u) (c : Bool) (n : ℕ) :
    TauCeti.rDiagonalDeterminingSequence φ u c n = (-1) ^ n * (catalan n : R) := by
  simpa using congrArg (coeff (n + 1)) (h.rDiagonalSeries c)
end RDiagonalHaar
section ConjSubalgebra
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
/-- The unital `R`-subalgebra `u_unit ^ m * S * u_unit ^ (-m)` obtained by conjugating `S`. -/
def conjUnitPowSubalgebra (u_unit : Aˣ) (S : Subalgebra R A) (m : ℤ) : Subalgebra R A :=
  S.map (MulSemiringAction.toAlgAut (ConjAct Aˣ) R A (ConjAct.toConjAct (u_unit ^ m))).toAlgHom

/-- Definitional unfolding of `conjUnitPowSubalgebra`. -/
theorem conjUnitPowSubalgebra_def (u_unit : Aˣ) (S : Subalgebra R A) (m : ℤ) :
    conjUnitPowSubalgebra u_unit S m = S.map (MulSemiringAction.toAlgAut (ConjAct Aˣ) R A
      (ConjAct.toConjAct (u_unit ^ m))).toAlgHom := by rw [conjUnitPowSubalgebra]

/-- Membership in `conjUnitPowSubalgebra u_unit S m` is conjugation of some `z ∈ S` by
`u_unit ^ m`. -/
@[simp, grind =] theorem mem_conjUnitPowSubalgebra_iff {u_unit : Aˣ} {S : Subalgebra R A}
    {m : ℤ} {y : A} : y ∈ conjUnitPowSubalgebra u_unit S m ↔
      ∃ z ∈ S, ((u_unit ^ m : Aˣ) : A) * z * (u_unit ^ (-m) : Aˣ) = y := by
  rw [conjUnitPowSubalgebra_def, Subalgebra.mem_map]; simp [ConjAct.units_smul_def, zpow_neg]

/-- Conjugation by `u_unit ^ 0` fixes every subalgebra `S`. -/
@[simp, grind =] theorem conjUnitPowSubalgebra_zero (u_unit : Aˣ) (S : Subalgebra R A) :
    conjUnitPowSubalgebra u_unit S 0 = S := by ext y; simp
end ConjSubalgebra
end ProbabilityTheory
namespace TauCeti
section PolarAndConjugation
variable {R A ι : Type*} [CommRing R]
section PolarSemiring
variable [Semiring A] [Algebra R A] [StarRing A] {φ : A →ₗ[R] R} {B : ι → Subalgebra R A}
/-- *Polar `R`-diagonality (`u * x`)*: if `(B_i)` is freely independent for `φ`, `i ≠ j`, `u` is
`R`-diagonal (`u, star u ∈ B i`), and `x, star x ∈ B j`, then `u * x` is `R`-diagonal. -/
theorem IsFreelyIndependent.isRDiagonal_mul_right (h : IsFreelyIndependent φ B) {i j : ι}
    (hij : i ≠ j) {u x : A} (hu : IsRDiagonal φ u) (huB : u ∈ B i) (hsuB : Star.star u ∈ B i)
    (hxB : x ∈ B j) (hsxB : Star.star x ∈ B j) : IsRDiagonal φ (u * x) where
  apply_one := hu.apply_one
  freeCumulant_eq_zero := by
    intro m hm w hw; classical
    let letter (z : Fin (2 * m)) : A := if w ⟨(z : ℕ) / 2, by omega⟩ then
      if Even (z : ℕ) then Star.star x else Star.star u else if Even (z : ℕ) then u else x
    let lbl (z : Fin (2 * m)) : ι := if Even (z : ℕ) ↔ !w ⟨(z : ℕ) / 2, by omega⟩ then i else j
    have hmem_lbl (z : Fin (2 * m)) : letter z ∈ B (lbl z) := by
      dsimp [letter, lbl]
      by_cases hwz : w ⟨(z : ℕ) / 2, by omega⟩ <;> by_cases hev : Even (z : ℕ) <;>
        simp [hwz, hev, huB, hsuB, hxB, hsxB]
    have hpair : (fun r : Fin m ↦ if w r then Star.star (u * x) else u * x) =
        fun r : Fin m ↦ letter ⟨2 * r.1, by omega⟩ * letter ⟨2 * r.1 + 1, by omega⟩ :=
      funext fun r ↦ by
        have hev0 : Even (2 * r.1) := ⟨r.1, by omega⟩
        have hodd1 : ¬Even (2 * r.1 + 1) := by rw [Nat.even_iff]; omega
        have hr1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
        cases hwr : w r <;> simp [letter, hr1, hwr, hev0, hodd1, star_mul]
    rw [hpair, freeCumulant_mul_pair_eq_sum]
    refine sum_eq_zero fun σ hσ ↦ by_contra fun hprod_ne ↦ ?_
    have hpure : ∀ D ∈ σ.1.parts, ∀ a ∈ D, ∀ b ∈ D,
        (Even (a : ℕ) ↔ !w ⟨(a : ℕ) / 2, by omega⟩) ↔
          (Even (b : ℕ) ↔ !w ⟨(b : ℕ) / 2, by omega⟩) :=
      fun D hD a ha b hb ↦ by_contra fun hdiff ↦ hprod_ne <| prod_eq_zero hD <|
        h.freeCumulant_eq_zero hu.apply_one (fun z _ ↦ hmem_lbl z) ha hb (by
          dsimp [lbl]; by_cases h1 : (Even (a : ℕ) ↔ !w ⟨(a : ℕ) / 2, by omega⟩) <;>
            by_cases h2 : (Even (b : ℕ) ↔ !w ⟨(b : ℕ) / 2, by omega⟩)
          · exact (hdiff (iff_of_true h1 h2)).elim
          · rw [ite_eq_left h1, ite_eq_right h2]; exact hij
          · rw [ite_eq_right h1, ite_eq_left h2]; exact hij.symm
          · exact (hdiff (iff_of_false h1 h2)).elim)
    refine hw (polar_word_combinatorics hm w σ (mem_filter.1 hσ).2 hpure fun S hSne hSD ↦
      by_contra fun hnot_alt ↦ hprod_ne <| prod_eq_zero hSD ?_)
    rw [← freeCumulant_comp_of_strictMonoOn φ ((strictMono_uPos w).strictMonoOn ↑S),
      freeCumulant_eq_freeCumulant_comp_orderEmbOfFin,
      show (letter ∘ uPos w) ∘ S.orderEmbOfFin rfl =
        fun i : Fin #S ↦ if w (S.orderEmbOfFin rfl i) then Star.star u else u from funext fun i ↦ by
          dsimp [Function.comp_def, letter]; rw [div_two_uPos]; dsimp [uPos]
          by_cases hr : w (S.orderEmbOfFin rfl i) <;> simp [hr]]
    exact hu.freeCumulant_eq_zero hSne.card_pos.ne' _ hnot_alt

/-- *Polar `R`-diagonality (`x * u`)*: under the hypotheses of `isRDiagonal_mul_right`, `x * u` is
also `R`-diagonal. -/
theorem IsFreelyIndependent.isRDiagonal_mul_left (h : IsFreelyIndependent φ B) {i j : ι}
    (hij : i ≠ j) {u x : A} (hu : IsRDiagonal φ u) (huB : u ∈ B i) (hsuB : Star.star u ∈ B i)
    (hxB : x ∈ B j) (hsxB : Star.star x ∈ B j) : IsRDiagonal φ (x * u) := by
  simpa [star_mul] using (h.isRDiagonal_mul_right hij hu.star hsuB (by simpa using huB)
    hsxB (by simpa using hxB)).star
end PolarSemiring
section ConjugationRing
variable [Ring A] [Algebra R A] [StarRing A] {φ : A →ₗ[R] R} {B : ι → Subalgebra R A}
private lemma zpow_mem_of_mem {S : Subalgebra R A} {u : A} (huB : u ∈ S) (hsuB : Star.star u ∈ S)
    {u_unit : Aˣ} (hu_val : (u_unit : A) = u) (hu_inv : (↑u_unit⁻¹ : A) = Star.star u) (k : ℤ) :
    ((u_unit ^ k : Aˣ) : A) ∈ S := by
  rcases k with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hu_val]; exact pow_mem huB n
  · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hu_inv]; exact pow_mem hsuB (n + 1)

/-- *Expectation invariance under Haar-unitary conjugation (no traciality assumed)*: for `m : ℤ`
and `z ∈ B j`, `φ (u_unit ^ m * z * u_unit ^ (-m)) = φ z`. -/
theorem IsFreelyIndependent.apply_zpow_mul_zpow_neg (h : IsFreelyIndependent φ B) {i j : ι}
    (hij : i ≠ j) {u : A} (hu : ProbabilityTheory.IsHaarUnitary φ u) (huB : u ∈ B i)
    (hsuB : Star.star u ∈ B i) {u_unit : Aˣ} (hu_val : (u_unit : A) = u)
    (hu_inv : (↑u_unit⁻¹ : A) = Star.star u) (m : ℤ) {z : A} (hz : z ∈ B j) :
    φ (((u_unit ^ m : Aˣ) : A) * z * (u_unit ^ (-m) : Aˣ)) = φ z := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rw [h.apply_mul_mul_of_ne hu.apply_one hij (zpow_mem_of_mem huB hsuB hu_val hu_inv m) hz
    (zpow_mem_of_mem huB hsuB hu_val hu_inv (-m)), ← Units.val_mul, zpow_neg, mul_inv_cancel,
    Units.val_one, hu.apply_one, one_mul]

/-- Specialization of `apply_zpow_mul_zpow_neg` to `hu.toUnits`. -/
theorem IsFreelyIndependent.apply_toUnits_zpow_mul_zpow_neg (h : IsFreelyIndependent φ B)
    {i j : ι} (hij : i ≠ j) {u : A} (hu : ProbabilityTheory.IsHaarUnitary φ u) (huB : u ∈ B i)
    (hsuB : Star.star u ∈ B i) (m : ℤ) {z : A} (hz : z ∈ B j) :
    φ (((hu.toUnits ^ m : Aˣ) : A) * z * (hu.toUnits ^ (-m) : Aˣ)) = φ z :=
  h.apply_zpow_mul_zpow_neg hij hu huB hsuB rfl rfl m hz

/-- *Polar `R`-diagonal determining series (`u * x`)*: for Haar `u` and free selfadjoint `x`, both
determining series of `u * x` equal `C_{φ, x^2}(X) ⊠ μ_{\mathrm{NC}}(X)`. -/
theorem IsFreelyIndependent.rDiagonalSeries_mul_of_isSelfAdjoint (h : IsFreelyIndependent φ B)
    {i j : ι} (hij : i ≠ j) {u x : A} (hu : ProbabilityTheory.IsHaarUnitary φ u) (huB : u ∈ B i)
    (hsuB : Star.star u ∈ B i) (hxB : x ∈ B j) (hx : IsSelfAdjoint x) (c : Bool) :
    rDiagonalSeries φ (u * x) c = (freeCumulantSeries φ (x ^ 2)).boxedConvolution
      (PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : R)) := by
  have hux_rd := h.isRDiagonal_mul_right hij hu.isRDiagonal huB hsuB hxB (hx.star_eq.symm ▸ hxB)
  have hpow1 (n : ℕ) : φ (((u * x) * Star.star (u * x)) ^ n) = φ ((x ^ 2) ^ n) := by
    have hpow_conj : (u * x ^ 2 * Star.star u) ^ n = u * (x ^ 2) ^ n * Star.star u := by
      induction n with
      | zero => simp [hu.mul_star_self]
      | succ n ih =>
        rw [pow_succ, ih, show u * (x ^ 2) ^ n * Star.star u * (u * x ^ 2 * Star.star u) =
          u * (x ^ 2) ^ n * (Star.star u * u) * x ^ 2 * Star.star u by simp only [mul_assoc],
          hu.star_mul_self, mul_one, mul_assoc u ((x ^ 2) ^ n) (x ^ 2), ← pow_succ]
    rw [show (u * x) * Star.star (u * x) = u * x ^ 2 * Star.star u by
      rw [star_mul, hx.star_eq, sq]; simp only [mul_assoc], hpow_conj]
    simpa using h.apply_toUnits_zpow_mul_zpow_neg hij hu huB hsuB 1 (pow_mem (pow_mem hxB 2) n)
  have hpow2 (n : ℕ) : φ ((Star.star (u * x) * (u * x)) ^ n) = φ ((x ^ 2) ^ n) := by
    rw [show Star.star (u * x) * (u * x) = x ^ 2 by
      rw [star_mul, hx.star_eq, mul_assoc x (Star.star u) (u * x),
        ← mul_assoc (Star.star u) u x, hu.star_mul_self, one_mul, sq]]
  have heq := hux_rd.rDiagonalSeries_eq_iff_apply_pow_eq.2 fun n ↦ (hpow1 n).trans (hpow2 n).symm
  have hbox := (freeCumulantSeries_congr φ (x ^ 2) (ψ := φ) (b := (u * x) * Star.star (u * x))
      (PowerSeries.ext fun n ↦ by simp [(hpow1 n).symm])).trans
    (hux_rd.freeCumulantSeries_mul_star_of_rDiagonalSeries_eq heq)
  have hf : rDiagonalSeries φ (u * x) false = (freeCumulantSeries φ (x ^ 2)).boxedConvolution
      (PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : R)) := by
    rw [← boxedConvolution_one_add_X (rDiagonalSeries φ (u * x) false),
      ← boxedConvolution_mk_one_mobius (R := R), ← boxedConvolution_assoc, ← hbox]
  cases c; exacts [hf, heq.symm.trans hf]

/-- *Polar `R`-diagonal determining series (`x * u`)*: both determining series of `x * u` equal
`C_{φ, x^2}(X) ⊠ μ_{\mathrm{NC}}(X)` when `u` is Haar and `x` is free and selfadjoint. -/
theorem IsFreelyIndependent.rDiagonalSeries_mul_left_of_isSelfAdjoint (h : IsFreelyIndependent φ B)
    {i j : ι} (hij : i ≠ j) {u x : A} (hu : ProbabilityTheory.IsHaarUnitary φ u) (huB : u ∈ B i)
    (hsuB : Star.star u ∈ B i) (hxB : x ∈ B j) (hx : IsSelfAdjoint x) (c : Bool) :
    rDiagonalSeries φ (x * u) c = (freeCumulantSeries φ (x ^ 2)).boxedConvolution
      (PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : R)) := by
  rw [← show Star.star (Star.star u * x) = x * u by rw [star_mul, star_star, hx.star_eq],
    rDiagonalSeries_star]
  exact h.rDiagonalSeries_mul_of_isSelfAdjoint hij hu.star hsuB (by simpa using huB) hxB hx (!c)

/-- *`ℤ`-indexed free independence of integer-power conjugated subalgebras (no traciality)*:
`(u_unit ^ m * B j * u_unit ^ (-m))_{m : ℤ}` is freely independent with respect to `φ`. -/
theorem IsFreelyIndependent.conjUnitPowSubalgebra (h : IsFreelyIndependent φ B) {i j : ι}
    (hij : i ≠ j) {u : A} (hu : ProbabilityTheory.IsHaarUnitary φ u) (huB : u ∈ B i)
    (hsuB : Star.star u ∈ B i) {u_unit : Aˣ} (hu_val : (u_unit : A) = u)
    (hu_inv : (↑u_unit⁻¹ : A) = Star.star u) :
    IsFreelyIndependent φ (ProbabilityTheory.conjUnitPowSubalgebra u_unit (B j)) := by
  have hu_mem := zpow_mem_of_mem huB hsuB hu_val hu_inv
  have hu_zero (k : ℤ) (hk : k ≠ 0) : φ ((u_unit ^ k : Aˣ) : A) = 0 := by
    rw [hu.apply_zpow hu_val hu_inv k, ite_eq_right hk]
  let C := ProbabilityTheory.conjUnitPowSubalgebra u_unit (B j)
  have hrec (m₀ : ℤ) (z₀ : A) (yl : List (ℤ × A)) (hz₀ : z₀ ∈ B j ∧ φ z₀ = 0)
      (hy : ∀ p ∈ yl, p.2 ∈ C p.1 ∧ φ p.2 = 0) (hc : (m₀ :: yl.map Prod.fst).IsChain (· ≠ ·)) :
      ∃ (x0 : ι × A) (tl : List (ι × A)), x0.1 = j ∧ ((x0 :: tl).map Prod.fst).IsChain (· ≠ ·) ∧
        (∀ x ∈ x0 :: tl, x.2 ∈ B x.1 ∧ φ x.2 = 0) ∧
        ((u_unit ^ m₀ : Aˣ) : A) * ((x0 :: tl).map Prod.snd).prod =
          ((u_unit ^ m₀ : Aˣ) * z₀ * (u_unit ^ (-m₀) : Aˣ)) * (yl.map Prod.snd).prod := by
    induction yl generalizing m₀ z₀ with
    | nil =>
      rcases eq_or_ne m₀ 0 with rfl | hm₀
      · exact ⟨(j, z₀), [], rfl, by simp, by simp [hz₀], by simp⟩
      · exact ⟨(j, z₀), [(i, ↑(u_unit ^ (-m₀)))], rfl, by simp [hij.symm], fun x hx ↦ by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hz₀
          · exact (List.mem_singleton.1 hx) ▸ ⟨hu_mem _, hu_zero _ (neg_ne_zero.2 hm₀)⟩,
          by simp [mul_assoc]⟩
    | cons p yl ih =>
      obtain ⟨⟨z₁, hz₁B, hz₁y⟩, hc0⟩ :=
        (hy p List.mem_cons_self).imp_left ProbabilityTheory.mem_conjUnitPowSubalgebra_iff.1
      rw [← hz₁y, h.apply_zpow_mul_zpow_neg hij hu huB hsuB hu_val hu_inv p.1 hz₁B] at hc0
      simp only [List.map_cons, List.isChain_cons_cons] at hc
      obtain ⟨x0, tl, hx01, halt, hB0, hpr⟩ :=
        ih p.1 z₁ ⟨hz₁B, hc0⟩ (fun q hq ↦ hy q (List.mem_cons_of_mem p hq)) hc.2
      refine ⟨(j, z₀), (i, ↑(u_unit ^ (-m₀ + p.1))) :: x0 :: tl, rfl,
        by simp only [List.map_cons, List.isChain_cons_cons, hx01] at halt ⊢
           exact ⟨hij.symm, hij, halt⟩, fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx; · exact hz₀
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hu_mem _, hu_zero _ fun hd ↦ hc.1 (by omega)⟩
        · exact hB0 x hx
      · simp only [List.map_cons, List.prod_cons, ← hz₁y, zpow_add, Units.val_mul, mul_assoc]
          at hpr ⊢
        rw [hpr]
  rw [isFreelyIndependent_iff]; rintro (_ | ⟨p0, yl⟩) hne halt hmem hcent; · exact (hne rfl).elim
  obtain ⟨z0, hz0B, hz0y⟩ :=
    ProbabilityTheory.mem_conjUnitPowSubalgebra_iff.1 (hmem p0 List.mem_cons_self)
  have hz00 : φ z0 = 0 := by
    have hc := hcent p0 List.mem_cons_self
    rwa [← hz0y, h.apply_zpow_mul_zpow_neg hij hu huB hsuB hu_val hu_inv p0.1 hz0B] at hc
  obtain ⟨x0, tl, hx01, hw_alt, hw_B0, hw_pr⟩ := hrec p0.1 z0 yl ⟨hz0B, hz00⟩
    (fun q hq ↦ ⟨hmem q (List.mem_cons_of_mem p0 hq), hcent q (List.mem_cons_of_mem p0 hq)⟩)
    (by simpa using halt)
  simp only [List.map_cons, List.prod_cons, ← hz0y, ← hw_pr]; have hf := isFreelyIndependent_iff.1 h
  rcases eq_or_ne p0.1 0 with hp0 | hp0
  · rw [hp0, zpow_zero, Units.val_one, one_mul]
    exact hf (x0 :: tl) (by simp) hw_alt (fun x hx ↦ (hw_B0 x hx).1) (fun x hx ↦ (hw_B0 x hx).2)
  · exact hf ((i, ↑(u_unit ^ p0.1)) :: x0 :: tl) (by simp)
      (by simp only [List.map_cons, List.isChain_cons_cons, hx01] at hw_alt ⊢; exact ⟨hij, hw_alt⟩)
      (fun x hx ↦ (List.mem_cons.1 hx).elim (· ▸ hu_mem p0.1) fun hx ↦ (hw_B0 x hx).1)
      (fun x hx ↦ (List.mem_cons.1 hx).elim (· ▸ hu_zero p0.1 hp0) fun hx ↦ (hw_B0 x hx).2)

/-- Specialization of `IsFreelyIndependent.conjUnitPowSubalgebra` to `hu.toUnits`. -/
theorem IsFreelyIndependent.conjToUnitsPowSubalgebra (h : IsFreelyIndependent φ B) {i j : ι}
    (hij : i ≠ j) {u : A} (hu : ProbabilityTheory.IsHaarUnitary φ u) (huB : u ∈ B i)
    (hsuB : Star.star u ∈ B i) :
    IsFreelyIndependent φ (ProbabilityTheory.conjUnitPowSubalgebra hu.toUnits (B j)) :=
  h.conjUnitPowSubalgebra hij hu huB hsuB rfl rfl
end ConjugationRing
end PolarAndConjugation
end TauCeti
