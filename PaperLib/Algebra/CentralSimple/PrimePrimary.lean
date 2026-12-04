module

public import PaperLib.Algebra.BrauerGroup.PrimaryDecomposition
public import PaperLib.Algebra.CentralSimple.SeveriBrauer
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.Wedderburn

/-!
# Prime-Primary Arithmetic, Cyclic-Orbit Divisibility, Prime-to-`p` Splitting, and Ideal Dimensions

This module develops four reusable arithmetic, combinatorial, and structural tools for central
simple algebras and prime-primary reduction:

1. **`p`-adic valuation of prime-power binomial coefficients**
   (`PaperLib.Nat.choose_prime_pow_pos`,
   `PaperLib.Nat.factorization_choose_prime_pow_prime_pow`,
   `PaperLib.Nat.pow_dvd_choose_prime_pow_iff`):
   for every prime `p` and `m ≤ n`, `Nat.choose (p ^ n) (p ^ m)` is positive and has exact
   `p`-adic valuation `n - m`.
2. **Cyclic `ℤ / p`-orbit divisibility on `p`-tuples** (`PaperLib.Algebra.cyclicShift`,
   `PaperLib.Algebra.cyclicShift_eq_self_iff_const`,
   `PaperLib.Algebra.const_and_sum_eq_prime_pow_iff`,
   `PaperLib.Algebra.exists_const_of_sum_eq_prime_pow`,
   `PaperLib.Algebra.prime_dvd_sum_of_cyclicShift_invariant`): cyclic shift on `Fin p → α`,
   fixed-point characterization as constant tuples, unique constant `p`-tuple summing to `p ^ m`,
   and divisibility by `p` of cyclic-shift-invariant sums over shift-stable sets free of constant
   tuples.
3. **Prime-to-`p` splitting to the `p`-primary division component**
   (`PaperLib.Algebra.index_baseChange_eq_of_coprime`,
   `PaperLib.BrauerGroup.exists_primeToP_baseChange_eq_primaryProj`,
   `PaperLib.Algebra.exists_primeToP_splitting_primaryProj`,
   `PaperLib.Algebra.exists_primaryProj_divisionRing_and_primeToP_splitting`): for any
   finite-dimensional central simple `K`-algebra `A` and prime `p`, there exists a finite separable
   extension `L / K` of degree coprime to `p` over which `[A]_L = [D]_L` in `BrauerGroup L` for a
   central division `K`-algebra `D` representing `primaryProj K p hp [A]` of degree
   `p ^ (index K A).factorization p`, preserving the `p`-primary Schur index.
4. **Existence criterion for left and right ideals and flags of prescribed reduced dimensions**
   (`PaperLib.Algebra.exists_ideal_reducedDim_iff`,
   `PaperLib.Algebra.exists_rightIdeal_reducedDim_iff`,
   `PaperLib.Algebra.exists_rightIdeal_flag_iff`,
   `PaperLib.Algebra.exists_rightIdeal_flag_endpoints`): a finite-dimensional central simple
   `K`-algebra `A` contains a left ideal (equivalently, a right ideal) of reduced dimension `k` if
   and only if `index K A ∣ k` and `k ≤ deg K A`, and admits a flag of right ideals with weakly
   increasing reduced dimensions `dims` in `[0, deg K A]` if and only if `index K A` divides every
   entry of `dims`.

## Main declarations

* `PaperLib.Nat.choose_prime_pow_pos`, `PaperLib.Nat.factorization_choose_prime_pow_prime_pow`,
  `PaperLib.Nat.pow_dvd_choose_prime_pow_iff`, `PaperLib.Nat.factorization_choose_eight_two`
* `PaperLib.Algebra.cyclicShift`, `PaperLib.Algebra.cyclicShift_eq_self_iff_const`,
  `PaperLib.Algebra.const_and_sum_eq_prime_pow_iff`,
  `PaperLib.Algebra.exists_const_of_sum_eq_prime_pow`,
  `PaperLib.Algebra.prime_dvd_sum_of_cyclicShift_invariant`
* `PaperLib.Algebra.index_baseChange_eq_of_coprime`,
  `PaperLib.BrauerGroup.exists_primeToP_baseChange_eq_primaryProj`,
  `PaperLib.Algebra.exists_primeToP_splitting_primaryProj`,
  `PaperLib.Algebra.exists_primaryProj_divisionRing_and_primeToP_splitting`
* `PaperLib.Algebra.reducedDim_rightIdealOrderIso`, `PaperLib.Algebra.exists_ideal_reducedDim_iff`,
  `PaperLib.Algebra.exists_rightIdeal_reducedDim_iff`,
  `PaperLib.Algebra.exists_rightIdeal_flag_iff`,
  `PaperLib.Algebra.exists_rightIdeal_flag_endpoints`,
  `PaperLib.Algebra.exists_rightIdeal_reducedDim_real_quaternion`,
  `PaperLib.Algebra.exists_rightIdeal_reducedDim_matrix_fin_two_rat`
-/

public section

open scoped TensorProduct _root_.Quaternion

universe u

/-! ### 1. `p`-adic valuation of prime-power binomial coefficients -/

namespace PaperLib.Nat

/-- For a prime `p` and exponents `m ≤ n`, `Nat.choose (p ^ n) (p ^ m)` is strictly positive. -/
theorem choose_prime_pow_pos {p : ℕ} (hp : p.Prime) {m n : ℕ} (hmn : m ≤ n) :
    0 < Nat.choose (p ^ n) (p ^ m) :=
  Nat.choose_pos (Nat.pow_le_pow_right hp.pos hmn)

/-- For a prime `p` and exponents `m ≤ n`, the `p`-adic valuation of `Nat.choose (p ^ n) (p ^ m)`
equals `n - m`. -/
theorem factorization_choose_prime_pow_prime_pow {p : ℕ} (hp : p.Prime) {m n : ℕ}
    (hmn : m ≤ n) :
    (Nat.choose (p ^ n) (p ^ m)).factorization p = n - m := by
  rw [Nat.factorization_choose_prime_pow hp (Nat.pow_le_pow_right hp.pos hmn)
    (pow_ne_zero m hp.ne_zero), hp.factorization_pow, Finsupp.single_eq_same]

/-- For prime `p` and `m ≤ n`, `p ^ k` divides `Nat.choose (p ^ n) (p ^ m)` iff `k ≤ n - m`. -/
theorem pow_dvd_choose_prime_pow_iff {p : ℕ} (hp : p.Prime) {m n k : ℕ} (hmn : m ≤ n) :
    p ^ k ∣ Nat.choose (p ^ n) (p ^ m) ↔ k ≤ n - m := by
  rw [hp.pow_dvd_iff_le_factorization (choose_prime_pow_pos hp hmn).ne',
    factorization_choose_prime_pow_prime_pow hp hmn]

/-- Active witness: `Nat.choose (2 ^ 3) (2 ^ 1) = 28` has exact `2`-adic valuation `3 - 1 = 2`. -/
theorem factorization_choose_eight_two :
    Nat.choose (2 ^ 3) (2 ^ 1) = 28 ∧
      (Nat.choose (2 ^ 3) (2 ^ 1)).factorization 2 = 2 ∧
      2 ^ 2 ∣ Nat.choose (2 ^ 3) (2 ^ 1) ∧
      ¬ 2 ^ 3 ∣ Nat.choose (2 ^ 3) (2 ^ 1) := by
  refine ⟨by decide, factorization_choose_prime_pow_prime_pow Nat.prime_two (by decide),
    (pow_dvd_choose_prime_pow_iff Nat.prime_two (by decide)).2 (by decide),
    fun h ↦ absurd ((pow_dvd_choose_prime_pow_iff Nat.prime_two (by decide)).1 h) (by decide)⟩

end PaperLib.Nat

/-! ### 2. Cyclic `ℤ / p`-orbit divisibility on `p`-tuples -/

namespace PaperLib.Algebra

open TauCeti TauCeti.Algebra

section CyclicShift

private lemma finOfNat_succ {p : ℕ} [NeZero p] (k : ℕ) :
    Fin.ofNat p (k + 1) = Fin.ofNat p k + 1 := by
  ext; simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]

private lemma finOfNat_val {p : ℕ} [NeZero p] (a : Fin p) : Fin.ofNat p a.1 = a := by
  ext; simp

private lemma val_nsmul_fin {p : ℕ} [NeZero p] (t : ℕ) (d : Fin p) :
    (t • d).1 = (t * d.1) % p := by
  induction t with
  | zero => simp
  | succ t ih => rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, add_mul, one_mul]

/-- Cyclic left shift on `p`-tuples `Fin p → α`, sending `v` to `i ↦ v (i + 1)`. -/
def cyclicShift {p : ℕ} [NeZero p] {α : Type*} (v : Fin p → α) : Fin p → α :=
  fun i ↦ v (i + 1)

/-- Definitional unfolding of `PaperLib.Algebra.cyclicShift`. -/
theorem cyclicShift_def {p : ℕ} [NeZero p] {α : Type*} (v : Fin p → α) :
    cyclicShift v = fun i ↦ v (i + 1) := (rfl)

/-- Coordinate evaluation of `PaperLib.Algebra.cyclicShift`. -/
@[simp, grind =]
theorem cyclicShift_apply {p : ℕ} [NeZero p] {α : Type*} (v : Fin p → α) (i : Fin p) :
    cyclicShift v i = v (i + 1) := (rfl)

/-- Iterating `cyclicShift` `k` times shifts coordinates by `Fin.ofNat p k`. -/
@[simp, grind =]
theorem cyclicShift_iterate {p : ℕ} [NeZero p] {α : Type*} (k : ℕ) (v : Fin p → α)
    (i : Fin p) :
    (cyclicShift^[k] v) i = v (i + Fin.ofNat p k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicShift_apply, ih, finOfNat_succ, add_assoc,
      add_comm (1 : Fin p)]

/-- Iterating `cyclicShift` `p` times returns every `p`-tuple to itself. -/
@[simp]
theorem cyclicShift_iterate_self {p : ℕ} [NeZero p] {α : Type*} (v : Fin p → α) :
    cyclicShift^[p] v = v := by
  ext i
  have hp0 : Fin.ofNat p p = 0 := by ext; simp
  rw [cyclicShift_iterate, hp0, add_zero]

private lemma cyclicShift_injective {p : ℕ} [NeZero p] {α : Type*} :
    Function.Injective (cyclicShift (p := p) (α := α)) := by
  intro u v h; ext i
  simpa only [cyclicShift_apply, sub_add_cancel] using congrFun h (i - 1)

/-- A `p`-tuple `v : Fin p → α` is fixed by `cyclicShift` if and only if it is constant. -/
theorem cyclicShift_eq_self_iff_const {p : ℕ} [NeZero p] {α : Type*} (v : Fin p → α) :
    cyclicShift v = v ↔ ∀ i j : Fin p, v i = v j := by
  constructor
  · intro h
    have hiter : ∀ k : ℕ, ∀ i : Fin p, v (i + Fin.ofNat p k) = v i := by
      intro k i
      induction k with
      | zero => simp
      | succ k ih => rw [finOfNat_succ, ← add_assoc, ← cyclicShift_apply v, h, ih]
    intro i j
    have h0 : ∀ a : Fin p, v a = v 0 := fun a ↦ by simpa [finOfNat_val] using hiter a.1 0
    rw [h0 i, h0 j]
  · intro h; ext i; exact h (i + 1) i

/-- For a prime `p` and `m ≥ 1`, `v : Fin p → ℕ` is constant with sum `p ^ m` if and only if
`v = fun _ ↦ p ^ (m - 1)`. -/
theorem const_and_sum_eq_prime_pow_iff {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (v : Fin p → ℕ) :
    ((∀ i j : Fin p, v i = v j) ∧ ∑ i : Fin p, v i = p ^ m) ↔
      v = fun _ ↦ p ^ (m - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rintro ⟨hconst, hsum⟩
    have hsum' : p * v 0 = p ^ m := by
      calc p * v 0 = ∑ _ : Fin p, v 0 := by simp
        _ = ∑ i : Fin p, v i := Finset.sum_congr rfl fun i _ ↦ (hconst i 0).symm
        _ = p ^ m := hsum
    have hpow : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hv0 : v 0 = p ^ (m - 1) := Nat.eq_of_mul_eq_mul_left hp.pos (hsum'.trans hpow)
    ext i; rw [hconst i 0, hv0]
  · rintro rfl
    refine ⟨fun _ _ ↦ rfl, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← pow_succ', Nat.sub_add_cancel hm]

/-- For a prime `p` and `m ≥ 1`, there is a unique constant `p`-tuple `v : Fin p → ℕ` whose
coordinates sum to `p ^ m` (namely `fun _ ↦ p ^ (m - 1)`). -/
theorem exists_const_of_sum_eq_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ∃! v : Fin p → ℕ, (∀ i j : Fin p, v i = v j) ∧ ∑ i : Fin p, v i = p ^ m :=
  ⟨fun _ ↦ p ^ (m - 1), (const_and_sum_eq_prime_pow_iff hp hm _).2 rfl,
    fun v hv ↦ (const_and_sum_eq_prime_pow_iff hp hm v).1 hv⟩

private lemma cyclicShift_iterate_injective_of_nonconst {p : ℕ} (hp : p.Prime) [NeZero p]
    {α : Type*} {v : Fin p → α} (hnc : ∃ i j : Fin p, v i ≠ v j) :
    Function.Injective (fun k : Fin p ↦ cyclicShift^[k.1] v) := by
  intro a b hab
  by_contra hne
  have hshift : ∀ i : Fin p, v (i + (b - a)) = v i := by
    intro i
    have h := congrFun hab (i - a)
    dsimp only at h
    rw [cyclicShift_iterate, cyclicShift_iterate, finOfNat_val, finOfNat_val, sub_add_cancel] at h
    have heq : i - a + b = i + (b - a) := by abel
    rw [heq] at h; exact h.symm
  set d : Fin p := b - a
  have hd_pos : 0 < d.1 :=
    Nat.pos_of_ne_zero fun hz ↦ (sub_ne_zero.mpr (Ne.symm hne)) (Fin.ext hz)
  have : Fact p.Prime := ⟨hp⟩
  have hd_ne : (d.1 : ZMod p) ≠ 0 := fun hz ↦
    Nat.not_dvd_of_pos_of_lt hd_pos d.2 ((ZMod.natCast_eq_zero_iff d.1 p).mp hz)
  let u : ℕ := ((d.1 : ZMod p)⁻¹).val
  have hu_zmod : ((u * d.1 : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hd_ne]
  have hu : (u * d.1) % p = 1 % p := by
    have hval := congrArg ZMod.val hu_zmod
    rwa [ZMod.val_natCast, ZMod.val_one, ← Nat.one_mod_eq_one.mpr hp.ne_one] at hval
  have hstep : ∀ t : ℕ, ∀ i : Fin p, v (i + t • d) = v i := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih => intro i; rw [succ_nsmul, ← add_assoc, hshift, ih]
  have hud : u • d = 1 := by ext; rw [val_nsmul_fin, Fin.val_one']; exact hu
  have hfix : cyclicShift v = v := by ext i; rw [cyclicShift_apply, ← hud]; exact hstep u i
  obtain ⟨i, j, hij⟩ := hnc
  exact hij ((cyclicShift_eq_self_iff_const v).1 hfix i j)

/-- **Cyclic `ℤ / p`-orbit divisibility**: for prime `p`, if `T : Finset (Fin p → α)` contains
no constant tuples, is closed under `cyclicShift`, and `w : (Fin p → α) → ℕ` is
`cyclicShift`-invariant on `T`, then `p` divides `∑ v ∈ T, w v`. -/
theorem prime_dvd_sum_of_cyclicShift_invariant {p : ℕ} (hp : p.Prime) [NeZero p]
    {α : Type*} (T : Finset (Fin p → α))
    (hnc : ∀ v ∈ T, ∃ i j : Fin p, v i ≠ v j)
    (hstab : ∀ v ∈ T, cyclicShift v ∈ T)
    (w : (Fin p → α) → ℕ)
    (hw : ∀ v ∈ T, w (cyclicShift v) = w v) :
    p ∣ ∑ v ∈ T, w v := by
  classical
  suffices ∀ n : ℕ, ∀ S : Finset (Fin p → α), S.card = n →
      (∀ v ∈ S, ∃ i j : Fin p, v i ≠ v j) → (∀ v ∈ S, cyclicShift v ∈ S) →
      (∀ v ∈ S, w (cyclicShift v) = w v) → p ∣ ∑ v ∈ S, w v from
    this T.card T rfl hnc hstab hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hncS hstabS hwS
    by_cases hne : S.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hiter_mem : ∀ k : ℕ, cyclicShift^[k] v₀ ∈ S := fun k ↦ by
        induction k with
        | zero => exact hv₀
        | succ k ihk => rw [Function.iterate_succ_apply']; exact hstabS _ ihk
      have hiter_w : ∀ k : ℕ, w (cyclicShift^[k] v₀) = w v₀ := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', hwS _ (hiter_mem k), ihk]
      let O : Finset (Fin p → α) := Finset.univ.image fun k : Fin p ↦ cyclicShift^[k.1] v₀
      have hO_sub : O ⊆ S := fun _ hv ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv; exact hiter_mem k.1
      have hO_card : O.card = p := by
        rw [Finset.card_image_of_injective _ (cyclicShift_iterate_injective_of_nonconst hp
          (hncS v₀ hv₀)), Finset.card_univ, Fintype.card_fin]
      have hsum_O : p ∣ ∑ v ∈ O, w v := by
        have hconst : ∑ v ∈ O, w v = ∑ _ ∈ O, w v₀ := Finset.sum_congr rfl fun _ hv ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv; exact hiter_w k.1
        rw [hconst, Finset.sum_const, smul_eq_mul, hO_card]; exact dvd_mul_right p (w v₀)
      let S' : Finset (Fin p → α) := S \ O
      have hS'_lt : S'.card < n := by
        rw [← hcard, Finset.card_sdiff_of_subset hO_sub, hO_card]
        have hp_le : p ≤ S.card :=
          Nat.le_trans (le_of_eq hO_card.symm) (Finset.card_le_card hO_sub)
        exact Nat.sub_lt (lt_of_lt_of_le hp.pos hp_le) hp.pos
      have hstabS' : ∀ v ∈ S', cyclicShift v ∈ S' := fun v hv ↦ by
        rw [Finset.mem_sdiff] at hv ⊢
        refine ⟨hstabS v hv.1, fun hmem ↦ hv.2 ?_⟩
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
        refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_univ _, cyclicShift_injective ?_⟩
        rw [← Function.iterate_succ_apply' cyclicShift, ← hk]
        ext i
        rw [cyclicShift_iterate, cyclicShift_iterate, finOfNat_succ, finOfNat_val, finOfNat_val,
          sub_add_cancel]
      have hsum_S' : p ∣ ∑ v ∈ S', w v :=
        ih S'.card hS'_lt S' rfl (fun v hv ↦ hncS v (Finset.sdiff_subset hv))
          hstabS' (fun v hv ↦ hwS v (Finset.sdiff_subset hv))
      rw [← Finset.sdiff_union_of_subset hO_sub, Finset.sum_union Finset.sdiff_disjoint]
      exact dvd_add hsum_S' hsum_O
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact dvd_zero p

/-- Active positive and negative witnesses for `prime_dvd_sum_of_cyclicShift_invariant`: the
nonconstant `3`-cycle `{![2, 0, 0], ![0, 2, 0], ![0, 0, 2]}` has sum divisible by `3`, whereas
adjoining the constant tuple `![1, 1, 1]` yields a sum not divisible by `3`. -/
private theorem three_dvd_sum_cyclicShift_witness :
    let T : Finset (Fin 3 → ℕ) := {![2, 0, 0], ![0, 2, 0], ![0, 0, 2]}
    let w : (Fin 3 → ℕ) → ℕ := fun v ↦ ∏ i : Fin 3, (v i + 1)
    (3 ∣ ∑ v ∈ T, w v) ∧ ¬ (3 ∣ ∑ _ ∈ insert ![1, 1, 1] T, 1) := by
  classical
  dsimp only
  let T : Finset (Fin 3 → ℕ) := {![2, 0, 0], ![0, 2, 0], ![0, 0, 2]}
  let w : (Fin 3 → ℕ) → ℕ := fun v ↦ ∏ i : Fin 3, (v i + 1)
  have h1 : cyclicShift (![2, 0, 0] : Fin 3 → ℕ) = ![0, 0, 2] := by ext i; fin_cases i <;> rfl
  have h2 : cyclicShift (![0, 2, 0] : Fin 3 → ℕ) = ![2, 0, 0] := by ext i; fin_cases i <;> rfl
  have h3 : cyclicShift (![0, 0, 2] : Fin 3 → ℕ) = ![0, 2, 0] := by ext i; fin_cases i <;> rfl
  refine ⟨prime_dvd_sum_of_cyclicShift_invariant Nat.prime_three T ?_ ?_ w ?_, ?_⟩
  · intro v hv; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, 1, by decide⟩
    · exact ⟨0, 1, by decide⟩
    · exact ⟨0, 2, by decide⟩
  · intro v hv; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · right; right; exact h1
    · left; exact h2
    · right; left; exact h3
  · intro v _
    simpa only [w, cyclicShift_apply, Equiv.coe_addRight] using
      Equiv.prod_comp (Equiv.addRight (1 : Fin 3)) (fun i : Fin 3 ↦ v i + 1)
  · have hmem : (![1, 1, 1] : Fin 3 → ℕ) ∉ T := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by simpa using congrFun h 0,
        fun h ↦ by simpa using congrFun h 0⟩
    have hcard : T.card = 3 := by
      have ha : (![2, 0, 0] : Fin 3 → ℕ) ∉
          ({![0, 2, 0], ![0, 0, 2]} : Finset (Fin 3 → ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by simpa using congrFun h 0⟩
      rw [Finset.card_insert_of_notMem ha,
        Finset.card_pair (fun h ↦ by simpa using congrFun h 1)]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_insert_of_notMem hmem, hcard]
    decide

end CyclicShift

/-! ### 3. Prime-to-`p` splitting of central simple algebras to their `p`-primary components -/

section PrimeToPSplitting

/-- Scalar extension along a finite field extension `L / K` of degree coprime to `index K A`
preserves the Schur index: `index L (L ⊗[K] A) = index K A`. -/
theorem index_baseChange_eq_of_coprime (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (A : Type*) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hcop : Nat.Coprime (index K A) (Module.finrank K L)) :
    index L (L ⊗[K] A) = index K A :=
  Nat.dvd_antisymm (PaperLib.Algebra.index_baseChange_dvd K A L)
    (hcop.dvd_of_dvd_mul_left (PaperLib.Algebra.index_dvd_finrank_mul_index_baseChange K L A))

end PrimeToPSplitting

end PaperLib.Algebra

namespace PaperLib.BrauerGroup

open TauCeti

/-- For any Brauer class `x : BrauerGroup K` and prime `p`, there exists a finite separable field
extension `L / K` of degree coprime to `p` over which `x` agrees with its `p`-primary projection
`TauCeti.BrauerGroup.primaryProj K p hp x`. -/
theorem exists_primeToP_baseChange_eq_primaryProj
    {K : Type u} [Field K] {p : ℕ} (hp : p.Prime) (x : BrauerGroup.{u, u} K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      FiniteDimensional K L ∧ _root_.Algebra.IsSeparable K L ∧
        Nat.Coprime p (Module.finrank K L) ∧
        TauCeti.BrauerGroup.baseChange K L x =
          TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.primaryProj K p hp x) := by
  set xp := TauCeti.BrauerGroup.primaryProj K p hp x
  set y := x * xp⁻¹
  have hpy : TauCeti.BrauerGroup.primaryProj K p hp y = 1 := by
    simp only [y, xp, map_mul, map_inv, TauCeti.BrauerGroup.primaryProj_idem, mul_inv_cancel]
  have hp_not_ord : ¬ p ∣ _root_.orderOf y := by
    rw [← TauCeti.BrauerGroup.primaryProj_ne_one_iff_dvd_orderOf hp y]; exact not_not.mpr hpy
  have hp_not_idx : ¬ p ∣ PaperLib.BrauerGroup.index y := by
    rwa [TauCeti.BrauerGroup.prime_dvd_index_iff_dvd_orderOf hp y]
  obtain ⟨L, hLf, hLa, hLfin, hLsep, hLdeg, hLy⟩ :=
    PaperLib.BrauerGroup.exists_isSeparable_finrank_eq_index_and_baseChange_eq_one y
  let _ := hLf; let _ := hLa
  refine ⟨L, inferInstance, inferInstance, hLfin, hLsep,
    hLdeg ▸ hp.coprime_iff_not_dvd.mpr hp_not_idx, mul_inv_eq_one.mp ?_⟩
  simpa only [y, map_mul, map_inv] using hLy

end PaperLib.BrauerGroup

namespace PaperLib.Algebra

open TauCeti TauCeti.Algebra

section PrimeToPSplitting

/-- **Prime-to-`p` splitting to the `p`-primary division component**: for a finite-dimensional
central simple `K`-algebra `A`, a prime `p`, and a central division `K`-algebra `D` representing
`TauCeti.BrauerGroup.primaryProj K p hp (TauCeti.BrauerGroup.mk (CSA.of K A))`:
1. `deg K D = p ^ (index K A).factorization p` and
   `(index K A).factorization p = (deg K D).factorization p`;
2. there exists a finite separable extension `L / K` of degree coprime to `p` such that
   `baseChange K L [A] = baseChange K L [D]` in `BrauerGroup L`, and consequently
   `index L (L ⊗[K] A) = deg K D`. -/
theorem exists_primeToP_splitting_primaryProj
    (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    {p : ℕ} (hp : p.Prime)
    (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hD : TauCeti.BrauerGroup.mk (CSA.of K D) =
      TauCeti.BrauerGroup.primaryProj K p hp (TauCeti.BrauerGroup.mk (CSA.of K A))) :
    deg K D = p ^ (index K A).factorization p ∧
      (index K A).factorization p = (deg K D).factorization p ∧
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        FiniteDimensional K L ∧ _root_.Algebra.IsSeparable K L ∧
          Nat.Coprime p (Module.finrank K L) ∧
          TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.mk (CSA.of K A)) =
            TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.mk (CSA.of K D)) ∧
          index L (L ⊗[K] A) = deg K D := by
  have hdeg : deg K D = p ^ (index K A).factorization p := by
    have hidx : deg K D =
        PaperLib.BrauerGroup.index
          (TauCeti.BrauerGroup.primaryProj K p hp (TauCeti.BrauerGroup.mk (CSA.of K A))) :=
      (PaperLib.BrauerGroup.index_eq_deg_of_mk_eq_mk_divisionRing hD.symm).symm
    rw [hidx, TauCeti.BrauerGroup.index_primaryProj hp, PaperLib.BrauerGroup.index_mk]
  have hval : (index K A).factorization p = (deg K D).factorization p := by
    rw [hdeg, hp.factorization_pow, Finsupp.single_eq_same]
  obtain ⟨L, hLf, hLa, hLfin, hLsep, hLcop, hLbc⟩ :=
    PaperLib.BrauerGroup.exists_primeToP_baseChange_eq_primaryProj hp
      (TauCeti.BrauerGroup.mk (CSA.of K A))
  let _ := hLf; let _ := hLa
  have hLbc' : TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.mk (CSA.of K A)) =
      TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.mk (CSA.of K D)) := by
    rw [hD]; exact hLbc
  have hLidx : index L (L ⊗[K] A) = deg K D := by
    have h1 : index L (L ⊗[K] A) = index L (L ⊗[K] D) := by
      simpa only [TauCeti.BrauerGroup.baseChange_mk, PaperLib.BrauerGroup.index_mk] using
        congrArg PaperLib.BrauerGroup.index hLbc'
    have hcopD : Nat.Coprime (index K D) (Module.finrank K L) := by
      rw [index_eq_deg_of_divisionRing D, hdeg]; exact hLcop.pow_left _
    rw [h1, index_baseChange_eq_of_coprime K L D hcopD, index_eq_deg_of_divisionRing D]
  exact ⟨hdeg, hval, L, inferInstance, inferInstance, hLfin, hLsep, hLcop, hLbc', hLidx⟩

/-- Existence form of prime-to-`p` splitting: every finite-dimensional central simple `K`-algebra
`A` admits a `p`-primary central division `K`-algebra `D` representing `primaryProj K p hp [A]`
together with a finite separable prime-to-`p` extension `L / K` equating `[A]_L = [D]_L`. -/
theorem exists_primaryProj_divisionRing_and_primeToP_splitting
    (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    {p : ℕ} (hp : p.Prime) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D) (_ : Algebra.IsCentral K D)
      (_ : FiniteDimensional K D),
      TauCeti.BrauerGroup.mk (CSA.of K D) =
        TauCeti.BrauerGroup.primaryProj K p hp (TauCeti.BrauerGroup.mk (CSA.of K A)) ∧
      deg K D = p ^ (index K A).factorization p ∧
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        FiniteDimensional K L ∧ _root_.Algebra.IsSeparable K L ∧
          Nat.Coprime p (Module.finrank K L) ∧
          TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.mk (CSA.of K A)) =
            TauCeti.BrauerGroup.baseChange K L (TauCeti.BrauerGroup.mk (CSA.of K D)) ∧
          index L (L ⊗[K] A) = deg K D := by
  obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, hDmk⟩ :=
    TauCeti.BrauerGroup.exists_eq_mk_centralDivisionRing K
      (TauCeti.BrauerGroup.primaryProj K p hp (TauCeti.BrauerGroup.mk (CSA.of K A)))
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  obtain ⟨hdeg, -, hL⟩ := exists_primeToP_splitting_primaryProj K A hp D hDmk.symm
  exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, hDmk.symm, hdeg, hL⟩

end PrimeToPSplitting

/-! ### 4. Existence criterion for left and right ideals of prescribed reduced dimension -/

section IdealReducedDim

/-- `rightIdealOrderIso A` preserves reduced dimension over `K`. -/
@[simp]
theorem reducedDim_rightIdealOrderIso (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (J : Submodule Aᵐᵒᵖ A) :
    reducedDim K Aᵐᵒᵖ (rightIdealOrderIso A J) = reducedDim K Aᵐᵒᵖ J := by
  rw [reducedDim_def, reducedDim_def, finrank_rightIdealOrderIso]

private def matrixPrefixColsIdeal (D : Type*) [Ring D] (r m : ℕ) :
    Ideal (Matrix (Fin r) (Fin r) D) where
  carrier := {M | ∀ i j, m ≤ j.1 → M i j = 0}
  add_mem' {M N} hM hN i j hj := by simp [hM i j hj, hN i j hj]
  zero_mem' _ _ _ := rfl
  smul_mem' B {M} hM i j hj := by
    change (B * M) i j = 0; rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hM l j hj, mul_zero]

private def matrixPrefixColsLinearEquiv (K D : Type*) [Field K] [Ring D] [Algebra K D]
    {r m : ℕ} (hmr : m ≤ r) :
    matrixPrefixColsIdeal D r m ≃ₗ[K] (Fin r → Fin m → D) where
  toFun M i j := M.1 i ⟨j.1, lt_of_lt_of_le j.2 hmr⟩
  invFun f :=
    ⟨Matrix.of fun i j ↦ if hj : j.1 < m then f i ⟨j.1, hj⟩ else 0,
      fun i j hj ↦ by simp [Nat.not_lt.mpr hj]⟩
  left_inv M := by
    ext i j
    by_cases hj : j.1 < m
    · simp [hj]
    · simp [hj, M.2 i j (Nat.le_of_not_lt hj)]
  right_inv f := by ext i j; simp [j.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Left-ideal reduced-dimension existence criterion**: a finite-dimensional central simple
`K`-algebra `A` contains a left ideal `I : Ideal A` of reduced dimension `k` if and only if
`index K A ∣ k` and `k ≤ deg K A`. -/
theorem exists_ideal_reducedDim_iff (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] (k : ℕ) :
    (∃ I : Ideal A, reducedDim K A I = k) ↔ index K A ∣ k ∧ k ≤ deg K A := by
  constructor
  · rintro ⟨I, rfl⟩
    refine ⟨index_dvd_reducedDim K A I, ?_⟩
    have hle : Module.finrank K I ≤ Module.finrank K A :=
      Submodule.finrank_le (I.restrictScalars K)
    rw [← deg_mul_reducedDim K A I, ← deg_sq K A, sq] at hle
    exact Nat.le_of_mul_le_mul_left hle (deg_pos K A)
  · rintro ⟨⟨m, rfl⟩, hle⟩
    obtain ⟨r, hr, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨e⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
    let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    have hidx : index K A = deg K D := index_eq_deg_of_algEquiv_matrix e
    have hdeg : deg K A = r * index K A := deg_eq_mul_index_of_algEquiv_matrix e
    have hmr : m ≤ r := by
      rw [hdeg, mul_comm r] at hle; exact Nat.le_of_mul_le_mul_left hle (index_pos K A)
    let Jm : Ideal (Matrix (Fin r) (Fin r) D) := matrixPrefixColsIdeal D r m
    let I : Ideal A := Jm.comap (e : A →+* Matrix (Fin r) (Fin r) D)
    let φ : I ≃ₗ[K] Jm :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          change e (e.symm y.1) ∈ Jm; rw [e.apply_symm_apply]; exact y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (e.toLinearEquiv.map_smul c x.1) }
    have hfin : Module.finrank K I = deg K A * (index K A * m) := by
      rw [(φ.trans (matrixPrefixColsLinearEquiv K D hmr)).finrank_eq,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ← deg_sq K D, hdeg, hidx]
      ring
    exact ⟨I, by rw [reducedDim_def, hfin, Nat.mul_div_right _ (deg_pos K A)]⟩

/-- **Right-ideal reduced-dimension existence criterion**: a finite-dimensional central simple
`K`-algebra `A` contains a right ideal `J : Submodule Aᵐᵒᵖ A` of reduced dimension `k`
(`reducedDim K Aᵐᵒᵖ J = k`) if and only if `index K A ∣ k` and `k ≤ deg K A`. -/
theorem exists_rightIdeal_reducedDim_iff (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] (k : ℕ) :
    (∃ J : Submodule Aᵐᵒᵖ A, reducedDim K Aᵐᵒᵖ J = k) ↔
      index K A ∣ k ∧ k ≤ deg K A := by
  have heq : (∃ J : Submodule Aᵐᵒᵖ A, reducedDim K Aᵐᵒᵖ J = k) ↔
      ∃ I : Ideal Aᵐᵒᵖ, reducedDim K Aᵐᵒᵖ I = k :=
    (rightIdealOrderIso A).toEquiv.exists_congr fun J ↦ by
      change reducedDim K Aᵐᵒᵖ J = k ↔ reducedDim K Aᵐᵒᵖ (rightIdealOrderIso A J) = k
      rw [reducedDim_rightIdealOrderIso]
  rw [heq, exists_ideal_reducedDim_iff K Aᵐᵒᵖ k, PaperLib.Algebra.index_mulOpposite,
    deg_mulOpposite]

/-- **Right-ideal flag existence criterion**: for a weakly increasing list `dims` in
`[0, deg K A]`, a finite-dimensional central simple `K`-algebra `A` admits a flag of right ideals
with reduced dimensions `dims` if and only if `index K A` divides every entry of `dims`. -/
theorem exists_rightIdeal_flag_iff (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] {dims : List ℕ}
    (hsorted : dims.Pairwise (· ≤ ·)) (hbound : ∀ i ∈ dims, i ≤ deg K A) :
    (∃ Js : List (Submodule Aᵐᵒᵖ A), Js.Pairwise (· ≤ ·) ∧
        Js.map (fun J : Submodule Aᵐᵒᵖ A ↦ reducedDim K Aᵐᵒᵖ J) = dims) ↔
      ∀ i ∈ dims, index K A ∣ i := by
  refine ⟨fun ⟨Js, _, hmap⟩ i hi ↦ ?_, fun hdvd ↦ ?_⟩
  · rw [← hmap, List.mem_map] at hi; obtain ⟨J, -, rfl⟩ := hi
    exact ((exists_rightIdeal_reducedDim_iff K A _).mp ⟨J, rfl⟩).1
  · obtain ⟨r, hr, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨e⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K Aᵐᵒᵖ
    let _ := hr; let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    have hidx : index K A = deg K D := by
      rw [← PaperLib.Algebra.index_mulOpposite K A]; exact index_eq_deg_of_algEquiv_matrix e
    have hdeg : deg K A = r * index K A := by
      rw [← deg_mulOpposite K A, ← PaperLib.Algebra.index_mulOpposite K A]
      exact deg_eq_mul_index_of_algEquiv_matrix e
    let mkI : ℕ → Ideal Aᵐᵒᵖ := fun m ↦
      (matrixPrefixColsIdeal D r m).comap (e : Aᵐᵒᵖ →+* Matrix (Fin r) (Fin r) D)
    let mkJ : ℕ → Submodule Aᵐᵒᵖ A := fun m ↦ (rightIdealOrderIso A).symm (mkI m)
    have hmono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → mkJ m₁ ≤ mkJ m₂ := fun h ↦
      (rightIdealOrderIso A).symm.monotone fun _ hx a b hb ↦ hx a b (le_trans h hb)
    have hrdim : ∀ m : ℕ, m ≤ r → reducedDim K Aᵐᵒᵖ (mkJ m) = m * index K A := by
      intro m hmr
      let φ : mkI m ≃ₗ[K] matrixPrefixColsIdeal D r m :=
        { toFun := fun x ↦ ⟨e x.1, x.2⟩
          invFun := fun y ↦ ⟨e.symm y.1, by
            change e (e.symm y.1) ∈ matrixPrefixColsIdeal D r m
            rw [e.apply_symm_apply]; exact y.2⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
          map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (e.toLinearEquiv.map_smul c x.1) }
      have hfin : Module.finrank K (mkI m) = deg K A * (m * index K A) := by
        rw [(φ.trans (matrixPrefixColsLinearEquiv K D hmr)).finrank_eq,
          Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, ← deg_sq K D, hdeg, hidx]
        ring
      rw [← reducedDim_rightIdealOrderIso K A (mkJ m), OrderIso.apply_symm_apply,
        reducedDim_def, deg_mulOpposite, hfin, Nat.mul_div_right _ (deg_pos K A)]
    refine ⟨dims.map (fun i ↦ mkJ (i / index K A)), by
        rw [List.pairwise_map]
        exact hsorted.imp fun hij ↦ hmono (Nat.div_le_div_right hij), ?_⟩
    rw [List.map_map]
    have hmap : ∀ (l : List ℕ), (∀ i ∈ l, i ∈ dims) →
        l.map (fun i ↦ reducedDim K Aᵐᵒᵖ (mkJ (i / index K A))) = l := by
      intro l hl; induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx := hl x List.mem_cons_self
        have hle : x / index K A ≤ r :=
          Nat.div_le_of_le_mul (by rw [mul_comm]; exact hdeg ▸ hbound x hx)
        rw [List.map_cons, hrdim _ hle, Nat.div_mul_cancel (hdvd x hx),
          ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)]
    exact hmap dims fun _ h ↦ h

/-- The endpoint right ideals `⊥` and `⊤` always have reduced dimensions `0` and `deg K A` and
form the endpoint flag `[⊥, ⊤]`. -/
theorem exists_rightIdeal_flag_endpoints (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    (∃ J : Submodule Aᵐᵒᵖ A, reducedDim K Aᵐᵒᵖ J = 0) ∧
      (∃ J : Submodule Aᵐᵒᵖ A, reducedDim K Aᵐᵒᵖ J = deg K A) ∧
      (∃ Js : List (Submodule Aᵐᵒᵖ A), Js.Pairwise (· ≤ ·) ∧
        Js.map (fun J : Submodule Aᵐᵒᵖ A ↦ reducedDim K Aᵐᵒᵖ J) = [0, deg K A]) := by
  have h0 : reducedDim K Aᵐᵒᵖ (⊥ : Submodule Aᵐᵒᵖ A) = 0 := reducedDim_of_subsingleton K Aᵐᵒᵖ _
  have htop : reducedDim K Aᵐᵒᵖ (⊤ : Submodule Aᵐᵒᵖ A) = deg K A := by
    have hfin : Module.finrank K (⊤ : Submodule Aᵐᵒᵖ A) = Module.finrank K A :=
      ((Submodule.topEquiv (R := Aᵐᵒᵖ) (M := A)).restrictScalars K).finrank_eq
    rw [reducedDim_def, deg_mulOpposite, hfin, ← deg_sq K A, sq,
      Nat.mul_div_right _ (deg_pos K A)]
  exact ⟨⟨⊥, h0⟩, ⟨⊤, htop⟩, ⟨[⊥, ⊤], by simp, by simp [htop]⟩⟩

/-- Active negative and positive witnesses on Hamilton's real quaternion algebra `ℍ[ℝ]`:
no right ideal has reduced dimension `1`, whereas a right ideal of reduced dimension `2` exists. -/
theorem exists_rightIdeal_reducedDim_real_quaternion :
    (¬ ∃ J : Submodule ℍ[ℝ]ᵐᵒᵖ ℍ[ℝ], reducedDim ℝ ℍ[ℝ]ᵐᵒᵖ J = 1) ∧
      (∃ J : Submodule ℍ[ℝ]ᵐᵒᵖ ℍ[ℝ], reducedDim ℝ ℍ[ℝ]ᵐᵒᵖ J = 2) := by
  have hdeg : deg ℝ ℍ[ℝ] = 2 :=
    deg_eq_of_finrank_eq_sq (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)
  have hidx : index ℝ ℍ[ℝ] = 2 := by rw [index_eq_deg_of_divisionRing ℍ[ℝ], hdeg]
  rw [exists_rightIdeal_reducedDim_iff, exists_rightIdeal_reducedDim_iff, hidx, hdeg]
  exact ⟨by omega, ⟨dvd_refl 2, le_refl 2⟩⟩

/-- Active positive and negative witnesses on `Matrix (Fin 2) (Fin 2) ℚ`: a right ideal of reduced
dimension `1` exists, whereas no right ideal has reduced dimension `3`. -/
theorem exists_rightIdeal_reducedDim_matrix_fin_two_rat :
    (∃ J : Submodule (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℚ),
        reducedDim ℚ (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ J = 1) ∧
      (¬ ∃ J : Submodule (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℚ),
        reducedDim ℚ (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ J = 3) := by
  have hdeg : deg ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 2 := by rw [deg_matrix, deg_self, mul_one]
  have hidx : index ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
    rw [index_matrix, index_eq_deg_of_divisionRing ℚ, deg_self]
  rw [exists_rightIdeal_reducedDim_iff, exists_rightIdeal_reducedDim_iff, hidx, hdeg]
  exact ⟨⟨one_dvd 1, by omega⟩, by omega⟩

end IdealReducedDim

end PaperLib.Algebra
