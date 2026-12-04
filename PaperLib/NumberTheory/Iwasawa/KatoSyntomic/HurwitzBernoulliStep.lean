module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Periodic Bernoulli Functions, Raabe Multiplication, and Kato's Smoothed Siegel Distributions

This module develops periodic Bernoulli polynomial evaluations on finite cyclic torsion groups
`ZMod N`, the algebraic Raabe multiplication identity in `ℚ[X]` and `ℚ`, projective distribution
compatibility along level transitions `ZMod (N * p) →+* ZMod N`, and Kazuya Kato's `c`-smoothed
weight-1 and weight-2 Siegel Bernoulli functions together with their exact denominator-clearing
integrality, `(c, d)`-commutation symmetry, concrete multi-level evaluations, and coprimality
sharpness counterexamples, following K. Kato (2004), *Astérisque* **295**, §§1.3–1.10, and
L. C. Washington (1997), *Introduction to Cyclotomic Fields*, Chapter 4:

* canonical unit-interval fractional representatives `zmodFracRep N a = (a.val : ℚ) / N ∈ [0, 1)`,
  periodic Bernoulli evaluations `bernoulliMod k a = B_k(⟨a / N⟩)`, level-normalized Washington
  Bernoulli distributions `bernoulliDist k a = N^(k - 1) * B_k(⟨a / N⟩)`, closed forms in degrees
  `k = 0, 1, 2, 3`, and reflection behavior at `a ≠ 0` versus the `a = 0` cusp boundary,
* an elementary shift-and-derivative proof in `ℚ[X]` of Raabe's multiplication theorem
  `m^(k - 1) * ∑_{j < m} B_k(x + j / m) = B_k(m * x)` (`1 ≤ k`, `0 < m`), together with unified
  degree-`0`-compatible polynomial and evaluation forms and specializations in degrees `1, 2, 3`,
* explicit coset fiber lifts `fiberLift N p a j` parameterizing the kernel cosets of the canonical
  reduction `levelProj N p : ZMod (N * p) →+* ZMod N`, establishing projective distribution
  invariance `IsDistributionStep N p (bernoulliDist k) (bernoulliDist k)` for all `k ≥ 1`,
* Kato's `c`-smoothed Bernoulli functions `katoBernoulli k c a`, `katoBernoulli1 c a`, and
  `katoSiegelBernoulli2 c a`, the `(24 : ℤ) ∣ c^2 - 1` congruence when `Nat.Coprime c 6`, exact
  Euclidean carry expansions via `euclidQuot c a = (c * a.val) / N`, explicit integer lifts
  `katoBernoulli1Int`, `katoSiegelQValInt` (clearing `(N / 2) * katoSiegelBernoulli2 c a` over `ℤ`
  uniformly for both odd and even `N`), and `katoSiegelBernoulli2Int`, `(c, d)`-commutation
  symmetry, and fiber-sum distribution invariance when `Nat.Coprime c p`,
* concrete multi-level evaluations and `IsDistributionStep` producers at `(N, p, c) = (5, 3, 7)`
  and `(N, p, c) = (7, 5, 11)`, paired with sharpness counterexamples at `c = 2`, `c = 3`
  (`¬ Nat.Coprime c 6`) and `c = N = 5` (`¬ Nat.Coprime c N`).

## Main declarations

* `zmodFracRep`, `bernoulliMod`, `bernoulliDist`, `bernoulli_eval_zero_deg`,
  `bernoulli_eval_one_deg`, `bernoulli_eval_two_deg`, `bernoulli_eval_three_deg`: canonical
  `[0, 1)` fractional representatives, periodic Bernoulli evaluations, level-scaled Bernoulli
  distributions, and low-degree closed forms.
* `raabe_bernoulli_poly`, `raabe_bernoulli_eval_mul`, `raabe_bernoulli_eval`,
  `raabe_bernoulli_one`, `raabe_bernoulli_two`, `raabe_bernoulli_three`: polynomial and rational
  Raabe multiplication identities and degrees `1, 2, 3` specializations.
* `levelProj`, `levelFiber`, `fiberLift`, `IsDistributionStep`,
  `isDistributionStep_bernoulliDist`: projective level reduction, explicit fiber lifts, and
  tower distribution compatibility along `ZMod (N * p) →+* ZMod N`.
* `katoBernoulli`, `katoBernoulli1`, `katoSiegelBernoulli2`, `katoSiegelDist2`, `euclidQuot`,
  `katoBernoulli1Int`, `katoSiegelQValInt`, `katoSiegelBernoulli2Int`: Kato's `c`-smoothed
  Bernoulli functions and their canonical integral lifts.
* `twenty_four_dvd_sq_sub_one`, `twelve_dvd_sq_sub_one`,
  `half_level_mul_katoSiegelBernoulli2_eq_intCast`, `level_mul_katoSiegelBernoulli2_eq_intCast`,
  `katoSiegelBernoulli2_comm`, `isDistributionStep_katoSiegelQValInt`: exact denominator clearing,
  `(c, d)`-commutation symmetry, and integral projective fiber-sum invariance.
-/

@[expose] public section

namespace NumberTheory.Iwasawa.KatoSyntomic.HurwitzBernoulliStep

open Finset
open scoped Polynomial

/-! ### 1. Fractional representatives and periodic Bernoulli evaluations on `ZMod N` -/

/-- Canonical fractional representative `⟨a / N⟩ = (a.val : ℚ) / N` of `a : ZMod N` (lying in
`[0, 1)` whenever `[NeZero N]`). -/
def zmodFracRep (N : ℕ) (a : ZMod N) : ℚ := (a.val : ℚ) / (N : ℚ)

/-- Periodic weight-`k` Bernoulli evaluation `B_k(⟨a / N⟩)` on `a : ZMod N`. -/
noncomputable def bernoulliMod (k : ℕ) {N : ℕ} (a : ZMod N) : ℚ :=
  (Polynomial.bernoulli k).eval (zmodFracRep N a)

/-- Washington's level-scaled weight-`k` Bernoulli distribution `N ^ (k - 1) * B_k(⟨a / N⟩)`. -/
noncomputable def bernoulliDist (k : ℕ) {N : ℕ} (a : ZMod N) : ℚ :=
  (N : ℚ) ^ (k - 1) * bernoulliMod k a

/-- Definitional expansion of `zmodFracRep`. -/
theorem zmodFracRep_def (N : ℕ) (a : ZMod N) :
    zmodFracRep N a = (a.val : ℚ) / (N : ℚ) := rfl

/-- Definitional expansion of `bernoulliMod`. -/
theorem bernoulliMod_def (k : ℕ) {N : ℕ} (a : ZMod N) :
    bernoulliMod k a = (Polynomial.bernoulli k).eval (zmodFracRep N a) := rfl

/-- Definitional expansion of `bernoulliDist`. -/
theorem bernoulliDist_def (k : ℕ) {N : ℕ} (a : ZMod N) :
    bernoulliDist k a = (N : ℚ) ^ (k - 1) * bernoulliMod k a := rfl

/-- The canonical fractional representative of `0 : ZMod N` vanishes. -/
@[scoped simp]
theorem zmodFracRep_zero (N : ℕ) : zmodFracRep N (0 : ZMod N) = 0 := by
  simp [zmodFracRep]

/-- Evaluating `bernoulliMod k` at `0 : ZMod N` recovers the `k`-th Bernoulli number `B_k`. -/
@[scoped simp]
theorem bernoulliMod_zero_arg (k : ℕ) {N : ℕ} :
    bernoulliMod k (0 : ZMod N) = bernoulli k := by
  rw [bernoulliMod, zmodFracRep_zero, Polynomial.bernoulli_eval_zero]

/-- Every canonical fractional representative `zmodFracRep N a` is nonnegative. -/
theorem zmodFracRep_nonneg (N : ℕ) (a : ZMod N) : 0 ≤ zmodFracRep N a := by
  rw [zmodFracRep]
  positivity

/-- Every canonical fractional representative `zmodFracRep N a` is strictly less than `1`. -/
theorem zmodFracRep_lt_one (N : ℕ) [NeZero N] (a : ZMod N) : zmodFracRep N a < 1 := by
  have hN : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [zmodFracRep]
  exact (div_lt_one hN).mpr (Nat.cast_lt.mpr (ZMod.val_lt a))

/-- Every canonical fractional representative lies in `[0, 1)`. -/
theorem zmodFracRep_mem_Ico (N : ℕ) [NeZero N] (a : ZMod N) :
    zmodFracRep N a ∈ Set.Ico (0 : ℚ) 1 :=
  ⟨zmodFracRep_nonneg N a, zmodFracRep_lt_one N a⟩

/-- `zmodFracRep N a` vanishes if and only if `a = 0` in `ZMod N`. -/
theorem zmodFracRep_eq_zero_iff (N : ℕ) [NeZero N] (a : ZMod N) :
    zmodFracRep N a = 0 ↔ a = 0 := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [zmodFracRep, div_eq_zero_iff]
  constructor
  · rintro (hval | hfalse)
    · exact (ZMod.val_eq_zero a).mp (Nat.cast_eq_zero.mp hval)
    · exact False.elim (hN hfalse)
  · rintro rfl
    exact Or.inl (by simp)

/-- The fractional representative map `zmodFracRep N : ZMod N → ℚ` is injective. -/
theorem zmodFracRep_injective (N : ℕ) [NeZero N] :
    Function.Injective (zmodFracRep N) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  intro a b hab
  rw [zmodFracRep, zmodFracRep, div_eq_div_iff hN hN] at hab
  exact ZMod.val_injective N (Nat.cast_injective (mul_right_cancel₀ hN hab))

/-- For any nonzero `a ≠ 0` in `ZMod N`, `zmodFracRep N (-a) = 1 - zmodFracRep N a`. -/
theorem zmodFracRep_neg_of_ne_zero {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    zmodFracRep N (-a) = 1 - zmodFracRep N a := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hle : a.val ≤ N := Nat.le_of_lt (ZMod.val_lt a)
  have hneg : (-a).val = N - a.val := by simp [ZMod.neg_val, ha]
  rw [zmodFracRep, hneg, Nat.cast_sub hle, sub_div, div_self hN, zmodFracRep]

/-- For any nonzero `a ≠ 0` in `ZMod N`, `zmodFracRep N a + zmodFracRep N (-a) = 1`. -/
theorem zmodFracRep_add_neg_of_ne_zero {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    zmodFracRep N a + zmodFracRep N (-a) = 1 := by
  rw [zmodFracRep_neg_of_ne_zero ha]
  ring

/-- Degree-`0` closed form of the Bernoulli polynomial evaluation: `B_0(x) = 1`. -/
theorem bernoulli_eval_zero_deg (x : ℚ) :
    (Polynomial.bernoulli 0).eval x = 1 := by
  simp [Polynomial.bernoulli_zero]

/-- Degree-`1` closed form of the Bernoulli polynomial evaluation: `B_1(x) = x - 1 / 2`. -/
theorem bernoulli_eval_one_deg (x : ℚ) :
    (Polynomial.bernoulli 1).eval x = x - 1 / 2 := by
  rw [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Degree-`2` closed form: `B_2(x) = x ^ 2 - x + 1 / 6`. -/
theorem bernoulli_eval_two_deg (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  rw [Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.eval_add,
    Polynomial.eval_monomial, zero_add]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 0 ≠ 1), bernoulli'_zero, bernoulli_one,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
  norm_num
  ring

/-- Degree-`3` closed form: `B_3(x) = x ^ 3 - (3 / 2) * x ^ 2 + (1 / 2) * x`. -/
theorem bernoulli_eval_three_deg (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  rw [Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.eval_add,
    Polynomial.eval_monomial, zero_add]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 0 ≠ 1), bernoulli'_zero, bernoulli_one,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), bernoulli'_three]
  norm_num
  ring

/-- Closed form of `bernoulliMod 0` on `ZMod N`: `B_0(⟨a / N⟩) = 1`. -/
@[scoped simp]
theorem bernoulliMod_zero {N : ℕ} (a : ZMod N) : bernoulliMod 0 a = 1 :=
  bernoulli_eval_zero_deg (zmodFracRep N a)

/-- Closed form of `bernoulliMod 1` on `ZMod N`: `B_1(⟨a / N⟩) = ⟨a / N⟩ - 1 / 2`. -/
theorem bernoulliMod_one {N : ℕ} (a : ZMod N) :
    bernoulliMod 1 a = zmodFracRep N a - 1 / 2 :=
  bernoulli_eval_one_deg (zmodFracRep N a)

/-- Closed form of `bernoulliMod 2`: `B_2(⟨a / N⟩) = ⟨a / N⟩ ^ 2 - ⟨a / N⟩ + 1 / 6`. -/
theorem bernoulliMod_two {N : ℕ} (a : ZMod N) :
    bernoulliMod 2 a = (zmodFracRep N a) ^ 2 - zmodFracRep N a + 1 / 6 :=
  bernoulli_eval_two_deg (zmodFracRep N a)

/-- Closed form of `bernoulliMod 3`:
`B_3(⟨a / N⟩) = ⟨a / N⟩ ^ 3 - (3 / 2) * ⟨a / N⟩ ^ 2 + (1 / 2) * ⟨a / N⟩`. -/
theorem bernoulliMod_three {N : ℕ} (a : ZMod N) :
    bernoulliMod 3 a =
      (zmodFracRep N a) ^ 3 - 3 / 2 * (zmodFracRep N a) ^ 2 + 1 / 2 * zmodFracRep N a :=
  bernoulli_eval_three_deg (zmodFracRep N a)

/-- Reflection symmetry away from `0`: `bernoulliMod k (-a) = (-1) ^ k * bernoulliMod k a`. -/
theorem bernoulliMod_neg_of_ne_zero (k : ℕ) {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    bernoulliMod k (-a) = (-1 : ℚ) ^ k * bernoulliMod k a := by
  rw [bernoulliMod, zmodFracRep_neg_of_ne_zero ha, Polynomial.bernoulli_eval_one_sub, bernoulliMod]

/-- Boundary value at `a = 0`: `bernoulliMod k (-(0 : ZMod N)) = bernoulli k`. -/
theorem bernoulliMod_neg_zero (k : ℕ) {N : ℕ} :
    bernoulliMod k (-(0 : ZMod N)) = bernoulli k := by
  rw [neg_zero, bernoulliMod_zero_arg]

/-- Global even reflection symmetry on `ZMod N`: `bernoulliMod k (-a) = bernoulliMod k a`. -/
theorem bernoulliMod_neg_of_even {k : ℕ} (hk : Even k) {N : ℕ} [NeZero N] (a : ZMod N) :
    bernoulliMod k (-a) = bernoulliMod k a := by
  by_cases ha : a = 0
  · rw [ha, neg_zero]
  · rw [bernoulliMod_neg_of_ne_zero k ha, hk.neg_one_pow, one_mul]

/-- Odd reflection symmetry of `bernoulliMod 1` for nonzero classes `a ≠ 0`. -/
theorem bernoulliMod_one_neg_of_ne_zero {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    bernoulliMod 1 (-a) = -bernoulliMod 1 a := by
  simpa using bernoulliMod_neg_of_ne_zero 1 ha

/-- At `a = 0`, weight-`1` odd reflection fails since `B_1(0) = -1 / 2 ≠ 1 / 2 = -B_1(0)`. -/
theorem bernoulliMod_one_zero_ne_neg (N : ℕ) :
    bernoulliMod 1 (-(0 : ZMod N)) ≠ -bernoulliMod 1 (0 : ZMod N) := by
  rw [neg_zero, bernoulliMod_zero_arg, bernoulli_one]
  norm_num

/-- For odd weights `k > 1`, `B_k = 0` makes `bernoulliMod k` globally odd on `ZMod N`. -/
theorem bernoulliMod_neg_of_odd_gt_one {k : ℕ} (hk_odd : Odd k) (hk_gt : 1 < k)
    {N : ℕ} [NeZero N] (a : ZMod N) :
    bernoulliMod k (-a) = -bernoulliMod k a := by
  by_cases ha : a = 0
  · rw [ha, neg_zero, bernoulliMod_zero_arg, bernoulli_eq_zero_of_odd hk_odd hk_gt, neg_zero]
  · rw [bernoulliMod_neg_of_ne_zero k ha, hk_odd.neg_one_pow, neg_one_mul]

/-! ### 2. Exact Raabe multiplication theorem in `ℚ[X]` and `ℚ` -/

/-- Any polynomial `P ∈ ℚ[X]` invariant under translation by `c ≠ 0` is constant. -/
theorem eq_C_of_eval_add_eq (P : ℚ[X]) {c : ℚ} (hc : c ≠ 0)
    (hshift : ∀ x : ℚ, P.eval (x + c) = P.eval x) :
    P = Polynomial.C (P.eval 0) := by
  set Q : ℚ[X] := P - Polynomial.C (P.eval 0)
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  by_contra hQ_ne
  have hroot : ∀ n : ℕ, Q.eval ((n : ℚ) * c) = 0 := by
    intro n
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      have hstep : ((n + 1 : ℕ) : ℚ) * c = (n : ℚ) * c + c := by
        push_cast
        ring
      rw [hstep]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_C] at ih ⊢
      rw [hshift ((n : ℚ) * c)]
      exact ih
  let S : Finset ℚ :=
    (Finset.range (Q.roots.toFinset.card + 1)).image (fun n : ℕ ↦ (n : ℚ) * c)
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℚ) * c) := fun a b hab ↦
    Nat.cast_injective (mul_right_cancel₀ hc hab)
  have hcard : S.card = Q.roots.toFinset.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : S ⊆ Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (hroot n))
  have hle : S.card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
  omega

/-- Polynomial Raabe multiplication theorem in `ℚ[X]` for all `k ∈ ℕ` and `m > 0`:
`m ^ k • ∑_{j < m} B_k(X + j / m) = m • B_k(m * X)`. -/
theorem raabe_bernoulli_poly (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (m : ℚ) ^ k • ∑ j ∈ Finset.range m,
        (Polynomial.bernoulli k).comp (Polynomial.X + Polynomial.C ((j : ℚ) / (m : ℚ))) =
      (m : ℚ) • (Polynomial.bernoulli k).comp (Polynomial.C (m : ℚ) * Polynomial.X) := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set Pnext : ℚ[X] :=
    Polynomial.C ((m : ℚ) ^ (k + 1)) * ∑ j ∈ Finset.range m,
        (Polynomial.bernoulli (k + 1)).comp (Polynomial.X + Polynomial.C ((j : ℚ) / (m : ℚ))) -
      Polynomial.C (m : ℚ) *
        (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (m : ℚ) * Polynomial.X)
  have hshift : ∀ x : ℚ, Pnext.eval (x + 1 / (m : ℚ)) = Pnext.eval x := by
    intro x
    simp only [Pnext, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    have htele :
        (∑ j ∈ Finset.range m,
            (Polynomial.bernoulli (k + 1)).eval (x + 1 / (m : ℚ) + (j : ℚ) / (m : ℚ))) -
          (∑ j ∈ Finset.range m,
            (Polynomial.bernoulli (k + 1)).eval (x + (j : ℚ) / (m : ℚ))) =
          ((k + 1 : ℕ) : ℚ) * x ^ k := by
      have hcongr :
          (∑ j ∈ Finset.range m,
              (Polynomial.bernoulli (k + 1)).eval (x + 1 / (m : ℚ) + (j : ℚ) / (m : ℚ))) =
            ∑ j ∈ Finset.range m,
              (Polynomial.bernoulli (k + 1)).eval (x + ((j + 1 : ℕ) : ℚ) / (m : ℚ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        push_cast
        ring
      rw [hcongr, ← Finset.sum_sub_distrib]
      rw [Finset.sum_range_sub
        (fun j : ℕ ↦ (Polynomial.bernoulli (k + 1)).eval (x + (j : ℚ) / (m : ℚ))) m]
      have h1 : (Polynomial.bernoulli (k + 1)).eval (x + (m : ℚ) / (m : ℚ)) =
          (Polynomial.bernoulli (k + 1)).eval x + ((k + 1 : ℕ) : ℚ) * x ^ k := by
        rw [div_self hmQ, add_comm x 1]
        simpa using Polynomial.bernoulli_eval_one_add (k + 1) x
      rw [h1]
      simp
    have hsum_eq := sub_eq_iff_eq_add'.mp htele
    have hm_add : (m : ℚ) * (x + 1 / (m : ℚ)) = 1 + (m : ℚ) * x := by
      field_simp [hmQ]
      ring
    have h2 : (Polynomial.bernoulli (k + 1)).eval ((m : ℚ) * (x + 1 / (m : ℚ))) =
        (Polynomial.bernoulli (k + 1)).eval ((m : ℚ) * x) +
          ((k + 1 : ℕ) : ℚ) * ((m : ℚ) * x) ^ k := by
      rw [hm_add]
      simpa using Polynomial.bernoulli_eval_one_add (k + 1) ((m : ℚ) * x)
    rw [hsum_eq, h2]
    ring
  have hconst : Pnext = Polynomial.C (Pnext.eval 0) :=
    eq_C_of_eval_add_eq Pnext (one_div_ne_zero hmQ) hshift
  have hderiv0 : Polynomial.derivative Pnext = 0 := by
    rw [hconst, Polynomial.derivative_C]
  have hcomp_deriv : ∀ g : ℚ[X],
      ((Polynomial.bernoulli (k + 1)).comp g).derivative =
        Polynomial.C ((k : ℚ) + 1) * (Polynomial.bernoulli k).comp g * g.derivative := by
    intro g
    rw [Polynomial.derivative_comp, Polynomial.derivative_bernoulli_add_one, Polynomial.mul_comp,
      Polynomial.add_comp, Polynomial.natCast_comp, Polynomial.one_comp,
      ← Polynomial.C_eq_natCast, ← Polynomial.C_1, ← Polynomial.C_add]
    ring
  have hderiv_calc :
      Polynomial.derivative Pnext =
        Polynomial.C (m : ℚ) * Polynomial.C ((k : ℚ) + 1) *
          (Polynomial.C ((m : ℚ) ^ k) * ∑ j ∈ Finset.range m,
              (Polynomial.bernoulli k).comp (Polynomial.X + Polynomial.C ((j : ℚ) / (m : ℚ))) -
            Polynomial.C (m : ℚ) *
              (Polynomial.bernoulli k).comp (Polynomial.C (m : ℚ) * Polynomial.X)) := by
    simp only [Pnext, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_sum, hcomp_deriv,
      Polynomial.derivative_add, Polynomial.derivative_X, add_zero, mul_one]
    rw [pow_succ, Polynomial.C_mul, ← Finset.mul_sum]
    ring
  have hmk_ne : Polynomial.C (m : ℚ) * Polynomial.C ((k : ℚ) + 1) ≠ 0 := by
    rw [← Polynomial.C_mul, Ne, Polynomial.C_eq_zero]
    exact mul_ne_zero hmQ (by positivity)
  rw [hderiv_calc] at hderiv0
  have hsub0 := (mul_eq_zero.mp hderiv0).resolve_left hmk_ne
  have hsmul : ∀ (c : ℚ) (p : ℚ[X]), c • p = Polynomial.C c * p := fun c p ↦ by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq]
  rw [hsmul, hsmul]
  exact sub_eq_zero.mp hsub0

/-- Unified evaluation form of Raabe's multiplication theorem valid for all `k ∈ ℕ` and `m > 0`:
`m ^ k * ∑_{j < m} B_k(x + j / m) = m * B_k(m * x)`. -/
theorem raabe_bernoulli_eval_mul (k : ℕ) {m : ℕ} (hm : 0 < m) (x : ℚ) :
    (m : ℚ) ^ k * ∑ j ∈ Finset.range m, (Polynomial.bernoulli k).eval (x + (j : ℚ) / (m : ℚ)) =
      (m : ℚ) * (Polynomial.bernoulli k).eval ((m : ℚ) * x) := by
  have hp := congr_arg (Polynomial.eval x) (raabe_bernoulli_poly k hm)
  simpa [Polynomial.eval_smul, Polynomial.eval_finsetSum, Polynomial.eval_comp, smul_eq_mul]
    using hp

/-- Exact Raabe multiplication theorem for `k ≥ 1` and `m > 0`:
`m ^ (k - 1) * ∑_{j < m} B_k(x + j / m) = B_k(m * x)`. -/
theorem raabe_bernoulli_eval {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m) (x : ℚ) :
    (m : ℚ) ^ (k - 1) *
        ∑ j ∈ Finset.range m, (Polynomial.bernoulli k).eval (x + (j : ℚ) / (m : ℚ)) =
      (Polynomial.bernoulli k).eval ((m : ℚ) * x) := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  apply mul_left_cancel₀ hmQ
  have hpow : (m : ℚ) * (m : ℚ) ^ (k - 1) = (m : ℚ) ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ, mul_comm]
  rw [← mul_assoc, hpow]
  exact raabe_bernoulli_eval_mul k hm x

/-- Successor-indexed Raabe multiplication theorem:
`m ^ k * ∑_{j < m} B_{k + 1}(x + j / m) = B_{k + 1}(m * x)`. -/
theorem raabe_bernoulli_eval_succ (k : ℕ) {m : ℕ} (hm : 0 < m) (x : ℚ) :
    (m : ℚ) ^ k *
        ∑ j ∈ Finset.range m, (Polynomial.bernoulli (k + 1)).eval (x + (j : ℚ) / (m : ℚ)) =
      (Polynomial.bernoulli (k + 1)).eval ((m : ℚ) * x) :=
  raabe_bernoulli_eval (Nat.le_add_left 1 k) hm x

/-- Weight-`1` Raabe multiplication theorem: `∑_{j < m} B_1(x + j / m) = B_1(m * x)`. -/
theorem raabe_bernoulli_one {m : ℕ} (hm : 0 < m) (x : ℚ) :
    (∑ j ∈ Finset.range m, (Polynomial.bernoulli 1).eval (x + (j : ℚ) / (m : ℚ))) =
      (Polynomial.bernoulli 1).eval ((m : ℚ) * x) := by
  simpa using raabe_bernoulli_eval_succ 0 hm x

/-- Weight-`2` Raabe multiplication theorem: `m * ∑_{j < m} B_2(x + j / m) = B_2(m * x)`. -/
theorem raabe_bernoulli_two {m : ℕ} (hm : 0 < m) (x : ℚ) :
    (m : ℚ) * ∑ j ∈ Finset.range m, (Polynomial.bernoulli 2).eval (x + (j : ℚ) / (m : ℚ)) =
      (Polynomial.bernoulli 2).eval ((m : ℚ) * x) := by
  simpa using raabe_bernoulli_eval_succ 1 hm x

/-- Weight-`3` Raabe multiplication theorem: `m ^ 2 * ∑_{j < m} B_3(x + j / m) = B_3(m * x)`. -/
theorem raabe_bernoulli_three {m : ℕ} (hm : 0 < m) (x : ℚ) :
    (m : ℚ) ^ 2 * ∑ j ∈ Finset.range m, (Polynomial.bernoulli 3).eval (x + (j : ℚ) / (m : ℚ)) =
      (Polynomial.bernoulli 3).eval ((m : ℚ) * x) := by
  simpa using raabe_bernoulli_eval_succ 2 hm x

/-- Evaluating Raabe's multiplication formula at `x = 0` gives
`m ^ (k - 1) * ∑_{j < m} B_k(j / m) = B_k` for `k ≥ 1` and `m > 0`. -/
theorem sum_bernoulli_div_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m) :
    (m : ℚ) ^ (k - 1) *
        ∑ j ∈ Finset.range m, (Polynomial.bernoulli k).eval ((j : ℚ) / (m : ℚ)) =
      bernoulli k := by
  have h := raabe_bernoulli_eval hk hm 0
  simpa [Polynomial.bernoulli_eval_zero] using h

/-! ### 3. Projective fiber geometry and distribution compatibility on `ZMod (N * p) → ZMod N` -/

/-- Canonical surjective ring homomorphism `ZMod (N * p) →+* ZMod N` reducing modulo `N`. -/
def levelProj (N p : ℕ) : ZMod (N * p) →+* ZMod N := ZMod.castHom (dvd_mul_right N p) (ZMod N)

/-- Finite fiber `{b : ZMod (N * p) | levelProj N p b = a}` above `a : ZMod N`. -/
def levelFiber (N p : ℕ) [NeZero N] [NeZero p] (a : ZMod N) : Finset (ZMod (N * p)) :=
  Finset.univ.filter (fun b : ZMod (N * p) ↦ levelProj N p b = a)

/-- Explicit coset lift `((a.val + N * j : ℕ) : ZMod (N * p))` in the fiber above `a : ZMod N`. -/
def fiberLift (N p : ℕ) (a : ZMod N) (j : ℕ) : ZMod (N * p) :=
  ((a.val + N * j : ℕ) : ZMod (N * p))

/-- Projective distribution compatibility step from level `N * p` to level `N` valued in `M`. -/
def IsDistributionStep (N p : ℕ) [NeZero N] [NeZero p] {M : Type*} [AddCommMonoid M]
    (fNp : ZMod (N * p) → M) (fN : ZMod N → M) : Prop :=
  ∀ a : ZMod N, (∑ b ∈ levelFiber N p a, fNp b) = fN a

/-- Membership characterization for `levelFiber N p a`. -/
@[scoped simp]
theorem mem_levelFiber_iff (N p : ℕ) [NeZero N] [NeZero p] (a : ZMod N) (b : ZMod (N * p)) :
    b ∈ levelFiber N p a ↔ levelProj N p b = a := by simp [levelFiber]

/-- `levelProj N p` acts on natural casts by casting directly to `ZMod N`. -/
@[scoped simp]
theorem levelProj_natCast (N p n : ℕ) : levelProj N p (n : ZMod (N * p)) = (n : ZMod N) :=
  map_natCast (levelProj N p) n

/-- Every coset lift `fiberLift N p a j` projects to `a` under `levelProj N p`. -/
@[scoped simp]
theorem levelProj_fiberLift (N p : ℕ) [NeZero N] (a : ZMod N) (j : ℕ) :
    levelProj N p (fiberLift N p a j) = a := by
  rw [fiberLift, levelProj_natCast, Nat.cast_add, ZMod.natCast_zmod_val,
    (ZMod.natCast_eq_zero_iff (N * j) N).mpr ⟨j, rfl⟩, add_zero]

/-- For `j < p`, `(fiberLift N p a j).val = a.val + N * j` with no modular wraparound. -/
theorem val_fiberLift_of_lt (N p : ℕ) [NeZero N] (a : ZMod N) {j : ℕ} (hj : j < p) :
    (fiberLift N p a j).val = a.val + N * j := by
  have ha : a.val < N := ZMod.val_lt a
  have hlt : a.val + N * j < N * p := by
    have hbound : N * j + N ≤ N * p := by
      calc
        N * j + N = N * (j + 1) := by ring
        _ ≤ N * p := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hj)
    omega
  rw [fiberLift, ZMod.val_natCast_of_lt hlt]

/-- For `j < p`, `zmodFracRep (N * p) (fiberLift N p a j) = zmodFracRep N a / p + j / p`. -/
theorem zmodFracRep_fiberLift_of_lt (N p : ℕ) [NeZero N] [NeZero p] (a : ZMod N)
    {j : ℕ} (hj : j < p) :
    zmodFracRep (N * p) (fiberLift N p a j) = zmodFracRep N a / (p : ℚ) + (j : ℚ) / (p : ℚ) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [zmodFracRep, val_fiberLift_of_lt N p a hj, zmodFracRep]
  push_cast
  field_simp [hN, hp]

/-- `fiberLift N p a` is injective on `{0, ..., p - 1}`. -/
theorem injOn_fiberLift_range (N p : ℕ) [NeZero N] (a : ZMod N) :
    Set.InjOn (fiberLift N p a) (Finset.range p : Set ℕ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hv := congr_arg ZMod.val hij
  rw [val_fiberLift_of_lt N p a hi, val_fiberLift_of_lt N p a hj] at hv
  exact Nat.eq_of_mul_eq_mul_left hN (by omega : N * i = N * j)

/-- `fiberLift N p a` maps `Finset.range p` onto `levelFiber N p a`. -/
theorem image_fiberLift_eq_levelFiber (N p : ℕ) [NeZero N] [NeZero p] (a : ZMod N) :
    (Finset.range p).image (fiberLift N p a) = levelFiber N p a := by
  ext b
  simp only [Finset.mem_image, Finset.mem_range, mem_levelFiber_iff]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact levelProj_fiberLift N p a j
  · intro hb
    have hproj_b : levelProj N p b = (b.val : ZMod N) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val b]
      rw [levelProj_natCast]
    rw [hproj_b] at hb
    have hmod : b.val % N = a.val := by
      have hv := congr_arg ZMod.val hb
      rwa [ZMod.val_natCast] at hv
    refine ⟨b.val / N, Nat.div_lt_of_lt_mul (ZMod.val_lt b), ?_⟩
    rw [fiberLift, ← hmod, Nat.mod_add_div]
    exact ZMod.natCast_zmod_val b

/-- Every reduction fiber `levelFiber N p a` has exact cardinality `p`. -/
theorem card_levelFiber (N p : ℕ) [NeZero N] [NeZero p] (a : ZMod N) :
    (levelFiber N p a).card = p := by
  rw [← image_fiberLift_eq_levelFiber N p a,
    Finset.card_image_of_injOn (injOn_fiberLift_range N p a), Finset.card_range]

/-- Reindexing any finite sum over `levelFiber N p a` along `fiberLift N p a` over `range p`. -/
theorem sum_levelFiber_eq_sum_range (N p : ℕ) [NeZero N] [NeZero p] {M : Type*} [AddCommMonoid M]
    (a : ZMod N) (f : ZMod (N * p) → M) :
    (∑ b ∈ levelFiber N p a, f b) = ∑ j ∈ Finset.range p, f (fiberLift N p a j) := by
  rw [← image_fiberLift_eq_levelFiber N p a, Finset.sum_image (injOn_fiberLift_range N p a)]

/-- Projective fiber-sum compatibility of `bernoulliMod k` along `ZMod (N * p) → ZMod N` (`k ≥ 1`):
`p ^ (k - 1) * ∑_{b ∈ levelFiber N p a} bernoulliMod k b = bernoulliMod k a`. -/
theorem sum_levelFiber_bernoulliMod {k : ℕ} (hk : 1 ≤ k) (N p : ℕ) [NeZero N] [NeZero p]
    (a : ZMod N) :
    (p : ℚ) ^ (k - 1) * (∑ b ∈ levelFiber N p a, bernoulliMod k b) = bernoulliMod k a := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [sum_levelFiber_eq_sum_range]
  have hcongr :
      (∑ j ∈ Finset.range p, bernoulliMod k (fiberLift N p a j)) =
        ∑ j ∈ Finset.range p,
          (Polynomial.bernoulli k).eval (zmodFracRep N a / (p : ℚ) + (j : ℚ) / (p : ℚ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [bernoulliMod, zmodFracRep_fiberLift_of_lt N p a (Finset.mem_range.mp hj)]
  rw [hcongr, raabe_bernoulli_eval hk hp_pos (zmodFracRep N a / (p : ℚ)),
    mul_div_cancel₀ _ hp_ne, ← bernoulliMod]

/-- Exact projective distribution invariance of `bernoulliDist k` (`k ≥ 1`). -/
theorem sum_levelFiber_bernoulliDist {k : ℕ} (hk : 1 ≤ k) (N p : ℕ) [NeZero N] [NeZero p]
    (a : ZMod N) :
    (∑ b ∈ levelFiber N p a, bernoulliDist k b) = bernoulliDist k a := by
  simp only [bernoulliDist]
  rw [← Finset.mul_sum, Nat.cast_mul, mul_pow, mul_assoc, sum_levelFiber_bernoulliMod hk N p a]

/-- `bernoulliDist k` (`k ≥ 1`) satisfies `IsDistributionStep N p` for every nonzero `N` and `p`. -/
theorem isDistributionStep_bernoulliDist {k : ℕ} (hk : 1 ≤ k) (N p : ℕ) [NeZero N] [NeZero p] :
    IsDistributionStep N p (bernoulliDist k) (bernoulliDist k) :=
  sum_levelFiber_bernoulliDist hk N p

/-- Summing `bernoulliMod k` (`k ≥ 1`) over `ZMod N` yields `N ^ (1 - k) * B_k` in clearing form
`N ^ (k - 1) * ∑_{a : ZMod N} bernoulliMod k a = bernoulli k`. -/
theorem sum_univ_bernoulliMod {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] :
    (N : ℚ) ^ (k - 1) * (∑ a : ZMod N, bernoulliMod k a) = bernoulli k := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hinj : Set.InjOn (fun j : ℕ ↦ (j : ZMod N)) (Finset.range N : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hv := congr_arg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
  have himg : (Finset.range N).image (fun j : ℕ ↦ (j : ZMod N)) = Finset.univ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    exact ⟨a.val, ZMod.val_lt a, ZMod.natCast_zmod_val a⟩
  rw [← himg, Finset.sum_image hinj]
  have hcongr :
      (∑ j ∈ Finset.range N, bernoulliMod k (j : ZMod N)) =
        ∑ j ∈ Finset.range N, (Polynomial.bernoulli k).eval ((j : ℚ) / (N : ℚ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [bernoulliMod, zmodFracRep, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
  rw [hcongr]
  exact sum_bernoulli_div_eq hk hN_pos

/-- Pointwise addition of compatible projective distribution steps. -/
theorem IsDistributionStep.add {N p : ℕ} [NeZero N] [NeZero p] {M : Type*} [AddCommMonoid M]
    {fNp gNp : ZMod (N * p) → M} {fN gN : ZMod N → M}
    (hf : IsDistributionStep N p fNp fN) (hg : IsDistributionStep N p gNp gN) :
    IsDistributionStep N p (fun b ↦ fNp b + gNp b) (fun a ↦ fN a + gN a) := fun a ↦ by
  rw [Finset.sum_add_distrib, hf a, hg a]

/-- Cartesian product of compatible projective distribution steps into `M₁ × M₂`. -/
theorem IsDistributionStep.prod {N p : ℕ} [NeZero N] [NeZero p]
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    {fNp : ZMod (N * p) → M₁} {fN : ZMod N → M₁}
    {gNp : ZMod (N * p) → M₂} {gN : ZMod N → M₂}
    (hf : IsDistributionStep N p fNp fN) (hg : IsDistributionStep N p gNp gN) :
    IsDistributionStep N p (fun b ↦ (fNp b, gNp b)) (fun a ↦ (fN a, gN a)) := fun a ↦ by
  ext
  · rw [Prod.fst_sum, hf a]
  · rw [Prod.snd_sum, hg a]

/-! ### 4. Kato's `c`-smoothed Bernoulli functions and exact denominator clearing -/

/-- General weight-`k` Kato `c`-smoothed periodic Bernoulli function on `ZMod N`. -/
noncomputable def katoBernoulli (k c : ℕ) {N : ℕ} (a : ZMod N) : ℚ :=
  (c : ℚ) ^ k * bernoulliMod k a - bernoulliMod k ((c : ZMod N) * a)

/-- Weight-`1` Kato `c`-smoothed periodic Bernoulli function on `ZMod N`. -/
noncomputable def katoBernoulli1 (c : ℕ) {N : ℕ} (a : ZMod N) : ℚ :=
  (c : ℚ) * bernoulliMod 1 a - bernoulliMod 1 ((c : ZMod N) * a)

/-- Kato's weight-`2` `c`-smoothed Siegel Bernoulli function on `ZMod N`. -/
noncomputable def katoSiegelBernoulli2 (c : ℕ) {N : ℕ} (a : ZMod N) : ℚ :=
  (c : ℚ) ^ 2 * bernoulliMod 2 a - bernoulliMod 2 ((c : ZMod N) * a)

/-- Level-scaled rational Kato–Siegel distribution `N * katoSiegelBernoulli2 c a` on `ZMod N`. -/
noncomputable def katoSiegelDist2 (c : ℕ) {N : ℕ} (a : ZMod N) : ℚ :=
  (N : ℚ) * katoSiegelBernoulli2 c a

/-- Euclidean carry quotient `⌊c * ⟨a / N⟩⌋ = (c * a.val) / N`. -/
def euclidQuot (c : ℕ) {N : ℕ} (a : ZMod N) : ℕ := (c * a.val) / N

/-- Explicit integer lift of `katoBernoulli1 c a` when `Nat.Coprime c 6`. -/
def katoBernoulli1Int (c : ℕ) {N : ℕ} (a : ZMod N) : ℤ :=
  (euclidQuot c a : ℤ) - ((c : ℤ) - 1) / 2

/-- Explicit integer lift of the Siegel `q`-valuation `(N / 2) * katoSiegelBernoulli2 c a`
when `Nat.Coprime c 6` (valid uniformly for both odd and even `N`). -/
def katoSiegelQValInt (c : ℕ) {N : ℕ} (a : ZMod N) : ℤ :=
  (c : ℤ) * ((2 * (euclidQuot c a : ℤ) + 1 - (c : ℤ)) / 2) * (a.val : ℤ) +
    (N : ℤ) * (((c : ℤ) ^ 2 - 1) / 12 -
      ((euclidQuot c a : ℤ) * ((euclidQuot c a : ℤ) + 1)) / 2)

/-- Explicit integer lift of `N * katoSiegelBernoulli2 c a` when `Nat.Coprime c 6`. -/
def katoSiegelBernoulli2Int (c : ℕ) {N : ℕ} (a : ZMod N) : ℤ :=
  2 * katoSiegelQValInt c a

/-- Definitional expansion of `katoBernoulli`. -/
theorem katoBernoulli_def (k c : ℕ) {N : ℕ} (a : ZMod N) :
    katoBernoulli k c a = (c : ℚ) ^ k * bernoulliMod k a - bernoulliMod k ((c : ZMod N) * a) := rfl

/-- `katoBernoulli1 c` coincides with `katoBernoulli 1 c`. -/
theorem katoBernoulli1_eq_katoBernoulli (c : ℕ) {N : ℕ} (a : ZMod N) :
    katoBernoulli1 c a = katoBernoulli 1 c a := by simp [katoBernoulli1, katoBernoulli]

/-- `katoSiegelBernoulli2 c` coincides with `katoBernoulli 2 c`. -/
theorem katoSiegelBernoulli2_eq_katoBernoulli (c : ℕ) {N : ℕ} (a : ZMod N) :
    katoSiegelBernoulli2 c a = katoBernoulli 2 c a := rfl

/-- Value of `katoSiegelBernoulli2 c` at `0`: `(c ^ 2 - 1) / 6`. -/
@[scoped simp]
theorem katoSiegelBernoulli2_zero_arg (c : ℕ) {N : ℕ} :
    katoSiegelBernoulli2 c (0 : ZMod N) = ((c : ℚ) ^ 2 - 1) / 6 := by
  rw [katoSiegelBernoulli2, mul_zero, bernoulliMod_two, zmodFracRep_zero]
  ring

/-- Value of `katoBernoulli1 c` at `0`: `-(c - 1) / 2`. -/
@[scoped simp]
theorem katoBernoulli1_zero_arg (c : ℕ) {N : ℕ} :
    katoBernoulli1 c (0 : ZMod N) = -((c : ℚ) - 1) / 2 := by
  rw [katoBernoulli1, mul_zero, bernoulliMod_one, zmodFracRep_zero]
  ring

private lemma cast_ediv_eq_div {a b : ℤ} (hb : (b : ℚ) ≠ 0) (h : b ∣ a) :
    ((a / b : ℤ) : ℚ) = (a : ℚ) / (b : ℚ) := by
  have hmulQ : ((a / b : ℤ) : ℚ) * (b : ℚ) = (a : ℚ) := by
    exact_mod_cast Int.ediv_mul_cancel h
  exact (eq_div_iff hb).mpr hmulQ

/-- Every natural number coprime to `6` has remainder `1` modulo `2`. -/
theorem mod_two_eq_one_of_coprime_six {c : ℕ} (hc : Nat.Coprime c 6) :
    c % 2 = 1 := by
  have h2 : Nat.Coprime c 2 := hc.coprime_dvd_right (by decide : 2 ∣ 6)
  rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
  · exfalso
    have h1' : 2 ∣ 1 := h2.symm.dvd_of_dvd_mul_left (by simpa using Nat.dvd_of_mod_eq_zero h0)
    omega
  · exact h1

/-- If `Nat.Coprime c 6`, then `(2 : ℤ) ∣ (c : ℤ) - 1`. -/
theorem two_dvd_sub_one_of_coprime_six {c : ℕ} (hc : Nat.Coprime c 6) :
    (2 : ℤ) ∣ (c : ℤ) - 1 := by
  have hm : c % 2 = 1 := mod_two_eq_one_of_coprime_six hc
  have hcr : (c : ℤ) = 2 * ((c / 2 : ℕ) : ℤ) + ((c % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod c 2).symm
  refine ⟨((c / 2 : ℕ) : ℤ), ?_⟩
  rw [hcr, hm]
  push_cast
  ring

/-- If `Nat.Coprime c 6`, then `(2 : ℤ) ∣ 2 * q + 1 - (c : ℤ)` for every `q : ℤ`. -/
theorem two_dvd_two_mul_add_one_sub_of_coprime_six {c : ℕ} (hc : Nat.Coprime c 6) (q : ℤ) :
    (2 : ℤ) ∣ 2 * q + 1 - (c : ℤ) := by
  rcases two_dvd_sub_one_of_coprime_six hc with ⟨k, hk⟩
  exact ⟨q - k, by linarith⟩

/-- For every integer `z`, `z * (z + 1)` is divisible by `2`. -/
theorem two_dvd_mul_add_one (z : ℤ) :
    (2 : ℤ) ∣ z * (z + 1) := by
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

/-- Kato's `24`-divisibility lemma: whenever `Nat.Coprime c 6`, `(24 : ℤ) ∣ (c : ℤ) ^ 2 - 1`. -/
theorem twenty_four_dvd_sq_sub_one {c : ℕ} (hc : Nat.Coprime c 6) :
    (24 : ℤ) ∣ (c : ℤ) ^ 2 - 1 := by
  have hc2 : c % 2 = 1 := mod_two_eq_one_of_coprime_six hc
  have hc3 : c % 3 = 1 ∨ c % 3 = 2 := by
    have h3 : Nat.Coprime c 3 := hc.coprime_dvd_right (by decide : 3 ∣ 6)
    by_cases h0 : c % 3 = 0
    · exfalso
      have h1' : 3 ∣ 1 := h3.symm.dvd_of_dvd_mul_left (by simpa using Nat.dvd_of_mod_eq_zero h0)
      omega
    · omega
  have h8 : (8 : ℤ) ∣ (c : ℤ) ^ 2 - 1 := by
    have hm8 : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by omega
    have hcr : (c : ℤ) = 8 * ((c / 8 : ℕ) : ℤ) + ((c % 8 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod c 8).symm
    have hrem_sq : (((c % 8 : ℕ) : ℤ) ^ 2 - 1) % 8 = 0 := by
      rcases hm8 with hr | hr | hr | hr
      · rw [hr]
        decide
      · rw [hr]
        decide
      · rw [hr]
        decide
      · rw [hr]
        decide
    rcases Int.dvd_of_emod_eq_zero hrem_sq with ⟨t, ht⟩
    have hsq : ((c % 8 : ℕ) : ℤ) ^ 2 = 8 * t + 1 := by linarith
    refine ⟨8 * ((c / 8 : ℕ) : ℤ) ^ 2 + 2 * ((c / 8 : ℕ) : ℤ) * ((c % 8 : ℕ) : ℤ) + t, ?_⟩
    calc
      (c : ℤ) ^ 2 - 1 = 8 * (8 * ((c / 8 : ℕ) : ℤ) ^ 2 +
          2 * ((c / 8 : ℕ) : ℤ) * ((c % 8 : ℕ) : ℤ)) + (((c % 8 : ℕ) : ℤ) ^ 2 - 1) := by
        rw [hcr]
        ring
      _ = 8 * (8 * ((c / 8 : ℕ) : ℤ) ^ 2 +
          2 * ((c / 8 : ℕ) : ℤ) * ((c % 8 : ℕ) : ℤ) + t) := by
        rw [hsq]
        ring
  have h3_dvd : (3 : ℤ) ∣ (c : ℤ) ^ 2 - 1 := by
    have hcr : (c : ℤ) = 3 * ((c / 3 : ℕ) : ℤ) + ((c % 3 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod c 3).symm
    have hrem_sq : (((c % 3 : ℕ) : ℤ) ^ 2 - 1) % 3 = 0 := by
      rcases hc3 with hr | hr
      · rw [hr]
        decide
      · rw [hr]
        decide
    rcases Int.dvd_of_emod_eq_zero hrem_sq with ⟨t, ht⟩
    have hsq : ((c % 3 : ℕ) : ℤ) ^ 2 = 3 * t + 1 := by linarith
    refine ⟨3 * ((c / 3 : ℕ) : ℤ) ^ 2 + 2 * ((c / 3 : ℕ) : ℤ) * ((c % 3 : ℕ) : ℤ) + t, ?_⟩
    calc
      (c : ℤ) ^ 2 - 1 = 3 * (3 * ((c / 3 : ℕ) : ℤ) ^ 2 +
          2 * ((c / 3 : ℕ) : ℤ) * ((c % 3 : ℕ) : ℤ)) + (((c % 3 : ℕ) : ℤ) ^ 2 - 1) := by
        rw [hcr]
        ring
      _ = 3 * (3 * ((c / 3 : ℕ) : ℤ) ^ 2 +
          2 * ((c / 3 : ℕ) : ℤ) * ((c % 3 : ℕ) : ℤ) + t) := by
        rw [hsq]
        ring
  exact IsCoprime.mul_dvd (by decide : IsCoprime (8 : ℤ) 3) h8 h3_dvd

/-- Whenever `Nat.Coprime c 6`, `(12 : ℤ) ∣ (c : ℤ) ^ 2 - 1`. -/
theorem twelve_dvd_sq_sub_one {c : ℕ} (hc : Nat.Coprime c 6) : (12 : ℤ) ∣ (c : ℤ) ^ 2 - 1 :=
  dvd_trans (by decide : (12 : ℤ) ∣ 24) (twenty_four_dvd_sq_sub_one hc)

/-- Whenever `Nat.Coprime c 6`, `(6 : ℤ) ∣ (c : ℤ) ^ 2 - 1`. -/
theorem six_dvd_sq_sub_one {c : ℕ} (hc : Nat.Coprime c 6) : (6 : ℤ) ∣ (c : ℤ) ^ 2 - 1 :=
  dvd_trans (by decide : (6 : ℤ) ∣ 12) (twelve_dvd_sq_sub_one hc)

private lemma val_natCast_mul_zmod (c : ℕ) {N : ℕ} (a : ZMod N) :
    ((c : ZMod N) * a).val = (c * a.val) % N := by
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]

/-- Fundamental Euclidean carry identity: `c * ⟨a / N⟩ = euclidQuot c a + ⟨(c * a) / N⟩`. -/
theorem mul_zmodFracRep_eq_euclidQuot_add (c : ℕ) {N : ℕ} [NeZero N] (a : ZMod N) :
    (c : ℚ) * zmodFracRep N a = (euclidQuot c a : ℚ) + zmodFracRep N ((c : ZMod N) * a) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : N * euclidQuot c a + ((c : ZMod N) * a).val = c * a.val := by
    rw [euclidQuot, val_natCast_mul_zmod, Nat.div_add_mod]
  have hdivQ :
      (N : ℚ) * (euclidQuot c a : ℚ) + (((c : ZMod N) * a).val : ℚ) =
        (c : ℚ) * (a.val : ℚ) := by
    exact_mod_cast hdiv
  rw [zmodFracRep, zmodFracRep]
  field_simp [hN]
  linarith

/-- Euclidean carry expansion of `katoBernoulli1`: `euclidQuot c a - (c - 1) / 2`. -/
theorem katoBernoulli1_eq_euclidQuot (c : ℕ) {N : ℕ} [NeZero N] (a : ZMod N) :
    katoBernoulli1 c a = (euclidQuot c a : ℚ) - ((c : ℚ) - 1) / 2 := by
  have hcarry := mul_zmodFracRep_eq_euclidQuot_add c a
  rw [katoBernoulli1, bernoulliMod_one, bernoulliMod_one]
  linarith

/-- Euclidean carry expansion of `katoSiegelBernoulli2` cancelling the `1 / N ^ 2` term. -/
theorem katoSiegelBernoulli2_eq_euclidQuot (c : ℕ) {N : ℕ} [NeZero N] (a : ZMod N) :
    katoSiegelBernoulli2 c a =
      (c : ℚ) * (2 * (euclidQuot c a : ℚ) + 1 - (c : ℚ)) * (a.val : ℚ) / (N : ℚ) -
        (euclidQuot c a : ℚ) * ((euclidQuot c a : ℚ) + 1) + ((c : ℚ) ^ 2 - 1) / 6 := by
  have hy : zmodFracRep N ((c : ZMod N) * a) =
      (c : ℚ) * zmodFracRep N a - (euclidQuot c a : ℚ) := by
    linarith [mul_zmodFracRep_eq_euclidQuot_add c a]
  rw [katoSiegelBernoulli2, bernoulliMod_two, bernoulliMod_two, hy, zmodFracRep]
  ring

/-- Universal `6 * N` denominator clearing valid for all `c ∈ ℕ` without coprimality hypotheses. -/
theorem six_mul_level_katoSiegelBernoulli2_eq_intCast (c : ℕ) {N : ℕ} [NeZero N] (a : ZMod N) :
    (6 : ℚ) * (N : ℚ) * katoSiegelBernoulli2 c a =
      ((6 * (c : ℤ) * (2 * (euclidQuot c a : ℤ) + 1 - (c : ℤ)) * (a.val : ℤ) -
          6 * (N : ℤ) * (euclidQuot c a : ℤ) * ((euclidQuot c a : ℤ) + 1) +
            (N : ℤ) * ((c : ℤ) ^ 2 - 1) : ℤ) : ℚ) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [katoSiegelBernoulli2_eq_euclidQuot]
  push_cast
  field_simp [hN]

/-- Exact integrality of `katoBernoulli1 c a` when `Nat.Coprime c 6`. -/
theorem katoBernoulli1_eq_intCast {c : ℕ} (hc : Nat.Coprime c 6) {N : ℕ} [NeZero N]
    (a : ZMod N) :
    katoBernoulli1 c a = (katoBernoulli1Int c a : ℚ) := by
  have hdivQ := cast_ediv_eq_div (by norm_num : ((2 : ℤ) : ℚ) ≠ 0)
    (two_dvd_sub_one_of_coprime_six hc)
  rw [katoBernoulli1_eq_euclidQuot, katoBernoulli1Int, Int.cast_sub, Int.cast_natCast, hdivQ]
  push_cast
  ring

/-- When `Nat.Coprime c 6`, `katoBernoulli1 c a` has rational denominator `1`. -/
theorem katoBernoulli1_den_eq_one {c : ℕ} (hc : Nat.Coprime c 6) {N : ℕ} [NeZero N]
    (a : ZMod N) : (katoBernoulli1 c a).den = 1 := by
  rw [katoBernoulli1_eq_intCast hc a, Rat.den_intCast]

/-- Exact integrality of `(N / 2) * katoSiegelBernoulli2 c a` when `Nat.Coprime c 6`
(uniformly for both odd and even `N`). -/
theorem half_level_mul_katoSiegelBernoulli2_eq_intCast {c : ℕ} (hc : Nat.Coprime c 6)
    {N : ℕ} [NeZero N] (a : ZMod N) :
    ((N : ℚ) / 2) * katoSiegelBernoulli2 c a = (katoSiegelQValInt c a : ℚ) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set q : ℤ := (euclidQuot c a : ℤ)
  have h1 := cast_ediv_eq_div (by norm_num : ((2 : ℤ) : ℚ) ≠ 0)
    (two_dvd_two_mul_add_one_sub_of_coprime_six hc q)
  have h2 := cast_ediv_eq_div (by norm_num : ((12 : ℤ) : ℚ) ≠ 0) (twelve_dvd_sq_sub_one hc)
  have h3 := cast_ediv_eq_div (by norm_num : ((2 : ℤ) : ℚ) ≠ 0) (two_dvd_mul_add_one q)
  rw [katoSiegelBernoulli2_eq_euclidQuot, katoSiegelQValInt]
  push_cast
  change ((N : ℚ) / 2) * ((c : ℚ) * (2 * (q : ℚ) + 1 - (c : ℚ)) * (a.val : ℚ) / (N : ℚ) -
      (q : ℚ) * ((q : ℚ) + 1) + ((c : ℚ) ^ 2 - 1) / 6) =
    (c : ℚ) * (((2 * q + 1 - (c : ℤ)) / 2 : ℤ) : ℚ) * (a.val : ℚ) +
      (N : ℚ) * (((((c : ℤ) ^ 2 - 1) / 12 : ℤ) : ℚ) - (((q * (q + 1)) / 2 : ℤ) : ℚ))
  rw [h1, h2, h3]
  push_cast
  field_simp [hN]
  ring

/-- When `Nat.Coprime c 6`, `((N / 2) * katoSiegelBernoulli2 c a).den = 1` for all `N`. -/
theorem half_level_mul_katoSiegelBernoulli2_den_eq_one {c : ℕ} (hc : Nat.Coprime c 6)
    {N : ℕ} [NeZero N] (a : ZMod N) :
    (((N : ℚ) / 2) * katoSiegelBernoulli2 c a).den = 1 := by
  rw [half_level_mul_katoSiegelBernoulli2_eq_intCast hc a, Rat.den_intCast]

/-- Exact denominator clearing of `N * katoSiegelBernoulli2 c a` when `Nat.Coprime c 6`. -/
theorem level_mul_katoSiegelBernoulli2_eq_intCast {c : ℕ} (hc : Nat.Coprime c 6)
    {N : ℕ} [NeZero N] (a : ZMod N) :
    (N : ℚ) * katoSiegelBernoulli2 c a = (katoSiegelBernoulli2Int c a : ℚ) := by
  have hhalf := half_level_mul_katoSiegelBernoulli2_eq_intCast hc a
  rw [katoSiegelBernoulli2Int, Int.cast_mul, Int.cast_ofNat]
  linarith

/-- When `Nat.Coprime c 6`, `((N : ℚ) * katoSiegelBernoulli2 c a).den = 1`. -/
theorem level_mul_katoSiegelBernoulli2_den_eq_one {c : ℕ} (hc : Nat.Coprime c 6)
    {N : ℕ} [NeZero N] (a : ZMod N) : ((N : ℚ) * katoSiegelBernoulli2 c a).den = 1 := by
  rw [level_mul_katoSiegelBernoulli2_eq_intCast hc a, Rat.den_intCast]

/-- Full denominator-clearing package under Kato's smoothing hypothesis `Nat.Coprime c (6 * N)`. -/
theorem katoSiegel_integrality_of_coprime_six_mul {c N : ℕ} [NeZero N]
    (hc : Nat.Coprime c (6 * N)) (a : ZMod N) :
    (N : ℚ) * katoSiegelBernoulli2 c a = (katoSiegelBernoulli2Int c a : ℚ) ∧
      ((N : ℚ) * katoSiegelBernoulli2 c a).den = 1 ∧
      ((N : ℚ) / 2) * katoSiegelBernoulli2 c a = (katoSiegelQValInt c a : ℚ) ∧
      (((N : ℚ) / 2) * katoSiegelBernoulli2 c a).den = 1 := by
  have hc6 : Nat.Coprime c 6 := hc.coprime_mul_right_right
  exact ⟨level_mul_katoSiegelBernoulli2_eq_intCast hc6 a,
    level_mul_katoSiegelBernoulli2_den_eq_one hc6 a,
    half_level_mul_katoSiegelBernoulli2_eq_intCast hc6 a,
    half_level_mul_katoSiegelBernoulli2_den_eq_one hc6 a⟩

/-- Under `Nat.Coprime c N`, multiplication by `c` on `ZMod N` is injective. -/
theorem mul_injective_of_coprime {c N : ℕ} [NeZero N] (hcN : Nat.Coprime c N) :
    Function.Injective (fun a : ZMod N ↦ (c : ZMod N) * a) := by
  intro a₁ a₂ hmul
  dsimp only at hmul
  set d : ZMod N := a₁ - a₂
  have hcd : (c : ZMod N) * d = 0 := by
    dsimp [d]
    rw [mul_sub, hmul, sub_self]
  have hcast : ((c * d.val : ℕ) : ZMod N) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hcd
  have hdvd : N ∣ c * d.val := (ZMod.natCast_eq_zero_iff (c * d.val) N).mp hcast
  have hd_val_zero : d.val = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hcN.symm.dvd_of_dvd_mul_left hdvd) (ZMod.val_lt d)
  exact sub_eq_zero.mp ((ZMod.val_eq_zero d).mp hd_val_zero)

/-- Cusp avoidance: if `Nat.Coprime c N` and `a ≠ 0`, then `(c : ZMod N) * a ≠ 0`. -/
theorem mul_ne_zero_of_coprime {c N : ℕ} [NeZero N] (hcN : Nat.Coprime c N)
    {a : ZMod N} (ha : a ≠ 0) :
    (c : ZMod N) * a ≠ 0 := by
  intro hzero
  apply ha
  apply mul_injective_of_coprime hcN
  dsimp only
  rw [hzero, mul_zero]

private lemma mul_bijective_of_coprime {c N : ℕ} [NeZero N] (hcN : Nat.Coprime c N) :
    Function.Bijective (fun a : ZMod N ↦ (c : ZMod N) * a) :=
  Finite.injective_iff_bijective.mp (mul_injective_of_coprime hcN)

/-- `katoSiegelBernoulli2 c` is globally even on `ZMod N`. -/
theorem katoSiegelBernoulli2_neg (c : ℕ) {N : ℕ} [NeZero N] (a : ZMod N) :
    katoSiegelBernoulli2 c (-a) = katoSiegelBernoulli2 c a := by
  have heven : Even 2 := ⟨1, rfl⟩
  rw [katoSiegelBernoulli2, mul_neg, bernoulliMod_neg_of_even heven,
    bernoulliMod_neg_of_even heven, ← katoSiegelBernoulli2]

/-- When `Nat.Coprime c N`, `katoBernoulli1 c` is odd away from `0`:
`katoBernoulli1 c (-a) = -katoBernoulli1 c a` for `a ≠ 0`. -/
theorem katoBernoulli1_neg_of_coprime {c N : ℕ} [NeZero N] (hcN : Nat.Coprime c N)
    {a : ZMod N} (ha : a ≠ 0) :
    katoBernoulli1 c (-a) = -katoBernoulli1 c a := by
  have hca : (c : ZMod N) * a ≠ 0 := mul_ne_zero_of_coprime hcN ha
  rw [katoBernoulli1, mul_neg, bernoulliMod_one_neg_of_ne_zero ha,
    bernoulliMod_one_neg_of_ne_zero hca, katoBernoulli1]
  ring

/-- Full-level augmentation sum of `katoBernoulli1 c` when `Nat.Coprime c N`. -/
theorem sum_univ_katoBernoulli1_of_coprime {c N : ℕ} [NeZero N] (hcN : Nat.Coprime c N) :
    (∑ a : ZMod N, katoBernoulli1 c a) = -((c : ℚ) - 1) / 2 := by
  have hperm : (∑ a : ZMod N, bernoulliMod 1 ((c : ZMod N) * a)) = ∑ a : ZMod N, bernoulliMod 1 a :=
    Fintype.sum_bijective _ (mul_bijective_of_coprime hcN) _ _ (fun _ ↦ rfl)
  have hsum1 : (∑ a : ZMod N, bernoulliMod 1 a) = -1 / 2 := by
    have h := sum_univ_bernoulliMod (le_refl 1) N
    rwa [Nat.sub_self, pow_zero, one_mul, bernoulli_one] at h
  simp only [katoBernoulli1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hperm, hsum1]
  ring

/-- Full-level augmentation sum of `katoSiegelBernoulli2 c` when `Nat.Coprime c N`. -/
theorem sum_univ_katoSiegelBernoulli2_of_coprime {c N : ℕ} [NeZero N] (hcN : Nat.Coprime c N) :
    (∑ a : ZMod N, katoSiegelBernoulli2 c a) = ((c : ℚ) ^ 2 - 1) / (6 * (N : ℚ)) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hperm : (∑ a : ZMod N, bernoulliMod 2 ((c : ZMod N) * a)) = ∑ a : ZMod N, bernoulliMod 2 a :=
    Fintype.sum_bijective _ (mul_bijective_of_coprime hcN) _ _ (fun _ ↦ rfl)
  have hsum2 : (N : ℚ) * (∑ a : ZMod N, bernoulliMod 2 a) = 1 / 6 := by
    have h := sum_univ_bernoulliMod (by decide : 1 ≤ 2) N
    rwa [show 2 - 1 = 1 by rfl, pow_one,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two] at h
  have hsum2_div : (∑ a : ZMod N, bernoulliMod 2 a) = 1 / (6 * (N : ℚ)) := by
    field_simp [hN]
    linarith
  simp only [katoSiegelBernoulli2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hperm, hsum2_div]
  ring

/-- Level-independent integral augmentation sum when `Nat.Coprime c (6 * N)`. -/
theorem sum_univ_katoSiegelQValInt_of_coprime {c N : ℕ} [NeZero N]
    (hc : Nat.Coprime c (6 * N)) :
    (∑ a : ZMod N, katoSiegelQValInt c a) = ((c : ℤ) ^ 2 - 1) / 12 := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc6 : Nat.Coprime c 6 := hc.coprime_mul_right_right
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Finset.sum_congr rfl fun a _ ↦
    (half_level_mul_katoSiegelBernoulli2_eq_intCast hc6 a).symm, ← Finset.mul_sum,
    sum_univ_katoSiegelBernoulli2_of_coprime hc.coprime_mul_left_right,
    cast_ediv_eq_div (by norm_num : ((12 : ℤ) : ℚ) ≠ 0) (twelve_dvd_sq_sub_one hc6)]
  push_cast
  field_simp [hN]
  ring

/-! ### 5. `(c, d)`-commutation symmetry and smoothed projective fiber-sum invariance -/

/-- General weight-`k` `(c, d)`-commutation symmetry for `katoBernoulli`. -/
theorem katoBernoulli_comm (k c d : ℕ) {N : ℕ} (a : ZMod N) :
    (d : ℚ) ^ k * katoBernoulli k c a - katoBernoulli k c ((d : ZMod N) * a) =
      (c : ℚ) ^ k * katoBernoulli k d a - katoBernoulli k d ((c : ZMod N) * a) := by
  have hcd : (c : ZMod N) * ((d : ZMod N) * a) = (d : ZMod N) * ((c : ZMod N) * a) := by ring
  simp only [katoBernoulli]
  rw [hcd]
  ring

/-- Weight-`1` `(c, d)`-commutation symmetry for `katoBernoulli1`. -/
theorem katoBernoulli1_comm (c d : ℕ) {N : ℕ} (a : ZMod N) :
    (d : ℚ) * katoBernoulli1 c a - katoBernoulli1 c ((d : ZMod N) * a) =
      (c : ℚ) * katoBernoulli1 d a - katoBernoulli1 d ((c : ZMod N) * a) := by
  simpa [katoBernoulli1_eq_katoBernoulli] using katoBernoulli_comm 1 c d a

/-- Kato's weight-`2` `(c, d)`-commutation symmetry for `katoSiegelBernoulli2`. -/
theorem katoSiegelBernoulli2_comm (c d : ℕ) {N : ℕ} (a : ZMod N) :
    (d : ℚ) ^ 2 * katoSiegelBernoulli2 c a - katoSiegelBernoulli2 c ((d : ZMod N) * a) =
      (c : ℚ) ^ 2 * katoSiegelBernoulli2 d a - katoSiegelBernoulli2 d ((c : ZMod N) * a) :=
  katoBernoulli_comm 2 c d a

/-- Integral `(c, d)`-commutation symmetry for `katoSiegelQValInt` under `Coprime c 6` and
`Coprime d 6`. -/
theorem katoSiegelQValInt_comm {c d : ℕ} (hc : Nat.Coprime c 6) (hd : Nat.Coprime d 6)
    {N : ℕ} [NeZero N] (a : ZMod N) :
    (d : ℤ) ^ 2 * katoSiegelQValInt c a - katoSiegelQValInt c ((d : ZMod N) * a) =
      (c : ℤ) ^ 2 * katoSiegelQValInt d a - katoSiegelQValInt d ((c : ZMod N) * a) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← half_level_mul_katoSiegelBernoulli2_eq_intCast hc a,
    ← half_level_mul_katoSiegelBernoulli2_eq_intCast hc ((d : ZMod N) * a),
    ← half_level_mul_katoSiegelBernoulli2_eq_intCast hd a,
    ← half_level_mul_katoSiegelBernoulli2_eq_intCast hd ((c : ZMod N) * a)]
  have hcomm := congr_arg (fun x : ℚ ↦ ((N : ℚ) / 2) * x) (katoSiegelBernoulli2_comm c d a)
  linarith

/-- Integral `(c, d)`-commutation symmetry for `katoSiegelBernoulli2Int`. -/
theorem katoSiegelBernoulli2Int_comm {c d : ℕ} (hc : Nat.Coprime c 6) (hd : Nat.Coprime d 6)
    {N : ℕ} [NeZero N] (a : ZMod N) :
    (d : ℤ) ^ 2 * katoSiegelBernoulli2Int c a - katoSiegelBernoulli2Int c ((d : ZMod N) * a) =
      (c : ℤ) ^ 2 * katoSiegelBernoulli2Int d a -
        katoSiegelBernoulli2Int d ((c : ZMod N) * a) := by
  simp only [katoSiegelBernoulli2Int]
  linarith [katoSiegelQValInt_comm hc hd a]

/-- When `Nat.Coprime c p`, multiplication by `c` is injective on `levelFiber N p a`. -/
theorem injOn_mul_levelFiber_of_coprime (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hcp : Nat.Coprime c p) (a : ZMod N) :
    Set.InjOn (fun b : ZMod (N * p) ↦ (c : ZMod (N * p)) * b)
      (levelFiber N p a : Set (ZMod (N * p))) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  intro b₁ hb₁ b₂ hb₂ hmul
  dsimp only at hmul
  rw [Finset.mem_coe, mem_levelFiber_iff] at hb₁ hb₂
  set d : ZMod (N * p) := b₁ - b₂
  have hd_proj : (d.val : ZMod N) = 0 := by
    rw [← levelProj_natCast N p d.val, ZMod.natCast_zmod_val, map_sub, hb₁, hb₂, sub_self]
  rcases (ZMod.natCast_eq_zero_iff d.val N).mp hd_proj with ⟨k, hk⟩
  have hcd_zero : (c : ZMod (N * p)) * d = 0 := by
    dsimp [d]
    rw [mul_sub, hmul, sub_self]
  have hNp_dvd : N * p ∣ c * d.val := by
    have hcast : ((c * d.val : ℕ) : ZMod (N * p)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hcd_zero
    exact (ZMod.natCast_eq_zero_iff (c * d.val) (N * p)).mp hcast
  rw [hk, show c * (N * k) = N * (c * k) by ring] at hNp_dvd
  rcases hcp.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hN).mp hNp_dvd) with ⟨m, rfl⟩
  have hd_zero : d = 0 := by
    rw [← ZMod.natCast_zmod_val d, hk, ← mul_assoc]
    exact (ZMod.natCast_eq_zero_iff (N * p * m) (N * p)).mpr ⟨m, rfl⟩
  exact sub_eq_zero.mp hd_zero

/-- When `Nat.Coprime c p`, multiplication by `c` maps `levelFiber N p a` onto
`levelFiber N p ((c : ZMod N) * a)`. -/
theorem image_mul_levelFiber_of_coprime (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hcp : Nat.Coprime c p) (a : ZMod N) :
    (levelFiber N p a).image (fun b : ZMod (N * p) ↦ (c : ZMod (N * p)) * b) =
      levelFiber N p ((c : ZMod N) * a) := by
  have hsub : (levelFiber N p a).image (fun b : ZMod (N * p) ↦ (c : ZMod (N * p)) * b) ⊆
      levelFiber N p ((c : ZMod N) * a) := by
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rw [mem_levelFiber_iff] at hb ⊢
    rw [map_mul, levelProj_natCast, hb]
  have hcard1 : ((levelFiber N p a).image (fun b ↦ (c : ZMod (N * p)) * b)).card = p := by
    rw [Finset.card_image_of_injOn (injOn_mul_levelFiber_of_coprime N p hcp a), card_levelFiber]
  have hcard2 : (levelFiber N p ((c : ZMod N) * a)).card = p := card_levelFiber N p _
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Projective fiber-sum compatibility of `katoBernoulli k c` (`k ≥ 1`) when `Nat.Coprime c p`. -/
theorem sum_levelFiber_katoBernoulli {k : ℕ} (hk : 1 ≤ k) (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hcp : Nat.Coprime c p) (a : ZMod N) :
    (p : ℚ) ^ (k - 1) * (∑ b ∈ levelFiber N p a, katoBernoulli k c b) = katoBernoulli k c a := by
  have hreidx : (∑ b ∈ levelFiber N p a, bernoulliMod k ((c : ZMod (N * p)) * b)) =
      ∑ y ∈ levelFiber N p ((c : ZMod N) * a), bernoulliMod k y := by
    rw [← image_mul_levelFiber_of_coprime N p hcp a,
      Finset.sum_image (injOn_mul_levelFiber_of_coprime N p hcp a)]
  simp only [katoBernoulli, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mul_sub, hreidx, ← mul_assoc, mul_comm ((p : ℚ) ^ (k - 1)) ((c : ℚ) ^ k), mul_assoc,
    sum_levelFiber_bernoulliMod hk N p a, sum_levelFiber_bernoulliMod hk N p ((c : ZMod N) * a)]

/-- Exact fiber-sum invariance of `katoBernoulli1 c` when `Nat.Coprime c p`. -/
theorem sum_levelFiber_katoBernoulli1 (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hcp : Nat.Coprime c p) (a : ZMod N) :
    (∑ b ∈ levelFiber N p a, katoBernoulli1 c b) = katoBernoulli1 c a := by
  simpa [katoBernoulli1_eq_katoBernoulli] using sum_levelFiber_katoBernoulli (le_refl 1) N p hcp a

/-- `katoBernoulli1 c` satisfies `IsDistributionStep N p` whenever `Nat.Coprime c p`. -/
theorem isDistributionStep_katoBernoulli1 (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hcp : Nat.Coprime c p) :
    IsDistributionStep N p (katoBernoulli1 c) (katoBernoulli1 c) :=
  sum_levelFiber_katoBernoulli1 N p hcp

/-- Integral distribution invariance of `katoBernoulli1Int c` when `Coprime c 6` and
`Coprime c p`. -/
theorem isDistributionStep_katoBernoulli1Int (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hc6 : Nat.Coprime c 6) (hcp : Nat.Coprime c p) :
    IsDistributionStep N p (katoBernoulli1Int c) (katoBernoulli1Int c) := fun a ↦ by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, ← katoBernoulli1_eq_intCast hc6 a,
    Finset.sum_congr rfl fun b _ ↦ (katoBernoulli1_eq_intCast hc6 b).symm,
    sum_levelFiber_katoBernoulli1 N p hcp a]

/-- Fiber-sum scaling identity for `katoSiegelBernoulli2 c` when `Nat.Coprime c p`. -/
theorem sum_levelFiber_katoSiegelBernoulli2 (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hcp : Nat.Coprime c p) (a : ZMod N) :
    (p : ℚ) * (∑ b ∈ levelFiber N p a, katoSiegelBernoulli2 c b) = katoSiegelBernoulli2 c a := by
  simpa [katoSiegelBernoulli2_eq_katoBernoulli] using
    sum_levelFiber_katoBernoulli (by decide : 1 ≤ 2) N p hcp a

/-- Exact projective distribution invariance of `katoSiegelDist2 c` when `Nat.Coprime c p`. -/
theorem isDistributionStep_katoSiegelDist2 (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hcp : Nat.Coprime c p) :
    IsDistributionStep N p (katoSiegelDist2 c) (katoSiegelDist2 c) := fun a ↦ by
  simp only [katoSiegelDist2]
  rw [← Finset.mul_sum, Nat.cast_mul, mul_assoc, sum_levelFiber_katoSiegelBernoulli2 N p hcp a]

/-- Exact integral projective distribution invariance of `katoSiegelQValInt c` along
`ZMod (N * p) → ZMod N` whenever `Nat.Coprime c 6` and `Nat.Coprime c p`. -/
theorem isDistributionStep_katoSiegelQValInt (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hc6 : Nat.Coprime c 6) (hcp : Nat.Coprime c p) :
    IsDistributionStep N p (katoSiegelQValInt c) (katoSiegelQValInt c) := fun a ↦ by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, ← half_level_mul_katoSiegelBernoulli2_eq_intCast hc6 a,
    Finset.sum_congr rfl fun b _ ↦ (half_level_mul_katoSiegelBernoulli2_eq_intCast hc6 b).symm,
    ← Finset.mul_sum, Nat.cast_mul]
  calc
    ((N : ℚ) * (p : ℚ) / 2) * (∑ b ∈ levelFiber N p a, katoSiegelBernoulli2 c b)
      = ((N : ℚ) / 2) * ((p : ℚ) * ∑ b ∈ levelFiber N p a, katoSiegelBernoulli2 c b) := by ring
    _ = ((N : ℚ) / 2) * katoSiegelBernoulli2 c a := by
        rw [sum_levelFiber_katoSiegelBernoulli2 N p hcp a]

/-- Exact integral projective distribution invariance of `katoSiegelBernoulli2Int c`. -/
theorem isDistributionStep_katoSiegelBernoulli2Int (N p : ℕ) [NeZero N] [NeZero p]
    {c : ℕ} (hc6 : Nat.Coprime c 6) (hcp : Nat.Coprime c p) :
    IsDistributionStep N p (katoSiegelBernoulli2Int c) (katoSiegelBernoulli2Int c) := fun a ↦ by
  simp only [katoSiegelBernoulli2Int, ← Finset.mul_sum]
  rw [isDistributionStep_katoSiegelQValInt N p hc6 hcp a]

/-! ### 6. Concrete producers and coprimality sharpness counterexamples -/

/-- Explicit coprimality and level-`5` evaluations at `(N, p, c) = (5, 3, 7)` for `1 : ZMod 5`. -/
theorem eval_kato_five_seven_one :
    Nat.Coprime 7 (6 * 5 * 3) ∧ katoBernoulli1 7 (1 : ZMod 5) = -2 ∧
      katoSiegelBernoulli2 7 (1 : ZMod 5) = 2 / 5 ∧ katoSiegelQValInt 7 (1 : ZMod 5) = 1 ∧
      katoSiegelBernoulli2Int 7 (1 : ZMod 5) = 2 := by
  have hc6 : Nat.Coprime 7 6 := by decide
  have hb1i : katoBernoulli1Int 7 (1 : ZMod 5) = -2 := by decide
  have hb2i : katoSiegelBernoulli2Int 7 (1 : ZMod 5) = 2 := by decide
  refine ⟨by decide, ?_, ?_, by decide, hb2i⟩
  · rw [katoBernoulli1_eq_intCast hc6, hb1i]
    norm_num
  · have hm := level_mul_katoSiegelBernoulli2_eq_intCast hc6 (1 : ZMod 5)
    rw [hb2i] at hm
    norm_num at hm
    linarith

/-- Explicit fiber decomposition at `(N, p, c) = (5, 3, 7)` above `1 : ZMod 5`. -/
theorem eval_fiber_five_three_seven_one :
    katoSiegelQValInt 7 (1 : ZMod 15) = 39 ∧ katoSiegelQValInt 7 (6 : ZMod 15) = -27 ∧
      katoSiegelQValInt 7 (11 : ZMod 15) = -11 ∧
      (∑ b ∈ levelFiber 5 3 (1 : ZMod 5), katoSiegelQValInt 7 b) = 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [isDistributionStep_katoSiegelQValInt 5 3 (by decide) (by decide) (1 : ZMod 5)]
  decide

/-- Concrete `0`-axiom producer 1a (`ℤ`-valued Siegel `q`-valuation at `(5, 3, 7)`). -/
theorem isDistributionStep_katoSiegelQValInt_five_three_seven :
    IsDistributionStep 5 3 (katoSiegelQValInt 7) (katoSiegelQValInt 7) :=
  isDistributionStep_katoSiegelQValInt 5 3 (by decide) (by decide)

/-- Concrete `0`-axiom producer 1b (rank-`2` `ℤ × ℤ`-valued joint Kato–Siegel at `(5, 3, 7)`). -/
theorem isDistributionStep_jointKatoInt_five_three_seven :
    IsDistributionStep 5 3
      (fun b : ZMod (5 * 3) ↦ (katoBernoulli1Int 7 b, katoSiegelQValInt 7 b))
      (fun a : ZMod 5 ↦ (katoBernoulli1Int 7 a, katoSiegelQValInt 7 a)) :=
  IsDistributionStep.prod (isDistributionStep_katoBernoulli1Int 5 3 (by decide) (by decide))
    isDistributionStep_katoSiegelQValInt_five_three_seven

/-- Concrete `0`-axiom producer 1c (degree-`3` Washington Bernoulli distribution at `(5, 3)`). -/
theorem isDistributionStep_bernoulliDist_three_five_three :
    IsDistributionStep 5 3 (bernoulliDist 3) (bernoulliDist 3) :=
  isDistributionStep_bernoulliDist (by decide : 1 ≤ 3) 5 3

/-- Explicit coprimality and level-`7` evaluations at `(N, p, c) = (7, 5, 11)` for `1 : ZMod 7`. -/
theorem eval_kato_seven_eleven_one :
    Nat.Coprime 11 (6 * 7 * 5) ∧ katoBernoulli1 11 (1 : ZMod 7) = -4 ∧
      katoSiegelBernoulli2 11 (1 : ZMod 7) = 38 / 7 ∧ katoSiegelQValInt 11 (1 : ZMod 7) = 19 ∧
      katoSiegelBernoulli2Int 11 (1 : ZMod 7) = 38 := by
  have hc6 : Nat.Coprime 11 6 := by decide
  have hb1i : katoBernoulli1Int 11 (1 : ZMod 7) = -4 := by decide
  have hb2i : katoSiegelBernoulli2Int 11 (1 : ZMod 7) = 38 := by decide
  refine ⟨by decide, ?_, ?_, by decide, hb2i⟩
  · rw [katoBernoulli1_eq_intCast hc6, hb1i]
    norm_num
  · have hm := level_mul_katoSiegelBernoulli2_eq_intCast hc6 (1 : ZMod 7)
    rw [hb2i] at hm
    norm_num at hm
    linarith

/-- Explicit fiber decomposition at `(N, p, c) = (7, 5, 11)` above `1 : ZMod 7`. -/
theorem eval_fiber_seven_five_eleven_one :
    katoSiegelQValInt 11 (1 : ZMod 35) = 295 ∧ katoSiegelQValInt 11 (8 : ZMod 35) = -19 ∧
      katoSiegelQValInt 11 (15 : ZMod 35) = -165 ∧ katoSiegelQValInt 11 (22 : ZMod 35) = -143 ∧
      katoSiegelQValInt 11 (29 : ZMod 35) = 51 ∧
      (∑ b ∈ levelFiber 7 5 (1 : ZMod 7), katoSiegelQValInt 11 b) = 19 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [isDistributionStep_katoSiegelQValInt 7 5 (by decide) (by decide) (1 : ZMod 7)]
  decide

/-- Concrete `0`-axiom producer 2a (`ℤ`-valued Siegel `q`-valuation at `(7, 5, 11)`). -/
theorem isDistributionStep_katoSiegelQValInt_seven_five_eleven :
    IsDistributionStep 7 5 (katoSiegelQValInt 11) (katoSiegelQValInt 11) :=
  isDistributionStep_katoSiegelQValInt 7 5 (by decide) (by decide)

/-- Concrete `0`-axiom producer 2b (rank-`2` `ℤ × ℤ`-valued joint Kato–Siegel at `(7, 5, 11)`). -/
theorem isDistributionStep_jointKatoInt_seven_five_eleven :
    IsDistributionStep 7 5
      (fun b : ZMod (7 * 5) ↦ (katoBernoulli1Int 11 b, katoSiegelQValInt 11 b))
      (fun a : ZMod 7 ↦ (katoBernoulli1Int 11 a, katoSiegelQValInt 11 a)) :=
  IsDistributionStep.prod (isDistributionStep_katoBernoulli1Int 7 5 (by decide) (by decide))
    isDistributionStep_katoSiegelQValInt_seven_five_eleven

/-- Concrete `0`-axiom producer 2c (degree-`3` Washington Bernoulli distribution at `(7, 5)`). -/
theorem isDistributionStep_bernoulliDist_three_seven_five :
    IsDistributionStep 7 5 (bernoulliDist 3) (bernoulliDist 3) :=
  isDistributionStep_bernoulliDist (by decide : 1 ≤ 3) 7 5

/-- Sharpness 1 (`c = 2`, `¬ Nat.Coprime 2 6`): `5 * katoSiegelBernoulli2 2 (1 : ZMod 5) = 1 / 2`
and `(5 / 2) * katoSiegelBernoulli2 2 (1 : ZMod 5) = 1 / 4` fail integrality. -/
theorem sharpness_non_integral_c_eq_two :
    ¬ Nat.Coprime 2 6 ∧ katoSiegelBernoulli2 2 (1 : ZMod 5) = 1 / 10 ∧
      ((5 : ℚ) * katoSiegelBernoulli2 2 (1 : ZMod 5)).den = 2 ∧
      (((5 : ℚ) / 2) * katoSiegelBernoulli2 2 (1 : ZMod 5)).den = 4 := by
  have hval : katoSiegelBernoulli2 2 (1 : ZMod 5) = 1 / 10 := by
    rw [katoSiegelBernoulli2_eq_euclidQuot, show euclidQuot 2 (1 : ZMod 5) = 0 by decide,
      show (1 : ZMod 5).val = 1 by decide]
    norm_num
  refine ⟨by decide, hval, ?_, ?_⟩
  · rw [hval]
    norm_num
  · rw [hval]
    norm_num

/-- Sharpness 2 (`c = 3`, `¬ Nat.Coprime 3 6`): `5 * katoSiegelBernoulli2 3 (1 : ZMod 5) = 2 / 3`
and `(5 / 2) * katoSiegelBernoulli2 3 (1 : ZMod 5) = 1 / 3` fail integrality. -/
theorem sharpness_non_integral_c_eq_three :
    ¬ Nat.Coprime 3 6 ∧ katoSiegelBernoulli2 3 (1 : ZMod 5) = 2 / 15 ∧
      ((5 : ℚ) * katoSiegelBernoulli2 3 (1 : ZMod 5)).den = 3 ∧
      (((5 : ℚ) / 2) * katoSiegelBernoulli2 3 (1 : ZMod 5)).den = 3 := by
  have hval : katoSiegelBernoulli2 3 (1 : ZMod 5) = 2 / 15 := by
    rw [katoSiegelBernoulli2_eq_euclidQuot, show euclidQuot 3 (1 : ZMod 5) = 0 by decide,
      show (1 : ZMod 5).val = 1 by decide]
    norm_num
  refine ⟨by decide, hval, ?_, ?_⟩
  · rw [hval]
    norm_num
  · rw [hval]
    norm_num

/-- Sharpness 3 (`c = N = 5`, `Nat.Coprime 5 6` holds while `¬ Nat.Coprime 5 5`):
collapses nonzero torsion to `0`, breaks weight-`1` odd reflection, and breaks full-level sum. -/
theorem sharpness_failure_c_eq_level_five :
    Nat.Coprime 5 6 ∧ ¬ Nat.Coprime 5 5 ∧
      ((5 : ZMod 5) * (1 : ZMod 5) = 0 ∧ (1 : ZMod 5) ≠ 0) ∧
      katoBernoulli1 5 (-(1 : ZMod 5)) ≠ -katoBernoulli1 5 (1 : ZMod 5) ∧
      (∑ a : ZMod 5, katoSiegelBernoulli2 5 a) ≠ ((5 : ℚ) ^ 2 - 1) / (6 * 5) := by
  have hc6 : Nat.Coprime 5 6 := by decide
  refine ⟨hc6, by decide, ⟨by decide, by decide⟩, ?_, ?_⟩
  · rw [katoBernoulli1_eq_intCast hc6, katoBernoulli1_eq_intCast hc6,
      show katoBernoulli1Int 5 (-(1 : ZMod 5)) = 2 by decide,
      show katoBernoulli1Int 5 (1 : ZMod 5) = -1 by decide]
    norm_num
  · have hsum_five : (∑ a : ZMod 5, ((5 : ℕ) : ℚ) * katoSiegelBernoulli2 5 a) = 0 := by
      rw [Finset.sum_congr rfl fun a _ ↦ level_mul_katoSiegelBernoulli2_eq_intCast hc6 a,
        ← Int.cast_sum, show (∑ a : ZMod 5, katoSiegelBernoulli2Int 5 a) = 0 by decide,
        Int.cast_zero]
    rw [← Finset.mul_sum, Nat.cast_ofNat] at hsum_five
    intro hbad
    rw [hbad] at hsum_five
    norm_num at hsum_five

/-- Sharpness 4 (`c = p = N = 5`, `¬ Nat.Coprime 5 5`): dropping `Nat.Coprime c p` breaks
projective fiber-sum invariance at `a = 2 : ZMod 5`. -/
theorem not_isDistributionStep_katoSiegelQValInt_five_five_five :
    ¬ IsDistributionStep 5 5 (katoSiegelQValInt 5) (katoSiegelQValInt 5) := by
  intro hdist
  have h2 := hdist (2 : ZMod 5)
  revert h2
  decide

/-- Sharpness 5 (`k = 2`, `(N, p) = (5, 3)`): omitting the `N ^ (k - 1)` level scaling from
`bernoulliDist 2` breaks projective fiber-sum invariance for raw `bernoulliMod 2`. -/
theorem not_isDistributionStep_bernoulliMod_two_five_three :
    ¬ IsDistributionStep 5 3 (bernoulliMod 2) (bernoulliMod 2) := by
  intro hdist
  have h0 := hdist (0 : ZMod 5)
  have hscaled := sum_levelFiber_bernoulliMod (by decide : 1 ≤ 2) 5 3 (0 : ZMod 5)
  rw [show 2 - 1 = 1 by rfl, pow_one, h0, bernoulliMod_zero_arg,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two] at hscaled
  norm_num at hscaled

end NumberTheory.Iwasawa.KatoSyntomic.HurwitzBernoulliStep
