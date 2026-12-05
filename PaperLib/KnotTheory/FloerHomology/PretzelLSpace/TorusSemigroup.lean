module

public import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.Cabling

import Mathlib.NumberTheory.FrobeniusNumber
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Two-Generator Numerical Semigroups and Torus Alexander Gap Sequences

This module formalizes the two-generator numerical semigroup `⟨p, q⟩ ⊆ ℕ`, Sylvester's
reflection theorem and run-length bounds, the exact semigroup-jump expansion of the symmetrized
`(p, q)`-torus Alexander Laurent polynomial `PaperLib.KnotTheory.torusAlexanderPoly p q`, and the
signed exponent and gap sequence theory for L-space and torus Alexander polynomials:

1. **Two-generator numerical semigroups and Sylvester's theorem**:
   `PaperLib.KnotTheory.twoGenSemigroup`, `PaperLib.KnotTheory.frobeniusNumber`,
   `PaperLib.KnotTheory.torusGenus`, decidable membership, Sylvester's non-membership, conductor,
   and reflection duality (`s ∈ S ↔ F - s ∉ S` for `s ≤ F`), and sharp consecutive run-length
   bounds.
2. **Semigroup-jump expansion of `PaperLib.KnotTheory.torusAlexanderPoly`**:
   `PaperLib.KnotTheory.semigroupJump` with its palindrome symmetry, nonzero middle jump, leading
   jump `1`, exact Laurent expansion `PaperLib.KnotTheory.torusAlexanderPoly_eq_sum_semigroupJump`,
   coefficient formula, and reciprocal invariance `PaperLib.KnotTheory.invert_torusAlexanderPoly`.
3. **L-space gap sequences and sharp torus gaps**:
   `PaperLib.KnotTheory.lspaceFullExponents`, `PaperLib.KnotTheory.lspaceGapSeq`,
   `PaperLib.KnotTheory.torusHalfExponentSeq`, and `PaperLib.KnotTheory.torusGapSeq`,
   establishing palindromicity, positivity, sum `2 * g`, realization
   `lspaceAlexanderPoly (torusHalfExponentSeq p q) = torusAlexanderPoly p q`, sharp gap bounds
   `1 ≤ d ≤ p - 1`, extremal prefix/suffix `[1, p - 1]` and `[p - 1, 1]` for coprime
   `2 ≤ p < q`, the threshold `(∀ d ∈ torusGapSeq p q, d ≤ n - 1) ↔ p ≤ n`, and verified
   evaluations for `(2, 3)`, `(3, 4)`, and `(5, 7)`.

## Main definitions

- `PaperLib.KnotTheory.twoGenSemigroup`, `PaperLib.KnotTheory.frobeniusNumber`,
  `PaperLib.KnotTheory.torusGenus`: two-generator numerical semigroup `⟨p, q⟩`, Frobenius number,
  and torus knot genus.
- `PaperLib.KnotTheory.semigroupJump`: semigroup jump indicator `δ_{p, q}(j) ∈ {-1, 0, 1}`.
- `PaperLib.KnotTheory.lspaceFullExponents`, `PaperLib.KnotTheory.lspaceGapSeq`,
  `PaperLib.KnotTheory.torusHalfExponentSeq`, `PaperLib.KnotTheory.torusGapSeq`: signed L-space
  exponents, gap sequences, and torus half-exponent/gap sequences.

## Main results

- `PaperLib.KnotTheory.not_mem_twoGenSemigroup_frobenius`,
  `PaperLib.KnotTheory.mem_twoGenSemigroup_of_gt_frobenius`,
  `PaperLib.KnotTheory.mem_twoGenSemigroup_iff_not_mem_sub`,
  `PaperLib.KnotTheory.exists_add_mem_twoGenSemigroup`,
  `PaperLib.KnotTheory.exists_add_not_mem_twoGenSemigroup`: Sylvester's theorem and consecutive
  run-length bounds.
- `PaperLib.KnotTheory.semigroupJump_symm`,
  `PaperLib.KnotTheory.semigroupJump_torusGenus_ne_zero`,
  `PaperLib.KnotTheory.semigroupJump_two_mul_torusGenus`,
  `PaperLib.KnotTheory.torusAlexanderPoly_eq_sum_semigroupJump`,
  `PaperLib.KnotTheory.coeff_torusAlexanderPoly`,
  `PaperLib.KnotTheory.invert_torusAlexanderPoly`: exact semigroup-jump expansion and symmetry of
  the symmetrized `(p, q)`-torus Alexander polynomial.
- `PaperLib.KnotTheory.lspaceGapSeq_length`, `PaperLib.KnotTheory.lspaceGapSeq_reverse`,
  `PaperLib.KnotTheory.one_le_of_mem_lspaceGapSeq`, `PaperLib.KnotTheory.lspaceGapSeq_sum`,
  `PaperLib.KnotTheory.isLSpaceExponentSeq_torusHalfExponentSeq`,
  `PaperLib.KnotTheory.lspaceAlexanderPoly_torusHalfExponentSeq`,
  `PaperLib.KnotTheory.torusGapSeq_reverse`, `PaperLib.KnotTheory.torusGapSeq_sum`,
  `PaperLib.KnotTheory.mem_torusGapSeq_bounds`, `PaperLib.KnotTheory.torusGapSeq_prefix`,
  `PaperLib.KnotTheory.torusGapSeq_suffix`, `PaperLib.KnotTheory.pred_mem_torusGapSeq`,
  `PaperLib.KnotTheory.forall_mem_torusGapSeq_le_iff`,
  `PaperLib.KnotTheory.torusGapSeq_extremal_gaps_of_lt`,
  `PaperLib.KnotTheory.torusGapSeq_two_three`, `PaperLib.KnotTheory.torusGapSeq_three_four`,
  `PaperLib.KnotTheory.torusGapSeq_five_seven`: signed L-space gap properties and sharp torus gap
  theorems.

## References

* J. C. Rosales and P. A. García-Sánchez, *Numerical Semigroups*, Developments in Mathematics 20,
  Springer, New York, 2009, doi:10.1007/978-1-4419-0160-6, ISBN 978-1-4419-0159-0.
* J. L. Ramírez Alfonsín, *The Diophantine Frobenius Problem*, Oxford Lecture Series in
  Mathematics and its Applications 30, Oxford University Press, 2005,
  doi:10.1093/acprof:oso/9780198568209.001.0001.
* P. Ozsváth and Z. Szabó, *On knot Floer homology and lens space surgeries*, Topology 44 (2005),
  1281–1300, doi:10.1016/j.top.2005.05.001.
* S. Wang, *Semigroups of L-space knots and nonalgebraic iterated torus knots*, Math. Res. Lett.
  25 (2018), no. 1, 319–338, doi:10.4310/mrl.2018.v25.n1.a15.

## Tags

numerical semigroup, Frobenius number, torus knot, Alexander polynomial, L-space knot, gap sequence
-/

public section

namespace PaperLib.KnotTheory

open _root_.LaurentPolynomial PaperLib.LaurentPolynomial

/-! ### 1. Two-Generator Numerical Semigroups and Sylvester's Theorem -/

/-- Additive submonoid `⟨p, q⟩ = {a * p + b * q | a, b ∈ ℕ}` of `ℕ` generated by `p` and
`q`. -/
@[expose] def twoGenSemigroup (p q : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure {p, q}

/-- Unfolded definition of `PaperLib.KnotTheory.twoGenSemigroup`. -/
theorem twoGenSemigroup_def (p q : ℕ) :
    twoGenSemigroup p q = AddSubmonoid.closure {p, q} := rfl

/-- Membership in `twoGenSemigroup p q` is equivalent to representation as `a * p + b * q` with
`a, b : ℕ`. -/
theorem mem_twoGenSemigroup_iff (p q n : ℕ) :
    n ∈ twoGenSemigroup p q ↔ ∃ a b : ℕ, a * p + b * q = n := by
  simp only [twoGenSemigroup, AddSubmonoid.mem_closure_pair, smul_eq_mul]

/-- The first generator `p` belongs to `twoGenSemigroup p q`. -/
@[simp, grind .] theorem left_mem_twoGenSemigroup (p q : ℕ) : p ∈ twoGenSemigroup p q :=
  AddSubmonoid.subset_closure (by simp)

/-- The second generator `q` belongs to `twoGenSemigroup p q`. -/
@[simp, grind .] theorem right_mem_twoGenSemigroup (p q : ℕ) : q ∈ twoGenSemigroup p q :=
  AddSubmonoid.subset_closure (by simp)

/-- Commutativity of generators: `twoGenSemigroup p q = twoGenSemigroup q p`. -/
theorem twoGenSemigroup_comm (p q : ℕ) : twoGenSemigroup p q = twoGenSemigroup q p := by
  rw [twoGenSemigroup, twoGenSemigroup, Set.pair_comm]

/-- Bounded divisibility test equivalent to `n ∈ twoGenSemigroup p q`. -/
theorem mem_twoGenSemigroup_iff_bounded (p q n : ℕ) :
    n ∈ twoGenSemigroup p q ↔
      if p = 0 then q ∣ n else ∃ a < n / p + 1, q ∣ (n - a * p) := by
  rw [mem_twoGenSemigroup_iff]
  split_ifs with hp
  · subst hp
    simp only [mul_zero, zero_add]
    exact ⟨fun ⟨_, b, hb⟩ ↦ ⟨b, by rw [← hb, mul_comm]⟩,
      fun ⟨b, hb⟩ ↦ ⟨0, b, by rw [hb, mul_comm]⟩⟩
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, ?_, ⟨b, by rw [Nat.add_sub_cancel_left, mul_comm]⟩⟩
      have hdiv : a ≤ (a * p + b * q) / p := by
        calc
          a = (a * p) / p := (Nat.mul_div_cancel a hp_pos).symm
          _ ≤ (a * p + b * q) / p := Nat.div_le_div_right (Nat.le_add_right _ _)
      omega
    · rintro ⟨a, ha, b, hb⟩
      have hap : a * p ≤ n := by
        calc
          a * p ≤ (n / p) * p := Nat.mul_le_mul_right p (by omega)
          _ ≤ n := Nat.div_mul_le_self n p
      exact ⟨a, b, by rw [mul_comm b q, ← hb, Nat.add_sub_cancel' hap]⟩

/-- Computable decidability of membership in `PaperLib.KnotTheory.twoGenSemigroup p q`. -/
instance instDecidableMemTwoGenSemigroup (p q n : ℕ) : Decidable (n ∈ twoGenSemigroup p q) :=
  decidable_of_iff _ (mem_twoGenSemigroup_iff_bounded p q n).symm

/-- Positive witness: `0` lies in `twoGenSemigroup 2 3`. -/
theorem zero_mem_twoGenSemigroup_two_three : 0 ∈ twoGenSemigroup 2 3 := by decide

/-- Negative witness: `1` does not lie in `twoGenSemigroup 2 3`. -/
theorem one_notMem_twoGenSemigroup_two_three : 1 ∉ twoGenSemigroup 2 3 := by decide

/-- Frobenius number formula `F(p, q) = p * q - p - q` for two-generator semigroups on `ℕ`. -/
@[expose] def frobeniusNumber (p q : ℕ) : ℕ := p * q - p - q

/-- Unfolded definition of `PaperLib.KnotTheory.frobeniusNumber`. -/
theorem frobeniusNumber_def (p q : ℕ) : frobeniusNumber p q = p * q - p - q := rfl

/-- Symmetry of `PaperLib.KnotTheory.frobeniusNumber`. -/
theorem frobeniusNumber_comm (p q : ℕ) : frobeniusNumber p q = frobeniusNumber q p := by
  simp only [frobeniusNumber, mul_comm, Nat.sub_sub, add_comm]

/-- Left zero evaluation `frobeniusNumber 0 q = 0`. -/
@[simp, grind =] theorem frobeniusNumber_zero_left (q : ℕ) : frobeniusNumber 0 q = 0 := by
  simp [frobeniusNumber]

/-- Right zero evaluation `frobeniusNumber p 0 = 0`. -/
@[simp, grind =] theorem frobeniusNumber_zero_right (p : ℕ) : frobeniusNumber p 0 = 0 := by
  simp [frobeniusNumber]

/-- Genus `g(p, q) = (p - 1) * (q - 1) / 2` of the `(p, q)`-torus knot. -/
@[expose] def torusGenus (p q : ℕ) : ℕ := (p - 1) * (q - 1) / 2

/-- Unfolded definition of `PaperLib.KnotTheory.torusGenus`. -/
theorem torusGenus_def (p q : ℕ) : torusGenus p q = (p - 1) * (q - 1) / 2 := rfl

/-- Symmetry of `PaperLib.KnotTheory.torusGenus`. -/
theorem torusGenus_comm (p q : ℕ) : torusGenus p q = torusGenus q p := by
  simp only [torusGenus, mul_comm]

/-- Agreement of `PaperLib.KnotTheory.torusGenus p q` with
`PaperLib.KnotTheory.cableGenus 0 p q`. -/
theorem torusGenus_eq_cableGenus (p q : ℕ) : torusGenus p q = cableGenus 0 p q := by
  rw [torusGenus, cableGenus_zero_left]

/-- For coprime `p, q ≥ 1`, `2 * torusGenus p q = (p - 1) * (q - 1)`. -/
theorem two_mul_torusGenus {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    2 * torusGenus p q = (p - 1) * (q - 1) := by
  rw [torusGenus_eq_cableGenus, two_mul_cableGenus_of_coprime 0 hp hq hcop]; simp

/-- For `p, q ≥ 2`, `frobeniusNumber p q + 1 = (p - 1) * (q - 1)`. -/
theorem frobeniusNumber_add_one {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    frobeniusNumber p q + 1 = (p - 1) * (q - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [frobeniusNumber]
  have h1 : 2 + a - 1 = a + 1 := by omega
  have h2 : 2 + b - 1 = b + 1 := by omega
  have hmul : (2 + a) * (2 + b) + 1 = (a + 1) * (b + 1) + (2 + a) + (2 + b) := by ring
  have hge : (2 + a) + (2 + b) ≤ (2 + a) * (2 + b) := by nlinarith
  rw [h1, h2]; omega

/-- For coprime `p, q ≥ 2`, `frobeniusNumber p q + 1 = 2 * torusGenus p q`. -/
theorem frobeniusNumber_add_one_eq_two_mul_torusGenus {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) : frobeniusNumber p q + 1 = 2 * torusGenus p q := by
  rw [frobeniusNumber_add_one hp hq, two_mul_torusGenus (by omega) (by omega) hcop]

/-- Sylvester's Frobenius non-membership theorem: for coprime `p, q ≥ 2`,
`frobeniusNumber p q ∉ twoGenSemigroup p q`. -/
theorem not_mem_twoGenSemigroup_frobenius {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) : frobeniusNumber p q ∉ twoGenSemigroup p q :=
  (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop (by omega) (by omega))).1

/-- Sylvester's conductor theorem: for coprime `p, q ≥ 2`, every natural number strictly exceeding
`frobeniusNumber p q` lies in `twoGenSemigroup p q`. -/
theorem mem_twoGenSemigroup_of_gt_frobenius {p q s : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (hs : frobeniusNumber p q < s) : s ∈ twoGenSemigroup p q :=
  (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop (by omega) (by omega))).2 s hs

/-- Sylvester's reflection symmetry: for coprime `p, q ≥ 2` and `s ≤ frobeniusNumber p q`,
`s ∈ twoGenSemigroup p q ↔ frobeniusNumber p q - s ∉ twoGenSemigroup p q`. -/
theorem mem_twoGenSemigroup_iff_not_mem_sub {p q s : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (hs : s ≤ frobeniusNumber p q) :
    s ∈ twoGenSemigroup p q ↔ frobeniusNumber p q - s ∉ twoGenSemigroup p q := by
  constructor
  · intro hsS hsubS
    have hsum : s + (frobeniusNumber p q - s) = frobeniusNumber p q := by omega
    exact not_mem_twoGenSemigroup_frobenius hp hq hcop (hsum ▸ add_mem hsS hsubS)
  · intro hsub_not
    by_contra hs_not
    have hbez : (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q = 1 := by
      have hg := Nat.gcd_eq_gcd_ab p q
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      exact hg.symm
    let x : ℤ := (s : ℤ) * Nat.gcdA p q
    let y : ℤ := (s : ℤ) * Nat.gcdB p q
    have hxy : x * (p : ℤ) + y * (q : ℤ) = (s : ℤ) := by
      calc
        x * (p : ℤ) + y * (q : ℤ)
          = (s : ℤ) * ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by
          simp only [x, y]; ring
        _ = (s : ℤ) := by rw [hbez, mul_one]
    have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
    let r : ℤ := x % (q : ℤ)
    let k : ℤ := x / (q : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hq_pos)
    have hrq : r < (q : ℤ) := Int.emod_lt_of_pos x hq_pos
    have hdiv : (q : ℤ) * k + r = x := Int.mul_ediv_add_emod x (q : ℤ)
    let y' : ℤ := y + k * (p : ℤ)
    have hs_rep : r * (p : ℤ) + y' * (q : ℤ) = (s : ℤ) := by
      calc
        r * (p : ℤ) + y' * (q : ℤ) = ((q : ℤ) * k + r) * (p : ℤ) + y * (q : ℤ) := by
          simp only [y']; ring
        _ = (s : ℤ) := by rw [hdiv, hxy]
    by_cases hy' : 0 ≤ y'
    · apply hs_not
      rw [mem_twoGenSemigroup_iff]
      refine ⟨r.toNat, y'.toNat, ?_⟩
      apply Int.ofNat.inj
      change ((r.toNat * p + y'.toNat * q : ℕ) : ℤ) = (s : ℤ)
      push_cast
      rw [Int.toNat_of_nonneg hr0, Int.toNat_of_nonneg hy', hs_rep]
    · apply hsub_not
      rw [mem_twoGenSemigroup_iff]
      have hF_cast : (frobeniusNumber p q : ℤ) =
          (p : ℤ) * (q : ℤ) - (p : ℤ) - (q : ℤ) := by
        have hF1 := frobeniusNumber_add_one hp hq
        have hF1z : ((frobeniusNumber p q + 1 : ℕ) : ℤ) =
            (((p - 1) * (q - 1) : ℕ) : ℤ) := by
          exact_mod_cast hF1
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        push_cast at hF1z
        rw [hp1, hq1] at hF1z
        linarith
      refine ⟨((q : ℤ) - 1 - r).toNat, (-1 - y').toNat, ?_⟩
      apply Int.ofNat.inj
      change ((((q : ℤ) - 1 - r).toNat * p + (-1 - y').toNat * q : ℕ) : ℤ) =
        ((frobeniusNumber p q - s : ℕ) : ℤ)
      push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.ofNat_sub hs, hF_cast, ← hs_rep]
      ring

/-- Every block of `p` consecutive natural numbers (`1 ≤ p`) contains an element of
`twoGenSemigroup p q`. -/
theorem exists_add_mem_twoGenSemigroup {p q : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∃ k < p, n + k ∈ twoGenSemigroup p q := by
  by_cases hmod : n % p = 0
  · refine ⟨0, by omega, (mem_twoGenSemigroup_iff p q (n + 0)).mpr ⟨n / p, 0, ?_⟩⟩
    have hdiv := Nat.div_add_mod n p
    rw [hmod] at hdiv
    simp only [add_zero]; linarith
  · refine ⟨p - n % p, by omega,
      (mem_twoGenSemigroup_iff p q (n + (p - n % p))).mpr ⟨n / p + 1, 0, ?_⟩⟩
    have hdiv := Nat.div_add_mod n p
    have hlt : n % p < p := Nat.mod_lt n (by omega)
    have hmul : (n / p + 1) * p = p * (n / p) + p := by ring
    rw [zero_mul, add_zero]
    omega

/-- For coprime `p, q ≥ 2`, every block of `p` consecutive natural numbers starting at
`n ≤ frobeniusNumber p q` contains a non-element of `twoGenSemigroup p q`. -/
theorem exists_add_not_mem_twoGenSemigroup {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (hn : n ≤ frobeniusNumber p q) :
    ∃ k < p, n + k ∉ twoGenSemigroup p q := by
  by_cases hfit : n + p ≤ frobeniusNumber p q + 1
  · obtain ⟨j, hj, hmem⟩ := exists_add_mem_twoGenSemigroup (q := q) (by omega : 1 ≤ p)
      (frobeniusNumber p q - (n + p - 1))
    refine ⟨p - 1 - j, by omega, ?_⟩
    have hle : n + (p - 1 - j) ≤ frobeniusNumber p q := by omega
    rw [mem_twoGenSemigroup_iff_not_mem_sub hp hq hcop hle, not_not]
    have heq : frobeniusNumber p q - (n + (p - 1 - j)) = frobeniusNumber p q - (n + p - 1) + j := by
      omega
    rwa [heq]
  · refine ⟨frobeniusNumber p q - n, by omega, ?_⟩
    rw [show n + (frobeniusNumber p q - n) = frobeniusNumber p q by omega]
    exact not_mem_twoGenSemigroup_frobenius hp hq hcop

/-! ### 2. Semigroup-Jump Expansion of `torusAlexanderPoly` -/

/-- Semigroup jump indicator `δ_{p, q}(j) ∈ {-1, 0, 1}` of `twoGenSemigroup p q`:
`1` at `j = 0`, and `1_{j ∈ S} - 1_{j - 1 ∈ S}` for `j ≥ 1`. -/
@[expose] def semigroupJump (p q : ℕ) : ℕ → ℤ
  | 0 => 1
  | j + 1 =>
      (if j + 1 ∈ twoGenSemigroup p q then 1 else 0) -
        (if j ∈ twoGenSemigroup p q then 1 else 0)

/-- Unfolded definition of `PaperLib.KnotTheory.semigroupJump`. -/
theorem semigroupJump_def (p q j : ℕ) :
    semigroupJump p q j =
      if j = 0 then 1
      else (if j ∈ twoGenSemigroup p q then 1 else 0) -
        (if j - 1 ∈ twoGenSemigroup p q then 1 else 0) := by
  cases j <;> rfl

/-- Base evaluation `semigroupJump p q 0 = 1`. -/
@[simp, grind =] theorem semigroupJump_zero (p q : ℕ) : semigroupJump p q 0 = 1 := rfl

/-- Step evaluation `semigroupJump p q (j + 1) = 1_{j + 1 ∈ S} - 1_{j ∈ S}`. -/
@[simp, grind =] theorem semigroupJump_succ (p q j : ℕ) :
    semigroupJump p q (j + 1) =
      (if j + 1 ∈ twoGenSemigroup p q then 1 else 0) -
        (if j ∈ twoGenSemigroup p q then 1 else 0) := rfl

/-- Symmetry in generators: `semigroupJump p q j = semigroupJump q p j`. -/
theorem semigroupJump_comm (p q j : ℕ) : semigroupJump p q j = semigroupJump q p j := by
  cases j with
  | zero => rfl
  | succ j => simp only [semigroupJump_succ, twoGenSemigroup_comm p q]

/-- For coprime `p, q ≥ 2`, `semigroupJump p q (2 * torusGenus p q) = 1`. -/
theorem semigroupJump_two_mul_torusGenus {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) : semigroupJump p q (2 * torusGenus p q) = 1 := by
  have hF := frobeniusNumber_add_one_eq_two_mul_torusGenus hp hq hcop
  rw [← hF, semigroupJump_succ]
  have hmem : frobeniusNumber p q + 1 ∈ twoGenSemigroup p q :=
    mem_twoGenSemigroup_of_gt_frobenius hp hq hcop (Nat.lt_succ_self _)
  have hnot : frobeniusNumber p q ∉ twoGenSemigroup p q :=
    not_mem_twoGenSemigroup_frobenius hp hq hcop
  simp [hmem, hnot]

/-- Palindrome symmetry of `semigroupJump`: for coprime `p, q ≥ 2` and `j ≤ 2 * torusGenus p q`,
`semigroupJump p q (2 * torusGenus p q - j) = semigroupJump p q j`. -/
theorem semigroupJump_symm {p q j : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (hj : j ≤ 2 * torusGenus p q) :
    semigroupJump p q (2 * torusGenus p q - j) = semigroupJump p q j := by
  have hF := frobeniusNumber_add_one_eq_two_mul_torusGenus hp hq hcop
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [semigroupJump_two_mul_torusGenus hp hq hcop]
  rcases eq_or_lt_of_le hj with rfl | hjlt
  · simp [semigroupJump_two_mul_torusGenus hp hq hcop]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * torusGenus p q - j ≠ 0 by omega)
  rw [hk, hm, semigroupJump_succ, semigroupJump_succ]
  have hk_eq : k = frobeniusNumber p q - (m + 1) := by omega
  have hk1_eq : k + 1 = frobeniusNumber p q - m := by omega
  have hm_le : m ≤ frobeniusNumber p q := by omega
  have hm1_le : m + 1 ≤ frobeniusNumber p q := by omega
  rw [hk1_eq, hk_eq]
  have h1 := mem_twoGenSemigroup_iff_not_mem_sub hp hq hcop hm_le
  have h2 := mem_twoGenSemigroup_iff_not_mem_sub hp hq hcop hm1_le
  by_cases hma : m ∈ twoGenSemigroup p q <;> by_cases hmb : m + 1 ∈ twoGenSemigroup p q
  · simp [h1.mp hma, h2.mp hmb, hma, hmb]
  · have hnot2 : frobeniusNumber p q - (m + 1) ∈ twoGenSemigroup p q := by
      by_contra hc; exact hmb (h2.mpr hc)
    simp [h1.mp hma, hnot2, hma, hmb]
  · have hnot1 : frobeniusNumber p q - m ∈ twoGenSemigroup p q := by
      by_contra hc; exact hma (h1.mpr hc)
    simp [hnot1, h2.mp hmb, hma, hmb]
  · have hnot1 : frobeniusNumber p q - m ∈ twoGenSemigroup p q := by
      by_contra hc; exact hma (h1.mpr hc)
    have hnot2 : frobeniusNumber p q - (m + 1) ∈ twoGenSemigroup p q := by
      by_contra hc; exact hmb (h2.mpr hc)
    simp [hnot1, hnot2, hma, hmb]

/-- For coprime `p, q ≥ 2`, the middle jump `semigroupJump p q (torusGenus p q)` is nonzero
(`±1`), reflecting Sylvester complementarity between `g` and `g - 1 = F - g`. -/
theorem semigroupJump_torusGenus_ne_zero {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) : semigroupJump p q (torusGenus p q) ≠ 0 := by
  have hF := frobeniusNumber_add_one_eq_two_mul_torusGenus hp hq hcop
  obtain ⟨g', hg'⟩ := Nat.exists_eq_succ_of_ne_zero (show torusGenus p q ≠ 0 by omega)
  rw [hg', semigroupJump_succ]
  have hsub : frobeniusNumber p q - g' = g' + 1 := by omega
  have hsymm := mem_twoGenSemigroup_iff_not_mem_sub hp hq hcop (show g' ≤ frobeniusNumber p q by
    omega)
  rw [hsub] at hsymm
  by_cases hg'S : g' ∈ twoGenSemigroup p q
  · simp [hg'S, hsymm.mp hg'S]
  · have hg1S : g' + 1 ∈ twoGenSemigroup p q := by by_contra hc; exact hg'S (hsymm.mpr hc)
    simp [hg'S, hg1S]

private lemma mul_mod_injOn_semigroup {p q : ℕ} (hcop : Nat.Coprime p q) :
    Set.InjOn (fun j ↦ p * j % q) (Finset.range q) := by
  intro j₁ hj₁ j₂ hj₂ heq
  have hlt1 := Finset.mem_range.mp hj₁
  have hlt2 := Finset.mem_range.mp hj₂
  have hmod_dvd : ∀ {a b : ℕ}, a ≤ b → p * a % q = p * b % q → q ∣ b - a := by
    intro a b _ hmeq
    have hdvd : q ∣ p * (b - a) := by
      refine ⟨p * b / q - p * a / q, ?_⟩
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      have h1 := Nat.div_add_mod (p * a) q
      have h2 := Nat.div_add_mod (p * b) q
      omega
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  rcases le_total j₁ j₂ with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
    exact absurd (Nat.le_of_dvd (by omega) (hmod_dvd hle heq)) (by omega)
  · rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
    exact absurd (Nat.le_of_dvd (by omega) (hmod_dvd hle heq.symm)) (by omega)

private lemma apery_gap_sum {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    (∑ j ∈ Finset.range q,
      ∑ k ∈ Finset.range (p * j / q), (T (((p * j % q + q * k : ℕ) : ℤ)) : ℤ[T;T⁻¹])) =
      ∑ m ∈ (Finset.range (2 * torusGenus p q)).filter (· ∉ twoGenSemigroup p q),
        (T (m : ℤ) : ℤ[T;T⁻¹]) := by
  have hF := frobeniusNumber_add_one_eq_two_mul_torusGenus hp hq hcop
  have hsigma : (∑ j ∈ Finset.range q,
      ∑ k ∈ Finset.range (p * j / q), (T (((p * j % q + q * k : ℕ) : ℤ)) : ℤ[T;T⁻¹])) =
      ∑ x ∈ (Finset.range q).sigma (fun j ↦ Finset.range (p * j / q)),
        (T (((p * x.1 % q + q * x.2 : ℕ) : ℤ)) : ℤ[T;T⁻¹]) :=
    (Finset.sum_sigma (Finset.range q) (fun j ↦ Finset.range (p * j / q))
      (fun x ↦ (T (((p * x.1 % q + q * x.2 : ℕ) : ℤ)) : ℤ[T;T⁻¹]))).symm
  rw [hsigma]
  have himg_surj : ∀ m : ℕ, ∃ j ∈ Finset.range q, p * j % q = m % q := fun m ↦ by
    have himg : (Finset.range q).image (fun j ↦ p * j % q) = Finset.range q :=
      Finset.eq_of_subset_of_card_le
        (fun r hr ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
          exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (by rw [Finset.card_image_of_injOn (mul_mod_injOn_semigroup hcop)])
    have hm_mem : m % q ∈ (Finset.range q).image (fun j ↦ p * j % q) := by
      rw [himg]
      exact Finset.mem_range.mpr (Nat.mod_lt m (by omega))
    exact Finset.mem_image.mp hm_mem
  refine Finset.sum_nbij' (fun x ↦ p * x.1 % q + q * x.2)
    (fun m ↦ ⟨Classical.choose (himg_surj m), m / q⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    obtain ⟨hj, hk⟩ := hx
    have hnot : p * x.1 % q + q * x.2 ∉ twoGenSemigroup p q := by
      intro hmem
      obtain ⟨a, b, hab⟩ := (mem_twoGenSemigroup_iff p q _).mp hmem
      have hmod : p * (a % q) % q = p * x.1 % q := by
        have h1 : (a * p + b * q) % q = (a * p) % q := by rw [Nat.add_mul_mod_self_right]
        have h2 : (p * x.1 % q + q * x.2) % q = p * x.1 % q := by
          rw [mul_comm q x.2, Nat.add_mul_mod_self_right, Nat.mod_mod]
        have h3 : (a * p) % q = p * (a % q) % q := by
          rw [mul_comm a p, Nat.mul_mod_mod]
        rw [← h3, ← h1, hab, h2]
      have haq : a % q = x.1 := mul_mod_injOn_semigroup hcop
        (Finset.mem_range.mpr (Nat.mod_lt a (by omega))) (Finset.mem_range.mpr hj) hmod
      have hle_a : x.1 ≤ a := haq ▸ Nat.mod_le a q
      have hmul : x.1 * p ≤ a * p + b * q :=
        le_trans (Nat.mul_le_mul_right p hle_a) (Nat.le_add_right _ _)
      have hdiv := Nat.div_add_mod (p * x.1) q
      have hlt_m : p * x.1 % q + q * x.2 < x.1 * p := by
        have hk1 : q * (x.2 + 1) ≤ q * (p * x.1 / q) := Nat.mul_le_mul_left q (by omega)
        nlinarith [Nat.mod_lt (p * x.1) (by omega : 0 < q)]
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hnot⟩
    by_contra hge
    exact hnot (mem_twoGenSemigroup_of_gt_frobenius hp hq hcop (by omega))
  · intro m hm
    obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hm
    set j := Classical.choose (himg_surj m)
    have hj_spec : j ∈ Finset.range q ∧ p * j % q = m % q := Classical.choose_spec (himg_surj m)
    refine Finset.mem_sigma.mpr ⟨hj_spec.1, Finset.mem_range.mpr ?_⟩
    dsimp only
    by_contra hge
    have hdiv_le : p * j / q ≤ m / q := Nat.le_of_not_lt hge
    apply hnot
    rw [mem_twoGenSemigroup_iff]
    refine ⟨j, m / q - p * j / q, ?_⟩
    have h1 := Nat.div_add_mod m q
    have h2 := Nat.div_add_mod (p * j) q
    rw [Nat.mul_sub_right_distrib, mul_comm j p, mul_comm (m / q) q, mul_comm (p * j / q) q]
    have hle_mul : q * (p * j / q) ≤ q * (m / q) := Nat.mul_le_mul_left q hdiv_le
    omega
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    obtain ⟨hj, _⟩ := hx
    set m := p * x.1 % q + q * x.2
    have hspec := Classical.choose_spec (himg_surj m)
    have hm_mod : m % q = p * x.1 % q := by
      simp only [m, mul_comm q x.2, Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hj_eq : Classical.choose (himg_surj m) = x.1 :=
      mul_mod_injOn_semigroup hcop hspec.1 (Finset.mem_range.mpr hj) (hspec.2.trans hm_mod)
    have hk_eq : m / q = x.2 := by
      simp only [m]
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < q),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), zero_add]
    exact Sigma.ext hj_eq (heq_of_eq hk_eq)
  · intro m _
    have hspec := Classical.choose_spec (himg_surj m)
    rw [hspec.2, add_comm, Nat.div_add_mod]

private lemma sum_semigroupJump_eq_one_add_gaps {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    (∑ j ∈ Finset.range (2 * torusGenus p q + 1),
      C (semigroupJump p q j) * (T (j : ℤ) : ℤ[T;T⁻¹])) =
      1 + (T 1 - 1) *
        ∑ m ∈ (Finset.range (2 * torusGenus p q)).filter (· ∉ twoGenSemigroup p q),
          (T (m : ℤ) : ℤ[T;T⁻¹]) := by
  set N := 2 * torusGenus p q
  have hF := frobeniusNumber_add_one_eq_two_mul_torusGenus hp hq hcop
  have hN_mem : N ∈ twoGenSemigroup p q :=
    mem_twoGenSemigroup_of_gt_frobenius hp hq hcop (by omega)
  have h0_mem : 0 ∈ twoGenSemigroup p q := zero_mem _
  let ind : ℕ → ℤ[T;T⁻¹] := fun j ↦ if j ∈ twoGenSemigroup p q then T (j : ℤ) else 0
  have hind_jump : ∀ j : ℕ,
      C (semigroupJump p q (j + 1)) * (T ((j + 1 : ℕ) : ℤ) : ℤ[T;T⁻¹]) =
        ind (j + 1) - T 1 * ind j := fun j ↦ by
    simp only [semigroupJump_succ, ind, map_sub, sub_mul]
    have hT : (T 1 : ℤ[T;T⁻¹]) * T (j : ℤ) = T ((j + 1 : ℕ) : ℤ) := by
      rw [← T_add]; congr 1; push_cast; ring
    by_cases h1 : j + 1 ∈ twoGenSemigroup p q <;> by_cases h0 : j ∈ twoGenSemigroup p q <;>
      simp [h1, h0, hT]
  have hsum_step :
      (∑ j ∈ Finset.range (N + 1), C (semigroupJump p q j) * (T (j : ℤ) : ℤ[T;T⁻¹])) =
        1 + (∑ j ∈ Finset.range N, ind (j + 1)) - T 1 * ∑ j ∈ Finset.range N, ind j := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, semigroupJump_zero, map_one, T_zero, one_mul, hind_jump,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    abel
  have hshift : (∑ j ∈ Finset.range N, ind (j + 1)) + ind 0 =
      (∑ j ∈ Finset.range N, ind j) + ind N :=
    (Finset.sum_range_succ' ind N).symm.trans (Finset.sum_range_succ ind N)
  have hind0 : ind 0 = 1 := by simp [ind, h0_mem]
  have hindN : ind N = T (N : ℤ) := by simp [ind, hN_mem]
  have hsum_all : (∑ j ∈ Finset.range N, ind j) +
      (∑ m ∈ (Finset.range N).filter (· ∉ twoGenSemigroup p q),
        (T (m : ℤ) : ℤ[T;T⁻¹])) =
      ∑ j ∈ Finset.range N, (T (j : ℤ) : ℤ[T;T⁻¹]) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ twoGenSemigroup p q <;> simp [ind, hj]
  have hgeom : (T 1 - 1 : ℤ[T;T⁻¹]) * ∑ j ∈ Finset.range N, T (j : ℤ) =
      T (N : ℤ) - 1 := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← T_add,
        show (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      abel
  have hshift' : (∑ j ∈ Finset.range N, ind (j + 1)) =
      (∑ j ∈ Finset.range N, ind j) + T (N : ℤ) - 1 := by
    rw [hind0, hindN] at hshift
    exact eq_sub_of_add_eq hshift
  rw [hsum_step, hshift']
  have hsub_ind : (∑ j ∈ Finset.range N, ind j) =
      (∑ j ∈ Finset.range N, (T (j : ℤ) : ℤ[T;T⁻¹])) -
        ∑ m ∈ (Finset.range N).filter (· ∉ twoGenSemigroup p q),
          (T (m : ℤ) : ℤ[T;T⁻¹]) :=
    eq_sub_of_add_eq hsum_all
  calc
    1 + ((∑ j ∈ Finset.range N, ind j) + T (N : ℤ) - 1) -
        T 1 * ∑ j ∈ Finset.range N, ind j
      = T (N : ℤ) - (T 1 - 1) * ∑ j ∈ Finset.range N, ind j := by ring
    _ = T (N : ℤ) - (T 1 - 1) * ∑ j ∈ Finset.range N, T (j : ℤ) +
          (T 1 - 1) *
            ∑ m ∈ (Finset.range N).filter (· ∉ twoGenSemigroup p q), T (m : ℤ) := by
      rw [hsub_ind, mul_sub]; ring
    _ = 1 + (T 1 - 1) *
          ∑ m ∈ (Finset.range N).filter (· ∉ twoGenSemigroup p q), T (m : ℤ) := by
      rw [hgeom]; ring

/-- Exact semigroup-jump expansion of the symmetrized `(p, q)`-torus Alexander Laurent polynomial
for coprime `p, q ≥ 2`. -/
theorem torusAlexanderPoly_eq_sum_semigroupJump {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    torusAlexanderPoly p q =
      ∑ j ∈ Finset.range (2 * torusGenus p q + 1),
        C (semigroupJump p q j) * T ((j : ℤ) - (torusGenus p q : ℤ)) := by
  rw [torusAlexanderPoly_def, ← torusGenus_eq_cableGenus, apery_gap_sum hp hq hcop,
    ← sum_semigroupJump_eq_one_add_gaps hp hq hcop, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    T (-(torusGenus p q : ℤ)) * (C (semigroupJump p q j) * T (j : ℤ))
      = C (semigroupJump p q j) * (T (-(torusGenus p q : ℤ)) * T (j : ℤ)) := by ring
    _ = C (semigroupJump p q j) * T ((j : ℤ) - (torusGenus p q : ℤ)) := by
      rw [← T_add]; congr 2; ring

/-- Exact coefficient formula for `torusAlexanderPoly p q` for coprime `p, q ≥ 2`. -/
theorem coeff_torusAlexanderPoly {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (m : ℤ) :
    (torusAlexanderPoly p q).coeff m =
      if -(torusGenus p q : ℤ) ≤ m ∧ m ≤ (torusGenus p q : ℤ) then
        semigroupJump p q (m + (torusGenus p q : ℤ)).toNat
      else 0 := by
  rw [torusAlexanderPoly_eq_sum_semigroupJump hp hq hcop, AddMonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom m) _ = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : -(torusGenus p q : ℤ) ≤ m ∧ m ≤ (torusGenus p q : ℤ)
  · simp only [hm]
    rw [Finset.sum_eq_single (m + (torusGenus p q : ℤ)).toNat]
    · have hcast : (((m + (torusGenus p q : ℤ)).toNat : ℕ) : ℤ) =
          m + (torusGenus p q : ℤ) := Int.toNat_of_nonneg (by omega)
      simp [hcast]
    · intro j _ hne
      have : (j : ℤ) - (torusGenus p q : ℤ) ≠ m := fun h ↦ hne (by omega)
      simp [this]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    have : (j : ℤ) - (torusGenus p q : ℤ) ≠ m := fun h ↦ hm ⟨by omega, by omega⟩
    simp [this]

/-- Reciprocal symmetry of the symmetrized `(p, q)`-torus Alexander polynomial for coprime
`p, q ≥ 2`. -/
theorem invert_torusAlexanderPoly {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) : invert (torusAlexanderPoly p q) = torusAlexanderPoly p q := by
  ext m
  rw [invert_apply, coeff_torusAlexanderPoly hp hq hcop, coeff_torusAlexanderPoly hp hq hcop]
  by_cases hm : -(torusGenus p q : ℤ) ≤ m ∧ m ≤ (torusGenus p q : ℤ)
  · have hnm : -(torusGenus p q : ℤ) ≤ -m ∧ -m ≤ (torusGenus p q : ℤ) :=
      ⟨by omega, by omega⟩
    simp only [hm, hnm]
    have hsub : (-m + (torusGenus p q : ℤ)).toNat =
        2 * torusGenus p q - (m + (torusGenus p q : ℤ)).toNat := by omega
    rw [hsub, semigroupJump_symm hp hq hcop (by omega)]
  · have hnm : ¬ (-(torusGenus p q : ℤ) ≤ -m ∧ -m ≤ (torusGenus p q : ℤ)) := fun h ↦
      hm ⟨by omega, by omega⟩
    simp only [hm, hnm, ↓reduceIte]

/-! ### 3. L-Space Signed Exponents, Gap Sequences, and Sharp Torus Gaps -/

/-- Full symmetric signed exponent list `[e_0, ..., e_r, -e_{r-1}, ..., -e_0]` associated to a
half-exponent list `E = [e_0, ..., e_r] : List ℕ`. -/
@[expose] def lspaceFullExponents (E : List ℕ) : List ℤ :=
  E.map (fun n : ℕ ↦ (n : ℤ)) ++ E.dropLast.reverse.map (fun n : ℕ ↦ -(n : ℤ))

/-- Unfolded definition of `PaperLib.KnotTheory.lspaceFullExponents`. -/
theorem lspaceFullExponents_def (E : List ℕ) :
    lspaceFullExponents E =
      E.map (fun n : ℕ ↦ (n : ℤ)) ++
        E.dropLast.reverse.map (fun n : ℕ ↦ -(n : ℤ)) := rfl

/-- Empty half-exponent list gives empty full exponent list. -/
@[simp, grind =] theorem lspaceFullExponents_nil : lspaceFullExponents [] = [] := rfl

/-- Singleton half-exponent list `[n]` gives `[(n : ℤ)]`. -/
@[simp, grind =] theorem lspaceFullExponents_singleton (n : ℕ) :
    lspaceFullExponents [n] = [(n : ℤ)] := rfl

/-- Length of `lspaceFullExponents E` for a nonempty list `E`. -/
theorem lspaceFullExponents_length {E : List ℕ} (hE : E ≠ []) :
    (lspaceFullExponents E).length = 2 * E.length - 1 := by
  rw [lspaceFullExponents, List.length_append, List.length_map, List.length_map,
    List.length_reverse, List.length_dropLast]
  have hpos : 1 ≤ E.length := List.length_pos_iff.mpr hE
  omega

/-- For an L-space exponent sequence `E`, `lspaceFullExponents E` is strictly decreasing. -/
theorem lspaceFullExponents_pairwise {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    (lspaceFullExponents E).Pairwise (· > ·) := by
  obtain ⟨hne, _, hlast, hpw⟩ := hE
  have hsplit : E = E.dropLast ++ [0] := by
    have h1 := List.dropLast_append_getLast hne
    have h2 : E.getLast hne = 0 := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this
      exact Option.some.inj this.symm
    rw [h2] at h1
    exact h1.symm
  have hpw_drop : E.dropLast.Pairwise (· > ·) := by
    rw [hsplit] at hpw
    exact (List.pairwise_append.mp hpw).1
  have hpos_drop : ∀ x ∈ E.dropLast, 0 < x := by
    rw [hsplit] at hpw
    intro x hx
    exact (List.pairwise_append.mp hpw).2.2 x hx 0 List.mem_cons_self
  rw [lspaceFullExponents, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr (hpw.imp fun h ↦ Int.ofNat_lt.mpr h)
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact hpw_drop.imp fun h ↦ by omega
  · intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have hy_pos := hpos_drop y (List.mem_reverse.mp hy)
    omega

/-- Negation-reversal symmetry of `lspaceFullExponents E` for an L-space exponent sequence `E`. -/
theorem lspaceFullExponents_reverse {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    (lspaceFullExponents E).reverse = (lspaceFullExponents E).map (-·) := by
  obtain ⟨hne, _, hlast, _⟩ := hE
  have hsplit : E = E.dropLast ++ [0] := by
    have h1 := List.dropLast_append_getLast hne
    have h2 : E.getLast hne = 0 := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this
      exact Option.some.inj this.symm
    rw [h2] at h1
    exact h1.symm
  set D := E.dropLast
  have hD : E = D ++ [0] := hsplit
  have hD_drop : (D ++ [0]).dropLast = D := by simp
  rw [hD, lspaceFullExponents, hD_drop]
  simp only [List.map_append, List.map_cons, List.map_nil, Nat.cast_zero, List.reverse_append,
    List.reverse_cons, List.nil_append, List.map_reverse, List.reverse_reverse, List.map_map,
    Function.comp_def, neg_zero, neg_neg, List.append_assoc, List.cons_append]

private def listGapDiffs (L : List ℤ) : List ℕ :=
  L.zipWith (fun a b ↦ (a - b).toNat) L.tail

private lemma listGapDiffs_nil : listGapDiffs [] = [] := rfl

private lemma listGapDiffs_singleton (a : ℤ) : listGapDiffs [a] = [] := rfl

private lemma listGapDiffs_cons_cons (a b : ℤ) (rest : List ℤ) :
    listGapDiffs (a :: b :: rest) = (a - b).toNat :: listGapDiffs (b :: rest) := rfl

private lemma listGapDiffs_length (L : List ℤ) : (listGapDiffs L).length = L.length - 1 := by
  cases L <;> simp [listGapDiffs]

private lemma listGapDiffs_append_singleton :
    ∀ (L : List ℤ) (a b : ℤ),
      listGapDiffs ((L ++ [a]) ++ [b]) = listGapDiffs (L ++ [a]) ++ [(a - b).toNat]
  | [], a, b => rfl
  | [x], a, b => rfl
  | x :: y :: rest, a, b => by
    change (x - y).toNat :: listGapDiffs ((y :: rest ++ [a]) ++ [b]) =
      (x - y).toNat :: (listGapDiffs (y :: rest ++ [a]) ++ [(a - b).toNat])
    rw [listGapDiffs_append_singleton (y :: rest) a b]

private lemma listGapDiffs_reverse_map_neg :
    ∀ L : List ℤ, listGapDiffs (L.reverse.map (-·)) = (listGapDiffs L).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := listGapDiffs_reverse_map_neg (b :: rest)
    rw [listGapDiffs_cons_cons, List.reverse_cons (a := (a - b).toNat), ← ih]
    have hsplit : (a :: b :: rest).reverse.map (-·) =
        ((rest.reverse.map (-·) ++ [-b]) ++ [-a]) := by
      simp [List.reverse_cons, List.map_append]
    rw [hsplit, listGapDiffs_append_singleton]
    have heq : (b :: rest).reverse.map (-·) = rest.reverse.map (-·) ++ [-b] := by
      simp [List.reverse_cons, List.map_append]
    rw [heq, show (-b - -a).toNat = (a - b).toNat by omega]

private lemma one_le_of_mem_listGapDiffs :
    ∀ {L : List ℤ}, L.Pairwise (· > ·) → ∀ d ∈ listGapDiffs L, 1 ≤ d
  | [], _, _, hd => by simp [listGapDiffs_nil] at hd
  | [_], _, _, hd => by simp [listGapDiffs_singleton] at hd
  | a :: b :: rest, hpw, d, hd => by
    rw [listGapDiffs_cons_cons] at hd
    obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hd with rfl | hmem
    · have hab : a > b := hgt b List.mem_cons_self
      omega
    · exact one_le_of_mem_listGapDiffs hpw' d hmem

private lemma listGapDiffs_sum :
    ∀ {L : List ℤ} {a z : ℤ},
      L.Pairwise (· > ·) → L.head? = some a → L.getLast? = some z →
      ((listGapDiffs L).sum : ℤ) = a - z
  | [], _, _, _, hhead, _ => by simp at hhead
  | [x], a, z, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    simp [listGapDiffs_singleton]
  | x :: y :: rest, a, z, hpw, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
    have hxy : x > y := hgt y List.mem_cons_self
    have hlast' : (y :: rest).getLast? = some z := by simpa using hlast
    have ih := listGapDiffs_sum hpw' rfl hlast'
    rw [listGapDiffs_cons_cons, List.sum_cons, Nat.cast_add, ih,
      Int.toNat_of_nonneg (by omega)]
    ring

/-- Gap sequence `k_j = e_{j - 1} - e_j` of consecutive differences of `lspaceFullExponents E`. -/
@[expose] def lspaceGapSeq (E : List ℕ) : List ℕ :=
  (lspaceFullExponents E).zipWith (fun a b ↦ (a - b).toNat) (lspaceFullExponents E).tail

/-- Unfolded definition of `PaperLib.KnotTheory.lspaceGapSeq`. -/
theorem lspaceGapSeq_def (E : List ℕ) :
    lspaceGapSeq E = (lspaceFullExponents E).zipWith (fun a b ↦ (a - b).toNat)
      (lspaceFullExponents E).tail := rfl

private lemma lspaceGapSeq_eq_listGapDiffs (E : List ℕ) :
    lspaceGapSeq E = listGapDiffs (lspaceFullExponents E) := rfl

/-- Empty half-exponent list has empty gap sequence. -/
@[simp, grind =] theorem lspaceGapSeq_nil : lspaceGapSeq [] = [] := rfl

/-- Singleton half-exponent list `[n]` has empty gap sequence. -/
@[simp, grind =] theorem lspaceGapSeq_singleton (n : ℕ) : lspaceGapSeq [n] = [] := rfl

/-- Length of `lspaceGapSeq E`: `(lspaceGapSeq E).length = 2 * (E.length - 1)`. -/
@[simp, grind =] theorem lspaceGapSeq_length (E : List ℕ) :
    (lspaceGapSeq E).length = 2 * (E.length - 1) := by
  rcases eq_or_ne E [] with rfl | hne
  · simp
  · rw [lspaceGapSeq_eq_listGapDiffs, listGapDiffs_length, lspaceFullExponents_length hne]
    have hpos : 1 ≤ E.length := List.length_pos_iff.mpr hne
    omega

/-- Palindromicity of `lspaceGapSeq E` for every L-space exponent sequence `E`. -/
theorem lspaceGapSeq_reverse {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    (lspaceGapSeq E).reverse = lspaceGapSeq E := by
  rw [lspaceGapSeq_eq_listGapDiffs, ← listGapDiffs_reverse_map_neg,
    lspaceFullExponents_reverse hE, List.map_map]
  simp

/-- Every gap in `lspaceGapSeq E` for an L-space exponent sequence `E` is at least `1`. -/
theorem one_le_of_mem_lspaceGapSeq {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E)
    {d : ℕ} (hd : d ∈ lspaceGapSeq E) : 1 ≤ d :=
  one_le_of_mem_listGapDiffs (lspaceFullExponents_pairwise hE) d
    (lspaceGapSeq_eq_listGapDiffs E ▸ hd)

/-- The gaps of an L-space exponent sequence `E` of genus `g` sum to `2 * g`. -/
theorem lspaceGapSeq_sum {g : ℕ} {E : List ℕ} (hE : IsLSpaceExponentSeq g E) :
    (lspaceGapSeq E).sum = 2 * g := by
  obtain ⟨hne, hhead, hlast, hpw⟩ := hE
  obtain ⟨a, bs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  have hE' : IsLSpaceExponentSeq a (a :: bs) := ⟨hne, rfl, hlast, hpw⟩
  have hhead_full : (lspaceFullExponents (a :: bs)).head? = some (a : ℤ) := by
    simp [lspaceFullExponents]
  have hlast_full : (lspaceFullExponents (a :: bs)).getLast? = some (-(a : ℤ)) := by
    rw [← List.head?_reverse, lspaceFullExponents_reverse hE', List.head?_map, hhead_full]
    rfl
  have hsum := listGapDiffs_sum (lspaceFullExponents_pairwise hE') hhead_full hlast_full
  rw [← lspaceGapSeq_eq_listGapDiffs] at hsum
  omega

/-- Half-exponent sequence `E_{p, q} ⊆ [g, g - 1, ..., 0]` of the `(p, q)`-torus knot, consisting
of all nonnegative exponents `k ≤ torusGenus p q` with nonzero jump
`semigroupJump p q (torusGenus p q + k) ≠ 0`. -/
@[expose] def torusHalfExponentSeq (p q : ℕ) : List ℕ :=
  (List.range (torusGenus p q + 1)).reverse.filter
    fun k ↦ decide (semigroupJump p q (torusGenus p q + k) ≠ 0)

/-- Unfolded definition of `PaperLib.KnotTheory.torusHalfExponentSeq`. -/
theorem torusHalfExponentSeq_def (p q : ℕ) :
    torusHalfExponentSeq p q =
      (List.range (torusGenus p q + 1)).reverse.filter
        fun k ↦ decide (semigroupJump p q (torusGenus p q + k) ≠ 0) := rfl

/-- Symmetry in generators: `torusHalfExponentSeq p q = torusHalfExponentSeq q p`. -/
theorem torusHalfExponentSeq_comm (p q : ℕ) :
    torusHalfExponentSeq p q = torusHalfExponentSeq q p := by
  simp only [torusHalfExponentSeq, torusGenus_comm p q, semigroupJump_comm p q]

/-- Gap sequence of the `(p, q)`-torus Alexander polynomial. -/
@[expose] def torusGapSeq (p q : ℕ) : List ℕ :=
  lspaceGapSeq (torusHalfExponentSeq p q)

/-- Unfolded definition of `PaperLib.KnotTheory.torusGapSeq`. -/
theorem torusGapSeq_def (p q : ℕ) :
    torusGapSeq p q = lspaceGapSeq (torusHalfExponentSeq p q) := rfl

/-- Symmetry in generators: `torusGapSeq p q = torusGapSeq q p`. -/
theorem torusGapSeq_comm (p q : ℕ) : torusGapSeq p q = torusGapSeq q p := by
  rw [torusGapSeq, torusGapSeq, torusHalfExponentSeq_comm]

/-- For coprime `p, q ≥ 2`, `torusHalfExponentSeq p q` is an L-space exponent sequence of genus
`torusGenus p q`. -/
theorem isLSpaceExponentSeq_torusHalfExponentSeq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    IsLSpaceExponentSeq (torusGenus p q) (torusHalfExponentSeq p q) := by
  set g := torusGenus p q
  have hg_ne : semigroupJump p q (g + g) ≠ 0 := by
    rw [← two_mul, semigroupJump_two_mul_torusGenus hp hq hcop]
    exact one_ne_zero
  have hg_true : decide (semigroupJump p q (g + g) ≠ 0) = true := decide_eq_true hg_ne
  have h0_true : decide (semigroupJump p q (g + 0) ≠ 0) = true :=
    decide_eq_true (by simpa using semigroupJump_torusGenus_ne_zero hp hq hcop)
  have hhead : (torusHalfExponentSeq p q).head? = some g := by
    rw [torusHalfExponentSeq, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.filter_cons, hg_true]
    rfl
  have hne : torusHalfExponentSeq p q ≠ [] := by
    intro h; rw [h] at hhead; simp at hhead
  have hlast : (torusHalfExponentSeq p q).getLast? = some 0 := by
    rw [torusHalfExponentSeq, List.range_succ_eq_map, List.reverse_cons, List.filter_append,
      List.filter_cons, List.filter_nil, h0_true]
    simp
  have hpw : (torusHalfExponentSeq p q).Pairwise (· > ·) :=
    (List.pairwise_reverse.mpr List.pairwise_lt_range).filter _
  exact (isLSpaceExponentSeq_iff g (torusHalfExponentSeq p q)).mpr ⟨hne, hhead, hlast, hpw⟩

private lemma torusHalf_ind_poly {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        C (semigroupJump p q (torusGenus p q + k)) *
          (if k = 0 then (1 : ℤ[T;T⁻¹]) else T (k : ℤ) + T (-(k : ℤ)))) =
        (if torusGenus p q + n ∈ twoGenSemigroup p q then (1 : ℤ[T;T⁻¹]) else -1) *
          lspaceAlexanderPoly ((List.range (n + 1)).reverse.filter
            fun k ↦ decide (semigroupJump p q (torusGenus p q + k) ≠ 0)) := by
  set g := torusGenus p q
  have hg_pos : 1 ≤ g := by
    have h2 := two_mul_torusGenus (by omega) (by omega) hcop
    have hprod : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have h0_ne : semigroupJump p q g ≠ 0 := semigroupJump_torusGenus_ne_zero hp hq hcop
  intro n
  induction n with
  | zero =>
    obtain ⟨g', hg'⟩ := Nat.exists_eq_succ_of_ne_zero (show g ≠ 0 by omega)
    have hj : semigroupJump p q g = if g ∈ twoGenSemigroup p q then 1 else -1 := by
      rw [hg', semigroupJump_succ] at h0_ne ⊢
      by_cases h1 : g' + 1 ∈ twoGenSemigroup p q <;> by_cases h2 : g' ∈ twoGenSemigroup p q <;>
        simp_all
    have hdec0 : decide (semigroupJump p q (g + 0) ≠ 0) = true :=
      decide_eq_true (by simpa using h0_ne)
    rw [Finset.sum_range_one, List.range_one, List.reverse_singleton, List.filter_cons,
      List.filter_nil, hdec0]
    simp only [↓reduceIte, mul_one, add_zero, lspaceAlexanderPoly_singleton, hj]
    split_ifs <;> simp
  | succ m ih =>
    have hE_ne : ((List.range (m + 1)).reverse.filter
        fun k ↦ decide (semigroupJump p q (g + k) ≠ 0)) ≠ [] := by
      intro hempty
      have hmem0 : 0 ∈ (List.range (m + 1)).reverse.filter
          fun k ↦ decide (semigroupJump p q (g + k) ≠ 0) :=
        List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr (Nat.succ_pos m)),
          by simpa using h0_ne⟩
      rw [hempty] at hmem0
      simp at hmem0
    rw [Finset.sum_range_succ, ih, List.range_succ (n := m + 1), List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.filter_cons]
    have hsucc : g + (m + 1) = (g + m) + 1 := by omega
    rw [hsucc, semigroupJump_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases h1 : g + m + 1 ∈ twoGenSemigroup p q <;> by_cases h0 : g + m ∈ twoGenSemigroup p q
    · simp [h1, h0]
    · simp only [h1, h0, ↓reduceIte, sub_zero, ne_eq, one_ne_zero, not_false_eq_true,
        decide_true, map_one, one_mul, neg_mul]
      rw [lspaceAlexanderPoly_cons_of_ne_nil (m + 1) hE_ne]
      ring
    · simp only [h1, h0, ↓reduceIte, zero_sub, ne_eq, neg_eq_zero, one_ne_zero,
        not_false_eq_true, decide_true, map_neg, map_one, neg_mul, one_mul]
      rw [lspaceAlexanderPoly_cons_of_ne_nil (m + 1) hE_ne]
      ring
    · simp [h1, h0]

/-- For coprime `p, q ≥ 2`, the symmetrized L-space Alexander polynomial of
`torusHalfExponentSeq p q` equals `torusAlexanderPoly p q`. -/
theorem lspaceAlexanderPoly_torusHalfExponentSeq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    lspaceAlexanderPoly (torusHalfExponentSeq p q) = torusAlexanderPoly p q := by
  set g := torusGenus p q
  have hF := frobeniusNumber_add_one_eq_two_mul_torusGenus hp hq hcop
  have h2g_mem : torusGenus p q + g ∈ twoGenSemigroup p q :=
    mem_twoGenSemigroup_of_gt_frobenius hp hq hcop (by omega)
  have hind := torusHalf_ind_poly hp hq hcop g
  simp only [h2g_mem, ↓reduceIte, one_mul] at hind
  rw [torusHalfExponentSeq, ← hind, torusAlexanderPoly_eq_sum_semigroupJump hp hq hcop]
  have hsplit : (∑ j ∈ Finset.range (2 * g + 1),
      C (semigroupJump p q j) * (T ((j : ℤ) - g) : ℤ[T;T⁻¹])) =
      (∑ j ∈ Finset.range g, C (semigroupJump p q j) * T ((j : ℤ) - g)) +
        ∑ k ∈ Finset.range (g + 1), C (semigroupJump p q (g + k)) * T (k : ℤ) := by
    rw [show 2 * g + 1 = g + (g + 1) by omega, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; push_cast; ring
  have hlow : (∑ j ∈ Finset.range g,
      C (semigroupJump p q j) * (T ((j : ℤ) - g) : ℤ[T;T⁻¹])) =
      ∑ k ∈ Finset.range g,
        C (semigroupJump p q (g + (k + 1))) * T (-((k + 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt := Finset.mem_range.mp hk
    have hsym : 2 * g - (g - 1 - k) = g + (k + 1) := by omega
    rw [← semigroupJump_symm hp hq hcop (show g - 1 - k ≤ 2 * g by omega), hsym]
    congr 2; omega
  rw [hsplit, hlow,
    Finset.sum_range_succ' (fun k ↦ C (semigroupJump p q (g + k)) *
      (if k = 0 then (1 : ℤ[T;T⁻¹]) else T (k : ℤ) + T (-(k : ℤ)))),
    Finset.sum_range_succ' (fun k ↦
      C (semigroupJump p q (g + k)) * (T (k : ℤ) : ℤ[T;T⁻¹]))]
  simp only [Nat.succ_ne_zero, ↓reduceIte, mul_add, Finset.sum_add_distrib, add_zero,
    Nat.cast_zero, T_zero, mul_one]
  abel

/-- Palindromicity of `torusGapSeq p q` for coprime `p, q ≥ 2`. -/
theorem torusGapSeq_reverse {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    (torusGapSeq p q).reverse = torusGapSeq p q :=
  lspaceGapSeq_reverse (isLSpaceExponentSeq_torusHalfExponentSeq hp hq hcop)

/-- Sum of gaps of `torusGapSeq p q` equals `2 * torusGenus p q` for coprime `p, q ≥ 2`. -/
theorem torusGapSeq_sum {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q) :
    (torusGapSeq p q).sum = 2 * torusGenus p q :=
  lspaceGapSeq_sum (isLSpaceExponentSeq_torusHalfExponentSeq hp hq hcop)

private lemma lspaceFullExponents_torusHalfExponentSeq {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    lspaceFullExponents (torusHalfExponentSeq p q) =
      ((List.range (2 * torusGenus p q + 1)).reverse.filter
        fun j ↦ decide (semigroupJump p q j ≠ 0)).map
        fun j : ℕ ↦ (j : ℤ) - (torusGenus p q : ℤ) := by
  set g := torusGenus p q
  have hsplit_range : (List.range (2 * g + 1)).reverse =
      (List.range (g + 1)).reverse.map (fun k ↦ g + k) ++
        (List.range g).map (fun k ↦ g - 1 - k) := by
    rw [show 2 * g + 1 = g + (g + 1) by omega, List.range_add, List.reverse_append,
      List.map_reverse]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]
  have hdrop : (torusHalfExponentSeq p q).dropLast =
      ((List.range g).reverse.map (· + 1)).filter
        fun k ↦ decide (semigroupJump p q (g + k) ≠ 0) := by
    have h0_true : decide (semigroupJump p q (g + 0) ≠ 0) = true :=
      decide_eq_true (by simpa using semigroupJump_torusGenus_ne_zero hp hq hcop)
    rw [torusHalfExponentSeq, List.range_succ_eq_map, List.reverse_cons, List.filter_append,
      List.filter_cons, List.filter_nil, h0_true]
    change (_ ++ [0]).dropLast = _
    rw [List.dropLast_concat, List.map_reverse]
  rw [hsplit_range, List.filter_append, List.map_append, lspaceFullExponents, hdrop]
  congr 1
  · rw [torusHalfExponentSeq, List.filter_map, List.map_map]
    simp [Function.comp_def, g]
  · rw [List.filter_map, List.filter_map, ← List.map_reverse, ← List.filter_reverse,
      List.reverse_reverse, List.map_map, List.map_map]
    have hfilt : (List.range g).filter
        (fun k ↦ decide (semigroupJump p q (g + (k + 1)) ≠ 0)) =
        (List.range g).filter
          (fun k ↦ decide (semigroupJump p q (g - 1 - k) ≠ 0)) := by
      refine List.filter_congr fun k hk ↦ ?_
      have hklt := List.mem_range.mp hk
      have hsym : 2 * g - (g - 1 - k) = g + (k + 1) := by omega
      rw [← semigroupJump_symm hp hq hcop (show g - 1 - k ≤ 2 * g by omega), hsym]
    rw [show ((fun k ↦ decide (semigroupJump p q (g + k) ≠ 0)) ∘ fun x ↦ x + 1) =
        (fun k ↦ decide (semigroupJump p q (g + (k + 1)) ≠ 0)) from rfl,
      show ((fun j ↦ decide (semigroupJump p q j ≠ 0)) ∘ fun k ↦ g - 1 - k) =
        (fun k ↦ decide (semigroupJump p q (g - 1 - k) ≠ 0)) from rfl, hfilt]
    refine List.map_congr_left fun k hk ↦ ?_
    have hklt : k < g := List.mem_range.mp (List.mem_filter.mp hk).1
    dsimp only [Function.comp_def]
    omega

private lemma mem_listGapDiffs_map_shift {L : List ℕ} {g d : ℕ}
    (hL : L.Pairwise (· > ·)) (hd : d ∈ listGapDiffs (L.map fun j : ℕ ↦ (j : ℤ) - g)) :
    ∃ (i : ℕ) (hi : i + 1 < L.length), d = L[i] - L[i + 1] := by
  induction L with
  | nil => simp [listGapDiffs_nil] at hd
  | cons a rest ih =>
    cases rest with
    | nil => simp [listGapDiffs_singleton] at hd
    | cons b bs =>
      rw [List.map_cons, List.map_cons, listGapDiffs_cons_cons] at hd
      obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hL
      rcases List.mem_cons.mp hd with rfl | hmem
      · have hab : a > b := hgt b List.mem_cons_self
        refine ⟨0, by simp, ?_⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        omega
      · obtain ⟨i, hi, heq⟩ := ih hpw' hmem
        exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, heq⟩

private lemma filter_reverse_range_consecutive (N : ℕ) (pred : ℕ → Bool) :
    ∀ {i : ℕ} (hi : i + 1 < ((List.range N).reverse.filter pred).length),
      let J := (List.range N).reverse.filter pred
      J[i + 1] < J[i] ∧ J[i] < N ∧ pred J[i] = true ∧ pred J[i + 1] = true ∧
        ∀ t, J[i + 1] < t → t < J[i] → pred t = false := by
  induction N with
  | zero => intro i hi; simp at hi
  | succ N ih =>
    intro i hi J
    have hJ : J = if pred N then N :: (List.range N).reverse.filter pred
        else (List.range N).reverse.filter pred := by
      simp only [J, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.filter_cons]
    by_cases hN : pred N = true
    · simp only [hN, ↓reduceIte] at hJ
      have hiJ : i + 1 < J.length := hi
      cases i with
      | zero =>
        have hi' : 0 < ((List.range N).reverse.filter pred).length := by
          rw [hJ, List.length_cons] at hiJ; omega
        have hmem0 := List.mem_filter.mp (List.getElem_mem hi')
        have hlt0 : ((List.range N).reverse.filter pred)[0] < N :=
          List.mem_range.mp (List.mem_reverse.mp hmem0.1)
        have hJ0 : J[0] = N := by simp [hJ]
        have hJ1 : J[1] = ((List.range N).reverse.filter pred)[0] := by simp [hJ]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hJ0, hJ1]; exact hlt0
        · rw [hJ0]; exact Nat.lt_succ_self N
        · rw [hJ0]; exact hN
        · rw [hJ1]; exact hmem0.2
        · intro t ht1 ht2
          rw [hJ1] at ht1
          rw [hJ0] at ht2
          by_contra htf
          have htrue : pred t = true := Bool.eq_true_of_not_eq_false htf
          have hmemt : t ∈ (List.range N).reverse.filter pred :=
            List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr ht2), htrue⟩
          have hpw : ((List.range N).reverse.filter pred).Pairwise (· > ·) :=
            (List.pairwise_reverse.mpr List.pairwise_lt_range).filter _
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmemt
          rcases eq_or_ne j 0 with rfl | hj0
          · omega
          · have := List.pairwise_iff_getElem.mp hpw 0 j (by omega) hj (by omega)
            omega
      | succ i =>
        have hi' : i + 1 < ((List.range N).reverse.filter pred).length := by
          rw [hJ, List.length_cons] at hiJ; omega
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih hi'
        have hJ_i : J[i + 1] = ((List.range N).reverse.filter pred)[i] := by simp [hJ]
        have hJ_i1 : J[i + 1 + 1] = ((List.range N).reverse.filter pred)[i + 1] := by simp [hJ]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hJ_i, hJ_i1]; exact h1
        · rw [hJ_i]; omega
        · rw [hJ_i]; exact h3
        · rw [hJ_i1]; exact h4
        · intro t ht1 ht2
          rw [hJ_i1] at ht1
          rw [hJ_i] at ht2
          exact h5 t ht1 ht2
    · have hNf : pred N = false := Bool.eq_false_iff.mpr hN
      simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hJ
      have hi' : i + 1 < ((List.range N).reverse.filter pred).length := hJ ▸ hi
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hi'
      have hJ_i : J[i] = ((List.range N).reverse.filter pred)[i] := by simp [hJ]
      have hJ_i1 : J[i + 1] = ((List.range N).reverse.filter pred)[i + 1] := by simp [hJ]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hJ_i, hJ_i1]; exact h1
      · rw [hJ_i]; omega
      · rw [hJ_i]; exact h3
      · rw [hJ_i1]; exact h4
      · intro t ht1 ht2
        rw [hJ_i1] at ht1
        rw [hJ_i] at ht2
        exact h5 t ht1 ht2

/-- Sharp gap bounds for torus knots: for coprime `p, q ≥ 2`, every gap `d ∈ torusGapSeq p q`
satisfies `1 ≤ d ∧ d ≤ p - 1`. -/
theorem mem_torusGapSeq_bounds {p q d : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (hd : d ∈ torusGapSeq p q) : 1 ≤ d ∧ d ≤ p - 1 := by
  refine ⟨one_le_of_mem_lspaceGapSeq
    (isLSpaceExponentSeq_torusHalfExponentSeq hp hq hcop) hd, ?_⟩
  set g := torusGenus p q
  let pred : ℕ → Bool := fun j ↦ decide (semigroupJump p q j ≠ 0)
  set J := (List.range (2 * g + 1)).reverse.filter pred
  rw [torusGapSeq, lspaceGapSeq_eq_listGapDiffs,
    lspaceFullExponents_torusHalfExponentSeq hp hq hcop] at hd
  have hpwJ : J.Pairwise (· > ·) := (List.pairwise_reverse.mpr List.pairwise_lt_range).filter _
  obtain ⟨i, hi, rfl⟩ := mem_listGapDiffs_map_shift hpwJ hd
  obtain ⟨hlt, hltN, hj2, _, hmid⟩ := filter_reverse_range_consecutive (2 * g + 1) pred hi
  set j₁ := J[i + 1]
  set j₂ := J[i]
  have hconst : ∀ t, j₁ ≤ t → t < j₂ →
      (t ∈ twoGenSemigroup p q ↔ j₁ ∈ twoGenSemigroup p q) := by
    intro t ht1 ht2
    induction t with
    | zero =>
      have hj10 : j₁ = 0 := by omega
      rw [hj10]
    | succ m ih =>
      rcases eq_or_lt_of_le ht1 with hEq | hlt_m
      · rw [hEq]
      · have hjump0 : semigroupJump p q (m + 1) = 0 := by
          have hf := hmid (m + 1) hlt_m ht2
          exact not_not.mp (of_decide_eq_false hf)
        have hstep : m + 1 ∈ twoGenSemigroup p q ↔ m ∈ twoGenSemigroup p q := by
          rw [semigroupJump_succ] at hjump0
          by_cases h1 : m + 1 ∈ twoGenSemigroup p q <;>
            by_cases h0 : m ∈ twoGenSemigroup p q <;> simp_all
        exact hstep.trans (ih (by omega) (by omega))
  have hj2_opp : j₂ ∈ twoGenSemigroup p q ↔ j₁ ∉ twoGenSemigroup p q := by
    have hj2_ne : semigroupJump p q j₂ ≠ 0 := by simpa [pred] using hj2
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show j₂ ≠ 0 by omega)
    rw [hm, semigroupJump_succ] at hj2_ne
    have hm_iff := hconst m (by omega) (by omega)
    by_cases h1 : m + 1 ∈ twoGenSemigroup p q <;> by_cases h0 : m ∈ twoGenSemigroup p q
    · simp [h1, h0] at hj2_ne
    · rw [hm, ← hm_iff]; simp [h1, h0]
    · rw [hm, ← hm_iff]; simp [h1, h0]
    · simp [h1, h0] at hj2_ne
  by_cases hj1S : j₁ ∈ twoGenSemigroup p q
  · have hj2_not : j₂ ∉ twoGenSemigroup p q := fun h ↦ hj2_opp.mp h hj1S
    have hj2_leF : j₂ ≤ frobeniusNumber p q := by
      by_contra hgt
      exact hj2_not (mem_twoGenSemigroup_of_gt_frobenius hp hq hcop (by omega))
    obtain ⟨k, hk, hnot⟩ :=
      exists_add_not_mem_twoGenSemigroup hp hq hcop (show j₁ ≤ frobeniusNumber p q by omega)
    by_contra hgt
    exact hnot ((hconst (j₁ + k) (by omega) (by omega)).mpr hj1S)
  · obtain ⟨k, hk, hmem⟩ := exists_add_mem_twoGenSemigroup (q := q) (by omega : 1 ≤ p) j₁
    by_contra hgt
    exact hj1S ((hconst (j₁ + k) (by omega) (by omega)).mp hmem)

/-- For coprime `2 ≤ p < q`, the last two entries of `torusGapSeq p q` are `[p - 1, 1]`. -/
theorem torusGapSeq_suffix {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    ∃ pref, torusGapSeq p q = pref ++ [p - 1, 1] := by
  set g := torusGenus p q
  let pred : ℕ → Bool := fun j ↦ decide (semigroupJump p q j ≠ 0)
  have hp_le : p ≤ 2 * g := by
    rw [two_mul_torusGenus (by omega) (by omega) hcop]
    have h1 : p - 1 ≥ 1 := by omega
    have h2 : q - 1 ≥ p := by omega
    nlinarith
  have hnot_lt : ∀ j, 1 ≤ j → j < p → j ∉ twoGenSemigroup p q := by
    intro j hj1 hjp hmem
    obtain ⟨a, b, hab⟩ := (mem_twoGenSemigroup_iff p q j).mp hmem
    rcases eq_or_ne a 0 with rfl | ha0
    · rcases eq_or_ne b 0 with rfl | hb0
      · omega
      · have : 1 * q ≤ b * q := Nat.mul_le_mul_right q (Nat.pos_of_ne_zero hb0)
        omega
    · have : 1 * p ≤ a * p := Nat.mul_le_mul_right p (Nat.pos_of_ne_zero ha0)
      omega
  have h0_true : pred 0 = true := by simp [pred]
  have h1_true : pred 1 = true := by
    have h1not := hnot_lt 1 le_rfl (by omega)
    have h0mem : 0 ∈ twoGenSemigroup p q := zero_mem _
    simp [pred, h1not, h0mem]
  have hp_true : pred p = true := by
    have hpmem : p ∈ twoGenSemigroup p q := left_mem_twoGenSemigroup p q
    have hp'not : p - 1 ∉ twoGenSemigroup p q := hnot_lt (p - 1) (by omega) (by omega)
    have hjump : semigroupJump p q p = 1 := by
      rw [semigroupJump_def]
      simp [show p ≠ 0 by omega, hpmem, hp'not]
    simp [pred, hjump]
  have hmid_false : ∀ j, 2 ≤ j → j < p → pred j = false := by
    intro j hj2 hjp
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have h1 := hnot_lt (j' + 1) (by omega) hjp
    have h2 := hnot_lt j' (by omega) (by omega)
    simp [pred, h1, h2]
  have hrange_split : (List.range (2 * g + 1)).reverse =
      ((List.range (2 * g - p)).reverse.map (· + (p + 1)) ++ [p]) ++
        ((List.range (p - 2)).reverse.map (· + 2) ++ [1, 0]) := by
    have h1 : List.range (2 * g + 1) = List.range (p + 1) ++ (List.range (2 * g - p)).map
        (· + (p + 1)) := by
      conv_lhs => rw [show 2 * g + 1 = (p + 1) + (2 * g - p) by omega, List.range_add]
      congr 1; apply List.map_congr_left; intro x _; omega
    have h2 : List.range (p + 1) = List.range 2 ++ (List.range (p - 2)).map (· + 2) ++ [p] := by
      rw [List.range_succ]
      congr 1
      conv_lhs => rw [show p = 2 + (p - 2) by omega, List.range_add]
      congr 1; apply List.map_congr_left; intro x _; omega
    rw [h1, h2]
    simp only [List.reverse_append, List.map_reverse, List.reverse_cons,
      List.nil_append, List.append_assoc, List.cons_append]
    rfl
  have hmid_filter : ((List.range (p - 2)).reverse.map (· + 2)).filter pred = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    have hklt := List.mem_range.mp (List.mem_reverse.mp hk)
    simp [hmid_false (k + 2) (by omega) (by omega)]
  have hJ_split : ((List.range (2 * g + 1)).reverse.filter pred) =
      ((List.range (2 * g - p)).reverse.map (· + (p + 1))).filter pred ++ [p, 1, 0] := by
    rw [hrange_split, List.filter_append, List.filter_append, List.filter_append, hmid_filter,
      List.nil_append]
    simp [hp_true, h1_true, h0_true, List.append_assoc]
  rw [torusGapSeq, lspaceGapSeq_eq_listGapDiffs,
    lspaceFullExponents_torusHalfExponentSeq hp (by omega) hcop, hJ_split]
  set H := (((List.range (2 * g - p)).reverse.map (· + (p + 1))).filter pred).map
    fun j : ℕ ↦ (j : ℤ) - g
  rw [List.map_append]
  have hmap3 : ([p, 1, 0].map fun j : ℕ ↦ (j : ℤ) - g) =
      [((p : ℤ) - g), ((1 : ℤ) - g), (-(g : ℤ))] := by simp
  rw [hmap3]
  have hstep1 : H ++ [(p : ℤ) - g, (1 : ℤ) - g, -(g : ℤ)] =
      ((H ++ [(p : ℤ) - g]) ++ [(1 : ℤ) - g]) ++ [-(g : ℤ)] := by simp [List.append_assoc]
  rw [hstep1, listGapDiffs_append_singleton, listGapDiffs_append_singleton]
  refine ⟨listGapDiffs (H ++ [(p : ℤ) - g]), ?_⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hd1 : (((p : ℤ) - g) - ((1 : ℤ) - g)).toNat = p - 1 := by omega
  have hd2 : (((1 : ℤ) - g) - -(g : ℤ)).toNat = 1 := by omega
  rw [hd1, hd2]

/-- For coprime `2 ≤ p < q`, the first two entries of `torusGapSeq p q` are `[1, p - 1]`. -/
theorem torusGapSeq_prefix {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    ∃ rest, torusGapSeq p q = 1 :: (p - 1) :: rest := by
  obtain ⟨pref, hpref⟩ := torusGapSeq_suffix hp hpq hcop
  refine ⟨pref.reverse, ?_⟩
  rw [← torusGapSeq_reverse hp (by omega) hcop, hpref]
  simp

/-- For coprime `2 ≤ p < q`, `p - 1` occurs as a gap in `torusGapSeq p q`. -/
theorem pred_mem_torusGapSeq {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    p - 1 ∈ torusGapSeq p q := by
  obtain ⟨rest, hpre⟩ := torusGapSeq_prefix hp hpq hcop
  rw [hpre]
  exact List.mem_cons_of_mem 1 List.mem_cons_self

/-- Sharp threshold characterization for coprime `2 ≤ p < q`: every gap of `torusGapSeq p q` is
at most `n - 1` if and only if `p ≤ n`. -/
theorem forall_mem_torusGapSeq_le_iff {p q n : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hcop : Nat.Coprime p q) :
    (∀ d ∈ torusGapSeq p q, d ≤ n - 1) ↔ p ≤ n := by
  constructor
  · intro h
    obtain ⟨rest, hpre⟩ := torusGapSeq_prefix hp hpq hcop
    have h1 : 1 ≤ n - 1 := h 1 (hpre ▸ List.mem_cons_self)
    have hp1 : p - 1 ≤ n - 1 := h (p - 1) (pred_mem_torusGapSeq hp hpq hcop)
    omega
  · intro hpn d hd
    have hle := (mem_torusGapSeq_bounds hp (by omega) hcop hd).2
    omega

/-- Combined extremal gap structure for coprime `2 ≤ p < q`: every gap lies in `[1, p - 1]`, the
prefix begins with `1, p - 1`, and the suffix ends with `p - 1, 1`. -/
theorem torusGapSeq_extremal_gaps_of_lt {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q)
    (hcop : Nat.Coprime p q) :
    (∀ d ∈ torusGapSeq p q, 1 ≤ d ∧ d ≤ p - 1) ∧
      (∃ rest, torusGapSeq p q = 1 :: (p - 1) :: rest) ∧
      (∃ pref, torusGapSeq p q = pref ++ [p - 1, 1]) :=
  ⟨fun _ hd ↦ mem_torusGapSeq_bounds hp (by omega) hcop hd,
    torusGapSeq_prefix hp hpq hcop, torusGapSeq_suffix hp hpq hcop⟩

/-! ### 4. Concrete Verified Torus Gap Sequences -/

/-- Gap sequence of the trefoil knot `T(2, 3)` is `[1, 1]`. -/
theorem torusGapSeq_two_three : torusGapSeq 2 3 = [1, 1] := by decide

/-- Gap sequence of the `(3, 4)`-torus knot `T(3, 4)` is `[1, 2, 2, 1]`. -/
theorem torusGapSeq_three_four : torusGapSeq 3 4 = [1, 2, 2, 1] := by decide

/-- Gap sequence of the `(5, 7)`-torus knot `T(5, 7)`. -/
theorem torusGapSeq_five_seven :
    torusGapSeq 5 7 = [1, 4, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 4, 1] := by decide

end PaperLib.KnotTheory
