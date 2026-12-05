module

public import PaperLib.Geometry.Toric.LatticeConeChain
public import PaperLib.Geometry.Toric.PlanarCone
public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung
public import Mathlib.Algebra.Order.Floor.Defs
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import TauCeti.Geometry.Toric.Algebraic.Regular

import Mathlib.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Toric.Algebraic.Ray.Face

/-!
# Riemenschneider Duality, Hirzebruch–Jung Matrix Factorization, and Minimal Resolution Fans

This module develops (under standard Lean axioms) the combinatorics and two-dimensional toric
geometry of cyclic quotient surface singularities `σ_{n,q} = Cone((1, 0), (-q, n)) ⊂ ℝ²`
(`0 < q < n`, `gcd(n, q) = 1`):

1. **Hirzebruch–Jung column matrix factorization and rational uniqueness**: the `SL₂(ℤ)` column-step
   matrices `hjColumnStepMatrix` and `hjColumnMatrix`, the ceiling identity
   `⌈hjFraction c⌉ = c.head!`, the second-column evaluation
   `(hjColumnMatrix c).mulVec ![0, 1] = ![-q, n]`, and existence and uniqueness of Hirzebruch–Jung
   expansions for every rational `x > 1`.
2. **Riemenschneider duality for Hirzebruch–Jung expansions**: exact sum-and-length duality
   relating `hjExpand n q` and `hjExpand n (n - q)`, together with the embedding-dimension lower
   bound `2 ≤ (hjExpand n (n - q)).length` for `q < n - 1`.
3. **Standard cyclic quotient cone and planar lattice pairing**: the integral lattice
   `stdIntLattice2`, standard ray generators `cyclicQuotientConeGen0` and
   `cyclicQuotientConeGen1`, the integer pairing `planarDot`, toricity, half-space characterization,
   and unimodular regularity.
4. **Shared transfer-matrix and recurrence helpers**: matrix evaluation `hjRecurrence_eq_hjMatrix`,
   `hjMatrix_reverse_zero_one`, strict monotonicity `recurrence_strictMono_of_two_le`, and discrete
   sign-change search `exists_sign_change_of_le`.
5. **Primal minimal-resolution chain and regular fan**: the unimodular lattice chain
   `hjPrimalVec b`, its `SL₂(ℤ)` column-matrix evaluation, primitivity, positive cross determinants,
   the regular subdividing fan `minimalResolutionFan n q`, and the skip-one determinant sum.

## Main definitions

- `PaperLib.CyclicQuotient.hjColumnStepMatrix`, `PaperLib.CyclicQuotient.hjColumnMatrix`:
  `SL₂(ℤ)` column-step and column transfer matrices for Hirzebruch–Jung chains.
- `PaperLib.CyclicQuotient.cyclicQuotientConeGen0`,
  `PaperLib.CyclicQuotient.cyclicQuotientConeGen1`, `PaperLib.CyclicQuotient.planarDot`,
  `PaperLib.CyclicQuotient.cyclicQuotientCone`: standard generators `(1, 0)` and `(-q, n)`, the
  planar integer dot-product pairing, and the cyclic quotient cone `σ_{n,q} ⊂ ℝ²`.
- `PaperLib.CyclicQuotient.hjPrimalVec`: primal minimal-resolution lattice chain
  `v⁰, v¹, ..., v^{r+1} ∈ ℤ²`.
- `PaperLib.CyclicQuotient.minimalResolutionCones`,
  `PaperLib.CyclicQuotient.minimalResolutionFan`: maximal unimodular cones and regular minimal
  resolution fan of `σ_{n,q}`.

## Main results

- `PaperLib.CyclicQuotient.det_hjColumnStepMatrix`, `PaperLib.CyclicQuotient.det_hjColumnMatrix`,
  `PaperLib.CyclicQuotient.one_lt_hjFraction_of_ne_nil`, `PaperLib.CyclicQuotient.ceil_hjFraction`,
  `PaperLib.CyclicQuotient.hjColumnMatrix_mulVec_one`,
  `PaperLib.CyclicQuotient.hjColumnMatrix_col_one_eq`,
  `PaperLib.CyclicQuotient.existsUnique_hjFraction_of_one_lt`:
  column transfer-matrix factorization and unique Hirzebruch–Jung expansion for rationals `x > 1`.
- `PaperLib.CyclicQuotient.hjExpand_dual_sum_sub_two`,
  `PaperLib.CyclicQuotient.hjExpand_sum_sub_two_dual`,
  `PaperLib.CyclicQuotient.hjExpand_sum_add_dual_sum`,
  `PaperLib.CyclicQuotient.two_le_length_hjExpand_dual`:
  Riemenschneider duality between `hjExpand n q` and `hjExpand n (n - q)` and embedding-dimension
  lower bound.
- `PaperLib.CyclicQuotient.stdIntLattice2`,
  `PaperLib.CyclicQuotient.finTwoDet_cyclicQuotientConeGens`,
  `PaperLib.CyclicQuotient.isToricCone_cyclicQuotientCone`,
  `PaperLib.CyclicQuotient.mem_cyclicQuotientCone_iff`,
  `PaperLib.CyclicQuotient.isRegularCone_planarTwoRayCone_of_det_eq_one`:
  toricity, half-space characterization, and unimodular regularity of planar two-ray cones.
- `PaperLib.CyclicQuotient.hjRecurrence_eq_hjMatrix`,
  `PaperLib.CyclicQuotient.hjMatrix_reverse_zero_one`,
  `PaperLib.CyclicQuotient.recurrence_strictMono_of_two_le`,
  `PaperLib.CyclicQuotient.exists_sign_change_of_le`:
  shared transfer-matrix evaluation, monotonicity, and discrete sign-change search helpers.
- `PaperLib.CyclicQuotient.finTwoDet_hjPrimalVec_succ`,
  `PaperLib.CyclicQuotient.finTwoDet_hjPrimalVec_add_two`,
  `PaperLib.CyclicQuotient.hjPrimalVec_last_eq_hjColumnMatrix_mulVec`,
  `PaperLib.CyclicQuotient.hjPrimalVec_last_eq`,
  `PaperLib.CyclicQuotient.isPrimitiveLatticeVector_hjPrimalVec`,
  `PaperLib.CyclicQuotient.finTwoDet_hjPrimalVec_lt`,
  `PaperLib.CyclicQuotient.minimalResolutionCones_inf_isFaceOf`,
  `PaperLib.CyclicQuotient.minimalResolutionFan_isSubdivision`,
  `PaperLib.CyclicQuotient.support_minimalResolutionFan`,
  `PaperLib.CyclicQuotient.minimalResolutionFan_isRegular`,
  `PaperLib.CyclicQuotient.sum_finTwoDet_hjPrimalVec_add_two`,
  `PaperLib.CyclicQuotient.minimalResolutionFan_sum_det_skip`:
  unimodularity, primitivity, regularity, and subdivision of `minimalResolutionFan n q`.

## References

- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Amer. Math. Soc., Providence,
  RI, 2011, doi:10.1090/gsm/124.
- T. Oda, *Convex Bodies and Algebraic Geometry*, Springer-Verlag, Berlin, 1987,
  doi:10.1007/978-3-642-72547-0.
- O. Riemenschneider, *Deformationen von Quotientensingularitäten (nach zyklischen Gruppen)*,
  Math. Ann. (1974), doi:10.1007/bf01351850.

## Tags

Hirzebruch–Jung, Riemenschneider duality, cyclic quotient singularities, minimal resolution fan
-/

public section

namespace PaperLib.CyclicQuotient

open TauCeti TauCeti.Toric

/-! ### 1. Hirzebruch–Jung Column Matrix Factorization and Rational Uniqueness -/

section HJColumnMatrix

/-- The `2 × 2` integer column-step matrix `[[0, -1], [1, c]]` of determinant `1` advancing pairs
of consecutive Hirzebruch–Jung chain vectors `(v^{i-1}, v^i) ↦ (v^i, c • v^i - v^{i-1})`. -/
def hjColumnStepMatrix (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => c

/-- Defining formula for `hjColumnStepMatrix`. -/
theorem hjColumnStepMatrix_def (c : ℤ) :
    hjColumnStepMatrix c = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => c := by rfl

@[simp, grind =] theorem hjColumnStepMatrix_zero_zero (c : ℤ) :
    hjColumnStepMatrix c 0 0 = 0 := by rfl

@[simp, grind =] theorem hjColumnStepMatrix_zero_one (c : ℤ) :
    hjColumnStepMatrix c 0 1 = -1 := by rfl

@[simp, grind =] theorem hjColumnStepMatrix_one_zero (c : ℤ) :
    hjColumnStepMatrix c 1 0 = 1 := by rfl

@[simp, grind =] theorem hjColumnStepMatrix_one_one (c : ℤ) :
    hjColumnStepMatrix c 1 1 = c := by rfl

/-- Every column-step matrix `hjColumnStepMatrix c` lies in `SL₂(ℤ)`. -/
@[simp]
theorem det_hjColumnStepMatrix (c : ℤ) : (hjColumnStepMatrix c).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- The `2 × 2` Hirzebruch–Jung column transfer matrix `M(c₁, ..., c_k) = ∏ [[0, -1], [1, cᵢ]]`. -/
def hjColumnMatrix (l : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (l.map hjColumnStepMatrix).prod

/-- Defining product formula for `hjColumnMatrix`. -/
theorem hjColumnMatrix_def (l : List ℤ) :
    hjColumnMatrix l = (l.map hjColumnStepMatrix).prod := by rfl

@[simp, grind =] theorem hjColumnMatrix_nil : hjColumnMatrix [] = 1 := by rfl

/-- Column transfer matrix of a singleton list `[c]`. -/
theorem hjColumnMatrix_singleton (c : ℤ) : hjColumnMatrix [c] = hjColumnStepMatrix c := by
  simp [hjColumnMatrix_def]

/-- Multiplicative cons recurrence for `hjColumnMatrix`. -/
theorem hjColumnMatrix_cons (c : ℤ) (l : List ℤ) :
    hjColumnMatrix (c :: l) = hjColumnStepMatrix c * hjColumnMatrix l := by
  simp [hjColumnMatrix_def]

/-- Multiplicativity of `hjColumnMatrix` under list concatenation. -/
theorem hjColumnMatrix_append (l₁ l₂ : List ℤ) :
    hjColumnMatrix (l₁ ++ l₂) = hjColumnMatrix l₁ * hjColumnMatrix l₂ := by
  simp [hjColumnMatrix_def, List.prod_append]

/-- Every Hirzebruch–Jung column transfer matrix `hjColumnMatrix l` has determinant `1`. -/
@[simp]
theorem det_hjColumnMatrix (l : List ℤ) : (hjColumnMatrix l).det = 1 := by
  induction l with
  | nil => simp
  | cons c rest ih => rw [hjColumnMatrix_cons, Matrix.det_mul, det_hjColumnStepMatrix, ih, one_mul]

/-- Every nonempty integer list with all entries `≥ 2` evaluates under `hjFraction` to a rational
strictly greater than `1`. -/
theorem one_lt_hjFraction_of_ne_nil {c : List ℤ} (hne : c ≠ []) (hc : ∀ x ∈ c, 2 ≤ x) :
    1 < hjFraction c := by
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact one_lt_hjFraction hc

/-- For every nonempty integer list `c` with all entries `≥ 2`, the ceiling of `hjFraction c`
equals its leading entry `c.head!`. -/
theorem ceil_hjFraction {c : List ℤ} (hne : c ≠ []) (hc : ∀ x ∈ c, 2 ≤ x) :
    ⌈hjFraction c⌉ = c.head! := by
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.head!_cons]
  cases rest with
  | nil => simp
  | cons b s =>
    have hbs : ∀ x ∈ b :: s, 2 ≤ x := fun x hx ↦ hc x (List.mem_cons_of_mem a hx)
    have hgt1 : 1 < hjFraction (b :: s) := one_lt_hjFraction hbs
    have hinv_pos : 0 < (hjFraction (b :: s))⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hgt1)
    have hinv_lt1 : (hjFraction (b :: s))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
    rw [hjFraction_cons_cons a b s hbs, Int.ceil_eq_iff]
    constructor <;> linarith

/-- For any nonempty integer list `c`, the second column `(hjColumnMatrix c).mulVec ![0, 1]` equals
`![-minusContinuant c.tail, minusContinuant c]`. -/
theorem hjColumnMatrix_mulVec_one {c : List ℤ} (hne : c ≠ []) :
    (hjColumnMatrix c).mulVec ![0, 1] = ![-minusContinuant c.tail, minusContinuant c] := by
  induction c with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [hjColumnMatrix_singleton]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | cons b s =>
      rw [hjColumnMatrix_cons, ← Matrix.mulVec_mulVec, ih (List.cons_ne_nil b s)]
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          hjColumnStepMatrix_one_zero, hjColumnStepMatrix_one_one, List.tail_cons,
          Matrix.cons_val_zero, Matrix.cons_val_one, minusContinuant_cons_cons]
        ring

/-- **Matrix factorization of Hirzebruch–Jung expansions**: if `c` is a nonempty list of integers
`≥ 2` with `hjFraction c = n / q` in lowest terms (`0 < q < n`, `Nat.Coprime n q`), then
`c = hjExpand n q` and `(hjColumnMatrix c).mulVec ![0, 1] = ![-q, n]`. -/
theorem hjColumnMatrix_col_one_eq {c : List ℤ} {n q : ℕ} (hne : c ≠ []) (hc : ∀ x ∈ c, 2 ≤ x)
    (hq : 0 < q) (hqn : q < n) (hcop : Nat.Coprime n q)
    (hfrac : hjFraction c = (n : ℚ) / (q : ℚ)) :
    c = hjExpand n q ∧ (hjColumnMatrix c).mulVec ![0, 1] = ![-(q : ℤ), (n : ℤ)] := by
  have hce : c = hjExpand n q := by
    have huniq := existsUnique_hjFraction_eq hq hqn hcop
    have h1 := huniq.unique ⟨hne, hc, hfrac⟩
      ⟨hjExpand_ne_nil hq hqn hcop, fun _ hx ↦ two_le_of_mem_hjExpand hq hqn hcop hx,
        hjFraction_hjExpand hq hqn hcop⟩
    exact h1
  refine ⟨hce, ?_⟩
  rw [hce, hjColumnMatrix_mulVec_one (hjExpand_ne_nil hq hqn hcop),
    minusContinuant_hjExpand hq hqn hcop, minusContinuant_tail_hjExpand hq hqn hcop]

/-- **Existence and uniqueness of Hirzebruch–Jung expansions for rationals `x > 1`**: every
rational number `x > 1` admits a unique nonempty list `c` of integers `≥ 2` with
`hjFraction c = x`. -/
theorem existsUnique_hjFraction_of_one_lt {x : ℚ} (hx : 1 < x) :
    ∃! c : List ℤ, c ≠ [] ∧ (∀ a ∈ c, 2 ≤ a) ∧ hjFraction c = x := by
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr (lt_trans zero_lt_one hx)
  set n : ℕ := x.num.toNat
  set q : ℕ := x.den
  have hq : 0 < q := x.pos
  have hn_cast : (n : ℤ) = x.num := Int.toNat_of_nonneg hnum_pos.le
  have hx_eq : (n : ℚ) / (q : ℚ) = x := by
    rw [← Rat.num_div_den x]
    have hnq : (n : ℚ) = (x.num : ℚ) := by exact_mod_cast hn_cast
    rw [hnq]
  have hqn : q < n := by
    have h1 : (1 : ℚ) < (n : ℚ) / (q : ℚ) := hx_eq.symm ▸ hx
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    exact_mod_cast (one_lt_div hq_pos).mp h1
  have hcop : Nat.Coprime n q := by
    have hnatAbs : x.num.natAbs = n := by
      have := Int.natAbs_of_nonneg hnum_pos.le
      omega
    simpa only [hnatAbs] using x.reduced
  simpa only [hx_eq] using existsUnique_hjFraction_eq hq hqn hcop

end HJColumnMatrix

/-! ### 2. Riemenschneider Duality for Hirzebruch–Jung Expansions -/

section RiemenschneiderDuality

private lemma coprime_sub_right {n q : ℕ} (hqn : q ≤ n) (hcop : Nat.Coprime n q) :
    Nat.Coprime n (n - q) :=
  (Nat.coprime_self_sub_right hqn).mpr hcop

private lemma coprime_sub_left {n q : ℕ} (hqn : q ≤ n) (hcop : Nat.Coprime n q) :
    Nat.Coprime (n - q) q :=
  Nat.coprime_add_self_left.mp (by rwa [Nat.sub_add_cancel hqn])

private lemma list_map_sub_two_sum (l : List ℤ) :
    (l.map (· - 2)).sum = l.sum - 2 * (l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring

private lemma hjExpand_two_one_aux : hjExpand 2 1 = [2] := by
  rw [hjExpand_step (by omega) (by omega)]
  norm_num

private lemma hjExpand_add_left_length_and_sum {m q : ℕ} (hq : 0 < q) (hqm : q < m) :
    (hjExpand (m + q) q).length = (hjExpand m q).length ∧
      ((hjExpand (m + q) q).map (· - 2)).sum = ((hjExpand m q).map (· - 2)).sum + 1 := by
  rw [hjExpand_step hq (by omega : q < m + q), hjExpand_step hq hqm]
  have hdiv : (m + q + q - 1) / q = (m + q - 1) / q + 1 := by
    rw [show m + q + q - 1 = (m + q - 1) + q by omega, Nat.add_div_right _ hq]
  have hmul : ((m + q - 1) / q + 1) * q - (m + q) = (m + q - 1) / q * q - m := by
    rw [add_mul, one_mul]; omega
  dsimp only
  rw [hdiv, hmul]
  split_ifs <;> simp <;> ring

private lemma hjExpand_add_right_eq {m q : ℕ} (hq : 0 < q) (hqm : q < m) :
    hjExpand (m + q) m = 2 :: hjExpand m (m - q) := by
  rw [hjExpand_step (by omega) (by omega : m < m + q)]
  have hdiv : (m + q + m - 1) / m = 2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hrem : 2 * m - (m + q) = m - q := by omega
  have hne : m - q ≠ 0 := by omega
  dsimp only
  rw [hdiv, hrem, ite_eq_right hne]
  rfl

/-- **Riemenschneider duality** (forward form): for coprime `0 < q < n`, the sum of `bᵢ - 2` over
the Hirzebruch–Jung expansion `hjExpand n q` equals `(hjExpand n (n - q)).length - 1`. -/
theorem hjExpand_dual_sum_sub_two {n q : ℕ} (hq : 0 < q) (hqn : q < n) (hcop : Nat.Coprime n q) :
    ((hjExpand n q).map (· - 2)).sum = ((hjExpand n (n - q)).length : ℤ) - 1 := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    rcases lt_trichotomy (2 * q) n with hlt | heq | hgt
    · set m := n - q
      have hqm : q < m := by omega
      have hmn : m < n := by omega
      have hnm : n = m + q := by omega
      have hcop_mq : Nat.Coprime m q := coprime_sub_left hqn.le hcop
      have hstep := hjExpand_add_left_length_and_sum hq hqm
      have hdual := hjExpand_add_right_eq hq hqm
      have hih := ih m hmn hq hqm hcop_mq
      rw [hnm, hstep.2, hih, hdual]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    · have hq1 : q = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop ⟨2, by omega⟩ (dvd_refl q)
      have hn2 : n = 2 := by omega
      subst hq1; subst hn2
      simp [hjExpand_two_one_aux]
    · set q₁ := n - q
      have hq₁ : 0 < q₁ := by omega
      have hq₁q : q₁ < q := by omega
      have hnq : n = q + q₁ := by omega
      have hcop_qq₁ : Nat.Coprime q q₁ := by
        have h1 : Nat.Coprime n q₁ := coprime_sub_right hqn.le hcop
        have h2 : Nat.Coprime (n - q₁) q₁ := coprime_sub_left (by omega) h1
        rwa [show n - q₁ = q by omega] at h2
      have hcop_q_sub : Nat.Coprime q (q - q₁) := coprime_sub_right hq₁q.le hcop_qq₁
      have hdual := hjExpand_add_right_eq hq₁ hq₁q
      have hstep := hjExpand_add_left_length_and_sum hq₁ hq₁q
      have hih := ih q hqn (by omega : 0 < q - q₁) (by omega : q - q₁ < q) hcop_q_sub
      rw [show q - (q - q₁) = q₁ by omega] at hih
      rw [hnq, hdual, hstep.1]
      simp only [List.map_cons, List.sum_cons, sub_self, zero_add, hih]

/-- **Riemenschneider duality** (dual form): for coprime `0 < q < n`, the sum of `aⱼ - 2` over the
dual expansion `hjExpand n (n - q)` equals `(hjExpand n q).length - 1`. -/
theorem hjExpand_sum_sub_two_dual {n q : ℕ} (hq : 0 < q) (hqn : q < n) (hcop : Nat.Coprime n q) :
    ((hjExpand n (n - q)).map (· - 2)).sum = ((hjExpand n q).length : ℤ) - 1 := by
  have h := hjExpand_dual_sum_sub_two (n := n) (q := n - q)
    (by omega) (by omega) (coprime_sub_right hqn.le hcop)
  rwa [show n - (n - q) = q by omega] at h

/-- **Combined Riemenschneider sum identity**: for coprime `0 < q < n`,
`(hjExpand n q).sum + (hjExpand n (n - q)).sum = 3 r + 3 m - 2`. -/
theorem hjExpand_sum_add_dual_sum {n q : ℕ} (hq : 0 < q) (hqn : q < n) (hcop : Nat.Coprime n q) :
    (hjExpand n q).sum + (hjExpand n (n - q)).sum =
      3 * ((hjExpand n q).length : ℤ) + 3 * ((hjExpand n (n - q)).length : ℤ) - 2 := by
  have h1 := hjExpand_dual_sum_sub_two hq hqn hcop
  have h2 := hjExpand_sum_sub_two_dual hq hqn hcop
  rw [list_map_sub_two_sum] at h1 h2
  linarith

/-- For coprime `0 < q < n - 1`, the dual Hirzebruch–Jung expansion `hjExpand n (n - q)` has
length at least `2` (so the embedding dimension `e = length + 2` is at least `4`). -/
theorem two_le_length_hjExpand_dual {n q : ℕ} (hq : 0 < q) (hqn : q < n - 1)
    (hcop : Nat.Coprime n q) : 2 ≤ (hjExpand n (n - q)).length := by
  have hp : 0 < n - q := by omega
  have hpn : n - q < n := by omega
  have hcop' : Nat.Coprime n (n - q) := coprime_sub_right (by omega) hcop
  have hne := hjExpand_ne_nil hp hpn hcop'
  have htail := minusContinuant_tail_hjExpand hp hpn hcop'
  by_contra hlt
  have hlen : (hjExpand n (n - q)).length = 1 := by
    have hpos : 0 < (hjExpand n (n - q)).length := List.length_pos_of_ne_nil hne
    omega
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
  rw [hc, List.tail_cons, minusContinuant_nil] at htail
  omega

end RiemenschneiderDuality

/-! ### 3. Standard Cyclic Quotient Cone, Planar Pairing, and Unimodular Regularity -/

section StandardCyclicQuotientCone

/-- The standard planar integer lattice `ℤ² ↪ ℝ²` given by `intCastVec (d := 2)`. -/
theorem stdIntLattice2 : IsIntegralLattice (intCastVec (d := 2)) :=
  intCastVec_def ▸ isIntegralLattice_intCast 2

/-- First standard primitive ray generator `(1, 0) ∈ ℤ²` of the cyclic quotient cone. -/
def cyclicQuotientConeGen0 : Fin 2 → ℤ := ![1, 0]

/-- Defining formula for `cyclicQuotientConeGen0`. -/
theorem cyclicQuotientConeGen0_def : cyclicQuotientConeGen0 = ![1, 0] := by rfl

@[simp, grind =] theorem cyclicQuotientConeGen0_zero : cyclicQuotientConeGen0 0 = 1 := by rfl

@[simp, grind =] theorem cyclicQuotientConeGen0_one : cyclicQuotientConeGen0 1 = 0 := by rfl

/-- Second standard ray generator `(-q, n) ∈ ℤ²` of the cyclic quotient cone `σ_{n,q}`. -/
def cyclicQuotientConeGen1 (n q : ℕ) : Fin 2 → ℤ := ![-(q : ℤ), (n : ℤ)]

/-- Defining formula for `cyclicQuotientConeGen1`. -/
theorem cyclicQuotientConeGen1_def (n q : ℕ) :
    cyclicQuotientConeGen1 n q = ![-(q : ℤ), (n : ℤ)] := by rfl

@[simp, grind =] theorem cyclicQuotientConeGen1_zero (n q : ℕ) :
    cyclicQuotientConeGen1 n q 0 = -(q : ℤ) := by rfl

@[simp, grind =] theorem cyclicQuotientConeGen1_one (n q : ℕ) :
    cyclicQuotientConeGen1 n q 1 = (n : ℤ) := by rfl

/-- Standard integer dot-product pairing `⟨u, m⟩ = u 0 * m 0 + u 1 * m 1` on `ℤ²`. -/
def planarDot (u m : Fin 2 → ℤ) : ℤ := u 0 * m 0 + u 1 * m 1

/-- Defining formula for `planarDot`. -/
theorem planarDot_def : planarDot = fun u m ↦ u 0 * m 0 + u 1 * m 1 := by rfl

/-- Coordinate expansion of `planarDot`. -/
@[grind =]
theorem planarDot_apply (u m : Fin 2 → ℤ) : planarDot u m = u 0 * m 0 + u 1 * m 1 := by rfl

/-- `planarDot` agrees with `dotProduct` on `Fin 2 → ℤ`. -/
theorem planarDot_eq_dotProduct (u m : Fin 2 → ℤ) : planarDot u m = dotProduct u m := by
  rw [planarDot_apply, dotProduct, Fin.sum_univ_two]

@[simp]
theorem planarDot_vecCons (a b c d : ℤ) : planarDot ![a, b] ![c, d] = a * c + b * d := by rfl

@[simp]
theorem planarDot_zero_left (m : Fin 2 → ℤ) : planarDot 0 m = 0 := by simp [planarDot_apply]

@[simp]
theorem planarDot_zero_right (u : Fin 2 → ℤ) : planarDot u 0 = 0 := by simp [planarDot_apply]

/-- Symmetry of the planar integer pairing `planarDot`. -/
theorem planarDot_comm (u m : Fin 2 → ℤ) : planarDot u m = planarDot m u := by
  simp only [planarDot_apply]; ring

/-- Left additivity of `planarDot`. -/
theorem planarDot_add_left (u₁ u₂ m : Fin 2 → ℤ) :
    planarDot (u₁ + u₂) m = planarDot u₁ m + planarDot u₂ m := by
  simp only [planarDot_apply, Pi.add_apply]; ring

/-- Right additivity of `planarDot`. -/
theorem planarDot_add_right (u m₁ m₂ : Fin 2 → ℤ) :
    planarDot u (m₁ + m₂) = planarDot u m₁ + planarDot u m₂ := by
  simp only [planarDot_apply, Pi.add_apply]; ring

/-- Left subtractivity of `planarDot`. -/
theorem planarDot_sub_left (u₁ u₂ m : Fin 2 → ℤ) :
    planarDot (u₁ - u₂) m = planarDot u₁ m - planarDot u₂ m := by
  simp only [planarDot_apply, Pi.sub_apply]; ring

/-- Right subtractivity of `planarDot`. -/
theorem planarDot_sub_right (u m₁ m₂ : Fin 2 → ℤ) :
    planarDot u (m₁ - m₂) = planarDot u m₁ - planarDot u m₂ := by
  simp only [planarDot_apply, Pi.sub_apply]; ring

@[simp]
theorem planarDot_neg_left (u m : Fin 2 → ℤ) : planarDot (-u) m = -planarDot u m := by
  simp only [planarDot_apply, Pi.neg_apply]; ring

@[simp]
theorem planarDot_neg_right (u m : Fin 2 → ℤ) : planarDot u (-m) = -planarDot u m := by
  simp only [planarDot_apply, Pi.neg_apply]; ring

/-- Left integer scalar multiplication for `planarDot`. -/
theorem planarDot_smul_left (c : ℤ) (u m : Fin 2 → ℤ) :
    planarDot (c • u) m = c * planarDot u m := by
  simp only [planarDot_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Right integer scalar multiplication for `planarDot`. -/
theorem planarDot_smul_right (c : ℤ) (u m : Fin 2 → ℤ) :
    planarDot u (c • m) = c * planarDot u m := by
  simp only [planarDot_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Natural scalar multiplication on the right argument of `planarDot`. -/
theorem planarDot_nsmul_right (c : ℕ) (u m : Fin 2 → ℤ) :
    planarDot u (c • m) = (c : ℤ) * planarDot u m := by
  rw [← natCast_zsmul, planarDot_smul_right]

/-- Pairing `cyclicQuotientConeGen0 = (1, 0)` with `m` extracts `m 0`. -/
@[simp]
theorem planarDot_gen0 (m : Fin 2 → ℤ) : planarDot cyclicQuotientConeGen0 m = m 0 := by
  simp [planarDot_apply]

/-- Pairing `cyclicQuotientConeGen1 n q = (-q, n)` with `m` equals `-q * m 0 + n * m 1`. -/
@[simp]
theorem planarDot_gen1 (n q : ℕ) (m : Fin 2 → ℤ) :
    planarDot (cyclicQuotientConeGen1 n q) m = -(q : ℤ) * m 0 + (n : ℤ) * m 1 := by
  simp [planarDot_apply]

/-- The standard cyclic quotient cone `σ_{n,q} = Cone((1, 0), (-q, n)) ⊂ ℝ²`. -/
noncomputable def cyclicQuotientCone (n q : ℕ) : PointedCone ℝ (Fin 2 → ℝ) :=
  planarTwoRayCone (intCastVec cyclicQuotientConeGen0)
    (intCastVec (cyclicQuotientConeGen1 n q))

/-- Defining formula for `cyclicQuotientCone`. -/
theorem cyclicQuotientCone_def (n q : ℕ) :
    cyclicQuotientCone n q =
      planarTwoRayCone (intCastVec ![1, 0]) (intCastVec ![-(q : ℤ), (n : ℤ)]) := by rfl

/-- The determinant of the two standard generators of `cyclicQuotientCone n q` is `n`. -/
theorem finTwoDet_cyclicQuotientConeGens (n q : ℕ) :
    finTwoDet ![1, 0] ![-(q : ℤ), (n : ℤ)] = (n : ℤ) := by
  simp [finTwoDet_vecCons]

/-- For `0 < n`, `cyclicQuotientCone n q` is a toric cone for `intCastVec (d := 2)`. -/
theorem isToricCone_cyclicQuotientCone {n : ℕ} (hn : 0 < n) (q : ℕ) :
    IsToricCone (intCastVec (d := 2)) (cyclicQuotientCone n q) := by
  rw [intCastVec_def, cyclicQuotientCone_def]
  exact isToricCone_planarTwoRayCone_of_det_ne_zero (by
    rw [finTwoDet_cyclicQuotientConeGens]; exact_mod_cast hn.ne')

/-- Half-space characterization of `cyclicQuotientCone n q` for `0 < n`:
`x ∈ cyclicQuotientCone n q ↔ 0 ≤ x 1 ∧ 0 ≤ n * x 0 + q * x 1`. -/
theorem mem_cyclicQuotientCone_iff {n : ℕ} (hn : 0 < n) (q : ℕ) {x : Fin 2 → ℝ} :
    x ∈ cyclicQuotientCone n q ↔ 0 ≤ x 1 ∧ 0 ≤ (n : ℝ) * x 0 + (q : ℝ) * x 1 := by
  have hdet : 0 < finTwoDet (intCastVec ![1, 0]) (intCastVec ![-(q : ℤ), (n : ℤ)]) := by
    rw [finTwoDet_intCastVec, finTwoDet_cyclicQuotientConeGens]
    exact_mod_cast hn
  rw [cyclicQuotientCone_def, mem_planarTwoRayCone_iff_det hdet]
  have h1 : finTwoDet (intCastVec ![1, 0]) x = x 1 := by
    simp [finTwoDet_apply]
  have h2 : finTwoDet x (intCastVec ![-(q : ℤ), (n : ℤ)]) = (n : ℝ) * x 0 + (q : ℝ) * x 1 := by
    simp [finTwoDet_apply]; ring
  rw [h1, h2]

/-- Any two integer vectors `u, v ∈ ℤ²` with `finTwoDet u v = 1` span a regular toric cone. -/
theorem isRegularCone_planarTwoRayCone_of_det_eq_one {u v : Fin 2 → ℤ}
    (hdet : finTwoDet u v = 1) :
    IsRegularCone (intCastVec (d := 2)) (planarTwoRayCone (intCastVec u) (intCastVec v)) := by
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun c ↦ c 0 • u + c 1 • v
      map_add' := fun a b ↦ by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun r a ↦ by
        ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun x ↦ ![finTwoDet x v, finTwoDet u x]
      left_inv := fun c ↦ by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, finTwoDet_add_left, finTwoDet_smul_left,
            finTwoDet_self, hdet, mul_one, mul_zero, add_zero]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, finTwoDet_add_right,
            finTwoDet_smul_right, finTwoDet_self, hdet, mul_one, mul_zero, zero_add]
      right_inv := fun x ↦ by
        have h := finTwoDet_smul_eq u v x
        rw [hdet, one_smul] at h
        simpa using h.symm }
  let B : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := (Pi.basisFun ℤ (Fin 2)).map e
  have hB0 : B 0 = u := by
    simp [B, e, Pi.basisFun_apply]
  have hB1 : B 1 = v := by
    simp [B, e, Pi.basisFun_apply]
  have hset : intCastVec '' (B '' Set.univ) = {intCastVec u, intCastVec v} := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl (congrArg intCastVec hB0)
      · exact Or.inr (congrArg intCastVec hB1)
    · rintro (rfl | rfl)
      · exact ⟨B 0, ⟨0, rfl⟩, congrArg intCastVec hB0⟩
      · exact ⟨B 1, ⟨1, rfl⟩, congrArg intCastVec hB1⟩
  rw [planarTwoRayCone_def, ← hset]
  exact isRegularCone_hull_image_basis stdIntLattice2 B Set.univ

private lemma isPrimitiveLatticeVector_of_finTwoDet_eq_one {u v : Fin 2 → ℤ}
    (hdet : finTwoDet u v = 1) : IsPrimitiveLatticeVector u := by
  rw [finTwoDet_apply] at hdet
  refine ⟨fun h0 ↦ by simp [h0] at hdet, fun d hd ↦ ?_⟩
  have hd1 : (d : ℤ) ∣ 1 := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_left (hd 0) _) (dvd_mul_of_dvd_left (hd 1) _)
  exact Int.natCast_dvd.mp hd1 |> Nat.dvd_one.mp

end StandardCyclicQuotientCone

/-! ### 4. Shared Hirzebruch–Jung Transfer-Matrix Recurrence Helpers -/

section RecurrenceHelpers

private lemma list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

/-- **Transfer-matrix evaluation for Hirzebruch–Jung vector recurrences**: any sequence
`f : ℕ → Fin 2 → ℤ` satisfying `f (k + 2) = l.getD k 0 • f (k + 1) - f k` expresses `(f (k + 1),
f k)` in terms of `(f 1, f 0)` via `hjMatrix (l.take k).reverse`. -/
theorem hjRecurrence_eq_hjMatrix (l : List ℤ) (f : ℕ → Fin 2 → ℤ)
    (hrec : ∀ k, f (k + 2) = l.getD k 0 • f (k + 1) - f k) :
    ∀ k ≤ l.length,
      f (k + 1) = hjMatrix (l.take k).reverse 0 0 • f 1 + hjMatrix (l.take k).reverse 0 1 • f 0 ∧
      f k = hjMatrix (l.take k).reverse 1 0 • f 1 + hjMatrix (l.take k).reverse 1 1 • f 0 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih0⟩ := ih (Nat.le_of_succ_le hk)
    have hlt : k < l.length := hk
    have htake : (l.take (k + 1)).reverse = l.getD k 0 :: (l.take k).reverse := by
      rw [List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton,
        List.singleton_append, list_getD_eq _ _ hlt]
    rw [htake, hjMatrix_cons]
    refine ⟨?_, ?_⟩
    · rw [hrec k, ih1, ih0]
      ext c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hjStepMatrix_zero_zero, hjStepMatrix_zero_one,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [ih1]
      ext c
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hjStepMatrix_one_zero, hjStepMatrix_one_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- For any nonempty integer list `l`, entry `(0, 1)` of `hjMatrix l.reverse` equals
`-minusContinuant l.tail`. -/
theorem hjMatrix_reverse_zero_one {l : List ℤ} (hne : l ≠ []) :
    hjMatrix l.reverse 0 1 = -minusContinuant l.tail := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.reverse_cons, hjMatrix_append_singleton_zero_one, minusContinuant_reverse,
    List.tail_cons]

/-- **Strict monotonicity of integer Hirzebruch–Jung recurrences**: if every entry of `l` is at
least `2`, `0 ≤ g 0 < g 1`, and `g (k + 2) = l.getD k 0 * g (k + 1) - g k` for `k < l.length`, then
`0 ≤ g k < g (k + 1)` for all `k ≤ l.length`. -/
theorem recurrence_strictMono_of_two_le {l : List ℤ} (hl : ∀ x ∈ l, 2 ≤ x)
    (g : ℕ → ℤ) (hg0 : 0 ≤ g 0) (hg1 : g 0 < g 1)
    (hrec : ∀ k < l.length, g (k + 2) = l.getD k 0 * g (k + 1) - g k) :
    ∀ k ≤ l.length, 0 ≤ g k ∧ g k < g (k + 1) := by
  intro k hk
  induction k with
  | zero => exact ⟨hg0, hg1⟩
  | succ k ih =>
    obtain ⟨h0, hlt⟩ := ih (Nat.le_of_succ_le hk)
    have hmem : l.getD k 0 ∈ l := by
      rw [list_getD_eq _ _ hk]; exact List.getElem_mem hk
    have h2 : 2 ≤ l.getD k 0 := hl _ hmem
    have hstep := hrec k hk
    exact ⟨by omega, by nlinarith⟩

/-- **Discrete sign-change lemma**: if `f : ℕ → α` into a linearly ordered type with `0` satisfies
`0 ≤ f 0` and `f m ≤ 0` for `0 < m`, then there exists `i < m` with `0 ≤ f i` and `f (i + 1) ≤ 0`.
-/
theorem exists_sign_change_of_le {α : Type*} [LinearOrder α] [Zero α] (f : ℕ → α) :
    ∀ {m : ℕ}, 0 < m → 0 ≤ f 0 → f m ≤ 0 → ∃ i < m, 0 ≤ f i ∧ f (i + 1) ≤ 0
  | 0, hm, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, h0, h1 => ⟨0, Nat.zero_lt_one, h0, h1⟩
  | m + 2, _, h0, hm2 => by
    by_cases hm1 : f (m + 1) ≤ 0
    · obtain ⟨i, hi, hfi, hfi1⟩ := exists_sign_change_of_le f (Nat.succ_pos m) h0 hm1
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi, hfi1⟩
    · exact ⟨m + 1, Nat.lt_succ_self (m + 1), le_of_not_ge hm1, hm2⟩

end RecurrenceHelpers

/-! ### 5. Primal Minimal-Resolution Chain and Minimal Resolution Fan -/

section PrimalChainAndFan

/-- The **primal minimal-resolution lattice chain** `v⁰, v¹, ..., v^{r+1} ∈ ℤ²` attached to a
coefficient list `b : List ℤ`: `v⁰ = (1, 0)`, `v¹ = (0, 1)`, and
`v^{k+2} = b_k • v^{k+1} - v^k`. -/
def hjPrimalVec (b : List ℤ) : ℕ → Fin 2 → ℤ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | k + 2 => b.getD k 0 • hjPrimalVec b (k + 1) - hjPrimalVec b k

/-- Defining recurrence equation for `hjPrimalVec` at index `0`. -/
@[simp, grind =] theorem hjPrimalVec_zero (b : List ℤ) : hjPrimalVec b 0 = ![1, 0] := by rfl

/-- Defining recurrence equation for `hjPrimalVec` at index `1`. -/
@[simp, grind =] theorem hjPrimalVec_one (b : List ℤ) : hjPrimalVec b 1 = ![0, 1] := by rfl

/-- Defining recurrence equation for `hjPrimalVec` at index `k + 2`. -/
@[simp, grind =] theorem hjPrimalVec_add_two (b : List ℤ) (k : ℕ) :
    hjPrimalVec b (k + 2) = b.getD k 0 • hjPrimalVec b (k + 1) - hjPrimalVec b k := by rfl

/-- Consecutive vectors in `hjPrimalVec b` form a positively oriented unimodular basis of `ℤ²`. -/
@[simp]
theorem finTwoDet_hjPrimalVec_succ (b : List ℤ) (i : ℕ) :
    finTwoDet (hjPrimalVec b i) (hjPrimalVec b (i + 1)) = 1 := by
  induction i with
  | zero => simp [finTwoDet_vecCons]
  | succ i ih =>
    rw [hjPrimalVec_add_two, sub_eq_add_neg, finTwoDet_add_right, finTwoDet_smul_right,
      finTwoDet_self, mul_zero, zero_add, finTwoDet_neg_right, finTwoDet_swap, neg_neg, ih]

/-- Skip-one determinant along `hjPrimalVec b`: `det(vⁱ, v^{i+2}) = b_i`. -/
theorem finTwoDet_hjPrimalVec_add_two (b : List ℤ) (i : ℕ) :
    finTwoDet (hjPrimalVec b i) (hjPrimalVec b (i + 2)) = b.getD i 0 := by
  rw [hjPrimalVec_add_two, sub_eq_add_neg, finTwoDet_add_right, finTwoDet_smul_right,
    finTwoDet_hjPrimalVec_succ, mul_one, finTwoDet_neg_right, finTwoDet_self, neg_zero, add_zero]

private lemma hjPrimalVec_pair_eq_hjColumnMatrix (b : List ℤ) :
    ∀ k ≤ b.length,
      hjPrimalVec b k = (hjColumnMatrix (b.take k)).mulVec ![1, 0] ∧
      hjPrimalVec b (k + 1) = (hjColumnMatrix (b.take k)).mulVec ![0, 1] := by
  intro k hk
  induction k with
  | zero =>
    constructor <;> (ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih (Nat.le_of_succ_le hk)
    have hlt : k < b.length := hk
    rw [List.take_succ_eq_append_getElem hlt, hjColumnMatrix_append, hjColumnMatrix_singleton]
    have hcol0 : (hjColumnStepMatrix b[k]).mulVec ![1, 0] = ![0, 1] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcol1 : (hjColumnStepMatrix b[k]).mulVec ![0, 1] =
        b[k] • (![0, 1] : Fin 2 → ℤ) - ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, hcol0, ← ih1]
    · rw [← Matrix.mulVec_mulVec, hcol1, Matrix.mulVec_sub, Matrix.mulVec_smul, ← ih1, ← ih0,
        hjPrimalVec_add_two, list_getD_eq _ _ hlt]

/-- For every integer list `c`, the terminal primal vector `hjPrimalVec c (c.length + 1)` equals
the second column `(hjColumnMatrix c).mulVec ![0, 1]` of the column transfer matrix. -/
theorem hjPrimalVec_last_eq_hjColumnMatrix_mulVec (c : List ℤ) :
    hjPrimalVec c (c.length + 1) = (hjColumnMatrix c).mulVec ![0, 1] := by
  simpa only [List.take_length] using (hjPrimalVec_pair_eq_hjColumnMatrix c c.length le_rfl).2

/-- For coprime `0 < q < n`, the terminal vector of `hjPrimalVec (hjExpand n q)` equals `(-q, n)`.
-/
theorem hjPrimalVec_last_eq {n q : ℕ} (hq : 0 < q) (hqn : q < n) (hcop : Nat.Coprime n q) :
    hjPrimalVec (hjExpand n q) ((hjExpand n q).length + 1) = ![-(q : ℤ), (n : ℤ)] := by
  rw [hjPrimalVec_last_eq_hjColumnMatrix_mulVec]
  exact (hjColumnMatrix_col_one_eq (hjExpand_ne_nil hq hqn hcop)
    (fun _ hx ↦ two_le_of_mem_hjExpand hq hqn hcop hx) hq hqn hcop
    (hjFraction_hjExpand hq hqn hcop)).2

/-- Every vector in the primal chain `hjPrimalVec b` is a primitive lattice vector in `ℤ²`. -/
theorem isPrimitiveLatticeVector_hjPrimalVec (b : List ℤ) (i : ℕ) :
    IsPrimitiveLatticeVector (hjPrimalVec b i) :=
  isPrimitiveLatticeVector_of_finTwoDet_eq_one (finTwoDet_hjPrimalVec_succ b i)

/-- When all entries of `b` are at least `2`, every pair `i < j ≤ b.length + 1` in `hjPrimalVec b`
has strictly positive determinant `0 < finTwoDet (vⁱ) (vʲ)`. -/
theorem finTwoDet_hjPrimalVec_lt {b : List ℤ} (hb : ∀ x ∈ b, 2 ≤ x) {i j : ℕ} (hij : i < j)
    (hj : j ≤ b.length + 1) : 0 < finTwoDet (hjPrimalVec b i) (hjPrimalVec b j) := by
  set d := j - i
  have hj_eq : j = i + d := by omega
  rw [hj_eq]
  let g : ℕ → ℤ := fun k ↦ finTwoDet (hjPrimalVec b i) (hjPrimalVec b (i + k))
  have hg0 : 0 ≤ g 0 := by simp [g]
  have hg1 : g 0 < g 1 := by simp [g]
  have hrec : ∀ k < (b.drop i).length,
      g (k + 2) = (b.drop i).getD k 0 * g (k + 1) - g k := fun k hk ↦ by
    have hik : i + k < b.length := by rw [List.length_drop] at hk; omega
    have hget : (b.drop i).getD k 0 = b.getD (i + k) 0 := by
      rw [list_getD_eq _ _ hk, List.getElem_drop, list_getD_eq _ _ hik]
    simp only [g, hget, show i + (k + 2) = (i + k) + 2 by omega,
      show i + (k + 1) = (i + k) + 1 by omega, hjPrimalVec_add_two, sub_eq_add_neg,
      finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_neg_right]
  have hdrop : ∀ x ∈ b.drop i, 2 ≤ x := fun x hx ↦ hb x (List.mem_of_mem_drop hx)
  have hd_le : d - 1 ≤ (b.drop i).length := by rw [List.length_drop]; omega
  obtain ⟨hnn, hlt⟩ := recurrence_strictMono_of_two_le hdrop g hg0 hg1 hrec (d - 1) hd_le
  have hd_eq : d - 1 + 1 = d := by omega
  rw [hd_eq] at hlt
  exact lt_of_le_of_lt hnn hlt

/-- The set of `b.length + 1` maximal two-dimensional cones `Cone(vⁱ, v^{i+1})` spanned by
consecutive primal chain vectors `hjPrimalVec b`. -/
noncomputable def minimalResolutionCones (b : List ℤ) : Set (PointedCone ℝ (Fin 2 → ℝ)) :=
  Set.range fun i : Fin (b.length + 1) ↦
    planarTwoRayCone (intCastVec (hjPrimalVec b i.1)) (intCastVec (hjPrimalVec b (i.1 + 1)))

/-- Defining formula for `minimalResolutionCones`. -/
theorem minimalResolutionCones_def (b : List ℤ) :
    minimalResolutionCones b =
      Set.range fun i : Fin (b.length + 1) ↦
        planarTwoRayCone (intCastVec (hjPrimalVec b i.1))
          (intCastVec (hjPrimalVec b (i.1 + 1))) := by rfl

/-- Membership characterization for `minimalResolutionCones`. -/
theorem mem_minimalResolutionCones_iff {b : List ℤ} {σ : PointedCone ℝ (Fin 2 → ℝ)} :
    σ ∈ minimalResolutionCones b ↔
      ∃ i : Fin (b.length + 1),
        planarTwoRayCone (intCastVec (hjPrimalVec b i.1))
          (intCastVec (hjPrimalVec b (i.1 + 1))) = σ := by rfl

/-- `minimalResolutionCones b` is a finite set of cones. -/
theorem finite_minimalResolutionCones (b : List ℤ) : (minimalResolutionCones b).Finite :=
  Set.finite_range _

private lemma minimalResolutionCones_inf_eq_bot {b : List ℤ} (hb : ∀ x ∈ b, 2 ≤ x)
    {i j : Fin (b.length + 1)} (hij : i.1 + 1 < j.1) :
    planarTwoRayCone (intCastVec (hjPrimalVec b i.1)) (intCastVec (hjPrimalVec b (i.1 + 1))) ⊓
      planarTwoRayCone (intCastVec (hjPrimalVec b j.1)) (intCastVec (hjPrimalVec b (j.1 + 1))) =
      ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨fun ⟨hxi, hxj⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨zero_mem _, zero_mem _⟩⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := mem_planarTwoRayCone_iff_exists.mp hxi
  have hdetj : 0 < finTwoDet (intCastVec (hjPrimalVec b j.1))
      (intCastVec (hjPrimalVec b (j.1 + 1))) := by
    rw [finTwoDet_intCastVec, finTwoDet_hjPrimalVec_succ]; norm_num
  have hge := ((mem_planarTwoRayCone_iff_det hdetj).mp hxj).1
  have hd1 : (0 : ℝ) < finTwoDet (intCastVec (hjPrimalVec b i.1))
      (intCastVec (hjPrimalVec b j.1)) := by
    rw [finTwoDet_intCastVec]
    exact_mod_cast finTwoDet_hjPrimalVec_lt hb (by omega) (by omega)
  have hd2 : (0 : ℝ) < finTwoDet (intCastVec (hjPrimalVec b (i.1 + 1)))
      (intCastVec (hjPrimalVec b j.1)) := by
    rw [finTwoDet_intCastVec]
    exact_mod_cast finTwoDet_hjPrimalVec_lt hb hij (by omega)
  rw [finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_smul_right,
    finTwoDet_swap (intCastVec (hjPrimalVec b i.1)) (intCastVec (hjPrimalVec b j.1)),
    finTwoDet_swap (intCastVec (hjPrimalVec b (i.1 + 1))) (intCastVec (hjPrimalVec b j.1))] at hge
  have hs0 : s = 0 := by nlinarith
  have ht0 : t = 0 := by nlinarith
  simp [hs0, ht0]

/-- Any two maximal cones in `minimalResolutionCones b` (for `∀ x ∈ b, 2 ≤ x`) meet in a face of
the first cone. -/
theorem minimalResolutionCones_inf_isFaceOf {b : List ℤ} (hb : ∀ x ∈ b, 2 ≤ x)
    {σ τ : PointedCone ℝ (Fin 2 → ℝ)}
    (hσ : σ ∈ minimalResolutionCones b) (hτ : τ ∈ minimalResolutionCones b) :
    (σ ⊓ τ).IsFaceOf σ := by
  obtain ⟨i, rfl⟩ := hσ
  obtain ⟨j, rfl⟩ := hτ
  dsimp only
  have hdet_ne : ∀ k : ℕ, finTwoDet (intCastVec (hjPrimalVec b k))
      (intCastVec (hjPrimalVec b (k + 1))) ≠ 0 := fun k ↦ by
    rw [finTwoDet_intCastVec, finTwoDet_hjPrimalVec_succ]; norm_num
  have hdet_pos : ∀ k : ℕ, 0 < finTwoDet (intCastVec (hjPrimalVec b k))
      (intCastVec (hjPrimalVec b (k + 1))) := fun k ↦ by
    rw [finTwoDet_intCastVec, finTwoDet_hjPrimalVec_succ]; norm_num
  by_cases heq : i.1 = j.1
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [inf_idem]
  · by_cases hadj1 : i.1 + 1 = j.1
    · rw [← hadj1, planarTwoRayCone_inf_eq_ray (hdet_pos i.1) (hdet_pos (i.1 + 1))]
      exact hull_singleton_snd_isFaceOf_planarTwoRayCone (hdet_ne i.1)
    · by_cases hadj2 : j.1 + 1 = i.1
      · rw [inf_comm, ← hadj2, planarTwoRayCone_inf_eq_ray (hdet_pos j.1) (hdet_pos (j.1 + 1))]
        exact hull_singleton_fst_isFaceOf_planarTwoRayCone (hdet_ne (j.1 + 1))
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [minimalResolutionCones_inf_eq_bot hb (by omega)]
          exact (salient_planarTwoRayCone_of_det_ne_zero (hdet_ne i.1)).bot_isFaceOf
        · rw [inf_comm, minimalResolutionCones_inf_eq_bot hb (by omega)]
          exact (salient_planarTwoRayCone_of_det_ne_zero (hdet_ne i.1)).bot_isFaceOf

/-- The **minimal resolution fan** of the cyclic quotient singularity `σ_{n,q}`, generated by the
`(hjExpand n q).length + 1` unimodular 2D cones spanned by consecutive vectors of
`hjPrimalVec (hjExpand n q)`. -/
noncomputable def minimalResolutionFan (n q : ℕ) (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) : Fan (intCastVec (d := 2)) :=
  Fan.ofCones stdIntLattice2 (minimalResolutionCones (hjExpand n q))
    (finite_minimalResolutionCones (hjExpand n q))
    (by
      rintro _ ⟨i, rfl⟩
      rw [intCastVec_def]
      exact isToricCone_planarTwoRayCone_of_det_ne_zero (by
        rw [finTwoDet_hjPrimalVec_succ]; norm_num))
    (fun _ _ hσ hτ ↦
      minimalResolutionCones_inf_isFaceOf (fun _ hx ↦ two_le_of_mem_hjExpand hq hqn hcop hx) hσ hτ)

/-- Defining formula for `minimalResolutionFan`. -/
theorem minimalResolutionFan_def (n q : ℕ) (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) :
    minimalResolutionFan n q hq hqn hcop =
      Fan.ofCones stdIntLattice2 (minimalResolutionCones (hjExpand n q))
        (finite_minimalResolutionCones (hjExpand n q))
        (by
          rintro _ ⟨i, rfl⟩
          rw [intCastVec_def]
          exact isToricCone_planarTwoRayCone_of_det_ne_zero (by
            rw [finTwoDet_hjPrimalVec_succ]; norm_num))
        (fun _ _ hσ hτ ↦
          minimalResolutionCones_inf_isFaceOf
            (fun _ hx ↦ two_le_of_mem_hjExpand hq hqn hcop hx) hσ hτ) := by rfl

/-- Characterization of the cones belonging to `minimalResolutionFan n q`. -/
theorem mem_minimalResolutionFan_cones {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) {τ : PointedCone ℝ (Fin 2 → ℝ)} :
    τ ∈ (minimalResolutionFan n q hq hqn hcop).cones ↔
      ∃ i : Fin ((hjExpand n q).length + 1),
        τ.IsFaceOf (planarTwoRayCone (intCastVec (hjPrimalVec (hjExpand n q) i.1))
          (intCastVec (hjPrimalVec (hjExpand n q) (i.1 + 1)))) := by
  simp only [minimalResolutionFan, Fan.mem_ofCones_cones, mem_minimalResolutionCones_iff]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨_, ⟨i, rfl⟩, h⟩⟩

/-- **Minimal resolution fan is a subdivision** of the affine cyclic quotient cone fan
`Fan.ofCone stdIntLattice2 (isToricCone_cyclicQuotientCone (hq.trans hqn) q)`. -/
theorem minimalResolutionFan_isSubdivision {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) :
    (minimalResolutionFan n q hq hqn hcop).IsSubdivision
      (Fan.ofCone stdIntLattice2 (isToricCone_cyclicQuotientCone (hq.trans hqn) q)) := by
  set b := hjExpand n q
  have hb : ∀ x ∈ b, 2 ≤ x := fun _ hx ↦ two_le_of_mem_hjExpand hq hqn hcop hx
  have hlast : hjPrimalVec b (b.length + 1) = ![-(q : ℤ), (n : ℤ)] :=
    hjPrimalVec_last_eq hq hqn hcop
  have hcone_eq : cyclicQuotientCone n q =
      planarTwoRayCone (intCastVec (hjPrimalVec b 0))
        (intCastVec (hjPrimalVec b (b.length + 1))) := by
    rw [cyclicQuotientCone_def, hjPrimalVec_zero, hlast]
  have hdet_n : 0 < finTwoDet (intCastVec (hjPrimalVec b 0))
      (intCastVec (hjPrimalVec b (b.length + 1))) := by
    rw [hjPrimalVec_zero, hlast, finTwoDet_intCastVec, finTwoDet_cyclicQuotientConeGens]
    exact_mod_cast hq.trans hqn
  have hmem_v : ∀ k ≤ b.length + 1, intCastVec (hjPrimalVec b k) ∈ cyclicQuotientCone n q := by
    intro k hk
    rw [hcone_eq, mem_planarTwoRayCone_iff_det hdet_n, finTwoDet_intCastVec, finTwoDet_intCastVec]
    constructor
    · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
      · simp
      · exact_mod_cast (finTwoDet_hjPrimalVec_lt hb hpos hk).le
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · simp
      · exact_mod_cast (finTwoDet_hjPrimalVec_lt hb hlt le_rfl).le
  have hle_cone : ∀ i : Fin (b.length + 1),
      planarTwoRayCone (intCastVec (hjPrimalVec b i.1))
        (intCastVec (hjPrimalVec b (i.1 + 1))) ≤ cyclicQuotientCone n q := fun i ↦
    planarTwoRayCone_le_iff.mpr ⟨hmem_v i.1 (by omega), hmem_v (i.1 + 1) (by omega)⟩
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · obtain ⟨i, hσi⟩ := (mem_minimalResolutionFan_cones hq hqn hcop).mp hσ
    exact ⟨cyclicQuotientCone n q,
      (Fan.mem_ofCone_cones stdIntLattice2
        (isToricCone_cyclicQuotientCone (hq.trans hqn) q)).mpr (PointedCone.IsFaceOf.refl _),
      hσi.le.trans (hle_cone i)⟩
  · rw [minimalResolutionFan, Fan.support_ofCones, Fan.support_ofCone]
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact hle_cone i hxi
    · intro x hx
      rw [SetLike.mem_coe, hcone_eq, mem_planarTwoRayCone_iff_det hdet_n] at hx
      let f : ℕ → ℝ := fun k ↦ finTwoDet (intCastVec (hjPrimalVec b k)) x
      have hf0 : 0 ≤ f 0 := hx.1
      have hflast : f (b.length + 1) ≤ 0 := by
        simp only [f]
        rw [finTwoDet_swap x (intCastVec (hjPrimalVec b (b.length + 1)))]
        linarith [hx.2]
      obtain ⟨i, hi, hfi, hfi1⟩ :=
        exists_sign_change_of_le f (Nat.succ_pos _) hf0 hflast
      have hdet_i : 0 < finTwoDet (intCastVec (hjPrimalVec b i))
          (intCastVec (hjPrimalVec b (i + 1))) := by
        rw [finTwoDet_intCastVec, finTwoDet_hjPrimalVec_succ]; norm_num
      have hxi : x ∈ planarTwoRayCone (intCastVec (hjPrimalVec b i))
          (intCastVec (hjPrimalVec b (i + 1))) := by
        rw [mem_planarTwoRayCone_iff_det hdet_i]
        refine ⟨hfi, ?_⟩
        rw [finTwoDet_swap]
        linarith [hfi1]
      exact Set.mem_iUnion₂.mpr ⟨_, ⟨⟨i, hi⟩, rfl⟩, hxi⟩

/-- The support of `minimalResolutionFan n q` is `cyclicQuotientCone n q`. -/
@[simp]
theorem support_minimalResolutionFan {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) :
    (minimalResolutionFan n q hq hqn hcop).support =
      (cyclicQuotientCone n q : Set (Fin 2 → ℝ)) := by
  rw [(minimalResolutionFan_isSubdivision hq hqn hcop).support_eq, Fan.support_ofCone]

/-- **Regularity of the minimal resolution fan**: every cone of `minimalResolutionFan n q` is
regular (smooth). -/
theorem minimalResolutionFan_isRegular {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) : (minimalResolutionFan n q hq hqn hcop).IsRegular := by
  rw [minimalResolutionFan, Fan.isRegular_ofCones_iff]
  rintro _ ⟨i, rfl⟩
  exact isRegularCone_planarTwoRayCone_of_det_eq_one (finTwoDet_hjPrimalVec_succ _ i.1)

/-- The sum of the skip-one determinants `det(vⁱ, v^{i+2})` over `i : Fin b.length` equals `b.sum`.
-/
theorem sum_finTwoDet_hjPrimalVec_add_two (b : List ℤ) :
    ∑ i : Fin b.length, finTwoDet (hjPrimalVec b i.1) (hjPrimalVec b (i.1 + 2)) = b.sum := by
  have hterm : ∀ i : Fin b.length,
      finTwoDet (hjPrimalVec b i.1) (hjPrimalVec b (i.1 + 2)) = b[i.1] := fun i ↦ by
    rw [finTwoDet_hjPrimalVec_add_two, list_getD_eq _ _ i.2]
  simp_rw [hterm]
  exact Fin.sum_univ_getElem b

/-- The sum of the skip-one determinants across the minimal resolution fan equals
`(hjExpand n q).sum`. -/
theorem minimalResolutionFan_sum_det_skip (n q : ℕ) :
    ∑ i : Fin (hjExpand n q).length,
      finTwoDet (hjPrimalVec (hjExpand n q) i.1) (hjPrimalVec (hjExpand n q) (i.1 + 2)) =
      (hjExpand n q).sum :=
  sum_finTwoDet_hjPrimalVec_add_two (hjExpand n q)

end PrimalChainAndFan

/-! ### 6. Concrete Examples -/

section Examples

/-- Example `(n, q) = (2, 1)` (`A₁` singularity): `hjExpand 2 1 = [2]`. -/
theorem hjExpand_two_one : hjExpand 2 1 = [2] := hjExpand_two_one_aux

/-- Example `(n, q) = (18, 11)`: primal expansion `hjExpand 18 11 = [2, 3, 4]` and dual expansion
`hjExpand 18 7 = [3, 3, 2, 2]`. -/
theorem hjExpand_eighteen_eleven :
    hjExpand 18 11 = [2, 3, 4] ∧ hjExpand 18 7 = [3, 3, 2, 2] := by
  constructor
  · rw [hjExpand_step (by omega) (by omega)]; norm_num
    rw [hjExpand_step (by omega) (by omega)]; norm_num
    rw [hjExpand_step (by omega) (by omega)]; norm_num
  · rw [hjExpand_step (by omega) (by omega)]; norm_num
    rw [hjExpand_step (by omega) (by omega)]; norm_num
    rw [hjExpand_step (by omega) (by omega)]; norm_num
    rw [hjExpand_step (by omega) (by omega)]; norm_num

end Examples

end PaperLib.CyclicQuotient
