module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Macdonald Spherical Function and Casselman c-Function on Unramified p-Adic Unitary Groups

Unramified spherical harmonic analysis on quasi-split p-adic unitary groups U(m)(F_v) over an
unramified quadratic extension E_w / F_v with residue cardinality q >= 2, proving Casselman's
Gindikin-Karpelevic c-function formula (1980, Thm. 4.2) and Macdonald's zonal spherical function
and tempered decay bounds (1971, Prop. 3.2.15, Thm. 4.1.2):
1. Coweight cone (coweightL1Norm, twoRhoPair parity dichotomy C_r vs BC_r), cartanDeltaB,
   sqrtDeltaB, poincareSum, cartanStabSum, and cartanShellVol.
2. Hyperoctahedral Weyl action, IsRegularSatake, casselmanDenom nonvanishing, and Macdonald's
   partition of unity sum_w casselmanCFun m q (weylAct w alpha) = 1 for all m >= 2, q >= 2.
3. Macdonald zonal spherical function, minuscule Hecke eigenvalues on U(2) and U(3), Hilbert
   matrix-coefficient realization, Hermitian symmetry, tempered decay, and ground/sharpness pairs.

## Main declarations

* coweightL1Norm, cartanRhoWeight, twoRhoPair, cartanDeltaB, sqrtDeltaB, poincareSum, cartanShellVol
* weylMul, weylInv, weylAct, torusMonomial, IsRegularSatake, casselmanNum, casselmanDenom
* casselmanCFun, casselman_c_sum_eq_one, macdonaldZonal, satakeHeckeEig, zonalSphericalVec
* casselmanMatrixOp, IsTemperedSatake, SatakeHeckePair, satakePairU2, satakePairU3, satakePairU4

## Source correspondence

* I. G. Macdonald, Spherical Functions on a Group of p-Adic Type, Publications of the Ramanujan
  Institute, No. 2, University of Madras, 1971, Proposition 3.2.15 and Theorem 4.1.2.
* W. Casselman, The unramified principal series of p-adic groups. I. The spherical function,
  Compositio Mathematica, Vol. 40, No. 3, 1980, Theorem 4.2, pp. 387-406.
-/

@[expose] public section

namespace RepresentationTheory.PadicGroups.MacdonaldSphericalIntegral

open scoped BigOperators
open Polynomial

/-! ### Unramified Unitary Coweight Cone, Modular Character, and Cartan Shell Volumes -/

/-- The L1 coweight length summing all split-torus coordinates of a non-negative coweight. -/
def coweightL1Norm {r : ℕ} (μ : Fin r → ℕ) : ℕ := ∑ i : Fin r, μ i
/-- The L1 coweight length vanishes on the zero coweight. -/
@[scoped simp]
theorem coweightL1Norm_zero (r : ℕ) : coweightL1Norm (0 : Fin r → ℕ) = 0 := by simp [coweightL1Norm]
/-- The L1 coweight length is additive under componentwise coweight addition. -/
theorem coweightL1Norm_add {r : ℕ} (μ ν : Fin r → ℕ) :
    coweightL1Norm (μ + ν) = coweightL1Norm μ + coweightL1Norm ν := by
  simp only [coweightL1Norm, Pi.add_apply, Finset.sum_add_distrib]
/-- Every nonzero non-negative coweight has strictly positive L1 coweight length. -/
theorem coweightL1Norm_pos {r : ℕ} {μ : Fin r → ℕ} (hμ : μ ≠ 0) : 0 < coweightL1Norm μ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin r, μ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμ (funext hall)
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ i₀, Nat.pos_of_ne_zero hi₀⟩
/-- Positive relative-root multiplicity weight 2 * m - (4 * i + 2) on coordinate i of U(m)(F_v). -/
def cartanRhoWeight (m : ℕ) (i : Fin (m / 2)) : ℕ := 2 * m - (4 * i.val + 2)
/-- Every coordinate weight in the half-sum of positive roots of U(m)(F_v) is at least 2. -/
theorem cartanRhoWeight_ge_two (m : ℕ) (i : Fin (m / 2)) :
    2 ≤ cartanRhoWeight m i ∧ 4 * i.val + 2 < 2 * m := by
  have hmul : 2 * (i.val + 1) ≤ m :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt i.isLt)) (Nat.mul_div_le m 2)
  unfold cartanRhoWeight
  omega
/-- Pairing of the positive root sum 2 * rho of U(m)(F_v) with a coweight mu. -/
def twoRhoPair (m : ℕ) (μ : Fin (m / 2) → ℕ) : ℕ := ∑ i : Fin (m / 2), cartanRhoWeight m i * μ i
/-- The positive root pairing vanishes at the trivial coweight. -/
@[scoped simp] theorem twoRhoPair_zero (m : ℕ) : twoRhoPair m 0 = 0 := by simp [twoRhoPair]
/-- The positive root pairing is additive across dominant coweight translation. -/
theorem twoRhoPair_add (m : ℕ) (μ ν : Fin (m / 2) → ℕ) :
    twoRhoPair m (μ + ν) = twoRhoPair m μ + twoRhoPair m ν := by
  simp only [twoRhoPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- The positive root pairing dominates twice the L1 coweight length for every coweight. -/
theorem twoRhoPair_ge_two_l1 (m : ℕ) (μ : Fin (m / 2) → ℕ) :
    2 * coweightL1Norm μ ≤ twoRhoPair m μ := by
  rw [coweightL1Norm, Finset.mul_sum, twoRhoPair]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (μ i) (cartanRhoWeight_ge_two m i).1
private theorem card_strictUpperFin {r : ℕ} (i : Fin r) :
    (Finset.univ.filter (fun j : Fin r ↦ i < j)).card = r - 1 - i.val := by
  rw [Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
    (fun _ _ _ _ hv ↦ Fin.ext hv) (fun k hk ↦ ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hk).1⟩, rfl⟩), Nat.card_Ioo]
  have hi := i.isLt
  omega
private theorem sum_med_roots {r : ℕ} {μ : Fin r → ℕ} (hμ : Antitone μ) (i : Fin r) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (2 * (μ i - μ j) + 2 * (μ i + μ j))) =
      4 * (r - 1 - i.val) * μ i := by
  rw [Finset.sum_congr rfl fun j hj ↦ show 2 * (μ i - μ j) + 2 * (μ i + μ j) = 4 * μ i by
    have hle := hμ (le_of_lt (Finset.mem_filter.mp hj).2)
    omega, Finset.sum_const, card_strictUpperFin i, smul_eq_mul]
  ring
/-- Root-multiplicity decomposition of twoRhoPair for even unitary rank m (type C_r). -/
theorem twoRhoPair_even_roots {m : ℕ} (hm : Even m) {μ : Fin (m / 2) → ℕ} (hμ : Antitone μ) :
    twoRhoPair m μ = (∑ i : Fin (m / 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m / 2) ↦ i < j),
      (2 * (μ i - μ j) + 2 * (μ i + μ j))) + ∑ i : Fin (m / 2), 2 * μ i := by
  rcases hm with ⟨r, rfl⟩
  simp only [sum_med_roots hμ, ← Finset.sum_add_distrib, twoRhoPair, cartanRhoWeight]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.val < (r + r) / 2 := i.isLt
  have hc : 4 * ((r + r) / 2 - 1 - i.val) + 2 = 2 * (r + r) - (4 * i.val + 2) := by omega
  exact (calc 4 * ((r + r) / 2 - 1 - i.val) * μ i + 2 * μ i
      = (4 * ((r + r) / 2 - 1 - i.val) + 2) * μ i := by ring
    _ = (2 * (r + r) - (4 * i.val + 2)) * μ i := by rw [hc]).symm
/-- Root-multiplicity decomposition of twoRhoPair for odd unitary rank m (type BC_r). -/
theorem twoRhoPair_odd_roots {m : ℕ} (hm : Odd m) {μ : Fin (m / 2) → ℕ} (hμ : Antitone μ) :
    twoRhoPair m μ = (∑ i : Fin (m / 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m / 2) ↦ i < j),
      (2 * (μ i - μ j) + 2 * (μ i + μ j))) + ∑ i : Fin (m / 2), (2 * μ i + 2 * μ i) := by
  rcases hm with ⟨r, rfl⟩
  simp only [sum_med_roots hμ, ← Finset.sum_add_distrib, twoRhoPair, cartanRhoWeight]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.val < (2 * r + 1) / 2 := i.isLt
  have hc : 4 * ((2 * r + 1) / 2 - 1 - i.val) + 4 = 2 * (2 * r + 1) - (4 * i.val + 2) := by omega
  exact (calc 4 * ((2 * r + 1) / 2 - 1 - i.val) * μ i + (2 * μ i + 2 * μ i)
      = (4 * ((2 * r + 1) / 2 - 1 - i.val) + 4) * μ i := by ring
    _ = (2 * (2 * r + 1) - (4 * i.val + 2)) * μ i := by rw [hc]).symm
/-- Minimal parabolic modular character delta_B(varpi^mu) = q^(-twoRhoPair m mu) on U(m)(F_v). -/
noncomputable def cartanDeltaB (m q : ℕ) (μ : Fin (m / 2) → ℕ) : ℝ :=
  (q : ℝ) ^ (-(twoRhoPair m μ : ℤ))
/-- Half-modular character delta_B^(1/2)(varpi^mu) = (sqrt q)^(-twoRhoPair m mu) on U(m)(F_v). -/
noncomputable def sqrtDeltaB (m q : ℕ) (μ : Fin (m / 2) → ℕ) : ℝ :=
  (Real.sqrt (q : ℝ)) ^ (-(twoRhoPair m μ : ℤ))
/-- The modular character evaluates to 1 at the identity Cartan coweight. -/
@[scoped simp]
theorem cartanDeltaB_zero (m q : ℕ) : cartanDeltaB m q 0 = 1 := by simp [cartanDeltaB]
/-- The half-modular character evaluates to 1 at the identity Cartan coweight. -/
@[scoped simp] theorem sqrtDeltaB_zero (m q : ℕ) : sqrtDeltaB m q 0 = 1 := by simp [sqrtDeltaB]
/-- For residue cardinality q >= 2, sqrtDeltaB is strictly positive and squares to cartanDeltaB. -/
theorem sqrtDeltaB_pos (m : ℕ) {q : ℕ} (hq : 2 ≤ q) (μ : Fin (m / 2) → ℕ) :
    0 < sqrtDeltaB m q μ ∧ sqrtDeltaB m q μ ^ 2 = cartanDeltaB m q μ ∧ 0 < cartanDeltaB m q μ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq)
  refine ⟨zpow_pos (Real.sqrt_pos.mpr hq_pos) _, ?_, zpow_pos hq_pos _⟩
  unfold sqrtDeltaB cartanDeltaB
  rw [← zpow_natCast, ← zpow_mul, mul_comm (-(twoRhoPair m μ : ℤ)), zpow_mul, zpow_natCast,
    Real.sq_sqrt hq_pos.le]
/-- The half-modular character is multiplicative across coweight addition for q >= 2. -/
theorem sqrtDeltaB_add (m : ℕ) {q : ℕ} (hq : 2 ≤ q) (μ ν : Fin (m / 2) → ℕ) :
    sqrtDeltaB m q (μ + ν) = sqrtDeltaB m q μ * sqrtDeltaB m q ν := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq)
  unfold sqrtDeltaB
  rw [twoRhoPair_add, Nat.cast_add, neg_add, zpow_add₀ (Real.sqrt_pos.mpr hq_pos).ne']

/-! ### Hyperoctahedral Poincare Polynomial and Cartan Double-Coset Volumes -/
private theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
private theorem one_le_geom_range {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 ≤ ∑ d ∈ Finset.range (n + 1), x ^ d := by
  rw [← show x ^ 0 = 1 from rfl]
  exact Finset.single_le_sum (f := fun d ↦ x ^ d) (fun _ _ ↦ pow_nonneg hx _)
    (Finset.mem_range.mpr (Nat.zero_lt_succ _))
/-- Bott-Solomon unequal-parameter hyperoctahedral Poincare polynomial Q_m(q^(-1)) of U(m)(F_v). -/
noncomputable def poincareSum (m q : ℕ) : ℝ :=
  ∏ i : Fin (m / 2), (∑ d ∈ Finset.range (i.val + 1), ((q : ℝ)⁻¹ ^ 2) ^ d) *
    (1 + (q : ℝ)⁻¹ ^ (2 * (m % 2) + 1) * ((q : ℝ)⁻¹ ^ 2) ^ i.val)
/-- For q >= 2, the Poincare polynomial satisfies 1 <= Q_m(q^(-1)) and is positive and nonzero. -/
theorem poincareSum_ge_one (m : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    1 ≤ poincareSum m q ∧ 0 < poincareSum m q ∧ poincareSum m q ≠ 0 := by
  have hqi : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (by exact_mod_cast le_trans (by decide : 0 ≤ 2) hq)
  have hge : 1 ≤ poincareSum m q := by
    simpa only [poincareSum, Finset.prod_const_one] using finset_prod_le_prod Finset.univ
      (fun _ ↦ (1 : ℝ)) _ (fun _ _ ↦ zero_le_one) fun i _ ↦ one_le_mul_of_one_le_of_one_le
        (one_le_geom_range (pow_nonneg hqi 2) i.val)
        (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hqi _) (pow_nonneg (pow_nonneg hqi 2) _)))
  exact ⟨hge, lt_of_lt_of_le zero_lt_one hge, (lt_of_lt_of_le zero_lt_one hge).ne'⟩
/-- Stabilizer predicate for the hyperoctahedral Weyl group acting on a non-negative coweight. -/
def IsWeylCoweightStab {r : ℕ} (w : Equiv.Perm (Fin r) × (Fin r → Bool)) (μ : Fin r → ℕ) : Prop :=
  (∀ i : Fin r, μ (w.1 i) = μ i) ∧ (∀ i : Fin r, w.2 i = true → μ i = 0)
/-- Decidability of hyperoctahedral Weyl stabilizer membership on finite split rank. -/
scoped instance instDecidableWeylStab {r : ℕ} (w : Equiv.Perm (Fin r) × (Fin r → Bool))
    (μ : Fin r → ℕ) : Decidable (IsWeylCoweightStab w μ) :=
  inferInstanceAs (Decidable ((∀ i : Fin r, μ (w.1 i) = μ i) ∧ (∀ i, w.2 i = true → μ i = 0)))
/-- Parabolic Bott-Solomon stabilizer Poincare polynomial W_{0,mu}(q^(-1)) of a coweight mu. -/
noncomputable def cartanStabSum (m q : ℕ) (μ : Fin (m / 2) → ℕ) : ℝ := ∏ i : Fin (m / 2),
    (∑ d ∈ Finset.range ((Finset.univ.filter (fun j : Fin (m / 2) ↦ i < j ∧ μ j = μ i)).card + 1),
      ((q : ℝ)⁻¹ ^ 2) ^ d) * if ∀ j : Fin (m / 2), i ≤ j → μ j = 0 then
        1 + (q : ℝ)⁻¹ ^ (2 * (m % 2) + 1) * ((q : ℝ)⁻¹ ^ 2) ^ (m / 2 - 1 - i.val) else 1
private theorem poincareSum_eq_rev (m q : ℕ) :
    poincareSum m q = ∏ i : Fin (m / 2), (∑ d ∈ Finset.range (m / 2 - 1 - i.val + 1),
      ((q : ℝ)⁻¹ ^ 2) ^ d) * (1 + (q : ℝ)⁻¹ ^ (2 * (m % 2) + 1) *
        ((q : ℝ)⁻¹ ^ 2) ^ (m / 2 - 1 - i.val)) := by
  let rev : Fin (m / 2) ≃ Fin (m / 2) :=
    { toFun := fun i ↦ ⟨m / 2 - 1 - i.val, by omega⟩
      invFun := fun i ↦ ⟨m / 2 - 1 - i.val, by omega⟩
      left_inv := fun i ↦ Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt i.isLt))
      right_inv := fun i ↦ Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt i.isLt)) }
  exact (Equiv.prod_comp rev fun i : Fin (m / 2) ↦ (∑ d ∈ Finset.range (i.val + 1),
    ((q : ℝ)⁻¹ ^ 2) ^ d) * (1 + (q : ℝ)⁻¹ ^ (2 * (m % 2) + 1) * ((q : ℝ)⁻¹ ^ 2) ^ i.val)).symm
/-- Every strictly decreasing positive coweight has trivial stabilizer Poincare sum equal to 1. -/
theorem cartanStabSum_strictAnti_pos (m q : ℕ) {μ : Fin (m / 2) → ℕ} (hμ : StrictAnti μ)
    (hpos : ∀ i : Fin (m / 2), 0 < μ i) : cartanStabSum m q μ = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have he : Finset.univ.filter (fun j : Fin (m / 2) ↦ i < j ∧ μ j = μ i) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      (hμ (Finset.mem_filter.mp hj).2.1).ne (Finset.mem_filter.mp hj).2.2
  have hn : ¬ (∀ j : Fin (m / 2), i ≤ j → μ j = 0) := fun hz ↦ (hpos i).ne' (hz i (le_refl i))
  simp [he, hn]
/-- For q >= 2, the stabilizer Poincare sum lies between 1 and poincareSum m q and is nonzero. -/
theorem cartanStabSum_bounds (m : ℕ) {q : ℕ} (hq : 2 ≤ q) (μ : Fin (m / 2) → ℕ) :
    1 ≤ cartanStabSum m q μ ∧ cartanStabSum m q μ ≤ poincareSum m q ∧ cartanStabSum m q μ ≠ 0 := by
  have hqi : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (by exact_mod_cast le_trans (by decide : 0 ≤ 2) hq)
  have h1r (i : Fin (m / 2)) : 1 ≤ if ∀ j : Fin (m / 2), i ≤ j → μ j = 0 then
      1 + (q : ℝ)⁻¹ ^ (2 * (m % 2) + 1) * ((q : ℝ)⁻¹ ^ 2) ^ (m / 2 - 1 - i.val) else 1 := by
    split_ifs
    · exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hqi _) (pow_nonneg (pow_nonneg hqi 2) _))
    · exact le_refl 1
  have h1f (i : Fin (m / 2)) := one_le_mul_of_one_le_of_one_le (one_le_geom_range
    (pow_nonneg hqi 2) (Finset.univ.filter (fun j : Fin (m / 2) ↦ i < j ∧ μ j = μ i)).card) (h1r i)
  have hge : 1 ≤ cartanStabSum m q μ := by
    simpa only [cartanStabSum, Finset.prod_const_one] using finset_prod_le_prod Finset.univ
      (fun _ ↦ (1 : ℝ)) _ (fun _ _ ↦ zero_le_one) fun i _ ↦ h1f i
  have hle : cartanStabSum m q μ ≤ poincareSum m q := by
    rw [poincareSum_eq_rev, cartanStabSum]
    refine finset_prod_le_prod Finset.univ _ _ (fun i _ ↦ le_trans zero_le_one (h1f i)) fun i _ ↦ ?_
    have hc : (Finset.univ.filter (fun j : Fin (m / 2) ↦ i < j ∧ μ j = μ i)).card ≤
        m / 2 - 1 - i.val := by
      rw [← card_strictUpperFin i]
      exact Finset.card_le_card fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    refine mul_le_mul (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hc)) fun _ _ _ ↦ pow_nonneg (pow_nonneg hqi 2) _) ?_
      (le_trans zero_le_one (h1r i)) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg hqi 2) _)
    split_ifs
    · exact le_refl _
    · exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hqi _) (pow_nonneg (pow_nonneg hqi 2) _))
  exact ⟨hge, hle, (lt_of_lt_of_le zero_lt_one hge).ne'⟩
/-- Relative Haar volume vol(K * varpi^mu * K) / vol(K) of a Cartan double-coset shell in U(m). -/
noncomputable def cartanShellVol (m q : ℕ) (μ : Fin (m / 2) → ℕ) : ℝ :=
  (cartanDeltaB m q μ)⁻¹ * (poincareSum m q / cartanStabSum m q μ)
/-- At the zero coweight, the Cartan double-coset shell K * 1 * K has normalized volume 1. -/
@[scoped simp]
theorem cartanShellVol_zero (m : ℕ) {q : ℕ} (hq : 2 ≤ q) : cartanShellVol m q 0 = 1 := by
  have hstab : cartanStabSum m q 0 = poincareSum m q := by
    rw [poincareSum_eq_rev, cartanStabSum]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [card_strictUpperFin i]
  unfold cartanShellVol
  rw [cartanDeltaB_zero, inv_one, one_mul, hstab, div_self (poincareSum_ge_one m hq).2.2]
/-- Two-sided modular character bounds and unit lower bound on Cartan double-coset volumes. -/
theorem cartanShellVol_bounds (m : ℕ) {q : ℕ} (hq : 2 ≤ q) (μ : Fin (m / 2) → ℕ) :
    1 ≤ cartanShellVol m q μ ∧ (cartanDeltaB m q μ)⁻¹ ≤ cartanShellVol m q μ ∧
      cartanShellVol m q μ ≤ (cartanDeltaB m q μ)⁻¹ * poincareSum m q := by
  obtain ⟨hst1, hst_le, _⟩ := cartanStabSum_bounds m hq μ
  have hinv_d : 1 ≤ (cartanDeltaB m q μ)⁻¹ := by
    unfold cartanDeltaB
    rw [← zpow_neg, neg_neg, zpow_natCast]
    exact one_le_pow₀ (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hq)
  have hrat_ge : 1 ≤ poincareSum m q / cartanStabSum m q μ :=
    (one_le_div (lt_of_lt_of_le zero_lt_one hst1)).mpr hst_le
  have hrat_le : poincareSum m q / cartanStabSum m q μ ≤ poincareSum m q :=
    div_le_self (le_trans zero_le_one (poincareSum_ge_one m hq).1) hst1
  unfold cartanShellVol
  exact ⟨one_le_mul_of_one_le_of_one_le hinv_d hrat_ge,
    by simpa using mul_le_mul_of_nonneg_left hrat_ge (le_trans zero_le_one hinv_d),
    mul_le_mul_of_nonneg_left hrat_le (le_trans zero_le_one hinv_d)⟩

/-! ### Hyperoctahedral Weyl Action, Regular Satake Locus, and Casselman c-Function -/

/-- Semidirect multiplication on the hyperoctahedral Weyl group Perm (Fin r) x (Fin r -> Bool). -/
def weylMul {r : ℕ} (w₁ w₂ : Equiv.Perm (Fin r) × (Fin r → Bool)) :
    Equiv.Perm (Fin r) × (Fin r → Bool) := (w₂.1 * w₁.1, fun i ↦ xor (w₁.2 i) (w₂.2 (w₁.1 i)))
/-- Inversion in the hyperoctahedral Weyl group Perm (Fin r) x (Fin r -> Bool). -/
def weylInv {r : ℕ} (w : Equiv.Perm (Fin r) × (Fin r → Bool)) :
    Equiv.Perm (Fin r) × (Fin r → Bool) := (w.1.symm, fun i ↦ w.2 (w.1.symm i))
/-- Hyperoctahedral Weyl action on unramified Satake parameters in (Units Complex)^r. -/
def weylAct {r : ℕ} (w : Equiv.Perm (Fin r) × (Fin r → Bool)) (α : Fin r → ℂˣ) : Fin r → ℂˣ :=
  fun i ↦ if w.2 i then (α (w.1 i))⁻¹ else α (w.1 i)
/-- The identity Weyl group element acts trivially on all Satake parameters. -/
@[scoped simp]
theorem weylAct_id {r : ℕ} (α : Fin r → ℂˣ) : weylAct (1, fun _ ↦ false) α = α := funext fun _ ↦ rfl
private theorem weylMul_assoc {r : ℕ} (u v w : Equiv.Perm (Fin r) × (Fin r → Bool)) :
    weylMul (weylMul u v) w = weylMul u (weylMul v w) :=
  Prod.ext (mul_assoc _ _ _) (funext fun _ ↦ Bool.xor_assoc _ _ _)
private theorem weylMul_id_right {r : ℕ} (w : Equiv.Perm (Fin r) × (Fin r → Bool)) :
    weylMul w (1, fun _ ↦ false) = w := Prod.ext (one_mul _) (funext fun _ ↦ Bool.xor_false _)
private theorem weylMul_id_left {r : ℕ} (w : Equiv.Perm (Fin r) × (Fin r → Bool)) :
    weylMul (1, fun _ ↦ false) w = w := Prod.ext (mul_one _) (funext fun _ ↦ Bool.false_xor _)
private theorem weylMul_inv_pair {r : ℕ} (w : Equiv.Perm (Fin r) × (Fin r → Bool)) :
    weylMul (weylInv w) w = (1, fun _ ↦ false) ∧ weylMul w (weylInv w) = (1, fun _ ↦ false) :=
  ⟨Prod.ext (Equiv.ext fun _ ↦ by simp [weylMul, weylInv])
    (funext fun _ ↦ by simp [weylMul, weylInv]),
    Prod.ext (Equiv.ext fun _ ↦ by simp [weylMul, weylInv])
      (funext fun _ ↦ by simp [weylMul, weylInv])⟩
/-- Hyperoctahedral Weyl multiplication intertwines composition of Satake actions. -/
theorem weylAct_mul {r : ℕ} (w₁ w₂ : Equiv.Perm (Fin r) × (Fin r → Bool)) (α : Fin r → ℂˣ) :
    weylAct (weylMul w₁ w₂) α = weylAct w₁ (weylAct w₂ α) := funext fun i ↦ by
  unfold weylAct weylMul
  dsimp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rcases Bool.dichotomy (w₁.2 i) with hb₁ | hb₁
  · rcases Bool.dichotomy (w₂.2 (w₁.1 i)) with hb₂ | hb₂
    · simp [hb₁, hb₂]
    · simp [hb₁, hb₂]
  · rcases Bool.dichotomy (w₂.2 (w₁.1 i)) with hb₂ | hb₂
    · simp [hb₁, hb₂]
    · simp [hb₁, hb₂]
/-- Left and right inversion laws for the hyperoctahedral Weyl action on Satake parameters. -/
theorem weylAct_inv_cancel {r : ℕ} (w : Equiv.Perm (Fin r) × (Fin r → Bool)) (α : Fin r → ℂˣ) :
    weylAct (weylInv w) (weylAct w α) = α ∧ weylAct w (weylAct (weylInv w) α) = α :=
  ⟨by rw [← weylAct_mul, (weylMul_inv_pair w).1, weylAct_id],
    by rw [← weylAct_mul, (weylMul_inv_pair w).2, weylAct_id]⟩
/-- Cardinality of the hyperoctahedral Weyl group equals 2^r * r!. -/
theorem weylGroup_card (r : ℕ) :
    Fintype.card (Equiv.Perm (Fin r) × (Fin r → Bool)) = 2 ^ r * r.factorial := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    mul_comm]
/-- Unramified torus character pairing alpha^mu = prod_i alpha_i^(mu_i). -/
def torusMonomial {r : ℕ} (α : Fin r → ℂˣ) (μ : Fin r → ℕ) : ℂ := ∏ i : Fin r, ((α i : ℂ)) ^ (μ i)
/-- Evaluating any unramified torus character at the zero coweight yields 1. -/
@[scoped simp] theorem torusMonomial_zero {r : ℕ} (α : Fin r → ℂˣ) : torusMonomial α 0 = 1 := by
  simp [torusMonomial]
/-- Unramified torus monomials convert coweight addition into multiplication. -/
theorem torusMonomial_add {r : ℕ} (α : Fin r → ℂˣ) (μ ν : Fin r → ℕ) :
    torusMonomial α (μ + ν) = torusMonomial α μ * torusMonomial α ν := by
  simp only [torusMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
/-- Regularity predicate on Satake parameters excluding all hyperoctahedral root walls. -/
def IsRegularSatake (m : ℕ) (α : Fin (m / 2) → ℂˣ) : Prop :=
  (∀ i j : Fin (m / 2), i ≠ j → α i ≠ α j) ∧
    (∀ i j : Fin (m / 2), i ≠ j → (α i : ℂ) * (α j : ℂ) ≠ 1) ∧
    (∀ i : Fin (m / 2), ((α i : ℂ)) ^ 2 ≠ 1)
/-- A Satake parameter is regular if and only if its hyperoctahedral Weyl stabilizer is trivial. -/
theorem regularSatake_free_orbit (m : ℕ) (α : Fin (m / 2) → ℂˣ) :
    IsRegularSatake m α ↔ ∀ w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool),
      weylAct w α = α → w = (1, fun _ ↦ false) := by
  refine ⟨fun hα w hw ↦ ?_, fun hfree ↦ ⟨fun i j hij heq ↦ ?_, fun i j hij hmul ↦ ?_,
    fun i hsq ↦ ?_⟩⟩
  · have hperm : w.1 = 1 := Equiv.ext fun i ↦ by
      by_contra hne
      have hwi := congrFun hw i
      unfold weylAct at hwi
      cases hb : w.2 i
      · exact hα.1 (w.1 i) i hne (by simpa [hb] using hwi)
      · have hc : ((α (w.1 i) : ℂ))⁻¹ = (α i : ℂ) := by
          simpa [hb, Units.val_inv_eq_inv_val] using congrArg Units.val hwi
        exact hα.2.1 (w.1 i) i hne (by rw [← hc, mul_inv_cancel₀ (Units.ne_zero _)])
    refine Prod.ext hperm (funext fun i ↦ ?_)
    cases hb : w.2 i
    · rfl
    · have hwi := congrFun hw i
      unfold weylAct at hwi
      rw [hperm, Equiv.Perm.one_apply, hb] at hwi
      have hc : ((α i : ℂ))⁻¹ = (α i : ℂ) := by
        simpa [Units.val_inv_eq_inv_val] using congrArg Units.val hwi
      exact (hα.2.2 i ((sq _).trans ((congrArg ((α i : ℂ) * ·) hc.symm).trans
        (mul_inv_cancel₀ (Units.ne_zero _))))).elim
  · let w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool) := (Equiv.swap i j, fun _ ↦ false)
    have hw : weylAct w α = α := funext fun k ↦ by
      simp only [weylAct, w, Bool.false_eq_true, ↓reduceIte, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, heq]
      · rw [h2, heq]
      · rfl
    exact hij (by simpa [w] using Equiv.congr_fun (congrArg Prod.fst (hfree w hw)) i : j = i).symm
  · let w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool) :=
      (Equiv.swap i j, fun k ↦ decide (k = i ∨ k = j))
    have hai : (α i)⁻¹ = α j := Units.ext (by
      rw [Units.val_inv_eq_inv_val]
      exact inv_eq_of_mul_eq_one_right hmul)
    have hw : weylAct w α = α := funext fun k ↦ by
      rcases eq_or_ne k i with rfl | hki
      · simp [weylAct, w, Equiv.swap_apply_left, ← hai]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [weylAct, w, Equiv.swap_apply_right, hai]
        · simp [weylAct, w, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
    exact hij (by simpa [w] using Equiv.congr_fun (congrArg Prod.fst (hfree w hw)) i : j = i).symm
  · let w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool) := (1, fun k ↦ decide (k = i))
    have hinv : (α i)⁻¹ = α i := Units.ext (by
      rw [Units.val_inv_eq_inv_val]
      exact inv_eq_of_mul_eq_one_right ((sq _).symm.trans hsq))
    have hw : weylAct w α = α := funext fun k ↦ by
      rcases eq_or_ne k i with rfl | hki
      · simp [weylAct, w, hinv]
      · simp [weylAct, w, hki]
    have hbool := congrFun (congrArg Prod.snd (hfree w hw)) i
    simp [w] at hbool
/-- Regularity is preserved under the hyperoctahedral Weyl action and excludes 1 and -1. -/
theorem regularSatake_weylAct {m : ℕ} {α : Fin (m / 2) → ℂˣ} (hα : IsRegularSatake m α)
    (w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) : IsRegularSatake m (weylAct w α) ∧
      ∀ i : Fin (m / 2), ((weylAct w α i : ℂ)) ≠ 1 ∧ ((weylAct w α i : ℂ)) ≠ -1 := by
  have hreg : IsRegularSatake m (weylAct w α) := (regularSatake_free_orbit m _).mpr fun u hu ↦ by
    have hc : weylAct (weylMul (weylInv w) (weylMul u w)) α = α := by
      rw [weylAct_mul, weylAct_mul, hu, (weylAct_inv_cancel w α).1]
    have hid := (regularSatake_free_orbit m α).mp hα _ hc
    calc u = weylMul (1, fun _ ↦ false) (weylMul u (1, fun _ ↦ false)) := by
          rw [weylMul_id_left, weylMul_id_right]
      _ = weylMul (weylMul w (weylInv w)) (weylMul u (weylMul w (weylInv w))) := by
          rw [(weylMul_inv_pair w).2]
      _ = weylMul w (weylMul (weylMul (weylInv w) (weylMul u w)) (weylInv w)) := by
          simp only [weylMul_assoc]
      _ = (1, fun _ ↦ false) := by rw [hid, weylMul_id_left, (weylMul_inv_pair w).2]
  exact ⟨hreg, fun i ↦ ⟨fun h1 ↦ hreg.2.2 i (by rw [h1, one_pow]), fun hn1 ↦ hreg.2.2 i (by
    rw [hn1]
    norm_num)⟩⟩
/-- Gindikin-Karpelevic numerator of Casselman's unramified c-function on U(m)(F_v). -/
noncomputable def casselmanNum (m q : ℕ) (α : Fin (m / 2) → ℂˣ) : ℂ :=
  (∏ i : Fin (m / 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m / 2) ↦ i < j),
    (1 - ((q : ℂ)⁻¹ ^ 2) * ((α i : ℂ)⁻¹ * (α j : ℂ))) *
      (1 - ((q : ℂ)⁻¹ ^ 2) * ((α i : ℂ)⁻¹ * (α j : ℂ)⁻¹))) *
    ∏ i : Fin (m / 2), if m % 2 = 0 then 1 - (q : ℂ)⁻¹ * (α i : ℂ)⁻¹
      else (1 - ((q : ℂ)⁻¹ ^ 2) * (α i : ℂ)⁻¹) * (1 + (q : ℂ)⁻¹ * (α i : ℂ)⁻¹)
/-- Poincare-normalized Gindikin-Karpelevic denominator of Casselman's c-function on U(m)(F_v). -/
noncomputable def casselmanDenom (m q : ℕ) (α : Fin (m / 2) → ℂˣ) : ℂ := (poincareSum m q : ℂ) *
    ((∏ i : Fin (m / 2), ∏ j ∈ Finset.univ.filter (fun j : Fin (m / 2) ↦ i < j),
      (1 - (α i : ℂ)⁻¹ * (α j : ℂ)) * (1 - (α i : ℂ)⁻¹ * (α j : ℂ)⁻¹)) *
      ∏ i : Fin (m / 2), if m % 2 = 0 then 1 - (α i : ℂ)⁻¹ else 1 - ((α i : ℂ)⁻¹) ^ 2)
/-- Poincare-normalized Casselman-Macdonald unramified c-function on U(m)(F_v). -/
noncomputable def casselmanCFun (m q : ℕ) (α : Fin (m / 2) → ℂˣ) : ℂ :=
  casselmanNum m q α / casselmanDenom m q α
/-- Unconditional nonvanishing of Casselman's denominator across the Weyl orbit for q >= 2. -/
theorem casselmanDenom_ne_zero {m q : ℕ} (hq : 2 ≤ q) {α : Fin (m / 2) → ℂˣ}
    (hα : IsRegularSatake m α) (w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) :
    casselmanDenom m q (weylAct w α) ≠ 0 := by
  obtain ⟨hreg, hpm⟩ := regularSatake_weylAct hα w
  refine mul_ne_zero (by exact_mod_cast (poincareSum_ge_one m hq).2.2) (mul_ne_zero ?_ ?_)
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    refine mul_ne_zero (fun hs ↦ hreg.1 i j hij (Units.ext ?_)) (fun hs ↦ hreg.2.1 i j hij ?_)
    · exact (inv_mul_eq_one₀ (Units.ne_zero _)).mp (sub_eq_zero.mp hs).symm
    · have heq := (sub_eq_zero.mp hs).symm
      rwa [← mul_inv, inv_eq_one] at heq
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hev : m % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact fun hs ↦ (hpm i).1 (inv_eq_one.mp (sub_eq_zero.mp hs).symm)
    · simp only [hev, ↓reduceIte]
      intro hs
      have hi : ((weylAct w α i : ℂ)⁻¹) ^ 2 = 1 := (sub_eq_zero.mp hs).symm
      rw [inv_pow, inv_eq_one] at hi
      exact hreg.2.2 i hi
private def rankOneWeylEquiv {r : ℕ} (hr : r = 1) :
    Bool ≃ (Equiv.Perm (Fin r) × (Fin r → Bool)) where
  toFun b := (1, fun _ ↦ b)
  invFun w := w.2 ⟨0, by omega⟩
  left_inv _ := rfl
  right_inv w := Prod.ext (Equiv.ext fun _ ↦ Fin.ext (by omega))
    (funext fun _ ↦ congrArg w.2 (Fin.ext (by omega)))
private theorem prod_strictUpper_rank_one {r : ℕ} (hr : r = 1) (f : Fin r → Fin r → ℂ) :
    (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), f i j) = 1 :=
  Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦
    absurd (Fin.ext (by omega) : i = j) (ne_of_lt (Finset.mem_filter.mp hj).2)
private def boolConsEquiv (r : ℕ) : (Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool) where
  toFun bf := Fin.cases bf.1 bf.2
  invFun ε := (ε 0, fun x ↦ ε x.succ)
  left_inv _ := Prod.ext rfl rfl
  right_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
private noncomputable def lagNode {r : ℕ} (z : Fin r → ℂ) (σ : ℂ) : Bool ⊕ (Fin r × Bool) → ℂ
  | Sum.inl false => 0
  | Sum.inl true => σ
  | Sum.inr (k, false) => z k
  | Sum.inr (k, true) => (z k)⁻¹
private noncomputable def lagNumPoly {r : ℕ} (z : Fin r → ℂ) (t τ : ℂ) : ℂ[X] :=
  (X - C τ) * ∏ j : Fin r, ((X - C (t * z j)) * (X - C (t * (z j)⁻¹)))
private theorem lag_sum_eq_one {r : ℕ} (z : Fin r → ℂ) (σ τ : ℂ)
    (hinj : Function.Injective (lagNode z σ)) :
    (∑ u : Bool ⊕ (Fin r × Bool), (lagNumPoly z (σ ^ 2) τ).eval (lagNode z σ u) /
      ∏ v ∈ Finset.univ.erase u, (lagNode z σ u - lagNode z σ v)) = 1 := by
  have hmonic : (lagNumPoly z (σ ^ 2) τ).Monic := (monic_X_sub_C τ).mul
    (monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).mul (monic_X_sub_C _))
  have hdeg : (lagNumPoly z (σ ^ 2) τ).degree = (2 * r + 1 : ℕ) := by
    rw [lagNumPoly, (monic_X_sub_C τ).degree_mul_comm, (monic_X_sub_C τ).degree_mul,
      degree_X_sub_C, degree_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).mul (monic_X_sub_C _)]
    have hd2 (j : Fin r) :
        ((X - C (σ ^ 2 * z j)) * (X - C (σ ^ 2 * (z j)⁻¹))).degree = ((2 : ℕ) : WithBot ℕ) := by
      rw [(monic_X_sub_C _).degree_mul, degree_X_sub_C, degree_X_sub_C]
      rfl
    simp only [hd2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast (by ring : 2 * r + 1 = r * 2 + 1).symm
  have hcard : ((Finset.univ : Finset (Bool ⊕ (Fin r × Bool))).card : WithBot ℕ) =
      (lagNumPoly z (σ ^ 2) τ).degree + 1 := by
    rw [hdeg, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    exact_mod_cast (by ring : 2 + r * 2 = 2 * r + 1 + 1)
  have hlead := Lagrange.leadingCoeff_eq_sum (s := Finset.univ) hinj.injOn hcard
  rwa [hmonic.leadingCoeff, eq_comm] at hlead
private theorem prod_erase_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ) (u : ι) :
    (∏ v ∈ Finset.univ.erase u, (g u - g v)) = ∏ v : ι, if v = u then 1 else g u - g v := by
  rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ if v = u then 1 else g u - g v)
    (Finset.mem_univ u)]
  simp only [↓reduceIte, one_mul]
  exact Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
private theorem prod_erase_inl {r : ℕ} (z : Fin r → ℂ) (σ : ℂ) (b₀ : Bool) :
    (∏ v ∈ (Finset.univ : Finset (Bool ⊕ (Fin r × Bool))).erase (Sum.inl b₀),
      (lagNode z σ (Sum.inl b₀) - lagNode z σ v)) =
      (lagNode z σ (Sum.inl b₀) - lagNode z σ (Sum.inl (!b₀))) *
        ∏ j : Fin r, (lagNode z σ (Sum.inl b₀) - z j) * (lagNode z σ (Sum.inl b₀) - (z j)⁻¹) := by
  rw [prod_erase_eq_ite, Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_prod_type]
  refine congrArg₂ _ (by cases b₀ with | false => simp | true => simp)
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [Fintype.prod_bool]
  simp [lagNode, mul_comm]
private theorem prod_erase_inr {r : ℕ} (z : Fin r → ℂ) (σ : ℂ) (k : Fin r) (b : Bool) :
    (∏ v ∈ (Finset.univ : Finset (Bool ⊕ (Fin r × Bool))).erase (Sum.inr (k, b)),
      (lagNode z σ (Sum.inr (k, b)) - lagNode z σ v)) =
      (lagNode z σ (Sum.inr (k, b)) - 0) * (lagNode z σ (Sum.inr (k, b)) - σ) *
        (lagNode z σ (Sum.inr (k, b)) - lagNode z σ (Sum.inr (k, !b))) * ∏ j ∈ Finset.univ.erase k,
          (lagNode z σ (Sum.inr (k, b)) - z j) * (lagNode z σ (Sum.inr (k, b)) - (z j)⁻¹) := by
  rw [prod_erase_eq_ite, Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_prod_type,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  cases b
  · simp only [reduceCtorEq, ↓reduceIte, lagNode, Fintype.prod_bool, Sum.inr.injEq, Prod.mk.injEq,
      and_true, and_false, mul_one, Bool.not_false]
    rw [Finset.prod_congr rfl (g := fun j ↦ (z k - z j) * (z k - (z j)⁻¹)) fun j hj ↦ by
      simp [(Finset.mem_erase.mp hj).1, mul_comm]]
    ring
  · simp only [reduceCtorEq, ↓reduceIte, lagNode, Fintype.prod_bool, Sum.inr.injEq, Prod.mk.injEq,
      and_true, and_false, one_mul, Bool.not_true]
    rw [Finset.prod_congr rfl (g := fun j ↦ ((z k)⁻¹ - z j) * ((z k)⁻¹ - (z j)⁻¹)) fun j hj ↦ by
      simp [(Finset.mem_erase.mp hj).1, mul_comm]]
    ring
private theorem div_sub_eq_inv_div {t w y : ℂ} (hw0 : w ≠ 0) :
    (w - t * y) / (w - y) = (1 - t * w⁻¹ * y) / (1 - w⁻¹ * y) := by
  rw [show w - t * y = w * (1 - t * w⁻¹ * y) by field_simp [hw0],
    show w - y = w * (1 - w⁻¹ * y) by field_simp [hw0], mul_div_mul_left _ _ hw0]
private noncomputable def rawBinFac (t z w : ℂ) : ℂ :=
  ((1 - t * z⁻¹ * w) / (1 - z⁻¹ * w)) * ((1 - t * z⁻¹ * w⁻¹) / (1 - z⁻¹ * w⁻¹))
private noncomputable def rawUnFac (isEv : Bool) (s z : ℂ) : ℂ :=
  if isEv then (1 - s * z⁻¹) / (1 - z⁻¹)
  else (1 - s ^ 2 * z⁻¹) * (1 + s * z⁻¹) / (1 - (z⁻¹) ^ 2)
private noncomputable def rawStepTerm (isEv : Bool) {r : ℕ} (s : ℂ) (α : Fin r → ℂˣ)
    (pb : Fin r × Bool) : ℂ :=
  let w : ℂ := if pb.2 then ((α pb.1 : ℂ))⁻¹ else (α pb.1 : ℂ)
  rawUnFac isEv s w * ∏ j ∈ Finset.univ.erase pb.1, rawBinFac (s ^ 2) w (α j)
private noncomputable def rawCTerm (isEv : Bool) {r : ℕ} (s : ℂ) (α : Fin r → ℂˣ) : ℂ :=
  (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
    rawBinFac (s ^ 2) (α i) (α j)) * ∏ i : Fin r, rawUnFac isEv s (α i)
private theorem rawTwoRStep_good (isEv : Bool) {r : ℕ} (hr : 1 ≤ r) {α : Fin r → ℂˣ}
    (h1 : ∀ i j : Fin r, i ≠ j → α i ≠ α j) (h2 : ∀ i j : Fin r, i ≠ j → (α i : ℂ) * (α j : ℂ) ≠ 1)
    (h3 : ∀ i : Fin r, ((α i : ℂ)) ^ 2 ≠ 1) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsn1 : s ≠ -1)
    (hsα : ∀ k : Fin r, s ≠ (α k : ℂ) ∧ s ≠ -(α k : ℂ) ∧ s ≠ ((α k : ℂ))⁻¹ ∧ s ≠ -((α k : ℂ))⁻¹) :
    (∑ pb : Fin r × Bool, rawStepTerm isEv s α pb) = (∑ d ∈ Finset.range r, (s ^ 2) ^ d) *
      (1 + (if isEv then s else s ^ 3) * (s ^ 2) ^ (r - 1)) := by
  let z : Fin r → ℂ := fun k ↦ (α k : ℂ)
  let σ : ℂ := if isEv then -s else s
  let τ : ℂ := if isEv then (-1 : ℂ) else s ^ 2
  have hσ_sq : σ ^ 2 = s ^ 2 := by cases isEv with | false => simp [σ] | true => simp [σ]
  have hσ0 : σ ≠ 0 := by cases isEv with | false => exact hs0 | true => exact neg_ne_zero.mpr hs0
  have h1s2 : 1 - s ^ 2 ≠ 0 := fun h ↦ (sq_eq_one_iff.mp (sub_eq_zero.mp h).symm).elim hs1 hsn1
  have hz0 : ∀ k : Fin r, z k ≠ 0 := fun k ↦ Units.ne_zero (α k)
  have hσz : ∀ k : Fin r, σ ≠ z k ∧ σ ≠ (z k)⁻¹ := fun k ↦ by
    cases isEv
    · exact ⟨(hsα k).1, (hsα k).2.2.1⟩
    · exact ⟨fun h ↦ (hsα k).2.1 (neg_eq_iff_eq_neg.mp h),
        fun h ↦ (hsα k).2.2.2 (neg_eq_iff_eq_neg.mp h)⟩
  have hlr : ∀ (b : Bool) (pb : Fin r × Bool), lagNode z σ (Sum.inl b) ≠ lagNode z σ (Sum.inr pb)
    | false, (k, false) => (hz0 k).symm
    | false, (k, true) => (inv_ne_zero (hz0 k)).symm
    | true, (k, false) => (hσz k).1
    | true, (k, true) => (hσz k).2
  have hinj : Function.Injective (lagNode z σ) := fun u₁ u₂ heq ↦ by
    match u₁, u₂ with
    | Sum.inl false, Sum.inl false | Sum.inl true, Sum.inl true => rfl
    | Sum.inl false, Sum.inl true => exact (hσ0 heq.symm).elim
    | Sum.inl true, Sum.inl false => exact (hσ0 heq).elim
    | Sum.inl b, Sum.inr pb => exact (hlr b pb heq).elim
    | Sum.inr pb, Sum.inl b => exact (hlr b pb heq.symm).elim
    | Sum.inr (k₁, b₁), Sum.inr (k₂, b₂) =>
      by_cases hk : k₁ = k₂
      · subst hk
        match b₁, b₂ with
        | false, false | true, true => rfl
        | false, true => exact (h3 k₁ ((sq (z k₁)).trans
            ((congrArg (z k₁ * ·) heq).trans (mul_inv_cancel₀ (hz0 k₁))))).elim
        | true, false => exact (h3 k₁ ((sq (z k₁)).trans
            ((congrArg (z k₁ * ·) heq.symm).trans (mul_inv_cancel₀ (hz0 k₁))))).elim
      · exfalso
        match b₁, b₂ with
        | false, false => exact h1 k₁ k₂ hk (Units.ext heq)
        | false, true => exact h2 k₁ k₂ hk (by
            rw [show (α k₁ : ℂ) = ((α k₂ : ℂ))⁻¹ from heq, inv_mul_cancel₀ (hz0 k₂)])
        | true, false => exact h2 k₁ k₂ hk (by
            rw [← show ((α k₁ : ℂ))⁻¹ = (α k₂ : ℂ) from heq, mul_inv_cancel₀ (hz0 k₁)])
        | true, true => exact h1 k₁ k₂ hk (Units.ext (inv_inj.mp heq))
  let lTerm (u : Bool ⊕ (Fin r × Bool)) : ℂ := (lagNumPoly z (s ^ 2) τ).eval (lagNode z σ u) /
    ∏ v ∈ Finset.univ.erase u, (lagNode z σ u - lagNode z σ v)
  have hlag : lTerm (Sum.inl true) + lTerm (Sum.inl false) + ∑ pb, lTerm (Sum.inr pb) = 1 := by
    have h := lag_sum_eq_one z σ τ hinj
    rwa [hσ_sq, Fintype.sum_sum_type, Fintype.sum_bool] at h
  have ht0 : lTerm (Sum.inl false) = (τ / σ) * (s ^ 2) ^ (2 * r) := by
    dsimp only [lTerm]
    rw [prod_erase_inl]
    simp only [Bool.not_false, lagNode, lagNumPoly, eval_mul, eval_sub, eval_X, eval_C, eval_prod,
      zero_sub]
    have hf (x : Fin r) : (-(s ^ 2 * z x)) * (-(s ^ 2 * (z x)⁻¹)) = (s ^ 2) ^ 2 := by
      rw [show (-(s ^ 2 * z x)) * (-(s ^ 2 * (z x)⁻¹)) = (s ^ 2) ^ 2 * (z x * (z x)⁻¹) by ring,
        mul_inv_cancel₀ (hz0 x), mul_one]
    simp only [hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (∏ j : Fin r, (-z j) * (-(z j)⁻¹)) = 1 from Finset.prod_eq_one fun j _ ↦ by
        rw [neg_mul_neg, mul_inv_cancel₀ (hz0 j)], mul_one]
    field_simp [hσ0]
    ring
  have htσ : lTerm (Sum.inl true) = ((σ - τ) / σ) * (s ^ 2) ^ r := by
    dsimp only [lTerm]
    rw [prod_erase_inl]
    simp only [Bool.not_true, lagNode, lagNumPoly, eval_mul, eval_sub, eval_X, eval_C, eval_prod,
      sub_zero]
    have hfac (j : Fin r) :
        (σ - s ^ 2 * z j) * (σ - s ^ 2 * (z j)⁻¹) = s ^ 2 * ((σ - z j) * (σ - (z j)⁻¹)) := by
      have hzj := hz0 j
      rw [← hσ_sq]
      field_simp [hzj]
      ring
    have hden_ne : (∏ j : Fin r, (σ - z j) * (σ - (z j)⁻¹)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun j _ ↦ mul_ne_zero (sub_ne_zero.mpr (hσz j).1) (sub_ne_zero.mpr (hσz j).2)
    simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.prod_mul_distrib, ← mul_assoc (σ - τ) ((s ^ 2) ^ r),
      mul_div_mul_right _ _ hden_ne, mul_div_right_comm]
  have htinr : ∀ pb : Fin r × Bool, lTerm (Sum.inr pb) = (1 - s ^ 2) * rawStepTerm isEv s α pb := by
    rintro ⟨k, b⟩
    dsimp only [lTerm, rawStepTerm]
    rw [prod_erase_inr]
    let w : ℂ := if b then (z k)⁻¹ else z k
    have hw_eq : lagNode z σ (Sum.inr (k, b)) = w := by cases b with | false => rfl | true => rfl
    have hwinv_eq : lagNode z σ (Sum.inr (k, !b)) = w⁻¹ := by
      cases b with | false => rfl | true => simp [lagNode, w]
    have hw0 : w ≠ 0 := by cases b with | false => exact hz0 k | true => exact inv_ne_zero (hz0 k)
    have hw_sq : w ^ 2 ≠ 1 := by
      cases b
      · exact h3 k
      · simp only [w, ↓reduceIte, inv_pow, ne_eq, inv_eq_one]
        exact h3 k
    have hw1 : 1 - w⁻¹ ≠ 0 := fun h ↦ hw_sq (by rw [inv_eq_one.mp (sub_eq_zero.mp h).symm, one_pow])
    have hw2 : 1 - (w⁻¹) ^ 2 ≠ 0 := fun h ↦
      hw_sq (inv_eq_one.mp (by rw [← inv_pow, (sub_eq_zero.mp h).symm]))
    have hw_sub_inv : w - w⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ Bool.not_ne_self b
        (Prod.ext_iff.mp (Sum.inr.inj (hinj ((hw_eq.trans h).trans hwinv_eq.symm)))).2.symm
    have hwσ : w - σ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      cases b with | false => exact (hσz k).1 h.symm | true => exact (hσz k).2 h.symm
    rw [lagNumPoly, eval_mul, eval_sub, eval_X, eval_C, eval_prod]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hw_eq, hwinv_eq, sub_zero,
      show (w - s ^ 2 * z k) * (w - s ^ 2 * (z k)⁻¹) = (w - s ^ 2 * w) * (w - s ^ 2 * w⁻¹) by
        cases b with | false => rfl | true => simp [w, mul_comm]]
    have hbin : (∏ x ∈ Finset.univ.erase k, (w - s ^ 2 * z x) * (w - s ^ 2 * (z x)⁻¹)) /
        (∏ j ∈ Finset.univ.erase k, (w - z j) * (w - (z j)⁻¹)) =
        ∏ j ∈ Finset.univ.erase k, rawBinFac (s ^ 2) w (z j) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [mul_div_mul_comm, div_sub_eq_inv_div hw0, div_sub_eq_inv_div hw0, rawBinFac]
    have hunary : ((w - τ) * ((w - s ^ 2 * w) * (w - s ^ 2 * w⁻¹))) / (w * (w - σ) * (w - w⁻¹)) =
        (1 - s ^ 2) * rawUnFac isEv s w := by
      have hws1 : w - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_sq (by rw [h, one_pow])
      have hwa1 : w + 1 ≠ 0 := fun h ↦ hw_sq (by
        rw [eq_neg_of_add_eq_zero_left h]
        norm_num)
      apply eq_of_sub_eq_zero
      cases isEv
      · simp only [Bool.false_eq_true, ↓reduceIte, σ] at hwσ
        simp only [Bool.false_eq_true, ↓reduceIte, σ, τ, rawUnFac]
        field_simp [hw0, hwσ, hw_sub_inv, hw2, hws1, hwa1]
        ring
      · simp only [↓reduceIte, σ] at hwσ
        simp only [↓reduceIte, σ, τ, rawUnFac]
        field_simp [hw0, hwσ, hw_sub_inv, hw1, hws1, hwa1]
        ring
    change ((w - τ) * (((w - s ^ 2 * w) * (w - s ^ 2 * w⁻¹)) *
        ∏ x ∈ Finset.univ.erase k, (w - s ^ 2 * z x) * (w - s ^ 2 * (z x)⁻¹))) /
        (w * (w - σ) * (w - w⁻¹) * ∏ j ∈ Finset.univ.erase k, (w - z j) * (w - (z j)⁻¹)) =
      (1 - s ^ 2) * (rawUnFac isEv s w * ∏ j ∈ Finset.univ.erase k, rawBinFac (s ^ 2) w (z j))
    rw [← mul_assoc (w - τ), mul_div_mul_comm, hunary, hbin, mul_assoc]
  rw [htσ, ht0, Finset.sum_congr rfl fun pb _ ↦ htinr pb, ← Finset.mul_sum] at hlag
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hr
  apply mul_left_cancel₀ h1s2
  rw [eq_sub_of_add_eq' hlag, ← mul_assoc, show (1 - s ^ 2) *
    (∑ d ∈ Finset.range (m₀ + 1), (s ^ 2) ^ d) = 1 - (s ^ 2) ^ (m₀ + 1) by
      rw [mul_comm, geom_sum_mul_neg], Nat.add_sub_cancel]
  apply eq_of_sub_eq_zero
  cases isEv
  · simp only [Bool.false_eq_true, ↓reduceIte, σ, τ]
    field_simp [hs0]
    ring
  · simp only [↓reduceIte, σ, τ]
    field_simp [hs0]
    ring
private noncomputable def lhsStepPoly (isEv : Bool) {r : ℕ} (α : Fin r → ℂˣ) : ℂ[X] :=
  ∑ pb : Fin r × Bool,
    let w : ℂ := if pb.2 then ((α pb.1 : ℂ))⁻¹ else (α pb.1 : ℂ)
    (if isEv then (1 - C w⁻¹ * X) * C ((1 - w⁻¹)⁻¹)
      else (1 - C w⁻¹ * X ^ 2) * (1 + C w⁻¹ * X) * C ((1 - (w⁻¹) ^ 2)⁻¹)) *
      ∏ j ∈ Finset.univ.erase pb.1, (1 - C (w⁻¹ * (α j : ℂ)) * X ^ 2) *
        C ((1 - w⁻¹ * (α j : ℂ))⁻¹) *
        ((1 - C (w⁻¹ * ((α j : ℂ))⁻¹) * X ^ 2) * C ((1 - w⁻¹ * ((α j : ℂ))⁻¹)⁻¹))
private noncomputable def rhsStepPoly (isEv : Bool) (r : ℕ) : ℂ[X] :=
  (∑ d ∈ Finset.range r, (X ^ 2) ^ d) * (1 + (if isEv then X else X ^ 3) * (X ^ 2) ^ (r - 1))
private theorem rawTwoRStep (isEv : Bool) {r : ℕ} (hr : 1 ≤ r) {α : Fin r → ℂˣ}
    (h1 : ∀ i j : Fin r, i ≠ j → α i ≠ α j) (h2 : ∀ i j : Fin r, i ≠ j → (α i : ℂ) * (α j : ℂ) ≠ 1)
    (h3 : ∀ i : Fin r, ((α i : ℂ)) ^ 2 ≠ 1) (s : ℂ) :
    (∑ pb : Fin r × Bool, rawStepTerm isEv s α pb) = (∑ d ∈ Finset.range r, (s ^ 2) ^ d) *
      (1 + (if isEv then s else s ^ 3) * (s ^ 2) ^ (r - 1)) := by
  have hl (x : ℂ) : (lhsStepPoly isEv α).eval x = ∑ pb, rawStepTerm isEv x α pb := by
    unfold lhsStepPoly rawStepTerm rawUnFac rawBinFac
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun pb _ ↦ ?_
    rw [eval_mul, eval_prod]
    refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun _ _ ↦ by
      simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow, div_eq_mul_inv]
      ring)
    cases isEv
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_mul, eval_sub, eval_add, eval_one, eval_C,
        eval_X, eval_pow, div_eq_mul_inv]
      ring
    · simp only [↓reduceIte, eval_mul, eval_sub, eval_one, eval_C, eval_X, div_eq_mul_inv]
      ring
  have hrp (x : ℂ) : (rhsStepPoly isEv r).eval x = (∑ d ∈ Finset.range r, (x ^ 2) ^ d) *
      (1 + (if isEv then x else x ^ 3) * (x ^ 2) ^ (r - 1)) := by
    unfold rhsStepPoly
    cases isEv with | false => simp [eval_finsetSum] | true => simp [eval_finsetSum]
  let bad : Finset ℂ := {0, 1, -1} ∪ Finset.univ.image (fun k : Fin r ↦ (α k : ℂ)) ∪
    Finset.univ.image (fun k : Fin r ↦ -(α k : ℂ)) ∪
    Finset.univ.image (fun k : Fin r ↦ ((α k : ℂ))⁻¹) ∪
    Finset.univ.image (fun k : Fin r ↦ -((α k : ℂ))⁻¹)
  have hpoly : lhsStepPoly isEv α = rhsStepPoly isEv r := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (fun x hx ↦ ?_) (Set.Infinite.sdiff Set.infinite_univ bad.finite_toSet)
    simp only [Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at hx
    simp only [Set.mem_ofPred_eq, hl, hrp]
    exact rawTwoRStep_good isEv hr h1 h2 h3 (fun h ↦ hx (by simp [bad, h]))
      (fun h ↦ hx (by simp [bad, h])) (fun h ↦ hx (by simp [bad, h])) fun k ↦
      ⟨fun h ↦ hx (by simp [bad, h]), fun h ↦ hx (by simp [bad, h]),
        fun h ↦ hx (by simp [bad, h]), fun h ↦ hx (by simp [bad, h])⟩
  rw [← hl, ← hrp, hpoly]
private theorem rawCSum_eq_prod (isEv : Bool) (s : ℂ) : ∀ (r : ℕ), 1 ≤ r → ∀ {α : Fin r → ℂˣ},
      (∀ i j : Fin r, i ≠ j → α i ≠ α j) → (∀ i j : Fin r, i ≠ j → (α i : ℂ) * (α j : ℂ) ≠ 1) →
      (∀ i : Fin r, ((α i : ℂ)) ^ 2 ≠ 1) →
      (∑ w : Equiv.Perm (Fin r) × (Fin r → Bool), rawCTerm isEv s (weylAct w α)) =
        ∏ i : Fin r, (∑ d ∈ Finset.range (i.val + 1), (s ^ 2) ^ d) *
          (1 + (if isEv then s else s ^ 3) * (s ^ 2) ^ i.val) := by
  intro r hr
  refine @Nat.le_induction 1 (fun n _ ↦ ∀ {α : Fin n → ℂˣ}, (∀ i j : Fin n, i ≠ j → α i ≠ α j) →
      (∀ i j : Fin n, i ≠ j → (α i : ℂ) * (α j : ℂ) ≠ 1) → (∀ i : Fin n, ((α i : ℂ)) ^ 2 ≠ 1) →
      (∑ w : Equiv.Perm (Fin n) × (Fin n → Bool), rawCTerm isEv s (weylAct w α)) = ∏ i : Fin n,
        (∑ d ∈ Finset.range (i.val + 1), (s ^ 2) ^ d) *
          (1 + (if isEv then s else s ^ 3) * (s ^ 2) ^ i.val))
    (fun {α} h1 h2 h3 ↦ ?_) (fun k hk ih {α} h1 h2 h3 ↦ ?_) r hr
  · let i₀ : Fin (2 / 2) := ⟨0, by decide⟩
    let eqv : (Fin (2 / 2) × Bool) ≃ (Equiv.Perm (Fin (2 / 2)) × (Fin (2 / 2) → Bool)) :=
      { toFun := fun pb ↦ (1, fun _ ↦ pb.2), invFun := fun w ↦ (i₀, w.2 i₀),
        left_inv := fun _ ↦ Prod.ext (Fin.ext (by omega)) rfl,
        right_inv := fun w ↦ Prod.ext (Equiv.ext fun _ ↦ Fin.ext (by omega))
          (funext fun _ ↦ congrArg w.2 (Fin.ext (by omega))) }
    rw [← Equiv.sum_comp eqv, Finset.sum_congr rfl fun pb _ ↦ show
      rawCTerm isEv s (weylAct (eqv pb) α) = rawStepTerm isEv s α pb by
      rcases pb with ⟨p, b⟩
      have hp : p = i₀ := Fin.ext (by omega)
      subst hp
      unfold rawCTerm rawStepTerm
      dsimp only
      rw [prod_strictUpper_rank_one rfl, one_mul, show (∏ j ∈ Finset.univ.erase i₀,
          rawBinFac (s ^ 2) (if b then ((α i₀ : ℂ))⁻¹ else (α i₀ : ℂ)) (α j)) = 1 from
        Finset.prod_eq_one fun j hj ↦ absurd (Fin.ext (by omega)) (Finset.mem_erase.mp hj).1,
        mul_one, Fin.prod_univ_one]
      cases b with | false => rfl | true => simp [weylAct, eqv, i₀],
      rawTwoRStep isEv (le_refl (2 / 2)) h1 h2 h3 s, Fin.prod_univ_one]
    simp
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hk
    let eqv : ((Fin (m' + 1 + 1) × Bool) × (Equiv.Perm (Fin (m' + 1)) × (Fin (m' + 1) → Bool))) ≃
        (Equiv.Perm (Fin (m' + 1 + 1)) × (Fin (m' + 1 + 1) → Bool)) :=
      (Equiv.prodProdProdComm _ _ _ _).trans
        (Equiv.prodCongr (Equiv.Perm.decomposeFin' (n := m')).symm (boolConsEquiv (m' + 1)))
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    have hsp (pb : Fin (m' + 1 + 1) × Bool)
        (w' : Equiv.Perm (Fin (m' + 1)) × (Fin (m' + 1) → Bool)) :
        rawCTerm isEv s (weylAct (eqv (pb, w')) α) = rawStepTerm isEv s α pb *
          rawCTerm isEv s (weylAct w' (fun y : Fin (m' + 1) ↦ α (pb.1.succAbove y))) := by
      rcases pb with ⟨p, b⟩
      rcases w' with ⟨e, f⟩
      let β := weylAct (eqv ((p, b), (e, f))) α
      let α' : Fin (m' + 1) → ℂˣ := fun y ↦ α (p.succAbove y)
      have hβ0 : (β 0 : ℂ) = if b then ((α p : ℂ))⁻¹ else (α p : ℂ) := by
        cases b with | false => rfl | true => simp [β, weylAct, eqv, boolConsEquiv]
      have hβs (x : Fin (m' + 1)) : β x.succ = weylAct (e, f) α' x := rfl
      change rawCTerm isEv s β = rawStepTerm isEv s α (p, b) * rawCTerm isEv s (weylAct (e, f) α')
      unfold rawCTerm rawStepTerm
      dsimp only
      rw [Fin.prod_univ_succ (n := m' + 1), Fin.prod_univ_succ (n := m' + 1)]
      have hmed0 : (∏ j ∈ Finset.univ.filter (fun j : Fin (m' + 1 + 1) ↦ 0 < j),
          rawBinFac (s ^ 2) (β 0) (β j)) = ∏ j ∈ Finset.univ.erase p,
            rawBinFac (s ^ 2) (if b then ((α p : ℂ))⁻¹ else (α p : ℂ)) (α j) := by
        rw [(Finset.prod_bij (fun x _ ↦ x.succ) (fun x _ ↦ by simp [Fin.succ_pos])
          (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
          (fun j hj ↦ ⟨j.pred (ne_of_gt (Finset.mem_filter.mp hj).2), Finset.mem_univ _,
            Fin.succ_pred j _⟩) (fun x _ ↦ by rw [hβs])).symm,
          Finset.prod_congr rfl fun x _ ↦ show rawBinFac (s ^ 2) (β 0) (weylAct (e, f) α' x) =
            rawBinFac (s ^ 2) (β 0) (α' (e x)) by
            unfold weylAct rawBinFac
            dsimp only
            by_cases hfx : f x = true
            · simp only [hfx, ↓reduceIte, Units.val_inv_eq_inv_val, inv_inv]
              rw [mul_comm]
            · simp [hfx],
          Equiv.prod_comp e (fun y ↦ rawBinFac (s ^ 2) (β 0) (α' y)), hβ0]
        exact Finset.prod_bij (fun y _ ↦ p.succAbove y)
          (fun y _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne p y, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ (Fin.strictMono_succAbove p).injective h)
          (fun j hj ↦ by
            rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1 with ⟨y, rfl⟩
            exact ⟨y, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      have hmed_t (x : Fin (m' + 1)) :
          (∏ j ∈ Finset.univ.filter (fun j : Fin (m' + 1 + 1) ↦ x.succ < j),
            rawBinFac (s ^ 2) (β x.succ) (β j)) =
          ∏ y ∈ Finset.univ.filter (fun y : Fin (m' + 1) ↦ x < y),
            rawBinFac (s ^ 2) (weylAct (e, f) α' x) (weylAct (e, f) α' y) :=
        (Finset.prod_bij (fun y _ ↦ y.succ) (fun _ hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
          (fun j hj ↦ by
            have hj0 : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos x) (Finset.mem_filter.mp hj).2)
            refine ⟨j.pred hj0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred j hj0⟩
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hj0]
            exact (Finset.mem_filter.mp hj).2) (fun y _ ↦ by rw [hβs, hβs])).symm
      rw [hmed0, Finset.prod_congr rfl fun x _ ↦ hmed_t x, hβ0,
        Finset.prod_congr rfl fun i _ ↦ show rawUnFac isEv s (β i.succ) =
          rawUnFac isEv s (weylAct (e, f) α' i) by rw [hβs i]]
      ring
    have hin (pb : Fin (m' + 1 + 1) × Bool) :
        (∑ w' : Equiv.Perm (Fin (m' + 1)) × (Fin (m' + 1) → Bool),
          rawCTerm isEv s (weylAct (eqv (pb, w')) α)) = rawStepTerm isEv s α pb *
          ∏ i : Fin (m' + 1), (∑ d ∈ Finset.range (i.val + 1), (s ^ 2) ^ d) *
            (1 + (if isEv then s else s ^ 3) * (s ^ 2) ^ i.val) := by
      rw [Finset.sum_congr rfl fun w' _ ↦ hsp pb w', ← Finset.mul_sum]
      exact congrArg _ (ih (fun _ _ hij ↦ h1 _ _ fun h ↦
        hij ((Fin.strictMono_succAbove pb.1).injective h))
        (fun _ _ hij ↦ h2 _ _ fun h ↦ hij ((Fin.strictMono_succAbove pb.1).injective h))
        fun _ ↦ h3 _)
    simp only [hin, ← Finset.sum_mul]
    rw [rawTwoRStep isEv (by omega : 1 ≤ m' + 1 + 1) h1 h2 h3 s,
      Fin.prod_univ_castSucc (n := m' + 1)]
    simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, mul_comm]
/-- Macdonald's constant-term partition of unity for Casselman's unramified c-function on U(m)(F_v)
across all unitary ranks m >= 2 and residue cardinalities q >= 2. -/
theorem casselman_c_sum_eq_one {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {α : Fin (m / 2) → ℂˣ} (hα : IsRegularSatake m α) :
    (∑ w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool),
      casselmanCFun m q (weylAct w α)) = 1 := by
  have hcf (β : Fin (m / 2) → ℂˣ) : casselmanCFun m q β =
      ((poincareSum m q : ℂ))⁻¹ * rawCTerm (decide (m % 2 = 0)) ((q : ℂ)⁻¹) β := by
    unfold casselmanCFun casselmanNum casselmanDenom rawCTerm rawBinFac rawUnFac
    rw [mul_comm (poincareSum m q : ℂ), ← div_div, div_eq_mul_inv _ (poincareSum m q : ℂ),
      mul_comm _ ((poincareSum m q : ℂ))⁻¹, ← div_mul_div_comm, ← Finset.prod_div_distrib,
      ← Finset.prod_div_distrib]
    refine congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun _ _ ↦ ?_)
      (Finset.prod_congr rfl fun _ _ ↦ by
        rcases Nat.mod_two_eq_zero_or_one m with hev | hev
        · simp [hev]
        · simp [hev]))
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [div_mul_div_comm]
      ring_nf
  simp only [hcf, ← Finset.mul_sum]
  rw [rawCSum_eq_prod (decide (m % 2 = 0)) ((q : ℂ)⁻¹) (m / 2) (Nat.div_pos hm (by decide))
    hα.1 hα.2.1 hα.2.2, ← show (poincareSum m q : ℂ) = ∏ i : Fin (m / 2),
      (∑ d ∈ Finset.range (i.val + 1), (((q : ℂ)⁻¹) ^ 2) ^ d) *
        (1 + (if decide (m % 2 = 0) then (q : ℂ)⁻¹ else ((q : ℂ)⁻¹) ^ 3) *
          (((q : ℂ)⁻¹) ^ 2) ^ i.val) by
      unfold poincareSum
      push_cast
      refine Finset.prod_congr rfl fun i _ ↦ congrArg _ ?_
      rcases Nat.mod_two_eq_zero_or_one m with hev | hev
      · simp [hev]
      · simp [hev]]
  exact inv_mul_cancel₀ (by exact_mod_cast (poincareSum_ge_one m hq).2.2)

/-! ### Macdonald Zonal Spherical Function, Hilbert Realization, and Tempered Decay -/

/-- Macdonald's unramified zonal spherical function Omega_pi(varpi^mu) on U(m)(F_v). -/
noncomputable def macdonaldZonal (m q : ℕ) (α : Fin (m / 2) → ℂˣ) (μ : Fin (m / 2) → ℕ) : ℂ :=
  (sqrtDeltaB m q μ : ℂ) * ∑ w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool),
    casselmanCFun m q (weylAct w α) * torusMonomial (weylAct w α) μ
/-- Identity normalization Omega_pi(1) = 1 of Macdonald's spherical function for m >= 2, q >= 2. -/
theorem macdonaldZonal_zero {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {α : Fin (m / 2) → ℂˣ} (hα : IsRegularSatake m α) : macdonaldZonal m q α 0 = 1 := by
  simp only [macdonaldZonal, sqrtDeltaB_zero, Complex.ofReal_one, torusMonomial_zero, mul_one,
    one_mul]
  exact casselman_c_sum_eq_one hm hq hα
/-- Full hyperoctahedral Weyl invariance of Macdonald's zonal spherical function. -/
theorem macdonaldZonal_weyl_inv (m q : ℕ) (w₀ : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool))
    (α : Fin (m / 2) → ℂˣ) (μ : Fin (m / 2) → ℕ) :
    macdonaldZonal m q (weylAct w₀ α) μ = macdonaldZonal m q α μ := by
  unfold macdonaldZonal
  refine congrArg _ ?_
  let eqv : (Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) ≃
      (Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) :=
    { toFun := fun w ↦ weylMul w (weylInv w₀), invFun := fun w ↦ weylMul w w₀,
      left_inv := fun u ↦ (weylMul_assoc _ _ _).trans
        ((congrArg _ (weylMul_inv_pair w₀).1).trans (weylMul_id_right u)),
      right_inv := fun u ↦ (weylMul_assoc _ _ _).trans
        ((congrArg _ (weylMul_inv_pair w₀).2).trans (weylMul_id_right u)) }
  rw [← Equiv.sum_comp eqv]
  exact Finset.sum_congr rfl fun w _ ↦ by
    simp only [eqv, Equiv.coe_fn_mk, weylAct_mul, (weylAct_inv_cancel w₀ α).1]
/-- Contragredient Satake inversion invariance of Macdonald's spherical function on U(m)(F_v). -/
theorem macdonaldZonal_contragred (m q : ℕ) (α : Fin (m / 2) → ℂˣ) (μ : Fin (m / 2) → ℕ) :
    macdonaldZonal m q (fun i ↦ (α i)⁻¹) μ = macdonaldZonal m q α μ :=
  macdonaldZonal_weyl_inv m q (1, fun _ ↦ true) α μ
/-- Unramified spherical Hecke algebra eigenvalue of the double-coset indicator 1_{K varpi^mu K}. -/
noncomputable def satakeHeckeEig (m q : ℕ) (α : Fin (m / 2) → ℂˣ) (μ : Fin (m / 2) → ℕ) : ℂ :=
  (cartanShellVol m q μ : ℂ) * macdonaldZonal m q α μ
private theorem rankOne_hecke_sum {m q : ℕ} (hm : m = 2 ∨ m = 3) (hq : 2 ≤ q)
    (α : Fin (m / 2) → ℂˣ) : satakeHeckeEig m q α (fun _ ↦ 1) = ((q : ℂ) ^ (m - 1)) * ∑ b : Bool,
      let z : ℂ := if b then ((α ⟨0, by omega⟩ : ℂ))⁻¹ else (α ⟨0, by omega⟩ : ℂ)
      ((if m % 2 = 0 then 1 - (q : ℂ)⁻¹ * z⁻¹
        else (1 - (q : ℂ)⁻¹ ^ 2 * z⁻¹) * (1 + (q : ℂ)⁻¹ * z⁻¹)) /
        (if m % 2 = 0 then 1 - z⁻¹ else 1 - (z⁻¹) ^ 2)) * z := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq)
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hp_ne : (poincareSum m q : ℂ) ≠ 0 := by exact_mod_cast (poincareSum_ge_one m hq).2.2
  have hcf (β : Fin (m / 2) → ℂˣ) : casselmanCFun m q β * torusMonomial β (fun _ ↦ 1) =
      ((poincareSum m q : ℂ))⁻¹ * (((if m % 2 = 0 then 1 - (q : ℂ)⁻¹ * (β ⟨0, by omega⟩ : ℂ)⁻¹
        else (1 - (q : ℂ)⁻¹ ^ 2 * (β ⟨0, by omega⟩ : ℂ)⁻¹) *
          (1 + (q : ℂ)⁻¹ * (β ⟨0, by omega⟩ : ℂ)⁻¹)) /
        (if m % 2 = 0 then 1 - (β ⟨0, by omega⟩ : ℂ)⁻¹
          else 1 - ((β ⟨0, by omega⟩ : ℂ)⁻¹) ^ 2)) * (β ⟨0, by omega⟩ : ℂ)) := by
    unfold casselmanCFun casselmanNum casselmanDenom torusMonomial
    rcases hm with rfl | rfl
    · rw [prod_strictUpper_rank_one rfl, prod_strictUpper_rank_one rfl, one_mul, one_mul,
        Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one, pow_one]
      change _ = ((poincareSum 2 q : ℂ))⁻¹ * (((if 2 % 2 = 0 then 1 - (q : ℂ)⁻¹ * (β 0 : ℂ)⁻¹
        else (1 - (q : ℂ)⁻¹ ^ 2 * (β 0 : ℂ)⁻¹) * (1 + (q : ℂ)⁻¹ * (β 0 : ℂ)⁻¹)) /
        (if 2 % 2 = 0 then 1 - (β 0 : ℂ)⁻¹ else 1 - ((β 0 : ℂ)⁻¹) ^ 2)) * (β 0 : ℂ))
      ring
    · rw [prod_strictUpper_rank_one rfl, prod_strictUpper_rank_one rfl, one_mul, one_mul,
        Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one, pow_one]
      change _ = ((poincareSum 3 q : ℂ))⁻¹ * (((if 3 % 2 = 0 then 1 - (q : ℂ)⁻¹ * (β 0 : ℂ)⁻¹
        else (1 - (q : ℂ)⁻¹ ^ 2 * (β 0 : ℂ)⁻¹) * (1 + (q : ℂ)⁻¹ * (β 0 : ℂ)⁻¹)) /
        (if 3 % 2 = 0 then 1 - (β 0 : ℂ)⁻¹ else 1 - ((β 0 : ℂ)⁻¹) ^ 2)) * (β 0 : ℂ))
      ring
  have hvs : (cartanShellVol m q (fun _ ↦ 1) : ℂ) * (sqrtDeltaB m q (fun _ ↦ 1) : ℂ) =
      ((q : ℂ) ^ (m - 1)) * (poincareSum m q : ℂ) := by
    unfold cartanShellVol cartanDeltaB sqrtDeltaB
    rw [cartanStabSum_strictAnti_pos m q (fun _ _ hij ↦ absurd (Fin.ext (by omega)) (ne_of_lt hij))
      (fun _ ↦ Nat.zero_lt_one), div_one]
    rcases hm with rfl | rfl
    · rw [show twoRhoPair 2 (fun _ ↦ 1) = 2 by decide, ← zpow_neg, neg_neg, zpow_neg, zpow_natCast,
        zpow_natCast, Real.sq_sqrt hq_pos.le]
      push_cast
      field_simp [hq_ne]
    · rw [show twoRhoPair 3 (fun _ ↦ 1) = 4 by decide, ← zpow_neg, neg_neg, zpow_neg, zpow_natCast,
        zpow_natCast, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, Real.sq_sqrt hq_pos.le]
      push_cast
      field_simp [hq_ne]
  unfold satakeHeckeEig macdonaldZonal
  rw [← mul_assoc, hvs, ← Equiv.sum_comp (rankOneWeylEquiv (by omega)),
    Finset.sum_congr rfl fun b _ ↦ hcf _, ← Finset.mul_sum, ← mul_assoc,
    mul_assoc ((q : ℂ) ^ (m - 1)), mul_inv_cancel₀ hp_ne, mul_one]
  exact congrArg _ (Finset.sum_congr rfl fun b _ ↦ by
    cases b with | false => rfl | true => simp [rankOneWeylEquiv, weylAct])
/-- Explicit Satake Laurent-polynomial eigenvalue on the fundamental Cartan shell of U(2)(F_v). -/
theorem satakeHeckeEig_u2_min {q : ℕ} (hq : 2 ≤ q) {α : Fin (2 / 2) → ℂˣ}
    (hα : IsRegularSatake 2 α) : satakeHeckeEig 2 q α (fun _ ↦ 1) =
      (q : ℂ) * ((α ⟨0, by decide⟩ : ℂ) + ((α ⟨0, by decide⟩ : ℂ))⁻¹) + ((q : ℂ) - 1) := by
  let z : ℂ := (α ⟨0, by decide⟩ : ℂ)
  have hz0 : z ≠ 0 := Units.ne_zero _
  have hzs1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    hα.2.2 ⟨0, by decide⟩ (by rw [show (α ⟨0, by decide⟩ : ℂ) = z from rfl, h, one_pow])
  have hzi1 : 1 - z⁻¹ ≠ 0 := fun h ↦ hzs1 (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp h).symm))
  have hz1s : 1 - z ≠ 0 := fun h ↦ hzs1 (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq).ne'
  rw [rankOne_hecke_sum (Or.inl rfl) hq α, Fintype.sum_bool]
  simp only [show 2 - 1 = 1 from rfl, pow_one, Nat.mod_self, ↓reduceIte, Bool.false_eq_true,
    inv_inv]
  change (q : ℂ) * (((1 - (q : ℂ)⁻¹ * z) / (1 - z)) * z⁻¹ +
    ((1 - (q : ℂ)⁻¹ * z⁻¹) / (1 - z⁻¹)) * z) = (q : ℂ) * (z + z⁻¹) + ((q : ℂ) - 1)
  apply eq_of_sub_eq_zero
  field_simp [hq_ne, hz0, hzi1, hz1s, hzs1]
  ring
/-- Explicit Satake Laurent-polynomial eigenvalue on the fundamental Cartan shell of U(3)(F_v). -/
theorem satakeHeckeEig_u3_min {q : ℕ} (hq : 2 ≤ q) {α : Fin (3 / 2) → ℂˣ}
    (hα : IsRegularSatake 3 α) : satakeHeckeEig 3 q α (fun _ ↦ 1) =
      ((q : ℂ) ^ 2) * ((α ⟨0, by decide⟩ : ℂ) + ((α ⟨0, by decide⟩ : ℂ))⁻¹) + ((q : ℂ) - 1) := by
  let z : ℂ := (α ⟨0, by decide⟩ : ℂ)
  have hz0 : z ≠ 0 := Units.ne_zero _
  have hz_sq : z ^ 2 ≠ 1 := hα.2.2 ⟨0, by decide⟩
  have hz2s : 1 - z ^ 2 ≠ 0 := fun h ↦ hz_sq (sub_eq_zero.mp h).symm
  have hzi2 : 1 - (z⁻¹) ^ 2 ≠ 0 := fun h ↦
    hz_sq (inv_eq_one.mp (by rw [← inv_pow, (sub_eq_zero.mp h).symm]))
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hq).ne'
  rw [rankOne_hecke_sum (Or.inr rfl) hq α, Fintype.sum_bool]
  simp only [show (3 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, Bool.false_eq_true, inv_inv]
  change ((q : ℂ) ^ 2) * ((((1 - (q : ℂ)⁻¹ ^ 2 * z) * (1 + (q : ℂ)⁻¹ * z)) / (1 - z ^ 2)) * z⁻¹ +
    (((1 - (q : ℂ)⁻¹ ^ 2 * z⁻¹) * (1 + (q : ℂ)⁻¹ * z⁻¹)) / (1 - (z⁻¹) ^ 2)) * z) =
    ((q : ℂ) ^ 2) * (z + z⁻¹) + ((q : ℂ) - 1)
  apply eq_of_sub_eq_zero
  field_simp [hq_ne, hz0, hz2s, hzi2]
  ring
/-- Normalized unit spherical vector in the finite-dimensional Casselman-Iwahori Hilbert module. -/
noncomputable def zonalSphericalVec (m : ℕ) :
    EuclideanSpace ℂ (Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) :=
  WithLp.toLp 2 fun _ ↦
    (((Real.sqrt (Fintype.card (Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) : ℝ))⁻¹ : ℝ) : ℂ)
/-- Casselman-Iwahori diagonal operator realizing unramified Cartan translations on Hilbert L2. -/
noncomputable def casselmanMatrixOp (m q : ℕ) (α : Fin (m / 2) → ℂˣ) (μ : Fin (m / 2) → ℕ) :
    EuclideanSpace ℂ (Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) →L[ℂ]
      EuclideanSpace ℂ (Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun w ↦
        ((Fintype.card (Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) : ℂ) *
          (sqrtDeltaB m q μ : ℂ) * casselmanCFun m q (weylAct w α) *
            torusMonomial (weylAct w α) μ) * x.ofLp w
      map_add' := fun x y ↦ PiLp.ext fun w ↦ by simp [mul_add]
      map_smul' := fun c x ↦ PiLp.ext fun w ↦ by simp [mul_left_comm] }
/-- For rank m >= 2, the spherical vector has Hilbert norm 1 and is nonzero. -/
theorem zonalSphericalVec_norm {m : ℕ} (hm : 2 ≤ m) :
    ‖zonalSphericalVec m‖ = 1 ∧ zonalSphericalVec m ≠ 0 := by
  have : Nonempty (Fin (m / 2)) := ⟨⟨0, Nat.div_pos hm (by decide)⟩⟩
  have hrp : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : ‖zonalSphericalVec m‖ = 1 := by
    rw [EuclideanSpace.norm_eq, zonalSphericalVec]
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, inv_pow, Real.sq_sqrt hrp.le, mul_inv_cancel₀ hrp.ne', Real.sqrt_one]
  refine ⟨hnorm, fun h0 ↦ ?_⟩
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm
/-- Hilbert inner-product matrix-coefficient realization of Macdonald's spherical function. -/
theorem macdonald_matrix_coeff {m : ℕ} (hm : 2 ≤ m) (q : ℕ)
    (α : Fin (m / 2) → ℂˣ) (μ : Fin (m / 2) → ℕ) (c : ℂ) :
    @inner ℂ _ _ (c • zonalSphericalVec m) (casselmanMatrixOp m q α μ (c • zonalSphericalVec m)) =
      (‖c • zonalSphericalVec m‖ : ℂ) ^ 2 * macdonaldZonal m q α μ := by
  let N : ℕ := Fintype.card (Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool))
  have hcp : 0 < N := by
    have : Nonempty (Fin (m / 2)) := ⟨⟨0, Nat.div_pos hm (by decide)⟩⟩
    exact Fintype.card_pos
  have hrp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hcp
  have hc_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hcp.ne'
  have hring (a d x y b : ℂ) : (a * d * x * y * b) * b = (a * (b * b)) * (d * (x * y)) := by ring
  rw [map_smul, inner_smul_left, inner_smul_right, norm_smul, (zonalSphericalVec_norm hm).1,
    mul_one]
  have hunit : @inner ℂ _ _ (zonalSphericalVec m)
      (casselmanMatrixOp m q α μ (zonalSphericalVec m)) = macdonaldZonal m q α μ := by
    rw [PiLp.inner_apply, macdonaldZonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [zonalSphericalVec, casselmanMatrixOp, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, RCLike.inner_apply, Complex.conj_ofReal]
    have hsq : ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ)) =
        ((N : ℂ))⁻¹ := by
      rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hrp.le, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    change ((N : ℂ) * (sqrtDeltaB m q μ : ℂ) * casselmanCFun m q (weylAct w α) *
      torusMonomial (weylAct w α) μ * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ)) *
        (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) = _
    rw [hring, hsq, mul_inv_cancel₀ hc_ne, one_mul]
  rw [hunit, ← mul_assoc, Complex.conj_mul']
/-- Temperedness predicate placing all unramified Satake parameters on the unit circle (S^1)^r. -/
def IsTemperedSatake {r : ℕ} (α : Fin r → ℂˣ) : Prop := ∀ i : Fin r, ‖(α i : ℂ)‖ = 1
/-- Every Weyl-translated torus monomial has modulus 1 on the tempered Satake torus. -/
theorem tempered_torus_norm_one {r : ℕ} {α : Fin r → ℂˣ} (hα : IsTemperedSatake α)
    (w : Equiv.Perm (Fin r) × (Fin r → Bool)) (μ : Fin r → ℕ) :
    ‖torusMonomial (weylAct w α) μ‖ = 1 := by
  rw [torusMonomial, norm_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hwn : ‖(weylAct w α i : ℂ)‖ = 1 := by
    unfold weylAct
    cases w.2 i with | false => exact hα (w.1 i) | true => simp [norm_inv, hα (w.1 i)]
  rw [norm_pow, hwn, one_pow]
/-- Hermitian real-valuedness of Macdonald's spherical function on the tempered torus (S^1)^r. -/
theorem macdonaldZonal_hermitian (m q : ℕ) {α : Fin (m / 2) → ℂˣ}
    (hα : IsTemperedSatake α) (μ : Fin (m / 2) → ℕ) :
    starRingEnd ℂ (macdonaldZonal m q α μ) = macdonaldZonal m q α μ ∧
      (macdonaldZonal m q α μ).im = 0 := by
  have hcu (i : Fin (m / 2)) : starRingEnd ℂ (α i : ℂ) = ((α i : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα i, one_pow, Complex.ofReal_one])
  have hcw (w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool)) (i : Fin (m / 2)) :
      starRingEnd ℂ (weylAct w α i : ℂ) = (weylAct w (fun k ↦ (α k)⁻¹) i : ℂ) := by
    unfold weylAct
    cases w.2 i with | false => simp [hcu (w.1 i)] | true => simp [hcu (w.1 i)]
  have hcz : starRingEnd ℂ (macdonaldZonal m q α μ) =
      macdonaldZonal m q (fun k ↦ (α k)⁻¹) μ := by
    unfold macdonaldZonal casselmanCFun casselmanNum casselmanDenom torusMonomial
    simp only [map_mul, Complex.conj_ofReal, map_sum, map_div₀, map_prod, map_sub, map_one,
      map_inv₀, map_pow, map_natCast, hcw]
    rcases Nat.mod_two_eq_zero_or_one m with hev | hev
    · simp [hev, hcw]
    · simp [hev, hcw]
  have hreal : starRingEnd ℂ (macdonaldZonal m q α μ) = macdonaldZonal m q α μ := by
    rw [hcz, macdonaldZonal_contragred]
  exact ⟨hreal, Complex.conj_eq_iff_im.mp hreal⟩
/-- Macdonald's tempered spherical decay bound against sqrtDeltaB on (S^1)^r. -/
theorem macdonald_tempered_bound (m : ℕ) {q : ℕ} (hq : 2 ≤ q) {α : Fin (m / 2) → ℂˣ}
    (hα : IsTemperedSatake α) (μ : Fin (m / 2) → ℕ) :
    ‖macdonaldZonal m q α μ‖ ≤ (∑ w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool),
      ‖casselmanCFun m q (weylAct w α)‖) * sqrtDeltaB m q μ := by
  have hpos := (sqrtDeltaB_pos m hq μ).1
  rw [macdonaldZonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (le_of_eq ?_)) hpos.le
  exact Finset.sum_congr rfl fun w _ ↦ by rw [norm_mul, tempered_torus_norm_one hα w μ, mul_one]
/-- Exponential decay bound sqrtDeltaB <= (sqrt q)^(-L1(mu)) and strict contraction below 1. -/
theorem sqrtDeltaB_geom_decay (m : ℕ) {q : ℕ} (hq : 2 ≤ q) {μ : Fin (m / 2) → ℕ} (hμ : μ ≠ 0) :
    sqrtDeltaB m q μ ≤ (Real.sqrt (q : ℝ))⁻¹ ^ coweightL1Norm μ ∧ sqrtDeltaB m q μ < 1 := by
  have hinv_lt1 : (Real.sqrt (q : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by
    norm_num
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hq)))
  have hinv_nn : 0 ≤ (Real.sqrt (q : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [show sqrtDeltaB m q μ = (Real.sqrt (q : ℝ))⁻¹ ^ twoRhoPair m μ by
    rw [sqrtDeltaB, zpow_neg, zpow_natCast, inv_pow]]
  have hle : (Real.sqrt (q : ℝ))⁻¹ ^ twoRhoPair m μ ≤ (Real.sqrt (q : ℝ))⁻¹ ^ coweightL1Norm μ :=
    pow_le_pow_of_le_one hinv_nn hinv_lt1.le
      (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (twoRhoPair_ge_two_l1 m μ))
  exact ⟨hle, lt_of_le_of_lt hle (pow_lt_one₀ hinv_nn hinv_lt1 (coweightL1Norm_pos hμ).ne')⟩
/-- Asymptotic vanishing of Macdonald's spherical function along any nonzero coweight ray. -/
theorem macdonaldZonal_tendsto_zero (m : ℕ) {q : ℕ} (hq : 2 ≤ q) {α : Fin (m / 2) → ℂˣ}
    (hα : IsTemperedSatake α) {μ : Fin (m / 2) → ℕ} (hμ : μ ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ macdonaldZonal m q α (n • μ)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpow (n : ℕ) : sqrtDeltaB m q (n • μ) = (sqrtDeltaB m q μ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [succ_nsmul, sqrtDeltaB_add m hq, ih, pow_succ]
  let C : ℝ := ∑ w : Equiv.Perm (Fin (m / 2)) × (Fin (m / 2) → Bool),
    ‖casselmanCFun m q (weylAct w α)‖
  have hlim : Filter.Tendsto (fun n : ℕ ↦ C * (sqrtDeltaB m q μ) ^ n) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (Filter.Tendsto.const_mul C
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sqrtDeltaB_pos m hq μ).1.le
        (sqrtDeltaB_geom_decay m hq hμ).2))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  rw [← hpow n]
  exact macdonald_tempered_bound m hq hα (n • μ)

/-! ### Unramified Satake Pairs, Ground Instances on U(2), U(3), U(4), and Sharpness -/

/-- Unramified spherical Hecke parameter record pairing residue cardinality with Satake roots. -/
structure SatakeHeckePair (m : ℕ) where
  /-- Residue field cardinality q = |o_{F_v} / p_{F_v}|. -/
  resCard : ℕ
  /-- Unramified Satake parameter tuple in (Units Complex)^(m / 2). -/
  satake : Fin (m / 2) → ℂˣ
/-- Extensionality principle for unramified spherical Hecke parameter pairs. -/
@[scoped ext] theorem satakeHeckePair_ext {m : ℕ} {P Q : SatakeHeckePair m}
    (hq : P.resCard = Q.resCard) (hs : P.satake = Q.satake) : P = Q := by
  match P, Q with | ⟨_, _⟩, ⟨_, _⟩ => exact congrArg₂ _ hq hs
/-- Canonical inhabited structure on SatakeHeckePair at residue cardinality 4 and imaginary unit. -/
noncomputable scoped instance instInhabitedSatakePair (m : ℕ) : Inhabited (SatakeHeckePair m) :=
  ⟨⟨4, fun _ ↦ Units.mk0 Complex.I Complex.I_ne_zero⟩⟩
/-- Regularity predicate on SatakeHeckePair enforcing m >= 2, q >= 2, and root-wall regularity. -/
def IsRegularHeckePair {m : ℕ} (P : SatakeHeckePair m) : Prop :=
  2 ≤ m ∧ 2 ≤ P.resCard ∧ IsRegularSatake m P.satake
/-- Tempered regularity predicate on SatakeHeckePair placing all Satake roots on (S^1)^(m/2). -/
def IsTemperedHeckePair {m : ℕ} (P : SatakeHeckePair m) : Prop :=
  IsRegularHeckePair P ∧ IsTemperedSatake P.satake
/-- Evaluation of Macdonald's zonal spherical function associated to a SatakeHeckePair. -/
noncomputable def satakePairZonal {m : ℕ} (P : SatakeHeckePair m) (μ : Fin (m / 2) → ℕ) : ℂ :=
  macdonaldZonal m P.resCard P.satake μ

/-- Closed ground Satake pair for U(2) at q = 4 with regular unit-circle parameter i. -/
noncomputable def satakePairU2 : SatakeHeckePair 2 :=
  ⟨4, fun _ ↦ Units.mk0 Complex.I Complex.I_ne_zero⟩

/-- Closed ground Satake pair for U(3) (type BC_1) at q = 4 with regular parameter i. -/
noncomputable def satakePairU3 : SatakeHeckePair 3 :=
  ⟨4, fun _ ↦ Units.mk0 Complex.I Complex.I_ne_zero⟩

/-- Closed ground Satake pair for U(4) (type C_2) at q = 3 with distinct S^1 roots (i, (3+4i)/5). -/
noncomputable def satakePairU4 : SatakeHeckePair 4 := ⟨3, ![Units.mk0 Complex.I Complex.I_ne_zero,
    Units.mk0 ((3 + 4 * Complex.I) / 5) fun h ↦ by
      have hre := congrArg Complex.re h
      norm_num at hre]⟩

/-- Regularity and temperedness verification for the closed U(2) ground Satake pair. -/
theorem satakePairU2_regular :
    IsRegularSatake 2 satakePairU2.satake ∧ IsTemperedSatake satakePairU2.satake ∧
      IsRegularHeckePair satakePairU2 ∧ IsTemperedHeckePair satakePairU2 := by
  have hr : IsRegularSatake 2 satakePairU2.satake :=
    ⟨fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij, fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij,
      fun _ ↦ by norm_num [satakePairU2]⟩
  have ht : IsTemperedSatake satakePairU2.satake := fun _ ↦ by simp [satakePairU2]
  exact ⟨hr, ht, ⟨by decide, by decide, hr⟩, ⟨⟨by decide, by decide, hr⟩, ht⟩⟩

/-- Ground spherical harmonic evaluation on U(2) (m = 2, q = 4, alpha_0 = i). -/
theorem satakePairU2_props : poincareSum 2 satakePairU2.resCard = 5 / 4 ∧
      cartanShellVol 2 satakePairU2.resCard (fun _ ↦ 1) = 20 ∧
      satakePairZonal satakePairU2 0 = 1 ∧ satakePairZonal satakePairU2 (fun _ ↦ 1) = 3 / 20 := by
  have hp2 : poincareSum 2 4 = 5 / 4 := by norm_num [poincareSum, Fin.prod_univ_one]
  have hv2 : cartanShellVol 2 4 (fun _ ↦ 1) = 20 := by
    rw [cartanShellVol, cartanDeltaB, show twoRhoPair 2 (fun _ ↦ 1) = 2 by decide, hp2,
      cartanStabSum_strictAnti_pos 2 4 (fun _ _ hij ↦ absurd (Fin.ext (by omega)) (ne_of_lt hij))
        (fun _ ↦ Nat.zero_lt_one)]
    norm_num
  have heig := satakeHeckeEig_u2_min (by decide : 2 ≤ 4) satakePairU2_regular.1
  rw [satakeHeckeEig, hv2, show (satakePairU2.satake ⟨0, by decide⟩ : ℂ) +
    ((satakePairU2.satake ⟨0, by decide⟩ : ℂ))⁻¹ = 0 by simp [satakePairU2]] at heig
  push_cast at heig
  refine ⟨hp2, hv2, macdonaldZonal_zero (by decide) (by decide) satakePairU2_regular.1, ?_⟩
  change macdonaldZonal 2 4 satakePairU2.satake (fun _ ↦ 1) = 3 / 20
  linear_combination (1 / 20 : ℂ) * heig

/-- Regularity and temperedness verification for the closed U(3) (type BC_1) ground Satake pair. -/
theorem satakePairU3_regular :
    IsRegularSatake 3 satakePairU3.satake ∧ IsTemperedSatake satakePairU3.satake ∧
      IsRegularHeckePair satakePairU3 ∧ IsTemperedHeckePair satakePairU3 := by
  have hr : IsRegularSatake 3 satakePairU3.satake :=
    ⟨fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij, fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij,
      fun _ ↦ by norm_num [satakePairU3]⟩
  have ht : IsTemperedSatake satakePairU3.satake := fun _ ↦ by simp [satakePairU3]
  exact ⟨hr, ht, ⟨by decide, by decide, hr⟩, ⟨⟨by decide, by decide, hr⟩, ht⟩⟩

/-- Ground spherical harmonic evaluation on U(3) (m = 3, type BC_1, q = 4, alpha_0 = i). -/
theorem satakePairU3_props : poincareSum 3 satakePairU3.resCard = 65 / 64 ∧
      cartanShellVol 3 satakePairU3.resCard (fun _ ↦ 1) = 260 ∧
      satakePairZonal satakePairU3 0 = 1 ∧ satakePairZonal satakePairU3 (fun _ ↦ 1) = 3 / 260 := by
  have hp3 : poincareSum 3 4 = 65 / 64 := by norm_num [poincareSum, Fin.prod_univ_one]
  have hv3 : cartanShellVol 3 4 (fun _ ↦ 1) = 260 := by
    rw [cartanShellVol, cartanDeltaB, show twoRhoPair 3 (fun _ ↦ 1) = 4 by decide, hp3,
      cartanStabSum_strictAnti_pos 3 4 (fun _ _ hij ↦ absurd (Fin.ext (by omega)) (ne_of_lt hij))
        (fun _ ↦ Nat.zero_lt_one)]
    norm_num
  have heig := satakeHeckeEig_u3_min (by decide : 2 ≤ 4) satakePairU3_regular.1
  rw [satakeHeckeEig, hv3, show (satakePairU3.satake ⟨0, by decide⟩ : ℂ) +
    ((satakePairU3.satake ⟨0, by decide⟩ : ℂ))⁻¹ = 0 by simp [satakePairU3]] at heig
  push_cast at heig
  refine ⟨hp3, hv3, macdonaldZonal_zero (by decide) (by decide) satakePairU3_regular.1, ?_⟩
  change macdonaldZonal 3 4 satakePairU3.satake (fun _ ↦ 1) = 3 / 260
  linear_combination (1 / 260 : ℂ) * heig

/-- Regularity and temperedness verification for the closed U(4) (type C_2) ground Satake pair. -/
theorem satakePairU4_regular :
    IsRegularSatake 4 satakePairU4.satake ∧ IsTemperedSatake satakePairU4.satake ∧
      IsRegularHeckePair satakePairU4 ∧ IsTemperedHeckePair satakePairU4 := by
  have hr : IsRegularSatake 4 satakePairU4.satake := by
    refine ⟨fun i j hij heq ↦ ?_, fun i j hij hmul ↦ ?_, fun i ↦ ?_⟩
    · have hre := congrArg (Complex.re ∘ Units.val) heq
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact hij rfl
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => norm_num [Function.comp_apply, satakePairU4] at hre
    · have hre := congrArg Complex.re hmul
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact hij rfl
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => norm_num [satakePairU4] at hre
    · fin_cases i
      · norm_num [satakePairU4]
      · intro h
        have hre := congrArg Complex.re h
        norm_num [satakePairU4, sq] at hre
  have ht : IsTemperedSatake satakePairU4.satake := fun i ↦ by
    fin_cases i
    · simp [satakePairU4]
    · have hsq : Complex.normSq ((3 + 4 * Complex.I) / 5) = 1 := by
        rw [map_div₀, Complex.normSq_apply, Complex.normSq_apply]
        norm_num
      rw [show (satakePairU4.satake ⟨1, by decide⟩ : ℂ) = (3 + 4 * Complex.I) / 5 from rfl,
        Complex.norm_def, hsq, Real.sqrt_one]
  exact ⟨hr, ht, ⟨by decide, by decide, hr⟩, ⟨⟨by decide, by decide, hr⟩, ht⟩⟩

/-- Ground spherical harmonic evaluation on U(4) (m = 4, r = 2, q = 3) at coweight ![2, 1]. -/
theorem satakePairU4_props : poincareSum 4 satakePairU4.resCard = 1120 / 729 ∧
      (∑ w, casselmanCFun 4 satakePairU4.resCard (weylAct w satakePairU4.satake)) = 1 ∧
      satakePairZonal satakePairU4 0 = 1 ∧ satakePairZonal satakePairU4 ![2, 1] = 83 / 850500 := by
  have hp4 : poincareSum 4 3 = 1120 / 729 := by
    rw [poincareSum, Fin.prod_univ_two]
    norm_num
  have hz21 : satakePairZonal satakePairU4 ![2, 1] = 83 / 850500 := by
    unfold satakePairZonal macdonaldZonal
    change (sqrtDeltaB 4 3 ![2, 1] : ℂ) * ∑ w : Equiv.Perm (Fin 2) × (Fin 2 → Bool),
      casselmanCFun 4 3 (weylAct w satakePairU4.satake) *
        torusMonomial (weylAct w satakePairU4.satake) ![2, 1] = 83 / 850500
    have hsq4 : sqrtDeltaB 4 3 ![2, 1] = 1 / 2187 := by
      unfold sqrtDeltaB
      rw [show twoRhoPair 4 ![2, 1] = 14 by decide, zpow_neg, zpow_natCast,
        show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
      norm_num [Real.sq_sqrt]
    let peqv : Bool ≃ Equiv.Perm (Fin 2) :=
      { toFun := fun b ↦ if b then Equiv.swap 0 1 else 1, invFun := fun σ ↦ decide (σ 0 = 1),
        left_inv := by decide, right_inv := by decide }
    let feqv : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun bb ↦ ![bb.1, bb.2], invFun := fun f ↦ (f 0, f 1),
        left_inv := fun _ ↦ Prod.ext rfl rfl,
        right_inv := fun f ↦ funext fun i ↦ by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
    have hm2 (β : Fin 2 → ℂˣ) : casselmanCFun 4 3 β * torusMonomial β ![2, 1] =
        ((1120 / 729 : ℂ))⁻¹ * ((((1 - (1 / 9 : ℂ) * ((β 0 : ℂ)⁻¹ * (β 1 : ℂ))) *
          (1 - (1 / 9 : ℂ) * ((β 0 : ℂ)⁻¹ * (β 1 : ℂ)⁻¹))) *
          ((1 - (1 / 3 : ℂ) * (β 0 : ℂ)⁻¹) * (1 - (1 / 3 : ℂ) * (β 1 : ℂ)⁻¹))) /
          (((1 - (β 0 : ℂ)⁻¹ * (β 1 : ℂ)) * (1 - (β 0 : ℂ)⁻¹ * (β 1 : ℂ)⁻¹)) *
            ((1 - (β 0 : ℂ)⁻¹) * (1 - (β 1 : ℂ)⁻¹)))) * ((β 0 : ℂ) ^ 2 * (β 1 : ℂ)) := by
      unfold casselmanCFun casselmanNum casselmanDenom torusMonomial
      rw [hp4, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
        Fin.prod_univ_two, show Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} by
          decide, show Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ by decide]
      simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, show (4 : ℕ) % 2 = 0 from rfl,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, div_eq_mul_inv, mul_inv]
      push_cast
      ring
    rw [hsq4, ← Equiv.sum_comp (Equiv.prodCongr peqv feqv), Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Equiv.prodCongr_apply, Prod.map_apply, hm2,
      peqv, feqv, Equiv.coe_fn_mk, weylAct, satakePairU4, ↓reduceIte, Bool.false_eq_true,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.Perm.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num [Complex.ext_iff, Complex.normSq_apply, sq, div_eq_mul_inv]
  exact ⟨hp4, casselman_c_sum_eq_one (by decide) (by decide) satakePairU4_regular.1,
    macdonaldZonal_zero (by decide) (by decide) satakePairU4_regular.1, hz21⟩

/-- Closed ground operator identities on concrete U(2) and U(4) spherical objects. -/
theorem macdonald_ground_ops : cartanStabSum 4 3 ![2, 1] = 1 ∧
      weylMul (weylInv (Equiv.swap (0 : Fin 2) 1, ![true, false]))
        (Equiv.swap (0 : Fin 2) 1, ![true, false]) = (1, fun _ ↦ false) ∧
      (cartanRhoWeight 4 0 = 6 ∧
        IsWeylCoweightStab ((1, fun _ ↦ false) : Equiv.Perm (Fin 2) × (Fin 2 → Bool)) ![2, 1]) ∧
      @inner ℂ _ _ (zonalSphericalVec 2)
        (casselmanMatrixOp 2 4 satakePairU2.satake (fun _ ↦ 1) (zonalSphericalVec 2)) = 3 / 20 := by
  have hm_op := macdonald_matrix_coeff (by decide : 2 ≤ 2) 4 satakePairU2.satake (fun _ ↦ 1) 1
  simp only [one_smul, (zonalSphericalVec_norm (by decide : 2 ≤ 2)).1, Complex.ofReal_one,
    one_pow, one_mul] at hm_op
  rw [show macdonaldZonal 2 4 satakePairU2.satake (fun _ ↦ 1) = 3 / 20 from
    satakePairU2_props.2.2.2] at hm_op
  exact ⟨cartanStabSum_strictAnti_pos 4 3 (by decide) (by decide), (weylMul_inv_pair _).1,
    ⟨by decide, ⟨fun _ ↦ rfl, fun _ h ↦ Bool.noConfusion h⟩⟩, hm_op⟩

/-! ### Unconditional Hypothesis-Sharpness Counterexamples -/

/-- Singular Satake parameter alpha = 1 on the long-root reflection wall of U(2) and U(3). -/
def satakeSingularWall : Fin (2 / 2) → ℂˣ := fun _ ↦ 1

/-- Singular wall vanishing of Casselman's denominator on both U(2) and U(3). -/
theorem satakeSingularWall_denom :
    casselmanDenom 2 4 satakeSingularWall = 0 ∧ casselmanDenom 3 4 satakeSingularWall = 0 :=
  ⟨by simp [casselmanDenom, satakeSingularWall], by simp [casselmanDenom, satakeSingularWall]⟩

/-- Singular wall evaluation of Casselman's numerator on U(2) (3/4) and U(3) (75/64). -/
theorem satakeSingularWall_num :
    casselmanNum 2 4 satakeSingularWall = 3 / 4 ∧ casselmanNum 3 4 satakeSingularWall = 75 / 64 :=
  ⟨by
    rw [casselmanNum, Fin.prod_univ_one, Fin.prod_univ_one, show Finset.univ.filter
      (fun j : Fin (2 / 2) ↦ (0 : Fin (2 / 2)) < j) = ∅ by decide]
    norm_num [satakeSingularWall], by
    rw [casselmanNum, Fin.prod_univ_one, Fin.prod_univ_one, show Finset.univ.filter
      (fun j : Fin (3 / 2) ↦ (0 : Fin (3 / 2)) < j) = ∅ by decide]
    norm_num [satakeSingularWall]⟩

/-- Sharpness of IsRegularSatake: alpha = 1 violates regularity on both U(2) and U(3). -/
theorem satakeSingularWall_nonreg :
    ¬ IsRegularSatake 2 satakeSingularWall ∧ ¬ IsRegularSatake 3 satakeSingularWall :=
  ⟨fun h ↦ h.2.2 ⟨0, by decide⟩ (by simp [satakeSingularWall]),
    fun h ↦ h.2.2 ⟨0, by decide⟩ (by simp [satakeSingularWall])⟩

/-- Non-tempered Satake parameter |alpha_0| = q = 4 of the trivial representation of U(2)(F_v). -/
noncomputable def satakeTrivU2 : Fin (2 / 2) → ℂˣ := fun _ ↦ Units.mk0 4 (by norm_num)

/-- Exponential growth 4^k -> infinity of torus monomials for satakeTrivU2. -/
theorem satakeTrivU2_growth : (∀ k : ℕ, ‖torusMonomial satakeTrivU2 (fun _ ↦ k)‖ = (4 : ℝ) ^ k) ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖torusMonomial satakeTrivU2 (fun _ ↦ k)‖)
        Filter.atTop Filter.atTop := by
  have hp (k : ℕ) : ‖torusMonomial satakeTrivU2 (fun _ ↦ k)‖ = (4 : ℝ) ^ k := by
    rw [torusMonomial, Fin.prod_univ_one, norm_pow]
    simp [satakeTrivU2]
  refine ⟨hp, ?_⟩
  simp only [hp]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)

/-- Closed evaluation of Casselman's numerator and fundamental torus monomial at satakeTrivU2. -/
theorem satakeTrivU2_eval :
    casselmanNum 2 4 satakeTrivU2 = 15 / 16 ∧ torusMonomial satakeTrivU2 (fun _ ↦ 1) = 4 :=
  ⟨by
    unfold casselmanNum satakeTrivU2
    rw [Fin.prod_univ_one, Fin.prod_univ_one, show Finset.univ.filter
      (fun j : Fin (2 / 2) ↦ (0 : Fin (2 / 2)) < j) = ∅ by decide, Finset.prod_empty]
    norm_num, by
    rw [torusMonomial, Fin.prod_univ_one]
    norm_num [satakeTrivU2]⟩

/-- Sharpness of IsTemperedSatake: satakeTrivU2 is regular on U(2) yet violates IsTemperedSatake. -/
theorem satakeTrivU2_nontemp : IsRegularSatake 2 satakeTrivU2 ∧ ¬ IsTemperedSatake satakeTrivU2 :=
  ⟨⟨fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij, fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij,
    fun _ ↦ by norm_num [satakeTrivU2]⟩, fun ht ↦ by
      have h0 := ht ⟨0, by decide⟩
      simp [satakeTrivU2] at h0⟩

/-- Sharpness of 2 <= q: at q = 1, cartanDeltaB = sqrtDeltaB = 1, refuting strict decay. -/
theorem sqrtDeltaB_deg_q_one (m : ℕ) (μ : Fin (m / 2) → ℕ) :
    cartanDeltaB m 1 μ = 1 ∧ sqrtDeltaB m 1 μ = 1 ∧ ¬ (sqrtDeltaB 2 1 (fun _ ↦ 1) < 1) := by
  have hs2 : sqrtDeltaB 2 1 (fun _ ↦ 1) = 1 := by simp [sqrtDeltaB]
  exact ⟨by simp [cartanDeltaB], by simp [sqrtDeltaB], fun hlt ↦ lt_irrefl 1 (hs2 ▸ hlt)⟩

end RepresentationTheory.PadicGroups.MacdonaldSphericalIntegral
end
