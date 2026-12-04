module

public import PaperLib.Probability.MonteCarlo.BernoulliFactory.Debiasing

import PaperLib.Analysis.Approximation.IntervalJackson
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Holtz–Nazarov–Peres Smooth Bernstein Factory Theorem

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Holtz–Nazarov–Peres smooth Bernstein factory theorem across the interval Hölder differentiability
scale `PaperLib.Real.MemHolderDiffIcc`, together with its standard consequences (individual
uniform polynomial rates, Robbins coefficient gap, eventual uniform interior separation, and
arbitrary real smoothness via non-integer interpolation), the coupled Hurwitz–Rhee–Glynn
debiased Bernoulli factory for $\rho > 3$, affine and $C^2$ base cases, and
hypothesis-sharpness counterexamples.

## Main results

- `PaperLib.ProbabilityTheory.holtz_nazarov_peres_bernstein_factory`: main smooth Bernstein factory
  theorem for non-integer regularity `ρ > 0`.
- `PaperLib.ProbabilityTheory.holtz_nazarov_peres_abs_sub_le`,
  `PaperLib.ProbabilityTheory.holtz_nazarov_peres_coeff_gap`,
  `PaperLib.ProbabilityTheory.holtz_nazarov_peres_interior_separation`,
  `PaperLib.ProbabilityTheory.exists_bernstein_ladder_of_memHolderDiffIcc_lt`,
  `PaperLib.ProbabilityTheory.exists_bernstein_ladder_rate_of_lt`,
  `PaperLib.ProbabilityTheory.holtz_nazarov_peres_debiased_factory`: standard corollaries,
  arbitrary real smoothness interpolation, and coupled debiased Bernoulli factory for `ρ > 3`.
- `PaperLib.ProbabilityTheory.affine_bernstein_ladder_baseCase`,
  `PaperLib.ProbabilityTheory.c2_bernstein_ladder_baseCase`,
  `PaperLib.ProbabilityTheory.not_exists_isLowerBernsteinLadder_sq_sub_half`,
  `PaperLib.ProbabilityTheory.sq_sub_half_sharpness`,
  `PaperLib.ProbabilityTheory.not_exists_isUpperBernsteinLadder_one_sub_sq_sub_half`,
  `PaperLib.ProbabilityTheory.continuousOn_of_isLowerBernsteinLadder_of_isUpperBernsteinLadder`,
  `PaperLib.ProbabilityTheory.not_exists_bernstein_ladders_stepIcc`: affine and $C^2$ base cases
  and hypothesis-sharpness counterexamples.

## References

- M. Keane and G. L. O'Brien, *A Bernoulli factory*, ACM Transactions on Modeling and Computer
  Simulation (1994), DOI: `10.1145/175007.175019`.
- Ş. Nacu and Y. Peres, *Fast simulation of new coins from old*, The Annals of Applied
  Probability (2005), DOI: `10.1214/105051604000000549`.
- O. Holtz, F. Nazarov, and Y. Peres, *New coins from old, smoothly*, Constructive Approximation
  (2010), DOI: `10.1007/s00365-010-9108-5`.
-/

public section

open Filter _root_.ProbabilityTheory Set
open scoped BigOperators NNReal Polynomial Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Holtz–Nazarov–Peres Smooth Bernstein Factory Theorem -/

private def dyadicDeg (j : ℕ) : ℕ := 2 ^ j

private def dyadicNode (j : ℕ) : ℕ := 4 * 4 ^ j

private lemma dyadicNode_eq (j : ℕ) : 4 * dyadicDeg j ^ 2 = dyadicNode j := by
  dsimp [dyadicDeg, dyadicNode]
  rw [← pow_mul, mul_comm j 2, pow_mul]
  norm_num

private lemma lt_dyadicNode (j : ℕ) : j < dyadicNode j := by
  induction j with
  | zero => simp [dyadicNode]
  | succ j ih =>
    simp only [dyadicNode, pow_succ] at ih ⊢
    omega

private lemma strictMono_dyadicNode : StrictMono dyadicNode :=
  strictMono_nat_of_lt_succ fun j ↦ by
    simp only [dyadicNode, pow_succ]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
    omega

private lemma one_le_dyadicNode (j : ℕ) : 1 ≤ dyadicNode j := by
  have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
  simp only [dyadicNode]
  omega

private lemma one_le_dyadicDeg (j : ℕ) : 1 ≤ dyadicDeg j :=
  Nat.one_le_pow j 2 (by omega)

private lemma bernsteinCoeffPoly_eq_sum_eval_bernsteinPolynomial
    (c : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    bernsteinCoeffPoly c N x =
      ∑ k ∈ Finset.range (N + 1), c k * (bernsteinPolynomial ℝ N k).eval x := by
  rw [bernsteinCoeffPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  ring

private lemma bernsteinCoeffPoly_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ)
    (n : ℕ) (x : ℝ) :
    bernsteinCoeffPoly (fun k ↦ ∑ j ∈ s, F j k) n x =
      ∑ j ∈ s, bernsteinCoeffPoly (F j) n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hadd : (fun k ↦ F j k + ∑ j' ∈ s, F j' k) = F j + fun k ↦ ∑ j' ∈ s, F j' k := rfl
    rw [hadd, bernsteinCoeffPoly_add, ih]

private lemma hypergeomLift_add (u v : ℕ → ℕ → ℝ) {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) :
    hypergeomLift (fun r i ↦ u r i + v r i) n m k =
      hypergeomLift u n m k + hypergeomLift v n m k := by
  rw [hypergeomLift_of_le _ hmn hkn, hypergeomLift_of_le u hmn hkn,
    hypergeomLift_of_le v hmn hkn, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hypergeomLift_sub_const (u : ℕ → ℕ → ℝ) (d : ℝ) {n m k : ℕ}
    (hmn : m ≤ n) (hkn : k ≤ n) :
    hypergeomLift (fun r i ↦ u r i - d) n m k = hypergeomLift u n m k - d := by
  have heq : (fun r i ↦ u r i - d) = (fun r i ↦ u r i + (-d)) := by
    ext r i; ring
  rw [heq]
  have h1 := hypergeomLift_add u (fun _ _ ↦ -d) hmn hkn
  rw [hypergeomLift_const (-d) hmn hkn] at h1
  linarith

private lemma hypergeomLift_add_const (u : ℕ → ℕ → ℝ) (d : ℝ) {n m k : ℕ}
    (hmn : m ≤ n) (hkn : k ≤ n) :
    hypergeomLift (fun r i ↦ u r i + d) n m k = hypergeomLift u n m k + d := by
  have h1 := hypergeomLift_add u (fun _ _ ↦ d) hmn hkn
  rwa [hypergeomLift_const d hmn hkn] at h1

private lemma hypergeomLift_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℕ → ℝ)
    {n m k : ℕ} (hmn : m ≤ n) (hkn : k ≤ n) :
    hypergeomLift (fun r i ↦ ∑ j ∈ s, F j r i) n m k =
      ∑ j ∈ s, hypergeomLift (F j) n m k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hypergeomLift_const 0 hmn hkn]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [hypergeomLift_add (F j) (fun r i ↦ ∑ j' ∈ s, F j' r i) hmn hkn, ih]

private lemma hypergeomLift_congr_row {u v : ℕ → ℕ → ℝ} {n m k : ℕ}
    (hmn : m ≤ n) (hkn : k ≤ n) (hrow : ∀ i ≤ m, u m i = v m i) :
    hypergeomLift u n m k = hypergeomLift v n m k :=
  le_antisymm (hypergeomLift_mono hmn hkn fun i hi ↦ (hrow i hi).le)
    (hypergeomLift_mono hmn hkn fun i hi ↦ (hrow i hi).ge)

private lemma abs_hypergeomLift_le {u : ℕ → ℕ → ℝ} {B : ℝ} {n m k : ℕ}
    (hmn : m ≤ n) (hkn : k ≤ n) (hu : ∀ i ≤ m, |u m i| ≤ B) :
    |hypergeomLift u n m k| ≤ B := by
  rw [abs_le]
  refine ⟨?_, hypergeomLift_le_of_le hmn hkn fun i hi ↦ (abs_le.mp (hu i hi)).2⟩
  have hlb := hypergeomLift_mono (a := fun _ _ ↦ -B) (b := u) hmn hkn
    fun i hi ↦ (abs_le.mp (hu i hi)).1
  rwa [hypergeomLift_const (-B) hmn hkn] at hlb

private lemma abs_dyadicLiftTerm_step_sub_le (u : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (hu : ∀ i ≤ N, |u i| ≤ B) {n k : ℕ} (hk : k ≤ n + 1) :
    |(if N ≤ n + 1 then hypergeomLift (fun _ i ↦ u i) (n + 1) N k else 0) -
        hypergeomLift (fun m i ↦
          if N ≤ m then hypergeomLift (fun _ r ↦ u r) m N i else 0) (n + 1) n k| ≤
      (if n < N then B else 0) - (if n + 1 < N then B else 0) := by
  rcases lt_trichotomy (n + 1) N with hlt | heq | hgt
  · have hnN : n < N := by omega
    have hn1_not : ¬ N ≤ n + 1 := by omega
    have hn_not : ¬ N ≤ n := by omega
    have hzero : hypergeomLift (fun m i ↦
        if N ≤ m then hypergeomLift (fun _ r ↦ u r) m N i else 0) (n + 1) n k = 0 := by
      rw [hypergeomLift_congr_row (v := fun _ _ ↦ 0) (Nat.le_succ n) hk
        fun i _ ↦ ite_eq_right hn_not, hypergeomLift_const 0 (Nat.le_succ n) hk]
    rw [ite_eq_right hn1_not, hzero, sub_zero, abs_zero, ite_eq_left hnN, ite_eq_left hlt,
      sub_self]
  · have hnN : n < N := by omega
    have hn1_le : N ≤ n + 1 := heq.ge
    have hn_not : ¬ N ≤ n := by omega
    have hzero : hypergeomLift (fun m i ↦
        if N ≤ m then hypergeomLift (fun _ r ↦ u r) m N i else 0) (n + 1) n k = 0 := by
      rw [hypergeomLift_congr_row (v := fun _ _ ↦ 0) (Nat.le_succ n) hk
        fun i _ ↦ ite_eq_right hn_not, hypergeomLift_const 0 (Nat.le_succ n) hk]
    have hself : hypergeomLift (fun _ i ↦ u i) (n + 1) N k = u k := by
      rw [← heq]
      exact hypergeomLift_self hk (fun _ i ↦ u i)
    rw [ite_eq_left hn1_le, hzero, sub_zero, hself, ite_eq_left hnN,
      ite_eq_right (Nat.not_lt_of_ge hn1_le), sub_zero]
    exact hu k (heq ▸ hk)
  · have hNn : N ≤ n := Nat.lt_succ_iff.mp hgt
    have hNn1 : N ≤ n + 1 := Nat.le_succ_of_le hNn
    have htrans : hypergeomLift (fun m i ↦
        if N ≤ m then hypergeomLift (fun _ r ↦ u r) m N i else 0) (n + 1) n k =
        hypergeomLift (fun _ i ↦ u i) (n + 1) N k := by
      rw [hypergeomLift_congr_row (v := fun m i ↦ hypergeomLift (fun _ r ↦ u r) m N i)
        (Nat.le_succ n) hk fun i _ ↦ ite_eq_left hNn]
      exact hypergeomLift_trans (fun _ r ↦ u r) hNn (Nat.le_succ n) hk
    rw [ite_eq_left hNn1, htrans, sub_self, abs_zero,
      ite_eq_right (Nat.not_lt_of_ge hNn), ite_eq_right (Nat.not_lt_of_ge hNn1), sub_self]

private lemma sum_Icc_sub_succ_prev (g : ℕ → ℝ) {a m : ℕ} (ham : a ≤ m) :
    ∑ j ∈ Finset.Icc (a + 1) m, (g j - g (j - 1)) = g m - g a := by
  induction m, ham using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ m + 1), ih, Nat.add_sub_cancel]
    ring

private lemma tsum_ite_ge_eq_tail {f : ℕ → ℝ} (hf : Summable f) (hf_nn : ∀ j : ℕ, 0 ≤ f j)
    (k : ℕ) :
    (∑' j : ℕ, if k ≤ j then f j else 0) = ∑' m : ℕ, f (k + m) := by
  have hsum_ite : Summable (fun j : ℕ ↦ if k ≤ j then f j else 0) :=
    Summable.of_nonneg_of_le (fun j ↦ by split_ifs; exacts [hf_nn j, le_rfl])
      (fun j ↦ by split_ifs; exacts [le_rfl, hf_nn j]) hf
  have hsplit := hsum_ite.sum_add_tsum_nat_add k
  have hfin : ∑ j ∈ Finset.range k, (if k ≤ j then f j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ ite_eq_right (Nat.not_le_of_gt (Finset.mem_range.mp hj))
  rw [hfin, zero_add] at hsplit
  rw [← hsplit]
  refine tsum_congr fun m ↦ ?_
  rw [ite_eq_left (by omega : k ≤ m + k), add_comm m k]

/-- **Holtz–Nazarov–Peres smooth Bernstein factory theorem** (Holtz, Nazarov, and Peres,
*Constructive Approximation* 33(3):331–363, 2011, Theorem 8 and Result 3(iv), combined with
Nacu and Peres, *Ann. Appl. Probab.* 15(1A):93–115, 2005, equation (2)): for every non-integer
smoothness index $\rho > 0$ and every $f \in C^\rho[0, 1]$ mapping $[0, 1]$ into $(0, 1)$, there
exist a lower Bernstein ladder `a`, an upper Bernstein ladder `b`, and a constant `C > 0` such that
`a n k ≤ b n k` for all `k ≤ n` and the uniform Bernstein polynomial sandwich gap satisfies
`bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤ C * n ^ (-ρ / 2)` for all `n ≥ 1`
and `x ∈ [0, 1]`. -/
theorem holtz_nazarov_peres_bernstein_factory
    {f : ℝ → ℝ} {ρ : ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hρ_not_nat : ∀ m : ℕ, ρ ≠ (m : ℝ))
    (hf_holder : PaperLib.Real.MemHolderDiffIcc ρ f) :
    ∃ (a b : ℕ → ℕ → ℝ) (C : ℝ),
      0 < C ∧
      IsLowerBernsteinLadder a f ∧
      IsUpperBernsteinLadder b f ∧
      (∀ n k : ℕ, k ≤ n → a n k ≤ b n k) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤
          C * (n : ℝ) ^ (-ρ / 2)) := by
  classical
  have hρ_pos : 0 < ρ := hf_holder.pos
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := hf_holder.continuousOn
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (hf_cont.inf (continuousOn_const.sub hf_cont))
  let ε₀ : ℝ := min (f x_min) (1 - f x_min)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (hf_maps x_min hx_min_mem).1 (sub_pos.mpr (hf_maps x_min hx_min_mem).2)
  let δ : ℝ := ε₀ / 2
  have hδ_pos : 0 < δ := half_pos hε₀_pos
  have hf_margin : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 * δ ≤ f x ∧ f x ≤ 1 - 2 * δ := fun x hx ↦ by
    have hmin : 2 * δ ≤ min (f x) (1 - f x) := by
      have h := hx_min hx
      change ε₀ ≤ min (f x) (1 - f x) at h
      dsimp [δ]; linarith
    exact ⟨hmin.trans (min_le_left _ _), by linarith [hmin.trans (min_le_right _ _)]⟩
  have h4δ_le : 4 * δ ≤ 1 := by
    have h0 := hf_margin 0 ⟨le_rfl, zero_le_one⟩
    linarith
  let k₀ : ℕ := ⌊ρ⌋₊
  have hk₀_lt : (k₀ : ℝ) < ρ :=
    lt_of_le_of_ne (Nat.floor_le hρ_pos.le) (fun h ↦ hρ_not_nat k₀ h.symm)
  have hρ_lt_k₀ : ρ < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one ρ
  let α₀ : ℝ≥0 := _root_.Real.toNNReal (ρ - (k₀ : ℝ))
  have hα₀_coe : (α₀ : ℝ) = ρ - (k₀ : ℝ) := _root_.Real.coe_toNNReal _ (sub_nonneg.mpr hk₀_lt.le)
  have hα₀_pos : 0 < (α₀ : ℝ) := by rw [hα₀_coe]; linarith
  have hα₀_le1 : α₀ ≤ 1 := _root_.Real.toNNReal_le_one.mpr (by linarith)
  have hkα_eq : (k₀ : ℝ) + (α₀ : ℝ) = ρ := by rw [hα₀_coe]; ring
  obtain ⟨hf_cd, K_H, hholder⟩ :=
    (PaperLib.Real.memHolderDiffIcc_of_not_natCast_iff hρ_pos hρ_not_nat).mp hf_holder
  obtain ⟨C_J, hC_J_pos, hJack⟩ :=
    Polynomial.exists_natDegree_le_abs_sub_le_of_holderOnWith_iteratedDerivWithin
      hf_cd hα₀_pos hα₀_le1 hholder
  choose P hP_deg hP_err using fun j : ℕ ↦ hJack (dyadicDeg j) (one_le_dyadicDeg j)
  let q : ℝ := (2 : ℝ) ^ (-ρ)
  have hq_pos : 0 < q := _root_.Real.rpow_pos_of_pos zero_lt_two (-ρ)
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [_root_.Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (_root_.Real.one_lt_rpow one_lt_two hρ_pos)
  have hdeg_rpow : ∀ j : ℕ, ((dyadicDeg j : ℝ) ^ (-((k₀ : ℝ) + (α₀ : ℝ)))) = q ^ j := fun j ↦ by
    rw [hkα_eq]
    dsimp [dyadicDeg, q]
    push_cast
    rw [← _root_.Real.rpow_natCast (2 : ℝ) j, ← _root_.Real.rpow_mul zero_le_two,
      mul_comm (j : ℝ) (-ρ),
      _root_.Real.rpow_mul zero_le_two, _root_.Real.rpow_natCast]
  have hP_q_err : ∀ j : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - (P j).eval x| ≤ C_J * q ^ j :=
    fun j x hx ↦ (hP_err j x hx).trans_eq (by rw [hdeg_rpow j])
  let C_Q : ℝ := 2 * C_J * (1 + (2 : ℝ) ^ ρ)
  have hC_Q_pos : 0 < C_Q := by dsimp [C_Q]; positivity
  have hq_prev : ∀ j : ℕ, 1 ≤ j → q ^ (j - 1) = (2 : ℝ) ^ ρ * q ^ j := fun j hj ↦ by
    have hinv : q * (2 : ℝ) ^ ρ = 1 := by
      dsimp [q]
      rw [← _root_.Real.rpow_add zero_lt_two, neg_add_cancel, _root_.Real.rpow_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]
    calc
      q ^ m = q ^ m * (q * (2 : ℝ) ^ ρ) := by rw [hinv, mul_one]
      _ = (2 : ℝ) ^ ρ * (q ^ m * q) := by ring
  have hQ_step_err : ∀ j : ℕ, 1 ≤ j → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(P j - P (j - 1)).eval y| ≤ (C_Q / 2) * q ^ j := fun j hj y hy ↦ by
    rw [Polynomial.eval_sub]
    have h1 := hP_q_err j y hy
    have h2 := hP_q_err (j - 1) y hy
    have htri : |(P j).eval y - (P (j - 1)).eval y| ≤
        |f y - (P j).eval y| + |f y - (P (j - 1)).eval y| := by
      simpa [abs_sub_comm] using abs_sub_le ((P j).eval y) (f y) ((P (j - 1)).eval y)
    rw [hq_prev j hj] at h2
    refine htri.trans ?_
    dsimp [C_Q]
    linarith
  have hpow_zero : Tendsto (fun j : ℕ ↦ q ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one
  have hCJ_zero : Tendsto (fun j : ℕ ↦ C_J * q ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C_J)).mul hpow_zero
  let tailFactor : ℝ := C_Q * q / (1 - q)
  have htail_zero : Tendsto (fun j : ℕ ↦ tailFactor * q ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := tailFactor)).mul hpow_zero
  obtain ⟨j₀, hj₀_J, hj₀_tail⟩ :=
    ((hCJ_zero.eventually (gt_mem_nhds (by positivity : 0 < δ / 16))).and
      (htail_zero.eventually (gt_mem_nhds (by positivity : 0 < δ / 16)))).exists
  have hj₀_J_le : C_J * q ^ j₀ ≤ δ / 16 := hj₀_J.le
  have hj₀_tail_le : tailFactor * q ^ j₀ ≤ δ / 16 := hj₀_tail.le
  have hP0_bnd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |(P j₀).eval y| ≤ 2 := fun y hy ↦ by
    have h1 := hP_q_err j₀ y hy
    have hf_y := hf_maps y hy
    have hfy_abs : |f y| ≤ 1 := abs_le.mpr ⟨by linarith [hf_y.1], by linarith [hf_y.2]⟩
    have htri : |(P j₀).eval y| ≤ |f y| + |f y - (P j₀).eval y| := by
      have h := abs_sub_le ((P j₀).eval y) (f y) 0
      rw [sub_zero, sub_zero, abs_sub_comm ((P j₀).eval y)] at h
      linarith
    linarith
  have hquarter_zero : Tendsto (fun j : ℕ ↦ (1 / 4 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hinit_zero : Tendsto (fun j : ℕ ↦
      4 * (dyadicDeg j₀ : ℝ) ^ 2 / (dyadicNode j : ℝ) * 2) atTop (𝓝 0) := by
    have hconst : Tendsto (fun j : ℕ ↦ (2 * (dyadicDeg j₀ : ℝ) ^ 2) * (1 / 4 : ℝ) ^ j)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * (dyadicDeg j₀ : ℝ) ^ 2)).mul hquarter_zero
    refine hconst.congr fun j ↦ ?_
    dsimp [dyadicNode]
    rw [one_div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  obtain ⟨j₁, hj₁_gt, hj₁_err⟩ :=
    ((eventually_gt_atTop j₀).and
      (hinit_zero.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)))).exists
  let N₀ : ℕ := dyadicNode j₁
  have hN₀_ge1 : 1 ≤ N₀ := one_le_dyadicNode j₁
  have hdeg0_le : 4 * dyadicDeg j₀ ^ 2 ≤ N₀ := by
    rw [dyadicNode_eq j₀]
    exact (strictMono_dyadicNode hj₁_gt).le
  obtain ⟨δ_init, hδ_init_poly, hδ_init_err⟩ :=
    Polynomial.exists_bernsteinPolynomial_coeff_sub_le_of_natDegree_le
      (hP_deg j₀) hN₀_ge1 hdeg0_le hP0_bnd
  have hδ_init_mem : ∀ k ≤ N₀, δ_init k ∈ Set.Icc (27 / 16 * δ) (1 - 27 / 16 * δ) :=
    fun k hk ↦ by
    have hkn : ((k : ℝ) / (N₀ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N₀),
        (div_le_one (Nat.cast_pos.mpr hN₀_ge1)).mpr (Nat.cast_le.mpr hk)⟩
    have h1 := abs_le.mp ((hδ_init_err k hk).trans hj₁_err.le)
    have h2 := abs_le.mp ((hP_q_err j₀ _ hkn).trans hj₀_J_le)
    have h3 := hf_margin _ hkn
    exact ⟨by linarith, by linarith⟩
  let Q_bridge : ℝ[X] := P (j₁ + 1) - P j₀
  have hQ_bridge_deg : Q_bridge.natDegree ≤ dyadicDeg (j₁ + 1) := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (hP_deg (j₁ + 1)) ?_)
    exact (hP_deg j₀).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hQ_bridge_bnd : ∀ y ∈ Set.Icc (0 : ℝ) 1, |Q_bridge.eval y| ≤ δ / 8 := fun y hy ↦ by
    simp only [Q_bridge, Polynomial.eval_sub]
    have h1 := hP_q_err (j₁ + 1) y hy
    have h2 := hP_q_err j₀ y hy
    have hq_le : q ^ (j₁ + 1) ≤ q ^ j₀ := pow_le_pow_of_le_one hq_pos.le hq_lt_one.le (by omega)
    have htri : |(P (j₁ + 1)).eval y - (P j₀).eval y| ≤
        |f y - (P (j₁ + 1)).eval y| + |f y - (P j₀).eval y| := by
      simpa [abs_sub_comm] using abs_sub_le ((P (j₁ + 1)).eval y) (f y) ((P j₀).eval y)
    have hle1 : C_J * q ^ (j₁ + 1) ≤ C_J * q ^ j₀ :=
      mul_le_mul_of_nonneg_left hq_le hC_J_pos.le
    linarith
  have hdeg_bridge_eq : (4 * (dyadicDeg (j₁ + 1) : ℝ) ^ 2 / (dyadicNode (j₁ + 1) : ℝ)) = 1 := by
    have hne : (dyadicNode (j₁ + 1) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (one_le_dyadicNode (j₁ + 1))).ne'
    have hnat : (4 * dyadicDeg (j₁ + 1) ^ 2 : ℝ) = (dyadicNode (j₁ + 1) : ℝ) := by
      exact_mod_cast dyadicNode_eq (j₁ + 1)
    rw [hnat, div_self hne]
  obtain ⟨δ_bridge, hδ_bridge_poly, hδ_bridge_err⟩ :=
    Polynomial.exists_bernsteinPolynomial_coeff_sub_le_of_natDegree_le
      hQ_bridge_deg (one_le_dyadicNode (j₁ + 1)) (dyadicNode_eq (j₁ + 1)).le hQ_bridge_bnd
  have hδ_bridge_abs : ∀ k ≤ dyadicNode (j₁ + 1), |δ_bridge k| ≤ δ / 4 := fun k hk ↦ by
    have hkn : ((k : ℝ) / (dyadicNode (j₁ + 1) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr (one_le_dyadicNode (j₁ + 1)))).mpr (Nat.cast_le.mpr hk)⟩
    have h1 := hδ_bridge_err k hk
    rw [hdeg_bridge_eq, one_mul] at h1
    have h2 := hQ_bridge_bnd _ hkn
    have htri : |δ_bridge k| ≤
        |δ_bridge k - Q_bridge.eval ((k : ℝ) / (dyadicNode (j₁ + 1) : ℝ))| +
          |Q_bridge.eval ((k : ℝ) / (dyadicNode (j₁ + 1) : ℝ))| := by
      have h := abs_sub_le (δ_bridge k) (Q_bridge.eval ((k : ℝ) / (dyadicNode (j₁ + 1) : ℝ))) 0
      simpa only [sub_zero] using h
    linarith
  have hstep_exists : ∀ j : ℕ, ∃ c : ℕ → ℝ,
      (1 ≤ j →
        (∀ x : ℝ, bernsteinCoeffPoly c (dyadicNode j) x = (P j - P (j - 1)).eval x) ∧
        (∀ k ≤ dyadicNode j, |c k| ≤ C_Q * q ^ j)) := by
    intro j
    by_cases hj : 1 ≤ j
    · have hQ_deg : (P j - P (j - 1)).natDegree ≤ dyadicDeg j :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hP_deg j)
          ((hP_deg (j - 1)).trans (Nat.pow_le_pow_right (by omega) (by omega))))
      obtain ⟨c, hc_poly, hc_err⟩ :=
        Polynomial.exists_bernsteinPolynomial_coeff_sub_le_of_natDegree_le
          hQ_deg (one_le_dyadicNode j) (dyadicNode_eq j).le (hQ_step_err j hj)
      refine ⟨c, fun _ ↦ ⟨fun x ↦ ?_, fun k hk ↦ ?_⟩⟩
      · rw [bernsteinCoeffPoly_eq_sum_eval_bernsteinPolynomial]
        exact hc_poly x
      · have hkn : ((k : ℝ) / (dyadicNode j : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _),
            (div_le_one (Nat.cast_pos.mpr (one_le_dyadicNode j))).mpr (Nat.cast_le.mpr hk)⟩
        have hdeg_j : (4 * (dyadicDeg j : ℝ) ^ 2 / (dyadicNode j : ℝ)) = 1 := by
          have hne : (dyadicNode j : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (one_le_dyadicNode j)).ne'
          have hnat : (4 * dyadicDeg j ^ 2 : ℝ) = (dyadicNode j : ℝ) := by
            exact_mod_cast dyadicNode_eq j
          rw [hnat, div_self hne]
        have h1 := hc_err k hk
        rw [hdeg_j, one_mul] at h1
        have h2 := hQ_step_err j hj _ hkn
        have htri : |c k| ≤ |c k - (P j - P (j - 1)).eval ((k : ℝ) / (dyadicNode j : ℝ))| +
            |(P j - P (j - 1)).eval ((k : ℝ) / (dyadicNode j : ℝ))| := by
          have h := abs_sub_le (c k) ((P j - P (j - 1)).eval ((k : ℝ) / (dyadicNode j : ℝ))) 0
          simpa only [sub_zero] using h
        linarith
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hj⟩
  choose δ_step hδ_step_spec using hstep_exists
  have hδ_init_bern : ∀ x : ℝ, bernsteinCoeffPoly δ_init N₀ x = (P j₀).eval x := fun x ↦ by
    rw [bernsteinCoeffPoly_eq_sum_eval_bernsteinPolynomial]
    exact hδ_init_poly x
  have hδ_bridge_bern : ∀ x : ℝ,
      bernsteinCoeffPoly δ_bridge (dyadicNode (j₁ + 1)) x = Q_bridge.eval x := fun x ↦ by
    rw [bernsteinCoeffPoly_eq_sum_eval_bernsteinPolynomial]
    exact hδ_bridge_poly x
  let initTerm : ℕ → ℕ → ℝ := fun n k ↦ hypergeomLift (fun _ i ↦ δ_init i) n N₀ k
  let bridgeTerm : ℕ → ℕ → ℝ := fun n k ↦
    if dyadicNode (j₁ + 1) ≤ n then
      hypergeomLift (fun _ i ↦ δ_bridge i) n (dyadicNode (j₁ + 1)) k
    else 0
  let stepTerm : ℕ → ℕ → ℕ → ℝ := fun j n k ↦
    if dyadicNode j ≤ n then hypergeomLift (fun _ i ↦ δ_step j i) n (dyadicNode j) k else 0
  let c : ℕ → ℕ → ℝ := fun n k ↦
    initTerm n k + bridgeTerm n k + ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), stepTerm j n k
  let tailTerm : ℕ → ℕ → ℝ := fun n j ↦
    if j₁ + 2 ≤ j ∧ n < dyadicNode j then C_Q * q ^ j else 0
  have hgeom_sum : Summable (fun j : ℕ ↦ C_Q * q ^ j) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt_one).mul_left C_Q
  have htail_summ : ∀ n : ℕ, Summable (tailTerm n) := fun n ↦
    Summable.of_nonneg_of_le (fun j ↦ by dsimp [tailTerm]; split_ifs <;> positivity)
      (fun j ↦ by dsimp [tailTerm]; split_ifs; exacts [le_rfl, by positivity]) hgeom_sum
  let α_tail : ℕ → ℝ := fun n ↦ ∑' j : ℕ, tailTerm n j
  let α : ℕ → ℝ := fun n ↦ (if n < dyadicNode (j₁ + 1) then δ / 4 else 0) + α_tail n
  have hα_tail_nonneg : ∀ n : ℕ, 0 ≤ α_tail n := fun n ↦
    tsum_nonneg fun j ↦ by dsimp [tailTerm]; split_ifs <;> positivity
  have hα_nonneg : ∀ n : ℕ, 0 ≤ α n := fun n ↦ by
    dsimp [α]
    have : 0 ≤ (if n < dyadicNode (j₁ + 1) then δ / 4 else 0) := by split_ifs <;> positivity
    linarith [hα_tail_nonneg n]
  have htail_eq_sum : ∀ k : ℕ,
      (∑' j : ℕ, if k ≤ j then C_Q * q ^ j else 0) = (C_Q / (1 - q)) * q ^ k := fun k ↦ by
    rw [tsum_ite_ge_eq_tail hgeom_sum (fun j ↦ by positivity) k]
    have hshift : (fun m : ℕ ↦ C_Q * q ^ (k + m)) = fun m : ℕ ↦ (C_Q * q ^ k) * q ^ m := by
      ext m; rw [pow_add]; ring
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt_one]
    ring
  have hα_tail_le_j0 : ∀ n : ℕ, α_tail n ≤ δ / 16 := fun n ↦ by
    have hle1 : α_tail n ≤ ∑' j : ℕ, if j₀ + 1 ≤ j then C_Q * q ^ j else 0 := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (htail_summ n) ?_
      · dsimp [tailTerm]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (by omega : j₀ + 1 ≤ j) h2
        · positivity
        · exact le_rfl
      · exact Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
          (fun j ↦ by split_ifs; exacts [le_rfl, by positivity]) hgeom_sum
    rw [htail_eq_sum (j₀ + 1)] at hle1
    have hfac : C_Q / (1 - q) * q ^ (j₀ + 1) = tailFactor * q ^ j₀ := by
      dsimp [tailFactor]; rw [pow_succ]; ring
    rw [hfac] at hle1
    exact hle1.trans hj₀_tail_le
  have hα_le : ∀ n : ℕ, α n ≤ 5 / 16 * δ := fun n ↦ by
    dsimp [α]
    have h1 : (if n < dyadicNode (j₁ + 1) then δ / 4 else 0) ≤ δ / 4 := by
      split_ifs <;> linarith
    linarith [hα_tail_le_j0 n]
  have hc_mem : ∀ n k : ℕ, N₀ ≤ n → k ≤ n →
      c n k ∈ Set.Icc (22 / 16 * δ) (1 - 22 / 16 * δ) := by
    intro n k hn hk
    have hinit_mem : initTerm n k ∈ Set.Icc (27 / 16 * δ) (1 - 27 / 16 * δ) :=
      ⟨by have h1 := hypergeomLift_mono (a := fun _ _ ↦ 27 / 16 * δ)
              (b := fun _ i ↦ δ_init i) hn hk fun i hi ↦ (hδ_init_mem i hi).1
          rwa [hypergeomLift_const (27 / 16 * δ) hn hk] at h1,
        hypergeomLift_le_of_le hn hk fun i hi ↦ (hδ_init_mem i hi).2⟩
    have hbridge_abs : |bridgeTerm n k| ≤ δ / 4 := by
      dsimp [bridgeTerm]
      split_ifs with hbn
      · exact abs_hypergeomLift_le hbn hk hδ_bridge_abs
      · rw [abs_zero]; positivity
    have hstep_sum_abs :
        |∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), stepTerm j n k| ≤ δ / 16 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ j ∈ Finset.Icc (j₁ + 2) (n + 1), |stepTerm j n k| ≤ C_Q * q ^ j := by
        intro j hj
        have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        dsimp [stepTerm]
        split_ifs with hjn
        · exact abs_hypergeomLift_le hjn hk (hδ_step_spec j hj1).2
        · rw [abs_zero]; positivity
      refine (Finset.sum_le_sum hterm_le).trans ?_
      change ∑ j ∈ Finset.Ico (j₁ + 2) (n + 2), C_Q * q ^ j ≤ δ / 16
      by_cases hle_ico : j₁ + 2 ≤ n + 2
      · rw [Finset.sum_Ico_eq_sum_range]
        have hsub : ∑ m ∈ Finset.range (n + 2 - (j₁ + 2)), C_Q * q ^ (j₁ + 2 + m) ≤
            ∑ m ∈ Finset.range (n + 2 - (j₁ + 2)), C_Q * q ^ (j₀ + 1 + m) := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ hC_Q_pos.le
          exact pow_le_pow_of_le_one hq_pos.le hq_lt_one.le (by omega)
        have hsumm_shift : Summable (fun m : ℕ ↦ C_Q * q ^ (j₀ + 1 + m)) := by
          have hsh : (fun m : ℕ ↦ C_Q * q ^ (j₀ + 1 + m)) =
              fun m ↦ (C_Q * q ^ (j₀ + 1)) * q ^ m := by
            ext m; rw [pow_add]; ring
          rw [hsh]
          exact (summable_geometric_of_lt_one hq_pos.le hq_lt_one).mul_left _
        have htsum_bd := hsumm_shift.sum_le_tsum (Finset.range (n + 2 - (j₁ + 2)))
          fun m _ ↦ by positivity
        have htsum_eq : ∑' m : ℕ, C_Q * q ^ (j₀ + 1 + m) = tailFactor * q ^ j₀ := by
          have h1 := htail_eq_sum (j₀ + 1)
          rw [tsum_ite_ge_eq_tail hgeom_sum (fun j ↦ by positivity) (j₀ + 1)] at h1
          rw [h1]
          dsimp [tailFactor]
          rw [pow_succ]; ring
        exact hsub.trans (htsum_bd.trans (htsum_eq ▸ hj₀_tail_le))
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        positivity
    have h1 := abs_le.mp hbridge_abs
    have h2 := abs_le.mp hstep_sum_abs
    dsimp [c]
    exact ⟨by linarith [hinit_mem.1], by linarith [hinit_mem.2]⟩
  let a : ℕ → ℕ → ℝ := fun n k ↦ if N₀ ≤ n then c n k - α n else 0
  let b : ℕ → ℕ → ℝ := fun n k ↦ if N₀ ≤ n then c n k + α n else 1
  have ha_mem : ∀ n k : ℕ, k ≤ n → a n k ∈ Set.Icc (0 : ℝ) 1 := by
    intro n k hk
    dsimp [a]
    split_ifs with hn
    · have hc := hc_mem n k hn hk
      have hα_n := hα_le n
      exact ⟨by linarith [hc.1, hα_n], by linarith [hc.2, hα_nonneg n, h4δ_le]⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hb_mem : ∀ n k : ℕ, k ≤ n → b n k ∈ Set.Icc (0 : ℝ) 1 := by
    intro n k hk
    dsimp [b]
    split_ifs with hn
    · have hc := hc_mem n k hn hk
      have hα_n := hα_le n
      exact ⟨by linarith [hc.1, hα_nonneg n, h4δ_le], by linarith [hc.2, hα_n]⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hab_le : ∀ n k : ℕ, k ≤ n → a n k ≤ b n k := by
    intro n k _
    dsimp [a, b]
    split_ifs
    · linarith [hα_nonneg n]
    · exact zero_le_one
  have hc_step : ∀ n k : ℕ, N₀ ≤ n → k ≤ n + 1 →
      |c (n + 1) k - hypergeomLift c (n + 1) n k| ≤ α n - α (n + 1) := by
    intro n k hn hk
    have hj₁_le_n : j₁ + 2 ≤ n + 2 := by
      have := lt_dyadicNode j₁
      omega
    have hc_n1_trim : c (n + 1) k =
        initTerm (n + 1) k + bridgeTerm (n + 1) k +
          ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), stepTerm j (n + 1) k := by
      dsimp [c]
      rw [Finset.sum_Icc_succ_top hj₁_le_n]
      have htop_zero : stepTerm (n + 2) (n + 1) k = 0 := by
        dsimp [stepTerm]
        have hnot : ¬ dyadicNode (n + 2) ≤ n + 1 := by
          have := lt_dyadicNode (n + 2)
          omega
        rw [ite_eq_right hnot]
      rw [htop_zero, add_zero]
    have hlift_c : hypergeomLift c (n + 1) n k =
        hypergeomLift initTerm (n + 1) n k + hypergeomLift bridgeTerm (n + 1) n k +
          ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), hypergeomLift (stepTerm j) (n + 1) n k := by
      have h1 := hypergeomLift_add (fun m i ↦ initTerm m i + bridgeTerm m i)
        (fun m i ↦ ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), stepTerm j m i) (Nat.le_succ n) hk
      have h2 := hypergeomLift_add initTerm bridgeTerm (Nat.le_succ n) hk
      have h3 := hypergeomLift_finset_sum (Finset.Icc (j₁ + 2) (n + 1)) stepTerm
        (Nat.le_succ n) hk
      have hcongr : hypergeomLift c (n + 1) n k =
          hypergeomLift (fun m i ↦ (initTerm m i + bridgeTerm m i) +
            ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), stepTerm j m i) (n + 1) n k :=
        hypergeomLift_congr_row (Nat.le_succ n) hk fun _ _ ↦ rfl
      rw [hcongr, h1, h2, h3]
    have hinit_diff : initTerm (n + 1) k - hypergeomLift initTerm (n + 1) n k = 0 := by
      dsimp [initTerm]
      rw [hypergeomLift_trans (fun _ i ↦ δ_init i) hn (Nat.le_succ n) hk, sub_self]
    have hbridge_diff : |bridgeTerm (n + 1) k - hypergeomLift bridgeTerm (n + 1) n k| ≤
        (if n < dyadicNode (j₁ + 1) then δ / 4 else 0) -
          (if n + 1 < dyadicNode (j₁ + 1) then δ / 4 else 0) :=
      abs_dyadicLiftTerm_step_sub_le δ_bridge (dyadicNode (j₁ + 1)) (δ / 4)
        hδ_bridge_abs hk
    have hstep_diff : ∀ j ∈ Finset.Icc (j₁ + 2) (n + 1),
        |stepTerm j (n + 1) k - hypergeomLift (stepTerm j) (n + 1) n k| ≤
          (if n < dyadicNode j then C_Q * q ^ j else 0) -
            (if n + 1 < dyadicNode j then C_Q * q ^ j else 0) := by
      intro j hj
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      exact abs_dyadicLiftTerm_step_sub_le (δ_step j) (dyadicNode j) (C_Q * q ^ j)
        (hδ_step_spec j hj1).2 hk
    have htail_diff : α_tail n - α_tail (n + 1) =
        ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1),
          ((if n < dyadicNode j then C_Q * q ^ j else 0) -
            (if n + 1 < dyadicNode j then C_Q * q ^ j else 0)) := by
      dsimp [α_tail]
      rw [← (htail_summ n).tsum_sub (htail_summ (n + 1)),
        tsum_eq_sum (s := Finset.Icc (j₁ + 2) (n + 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ge : j₁ + 2 ≤ j := (Finset.mem_Icc.mp hj).1
        dsimp [tailTerm]
        simp [hj_ge]
      · intro j hj
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
        rcases hj with hlow | hhi
        · have hnot : ¬ j₁ + 2 ≤ j := by omega
          simp [tailTerm, hnot]
        · have hdy : n + 1 < dyadicNode j := lt_trans hhi (lt_dyadicNode j)
          have hdy0 : n < dyadicNode j := by omega
          dsimp [tailTerm]
          by_cases hj_ge : j₁ + 2 ≤ j
          · simp only [hj_ge, hdy0, hdy, and_self, ↓reduceIte, sub_self]
          · simp only [hj_ge, false_and, ↓reduceIte, sub_self]
    rw [hc_n1_trim, hlift_c]
    have hdiff_eq : (initTerm (n + 1) k + bridgeTerm (n + 1) k +
          ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), stepTerm j (n + 1) k) -
        (hypergeomLift initTerm (n + 1) n k + hypergeomLift bridgeTerm (n + 1) n k +
          ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), hypergeomLift (stepTerm j) (n + 1) n k) =
        (bridgeTerm (n + 1) k - hypergeomLift bridgeTerm (n + 1) n k) +
          ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1),
            (stepTerm j (n + 1) k - hypergeomLift (stepTerm j) (n + 1) n k) := by
      rw [Finset.sum_sub_distrib]
      linarith [hinit_diff]
    rw [hdiff_eq]
    have htri := (abs_add_le _ _).trans
      (add_le_add hbridge_diff
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hstep_diff)))
    rw [← htail_diff] at htri
    dsimp [α]
    linarith
  have ha_step : ∀ n k : ℕ, k ≤ n + 1 → hypergeomLift a (n + 1) n k ≤ a (n + 1) k := by
    intro n k hk
    by_cases hn : N₀ ≤ n
    · have ha_lift : hypergeomLift a (n + 1) n k = hypergeomLift c (n + 1) n k - α n := by
        rw [hypergeomLift_congr_row (v := fun m i ↦ c m i - α n) (Nat.le_succ n) hk
          fun i _ ↦ by dsimp [a]; rw [ite_eq_left hn]]
        exact hypergeomLift_sub_const c (α n) (Nat.le_succ n) hk
      have ha_n1 : a (n + 1) k = c (n + 1) k - α (n + 1) := by
        dsimp [a]; rw [ite_eq_left (Nat.le_succ_of_le hn)]
      have hbd := (abs_le.mp (hc_step n k hn hk)).1
      rw [ha_lift, ha_n1]
      linarith
    · have ha_lift : hypergeomLift a (n + 1) n k = 0 := by
        rw [hypergeomLift_congr_row (v := fun _ _ ↦ 0) (Nat.le_succ n) hk
          fun i _ ↦ by dsimp [a]; rw [ite_eq_right hn],
          hypergeomLift_const 0 (Nat.le_succ n) hk]
      rw [ha_lift]
      exact (ha_mem (n + 1) k hk).1
  have hb_step : ∀ n k : ℕ, k ≤ n + 1 → b (n + 1) k ≤ hypergeomLift b (n + 1) n k := by
    intro n k hk
    by_cases hn : N₀ ≤ n
    · have hb_lift : hypergeomLift b (n + 1) n k = hypergeomLift c (n + 1) n k + α n := by
        rw [hypergeomLift_congr_row (v := fun m i ↦ c m i + α n) (Nat.le_succ n) hk
          fun i _ ↦ by dsimp [b]; rw [ite_eq_left hn]]
        exact hypergeomLift_add_const c (α n) (Nat.le_succ n) hk
      have hb_n1 : b (n + 1) k = c (n + 1) k + α (n + 1) := by
        dsimp [b]; rw [ite_eq_left (Nat.le_succ_of_le hn)]
      have hbd := (abs_le.mp (hc_step n k hn hk)).2
      rw [hb_lift, hb_n1]
      linarith
    · have hb_lift : hypergeomLift b (n + 1) n k = 1 := by
        rw [hypergeomLift_congr_row (v := fun _ _ ↦ 1) (Nat.le_succ n) hk
          fun i _ ↦ by dsimp [b]; rw [ite_eq_right hn],
          hypergeomLift_const 1 (Nat.le_succ n) hk]
      rw [hb_lift]
      exact (hb_mem (n + 1) k hk).2
  have hrate_const_exists : ∃ C : ℝ, 0 < C ∧ (N₀ : ℝ) ^ (ρ / 2) ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      2 * α n ≤ C * (n : ℝ) ^ (-ρ / 2) ∧ (N₀ ≤ n → α n ≤ (C / 2) * (n : ℝ) ^ (-ρ / 2)) := by
    let C₁ : ℝ := δ / 4 * (dyadicNode (j₁ + 1) : ℝ) ^ (ρ / 2)
    let C₂ : ℝ := (C_Q / (1 - q)) * (2 : ℝ) ^ ρ
    let C : ℝ := 2 * (C₁ + C₂) + (N₀ : ℝ) ^ (ρ / 2) + 1
    have h1 : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have h2 : 0 ≤ C₂ := by dsimp [C₂]; positivity
    have h3 : 0 ≤ (N₀ : ℝ) ^ (ρ / 2) := _root_.Real.rpow_nonneg (Nat.cast_nonneg N₀) _
    have hC_pos : 0 < C := by dsimp [C]; linarith
    have hC_ge : (N₀ : ℝ) ^ (ρ / 2) ≤ C := by dsimp [C]; linarith
    refine ⟨C, hC_pos, hC_ge, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfirst : (if n < dyadicNode (j₁ + 1) then δ / 4 else 0) ≤
        C₁ * (n : ℝ) ^ (-ρ / 2) := by
      split_ifs with hlt
      · have hle_node : (n : ℝ) ^ (ρ / 2) ≤ (dyadicNode (j₁ + 1) : ℝ) ^ (ρ / 2) :=
          _root_.Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hlt.le) (half_pos hρ_pos).le
        have hcancel : (n : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (-ρ / 2) = 1 := by
          rw [← _root_.Real.rpow_add hn_pos, show ρ / 2 + -ρ / 2 = 0 by ring, _root_.Real.rpow_zero]
        calc
          δ / 4 = δ / 4 * ((n : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (-ρ / 2)) := by rw [hcancel, mul_one]
          _ ≤ δ / 4 * ((dyadicNode (j₁ + 1) : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (-ρ / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_node
              (_root_.Real.rpow_nonneg hn_pos.le _)) (by positivity)
          _ = C₁ * (n : ℝ) ^ (-ρ / 2) := by dsimp [C₁]; ring
      · exact mul_nonneg (by dsimp [C₁]; positivity) (_root_.Real.rpow_nonneg hn_pos.le _)
    have hsecond : α_tail n ≤ C₂ * (n : ℝ) ^ (-ρ / 2) := by
      have hex_gt : ∃ j : ℕ, n < dyadicNode j := ⟨n, lt_dyadicNode n⟩
      let jstar : ℕ := Nat.find hex_gt
      have hjstar_spec : n < dyadicNode jstar := Nat.find_spec hex_gt
      have hjstar_min : ∀ j < jstar, dyadicNode j ≤ n := fun j hj ↦
        Nat.le_of_not_gt (Nat.find_min hex_gt hj)
      have hle_jstar : α_tail n ≤ ∑' j : ℕ, if jstar ≤ j then C_Q * q ^ j else 0 := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_) (htail_summ n) ?_
        · dsimp [tailTerm]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            have hlt : j < jstar := Nat.lt_of_not_ge h2
            exact absurd h1.2 (Nat.not_lt_of_ge (hjstar_min j hlt))
          · positivity
          · exact le_rfl
        · exact Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
            (fun j ↦ by split_ifs; exacts [le_rfl, by positivity]) hgeom_sum
      rw [htail_eq_sum jstar] at hle_jstar
      have hq_jstar : q ^ jstar ≤ (2 : ℝ) ^ ρ * (n : ℝ) ^ (-ρ / 2) := by
        have hnode_lt : (n : ℝ) < 4 * ((2 : ℝ) ^ jstar) ^ 2 := by
          have h1 : n < dyadicNode jstar := hjstar_spec
          rw [← dyadicNode_eq jstar] at h1
          dsimp [dyadicDeg] at h1
          exact_mod_cast h1
        have hdiv_le : (n : ℝ) / 4 ≤ ((2 : ℝ) ^ jstar) ^ 2 := by linarith
        have hrpow := _root_.Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (n : ℝ) / 4)
          hdiv_le (by linarith : -ρ / 2 ≤ 0)
        have hlhs : (((2 : ℝ) ^ jstar) ^ 2) ^ (-ρ / 2) = q ^ jstar := by
          dsimp [q]
          rw [← _root_.Real.rpow_natCast (2 : ℝ) jstar, ← _root_.Real.rpow_natCast _ 2,
            ← _root_.Real.rpow_mul zero_le_two, ← _root_.Real.rpow_mul zero_le_two,
            show (jstar : ℝ) * ((2 : ℕ) : ℝ) * (-ρ / 2) = (-ρ) * (jstar : ℝ) by
              push_cast; ring,
            _root_.Real.rpow_mul zero_le_two, _root_.Real.rpow_natCast]
        have hrhs : ((n : ℝ) / 4) ^ (-ρ / 2) = (2 : ℝ) ^ ρ * (n : ℝ) ^ (-ρ / 2) := by
          rw [div_eq_mul_inv, _root_.Real.mul_rpow hn_pos.le (by norm_num),
            _root_.Real.inv_rpow (by norm_num : (0 : ℝ) ≤
              4), ← _root_.Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            show -(-ρ / 2) = ρ / 2 by ring,
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← _root_.Real.rpow_natCast (2 : ℝ) 2,
            ← _root_.Real.rpow_mul zero_le_two, show ((2 : ℕ) : ℝ) * (ρ / 2) = ρ by push_cast; ring]
          ring
        linarith
      refine hle_jstar.trans ?_
      have h2 := mul_le_mul_of_nonneg_left hq_jstar (by positivity : 0 ≤ C_Q / (1 - q))
      dsimp [C₂]; linarith
    have hα_bd : α n ≤ (C₁ + C₂) * (n : ℝ) ^ (-ρ / 2) := by
      dsimp [α]; linarith
    have hhalf : (C₁ + C₂) * (n : ℝ) ^ (-ρ / 2) ≤ (C / 2) * (n : ℝ) ^ (-ρ / 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (_root_.Real.rpow_nonneg hn_pos.le _)
      dsimp [C]; linarith
    exact ⟨by linarith, fun _ ↦ hα_bd.trans hhalf⟩
  obtain ⟨C, hC_pos, hC_ge, hC_rate⟩ := hrate_const_exists
  have hc_bern_eval : ∀ n ≥ dyadicNode (j₁ + 1), ∃ m ≥ j₁ + 1,
      (∀ j ∈ Finset.Icc (j₁ + 2) (n + 1), dyadicNode j ≤ n ↔ j ≤ m) ∧
      ∀ x : ℝ, bernsteinCoeffPoly (c n) n x = (P m).eval x := by
    intro n hn
    let S := (Finset.Icc (j₁ + 1) (n + 1)).filter (fun j ↦ dyadicNode j ≤ n)
    have hS_ne : S.Nonempty := ⟨j₁ + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by have := lt_dyadicNode (j₁ + 1); omega⟩, hn⟩⟩
    let m : ℕ := S.max' hS_ne
    have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    have hm_ge : j₁ + 1 ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
    have hm_node : dyadicNode m ≤ n := hm_mem.2
    have hiff : ∀ j ∈ Finset.Icc (j₁ + 2) (n + 1), dyadicNode j ≤ n ↔ j ≤ m := by
      intro j hj
      constructor
      · intro hjn
        exact Finset.le_max' S j (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            (Finset.mem_Icc.mp hj).2⟩, hjn⟩)
      · intro hjm
        exact (strictMono_dyadicNode.monotone hjm).trans hm_node
    refine ⟨m, hm_ge, hiff, fun x ↦ ?_⟩
    have hn_ge_N₀ : N₀ ≤ n := (strictMono_dyadicNode (by omega : j₁ < j₁ + 1)).le.trans hn
    have hc_sum_eq : bernsteinCoeffPoly (c n) n x =
        bernsteinCoeffPoly (initTerm n) n x + bernsteinCoeffPoly (bridgeTerm n) n x +
          ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), bernsteinCoeffPoly (stepTerm j n) n x := by
      have h1 : bernsteinCoeffPoly (c n) n x =
          bernsteinCoeffPoly (fun k ↦ initTerm n k + bridgeTerm n k) n x +
            bernsteinCoeffPoly (fun k ↦ ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), stepTerm j n k) n x :=
        bernsteinCoeffPoly_add (fun k ↦ initTerm n k + bridgeTerm n k)
          (fun k ↦ ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1), stepTerm j n k) n x
      have h2 : bernsteinCoeffPoly (fun k ↦ initTerm n k + bridgeTerm n k) n x =
          bernsteinCoeffPoly (initTerm n) n x + bernsteinCoeffPoly (bridgeTerm n) n x :=
        bernsteinCoeffPoly_add (initTerm n) (bridgeTerm n) n x
      rw [h1, h2, bernsteinCoeffPoly_finset_sum]
    have hinit_poly : bernsteinCoeffPoly (initTerm n) n x = (P j₀).eval x := by
      have h1 : initTerm n = hypergeomLift (fun _ i ↦ δ_init i) n N₀ := rfl
      rw [h1, bernsteinCoeffPoly_hypergeomLift (fun _ i ↦ δ_init i) hn_ge_N₀ x, hδ_init_bern]
    have hbridge_poly : bernsteinCoeffPoly (bridgeTerm n) n x =
        (P (j₁ + 1)).eval x - (P j₀).eval x := by
      have h1 : bridgeTerm n = hypergeomLift (fun _ i ↦ δ_bridge i) n (dyadicNode (j₁ + 1)) := by
        ext k; dsimp [bridgeTerm]; rw [ite_eq_left hn]
      rw [h1, bernsteinCoeffPoly_hypergeomLift (fun _ i ↦ δ_bridge i) hn x, hδ_bridge_bern]
      simp [Q_bridge]
    have hstep_poly : ∀ j ∈ Finset.Icc (j₁ + 2) (n + 1),
        bernsteinCoeffPoly (stepTerm j n) n x =
          if j ≤ m then (P j).eval x - (P (j - 1)).eval x else 0 := by
      intro j hj
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      by_cases hjm : j ≤ m
      · have hjn : dyadicNode j ≤ n := (hiff j hj).mpr hjm
        have h1 : stepTerm j n = hypergeomLift (fun _ i ↦ δ_step j i) n (dyadicNode j) := by
          ext k; dsimp [stepTerm]; rw [ite_eq_left hjn]
        rw [h1, bernsteinCoeffPoly_hypergeomLift (fun _ i ↦ δ_step j i) hjn x,
          (hδ_step_spec j hj1).1 x, Polynomial.eval_sub, ite_eq_left hjm]
      · have hnot : ¬ dyadicNode j ≤ n := fun h ↦ hjm ((hiff j hj).mp h)
        have h1 : stepTerm j n = fun _ ↦ 0 := by
          ext k; dsimp [stepTerm]; rw [ite_eq_right hnot]
        rw [h1, bernsteinCoeffPoly_const, ite_eq_right hjm]
    have hm_le_n1 : m ≤ n + 1 := (Finset.mem_Icc.mp hm_mem.1).2
    have hsum_trim :
        ∑ j ∈ Finset.Icc (j₁ + 2) (n + 1),
            (if j ≤ m then (P j).eval x - (P (j - 1)).eval x else 0) =
          ∑ j ∈ Finset.Icc (j₁ + 2) m, ((P j).eval x - (P (j - 1)).eval x) := by
      rw [← Finset.sum_filter]
      have hfil : (Finset.Icc (j₁ + 2) (n + 1)).filter (fun j ↦ j ≤ m) =
          Finset.Icc (j₁ + 2) m := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hm_le_n1⟩, h2⟩⟩
      rw [hfil]
    rw [hc_sum_eq, hinit_poly, hbridge_poly, Finset.sum_congr rfl hstep_poly, hsum_trim,
      show j₁ + 2 = (j₁ + 1) + 1 by omega,
      sum_Icc_sub_succ_prev (fun j ↦ (P j).eval x) hm_ge]
    ring
  have hα_tendsto : Tendsto α atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (-(ρ / 2))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (half_pos hρ_pos)
    have hupper : Tendsto (fun n : ℕ ↦ (C / 2) * (n : ℝ) ^ (-ρ / 2)) atTop (𝓝 0) := by
      simpa [neg_div] using
        (tendsto_const_nhds (x := C / 2)).mul (hpow.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall hα_nonneg) ?_
    filter_upwards [eventually_ge_atTop (max 1 N₀)] with n hn
    exact (hC_rate n (le_trans (le_max_left _ _) hn)).2 (le_trans (le_max_right _ _) hn)
  have hc_tendsto : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ bernsteinCoeffPoly (c n) n x) atTop (𝓝 (f x)) := by
    intro x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
      ((tendsto_const_nhds (x := C_J)).mul hpow_zero) ε hε
    refine ⟨dyadicNode (max (j₁ + 1) M), fun n hn ↦ ?_⟩
    have hn_bridge : dyadicNode (j₁ + 1) ≤ n :=
      (strictMono_dyadicNode.monotone (le_max_left _ _)).trans hn
    obtain ⟨m, _, hiff, heval⟩ := hc_bern_eval n hn_bridge
    have hM_le_m : M ≤ m := by
      by_cases hM_low : M < j₁ + 2
      · omega
      · have hM_mem : M ∈ Finset.Icc (j₁ + 2) (n + 1) := by
          refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
          have := lt_dyadicNode M
          have hnode : dyadicNode M ≤ n :=
            (strictMono_dyadicNode.monotone (le_max_right _ _)).trans hn
          omega
        exact (hiff M hM_mem).mp
          ((strictMono_dyadicNode.monotone (le_max_right _ _)).trans hn)
    rw [heval x, _root_.Real.dist_eq]
    have h1 := hP_q_err m x hx
    have h2 := hM m hM_le_m
    simp only [_root_.Real.dist_eq, sub_zero, mul_zero, abs_of_nonneg (mul_nonneg hC_J_pos.le
      (pow_nonneg hq_pos.le m))] at h2
    rw [abs_sub_comm] at h1
    exact h1.trans_lt h2
  have ha_tendsto : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ bernsteinCoeffPoly (a n) n x) atTop (𝓝 (f x)) := by
    intro x hx
    have hlim := (hc_tendsto x hx).sub hα_tendsto
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have ha_eq : a n = c n - fun _ ↦ α n := by
      ext k; dsimp [a]; rw [ite_eq_left hn]
    rw [ha_eq, bernsteinCoeffPoly_sub, bernsteinCoeffPoly_const]
  have hb_tendsto : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ bernsteinCoeffPoly (b n) n x) atTop (𝓝 (f x)) := by
    intro x hx
    have hlim := (hc_tendsto x hx).add hα_tendsto
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hb_eq : b n = c n + fun _ ↦ α n := by
      ext k; dsimp [b]; rw [ite_eq_left hn]
    rw [hb_eq, bernsteinCoeffPoly_add, bernsteinCoeffPoly_const]
  refine ⟨a, b, C, hC_pos,
    isLowerBernsteinLadder_iff_succ.mpr ⟨ha_mem, ha_step, ha_tendsto⟩,
    isUpperBernsteinLadder_iff_succ.mpr ⟨hb_mem, hb_step, hb_tendsto⟩,
    hab_le, fun n hn x _ ↦ ?_⟩
  rw [← bernsteinCoeffPoly_sub]
  by_cases hn_ge : N₀ ≤ n
  · have hdiff : b n - a n = fun _ ↦ 2 * α n := by
      ext k; simp only [Pi.sub_apply, b, a, ite_eq_left hn_ge]; ring
    rw [hdiff, bernsteinCoeffPoly_const]
    exact (hC_rate n hn).1
  · have hdiff : b n - a n = fun _ ↦ (1 : ℝ) := by
      ext k; simp [Pi.sub_apply, b, a, ite_eq_right hn_ge]
    rw [hdiff, bernsteinCoeffPoly_const]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_le_N₀ : (n : ℝ) ^ (ρ / 2) ≤ (N₀ : ℝ) ^ (ρ / 2) :=
      _root_.Real.rpow_le_rpow hn_pos.le (by exact_mod_cast (Nat.lt_of_not_ge hn_ge).le)
        (half_pos hρ_pos).le
    have hcancel : (n : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (-ρ / 2) = 1 := by
      rw [← _root_.Real.rpow_add hn_pos, show ρ / 2 + -ρ / 2 = 0 by ring, _root_.Real.rpow_zero]
    calc
      (1 : ℝ) = (n : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (-ρ / 2) := hcancel.symm
      _ ≤ (N₀ : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (-ρ / 2) :=
        mul_le_mul_of_nonneg_right hn_le_N₀ (_root_.Real.rpow_nonneg hn_pos.le _)
      _ ≤ C * (n : ℝ) ^ (-ρ / 2) :=
        mul_le_mul_of_nonneg_right hC_ge (_root_.Real.rpow_nonneg hn_pos.le _)

/-! ### 2. Standard Corollaries of Holtz–Nazarov–Peres -/

/-- Individual uniform $O(n^{-\rho / 2})$ polynomial approximation rates for the lower and upper
Holtz–Nazarov–Peres Bernstein ladders of a non-integer $C^\rho[0, 1]$ target mapping $[0, 1]$ into
$(0, 1)$. -/
theorem holtz_nazarov_peres_abs_sub_le
    {f : ℝ → ℝ} {ρ : ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hρ_not_nat : ∀ m : ℕ, ρ ≠ (m : ℝ))
    (hf_holder : PaperLib.Real.MemHolderDiffIcc ρ f) :
    ∃ (a b : ℕ → ℕ → ℝ) (C : ℝ),
      0 < C ∧
      IsLowerBernsteinLadder a f ∧
      IsUpperBernsteinLadder b f ∧
      (∀ n k : ℕ, k ≤ n → a n k ≤ b n k) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤
          C * (n : ℝ) ^ (-ρ / 2)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |f x - bernsteinCoeffPoly (a n) n x| ≤ C * (n : ℝ) ^ (-ρ / 2) ∧
        |bernsteinCoeffPoly (b n) n x - f x| ≤ C * (n : ℝ) ^ (-ρ / 2)) := by
  obtain ⟨a, b, C, hC, ha, hb, hab, hgap⟩ :=
    holtz_nazarov_peres_bernstein_factory hf_maps hρ_not_nat hf_holder
  refine ⟨a, b, C, hC, ha, hb, hab, hgap, fun n hn x hx ↦ ?_⟩
  have hga := ha.bernsteinCoeffPoly_le n hx
  have hfb := hb.le_bernsteinCoeffPoly n hx
  have hdiff := hgap n hn x hx
  exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hga)]; linarith,
    by rw [abs_of_nonneg (sub_nonneg.mpr hfb)]; linarith⟩

/-- Uniform $O(n^{(1 - \rho) / 2})$ Bernstein coefficient gap for the Holtz–Nazarov–Peres ladders
of a non-integer $C^\rho[0, 1]$ target mapping $[0, 1]$ into $(0, 1)$, obtained via Robbins'
coefficient gap transfer. -/
theorem holtz_nazarov_peres_coeff_gap
    {f : ℝ → ℝ} {ρ : ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hρ_not_nat : ∀ m : ℕ, ρ ≠ (m : ℝ))
    (hf_holder : PaperLib.Real.MemHolderDiffIcc ρ f) :
    ∃ (a b : ℕ → ℕ → ℝ) (C : ℝ),
      0 < C ∧
      IsLowerBernsteinLadder a f ∧
      IsUpperBernsteinLadder b f ∧
      (∀ n k : ℕ, k ≤ n → a n k ≤ b n k) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤
          C * (n : ℝ) ^ (-ρ / 2)) ∧
      (∀ n k : ℕ, 1 ≤ n → k ≤ n →
        b n k - a n k ≤
          C * _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * (n : ℝ) ^ ((1 -
            ρ) / 2)) := by
  obtain ⟨a, b, C, hC, ha, hb, hab, hgap⟩ :=
    holtz_nazarov_peres_bernstein_factory hf_maps hρ_not_nat hf_holder
  refine ⟨a, b, C, hC, ha, hb, hab, hgap, fun n k hn hk ↦ ?_⟩
  exact (sub_le_of_bernsteinCoeffPoly_sub_le hn (hab n) (hgap n hn)).2 k hk

private lemma interior_separation_of_bernstein_gap
    {f : ℝ → ℝ} {a b : ℕ → ℕ → ℝ} {C ρ : ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hρ : 0 < ρ)
    (ha : IsLowerBernsteinLadder a f) (hb : IsUpperBernsteinLadder b f)
    (hgap : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤ C * (n : ℝ) ^ (-ρ / 2)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ n k : ℕ, N₀ ≤ n → k ≤ n → δ ≤ a n k ∧ b n k ≤ 1 - δ := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (hf_cont.inf (continuousOn_const.sub hf_cont))
  let ε₀ : ℝ := min (f x₀) (1 - f x₀)
  have hε₀_pos : 0 < ε₀ := lt_min (hf_maps x₀ hx₀_mem).1 (sub_pos.mpr (hf_maps x₀ hx₀_mem).2)
  have hε₀_le : ε₀ ≤ 1 / 2 := by
    linarith [min_le_left (f x₀) (1 - f x₀), min_le_right (f x₀) (1 - f x₀)]
  let δ : ℝ := ε₀ / 3
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
  have hf_margin : ∀ x ∈ Set.Icc (0 : ℝ) 1, 3 * δ ≤ f x ∧ f x ≤ 1 - 3 * δ := fun x hx ↦ by
    have hmin : 3 * δ ≤ min (f x) (1 - f x) := by
      have h : ε₀ ≤ min (f x) (1 - f x) := hx₀_min hx; dsimp [δ]; linarith
    exact ⟨hmin.trans (min_le_left _ _), by linarith [hmin.trans (min_le_right _ _)]⟩
  have hrate_zero : Tendsto (fun m : ℕ ↦ C * (m : ℝ) ^ (-ρ / 2)) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_const_nhds (x := C)).mul
      ((tendsto_rpow_neg_atTop (half_pos hρ)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨m₀, hm₀_ge1, hm₀_le⟩ :=
    ((eventually_ge_atTop 1).and (hrate_zero.eventually (gt_mem_nhds hδ_mem.1))).exists
  have hb_m₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, bernsteinCoeffPoly (b m₀) m₀ x ≤ 1 - 2 * δ := fun x hx ↦ by
    linarith [ha.bernsteinCoeffPoly_le m₀ hx, hgap m₀ hm₀_ge1 x hx, (hf_margin x hx).2, hm₀_le]
  have ha_m₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      bernsteinCoeffPoly (fun j ↦ 1 - a m₀ j) m₀ x ≤ 1 - 2 * δ := fun x hx ↦ by
    rw [show (fun j ↦ 1 - a m₀ j) = (fun _ ↦ (1 : ℝ)) - a m₀ from rfl,
      bernsteinCoeffPoly_sub, bernsteinCoeffPoly_const]
    linarith [hb.le_bernsteinCoeffPoly m₀ hx, hgap m₀ hm₀_ge1 x hx, (hf_margin x hx).1, hm₀_le]
  have hratio_lim :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - (m₀ : ℝ))) ^ m₀ * (1 - 2 * δ))
        atTop (𝓝 (1 * (1 - 2 * δ))) := by
    have hsub_one : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (m₀ : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (m₀ : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hinv_one :
        Tendsto (fun n : ℕ ↦ 1 / ((1 : ℝ) - (m₀ : ℝ) / (n : ℝ))) atTop (𝓝 (1 / 1)) :=
      tendsto_const_nhds.div hsub_one (by norm_num)
    have hcongr : (fun n : ℕ ↦ (1 / ((1 : ℝ) - (m₀ : ℝ) / (n : ℝ))) ^ m₀) =ᶠ[atTop]
        (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - (m₀ : ℝ))) ^ m₀) := by
      filter_upwards [eventually_ge_atTop (m₀ + 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnm_pos : (0 : ℝ) < (n : ℝ) - (m₀ : ℝ) := sub_pos.mpr (by exact_mod_cast hn)
      congr 1; field_simp [hn_pos.ne', hnm_pos.ne']
    have hpow_one :
        Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - (m₀ : ℝ))) ^ m₀) atTop (𝓝 1) := by
      simpa using (hinv_one.pow m₀).congr' hcongr
    exact hpow_one.mul tendsto_const_nhds
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hratio_lim.eventually (gt_mem_nhds (by linarith [hδ_mem.1] : 1 * (1 - 2 * δ) < 1 - δ)))
  let N₀ : ℕ := max (m₀ + 1) N₁
  refine ⟨δ, hδ_mem, N₀, le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _),
    fun n k hn hk ↦ ?_⟩
  have hm₀_lt : m₀ < n := Nat.lt_of_succ_le (le_trans (le_max_left _ _) hn)
  have hm₀_le_n : m₀ ≤ n := hm₀_lt.le
  have hm₀_lt_real : (m₀ : ℝ) < (n : ℝ) := by exact_mod_cast hm₀_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_nonneg : 0 ≤ ((n : ℝ) / ((n : ℝ) - (m₀ : ℝ))) ^ m₀ :=
    pow_nonneg (div_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hm₀_lt_real.le)) m₀
  have hkn_mem : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩
  have hmul_le : ((n : ℝ) / ((n : ℝ) - (m₀ : ℝ))) ^ m₀ * (1 - 2 * δ) ≤ 1 - δ :=
    (hN₁ n (le_trans (le_max_right _ _) hn)).le
  have hb_ub : b n k ≤ 1 - δ := (hb.2.1 m₀ n k hm₀_le_n hk).trans
    ((hypergeomLift_le_pow_mul_bernsteinCoeffPoly b hm₀_lt hk fun i hi ↦ (hb.1 m₀ i hi).1).trans
      ((mul_le_mul_of_nonneg_left (hb_m₀ _ hkn_mem) hratio_nonneg).trans hmul_le))
  have ha_lb : δ ≤ a n k := by
    let aBar : ℕ → ℕ → ℝ := fun m j ↦ 1 - a m j
    have hstep : 1 - a n k ≤ hypergeomLift aBar n m₀ k := by
      rw [hypergeomLift_one_sub a hm₀_le_n hk]; linarith [ha.2.1 m₀ n k hm₀_le_n hk]
    have h1sub : 1 - a n k ≤ 1 - δ := hstep.trans
      ((hypergeomLift_le_pow_mul_bernsteinCoeffPoly aBar hm₀_lt hk
        fun i hi ↦ sub_nonneg.mpr (ha.1 m₀ i hi).2).trans
        ((mul_le_mul_of_nonneg_left (ha_m₀ _ hkn_mem) hratio_nonneg).trans hmul_le))
    linarith
  exact ⟨ha_lb, hb_ub⟩

/-- Eventual uniform interior separation of the Holtz–Nazarov–Peres Bernstein ladder coefficients:
for `f ∈ C^ρ[0, 1]` mapping `[0, 1]` into `(0, 1)` with non-integer `ρ > 0`, the ladder
coefficients satisfy `δ ≤ a n k` and `b n k ≤ 1 - δ` (`δ ∈ (0, 1/2)`) for all sufficiently large
`n ≥ N₀` and `0 ≤ k ≤ n`. -/
theorem holtz_nazarov_peres_interior_separation
    {f : ℝ → ℝ} {ρ : ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hρ_not_nat : ∀ m : ℕ, ρ ≠ (m : ℝ))
    (hf_holder : PaperLib.Real.MemHolderDiffIcc ρ f) :
    ∃ (a b : ℕ → ℕ → ℝ) (C : ℝ),
      0 < C ∧
      IsLowerBernsteinLadder a f ∧
      IsUpperBernsteinLadder b f ∧
      (∀ n k : ℕ, k ≤ n → a n k ≤ b n k) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤
          C * (n : ℝ) ^ (-ρ / 2)) ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ n k : ℕ, N₀ ≤ n → k ≤ n → δ ≤ a n k ∧ b n k ≤ 1 - δ) := by
  obtain ⟨a, b, C, hC, ha, hb, hab, hgap⟩ :=
    holtz_nazarov_peres_bernstein_factory hf_maps hρ_not_nat hf_holder
  exact ⟨a, b, C, hC, ha, hb, hab, hgap,
    interior_separation_of_bernstein_gap hf_maps hf_holder.continuousOn hf_holder.pos ha hb hgap⟩

/-- Non-integer interpolation of Holtz–Nazarov–Peres: for any real smoothness index $\rho > 0$
(including positive integers) and any $0 < \eta < \rho$, every $f \in C^\rho[0, 1]$ mapping
$[0, 1]$ into $(0, 1)$ admits a non-integer exponent $\eta' \in (\eta, \rho)$ and a Bernstein ladder
pair $(a, b)$ achieving uniform polynomial gap $O(n^{-\eta' / 2})$, Robbins coefficient gap
$O(n^{(1 - \eta') / 2})$, and eventual uniform interior separation. -/
theorem exists_bernstein_ladder_of_memHolderDiffIcc_lt
    {f : ℝ → ℝ} {ρ η : ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hη_pos : 0 < η)
    (hηρ : η < ρ)
    (hf_holder : PaperLib.Real.MemHolderDiffIcc ρ f) :
    ∃ η' ∈ Set.Ioo η ρ, (∀ m : ℕ, η' ≠ (m : ℝ)) ∧
      ∃ (a b : ℕ → ℕ → ℝ) (C : ℝ),
        0 < C ∧
        IsLowerBernsteinLadder a f ∧
        IsUpperBernsteinLadder b f ∧
        (∀ n k : ℕ, k ≤ n → a n k ≤ b n k) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
          bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤
            C * (n : ℝ) ^ (-η' / 2)) ∧
        (∀ n k : ℕ, 1 ≤ n → k ≤ n →
          b n k - a n k ≤
            C * _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * (n : ℝ) ^ ((1 -
              η') / 2)) ∧
        (∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
          ∀ n k : ℕ, N₀ ≤ n → k ≤ n → δ ≤ a n k ∧ b n k ≤ 1 - δ) := by
  obtain ⟨η', hη'_mem, hη'_not_nat⟩ := PaperLib.Real.exists_not_natCast_mem_Ioo hηρ
  have hη'_pos : 0 < η' := hη_pos.trans hη'_mem.1
  have hf_holder' : PaperLib.Real.MemHolderDiffIcc η' f := hf_holder.mono hη'_pos hη'_mem.2.le
  obtain ⟨a, b, C, hC, ha, hb, hab, hgap⟩ :=
    holtz_nazarov_peres_bernstein_factory hf_maps hη'_not_nat hf_holder'
  refine ⟨η', hη'_mem, hη'_not_nat, a, b, C, hC, ha, hb, hab, hgap, ?_, ?_⟩
  · intro n k hn hk
    exact (sub_le_of_bernsteinCoeffPoly_sub_le hn (hab n) (hgap n hn)).2 k hk
  · exact interior_separation_of_bernstein_gap hf_maps hf_holder.continuousOn hη'_pos ha hb hgap

/-- Arbitrary real smoothness Bernstein factory rate: for any $\rho > 0$ (integer or non-integer),
any $0 < \eta < \rho$, and any $f \in C^\rho[0, 1]$ mapping $[0, 1]$ into $(0, 1)$, there exist
Bernstein ladders $(a, b)$ with uniform polynomial gap $O(n^{-\eta / 2})$, Robbins coefficient gap
$O(n^{(1 - \eta) / 2})$, and eventual uniform interior separation. -/
theorem exists_bernstein_ladder_rate_of_lt
    {f : ℝ → ℝ} {ρ η : ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hη_pos : 0 < η)
    (hηρ : η < ρ)
    (hf_holder : PaperLib.Real.MemHolderDiffIcc ρ f) :
    ∃ (a b : ℕ → ℕ → ℝ) (C : ℝ),
      0 < C ∧
      IsLowerBernsteinLadder a f ∧
      IsUpperBernsteinLadder b f ∧
      (∀ n k : ℕ, k ≤ n → a n k ≤ b n k) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤
          C * (n : ℝ) ^ (-η / 2)) ∧
      (∀ n k : ℕ, 1 ≤ n → k ≤ n →
        b n k - a n k ≤
          C * _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 * (n : ℝ) ^ ((1 - η) / 2)) ∧
      (∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ n k : ℕ, N₀ ≤ n → k ≤ n → δ ≤ a n k ∧ b n k ≤ 1 - δ) := by
  obtain ⟨η', hη'_mem, _, a, b, C, hC, ha, hb, hab, hgap, hcoeff, hsep⟩ :=
    exists_bernstein_ladder_of_memHolderDiffIcc_lt hf_maps hη_pos hηρ hf_holder
  refine ⟨a, b, C, hC, ha, hb, hab, ?_, ?_, hsep⟩
  · intro n hn x hx
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow_le : (n : ℝ) ^ (-η' / 2) ≤ (n : ℝ) ^ (-η / 2) :=
      _root_.Real.rpow_le_rpow_of_exponent_le hn_one (by linarith [hη'_mem.1])
    exact (hgap n hn x hx).trans (mul_le_mul_of_nonneg_left hrpow_le hC.le)
  · intro n k hn hk
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow_le : (n : ℝ) ^ ((1 - η') / 2) ≤ (n : ℝ) ^ ((1 - η) / 2) :=
      _root_.Real.rpow_le_rpow_of_exponent_le hn_one (by linarith [hη'_mem.1])
    have hfac_nn : 0 ≤ C * _root_.Real.sqrt (_root_.Real.pi / 2) * _root_.Real.exp 2 := by
      positivity
    exact (hcoeff n k hn hk).trans (mul_le_mul_of_nonneg_left hrpow_le hfac_nn)

/-- Smooth coupled Bernoulli factory theorem (Holtz–Nazarov–Peres + Hurwitz–Rhee–Glynn debiasing):
for any $f \in C^\rho[0, 1]$ mapping $[0, 1]$ into $(0, 1)$ and any Hurwitz truncation exponent
$1 < s < (\rho - 1) / 2$ (hence $\rho > 3$), there exist a Bernstein ladder pair $(a, b)$ and a
threshold $k_0 \ge 1$ such that for every $k \ge k_0$:
1. on any probability space $(\Omega, P)$ carrying an independent `hurwitzZetaMeasure s k` horizon
   $L$ and i.i.d. `Ber(p)` coins $(X_i)$, the estimator $\psi_a(s, k; L, \sum_{i < L} X_i)$ lies in
   $[0, 1]$ almost surely, is integrable with expectation $f(p)$, and has variance at most
   $f(p)(1 - f(p)) \le 1 / 4$; and
2. on the canonical three-factor space `hurwitzBernoulliUniformMeasure s k p`, the indicator
   `if ω.2.2 ≤ debiasedBernsteinEstimator a s k ω.1 (∑ i ∈ Finset.range ω.1, ω.2.1 i) then 1 else 0`
   has exact law `bernoulliMeasure 1 0 ⟨f p, ...⟩`. -/
theorem holtz_nazarov_peres_debiased_factory.{u}
    {f : ℝ → ℝ} {ρ s : ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hs1 : 1 < s) (hs2 : s < (ρ - 1) / 2)
    (hf_holder : PaperLib.Real.MemHolderDiffIcc ρ f) :
    ∃ (a b : ℕ → ℕ → ℝ) (k₀ : ℕ),
      IsLowerBernsteinLadder a f ∧ IsUpperBernsteinLadder b f ∧
      (∀ n j : ℕ, j ≤ n → a n j ≤ b n j) ∧ 1 ≤ k₀ ∧
      (∀ k ≥ k₀, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
        [MeasureTheory.IsProbabilityMeasure P] {p : unitInterval}
        {L : Ω → ℕ} {X : ℕ → Ω → ℕ},
        iIndepFun X P →
        (∀ i : ℕ, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 p) P) →
        HasLaw L (hurwitzZetaMeasure s k) P →
        IndepFun L (fun ω i ↦ X i ω) P →
        (∀ᵐ ω ∂P, debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) ∈
          Set.Icc (0 : ℝ) 1) ∧
        MeasureTheory.Integrable
          (fun ω ↦ debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P ∧
        (∫ ω, debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω) ∂P) =
          f (p : ℝ) ∧
        variance (fun ω ↦
          debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P ≤
          f (p : ℝ) * (1 - f (p : ℝ)) ∧
        variance (fun ω ↦
          debiasedBernsteinEstimator a s k (L ω) (∑ i ∈ Finset.range (L ω), X i ω)) P ≤
          1 / 4) ∧
      (∀ k ≥ k₀, ∀ p : unitInterval,
        HasLaw (fun ω : ℕ × (ℕ → ℕ) × ℝ ↦
          if ω.2.2 ≤ debiasedBernsteinEstimator a s k ω.1 (∑ i ∈ Finset.range ω.1, ω.2.1 i)
          then (1 : ℕ) else 0)
          (bernoulliMeasure (1 : ℕ) 0
            ⟨f (p : ℝ), (hf_maps (p : ℝ) p.2).1.le, (hf_maps (p : ℝ) p.2).2.le⟩)
          (hurwitzBernoulliUniformMeasure s k p)) := by
  let η : ℝ := ((2 * s + 1) + ρ) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hηρ : η < ρ := by dsimp [η]; linarith
  have hsη : s < (η - 1) / 2 := by dsimp [η]; linarith
  obtain ⟨a, b, _, _, ha, hb, hab, hrate, _, _⟩ :=
    exists_bernstein_ladder_rate_of_lt hf_maps hη_pos hηρ hf_holder
  obtain ⟨k₁, hk₁, hmain⟩ := debiasedBernsteinEstimator_unbiased_mem_Icc_and_variance_le.{u}
    hf_maps hs1 hsη ha hb hab hrate
  obtain ⟨k₂, _, hlaw⟩ := hasLaw_debiasedIndicator_hurwitzBernoulliUniformMeasure
    hf_maps hs1 hsη ha hb hab hrate
  exact ⟨a, b, max k₁ k₂, ha, hb, hab, le_trans hk₁ (le_max_left _ _),
    fun k hk ↦ hmain k (le_trans (le_max_left _ _) hk),
    fun k hk ↦ hlaw k (le_trans (le_max_right _ _) hk)⟩

/-! ### 3. Affine Base Case, C^2 Base Case, and Sharpness Counterexamples -/

private lemma hypergeomLift_affine_step {c₀ c₁ : ℝ} {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n + 1)
    {u : ℕ → ℕ → ℝ} (hu : ∀ i ≤ n, u n i = c₀ + c₁ * ((i : ℝ) / (n : ℝ))) :
    hypergeomLift u (n + 1) n k = c₀ + c₁ * ((k : ℝ) / ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hypergeomLift_succ_eq hk]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hu 0 (Nat.zero_le n), div_self hn1_pos.ne']
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rcases eq_or_lt_of_le hk with rfl | hkn_lt
    · have hnot : ¬ n + 1 ≤ n := by omega
      simp [hnot, hk1, hu n le_rfl, div_self hn_pos.ne', div_self hn1_pos.ne']
    · have hkn : k ≤ n := Nat.lt_succ_iff.mp hkn_lt
      rw [ite_eq_left hkn, ite_eq_left hk1, hu k hkn, hu (k - 1) (by omega),
        Nat.cast_sub hk, Nat.cast_sub hk1, Nat.cast_add, Nat.cast_one]
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring

private lemma bernsteinCoeffPoly_affine (c₀ c₁ : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinCoeffPoly (fun k ↦ c₀ + c₁ * ((k : ℝ) / (n : ℝ))) n x = c₀ + c₁ * x := by
  have hlin : bernsteinCoeffPoly (fun k ↦ (k : ℝ) / (n : ℝ)) n x = x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [bernsteinCoeffPoly_def, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, add_zero, pow_zero, mul_one,
      Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one]
    have hconst := bernsteinCoeffPoly_const (1 : ℝ) m x
    rw [bernsteinCoeffPoly_def] at hconst
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose (k + 1) : ℝ) * (((k : ℝ) + 1) / ((m : ℝ) + 1)) *
              x ^ (k + 1) * (1 - x) ^ (m + 1 - (k + 1)) =
          x * ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * 1 * x ^ k * (1 - x) ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hch : (((k : ℝ) + 1) * ((m + 1).choose (k + 1) : ℝ)) =
          ((m : ℝ) + 1) * (m.choose k : ℝ) := by
        exact_mod_cast (Nat.mul_comm _ _).trans (Nat.add_one_mul_choose_eq m k).symm
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.add_sub_add_right, pow_succ]
      calc
        ((m + 1).choose (k + 1) : ℝ) * (((k : ℝ) + 1) / ((m : ℝ) + 1)) *
            (x ^ k * x) * (1 - x) ^ (m - k)
          = (((k : ℝ) + 1) * ((m + 1).choose (k + 1) : ℝ)) / ((m : ℝ) + 1) *
              (x * (x ^ k * (1 - x) ^ (m - k))) := by ring
        _ = (((m : ℝ) + 1) * (m.choose k : ℝ)) / ((m : ℝ) + 1) *
              (x * (x ^ k * (1 - x) ^ (m - k))) := by rw [hch]
        _ = x * ((m.choose k : ℝ) * 1 * x ^ k * (1 - x) ^ (m - k)) := by
          field_simp [hm1]
    rw [hsum, hconst, mul_one]
  have hfun : (fun k : ℕ ↦ c₀ + c₁ * ((k : ℝ) / (n : ℝ))) =
      (fun _ ↦ c₀) + c₁ • (fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) := by
    ext k; simp [smul_eq_mul]
  rw [hfun, bernsteinCoeffPoly_add, bernsteinCoeffPoly_const, bernsteinCoeffPoly_smul, hlin]

/-- Unconditional affine base case under standard Lean axioms: every affine function
`x ↦ c₀ + c₁ * x` mapping `[0, 1]` into `[0, 1]` admits an exact Bernstein ladder pair `(a, b)`
with `g_n(x) = h_n(x) = c₀ + c₁ * x` (`h_n(x) - g_n(x) = 0`) for all `n ≥ 1` and `x ∈ [0, 1]`,
hence satisfying `h_n(x) - g_n(x) ≤ C * n ^ (-ρ / 2)` for every `ρ > 0`. -/
theorem affine_bernstein_ladder_baseCase
    {c₀ c₁ : ℝ}
    (hmaps : ∀ x ∈ Set.Icc (0 : ℝ) 1, c₀ + c₁ * x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b : ℕ → ℕ → ℝ,
      IsLowerBernsteinLadder a (fun x ↦ c₀ + c₁ * x) ∧
      IsUpperBernsteinLadder b (fun x ↦ c₀ + c₁ * x) ∧
      (∀ n k : ℕ, k ≤ n → a n k ≤ b n k) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        bernsteinCoeffPoly (a n) n x = c₀ + c₁ * x ∧
        bernsteinCoeffPoly (b n) n x = c₀ + c₁ * x ∧
        bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x = 0) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
          bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤
            C * (n : ℝ) ^ (-ρ / 2)) := by
  let a : ℕ → ℕ → ℝ := fun n k ↦ if n = 0 then 0 else c₀ + c₁ * ((k : ℝ) / (n : ℝ))
  let b : ℕ → ℕ → ℝ := fun n k ↦ if n = 0 then 1 else c₀ + c₁ * ((k : ℝ) / (n : ℝ))
  have ha_mem : ∀ n k, k ≤ n → a n k ∈ Set.Icc (0 : ℝ) 1 := by
    intro n k hkn; rcases eq_or_ne n 0 with rfl | hn0
    · simp [a]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      dsimp [a]; rw [ite_eq_right hn0]
      exact hmaps _ ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)⟩
  have hb_mem : ∀ n k, k ≤ n → b n k ∈ Set.Icc (0 : ℝ) 1 := by
    intro n k hkn; rcases eq_or_ne n 0 with rfl | hn0
    · simp [b]
    · have ha_eq : b n k = a n k := by dsimp [a, b]; rw [ite_eq_right hn0, ite_eq_right hn0]
      rw [ha_eq]; exact ha_mem n k hkn
  have hab_le : ∀ n k, k ≤ n → a n k ≤ b n k := fun n k _ ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a, b]
    · dsimp [a, b]; rw [ite_eq_right hn0, ite_eq_right hn0]
  have ha_step : ∀ n k, k ≤ n + 1 → hypergeomLift a (n + 1) n k ≤ a (n + 1) k := by
    intro n k hk; rcases eq_or_ne n 0 with rfl | hn0
    · rw [hypergeomLift_zero_mid hk a]; exact (ha_mem 1 k hk).1
    · have hstep := hypergeomLift_affine_step (u := a) (c₀ := c₀) (c₁ := c₁)
        (Nat.pos_of_ne_zero hn0) hk fun i _ ↦ ite_eq_right hn0
      have ha_succ : a (n + 1) k = c₀ + c₁ * ((k : ℝ) / ((n : ℝ) + 1)) := by
        dsimp [a]; rw [Nat.cast_add, Nat.cast_one]
      rw [hstep, ha_succ]
  have hb_step : ∀ n k, k ≤ n + 1 → b (n + 1) k ≤ hypergeomLift b (n + 1) n k := by
    intro n k hk; rcases eq_or_ne n 0 with rfl | hn0
    · rw [hypergeomLift_zero_mid hk b]; exact (hb_mem 1 k hk).2
    · have hstep := hypergeomLift_affine_step (u := b) (c₀ := c₀) (c₁ := c₁)
        (Nat.pos_of_ne_zero hn0) hk fun i _ ↦ ite_eq_right hn0
      have hb_succ : b (n + 1) k = c₀ + c₁ * ((k : ℝ) / ((n : ℝ) + 1)) := by
        dsimp [b]; rw [Nat.cast_add, Nat.cast_one]
      rw [hstep, hb_succ]
  have ha_eval : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, bernsteinCoeffPoly (a n) n x = c₀ + c₁ * x := by
    intro n hn x
    have ha_eq : a n = fun k : ℕ ↦ c₀ + c₁ * ((k : ℝ) / (n : ℝ)) := by
      ext k; dsimp [a]; rw [ite_eq_right (by omega : n ≠ 0)]
    rw [ha_eq, bernsteinCoeffPoly_affine c₀ c₁ hn x]
  have hb_eval : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, bernsteinCoeffPoly (b n) n x = c₀ + c₁ * x := by
    intro n hn x
    have hb_eq : b n = fun k : ℕ ↦ c₀ + c₁ * ((k : ℝ) / (n : ℝ)) := by
      ext k; dsimp [b]; rw [ite_eq_right (by omega : n ≠ 0)]
    rw [hb_eq, bernsteinCoeffPoly_affine c₀ c₁ hn x]
  have ha_tendsto : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ bernsteinCoeffPoly (a n) n x) atTop (𝓝 (c₀ + c₁ * x)) := fun x _ ↦
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (ha_eval n hn x).symm)
  have hb_tendsto : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ bernsteinCoeffPoly (b n) n x) atTop (𝓝 (c₀ + c₁ * x)) := fun x _ ↦
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hb_eval n hn x).symm)
  refine ⟨a, b, isLowerBernsteinLadder_iff_succ.mpr ⟨ha_mem, ha_step, ha_tendsto⟩,
    isUpperBernsteinLadder_iff_succ.mpr ⟨hb_mem, hb_step, hb_tendsto⟩,
    hab_le, fun n hn x _ ↦ ?_, fun ρ hρ ↦ ⟨ρ, hρ, fun n hn x _ ↦ ?_⟩⟩
  · rw [ha_eval n hn x, hb_eval n hn x, sub_self]; exact ⟨rfl, rfl, rfl⟩
  · rw [ha_eval n hn x, hb_eval n hn x, sub_self]
    exact mul_nonneg hρ.le (_root_.Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Unconditional $C^2$ base case under standard Lean axioms for all $\rho \in (0, 2]$:
deduced directly from `nacu_peres_c2_bernstein_ladder` since $n^{-1} \le n^{-\rho / 2}$ for all
$n \ge 1$ and $\rho \le 2$. -/
theorem c2_bernstein_ladder_baseCase
    {f : ℝ → ℝ} {ρ : ℝ}
    (hf_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 2)
    (hf_diff : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1)) :
    ∃ (a b : ℕ → ℕ → ℝ) (C : ℝ),
      0 < C ∧ IsLowerBernsteinLadder a f ∧ IsUpperBernsteinLadder b f ∧
      (∀ n k : ℕ, k ≤ n → a n k ≤ b n k) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        bernsteinCoeffPoly (b n) n x - bernsteinCoeffPoly (a n) n x ≤
          C * (n : ℝ) ^ (-ρ / 2)) := by
  obtain ⟨a, b, C, hC, ha, hb, hab, hgap⟩ := nacu_peres_c2_bernstein_ladder hf_maps hf_diff
  refine ⟨a, b, C, hC, ha, hb, hab, fun n hn x hx ↦ ?_⟩
  have hinv_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-ρ / 2) := by
    rw [← _root_.Real.rpow_neg_one (n : ℝ)]
    exact _root_.Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [hρ.2])
  exact (hgap n hn x hx).trans (mul_le_mul_of_nonneg_left hinv_le hC.le)

/-- Boundary-touching sharpness under standard Lean axioms: the smooth function
`x ↦ (x - 1 / 2) ^ 2` vanishes at `1 / 2 ∈ [0, 1]` and therefore admits no lower Bernstein
ladder. -/
theorem not_exists_isLowerBernsteinLadder_sq_sub_half :
    ¬ ∃ a : ℕ → ℕ → ℝ, IsLowerBernsteinLadder a (fun x : ℝ ↦ (x - 1 / 2) ^ 2) := by
  rintro ⟨a, ha⟩
  have ha0 : ∀ m : ℕ, a m 0 = 0 := by
    intro m
    have hzero : bernsteinCoeffPoly (a m) m (1 / 2) ≤ 0 := by
      linarith [ha.bernsteinCoeffPoly_le m (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)]
    have hterm :
        (m.choose 0 : ℝ) * a m 0 * (1 / 2 : ℝ) ^ 0 * (1 - (1 / 2 : ℝ)) ^ (m - 0) ≤
          bernsteinCoeffPoly (a m) m (1 / 2) := by
      rw [bernsteinCoeffPoly_def]
      refine Finset.single_le_sum (f := fun k ↦
          (m.choose k : ℝ) * a m k * (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (m - k))
        (fun k hk ↦ ?_) (Finset.mem_range.mpr (Nat.zero_lt_succ m))
      have hak : 0 ≤ a m k := (ha.1 m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1
      positivity
    have h1 : (m.choose 0 : ℝ) * a m 0 * (1 / 2 : ℝ) ^ 0 * (1 - (1 / 2 : ℝ)) ^ (m - 0) =
        a m 0 * (1 / 2 : ℝ) ^ m := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, Nat.sub_zero]
      ring
    have ha_le0 := nonpos_of_mul_nonpos_left (by linarith : a m 0 * (1 / 2 : ℝ) ^ m ≤ 0)
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)
    exact le_antisymm ha_le0 (ha.1 m 0 (Nat.zero_le m)).1
  have hconst : (fun m ↦ bernsteinCoeffPoly (a m) m 0) = fun _ ↦ (0 : ℝ) := by
    ext m; rw [bernsteinCoeffPoly_eval_zero, ha0 m]
  have hlim := ha.2.2 0 ⟨le_rfl, zero_le_one⟩; rw [hconst] at hlim
  have heq : (0 : ℝ) = ((0 : ℝ) - 1 / 2) ^ 2 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq

/-- Self-contained boundary sharpness witness under standard Lean axioms: `x ↦ (x - 1 / 2) ^ 2`
maps `[0, 1]` into `[0, 1)` and lies in `PaperLib.Real.MemHolderDiffIcc ρ` for every `ρ > 0`,
yet admits no lower Bernstein ladder. -/
theorem sq_sub_half_sharpness :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, (x - 1 / 2) ^ 2 ∈ Set.Ico (0 : ℝ) 1) ∧
    (∀ ρ > 0, PaperLib.Real.MemHolderDiffIcc ρ (fun x : ℝ ↦ (x - 1 / 2) ^ 2)) ∧
    ¬ ∃ a : ℕ → ℕ → ℝ, IsLowerBernsteinLadder a (fun x : ℝ ↦ (x - 1 / 2) ^ 2) := by
  refine ⟨fun x hx ↦ ⟨sq_nonneg _, by nlinarith [hx.1, hx.2]⟩, fun ρ hρ ↦ ?_,
    not_exists_isLowerBernsteinLadder_sq_sub_half⟩
  let n : ℕ := ⌊ρ⌋₊ + 1
  have hle : ρ ≤ (n : ℝ) := by dsimp [n]; push_cast; exact (Nat.lt_floor_add_one ρ).le
  exact PaperLib.Real.memHolderDiffIcc_of_contDiffOn hρ hle
    (((contDiff_id.sub contDiff_const).pow 2).contDiffOn.of_le le_top)

/-- Dual boundary-touching sharpness under standard Lean axioms: `x ↦ 1 - (x - 1 / 2) ^ 2` takes
values in `(0, 1]` on `[0, 1]` and admits no upper Bernstein ladder. -/
theorem not_exists_isUpperBernsteinLadder_one_sub_sq_sub_half :
    ¬ ∃ b : ℕ → ℕ → ℝ, IsUpperBernsteinLadder b (fun x : ℝ ↦ 1 - (x - 1 / 2) ^ 2) := by
  rintro ⟨b, hb⟩
  refine not_exists_isLowerBernsteinLadder_sq_sub_half ⟨fun n k ↦ 1 - b n k, ?_, ?_, ?_⟩
  · intro n k hk; have hmem := hb.1 n k hk; exact ⟨sub_nonneg.mpr hmem.2, by linarith [hmem.1]⟩
  · intro m n k hmn hkn; rw [hypergeomLift_one_sub b hmn hkn]; linarith [hb.2.1 m n k hmn hkn]
  · intro x hx
    have hfun : (fun n ↦ bernsteinCoeffPoly (fun k ↦ 1 - b n k) n x) =
        fun n ↦ 1 - bernsteinCoeffPoly (b n) n x := by
      ext n; rw [show (fun k ↦ 1 - b n k) = (fun _ ↦ (1 : ℝ)) - b n from rfl,
        bernsteinCoeffPoly_sub, bernsteinCoeffPoly_const]
    rw [hfun]; simpa [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hb.2.2 x hx)

/-- Continuity necessity under standard Lean axioms: any function admitting both a lower
Bernstein ladder and an upper Bernstein ladder is continuous on `[0, 1]`. -/
theorem continuousOn_of_isLowerBernsteinLadder_of_isUpperBernsteinLadder
    {a b : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (ha : IsLowerBernsteinLadder a f) (hb : IsUpperBernsteinLadder b f) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
  obtain ⟨N, hNa, hNb⟩ := (((ha.2.2 x₀ hx₀).eventually (lt_mem_nhds (by linarith :
    f x₀ - ε / 2 < f x₀))).and ((hb.2.2 x₀ hx₀).eventually (gt_mem_nhds (by linarith :
    f x₀ < f x₀ + ε / 2)))).exists
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    (Metric.continuous_iff.mp (continuous_bernsteinCoeffPoly (a N) N)) x₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    (Metric.continuous_iff.mp (continuous_bernsteinCoeffPoly (b N) N)) x₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx hdist ↦ ?_⟩
  have h1 := abs_lt.mp
    (by simpa [_root_.Real.dist_eq] using hδ₁ x (hdist.trans_le (min_le_left _ _)))
  have h2 := abs_lt.mp
    (by simpa [_root_.Real.dist_eq] using hδ₂ x (hdist.trans_le (min_le_right _ _)))
  have hle_a := ha.bernsteinCoeffPoly_le N hx
  have hle_b := hb.le_bernsteinCoeffPoly N hx
  rw [_root_.Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Continuity sharpness under standard Lean axioms: the piecewise constant step function on
`[0, 1]` jumping from `1 / 4` to `3 / 4` at `1 / 2` cannot simultaneously admit both a lower
Bernstein ladder and an upper Bernstein ladder. -/
theorem not_exists_bernstein_ladders_stepIcc :
    ¬ ∃ a b : ℕ → ℕ → ℝ,
      IsLowerBernsteinLadder a (fun x : ℝ ↦ if x ≤ 1 / 2 then (1 / 4 : ℝ) else 3 / 4) ∧
      IsUpperBernsteinLadder b (fun x : ℝ ↦ if x ≤ 1 / 2 then (1 / 4 : ℝ) else 3 / 4) := by
  rintro ⟨a, b, ha, hb⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp
    (continuousOn_of_isLowerBernsteinLadder_of_isUpperBernsteinLadder ha hb)
    (1 / 2) (by norm_num) (1 / 4) (by norm_num)
  let x : ℝ := 1 / 2 + min (1 / 4 : ℝ) (δ / 2)
  have hmin_pos : 0 < min (1 / 4 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [x]; positivity,
    by dsimp [x]; linarith [min_le_left (1 / 4 : ℝ) (δ / 2)]⟩
  have hx_gt : ¬ x ≤ 1 / 2 := by dsimp [x]; linarith
  have hdist : dist x (1 / 2) < δ := by
    rw [_root_.Real.dist_eq, abs_of_nonneg (by dsimp [x]; linarith)]
    dsimp [x]; linarith [min_le_right (1 / 4 : ℝ) (δ / 2)]
  have hres := hδ x hx_mem hdist
  simp only [ite_eq_right hx_gt, show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl, ↓reduceIte] at hres
  rw [_root_.Real.dist_eq] at hres; norm_num at hres

end PaperLib.ProbabilityTheory
