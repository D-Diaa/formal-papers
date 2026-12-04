module

public import PaperLib.Probability.MarkovChain.FiniteMixing

import PaperLib.Probability.MarkovChain.Unichain

/-!
# Geometric Total-Variation Mixing for Finite Primitive Markov Chains

This module establishes quantitative geometric total-variation mixing rates for finite-state
primitive row-stochastic matrices without requiring reversibility, together with logarithmic
mixing-time upper bounds and a concrete non-reversible 3-state witness:

1. **Dobrushin contraction and geometric mixing** (`namespace Matrix`):
   - `Matrix.IsPrimitive.exists_one_le_geometric_maxTvDist` and
     `Matrix.IsPrimitive.exists_geometric_maxTvDist`: submultiplicativity of the Dobrushin ergodic
     coefficient implies $d(k) \le C \kappa^k$ with $C \ge 1$ (and $C > 0$) and
     $\kappa \in (0, 1)$ for every finite primitive row-stochastic matrix.
   - `Matrix.exists_maxTvDist_le_of_geometric`: explicit logarithmic mixing-time bound from
     geometric total-variation decay.
   - `Matrix.exists_nonreversible_primitive_geometric_maxTvDist_witness`: concrete non-reversible
     primitive stochastic matrix on `Fin 3` satisfying all hypotheses and geometric TV decay.

## Main declarations

* `Matrix.IsPrimitive.exists_one_le_geometric_maxTvDist`
* `Matrix.IsPrimitive.exists_geometric_maxTvDist`
* `Matrix.exists_maxTvDist_le_of_geometric`
* `Matrix.exists_nonreversible_primitive_geometric_maxTvDist_witness`

## Source correspondence

Reference:
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017, Chapter 4.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset

namespace Matrix

section GeometricMixing

private lemma sum_sub_mul_le_tvDistVec {Z : Type*} [Fintype Z] {a b w : Z → ℝ}
    (hsum : ∑ z : Z, a z = ∑ z : Z, b z) {M : ℝ}
    (hw : ∀ z : Z, 0 ≤ w z ∧ w z ≤ M) :
    ∑ z : Z, (a z - b z) * w z ≤ M * ProbabilityTheory.tvDistVec a b := by
  have hshift : ∑ z : Z, (a z - b z) * w z = ∑ z : Z, (a z - b z) * (w z - M / 2) := by
    have h0 : ∑ z : Z, (a z - b z) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
    have hconst : ∑ z : Z, (a z - b z) * (M / 2) = 0 := by rw [← sum_mul, h0, zero_mul]
    simp_rw [mul_sub]; rw [sum_sub_distrib, hconst, sub_zero]
  rw [hshift, ProbabilityTheory.tvDistVec_apply]
  have hle : ∑ z : Z, (a z - b z) * (w z - M / 2) ≤ ∑ z : Z, |a z - b z| * (M / 2) := by
    refine sum_le_sum fun z _ ↦ ?_
    have habs : |w z - M / 2| ≤ M / 2 :=
      abs_le.mpr ⟨by linarith [(hw z).1], by linarith [(hw z).2]⟩
    calc (a z - b z) * (w z - M / 2)
        ≤ |(a z - b z) * (w z - M / 2)| := le_abs_self _
      _ = |a z - b z| * |w z - M / 2| := abs_mul _ _
      _ ≤ |a z - b z| * (M / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  calc ∑ z : Z, (a z - b z) * (w z - M / 2)
      ≤ (∑ z : Z, |a z - b z|) * (M / 2) := hle.trans_eq (sum_mul ..).symm
    _ = M * ((1 / 2 : ℝ) * ∑ z : Z, |a z - b z|) := by ring

private lemma tvDistVec_eq_sum_sub_mul_ind {Z : Type*} [Fintype Z] {a b : Z → ℝ}
    (hsum : ∑ z : Z, a z = ∑ z : Z, b z) :
    ProbabilityTheory.tvDistVec a b =
      ∑ z : Z, (a z - b z) * (if b z ≤ a z then (1 : ℝ) else 0) := by
  have h0 : ∑ z : Z, (a z - b z) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
  have hpt (z : Z) :
      2 * ((a z - b z) * (if b z ≤ a z then (1 : ℝ) else 0)) = |a z - b z| + (a z - b z) := by
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
  have h2 : 2 * ∑ z : Z, (a z - b z) * (if b z ≤ a z then (1 : ℝ) else 0) =
      ∑ z : Z, |a z - b z| := by
    rw [mul_sum, sum_congr rfl fun z _ ↦ hpt z, sum_add_distrib, h0, add_zero]
  rw [ProbabilityTheory.tvDistVec_apply]; linarith

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

private noncomputable def ergodicCoeff [Nonempty Z] (P : Matrix Z Z ℝ) (t : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun p : Z × Z ↦
    ProbabilityTheory.tvDistVec ((P ^ t) p.1) ((P ^ t) p.2)

private lemma ergodicCoeff_nonneg [Nonempty Z] (P : Matrix Z Z ℝ) (t : ℕ) :
    0 ≤ ergodicCoeff P t := by
  have z₀ : Z := Classical.arbitrary Z
  exact (ProbabilityTheory.tvDistVec_nonneg ((P ^ t) z₀) ((P ^ t) z₀)).trans
    (le_sup' (fun p : Z × Z ↦ ProbabilityTheory.tvDistVec ((P ^ t) p.1) ((P ^ t) p.2))
      (mem_univ (z₀, z₀)))

private lemma maxTvDist_le_ergodicCoeff [Nonempty Z] {P : Matrix Z Z ℝ} {ν : Z → ℝ}
    (hstat : ProbabilityTheory.IsStationaryMeasure P ν) (hprob : ProbabilityTheory.IsProbDist ν)
    (t : ℕ) : P.maxTvDist ν t ≤ ergodicCoeff P t := by
  rw [maxTvDist_eq_sup']
  refine sup'_le _ _ fun x _ ↦ ?_
  have hνt : ν ᵥ* (P ^ t) = ν := hstat.pow t
  have hdiff (z : Z) : |(P ^ t) x z - ν z| ≤ ∑ y : Z, ν y * |(P ^ t) x z - (P ^ t) y z| := by
    have heq : (P ^ t) x z - ν z = ∑ y : Z, ν y * ((P ^ t) x z - (P ^ t) y z) := by
      have h1 : ∑ y : Z, ν y * (P ^ t) x z = (P ^ t) x z := by
        rw [← sum_mul, hprob.sum_eq_one, one_mul]
      have h2 : ∑ y : Z, ν y * (P ^ t) y z = ν z := congrFun hνt z
      simp_rw [mul_sub]; rw [sum_sub_distrib, h1, h2]
    rw [heq]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hprob.nonneg y)]
  calc ProbabilityTheory.tvDistVec ((P ^ t) x) ν
      = (1 / 2 : ℝ) * ∑ z : Z, |(P ^ t) x z - ν z| := ProbabilityTheory.tvDistVec_apply _ _
    _ ≤ (1 / 2 : ℝ) * ∑ z : Z, ∑ y : Z, ν y * |(P ^ t) x z - (P ^ t) y z| :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ hdiff z) (by norm_num)
    _ = ∑ y : Z, ν y * ProbabilityTheory.tvDistVec ((P ^ t) x) ((P ^ t) y) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← mul_sum, ProbabilityTheory.tvDistVec_apply]; ring
    _ ≤ ∑ y : Z, ν y * ergodicCoeff P t := sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left
          (le_sup' (fun p : Z × Z ↦ ProbabilityTheory.tvDistVec ((P ^ t) p.1) ((P ^ t) p.2))
            (mem_univ (x, y)))
          (hprob.nonneg y)
    _ = ergodicCoeff P t := by rw [← sum_mul, hprob.sum_eq_one, one_mul]

private lemma ergodicCoeff_le_two_mul_maxTvDist [Nonempty Z] (P : Matrix Z Z ℝ) (ν : Z → ℝ)
    (t : ℕ) : ergodicCoeff P t ≤ 2 * P.maxTvDist ν t := by
  refine sup'_le _ _ fun p _ ↦ ?_
  have h1 : ProbabilityTheory.tvDistVec ((P ^ t) p.1) ν ≤ P.maxTvDist ν t := by
    rw [maxTvDist_eq_sup']
    exact le_sup' (fun x : Z ↦ ProbabilityTheory.tvDistVec ((P ^ t) x) ν) (mem_univ p.1)
  have h2 : ProbabilityTheory.tvDistVec ((P ^ t) p.2) ν ≤ P.maxTvDist ν t := by
    rw [maxTvDist_eq_sup']
    exact le_sup' (fun x : Z ↦ ProbabilityTheory.tvDistVec ((P ^ t) x) ν) (mem_univ p.2)
  have htri := ProbabilityTheory.tvDistVec_triangle ((P ^ t) p.1) ν ((P ^ t) p.2)
  rw [ProbabilityTheory.tvDistVec_comm ν ((P ^ t) p.2)] at htri
  linarith

private lemma ergodicCoeff_add_le [Nonempty Z] {P : Matrix Z Z ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (s t : ℕ) :
    ergodicCoeff P (s + t) ≤ ergodicCoeff P s * ergodicCoeff P t := by
  refine sup'_le _ _ fun p _ ↦ ?_
  set a : Z → ℝ := (P ^ s) p.1
  set b : Z → ℝ := (P ^ s) p.2
  set Q : Matrix Z Z ℝ := P ^ t
  have hPs := hP.pow s
  have hPt := hP.pow t
  have hPst := hP.pow (s + t)
  have ha_eq : (P ^ (s + t)) p.1 = a ᵥ* Q := by
    ext z; simp [a, Q, pow_add, Matrix.mul_apply, vecMul, dotProduct]
  have hb_eq : (P ^ (s + t)) p.2 = b ᵥ* Q := by
    ext z; simp [b, Q, pow_add, Matrix.mul_apply, vecMul, dotProduct]
  let w₀ : Z → ℝ := fun z ↦ if (b ᵥ* Q) z ≤ (a ᵥ* Q) z then 1 else 0
  have hw₀ (z : Z) : 0 ≤ w₀ z ∧ w₀ z ≤ 1 := by
    dsimp [w₀]; split_ifs <;> constructor <;> norm_num
  let u : Z → ℝ := fun i ↦ ∑ z : Z, Q i z * w₀ z
  have htv_eq : ProbabilityTheory.tvDistVec ((P ^ (s + t)) p.1) ((P ^ (s + t)) p.2) =
      ∑ i : Z, (a i - b i) * u i := by
    have hrow : ∑ z : Z, (P ^ (s + t)) p.1 z = ∑ z : Z, (P ^ (s + t)) p.2 z := by
      rw [hPst.row_sum p.1, hPst.row_sum p.2]
    rw [tvDistVec_eq_sum_sub_mul_ind hrow]
    simp_rw [ha_eq, hb_eq]
    calc ∑ z : Z, ((a ᵥ* Q) z - (b ᵥ* Q) z) * w₀ z
        = ∑ z : Z, ∑ i : Z, (a i - b i) * (Q i z * w₀ z) := by
          refine sum_congr rfl fun z _ ↦ ?_
          simp only [vecMul, dotProduct, ← sum_sub_distrib, sum_mul]
          exact sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Z, (a i - b i) * u i := by
          rw [sum_comm]; exact sum_congr rfl fun i _ ↦ (mul_sum ..).symm
  obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_inf' univ_nonempty u
  have hu_bd (i : Z) : 0 ≤ u i - u j₀ ∧ u i - u j₀ ≤ ergodicCoeff P t := by
    refine ⟨sub_nonneg.mpr (hj₀ ▸ inf'_le u (mem_univ i)), ?_⟩
    have hdiff : u i - u j₀ = ∑ z : Z, (Q i z - Q j₀ z) * w₀ z := by
      dsimp [u]; rw [← sum_sub_distrib]; exact sum_congr rfl fun z _ ↦ by ring
    rw [hdiff]
    have hQsum : ∑ z : Z, Q i z = ∑ z : Z, Q j₀ z := by rw [hPt.row_sum i, hPt.row_sum j₀]
    exact (sum_sub_mul_le_tvDistVec hQsum hw₀).trans (by
      rw [one_mul]
      exact le_sup' (fun q : Z × Z ↦ ProbabilityTheory.tvDistVec ((P ^ t) q.1) ((P ^ t) q.2))
        (mem_univ (i, j₀)))
  have hab_sum : ∑ i : Z, a i = ∑ i : Z, b i := by rw [hPs.row_sum p.1, hPs.row_sum p.2]
  have hshift : ∑ i : Z, (a i - b i) * u i = ∑ i : Z, (a i - b i) * (u i - u j₀) := by
    have h0 : ∑ i : Z, (a i - b i) * u j₀ = 0 := by
      rw [← sum_mul, sum_sub_distrib, hab_sum, sub_self, zero_mul]
    simp_rw [mul_sub]; rw [sum_sub_distrib, h0, sub_zero]
  rw [htv_eq, hshift]
  calc ∑ i : Z, (a i - b i) * (u i - u j₀)
      ≤ ergodicCoeff P t * ProbabilityTheory.tvDistVec a b :=
        sum_sub_mul_le_tvDistVec hab_sum hu_bd
    _ ≤ ergodicCoeff P t * ergodicCoeff P s := mul_le_mul_of_nonneg_left
        (le_sup' (fun q : Z × Z ↦ ProbabilityTheory.tvDistVec ((P ^ s) q.1) ((P ^ s) q.2))
          (mem_univ p))
        (ergodicCoeff_nonneg P t)
    _ = ergodicCoeff P s * ergodicCoeff P t := mul_comm _ _

private lemma ergodicCoeff_mul_le_pow [Nonempty Z] {P : Matrix Z Z ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (t₀ n : ℕ) :
    ergodicCoeff P (t₀ * n) ≤ ergodicCoeff P t₀ ^ n := by
  induction n with
  | zero =>
    rw [mul_zero, pow_zero]
    have hP0 := hP.pow 0
    refine sup'_le _ _ fun p _ ↦ ProbabilityTheory.tvDistVec_le_one ?_ ?_
    · exact ⟨fun z ↦ hP0.nonneg p.1 z, hP0.row_sum p.1⟩
    · exact ⟨fun z ↦ hP0.nonneg p.2 z, hP0.row_sum p.2⟩
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (ergodicCoeff_add_le hP (t₀ * n) t₀).trans
      (mul_le_mul_of_nonneg_right ih (ergodicCoeff_nonneg P t₀))

/-- Every finite primitive row-stochastic matrix mixes geometrically in total variation with
prefactor $C \ge 1$ and rate $\kappa \in (0, 1)$, without requiring reversibility. -/
theorem IsPrimitive.exists_one_le_geometric_maxTvDist [Nonempty Z] {P : Matrix Z Z ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hPrim : P.IsPrimitive) {ν : Z → ℝ}
    (hstat : ProbabilityTheory.IsStationaryMeasure P ν) (hprob : ProbabilityTheory.IsProbDist ν) :
    ∃ C ≥ (1 : ℝ), ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, P.maxTvDist ν k ≤ C * κ ^ k := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hPrim.tendsto_maxTvDist hP hstat hprob)
    (1 / 4 : ℝ) (by norm_num)
  let t₀ : ℕ := max 1 N
  have ht₀_pos : 0 < t₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N)
  have ht₀_real : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht₀_pos
  have hd_t₀ : P.maxTvDist ν t₀ ≤ 1 / 4 := by
    have hlt := hN t₀ (le_max_right 1 N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxTvDist_nonneg P ν t₀)] at hlt
    exact hlt.le
  have herg_t₀ : ergodicCoeff P t₀ ≤ 1 / 2 := by
    linarith [ergodicCoeff_le_two_mul_maxTvDist P ν t₀]
  let κ : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / (t₀ : ℝ))
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
  have hκ_lt : κ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  refine ⟨2, by norm_num, κ, ⟨hκ_pos, hκ_lt⟩, fun k ↦ ?_⟩
  let q : ℕ := k / t₀
  have hkq : t₀ * q ≤ k := Nat.mul_div_le k t₀
  have hkq_lt : k < t₀ * (q + 1) := Nat.lt_mul_div_succ k ht₀_pos
  have hdiv_le : (k : ℝ) / (t₀ : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ ht₀_real]
    have hcast : (k : ℝ) ≤ (t₀ : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hkq_lt.le
    linarith
  have hstep1 : P.maxTvDist ν k ≤ (1 / 2 : ℝ) ^ q :=
    calc P.maxTvDist ν k
        ≤ P.maxTvDist ν (t₀ * q) := maxTvDist_antitone hP hstat hkq
      _ ≤ ergodicCoeff P (t₀ * q) := maxTvDist_le_ergodicCoeff hstat hprob (t₀ * q)
      _ ≤ ergodicCoeff P t₀ ^ q := ergodicCoeff_mul_le_pow hP t₀ q
      _ ≤ (1 / 2 : ℝ) ^ q := pow_le_pow_left₀ (ergodicCoeff_nonneg P t₀) herg_t₀ q
  have hstep2 : (1 / 2 : ℝ) ^ q ≤ 2 * κ ^ k := by
    have hpow_k : κ ^ k = (1 / 2 : ℝ) ^ ((k : ℝ) / (t₀ : ℝ)) := by
      dsimp [κ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    have hpow_q : (1 / 2 : ℝ) ^ q = 2 * (1 / 2 : ℝ) ^ ((q : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
      ring
    rw [hpow_k, hpow_q]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hdiv_le) (by norm_num)
  exact hstep1.trans hstep2

/-- Every finite primitive row-stochastic matrix mixes geometrically in total variation:
there exist $C > 0$ and $\kappa \in (0, 1)$ such that $d(k) \le C \kappa^k$ for every
$k \in \mathbb{N}$. -/
theorem IsPrimitive.exists_geometric_maxTvDist [Nonempty Z] {P : Matrix Z Z ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hPrim : P.IsPrimitive) {ν : Z → ℝ}
    (hstat : ProbabilityTheory.IsStationaryMeasure P ν) (hprob : ProbabilityTheory.IsProbDist ν) :
    ∃ C > (0 : ℝ), ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, P.maxTvDist ν k ≤ C * κ ^ k := by
  obtain ⟨C, hC, κ, hκ, hmix⟩ := hPrim.exists_one_le_geometric_maxTvDist hP hstat hprob
  exact ⟨C, by linarith, κ, hκ, hmix⟩

/-- Logarithmic mixing-time upper bound from geometric total-variation decay: if
$d(k) \le C \kappa^k$ with $C \ge 1$ and $\kappa \in (0, 1)$, then for every $\alpha > 0$ there
exists $\tau \in \mathbb{N}$ with $d(\tau) \le \alpha$ and
$\tau \le (\log C + \log \max(1, 1/\alpha)) / (1 - \kappa) + 1$. -/
theorem exists_maxTvDist_le_of_geometric {P : Matrix Z Z ℝ} {ν : Z → ℝ} {C κ α : ℝ}
    (hC : 1 ≤ C) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hmix : ∀ k : ℕ, P.maxTvDist ν k ≤ C * κ ^ k)
    (hα : 0 < α) :
    ∃ τ : ℕ, P.maxTvDist ν τ ≤ α ∧
      (τ : ℝ) ≤ (Real.log C + Real.log (max 1 (1 / α))) / (1 - κ) + 1 := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hC0 : 0 < C := by linarith
  let B : ℝ := (Real.log C + Real.log (max 1 (1 / α))) / (1 - κ)
  have hB_nn : 0 ≤ B := div_nonneg (add_nonneg (Real.log_nonneg hC)
    (Real.log_nonneg (le_max_left 1 (1 / α)))) h1κ.le
  let τ : ℕ := Nat.ceil B
  refine ⟨τ, ?_, (Nat.ceil_lt_add_one hB_nn).le⟩
  have hB_le : B ≤ (τ : ℝ) := Nat.le_ceil B
  have hmul : Real.log (C / α) ≤ (1 - κ) * (τ : ℝ) := by
    have hlog_le : Real.log (1 / α) ≤ Real.log (max 1 (1 / α)) :=
      Real.log_le_log (by positivity) (le_max_right 1 (1 / α))
    have h1 : Real.log C + Real.log (1 / α) ≤ (1 - κ) * B := by
      dsimp [B]; rw [mul_div_cancel₀ _ h1κ.ne']; linarith
    have h2 : Real.log (C / α) = Real.log C + Real.log (1 / α) := by
      rw [div_eq_mul_one_div, Real.log_mul hC0.ne' (by positivity)]
    nlinarith
  have hκ_exp : κ ^ τ ≤ Real.exp (-((1 - κ) * (τ : ℝ))) := by
    have h1 : κ ≤ Real.exp (-(1 - κ)) := by
      have := Real.add_one_le_exp (-(1 - κ)); linarith
    calc κ ^ τ
        ≤ Real.exp (-(1 - κ)) ^ τ := pow_le_pow_left₀ hκ₀.le h1 τ
      _ = Real.exp (-((1 - κ) * (τ : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_le : Real.exp (-((1 - κ) * (τ : ℝ))) ≤ α / C := by
    have : -((1 - κ) * (τ : ℝ)) ≤ Real.log (α / C) := by
      rw [Real.log_div hα.ne' hC0.ne', Real.log_div hC0.ne' hα.ne'] at *
      linarith
    exact (Real.exp_le_exp.mpr this).trans_eq (Real.exp_log (div_pos hα hC0))
  calc P.maxTvDist ν τ
      ≤ C * κ ^ τ := hmix τ
    _ ≤ C * (α / C) := mul_le_mul_of_nonneg_left (hκ_exp.trans hexp_le) hC0.le
    _ = α := mul_div_cancel₀ α hC0.ne'

/-- Non-reversible positive witness on `Fin 3`: there exists a non-reversible primitive
row-stochastic matrix $P$ with stationary probability distribution $\nu$ and explicit geometric
total-variation decay $d(k) \le C \kappa^k$ ($C \ge 1$, $\kappa \in (0, 1)$). -/
theorem exists_nonreversible_primitive_geometric_maxTvDist_witness :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (ν : Fin 3 → ℝ),
      ProbabilityTheory.IsStochasticMatrix P ∧ P.IsPrimitive ∧
      ProbabilityTheory.IsStationaryMeasure P ν ∧ ProbabilityTheory.IsProbDist ν ∧
      ¬ ProbabilityTheory.IsReversibleMeasure P ν ∧
      ∃ C ≥ (1 : ℝ), ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, P.maxTvDist ν k ≤ C * κ ^ k := by
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    of fun i j : Fin 3 ↦ if j = i + 1 then (3 / 4 : ℝ) else (1 / 8 : ℝ)
  let ν : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  have hP : ProbabilityTheory.IsStochasticMatrix P :=
    ⟨fun i j ↦ by simp only [P, of_apply]; split_ifs <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_three]⟩
  have hPrim : P.IsPrimitive :=
    ⟨hP.nonneg, 1, zero_lt_one, fun i j ↦ by
      rw [pow_one]; simp only [P, of_apply]; split_ifs <;> norm_num⟩
  have hstat : ProbabilityTheory.IsStationaryMeasure P ν := by
    ext j; fin_cases j <;> norm_num [P, ν, vecMul, dotProduct, Fin.sum_univ_three]
  have hprob : ProbabilityTheory.IsProbDist ν :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun _ ↦ by norm_num [ν], by norm_num [ν, Fin.sum_univ_three]⟩
  have hnonrev : ¬ ProbabilityTheory.IsReversibleMeasure P ν := by
    intro hrev
    have h01 := hrev 0 1
    simp only [P, ν, of_apply] at h01
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at h01
    norm_num at h01
  obtain ⟨C, hC, κ, hκ, hmix⟩ := hPrim.exists_one_le_geometric_maxTvDist hP hstat hprob
  exact ⟨P, ν, hP, hPrim, hstat, hprob, hnonrev, C, hC, κ, hκ, hmix⟩

end GeometricMixing

end Matrix
