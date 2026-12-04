module

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain

/-!
# Geometric Total-Variation Mixing for Finite Markov Chains

Dobrushin total-variation contraction for row-stochastic matrices (connecting
`Matrix.dobrushinCoeff` to `ProbabilityTheory.tvDistVec`) and geometric total-variation
convergence to stationarity for primitive (irreducible and aperiodic) finite-state Markov chains
(Levin and Peres, *Markov Chains and Mixing Times*, 2nd ed., 2017, Theorem 4.9).

## Main declarations

* `Matrix.dobrushinCoeff_eq_sup'_tvDistVec`: identity
  $\tau(P) = \max_{x, y} d_{\mathrm{TV}}(P(x, \cdot), P(y, \cdot))$ for row-stochastic matrices.
* `Matrix.tvDistVec_vecMul_le_dobrushinCoeff`: Dobrushin total-variation
  contraction $d_{\mathrm{TV}}(\mu P, \nu P) \le \tau(P)\,d_{\mathrm{TV}}(\mu, \nu)$.
* `Matrix.dobrushinCoeff_lt_one_of_pos`: strict contraction $\tau(P) < 1$ when $P > 0$.
* `Matrix.IsPrimitive.exists_geometric_tvDistVec_bound`: geometric TV mixing
  $d_{\mathrm{TV}}(\nu P^t, \pi) \le C \alpha^t$ for primitive row-stochastic matrices.
* `Matrix.exists_geometric_tvDistVec_bound_of_isIrreducible_isAperiodic`: existence and uniqueness
  of a strictly positive stationary probability distribution $\pi$ together with geometric
  total-variation mixing from every initial state for irreducible, aperiodic stochastic matrices.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Matrix

section DobrushinTV
variable {S : Type*} [Fintype S]

private lemma tvDistVec_eq_one_sub_sum_min {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec μ ν = 1 - ∑ z : S, min (μ z) (ν z) := by
  have hpoint : ∀ z : S, |μ z - ν z| + 2 * min (μ z) (ν z) = μ z + ν z := fun z ↦ by
    rcases le_total (μ z) (ν z) with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
  have hsum : (∑ z : S, |μ z - ν z|) + 2 * ∑ z : S, min (μ z) (ν z) = 2 := by
    calc (∑ z : S, |μ z - ν z|) + 2 * ∑ z : S, min (μ z) (ν z)
        = ∑ z : S, (|μ z - ν z| + 2 * min (μ z) (ν z)) := by rw [mul_sum, ← sum_add_distrib]
      _ = ∑ z : S, (μ z + ν z) := sum_congr rfl fun z _ ↦ hpoint z
      _ = (∑ z : S, μ z) + ∑ z : S, ν z := sum_add_distrib
      _ = 2 := by rw [hμ.sum_eq_one, hν.sum_eq_one]; norm_num
  rw [tvDistVec_apply]
  linarith

/-- For a row-stochastic matrix $P$ on a nonempty finite state space, `Matrix.dobrushinCoeff P`
equals the maximum total-variation distance between rows of $P$. -/
theorem dobrushinCoeff_eq_sup'_tvDistVec [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    P.dobrushinCoeff = univ.sup' univ_nonempty (fun xy : S × S ↦ tvDistVec (P xy.1) (P xy.2)) := by
  rw [dobrushinCoeff_eq_sup']
  refine sup'_congr univ_nonempty rfl fun xy _ ↦ ?_
  exact (tvDistVec_eq_one_sub_sum_min ⟨hP.1 xy.1, hP.2 xy.1⟩ ⟨hP.1 xy.2, hP.2 xy.2⟩).symm

/-- Pairwise row total-variation distance is bounded by `P.dobrushinCoeff`. -/
theorem tvDistVec_rows_le_dobrushinCoeff [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (x y : S) :
    tvDistVec (P x) (P y) ≤ P.dobrushinCoeff := by
  rw [dobrushinCoeff_eq_sup'_tvDistVec hP]
  exact le_sup' (fun xy : S × S ↦ tvDistVec (P xy.1) (P xy.2)) (mem_univ (x, y))

/-- Upper bound criterion for `P.dobrushinCoeff` via row total-variation distances. -/
theorem dobrushinCoeff_le_of_forall_tvDistVec [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {c : ℝ}
    (h : ∀ x y : S, tvDistVec (P x) (P y) ≤ c) : P.dobrushinCoeff ≤ c := by
  rw [dobrushinCoeff_eq_sup'_tvDistVec hP]
  exact sup'_le univ_nonempty _ fun xy _ ↦ h xy.1 xy.2

private lemma sum_posPart_eq_tvDistVec {μ ν : S → ℝ} (heq : ∑ x : S, μ x = ∑ x : S, ν x) :
    ∑ x : S, max (μ x - ν x) 0 = tvDistVec μ ν := by
  have hzero : ∑ x : S, (μ x - ν x) = 0 := by rw [sum_sub_distrib, heq, sub_self]
  have hdecomp : ∀ x : S, |μ x - ν x| = 2 * max (μ x - ν x) 0 - (μ x - ν x) := by
    intro x
    rcases le_total 0 (μ x - ν x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  rw [tvDistVec_apply]
  have hsum : ∑ x : S, |μ x - ν x| = 2 * ∑ x : S, max (μ x - ν x) 0 - ∑ x : S, (μ x - ν x) := by
    simp_rw [hdecomp, sum_sub_distrib, ← mul_sum]
  linarith

private lemma sum_negPart_eq_tvDistVec {μ ν : S → ℝ} (heq : ∑ x : S, μ x = ∑ x : S, ν x) :
    ∑ x : S, max (ν x - μ x) 0 = tvDistVec μ ν := by
  rw [tvDistVec_comm]
  exact sum_posPart_eq_tvDistVec heq.symm

/-- Dobrushin total-variation contraction for row-stochastic matrices:
$d_{\mathrm{TV}}(\mu P, \nu P) \le \tau(P)\, d_{\mathrm{TV}}(\mu, \nu)$. -/
theorem tvDistVec_vecMul_le_dobrushinCoeff [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec (μ ᵥ* P) (ν ᵥ* P) ≤ P.dobrushinCoeff * tvDistVec μ ν := by
  by_cases hzero : tvDistVec μ ν = 0
  · obtain rfl := tvDistVec_eq_zero_iff.mp hzero
    simp
  · have hpos : 0 < tvDistVec μ ν := lt_of_le_of_ne (tvDistVec_nonneg μ ν) (Ne.symm hzero)
    have heq : ∑ x : S, μ x = ∑ x : S, ν x := hμ.sum_eq_one.trans hν.sum_eq_one.symm
    let d : ℝ := tvDistVec μ ν
    let a : S → ℝ := fun x ↦ max (μ x - ν x) 0 / d
    let b : S → ℝ := fun x ↦ max (ν x - μ x) 0 / d
    have ha_prob : IsProbDist a := by
      refine ⟨fun x ↦ div_nonneg (le_max_right _ _) hpos.le, ?_⟩
      simp only [a, ← sum_div, sum_posPart_eq_tvDistVec heq]
      exact div_self hpos.ne'
    have hb_prob : IsProbDist b := by
      refine ⟨fun x ↦ div_nonneg (le_max_right _ _) hpos.le, ?_⟩
      simp only [b, ← sum_div, sum_negPart_eq_tvDistVec heq]
      exact div_self hpos.ne'
    have hdiff : ∀ x : S, μ x - ν x = d * (a x - b x) := by
      intro x
      have hmax : max (μ x - ν x) 0 - max (ν x - μ x) 0 = μ x - ν x := by
        rcases le_total 0 (μ x - ν x) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_sub]
      simp only [a, b, ← sub_div, hmax]
      exact (mul_div_cancel₀ _ hpos.ne').symm
    have hvec : ∀ y : S, (μ ᵥ* P) y - (ν ᵥ* P) y = d * ((a ᵥ* P) y - (b ᵥ* P) y) := by
      intro y
      simp only [Matrix.vecMul, dotProduct, ← sum_sub_distrib, ← sub_mul, hdiff,
        mul_assoc, ← mul_sum]
    have hd_pos : 0 < d := hpos
    have htv_eq : tvDistVec (μ ᵥ* P) (ν ᵥ* P) = d * tvDistVec (a ᵥ* P) (b ᵥ* P) := by
      simp only [tvDistVec_apply, hvec, abs_mul, abs_of_pos hd_pos, ← mul_sum]
      ring
    have hcoupl : ∀ y : S, (a ᵥ* P) y - (b ᵥ* P) y =
        ∑ x : S, ∑ x' : S, a x * b x' * (P x y - P x' y) := by
      intro y
      have h1 : (a ᵥ* P) y = ∑ x : S, ∑ x' : S, a x * b x' * P x y := by
        simp only [Matrix.vecMul, dotProduct]
        refine sum_congr rfl fun x _ ↦ ?_
        calc a x * P x y = a x * (∑ x' : S, b x') * P x y := by rw [hb_prob.sum_eq_one, mul_one]
          _ = ∑ x' : S, a x * b x' * P x y := by rw [mul_sum, sum_mul]
      have h2 : (b ᵥ* P) y = ∑ x : S, ∑ x' : S, a x * b x' * P x' y := by
        simp only [Matrix.vecMul, dotProduct]
        rw [sum_comm]
        refine sum_congr rfl fun x' _ ↦ ?_
        calc b x' * P x' y = (∑ x : S, a x) * b x' * P x' y := by rw [ha_prob.sum_eq_one, one_mul]
          _ = ∑ x : S, a x * b x' * P x' y := by rw [sum_mul, sum_mul]
      rw [h1, h2, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x' _ ↦ by ring
    have hswap :
        (1 / 2 : ℝ) * ∑ y : S, ∑ x : S, ∑ x' : S, |a x * b x' * (P x y - P x' y)| =
          ∑ x : S, ∑ x' : S, a x * b x' * tvDistVec (P x) (P x') := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun x' _ ↦ ?_
      rw [tvDistVec_apply]
      have hterm : ∑ y : S, |a x * b x' * (P x y - P x' y)| =
          a x * b x' * ∑ y : S, |P x y - P x' y| := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (ha_prob.nonneg x) (hb_prob.nonneg x'))]
      rw [hterm]
      ring
    have hbound : tvDistVec (a ᵥ* P) (b ᵥ* P) ≤ P.dobrushinCoeff := by
      rw [tvDistVec_apply]
      calc (1 / 2 : ℝ) * ∑ y : S, |(a ᵥ* P) y - (b ᵥ* P) y|
          = (1 / 2 : ℝ) * ∑ y : S, |∑ x : S, ∑ x' : S, a x * b x' * (P x y - P x' y)| := by
            simp_rw [hcoupl]
        _ ≤ (1 / 2 : ℝ) * ∑ y : S, ∑ x : S, ∑ x' : S, |a x * b x' * (P x y - P x' y)| := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_) (by norm_num)
            exact (abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun x _ ↦ abs_sum_le_sum_abs _ _)
        _ = ∑ x : S, ∑ x' : S, a x * b x' * tvDistVec (P x) (P x') := hswap
        _ ≤ ∑ x : S, ∑ x' : S, a x * b x' * P.dobrushinCoeff := by
            refine sum_le_sum fun x _ ↦ sum_le_sum fun x' _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (tvDistVec_rows_le_dobrushinCoeff hP x x')
              (mul_nonneg (ha_prob.nonneg x) (hb_prob.nonneg x'))
        _ = P.dobrushinCoeff := by
            calc ∑ x : S, ∑ x' : S, a x * b x' * P.dobrushinCoeff
                = ∑ x : S, a x * (∑ x' : S, b x') * P.dobrushinCoeff := by
                  refine sum_congr rfl fun x _ ↦ ?_
                  rw [← sum_mul, ← mul_sum]
              _ = (∑ x : S, a x) * P.dobrushinCoeff := by
                  simp [hb_prob.sum_eq_one, sum_mul]
              _ = P.dobrushinCoeff := by rw [ha_prob.sum_eq_one, one_mul]
    rw [htv_eq, mul_comm d]
    exact mul_le_mul_of_nonneg_right hbound hpos.le

/-- Any entrywise strictly positive row-stochastic matrix has Dobrushin coefficient $< 1$. -/
theorem dobrushinCoeff_lt_one_of_pos [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hpos : ∀ x y : S, 0 < P x y) :
    P.dobrushinCoeff < 1 := by
  let ε : ℝ := univ.inf' univ_nonempty (fun p : S × S ↦ P p.1 p.2)
  have hε_pos : 0 < ε := (lt_inf'_iff univ_nonempty).mpr fun p _ ↦ hpos p.1 p.2
  have hε_le : ∀ x y : S, ε ≤ P x y := fun x y ↦ inf'_le _ (mem_univ (x, y))
  have hcard_ε : (Fintype.card S : ℝ) * ε ≤ 1 := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    calc (Fintype.card S : ℝ) * ε = ∑ _y : S, ε := by simp
      _ ≤ ∑ y : S, P x₀ y := sum_le_sum fun y _ ↦ hε_le x₀ y
      _ = 1 := hP.row_sum x₀
  have h2 : 1 - (Fintype.card S : ℝ) * ε < 1 := by
    have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul_pos : 0 < (Fintype.card S : ℝ) * ε := mul_pos hcard_pos hε_pos
    linarith
  refine (dobrushinCoeff_le_of_forall_tvDistVec hP fun x y ↦ ?_).trans_lt h2
  have hsum : ∑ z : S, |P x z - P y z| ≤ 2 * (1 - (Fintype.card S : ℝ) * ε) := by
    calc ∑ z : S, |P x z - P y z|
        = ∑ z : S, |(P x z - ε) - (P y z - ε)| := sum_congr rfl fun z _ ↦ by ring_nf
      _ ≤ ∑ z : S, ((P x z - ε) + (P y z - ε)) := sum_le_sum fun z _ ↦ by
            refine (abs_sub _ _).trans_eq ?_
            rw [abs_of_nonneg (sub_nonneg.mpr (hε_le x z)),
              abs_of_nonneg (sub_nonneg.mpr (hε_le y z))]
      _ = (∑ z : S, P x z) + (∑ z : S, P y z) - 2 * (Fintype.card S : ℝ) * ε := by
            simp [sum_add_distrib, sum_sub_distrib]; ring
      _ = 2 * (1 - (Fintype.card S : ℝ) * ε) := by rw [hP.row_sum x, hP.row_sum y]; ring
  rw [tvDistVec_apply]
  linarith

end DobrushinTV

section GeometricMixing
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Geometric total-variation mixing for primitive finite-state row-stochastic matrices
(Levin and Peres, *Markov Chains and Mixing Times*, 2nd ed., 2017, Theorem 4.9). -/
theorem IsPrimitive.exists_geometric_tvDistVec_bound {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) {π : S → ℝ}
    (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) :
    ∃ C > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (ν : S → ℝ) (t : ℕ), IsProbDist ν → tvDistVec (ν ᵥ* P ^ t) π ≤ C * α ^ t := by
  have : Nonempty S := hπ_prob.nonempty
  obtain ⟨m, hm_pos, hm⟩ := hPrim.exists_pos_pow
  have hPm : IsStochasticMatrix (P ^ m) := hP.pow m
  have hπ_m : IsStationaryMeasure (P ^ m) π := hπ.pow m
  let τ : ℝ := (P ^ m).dobrushinCoeff
  have hτ_lt_one : τ < 1 := dobrushinCoeff_lt_one_of_pos hPm hm
  let β : ℝ := max τ (1 / 2)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ_lt_one : β < 1 := max_lt hτ_lt_one (by norm_num)
  have hblock : ∀ (q : ℕ) {ν : S → ℝ}, IsProbDist ν →
      tvDistVec (ν ᵥ* P ^ (q * m)) π ≤ β ^ q := by
    intro q
    induction q with
    | zero =>
      intro ν hν
      simpa using tvDistVec_le_one hν hπ_prob
    | succ q ih =>
      intro ν hν
      have hrew : ν ᵥ* P ^ ((q + 1) * m) = ((ν ᵥ* P ^ (q * m)) ᵥ* P ^ m) := by
        rw [Nat.succ_mul, pow_add, Matrix.vecMul_vecMul]
      rw [hrew, pow_succ']
      calc tvDistVec ((ν ᵥ* P ^ (q * m)) ᵥ* P ^ m) π
          = tvDistVec ((ν ᵥ* P ^ (q * m)) ᵥ* P ^ m) (π ᵥ* P ^ m) := by
            rw [(isStationaryMeasure_iff _ π).mp hπ_m]
        _ ≤ τ * tvDistVec (ν ᵥ* P ^ (q * m)) π :=
            tvDistVec_vecMul_le_dobrushinCoeff hPm ((hP.pow (q * m)).vecMul_isProbDist hν) hπ_prob
        _ ≤ β * tvDistVec (ν ᵥ* P ^ (q * m)) π :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (tvDistVec_nonneg _ _)
        _ ≤ β * β ^ q := mul_le_mul_of_nonneg_left (ih hν) hβ_pos.le
  let α : ℝ := β ^ ((1 : ℝ) / (m : ℝ))
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hβ_pos _
  have hα_lt_one : α < 1 := Real.rpow_lt_one hβ_pos.le hβ_lt_one (one_div_pos.mpr hm_real_pos)
  have hα_pow_m : α ^ m = β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le, one_div_mul_cancel hm_real_pos.ne',
      Real.rpow_one]
  refine ⟨β⁻¹, inv_pos.mpr hβ_pos, α, ⟨hα_pos, hα_lt_one⟩, fun ν t hν ↦ ?_⟩
  let q : ℕ := t / m
  have hqm_le : q * m ≤ t := Nat.div_mul_le_self t m
  have ht_lt : t < (q + 1) * m := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add hm_pos
  have hanti : tvDistVec (ν ᵥ* P ^ t) π ≤ tvDistVec (ν ᵥ* P ^ (q * m)) π :=
    (hP.tvDistVec_vecMul_pow_antitone hπ ν) hqm_le
  have hpow_cmp : β ^ (q + 1) ≤ α ^ t := by
    rw [← hα_pow_m, ← pow_mul, mul_comm m (q + 1)]
    exact pow_le_pow_of_le_one hα_pos.le hα_lt_one.le ht_lt.le
  calc tvDistVec (ν ᵥ* P ^ t) π
      ≤ tvDistVec (ν ᵥ* P ^ (q * m)) π := hanti
    _ ≤ β ^ q := hblock q hν
    _ = β⁻¹ * β ^ (q + 1) := by rw [pow_succ', inv_mul_cancel_left₀ hβ_pos.ne']
    _ ≤ β⁻¹ * α ^ t := mul_le_mul_of_nonneg_left hpow_cmp (inv_nonneg.mpr hβ_pos.le)

/-- Irreducible and aperiodic finite-state row-stochastic matrices admit a unique strictly
positive stationary distribution and mix geometrically in total variation. -/
theorem exists_geometric_tvDistVec_bound_of_isIrreducible_isAperiodic [Nonempty S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) :
    ∃ (π : S → ℝ), IsProbDist π ∧ IsStationaryMeasure P π ∧ (∀ s : S, 0 < π s) ∧
      (∀ π' : S → ℝ, IsProbDist π' → IsStationaryMeasure P π' → π' = π) ∧
      ∃ C > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (ν : S → ℝ) (t : ℕ), IsProbDist ν → tvDistVec (ν ᵥ* P ^ t) π ≤ C * α ^ t := by
  obtain ⟨y₀⟩ := ‹Nonempty S›
  have hUni : P.IsUnichain := (isUnichain_iff_exists_forall_pow_pos hP).mpr
    ⟨y₀, fun x ↦ let ⟨k, _, hk⟩ := hIrr.hasAccess x y₀; ⟨k, hk⟩⟩
  obtain ⟨π, ⟨hπ_prob, hπ_stat⟩, hπ_uniq⟩ := (isUnichain_iff_existsUnique_stationary hP).mp hUni
  have hπ_pos : ∀ s : S, 0 < π s := hIrr.transpose.pos_of_mulVec_eq_smul hπ_prob.nonneg
    (fun h0 ↦ by have := hπ_prob.sum_eq_one; simp [h0] at this)
    (by rw [mulVec_transpose, one_smul]; exact hπ_stat)
  have hPrim : P.IsPrimitive := (isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩
  obtain ⟨C, hC, α, hα, hmix⟩ := hPrim.exists_geometric_tvDistVec_bound hP hπ_stat hπ_prob
  exact ⟨π, hπ_prob, hπ_stat, hπ_pos, fun π' hp hs ↦ hπ_uniq π' ⟨hp, hs⟩, C, hC, α, hα, hmix⟩

/-- Row-wise geometric total-variation mixing from every initial state $s_0 \in S$. -/
theorem tvDistVec_row_pow_le_of_isIrreducible_isAperiodic
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) :
    ∃ C > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (s₀ : S) (t : ℕ), tvDistVec ((P ^ t) s₀) π ≤ C * α ^ t := by
  have hPrim : P.IsPrimitive := (isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩
  obtain ⟨C, hC, α, hα, hmix⟩ := hPrim.exists_geometric_tvDistVec_bound hP hπ_stat hπ_prob
  refine ⟨C, hC, α, hα, fun s₀ t ↦ ?_⟩
  have hrow : (Pi.single s₀ (1 : ℝ)) ᵥ* P ^ t = (P ^ t) s₀ := by
    ext j
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [← hrow]
  exact hmix (Pi.single s₀ 1) t (isProbDist_pi_single s₀)

/-! ### Base-case and sharpness witnesses on `Fin 2` -/

/-- Base-case witness: the two-state lazy flip chain has Dobrushin coefficient `1 / 2`. -/
lemma dobrushinCoeff_flipChainFinTwo : flipChainFinTwo.dobrushinCoeff = 1 / 2 := by
  refine le_antisymm
    (dobrushinCoeff_le_of_forall_tvDistVec isStochasticMatrix_flipChainFinTwo fun i j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;>
      simp [tvDistVec_apply, Fin.sum_univ_two, flipChainFinTwo_apply] <;> norm_num
  · calc (1 / 2 : ℝ) = tvDistVec (flipChainFinTwo 0) (flipChainFinTwo 1) := by
          simp [tvDistVec_apply, Fin.sum_univ_two, flipChainFinTwo_apply]; norm_num
      _ ≤ flipChainFinTwo.dobrushinCoeff :=
          tvDistVec_rows_le_dobrushinCoeff isStochasticMatrix_flipChainFinTwo 0 1

/-- Base-case witness: `flipChainFinTwo` satisfies the geometric mixing conclusion with `C = 1`
and `α = 1 / 2`. -/
lemma tvDistVec_flipChainFinTwo_pow (ν : Fin 2 → ℝ) (hν : IsProbDist ν) (t : ℕ) :
    tvDistVec (ν ᵥ* flipChainFinTwo ^ t) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ≤
      1 * (1 / 2 : ℝ) ^ t := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hπ_prob : IsProbDist π := ⟨fun _ ↦ by norm_num, by simp [π]⟩
  have hπ_stat : IsStationaryMeasure flipChainFinTwo π :=
    isReversibleMeasure_flipChainFinTwo.isStationaryMeasure isStochasticMatrix_flipChainFinTwo
  induction t with
  | zero =>
    simpa [π] using tvDistVec_le_one hν hπ_prob
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    calc tvDistVec ((ν ᵥ* flipChainFinTwo ^ t) ᵥ* flipChainFinTwo) π
        = tvDistVec ((ν ᵥ* flipChainFinTwo ^ t) ᵥ* flipChainFinTwo) (π ᵥ* flipChainFinTwo) := by
          rw [(isStationaryMeasure_iff _ π).mp hπ_stat]
      _ ≤ flipChainFinTwo.dobrushinCoeff * tvDistVec (ν ᵥ* flipChainFinTwo ^ t) π :=
          tvDistVec_vecMul_le_dobrushinCoeff isStochasticMatrix_flipChainFinTwo
            ((isStochasticMatrix_flipChainFinTwo.pow t).vecMul_isProbDist hν) hπ_prob
      _ = (1 / 2 : ℝ) * tvDistVec (ν ᵥ* flipChainFinTwo ^ t) π := by
          rw [dobrushinCoeff_flipChainFinTwo]
      _ ≤ (1 / 2 : ℝ) * (1 * (1 / 2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 1 * (1 / 2 : ℝ) ^ (t + 1) := by ring

/-- Sharpness witness: without aperiodicity, an irreducible stochastic matrix need not mix
geometrically to its stationary distribution (`swapMatrixFinTwo` stays at TV distance `1 / 2`). -/
lemma not_geometric_tvDistVec_swapMatrixFinTwo :
    ¬ ∃ C > 0, ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (s₀ : Fin 2) (t : ℕ),
        tvDistVec ((swapMatrixFinTwo ^ t) s₀) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ≤ C * α ^ t := by
  rintro ⟨C, hC, α, ⟨hα0, hα1⟩, hbound⟩
  have hpow : ∀ t : ℕ,
      tvDistVec ((swapMatrixFinTwo ^ t) 0) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 / 2 := by
    intro t
    induction t with
    | zero =>
      simp [tvDistVec_apply, Fin.sum_univ_two]; norm_num
    | succ t ih =>
      have hstep : (swapMatrixFinTwo ^ (t + 1)) 0 0 = (swapMatrixFinTwo ^ t) 0 1 ∧
          (swapMatrixFinTwo ^ (t + 1)) 0 1 = (swapMatrixFinTwo ^ t) 0 0 := by
        rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [swapMatrixFinTwo_apply]
      rw [tvDistVec_apply, Fin.sum_univ_two, hstep.1, hstep.2, add_comm]
      simpa [tvDistVec_apply, Fin.sum_univ_two] using ih
  have ht : ∀ t : ℕ, 1 / 2 ≤ C * α ^ t := fun t ↦ hpow t ▸ hbound 0 t
  have htend : Tendsto (fun t : ℕ ↦ C * α ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).const_mul C
  have hle : (1 / 2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend ht
  linarith

end GeometricMixing

end Matrix
