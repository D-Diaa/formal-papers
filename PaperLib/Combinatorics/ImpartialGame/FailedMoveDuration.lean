module

public import PaperLib.Combinatorics.ImpartialGame.FailedMoveValue

/-!
# Independent Failed-Move Impartial Games: Duration Distribution, Moments, and Parity Expectation

This module establishes the exact negative-binomial duration distribution, expectation, variance,
parity-expectation identity, and small-`p` limit for impartial normal-play games with independent
Bernoulli(`p`) move failures under remoteness-optimal stationary play, building on
`PaperLib.Combinatorics.ImpartialGame.FailedMoveValue`:

1. **Terminal positions (`\label{prop:duration}`)**:
   `Digraph.playMeasure_terminationTime_eq_nat_of_isSink`,
   `Digraph.integral_terminationTime_real_of_isSink`, and
   `Digraph.variance_terminationTime_real_of_isSink` (`T = 0` almost surely, `E[T] = 0`,
   `Var(T) = 0`).
2. **Negative-binomial waiting time under remoteness-optimal stationary play
   (`\label{prop:duration}`)**:
   `Digraph.playMeasure_terminationTime_eq_nat`, `Digraph.integrable_terminationTime_real`,
   `Digraph.memLp_two_terminationTime_real`, `Digraph.integral_terminationTime_real`
   (`E[T] = R(s₀) / p`), and `Digraph.variance_terminationTime_real`
   (`Var(T) = R(s₀) * (1 - p) / p^2`) for `0 < p < 1`.
3. **Parity-expectation identity and small-`p` limit (`\label{cor:parity_expectation}`)**:
   `Digraph.integral_neg_one_pow_terminationTime` (`E[(-1)^T] = (-(p / (2 - p)))^(R(s₀))`),
   `Digraph.playMeasure_real_player1WinsEvent_eq_sub_integral_neg_one_pow`
   (`P(P1 wins) = (1 - E[(-1)^T]) / 2`), and `Digraph.tendsto_failedMoveValue_nhdsWithin_zero`
   (`w_p(s₀) → 1 / 2` as `p ↓ 0` for non-sink `s₀`), plus a `[Nontrivial]` witness on `Fin 3`.

## Main declarations

- `Digraph.playMeasure_terminationTime_eq_nat_of_isSink`,
  `Digraph.integral_terminationTime_real_of_isSink`,
  `Digraph.variance_terminationTime_real_of_isSink`
- `Digraph.playMeasure_terminationTime_eq_nat`,
  `Digraph.playMeasure_terminationTime_eq_nat_of_lt`,
  `Digraph.playMeasure_terminationTime_eq_nat_of_le`,
  `Digraph.integrable_terminationTime_real`,
  `Digraph.memLp_two_terminationTime_real`,
  `Digraph.integral_terminationTime_real`,
  `Digraph.variance_terminationTime_real`
- `Digraph.integral_neg_one_pow_terminationTime`,
  `Digraph.playMeasure_real_player1WinsEvent_eq_sub_integral_neg_one_pow`,
  `Digraph.tendsto_failedMoveValue_nhdsWithin_zero`
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Preorder ProbabilityTheory Relation Set
open scoped ENNReal NNReal Topology

namespace Digraph

section SeriesIdentities

private lemma hasSum_negBinom_series {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ (Nat.choose (r - 1 + k) (r - 1) : ℝ) * x ^ k)
      (1 / (1 - x) ^ r) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  simpa [Nat.add_sub_cancel, add_comm] using hasSum_choose_mul_geometric_of_norm_lt_one m hx

private lemma mul_choose_negBinom {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (r + k) * Nat.choose (r - 1 + k) (r - 1) = r * Nat.choose (r + k) r := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  have h := Nat.add_one_mul_choose_eq (m + k) m
  have h1 : m + 1 + k = m + k + 1 := by omega
  rw [Nat.add_sub_cancel, h1, h, Nat.mul_comm]

private lemma hasSum_negBinom_first_moment {r : ℕ} (hr : 0 < r) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    HasSum (fun k : ℕ ↦ (Nat.choose (r - 1 + k) (r - 1) : ℝ) * p ^ r * (1 - p) ^ k *
        ((r + k : ℕ) : ℝ))
      ((r : ℝ) / p) := by
  have hnorm : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hp1)]; linarith
  have hbase := (hasSum_choose_mul_geometric_of_norm_lt_one r hnorm).mul_left ((r : ℝ) * p ^ r)
  have heq : (fun k : ℕ ↦ (r : ℝ) * p ^ r * ((Nat.choose (k + r) r : ℝ) * (1 - p) ^ k)) =
      fun k : ℕ ↦ (Nat.choose (r - 1 + k) (r - 1) : ℝ) * p ^ r * (1 - p) ^ k *
        ((r + k : ℕ) : ℝ) := by
    funext k
    have hch : ((r + k : ℕ) : ℝ) * (Nat.choose (r - 1 + k) (r - 1) : ℝ) =
        (r : ℝ) * (Nat.choose (r + k) r : ℝ) := by exact_mod_cast mul_choose_negBinom hr k
    rw [add_comm k r]
    calc (r : ℝ) * p ^ r * ((Nat.choose (r + k) r : ℝ) * (1 - p) ^ k)
        = ((r : ℝ) * (Nat.choose (r + k) r : ℝ)) * (p ^ r * (1 - p) ^ k) := by ring
      _ = (((r + k : ℕ) : ℝ) * (Nat.choose (r - 1 + k) (r - 1) : ℝ)) *
            (p ^ r * (1 - p) ^ k) := by rw [hch]
      _ = (Nat.choose (r - 1 + k) (r - 1) : ℝ) * p ^ r * (1 - p) ^ k *
            ((r + k : ℕ) : ℝ) := by ring
  rw [heq] at hbase
  convert hbase using 1
  have hp_ne : p ≠ 0 := hp0.ne'
  rw [show 1 - (1 - p) = p by ring, pow_succ]
  field_simp [hp_ne]

private lemma hasSum_negBinom_second_moment {r : ℕ} (hr : 0 < r) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    HasSum (fun k : ℕ ↦ (Nat.choose (r - 1 + k) (r - 1) : ℝ) * p ^ r * (1 - p) ^ k *
        (((r + k : ℕ) : ℝ) ^ 2))
      (((r : ℝ) * (1 - p) + (r : ℝ) ^ 2) / p ^ 2) := by
  have hnorm : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hp1)]; linarith
  have hfac : HasSum (fun k : ℕ ↦ (Nat.choose (r - 1 + k) (r - 1) : ℝ) * p ^ r * (1 - p) ^ k *
        (((r + k : ℕ) : ℝ) * ((r + 1 + k : ℕ) : ℝ)))
      ((r : ℝ) * ((r : ℝ) + 1) / p ^ 2) := by
    have hbase := (hasSum_choose_mul_geometric_of_norm_lt_one (r + 1) hnorm).mul_left
      ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * p ^ r)
    have heq : (fun k : ℕ ↦ (r : ℝ) * ((r + 1 : ℕ) : ℝ) * p ^ r *
          ((Nat.choose (k + (r + 1)) (r + 1) : ℝ) * (1 - p) ^ k)) =
        fun k : ℕ ↦ (Nat.choose (r - 1 + k) (r - 1) : ℝ) * p ^ r * (1 - p) ^ k *
          (((r + k : ℕ) : ℝ) * ((r + 1 + k : ℕ) : ℝ)) := by
      funext k
      have h1 : ((r + k : ℕ) : ℝ) * (Nat.choose (r - 1 + k) (r - 1) : ℝ) =
          (r : ℝ) * (Nat.choose (r + k) r : ℝ) := by exact_mod_cast mul_choose_negBinom hr k
      have h2 : ((r + 1 + k : ℕ) : ℝ) * (Nat.choose (r + k) r : ℝ) =
          ((r + 1 : ℕ) : ℝ) * (Nat.choose (r + 1 + k) (r + 1) : ℝ) := by
        exact_mod_cast mul_choose_negBinom (Nat.succ_pos r) k
      rw [add_comm k (r + 1)]
      calc (r : ℝ) * ((r + 1 : ℕ) : ℝ) * p ^ r *
              ((Nat.choose (r + 1 + k) (r + 1) : ℝ) * (1 - p) ^ k)
          = (r : ℝ) * (((r + 1 : ℕ) : ℝ) * (Nat.choose (r + 1 + k) (r + 1) : ℝ)) *
              (p ^ r * (1 - p) ^ k) := by ring
        _ = (r : ℝ) * (((r + 1 + k : ℕ) : ℝ) * (Nat.choose (r + k) r : ℝ)) *
              (p ^ r * (1 - p) ^ k) := by rw [← h2]
        _ = ((r : ℝ) * (Nat.choose (r + k) r : ℝ)) * ((r + 1 + k : ℕ) : ℝ) *
              (p ^ r * (1 - p) ^ k) := by ring
        _ = (((r + k : ℕ) : ℝ) * (Nat.choose (r - 1 + k) (r - 1) : ℝ)) *
              ((r + 1 + k : ℕ) : ℝ) * (p ^ r * (1 - p) ^ k) := by rw [h1]
        _ = (Nat.choose (r - 1 + k) (r - 1) : ℝ) * p ^ r * (1 - p) ^ k *
              (((r + k : ℕ) : ℝ) * ((r + 1 + k : ℕ) : ℝ)) := by ring
    rw [heq] at hbase
    convert hbase using 1
    have hp_ne : p ≠ 0 := hp0.ne'
    push_cast
    rw [show 1 - (1 - p) = p by ring, show p ^ (r + 1 + 1) = p ^ r * p ^ 2 by ring]
    field_simp [hp_ne]
  have hsub := hfac.sub (hasSum_negBinom_first_moment hr hp0 hp1)
  convert hsub using 1
  · funext k; push_cast; ring
  · have hp_ne : p ≠ 0 := hp0.ne'
    field_simp [hp_ne]; ring

private lemma hasSum_negBinom_parity {r : ℕ} (hr : 0 < r) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun k : ℕ ↦ (Nat.choose (r - 1 + k) (r - 1) : ℝ) * p ^ r * (1 - p) ^ k *
        (-1 : ℝ) ^ (r + k))
      ((-(p / (2 - p))) ^ r) := by
  have hnorm : ‖-(1 - p)‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hp1)]; linarith
  have hbase := (hasSum_negBinom_series hr hnorm).mul_left ((-p) ^ r)
  convert hbase using 1
  · funext k
    rw [show (-p) ^ r = (-1 : ℝ) ^ r * p ^ r by rw [neg_eq_neg_one_mul, mul_pow],
      show (-(1 - p)) ^ k = (-1 : ℝ) ^ k * (1 - p) ^ k by rw [neg_eq_neg_one_mul, mul_pow],
      pow_add]
    ring
  · have hden : 2 - p ≠ 0 := by linarith
    rw [show 1 - -(1 - p) = 2 - p by ring, ← neg_div, div_pow, mul_one_div]

end SeriesIdentities

section DiscreteExpectation

private lemma measurable_enat_toNat : Measurable (ENat.toNat : ℕ∞ → ℕ) := by
  classical
  intro S _
  have heq : ENat.toNat ⁻¹' S =
      (⋃ (k : ℕ) (_ : k ∈ S), ({(k : ℕ∞)} : Set ℕ∞)) ∪
        if 0 ∈ S then ({⊤} : Set ℕ∞) else ∅ := by
    ext x
    cases x with
    | top =>
      by_cases h0 : 0 ∈ S <;> simp [h0]
    | coe k =>
      simp only [mem_preimage, ENat.toNat_natCast, mem_union, mem_iUnion, mem_singleton_iff]
      refine ⟨fun hk ↦ .inl ⟨k, hk, rfl⟩, ?_⟩
      rintro (⟨m, hm, hkm⟩ | htop)
      · exact ENat.natCast_inj.mp hkm ▸ hm
      · by_cases h0 : 0 ∈ S
        · rw [ite_eq_left h0, mem_singleton_iff] at htop
          exact absurd htop (ENat.natCast_ne_top k)
        · rw [ite_eq_right h0] at htop
          exact htop.elim
  rw [heq]
  refine (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_singleton _).union ?_
  by_cases h0 : 0 ∈ S
  · rw [ite_eq_left h0]; exact measurableSet_singleton _
  · rw [ite_eq_right h0]; exact MeasurableSet.empty

private lemma measurable_terminationTime_toNat {V : Type*} (G : Digraph V) {s₀ : V} :
    Measurable (fun ω : ℕ → G.PlayState s₀ ↦ (G.terminationTime ω).toNat) :=
  measurable_enat_toNat.comp G.measurable_terminationTime

private lemma measurable_terminationTimeReal {V : Type*} (G : Digraph V) {s₀ : V} :
    Measurable (fun ω : ℕ → G.PlayState s₀ ↦ ((G.terminationTime ω).toNat : ℝ)) :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp G.measurable_terminationTime_toNat

private lemma map_toNat_terminationTime_singleton {V : Type*} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) (n : ℕ) :
    ((G.playMeasure hwf hfin p π₁ π₂ s₀).map (fun ω ↦ (G.terminationTime ω).toNat)) {n} =
      (G.playMeasure hwf hfin p π₁ π₂ s₀) {ω | G.terminationTime ω = (n : ℕ∞)} := by
  let μ := G.playMeasure hwf hfin p π₁ π₂ s₀
  rw [Measure.map_apply G.measurable_terminationTime_toNat (measurableSet_singleton n)]
  have hae : ∀ᵐ ω ∂μ, G.terminationTime ω ≠ ⊤ := by
    rw [ae_iff]
    have heq : {ω : ℕ → G.PlayState s₀ | ¬ G.terminationTime ω ≠ ⊤} =
        (G.terminatesEvent s₀)ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, mem_terminatesEvent_iff_terminationTime_ne_top]
    rw [heq, measure_compl (G.measurableSet_terminatesEvent s₀) (measure_ne_top _ _),
      measure_univ, G.playMeasure_terminatesEvent hwf hfin hp0 hp1 π₁ π₂ s₀, tsub_self]
  refine measure_congr ?_
  filter_upwards [hae] with ω hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  simp [← hm]

private lemma integrable_and_integral_comp_terminationTime_toNat {V : Type*} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V)
    (f : ℕ → ℝ)
    (hsum : Summable fun n : ℕ ↦
      ((G.playMeasure hwf hfin p π₁ π₂ s₀) {ω | G.terminationTime ω = (n : ℕ∞)}).toReal *
        ‖f n‖) :
    Integrable (fun ω ↦ f (G.terminationTime ω).toNat)
        (G.playMeasure hwf hfin p π₁ π₂ s₀) ∧
      ∫ ω, f (G.terminationTime ω).toNat ∂(G.playMeasure hwf hfin p π₁ π₂ s₀) =
        ∑' n : ℕ,
          ((G.playMeasure hwf hfin p π₁ π₂ s₀) {ω | G.terminationTime ω = (n : ℕ∞)}).toReal *
            f n := by
  let μ := G.playMeasure hwf hfin p π₁ π₂ s₀
  let ν : Measure ℕ := μ.map (fun ω ↦ (G.terminationTime ω).toNat)
  have hν_sing : ∀ n : ℕ, ν {n} = μ {ω | G.terminationTime ω = (n : ℕ∞)} :=
    map_toNat_terminationTime_singleton hwf hfin hp0 hp1 π₁ π₂ s₀
  have hint_ν : Integrable f ν := by
    rw [← Measure.sum_smul_dirac ν]
    refine integrable_sum_dirac (fun n ↦ measure_ne_top ν {n}) ?_
    simpa [hν_sing] using hsum
  have hint : Integrable (fun ω ↦ f (G.terminationTime ω).toNat) μ :=
    (integrable_map_measure hint_ν.aestronglyMeasurable
      G.measurable_terminationTime_toNat.aemeasurable).mp hint_ν
  refine ⟨hint, ?_⟩
  rw [← integral_map G.measurable_terminationTime_toNat.aemeasurable hint_ν.aestronglyMeasurable,
    integral_countable hint_ν]
  refine tsum_congr fun n ↦ ?_
  rw [measureReal_def, hν_sing n, smul_eq_mul]

end DiscreteExpectation

section DurationDistribution
variable {V : Type*}

private lemma ae_terminationTime_eq_zero_of_isSink {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : G.IsSink s₀) :
    ∀ᵐ ω ∂(G.playMeasure hwf hfin p π₁ π₂ s₀), G.terminationTime ω = (0 : ℕ∞) := by
  rw [ae_iff]
  have hmeas0 : MeasurableSet {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (0 : ℕ∞)} := by
    simpa using G.measurableSet_terminationTime_eq_nat (s₀ := s₀) 0
  change (G.playMeasure hwf hfin p π₁ π₂ s₀)
    ({ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (0 : ℕ∞)})ᶜ = 0
  rw [measure_compl hmeas0 (measure_ne_top _ _), measure_univ,
    playMeasure_terminationTime_eq_zero_of_isSink hwf hfin p π₁ π₂ hs, tsub_self]

/-- At a sink `s₀`, `{terminationTime = n}` has measure `1` at `n = 0` and `0` for all `n ≥ 1`. -/
theorem playMeasure_terminationTime_eq_nat_of_isSink {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : G.IsSink s₀) (n : ℕ) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀) {ω | G.terminationTime ω = (n : ℕ∞)} =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [playMeasure_terminationTime_eq_zero_of_isSink hwf hfin p π₁ π₂ hs]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hdisj : Disjoint {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = ((k + 1 : ℕ) : ℕ∞)}
        {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (0 : ℕ∞)} :=
      Set.disjoint_left.mpr fun ω hk h0 ↦
        Nat.succ_ne_zero k (ENat.natCast_inj.mp (hk.symm.trans h0))
    have hmeas0 : MeasurableSet {ω : ℕ → G.PlayState s₀ | G.terminationTime ω = (0 : ℕ∞)} := by
      simpa using G.measurableSet_terminationTime_eq_nat (s₀ := s₀) 0
    refine le_antisymm ((measure_mono hdisj.subset_compl_right).trans_eq ?_) zero_le
    rw [measure_compl hmeas0 (measure_ne_top _ _), measure_univ,
      playMeasure_terminationTime_eq_zero_of_isSink hwf hfin p π₁ π₂ hs, tsub_self]

/-- At a sink `s₀`, `(terminationTime ω).toNat` has expectation `0`. -/
theorem integral_terminationTime_real_of_isSink {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : G.IsSink s₀) :
    ∫ ω, ((G.terminationTime ω).toNat : ℝ) ∂(G.playMeasure hwf hfin p π₁ π₂ s₀) = 0 := by
  have hae : (fun ω : ℕ → G.PlayState s₀ ↦ ((G.terminationTime ω).toNat : ℝ)) =ᵐ[
      G.playMeasure hwf hfin p π₁ π₂ s₀] 0 := by
    filter_upwards [ae_terminationTime_eq_zero_of_isSink hwf hfin p π₁ π₂ hs] with ω hω
    simp [hω]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

/-- At a sink `s₀`, `(terminationTime ω).toNat` has variance `0`. -/
theorem variance_terminationTime_real_of_isSink {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (p : ℝ)
    (π₁ π₂ : G.FailedMoveStrategy) {s₀ : V} (hs : G.IsSink s₀) :
    ProbabilityTheory.variance (fun ω ↦ ((G.terminationTime ω).toNat : ℝ))
      (G.playMeasure hwf hfin p π₁ π₂ s₀) = 0 := by
  have hae : (fun ω : ℕ → G.PlayState s₀ ↦ ((G.terminationTime ω).toNat : ℝ)) =ᵐ[
      G.playMeasure hwf hfin p π₁ π₂ s₀] 0 := by
    filter_upwards [ae_terminationTime_eq_zero_of_isSink hwf hfin p π₁ π₂ hs] with ω hω
    simp [hω]
  rw [ProbabilityTheory.variance_congr hae, ProbabilityTheory.variance_zero]

/-- **Negative-binomial duration distribution under remoteness-optimal stationary play**: for
`0 ≤ p ≤ 1`, any two remoteness-optimal deterministic stationary strategies `stationary c₁`,
`stationary c₂`, and any nonterminal position `s₀` with `r = G.remoteness hwf hfin s₀ > 0`, the
number of attempted moves `T = G.terminationTime` satisfies `μ {T = n} = 0` for `n < r` and
`μ {T = n} = ENNReal.ofReal (Nat.choose (n - 1) (r - 1) * p^r * (1 - p)^(n - r))` for `n ≥ r`. -/
theorem playMeasure_terminationTime_eq_nat {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1)
    {s₀ : V} (hr : 0 < G.remoteness hwf hfin s₀) (n : ℕ) :
    (G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
        {ω | G.terminationTime ω = (n : ℕ∞)} =
      if n < G.remoteness hwf hfin s₀ then 0
      else ENNReal.ofReal
        ((Nat.choose (n - 1) (G.remoteness hwf hfin s₀ - 1) : ℝ) *
          p ^ (G.remoteness hwf hfin s₀) * (1 - p) ^ (n - G.remoteness hwf hfin s₀)) := by
  classical
  suffices hall : ∀ (m : ℕ) (d₁ d₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}),
      (∀ s hs, G.IsRemotenessOptimal hwf hfin s (d₁ s hs).1) →
      (∀ s hs, G.IsRemotenessOptimal hwf hfin s (d₂ s hs).1) →
      ∀ s : V, 0 < G.remoteness hwf hfin s →
      (G.playMeasure hwf hfin p (.stationary d₁) (.stationary d₂) s)
          {ω | G.terminationTime ω = (m : ℕ∞)} =
        if m < G.remoteness hwf hfin s then 0
        else ENNReal.ofReal
          ((Nat.choose (m - 1) (G.remoteness hwf hfin s - 1) : ℝ) *
             p ^ (G.remoteness hwf hfin s) * (1 - p) ^ (m - G.remoteness hwf hfin s)) from
    hall n c₁ c₂ hc₁ hc₂ s₀ hr
  intro m
  induction m with
  | zero =>
    intro d₁ d₂ _ _ s hrs
    have hs : ¬ G.IsSink s := fun h ↦ hrs.ne' (remoteness_eq_zero_of_isSink h)
    rw [ite_eq_left hrs]
    simpa using playMeasure_terminationTime_eq_zero_of_not_isSink hwf hfin p _ _ hs
  | succ m ih =>
    intro d₁ d₂ hd₁ hd₂ s hrs
    have hs : ¬ G.IsSink s := fun h ↦ hrs.ne' (remoteness_eq_zero_of_isSink h)
    have : Finite {t : V // G.Adj s t} := (hfin s).to_subtype
    have : Fintype {t : V // G.Adj s t} := Fintype.ofFinite _
    rw [playMeasure_terminationTime_succ_eq_tsum hwf hfin hp0 hp1 (.stationary d₁) (.stationary d₂)
      hs m, tsum_fintype, Finset.sum_eq_single (d₁ s hs)]
    · simp only [FailedMoveStrategy.stationary_chooseOption, PMF.pure_apply_self, one_mul,
        FailedMoveStrategy.prependHistory_stationary]
      let tStar := d₁ s hs
      have hopt : G.remoteness hwf hfin tStar.1 + 1 = G.remoteness hwf hfin s := (hd₁ s hs).2
      set r' := G.remoteness hwf hfin tStar.1 with hr'_def
      have hrs_eq : G.remoteness hwf hfin s = r' + 1 := hopt.symm
      rw [ih d₂ d₁ hd₂ hd₁ s hrs, hrs_eq, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos r' with hr0 | hrpos
      · have hsink_t : G.IsSink tStar.1 :=
          (remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).mp (hr'_def.symm.trans hr0)
        rw [playMeasure_terminationTime_eq_nat_of_isSink hwf hfin p _ _ hsink_t m]
        simp only [hr0, zero_add, Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le m)), ↓reduceIte,
          Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one, Nat.add_sub_cancel]
        cases m with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Nat.lt_add_one_iff,
            Nat.not_le.mpr (Nat.succ_pos k), Nat.add_sub_cancel]
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]
          congr 1; rw [pow_succ']; ring
      · rw [ih d₂ d₁ hd₂ hd₁ tStar.1 hrpos, ← hr'_def]
        by_cases hm : m + 1 < r' + 1
        · have hm1 : m < r' := Nat.lt_of_succ_lt_succ hm
          have hm2 : m < r' + 1 := Nat.lt_succ_of_lt hm1
          rw [ite_eq_left hm, ite_eq_left hm1, ite_eq_left hm2, mul_zero, mul_zero, add_zero]
        · have hle : r' ≤ m := Nat.le_of_not_lt fun h ↦ hm (Nat.succ_lt_succ h)
          rw [ite_eq_right hm, ite_eq_right (Nat.not_lt.mpr hle)]
          rcases eq_or_lt_of_le hle with hmeq | hlt
          · subst hmeq
            rw [ite_eq_left (Nat.lt_succ_self r'), mul_zero, add_zero, tsub_self, pow_zero,
              mul_one, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul, tsub_self,
              pow_zero, mul_one, ← ENNReal.ofReal_mul hp0, pow_succ', Nat.choose_self,
              Nat.cast_one, one_mul]
          · rw [ite_eq_right (Nat.not_lt.mpr hlt), ← ENNReal.ofReal_mul hp0,
              ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            obtain ⟨j, hj⟩ : ∃ j : ℕ, r' = j + 1 := ⟨r' - 1, (Nat.sub_add_cancel hrpos).symm⟩
            obtain ⟨d, hd⟩ : ∃ d : ℕ, m = j + 2 + d := ⟨m - (j + 2), by omega⟩
            rw [hj, hd]
            have hchoose : Nat.choose (j + 2 + d) (j + 1) =
                Nat.choose (j + 1 + d) j + Nat.choose (j + 1 + d) (j + 1) := by
              simpa [add_assoc, add_comm, add_left_comm] using
                Nat.choose_succ_succ (j + 1 + d) j
            have hsub1 : j + 2 + d - 1 = j + 1 + d := by omega
            have hsub2 : j + 2 + d - (j + 1) = d + 1 := by omega
            have hsub3 : j + 2 + d + 1 - (j + 1 + 1) = d + 1 := by omega
            have hsub4 : j + 2 + d - (j + 1 + 1) = d := by omega
            have hsub5 : j + 2 + d + 1 - 1 = j + 2 + d := by omega
            rw [Nat.add_sub_cancel, hsub1, hsub2, hsub3, hsub4, hsub5, hchoose]
            push_cast
            rw [pow_succ p (j + 1), pow_succ (1 - p) d]
            ring
    · intro t _ hne; simp [PMF.pure_apply, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Under remoteness-optimal stationary play, `μ {T = n} = 0` for all `n < R(s₀)`. -/
theorem playMeasure_terminationTime_eq_nat_of_lt {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1)
    {s₀ : V} {n : ℕ} (hn : n < G.remoteness hwf hfin s₀) :
    (G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
        {ω | G.terminationTime ω = (n : ℕ∞)} = 0 := by
  rw [playMeasure_terminationTime_eq_nat hwf hfin hp0 hp1 hc₁ hc₂
    ((Nat.zero_le n).trans_lt hn) n, ite_eq_left hn]

/-- Under remoteness-optimal stationary play at a nonterminal position `s₀` (`0 < R(s₀)`),
`μ {T = n} = ENNReal.ofReal (Nat.choose (n - 1) (R(s₀) - 1) * p^(R(s₀)) * (1 - p)^(n - R(s₀)))`
for all `n ≥ R(s₀)`. -/
theorem playMeasure_terminationTime_eq_nat_of_le {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1)
    {s₀ : V} (hr : 0 < G.remoteness hwf hfin s₀) {n : ℕ}
    (hn : G.remoteness hwf hfin s₀ ≤ n) :
    (G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
        {ω | G.terminationTime ω = (n : ℕ∞)} =
      ENNReal.ofReal
        ((Nat.choose (n - 1) (G.remoteness hwf hfin s₀ - 1) : ℝ) *
          p ^ (G.remoteness hwf hfin s₀) * (1 - p) ^ (n - G.remoteness hwf hfin s₀)) := by
  rw [playMeasure_terminationTime_eq_nat hwf hfin hp0 hp1 hc₁ hc₂ hr n,
    ite_eq_right (Nat.not_lt.mpr hn)]

private lemma toReal_playMeasure_terminationTime_eq_nat {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1)
    {s₀ : V} (hr : 0 < G.remoteness hwf hfin s₀) (n : ℕ) :
    ((G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
        {ω | G.terminationTime ω = (n : ℕ∞)}).toReal =
      if n < G.remoteness hwf hfin s₀ then 0
      else (Nat.choose (n - 1) (G.remoteness hwf hfin s₀ - 1) : ℝ) *
        p ^ (G.remoteness hwf hfin s₀) * (1 - p) ^ (n - G.remoteness hwf hfin s₀) := by
  rw [playMeasure_terminationTime_eq_nat hwf hfin hp0 hp1 hc₁ hc₂ hr n]
  by_cases hn : n < G.remoteness hwf hfin s₀
  · rw [ite_eq_left hn, ite_eq_left hn, ENNReal.toReal_zero]
  · rw [ite_eq_right hn, ite_eq_right hn]
    exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (sub_nonneg.mpr hp1) _))

private lemma hasSum_playMeasure_terminationTime_mul {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1)
    {s₀ : V} (hr : 0 < G.remoteness hwf hfin s₀) {g : ℕ → ℝ} {S : ℝ}
    (hS : HasSum (fun k : ℕ ↦
      (Nat.choose (G.remoteness hwf hfin s₀ - 1 + k) (G.remoteness hwf hfin s₀ - 1) : ℝ) *
        p ^ (G.remoteness hwf hfin s₀) * (1 - p) ^ k * g (G.remoteness hwf hfin s₀ + k)) S) :
    HasSum (fun n : ℕ ↦
      ((G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
        {ω | G.terminationTime ω = (n : ℕ∞)}).toReal * g n) S := by
  set r := G.remoteness hwf hfin s₀
  rw [← hasSum_nat_add_iff' r]
  have hzero : ∑ i ∈ Finset.range r,
      ((G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
        {ω | G.terminationTime ω = (i : ℕ∞)}).toReal * g i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [toReal_playMeasure_terminationTime_eq_nat hwf hfin hp0 hp1 hc₁ hc₂ hr i,
        ite_eq_left (Finset.mem_range.mp hi), zero_mul]
  rw [hzero, sub_zero]
  refine hS.congr_fun fun k ↦ ?_
  rw [add_comm k r,
    toReal_playMeasure_terminationTime_eq_nat hwf hfin hp0 hp1 hc₁ hc₂ hr (r + k),
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right r k)),
    show r + k - 1 = r - 1 + k by omega, Nat.add_sub_cancel_left]

/-- Under remoteness-optimal stationary play for `0 < p < 1`, `(terminationTime ω).toNat` is
integrable. -/
theorem integrable_terminationTime_real {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1) (s₀ : V) :
    Integrable (fun ω ↦ ((G.terminationTime ω).toNat : ℝ))
      (G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀) := by
  by_cases hs : G.IsSink s₀
  · have hae : (fun ω : ℕ → G.PlayState s₀ ↦ ((G.terminationTime ω).toNat : ℝ)) =ᵐ[
        G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀] 0 := by
      filter_upwards [ae_terminationTime_eq_zero_of_isSink hwf hfin p _ _ hs] with ω hω
      simp [hω]
    exact (integrable_zero _ _ _).congr hae.symm
  · have hr : 0 < G.remoteness hwf hfin s₀ := Nat.pos_of_ne_zero fun h ↦
      hs ((remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).mp h)
    have hs1 := hasSum_playMeasure_terminationTime_mul hwf hfin hp0.le hp1.le hc₁ hc₂ hr
      (hasSum_negBinom_first_moment hr hp0 hp1)
    have hsum : Summable fun n : ℕ ↦
        ((G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
          {ω | G.terminationTime ω = (n : ℕ∞)}).toReal * ‖(n : ℝ)‖ :=
      hs1.summable.congr fun n ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (integrable_and_integral_comp_terminationTime_toNat hwf hfin hp0 hp1.le _ _ s₀
      (fun n : ℕ ↦ (n : ℝ)) hsum).1

/-- **Expected duration under remoteness-optimal stationary play**: for `0 < p < 1`,
`E[T] = R(s₀) / p` at every position `s₀` (including `0 / p = 0` at sinks). -/
theorem integral_terminationTime_real {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1) (s₀ : V) :
    ∫ ω, ((G.terminationTime ω).toNat : ℝ)
        ∂(G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀) =
      (G.remoteness hwf hfin s₀ : ℝ) / p := by
  by_cases hs : G.IsSink s₀
  · rw [integral_terminationTime_real_of_isSink hwf hfin p _ _ hs,
      remoteness_eq_zero_of_isSink hs, Nat.cast_zero, zero_div]
  · have hr : 0 < G.remoteness hwf hfin s₀ := Nat.pos_of_ne_zero fun h ↦
      hs ((remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).mp h)
    have hs1 := hasSum_playMeasure_terminationTime_mul hwf hfin hp0.le hp1.le hc₁ hc₂ hr
      (hasSum_negBinom_first_moment hr hp0 hp1)
    have hsum_norm : Summable fun n : ℕ ↦
        ((G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
          {ω | G.terminationTime ω = (n : ℕ∞)}).toReal * ‖(n : ℝ)‖ :=
      hs1.summable.congr fun n ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [(integrable_and_integral_comp_terminationTime_toNat hwf hfin hp0 hp1.le _ _ s₀
      (fun n : ℕ ↦ (n : ℝ)) hsum_norm).2, hs1.tsum_eq]

/-- Under remoteness-optimal stationary play for `0 < p < 1`, `(terminationTime ω).toNat` belongs
to `L^2` (`MemLp ... 2`). -/
theorem memLp_two_terminationTime_real {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1) (s₀ : V) :
    MemLp (fun ω ↦ ((G.terminationTime ω).toNat : ℝ)) 2
      (G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀) := by
  let μ := G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀
  have hmeas : AEStronglyMeasurable (fun ω ↦ ((G.terminationTime ω).toNat : ℝ)) μ :=
    G.measurable_terminationTimeReal.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  by_cases hs : G.IsSink s₀
  · have hae : (fun ω : ℕ → G.PlayState s₀ ↦ ((G.terminationTime ω).toNat : ℝ) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [ae_terminationTime_eq_zero_of_isSink hwf hfin p _ _ hs] with ω hω
      simp [hω]
    exact (integrable_zero _ _ _).congr hae.symm
  · have hr : 0 < G.remoteness hwf hfin s₀ := Nat.pos_of_ne_zero fun h ↦
      hs ((remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).mp h)
    have hs2 := hasSum_playMeasure_terminationTime_mul hwf hfin hp0.le hp1.le hc₁ hc₂ hr
      (g := fun n : ℕ ↦ (n : ℝ) ^ 2) (hasSum_negBinom_second_moment hr hp0 hp1)
    have hsum_norm : Summable fun n : ℕ ↦
        (μ {ω | G.terminationTime ω = (n : ℕ∞)}).toReal * ‖(n : ℝ) ^ 2‖ :=
      hs2.summable.congr fun n ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (integrable_and_integral_comp_terminationTime_toNat hwf hfin hp0 hp1.le _ _ s₀
      (fun n : ℕ ↦ (n : ℝ) ^ 2) hsum_norm).1

/-- **Variance of duration under remoteness-optimal stationary play**: for `0 < p < 1`,
`Var(T) = R(s₀) * (1 - p) / p^2` at every position `s₀`. -/
theorem variance_terminationTime_real {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1) (s₀ : V) :
    ProbabilityTheory.variance (fun ω ↦ ((G.terminationTime ω).toNat : ℝ))
        (G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀) =
      (G.remoteness hwf hfin s₀ : ℝ) * (1 - p) / p ^ 2 := by
  by_cases hs : G.IsSink s₀
  · rw [variance_terminationTime_real_of_isSink hwf hfin p _ _ hs,
      remoteness_eq_zero_of_isSink hs, Nat.cast_zero, zero_mul, zero_div]
  · have hr : 0 < G.remoteness hwf hfin s₀ := Nat.pos_of_ne_zero fun h ↦
      hs ((remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).mp h)
    have hL2 := memLp_two_terminationTime_real hwf hfin hp0 hp1 hc₁ hc₂ s₀
    rw [ProbabilityTheory.variance_eq_sub hL2,
      integral_terminationTime_real hwf hfin hp0 hp1 hc₁ hc₂ s₀]
    have hs2 := hasSum_playMeasure_terminationTime_mul hwf hfin hp0.le hp1.le hc₁ hc₂ hr
      (g := fun n : ℕ ↦ (n : ℝ) ^ 2) (hasSum_negBinom_second_moment hr hp0 hp1)
    have hsum_norm : Summable fun n : ℕ ↦
        ((G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
          {ω | G.terminationTime ω = (n : ℕ∞)}).toReal * ‖(n : ℝ) ^ 2‖ :=
      hs2.summable.congr fun n ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hint_sq : ∫ ω, ((G.terminationTime ω).toNat : ℝ) ^ 2
        ∂(G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀) =
        ((G.remoteness hwf hfin s₀ : ℝ) * (1 - p) +
          (G.remoteness hwf hfin s₀ : ℝ) ^ 2) / p ^ 2 := by
      rw [(integrable_and_integral_comp_terminationTime_toNat hwf hfin hp0 hp1.le _ _ s₀
        (fun n : ℕ ↦ (n : ℝ) ^ 2) hsum_norm).2, hs2.tsum_eq]
    have hpow2 : (G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)[
        (fun ω ↦ ((G.terminationTime ω).toNat : ℝ)) ^ 2] =
        ∫ ω, ((G.terminationTime ω).toNat : ℝ) ^ 2
          ∂(G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀) := rfl
    rw [hpow2, hint_sq]
    have hp_ne : p ≠ 0 := hp0.ne'
    field_simp [hp_ne]; ring

/-- **Parity expectation identity**: under remoteness-optimal stationary play for `0 < p < 1`,
`E[(-1)^T] = (-(p / (2 - p)))^(R(s₀))` at every position `s₀`. -/
theorem integral_neg_one_pow_terminationTime {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c₁ c₂ : (s : V) → ¬ G.IsSink s → {t : V // G.Adj s t}}
    (hc₁ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₁ s hs).1)
    (hc₂ : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c₂ s hs).1) (s₀ : V) :
    ∫ ω, (-1 : ℝ) ^ (G.terminationTime ω).toNat
        ∂(G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀) =
      (-(p / (2 - p))) ^ (G.remoteness hwf hfin s₀) := by
  by_cases hs : G.IsSink s₀
  · have hae : (fun ω : ℕ → G.PlayState s₀ ↦ (-1 : ℝ) ^ (G.terminationTime ω).toNat) =ᵐ[
        G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [ae_terminationTime_eq_zero_of_isSink hwf hfin p _ _ hs] with ω hω
      simp [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul,
      remoteness_eq_zero_of_isSink hs, pow_zero]
  · have hr : 0 < G.remoteness hwf hfin s₀ := Nat.pos_of_ne_zero fun h ↦
      hs ((remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).mp h)
    have hsp := hasSum_playMeasure_terminationTime_mul hwf hfin hp0.le hp1.le hc₁ hc₂ hr
      (g := fun n : ℕ ↦ (-1 : ℝ) ^ n) (hasSum_negBinom_parity hr hp0 hp1)
    have hsum_norm : Summable fun n : ℕ ↦
        ((G.playMeasure hwf hfin p (.stationary c₁) (.stationary c₂) s₀)
          {ω | G.terminationTime ω = (n : ℕ∞)}).toReal * ‖(-1 : ℝ) ^ n‖ := by
      have hon := hasSum_playMeasure_terminationTime_mul hwf hfin hp0.le hp1.le hc₁ hc₂ hr
        (g := fun _ ↦ 1) (S := 1) (by
          have hnorm : ‖1 - p‖ < 1 := by
            rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hp1)]; linarith
          convert (hasSum_negBinom_series hr hnorm).mul_left (p ^ G.remoteness hwf hfin s₀) using 1
          · funext k; ring
          · have hp_ne : p ≠ 0 := hp0.ne'
            rw [show 1 - (1 - p) = p by ring, mul_one_div_cancel (pow_ne_zero _ hp_ne)])
      exact hon.summable.congr fun n ↦ by simp
    rw [(integrable_and_integral_comp_terminationTime_toNat hwf hfin hp0 hp1.le _ _ s₀
      (fun n : ℕ ↦ (-1 : ℝ) ^ n) hsum_norm).2, hsp.tsum_eq]

/-- **Winning probability via parity expectation**: for any probability parameter `0 < p ≤ 1` and
any strategy pair `(π₁, π₂)`, Player 1 wins if and only if `T` is odd (almost surely), so
`P(P1 wins) = (1 - E[(-1)^T]) / 2`. -/
theorem playMeasure_real_player1WinsEvent_eq_sub_integral_neg_one_pow {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (π₁ π₂ : G.FailedMoveStrategy) (s₀ : V) :
    (G.playMeasure hwf hfin p π₁ π₂ s₀).real (G.player1WinsEvent s₀) =
      (1 - ∫ ω, (-1 : ℝ) ^ (G.terminationTime ω).toNat
        ∂(G.playMeasure hwf hfin p π₁ π₂ s₀)) / 2 := by
  let μ := G.playMeasure hwf hfin p π₁ π₂ s₀
  have hae_term : ∀ᵐ ω ∂μ, ω ∈ G.terminatesEvent s₀ := by
    rw [ae_iff]
    change μ (G.terminatesEvent s₀)ᶜ = 0
    rw [measure_compl (G.measurableSet_terminatesEvent s₀) (measure_ne_top _ _),
      measure_univ, G.playMeasure_terminatesEvent hwf hfin hp0 hp1 π₁ π₂ s₀, tsub_self]
  have hae_eq : (fun ω ↦ (1 - (-1 : ℝ) ^ (G.terminationTime ω).toNat) / 2) =ᵐ[μ]
      (G.player1WinsEvent s₀).indicator 1 := by
    filter_upwards [hae_term] with ω hterm
    rw [← G.player1WinsEvent_union_player2WinsEvent s₀] at hterm
    rcases hterm with h1 | h2
    · obtain ⟨m, hodd, hm⟩ := mem_player1WinsEvent_iff.mp h1
      rw [Set.indicator_of_mem h1, Pi.one_apply, hm, ENat.toNat_natCast, hodd.neg_one_pow]
      norm_num
    · have hn1 : ω ∉ G.player1WinsEvent s₀ :=
        Set.disjoint_right.mp (G.disjoint_player1WinsEvent_player2WinsEvent s₀) h2
      obtain ⟨m, hev, hm⟩ := mem_player2WinsEvent_iff.mp h2
      rw [Set.indicator_of_notMem hn1, hm, ENat.toNat_natCast, hev.neg_one_pow]
      norm_num
  have hint_pow : Integrable (fun ω ↦ (-1 : ℝ) ^ (G.terminationTime ω).toNat) μ :=
    Integrable.of_bound
      (((measurable_of_countable (fun n : ℕ ↦ (-1 : ℝ) ^ n)).comp
        G.measurable_terminationTime_toNat).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hint_ind := integral_congr_ae hae_eq
  rw [integral_indicator_one (G.measurableSet_player1WinsEvent s₀)] at hint_ind
  rw [← hint_ind, integral_div, integral_sub (integrable_const 1) hint_pow,
    integral_const, probReal_univ, one_smul]

/-- **Small-`p` limit of the Bellman value**: for every non-sink position `s₀`, `w_p(s₀) → 1 / 2`
as `p ↓ 0`. -/
theorem tendsto_failedMoveValue_nhdsWithin_zero {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) {s₀ : V}
    (hs₀ : ¬ G.IsSink s₀) :
    Tendsto (fun p : ℝ ↦ G.failedMoveValue hwf hfin p s₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  have hr : G.remoteness hwf hfin s₀ ≠ 0 :=
    fun h ↦ hs₀ ((remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).mp h)
  have hcont : ContinuousAt (fun p : ℝ ↦
      (1 - (-(p / (2 - p))) ^ (G.remoteness hwf hfin s₀)) / 2) 0 := by
    fun_prop (disch := norm_num)
  have htend : Tendsto (fun p : ℝ ↦
      (1 - (-(p / (2 - p))) ^ (G.remoteness hwf hfin s₀)) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [show (1 - (-((0 : ℝ) / (2 - 0))) ^ (G.remoteness hwf hfin s₀)) / 2 = 1 / 2 by
      rw [zero_div, neg_zero, zero_pow hr, sub_zero]] at h0
  refine htend.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, Set.mem_Iio.mpr zero_lt_one,
      fun p hp ↦ ⟨hp.2, hp.1⟩⟩
  filter_upwards [hmem] with p hp
  exact (G.failedMoveValue_eq_remoteness hwf hfin hp.1 hp.2.le s₀).symm

end DurationDistribution

section Witnesses

/-- Nontrivial witness on `Fin 3` (`2 → 1 → 0` and `2 → 0`) at `p = 1 / 2`: under
`optimalFailedMoveStrategy`, the duration from position `2` (`R(2) = 1`, `height(2) = 2`) has
expected value `2` and variance `2`, whereas from terminal position `0` it has expected value `0`.
-/
theorem exists_fin_three_duration_witness :
    ∃ (G : Digraph (Fin 3)) (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
      (c : (s : Fin 3) → ¬ G.IsSink s → {t : Fin 3 // G.Adj s t}),
      (∀ s hs, G.IsRemotenessOptimal hwf hfin s (c s hs).1) ∧
      ∫ ω, ((G.terminationTime ω).toNat : ℝ)
        ∂(G.playMeasure hwf hfin (1 / 2) (.stationary c) (.stationary c) 2) = 2 ∧
      ProbabilityTheory.variance (fun ω ↦ ((G.terminationTime ω).toNat : ℝ))
        (G.playMeasure hwf hfin (1 / 2) (.stationary c) (.stationary c) 2) = 2 ∧
      ∫ ω, ((G.terminationTime ω).toNat : ℝ)
        ∂(G.playMeasure hwf hfin (1 / 2) (.stationary c) (.stationary c) 0) = 0 := by
  obtain ⟨G, hwf, hfin, -, -, -, hr0, -, hr2, -, -, -⟩ :=
    exists_fin_three_remoteness_lt_height_and_optimal_witness
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  let c := G.optimalFailedMoveChoice hwf hfin (1 / 2)
  have hc : ∀ s hs, G.IsRemotenessOptimal hwf hfin s (c s hs).1 := fun s hs ↦
    (G.isValueOptimal_iff_isRemotenessOptimal hwf hfin hp0 hp1 (c s hs).2).mp
      (G.optimalFailedMoveChoice_spec hwf hfin (1 / 2) hs)
  refine ⟨G, hwf, hfin, c, hc, ?_, ?_, ?_⟩
  · rw [integral_terminationTime_real hwf hfin hp0 hp1 hc hc 2, hr2]; norm_num
  · rw [variance_terminationTime_real hwf hfin hp0 hp1 hc hc 2, hr2]; norm_num
  · rw [integral_terminationTime_real hwf hfin hp0 hp1 hc hc 0, hr0]; norm_num

end Witnesses

end Digraph

end
