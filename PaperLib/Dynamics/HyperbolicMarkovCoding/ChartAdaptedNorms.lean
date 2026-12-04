module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowAdaptedMetric
public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBoxCharts

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Chart Adapted Seminorms and Transverse Transition Maps

This module lifts the continuous Lyapunov adapted norms (`adaptedNormS`, `adaptedNormU`,
`adaptedNormH`) into local flow-box charts and establishes the core contraction tools needed for
bi-infinite hyperbolic flow shadowing:

1. **Abstract contraction lemmas** on bi-infinite sequences (`two_sided_exp_sep`,
   `forward_exp_decay`, `backward_exp_decay`, and coordinatewise Banach iteration on `ℤ → E`).
2. **Chart adapted seminorms** (`chartAdapS`, `chartAdapU`, `chartAdapH`) with exact projection
   splitting, uniform Euclidean norm equivalence on transverse subspaces, uniform continuity in the
   base point, and strict derivative contraction under `chartFlowDeriv`.
3. **Transverse Poincaré transition maps** (`transStep`, `transTimeShift`), exact orbit/inverse
   identities, and compact flow-thickening helpers.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Abstract Contraction Lemmas on Bi-Infinite Sequences -/

section AbstractContraction

/-- Two-sided window exponential separation for coupled real sequences `(s, u : ℤ → ℝ)`. -/
public lemma two_sided_exp_sep {θ M : ℝ} (hθ0 : 0 ≤ θ) {N : ℕ}
    {s u : ℤ → ℝ}
    (hstep : ∀ k : ℤ, -(N : ℤ) ≤ k → k < (N : ℤ) →
      s (k + 1) ≤ θ * max (s k) (u k) ∧ u k ≤ θ * max (s (k + 1)) (u (k + 1)))
    (hbd : ∀ k : ℤ, |k| ≤ (N : ℤ) → max (s k) (u k) ≤ M) :
    max (s 0) (u 0) ≤ θ ^ N * M := by
  have hind : ∀ m : ℕ, m ≤ N → ∀ k : ℤ, |k| ≤ (N - m : ℤ) →
      max (s k) (u k) ≤ θ ^ m * M := by
    intro m
    induction m with
    | zero =>
      intro _ k hk
      simpa using hbd k (by simpa using hk)
    | succ m ih =>
      intro hm k hk
      have hkm1 : |k - 1| ≤ (N - m : ℤ) := by
        rw [abs_le] at hk ⊢; constructor <;> omega
      have hkp1 : |k + 1| ≤ (N - m : ℤ) := by
        rw [abs_le] at hk ⊢; constructor <;> omega
      have hlo : -(N : ℤ) ≤ k - 1 ∧ k - 1 < (N : ℤ) := by
        rw [abs_le] at hk; constructor <;> omega
      have hhi : -(N : ℤ) ≤ k ∧ k < (N : ℤ) := by
        rw [abs_le] at hk; constructor <;> omega
      have hs : s k ≤ θ ^ (m + 1) * M := by
        have h1 := (hstep (k - 1) hlo.1 hlo.2).1
        rw [sub_add_cancel] at h1
        have h2 := ih (Nat.le_of_succ_le hm) (k - 1) hkm1
        calc s k ≤ θ * max (s (k - 1)) (u (k - 1)) := h1
          _ ≤ θ * (θ ^ m * M) := mul_le_mul_of_nonneg_left h2 hθ0
          _ = θ ^ (m + 1) * M := by rw [pow_succ']; ring
      have hu : u k ≤ θ ^ (m + 1) * M := by
        have h1 := (hstep k hhi.1 hhi.2).2
        have h2 := ih (Nat.le_of_succ_le hm) (k + 1) hkp1
        calc u k ≤ θ * max (s (k + 1)) (u (k + 1)) := h1
          _ ≤ θ * (θ ^ m * M) := mul_le_mul_of_nonneg_left h2 hθ0
          _ = θ ^ (m + 1) * M := by rw [pow_succ']; ring
      exact max_le hs hu
  exact hind N le_rfl 0 (by simp)

/-- Forward exponential decay: if coupled nonnegative sequences `(s, u : ℕ → ℝ)` remain bounded by
`M` and satisfy `s (k + 1) ≤ θ * max (s k) (u k)` and `u k ≤ θ * max (s (k + 1)) (u (k + 1))`
with `0 ≤ θ < 1`, then `u k ≤ s k` and `max (s k) (u k) ≤ θ ^ k * s 0` for all `k`. -/
public lemma forward_exp_decay {θ M : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {s u : ℕ → ℝ} (hs0 : ∀ k, 0 ≤ s k)
    (hstep : ∀ k : ℕ, s (k + 1) ≤ θ * max (s k) (u k) ∧
      u k ≤ θ * max (s (k + 1)) (u (k + 1)))
    (hbd : ∀ k : ℕ, max (s k) (u k) ≤ M) :
    ∀ k : ℕ, u k ≤ s k ∧ max (s k) (u k) ≤ θ ^ k * s 0 := by
  have hule : ∀ k : ℕ, u k ≤ s k := by
    intro k
    by_contra hlt
    have hsk_lt : s k < u k := lt_of_not_ge hlt
    have huk_pos : 0 < u k := lt_of_le_of_lt (hs0 k) hsk_lt
    have hgrow : ∀ j : ℕ, s (k + j) < u (k + j) ∧ u k ≤ θ ^ j * u (k + j) := by
      intro j
      induction j with
      | zero => simpa using hsk_lt
      | succ j ih =>
        have hmax : max (s (k + j)) (u (k + j)) = u (k + j) := max_eq_right ih.1.le
        have hupos : 0 < u (k + j) := lt_of_le_of_lt (hs0 (k + j)) ih.1
        have h1 := (hstep (k + j)).1
        have h2 := (hstep (k + j)).2
        rw [hmax] at h1
        have hs_lt : s (k + j + 1) < u (k + j) := by nlinarith
        have hnext_lt : s (k + j + 1) < u (k + j + 1) := by
          by_contra hge
          have hle : u (k + j + 1) ≤ s (k + j + 1) := le_of_not_gt hge
          rw [max_eq_left hle] at h2
          nlinarith
        have hmax' : max (s (k + j + 1)) (u (k + j + 1)) = u (k + j + 1) :=
          max_eq_right hnext_lt.le
        rw [hmax'] at h2
        refine ⟨hnext_lt, ?_⟩
        calc u k ≤ θ ^ j * u (k + j) := ih.2
          _ ≤ θ ^ j * (θ * u (k + j + 1)) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg hθ0 j)
          _ = θ ^ (j + 1) * u (k + j + 1) := by rw [pow_succ]; ring
    have hMnn : 0 ≤ M := (hs0 0).trans ((le_max_left _ _).trans (hbd 0))
    have hleM : ∀ j : ℕ, u k ≤ θ ^ j * M := fun j ↦
      (hgrow j).2.trans
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hbd (k + j))) (pow_nonneg hθ0 j))
    have htend : Tendsto (fun j : ℕ ↦ θ ^ j * M) atTop (𝓝 (0 * M)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul tendsto_const_nhds
    rw [zero_mul] at htend
    have hle0 : u k ≤ 0 := ge_of_tendsto' htend hleM
    linarith
  have hsdec : ∀ k : ℕ, s k ≤ θ ^ k * s 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := (hstep k).1
      rw [max_eq_left (hule k)] at h1
      calc s (k + 1) ≤ θ * s k := h1
        _ ≤ θ * (θ ^ k * s 0) := mul_le_mul_of_nonneg_left ih hθ0
        _ = θ ^ (k + 1) * s 0 := by rw [pow_succ']; ring
  intro k
  exact ⟨hule k, by rw [max_eq_left (hule k)]; exact hsdec k⟩

/-- Backward exponential decay on `ℤ` (symmetric to `forward_exp_decay`). -/
public lemma backward_exp_decay {θ M : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {s u : ℤ → ℝ} (hu0 : ∀ k : ℕ, 0 ≤ u (-(k : ℤ)))
    (hstep : ∀ k : ℕ,
      s (-(k : ℤ)) ≤ θ * max (s (-((k + 1 : ℕ) : ℤ))) (u (-((k + 1 : ℕ) : ℤ))) ∧
      u (-((k + 1 : ℕ) : ℤ)) ≤ θ * max (s (-(k : ℤ))) (u (-(k : ℤ))))
    (hbd : ∀ k : ℕ, max (s (-(k : ℤ))) (u (-(k : ℤ))) ≤ M) :
    ∀ k : ℕ, s (-(k : ℤ)) ≤ u (-(k : ℤ)) ∧ max (s (-(k : ℤ))) (u (-(k : ℤ))) ≤ θ ^ k * u 0 := by
  have hfwd := forward_exp_decay hθ0 hθ1
    (s := fun k : ℕ ↦ u (-(k : ℤ))) (u := fun k : ℕ ↦ s (-(k : ℤ)))
    hu0
    (fun k ↦ by
      refine ⟨?_, ?_⟩
      · simpa [max_comm] using (hstep k).2
      · simpa [max_comm] using (hstep k).1)
    (fun k ↦ by simpa [max_comm] using hbd k)
  intro k
  have hk := hfwd k
  simpa [max_comm] using hk

/-- Coordinatewise Banach fixed-point theorem on `ℤ → E` under local neighbor contraction in
variable fiber norms `nrm : ℤ → E → ℝ`. -/
public theorem existsUnique_coord_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {nrm : ℤ → E → ℝ} {S : ℤ → Set E} {cE CE θ ρ : ℝ}
    (hcE : 0 < cE) (hCE : 0 ≤ CE) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hρ : 0 ≤ ρ)
    (hnrm_nn : ∀ n v, 0 ≤ nrm n v)
    (hnrm_neg : ∀ n v, nrm n (-v) = nrm n v)
    (hnrm_add : ∀ n v w, nrm n (v + w) ≤ nrm n v + nrm n w)
    (hnrm_lo : ∀ n, ∀ v ∈ S n, cE * ‖v‖ ≤ nrm n v)
    (hnrm_hi : ∀ n v, nrm n v ≤ CE * ‖v‖)
    (hS0 : ∀ n, (0 : E) ∈ S n)
    (hS_cl : ∀ n, IsClosed (S n))
    (hS_sub : ∀ n, ∀ v ∈ S n, ∀ w ∈ S n, v - w ∈ S n)
    (Φ : (ℤ → E) → (ℤ → E))
    (hΦ_mem : ∀ v : ℤ → E, (∀ n, v n ∈ S n ∧ nrm n (v n) ≤ ρ) →
      ∀ n, Φ v n ∈ S n ∧ nrm n (Φ v n) ≤ ρ)
    (hΦ_contr : ∀ v w : ℤ → E,
      (∀ n, v n ∈ S n ∧ nrm n (v n) ≤ ρ) →
      (∀ n, w n ∈ S n ∧ nrm n (w n) ≤ ρ) →
      ∀ n, nrm n (Φ v n - Φ w n) ≤
        θ * max (nrm (n - 1) (v (n - 1) - w (n - 1))) (nrm (n + 1) (v (n + 1) - w (n + 1)))) :
    ∃! v : ℤ → E, (∀ n, v n ∈ S n ∧ nrm n (v n) ≤ ρ) ∧ Φ v = v := by
  have hnrm_zero : ∀ n, nrm n 0 = 0 := fun n ↦
    le_antisymm (by simpa using hnrm_hi n 0) (hnrm_nn n 0)
  have hnrm_abs : ∀ n v w, |nrm n v - nrm n w| ≤ CE * ‖v - w‖ := fun n v w ↦ by
    have h1 : nrm n v - nrm n w ≤ nrm n (v - w) := by
      have := hnrm_add n (v - w) w
      rw [sub_add_cancel] at this; linarith
    have h2 : nrm n w - nrm n v ≤ nrm n (v - w) := by
      have := hnrm_add n (w - v) v
      rw [sub_add_cancel, ← neg_sub v w, hnrm_neg] at this; linarith
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hnrm_hi n (v - w))
  have hnrm_cont : ∀ n, Continuous (nrm n) := fun n ↦ by
    refine Metric.continuous_iff.mpr fun v ε hε ↦
      ⟨ε / (CE + 1), div_pos hε (by linarith), fun w hw ↦ ?_⟩
    rw [Real.dist_eq]
    calc |nrm n w - nrm n v| ≤ CE * ‖w - v‖ := hnrm_abs n w v
      _ ≤ (CE + 1) * dist w v := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (w - v)]
      _ < (CE + 1) * (ε / (CE + 1)) := mul_lt_mul_of_pos_left hw (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let seq : ℕ → ℤ → E := fun k ↦ Φ^[k] (fun _ ↦ 0)
  have hseq_mem : ∀ k n, seq k n ∈ S n ∧ nrm n (seq k n) ≤ ρ := by
    intro k
    induction k with
    | zero =>
      intro n
      refine ⟨hS0 n, ?_⟩
      change nrm n 0 ≤ ρ
      rw [hnrm_zero]
      exact hρ
    | succ k ih =>
      intro n
      simpa only [seq, Function.iterate_succ_apply'] using hΦ_mem (seq k) ih n
  have hseq_diff : ∀ k n, nrm n (seq (k + 1) n - seq k n) ≤ θ ^ k * (2 * ρ) := by
    intro k
    induction k with
    | zero =>
      intro n
      have h1 : seq 1 n - seq 0 n = seq 1 n := by simp [seq]
      rw [h1, pow_zero, one_mul]
      exact (hseq_mem 1 n).2.trans (by linarith)
    | succ k ih =>
      intro n
      have h1 : seq (k + 2) n - seq (k + 1) n = Φ (seq (k + 1)) n - Φ (seq k) n := by
        simp only [seq, Function.iterate_succ_apply']
      rw [h1]
      calc nrm n (Φ (seq (k + 1)) n - Φ (seq k) n)
          ≤ θ * max (nrm (n - 1) (seq (k + 1) (n - 1) - seq k (n - 1)))
              (nrm (n + 1) (seq (k + 1) (n + 1) - seq k (n + 1))) :=
            hΦ_contr (seq (k + 1)) (seq k) (hseq_mem (k + 1)) (hseq_mem k) n
        _ ≤ θ * (θ ^ k * (2 * ρ)) :=
            mul_le_mul_of_nonneg_left (max_le (ih (n - 1)) (ih (n + 1))) hθ0
        _ = θ ^ (k + 1) * (2 * ρ) := by rw [pow_succ']; ring
  have hcauchy : ∀ n, CauchySeq (fun k ↦ seq k n) := fun n ↦ by
    refine cauchySeq_of_le_geometric θ (2 * ρ / cE) hθ1 fun k ↦ ?_
    rw [dist_comm, dist_eq_norm]
    have hsubS : seq (k + 1) n - seq k n ∈ S n :=
      hS_sub n _ (hseq_mem (k + 1) n).1 _ (hseq_mem k n).1
    have hlo := hnrm_lo n _ hsubS
    have hhi := hseq_diff k n
    calc ‖seq (k + 1) n - seq k n‖ ≤ nrm n (seq (k + 1) n - seq k n) / cE :=
          (le_div_iff₀' hcE).mpr hlo
      _ ≤ (θ ^ k * (2 * ρ)) / cE := div_le_div_of_nonneg_right hhi hcE.le
      _ = (2 * ρ / cE) * θ ^ k := by ring
  choose v hv_lim using fun n ↦ cauchySeq_tendsto_of_complete (hcauchy n)
  have hv_mem : ∀ n, v n ∈ S n ∧ nrm n (v n) ≤ ρ := fun n ↦ by
    refine ⟨(hS_cl n).mem_of_tendsto (hv_lim n) (Eventually.of_forall fun k ↦ (hseq_mem k n).1), ?_⟩
    exact le_of_tendsto ((hnrm_cont n).continuousAt.tendsto.comp (hv_lim n))
      (Eventually.of_forall fun k ↦ (hseq_mem k n).2)
  have hv_fix : Φ v = v := by
    funext n
    have hlim_sub : Tendsto (fun k ↦ nrm n (seq (k + 1) n - Φ v n)) atTop
        (𝓝 (nrm n (v n - Φ v n))) :=
      (hnrm_cont n).continuousAt.tendsto.comp
        (((hv_lim n).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds)
    have hlim_m1 : Tendsto (fun k ↦ nrm (n - 1) (seq k (n - 1) - v (n - 1))) atTop (𝓝 0) := by
      have := (hnrm_cont (n - 1)).continuousAt.tendsto.comp
        ((hv_lim (n - 1)).sub (tendsto_const_nhds (x := v (n - 1))))
      simpa [Function.comp_def, sub_self, hnrm_zero] using this
    have hlim_p1 : Tendsto (fun k ↦ nrm (n + 1) (seq k (n + 1) - v (n + 1))) atTop (𝓝 0) := by
      have := (hnrm_cont (n + 1)).continuousAt.tendsto.comp
        ((hv_lim (n + 1)).sub (tendsto_const_nhds (x := v (n + 1))))
      simpa [Function.comp_def, sub_self, hnrm_zero] using this
    have hlim_rhs : Tendsto (fun k ↦ θ * max (nrm (n - 1) (seq k (n - 1) - v (n - 1)))
        (nrm (n + 1) (seq k (n + 1) - v (n + 1)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := θ)).mul (hlim_m1.max hlim_p1)
    have hle : nrm n (v n - Φ v n) ≤ 0 :=
      le_of_tendsto_of_tendsto' hlim_sub hlim_rhs fun k ↦ by
        simpa only [seq, Function.iterate_succ_apply'] using
          hΦ_contr (seq k) v (hseq_mem k) hv_mem n
    have hsubS : v n - Φ v n ∈ S n := hS_sub n _ (hv_mem n).1 _ (hΦ_mem v hv_mem n).1
    have hnorm0 : ‖v n - Φ v n‖ ≤ 0 :=
      nonpos_of_mul_nonpos_right ((hnrm_lo n _ hsubS).trans hle) hcE
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)).symm
  refine ⟨v, ⟨hv_mem, hv_fix⟩, fun w ⟨hw_mem, hw_fix⟩ ↦ ?_⟩
  have hdiff : ∀ k n, nrm n (w n - v n) ≤ θ ^ k * (2 * ρ) := by
    intro k
    induction k with
    | zero =>
      intro n
      rw [pow_zero, one_mul]
      calc nrm n (w n - v n) = nrm n (w n + -v n) := by rw [sub_eq_add_neg]
        _ ≤ nrm n (w n) + nrm n (-v n) := hnrm_add n _ _
        _ = nrm n (w n) + nrm n (v n) := by rw [hnrm_neg]
        _ ≤ 2 * ρ := by linarith [(hw_mem n).2, (hv_mem n).2]
    | succ k ih =>
      intro n
      calc nrm n (w n - v n) = nrm n (Φ w n - Φ v n) := by rw [hw_fix, hv_fix]
        _ ≤ θ * max (nrm (n - 1) (w (n - 1) - v (n - 1)))
              (nrm (n + 1) (w (n + 1) - v (n + 1))) :=
            hΦ_contr w v hw_mem hv_mem n
        _ ≤ θ * (θ ^ k * (2 * ρ)) :=
            mul_le_mul_of_nonneg_left (max_le (ih (n - 1)) (ih (n + 1))) hθ0
        _ = θ ^ (k + 1) * (2 * ρ) := by rw [pow_succ']; ring
  funext n
  have htend : Tendsto (fun k : ℕ ↦ θ ^ k * (2 * ρ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul
      (tendsto_const_nhds (x := 2 * ρ))
  have hle0 : nrm n (w n - v n) ≤ 0 := ge_of_tendsto' htend fun k ↦ hdiff k n
  have hsubS : w n - v n ∈ S n := hS_sub n _ (hw_mem n).1 _ (hv_mem n).1
  have hnorm0 : ‖w n - v n‖ ≤ 0 :=
    nonpos_of_mul_nonpos_right ((hnrm_lo n _ hsubS).trans hle0) hcE
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

end AbstractContraction

/-! ### 2. Chart Adapted Seminorms and Flow-Derivative Equivariance -/

section ChartAdaptedNorms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Stable chart adapted seminorm at `(a, x)`: `adaptedNormS` evaluated on the `Es`-component of
`dChartSymm 𝒜 a x w`. -/
@[expose] public noncomputable def chartAdapS
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (w : E) : ℝ :=
  adaptedNormS φ gRiem μ T x (dChartSymm 𝒜 a x (chartProjS h 𝒜 a x w))

/-- Unstable chart adapted seminorm at `(a, x)`: `adaptedNormU` evaluated on the `Eu`-component of
`dChartSymm 𝒜 a x w`. -/
@[expose] public noncomputable def chartAdapU
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (w : E) : ℝ :=
  adaptedNormU φ gRiem μ T x (dChartSymm 𝒜 a x (chartProjU h 𝒜 a x w))

/-- Combined max chart adapted seminorm on `E` at `(a, x)`. -/
@[expose] public noncomputable def chartAdapH
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (w : E) : ℝ :=
  max (chartAdapS h 𝒜 μ T a x w) (chartAdapU h 𝒜 μ T a x w)

/-- Chart-level linear flow derivative `d(e_b)_{φ t x} ∘ d(φ t)_x ∘ d(e_a⁻¹)_{e_a x}`. -/
@[expose] public noncomputable def chartFlowDeriv
    (𝒜 : FlowAtlas gRiem Λ) (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (a b : Fin 𝒜.L) (t : ℝ) (x : M) : E →L[ℝ] E :=
  (dChart 𝒜 b (φ t x)).comp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).comp (dChartSymm 𝒜 a x))

@[simp] public lemma chartAdapS_zero
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) :
    chartAdapS h 𝒜 μ T a x 0 = 0 := by
  simp only [chartAdapS, map_zero, adaptedNormS_zero]

@[simp] public lemma chartAdapU_zero
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) :
    chartAdapU h 𝒜 μ T a x 0 = 0 := by
  simp only [chartAdapU, map_zero, adaptedNormU_zero]

public lemma chartAdapH_zero
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) :
    chartAdapH h 𝒜 μ T a x 0 = 0 := by
  simp [chartAdapH]

@[simp] public lemma chartAdapH_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (w : E) :
    chartAdapH h 𝒜 μ T a x w =
      max (chartAdapS h 𝒜 μ T a x w) (chartAdapU h 𝒜 μ T a x w) := rfl

public lemma chartAdapS_nonneg
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T) (a : Fin 𝒜.L) (x : M) (w : E) :
    0 ≤ chartAdapS h 𝒜 μ T a x w :=
  adaptedNormS_nonneg μ hT x _

public lemma chartAdapU_nonneg
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T) (a : Fin 𝒜.L) (x : M) (w : E) :
    0 ≤ chartAdapU h 𝒜 μ T a x w :=
  adaptedNormU_nonneg μ hT x _

public lemma chartAdapH_nonneg
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T) (a : Fin 𝒜.L) (x : M) (w : E) :
    0 ≤ chartAdapH h 𝒜 μ T a x w :=
  le_max_of_le_left (chartAdapS_nonneg h 𝒜 μ hT a x w)

public lemma chartAdapS_smul
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (c : ℝ) (w : E) :
    chartAdapS h 𝒜 μ T a x (c • w) = |c| * chartAdapS h 𝒜 μ T a x w := by
  simp only [chartAdapS, map_smul, adaptedNormS_smul]

public lemma chartAdapU_smul
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (c : ℝ) (w : E) :
    chartAdapU h 𝒜 μ T a x (c • w) = |c| * chartAdapU h 𝒜 μ T a x w := by
  simp only [chartAdapU, map_smul, adaptedNormU_smul]

public lemma chartAdapH_smul
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (c : ℝ) (w : E) :
    chartAdapH h 𝒜 μ T a x (c • w) = |c| * chartAdapH h 𝒜 μ T a x w := by
  simp only [chartAdapH, chartAdapS_smul, chartAdapU_smul, mul_max_of_nonneg _ _ (abs_nonneg c)]

public lemma chartAdapS_neg
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (w : E) :
    chartAdapS h 𝒜 μ T a x (-w) = chartAdapS h 𝒜 μ T a x w := by
  simpa using chartAdapS_smul h 𝒜 μ T a x (-1) w

public lemma chartAdapU_neg
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (w : E) :
    chartAdapU h 𝒜 μ T a x (-w) = chartAdapU h 𝒜 μ T a x w := by
  simpa using chartAdapU_smul h 𝒜 μ T a x (-1) w

public lemma chartAdapH_neg
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) (a : Fin 𝒜.L) (x : M) (w : E) :
    chartAdapH h 𝒜 μ T a x (-w) = chartAdapH h 𝒜 μ T a x w := by
  simpa using chartAdapH_smul h 𝒜 μ T a x (-1) w

public lemma chartAdapS_add_le
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T) (a : Fin 𝒜.L) (x : M) (v w : E) :
    chartAdapS h 𝒜 μ T a x (v + w) ≤
      chartAdapS h 𝒜 μ T a x v + chartAdapS h 𝒜 μ T a x w := by
  simp only [chartAdapS, map_add]
  exact adaptedNormS_add_le h.1 μ hT x _ _

public lemma chartAdapU_add_le
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T) (a : Fin 𝒜.L) (x : M) (v w : E) :
    chartAdapU h 𝒜 μ T a x (v + w) ≤
      chartAdapU h 𝒜 μ T a x v + chartAdapU h 𝒜 μ T a x w := by
  simp only [chartAdapU, map_add]
  exact adaptedNormU_add_le h.1 μ hT x _ _

public lemma chartAdapH_add_le
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T) (a : Fin 𝒜.L) (x : M) (v w : E) :
    chartAdapH h 𝒜 μ T a x (v + w) ≤
      chartAdapH h 𝒜 μ T a x v + chartAdapH h 𝒜 μ T a x w :=
  max_le
    ((chartAdapS_add_le h 𝒜 μ hT a x v w).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((chartAdapU_add_le h 𝒜 μ hT a x v w).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

public lemma chartAdapS_eq_adaptedNormS
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {a : Fin 𝒜.L} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (w : E) :
    chartAdapS h 𝒜 μ T a x w =
      adaptedNormS φ gRiem μ T x (splitProjS Es Eu X x (dChartSymm 𝒜 a x w)) := by
  rw [chartAdapS, chartProjS_apply h 𝒜 a hx, dChartSymm_dChart 𝒜 hxsrc]

public lemma chartAdapU_eq_adaptedNormU
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {a : Fin 𝒜.L} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (w : E) :
    chartAdapU h 𝒜 μ T a x w =
      adaptedNormU φ gRiem μ T x (splitProjU Es Eu X x (dChartSymm 𝒜 a x w)) := by
  rw [chartAdapU, chartProjU_apply h 𝒜 a hx, dChartSymm_dChart 𝒜 hxsrc]

public lemma chartAdapH_eq_adaptedNormH
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {a : Fin 𝒜.L} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (w : E) :
    chartAdapH h 𝒜 μ T a x w =
      adaptedNormH φ gRiem Es Eu X μ T x (dChartSymm 𝒜 a x w) := by
  rw [chartAdapH_eq, chartAdapS_eq_adaptedNormS h 𝒜 μ T hx hxsrc,
    chartAdapU_eq_adaptedNormU h 𝒜 μ T hx hxsrc, adaptedNormH_apply]

public lemma chartAdapS_projS_add_projU
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {a : Fin 𝒜.L} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (v w : E) :
    chartAdapS h 𝒜 μ T a x (chartProjS h 𝒜 a x v + chartProjU h 𝒜 a x w) =
      chartAdapS h 𝒜 μ T a x v := by
  simp only [chartAdapS, map_add, chartProjS_idem h 𝒜 hx hxsrc,
    chartProjS_chartProjU h 𝒜 hx hxsrc, add_zero]

public lemma chartAdapU_projS_add_projU
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {a : Fin 𝒜.L} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (v w : E) :
    chartAdapU h 𝒜 μ T a x (chartProjS h 𝒜 a x v + chartProjU h 𝒜 a x w) =
      chartAdapU h 𝒜 μ T a x w := by
  simp only [chartAdapU, map_add, chartProjU_chartProjS h 𝒜 hx hxsrc,
    chartProjU_idem h 𝒜 hx hxsrc, zero_add]

public lemma chartAdapH_projS_add_projU
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {a : Fin 𝒜.L} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (v w : E) :
    chartAdapH h 𝒜 μ T a x (chartProjS h 𝒜 a x v + chartProjU h 𝒜 a x w) =
      max (chartAdapS h 𝒜 μ T a x v) (chartAdapU h 𝒜 μ T a x w) := by
  rw [chartAdapH_eq, chartAdapS_projS_add_projU h 𝒜 μ T hx hxsrc,
    chartAdapU_projS_add_projU h 𝒜 μ T hx hxsrc]

public lemma chartAdapS_projH
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {a : Fin 𝒜.L} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (w : E) :
    chartAdapS h 𝒜 μ T a x (chartProjH h 𝒜 a x w) = chartAdapS h 𝒜 μ T a x w := by
  rw [chartProjH_apply, chartAdapS_projS_add_projU h 𝒜 μ T hx hxsrc]

public lemma chartAdapU_projH
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {a : Fin 𝒜.L} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (w : E) :
    chartAdapU h 𝒜 μ T a x (chartProjH h 𝒜 a x w) = chartAdapU h 𝒜 μ T a x w := by
  rw [chartProjH_apply, chartAdapU_projS_add_projU h 𝒜 μ T hx hxsrc]

public lemma chartAdapH_projH
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {a : Fin 𝒜.L} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (w : E) :
    chartAdapH h 𝒜 μ T a x (chartProjH h 𝒜 a x w) = chartAdapH h 𝒜 μ T a x w := by
  rw [chartAdapH_eq, chartAdapS_projH h 𝒜 μ T hx hxsrc, chartAdapU_projH h 𝒜 μ T hx hxsrc,
    ← chartAdapH_eq]

omit [FiniteDimensional ℝ E] in
/-- Exact inverse identity `chartFlowDeriv b a (-t) (φ t x) ∘ chartFlowDeriv a b t x = id`. -/
public lemma chartFlowDeriv_neg_comp (hcr : IsCrFlow r φ X) (𝒜 : FlowAtlas gRiem Λ)
    {a b : Fin 𝒜.L} {t : ℝ} {x : M}
    (hxsrc : x ∈ (𝒜.chart a).source) (hφsrc : φ t x ∈ (𝒜.chart b).source) (w : E) :
    chartFlowDeriv 𝒜 φ b a (-t) (φ t x) (chartFlowDeriv 𝒜 φ a b t x w) = w := by
  have hinv : φ (-t) (φ t x) = x := by rw [← hcr.add_apply, neg_add_cancel, hcr.zero_apply]
  have hmf := hcr.mfderiv_neg_comp t x (dChartSymm 𝒜 a x w)
  have hd : dChart 𝒜 a (φ (-t) (φ t x))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) (φ t x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x (dChartSymm 𝒜 a x w))) =
      dChart 𝒜 a x (dChartSymm 𝒜 a x w) := by
    revert hmf
    generalize hq : φ (-t) (φ t x) = q at hinv ⊢
    subst hinv
    intro hv; rw [hv]
  simpa only [chartFlowDeriv, ContinuousLinearMap.comp_apply,
    dChartSymm_dChart 𝒜 hφsrc, dChart_dChartSymm 𝒜 hxsrc] using hd

/-- Equivariance of `chartProjS` under `chartFlowDeriv`. -/
public lemma chartProjS_chartFlowDeriv
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a b : Fin 𝒜.L} {t : ℝ} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (hφsrc : φ t x ∈ (𝒜.chart b).source) (w : E) :
    chartProjS h 𝒜 b (φ t x) (chartFlowDeriv 𝒜 φ a b t x w) =
      chartFlowDeriv 𝒜 φ a b t x (chartProjS h 𝒜 a x w) := by
  simp only [chartFlowDeriv, ContinuousLinearMap.comp_apply,
    chartProjS_apply h 𝒜 b (h.mem_of_flow t hx), chartProjS_apply h 𝒜 a hx,
    dChartSymm_dChart 𝒜 hxsrc, dChartSymm_dChart 𝒜 hφsrc, h.splitProjS_mfderiv t hx]

/-- Equivariance of `chartProjU` under `chartFlowDeriv`. -/
public lemma chartProjU_chartFlowDeriv
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {a b : Fin 𝒜.L} {t : ℝ} {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (hφsrc : φ t x ∈ (𝒜.chart b).source) (w : E) :
    chartProjU h 𝒜 b (φ t x) (chartFlowDeriv 𝒜 φ a b t x w) =
      chartFlowDeriv 𝒜 φ a b t x (chartProjU h 𝒜 a x w) := by
  simp only [chartFlowDeriv, ContinuousLinearMap.comp_apply,
    chartProjU_apply h 𝒜 b (h.mem_of_flow t hx), chartProjU_apply h 𝒜 a hx,
    dChartSymm_dChart 𝒜 hxsrc, dChartSymm_dChart 𝒜 hφsrc, h.splitProjU_mfderiv t hx]

/-- Forward contraction of `chartAdapS` under `chartFlowDeriv`. -/
public lemma chartAdapS_chartFlowDeriv_le
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {μ T : ℝ}
    (hS_contr : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
      adaptedNormS φ gRiem μ T (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) ≤
        Real.exp (-μ * t) * adaptedNormS φ gRiem μ T x v)
    {a b : Fin 𝒜.L} {t : ℝ} (ht : 0 ≤ t) {x : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source) (hφsrc : φ t x ∈ (𝒜.chart b).source) (w : E) :
    chartAdapS h 𝒜 μ T b (φ t x) (chartFlowDeriv 𝒜 φ a b t x w) ≤
      Real.exp (-μ * t) * chartAdapS h 𝒜 μ T a x w := by
  rw [chartAdapS, chartProjS_chartFlowDeriv h 𝒜 hx hxsrc hφsrc,
    chartFlowDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    dChartSymm_dChart 𝒜 hφsrc, chartProjS_apply h 𝒜 a hx, dChartSymm_dChart 𝒜 hxsrc,
    chartAdapS_eq_adaptedNormS h 𝒜 μ T hx hxsrc]
  exact hS_contr x hx t ht _ (h.splitProjS_mem hx _)

/-- Backward contraction of `chartAdapU` under `chartFlowDeriv` at `-t`. -/
public lemma chartAdapU_chartFlowDeriv_neg_le
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {μ T : ℝ}
    (hU_contr : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
      adaptedNormU φ gRiem μ T (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x v) ≤
        Real.exp (-μ * t) * adaptedNormU φ gRiem μ T x v)
    {a b : Fin 𝒜.L} {t : ℝ} (ht : 0 ≤ t) {y : M}
    (hy : y ∈ Λ) (hysrc : y ∈ (𝒜.chart b).source) (hφsrc : φ (-t) y ∈ (𝒜.chart a).source)
    (w : E) :
    chartAdapU h 𝒜 μ T a (φ (-t) y) (chartFlowDeriv 𝒜 φ b a (-t) y w) ≤
      Real.exp (-μ * t) * chartAdapU h 𝒜 μ T b y w := by
  rw [chartAdapU, chartProjU_chartFlowDeriv h 𝒜 hy hysrc hφsrc,
    chartFlowDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    dChartSymm_dChart 𝒜 hφsrc, chartProjU_apply h 𝒜 b hy, dChartSymm_dChart 𝒜 hysrc,
    chartAdapU_eq_adaptedNormU h 𝒜 μ T hy hysrc]
  exact hU_contr y hy t ht _ (h.splitProjU_mem hy _)

/-- Uniform operator-norm bound for `chartFlowDeriv` over `t ∈ [-tMax, tMax]`. -/
public theorem exists_chartFlowDeriv_bound
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (tMax : ℝ) :
    ∃ KA : ℝ, 0 < KA ∧
      ∀ (a b : Fin 𝒜.L) (t : ℝ), t ∈ Set.Icc (-tMax) tMax →
      ∀ x ∈ Λ, x ∈ 𝒜.outerSet a → φ t x ∈ 𝒜.outerSet b →
        ‖chartFlowDeriv 𝒜 φ a b t x‖ ≤ KA := by
  obtain ⟨Kd, hKd_pos, hKd⟩ := h.1.exists_mfderiv_bound_on_compact gRiem h.2.1
    (a := -tMax) (b := tMax)
  let KA : ℝ := (Kd * 𝒜.CNorm) / 𝒜.cNorm
  have hKA_pos : 0 < KA := div_pos (mul_pos hKd_pos (𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm))
    𝒜.cNorm_pos
  refine ⟨KA, hKA_pos, fun a b t ht x hx hxa hφb ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hKA_pos.le fun w ↦ ?_
  have h1 := (𝒜.norm_bounds_pt hφb
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x (dChartSymm 𝒜 a x w))).1
  have h2 := hKd t ht x hx (dChartSymm 𝒜 a x w)
  have h3 := (𝒜.norm_dChartSymm_bounds hxa w).2
  have hmul : 𝒜.cNorm * ‖chartFlowDeriv 𝒜 φ a b t x w‖ ≤ (Kd * 𝒜.CNorm) * ‖w‖ := by
    calc 𝒜.cNorm * ‖chartFlowDeriv 𝒜 φ a b t x w‖
        ≤ riemannianNorm gRiem (φ t x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x (dChartSymm 𝒜 a x w)) := h1
      _ ≤ Kd * riemannianNorm gRiem x (dChartSymm 𝒜 a x w) := h2
      _ ≤ Kd * (𝒜.CNorm * ‖w‖) := mul_le_mul_of_nonneg_left h3 hKd_pos.le
      _ = (Kd * 𝒜.CNorm) * ‖w‖ := by ring
  calc ‖chartFlowDeriv 𝒜 φ a b t x w‖
      ≤ ((Kd * 𝒜.CNorm) * ‖w‖) / 𝒜.cNorm := (le_div_iff₀' 𝒜.cNorm_pos).mpr hmul
    _ = KA * ‖w‖ := by dsimp only [KA]; ring

/-- Uniform continuity of `chartAdapS` and `chartAdapU` in the base point `x ∈ Λ ∩ 𝒜.midSet a`. -/
public theorem exists_chartAdap_uniformContinuous
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (μ T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (a : Fin 𝒜.L) (x y : M),
        x ∈ Λ → x ∈ 𝒜.midSet a → y ∈ Λ → y ∈ 𝒜.midSet a → dist x y ≤ δ →
        ∀ w : E,
          |chartAdapS h 𝒜 μ T a x w - chartAdapS h 𝒜 μ T a y w| ≤ ε * ‖w‖ ∧
          |chartAdapU h 𝒜 μ T a x w - chartAdapU h 𝒜 μ T a y w| ≤ ε * ‖w‖ := by
  have hper : ∀ a : Fin 𝒜.L, ∃ δa : ℝ, 0 < δa ∧
      ∀ x y : M, x ∈ Λ → x ∈ 𝒜.midSet a → y ∈ Λ → y ∈ 𝒜.midSet a → dist x y ≤ δa →
        ∀ w : E,
          |chartAdapS h 𝒜 μ T a x w - chartAdapS h 𝒜 μ T a y w| ≤ ε * ‖w‖ ∧
          |chartAdapU h 𝒜 μ T a x w - chartAdapU h 𝒜 μ T a y w| ≤ ε * ‖w‖ := by
    intro a
    let K : Set M := Λ ∩ 𝒜.midSet a
    let B : Set E := Metric.closedBall (0 : E) 1
    have hKc : IsCompact K := h.2.1.inter_right (𝒜.isCompact_midSet a).isClosed
    have hKB : IsCompact (K ×ˢ B) := hKc.prod (isCompact_closedBall 0 1)
    have hsp := continuousOn_chartSplitting h 𝒜 a
    have hKsrc : K ⊆ (𝒜.chart a).source := fun x hx ↦ 𝒜.midSet_sub_source a hx.2
    have hsymm : ContinuousOn (fun p : M × E ↦
        (TotalSpace.mk' E p.1 (dChartSymm 𝒜 a p.1 p.2) : TangentBundle 𝓘(ℝ, E) M))
        (K ×ˢ Set.univ) := by
      have h1 : ContinuousOn (fun p : M × E ↦ (𝒜.chart a p.1, p.2)) (K ×ˢ Set.univ) :=
        (((continuousOn_extChartAt (𝒜.q a)).mono hKsrc).comp continuousOn_fst
          (fun (p : M × E) (hp : p ∈ K ×ˢ Set.univ) ↦ hp.1)).prodMk continuousOn_snd
      have h2 := (continuousOn_tangentMap_extChartAt_symm (𝒜.q a)).comp h1
        (fun p hp ↦ ⟨(𝒜.chart a).map_source (hKsrc hp.1), Set.mem_univ _⟩)
      refine h2.congr fun p hp ↦ ?_
      have hlinv : (extChartAt 𝓘(ℝ, E) (𝒜.q a)).symm (extChartAt 𝓘(ℝ, E) (𝒜.q a) p.1) = p.1 :=
        (𝒜.chart a).left_inv (hKsrc hp.1)
      refine TotalSpace.ext hlinv.symm ?_
      dsimp only [Function.comp_apply, dChartSymm_apply, FlowAtlas.chart_eq]
      revert hlinv
      generalize (extChartAt 𝓘(ℝ, E) (𝒜.q a)).symm (extChartAt 𝓘(ℝ, E) (𝒜.q a) p.1) = y
      rintro rfl
      exact HEq.rfl
    have hcontS : ContinuousOn (fun p : M × E ↦ chartAdapS h 𝒜 μ T a p.1 p.2) (K ×ˢ B) := by
      have hcomp : ContinuousOn (fun p : M × E ↦ (p.1, chartProjS h 𝒜 a p.1 p.2)) (K ×ˢ B) :=
        continuousOn_fst.prodMk
          (ContinuousOn.clm_apply (hsp.1.comp continuousOn_fst fun _ hp ↦ hp.1) continuousOn_snd)
      have hlift : ContinuousOn (fun p : M × E ↦
          (TotalSpace.mk' E p.1 (dChartSymm 𝒜 a p.1 (chartProjS h 𝒜 a p.1 p.2)) :
            TangentBundle 𝓘(ℝ, E) M)) (K ×ˢ B) :=
        hsymm.comp hcomp fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩
      exact ((continuous_adaptedNormS (gRiem := gRiem) h.1 μ T).comp_continuousOn hlift).congr
        fun _ _ ↦ rfl
    have hcontU : ContinuousOn (fun p : M × E ↦ chartAdapU h 𝒜 μ T a p.1 p.2) (K ×ˢ B) := by
      have hcomp : ContinuousOn (fun p : M × E ↦ (p.1, chartProjU h 𝒜 a p.1 p.2)) (K ×ˢ B) :=
        continuousOn_fst.prodMk
          (ContinuousOn.clm_apply (hsp.2.1.comp continuousOn_fst fun _ hp ↦ hp.1) continuousOn_snd)
      have hlift : ContinuousOn (fun p : M × E ↦
          (TotalSpace.mk' E p.1 (dChartSymm 𝒜 a p.1 (chartProjU h 𝒜 a p.1 p.2)) :
            TangentBundle 𝓘(ℝ, E) M)) (K ×ˢ B) :=
        hsymm.comp hcomp fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩
      exact ((continuous_adaptedNormU (gRiem := gRiem) h.1 μ T).comp_continuousOn hlift).congr
        fun _ _ ↦ rfl
    have hucS := Metric.uniformContinuousOn_iff.mp (hKB.uniformContinuousOn_of_continuous hcontS)
    have hucU := Metric.uniformContinuousOn_iff.mp (hKB.uniformContinuousOn_of_continuous hcontU)
    obtain ⟨δS, hδS_pos, hδS⟩ := hucS ε hε
    obtain ⟨δU, hδU_pos, hδU⟩ := hucU ε hε
    refine ⟨min δS δU / 2, half_pos (lt_min hδS_pos hδU_pos),
      fun x y hxΛ hxM hyΛ hyM hxy w ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simp
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : E := ‖w‖⁻¹ • w
      have huB : u ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hwn_pos.ne']
      have hdistS : dist (x, u) (y, u) < δS := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        linarith [min_le_left δS δU]
      have hdistU : dist (x, u) (y, u) < δU := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        linarith [min_le_right δS δU]
      have hSu := hδS (x, u) ⟨⟨hxΛ, hxM⟩, huB⟩ (y, u) ⟨⟨hyΛ, hyM⟩, huB⟩ hdistS
      have hUu := hδU (x, u) ⟨⟨hxΛ, hxM⟩, huB⟩ (y, u) ⟨⟨hyΛ, hyM⟩, huB⟩ hdistU
      rw [Real.dist_eq] at hSu hUu
      have hw_eq : w = ‖w‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hwn_pos.ne', one_smul]
      refine ⟨?_, ?_⟩
      · have h1 : chartAdapS h 𝒜 μ T a x w = ‖w‖ * chartAdapS h 𝒜 μ T a x u := by
          conv_lhs => rw [hw_eq]
          rw [chartAdapS_smul, abs_of_pos hwn_pos]
        have h2 : chartAdapS h 𝒜 μ T a y w = ‖w‖ * chartAdapS h 𝒜 μ T a y u := by
          conv_lhs => rw [hw_eq]
          rw [chartAdapS_smul, abs_of_pos hwn_pos]
        rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos hwn_pos, mul_comm ‖w‖]
        exact mul_le_mul_of_nonneg_right hSu.le hwn_pos.le
      · have h1 : chartAdapU h 𝒜 μ T a x w = ‖w‖ * chartAdapU h 𝒜 μ T a x u := by
          conv_lhs => rw [hw_eq]
          rw [chartAdapU_smul, abs_of_pos hwn_pos]
        have h2 : chartAdapU h 𝒜 μ T a y w = ‖w‖ * chartAdapU h 𝒜 μ T a y u := by
          conv_lhs => rw [hw_eq]
          rw [chartAdapU_smul, abs_of_pos hwn_pos]
        rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos hwn_pos, mul_comm ‖w‖]
        exact mul_le_mul_of_nonneg_right hUu.le hwn_pos.le
  choose δa hδa_pos hδa using hper
  have hne : (Finset.univ : Finset (Fin 𝒜.L)).Nonempty := ⟨⟨0, 𝒜.L_pos⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne δa
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun a _ ↦ hδa_pos a
  exact ⟨δ, hδ_pos, fun a x y hxΛ hxM hyΛ hyM hxy w ↦
    hδa a x y hxΛ hxM hyΛ hyM (hxy.trans (Finset.inf'_le δa (Finset.mem_univ a))) w⟩

end ChartAdaptedNorms

/-! ### 3. Transverse Transition Maps and Compact Flow Thickening -/

section TransStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Transverse Poincaré transition map from `(a, x)` to `(b, z)` under `φ t`, expressed in local
flow-box coordinates with radius `rBox`. -/
@[expose] public noncomputable def transStep
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a b : Fin 𝒜.L) (x z : M) (t : ℝ) (v : E) : E :=
  chartProjH h 𝒜 b z (flowBoxInv h 𝒜 b z rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v))))

/-- Flow-direction time correction `s(v)` associated with `transStep`, satisfying
`flowBox b z (transStep ... v) = φ (t - transTimeShift ... v) (flowBox a x v)`. -/
@[expose] public noncomputable def transTimeShift
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a b : Fin 𝒜.L) (x z : M) (t : ℝ) (v : E) : ℝ :=
  chartTimeForm h 𝒜 b z (flowBoxInv h 𝒜 b z rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v))))

@[simp] public lemma transStep_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a b : Fin 𝒜.L) (x z : M) (t : ℝ) (v : E) :
    transStep h 𝒜 rBox a b x z t v =
      chartProjH h 𝒜 b z (flowBoxInv h 𝒜 b z rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v)))) := rfl

@[simp] public lemma transTimeShift_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) (a b : Fin 𝒜.L) (x z : M) (t : ℝ) (v : E) :
    transTimeShift h 𝒜 rBox a b x z t v =
      chartTimeForm h 𝒜 b z (flowBoxInv h 𝒜 b z rBox (𝒜.chart b (φ t (flowBox h 𝒜 a x v)))) :=
  rfl

public lemma chartTimeForm_transStep
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (rBox : ℝ) {a b : Fin 𝒜.L} {x z : M}
    (hz : z ∈ Λ) (hzsrc : z ∈ (𝒜.chart b).source) (t : ℝ) (v : E) :
    chartTimeForm h 𝒜 b z (transStep h 𝒜 rBox a b x z t v) = 0 :=
  chartTimeForm_chartProjH h 𝒜 hz hzsrc _

/-- Exact orbit identity: `flowBox b z (transStep v) = φ (t - transTimeShift v) (flowBox a x v)`. -/
public lemma flowBox_transStep_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {rBox η : ℝ} (hrBox : 0 < rBox) (hη0 : 0 ≤ η) (hη1 : η < 1)
    {a b : Fin 𝒜.L} {x z : M} (hz : z ∈ Λ) (hzsrc : z ∈ (𝒜.chart b).source)
    (hbox : ∀ w ∈ Metric.closedBall (0 : E) rBox,
      flowBox h 𝒜 b z w ∈ (𝒜.chart b).source ∧
      DifferentiableAt ℝ (flowBoxChart h 𝒜 b z) w ∧
      ‖fderiv ℝ (flowBoxChart h 𝒜 b z) w - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {t : ℝ} {v : E}
    (hφsrc : φ t (flowBox h 𝒜 a x v) ∈ (𝒜.chart b).source)
    (hin : 𝒜.chart b (φ t (flowBox h 𝒜 a x v)) ∈
      Metric.closedBall (𝒜.chart b z) ((1 - η) * rBox)) :
    flowBox h 𝒜 b z (transStep h 𝒜 rBox a b x z t v) =
      φ (t - transTimeShift h 𝒜 rBox a b x z t v) (flowBox h 𝒜 a x v) := by
  let y : E := 𝒜.chart b (φ t (flowBox h 𝒜 a x v))
  let w : E := flowBoxInv h 𝒜 b z rBox y
  have h0 : flowBoxChart h 𝒜 b z 0 = 𝒜.chart b z := flowBoxChart_zero h 𝒜 hzsrc
  have hw_mem : w ∈ Metric.closedBall (0 : E) rBox :=
    banachInv_mem h0 hrBox hη0 hη1 (fun u hu ↦ (hbox u hu).2.1) (fun u hu ↦ (hbox u hu).2.2) hin
  have hFw : flowBoxChart h 𝒜 b z w = y :=
    apply_banachInv h0 hrBox hη0 hη1 (fun u hu ↦ (hbox u hu).2.1) (fun u hu ↦ (hbox u hu).2.2) hin
  have hbox_eq : flowBox h 𝒜 b z w = φ t (flowBox h 𝒜 a x v) := by
    have hsrc_w : flowBox h 𝒜 b z w ∈ (𝒜.chart b).source := (hbox w hw_mem).1
    change 𝒜.chart b (flowBox h 𝒜 b z w) = y at hFw
    have h1 := congrArg (𝒜.chart b).symm hFw
    rw [(𝒜.chart b).left_inv hsrc_w, (𝒜.chart b).left_inv hφsrc] at h1
    exact h1
  have hdecomp : w = transStep h 𝒜 rBox a b x z t v +
      transTimeShift h 𝒜 rBox a b x z t v • chartX 𝒜 X b z :=
    (chart_decomp h 𝒜 hz hzsrc w).symm
  have hshift : φ (transTimeShift h 𝒜 rBox a b x z t v)
      (flowBox h 𝒜 b z (transStep h 𝒜 rBox a b x z t v)) = φ t (flowBox h 𝒜 a x v) := by
    rw [← flowBox_add_smul_chartX h 𝒜 hz hzsrc, ← hdecomp, hbox_eq]
  have happly := congrArg (φ (-transTimeShift h 𝒜 rBox a b x z t v)) hshift
  rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply, ← h.1.add_apply,
    neg_add_eq_sub] at happly
  exact happly

/-- Exact inverse identity: `transStep b a z x (-t) (transStep a b x z t v) = v`. -/
public lemma transStep_comp_neg_eq
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {rBox η : ℝ} (hrBox : 0 < rBox) (hη0 : 0 ≤ η) (hη1 : η < 1)
    {a b : Fin 𝒜.L} {x z : M}
    (hx : x ∈ Λ) (hxsrc : x ∈ (𝒜.chart a).source)
    (hz : z ∈ Λ) (hzsrc : z ∈ (𝒜.chart b).source)
    (hboxA : ∀ w ∈ Metric.closedBall (0 : E) rBox,
      flowBox h 𝒜 a x w ∈ (𝒜.chart a).source ∧
      DifferentiableAt ℝ (flowBoxChart h 𝒜 a x) w ∧
      ‖fderiv ℝ (flowBoxChart h 𝒜 a x) w - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hboxB : ∀ w ∈ Metric.closedBall (0 : E) rBox,
      flowBox h 𝒜 b z w ∈ (𝒜.chart b).source ∧
      DifferentiableAt ℝ (flowBoxChart h 𝒜 b z) w ∧
      ‖fderiv ℝ (flowBoxChart h 𝒜 b z) w - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {t : ℝ} {v : E} (hv0 : chartTimeForm h 𝒜 a x v = 0)
    (hφsrc : φ t (flowBox h 𝒜 a x v) ∈ (𝒜.chart b).source)
    (hinB : 𝒜.chart b (φ t (flowBox h 𝒜 a x v)) ∈
      Metric.closedBall (𝒜.chart b z) ((1 - η) * rBox))
    (hwb_mem : v + (-transTimeShift h 𝒜 rBox a b x z t v) • chartX 𝒜 X a x ∈
      Metric.closedBall (0 : E) (((1 - η) / (1 + η)) * rBox)) :
    transStep h 𝒜 rBox b a z x (-t) (transStep h 𝒜 rBox a b x z t v) = v := by
  let s : ℝ := transTimeShift h 𝒜 rBox a b x z t v
  let wb : E := v + (-s) • chartX 𝒜 X a x
  have h1p : 0 < 1 + η := by linarith
  have hfrac_le : (1 - η) / (1 + η) ≤ 1 := by
    rw [div_le_one h1p]; linarith
  have hwb_rBox : wb ∈ Metric.closedBall (0 : E) rBox :=
    (Metric.closedBall_subset_closedBall
      (mul_le_of_le_one_left hrBox.le hfrac_le)) hwb_mem
  have hbox_eq : φ (-t) (flowBox h 𝒜 b z (transStep h 𝒜 rBox a b x z t v)) =
      flowBox h 𝒜 a x wb := by
    rw [flowBox_transStep_eq h 𝒜 hrBox hη0 hη1 hz hzsrc hboxB hφsrc hinB,
      ← h.1.add_apply, show -t + (t - s) = -s by ring,
      ← flowBox_add_smul_chartX h 𝒜 hx hxsrc v (-s)]
  have h0A : flowBoxChart h 𝒜 a x 0 = 𝒜.chart a x := flowBoxChart_zero h 𝒜 hxsrc
  have hFwb : flowBoxChart h 𝒜 a x wb ∈ Metric.closedBall (𝒜.chart a x) ((1 - η) * rBox) := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← h0A]
    have hfwd := (banach_forward_bounds (fun u hu ↦ (hboxA u hu).2.1)
      (fun u hu ↦ (hboxA u hu).2.2) hwb_rBox (Metric.mem_closedBall_self hrBox.le)).2.2
    rw [sub_zero] at hfwd
    have hnorm : ‖wb‖ ≤ ((1 - η) / (1 + η)) * rBox := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hwb_mem
    calc ‖flowBoxChart h 𝒜 a x wb - flowBoxChart h 𝒜 a x 0‖
        ≤ (1 + η) * ‖wb‖ := hfwd
      _ ≤ (1 + η) * (((1 - η) / (1 + η)) * rBox) := mul_le_mul_of_nonneg_left hnorm h1p.le
      _ = (1 - η) * rBox := by field_simp [h1p.ne']
  have hinv : flowBoxInv h 𝒜 a x rBox (𝒜.chart a (φ (-t)
      (flowBox h 𝒜 b z (transStep h 𝒜 rBox a b x z t v)))) = wb := by
    rw [hbox_eq]
    exact banachInv_apply h0A hrBox hη0 hη1 (fun u hu ↦ (hboxA u hu).2.1)
      (fun u hu ↦ (hboxA u hu).2.2) hwb_rBox hFwb
  rw [transStep_eq, hinv]
  simp only [wb, map_add, map_smul, chartProjH_chartX h 𝒜 hx hxsrc, smul_zero, add_zero,
    chartProjH_of_timeForm_zero h 𝒜 hx hxsrc hv0]

end TransStep

/-- Compact isolation neighborhood: any open neighborhood `U` of a compact set `K` contains a
uniform metric thickening of `K`. -/
public lemma exists_thickening_subset_of_isCompact_isOpen
    {M : Type*} [MetricSpace M] {K U : Set M} (hKc : IsCompact K) (hUo : IsOpen U) (hKU : K ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ y : M, dist y x ≤ ε → y ∈ U := by
  have hball : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball x (2 * r) ⊆ U := fun x hx ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hUo x (hKU hx)
    exact ⟨δ / 2, half_pos hδ, by simpa [mul_div_cancel₀] using hsub⟩
  choose r hr_pos hr_sub using fun x : K ↦ hball x.1 x.2
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (r x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  by_cases hne : s.Nonempty
  · let ε : ℝ := s.inf' hne r
    have hε : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun x _ ↦ hr_pos x
    refine ⟨ε, hε, fun x hx y hy ↦ ?_⟩
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hε_le : ε ≤ r p := Finset.inf'_le r hp
    refine hr_sub p ?_
    rw [Metric.mem_ball] at hxp ⊢
    calc dist y p.1 ≤ dist y x + dist x p.1 := dist_triangle y x p.1
      _ < ε + r p := add_lt_add_of_le_of_lt hy hxp
      _ ≤ 2 * r p := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun x hx _ _ ↦ ?_⟩
    have := hs hx
    simp [hne] at this

section FlowThickening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Uniform flow closeness on `[0, T]` around a compact set `Λ`. -/
public lemma exists_uniform_flow_close
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    {T εIso : ℝ} (_hT : 0 ≤ T) (hεIso : 0 < εIso) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ Λ, ∀ y : M, dist y x ≤ ε₀ →
      ∀ s ∈ Set.Icc (0 : ℝ) T, dist (φ s y) (φ s x) ≤ εIso := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨δW, hδW_pos, W, hWc, hW⟩ := exists_compact_thickening_of_isCompact h.2.1
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ W) := isCompact_Icc.prod hWc
  have huc := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous h.1.contMDiff.continuous.continuousOn)
  obtain ⟨δ, hδ_pos, hδ⟩ := huc εIso hεIso
  let ε₀ : ℝ := min (δW / 2) (δ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδW_pos) (half_pos hδ_pos)
  refine ⟨ε₀, hε₀_pos, fun x hx y hxy s hs ↦ ?_⟩
  have hxW : x ∈ W := hW x hx (Metric.mem_ball_self hδW_pos)
  have hyW : y ∈ W := hW x hx (by
    rw [Metric.mem_ball]
    exact hxy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδW_pos)))
  have hd : dist (s, y) (s, x) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hxy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  exact (hδ (s, y) ⟨hs, hyW⟩ (s, x) ⟨hs, hxW⟩ hd).le

end FlowThickening

end Dynamics
