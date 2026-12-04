module

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Feedthrough State-Space Rollout and Exponential Incremental Output Stability

Reusable discrete-time nonlinear state-space rollout with direct input feedthrough in the readout
map, exponential incremental output stability, Lipschitz contraction sufficiency, Hilbert-space
quadratic tracking polarization and bounded Lipschitz estimates, and geometric tail sum bounds:

1. **Feedthrough state-space output (`Dynamics.feedthroughOutput`)**: `g (stateRollout f h₀ u
   (k + 1)) (u k)` with causality (`feedthroughOutput_congr`, `feedthroughOutput_congr_input`),
   Markov time-shift (`feedthroughOutput_add`), and joint continuity in parameters and initial
   state (`continuous_stateRollout_param`, `continuous_feedthroughOutput_param`).
2. **Exponential incremental output stability (`Dynamics.IsExpOutputStable`,
   `Dynamics.IsExpOutputStableOn`)**: horizon-restricted and global exponential forgetting of
   initial states, together with Lipschitz contraction sufficiency
   (`Dynamics.isExpOutputStable_of_lipschitz`).
3. **Hilbert-space quadratic tracking and geometric tail bounds**: polarization difference
   (`Dynamics.norm_sub_sq_sub_norm_sub_sq_eq`), bounded Lipschitz bound
   (`Dynamics.abs_norm_sub_sq_sub_le`), discrete Cauchy--Schwarz square-root bound
   (`Dynamics.sum_norm_le_sqrt_card_mul_sqrt_sum_sq`), and geometric tail sums
   (`Dynamics.sum_Ico_pow_succ_le`, `Dynamics.sum_Ico_pow_two_mul_succ_le`).
4. **Contractive and expansive witnesses**: scalar contractive stability
   (`Dynamics.scalarContractive_isExpOutputStable`) and expansive instability
   (`Dynamics.exists_unstable_not_isExpOutputStable`).

## Main declarations

- `Dynamics.feedthroughOutput`, `Dynamics.feedthroughOutput_def`,
  `Dynamics.feedthroughOutput_apply`, `Dynamics.feedthroughOutput_congr`,
  `Dynamics.feedthroughOutput_congr_input`, `Dynamics.feedthroughOutput_add`,
  `Dynamics.continuous_stateRollout_param`, `Dynamics.continuous_feedthroughOutput_param`.
- `Dynamics.IsExpOutputStable`, `Dynamics.IsExpOutputStableOn`,
  `Dynamics.IsExpOutputStable.isExpOutputStableOn`, `Dynamics.isExpOutputStable_of_lipschitz`.
- `Dynamics.norm_sub_sq_sub_norm_sub_sq_eq`, `Dynamics.abs_norm_sub_sq_sub_le`,
  `Dynamics.norm_add_sq_le_two_mul`, `Dynamics.sum_norm_le_sqrt_card_mul_sqrt_sum_sq`,
  `Dynamics.sum_Ico_pow_succ_le`, `Dynamics.sum_Ico_pow_two_mul_succ_le`.
- `Dynamics.scalarContractive_isExpOutputStable`, `Dynamics.exists_unstable_not_isExpOutputStable`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Dynamics

open PaperLib.Dynamics (stateRollout stateRollout_succ stateRollout_add)

/-! ### Feedthrough state-space output, causality, time-shift, and continuity -/

section FeedthroughRollout

variable {S U Y : Type*}

/-- Feedthrough discrete-time state-space output at step `k : ℕ`: evaluates readout `g` on the
updated state `stateRollout (fun _ h x ↦ f h x) h₀ u (k + 1)` and current input `u k`. -/
def feedthroughOutput (f : S → U → S) (g : S → U → Y) (h₀ : S) (u : ℕ → U) (k : ℕ) : Y :=
  g (stateRollout (fun _ h x ↦ f h x) h₀ u (k + 1)) (u k)

/-- Function-level definitional identity for `Dynamics.feedthroughOutput`. -/
theorem feedthroughOutput_def (f : S → U → S) (g : S → U → Y) (h₀ : S) (u : ℕ → U) :
    feedthroughOutput f g h₀ u =
      fun k ↦ g (stateRollout (fun _ h x ↦ f h x) h₀ u (k + 1)) (u k) := rfl

/-- Pointwise evaluation of `Dynamics.feedthroughOutput`. -/
@[simp, grind =]
lemma feedthroughOutput_apply (f : S → U → S) (g : S → U → Y) (h₀ : S) (u : ℕ → U) (k : ℕ) :
    feedthroughOutput f g h₀ u k =
      g (stateRollout (fun _ h x ↦ f h x) h₀ u (k + 1)) (u k) := rfl

/-- **Causality** of `Dynamics.feedthroughOutput`: the output at step `k` depends only on the
transition map `f`, readout `g`, initial state `h₀`, and inputs `u s` at times `s ≤ k`. -/
theorem feedthroughOutput_congr {f₁ f₂ : S → U → S} {g₁ g₂ : S → U → Y}
    {h₀ : S} {u₁ u₂ : ℕ → U} {k : ℕ}
    (hf : ∀ s ≤ k, ∀ h, f₁ h (u₁ s) = f₂ h (u₂ s))
    (hg : ∀ h, g₁ h (u₁ k) = g₂ h (u₂ k)) :
    feedthroughOutput f₁ g₁ h₀ u₁ k = feedthroughOutput f₂ g₂ h₀ u₂ k := by
  have hstate : ∀ m ≤ k + 1,
      stateRollout (fun _ h x ↦ f₁ h x) h₀ u₁ m =
        stateRollout (fun _ h x ↦ f₂ h x) h₀ u₂ m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [stateRollout_succ, stateRollout_succ, ih (Nat.le_of_succ_le hm)]
      exact hf m (Nat.lt_succ_iff.mp hm) _
  rw [feedthroughOutput_apply, feedthroughOutput_apply, hstate (k + 1) le_rfl, hg]

/-- Input-only causality of `Dynamics.feedthroughOutput` for fixed `f` and `g`. -/
theorem feedthroughOutput_congr_input {f : S → U → S} {g : S → U → Y}
    {h₀ : S} {u₁ u₂ : ℕ → U} {k : ℕ} (hu : ∀ s ≤ k, u₁ s = u₂ s) :
    feedthroughOutput f g h₀ u₁ k = feedthroughOutput f g h₀ u₂ k :=
  feedthroughOutput_congr (fun s hs h ↦ by rw [hu s hs]) (fun h ↦ by rw [hu k le_rfl])

/-- **Markov time-shift property** of `Dynamics.feedthroughOutput`: evaluating at step `m + k`
equals evaluating `k` steps from the `m`-step rolled-out state under the `m`-shifted input. -/
theorem feedthroughOutput_add (f : S → U → S) (g : S → U → Y) (h₀ : S) (u : ℕ → U) (m k : ℕ) :
    feedthroughOutput f g h₀ u (m + k) =
      feedthroughOutput f g (stateRollout (fun _ h x ↦ f h x) h₀ u m)
        (fun s ↦ u (m + s)) k := by
  rw [feedthroughOutput_apply, feedthroughOutput_apply,
    show m + k + 1 = m + (k + 1) by omega, stateRollout_add]

/-- Joint continuity of `PaperLib.Dynamics.stateRollout` in parameters `θ : Θ` and initial state
`h₀ : S`. -/
theorem continuous_stateRollout_param {Θ : Type*} [TopologicalSpace Θ] [TopologicalSpace S]
    (f : Θ → S → U → S) (hf : ∀ u, Continuous (fun p : Θ × S ↦ f p.1 p.2 u))
    (u : ℕ → U) (k : ℕ) :
    Continuous (fun p : Θ × S ↦ stateRollout (fun _ h x ↦ f p.1 h x) p.2 u k) := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih => exact (hf (u k)).comp (continuous_fst.prodMk ih)

/-- Joint continuity of `Dynamics.feedthroughOutput` in parameters `θ : Θ` and initial state
`h₀ : S`. -/
theorem continuous_feedthroughOutput_param {Θ : Type*} [TopologicalSpace Θ]
    [TopologicalSpace S] [TopologicalSpace Y]
    (f : Θ → S → U → S) (g : Θ → S → U → Y)
    (hf : ∀ u, Continuous (fun p : Θ × S ↦ f p.1 p.2 u))
    (hg : ∀ u, Continuous (fun p : Θ × S ↦ g p.1 p.2 u))
    (u : ℕ → U) (k : ℕ) :
    Continuous (fun p : Θ × S ↦ feedthroughOutput (f p.1) (g p.1) p.2 u k) :=
  (hg (u k)).comp (continuous_fst.prodMk (continuous_stateRollout_param f hf u (k + 1)))

end FeedthroughRollout

/-! ### Exponential incremental output stability and Lipschitz contraction sufficiency -/

section IncrementalOutputStability

variable {S U Y : Type*} [NormedAddCommGroup S] [NormedAddCommGroup Y]

/-- Global exponential incremental output stability of `(f, g)` with gain `C > 0` and decay rate
`lam ∈ (0, 1)`. -/
def IsExpOutputStable (f : S → U → S) (g : S → U → Y) (C lam : ℝ) : Prop :=
  0 < C ∧ 0 < lam ∧ lam < 1 ∧
    ∀ (h₁ h₂ : S) (u : ℕ → U) (k : ℕ),
      ‖feedthroughOutput f g h₁ u k - feedthroughOutput f g h₂ u k‖ ≤
        C * lam ^ (k + 1) * ‖h₁ - h₂‖

/-- Horizon- and input-set-restricted exponential incremental output stability of `(f, g)` up to
horizon `T` on input family `Uset : Set (ℕ → U)` with gain `C > 0` and decay rate `lam ∈ (0, 1)`. -/
def IsExpOutputStableOn (f : S → U → S) (g : S → U → Y) (C lam : ℝ)
    (T : ℕ) (Uset : Set (ℕ → U)) : Prop :=
  0 < C ∧ 0 < lam ∧ lam < 1 ∧
    ∀ (h₁ h₂ : S), ∀ u ∈ Uset, ∀ k < T,
      ‖feedthroughOutput f g h₁ u k - feedthroughOutput f g h₂ u k‖ ≤
        C * lam ^ (k + 1) * ‖h₁ - h₂‖

/-- Global exponential incremental output stability implies horizon- and input-restricted
incremental output stability for any horizon `T` and input family `Uset`. -/
theorem IsExpOutputStable.isExpOutputStableOn {f : S → U → S} {g : S → U → Y}
    {C lam : ℝ} (h : IsExpOutputStable f g C lam) (T : ℕ) (Uset : Set (ℕ → U)) :
    IsExpOutputStableOn f g C lam T Uset :=
  ⟨h.1, h.2.1, h.2.2.1, fun h₁ h₂ u _ k _ ↦ h.2.2.2 h₁ h₂ u k⟩

/-- **Lipschitz contraction sufficiency**: if `h ↦ f h u` is `Lf`-Lipschitz with `0 < Lf < 1`
and `h ↦ g h u` is `Lg`-Lipschitz with `0 < Lg` uniformly in `u`, then `(f, g)` is globally
exponentially incrementally output stable with constants `(Lg, Lf)`. -/
theorem isExpOutputStable_of_lipschitz {f : S → U → S} {g : S → U → Y}
    {Lf Lg : NNReal} (hLf_pos : (0 : ℝ) < Lf) (hLf_lt : (Lf : ℝ) < 1)
    (hLg_pos : (0 : ℝ) < Lg)
    (hf : ∀ u, LipschitzWith Lf (fun h ↦ f h u))
    (hg : ∀ u, LipschitzWith Lg (fun h ↦ g h u)) :
    IsExpOutputStable f g Lg Lf := by
  refine ⟨hLg_pos, hLf_pos, hLf_lt, fun h₁ h₂ u k ↦ ?_⟩
  have hstate : ∀ m : ℕ,
      ‖stateRollout (fun _ h x ↦ f h x) h₁ u m -
          stateRollout (fun _ h x ↦ f h x) h₂ u m‖ ≤
        (Lf : ℝ) ^ m * ‖h₁ - h₂‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [stateRollout_succ, stateRollout_succ]
      calc ‖f (stateRollout (fun _ h x ↦ f h x) h₁ u m) (u m) -
              f (stateRollout (fun _ h x ↦ f h x) h₂ u m) (u m)‖
          ≤ Lf * ‖stateRollout (fun _ h x ↦ f h x) h₁ u m -
              stateRollout (fun _ h x ↦ f h x) h₂ u m‖ := (hf (u m)).norm_sub_le _ _
        _ ≤ Lf * ((Lf : ℝ) ^ m * ‖h₁ - h₂‖) :=
            mul_le_mul_of_nonneg_left ih Lf.coe_nonneg
        _ = (Lf : ℝ) ^ (m + 1) * ‖h₁ - h₂‖ := by ring
  rw [feedthroughOutput_apply, feedthroughOutput_apply]
  calc ‖g (stateRollout (fun _ h x ↦ f h x) h₁ u (k + 1)) (u k) -
          g (stateRollout (fun _ h x ↦ f h x) h₂ u (k + 1)) (u k)‖
      ≤ Lg * ‖stateRollout (fun _ h x ↦ f h x) h₁ u (k + 1) -
          stateRollout (fun _ h x ↦ f h x) h₂ u (k + 1)‖ := (hg (u k)).norm_sub_le _ _
    _ ≤ Lg * ((Lf : ℝ) ^ (k + 1) * ‖h₁ - h₂‖) :=
        mul_le_mul_of_nonneg_left (hstate (k + 1)) Lg.coe_nonneg
    _ = Lg * (Lf : ℝ) ^ (k + 1) * ‖h₁ - h₂‖ := by ring

end IncrementalOutputStability

/-! ### Quadratic tracking polarization, bounded Lipschitz estimates, and geometric tails -/

section QuadraticAndGeometric

/-- Exact Hilbert-space polarization identity for squared tracking error differences:
`‖a - d‖ ^ 2 - ‖b - d‖ ^ 2 = ‖a - b‖ ^ 2 + 2 * inner ℝ (b - d) (a - b)`. -/
theorem norm_sub_sq_sub_norm_sub_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b d : E) :
    ‖a - d‖ ^ 2 - ‖b - d‖ ^ 2 = ‖a - b‖ ^ 2 + 2 * inner ℝ (b - d) (a - b) := by
  have hsplit : a - d = (a - b) + (b - d) := by abel
  rw [hsplit, norm_add_sq_real, real_inner_comm]
  ring

/-- Local Lipschitz bound for the squared tracking cost `y ↦ ‖y - d‖ ^ 2` on norm-bounded sets:
if `‖a‖ ≤ R`, `‖b‖ ≤ R`, and `‖d‖ ≤ Rd`, then
`|‖a - d‖ ^ 2 - ‖b - d‖ ^ 2| ≤ 2 * (R + Rd) * ‖a - b‖`. -/
theorem abs_norm_sub_sq_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b d : E} {R Rd : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hd : ‖d‖ ≤ Rd) :
    |‖a - d‖ ^ 2 - ‖b - d‖ ^ 2| ≤ 2 * (R + Rd) * ‖a - b‖ := by
  have hid : ‖a - d‖ ^ 2 - ‖b - d‖ ^ 2 = inner ℝ (a - b) ((a - d) + (b - d)) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_add_right, inner_sub_left, inner_sub_left,
      inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]
    ring
  have hsum : ‖(a - d) + (b - d)‖ ≤ 2 * (R + Rd) := by
    calc ‖(a - d) + (b - d)‖
        ≤ ‖a - d‖ + ‖b - d‖ := norm_add_le _ _
      _ ≤ (‖a‖ + ‖d‖) + (‖b‖ + ‖d‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (R + Rd) + (R + Rd) := by linarith
      _ = 2 * (R + Rd) := by ring
  rw [hid]
  calc |inner ℝ (a - b) ((a - d) + (b - d))|
      ≤ ‖a - b‖ * ‖(a - d) + (b - d)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖a - b‖ * (2 * (R + Rd)) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = 2 * (R + Rd) * ‖a - b‖ := by ring

/-- Parallelogram / Young bound `‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2` in a normed group. -/
theorem norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]

/-- Discrete Cauchy--Schwarz square-root bound on finite sets:
`∑ i ∈ s, ‖v i‖ ≤ Real.sqrt s.card * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2)`. -/
theorem sum_norm_le_sqrt_card_mul_sqrt_sum_sq {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) :
    (∑ i ∈ s, ‖v i‖) ≤ Real.sqrt s.card * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have hcs : (∑ i ∈ s, ‖v i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖v i‖)
    simpa using this
  have hnonneg : 0 ≤ ∑ i ∈ s, ‖v i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc ∑ i ∈ s, ‖v i‖
      = Real.sqrt ((∑ i ∈ s, ‖v i‖) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt s.card * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _

/-- Geometric tail sum bound `∑ j ∈ Finset.Ico m N, lam ^ (j + 1) ≤ lam ^ m * (lam / (1 - lam))`
for `0 < lam < 1` and `m ≤ N`. -/
theorem sum_Ico_pow_succ_le {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {m N : ℕ} (hmN : m ≤ N) :
    (∑ j ∈ Finset.Ico m N, lam ^ (j + 1)) ≤ lam ^ m * (lam / (1 - lam)) := by
  have hsub : 0 < 1 - lam := sub_pos.mpr hlam_lt
  have hshift :
      ∑ j ∈ Finset.Ico m N, lam ^ (j + 1) =
        lam ^ (m + 1) * ∑ r ∈ Finset.range (N - m), lam ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j hj ↦ j - m) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨m + r, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [← pow_add, show m + 1 + (j - m) = j + 1 by omega]
  rw [hshift, geom_sum_eq hlam_lt.ne]
  have hpow : 0 ≤ lam ^ (N - m) := pow_nonneg hlam_pos.le _
  have hfrac : (lam ^ (N - m) - 1) / (lam - 1) ≤ 1 / (1 - lam) := by
    have heq : (lam ^ (N - m) - 1) / (lam - 1) = (1 - lam ^ (N - m)) / (1 - lam) := by
      have hne1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam_lt.ne
      have hne2 : 1 - lam ≠ 0 := hsub.ne'
      field_simp
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) hsub.le
  calc lam ^ (m + 1) * ((lam ^ (N - m) - 1) / (lam - 1))
      ≤ lam ^ (m + 1) * (1 / (1 - lam)) :=
        mul_le_mul_of_nonneg_left hfrac (pow_nonneg hlam_pos.le _)
    _ = lam ^ m * (lam / (1 - lam)) := by rw [pow_succ]; ring

/-- Squared geometric tail sum bound
`∑ j ∈ Finset.Ico o N, lam ^ (2 * (j + 1)) ≤ lam ^ (2 * o) * (lam ^ 2 / (1 - lam ^ 2))`
for `0 < lam < 1` and `o ≤ N`. -/
theorem sum_Ico_pow_two_mul_succ_le {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {o N : ℕ} (hoN : o ≤ N) :
    (∑ j ∈ Finset.Ico o N, lam ^ (2 * (j + 1))) ≤
      lam ^ (2 * o) * (lam ^ 2 / (1 - lam ^ 2)) := by
  have hsq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
  have hsq_lt : lam ^ 2 < 1 := by nlinarith
  have hrewrite :
      ∑ j ∈ Finset.Ico o N, lam ^ (2 * (j + 1)) =
        ∑ j ∈ Finset.Ico o N, (lam ^ 2) ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul]
  rw [hrewrite, pow_mul]
  exact sum_Ico_pow_succ_le hsq_pos hsq_lt hoN

end QuadraticAndGeometric

/-! ### Contractive and expansive linear state-space witnesses -/

section Witnesses

/-- Scalar contractive linear state-space system `f h u = a * h + b * u`, `g h u = c * h` with
`0 < |a| < 1` and `c ≠ 0` is globally exponentially incrementally output stable with
`(|c|, |a|)`. -/
theorem scalarContractive_isExpOutputStable {a b c : ℝ}
    (ha_pos : 0 < |a|) (ha_lt : |a| < 1) (hc_ne : c ≠ 0) :
    IsExpOutputStable (fun h u : ℝ ↦ a * h + b * u) (fun h _ : ℝ ↦ c * h) |c| |a| := by
  let Lf : NNReal := ⟨|a|, abs_nonneg a⟩
  let Lg : NNReal := ⟨|c|, abs_nonneg c⟩
  have hf : ∀ u : ℝ, LipschitzWith Lf (fun h : ℝ ↦ a * h + b * u) := by
    intro u
    refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, show a * h₁ + b * u - (a * h₂ + b * u) = a * (h₁ - h₂) by ring,
      abs_mul]
    exact le_rfl
  have hg : ∀ u : ℝ, LipschitzWith Lg (fun h : ℝ ↦ c * h) := by
    intro u
    refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, show c * h₁ - c * h₂ = c * (h₁ - h₂) by ring, abs_mul]
    exact le_rfl
  exact isExpOutputStable_of_lipschitz (Lf := Lf) (Lg := Lg) ha_pos ha_lt (abs_pos.mpr hc_ne) hf hg

/-- Sharpness witness: the expansive scalar system `f h u = 2 * h`, `g h u = h` fails global
exponential incremental output stability for all `C, lam : ℝ`. -/
theorem exists_unstable_not_isExpOutputStable :
    ∀ C lam : ℝ, ¬ IsExpOutputStable (fun h _ : ℝ ↦ 2 * h) (fun h _ : ℝ ↦ h) C lam := by
  intro C lam hstab
  rcases hstab with ⟨hC, hlam_pos, hlam_lt, hbound⟩
  have hroll : ∀ k : ℕ,
      stateRollout (fun (_ : ℕ) (h _ : ℝ) ↦ 2 * h) (1 : ℝ) (fun _ ↦ 0) k = (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [stateRollout_succ, ih]; ring
  have hroll0 : ∀ k : ℕ,
      stateRollout (fun (_ : ℕ) (h _ : ℝ) ↦ 2 * h) (0 : ℝ) (fun _ ↦ 0) k = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [stateRollout_succ, ih]; ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hC) hlam_lt
  have hstep := hbound 1 0 (fun _ ↦ 0) k
  rw [feedthroughOutput_apply, feedthroughOutput_apply, hroll (k + 1), hroll0 (k + 1)] at hstep
  simp only [sub_zero, Real.norm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
    norm_one, mul_one] at hstep
  have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hpow_le : lam ^ (k + 1) ≤ lam ^ k :=
    pow_le_pow_of_le_one hlam_pos.le hlam_lt.le (Nat.le_succ k)
  have hcontra : C * lam ^ (k + 1) < 1 := by
    calc C * lam ^ (k + 1)
        ≤ C * lam ^ k := mul_le_mul_of_nonneg_left hpow_le hC.le
      _ < C * (1 / C) := mul_lt_mul_of_pos_left hk hC
      _ = 1 := mul_one_div_cancel hC.ne'
  linarith

end Witnesses

end Dynamics
