module

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.Delta2
public import PaperLib.Analysis.ValleePoussin.LambdaStatConv
public import PaperLib.Analysis.ValleePoussin.OrliczSpace

import Mathlib.Tactic.Positivity

/-!
# Statistical, Linear-Growth Orlicz, and Variable-Exponent Inclusions

This module establishes the main inclusion theorems and sharpness counterexamples for generalized
de la Vallée-Poussin Orlicz sequence spaces:
1. `[V, λ, M, 1] ⊆ S_λ` (`ValleePoussin.isLambdaStatConvergent_of_memVpOrliczConv_one`);
2. `PaperLib.MusielakOrliczSeq.OrliczFun.HasLinearUpperBound` (with convexity extension
   `forall_nonneg_le_mul`), the inclusion `[V, λ, id, p] ⊆ [V, λ, M, p]` (and `0`, `∞` variants)
   under `M.HasLinearUpperBound`, the witness `OrliczFun.linearFrac` (`t ↦ t ^ 2 / (t + 1)`)
   satisfying both `GlobalDelta2` and `HasLinearUpperBound`, and the separation witness showing
   `OrliczFun.power 2 le_rfl` satisfies `GlobalDelta2` yet fails `HasLinearUpperBound` and fails
   `[C, 1] ⊆ [C, 1, t²]`;
3. Variable-exponent inclusion `[V, λ, M, q] ⊆ [V, λ, M, p]` (and `0`, `∞` variants) whenever
   `0 < p k ≤ q k` and `BddAbove (Set.range fun k ↦ q k / p k)`, via splitting at `1` and
   Hölder's inequality (handling both `μ = 1` and `0 < μ < 1`).

## Main declarations

* `ValleePoussin.isLambdaStatConvergent_of_memVpOrliczConv_one`,
  `ValleePoussin.memLambdaStatConv_of_memVpOrliczConv_one`.
* `PaperLib.MusielakOrliczSeq.OrliczFun.HasLinearUpperBound`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.HasLinearUpperBound.forall_nonneg_le_mul`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.linearFrac`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.globalDelta2_linearFrac`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.hasLinearUpperBound_linearFrac`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.not_hasLinearUpperBound_power_two`.
* `ValleePoussin.memVpOrliczZero_of_power_one`, `ValleePoussin.memVpOrliczConv_of_power_one`,
  `ValleePoussin.memVpOrliczBounded_of_power_one`,
  `ValleePoussin.not_subset_vpOrlicz_cesaro_power_two`.
* `ValleePoussin.vpOrliczMean_le_add_rpow_of_le_exponent`,
  `ValleePoussin.memVpOrliczZero_of_le_exponent`, `ValleePoussin.memVpOrliczConv_of_le_exponent`,
  `ValleePoussin.memVpOrliczBounded_of_le_exponent`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

/-! ### Linear upper bound and `OrliczFun.linearFrac` -/

namespace PaperLib.MusielakOrliczSeq

namespace OrliczFun

/-- An Orlicz function `M` has a *linear upper bound* if `∃ C > 0, ∀ t ≥ 1, M t ≤ C * t`. -/
def HasLinearUpperBound (M : OrliczFun) : Prop :=
  ∃ C > (0 : ℝ), ∀ t ≥ (1 : ℝ), M t ≤ C * t

theorem hasLinearUpperBound_def (M : OrliczFun) :
    M.HasLinearUpperBound ↔ ∃ C > (0 : ℝ), ∀ t ≥ (1 : ℝ), M t ≤ C * t := Iff.rfl

@[simp, grind =] theorem hasLinearUpperBound_iff (M : OrliczFun) :
    M.HasLinearUpperBound ↔ ∃ C > (0 : ℝ), ∀ t ≥ (1 : ℝ), M t ≤ C * t := Iff.rfl

/-- By convexity (`M (t * 1) ≤ t * M 1` on `[0, 1]`), a linear upper bound on `[1, ∞)` extends
to all `t ≥ 0` with the same constant `C > 0`. -/
theorem HasLinearUpperBound.forall_nonneg_le_mul {M : OrliczFun} (hM : M.HasLinearUpperBound) :
    ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), M t ≤ C * t := by
  obtain ⟨C, hC_pos, hC⟩ := hM
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · exact hC t ht1
  · have hM1 : M 1 ≤ C := by simpa using hC 1 le_rfl
    have hmul := M.map_mul_le ht ht1.le zero_le_one
    rw [mul_one] at hmul
    exact hmul.trans ((mul_le_mul_of_nonneg_left hM1 ht).trans_eq (mul_comm _ _))

/-- The function `t ↦ t ^ 2 / (t + 1)` is a continuous convex Orlicz function on `[0, ∞)`. -/
theorem isOrliczFunction_linearFrac : IsOrliczFunction fun t : ℝ ↦ t ^ 2 / (t + 1) := by
  refine ⟨(continuousOn_id.pow 2).div (continuousOn_id.add continuousOn_const)
    fun t ht ↦ by simp only [Set.mem_Ici] at ht; linarith,
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩, by simp,
    fun t ht ↦ div_pos (sq_pos_of_pos ht) (by linarith)⟩
  have hx1 : (0 : ℝ) < x + 1 := by linarith [Set.mem_Ici.1 hx]
  have hy1 : (0 : ℝ) < y + 1 := by linarith [Set.mem_Ici.1 hy]
  have hx0 : 0 ≤ x := Set.mem_Ici.1 hx
  have hy0 : 0 ≤ y := Set.mem_Ici.1 hy
  have hxy1 : (0 : ℝ) < a * x + b * y + 1 := by positivity
  have hsplit : ∀ t : ℝ, t + 1 ≠ 0 → t ^ 2 / (t + 1) = t - 1 + (t + 1)⁻¹ := fun t ht ↦ by
    field_simp [ht]; ring
  have hinv_le : (a * x + b * y + 1)⁻¹ ≤ a * (x + 1)⁻¹ + b * (y + 1)⁻¹ := by
    have hcomb : a * x + b * y + 1 = a * (x + 1) + b * (y + 1) := by
      calc a * x + b * y + 1 = a * x + b * y + (a + b) := by rw [hab]
        _ = a * (x + 1) + b * (y + 1) := by ring
    have hdiff : (a * (x + 1) + b * (y + 1)) * (a * (x + 1)⁻¹ + b * (y + 1)⁻¹) - (a + b) ^ 2 =
        a * b * ((x - y) ^ 2 / ((x + 1) * (y + 1))) := by
      field_simp [hx1.ne', hy1.ne']; ring
    rw [hab, one_pow] at hdiff
    have hnn : 0 ≤ (a * (x + 1) + b * (y + 1)) * (a * (x + 1)⁻¹ + b * (y + 1)⁻¹) - 1 := by
      rw [hdiff]; positivity
    rw [← hcomb] at hnn
    exact (inv_le_iff_one_le_mul₀' hxy1).2 (by linarith)
  simp only [smul_eq_mul]
  rw [hsplit _ hxy1.ne', hsplit _ hx1.ne', hsplit _ hy1.ne']
  have haff : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
    calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
      _ = a * (x - 1) + b * (y - 1) := by ring
  linarith

/-- The Orlicz function `t ↦ t ^ 2 / (t + 1)` on `[0, ∞)`, satisfying both `GlobalDelta2` and
`HasLinearUpperBound`. -/
noncomputable def linearFrac : OrliczFun :=
  ofIsOrliczFunction (fun t : ℝ ↦ t ^ 2 / (t + 1)) isOrliczFunction_linearFrac

@[simp, grind =] theorem linearFrac_apply (t : ℝ) : linearFrac t = t ^ 2 / (t + 1) :=
  ofIsOrliczFunction_apply _ _ t

/-- `OrliczFun.linearFrac` satisfies `GlobalDelta2` with constant `η = 4`. -/
theorem globalDelta2_linearFrac : linearFrac.GlobalDelta2 := by
  refine ⟨4, by norm_num, fun t ht ↦ ?_⟩
  rw [linearFrac_apply, linearFrac_apply]
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have h2t1 : t + 1 ≤ 2 * t + 1 := by linarith
  calc (2 * t) ^ 2 / (2 * t + 1) = 4 * t ^ 2 / (2 * t + 1) := by ring
    _ ≤ 4 * t ^ 2 / (t + 1) := div_le_div_of_nonneg_left (by positivity) ht1 h2t1
    _ = 4 * (t ^ 2 / (t + 1)) := by ring

/-- `OrliczFun.linearFrac` satisfies `HasLinearUpperBound` with constant `C = 1`. -/
theorem hasLinearUpperBound_linearFrac : linearFrac.HasLinearUpperBound := by
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  rw [linearFrac_apply, one_mul]
  have hpos : (0 : ℝ) < t + 1 := by linarith
  exact (div_le_iff₀ hpos).2 (by nlinarith)

/-- `OrliczFun.power 2 (by norm_num)` satisfies `GlobalDelta2`. -/
theorem globalDelta2_power_two : (OrliczFun.power 2 (by norm_num)).GlobalDelta2 :=
  globalDelta2_power (by norm_num)

/-- `OrliczFun.power 2 (by norm_num)` fails `HasLinearUpperBound`. -/
theorem not_hasLinearUpperBound_power_two :
    ¬ (OrliczFun.power 2 (by norm_num)).HasLinearUpperBound := by
  rintro ⟨C, _, hC⟩
  set t : ℝ := max 1 (C + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htC : C + 1 ≤ t := le_max_right _ _
  have hle := hC t ht1
  simp only [power_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle
  nlinarith

end OrliczFun

end PaperLib.MusielakOrliczSeq

namespace ValleePoussin

/-! ### `[V, λ, M, 1] ⊆ S_λ` -/

section StatConvInclusion

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Statistical inclusion**: if `vpOrliczMean block lam M (fun _ ↦ 1) ρ (fun k ↦ x k - l) n → 0`
for some `ρ > 0`, then `x` is `λ`-statistically convergent to `l`. -/
theorem isLambdaStatConvergent_of_memVpOrliczConv_one {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) (M : PaperLib.MusielakOrliczSeq.OrliczFun) {x : ℕ → E} {l : E} {ρ : ℝ}
    (hρ : 0 < ρ)
    (ht : Tendsto (vpOrliczMean block lam M (fun _ ↦ 1) ρ fun k ↦ x k - l) atTop (𝓝 0)) :
    IsLambdaStatConvergent block lam x l := by
  classical
  intro ε hε
  have hM_pos : 0 < M (ε / ρ) := M.pos_of_pos (div_pos hε hρ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht.const_mul (M (ε / ρ))⁻¹)
    (fun n ↦ mul_nonneg (inv_nonneg.2 (hlam n)) (Nat.cast_nonneg _)) (fun n ↦ ?_)
  set A : Finset ℕ := (block n).filter fun k ↦ ε ≤ ‖x k - l‖
  have hA_le : (A.card : ℝ) * M (ε / ρ) ≤
      ∑ k ∈ block n, (M (‖x k - l‖ / ρ)) ^ (1 : ℝ) := by
    have hterm : ∀ k ∈ A, M (ε / ρ) ≤ (M (‖x k - l‖ / ρ)) ^ (1 : ℝ) := fun k hk ↦ by
      rw [Real.rpow_one]
      have hdiv : ε / ρ ≤ ‖x k - l‖ / ρ :=
        div_le_div_of_nonneg_right (Finset.mem_filter.1 hk).2 hρ.le
      exact M.monotoneOn (div_nonneg hε.le hρ.le) (div_nonneg (norm_nonneg _) hρ.le) hdiv
    have hsumA : (A.card : ℝ) * M (ε / ρ) ≤ ∑ k ∈ A, (M (‖x k - l‖ / ρ)) ^ (1 : ℝ) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    exact hsumA.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun k _ _ ↦ Real.rpow_nonneg (M.nonneg (div_nonneg (norm_nonneg _) hρ.le)) _)
  have hmean : (M (ε / ρ)) * ((lam n)⁻¹ * (A.card : ℝ)) ≤
      vpOrliczMean block lam M (fun _ ↦ 1) ρ (fun k ↦ x k - l) n := by
    rw [vpOrliczMean_def, mul_left_comm, mul_comm (M (ε / ρ)) (A.card : ℝ)]
    exact mul_le_mul_of_nonneg_left hA_le (inv_nonneg.2 (hlam n))
  have hdiv := mul_le_mul_of_nonneg_left hmean (inv_nonneg.2 hM_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hdiv

/-- Every sequence in `[V, λ, M, 1]` is `λ`-statistically convergent (`[V, λ, M, 1] ⊆ S_λ`). -/
theorem memLambdaStatConv_of_memVpOrliczConv_one {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} {x : ℕ → E}
    (hx : MemVpOrliczConv block lam M (fun _ ↦ 1) x) :
    MemLambdaStatConv block lam x := by
  obtain ⟨l, ρ, hρ, ht⟩ := hx
  exact ⟨l, isLambdaStatConvergent_of_memVpOrliczConv_one hlam M hρ ht⟩

end StatConvInclusion

/-! ### `[V, λ, id, p] ⊆ [V, λ, M, p]` under `HasLinearUpperBound` and separation witness -/

section LinearUpperBoundInclusion

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma vpOrliczMean_le_power_one_of_hasLinearUpperBound {block : ℕ → Finset ℕ}
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} {C : ℝ}
    (hC_pos : 0 < C) (hC : ∀ t ≥ (0 : ℝ), M t ≤ C * t) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    {ρ : ℝ} (hρ : 0 < ρ) (x : ℕ → E) (n : ℕ) :
    vpOrliczMean block lam M p (C * ρ) x n ≤
      vpOrliczMean block lam (PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) p ρ x n := by
  rw [vpOrliczMean_def, vpOrliczMean_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (inv_nonneg.2 (hlam n))
  have harg : 0 ≤ ‖x k‖ / (C * ρ) := div_nonneg (norm_nonneg _) (mul_pos hC_pos hρ).le
  have hM : M (‖x k‖ / (C * ρ)) ≤ ‖x k‖ / ρ := by
    refine (hC _ harg).trans_eq ?_
    field_simp [hC_pos.ne', hρ.ne']
  have hpow : (M (‖x k‖ / (C * ρ))) ^ (p k) ≤ (‖x k‖ / ρ) ^ (p k) :=
    Real.rpow_le_rpow (M.nonneg harg) hM (hp k).le
  simpa [PaperLib.MusielakOrliczSeq.OrliczFun.power_apply,
    div_nonneg (norm_nonneg _) hρ.le] using hpow

/-- Under `M.HasLinearUpperBound`, `[V, λ, id, p]₀ ⊆ [V, λ, M, p]₀`. -/
theorem memVpOrliczZero_of_power_one {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} (hM : M.HasLinearUpperBound)
    {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {x : ℕ → E}
    (hx : MemVpOrliczZero block lam (PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) p x) :
    MemVpOrliczZero block lam M p x := by
  obtain ⟨C, hC_pos, hC⟩ := hM.forall_nonneg_le_mul
  obtain ⟨ρ, hρ, ht⟩ := hx
  refine ⟨C * ρ, mul_pos hC_pos hρ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ht (fun n ↦ vpOrliczMean_nonneg (hlam n) block M p (mul_pos hC_pos hρ).le x)
    (fun n ↦ vpOrliczMean_le_power_one_of_hasLinearUpperBound hlam hC_pos hC hp hρ x n)⟩

/-- Under `M.HasLinearUpperBound`, `[V, λ, id, p] ⊆ [V, λ, M, p]`. -/
theorem memVpOrliczConv_of_power_one {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} (hM : M.HasLinearUpperBound)
    {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {x : ℕ → E}
    (hx : MemVpOrliczConv block lam (PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) p x) :
    MemVpOrliczConv block lam M p x := by
  obtain ⟨l, hl⟩ := hx
  exact ⟨l, memVpOrliczZero_of_power_one hlam hM hp hl⟩

/-- Under `M.HasLinearUpperBound`, `[V, λ, id, p]_∞ ⊆ [V, λ, M, p]_∞`. -/
theorem memVpOrliczBounded_of_power_one {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) {M : PaperLib.MusielakOrliczSeq.OrliczFun} (hM : M.HasLinearUpperBound)
    {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) {x : ℕ → E}
    (hx : MemVpOrliczBounded block lam (PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) p x) :
    MemVpOrliczBounded block lam M p x := by
  obtain ⟨C, hC_pos, hC⟩ := hM.forall_nonneg_le_mul
  obtain ⟨ρ, hρ, B, hB⟩ := hx
  refine ⟨C * ρ, mul_pos hC_pos hρ, B, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (vpOrliczMean_le_power_one_of_hasLinearUpperBound hlam hC_pos hC hp hρ x n).trans
    (hB ⟨n, rfl⟩)

/-- **Sharpness witness**: `[C, 1] ⊈ [C, 1, t²]`. Even though `M(t) = t²` satisfies
`GlobalDelta2`, the sequence `k ↦ 4 ^ m` at `k = 8 ^ m` (`0` otherwise) belongs to
`[C, 1, id, 1]₀ ⊆ [C, 1, id, 1]` yet fails `[C, 1, t², 1]_∞` (and hence `[C, 1, t², 1]`). -/
theorem not_subset_vpOrlicz_cesaro_power_two :
    let x : ℕ → ℝ := fun k ↦ if k = 8 ^ Nat.log 8 k then (4 : ℝ) ^ Nat.log 8 k else 0
    MemVpOrliczZero (vpBlock cesaroWeight) cesaroWeight
      (PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (fun _ ↦ 1) x ∧
      ¬ MemVpOrliczBounded (vpBlock cesaroWeight) cesaroWeight
        (PaperLib.MusielakOrliczSeq.OrliczFun.power 2 (by norm_num)) (fun _ ↦ 1) x := by
  intro x
  constructor
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 2))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨8 ^ M₀, fun n hn ↦ ?_⟩
    have hnn : 0 ≤ vpOrliczMean (vpBlock cesaroWeight) cesaroWeight
        (PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (fun _ ↦ 1) 1 x n :=
      vpOrliczMean_nonneg (isValleePoussinWeight_cesaroWeight.nonneg n) _ _ _ zero_le_one x
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    set m : ℕ := Nat.log 8 n
    have hm_ge : M₀ ≤ m := by
      have := Nat.log_mono_right (b := 8) hn
      rwa [Nat.log_pow (by norm_num : 1 < 8)] at this
    have hn_ge_pow : 8 ^ m ≤ n := Nat.pow_log_le_self 8 (by
      have : 1 ≤ 8 ^ M₀ := Nat.one_le_pow _ _ (by norm_num); omega)
    have hsum_le : ∑ k ∈ Finset.range (n + 1),
        ((PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (‖x k‖ / 1)) ^ (1 : ℝ) ≤
        ∑ j ∈ Finset.range (m + 1), (4 : ℝ) ^ j := by
      have hsub : (Finset.range (n + 1)).filter (fun k ↦ k = 8 ^ Nat.log 8 k) ⊆
          (Finset.range (m + 1)).image (fun j ↦ 8 ^ j) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk
        refine Finset.mem_image.2 ⟨Nat.log 8 k, Finset.mem_range.2 ?_, hk.2.symm⟩
        exact Nat.lt_succ_of_le (Nat.log_mono_right hk.1)
      have hterm_eq : ∀ k ∈ Finset.range (n + 1),
          ((PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (‖x k‖ / 1)) ^ (1 : ℝ) =
            if k = 8 ^ Nat.log 8 k then (4 : ℝ) ^ Nat.log 8 k else 0 := fun k _ ↦ by
        dsimp only [x]
        by_cases hk : k = 8 ^ Nat.log 8 k
        · rw [ite_eq_left hk, Real.norm_of_nonneg (by positivity), div_one,
            PaperLib.MusielakOrliczSeq.OrliczFun.power_apply, Real.rpow_one, Real.rpow_one]
        · rw [ite_eq_right hk]
          simp
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_filter]
      have hle_img : ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ k = 8 ^ Nat.log 8 k),
          (4 : ℝ) ^ Nat.log 8 k ≤
          ∑ k ∈ (Finset.range (m + 1)).image (fun j ↦ 8 ^ j), (4 : ℝ) ^ Nat.log 8 k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      refine hle_img.trans_eq ?_
      rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.pow_right_injective (by norm_num) hab)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.log_pow (by norm_num : 1 < 8)]
    have hgeom : ∑ j ∈ Finset.range (m + 1), (4 : ℝ) ^ j ≤ 2 * (4 : ℝ) ^ m := by
      have h1 : (∑ j ∈ Finset.range (m + 1), (4 : ℝ) ^ j) * (4 - 1) = (4 : ℝ) ^ (m + 1) - 1 :=
        geom_sum_mul (4 : ℝ) (m + 1)
      rw [show (4 - 1 : ℝ) = 3 by norm_num, mul_comm] at h1
      have h2 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ']
      have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
      linarith
    have hmean_le : vpOrliczMean (vpBlock cesaroWeight) cesaroWeight
        (PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (fun _ ↦ 1) 1 x n ≤
        2 * (1 / 2 : ℝ) ^ m := by
      rw [vpOrliczMean_def, vpBlock_cesaroWeight, cesaroWeight_apply]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_geR : (8 : ℝ) ^ m ≤ (n : ℝ) + 1 := by
        have : (8 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast hn_ge_pow
        linarith
      calc ((n : ℝ) + 1)⁻¹ *
            ∑ k ∈ Finset.range (n + 1),
              ((PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (‖x k‖ / 1)) ^ (1 : ℝ)
          ≤ ((n : ℝ) + 1)⁻¹ * (2 * (4 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans hgeom) (inv_nonneg.2 hn_pos.le)
        _ ≤ ((8 : ℝ) ^ m)⁻¹ * (2 * (4 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hn_geR) (by positivity)
        _ = 2 * ((4 : ℝ) / 8) ^ m := by rw [div_pow]; ring
        _ = 2 * (1 / 2 : ℝ) ^ m := by norm_num
    have hm_le : 2 * (1 / 2 : ℝ) ^ m ≤ 2 * (1 / 2 : ℝ) ^ M₀ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge)
        (by norm_num)
    linarith
  · rintro ⟨ρ, hρ, B, hB⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * ρ ^ 2 * max 1 B)
    have hbd := hB ⟨8 ^ M, rfl⟩
    rw [vpOrliczMean_def, vpBlock_cesaroWeight, cesaroWeight_apply] at hbd
    have hmem : 8 ^ M ∈ Finset.range (8 ^ M + 1) := Finset.mem_range.2 (Nat.lt_succ_self _)
    have hsingle :
        ((PaperLib.MusielakOrliczSeq.OrliczFun.power 2 (by norm_num)) (‖x (8 ^ M)‖ / ρ)) ^
          (1 : ℝ) ≤
        ∑ k ∈ Finset.range (8 ^ M + 1),
          ((PaperLib.MusielakOrliczSeq.OrliczFun.power 2 (by norm_num)) (‖x k‖ / ρ)) ^ (1 : ℝ) :=
      Finset.single_le_sum
        (fun _ _ ↦ Real.rpow_nonneg
          (PaperLib.MusielakOrliczSeq.OrliczFun.nonneg _ (div_nonneg (norm_nonneg _) hρ.le)) _)
        hmem
    have hval : x (8 ^ M) = (4 : ℝ) ^ M := by
      dsimp only [x]
      rw [Nat.log_pow (by norm_num : 1 < 8), ite_eq_left rfl]
    have hterm_eq :
        ((PaperLib.MusielakOrliczSeq.OrliczFun.power 2 (by norm_num)) (‖x (8 ^ M)‖ / ρ)) ^
          (1 : ℝ) = (16 : ℝ) ^ M / ρ ^ 2 := by
      rw [hval, Real.norm_of_nonneg (by positivity),
        PaperLib.MusielakOrliczSeq.OrliczFun.power_apply,
        Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        ← pow_mul, mul_comm M 2, pow_mul]
      norm_num
    have hlow : (2 : ℝ) ^ M / (2 * ρ ^ 2) ≤
        (((8 ^ M : ℕ) : ℝ) + 1)⁻¹ * ((16 : ℝ) ^ M / ρ ^ 2) := by
      have h8_le : ((8 ^ M : ℕ) : ℝ) + 1 ≤ 2 * (8 : ℝ) ^ M := by
        push_cast
        have : (1 : ℝ) ≤ (8 : ℝ) ^ M := one_le_pow₀ (by norm_num)
        linarith
      have hinv : (2 * (8 : ℝ) ^ M)⁻¹ ≤ (((8 ^ M : ℕ) : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) h8_le
      calc (2 : ℝ) ^ M / (2 * ρ ^ 2)
          = (2 * (8 : ℝ) ^ M)⁻¹ * ((16 : ℝ) ^ M / ρ ^ 2) := by
            have h16 : (16 : ℝ) ^ M = (2 : ℝ) ^ M * (8 : ℝ) ^ M := by
              rw [← mul_pow]; norm_num
            rw [h16]; field_simp [hρ.ne']
        _ ≤ (((8 ^ M : ℕ) : ℝ) + 1)⁻¹ * ((16 : ℝ) ^ M / ρ ^ 2) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
    have hmean_ge := mul_le_mul_of_nonneg_left (hterm_eq ▸ hsingle)
      (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ ((8 ^ M : ℕ) : ℝ) + 1))
    have h2M : (M : ℝ) < (2 : ℝ) ^ M := by
      exact_mod_cast Nat.lt_two_pow_self (n := M)
    have hB_le : (2 : ℝ) ^ M ≤ 2 * ρ ^ 2 * B := by
      have h1 : (2 : ℝ) ^ M / (2 * ρ ^ 2) ≤ B := hlow.trans (hmean_ge.trans hbd)
      exact (div_le_iff₀ (by positivity)).1 h1 |>.trans_eq (mul_comm _ _)
    have hlt : 2 * ρ ^ 2 * B < (M : ℝ) := by
      have : 2 * ρ ^ 2 * B ≤ 2 * ρ ^ 2 * max 1 B :=
        mul_le_mul_of_nonneg_left (le_max_right 1 B) (by positivity)
      linarith
    linarith

end LinearUpperBoundInclusion

/-! ### Variable-exponent inclusion `[V, λ, M, q] ⊆ [V, λ, M, p]` -/

section VariableExponentInclusion

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Pointwise mean bound for variable exponents: whenever `0 < p k ≤ q k`,
`BddAbove (Set.range fun k ↦ q k / p k)`, `0 ≤ lam n`, and `((block n).card : ℝ) ≤ lam n`,
we have `vpOrliczMean block lam M p ρ x n ≤ A + A ^ μ` with `μ = (sSup_k (q k / p k))⁻¹`. -/
theorem vpOrliczMean_le_add_rpow_of_le_exponent {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) (hcard : ∀ n, ((block n).card : ℝ) ≤ lam n)
    (M : PaperLib.MusielakOrliczSeq.OrliczFun) {p q : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hpq : ∀ k, p k ≤ q k) (hbdd : BddAbove (Set.range fun k ↦ q k / p k))
    {ρ : ℝ} (hρ : 0 < ρ) (x : ℕ → E) (n : ℕ) :
    vpOrliczMean block lam M p ρ x n ≤
      vpOrliczMean block lam M q ρ x n +
        (vpOrliczMean block lam M q ρ x n) ^ (1 / sSup (Set.range fun k ↦ q k / p k)) := by
  set R : ℝ := sSup (Set.range fun k ↦ q k / p k)
  have h1_le_ratio : ∀ k, 1 ≤ q k / p k := fun k ↦ (one_le_div (hp_pos k)).2 (hpq k)
  have hR1 : 1 ≤ R := (h1_le_ratio 0).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  set μ : ℝ := 1 / R
  have hμ_pos : 0 < μ := one_div_pos.2 hR_pos
  have hμ_le_one : μ ≤ 1 := div_le_one_of_le₀ hR1 hR_pos.le
  let t : ℕ → ℝ := fun k ↦ (M (‖x k‖ / ρ)) ^ (q k)
  let v : ℕ → ℝ := fun k ↦ if t k < 1 then t k else 0
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k ↦
    Real.rpow_nonneg (M.nonneg (div_nonneg (norm_nonneg _) hρ.le)) _
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k ↦ by
    dsimp only [v]; split_ifs with hlt <;> [exact ht_nonneg k; exact le_rfl]
  have hv_le_t : ∀ k, v k ≤ t k := fun k ↦ by
    dsimp only [v]; split_ifs with hlt <;> [exact le_rfl; exact ht_nonneg k]
  have hterm_le : ∀ k, (M (‖x k‖ / ρ)) ^ (p k) ≤ t k + (v k) ^ μ := fun k ↦ by
    have hq_pos : 0 < q k := (hp_pos k).trans_le (hpq k)
    have hμk_pos : 0 < p k / q k := div_pos (hp_pos k) hq_pos
    have hμk_le_one : p k / q k ≤ 1 := (div_le_one hq_pos).2 (hpq k)
    have hμ_le_μk : μ ≤ p k / q k := by
      have hle_R : q k / p k ≤ R := le_csSup hbdd ⟨k, rfl⟩
      calc μ = (R)⁻¹ := one_div R
        _ ≤ (q k / p k)⁻¹ := inv_anti₀ (zero_lt_one.trans_le (h1_le_ratio k)) hle_R
        _ = p k / q k := inv_div _ _
    have hpow_eq : (M (‖x k‖ / ρ)) ^ (p k) = (t k) ^ (p k / q k) := by
      dsimp only [t]
      rw [← Real.rpow_mul (M.nonneg (div_nonneg (norm_nonneg _) hρ.le)),
        mul_div_cancel₀ _ hq_pos.ne']
    rw [hpow_eq]
    by_cases h1 : 1 ≤ t k
    · have hu_le : (t k) ^ (p k / q k) ≤ t k := by
        calc (t k) ^ (p k / q k) ≤ (t k) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 hμk_le_one
          _ = t k := Real.rpow_one _
      linarith [Real.rpow_nonneg (hv_nonneg k) μ]
    · push Not at h1
      have hvk : v k = t k := ite_eq_left h1
      have hv_pow : (t k) ^ (p k / q k) ≤ (v k) ^ μ := by
        rw [hvk]
        exact Real.rpow_le_rpow_of_exponent_ge' (ht_nonneg k) h1.le hμ_pos.le hμ_le_μk
      linarith [ht_nonneg k]
  have hsum_le : vpOrliczMean block lam M p ρ x n ≤
      vpOrliczMean block lam M q ρ x n + (lam n)⁻¹ * ∑ k ∈ block n, (v k) ^ μ := by
    rw [vpOrliczMean_def, vpOrliczMean_def, ← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_le k)
      (inv_nonneg.2 (hlam n))
  have hv_sum_le : (lam n)⁻¹ * ∑ k ∈ block n, (v k) ^ μ ≤
      ((lam n)⁻¹ * ∑ k ∈ block n, v k) ^ μ := by
    rcases eq_or_lt_of_le (hlam n) with hlam0 | hlam_pos
    · simp [← hlam0, Real.zero_rpow hμ_pos.ne']
    · rcases eq_or_lt_of_le hμ_le_one with hμ1 | hμ_lt_one
      · simp [hμ1]
      · have h1_sub : 0 < 1 - μ := sub_pos.2 hμ_lt_one
        have hp_conj : (1 / μ).HolderConjugate (1 / (1 - μ)) := by
          rw [Real.holderConjugate_iff]
          refine ⟨(one_lt_div hμ_pos).2 hμ_lt_one, ?_⟩
          simp
        have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := block n)
          (f := fun k ↦ (v k) ^ μ) (g := fun _ ↦ (1 : ℝ)) hp_conj
          (fun k _ ↦ Real.rpow_nonneg (hv_nonneg k) μ) (fun _ _ ↦ zero_le_one)
        have hpow_f : ∑ k ∈ block n, ((v k) ^ μ) ^ μ⁻¹ = ∑ k ∈ block n, v k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← Real.rpow_mul (hv_nonneg k), mul_inv_cancel₀ hμ_pos.ne', Real.rpow_one]
        have hpow_g : (∑ _k ∈ block n, (1 : ℝ) ^ (1 - μ)⁻¹) ^ (1 - μ) =
            ((block n).card : ℝ) ^ (1 - μ) := by
          simp [Real.one_rpow]
        have hholder' : ∑ k ∈ block n, (v k) ^ μ ≤
            (∑ k ∈ block n, v k) ^ μ * ((block n).card : ℝ) ^ (1 - μ) := by
          simpa only [mul_one, one_div, inv_inv, hpow_f, hpow_g] using hholder
        have hlam_inv_split : (lam n)⁻¹ = (lam n)⁻¹ ^ μ * (lam n)⁻¹ ^ (1 - μ) := by
          rw [← Real.rpow_add (inv_pos.2 hlam_pos), add_sub_cancel, Real.rpow_one]
        have hmul_holder := mul_le_mul_of_nonneg_left hholder' (inv_nonneg.2 hlam_pos.le)
        calc (lam n)⁻¹ * ∑ k ∈ block n, (v k) ^ μ
            ≤ (lam n)⁻¹ * ((∑ k ∈ block n, v k) ^ μ * ((block n).card : ℝ) ^ (1 - μ)) :=
              hmul_holder
          _ = ((lam n)⁻¹ ^ μ * (∑ k ∈ block n, v k) ^ μ) *
                ((lam n)⁻¹ ^ (1 - μ) * ((block n).card : ℝ) ^ (1 - μ)) := by
              conv_lhs => rw [hlam_inv_split]
              ring
          _ = ((lam n)⁻¹ * ∑ k ∈ block n, v k) ^ μ *
                ((lam n)⁻¹ * ((block n).card : ℝ)) ^ (1 - μ) := by
              rw [← Real.mul_rpow (inv_nonneg.2 hlam_pos.le)
                (Finset.sum_nonneg fun k _ ↦ hv_nonneg k),
                ← Real.mul_rpow (inv_nonneg.2 hlam_pos.le) (Nat.cast_nonneg _)]
          _ ≤ ((lam n)⁻¹ * ∑ k ∈ block n, v k) ^ μ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_
                (Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hlam_pos.le)
                  (Finset.sum_nonneg fun k _ ↦ hv_nonneg k)) _)
              have hcard_le1 : (lam n)⁻¹ * ((block n).card : ℝ) ≤ 1 :=
                inv_mul_le_one_of_le₀ (hcard n) hlam_pos.le
              exact Real.rpow_le_one (mul_nonneg (inv_nonneg.2 hlam_pos.le) (Nat.cast_nonneg _))
                hcard_le1 h1_sub.le
          _ = ((lam n)⁻¹ * ∑ k ∈ block n, v k) ^ μ := mul_one _
  have hS_le_A : (lam n)⁻¹ * ∑ k ∈ block n, v k ≤ vpOrliczMean block lam M q ρ x n := by
    rw [vpOrliczMean_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hv_le_t k)
      (inv_nonneg.2 (hlam n))
  have hrpow_le : ((lam n)⁻¹ * ∑ k ∈ block n, v k) ^ μ ≤
      (vpOrliczMean block lam M q ρ x n) ^ μ :=
    Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 (hlam n))
      (Finset.sum_nonneg fun k _ ↦ hv_nonneg k)) hS_le_A hμ_pos.le
  exact hsum_le.trans (add_le_add le_rfl (hv_sum_le.trans hrpow_le))

/-- Variable-exponent inclusion `[V, λ, M, q]₀ ⊆ [V, λ, M, p]₀`. -/
theorem memVpOrliczZero_of_le_exponent {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) (hcard : ∀ n, ((block n).card : ℝ) ≤ lam n)
    {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p q : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hpq : ∀ k, p k ≤ q k) (hbdd : BddAbove (Set.range fun k ↦ q k / p k)) {x : ℕ → E}
    (hx : MemVpOrliczZero block lam M q x) : MemVpOrliczZero block lam M p x := by
  obtain ⟨ρ, hρ, ht⟩ := hx
  set μ : ℝ := 1 / sSup (Set.range fun k ↦ q k / p k)
  have hR_pos : 0 < sSup (Set.range fun k ↦ q k / p k) :=
    lt_of_lt_of_le zero_lt_one (((one_le_div (hp_pos 0)).2 (hpq 0)).trans
      (le_csSup hbdd ⟨0, rfl⟩))
  have hμ_pos : 0 < μ := one_div_pos.2 hR_pos
  have ht_rpow : Tendsto (fun n ↦ (vpOrliczMean block lam M q ρ x n) ^ μ) atTop (𝓝 0) := by
    have hcont := ((Real.continuous_rpow_const hμ_pos.le).tendsto 0).comp ht
    rwa [Real.zero_rpow hμ_pos.ne'] at hcont
  have ht_sum : Tendsto (fun n ↦ vpOrliczMean block lam M q ρ x n +
      (vpOrliczMean block lam M q ρ x n) ^ (1 / sSup (Set.range fun k ↦ q k / p k)))
      atTop (𝓝 0) := by
    simpa only [add_zero] using ht.add ht_rpow
  refine ⟨ρ, hρ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_sum
    (fun n ↦ vpOrliczMean_nonneg (hlam n) block M p hρ.le x)
    (fun n ↦ vpOrliczMean_le_add_rpow_of_le_exponent hlam hcard M hp_pos hpq hbdd hρ x n)⟩

/-- Variable-exponent inclusion `[V, λ, M, q] ⊆ [V, λ, M, p]`. -/
theorem memVpOrliczConv_of_le_exponent {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) (hcard : ∀ n, ((block n).card : ℝ) ≤ lam n)
    {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p q : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hpq : ∀ k, p k ≤ q k) (hbdd : BddAbove (Set.range fun k ↦ q k / p k)) {x : ℕ → E}
    (hx : MemVpOrliczConv block lam M q x) : MemVpOrliczConv block lam M p x := by
  obtain ⟨l, hl⟩ := hx
  exact ⟨l, memVpOrliczZero_of_le_exponent hlam hcard hp_pos hpq hbdd hl⟩

/-- Variable-exponent inclusion `[V, λ, M, q]_∞ ⊆ [V, λ, M, p]_∞`. -/
theorem memVpOrliczBounded_of_le_exponent {block : ℕ → Finset ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam n) (hcard : ∀ n, ((block n).card : ℝ) ≤ lam n)
    {M : PaperLib.MusielakOrliczSeq.OrliczFun} {p q : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hpq : ∀ k, p k ≤ q k) (hbdd : BddAbove (Set.range fun k ↦ q k / p k)) {x : ℕ → E}
    (hx : MemVpOrliczBounded block lam M q x) : MemVpOrliczBounded block lam M p x := by
  obtain ⟨ρ, hρ, B, hB⟩ := hx
  set μ : ℝ := 1 / sSup (Set.range fun k ↦ q k / p k)
  have hR_pos : 0 < sSup (Set.range fun k ↦ q k / p k) :=
    lt_of_lt_of_le zero_lt_one (((one_le_div (hp_pos 0)).2 (hpq 0)).trans
      (le_csSup hbdd ⟨0, rfl⟩))
  have hμ_pos : 0 < μ := one_div_pos.2 hR_pos
  refine ⟨ρ, hρ, max 0 B + (max 0 B) ^ μ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hle_B : vpOrliczMean block lam M q ρ x n ≤ max 0 B := (hB ⟨n, rfl⟩).trans (le_max_right _ _)
  have hrpow_B : (vpOrliczMean block lam M q ρ x n) ^ μ ≤ (max 0 B) ^ μ :=
    Real.rpow_le_rpow (vpOrliczMean_nonneg (hlam n) block M q hρ.le x) hle_B hμ_pos.le
  exact (vpOrliczMean_le_add_rpow_of_le_exponent hlam hcard M hp_pos hpq hbdd hρ x n).trans
    (add_le_add hle_B hrpow_B)

end VariableExponentInclusion

end ValleePoussin
