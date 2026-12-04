module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.FinCases

/-!
# Rio's $L^{2p}$ Moment Inequality and Discrete Power-Sum Bounds

This module proves Rio's (2000) $L^{2p}$ moment inequality under standard Lean axioms for
adapted sequences of real random variables (see also Melbourne 2009, p. 1738), both for
increasing filtrations and for reversed (antitone) filtrations, together with elementary discrete
power-sum estimates.

## Main results

- `PaperLib.ProbabilityTheory.pow_two_mul_sub_le`: tangent convexity inequality
  $a^{2p} - b^{2p} \le 2 p a^{2p - 1} (a - b)$ for $a, b \in \mathbb{R}$.
- `PaperLib.ProbabilityTheory.pow_sub_pow_eq_mul_sum`: factoring $a^{2p - 1} - b^{2p - 1}$ into
  $(a - b)$ times the homogeneous degree-$(2p - 2)$ polynomial sum.
- `PaperLib.ProbabilityTheory.abs_sum_pow_mul_pow_le`: bound on the homogeneous polynomial sum by
  $(2p - 1)(|a|^{2p - 2} + |b|^{2p - 2})$ for $1 \le p$.
- `PaperLib.ProbabilityTheory.sum_range_pow_mul_eq_sum_sub`: Abel summation by parts for partial
  sums $S_k = \sum_{i < k} Y_i$ against $(S_{k + 1})^{2p - 1}$ for $1 \le p$.
- `PaperLib.ProbabilityTheory.rio_moment_inequality`: Rio's $L^{2p}$ moment inequality for an
  increasing sequence of sub-$\sigma$-algebras.
- `PaperLib.ProbabilityTheory.rio_moment_inequality_antitone`: reversed-filtration (antitone) Rio
  $L^{2p}$ moment inequality on $\mathrm{Icc}\; 1\; N$.
- `PaperLib.ProbabilityTheory.sum_rpow_neg_le`: bound
  $1 + \sum_{k = 1}^{n - 1} k^{-\alpha} \le \frac{2}{1 - \alpha} n^{1 - \alpha}$ for
  $\alpha \in (0, 1)$ and $1 \le n$.
- `PaperLib.ProbabilityTheory.sum_rpow_pos_le`: bound $\sum_{n = 1}^N n^\gamma \le N^{\gamma + 1}$
  for $\gamma \ge 0$.

## References

- Emmanuel Rio, *Théorie asymptotique des processus aléatoires faiblement dépendants*,
  Mathématiques & Applications 31, Springer, Berlin, 2000.
- Ian Melbourne, *Large deviations for nonuniformly hyperbolic systems*,
  Trans. Amer. Math. Soc. 361 (2009), no. 4, 1731–1748, `doi:10.1090/S0002-9947-08-04520-0`.
-/

public section

open Filter Finset MeasureTheory Set _root_.ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Algebraic helpers and Abel summation by parts -/

section AlgebraicHelpers

/-- Tangent convexity inequality for even natural powers:
$a^{2p} - b^{2p} \le 2 p a^{2p - 1} (a - b)$ for all $a, b \in \mathbb{R}$ and
$p \in \mathbb{N}$. -/
theorem pow_two_mul_sub_le (p : ℕ) (a b : ℝ) :
    a ^ (2 * p) - b ^ (2 * p) ≤ (2 * p : ℝ) * a ^ (2 * p - 1) * (a - b) := by
  rcases p with _ | p
  · simp
  have hodd : Odd (2 * (p + 1) - 1) := ⟨p, by omega⟩
  have hmono : Monotone (fun x : ℝ ↦ x ^ (2 * (p + 1) - 1)) := hodd.strictMono_pow.monotone
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (2 * (p + 1)))
      (((2 * (p + 1) : ℕ) : ℝ) * x ^ (2 * (p + 1) - 1)) x :=
    fun x ↦ hasDerivAt_pow (2 * (p + 1)) x
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (2 * (p + 1)))
      (fun t : ℝ ↦ ((2 * (p + 1) : ℕ) : ℝ) * t ^ (2 * (p + 1) - 1)) hab
      (continuous_pow _).continuousOn (fun x _ ↦ hderiv x)
    have hca : a ^ (2 * (p + 1) - 1) ≤ c ^ (2 * (p + 1) - 1) := hmono hc.1.le
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
    have hmul : ((2 * (p + 1) : ℕ) : ℝ) * a ^ (2 * (p + 1) - 1) * (b - a) ≤
        b ^ (2 * (p + 1)) - a ^ (2 * (p + 1)) := by rw [← hslope]; gcongr
    push_cast at hmul ⊢; linarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (2 * (p + 1)))
      (fun t : ℝ ↦ ((2 * (p + 1) : ℕ) : ℝ) * t ^ (2 * (p + 1) - 1)) hba
      (continuous_pow _).continuousOn (fun x _ ↦ hderiv x)
    have hca : c ^ (2 * (p + 1) - 1) ≤ a ^ (2 * (p + 1) - 1) := hmono hc.2.le
    rw [eq_div_iff (sub_pos.mpr hba).ne'] at hslope
    have hmul : a ^ (2 * (p + 1)) - b ^ (2 * (p + 1)) ≤
        ((2 * (p + 1) : ℕ) : ℝ) * a ^ (2 * (p + 1) - 1) * (a - b) := by rw [← hslope]; gcongr
    push_cast at hmul ⊢; exact hmul

/-- Factoring $a^{2p - 1} - b^{2p - 1}$ into $(a - b)$ times the homogeneous degree-$(2p - 2)$
polynomial sum over `Finset.range (2 * p - 1)`. -/
theorem pow_sub_pow_eq_mul_sum (p : ℕ) (a b : ℝ) :
    a ^ (2 * p - 1) - b ^ (2 * p - 1) =
      (a - b) * ∑ r ∈ Finset.range (2 * p - 1), a ^ r * b ^ (2 * p - 2 - r) := by
  have h := ((Commute.all a b).mul_geom_sum₂ (2 * p - 1)).symm
  simpa only [show 2 * p - 1 - 1 = 2 * p - 2 by omega] using h

/-- Triangle-inequality bound on the homogeneous degree-$(2p - 2)$ cross-power sum in terms of
$|a|^{2p - 2} + |b|^{2p - 2}$, for $1 \le p$. -/
theorem abs_sum_pow_mul_pow_le {p : ℕ} (hp : 1 ≤ p) (a b : ℝ) :
    |∑ r ∈ Finset.range (2 * p - 1), a ^ r * b ^ (2 * p - 2 - r)| ≤
      (2 * (p : ℝ) - 1) * (|a| ^ (2 * p - 2) + |b| ^ (2 * p - 2)) := by
  have hterm : ∀ r ∈ Finset.range (2 * p - 1),
      |a ^ r * b ^ (2 * p - 2 - r)| ≤ |a| ^ (2 * p - 2) + |b| ^ (2 * p - 2) := by
    intro r hr
    have hr_le : r ≤ 2 * p - 2 := by rw [Finset.mem_range] at hr; omega
    have hexp : r + (2 * p - 2 - r) = 2 * p - 2 := by omega
    rw [abs_mul, abs_pow, abs_pow]
    rcases le_total |a| |b| with hab | hba
    · exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab r)
        (by positivity)).trans_eq (by rw [← pow_add, hexp])).trans
        (le_add_of_nonneg_left (by positivity))
    · exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hba _)
        (by positivity)).trans_eq (by rw [← pow_add, hexp])).trans
        (le_add_of_nonneg_right (by positivity))
  calc
    |∑ r ∈ Finset.range (2 * p - 1), a ^ r * b ^ (2 * p - 2 - r)|
        ≤ ∑ r ∈ Finset.range (2 * p - 1), |a ^ r * b ^ (2 * p - 2 - r)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range (2 * p - 1), (|a| ^ (2 * p - 2) + |b| ^ (2 * p - 2)) :=
        Finset.sum_le_sum hterm
    _ = (2 * (p : ℝ) - 1) * (|a| ^ (2 * p - 2) + |b| ^ (2 * p - 2)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ 2 * p)]
        push_cast; ring

/-- Abel summation by parts for partial sums $S_k = \sum_{i < k} Y_i$ against
$S_{k + 1}^{2p - 1}$, for $1 \le p$. -/
theorem sum_range_pow_mul_eq_sum_sub {p : ℕ} (hp : 1 ≤ p) (Y : ℕ → ℝ) (m : ℕ) :
    let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, Y i
    ∑ k ∈ Finset.range m, (S (k + 1)) ^ (2 * p - 1) * Y k =
      ∑ k ∈ Finset.range m,
        ((S (k + 1)) ^ (2 * p - 1) - (S k) ^ (2 * p - 1)) * (S m - S k) := by
  intro S
  have hS0 : S 0 = 0 := by simp [S]
  have htele1 :
      ∑ k ∈ Finset.range m, ((S (k + 1)) ^ (2 * p - 1) * S (k + 1) - (S k) ^ (2 * p - 1) * S k) =
        (S m) ^ (2 * p - 1) * S m := by
    rw [Finset.sum_range_sub (fun k ↦ (S k) ^ (2 * p - 1) * S k) m, hS0, mul_zero, sub_zero]
  have htele2 :
      ∑ k ∈ Finset.range m, ((S (k + 1)) ^ (2 * p - 1) - (S k) ^ (2 * p - 1)) =
        (S m) ^ (2 * p - 1) := by
    rw [Finset.sum_range_sub (fun k ↦ (S k) ^ (2 * p - 1)) m, hS0, zero_pow (by omega), sub_zero]
  have hL :
      ∑ k ∈ Finset.range m, (S (k + 1)) ^ (2 * p - 1) * Y k =
        ∑ k ∈ Finset.range m, (S (k + 1)) ^ (2 * p - 1) * S (k + 1) -
          ∑ k ∈ Finset.range m, (S (k + 1)) ^ (2 * p - 1) * S k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show Y k = S (k + 1) - S k by simp [S, Finset.sum_range_succ], mul_sub]
  have hR :
      ∑ k ∈ Finset.range m, ((S (k + 1)) ^ (2 * p - 1) - (S k) ^ (2 * p - 1)) * (S m - S k) =
        (S m) ^ (2 * p - 1) * S m -
          ∑ k ∈ Finset.range m, (S (k + 1)) ^ (2 * p - 1) * S k +
          ∑ k ∈ Finset.range m, (S k) ^ (2 * p - 1) * S k := by
    have hsplit : ∑ k ∈ Finset.range m,
        ((S (k + 1)) ^ (2 * p - 1) - (S k) ^ (2 * p - 1)) * (S m - S k) =
        (∑ k ∈ Finset.range m, ((S (k + 1)) ^ (2 * p - 1) - (S k) ^ (2 * p - 1))) * S m -
          (∑ k ∈ Finset.range m, (S (k + 1)) ^ (2 * p - 1) * S k -
            ∑ k ∈ Finset.range m, (S k) ^ (2 * p - 1) * S k) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, htele2]; ring
  rw [hL, hR, ← htele1, Finset.sum_sub_distrib]; ring

end AlgebraicHelpers

/-! ### Rio's $L^{2p}$ moment inequalities -/

section RioInequality

private lemma holderConjugate_div {p : ℕ} (hp : 2 ≤ p) :
    ((p : ℝ) / ((p : ℝ) - 1)).HolderConjugate (p : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [Real.holderConjugate_iff]
  refine ⟨(one_lt_div (sub_pos.mpr hp1)).mpr (by linarith), ?_⟩
  field_simp [hp1.ne', (sub_pos.mpr hp1).ne']; ring

private lemma memLp_abs_pow_of_memLp_two_mul {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℕ} (hp : 2 ≤ p) {f : Ω → ℝ}
    (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) :
    MemLp (fun ω ↦ |f ω| ^ (2 * p - 2)) (ENNReal.ofReal ((p : ℝ) / ((p : ℝ) - 1))) μ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq_pos : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) (sub_pos.mpr hp1)
  have hmeas : AEStronglyMeasurable (fun ω ↦ |f ω| ^ (2 * p - 2)) μ :=
    ((hf.aestronglyMeasurable.norm).pow (2 * p - 2)).congr (.of_forall fun ω ↦ by
      simp [Real.norm_eq_abs])
  rw [← integrable_norm_rpow_iff hmeas (by simp [hq_pos]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq_pos.le]
  refine (hf.integrable_norm_pow (by omega)).congr (.of_forall fun ω ↦ ?_)
  have hexp : ((2 * p - 2 : ℕ) : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) = (2 * p : ℕ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * p)]; push_cast; field_simp [(sub_pos.mpr hp1).ne']
  dsimp only; symm
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _),
    ← Real.rpow_natCast |f ω| (2 * p - 2), ← Real.rpow_mul (abs_nonneg _), hexp,
    Real.rpow_natCast, Real.norm_eq_abs]

private lemma memLp_W_of_bound {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℕ} (hp : 2 ≤ p) {W_k S_k S_k1 : Ω → ℝ}
    (hW_sm : StronglyMeasurable[m] W_k) (hSk_mem : MemLp S_k ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hSk1_mem : MemLp S_k1 ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hW_bound : ∀ ω, |W_k ω| ≤
      (2 * (p : ℝ) - 1) * (|S_k1 ω| ^ (2 * p - 2) + |S_k ω| ^ (2 * p - 2))) :
    MemLp W_k (ENNReal.ofReal ((p : ℝ) / ((p : ℝ) - 1))) μ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hsum_lp := ((memLp_abs_pow_of_memLp_two_mul hp hSk1_mem).add
    (memLp_abs_pow_of_memLp_two_mul hp hSk_mem)).const_mul (2 * (p : ℝ) - 1)
  refine MemLp.of_le_mul hsum_lp (c := 1) hW_sm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have h_nn : 0 ≤ (2 * (p : ℝ) - 1) * (|S_k1 ω| ^ (2 * p - 2) + |S_k ω| ^ (2 * p - 2)) :=
    mul_nonneg (by linarith) (add_nonneg (by positivity) (by positivity))
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [Pi.add_apply]; rw [abs_of_nonneg h_nn]; exact hW_bound ω

private lemma integral_mul_abs_pow_q_le {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℕ} (hp : 2 ≤ p) {f g : Ω → ℝ}
    (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) μ) :
    (∫ ω, (|f ω| ^ (2 * p - 2) + |g ω| ^ (2 * p - 2)) ^ ((p : ℝ) / ((p : ℝ) - 1)) ∂μ) ^
        (((p : ℝ) - 1) / (p : ℝ)) ≤
      (∫ ω, |f ω| ^ (2 * p) ∂μ) ^ (((p : ℝ) - 1) / (p : ℝ)) +
        (∫ ω, |g ω| ^ (2 * p) ∂μ) ^ (((p : ℝ) - 1) / (p : ℝ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  set q : ℝ := (p : ℝ) / ((p : ℝ) - 1)
  have hq_pos : 0 < q := div_pos (by linarith) (sub_pos.mpr hp1)
  have hq_ge : (1 : ℝ) ≤ q := (le_div_iff₀ (sub_pos.mpr hp1)).mpr (by linarith)
  have hq_inv : 1 / q = ((p : ℝ) - 1) / (p : ℝ) := by dsimp [q]; rw [one_div_div]
  have hf_lp := memLp_abs_pow_of_memLp_two_mul hp hf
  have hg_lp := memLp_abs_pow_of_memLp_two_mul hp hg
  have htri_real :
      (eLpNorm ((fun ω ↦ |f ω| ^ (2 * p - 2)) + (fun ω ↦ |g ω| ^ (2 * p - 2)))
        (ENNReal.ofReal q) μ).toReal ≤
      (eLpNorm (fun ω ↦ |f ω| ^ (2 * p - 2)) (ENNReal.ofReal q) μ).toReal +
        (eLpNorm (fun ω ↦ |g ω| ^ (2 * p - 2)) (ENNReal.ofReal q) μ).toReal := by
    rw [← ENNReal.toReal_add hf_lp.eLpNorm_ne_top hg_lp.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_lp.eLpNorm_ne_top, hg_lp.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (by simpa [ENNReal.one_le_ofReal] using hq_ge))
  have h_eLp : ∀ (u : Ω → ℝ), MemLp u (ENNReal.ofReal q) μ → (∀ ω, 0 ≤ u ω) →
      (eLpNorm u (ENNReal.ofReal q) μ).toReal = (∫ ω, u ω ^ q ∂μ) ^ (1 / q) := by
    intro u hu hu_nn
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hq_pos]) ENNReal.ofReal_ne_top
      hu.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ Real.rpow_nonneg (hu_nn ω) _)]
    · rw [ENNReal.toReal_rpow]; congr 2; refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nn ω),
        ENNReal.ofReal_rpow_of_nonneg (hu_nn ω) hq_pos.le]
    · exact (hu.aestronglyMeasurable.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
  rw [h_eLp _ (hf_lp.add hg_lp) (fun ω ↦ add_nonneg (by positivity) (by positivity)),
    h_eLp _ hf_lp (fun ω ↦ by positivity), h_eLp _ hg_lp (fun ω ↦ by positivity), hq_inv]
    at htri_real
  have hexp : ((2 * p - 2 : ℕ) : ℝ) * q = (2 * p : ℕ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * p)]; dsimp [q]; push_cast
    field_simp [(sub_pos.mpr hp1).ne']
  have hconv : ∀ (u : Ω → ℝ),
      (∫ ω, (|u ω| ^ (2 * p - 2)) ^ q ∂μ) = ∫ ω, |u ω| ^ (2 * p) ∂μ := fun u ↦
    integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only
      rw [← Real.rpow_natCast |u ω| (2 * p - 2), ← Real.rpow_mul (abs_nonneg _), hexp,
        Real.rpow_natCast])
  simpa only [Pi.add_apply, hconv f, hconv g] using htri_real

private lemma holderTriple_two_mul_self (p : ℕ) :
    ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
  constructor
  have h2p : ((2 * p : ℕ) : ℝ≥0∞) = 2 * (p : ℝ≥0∞) := by push_cast; rfl
  rw [h2p, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma rio_pointwise_bound {Ω : Type*} (Y : ℕ → Ω → ℝ) {p : ℕ} (hp : 1 ≤ p)
    (m' : ℕ) (ω : Ω) :
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, Y i ω
    let W : ℕ → Ω → ℝ := fun k ω ↦
      ∑ r ∈ Finset.range (2 * p - 1), (S (k + 1) ω) ^ r * (S k ω) ^ (2 * p - 2 - r)
    |S m' ω| ^ (2 * p) ≤
      (2 * (p : ℝ)) * ∑ k ∈ Finset.range m', (W k ω * Y k ω) * (S m' ω - S k ω) := by
  intro S W
  have htele : |S m' ω| ^ (2 * p) =
      ∑ k ∈ Finset.range m', ((S (k + 1) ω) ^ (2 * p) - (S k ω) ^ (2 * p)) := by
    rw [pow_mul, sq_abs, ← pow_mul, Finset.sum_range_sub (fun k ↦ (S k ω) ^ (2 * p)) m']
    simp [S, zero_pow (by omega : 2 * p ≠ 0)]
  have hconv : |S m' ω| ^ (2 * p) ≤
      (2 * (p : ℝ)) * ∑ k ∈ Finset.range m', (S (k + 1) ω) ^ (2 * p - 1) * Y k ω := by
    rw [htele, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show Y k ω = S (k + 1) ω - S k ω by simp [S, Finset.sum_range_succ], ← mul_assoc]
    exact pow_two_mul_sub_le p (S (k + 1) ω) (S k ω)
  refine hconv.trans_eq ?_; congr 1
  have habel := sum_range_pow_mul_eq_sum_sub hp (fun i ↦ Y i ω) m'
  dsimp only at habel
  change ∑ k ∈ Finset.range m', (S (k + 1) ω) ^ (2 * p - 1) * Y k ω = _ at habel
  rw [habel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_sub_pow_eq_mul_sum p (S (k + 1) ω) (S k ω),
    ← show Y k ω = S (k + 1) ω - S k ω by simp [S, Finset.sum_range_succ]]
  change (Y k ω * W k ω) * (S m' ω - S k ω) = (W k ω * Y k ω) * (S m' ω - S k ω)
  rw [mul_comm (Y k ω) (W k ω)]

private lemma rio_term_integrable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℕ} (hp : 1 ≤ p) {Y_k S_k S_k1 W_k u : Ω → ℝ}
    (hW_sm : StronglyMeasurable[m] W_k) (hY_mem : MemLp Y_k ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hSk_mem : MemLp S_k ((2 * p : ℕ) : ℝ≥0∞) μ) (hSk1_mem : MemLp S_k1 ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hu_mem : MemLp u ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hW_bound : ∀ ω, |W_k ω| ≤
      (2 * (p : ℝ) - 1) * (|S_k1 ω| ^ (2 * p - 2) + |S_k ω| ^ (2 * p - 2)))
    (hW1 : p = 1 → W_k = fun _ ↦ 1) :
    Integrable (fun ω ↦ (W_k ω * Y_k ω) * u ω) μ := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [hW1 rfl]; simp only [one_mul]
    have : ENNReal.HolderTriple ((2 * 1 : ℕ) : ℝ≥0∞) ((2 * 1 : ℕ) : ℝ≥0∞) 1 := by
      simpa using holderTriple_two_mul_self 1
    exact hY_mem.integrable_mul hu_mem
  · have hp_ge2 : 2 ≤ p := by omega
    have hYu_lp : MemLp (fun ω ↦ Y_k ω * u ω) (ENNReal.ofReal (p : ℝ)) μ := by
      have := holderTriple_two_mul_self p
      rw [ENNReal.ofReal_natCast]; exact hY_mem.mul hu_mem
    have : ENNReal.HolderTriple (ENNReal.ofReal ((p : ℝ) / ((p : ℝ) - 1)))
        (ENNReal.ofReal (p : ℝ)) 1 := (holderConjugate_div hp_ge2).ennrealOfReal
    exact ((memLp_W_of_bound hp_ge2 hW_sm hSk_mem hSk1_mem hW_bound).integrable_mul
      hYu_lp).congr (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)

private lemma rio_holder_step {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℕ} (hp : 1 ≤ p) {W_k Z_k S_k S_k1 : Ω → ℝ} {M b_k : ℝ}
    (hM_nonneg : 0 ≤ M) (hb_nonneg : 0 ≤ b_k)
    (hW_sm : StronglyMeasurable[m] W_k)
    (hSk_mem : MemLp S_k ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hSk1_mem : MemLp S_k1 ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hZ_mem : MemLp Z_k (p : ℝ≥0∞) μ)
    (hM_k : ∫ ω, |S_k ω| ^ (2 * p) ∂μ ≤ M)
    (hM_k1 : ∫ ω, |S_k1 ω| ^ (2 * p) ∂μ ≤ M)
    (hZ_bound : (∫ ω, |Z_k ω| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ b_k)
    (hW_bound : ∀ ω, |W_k ω| ≤
      (2 * (p : ℝ) - 1) * (|S_k1 ω| ^ (2 * p - 2) + |S_k ω| ^ (2 * p - 2)))
    (hW1 : p = 1 → ∀ ω, W_k ω = 1) :
    ∫ ω, |W_k ω * Z_k ω| ∂μ ≤
      2 * (2 * (p : ℝ) - 1) * M ^ (((p : ℝ) - 1) / (p : ℝ)) * b_k := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have h_eq : ∫ ω, |W_k ω * Z_k ω| ∂μ = ∫ ω, |Z_k ω| ∂μ := by simp_rw [hW1 rfl, one_mul]
    have hZ1 : ∫ ω, |Z_k ω| ∂μ ≤ b_k := by simpa using hZ_bound
    have h_rhs : 2 * (2 * ((1 : ℕ) : ℝ) - 1) * M ^ ((((1 : ℕ) : ℝ) - 1) / ((1 : ℕ) : ℝ)) * b_k =
        2 * b_k := by norm_num
    rw [h_eq, h_rhs]; linarith
  · have hp_ge2 : 2 ≤ p := by omega
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp2
    set q : ℝ := (p : ℝ) / ((p : ℝ) - 1)
    have hq_conj : q.HolderConjugate (p : ℝ) := holderConjugate_div hp_ge2
    have hq_inv : 1 / q = ((p : ℝ) - 1) / (p : ℝ) := by dsimp [q]; rw [one_div_div]
    have hW_lp := memLp_W_of_bound hp_ge2 hW_sm hSk_mem hSk1_mem hW_bound
    have hZ_lp : MemLp Z_k (ENNReal.ofReal (p : ℝ)) μ := by
      simpa [ENNReal.ofReal_natCast] using hZ_mem
    have hholder := integral_mul_norm_le_Lp_mul_Lq hq_conj hW_lp hZ_lp
    have h_lhs : ∫ ω, |W_k ω * Z_k ω| ∂μ = ∫ ω, ‖W_k ω‖ * ‖Z_k ω‖ ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ by simp [abs_mul])
    have h_int_W : (∫ ω, ‖W_k ω‖ ^ q ∂μ) ^ (1 / q) ≤
        (2 * (p : ℝ) - 1) *
          ((∫ ω, |S_k1 ω| ^ (2 * p) ∂μ) ^ (((p : ℝ) - 1) / (p : ℝ)) +
            (∫ ω, |S_k ω| ^ (2 * p) ∂μ) ^ (((p : ℝ) - 1) / (p : ℝ))) := by
      have h1 : ∫ ω, ‖W_k ω‖ ^ q ∂μ ≤ (2 * (p : ℝ) - 1) ^ q *
          ∫ ω, (|S_k1 ω| ^ (2 * p - 2) + |S_k ω| ^ (2 * p - 2)) ^ q ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono
          ((hW_lp.integrable_norm_rpow (ne_of_gt (ENNReal.ofReal_pos.mpr hq_conj.pos))
            ENNReal.ofReal_ne_top).congr (.of_forall fun ω ↦ by
              rw [ENNReal.toReal_ofReal hq_conj.nonneg])) ?_ fun ω ↦ ?_
        · refine (((memLp_abs_pow_of_memLp_two_mul hp_ge2 hSk1_mem).add
              (memLp_abs_pow_of_memLp_two_mul hp_ge2 hSk_mem)).integrable_norm_rpow
              (ne_of_gt (ENNReal.ofReal_pos.mpr hq_conj.pos)) ENNReal.ofReal_ne_top
              |>.const_mul ((2 * (p : ℝ) - 1) ^ q)).congr (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal hq_conj.nonneg, Pi.add_apply, Real.norm_eq_abs,
            abs_of_nonneg (add_nonneg (by positivity) (by positivity))]
        · refine (Real.rpow_le_rpow (norm_nonneg _)
            (by rw [Real.norm_eq_abs]; exact hW_bound ω) hq_conj.nonneg).trans_eq
            (Real.mul_rpow (by linarith [hp1]) (add_nonneg (by positivity) (by positivity)))
      have h2 : (∫ ω, ‖W_k ω‖ ^ q ∂μ) ^ (1 / q) ≤ (2 * (p : ℝ) - 1) *
          (∫ ω, (|S_k1 ω| ^ (2 * p - 2) + |S_k ω| ^ (2 * p - 2)) ^ q ∂μ) ^ (1 / q) := by
        refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          h1 (by positivity)).trans_eq ?_
        rw [Real.mul_rpow (Real.rpow_nonneg (by linarith [hp1]) _) (integral_nonneg fun _ ↦
            Real.rpow_nonneg (add_nonneg (by positivity) (by positivity)) _),
          ← Real.rpow_mul (by linarith [hp1]), one_div, mul_inv_cancel₀ hq_conj.pos.ne',
          Real.rpow_one]
      refine h2.trans ?_; rw [hq_inv]
      exact mul_le_mul_of_nonneg_left (integral_mul_abs_pow_q_le hp_ge2 hSk1_mem hSk_mem)
        (by linarith [hp1])
    have h_M_sum :
        (∫ ω, |S_k1 ω| ^ (2 * p) ∂μ) ^ (((p : ℝ) - 1) / (p : ℝ)) +
          (∫ ω, |S_k ω| ^ (2 * p) ∂μ) ^ (((p : ℝ) - 1) / (p : ℝ)) ≤
            2 * M ^ (((p : ℝ) - 1) / (p : ℝ)) := by
      have hexp_nn : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) :=
        div_nonneg (sub_nonneg.mpr hp1.le) (by positivity)
      have hM1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
        hM_k1 hexp_nn
      have hM0 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
        hM_k hexp_nn
      linarith
    have h_Z_p : (∫ ω, ‖Z_k ω‖ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) ≤ b_k := by
      simpa [Real.norm_eq_abs, Real.rpow_natCast] using hZ_bound
    rw [h_lhs]
    refine hholder.trans ((mul_le_mul
      (h_int_W.trans (mul_le_mul_of_nonneg_left h_M_sum (by linarith [hp1]))) h_Z_p
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
      (mul_nonneg (by linarith [hp1])
        (mul_nonneg zero_le_two (Real.rpow_nonneg hM_nonneg _)))).trans_eq (by ring))

/-- Rio's $L^{2p}$ moment inequality for an increasing filtration:
if $Y_0, \dots, Y_{N - 1}$ are adapted to an increasing sequence of sub-$\sigma$-algebras
$\mathcal{G}_k \le m$ on a probability space $(\Omega, m, \mu)$ with $Y_k \in L^{2p}(\mu)$, and
$b_k \ge 0$ dominates $\|Y_k \, \mu[\sum_{r = k}^m Y_r \mid \mathcal{G}_k]\|_{L^p}$ for all
$k \le m < N$, then
$$\int_\Omega \Bigl|\sum_{k < N} Y_k\Bigr|^{2p}\,d\mu \le
  (4 p (2p - 1))^p \Bigl(\sum_{k < N} b_k\Bigr)^p.$$ -/
theorem rio_moment_inequality {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : ℕ → MeasurableSpace Ω}
    (h𝒢_le : ∀ k, 𝒢 k ≤ m) (h𝒢_mono : Monotone 𝒢)
    {Y : ℕ → Ω → ℝ} {p N : ℕ} (hp : 1 ≤ p)
    (hY_meas : ∀ k < N, StronglyMeasurable[𝒢 k] (Y k))
    (hY_mem : ∀ k < N, MemLp (Y k) ((2 * p : ℕ) : ℝ≥0∞) μ)
    {b : ℕ → ℝ} (hb_nonneg : ∀ k < N, 0 ≤ b k)
    (hb : ∀ k < N, ∀ m', k ≤ m' → m' < N →
      (∫ ω, |Y k ω * μ[∑ r ∈ Finset.Icc k m', Y r | 𝒢 k] ω| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ b k) :
    ∫ ω, |∑ k ∈ Finset.range N, Y k ω| ^ (2 * p) ∂μ ≤
      (4 * (p : ℝ) * (2 * (p : ℝ) - 1)) ^ p * (∑ k ∈ Finset.range N, b k) ^ p := by
  let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, Y i ω
  have hS_sm : ∀ j ≤ N, ∀ k, j ≤ k → StronglyMeasurable[𝒢 k] (S j) := fun j hjN k hjk ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range j) fun i hi ↦
      (hY_meas i ((Finset.mem_range.mp hi).trans_le hjN)).mono
        (h𝒢_mono ((Finset.mem_range.mp hi).le.trans hjk))
  have hS_mem : ∀ j ≤ N, MemLp (S j) ((2 * p : ℕ) : ℝ≥0∞) μ := fun j hjN ↦ by
    have hsum : MemLp (∑ i ∈ Finset.range j, Y i) ((2 * p : ℕ) : ℝ≥0∞) μ :=
      Finset.sum_induction Y (fun f ↦ MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ)
        (fun _ _ hf hg ↦ hf.add hg) MemLp.zero fun i hi ↦
        hY_mem i ((Finset.mem_range.mp hi).trans_le hjN)
    exact hsum.ae_eq (.of_forall fun ω ↦ by rw [Finset.sum_apply])
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun j ↦ ∫ ω, |S j ω| ^ (2 * p) ∂μ
  have hM_ge : ∀ j ≤ N, ∫ ω, |S j ω| ^ (2 * p) ∂μ ≤ M := fun j hjN ↦
    Finset.le_sup' (fun j ↦ ∫ ω, |S j ω| ^ (2 * p) ∂μ)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjN))
  have hM_nonneg : 0 ≤ M :=
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _).trans (hM_ge 0 (Nat.zero_le N))
  have h_step_bound : ∀ m' ≤ N, ∫ ω, |S m' ω| ^ (2 * p) ∂μ ≤
      4 * (p : ℝ) * (2 * (p : ℝ) - 1) * M ^ (((p : ℝ) - 1) / (p : ℝ)) *
        ∑ k ∈ Finset.range N, b k := by
    intro m' hm'N
    let W : ℕ → Ω → ℝ := fun k ω ↦
      ∑ r ∈ Finset.range (2 * p - 1), (S (k + 1) ω) ^ r * (S k ω) ^ (2 * p - 2 - r)
    have hW_sm : ∀ k < m', StronglyMeasurable[𝒢 k] (W k) := fun k hk ↦ by
      have hsucc : StronglyMeasurable[𝒢 k] (S (k + 1)) := by
        rw [show S (k + 1) = fun ω ↦ S k ω + Y k ω by ext ω; simp [S, Finset.sum_range_succ]]
        exact (hS_sm k (hk.le.trans hm'N) k le_rfl).add (hY_meas k (hk.trans_le hm'N))
      exact Finset.stronglyMeasurable_fun_sum _ fun r _ ↦
        (hsucc.pow r).mul ((hS_sm k (hk.le.trans hm'N) k le_rfl).pow _)
    have h_term_int : ∀ k < m', Integrable (fun ω ↦ (W k ω * Y k ω) * (S m' ω - S k ω)) μ :=
      fun k hk ↦ rio_term_integrable hp ((hW_sm k hk).mono (h𝒢_le k))
        (hY_mem k (hk.trans_le hm'N)) (hS_mem k (hk.le.trans hm'N))
        (hS_mem (k + 1) (hk.trans_le hm'N)) ((hS_mem m' hm'N).sub (hS_mem k (hk.le.trans hm'N)))
        (fun ω ↦ abs_sum_pow_mul_pow_le hp (S (k + 1) ω) (S k ω))
        (fun hp1 ↦ by ext ω; simp [W, hp1])
    have h_term_bound : ∀ k < m', ∫ ω, (W k ω * Y k ω) * (S m' ω - S k ω) ∂μ ≤
        2 * (2 * (p : ℝ) - 1) * M ^ (((p : ℝ) - 1) / (p : ℝ)) * b k := by
      intro k hk
      have hkN : k < N := hk.trans_le hm'N
      have hSkm_mem : MemLp (fun ω ↦ S m' ω - S k ω) ((2 * p : ℕ) : ℝ≥0∞) μ :=
        (hS_mem m' hm'N).sub (hS_mem k (hk.le.trans hm'N))
      have hpull := condExp_mul_of_stronglyMeasurable_left ((hW_sm k hk).mul (hY_meas k hkN))
        (h_term_int k hk) (hSkm_mem.integrable (by exact_mod_cast (by omega : 1 ≤ 2 * p)))
      have hcond_eq : ∫ ω, (W k ω * Y k ω) * (S m' ω - S k ω) ∂μ =
          ∫ ω, W k ω * (Y k ω * μ[fun ω' ↦ S m' ω' - S k ω' | 𝒢 k] ω) ∂μ :=
        (integral_condExp (h𝒢_le k)).symm.trans ((integral_congr_ae hpull).trans
          (integral_congr_ae (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)))
      have hce_sum :
          μ[fun ω' ↦ S m' ω' - S k ω' | 𝒢 k] =ᵐ[μ] μ[∑ r ∈ Finset.Icc k (m' - 1), Y r | 𝒢 k] := by
        refine condExp_congr_ae (.of_forall fun ω' ↦ ?_)
        have hIcc : Finset.Icc k (m' - 1) = Finset.Ico k m' := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        dsimp only; rw [Finset.sum_apply, hIcc, sub_eq_iff_eq_add', eq_comm]
        exact Finset.sum_range_add_sum_Ico (fun i ↦ Y i ω') hk.le
      have hZ_bound :
          (∫ ω, |Y k ω * μ[fun ω' ↦ S m' ω' - S k ω' | 𝒢 k] ω| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ b k := by
        have hcongr_Z : ∫ ω, |Y k ω * μ[fun ω' ↦ S m' ω' - S k ω' | 𝒢 k] ω| ^ p ∂μ =
            ∫ ω, |Y k ω * μ[∑ r ∈ Finset.Icc k (m' - 1), Y r | 𝒢 k] ω| ^ p ∂μ :=
          integral_congr_ae (hce_sum.mono fun ω hω ↦ by dsimp only; rw [hω])
        rw [hcongr_Z]; exact hb k hkN (m' - 1) (by omega) (by omega)
      have hZ_mem : MemLp (fun ω ↦ Y k ω * μ[fun ω' ↦ S m' ω' - S k ω' | 𝒢 k] ω) (p : ℝ≥0∞) μ := by
        have : ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) :=
          holderTriple_two_mul_self p
        exact (hY_mem k hkN).mul (hSkm_mem.condExp (by exact_mod_cast (by omega : 1 ≤ 2 * p)))
      rw [hcond_eq]
      have h_abs_le :
          ∫ ω, W k ω * (Y k ω * μ[fun ω' ↦ S m' ω' - S k ω' | 𝒢 k] ω) ∂μ ≤
            ∫ ω, |W k ω * (Y k ω * μ[fun ω' ↦ S m' ω' - S k ω' | 𝒢 k] ω)| ∂μ := by
        refine (le_abs_self _).trans ?_
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ω ↦ W k ω * (Y k ω * μ[fun ω' ↦ S m' ω' - S k ω' | 𝒢 k] ω))
      exact h_abs_le.trans (rio_holder_step hp hM_nonneg (hb_nonneg k hkN)
        ((hW_sm k hk).mono (h𝒢_le k)) (hS_mem k (hk.le.trans hm'N)) (hS_mem (k + 1) hkN)
        hZ_mem (hM_ge k (hk.le.trans hm'N)) (hM_ge (k + 1) hkN) hZ_bound
        (fun ω ↦ abs_sum_pow_mul_pow_le hp (S (k + 1) ω) (S k ω)) (fun hp1 ω ↦ by simp [W, hp1]))
    have hsum_int : Integrable
        (fun ω ↦ (2 * (p : ℝ)) * ∑ k ∈ Finset.range m', (W k ω * Y k ω) * (S m' ω - S k ω)) μ :=
      ((Finset.sum_induction (fun k ω ↦ (W k ω * Y k ω) * (S m' ω - S k ω))
        (fun f ↦ Integrable f μ) (fun _ _ hf hg ↦ hf.add hg) (integrable_zero _ _ _)
        fun k hk ↦ h_term_int k (Finset.mem_range.mp hk)).congr
        (.of_forall fun ω ↦ by rw [Finset.sum_apply])).const_mul _
    have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
    calc
      ∫ ω, |S m' ω| ^ (2 * p) ∂μ
          ≤ ∫ ω, (2 * (p : ℝ)) *
              ∑ k ∈ Finset.range m', (W k ω * Y k ω) * (S m' ω - S k ω) ∂μ :=
            integral_mono ((hS_mem m' hm'N).integrable_norm_pow (by omega)) hsum_int
              (rio_pointwise_bound Y hp m')
      _ = (2 * (p : ℝ)) * ∑ k ∈ Finset.range m', ∫ ω, (W k ω * Y k ω) * (S m' ω - S k ω) ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun k hk ↦
            h_term_int k (Finset.mem_range.mp hk)]
      _ ≤ 4 * (p : ℝ) * (2 * (p : ℝ) - 1) * M ^ (((p : ℝ) - 1) / (p : ℝ)) *
            ∑ k ∈ Finset.range m', b k := by
          have hle := Finset.sum_le_sum fun k hk ↦ h_term_bound k (Finset.mem_range.mp hk)
          rw [← Finset.mul_sum] at hle
          exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
      _ ≤ 4 * (p : ℝ) * (2 * (p : ℝ) - 1) * M ^ (((p : ℝ) - 1) / (p : ℝ)) *
            ∑ k ∈ Finset.range N, b k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono hm'N) fun k hk _ ↦ hb_nonneg k (Finset.mem_range.mp hk))
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hM_nonneg _))
  have hM_le : M ≤ 4 * (p : ℝ) * (2 * (p : ℝ) - 1) * M ^ (((p : ℝ) - 1) / (p : ℝ)) *
      ∑ k ∈ Finset.range N, b k :=
    Finset.sup'_le _ _ fun j hj ↦ h_step_bound j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · refine (hM_ge N le_rfl).trans ?_; rw [← hM0]
    exact mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)) p) (pow_nonneg (Finset.sum_nonneg fun k hk ↦
        hb_nonneg k (Finset.mem_range.mp hk)) p)
  · have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have hsplit : M = M ^ ((1 : ℝ) / p) * M ^ (((p : ℝ) - 1) / (p : ℝ)) := by
      rw [← Real.rpow_add hM_pos, show (1 : ℝ) / p + ((p : ℝ) - 1) / p = 1 by
        field_simp [hp_pos.ne']; ring, Real.rpow_one]
    have hM_root : M ^ ((1 : ℝ) / p) ≤
        4 * (p : ℝ) * (2 * (p : ℝ) - 1) * ∑ k ∈ Finset.range N, b k :=
      le_of_mul_le_mul_right ((hsplit.symm.trans_le hM_le).trans_eq (by ring))
        (Real.rpow_pos_of_pos hM_pos _)
    refine (hM_ge N le_rfl).trans ?_
    calc
      M = (M ^ ((1 : ℝ) / p)) ^ p := by
          rw [← Real.rpow_natCast (M ^ ((1 : ℝ) / p)) p, ← Real.rpow_mul hM_nonneg,
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (4 * (p : ℝ) * (2 * (p : ℝ) - 1) * ∑ k ∈ Finset.range N, b k) ^ p :=
          pow_le_pow_left₀ (Real.rpow_nonneg hM_nonneg _) hM_root p
      _ = (4 * (p : ℝ) * (2 * (p : ℝ) - 1)) ^ p * (∑ k ∈ Finset.range N, b k) ^ p := mul_pow _ _ p

private lemma sum_range_sub_eq_Icc {β : Type*} [AddCommMonoid β] (f : ℕ → β) (N : ℕ) :
    ∑ k ∈ Finset.range N, f (N - k) = ∑ i ∈ Finset.Icc 1 N, f i :=
  Finset.sum_bij (fun k _ ↦ N - k)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hk; omega, Nat.sub_le N k⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; exact ⟨N - i, Finset.mem_range.mpr (by omega), by omega⟩)
    fun _ _ ↦ rfl

/-- Reversed-filtration (antitone) Rio $L^{2p}$ moment inequality:
for an antitone sequence $\mathcal{F}_n \le m$, adapted $X_n \in L^{2p}(\mu)$, and bounds
$b_n \ge 0$ with $\|X_n \, \mu[\sum_{i = j}^n X_i \mid \mathcal{F}_n]\|_{L^p} \le b_n$ for all
$1 \le j \le n \le N$,
$$\int_\Omega \Bigl|\sum_{i = 1}^N X_i\Bigr|^{2p}\,d\mu \le
  (4 p (2p - 1))^p \Bigl(\sum_{n = 1}^N b_n\Bigr)^p.$$ -/
theorem rio_moment_inequality_antitone {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : ℕ → MeasurableSpace Ω}
    (hℱ_le : ∀ n, ℱ n ≤ m) (hℱ_anti : Antitone ℱ)
    {X : ℕ → Ω → ℝ} {p N : ℕ} (hp : 1 ≤ p)
    (hX_meas : ∀ n ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ n] (X n))
    (hX_mem : ∀ n ∈ Finset.Icc 1 N, MemLp (X n) ((2 * p : ℕ) : ℝ≥0∞) μ)
    {b : ℕ → ℝ} (hb_nonneg : ∀ n ∈ Finset.Icc 1 N, 0 ≤ b n)
    (hb : ∀ n ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 n,
      (∫ ω, |X n ω * μ[∑ i ∈ Finset.Icc j n, X i | ℱ n] ω| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ b n) :
    ∫ ω, |∑ i ∈ Finset.Icc 1 N, X i ω| ^ (2 * p) ∂μ ≤
      (4 * (p : ℝ) * (2 * (p : ℝ) - 1)) ^ p * (∑ n ∈ Finset.Icc 1 N, b n) ^ p := by
  let 𝒢 : ℕ → MeasurableSpace Ω := fun k ↦ ℱ (N - k)
  let Y : ℕ → Ω → ℝ := fun k ↦ X (N - k)
  let b' : ℕ → ℝ := fun k ↦ b (N - k)
  have hmem_Icc : ∀ k < N, N - k ∈ Finset.Icc 1 N := fun k hk ↦
    Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le N k⟩
  have hb' : ∀ k < N, ∀ m', k ≤ m' → m' < N →
      (∫ ω, |Y k ω * μ[∑ r ∈ Finset.Icc k m', Y r | 𝒢 k] ω| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ b' k := by
    intro k hk m' hkm' hm'N
    have hsum_eq : ∑ r ∈ Finset.Icc k m', Y r = ∑ i ∈ Finset.Icc (N - m') (N - k), X i :=
      Finset.sum_bij (fun r _ ↦ N - r)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ heq ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
        (fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          exact ⟨N - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        fun _ _ ↦ rfl
    rw [hsum_eq]
    exact hb (N - k) (hmem_Icc k hk) (N - m') (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hrio := rio_moment_inequality (fun k ↦ hℱ_le (N - k))
    (fun k₁ k₂ hk ↦ hℱ_anti (Nat.sub_le_sub_left hk N)) hp
    (fun k hk ↦ hX_meas (N - k) (hmem_Icc k hk)) (fun k hk ↦ hX_mem (N - k) (hmem_Icc k hk))
    (fun k hk ↦ hb_nonneg (N - k) (hmem_Icc k hk)) hb'
  have hsum_X_apply : ∀ ω, ∑ i ∈ Finset.Icc 1 N, X i ω = ∑ k ∈ Finset.range N, Y k ω := fun ω ↦ by
    simpa only [Finset.sum_apply] using (congrFun (sum_range_sub_eq_Icc X N) ω).symm
  simp_rw [hsum_X_apply, ← sum_range_sub_eq_Icc b N]
  exact hrio

end RioInequality

/-! ### Elementary discrete power-sum bounds -/

section PowerSums

/-- Integral comparison bound for negative fractional powers: for $\alpha \in (0, 1)$ and $n \ge 1$,
$$1 + \sum_{k \in [1, n)} k^{-\alpha} \le \frac{2}{1 - \alpha} n^{1 - \alpha}.$$ -/
theorem sum_rpow_neg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 + ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-α) ≤ (2 / (1 - α)) * (n : ℝ) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      (k : ℝ) ^ (-α) ≤ ((k : ℝ) ^ (1 - α) - ((k - 1 : ℕ) : ℝ) ^ (1 - α)) / (1 - α) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    rcases eq_or_lt_of_le hk.1 with rfl | hk2
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow h1α.ne', sub_zero]
      exact (le_div_iff₀ h1α).mpr (by linarith)
    · have hk_sub : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
        (fun t : ℝ ↦ (1 - α) * t ^ ((1 - α) - 1)) hk_sub
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h1α.le)
        fun x hx ↦ Real.hasDerivAt_rpow_const
          (Or.inl (lt_trans (by exact_mod_cast (by omega : 0 < k - 1)) hx.1).ne')
      have hc_pos : 0 < c := lt_trans (by exact_mod_cast (by omega : 0 < k - 1)) hc.1
      have hcle := Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (neg_nonpos.mpr hα0.le)
      rw [eq_div_iff (sub_pos.mpr hk_sub).ne', show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by
        rw [Nat.cast_sub hk.1]; ring, mul_one, show (1 - α) - 1 = -α by ring] at hslope
      rw [le_div_iff₀ h1α, mul_comm, ← hslope]
      exact mul_le_mul_of_nonneg_left hcle h1α.le
  have hshift :
      ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) ^ (1 - α) - ((k - 1 : ℕ) : ℝ) ^ (1 - α)) =
        ((n - 1 : ℕ) : ℝ) ^ (1 - α) := by
    have hbij : ∑ k ∈ Finset.Ico 1 n, ((k : ℝ) ^ (1 - α) - ((k - 1 : ℕ) : ℝ) ^ (1 - α)) =
        ∑ j ∈ Finset.range (n - 1), (((j + 1 : ℕ) : ℝ) ^ (1 - α) - (j : ℝ) ^ (1 - α)) :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Nat.sub_add_cancel hk.1]
    rw [hbij, Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (1 - α)) (n - 1)]
    simp [Real.zero_rpow h1α.ne']
  have hsum_le : ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-α) ≤ (1 / (1 - α)) * (n : ℝ) ^ (1 - α) := by
    refine ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_div _ _ _).symm).trans ?_
    rw [hshift]
    exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (Nat.sub_le n 1)) h1α.le) h1α.le).trans_eq (by ring)
  have h1_le : (1 : ℝ) ≤ (1 / (1 - α)) * (n : ℝ) ^ (1 - α) :=
    (one_mul 1).symm.trans_le (mul_le_mul ((one_le_div h1α).mpr (by linarith))
      (Real.one_le_rpow (by exact_mod_cast hn) h1α.le) zero_le_one (by positivity))
  linarith [show (2 / (1 - α)) * (n : ℝ) ^ (1 - α) =
    (1 / (1 - α)) * (n : ℝ) ^ (1 - α) + (1 / (1 - α)) * (n : ℝ) ^ (1 - α) by ring]

/-- Elementary bound on positive-exponent power sums: for $\gamma \ge 0$ and $N \in \mathbb{N}$,
$$\sum_{n = 1}^N n^\gamma \le N^{\gamma + 1}.$$ -/
theorem sum_rpow_pos_le {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ γ ≤ (N : ℝ) ^ (γ + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Real.zero_rpow (by linarith : γ + 1 ≠ 0)]
  refine (Finset.sum_le_sum fun n hn ↦ Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) hγ).trans_eq ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [add_comm, Real.rpow_add (by exact_mod_cast hN), Real.rpow_one, mul_comm]

end PowerSums

/-! ### `[Nontrivial]` witnesses on `Fin 2` -/

section Witnesses

private noncomputable def uniformFinTwoProb : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure uniformFinTwoProb := by
  refine ⟨?_⟩
  simp only [uniformFinTwoProb, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  exact ENNReal.inv_two_add_inv_two

private def rademacherFinTwo (ω : Fin 2) : ℝ := if ω = 0 then 1 else -1

private lemma stronglyMeasurable_rademacherFinTwo : StronglyMeasurable rademacherFinTwo :=
  StronglyMeasurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    stronglyMeasurable_const stronglyMeasurable_const

private lemma integral_rademacherFinTwo : ∫ ω, rademacherFinTwo ω ∂uniformFinTwoProb = 0 := by
  have hf : ∀ i : Fin 2,
      Integrable rademacherFinTwo ((2⁻¹ : ℝ≥0∞) • Measure.dirac i) := fun i ↦
    have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac i) := ⟨by simp⟩
    Integrable.of_finite
  rw [uniformFinTwoProb, integral_add_measure (hf 0) (hf 1), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [rademacherFinTwo]

private lemma memLp_rademacherFinTwo (p : ℕ) :
    MemLp rademacherFinTwo ((2 * p : ℕ) : ℝ≥0∞) uniformFinTwoProb :=
  (memLp_top_of_bound stronglyMeasurable_rademacherFinTwo.aestronglyMeasurable 1
    (.of_forall fun ω ↦ by fin_cases ω <;> simp [rademacherFinTwo])).mono_exponent le_top

private lemma rademacher_sq_integral_eq_one {f : Fin 2 → ℝ}
    (hf : f =ᵐ[uniformFinTwoProb] rademacherFinTwo) (q : ℕ) :
    ∫ ω, |rademacherFinTwo ω * f ω| ^ q ∂uniformFinTwoProb = 1 := by
  have hcongr : ∫ ω, |rademacherFinTwo ω * f ω| ^ q ∂uniformFinTwoProb =
      ∫ _ω, (1 : ℝ) ∂uniformFinTwoProb :=
    integral_congr_ae (hf.mono fun ω hω ↦ by
      dsimp only; rw [hω, show |rademacherFinTwo ω * rademacherFinTwo ω| = 1 by
        fin_cases ω <;> simp [rademacherFinTwo], one_pow])
  rw [hcongr, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma rademacher_abs_pow_integral_eq_one (q : ℕ) :
    ∫ ω, |rademacherFinTwo ω| ^ q ∂uniformFinTwoProb = 1 := by
  have hcongr : ∫ ω, |rademacherFinTwo ω| ^ q ∂uniformFinTwoProb =
      ∫ _ω, (1 : ℝ) ∂uniformFinTwoProb :=
    integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; fin_cases ω <;> simp [rademacherFinTwo])
  rw [hcongr, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma rademacher_condExp_top :
    uniformFinTwoProb[rademacherFinTwo | ⊤] =ᵐ[uniformFinTwoProb] rademacherFinTwo :=
  EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_rfl
    stronglyMeasurable_rademacherFinTwo Integrable.of_finite)

/-- Active non-vacuity witness for `rio_moment_inequality` on `Fin 2` with uniform probability
measure, strictly increasing filtration `⊥ < ⊤`, and a nonzero centered Rademacher variable. -/
private theorem exists_nontrivial_rio_witness (p : ℕ) (hp : 1 ≤ p) :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (𝒢 : ℕ → MeasurableSpace (Fin 2))
      (Y : ℕ → Fin 2 → ℝ) (b : ℕ → ℝ),
      Nontrivial (Fin 2) ∧ (∀ k, 𝒢 k ≤ (inferInstance : MeasurableSpace (Fin 2))) ∧ Monotone 𝒢 ∧
      (∀ k < 2, StronglyMeasurable[𝒢 k] (Y k)) ∧
      (∀ k < 2, MemLp (Y k) ((2 * p : ℕ) : ℝ≥0∞) μ) ∧
      (∀ k < 2, 0 ≤ b k) ∧
      (∀ k < 2, ∀ m', k ≤ m' → m' < 2 →
        (∫ ω, |Y k ω * μ[∑ r ∈ Finset.Icc k m', Y r | 𝒢 k] ω| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ b k) ∧
      (∫ ω, Y 1 ω ∂μ = 0) ∧ (Y 1 ≠ 0) ∧
      0 < ∫ ω, |∑ k ∈ Finset.range 2, Y k ω| ^ (2 * p) ∂μ ∧
      ∫ ω, |∑ k ∈ Finset.range 2, Y k ω| ^ (2 * p) ∂μ ≤
        (4 * (p : ℝ) * (2 * (p : ℝ) - 1)) ^ p * (∑ k ∈ Finset.range 2, b k) ^ p := by
  let μ := uniformFinTwoProb
  let 𝒢 : ℕ → MeasurableSpace (Fin 2) := fun k ↦ if k = 0 then ⊥ else ⊤
  let Y : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else rademacherFinTwo
  let b : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
  have h𝒢_le : ∀ k, 𝒢 k ≤ (inferInstance : MeasurableSpace (Fin 2)) := fun k ↦ by
    dsimp [𝒢]; split_ifs; exacts [bot_le, le_rfl]
  have h𝒢_mono : Monotone 𝒢 := fun k₁ k₂ hk ↦ by
    dsimp [𝒢]; split_ifs; exacts [le_rfl, bot_le, by omega, le_rfl]
  have hY_meas : ∀ k < 2, StronglyMeasurable[𝒢 k] (Y k) := fun k _ ↦ by
    by_cases hk : k = 0
    · rw [show 𝒢 k = ⊥ by simp [𝒢, hk], show Y k = 0 by simp [Y, hk]]; exact stronglyMeasurable_zero
    · rw [show 𝒢 k = ⊤ by simp [𝒢, hk], show Y k = rademacherFinTwo by simp [Y, hk]]
      exact stronglyMeasurable_rademacherFinTwo
  have hY_mem : ∀ k < 2, MemLp (Y k) ((2 * p : ℕ) : ℝ≥0∞) μ := fun k _ ↦ by
    dsimp [Y]; split_ifs; exacts [MemLp.zero, memLp_rademacherFinTwo p]
  have hb_nonneg : ∀ k < 2, 0 ≤ b k := fun k _ ↦ by dsimp [b]; split_ifs <;> norm_num
  have hb_cond : ∀ k < 2, ∀ m', k ≤ m' → m' < 2 →
      (∫ ω, |Y k ω * μ[∑ r ∈ Finset.Icc k m', Y r | 𝒢 k] ω| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ b k := by
    intro k hk m' hkm' hm'2
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [show ∫ ω, |Y 0 ω * μ[∑ r ∈ Finset.Icc 0 m', Y r | 𝒢 0] ω| ^ p ∂μ = 0 by
        simp [Y, zero_pow (by omega : p ≠ 0)], Real.zero_rpow (by positivity)]; simp [b]
    · rw [show m' = 1 by omega]; simp only [Finset.Icc_self, Finset.sum_singleton,
        show 𝒢 1 = ⊤ by simp [𝒢], show Y 1 = rademacherFinTwo by simp [Y]]
      rw [rademacher_sq_integral_eq_one rademacher_condExp_top p, Real.one_rpow]; simp [b]
  have hY1_ne : Y 1 ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [Y, rademacherFinTwo] at this
  have hsum_eval : ∫ ω, |∑ k ∈ Finset.range 2, Y k ω| ^ (2 * p) ∂μ = 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show Y 0 = 0 by simp [Y], show Y 1 = rademacherFinTwo by simp [Y], Pi.zero_apply]
    exact rademacher_abs_pow_integral_eq_one (2 * p)
  refine ⟨μ, inferInstance, 𝒢, Y, b, inferInstance, h𝒢_le, h𝒢_mono, hY_meas, hY_mem,
    hb_nonneg, hb_cond, by simpa [Y] using integral_rademacherFinTwo, hY1_ne,
    by rw [hsum_eval]; exact zero_lt_one,
    rio_moment_inequality h𝒢_le h𝒢_mono hp hY_meas hY_mem hb_nonneg hb_cond⟩

/-- Active non-vacuity witness for `rio_moment_inequality_antitone` on `Fin 2` with uniform
probability measure, strictly antitone filtration `⊤ > ⊥`, and a nonzero centered Rademacher
variable. -/
private theorem exists_nontrivial_rio_antitone_witness (p : ℕ) (hp : 1 ≤ p) :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (ℱ : ℕ → MeasurableSpace (Fin 2))
      (X : ℕ → Fin 2 → ℝ) (b : ℕ → ℝ),
      Nontrivial (Fin 2) ∧ (∀ n, ℱ n ≤ (inferInstance : MeasurableSpace (Fin 2))) ∧ Antitone ℱ ∧
      (∀ n ∈ Finset.Icc 1 2, StronglyMeasurable[ℱ n] (X n)) ∧
      (∀ n ∈ Finset.Icc 1 2, MemLp (X n) ((2 * p : ℕ) : ℝ≥0∞) μ) ∧
      (∀ n ∈ Finset.Icc 1 2, 0 ≤ b n) ∧
      (∀ n ∈ Finset.Icc 1 2, ∀ j ∈ Finset.Icc 1 n,
        (∫ ω, |X n ω * μ[∑ i ∈ Finset.Icc j n, X i | ℱ n] ω| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ b n) ∧
      (∫ ω, X 1 ω ∂μ = 0) ∧ (X 1 ≠ 0) ∧
      0 < ∫ ω, |∑ i ∈ Finset.Icc 1 2, X i ω| ^ (2 * p) ∂μ ∧
      ∫ ω, |∑ i ∈ Finset.Icc 1 2, X i ω| ^ (2 * p) ∂μ ≤
        (4 * (p : ℝ) * (2 * (p : ℝ) - 1)) ^ p * (∑ n ∈ Finset.Icc 1 2, b n) ^ p := by
  let μ := uniformFinTwoProb
  let ℱ : ℕ → MeasurableSpace (Fin 2) := fun n ↦ if n ≤ 1 then ⊤ else ⊥
  let X : ℕ → Fin 2 → ℝ := fun n ↦ if n ≤ 1 then rademacherFinTwo else 0
  let b : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else 0
  have hℱ_le : ∀ n, ℱ n ≤ (inferInstance : MeasurableSpace (Fin 2)) := fun n ↦ by
    dsimp [ℱ]; split_ifs; exacts [le_rfl, bot_le]
  have hℱ_anti : Antitone ℱ := fun n₁ n₂ hn ↦ by
    dsimp [ℱ]; split_ifs; exacts [le_rfl, by omega, bot_le, le_rfl]
  have hX_meas : ∀ n ∈ Finset.Icc 1 2, StronglyMeasurable[ℱ n] (X n) := fun n _ ↦ by
    by_cases hn : n ≤ 1
    · rw [show ℱ n = ⊤ by simp [ℱ, hn], show X n = rademacherFinTwo by simp [X, hn]]
      exact stronglyMeasurable_rademacherFinTwo
    · rw [show ℱ n = ⊥ by simp [ℱ, hn], show X n = 0 by simp [X, hn]]; exact stronglyMeasurable_zero
  have hX_mem : ∀ n ∈ Finset.Icc 1 2, MemLp (X n) ((2 * p : ℕ) : ℝ≥0∞) μ := fun n _ ↦ by
    dsimp [X]; split_ifs; exacts [memLp_rademacherFinTwo p, MemLp.zero]
  have hb_nonneg : ∀ n ∈ Finset.Icc 1 2, 0 ≤ b n := fun n _ ↦ by dsimp [b]; split_ifs <;> norm_num
  have hb_cond : ∀ n ∈ Finset.Icc 1 2, ∀ j ∈ Finset.Icc 1 n,
      (∫ ω, |X n ω * μ[∑ i ∈ Finset.Icc j n, X i | ℱ n] ω| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ b n := by
    intro n hn j hj; rw [Finset.mem_Icc] at hn hj
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · rw [show j = 1 by omega]; simp only [Finset.Icc_self, Finset.sum_singleton,
        show ℱ 1 = ⊤ by simp [ℱ], show X 1 = rademacherFinTwo by simp [X]]
      rw [rademacher_sq_integral_eq_one rademacher_condExp_top p, Real.one_rpow]; simp [b]
    · rw [show ∫ ω, |X 2 ω * μ[∑ i ∈ Finset.Icc j 2, X i | ℱ 2] ω| ^ p ∂μ = 0 by
        simp [X, zero_pow (by omega : p ≠ 0)], Real.zero_rpow (by positivity)]; simp [b]
  have hX1_ne : X 1 ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [X, rademacherFinTwo] at this
  have hsum_eval : ∫ ω, |∑ i ∈ Finset.Icc 1 2, X i ω| ^ (2 * p) ∂μ = 1 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      show X 1 = rademacherFinTwo by simp [X], show X 2 = 0 by simp [X], Pi.zero_apply, add_zero]
    exact rademacher_abs_pow_integral_eq_one (2 * p)
  refine ⟨μ, inferInstance, ℱ, X, b, inferInstance, hℱ_le, hℱ_anti, hX_meas, hX_mem,
    hb_nonneg, hb_cond, by simpa [X] using integral_rademacherFinTwo, hX1_ne,
    by rw [hsum_eval]; exact zero_lt_one,
    rio_moment_inequality_antitone hℱ_le hℱ_anti hp hX_meas hX_mem hb_nonneg hb_cond⟩

end Witnesses

end PaperLib.ProbabilityTheory
