module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma

/-!
# Weak Sequential Compactness and Brezis–Lieb Lemma in $L^p$

This module develops two general measure-theoretic compactness and missing-mass tools for
$L^p(X, \sigma; \mathbb{R})$ used in the existence proof for sharp Hardy–Littlewood–Sobolev
maximizers on $S^{2n+1} \subset \mathbb{C}^{n+1}$:

1. **Weak sequential compactness for nonnegative $L^p$-bounded sequences**: on any compact metric
   space $X$ equipped with a finite regular Borel measure $\sigma$ and Hölder-conjugate exponents
   $1 < p, q < \infty$, every nonnegative sequence bounded in $L^p(X, \sigma)$ admits a
   subsequence converging weakly against all test functions in $L^q(X, \sigma)$ to a nonnegative
   limit in $L^p(X, \sigma)$ obeying the same norm bound.
2. **Egorov identification of weak and almost-everywhere limits**: on any finite measure space,
   any $L^p$ weak limit of an almost-everywhere convergent sequence coincides $\sigma$-almost
   everywhere with the pointwise limit.
3. **Brezis–Lieb missing-mass lemma**: for $1 < p \le 2$ and any $L^p$-bounded sequence converging
   $\sigma$-almost everywhere to $G \in L^p(X, \sigma)$,
   $\int |F_k|^p \, d\sigma - \int |F_k - G|^p \, d\sigma \to \int |G|^p \, d\sigma$.

All results are proved solely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.SharpHLS.integral_abs_rpow_eq_eLpNorm_rpow`: identity relating
  $\int |f|^p \, d\sigma$ and $\|f\|_{L^p}^p$.
* `PaperLib.SharpHLS.exists_subseq_weak_tendsto_of_nonneg_eLpNorm_le`: weak sequential
  compactness of nonnegative $L^p$-bounded sequences on compact metric spaces via Cantor
  diagonalization, the Riesz–Markov–Kakutani representation theorem, and Radon–Nikodym
  differentiation.
* `PaperLib.SharpHLS.ae_eq_of_weak_tendsto_of_ae_tendsto`: Egorov identification of weak and
  pointwise almost-everywhere limits in $L^p$.
* `PaperLib.SharpHLS.tendsto_integral_rpow_sub_of_ae_tendsto`: Brezis–Lieb missing-mass lemma in
  $L^p$ for $1 < p \le 2$.

## References

* H. Brézis and E. Lieb, *A relation between pointwise convergence of functions and convergence of
  functionals*, Proc. Amer. Math. Soc. **88** (1983), no. 3, 486–490.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics, vol. 14, Amer.
  Math. Soc., Providence, RI, 2001.
* R. L. Frank and E. H. Lieb, *Sharp constants in several inequalities on the Heisenberg group*,
  Ann. of Math. (2) **176** (2012), no. 1, 349–381.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal CompactlySupported

namespace PaperLib.SharpHLS

/-! ### Section 1: $L^p$ Integral Identity and Hölder Pairing Helpers -/

section LpHelpers

/-- For `0 < p` and `MemLp f (ENNReal.ofReal p) σ`, the Bochner integral `∫ x, |f x| ^ p ∂σ`
equals `(eLpNorm f (ENNReal.ofReal p) σ).toReal ^ p`. -/
theorem integral_abs_rpow_eq_eLpNorm_rpow {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {p : ℝ} (hp : 0 < p) {f : X → ℝ} (hf : MemLp f (ENNReal.ofReal p) σ) :
    ∫ x, |f x| ^ p ∂σ = (eLpNorm f (ENNReal.ofReal p) σ).toReal ^ p := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hnorm : eLpNorm f (ENNReal.ofReal p) σ = (∫⁻ x, ‖f x‖ₑ ^ p ∂σ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have hlin_lt : ∫⁻ x, ‖f x‖ₑ ^ p ∂σ < ⊤ := by
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp.le] at hlt
  have hpow : (eLpNorm f (ENNReal.ofReal p) σ).toReal ^ p = (∫⁻ x, ‖f x‖ₑ ^ p ∂σ).toReal := by
    rw [hnorm, ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one]
  rw [hpow, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable))]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- Hölder pairing integrability and bound for real-valued functions in conjugate `L^p, L^q`. -/
private lemma integrable_mul_and_abs_integral_le {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {p q : ℝ} (hconj : p.HolderConjugate q) {h f : X → ℝ}
    (hh : MemLp h (ENNReal.ofReal q) σ) (hf : MemLp f (ENNReal.ofReal p) σ) :
    Integrable (fun x ↦ h x * f x) σ ∧
      |∫ x, h x * f x ∂σ| ≤
        (eLpNorm h (ENNReal.ofReal q) σ).toReal * (eLpNorm f (ENNReal.ofReal p) σ).toReal := by
  have hlin : ∫⁻ x, ‖h x * f x‖ₑ ∂σ ≤
      eLpNorm h (ENNReal.ofReal q) σ * eLpNorm f (ENNReal.ofReal p) σ := by
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hconj.symm
      hh.aestronglyMeasurable.eNorm hf.aestronglyMeasurable.eNorm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hconj.symm.pos).ne'
        ENNReal.ofReal_ne_top hh.aestronglyMeasurable, ENNReal.toReal_ofReal hconj.symm.pos.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hconj.pos).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hconj.pos.le]
    simpa only [eNorm_mul, Pi.mul_apply] using hmul
  have hint : Integrable (fun x ↦ h x * f x) σ :=
    ⟨hh.aestronglyMeasurable.mul hf.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr
      (hlin.trans_lt (ENNReal.mul_lt_top hh.eLpNorm_lt_top hf.eLpNorm_lt_top))⟩
  refine ⟨hint, ?_⟩
  calc |∫ x, h x * f x ∂σ| ≤ ∫ x, ‖h x * f x‖ ∂σ := abs_integral_le_integral_abs
    _ = (∫⁻ x, ‖h x * f x‖ₑ ∂σ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
        hint.norm.aestronglyMeasurable]
      congr 1; exact lintegral_congr fun x ↦ by rw [ofReal_norm]
    _ ≤ (eLpNorm h (ENNReal.ofReal q) σ * eLpNorm f (ENNReal.ofReal p) σ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hh.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne) hlin
    _ = _ := ENNReal.toReal_mul

end LpHelpers

/-! ### Section 2: Weak Sequential Compactness in $L^p$ on Compact Metric Spaces -/

section WeakCompactness

/-- Cantor diagonal extraction for a countable family of uniformly bounded real sequences. -/
private lemma exists_strictMono_tendsto_all (a : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ m k, |a m k| ≤ B m) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ m, Tendsto (fun k ↦ a m (φ k)) atTop (𝓝 (L m)) := by
  have hstep : ∀ (m : ℕ) (η : ℕ → ℕ),
      ∃ (ψ : ℕ → ℕ) (l : ℝ), StrictMono ψ ∧
        Tendsto (fun k ↦ a m (η (ψ k))) atTop (𝓝 l) := by
    intro m η
    have hmem : ∀ k, a m (η k) ∈ Icc (-B m) (B m) := fun k ↦ abs_le.mp (hB m (η k))
    obtain ⟨l, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨ψ, l, hψ_mono, hψ_lim⟩
  let next : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun m η ↦ η ∘ (hstep m η).choose
  let sub : ℕ → ℕ → ℕ := Nat.rec id next
  have hsub_mono : ∀ m, StrictMono (sub m) := by
    intro m; induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hstep m (sub m)).choose_spec.choose_spec.1
  have hsub_lim : ∀ m, ∃ l, Tendsto (fun k ↦ a m (sub (m + 1) k)) atTop (𝓝 l) := fun m ↦
    ⟨(hstep m (sub m)).choose_spec.choose, (hstep m (sub m)).choose_spec.choose_spec.2⟩
  have hsub_factor : ∀ m j, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ sub (m + j) = sub m ∘ ψ := by
    intro m j; induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      obtain ⟨ψ, hψ, hfac⟩ := ih
      let τ := (hstep (m + j) (sub (m + j))).choose
      have hτ : StrictMono τ := (hstep (m + j) (sub (m + j))).choose_spec.choose_spec.1
      refine ⟨ψ ∘ τ, hψ.comp hτ, ?_⟩
      change sub (m + j) ∘ τ = sub m ∘ (ψ ∘ τ)
      rw [hfac]; rfl
  let φ : ℕ → ℕ := fun k ↦ sub k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change sub k k < sub (k + 1) (k + 1)
    let τ := (hstep k (sub k)).choose
    have hτ : StrictMono τ := (hstep k (sub k)).choose_spec.choose_spec.1
    change sub k k < sub k (τ (k + 1))
    exact hsub_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1)))
  refine ⟨φ, fun m ↦ (hsub_lim m).choose, hφ_mono, fun m ↦ ?_⟩
  have hlim := (hsub_lim m).choose_spec
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N (m + 1), fun k hk ↦ ?_⟩
  have hk_m : m + 1 ≤ k := le_of_max_le_right hk
  have hk_N : N ≤ k := le_of_max_le_left hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk_m
  obtain ⟨ψ, hψ, hfac⟩ := hsub_factor (m + 1) j
  have heq : φ (m + 1 + j) = sub (m + 1) (ψ (m + 1 + j)) := by
    dsimp only [φ]; rw [hfac]; rfl
  rw [heq]
  exact hN (ψ (m + 1 + j)) (hk_N.trans (hψ.id_le _))

/-- **Weak sequential compactness in $L^p$ on a compact metric space**: for a finite regular
Borel measure $\sigma$ on a compact metric space $X$ and Hölder-conjugate exponents
$p, q \in (1, \infty)$, every nonnegative sequence bounded in $L^p(X, \sigma)$ by $M$ has a
subsequence converging weakly against all $h \in L^q(X, \sigma)$ to a nonnegative limit
$G \in L^p(X, \sigma)$ with $\|G\|_{L^p} \le M$. -/
theorem exists_subseq_weak_tendsto_of_nonneg_eLpNorm_le {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {σ : Measure X} [IsFiniteMeasure σ]
    [σ.Regular] {p q M : ℝ} (hconj : p.HolderConjugate q) (hM : 0 ≤ M)
    {F : ℕ → X → ℝ} (hF_nn : ∀ k x, 0 ≤ F k x)
    (hF_mem : ∀ k, MemLp (F k) (ENNReal.ofReal p) σ)
    (hF_bd : ∀ k, (eLpNorm (F k) (ENNReal.ofReal p) σ).toReal ≤ M) :
    ∃ (φ : ℕ → ℕ) (G : X → ℝ),
      StrictMono φ ∧
      (∀ x, 0 ≤ G x) ∧
      MemLp G (ENNReal.ofReal p) σ ∧
      (eLpNorm G (ENNReal.ofReal p) σ).toReal ≤ M ∧
      ∀ h : X → ℝ, MemLp h (ENNReal.ofReal q) σ →
        Tendsto (fun k ↦ ∫ x, h x * F (φ k) x ∂σ) atTop (𝓝 (∫ x, h x * G x ∂σ)) := by
  have hp0 : 0 < p := hconj.pos
  have hp1 : 1 < p := hconj.lt
  have hq0 : 0 < q := hconj.symm.pos
  have hcont_mem : ∀ g : C(X, ℝ), MemLp (fun x ↦ g x) (ENNReal.ofReal q) σ := fun g ↦
    MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (.of_forall fun x ↦ g.norm_coe_le_norm x)
  have hcont_bd : ∀ (g : C(X, ℝ)) (k : ℕ),
      |∫ x, g x * F k x ∂σ| ≤ (eLpNorm (fun x ↦ g x) (ENNReal.ofReal q) σ).toReal * M := by
    intro g k
    exact (integrable_mul_and_abs_integral_le hconj (hcont_mem g) (hF_mem k)).2.trans
      (mul_le_mul_of_nonneg_left (hF_bd k) ENNReal.toReal_nonneg)
  have hcont_eLp : ∀ g : C(X, ℝ),
      (eLpNorm (fun x ↦ g x) (ENNReal.ofReal q) σ).toReal ≤
        ‖g‖ * (σ univ).toReal ^ (1 / q) := by
    intro g
    have h1 := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal q) (μ := σ) (C := ‖g‖)
      g.continuous.aestronglyMeasurable (.of_forall fun x ↦ g.norm_coe_le_norm x)
    rw [ENNReal.toReal_ofReal hq0.le, ← one_div] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top σ univ))
      ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg g),
      ← ENNReal.toReal_rpow, mul_comm] at h2
    exact h2
  -- Step A: Cantor diagonalization on a countable dense sequence in `C(X, ℝ)`
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  obtain ⟨φ, Ld, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_all
    (fun m k ↦ ∫ x, d m x * F k x ∂σ)
    (fun m ↦ (eLpNorm (fun x ↦ d m x) (ENNReal.ofReal q) σ).toReal * M)
    (fun m k ↦ hcont_bd (d m) k)
  -- Step B: Extend convergence to every `g : C(X, ℝ)`
  let S : ℝ := (σ univ).toReal ^ (1 / q)
  have hS0 : 0 ≤ S := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hcauchy : ∀ g : C(X, ℝ), CauchySeq (fun k ↦ ∫ x, g x * F (φ k) x ∂σ) := by
    intro g
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hden : 0 < 3 * (S * M + 1) := by positivity
    obtain ⟨m, hm⟩ := hd_dense.exists_dist_lt g (div_pos hε hden)
    have hdiff_bd : ∀ k, |(∫ x, g x * F (φ k) x ∂σ) - ∫ x, d m x * F (φ k) x ∂σ| < ε / 3 := by
      intro k
      have h1 := (integrable_mul_and_abs_integral_le hconj (hcont_mem g) (hF_mem (φ k))).1
      have h2 := (integrable_mul_and_abs_integral_le hconj (hcont_mem (d m)) (hF_mem (φ k))).1
      rw [← integral_sub h1 h2, show (fun x ↦ g x * F (φ k) x - d m x * F (φ k) x) =
          fun x ↦ (g - d m) x * F (φ k) x from funext fun x ↦ by simp [sub_mul]]
      calc |∫ x, (g - d m) x * F (φ k) x ∂σ|
          ≤ (eLpNorm (fun x ↦ (g - d m) x) (ENNReal.ofReal q) σ).toReal * M :=
            hcont_bd (g - d m) (φ k)
        _ ≤ (‖g - d m‖ * S) * M := mul_le_mul_of_nonneg_right (hcont_eLp (g - d m)) hM
        _ = ‖g - d m‖ * (S * M) := by ring
        _ ≤ (ε / (3 * (S * M + 1))) * (S * M) := by
            gcongr; rw [← dist_eq_norm]; exact hm.le
        _ < ε / 3 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hφ_lim m).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hj' := hdiff_bd j
    have hk' := hdiff_bd k
    have hjk := hN j hj k hk
    rw [Real.dist_eq] at hjk ⊢
    have htri : |(∫ x, g x * F (φ j) x ∂σ) - ∫ x, g x * F (φ k) x ∂σ| ≤
        |(∫ x, g x * F (φ j) x ∂σ) - ∫ x, d m x * F (φ j) x ∂σ| +
        |(∫ x, d m x * F (φ j) x ∂σ) - ∫ x, d m x * F (φ k) x ∂σ| +
        |(∫ x, g x * F (φ k) x ∂σ) - ∫ x, d m x * F (φ k) x ∂σ| := by
      have ha := abs_add_le
        ((∫ x, g x * F (φ j) x ∂σ) - ∫ x, d m x * F (φ j) x ∂σ)
        (((∫ x, d m x * F (φ j) x ∂σ) - ∫ x, d m x * F (φ k) x ∂σ) -
          ((∫ x, g x * F (φ k) x ∂σ) - ∫ x, d m x * F (φ k) x ∂σ))
      have hb := abs_sub
        ((∫ x, d m x * F (φ j) x ∂σ) - ∫ x, d m x * F (φ k) x ∂σ)
        ((∫ x, g x * F (φ k) x ∂σ) - ∫ x, d m x * F (φ k) x ∂σ)
      have hrew : ((∫ x, g x * F (φ j) x ∂σ) - ∫ x, d m x * F (φ j) x ∂σ) +
          (((∫ x, d m x * F (φ j) x ∂σ) - ∫ x, d m x * F (φ k) x ∂σ) -
            ((∫ x, g x * F (φ k) x ∂σ) - ∫ x, d m x * F (φ k) x ∂σ)) =
          (∫ x, g x * F (φ j) x ∂σ) - ∫ x, g x * F (φ k) x ∂σ := by ring
      rw [hrew] at ha
      linarith
    linarith
  let Λ₀ : C(X, ℝ) → ℝ := fun g ↦ (cauchySeq_tendsto_of_complete (hcauchy g)).choose
  have hΛ₀_lim : ∀ g : C(X, ℝ),
      Tendsto (fun k ↦ ∫ x, g x * F (φ k) x ∂σ) atTop (𝓝 (Λ₀ g)) := fun g ↦
    (cauchySeq_tendsto_of_complete (hcauchy g)).choose_spec
  have hΛ₀_bd : ∀ g : C(X, ℝ), |Λ₀ g| ≤ (eLpNorm (fun x ↦ g x) (ENNReal.ofReal q) σ).toReal * M :=
    fun g ↦ le_of_tendsto (hΛ₀_lim g).abs (.of_forall fun k ↦ hcont_bd g (φ k))
  have hΛ₀_add : ∀ g₁ g₂ : C(X, ℝ), Λ₀ (g₁ + g₂) = Λ₀ g₁ + Λ₀ g₂ := by
    intro g₁ g₂
    have hsum : Tendsto (fun k ↦ ∫ x, (g₁ + g₂) x * F (φ k) x ∂σ) atTop (𝓝 (Λ₀ g₁ + Λ₀ g₂)) := by
      have heq : (fun k ↦ ∫ x, (g₁ + g₂) x * F (φ k) x ∂σ) =
          fun k ↦ (∫ x, g₁ x * F (φ k) x ∂σ) + ∫ x, g₂ x * F (φ k) x ∂σ := funext fun k ↦ by
        rw [← integral_add (integrable_mul_and_abs_integral_le hconj (hcont_mem g₁)
              (hF_mem (φ k))).1
            (integrable_mul_and_abs_integral_le hconj (hcont_mem g₂) (hF_mem (φ k))).1]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [add_mul])
      rw [heq]; exact (hΛ₀_lim g₁).add (hΛ₀_lim g₂)
    exact tendsto_nhds_unique (hΛ₀_lim (g₁ + g₂)) hsum
  have hΛ₀_smul : ∀ (c : ℝ) (g : C(X, ℝ)), Λ₀ (c • g) = c * Λ₀ g := by
    intro c g
    have hsm : Tendsto (fun k ↦ ∫ x, (c • g) x * F (φ k) x ∂σ) atTop (𝓝 (c * Λ₀ g)) := by
      have heq : (fun k ↦ ∫ x, (c • g) x * F (φ k) x ∂σ) =
          fun k ↦ c * ∫ x, g x * F (φ k) x ∂σ := funext fun k ↦ by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_assoc])
      rw [heq]; exact (hΛ₀_lim g).const_mul c
    exact tendsto_nhds_unique (hΛ₀_lim (c • g)) hsm
  have hΛ₀_mono : ∀ {g₁ g₂ : C(X, ℝ)}, g₁ ≤ g₂ → Λ₀ g₁ ≤ Λ₀ g₂ := by
    intro g₁ g₂ hle
    exact le_of_tendsto_of_tendsto (hΛ₀_lim g₁) (hΛ₀_lim g₂) (.of_forall fun k ↦
      integral_mono (integrable_mul_and_abs_integral_le hconj (hcont_mem g₁) (hF_mem (φ k))).1
        (integrable_mul_and_abs_integral_le hconj (hcont_mem g₂) (hF_mem (φ k))).1
        fun x ↦ mul_le_mul_of_nonneg_right (hle x) (hF_nn (φ k) x))
  -- Step C: Riesz–Markov–Kakutani measure `ν` and absolute continuity `ν ≪ σ`
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ Λ₀ f.toContinuousMap
      map_add' := fun f₁ f₂ ↦ hΛ₀_add f₁.toContinuousMap f₂.toContinuousMap
      map_smul' := fun c f ↦ hΛ₀_smul c f.toContinuousMap
      monotone' := fun _ _ hle ↦ hΛ₀_mono hle }
  let ν : Measure X := RealRMK.rieszMeasure Λ
  have hν_int : ∀ g : C(X, ℝ), ∫ x, g x ∂ν = Λ₀ g := fun g ↦
    RealRMK.integral_rieszMeasure Λ ⟨g, HasCompactSupport.of_compactSpace _⟩
  have hν_open : ∀ U : Set X, IsOpen U → ν U ≤ ENNReal.ofReal M * (σ U) ^ (1 / q) := by
    intro U hU
    rw [Measure.Regular.innerRegular.measure_eq_iSup hU]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    obtain ⟨f, hfK, _, hsupp, hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
    have hνK : ν K ≤ ENNReal.ofReal (Λ₀ f) :=
      RealRMK.rieszMeasure_le_of_eq_one Λ (f := fc) (fun x ↦ (hf01 x).1) hK (fun x hx ↦ hfK hx)
    have hnorm_f : eLpNorm (fun x ↦ f x) (ENNReal.ofReal q) σ ≤ (σ U) ^ (1 / q) := by
      have hind : eLpNorm (U.indicator (fun _ : X ↦ (1 : ℝ))) (ENNReal.ofReal q) σ =
          (σ U) ^ (1 / q) := by
        rw [eLpNorm_indicator_const hU.measurableSet.nullMeasurableSet
          (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top, eNorm_one, one_mul,
          ENNReal.toReal_ofReal hq0.le]
      rw [← hind]
      refine eLpNorm_mono f.continuous.aestronglyMeasurable fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]
      by_cases hx : x ∈ tsupport f
      · rw [indicator_of_mem (hsupp hx), norm_one]; exact (hf01 x).2
      · rw [image_eq_zero_of_notMem_tsupport hx]; exact norm_nonneg _
    have hΛf : Λ₀ f ≤ M * ((σ U) ^ (1 / q)).toReal := by
      calc Λ₀ f ≤ |Λ₀ f| := le_abs_self _
        _ ≤ (eLpNorm (fun x ↦ f x) (ENNReal.ofReal q) σ).toReal * M := hΛ₀_bd f
        _ ≤ ((σ U) ^ (1 / q)).toReal * M := mul_le_mul_of_nonneg_right
            (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity)
              (measure_ne_top σ U)) hnorm_f) hM
        _ = M * ((σ U) ^ (1 / q)).toReal := mul_comm _ _
    exact hνK.trans ((ENNReal.ofReal_le_ofReal hΛf).trans_eq <| by
      rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_toReal
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top σ U))])
  have hνσ : ν ≪ σ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    rcases hM.eq_or_lt with rfl | hM_pos
    · obtain ⟨U, hsU, hU_open, _⟩ := exists_isOpen_le_add s σ (ENNReal.coe_pos.mpr hε).ne'
      exact ((measure_mono hsU).trans (hν_open U hU_open)).trans (by simp)
    · let δ : ℝ := ((ε : ℝ) / M) ^ q
      have hε_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε_real hM_pos) q
      obtain ⟨U, hsU, hU_open, hσU⟩ :=
        exists_isOpen_le_add s σ (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      rw [hs0, zero_add] at hσU
      calc ν s ≤ ν U := measure_mono hsU
        _ ≤ ENNReal.ofReal M * (σ U) ^ (1 / q) := hν_open U hU_open
        _ ≤ ENNReal.ofReal M * (ENNReal.ofReal δ) ^ (1 / q) := by gcongr
        _ = (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_rpow_of_pos hδ_pos, ← ENNReal.ofReal_mul hM_pos.le]
          have heq : M * δ ^ (1 / q) = (ε : ℝ) := by
            dsimp only [δ]
            rw [← Real.rpow_mul (div_pos hε_real hM_pos).le, mul_one_div_cancel hq0.ne',
              Real.rpow_one, mul_div_cancel₀ _ hM_pos.ne']
          rw [heq, ENNReal.ofReal_coe_nnreal]
  -- Step D: Radon–Nikodym density `G` and `L^p` norm bound `‖G‖_p ≤ M`
  let G : X → ℝ := fun x ↦ (ν.rnDeriv σ x).toReal
  have hG_nn : ∀ x, 0 ≤ G x := fun _ ↦ ENNReal.toReal_nonneg
  have hG_meas : Measurable G := (Measure.measurable_rnDeriv ν σ).ennreal_toReal
  have hG_int : Integrable G σ := Measure.integrable_toReal_rnDeriv
  have hG_cont : ∀ g : C(X, ℝ), ∫ x, g x * G x ∂σ = Λ₀ g := by
    intro g
    rw [← hν_int g, ← Measure.withDensity_rnDeriv_eq ν σ hνσ,
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν σ)
        (Measure.rnDeriv_lt_top ν σ)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [G]; rw [smul_eq_mul, mul_comm])
  have hG_trunc : ∀ R : ℕ, ∫⁻ x, ENNReal.ofReal (min (G x) (R : ℝ)) ^ p ∂σ ≤
      ENNReal.ofReal (M ^ p) := by
    intro R
    let GR : X → ℝ := fun x ↦ min (G x) (R : ℝ)
    let hR : X → ℝ := fun x ↦ GR x ^ (p - 1)
    have hGR_nn : ∀ x, 0 ≤ GR x := fun x ↦ le_min (hG_nn x) (Nat.cast_nonneg R)
    have hGR_le : ∀ x, GR x ≤ (R : ℝ) := fun x ↦ min_le_right _ _
    have hGR_meas : Measurable GR := hG_meas.min measurable_const
    have hhR_meas : Measurable hR := hGR_meas.pow_const (p - 1)
    have hhR_nn : ∀ x, 0 ≤ hR x := fun x ↦ Real.rpow_nonneg (hGR_nn x) _
    have hhR_le : ∀ x, hR x ≤ (R : ℝ) ^ (p - 1) := fun x ↦
      Real.rpow_le_rpow (hGR_nn x) (hGR_le x) (sub_nonneg.mpr hp1.le)
    have hhR_mem : MemLp hR (ENNReal.ofReal q) σ := MemLp.of_bound hhR_meas.aestronglyMeasurable
      ((R : ℝ) ^ (p - 1)) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hhR_nn x)]; exact hhR_le x)
    -- Approximate `hR` in `L^q` by clamped continuous functions `0 ≤ g_j ≤ R^(p - 1)`
    have happrox : ∀ j : ℕ, ∃ g : C(X, ℝ),
        (∀ x, 0 ≤ g x ∧ g x ≤ (R : ℝ) ^ (p - 1)) ∧
        eLpNorm (hR - fun x ↦ g x) (ENNReal.ofReal q) σ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
      intro j
      obtain ⟨g₀, _, hg₀_dist, hg₀_cont, _⟩ := hhR_mem.exists_hasCompactSupport_eLpNorm_sub_le
        ENNReal.ofReal_ne_top (ε := ENNReal.ofReal (1 / ((j : ℝ) + 1)))
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      let g : C(X, ℝ) := ⟨fun x ↦ max 0 (min (g₀ x) ((R : ℝ) ^ (p - 1))),
        continuous_const.max (hg₀_cont.min continuous_const)⟩
      refine ⟨g, fun x ↦ ⟨le_max_left _ _, max_le (Real.rpow_nonneg (Nat.cast_nonneg R) _)
        (min_le_right _ _)⟩, ?_⟩
      refine (eLpNorm_mono (hhR_meas.sub g.continuous.measurable).aestronglyMeasurable
        fun x ↦ ?_).trans hg₀_dist
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      have h1 := hhR_nn x; have h2 := hhR_le x
      dsimp only [g, ContinuousMap.coe_mk]
      rcases le_total (g₀ x) 0 with hlt0 | hge0
      · rw [min_eq_left (hlt0.trans (Real.rpow_nonneg (Nat.cast_nonneg R) _)),
          max_eq_left hlt0, sub_zero, abs_of_nonneg h1, abs_of_nonneg (by linarith)]
        linarith
      · rcases le_total (g₀ x) ((R : ℝ) ^ (p - 1)) with hleR | hgtR
        · rw [min_eq_left hleR, max_eq_right hge0]
        · rw [min_eq_right hgtR, max_eq_right (Real.rpow_nonneg (Nat.cast_nonneg R) _),
            abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]
          linarith
    choose g hg_bd hg_dist using happrox
    have htend_eLp : Tendsto (fun j ↦ eLpNorm ((fun x ↦ g j x) - hR) (ENNReal.ofReal q) σ)
        atTop (𝓝 0) := by
      have hseq : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hseq' : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hseq
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hseq'
        (fun _ ↦ zero_le) (fun j ↦ ?_)
      rw [show (fun x ↦ g j x) - hR = -(hR - fun x ↦ g j x) by ext x; simp, eLpNorm_neg]
      exact hg_dist j
    have htend_meas : TendstoInMeasure σ (fun j x ↦ g j x) atTop hR :=
      tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hq0).ne' htend_eLp
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ := htend_meas.exists_seq_tendsto_ae
    have hint_lim : Tendsto (fun j ↦ ∫ x, g (ψ j) x * G x ∂σ) atTop
        (𝓝 (∫ x, hR x * G x ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ (R : ℝ) ^ (p - 1) * G x)
        (fun j ↦ ((g (ψ j)).continuous.aestronglyMeasurable).mul hG_meas.aestronglyMeasurable)
        (hG_int.const_mul _) (fun j ↦ .of_forall fun x ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd (ψ j) x).1, abs_of_nonneg (hG_nn x)]
        exact mul_le_mul_of_nonneg_right (hg_bd (ψ j) x).2 (hG_nn x)
      · filter_upwards [hψ_ae] with x hx using hx.mul_const (G x)
    have hnorm_lim : Tendsto (fun j ↦ (eLpNorm (fun x ↦ g (ψ j) x) (ENNReal.ofReal q) σ).toReal)
        atTop (𝓝 (eLpNorm hR (ENNReal.ofReal q) σ).toReal) := by
      have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hconj.symm.lt.le
      have hdiff0 : Tendsto (fun j ↦ (eLpNorm ((fun x ↦ g (ψ j) x) - hR)
          (ENNReal.ofReal q) σ).toReal) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
            (htend_eLp.comp hψ_mono.tendsto_atTop)
      rw [Metric.tendsto_nhds] at hdiff0 ⊢
      intro ε hε
      filter_upwards [hdiff0 ε hε] with j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hj
      rw [Real.dist_eq, abs_lt]
      have htri1 : eLpNorm (fun x ↦ g (ψ j) x) (ENNReal.ofReal q) σ ≤
          eLpNorm ((fun x ↦ g (ψ j) x) - hR) (ENNReal.ofReal q) σ +
            eLpNorm hR (ENNReal.ofReal q) σ := by
        simpa [sub_add_cancel] using eLpNorm_add_le (p := ENNReal.ofReal q) (μ := σ)
          (f := (fun x ↦ g (ψ j) x) - hR) (g := hR) hq1
      have htri2 : eLpNorm hR (ENNReal.ofReal q) σ ≤
          eLpNorm ((fun x ↦ g (ψ j) x) - hR) (ENNReal.ofReal q) σ +
            eLpNorm (fun x ↦ g (ψ j) x) (ENNReal.ofReal q) σ := by
        have := eLpNorm_add_le (p := ENNReal.ofReal q) (μ := σ)
          (f := hR - fun x ↦ g (ψ j) x) (g := fun x ↦ g (ψ j) x) hq1
        rw [sub_add_cancel, show hR - (fun x ↦ g (ψ j) x) = -((fun x ↦ g (ψ j) x) - hR) by
          ext x; simp, eLpNorm_neg] at this
        exact this
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨((hcont_mem (g (ψ j))).sub hhR_mem).eLpNorm_lt_top.ne, hhR_mem.eLpNorm_lt_top.ne⟩) htri1
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨((hcont_mem (g (ψ j))).sub hhR_mem).eLpNorm_lt_top.ne,
          (hcont_mem (g (ψ j))).eLpNorm_lt_top.ne⟩) htri2
      rw [ENNReal.toReal_add ((hcont_mem (g (ψ j))).sub hhR_mem).eLpNorm_lt_top.ne
        hhR_mem.eLpNorm_lt_top.ne] at h1
      rw [ENNReal.toReal_add ((hcont_mem (g (ψ j))).sub hhR_mem).eLpNorm_lt_top.ne
        (hcont_mem (g (ψ j))).eLpNorm_lt_top.ne] at h2
      constructor <;> linarith
    have hhR_int_le : ∫ x, hR x * G x ∂σ ≤ (eLpNorm hR (ENNReal.ofReal q) σ).toReal * M :=
      le_of_tendsto_of_tendsto hint_lim (hnorm_lim.mul_const M) (.of_forall fun j ↦ by
        dsimp only []
        rw [hG_cont (g (ψ j))]; exact (le_abs_self _).trans (hΛ₀_bd (g (ψ j))))
    have hGR_mem : MemLp GR (ENNReal.ofReal p) σ :=
      MemLp.of_bound hGR_meas.aestronglyMeasurable (R : ℝ)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hGR_nn x)]; exact hGR_le x)
    have hGR_pow_eq : ∀ x, GR x ^ p = hR x * GR x := fun x ↦ by
      dsimp only [hR]
      rcases (hGR_nn x).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hp0.ne', mul_zero]
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    have hhR_pow_eq : ∀ x, |hR x| ^ q = GR x ^ p := fun x ↦ by
      rw [abs_of_nonneg (hhR_nn x)]
      dsimp only [hR]
      rw [← Real.rpow_mul (hGR_nn x), hconj.sub_one_mul_conj]
    let I : ℝ := ∫ x, GR x ^ p ∂σ
    have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ Real.rpow_nonneg (hGR_nn x) p
    have hI_eq_hR : (eLpNorm hR (ENNReal.ofReal q) σ).toReal = I ^ (1 / q) := by
      have h := integral_abs_rpow_eq_eLpNorm_rpow hq0 hhR_mem
      have heq : ∫ x, |hR x| ^ q ∂σ = I := integral_congr_ae (.of_forall hhR_pow_eq)
      rw [heq] at h
      calc (eLpNorm hR (ENNReal.ofReal q) σ).toReal
          = ((eLpNorm hR (ENNReal.ofReal q) σ).toReal ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ = I ^ (1 / q) := by rw [← h]
    have hI_le : I ≤ I ^ (1 / q) * M := by
      rw [← hI_eq_hR]
      refine le_trans ?_ hhR_int_le
      refine integral_mono ?_ (hG_int.bdd_mul hhR_meas.aestronglyMeasurable
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hhR_nn x)]; exact hhR_le x))
        fun x ↦ ?_
      · exact (hGR_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top).congr (.of_forall fun x ↦ by
            simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le, abs_of_nonneg (hGR_nn x)])
      · rw [hGR_pow_eq x]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hhR_nn x)
    have hI_le_Mp : I ≤ M ^ p := by
      rcases hI_nn.eq_or_lt with hI0 | hI_pos
      · rw [← hI0]; exact Real.rpow_nonneg hM p
      · have hIq : 0 < I ^ (1 / q) := Real.rpow_pos_of_pos hI_pos _
        have hIp : I ^ (1 / p) ≤ M := by
          have hdiv : I / I ^ (1 / q) ≤ M := (div_le_iff₀ hIq).mpr (by linarith)
          rwa [show I / I ^ (1 / q) = I ^ (1 / p) by
            nth_rw 1 [← Real.rpow_one I]
            rw [← Real.rpow_sub hI_pos, show 1 - 1 / q = 1 / p by
              have hinv := hconj.inv_add_inv_eq_one; rw [one_div, one_div]; linarith]] at hdiv
        calc I = (I ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul hI_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
          _ ≤ M ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hI_pos.le _) hIp hp0.le
    have hlin_eq : ∫⁻ x, ENNReal.ofReal (GR x) ^ p ∂σ = ENNReal.ofReal I := by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((hGR_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top).congr (.of_forall fun x ↦ by
            simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le, abs_of_nonneg (hGR_nn x)]))
        (.of_forall fun x ↦ Real.rpow_nonneg (hGR_nn x) p)]
      exact lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hGR_nn x) hp0.le
    rw [hlin_eq]; exact ENNReal.ofReal_le_ofReal hI_le_Mp
  have hG_lin_le : ∫⁻ x, ‖G x‖ₑ ^ p ∂σ ≤ ENNReal.ofReal (M ^ p) := by
    have hsup : (fun x ↦ ‖G x‖ₑ ^ p) =
        fun x ↦ ⨆ R : ℕ, ENNReal.ofReal (min (G x) (R : ℝ)) ^ p := by
      funext x
      rw [Real.eNorm_of_nonneg (hG_nn x)]
      refine le_antisymm ?_ (iSup_le fun R ↦ ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hp0.le)
      obtain ⟨R, hR⟩ := exists_nat_ge (G x)
      exact le_iSup_of_le R (by rw [min_eq_left hR])
    rw [hsup, lintegral_iSup (f := fun (R : ℕ) x ↦ ENNReal.ofReal (min (G x) (R : ℝ)) ^ p)
      (fun R ↦ ((ENNReal.continuous_ofReal.measurable.comp
        (hG_meas.min measurable_const)).pow_const p))
      (fun R₁ R₂ h12 x ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (min_le_min_left (G x) (Nat.cast_le.mpr h12))) hp0.le)]
    exact iSup_le hG_trunc
  have hG_eLp_le : eLpNorm G (ENNReal.ofReal p) σ ≤ ENNReal.ofReal M := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hG_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    calc (∫⁻ x, ‖G x‖ₑ ^ p ∂σ) ^ (1 / p)
        ≤ (ENNReal.ofReal (M ^ p)) ^ (1 / p) := ENNReal.rpow_le_rpow hG_lin_le (by positivity)
      _ = ENNReal.ofReal M := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM p) (by positivity),
          ← Real.rpow_mul hM, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hG_mem : MemLp G (ENNReal.ofReal p) σ :=
    memLp_iff.mpr (hG_eLp_le.trans_lt ENNReal.ofReal_lt_top)
  have hG_bd : (eLpNorm G (ENNReal.ofReal p) σ).toReal ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_eLp_le).trans_eq (ENNReal.toReal_ofReal hM)
  -- Step E: Extend weak convergence from `C(X, ℝ)` to all `h ∈ L^q(σ)`
  refine ⟨φ, G, hφ_mono, hG_nn, hG_mem, hG_bd, fun h hh ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hden : 0 < 3 * (M + 1) := by positivity
  obtain ⟨g, _, hg_dist, hg_cont, hg_mem⟩ := hh.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofReal_ne_top (ε := ENNReal.ofReal (ε / (3 * (M + 1))))
    (ENNReal.ofReal_pos.mpr (div_pos hε hden)).ne'
  have hg_dist_real : (eLpNorm (h - g) (ENNReal.ofReal q) σ).toReal ≤ ε / (3 * (M + 1)) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist).trans_eq
      (ENNReal.toReal_ofReal (div_pos hε hden).le)
  have hlim_g := Metric.tendsto_atTop.mp (hΛ₀_lim ⟨g, hg_cont⟩) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := hlim_g
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hFk_int := (integrable_mul_and_abs_integral_le hconj hh (hF_mem (φ k))).1
  have hgFk_int := (integrable_mul_and_abs_integral_le hconj hg_mem (hF_mem (φ k))).1
  have hG_int_h := (integrable_mul_and_abs_integral_le hconj hh hG_mem).1
  have hG_int_g := (integrable_mul_and_abs_integral_le hconj hg_mem hG_mem).1
  have h1 : |(∫ x, h x * F (φ k) x ∂σ) - ∫ x, g x * F (φ k) x ∂σ| < ε / 3 := by
    rw [← integral_sub hFk_int hgFk_int,
      show (fun x ↦ h x * F (φ k) x - g x * F (φ k) x) = fun x ↦ (h - g) x * F (φ k) x from
        funext fun x ↦ by simp [sub_mul]]
    calc |∫ x, (h - g) x * F (φ k) x ∂σ|
        ≤ (eLpNorm (h - g) (ENNReal.ofReal q) σ).toReal *
            (eLpNorm (F (φ k)) (ENNReal.ofReal p) σ).toReal :=
          (integrable_mul_and_abs_integral_le hconj (hh.sub hg_mem) (hF_mem (φ k))).2
      _ ≤ (ε / (3 * (M + 1))) * M :=
          mul_le_mul hg_dist_real (hF_bd (φ k)) ENNReal.toReal_nonneg (by positivity)
      _ < ε / 3 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : |(∫ x, h x * G x ∂σ) - ∫ x, g x * G x ∂σ| < ε / 3 := by
    rw [← integral_sub hG_int_h hG_int_g,
      show (fun x ↦ h x * G x - g x * G x) = fun x ↦ (h - g) x * G x from
        funext fun x ↦ by simp [sub_mul]]
    calc |∫ x, (h - g) x * G x ∂σ|
        ≤ (eLpNorm (h - g) (ENNReal.ofReal q) σ).toReal *
            (eLpNorm G (ENNReal.ofReal p) σ).toReal :=
          (integrable_mul_and_abs_integral_le hconj (hh.sub hg_mem) hG_mem).2
      _ ≤ (ε / (3 * (M + 1))) * M :=
          mul_le_mul hg_dist_real hG_bd ENNReal.toReal_nonneg (by positivity)
      _ < ε / 3 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 : |(∫ x, g x * F (φ k) x ∂σ) - ∫ x, g x * G x ∂σ| < ε / 3 := by
    have := hN k hk; rw [Real.dist_eq, ← hG_cont ⟨g, hg_cont⟩] at this; exact this
  have htri : |(∫ x, h x * F (φ k) x ∂σ) - ∫ x, h x * G x ∂σ| ≤
      |(∫ x, h x * F (φ k) x ∂σ) - ∫ x, g x * F (φ k) x ∂σ| +
      |(∫ x, g x * F (φ k) x ∂σ) - ∫ x, g x * G x ∂σ| +
      |(∫ x, h x * G x ∂σ) - ∫ x, g x * G x ∂σ| := by
    have ha := abs_add_le
      ((∫ x, h x * F (φ k) x ∂σ) - ∫ x, g x * F (φ k) x ∂σ)
      (((∫ x, g x * F (φ k) x ∂σ) - ∫ x, g x * G x ∂σ) -
        ((∫ x, h x * G x ∂σ) - ∫ x, g x * G x ∂σ))
    have hb := abs_sub
      ((∫ x, g x * F (φ k) x ∂σ) - ∫ x, g x * G x ∂σ)
      ((∫ x, h x * G x ∂σ) - ∫ x, g x * G x ∂σ)
    have hrew : ((∫ x, h x * F (φ k) x ∂σ) - ∫ x, g x * F (φ k) x ∂σ) +
        (((∫ x, g x * F (φ k) x ∂σ) - ∫ x, g x * G x ∂σ) -
          ((∫ x, h x * G x ∂σ) - ∫ x, g x * G x ∂σ)) =
        (∫ x, h x * F (φ k) x ∂σ) - ∫ x, h x * G x ∂σ := by ring
    rw [hrew] at ha
    linarith
  linarith

end WeakCompactness

/-! ### Section 3: Egorov Identification of Weak and Almost-Everywhere Limits -/

section EgorovIdentification

/-- **Egorov identification of weak and almost-everywhere limits**: on a finite measure space,
if $F_k \rightharpoonup G'$ weakly in $L^p(\sigma)$ and $F_k \to G$ pointwise $\sigma$-almost
everywhere, then $G' = G$ $\sigma$-almost everywhere. -/
theorem ae_eq_of_weak_tendsto_of_ae_tendsto {X : Type*} [MeasurableSpace X] {σ : Measure X}
    [IsFiniteMeasure σ] {p q : ℝ} (hconj : p.HolderConjugate q) {F : ℕ → X → ℝ} {G G' : X → ℝ}
    (hF_mem : ∀ k, MemLp (F k) (ENNReal.ofReal p) σ)
    (hG_mem : MemLp G (ENNReal.ofReal p) σ)
    (hG'_mem : MemLp G' (ENNReal.ofReal p) σ)
    (hweak : ∀ h : X → ℝ, MemLp h (ENNReal.ofReal q) σ →
      Tendsto (fun k ↦ ∫ x, h x * F k x ∂σ) atTop (𝓝 (∫ x, h x * G' x ∂σ)))
    (hae : ∀ᵐ x ∂σ, Tendsto (fun k ↦ F k x) atTop (𝓝 (G x))) :
    G' =ᵐ[σ] G := by
  have hegorov : ∀ m : ℕ, ∃ t : Set X, MeasurableSet t ∧
      σ t ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) ∧ TendstoUniformlyOn F G atTop tᶜ := fun m ↦
    tendstoUniformlyOn_of_ae_tendsto' (fun k ↦ (hF_mem k).aestronglyMeasurable) hae
      (ENNReal.ofReal_pos.mpr (by positivity))
  choose t ht_meas ht_vol ht_unif using hegorov
  let D : X → ℝ := (hG'_mem.sub hG_mem).aestronglyMeasurable.mk (G' - G)
  have hD_ae : G' - G =ᵐ[σ] D := (hG'_mem.sub hG_mem).aestronglyMeasurable.ae_eq_mk
  have hD_meas : Measurable D :=
    (hG'_mem.sub hG_mem).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae_compl : ∀ m : ℕ, ∀ᵐ x ∂σ, x ∈ (t m)ᶜ → G' x = G x := by
    intro m
    let h : X → ℝ := (t m)ᶜ.indicator (fun x ↦ if 0 ≤ D x then 1 else -1)
    have hh_meas : Measurable h :=
      (Measurable.ite (measurableSet_Ici.preimage hD_meas) measurable_const
        measurable_const).indicator (ht_meas m).compl
    have hh_bd : ∀ x, |h x| ≤ 1 := fun x ↦ by
      dsimp only [h]; by_cases hx : x ∈ (t m)ᶜ
      · rw [indicator_of_mem hx]; split_ifs <;> norm_num
      · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
    have hh_mem : MemLp h (ENNReal.ofReal q) σ :=
      MemLp.of_bound hh_meas.aestronglyMeasurable 1
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh_bd x)
    have hlim_G : Tendsto (fun k ↦ ∫ x, h x * F k x ∂σ) atTop (𝓝 (∫ x, h x * G x ∂σ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hden : 0 < (σ univ).toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := σ univ)]
      have hN := (Metric.tendstoUniformlyOn_iff.mp (ht_unif m))
        (ε / ((σ univ).toReal + 1)) (div_pos hε hden)
      rw [Filter.eventually_atTop] at hN
      obtain ⟨N₀, hN₀⟩ := hN
      refine ⟨N₀, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub (integrable_mul_and_abs_integral_le hconj hh_mem
            (hF_mem k)).1 (integrable_mul_and_abs_integral_le hconj hh_mem hG_mem).1]
      calc |∫ x, (h x * F k x - h x * G x) ∂σ|
          ≤ ∫ x, |h x * F k x - h x * G x| ∂σ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : X, (ε / ((σ univ).toReal + 1)) ∂σ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (.of_forall fun x ↦ ?_)
            dsimp only []
            by_cases hx : x ∈ (t m)ᶜ
            · rw [← mul_sub, abs_mul]
              calc |h x| * |F k x - G x| ≤ 1 * |F k x - G x| :=
                    mul_le_mul_of_nonneg_right (hh_bd x) (abs_nonneg _)
                _ = dist (G x) (F k x) := by rw [one_mul, Real.dist_eq, abs_sub_comm]
                _ ≤ ε / ((σ univ).toReal + 1) := (hN₀ k hk x hx).le
            · simp only [h, indicator_of_notMem hx, zero_mul, sub_self, abs_zero]
              exact (div_pos hε hden).le
        _ = (σ univ).toReal * (ε / ((σ univ).toReal + 1)) := by
            rw [integral_const, smul_eq_mul, measureReal_def]
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
    have heq_int : ∫ x, h x * G' x ∂σ = ∫ x, h x * G x ∂σ :=
      tendsto_nhds_unique (hweak h hh_mem) hlim_G
    have hdiff_zero : ∫ x, (t m)ᶜ.indicator (fun x ↦ |G' x - G x|) x ∂σ = 0 := by
      have hae_eq : (fun x ↦ (t m)ᶜ.indicator (fun x ↦ |G' x - G x|) x) =ᵐ[σ]
          fun x ↦ h x * (G' x - G x) := by
        filter_upwards [hD_ae] with x hx
        dsimp only [h]
        by_cases hxm : x ∈ (t m)ᶜ
        · rw [indicator_of_mem hxm, indicator_of_mem hxm]
          have hx' : G' x - G x = D x := hx
          rw [hx']; split_ifs with h0
          · rw [one_mul, abs_of_nonneg h0]
          · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
        · rw [indicator_of_notMem hxm, indicator_of_notMem hxm, zero_mul]
      rw [integral_congr_ae hae_eq, show (fun x ↦ h x * (G' x - G x)) =
          fun x ↦ h x * G' x - h x * G x from funext fun x ↦ by ring,
        integral_sub (integrable_mul_and_abs_integral_le hconj hh_mem hG'_mem).1
          (integrable_mul_and_abs_integral_le hconj hh_mem hG_mem).1, heq_int, sub_self]
    have hdiff_int : Integrable (fun x ↦ (t m)ᶜ.indicator (fun x ↦ |G' x - G x|) x) σ := by
      have h1 := ((hG'_mem.sub hG_mem).integrable (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hconj.lt.le)).abs
      exact h1.indicator (ht_meas m).compl
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun x ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) x) hdiff_int).mp hdiff_zero]
      with x hx hxm
    simp only [Pi.zero_apply, indicator_of_mem hxm, abs_eq_zero] at hx
    exact sub_eq_zero.mp hx
  have hnull : σ (⋂ m : ℕ, t m) = 0 := by
    have hseq : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq' : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hseq
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hseq'
      fun m ↦ (measure_mono (iInter_subset t m)).trans (ht_vol m)) zero_le
  have hnot_all : ∀ᵐ x ∂σ, ∃ m : ℕ, x ∈ (t m)ᶜ := by
    rw [ae_iff]
    convert hnull using 2
    ext x; simp
  filter_upwards [ae_all_iff.mpr hae_compl, hnot_all] with x hx ⟨m, hm⟩
  exact hx m hm

end EgorovIdentification

/-! ### Section 4: Brezis–Lieb Missing-Mass Lemma in $L^p$ (`1 < p ≤ 2`) -/

section BrezisLieb

/-- Elementary power-splitting bound for `1 < p ≤ 2`: for every `ε > 0`, there exists `C > 0`
such that `|(|a + b|^p - |a|^p - |b|^p)| ≤ ε * |a|^p + C * |b|^p` for all `a, b : ℝ`. -/
private lemma exists_abs_rpow_add_sub_le {p ε : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) :
    ∃ C > 0, ∀ a b : ℝ, |(|a + b| ^ p - |a| ^ p - |b| ^ p)| ≤ ε * |a| ^ p + C * |b| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  let q : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
    dsimp only [q]; field_simp [hp0.ne', hp1_pos.ne']; ring⟩
  have hq0 : 0 < q := hconj.symm.pos
  have hstep1 : ∀ a b : ℝ, |(|a + b| ^ p - |a| ^ p)| ≤ p * (|a| + |b|) ^ (p - 1) * |b| := by
    intro a b
    have hdiff : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ^ p - u ^ p ≤ p * v ^ (p - 1) * (v - u) := by
      intro u v hu huv
      rcases huv.eq_or_lt with rfl | hlt
      · simp
      · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc u v) :=
          (Real.continuous_rpow_const hp0.le).continuousOn
        have hder : ∀ t ∈ Ioo u v, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
          fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hu ht.1).ne')
        obtain ⟨c, ⟨huc, hcv⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
          (fun t ↦ p * t ^ (p - 1)) hlt hcont hder
        have hslope : v ^ p - u ^ p = p * c ^ (p - 1) * (v - u) := by
          rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        rw [hslope]
        have hc0 : 0 ≤ c := hu.trans huc.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hc0 hcv.le hp1_pos.le) hp0.le) (sub_nonneg.mpr huv)
    rcases le_total |a| |a + b| with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _) hle hp0.le))]
      calc |a + b| ^ p - |a| ^ p
          ≤ p * |a + b| ^ (p - 1) * (|a + b| - |a|) := hdiff _ _ (abs_nonneg _) hle
        _ ≤ p * (|a| + |b|) ^ (p - 1) * |b| := by
            have h1 : |a + b| ≤ |a| + |b| := abs_add_le a b
            have h2 : |a + b| - |a| ≤ |b| := by linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) h1 hp1_pos.le) hp0.le) h2
              (sub_nonneg.mpr hle) (by positivity)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow (abs_nonneg _) hle hp0.le))]
      calc |a| ^ p - |a + b| ^ p
          ≤ p * |a| ^ (p - 1) * (|a| - |a + b|) := hdiff _ _ (abs_nonneg _) hle
        _ ≤ p * (|a| + |b|) ^ (p - 1) * |b| := by
            have h1 : |a| ≤ |a| + |b| := le_add_of_nonneg_right (abs_nonneg b)
            have h2 : |a| - |a + b| ≤ |b| := by
              have hsub := abs_sub_abs_le_abs_sub a (-b)
              rw [sub_neg_eq_add, abs_neg] at hsub
              linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) h1 hp1_pos.le) hp0.le) h2
              (sub_nonneg.mpr hle) (by positivity)
  let C : ℝ := (p * (q * ε) ^ (-(1 / q))) ^ p / p + p + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun a b ↦ ?_⟩
  have hsubadd : (|a| + |b|) ^ (p - 1) ≤ |a| ^ (p - 1) + |b| ^ (p - 1) :=
    Real.rpow_add_le_add_rpow (abs_nonneg a) (abs_nonneg b) hp1_pos.le (by linarith)
  have htri : |(|a + b| ^ p - |a| ^ p - |b| ^ p)| ≤ |(|a + b| ^ p - |a| ^ p)| + |b| ^ p := by
    have h1 := abs_sub (|a + b| ^ p - |a| ^ p) (|b| ^ p)
    rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg b) p)] at h1
  have hyoung : p * |a| ^ (p - 1) * |b| ≤
      ε * |a| ^ p + (p * (q * ε) ^ (-(1 / q))) ^ p / p * |b| ^ p := by
    let α : ℝ := (q * ε) ^ (1 / q) * |a| ^ (p - 1)
    let β : ℝ := p * (q * ε) ^ (-(1 / q)) * |b|
    have hprod : α * β = p * |a| ^ (p - 1) * |b| := by
      dsimp only [α, β]
      have hcancel : (q * ε) ^ (1 / q) * (q * ε) ^ (-(1 / q)) = 1 := by
        rw [← Real.rpow_add (mul_pos hq0 hε), add_neg_cancel, Real.rpow_zero]
      calc (q * ε) ^ (1 / q) * |a| ^ (p - 1) * (p * (q * ε) ^ (-(1 / q)) * |b|)
          = ((q * ε) ^ (1 / q) * (q * ε) ^ (-(1 / q))) * (p * |a| ^ (p - 1) * |b|) := by ring
        _ = _ := by rw [hcancel, one_mul]
    have hy := Real.young_inequality_of_nonneg (a := α) (b := β) (p := q) (q := p)
      (by positivity) (by positivity) hconj.symm
    rw [hprod] at hy
    have hαq : α ^ q / q = ε * |a| ^ p := by
      dsimp only [α]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (mul_pos hq0 hε).le, one_div_mul_cancel hq0.ne', Real.rpow_one,
        ← Real.rpow_mul (abs_nonneg a), hconj.sub_one_mul_conj]
      field_simp [hq0.ne']
    have hβp : β ^ p / p = (p * (q * ε) ^ (-(1 / q))) ^ p / p * |b| ^ p := by
      dsimp only [β]
      rw [Real.mul_rpow (by positivity) (abs_nonneg b), mul_div_right_comm]
    linarith
  have hbp : |b| ^ (p - 1) * |b| = |b| ^ p := by
    rcases (abs_nonneg b).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hp0.ne', mul_zero]
    · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  calc |(|a + b| ^ p - |a| ^ p - |b| ^ p)|
      ≤ p * (|a| + |b|) ^ (p - 1) * |b| + |b| ^ p := by linarith [hstep1 a b]
    _ ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |b| + |b| ^ p := by gcongr
    _ = p * |a| ^ (p - 1) * |b| + (p + 1) * |b| ^ p := by
        calc p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |b| + |b| ^ p
            = p * |a| ^ (p - 1) * |b| + p * (|b| ^ (p - 1) * |b|) + |b| ^ p := by ring
          _ = _ := by rw [hbp]; ring
    _ ≤ ε * |a| ^ p + C * |b| ^ p := by dsimp only [C]; linarith

/-- **Brezis–Lieb missing-mass lemma in $L^p$ (`1 < p ≤ 2`)**: if `F k` is uniformly bounded in
$L^p(X, \sigma)$ and converges pointwise $\sigma$-almost everywhere to `G ∈ L^p(X, σ)`, then
`(∫ x, |F k x| ^ p ∂σ) - (∫ x, |F k x - G x| ^ p ∂σ) → ∫ x, |G x| ^ p ∂σ`. -/
theorem tendsto_integral_rpow_sub_of_ae_tendsto {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {p M : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {F : ℕ → X → ℝ} {G : X → ℝ}
    (hF_mem : ∀ k, MemLp (F k) (ENNReal.ofReal p) σ)
    (hF_bd : ∀ k, (eLpNorm (F k) (ENNReal.ofReal p) σ).toReal ≤ M)
    (hG_mem : MemLp G (ENNReal.ofReal p) σ)
    (hae : ∀ᵐ x ∂σ, Tendsto (fun k ↦ F k x) atTop (𝓝 (G x))) :
    Tendsto (fun k ↦ (∫ x, |F k x| ^ p ∂σ) - ∫ x, |F k x - G x| ^ p ∂σ)
      atTop (𝓝 (∫ x, |G x| ^ p ∂σ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hint_pow : ∀ {f : X → ℝ}, MemLp f (ENNReal.ofReal p) σ →
      Integrable (fun x ↦ |f x| ^ p) σ := fun hf ↦
    (hf.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top).congr (.of_forall fun x ↦ by
      simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le])
  have hint_sub : ∀ k, Integrable (fun x ↦ |F k x - G x| ^ p) σ := fun k ↦
    hint_pow ((hF_mem k).sub hG_mem)
  let B : ℝ := (max M 0 + (eLpNorm G (ENNReal.ofReal p) σ).toReal) ^ p
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (add_nonneg (le_max_right _ _) ENNReal.toReal_nonneg) p
  have hdiff_bd : ∀ k, ∫ x, |F k x - G x| ^ p ∂σ ≤ B := by
    intro k
    change ∫ x, |(F k - G) x| ^ p ∂σ ≤ B
    rw [integral_abs_rpow_eq_eLpNorm_rpow hp0 ((hF_mem k).sub hG_mem)]
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ hp0.le
    have htri : eLpNorm (F k - G) (ENNReal.ofReal p) σ ≤
        eLpNorm (F k) (ENNReal.ofReal p) σ + eLpNorm G (ENNReal.ofReal p) σ := by
      simpa [sub_eq_add_neg, eLpNorm_neg] using
        eLpNorm_add_le (f := F k) (g := -G) (p := ENNReal.ofReal p) (μ := σ) hp_ge1
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hF_mem k).eLpNorm_lt_top.ne, hG_mem.eLpNorm_lt_top.ne⟩) htri
    rw [ENNReal.toReal_add (hF_mem k).eLpNorm_lt_top.ne hG_mem.eLpNorm_lt_top.ne] at htr
    exact htr.trans (by gcongr; exact (hF_bd k).trans (le_max_left _ _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (B + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_rpow_add_sub_le hp1 hp2 hδ
  let W : ℕ → X → ℝ := fun k x ↦
    max (|(|F k x| ^ p - |F k x - G x| ^ p - |G x| ^ p)| - δ * |F k x - G x| ^ p) 0
  have hW_int : ∀ k, Integrable (W k) σ := fun k ↦
    (((((hint_pow (hF_mem k)).sub (hint_sub k)).sub (hint_pow hG_mem)).abs).sub
      ((hint_sub k).const_mul δ)).sup (integrable_zero _ _ _)
  have hW_lim : Tendsto (fun k ↦ ∫ x, W k x ∂σ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := σ)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C * |G x| ^ p)
      (fun k ↦ (hW_int k).aestronglyMeasurable) ((hint_pow hG_mem).const_mul C)
      (fun k ↦ .of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg _) p))
      have hpt := hC (F k x - G x) (G x)
      rw [sub_add_cancel] at hpt
      linarith
    · filter_upwards [hae] with x hx
      have h1 : Tendsto (fun k ↦ |F k x| ^ p) atTop (𝓝 (|G x| ^ p)) :=
        ((Real.continuous_rpow_const hp0.le).comp continuous_abs).continuousAt.tendsto.comp hx
      have h2 : Tendsto (fun k ↦ |F k x - G x| ^ p) atTop (𝓝 0) := by
        have hsub : Tendsto (fun k ↦ F k x - G x) atTop (𝓝 0) := by
          simpa using hx.sub_const (G x)
        simpa only [Function.comp_def, abs_zero, Real.zero_rpow hp0.ne'] using
          ((Real.continuous_rpow_const hp0.le).comp continuous_abs).continuousAt.tendsto.comp hsub
      have h3 : Tendsto (fun k ↦ |(|F k x| ^ p - |F k x - G x| ^ p - |G x| ^ p)| -
          δ * |F k x - G x| ^ p) atTop (𝓝 0) := by
        simpa using ((h1.sub h2).sub_const (|G x| ^ p)).abs.sub (h2.const_mul δ)
      simpa [W] using h3.max (tendsto_const_nhds (x := (0 : ℝ)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hW_lim) (ε / 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hrew : (∫ x, |F k x| ^ p ∂σ) - (∫ x, |F k x - G x| ^ p ∂σ) - ∫ x, |G x| ^ p ∂σ =
      ∫ x, (|F k x| ^ p - |F k x - G x| ^ p - |G x| ^ p) ∂σ := by
    have h1 := integral_sub (hint_pow (hF_mem k)) (hint_sub k)
    have h2 := integral_sub ((hint_pow (hF_mem k)).sub (hint_sub k)) (hint_pow hG_mem)
    dsimp only [Pi.sub_apply] at h2
    linarith
  rw [hrew]
  have hW_bd : ∫ x, W k x ∂σ < ε / 2 := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ le_max_right _ _)] at this
  calc |∫ x, (|F k x| ^ p - |F k x - G x| ^ p - |G x| ^ p) ∂σ|
      ≤ ∫ x, |(|F k x| ^ p - |F k x - G x| ^ p - |G x| ^ p)| ∂σ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (W k x + δ * |F k x - G x| ^ p) ∂σ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          ((hW_int k).add ((hint_sub k).const_mul δ)) (.of_forall fun x ↦ ?_)
        linarith [le_max_left
          (|(|F k x| ^ p - |F k x - G x| ^ p - |G x| ^ p)| - δ * |F k x - G x| ^ p) 0]
    _ = (∫ x, W k x ∂σ) + δ * ∫ x, |F k x - G x| ^ p ∂σ := by
        rw [integral_add (hW_int k) ((hint_sub k).const_mul δ), integral_const_mul]
    _ < ε / 2 + δ * B := by
        have h1 := mul_le_mul_of_nonneg_left (hdiff_bd k) hδ.le
        linarith
    _ ≤ ε := by
        have h2 : δ * B ≤ ε / 2 := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith

end BrezisLieb

end PaperLib.SharpHLS
