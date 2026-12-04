module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.WeightedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Distribution.TestFunction.Lp

/-!
# Exponentially Decaying Schwartz–Bruhat Functions on $\mathbb{R}_{>0}$ and Density

This module defines the space $\mathcal{S}_E(\mathbb{R}_{>0})$ of smooth functions on
$\mathbb{R}_{>0}$ of rapid exponential decay (in the multiplicative variable, i.e., functions
whose logarithmic pullback $\xi \mapsto \phi(e^\xi)$ is smooth and decays faster than every
exponential $e^{-c |\xi|}$ together with all its derivatives), together with the support
subspace $\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty))$ for $a > 1$, and proves:

* `PaperLib.HardySobolev.HasExponentialDecayPosReal`: membership predicate for
  $\mathcal{S}_E(\mathbb{R}_{>0})$ (and `PaperLib.HardySobolev.expSchwartzSubmodule`, its
  $\mathbb{C}$-vector space);
* smooth compactly supported functions in $(0, \infty)$ (respectively in $(1/a, \infty)$) lie
  in $\mathcal{S}_E(\mathbb{R}_{>0})$ (respectively in
  $\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty))$);
* every $\phi \in \mathcal{S}_E(\mathbb{R}_{>0})$ embeds into $W_b^{2N, 2}(\mathbb{R}_{>0})$
  for every $b \in \mathbb{R}$ and $N \in \mathbb{N}$ via `expSchwartzToBLineSobolev`;
* **Density on $\mathbb{R}_{>0}$**: $\mathcal{S}_E(\mathbb{R}_{>0})$ is dense in
  $W_b^{2N, 2}(\mathbb{R}_{>0})$ (`denseRange_expSchwartzToBLineSobolev`);
* **Support-subspace closure**: for every $a, b \in \mathbb{R}$ and $N \in \mathbb{N}$, the
  closure in $W_b^{2N, 2}(\mathbb{R}_{>0})$ of $\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty))$
  equals the closed subspace $M_{\rho_{a,+}} W_b^{2N, 2}(\mathbb{R}_{>0})$
  (`closure_expSchwartzUpper_eq_upperSubmodule`), and analogously on $(1/a, 1)$
  (`closure_expSchwartzInterval_eq_intervalSubmodule`) and $(1, \infty)$.

## Main declarations

* `PaperLib.HardySobolev.HasExponentialDecayPosReal`: smooth rapid exponential decay on
  $\mathbb{R}_{>0}$.
* `PaperLib.HardySobolev.expSchwartzSubmodule`: $\mathbb{C}$-submodule of
  $\mathcal{S}_E(\mathbb{R}_{>0})$.
* `PaperLib.HardySobolev.expSchwartzUpperSubmodule`: image of
  $\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty))$ in $W_b^{2N, 2}(\mathbb{R}_{>0})$.
* `PaperLib.HardySobolev.denseRange_expSchwartzToBLineSobolev`: density of
  $\mathcal{S}_E(\mathbb{R}_{>0})$ in $W_b^{2N, 2}(\mathbb{R}_{>0})$.
* `PaperLib.HardySobolev.closure_expSchwartzUpper_eq_upperSubmodule`:
  $\overline{\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty))} =
  M_{\rho_{a,+}} W_b^{2N, 2}(\mathbb{R}_{>0})$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace PaperLib.HardySobolev

/-! ### Exponentially decaying Schwartz–Bruhat functions on $\mathbb{R}_{>0}$ -/

section ExpSchwartzDef

/-- A function $\phi : \mathbb{R} \to \mathbb{C}$ lies in the exponential-decay Schwartz–Bruhat
space $\mathcal{S}_E(\mathbb{R}_{>0})$ if it vanishes on $(-\infty, 0]$, its logarithmic pullback
$\psi(\xi) = \phi(e^\xi)$ is $C^\infty(\mathbb{R}, \mathbb{C})$, and for every $c \in \mathbb{R}$
and every derivative order $m \in \mathbb{N}$, $e^{c |\xi|} \|\psi^{(m)}(\xi)\|$ is bounded on
$\mathbb{R}$. -/
@[expose]
def HasExponentialDecayPosReal (φ : ℝ → ℂ) : Prop :=
  (∀ t ≤ 0, φ t = 0) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ φ (Real.exp ξ)) ∧
    ∀ (c : ℝ) (m : ℕ), ∃ C : ℝ, ∀ ξ : ℝ,
      Real.exp (c * |ξ|) * ‖iteratedDeriv m (fun u : ℝ ↦ φ (Real.exp u)) ξ‖ ≤ C

theorem hasExponentialDecayPosReal_def (φ : ℝ → ℂ) :
    HasExponentialDecayPosReal φ ↔
      (∀ t ≤ 0, φ t = 0) ∧
        ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ φ (Real.exp ξ)) ∧
        ∀ (c : ℝ) (m : ℕ), ∃ C : ℝ, ∀ ξ : ℝ,
          Real.exp (c * |ξ|) * ‖iteratedDeriv m (fun u : ℝ ↦ φ (Real.exp u)) ξ‖ ≤ C := by
  exact Iff.rfl

/-- The zero function belongs to $\mathcal{S}_E(\mathbb{R}_{>0})$. -/
theorem hasExponentialDecayPosReal_zero : HasExponentialDecayPosReal (0 : ℝ → ℂ) := by
  refine ⟨fun _ _ ↦ rfl, contDiff_const, fun _ _ ↦ ⟨0, fun _ ↦ ?_⟩⟩
  simp

/-- Pointwise sum of two functions in $\mathcal{S}_E(\mathbb{R}_{>0})$ lies in
$\mathcal{S}_E(\mathbb{R}_{>0})$. -/
theorem HasExponentialDecayPosReal.add {φ ψ : ℝ → ℂ}
    (hφ : HasExponentialDecayPosReal φ) (hψ : HasExponentialDecayPosReal ψ) :
    HasExponentialDecayPosReal (φ + ψ) := by
  refine ⟨fun t ht ↦ by simp [hφ.1 t ht, hψ.1 t ht], hφ.2.1.add hψ.2.1, fun c m ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hφ.2.2 c m
  obtain ⟨C₂, hC₂⟩ := hψ.2.2 c m
  refine ⟨C₁ + C₂, fun ξ ↦ ?_⟩
  have hadd : iteratedDeriv m (fun u : ℝ ↦ (φ + ψ) (Real.exp u)) ξ =
      iteratedDeriv m (fun u : ℝ ↦ φ (Real.exp u)) ξ +
        iteratedDeriv m (fun u : ℝ ↦ ψ (Real.exp u)) ξ := by
    have h1 := hφ.2.1.contDiffAt (x := ξ)
    have h2 := hψ.2.1.contDiffAt (x := ξ)
    have hfun : (fun u : ℝ ↦ (φ + ψ) (Real.exp u)) =
        (fun u : ℝ ↦ φ (Real.exp u)) + (fun u : ℝ ↦ ψ (Real.exp u)) := rfl
    rw [hfun]
    exact iteratedDeriv_add (n := m)
      (h1.of_le (WithTop.coe_le_coe.mpr le_top)) (h2.of_le (WithTop.coe_le_coe.mpr le_top))
  rw [hadd]
  calc
    Real.exp (c * |ξ|) * ‖iteratedDeriv m (fun u : ℝ ↦ φ (Real.exp u)) ξ +
        iteratedDeriv m (fun u : ℝ ↦ ψ (Real.exp u)) ξ‖
        ≤ Real.exp (c * |ξ|) * (‖iteratedDeriv m (fun u : ℝ ↦ φ (Real.exp u)) ξ‖ +
          ‖iteratedDeriv m (fun u : ℝ ↦ ψ (Real.exp u)) ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
    _ = Real.exp (c * |ξ|) * ‖iteratedDeriv m (fun u : ℝ ↦ φ (Real.exp u)) ξ‖ +
        Real.exp (c * |ξ|) * ‖iteratedDeriv m (fun u : ℝ ↦ ψ (Real.exp u)) ξ‖ := mul_add _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ ξ) (hC₂ ξ)

/-- Scalar multiple of a function in $\mathcal{S}_E(\mathbb{R}_{>0})$ lies in
$\mathcal{S}_E(\mathbb{R}_{>0})$. -/
theorem HasExponentialDecayPosReal.smul (a : ℂ) {φ : ℝ → ℂ}
    (hφ : HasExponentialDecayPosReal φ) :
    HasExponentialDecayPosReal (a • φ) := by
  refine ⟨fun t ht ↦ by simp [hφ.1 t ht], hφ.2.1.const_smul a, fun c m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hφ.2.2 c m
  refine ⟨‖a‖ * max C 0, fun ξ ↦ ?_⟩
  have hsmul : iteratedDeriv m (fun u : ℝ ↦ (a • φ) (Real.exp u)) ξ =
      a • iteratedDeriv m (fun u : ℝ ↦ φ (Real.exp u)) ξ := by
    simp [Pi.smul_apply]
  rw [hsmul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hC ξ).trans (le_max_left C 0)) (norm_nonneg a)

/-- The $\mathbb{C}$-vector space $\mathcal{S}_E(\mathbb{R}_{>0})$ as a submodule of `ℝ → ℂ`. -/
def expSchwartzSubmodule : Submodule ℂ (ℝ → ℂ) where
  carrier := {φ | HasExponentialDecayPosReal φ}
  zero_mem' := hasExponentialDecayPosReal_zero
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' a _ hφ := hφ.smul a

/-- Membership characterization for `expSchwartzSubmodule`. -/
@[simp]
theorem mem_expSchwartzSubmodule {φ : ℝ → ℂ} :
    φ ∈ expSchwartzSubmodule ↔ HasExponentialDecayPosReal φ := by exact Iff.rfl

private lemma hasCompactSupport_iteratedDeriv {ψ : ℝ → ℂ} (hsupp : HasCompactSupport ψ) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m ψ) := by
  induction m with
  | zero => simpa using hsupp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- Any smooth compactly supported function $\psi : \mathbb{R} \to \mathbb{C}$ pulls back under
$t \mapsto \log t$ to an element of $\mathcal{S}_E(\mathbb{R}_{>0})$. -/
theorem hasExponentialDecayPosReal_comp_log {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : HasCompactSupport ψ) :
    HasExponentialDecayPosReal (fun t ↦ if 0 < t then ψ (Real.log t) else 0) := by
  have heq : (fun ξ : ℝ ↦ (if 0 < Real.exp ξ then ψ (Real.log (Real.exp ξ)) else 0)) = ψ := by
    ext ξ; simp [Real.exp_pos, Real.log_exp]
  refine ⟨fun t ht ↦ ite_eq_right_iff.mpr (fun h ↦ ((not_lt.mpr ht) h).elim), ?_, fun c m ↦ ?_⟩
  · rw [heq]; exact hψ
  · rw [heq]
    have hcont : Continuous (fun ξ : ℝ ↦ Real.exp (c * |ξ|) * ‖iteratedDeriv m ψ ξ‖) := by
      have hdm : Continuous (iteratedDeriv m ψ) := hψ.continuous_iteratedDeriv m (by simp)
      fun_prop
    have hsupp_d : HasCompactSupport (iteratedDeriv m ψ) := hasCompactSupport_iteratedDeriv hsupp m
    have hsupp_prod :
        HasCompactSupport (fun ξ : ℝ ↦ Real.exp (c * |ξ|) * ‖iteratedDeriv m ψ ξ‖) := by
      refine hsupp_d.mono' fun ξ hξ ↦ subset_tsupport _ ?_
      intro h0
      exact hξ (by simp [h0])
    obtain ⟨C, hC⟩ := hsupp_prod.exists_bound_of_continuous hcont
    exact ⟨C, fun ξ ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC ξ)⟩

/-- Every $\phi \in \mathcal{S}_E(\mathbb{R}_{>0})$ satisfies $e^{b \xi} \phi(e^\xi) \in
L^2(\mathbb{R}, \mu_{\mathrm{log}, N})$ for every $b \in \mathbb{R}$ and $N \in \mathbb{N}$. -/
theorem HasExponentialDecayPosReal.memLp_logPolyMeasure {φ : ℝ → ℂ}
    (hφ : HasExponentialDecayPosReal φ) (b : ℝ) (N : ℕ) :
    MemLp (logTransformFun b φ) 2 (logPolyMeasure N) := by
  have hcont : Continuous (logTransformFun b φ) := by
    have hfun : logTransformFun b φ =
        fun ξ : ℝ ↦ ((Real.exp (b * ξ) : ℝ) : ℂ) * φ (Real.exp ξ) :=
      funext (logTransformFun_def b φ)
    rw [hfun]
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul hφ.2.1.continuous
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hmeas_lp : Measurable (fun ξ ↦ ENNReal.ofReal (logPolyWeight N ξ)) :=
    ENNReal.measurable_ofReal.comp (measurable_logPolyWeight N)
  rw [logPolyMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmeas_lp.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let c : ℝ := |b| + (N : ℝ) + 1
  obtain ⟨C, hC⟩ := hφ.2.2 c 0
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [abs_zero, mul_zero, Real.exp_zero, one_mul, iteratedDeriv_zero] at h0
    exact (norm_nonneg _).trans h0
  have hdom_int : Integrable (fun ξ : ℝ ↦ (C ^ 2 * (2 : ℝ) ^ N) * Real.exp (-|ξ|)) volume := by
    have h1 : Integrable (fun ξ : ℝ ↦ Real.exp (-|ξ|)) volume := by
      have hpos : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ)) (Ici (0 : ℝ)) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
      have hneg : IntegrableOn (fun ξ : ℝ ↦ Real.exp ξ) (Iic (0 : ℝ)) volume := by
        simpa using integrableOn_exp_mul_Iic (a := 1) (by norm_num) 0
      rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
      refine ⟨hneg.congr_fun (fun ξ hξ ↦ by simp [abs_of_nonpos hξ]) measurableSet_Iic,
        hpos.congr_fun (fun ξ hξ ↦ by simp [abs_of_nonneg hξ]) measurableSet_Ici⟩
    exact h1.const_mul _
  refine hdom_int.mono' (by
    have h1 : Continuous (fun ξ ↦ (ENNReal.ofReal (logPolyWeight N ξ)).toReal •
        ‖logTransformFun b φ ξ‖ ^ 2) := by
      have heq : (fun ξ ↦ (ENNReal.ofReal (logPolyWeight N ξ)).toReal •
          ‖logTransformFun b φ ξ‖ ^ 2) =
          fun ξ ↦ logPolyWeight N ξ * ‖logTransformFun b φ ξ‖ ^ 2 := by
        ext ξ; rw [smul_eq_mul, ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ)]
      rw [heq]
      exact (continuous_logPolyWeight N).mul (hcont.norm.pow 2)
    exact h1.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
  rw [smul_eq_mul, ENNReal.toReal_ofReal (logPolyWeight_nonneg N ξ),
    Real.norm_of_nonneg (mul_nonneg (logPolyWeight_nonneg N ξ) (sq_nonneg _))]
  have hφ_bd : ‖φ (Real.exp ξ)‖ ≤ C * Real.exp (-c * |ξ|) := by
    have h0 := hC ξ
    rw [iteratedDeriv_zero] at h0
    calc
      ‖φ (Real.exp ξ)‖ = Real.exp (-c * |ξ|) * (Real.exp (c * |ξ|) * ‖φ (Real.exp ξ)‖) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (-c * |ξ|) * C := mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
      _ = C * Real.exp (-c * |ξ|) := mul_comm _ _
  have hlog_bd : ‖logTransformFun b φ ξ‖ ≤ C * Real.exp ((|b| - c) * |ξ|) := by
    rw [logTransformFun_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hb : Real.exp (b * ξ) ≤ Real.exp (|b| * |ξ|) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul b ξ))
    calc
      Real.exp (b * ξ) * ‖φ (Real.exp ξ)‖
          ≤ Real.exp (|b| * |ξ|) * (C * Real.exp (-c * |ξ|)) :=
          mul_le_mul hb hφ_bd (norm_nonneg _) (Real.exp_pos _).le
      _ = C * Real.exp ((|b| - c) * |ξ|) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hpoly_bd : logPolyWeight N ξ ≤ (2 : ℝ) ^ N * Real.exp (2 * (N : ℝ) * |ξ|) := by
    have h1 := logPolyWeight_le_one_add_sq_pow N ξ
    have h2 : 1 + ξ ^ 2 ≤ 2 * Real.exp (2 * |ξ|) := by
      have hexp : 1 + 2 * |ξ| + (2 * |ξ|) ^ 2 / 2 ≤ Real.exp (2 * |ξ|) := by
        have h := Real.sum_le_exp_of_nonneg (x := 2 * |ξ|) (by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          pow_zero, pow_one, zero_add] at h
        norm_num at h
        linarith
      have hsq : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
      nlinarith [abs_nonneg ξ]
    calc
      logPolyWeight N ξ ≤ (1 + ξ ^ 2) ^ N := h1
      _ ≤ (2 * Real.exp (2 * |ξ|)) ^ N := pow_le_pow_left₀ (by positivity) h2 N
      _ = (2 : ℝ) ^ N * Real.exp (2 * (N : ℝ) * |ξ|) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hsq_bd : ‖logTransformFun b φ ξ‖ ^ 2 ≤ C ^ 2 * Real.exp ((2 * |b| - 2 * c) * |ξ|) := by
    calc
      ‖logTransformFun b φ ξ‖ ^ 2 ≤ (C * Real.exp ((|b| - c) * |ξ|)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlog_bd 2
      _ = C ^ 2 * Real.exp ((2 * |b| - 2 * c) * |ξ|) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  calc
    logPolyWeight N ξ * ‖logTransformFun b φ ξ‖ ^ 2
        ≤ ((2 : ℝ) ^ N * Real.exp (2 * (N : ℝ) * |ξ|)) *
          (C ^ 2 * Real.exp ((2 * |b| - 2 * c) * |ξ|)) :=
        mul_le_mul hpoly_bd hsq_bd (sq_nonneg _) (by positivity)
    _ = (C ^ 2 * (2 : ℝ) ^ N) * Real.exp ((2 * (N : ℝ) + (2 * |b| - 2 * c)) * |ξ|) := by
        rw [← mul_assoc, mul_assoc ((2 : ℝ) ^ N), mul_comm (Real.exp _), ← mul_assoc,
          mul_assoc _ (Real.exp _), ← Real.exp_add]
        ring_nf
    _ ≤ (C ^ 2 * (2 : ℝ) ^ N) * Real.exp (-|ξ|) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hc : 2 * (N : ℝ) + (2 * |b| - 2 * c) = -2 := by dsimp [c]; ring
        rw [hc]
        linarith [abs_nonneg ξ]

/-- Every $\phi \in \mathcal{S}_E(\mathbb{R}_{>0})$ belongs to $W_b^{2N, 2}(\mathbb{R}_{>0})$
for every $b \in \mathbb{R}$ and $N \in \mathbb{N}$. -/
theorem HasExponentialDecayPosReal.memLp_bLineSobolev {φ : ℝ → ℂ}
    (hφ : HasExponentialDecayPosReal φ) (b : ℝ) (N : ℕ) :
    MemLp φ 2 (bLinePolyMeasure b N) := by
  have hlog := hφ.memLp_logPolyMeasure b N
  let hinv : BLineSobolevSpace b N :=
    (bLineSobolevLogEquiv b N).symm (hlog.toLp (logTransformFun b φ))
  have hae : (hinv : ℝ → ℂ) =ᵐ[bLinePolyMeasure b N] φ := by
    have h1 := coeFn_bLineSobolevLogEquiv_symm b N (hlog.toLp (logTransformFun b φ))
    have h2 := ae_comp_log_of_ae_logPoly (b := b) (N := N) hlog.coeFn_toLp
    filter_upwards [h1, h2, ae_pos_bLinePolyMeasure b N] with t ht1 ht2 htpos
    change ((bLineSobolevLogEquiv b N).symm (hlog.toLp (logTransformFun b φ)) : ℝ → ℂ) t = φ t
    rw [ht1, ite_eq_left_iff.mpr (fun h ↦ (h htpos).elim), ht2]
    simpa [logTransformInvFun_def, ite_eq_left_iff.mpr (fun h ↦ (h htpos).elim)] using
      logTransformInvFun_logTransformFun φ htpos
  exact (Lp.memLp hinv).ae_eq hae

/-- Canonical linear embedding $\mathcal{S}_E(\mathbb{R}_{>0}) \to W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
def expSchwartzToBLineSobolev (b : ℝ) (N : ℕ) :
    expSchwartzSubmodule →ₗ[ℂ] BLineSobolevSpace b N where
  toFun φ := (φ.2.memLp_bLineSobolev b N).toLp φ.1
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [((φ + ψ).2.memLp_bLineSobolev b N).coeFn_toLp,
      Lp.coeFn_add ((φ.2.memLp_bLineSobolev b N).toLp φ.1)
        ((ψ.2.memLp_bLineSobolev b N).toLp ψ.1),
      (φ.2.memLp_bLineSobolev b N).coeFn_toLp,
      (ψ.2.memLp_bLineSobolev b N).coeFn_toLp] with t h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [((c • φ).2.memLp_bLineSobolev b N).coeFn_toLp,
      Lp.coeFn_smul c ((φ.2.memLp_bLineSobolev b N).toLp φ.1),
      (φ.2.memLp_bLineSobolev b N).coeFn_toLp] with t h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]; rfl

/-- Almost-everywhere agreement of `expSchwartzToBLineSobolev b N φ` with `φ.1`. -/
theorem coeFn_expSchwartzToBLineSobolev (b : ℝ) (N : ℕ) (φ : expSchwartzSubmodule) :
    (expSchwartzToBLineSobolev b N φ : ℝ → ℂ) =ᵐ[bLinePolyMeasure b N] φ.1 :=
  (φ.2.memLp_bLineSobolev b N).coeFn_toLp

/-- Injectivity of the canonical embedding
$\mathcal{S}_E(\mathbb{R}_{>0}) \hookrightarrow W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem expSchwartzToBLineSobolev_injective (b : ℝ) (N : ℕ) :
    Function.Injective (expSchwartzToBLineSobolev b N) := by
  intro φ ψ h
  have hae : φ.1 =ᵐ[bLinePolyMeasure b N] ψ.1 :=
    (coeFn_expSchwartzToBLineSobolev b N φ).symm.trans
      (by rw [h]; exact coeFn_expSchwartzToBLineSobolev b N ψ)
  have hexp_ae : (fun ξ : ℝ ↦ φ.1 (Real.exp ξ)) =ᵐ[volume] fun ξ : ℝ ↦ ψ.1 (Real.exp ξ) :=
    (volume_ac_logPolyMeasure N).ae_le (ae_comp_exp_of_ae_bLineSobolev hae)
  have hexp_eq : ∀ ξ : ℝ, φ.1 (Real.exp ξ) = ψ.1 (Real.exp ξ) := fun ξ ↦ by
    by_contra hne
    have hcont : Continuous (fun u : ℝ ↦ φ.1 (Real.exp u) - ψ.1 (Real.exp u)) :=
      φ.2.2.1.continuous.sub ψ.2.2.1.continuous
    have hopen : IsOpen {u : ℝ | φ.1 (Real.exp u) - ψ.1 (Real.exp u) ≠ 0} :=
      isOpen_ne.preimage hcont
    have hξ : ξ ∈ {u : ℝ | φ.1 (Real.exp u) - ψ.1 (Real.exp u) ≠ 0} := sub_ne_zero.mpr hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen ξ hξ
    have hnull : volume (Metric.ball ξ r) = 0 :=
      measure_mono_null (show Metric.ball ξ r ⊆ {u | φ.1 (Real.exp u) ≠ ψ.1 (Real.exp u)} from
        fun u hu h0 ↦ hball hu (sub_eq_zero.mpr h0)) (ae_iff.mp hexp_ae)
    exact (Metric.measure_ball_pos volume ξ hr).ne' hnull
  apply Subtype.ext
  ext t
  by_cases ht : 0 < t
  · simpa [Real.exp_log ht] using hexp_eq (Real.log t)
  · rw [φ.2.1 t (not_lt.mp ht), ψ.2.1 t (not_lt.mp ht)]

/-- The subspace $\mathcal{S}_E(\mathbb{R}_{>0}, U) \subseteq \mathcal{S}_E(\mathbb{R}_{>0})$
of functions whose support is contained in $U \subseteq \mathbb{R}_{>0}$. -/
def expSchwartzSupportSubmodule (U : Set ℝ) : Submodule ℂ expSchwartzSubmodule where
  carrier := {φ | Function.support φ.1 ⊆ U}
  zero_mem' := by simp
  add_mem' {φ ψ} hφ hψ := (Function.support_add φ.1 ψ.1).trans (union_subset hφ hψ)
  smul_mem' c {φ} hφ := fun t ht ↦ hφ fun h0 ↦ ht (by
    change (c • φ.1) t = 0
    simp [h0])

/-- Membership characterization for `expSchwartzSupportSubmodule U`. -/
@[simp]
theorem mem_expSchwartzSupportSubmodule {U : Set ℝ} {φ : expSchwartzSubmodule} :
    φ ∈ expSchwartzSupportSubmodule U ↔ Function.support φ.1 ⊆ U := by exact Iff.rfl

/-- The subspace of $\mathcal{S}_E(\mathbb{R}_{>0})$ consisting of functions whose topological
support `tsupport` is contained in $U \subseteq \mathbb{R}$. -/
def expSchwartzTsupportSubmodule (U : Set ℝ) : Submodule ℂ expSchwartzSubmodule where
  carrier := {φ | tsupport φ.1 ⊆ U}
  zero_mem' := by simp
  add_mem' {φ ψ} hφ hψ := (tsupport_add (f := φ.1) (g := ψ.1)).trans (union_subset hφ hψ)
  smul_mem' c {φ} hφ := (tsupport_smul_subset_right (fun _ ↦ c) φ.1).trans hφ

/-- Membership characterization for `expSchwartzTsupportSubmodule U`. -/
@[simp]
theorem mem_expSchwartzTsupportSubmodule {U : Set ℝ} {φ : expSchwartzSubmodule} :
    φ ∈ expSchwartzTsupportSubmodule U ↔ tsupport φ.1 ⊆ U := by exact Iff.rfl

/-- The closed subspace $M_{\rho_{a,+}} W_b^{2N,2}(\mathbb{R}_{>0})$. -/
@[expose]
def bLineSobolevUpperSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (BLineSobolevSpace b N) :=
  bLineSobolevSupportSubmodule b N (measurableSet_Ici (a := a⁻¹))

theorem bLineSobolevUpperSubmodule_def (b : ℝ) (N : ℕ) (a : ℝ) :
    bLineSobolevUpperSubmodule b N a =
      bLineSobolevSupportSubmodule b N (measurableSet_Ici (a := a⁻¹)) := by rfl

/-- Almost-everywhere support characterization for `bLineSobolevUpperSubmodule b N a`. -/
theorem mem_bLineSobolevUpperSubmodule_iff_ae_zero_compl {b : ℝ} {N : ℕ} {a : ℝ}
    {f : BLineSobolevSpace b N} :
    f ∈ bLineSobolevUpperSubmodule b N a ↔
      ∀ᵐ t ∂(bLinePolyMeasure b N), t ∉ Ici a⁻¹ → f t = 0 :=
  mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl measurableSet_Ici

/-- Completeness of `bLineSobolevUpperSubmodule b N a`. -/
instance instCompleteSpace_bLineSobolevUpperSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    CompleteSpace (bLineSobolevUpperSubmodule b N a) :=
  (isClosed_bLineSobolevSupportSubmodule b N measurableSet_Ici).completeSpace_coe

/-- The closed subspace $M_{[1/a, 1]} W_b^{2N,2}(\mathbb{R}_{>0})$. -/
@[expose]
def bLineSobolevIntervalSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (BLineSobolevSpace b N) :=
  bLineSobolevSupportSubmodule b N (measurableSet_Icc (a := a⁻¹) (b := 1))

theorem bLineSobolevIntervalSubmodule_def (b : ℝ) (N : ℕ) (a : ℝ) :
    bLineSobolevIntervalSubmodule b N a =
      bLineSobolevSupportSubmodule b N (measurableSet_Icc (a := a⁻¹) (b := 1)) := by rfl

/-- Almost-everywhere support characterization for `bLineSobolevIntervalSubmodule b N a`. -/
theorem mem_bLineSobolevIntervalSubmodule_iff_ae_zero_compl {b : ℝ} {N : ℕ} {a : ℝ}
    {f : BLineSobolevSpace b N} :
    f ∈ bLineSobolevIntervalSubmodule b N a ↔
      ∀ᵐ t ∂(bLinePolyMeasure b N), t ∉ Icc a⁻¹ 1 → f t = 0 :=
  mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl measurableSet_Icc

/-- Completeness of `bLineSobolevIntervalSubmodule b N a`. -/
instance instCompleteSpace_bLineSobolevIntervalSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    CompleteSpace (bLineSobolevIntervalSubmodule b N a) :=
  (isClosed_bLineSobolevSupportSubmodule b N measurableSet_Icc).completeSpace_coe

/-- The image of $\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty))$ inside
$W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
def expSchwartzUpperSubmodule (b : ℝ) (N : ℕ) (a : ℝ) : Submodule ℂ (BLineSobolevSpace b N) :=
  (expSchwartzSupportSubmodule (Ioi a⁻¹)).map (expSchwartzToBLineSobolev b N)

/-- The image of $\{ \phi \in \mathcal{S}_E(\mathbb{R}_{>0}) \mid \mathrm{supp}(\phi) \subseteq
(1/a, +\infty) \}$ (with closed topological support) inside $W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
def expSchwartzTsupportUpperSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (BLineSobolevSpace b N) :=
  (expSchwartzTsupportSubmodule (Ioi a⁻¹)).map (expSchwartzToBLineSobolev b N)

/-- The image of $\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, 1))$ inside
$W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
def expSchwartzIntervalSubmodule (b : ℝ) (N : ℕ) (a : ℝ) : Submodule ℂ (BLineSobolevSpace b N) :=
  (expSchwartzSupportSubmodule (Ioo a⁻¹ 1)).map (expSchwartzToBLineSobolev b N)

end ExpSchwartzDef

/-! ### Density of $\mathcal{S}_E(\mathbb{R}_{>0}, U)$ in
$M_{\mathbf{1}_U} W_b^{2N, 2}(\mathbb{R}_{>0})$ -/

section Density

/-- On any open set $\Omega \subseteq \mathbb{R}$, smooth compactly supported functions in
$\Omega$ are dense in the subspace of `Lp ℂ 2 (logPolyMeasure N)` supported a.e. in $\Omega$. -/
private lemma exists_testFunction_logPolyMeasure_dist_lt {N : ℕ} (Ω : Opens ℝ)
    {g : Lp ℂ 2 (logPolyMeasure N)}
    (hg_supp : ∀ᵐ ξ ∂(logPolyMeasure N), ξ ∉ (Ω : Set ℝ) → g ξ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓^{(⊤ : ℕ∞)}(Ω, ℂ),
      ‖g - ((ψ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := logPolyMeasure N)
        ψ.hasCompactSupport).toLp ψ)‖ < ε := by
  let μΩ : Measure Ω := (logPolyMeasure N).comap (Subtype.val : Ω → ℝ)
  have hEmb : MeasurableEmbedding (Subtype.val : Ω → ℝ) :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hμΩ_fin : IsFiniteMeasureOnCompacts μΩ := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hEmb.measurableSet_image.mpr hs)
      _ hK.measurableSet]
    exact (hK.image continuous_subtype_val).measure_lt_top
  have hμΩ_reg : μΩ.Regular := by
    have : IsFiniteMeasureOnCompacts μΩ := hμΩ_fin
    have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
    infer_instance
  let gΩ_fun : Ω → ℂ := fun x ↦ g x.1
  have hmap : Measure.map (Subtype.val : Ω → ℝ) μΩ = (logPolyMeasure N).restrict (Ω : Set ℝ) := by
    ext s hs
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.comap_apply _ Subtype.val_injective (fun _ ht ↦ hEmb.measurableSet_image.mpr ht)
        _ (continuous_subtype_val.measurable hs),
      Measure.restrict_apply hs, Set.image_preimage_eq_inter_range, Subtype.range_coe]
  have hgΩ_mem : MemLp gΩ_fun 2 μΩ := by
    have hmp : MeasurePreserving (Subtype.val : Ω → ℝ) μΩ
        ((logPolyMeasure N).restrict (Ω : Set ℝ)) :=
      ⟨continuous_subtype_val.measurable, hmap⟩
    exact ((Lp.memLp g).restrict (Ω : Set ℝ)).comp_measurePreserving hmp
  let gΩ : Lp ℂ 2 μΩ := hgΩ_mem.toLp gΩ_fun
  have hdense := TestFunction.denseRange_toLp (n := (⊤ : ℕ∞)) (Ω := Ω) (F := ℂ) (p := 2)
    (μ := μΩ) (by norm_num)
  obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hdense gΩ) ε hε
  refine ⟨ψ, ?_⟩
  rw [dist_eq_norm] at hdist
  have hnorm_eq : ‖g - ((ψ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := logPolyMeasure N)
      ψ.hasCompactSupport).toLp ψ)‖ = ‖gΩ - TestFunction.toLp 2 μΩ ψ‖ := by
    have hψ_mem := ψ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := logPolyMeasure N)
      ψ.hasCompactSupport
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have hae_R : ((g - hψ_mem.toLp ψ : Lp ℂ 2 (logPolyMeasure N)) : ℝ → ℂ) =ᵐ[logPolyMeasure N]
        fun ξ ↦ (Ω : Set ℝ).indicator (fun u ↦ g u - ψ u) ξ := by
      filter_upwards [Lp.coeFn_sub g (hψ_mem.toLp ψ), hψ_mem.coeFn_toLp, hg_supp] with ξ h1 h2 h3
      rw [h1, Pi.sub_apply, h2]
      by_cases hξ : ξ ∈ (Ω : Set ℝ)
      · rw [indicator_of_mem hξ]
      · rw [indicator_of_notMem hξ, h3 hξ,
          Function.notMem_support.mp (fun hmem ↦ hξ (ψ.tsupport_subset (subset_tsupport _ hmem))),
          sub_self]
    have hae_Ω : ((gΩ - TestFunction.toLp 2 μΩ ψ : Lp ℂ 2 μΩ) : Ω → ℂ) =ᵐ[μΩ]
        fun x : Ω ↦ g x.1 - ψ x.1 := by
      filter_upwards [Lp.coeFn_sub gΩ (TestFunction.toLp 2 μΩ ψ), hgΩ_mem.coeFn_toLp,
        TestFunction.coeFn_toLp (p := 2) (μ := μΩ) ψ] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [eLpNorm_congr_ae hae_R, eLpNorm_congr_ae hae_Ω,
      eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet, ← hmap,
      eLpNorm_map_measure]
    · rfl
    · exact ((Lp.aestronglyMeasurable g).sub ψ.continuous.aestronglyMeasurable).mono_measure
        (hmap ▸ Measure.restrict_le_self)
    · exact continuous_subtype_val.measurable.aemeasurable
  rwa [hnorm_eq]

/-- For any open set $U \subseteq \mathbb{R}$, the closure of the closed-support subspace
$\{ \phi \in \mathcal{S}_E(\mathbb{R}_{>0}) \mid \mathrm{supp}(\phi) \subseteq U \}$ in
$W_b^{2N, 2}(\mathbb{R}_{>0})$ equals the closed subspace
$M_{\mathbf{1}_U} W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem closure_expSchwartzTsupport_eq_supportSubmodule {b : ℝ} {N : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) :
    closure (((expSchwartzTsupportSubmodule U).map (expSchwartzToBLineSobolev b N) :
        Submodule ℂ (BLineSobolevSpace b N)) : Set (BLineSobolevSpace b N)) =
      (bLineSobolevSupportSubmodule b N hU_open.measurableSet : Set (BLineSobolevSpace b N)) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_bLineSobolevSupportSubmodule b N hU_open.measurableSet)
    rintro _ ⟨φ, hφ_supp, rfl⟩
    rw [SetLike.mem_coe, mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl]
    filter_upwards [coeFn_expSchwartzToBLineSobolev b N φ] with t ht htU
    rw [ht]
    exact Function.notMem_support.mp fun hmem ↦ htU (hφ_supp (subset_tsupport _ hmem))
  · intro f hf
    rw [Metric.mem_closure_iff]
    intro ε hε
    let Ω : Opens ℝ := ⟨Real.exp ⁻¹' U, hU_open.preimage Real.continuous_exp⟩
    let g : Lp ℂ 2 (logPolyMeasure N) := bLineSobolevLogEquiv b N f
    have hg_supp : ∀ᵐ ξ ∂(logPolyMeasure N), ξ ∉ (Ω : Set ℝ) → g ξ = 0 := by
      have hf_zero := (mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl _).mp hf
      have hpull := ae_comp_exp_of_ae_bLineSobolev hf_zero
      filter_upwards [coeFn_bLineSobolevLogEquiv b N f, hpull] with ξ h1 h2 hnot
      rw [h1, h2 hnot, mul_zero]
    obtain ⟨ψ, hψ_dist⟩ := exists_testFunction_logPolyMeasure_dist_lt Ω hg_supp hε
    let ψ_tilde : ℝ → ℂ := fun ξ ↦ ((Real.exp (-b * ξ) : ℝ) : ℂ) * ψ ξ
    have hψ_tilde_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_tilde := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ ((Real.exp (-b * ξ) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      exact h1.mul ψ.contDiff
    have hψ_tilde_supp : HasCompactSupport ψ_tilde := ψ.hasCompactSupport.mul_left
    let φ_fun : ℝ → ℂ := fun t ↦ if 0 < t then ψ_tilde (Real.log t) else 0
    have hφ_exp : HasExponentialDecayPosReal φ_fun :=
      hasExponentialDecayPosReal_comp_log hψ_tilde_smooth hψ_tilde_supp
    let φ : expSchwartzSubmodule := ⟨φ_fun, hφ_exp⟩
    have hφ_tsupp : φ ∈ expSchwartzTsupportSubmodule U := by
      have hsub_img : Function.support φ_fun ⊆ Real.exp '' tsupport ψ := by
        intro t ht
        simp only [Function.mem_support, φ_fun] at ht
        by_cases ht0 : 0 < t
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h ht0).elim)] at ht
          have hψ_ne : ψ (Real.log t) ≠ 0 := fun h0 ↦ ht (by simp [ψ_tilde, h0])
          exact ⟨Real.log t, subset_tsupport _ hψ_ne, Real.exp_log ht0⟩
        · exact False.elim (ht (ite_eq_right_iff.mpr (fun h ↦ (ht0 h).elim)))
      have hclosed : IsClosed (Real.exp '' tsupport ψ) :=
        (ψ.hasCompactSupport.image Real.continuous_exp).isClosed
      have himg_sub : Real.exp '' tsupport ψ ⊆ U := by
        rintro _ ⟨ξ, hξ, rfl⟩
        exact ψ.tsupport_subset hξ
      exact (closure_minimal hsub_img hclosed).trans himg_sub
    refine ⟨expSchwartzToBLineSobolev b N φ, ⟨φ, hφ_tsupp, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← (bLineSobolevLogEquiv b N).norm_map (f - expSchwartzToBLineSobolev b N φ),
      map_sub]
    have hlog_φ : bLineSobolevLogEquiv b N (expSchwartzToBLineSobolev b N φ) =
        (ψ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := logPolyMeasure N)
          ψ.hasCompactSupport).toLp ψ := by
      apply Lp.ext
      have h1 := coeFn_bLineSobolevLogEquiv b N (expSchwartzToBLineSobolev b N φ)
      have h2 := ae_comp_exp_of_ae_bLineSobolev (coeFn_expSchwartzToBLineSobolev b N φ)
      filter_upwards [h1, h2,
        (ψ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := logPolyMeasure N)
          ψ.hasCompactSupport).coeFn_toLp] with ξ hξ1 hξ2 hξ3
      rw [hξ1, hξ2, hξ3]
      simp only [φ, φ_fun, ψ_tilde, ite_eq_left_iff.mpr (fun h ↦ (h (Real.exp_pos ξ)).elim),
        Real.log_exp, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : b * ξ + -b * ξ = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [hlog_φ]
    exact hψ_dist

/-- For any open set $U \subseteq \mathbb{R}$, the closure of
$\mathcal{S}_E(\mathbb{R}_{>0}, U)$ in $W_b^{2N, 2}(\mathbb{R}_{>0})$ equals the closed subspace
$M_{\mathbf{1}_U} W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem closure_expSchwartzSupport_eq_supportSubmodule {b : ℝ} {N : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) :
    closure (((expSchwartzSupportSubmodule U).map (expSchwartzToBLineSobolev b N) :
        Submodule ℂ (BLineSobolevSpace b N)) : Set (BLineSobolevSpace b N)) =
      (bLineSobolevSupportSubmodule b N hU_open.measurableSet : Set (BLineSobolevSpace b N)) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_bLineSobolevSupportSubmodule b N hU_open.measurableSet)
    rintro _ ⟨φ, hφ_supp, rfl⟩
    rw [SetLike.mem_coe, mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl]
    filter_upwards [coeFn_expSchwartzToBLineSobolev b N φ] with t ht htU
    rw [ht]
    exact Function.notMem_support.mp fun hmem ↦ htU (hφ_supp hmem)
  · rw [← closure_expSchwartzTsupport_eq_supportSubmodule (b := b) (N := N) hU_open]
    refine closure_mono ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨φ, (subset_tsupport _).trans hφ, rfl⟩

/-- **Density of $\mathcal{S}_E(\mathbb{R}_{>0})$ in $W_b^{2N, 2}(\mathbb{R}_{>0})$**:
the image of $\mathcal{S}_E(\mathbb{R}_{>0})$ is dense in $W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem denseRange_expSchwartzToBLineSobolev (b : ℝ) (N : ℕ) :
    DenseRange (expSchwartzToBLineSobolev b N) := by
  have hcl := closure_expSchwartzSupport_eq_supportSubmodule (b := b) (N := N) (U := Ioi (0 : ℝ))
    isOpen_Ioi
  have htop : (bLineSobolevSupportSubmodule b N (isOpen_Ioi (a := (0 : ℝ))).measurableSet :
      Set (BLineSobolevSpace b N)) = Set.univ := by
    ext f
    simp only [SetLike.mem_coe, mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl, mem_univ,
      iff_true]
    filter_upwards [ae_pos_bLinePolyMeasure b N] with t ht hnot
    exact False.elim (hnot ht)
  have hrange : Set.range (expSchwartzToBLineSobolev b N) =
      (((expSchwartzSupportSubmodule (Ioi (0 : ℝ))).map (expSchwartzToBLineSobolev b N) :
        Submodule ℂ (BLineSobolevSpace b N)) : Set (BLineSobolevSpace b N)) := by
    ext f
    simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_map]
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨φ, fun t ht ↦ ?_, rfl⟩
      by_contra hnot
      exact ht (φ.2.1 t (not_lt.mp hnot))
    · rintro ⟨φ, _, rfl⟩
      exact ⟨φ, rfl⟩
  rw [DenseRange, dense_iff_closure_eq, hrange, hcl, htop]

/-- For every $a, b \in \mathbb{R}$ and $N \in \mathbb{N}$ (in particular for $a > 1$),
the closure of $\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, +\infty))$ in $W_b^{2N, 2}(\mathbb{R}_{>0})$
is the closed range $M_{\rho_{a,+}} W_b^{2N, 2}(\mathbb{R}_{>0})$ of the idempotent indicator
multiplication operator $M_{\rho_{a,+}}$. -/
theorem closure_expSchwartzUpper_eq_upperSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    closure (expSchwartzUpperSubmodule b N a : Set (BLineSobolevSpace b N)) =
      (bLineSobolevUpperSubmodule b N a : Set (BLineSobolevSpace b N)) := by
  rw [expSchwartzUpperSubmodule, closure_expSchwartzSupport_eq_supportSubmodule isOpen_Ioi]
  ext f
  simp only [SetLike.mem_coe, bLineSobolevUpperSubmodule_def,
    mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl]
  have hne : ∀ᵐ t ∂(bLinePolyMeasure b N), t ≠ a⁻¹ := by
    rw [ae_iff]; simpa using bLinePolyMeasure_singleton b N a⁻¹
  constructor
  · intro h
    filter_upwards [h, hne] with t ht _ hnot
    exact ht fun hmem ↦ hnot (le_of_lt hmem)
  · intro h
    filter_upwards [h, hne] with t ht hta hnot
    exact ht fun hmem ↦ hnot (lt_of_le_of_ne hmem hta.symm)

/-- Closed-support (`tsupport`) version of `closure_expSchwartzUpper_eq_upperSubmodule`:
the closure of $\{ \phi \in \mathcal{S}_E(\mathbb{R}_{>0}) \mid \mathrm{supp}(\phi) \subseteq
(1/a, +\infty) \}$ in $W_b^{2N, 2}(\mathbb{R}_{>0})$ equals
$M_{\rho_{a,+}} W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem closure_expSchwartzTsupportUpper_eq_upperSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    closure (expSchwartzTsupportUpperSubmodule b N a : Set (BLineSobolevSpace b N)) =
      (bLineSobolevUpperSubmodule b N a : Set (BLineSobolevSpace b N)) := by
  rw [expSchwartzTsupportUpperSubmodule, closure_expSchwartzTsupport_eq_supportSubmodule isOpen_Ioi,
    ← closure_expSchwartzSupport_eq_supportSubmodule (b := b) (N := N) (U := Ioi a⁻¹) isOpen_Ioi]
  exact closure_expSchwartzUpper_eq_upperSubmodule b N a

/-- Closure identification on the bounded interval $(1/a, 1)$:
$\overline{\mathcal{S}_E(\mathbb{R}_{>0}, (1/a, 1))} =
M_{[1/a, 1]} W_b^{2N, 2}(\mathbb{R}_{>0})$. -/
theorem closure_expSchwartzInterval_eq_intervalSubmodule (b : ℝ) (N : ℕ) (a : ℝ) :
    closure (expSchwartzIntervalSubmodule b N a : Set (BLineSobolevSpace b N)) =
      (bLineSobolevIntervalSubmodule b N a : Set (BLineSobolevSpace b N)) := by
  rw [expSchwartzIntervalSubmodule, closure_expSchwartzSupport_eq_supportSubmodule isOpen_Ioo]
  ext f
  simp only [SetLike.mem_coe, bLineSobolevIntervalSubmodule_def,
    mem_bLineSobolevSupportSubmodule_iff_ae_zero_compl]
  have hnea : ∀ᵐ t ∂(bLinePolyMeasure b N), t ≠ a⁻¹ := by
    rw [ae_iff]; simpa using bLinePolyMeasure_singleton b N a⁻¹
  have hne1 : ∀ᵐ t ∂(bLinePolyMeasure b N), t ≠ (1 : ℝ) := by
    rw [ae_iff]; simpa using bLinePolyMeasure_singleton b N 1
  constructor
  · intro h
    filter_upwards [h, hnea, hne1] with t ht _ _ hnot
    exact ht fun hmem ↦ hnot ⟨hmem.1.le, hmem.2.le⟩
  · intro h
    filter_upwards [h, hnea, hne1] with t ht hta ht1 hnot
    exact ht fun hmem ↦ hnot ⟨lt_of_le_of_ne hmem.1 hta.symm, lt_of_le_of_ne hmem.2 ht1⟩

end Density

end PaperLib.HardySobolev
