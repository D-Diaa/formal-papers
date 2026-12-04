module

public import PaperLib.Analysis.ODE.DelayBackstepping.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Filtered Predictor Feedback Lyapunov Stability, Multi-Channel Systems, and Witnesses

This module develops Lyapunov--Krasovskii exponential stability, input-to-state perturbation
dissipation, multi-channel extensions, and concrete positive and failure witnesses for filtered
predictor feedback delay ODEs built on `PaperLib.Analysis.ODE.DelayBackstepping.Basic`:

1. **Filtered predictor feedback delay ODE and Lyapunov--Krasovskii stability**:
   `ODE.IsFilteredPredictorSol`, the transport state `ODE.predictorBacksteppingState` (whose
   integral shift identity avoids any $C^1$ assumption on initial histories $U$ over $[-D, 0]$),
   the explicit cutoff `ODE.criticalPredictorCutoff` and closed form
   `ODE.criticalPredictorCutoff_eq`, the Lyapunov--Krasovskii functional `ODE.predictorLyapunov`,
   its forward derivative `ODE.hasDerivWithinAt_predictorLyapunov`, perturbed dissipation
   `ODE.predictorLyapunov_deriv_le_perturbed`, and unperturbed exponential decay
   `ODE.predictorLyapunov_exp_decay_of_unperturbed`,
   `ODE.predictorStateNorm_exp_decay_of_unperturbed`.
2. **Multi-channel extension**:
   decoupled multi-channel norms, Lyapunov functionals, perturbed derivative bounds, and uniform
   exponential decay across finitely many channels with delays `D : ι → ℝ`.
3. **Concrete witnesses**:
   explicit positive exponential decay at $D = 0, k = 1, c = 4 > c_{\mathrm{crit}}(1, 0)$, a
   concrete $D = 1$ norm-equivalence witness, and negative witnesses showing failure of decay for
   $c = 0$ and for $k < 0$ (even with arbitrarily large $c > 0$).

## Main declarations

* Filtered predictor: `ODE.IsFilteredPredictorSol` (`_def`, `_iff`),
  `ODE.predictorBacksteppingState` (`_def`, `_apply`, `_zero`, `_delay`,
  `_eq_backsteppingTransform`), `ODE.IsFilteredPredictorSol.predictorBacksteppingState_eq_history`,
  `ODE.criticalPredictorCutoff` (`_def`, `_eq`, `_pos`), `ODE.predictorLyapunov` (`_def`),
  `ODE.predictorLyapunovLower`, `ODE.predictorLyapunovUpper`, `ODE.predictorDecayRate`,
  `ODE.predictorPerturbGain`, `ODE.hasDerivWithinAt_predictorLyapunov`,
  `ODE.predictorLyapunov_deriv_le_perturbed`, `ODE.predictorLyapunov_exp_decay_of_unperturbed`,
  `ODE.predictorStateNorm_exp_decay_of_unperturbed`.
* Multi-channel: `ODE.multiChannelStateNormSq`, `ODE.multiChannelPredictorLyapunov`,
  `ODE.multiChannelLyapunovLower`, `ODE.multiChannelLyapunovUpper`, `ODE.multiChannelDecayRate`,
  `ODE.multiChannelPerturbGain`, `ODE.multiChannelPredictorLyapunov_deriv_le_perturbed`,
  `ODE.multiChannelPredictorLyapunov_exp_decay_of_unperturbed`,
  `ODE.multiChannelStateNorm_exp_decay_of_unperturbed`.
* Witnesses: `ODE.isFilteredPredictorSol_witness_D0`, `ODE.predictorStateNorm_decay_witness_D0`,
  `ODE.backstepping_norm_equivalence_witness_D1`, `ODE.not_decay_filteredPredictorSol_cutoff_zero`,
  `ODE.not_decay_filteredPredictorSol_neg_gain`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace ODE

section Helpers

private lemma Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hb : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, mem_Iio.mpr hb, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

private lemma integrable_Icc_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  (hf.mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun x ↦ ∫ σ in a..x, f σ) (Icc a b) := by
  have hp := intervalIntegral.continuousOn_primitive_interval
    (uIcc_of_le hab ▸ hf.integrableOn_Icc (μ := volume))
  rwa [uIcc_of_le hab] at hp

private lemma exp_sq_eq_exp_two_mul (a : ℝ) : Real.exp a ^ 2 = Real.exp (2 * a) := by
  rw [sq, ← Real.exp_add, two_mul]

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc {g : ℝ → ℝ}
    {a b : ℝ} (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Icc a b) t := by
  have hint := integrable_Icc_of_continuousOn ht.1 (hg.mono (Icc_subset_Icc_right ht.2))
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

private lemma hasDerivWithinAt_integral_shift {F : ℝ → ℝ} {D t : ℝ} (hD : 0 ≤ D)
    (hF : ContinuousOn F (Ici (-D))) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ y in (s - D)..s, F y) (F t - F (t - D)) (Ici 0) t := by
  let T : ℝ := t + 1
  let Q : ℝ → ℝ := fun r ↦ ∫ y in (-D)..r, F y
  have hF_Icc : ContinuousOn F (Icc (-D) T) := hF.mono Icc_subset_Ici_self
  have hQ_deriv : ∀ r ∈ Icc (-D) T, HasDerivWithinAt Q (F r) (Icc (-D) T) r :=
    fun r hr ↦ hasDerivWithinAt_integral_of_continuousOn_Icc hF_Icc hr
  have hsub0 : Icc 0 T ⊆ Icc (-D) T := Icc_subset_Icc_left (neg_nonpos.mpr hD)
  have ht_Icc : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have hmaps : MapsTo (fun s : ℝ ↦ s - D) (Icc 0 T) (Icc (-D) T) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hQ_shift : HasDerivWithinAt (fun s ↦ Q (s - D)) (F (t - D)) (Icc 0 T) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hQ_deriv (t - D) (hmaps ht_Icc)).comp t ((hasDerivWithinAt_id t (Icc 0 T)).sub_const D) hmaps
  have hcongr : ∀ s ∈ Icc 0 T, ∫ y in (s - D)..s, F y = Q s - Q (s - D) := fun s hs ↦ by
    have hsplit : Q (s - D) + ∫ y in (s - D)..s, F y = Q s :=
      intervalIntegral.integral_add_adjacent_intervals
        (integrable_Icc_of_continuousOn (hmaps hs).1
          (hF_Icc.mono (Icc_subset_Icc_right (hmaps hs).2)))
        ((hF_Icc.mono (ordConnected_Icc.uIcc_subset (hmaps hs) (hsub0 hs))).intervalIntegrable)
    linarith
  exact (((hQ_deriv t (hsub0 ht_Icc)).mono hsub0).fun_sub hQ_shift).congr hcongr
    (hcongr t ht_Icc) |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

private lemma le_mul_exp_of_hasDerivWithinAt_le_neg_mul {V V' : ℝ → ℝ} {μ : ℝ}
    (hV : ∀ s ∈ Ici 0, HasDerivWithinAt V (V' s) (Ici 0) s)
    (hle : ∀ s ∈ Ici 0, V' s ≤ -μ * V s) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 * Real.exp (-μ * t) := by
  have hcont : ContinuousOn V (Icc 0 t) :=
    fun s hs ↦ (hV s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := V) (f' := fun s ↦ -μ * V s)
    (δ := V 0) (K := -μ) (ε := 0) (a := 0) (b := t) hcont
    (fun s hs r hr ↦ ((hV s hs.1).mono (Ici_subset_Ici.mpr hs.1)).liminf_right_slope_le
      ((hle s hs.1).trans_lt hr))
    le_rfl (fun s hs ↦ by linarith [hle s hs.1]) t ⟨ht, le_rfl⟩
  simpa only [gronwallBound_ε0, sub_zero] using hgr

private lemma exp_decay_of_exists_derivWithinAt_le {V : ℝ → ℝ} {μ : ℝ}
    (hV : ∀ t, 0 ≤ t → ∃ V' : ℝ, HasDerivWithinAt V V' (Ici 0) t ∧ V' ≤ -μ * V t)
    {t : ℝ} (ht : 0 ≤ t) : V t ≤ V 0 * Real.exp (-μ * t) := by
  classical
  let V' : ℝ → ℝ := fun s ↦ if hs : 0 ≤ s then (hV s hs).choose else 0
  have hspec : ∀ s ∈ Ici 0, HasDerivWithinAt V (V' s) (Ici 0) s ∧ V' s ≤ -μ * V s := fun s hs ↦ by
    have hs' : 0 ≤ s := hs
    have heq : V' s = (hV s hs').choose := by dsimp only [V']; split_ifs; rfl
    exact heq ▸ (hV s hs').choose_spec
  exact le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hspec s hs).1) (fun s hs ↦ (hspec s hs).2) ht

private lemma sqrt_state_norm_decay_of_lyap_equiv {α₁ α₂ μ t S0 St V0 Vt : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlow : α₁ * St ≤ Vt)
    (hdec : Vt ≤ V0 * Real.exp (-μ * t)) (hup : V0 ≤ α₂ * S0) :
    Real.sqrt St ≤ Real.sqrt (α₂ / α₁) * Real.exp (-(μ / 2) * t) * Real.sqrt S0 := by
  have hSt : St ≤ (α₂ / α₁) * Real.exp (-μ * t) * S0 := by
    have hmul : α₁ * St ≤ α₂ * S0 * Real.exp (-μ * t) :=
      hlow.trans (hdec.trans (mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le))
    rw [← le_div_iff₀' hα₁] at hmul; exact hmul.trans_eq (by ring)
  have hsq : Real.exp (-μ * t) = Real.exp (-(μ / 2) * t) ^ 2 := by
    rw [exp_sq_eq_exp_two_mul]; congr 1; ring
  refine (Real.sqrt_le_sqrt hSt).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (div_nonneg hα₂.le hα₁.le) (Real.exp_pos _).le),
    Real.sqrt_mul (div_nonneg hα₂.le hα₁.le), hsq, Real.sqrt_sq (Real.exp_pos _).le]

end Helpers

section FilteredPredictor

/-- A pair $(\vartheta, U)$ is a **filtered predictor feedback solution** with delay $D$, gain
$k$, filter cutoff $c$, and predictor disturbance $g$ if $\vartheta$ is continuous on $[0, \infty)$,
$U$ is continuous on $[-D, \infty)$, $\vartheta'(t) = U(t - D)$, and
$U'(t) = -c U(t) - c k \bigl(\vartheta(t) + \int_{t-D}^t U(\sigma)\,\mathrm{d}\sigma + g(t)\bigr)$
within $[0, \infty)$ for all $t \ge 0$. -/
def IsFilteredPredictorSol (D k c : ℝ) (g ϑ U : ℝ → ℝ) : Prop :=
  ContinuousOn ϑ (Ici 0) ∧ ContinuousOn U (Ici (-D)) ∧
    (∀ t ∈ Ici 0, HasDerivWithinAt ϑ (U (t - D)) (Ici 0) t) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt U
      (-c * U t - c * k * (ϑ t + (∫ σ in (t - D)..t, U σ) + g t)) (Ici 0) t

/-- Definitional unfolding of `ODE.IsFilteredPredictorSol`. -/
lemma isFilteredPredictorSol_def (D k c : ℝ) (g ϑ U : ℝ → ℝ) :
    IsFilteredPredictorSol D k c g ϑ U =
      (ContinuousOn ϑ (Ici 0) ∧ ContinuousOn U (Ici (-D)) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt ϑ (U (t - D)) (Ici 0) t) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt U
          (-c * U t - c * k * (ϑ t + (∫ σ in (t - D)..t, U σ) + g t)) (Ici 0) t) := rfl

/-- Equivalent characterization of `ODE.IsFilteredPredictorSol`. -/
@[simp, grind =] lemma isFilteredPredictorSol_iff (D k c : ℝ) (g ϑ U : ℝ → ℝ) :
    IsFilteredPredictorSol D k c g ϑ U ↔
      ContinuousOn ϑ (Ici 0) ∧ ContinuousOn U (Ici (-D)) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt ϑ (U (t - D)) (Ici 0) t) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt U
          (-c * U t - c * k * (ϑ t + (∫ σ in (t - D)..t, U σ) + g t)) (Ici 0) t := Iff.rfl

/-- Continuity of $\vartheta$ on $[0, \infty)$ for a filtered predictor solution. -/
lemma IsFilteredPredictorSol.continuousOn_ϑ {D k c : ℝ} {g ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c g ϑ U) : ContinuousOn ϑ (Ici 0) := hsol.1

/-- Continuity of $U$ on $[-D, \infty)$ for a filtered predictor solution. -/
lemma IsFilteredPredictorSol.continuousOn_U {D k c : ℝ} {g ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c g ϑ U) : ContinuousOn U (Ici (-D)) := hsol.2.1

/-- Derivative of $\vartheta$ within $[0, \infty)$ for a filtered predictor solution. -/
lemma IsFilteredPredictorSol.hasDerivWithinAt_ϑ {D k c : ℝ} {g ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c g ϑ U) :
    ∀ t ∈ Ici 0, HasDerivWithinAt ϑ (U (t - D)) (Ici 0) t := hsol.2.2.1

/-- Derivative of $U$ within $[0, \infty)$ for a filtered predictor solution. -/
lemma IsFilteredPredictorSol.hasDerivWithinAt_U {D k c : ℝ} {g ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c g ϑ U) :
    ∀ t ∈ Ici 0, HasDerivWithinAt U
      (-c * U t - c * k * (ϑ t + (∫ σ in (t - D)..t, U σ) + g t)) (Ici 0) t := hsol.2.2.2

/-- Restricting a filtered predictor solution whose perturbation vanishes on $[0, \infty)$ to the
unperturbed equation with $g = 0$. -/
lemma IsFilteredPredictorSol.of_perturb_eqOn_zero {D k c : ℝ} {g ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c g ϑ U) (hg : ∀ t ∈ Ici 0, g t = 0) :
    IsFilteredPredictorSol D k c 0 ϑ U := by
  refine ⟨hsol.continuousOn_ϑ, hsol.continuousOn_U, hsol.hasDerivWithinAt_ϑ, fun t ht ↦ ?_⟩
  simpa only [Pi.zero_apply, hg t ht, add_zero] using hsol.hasDerivWithinAt_U t ht

/-- **Backstepping transport state**
$w(t, x) = U(t + x - D) + k\bigl(\vartheta(t) +
\int_{t - D}^{t + x - D} U(\sigma)\,\mathrm{d}\sigma\bigr)$. -/
noncomputable def predictorBacksteppingState (k D : ℝ) (ϑ U : ℝ → ℝ) (t x : ℝ) : ℝ :=
  U (t + x - D) + k * (ϑ t + ∫ σ in (t - D)..(t + x - D), U σ)

/-- Definitional unfolding of `ODE.predictorBacksteppingState`. -/
lemma predictorBacksteppingState_def (k D : ℝ) (ϑ U : ℝ → ℝ) (t x : ℝ) :
    predictorBacksteppingState k D ϑ U t x =
      U (t + x - D) + k * (ϑ t + ∫ σ in (t - D)..(t + x - D), U σ) := rfl

/-- Pointwise evaluation of `ODE.predictorBacksteppingState`. -/
@[simp, grind =] lemma predictorBacksteppingState_apply (k D : ℝ) (ϑ U : ℝ → ℝ) (t x : ℝ) :
    predictorBacksteppingState k D ϑ U t x =
      U (t + x - D) + k * (ϑ t + ∫ σ in (t - D)..(t + x - D), U σ) := rfl

/-- Evaluation of `ODE.predictorBacksteppingState` at $x = 0$:
$w(t, 0) = U(t - D) + k\vartheta(t)$. -/
lemma predictorBacksteppingState_zero (k D : ℝ) (ϑ U : ℝ → ℝ) (t : ℝ) :
    predictorBacksteppingState k D ϑ U t 0 = U (t - D) + k * ϑ t := by simp

/-- Evaluation of `ODE.predictorBacksteppingState` at $x = D$:
$w(t, D) = U(t) + k \bigl(\vartheta(t) + \int_{t - D}^t U(\sigma)\,\mathrm{d}\sigma\bigr)$. -/
lemma predictorBacksteppingState_delay (k D : ℝ) (ϑ U : ℝ → ℝ) (t : ℝ) :
    predictorBacksteppingState k D ϑ U t D =
      U t + k * (ϑ t + ∫ σ in (t - D)..t, U σ) := by
  simp only [predictorBacksteppingState_apply, add_sub_cancel_right]

/-- Equivalence between `ODE.predictorBacksteppingState` and `ODE.backsteppingTransform`
applied to the shifted history $s \mapsto U(t + s - D)$. -/
theorem predictorBacksteppingState_eq_backsteppingTransform (k D : ℝ) (ϑ U : ℝ → ℝ) (t x : ℝ) :
    predictorBacksteppingState k D ϑ U t x =
      backsteppingTransform k (ϑ t) (fun s ↦ U (t + s - D)) x := by
  have hint : ∫ s in (0 : ℝ)..x, U (t + s - D) = ∫ σ in (t - D)..(t + x - D), U σ := by
    have hfun : (fun s ↦ U (t + s - D)) = fun s ↦ U ((t - D) + s) := by ext s; ring_nf
    rw [hfun, intervalIntegral.integral_comp_add_left U (t - D)]; ring_nf
  rw [predictorBacksteppingState_apply, backsteppingTransform_apply, hint]

/-- Fundamental theorem representation of $\vartheta(t)$ for $t \ge 0$:
$\vartheta(t) = \vartheta(0) + \int_{-D}^{t - D} U(\sigma)\,\mathrm{d}\sigma$. -/
theorem IsFilteredPredictorSol.ϑ_eq_add_integral {D k c : ℝ} {g ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c g ϑ U) {t : ℝ} (ht : 0 ≤ t) :
    ϑ t = ϑ 0 + ∫ σ in (-D)..(t - D), U σ := by
  have hU_shift_cont : ContinuousOn (fun s ↦ U (s - D)) (Icc 0 t) :=
    hsol.continuousOn_U.comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hsol.continuousOn_ϑ.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hsol.hasDerivWithinAt_ϑ s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (integrable_Icc_of_continuousOn ht hU_shift_cont)
  have hshift : ∫ s in (0 : ℝ)..t, U (s - D) = ∫ σ in (-D)..(t - D), U σ := by
    have hfun : (fun s ↦ U (s - D)) = fun s ↦ U (s + (-D)) := by ext s; ring_nf
    rw [hfun, intervalIntegral.integral_comp_add_right U (-D)]; ring_nf
  linarith

/-- **Transport shift identity**: for $t \ge 0$ and $x \ge 0$,
$w(t, x) = U(t + x - D) + k\bigl(\vartheta(0) +
\int_{-D}^{t + x - D} U(\sigma)\,\mathrm{d}\sigma\bigr)$
depends on $(t, x)$ only through $t + x - D$, requiring no $C^1$ regularity on initial
histories $U$ on $[-D, 0]$. -/
theorem IsFilteredPredictorSol.predictorBacksteppingState_eq_history {D k c : ℝ} {g ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c g ϑ U) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    predictorBacksteppingState k D ϑ U t x =
      U (t + x - D) + k * (ϑ 0 + ∫ σ in (-D)..(t + x - D), U σ) := by
  have hϑ := hsol.ϑ_eq_add_integral ht
  have hsplit : (∫ σ in (-D)..(t - D), U σ) + ∫ σ in (t - D)..(t + x - D), U σ =
      ∫ σ in (-D)..(t + x - D), U σ :=
    intervalIntegral.integral_add_adjacent_intervals
      (integrable_Icc_of_continuousOn (by linarith) (hsol.continuousOn_U.mono Icc_subset_Ici_self))
      (integrable_Icc_of_continuousOn (by linarith)
        (hsol.continuousOn_U.mono (Icc_subset_Icc_left (by linarith) |>.trans Icc_subset_Ici_self)))
  rw [predictorBacksteppingState_apply, hϑ]; linear_combination k * hsplit

/-- **Critical filter cutoff** for filtered predictor feedback stabilization:
$c_{\mathrm{crit}}(k, D) = \frac{1 + D}{2k} + k + \frac{k^4}{k} e^{-2 k D} +
k \int_0^D k^4 e^{-2 k (D - \sigma)}\,\mathrm{d}\sigma$. -/
noncomputable def criticalPredictorCutoff (k D : ℝ) : ℝ :=
  (1 / k) * (1 + D) / 2 + k + (1 / k) * k ^ 4 * Real.exp (-2 * k * D) +
    k * ∫ σ in (0 : ℝ)..D, k ^ 4 * Real.exp (-2 * k * (D - σ))

/-- Definitional unfolding of `ODE.criticalPredictorCutoff`. -/
lemma criticalPredictorCutoff_def (k D : ℝ) :
    criticalPredictorCutoff k D =
      (1 / k) * (1 + D) / 2 + k + (1 / k) * k ^ 4 * Real.exp (-2 * k * D) +
        k * ∫ σ in (0 : ℝ)..D, k ^ 4 * Real.exp (-2 * k * (D - σ)) := rfl

/-- Explicit closed-form evaluation of `ODE.criticalPredictorCutoff` for $k > 0$ and $D \ge 0$. -/
theorem criticalPredictorCutoff_eq {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) :
    criticalPredictorCutoff k D =
      (1 + D) / (2 * k) + k + k ^ 3 * Real.exp (-2 * k * D) +
        (k ^ 4 / 2) * (1 - Real.exp (-2 * k * D)) := by
  let F : ℝ → ℝ := fun σ ↦ Real.exp (-2 * k * (D - σ)) / (2 * k)
  have hF_deriv : ∀ σ ∈ Ioo 0 D, HasDerivAt F (Real.exp (-2 * k * (D - σ))) σ := fun σ _ ↦ by
    have hinner : HasDerivAt (fun s ↦ -2 * k * (D - s)) (2 * k) σ := by
      simpa using ((hasDerivAt_const σ D).sub (hasDerivAt_id σ)).const_mul (-2 * k)
    refine ((hinner.exp).div_const (2 * k)).congr_deriv ?_
    have hk2 : 2 * k ≠ 0 := by linarith
    field_simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hD (by fun_prop) hF_deriv
    (Continuous.intervalIntegrable (by fun_prop) 0 D)
  have hF_eval : F D - F 0 = (1 - Real.exp (-2 * k * D)) / (2 * k) := by
    dsimp only [F]; simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring
  rw [criticalPredictorCutoff_def, intervalIntegral.integral_const_mul, hftc, hF_eval]
  field_simp

/-- Strict positivity of `ODE.criticalPredictorCutoff` for $k > 0$ and $D \ge 0$. -/
lemma criticalPredictorCutoff_pos {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) :
    0 < criticalPredictorCutoff k D := by
  rw [criticalPredictorCutoff_eq hk hD]
  have hexp : Real.exp (-2 * k * D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 : 0 ≤ (k ^ 4 / 2) * (1 - Real.exp (-2 * k * D)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hexp)
  linarith [show 0 < (1 + D) / (2 * k) by positivity,
    show 0 ≤ k ^ 3 * Real.exp (-2 * k * D) by positivity]

/-- **Lyapunov--Krasovskii functional** for the filtered predictor feedback system:
$V(t) = \frac{1}{2} \vartheta(t)^2 + \frac{1}{2k} \int_0^D (1 + x) w(t, x)^2\,\mathrm{d}x +
\frac{1}{2} w(t, D)^2$. -/
noncomputable def predictorLyapunov (k D : ℝ) (ϑ U : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ϑ t ^ 2 +
    ((1 / k) / 2) * (∫ x in (0 : ℝ)..D, (1 + x) * predictorBacksteppingState k D ϑ U t x ^ 2) +
    (1 / 2) * predictorBacksteppingState k D ϑ U t D ^ 2

/-- Definitional unfolding of `ODE.predictorLyapunov`. -/
lemma predictorLyapunov_def (k D : ℝ) (ϑ U : ℝ → ℝ) (t : ℝ) :
    predictorLyapunov k D ϑ U t =
      (1 / 2) * ϑ t ^ 2 +
        ((1 / k) / 2) *
          (∫ x in (0 : ℝ)..D, (1 + x) * predictorBacksteppingState k D ϑ U t x ^ 2) +
        (1 / 2) * predictorBacksteppingState k D ϑ U t D ^ 2 := rfl

/-- Explicit lower equivalence constant relating `ODE.predictorLyapunov` and
`ODE.predictorStateNormSq`. -/
noncomputable def predictorLyapunovLower (k D : ℝ) : ℝ :=
  min (1 / 2) ((1 / k) / 2) * backsteppingNormLower k D

/-- Explicit upper equivalence constant relating `ODE.predictorLyapunov` and
`ODE.predictorStateNormSq`. -/
noncomputable def predictorLyapunovUpper (k D : ℝ) : ℝ :=
  max (1 / 2) (((1 / k) / 2) * (1 + D)) * backsteppingNormUpper k D

/-- Explicit exponential decay rate of `ODE.predictorLyapunov` above the critical cutoff:
$\mu = \min\bigl(\frac{k}{2}, \frac{1}{2(1 + D)}, c - c_{\mathrm{crit}}(k, D)\bigr)$. -/
noncomputable def predictorDecayRate (k D c : ℝ) : ℝ :=
  min (k / 2) (min (1 / (2 * (1 + D))) (c - criticalPredictorCutoff k D))

/-- Explicit perturbation gain on $g(t)^2$ above the critical cutoff:
$C_g = \frac{(c k)^2}{2 (c - c_{\mathrm{crit}}(k, D))}$. -/
noncomputable def predictorPerturbGain (k D c : ℝ) : ℝ :=
  (c * k) ^ 2 / (2 * (c - criticalPredictorCutoff k D))

/-- Strict positivity of `ODE.predictorLyapunovLower` for $k > 0$. -/
lemma predictorLyapunovLower_pos {k : ℝ} (hk : 0 < k) (D : ℝ) : 0 < predictorLyapunovLower k D :=
  mul_pos (lt_min (by norm_num) (by positivity)) (backsteppingNormLower_pos k D)

/-- Strict positivity of `ODE.predictorLyapunovUpper` for all $k, D$. -/
lemma predictorLyapunovUpper_pos (k D : ℝ) : 0 < predictorLyapunovUpper k D :=
  mul_pos (lt_max_of_lt_left (by norm_num)) (backsteppingNormUpper_pos k D)

/-- Strict positivity of `ODE.predictorDecayRate`. -/
lemma predictorDecayRate_pos {k D c : ℝ} (hD : 0 ≤ D) (hk : 0 < k)
    (hc : criticalPredictorCutoff k D < c) : 0 < predictorDecayRate k D c :=
  lt_min (by positivity) (lt_min (by positivity) (sub_pos.mpr hc))

/-- Nonnegativity of `ODE.predictorPerturbGain` when $c > c_{\mathrm{crit}}(k, D)$. -/
lemma predictorPerturbGain_nonneg {k D c : ℝ} (hc : criticalPredictorCutoff k D < c) :
    0 ≤ predictorPerturbGain k D c := by
  have : 0 < c - criticalPredictorCutoff k D := sub_pos.mpr hc
  dsimp only [predictorPerturbGain]; positivity

private lemma continuousOn_shifted_Icc {D : ℝ} {U : ℝ → ℝ} (hU : ContinuousOn U (Ici (-D)))
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (fun s ↦ U (t + s - D)) (Icc 0 D) :=
  hU.comp ((continuous_const.add continuous_id).sub continuous_const).continuousOn
    fun x hx ↦ by simp only [mem_Ici]; linarith [hx.1]

private lemma integral_one_add_mul_sq_le {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ContinuousOn f (Icc 0 D)) :
    ∫ x in (0 : ℝ)..D, (1 + x) * f x ^ 2 ≤ (1 + D) * ∫ x in (0 : ℝ)..D, f x ^ 2 := by
  have hi1 : IntervalIntegrable (fun x ↦ (1 + x) * f x ^ 2) volume 0 D :=
    integrable_Icc_of_continuousOn hD
      (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).mul (hf.pow 2))
  have hi2 : IntervalIntegrable (fun x ↦ (1 + D) * f x ^ 2) volume 0 D :=
    (integrable_Icc_of_continuousOn hD (hf.pow 2)).const_mul (1 + D)
  have hm := intervalIntegral.integral_mono_on hD hi1 hi2 fun x hx ↦
    mul_le_mul_of_nonneg_right (by linarith [hx.2]) (sq_nonneg _)
  rwa [intervalIntegral.integral_const_mul] at hm

/-- Lower bound on `ODE.predictorLyapunov` in terms of `ODE.predictorStateNormSq`. -/
theorem predictorLyapunovLower_mul_le_predictorLyapunov {D k : ℝ} {ϑ U : ℝ → ℝ}
    (hD : 0 ≤ D) (hk : 0 < k) (hU : ContinuousOn U (Ici (-D))) {t : ℝ} (ht : 0 ≤ t) :
    predictorLyapunovLower k D *
        predictorStateNormSq D (ϑ t) (fun x ↦ U (t + x - D)) (U t) ≤
      predictorLyapunov k D ϑ U t := by
  let u : ℝ → ℝ := fun x ↦ U (t + x - D)
  let w : ℝ → ℝ := backsteppingTransform k (ϑ t) u
  have hu_cont := continuousOn_shifted_Icc hU ht
  have hw_cont := continuousOn_backsteppingTransform k (ϑ t) hD hu_cont
  have hw_eq := predictorBacksteppingState_eq_backsteppingTransform k D ϑ U t
  have hi1 : IntervalIntegrable (fun x ↦ w x ^ 2) volume 0 D :=
    integrable_Icc_of_continuousOn hD (hw_cont.pow 2)
  have hi2 : IntervalIntegrable (fun x ↦ (1 + x) * w x ^ 2) volume 0 D :=
    integrable_Icc_of_continuousOn hD
      (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).mul (hw_cont.pow 2))
  have hint_le : ∫ x in (0 : ℝ)..D, w x ^ 2 ≤ ∫ x in (0 : ℝ)..D, (1 + x) * w x ^ 2 :=
    intervalIntegral.integral_mono_on hD hi1 hi2
      fun x hx ↦ le_mul_of_one_le_left (sq_nonneg _) (by linarith [hx.1])
  let m : ℝ := min (1 / 2) ((1 / k) / 2)
  have hV_ge : m * predictorStateNormSq D (ϑ t) w (w D) ≤ predictorLyapunov k D ϑ U t := by
    rw [predictorStateNormSq_def, predictorLyapunov_def]; simp_rw [hw_eq]
    have h_a := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) ((1 / k) / 2)) (sq_nonneg (ϑ t))
    have h_b := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) ((1 / k) / 2)) (sq_nonneg (w D))
    have h_c : m * ∫ x in (0 : ℝ)..D, w x ^ 2 ≤
        ((1 / k) / 2) * ∫ x in (0 : ℝ)..D, (1 + x) * w x ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hint_le (by positivity))
    linarith
  have hnorm := backsteppingNormLower_mul_le_predictorStateNormSq_backsteppingTransform k (ϑ t)
    hD hu_cont
  rw [add_sub_cancel_right] at hnorm
  change backsteppingNormLower k D * predictorStateNormSq D (ϑ t) u (U t) ≤
    predictorStateNormSq D (ϑ t) w (w D) at hnorm
  calc predictorLyapunovLower k D * predictorStateNormSq D (ϑ t) u (U t)
      = m * (backsteppingNormLower k D * predictorStateNormSq D (ϑ t) u (U t)) := by
        dsimp only [predictorLyapunovLower, m]; ring
    _ ≤ m * predictorStateNormSq D (ϑ t) w (w D) :=
        mul_le_mul_of_nonneg_left hnorm (le_min (by norm_num) (by positivity))
    _ ≤ predictorLyapunov k D ϑ U t := hV_ge

/-- Upper bound on `ODE.predictorLyapunov` in terms of `ODE.predictorStateNormSq`. -/
theorem predictorLyapunov_le_predictorLyapunovUpper_mul {D k : ℝ} {ϑ U : ℝ → ℝ}
    (hD : 0 ≤ D) (hk : 0 < k) (hU : ContinuousOn U (Ici (-D))) {t : ℝ} (ht : 0 ≤ t) :
    predictorLyapunov k D ϑ U t ≤
      predictorLyapunovUpper k D *
        predictorStateNormSq D (ϑ t) (fun x ↦ U (t + x - D)) (U t) := by
  let u : ℝ → ℝ := fun x ↦ U (t + x - D)
  let w : ℝ → ℝ := backsteppingTransform k (ϑ t) u
  have hu_cont := continuousOn_shifted_Icc hU ht
  have hw_cont := continuousOn_backsteppingTransform k (ϑ t) hD hu_cont
  have hw_eq := predictorBacksteppingState_eq_backsteppingTransform k D ϑ U t
  have hint_le := integral_one_add_mul_sq_le hD hw_cont
  let M : ℝ := max (1 / 2) (((1 / k) / 2) * (1 + D))
  have hV_le : predictorLyapunov k D ϑ U t ≤ M * predictorStateNormSq D (ϑ t) w (w D) := by
    rw [predictorStateNormSq_def, predictorLyapunov_def]; simp_rw [hw_eq]
    have h_a := mul_le_mul_of_nonneg_right
      (le_max_left (1 / 2) (((1 / k) / 2) * (1 + D))) (sq_nonneg (ϑ t))
    have h_b := mul_le_mul_of_nonneg_right
      (le_max_left (1 / 2) (((1 / k) / 2) * (1 + D))) (sq_nonneg (w D))
    have h_c : ((1 / k) / 2) * ∫ x in (0 : ℝ)..D, (1 + x) * w x ^ 2 ≤
        M * ∫ x in (0 : ℝ)..D, w x ^ 2 :=
      calc ((1 / k) / 2) * ∫ x in (0 : ℝ)..D, (1 + x) * w x ^ 2
          ≤ (((1 / k) / 2) * (1 + D)) * ∫ x in (0 : ℝ)..D, w x ^ 2 :=
            (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
        _ ≤ M * ∫ x in (0 : ℝ)..D, w x ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _)
    linarith
  have hnorm := predictorStateNormSq_backsteppingTransform_le k (ϑ t) hD hu_cont
  rw [add_sub_cancel_right] at hnorm
  change predictorStateNormSq D (ϑ t) w (w D) ≤
    backsteppingNormUpper k D * predictorStateNormSq D (ϑ t) u (U t) at hnorm
  calc predictorLyapunov k D ϑ U t ≤ M * predictorStateNormSq D (ϑ t) w (w D) := hV_le
    _ ≤ M * (backsteppingNormUpper k D * predictorStateNormSq D (ϑ t) u (U t)) :=
        mul_le_mul_of_nonneg_left hnorm (le_trans (by norm_num) (le_max_left _ _))
    _ = predictorLyapunovUpper k D * predictorStateNormSq D (ϑ t) u (U t) := by
        dsimp only [predictorLyapunovUpper, M]; ring

/-- Nonnegativity of `ODE.predictorLyapunov` for $D \ge 0$, $k > 0$, $t \ge 0$. -/
lemma predictorLyapunov_nonneg {D k : ℝ} {ϑ U : ℝ → ℝ} (hD : 0 ≤ D) (hk : 0 < k)
    (hU : ContinuousOn U (Ici (-D))) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ predictorLyapunov k D ϑ U t :=
  (mul_nonneg (predictorLyapunovLower_pos hk D).le
    (predictorStateNormSq_nonneg hD _ _ _)).trans
    (predictorLyapunovLower_mul_le_predictorLyapunov hD hk hU ht)

/-- **Forward derivative of `ODE.predictorLyapunov`** along any filtered predictor solution on
$[0, \infty)$: requires only continuity of $U$ on $[-D, \infty)$, with no $C^1$ regularity on
initial histories. -/
theorem hasDerivWithinAt_predictorLyapunov {D k c : ℝ} {g ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c g ϑ U) (hD : 0 ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (predictorLyapunov k D ϑ U)
      (ϑ t * U (t - D) +
        ((1 / k) / 2) * ((1 + D) * predictorBacksteppingState k D ϑ U t D ^ 2 -
          predictorBacksteppingState k D ϑ U t 0 ^ 2 -
          ∫ x in (0 : ℝ)..D, predictorBacksteppingState k D ϑ U t x ^ 2) +
        predictorBacksteppingState k D ϑ U t D *
          (-c * predictorBacksteppingState k D ϑ U t D - c * k * g t + k * U t))
      (Ici 0) t := by
  let w := predictorBacksteppingState k D ϑ U
  let W0 : ℝ → ℝ := fun y ↦ U y + k * (ϑ 0 + ∫ σ in (-D)..y, U σ)
  have hW0_cont : ContinuousOn W0 (Ici (-D)) := by
    have hU_prim : ContinuousOn (fun y ↦ ∫ σ in (-D)..y, U σ) (Ici (-D)) := fun y hy ↦ by
      have hp := continuousOn_primitive_Icc (by linarith [mem_Ici.mp hy] : -D ≤ y + 1)
        (hsol.continuousOn_U.mono Icc_subset_Ici_self)
      exact (hp y ⟨hy, by linarith⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))
    exact hsol.continuousOn_U.add (continuousOn_const.mul (continuousOn_const.add hU_prim))
  have hw_eq_W0 : ∀ s ≥ 0, ∀ x ≥ 0, w s x = W0 (s + x - D) :=
    fun s hs x hx ↦ hsol.predictorBacksteppingState_eq_history hs hx
  have hterm1 : HasDerivWithinAt (fun s ↦ (1 / 2) * ϑ s ^ 2) (ϑ t * U (t - D)) (Ici 0) t :=
    (((hsol.hasDerivWithinAt_ϑ t ht).pow 2).const_mul (1 / 2)).congr_deriv (by ring)
  let I1 : ℝ → ℝ := fun s ↦ ∫ y in (s - D)..s, W0 y ^ 2
  let I2 : ℝ → ℝ := fun s ↦ ∫ y in (s - D)..s, y * W0 y ^ 2
  have hW0sq_cont : ContinuousOn (fun y ↦ W0 y ^ 2) (Ici (-D)) := hW0_cont.pow 2
  have hyW0sq_cont : ContinuousOn (fun y ↦ y * W0 y ^ 2) (Ici (-D)) :=
    continuousOn_id.mul hW0sq_cont
  have hlin_deriv : HasDerivWithinAt (fun s : ℝ ↦ 1 + D - s) (-1) (Ici 0) t :=
    ((hasDerivWithinAt_const t (Ici 0) (1 + D)).fun_sub (hasDerivWithinAt_id t (Ici 0))).congr_deriv
      (by ring)
  have hcomb_deriv : HasDerivWithinAt (fun s ↦ (1 + D - s) * I1 s + I2 s)
      ((-1) * I1 t + (1 + D - t) * (W0 t ^ 2 - W0 (t - D) ^ 2) +
        (t * W0 t ^ 2 - (t - D) * W0 (t - D) ^ 2)) (Ici 0) t :=
    (hlin_deriv.fun_mul (hasDerivWithinAt_integral_shift hD hW0sq_cont ht)).fun_add
      (hasDerivWithinAt_integral_shift hD hyW0sq_cont ht)
  have hInt_congr : ∀ s ∈ Ici 0,
      ∫ x in (0 : ℝ)..D, (1 + x) * w s x ^ 2 = (1 + D - s) * I1 s + I2 s := fun s hs ↦ by
    have hs' : 0 ≤ s := hs
    have hcongr_x : ∫ x in (0 : ℝ)..D, (1 + x) * w s x ^ 2 =
        ∫ x in (0 : ℝ)..D, (1 + x) * W0 (s + x - D) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hD] at hx; rw [hw_eq_W0 s hs' x hx.1]
    have hshift : ∫ x in (0 : ℝ)..D, (1 + x) * W0 (s + x - D) ^ 2 =
        ∫ y in (s - D)..s, (1 + D - s + y) * W0 y ^ 2 := by
      have hfun : (fun x ↦ (1 + x) * W0 (s + x - D) ^ 2) =
          fun x ↦ (1 + D - s + ((s - D) + x)) * W0 ((s - D) + x) ^ 2 := by ext x; ring_nf
      rw [hfun, intervalIntegral.integral_comp_add_left
        (fun y ↦ (1 + D - s + y) * W0 y ^ 2) (s - D)]; ring_nf
    have hi1 := integrable_Icc_of_continuousOn (by linarith : s - D ≤ s)
      (hW0sq_cont.mono fun y hy ↦ by simp only [mem_Ici]; linarith [hy.1])
    have hi2 := integrable_Icc_of_continuousOn (by linarith : s - D ≤ s)
      (hyW0sq_cont.mono fun y hy ↦ by simp only [mem_Ici]; linarith [hy.1])
    have hsplit : (fun y ↦ (1 + D - s + y) * W0 y ^ 2) =
        fun y ↦ (1 + D - s) * W0 y ^ 2 + y * W0 y ^ 2 := by ext y; ring
    rw [hcongr_x, hshift, hsplit, intervalIntegral.integral_add (hi1.const_mul _) hi2,
      intervalIntegral.integral_const_mul]
  have hI1_eq' : (∫ y in (t - D)..t, W0 y ^ 2) = ∫ x in (0 : ℝ)..D, w t x ^ 2 := by
    have h1 : ∫ x in (0 : ℝ)..D, w t x ^ 2 = ∫ x in (0 : ℝ)..D, W0 ((t - D) + x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hD] at hx; rw [hw_eq_W0 t ht x hx.1]; ring_nf
    rw [h1, intervalIntegral.integral_comp_add_left (fun y ↦ W0 y ^ 2) (t - D)]; ring_nf
  have hterm2_int : HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..D, (1 + x) * w s x ^ 2)
      ((1 + D) * w t D ^ 2 - w t 0 ^ 2 - ∫ x in (0 : ℝ)..D, w t x ^ 2) (Ici 0) t := by
    refine (hcomb_deriv.congr hInt_congr (hInt_congr t ht)).congr_deriv ?_
    change (-1) * (∫ y in (t - D)..t, W0 y ^ 2) + (1 + D - t) * (W0 t ^ 2 - W0 (t - D) ^ 2) +
      (t * W0 t ^ 2 - (t - D) * W0 (t - D) ^ 2) = _
    rw [hI1_eq', hw_eq_W0 t ht D hD, hw_eq_W0 t ht 0 le_rfl]
    simp only [add_sub_cancel_right, add_zero]; ring
  have hQ_deriv : HasDerivWithinAt (fun s ↦ ∫ σ in (-D)..s, U σ) (U t) (Ici 0) t :=
    ((hasDerivWithinAt_integral_of_continuousOn_Icc (hsol.continuousOn_U.mono Icc_subset_Ici_self)
      (⟨by linarith, by linarith⟩ : t ∈ Icc (-D) (t + 1))).mono
      (Icc_subset_Icc_left (neg_nonpos.mpr hD))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))
  have hwD_deriv : HasDerivWithinAt (fun s ↦ w s D)
      (-c * w t D - c * k * g t + k * U t) (Ici 0) t := by
    have hsum := (hsol.hasDerivWithinAt_U t ht).fun_add ((hQ_deriv.const_add (ϑ 0)).const_mul k)
    have hcongr_wD : ∀ s ∈ Ici 0, w s D = U s + k * (ϑ 0 + ∫ σ in (-D)..s, U σ) := fun s hs ↦ by
      simpa only [add_sub_cancel_right] using hw_eq_W0 s hs D hD
    refine (hsum.congr hcongr_wD (hcongr_wD t ht)).congr_deriv ?_
    dsimp only [w]; rw [predictorBacksteppingState_delay]; ring
  exact (hterm1.fun_add (hterm2_int.const_mul ((1 / k) / 2))).fun_add
    (((hwD_deriv.pow 2).const_mul (1 / 2)).congr_deriv (by ring))

/-- **Perturbed Lyapunov dissipation inequality**: for $D \ge 0$, $k > 0$,
$c > c_{\mathrm{crit}}(k, D)$, and $t \ge 0$, the Lyapunov functional satisfies
$V'(t) \le -\mu V(t) + C_g g(t)^2$ with $\mu = \mathrm{predictorDecayRate}(k, D, c) > 0$
and $C_g = \mathrm{predictorPerturbGain}(k, D, c) \ge 0$. -/
theorem predictorLyapunov_deriv_le_perturbed {D k c : ℝ} {g ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c g ϑ U) (hD : 0 ≤ D) (hk : 0 < k)
    (hc : criticalPredictorCutoff k D < c) {t : ℝ} (ht : 0 ≤ t) :
    ∃ V' : ℝ, HasDerivWithinAt (predictorLyapunov k D ϑ U) V' (Ici 0) t ∧
      V' ≤ -(predictorDecayRate k D c) * predictorLyapunov k D ϑ U t +
        predictorPerturbGain k D c * g t ^ 2 := by
  let w := predictorBacksteppingState k D ϑ U
  let V' : ℝ := ϑ t * U (t - D) +
    ((1 / k) / 2) * ((1 + D) * w t D ^ 2 - w t 0 ^ 2 - ∫ x in (0 : ℝ)..D, w t x ^ 2) +
    w t D * (-c * w t D - c * k * g t + k * U t)
  refine ⟨V', hasDerivWithinAt_predictorLyapunov hsol hD ht, ?_⟩
  have hu_cont := continuousOn_shifted_Icc hsol.continuousOn_U ht
  have hw_cont : ContinuousOn (w t) (Icc 0 D) :=
    (continuousOn_backsteppingTransform k (ϑ t) hD hu_cont).congr
      fun s _ ↦ predictorBacksteppingState_eq_backsteppingTransform k D ϑ U t s
  have hUt_eq : U t = w t D - k * (Real.exp (-k * D) * ϑ t +
      ∫ σ in (0 : ℝ)..D, Real.exp (-k * (D - σ)) * w t σ) := by
    have hinv := backsteppingInverse_backsteppingTransform k (ϑ t) hD hu_cont ⟨hD, le_rfl⟩
    rw [backsteppingInverse_apply, add_sub_cancel_right] at hinv
    simp_rw [← predictorBacksteppingState_eq_backsteppingTransform] at hinv; exact hinv.symm
  have hUtD_eq : U (t - D) = w t 0 - k * ϑ t := by
    have hw0 := predictorBacksteppingState_zero k D ϑ U t; linarith
  have h1_bound : ϑ t * U (t - D) - ((1 / k) / 2) * w t 0 ^ 2 ≤ -(k / 2) * ϑ t ^ 2 := by
    rw [hUtD_eq]
    have hsq : 0 ≤ (1 / (2 * k)) * (k * ϑ t - w t 0) ^ 2 := by positivity
    linarith [show ϑ t * (w t 0 - k * ϑ t) - ((1 / k) / 2) * w t 0 ^ 2 + (k / 2) * ϑ t ^ 2 =
      -((1 / (2 * k)) * (k * ϑ t - w t 0) ^ 2) by field_simp; ring]
  have h2_bound : -k ^ 2 * Real.exp (-k * D) * w t D * ϑ t ≤
      (k / 4) * ϑ t ^ 2 + ((1 / k) * k ^ 4 * Real.exp (-2 * k * D)) * w t D ^ 2 := by
    have hsq : 0 ≤ (1 / k) * ((k / 2) * ϑ t + k ^ 2 * Real.exp (-k * D) * w t D) ^ 2 := by
      positivity
    have hexp2 : Real.exp (-k * D) ^ 2 = Real.exp (-2 * k * D) := by
      rw [exp_sq_eq_exp_two_mul, show 2 * (-k * D) = -2 * k * D by ring]
    linarith [show (k / 4) * ϑ t ^ 2 + ((1 / k) * k ^ 4 * Real.exp (-2 * k * D)) * w t D ^ 2 +
        k ^ 2 * Real.exp (-k * D) * w t D * ϑ t =
        (1 / k) * ((k / 2) * ϑ t + k ^ 2 * Real.exp (-k * D) * w t D) ^ 2 by
      rw [← hexp2]; field_simp; ring]
  have h3_bound :
      -k ^ 2 * w t D * (∫ σ in (0 : ℝ)..D, Real.exp (-k * (D - σ)) * w t σ) -
          ((1 / k) / 4) * (∫ x in (0 : ℝ)..D, w t x ^ 2) ≤
        (k * ∫ σ in (0 : ℝ)..D, k ^ 4 * Real.exp (-2 * k * (D - σ))) * w t D ^ 2 := by
    have hiA : IntervalIntegrable (fun σ ↦ Real.exp (-k * (D - σ)) * w t σ) volume 0 D :=
      integrable_Icc_of_continuousOn hD (ContinuousOn.mul (by fun_prop) hw_cont)
    have hiB : IntervalIntegrable (fun σ ↦ w t σ ^ 2) volume 0 D :=
      integrable_Icc_of_continuousOn hD (hw_cont.pow 2)
    have hpt : ∀ σ ∈ Icc 0 D,
        -k ^ 2 * w t D * (Real.exp (-k * (D - σ)) * w t σ) - ((1 / k) / 4) * w t σ ^ 2 ≤
          k * (k ^ 4 * Real.exp (-2 * k * (D - σ))) * w t D ^ 2 := fun σ _ ↦ by
      have hsq : 0 ≤ (1 / (4 * k)) * (w t σ + 2 * k ^ 3 * Real.exp (-k * (D - σ)) * w t D) ^ 2 := by
        positivity
      have hexp2 : Real.exp (-k * (D - σ)) ^ 2 = Real.exp (-2 * k * (D - σ)) := by
        rw [exp_sq_eq_exp_two_mul, show 2 * (-k * (D - σ)) = -2 * k * (D - σ) by ring]
      linarith [show k * (k ^ 4 * Real.exp (-2 * k * (D - σ))) * w t D ^ 2 +
          ((1 / k) / 4) * w t σ ^ 2 + k ^ 2 * w t D * (Real.exp (-k * (D - σ)) * w t σ) =
          (1 / (4 * k)) * (w t σ + 2 * k ^ 3 * Real.exp (-k * (D - σ)) * w t D) ^ 2 by
        rw [← hexp2]; field_simp; ring]
    have hm := intervalIntegral.integral_mono_on hD
      ((hiA.const_mul (-k ^ 2 * w t D)).sub (hiB.const_mul ((1 / k) / 4)))
      (Continuous.intervalIntegrable (by fun_prop) 0 D) hpt
    rw [intervalIntegral.integral_sub (hiA.const_mul _) (hiB.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hm
    linarith
  let δ : ℝ := c - criticalPredictorCutoff k D
  have hδ : 0 < δ := sub_pos.mpr hc
  have h4_bound : -(δ / 2) * w t D ^ 2 - c * k * w t D * g t ≤
      predictorPerturbGain k D c * g t ^ 2 := by
    have hsq : 0 ≤ (1 / (2 * δ)) * (δ * w t D + c * k * g t) ^ 2 := by positivity
    linarith [show predictorPerturbGain k D c * g t ^ 2 + (δ / 2) * w t D ^ 2 +
        c * k * w t D * g t = (1 / (2 * δ)) * (δ * w t D + c * k * g t) ^ 2 by
      dsimp only [predictorPerturbGain, δ]; field_simp; ring]
  have hV'_eq : V' = (ϑ t * U (t - D) - ((1 / k) / 2) * w t 0 ^ 2) +
      (-k ^ 2 * Real.exp (-k * D) * w t D * ϑ t) +
      (-k ^ 2 * w t D * (∫ σ in (0 : ℝ)..D, Real.exp (-k * (D - σ)) * w t σ) -
        ((1 / k) / 4) * (∫ x in (0 : ℝ)..D, w t x ^ 2)) +
      (-(δ / 2) * w t D ^ 2 - c * k * w t D * g t) +
      (((1 / k) * (1 + D) / 2 + k - c + δ / 2) * w t D ^ 2) -
      ((1 / k) / 4) * (∫ x in (0 : ℝ)..D, w t x ^ 2) := by dsimp only [V']; rw [hUt_eq]; ring
  have hsum_coeff : (1 / k) * (1 + D) / 2 + k - c + δ / 2 =
      -((1 / k) * k ^ 4 * Real.exp (-2 * k * D)) -
        k * (∫ σ in (0 : ℝ)..D, k ^ 4 * Real.exp (-2 * k * (D - σ))) - δ / 2 := by
    dsimp only [δ, criticalPredictorCutoff]; ring
  have hV'_le : V' ≤ -(k / 4) * ϑ t ^ 2 - ((1 / k) / 4) * (∫ x in (0 : ℝ)..D, w t x ^ 2) -
      (δ / 2) * w t D ^ 2 + predictorPerturbGain k D c * g t ^ 2 := by
    rw [hV'_eq, hsum_coeff]; linarith
  let μ : ℝ := predictorDecayRate k D c
  have hμ1 : μ ≤ k / 2 := min_le_left _ _
  have hμ2 : μ ≤ 1 / (2 * (1 + D)) := (min_le_right _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hint_le := integral_one_add_mul_sq_le hD hw_cont
  have hV_a : μ * ((1 / 2) * ϑ t ^ 2) ≤ (k / 4) * ϑ t ^ 2 := by nlinarith [sq_nonneg (ϑ t)]
  have hV_b : μ * ((1 / 2) * w t D ^ 2) ≤ (δ / 2) * w t D ^ 2 := by nlinarith [sq_nonneg (w t D)]
  have hV_c : μ * (((1 / k) / 2) * ∫ x in (0 : ℝ)..D, (1 + x) * w t x ^ 2) ≤
      ((1 / k) / 4) * ∫ x in (0 : ℝ)..D, w t x ^ 2 := by
    have hD1 : 0 < 1 + D := by linarith
    have hk_inv : 0 ≤ (1 / k) / 2 := by positivity
    calc μ * (((1 / k) / 2) * ∫ x in (0 : ℝ)..D, (1 + x) * w t x ^ 2)
        ≤ (1 / (2 * (1 + D))) * (((1 / k) / 2) * ∫ x in (0 : ℝ)..D, (1 + x) * w t x ^ 2) :=
          mul_le_mul_of_nonneg_right hμ2 (mul_nonneg hk_inv
            (intervalIntegral.integral_nonneg hD fun _ hx ↦ mul_nonneg (by linarith [hx.1])
              (sq_nonneg _)))
      _ ≤ (1 / (2 * (1 + D))) * (((1 / k) / 2) * ((1 + D) * ∫ x in (0 : ℝ)..D, w t x ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le hk_inv) (by positivity)
      _ = ((1 / k) / 4) * ∫ x in (0 : ℝ)..D, w t x ^ 2 := by field_simp; ring
  have hμV : μ * predictorLyapunov k D ϑ U t ≤
      (k / 4) * ϑ t ^ 2 + ((1 / k) / 4) * (∫ x in (0 : ℝ)..D, w t x ^ 2) + (δ / 2) * w t D ^ 2 := by
    change μ * ((1 / 2) * ϑ t ^ 2 + ((1 / k) / 2) * (∫ x in (0 : ℝ)..D, (1 + x) * w t x ^ 2) +
        (1 / 2) * w t D ^ 2) ≤ _
    linarith
  linarith

/-- **Exponential decay of `ODE.predictorLyapunov`** along unperturbed filtered predictor
solutions ($g = 0$):
$V(t) \le V(0) e^{-\mu t}$ for all $t \ge 0$, where $\mu = \mathrm{predictorDecayRate}(k, D, c)$. -/
theorem predictorLyapunov_exp_decay_of_unperturbed {D k c : ℝ} {ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c 0 ϑ U) (hD : 0 ≤ D) (hk : 0 < k)
    (hc : criticalPredictorCutoff k D < c) {t : ℝ} (ht : 0 ≤ t) :
    predictorLyapunov k D ϑ U t ≤
      predictorLyapunov k D ϑ U 0 * Real.exp (-(predictorDecayRate k D c) * t) :=
  exp_decay_of_exists_derivWithinAt_le (fun s hs ↦ by
    obtain ⟨V', hV', hle⟩ := predictorLyapunov_deriv_le_perturbed hsol hD hk hc hs
    exact ⟨V', hV', by simpa only [Pi.zero_apply, sq, mul_zero, add_zero] using hle⟩) ht

/-- **Exponential decay of the predictor state norm** along unperturbed filtered predictor
solutions ($g = 0$):
$\|(\vartheta(t), U_t, U(t))\|_{\mathrm{pred}} \le \sqrt{\alpha_2 / \alpha_1}\, e^{-(\mu / 2) t}\,
\|(\vartheta(0), U_0, U(0))\|_{\mathrm{pred}}$ for all $t \ge 0$. -/
theorem predictorStateNorm_exp_decay_of_unperturbed {D k c : ℝ} {ϑ U : ℝ → ℝ}
    (hsol : IsFilteredPredictorSol D k c 0 ϑ U) (hD : 0 ≤ D) (hk : 0 < k)
    (hc : criticalPredictorCutoff k D < c) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (predictorStateNormSq D (ϑ t) (fun x ↦ U (t + x - D)) (U t)) ≤
      Real.sqrt (predictorLyapunovUpper k D / predictorLyapunovLower k D) *
        Real.exp (-(predictorDecayRate k D c / 2) * t) *
        Real.sqrt (predictorStateNormSq D (ϑ 0) (fun x ↦ U (x - D)) (U 0)) := by
  have hdec := sqrt_state_norm_decay_of_lyap_equiv
    (predictorLyapunovLower_pos hk D) (predictorLyapunovUpper_pos k D)
    (predictorLyapunovLower_mul_le_predictorLyapunov (ϑ := ϑ) hD hk hsol.continuousOn_U ht)
    (predictorLyapunov_exp_decay_of_unperturbed hsol hD hk hc ht)
    (predictorLyapunov_le_predictorLyapunovUpper_mul (ϑ := ϑ) hD hk hsol.continuousOn_U le_rfl)
  simpa only [zero_add] using hdec

end FilteredPredictor

section MultiChannel

/-- Multi-channel squared predictor state norm summed over all channels $i \in \iota$. -/
noncomputable def multiChannelStateNormSq {ι : Type*} [Fintype ι]
    (D : ι → ℝ) (ϑ : ι → ℝ) (u : ι → ℝ → ℝ) (uD : ι → ℝ) : ℝ :=
  ∑ i : ι, predictorStateNormSq (D i) (ϑ i) (u i) (uD i)

/-- Definitional unfolding of `ODE.multiChannelStateNormSq`. -/
lemma multiChannelStateNormSq_def {ι : Type*} [Fintype ι]
    (D : ι → ℝ) (ϑ : ι → ℝ) (u : ι → ℝ → ℝ) (uD : ι → ℝ) :
    multiChannelStateNormSq D ϑ u uD =
      ∑ i : ι, predictorStateNormSq (D i) (ϑ i) (u i) (uD i) := rfl

/-- Nonnegativity of `ODE.multiChannelStateNormSq` when $D_i \ge 0$ for all $i$. -/
lemma multiChannelStateNormSq_nonneg {ι : Type*} [Fintype ι] {D : ι → ℝ} (hD : ∀ i, 0 ≤ D i)
    (ϑ : ι → ℝ) (u : ι → ℝ → ℝ) (uD : ι → ℝ) : 0 ≤ multiChannelStateNormSq D ϑ u uD :=
  Finset.sum_nonneg fun i _ ↦ predictorStateNormSq_nonneg (hD i) (ϑ i) (u i) (uD i)

/-- Multi-channel Lyapunov--Krasovskii functional $\sum_{i \in \iota} V_i(t)$. -/
noncomputable def multiChannelPredictorLyapunov {ι : Type*} [Fintype ι]
    (k D : ι → ℝ) (ϑ U : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : ι, predictorLyapunov (k i) (D i) (ϑ i) (U i) t

/-- Definitional unfolding of `ODE.multiChannelPredictorLyapunov`. -/
lemma multiChannelPredictorLyapunov_def {ι : Type*} [Fintype ι]
    (k D : ι → ℝ) (ϑ U : ι → ℝ → ℝ) (t : ℝ) :
    multiChannelPredictorLyapunov k D ϑ U t =
      ∑ i : ι, predictorLyapunov (k i) (D i) (ϑ i) (U i) t := rfl

/-- Uniform lower Lyapunov-to-norm constant across a nonempty finite channel set. -/
noncomputable def multiChannelLyapunovLower {ι : Type*} [Fintype ι] [Nonempty ι]
    (k D : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ predictorLyapunovLower (k i) (D i)

/-- Uniform upper Lyapunov-to-norm constant across a nonempty finite channel set. -/
noncomputable def multiChannelLyapunovUpper {ι : Type*} [Fintype ι] [Nonempty ι]
    (k D : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ predictorLyapunovUpper (k i) (D i)

/-- Uniform exponential decay rate $\min_{i \in \iota} \mu_i$ across channels. -/
noncomputable def multiChannelDecayRate {ι : Type*} [Fintype ι] [Nonempty ι]
    (k D c : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ predictorDecayRate (k i) (D i) (c i)

/-- Uniform perturbation gain $\max_{i \in \iota} C_{g, i}$ across channels. -/
noncomputable def multiChannelPerturbGain {ι : Type*} [Fintype ι] [Nonempty ι]
    (k D c : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ predictorPerturbGain (k i) (D i) (c i)

/-- Strict positivity of `ODE.multiChannelLyapunovLower` when $k_i > 0$ for all $i$. -/
lemma multiChannelLyapunovLower_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ι → ℝ} (hk : ∀ i, 0 < k i) (D : ι → ℝ) : 0 < multiChannelLyapunovLower k D :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ predictorLyapunovLower_pos (hk i) (D i)

/-- Strict positivity of `ODE.multiChannelLyapunovUpper`. -/
lemma multiChannelLyapunovUpper_pos {ι : Type*} [Fintype ι] [Nonempty ι] (k D : ι → ℝ) :
    0 < multiChannelLyapunovUpper k D :=
  (predictorLyapunovUpper_pos (k (Classical.arbitrary ι)) (D (Classical.arbitrary ι))).trans_le
    (Finset.le_sup' (fun i ↦ predictorLyapunovUpper (k i) (D i)) (Finset.mem_univ _))

/-- Strict positivity of `ODE.multiChannelDecayRate`. -/
lemma multiChannelDecayRate_pos {ι : Type*} [Fintype ι] [Nonempty ι] {k D c : ι → ℝ}
    (hD : ∀ i, 0 ≤ D i) (hk : ∀ i, 0 < k i)
    (hc : ∀ i, criticalPredictorCutoff (k i) (D i) < c i) : 0 < multiChannelDecayRate k D c :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ predictorDecayRate_pos (hD i) (hk i) (hc i)

/-- Nonnegativity of `ODE.multiChannelPerturbGain`. -/
lemma multiChannelPerturbGain_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {k D c : ι → ℝ}
    (hc : ∀ i, criticalPredictorCutoff (k i) (D i) < c i) : 0 ≤ multiChannelPerturbGain k D c :=
  (predictorPerturbGain_nonneg (hc (Classical.arbitrary ι))).trans
    (Finset.le_sup' (fun i ↦ predictorPerturbGain (k i) (D i) (c i)) (Finset.mem_univ _))

/-- Lower bound relating `ODE.multiChannelPredictorLyapunov` and `ODE.multiChannelStateNormSq`. -/
theorem multiChannelLyapunovLower_mul_le_multiChannelPredictorLyapunov {ι : Type*} [Fintype ι]
    [Nonempty ι] {D k : ι → ℝ} {ϑ U : ι → ℝ → ℝ} (hD : ∀ i, 0 ≤ D i) (hk : ∀ i, 0 < k i)
    (hU : ∀ i, ContinuousOn (U i) (Ici (-D i))) {t : ℝ} (ht : 0 ≤ t) :
    multiChannelLyapunovLower k D *
        multiChannelStateNormSq D (fun i ↦ ϑ i t) (fun i x ↦ U i (t + x - D i))
          (fun i ↦ U i t) ≤
      multiChannelPredictorLyapunov k D ϑ U t := by
  rw [multiChannelStateNormSq_def, multiChannelPredictorLyapunov_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right
    (Finset.inf'_le (fun j ↦ predictorLyapunovLower (k j) (D j)) (Finset.mem_univ i))
    (predictorStateNormSq_nonneg (hD i) (ϑ i t) (fun x ↦ U i (t + x - D i)) (U i t))).trans
    (predictorLyapunovLower_mul_le_predictorLyapunov (hD i) (hk i) (hU i) ht)

/-- Upper bound relating `ODE.multiChannelPredictorLyapunov` and `ODE.multiChannelStateNormSq`. -/
theorem multiChannelPredictorLyapunov_le_multiChannelLyapunovUpper_mul {ι : Type*} [Fintype ι]
    [Nonempty ι] {D k : ι → ℝ} {ϑ U : ι → ℝ → ℝ} (hD : ∀ i, 0 ≤ D i) (hk : ∀ i, 0 < k i)
    (hU : ∀ i, ContinuousOn (U i) (Ici (-D i))) {t : ℝ} (ht : 0 ≤ t) :
    multiChannelPredictorLyapunov k D ϑ U t ≤
      multiChannelLyapunovUpper k D *
        multiChannelStateNormSq D (fun i ↦ ϑ i t) (fun i x ↦ U i (t + x - D i))
          (fun i ↦ U i t) := by
  rw [multiChannelStateNormSq_def, multiChannelPredictorLyapunov_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦
    (predictorLyapunov_le_predictorLyapunovUpper_mul (hD i) (hk i) (hU i) ht).trans
      (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun j ↦ predictorLyapunovUpper (k j) (D j)) (Finset.mem_univ i))
        (predictorStateNormSq_nonneg (hD i) (ϑ i t) (fun x ↦ U i (t + x - D i)) (U i t)))

/-- **Multi-channel perturbed Lyapunov dissipation inequality**: summing channelwise derivatives
gives $V_{\mathrm{multi}}'(t) \le -\mu_{\mathrm{multi}} V_{\mathrm{multi}}(t) +
C_{g,\mathrm{multi}} \sum_i g_i(t)^2$. -/
theorem multiChannelPredictorLyapunov_deriv_le_perturbed {ι : Type*} [Fintype ι] [Nonempty ι]
    {D k c : ι → ℝ} {g ϑ U : ι → ℝ → ℝ}
    (hsol : ∀ i, IsFilteredPredictorSol (D i) (k i) (c i) (g i) (ϑ i) (U i))
    (hD : ∀ i, 0 ≤ D i) (hk : ∀ i, 0 < k i)
    (hc : ∀ i, criticalPredictorCutoff (k i) (D i) < c i) {t : ℝ} (ht : 0 ≤ t) :
    ∃ V' : ℝ, HasDerivWithinAt (multiChannelPredictorLyapunov k D ϑ U) V' (Ici 0) t ∧
      V' ≤ -(multiChannelDecayRate k D c) * multiChannelPredictorLyapunov k D ϑ U t +
        multiChannelPerturbGain k D c * ∑ i : ι, g i t ^ 2 := by
  choose V' hV' hle using fun i ↦
    predictorLyapunov_deriv_le_perturbed (hsol i) (hD i) (hk i) (hc i) ht
  refine ⟨∑ i : ι, V' i, HasDerivWithinAt.fun_sum fun i _ ↦ hV' i, ?_⟩
  rw [multiChannelPredictorLyapunov_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ (hle i).trans (add_le_add
    (mul_le_mul_of_nonneg_right (neg_le_neg (Finset.inf'_le
      (fun j ↦ predictorDecayRate (k j) (D j) (c j)) (Finset.mem_univ i)))
      (predictorLyapunov_nonneg (ϑ := ϑ i) (hD i) (hk i) (hsol i).continuousOn_U ht))
    (mul_le_mul_of_nonneg_right (Finset.le_sup'
      (fun j ↦ predictorPerturbGain (k j) (D j) (c j)) (Finset.mem_univ i)) (sq_nonneg (g i t))))

/-- **Multi-channel exponential decay of the Lyapunov functional** when $g_i = 0$ for all $i$. -/
theorem multiChannelPredictorLyapunov_exp_decay_of_unperturbed {ι : Type*} [Fintype ι] [Nonempty ι]
    {D k c : ι → ℝ} {ϑ U : ι → ℝ → ℝ}
    (hsol : ∀ i, IsFilteredPredictorSol (D i) (k i) (c i) 0 (ϑ i) (U i))
    (hD : ∀ i, 0 ≤ D i) (hk : ∀ i, 0 < k i)
    (hc : ∀ i, criticalPredictorCutoff (k i) (D i) < c i) {t : ℝ} (ht : 0 ≤ t) :
    multiChannelPredictorLyapunov k D ϑ U t ≤
      multiChannelPredictorLyapunov k D ϑ U 0 *
        Real.exp (-(multiChannelDecayRate k D c) * t) :=
  exp_decay_of_exists_derivWithinAt_le (fun s hs ↦ by
    obtain ⟨V', hV', hle⟩ := multiChannelPredictorLyapunov_deriv_le_perturbed hsol hD hk hc hs
    exact ⟨V', hV', by simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, add_zero] using hle⟩) ht

/-- **Multi-channel exponential decay of the joint predictor state norm** across finitely many
channels with distinct delays $D_i \ge 0$, gains $k_i > 0$, and cutoffs
$c_i > c_{\mathrm{crit}}(k_i, D_i)$. -/
theorem multiChannelStateNorm_exp_decay_of_unperturbed {ι : Type*} [Fintype ι] [Nonempty ι]
    {D k c : ι → ℝ} {ϑ U : ι → ℝ → ℝ}
    (hsol : ∀ i, IsFilteredPredictorSol (D i) (k i) (c i) 0 (ϑ i) (U i))
    (hD : ∀ i, 0 ≤ D i) (hk : ∀ i, 0 < k i)
    (hc : ∀ i, criticalPredictorCutoff (k i) (D i) < c i) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (multiChannelStateNormSq D (fun i ↦ ϑ i t)
        (fun i x ↦ U i (t + x - D i)) (fun i ↦ U i t)) ≤
      Real.sqrt (multiChannelLyapunovUpper k D / multiChannelLyapunovLower k D) *
        Real.exp (-(multiChannelDecayRate k D c / 2) * t) *
        Real.sqrt (multiChannelStateNormSq D (fun i ↦ ϑ i 0)
          (fun i x ↦ U i (x - D i)) (fun i ↦ U i 0)) := by
  have hU : ∀ i, ContinuousOn (U i) (Ici (-D i)) := fun i ↦ (hsol i).continuousOn_U
  have hdec := sqrt_state_norm_decay_of_lyap_equiv
    (multiChannelLyapunovLower_pos hk D) (multiChannelLyapunovUpper_pos k D)
    (multiChannelLyapunovLower_mul_le_multiChannelPredictorLyapunov (ϑ := ϑ) hD hk hU ht)
    (multiChannelPredictorLyapunov_exp_decay_of_unperturbed hsol hD hk hc ht)
    (multiChannelPredictorLyapunov_le_multiChannelLyapunovUpper_mul (ϑ := ϑ) hD hk hU le_rfl)
  simpa only [zero_add] using hdec

end MultiChannel

section Witnesses

/-- **Positive witness at $D = 0, k = 1, c = 4 > c_{\mathrm{crit}}(1, 0) = 5/2$**:
$(\vartheta(t), U(t)) = (e^{-2t}, -2 e^{-2t})$ is a nontrivial unperturbed filtered predictor
solution. -/
theorem isFilteredPredictorSol_witness_D0 :
    criticalPredictorCutoff 1 0 = 5 / 2 ∧ criticalPredictorCutoff 1 0 < 4 ∧
      IsFilteredPredictorSol 0 1 4 0
        (fun t ↦ Real.exp (-2 * t)) (fun t ↦ -2 * Real.exp (-2 * t)) := by
  have hcut : criticalPredictorCutoff 1 0 = 5 / 2 := by
    rw [criticalPredictorCutoff_eq (by norm_num) le_rfl]; norm_num
  refine ⟨hcut, by linarith,
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * t)).continuousOn,
    (by fun_prop : Continuous fun t : ℝ ↦ -2 * Real.exp (-2 * t)).continuousOn,
    fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
      (((hasDerivAt_id' t).const_mul (-2)).exp).congr_deriv (by ring)
    simpa only [sub_zero] using hd.hasDerivWithinAt
  · have hd : HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (-2 * s)) (-2 * (-2 * Real.exp (-2 * t))) t :=
      ((((hasDerivAt_id' t).const_mul (-2)).exp).const_mul (-2)).congr_deriv (by ring)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    simp only [sub_zero, intervalIntegral.integral_same, Pi.zero_apply, add_zero]; ring

/-- **Positive non-zero exponential decay witness at $D = 0, k = 1, c = 4$**:
the initial norm equals $\sqrt{5} > 0$, the Lyapunov decay rate is $\mu = 1 / 2$, and the
state norm satisfies the explicit decay bound for all $t \ge 0$. -/
theorem predictorStateNorm_decay_witness_D0 :
    let ϑ : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
    let U : ℝ → ℝ := fun t ↦ -2 * Real.exp (-2 * t)
    predictorStateNormSq 0 (ϑ 0) (fun x ↦ U (x - 0)) (U 0) = 5 ∧
      predictorDecayRate 1 0 4 = 1 / 2 ∧
      ∀ t ≥ 0,
        Real.sqrt (predictorStateNormSq 0 (ϑ t) (fun x ↦ U (t + x - 0)) (U t)) ≤
          Real.sqrt (predictorLyapunovUpper 1 0 / predictorLyapunovLower 1 0) *
            Real.exp (-(1 / 4) * t) * Real.sqrt 5 := by
  intro ϑ U
  obtain ⟨hcut, hcut_lt, hsol⟩ := isFilteredPredictorSol_witness_D0
  have hS0 : predictorStateNormSq 0 (ϑ 0) (fun x ↦ U (x - 0)) (U 0) = 5 := by
    simp only [predictorStateNormSq_def, ϑ, U, mul_zero, Real.exp_zero,
      intervalIntegral.integral_same, add_zero]; norm_num
  have hμ : predictorDecayRate 1 0 4 = 1 / 2 := by rw [predictorDecayRate, hcut]; norm_num
  refine ⟨hS0, hμ, fun t ht ↦ ?_⟩
  have hdec := predictorStateNorm_exp_decay_of_unperturbed hsol le_rfl (by norm_num) hcut_lt ht
  rw [hS0, hμ] at hdec; simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using hdec

/-- **Concrete $D = 1$ norm-equivalence and inversion witness**: for $k = 1, \vartheta = 1$
and constant history $u \equiv 1$ on $[0, 1]$, $(\mathcal{B}_{1,1} u)(x) = 2 + x$,
$\|(\vartheta, u, u(1))\|_{\mathrm{pred}}^2 = 3$,
$\|(\vartheta, w, w(1))\|_{\mathrm{pred}}^2 = 49 / 3$, and the two-sided norm-equivalence
bounds hold with $0 < C_{\mathrm{lower}}(1, 1)$ and $C_{\mathrm{upper}}(1, 1) = 15$. -/
theorem backstepping_norm_equivalence_witness_D1 :
    let u : ℝ → ℝ := fun _ ↦ 1
    let w : ℝ → ℝ := backsteppingTransform 1 1 u
    (∀ x ∈ Icc (0 : ℝ) 1, w x = 2 + x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, backsteppingInverse 1 1 w x = 1) ∧
      predictorStateNormSq 1 1 u (u 1) = 3 ∧
      predictorStateNormSq 1 1 w (w 1) = 49 / 3 ∧
      0 < backsteppingNormLower 1 1 ∧
      backsteppingNormUpper 1 1 = 15 ∧
      backsteppingNormLower 1 1 * 3 ≤ 49 / 3 ∧ 49 / 3 ≤ backsteppingNormUpper 1 1 * 3 := by
  intro u w
  have hw_eq : ∀ x ∈ Icc (0 : ℝ) 1, w x = 2 + x := fun x _ ↦ by
    simp only [w, backsteppingTransform_apply, u, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one, one_mul]; ring
  have hinv : ∀ x ∈ Icc (0 : ℝ) 1, backsteppingInverse 1 1 w x = 1 := fun x hx ↦
    backsteppingInverse_backsteppingTransform 1 1 zero_le_one (u := u) continuousOn_const hx
  have hSu : predictorStateNormSq 1 1 u (u 1) = 3 := by
    simp only [predictorStateNormSq_def, u, one_pow, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]; norm_num
  have hSw : predictorStateNormSq 1 1 w (w 1) = 49 / 3 := by
    have hcongr : ∫ x in (0 : ℝ)..1, w x ^ 2 = ∫ x in (0 : ℝ)..1, (2 + x) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; rw [hw_eq x hx]
    let F : ℝ → ℝ := fun x ↦ (2 + x) ^ 3 / 3
    have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F ((2 + x) ^ 2) x := fun x _ ↦
      ((((hasDerivAt_id' x).const_add 2).pow 3).div_const 3).congr_deriv (by simp)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (by fun_prop) hF_deriv (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hint : ∫ x in (0 : ℝ)..1, w x ^ 2 = 19 / 3 := by
      rw [hcongr, hftc]; dsimp only [F]; norm_num
    rw [predictorStateNormSq_def, hw_eq 1 ⟨zero_le_one, le_rfl⟩, hint]; norm_num
  have hup : backsteppingNormUpper 1 1 = 15 := by rw [backsteppingNormUpper_def]; norm_num
  have hlow_le := backsteppingNormLower_mul_le_predictorStateNormSq_backsteppingTransform
    (D := 1) 1 1 zero_le_one (u := u) continuousOn_const
  have hup_le := predictorStateNormSq_backsteppingTransform_le
    (D := 1) 1 1 zero_le_one (u := u) continuousOn_const
  rw [hSu, hSw] at hlow_le hup_le
  exact ⟨hw_eq, hinv, hSu, hSw, backsteppingNormLower_pos 1 1, hup, hlow_le, hup_le⟩

/-- **Negative witness at zero filter cutoff ($c = 0$)**: for any $D \ge 0$ and $k \in \mathbb{R}$,
$(\vartheta(t), U(t)) = (t, 1)$ solves the unperturbed $c = 0$ system while its predictor state
norm grows unboundedly and fails every exponential decay bound. -/
theorem not_decay_filteredPredictorSol_cutoff_zero {D : ℝ} (hD : 0 ≤ D) (k : ℝ) :
    IsFilteredPredictorSol D k 0 0 id (fun _ ↦ 1) ∧
      ∀ C μ : ℝ, 0 ≤ μ →
        ∃ t ≥ 0, C * Real.exp (-μ * t) <
          Real.sqrt (predictorStateNormSq D (id t) (fun _ ↦ 1) 1) := by
  refine ⟨⟨continuousOn_id, continuousOn_const, fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt,
    fun t _ ↦ ?_⟩, fun C μ hμ ↦ ?_⟩
  · simpa only [zero_mul, neg_zero, zero_sub] using (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  · set t : ℝ := max 0 (max C 0 + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have htC : max C 0 < t := by linarith [le_max_right (0 : ℝ) (max C 0 + 1)]
    have hexp : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hC_bound : C * Real.exp (-μ * t) ≤ max C 0 := by
      rcases le_total C 0 with hC | hC
      · exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le).trans (le_max_right C 0)
      · exact (mul_le_of_le_one_right hC hexp).trans (le_max_left C 0)
    have hint_nn : 0 ≤ ∫ _ in (0 : ℝ)..D, (1 : ℝ) ^ 2 :=
      intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _
    have hsq_le : t ^ 2 ≤ predictorStateNormSq D (id t) (fun _ ↦ 1) 1 := by
      rw [predictorStateNormSq_def, id_eq]; linarith [sq_nonneg (1 : ℝ)]
    have ht_le_sqrt := (Real.sqrt_sq ht0).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
    exact ⟨t, ht0, by linarith⟩

/-- **Negative witness for negative gain ($k < 0$)**: at $D = 0$, for every $k < 0$ and every
filter cutoff $c > 0$, there exists an explicit exponentially growing unperturbed solution
$(e^{r t}, r e^{r t})$ ($r > 0$) that violates every exponential decay bound. -/
theorem not_decay_filteredPredictorSol_neg_gain {k c : ℝ} (hk : k < 0) (hc : 0 < c) :
    ∃ r > 0, IsFilteredPredictorSol 0 k c 0
        (fun t ↦ Real.exp (r * t)) (fun t ↦ r * Real.exp (r * t)) ∧
      ∀ C μ : ℝ, 0 ≤ μ →
        ∃ t ≥ 0, C * Real.exp (-μ * t) <
          Real.sqrt (predictorStateNormSq 0 (Real.exp (r * t))
            (fun x ↦ r * Real.exp (r * (t + x - 0))) (r * Real.exp (r * t))) := by
  let s : ℝ := Real.sqrt (c ^ 2 - 4 * c * k)
  let r : ℝ := (-c + s) / 2
  have hdisc : 0 < c ^ 2 - 4 * c * k := by nlinarith
  have hc_lt_s : c < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hsq : s ^ 2 = c ^ 2 - 4 * c * k := Real.sq_sqrt hdisc.le
  have hchar : r ^ 2 + c * r + c * k = 0 := by dsimp only [r]; linear_combination (1 / 4) * hsq
  refine ⟨r, hr_pos, ⟨(by fun_prop : Continuous fun t : ℝ ↦ Real.exp (r * t)).continuousOn,
    (by fun_prop : Continuous fun t : ℝ ↦ r * Real.exp (r * t)).continuousOn,
    fun t _ ↦ ?_, fun t _ ↦ ?_⟩, fun C μ hμ ↦ ?_⟩
  · have hd : HasDerivAt (fun z : ℝ ↦ Real.exp (r * z)) (r * Real.exp (r * t)) t :=
      (((hasDerivAt_id' t).const_mul r).exp).congr_deriv (by ring)
    simpa only [sub_zero] using hd.hasDerivWithinAt
  · have hd : HasDerivAt (fun z : ℝ ↦ r * Real.exp (r * z)) (r * (r * Real.exp (r * t))) t :=
      ((((hasDerivAt_id' t).const_mul r).exp).const_mul r).congr_deriv (by ring)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    simp only [sub_zero, intervalIntegral.integral_same, Pi.zero_apply, add_zero]
    linear_combination Real.exp (r * t) * hchar
  · set t : ℝ := max 0 (max C 0 / r + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hexp_le1 : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hC_bound : C * Real.exp (-μ * t) ≤ max C 0 := by
      rcases le_total C 0 with hC | hC
      · exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le).trans (le_max_right C 0)
      · exact (mul_le_of_le_one_right hC hexp_le1).trans (le_max_left C 0)
    have hgrowth : max C 0 < Real.exp (r * t) := by
      have h1 : max C 0 / r + 1 ≤ t := le_max_right _ _
      have h2 : max C 0 + r ≤ r * t := by nlinarith [mul_div_cancel₀ (max C 0) hr_pos.ne']
      linarith [Real.add_one_le_exp (r * t)]
    have hsq_le : Real.exp (r * t) ^ 2 ≤ predictorStateNormSq 0 (Real.exp (r * t))
        (fun x ↦ r * Real.exp (r * (t + x - 0))) (r * Real.exp (r * t)) := by
      simp only [predictorStateNormSq_def, intervalIntegral.integral_same, add_zero]
      linarith [sq_nonneg (r * Real.exp (r * t))]
    have hexp_le_sqrt := (Real.sqrt_sq (Real.exp_pos _).le).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
    exact ⟨t, ht0, by linarith⟩

end Witnesses

end ODE
