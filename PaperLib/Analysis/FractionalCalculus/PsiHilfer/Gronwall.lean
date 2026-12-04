module

public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace
public import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Generalized $\Psi$-Fractional Gronwall Inequality

Establishes the Sousa–Oliveira generalized weakly singular $\Psi$-fractional Gronwall inequality
on $[a, b]$ for any smooth strictly increasing profile $\Psi$ satisfying
`PaperLib.MeasureTheory.IsPsiScale`. By transporting the inequality via the shifted inverse
$r \mapsto \Psi^{-1}(\Psi(a) + r)$ to the classical Ye–Gao–Ding fractional Gronwall inequality
(`MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable`) on $[0, \Psi(b) - \Psi(a)]$, we
obtain both the general singular-mode integrability version and the automatic specialization to
$\Psi$-weighted continuous forcing functions $v \in C_{\gamma; \Psi}([a, b]; \mathbb{R})$
($\gamma < 1$), together with the explicit Mittag–Leffler power-forcing evaluation.

## Main declarations

- `PaperLib.MeasureTheory.psiFractionalGronwallTerm`,
  `PaperLib.MeasureTheory.psiFractionalGronwallSeries`:
  the $\Psi$-fractional Gronwall resolvent kernel
  $\sum_{k=1}^\infty \frac{(w \Gamma(\mu))^k}{\Gamma(k\mu)}
  \Psi'(\tau) (\Psi(t) - \Psi(\tau))^{k\mu - 1}$.
- `PaperLib.MeasureTheory.psi_fractional_gronwall_Icc`: Sousa–Oliveira generalized $\Psi$-fractional
  Gronwall inequality on $[a, b]$.
- `PaperLib.MeasureTheory.psi_fractional_gronwall_of_memPsiWeightedContinuousOn`: specialization
  when the forcing function $v$ belongs to $C_{\gamma; \Psi}([a, b]; \mathbb{R})$ with $\gamma < 1$.
- `PaperLib.MeasureTheory.integral_psiFractionalGronwallSeries_mul_rpow`: exact Mittag–Leffler
  evaluation for power forcing $(\Psi(\tau) - \Psi(a))^{\delta - 1}$.
-/

public section

open Filter _root_.MeasureTheory Set
open scoped Topology Interval

namespace PaperLib.MeasureTheory

section PsiGronwallDefs

/-- $k$-th term (0-indexed, corresponding to order $(k + 1)\mu$) of the $\Psi$-fractional
Gronwall resolvent series:
$\frac{(w\,\Gamma(\mu))^{k + 1}}{\Gamma((k + 1)\mu)} \Psi'(\tau)\,
(\Psi(t) - \Psi(\tau))^{(k + 1)\mu - 1}$. -/
noncomputable def psiFractionalGronwallTerm (Ψ : ℝ → ℝ) (μ w : ℝ) (k : ℕ) (t τ : ℝ) : ℝ :=
  deriv Ψ τ * fractionalGronwallTerm μ w k (Ψ t) (Ψ τ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.psiFractionalGronwallTerm`. -/
lemma psiFractionalGronwallTerm_def (Ψ : ℝ → ℝ) (μ w : ℝ) (k : ℕ) (t τ : ℝ) :
    psiFractionalGronwallTerm Ψ μ w k t τ =
      deriv Ψ τ * fractionalGronwallTerm μ w k (Ψ t) (Ψ τ) := by rfl

/-- The $\Psi$-fractional Gronwall resolvent kernel series
$\sum_{k=0}^\infty \frac{(w\,\Gamma(\mu))^{k + 1}}{\Gamma((k + 1)\mu)}
\Psi'(\tau)\,(\Psi(t) - \Psi(\tau))^{(k + 1)\mu - 1}$. -/
noncomputable def psiFractionalGronwallSeries (Ψ : ℝ → ℝ) (μ w t τ : ℝ) : ℝ :=
  deriv Ψ τ * fractionalGronwallSeries μ w (Ψ t) (Ψ τ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.psiFractionalGronwallSeries`. -/
lemma psiFractionalGronwallSeries_def (Ψ : ℝ → ℝ) (μ w t τ : ℝ) :
    psiFractionalGronwallSeries Ψ μ w t τ =
      deriv Ψ τ * fractionalGronwallSeries μ w (Ψ t) (Ψ τ) := by rfl

/-- Series expansion of `psiFractionalGronwallSeries` in terms of `psiFractionalGronwallTerm`. -/
theorem psiFractionalGronwallSeries_eq_tsum (Ψ : ℝ → ℝ) (μ w t τ : ℝ) :
    psiFractionalGronwallSeries Ψ μ w t τ =
      ∑' k : ℕ, psiFractionalGronwallTerm Ψ μ w k t τ := by
  rw [psiFractionalGronwallSeries_def, fractionalGronwallSeries_def, ← tsum_mul_left]
  rfl

/-- Explicit `tsum` formula matching the literature notation
$\sum_{k=1}^\infty \frac{(w\,\Gamma(\mu))^k}{\Gamma(k\mu)}
\Psi'(\tau)\,(\Psi(t) - \Psi(\tau))^{k\mu - 1}$. -/
theorem psiFractionalGronwallSeries_eq_tsum_explicit (Ψ : ℝ → ℝ) (μ w t τ : ℝ) :
    psiFractionalGronwallSeries Ψ μ w t τ =
      ∑' k : ℕ,
        (w * Real.Gamma μ) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * μ) *
          (deriv Ψ τ * (Ψ t - Ψ τ) ^ (((k + 1 : ℕ) : ℝ) * μ - 1)) := by
  rw [psiFractionalGronwallSeries_eq_tsum]
  congr 1; ext k
  rw [psiFractionalGronwallTerm_def, fractionalGronwallTerm_def]
  ring

end PsiGronwallDefs

section PsiGronwallTheorems

private lemma intervalIntegrable_comp_shifted_invFun
    {Ψ : ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}
    (hΨ : IsPsiScale Ψ a b) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ f (IsPsiScale.invFun Ψ a b (Ψ a + s)))
      volume 0 (Ψ b - Ψ a) := by
  have hB : 0 ≤ Ψ b - Ψ a := sub_nonneg.mpr hΨ.map_lt.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hB]
  obtain ⟨m, M, hm_pos, hbounds⟩ := hΨ.exists_deriv_bounds
  have hsub : IntegrableOn (fun u ↦ (deriv Ψ (IsPsiScale.invFun Ψ a b u))⁻¹ *
      f (IsPsiScale.invFun Ψ a b u)) (Ioo (Ψ a) (Ψ b)) := by
    have himg : Ψ '' Ioo a b = Ioo (Ψ a) (Ψ b) := hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ (hΨ.hasDerivWithinAt t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self)
      (hΨ.injOn.mono Ioo_subset_Icc_self)]
    have hf_oo : IntegrableOn f (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hΨ.lt.le).mp hf
    refine hf_oo.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have ht_cc := Ioo_subset_Icc_self ht
    have hpos := hΨ.deriv_pos t ht_cc
    rw [smul_eq_mul, abs_of_pos hpos, hΨ.invFun_apply ht_cc, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul]
  have hcomp_u : IntegrableOn (fun u ↦ f (IsPsiScale.invFun Ψ a b u)) (Ioo (Ψ a) (Ψ b)) := by
    refine (hsub.norm.const_mul M).mono' ?_ ?_
    · have hmeas_sub := hsub.aestronglyMeasurable
      have hcont_d : ContinuousOn (fun u ↦ deriv Ψ (IsPsiScale.invFun Ψ a b u))
          (Ioo (Ψ a) (Ψ b)) :=
        hΨ.continuousOn_deriv.comp
          (hΨ.continuousOn_invFun.mono Ioo_subset_Icc_self)
          fun u hu ↦ hΨ.invFun_mem_Icc (Ioo_subset_Icc_self hu)
      have hprod := (hcont_d.aestronglyMeasurable measurableSet_Ioo).mul hmeas_sub
      refine hprod.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hpos := hΨ.deriv_pos _ (hΨ.invFun_mem_Icc (Ioo_subset_Icc_self hu))
      dsimp only [Pi.mul_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have ht_cc := hΨ.invFun_mem_Icc (Ioo_subset_Icc_self hu)
      have hbd := hbounds _ ht_cc
      have hpos : 0 < deriv Ψ (IsPsiScale.invFun Ψ a b u) := hm_pos.trans_le hbd.1
      rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, abs_of_pos hpos, ← mul_assoc]
      calc |f (IsPsiScale.invFun Ψ a b u)|
          = 1 * |f (IsPsiScale.invFun Ψ a b u)| := (one_mul _).symm
        _ ≤ (M * (deriv Ψ (IsPsiScale.invFun Ψ a b u))⁻¹) *
              |f (IsPsiScale.invFun Ψ a b u)| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [← div_eq_mul_inv, one_le_div hpos]
            exact hbd.2
  have hshift := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hΨ.map_lt.le).mpr hcomp_u)
    |>.comp_add_left (Ψ a)
  rw [sub_self, intervalIntegrable_iff_integrableOn_Ioo_of_le hB] at hshift
  exact hshift

private lemma intervalIntegral_psi_eq_shifted
    {Ψ : ℝ → ℝ} {a b t : ℝ} (hΨ : IsPsiScale Ψ a b) (ht : t ∈ Icc a b) (g : ℝ → ℝ) :
    ∫ τ in a..t, deriv Ψ τ * g (Ψ τ) = ∫ s in (0 : ℝ)..(Ψ t - Ψ a), g (Ψ a + s) := by
  have hΨt : Ψ a ≤ Ψ t := hΨ.strictMonoOn.monotoneOn ⟨le_rfl, hΨ.lt.le⟩ ht ht.1
  have hshift := intervalIntegral.integral_comp_add_left g (Ψ a) (a := (0 : ℝ)) (b := Ψ t - Ψ a)
  simp only [add_zero, add_sub_cancel] at hshift
  rw [hshift, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hΨt,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← hΨ.image_Ioo ht]
  have hsub : Ioo a t ⊆ Icc a b := fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun τ hτ ↦ (hΨ.hasDerivWithinAt τ (hsub hτ)).mono hsub) (hΨ.injOn.mono hsub)]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [smul_eq_mul, abs_of_pos (hΨ.deriv_pos τ (hsub hτ))]

private lemma intervalIntegrable_psi_iff_shifted
    {Ψ : ℝ → ℝ} {a b t : ℝ} (hΨ : IsPsiScale Ψ a b) (ht : t ∈ Icc a b) (g : ℝ → ℝ) :
    IntervalIntegrable (fun τ ↦ deriv Ψ τ * g (Ψ τ)) volume a t ↔
      IntervalIntegrable (fun s ↦ g (Ψ a + s)) volume 0 (Ψ t - Ψ a) := by
  have hΨt : Ψ a ≤ Ψ t := hΨ.strictMonoOn.monotoneOn ⟨le_rfl, hΨ.lt.le⟩ ht ht.1
  have hsub : Ioo a t ⊆ Icc a b := fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
  have hshift : IntervalIntegrable (fun s ↦ g (Ψ a + s)) volume 0 (Ψ t - Ψ a) ↔
      IntervalIntegrable g volume (Ψ a) (Ψ t) := by
    constructor
    · intro h
      have h' := h.comp_sub_right (Ψ a)
      simpa [sub_self, sub_add_cancel] using h'
    · intro h
      simpa [sub_self] using h.comp_add_left (Ψ a)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1, hshift,
    intervalIntegrable_iff_integrableOn_Ioo_of_le hΨt, ← hΨ.image_Ioo ht,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun τ hτ ↦ (hΨ.hasDerivWithinAt τ (hsub hτ)).mono hsub) (hΨ.injOn.mono hsub)]
  refine integrableOn_congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
  rw [smul_eq_mul, abs_of_pos (hΨ.deriv_pos τ (hsub hτ))]

/-- **Sousa–Oliveira generalized $\Psi$-fractional Gronwall inequality**:
for $\mu > 0$, $u, v$ nonnegative on $(a, b]$ and interval-integrable on $[a, b]$,
$g$ nonnegative and nondecreasing on $[a, b]$, if
$u(r) \le v(r) + g(r) \int_a^r \Psi'(\tau)(\Psi(r) - \Psi(\tau))^{\mu - 1} u(\tau)\,\mathrm{d}\tau$
for all $r \in (a, b]$ (and $u(a) \le v(a)$), then at every $t \in [a, b]$ satisfying
finite-singular-mode integrability of $v$,
$u(t) \le v(t) + \int_a^t \mathrm{psiFractionalGronwallSeries}\,\Psi\,\mu\,(g\,t)\,t\,\tau \cdot
v(\tau)\,\mathrm{d}\tau$. -/
theorem psi_fractional_gronwall_Icc {Ψ : ℝ → ℝ} {μ a b : ℝ} {u v g : ℝ → ℝ}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ)
    (hv_nn : ∀ τ ∈ Ioc a b, 0 ≤ v τ)
    (hu_nn : ∀ τ ∈ Ioc a b, 0 ≤ u τ)
    (hv_int : IntervalIntegrable v volume a b)
    (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ τ ∈ Icc a b, 0 ≤ g τ)
    (hg_mono : MonotoneOn g (Icc a b))
    (h0 : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ τ in a..r, deriv Ψ τ * (Ψ r - Ψ τ) ^ (μ - 1) * u τ)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hv_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 →
      IntervalIntegrable
        (fun τ ↦ deriv Ψ τ * (Ψ t - Ψ τ) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v τ) volume a t) :
    u t ≤ v t + ∫ τ in a..t, psiFractionalGronwallSeries Ψ μ (g t) t τ * v τ := by
  let B : ℝ := Ψ b - Ψ a
  let Φ : ℝ → ℝ := fun s ↦ IsPsiScale.invFun Ψ a b (Ψ a + s)
  have hΦ_mem_cc : ∀ s ∈ Icc 0 B, Φ s ∈ Icc a b := fun s hs ↦
    hΨ.invFun_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hΦ_mem_oc : ∀ s ∈ Ioc 0 B, Φ s ∈ Ioc a b := fun s hs ↦
    hΨ.invFun_mem_Ioc ⟨hΨ.lt.le, le_rfl⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hΨ_Φ : ∀ s ∈ Icc 0 B, Ψ (Φ s) = Ψ a + s := fun s hs ↦
    hΨ.apply_invFun ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hΦ_mono : MonotoneOn Φ (Icc 0 B) := fun s₁ hs₁ s₂ hs₂ h12 ↦
    hΨ.strictMonoOn_invFun.monotoneOn
      ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩ (by linarith)
  have htu : Ψ t - Ψ a ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hΨ.strictMonoOn.monotoneOn ⟨le_rfl, hΨ.lt.le⟩ ht ht.1),
     sub_le_sub_right (hΨ.strictMonoOn.monotoneOn ht ⟨hΨ.lt.le, le_rfl⟩ ht.2) (Ψ a)⟩
  have hΦ_t : Φ (Ψ t - Ψ a) = t := by
    dsimp only [Φ]; rw [add_sub_cancel, hΨ.invFun_apply ht]
  have hstep' : ∀ s ∈ Ioc 0 B,
      u (Φ s) ≤ v (Φ s) + g (Φ s) * ∫ r in (0 : ℝ)..s, (s - r) ^ (μ - 1) * u (Φ r) := by
    intro s hs
    have hΦs_oc := hΦ_mem_oc s hs
    have hΦs_cc := Ioc_subset_Icc_self hΦs_oc
    have hsp := hstep (Φ s) hΦs_oc
    have hΨΦs : Ψ (Φ s) = Ψ a + s := hΨ_Φ s (Ioc_subset_Icc_self hs)
    have hint_eq : ∫ τ in a..Φ s, deriv Ψ τ * (Ψ (Φ s) - Ψ τ) ^ (μ - 1) * u τ =
        ∫ r in (0 : ℝ)..s, (s - r) ^ (μ - 1) * u (Φ r) := by
      have hrew := intervalIntegral_psi_eq_shifted hΨ hΦs_cc
        (fun w ↦ (Ψ (Φ s) - w) ^ (μ - 1) * u (IsPsiScale.invFun Ψ a b w))
      have hcongr_l : ∫ τ in a..Φ s, deriv Ψ τ * (Ψ (Φ s) - Ψ τ) ^ (μ - 1) * u τ =
          ∫ τ in a..Φ s, deriv Ψ τ * ((Ψ (Φ s) - Ψ τ) ^ (μ - 1) *
            u (IsPsiScale.invFun Ψ a b (Ψ τ))) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hΦs_cc.1] at hτ
        rw [hΨ.invFun_apply ⟨hτ.1, hτ.2.trans hΦs_cc.2⟩, mul_assoc]
      rw [hcongr_l, hrew, hΨΦs, add_sub_cancel_left]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [show Ψ a + s - (Ψ a + r) = s - r by ring]
    rwa [hint_eq] at hsp
  have hv_sing' : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 →
      IntervalIntegrable
        (fun s ↦ ((Ψ t - Ψ a) - s) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v (Φ s))
        volume 0 (Ψ t - Ψ a) := by
    intro k hk
    have h1 := hv_sing k hk
    have h2 : IntervalIntegrable
        (fun τ ↦ deriv Ψ τ * ((Ψ t - Ψ τ) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) *
          v (IsPsiScale.invFun Ψ a b (Ψ τ)))) volume a t := by
      refine h1.congr fun τ hτ ↦ ?_
      rw [uIoc_of_le ht.1] at hτ
      rw [hΨ.invFun_apply ⟨hτ.1.le, hτ.2.trans ht.2⟩, mul_assoc]
    have h3 := (intervalIntegrable_psi_iff_shifted hΨ ht
      (fun w ↦ (Ψ t - w) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) *
        v (IsPsiScale.invFun Ψ a b w))).mp h2
    refine h3.congr fun s _ ↦ ?_
    rw [show Ψ t - (Ψ a + s) = (Ψ t - Ψ a) - s by ring]
  have hgron := fractional_gronwall_Icc_of_intervalIntegrable hμ
    (fun s hs ↦ hv_nn (Φ s) (hΦ_mem_oc s hs))
    (fun s hs ↦ hu_nn (Φ s) (hΦ_mem_oc s hs))
    (intervalIntegrable_comp_shifted_invFun hΨ hv_int)
    (intervalIntegrable_comp_shifted_invFun hΨ hu_int)
    (fun s hs ↦ hg_nn (Φ s) (hΦ_mem_cc s hs))
    (fun s₁ hs₁ s₂ hs₂ h12 ↦ hg_mono (hΦ_mem_cc s₁ hs₁) (hΦ_mem_cc s₂ hs₂) (hΦ_mono hs₁ hs₂ h12))
    (by simpa [Φ, hΨ.invFun_left] using h0)
    hstep' htu hv_sing'
  rw [hΦ_t] at hgron
  have hfinal_int :
      ∫ s in (0 : ℝ)..(Ψ t - Ψ a), fractionalGronwallSeries μ (g t) (Ψ t - Ψ a) s * v (Φ s) =
        ∫ τ in a..t, psiFractionalGronwallSeries Ψ μ (g t) t τ * v τ := by
    have hrew := intervalIntegral_psi_eq_shifted hΨ ht
      (fun w ↦ fractionalGronwallSeries μ (g t) (Ψ t) w * v (IsPsiScale.invFun Ψ a b w))
    have hcongr_l : ∫ τ in a..t, psiFractionalGronwallSeries Ψ μ (g t) t τ * v τ =
        ∫ τ in a..t, deriv Ψ τ * (fractionalGronwallSeries μ (g t) (Ψ t) (Ψ τ) *
          v (IsPsiScale.invFun Ψ a b (Ψ τ))) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1] at hτ
      rw [psiFractionalGronwallSeries_def, hΨ.invFun_apply ⟨hτ.1, hτ.2.trans ht.2⟩, mul_assoc]
    rw [hcongr_l, hrew]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1
    rw [fractionalGronwallSeries_def, fractionalGronwallSeries_def]
    congr 1; ext k
    rw [fractionalGronwallTerm_def, fractionalGronwallTerm_def,
      show (Ψ t - Ψ a) - s = Ψ t - (Ψ a + s) by ring]
  rwa [hfinal_int] at hgron

/-- Automatic specialization of `psi_fractional_gronwall_Icc` when
$v \in C_{\gamma; \Psi}([a, b]; \mathbb{R})$ with $\gamma < 1$: the singular-mode integrability
condition holds automatically at every $t \in [a, b]$. -/
theorem psi_fractional_gronwall_of_memPsiWeightedContinuousOn
    {Ψ : ℝ → ℝ} {μ γ a b : ℝ} {u v g : ℝ → ℝ}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hγ : γ < 1)
    (hv_mem : MemPsiWeightedContinuousOn Ψ γ a b v)
    (hv_nn : ∀ τ ∈ Ioc a b, 0 ≤ v τ)
    (hu_nn : ∀ τ ∈ Ioc a b, 0 ≤ u τ)
    (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ τ ∈ Icc a b, 0 ≤ g τ)
    (hg_mono : MonotoneOn g (Icc a b))
    (h0 : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ τ in a..r, deriv Ψ τ * (Ψ r - Ψ τ) ^ (μ - 1) * u τ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    u t ≤ v t + ∫ τ in a..t, psiFractionalGronwallSeries Ψ μ (g t) t τ * v τ := by
  have hv_int : IntervalIntegrable v volume a b := by
    have hcomp := (memPsiWeightedContinuousOn_iff_comp_invFun hΨ).mp hv_mem
    have h1 := hcomp.intervalIntegrable hγ ⟨hΨ.map_lt.le, le_rfl⟩
    obtain ⟨m, M, hm_pos, hbounds⟩ := hΨ.exists_deriv_bounds
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hΨ.lt.le]
    have h1_oo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hΨ.map_lt.le).mp h1
    rw [← hΨ.image_Ioo ⟨hΨ.lt.le, le_rfl⟩,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun τ hτ ↦ (hΨ.hasDerivWithinAt τ (Ioo_subset_Icc_self hτ)).mono Ioo_subset_Icc_self)
        (hΨ.injOn.mono Ioo_subset_Icc_self)] at h1_oo
    refine (h1_oo.norm.const_mul m⁻¹).mono' ?_ ?_
    · exact ((hv_mem.continuousOn_Ioc hΨ).mono Ioo_subset_Ioc_self).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hτ_cc := Ioo_subset_Icc_self hτ
      have hbd := hbounds τ hτ_cc
      have hpos := hΨ.deriv_pos τ hτ_cc
      rw [smul_eq_mul, abs_of_pos hpos, Function.comp_apply, hΨ.invFun_apply hτ_cc,
        norm_mul, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs, ← mul_assoc]
      calc |v τ| = 1 * |v τ| := (one_mul _).symm
        _ ≤ (m⁻¹ * deriv Ψ τ) * |v τ| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [inv_mul_eq_div, one_le_div hm_pos]
            exact hbd.1
  refine psi_fractional_gronwall_Icc hΨ hμ hv_nn hu_nn hv_int hu_int hg_nn hg_mono h0 hstep ht ?_
  intro k _
  have hkμ : 0 < ((k + 1 : ℕ) : ℝ) * μ := by positivity
  have hrl := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hΨ hkμ hγ hv_mem ht
  rw [psiRiemannLiouvilleIntegrable_iff] at hrl
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  have hG := Real.Gamma_pos_of_pos hkμ
  refine IntegrableOn.congr_fun (hrl.smul (Real.Gamma (((k + 1 : ℕ) : ℝ) * μ)))
    (fun τ _ ↦ ?_) measurableSet_Ioo
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hG.ne']

/-- Exact Mittag–Leffler evaluation of the $\Psi$-fractional Gronwall resolvent against power
forcing $(\Psi(\tau) - \Psi(a))^{\delta - 1}$: for $\mu > 0$, $\delta > 0$, $w \ge 0$, and
$t \in (a, b]$,
$(\Psi(t) - \Psi(a))^{\delta - 1} +
\int_a^t \mathrm{psiFractionalGronwallSeries}\,\Psi\,\mu\,w\,t\,\tau \cdot
(\Psi(\tau) - \Psi(a))^{\delta - 1}\,\mathrm{d}\tau =
\Gamma(\delta)(\Psi(t) - \Psi(a))^{\delta - 1}
E_{\mu, \delta}(w\,\Gamma(\mu)(\Psi(t) - \Psi(a))^\mu)$. -/
theorem integral_psiFractionalGronwallSeries_mul_rpow
    {Ψ : ℝ → ℝ} {μ δ w a b t : ℝ}
    (hΨ : IsPsiScale Ψ a b) (hμ : 0 < μ) (hδ : 0 < δ) (hw : 0 ≤ w) (ht : t ∈ Ioc a b) :
    (Ψ t - Ψ a) ^ (δ - 1) +
      ∫ τ in a..t, psiFractionalGronwallSeries Ψ μ w t τ * (Ψ τ - Ψ a) ^ (δ - 1) =
      Real.Gamma δ * (Ψ t - Ψ a) ^ (δ - 1) *
        Real.mittagLeffler μ δ (w * Real.Gamma μ * (Ψ t - Ψ a) ^ μ) := by
  have hpos : 0 < Ψ t - Ψ a :=
    sub_pos.mpr (hΨ.strictMonoOn ⟨le_rfl, hΨ.lt.le⟩ (Ioc_subset_Icc_self ht) ht.1)
  have hint_eq :
      ∫ τ in a..t, psiFractionalGronwallSeries Ψ μ w t τ * (Ψ τ - Ψ a) ^ (δ - 1) =
        ∫ s in (0 : ℝ)..(Ψ t - Ψ a),
          fractionalGronwallSeries μ w (Ψ t - Ψ a) s * s ^ (δ - 1) := by
    have hrew := intervalIntegral_psi_eq_shifted hΨ (Ioc_subset_Icc_self ht)
      (fun u ↦ fractionalGronwallSeries μ w (Ψ t) u * (u - Ψ a) ^ (δ - 1))
    have hcongr_l :
        ∫ τ in a..t, psiFractionalGronwallSeries Ψ μ w t τ * (Ψ τ - Ψ a) ^ (δ - 1) =
          ∫ τ in a..t, deriv Ψ τ *
            (fractionalGronwallSeries μ w (Ψ t) (Ψ τ) * (Ψ τ - Ψ a) ^ (δ - 1)) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [psiFractionalGronwallSeries_def, mul_assoc]
    rw [hcongr_l, hrew]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [add_sub_cancel_left]
    congr 1
    rw [fractionalGronwallSeries_def, fractionalGronwallSeries_def]
    congr 1; ext k
    rw [fractionalGronwallTerm_def, fractionalGronwallTerm_def,
      show Ψ t - (Ψ a + s) = (Ψ t - Ψ a) - s by ring]
  rw [hint_eq]
  exact integral_fractionalGronwallSeries_mul_rpow hμ hδ hw hpos

end PsiGronwallTheorems

end PaperLib.MeasureTheory
