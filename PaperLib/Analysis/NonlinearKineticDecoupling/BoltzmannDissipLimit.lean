module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannDenomLimit
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannRenormTools

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entropy Dissipation Weak Lower Semicontinuity, Zero-Set Compatibility, and Global $H$-Inequality

For any weak $L^1$ Boltzmann limit `W : WeakBoltzmannLimit B f₀` in dimension $d \ge 1$, combines
strong $L^1$ velocity-average and spatial-density convergence (`BoltzmannAvgLimit`,
`BoltzmannDenomLimit`), tensor-product weak $L^1$ convergence (`BoltzmannTensorWeak`), strong $L^1$
convergence of the reciprocal four-fold damping denominator (`BoltzmannDenomLimit`), and variational
weak lower semicontinuity of entropy dissipation (`BoltzmannEntropyTools`) to establish slab-level
and global entropy dissipation bounds, zero-product compatibility, the sharp global Boltzmann
$H$-inequality, and local integrability of the renormalized collision operators.

## Main declarations

- `MeasureTheory.weakBoltzmannLimit_goodSet_tensor_weakL1`: pre- and post-collisional tensor weak
  $L^1$ convergence on spacetime sets with uniformly bounded spatial density.
- `MeasureTheory.weakBoltzmannLimit_dissip_slab_le` and
  `MeasureTheory.weakBoltzmannLimit_dissip_global`: slab-level and global $(0, \infty)$ a.e.
  zero-product compatibility, a.e. inner dissipation integrability, spacetime integrability of
  `boltzmannEntropyDissipation`, and sharp dissipation bounds.
- `MeasureTheory.weakBoltzmannLimit_dissip_fT` and `MeasureTheory.weakBoltzmannLimit_H_inequality`:
  transfer to the all-times slices `W.fT` and the sharp global Boltzmann $H$-inequality
  $\mathcal{H}(f_T(t)) + \int_0^t D(f_T(s))\,ds \le \mathcal{H}(f_0)$ for all $t \ge 0$.
- `MeasureTheory.weakBoltzmannLimit_gain_loss_local_integrable`: a.e. inner integrability of the
  unregularized gain/loss integrands and local integrability of
  $Q^\pm(f_{\mathrm{st}}, f_{\mathrm{st}}) / (1 + f_{\mathrm{st}})$ on
  $(0, \infty) \times \mathbb{R}^{2d}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Measure-Theoretic, Running-Infimum, and Damped-Slab Helpers -/

section DissipLimitHelpers

private noncomputable def boltzmannDissipIntegrand {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  B (q.1.1 - q.1.2) q.2 *
    (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) -
      g q.1.1 * g q.1.2) *
    Real.log ((g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)) /
      (g q.1.1 * g q.1.2))

private def ZeroProdCompat {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < B (q.1.1 - q.1.2) q.2 →
    (g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
      g q.1.1 * g q.1.2 = 0)

private lemma ae_of_measure_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ ≤ ν) {p : α → Prop} (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂μ, p x :=
  (Measure.absolutelyContinuous_of_le h).ae_le hp

private lemma integral_le_of_measure_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ ≤ ν) {f : α → ℝ} (hf : Integrable f ν) (hnn : ∀ᵐ x ∂ν, 0 ≤ f x) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  have h1 := lintegral_mono' h le_rfl (f := fun x ↦ ENNReal.ofReal (f x))
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.mono_measure h) (ae_of_measure_le h hnn),
    ← ofReal_integral_eq_lintegral_ofReal hf hnn] at h1
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_of_measure_le h hnn)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)] at h2

private lemma integrable_and_le_of_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ f x) (hle : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  have hi : Integrable f μ := ⟨hf, by
    rw [HasFiniteIntegral, lintegral_congr_ae (hnn.mono fun _ hx ↦ Real.eNorm_eq_ofReal hx)]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ofReal_integral_eq_lintegral_ofReal hi hnn).trans_le hle)
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ENNReal.toReal_ofReal hC] at h1

private lemma dampedCollisionDenom_swap (n : ℕ) (a₁ a₂ b₁ b₂ : ℝ) :
    dampedCollisionDenom n a₁ a₂ b₁ b₂ = dampedCollisionDenom n b₁ b₂ a₁ a₂ := by
  simp only [dampedCollisionDenom_apply]; ring

private lemma measurePreserving_slab_prodAssoc {d : ℕ} (T : ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × E) × E ≃ᵐ ℝ × (E × E))
      ((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod volume)
      (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e : (ℝ × E) × E ≃ᵐ ℝ × (E × E) := MeasurableEquiv.prodAssoc
  have h1 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E)
    (volume : Measure E)).restrict_preimage_emb e.measurableEmbedding
    (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)))
  rwa [show e ⁻¹' (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E))) =
      (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E)) ×ˢ (Set.univ : Set E) by
      ext ⟨⟨_, _⟩, _⟩; exact ⟨fun h ↦ ⟨⟨h.1, trivial⟩, trivial⟩, fun h ↦ ⟨h.1.1, trivial⟩⟩,
    ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.volume_eq_prod (α := ℝ) (β := E), ← Measure.volume_eq_prod (α := E) (β := E),
    ← Measure.volume_eq_prod (α := ℝ) (β := E × E)] at h1

private lemma ae_and_lintegral_le_of_exhaustion {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {G : ℕ → Set α} {P : α → Prop} {F : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hG_meas : ∀ m, MeasurableSet (G m)) (hG_mono : Monotone G)
    (hG_cov : ∀ᵐ x ∂μ, x ∈ ⋃ m : ℕ, G m) (hF_meas : Measurable F)
    (hP : ∀ m, ∀ᵐ x ∂(μ.restrict (G m)), P x)
    (hI : ∀ m, (∫⁻ x, F x ∂(μ.restrict (G m))) ≤ c) :
    (∀ᵐ x ∂μ, P x) ∧ (∫⁻ x, F x ∂μ) ≤ c := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hG_cov, ae_all_iff.mpr fun m ↦ (ae_restrict_iff' (hG_meas m)).mp (hP m)]
      with x hx hall_x
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; exact hall_x m hm
  · have hsup_ae : F =ᵐ[μ] fun x ↦ ⨆ m : ℕ, (G m).indicator F x := hG_cov.mono fun x hx ↦ by
      obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hx
      refine le_antisymm ((indicator_of_mem hm₀ F).symm.trans_le
        (le_iSup (fun m ↦ (G m).indicator F x) m₀)) (iSup_le fun m ↦ ?_)
      by_cases hm : x ∈ G m; · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm]; exact bot_le
    have hmono : Monotone (fun m : ℕ ↦ (G m).indicator F) := fun m₁ m₂ h12 x ↦ by
      dsimp only; by_cases h1 : x ∈ G m₁
      · rw [indicator_of_mem h1, indicator_of_mem (hG_mono h12 h1)]
      · rw [indicator_of_notMem h1]; exact bot_le
    rw [lintegral_congr_ae hsup_ae, lintegral_iSup (fun m ↦ hF_meas.indicator (hG_meas m)) hmono]
    exact iSup_le fun m ↦ by rw [lintegral_indicator (hG_meas m)]; exact hI m

private lemma exists_subseq_ae_tendsto_of_L1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hf : Integrable f μ)
    (hL1 : Tendsto (fun n ↦ ∫ x, |u n x - f x| ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ u (φ n) x) atTop (𝓝 (f x)) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_).exists_seq_tendsto_ae
  have heq : ∀ n, eLpNorm (u n - f) 1 μ = ENNReal.ofReal (∫ x, |u n x - f x| ∂μ) := fun n ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hu n).aestronglyMeasurable.sub hf.aestronglyMeasurable),
      ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ |u n x - f x|)
        ((hu n).sub hf).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun x ↦ by rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
  have hcomp : Tendsto (fun n ↦ ENNReal.ofReal (∫ x, |u n x - f x| ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL1
  exact hcomp.congr fun n ↦ (heq n).symm

private lemma tendstoWeakL1_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {u : ℕ → α → ℝ} {f : α → ℝ} (hw : TendstoWeakL1 μ₁ u f) :
    TendstoWeakL1 (μ₁.prod μ₂) (fun n p ↦ u n p.1) (fun p ↦ f p.1) := by
  have hlift : ∀ g : α → ℝ, Integrable g μ₁ → Integrable (fun p : α × β ↦ g p.1) (μ₁.prod μ₂) :=
    fun g hg ↦ by simpa only [mul_one] using hg.mul_prod (integrable_const (1 : ℝ) (μ := μ₂))
  refine ⟨fun n ↦ hlift (u n) (hw.1 n), hlift f hw.2.1, fun h hhm ⟨M, hM⟩ ↦ ?_⟩
  let h0 : α × β → ℝ := hhm.mk h
  let M' : ℝ := max M 0
  have hh0_bdd : ∀ᵐ x ∂μ₁, ∀ᵐ y ∂μ₂, |h0 (x, y)| ≤ M' :=
    Measure.ae_ae_of_ae_prod (p := fun p : α × β ↦ |h0 p| ≤ M')
      (by filter_upwards [hM, hhm.ae_eq_mk] with p hp hpeq
          dsimp only [h0]; rw [← hpeq]; exact hp.trans (le_max_left _ _))
  let hbar : α → ℝ := fun x ↦ ∫ y, h0 (x, y) ∂μ₂
  have hbar_meas : AEStronglyMeasurable hbar μ₁ :=
    (show StronglyMeasurable (Function.uncurry fun x y ↦ h0 (x, y)) from
      hhm.stronglyMeasurable_mk).integral_prod_right.aestronglyMeasurable
  have hbar_bdd : ∀ᵐ x ∂μ₁, |hbar x| ≤ M' * μ₂.real Set.univ :=
    hh0_bdd.mono fun x hx ↦ by
      have hi : Integrable (fun y ↦ h0 (x, y)) μ₂ := (integrable_const M').mono'
        (hhm.stronglyMeasurable_mk.comp_measurable
          ((measurable_const (a := x)).prodMk measurable_id)).aestronglyMeasurable
        (hx.mono fun y hy ↦ by rwa [Real.norm_eq_abs])
      calc |∫ y, h0 (x, y) ∂μ₂| ≤ ∫ y, |h0 (x, y)| ∂μ₂ := abs_integral_le_integral_abs
        _ ≤ ∫ _y, M' ∂μ₂ := integral_mono_ae hi.abs (integrable_const M') hx
        _ = M' * μ₂.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hfub : ∀ g : α → ℝ, Integrable g μ₁ →
      (∫ p, g p.1 * h p ∂(μ₁.prod μ₂)) = ∫ x, g x * hbar x ∂μ₁ := fun g hg ↦ by
    have hprod_int : Integrable (fun p : α × β ↦ g p.1 * h0 p) (μ₁.prod μ₂) :=
      ((hlift g hg).abs.const_mul M').mono'
        ((hlift g hg).aestronglyMeasurable.mul hhm.stronglyMeasurable_mk.aestronglyMeasurable)
        (by filter_upwards [hM, hhm.ae_eq_mk] with p hp hpeq
            dsimp only [h0]; rw [Real.norm_eq_abs, abs_mul, ← hpeq, mul_comm M']
            exact mul_le_mul_of_nonneg_left (hp.trans (le_max_left _ _)) (abs_nonneg _))
    rw [integral_congr_ae (hhm.ae_eq_mk.mono fun p hp ↦ show g p.1 * h p = g p.1 * h0 p by rw [hp]),
      integral_prod _ hprod_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ integral_const_mul (g x) _)
  simp_rw [hfub (u _) (hw.1 _), hfub f hw.2.1]
  exact hw.2.2 hbar hbar_meas ⟨M' * μ₂.real Set.univ, hbar_bdd⟩

/-- Monotone running infimum of a `[0, 1]`-valued sequence, built via `ℝ≥0∞`. -/
private noncomputable def runningInf {α : Type*} (d : ℕ → α → ℝ) (k : ℕ) (x : α) : ℝ :=
  (⨅ j : ℕ, ENNReal.ofReal (d (k + j) x)).toReal

private lemma runningInf_props {α : Type*} [MeasurableSpace α] {d : ℕ → α → ℝ}
    (hd_meas : ∀ j, Measurable (d j)) (hd_nn : ∀ j x, 0 ≤ d j x) (hd_le : ∀ j x, d j x ≤ 1) :
    (∀ k, Measurable (runningInf d k)) ∧
    (∀ k x, 0 ≤ runningInf d k x ∧ runningInf d k x ≤ d k x) ∧
    (∀ k₁ k₂ x, k₁ ≤ k₂ → runningInf d k₁ x ≤ runningInf d k₂ x) ∧
    (∀ x, Tendsto (fun j ↦ d j x) atTop (𝓝 1) →
      Tendsto (fun k ↦ runningInf d k x) atTop (𝓝 1)) := by
  have hfin : ∀ k x, (⨅ j : ℕ, ENNReal.ofReal (d (k + j) x)) ≠ ⊤ := fun k x ↦
    ((iInf_le (fun j : ℕ ↦ ENNReal.ofReal (d (k + j) x)) 0).trans_lt ENNReal.ofReal_lt_top).ne
  have hle_d : ∀ k x, runningInf d k x ≤ d k x := fun k x ↦ by
    have h0 : (⨅ j : ℕ, ENNReal.ofReal (d (k + j) x)) ≤ ENNReal.ofReal (d k x) := by
      simpa only [add_zero] using iInf_le (fun j : ℕ ↦ ENNReal.ofReal (d (k + j) x)) 0
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
    rwa [ENNReal.toReal_ofReal (hd_nn k x)] at h1
  refine ⟨fun k ↦ ENNReal.measurable_toReal.comp
      (Measurable.iInf fun j ↦ ENNReal.continuous_ofReal.measurable.comp (hd_meas (k + j))),
    fun k x ↦ ⟨ENNReal.toReal_nonneg, hle_d k x⟩, fun k₁ k₂ x h12 ↦
      ENNReal.toReal_mono (hfin k₂ x) (le_iInf fun j ↦ by
        have hrew : k₁ + ((k₂ - k₁) + j) = k₂ + j := by omega
        rw [← hrew]; exact iInf_le (fun m ↦ ENNReal.ofReal (d (k₁ + m) x)) ((k₂ - k₁) + j)),
    fun x hlim ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (min ε 1 / 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlo : 1 - min ε 1 / 2 ≤ runningInf d k x := by
    have hle_i : ENNReal.ofReal (1 - min ε 1 / 2) ≤ ⨅ j : ℕ, ENNReal.ofReal (d (k + j) x) :=
      le_iInf fun j ↦ ENNReal.ofReal_le_ofReal (by
        have h1 := hN (k + j) (hk.trans (Nat.le_add_right k j))
        rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1])
    have h2 := ENNReal.toReal_mono (hfin k x) hle_i
    rwa [ENNReal.toReal_ofReal (by linarith [min_le_right ε 1])] at h2
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((hle_d k x).trans (hd_le k x)))]
  linarith [min_le_left ε 1, lt_min hε zero_lt_one]

/-- Joint measurability of `dampedCollisionDenom`, `dampedEntropyDissipationIntegrand`, and
`boltzmannDissipIntegrand` on `(ℝ × E) × ((E × E) × E)`. -/
private lemma measurable_dissip_joints {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Measurable (Function.uncurry B)) (m : ℕ)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      g q.1 q.2.1 q.2.2)) :
    Measurable (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) ↦
      dampedCollisionDenom m
        (g r.1.1 r.1.2 (elasticPostVel r.2.1.1 r.2.1.2 r.2.2))
        (g r.1.1 r.1.2 (elasticPostVelStar r.2.1.1 r.2.1.2 r.2.2))
        (g r.1.1 r.1.2 r.2.1.1) (g r.1.1 r.1.2 r.2.1.2)) ∧
    Measurable (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) ↦
      dampedEntropyDissipationIntegrand B m (g r.1.1 r.1.2) r.2) ∧
    Measurable (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) ↦
      boltzmannDissipIntegrand B (g r.1.1 r.1.2) r.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let T := (ℝ × E) × ((E × E) × E)
  have hmB : Measurable (fun r : T ↦ B (r.2.1.1 - r.2.1.2) r.2.2) :=
    hB.comp (by fun_prop : Continuous fun r : T ↦ (r.2.1.1 - r.2.1.2, r.2.2)).measurable
  have hmBt : Measurable (fun r : T ↦ truncBoltzmannKernel B m (r.2.1.1 - r.2.1.2) r.2.2) :=
    measurable_truncBoltzmannKernel_comp hB m
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).sub
        (measurable_snd.comp (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)
  have hp1 : Continuous (fun r : T ↦ (r.1.1, (r.1.2, elasticPostVel r.2.1.1 r.2.1.2 r.2.2))) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hp2 : Continuous (fun r : T ↦
      (r.1.1, (r.1.2, elasticPostVelStar r.2.1.1 r.2.1.2 r.2.2))) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hm1 := hg.comp hp1.measurable; have hm2 := hg.comp hp2.measurable
  have hm3 := hg.comp (by fun_prop : Continuous fun r : T ↦ (r.1.1, (r.1.2, r.2.1.1))).measurable
  have hm4 := hg.comp (by fun_prop : Continuous fun r : T ↦ (r.1.1, (r.1.2, r.2.1.2))).measurable
  have hden : Measurable (fun r : T ↦ dampedCollisionDenom m
      (g r.1.1 r.1.2 (elasticPostVel r.2.1.1 r.2.1.2 r.2.2))
      (g r.1.1 r.1.2 (elasticPostVelStar r.2.1.1 r.2.1.2 r.2.2))
      (g r.1.1 r.1.2 r.2.1.1) (g r.1.1 r.1.2 r.2.1.2)) := by
    simp only [dampedCollisionDenom_apply]
    exact measurable_const.add (measurable_const.mul
      (((((hm1.add hm2).add hm3).add hm4).add (hm1.mul hm2)).add (hm3.mul hm4)))
  have hprod1 := hm1.mul hm2; have hprod2 := hm3.mul hm4
  have hlog := Real.measurable_log.comp (hprod1.div hprod2)
  refine ⟨hden, ?_, (hmB.mul (hprod1.sub hprod2)).mul hlog⟩
  simp only [dampedEntropyDissipationIntegrand_apply]
  exact ((hmBt.div hden).mul (hprod1.sub hprod2)).mul hlog

/-- Pointwise nonnegativity of `(a - b) * log (a / b)` for nonnegative `a, b`. -/
private lemma sub_mul_log_div_nonneg' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp
  rcases hb.eq_or_lt with rfl | hb_pos; · simp
  rcases le_total a b with hle | hge
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
      (Real.log_nonpos (div_pos ha_pos hb_pos).le ((div_le_one hb_pos).mpr hle))
  · exact mul_nonneg (sub_nonneg.mpr hge) (Real.log_nonneg ((one_le_div hb_pos).mpr hge))

private lemma dampedDissipIntegrand_nonneg {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (m : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ v, 0 < g v)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    0 ≤ dampedEntropyDissipationIntegrand B m g q := by
  rw [dampedEntropyDissipationIntegrand_apply, mul_assoc]
  exact mul_nonneg (div_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)
    (dampedCollisionDenom_pos m (hg _).le (hg _).le (hg _).le (hg _).le).le)
    (sub_mul_log_div_nonneg' (mul_nonneg (hg _).le (hg _).le) (mul_nonneg (hg _).le (hg _).le))

private lemma boltzmannDissipIntegrand_nonneg {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ v, 0 ≤ g v)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    0 ≤ boltzmannDissipIntegrand B g q := by
  dsimp only [boltzmannDissipIntegrand]; rw [mul_assoc]
  exact mul_nonneg (hB.nonneg _ _)
    (sub_mul_log_div_nonneg' (mul_nonneg (hg _) (hg _)) (mul_nonneg (hg _) (hg _)))

/-- Slab integrability and integral identity for `dampedEntropyDissipationIntegrand`. -/
private lemma dampedDissip_slab_integrable_and_eq {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (S : DampedApproxSeq B f₀) (n : ℕ)
    {T : ℝ} (hT : 0 < T) :
    let E := EuclideanSpace ℝ (Fin d)
    let μSlab : Measure ((ℝ × E) × ((E × E) × E)) :=
      (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod
        ((volume.prod volume).prod (sphereSurfaceMeasure d))
    Integrable (fun r : (ℝ × E) × ((E × E) × E) ↦
      dampedEntropyDissipationIntegrand B (S.idx n) (S.f n r.1.1 r.1.2) r.2) μSlab ∧
    (∫ r, dampedEntropyDissipationIntegrand B (S.idx n) (S.f n r.1.1 r.1.2) r.2 ∂μSlab) =
      4 * ∫ s in Set.Ioc (0 : ℝ) T, ∫ x : E,
        dampedEntropyDissipation B (S.idx n) (S.f n s x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μtx : Measure (ℝ × E) := volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))
  let μcoll : Measure ((E × E) × E) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  have hm := (measurable_dissip_joints hB.measurable (S.idx n) (S.meas n)).2.1
  have hμtx : μtx = (volume.restrict (Set.Ioc 0 T)).prod volume := by
    dsimp only [μtx]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hlint_eq : (∫⁻ r, ENNReal.ofReal
        (dampedEntropyDissipationIntegrand B (S.idx n) (S.f n r.1.1 r.1.2) r.2) ∂(μtx.prod μcoll)) =
      ENNReal.ofReal (4 * ∫ s in Set.Ioc (0 : ℝ) T, ∫ x : E,
        dampedEntropyDissipation B (S.idx n) (S.f n s x)) := by
    have hm_ofReal : AEMeasurable (fun r : (ℝ × E) × ((E × E) × E) ↦ ENNReal.ofReal
        (dampedEntropyDissipationIntegrand B (S.idx n) (S.f n r.1.1 r.1.2) r.2))
        (μtx.prod μcoll) := (ENNReal.continuous_ofReal.measurable.comp hm).aemeasurable
    have hae_z : ∀ᵐ z : ℝ × E ∂μtx,
        (∫⁻ q, ENNReal.ofReal (dampedEntropyDissipationIntegrand B (S.idx n)
          (S.f n z.1 z.2) q) ∂μcoll) =
        ENNReal.ofReal (4 * dampedEntropyDissipation B (S.idx n) (S.f n z.1 z.2)) :=
      (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (S.diss_integrand_int n z.1 hz.1.1.le z.2)
          (Eventually.of_forall fun q ↦
            dampedDissipIntegrand_nonneg hB (S.idx n) (S.pos n z.1 hz.1.1.le z.2) q)]
        congr 1; rw [dampedEntropyDissipation_def, Measure.volume_eq_prod,
          ← integral_prod _ (S.diss_integrand_int n z.1 hz.1.1.le z.2)]; ring
    rw [lintegral_prod _ hm_ofReal, lintegral_congr_ae hae_z,
      ← ofReal_integral_eq_lintegral_ofReal ((S.diss_intOn n T hT.le).const_mul 4)
        ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦
          mul_nonneg (by norm_num)
            (dampedEntropyDissipation_nonneg hB.nonneg (S.idx n) (S.pos n z.1 hz.1.1.le z.2)))]
    congr 1; rw [integral_const_mul]; congr 1
    have hprod : Integrable (fun z : ℝ × E ↦ dampedEntropyDissipation B (S.idx n) (S.f n z.1 z.2))
        ((volume.restrict (Set.Ioc 0 T)).prod volume) := hμtx ▸ S.diss_intOn n T hT.le
    change (∫ z : ℝ × E, dampedEntropyDissipation B (S.idx n) (S.f n z.1 z.2) ∂μtx) = _
    rw [hμtx, integral_prod _ hprod]
  have hnn_ae : ∀ᵐ r : (ℝ × E) × ((E × E) × E) ∂(μtx.prod μcoll),
      0 ≤ dampedEntropyDissipationIntegrand B (S.idx n) (S.f n r.1.1 r.1.2) r.2 :=
    (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ))).mono fun r hr ↦
      dampedDissipIntegrand_nonneg hB (S.idx n) (S.pos n r.1.1 hr.1.1.le r.1.2) r.2
  have hint : Integrable (fun r : (ℝ × E) × ((E × E) × E) ↦
      dampedEntropyDissipationIntegrand B (S.idx n) (S.f n r.1.1 r.1.2) r.2) (μtx.prod μcoll) :=
    ⟨hm.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr_ae (hnn_ae.mono fun _ hr ↦ Real.eNorm_eq_ofReal hr),
        hlint_eq]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hEq := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hint hnn_ae).trans hlint_eq)
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_ae),
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioc
      fun s hs ↦ integral_nonneg fun x ↦
        dampedEntropyDissipation_nonneg hB.nonneg (S.idx n) (S.pos n s hs.1.le x)))] at hEq

private lemma boltzmannEntropyDissipation_nonneg' {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ v, 0 ≤ g v) :
    0 ≤ boltzmannEntropyDissipation B g := by
  rw [boltzmannEntropyDissipation_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun p ↦
    integral_nonneg fun ω ↦ boltzmannDissipIntegrand_nonneg hB hg (p, ω))

private lemma boltzmannDissip_congr_ae {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hEq : g₁ =ᵐ[volume] g₂) :
    (∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      g₁ q.1.1 = g₂ q.1.1 ∧ g₁ q.1.2 = g₂ q.1.2 ∧
      g₁ (elasticPostVel q.1.1 q.1.2 q.2) = g₂ (elasticPostVel q.1.1 q.1.2 q.2) ∧
      g₁ (elasticPostVelStar q.1.1 q.1.2 q.2) = g₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) ∧
    boltzmannEntropyDissipation B g₁ = boltzmannEntropyDissipation B g₂ := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hEq)
  have h1 : ∀ᵐ p : E × E ∂(volume.prod volume), p.1 ∉ N :=
    Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.mpr hN_null)
  have h2 : ∀ᵐ p : E × E ∂(volume.prod volume), p.2 ∉ N :=
    Measure.quasiMeasurePreserving_snd.ae (compl_mem_ae_iff.mpr hN_null)
  let S : Set (E × (E × E)) := {q | elasticPostVel q.2.1 q.2.2 q.1 ∉ N ∧
    elasticPostVelStar q.2.1 q.2.2 q.1 ∉ N}
  have hS_meas : MeasurableSet S := by
    have hc1 : Continuous (fun q : E × (E × E) ↦ elasticPostVel q.2.1 q.2.2 q.1) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hc2 : Continuous (fun q : E × (E × E) ↦ elasticPostVelStar q.2.1 q.2.2 q.1) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    exact (hN_meas.preimage hc1.measurable).compl.inter (hN_meas.preimage hc2.measurable).compl
  have hprodS : ∀ᵐ q : (E × E) × E ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      (q.2, q.1) ∈ S :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hS_meas).mpr
        (ae_norm_eq_one_sphereSurfaceMeasure.mono fun ω hω ↦ by
          have hmp : MeasurePreserving (elasticCollisionEquiv ω hω)
              (volume.prod volume) (volume.prod volume) := by
            simpa only [Measure.volume_eq_prod] using measurePreserving_elasticCollisionEquiv ω hω
          filter_upwards [hmp.quasiMeasurePreserving.ae h1, hmp.quasiMeasurePreserving.ae h2]
            with p hp1 hp2
          exact ⟨hp1, hp2⟩))
  have hnotN : ∀ v : E, v ∉ N → g₁ v = g₂ v := fun v hv ↦ by by_contra hne; exact hv (hN_sub hne)
  have h4 : ∀ᵐ q : (E × E) × E ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      g₁ q.1.1 = g₂ q.1.1 ∧ g₁ q.1.2 = g₂ q.1.2 ∧
      g₁ (elasticPostVel q.1.1 q.1.2 q.2) = g₂ (elasticPostVel q.1.1 q.1.2 q.2) ∧
      g₁ (elasticPostVelStar q.1.1 q.1.2 q.2) = g₂ (elasticPostVelStar q.1.1 q.1.2 q.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_fst.ae h2, hprodS] with q hq1 hq2 ⟨hω1, hω2⟩
    exact ⟨hnotN _ hq1, hnotN _ hq2, hnotN _ hω1, hnotN _ hω2⟩
  refine ⟨h4, ?_⟩
  rw [boltzmannEntropyDissipation_def, boltzmannEntropyDissipation_def, Measure.volume_eq_prod]
  congr 1
  exact integral_congr_ae ((Measure.ae_ae_of_ae_prod h4).mono fun p hp ↦
    integral_congr_ae (hp.mono fun ω ⟨e1, e2, e3, e4⟩ ↦ by dsimp only; rw [e1, e2, e3, e4]))

private lemma energyBall_props {d : ℕ} {T Rx R : ℝ} (hR : 0 < R)
    {E_M : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hEM_sub : E_M ⊆ Set.Ioc 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rx) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
    MeasurableSet Ω ∧ Ω ⊆ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R ∧
    IsFiniteMeasure (volume.restrict E_M) ∧
    IsFiniteMeasure ((volume.prod volume).restrict Ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R := fun p hp ↦ by
    have h0 : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 := hp
    refine ⟨?_, ?_⟩ <;> rw [Metric.mem_closedBall, dist_zero_right] <;>
      nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, norm_nonneg p.1, norm_nonneg p.2]
  exact ⟨measurableSet_le ((continuous_norm.pow 2).comp continuous_fst |>.add
      ((continuous_norm.pow 2).comp continuous_snd)).measurable measurable_const, hΩ_sub,
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hEM_sub).trans_lt (by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)⟩,
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hΩ_sub).trans_lt (by
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top)⟩⟩

end DissipLimitHelpers

/-! ### Section 2: Box-Level Tensor Weak $L^1$ and Variational Dissipation LSC -/

section BoxDissipationLSC

/-- Integrability and uniform equi-integrability on
`(volume.restrict E_sub).prod (volume.restrict B_R)` for `E_sub ⊆ Ioc 0 T ×ˢ univ`. -/
private lemma slab_subset_integrable_and_equi {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (W : WeakBoltzmannLimit B f₀) {T R : ℝ} (hT : 0 < T)
    {E_sub : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hE_sub : E_sub ⊆ Set.Ioc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :
    let E := EuclideanSpace ℝ (Fin d)
    let ζ : Measure (ℝ × E) := volume.restrict E_sub
    let ν : Measure E := volume.restrict (Metric.closedBall (0 : E) R)
    let u : ℕ → ℝ × E → E → ℝ := fun n z v ↦ if 0 ≤ z.1 then W.S.f n z.1 z.2 v else 0
    (∀ n, Integrable (Function.uncurry (u n)) (ζ.prod ν)) ∧
    Integrable (Function.uncurry fun (z : ℝ × E) (v : E) ↦ W.fSt z.1 z.2 v) (ζ.prod ν) ∧
    UnifEquiIntegrable (ζ.prod ν) (fun n p ↦ u n p.1 p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ζ : Measure (ℝ × E) := volume.restrict E_sub
  let ν : Measure E := volume.restrict (Metric.closedBall (0 : E) R)
  let u : ℕ → ℝ × E → E → ℝ := fun n z v ↦ if 0 ≤ z.1 then W.S.f n z.1 z.2 v else 0
  let e : (ℝ × E) × E ≃ᵐ ℝ × (E × E) := MeasurableEquiv.prodAssoc
  have hmp := measurePreserving_slab_prodAssoc (d := d) T
  have hle_meas : ζ.prod ν ≤ (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod volume :=
    Measure.prod_mono (Measure.restrict_mono hE_sub le_rfl) Measure.restrict_le_self
  have hpos_ae : ∀ᵐ p : (ℝ × E) × E ∂(ζ.prod ν), 0 ≤ p.1.1 :=
    ae_of_measure_le hle_meas (Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦ hz.1.1.le))
  have hu_int : ∀ n, Integrable (Function.uncurry (u n)) (ζ.prod ν) := fun n ↦
    (((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      ((W.weak_spacetime T hT).1 n)).mono_measure hle_meas).congr (hpos_ae.mono fun p hp ↦ by
        change W.S.f n p.1.1 p.1.2 p.2 = if 0 ≤ p.1.1 then W.S.f n p.1.1 p.1.2 p.2 else 0
        simp [hp])
  have hf_int : Integrable (Function.uncurry fun (z : ℝ × E) (v : E) ↦ W.fSt z.1 z.2 v)
      (ζ.prod ν) :=
    ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (W.weak_spacetime T hT).2.1).mono_measure hle_meas
  have hllogl_slab : ∀ n,
      Integrable (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2 *
        |Real.log (W.S.f n q.1 q.2.1 q.2.2)|)
        (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))) ∧
      (∫ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)),
        W.S.f n q.1 q.2.1 q.2.2 * |Real.log (W.S.f n q.1 q.2.1 q.2.2)|) ≤ T * W.S.cLog := fun n ↦ by
    have hm : Measurable (fun q : ℝ × (E × E) ↦
        W.S.f n q.1 q.2.1 q.2.2 * |Real.log (W.S.f n q.1 q.2.1 q.2.2)|) :=
      (W.S.meas n).mul (continuous_abs.measurable.comp (Real.measurable_log.comp (W.S.meas n)))
    have hμ_prod : (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) :
        Measure (ℝ × (E × E))) = (volume.restrict (Set.Ioc 0 T)).prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hlint : (∫⁻ q : ℝ × (E × E), ENNReal.ofReal (W.S.f n q.1 q.2.1 q.2.2 *
          |Real.log (W.S.f n q.1 q.2.1 q.2.2)|)
          ∂((volume.restrict (Set.Ioc 0 T)).prod volume)) ≤ ENNReal.ofReal (T * W.S.cLog) := by
      rw [lintegral_prod (fun q : ℝ × (E × E) ↦ ENNReal.ofReal (W.S.f n q.1 q.2.1 q.2.2 *
        |Real.log (W.S.f n q.1 q.2.1 q.2.2)|))
        (ENNReal.continuous_ofReal.measurable.comp hm).aemeasurable]
      calc (∫⁻ t in Set.Ioc 0 T, ∫⁻ p : E × E, ENNReal.ofReal
              (W.S.f n t p.1 p.2 * |Real.log (W.S.f n t p.1 p.2)|))
          ≤ ∫⁻ _t in Set.Ioc 0 T, ENNReal.ofReal W.S.cLog := lintegral_mono_ae
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
              rw [← ofReal_integral_eq_lintegral_ofReal (W.S.llogl_int n t ht.1.le)
                (Eventually.of_forall fun p ↦
                  mul_nonneg (W.S.nonneg n ht.1.le p.1 p.2) (abs_nonneg _))]
              exact ENNReal.ofReal_le_ofReal (W.S.llogl_le n t ht.1.le))
        _ = ENNReal.ofReal (T * W.S.cLog) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
              ← ENNReal.ofReal_mul W.S.hcLog, mul_comm]
    rw [hμ_prod]
    exact integrable_and_le_of_lintegral_ofReal (mul_nonneg hT.le W.S.hcLog) hm.aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono fun q hq ↦
        mul_nonneg (W.S.nonneg n hq.1.le q.2.1 q.2.2) (abs_nonneg _)) hlint
  have hu_equi : UnifEquiIntegrable (ζ.prod ν) (fun n p ↦ u n p.1 p.2) := by
    have hi_slab : ∀ n, Integrable (fun p : (ℝ × E) × E ↦ W.S.f n p.1.1 p.1.2 p.2 *
        |Real.log (W.S.f n p.1.1 p.1.2 p.2)|)
        ((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod volume) := fun n ↦
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hllogl_slab n).1
    have hcongr_ae : ∀ n, (fun p : (ℝ × E) × E ↦ W.S.f n p.1.1 p.1.2 p.2 *
          |Real.log (W.S.f n p.1.1 p.1.2 p.2)|) =ᵐ[ζ.prod ν]
        fun p ↦ |u n p.1 p.2| * |Real.log (|u n p.1 p.2|)| := fun n ↦
      hpos_ae.mono fun p hp ↦ by
        simp only [u, hp, ↓reduceIte, abs_of_nonneg (W.S.nonneg n hp p.1.2 p.2)]
    refine unifEquiIntegrable_of_llogl_bound (C := T * W.S.cLog) hu_int
      (fun n ↦ ((hi_slab n).mono_measure hle_meas).congr (hcongr_ae n)) (fun n ↦ ?_)
    rw [← integral_congr_ae (hcongr_ae n)]
    calc (∫ p, W.S.f n p.1.1 p.1.2 p.2 * |Real.log (W.S.f n p.1.1 p.1.2 p.2)| ∂(ζ.prod ν))
        ≤ ∫ p, W.S.f n p.1.1 p.1.2 p.2 * |Real.log (W.S.f n p.1.1 p.1.2 p.2)|
            ∂((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod volume) :=
          integral_le_of_measure_le hle_meas (hi_slab n)
            ((Measure.quasiMeasurePreserving_fst.ae
              (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ))).mono fun p hp ↦
              mul_nonneg (W.S.nonneg n hp.1.1.le p.1.2 p.2) (abs_nonneg _))
      _ = ∫ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)),
            W.S.f n q.1 q.2.1 q.2.2 * |Real.log (W.S.f n q.1 q.2.1 q.2.2)| :=
          hmp.integral_comp e.measurableEmbedding (fun q : ℝ × (E × E) ↦
            W.S.f n q.1 q.2.1 q.2.2 * |Real.log (W.S.f n q.1 q.2.1 q.2.2)|)
      _ ≤ T * W.S.cLog := (hllogl_slab n).2
  exact ⟨hu_int, hf_int, hu_equi⟩

/-- Pre- and post-collisional tensor weak $L^1$ convergence on `μBox(E_M, Ω_R)` for any good
spacetime set `E_M ⊆ Ioc 0 T ×ˢ B_Rx` with uniform spatial density bound `M`. -/
theorem weakBoltzmannLimit_goodSet_tensor_weakL1 {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx R M : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hR : 0 < R) (hM : 0 ≤ M)
    {E_M : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hEM_meas : MeasurableSet E_M)
    (hEM_sub : E_M ⊆ Set.Ioc 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rx)
    (hρ_n_le : ∀ n, ∀ z ∈ E_M, (∫ v : EuclideanSpace ℝ (Fin d), W.S.f n z.1 z.2 v) ≤ M)
    (hρ_st_le : ∀ z ∈ E_M, (∫ v : EuclideanSpace ℝ (Fin d), W.fSt z.1 z.2 v) ≤ M) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
    let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
      ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
    let u : ℕ → ℝ × E → E → ℝ := fun n z v ↦ if 0 ≤ z.1 then W.S.f n z.1 z.2 v else 0
    TendstoWeakL1 μBox
      (fun n r ↦ u n r.1.1 r.1.2.1 * u n r.1.1 r.1.2.2)
      (fun r ↦ W.fSt r.1.1.1 r.1.1.2 r.1.2.1 * W.fSt r.1.1.1 r.1.1.2 r.1.2.2) ∧
    TendstoWeakL1 μBox
      (fun n r ↦ u n r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        u n r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
      (fun r ↦ W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_Rx : Set E := Metric.closedBall (0 : E) Rx
  let B_R : Set E := Metric.closedBall (0 : E) R
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  obtain ⟨hΩ_meas, hΩ_sub, hζ_fin, hΩ_fin⟩ := energyBall_props hR hEM_sub
  let ζ : Measure (ℝ × E) := volume.restrict E_M
  let ν : Measure E := volume.restrict B_R
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let u : ℕ → ℝ × E → E → ℝ := fun n z v ↦ if 0 ≤ z.1 then W.S.f n z.1 z.2 v else 0
  let f : ℝ × E → E → ℝ := fun z v ↦ W.fSt z.1 z.2 v
  have hEM_slab : E_M ⊆ Set.Ioc 0 T ×ˢ (Set.univ : Set E) :=
    hEM_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))
  obtain ⟨hu_int, hf_int, hu_equi⟩ := slab_subset_integrable_and_equi W hT hEM_slab
  have hproj : Continuous (fun q : (ℝ × E) × E ↦ (q.1.1, (q.1.2, q.2))) := by fun_prop
  have hu_meas : ∀ n, Measurable (Function.uncurry (u n)) := fun n ↦
    Measurable.ite (measurableSet_le measurable_const (measurable_fst.comp measurable_fst))
      ((W.S.meas n).comp hproj.measurable) measurable_const
  have hf_meas : Measurable (Function.uncurry f) := W.fSt_meas.comp hproj.measurable
  have hu_nn : ∀ n z v, 0 ≤ u n z v := fun n z v ↦ by
    dsimp only [u]; split_ifs with h; · exact W.S.nonneg n h z.2 v
    · exact le_rfl
  have hf_nn : ∀ z v, 0 ≤ f z v := fun z v ↦ W.fSt_nn z.1 z.2 v
  have hmp := measurePreserving_slab_prodAssoc (d := d) T
  let e : (ℝ × E) × E ≃ᵐ ℝ × (E × E) := MeasurableEquiv.prodAssoc
  have hu_M : ∀ n, ∀ᵐ z ∂ζ, ∫ v, u n z v ∂ν ≤ M := fun n ↦ by
    filter_upwards [ae_restrict_mem hEM_meas,
      ae_of_measure_le (Measure.restrict_mono hEM_slab le_rfl)
        ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
          ((W.weak_spacetime T hT).1 n)).prod_right_ae] with z hz hzi
    have ht0 : 0 ≤ z.1 := (hEM_sub hz).1.1.le
    change (∫ v in B_R, u n z v) ≤ M
    rw [show (∫ v in B_R, u n z v) = ∫ v in B_R, W.S.f n z.1 z.2 v from
      setIntegral_congr_fun measurableSet_closedBall fun _ _ ↦ by simp [u, ht0]]
    exact (setIntegral_le_integral hzi
      (Eventually.of_forall fun _ ↦ W.S.nonneg n ht0 z.2 _)).trans (hρ_n_le n z hz)
  have hf_M : ∀ᵐ z ∂ζ, ∫ v, f z v ∂ν ≤ M := by
    filter_upwards [ae_restrict_mem hEM_meas,
      ae_of_measure_le (Measure.restrict_mono hEM_slab le_rfl)
        ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
          (W.weak_spacetime T hT).2.1).prod_right_ae] with z hz hzi
    exact (setIntegral_le_integral hzi
      (Eventually.of_forall fun _ ↦ W.fSt_nn z.1 z.2 _)).trans (hρ_st_le z hz)
  have havg : ∀ A : Set E, MeasurableSet A →
      Tendsto (fun n ↦ ∫ z, |(∫ v in A, u n z v ∂ν) - ∫ v in A, f z v ∂ν| ∂ζ)
        atTop (𝓝 0) := fun A hA ↦ by
    let ψ : E → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hψ_meas : Measurable ψ := measurable_const.indicator hA
    have hψ_bdd : ∀ v : E, |ψ v| ≤ 1 := fun v ↦ by dsimp only [ψ]; by_cases hv : v ∈ A <;> simp [hv]
    have hbig := slab_subset_integrable_and_equi W hT (R := R)
      (Set.prod_mono Subset.rfl (Set.subset_univ _) : Set.Ioc 0 T ×ˢ B_Rx ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (weakBoltzmannLimit_tendsto_L1_velocityAvg hd hB W hT hRx hR zero_le_one hψ_meas hψ_bdd)
    have hcongr : (∫ z in E_M, |(∫ v in A, u n z v ∂ν) - ∫ v in A, f z v ∂ν|) =
        ∫ p in E_M, |(∫ v in B_R, ψ v * W.S.f n p.1 p.2 v) - ∫ v in B_R, ψ v * W.fSt p.1 p.2 v| :=
      setIntegral_congr_fun hEM_meas fun z hz ↦ by
        have ht0 : 0 ≤ z.1 := (hEM_sub hz).1.1.le
        have hind : ∀ g : E → ℝ, (∫ v in B_R, ψ v * g v) = ∫ v in A, g v ∂ν := fun g ↦ by
          rw [show (fun v ↦ ψ v * g v) = A.indicator g from
            funext fun v ↦ by dsimp only [ψ]; by_cases hv : v ∈ A <;> simp [hv],
            setIntegral_indicator hA]
          change (∫ v in B_R ∩ A, g v) = ∫ v in A, g v ∂(volume.restrict B_R)
          rw [Measure.restrict_restrict hA, Set.inter_comm]
        have h2 : (∫ v in A, u n z v ∂ν) = ∫ v in A, W.S.f n z.1 z.2 v ∂ν :=
          integral_congr_ae (Eventually.of_forall fun v ↦ by simp [u, ht0])
        rw [hind (W.S.f n z.1 z.2), hind (W.fSt z.1 z.2), h2]
    change (∫ z in E_M, |(∫ v in A, u n z v ∂ν) - ∫ v in A, f z v ∂ν|) ≤ _
    rw [hcongr]
    have hsub_u : Integrable (fun p : ℝ × E ↦ ∫ v in B_R, ψ v * W.S.f n p.1 p.2 v)
        (volume.restrict (Set.Ioc 0 T ×ˢ B_Rx)) :=
      ((hbig.1 n).mono' ((hψ_meas.comp measurable_snd).mul
        ((W.S.meas n).comp hproj.measurable)).aestronglyMeasurable
        ((Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_closedBall))).mono fun q hq ↦ by
            have hnn := W.S.nonneg n hq.1.1.le q.1.2 q.2
            change ‖ψ q.2 * W.S.f n q.1.1 q.1.2 q.2‖ ≤
              if 0 ≤ q.1.1 then W.S.f n q.1.1 q.1.2 q.2 else 0
            simp only [hq.1.1.le, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact (mul_le_mul_of_nonneg_right (hψ_bdd q.2) hnn).trans_eq
              (one_mul _))).integral_prod_left
    have hsub_f : Integrable (fun p : ℝ × E ↦ ∫ v in B_R, ψ v * W.fSt p.1 p.2 v)
        (volume.restrict (Set.Ioc 0 T ×ˢ B_Rx)) :=
      (hbig.2.1.mono' ((hψ_meas.comp measurable_snd).mul
        (W.fSt_meas.comp hproj.measurable)).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          have hnn := W.fSt_nn q.1.1 q.1.2 q.2
          change ‖ψ q.2 * W.fSt q.1.1 q.1.2 q.2‖ ≤ W.fSt q.1.1 q.1.2 q.2
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact (mul_le_mul_of_nonneg_right (hψ_bdd q.2) hnn).trans_eq
            (one_mul _))).integral_prod_left
    exact setIntegral_mono_set (hsub_u.sub hsub_f).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hEM_sub)
  have hw_tensor := tendstoWeakL1_tensorProd hM hu_meas hf_meas hu_nn hf_nn hu_int hf_int
    hu_M hf_M hu_equi havg
  have hrest_eq : (ζ.prod (ν.prod ν)).restrict (Set.univ ×ˢ Ω) =
      ζ.prod ((volume.prod volume).restrict Ω) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]; congr 1
    dsimp only [ν]; rw [Measure.prod_restrict, Measure.restrict_restrict_of_subset hΩ_sub]
  have hw_pre_ZV : TendstoWeakL1 (ζ.prod ((volume.prod volume).restrict Ω))
      (fun n q ↦ u n q.1 q.2.1 * u n q.1 q.2.2) (fun q ↦ f q.1 q.2.1 * f q.1 q.2.2) :=
    hrest_eq ▸ (hw_tensor.restrict (MeasurableSet.univ.prod hΩ_meas))
  exact ⟨tendstoWeakL1_prod_right hw_pre_ZV,
    tendstoWeakL1_elasticPostVelProd hu_meas hf_meas hu_nn hf_nn hw_pre_ZV⟩

/-- Variational weak lower semicontinuity and zero-product compatibility on a good spacetime set
`E_M ⊆ Ioc 0 T ×ˢ B_Rx` crossed with `Ω_R × 𝕊^{d-1}`. -/
private lemma dissip_goodSet_lsc_and_zero_compat {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx R M C : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hR : 0 < R) (hM : 0 ≤ M)
    (hC : ∀ n, (∫ s in Set.Ioc (0 : ℝ) T, ∫ x : EuclideanSpace ℝ (Fin d),
      dampedEntropyDissipation B (W.S.idx n) (W.S.f n s x)) ≤ C)
    (hDenom_ae : ∀ᵐ q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)))
      ∂((volume.prod (volume.prod ((volume.prod volume).prod (sphereSurfaceMeasure d)))).restrict
        (Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ
          ((Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) ×ˢ Set.univ)))),
      Tendsto (fun n ↦ (dampedCollisionDenom (W.S.idx n)
        (W.S.f n q.1 q.2.1 q.2.2.1.1) (W.S.f n q.1 q.2.1 q.2.2.1.2)
        (W.S.f n q.1 q.2.1 (elasticPostVel q.2.2.1.1 q.2.2.1.2 q.2.2.2))
        (W.S.f n q.1 q.2.1 (elasticPostVelStar q.2.2.1.1 q.2.2.1.2 q.2.2.2)))⁻¹) atTop (𝓝 1))
    {E_M : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hEM_meas : MeasurableSet E_M)
    (hEM_sub : E_M ⊆ Set.Ioc 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rx)
    (hρ_n_le : ∀ n, ∀ z ∈ E_M, (∫ v : EuclideanSpace ℝ (Fin d), W.S.f n z.1 z.2 v) ≤ M)
    (hρ_st_le : ∀ z ∈ E_M, (∫ v : EuclideanSpace ℝ (Fin d), W.fSt z.1 z.2 v) ≤ M) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
    let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
      ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
    (∀ᵐ r ∂μBox, ZeroProdCompat B (W.fSt r.1.1.1 r.1.1.2) (r.1.2, r.2)) ∧
    (∫⁻ r, ENNReal.ofReal (boltzmannDissipIntegrand B (W.fSt r.1.1.1 r.1.1.2) (r.1.2, r.2))
      ∂μBox) ≤ ENNReal.ofReal (4 * C) := by
  let E := EuclideanSpace ℝ (Fin d)
  let T0 := ((ℝ × E) × (E × E)) × E
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  obtain ⟨hΩ_meas, hΩ_sub, hζ_fin, hΩ_fin⟩ := energyBall_props hR hEM_sub
  let μBox : Measure T0 :=
    ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
  let u : ℕ → ℝ × E → E → ℝ := fun n z v ↦ if 0 ≤ z.1 then W.S.f n z.1 z.2 v else 0
  obtain ⟨hw_pre, hw_post⟩ := weakBoltzmannLimit_goodSet_tensor_weakL1 hd hB W hT hRx hR hM
    hEM_meas hEM_sub hρ_n_le hρ_st_le
  let e1 : T0 ≃ᵐ (ℝ × E) × ((E × E) × E) := MeasurableEquiv.prodAssoc
  let e2 : (ℝ × E) × ((E × E) × E) ≃ᵐ ℝ × (E × ((E × E) × E)) := MeasurableEquiv.prodAssoc
  let eBox : T0 ≃ᵐ ℝ × (E × ((E × E) × E)) := e1.trans e2
  let μ0 : Measure (ℝ × (E × ((E × E) × E))) :=
    volume.prod (volume.prod ((volume.prod volume).prod (sphereSurfaceMeasure d)))
  let μ0_box : Measure T0 :=
    ((volume.prod volume).prod (volume.prod volume)).prod (sphereSurfaceMeasure d)
  have heBox_mp : MeasurePreserving eBox μ0_box μ0 :=
    (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E) _).comp
      (measurePreserving_prodAssoc (volume.prod volume) (volume.prod volume) _)
  let Dom0 : Set (ℝ × (E × ((E × E) × E))) := Set.Ioc 0 T ×ˢ
    (Metric.closedBall 0 Rx ×ˢ ((Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) ×ˢ Set.univ))
  have hμBox_eq : μBox = μ0_box.restrict ((E_M ×ˢ Ω) ×ˢ Set.univ) := by
    dsimp only [μBox, μ0_box]
    rw [Measure.volume_eq_prod (α := ℝ) (β := E), Measure.prod_restrict,
      ← Measure.restrict_univ (μ := sphereSurfaceMeasure d), Measure.prod_restrict,
      Measure.restrict_univ]
  have hμBox_le : μBox ≤ μ0_box.restrict (eBox ⁻¹' Dom0) := hμBox_eq ▸
    Measure.restrict_mono (s := (E_M ×ˢ Ω) ×ˢ Set.univ) (s' := eBox ⁻¹' Dom0)
      (fun _ hr ↦ ⟨(hEM_sub hr.1.1).1, (hEM_sub hr.1.1).2, hΩ_sub hr.1.2, trivial⟩) le_rfl
  let dSeq : ℕ → T0 → ℝ := fun n r ↦ if 0 ≤ r.1.1.1 then
    (dampedCollisionDenom (W.S.idx n)
      (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2))
      (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
      (W.S.f n r.1.1.1 r.1.1.2 r.1.2.1) (W.S.f n r.1.1.1 r.1.1.2 r.1.2.2))⁻¹ else 0
  have hdSeq_meas : ∀ n, Measurable (dSeq n) := fun n ↦
    Measurable.ite (measurableSet_le measurable_const
      (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      ((measurable_dissip_joints hB.measurable (W.S.idx n) (W.S.meas n)).1.comp e1.measurable).inv
      measurable_const
  have hdSeq_bds : (∀ n r, 0 ≤ dSeq n r) ∧ (∀ n r, dSeq n r ≤ 1) := ⟨fun n r ↦ by
    dsimp only [dSeq]; split_ifs with h
    · exact inv_nonneg.mpr (dampedCollisionDenom_pos _ (W.S.nonneg n h _ _) (W.S.nonneg n h _ _)
        (W.S.nonneg n h _ _) (W.S.nonneg n h _ _)).le
    · exact le_rfl, fun n r ↦ by
    dsimp only [dSeq]; split_ifs with h
    · exact inv_le_one_of_one_le₀ (one_le_dampedCollisionDenom _ (W.S.nonneg n h _ _)
        (W.S.nonneg n h _ _) (W.S.nonneg n h _ _) (W.S.nonneg n h _ _))
    · exact zero_le_one⟩
  have hr_pos_ae : ∀ᵐ r ∂μBox, 0 < r.1.1.1 := hμBox_eq ▸
    (ae_restrict_mem ((hEM_meas.prod hΩ_meas).prod MeasurableSet.univ)).mono fun _ hr ↦
      (hEM_sub hr.1.1).1.1
  have hdSeq_ae : ∀ᵐ r ∂μBox, Tendsto (fun n ↦ dSeq n r) atTop (𝓝 1) := by
    filter_upwards [ae_of_measure_le hμBox_le
      ((heBox_mp.restrict_preimage_emb eBox.measurableEmbedding Dom0).quasiMeasurePreserving.ae
        hDenom_ae), hr_pos_ae] with r hr hpos
    exact hr.congr fun n ↦ by
      simp only [dSeq, hpos.le, ↓reduceIte]
      change (dampedCollisionDenom (W.S.idx n)
          (W.S.f n r.1.1.1 r.1.1.2 r.1.2.1) (W.S.f n r.1.1.1 r.1.1.2 r.1.2.2)
          (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2))
          (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)))⁻¹ = _
      rw [dampedCollisionDenom_swap]
  obtain ⟨Nbad, hNbad_sub, hNbad_meas, hNbad_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hdSeq_ae)
  let S_good : Set T0 := Nbadᶜ
  have hS_meas : MeasurableSet S_good := hNbad_meas.compl
  have hS_ae : ∀ᵐ r ∂μBox, r ∈ S_good := compl_mem_ae_iff.mpr hNbad_null
  obtain ⟨hrInf_meas, hrInf_le, hrInf_mono, hrInf_lim⟩ :=
    runningInf_props hdSeq_meas hdSeq_bds.1 hdSeq_bds.2
  let w : ℕ → T0 → ℝ := fun n r ↦ S_good.indicator (fun r ↦
    truncBoltzmannKernel B (W.S.idx n) (r.1.2.1 - r.1.2.2) r.2 * runningInf dSeq n r) r
  let wLim : T0 → ℝ := fun r ↦ S_good.indicator (fun r ↦ B (r.1.2.1 - r.1.2.2) r.2) r
  have hw_meas : ∀ n, Measurable (w n) := fun n ↦
    ((measurable_truncBoltzmannKernel_comp hB.measurable (W.S.idx n)
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      measurable_snd).mul (hrInf_meas n)).indicator hS_meas
  have hwLim_meas : Measurable wLim :=
    (hB.measurable.comp (by fun_prop : Continuous fun r : T0 ↦
      (r.1.2.1 - r.1.2.2, r.2)).measurable).indicator hS_meas
  have hw_nn : ∀ n r, 0 ≤ w n r := fun n r ↦ by
    dsimp only [w]; by_cases hr : r ∈ S_good
    · rw [indicator_of_mem hr]
      exact mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg _ _ _) (hrInf_le n r).1
    · rw [indicator_of_notMem hr]
  have hw_mono : ∀ n m r, n ≤ m → w n r ≤ w m r := fun n m r hnm ↦ by
    dsimp only [w]; by_cases hr : r ∈ S_good
    · rw [indicator_of_mem hr, indicator_of_mem hr]
      exact mul_le_mul (truncBoltzmannKernel_mono hB.nonneg (W.S.idx_mono.monotone hnm) _ _)
        (hrInf_mono n m r hnm) (hrInf_le n r).1 (truncBoltzmannKernel_nonneg hB.nonneg _ _ _)
    · rw [indicator_of_notMem hr, indicator_of_notMem hr]
  have hw_lim : ∀ r, Tendsto (fun n ↦ w n r) atTop (𝓝 (wLim r)) := fun r ↦ by
    dsimp only [w, wLim]; by_cases hr : r ∈ S_good
    · simp only [indicator_of_mem hr]
      simpa only [Function.comp_def, mul_one] using
        ((tendsto_truncBoltzmannKernel (B := B) (r.1.2.1 - r.1.2.2) r.2).comp
          W.S.idx_mono.tendsto_atTop).mul
          (hrInf_lim r (by by_contra hnot; exact hr (hNbad_sub hnot)))
    · simp only [indicator_of_notMem hr]; exact tendsto_const_nhds
  let a : ℕ → T0 → ℝ := fun n r ↦ u n r.1.1 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
    u n r.1.1 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)
  let b : ℕ → T0 → ℝ := fun n r ↦ u n r.1.1 r.1.2.1 * u n r.1.1 r.1.2.2
  let aLim : T0 → ℝ := fun r ↦ W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
    W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)
  let bLim : T0 → ℝ := fun r ↦ W.fSt r.1.1.1 r.1.1.2 r.1.2.1 * W.fSt r.1.1.1 r.1.1.2 r.1.2.2
  have hp1 : Continuous (fun r : T0 ↦ (r.1.1, elasticPostVel r.1.2.1 r.1.2.2 r.2)) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hp2 : Continuous (fun r : T0 ↦ (r.1.1, elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hproj : Continuous (fun p : (ℝ × E) × E ↦ (p.1.1, (p.1.2, p.2))) := by fun_prop
  have haLim_meas : Measurable aLim :=
    (W.fSt_meas.comp (hproj.comp hp1).measurable).mul (W.fSt_meas.comp (hproj.comp hp2).measurable)
  have hbLim_meas : Measurable bLim :=
    (W.fSt_meas.comp (by fun_prop : Continuous fun r : T0 ↦
      (r.1.1.1, (r.1.1.2, r.1.2.1))).measurable).mul
      (W.fSt_meas.comp (by fun_prop : Continuous fun r : T0 ↦
        (r.1.1.1, (r.1.1.2, r.1.2.2))).measurable)
  have hEM_slab : E_M ⊆ Set.Ioc 0 T ×ˢ (Set.univ : Set E) :=
    hEM_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))
  have hdiss_dom : ∀ n,
      Integrable (fun r ↦ w n r * (a n r - b n r) * Real.log (a n r / b n r)) μBox ∧
      (∫ r, w n r * (a n r - b n r) * Real.log (a n r / b n r) ∂μBox) ≤ 4 * C := fun n ↦ by
    obtain ⟨hD_int_slab, hD_eq_slab⟩ := dampedDissip_slab_integrable_and_eq hB W.S n hT
    let μBig : Measure T0 := ((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod
      (volume.prod volume)).prod (sphereSurfaceMeasure d)
    have he1_mp : MeasurePreserving e1 μBig _ := measurePreserving_prodAssoc _ _ _
    have hμBox_big : μBox ≤ μBig := Measure.prod_mono
      (Measure.prod_mono (Measure.restrict_mono hEM_slab le_rfl) Measure.restrict_le_self) le_rfl
    have hD_int_big : Integrable (fun r : T0 ↦
        dampedEntropyDissipationIntegrand B (W.S.idx n) (W.S.f n r.1.1.1 r.1.1.2) (r.1.2, r.2))
        μBig := (he1_mp.integrable_comp_emb e1.measurableEmbedding).mpr hD_int_slab
    have hu_m : Measurable (Function.uncurry (u n)) := Measurable.ite
      (measurableSet_le measurable_const (measurable_fst.comp measurable_fst))
      ((W.S.meas n).comp hproj.measurable) measurable_const
    have ha_m : Measurable (a n) := (hu_m.comp hp1.measurable).mul (hu_m.comp hp2.measurable)
    have hb_m : Measurable (b n) :=
      (hu_m.comp (by fun_prop : Continuous fun r : T0 ↦ (r.1.1, r.1.2.1)).measurable).mul
        (hu_m.comp (by fun_prop : Continuous fun r : T0 ↦ (r.1.1, r.1.2.2)).measurable)
    have hpt_le : ∀ᵐ r ∂μBox,
        0 ≤ w n r * (a n r - b n r) * Real.log (a n r / b n r) ∧
        w n r * (a n r - b n r) * Real.log (a n r / b n r) ≤
          dampedEntropyDissipationIntegrand B (W.S.idx n)
            (W.S.f n r.1.1.1 r.1.1.2) (r.1.2, r.2) := hr_pos_ae.mono fun r hr ↦ by
      have ha_eq : a n r = W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) := by simp [a, u, hr.le]
      have hb_eq : b n r = W.S.f n r.1.1.1 r.1.1.2 r.1.2.1 * W.S.f n r.1.1.1 r.1.1.2 r.1.2.2 := by
        simp [b, u, hr.le]
      have hlog_nn : 0 ≤ (a n r - b n r) * Real.log (a n r / b n r) := by
        rw [ha_eq, hb_eq]
        exact sub_mul_log_div_nonneg'
          (mul_nonneg (W.S.nonneg n hr.le _ _) (W.S.nonneg n hr.le _ _))
          (mul_nonneg (W.S.nonneg n hr.le _ _) (W.S.nonneg n hr.le _ _))
      have hw_le_d : w n r ≤ truncBoltzmannKernel B (W.S.idx n) (r.1.2.1 - r.1.2.2) r.2 /
          dampedCollisionDenom (W.S.idx n)
            (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2))
            (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
            (W.S.f n r.1.1.1 r.1.1.2 r.1.2.1) (W.S.f n r.1.1.1 r.1.1.2 r.1.2.2) := by
        rw [div_eq_mul_inv]; dsimp only [w]; by_cases hmem : r ∈ S_good
        · rw [indicator_of_mem hmem]
          have h1 := (hrInf_le n r).2; simp only [dSeq, hr.le, ↓reduceIte] at h1
          exact mul_le_mul_of_nonneg_left h1 (truncBoltzmannKernel_nonneg hB.nonneg _ _ _)
        · rw [indicator_of_notMem hmem]
          exact mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg _ _ _)
            (inv_nonneg.mpr (dampedCollisionDenom_pos _ (W.S.nonneg n hr.le _ _)
              (W.S.nonneg n hr.le _ _) (W.S.nonneg n hr.le _ _) (W.S.nonneg n hr.le _ _)).le)
      refine ⟨by rw [mul_assoc]; exact mul_nonneg (hw_nn n r) hlog_nn, ?_⟩
      rw [dampedEntropyDissipationIntegrand_apply, mul_assoc, mul_assoc, ← ha_eq, ← hb_eq]
      exact mul_le_mul_of_nonneg_right hw_le_d hlog_nn
    have hint_lhs : Integrable (fun r ↦ w n r * (a n r - b n r) * Real.log (a n r / b n r)) μBox :=
      (hD_int_big.mono_measure hμBox_big).mono'
        (((hw_meas n).mul (ha_m.sub hb_m)).mul
          (Real.measurable_log.comp (ha_m.div hb_m))).aestronglyMeasurable
        (hpt_le.mono fun _ hr ↦ by rw [Real.norm_of_nonneg hr.1]; exact hr.2)
    refine ⟨hint_lhs, ?_⟩
    have h1 := integral_mono_ae hint_lhs (hD_int_big.mono_measure hμBox_big)
      (hpt_le.mono fun _ h ↦ h.2)
    have h2 := integral_le_of_measure_le hμBox_big hD_int_big
      ((Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)))).mono fun r hr ↦
        dampedDissipIntegrand_nonneg hB (W.S.idx n) (W.S.pos n r.1.1.1 hr.1.1.le r.1.1.2) _)
    have h3 : (∫ r, dampedEntropyDissipationIntegrand B (W.S.idx n)
          (W.S.f n r.1.1.1 r.1.1.2) (r.1.2, r.2) ∂μBig) =
        4 * ∫ s in Set.Ioc (0 : ℝ) T, ∫ x : E,
          dampedEntropyDissipation B (W.S.idx n) (W.S.f n s x) :=
      (he1_mp.integral_comp e1.measurableEmbedding (fun r : (ℝ × E) × ((E × E) × E) ↦
        dampedEntropyDissipationIntegrand B (W.S.idx n) (W.S.f n r.1.1 r.1.2) r.2)).trans hD_eq_slab
    linarith [hC n]
  obtain ⟨hzero_w, hint_w, hle_w⟩ := dissipation_weak_lsc_and_zero_compat
    hw_meas hwLim_meas hw_nn hw_mono hw_lim
    (fun n ↦ hr_pos_ae.mono fun r hr ↦ by
      simp only [hr.le, ↓reduceIte]
      exact mul_pos (W.S.pos n r.1.1.1 hr.le _ _) (W.S.pos n r.1.1.1 hr.le _ _))
    (fun n ↦ hr_pos_ae.mono fun r hr ↦ by
      simp only [hr.le, ↓reduceIte]
      exact mul_pos (W.S.pos n r.1.1.1 hr.le _ _) (W.S.pos n r.1.1.1 hr.le _ _))
    haLim_meas hbLim_meas hw_post hw_pre (fun n ↦ (hdiss_dom n).1) (fun n ↦ (hdiss_dom n).2)
  refine ⟨?_, ?_⟩
  · filter_upwards [hzero_w, hS_ae] with r hzr hSr hBpos
    exact hzr (by dsimp only [wLim]; rwa [indicator_of_mem (show r ∈ S_good from hSr)])
  · have hcongr_ae : (fun r ↦ wLim r * (aLim r - bLim r) * Real.log (aLim r / bLim r)) =ᵐ[μBox]
        fun r ↦ boltzmannDissipIntegrand B (W.fSt r.1.1.1 r.1.1.2) (r.1.2, r.2) :=
      hS_ae.mono fun r hr ↦ by
        dsimp only [wLim, boltzmannDissipIntegrand, aLim, bLim]; rw [indicator_of_mem hr]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_w.congr hcongr_ae)
        (Eventually.of_forall fun r ↦ boltzmannDissipIntegrand_nonneg hB (W.fSt_nn _ _) _),
      ← integral_congr_ae hcongr_ae]
    exact ENNReal.ofReal_le_ofReal hle_w

/-- Exhaustion over spatial-density level sets `E_M` ($M \to \infty$) to obtain zero-product
compatibility and the sharp `4 * C` lintegral bound on `(Ioc 0 T ×ˢ B_Rx) × Ω_R × 𝕊^{d-1}`. -/
private lemma dissip_ball_lsc_and_zero_compat {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx R C : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hR : 0 < R)
    (hC : ∀ n, (∫ s in Set.Ioc (0 : ℝ) T, ∫ x : EuclideanSpace ℝ (Fin d),
      dampedEntropyDissipation B (W.S.idx n) (W.S.f n s x)) ≤ C) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
    let μBall : Measure (((ℝ × E) × (E × E)) × E) :=
      ((volume.restrict (Set.Ioc 0 T ×ˢ Metric.closedBall (0 : E) Rx)).prod
        ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
    (∀ᵐ r ∂μBall, ZeroProdCompat B (W.fSt r.1.1.1 r.1.1.2) (r.1.2, r.2)) ∧
    (∫⁻ r, ENNReal.ofReal (boltzmannDissipIntegrand B (W.fSt r.1.1.1 r.1.1.2) (r.1.2, r.2))
      ∂μBall) ≤ ENNReal.ofReal (4 * C) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_Rx : Set E := Metric.closedBall (0 : E) Rx
  let B_R : Set E := Metric.closedBall (0 : E) R
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  let D_tx : Set (ℝ × E) := Set.Ioc 0 T ×ˢ B_Rx
  have hD_meas : MeasurableSet D_tx := measurableSet_Ioc.prod measurableSet_closedBall
  have hmp := measurePreserving_slab_prodAssoc (d := d) T
  let e : (ℝ × E) × E ≃ᵐ ℝ × (E × E) := MeasurableEquiv.prodAssoc
  have hD_sub : D_tx ⊆ Set.Ioc 0 T ×ˢ (Set.univ : Set E) :=
    Set.prod_mono Subset.rfl (Set.subset_univ _)
  obtain ⟨φ₁, hφ₁, hρ_ae₁⟩ := exists_subseq_ae_tendsto_of_L1
    (fun n ↦ ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      ((W.weak_spacetime T hT).1 n)).integral_prod_left.mono_measure
      (Measure.restrict_mono hD_sub le_rfl))
    (((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (W.weak_spacetime T hT).2.1).integral_prod_left.mono_measure
      (Measure.restrict_mono hD_sub le_rfl))
    (weakBoltzmannLimit_tendsto_L1_spatialDensity hd hB W hT hRx)
  let W₁ : WeakBoltzmannLimit B f₀ := W.subseq hφ₁
  let Q0 := ℝ × (E × ((E × E) × E))
  let μ0 : Measure Q0 :=
    volume.prod (volume.prod ((volume.prod volume).prod (sphereSurfaceMeasure d)))
  let Dom0 : Set Q0 := Set.Ioc 0 T ×ˢ (B_Rx ×ˢ ((B_R ×ˢ B_R) ×ˢ Set.univ))
  have hDom0_fin : IsFiniteMeasure (μ0.restrict Dom0) := ⟨by
    rw [Measure.restrict_apply_univ]; dsimp only [μ0, Dom0]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top measure_closedBall_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top)
        (measure_lt_top _ _)))⟩
  have hden_int : ∀ n, Integrable (fun q : Q0 ↦ (dampedCollisionDenom (W₁.S.idx n)
      (W₁.S.f n q.1 q.2.1 q.2.2.1.1) (W₁.S.f n q.1 q.2.1 q.2.2.1.2)
      (W₁.S.f n q.1 q.2.1 (elasticPostVel q.2.2.1.1 q.2.2.1.2 q.2.2.2))
      (W₁.S.f n q.1 q.2.1 (elasticPostVelStar q.2.2.1.1 q.2.2.1.2 q.2.2.2)))⁻¹)
      (μ0.restrict Dom0) := fun n ↦ by
    let e2 : (ℝ × E) × ((E × E) × E) ≃ᵐ Q0 := MeasurableEquiv.prodAssoc
    have hmD : Measurable (fun q : Q0 ↦ dampedCollisionDenom (W₁.S.idx n)
        (W₁.S.f n q.1 q.2.1 q.2.2.1.1) (W₁.S.f n q.1 q.2.1 q.2.2.1.2)
        (W₁.S.f n q.1 q.2.1 (elasticPostVel q.2.2.1.1 q.2.2.1.2 q.2.2.2))
        (W₁.S.f n q.1 q.2.1 (elasticPostVelStar q.2.2.1.1 q.2.2.1.2 q.2.2.2))) := by
      rw [show (fun q : Q0 ↦ dampedCollisionDenom (W₁.S.idx n)
          (W₁.S.f n q.1 q.2.1 q.2.2.1.1) (W₁.S.f n q.1 q.2.1 q.2.2.1.2)
          (W₁.S.f n q.1 q.2.1 (elasticPostVel q.2.2.1.1 q.2.2.1.2 q.2.2.2))
          (W₁.S.f n q.1 q.2.1 (elasticPostVelStar q.2.2.1.1 q.2.2.1.2 q.2.2.2))) =
        (fun r : (ℝ × E) × ((E × E) × E) ↦ dampedCollisionDenom (W₁.S.idx n)
          (W₁.S.f n r.1.1 r.1.2 (elasticPostVel r.2.1.1 r.2.1.2 r.2.2))
          (W₁.S.f n r.1.1 r.1.2 (elasticPostVelStar r.2.1.1 r.2.1.2 r.2.2))
          (W₁.S.f n r.1.1 r.1.2 r.2.1.1) (W₁.S.f n r.1.1 r.1.2 r.2.1.2)) ∘ e2.symm from
        funext fun q ↦ dampedCollisionDenom_swap _ _ _ _ _]
      exact (measurable_dissip_joints hB.measurable (W₁.S.idx n) (W₁.S.meas n)).1.comp
        e2.symm.measurable
    refine (integrable_const (1 : ℝ)).mono' hmD.inv.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_closedBall.prod
        ((measurableSet_closedBall.prod measurableSet_closedBall).prod MeasurableSet.univ)))).mono
        fun q hq ↦ ?_)
    have hD1 := one_le_dampedCollisionDenom (W₁.S.idx n)
      (W₁.S.nonneg n hq.1.1.le q.2.1 (q.2.2.1.1)) (W₁.S.nonneg n hq.1.1.le q.2.1 (q.2.2.1.2))
      (W₁.S.nonneg n hq.1.1.le q.2.1 (elasticPostVel q.2.2.1.1 q.2.2.1.2 q.2.2.2))
      (W₁.S.nonneg n hq.1.1.le q.2.1 (elasticPostVelStar q.2.2.1.1 q.2.2.1.2 q.2.2.2))
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_le_one_of_one_le₀ hD1
  obtain ⟨φ₂, hφ₂, hDenom_ae₂⟩ := exists_subseq_ae_tendsto_of_L1 hden_int (integrable_const (1 : ℝ))
    (weakBoltzmannLimit_tendsto_L1_inv_dampedDenom W₁ hT hRx hR)
  let W₂ : WeakBoltzmannLimit B f₀ := W₁.subseq hφ₂
  have hproj : Continuous (fun p : (ℝ × E) × E ↦ (p.1.1, (p.1.2, p.2))) := by fun_prop
  let E_M : ℕ → Set (ℝ × E) := fun m ↦ D_tx ∩ ({z | (∫ v : E, W₂.fSt z.1 z.2 v) ≤ (m : ℝ)} ∩
    ⋂ k : ℕ, {z | (∫ v : E, W₂.S.f k z.1 z.2 v) ≤ (m : ℝ)})
  have hEM_meas : ∀ m, MeasurableSet (E_M m) := fun m ↦ by
    have hsm_st : StronglyMeasurable (Function.uncurry fun (z : ℝ × E) (v : E) ↦
        W₂.fSt z.1 z.2 v) := (W₂.fSt_meas.comp hproj.measurable).stronglyMeasurable
    have hsm_n : ∀ k, StronglyMeasurable (Function.uncurry fun (z : ℝ × E) (v : E) ↦
        W₂.S.f k z.1 z.2 v) := fun k ↦ ((W₂.S.meas k).comp hproj.measurable).stronglyMeasurable
    exact hD_meas.inter
      ((measurableSet_le hsm_st.integral_prod_right.measurable measurable_const).inter
        (MeasurableSet.iInter fun k ↦ measurableSet_le
          (hsm_n k).integral_prod_right.measurable measurable_const))
  have hEM_mono : Monotone E_M := fun m₁ m₂ h12 _ hz ↦ by
    have hcast : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr h12
    exact ⟨hz.1, hz.2.1.trans hcast,
      Set.mem_iInter.mpr fun k ↦ (Set.mem_iInter.mp hz.2.2 k).trans hcast⟩
  have hEM_union_ae : ∀ᵐ z : ℝ × E ∂volume.restrict D_tx, z ∈ ⋃ m : ℕ, E_M m := by
    filter_upwards [ae_restrict_mem hD_meas,
      hρ_ae₁.mono fun _ hz ↦ hz.comp hφ₂.tendsto_atTop] with z hz hlim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    let L : ℝ := ∫ v : E, W₂.fSt z.1 z.2 v
    obtain ⟨m, hm⟩ := exists_nat_ge (max (L + 1) ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun k ↦ ∫ v : E, W₂.S.f k z.1 z.2 v)))
    have hLm : L + 1 ≤ (m : ℝ) := (le_max_left _ _).trans hm
    refine Set.mem_iUnion.mpr ⟨m, hz, (by linarith : L ≤ (m : ℝ)), Set.mem_iInter.mpr fun k ↦ ?_⟩
    rcases le_or_gt N k with hge | hlt
    · have hk : dist (∫ v : E, W₂.S.f k z.1 z.2 v) L < 1 := hN k hge
      rw [Real.dist_eq] at hk
      exact (by linarith [(abs_lt.mp hk).2] : (∫ v : E, W₂.S.f k z.1 z.2 v) ≤ L + 1).trans hLm
    · exact ((Finset.le_sup' (fun j ↦ ∫ v : E, W₂.S.f j z.1 z.2 v)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))).trans (le_max_right _ _)).trans hm
  let μBall : Measure (((ℝ × E) × (E × E)) × E) :=
    ((volume.restrict D_tx).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
  let G_m : ℕ → Set (((ℝ × E) × (E × E)) × E) := fun m ↦ (E_M m ×ˢ Set.univ) ×ˢ Set.univ
  have hGm_rest : ∀ m, μBall.restrict (G_m m) =
      ((volume.restrict (E_M m)).prod ((volume.prod volume).restrict Ω)).prod
        (sphereSurfaceMeasure d) := fun m ↦ by
    dsimp only [μBall, G_m]
    rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict,
      Measure.restrict_univ, Measure.restrict_restrict_of_subset Set.inter_subset_left]
  have hstep := fun m : ℕ ↦ dissip_goodSet_lsc_and_zero_compat hd hB W₂ hT hRx hR
    (Nat.cast_nonneg m) (fun n ↦ hC (φ₁ (φ₂ n))) hDenom_ae₂ (hEM_meas m) Set.inter_subset_left
    (fun k z hz ↦ Set.mem_iInter.mp hz.2.2 k) (fun z hz ↦ hz.2.1)
  refine ae_and_lintegral_le_of_exhaustion (G := G_m)
    (fun m ↦ ((hEM_meas m).prod MeasurableSet.univ).prod MeasurableSet.univ)
    (fun m₁ m₂ h12 r hr ↦ ⟨⟨hEM_mono h12 hr.1.1, trivial⟩, trivial⟩)
    ((Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae hEM_union_ae)).mono fun r hr ↦ by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hr
      exact Set.mem_iUnion.mpr ⟨m, ⟨hm, trivial⟩, trivial⟩)
    (ENNReal.continuous_ofReal.measurable.comp
      ((measurable_dissip_joints hB.measurable 0 W.fSt_meas).2.2.comp
        (MeasurableEquiv.prodAssoc : ((ℝ × E) × (E × E)) × E ≃ᵐ
          (ℝ × E) × ((E × E) × E)).measurable))
    (fun m ↦ hGm_rest m ▸ (hstep m).1) (fun m ↦ hGm_rest m ▸ (hstep m).2)

end BoxDissipationLSC

/-! ### Section 3: Slab and Global Entropy Dissipation Lower Semicontinuity -/

section SlabAndGlobalDissipation

/-- Slab-level entropy dissipation weak lower semicontinuity, zero-product compatibility, and
inner dissipation integrability on $(0, T] \times \mathbb{R}^d$ under any uniform approximation
bound `C`. -/
theorem weakBoltzmannLimit_dissip_slab_le {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T C : ℝ} (hT : 0 < T)
    (hC : ∀ n, (∫ s in Set.Ioc (0 : ℝ) T, ∫ x : EuclideanSpace ℝ (Fin d),
      dampedEntropyDissipation B (W.S.idx n) (W.S.f n s x)) ≤ C) :
    (∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) T), ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 →
          (W.fSt s x (elasticPostVel q.1.1 q.1.2 q.2) *
              W.fSt s x (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
            W.fSt s x q.1.1 * W.fSt s x q.1.2 = 0)) ∧
    (∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) T), ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        B (q.1.1 - q.1.2) q.2 *
          (W.fSt s x (elasticPostVel q.1.1 q.1.2 q.2) *
              W.fSt s x (elasticPostVelStar q.1.1 q.1.2 q.2) -
            W.fSt s x q.1.1 * W.fSt s x q.1.2) *
          Real.log ((W.fSt s x (elasticPostVel q.1.1 q.1.2 q.2) *
              W.fSt s x (elasticPostVelStar q.1.1 q.1.2 q.2)) /
            (W.fSt s x q.1.1 * W.fSt s x q.1.2)))
        ((volume.prod volume).prod (sphereSurfaceMeasure d))) ∧
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      boltzmannEntropyDissipation B (W.fSt q.1 q.2)) (Set.Ioc 0 T ×ˢ Set.univ) volume ∧
    (∫ s in Set.Ioc (0 : ℝ) T, phaseBoltzmannEntropyDissipation B (W.fSt s)) ≤ C := by
  let E := EuclideanSpace ℝ (Fin d)
  let μtx : Measure (ℝ × E) := volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))
  let μcoll : Measure ((E × E) × E) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  let μSlab4 : Measure (((ℝ × E) × (E × E)) × E) :=
    (μtx.prod (volume.prod volume)).prod (sphereSurfaceMeasure d)
  let G : ℕ → Set (((ℝ × E) × (E × E)) × E) := fun k ↦
    ((Set.Ioc 0 T ×ˢ Metric.closedBall (0 : E) ((k : ℝ) + 1)) ×ˢ
      {p : E × E | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ ((k : ℝ) + 1) ^ 2}) ×ˢ Set.univ
  have hG_rest : ∀ k, μSlab4.restrict (G k) =
      ((volume.restrict (Set.Ioc 0 T ×ˢ Metric.closedBall (0 : E) ((k : ℝ) + 1))).prod
        ((volume.prod volume).restrict
          {p : E × E | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ ((k : ℝ) + 1) ^ 2})).prod
        (sphereSurfaceMeasure d) := fun k ↦ by
    dsimp only [μSlab4, μtx, G]
    rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict,
      Measure.restrict_restrict_of_subset (Set.prod_mono Subset.rfl (Set.subset_univ _))]
  let e1 : ((ℝ × E) × (E × E)) × E ≃ᵐ (ℝ × E) × ((E × E) × E) := MeasurableEquiv.prodAssoc
  have hD_meas := (measurable_dissip_joints hB.measurable 0 W.fSt_meas).2.2
  have hstep := fun k : ℕ ↦ dissip_ball_lsc_and_zero_compat hd hB W hT
    (by positivity : 0 < (k : ℝ) + 1) (by positivity : 0 < (k : ℝ) + 1) hC
  obtain ⟨hzero4, hlint4⟩ := ae_and_lintegral_le_of_exhaustion (G := G)
    (fun _ ↦ ((measurableSet_Ioc.prod measurableSet_closedBall).prod
      (measurableSet_le ((continuous_norm.pow 2).comp continuous_fst |>.add
        ((continuous_norm.pow 2).comp continuous_snd)).measurable measurable_const)).prod
      MeasurableSet.univ)
    (fun k₁ k₂ h12 r hr ↦ by
      have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h12 1
      refine ⟨⟨⟨hr.1.1.1, Metric.closedBall_subset_closedBall hk hr.1.1.2⟩, ?_⟩, trivial⟩
      exact (show ‖r.1.2.1‖ ^ 2 + ‖r.1.2.2‖ ^ 2 ≤ ((k₁ : ℝ) + 1) ^ 2 from hr.1.2).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) k₁]))
    ((Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)))).mono fun r hr ↦ by
      obtain ⟨k, hk⟩ := exists_nat_ge (max ‖r.1.1.2‖ (‖r.1.2.1‖ + ‖r.1.2.2‖))
      refine Set.mem_iUnion.mpr ⟨k, ⟨⟨hr.1, by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [le_max_left ‖r.1.1.2‖ (‖r.1.2.1‖ + ‖r.1.2.2‖)]⟩, by
        change ‖r.1.2.1‖ ^ 2 + ‖r.1.2.2‖ ^ 2 ≤ ((k : ℝ) + 1) ^ 2
        have := le_max_right ‖r.1.1.2‖ (‖r.1.2.1‖ + ‖r.1.2.2‖)
        nlinarith [norm_nonneg r.1.2.1, norm_nonneg r.1.2.2]⟩, trivial⟩)
    (ENNReal.continuous_ofReal.measurable.comp (hD_meas.comp e1.measurable))
    (fun k ↦ hG_rest k ▸ (hstep k).1) (fun k ↦ hG_rest k ▸ (hstep k).2)
  have he1_mp : MeasurePreserving e1 μSlab4 (μtx.prod μcoll) := measurePreserving_prodAssoc _ _ _
  have hC_nn : 0 ≤ C := (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
    integral_nonneg fun x ↦ dampedEntropyDissipation_nonneg hB.nonneg (W.S.idx 0)
      (W.S.pos 0 s hs.1.le x)).trans (hC 0)
  obtain ⟨hD_int_slab, hD_le_4C⟩ := integrable_and_le_of_lintegral_ofReal (by linarith : 0 ≤ 4 * C)
    hD_meas.aestronglyMeasurable
    (Eventually.of_forall fun r ↦ boltzmannDissipIntegrand_nonneg hB (W.fSt_nn _ _) _)
    (by rwa [← he1_mp.lintegral_comp_emb e1.measurableEmbedding])
  have hμtx_eq : μtx = (volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume := by
    dsimp only [μtx]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hinner_z : ∀ᵐ z : ℝ × E ∂μtx,
      Integrable (boltzmannDissipIntegrand B (W.fSt z.1 z.2)) μcoll := hD_int_slab.prod_right_ae
  have hdiss_eq_z : ∀ᵐ z : ℝ × E ∂μtx,
      boltzmannEntropyDissipation B (W.fSt z.1 z.2) =
        (1 / 4 : ℝ) * ∫ q, boltzmannDissipIntegrand B (W.fSt z.1 z.2) q ∂μcoll :=
    hinner_z.mono fun z hz ↦ by
      rw [boltzmannEntropyDissipation_def, Measure.volume_eq_prod]
      congr 1; exact (integral_prod _ hz).symm
  have hdiss_int_tx : Integrable (fun z : ℝ × E ↦
      boltzmannEntropyDissipation B (W.fSt z.1 z.2)) μtx :=
    (hD_int_slab.integral_prod_left.const_mul (1 / 4 : ℝ)).congr (hdiss_eq_z.mono fun _ h ↦ h.symm)
  refine ⟨Measure.ae_ae_of_ae_prod (hμtx_eq ▸ Measure.ae_ae_of_ae_prod
      (he1_mp.symm.quasiMeasurePreserving.ae hzero4)),
    Measure.ae_ae_of_ae_prod (hμtx_eq ▸ hinner_z), hdiss_int_tx, ?_⟩
  have hprod_d : Integrable (fun z : ℝ × E ↦ boltzmannEntropyDissipation B (W.fSt z.1 z.2))
      ((volume.restrict (Set.Ioc 0 T)).prod volume) := hμtx_eq ▸ hdiss_int_tx
  calc (∫ s in Set.Ioc (0 : ℝ) T, phaseBoltzmannEntropyDissipation B (W.fSt s))
      = ∫ z : ℝ × E, boltzmannEntropyDissipation B (W.fSt z.1 z.2) ∂μtx := by
          simp_rw [phaseBoltzmannEntropyDissipation_def]; rw [hμtx_eq, ← integral_prod _ hprod_d]
    _ = (1 / 4 : ℝ) * ∫ r, boltzmannDissipIntegrand B (W.fSt r.1.1 r.1.2) r.2
          ∂(μtx.prod μcoll) := by
          rw [integral_congr_ae hdiss_eq_z, integral_const_mul, integral_prod _ hD_int_slab]
    _ ≤ C := by linarith

/-- Global $(0, \infty)$ entropy dissipation finiteness, local slab integrability, a.e. inner
integrability, and a.e. zero-product compatibility for `W.fSt`. -/
theorem weakBoltzmannLimit_dissip_global {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 →
          (W.fSt s x (elasticPostVel q.1.1 q.1.2 q.2) *
              W.fSt s x (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
            W.fSt s x q.1.1 * W.fSt s x q.1.2 = 0)) ∧
    (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        B (q.1.1 - q.1.2) q.2 *
          (W.fSt s x (elasticPostVel q.1.1 q.1.2 q.2) *
              W.fSt s x (elasticPostVelStar q.1.1 q.1.2 q.2) -
            W.fSt s x q.1.1 * W.fSt s x q.1.2) *
          Real.log ((W.fSt s x (elasticPostVel q.1.1 q.1.2 q.2) *
              W.fSt s x (elasticPostVelStar q.1.1 q.1.2 q.2)) /
            (W.fSt s x q.1.1 * W.fSt s x q.1.2)))
        ((volume.prod volume).prod (sphereSurfaceMeasure d))) ∧
    (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        boltzmannEntropyDissipation B (W.fSt s x)) volume) ∧
    (∀ T : ℝ, 0 < T → IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      boltzmannEntropyDissipation B (W.fSt q.1 q.2)) (Set.Ioc 0 T ×ˢ Set.univ) volume) ∧
    IntegrableOn (fun s ↦ phaseBoltzmannEntropyDissipation B (W.fSt s)) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ s in Set.Ioi (0 : ℝ), phaseBoltzmannEntropyDissipation B (W.fSt s)) ≤ W.S.cD := by
  let E := EuclideanSpace ℝ (Fin d)
  have hslab : ∀ T : ℝ, 0 < T → _ := fun T hT ↦
    weakBoltzmannLimit_dissip_slab_le hd hB W hT (C := W.S.cD) (fun n ↦ W.S.dissip_le n T hT.le)
  let G : ℕ → Set ℝ := fun m ↦ Set.Ioc (0 : ℝ) ((m : ℝ) + 1)
  have hG_mono : Monotone G := fun m₁ m₂ h12 s hs ↦
    ⟨hs.1, hs.2.trans (by exact_mod_cast Nat.add_le_add_right h12 1)⟩
  have hcov_eq : Set.Ioi (0 : ℝ) = ⋃ m : ℕ, G m := Set.Subset.antisymm
    (fun s hs ↦ by obtain ⟨m, hm⟩ := exists_nat_ge s; exact Set.mem_iUnion.mpr ⟨m, hs, by linarith⟩)
    (Set.iUnion_subset fun _ _ hs ↦ hs.1)
  have hG_cov : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioi 0), s ∈ ⋃ m : ℕ, G m :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hcov_eq ▸ hs
  have hG_rest : ∀ m, (volume.restrict (Set.Ioi (0 : ℝ))).restrict (G m) = volume.restrict (G m) :=
    fun _ ↦ Measure.restrict_restrict_of_subset fun _ hs ↦ hs.1
  have hae_lift : ∀ {P : ℝ → Prop}, (∀ m : ℕ, ∀ᵐ s ∂volume.restrict (G m), P s) →
      ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), P s := fun hP ↦
    (ae_and_lintegral_le_of_exhaustion (G := G) (F := fun _ ↦ 0) (c := 0)
      (fun _ ↦ measurableSet_Ioc) hG_mono hG_cov measurable_const
      (fun m ↦ hG_rest m ▸ hP m) (fun _ ↦ by simp)).1
  have hD_slab : ∀ m : ℕ, IntegrableOn
      (fun s ↦ phaseBoltzmannEntropyDissipation B (W.fSt s)) (G m) volume := fun m ↦ by
    have hi := (hslab ((m : ℝ) + 1) (by positivity)).2.2.1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi
    rw [IntegrableOn, show (fun s ↦ phaseBoltzmannEntropyDissipation B (W.fSt s)) =
      fun s ↦ ∫ x : E, boltzmannEntropyDissipation B (W.fSt s x) from
      funext fun _ ↦ phaseBoltzmannEntropyDissipation_def _ _]
    exact hi.integral_prod_left
  have hD_nn : ∀ s : ℝ, 0 ≤ phaseBoltzmannEntropyDissipation B (W.fSt s) := fun s ↦ by
    rw [phaseBoltzmannEntropyDissipation_def]
    exact integral_nonneg fun x ↦ boltzmannEntropyDissipation_nonneg' hB (W.fSt_nn s x)
  have hD_aesm : AEStronglyMeasurable (fun s ↦ phaseBoltzmannEntropyDissipation B (W.fSt s))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [hcov_eq]
    exact aestronglyMeasurable_iUnion_iff.mpr fun m ↦ (hD_slab m).aestronglyMeasurable
  let g0 : ℝ → ℝ := hD_aesm.mk (fun s ↦ phaseBoltzmannEntropyDissipation B (W.fSt s))
  have hlint_g0 : (∫⁻ s, ENNReal.ofReal (g0 s) ∂volume.restrict (Set.Ioi (0 : ℝ))) ≤
      ENNReal.ofReal W.S.cD :=
    (ae_and_lintegral_le_of_exhaustion (G := G) (P := fun _ ↦ True) (fun _ ↦ measurableSet_Ioc)
      hG_mono hG_cov
      (ENNReal.continuous_ofReal.measurable.comp hD_aesm.stronglyMeasurable_mk.measurable)
      (fun _ ↦ Eventually.of_forall fun _ ↦ trivial) fun m ↦ by
        rw [hG_rest m]
        change (∫⁻ s in G m, ENNReal.ofReal (g0 s)) ≤ ENNReal.ofReal W.S.cD
        rw [← lintegral_congr_ae
            ((ae_of_measure_le (Measure.restrict_mono (s := G m) (s' := Set.Ioi 0)
              (fun _ hs ↦ hs.1) le_rfl) hD_aesm.ae_eq_mk).mono fun s hs ↦
              show ENNReal.ofReal (phaseBoltzmannEntropyDissipation B (W.fSt s)) =
                ENNReal.ofReal (g0 s) by dsimp only at hs; rw [hs]),
          ← ofReal_integral_eq_lintegral_ofReal (hD_slab m) (Eventually.of_forall hD_nn)]
        exact ENNReal.ofReal_le_ofReal (hslab ((m : ℝ) + 1) (by positivity)).2.2.2).2
  obtain ⟨hD_int_Ioi, hD_le_cD⟩ := integrable_and_le_of_lintegral_ofReal W.S.hcD hD_aesm
    (Eventually.of_forall hD_nn) (by
      rwa [lintegral_congr_ae (hD_aesm.ae_eq_mk.mono fun s hs ↦
        show ENNReal.ofReal (phaseBoltzmannEntropyDissipation B (W.fSt s)) =
          ENNReal.ofReal (g0 s) by dsimp only at hs; rw [hs])])
  exact ⟨hae_lift fun m ↦ (hslab ((m : ℝ) + 1) (by positivity)).1,
    hae_lift fun m ↦ (hslab ((m : ℝ) + 1) (by positivity)).2.1,
    hae_lift fun m ↦ by
      have hi := (hslab ((m : ℝ) + 1) (by positivity)).2.2.1
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_univ] at hi
      exact hi.prod_right_ae,
    fun T hT ↦ (hslab T hT).2.2.1, hD_int_Ioi, hD_le_cD⟩

end SlabAndGlobalDissipation

/-! ### Section 4: Sharp Global $H$-Inequality and Local Renormalized Collision Integrability -/

section HInequalityAndRenormIntegrability

/-- Transfer a.e. spatial dissipation integrability, a.e. inner dissipation integrability, a.e.
zero-product compatibility, and `phaseBoltzmannEntropyDissipation` equality from `W.fSt` to the
all-times slices `W.fT`. -/
theorem weakBoltzmannLimit_dissip_fT {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        boltzmannEntropyDissipation B (W.fT s x)) volume) ∧
    (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        B (q.1.1 - q.1.2) q.2 *
          (W.fT s x (elasticPostVel q.1.1 q.1.2 q.2) *
              W.fT s x (elasticPostVelStar q.1.1 q.1.2 q.2) -
            W.fT s x q.1.1 * W.fT s x q.1.2) *
          Real.log ((W.fT s x (elasticPostVel q.1.1 q.1.2 q.2) *
              W.fT s x (elasticPostVelStar q.1.1 q.1.2 q.2)) /
            (W.fT s x q.1.1 * W.fT s x q.1.2)))
        ((volume.prod volume).prod (sphereSurfaceMeasure d))) ∧
    (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 →
          (W.fT s x (elasticPostVel q.1.1 q.1.2 q.2) *
              W.fT s x (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
            W.fT s x q.1.1 * W.fT s x q.1.2 = 0)) ∧
    (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
      phaseBoltzmannEntropyDissipation B (W.fT s) =
        phaseBoltzmannEntropyDissipation B (W.fSt s)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hzero_st, hinner_st, hsp_st, _, _, _⟩ := weakBoltzmannLimit_dissip_global hd hB W
  have hslice : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioi 0),
      ∀ᵐ x : E, W.fT s x =ᵐ[volume] W.fSt s x := W.ae_eq_spacetime.mono fun s hs ↦
    Measure.ae_ae_of_ae_prod (p := fun p : E × E ↦ W.fT s p.1 p.2 = W.fSt s p.1 p.2)
      (by rwa [← Measure.volume_eq_prod])
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hsp_st, hslice] with s hsp hsx
    exact hsp.congr (hsx.mono fun _ hx ↦ (boltzmannDissip_congr_ae (B := B) hx).2.symm)
  · filter_upwards [hinner_st, hslice] with s hsi hsx
    filter_upwards [hsi, hsx] with _ hxi hxeq
    exact hxi.congr ((boltzmannDissip_congr_ae (B := B) hxeq).1.mono fun _ ⟨e1, e2, e3, e4⟩ ↦ by
      dsimp only; rw [e1, e2, e3, e4])
  · filter_upwards [hzero_st, hslice] with s hsz hsx
    filter_upwards [hsz, hsx] with _ hzx hxeq
    filter_upwards [hzx, (boltzmannDissip_congr_ae (B := B) hxeq).1] with _ hzq ⟨e1, e2, e3, e4⟩
    intro hBpos; rw [e1, e2, e3, e4]; exact hzq hBpos
  · filter_upwards [hslice] with s hsx
    rw [phaseBoltzmannEntropyDissipation_def, phaseBoltzmannEntropyDissipation_def]
    exact integral_congr_ae (hsx.mono fun _ hx ↦ (boltzmannDissip_congr_ae (B := B) hx).2)

/-- Sharp global Boltzmann $H$-inequality for the all-times limit slices `W.fT t` at every
$t \ge 0$, together with nonnegativity and local integrability of the phase-space entropy
dissipation. -/
theorem weakBoltzmannLimit_H_inequality {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ phaseBoltzmannEntropyDissipation B (W.fT t) ∧
    IntegrableOn (fun s ↦ phaseBoltzmannEntropyDissipation B (W.fT s)) (Set.Ioc 0 t) volume ∧
    phaseBoltzmannHFunctional (W.fT t) +
        (∫ s in Set.Ioc (0 : ℝ) t, phaseBoltzmannEntropyDissipation B (W.fT s)) ≤
      phaseBoltzmannHFunctional f₀ := by
  obtain ⟨_, _, _, _, hD_Ioi, _⟩ := weakBoltzmannLimit_dissip_global hd hB W
  obtain ⟨_, _, _, hD_eq_ae⟩ := weakBoltzmannLimit_dissip_fT hd hB W
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioi (0 : ℝ) := fun _ hs ↦ hs.1
  have hEq_Ioc : (fun s ↦ phaseBoltzmannEntropyDissipation B (W.fSt s)) =ᵐ[volume.restrict
      (Set.Ioc (0 : ℝ) t)] fun s ↦ phaseBoltzmannEntropyDissipation B (W.fT s) :=
    (ae_of_measure_le (Measure.restrict_mono hsub le_rfl) hD_eq_ae).mono fun _ h ↦ h.symm
  refine ⟨by rw [phaseBoltzmannEntropyDissipation_def]
             exact integral_nonneg fun x ↦ boltzmannEntropyDissipation_nonneg' hB (W.fT_nn t ht x),
    (hD_Ioi.mono_set hsub).congr hEq_Ioc, ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero]
    simpa only [add_zero] using W.H_dissip_le 0 le_rfl 0 (Eventually.of_forall fun _ ↦ by simp)
  · rw [← integral_congr_ae hEq_Ioc]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop,
        (∫ s in Set.Ioc (0 : ℝ) t, phaseBoltzmannEntropyDissipation B (W.fSt s)) - ε ≤
          ∫ s in Set.Ioc (0 : ℝ) t, ∫ x : EuclideanSpace ℝ (Fin d),
            dampedEntropyDissipation B (W.S.idx n) (W.S.f n s x) := by
      by_contra hnot
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop (show ∃ᶠ n in atTop,
        (∫ s in Set.Ioc (0 : ℝ) t, ∫ x : EuclideanSpace ℝ (Fin d),
          dampedEntropyDissipation B (W.S.idx n) (W.S.f n s x)) <
        (∫ s in Set.Ioc (0 : ℝ) t, phaseBoltzmannEntropyDissipation B (W.fSt s)) - ε from
        fun h ↦ hnot (h.mono fun _ hn ↦ le_of_not_gt hn))
      have hle : (∫ s in Set.Ioc (0 : ℝ) t, phaseBoltzmannEntropyDissipation B (W.fSt s)) ≤
          (∫ s in Set.Ioc (0 : ℝ) t, phaseBoltzmannEntropyDissipation B (W.fSt s)) - ε :=
        (weakBoltzmannLimit_dissip_slab_le hd hB (W.subseq hφ_mono) ht_pos
          (C := (∫ s in Set.Ioc (0 : ℝ) t, phaseBoltzmannEntropyDissipation B (W.fSt s)) - ε)
          (fun n ↦ (hφ_lt n).le)).2.2.2
      linarith
    have h := W.H_dissip_le t ht_pos.le
      ((∫ s in Set.Ioc (0 : ℝ) t, phaseBoltzmannEntropyDissipation B (W.fSt s)) - ε) hev
    linarith

/-- For any weak $L^1$ Boltzmann limit `W : WeakBoltzmannLimit B f₀` in dimension $d \ge 1$, the
unregularized gain and loss collision inner integrands of `W.fSt` are a.e. integrable and the
renormalized operators $Q^\pm(f_{\mathrm{st}}, f_{\mathrm{st}}) / (1 + f_{\mathrm{st}})$ are
locally integrable on $(0, \infty) \times \mathbb{R}^{2d}$. -/
theorem weakBoltzmannLimit_gain_loss_local_integrable {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    (∀ᵐ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Integrable (boltzmannGainInnerIntegrand B (W.fSt q.1 q.2.1) q.2.2)
        (volume.prod (sphereSurfaceMeasure d))) ∧
    (∀ᵐ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Integrable (boltzmannLossInnerIntegrand B (W.fSt q.1 q.2.1) q.2.2) volume) ∧
    LocallyIntegrableOn
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 / (1 + W.fSt q.1 q.2.1 q.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
    LocallyIntegrableOn
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        boltzmannLossOp B (W.fSt q.1 q.2.1) q.2.2 / (1 + W.fSt q.1 q.2.1 q.2.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hzero, hinner, _, hdiss_intOn, _, _⟩ := weakBoltzmannLimit_dissip_global hd hB W
  refine boltzmann_gain_loss_local_integrable_of_dissip (C₀ := W.S.C₀) hB W.fSt_meas W.fSt_nn ?_
    hdiss_intOn hinner hzero
  filter_upwards [ae_restrict_mem measurableSet_Ioi, W.ae_eq_spacetime] with t ht hEq
  obtain ⟨hmi, hmle⟩ := W.moment_le t ht.le
  have hcongr : (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2) =ᵐ[volume]
      fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * W.fSt t p.1 p.2 :=
    hEq.mono fun _ hp ↦ by dsimp only at hp ⊢; rw [hp]
  have hle_pt : ∀ p : E × E, (1 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2 ≤
      (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2 := fun p ↦
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖p.1 - t • p.2‖]) (W.fT_nn t ht.le p.1 p.2)
  have hiT : Integrable (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2) volume :=
    hmi.mono' ((measurable_const.add ((continuous_norm.pow 2).comp
      continuous_snd).measurable).mul (W.fT_meas t ht.le)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (W.fT_nn t ht.le p.1 p.2))]
        exact hle_pt p)
  refine ⟨hiT.congr hcongr, ?_⟩
  rw [← integral_congr_ae hcongr]; exact (integral_mono hiT hmi hle_pt).trans hmle

end HInequalityAndRenormIntegrability

end MeasureTheory
