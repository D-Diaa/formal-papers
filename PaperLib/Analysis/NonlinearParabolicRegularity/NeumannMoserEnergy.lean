module

public import PaperLib.Analysis.NonlinearParabolicRegularity.WeakParabolicEq
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Energy Inequalities for Weak Damped Parabolic Neumann Solutions

Derives the De Giorgi–Moser truncation energy inequalities for any weak damped homogeneous Neumann
solution `u` of `κ ∂_t u - Δ u + β u = F` (`β ≥ 0`) on a smooth bounded domain `Ω ⊂ ℝ^N`:

* `truncation_energy_inequalities`: for every level `k ≥ 0` with `u₀ ≤ k` a.e. on `Ω`,
  1. `ess sup_{t ∈ (0, T)} (κ / 2) ∫_Ω ((u(·, t) - k)⁺)² ≤ ∫_{Q_T} |F| (u - k)⁺`, and
  2. `∫_0^T ‖∇((u(·, t) - k)⁺)‖_{L²(Ω)}² dt ≤ ∫_{Q_T} |F| (u - k)⁺`.

The proof tests the forward Steklov average equation against `Φ(u_h)`, passes `h → 0⁺` along a
common a.e.-convergent subsequence using the initial convex energy bound on `(0, h)` and Fatou's
lemma on the gradient energy, and passes `m → ∞` on the smooth truncations `truncPhi k m`.

## Main declarations

* `TauCeti.PDE.truncation_energy_inequalities`: De Giorgi–Moser truncation energy inequalities
  (uniform-in-time `L²` bound and integrated `H¹` gradient energy bound) for weak damped
  homogeneous Neumann parabolic solutions.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

public section
noncomputable section
namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev

private lemma tendstoInMeasure_of_tendsto_L2_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℕ → ℝ → E} {g : ℝ → E}
    (hmem : ∀ k, MemLp (fun t ↦ f k t - g t) 2 μ)
    (hL2 : Tendsto (fun k ↦ ∫ t, ‖f k t - g t‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g := by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top two_ne_zero ENNReal.ofNat_ne_top ?_
  have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 : ℝ)⁻¹) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by norm_num))
  have hsqrt : Tendsto (fun k ↦ ENNReal.ofReal
      ((∫ t, ‖f k t - g t‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
      ENNReal.ofReal_zero] using (hcont.tendsto 0).comp hL2
  refine hsqrt.congr fun k ↦ ?_
  have hnorm := (hmem k).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at hnorm
  change _ = eLpNorm (fun t ↦ f k t - g t) 2 μ
  rw [hnorm]
  congr 2
  exact integral_congr_ae (.of_forall fun t ↦ (Real.rpow_two _).symm)

private lemma tendsto_truncDeriv_grad_W1p {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {k : ℝ} (hk : 0 ≤ k)
    (w : TauCeti.W1p volume Ω 2) :
    Tendsto (fun m : ℕ ↦ ∫ x in ↑Ω,
        truncDeriv k m (TauCeti.W1p.value w x) * ‖TauCeti.W1p.gradient w x‖ ^ 2)
      atTop
      (𝓝 (‖TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk w)‖ ^ 2)) := by
  let gw := TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk w)
  have hGgrad_eq : ‖gw‖ ^ 2 = ∫ x in ↑Ω,
      ‖({x | k < TauCeti.W1p.value w x}.indicator (TauCeti.W1p.gradient w) x)‖ ^ 2 := by
    have hsq : ‖gw‖ ^ 2 = ∫ x in ↑Ω, ‖gw x‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) gw gw
    rw [hsq]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk w] with x hx
    rw [hx]
  rw [show ‖TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk w)‖ ^ 2 =
      ‖gw‖ ^ 2 from rfl, hGgrad_eq]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2)
    (fun m ↦ ((continuous_truncDeriv k m).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.value w))).mul
      ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)).norm.pow 2))
    (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq
    (fun m ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (truncDeriv_nonneg k m _),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (truncDeriv_le_one k m _))
    (.of_forall fun x ↦ ?_)
  by_cases hgt : k < TauCeti.W1p.value w x
  · rw [indicator_of_mem (show x ∈ {x | k < TauCeti.W1p.value w x} from hgt)]
    simpa only [one_mul] using (tendsto_truncDeriv_of_gt k hgt).mul_const
      (‖TauCeti.W1p.gradient w x‖ ^ 2)
  · have hle : TauCeti.W1p.value w x ≤ k := not_lt.mp hgt
    rw [indicator_of_notMem (show x ∉ {x | k < TauCeti.W1p.value w x} from hgt),
      norm_zero, zero_pow two_ne_zero]
    exact tendsto_const_nhds.congr fun m ↦ by rw [truncDeriv_eq_zero_of_le k m hle, zero_mul]

private lemma norm_gradient_contDiffComp_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : ℝ → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_zero : Φ 0 = 0)
    {L : ℝ} (hL : 0 ≤ L) (hΦ'_bdd : ∀ r, |deriv Φ r| ≤ L)
    (hLnn : ∀ r : ℝ, ‖deriv Φ r‖₊ ≤ ⟨L, hL⟩)
    (w : TauCeti.W1p volume Ω 2) :
    ‖TauCeti.W1p.gradient (TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hΦ_cd hLnn hΦ_zero w)‖ ≤
      L * ‖TauCeti.W1p.gradient w‖ := by
  let gv := TauCeti.W1p.gradient
    (TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hΦ_cd hLnn hΦ_zero w)
  let gw := TauCeti.W1p.gradient w
  have hsq : ‖gv‖ ^ 2 ≤ (L * ‖gw‖) ^ 2 := by
    have h1 : ‖gv‖ ^ 2 = ∫ x in ↑Ω, ‖gv x‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) gv gv
    have h2 : ‖gw‖ ^ 2 = ∫ x in ↑Ω, ‖gw x‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) gw gw
    rw [h1, mul_pow, h2, ← integral_const_mul]
    refine integral_mono_ae (Lp.memLp gv).norm.integrable_sq
      ((Lp.memLp gw).norm.integrable_sq.const_mul (L ^ 2)) ?_
    filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hΦ_cd hLnn hΦ_zero w]
      with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hΦ'_bdd _) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hL (norm_nonneg _))

private lemma mul_sub_add_three_eq_zero {h κ a1 a2 b1 b2 c1 c2 A B C : ℝ}
    (heq1 : κ * a1 + b1 + c1 = 0) (heq2 : κ * a2 + b2 + c2 = 0)
    (hA : h⁻¹ * (κ * (a1 - a2)) = κ * A)
    (hB : h⁻¹ * (b1 - b2) = B) (hC : h⁻¹ * (c1 - c2) = C) :
    κ * A + B + C = 0 := by
  have h0 : h⁻¹ * ((κ * a1 + b1 + c1) - (κ * a2 + b2 + c2)) = 0 := by
    rw [heq1, heq2, sub_self, mul_zero]
  linarith only [h0, hA, hB, hC]

private lemma add_three_eq_zero_of_split {s a1 a2 a3 b1 b3 : ℝ}
    (hs0 : s = 0) (hsp1 : s = (a1 + a2) + a3) (h1 : a1 = b1) (h3 : a3 = b3) :
    b1 + a2 + b3 = 0 := by
  rw [← h1, ← h3, ← hsp1, hs0]

private lemma hinv_sub_inner_gradient {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {h : ℝ}
    {w1 w2 w3 v : TauCeti.W1p volume Ω 2} (hw : w1 - w2 = w3) :
    h⁻¹ * ((∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient w1 x) (TauCeti.W1p.gradient v x)) -
      (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient w2 x) (TauCeti.W1p.gradient v x))) =
      ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (h⁻¹ • w3) x)
        (TauCeti.W1p.gradient v x) := by
  subst hw
  let g1 := TauCeti.W1p.gradient w1
  let g2 := TauCeti.W1p.gradient w2
  let gv := TauCeti.W1p.gradient v
  have h1 : (∫ x in ↑Ω, inner ℝ (g1 x) (gv x)) = inner ℝ g1 gv :=
    (L2.inner_def (𝕜 := ℝ) g1 gv).symm
  have h2 : (∫ x in ↑Ω, inner ℝ (g2 x) (gv x)) = inner ℝ g2 gv :=
    (L2.inner_def (𝕜 := ℝ) g2 gv).symm
  have h3 : h⁻¹ • (g1 - g2) = TauCeti.W1p.gradient (h⁻¹ • (w1 - w2)) := by
    let G := TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)
    have hG : h⁻¹ • (G w1 - G w2) = G (h⁻¹ • (w1 - w2)) := by rw [← map_sub, ← map_smul]
    simpa only [G, g1, g2, TauCeti.W1p.gradientL_apply] using hG
  change h⁻¹ * ((∫ x in ↑Ω, inner ℝ (g1 x) (gv x)) - (∫ x in ↑Ω, inner ℝ (g2 x) (gv x))) = _
  rw [h1, h2, ← inner_sub_left, ← real_inner_smul_left, h3, L2.inner_def (𝕜 := ℝ)]

private lemma norm_mul_sub_eq {κ a b a' b' : ℝ} (hκ : 0 < κ) (ha : a = a') (hb : b = b') :
    ‖κ * a - κ * b‖ = κ * |a' - b'| := by
  rw [ha, hb, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hκ]

/-! ### Initial convex energy bound on `(0, h)` -/

private lemma initial_convex_bound {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hsol : IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1)
    {Φ : ℝ → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_zero : Φ 0 = 0) (hΦ_mono : Monotone Φ)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hΦ_bdd : ∀ r, |Φ r| ≤ M) (hΦ'_bdd : ∀ r, |deriv Φ r| ≤ L)
    {h : ℝ} (hh : 0 < h) (hhT : h < T) :
    κ * (∫ x in ↑Ω, primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s))) ≤
      κ * (∫ x in ↑Ω, primitive Φ (u₀ x)) +
      L * (∫ s in Ioo 0 h, ‖TauCeti.W1p.gradient (uH1 s)‖ ^ 2) +
      M * ∫ z, |β z * u z - F z| ∂parabolicCylinderMeasure ↑Ω h := by
  have hsol' := isWeakDampedNeumannSolution_iff.mp hsol
  have hβu_int := hsol'.2.2.2.1
  have hu_l2 := hsol'.2.2.2.2.1
  have hu₀_int := hsol'.2.2.2.2.2.2.2.1
  have hF_int := hsol'.2.2.2.2.2.2.2.2.1
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hΩ_bdd := (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have hfin_h := isFiniteMeasure_restrict_Ioo h
  have hfinQ := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  have hu_int : Integrable u (parabolicCylinderMeasure ↑Ω T) := hu_l2.integrable one_le_two
  have hH_int : Integrable (fun z ↦ β z * u z - F z) (parabolicCylinderMeasure ↑Ω T) :=
    hβu_int.sub hF_int
  have hH_h : Integrable (fun z ↦ β z * u z - F z) (parabolicCylinderMeasure ↑Ω h) :=
    hH_int.mono_measure (by
      rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
      exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hhT.le) le_rfl))
  have huH1_int : IntegrableOn (fun s ↦ uH1 s) (Ioo 0 T) volume :=
    (Lp.memLp uH1).integrable one_le_two
  have hΦ_cont : Continuous Φ := hΦ_cd.continuous
  have hΨ_cont : Continuous (primitive Φ) := continuous_primitive hΦ_cont
  have hΨ_bd : ∀ r : ℝ, |primitive Φ r| ≤ M * |r| := fun r ↦ by
    simpa [primitive_zero, sub_zero] using abs_primitive_sub_le hΦ_cont hΦ_bdd r 0
  let Gnorm : ℝ → ℝ := fun s ↦ ‖TauCeti.W1p.gradient (uH1 s)‖
  have hG_mem2 : MemLp Gnorm 2 (volume.restrict (Ioo 0 T)) := memLp_norm_gradient_uH1 uH1
  have hG_int_T : IntegrableOn Gnorm (Ioo 0 T) volume := hG_mem2.integrable one_le_two
  have hG_int_h : IntegrableOn Gnorm (Ioo 0 h) volume :=
    hG_int_T.mono_set (Ioo_subset_Ioo_right hhT.le)
  have hLnn : ∀ r : ℝ, ‖deriv Φ r‖₊ ≤ ⟨L, hL⟩ := fun r ↦
    NNReal.coe_le_coe.mp (by rw [coe_nnNorm, Real.norm_eq_abs]; exact hΦ'_bdd r)
  have hpt_t : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) h),
      κ * (∫ x in ↑Ω, primitive Φ (u (x, t))) ≤
        κ * (∫ x in ↑Ω, primitive Φ (u₀ x)) +
        L * (∫ s in Ioo 0 h, Gnorm s) * Gnorm t +
        M * ∫ z, |β z * u z - F z| ∂parabolicCylinderMeasure ↑Ω h := by
    have hwk_ae := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hhT.le) le_rfl)
      (exists_ae_pointwise_weak_eq_contDiff hΩ hT hsol)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hwk_ae] with t ht hwk
    have htT := hwk.1
    have hvt := hwk.2.2.1
    have hcd := hwk.2.2.2
    let v := TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hΦ_cd hLnn hΦ_zero (uH1 t)
    have hv_val : (TauCeti.W1p.value v : _ → ℝ) =ᵐ[μΩ]
        fun x ↦ Φ (u (x, t)) := by
      filter_upwards [TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hΦ_cd hLnn hΦ_zero
        (uH1 t), hvt] with x h1 h2
      rw [h1, h2]
    have hv_bd : ∀ᵐ x ∂μΩ, |TauCeti.W1p.value v x| ≤ M :=
      hv_val.mono fun x hx ↦ by rw [hx]; exact hΦ_bdd _
    have heq := pointwise_weak_eq_of_W1p_bounded hN hΩ hβu_int hu₀_int hF_int htT hvt hcd v hM hv_bd
    -- Term 1: convexity `Ψ(u(x, t)) - Ψ(u₀ x) ≤ (u(x, t) - u₀ x) * Φ(u(x, t))`.
    have hut_int : Integrable (fun x ↦ u (x, t)) μΩ :=
      ((Lp.memLp (TauCeti.W1p.value (uH1 t))).ae_eq hvt).integrable one_le_two
    have hΨut_int : Integrable (fun x ↦ primitive Φ (u (x, t))) μΩ :=
      (hut_int.abs.const_mul M).mono' (hΨ_cont.comp_aestronglyMeasurable hut_int.1)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd _)
    have hΨu₀_int : Integrable (fun x ↦ primitive Φ (u₀ x)) μΩ :=
      (hu₀_int.abs.const_mul M).mono' (hΨ_cont.comp_aestronglyMeasurable hu₀_int.1)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd _)
    have hdiff_Φ_int : Integrable (fun x ↦ (u (x, t) - u₀ x) * Φ (u (x, t))) μΩ :=
      ((hut_int.sub hu₀_int).abs.const_mul M).mono'
        ((hut_int.sub hu₀_int).1.mul (hΦ_cont.comp_aestronglyMeasurable hut_int.1))
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _))
    have hterm1 : (∫ x in ↑Ω, primitive Φ (u (x, t))) - (∫ x in ↑Ω, primitive Φ (u₀ x)) ≤
        ∫ x in ↑Ω, (u (x, t) - u₀ x) * TauCeti.W1p.value v x := by
      have hrhs : ∫ x in ↑Ω, (u (x, t) - u₀ x) * TauCeti.W1p.value v x =
          ∫ x in ↑Ω, (u (x, t) - u₀ x) * Φ (u (x, t)) :=
        integral_congr_ae (hv_val.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [← integral_sub hΨut_int hΨu₀_int, hrhs]
      exact integral_mono (hΨut_int.sub hΨu₀_int) hdiff_Φ_int fun x ↦ by
        rw [mul_comm]; exact primitive_sub_le_mul hΦ_cont hΦ_mono (u (x, t)) (u₀ x)
    -- Term 2: Cauchy-Schwarz on the gradient integral.
    have hterm2 : |∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, uH1 s) x)
          (TauCeti.W1p.gradient v x)| ≤
        L * (∫ s in Ioo 0 h, Gnorm s) * Gnorm t := by
      let Gt : Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ :=
        TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, uH1 s)
      have hGt_norm : ‖Gt‖ ≤ ∫ s in Ioo 0 h, Gnorm s := by
        have huH1_ii_t : IntervalIntegrable (fun s ↦ uH1 s) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
            (huH1_int.mono_set (Ioo_subset_Ioo_right htT.2.le))
        have hGt_eq : Gt = ∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient (uH1 s) := by
          simpa only [Gt, TauCeti.W1p.gradientL_apply] using
            ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).intervalIntegral_comp_comm
              huH1_ii_t).symm
        rw [hGt_eq, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
        exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hG_int_h
          (.of_forall fun _ ↦ norm_nonneg _) (.of_forall (Ioo_subset_Ioo_right ht.2.le)))
      have hv_grad_norm : ‖TauCeti.W1p.gradient v‖ ≤ L * Gnorm t :=
        norm_gradient_contDiffComp_le hΦ_cd hΦ_zero hL hΦ'_bdd hLnn (uH1 t)
      have hinner : ∫ x in ↑Ω, inner ℝ (Gt x) (TauCeti.W1p.gradient v x) =
          inner ℝ Gt (TauCeti.W1p.gradient v) :=
        (L2.inner_def (𝕜 := ℝ) Gt (TauCeti.W1p.gradient v)).symm
      calc |∫ x in ↑Ω, inner ℝ (Gt x) (TauCeti.W1p.gradient v x)|
          = |inner ℝ Gt (TauCeti.W1p.gradient v)| := congrArg abs hinner
        _ ≤ ‖Gt‖ * ‖TauCeti.W1p.gradient v‖ := abs_real_inner_le_norm _ _
        _ ≤ (∫ s in Ioo 0 h, Gnorm s) * (L * Gnorm t) :=
            mul_le_mul hGt_norm hv_grad_norm (norm_nonneg _)
              (integral_nonneg fun _ ↦ norm_nonneg _)
        _ = L * (∫ s in Ioo 0 h, Gnorm s) * Gnorm t := by ring
    -- Term 3: bound by `M * ∫_{Q_h} |β u - F|`.
    have hterm3 : |∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) *
          TauCeti.W1p.value v x| ≤
        M * ∫ z, |β z * u z - F z| ∂parabolicCylinderMeasure ↑Ω h := by
      have hH_t : Integrable (fun z ↦ β z * u z - F z)
          (μΩ.prod (volume.restrict (Ioo 0 t))) :=
        hH_h.mono_measure (by
          rw [parabolicCylinderMeasure_def]
          exact Measure.prod_mono le_rfl
            (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl))
      have hHt_int : Integrable (fun x ↦ ∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s)))
          μΩ := by
        refine hH_t.integral_prod_left.congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
      have hH_h_abs : Integrable (fun z ↦ |β z * u z - F z|)
          (μΩ.prod (volume.restrict (Ioo 0 h))) := by
        rw [parabolicCylinderMeasure_def] at hH_h; exact hH_h.abs
      calc |∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) *
              TauCeti.W1p.value v x|
          ≤ ∫ x in ↑Ω, |(∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) *
              TauCeti.W1p.value v x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in ↑Ω, M * (∫ s in Ioo 0 h, |β (x, s) * u (x, s) - F (x, s)|) := by
            refine integral_mono_ae
              ((hHt_int.abs.const_mul M).mono' (hHt_int.1.mul (Lp.aestronglyMeasurable _)).norm
                (hv_bd.mono fun x hx ↦ by
                  rw [Real.norm_eq_abs, abs_abs, abs_mul, mul_comm M]
                  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
              (hH_h_abs.integral_prod_left.const_mul M) ?_
            filter_upwards [hv_bd, hH_h_abs.prod_right_ae] with x hx hx_int
            rw [abs_mul, mul_comm M]
            refine mul_le_mul ?_ hx (abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
            rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
            exact abs_integral_le_integral_abs.trans (setIntegral_mono_set hx_int
              (.of_forall fun _ ↦ abs_nonneg _) (.of_forall (Ioo_subset_Ioo_right ht.2.le)))
        _ = M * ∫ z, |β z * u z - F z| ∂parabolicCylinderMeasure ↑Ω h := by
            rw [integral_const_mul, parabolicCylinderMeasure_def, integral_prod _ hH_h_abs]
    have hκ_term1 := mul_le_mul_of_nonneg_left hterm1 hκ.le
    linarith only [heq, hκ_term1, (abs_le.mp hterm2).1, (abs_le.mp hterm3).1]
  -- Average `hpt_t` over `t ∈ Ioo 0 h` and apply Jensen (`primitive_average_le`) + Cauchy-Schwarz.
  have hu_h : Integrable u (μΩ.prod (volume.restrict (Ioo 0 h))) :=
    hu_int.mono_measure (by
      rw [parabolicCylinderMeasure_def]
      exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hhT.le) le_rfl))
  have hΨu_h : Integrable (fun z ↦ primitive Φ (u z))
      (μΩ.prod (volume.restrict (Ioo 0 h))) :=
    (hu_h.abs.const_mul M).mono' (hΨ_cont.comp_aestronglyMeasurable hu_h.1)
      (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd _)
  have hΨ_avg_int : Integrable (fun x ↦ primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s)))
      μΩ := by
    have havg_int : Integrable (fun x ↦ h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s)) μΩ := by
      refine (hu_h.integral_prod_left.const_mul h⁻¹).congr (.of_forall fun x ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo]
    exact (havg_int.abs.const_mul M).mono' (hΨ_cont.comp_aestronglyMeasurable havg_int.1)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd _)
  have hJensen : κ * (∫ x in ↑Ω, primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s))) ≤
      h⁻¹ * ∫ t in Ioo 0 h, κ * (∫ x in ↑Ω, primitive Φ (u (x, t))) := by
    have h1 : ∫ x in ↑Ω, primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s)) ≤
        ∫ x in ↑Ω, h⁻¹ * ∫ s in Ioo 0 h, primitive Φ (u (x, s)) := by
      refine integral_mono_ae hΨ_avg_int (hΨu_h.integral_prod_left.const_mul h⁻¹) ?_
      filter_upwards [hu_h.prod_right_ae] with x hx
      have hpa := primitive_average_le hΦ_cont hΦ_mono hΦ_bdd hh hx
      rwa [intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo]
    calc κ * (∫ x in ↑Ω, primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s)))
        ≤ κ * (∫ x in ↑Ω, h⁻¹ * ∫ s in Ioo 0 h, primitive Φ (u (x, s))) :=
          mul_le_mul_of_nonneg_left h1 hκ.le
      _ = h⁻¹ * (κ * ∫ x in ↑Ω, ∫ s in Ioo 0 h, primitive Φ (u (x, s))) := by
          rw [integral_const_mul]; ring
      _ = h⁻¹ * (κ * ∫ t in Ioo 0 h, ∫ x in ↑Ω, primitive Φ (u (x, t))) := by
          rw [integral_integral_swap (f := fun x s ↦ primitive Φ (u (x, s))) hΨu_h]
      _ = h⁻¹ * ∫ t in Ioo 0 h, κ * (∫ x in ↑Ω, primitive Φ (u (x, t))) := by
          rw [integral_const_mul]
  have hcs_h : h⁻¹ * (∫ s in Ioo 0 h, Gnorm s) ^ 2 ≤ ∫ s in Ioo 0 h, Gnorm s ^ 2 := by
    have hmem2_h : MemLp Gnorm 2 (volume.restrict (Ioo 0 h)) :=
      hG_mem2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hhT.le) le_rfl)
    have hcs := integral_mul_le_L2_sqrt (memLp_const (1 : ℝ)) hmem2_h
    simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hh.le] at hcs
    have hsq : (∫ s in Ioo 0 h, Gnorm s) ^ 2 ≤ h * ∫ s in Ioo 0 h, Gnorm s ^ 2 := by
      calc (∫ s in Ioo 0 h, Gnorm s) ^ 2
          ≤ (√h * √(∫ s in Ioo 0 h, Gnorm s ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hcs 2
        _ = (√h) ^ 2 * (√(∫ s in Ioo 0 h, Gnorm s ^ 2)) ^ 2 := mul_pow _ _ 2
        _ = h * ∫ s in Ioo 0 h, Gnorm s ^ 2 := by
            rw [Real.sq_sqrt hh.le, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    calc h⁻¹ * (∫ s in Ioo 0 h, Gnorm s) ^ 2
        ≤ h⁻¹ * (h * ∫ s in Ioo 0 h, Gnorm s ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hh.le)
      _ = ∫ s in Ioo 0 h, Gnorm s ^ 2 := by field_simp [hh.ne']
  let C₀ := κ * (∫ x in ↑Ω, primitive Φ (u₀ x))
  let C₃ := M * ∫ z, |β z * u z - F z| ∂parabolicCylinderMeasure ↑Ω h
  have havg_le : h⁻¹ * ∫ t in Ioo 0 h, κ * (∫ x in ↑Ω, primitive Φ (u (x, t))) ≤
      C₀ + L * (h⁻¹ * (∫ s in Ioo 0 h, Gnorm s) ^ 2) + C₃ := by
    have h12 : IntegrableOn (fun t ↦ C₀ + L * (∫ s in Ioo 0 h, Gnorm s) * Gnorm t)
        (Ioo 0 h) volume := (integrable_const C₀).add (hG_int_h.const_mul _)
    have hrhs_int : IntegrableOn (fun t ↦ C₀ + L * (∫ s in Ioo 0 h, Gnorm s) * Gnorm t + C₃)
        (Ioo 0 h) volume := h12.add (integrable_const C₃)
    have hmono := integral_mono_ae (hΨu_h.integral_prod_right.const_mul κ) hrhs_int hpt_t
    have hcalc : ∫ t in Ioo 0 h, (C₀ + L * (∫ s in Ioo 0 h, Gnorm s) * Gnorm t + C₃) =
        h * C₀ + L * (∫ s in Ioo 0 h, Gnorm s) ^ 2 + h * C₃ := by
      have hG_cm : ∫ t in Ioo 0 h, (L * ∫ s in Ioo 0 h, Gnorm s) * Gnorm t =
          L * (∫ s in Ioo 0 h, Gnorm s) ^ 2 := by
        rw [integral_const_mul]; ring
      rw [integral_add h12 (integrable_const C₃),
        integral_add (integrable_const C₀) (hG_int_h.const_mul _), hG_cm,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hh.le]
    rw [hcalc] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hh.le)
    have hsimp : h⁻¹ * (h * C₀ + L * (∫ s in Ioo 0 h, Gnorm s) ^ 2 + h * C₃) =
        C₀ + L * (h⁻¹ * (∫ s in Ioo 0 h, Gnorm s) ^ 2) + C₃ := by field_simp [hh.ne']
    linarith only [hmul, hsimp]
  exact hJensen.trans (havg_le.trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs_h hL)) le_rfl))

/-! ### Forward Steklov energy identity on `(0, t₁)` -/

private lemma steklov_slice_at_t {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu₀_int : Integrable u₀ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hH_prod : Integrable (fun z ↦ β z * u z - F z)
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))).prod
        (volume.restrict (Ioo (0 : ℝ) T))))
    {Φ : ℝ → ℝ} {M : ℝ}
    {t h : ℝ} (htT : t ∈ Ioo 0 T) (hthT : t + h ∈ Ioo 0 T)
    {ut uth w1 w2 w3 vt : TauCeti.W1p volume Ω 2} (hw : w1 - w2 = w3)
    (hvt : (TauCeti.W1p.value ut : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hvth : (TauCeti.W1p.value uth : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t + h))
    (hvt_val : (TauCeti.W1p.value vt : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s)))
    (hvt_grad : (TauCeti.W1p.gradient vt : _ → _) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ deriv Φ (TauCeti.W1p.value (h⁻¹ • w3) x) • TauCeti.W1p.gradient (h⁻¹ • w3) x)
    (hvt_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |TauCeti.W1p.value vt x| ≤ M)
    (heq_t : κ * (∫ x in ↑Ω, (u (x, t) - u₀ x) * TauCeti.W1p.value vt x) +
        (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient w2 x) (TauCeti.W1p.gradient vt x)) +
        (∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) *
          TauCeti.W1p.value vt x) = 0)
    (heq_th : κ * (∫ x in ↑Ω, (u (x, t + h) - u₀ x) * TauCeti.W1p.value vt x) +
        (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient w1 x) (TauCeti.W1p.gradient vt x)) +
        (∫ x in ↑Ω, (∫ s in (0 : ℝ)..(t + h), (β (x, s) * u (x, s) - F (x, s))) *
          TauCeti.W1p.value vt x) = 0) :
    κ * (∫ x in ↑Ω, ((u (x, t + h) - u (x, t)) / h) *
        Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s))) +
      (∫ x in ↑Ω, deriv Φ (TauCeti.W1p.value (h⁻¹ • w3) x) *
        ‖TauCeti.W1p.gradient (h⁻¹ • w3) x‖ ^ 2) +
      (∫ x in ↑Ω, (h⁻¹ * ∫ s in t..(t + h), (β (x, s) * u (x, s) - F (x, s))) *
        Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s))) = 0 := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have hsub1 : (∫ x in ↑Ω, (u (x, t + h) - u₀ x) * TauCeti.W1p.value vt x) -
        (∫ x in ↑Ω, (u (x, t) - u₀ x) * TauCeti.W1p.value vt x) =
      ∫ x in ↑Ω, (u (x, t + h) - u (x, t)) * Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s)) := by
    have hi1 : Integrable (fun x ↦ (u (x, t + h) - u₀ x) * TauCeti.W1p.value vt x) μΩ := by
      have h1 := (((Lp.memLp (TauCeti.W1p.value uth)).ae_eq hvth).integrable
        one_le_two).sub hu₀_int
      exact (h1.abs.const_mul M).mono' (h1.1.mul (Lp.aestronglyMeasurable _))
        (hvt_bd.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    have hi2 : Integrable (fun x ↦ (u (x, t) - u₀ x) * TauCeti.W1p.value vt x) μΩ := by
      have h1 := (((Lp.memLp (TauCeti.W1p.value ut)).ae_eq hvt).integrable
        one_le_two).sub hu₀_int
      exact (h1.abs.const_mul M).mono' (h1.1.mul (Lp.aestronglyMeasurable _))
        (hvt_bd.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (hvt_val.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  have hmul_sub : h⁻¹ * (κ * ((∫ x in ↑Ω, (u (x, t + h) - u₀ x) * TauCeti.W1p.value vt x) -
        (∫ x in ↑Ω, (u (x, t) - u₀ x) * TauCeti.W1p.value vt x))) =
      κ * ∫ x in ↑Ω, ((u (x, t + h) - u (x, t)) / h) *
        Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s)) := by
    rw [hsub1, mul_left_comm, ← integral_const_mul]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ by ring)
  have hsub2 : h⁻¹ * ((∫ x in ↑Ω,
        inner ℝ (TauCeti.W1p.gradient w1 x) (TauCeti.W1p.gradient vt x)) -
      (∫ x in ↑Ω,
        inner ℝ (TauCeti.W1p.gradient w2 x) (TauCeti.W1p.gradient vt x))) =
      ∫ x in ↑Ω, deriv Φ (TauCeti.W1p.value (h⁻¹ • w3) x) *
        ‖TauCeti.W1p.gradient (h⁻¹ • w3) x‖ ^ 2 := by
    refine (hinv_sub_inner_gradient hw).trans ?_
    refine integral_congr_ae (hvt_grad.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hsub3 : h⁻¹ * ((∫ x in ↑Ω,
        (∫ s in (0 : ℝ)..(t + h), (β (x, s) * u (x, s) - F (x, s))) * TauCeti.W1p.value vt x) -
      (∫ x in ↑Ω,
        (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) * TauCeti.W1p.value vt x)) =
      ∫ x in ↑Ω, (h⁻¹ * ∫ s in t..(t + h), (β (x, s) * u (x, s) - F (x, s))) *
        Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s)) := by
    have hH_th : Integrable (fun x ↦ ∫ s in (0 : ℝ)..(t + h),
        (β (x, s) * u (x, s) - F (x, s))) μΩ := by
      refine (hH_prod.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Ioo_subset_Ioo_right hthT.2.le) le_rfl))).integral_prod_left.congr
        (.of_forall fun x ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le hthT.1.le, integral_Ioc_eq_integral_Ioo]
    have hH_t' : Integrable (fun x ↦ ∫ s in (0 : ℝ)..t,
        (β (x, s) * u (x, s) - F (x, s))) μΩ := by
      refine (hH_prod.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Ioo_subset_Ioo_right htT.2.le) le_rfl))).integral_prod_left.congr
        (.of_forall fun x ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le htT.1.le, integral_Ioc_eq_integral_Ioo]
    have hi1 : Integrable (fun x ↦
        (∫ s in (0 : ℝ)..(t + h), (β (x, s) * u (x, s) - F (x, s))) *
          TauCeti.W1p.value vt x) μΩ :=
      (hH_th.abs.const_mul M).mono' (hH_th.1.mul (Lp.aestronglyMeasurable _))
        (hvt_bd.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    have hi2 : Integrable (fun x ↦
        (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) *
          TauCeti.W1p.value vt x) μΩ :=
      (hH_t'.abs.const_mul M).mono' (hH_t'.1.mul (Lp.aestronglyMeasurable _))
        (hvt_bd.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    rw [← integral_sub hi1 hi2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hvt_val, hH_prod.prod_right_ae] with x hxv hxH
    rw [hxv, ← sub_mul, ← mul_assoc]
    congr 1
    have hsplit := intervalIntegral.integral_interval_sub_left
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hthT.1.le).mpr
        (hxH.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hthT.2.le) le_rfl)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le htT.1.le).mpr
        (hxH.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right htT.2.le) le_rfl)))
    rw [hsplit]
  exact mul_sub_add_three_eq_zero heq_th heq_t hmul_sub hsub2 hsub3

private lemma steklov_slice_identity {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hsol : IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1)
    {Φ : ℝ → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_zero : Φ 0 = 0)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hΦ_bdd : ∀ r, |Φ r| ≤ M) (hΦ'_bdd : ∀ r, |deriv Φ r| ≤ L)
    {t₁ h : ℝ} (ht₁T : t₁ < T) (hh : 0 < h) (ht₁h : t₁ + h < T) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) t₁),
      κ * (∫ x in ↑Ω, ((u (x, t + h) - u (x, t)) / h) *
          Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s))) +
        (∫ x in ↑Ω,
          deriv Φ (TauCeti.W1p.value (h⁻¹ • ∫ s in t..(t + h), uH1 s) x) *
            ‖TauCeti.W1p.gradient (h⁻¹ • ∫ s in t..(t + h), uH1 s) x‖ ^ 2) +
        (∫ x in ↑Ω, (h⁻¹ * ∫ s in t..(t + h), (β (x, s) * u (x, s) - F (x, s))) *
          Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s))) = 0 := by
  have hLnn : ∀ r : ℝ, ‖deriv Φ r‖₊ ≤ ⟨L, hL⟩ := fun r ↦
    NNReal.coe_le_coe.mp (by rw [coe_nnNorm, Real.norm_eq_abs]; exact hΦ'_bdd r)
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hΩ_bdd := (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have hfinQ := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  have hsol' := isWeakDampedNeumannSolution_iff.mp hsol
  have hβu_int := hsol'.2.2.2.1
  have hu_l2 := hsol'.2.2.2.2.1
  have huH1_val := hsol'.2.2.2.2.2.2.1
  have hu₀_int := hsol'.2.2.2.2.2.2.2.1
  have hF_int := hsol'.2.2.2.2.2.2.2.2.1
  have hu_int : Integrable u (parabolicCylinderMeasure ↑Ω T) := hu_l2.integrable one_le_two
  have hH_int : Integrable (fun z ↦ β z * u z - F z) (parabolicCylinderMeasure ↑Ω T) :=
    hβu_int.sub hF_int
  have huH1_int : IntegrableOn (fun s ↦ uH1 s) (Ioo 0 T) volume :=
    (Lp.memLp uH1).integrable one_le_two
  have hwk_ae := exists_ae_pointwise_weak_eq_contDiff hΩ hT hsol
  have hwk_t : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) t₁),
      t ∈ Ioo 0 T ∧
      ((TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[μΩ] fun x ↦ u (x, t)) ∧
      ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
        κ * (∫ x in ↑Ω, (u (x, t) - u₀ x) * ψ x) +
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, uH1 s) x)
            (gradient ψ x)) +
          (∫ x in ↑Ω, (∫ s in (0 : ℝ)..t, (β (x, s) * u (x, s) - F (x, s))) * ψ x) = 0 :=
    Filter.Eventually.mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁T.le) le_rfl) hwk_ae)
      fun _ hw ↦ ⟨hw.1, hw.2.2.1, hw.2.2.2⟩
  have hwk_th : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) t₁),
      t + h ∈ Ioo 0 T ∧
      ((TauCeti.W1p.value (uH1 (t + h)) : _ → ℝ) =ᵐ[μΩ] fun x ↦ u (x, t + h)) ∧
      ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
        κ * (∫ x in ↑Ω, (u (x, t + h) - u₀ x) * ψ x) +
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (∫ s in (0 : ℝ)..(t + h), uH1 s) x)
            (gradient ψ x)) +
          (∫ x in ↑Ω,
            (∫ s in (0 : ℝ)..(t + h), (β (x, s) * u (x, s) - F (x, s))) * ψ x) = 0 := by
    have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t + h)
        (volume.restrict (Ioo 0 t₁)) (volume.restrict (Ioo 0 T)) := by
      have hle : Measure.map (fun t : ℝ ↦ t + h) (volume.restrict (Ioo 0 t₁)) ≤
          volume.restrict (Ioo 0 T) := Measure.le_iff.mpr fun s hs ↦ by
        rw [Measure.map_apply (measurable_add_const h) hs,
          Measure.restrict_apply ((measurable_add_const h) hs),
          Measure.restrict_apply hs]
        have hsub : (fun t : ℝ ↦ t + h) ⁻¹' s ∩ Ioo 0 t₁ ⊆
            (fun t : ℝ ↦ t + h) ⁻¹' (s ∩ Ioo 0 T) := fun t ⟨ht1, ht2⟩ ↦
          ⟨ht1, by linarith [ht2.1], by linarith [ht2.2]⟩
        calc volume ((fun t : ℝ ↦ t + h) ⁻¹' s ∩ Ioo 0 t₁)
            ≤ volume ((fun t : ℝ ↦ t + h) ⁻¹' (s ∩ Ioo 0 T)) := measure_mono hsub
          _ = Measure.map (fun t : ℝ ↦ t + h) volume (s ∩ Ioo 0 T) :=
              (Measure.map_apply (measurable_add_const h)
                (hs.inter measurableSet_Ioo)).symm
          _ = volume (s ∩ Ioo 0 T) := by rw [(measurePreserving_add_right volume h).map_eq]
      exact ⟨(measurable_add_const h).aemeasurable, hle.absolutelyContinuous⟩
    exact (hqmp.ae hwk_ae).mono fun _ hw ↦ ⟨hw.1, hw.2.2.1, hw.2.2.2⟩
  have hH_prod : Integrable (fun z ↦ β z * u z - F z)
      (μΩ.prod (volume.restrict (Ioo 0 T))) := by
    rwa [← parabolicCylinderMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hwk_t, hwk_th] with t ht hwt hwth
  let vt := TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hΦ_cd hLnn hΦ_zero
    (h⁻¹ • ∫ s in t..(t + h), uH1 s)
  have hUh_val : (TauCeti.W1p.value (h⁻¹ • ∫ s in t..(t + h), uH1 s) : _ → ℝ) =ᵐ[μΩ]
      fun x ↦ h⁻¹ * ∫ s in t..(t + h), u (x, s) :=
    w1p_value_steklov_ae hΩ hu_int huH1_val ht.1.le hh (by linarith [ht.2])
  have hvt_val : (TauCeti.W1p.value vt : _ → ℝ) =ᵐ[μΩ]
      fun x ↦ Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s)) := by
    filter_upwards [TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hΦ_cd hLnn hΦ_zero
      (h⁻¹ • ∫ s in t..(t + h), uH1 s), hUh_val] with x h1 h2
    rw [h1, h2]
  have hvt_grad : (TauCeti.W1p.gradient vt : _ → _) =ᵐ[μΩ]
      fun x ↦ deriv Φ (TauCeti.W1p.value (h⁻¹ • ∫ s in t..(t + h), uH1 s) x) •
        TauCeti.W1p.gradient (h⁻¹ • ∫ s in t..(t + h), uH1 s) x :=
    TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hΦ_cd hLnn hΦ_zero
      (h⁻¹ • ∫ s in t..(t + h), uH1 s)
  have hvt_bd : ∀ᵐ x ∂μΩ, |TauCeti.W1p.value vt x| ≤ M :=
    hvt_val.mono fun x hx ↦ by rw [hx]; exact hΦ_bdd _
  have heq_t := pointwise_weak_eq_of_W1p_bounded hN hΩ hβu_int hu₀_int hF_int
    hwt.1 hwt.2.1 hwt.2.2 vt hM hvt_bd
  have heq_th := pointwise_weak_eq_of_W1p_bounded hN hΩ hβu_int hu₀_int hF_int
    hwth.1 hwth.2.1 hwth.2.2 vt hM hvt_bd
  have hi_split : (∫ s in (0 : ℝ)..(t + h), uH1 s) - (∫ s in (0 : ℝ)..t, uH1 s) =
      ∫ s in t..(t + h), uH1 s :=
    intervalIntegral.integral_interval_sub_left
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hwth.1.1.le).mpr
        (huH1_int.mono_set (Ioo_subset_Ioo_right hwth.1.2.le)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
        (huH1_int.mono_set (Ioo_subset_Ioo_right hwt.1.2.le)))
  exact steklov_slice_at_t hΩ_bdd hu₀_int hH_prod hwt.1 hwth.1 hi_split
    hwt.2.1 hwth.2.1 hvt_val hvt_grad hvt_bd heq_t heq_th

private lemma steklov_energy_identity {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hsol : IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1)
    {Φ : ℝ → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_zero : Φ 0 = 0)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hΦ_bdd : ∀ r, |Φ r| ≤ M) (hΦ'_bdd : ∀ r, |deriv Φ r| ≤ L)
    {t₁ h : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T) (hh : 0 < h) (ht₁h : t₁ + h < T) :
    κ * (∫ x in ↑Ω, primitive Φ (h⁻¹ * ∫ s in t₁..(t₁ + h), u (x, s))) -
      κ * (∫ x in ↑Ω, primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s))) +
      (∫ t in Ioo 0 t₁, ∫ x in ↑Ω,
        deriv Φ (TauCeti.W1p.value (h⁻¹ • ∫ s in t..(t + h), uH1 s) x) *
          ‖TauCeti.W1p.gradient (h⁻¹ • ∫ s in t..(t + h), uH1 s) x‖ ^ 2) +
      (∫ z, (h⁻¹ * ∫ s in z.2..(z.2 + h), (β (z.1, s) * u (z.1, s) - F (z.1, s))) *
          Φ (h⁻¹ * ∫ s in z.2..(z.2 + h), u (z.1, s))
        ∂parabolicCylinderMeasure ↑Ω t₁) = 0 := by
  have hΦ_cont : Continuous Φ := hΦ_cd.continuous
  have hΨ_cont : Continuous (primitive Φ) := continuous_primitive hΦ_cont
  have hΨ_bd : ∀ r : ℝ, |primitive Φ r| ≤ M * |r| := fun r ↦ by
    simpa [primitive_zero, sub_zero] using abs_primitive_sub_le hΦ_cont hΦ_bdd r 0
  let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hΩ_bdd := (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hfin_t₁ := isFiniteMeasure_restrict_Ioo t₁
  have hfinQ := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  have hsol' := isWeakDampedNeumannSolution_iff.mp hsol
  have hu_int : Integrable u (parabolicCylinderMeasure ↑Ω T) :=
    hsol'.2.2.2.2.1.integrable one_le_two
  have hH_int : Integrable (fun z ↦ β z * u z - F z) (parabolicCylinderMeasure ↑Ω T) :=
    hsol'.2.2.2.1.sub hsol'.2.2.2.2.2.2.2.2.1
  have hslice_eq := steklov_slice_identity hN hΩ hT hsol hΦ_cd hΦ_zero hM hL hΦ_bdd hΦ'_bdd
    ht₁T hh ht₁h
  have huh_int : Integrable (fun z ↦ h⁻¹ * ∫ s in z.2..(z.2 + h), u (z.1, s))
      (parabolicCylinderMeasure ↑Ω t₁) :=
    integrable_cyl_steklov Ω.isOpen.measurableSet hh ht₁h hu_int
  have hHh_int : Integrable
      (fun z ↦ h⁻¹ * ∫ s in z.2..(z.2 + h), (β (z.1, s) * u (z.1, s) - F (z.1, s)))
      (parabolicCylinderMeasure ↑Ω t₁) :=
    integrable_cyl_steklov Ω.isOpen.measurableSet hh ht₁h hH_int
  have hu_sh_int : Integrable (fun z ↦ u (z.1, z.2 + h))
      (μΩ.prod (volume.restrict (Ioo 0 t₁))) := by
    have hshift_m : Measurable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ (z.1, z.2 + h)) :=
      measurable_fst.prodMk (measurable_snd.add_const h)
    have hle : Measure.map (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ (z.1, z.2 + h))
        (μΩ.prod (volume.restrict (Ioo 0 t₁))) ≤
        parabolicCylinderMeasure ↑Ω T := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [Measure.map_apply hshift_m hs, Measure.prod_restrict,
        Measure.restrict_apply (hshift_m hs),
        parabolicCylinderMeasure_def, Measure.prod_restrict, Measure.restrict_apply hs]
      have hsub : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ (z.1, z.2 + h)) ⁻¹' s ∩
            ((Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 t₁) ⊆
          (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ (z.1, z.2 + h)) ⁻¹'
            (s ∩ ((Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 T)) :=
        fun z ⟨hz1, hz2⟩ ↦ ⟨hz1, hz2.1, by linarith [hz2.2.1], by linarith [hz2.2.2]⟩
      have hmp' : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ (z.1, z.2 + h))
          ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume)
          ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume) :=
        (MeasurePreserving.id _).prod (measurePreserving_add_right volume h)
      calc _ ≤ ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume)
              ((fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ (z.1, z.2 + h)) ⁻¹'
                (s ∩ ((Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 T))) := measure_mono hsub
        _ = ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume)
              (s ∩ ((Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 T)) := by
            rw [← Measure.map_apply hshift_m
              (hs.inter (Ω.isOpen.measurableSet.prod measurableSet_Ioo)), hmp'.map_eq]
    exact (hu_int.mono_measure hle).comp_measurable hshift_m
  have hu_t₁_prod : Integrable u (μΩ.prod (volume.restrict (Ioo 0 t₁))) :=
    hu_int.mono_measure (by
      rw [parabolicCylinderMeasure_def]
      exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁T.le) le_rfl))
  have hT1_prod : Integrable (fun z ↦ ((u (z.1, z.2 + h) - u z) / h) *
        Φ (h⁻¹ * ∫ s in z.2..(z.2 + h), u (z.1, s)))
      (μΩ.prod (volume.restrict (Ioo 0 t₁))) := by
    rw [parabolicCylinderMeasure_def] at huh_int
    refine (((hu_sh_int.sub hu_t₁_prod).div_const h).abs.const_mul M).mono'
      (((hu_sh_int.sub hu_t₁_prod).div_const h).1.mul
        (hΦ_cont.comp_aestronglyMeasurable huh_int.1))
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _))
  have hT1_int : IntegrableOn
      (fun t ↦ κ * ∫ x in ↑Ω, ((u (x, t + h) - u (x, t)) / h) *
        Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s)))
      (Ioo 0 t₁) volume := hT1_prod.integral_prod_right.const_mul κ
  have hT1_eval : (∫ t in Ioo 0 t₁,
        κ * ∫ x in ↑Ω, ((u (x, t + h) - u (x, t)) / h) *
          Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s))) =
      κ * (∫ x in ↑Ω, primitive Φ (h⁻¹ * ∫ s in t₁..(t₁ + h), u (x, s))) -
      κ * (∫ x in ↑Ω, primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s))) := by
    rw [integral_const_mul, ← integral_integral_swap
      (f := fun x t ↦ ((u (x, t + h) - u (x, t)) / h) *
        Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s))) hT1_prod]
    have hu_t1h : Integrable u (μΩ.prod (volume.restrict (Ioo 0 (t₁ + h)))) :=
      hu_int.mono_measure (by
        rw [parabolicCylinderMeasure_def]
        exact Measure.prod_mono le_rfl
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁h.le) le_rfl))
    have hΨ_t₁ : Integrable (fun x ↦ primitive Φ (h⁻¹ * ∫ s in t₁..(t₁ + h), u (x, s))) μΩ := by
      have ha : Integrable (fun x ↦ h⁻¹ * ∫ s in t₁..(t₁ + h), u (x, s)) μΩ := by
        have h1 : Integrable u (μΩ.prod (volume.restrict (Ioo t₁ (t₁ + h)))) :=
          hu_int.mono_measure (by
            rw [parabolicCylinderMeasure_def]
            exact Measure.prod_mono le_rfl
              (Measure.restrict_mono (Ioo_subset_Ioo ht₁.le ht₁h.le) le_rfl))
        refine (h1.integral_prod_left.const_mul h⁻¹).congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      exact (ha.abs.const_mul M).mono' (hΨ_cont.comp_aestronglyMeasurable ha.1)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd _)
    have hΨ_0 : Integrable (fun x ↦ primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s))) μΩ := by
      have ha : Integrable (fun x ↦ h⁻¹ * ∫ s in (0 : ℝ)..h, u (x, s)) μΩ := by
        have h1 : Integrable u (μΩ.prod (volume.restrict (Ioo 0 h))) :=
          hu_int.mono_measure (by
            rw [parabolicCylinderMeasure_def]
            exact Measure.prod_mono le_rfl
              (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith)) le_rfl))
        refine (h1.integral_prod_left.const_mul h⁻¹).congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo]
      exact (ha.abs.const_mul M).mono' (hΨ_cont.comp_aestronglyMeasurable ha.1)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd _)
    rw [← mul_sub, ← integral_sub hΨ_t₁ hΨ_0]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hu_t1h.prod_right_ae] with x hx
    have hftc := steklov_ftc_convex ht₁ hh hΦ_cd hM hL hΦ_bdd hΦ'_bdd hx
    rw [← hftc]
    exact integral_congr_ae (.of_forall fun t ↦ mul_comm _ _)
  have hUh_cont : ContinuousOn (fun t ↦ h⁻¹ • ∫ s in t..(t + h), uH1 s) (Icc 0 t₁) :=
    continuousOn_steklov_uH1 hT ht₁T.le hh ht₁h.le uH1
  have hT2_cont : ContinuousOn (fun t ↦ ∫ x in ↑Ω,
      deriv Φ (TauCeti.W1p.value (h⁻¹ • ∫ s in t..(t + h), uH1 s) x) *
        ‖TauCeti.W1p.gradient (h⁻¹ • ∫ s in t..(t + h), uH1 s) x‖ ^ 2) (Icc 0 t₁) :=
    (continuous_integral_deriv_mul_norm_sq_W1p (hΦ_cd.continuous_deriv le_rfl) hL
      hΦ'_bdd).comp_continuousOn hUh_cont
  have hT2_int : IntegrableOn (fun t ↦ ∫ x in ↑Ω,
      deriv Φ (TauCeti.W1p.value (h⁻¹ • ∫ s in t..(t + h), uH1 s) x) *
        ‖TauCeti.W1p.gradient (h⁻¹ • ∫ s in t..(t + h), uH1 s) x‖ ^ 2)
      (Ioo 0 t₁) volume :=
    hT2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hT3_prod : Integrable
      (fun z ↦ (h⁻¹ * ∫ s in z.2..(z.2 + h), (β (z.1, s) * u (z.1, s) - F (z.1, s))) *
        Φ (h⁻¹ * ∫ s in z.2..(z.2 + h), u (z.1, s)))
      (μΩ.prod (volume.restrict (Ioo 0 t₁))) := by
    rw [parabolicCylinderMeasure_def] at hHh_int huh_int
    exact (hHh_int.abs.const_mul M).mono'
      (hHh_int.1.mul (hΦ_cont.comp_aestronglyMeasurable huh_int.1))
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _))
  have hT3_int : IntegrableOn
      (fun t ↦ ∫ x in ↑Ω, (h⁻¹ * ∫ s in t..(t + h), (β (x, s) * u (x, s) - F (x, s))) *
        Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s)))
      (Ioo 0 t₁) volume := hT3_prod.integral_prod_right
  have hT3_eval : (∫ t in Ioo 0 t₁,
        ∫ x in ↑Ω, (h⁻¹ * ∫ s in t..(t + h), (β (x, s) * u (x, s) - F (x, s))) *
          Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s))) =
      ∫ z, (h⁻¹ * ∫ s in z.2..(z.2 + h), (β (z.1, s) * u (z.1, s) - F (z.1, s))) *
        Φ (h⁻¹ * ∫ s in z.2..(z.2 + h), u (z.1, s))
      ∂parabolicCylinderMeasure ↑Ω t₁ := by
    rw [parabolicCylinderMeasure_def, integral_prod_symm _ hT3_prod]
  have hint0 : ∫ t in Ioo 0 t₁,
      (κ * (∫ x in ↑Ω, ((u (x, t + h) - u (x, t)) / h) *
          Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s))) +
        (∫ x in ↑Ω, deriv Φ (TauCeti.W1p.value (h⁻¹ • ∫ s in t..(t + h), uH1 s) x) *
          ‖TauCeti.W1p.gradient (h⁻¹ • ∫ s in t..(t + h), uH1 s) x‖ ^ 2) +
        (∫ x in ↑Ω, (h⁻¹ * ∫ s in t..(t + h), (β (x, s) * u (x, s) - F (x, s))) *
          Φ (h⁻¹ * ∫ s in t..(t + h), u (x, s)))) = 0 := by
    rw [integral_congr_ae hslice_eq, integral_zero]
  have hsp1 := (integral_add (hT1_int.add hT2_int) hT3_int).trans
    (congrArg (· + _) (integral_add hT1_int hT2_int))
  exact add_three_eq_zero_of_split hint0 hsp1 hT1_eval hT3_eval

/-! ### Passing `h → 0⁺`: master energy inequality for smooth bounded monotone `Φ` -/

private lemma master_energy_inequality {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hsol : IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T)
    (hdt₁ : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, TauCeti.W1p.value (uH1 s))
      (TauCeti.W1p.value (uH1 t₁)) t₁)
    (hvt₁ : (TauCeti.W1p.value (uH1 t₁) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t₁))
    {Φ : ℝ → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_zero : Φ 0 = 0) (hΦ_mono : Monotone Φ)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hΦ_bdd : ∀ r, |Φ r| ≤ M) (hΦ'_bdd : ∀ r, |deriv Φ r| ≤ L) :
    κ * (∫ x in ↑Ω, primitive Φ (u (x, t₁))) +
      (∫ t in Ioo 0 t₁, ∫ x in ↑Ω,
        deriv Φ (TauCeti.W1p.value (uH1 t) x) * ‖TauCeti.W1p.gradient (uH1 t) x‖ ^ 2) ≤
    κ * (∫ x in ↑Ω, primitive Φ (u₀ x)) +
      ∫ z, F z * Φ (u z) ∂parabolicCylinderMeasure ↑Ω t₁ := by
  have hΦ_cont : Continuous Φ := hΦ_cd.continuous
  have hΦ'_cont : Continuous (deriv Φ) := hΦ_cd.continuous_deriv le_rfl
  have hΦ'_nn : ∀ r, 0 ≤ deriv Φ r := fun r ↦ hΦ_mono.deriv_nonneg
  have hΩ_bdd := (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have hfin_t₁ := isFiniteMeasure_restrict_Ioo t₁
  have hfinQ := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  have hsol' := isWeakDampedNeumannSolution_iff.mp hsol
  have hβ_nn := hsol'.2.2.1
  have hβu_int := hsol'.2.2.2.1
  have hu_l2 := hsol'.2.2.2.2.1
  have huH1_val := hsol'.2.2.2.2.2.2.1
  have hF_int := hsol'.2.2.2.2.2.2.2.2.1
  have hu_int : Integrable u (parabolicCylinderMeasure ↑Ω T) := hu_l2.integrable one_le_two
  have hH_int : Integrable (fun z ↦ β z * u z - F z) (parabolicCylinderMeasure ↑Ω T) :=
    hβu_int.sub hF_int
  -- Extract a common subsequence `hseq n → 0⁺` where BOTH `u_{h_n} → u` a.e. on `Q_{t₁}` AND
  -- `U_{h_n} t → uH1 t` in `W^{1,2}(Ω)` for a.e. `t ∈ Ioo 0 t₁`.
  let h₀ : ℕ → ℝ := fun j ↦ (T - t₁) / (j + 2 : ℝ)
  have hh₀_pos : ∀ j, 0 < h₀ j := fun j ↦ div_pos (sub_pos.mpr ht₁.2) (by positivity)
  have hh₀_lt : ∀ j, t₁ + h₀ j < T := fun j ↦ by
    have h1 : h₀ j < T - t₁ := by
      dsimp only [h₀]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [sub_pos.mpr ht₁.2]
    linarith
  have hh₀_zero : Tendsto h₀ atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, .of_forall hh₀_pos⟩
    have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun j ↦ by
        simp only [Function.comp_def, one_div]; push_cast; ring
    simpa only [h₀, mul_one_div, mul_zero] using h1.const_mul (T - t₁)
  -- Subsequence 1: `u_{h₀ (ns₁ k)} → u` a.e. on `Q_{t₁}`.
  have hu_L1 : Tendsto (fun j ↦ ∫ z,
      |(h₀ j)⁻¹ * (∫ s in z.2..(z.2 + h₀ j), u (z.1, s)) - u z|
      ∂parabolicCylinderMeasure ↑Ω t₁) atTop (𝓝 0) :=
    (steklov_tendsto_L1_cyl Ω.isOpen.measurableSet ht₁.2 hu_int).comp hh₀_zero
  have hu_t₁ : Integrable u (parabolicCylinderMeasure ↑Ω t₁) :=
    hu_int.mono_measure (by
      rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
      exact Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁.2.le) le_rfl))
  have hu_in_meas : TendstoInMeasure (parabolicCylinderMeasure ↑Ω t₁)
      (fun j z ↦ (h₀ j)⁻¹ * ∫ s in z.2..(z.2 + h₀ j), u (z.1, s)) atTop u := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.one_ne_top ?_
    have h1 : Tendsto (fun j ↦ ENNReal.ofReal (∫ z,
        |(h₀ j)⁻¹ * (∫ s in z.2..(z.2 + h₀ j), u (z.1, s)) - u z|
        ∂parabolicCylinderMeasure ↑Ω t₁)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hu_L1
    refine h1.congr fun j ↦ ?_
    have hd_int : Integrable (fun z ↦ (h₀ j)⁻¹ * (∫ s in z.2..(z.2 + h₀ j), u (z.1, s)) - u z)
        (parabolicCylinderMeasure ↑Ω t₁) :=
      (integrable_cyl_steklov Ω.isOpen.measurableSet (hh₀_pos j) (hh₀_lt j) hu_int).sub hu_t₁
    change _ = eLpNorm (fun z ↦ (h₀ j)⁻¹ * (∫ s in z.2..(z.2 + h₀ j), u (z.1, s)) - u z) 1 _
    rw [eLpNorm_one_eq_lintegral_eNorm hd_int.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hd_int.abs (.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    simp only [Real.eNorm_eq_ofReal_abs]
  refine hu_in_meas.exists_seq_tendsto_ae.elim fun ns₁ hns₁ ↦ ?_
  have hns₁_mono := hns₁.1
  have hns₁_ae := hns₁.2
  -- Subsequence 2: `U_{h₀ (ns₁ (ns₂ n))} t → uH1 t` a.e. on `Ioo 0 t₁`.
  have hU_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 t₁,
      ‖((h₀ (ns₁ k))⁻¹ • ∫ s in t..(t + h₀ (ns₁ k)), uH1 s) - uH1 t‖ ^ 2) atTop (𝓝 0) :=
    ((steklov_tendsto_L2_bochner ht₁.1 ht₁.2 (Lp.memLp uH1)).comp hh₀_zero).comp
      hns₁_mono.tendsto_atTop
  have hU_in_meas : TendstoInMeasure (volume.restrict (Ioo (0 : ℝ) t₁))
      (fun k t ↦ (h₀ (ns₁ k))⁻¹ • ∫ s in t..(t + h₀ (ns₁ k)), uH1 s) atTop (fun t ↦ uH1 t) := by
    refine tendstoInMeasure_of_tendsto_L2_sq (fun k ↦ ?_) hU_L2
    have hUh_cont : ContinuousOn (fun t ↦ (h₀ (ns₁ k))⁻¹ • ∫ s in t..(t + h₀ (ns₁ k)), uH1 s)
        (Icc 0 t₁) :=
      continuousOn_steklov_uH1 hT ht₁.2.le (hh₀_pos (ns₁ k)) (hh₀_lt (ns₁ k)).le uH1
    refine (isCompact_Icc.exists_bound_of_continuousOn hUh_cont).elim fun B hB ↦ ?_
    have hUh_mem : MemLp (fun t ↦ (h₀ (ns₁ k))⁻¹ • ∫ s in t..(t + h₀ (ns₁ k)), uH1 s) 2
        (volume.restrict (Ioo 0 t₁)) :=
      MemLp.of_bound ((hUh_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) B
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hB t (Ioo_subset_Icc_self ht))
    exact hUh_mem.sub ((Lp.memLp uH1).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁.2.le) le_rfl))
  refine hU_in_meas.exists_seq_tendsto_ae.elim fun ns₂ hns₂ ↦ ?_
  have hns₂_mono := hns₂.1
  have hns₂_ae := hns₂.2
  let hseq : ℕ → ℝ := fun n ↦ h₀ (ns₁ (ns₂ n))
  have hh_pos : ∀ n, 0 < hseq n := fun n ↦ hh₀_pos _
  have hh_lt : ∀ n, t₁ + hseq n < T := fun n ↦ hh₀_lt _
  have hh_zero : Tendsto hseq atTop (𝓝[>] 0) :=
    hh₀_zero.comp (hns₁_mono.tendsto_atTop.comp hns₂_mono.tendsto_atTop)
  have hu_ae : ∀ᵐ z ∂parabolicCylinderMeasure ↑Ω t₁,
      Tendsto (fun n ↦ (hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s))
        atTop (𝓝 (u z)) :=
    hns₁_ae.mono fun _ hz ↦ hz.comp hns₂_mono.tendsto_atTop
  -- Limit 1: right endpoint `t₁` via `hdt₁.tendsto_slope_zero_right`.
  have hlim_t₁ : Tendsto (fun n ↦ κ * ∫ x in ↑Ω,
        primitive Φ ((hseq n)⁻¹ * ∫ s in t₁..(t₁ + hseq n), u (x, s)))
      atTop (𝓝 (κ * ∫ x in ↑Ω, primitive Φ (u (x, t₁)))) := by
    let μΩ : Measure (EuclideanSpace ℝ (Fin N)) :=
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
    have hV_int : IntegrableOn (fun s ↦ TauCeti.W1p.value (uH1 s)) (Ioo 0 T) volume :=
      integrableOn_value_uH1 uH1
    let Vseq : ℕ → Lp ℝ 2 μΩ :=
      fun n ↦ (hseq n)⁻¹ • ∫ s in t₁..(t₁ + hseq n), TauCeti.W1p.value (uH1 s)
    have hslope := hdt₁.tendsto_slope_zero_right.comp hh_zero
    have hslope_eq : ∀ n, (hseq n)⁻¹ • ((∫ s in (0 : ℝ)..(t₁ + hseq n), TauCeti.W1p.value (uH1 s)) -
          (∫ s in (0 : ℝ)..t₁, TauCeti.W1p.value (uH1 s))) = Vseq n := fun n ↦ by
      congr 1
      exact intervalIntegral.integral_interval_sub_left
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [ht₁.1, hh_pos n])).mpr
          (hV_int.mono_set (Ioo_subset_Ioo_right (hh_lt n).le)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁.1.le).mpr
          (hV_int.mono_set (Ioo_subset_Ioo_right ht₁.2.le)))
    have hL2_t₁ : Tendsto (fun n ↦ ‖Vseq n - TauCeti.W1p.value (uH1 t₁)‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hslope.congr hslope_eq)
    have hbd_lim : Tendsto (fun n ↦ κ * (M * √(volume.real (Ω : Set (EuclideanSpace ℝ (Fin N)))) *
        ‖Vseq n - TauCeti.W1p.value (uH1 t₁)‖)) atTop (𝓝 0) := by
      simpa [mul_zero] using (hL2_t₁.const_mul
        (M * √(volume.real (Ω : Set (EuclideanSpace ℝ (Fin N)))))).const_mul κ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbd_lim
    have hVn_ae : (Vseq n : _ → ℝ) =ᵐ[μΩ]
        fun x ↦ (hseq n)⁻¹ * ∫ s in t₁..(t₁ + hseq n), u (x, s) := by
      filter_upwards [Lp.coeFn_smul (hseq n)⁻¹
          (∫ s in t₁..(t₁ + hseq n), TauCeti.W1p.value (uH1 s)),
        coeFn_intervalIntegral_value_ae hΩ hu_int huH1_val ht₁.1.le
          (by linarith [hh_pos n]) (hh_lt n).le] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    have hI1 : ∫ x in ↑Ω, primitive Φ ((hseq n)⁻¹ * ∫ s in t₁..(t₁ + hseq n), u (x, s)) =
        ∫ x in ↑Ω, primitive Φ (Vseq n x) :=
      integral_congr_ae (hVn_ae.symm.mono fun _ hx ↦ congrArg (primitive Φ) hx)
    have hI2 : ∫ x in ↑Ω, primitive Φ (u (x, t₁)) =
        ∫ x in ↑Ω, primitive Φ (TauCeti.W1p.value (uH1 t₁) x) :=
      integral_congr_ae (hvt₁.symm.mono fun _ hx ↦ congrArg (primitive Φ) hx)
    have hstep := abs_integral_primitive_sub_le hΩ_bdd hΦ_cont hM hΦ_bdd
      (Vseq n) (TauCeti.W1p.value (uH1 t₁))
    exact (norm_mul_sub_eq hκ hI1 hI2).le.trans (mul_le_mul_of_nonneg_left hstep hκ.le)
  -- Limit 2: initial error terms vanish as `n → ∞`.
  have hGsq_T : IntegrableOn (fun s ↦ ‖TauCeti.W1p.gradient (uH1 s)‖ ^ 2) (Ioo 0 T) volume :=
    (memLp_norm_gradient_uH1 uH1).integrable_sq
  have herr_grad : Tendsto (fun n ↦ L * ∫ s in Ioo 0 (hseq n),
      ‖TauCeti.W1p.gradient (uH1 s)‖ ^ 2) atTop (𝓝 0) := by
    have h0 := tendsto_setIntegral_Ioo_zero hGsq_T (fun _ ↦ sq_nonneg _)
      (fun n ↦ (by linarith [ht₁.1, hh_lt n])) hh_zero
    simpa only [mul_zero] using h0.const_mul L
  have herr_H : Tendsto (fun n ↦ M * ∫ z, |β z * u z - F z|
      ∂parabolicCylinderMeasure ↑Ω (hseq n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ∫ z,
        ((Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 (hseq n)).indicator
          (fun z ↦ |β z * u z - F z|) z
        ∂parabolicCylinderMeasure ↑Ω T) atTop (𝓝 0) := by
      have ht : Tendsto (fun n ↦ ∫ z,
          ((Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 (hseq n)).indicator
            (fun z ↦ |β z * u z - F z|) z
          ∂parabolicCylinderMeasure ↑Ω T)
          atTop (𝓝 (∫ (_ : EuclideanSpace ℝ (Fin N) × ℝ),
            (0 : ℝ) ∂parabolicCylinderMeasure ↑Ω T)) := by
        refine tendsto_integral_of_dominated_convergence (fun z ↦ |β z * u z - F z|)
          (fun n ↦ hH_int.abs.1.indicator (Ω.isOpen.measurableSet.prod measurableSet_Ioo))
          hH_int.abs
          (fun n ↦ .of_forall fun z ↦ by
            by_cases hz : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 (hseq n)
            · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_abs]
            · rw [indicator_of_notMem hz, norm_zero]; exact abs_nonneg _) ?_
        have hqmp : QuasiMeasurePreserving Prod.snd
            (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)
            (volume.restrict (Ioo 0 T)) := by
          rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_snd
        filter_upwards [hqmp.ae (ae_restrict_mem measurableSet_Ioo)] with z hz
        refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ n in atTop, hseq n < z.2 :=
          (hh_zero.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hz.1)
        filter_upwards [hev] with n hn
        have hnot : z ∉ (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 (hseq n) :=
          fun hmem ↦ not_lt.mpr hmem.2.2.le hn
        rw [indicator_of_notMem hnot]
      rwa [integral_zero] at ht
    have hcongr : ∀ n, ∫ z, |β z * u z - F z| ∂parabolicCylinderMeasure ↑Ω (hseq n) =
        ∫ z, ((Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 (hseq n)).indicator
            (fun z ↦ |β z * u z - F z|) z
          ∂parabolicCylinderMeasure ↑Ω T := fun n ↦ by
      rw [integral_indicator (Ω.isOpen.measurableSet.prod measurableSet_Ioo),
        parabolicCylinderMeasure_def, parabolicCylinderMeasure_def,
        Measure.prod_restrict, Measure.prod_restrict,
        Measure.restrict_restrict (Ω.isOpen.measurableSet.prod measurableSet_Ioo),
        inter_eq_self_of_subset_left
          (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right (by linarith [ht₁.1, hh_lt n])))]
    simpa [mul_zero] using (h0.congr fun n ↦ (hcongr n).symm).const_mul M
  -- Limit 3: forcing + damping term via `tendsto_integral_steklov_mul_comp`.
  have hlim_HF := tendsto_integral_steklov_mul_comp Ω.isOpen.measurableSet ht₁.2
    hH_int hu_int hh_pos hh_lt hh_zero hu_ae hΦ_cont hΦ_bdd
  -- Drop nonnegative damping `∫_{Q_{t₁}} β u Φ(u) ≥ 0`.
  have hH_drop : -(∫ z, (β z * u z - F z) * Φ (u z) ∂parabolicCylinderMeasure ↑Ω t₁) ≤
      ∫ z, F z * Φ (u z) ∂parabolicCylinderMeasure ↑Ω t₁ := by
    have hβu_t₁ : Integrable (fun z ↦ β z * u z) (parabolicCylinderMeasure ↑Ω t₁) :=
      hβu_int.mono_measure (by
        rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
        exact Measure.prod_mono le_rfl
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁.2.le) le_rfl))
    have hF_t₁ : Integrable F (parabolicCylinderMeasure ↑Ω t₁) :=
      hF_int.mono_measure (by
        rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
        exact Measure.prod_mono le_rfl
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁.2.le) le_rfl))
    have h1 : Integrable (fun z ↦ β z * u z * Φ (u z)) (parabolicCylinderMeasure ↑Ω t₁) :=
      (hβu_t₁.abs.const_mul M).mono'
        (hβu_t₁.1.mul (hΦ_cont.comp_aestronglyMeasurable hu_t₁.1))
        (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _))
    have h2 : Integrable (fun z ↦ F z * Φ (u z)) (parabolicCylinderMeasure ↑Ω t₁) :=
      (hF_t₁.abs.const_mul M).mono'
        (hF_t₁.1.mul (hΦ_cont.comp_aestronglyMeasurable hu_t₁.1))
        (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _))
    have hsplit : ∫ z, (β z * u z - F z) * Φ (u z) ∂parabolicCylinderMeasure ↑Ω t₁ =
        (∫ z, β z * u z * Φ (u z) ∂parabolicCylinderMeasure ↑Ω t₁) -
        (∫ z, F z * Φ (u z) ∂parabolicCylinderMeasure ↑Ω t₁) := by
      rw [← integral_sub h1 h2]
      exact integral_congr_ae (.of_forall fun z ↦ sub_mul _ _ _)
    have hβ_t₁_nn : ∀ᵐ z ∂parabolicCylinderMeasure ↑Ω t₁, 0 ≤ β z :=
      ae_mono (by
        rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
        exact Measure.prod_mono le_rfl
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁.2.le) le_rfl))
        hβ_nn
    have hdamp_nn : 0 ≤ ∫ z, β z * u z * Φ (u z) ∂parabolicCylinderMeasure ↑Ω t₁ := by
      refine integral_nonneg_of_ae (hβ_t₁_nn.mono fun z hz ↦ ?_)
      have huΦ : 0 ≤ u z * Φ (u z) := by
        by_cases hge : 0 ≤ u z
        · exact mul_nonneg hge (hΦ_zero ▸ hΦ_mono hge)
        · have hle : u z ≤ 0 := (not_le.mp hge).le
          exact mul_nonneg_of_nonpos_of_nonpos hle (hΦ_zero ▸ hΦ_mono hle)
      change 0 ≤ β z * u z * Φ (u z)
      rw [mul_assoc]
      exact mul_nonneg hz huΦ
    linarith only [hsplit, hdamp_nn]
  -- Apply Fatou (`integral_le_of_ae_tendsto_of_le_tendsto`) to the gradient term.
  let Gfn : TauCeti.W1p volume Ω 2 → ℝ := fun w ↦
    ∫ x in ↑Ω, deriv Φ (TauCeti.W1p.value w x) * ‖TauCeti.W1p.gradient w x‖ ^ 2
  have hGfn_cont : Continuous Gfn :=
    continuous_integral_deriv_mul_norm_sq_W1p hΦ'_cont hL hΦ'_bdd
  have hGfn_nn : ∀ w, 0 ≤ Gfn w := fun w ↦
    integral_nonneg fun x ↦ mul_nonneg (hΦ'_nn _) (sq_nonneg _)
  let gn : ℕ → ℝ → ℝ := fun n t ↦ Gfn ((hseq n)⁻¹ • ∫ s in t..(t + hseq n), uH1 s)
  let g : ℝ → ℝ := fun t ↦ Gfn (uH1 t)
  have hg_int : IntegrableOn g (Ioo 0 t₁) volume := by
    have hdom : IntegrableOn (fun t ↦ L * ‖TauCeti.W1p.gradient (uH1 t)‖ ^ 2) (Ioo 0 t₁) volume :=
      (hGsq_T.mono_set (Ioo_subset_Ioo_right ht₁.2.le)).const_mul L
    refine hdom.mono'
      (hGfn_cont.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable uH1).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁.2.le) le_rfl)))
      (.of_forall fun t ↦ norm_integral_deriv_mul_norm_sq_le hΦ'_cont hΦ'_nn hΦ'_bdd (uH1 t))
  have hgn_int : ∀ n, IntegrableOn (gn n) (Ioo 0 t₁) volume := fun n ↦
    (hGfn_cont.comp_continuousOn
      (continuousOn_steklov_uH1 hT ht₁.2.le (hh_pos n) (hh_lt n).le uH1)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hgn_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) t₁),
      Tendsto (fun n ↦ gn n t) atTop (𝓝 (g t)) :=
    hns₂_ae.mono fun t ht ↦ (hGfn_cont.tendsto (uH1 t)).comp ht
  let bn : ℕ → ℝ := fun n ↦
    κ * (∫ x in ↑Ω, primitive Φ (u₀ x)) +
      L * (∫ s in Ioo 0 (hseq n), ‖TauCeti.W1p.gradient (uH1 s)‖ ^ 2) +
      M * (∫ z, |β z * u z - F z| ∂parabolicCylinderMeasure ↑Ω (hseq n)) -
      (∫ z, ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), (β (z.1, s) * u (z.1, s) - F (z.1, s))) *
          Φ ((hseq n)⁻¹ * ∫ s in z.2..(z.2 + hseq n), u (z.1, s))
        ∂parabolicCylinderMeasure ↑Ω t₁) -
      κ * (∫ x in ↑Ω, primitive Φ ((hseq n)⁻¹ * ∫ s in t₁..(t₁ + hseq n), u (x, s)))
  let b : ℝ :=
    κ * (∫ x in ↑Ω, primitive Φ (u₀ x)) -
      (∫ z, (β z * u z - F z) * Φ (u z) ∂parabolicCylinderMeasure ↑Ω t₁) -
      κ * (∫ x in ↑Ω, primitive Φ (u (x, t₁)))
  have hbn_lim : Tendsto bn atTop (𝓝 b) := by
    have h1 :=
      ((((tendsto_const_nhds (x := κ * ∫ x in ↑Ω, primitive Φ (u₀ x))).add herr_grad).add
        herr_H).sub hlim_HF).sub hlim_t₁
    simpa only [add_zero] using h1
  have hgn_le_bn : ∀ n, ∫ t in Ioo 0 t₁, gn n t ≤ bn n := fun n ↦ by
    have hid := steklov_energy_identity hN hΩ hT hsol hΦ_cd hΦ_zero hM hL hΦ_bdd hΦ'_bdd
      ht₁.1 ht₁.2 (hh_pos n) (hh_lt n)
    have hinit := initial_convex_bound hN hΩ hT hκ hsol hΦ_cd hΦ_zero hΦ_mono hM hL hΦ_bdd
      hΦ'_bdd (hh_pos n) (by linarith [ht₁.1, hh_lt n])
    dsimp only [gn, Gfn, bn]
    linarith only [hid, hinit]
  have hFatou := integral_le_of_ae_tendsto_of_le_tendsto hgn_int
    (fun n ↦ .of_forall fun t ↦ hGfn_nn _) hg_int hgn_ae hgn_le_bn hbn_lim
  dsimp only [g, Gfn, b] at hFatou
  linarith only [hFatou, hH_drop]

/-! ### Main truncation energy inequalities for De Giorgi–Moser iteration -/

/-- For any weak damped Neumann solution `u` with `F ∈ L²(Q_T)` and any level `k ≥ 0` with
`u₀ ≤ k` a.e. on `Ω`, the truncated excess `w_k = (u - k)⁺` satisfies both the `L^∞(0,T; L²(Ω))`
energy bound and the `L²(0,T; H¹(Ω))` Dirichlet energy bound controlled solely by
`∫_{Q_T} |F| (u - k)⁺`. -/
theorem truncation_energy_inequalities {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hsol : IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1)
    (hF2 : MemLp F 2 (parabolicCylinderMeasure ↑Ω T))
    {k : ℝ} (hk : 0 ≤ k)
    (hu₀_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), u₀ x ≤ k) :
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (κ / 2) * (∫ x in ↑Ω, (max (u (x, t) - k) 0) ^ 2) ≤
        ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T) ∧
    IntegrableOn (fun t ↦
      ‖TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk (uH1 t))‖ ^ 2)
      (Ioo 0 T) volume ∧
    (∫ t in Ioo 0 T,
      ‖TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk (uH1 t))‖ ^ 2) ≤
      ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T := by
  have hΩ_bdd := (isSmoothBoundedDomain_iff.mp hΩ).2.1
  have hfinΩ := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hfinT := isFiniteMeasure_restrict_Ioo T
  have hfinQ := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  have hu_l2 := (isWeakDampedNeumannSolution_iff.mp hsol).2.2.2.2.1
  have hGsq_T : IntegrableOn (fun t ↦ ‖TauCeti.W1p.gradient (uH1 t)‖ ^ 2) (Ioo 0 T) volume :=
    (memLp_norm_gradient_uH1 uH1).integrable_sq
  -- Integrability of `|F| * (u - k)⁺` on `Q_T`.
  have hwk_mem2 : MemLp (fun z ↦ max (u z - k) 0) 2 (parabolicCylinderMeasure ↑Ω T) := by
    refine hu_l2.norm.mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (hu_l2.aestronglyMeasurable.sub aestronglyMeasurable_const))
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (by linarith [le_abs_self (u z)]) (abs_nonneg _)
  have hFw_int : Integrable (fun z ↦ |F z| * max (u z - k) 0)
      (parabolicCylinderMeasure ↑Ω T) := hF2.norm.integrable_mul hwk_mem2
  -- Pointwise convergence of the gradient integrand as `m → ∞` for every `t`.
  let Ggrad : ℝ → ℝ := fun t ↦
    ‖TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top hk (uH1 t))‖ ^ 2
  have hgrad_lim_t : ∀ t : ℝ, Tendsto (fun m : ℕ ↦ ∫ x in ↑Ω,
      truncDeriv k m (TauCeti.W1p.value (uH1 t) x) * ‖TauCeti.W1p.gradient (uH1 t) x‖ ^ 2)
      atTop (𝓝 (Ggrad t)) := fun t ↦ tendsto_truncDeriv_grad_W1p hk (uH1 t)
  -- Continuity of the truncated gradient functional on `W^{1,2}(Ω)`.
  have htrunc_cont : ∀ m : ℕ, Continuous (fun w : TauCeti.W1p volume Ω 2 ↦ ∫ x in ↑Ω,
      truncDeriv k m (TauCeti.W1p.value w x) * ‖TauCeti.W1p.gradient w x‖ ^ 2) := fun m ↦ by
    have h := (continuous_integral_mul_norm_sq (continuous_truncDeriv k m) zero_le_one
      (fun s ↦ by rw [abs_of_nonneg (truncDeriv_nonneg k m s)]; exact truncDeriv_le_one k m s)).comp
      ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.prodMk
        (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous)
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply] using h
  -- Integrability of `Ggrad` on `Ioo 0 T`.
  have hGgrad_int : IntegrableOn Ggrad (Ioo 0 T) volume := by
    have hsm_m : ∀ m : ℕ, AEStronglyMeasurable (fun t ↦ ∫ x in ↑Ω,
        truncDeriv k m (TauCeti.W1p.value (uH1 t) x) * ‖TauCeti.W1p.gradient (uH1 t) x‖ ^ 2)
        (volume.restrict (Ioo 0 T)) := fun m ↦
      (htrunc_cont m).comp_aestronglyMeasurable (Lp.aestronglyMeasurable uH1)
    have hsm : AEStronglyMeasurable Ggrad (volume.restrict (Ioo 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop hsm_m (.of_forall hgrad_lim_t)
    refine hGsq_T.mono' hsm (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_of_tendsto (hgrad_lim_t t)
      (.of_forall fun m ↦ integral_truncDeriv_mul_norm_sq_le m (uH1 t))
  -- Combined inequality at a.e. `t₁ ∈ Ioo 0 T` by passing `m → ∞` on `master_energy_inequality`.
  have hcombined : ∀ᵐ t₁ ∂volume.restrict (Ioo (0 : ℝ) T),
      t₁ ∈ Ioo 0 T ∧
      (κ / 2) * (∫ x in ↑Ω, (max (u (x, t₁) - k) 0) ^ 2) + (∫ t in Ioo 0 t₁, Ggrad t) ≤
        ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T := by
    filter_upwards [exists_ae_pointwise_weak_eq_contDiff hΩ hT hsol] with t₁ hwk
    have ht₁ := hwk.1
    have hdt₁ := hwk.2.1
    have hvt₁ := hwk.2.2.1
    refine ⟨ht₁, ?_⟩
    have hm_bound : ∀ m : ℕ,
        κ * (∫ x in ↑Ω, truncPsi k m (u (x, t₁))) +
          (∫ t in Ioo 0 t₁, ∫ x in ↑Ω,
            truncDeriv k m (TauCeti.W1p.value (uH1 t) x) * ‖TauCeti.W1p.gradient (uH1 t) x‖ ^ 2) ≤
        ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T := fun m ↦ by
      have hΦ_mono : Monotone (truncPhi k m) :=
        monotone_of_deriv_nonneg (contDiff_truncPhi k m).differentiable_one fun s ↦ by
          rw [deriv_truncPhi]; exact truncDeriv_nonneg k m s
      have hΦ_bdd : ∀ r, |truncPhi k m r| ≤ (m + 2 : ℝ) := fun r ↦ by
        rw [abs_of_nonneg (truncPhi_nonneg hk m r)]; exact truncPhi_le_bound hk m r
      have hΦ'_bdd : ∀ r, |deriv (truncPhi k m) r| ≤ 1 := fun r ↦ by
        rw [deriv_truncPhi, abs_of_nonneg (truncDeriv_nonneg k m r)]
        exact truncDeriv_le_one k m r
      have hme := master_energy_inequality hN hΩ hT hκ hsol ht₁ hdt₁ hvt₁
        (contDiff_truncPhi k m) (truncPhi_zero k m) hΦ_mono (by positivity) zero_le_one
        hΦ_bdd hΦ'_bdd
      have hgrad_eq : (∫ t in Ioo 0 t₁, ∫ x in ↑Ω,
            deriv (truncPhi k m) (TauCeti.W1p.value (uH1 t) x) *
              ‖TauCeti.W1p.gradient (uH1 t) x‖ ^ 2) =
          ∫ t in Ioo 0 t₁, ∫ x in ↑Ω,
            truncDeriv k m (TauCeti.W1p.value (uH1 t) x) *
              ‖TauCeti.W1p.gradient (uH1 t) x‖ ^ 2 :=
        congrArg (fun d : ℝ → ℝ ↦ ∫ t in Ioo 0 t₁, ∫ x in ↑Ω,
          d (TauCeti.W1p.value (uH1 t) x) * ‖TauCeti.W1p.gradient (uH1 t) x‖ ^ 2)
          (funext (deriv_truncPhi k m))
      have hpsi_t₁ : ∫ x in ↑Ω, primitive (truncPhi k m) (u (x, t₁)) =
          ∫ x in ↑Ω, truncPsi k m (u (x, t₁)) :=
        integral_congr_ae (.of_forall fun x ↦ (truncPsi_def k m (u (x, t₁))).symm)
      have hu₀_zero : ∫ x in ↑Ω, primitive (truncPhi k m) (u₀ x) = 0 := by
        rw [integral_congr_ae (hu₀_le.mono fun x hx ↦
            (truncPsi_def k m (u₀ x)).symm.trans (truncPsi_eq_zero_of_le hk m hx)),
          integral_zero]
      have hF_le : ∫ z, F z * truncPhi k m (u z) ∂parabolicCylinderMeasure ↑Ω t₁ ≤
          ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T := by
        have hmeas_le : parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) t₁ ≤
            parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T := by
          rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def]
          exact Measure.prod_mono le_rfl
            (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁.2.le) le_rfl)
        have hF_t₁ : Integrable (fun z ↦ F z * truncPhi k m (u z))
            (parabolicCylinderMeasure ↑Ω t₁) := by
          have h1 : Integrable F (parabolicCylinderMeasure ↑Ω t₁) :=
            (hF2.integrable one_le_two).mono_measure hmeas_le
          have hu1 : Integrable u (parabolicCylinderMeasure ↑Ω t₁) :=
            (hu_l2.integrable one_le_two).mono_measure hmeas_le
          refine (h1.abs.const_mul (m + 2 : ℝ)).mono'
            (h1.1.mul ((contDiff_truncPhi k m).continuous.comp_aestronglyMeasurable hu1.1))
            (.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul, mul_comm (m + 2 : ℝ)]
              exact mul_le_mul_of_nonneg_left (hΦ_bdd _) (abs_nonneg _))
        have hFw_t₁ : Integrable (fun z ↦ |F z| * max (u z - k) 0)
            (parabolicCylinderMeasure ↑Ω t₁) :=
          hFw_int.mono_measure hmeas_le
        have hFw_on : IntegrableOn (fun z ↦ |F z| * max (u z - k) 0)
            ((Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Ioo 0 T) (volume.prod volume) := by
          rw [IntegrableOn, ← Measure.prod_restrict, ← parabolicCylinderMeasure_def]
          exact hFw_int
        calc ∫ z, F z * truncPhi k m (u z) ∂parabolicCylinderMeasure ↑Ω t₁
            ≤ ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω t₁ :=
              integral_mono hF_t₁ hFw_t₁ fun z ↦
                (mul_le_mul_of_nonneg_right (le_abs_self _) (truncPhi_nonneg hk m _)).trans
                  (mul_le_mul_of_nonneg_left (truncPhi_le_posPart hk m _) (abs_nonneg _))
          _ ≤ ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T := by
              rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def,
                Measure.prod_restrict, Measure.prod_restrict]
              exact setIntegral_mono_set hFw_on
                (.of_forall fun z ↦ mul_nonneg (abs_nonneg _) (le_max_right _ _))
                (.of_forall (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht₁.2.le)))
      have hκ_psi : κ * (∫ x in ↑Ω, primitive (truncPhi k m) (u (x, t₁))) =
          κ * (∫ x in ↑Ω, truncPsi k m (u (x, t₁))) := congrArg (κ * ·) hpsi_t₁
      have hκ_u₀ : κ * (∫ x in ↑Ω, primitive (truncPhi k m) (u₀ x)) = 0 := by
        rw [hu₀_zero, mul_zero]
      linarith only [hme, hgrad_eq, hκ_psi, hκ_u₀, hF_le]
    -- Pass `m → ∞` on both LHS terms by DCT.
    have hlim_L2 : Tendsto (fun m : ℕ ↦ κ * ∫ x in ↑Ω, truncPsi k m (u (x, t₁))) atTop
        (𝓝 ((κ / 2) * ∫ x in ↑Ω, (max (u (x, t₁) - k) 0) ^ 2)) := by
      have hut_mem : MemLp (fun x ↦ u (x, t₁)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
        (Lp.memLp (TauCeti.W1p.value (uH1 t₁))).ae_eq hvt₁
      have hdom : Integrable (fun x ↦ (1 / 2 : ℝ) * (u (x, t₁)) ^ 2)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
        simpa only [Real.norm_eq_abs, sq_abs] using hut_mem.norm.integrable_sq.const_mul (1 / 2 : ℝ)
      have htruncPsi_cont : ∀ m : ℕ, Continuous (truncPsi k m) := fun m ↦ by
        rw [funext (truncPsi_def k m)]
        exact continuous_primitive (contDiff_truncPhi k m).continuous
      have ht := (tendsto_integral_of_dominated_convergence
        (fun x ↦ (1 / 2 : ℝ) * (u (x, t₁)) ^ 2)
        (fun m ↦ (htruncPsi_cont m).comp_aestronglyMeasurable hut_mem.aestronglyMeasurable)
        hdom
        (fun m ↦ .of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (truncPsi_nonneg hk m _)]
          refine (truncPsi_le_half_sq hk m _).trans
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have h1 : max (u (x, t₁) - k) 0 ≤ |u (x, t₁)| :=
            max_le (by linarith [le_abs_self (u (x, t₁))]) (abs_nonneg _)
          simpa only [sq_abs] using pow_le_pow_left₀ (le_max_right _ _) h1 2)
        (.of_forall fun x ↦ tendsto_truncPsi hk (u (x, t₁)))).const_mul κ
      rw [integral_const_mul] at ht
      simpa only [← mul_assoc, mul_one_div] using ht
    have hlim_grad : Tendsto (fun m : ℕ ↦ ∫ t in Ioo 0 t₁, ∫ x in ↑Ω,
          truncDeriv k m (TauCeti.W1p.value (uH1 t) x) * ‖TauCeti.W1p.gradient (uH1 t) x‖ ^ 2)
        atTop (𝓝 (∫ t in Ioo 0 t₁, Ggrad t)) := by
      have hdom : IntegrableOn (fun t ↦ ‖TauCeti.W1p.gradient (uH1 t)‖ ^ 2) (Ioo 0 t₁) volume :=
        hGsq_T.mono_set (Ioo_subset_Ioo_right ht₁.2.le)
      refine tendsto_integral_of_dominated_convergence
        (fun t ↦ ‖TauCeti.W1p.gradient (uH1 t)‖ ^ 2)
        (fun m ↦ (htrunc_cont m).comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable uH1).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁.2.le) le_rfl)))
        hdom
        (fun m ↦ .of_forall fun t ↦ norm_integral_truncDeriv_mul_norm_sq_le m (uH1 t))
        (.of_forall fun t ↦ hgrad_lim_t t)
    exact le_of_tendsto (hlim_L2.add hlim_grad) (.of_forall hm_bound)
  -- Deduce the three conclusions.
  refine ⟨?_, hGgrad_int, ?_⟩
  · filter_upwards [hcombined] with t₁ hw
    have hbd := hw.2
    have hnn : 0 ≤ ∫ t in Ioo 0 t₁, Ggrad t := integral_nonneg fun _ ↦ sq_nonneg _
    linarith only [hbd, hnn]
  · -- Pick a sequence `tseq n ∈ Ioo (T - T / (n + 2)) T` satisfying `hcombined`, and let `n → ∞`.
    have hex : ∀ n : ℕ, ∃ t₁ ∈ Ioo (T - T / (n + 2 : ℝ)) T,
        t₁ ∈ Ioo 0 T ∧
        (κ / 2) * (∫ x in ↑Ω, (max (u (x, t₁) - k) 0) ^ 2) + (∫ t in Ioo 0 t₁, Ggrad t) ≤
          ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T := fun n ↦ by
      have hpos_len : 0 < T / (n + 2 : ℝ) := div_pos hT (by positivity)
      have hsub : Ioo (T - T / (n + 2 : ℝ)) T ⊆ Ioo 0 T := Ioo_subset_Ioo_left (by
        have hlt : T / (n + 2 : ℝ) < T := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        linarith)
      have hmeas_pos : volume.restrict (Ioo 0 T) (Ioo (T - T / (n + 2 : ℝ)) T) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
          Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have hnot_all : ¬ ∀ᵐ t₁ ∂volume.restrict (Ioo 0 T),
          t₁ ∉ Ioo (T - T / (n + 2 : ℝ)) T := by
        intro h0
        apply hmeas_pos
        exact measure_mono_null (fun _ ht ↦ not_not.mpr ht) h0
      have hfreq : ∃ᶠ t₁ in ae (volume.restrict (Ioo 0 T)),
          t₁ ∈ Ioo (T - T / (n + 2 : ℝ)) T := hnot_all
      exact (hfreq.and_eventually hcombined).exists
    let tseq : ℕ → ℝ := fun n ↦ (hex n).choose
    have htseq_Ioo : ∀ n : ℕ, tseq n ∈ Ioo (T - T / (n + 2 : ℝ)) T :=
      fun n ↦ (hex n).choose_spec.1
    have htseq_IooT : ∀ n, tseq n ∈ Ioo 0 T := fun n ↦ (hex n).choose_spec.2.1
    have htseq_bd : ∀ n,
        (κ / 2) * (∫ x in ↑Ω, (max (u (x, tseq n) - k) 0) ^ 2) +
          (∫ t in Ioo 0 (tseq n), Ggrad t) ≤
        ∫ z, |F z| * max (u z - k) 0 ∂parabolicCylinderMeasure ↑Ω T :=
      fun n ↦ (hex n).choose_spec.2.2
    have htseq_lim : Tendsto tseq atTop (𝓝 T) := by
      have hlo : Tendsto (fun n : ℕ ↦ T - T / (n + 2 : ℝ)) atTop (𝓝 T) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            simp only [Function.comp_def, one_div]; push_cast; ring
        have h1 : Tendsto (fun n : ℕ ↦ T * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
          simpa only [mul_zero] using h0.const_mul T
        have h2 := (tendsto_const_nhds (x := T)).sub h1
        simpa only [sub_zero, mul_one_div] using h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun n ↦ (htseq_Ioo n).1.le) (fun n ↦ (htseq_Ioo n).2.le)
    have hgrad_T_lim : Tendsto (fun n ↦ ∫ t in Ioo 0 (tseq n), Ggrad t)
        atTop (𝓝 (∫ t in Ioo 0 T, Ggrad t)) := by
      have hcongr : ∀ n, ∫ t in Ioo 0 (tseq n), Ggrad t =
          ∫ t in Ioo 0 T, (Ioo 0 (tseq n)).indicator Ggrad t := fun n ↦ by
        rw [integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left (Ioo_subset_Ioo_right (htseq_IooT n).2.le)]
      refine (tendsto_integral_of_dominated_convergence Ggrad
        (fun n ↦ hGgrad_int.1.indicator measurableSet_Ioo) hGgrad_int
        (fun n ↦ .of_forall fun t ↦ by
          by_cases ht : t ∈ Ioo 0 (tseq n)
          · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          · rw [indicator_of_notMem ht, norm_zero]; exact sq_nonneg _) ?_).congr
        fun n ↦ (hcongr n).symm
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htseq_lim.eventually (lt_mem_nhds ht.2)] with n hn
      rw [indicator_of_mem (s := Ioo 0 (tseq n)) ⟨ht.1, hn⟩]
    refine le_of_tendsto hgrad_T_lim (.of_forall fun n ↦ ?_)
    have hnn : 0 ≤ (κ / 2) * ∫ x in ↑Ω, (max (u (x, tseq n) - k) 0) ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith only [htseq_bd n, hnn]

end TauCeti.PDE
