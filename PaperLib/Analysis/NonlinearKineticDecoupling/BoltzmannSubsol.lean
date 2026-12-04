module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannLossHelpers
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannSubsolGain
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannSubsolTriple
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannTransportIneq

/-!
# DiPerna–Lions Subsolution Inequality for Weak $L^1$ Boltzmann Limits

Completes the DiPerna–Lions subsolution half of the renormalized Boltzmann limit proof by passing
to the weak $L^1$ limit in the logarithmically renormalized transport equation for each fixed
$\delta > 0$, converting the resulting distributional transport inequality into characteristic-line
inequalities via `BoltzmannTransportIneq`, and taking $\delta_k \to 0^+$ along an a.e.-convergent
subsequence using Fatou's lemma and dominated convergence.

## Main declarations

- `MeasureTheory.weakBoltzmannLimit_ae_subsol`: for any `W : WeakBoltzmannLimit B f₀` in
  dimension $d \ge 1$ whose collision loss frequency and gain operator are locally integrable
  along almost every characteristic, the full loss operator $Q^-(f_{\mathrm{st}}, f_{\mathrm{st}})$
  is locally integrable along almost every characteristic and $f_{\mathrm{st}}$ (taking value $f_0$
  at $t = 0$) satisfies the characteristic subsolution inequality
  `f(t₂) - f(t₁) ≤ ∫ s in t₁..t₂, Q(f, f)(s, y + s v, v)` for all $0 \le t_1 \le t_2$ outside a
  null set $N \subset \mathbb{R}$ with $0 \notin N$.
-/

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter Topology Set

namespace MeasureTheory

/-! ### Section 1: Elementary Limit Helpers (Weak-Strong Product, $\Gamma_\delta \to \mathrm{id}$)
-/

section SubsolLimitHelpers

/-- Product limit: if `h_n → hbar` weakly in $L^1(\mu)$ with uniform $L^\infty$ bound `|h_n| ≤ Mh`,
`L_n → L` strongly in $L^1(\mu)$ with `0 ≤ L` a.e., and `ψ` is measurable and bounded, then
`∫ h_n * L_n * ψ → ∫ hbar * L * ψ`. -/
private lemma tendsto_integral_mul_of_weakL1_and_L1_bdd {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} {hbar : α → ℝ} {L : ℕ → α → ℝ} {Llim ψ : α → ℝ}
    {Mh Mψ : ℝ} (hMh : 0 ≤ Mh) (hMψ : 0 ≤ Mψ)
    (hh_weak : TendstoWeakL1 μ h hbar)
    (hh_bdd : ∀ n, ∀ᵐ x ∂μ, |h n x| ≤ Mh)
    (hhbar_bdd : ∀ᵐ x ∂μ, |hbar x| ≤ Mh)
    (hL_int : ∀ n, Integrable (L n) μ)
    (hLlim_int : Integrable Llim μ)
    (hLlim_nn : ∀ᵐ x ∂μ, 0 ≤ Llim x)
    (hL_L1 : Tendsto (fun n ↦ ∫ x, |L n x - Llim x| ∂μ) atTop (𝓝 0))
    (hψ_meas : AEStronglyMeasurable ψ μ)
    (hψ_bdd : ∀ᵐ x ∂μ, |ψ x| ≤ Mψ) :
    Tendsto (fun n ↦ ∫ x, h n x * L n x * ψ x ∂μ) atTop
      (𝓝 (∫ x, hbar x * Llim x * ψ x ∂μ)) := by
  have hprod_int : ∀ n, Integrable (fun x ↦ h n x * L n x * ψ x) μ := fun n ↦ by
    refine ((hL_int n).norm.const_mul (Mh * Mψ)).mono'
      (((hh_weak.integrable_seq n).aestronglyMeasurable.mul
        (hL_int n).aestronglyMeasurable).mul hψ_meas) ?_
    filter_upwards [hh_bdd n, hψ_bdd] with x hhx hψx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |h n x| * |L n x| * |ψ x|
        ≤ Mh * |L n x| * Mψ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hhx (abs_nonneg _)) hψx (abs_nonneg _)
            (mul_nonneg hMh (abs_nonneg _))
      _ = Mh * Mψ * |L n x| := by ring
  have hlim_int : Integrable (fun x ↦ hbar x * Llim x * ψ x) μ := by
    refine (hLlim_int.norm.const_mul (Mh * Mψ)).mono'
      ((hh_weak.integrable_limit.aestronglyMeasurable.mul
        hLlim_int.aestronglyMeasurable).mul hψ_meas) ?_
    filter_upwards [hhbar_bdd, hψ_bdd] with x hhx hψx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |hbar x| * |Llim x| * |ψ x|
        ≤ Mh * |Llim x| * Mψ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hhx (abs_nonneg _)) hψx (abs_nonneg _)
            (mul_nonneg hMh (abs_nonneg _))
      _ = Mh * Mψ * |Llim x| := by ring
  have htail_lim : Tendsto (fun K : ℕ ↦ ∫ x, (Llim x - min (Llim x) (K : ℝ)) ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |Llim x|)
      (fun K ↦ hLlim_int.aestronglyMeasurable.sub
        (hLlim_int.aestronglyMeasurable.inf aestronglyMeasurable_const))
      hLlim_int.norm (fun K ↦ hLlim_nn.mono fun x hx ↦ ?_) (hLlim_nn.mono fun x hx ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), abs_of_nonneg hx]
      linarith [le_min hx (Nat.cast_nonneg K)]
    · obtain ⟨K₀, hK₀⟩ := exists_nat_ge (Llim x)
      refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
      have hle : Llim x ≤ (K : ℝ) := hK₀.trans (by exact_mod_cast hK)
      rw [min_eq_left hle, sub_self]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC : 0 < 2 * Mh * Mψ + 1 := by positivity
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_lim)
    (ε / (3 * (2 * Mh * Mψ + 1))) (by positivity)
  have hK_le : ∫ x, (Llim x - min (Llim x) (K : ℝ)) ∂μ < ε / (3 * (2 * Mh * Mψ + 1)) := by
    have h1 := hK K le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  let LK : α → ℝ := fun x ↦ min (Llim x) (K : ℝ)
  have hLK_asm : AEStronglyMeasurable (fun x ↦ LK x * ψ x) μ :=
    (hLlim_int.aestronglyMeasurable.inf aestronglyMeasurable_const).mul hψ_meas
  have hLK_bdd : ∃ C : ℝ, ∀ᵐ x ∂μ, |LK x * ψ x| ≤ C :=
    ⟨(K : ℝ) * Mψ, by
      filter_upwards [hLlim_nn, hψ_bdd] with x hx hψx
      rw [abs_mul, abs_of_nonneg (le_min hx (Nat.cast_nonneg K))]
      exact mul_le_mul (min_le_right _ _) hψx (abs_nonneg _) (Nat.cast_nonneg K)⟩
  have hwk_K := hh_weak.tendsto_integral_mul hLK_asm hLK_bdd
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hwk_K) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hL_L1)
    (ε / (3 * (Mh * Mψ + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have h1_int : Integrable (fun x ↦ h n x * (L n x - Llim x) * ψ x) μ := by
    refine (((hL_int n).sub hLlim_int).norm.const_mul (Mh * Mψ)).mono'
      (((hh_weak.integrable_seq n).aestronglyMeasurable.mul
        ((hL_int n).sub hLlim_int).aestronglyMeasurable).mul hψ_meas) ?_
    filter_upwards [hh_bdd n, hψ_bdd] with x hhx hψx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    calc |h n x| * |L n x - Llim x| * |ψ x|
        ≤ Mh * |L n x - Llim x| * Mψ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hhx (abs_nonneg _)) hψx (abs_nonneg _)
            (mul_nonneg hMh (abs_nonneg _))
      _ = Mh * Mψ * |L n x - Llim x| := by ring
  have htail_int : Integrable (fun x ↦ Llim x - LK x) μ := by
    refine hLlim_int.norm.mono'
      (hLlim_int.aestronglyMeasurable.sub
        (hLlim_int.aestronglyMeasurable.inf aestronglyMeasurable_const))
      (hLlim_nn.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), Real.norm_eq_abs,
      abs_of_nonneg hx]
    linarith [le_min hx (Nat.cast_nonneg K)]
  have h2_int : Integrable (fun x ↦ (h n x - hbar x) * (Llim x - LK x) * ψ x) μ := by
    refine (htail_int.const_mul (2 * Mh * Mψ)).mono'
      ((((hh_weak.integrable_seq n).sub hh_weak.integrable_limit).aestronglyMeasurable.mul
        htail_int.aestronglyMeasurable).mul hψ_meas) ?_
    filter_upwards [hh_bdd n, hhbar_bdd, hLlim_nn, hψ_bdd] with x hhx hbx hx hψx
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (min_le_left (Llim x) (K : ℝ)))]
    have hhb : |h n x - hbar x| ≤ 2 * Mh :=
      (abs_sub _ _).trans (by linarith)
    calc |h n x - hbar x| * (Llim x - LK x) * |ψ x|
        ≤ (2 * Mh) * (Llim x - LK x) * Mψ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hhb (sub_nonneg.mpr (min_le_left _ _)))
            hψx (abs_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_left _ _)))
      _ = 2 * Mh * Mψ * (Llim x - LK x) := by ring
  have h3a_int : Integrable (fun x ↦ h n x * (LK x * ψ x)) μ := by
    rcases hLK_bdd with ⟨C, hC⟩
    refine ((hh_weak.integrable_seq n).norm.const_mul C).mono'
      ((hh_weak.integrable_seq n).aestronglyMeasurable.mul hLK_asm) ?_
    filter_upwards [hC] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h3b_int : Integrable (fun x ↦ hbar x * (LK x * ψ x)) μ := by
    rcases hLK_bdd with ⟨C, hC⟩
    refine (hh_weak.integrable_limit.norm.const_mul C).mono'
      (hh_weak.integrable_limit.aestronglyMeasurable.mul hLK_asm) ?_
    filter_upwards [hC] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h12_int : Integrable (fun x ↦
      h n x * (L n x - Llim x) * ψ x + (h n x - hbar x) * (Llim x - LK x) * ψ x) μ :=
    h1_int.add h2_int
  have h3_int : Integrable (fun x ↦ h n x * (LK x * ψ x) - hbar x * (LK x * ψ x)) μ :=
    h3a_int.sub h3b_int
  have hdecomp : (∫ x, h n x * L n x * ψ x ∂μ) - (∫ x, hbar x * Llim x * ψ x ∂μ) =
      (∫ x, h n x * (L n x - Llim x) * ψ x ∂μ) +
        (∫ x, (h n x - hbar x) * (Llim x - LK x) * ψ x ∂μ) +
        ((∫ x, h n x * (LK x * ψ x) ∂μ) - (∫ x, hbar x * (LK x * ψ x) ∂μ)) := by
    rw [← integral_sub (hprod_int n) hlim_int, ← integral_sub h3a_int h3b_int,
      ← integral_add h1_int h2_int, ← integral_add h12_int h3_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hb1 : |∫ x, h n x * (L n x - Llim x) * ψ x ∂μ| < ε / 3 := by
    have hle : |∫ x, h n x * (L n x - Llim x) * ψ x ∂μ| ≤
        (Mh * Mψ) * ∫ x, |L n x - Llim x| ∂μ := by
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans
        (integral_mono_ae h1_int.abs (((hL_int n).sub hLlim_int).abs.const_mul (Mh * Mψ)) ?_)
      filter_upwards [hh_bdd n, hψ_bdd] with x hhx hψx
      rw [abs_mul, abs_mul]
      calc |h n x| * |L n x - Llim x| * |ψ x|
          ≤ Mh * |L n x - Llim x| * Mψ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hhx (abs_nonneg _)) hψx (abs_nonneg _)
              (mul_nonneg hMh (abs_nonneg _))
        _ = Mh * Mψ * |L n x - Llim x| := by ring
    have h2n := hN₂ n hn2
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h2n
    have hmul : (Mh * Mψ) * ∫ x, |L n x - Llim x| ∂μ <
        (Mh * Mψ + 1) * (ε / (3 * (Mh * Mψ + 1))) := by
      calc (Mh * Mψ) * ∫ x, |L n x - Llim x| ∂μ
          ≤ (Mh * Mψ + 1) * ∫ x, |L n x - Llim x| ∂μ :=
            mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ abs_nonneg _)
        _ < (Mh * Mψ + 1) * (ε / (3 * (Mh * Mψ + 1))) :=
            mul_lt_mul_of_pos_left h2n (by positivity)
    have hsimp : (Mh * Mψ + 1) * (ε / (3 * (Mh * Mψ + 1))) = ε / 3 := by
      have hp : (Mh * Mψ + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hb2 : |∫ x, (h n x - hbar x) * (Llim x - LK x) * ψ x ∂μ| < ε / 3 := by
    have hle : |∫ x, (h n x - hbar x) * (Llim x - LK x) * ψ x ∂μ| ≤
        (2 * Mh * Mψ) * ∫ x, (Llim x - LK x) ∂μ := by
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans
        (integral_mono_ae h2_int.abs (htail_int.const_mul (2 * Mh * Mψ)) ?_)
      filter_upwards [hh_bdd n, hhbar_bdd, hLlim_nn, hψ_bdd] with x hhx hbx hx hψx
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (min_le_left (Llim x) (K : ℝ)))]
      have hhb : |h n x - hbar x| ≤ 2 * Mh := (abs_sub _ _).trans (by linarith)
      calc |h n x - hbar x| * (Llim x - LK x) * |ψ x|
          ≤ (2 * Mh) * (Llim x - LK x) * Mψ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hhb (sub_nonneg.mpr (min_le_left _ _)))
              hψx (abs_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_left _ _)))
        _ = 2 * Mh * Mψ * (Llim x - LK x) := by ring
    have hnn_int : 0 ≤ ∫ x, (Llim x - LK x) ∂μ :=
      integral_nonneg_of_ae (hLlim_nn.mono fun x _ ↦ sub_nonneg.mpr (min_le_left _ _))
    have hmul : (2 * Mh * Mψ) * ∫ x, (Llim x - LK x) ∂μ <
        (2 * Mh * Mψ + 1) * (ε / (3 * (2 * Mh * Mψ + 1))) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hnn_int)
        (mul_lt_mul_of_pos_left hK_le hC)
    have hsimp : (2 * Mh * Mψ + 1) * (ε / (3 * (2 * Mh * Mψ + 1))) = ε / 3 := by
      have hp : (2 * Mh * Mψ + 1 : ℝ) ≠ 0 := hC.ne'
      field_simp
    linarith
  have hb3 : |(∫ x, h n x * (LK x * ψ x) ∂μ) - (∫ x, hbar x * (LK x * ψ x) ∂μ)| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ n hn1
  rw [Real.dist_eq, hdecomp]
  have htri : |(∫ x, h n x * (L n x - Llim x) * ψ x ∂μ) +
        (∫ x, (h n x - hbar x) * (Llim x - LK x) * ψ x ∂μ) +
        ((∫ x, h n x * (LK x * ψ x) ∂μ) - (∫ x, hbar x * (LK x * ψ x) ∂μ))| ≤
      |∫ x, h n x * (L n x - Llim x) * ψ x ∂μ| +
        |∫ x, (h n x - hbar x) * (Llim x - LK x) * ψ x ∂μ| +
        |(∫ x, h n x * (LK x * ψ x) ∂μ) - (∫ x, hbar x * (LK x * ψ x) ∂μ)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Pointwise convergence $\Gamma_\delta(r) = \delta^{-1}\log(1 + \delta r) \to r$ as
$\delta \to 0^+$ along $\delta_k = 1 / (k + 1)$ for any $r \ge 0$. -/
private lemma tendsto_boltzmannGamma_zero {r : ℝ} (hr : 0 ≤ r) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Tendsto (fun j ↦ boltzmannGamma (1 / ((ψ j : ℝ) + 1)) r) atTop (𝓝 r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [boltzmannGamma_apply]
  · have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t * r)) r 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * r) (0 + 1 * r) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const r)
      rw [zero_add, one_mul] at h1
      simpa using h1.log (by norm_num)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    have hδ_zero : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((ψ j : ℝ) + 1)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun j ↦ ne_of_gt (by positivity)⟩
      have hnat : Tendsto (fun j : ℕ ↦ (ψ j : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp hnat).congr fun j ↦ (one_div _).symm
    have hcomp := hslope.comp hδ_zero
    refine hcomp.congr fun j ↦ ?_
    simp [boltzmannGamma_apply, smul_eq_mul]

/-- Compactly supported smooth test function `φ` and its transport derivative `Lφ` are continuous,
bounded, and vanish outside `subsolBox d m` on `(0, ∞) × ℝ^{2d}` for sufficiently large `m`. -/
private lemma test_transport_props {d : ℕ}
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    let E := EuclideanSpace ℝ (Fin d)
    let Lφ : ℝ × (E × E) → ℝ := fun q ↦
      deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2
    Continuous Lφ ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ q, |φ q| ≤ M ∧ |Lφ q| ≤ M) ∧
    ∃ m : ℕ, ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)),
      q ∉ subsolBox d m → φ q = 0 ∧ Lφ q = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Lφ : ℝ × (E × E) → ℝ := fun q ↦
    deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2
  have hLφ_cont : Continuous Lφ := by
    have hfd : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv (by simp)
    have h1 : Continuous (fun q : ℝ × (E × E) ↦ deriv (fun s ↦ φ (s, q.2)) q.1) := by
      have heq : (fun q : ℝ × (E × E) ↦ deriv (fun s ↦ φ (s, q.2)) q.1) =
          fun q ↦ fderiv ℝ φ q (1, (0, 0)) := funext fun q ↦ by
        have hdiff := (hφ_cd.differentiable (by simp)).differentiableAt (x := q)
        have hd : HasDerivAt (fun s : ℝ ↦ (s, q.2)) (1, (0, 0)) q.1 :=
          (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
        exact (hdiff.hasFDerivAt.comp_hasDerivAt q.1 hd).deriv
      rw [heq]; exact hfd.clm_apply continuous_const
    have h2 : Continuous (fun q : ℝ × (E × E) ↦
        fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) := by
      have heq : (fun q : ℝ × (E × E) ↦
          fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) =
          fun q ↦ fderiv ℝ φ q (0, (q.2.2, 0)) := funext fun q ↦ by
        have hdiff := (hφ_cd.differentiable (by simp)).differentiableAt (x := q)
        have hx_d : HasFDerivAt (fun z : E ↦ (q.1, (z, q.2.2)))
            ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))) q.2.1 :=
          (hasFDerivAt_const q.1 q.2.1).prodMk
            ((hasFDerivAt_id q.2.1).prodMk (hasFDerivAt_const q.2.2 q.2.1))
        have hc := hdiff.hasFDerivAt.comp q.2.1 hx_d
        change fderiv ℝ (φ ∘ fun z : E ↦ (q.1, (z, q.2.2))) q.2.1 q.2.2 = _
        rw [hc.fderiv]; simp
      rw [heq]
      exact hfd.clm_apply (continuous_const.prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))
    exact h1.add h2
  have hLφ_zero_of_notMem : ∀ q : ℝ × (E × E), q ∉ tsupport φ → Lφ q = 0 := fun q hnot ↦ by
    have hnb : ∀ᶠ r in 𝓝 q, r ∉ tsupport φ := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
    have h1 : deriv (fun s ↦ φ (s, q.2)) q.1 = 0 := by
      have hcont : ContinuousAt (fun s : ℝ ↦ (s, q.2)) q.1 :=
        (continuous_id.prodMk continuous_const).continuousAt
      have hev : (fun s : ℝ ↦ φ (s, q.2)) =ᶠ[𝓝 q.1] 0 :=
        (hcont.eventually hnb).mono fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
      rw [hev.deriv_eq]; simp
    have h2 : fderiv ℝ (fun z : E ↦ φ (q.1, (z, q.2.2))) q.2.1 = 0 := by
      have hcont : ContinuousAt (fun z : E ↦ (q.1, (z, q.2.2))) q.2.1 :=
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
      have hev : (fun z : E ↦ φ (q.1, (z, q.2.2))) =ᶠ[𝓝 q.2.1] 0 :=
        (hcont.eventually hnb).mono fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      rw [hev.fderiv_eq]; simp
    dsimp only [Lφ]; rw [h1, h2]; simp
  have hLφ_cs : HasCompactSupport Lφ :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs fun q hq ↦ by
      by_contra hnot; exact hq (hLφ_zero_of_notMem q hnot)
  obtain ⟨M₁, hM₁⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
  obtain ⟨M₂, hM₂⟩ := hLφ_cont.bounded_above_of_compact_support hLφ_cs
  let M : ℝ := max (max M₁ M₂) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_le : ∀ q, |φ q| ≤ M ∧ |Lφ q| ≤ M := fun q ↦
    ⟨(Real.norm_eq_abs (φ q) ▸ hM₁ q).trans ((le_max_left M₁ M₂).trans (le_max_left _ 0)),
      (Real.norm_eq_abs (Lφ q) ▸ hM₂ q).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))⟩
  obtain ⟨Rφ, hRφ⟩ := hφ_cs.isBounded.subset_closedBall (0 : ℝ × (E × E))
  obtain ⟨m, hm⟩ := exists_nat_ge Rφ
  refine ⟨hLφ_cont, ⟨M, hM_nn, hM_le⟩, m, fun q hq hnot ↦ ?_⟩
  have hnot_tsupp : q ∉ tsupport φ := fun hmem ↦ hnot (by
    have hnorm : ‖q‖ ≤ Rφ := mem_closedBall_zero_iff.mp (hRφ hmem)
    have hRle : Rφ ≤ (m : ℝ) + 1 := by linarith
    have ht1 : q.1 ≤ (m : ℝ) + 1 :=
      ((le_abs_self q.1).trans (norm_fst_le q)).trans (hnorm.trans hRle)
    have hx1 : ‖q.2.1‖ ≤ (m : ℝ) + 1 :=
      ((norm_fst_le q.2).trans (norm_snd_le q)).trans (hnorm.trans hRle)
    have hv1 : ‖q.2.2‖ ≤ (m : ℝ) + 1 :=
      ((norm_snd_le q.2).trans (norm_snd_le q)).trans (hnorm.trans hRle)
    exact ⟨⟨hq.1, ht1⟩, mem_closedBall_zero_iff.mpr hx1, mem_closedBall_zero_iff.mpr hv1⟩)
  exact ⟨image_eq_zero_of_notMem_tsupport hnot_tsupp, hLφ_zero_of_notMem q hnot_tsupp⟩

/-- Pullback of an a.e. spacetime property on `(0, ∞) × ℝ^{2d}` to characteristic lines
$s \mapsto (s, y + s v, v)$ for a.e. $(y, v) \in \mathbb{R}^{2d}$. -/
private lemma ae_char_of_ae_Ioi_univ {d : ℕ}
    {P : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → Prop}
    (hP : ∀ᵐ q ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ
      (Set.univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))), P q) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), P (s, (p.1 + s • p.2, p.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := galileanSpacetimeEquiv d
  have he_mp := measurePreserving_galileanSpacetime d
  have hpre : e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E))) =
      Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)) := by
    ext ⟨t, ⟨y, v⟩⟩
    exact ⟨fun h ↦ ⟨h.1, trivial⟩, fun h ↦ ⟨h.1, trivial⟩⟩
  have hres := he_mp.restrict_preimage_emb e.measurableEmbedding
    (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)))
  rw [hpre] at hres
  have h1 : ∀ᵐ r : ℝ × (E × E) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E))),
      P (e r) := hres.quasiMeasurePreserving.ae hP
  have h2 : ∀ᵐ r : ℝ × (E × E) ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod volume,
      P (e r) := by
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  have h3 := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h2)
  exact h3.mono fun p hp ↦ hp.mono fun s hs ↦ hs

end SubsolLimitHelpers

/-! ### Section 2: Fixed-$\delta$ Renormalized Characteristic Subsolution Inequality -/

section FixedDeltaSubsol

/-- Passing the weak $L^1$ limit along the extracted subsequence `Φ` in the distributional
transport identity `dampedApprox_gamma_dist_eq` for fixed $\delta > 0$. -/
private lemma fixed_delta_dist_eq {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {δ : ℝ} (hδ : 0 < δ)
    {Φ : ℕ → ℕ} (hΦ : StrictMono Φ)
    {Γbar hbar Qbar : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hhbar_pt : ∀ t x v, 0 ≤ hbar t x v ∧ (0 < t → hbar t x v ≤ δ⁻¹ ∧ hbar t x v ≤ W.fSt t x v))
    (hweak : ∀ m : ℕ,
      TendstoWeakL1 (volume.restrict (subsolBox d m))
        (fun n q ↦ boltzmannGamma δ (W.S.f (Φ n) q.1 q.2.1 q.2.2))
        (fun q ↦ Γbar q.1 q.2.1 q.2.2) ∧
      TendstoWeakL1 (volume.restrict (subsolBox d m))
        (fun n q ↦ dipernaLionsCutoff δ (W.S.f (Φ n) q.1 q.2.1 q.2.2))
        (fun q ↦ hbar q.1 q.2.1 q.2.2) ∧
      TendstoWeakL1 (volume.restrict (subsolBox d m))
        (fun n q ↦ dampedCollisionGainOp B (W.S.idx (Φ n))
            (W.S.f (Φ n) q.1 q.2.1) q.2.2 / (1 + δ * W.S.f (Φ n) q.1 q.2.1 q.2.2))
        (fun q ↦ Qbar q.1 q.2.1 q.2.2))
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        boltzmannGamma δ (f₀ p.1 p.2) * φ (0, p)) +
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))),
        (Γbar q.1 q.2.1 q.2.2 *
            (deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) +
          (Qbar q.1 q.2.1 q.2.2 -
            hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2) * φ q) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Lφ : ℝ × (E × E) → ℝ := fun q ↦
    deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2
  obtain ⟨hLφ_cont, ⟨M, hM_nn, hM_le⟩, m, hbox_zero⟩ := test_transport_props hφ_cd hφ_cs
  let W' := W.subseq hΦ
  have hBm : MeasurableSet (subsolBox d m) := subsolBox_measurableSet d m
  have hBsub : subsolBox d m ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)) := fun q hq ↦
    ⟨hq.1.1, trivial⟩
  have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- Initial trace limit as `n → ∞`
  have hf₀_meas : Measurable (Function.uncurry f₀) := W.fT_zero ▸ W.fT_meas 0 le_rfl
  have hf₀_nn : ∀ x v, 0 ≤ f₀ x v := W.fT_zero ▸ W.fT_nn 0 le_rfl
  have hf₀_int : Integrable (fun p : E × E ↦ f₀ p.1 p.2) volume :=
    W.fT_zero ▸ (W.mass_eq 0 le_rfl).1
  have hinit_lim : Tendsto (fun n ↦ ∫ p : E × E, boltzmannGamma δ (W'.S.f n 0 p.1 p.2) * φ (0, p))
      atTop (𝓝 (∫ p : E × E, boltzmannGamma δ (f₀ p.1 p.2) * φ (0, p))) := by
    have hφ0_cont : Continuous (fun p : E × E ↦ φ (0, p)) :=
      hφ_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hΓ_meas_fn : Measurable (boltzmannGamma δ) :=
      measurable_const.mul (Real.measurable_log.comp
        (measurable_const.add (measurable_const.mul measurable_id)))
    have h0_int : Integrable (fun p : E × E ↦ boltzmannGamma δ (f₀ p.1 p.2) * φ (0, p)) volume := by
      refine (hf₀_int.const_mul M).mono'
        ((hΓ_meas_fn.comp hf₀_meas).mul hφ0_cont.measurable).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boltzmannGamma_nonneg hδ (hf₀_nn p.1 p.2)),
        mul_comm M]
      exact mul_le_mul (boltzmannGamma_le_self hδ (hf₀_nn p.1 p.2)) (hM_le (0, p)).1
        (abs_nonneg _) (hf₀_nn p.1 p.2)
    have hn_int : ∀ n, Integrable
        (fun p : E × E ↦ boltzmannGamma δ (W'.S.f n 0 p.1 p.2) * φ (0, p)) volume := fun n ↦ by
      have hm_n : Measurable (fun p : E × E ↦ W'.S.f n 0 p.1 p.2) :=
        (W'.S.meas n).comp (measurable_const.prodMk measurable_id)
      refine ((W'.S.integrable_slice n le_rfl).const_mul M).mono'
        ((hΓ_meas_fn.comp hm_n).mul hφ0_cont.measurable).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      have hnn := W'.S.nonneg n le_rfl p.1 p.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boltzmannGamma_nonneg hδ hnn), mul_comm M]
      exact mul_le_mul (boltzmannGamma_le_self hδ hnn) (hM_le (0, p)).1 (abs_nonneg _) hnn
    have hbound : ∀ n, |(∫ p : E × E, boltzmannGamma δ (W'.S.f n 0 p.1 p.2) * φ (0, p)) -
        (∫ p : E × E, boltzmannGamma δ (f₀ p.1 p.2) * φ (0, p))| ≤
        M * ∫ p : E × E, |W'.S.f n 0 p.1 p.2 - f₀ p.1 p.2| := fun n ↦ by
      rw [← integral_sub (hn_int n) h0_int, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono ((hn_int n).sub h0_int).abs
          (((W'.S.integrable_slice n le_rfl).sub hf₀_int).abs.const_mul M) fun p ↦ ?_)
      rw [← sub_mul, abs_mul, mul_comm M]
      exact mul_le_mul
        (abs_boltzmannGamma_sub_le hδ (W'.S.nonneg n le_rfl p.1 p.2) (hf₀_nn p.1 p.2))
        (hM_le (0, p)).1 (abs_nonneg _) (abs_nonneg _)
    have hL1 : Tendsto (fun n ↦ M * ∫ p : E × E, |W'.S.f n 0 p.1 p.2 - f₀ p.1 p.2|)
        atTop (𝓝 0) := by
      simpa using W'.S.init_L1.const_mul M
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ abs_nonneg _) hbound hL1)
  -- Box weak limits for `Γ`, `Q^+/(1+δf)`, and `h_δ * L_n`
  rcases hweak m with ⟨hΓ_wk, hh_wk, hQ_wk⟩
  have hΓ_lim := hΓ_wk.tendsto_integral_mul hLφ_cont.aestronglyMeasurable
    ⟨M, Eventually.of_forall fun q ↦ (hM_le q).2⟩
  have hQ_lim := hQ_wk.tendsto_integral_mul hφ_cd.continuous.aestronglyMeasurable
    ⟨M, Eventually.of_forall fun q ↦ (hM_le q).1⟩
  have hL_L1 : Tendsto (fun n ↦ ∫ q in subsolBox d m,
      |dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 -
        boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2|) atTop (𝓝 0) :=
    (weakBoltzmannLimit_tendsto_L1_lossFreq hd hB W' hR hR hR).2
  have hL_lim : Tendsto (fun n ↦ ∫ q in subsolBox d m,
        dipernaLionsCutoff δ (W'.S.f n q.1 q.2.1 q.2.2) *
          dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 * φ q) atTop
      (𝓝 (∫ q in subsolBox d m,
        hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 * φ q)) := by
    refine tendsto_integral_mul_of_weakL1_and_L1_bdd (inv_nonneg.mpr hδ.le) hM_nn hh_wk
      (fun n ↦ (ae_restrict_mem hBm).mono fun q hq ↦ by
        have hnn := W'.S.nonneg n hq.1.1.le q.2.1 q.2.2
        rw [abs_of_nonneg (dipernaLionsCutoff_nonneg hδ hnn)]
        exact dipernaLionsCutoff_le_inv hδ hnn)
      ((ae_restrict_mem hBm).mono fun q hq ↦ by
        have hp := hhbar_pt q.1 q.2.1 q.2.2
        rw [abs_of_nonneg hp.1]; exact (hp.2 hq.1.1).1)
      (fun n ↦ (integrableOn_dampedLossFreq_slab hB W' hR hR n).2)
      (weakBoltzmannLimit_integrableOn_lossFreq_subsolBox hB W m)
      (Eventually.of_forall fun q ↦ boltzmannLossFreq_nonneg hB (W.fSt_nn q.1 q.2.1) q.2.2)
      hL_L1 hφ_cd.continuous.aestronglyMeasurable (Eventually.of_forall fun q ↦ (hM_le q).1)
  -- For each `n`, the spacetime integral over `Ioi 0 ×ˢ univ` equals the sum of the 3 box integrals
  have hterm_eq : ∀ n,
      (∫ p : E × E, boltzmannGamma δ (W'.S.f n 0 p.1 p.2) * φ (0, p)) +
        ((∫ q in subsolBox d m, boltzmannGamma δ (W'.S.f n q.1 q.2.1 q.2.2) * Lφ q) +
          ((∫ q in subsolBox d m,
              (dampedCollisionGainOp B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 /
                (1 + δ * W'.S.f n q.1 q.2.1 q.2.2)) * φ q) -
            (∫ q in subsolBox d m,
              dipernaLionsCutoff δ (W'.S.f n q.1 q.2.1 q.2.2) *
                dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 * φ q))) = 0 :=
    fun n ↦ by
      have h1_int : IntegrableOn (fun q : ℝ × (E × E) ↦
          boltzmannGamma δ (W'.S.f n q.1 q.2.1 q.2.2) * Lφ q) (subsolBox d m) volume := by
        refine ((hΓ_wk.integrable_seq n).norm.const_mul M).mono'
          ((hΓ_wk.integrable_seq n).aestronglyMeasurable.mul
            hLφ_cont.aestronglyMeasurable) (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_le q).2 (abs_nonneg _)
      have h2_int : IntegrableOn (fun q : ℝ × (E × E) ↦
          (dampedCollisionGainOp B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 /
            (1 + δ * W'.S.f n q.1 q.2.1 q.2.2)) * φ q) (subsolBox d m) volume := by
        refine ((hQ_wk.integrable_seq n).norm.const_mul M).mono'
          ((hQ_wk.integrable_seq n).aestronglyMeasurable.mul
            hφ_cd.continuous.aestronglyMeasurable) (Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_le q).1 (abs_nonneg _)
      have h3_int : IntegrableOn (fun q : ℝ × (E × E) ↦
          dipernaLionsCutoff δ (W'.S.f n q.1 q.2.1 q.2.2) *
            dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 * φ q)
          (subsolBox d m) volume := by
        have hLn := (integrableOn_dampedLossFreq_slab (Rx := (m : ℝ) + 1) hB W' hR hR n).2
        refine (hLn.norm.const_mul (δ⁻¹ * M)).mono'
          (((hh_wk.integrable_seq n).aestronglyMeasurable.mul hLn.aestronglyMeasurable).mul
            hφ_cd.continuous.aestronglyMeasurable) ((ae_restrict_mem hBm).mono fun q hq ↦ ?_)
        have hnn := W'.S.nonneg n hq.1.1.le q.2.1 q.2.2
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg (dipernaLionsCutoff_nonneg hδ hnn)]
        calc dipernaLionsCutoff δ (W'.S.f n q.1 q.2.1 q.2.2) *
              |dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2| * |φ q|
            ≤ δ⁻¹ * |dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2| * M :=
              mul_le_mul (mul_le_mul_of_nonneg_right (dipernaLionsCutoff_le_inv hδ hnn)
                (abs_nonneg _)) (hM_le q).1 (abs_nonneg _)
                (mul_nonneg (inv_nonneg.mpr hδ.le) (abs_nonneg _))
          _ = δ⁻¹ * M * |dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2| := by
              ring
      have hbox_eq : (∫ q in subsolBox d m,
            (boltzmannGamma δ (W'.S.f n q.1 q.2.1 q.2.2) * Lφ q +
              (dampedCollisionGainOp B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 /
                  (1 + δ * W'.S.f n q.1 q.2.1 q.2.2) -
                dipernaLionsCutoff δ (W'.S.f n q.1 q.2.1 q.2.2) *
                  dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2) * φ q)) =
          ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)),
            (boltzmannGamma δ (W'.S.f n q.1 q.2.1 q.2.2) * Lφ q +
              (dampedCollisionGainOp B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 /
                  (1 + δ * W'.S.f n q.1 q.2.1 q.2.2) -
                dipernaLionsCutoff δ (W'.S.f n q.1 q.2.1 q.2.2) *
                  dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2) * φ q) := by
        symm
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet hBsub
          (Eventually.of_forall fun q hq ↦ ?_)
        have h0 := hbox_zero q hq.1 hq.2
        have hL0 : Lφ q = 0 := h0.2
        rw [h0.1, hL0]; ring
      have h23_int : IntegrableOn (fun q : ℝ × (E × E) ↦
          (dampedCollisionGainOp B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 /
              (1 + δ * W'.S.f n q.1 q.2.1 q.2.2)) * φ q -
            dipernaLionsCutoff δ (W'.S.f n q.1 q.2.1 q.2.2) *
              dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 * φ q)
          (subsolBox d m) volume := h2_int.sub h3_int
      have hcomb : (∫ q in subsolBox d m, boltzmannGamma δ (W'.S.f n q.1 q.2.1 q.2.2) * Lφ q) +
          ((∫ q in subsolBox d m,
              (dampedCollisionGainOp B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 /
                (1 + δ * W'.S.f n q.1 q.2.1 q.2.2)) * φ q) -
            (∫ q in subsolBox d m,
              dipernaLionsCutoff δ (W'.S.f n q.1 q.2.1 q.2.2) *
                dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 * φ q)) =
          ∫ q in subsolBox d m,
            (boltzmannGamma δ (W'.S.f n q.1 q.2.1 q.2.2) * Lφ q +
              (dampedCollisionGainOp B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2 /
                  (1 + δ * W'.S.f n q.1 q.2.1 q.2.2) -
                dipernaLionsCutoff δ (W'.S.f n q.1 q.2.1 q.2.2) *
                  dampedCollisionLossFreq B (W'.S.idx n) (W'.S.f n q.1 q.2.1) q.2.2) * φ q) := by
        rw [← integral_sub h2_int h3_int, ← integral_add h1_int h23_int]
        exact integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
      rw [hcomb, hbox_eq]
      exact dampedApprox_gamma_dist_eq hB W' hδ n hφ_cd hφ_cs
  have hsum_lim := hinit_lim.add (hΓ_lim.add (hQ_lim.sub hL_lim))
  have hlim_zero : (∫ p : E × E, boltzmannGamma δ (f₀ p.1 p.2) * φ (0, p)) +
      ((∫ q in subsolBox d m, Γbar q.1 q.2.1 q.2.2 * Lφ q) +
        ((∫ q in subsolBox d m, Qbar q.1 q.2.1 q.2.2 * φ q) -
          (∫ q in subsolBox d m,
            hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 * φ q))) = 0 :=
    tendsto_nhds_unique hsum_lim
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hterm_eq n).symm)
  -- Recombine the 3 limit box integrals into the single spacetime integral over `Ioi 0 ×ˢ univ`
  have hL1_int : IntegrableOn (fun q : ℝ × (E × E) ↦ Γbar q.1 q.2.1 q.2.2 * Lφ q)
      (subsolBox d m) volume := by
    refine (hΓ_wk.integrable_limit.norm.const_mul M).mono'
      (hΓ_wk.integrable_limit.aestronglyMeasurable.mul hLφ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM_le q).2 (abs_nonneg _)
  have hL2_int : IntegrableOn (fun q : ℝ × (E × E) ↦ Qbar q.1 q.2.1 q.2.2 * φ q)
      (subsolBox d m) volume := by
    refine (hQ_wk.integrable_limit.norm.const_mul M).mono'
      (hQ_wk.integrable_limit.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM_le q).1 (abs_nonneg _)
  have hL3_int : IntegrableOn (fun q : ℝ × (E × E) ↦
      hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 * φ q)
      (subsolBox d m) volume := by
    have hLlim := weakBoltzmannLimit_integrableOn_lossFreq_subsolBox hB W m
    refine (hLlim.norm.const_mul (δ⁻¹ * M)).mono'
      ((hh_wk.integrable_limit.aestronglyMeasurable.mul hLlim.aestronglyMeasurable).mul
        hφ_cd.continuous.aestronglyMeasurable) ((ae_restrict_mem hBm).mono fun q hq ↦ ?_)
    have hp := hhbar_pt q.1 q.2.1 q.2.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_of_nonneg hp.1]
    calc hbar q.1 q.2.1 q.2.2 * |boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2| * |φ q|
        ≤ δ⁻¹ * |boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2| * M :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hp.2 hq.1.1).1 (abs_nonneg _)) (hM_le q).1
            (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hδ.le) (abs_nonneg _))
      _ = δ⁻¹ * M * |boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2| := by ring
  have hL23_int : IntegrableOn (fun q : ℝ × (E × E) ↦
      Qbar q.1 q.2.1 q.2.2 * φ q -
        hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 * φ q)
      (subsolBox d m) volume := hL2_int.sub hL3_int
  have hlim_box_eq : (∫ q in subsolBox d m, Γbar q.1 q.2.1 q.2.2 * Lφ q) +
      ((∫ q in subsolBox d m, Qbar q.1 q.2.1 q.2.2 * φ q) -
        (∫ q in subsolBox d m,
          hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 * φ q)) =
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)),
        (Γbar q.1 q.2.1 q.2.2 * Lφ q +
          (Qbar q.1 q.2.1 q.2.2 -
            hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2) * φ q) := by
    rw [← integral_sub hL2_int hL3_int, ← integral_add hL1_int hL23_int]
    calc (∫ q in subsolBox d m,
            (Γbar q.1 q.2.1 q.2.2 * Lφ q +
              (Qbar q.1 q.2.1 q.2.2 * φ q -
                hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 * φ q)))
        = ∫ q in subsolBox d m,
            (Γbar q.1 q.2.1 q.2.2 * Lφ q +
              (Qbar q.1 q.2.1 q.2.2 -
                hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2) * φ q) :=
          integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
      _ = ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)),
            (Γbar q.1 q.2.1 q.2.2 * Lφ q +
              (Qbar q.1 q.2.1 q.2.2 -
                hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2) * φ q) := by
          symm
          refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet hBsub
            (Eventually.of_forall fun q hq ↦ ?_)
          have h0 := hbox_zero q hq.1 hq.2
          have hL0 : Lφ q = 0 := h0.2
          rw [h0.1, hL0]; ring
  rw [← hlim_box_eq]
  exact hlim_zero

/-- For any fixed $\delta > 0$, combining `weakBoltzmannLimit_exists_gamma_weak_triple`,
`weakBoltzmannLimit_gainWeakLimit_le`, `fixed_delta_dist_eq`, and the two distributional
characteristic transport theorems yields a renormalized triple `(Γbar, hbar, Qbar)` satisfying the
characteristic subsolution inequality with RHS `Q^+(f_st) - hbar * L(f_st)` for a.e. `(y, v)`. -/
private lemma fixed_delta_char_subsol {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    (hchar_gl : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ T : ℝ, 0 < T →
        IntervalIntegrable
          (fun s ↦ boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T ∧
        IntervalIntegrable
          (fun s ↦ boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Γbar hbar : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Γbar q.1 q.2.1 q.2.2) ∧
      Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        hbar q.1 q.2.1 q.2.2) ∧
      (∀ t x v, 0 ≤ Γbar t x v ∧ (0 < t → Γbar t x v ≤ W.fSt t x v)) ∧
      (∀ t x v, 0 ≤ hbar t x v ∧ (0 < t → hbar t x v ≤ δ⁻¹ ∧ hbar t x v ≤ W.fSt t x v)) ∧
      (∀ m : ℕ, ∀ L : ℝ, 2 ≤ L →
        (∫ q in subsolBox d m, |W.fSt q.1 q.2.1 q.2.2 - Γbar q.1 q.2.1 q.2.2|) ≤
          ((m : ℝ) + 1) * ((δ / 2) * L * W.S.C₀ + W.S.cLog / Real.log L) ∧
        (∫ q in subsolBox d m, |W.fSt q.1 q.2.1 q.2.2 - hbar q.1 q.2.1 q.2.2|) ≤
          ((m : ℝ) + 1) * (δ * L * W.S.C₀ + W.S.cLog / Real.log L)) ∧
      (∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
        ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∉ N ∧
          ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ), t₁ ∉ N → t₂ ∉ N → t₁ ≤ t₂ →
            (if t₂ = 0 then boltzmannGamma δ (f₀ p.1 p.2) else Γbar t₂ (p.1 + t₂ • p.2) p.2) -
              (if t₁ = 0 then boltzmannGamma δ (f₀ p.1 p.2) else Γbar t₁ (p.1 + t₁ • p.2) p.2) ≤
              ∫ s in t₁..t₂, (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 -
                hbar s (p.1 + s • p.2) p.2 *
                  boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨Φ, Γbar, hbar, Qbar, hΦ, hΓ_meas, hh_meas, hQ_meas, hΓ_pt, hh_pt, hQ_pt, hweak,
      happrox⟩ :=
    weakBoltzmannLimit_exists_gamma_weak_triple hd hB W hδ
  let W' := W.subseq hΦ
  have hQ_le_ae : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Qbar q.1 q.2.1 q.2.2 ≤ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 :=
    weakBoltzmannLimit_gainWeakLimit_le hd hB W' hδ hQ_meas (fun m ↦ (hweak m).2.2)
  let R : ℝ → E → E → ℝ := fun t x v ↦
    Qbar t x v - hbar t x v * boltzmannLossFreq B (W.fSt t x) v
  have hL_meas : Measurable (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2) :=
    measurable_boltzmannLossFreq_spacetime hB W.fSt_meas
  have hR_meas : Measurable (fun q : ℝ × (E × E) ↦ R q.1 q.2.1 q.2.2) :=
    hQ_meas.sub (hh_meas.mul hL_meas)
  have hΓ_loc_Ici : LocallyIntegrableOn (fun q : ℝ × (E × E) ↦ Γbar q.1 q.2.1 q.2.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) volume :=
    locallyIntegrableOn_Ici_univ_of_subsolBox fun m ↦ (hweak m).1.integrable_limit
  have hR_loc_Ici : LocallyIntegrableOn (fun q : ℝ × (E × E) ↦ R q.1 q.2.1 q.2.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) volume := by
    refine locallyIntegrableOn_Ici_univ_of_subsolBox fun m ↦ ?_
    have hL_int := weakBoltzmannLimit_integrableOn_lossFreq_subsolBox hB W m
    have hhL_int : IntegrableOn
        (fun q : ℝ × (E × E) ↦ hbar q.1 q.2.1 q.2.2 * boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2)
        (subsolBox d m) volume := by
      refine (hL_int.norm.const_mul δ⁻¹).mono'
        (hh_meas.mul hL_meas).aestronglyMeasurable
        ((ae_restrict_mem (subsolBox_measurableSet d m)).mono fun q hq ↦ ?_)
      have hp := hh_pt q.1 q.2.1 q.2.2
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hp.1]
      exact mul_le_mul_of_nonneg_right (hp.2 hq.1.1).1 (abs_nonneg _)
    exact (hweak m).2.2.integrable_limit.sub hhL_int
  have hΓ_loc_Ioi : LocallyIntegrableOn (fun q : ℝ × (E × E) ↦ Γbar q.1 q.2.1 q.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume :=
    hΓ_loc_Ici.mono_set (Set.prod_mono Set.Ioi_subset_Ici_self Subset.rfl)
  have hR_loc_Ioi : LocallyIntegrableOn (fun q : ℝ × (E × E) ↦ R q.1 q.2.1 q.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume :=
    hR_loc_Ici.mono_set (Set.prod_mono Set.Ioi_subset_Ici_self Subset.rfl)
  -- Initial data `u₀ = boltzmannGamma δ ∘ f₀`
  let u₀ : E → E → ℝ := fun x v ↦ boltzmannGamma δ (f₀ x v)
  have hf₀_meas : Measurable (Function.uncurry f₀) := W.fT_zero ▸ W.fT_meas 0 le_rfl
  have hf₀_nn : ∀ x v, 0 ≤ f₀ x v := W.fT_zero ▸ W.fT_nn 0 le_rfl
  have hf₀_int : Integrable (fun p : E × E ↦ f₀ p.1 p.2) volume :=
    W.fT_zero ▸ (W.mass_eq 0 le_rfl).1
  have hu₀_meas : Measurable (Function.uncurry u₀) :=
    (measurable_const.mul (Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul measurable_id)))).comp hf₀_meas
  have hu₀_int : Integrable (Function.uncurry u₀) volume := by
    refine hf₀_int.mono' hu₀_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair,
      abs_of_nonneg (boltzmannGamma_nonneg hδ (hf₀_nn p.1 p.2))]
    exact boltzmannGamma_le_self hδ (hf₀_nn p.1 p.2)
  -- Apply both characteristic transport theorems
  have hchar_pos := ae_le_characteristic_integral_of_transport_dist_le hΓ_meas hR_meas
    hΓ_loc_Ioi hR_loc_Ioi fun φ hφ_cd hφ_cs hφ_tsupp _ ↦ by
      have h0 := fixed_delta_dist_eq hd hB W hδ hΦ hh_pt hweak hφ_cd hφ_cs
      have hinit0 : (∫ p : E × E, boltzmannGamma δ (f₀ p.1 p.2) * φ (0, p)) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun p ↦ ?_)
        have hnot : ((0 : ℝ), p) ∉ tsupport φ := fun hmem ↦ (lt_irrefl (0 : ℝ)) (hφ_tsupp hmem).1
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
        rfl
      rw [hinit0, zero_add] at h0
      have hfull_eq : (∫ q, (Γbar q.1 q.2.1 q.2.2 *
            (deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) + R q.1 q.2.1 q.2.2 * φ q)) =
          ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)),
            (Γbar q.1 q.2.1 q.2.2 *
              (deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) + R q.1 q.2.1 q.2.2 * φ q) := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_
        have hnot : q ∉ tsupport φ := fun hmem ↦ hq (hφ_tsupp hmem)
        have hnb : ∀ᶠ r in 𝓝 q, r ∉ tsupport φ :=
          (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
        have hφ0 : φ q = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hd1 : deriv (fun s ↦ φ (s, q.2)) q.1 = 0 := by
          have hev : (fun s : ℝ ↦ φ (s, q.2)) =ᶠ[𝓝 q.1] 0 :=
            ((continuous_id.prodMk continuous_const).continuousAt.eventually hnb).mono
              fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
          rw [hev.deriv_eq]; simp
        have hd2 : fderiv ℝ (fun z : E ↦ φ (q.1, (z, q.2.2))) q.2.1 = 0 := by
          have hev : (fun z : E ↦ φ (q.1, (z, q.2.2))) =ᶠ[𝓝 q.2.1] 0 :=
            ((continuous_const.prodMk
              (continuous_id.prodMk continuous_const)).continuousAt.eventually hnb).mono
              fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
          rw [hev.fderiv_eq]; simp
        rw [hφ0, hd1, hd2]; simp
      rw [hfull_eq, h0]
  have hchar_zero := ae_le_characteristic_integral_zero_of_transport_dist_le hu₀_meas
    hu₀_int.locallyIntegrable hΓ_meas hR_meas hΓ_loc_Ici hR_loc_Ici fun φ hφ_cd hφ_cs _ ↦ by
      rw [fixed_delta_dist_eq hd hB W hδ hΦ hh_pt hweak hφ_cd hφ_cs]
  have hQ_char_ae := ae_char_of_ae_Ioi_univ hQ_le_ae
  refine ⟨Γbar, hbar, hΓ_meas, hh_meas, hΓ_pt, hh_pt, happrox, ?_⟩
  filter_upwards [hchar_gl, hchar_pos, hchar_zero, hQ_char_ae] with
    p hgl ⟨_, _, Npos, hNpos_null, hpos_le⟩ ⟨_, hR_loc_p, hzero_ae⟩ hQp_ae
  -- Extract null set `N0 ⊂ (0, ∞)` where the `t₁ = 0` inequality fails
  let N0 : Set ℝ := {t : ℝ | 0 < t ∧
    ¬ (Γbar t (p.1 + t • p.2) p.2 - u₀ p.1 p.2 ≤ ∫ s in (0 : ℝ)..t, R s (p.1 + s • p.2) p.2)}
  have hN0_null : volume N0 = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hzero_ae
    refine measure_mono_null (fun t ht ↦ ?_) hzero_ae
    intro hmem
    exact ht.2 (hmem ht.1)
  let N : Set ℝ := (Npos ∪ N0) \ {(0 : ℝ)}
  have hN_null : volume N = 0 :=
    measure_mono_null Set.sdiff_subset (measure_union_null hNpos_null hN0_null)
  have h0_notMem : (0 : ℝ) ∉ N := fun h ↦ h.2 rfl
  refine ⟨N, hN_null, h0_notMem, fun t₁ ht₁ t₂ ht₂ h1N h2N h12 ↦ ?_⟩
  have hchar_cont : Continuous (fun s : ℝ ↦ (s, (p.1 + s • p.2, p.2))) := by fun_prop
  -- Interval integrability on `t₁..t₂` for `R`, `boltzmannGainOp`, and `hbar * L`
  have hR_ii : IntervalIntegrable (fun s ↦ R s (p.1 + s • p.2) p.2) volume t₁ t₂ := by
    have hIcc_sub : Set.Icc t₁ t₂ ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ ht₁.trans hs.1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mpr
      (IntegrableOn.mono_set (hR_loc_p.integrableOn_compact_subset hIcc_sub isCompact_Icc)
        Set.Ioc_subset_Icc_self)
  have hT_pos : 0 < t₂ + 1 := by linarith [ht₁.trans h12]
  have hsub_uIcc : Set.uIcc t₁ t₂ ⊆ Set.uIcc (0 : ℝ) (t₂ + 1) := by
    rw [Set.uIcc_of_le h12, Set.uIcc_of_le hT_pos.le]
    exact Set.Icc_subset_Icc ht₁ (by linarith)
  have hG_ii : IntervalIntegrable
      (fun s ↦ boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2) volume t₁ t₂ :=
    (hgl (t₂ + 1) hT_pos).2.mono_set hsub_uIcc
  have hL_ii : IntervalIntegrable
      (fun s ↦ boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) volume t₁ t₂ :=
    (hgl (t₂ + 1) hT_pos).1.mono_set hsub_uIcc
  have hhL_ii : IntervalIntegrable
      (fun s ↦ hbar s (p.1 + s • p.2) p.2 *
        boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mp hL_ii).norm.const_mul δ⁻¹
      |>.mono' ((hh_meas.comp hchar_cont.measurable).mul
        (hL_meas.comp hchar_cont.measurable)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have hs_pos : 0 < s := lt_of_le_of_lt ht₁ hs.1
    have hp := hh_pt s (p.1 + s • p.2) p.2
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact mul_le_mul_of_nonneg_right (hp.2 hs_pos).1 (abs_nonneg _)
  have hR_le_rhs : (∫ s in t₁..t₂, R s (p.1 + s • p.2) p.2) ≤
      ∫ s in t₁..t₂, (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 -
        hbar s (p.1 + s • p.2) p.2 * boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) := by
    rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le h12]
    have hIoc_Ioi : Set.Ioc t₁ t₂ ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦ lt_of_le_of_lt ht₁ hs.1
    refine integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mp hR_ii)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mp (hG_ii.sub hhL_ii))
      ((ae_restrict_of_ae_restrict_of_subset hIoc_Ioi hQp_ae).mono fun s hs ↦ by
        dsimp only [R]; linarith)
  rcases eq_or_lt_of_le ht₁ with h1eq | ht1_pos
  · subst h1eq
    rcases eq_or_lt_of_le ht₂ with h2eq | ht2_pos
    · subst h2eq; simp
    · simp only [↓reduceIte, ht2_pos.ne']
      have hnotN0 : t₂ ∉ N0 := fun hmem ↦ h2N ⟨Or.inr hmem, ht2_pos.ne'⟩
      have h0le : Γbar t₂ (p.1 + t₂ • p.2) p.2 - u₀ p.1 p.2 ≤
          ∫ s in (0 : ℝ)..t₂, R s (p.1 + s • p.2) p.2 := by
        by_contra hlt; exact hnotN0 ⟨ht2_pos, hlt⟩
      exact h0le.trans hR_le_rhs
  · have ht2_pos : 0 < t₂ := lt_of_lt_of_le ht1_pos h12
    simp only [ht1_pos.ne', ht2_pos.ne', ↓reduceIte]
    have hnot1 : t₁ ∉ Npos := fun hmem ↦ h1N ⟨Or.inl hmem, ht1_pos.ne'⟩
    have hnot2 : t₂ ∉ Npos := fun hmem ↦ h2N ⟨Or.inl hmem, ht2_pos.ne'⟩
    exact (hpos_le t₁ ht1_pos t₂ ht2_pos hnot1 hnot2 h12).trans hR_le_rhs

end FixedDeltaSubsol

/-! ### Section 3: Main Theorem — Passing $\delta_k \to 0^+$ (Fatou + DCT) -/

section MainSubsolTheorem

/-- **DiPerna–Lions Characteristic Subsolution Theorem**: for any weak $L^1$ Boltzmann limit
`W : WeakBoltzmannLimit B f₀` in dimension $d \ge 1$ whose collision loss frequency and gain
operator are locally integrable along almost every characteristic, the full loss operator
$Q^-(f_{\mathrm{st}}, f_{\mathrm{st}})$ is also locally integrable along almost every
characteristic, and $f_{\mathrm{st}}$ (taking value $f_0$ at $t = 0$) satisfies the characteristic
subsolution inequality
$f(t_2, y + t_2 v, v) - f(t_1, y + t_1 v, v) \le \int_{t_1}^{t_2} Q(f, f)(s, y + s v, v)\,ds$
for all $0 \le t_1 \le t_2$ outside a null set $N \subset \mathbb{R}$ with $0 \notin N$. -/
theorem weakBoltzmannLimit_ae_subsol {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    (hchar_gl : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ T : ℝ, 0 < T →
        IntervalIntegrable
          (fun s ↦ boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T ∧
        IntervalIntegrable
          (fun s ↦ boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      (∀ T : ℝ, 0 < T →
        IntervalIntegrable
          (fun s ↦ boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T) ∧
      ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∉ N ∧
        ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ), t₁ ∉ N → t₂ ∉ N → t₁ ≤ t₂ →
          (if t₂ = 0 then f₀ p.1 p.2 else W.fSt t₂ (p.1 + t₂ • p.2) p.2) -
            (if t₁ = 0 then f₀ p.1 p.2 else W.fSt t₁ (p.1 + t₁ • p.2) p.2) ≤
            ∫ s in t₁..t₂, boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hstep : ∀ k : ℕ, ∃ (Γbar hbar : ℝ → E → E → ℝ),
      Measurable (fun q : ℝ × (E × E) ↦ Γbar q.1 q.2.1 q.2.2) ∧
      Measurable (fun q : ℝ × (E × E) ↦ hbar q.1 q.2.1 q.2.2) ∧
      (∀ t x v, 0 ≤ Γbar t x v ∧ (0 < t → Γbar t x v ≤ W.fSt t x v)) ∧
      (∀ t x v, 0 ≤ hbar t x v ∧ (0 < t → hbar t x v ≤ (δ k)⁻¹ ∧ hbar t x v ≤ W.fSt t x v)) ∧
      (∀ m : ℕ, ∀ L : ℝ, 2 ≤ L →
        (∫ q in subsolBox d m, |W.fSt q.1 q.2.1 q.2.2 - Γbar q.1 q.2.1 q.2.2|) ≤
          ((m : ℝ) + 1) * ((δ k / 2) * L * W.S.C₀ + W.S.cLog / Real.log L) ∧
        (∫ q in subsolBox d m, |W.fSt q.1 q.2.1 q.2.2 - hbar q.1 q.2.1 q.2.2|) ≤
          ((m : ℝ) + 1) * (δ k * L * W.S.C₀ + W.S.cLog / Real.log L)) ∧
      (∀ᵐ p : E × E ∂volume,
        ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∉ N ∧
          ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ), t₁ ∉ N → t₂ ∉ N → t₁ ≤ t₂ →
            (if t₂ = 0 then boltzmannGamma (δ k) (f₀ p.1 p.2)
              else Γbar t₂ (p.1 + t₂ • p.2) p.2) -
            (if t₁ = 0 then boltzmannGamma (δ k) (f₀ p.1 p.2)
              else Γbar t₁ (p.1 + t₁ • p.2) p.2) ≤
            ∫ s in t₁..t₂, (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 -
              hbar s (p.1 + s • p.2) p.2 *
                boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2)) :=
    fun k ↦ fixed_delta_char_subsol hd hB W hchar_gl (hδ_pos k)
  choose Γseq hseq hΓ_meas hh_meas hΓ_pt hh_pt happrox hchar_k using hstep
  -- Combined `L¹` error `g k q = |fSt q - Γseq k q| + |fSt q - hseq k q| → 0` on every box
  let g : ℕ → ℝ × (E × E) → ℝ := fun k q ↦
    |W.fSt q.1 q.2.1 q.2.2 - Γseq k q.1 q.2.1 q.2.2| +
      |W.fSt q.1 q.2.1 q.2.2 - hseq k q.1 q.2.1 q.2.2|
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    (continuous_abs.measurable.comp (W.fSt_meas.sub (hΓ_meas k))).add
      (continuous_abs.measurable.comp (W.fSt_meas.sub (hh_meas k)))
  have hg_int : ∀ m k, IntegrableOn (g k) (subsolBox d m) volume := fun m k ↦ by
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsub : subsolBox d m ⊆ Set.Ioc 0 ((m : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)) :=
      fun q hq ↦ ⟨hq.1, trivial⟩
    have hf_box : IntegrableOn (fun q : ℝ × (E × E) ↦ W.fSt q.1 q.2.1 q.2.2)
        (subsolBox d m) volume :=
      IntegrableOn.mono_set (W.weak_spacetime ((m : ℝ) + 1) hR).integrable_limit hsub
    refine (hf_box.const_mul 2).mono' (hg_meas k).aestronglyMeasurable
      ((ae_restrict_mem (subsolBox_measurableSet d m)).mono fun q hq ↦ ?_)
    have h1 := hΓ_pt k q.1 q.2.1 q.2.2
    have h2 := hh_pt k q.1 q.2.1 q.2.2
    have hnn := W.fSt_nn q.1 q.2.1 q.2.2
    have hab1 : |W.fSt q.1 q.2.1 q.2.2 - Γseq k q.1 q.2.1 q.2.2| ≤ W.fSt q.1 q.2.1 q.2.2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (h1.2 hq.1.1))]; linarith [h1.1]
    have hab2 : |W.fSt q.1 q.2.1 q.2.2 - hseq k q.1 q.2.1 q.2.2| ≤ W.fSt q.1 q.2.1 q.2.2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (h2.2 hq.1.1).2)]; linarith [h2.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    linarith
  have hg_L1 : ∀ m, Tendsto (fun k ↦ ∫ q in subsolBox d m, g k q) atTop (𝓝 0) := fun m ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let L : ℝ := max 2 (Real.exp (4 * ((m : ℝ) + 1) * (W.S.cLog + 1) / ε))
    have hL2 : 2 ≤ L := le_max_left _ _
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
    have hlogL_ge : 4 * ((m : ℝ) + 1) * (W.S.cLog + 1) / ε ≤ Real.log L := by
      calc 4 * ((m : ℝ) + 1) * (W.S.cLog + 1) / ε
          = Real.log (Real.exp (4 * ((m : ℝ) + 1) * (W.S.cLog + 1) / ε)) := (Real.log_exp _).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hlog_term : 2 * ((m : ℝ) + 1) * (W.S.cLog / Real.log L) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hlogL_pos]
      have h1 : 4 * ((m : ℝ) + 1) * (W.S.cLog + 1) ≤ Real.log L * ε :=
        (div_le_iff₀ hε).mp hlogL_ge
      nlinarith [W.S.hcLog]
    have hδ_lim : Tendsto (fun k : ℕ ↦ 2 * ((m : ℝ) + 1) * (δ k * L * W.S.C₀)) atTop (𝓝 0) := by
      have h1 : Tendsto δ atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
          fun k ↦ (one_div _).symm
      simpa using (h1.mul_const L |>.mul_const W.S.C₀).const_mul (2 * ((m : ℝ) + 1))
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hδ_lim) (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hnn_g : 0 ≤ ∫ q in subsolBox d m, g k q :=
      integral_nonneg fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_g]
    have h1_int : IntegrableOn (fun q : ℝ × (E × E) ↦
        |W.fSt q.1 q.2.1 q.2.2 - Γseq k q.1 q.2.1 q.2.2|) (subsolBox d m) volume :=
      (hg_int m k).mono'
        (continuous_abs.measurable.comp (W.fSt_meas.sub (hΓ_meas k))).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          dsimp only [g]; linarith [abs_nonneg (W.fSt q.1 q.2.1 q.2.2 - hseq k q.1 q.2.1 q.2.2)])
    have h2_int : IntegrableOn (fun q : ℝ × (E × E) ↦
        |W.fSt q.1 q.2.1 q.2.2 - hseq k q.1 q.2.1 q.2.2|) (subsolBox d m) volume :=
      (hg_int m k).mono'
        (continuous_abs.measurable.comp (W.fSt_meas.sub (hh_meas k))).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          dsimp only [g]; linarith [abs_nonneg (W.fSt q.1 q.2.1 q.2.2 - Γseq k q.1 q.2.1 q.2.2)])
    have hadd : (∫ q in subsolBox d m, g k q) =
        (∫ q in subsolBox d m, |W.fSt q.1 q.2.1 q.2.2 - Γseq k q.1 q.2.1 q.2.2|) +
          (∫ q in subsolBox d m, |W.fSt q.1 q.2.1 q.2.2 - hseq k q.1 q.2.1 q.2.2|) :=
      integral_add h1_int h2_int
    obtain ⟨hbΓ, hbh⟩ := happrox k m L hL2
    have hδk_lt : 2 * ((m : ℝ) + 1) * (δ k * L * W.S.C₀) < ε / 2 := by
      have h0 := hK k hk
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hδ_pos k).le
          (by linarith)) W.S.hC₀))] at h0
      exact h0
    have hhalf : (δ k / 2) * L * W.S.C₀ ≤ δ k * L * W.S.C₀ := by
      have hnn := mul_nonneg (by linarith : (0 : ℝ) ≤ L) W.S.hC₀
      nlinarith [hδ_pos k]
    nlinarith
  -- Diagonal subsequence `Ψ` along which `g (Ψ j) → 0` a.e. on every box `subsolBox d m`
  obtain ⟨Ψ, hΨ_mono, hΨ_ae_box⟩ := exists_strictMono_diagonal
    (P := fun m φ ↦ ∀ᵐ q ∂volume.restrict (subsolBox d m),
      Tendsto (fun j ↦ g (φ j) q) atTop (𝓝 0))
    (fun m φ hφ ↦ by
      have hinm : TendstoInMeasure (volume.restrict (subsolBox d m))
          (fun j ↦ g (φ j)) atTop (0 : ℝ × (E × E) → ℝ) := by
        refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
        have hrew : (fun j ↦ eLpNorm (g (φ j) - 0) 1 (volume.restrict (subsolBox d m))) =
            fun j ↦ ENNReal.ofReal (∫ q in subsolBox d m, g (φ j) q) := funext fun j ↦ by
          rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm]
          · rw [ofReal_integral_eq_lintegral_ofReal (hg_int m (φ j))
              (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))]
            refine lintegral_congr fun q ↦ ?_
            rw [Real.eNorm_eq_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _))]
          · exact (hg_meas (φ j)).aestronglyMeasurable
        rw [hrew, ← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp ((hg_L1 m).comp hφ.tendsto_atTop)
      exact hinm.exists_seq_tendsto_ae)
    (fun m φ₁ φ₂ h1 ⟨N, θ, hθ_top, hθ_eq⟩ ↦ h1.mono fun q hq ↦
      tendsto_comp_of_eventually_eq_comp (u := fun k ↦ g k q) hq ⟨N, θ, hθ_top, hθ_eq⟩)
  have hΨ_ae_Ioi : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Tendsto (fun j ↦ Γseq (Ψ j) q.1 q.2.1 q.2.2) atTop (𝓝 (W.fSt q.1 q.2.1 q.2.2)) ∧
      Tendsto (fun j ↦ hseq (Ψ j) q.1 q.2.1 q.2.2) atTop (𝓝 (W.fSt q.1 q.2.1 q.2.2)) := by
    refine (ae_Ioi_univ_of_subsolBox hΨ_ae_box).mono fun q hq ↦ ?_
    have h1 : Tendsto (fun j ↦ |W.fSt q.1 q.2.1 q.2.2 - Γseq (Ψ j) q.1 q.2.1 q.2.2|)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun j ↦ by dsimp only [g]; linarith [abs_nonneg (W.fSt q.1 q.2.1 q.2.2 -
          hseq (Ψ j) q.1 q.2.1 q.2.2)]) hq
    have h2 : Tendsto (fun j ↦ |W.fSt q.1 q.2.1 q.2.2 - hseq (Ψ j) q.1 q.2.1 q.2.2|)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun j ↦ by dsimp only [g]; linarith [abs_nonneg (W.fSt q.1 q.2.1 q.2.2 -
          Γseq (Ψ j) q.1 q.2.1 q.2.2)]) hq
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (h1.congr fun j ↦ ?_),
      tendsto_iff_norm_sub_tendsto_zero.mpr (h2.congr fun j ↦ ?_)⟩
    · rw [Real.norm_eq_abs, abs_sub_comm]
    · rw [Real.norm_eq_abs, abs_sub_comm]
  have hchar_ae_lim := ae_char_of_ae_Ioi_univ hΨ_ae_Ioi
  have hchar_all : ∀ᵐ p : E × E ∂volume, ∀ j : ℕ,
      ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∉ N ∧
        ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ), t₁ ∉ N → t₂ ∉ N → t₁ ≤ t₂ →
          (if t₂ = 0 then boltzmannGamma (δ (Ψ j)) (f₀ p.1 p.2)
            else Γseq (Ψ j) t₂ (p.1 + t₂ • p.2) p.2) -
          (if t₁ = 0 then boltzmannGamma (δ (Ψ j)) (f₀ p.1 p.2)
            else Γseq (Ψ j) t₁ (p.1 + t₁ • p.2) p.2) ≤
          ∫ s in t₁..t₂, (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 -
            hseq (Ψ j) s (p.1 + s • p.2) p.2 *
              boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) :=
    ae_all_iff.mpr fun j ↦ hchar_k (Ψ j)
  have hf₀_nn : ∀ x v, 0 ≤ f₀ x v := W.fT_zero ▸ W.fT_nn 0 le_rfl
  have hL_meas : Measurable (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2) :=
    measurable_boltzmannLossFreq_spacetime hB W.fSt_meas
  -- Combine all a.e. characteristic properties for a.e. `p = (y, v)`
  filter_upwards [hchar_gl, hchar_ae_lim, hchar_all] with p hgl hp_lim hp_all
  choose Nseq hNseq_null h0_notNseq hsubseq_le using hp_all
  let Nae : Set ℝ := {s : ℝ | 0 < s ∧
    ¬ (Tendsto (fun j ↦ Γseq (Ψ j) s (p.1 + s • p.2) p.2) atTop
          (𝓝 (W.fSt s (p.1 + s • p.2) p.2)) ∧
        Tendsto (fun j ↦ hseq (Ψ j) s (p.1 + s • p.2) p.2) atTop
          (𝓝 (W.fSt s (p.1 + s • p.2) p.2)))}
  have hNae_null : volume Nae = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hp_lim
    refine measure_mono_null (fun s hs ↦ ?_) hp_lim
    intro hmem
    exact hs.2 (hmem hs.1)
  let N : Set ℝ := Nae ∪ ⋃ j : ℕ, Nseq j
  have hN_null : volume N = 0 :=
    measure_union_null hNae_null (measure_iUnion_null hNseq_null)
  have h0_notN : (0 : ℝ) ∉ N := fun h ↦ by
    rcases h with h1 | h2
    · exact lt_irrefl (0 : ℝ) h1.1
    · rcases Set.mem_iUnion.mp h2 with ⟨j, hj⟩
      exact h0_notNseq j hj
  have hchar_cont : Continuous (fun s : ℝ ↦ (s, (p.1 + s • p.2, p.2))) := by fun_prop
  have hlossOp_meas : Measurable (fun s : ℝ ↦
      boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2) :=
    (W.fSt_meas.comp hchar_cont.measurable).mul (hL_meas.comp hchar_cont.measurable)
  -- Step 5a (Fatou): `boltzmannLossOp` is `IntervalIntegrable` on `0..T` for every `T > 0`
  have hloss_ii : ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun s ↦ boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T :=
    fun T hT ↦ by
      have hex_t2 : ∃ t₂ ∈ Set.Icc T (T + 1), t₂ ∉ N := by
        by_contra hno
        push Not at hno
        have hvol_le : volume (Set.Icc T (T + 1)) ≤ volume N := measure_mono hno
        rw [Real.volume_Icc, hN_null] at hvol_le
        have h1 : ENNReal.ofReal (T + 1 - T) = 1 := by norm_num
        rw [h1] at hvol_le
        exact absurd hvol_le (by simp)
      obtain ⟨t₂, ht₂_Icc, ht₂_notN⟩ := hex_t2
      have ht₂_pos : 0 < t₂ := lt_of_lt_of_le hT ht₂_Icc.1
      have hG_ii := (hgl t₂ ht₂_pos).2
      have hL_ii := (hgl t₂ ht₂_pos).1
      let C_p : ℝ := (∫ s in (0 : ℝ)..t₂, boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2) +
        f₀ p.1 p.2
      have hC_p_nn : 0 ≤ C_p := by
        have hG_nn : 0 ≤ ∫ s in (0 : ℝ)..t₂, boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 :=
          intervalIntegral.integral_nonneg ht₂_pos.le fun s _ ↦ by
            rw [boltzmannGainOp_apply]
            exact integral_nonneg fun vStar ↦ integral_nonneg fun σ ↦
              mul_nonneg (mul_nonneg (hB.nonneg _ _) (W.fSt_nn _ _ _)) (W.fSt_nn _ _ _)
        linarith [hf₀_nn p.1 p.2]
      have hFatou_bdd : ∀ j : ℕ,
          (∫⁻ s in Set.Ioc (0 : ℝ) t₂,
            ENNReal.ofReal (hseq (Ψ j) s (p.1 + s • p.2) p.2 *
              boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2)) ≤ ENNReal.ofReal C_p := fun j ↦ by
        have hhL_ii : IntervalIntegrable
            (fun s ↦ hseq (Ψ j) s (p.1 + s • p.2) p.2 *
              boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 t₂ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₂_pos.le]
          refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₂_pos.le).mp
              hL_ii).norm.const_mul (δ (Ψ j))⁻¹ |>.mono'
            (((hh_meas (Ψ j)).comp hchar_cont.measurable).mul
              (hL_meas.comp hchar_cont.measurable)).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
          have hp := hh_pt (Ψ j) s (p.1 + s • p.2) p.2
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hp.1]
          exact mul_le_mul_of_nonneg_right (hp.2 hs.1).1 (abs_nonneg _)
        have hnot_j : t₂ ∉ Nseq j := fun hm ↦ ht₂_notN (Or.inr (Set.mem_iUnion.mpr ⟨j, hm⟩))
        have hineq := hsubseq_le j 0 le_rfl t₂ ht₂_pos.le (h0_notNseq j) hnot_j ht₂_pos.le
        simp only [↓reduceIte, ht₂_pos.ne'] at hineq
        rw [intervalIntegral.integral_sub hG_ii hhL_ii] at hineq
        have hΓ_nn := (hΓ_pt (Ψ j) t₂ (p.1 + t₂ • p.2) p.2).1
        have hγ_le := boltzmannGamma_le_self (hδ_pos (Ψ j)) (hf₀_nn p.1 p.2)
        have hle_real : (∫ s in (0 : ℝ)..t₂,
            hseq (Ψ j) s (p.1 + s • p.2) p.2 *
              boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) ≤ C_p := by
          dsimp only [C_p]; linarith
        rw [intervalIntegral.integral_of_le ht₂_pos.le] at hle_real
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₂_pos.le).mp hhL_ii)
          (Eventually.of_forall fun s ↦ mul_nonneg (hh_pt (Ψ j) s (p.1 + s • p.2) p.2).1
            (boltzmannLossFreq_nonneg hB (W.fSt_nn s (p.1 + s • p.2)) p.2))]
        exact ENNReal.ofReal_le_ofReal hle_real
      have hlint_lt_top : (∫⁻ s in Set.Ioc (0 : ℝ) t₂,
          ENNReal.ofReal (boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2)) < ⊤ := by
        let fn : ℕ → ℝ → ℝ≥0∞ := fun j s ↦
          ENNReal.ofReal (hseq (Ψ j) s (p.1 + s • p.2) p.2 *
            boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2)
        have hfn_meas : ∀ j, Measurable (fn j) := fun j ↦
          ENNReal.continuous_ofReal.measurable.comp
            (((hh_meas (Ψ j)).comp hchar_cont.measurable).mul (hL_meas.comp hchar_cont.measurable))
        have hliminf_eq : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) t₂),
            ENNReal.ofReal (boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2) =
              liminf (fun j ↦ fn j s) atTop := by
          have hae_s : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) t₂),
              Tendsto (fun j ↦ hseq (Ψ j) s (p.1 + s • p.2) p.2) atTop
                (𝓝 (W.fSt s (p.1 + s • p.2) p.2)) :=
            (ae_restrict_of_ae_restrict_of_subset
              (show Set.Ioc (0 : ℝ) t₂ ⊆ Set.Ioi 0 from fun _ hs ↦ hs.1) hp_lim).mono
              fun _ hs ↦ hs.2
          refine hae_s.mono fun s hs ↦ ?_
          have hmul : Tendsto (fun j ↦ fn j s) atTop
              (𝓝 (ENNReal.ofReal (boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2))) :=
            (ENNReal.continuous_ofReal.tendsto _).comp (hs.mul_const _)
          exact hmul.liminf_eq.symm
        calc (∫⁻ s in Set.Ioc (0 : ℝ) t₂,
                ENNReal.ofReal (boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2))
            = ∫⁻ s in Set.Ioc (0 : ℝ) t₂, liminf (fun j ↦ fn j s) atTop :=
              lintegral_congr_ae hliminf_eq
          _ ≤ liminf (fun j ↦ ∫⁻ s in Set.Ioc (0 : ℝ) t₂, fn j s) atTop :=
              lintegral_liminf_le hfn_meas
          _ ≤ ENNReal.ofReal C_p := liminf_le_of_frequently_le' (Frequently.of_forall hFatou_bdd)
          _ < ⊤ := ENNReal.ofReal_lt_top
      have hloss_Ioc : IntegrableOn (fun s ↦ boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2)
          (Set.Ioc (0 : ℝ) t₂) volume := by
        refine ⟨hlossOp_meas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hcongr : (∫⁻ s in Set.Ioc (0 : ℝ) t₂,
              ‖boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2‖ₑ) =
            ∫⁻ s in Set.Ioc (0 : ℝ) t₂,
              ENNReal.ofReal (boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2) :=
          lintegral_congr fun s ↦ Real.eNorm_eq_ofReal (mul_nonneg (W.fSt_nn _ _ _)
            (boltzmannLossFreq_nonneg hB (W.fSt_nn _ _) p.2))
        rw [hcongr]
        exact hlint_lt_top
      have hloss_0t2 : IntervalIntegrable
          (fun s ↦ boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 t₂ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₂_pos.le).mpr hloss_Ioc
      exact hloss_0t2.mono_set (by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ht₂_pos.le]
        exact Set.Icc_subset_Icc le_rfl ht₂_Icc.1)
  -- Step 5b (DCT): pass `j → ∞` in the characteristic subsolution inequality for all `t₁ ≤ t₂ ∉ N`
  refine ⟨hloss_ii, N, hN_null, h0_notN, fun t₁ ht₁ t₂ ht₂ h1N h2N h12 ↦ ?_⟩
  have hu_lim : ∀ t ∈ Set.Ici (0 : ℝ), t ∉ N →
      Tendsto (fun j ↦ if t = 0 then boltzmannGamma (δ (Ψ j)) (f₀ p.1 p.2)
          else Γseq (Ψ j) t (p.1 + t • p.2) p.2) atTop
        (𝓝 (if t = 0 then f₀ p.1 p.2 else W.fSt t (p.1 + t • p.2) p.2)) := fun t ht htN ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [↓reduceIte]
      exact tendsto_boltzmannGamma_zero (hf₀_nn p.1 p.2) hΨ_mono
    · simp only [ht_pos.ne', ↓reduceIte]
      have hnotNae : t ∉ Nae := fun hm ↦ htN (Or.inl hm)
      by_contra hnot
      exact hnotNae ⟨ht_pos, fun h ↦ hnot h.1⟩
  have hLHS_lim := (hu_lim t₂ ht₂ h2N).sub (hu_lim t₁ ht₁ h1N)
  have hT_pos : 0 < t₂ + 1 := by linarith [ht₁.trans h12]
  have hsub_uIcc : Set.uIcc t₁ t₂ ⊆ Set.uIcc (0 : ℝ) (t₂ + 1) := by
    rw [Set.uIcc_of_le h12, Set.uIcc_of_le hT_pos.le]
    exact Set.Icc_subset_Icc ht₁ (by linarith)
  have hG_ii : IntervalIntegrable
      (fun s ↦ boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2) volume t₁ t₂ :=
    (hgl (t₂ + 1) hT_pos).2.mono_set hsub_uIcc
  have hQneg_ii : IntervalIntegrable
      (fun s ↦ boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2) volume t₁ t₂ :=
    (hloss_ii (t₂ + 1) hT_pos).mono_set hsub_uIcc
  have hloss_lim : Tendsto (fun j ↦ ∫ s in t₁..t₂,
        hseq (Ψ j) s (p.1 + s • p.2) p.2 *
          boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) atTop
      (𝓝 (∫ s in t₁..t₂, boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2)) := by
    simp_rw [intervalIntegral.integral_of_le h12]
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ boltzmannLossOp B (W.fSt s (p.1 + s • p.2)) p.2)
      (fun j ↦ (((hh_meas (Ψ j)).comp hchar_cont.measurable).mul
        (hL_meas.comp hchar_cont.measurable)).aestronglyMeasurable)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mp hQneg_ii)
      (fun j ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      ((ae_restrict_of_ae_restrict_of_subset
        (show Set.Ioc t₁ t₂ ⊆ Set.Ioi 0 from fun _ hs ↦ lt_of_le_of_lt ht₁ hs.1) hp_lim).mono
        fun _ hs ↦ hs.2.mul_const _)
    have hs_pos : 0 < s := lt_of_le_of_lt ht₁ hs.1
    have hp := hh_pt (Ψ j) s (p.1 + s • p.2) p.2
    have hLnn := boltzmannLossFreq_nonneg hB (W.fSt_nn s (p.1 + s • p.2)) p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.1 hLnn), boltzmannLossOp_apply]
    exact mul_le_mul_of_nonneg_right (hp.2 hs_pos).2 hLnn
  have hRHS_lim : Tendsto (fun j ↦ ∫ s in t₁..t₂,
        (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 -
          hseq (Ψ j) s (p.1 + s • p.2) p.2 *
            boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2)) atTop
      (𝓝 (∫ s in t₁..t₂, boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2)) := by
    have h0 := (tendsto_const_nhds (x := ∫ s in t₁..t₂,
      boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2)).sub hloss_lim
    rw [← intervalIntegral.integral_sub hG_ii hQneg_ii] at h0
    refine h0.congr fun j ↦ ?_
    have hhL_j : IntervalIntegrable
        (fun s ↦ hseq (Ψ j) s (p.1 + s • p.2) p.2 *
          boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) volume t₁ t₂ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mp hQneg_ii).mono'
        (((hh_meas (Ψ j)).comp hchar_cont.measurable).mul
          (hL_meas.comp hchar_cont.measurable)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      have hs_pos : 0 < s := lt_of_le_of_lt ht₁ hs.1
      have hp := hh_pt (Ψ j) s (p.1 + s • p.2) p.2
      have hLnn := boltzmannLossFreq_nonneg hB (W.fSt_nn s (p.1 + s • p.2)) p.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.1 hLnn), boltzmannLossOp_apply]
      exact mul_le_mul_of_nonneg_right (hp.2 hs_pos).2 hLnn
    exact (intervalIntegral.integral_sub hG_ii hhL_j).symm
  refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall fun j ↦ ?_)
  exact hsubseq_le j t₁ ht₁ t₂ ht₂ (fun hm ↦ h1N (Or.inr (Set.mem_iUnion.mpr ⟨j, hm⟩)))
    (fun hm ↦ h2N (Or.inr (Set.mem_iUnion.mpr ⟨j, hm⟩))) h12

end MainSubsolTheorem

end MeasureTheory
