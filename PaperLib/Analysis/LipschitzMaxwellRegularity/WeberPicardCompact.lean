module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.MaxwellGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.WeberPicardGeometry

import PaperLib.Analysis.LipschitzMaxwellRegularity.WeberPicardResolvent
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weber--Picard Compact Embedding for Curl--Div Spaces

This module proves the Weber--Picard compact embedding theorem on every bounded Lipschitz domain
$\Omega \subset \mathbb{R}^3$ with measurable uniformly positive bounded permittivity
$\varepsilon \in L^\infty(\Omega)$: the natural field projection
`curlEpsDivToL2CLM : curlEpsDivH0Submodule hbdd hε →L[ℂ] Lp Vec3C 2 (volume.restrict Ω)`
is a compact linear operator.

## Proof outline

1. **Real--imaginary splitting**: both `MemH0CurlOn` and `HasWeakEpsDivOn` decouple cleanly into
   identical real $\mathbf{H}_0(\mathrm{curl})$ and real $\mathrm{div}(\varepsilon\,\cdot)$
   identities on the coordinatewise real and imaginary parts.
2. **Whole-space shifted Helmholtz decomposition**: applying
   `exists_shiftedHelmholtz_of_realH0Curl` to each real pair $(u_n, w_n)$ yields bounded
   $p_n, z_{n,j} \in W^{1,2}(\mathbb{R}^3)$ with $\mathbf{1}_\Omega u_n = z_n + \nabla p_n$ a.e.
3. **Local Rellich compactness and exterior-shell Sobolev extension**: on a ball $B(0, R)$
   containing $\overline{\Omega}$, local compactness of $W^{1,2}(\mathbb{R}^3) \to L^2(B(0, R))$
   extracts a subsequence along which $p_{\varphi(n)}$ and $z_{\varphi(n),j}$ are Cauchy in
   $L^2(B(0, R))$. Since $\nabla p_n = -z_n$ on the exterior shell $B(0, R) \setminus
   \overline{\Omega} \subseteq \Omega^c$, $p_{\varphi(n)}$ is Cauchy in
   $W^{1,2}(B(0, R) \setminus \overline{\Omega})$. Extending via
   `exists_shell_extensionL_of_isBoundedLipschitzDomain` gives a Cauchy sequence
   $q_n \in W^{1,2}(\mathbb{R}^3)$ matching $p_{\varphi(n)}$ on the exterior shell.
4. **Zero-boundary remainder and $\varepsilon$-coercivity**: multiplying $p_{\varphi(n)} - q_n$ by
   a smooth cutoff $\chi \in C_c^\infty(B(0, R))$ equal to $1$ near $\overline{\Omega}$ yields
   $r_n \in W^{1,2}(\mathbb{R}^3)$ vanishing a.e. outside $\Omega$, hence
   $r_n|_\Omega \in W_0^{1,2}(\Omega)$ by `restrictL_mem_w1p0Submodule_of_ae_zero_outside`.
   Testing $\mathrm{div}(\varepsilon(u_{\varphi(m)} - u_{\varphi(n)})) = g_{\varphi(m)} -
   g_{\varphi(n)}$ against $r_m|_\Omega - r_n|_\Omega \in W_0^{1,2}(\Omega)$ gives
   $\varepsilon_{\min}$-coercivity of $\nabla(r_m - r_n)$, proving that $u_{\varphi(n)}$ is
   Cauchy in $L^2(\Omega; \mathbb{R}^3)$.

## Main declarations

* `MeasureTheory.weberPicard_curlEpsDiv_compact_proof`: pure-proof under standard Lean axioms of
  the Weber--Picard
  compactness theorem `MeasureTheory.weberPicard_curlEpsDiv_compact`.
-/

namespace MeasureTheory

open PaperLib.Analysis.LipschitzMaxwellRegularity
open Filter Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

section CauchyAndL2Helpers

private lemma cauchySeq_of_norm_sub_le_add {E F G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {a : ℕ → E} {b : ℕ → F} {c : ℕ → G} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : CauchySeq a) (hb : CauchySeq b)
    (hle : ∀ m n, ‖c m - c n‖ ≤ C₁ * ‖a m - a n‖ + C₂ * ‖b m - b n‖) :
    CauchySeq c := by
  rw [Metric.cauchySeq_iff] at ha hb ⊢
  intro δ hδ
  have h1 : 0 < δ / (2 * (C₁ + 1)) := by positivity
  have h2 : 0 < δ / (2 * (C₂ + 1)) := by positivity
  obtain ⟨N₁, hN₁⟩ := ha _ h1
  obtain ⟨N₂, hN₂⟩ := hb _ h2
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have ha' : ‖a m - a n‖ < δ / (2 * (C₁ + 1)) := by
    simpa [dist_eq_norm] using
      hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have hb' : ‖b m - b n‖ < δ / (2 * (C₂ + 1)) := by
    simpa [dist_eq_norm] using
      hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
  have hterm (C x : ℝ) (hC : 0 ≤ C) (hx : x < δ / (2 * (C + 1))) : C * x < δ / 2 := by
    have hmul : C * x ≤ C * (δ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hx.le hC
    have hlt : C * (δ / (2 * (C + 1))) < δ / 2 := by
      have hpos : 0 < 2 * (C + 1) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hpos zero_lt_two]
      nlinarith
    exact hmul.trans_lt hlt
  rw [dist_eq_norm]
  exact (hle m n).trans_lt (by linarith [hterm C₁ _ hC₁ ha', hterm C₂ _ hC₂ hb'])

private lemma cauchySeq_of_norm_sub_sq_le {E F G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {a : ℕ → E} {b : ℕ → F} {c : ℕ → G} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : CauchySeq a) (hb : CauchySeq b)
    (hle : ∀ m n, ‖c m - c n‖ ^ 2 ≤ C₁ * ‖a m - a n‖ ^ 2 + C₂ * ‖b m - b n‖) :
    CauchySeq c := by
  rw [Metric.cauchySeq_iff] at ha hb ⊢
  intro δ hδ
  have h1 : 0 < min 1 (δ ^ 2 / (2 * (C₁ + 1))) := lt_min zero_lt_one (by positivity)
  have h2 : 0 < δ ^ 2 / (2 * (C₂ + 1)) := by positivity
  obtain ⟨N₁, hN₁⟩ := ha _ h1
  obtain ⟨N₂, hN₂⟩ := hb _ h2
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have ha' : ‖a m - a n‖ < min 1 (δ ^ 2 / (2 * (C₁ + 1))) := by
    simpa [dist_eq_norm] using
      hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have hb' : ‖b m - b n‖ < δ ^ 2 / (2 * (C₂ + 1)) := by
    simpa [dist_eq_norm] using
      hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
  have ha_sq : ‖a m - a n‖ ^ 2 ≤ δ ^ 2 / (2 * (C₁ + 1)) := by
    have hle1 : ‖a m - a n‖ ≤ 1 := (ha'.le).trans (min_le_left _ _)
    have hle2 : ‖a m - a n‖ ≤ δ ^ 2 / (2 * (C₁ + 1)) := (ha'.le).trans (min_le_right _ _)
    nlinarith [norm_nonneg (a m - a n)]
  have hterm (C x : ℝ) (hC : 0 ≤ C) (hx : x ≤ δ ^ 2 / (2 * (C + 1))) : C * x < δ ^ 2 / 2 := by
    have hmul : C * x ≤ C * (δ ^ 2 / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hx hC
    have hlt : C * (δ ^ 2 / (2 * (C + 1))) < δ ^ 2 / 2 := by
      have hpos : 0 < 2 * (C + 1) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hpos zero_lt_two]
      nlinarith [sq_pos_of_pos hδ]
    exact hmul.trans_lt hlt
  have hcsq : ‖c m - c n‖ ^ 2 < δ ^ 2 :=
    (hle m n).trans_lt (by linarith [hterm C₁ _ hC₁ ha_sq, hterm C₂ _ hC₂ hb'.le])
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (c m - c n)]

private lemma cauchySeq_withLp_fin3 {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → Fin 3 → E} (hf : ∀ j : Fin 3, CauchySeq (fun n ↦ f n j)) :
    CauchySeq (fun n ↦ WithLp.toLp 2 (f n)) := by
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  have hδ' : 0 < δ / 3 := by positivity
  have hex : ∀ j : Fin 3, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (f m j) (f n j) < δ / 3 :=
    fun j ↦ (Metric.cauchySeq_iff.1 (hf j)) (δ / 3) hδ'
  choose N hN using hex
  refine ⟨max (N 0) (max (N 1) (N 2)), fun m hm n hn ↦ ?_⟩
  have hsq : ‖WithLp.toLp 2 (f m) - WithLp.toLp 2 (f n)‖ ^ 2 =
      ∑ j : Fin 3, ‖f m j - f n j‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  have hd0 : ‖f m 0 - f n 0‖ < δ / 3 := by
    simpa [dist_eq_norm] using
      hN 0 m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have hd1 : ‖f m 1 - f n 1‖ < δ / 3 := by
    simpa [dist_eq_norm] using hN 1 m
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm) n
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hd2 : ‖f m 2 - f n 2‖ < δ / 3 := by
    simpa [dist_eq_norm] using hN 2 m
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm) n
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  rw [dist_eq_norm]
  rw [Fin.sum_univ_three] at hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 (f m) - WithLp.toLp 2 (f n)),
    norm_nonneg (f m 0 - f n 0), norm_nonneg (f m 1 - f n 1), norm_nonneg (f m 2 - f n 2)]

private lemma exists_subseq_cauchy_of_isCompactOperator {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : IsCompactOperator T) {x : ℕ → E} {B : ℝ} (hB : ∀ n, ‖x n‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n ↦ T (x (φ n))) := by
  let r : ℝ := max B 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hK : IsCompact (closure (T '' Metric.closedBall 0 r)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap hr).1 hT
  have hxK : ∀ n, T (x n) ∈ closure (T '' Metric.closedBall 0 r) := fun n ↦
    subset_closure ⟨x n, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hB n).trans (le_max_left B 1), rfl⟩
  obtain ⟨y, _, φ, hφ, htend⟩ := hK.isSeqCompact hxK
  exact ⟨φ, hφ, htend.cauchySeq⟩

private lemma integrable_norm_sq_of_lp {E : Type*} [NormedAddCommGroup E]
    {S : Set Euclid3} (f : Lp E 2 (volume.restrict S)) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict S) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)

private lemma setIntegral_norm_sq_le_lp_sq {E : Type*} [NormedAddCommGroup E]
    {S T : Set Euclid3} (hST : S ⊆ T) (g : Lp E 2 (volume.restrict T)) :
    ∫ x in S, ‖g x‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq g]
  exact setIntegral_mono_set (integrable_norm_sq_of_lp g) (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hST)

private lemma lp_norm_le_of_ae_restrict_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {S T : Set Euclid3} (hST : S ⊆ T)
    (f : Lp E 2 (volume.restrict S)) (g : Lp F 2 (volume.restrict T))
    (hle : ∀ᵐ x ∂volume.restrict S, ‖f x‖ ≤ ‖g x‖) :
    ‖f‖ ≤ ‖g‖ := by
  have hsq : ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq f]
    have h1 : ∫ x in S, ‖f x‖ ^ 2 ≤ ∫ x in S, ‖g x‖ ^ 2 := by
      refine integral_mono_ae (integrable_norm_sq_of_lp f)
        ((integrable_norm_sq_of_lp g).mono_measure (Measure.restrict_mono hST le_rfl)) ?_
      filter_upwards [hle] with x hx
      nlinarith [norm_nonneg (f x), norm_nonneg (g x)]
    exact h1.trans (setIntegral_norm_sq_le_lp_sq hST g)
  nlinarith [norm_nonneg f, norm_nonneg g]

end CauchyAndL2Helpers

section RealEpsDivAndCoercivity

private lemma memLp_real_eps_smul {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    {ε : Euclid3 → ℝ} {ε_max : ℝ} (hε_meas : Measurable ε)
    (hε_bd : ∀ x ∈ Ω, |ε x| ≤ ε_max)
    (u : Lp Euclid3 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ ε x • u x) 2 (volume.restrict Ω) := by
  refine MemLp.mono' ((Lp.memLp u).norm.const_mul ε_max)
    (hε_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hε_bd x hx) (norm_nonneg _)

private lemma integral_real_eps_inner_eq_L2 {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    {ε : Euclid3 → ℝ} {ε_max : ℝ} (hε_meas : Measurable ε)
    (hε_bd : ∀ x ∈ Ω, |ε x| ≤ ε_max)
    (u v : Lp Euclid3 2 (volume.restrict Ω)) :
    ∫ x in Ω, ε x * ⟪u x, v x⟫_ℝ =
      ⟪(memLp_real_eps_smul hΩ hε_meas hε_bd u).toLp (fun x ↦ ε x • u x), v⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_real_eps_smul hΩ hε_meas hε_bd u).coeFn_toLp] with x hx
  rw [hx, real_inner_smul_left]

private lemma integrable_real_eps_inner {Ω : Set Euclid3} (hΩ : MeasurableSet Ω)
    {ε : Euclid3 → ℝ} {ε_max : ℝ} (hε_meas : Measurable ε)
    (hε_bd : ∀ x ∈ Ω, |ε x| ≤ ε_max)
    (u v : Lp Euclid3 2 (volume.restrict Ω)) :
    Integrable (fun x ↦ ε x * ⟪u x, v x⟫_ℝ) (volume.restrict Ω) := by
  refine (L2.integrable_inner
    ((memLp_real_eps_smul hΩ hε_meas hε_bd u).toLp (fun x ↦ ε x • u x)) v).congr ?_
  filter_upwards [(memLp_real_eps_smul hΩ hε_meas hε_bd u).coeFn_toLp] with x hx
  rw [hx, real_inner_smul_left]

private lemma real_epsDiv_eq_on_w1p0 (Ω_E : Opens Euclid3)
    {ε : Euclid3 → ℝ} {ε_max : ℝ} (hε_meas : Measurable ε)
    (hε_bd : ∀ x ∈ (Ω_E : Set Euclid3), |ε x| ≤ ε_max)
    (u : Lp Euclid3 2 (volume.restrict (Ω_E : Set Euclid3)))
    (g : Lp ℝ 2 (volume.restrict (Ω_E : Set Euclid3)))
    (hdiv : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (Ω_E : Set Euclid3) φ →
      ∫ x in (Ω_E : Set Euclid3), ε x * ⟪u x, _root_.gradient φ x⟫_ℝ =
        -∫ x in (Ω_E : Set Euclid3), g x * φ x)
    {ψ : W1p (volume : Measure Euclid3) Ω_E 2}
    (hψ : ψ ∈ w1p0Submodule (volume : Measure Euclid3) Ω_E 2) :
    ∫ x in (Ω_E : Set Euclid3), ε x * ⟪u x, W1p.gradient ψ x⟫_ℝ =
      -∫ x in (Ω_E : Set Euclid3), g x * W1p.value ψ x := by
  let eu : Lp Euclid3 2 (volume.restrict (Ω_E : Set Euclid3)) :=
    (memLp_real_eps_smul Ω_E.isOpen.measurableSet hε_meas hε_bd u).toLp _
  have hinner_val (w : W1p (volume : Measure Euclid3) Ω_E 2) :
      ∫ x in (Ω_E : Set Euclid3), g x * W1p.value w x = ⟪g, W1p.value w⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.inner_apply]
  have hinner_grad (w : W1p (volume : Measure Euclid3) Ω_E 2) :
      ∫ x in (Ω_E : Set Euclid3), ε x * ⟪u x, W1p.gradient w x⟫_ℝ = ⟪eu, W1p.gradient w⟫_ℝ :=
    integral_real_eps_inner_eq_L2 Ω_E.isOpen.measurableSet hε_meas hε_bd u (W1p.gradient w)
  let S : Set (W1p (volume : Measure Euclid3) Ω_E 2) :=
    {w | ⟪eu, W1p.gradientL w⟫_ℝ = -⟪g, W1p.valueL w⟫_ℝ}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_const.inner W1p.gradientL.continuous)
      ((continuous_const.inner W1p.valueL.continuous).neg)
  have hS_test : ∀ φ : 𝓓(Ω_E, ℝ), W1p.ofTestFunctionₗ volume Ω_E 2 φ ∈ S := by
    intro φ
    change ⟪eu, W1p.gradientL (W1p.ofTestFunctionₗ volume Ω_E 2 φ)⟫_ℝ =
      -⟪g, W1p.valueL (W1p.ofTestFunctionₗ volume Ω_E 2 φ)⟫_ℝ
    rw [W1p.gradientL_apply, W1p.valueL_apply, ← hinner_grad, ← hinner_val]
    have hgrad_eq : ∫ x in (Ω_E : Set Euclid3),
          ε x * ⟪u x, W1p.gradient (W1p.ofTestFunctionₗ volume Ω_E 2 φ) x⟫_ℝ =
        ∫ x in (Ω_E : Set Euclid3), ε x * ⟪u x, _root_.gradient (φ : Euclid3 → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      rw [W1p.gradient_ofTestFunctionₗ]
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [hx]
    have hval_eq : ∫ x in (Ω_E : Set Euclid3),
          g x * W1p.value (W1p.ofTestFunctionₗ volume Ω_E 2 φ) x =
        ∫ x in (Ω_E : Set Euclid3), g x * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
      rw [hx]
    rw [hgrad_eq, hval_eq]
    exact hdiv φ ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
  have hmem : ⟪eu, W1p.gradientL ψ⟫_ℝ = -⟪g, W1p.valueL ψ⟫_ℝ :=
    w1p0Submodule_subset_of_isClosed hS_closed hS_test hψ
  rw [W1p.gradientL_apply, W1p.valueL_apply] at hmem
  rw [hinner_grad ψ, hinner_val ψ]
  exact hmem

private lemma coercivity_gradient_sq_le (Ω_E : Opens Euclid3)
    {ε : Euclid3 → ℝ} {ε_min ε_max : ℝ} (hε_pos : 0 < ε_min)
    (hε_meas : Measurable ε)
    (hε_bd : ∀ x ∈ (Ω_E : Set Euclid3), ε_min ≤ ε x ∧ ε x ≤ ε_max)
    (u y : Lp Euclid3 2 (volume.restrict (Ω_E : Set Euclid3)))
    (g : Lp ℝ 2 (volume.restrict (Ω_E : Set Euclid3)))
    (ψ : W1p (volume : Measure Euclid3) Ω_E 2)
    (hsplit : ∀ᵐ x ∂volume.restrict (Ω_E : Set Euclid3), u x = y x + W1p.gradient ψ x)
    (hweak : ∫ x in (Ω_E : Set Euclid3), ε x * ⟪u x, W1p.gradient ψ x⟫_ℝ =
      -∫ x in (Ω_E : Set Euclid3), g x * W1p.value ψ x) :
    (ε_min / 2) * ‖W1p.gradient ψ‖ ^ 2 ≤
      (ε_max ^ 2 / (2 * ε_min)) * ‖y‖ ^ 2 + ‖g‖ * ‖W1p.value ψ‖ := by
  have hε_abs : ∀ x ∈ (Ω_E : Set Euclid3), |ε x| ≤ ε_max := fun x hx ↦ by
    rw [abs_of_nonneg (hε_pos.le.trans (hε_bd x hx).1)]
    exact (hε_bd x hx).2
  have hpt : ∀ᵐ x ∂volume.restrict (Ω_E : Set Euclid3),
      (ε_min / 2) * ‖W1p.gradient ψ x‖ ^ 2 ≤
        (ε_max ^ 2 / (2 * ε_min)) * ‖y x‖ ^ 2 + ε x * ⟪u x, W1p.gradient ψ x⟫_ℝ := by
    filter_upwards [ae_restrict_mem Ω_E.isOpen.measurableSet, hsplit] with x hx hux
    obtain ⟨hlo, hhi⟩ := hε_bd x hx
    have hεx_nonneg : 0 ≤ ε x := hε_pos.le.trans hlo
    have hinner : ⟪u x, W1p.gradient ψ x⟫_ℝ =
        ⟪y x, W1p.gradient ψ x⟫_ℝ + ‖W1p.gradient ψ x‖ ^ 2 := by
      rw [hux, inner_add_left, real_inner_self_eq_norm_sq]
    have hcs : |⟪y x, W1p.gradient ψ x⟫_ℝ| ≤ ‖y x‖ * ‖W1p.gradient ψ x‖ :=
      abs_real_inner_le_norm (y x) (W1p.gradient ψ x)
    have hlow_inner : -(‖y x‖ * ‖W1p.gradient ψ x‖) ≤ ⟪y x, W1p.gradient ψ x⟫_ℝ := by
      linarith [(abs_le.mp hcs).1]
    have hmul_inner : -(ε_max * ‖y x‖ * ‖W1p.gradient ψ x‖) ≤
        ε x * ⟪y x, W1p.gradient ψ x⟫_ℝ := by
      have h1 : ε x * (-(‖y x‖ * ‖W1p.gradient ψ x‖)) ≤ ε x * ⟪y x, W1p.gradient ψ x⟫_ℝ :=
        mul_le_mul_of_nonneg_left hlow_inner hεx_nonneg
      have hnn : 0 ≤ ‖y x‖ * ‖W1p.gradient ψ x‖ :=
        mul_nonneg (norm_nonneg (y x)) (norm_nonneg (W1p.gradient ψ x))
      have h2 : -(ε_max * ‖y x‖ * ‖W1p.gradient ψ x‖) ≤
          ε x * (-(‖y x‖ * ‖W1p.gradient ψ x‖)) := by
        nlinarith
      exact h2.trans h1
    have hyoung : ε_max * ‖y x‖ * ‖W1p.gradient ψ x‖ ≤
        (ε_min / 2) * ‖W1p.gradient ψ x‖ ^ 2 + (ε_max ^ 2 / (2 * ε_min)) * ‖y x‖ ^ 2 := by
      have hsq : 0 ≤ (ε_min * ‖W1p.gradient ψ x‖ - ε_max * ‖y x‖) ^ 2 := sq_nonneg _
      have h2pos : 0 < 2 * ε_min := by positivity
      rw [← mul_le_mul_iff_right₀ h2pos]
      have hcancel1 : (2 * ε_min) * ((ε_min / 2) * ‖W1p.gradient ψ x‖ ^ 2) =
          ε_min ^ 2 * ‖W1p.gradient ψ x‖ ^ 2 := by ring
      have hcancel2 : (2 * ε_min) * ((ε_max ^ 2 / (2 * ε_min)) * ‖y x‖ ^ 2) =
          ε_max ^ 2 * ‖y x‖ ^ 2 := by
        field_simp
      rw [mul_add, hcancel1, hcancel2]
      nlinarith
    have hself : ε_min * ‖W1p.gradient ψ x‖ ^ 2 ≤ ε x * ‖W1p.gradient ψ x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
    rw [hinner, mul_add]
    linarith
  have hint_lhs : Integrable (fun x ↦ (ε_min / 2) * ‖W1p.gradient ψ x‖ ^ 2)
      (volume.restrict (Ω_E : Set Euclid3)) :=
    (integrable_norm_sq_of_lp (W1p.gradient ψ)).const_mul (ε_min / 2)
  have hint_rhs1 : Integrable (fun x ↦ (ε_max ^ 2 / (2 * ε_min)) * ‖y x‖ ^ 2)
      (volume.restrict (Ω_E : Set Euclid3)) :=
    (integrable_norm_sq_of_lp y).const_mul (ε_max ^ 2 / (2 * ε_min))
  have hint_rhs2 : Integrable (fun x ↦ ε x * ⟪u x, W1p.gradient ψ x⟫_ℝ)
      (volume.restrict (Ω_E : Set Euclid3)) :=
    integrable_real_eps_inner Ω_E.isOpen.measurableSet hε_meas hε_abs u (W1p.gradient ψ)
  have hint_le : ∫ x in (Ω_E : Set Euclid3), (ε_min / 2) * ‖W1p.gradient ψ x‖ ^ 2 ≤
      ∫ x in (Ω_E : Set Euclid3),
        ((ε_max ^ 2 / (2 * ε_min)) * ‖y x‖ ^ 2 + ε x * ⟪u x, W1p.gradient ψ x⟫_ℝ) :=
    integral_mono_ae hint_lhs (hint_rhs1.add hint_rhs2) hpt
  rw [integral_const_mul, integral_add hint_rhs1 hint_rhs2, integral_const_mul,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq ψ, Lp.integral_norm_sq_eq_norm_sq y,
    hweak] at hint_le
  have hgv : -(∫ x in (Ω_E : Set Euclid3), g x * W1p.value ψ x) ≤ ‖g‖ * ‖W1p.value ψ‖ := by
    have hinner : ∫ x in (Ω_E : Set Euclid3), g x * W1p.value ψ x = ⟪g, W1p.value ψ⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Real.inner_apply]
    rw [hinner]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm g (W1p.value ψ))
  linarith

end RealEpsDivAndCoercivity

section RealWeberPicardStages

private noncomputable def ballValueCLM (B_E : Opens Euclid3) :
    W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (B_E : Set Euclid3)) :=
  (W1p.valueL (mu := volume) (Omega := B_E) (p := 2)).comp
    (W1p.restrictL (le_top : B_E ≤ ⊤))

private lemma ballValueCLM_ae (B_E : Opens Euclid3)
    (v : W1p (volume : Measure Euclid3) ⊤ 2) :
    ballValueCLM B_E v =ᵐ[volume.restrict (B_E : Set Euclid3)] W1p.value v := by
  rw [ballValueCLM, ContinuousLinearMap.comp_apply, W1p.valueL_apply]
  exact W1p.value_restrictL_ae (le_top : B_E ≤ ⊤) v

private lemma ballValueCLM_sub_ae (B_E : Opens Euclid3) {S : Set Euclid3}
    (hS : S ⊆ (B_E : Set Euclid3)) (v w : W1p (volume : Measure Euclid3) ⊤ 2) :
    ∀ᵐ x ∂volume.restrict S,
      (ballValueCLM B_E v - ballValueCLM B_E w) x = W1p.value v x - W1p.value w x := by
  have hm := (ballValueCLM_ae B_E v).filter_mono (ae_mono (Measure.restrict_mono hS le_rfl))
  have hn := (ballValueCLM_ae B_E w).filter_mono (ae_mono (Measure.restrict_mono hS le_rfl))
  have hsub := (Lp.coeFn_sub (ballValueCLM B_E v) (ballValueCLM B_E w)).filter_mono
    (ae_mono (Measure.restrict_mono hS le_rfl))
  filter_upwards [hm, hn, hsub] with x h1 h2 h3
  rw [h3, Pi.sub_apply, h1, h2]

private lemma shell_value_norm_sub_le (B_E U_ext : Opens Euclid3)
    (hU_ball : (U_ext : Set Euclid3) ⊆ (B_E : Set Euclid3))
    (p₁ p₂ : W1p (volume : Measure Euclid3) ⊤ 2) :
    ‖W1p.value (W1p.restrictL (le_top : U_ext ≤ ⊤) p₁ -
        W1p.restrictL (le_top : U_ext ≤ ⊤) p₂)‖ ≤
      ‖ballValueCLM B_E p₁ - ballValueCLM B_E p₂‖ := by
  refine lp_norm_le_of_ae_restrict_norm_le hU_ball _ _ ?_
  filter_upwards [W1p.value_sub_ae (W1p.restrictL (le_top : U_ext ≤ ⊤) p₁)
      (W1p.restrictL (le_top : U_ext ≤ ⊤) p₂),
    W1p.value_restrictL_ae (le_top : U_ext ≤ ⊤) p₁,
    W1p.value_restrictL_ae (le_top : U_ext ≤ ⊤) p₂,
    ballValueCLM_sub_ae B_E hU_ball p₁ p₂] with x h1 h2 h3 h4
  have heq : W1p.value (W1p.restrictL (le_top : U_ext ≤ ⊤) p₁ -
        W1p.restrictL (le_top : U_ext ≤ ⊤) p₂) x =
      (ballValueCLM B_E p₁ - ballValueCLM B_E p₂) x := by
    rw [h1, Pi.sub_apply, h2, h3, h4]
  rw [heq]

private lemma shell_gradient_norm_sub_sq_le {Ω : Set Euclid3} (B_E U_ext : Opens Euclid3)
    (hU_ball : (U_ext : Set Euclid3) ⊆ (B_E : Set Euclid3))
    (hU_disj : ∀ x ∈ (U_ext : Set Euclid3), x ∉ Ω)
    {u₁ u₂ : Lp Euclid3 2 (volume.restrict Ω)}
    {p₁ p₂ : W1p (volume : Measure Euclid3) ⊤ 2}
    {z₁ z₂ : Fin 3 → W1p (volume : Measure Euclid3) ⊤ 2}
    (hd₁ : ∀ᵐ x ∂(volume : Measure Euclid3), ∀ j : Fin 3,
      Ω.indicator (u₁ : Euclid3 → Euclid3) x j = W1p.value (z₁ j) x + W1p.gradient p₁ x j)
    (hd₂ : ∀ᵐ x ∂(volume : Measure Euclid3), ∀ j : Fin 3,
      Ω.indicator (u₂ : Euclid3 → Euclid3) x j = W1p.value (z₂ j) x + W1p.gradient p₂ x j) :
    ‖W1p.gradient (W1p.restrictL (le_top : U_ext ≤ ⊤) p₁ -
        W1p.restrictL (le_top : U_ext ≤ ⊤) p₂)‖ ^ 2 ≤
      ∑ j : Fin 3, ‖ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j)‖ ^ 2 := by
  let pU₁ := W1p.restrictL (le_top : U_ext ≤ ⊤) p₁
  let pU₂ := W1p.restrictL (le_top : U_ext ≤ ⊤) p₂
  have hgrad_coord : ∀ᵐ x ∂volume.restrict (U_ext : Set Euclid3), ∀ j : Fin 3,
      W1p.gradient (pU₁ - pU₂) x j = -(W1p.value (z₁ j) x - W1p.value (z₂ j) x) := by
    have hgsub : W1p.gradient (pU₁ - pU₂) =ᵐ[volume.restrict (U_ext : Set Euclid3)]
        fun x ↦ W1p.gradient pU₁ x - W1p.gradient pU₂ x := by
      rw [W1p.gradient_sub]
      exact Lp.coeFn_sub (W1p.gradient pU₁) (W1p.gradient pU₂)
    filter_upwards [ae_restrict_mem U_ext.isOpen.measurableSet, hgsub,
      W1p.gradient_restrictL_ae (le_top : U_ext ≤ ⊤) p₁,
      W1p.gradient_restrictL_ae (le_top : U_ext ≤ ⊤) p₂,
      ae_restrict_of_ae hd₁, ae_restrict_of_ae hd₂]
      with x hxU hg hgm hgn hdm hdn j
    have hxnotΩ : x ∉ Ω := hU_disj x hxU
    have hdmj := hdm j
    have hdnj := hdn j
    rw [indicator_of_notMem hxnotΩ, PiLp.zero_apply] at hdmj hdnj
    rw [hg, PiLp.sub_apply, hgm, hgn]
    linarith
  have hae_sq : ∀ᵐ x ∂volume.restrict (U_ext : Set Euclid3),
      ‖W1p.gradient (pU₁ - pU₂) x‖ ^ 2 =
        ∑ j : Fin 3, ‖(ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j)) x‖ ^ 2 := by
    filter_upwards [hgrad_coord,
      ballValueCLM_sub_ae B_E hU_ball (z₁ 0) (z₂ 0),
      ballValueCLM_sub_ae B_E hU_ball (z₁ 1) (z₂ 1),
      ballValueCLM_sub_ae B_E hU_ball (z₁ 2) (z₂ 2)] with x hgc hz0 hz1 hz2
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzj : (ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j)) x =
        W1p.value (z₁ j) x - W1p.value (z₂ j) x := by
      fin_cases j <;> assumption
    rw [hgc j, hzj, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient (pU₁ - pU₂)),
    integral_congr_ae hae_sq, integral_finsetSum]
  · exact Finset.sum_le_sum fun j _ ↦
      setIntegral_norm_sq_le_lp_sq hU_ball (ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j))
  · intro j _
    exact (integrable_norm_sq_of_lp
      (ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j))).mono_measure
      (Measure.restrict_mono hU_ball le_rfl)

private lemma shell_restrict_cauchy_of_helmholtz {Ω : Set Euclid3} (B_E U_ext : Opens Euclid3)
    (hU_ball : (U_ext : Set Euclid3) ⊆ (B_E : Set Euclid3))
    (hU_disj : ∀ x ∈ (U_ext : Set Euclid3), x ∉ Ω)
    {u : ℕ → Lp Euclid3 2 (volume.restrict Ω)}
    {p : ℕ → W1p (volume : Measure Euclid3) ⊤ 2}
    {z : ℕ → Fin 3 → W1p (volume : Measure Euclid3) ⊤ 2}
    (hdecomp : ∀ n, ∀ᵐ x ∂(volume : Measure Euclid3), ∀ j : Fin 3,
      Ω.indicator (u n : Euclid3 → Euclid3) x j = W1p.value (z n j) x + W1p.gradient (p n) x j)
    (hcp : CauchySeq fun n ↦ ballValueCLM B_E (p n))
    (hcz : ∀ j : Fin 3, CauchySeq fun n ↦ ballValueCLM B_E (z n j)) :
    CauchySeq fun n ↦ W1p.restrictL (le_top : U_ext ≤ ⊤) (p n) := by
  let Z : ℕ → WithLp 2 (Fin 3 → Lp ℝ 2 (volume.restrict (B_E : Set Euclid3))) :=
    fun n ↦ WithLp.toLp 2 (fun j ↦ ballValueCLM B_E (z n j))
  have hZ_cauchy : CauchySeq Z := cauchySeq_withLp_fin3 hcz
  refine cauchySeq_of_norm_sub_le_add zero_le_one zero_le_one hcp hZ_cauchy fun m n ↦ ?_
  have hval_le := shell_value_norm_sub_le B_E U_ext hU_ball (p m) (p n)
  have hgrad_le : ‖W1p.gradient (W1p.restrictL (le_top : U_ext ≤ ⊤) (p m) -
      W1p.restrictL (le_top : U_ext ≤ ⊤) (p n))‖ ≤ ‖Z m - Z n‖ := by
    have hZsq : ‖Z m - Z n‖ ^ 2 =
        ∑ j : Fin 3, ‖ballValueCLM B_E (z m j) - ballValueCLM B_E (z n j)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Z]
    have hsq := shell_gradient_norm_sub_sq_le B_E U_ext hU_ball hU_disj
      (hdecomp m) (hdecomp n)
    rw [← hZsq] at hsq
    nlinarith [norm_nonneg (W1p.gradient (W1p.restrictL (le_top : U_ext ≤ ⊤) (p m) -
      W1p.restrictL (le_top : U_ext ≤ ⊤) (p n))), norm_nonneg (Z m - Z n)]
  calc ‖W1p.restrictL (le_top : U_ext ≤ ⊤) (p m) - W1p.restrictL (le_top : U_ext ≤ ⊤) (p n)‖
      ≤ ‖W1p.value (W1p.restrictL (le_top : U_ext ≤ ⊤) (p m) -
          W1p.restrictL (le_top : U_ext ≤ ⊤) (p n))‖ +
        ‖W1p.gradient (W1p.restrictL (le_top : U_ext ≤ ⊤) (p m) -
          W1p.restrictL (le_top : U_ext ≤ ⊤) (p n))‖ :=
        W1p.norm_le_norm_value_add_norm_gradient _
    _ ≤ 1 * ‖ballValueCLM B_E (p m) - ballValueCLM B_E (p n)‖ + 1 * ‖Z m - Z n‖ := by linarith

private lemma cutoff_remainder_properties {Ω : Set Euclid3} (hΩ : IsBoundedLipschitzDomain Ω)
    {R : ℝ} {χ : Euclid3 → ℝ} {M_χ : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ_one : closure Ω ⊆ interior (χ ⁻¹' {1})) (hχ_supp : tsupport χ ⊆ ball (0 : Euclid3) R)
    (hM_χ : 0 ≤ M_χ) (hχM : ∀ x, |χ x| ≤ M_χ) (hgradχM : ∀ x, ‖_root_.gradient χ x‖ ≤ M_χ)
    (p q : W1p (volume : Measure Euclid3) ⊤ 2)
    (hpq_ext : W1p.restrictL
      (le_top : (⟨ball (0 : Euclid3) R \ closure Ω, isOpen_ball.sdiff isClosed_closure⟩ :
        Opens Euclid3) ≤ ⊤) q =
      W1p.restrictL
        (le_top : (⟨ball (0 : Euclid3) R \ closure Ω, isOpen_ball.sdiff isClosed_closure⟩ :
          Opens Euclid3) ≤ ⊤) p) :
    let Ω_E : Opens Euclid3 := ⟨Ω, hΩ.isOpen⟩
    let r : W1p (volume : Measure Euclid3) ⊤ 2 :=
      W1p.contDiffSMul χ hχ hM_χ (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x) (p - q)
    let rΩ : W1p (volume : Measure Euclid3) Ω_E 2 := W1p.restrictL (le_top : Ω_E ≤ ⊤) r
    rΩ ∈ w1p0Submodule (volume : Measure Euclid3) Ω_E 2 ∧
      (∀ᵐ x ∂volume.restrict Ω, W1p.value rΩ x = W1p.value p x - W1p.value q x) ∧
      (∀ᵐ x ∂volume.restrict Ω, W1p.gradient rΩ x = W1p.gradient p x - W1p.gradient q x) := by
  intro Ω_E r rΩ
  let U_ext : Opens Euclid3 :=
    ⟨ball (0 : Euclid3) R \ closure Ω, isOpen_ball.sdiff isClosed_closure⟩
  have hr_zero : ∀ᵐ x ∂(volume : Measure Euclid3), x ∉ Ω → W1p.value r x = 0 := by
    have hfront_ae : ∀ᵐ x ∂(volume : Measure Euclid3), x ∉ frontier Ω := by
      rw [ae_iff]
      simpa using volume_frontier_eq_zero_of_isBoundedLipschitzDomain hΩ
    have hval_r : ∀ᵐ x ∂(volume : Measure Euclid3),
        W1p.value r x = χ x * (W1p.value p x - W1p.value q x) := by
      have h1 := W1p.value_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens Euclid3)) (p := 2)
        hχ hM_χ (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x) (p - q)
      have hcomb : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
          W1p.value r x = χ x * (W1p.value p x - W1p.value q x) := by
        filter_upwards [h1, W1p.value_sub_ae p q] with x hx1 hx2
        rw [hx1, smul_eq_mul, hx2, Pi.sub_apply]
      simpa [Opens.coe_top, Measure.restrict_univ] using hcomb
    have hpq_U : ∀ᵐ x ∂(volume : Measure Euclid3),
        x ∈ (U_ext : Set Euclid3) → W1p.value p x = W1p.value q x := by
      rw [← ae_restrict_iff' U_ext.isOpen.measurableSet]
      filter_upwards [W1p.value_restrictL_ae (le_top : U_ext ≤ ⊤) p,
        W1p.value_restrictL_ae (le_top : U_ext ≤ ⊤) q] with x hx1 hx2
      rw [← hx1, ← hx2, hpq_ext]
    filter_upwards [hval_r, hfront_ae, hpq_U] with x hxr hxnf hxpq hxnotΩ
    rw [hxr]
    have hxnotcl : x ∉ closure Ω := fun hxcl ↦
      hxnf ⟨hxcl, by rwa [hΩ.isOpen.interior_eq]⟩
    by_cases hxB : x ∈ ball (0 : Euclid3) R
    · rw [hxpq ⟨hxB, hxnotcl⟩, sub_self, mul_zero]
    · have hxts : x ∉ tsupport χ := fun hts ↦ hxB (hχ_supp hts)
      rw [image_eq_zero_of_notMem_tsupport hxts, zero_mul]
  have hχ_one_Ω : ∀ x ∈ Ω, χ x = 1 ∧ _root_.gradient χ x = 0 := by
    intro x hx
    have hxint : x ∈ interior (χ ⁻¹' {1}) := hχ_one (subset_closure hx)
    have h1 : χ x = 1 := interior_subset hxint
    have hev : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := mem_interior_iff_mem_nhds.1 hxint
    have hfd : fderiv ℝ χ x = 0 := by
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (1 : ℝ)
    exact ⟨h1, by rw [_root_.gradient, hfd, map_zero]⟩
  refine ⟨restrictL_mem_w1p0Submodule_of_ae_zero_outside hΩ r hr_zero, ?_, ?_⟩
  · have hmul := (W1p.value_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens Euclid3)) (p := 2)
      hχ hM_χ (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x) (p - q)).filter_mono
        (ae_mono (Measure.restrict_mono (subset_univ Ω) le_rfl))
    have hsub := (W1p.value_sub_ae p q).filter_mono
      (ae_mono (Measure.restrict_mono (subset_univ Ω) le_rfl))
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet,
      W1p.value_restrictL_ae (le_top : Ω_E ≤ ⊤) r, hmul, hsub] with x hx h1 h2 h3
    rw [h1, h2, (hχ_one_Ω x hx).1, one_smul, h3, Pi.sub_apply]
  · have hmul := (W1p.gradient_contDiffSMul_ae (mu := volume) (Omega := (⊤ : Opens Euclid3))
      (p := 2) hχ hM_χ (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x) (p - q)).filter_mono
        (ae_mono (Measure.restrict_mono (subset_univ Ω) le_rfl))
    have hsub : ∀ᵐ x ∂volume.restrict Ω,
        W1p.gradient (p - q) x = W1p.gradient p x - W1p.gradient q x := by
      have h := Lp.coeFn_sub (W1p.gradient p) (W1p.gradient q)
      rw [← W1p.gradient_sub] at h
      exact h.filter_mono (ae_mono (Measure.restrict_mono (subset_univ Ω) le_rfl))
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet,
      W1p.gradient_restrictL_ae (le_top : Ω_E ≤ ⊤) r, hmul, hsub] with x hx h1 h2 h3
    obtain ⟨hχ1, hχg⟩ := hχ_one_Ω x hx
    rw [h1, h2, hχ1, hχg, one_smul, smul_zero, add_zero, h3]

private lemma norm_sub_sq_le_two_mul_add {a b : ℝ} :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  nlinarith [sq_nonneg (a + b)]

private lemma norm_add_sq_le_two_mul_add {a b : ℝ} :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  nlinarith [sq_nonneg (a - b)]

private lemma remainder_val_norm_sub_sq_le {Ω : Set Euclid3} (hΩ_open : IsOpen Ω)
    (B_E : Opens Euclid3) (hΩ_B : Ω ⊆ (B_E : Set Euclid3))
    {p₁ p₂ q₁ q₂ : W1p (volume : Measure Euclid3) ⊤ 2}
    {r₁ r₂ : W1p (volume : Measure Euclid3) ⟨Ω, hΩ_open⟩ 2}
    (hr₁ : ∀ᵐ x ∂volume.restrict Ω, W1p.value r₁ x = W1p.value p₁ x - W1p.value q₁ x)
    (hr₂ : ∀ᵐ x ∂volume.restrict Ω, W1p.value r₂ x = W1p.value p₂ x - W1p.value q₂ x) :
    ‖W1p.value r₁ - W1p.value r₂‖ ^ 2 ≤
      2 * ‖ballValueCLM B_E p₁ - ballValueCLM B_E p₂‖ ^ 2 + 2 * ‖q₁ - q₂‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value r₁ - W1p.value r₂)]
  have hae : ∀ᵐ x ∂volume.restrict Ω,
      ‖(W1p.value r₁ - W1p.value r₂) x‖ ^ 2 ≤
        2 * ‖(ballValueCLM B_E p₁ - ballValueCLM B_E p₂) x‖ ^ 2 +
          2 * ‖W1p.value (q₁ - q₂) x‖ ^ 2 := by
    have hq_sub := (W1p.value_sub_ae q₁ q₂).filter_mono
      (ae_mono (Measure.restrict_mono (subset_univ Ω) le_rfl))
    filter_upwards [Lp.coeFn_sub (W1p.value r₁) (W1p.value r₂),
      hr₁, hr₂, ballValueCLM_sub_ae B_E hΩ_B p₁ p₂, hq_sub] with x h1 h2 h3 h4 h5
    have h1' : (W1p.value r₁ - W1p.value r₂) x = W1p.value r₁ x - W1p.value r₂ x := h1
    have h5' : W1p.value (q₁ - q₂) x = W1p.value q₁ x - W1p.value q₂ x := h5
    have hdiff : (W1p.value r₁ - W1p.value r₂) x =
        (ballValueCLM B_E p₁ - ballValueCLM B_E p₂) x - W1p.value (q₁ - q₂) x := by
      linarith
    rw [hdiff]
    exact norm_sub_sq_le_two_mul_add
  have hint1 : Integrable (fun x ↦ 2 * ‖(ballValueCLM B_E p₁ - ballValueCLM B_E p₂) x‖ ^ 2)
      (volume.restrict Ω) :=
    ((integrable_norm_sq_of_lp (ballValueCLM B_E p₁ - ballValueCLM B_E p₂)).mono_measure
      (Measure.restrict_mono hΩ_B le_rfl)).const_mul 2
  have hint2 : Integrable (fun x ↦ 2 * ‖W1p.value (q₁ - q₂) x‖ ^ 2) (volume.restrict Ω) :=
    ((integrable_norm_sq_of_lp (W1p.value (q₁ - q₂))).mono_measure
      (Measure.restrict_mono (subset_univ Ω) le_rfl)).const_mul 2
  have hle_int : ∫ x in Ω, ‖(W1p.value r₁ - W1p.value r₂) x‖ ^ 2 ≤
      ∫ x in Ω, (2 * ‖(ballValueCLM B_E p₁ - ballValueCLM B_E p₂) x‖ ^ 2 +
        2 * ‖W1p.value (q₁ - q₂) x‖ ^ 2) :=
    integral_mono_ae (integrable_norm_sq_of_lp _) (hint1.add hint2) hae
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hle_int
  have hbound1 := setIntegral_norm_sq_le_lp_sq hΩ_B (ballValueCLM B_E p₁ - ballValueCLM B_E p₂)
  have hbound2 : ∫ x in Ω, ‖W1p.value (q₁ - q₂) x‖ ^ 2 ≤ ‖q₁ - q₂‖ ^ 2 := by
    have h1 := setIntegral_norm_sq_le_lp_sq (subset_univ Ω) (W1p.value (q₁ - q₂))
    have h2 : ‖W1p.value (q₁ - q₂)‖ ≤ ‖q₁ - q₂‖ := W1p.norm_value_le (q₁ - q₂)
    nlinarith [norm_nonneg (W1p.value (q₁ - q₂)), norm_nonneg (q₁ - q₂)]
  change ∫ x in Ω, ‖(W1p.value r₁ - W1p.value r₂) x‖ ^ 2 ≤ _
  linarith

private lemma remainder_val_cauchy {Ω : Set Euclid3} (hΩ_open : IsOpen Ω) (B_E : Opens Euclid3)
    (hΩ_B : Ω ⊆ (B_E : Set Euclid3))
    {p q : ℕ → W1p (volume : Measure Euclid3) ⊤ 2}
    {rΩ : ℕ → W1p (volume : Measure Euclid3) ⟨Ω, hΩ_open⟩ 2}
    (hrΩ_val : ∀ n, ∀ᵐ x ∂volume.restrict Ω,
      W1p.value (rΩ n) x = W1p.value (p n) x - W1p.value (q n) x)
    (hcp : CauchySeq fun n ↦ ballValueCLM B_E (p n))
    (hq : CauchySeq q) :
    CauchySeq (fun n ↦ W1p.value (rΩ n)) := by
  refine cauchySeq_of_norm_sub_le_add (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 2)
    hcp hq fun m n ↦ ?_
  have hsq := remainder_val_norm_sub_sq_le hΩ_open B_E hΩ_B (hrΩ_val m) (hrΩ_val n)
  nlinarith [norm_nonneg (W1p.value (rΩ m) - W1p.value (rΩ n)),
    norm_nonneg (ballValueCLM B_E (p m) - ballValueCLM B_E (p n)), norm_nonneg (q m - q n)]

private lemma lp_norm_sq_le_two_sum_add {Ω S : Set Euclid3} (hΩS : Ω ⊆ S)
    (y : Lp Euclid3 2 (volume.restrict Ω))
    (fz : Fin 3 → Lp ℝ 2 (volume.restrict S))
    (g : Lp Euclid3 2 (volume.restrict (univ : Set Euclid3)))
    (hae : ∀ᵐ x ∂volume.restrict Ω,
      ‖y x‖ ^ 2 ≤ 2 * (∑ j : Fin 3, ‖fz j x‖ ^ 2) + 2 * ‖g x‖ ^ 2) :
    ‖y‖ ^ 2 ≤ 2 * (∑ j : Fin 3, ‖fz j‖ ^ 2) + 2 * ‖g‖ ^ 2 := by
  have hint_z : ∀ j : Fin 3, Integrable (fun x ↦ ‖fz j x‖ ^ 2) (volume.restrict Ω) :=
    fun j ↦ (integrable_norm_sq_of_lp (fz j)).mono_measure (Measure.restrict_mono hΩS le_rfl)
  have hint1 : Integrable (fun x ↦ 2 * ∑ j : Fin 3, ‖fz j x‖ ^ 2) (volume.restrict Ω) :=
    (integrable_finsetSum _ fun j _ ↦ hint_z j).const_mul 2
  have hint2 : Integrable (fun x ↦ 2 * ‖g x‖ ^ 2) (volume.restrict Ω) :=
    ((integrable_norm_sq_of_lp g).mono_measure
      (Measure.restrict_mono (subset_univ Ω) le_rfl)).const_mul 2
  rw [← Lp.integral_norm_sq_eq_norm_sq y]
  have hle_int : ∫ x in Ω, ‖y x‖ ^ 2 ≤
      ∫ x in Ω, (2 * (∑ j : Fin 3, ‖fz j x‖ ^ 2) + 2 * ‖g x‖ ^ 2) :=
    integral_mono_ae (integrable_norm_sq_of_lp _) (hint1.add hint2) hae
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ hint_z j] at hle_int
  have hbound_z : ∑ j : Fin 3, ∫ x in Ω, ‖fz j x‖ ^ 2 ≤ ∑ j : Fin 3, ‖fz j‖ ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ setIntegral_norm_sq_le_lp_sq hΩS (fz j)
  have hbound_g : ∫ x in Ω, ‖g x‖ ^ 2 ≤ ‖g‖ ^ 2 :=
    setIntegral_norm_sq_le_lp_sq (subset_univ Ω) g
  linarith

private lemma remainder_field_ae_norm_sq_le {Ω : Set Euclid3} (B_E : Opens Euclid3)
    (hΩ_B : Ω ⊆ (B_E : Set Euclid3))
    {y₁ y₂ : Lp Euclid3 2 (volume.restrict Ω)}
    {q₁ q₂ : W1p (volume : Measure Euclid3) ⊤ 2}
    {z₁ z₂ : Fin 3 → W1p (volume : Measure Euclid3) ⊤ 2}
    (hy₁ : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin 3,
      y₁ x j = W1p.value (z₁ j) x + W1p.gradient q₁ x j)
    (hy₂ : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin 3,
      y₂ x j = W1p.value (z₂ j) x + W1p.gradient q₂ x j) :
    ∀ᵐ x ∂volume.restrict Ω,
      ‖(y₁ - y₂) x‖ ^ 2 ≤
        2 * (∑ j : Fin 3, ‖(ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j)) x‖ ^ 2) +
          2 * ‖W1p.gradient (q₁ - q₂) x‖ ^ 2 := by
  have hqg : ∀ᵐ x ∂volume.restrict Ω,
      W1p.gradient (q₁ - q₂) x = W1p.gradient q₁ x - W1p.gradient q₂ x := by
    have h := Lp.coeFn_sub (W1p.gradient q₁) (W1p.gradient q₂)
    rw [← W1p.gradient_sub] at h
    exact h.filter_mono (ae_mono (Measure.restrict_mono (subset_univ Ω) le_rfl))
  filter_upwards [Lp.coeFn_sub y₁ y₂, hy₁, hy₂, hqg,
    ballValueCLM_sub_ae B_E hΩ_B (z₁ 0) (z₂ 0),
    ballValueCLM_sub_ae B_E hΩ_B (z₁ 1) (z₂ 1),
    ballValueCLM_sub_ae B_E hΩ_B (z₁ 2) (z₂ 2)] with x hy1 hym hyn hqg' hz0 hz1 hz2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hzj : (ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j)) x =
      W1p.value (z₁ j) x - W1p.value (z₂ j) x := by
    fin_cases j <;> assumption
  have hy1j : (y₁ - y₂) x j = y₁ x j - y₂ x j := by
    have h : (y₁ - y₂) x = y₁ x - y₂ x := hy1
    rw [h, PiLp.sub_apply]
  have hqgj : W1p.gradient (q₁ - q₂) x j = W1p.gradient q₁ x j - W1p.gradient q₂ x j := by
    have h : W1p.gradient (q₁ - q₂) x = W1p.gradient q₁ x - W1p.gradient q₂ x := hqg'
    rw [h, PiLp.sub_apply]
  have hcoord : (y₁ - y₂) x j =
      (ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j)) x +
        W1p.gradient (q₁ - q₂) x j := by
    linarith [hym j, hyn j, hzj]
  rw [hcoord]
  exact norm_add_sq_le_two_mul_add

private lemma remainder_field_norm_sub_sq_le {Ω : Set Euclid3} (B_E : Opens Euclid3)
    (hΩ_B : Ω ⊆ (B_E : Set Euclid3))
    {y₁ y₂ : Lp Euclid3 2 (volume.restrict Ω)}
    {q₁ q₂ : W1p (volume : Measure Euclid3) ⊤ 2}
    {z₁ z₂ : Fin 3 → W1p (volume : Measure Euclid3) ⊤ 2}
    (hy₁ : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin 3,
      y₁ x j = W1p.value (z₁ j) x + W1p.gradient q₁ x j)
    (hy₂ : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin 3,
      y₂ x j = W1p.value (z₂ j) x + W1p.gradient q₂ x j) :
    ‖y₁ - y₂‖ ^ 2 ≤
      2 * (∑ j : Fin 3, ‖ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j)‖ ^ 2) +
        2 * ‖q₁ - q₂‖ ^ 2 := by
  have h1 := lp_norm_sq_le_two_sum_add hΩ_B (y₁ - y₂)
    (fun j ↦ ballValueCLM B_E (z₁ j) - ballValueCLM B_E (z₂ j)) (W1p.gradient (q₁ - q₂))
    (remainder_field_ae_norm_sq_le B_E hΩ_B hy₁ hy₂)
  have h2 : ‖W1p.gradient (q₁ - q₂)‖ ≤ ‖q₁ - q₂‖ := W1p.norm_gradient_le (q₁ - q₂)
  nlinarith [norm_nonneg (W1p.gradient (q₁ - q₂)), norm_nonneg (q₁ - q₂)]

private lemma remainder_field_cauchy {Ω : Set Euclid3} (hΩ_open : IsOpen Ω) (B_E : Opens Euclid3)
    (hΩ_B : Ω ⊆ (B_E : Set Euclid3))
    {u y : ℕ → Lp Euclid3 2 (volume.restrict Ω)}
    {p q : ℕ → W1p (volume : Measure Euclid3) ⊤ 2}
    {z : ℕ → Fin 3 → W1p (volume : Measure Euclid3) ⊤ 2}
    {rΩ : ℕ → W1p (volume : Measure Euclid3) ⟨Ω, hΩ_open⟩ 2}
    (hy_eq : ∀ n, y n = u n - W1p.gradient (rΩ n))
    (hdecomp : ∀ n, ∀ᵐ x ∂(volume : Measure Euclid3), ∀ j : Fin 3,
      Ω.indicator (u n : Euclid3 → Euclid3) x j = W1p.value (z n j) x + W1p.gradient (p n) x j)
    (hrΩ_grad : ∀ n, ∀ᵐ x ∂volume.restrict Ω,
      W1p.gradient (rΩ n) x = W1p.gradient (p n) x - W1p.gradient (q n) x)
    (hcz : ∀ j : Fin 3, CauchySeq fun n ↦ ballValueCLM B_E (z n j))
    (hq : CauchySeq q) :
    CauchySeq y := by
  let Z : ℕ → WithLp 2 (Fin 3 → Lp ℝ 2 (volume.restrict (B_E : Set Euclid3))) :=
    fun n ↦ WithLp.toLp 2 (fun j ↦ ballValueCLM B_E (z n j))
  have hZ_cauchy : CauchySeq Z := cauchySeq_withLp_fin3 hcz
  refine cauchySeq_of_norm_sub_le_add (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 2)
    hZ_cauchy hq fun m n ↦ ?_
  have hy_coord (k : ℕ) : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin 3,
      y k x j = W1p.value (z k j) x + W1p.gradient (q k) x j := by
    have hysub : ∀ᵐ x ∂volume.restrict Ω, y k x = u k x - W1p.gradient (rΩ k) x := by
      rw [hy_eq k]
      filter_upwards [Lp.coeFn_sub (u k) (W1p.gradient (rΩ k))] with x hx
      rw [hx, Pi.sub_apply]
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hysub,
      ae_restrict_of_ae (hdecomp k), hrΩ_grad k] with x hxΩ hyk hdk hrk j
    have hdkj := hdk j
    rw [indicator_of_mem hxΩ] at hdkj
    rw [hyk, PiLp.sub_apply, hdkj, hrk, PiLp.sub_apply]
    ring
  have hsq := remainder_field_norm_sub_sq_le B_E hΩ_B (hy_coord m) (hy_coord n)
  have hZsq : ‖Z m - Z n‖ ^ 2 =
      ∑ j : Fin 3, ‖ballValueCLM B_E (z m j) - ballValueCLM B_E (z n j)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Z]
  rw [← hZsq] at hsq
  nlinarith [norm_nonneg (y m - y n), norm_nonneg (Z m - Z n), norm_nonneg (q m - q n)]

private lemma real_epsDiv_sub_eq_on_w1p0 (Ω_E : Opens Euclid3)
    {ε : Euclid3 → ℝ} {ε_max : ℝ} (hε_meas : Measurable ε)
    (hε_abs : ∀ x ∈ (Ω_E : Set Euclid3), |ε x| ≤ ε_max)
    (u₁ u₂ : Lp Euclid3 2 (volume.restrict (Ω_E : Set Euclid3)))
    (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ω_E : Set Euclid3)))
    (hdiv₁ : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (Ω_E : Set Euclid3) φ →
      ∫ x in (Ω_E : Set Euclid3), ε x * ⟪u₁ x, _root_.gradient φ x⟫_ℝ =
        -∫ x in (Ω_E : Set Euclid3), g₁ x * φ x)
    (hdiv₂ : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (Ω_E : Set Euclid3) φ →
      ∫ x in (Ω_E : Set Euclid3), ε x * ⟪u₂ x, _root_.gradient φ x⟫_ℝ =
        -∫ x in (Ω_E : Set Euclid3), g₂ x * φ x)
    {v : W1p (volume : Measure Euclid3) Ω_E 2}
    (hv : v ∈ w1p0Submodule (volume : Measure Euclid3) Ω_E 2) :
    ∫ x in (Ω_E : Set Euclid3), ε x * ⟪(u₁ - u₂) x, W1p.gradient v x⟫_ℝ =
      -∫ x in (Ω_E : Set Euclid3), (g₁ - g₂) x * W1p.value v x := by
  have hw₁ := real_epsDiv_eq_on_w1p0 Ω_E hε_meas hε_abs u₁ g₁ hdiv₁ hv
  have hw₂ := real_epsDiv_eq_on_w1p0 Ω_E hε_meas hε_abs u₂ g₂ hdiv₂ hv
  have hlhs : ∫ x in (Ω_E : Set Euclid3), ε x * ⟪(u₁ - u₂) x, W1p.gradient v x⟫_ℝ =
      (∫ x in (Ω_E : Set Euclid3), ε x * ⟪u₁ x, W1p.gradient v x⟫_ℝ) -
      (∫ x in (Ω_E : Set Euclid3), ε x * ⟪u₂ x, W1p.gradient v x⟫_ℝ) := by
    rw [← integral_sub
      (integrable_real_eps_inner Ω_E.isOpen.measurableSet hε_meas hε_abs u₁ _)
      (integrable_real_eps_inner Ω_E.isOpen.measurableSet hε_meas hε_abs u₂ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u₁ u₂] with x hx
    rw [hx, Pi.sub_apply, inner_sub_left, mul_sub]
  have hrhs : ∫ x in (Ω_E : Set Euclid3), (g₁ - g₂) x * W1p.value v x =
      (∫ x in (Ω_E : Set Euclid3), g₁ x * W1p.value v x) -
      (∫ x in (Ω_E : Set Euclid3), g₂ x * W1p.value v x) := by
    have hint (g : Lp ℝ 2 (volume.restrict (Ω_E : Set Euclid3))) :
        Integrable (fun x ↦ g x * W1p.value v x) (volume.restrict (Ω_E : Set Euclid3)) := by
      refine (L2.integrable_inner g (W1p.value v)).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Real.inner_apply]
    rw [← integral_sub (hint g₁) (hint g₂)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g₁ g₂] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  rw [hlhs, hw₁, hw₂, hrhs]
  ring

private lemma gradient_cauchy_of_coercivity (Ω_E : Opens Euclid3)
    {ε : Euclid3 → ℝ} {ε_min ε_max B : ℝ} (hε_pos : 0 < ε_min) (hB0 : 0 ≤ B)
    (hε_meas : Measurable ε)
    (hε_bd : ∀ x ∈ (Ω_E : Set Euclid3), ε_min ≤ ε x ∧ ε x ≤ ε_max)
    {u y : ℕ → Lp Euclid3 2 (volume.restrict (Ω_E : Set Euclid3))}
    {g : ℕ → Lp ℝ 2 (volume.restrict (Ω_E : Set Euclid3))}
    {rΩ : ℕ → W1p (volume : Measure Euclid3) Ω_E 2}
    (hy_eq : ∀ n, y n = u n - W1p.gradient (rΩ n))
    (hg_le : ∀ n, ‖g n‖ ≤ B)
    (hdiv : ∀ n (φ : Euclid3 → ℝ), IsSmoothCompactSupportedOn (Ω_E : Set Euclid3) φ →
      ∫ x in (Ω_E : Set Euclid3), ε x * ⟪u n x, _root_.gradient φ x⟫_ℝ =
        -∫ x in (Ω_E : Set Euclid3), g n x * φ x)
    (hrΩ_mem : ∀ n, rΩ n ∈ w1p0Submodule (volume : Measure Euclid3) Ω_E 2)
    (hy_cauchy : CauchySeq y)
    (hrΩ_val_cauchy : CauchySeq (fun n ↦ W1p.value (rΩ n))) :
    CauchySeq (fun n ↦ W1p.gradient (rΩ n)) := by
  have hε_abs : ∀ x ∈ (Ω_E : Set Euclid3), |ε x| ≤ ε_max := fun x hx ↦ by
    rw [abs_of_nonneg (hε_pos.le.trans (hε_bd x hx).1)]
    exact (hε_bd x hx).2
  refine cauchySeq_of_norm_sub_sq_le (by positivity : (0 : ℝ) ≤ ε_max ^ 2 / ε_min ^ 2)
    (by positivity : (0 : ℝ) ≤ 4 * B / ε_min) hy_cauchy hrΩ_val_cauchy fun m n ↦ ?_
  have hweak_diff := real_epsDiv_sub_eq_on_w1p0 Ω_E hε_meas hε_abs (u m) (u n) (g m) (g n)
    (hdiv m) (hdiv n) (Submodule.sub_mem _ (hrΩ_mem m) (hrΩ_mem n))
  have hsplit_diff : ∀ᵐ x ∂volume.restrict (Ω_E : Set Euclid3),
      (u m - u n) x = (y m - y n) x + W1p.gradient (rΩ m - rΩ n) x := by
    have heq : u m - u n = (y m - y n) + W1p.gradient (rΩ m - rΩ n) := by
      rw [hy_eq m, hy_eq n, W1p.gradient_sub, sub_sub_sub_comm, sub_add_cancel]
    rw [heq]
    filter_upwards [Lp.coeFn_add (y m - y n) (W1p.gradient (rΩ m - rΩ n))] with x hx
    rw [hx, Pi.add_apply]
  have hcoerc := coercivity_gradient_sq_le Ω_E hε_pos hε_meas hε_bd
    (u m - u n) (y m - y n) (g m - g n) (rΩ m - rΩ n) hsplit_diff hweak_diff
  have hval_sub : W1p.value (rΩ m - rΩ n) = W1p.value (rΩ m) - W1p.value (rΩ n) := by
    simp only [← W1p.valueL_apply, map_sub]
  rw [W1p.gradient_sub, hval_sub] at hcoerc
  have hg_diff : ‖g m - g n‖ ≤ 2 * B := by
    have htri := norm_sub_le (g m) (g n)
    linarith [hg_le m, hg_le n]
  have hmul_g : ‖g m - g n‖ * ‖W1p.value (rΩ m) - W1p.value (rΩ n)‖ ≤
      (2 * B) * ‖W1p.value (rΩ m) - W1p.value (rΩ n)‖ :=
    mul_le_mul_of_nonneg_right hg_diff (norm_nonneg _)
  have hstep : (ε_min / 2) * ‖W1p.gradient (rΩ m) - W1p.gradient (rΩ n)‖ ^ 2 ≤
      (ε_max ^ 2 / (2 * ε_min)) * ‖y m - y n‖ ^ 2 +
        (2 * B) * ‖W1p.value (rΩ m) - W1p.value (rΩ n)‖ :=
    hcoerc.trans (by linarith)
  have hhalf_pos : 0 < ε_min / 2 := by positivity
  rw [← mul_le_mul_iff_right₀ hhalf_pos]
  have h1 : (ε_min / 2) * ((ε_max ^ 2 / ε_min ^ 2) * ‖y m - y n‖ ^ 2) =
      (ε_max ^ 2 / (2 * ε_min)) * ‖y m - y n‖ ^ 2 := by
    field_simp
  have h2 : (ε_min / 2) * ((4 * B / ε_min) * ‖W1p.value (rΩ m) - W1p.value (rΩ n)‖) =
      (2 * B) * ‖W1p.value (rΩ m) - W1p.value (rΩ n)‖ := by
    field_simp
    ring
  rw [mul_add, h1, h2]
  exact hstep

private theorem exists_subseq_tendsto_real_curlEpsDiv {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) {ε : Euclid3 → ℝ} {ε_min ε_max : ℝ}
    (hε_pos : 0 < ε_min) (hε_meas : Measurable ε)
    (hε_bd : ∀ x ∈ Ω, ε_min ≤ ε x ∧ ε x ≤ ε_max)
    {u w : ℕ → Lp Euclid3 2 (volume.restrict Ω)}
    {g : ℕ → Lp ℝ 2 (volume.restrict Ω)}
    (h0 : ∀ n (φ : Euclid3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (u n x 1 * partialDerivReal 2 φ x - u n x 2 * partialDerivReal 1 φ x) =
        ∫ x in Ω, w n x 0 * φ x)
    (h1 : ∀ n (φ : Euclid3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (u n x 2 * partialDerivReal 0 φ x - u n x 0 * partialDerivReal 2 φ x) =
        ∫ x in Ω, w n x 1 * φ x)
    (h2 : ∀ n (φ : Euclid3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (u n x 0 * partialDerivReal 1 φ x - u n x 1 * partialDerivReal 0 φ x) =
        ∫ x in Ω, w n x 2 * φ x)
    (hdiv : ∀ n (φ : Euclid3 → ℝ), IsSmoothCompactSupportedOn Ω φ →
      ∫ x in Ω, ε x * ⟪u n x, _root_.gradient φ x⟫_ℝ = -∫ x in Ω, g n x * φ x)
    {B : ℝ} (hB : ∀ n, ‖u n‖ + ‖w n‖ + ‖g n‖ ≤ B) :
    ∃ (u_lim : Lp Euclid3 2 (volume.restrict Ω)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun n ↦ u (φ n)) atTop (nhds u_lim) := by
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  let Ω_E : Opens Euclid3 := ⟨Ω, hΩ_open⟩
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  have hu_le : ∀ n, ‖u n‖ ≤ B := fun n ↦ by
    linarith [hB n, norm_nonneg (w n), norm_nonneg (g n)]
  have huw_le : ∀ n, ‖u n‖ + ‖w n‖ ≤ B := fun n ↦ by
    linarith [hB n, norm_nonneg (g n)]
  have hg_le : ∀ n, ‖g n‖ ≤ B := fun n ↦ by
    linarith [hB n, norm_nonneg (u n), norm_nonneg (w n)]
  have hhelm : ∀ n, ∃ (p : W1p (volume : Measure Euclid3) ⊤ 2)
      (z : Fin 3 → W1p (volume : Measure Euclid3) ⊤ 2),
      ‖p‖ ≤ 12 * B ∧ (∀ j : Fin 3, ‖z j‖ ≤ 8 * B) ∧
      ∀ᵐ x ∂(volume : Measure Euclid3), ∀ j : Fin 3,
        Ω.indicator (u n : Euclid3 → Euclid3) x j = W1p.value (z j) x + W1p.gradient p x j := by
    intro n
    obtain ⟨p, z, hp, hz, hdec⟩ := exists_shiftedHelmholtz_of_realH0Curl hΩ_open.measurableSet
      (u n) (w n) (h0 n) (h1 n) (h2 n)
    exact ⟨p, z, hp.trans (by linarith [hu_le n]), fun j ↦ (hz j).trans (by linarith [huw_le n]),
      hdec⟩
  choose p z hp_bd hz_bd hdecomp using hhelm
  obtain ⟨R, hR, hclΩ_half, E_ext, hE_ext⟩ :=
    exists_shell_extensionL_of_isBoundedLipschitzDomain hΩ
  let B_E : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  let U_ext : Opens Euclid3 :=
    ⟨ball (0 : Euclid3) R \ closure Ω, isOpen_ball.sdiff isClosed_closure⟩
  have hclΩ_ballR : closure Ω ⊆ (B_E : Set Euclid3) :=
    hclΩ_half.trans (Metric.ball_subset_ball (by linarith))
  have hΩ_ballR : Ω ⊆ (B_E : Set Euclid3) := subset_closure.trans hclΩ_ballR
  have hT_ball : IsCompactOperator (ballValueCLM B_E) :=
    W1p.isCompactOperator_valueL_restrictL
      ((isCompact_closedBall (0 : Euclid3) R).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall)
      (subset_univ _)
  obtain ⟨φ₀, hφ₀, hcp₀⟩ := exists_subseq_cauchy_of_isCompactOperator hT_ball hp_bd
  obtain ⟨φ₁, hφ₁, hcz₁⟩ :=
    exists_subseq_cauchy_of_isCompactOperator hT_ball (fun n ↦ hz_bd (φ₀ n) 0)
  obtain ⟨φ₂, hφ₂, hcz₂⟩ :=
    exists_subseq_cauchy_of_isCompactOperator hT_ball (fun n ↦ hz_bd (φ₀ (φ₁ n)) 1)
  obtain ⟨φ₃, hφ₃, hcz₃⟩ :=
    exists_subseq_cauchy_of_isCompactOperator hT_ball (fun n ↦ hz_bd (φ₀ (φ₁ (φ₂ n))) 2)
  let φ : ℕ → ℕ := fun n ↦ φ₀ (φ₁ (φ₂ (φ₃ n)))
  have hφ : StrictMono φ := hφ₀.comp (hφ₁.comp (hφ₂.comp hφ₃))
  have hcp : CauchySeq (fun n ↦ ballValueCLM B_E (p (φ n))) :=
    hcp₀.comp_tendsto (hφ₁.comp (hφ₂.comp hφ₃)).tendsto_atTop
  have hcz : ∀ j : Fin 3, CauchySeq (fun n ↦ ballValueCLM B_E (z (φ n) j)) := by
    intro j
    fin_cases j
    · exact hcz₁.comp_tendsto (hφ₂.comp hφ₃).tendsto_atTop
    · exact hcz₂.comp_tendsto hφ₃.tendsto_atTop
    · exact hcz₃
  have hU_disj : ∀ x ∈ (U_ext : Set Euclid3), x ∉ Ω := fun _ hxU hmem ↦
    hxU.2 (subset_closure hmem)
  have hpU_cauchy := shell_restrict_cauchy_of_helmholtz B_E U_ext sdiff_subset hU_disj
    (u := fun n ↦ u (φ n)) (p := fun n ↦ p (φ n)) (z := fun n ↦ z (φ n))
    (fun n ↦ hdecomp (φ n)) hcp hcz
  let q : ℕ → W1p (volume : Measure Euclid3) ⊤ 2 :=
    fun n ↦ E_ext (W1p.restrictL (le_top : U_ext ≤ ⊤) (p (φ n)))
  have hq_cauchy : CauchySeq q := E_ext.uniformContinuous.comp_cauchySeq hpU_cauchy
  have hclΩ_cpt : IsCompact (closure Ω) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
  obtain ⟨χ, M_χ, hχ, _, hχ_one, _, hχ_supp, hM_χ, hχM, hgradχM⟩ :=
    hclΩ_cpt.exists_contDiff_cutoff_with_bounds isOpen_ball hclΩ_ballR
  let r : ℕ → W1p (volume : Measure Euclid3) ⊤ 2 :=
    fun n ↦ W1p.contDiffSMul χ hχ hM_χ (fun x _ ↦ hχM x) (fun x _ ↦ hgradχM x) (p (φ n) - q n)
  let rΩ : ℕ → W1p (volume : Measure Euclid3) Ω_E 2 :=
    fun n ↦ W1p.restrictL (le_top : Ω_E ≤ ⊤) (r n)
  have hr_props (n : ℕ) := cutoff_remainder_properties hΩ hχ hχ_one hχ_supp hM_χ hχM hgradχM
    (p (φ n)) (q n) (hE_ext _)
  have hrΩ_val_cauchy := remainder_val_cauchy hΩ_open B_E hΩ_ballR (fun n ↦ (hr_props n).2.1)
    hcp hq_cauchy
  let y : ℕ → Lp Euclid3 2 (volume.restrict Ω) := fun n ↦ u (φ n) - W1p.gradient (rΩ n)
  have hy_cauchy := remainder_field_cauchy hΩ_open B_E hΩ_ballR (u := fun n ↦ u (φ n))
    (y := y) (p := fun n ↦ p (φ n)) (q := q) (z := fun n ↦ z (φ n)) (rΩ := rΩ)
    (fun _ ↦ rfl) (fun n ↦ hdecomp (φ n)) (fun n ↦ (hr_props n).2.2) hcz hq_cauchy
  have hgrad_cauchy := gradient_cauchy_of_coercivity Ω_E hε_pos hB0 hε_meas hε_bd
    (u := fun n ↦ u (φ n)) (y := y) (g := fun n ↦ g (φ n)) (rΩ := rΩ)
    (fun _ ↦ rfl) (fun n ↦ hg_le (φ n)) (fun n ↦ hdiv (φ n)) (fun n ↦ (hr_props n).1)
    hy_cauchy hrΩ_val_cauchy
  have hu_cauchy : CauchySeq (fun n ↦ u (φ n)) := by
    refine cauchySeq_of_norm_sub_le_add zero_le_one zero_le_one hy_cauchy hgrad_cauchy fun m n ↦ ?_
    have heq : u (φ m) - u (φ n) =
        (y m - y n) + (W1p.gradient (rΩ m) - W1p.gradient (rΩ n)) := by
      dsimp only [y]
      rw [sub_sub_sub_comm, sub_add_cancel]
    rw [heq]
    simpa [one_mul] using norm_add_le (y m - y n) (W1p.gradient (rΩ m) - W1p.gradient (rΩ n))
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  exact ⟨u_lim, φ, hφ, hu_lim⟩

end RealWeberPicardStages

section ComplexSplittingAndMainProof

private lemma norm_toLp_le_of_coord_le {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    (v : EuclideanSpace 𝕜₁ (Fin 3)) (w : Fin 3 → 𝕜₂) (h : ∀ j : Fin 3, ‖w j‖ ≤ ‖v j‖) :
    ‖WithLp.toLp 2 w‖ ≤ ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := h j
    nlinarith [norm_nonneg (w j), norm_nonneg (v j)]
  nlinarith [norm_nonneg (WithLp.toLp 2 w), norm_nonneg v]

private noncomputable def vec3CReCLM : Vec3C →L[ℝ] Euclid3 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ (v j).re
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun c v ↦ by ext j; simp }
    1
    (fun v ↦ by
      simpa [one_mul] using norm_toLp_le_of_coord_le v (fun j ↦ (v j).re)
        fun j ↦ by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (v j))

private noncomputable def vec3CImCLM : Vec3C →L[ℝ] Euclid3 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ (v j).im
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun c v ↦ by ext j; simp }
    1
    (fun v ↦ by
      simpa [one_mul] using norm_toLp_le_of_coord_le v (fun j ↦ (v j).im)
        fun j ↦ by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (v j))

private noncomputable def realToVec3CCLM : Euclid3 →L[ℝ] Vec3C :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ (v j : ℂ)
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun c v ↦ by ext j; simp }
    1
    (fun v ↦ by
      simpa [one_mul] using norm_toLp_le_of_coord_le v (fun j ↦ (v j : ℂ))
        fun j ↦ by simp)

private noncomputable def iRealToVec3CCLM : Euclid3 →L[ℝ] Vec3C :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ Complex.I * (v j : ℂ)
      map_add' := fun u v ↦ by ext j; simp [mul_add]
      map_smul' := fun c v ↦ by ext j; simp; ring }
    1
    (fun v ↦ by
      simpa [one_mul] using norm_toLp_le_of_coord_le v (fun j ↦ Complex.I * (v j : ℂ))
        fun j ↦ by simp)

private lemma norm_vec3CReCLM_le : ‖vec3CReCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_vec3CImCLM_le : ‖vec3CImCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma lp_vec3C_re_add_i_im {Ω : Set Euclid3}
    (u : Lp Vec3C 2 (volume.restrict Ω)) :
    realToVec3CCLM.compLp (vec3CReCLM.compLp u) +
      iRealToVec3CCLM.compLp (vec3CImCLM.compLp u) = u := by
  ext1
  filter_upwards [Lp.coeFn_add (realToVec3CCLM.compLp (vec3CReCLM.compLp u))
      (iRealToVec3CCLM.compLp (vec3CImCLM.compLp u)),
    realToVec3CCLM.coeFn_compLp (vec3CReCLM.compLp u),
    iRealToVec3CCLM.coeFn_compLp (vec3CImCLM.compLp u),
    vec3CReCLM.coeFn_compLp u, vec3CImCLM.coeFn_compLp u] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3, h4, h5]
  ext j
  change ((u x j).re : ℂ) + Complex.I * ((u x j).im : ℂ) = u x j
  rw [mul_comm]
  exact Complex.re_add_im (u x j)

private lemma partialDerivReal_eq_gradient_apply (j : Fin 3) (φ : Euclid3 → ℝ) (x : Euclid3) :
    partialDerivReal j φ x = _root_.gradient φ x j := by
  rw [partialDerivReal_apply, ← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

private lemma partialDerivComplex_ofReal (j : Fin 3) {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    partialDerivComplex j (fun y ↦ (φ y : ℂ)) x = (partialDerivReal j φ x : ℂ) := by
  have hd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
  rw [partialDerivComplex_apply, partialDerivReal_apply]
  have hfd : fderiv ℝ (fun y ↦ (φ y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ φ x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hfd]
  rfl

private lemma partialDerivComplex_zero (j : Fin 3) (x : Euclid3) :
    partialDerivComplex j (fun _ : Euclid3 ↦ (0 : ℂ)) x = 0 := by
  simp [partialDerivComplex_apply]

private lemma real_h0Curl_slot {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {u w : Lp Vec3C 2 (volume.restrict Ω)} (hcurl : MemH0CurlOn Ω u w)
    (k : Fin 3) (φ : Euclid3 → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    let Φ : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j ↦ if j = k then (φ x : ℂ) else 0
    (∫ x in Ω, (⟪u x, classicalCurlVec3C Φ x⟫_ℂ).re = ∫ x in Ω, (⟪w x, Φ x⟫_ℂ).re) ∧
    (∫ x in Ω, (⟪u x, classicalCurlVec3C Φ x⟫_ℂ).im = ∫ x in Ω, (⟪w x, Φ x⟫_ℂ).im) := by
  intro Φ
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj
      have heq : (fun x ↦ if j = j then (φ x : ℂ) else 0) = Complex.ofRealCLM ∘ φ := by
        ext x
        simp
      rw [heq]
      exact Complex.ofRealCLM.contDiff.comp hφ
    · simp [hj, contDiff_const]
  have hmΦ : MemLp Φ 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded hbdd hΦ_cd.continuous
  have hmc : MemLp (classicalCurlVec3C Φ) 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C hΦ_cd).continuous
  have hintL : Integrable (fun x ↦ ⟪u x, classicalCurlVec3C Φ x⟫_ℂ) (volume.restrict Ω) :=
    (Lp.memLp u).integrable_inner hmc
  have hintR : Integrable (fun x ↦ ⟪w x, Φ x⟫_ℂ) (volume.restrict Ω) :=
    (Lp.memLp w).integrable_inner hmΦ
  have heq := hcurl.2.2 Φ hΦ_cd
  constructor
  · have h1 := Complex.reCLM.integral_comp_comm hintL
    have h2 := Complex.reCLM.integral_comp_comm hintR
    simp only [Complex.reCLM_apply] at h1 h2
    rw [h1, h2, heq]
  · have h1 := Complex.imCLM.integral_comp_comm hintL
    have h2 := Complex.imCLM.integral_comp_comm hintR
    simp only [Complex.imCLM_apply] at h1 h2
    rw [h1, h2, heq]

private lemma real_h0Curl_from_slot {Ω : Set Euclid3}
    {u w : Lp Vec3C 2 (volume.restrict Ω)}
    (i₁ i₂ j₀ k₁ k₂ : Fin 3) (φ : Euclid3 → ℝ)
    (hre : ∫ x in Ω, ((u x i₁).re * partialDerivReal k₁ φ x -
        (u x i₂).re * partialDerivReal k₂ φ x) = ∫ x in Ω, (w x j₀).re * φ x)
    (him : ∫ x in Ω, ((u x i₁).im * partialDerivReal k₁ φ x -
        (u x i₂).im * partialDerivReal k₂ φ x) = ∫ x in Ω, (w x j₀).im * φ x) :
    (∫ x in Ω, (vec3CReCLM.compLp u x i₁ * partialDerivReal k₁ φ x -
      vec3CReCLM.compLp u x i₂ * partialDerivReal k₂ φ x) =
      ∫ x in Ω, vec3CReCLM.compLp w x j₀ * φ x) ∧
    (∫ x in Ω, (vec3CImCLM.compLp u x i₁ * partialDerivReal k₁ φ x -
      vec3CImCLM.compLp u x i₂ * partialDerivReal k₂ φ x) =
      ∫ x in Ω, vec3CImCLM.compLp w x j₀ * φ x) := by
  constructor
  · have hL : ∫ x in Ω, (vec3CReCLM.compLp u x i₁ * partialDerivReal k₁ φ x -
          vec3CReCLM.compLp u x i₂ * partialDerivReal k₂ φ x) =
        ∫ x in Ω, ((u x i₁).re * partialDerivReal k₁ φ x -
          (u x i₂).re * partialDerivReal k₂ φ x) :=
      integral_congr_ae ((vec3CReCLM.coeFn_compLp u).mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
    have hR : ∫ x in Ω, vec3CReCLM.compLp w x j₀ * φ x =
        ∫ x in Ω, (w x j₀).re * φ x :=
      integral_congr_ae ((vec3CReCLM.coeFn_compLp w).mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
    rw [hL, hR]
    exact hre
  · have hL : ∫ x in Ω, (vec3CImCLM.compLp u x i₁ * partialDerivReal k₁ φ x -
          vec3CImCLM.compLp u x i₂ * partialDerivReal k₂ φ x) =
        ∫ x in Ω, ((u x i₁).im * partialDerivReal k₁ φ x -
          (u x i₂).im * partialDerivReal k₂ φ x) :=
      integral_congr_ae ((vec3CImCLM.coeFn_compLp u).mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
    have hR : ∫ x in Ω, vec3CImCLM.compLp w x j₀ * φ x =
        ∫ x in Ω, (w x j₀).im * φ x :=
      integral_congr_ae ((vec3CImCLM.coeFn_compLp w).mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
    rw [hL, hR]
    exact him

private lemma real_h0Curl_of_memH0CurlOn {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {u w : Lp Vec3C 2 (volume.restrict Ω)}
    (hcurl : MemH0CurlOn Ω u w) :
    (∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (vec3CReCLM.compLp u x 1 * partialDerivReal 2 φ x -
        vec3CReCLM.compLp u x 2 * partialDerivReal 1 φ x) =
        ∫ x in Ω, vec3CReCLM.compLp w x 0 * φ x) ∧
    (∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (vec3CReCLM.compLp u x 2 * partialDerivReal 0 φ x -
        vec3CReCLM.compLp u x 0 * partialDerivReal 2 φ x) =
        ∫ x in Ω, vec3CReCLM.compLp w x 1 * φ x) ∧
    (∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (vec3CReCLM.compLp u x 0 * partialDerivReal 1 φ x -
        vec3CReCLM.compLp u x 1 * partialDerivReal 0 φ x) =
        ∫ x in Ω, vec3CReCLM.compLp w x 2 * φ x) ∧
    (∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (vec3CImCLM.compLp u x 1 * partialDerivReal 2 φ x -
        vec3CImCLM.compLp u x 2 * partialDerivReal 1 φ x) =
        ∫ x in Ω, vec3CImCLM.compLp w x 0 * φ x) ∧
    (∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (vec3CImCLM.compLp u x 2 * partialDerivReal 0 φ x -
        vec3CImCLM.compLp u x 0 * partialDerivReal 2 φ x) =
        ∫ x in Ω, vec3CImCLM.compLp w x 1 * φ x) ∧
    (∀ φ : Euclid3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, (vec3CImCLM.compLp u x 0 * partialDerivReal 1 φ x -
        vec3CImCLM.compLp u x 1 * partialDerivReal 0 φ x) =
        ∫ x in Ω, vec3CImCLM.compLp w x 2 * φ x) := by
  have hinner_eval (v : Vec3C) (a b c : ℂ) :
      ⟪v, WithLp.toLp 2 ![a, b, c]⟫_ℂ =
        star (v 0) * a + star (v 1) * b + star (v 2) * c := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply, mul_comm, add_assoc]
  have hreduce (k i₁ i₂ k₁ k₂ : Fin 3) (φ : Euclid3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hL : ∀ x, ⟪u x, classicalCurlVec3C
          (fun y ↦ WithLp.toLp 2 fun j : Fin 3 ↦ if j = k then (φ y : ℂ) else 0) x⟫_ℂ =
        star (u x i₁) * (partialDerivReal k₁ φ x : ℂ) -
          star (u x i₂) * (partialDerivReal k₂ φ x : ℂ))
      (hR : ∀ x, ⟪w x, WithLp.toLp 2 fun j : Fin 3 ↦ if j = k then (φ x : ℂ) else 0⟫_ℂ =
        star (w x k) * (φ x : ℂ)) :
      (∫ x in Ω, (vec3CReCLM.compLp u x i₁ * partialDerivReal k₁ φ x -
        vec3CReCLM.compLp u x i₂ * partialDerivReal k₂ φ x) =
        ∫ x in Ω, vec3CReCLM.compLp w x k * φ x) ∧
      (∫ x in Ω, (vec3CImCLM.compLp u x i₁ * partialDerivReal k₁ φ x -
        vec3CImCLM.compLp u x i₂ * partialDerivReal k₂ φ x) =
        ∫ x in Ω, vec3CImCLM.compLp w x k * φ x) := by
    obtain ⟨hre, him⟩ := real_h0Curl_slot hbdd hcurl k φ hφ
    refine real_h0Curl_from_slot i₁ i₂ k k₁ k₂ φ (by simpa [hL, hR] using hre) ?_
    have him' :
        ∫ x in Ω, -((u x i₁).im * partialDerivReal k₁ φ x -
          (u x i₂).im * partialDerivReal k₂ φ x) =
        ∫ x in Ω, -((w x k).im * φ x) := by
      simpa [hL, hR, sub_eq_add_neg, neg_add, add_comm] using him
    rw [integral_neg, integral_neg] at him'
    exact neg_inj.mp him'
  have hs0 (φ : Euclid3 → ℝ) (hφ : ContDiff ℝ ∞ φ) :=
    hreduce 0 1 2 2 1 φ hφ
      (fun x ↦ by
        rw [classicalCurlVec3C_def, hinner_eval]
        simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true,
          partialDerivComplex_zero, partialDerivComplex_ofReal _ hφ]
        ring)
      (fun x ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [RCLike.inner_apply, mul_comm])
  have hs1 (φ : Euclid3 → ℝ) (hφ : ContDiff ℝ ∞ φ) :=
    hreduce 1 2 0 0 2 φ hφ
      (fun x ↦ by
        rw [classicalCurlVec3C_def, hinner_eval]
        simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true,
          partialDerivComplex_zero, partialDerivComplex_ofReal _ hφ]
        ring)
      (fun x ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [RCLike.inner_apply, mul_comm])
  have hs2 (φ : Euclid3 → ℝ) (hφ : ContDiff ℝ ∞ φ) :=
    hreduce 2 0 1 1 0 φ hφ
      (fun x ↦ by
        rw [classicalCurlVec3C_def, hinner_eval]
        simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true,
          partialDerivComplex_zero, partialDerivComplex_ofReal _ hφ]
        ring)
      (fun x ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [RCLike.inner_apply, mul_comm])
  exact ⟨fun φ hφ _ ↦ (hs0 φ hφ).1, fun φ hφ _ ↦ (hs1 φ hφ).1, fun φ hφ _ ↦ (hs2 φ hφ).1,
    fun φ hφ _ ↦ (hs0 φ hφ).2, fun φ hφ _ ↦ (hs1 φ hφ).2, fun φ hφ _ ↦ (hs2 φ hφ).2⟩

private lemma real_epsDiv_of_hasWeakEpsDivOn {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    {u : Lp Vec3C 2 (volume.restrict Ω)} {g : Lp ℂ 2 (volume.restrict Ω)}
    (hdiv : HasWeakEpsDivOn Ω ε u g) :
    (∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
      ∫ x in Ω, ε x * ⟪vec3CReCLM.compLp u x, _root_.gradient φ x⟫_ℝ =
        -∫ x in Ω, Complex.reCLM.compLp g x * φ x) ∧
    (∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
      ∫ x in Ω, ε x * ⟪vec3CImCLM.compLp u x, _root_.gradient φ x⟫_ℝ =
        -∫ x in Ω, Complex.imCLM.compLp g x * φ x) := by
  have hboth (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn Ω φ) :
      (∫ x in Ω, ε x * ⟪vec3CReCLM (u x), _root_.gradient φ x⟫_ℝ =
        -∫ x in Ω, (g x).re * φ x) ∧
      (∫ x in Ω, ε x * ⟪vec3CImCLM (u x), _root_.gradient φ x⟫_ℝ =
        -∫ x in Ω, (g x).im * φ x) := by
    let ψ : Euclid3 → ℂ := fun x ↦ (φ x : ℂ)
    have hψ : IsSmoothCompactComplexTestOn Ω ψ := by
      refine ⟨?_, ?_⟩
      · simpa [ψ] using hφ
      · refine ⟨?_, ?_, ?_⟩
        · change HasCompactSupport (fun _ : Euclid3 ↦ (0 : ℝ))
          exact HasCompactSupport.zero
        · change ContDiff ℝ ∞ (fun _ : Euclid3 ↦ (0 : ℝ))
          exact contDiff_const
        · simp [ψ]
    have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ
    have hmψ := memLp_of_isSmoothCompactComplexTestOn hψ
    have hintL : Integrable (fun x ↦ ⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ)
        (volume.restrict Ω) :=
      (memLp_eps_smul hε (Lp.memLp u)).integrable_inner hmg
    have hintR : Integrable (fun x ↦ star (g x) * ψ x) (volume.restrict Ω) := by
      refine ((Lp.memLp g).integrable_inner hmψ).congr (ae_of_all _ fun x ↦ ?_)
      simp [RCLike.inner_apply, mul_comm]
    have heq := hdiv.2.2 ψ hψ
    have hL_eval (x : Euclid3) :
        ⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ =
          ∑ j : Fin 3, star ((ε x : ℂ) * u x j) * (_root_.gradient φ x j : ℂ) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, classicalGradScalar3C_apply,
        partialDerivComplex_ofReal j hφ.2.1 x, partialDerivReal_eq_gradient_apply j φ x]
      simp [mul_comm]
    have hL_re (x : Euclid3) :
        (⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ).re =
          ε x * ⟪vec3CReCLM (u x), _root_.gradient φ x⟫_ℝ := by
      rw [hL_eval, Complex.re_sum, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((star ((ε x : ℂ) * u x j) * (_root_.gradient φ x j : ℂ)).re) =
        ε x * (_root_.gradient φ x j * (u x j).re)
      simp
      ring
    have hL_im (x : Euclid3) :
        (⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ).im =
          -(ε x * ⟪vec3CImCLM (u x), _root_.gradient φ x⟫_ℝ) := by
      rw [hL_eval, Complex.im_sum, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((star ((ε x : ℂ) * u x j) * (_root_.gradient φ x j : ℂ)).im) =
        -(ε x * (_root_.gradient φ x j * (u x j).im))
      simp
      ring
    have hR_re (x : Euclid3) : (star (g x) * ψ x).re = (g x).re * φ x := by
      simp [ψ]
    have hR_im (x : Euclid3) : (star (g x) * ψ x).im = -((g x).im * φ x) := by
      simp [ψ]
    constructor
    · have h1 := Complex.reCLM.integral_comp_comm hintL
      have h2 := Complex.reCLM.integral_comp_comm hintR
      simp only [Complex.reCLM_apply] at h1 h2
      have hre : ∫ x in Ω, (⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ).re =
          -∫ x in Ω, (star (g x) * ψ x).re := by
        rw [h1, h2, heq, Complex.neg_re]
      rw [integral_congr_ae (ae_of_all _ hL_re), integral_congr_ae (ae_of_all _ hR_re)] at hre
      exact hre
    · have h1 := Complex.imCLM.integral_comp_comm hintL
      have h2 := Complex.imCLM.integral_comp_comm hintR
      simp only [Complex.imCLM_apply] at h1 h2
      have him : ∫ x in Ω, (⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ).im =
          -∫ x in Ω, (star (g x) * ψ x).im := by
        rw [h1, h2, heq, Complex.neg_im]
      rw [integral_congr_ae (ae_of_all _ hL_im), integral_congr_ae (ae_of_all _ hR_im),
        integral_neg, integral_neg] at him
      exact neg_inj.mp him
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · have hL : ∫ x in Ω, ε x * ⟪vec3CReCLM.compLp u x, _root_.gradient φ x⟫_ℝ =
        ∫ x in Ω, ε x * ⟪vec3CReCLM (u x), _root_.gradient φ x⟫_ℝ :=
      integral_congr_ae ((vec3CReCLM.coeFn_compLp u).mono fun x hx ↦ by dsimp only; rw [hx])
    have hR : ∫ x in Ω, Complex.reCLM.compLp g x * φ x = ∫ x in Ω, (g x).re * φ x :=
      integral_congr_ae ((Complex.reCLM.coeFn_compLp g).mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
    rw [hL, hR]
    exact (hboth φ hφ).1
  · have hL : ∫ x in Ω, ε x * ⟪vec3CImCLM.compLp u x, _root_.gradient φ x⟫_ℝ =
        ∫ x in Ω, ε x * ⟪vec3CImCLM (u x), _root_.gradient φ x⟫_ℝ :=
      integral_congr_ae ((vec3CImCLM.coeFn_compLp u).mono fun x hx ↦ by dsimp only; rw [hx])
    have hR : ∫ x in Ω, Complex.imCLM.compLp g x * φ x = ∫ x in Ω, (g x).im * φ x :=
      integral_congr_ae ((Complex.imCLM.coeFn_compLp g).mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
    rw [hL, hR]
    exact (hboth φ hφ).2

private lemma compLp_norm_le_of_opNorm_le_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Euclid3} (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (f : Lp E 2 μ) :
    ‖L.compLp f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [L.coeFn_compLp f] with x hx
  rw [hx]
  exact (L.le_opNorm (f x)).trans (by nlinarith [norm_nonneg (f x)])

private lemma norm_curlEpsDiv_components_le {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {ε : Euclid3 → ℝ}
    {hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)}
    (T : curlEpsDivH0Submodule hbdd hε) :
    ‖T.1.ofLp.1 0‖ ≤ ‖T‖ ∧ ‖T.1.ofLp.1 1‖ ≤ ‖T‖ ∧ ‖T.1.ofLp.2‖ ≤ ‖T‖ := by
  have hfst : ‖T.1.ofLp.1‖ ≤ ‖T‖ := by
    rw [← Submodule.norm_coe]
    exact WithLp.norm_fst_le (HCurlGraphAmbient Ω) T.1
  have hsnd : ‖T.1.ofLp.2‖ ≤ ‖T‖ := by
    rw [← Submodule.norm_coe]
    exact WithLp.norm_snd_le (HCurlGraphAmbient Ω) T.1
  have h0 : ‖T.1.ofLp.1 0‖ ≤ ‖T.1.ofLp.1‖ := PiLp.norm_apply_le (T.1.ofLp.1) 0
  have h1 : ‖T.1.ofLp.1 1‖ ≤ ‖T.1.ofLp.1‖ := PiLp.norm_apply_le (T.1.ofLp.1) 1
  exact ⟨h0.trans hfst, h1.trans hfst, hsnd⟩

public section

/-- Pure-proof under standard Lean axioms of the Weber--Picard compact embedding theorem for
$\mathbf{H}_0(\mathrm{curl}, \Omega) \cap \mathbf{H}(\mathrm{div}_\varepsilon, \Omega)$ on
bounded Lipschitz domains $\Omega \subset \mathbb{R}^3$ with measurable uniformly positive bounded
permittivity $\varepsilon \in L^\infty(\Omega)$. -/
theorem weberPicard_curlEpsDiv_compact_proof {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (hbd : ∃ ε_min ε_max : ℝ, 0 < ε_min ∧ ε_min ≤ ε_max ∧ Measurable ε ∧
      ∀ x ∈ Ω, ε_min ≤ ε x ∧ ε x ≤ ε_max) :
    IsCompactOperator (curlEpsDivToL2CLM (isBoundedLipschitzDomain_iff.mp hΩ).1 hε) := by
  obtain ⟨ε_min, ε_max, hε_pos, _, hε_meas, hε_bd⟩ := hbd
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  let f := curlEpsDivToL2CLM hbdd hε
  change IsCompactOperator f.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall f.toLinearMap zero_lt_one,
    isCompact_iff_isSeqCompact]
  intro y hy
  have happrox : ∀ n : ℕ, ∃ T : curlEpsDivH0Submodule hbdd hε,
      ‖T‖ ≤ 1 ∧ dist (y n) (f T) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨v, ⟨T, hT, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 (hy n) _ hpos
    have hT_le : ‖T‖ ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hT
      exact hT
    exact ⟨T, hT_le, hdist⟩
  choose T hT_norm hT_dist using happrox
  let uRe : ℕ → Lp Euclid3 2 (volume.restrict Ω) := fun n ↦ vec3CReCLM.compLp ((T n).1.ofLp.1 0)
  let wRe : ℕ → Lp Euclid3 2 (volume.restrict Ω) := fun n ↦ vec3CReCLM.compLp ((T n).1.ofLp.1 1)
  let gRe : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun n ↦ Complex.reCLM.compLp ((T n).1.ofLp.2)
  let uIm : ℕ → Lp Euclid3 2 (volume.restrict Ω) := fun n ↦ vec3CImCLM.compLp ((T n).1.ofLp.1 0)
  let wIm : ℕ → Lp Euclid3 2 (volume.restrict Ω) := fun n ↦ vec3CImCLM.compLp ((T n).1.ofLp.1 1)
  let gIm : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun n ↦ Complex.imCLM.compLp ((T n).1.ofLp.2)
  have hcurl_split (n : ℕ) := real_h0Curl_of_memH0CurlOn hbdd (T n).2.1
  have hdiv_split (n : ℕ) := real_epsDiv_of_hasWeakEpsDivOn hε (T n).2.2
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have hB_re : ∀ n, ‖uRe n‖ + ‖wRe n‖ + ‖gRe n‖ ≤ 3 := fun n ↦ by
    obtain ⟨h0, h1, h2⟩ := norm_curlEpsDiv_components_le (T n)
    have hre0 := (compLp_norm_le_of_opNorm_le_one vec3CReCLM norm_vec3CReCLM_le _).trans
      (h0.trans (hT_norm n))
    have hre1 := (compLp_norm_le_of_opNorm_le_one vec3CReCLM norm_vec3CReCLM_le _).trans
      (h1.trans (hT_norm n))
    have hre2 := (compLp_norm_le_of_opNorm_le_one Complex.reCLM hre_norm _).trans
      (h2.trans (hT_norm n))
    linarith
  have hB_im : ∀ n, ‖uIm n‖ + ‖wIm n‖ + ‖gIm n‖ ≤ 3 := fun n ↦ by
    obtain ⟨h0, h1, h2⟩ := norm_curlEpsDiv_components_le (T n)
    have him0 := (compLp_norm_le_of_opNorm_le_one vec3CImCLM norm_vec3CImCLM_le _).trans
      (h0.trans (hT_norm n))
    have him1 := (compLp_norm_le_of_opNorm_le_one vec3CImCLM norm_vec3CImCLM_le _).trans
      (h1.trans (hT_norm n))
    have him2 := (compLp_norm_le_of_opNorm_le_one Complex.imCLM him_norm _).trans
      (h2.trans (hT_norm n))
    linarith
  obtain ⟨uRe_lim, φ₁, hφ₁, hRe_lim⟩ := exists_subseq_tendsto_real_curlEpsDiv hΩ hε_pos
    hε_meas hε_bd
    (fun n ↦ (hcurl_split n).1) (fun n ↦ (hcurl_split n).2.1) (fun n ↦ (hcurl_split n).2.2.1)
    (fun n ↦ (hdiv_split n).1) hB_re
  obtain ⟨uIm_lim, φ₂, hφ₂, hIm_lim⟩ := exists_subseq_tendsto_real_curlEpsDiv hΩ hε_pos
    hε_meas hε_bd
    (fun n ↦ (hcurl_split (φ₁ n)).2.2.2.1)
    (fun n ↦ (hcurl_split (φ₁ n)).2.2.2.2.1)
    (fun n ↦ (hcurl_split (φ₁ n)).2.2.2.2.2)
    (fun n ↦ (hdiv_split (φ₁ n)).2) (fun n ↦ hB_im (φ₁ n))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hRe_sub : Tendsto (fun n ↦ uRe (φ n)) atTop (nhds uRe_lim) :=
    hRe_lim.comp hφ₂.tendsto_atTop
  let Lre := realToVec3CCLM.compLpL (p := 2) (μ := volume.restrict Ω)
  let Lim := iRealToVec3CCLM.compLpL (p := 2) (μ := volume.restrict Ω)
  let u_lim : Lp Vec3C 2 (volume.restrict Ω) := Lre uRe_lim + Lim uIm_lim
  have hf_apply (S : curlEpsDivH0Submodule hbdd hε) : f S = S.1.ofLp.1 0 :=
    congr_fun (curlEpsDivToL2CLM_def hbdd hε) S
  have hfT_tend : Tendsto (fun n ↦ f (T (φ n))) atTop (nhds u_lim) := by
    have hsum : Tendsto (fun n ↦ Lre (uRe (φ n)) + Lim (uIm (φ n))) atTop (nhds u_lim) :=
      (Lre.continuous.tendsto uRe_lim |>.comp hRe_sub).add
        (Lim.continuous.tendsto uIm_lim |>.comp hIm_lim)
    refine hsum.congr fun n ↦ ?_
    rw [hf_apply (T (φ n))]
    exact lp_vec3C_re_add_i_im ((T (φ n)).1.ofLp.1 0)
  have hy_tend : Tendsto (fun n ↦ y (φ n)) atTop (nhds u_lim) := by
    rw [tendsto_iff_dist_tendsto_zero] at hfT_tend ⊢
    have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) + dist (f (T (φ n))) u_lim)
        atTop (nhds (0 + 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.add hfT_tend
    rw [add_zero] at hzero
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hzero
    have hle_n : (n : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.2 (hφ.id_le n)
    have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (dist_triangle (y (φ n)) (f (T (φ n))) u_lim).trans
      (by linarith [hT_dist (φ n)])
  have hu_mem : u_lim ∈ closure (f.toLinearMap '' Metric.closedBall 0 1) :=
    isClosed_closure.mem_of_tendsto hy_tend (Eventually.of_forall fun n ↦ hy (φ n))
  exact ⟨u_lim, hu_mem, φ, hφ, hy_tend⟩

end

end ComplexSplittingAndMainProof

end MeasureTheory
