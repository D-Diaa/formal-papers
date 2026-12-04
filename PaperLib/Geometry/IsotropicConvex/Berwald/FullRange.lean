module

public import PaperLib.Geometry.IsotropicConvex.Berwald.Inequality

import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Full-Range Continuous Berwald's Inequality (`-1 < p ≤ q`, `p, q ≠ 0`)

This module extends `PaperLib.Geometry.IsotropicConvex.Berwald.Inequality` from the positive
exponent range $0 < p \le q$ to the full Berwald range $p, q \in (-1, 0) \cup (0, \infty)$ with
$p \le q$:

- **Automatic interior strict positivity**: if $f$ is nonnegative and concave on a convex set
  $K \subseteq E$ and $f(x_0) > 0$ at some $x_0 \in K$, then $f(x) > 0$ at every
  $x \in \mathrm{int}(K)$ (`Convex.pos_on_interior_of_concaveOn_nonneg`).
- **Power-tail superlevel lower bound**: passing $M \to M_0^-$ in Brunn's superlevel concavity
  yields $\psi(t) = \mu_{\mathbb{R}}(\{x \in K \mid t \le f(x)\}) / \mu_{\mathbb{R}}(K) \ge
  (1 - t / M_0)^n$ on $(0, M_0)$, whence $0 \le 1 - \psi(t) \le (n / M_0) t$ near $t = 0$.
- **Negative-exponent integrability and layer-cake identity**: for $-1 < p < 0$,
  $x \mapsto f(x)^p$ is integrable on $K$ (`Convex.integrableOn_rpow_and_layercake_of_neg`) and
  \[
    \frac{1}{\mu(K)} \int_K f(x)^p\,\mathrm{d}\mu(x)
    = \int_{(0, \infty)} (-p)\,t^{p - 1}\,(1 - \psi(t))\,\mathrm{d}t.
  \]
- **Negative-exponent cone normalization**: for $m > 0$, $n \ge 1$, and $-1 < p < 0$,
  \[
    \binom{n + p}{n} \int_{(0, \infty)} (-p)\,t^{p - 1}\,
      \bigl(1 - \mathbf{1}_{[0, m]}(t)(1 - t / m)^n\bigr)\,\mathrm{d}t = m^p.
  \]
- **Full-range Continuous Berwald's inequality** (`Convex.berwald_integral_rpow_le_of_neg_one_lt`
  and `Convex.berwald_integral_rpow_le_of_neg_one_lt_of_isAddHaarMeasure`): for every compact
  convex body $K \subseteq E$ with $0 < \mu_{\mathbb{R}}(K)$, nonnegative concave $f$ on $K$,
  and $-1 < p \le q$ with $p \ne 0$ and $q \ne 0$,
  \[
    \Bigl(\binom{n + q}{n}\,\mu(K)^{-1} \int_K f(x)^q\,\mathrm{d}\mu(x)\Bigr)^{1/q}
    \le \Bigl(\binom{n + p}{n}\,\mu(K)^{-1} \int_K f(x)^p\,\mathrm{d}\mu(x)\Bigr)^{1/p}.
  \]

All results are proved under standard Lean axioms.
-/

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

section FullRangeBerwald

/-! ### 1. Interior strict positivity, boundary superlevel estimate, and negative layer-cake -/

/-- If a nonnegative concave function $f$ on a convex set $K$ is strictly positive at some point
$x_0 \in K$, then $f(x) > 0$ for every $x \in \mathrm{int}(K)$. -/
public theorem pos_on_interior_of_concaveOn_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f : E → ℝ} (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {x₀ : E} (hx₀K : x₀ ∈ K) (hx₀_pos : 0 < f x₀)
    {x : E} (hx : x ∈ interior K) : 0 < f x := by
  rcases eq_or_ne x x₀ with rfl | hxx₀
  · exact hx₀_pos
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hd_pos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.mpr hxx₀
    let t : ℝ := (r / 2) / ‖x - x₀‖
    have ht_pos : 0 < t := by positivity
    let y : E := x + t • (x - x₀)
    have hy_ball : y ∈ Metric.ball x r := by
      have hsub : y - x = t • (x - x₀) := add_sub_cancel_left _ _
      rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      rw [div_mul_cancel₀ _ hd_pos.ne']
      linarith
    have hyK : y ∈ K := hr_sub hy_ball
    set lam : ℝ := t / (1 + t)
    have hlam_pos : 0 < lam := by positivity
    have hlam_lt : lam < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h1lam : 1 - lam = 1 / (1 + t) := by
      have hden : 1 + t ≠ 0 := by positivity
      dsimp [lam]; field_simp [hden]; ring
    have hcomb : lam • x₀ + (1 - lam) • y = x := by
      dsimp [y]
      rw [h1lam, smul_add, smul_smul]
      have hmul : (1 / (1 + t)) * t = lam := by dsimp [lam]; ring
      rw [hmul]
      have hsum : lam • x₀ + ((1 / (1 + t)) • x + (lam • x - lam • x₀)) =
          (lam + 1 / (1 + t)) • x := by module
      have hre : lam • x₀ + ((1 / (1 + t)) • x + lam • (x - x₀)) =
          lam • x₀ + ((1 / (1 + t)) • x + (lam • x - lam • x₀)) := by rw [smul_sub]
      rw [hre, hsum, ← h1lam, add_sub_cancel, one_smul]
    have hconc := hf_conc.2 hx₀K hyK hlam_pos.le (sub_nonneg.mpr hlam_lt.le) (add_sub_cancel _ _)
    rw [hcomb] at hconc
    have hlo : 0 < lam • f x₀ := mul_pos hlam_pos hx₀_pos
    have h0 : 0 ≤ (1 - lam) • f y := mul_nonneg (sub_nonneg.mpr hlam_lt.le) (hf_nn y hyK)
    linarith

/-- On a compact convex body $K$ with positive volume, a nonnegative concave function attaining
a strictly positive value is strictly positive almost everywhere on $K$. -/
private lemma ae_pos_restrict_of_concaveOn_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    {f : E → ℝ} (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    (hf_ex : ∃ x₀ ∈ K, 0 < f x₀) :
    ∀ᵐ x ∂(volume.restrict K), 0 < f x := by
  obtain ⟨x₀, hx₀K, hx₀_pos⟩ := hf_ex
  have hfront : volume (K \ interior K) = 0 :=
    measure_mono_null (fun x hx ↦ show x ∈ frontier K from ⟨subset_closure hx.1, hx.2⟩)
      (hK_conv.addHaar_frontier volume)
  have hsub : {x : E | ¬ 0 < f x} ∩ K ⊆ K \ interior K := fun x hx ↦
    ⟨hx.2, fun hx_int ↦ hx.1 (pos_on_interior_of_concaveOn_nonneg hf_nn hf_conc hx₀K
      hx₀_pos hx_int)⟩
  rw [ae_iff, Measure.restrict_apply₀' hK_cpt.isClosed.measurableSet.nullMeasurableSet]
  exact measure_mono_null hsub hfront

/-- Quantitative polynomial upper bound $1 - (1 - u)^n \le n u$ for $u \in [0, 1]$ and
$n \in \mathbb{N}$. -/
private lemma one_sub_one_sub_pow_le_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    1 - (1 - u) ^ n ≤ (n : ℝ) * u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    calc 1 - (1 - u) ^ (n + 1)
        = (1 - (1 - u) ^ n) + (1 - u) ^ n * u := by ring
      _ ≤ (n : ℝ) * u + 1 * u :=
          add_le_add ih (mul_le_mul_of_nonneg_right (pow_le_one₀ h1u (sub_le_self _ hu0)) hu0)
      _ = ((n + 1 : ℕ) : ℝ) * u := by push_cast; ring

/-- A convex set with positive Lebesgue measure has nonempty interior. -/
private lemma interior_nonempty_of_convex_volumeReal_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_pos : 0 < volume.real K) :
    (interior K).Nonempty := by
  by_contra hemp
  have hemp' : interior K = ∅ := not_nonempty_iff_eq_empty.mp hemp
  have hK_eq_front : K ⊆ frontier K := fun x hx ↦
    ⟨subset_closure hx, by rw [hemp']; exact notMem_empty x⟩
  have hzero : volume K = 0 :=
    measure_mono_null hK_eq_front (hK_conv.addHaar_frontier volume)
  have hvol0 : volume.real K = 0 := by rw [measureReal_def, hzero, ENNReal.toReal_zero]
  linarith

/-- Positive-interior volume lower bound for superlevel sets below the supremum:
if $f$ is concave on a convex set $K$ with nonempty interior (equivalently positive volume),
and $u < f(x_0)$ for some $x_0 \in K$, then
$\mathrm{vol}_{\mathbb{R}}(\{x \in K \mid u \le f(x)\}) > 0$. -/
private lemma superlevel_volumeReal_pos_of_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K) (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_conc : ConcaveOn ℝ K f)
    {x₀ : E} (hx₀K : x₀ ∈ K) {u : ℝ} (hu : u < f x₀) :
    0 < volume.real {x ∈ K | u ≤ f x} := by
  have hK_fin : volume K ≠ ∞ := hK_cpt.measure_lt_top.ne
  obtain ⟨y₀, hy₀⟩ := interior_nonempty_of_convex_volumeReal_pos hK_conv hK_pos
  have hy₀K : y₀ ∈ K := interior_subset hy₀
  have hdiff : 0 < f x₀ - u := sub_pos.mpr hu
  have hf_cont : ContinuousOn f (interior K) :=
    (hf_conc.subset interior_subset hK_conv.interior).continuousOn isOpen_interior
  obtain ⟨lam, hlam0, hlam1, hlam_lt⟩ : ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      u < (1 - lam) * f x₀ + lam * f y₀ := by
    by_cases h0 : f x₀ ≤ f y₀
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      linarith
    · push Not at h0
      have hden : 0 < f x₀ - f y₀ := sub_pos.mpr h0
      set ε : ℝ := min (1 / 2) ((f x₀ - u) / (2 * (f x₀ - f y₀)))
      have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hdiff (by linarith))
      have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨ε, hε0, hε1, ?_⟩
      have hε_bd : ε * (f x₀ - f y₀) ≤ (f x₀ - u) / 2 := by
        rw [← le_div_iff₀ hden, div_div]
        exact min_le_right _ _
      linarith
  let z : E := (1 - lam) • x₀ + lam • y₀
  have hz_int : z ∈ interior K := by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
    rw [mem_interior_iff_mem_nhds]
    refine Metric.mem_nhds_iff.mpr ⟨lam * r, mul_pos hlam0 hr_pos, fun w hw ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    let y : E := y₀ + lam⁻¹ • (w - z)
    have hy_ball : y ∈ Metric.ball y₀ r := by
      have hsub : y - y₀ = lam⁻¹ • (w - z) := add_sub_cancel_left _ _
      rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le)]
      calc lam⁻¹ * ‖w - z‖ < lam⁻¹ * (lam * r) := mul_lt_mul_of_pos_left hw (inv_pos.mpr hlam0)
        _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hlam0.ne', one_mul]
    have hyK : y ∈ K := hr_sub hy_ball
    have hw_eq : (1 - lam) • x₀ + lam • y = w := by
      dsimp [y, z]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul]
      module
    rw [← hw_eq]
    exact hK_conv hx₀K hyK (sub_nonneg.mpr hlam1.le) hlam0.le (sub_add_cancel 1 lam)
  have hz_val : u < f z := by
    have hconc := hf_conc.2 hx₀K hy₀K (sub_nonneg.mpr hlam1.le) hlam0.le (sub_add_cancel 1 lam)
    simpa only [smul_eq_mul] using hlam_lt.trans_le hconc
  let U : Set E := {w ∈ interior K | u < f w}
  have hU_open : IsOpen U := by
    have hopen_in : IsOpen {w : interior K | u < f w} :=
      isOpen_Ioi.preimage hf_cont.domRestrict
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hopen_in
    have hU_eq : U = interior K ∩ W := by
      ext w; constructor
      · rintro ⟨hw, hwu⟩; exact ⟨hw, (Set.ext_iff.mp hW_eq ⟨w, hw⟩).mpr hwu⟩
      · rintro ⟨hw, hwW⟩; exact ⟨hw, (Set.ext_iff.mp hW_eq ⟨w, hw⟩).mp hwW⟩
    rw [hU_eq]; exact isOpen_interior.inter hW_open
  have hU_ne : U.Nonempty := ⟨z, hz_int, hz_val⟩
  have hU_sub : U ⊆ {x ∈ K | u ≤ f x} := fun _ hw ↦ ⟨interior_subset hw.1, hw.2.le⟩
  have hU_pos : 0 < volume.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne'
      (ne_top_of_le_ne_top hK_fin (measure_mono (fun _ hw ↦ interior_subset hw.1)))
  exact hU_pos.trans_le (measureReal_mono hU_sub (ne_top_of_le_ne_top hK_fin
    (measure_mono fun _ h ↦ h.1)))

/-- Limiting $(1/n)$-concavity lower bound for the normalized superlevel measure
$\psi(t) = \mathrm{vol}_{\mathbb{R}}(\{x \in K \mid t \le f(x)\}) / \mathrm{vol}_{\mathbb{R}}(K)$
on $(0, M_0)$, where $M_0 = \sup_{x \in K} f(x) > 0$. -/
private lemma one_sub_rpow_le_normalized_superlevel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {M₀ : ℝ} (hM₀_pos : 0 < M₀)
    (hM₀_sup : ∀ M : ℝ, M < M₀ → ∃ x ∈ K, M ≤ f x)
    {t : ℝ} (ht0 : 0 < t) (htM : t < M₀) :
    (1 - t / M₀) ^ Module.finrank ℝ E ≤
      volume.real {x ∈ K | t ≤ f x} / volume.real K := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let ψ : ℝ → ℝ := fun s ↦ volume.real {x ∈ K | s ≤ f x} / volume.real K
  have hψ0 : ψ 0 = 1 := by
    have heq : {x ∈ K | (0 : ℝ) ≤ f x} = K := by
      ext x; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hf_nn x hx⟩⟩
    dsimp [ψ]; rw [heq, div_self hK_pos.ne']
  have hψ_nn : ∀ s : ℝ, 0 ≤ ψ s := fun _ ↦ div_nonneg measureReal_nonneg hK_pos.le
  have h_for_M : ∀ M : ℝ, t < M → M < M₀ → (1 - t / M) ^ n ≤ ψ t := fun M htM' hMM₀ ↦ by
    obtain ⟨x₀, hx₀K, hMx₀⟩ := hM₀_sup ((M + M₀) / 2) (by linarith)
    have hMx₀_lt : M < f x₀ := (by linarith : M < (M + M₀) / 2).trans_le hMx₀
    have hψM_pos : 0 < ψ M :=
      div_pos (superlevel_volumeReal_pos_of_lt hK_conv hK_cpt hK_pos hf_conc hx₀K hMx₀_lt) hK_pos
    have hconc := isAlphaConcaveOn_volumeReal_superlevel_of_concaveOn hK_conv hK_cpt hf_conc
      ⟨x₀, hx₀K, hMx₀_lt.le⟩
    have hψ_conc : IsAlphaConcaveOn ((n : ℝ)⁻¹) (Icc (0 : ℝ) M) ψ :=
      (hconc.const_mul (inv_nonneg.mpr hK_pos.le)).congr fun s _ ↦ by
        dsimp [ψ]; ring
    have hM_pos : 0 < M := ht0.trans htM'
    set lam : ℝ := t / M
    have hlam0 : 0 ≤ lam := div_nonneg ht0.le hM_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hM_pos).mpr htM'.le
    have hcc := hψ_conc.apply_rpow_le (left_mem_Icc.mpr hM_pos.le) (right_mem_Icc.mpr hM_pos.le)
      (by rw [hψ0]; exact one_pos) hψM_pos (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
    rw [smul_zero, zero_add, smul_eq_mul,
      show lam * M = t by dsimp [lam]; field_simp [hM_pos.ne'],
      hψ0, Real.one_rpow, mul_one] at hcc
    have h1 : 1 - t / M ≤ (1 - lam) + lam * ψ M ^ (n : ℝ)⁻¹ := by
      have h2 : 0 ≤ lam * ψ M ^ (n : ℝ)⁻¹ := mul_nonneg hlam0 (Real.rpow_nonneg hψM_pos.le _)
      dsimp [lam]; linarith
    have hlo : 1 - t / M ≤ ψ t ^ (n : ℝ)⁻¹ := h1.trans hcc
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hlam1) hlo n
    rwa [← Real.rpow_natCast (ψ t ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul (hψ_nn t),
      inv_mul_cancel₀ hn_real.ne', Real.rpow_one] at hpow
  have hlim : Tendsto (fun M : ℝ ↦ (1 - t / M) ^ n) (𝓝[<] M₀) (𝓝 ((1 - t / M₀) ^ n)) := by
    have hc : ContinuousAt (fun M : ℝ ↦ (1 - t / M) ^ n) M₀ :=
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id hM₀_pos.ne')).pow n
    exact hc.continuousWithinAt.tendsto
  have hev : ∀ᶠ M in 𝓝[<] M₀, (1 - t / M) ^ n ≤ ψ t := by
    filter_upwards [Ioo_mem_nhdsLT htM] with M hM
    exact h_for_M M hM.1 hM.2
  exact le_of_tendsto hlim hev

/-- Every nonnegative concave function on a bounded convex set $K$ with positive volume in a
finite-dimensional normed space is bounded above on $K$. -/
private lemma exists_upper_bound_of_concaveOn_nonneg_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, f x ≤ M := by
  obtain ⟨x₀, hx₀⟩ := interior_nonempty_of_convex_volumeReal_pos hK_conv hK_pos
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hx₀K : x₀ ∈ K := interior_subset hx₀
  obtain ⟨R, hR_pos, hR_bnd⟩ : ∃ R > 0, ∀ y ∈ K, ‖y - x₀‖ ≤ R := by
    obtain ⟨C, hC⟩ := hK_cpt.isBounded.exists_norm_le
    refine ⟨max (C + ‖x₀‖) 1, by positivity, fun y hy ↦ ?_⟩
    calc ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
      _ ≤ C + ‖x₀‖ := by linarith [hC y hy]
      _ ≤ max (C + ‖x₀‖) 1 := le_max_left _ _
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  refine ⟨(1 + R / (r / 2)) * f x₀, mul_nonneg (by positivity) (hf_nn x₀ hx₀K), fun y hy ↦ ?_⟩
  rcases eq_or_ne y x₀ with hyx | hyx₀
  · rw [hyx]
    calc f x₀ = 1 * f x₀ := (one_mul _).symm
      _ ≤ (1 + R / (r / 2)) * f x₀ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hf_nn x₀ hx₀K)
  · have hd_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.mpr hyx₀.symm
    let z : E := x₀ + ((r / 2) / ‖x₀ - y‖) • (x₀ - y)
    have hz_ball : z ∈ Metric.ball x₀ r := by
      have hzsub : z - x₀ = ((r / 2) / ‖x₀ - y‖) • (x₀ - y) := add_sub_cancel_left _ _
      rw [Metric.mem_ball, dist_eq_norm, hzsub, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd_pos.ne']
      linarith
    have hzK : z ∈ K := hr_sub hz_ball
    set lam : ℝ := (r / 2) / (‖x₀ - y‖ + r / 2)
    have hlam_pos : 0 < lam := by positivity
    have hlam_lt : lam < 1 := (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ hd_pos)
    have hcomb : lam • y + (1 - lam) • z = x₀ := by
      have hden : ‖x₀ - y‖ + r / 2 ≠ 0 := by positivity
      have h1lam : 1 - lam = ‖x₀ - y‖ / (‖x₀ - y‖ + r / 2) := by
        dsimp [lam]; field_simp [hden]; ring
      dsimp [z]
      rw [h1lam, smul_add, smul_smul]
      have hmul : (‖x₀ - y‖ / (‖x₀ - y‖ + r / 2)) * ((r / 2) / ‖x₀ - y‖) = lam := by
        dsimp [lam]; field_simp [hden, hd_pos.ne']
      rw [hmul]
      have hsum : lam • y + ((‖x₀ - y‖ / (‖x₀ - y‖ + r / 2)) • x₀ + lam • (x₀ - y)) =
          (lam + ‖x₀ - y‖ / (‖x₀ - y‖ + r / 2)) • x₀ := by module
      rw [hsum, ← h1lam, add_sub_cancel, one_smul]
    have hconc := hf_conc.2 hy hzK hlam_pos.le (sub_nonneg.mpr hlam_lt.le) (add_sub_cancel _ _)
    rw [hcomb] at hconc
    have hlo : lam * f y ≤ f x₀ := by
      have h0 : 0 ≤ (1 - lam) • f z := smul_nonneg (sub_nonneg.mpr hlam_lt.le) (hf_nn z hzK)
      simpa only [smul_eq_mul] using le_trans (le_add_of_nonneg_right h0) hconc
    have hinv_le : lam⁻¹ ≤ 1 + R / (r / 2) := by
      dsimp [lam]
      rw [inv_div, add_div, div_self hr2_pos.ne', add_comm]
      have hnorm : ‖x₀ - y‖ ≤ R := by rw [norm_sub_rev]; exact hR_bnd y hy
      exact add_le_add_right (div_le_div_of_nonneg_right hnorm hr2_pos.le) 1
    calc f y = lam⁻¹ * (lam * f y) := by rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      _ ≤ lam⁻¹ * f x₀ := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hlam_pos.le)
      _ ≤ (1 + R / (r / 2)) * f x₀ := mul_le_mul_of_nonneg_right hinv_le (hf_nn x₀ hx₀K)

end FullRangeBerwald

end Convex

public section

namespace Convex

section FullRangeBerwald

/-- **Negative-exponent integrability and layer-cake identity**:
for $-1 < p < 0$, if $K \subseteq E$ is compact and convex with $0 < \mathrm{vol}_{\mathbb{R}}(K)$
and $f \colon E \to \mathbb{R}$ is measurable, nonnegative, concave on $K$, and attains a
strictly positive value at some point of $K$, then $x \mapsto f(x)^p$ is integrable on $K$ and
\[
  \frac{1}{|K|} \int_K f(x)^p\,\mathrm{d}x
  = \int_{(0, \infty)} (-p)\,t^{p - 1}\,
      \Bigl(1 - \frac{\mathrm{vol}_{\mathbb{R}}(\{x \in K \mid
        t \le f(x)\})}{|K|}\Bigr)\,\mathrm{d}t.
\] -/
theorem integrableOn_rpow_and_layercake_of_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_meas : AEMeasurable f (volume.restrict K))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    (hf_ex : ∃ x₀ ∈ K, 0 < f x₀)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) :
    IntegrableOn (fun x ↦ f x ^ p) K ∧
      (volume.real K)⁻¹ * ∫ x in K, f x ^ p =
        ∫ t in Ioi (0 : ℝ), (-p) * t ^ (p - 1) *
          (1 - volume.real {x ∈ K | t ≤ f x} / volume.real K) := by
  have hK_fin : volume K ≠ ∞ := hK_cpt.measure_lt_top.ne
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  let μK : Measure E := volume.restrict K
  have hμK_fin : μK univ < ⊤ := by simpa [μK] using hK_fin.lt_top
  have : IsFiniteMeasure μK := ⟨hμK_fin⟩
  let φ : ℝ → ℝ := fun t ↦ volume.real {x ∈ K | t ≤ f x}
  let ψ : ℝ → ℝ := fun t ↦ φ t / volume.real K
  have hφ_meas : Measurable φ := measurable_measureReal_superlevel volume hK_fin f
  have hψ_meas : Measurable ψ := hφ_meas.div_const _
  have hψ_le_one : ∀ t : ℝ, ψ t ≤ 1 := fun t ↦
    (div_le_one hK_pos).mpr (measureReal_mono (fun _ h ↦ h.1) hK_fin)
  have hψ_nn : ∀ t : ℝ, 0 ≤ ψ t := fun _ ↦ div_nonneg measureReal_nonneg hK_pos.le
  obtain ⟨B, _, hB_le⟩ :=
    exists_upper_bound_of_concaveOn_nonneg_aux hK_conv hK_cpt hK_pos hf_nn hf_conc
  let S : Set ℝ := {t : ℝ | ∃ x ∈ K, t ≤ f x}
  have hS_bdd : BddAbove S := ⟨B, fun _ ⟨x, hx, hxt⟩ ↦ hxt.trans (hB_le x hx)⟩
  obtain ⟨x₀, hx₀K, hx₀_pos⟩ := hf_ex
  have hS_ne : S.Nonempty := ⟨f x₀, x₀, hx₀K, le_rfl⟩
  set M₀ : ℝ := sSup S
  have hM₀_pos : 0 < M₀ := hx₀_pos.trans_le (le_csSup hS_bdd ⟨x₀, hx₀K, le_rfl⟩)
  have hM₀_sup : ∀ M : ℝ, M < M₀ → ∃ x ∈ K, M ≤ f x := fun M hM ↦ by
    obtain ⟨t, ⟨x, hx, hxt⟩, hMt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hM
    exact ⟨x, hx, hMt.le.trans hxt⟩
  have hψ_zero_above : ∀ t : ℝ, M₀ < t → ψ t = 0 := fun t ht ↦ by
    have hempty : {x ∈ K | t ≤ f x} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
      not_le_of_gt ht (hx.2.trans (le_csSup hS_bdd ⟨x, hx.1, le_rfl⟩))
    simp [ψ, φ, hempty]
  have hint_tail : IntegrableOn
      (fun t : ℝ ↦ (-p) * t ^ (p - 1) * (1 - ψ t)) (Ioi M₀) := by
    have ht0 : IntegrableOn (fun t : ℝ ↦ (-p) * t ^ (p - 1)) (Ioi M₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hM₀_pos).const_mul (-p)
    refine ht0.congr_fun (fun t (ht : M₀ < t) ↦ ?_) measurableSet_Ioi
    rw [hψ_zero_above t ht, sub_zero, mul_one]
  have hint_head : IntegrableOn
      (fun t : ℝ ↦ (-p) * t ^ (p - 1) * (1 - ψ t)) (Ioc 0 M₀) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc 0 M₀) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hM₀_pos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hp1)
    have hm : AEStronglyMeasurable
        (fun t : ℝ ↦ (-p) * t ^ (p - 1) * (1 - ψ t)) (volume.restrict (Ioc 0 M₀)) :=
      ((measurable_const.mul (measurable_id.pow_const _)).mul
        (measurable_const.sub hψ_meas)).aestronglyMeasurable
    refine (hpow.const_mul ((-p) * ((n : ℝ) / M₀))).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    have htM : t ≤ M₀ := ht.2
    have hbd_nn : 0 ≤ 1 - ψ t := sub_nonneg.mpr (hψ_le_one t)
    have hbd_le : 1 - ψ t ≤ (n : ℝ) / M₀ * t := by
      rcases htM.eq_or_lt with rfl | ht_lt
      · calc 1 - ψ M₀ ≤ 1 := sub_le_self _ (hψ_nn _)
          _ ≤ (n : ℝ) := by exact_mod_cast hn_pos
          _ = (n : ℝ) / M₀ * M₀ := by field_simp [hM₀_pos.ne']
      · have hlow := one_sub_rpow_le_normalized_superlevel hK_conv hK_cpt hK_pos hf_nn hf_conc
          hM₀_pos hM₀_sup ht_pos ht_lt
        have hpoly := one_sub_one_sub_pow_le_mul (div_nonneg ht_pos.le hM₀_pos.le)
          ((div_le_one hM₀_pos).mpr ht_lt.le) n
        calc 1 - ψ t ≤ 1 - (1 - t / M₀) ^ n := sub_le_sub_left hlow 1
          _ ≤ (n : ℝ) * (t / M₀) := hpoly
          _ = (n : ℝ) / M₀ * t := by ring
    have hp_pos : 0 < -p := neg_pos.mpr hp0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp_pos.le
        (Real.rpow_nonneg ht_pos.le _)) hbd_nn),
      show (-p) * ((n : ℝ) / M₀) * t ^ p = (-p) * t ^ (p - 1) * ((n : ℝ) / M₀ * t) by
        rw [show t ^ p = t ^ (p - 1) * t by
          conv_lhs => rw [show p = (p - 1) + 1 by ring]
          rw [Real.rpow_add ht_pos, Real.rpow_one]]
        ring]
    exact mul_le_mul_of_nonneg_left hbd_le (mul_nonneg hp_pos.le (Real.rpow_nonneg ht_pos.le _))
  have hint_Ioi : IntegrableOn
      (fun t : ℝ ↦ (-p) * t ^ (p - 1) * (1 - ψ t)) (Ioi 0) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 M₀ ∪ Ioi M₀ := (Ioc_union_Ioi_eq_Ioi hM₀_pos.le).symm
    rw [hunion]
    exact hint_head.union hint_tail
  have hae_pos : ∀ᵐ x ∂μK, 0 < f x :=
    ae_pos_restrict_of_concaveOn_nonneg hK_conv hK_cpt hf_nn hf_conc ⟨x₀, hx₀K, hx₀_pos⟩
  let f₀ : E → ℝ := hf_meas.mk f
  have hf₀_meas : Measurable f₀ := hf_meas.measurable_mk
  have hff₀ : f =ᵐ[μK] f₀ := hf_meas.ae_eq_mk
  have hf₀_pos : ∀ᵐ x ∂μK, 0 < f₀ x := by
    filter_upwards [hae_pos, hff₀] with x hx heq; rwa [← heq]
  have hl_ton : ∫⁻ x, ENNReal.ofReal (f₀ x ^ p) ∂μK =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((-p) * t ^ (p - 1)) * μK {x | f₀ x < t} := by
    have hinner : ∀ᵐ x ∂μK, ENNReal.ofReal (f₀ x ^ p) =
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((-p) * t ^ (p - 1)) *
            ({(x', t') : E × ℝ | f₀ x' < t'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t)) := by
      filter_upwards [hf₀_pos] with x hfx
      have hsub : (fun t : ℝ ↦ ENNReal.ofReal ((-p) * t ^ (p - 1)) *
          ({(x', t') : E × ℝ | f₀ x' < t'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t))) =
          (Ioi (f₀ x)).indicator (fun t : ℝ ↦ ENNReal.ofReal ((-p) * t ^ (p - 1))) := by
        ext t
        by_cases ht : f₀ x < t
        · have hmem : (x, t) ∈ {(x', t') : E × ℝ | f₀ x' < t'} := ht
          rw [indicator_of_mem hmem, mul_one, indicator_of_mem (mem_Ioi.mpr ht)]
        · have hnmem : (x, t) ∉ {(x', t') : E × ℝ | f₀ x' < t'} := ht
          rw [indicator_of_notMem hnmem, mul_zero,
            indicator_of_notMem (show t ∉ Ioi (f₀ x) from ht)]
      have hIoi_sub : Ioi (f₀ x) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hfx.le
      rw [hsub, setLIntegral_indicator measurableSet_Ioi,
        inter_comm, inter_eq_self_of_subset_right hIoi_sub]
      have hint_pow : IntegrableOn (fun t : ℝ ↦ (-p) * t ^ (p - 1)) (Ioi (f₀ x)) :=
        (integrableOn_Ioi_rpow_of_lt (a := p - 1) (by linarith) hfx).const_mul (-p)
      have hval : ∫ t in Ioi (f₀ x), (-p) * t ^ (p - 1) = f₀ x ^ p := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := p - 1) (by linarith) hfx]
        have hp_ne : p ≠ 0 := hp0.ne
        rw [show p - 1 + 1 = p by ring]
        field_simp [hp_ne]
      have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (f₀ x))), 0 ≤ (-p) * t ^ (p - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (neg_pos.mpr hp0).le (Real.rpow_nonneg (hfx.trans ht).le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pow hnn, hval]
    rw [lintegral_congr_ae hinner]
    have hprod_meas : Measurable (fun p' : E × ℝ ↦
        ENNReal.ofReal ((-p) * p'.2 ^ (p - 1)) *
          ({q' : E × ℝ | f₀ q'.1 < q'.2}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p')) := by
      refine (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (measurable_snd.pow_const _))).mul ?_
      have hs : MeasurableSet {q' : E × ℝ | f₀ q'.1 < q'.2} :=
        measurableSet_lt (hf₀_meas.comp measurable_fst) measurable_snd
      exact measurable_const.indicator hs
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hs : MeasurableSet {x : E | f₀ x < t} := hf₀_meas measurableSet_Iio
    have heq : (fun x : E ↦
        ({q' : E × ℝ | f₀ q'.1 < q'.2}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t))) =
        {x : E | f₀ x < t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : f₀ x < t
      · rw [indicator_of_mem (show (x, t) ∈ {q' : E × ℝ | f₀ q'.1 < q'.2} from hx),
          indicator_of_mem (show x ∈ {x : E | f₀ x < t} from hx)]
      · rw [indicator_of_notMem (show (x, t) ∉ {q' : E × ℝ | f₀ q'.1 < q'.2} from hx),
          indicator_of_notMem (show x ∉ {x : E | f₀ x < t} from hx)]
    calc ∫⁻ x : E, ENNReal.ofReal ((-p) * t ^ (p - 1)) *
            ({q' : E × ℝ | f₀ q'.1 < q'.2}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t)) ∂μK
        = ∫⁻ x : E, ENNReal.ofReal ((-p) * t ^ (p - 1)) *
            ({x : E | f₀ x < t}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂μK := by
            simp_rw [congrFun heq]
      _ = ENNReal.ofReal ((-p) * t ^ (p - 1)) * μK {x | f₀ x < t} := by
            rw [lintegral_const_mul _ (measurable_const.indicator hs), lintegral_indicator_const hs,
              one_mul]
  have hR_ton : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((-p) * t ^ (p - 1)) * μK {x | f₀ x < t} =
      ENNReal.ofReal (volume.real K) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((-p) * t ^ (p - 1) * (1 - ψ t)) := by
    have hmeas_int : Measurable fun t : ℝ ↦ ENNReal.ofReal ((-p) * t ^ (p - 1) * (1 - ψ t)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.mul (measurable_id.pow_const _)).mul (measurable_const.sub hψ_meas))
    rw [← lintegral_const_mul (ENNReal.ofReal (volume.real K)) hmeas_int]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hμK_eq : μK {x | f₀ x < t} = ENNReal.ofReal (volume.real K * (1 - ψ t)) := by
      have hge_eq : μK {x | t ≤ f₀ x} = μK {x | t ≤ f x} := by
        refine measure_congr ?_
        filter_upwards [hff₀] with x heq
        simp [heq]
      have hcompl : μK {x | f₀ x < t} + μK {x | t ≤ f₀ x} = μK univ := by
        have hm2 : MeasurableSet {x : E | t ≤ f₀ x} := hf₀_meas measurableSet_Ici
        have hdisj : Disjoint {x : E | f₀ x < t} {x : E | t ≤ f₀ x} :=
          disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (show f₀ _ < t from h1) h2
        have hun : {x : E | f₀ x < t} ∪ {x : E | t ≤ f₀ x} = univ := by
          ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge (f₀ x) t⟩
        rw [← measure_union hdisj hm2, hun]
      have hK_vol : μK univ = ENNReal.ofReal (volume.real K) := by
        simp [μK, measureReal_def, ENNReal.ofReal_toReal hK_fin]
      have hsup_vol : μK {x | t ≤ f x} = ENNReal.ofReal (φ t) := by
        have hm : μK {x | t ≤ f x} = volume {x ∈ K | t ≤ f x} := by
          rw [Measure.restrict_apply₀' hK_meas.nullMeasurableSet]
          simp only [show {x | t ≤ f x} ∩ K = {x ∈ K | t ≤ f x} by ext; simp [and_comm]]
        have hfin_t : volume {x ∈ K | t ≤ f x} ≠ ∞ :=
          ne_top_of_le_ne_top hK_fin (measure_mono fun _ h ↦ h.1)
        rw [hm, ← ENNReal.ofReal_toReal hfin_t, ← measureReal_def]
      rw [hge_eq, hsup_vol, hK_vol] at hcompl
      have hsub := ENNReal.eq_sub_of_add_eq (ENNReal.ofReal_ne_top) hcompl
      have hφ_nn : 0 ≤ φ t := measureReal_nonneg
      rw [hsub, ← ENNReal.ofReal_sub _ hφ_nn]
      congr 1
      dsimp [ψ]
      field_simp [hK_pos.ne']
    have h1 : 0 ≤ (-p) * t ^ (p - 1) := mul_nonneg (neg_pos.mpr hp0).le (Real.rpow_nonneg ht.le _)
    have h2 : 0 ≤ 1 - ψ t := sub_nonneg.mpr (hψ_le_one t)
    rw [hμK_eq, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hK_pos.le]
    congr 1; ring
  have hl_fin : ∫⁻ x in K, ENNReal.ofReal (f x ^ p) < ⊤ := by
    have hcon : ∫⁻ x in K, ENNReal.ofReal (f x ^ p) = ∫⁻ x, ENNReal.ofReal (f₀ x ^ p) ∂μK := by
      refine lintegral_congr_ae ?_
      filter_upwards [hff₀] with x heq; rw [heq]
    have hR_lt : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((-p) * t ^ (p - 1) * (1 - ψ t)) < ⊤ := by
      have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          0 ≤ (-p) * t ^ (p - 1) * (1 - ψ t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (mul_nonneg (neg_pos.mpr hp0).le (Real.rpow_nonneg ht.le _))
          (sub_nonneg.mpr (hψ_le_one t))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi hnn]
      exact ENNReal.ofReal_lt_top
    rw [hcon, hl_ton, hR_ton]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR_lt
  have hint_K : IntegrableOn (fun x ↦ f x ^ p) K := by
    refine ⟨(hf_meas.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem hK_meas fun x hx ↦
      Real.rpow_nonneg (hf_nn x hx) _)]
    exact hl_fin
  refine ⟨hint_K, ?_⟩
  have hL_ofReal : ENNReal.ofReal (∫ x in K, f x ^ p) =
      ENNReal.ofReal (volume.real K *
        ∫ t in Ioi (0 : ℝ), (-p) * t ^ (p - 1) * (1 - ψ t)) := by
    have hnn_K : ∀ᵐ x ∂μK, 0 ≤ f x ^ p := ae_restrict_of_forall_mem hK_meas fun x hx ↦
      Real.rpow_nonneg (hf_nn x hx) _
    have hnn_I : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ (-p) * t ^ (p - 1) * (1 - ψ t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (mul_nonneg (neg_pos.mpr hp0).le (Real.rpow_nonneg ht.le _))
        (sub_nonneg.mpr (hψ_le_one t))
    have hcon : ∫⁻ x in K, ENNReal.ofReal (f x ^ p) = ∫⁻ x, ENNReal.ofReal (f₀ x ^ p) ∂μK := by
      refine lintegral_congr_ae ?_
      filter_upwards [hff₀] with x heq; rw [heq]
    rw [ofReal_integral_eq_lintegral_ofReal hint_K hnn_K, hcon, hl_ton, hR_ton,
      ← ofReal_integral_eq_lintegral_ofReal hint_Ioi hnn_I,
      ← ENNReal.ofReal_mul hK_pos.le]
  have hI_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), (-p) * t ^ (p - 1) * (1 - ψ t) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (mul_nonneg (neg_pos.mpr hp0).le (Real.rpow_nonneg ht.le _))
        (sub_nonneg.mpr (hψ_le_one t))
  have hK_nn : 0 ≤ ∫ x in K, f x ^ p :=
    setIntegral_nonneg hK_meas fun x hx ↦ Real.rpow_nonneg (hf_nn x hx) _
  have heq_mul := (ENNReal.ofReal_eq_ofReal_iff hK_nn (mul_nonneg hK_pos.le hI_nn)).mp hL_ofReal
  rw [heq_mul, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

/-- **Negative-exponent cone normalization**:
for $n \ge 1$, $m > 0$, and $-1 < p < 0$,
\[
  \binom{n + p}{n} \int_{(0, \infty)} (-p)\,t^{p - 1}\,
    \Bigl(1 - \mathbf{1}_{[0, m]}(t)(1 - t / m)^n\Bigr)\,\mathrm{d}t = m^p.
\] -/
theorem realBinom_mul_integral_neg_cone {n : ℕ} (hn : 1 ≤ n) {p m : ℝ}
    (hp1 : -1 < p) (hp0 : p < 0) (hm : 0 < m) :
    IntegrableOn (fun t : ℝ ↦ (-p) * t ^ (p - 1) *
        (1 - (Icc (0 : ℝ) m).indicator (fun t ↦ (1 - t / m) ^ n) t)) (Ioi 0) ∧
      realBinom n p *
        ∫ t in Ioi (0 : ℝ), (-p) * t ^ (p - 1) *
          (1 - (Icc (0 : ℝ) m).indicator (fun t ↦ (1 - t / m) ^ n) t) = m ^ p := by
  have hint_tail : IntegrableOn (fun s : ℝ ↦ (-p) * s ^ (p - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (-p)
  have hint_unit_head : IntegrableOn
      (fun s : ℝ ↦ (-p) * s ^ (p - 1) * (1 - (1 - s) ^ n)) (Ioc 0 1) := by
    have hpow : IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hp1)
    have hm_a : AEStronglyMeasurable
        (fun s : ℝ ↦ (-p) * s ^ (p - 1) * (1 - (1 - s) ^ n)) (volume.restrict (Ioc 0 1)) :=
      ((measurable_const.mul (measurable_id.pow_const _)).mul (measurable_const.sub
        ((measurable_const.sub measurable_id).pow_const _))).aestronglyMeasurable
    refine (hpow.const_mul ((-p) * (n : ℝ))).mono' hm_a ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hbd : 0 ≤ 1 - (1 - s) ^ n :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hs1) (sub_le_self _ hs_pos.le))
    have hp_pos : 0 < -p := neg_pos.mpr hp0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp_pos.le
        (Real.rpow_nonneg hs_pos.le _)) hbd),
      show (-p) * (n : ℝ) * s ^ p = (-p) * s ^ (p - 1) * ((n : ℝ) * s) by
        rw [show s ^ p = s ^ (p - 1) * s by
          conv_lhs => rw [show p = (p - 1) + 1 by ring]
          rw [Real.rpow_add hs_pos, Real.rpow_one]]
        ring]
    exact mul_le_mul_of_nonneg_left (one_sub_one_sub_pow_le_mul hs_pos.le hs1 n)
      (mul_nonneg hp_pos.le (Real.rpow_nonneg hs_pos.le _))
  have hint_unit_tail : IntegrableOn (fun s : ℝ ↦ (-p) * s ^ (p - 1) *
      (1 - (Icc (0 : ℝ) 1).indicator (fun s ↦ (1 - s) ^ n) s)) (Ioi 1) := by
    refine hint_tail.congr_fun (fun s (hs : 1 < s) ↦ ?_) measurableSet_Ioi
    rw [indicator_of_notMem (show s ∉ Icc (0 : ℝ) 1 from fun h ↦ not_le_of_gt hs h.2),
      sub_zero, mul_one]
  have hint_unit_head' : IntegrableOn (fun s : ℝ ↦ (-p) * s ^ (p - 1) *
      (1 - (Icc (0 : ℝ) 1).indicator (fun s ↦ (1 - s) ^ n) s)) (Ioc 0 1) := by
    refine hint_unit_head.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    rw [indicator_of_mem (Ioc_subset_Icc_self hs)]
  have hint_unit : IntegrableOn (fun s : ℝ ↦ (-p) * s ^ (p - 1) *
      (1 - (Icc (0 : ℝ) 1).indicator (fun s ↦ (1 - s) ^ n) s)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_unit_head'.union hint_unit_tail
  have hunit_split : ∫ s in Ioi (0 : ℝ), (-p) * s ^ (p - 1) *
        (1 - (Icc (0 : ℝ) 1).indicator (fun s ↦ (1 - s) ^ n) s) =
      (∫ s in Ioc (0 : ℝ) 1, (-p) * s ^ (p - 1) * (1 - (1 - s) ^ n)) +
        ∫ s in Ioi (1 : ℝ), (-p) * s ^ (p - 1) := by
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union hdisj measurableSet_Ioi
      hint_unit_head' hint_unit_tail]
    congr 1
    · exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [indicator_of_mem (Ioc_subset_Icc_self hs)]
    · exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 1 < s) ↦ by
        rw [indicator_of_notMem (show s ∉ Icc (0 : ℝ) 1 from fun h ↦ not_le_of_gt hs h.2),
          sub_zero, mul_one]
  have htail_val : ∫ s in Ioi (1 : ℝ), (-p) * s ^ (p - 1) = 1 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    have hp_ne : p ≠ 0 := hp0.ne
    rw [show p - 1 + 1 = p by ring]
    field_simp [hp_ne]
  have hint_dual : IntegrableOn (fun s : ℝ ↦ (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p) (Ioc 0 1) := by
    have hpow : IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hp1)
    have hm_d : AEStronglyMeasurable (fun s : ℝ ↦ (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p)
        (volume.restrict (Ioc 0 1)) :=
      ((measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    refine (hpow.const_mul (n : ℝ)).mono' hm_d ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hs_nn : 0 ≤ s := hs.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg h1s_nn _)) (Real.rpow_nonneg hs_nn _)), mul_comm ((n : ℝ)) (s ^ p)]
    calc (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p
        ≤ (n : ℝ) * 1 * s ^ p := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_one₀ h1s_nn (sub_le_self _ hs_nn))
              (Nat.cast_nonneg n)) (Real.rpow_nonneg hs_nn _)
      _ = s ^ p * (n : ℝ) := by ring
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ s in ε..1, (-p) * s ^ (p - 1) * (1 - (1 - s) ^ n) =
        (-1 + ε ^ p * (1 - (1 - ε) ^ n)) +
          ∫ s in ε..1, (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p := fun ε hε0 hε1 ↦ by
    let F : ℝ → ℝ := fun s ↦ -s ^ p * (1 - (1 - s) ^ n)
    have hF_deriv : ∀ s ∈ uIcc ε 1, HasDerivAt F
        ((-p) * s ^ (p - 1) * (1 - (1 - s) ^ n) -
          (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p) s := fun s hs ↦ by
      rw [uIcc_of_le hε1.le] at hs
      have hs_pos : 0 < s := hε0.trans_le hs.1
      have hd1 : HasDerivAt (fun s : ℝ ↦ -(s ^ p)) (-p * s ^ (p - 1)) s := by
        have h0 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * s ^ (p - 1)) s :=
          Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
        have h1 : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) * x ^ p) ((-1 : ℝ) * (p * s ^ (p - 1))) s :=
          h0.const_mul (-1 : ℝ)
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_deriv ?_
        ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - (1 - s) ^ n) ((n : ℝ) * (1 - s) ^ (n - 1)) s := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
        have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ n)
            ((n : ℝ) * (1 - s) ^ (n - 1) * (-1)) s :=
          (hasDerivAt_pow n (1 - s)).comp s hsub
        have h2 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - (1 - s) ^ n)
            (-((n : ℝ) * (1 - s) ^ (n - 1) * (-1))) s := hpow.const_sub (1 : ℝ)
        refine h2.congr_deriv ?_
        ring
      have hmul := hd1.mul hd2
      exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (-p) * s ^ (p - 1) * (1 - (1 - s) ^ n))
        volume ε 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_unit_head).mono_set
        (uIcc_subset_uIcc (mem_uIcc_of_le hε0.le (by linarith)) right_mem_uIcc)
    have h2 : IntervalIntegrable (fun s : ℝ ↦ (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p)
        volume ε 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_dual).mono_set
        (uIcc_subset_uIcc (mem_uIcc_of_le hε0.le (by linarith)) right_mem_uIcc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (h1.sub h2)
    rw [intervalIntegral.integral_sub h1 h2, sub_eq_iff_eq_add] at hftc
    dsimp [F] at hftc
    rw [Real.one_rpow, sub_self, zero_pow (by omega), sub_zero, mul_one] at hftc
    linarith
  have htend_Ioc : ∀ (g : ℝ → ℝ), IntegrableOn g (Ioc 0 1) →
      Tendsto (fun k : ℕ ↦ ∫ s in (1 / ((k : ℝ) + 2))..1, g s) atTop
        (𝓝 (∫ s in Ioc (0 : ℝ) 1, g s)) := fun g hg ↦ by
    have hseq0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrew : ∀ k : ℕ, ∫ s in (1 / ((k : ℝ) + 2))..1, g s =
        ∫ s in Ioc (0 : ℝ) 1, (Ioc (1 / ((k : ℝ) + 2)) 1).indicator g s := fun k ↦ by
      have hle : 1 / ((k : ℝ) + 2) ≤ 1 :=
        (div_le_one (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).mpr
          (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      rw [intervalIntegral.integral_of_le hle, setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right (Ioc_subset_Ioc_left (by positivity))]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖g s‖)
      (fun k ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
      hg.norm (fun k ↦ ae_of_all _ fun s ↦ ?_) ?_
    · exact norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hev : ∀ᶠ (k : ℕ) in atTop, 1 / ((k : ℝ) + 2) < s := (tendsto_order.mp hseq0).2 s hs.1
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      dsimp only
      rw [indicator_of_mem (show s ∈ Ioc (1 / ((k : ℝ) + 2)) 1 from ⟨hN k hk, hs.2⟩)]
  have hlim_head := htend_Ioc _ hint_unit_head
  have hlim_dual := htend_Ioc _ hint_dual
  have hlim_bd : Tendsto (fun k : ℕ ↦
      (1 / ((k : ℝ) + 2)) ^ p * (1 - (1 - 1 / ((k : ℝ) + 2)) ^ n)) atTop (𝓝 0) := by
    have hseq_pos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 2) := fun _ ↦ by positivity
    have hseq_le : ∀ k : ℕ, 1 / ((k : ℝ) + 2) ≤ 1 := fun k ↦
      (div_le_one (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).mpr
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have hupper : Tendsto (fun k : ℕ ↦ (n : ℝ) * (1 / ((k : ℝ) + 2)) ^ (p + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hp1_pos : (0 : ℝ) < p + 1 := by linarith
      have hrp : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) ^ (p + 1)) atTop (𝓝 (0 ^ (p + 1))) :=
        h0.rpow_const (Or.inr hp1_pos.le)
      rw [Real.zero_rpow hp1_pos.ne'] at hrp
      simpa using hrp.const_mul (n : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro k
      exact mul_nonneg (Real.rpow_nonneg (hseq_pos k).le _)
        (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hseq_le k))
          (sub_le_self _ (hseq_pos k).le)))
    · intro k
      have hpoly := one_sub_one_sub_pow_le_mul (hseq_pos k).le (hseq_le k) n
      calc (1 / ((k : ℝ) + 2)) ^ p * (1 - (1 - 1 / ((k : ℝ) + 2)) ^ n)
          ≤ (1 / ((k : ℝ) + 2)) ^ p * ((n : ℝ) * (1 / ((k : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg (hseq_pos k).le _)
        _ = (n : ℝ) * (1 / ((k : ℝ) + 2)) ^ (p + 1) := by
            rw [Real.rpow_add (hseq_pos k), Real.rpow_one]; ring
  have hhead_val : ∫ s in Ioc (0 : ℝ) 1, (-p) * s ^ (p - 1) * (1 - (1 - s) ^ n) =
      -1 + ∫ s in Ioc (0 : ℝ) 1, (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p := by
    have hRHS_lim : Tendsto (fun k : ℕ ↦ (-1 +
        (1 / ((k : ℝ) + 2)) ^ p * (1 - (1 - 1 / ((k : ℝ) + 2)) ^ n)) +
          ∫ s in (1 / ((k : ℝ) + 2))..1, (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p) atTop
        (𝓝 ((-1 + 0) + ∫ s in Ioc (0 : ℝ) 1, (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p)) :=
      ((tendsto_const_nhds.add hlim_bd).add hlim_dual)
    have hcongr : (fun k : ℕ ↦
        ∫ s in (1 / ((k : ℝ) + 2))..1, (-p) * s ^ (p - 1) * (1 - (1 - s) ^ n)) =
        fun k : ℕ ↦ (-1 + (1 / ((k : ℝ) + 2)) ^ p * (1 - (1 - 1 / ((k : ℝ) + 2)) ^ n)) +
          ∫ s in (1 / ((k : ℝ) + 2))..1, (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p := funext fun k ↦
      h_eps (1 / ((k : ℝ) + 2)) (by positivity)
        ((div_lt_one (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).mpr
          (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
    rw [hcongr] at hlim_head
    simpa only [add_zero] using tendsto_nhds_unique hlim_head hRHS_lim
  have hunit_eval : realBinom n p *
      ∫ s in Ioi (0 : ℝ), (-p) * s ^ (p - 1) *
        (1 - (Icc (0 : ℝ) 1).indicator (fun s ↦ (1 - s) ^ n) s) = 1 := by
    rw [hunit_split, hhead_val, htail_val,
      show (-1 + ∫ s in Ioc (0 : ℝ) 1, (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p) + 1 =
        ∫ s in (0 : ℝ)..1, (n : ℝ) * (1 - s) ^ (n - 1) * s ^ p by
        rw [intervalIntegral.integral_of_le zero_le_one]; ring]
    exact realBinom_mul_integral_dual_cone hn hp1
  let f_m : ℝ → ℝ := fun t ↦ (-p) * t ^ (p - 1) *
      (1 - (Icc (0 : ℝ) m).indicator (fun t ↦ (1 - t / m) ^ n) t)
  let f_1 : ℝ → ℝ := fun s ↦ (-p) * s ^ (p - 1) *
      (1 - (Icc (0 : ℝ) 1).indicator (fun s ↦ (1 - s) ^ n) s)
  have hcomp_ae : (fun s : ℝ ↦ f_m (m * s)) =ᵐ[volume.restrict (Ioi 0)]
      fun s ↦ m ^ (p - 1) * f_1 s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    dsimp [f_m, f_1]
    rw [Real.mul_rpow hm.le hs.le]
    by_cases hs1 : s ≤ 1
    · have hm_mem : m * s ∈ Icc (0 : ℝ) m :=
        ⟨mul_nonneg hm.le hs.le, mul_le_of_le_one_right hm.le hs1⟩
      have h1_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, hs1⟩
      rw [indicator_of_mem hm_mem, indicator_of_mem h1_mem, mul_div_cancel_left₀ _ hm.ne']
      ring
    · have hm_nmem : m * s ∉ Icc (0 : ℝ) m := fun h ↦ hs1 (by nlinarith [h.2])
      have h1_nmem : s ∉ Icc (0 : ℝ) 1 := fun h ↦ hs1 h.2
      rw [indicator_of_notMem hm_nmem, indicator_of_notMem h1_nmem]
      ring
  have hint_m : IntegrableOn f_m (Ioi 0) := by
    have hcomp_int : IntegrableOn (fun s : ℝ ↦ f_m (m * s)) (Ioi 0) :=
      IntegrableOn.congr_fun (hint_unit.const_mul (m ^ (p - 1)))
        (fun s hs ↦ by
          have hs0 : 0 < s := mem_Ioi.mp hs
          dsimp [f_m, f_1]
          rw [Real.mul_rpow hm.le hs0.le]
          by_cases hs1 : s ≤ 1
          · rw [indicator_of_mem (show m * s ∈ Icc (0 : ℝ) m from
              ⟨mul_nonneg hm.le hs0.le, mul_le_of_le_one_right hm.le hs1⟩),
              indicator_of_mem (show s ∈ Icc (0 : ℝ) 1 from ⟨hs0.le, hs1⟩),
              mul_div_cancel_left₀ _ hm.ne']
            ring
          · rw [indicator_of_notMem
                (show m * s ∉ Icc (0 : ℝ) m from fun h ↦ hs1 (by nlinarith [h.2])),
              indicator_of_notMem (show s ∉ Icc (0 : ℝ) 1 from fun h ↦ hs1 h.2)]
            ring)
        measurableSet_Ioi
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hind_eq : (fun s : ℝ ↦ (Ioi (0 : ℝ)).indicator f_m (m * s)) =
        (Ioi (0 : ℝ)).indicator (fun s ↦ f_m (m * s)) := by
      ext s
      by_cases hs : 0 < s
      · rw [indicator_of_mem (show m * s ∈ Ioi (0 : ℝ) from mul_pos hm hs),
          indicator_of_mem hs]
      · rw [indicator_of_notMem (show m * s ∉ Ioi (0 : ℝ) from fun h ↦
          hs (pos_of_mul_pos_right h hm.le)), indicator_of_notMem hs]
    rw [← integrable_comp_mul_left_iff ((Ioi (0 : ℝ)).indicator f_m) hm.ne', hind_eq,
      integrable_indicator_iff measurableSet_Ioi]
    exact hcomp_int
  refine ⟨hint_m, ?_⟩
  have hcomp_int_eq := MeasureTheory.integral_comp_mul_left_Ioi' f_m 0 hm
  simp only [mul_zero, smul_eq_mul] at hcomp_int_eq
  have h_eq_int : ∫ t in Ioi (0 : ℝ), f_m t = m ^ p * ∫ s in Ioi (0 : ℝ), f_1 s := by
    calc ∫ t in Ioi (0 : ℝ), f_m t
        = m * ∫ s in Ioi (0 : ℝ), f_m (m * s) := hcomp_int_eq.symm
      _ = m * ∫ s in Ioi (0 : ℝ), m ^ (p - 1) * f_1 s := by
          congr 1; exact integral_congr_ae hcomp_ae
      _ = m * (m ^ (p - 1) * ∫ s in Ioi (0 : ℝ), f_1 s) := by rw [integral_const_mul]
      _ = m ^ p * ∫ s in Ioi (0 : ℝ), f_1 s := by
          rw [← mul_assoc]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one m]
          rw [← Real.rpow_add hm, add_sub_cancel]
  rw [show (∫ t in Ioi (0 : ℝ), (-p) * t ^ (p - 1) *
      (1 - (Icc (0 : ℝ) m).indicator (fun t ↦ (1 - t / m) ^ n) t)) =
      ∫ t in Ioi (0 : ℝ), f_m t from rfl, h_eq_int, mul_left_comm, hunit_eval, mul_one]

/-- **Full-range Continuous Berwald's inequality** ($-1 < p \le q$, $p \ne 0$, $q \ne 0$):
for a compact convex body $K \subseteq E$ with $0 < \mathrm{vol}_{\mathbb{R}}(K)$ in a nontrivial
finite-dimensional real inner product space $E$ of dimension $n = \dim_{\mathbb{R}} E \ge 1$,
and $f \colon E \to \mathbb{R}$ measurable on $K$, nonnegative and concave on $K$,
\[
  \left(\binom{n + q}{n}\,\frac{1}{|K|}\int_K f(x)^q\,\mathrm{d}x\right)^{1/q}
  \le \left(\binom{n + p}{n}\,\frac{1}{|K|}\int_K f(x)^p\,\mathrm{d}x\right)^{1/p}.
\]
When $f = 0$ identically on $K$ and $p < 0$, the inequality holds trivially under the convention
$0^p = 0$. -/
theorem berwald_integral_rpow_le_of_neg_one_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < volume.real K)
    {f : E → ℝ} (hf_meas : AEMeasurable f (volume.restrict K))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {p q : ℝ} (hp1 : -1 < p) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p ≤ q) :
    (realBinom (Module.finrank ℝ E) q * (volume.real K)⁻¹ * ∫ x in K, f x ^ q) ^ q⁻¹ ≤
      (realBinom (Module.finrank ℝ E) p * (volume.real K)⁻¹ * ∫ x in K, f x ^ p) ^ p⁻¹ := by
  by_cases hf_ex : ∃ x₀ ∈ K, 0 < f x₀
  · rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
    · have hK_fin : volume K ≠ ∞ := hK_cpt.measure_lt_top.ne
      have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
      set n : ℕ := Module.finrank ℝ E
      have hn : 1 ≤ n := Module.finrank_pos
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hα_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
      have hbn_p : 0 < realBinom n p := realBinom_pos n hp1
      have hbn_q : 0 < realBinom n q := realBinom_pos n (by linarith)
      let φ : ℝ → ℝ := fun t ↦ volume.real {x ∈ K | t ≤ f x}
      let ψ : ℝ → ℝ := fun t ↦ φ t / volume.real K
      have hφ_meas : Measurable φ := measurable_measureReal_superlevel volume hK_fin f
      have hψ_meas : Measurable ψ := hφ_meas.div_const _
      have hψ_nn : ∀ t : ℝ, 0 ≤ ψ t := fun _ ↦ div_nonneg measureReal_nonneg hK_pos.le
      have hψ_le_one : ∀ t : ℝ, ψ t ≤ 1 := fun _ ↦
        (div_le_one hK_pos).mpr (measureReal_mono (fun _ h ↦ h.1) hK_fin)
      have hψ0 : ψ 0 = 1 := by
        have heq : {x ∈ K | (0 : ℝ) ≤ f x} = K := by
          ext x; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hf_nn x hx⟩⟩
        dsimp [ψ, φ]; rw [heq, div_self hK_pos.ne']
      obtain ⟨B, _, hB_le⟩ :=
        exists_upper_bound_of_concaveOn_nonneg_aux hK_conv hK_cpt hK_pos hf_nn hf_conc
      let S : Set ℝ := {t : ℝ | ∃ x ∈ K, t ≤ f x}
      have hS_bdd : BddAbove S := ⟨B, fun _ ⟨x, hx, hxt⟩ ↦ hxt.trans (hB_le x hx)⟩
      obtain ⟨x₀, hx₀K, hx₀_pos⟩ := hf_ex
      have hS_ne : S.Nonempty := ⟨f x₀, x₀, hx₀K, le_rfl⟩
      set M₀ : ℝ := sSup S
      have hM₀_pos : 0 < M₀ := hx₀_pos.trans_le (le_csSup hS_bdd ⟨x₀, hx₀K, le_rfl⟩)
      have hM₀_sup : ∀ M : ℝ, M < M₀ → ∃ x ∈ K, M ≤ f x := fun M hM ↦ by
        obtain ⟨t, ⟨x, hx, hxt⟩, hMt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hM
        exact ⟨x, hx, hMt.le.trans hxt⟩
      have hψ_zero_above : ∀ t : ℝ, M₀ < t → ψ t = 0 := fun t ht ↦ by
        have hempty : {x ∈ K | t ≤ f x} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
          not_le_of_gt ht (hx.2.trans (le_csSup hS_bdd ⟨x, hx.1, le_rfl⟩))
        simp [ψ, φ, hempty]
      have hψ_pos_Ico : ∀ t ∈ Ico (0 : ℝ) M₀, 0 < ψ t := fun t ht ↦ by
        obtain ⟨y₀, hy₀K, hy₀⟩ := hM₀_sup ((t + M₀) / 2) (by linarith [ht.2])
        exact div_pos (superlevel_volumeReal_pos_of_lt hK_conv hK_cpt hK_pos hf_conc hy₀K
          (by linarith [ht.2])) hK_pos
      have hψ_conc_on : ∀ t₁ ∈ Ico (0 : ℝ) M₀, ∀ t₂ ∈ Ico (0 : ℝ) M₀,
          ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
            a * ψ t₁ ^ (n : ℝ)⁻¹ + b * ψ t₂ ^ (n : ℝ)⁻¹ ≤
              ψ (a * t₁ + b * t₂) ^ (n : ℝ)⁻¹ := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
        set M : ℝ := (max t₁ t₂ + M₀) / 2
        have hmax_lt : max t₁ t₂ < M₀ := max_lt ht₁.2 ht₂.2
        have ht₁M : t₁ < M := by dsimp [M]; linarith [le_max_left t₁ t₂, hmax_lt]
        have ht₂M : t₂ < M := by dsimp [M]; linarith [le_max_right t₁ t₂, hmax_lt]
        have hM_lt : M < M₀ := by dsimp [M]; linarith [hmax_lt]
        obtain ⟨z₀, hz₀K, hz₀⟩ := hM₀_sup M hM_lt
        have hconc := isAlphaConcaveOn_volumeReal_superlevel_of_concaveOn hK_conv hK_cpt hf_conc
          ⟨z₀, hz₀K, hz₀⟩
        have hψ_c : IsAlphaConcaveOn ((n : ℝ)⁻¹) (Icc (0 : ℝ) M) ψ :=
          (hconc.const_mul (inv_nonneg.mpr hK_pos.le)).congr fun s _ ↦ by dsimp [ψ]; ring
        have ht₁_pos : 0 < ψ t₁ := hψ_pos_Ico t₁ ht₁
        have ht₂_pos : 0 < ψ t₂ := hψ_pos_Ico t₂ ht₂
        have hcc := hψ_c.apply_rpow_le ⟨ht₁.1, ht₁M.le⟩ ⟨ht₂.1, ht₂M.le⟩ ht₁_pos ht₂_pos ha hb hab
        simpa only [smul_eq_mul] using hcc
      obtain ⟨hint_Kp, hlc_p⟩ := integrableOn_rpow_and_layercake_of_neg hK_conv hK_cpt hK_pos
        hf_meas hf_nn hf_conc ⟨x₀, hx₀K, hx₀_pos⟩ hp1 hp_neg
      set Ip_neg : ℝ := ∫ t in Ioi (0 : ℝ), (-p) * t ^ (p - 1) * (1 - ψ t)
      have hIp_eq : (volume.real K)⁻¹ * ∫ x in K, f x ^ p = Ip_neg := hlc_p
      have hIp_pos : 0 < Ip_neg := by
        rw [← hIp_eq]
        refine mul_pos (inv_pos.mpr hK_pos) ?_
        refine (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem hK_meas fun x hx ↦ Real.rpow_nonneg (hf_nn x hx) _)
          hint_Kp).mpr ?_
        have hK_pos_meas : 0 < volume K := by
          rw [measureReal_def] at hK_pos
          exact (ENNReal.toReal_pos_iff.mp hK_pos).1
        have hsub0 : {x : E | f x ^ p = 0} ∩ K ⊆ {x : E | ¬ 0 < f x} ∩ K := fun x hx ↦
          ⟨fun hpos ↦ (Real.rpow_pos_of_pos hpos p).ne' hx.1, hx.2⟩
        have hnull : volume ({x : E | ¬ 0 < f x} ∩ K) = 0 := by
          have hfront : volume (K \ interior K) = 0 :=
            measure_mono_null (fun x hx ↦ show x ∈ frontier K from ⟨subset_closure hx.1, hx.2⟩)
              (hK_conv.addHaar_frontier volume)
          have hsub' : {x : E | ¬ 0 < f x} ∩ K ⊆ K \ interior K := fun x hx ↦
            ⟨hx.2, fun hx_int ↦ hx.1 (pos_on_interior_of_concaveOn_nonneg hf_nn hf_conc
              hx₀K hx₀_pos hx_int)⟩
          exact measure_mono_null hsub' hfront
        have hnull0 : volume ({x : E | f x ^ p = 0} ∩ K) = 0 := measure_mono_null hsub0 hnull
        by_contra h0
        have h0' : volume (Function.support (fun x ↦ f x ^ p) ∩ K) = 0 :=
          le_antisymm (not_lt.mp h0) (bot_le)
        have hcov : K ⊆ (Function.support (fun x ↦ f x ^ p) ∩ K) ∪
            ({x : E | f x ^ p = 0} ∩ K) := fun x hx ↦ by
          by_cases hfx0 : f x ^ p = 0
          · exact Or.inr ⟨hfx0, hx⟩
          · exact Or.inl ⟨hfx0, hx⟩
        exact hK_pos_meas.ne' (measure_mono_null hcov (measure_union_null h0' hnull0))
      set m : ℝ := (realBinom n p * Ip_neg) ^ p⁻¹
      have hm : 0 < m := Real.rpow_pos_of_pos (mul_pos hbn_p hIp_pos) _
      have hmp : m ^ p = realBinom n p * Ip_neg :=
        Real.rpow_inv_rpow (mul_pos hbn_p hIp_pos).le hp0
      let cone : ℝ → ℝ := fun t ↦ (Icc (0 : ℝ) m).indicator (fun t ↦ (1 - t / m) ^ n) t
      have hcone_nn : ∀ t : ℝ, 0 ≤ cone t := fun t ↦ by
        dsimp [cone]
        by_cases ht : t ∈ Icc (0 : ℝ) m
        · rw [indicator_of_mem ht]
          exact pow_nonneg (sub_nonneg.mpr ((div_le_one hm).mpr ht.2)) n
        · rw [indicator_of_notMem ht]
      have hcone_le_one : ∀ t : ℝ, cone t ≤ 1 := fun t ↦ by
        dsimp [cone]
        by_cases ht : t ∈ Icc (0 : ℝ) m
        · rw [indicator_of_mem ht]
          exact pow_le_one₀ (sub_nonneg.mpr ((div_le_one hm).mpr ht.2))
            (sub_le_self _ (div_nonneg ht.1 hm.le))
        · rw [indicator_of_notMem ht]; exact zero_le_one
      have hcone_meas : Measurable cone :=
        ((measurable_const.sub (measurable_id.div_const m)).pow_const n).indicator measurableSet_Icc
      obtain ⟨hint_cone_p, hval_cone_p⟩ := realBinom_mul_integral_neg_cone hn hp1 hp_neg hm
      have hint_diff_gen : ∀ {r : ℝ}, -1 < r →
          IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * (cone t - ψ t)) (Ioi 0) := fun {r} hr1 ↦ by
        let Mmax : ℝ := max M₀ m
        have hMmax_pos : 0 < Mmax := lt_max_of_lt_left hM₀_pos
        have hsupp_zero : ∀ t : ℝ, Mmax < t → cone t - ψ t = 0 := fun t ht ↦ by
          have hψ0_t : ψ t = 0 := hψ_zero_above t ((le_max_left M₀ m).trans_lt ht)
          have hcone0_t : cone t = 0 := by
            dsimp [cone]
            exact indicator_of_notMem (fun (h : t ∈ Icc (0 : ℝ) m) ↦
              not_le_of_gt ((le_max_right M₀ m).trans_lt ht) h.2) _
          rw [hcone0_t, hψ0_t, sub_self]
        have hhead : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * (cone t - ψ t)) (Ioc 0 Mmax) := by
          have hpow : IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioc 0 Mmax) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hMmax_pos.le).mp
              (intervalIntegral.intervalIntegrable_rpow' hr1)
          have hm_a : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (r - 1) * (cone t - ψ t))
              (volume.restrict (Ioc 0 Mmax)) :=
            ((measurable_id.pow_const _).mul (hcone_meas.sub hψ_meas)).aestronglyMeasurable
          refine (hpow.const_mul ((n : ℝ) / M₀ + (n : ℝ) / m)).mono' hm_a ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht_pos : 0 < t := ht.1
          have h1ψ : 1 - ψ t ≤ (n : ℝ) / M₀ * t := by
            by_cases htM : t < M₀
            · have hlow := one_sub_rpow_le_normalized_superlevel hK_conv hK_cpt hK_pos hf_nn
                hf_conc hM₀_pos hM₀_sup ht_pos htM
              have hpoly := one_sub_one_sub_pow_le_mul (div_nonneg ht_pos.le hM₀_pos.le)
                ((div_le_one hM₀_pos).mpr htM.le) n
              calc 1 - ψ t ≤ 1 - (1 - t / M₀) ^ n := sub_le_sub_left hlow 1
                _ ≤ (n : ℝ) * (t / M₀) := hpoly
                _ = (n : ℝ) / M₀ * t := by ring
            · push Not at htM
              calc 1 - ψ t ≤ 1 := sub_le_self _ (hψ_nn t)
                _ ≤ (n : ℝ) * (t / M₀) := by
                    have h1 : (1 : ℝ) ≤ t / M₀ := (one_le_div hM₀_pos).mpr htM
                    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
                    nlinarith
                _ = (n : ℝ) / M₀ * t := by ring
          have h1c : 1 - cone t ≤ (n : ℝ) / m * t := by
            by_cases htm : t ≤ m
            · have hc_eq : cone t = (1 - t / m) ^ n := by
                dsimp [cone]
                exact indicator_of_mem (show t ∈ Icc (0 : ℝ) m from ⟨ht_pos.le, htm⟩) _
              have hpoly := one_sub_one_sub_pow_le_mul (div_nonneg ht_pos.le hm.le)
                ((div_le_one hm).mpr htm) n
              rw [hc_eq]
              exact hpoly.trans_eq (by ring)
            · push Not at htm
              calc 1 - cone t ≤ 1 := sub_le_self _ (hcone_nn t)
                _ ≤ (n : ℝ) * (t / m) := by
                    have h1 : (1 : ℝ) ≤ t / m := (one_le_div hm).mpr htm.le
                    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
                    nlinarith
                _ = (n : ℝ) / m * t := by ring
          have hdiff_bd : |cone t - ψ t| ≤ ((n : ℝ) / M₀ + (n : ℝ) / m) * t := by
            have h1ψ_nn : 0 ≤ 1 - ψ t := sub_nonneg.mpr (hψ_le_one t)
            have h1c_nn : 0 ≤ 1 - cone t := sub_nonneg.mpr (hcone_le_one t)
            rw [show cone t - ψ t = (1 - ψ t) - (1 - cone t) by ring]
            calc |(1 - ψ t) - (1 - cone t)|
                ≤ |1 - ψ t| + |1 - cone t| := abs_sub _ _
              _ = (1 - ψ t) + (1 - cone t) := by
                  rw [abs_of_nonneg h1ψ_nn, abs_of_nonneg h1c_nn]
              _ ≤ (n : ℝ) / M₀ * t + (n : ℝ) / m * t := add_le_add h1ψ h1c
              _ = ((n : ℝ) / M₀ + (n : ℝ) / m) * t := by ring
          have hpow_mul : t ^ r = t ^ (r - 1) * t := by
            conv_lhs => rw [show r = (r - 1) + 1 by ring]
            rw [Real.rpow_add ht_pos, Real.rpow_one]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
            show ((n : ℝ) / M₀ + (n : ℝ) / m) * t ^ r =
              t ^ (r - 1) * (((n : ℝ) / M₀ + (n : ℝ) / m) * t) by rw [hpow_mul]; ring]
          exact mul_le_mul_of_nonneg_left hdiff_bd (Real.rpow_nonneg ht_pos.le _)
        have htail : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * (cone t - ψ t)) (Ioi Mmax) :=
          (integrableOn_zero.congr_fun (fun t (ht : Mmax < t) ↦ by
            rw [hsupp_zero t ht, mul_zero]) measurableSet_Ioi)
        rw [← Ioc_union_Ioi_eq_Ioi hMmax_pos.le]
        exact hhead.union htail
      have hdiff_p : ∫ t in Ioi (0 : ℝ), (-p) * t ^ (p - 1) * (cone t - ψ t) = 0 := by
        have hint_diff_p' : IntegrableOn
            (fun t : ℝ ↦ (-p) * t ^ (p - 1) * (cone t - ψ t)) (Ioi 0) :=
          IntegrableOn.congr_fun ((hint_diff_gen hp1).const_mul (-p))
            (fun t _ ↦ by ring) measurableSet_Ioi
        have hint_1ψ : IntegrableOn (fun t : ℝ ↦ (-p) * t ^ (p - 1) * (1 - ψ t)) (Ioi 0) := by
          have heq : (fun t : ℝ ↦ (-p) * t ^ (p - 1) * (1 - ψ t)) =
              fun t ↦ (-p) * t ^ (p - 1) * (cone t - ψ t) +
                (-p) * t ^ (p - 1) * (1 - cone t) := by ext t; ring
          rw [heq]; exact hint_diff_p'.add hint_cone_p
        have hcone_eq_int : ∫ t in Ioi (0 : ℝ), (-p) * t ^ (p - 1) * (1 - cone t) = Ip_neg := by
          have h1 := hval_cone_p
          rw [hmp] at h1
          exact mul_left_cancel₀ hbn_p.ne' h1
        have hsub : (fun t : ℝ ↦ (-p) * t ^ (p - 1) * (cone t - ψ t)) =
            fun t ↦ (-p) * t ^ (p - 1) * (1 - ψ t) - (-p) * t ^ (p - 1) * (1 - cone t) := by
          ext t; ring
        rw [hsub, integral_sub hint_1ψ hint_cone_p, hcone_eq_int]
        exact sub_self Ip_neg
      have hint_diff_p0 : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (cone t - ψ t) = 0 := by
        have hmul : (-p) * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (cone t - ψ t) = 0 := by
          rw [← integral_const_mul]
          simpa only [mul_assoc] using hdiff_p
        exact (mul_eq_zero.mp hmul).resolve_left (neg_pos.mpr hp_neg).ne'
      have hnonneg_q : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * (cone t - ψ t) := by
        have hint_diff_q_base : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * (cone t - ψ t)) (Ioi 0) :=
          hint_diff_gen (by linarith)
        have hint_diff_p_base : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (cone t - ψ t)) (Ioi 0) :=
          hint_diff_gen hp1
        let T : Set ℝ := {t : ℝ | 0 < t ∧ ψ t < cone t}
        have hT_bdd : BddBelow T := ⟨0, fun _ h ↦ h.1.le⟩
        by_cases hT : T.Nonempty
        · set t_star : ℝ := sInf T
          have ht_star_nn : 0 ≤ t_star := Real.sInf_nonneg fun _ ht ↦ ht.1.le
          have hge_below : ∀ t ∈ Ioo (0 : ℝ) t_star, cone t ≤ ψ t := fun t ht ↦ by
            by_contra hbad
            push Not at hbad
            exact not_lt_of_ge (csInf_le hT_bdd ⟨ht.1, hbad⟩) ht.2
          have hle_above : ∀ t ∈ Ioi t_star, t ≠ M₀ → ψ t ≤ cone t := fun t ht htM₀_ne ↦ by
            obtain ⟨s, hsT, hst⟩ := (csInf_lt_iff hT_bdd hT).mp ht
            have ht_pos : 0 < t := hsT.1.trans hst
            rcases lt_or_gt_of_ne htM₀_ne with htM₀ | htM₀_gt
            · by_contra hbad
              push Not at hbad
              have hsm : s ≤ m := by
                by_contra hsm_gt
                have hcs : cone s = 0 := by
                  dsimp [cone]
                  exact indicator_of_notMem (fun (h : s ∈ Icc (0 : ℝ) m) ↦ hsm_gt h.2) _
                have hnn := hψ_nn s
                linarith [hsT.2]
              have htm : t ≤ m := by
                have hψs_lt : ψ s ^ (n : ℝ)⁻¹ < 1 - s / m := by
                  have hc_s : cone s = (1 - s / m) ^ n := by
                    dsimp [cone]
                    exact indicator_of_mem (show s ∈ Icc (0 : ℝ) m from ⟨hsT.1.le, hsm⟩) _
                  have h1 := Real.rpow_lt_rpow (hψ_nn s) (hc_s ▸ hsT.2) hα_pos
                  rwa [← Real.rpow_natCast (1 - s / m) n, ← Real.rpow_mul
                    (sub_nonneg.mpr ((div_le_one hm).mpr hsm)), mul_inv_cancel₀ hn_pos.ne',
                    Real.rpow_one] at h1
                set lam : ℝ := s / t
                have hlam0 : 0 ≤ lam := div_nonneg hsT.1.le ht_pos.le
                have hlam1 : lam ≤ 1 := (div_le_one ht_pos).mpr hst.le
                have hcc := hψ_conc_on 0 (left_mem_Ico.mpr hM₀_pos) t ⟨ht_pos.le, htM₀⟩
                  (1 - lam) lam (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
                rw [mul_zero, zero_add, show lam * t = s by dsimp [lam]; field_simp [ht_pos.ne'],
                  hψ0, Real.one_rpow, mul_one] at hcc
                have hψt_lt : ψ t ^ (n : ℝ)⁻¹ < 1 - t / m := by
                  have hsub1 : (1 - lam) + lam * ψ t ^ (n : ℝ)⁻¹ < 1 - s / m := hcc.trans_lt hψs_lt
                  have halg : lam * (1 - t / m) = 1 - s / m - (1 - lam) := by
                    dsimp [lam]; field_simp [ht_pos.ne', hm.ne']; ring
                  have hlt_mul : lam * ψ t ^ (n : ℝ)⁻¹ < lam * (1 - t / m) := by linarith
                  exact lt_of_mul_lt_mul_left hlt_mul hlam0
                have h0_lt : (0 : ℝ) < 1 - t / m :=
                  lt_of_le_of_lt (Real.rpow_nonneg (hψ_nn t) _) hψt_lt
                exact (div_le_one hm).mp (sub_nonneg.mp h0_lt.le)
              have hcc := hψ_conc_on 0 (left_mem_Ico.mpr hM₀_pos) t ⟨ht_pos.le, htM₀⟩
                (1 - s / t) (s / t) (sub_nonneg.mpr ((div_le_one ht_pos).mpr hst.le))
                (div_nonneg hsT.1.le ht_pos.le) (sub_add_cancel 1 _)
              rw [mul_zero, zero_add, show (s / t) * t = s by field_simp [ht_pos.ne'],
                hψ0, Real.one_rpow, mul_one] at hcc
              have hc_s : cone s = (1 - s / m) ^ n := by
                dsimp [cone]
                exact indicator_of_mem (show s ∈ Icc (0 : ℝ) m from ⟨hsT.1.le, hsm⟩) _
              have hc_t : cone t = (1 - t / m) ^ n := by
                dsimp [cone]
                exact indicator_of_mem (show t ∈ Icc (0 : ℝ) m from ⟨ht_pos.le, htm⟩) _
              have hlin_s : ψ s ^ (n : ℝ)⁻¹ < 1 - s / m := by
                have h1 := Real.rpow_lt_rpow (hψ_nn s) (hc_s ▸ hsT.2) hα_pos
                rwa [← Real.rpow_natCast (1 - s / m) n, ← Real.rpow_mul
                  (sub_nonneg.mpr ((div_le_one hm).mpr hsm)), mul_inv_cancel₀ hn_pos.ne',
                  Real.rpow_one] at h1
              have hlin_t : 1 - t / m < ψ t ^ (n : ℝ)⁻¹ := by
                have h1 := Real.rpow_lt_rpow
                  (pow_nonneg (sub_nonneg.mpr ((div_le_one hm).mpr htm)) n) (hc_t ▸ hbad) hα_pos
                rwa [← Real.rpow_natCast (1 - t / m) n, ← Real.rpow_mul
                  (sub_nonneg.mpr ((div_le_one hm).mpr htm)), mul_inv_cancel₀ hn_pos.ne',
                  Real.rpow_one] at h1
              have hcomb_eq : (1 - s / t) + (s / t) * (1 - t / m) = 1 - s / m := by
                field_simp [ht_pos.ne', hm.ne']; ring
              have hlt2 : 1 - s / m < (1 - s / t) + (s / t) * ψ t ^ (n : ℝ)⁻¹ := by
                rw [← hcomb_eq]
                exact add_lt_add_right (mul_lt_mul_of_pos_left hlin_t
                  (div_pos hsT.1 ht_pos)) (1 - s / t)
              linarith
            · rw [hψ_zero_above t htM₀_gt]; exact hcone_nn t
          have hM₀_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ M₀ := by
            rw [ae_iff]
            exact measure_mono_null (fun x hx ↦ not_not.mp hx) (measure_singleton M₀)
          rcases ht_star_nn.eq_or_lt with ht0 | ht_star_pos
          · have hle_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
                0 ≤ t ^ (q - 1) * (cone t - ψ t) := by
              filter_upwards [ae_restrict_mem measurableSet_Ioi, hM₀_ae] with t ht htne
              have ht' : t ∈ Ioi t_star := by simpa [← ht0] using ht
              exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
                (sub_nonneg.mpr (hle_above t ht' htne))
            exact integral_nonneg_of_ae hle_ae
          · have ht_star_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ t_star := by
              rw [ae_iff]
              exact measure_mono_null (fun x hx ↦ not_not.mp hx) (measure_singleton t_star)
            have hbound_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
                t_star ^ (q - p) * (t ^ (p - 1) * (cone t - ψ t)) ≤
                  t ^ (q - 1) * (cone t - ψ t) := by
              filter_upwards [ae_restrict_mem measurableSet_Ioi, ht_star_ae, hM₀_ae] with
                  t ht htne htM₀
              have ht_pos : 0 < t := mem_Ioi.mp ht
              rcases lt_or_gt_of_ne htne with hlt | hgt
              · have hfn : cone t - ψ t ≤ 0 := sub_nonpos.mpr (hge_below t ⟨ht_pos, hlt⟩)
                have hpow : t ^ (q - 1) ≤ t_star ^ (q - p) * t ^ (p - 1) := by
                  rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
                    rw [← Real.rpow_add ht_pos]; congr 1; ring]
                  exact mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow ht_pos.le hlt.le (sub_nonneg.mpr hpq))
                    (Real.rpow_nonneg ht_pos.le _)
                nlinarith
              · have hfn : 0 ≤ cone t - ψ t := sub_nonneg.mpr (hle_above t hgt htM₀)
                have hpow : t_star ^ (q - p) * t ^ (p - 1) ≤ t ^ (q - 1) := by
                  rw [show t ^ (q - 1) = t ^ (q - p) * t ^ (p - 1) by
                    rw [← Real.rpow_add ht_pos]; congr 1; ring]
                  exact mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow ht_star_pos.le hgt.le (sub_nonneg.mpr hpq))
                    (Real.rpow_nonneg ht_pos.le _)
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right hpow hfn
            have hmono := integral_mono_ae (hint_diff_p_base.const_mul (t_star ^ (q - p)))
              hint_diff_q_base hbound_ae
            rwa [integral_const_mul, hint_diff_p0, mul_zero] at hmono
        · have hle_all : ∀ t ∈ Ioi (0 : ℝ), cone t - ψ t ≤ 0 := fun t ht ↦
            sub_nonpos.mpr (by by_contra hbad; push Not at hbad; exact hT ⟨t, ht, hbad⟩)
          have hae0 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
              -(t ^ (p - 1) * (cone t - ψ t)) = 0 :=
            (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
                neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
                  (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (hle_all t ht)))
              hint_diff_p_base.neg).mp (by rw [integral_neg, hint_diff_p0, neg_zero])
          have hae_q : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
              t ^ (q - 1) * (cone t - ψ t) = 0 := by
            filter_upwards [hae0, ae_restrict_mem measurableSet_Ioi] with t ht htp
            have hfac : t ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos (mem_Ioi.mp htp) _).ne'
            have hd0 : cone t - ψ t = 0 :=
              (mul_eq_zero.mp (neg_eq_zero.mp ht)).resolve_left hfac
            rw [hd0, mul_zero]
          rw [integral_congr_ae hae_q, integral_zero]
      rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
      · obtain ⟨hint_Kq, hlc_q⟩ := integrableOn_rpow_and_layercake_of_neg hK_conv hK_cpt hK_pos
          hf_meas hf_nn hf_conc ⟨x₀, hx₀K, hx₀_pos⟩ (by linarith) hq_neg
        obtain ⟨hint_cone_q, hval_cone_q⟩ :=
          realBinom_mul_integral_neg_cone hn (by linarith) hq_neg hm
        have hq_cone_le : m ^ q / realBinom n q ≤
            (volume.real K)⁻¹ * ∫ x in K, f x ^ q := by
          rw [hlc_q]
          have hsub : (fun t : ℝ ↦ (-q) * t ^ (q - 1) * (cone t - ψ t)) =
              fun t ↦ (-q) * t ^ (q - 1) * (1 - ψ t) - (-q) * t ^ (q - 1) * (1 - cone t) := by
            ext t; ring
          have hint_diff_q_mul : IntegrableOn
              (fun t : ℝ ↦ (-q) * t ^ (q - 1) * (cone t - ψ t)) (Ioi 0) :=
            IntegrableOn.congr_fun ((hint_diff_gen (r := q) (by linarith)).const_mul (-q))
              (fun t _ ↦ by ring) measurableSet_Ioi
          have hnonneg_mul : 0 ≤ ∫ t in Ioi (0 : ℝ), (-q) * t ^ (q - 1) * (cone t - ψ t) := by
            simpa only [mul_assoc, integral_const_mul] using
              mul_nonneg (neg_pos.mpr hq_neg).le hnonneg_q
          have hint_1ψq : IntegrableOn (fun t : ℝ ↦ (-q) * t ^ (q - 1) * (1 - ψ t)) (Ioi 0) := by
            have heq : (fun t : ℝ ↦ (-q) * t ^ (q - 1) * (1 - ψ t)) =
                fun t ↦ (-q) * t ^ (q - 1) * (cone t - ψ t) +
                  (-q) * t ^ (q - 1) * (1 - cone t) := by ext t; ring
            rw [heq]; exact hint_diff_q_mul.add hint_cone_q
          rw [hsub, integral_sub hint_1ψq hint_cone_q, sub_nonneg] at hnonneg_mul
          have hcone_eq : ∫ t in Ioi (0 : ℝ), (-q) * t ^ (q - 1) * (1 - cone t) =
              m ^ q / realBinom n q := by
            rw [← hval_cone_q, mul_div_cancel_left₀ _ hbn_q.ne']
          exact hcone_eq ▸ hnonneg_mul
        have hmq_le : m ^ q ≤ realBinom n q * ((volume.real K)⁻¹ * ∫ x in K, f x ^ q) := by
          rwa [div_le_iff₀ hbn_q, mul_comm _ (realBinom n q)] at hq_cone_le
        have hrpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hm q) hmq_le
          (inv_nonpos.mpr hq_neg.le)
        rw [← Real.rpow_mul hm.le, mul_inv_cancel₀ hq0, Real.rpow_one] at hrpow
        dsimp [m] at hrpow
        rw [← hIp_eq] at hrpow
        rwa [mul_assoc (realBinom n q), mul_assoc (realBinom n p)]
      · have hψ_supp_eq :
            (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ q * t ^ (q - 1) * ψ t) =
              (Ioc (0 : ℝ) M₀).indicator (fun t : ℝ ↦ q * t ^ (q - 1) * ψ t) := by
          ext t
          by_cases ht0 : 0 < t
          · by_cases htM : t ≤ M₀
            · simp [mem_Ioi.mpr ht0, show t ∈ Ioc (0 : ℝ) M₀ from ⟨ht0, htM⟩]
            · push Not at htM
              rw [indicator_of_mem (mem_Ioi.mpr ht0),
                indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) M₀) ↦ not_le_of_gt htM h.2),
                hψ_zero_above t htM, mul_zero]
          · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
              indicator_of_notMem (show t ∉ Ioc (0 : ℝ) M₀ from fun h ↦ ht0 h.1)]
        have hint_ψ_ioc : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * ψ t) (Ioc 0 M₀) := by
          have hwt : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1)) (Ioc 0 M₀) :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM₀_pos.le).mp
              (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M₀) (r := q - 1)
                (by linarith))).const_mul q
          have hm_a : AEStronglyMeasurable (fun t : ℝ ↦ q * t ^ (q - 1) * ψ t)
              (volume.restrict (Ioc 0 M₀)) :=
            ((measurable_const.mul (measurable_id.pow_const _)).mul hψ_meas).aestronglyMeasurable
          refine (hwt.const_mul 1).mono' hm_a ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have htn : 0 ≤ q * t ^ (q - 1) := mul_nonneg hq_pos.le (Real.rpow_nonneg ht.1.le _)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htn, abs_of_nonneg (hψ_nn t), one_mul]
          exact mul_le_of_le_one_right htn (hψ_le_one t)
        have hint_ψ_ioi : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * ψ t) (Ioi 0) := by
          rw [← integrable_indicator_iff measurableSet_Ioi, hψ_supp_eq,
            integrable_indicator_iff measurableSet_Ioc]
          exact hint_ψ_ioc
        have hcone_supp_eq :
            (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ q * t ^ (q - 1) * cone t) =
              (Ioc (0 : ℝ) m).indicator (fun t : ℝ ↦ q * t ^ (q - 1) * cone t) := by
          ext t
          by_cases ht0 : 0 < t
          · by_cases htm : t ≤ m
            · simp [mem_Ioi.mpr ht0, show t ∈ Ioc (0 : ℝ) m from ⟨ht0, htm⟩]
            · push Not at htm
              have hc0 : cone t = 0 := by
                dsimp [cone]
                exact indicator_of_notMem (fun (h : t ∈ Icc (0 : ℝ) m) ↦ not_le_of_gt htm h.2) _
              rw [indicator_of_mem (mem_Ioi.mpr ht0),
                indicator_of_notMem (fun (h : t ∈ Ioc (0 : ℝ) m) ↦ not_le_of_gt htm h.2),
                hc0, mul_zero]
          · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht0),
              indicator_of_notMem (show t ∉ Ioc (0 : ℝ) m from fun h ↦ ht0 h.1)]
        have hint_cone_ioc : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * cone t) (Ioc 0 m) := by
          have hwt : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1)) (Ioc 0 m) :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le).mp
              (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m) (r := q - 1)
                (by linarith))).const_mul q
          have hm_a : AEStronglyMeasurable (fun t : ℝ ↦ q * t ^ (q - 1) * cone t)
              (volume.restrict (Ioc 0 m)) :=
            ((measurable_const.mul (measurable_id.pow_const _)).mul
              hcone_meas).aestronglyMeasurable
          refine (hwt.const_mul 1).mono' hm_a ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have htn : 0 ≤ q * t ^ (q - 1) := mul_nonneg hq_pos.le (Real.rpow_nonneg ht.1.le _)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htn, abs_of_nonneg (hcone_nn t), one_mul]
          exact mul_le_of_le_one_right htn (hcone_le_one t)
        have hint_cone_ioi : IntegrableOn (fun t : ℝ ↦ q * t ^ (q - 1) * cone t) (Ioi 0) := by
          rw [← integrable_indicator_iff measurableSet_Ioi, hcone_supp_eq,
            integrable_indicator_iff measurableSet_Ioc]
          exact hint_cone_ioc
        have hcone_q_val :
            realBinom n q * ∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * cone t = m ^ q := by
          have heq : (fun t : ℝ ↦ q * t ^ (q - 1) * cone t) =
              fun t ↦ (Icc (0 : ℝ) m).indicator (fun t ↦ q * t ^ (q - 1) * (1 - t / m) ^ n) t := by
            ext t; by_cases ht : t ∈ Icc (0 : ℝ) m <;> simp [cone, ht]
          rw [heq, realBinom_mul_integral_scaled_cone n hq_pos hm]
        have hnonneg_mul : 0 ≤ ∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * (cone t - ψ t) := by
          simpa only [mul_assoc, integral_const_mul] using mul_nonneg hq_pos.le hnonneg_q
        have hsub : (fun t : ℝ ↦ q * t ^ (q - 1) * (cone t - ψ t)) =
            fun t ↦ q * t ^ (q - 1) * cone t - q * t ^ (q - 1) * ψ t := by ext t; ring
        rw [hsub, integral_sub hint_cone_ioi hint_ψ_ioi, sub_nonneg] at hnonneg_mul
        have hlc_q := setIntegral_rpow_eq_integral_Ioc_superlevel volume hK_meas hK_fin
          hf_meas hf_nn hM₀_pos.le (fun x hx ↦ le_csSup hS_bdd ⟨x, hx, le_rfl⟩) hq_pos
        have hψ_q_eq : (volume.real K)⁻¹ * ∫ x in K, f x ^ q =
            ∫ t in Ioi (0 : ℝ), q * t ^ (q - 1) * ψ t := by
          rw [hlc_q, ← integral_indicator measurableSet_Ioi, hψ_supp_eq,
            integral_indicator measurableSet_Ioc, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          dsimp [ψ, φ]; ring
        have hmq_ge : realBinom n q * ((volume.real K)⁻¹ * ∫ x in K, f x ^ q) ≤ m ^ q := by
          rw [hψ_q_eq, ← hcone_q_val]
          exact mul_le_mul_of_nonneg_left hnonneg_mul hbn_q.le
        have hint_q_nn : 0 ≤ realBinom n q * ((volume.real K)⁻¹ * ∫ x in K, f x ^ q) :=
          mul_nonneg hbn_q.le (mul_nonneg (inv_nonneg.mpr hK_pos.le)
            (setIntegral_nonneg hK_meas fun x hx ↦ Real.rpow_nonneg (hf_nn x hx) _))
        have hrpow := Real.rpow_le_rpow hint_q_nn hmq_ge (inv_nonneg.mpr hq_pos.le)
        rw [← Real.rpow_mul hm.le, mul_inv_cancel₀ hq0, Real.rpow_one] at hrpow
        dsimp [m] at hrpow
        rw [← hIp_eq] at hrpow
        rwa [mul_assoc (realBinom n q), mul_assoc (realBinom n p)]
    · exact berwald_integral_rpow_le hK_conv hK_cpt hK_pos hf_meas hf_nn hf_conc hp_pos hpq
  · push Not at hf_ex
    have hf0 : ∀ x ∈ K, f x = 0 := fun x hx ↦ le_antisymm (hf_ex x hx) (hf_nn x hx)
    have hint0 : ∀ r : ℝ, r ≠ 0 → ∫ x in K, f x ^ r = 0 := fun r hr ↦
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hf0 x hx, Real.zero_rpow hr]
    rw [hint0 q hq0, hint0 p hp0, mul_zero, mul_zero,
      Real.zero_rpow (inv_ne_zero hq0), Real.zero_rpow (inv_ne_zero hp0)]

/-- **Full-range Continuous Berwald's inequality for an arbitrary additive Haar measure $\mu$**
($-1 < p \le q$, $p \ne 0$, $q \ne 0$):
for $K \subseteq E$ compact and convex with $0 < \mu_{\mathbb{R}}(K)$, nonnegative concave $f$
on $K$, and $-1 < p \le q$ with $p \ne 0$ and $q \ne 0$,
\[
  \left(\binom{n + q}{n}\,\frac{1}{\mu(K)}\int_K f(x)^q\,\mathrm{d}\mu(x)\right)^{1/q}
  \le \left(\binom{n + p}{n}\,\frac{1}{\mu(K)}\int_K f(x)^p\,\mathrm{d}\mu(x)\right)^{1/p}.
\] -/
theorem berwald_integral_rpow_le_of_neg_one_lt_of_isAddHaarMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : Set E} (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hK_pos : 0 < μ.real K)
    {f : E → ℝ} (hf_meas : AEMeasurable f (μ.restrict K))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hf_conc : ConcaveOn ℝ K f)
    {p q : ℝ} (hp1 : -1 < p) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p ≤ q) :
    (realBinom (Module.finrank ℝ E) q * (μ.real K)⁻¹ * ∫ x in K, f x ^ q ∂μ) ^ q⁻¹ ≤
      (realBinom (Module.finrank ℝ E) p * (μ.real K)⁻¹ * ∫ x in K, f x ^ p ∂μ) ^ p⁻¹ := by
  have hmu : μ = Measure.addHaarScalarFactor μ volume • volume :=
    Measure.isAddLeftInvariant_eq_smul_of_innerRegular μ volume
  set c : ℝ := (Measure.addHaarScalarFactor μ volume : ℝ)
  have hc_pos : 0 < c := by
    rw [NNReal.coe_pos]
    exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have hvol_pos : 0 < volume.real K := by
    have heq : μ.real K = c * volume.real K := by
      rw [measureReal_def, measureReal_def]
      conv_lhs => rw [hmu]
      change ((Measure.addHaarScalarFactor μ volume : ℝ≥0∞) * volume K).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    nlinarith
  have hmeas_v : AEMeasurable f (volume.restrict K) := by
    obtain ⟨g, hg, hfg⟩ := hf_meas
    refine ⟨g, hg, ?_⟩
    have hres : μ.restrict K =
        (Measure.addHaarScalarFactor μ volume : ℝ≥0∞) • (volume.restrict K) := by
      conv_lhs => rw [hmu]
      rw [Measure.restrict_smul]
      rfl
    rw [hres, Filter.EventuallyEq, ae_iff] at hfg
    rw [Filter.EventuallyEq, ae_iff]
    change (volume.restrict K) {a | f a ≠ g a} = 0
    have hmul0 : ((Measure.addHaarScalarFactor μ volume : ℝ≥0∞) *
        (volume.restrict K) {a | f a ≠ g a}) = 0 := hfg
    have hne : (Measure.addHaarScalarFactor μ volume : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
    exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hconv : ∀ r : ℝ,
      (μ.real K)⁻¹ * ∫ x in K, f x ^ r ∂μ = (volume.real K)⁻¹ * ∫ x in K, f x ^ r := fun r ↦ by
    have hK_eq : μ.real K = c * volume.real K := by
      rw [measureReal_def, measureReal_def]
      conv_lhs => rw [hmu]
      change ((Measure.addHaarScalarFactor μ volume : ℝ≥0∞) * volume K).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    have hint_eq : ∫ x in K, f x ^ r ∂μ = c * ∫ x in K, f x ^ r := by
      conv_lhs => rw [hmu, Measure.restrict_smul, integral_smul_nnreal_measure]
      rfl
    rw [hK_eq, hint_eq, mul_inv, mul_assoc, mul_left_comm (c⁻¹), ← mul_assoc c⁻¹,
      inv_mul_cancel₀ hc_pos.ne', one_mul]
  rw [mul_assoc _ (μ.real K)⁻¹ _, hconv q, ← mul_assoc,
    mul_assoc _ (μ.real K)⁻¹ _, hconv p, ← mul_assoc]
  exact berwald_integral_rpow_le_of_neg_one_lt hK_conv hK_cpt hvol_pos hmeas_v hf_nn hf_conc
    hp1 hp0 hq0 hpq

end FullRangeBerwald

end Convex
