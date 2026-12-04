module

public import PaperLib.Analysis.PDE.HopfLaxViscosity.Comparison
public import PaperLib.Analysis.PDE.KruzkovC1Bridge.FenchelMollify

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise and $L^1_{\mathrm{loc}}$ Convergence of Smooth Flux Regularizations

Proves the pointwise Hamilton–Jacobi slope relation at differentiability points of
`hopfLaxEvo (fenchelConj1D F) U₀ t` and establishes pointwise almost-everywhere and
$L^1_{\mathrm{loc}}(\mathbb{R})$ convergence of the canonical Lax–Oleinik solutions for
`approxFlux F η ((m : ℝ) + 1)⁻¹` to `deriv (hopfLaxEvo (fenchelConj1D F) U₀ t)` for any
$C^1$, convex, superlinear flux $F : \mathbb{R} \to \mathbb{R}$ and $L^\infty(\mathbb{R})$ initial
datum $u_0$, including across flat segments where $F'$ is constant.

## Main declarations

* `TauCeti.PDE.deriv_flux_deriv_hopfLaxEvo`: pointwise Hamilton–Jacobi slope relation
  `deriv F (deriv (hopfLaxEvo (fenchelConj1D F) U₀ t) x) = (x - y_*) / t`.
* `TauCeti.PDE.tendsto_ae_laxOleinikCanonicalSol_approxFlux`: pointwise almost-everywhere
  convergence on $\mathbb{R}$ at every $t > 0$ for any symmetric unit mollifier `η`.
* `TauCeti.PDE.tendsto_integral_laxOleinikCanonicalSol_approxFlux`: $L^1_{\mathrm{loc}}(\mathbb{R})$
  convergence on every compact set $K \subseteq \mathbb{R}$ for every $t \ge 0$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Pointwise Almost-Everywhere and $L^1_{\mathrm{loc}}$ Regularization Convergence -/

section PointwiseAndL1LocConvergence

private lemma add_deriv_mul_sub_le_of_convex {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfc : ConvexOn ℝ univ f) (a b : ℝ) :
    f a + deriv f a * (b - a) ≤ f b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h := ConvexOn.deriv_le_slope hfc (mem_univ a) (mem_univ b) hab (hf a)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hab)] at h
    linarith
  · simp
  · have h := ConvexOn.slope_le_deriv hfc (mem_univ b) (mem_univ a) hba (hf a)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hba)] at h
    linarith

private lemma tendsto_of_tendstoUniformlyOn {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hunif : TendstoUniformlyOn F f atTop s) {x : ℕ → ℝ} {x₀ : ℝ}
    (hx_mem : ∀ k, x k ∈ s) (hx_lim : Tendsto x atTop (𝓝 x₀))
    (hf_cont : ContinuousAt f x₀) :
    Tendsto (fun k ↦ F k (x k)) atTop (𝓝 (f x₀)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (δ / 2)
    (half_pos hδ))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hf_cont.tendsto.comp hx_lim) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h1 := hN₁ k ((le_max_left N₁ N₂).trans hk) (x k) (hx_mem k)
  have h2 := hN₂ k ((le_max_right N₁ N₂).trans hk)
  rw [Real.dist_eq] at h1 h2 ⊢
  dsimp only [Function.comp_apply] at h2
  rw [abs_sub_comm] at h1
  exact (abs_sub_le (F k (x k)) (f (x k)) (f x₀)).trans_lt
    ((add_lt_add h1 h2).trans_eq (add_halves δ))

/-- Pointwise slope relation at differentiability points of `hopfLaxEvo (fenchelConj1D F) U₀ t`:
if `U(t, \cdot)` is differentiable at `x` and `yStar ∈ laxOleinikArgmin (fenchelConj1D F) U₀ t x`,
then `deriv F (deriv (U t) x) = (x - yStar) / t`. -/
theorem deriv_flux_deriv_hopfLaxEvo {F U₀ : ℝ → ℝ} {M : NNReal}
    (hF1 : ContDiff ℝ 1 F) (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hU₀ : LipschitzWith M U₀) {t x yStar : ℝ} (ht : 0 < t)
    (hdiff : DifferentiableAt ℝ (hopfLaxEvo (fenchelConj1D F) U₀ t) x)
    (hyStar : yStar ∈ laxOleinikArgmin (fenchelConj1D F) U₀ t x) :
    deriv F (deriv (hopfLaxEvo (fenchelConj1D F) U₀ t) x) = (x - yStar) / t := by
  let L := fenchelConj1D F
  have hLc : Continuous L := continuous_fenchelConj1D hF1.continuous hFsup
  have hLconv : ConvexOn ℝ univ L := convexOn_fenchelConj1D hF1.continuous hFsup
  obtain ⟨C, hC⟩ := exists_linear_le_fenchelConj1D hF1.continuous hFsup ((M : ℝ) + 1)
  let p₀ : ℝ := deriv (hopfLaxEvo L U₀ t) x
  let wStar : ℝ := (x - yStar) / t
  have hU_eq : ∀ z : ℝ, hopfLaxEvo L U₀ t z = laxOleinikValue L U₀ t z := fun z ↦ by
    rw [hopfLaxEvo_of_pos ht, laxOleinikValue_eq_hopfLax]
  have hyStar_eq : U₀ yStar + t * L wStar = laxOleinikValue L U₀ t x := hyStar
  have hsubgrad : ∀ w : ℝ, p₀ * w - L w ≤ p₀ * wStar - L wStar := by
    intro w
    let v : ℝ := t * (w - wStar)
    let g : ℝ → ℝ := fun δ ↦ hopfLaxEvo L U₀ t (x + δ * v)
    have hg_deriv : HasDerivAt g (p₀ * v) 0 := by
      have h1 : HasDerivAt (fun δ : ℝ ↦ x + δ * v) v 0 := by
        simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
      have h2 : HasDerivAt (hopfLaxEvo L U₀ t) p₀ (x + 0 * v) := by
        rw [zero_mul, add_zero]
        exact hdiff.hasDerivAt
      exact h2.comp (0 : ℝ) h1
    have hslope_lim : Tendsto (fun δ : ℝ ↦ (g δ - g 0) / δ) (𝓝[>] 0) (𝓝 (p₀ * v)) := by
      have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun y (hy : 0 < y) ↦ hy.ne'
      have hslope_eq : slope g 0 = fun δ : ℝ ↦ (g δ - g 0) / δ :=
        funext fun δ ↦ by rw [slope_def_field, sub_zero]
      rw [← hslope_eq]
      exact (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left (nhdsWithin_mono 0 hsub)
    have hle_Ioo : ∀ δ ∈ Ioo (0 : ℝ) 1, (g δ - g 0) / δ ≤ t * (L w - L wStar) := by
      intro δ ⟨hδ_pos, hδ_lt1⟩
      let z : ℝ := x + δ * v
      have hzw : (z - yStar) / t = (1 - δ) * wStar + δ * w := by
        dsimp only [z, v, wStar]
        have htne : t ≠ 0 := ht.ne'
        field_simp
        ring
      have hL_conv := hLconv.2 (mem_univ wStar) (mem_univ w)
        (sub_nonneg.mpr hδ_lt1.le) hδ_pos.le (sub_add_cancel 1 δ)
      simp only [smul_eq_mul] at hL_conv
      rw [← hzw] at hL_conv
      have hgz : g δ ≤ U₀ yStar + t * L ((z - yStar) / t) := by
        dsimp only [g]
        rw [hU_eq z]
        exact laxOleinikValue_le hU₀ hC ht z yStar
      have hg0 : g 0 = U₀ yStar + t * L wStar := by
        dsimp only [g]
        rw [zero_mul, add_zero, hU_eq x, hyStar_eq]
      have hdiff_le : g δ - g 0 ≤ δ * (t * (L w - L wStar)) := by
        have hmul := mul_le_mul_of_nonneg_left hL_conv ht.le
        linarith
      exact (div_le_iff₀ hδ_pos).mpr (by linarith)
    have hlim_le : p₀ * v ≤ t * (L w - L wStar) :=
      le_of_tendsto hslope_lim (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hle_Ioo)
    have hmul_le : t * (p₀ * (w - wStar)) ≤ t * (L w - L wStar) := by
      have heq : t * (p₀ * (w - wStar)) = p₀ * v := by dsimp only [v]; ring
      linarith
    have hvw : p₀ * (w - wStar) ≤ L w - L wStar := le_of_mul_le_mul_left hmul_le ht
    linarith
  have hF_le : F p₀ ≤ p₀ * wStar - L wStar := by
    have hsup' : Tendsto (fun p : ℝ ↦ F p / ‖p‖) (cocompact ℝ) atTop := by
      simpa only [Real.norm_eq_abs] using hFsup
    rw [fenchelMoreau_eq_iSup_sub hF1.continuous hFconv hsup' p₀]
    refine ciSup_le fun w ↦ ?_
    have hinner : @inner ℝ ℝ _ p₀ w = p₀ * w := by simp [mul_comm]
    rw [hinner]
    exact hsubgrad w
  have hfy := mul_sub_le_fenchelConj1D hF1.continuous hFsup p₀ wStar
  have heq_fy : p₀ * wStar - F p₀ = L wStar := le_antisymm hfy (by linarith)
  have hmax : IsMaxOn (fun q : ℝ ↦ q * wStar - F q) univ p₀ := fun q _ ↦
    (mul_sub_le_fenchelConj1D hF1.continuous hFsup q wStar).trans_eq heq_fy.symm
  have hd : HasDerivAt (fun q : ℝ ↦ q * wStar - F q) (1 * wStar - deriv F p₀) p₀ :=
    ((hasDerivAt_id p₀).mul_const wStar).sub (hF1.differentiable one_ne_zero p₀).hasDerivAt
  have hz : 1 * wStar - deriv F p₀ = 0 :=
    hd.deriv ▸ (IsMaxOn.isLocalMax hmax univ_mem).deriv_eq_zero
  linarith

private lemma tendsto_argmin_approxFlux {F η U₀ : ℝ → ℝ} {M : NNReal}
    (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_top : ContDiff ℝ ∞ η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    (hU₀ : LipschitzWith M U₀) {t x : ℝ} (ht : 0 < t)
    (huniq : laxOleinikMinArg (fenchelConj1D F) U₀ t x =
      laxOleinikMaxArg (fenchelConj1D F) U₀ t x) :
    Tendsto
      (fun m : ℕ ↦ laxOleinikMinArg (fenchelConj1D (approxFlux F η ((m : ℝ) + 1)⁻¹)) U₀ t x)
      atTop (𝓝 (laxOleinikMinArg (fenchelConj1D F) U₀ t x)) := by
  let L := fenchelConj1D F
  have hLc : Continuous L := continuous_fenchelConj1D hFc hFsup
  obtain ⟨C_L, hC_L⟩ := exists_linear_le_fenchelConj1D hFc hFsup ((M : ℝ) + 1)
  obtain ⟨C_unif, hC_unif⟩ := exists_uniform_fenchelConj1D_approxFlux_bound hFc hFsup
    hη_top.continuous hη_nn hη_supp hη_one ((M : ℝ) + 1)
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hε_le1 : ∀ m, ε m ≤ 1 := fun m ↦ by
    dsimp only [ε]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_zero : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let Fm : ℕ → ℝ → ℝ := fun m ↦ approxFlux F η (ε m)
  let Lm : ℕ → ℝ → ℝ := fun m ↦ fenchelConj1D (Fm m)
  let ym : ℕ → ℝ := fun m ↦ laxOleinikMinArg (Lm m) U₀ t x
  let yStar : ℝ := laxOleinikMinArg L U₀ t x
  have hyStar_mem : yStar ∈ laxOleinikArgmin L U₀ t x :=
    laxOleinikMinArg_mem hLc hU₀ hC_L ht x
  let Ry : ℝ := |x| + t * (2 * max C_unif 0) + 1
  have hym_mem : ∀ m, ym m ∈ Icc (-Ry) Ry := fun m ↦ by
    have hFm_c : Continuous (Fm m) :=
      (contDiff_top_approxFlux hFc hη_top hη_supp (hε_pos m)).continuous
    have hFm_sup : Tendsto (fun p ↦ Fm m p / |p|) (cocompact ℝ) atTop :=
      tendsto_approxFlux_div_abs_atTop hFc hFsup hη_top.continuous hη_nn hη_supp hη_one (hε_pos m)
    have hLm_c : Continuous (Lm m) := continuous_fenchelConj1D hFm_c hFm_sup
    have hLm_bd := (hC_unif (ε m) ⟨hε_pos m, hε_le1 m⟩).2
    have hLm_0 := (hC_unif (ε m) ⟨hε_pos m, hε_le1 m⟩).1
    have hrad := (laxOleinikArgmin_compact_nonempty hLm_c hU₀ hLm_bd ht x).2.2 _
      (laxOleinikMinArg_mem hLm_c hU₀ hLm_bd ht x)
    have h1 : |ym m| - |x| ≤ |x - ym m| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    have h2 : Lm m 0 + C_unif ≤ 2 * max C_unif 0 := by
      linarith [le_max_left C_unif 0]
    have h3 : t * (Lm m 0 + C_unif) ≤ t * (2 * max C_unif 0) :=
      mul_le_mul_of_nonneg_left h2 ht.le
    exact abs_le.mp (by dsimp only [Ry]; linarith)
  refine tendsto_of_mem_Icc_of_subseq_eq hym_mem fun ψ z hψ_mono hz_lim ↦ ?_
  let W : ℝ := (|x| + max Ry (|yStar| + 1)) / t + 1
  have hunif_L : TendstoUniformlyOn (fun ε w ↦ fenchelConj1D (approxFlux F η ε) w) L
      (𝓝[>] 0) (Icc (-W) W) :=
    tendstoUniformlyOn_fenchelConj1D_approxFlux hFc hFsup hη_top.continuous hη_nn hη_supp hη_one W
  have hε_nhds : Tendsto (fun k ↦ ε (ψ k)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hε_zero.comp hψ_mono.tendsto_atTop) (Eventually.of_forall fun k ↦ hε_pos (ψ k))
  have hunif_seq : TendstoUniformlyOn (fun k w ↦ Lm (ψ k) w) L atTop (Icc (-W) W) :=
    hunif_L.seq_tendstoUniformlyOn (fun k ↦ ε (ψ k)) hε_nhds
  have hv_mem : ∀ k, (x - ym (ψ k)) / t ∈ Icc (-W) W := fun k ↦ by
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos ht]
    have h1 : |x - ym (ψ k)| ≤ |x| + Ry :=
      (abs_sub _ _).trans (add_le_add le_rfl (abs_le.mpr (hym_mem (ψ k))))
    have h2 : (|x| + Ry) / t ≤ W := by
      have hdiv : (|x| + Ry) / t ≤ (|x| + max Ry (|yStar| + 1)) / t :=
        div_le_div_of_nonneg_right (add_le_add_right (le_max_left Ry (|yStar| + 1)) |x|) ht.le
      dsimp only [W]
      linarith
    exact (div_le_div_of_nonneg_right h1 ht.le).trans h2
  have hvStar_mem : (x - yStar) / t ∈ Icc (-W) W := by
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos ht]
    have h1 : |x - yStar| ≤ |x| + (|yStar| + 1) := (abs_sub _ _).trans (by linarith)
    have h2 : (|x| + (|yStar| + 1)) / t ≤ W := by
      have hdiv : (|x| + (|yStar| + 1)) / t ≤ (|x| + max Ry (|yStar| + 1)) / t :=
        div_le_div_of_nonneg_right (add_le_add_right (le_max_right Ry (|yStar| + 1)) |x|) ht.le
      dsimp only [W]
      linarith
    exact (div_le_div_of_nonneg_right h1 ht.le).trans h2
  have hv_lim : Tendsto (fun k ↦ (x - ym (ψ k)) / t) atTop (𝓝 ((x - z) / t)) :=
    (tendsto_const_nhds.sub hz_lim).div_const t
  have hL_ym_lim : Tendsto (fun k ↦ Lm (ψ k) ((x - ym (ψ k)) / t)) atTop
      (𝓝 (L ((x - z) / t))) :=
    tendsto_of_tendstoUniformlyOn hunif_seq hv_mem hv_lim hLc.continuousAt
  have hL_star_lim : Tendsto (fun k ↦ Lm (ψ k) ((x - yStar) / t)) atTop
      (𝓝 (L ((x - yStar) / t))) :=
    hunif_seq.tendsto_at hvStar_mem
  have hG_ym_lim : Tendsto (fun k ↦ laxOleinikFunctional (Lm (ψ k)) U₀ t x (ym (ψ k))) atTop
      (𝓝 (laxOleinikFunctional L U₀ t x z)) :=
    ((hU₀.continuous.tendsto z).comp hz_lim).add (tendsto_const_nhds.mul hL_ym_lim)
  have hG_star_lim : Tendsto (fun k ↦ laxOleinikFunctional (Lm (ψ k)) U₀ t x yStar) atTop
      (𝓝 (laxOleinikValue L U₀ t x)) := by
    have h1 := (tendsto_const_nhds (x := U₀ yStar)).add
      ((tendsto_const_nhds (x := t)).mul hL_star_lim)
    rw [← mem_laxOleinikArgmin_iff.mp hyStar_mem]
    exact h1
  have hle_k : ∀ k, laxOleinikFunctional (Lm (ψ k)) U₀ t x (ym (ψ k)) ≤
      laxOleinikFunctional (Lm (ψ k)) U₀ t x yStar := fun k ↦ by
    have hFm_c : Continuous (Fm (ψ k)) :=
      (contDiff_top_approxFlux hFc hη_top hη_supp (hε_pos (ψ k))).continuous
    have hFm_sup : Tendsto (fun p ↦ Fm (ψ k) p / |p|) (cocompact ℝ) atTop :=
      tendsto_approxFlux_div_abs_atTop hFc hFsup hη_top.continuous hη_nn hη_supp hη_one
        (hε_pos (ψ k))
    have hLm_c : Continuous (Lm (ψ k)) := continuous_fenchelConj1D hFm_c hFm_sup
    have hLm_bd := (hC_unif (ε (ψ k)) ⟨hε_pos (ψ k), hε_le1 (ψ k)⟩).2
    have h1 := laxOleinikMinArg_mem hLm_c hU₀ hLm_bd ht x
    have h2 := laxOleinikValue_le hU₀ hLm_bd ht x yStar
    rw [mem_laxOleinikArgmin_iff] at h1
    dsimp only [ym]
    linarith
  have hz_le : laxOleinikFunctional L U₀ t x z ≤ laxOleinikValue L U₀ t x :=
    le_of_tendsto_of_tendsto hG_ym_lim hG_star_lim (Eventually.of_forall hle_k)
  have hz_mem : z ∈ laxOleinikArgmin L U₀ t x :=
    le_antisymm hz_le (laxOleinikValue_le hU₀ hC_L ht x z)
  have hbd_z := laxOleinikMinArg_le_of_mem hLc hU₀ hC_L ht hz_mem
  change yStar ≤ z ∧ z ≤ laxOleinikMaxArg L U₀ t x at hbd_z
  linarith [huniq]

private lemma flat_mid_sub {x ym yStar wStar eps t q : ℝ} (ht : t ≠ 0)
    (hw : (x - ym) / t = wStar + 2 * eps * q) (hwStar : (x - yStar) / t = wStar) :
    ym - yStar = -2 * eps * t * q := by
  have h1 : x - ym = (wStar + 2 * eps * q) * t := (div_eq_iff ht).mp hw
  have h2 : x - yStar = wStar * t := (div_eq_iff ht).mp hwStar
  linarith

private lemma flat_mid_g_lower {t eps q p₀ γ L_wStar u1 u0 L_val : ℝ}
    (hu : -(γ * (2 * eps * t * |q|)) ≤ (u1 - u0) - p₀ * (-2 * eps * t * q))
    (hL : L_val = L_wStar + eps * q ^ 2) :
    t * eps * (q ^ 2 - 2 * p₀ * q) - γ * (2 * eps * t * |q|) ≤
      (u1 + t * L_val) - u0 - t * L_wStar := by
  subst hL; linarith

private lemma flat_mid_case_lt {M : NNReal} {U₀ : ℝ → ℝ}
    {t x yStar p₀ pMinus pPlus wStar C_bd γ tol yTilde pTilde : ℝ}
    (ht : 0 < t) (htol : 0 < tol) (hC_bd : 0 < C_bd) (hγ : 0 < γ)
    (hγ_bd_tol : γ ≤ tol ^ 2 / (8 * C_bd))
    (qm_m ym_m wm_m eps_m L_wStar : ℝ) (Fm_m Lm_m : ℝ → ℝ)
    (heps_pos : 0 < eps_m) (heps_tol : eps_m < tol / 4)
    (hpLo_lt_Hi : pMinus + eps_m < pPlus - eps_m)
    (hwm_def : wm_m = (x - ym_m) / t) (hwStar_def : wStar = (x - yStar) / t)
    (hFm_c1 : ContDiff ℝ 1 Fm_m) (hFm_sc : StrictConvexOn ℝ univ Fm_m)
    (hFm_deriv_quad : ∀ p ∈ Icc (pMinus + eps_m) (pPlus - eps_m),
      deriv Fm_m p = wStar + 2 * eps_m * p)
    (hLm_eval : ∀ p ∈ Icc (pMinus + eps_m) (pPlus - eps_m),
      Lm_m (wStar + 2 * eps_m * p) = L_wStar + eps_m * p ^ 2 ∧
        deriv Lm_m (wStar + 2 * eps_m * p) = p)
    (hqm_bd : |qm_m| ≤ M) (hqm_deriv : deriv Fm_m qm_m = wm_m)
    (hU_ym : |U₀ ym_m - U₀ yStar - p₀ * (ym_m - yStar)| ≤ γ * |ym_m - yStar|)
    (hG_opt : laxOleinikFunctional Lm_m U₀ t x ym_m ≤ laxOleinikFunctional Lm_m U₀ t x yTilde)
    (hGTilde_upper : laxOleinikFunctional Lm_m U₀ t x yTilde - U₀ yStar - t * L_wStar ≤
      t * eps_m * (pTilde ^ 2 - 2 * p₀ * pTilde) + γ * (2 * eps_m * t * |pTilde|))
    (hpTilde_bd : |pTilde| ≤ |pPlus| + |pMinus| + 1)
    (hpTilde_diff : |pTilde - p₀| ≤ eps_m)
    (hC_bd_def : C_bd = 2 * ((M : ℝ) + |pPlus| + |pMinus| + 1))
    (hnot_lo : ¬ wm_m < wStar + 2 * eps_m * (pMinus + eps_m))
    (hnot_hi : ¬ wStar + 2 * eps_m * (pPlus - eps_m) < wm_m) :
    |qm_m - p₀| < tol := by
  have h_mid : wStar + 2 * eps_m * (pMinus + eps_m) ≤ wm_m ∧
      wm_m ≤ wStar + 2 * eps_m * (pPlus - eps_m) :=
    ⟨not_lt.mp hnot_lo, not_lt.mp hnot_hi⟩
  have hsm_Fm : StrictMono (deriv Fm_m) := strictMono_deriv_of_strictConvexOn hFm_c1 hFm_sc
  have hqm_mem : qm_m ∈ Icc (pMinus + eps_m) (pPlus - eps_m) := by
    have hLo_d := hFm_deriv_quad (pMinus + eps_m) ⟨le_rfl, hpLo_lt_Hi.le⟩
    have hHi_d := hFm_deriv_quad (pPlus - eps_m) ⟨hpLo_lt_Hi.le, le_rfl⟩
    rw [← hqm_deriv, ← hLo_d, ← hHi_d] at h_mid
    exact ⟨hsm_Fm.le_iff_le.mp h_mid.1, hsm_Fm.le_iff_le.mp h_mid.2⟩
  have hwm_eq : wm_m = wStar + 2 * eps_m * qm_m := by
    rw [← hqm_deriv]; exact hFm_deriv_quad qm_m hqm_mem
  have hym_sub : ym_m - yStar = -2 * eps_m * t * qm_m :=
    flat_mid_sub ht.ne' (hwm_def ▸ hwm_eq) hwStar_def.symm
  have hLm_qm : Lm_m wm_m = L_wStar + eps_m * qm_m ^ 2 :=
    (congrArg Lm_m hwm_eq).trans (hLm_eval qm_m hqm_mem).1
  have hG_lower : t * eps_m * (qm_m ^ 2 - 2 * p₀ * qm_m) - γ * (2 * eps_m * t * |qm_m|) ≤
      laxOleinikFunctional Lm_m U₀ t x ym_m - U₀ yStar - t * L_wStar := by
    rw [laxOleinikFunctional_apply, ← hwm_def]
    have h1 := (abs_le.mp hU_ym).1
    have h2 : |ym_m - yStar| = 2 * eps_m * t * |qm_m| := by
      rw [hym_sub, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_pos heps_pos, abs_of_pos ht]
    rw [h2, hym_sub] at h1
    exact flat_mid_g_lower h1 hLm_qm
  have hsq_le : (qm_m - p₀) ^ 2 ≤ (pTilde - p₀) ^ 2 + 2 * γ * (|qm_m| + |pTilde|) := by
    have hcomb : t * eps_m * (qm_m ^ 2 - 2 * p₀ * qm_m) ≤
        t * eps_m * (pTilde ^ 2 - 2 * p₀ * pTilde + 2 * γ * (|qm_m| + |pTilde|)) := by
      linarith only [hG_opt, hGTilde_upper, hG_lower]
    have hdiv := le_of_mul_le_mul_left hcomb (mul_pos ht heps_pos)
    linarith only [hdiv]
  have hsum_bd : 2 * γ * (|qm_m| + |pTilde|) ≤ 2 * γ * C_bd := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hM_nn : (0 : ℝ) ≤ M := M.2
    rw [hC_bd_def]
    linarith [hqm_bd, hpTilde_bd, hM_nn]
  have hγ_bd : 2 * γ * C_bd ≤ tol ^ 2 / 4 := by
    have h2 := mul_le_mul_of_nonneg_right hγ_bd_tol (show 0 ≤ 2 * C_bd by positivity)
    have heq : tol ^ 2 / (8 * C_bd) * (2 * C_bd) = tol ^ 2 / 4 := by
      calc tol ^ 2 / (8 * C_bd) * (2 * C_bd)
          = (tol ^ 2 * (2 * C_bd)) / (4 * (2 * C_bd)) := by ring
        _ = tol ^ 2 / 4 := mul_div_mul_right _ _ (by positivity)
    linarith only [h2, heq]
  have hTilde_sq : (pTilde - p₀) ^ 2 < (tol / 4) ^ 2 := by
    rw [← sq_abs (pTilde - p₀)]
    exact sq_lt_sq' (by linarith only [abs_nonneg (pTilde - p₀), hpTilde_diff, heps_tol])
      (hpTilde_diff.trans_lt heps_tol)
  have hq4 : (tol / 4) ^ 2 = tol ^ 2 / 16 := by ring
  have hstep1 : (qm_m - p₀) ^ 2 ≤ (pTilde - p₀) ^ 2 + tol ^ 2 / 4 :=
    by linarith only [hsq_le, hsum_bd, hγ_bd]
  have hstep2 : (pTilde - p₀) ^ 2 + tol ^ 2 / 4 < tol ^ 2 :=
    by linarith only [hTilde_sq, hq4, sq_pos_of_pos htol]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (hstep1.trans_lt hstep2) htol.le)

private lemma tendsto_laxOleinikSol_approxFlux_of_mem_flat {F η U₀ : ℝ → ℝ} {M : NNReal}
    (hF1 : ContDiff ℝ 1 F) (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_top : ContDiff ℝ ∞ η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    (hη_even : ∀ y, η (-y) = η y)
    (hU₀ : LipschitzWith M U₀) {t x yStar p₀ p₁ p₂ : ℝ} (ht : 0 < t)
    (hp₀_deriv : deriv F p₀ = (x - yStar) / t)
    (hU₀_deriv : HasDerivAt U₀ p₀ yStar)
    (hp12_lt : p₁ < p₂)
    (hp₁_deriv : deriv F p₁ = (x - yStar) / t)
    (hp₂_deriv : deriv F p₂ = (x - yStar) / t)
    (hy_lim : Tendsto
      (fun m : ℕ ↦ laxOleinikMinArg (fenchelConj1D (approxFlux F η ((m : ℝ) + 1)⁻¹)) U₀ t x)
      atTop (𝓝 yStar)) :
    Tendsto
      (fun m : ℕ ↦ laxOleinikSol (fenchelConj1D (approxFlux F η ((m : ℝ) + 1)⁻¹)) U₀ t x)
      atTop (𝓝 p₀) := by
  let L := fenchelConj1D F
  let wStar : ℝ := (x - yStar) / t
  let S : Set ℝ := {p : ℝ | deriv F p = wStar}
  have hF_Top := tendsto_deriv_atTop_of_div_abs hF1 hFconv hFsup
  have hF_Bot := tendsto_deriv_atBot_of_div_abs hF1 hFconv hFsup
  obtain ⟨A_hi, hA_hi⟩ := eventually_atTop.mp (hF_Top (Ioi_mem_atTop wStar))
  obtain ⟨A_lo, hA_lo⟩ := eventually_atBot.mp (hF_Bot (Iio_mem_atBot wStar))
  have hS_bddB : BddBelow S := ⟨A_lo, fun p hp ↦ by
    by_contra! hlt
    exact (hA_lo p hlt.le).ne hp⟩
  have hS_bddA : BddAbove S := ⟨A_hi, fun p hp ↦ by
    by_contra! hgt
    exact (hA_hi p hgt.le).ne' hp⟩
  have hS_closed : IsClosed S := isClosed_eq (hF1.continuous_deriv le_rfl) continuous_const
  let pMinus : ℝ := sInf S
  let pPlus : ℝ := sSup S
  have hpMinus_mem : deriv F pMinus = wStar :=
    hS_closed.csInf_mem ⟨p₀, hp₀_deriv⟩ hS_bddB
  have hpPlus_mem : deriv F pPlus = wStar :=
    hS_closed.csSup_mem ⟨p₀, hp₀_deriv⟩ hS_bddA
  have hpMinus_le₁ : pMinus ≤ p₁ := csInf_le hS_bddB hp₁_deriv
  have hp₂_lePlus : p₂ ≤ pPlus := le_csSup hS_bddA hp₂_deriv
  have hp_gap : 0 < pPlus - pMinus := by linarith
  have hp₀_lo : pMinus ≤ p₀ := csInf_le hS_bddB hp₀_deriv
  have hp₀_hi : p₀ ≤ pPlus := le_csSup hS_bddA hp₀_deriv
  have hF'_eq : ∀ p ∈ Icc pMinus pPlus, deriv F p = wStar := fun p hp ↦ by
    have hmono := ConvexOn.monotoneOn_deriv hFconv (fun q _ ↦ hF1.differentiable one_ne_zero q)
    have h1 := hmono (mem_univ pMinus) (mem_univ p) hp.1
    have h2 := hmono (mem_univ p) (mem_univ pPlus) hp.2
    linarith
  have hL_fy : L wStar = p₀ * wStar - F p₀ := by
    have hmax : IsMaxOn (fun q : ℝ ↦ q * wStar - F q) univ p₀ := fun q _ ↦ by
      have hconv := add_deriv_mul_sub_le_of_convex (hF1.differentiable one_ne_zero) hFconv p₀ q
      rw [hp₀_deriv] at hconv
      change q * wStar - F q ≤ p₀ * wStar - F p₀
      linarith
    refine le_antisymm ?_ (mul_sub_le_fenchelConj1D hF1.continuous hFsup p₀ wStar)
    obtain ⟨p, hp⟩ := exists_fenchelConj1D_eq hF1.continuous hFsup wStar
    dsimp only [L]
    rw [hp]
    exact hmax (mem_univ p)
  have hF_affine : ∀ p ∈ Icc pMinus pPlus, F p = p * wStar - L wStar := fun p hp ↦ by
    have hint : IntervalIntegrable (deriv F) volume p₀ p :=
      (hF1.continuous_deriv le_rfl).intervalIntegrable p₀ p
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun q _ ↦ (hF1.differentiable one_ne_zero q).hasDerivAt) hint
    have hcongr : ∫ q in p₀..p, deriv F q = ∫ _ in p₀..p, wStar :=
      intervalIntegral.integral_congr fun q hq ↦
        hF'_eq q (uIcc_subset_Icc ⟨hp₀_lo, hp₀_hi⟩ hp hq)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul] at hftc
    dsimp only [L] at hL_fy ⊢
    linarith
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hε_le1 : ∀ m, ε m ≤ 1 := fun m ↦ by
    dsimp only [ε]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_zero : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let Fm : ℕ → ℝ → ℝ := fun m ↦ approxFlux F η (ε m)
  let Lm : ℕ → ℝ → ℝ := fun m ↦ fenchelConj1D (Fm m)
  let ym : ℕ → ℝ := fun m ↦ laxOleinikMinArg (Lm m) U₀ t x
  let qm : ℕ → ℝ := fun m ↦ laxOleinikSol (Lm m) U₀ t x
  let wm : ℕ → ℝ := fun m ↦ (x - ym m) / t
  have hη_int : Integrable η volume :=
    hη_top.continuous.integrable_of_hasCompactSupport
      (MeasureTheory.rescaledBump1D_one η ▸
        MeasureTheory.hasCompactSupport_rescaledBump1D zero_lt_one hη_supp)
  have hy_odd_int : ∀ m, ∫ y : ℝ, MeasureTheory.rescaledBump1D η (ε m) y * y = 0 := fun m ↦ by
    have hneg : (fun y : ℝ ↦ MeasureTheory.rescaledBump1D η (ε m) (-y) * (-y)) =
        fun y : ℝ ↦ -(MeasureTheory.rescaledBump1D η (ε m) y * y) :=
      funext fun y ↦ by
        simp only [MeasureTheory.rescaledBump1D_apply, neg_div, hη_even]
        ring
    have h1 := integral_neg_eq_self (fun y : ℝ ↦ MeasureTheory.rescaledBump1D η (ε m) y * y) volume
    have h2 : ∫ y : ℝ, MeasureTheory.rescaledBump1D η (ε m) (-y) * (-y) =
        -∫ y : ℝ, MeasureTheory.rescaledBump1D η (ε m) y * y := by
      rw [hneg, integral_neg]
    linarith
  have hFm_quad : ∀ m, ∀ p ∈ Icc (pMinus + ε m) (pPlus - ε m),
      Fm m p = p * wStar - L wStar + ε m * p ^ 2 := fun m p hp ↦ by
    have hint_const : Integrable
        (fun y ↦ MeasureTheory.rescaledBump1D η (ε m) y * (p * wStar - L wStar)) volume :=
      (MeasureTheory.integrable_rescaledBump1D (hε_pos m) hη_int).mul_const _
    have hint_lin : Integrable
        (fun y ↦ MeasureTheory.rescaledBump1D η (ε m) y * (-wStar * y)) volume := by
      have hcont : Continuous
          (fun y ↦ MeasureTheory.rescaledBump1D η (ε m) y * (-wStar * y)) :=
        (MeasureTheory.contDiff_rescaledBump1D (ε m) hη_top).continuous.mul
          (continuous_const.mul continuous_id)
      exact hcont.integrable_of_hasCompactSupport
        (MeasureTheory.hasCompactSupport_rescaledBump1D (hε_pos m) hη_supp).mul_right
    have hcongr : (fun y ↦ MeasureTheory.rescaledBump1D η (ε m) y * F (p - y)) =
        fun y ↦ MeasureTheory.rescaledBump1D η (ε m) y * (p * wStar - L wStar) +
          MeasureTheory.rescaledBump1D η (ε m) y * (-wStar * y) := by
      ext y
      by_cases hy : ε m < |y|
      · rw [MeasureTheory.rescaledBump1D_eq_zero_of_lt_abs (hε_pos m) hη_supp hy]
        ring
      · push Not at hy
        have hy_abs := abs_le.mp hy
        have hpy_mem : p - y ∈ Icc pMinus pPlus :=
          ⟨by linarith [hp.1, hy_abs.2], by linarith [hp.2, hy_abs.1]⟩
        rw [hF_affine (p - y) hpy_mem]
        ring
    dsimp only [Fm]
    rw [approxFlux_apply, MeasureTheory.intervalMollify_apply]
    simp only [smul_eq_mul]
    rw [hcongr, integral_add hint_const hint_lin, integral_mul_const,
      MeasureTheory.integral_rescaledBump1D (hε_pos m), hη_one, one_mul]
    have hlin0 : ∫ y : ℝ, MeasureTheory.rescaledBump1D η (ε m) y * (-wStar * y) = 0 := by
      have heq : (fun y : ℝ ↦ MeasureTheory.rescaledBump1D η (ε m) y * (-wStar * y)) =
          fun y ↦ -wStar * (MeasureTheory.rescaledBump1D η (ε m) y * y) :=
        funext fun y ↦ by ring
      rw [heq, integral_const_mul, hy_odd_int m, mul_zero]
    rw [hlin0, add_zero]
  have hFm_deriv_quad : ∀ m, ∀ p ∈ Icc (pMinus + ε m) (pPlus - ε m),
      deriv (Fm m) p = wStar + 2 * ε m * p := fun m p hp ↦ by
    have hcongr : (fun y ↦ MeasureTheory.rescaledBump1D η (ε m) y * deriv F (p - y)) =
        fun y ↦ MeasureTheory.rescaledBump1D η (ε m) y * wStar := by
      ext y
      by_cases hy : ε m < |y|
      · rw [MeasureTheory.rescaledBump1D_eq_zero_of_lt_abs (hε_pos m) hη_supp hy, zero_mul,
          zero_mul]
      · push Not at hy
        have hy_abs := abs_le.mp hy
        have hpy_mem : p - y ∈ Icc pMinus pPlus :=
          ⟨by linarith [hp.1, hy_abs.2], by linarith [hp.2, hy_abs.1]⟩
        rw [hF'_eq (p - y) hpy_mem]
    dsimp only [Fm]
    rw [deriv_approxFlux hF1 (hη_top.of_le (by simp)) hη_supp (hε_pos m) p,
      MeasureTheory.intervalMollify_apply]
    simp only [smul_eq_mul]
    rw [hcongr, integral_mul_const, MeasureTheory.integral_rescaledBump1D (hε_pos m), hη_one,
      one_mul]
  have hFm_cd : ∀ m, ContDiff ℝ 2 (Fm m) := fun m ↦
    contDiff_two_approxFlux hF1.continuous hη_top hη_supp (hε_pos m)
  have hFm_c1 : ∀ m, ContDiff ℝ 1 (Fm m) := fun m ↦ (hFm_cd m).of_le (by norm_num)
  have hFm_sc : ∀ m, StrictConvexOn ℝ univ (Fm m) := fun m ↦
    strictConvexOn_approxFlux hF1.continuous hFconv hη_top.continuous hη_nn hη_supp (hε_pos m)
  have hFm_Top : ∀ m, Tendsto (deriv (Fm m)) atTop atTop := fun m ↦
    tendsto_deriv_approxFlux_atTop hF1.continuous hFconv hFsup hη_top hη_nn hη_supp hη_one
      (hε_pos m)
  have hFm_Bot : ∀ m, Tendsto (deriv (Fm m)) atBot atBot := fun m ↦
    tendsto_deriv_approxFlux_atBot hF1.continuous hFconv hFsup hη_top hη_nn hη_supp hη_one
      (hε_pos m)
  have hLm_eq_leg : ∀ m, Lm m = scalarLegendre (Fm m) := fun m ↦
    fenchelConj1D_eq_scalarLegendre (hFm_c1 m) (hFm_sc m)
      (tendsto_approxFlux_div_abs_atTop hF1.continuous hFsup hη_top.continuous hη_nn hη_supp hη_one
        (hε_pos m))
  have hLm_c1 : ∀ m, ContDiff ℝ 1 (Lm m) := fun m ↦ by
    rw [hLm_eq_leg m]
    exact contDiff_scalarLegendre (hFm_c1 m) (hFm_sc m) (hFm_Top m) (hFm_Bot m)
  have hLm_conv : ∀ m, ConvexOn ℝ univ (Lm m) := fun m ↦
    convexOn_fenchelConj1D (hFm_cd m).continuous
      (tendsto_approxFlux_div_abs_atTop hF1.continuous hFsup hη_top.continuous hη_nn hη_supp hη_one
        (hε_pos m))
  have hLm_eval : ∀ m, ∀ p ∈ Icc (pMinus + ε m) (pPlus - ε m),
      Lm m (wStar + 2 * ε m * p) = L wStar + ε m * p ^ 2 ∧
        deriv (Lm m) (wStar + 2 * ε m * p) = p := fun m p hp ↦ by
    have hd : deriv (Fm m) p = wStar + 2 * ε m * p := hFm_deriv_quad m p hp
    have hinv : scalarFluxDerivInv (Fm m) (wStar + 2 * ε m * p) = p := by
      have h := scalarFluxDerivInv_deriv (hFm_c1 m) (hFm_sc m) p
      rwa [hd] at h
    have hL : Lm m = scalarLegendre (Fm m) := hLm_eq_leg m
    rw [hL]
    refine ⟨?_, ?_⟩
    · rw [scalarLegendre_apply, hinv, hFm_quad m p hp]
      ring
    · rw [deriv_scalarLegendre (hFm_c1 m) (hFm_sc m) (hFm_Top m) (hFm_Bot m), hinv]
  have hqm_bd : ∀ m, |qm m| ≤ M := fun m ↦ by
    obtain ⟨Cm, hCm⟩ := exists_linear_le_scalarLegendre (hFm_c1 m) (hFm_sc m) (hFm_Top m)
      (hFm_Bot m) ((M : ℝ) + 1)
    have hLm1 : ContDiff ℝ 1 (scalarLegendre (Fm m)) :=
      contDiff_scalarLegendre (hFm_c1 m) (hFm_sc m) (hFm_Top m) (hFm_Bot m)
    have hL : Lm m = scalarLegendre (Fm m) := hLm_eq_leg m
    dsimp only [qm]
    rw [hL]
    exact abs_laxOleinikSol_le hLm1 hU₀ hCm ht x
  have hqm_deriv : ∀ m, deriv (Fm m) (qm m) = wm m := fun m ↦ by
    have hL : Lm m = scalarLegendre (Fm m) := hLm_eq_leg m
    dsimp only [qm, wm, ym]
    rw [hL]
    exact deriv_flux_laxOleinikSol (hFm_c1 m) (hFm_sc m) (hFm_Top m) (hFm_Bot m) t x
  have hwm_lim : Tendsto wm atTop (𝓝 wStar) := by
    dsimp only [wm, wStar]
    exact (tendsto_const_nhds.sub hy_lim).div_const t
  have hnear_endpoints : ∀ η' > 0, ∀ᶠ m in atTop,
      (wm m < wStar + 2 * ε m * (pMinus + ε m) → |qm m - pMinus| ≤ ε m + η') ∧
      (wStar + 2 * ε m * (pPlus - ε m) < wm m → |qm m - pPlus| ≤ ε m + η') := by
    intro η' hη'
    have hF'_unif : TendstoUniformlyOn (fun ε p ↦ deriv (approxFlux F η ε) p) (deriv F)
        (𝓝[>] 0) (Icc (-(M : ℝ)) M) :=
      tendstoUniformlyOn_deriv_approxFlux hF1 (hη_top.of_le (by simp)) hη_nn hη_supp hη_one M
    have huc_lo : ∃ δ₁ > 0, ∀ q : ℝ, |q| ≤ M → wStar - δ₁ < deriv F q → pMinus - η' ≤ q := by
      by_cases hle : pMinus - η' ≤ -(M : ℝ)
      · exact ⟨1, zero_lt_one, fun q hq _ ↦ hle.trans (abs_le.mp hq).1⟩
      · push Not at hle
        have hlt_lo : deriv F (pMinus - η') < wStar := by
          by_contra! hge
          have hmono := ConvexOn.monotoneOn_deriv hFconv
            (fun q _ ↦ hF1.differentiable one_ne_zero q)
          have hle' := hmono (mem_univ (pMinus - η')) (mem_univ pMinus) (by linarith)
          have heq' : deriv F (pMinus - η') = wStar := le_antisymm (by linarith) hge
          have hinf := csInf_le hS_bddB heq'
          linarith
        refine ⟨(wStar - deriv F (pMinus - η')) / 2, by linarith, fun q _ hq_gt ↦ ?_⟩
        by_contra! hq_lt
        have hmono := ConvexOn.monotoneOn_deriv hFconv
          (fun q _ ↦ hF1.differentiable one_ne_zero q)
        have hle' := hmono (mem_univ q) (mem_univ (pMinus - η')) hq_lt.le
        linarith
    have huc_hi : ∃ δ₂ > 0, ∀ q : ℝ, |q| ≤ M → deriv F q < wStar + δ₂ → q ≤ pPlus + η' := by
      by_cases hge : (M : ℝ) ≤ pPlus + η'
      · exact ⟨1, zero_lt_one, fun q hq _ ↦ (abs_le.mp hq).2.trans hge⟩
      · push Not at hge
        have hgt_hi : wStar < deriv F (pPlus + η') := by
          by_contra! hle'
          have hmono := ConvexOn.monotoneOn_deriv hFconv
            (fun q _ ↦ hF1.differentiable one_ne_zero q)
          have hge' := hmono (mem_univ pPlus) (mem_univ (pPlus + η')) (by linarith)
          have heq' : deriv F (pPlus + η') = wStar := le_antisymm hle' (by linarith)
          have hsup := le_csSup hS_bddA heq'
          linarith
        refine ⟨(deriv F (pPlus + η') - wStar) / 2, by linarith, fun q _ hq_lt ↦ ?_⟩
        by_contra! hq_gt
        have hmono := ConvexOn.monotoneOn_deriv hFconv
          (fun q _ ↦ hF1.differentiable one_ne_zero q)
        have hge' := hmono (mem_univ (pPlus + η')) (mem_univ q) hq_gt.le
        linarith
    obtain ⟨δ₁, hδ₁, hlo_imp⟩ := huc_lo
    obtain ⟨δ₂, hδ₂, hhi_imp⟩ := huc_hi
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hε_nhds : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_zero
        (Eventually.of_forall hε_pos)
    have hF'_ev := Metric.tendstoUniformlyOn_iff.mp
      (hF'_unif.seq_tendstoUniformlyOn ε hε_nhds) (δ / 2) (half_pos hδ)
    have hwm_ev := Metric.tendsto_atTop.mp hwm_lim (δ / 2) (half_pos hδ)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hF'_ev
    obtain ⟨N₂, hN₂⟩ := hwm_ev
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hε_zero ((pPlus - pMinus) / 2) (by positivity)
    refine eventually_atTop.mpr ⟨max (max N₁ N₂) N₃, fun m hm ↦ ?_⟩
    have hm1 : N₁ ≤ m := (le_max_left N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hm)
    have hm2 : N₂ ≤ m := (le_max_right N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hm)
    have hm3 : N₃ ≤ m := (le_max_right (max N₁ N₂) N₃).trans hm
    have hmem : pMinus + ε m ≤ pPlus - ε m := by
      have h3 := hN₃ m hm3
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos m)] at h3
      linarith
    have hsm_Fm : StrictMono (deriv (Fm m)) :=
      strictMono_deriv_of_strictConvexOn (hFm_c1 m) (hFm_sc m)
    have hF'_diff : |deriv F (qm m) - deriv (Fm m) (qm m)| < δ / 2 := by
      have h := hN₁ m hm1 (qm m) (abs_le.mp (hqm_bd m))
      rwa [Real.dist_eq] at h
    have hwm_diff : |wm m - wStar| < δ / 2 := by
      have h := hN₂ m hm2
      rwa [Real.dist_eq] at h
    rw [hqm_deriv m] at hF'_diff
    have hF'_near : |deriv F (qm m) - wStar| < δ := by
      have htri : deriv F (qm m) - wStar =
          (deriv F (qm m) - wm m) + (wm m - wStar) := by ring
      rw [htri]
      exact (abs_add_le _ _).trans_lt (by linarith)
    constructor
    · intro hlt_w
      have hq_lt : qm m < pMinus + ε m := by
        have hd := hFm_deriv_quad m (pMinus + ε m) ⟨le_rfl, hmem⟩
        rw [← hqm_deriv m, ← hd] at hlt_w
        exact hsm_Fm.lt_iff_lt.mp hlt_w
      have hq_ge : pMinus - η' ≤ qm m :=
        hlo_imp (qm m) (hqm_bd m) (by linarith [(abs_lt.mp hF'_near).1, min_le_left δ₁ δ₂])
      exact abs_le.mpr ⟨by linarith [hε_pos m, hη'], by linarith [hε_pos m, hη']⟩
    · intro hgt_w
      have hq_gt : pPlus - ε m < qm m := by
        have hd := hFm_deriv_quad m (pPlus - ε m) ⟨hmem, le_rfl⟩
        rw [← hqm_deriv m, ← hd] at hgt_w
        exact hsm_Fm.lt_iff_lt.mp hgt_w
      have hq_le : qm m ≤ pPlus + η' :=
        hhi_imp (qm m) (hqm_bd m) (by linarith [(abs_lt.mp hF'_near).2, min_le_right δ₁ δ₂])
      exact abs_le.mpr ⟨by linarith [hε_pos m, hη'], by linarith [hε_pos m, hη']⟩
  rw [Metric.tendsto_atTop]
  intro tol htol
  have ho := hasDerivAt_iff_isLittleO.mp hU₀_deriv
  rw [Asymptotics.isLittleO_iff] at ho
  let C_bd : ℝ := 2 * ((M : ℝ) + |pPlus| + |pMinus| + 1)
  have hC_bd : 0 < C_bd := by positivity
  let gapLo : ℝ :=
    if p₀ = pMinus then 1 else min ((p₀ - pMinus) / 8) ((p₀ - pMinus) ^ 2 / (16 * C_bd))
  let gapHi : ℝ :=
    if p₀ = pPlus then 1 else min ((pPlus - p₀) / 8) ((pPlus - p₀) ^ 2 / (16 * C_bd))
  have hgapLo : 0 < gapLo := by
    dsimp only [gapLo]; split_ifs with h
    · exact zero_lt_one
    · have hd : 0 < p₀ - pMinus := sub_pos.mpr (lt_of_le_of_ne hp₀_lo (Ne.symm h))
      positivity
  have hgapHi : 0 < gapHi := by
    dsimp only [gapHi]; split_ifs with h
    · exact zero_lt_one
    · have hd : 0 < pPlus - p₀ := sub_pos.mpr (lt_of_le_of_ne hp₀_hi h)
      positivity
  let gapMin : ℝ := min ((pPlus - pMinus) / 8) (min gapLo gapHi)
  have hgapMin : 0 < gapMin := lt_min (by positivity) (lt_min hgapLo hgapHi)
  let γ : ℝ := min (tol ^ 2 / (8 * C_bd)) gapMin
  have hγ : 0 < γ := lt_min (by positivity) hgapMin
  have ho_ev : ∀ᶠ y in 𝓝 yStar, |U₀ y - U₀ yStar - p₀ * (y - yStar)| ≤ γ * |y - yStar| := by
    filter_upwards [ho hγ] with y hy
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm p₀] using hy
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp ho_ev
  have hy_close : ∀ᶠ m in atTop, |ym m - yStar| < r₀ := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hy_lim r₀ hr₀_pos)] with m hm
    rwa [Real.dist_eq] at hm
  have hε_small : ∀ᶠ m in atTop,
      ε m < min (min gapMin (tol / 4)) (r₀ / (2 * t * (|pPlus| + |pMinus| + 1) + 1)) := by
    have h1 : 0 < min (min gapMin (tol / 4))
        (r₀ / (2 * t * (|pPlus| + |pMinus| + 1) + 1)) := by positivity
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hε_zero _ h1)] with m hm
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hε_pos m)] at hm
  have hnear_ev := hnear_endpoints (tol / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hy_close.and (hε_small.and hnear_ev))
  refine ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨hym_r₀, hε_m, hnear_m⟩ := hN m hm
  have hε_gapMin : ε m < gapMin :=
    hε_m.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_gap : ε m < (pPlus - pMinus) / 8 := hε_gapMin.trans_le (min_le_left _ _)
  have hε_tol : ε m < tol / 4 :=
    hε_m.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_r₀ : ε m < r₀ / (2 * t * (|pPlus| + |pMinus| + 1) + 1) :=
    hε_m.trans_le (min_le_right _ _)
  let pLo : ℝ := pMinus + ε m
  let pHi : ℝ := pPlus - ε m
  have hpLo_lt_Hi : pLo < pHi := by dsimp only [pLo, pHi]; linarith
  let pTilde : ℝ := min (max p₀ pLo) pHi
  have hpTilde_mem : pTilde ∈ Icc pLo pHi :=
    ⟨le_min (le_max_right p₀ pLo) hpLo_lt_Hi.le, min_le_right _ _⟩
  have hpTilde_diff : |pTilde - p₀| ≤ ε m := by
    dsimp only [pTilde, pLo, pHi]
    rw [abs_le]
    constructor
    · rcases le_total p₀ (pMinus + ε m) with h1 | h1
      · rw [max_eq_right h1, min_eq_left hpLo_lt_Hi.le]; linarith
      · rw [max_eq_left h1]
        rcases le_total p₀ (pPlus - ε m) with h2 | h2
        · rw [min_eq_left h2]; linarith [hε_pos m]
        · rw [min_eq_right h2]; linarith
    · rcases le_total p₀ (pMinus + ε m) with h1 | h1
      · rw [max_eq_right h1, min_eq_left hpLo_lt_Hi.le]; linarith
      · rw [max_eq_left h1]
        rcases le_total p₀ (pPlus - ε m) with h2 | h2
        · rw [min_eq_left h2]; linarith [hε_pos m]
        · rw [min_eq_right h2]; linarith [hε_pos m]
  have hpTilde_bd : |pTilde| ≤ |pPlus| + |pMinus| + 1 := by
    have h1 : |pTilde| - |p₀| ≤ |pTilde - p₀| := abs_sub_abs_le_abs_sub pTilde p₀
    have hp₀_abs : |p₀| ≤ |pPlus| + |pMinus| :=
      abs_le.mpr ⟨by linarith [hp₀_lo, neg_abs_le pMinus, abs_nonneg pPlus],
        by linarith [hp₀_hi, le_abs_self pPlus, abs_nonneg pMinus]⟩
    linarith [hε_le1 m]
  let wTilde : ℝ := wStar + 2 * ε m * pTilde
  let yTilde : ℝ := x - t * wTilde
  have hyTilde_sub : yTilde - yStar = -2 * ε m * t * pTilde := by
    dsimp only [yTilde, wTilde, wStar]
    have htne : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hyTilde_r₀ : |yTilde - yStar| < r₀ := by
    rw [hyTilde_sub, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos (hε_pos m), abs_of_pos ht]
    have hpos_d : 0 < 2 * t * (|pPlus| + |pMinus| + 1) + 1 := by positivity
    have hmul := (lt_div_iff₀ hpos_d).mp hε_r₀
    have h1 : 2 * ε m * t * |pTilde| ≤ ε m * (2 * t * (|pPlus| + |pMinus| + 1)) := by
      have h2 := mul_le_mul_of_nonneg_left hpTilde_bd (show 0 ≤ 2 * ε m * t by positivity)
      linarith
    nlinarith [hε_pos m]
  have hU_ym : |U₀ (ym m) - U₀ yStar - p₀ * (ym m - yStar)| ≤ γ * |ym m - yStar| :=
    hr₀ (by simpa [Real.dist_eq] using hym_r₀)
  have hU_yTilde : |U₀ yTilde - U₀ yStar - p₀ * (yTilde - yStar)| ≤ γ * |yTilde - yStar| :=
    hr₀ (by simpa [Real.dist_eq] using hyTilde_r₀)
  have hG_opt : laxOleinikFunctional (Lm m) U₀ t x (ym m) ≤
      laxOleinikFunctional (Lm m) U₀ t x yTilde := by
    have hFm_c : Continuous (Fm m) := (hFm_cd m).continuous
    have hFm_sup : Tendsto (fun p ↦ Fm m p / |p|) (cocompact ℝ) atTop :=
      tendsto_approxFlux_div_abs_atTop hF1.continuous hFsup hη_top.continuous hη_nn hη_supp hη_one
        (hε_pos m)
    have hLm_c : Continuous (Lm m) := continuous_fenchelConj1D hFm_c hFm_sup
    obtain ⟨Cm, hCm⟩ := exists_linear_le_fenchelConj1D hFm_c hFm_sup ((M : ℝ) + 1)
    have h1 := laxOleinikMinArg_mem hLm_c hU₀ hCm ht x
    have h2 := laxOleinikValue_le hU₀ hCm ht x yTilde
    rw [mem_laxOleinikArgmin_iff] at h1
    dsimp only [ym]
    linarith
  have hwTilde_eq : (x - yTilde) / t = wTilde := by
    dsimp only [yTilde]
    have htne : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hLTilde_eq : Lm m wTilde = L wStar + ε m * pTilde ^ 2 :=
    (hLm_eval m pTilde hpTilde_mem).1
  have hGTilde_upper : laxOleinikFunctional (Lm m) U₀ t x yTilde - U₀ yStar - t * L wStar ≤
      t * ε m * (pTilde ^ 2 - 2 * p₀ * pTilde) + γ * (2 * ε m * t * |pTilde|) := by
    rw [laxOleinikFunctional_apply, hwTilde_eq, hLTilde_eq]
    have h1 := (abs_le.mp hU_yTilde).2
    have h2 : |yTilde - yStar| = 2 * ε m * t * |pTilde| := by
      rw [hyTilde_sub, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_pos (hε_pos m), abs_of_pos ht]
    rw [h2, hyTilde_sub] at h1
    linarith
  let wLo : ℝ := wStar + 2 * ε m * pLo
  let wHi : ℝ := wStar + 2 * ε m * pHi
  change |qm m - p₀| < tol
  by_cases hlt_Lo : wm m < wLo
  · have hq_near := hnear_m.1 hlt_Lo
    rcases eq_or_lt_of_le hp₀_lo with rfl | hp₀_gt
    · exact hq_near.trans_lt (by linarith only [hε_tol, htol])
    · exfalso
      let s : ℝ := wLo - wm m
      have hs_pos : 0 < s := sub_pos.mpr hlt_Lo
      have hym_sub : ym m - yStar = -2 * ε m * t * pLo + t * s := by
        dsimp only [s, wLo, wm, wStar]
        have htne : t ≠ 0 := ht.ne'
        field_simp
        ring
      have hconv := add_deriv_mul_sub_le_of_convex ((hLm_c1 m).differentiable one_ne_zero)
        (hLm_conv m) wLo (wm m)
      have hLo_eval := hLm_eval m pLo ⟨le_rfl, hpLo_lt_Hi.le⟩
      rw [hLo_eval.1, hLo_eval.2] at hconv
      have hwm_sub : wm m - wLo = -s := by dsimp only [s]; ring
      rw [hwm_sub] at hconv
      have hgapLo_eq : gapLo = min ((p₀ - pMinus) / 8) ((p₀ - pMinus) ^ 2 / (16 * C_bd)) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hp₀_gt.ne'
      have hγ_le_gap : γ ≤ gapLo :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hε_le_gap : ε m ≤ gapLo :=
        hε_gapMin.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hpos_coef : 0 ≤ p₀ - pLo - γ := by
        have h1 : γ ≤ (p₀ - pMinus) / 8 := hγ_le_gap.trans (hgapLo_eq ▸ min_le_left _ _)
        have h2 : ε m ≤ (p₀ - pMinus) / 8 := hε_le_gap.trans (hgapLo_eq ▸ min_le_left _ _)
        dsimp only [pLo]
        linarith only [h1, h2, hp₀_gt]
      have hG_lower : t * ε m * (pLo ^ 2 - 2 * p₀ * pLo) - γ * (2 * ε m * t * |pLo|) ≤
          laxOleinikFunctional (Lm m) U₀ t x (ym m) - U₀ yStar - t * L wStar := by
        have hwm_def : (x - ym m) / t = wm m := rfl
        rw [laxOleinikFunctional_apply, hwm_def]
        have h1 := (abs_le.mp hU_ym).1
        have h2 : |ym m - yStar| ≤ 2 * ε m * t * |pLo| + t * s := by
          rw [hym_sub]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
              abs_of_pos (hε_pos m), abs_of_pos ht]
          · rw [abs_mul, abs_of_pos ht, abs_of_pos hs_pos]
        have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
        have h4 := mul_le_mul_of_nonneg_left hconv ht.le
        have hs_nonneg : 0 ≤ t * s * (p₀ - pLo - γ) :=
          mul_nonneg (mul_nonneg ht.le hs_pos.le) hpos_coef
        rw [hym_sub] at h1 h3
        linarith only [h1, h3, h4, hs_nonneg]
      have hsq_le : (pLo - p₀) ^ 2 ≤ (pTilde - p₀) ^ 2 + 2 * γ * (|pLo| + |pTilde|) := by
        have hcomb : t * ε m * (pLo ^ 2 - 2 * p₀ * pLo) ≤
            t * ε m * (pTilde ^ 2 - 2 * p₀ * pTilde + 2 * γ * (|pLo| + |pTilde|)) := by
          linarith only [hG_opt, hGTilde_upper, hG_lower]
        have hdiv := le_of_mul_le_mul_left hcomb (mul_pos ht (hε_pos m))
        linarith only [hdiv]
      have hε_abs : |ε m| ≤ 1 := (abs_of_pos (hε_pos m)).symm ▸ hε_le1 m
      have hpLo_bd : |pLo| ≤ |pPlus| + |pMinus| + 1 := by
        dsimp only [pLo]
        exact (abs_add_le _ _).trans
          (by linarith only [le_abs_self pMinus, abs_nonneg pPlus, hε_abs])
      have hsum_bd : 2 * γ * (|pLo| + |pTilde|) ≤ 2 * γ * C_bd := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hM_nn : (0 : ℝ) ≤ M := M.2
        dsimp only [C_bd]
        linarith only [hpLo_bd, hpTilde_bd, hM_nn]
      have hγ_bd : 2 * γ * C_bd ≤ (p₀ - pMinus) ^ 2 / 8 := by
        have h1 : γ ≤ (p₀ - pMinus) ^ 2 / (16 * C_bd) :=
          hγ_le_gap.trans (hgapLo_eq ▸ min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * C_bd by positivity)
        have heq : (p₀ - pMinus) ^ 2 / (16 * C_bd) * (2 * C_bd) = (p₀ - pMinus) ^ 2 / 8 := by
          calc (p₀ - pMinus) ^ 2 / (16 * C_bd) * (2 * C_bd)
              = ((p₀ - pMinus) ^ 2 * (2 * C_bd)) / (8 * (2 * C_bd)) := by ring
            _ = (p₀ - pMinus) ^ 2 / 8 := mul_div_mul_right _ _ (by positivity)
        linarith only [h2, heq]
      have hTilde_sq : (pTilde - p₀) ^ 2 ≤ ((p₀ - pMinus) / 8) ^ 2 := by
        have h1 : |pTilde - p₀| ≤ (p₀ - pMinus) / 8 :=
          hpTilde_diff.trans (hε_le_gap.trans (hgapLo_eq ▸ min_le_left _ _))
        rw [← sq_abs (pTilde - p₀)]
        exact sq_le_sq' (by linarith only [abs_nonneg (pTilde - p₀), h1]) h1
      have hpLo_diff : (p₀ - pMinus) / 2 ≤ |pLo - p₀| := by
        have h1 : ε m ≤ (p₀ - pMinus) / 8 := hε_le_gap.trans (hgapLo_eq ▸ min_le_left _ _)
        rw [abs_of_neg (by dsimp only [pLo]; linarith only [hp₀_gt, h1])]
        dsimp only [pLo]
        linarith only [hp₀_gt, h1]
      have hpLo_sq : ((p₀ - pMinus) / 2) ^ 2 ≤ (pLo - p₀) ^ 2 := by
        rw [← sq_abs (pLo - p₀)]
        exact sq_le_sq' (by linarith only [hp₀_gt, hpLo_diff]) hpLo_diff
      have hq8 : ((p₀ - pMinus) / 8) ^ 2 = (p₀ - pMinus) ^ 2 / 64 := by ring
      have hq2 : ((p₀ - pMinus) / 2) ^ 2 = (p₀ - pMinus) ^ 2 / 4 := by ring
      have hd_pos : 0 < (p₀ - pMinus) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp₀_gt)
      linarith only [hsq_le, hsum_bd, hγ_bd, hTilde_sq, hpLo_sq, hq8, hq2, hd_pos]
  · by_cases hgt_Hi : wHi < wm m
    · have hq_near := hnear_m.2 hgt_Hi
      rcases eq_or_lt_of_le hp₀_hi with rfl | hp₀_lt
      · exact hq_near.trans_lt (by linarith only [hε_tol, htol])
      · exfalso
        let s : ℝ := wm m - wHi
        have hs_pos : 0 < s := sub_pos.mpr hgt_Hi
        have hym_sub : ym m - yStar = -2 * ε m * t * pHi - t * s := by
          dsimp only [s, wHi, wm, wStar]
          have htne : t ≠ 0 := ht.ne'
          field_simp
          ring
        have hconv := add_deriv_mul_sub_le_of_convex ((hLm_c1 m).differentiable one_ne_zero)
          (hLm_conv m) wHi (wm m)
        have hHi_eval := hLm_eval m pHi ⟨hpLo_lt_Hi.le, le_rfl⟩
        rw [hHi_eval.1, hHi_eval.2] at hconv
        have hwm_sub : wm m - wHi = s := rfl
        rw [hwm_sub] at hconv
        have hgapHi_eq : gapHi = min ((pPlus - p₀) / 8) ((pPlus - p₀) ^ 2 / (16 * C_bd)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hp₀_lt.ne
        have hγ_le_gap : γ ≤ gapHi :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right gapLo gapHi))
        have hε_le_gap : ε m ≤ gapHi :=
          hε_gapMin.le.trans ((min_le_right _ _).trans (min_le_right gapLo gapHi))
        have hpos_coef : 0 ≤ pHi - p₀ - γ := by
          have h1 : γ ≤ (pPlus - p₀) / 8 :=
            hγ_le_gap.trans (hgapHi_eq ▸ min_le_left ((pPlus - p₀) / 8) _)
          have h2 : ε m ≤ (pPlus - p₀) / 8 :=
            hε_le_gap.trans (hgapHi_eq ▸ min_le_left ((pPlus - p₀) / 8) _)
          dsimp only [pHi]
          linarith only [h1, h2, hp₀_lt]
        have hG_lower : t * ε m * (pHi ^ 2 - 2 * p₀ * pHi) - γ * (2 * ε m * t * |pHi|) ≤
            laxOleinikFunctional (Lm m) U₀ t x (ym m) - U₀ yStar - t * L wStar := by
          have hwm_def : (x - ym m) / t = wm m := rfl
          rw [laxOleinikFunctional_apply, hwm_def]
          have h1 := (abs_le.mp hU_ym).1
          have h2 : |ym m - yStar| ≤ 2 * ε m * t * |pHi| + t * s := by
            rw [hym_sub, show -2 * ε m * t * pHi - t * s = -(2 * ε m * t * pHi + t * s) by ring,
              abs_neg]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (by positivity)]
            · rw [abs_of_pos (mul_pos ht hs_pos)]
          have h3 := mul_le_mul_of_nonneg_left h2 hγ.le
          have h4 := mul_le_mul_of_nonneg_left hconv ht.le
          have hs_nonneg : 0 ≤ t * s * (pHi - p₀ - γ) :=
            mul_nonneg (mul_nonneg ht.le hs_pos.le) hpos_coef
          rw [hym_sub] at h1 h3
          linarith only [h1, h3, h4, hs_nonneg]
        have hsq_le : (pHi - p₀) ^ 2 ≤ (pTilde - p₀) ^ 2 + 2 * γ * (|pHi| + |pTilde|) := by
          have hcomb : t * ε m * (pHi ^ 2 - 2 * p₀ * pHi) ≤
              t * ε m * (pTilde ^ 2 - 2 * p₀ * pTilde + 2 * γ * (|pHi| + |pTilde|)) := by
            linarith only [hG_opt, hGTilde_upper, hG_lower]
          have hdiv := le_of_mul_le_mul_left hcomb (mul_pos ht (hε_pos m))
          linarith only [hdiv]
        have hε_abs : |ε m| ≤ 1 := (abs_of_pos (hε_pos m)).symm ▸ hε_le1 m
        have hpHi_bd : |pHi| ≤ |pPlus| + |pMinus| + 1 := by
          dsimp only [pHi]
          exact (abs_sub _ _).trans
            (by linarith only [le_abs_self pPlus, abs_nonneg pMinus, hε_abs])
        have hsum_bd : 2 * γ * (|pHi| + |pTilde|) ≤ 2 * γ * C_bd := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hM_nn : (0 : ℝ) ≤ M := M.2
          dsimp only [C_bd]
          linarith only [hpHi_bd, hpTilde_bd, hM_nn]
        have hγ_bd : 2 * γ * C_bd ≤ (pPlus - p₀) ^ 2 / 8 := by
          have h1 : γ ≤ (pPlus - p₀) ^ 2 / (16 * C_bd) :=
            hγ_le_gap.trans (hgapHi_eq ▸ min_le_right _ _)
          have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * C_bd by positivity)
          have heq : (pPlus - p₀) ^ 2 / (16 * C_bd) * (2 * C_bd) = (pPlus - p₀) ^ 2 / 8 := by
            calc (pPlus - p₀) ^ 2 / (16 * C_bd) * (2 * C_bd)
                = ((pPlus - p₀) ^ 2 * (2 * C_bd)) / (8 * (2 * C_bd)) := by ring
              _ = (pPlus - p₀) ^ 2 / 8 := mul_div_mul_right _ _ (by positivity)
          linarith only [h2, heq]
        have hTilde_sq : (pTilde - p₀) ^ 2 ≤ ((pPlus - p₀) / 8) ^ 2 := by
          have h1 : |pTilde - p₀| ≤ (pPlus - p₀) / 8 :=
            hpTilde_diff.trans (hε_le_gap.trans (hgapHi_eq ▸ min_le_left _ _))
          rw [← sq_abs (pTilde - p₀)]
          exact sq_le_sq' (by linarith only [abs_nonneg (pTilde - p₀), h1]) h1
        have hpHi_diff : (pPlus - p₀) / 2 ≤ |pHi - p₀| := by
          have h1 : ε m ≤ (pPlus - p₀) / 8 := hε_le_gap.trans (hgapHi_eq ▸ min_le_left _ _)
          rw [abs_of_pos (by dsimp only [pHi]; linarith only [hp₀_lt, h1])]
          dsimp only [pHi]
          linarith only [hp₀_lt, h1]
        have hpHi_sq : ((pPlus - p₀) / 2) ^ 2 ≤ (pHi - p₀) ^ 2 := by
          rw [← sq_abs (pHi - p₀)]
          exact sq_le_sq' (by linarith only [hp₀_lt, hpHi_diff]) hpHi_diff
        have hq8 : ((pPlus - p₀) / 8) ^ 2 = (pPlus - p₀) ^ 2 / 64 := by ring
        have hq2 : ((pPlus - p₀) / 2) ^ 2 = (pPlus - p₀) ^ 2 / 4 := by ring
        have hd_pos : 0 < (pPlus - p₀) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp₀_lt)
        linarith only [hsq_le, hsum_bd, hγ_bd, hTilde_sq, hpHi_sq, hq8, hq2, hd_pos]
    · exact flat_mid_case_lt ht htol hC_bd hγ (min_le_left _ _) (qm m) (ym m) (wm m) (ε m)
        (L wStar) (Fm m) (Lm m) (hε_pos m) hε_tol hpLo_lt_Hi rfl rfl (hFm_c1 m) (hFm_sc m)
        (hFm_deriv_quad m) (hLm_eval m) (hqm_bd m) (hqm_deriv m) hU_ym hG_opt hGTilde_upper
        hpTilde_bd hpTilde_diff rfl hlt_Lo hgt_Hi

/-- Pointwise almost-everywhere convergence of the canonical Lax–Oleinik solutions for
`approxFlux F η ((m : ℝ) + 1)⁻¹` to `deriv (hopfLaxEvo (fenchelConj1D F) U₀ t)` at every `t > 0`.
-/
theorem tendsto_ae_laxOleinikCanonicalSol_approxFlux {F η u₀ : ℝ → ℝ}
    (hF1 : ContDiff ℝ 1 F) (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_top : ContDiff ℝ ∞ η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    (hη_even : ∀ y, η (-y) = η y)
    {M : ℝ} (hM : 0 ≤ M) (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂volume,
      Tendsto (fun m : ℕ ↦
        laxOleinikCanonicalSol (approxFlux F η ((m : ℝ) + 1)⁻¹) M u₀ t x)
        atTop
        (𝓝 (deriv (hopfLaxEvo (fenchelConj1D F) (fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s) t) x)) := by
  let L := fenchelConj1D F
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
  let U : ℝ → ℝ → ℝ := hopfLaxEvo L U₀
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ := lipschitzWith_primitive_of_ae_abs_le hM hu₀_loc hu₀_bd
  have hLc : Continuous L := continuous_fenchelConj1D hF1.continuous hFsup
  have hLsc : StrictConvexOn ℝ univ L :=
    strictConvexOn_fenchelConj1D (hF1.differentiable one_ne_zero) hFsup
  obtain ⟨C_L, hC_L⟩ := exists_linear_le_fenchelConj1D hF1.continuous hFsup (M + 1)
  have hL_bddB : BddBelow (range L) := ⟨-F 0, forall_mem_range.2 fun w ↦ by
    have h := mul_sub_le_fenchelConj1D hF1.continuous hFsup 0 w
    rw [zero_mul, zero_sub] at h
    exact h⟩
  have hUt_lip : LipschitzWith ⟨M, hM⟩ (U t) := lipschitzWith_hopfLaxEvo hU₀ hL_bddB ht.le
  have hUt_diff : ∀ᵐ x ∂volume, DifferentiableAt ℝ (U t) x :=
    hUt_lip.ae_differentiableAt_real
  have hcnt_argmin := countable_laxOleinikMinArg_ne_maxArg hLc hLsc hU₀ hC_L ht
  have hae_uniq : ∀ᵐ x ∂volume, laxOleinikMinArg L U₀ t x = laxOleinikMaxArg L U₀ t x := by
    rw [ae_iff]
    simpa [not_not] using hcnt_argmin.measure_zero volume
  let S_flat : Set ℝ := {w : ℝ | ∃ p₁ p₂ : ℝ, p₁ < p₂ ∧ deriv F p₁ = w ∧ deriv F p₂ = w}
  have hS_flat_cnt : S_flat.Countable := by
    have hsub : S_flat ⊆ range (fun q : ℚ ↦ deriv F (q : ℝ)) := by
      rintro w ⟨p₁, p₂, hlt, h1, h2⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hmono := ConvexOn.monotoneOn_deriv hFconv (fun p _ ↦ hF1.differentiable one_ne_zero p)
      have hle1 : w ≤ deriv F (q : ℝ) := h1 ▸ hmono (mem_univ p₁) (mem_univ (q : ℝ)) hq1.le
      have hle2 : deriv F (q : ℝ) ≤ w := h2 ▸ hmono (mem_univ (q : ℝ)) (mem_univ p₂) hq2.le
      exact ⟨q, le_antisymm hle2 hle1⟩
    exact (countable_range _).mono hsub
  let E_w : ℝ → Set ℝ := fun w ↦
    {x : ℝ | laxOleinikMinArg L U₀ t x = laxOleinikMaxArg L U₀ t x ∧
      (x - laxOleinikMinArg L U₀ t x) / t = w}
  let Iso_w : ℝ → Set ℝ := fun w ↦
    {x ∈ E_w w | ∃ r > 0, ∀ x' ∈ E_w w, |x' - x| < r → x' = x}
  let NonDiff_w : ℝ → Set ℝ := fun w ↦
    {x : ℝ | ¬ DifferentiableAt ℝ U₀ (x - t * w)}
  have hIso_cnt : ∀ w, (Iso_w w).Countable := by
    intro w
    have h_ex : ∀ x : Iso_w w, ∃ q : ℚ, (x : ℝ) < q ∧ (q : ℝ) < (x : ℝ) +
        (Classical.choose x.2.2) / 2 := fun x ↦
      exists_rat_btwn (by linarith [(Classical.choose_spec x.2.2).1])
    choose q_of hq_gt hq_lt using h_ex
    have hinj : Function.Injective q_of := fun x₁ x₂ heq ↦ by
      obtain ⟨hr₁, hspec₁⟩ := Classical.choose_spec x₁.2.2
      obtain ⟨hr₂, hspec₂⟩ := Classical.choose_spec x₂.2.2
      have h1_lt := hq_gt x₁
      have h1_gt := hq_lt x₁
      have h2_lt := heq ▸ hq_gt x₂
      have h2_gt := heq ▸ hq_lt x₂
      rcases le_total (x₁ : ℝ) (x₂ : ℝ) with h12 | h21
      · have hdist : |(x₂ : ℝ) - (x₁ : ℝ)| < Classical.choose x₁.2.2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr h12)]
          linarith
        exact Subtype.ext (hspec₁ (x₂ : ℝ) x₂.2.1 hdist).symm
      · have hdist : |(x₁ : ℝ) - (x₂ : ℝ)| < Classical.choose x₂.2.2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr h21)]
          linarith
        exact Subtype.ext (hspec₂ (x₁ : ℝ) x₁.2.1 hdist)
    exact (hinj.countable).to_set
  have hNonDiff_null : ∀ w, volume (NonDiff_w w) = 0 := by
    intro w
    have hU₀_nd : volume {y : ℝ | ¬ DifferentiableAt ℝ U₀ y} = 0 :=
      ae_iff.mp hU₀.ae_differentiableAt_real
    have hmp : MeasurePreserving (fun x : ℝ ↦ x - t * w) volume volume :=
      measurePreserving_sub_right volume (t * w)
    exact (hmp.measure_preimage
      (measurableSet_of_differentiableAt (𝕜 := ℝ) (f := U₀)).compl.nullMeasurableSet).trans
      hU₀_nd
  have hbad_null : volume (⋃ w ∈ S_flat, Iso_w w ∪ NonDiff_w w) = 0 :=
    (measure_biUnion_null_iff hS_flat_cnt).2 fun w _ ↦
      measure_union_null ((hIso_cnt w).measure_zero volume) (hNonDiff_null w)
  have hae_good : ∀ᵐ x ∂volume, x ∉ ⋃ w ∈ S_flat, Iso_w w ∪ NonDiff_w w := by
    have hset : {x : ℝ | ¬ x ∉ ⋃ w ∈ S_flat, Iso_w w ∪ NonDiff_w w} =
        ⋃ w ∈ S_flat, Iso_w w ∪ NonDiff_w w := by
      ext x; rw [Set.mem_ofPred_eq, not_not]
    rw [ae_iff, hset]
    exact hbad_null
  filter_upwards [hUt_diff, hae_uniq, hae_good] with x hx_diff hx_uniq hx_good
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hε_zero : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let Fm : ℕ → ℝ → ℝ := fun m ↦ approxFlux F η (ε m)
  have hFm_cd : ∀ m, ContDiff ℝ 2 (Fm m) := fun m ↦
    contDiff_two_approxFlux hF1.continuous hη_top hη_supp (hε_pos m)
  have hFm_c1 : ∀ m, ContDiff ℝ 1 (Fm m) := fun m ↦ (hFm_cd m).of_le (by norm_num)
  have hFm_sc : ∀ m, StrictConvexOn ℝ univ (Fm m) := fun m ↦
    strictConvexOn_approxFlux hF1.continuous hFconv hη_top.continuous hη_nn hη_supp (hε_pos m)
  have hFm_Top : ∀ m, Tendsto (deriv (Fm m)) atTop atTop := fun m ↦
    tendsto_deriv_approxFlux_atTop hF1.continuous hFconv hFsup hη_top hη_nn hη_supp hη_one
      (hε_pos m)
  have hFm_Bot : ∀ m, Tendsto (deriv (Fm m)) atBot atBot := fun m ↦
    tendsto_deriv_approxFlux_atBot hF1.continuous hFconv hFsup hη_top hη_nn hη_supp hη_one
      (hε_pos m)
  have hcongr_sol : (fun m : ℕ ↦ laxOleinikCanonicalSol (Fm m) M u₀ t x) =
      fun m : ℕ ↦ laxOleinikSol (fenchelConj1D (Fm m)) U₀ t x := funext fun m ↦ by
    rw [laxOleinikCanonicalSol_eq_laxOleinikSol_of_superlinear (hFm_cd m) (hFm_sc m)
      (hFm_Top m) (hFm_Bot m) hM hu₀_loc hu₀_bd ht x,
      fenchelConj1D_eq_scalarLegendre (hFm_c1 m) (hFm_sc m)
        (tendsto_approxFlux_div_abs_atTop hF1.continuous hFsup hη_top.continuous hη_nn hη_supp
          hη_one (hε_pos m))]
  rw [hcongr_sol]
  let yStar : ℝ := laxOleinikMinArg L U₀ t x
  let wStar : ℝ := (x - yStar) / t
  let p₀ : ℝ := deriv (U t) x
  have hyStar_mem : yStar ∈ laxOleinikArgmin L U₀ t x :=
    laxOleinikMinArg_mem hLc hU₀ hC_L ht x
  have hp₀_deriv : deriv F p₀ = wStar :=
    deriv_flux_deriv_hopfLaxEvo hF1 hFconv hFsup hU₀ ht hx_diff hyStar_mem
  have hy_lim : Tendsto (fun m : ℕ ↦ laxOleinikMinArg (fenchelConj1D (Fm m)) U₀ t x)
      atTop (𝓝 yStar) :=
    tendsto_argmin_approxFlux hF1.continuous hFsup hη_top hη_nn hη_supp hη_one hU₀ ht hx_uniq
  by_cases hw_flat : wStar ∈ S_flat
  · obtain ⟨p₁, p₂, hp12_lt, hp₁_d, hp₂_d⟩ := hw_flat
    have hnot_mem : x ∉ Iso_w wStar ∪ NonDiff_w wStar := fun hm ↦
      hx_good (mem_biUnion ⟨p₁, p₂, hp12_lt, hp₁_d, hp₂_d⟩ hm)
    have hx_Ew : x ∈ E_w wStar := ⟨hx_uniq, rfl⟩
    have hx_not_iso : ¬ ∃ r > 0, ∀ x' ∈ E_w wStar, |x' - x| < r → x' = x := fun hr ↦
      hnot_mem (Or.inl ⟨hx_Ew, hr⟩)
    have hyStar_eq : yStar = x - t * wStar := by
      dsimp only [wStar]
      have htne : t ≠ 0 := ht.ne'
      field_simp
      ring
    have hU₀_diff : DifferentiableAt ℝ U₀ yStar := by
      rw [hyStar_eq]
      by_contra hnd
      exact hnot_mem (Or.inr hnd)
    have hex_seq : ∀ k : ℕ, ∃ x' ∈ E_w wStar, |x' - x| < ((k : ℝ) + 1)⁻¹ ∧ x' ≠ x := by
      intro k
      push Not at hx_not_iso
      obtain ⟨x', hx'_Ew, hx'_lt, hx'_ne⟩ := hx_not_iso ((k : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨x', hx'_Ew, hx'_lt, hx'_ne⟩
    choose xSeq hxSeq_Ew hxSeq_lt hxSeq_ne using hex_seq
    have hxSeq_lim : Tendsto xSeq atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : ((k : ℝ) + 1)⁻¹ < δ := by
        rw [inv_lt_comm₀ (by positivity) hδ]
        exact hN.trans_le (by exact_mod_cast (Nat.le_succ N).trans (Nat.succ_le_succ hk))
      exact (hxSeq_lt k).trans h1
    have hySeq_lim : Tendsto (fun k ↦ xSeq k - t * wStar) atTop (𝓝 yStar) := by
      rw [hyStar_eq]
      exact hxSeq_lim.sub tendsto_const_nhds
    have hU_val : ∀ x' ∈ E_w wStar, U t x' = U₀ (x' - t * wStar) + t * L wStar := fun x' hx' ↦ by
      let y' := laxOleinikMinArg L U₀ t x'
      have hy'_mem : U₀ y' + t * L ((x' - y') / t) = laxOleinikValue L U₀ t x' :=
        laxOleinikMinArg_mem hLc hU₀ hC_L ht x'
      have hsub : (x' - y') / t = wStar := hx'.2
      have hy'_eq : y' = x' - t * wStar := by
        have htne : t ≠ 0 := ht.ne'
        field_simp at hsub ⊢
        linarith
      rw [hsub, hy'_eq] at hy'_mem
      dsimp only [U]
      rw [hopfLaxEvo_of_pos ht, ← laxOleinikValue_eq_hopfLax, hy'_mem]
    have hslope_U : Tendsto (fun k ↦ (U t (xSeq k) - U t x) / (xSeq k - x)) atTop (𝓝 p₀) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hx_diff.hasDerivAt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxSeq_lim
          (Eventually.of_forall hxSeq_ne))
      simpa [Function.comp_def, slope_def_field] using h1
    have hslope_U₀ : Tendsto (fun k ↦
        (U₀ (xSeq k - t * wStar) - U₀ yStar) / ((xSeq k - t * wStar) - yStar))
        atTop (𝓝 (deriv U₀ yStar)) := by
      have hne : ∀ k, xSeq k - t * wStar ≠ yStar := fun k heq ↦
        hxSeq_ne k (by linarith [hyStar_eq])
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hU₀_diff.hasDerivAt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hySeq_lim
          (Eventually.of_forall hne))
      simpa [Function.comp_def, slope_def_field] using h1
    have hslope_eq : (fun k ↦ (U t (xSeq k) - U t x) / (xSeq k - x)) =
        fun k ↦ (U₀ (xSeq k - t * wStar) - U₀ yStar) / ((xSeq k - t * wStar) - yStar) := by
      ext k
      rw [hU_val (xSeq k) (hxSeq_Ew k), hU_val x hx_Ew, hyStar_eq]
      ring
    have hp₀_eq_U₀ : p₀ = deriv U₀ yStar :=
      tendsto_nhds_unique (hslope_eq ▸ hslope_U) hslope_U₀
    have hU₀_hasDeriv : HasDerivAt U₀ p₀ yStar := hp₀_eq_U₀ ▸ hU₀_diff.hasDerivAt
    exact tendsto_laxOleinikSol_approxFlux_of_mem_flat hF1 hFconv hFsup hη_top hη_nn hη_supp
      hη_one hη_even hU₀ ht hp₀_deriv hU₀_hasDeriv hp12_lt hp₁_d hp₂_d hy_lim
  · let Lm : ℕ → ℝ → ℝ := fun m ↦ fenchelConj1D (Fm m)
    let qm : ℕ → ℝ := fun m ↦ laxOleinikSol (Lm m) U₀ t x
    let wm : ℕ → ℝ := fun m ↦ (x - laxOleinikMinArg (Lm m) U₀ t x) / t
    have hLm_eq : ∀ m, Lm m = scalarLegendre (Fm m) := fun m ↦
      fenchelConj1D_eq_scalarLegendre (hFm_c1 m) (hFm_sc m)
        (tendsto_approxFlux_div_abs_atTop hF1.continuous hFsup hη_top.continuous hη_nn hη_supp
          hη_one (hε_pos m))
    have hqm_mem : ∀ m, qm m ∈ Icc (-M) M := fun m ↦ by
      obtain ⟨Cm, hCm⟩ := exists_linear_le_scalarLegendre (hFm_c1 m) (hFm_sc m) (hFm_Top m)
        (hFm_Bot m) (M + 1)
      have hLm1 : ContDiff ℝ 1 (scalarLegendre (Fm m)) :=
        contDiff_scalarLegendre (hFm_c1 m) (hFm_sc m) (hFm_Top m) (hFm_Bot m)
      have hL : Lm m = scalarLegendre (Fm m) := hLm_eq m
      dsimp only [qm]
      rw [hL]
      exact abs_le.mp (abs_laxOleinikSol_le hLm1 hU₀ hCm ht x)
    have hqm_deriv : ∀ m, deriv (Fm m) (qm m) = wm m := fun m ↦ by
      have hL : Lm m = scalarLegendre (Fm m) := hLm_eq m
      dsimp only [qm, wm]
      rw [hL]
      exact deriv_flux_laxOleinikSol (hFm_c1 m) (hFm_sc m) (hFm_Top m) (hFm_Bot m) t x
    have hwm_lim : Tendsto wm atTop (𝓝 wStar) := by
      dsimp only [wm, wStar]
      exact (tendsto_const_nhds.sub hy_lim).div_const t
    have hF'_unif : TendstoUniformlyOn (fun ε p ↦ deriv (approxFlux F η ε) p) (deriv F)
        (𝓝[>] 0) (Icc (-M) M) :=
      tendstoUniformlyOn_deriv_approxFlux hF1 (hη_top.of_le (by simp)) hη_nn hη_supp hη_one M
    have hε_nhds : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_zero
        (Eventually.of_forall hε_pos)
    refine tendsto_of_mem_Icc_of_subseq_eq hqm_mem fun ψ q hψ_mono hq_lim ↦ ?_
    have hunif_seq : TendstoUniformlyOn (fun k p ↦ deriv (Fm (ψ k)) p) (deriv F)
        atTop (Icc (-M) M) :=
      hF'_unif.seq_tendstoUniformlyOn (fun k ↦ ε (ψ k))
        (hε_nhds.comp hψ_mono.tendsto_atTop)
    have hF'q_lim : Tendsto (fun k ↦ deriv (Fm (ψ k)) (qm (ψ k))) atTop (𝓝 (deriv F q)) :=
      tendsto_of_tendstoUniformlyOn hunif_seq (fun k ↦ hqm_mem (ψ k)) hq_lim
        (hF1.continuous_deriv le_rfl).continuousAt
    have hF'q_lim' : Tendsto (fun k ↦ deriv (Fm (ψ k)) (qm (ψ k))) atTop (𝓝 wStar) := by
      simp_rw [hqm_deriv]
      exact hwm_lim.comp hψ_mono.tendsto_atTop
    have hF'q_eq : deriv F q = wStar := tendsto_nhds_unique hF'q_lim hF'q_lim'
    rcases lt_trichotomy q p₀ with hlt | rfl | hgt
    · exact False.elim (hw_flat ⟨q, p₀, hlt, hF'q_eq, hp₀_deriv⟩)
    · rfl
    · exact False.elim (hw_flat ⟨p₀, q, hgt, hp₀_deriv, hF'q_eq⟩)

/-- Strong $L^1_{\mathrm{loc}}(\mathbb{R})$ convergence of the canonical Lax–Oleinik solutions for
`approxFlux F η ((m : ℝ) + 1)⁻¹` to the piecewise Hopf–Lax derivative profile at every `t ≥ 0`
and every compact `K ⊆ ℝ`. -/
theorem tendsto_integral_laxOleinikCanonicalSol_approxFlux {F η u₀ : ℝ → ℝ}
    (hF1 : ContDiff ℝ 1 F) (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_top : ContDiff ℝ ∞ η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    (hη_even : ∀ y, η (-y) = η y)
    {M : ℝ} (hM : 0 ≤ M) (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) {K : Set ℝ} (hK : IsCompact K)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ ↦ ∫ x in K,
      |laxOleinikCanonicalSol (approxFlux F η ((m : ℝ) + 1)⁻¹) M u₀ t x -
        (if t ≤ 0 then u₀ x else
          deriv (hopfLaxEvo (fenchelConj1D F) (fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s) t) x)|)
      atTop (𝓝 0) := by
  let L := fenchelConj1D F
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
  let u : ℝ → ℝ → ℝ := fun s x ↦ if s ≤ 0 then u₀ x else deriv (hopfLaxEvo L U₀ s) x
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
    let Fm : ℕ → ℝ → ℝ := fun m ↦ approxFlux F η (ε m)
    let um : ℕ → ℝ → ℝ → ℝ := fun m ↦ laxOleinikCanonicalSol (Fm m) M u₀
    have hFm_cd : ∀ m, ContDiff ℝ 2 (Fm m) := fun m ↦
      contDiff_two_approxFlux hF1.continuous hη_top hη_supp (hε_pos m)
    have hFm_sc : ∀ m, StrictConvexOn ℝ univ (Fm m) := fun m ↦
      strictConvexOn_approxFlux hF1.continuous hFconv hη_top.continuous hη_nn hη_supp (hε_pos m)
    have hae_lim := tendsto_ae_laxOleinikCanonicalSol_approxFlux hF1 hFconv hFsup hη_top hη_nn
      hη_supp hη_one hη_even hM hu₀_loc hu₀_bd ht_pos
    have hu_aem : AEStronglyMeasurable (u t) (volume.restrict K) := by
      have hcongr : u t = fun x ↦ deriv (hopfLaxEvo L U₀ t) x :=
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht_pos (not_lt.mpr h)
      rw [hcongr]
      exact (measurable_deriv (hopfLaxEvo L U₀ t)).aestronglyMeasurable
    have hum_aem : ∀ m, AEStronglyMeasurable (um m t) (volume.restrict K) := fun m ↦
      ((isKruzkovEntropySolution1D_laxOleinik (hFm_cd m) (hFm_sc m) hM hu₀_loc
        hu₀_bd).locallyIntegrable ht_pos.le).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
    have hu_bd : ∀ᵐ x ∂volume.restrict K, |u t x| ≤ M := by
      have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ :=
        lipschitzWith_primitive_of_ae_abs_le hM hu₀_loc hu₀_bd
      have hL_bddB : BddBelow (range L) := ⟨-F 0, forall_mem_range.2 fun w ↦ by
        have h := mul_sub_le_fenchelConj1D hF1.continuous hFsup 0 w
        rw [zero_mul, zero_sub] at h
        exact h⟩
      have hUt_lip : LipschitzWith ⟨M, hM⟩ (hopfLaxEvo L U₀ t) :=
        lipschitzWith_hopfLaxEvo hU₀ hL_bddB ht_pos.le
      refine Eventually.of_forall fun x ↦ ?_
      dsimp only [u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ht_pos (not_lt.mpr h)]
      have hnorm : ‖deriv (hopfLaxEvo L U₀ t) x‖ ≤ M :=
        norm_deriv_le_of_lipschitz (x₀ := x) hUt_lip
      rwa [Real.norm_eq_abs] at hnorm
    have hum_bd : ∀ m, ∀ᵐ x ∂volume.restrict K, |um m t x| ≤ M := fun m ↦
      Eventually.of_forall fun x ↦
        abs_laxOleinikCanonicalSol_le (hFm_cd m) (hFm_sc m) hM hu₀_loc hu₀_bd ht_pos x
    suffices h : Tendsto (fun m : ℕ ↦ ∫ x in K, |um m t x - u t x|) atTop
        (𝓝 (∫ _ in K, (0 : ℝ))) by
      simpa using h
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M) ?_
      (integrableOn_const hK.measure_lt_top.ne) ?_ ?_
    · exact fun m ↦ ((hum_aem m).sub hu_aem).norm
    · intro m
      filter_upwards [hum_bd m, hu_bd] with x h1 h2
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith)
    · filter_upwards [ae_restrict_of_ae hae_lim] with x hx
      have h1 : Tendsto (fun m ↦ um m t x) atTop (𝓝 (u t x)) := by
        simpa [u, not_le.mpr ht_pos] using hx
      simpa [sub_self] using (h1.sub (tendsto_const_nhds (x := u t x))).abs

end PointwiseAndL1LocConvergence

end TauCeti.PDE
