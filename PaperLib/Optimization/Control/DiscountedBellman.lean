/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.ViscosityBellman
public import PaperLib.Topology.Semicontinuity.Envelope
public import PaperLib.Topology.Semicontinuity.HalfRelaxedLimit

import PaperLib.Analysis.Viscosity.Semijet
import TauCeti.Analysis.Calculus.Gradient

/-!
# Barles–Souganidis Stability and Perron's Method for Viscosity Solutions

Viscosity stability and Perron existence and uniqueness theory on real Hilbert spaces
(infinite-horizon discounted optimal control HJB theory lives in
`PaperLib.Optimization.Control.DiscountedOptimalControl`):

* **Sec. 1 (Barles–Souganidis half-relaxed limits & stability)**: stability of
  `upperHalfRelaxedLimit` and `lowerHalfRelaxedLimit` for viscosity sub- and supersolutions along
  countably generated nontrivial filters, and locally uniform convergence via
  `Optimization.comparison_bounded_semicontinuous`.
* **Sec. 2 (Perron's existence & uniqueness)**: `Optimization.perronAdmissible`,
  `Optimization.perronEnvelope`, subsolution invariance, bump-argument supersolution theorem on the
  lower semicontinuous envelope, and Dirichlet existence and uniqueness on bounded open domains.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Optimization

/-! ### Section 1: Barles–Souganidis Half-Relaxed Limits & Stability -/

section BarlesSouganidis

private lemma upperSemicontinuousOn_upperHalfRelaxedLimit_of_bdd {ι X : Type*}
    [TopologicalSpace X] {l : Filter ι} [l.NeBot] {s : Set X} {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l s v) :
    UpperSemicontinuousOn (upperHalfRelaxedLimit l v) s := by
  intro x hx b hb
  have hev := eventually_lt_of_upperHalfRelaxedLimit_lt hv hx
    (show upperHalfRelaxedLimit l v x < (upperHalfRelaxedLimit l v x + b) / 2 by linarith)
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨p, hp, q, hq, hpq⟩ := hev
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hq
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU_open.mem_nhds hxU] with y hyU hys
  have hle : upperHalfRelaxedLimit l v y ≤ (upperHalfRelaxedLimit l v x + b) / 2 := by
    refine upperHalfRelaxedLimit_le_of_eventually_le hv hys ?_
    filter_upwards [Filter.prod_mem_prod hp (hU_open.mem_nhds hyU)] with z hz
    exact le_of_lt (hpq hz.1 (hU_sub hz.2))
  linarith

private lemma lowerSemicontinuousOn_lowerHalfRelaxedLimit_of_bdd {ι X : Type*}
    [TopologicalSpace X] {l : Filter ι} [l.NeBot] {s : Set X} {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l s v) :
    LowerSemicontinuousOn (lowerHalfRelaxedLimit l v) s := by
  rw [← upperSemicontinuousOn_neg_iff]
  intro x hx b hb
  have heq : EqOn (upperHalfRelaxedLimit l (fun i y ↦ -v i y))
      (fun y ↦ -lowerHalfRelaxedLimit l v y) s := fun y hy ↦ upperHalfRelaxedLimit_neg hv hy
  have h1 := upperSemicontinuousOn_upperHalfRelaxedLimit_of_bdd hv.neg x hx b
    (by change upperHalfRelaxedLimit l (fun i y ↦ -v i y) x < b; rw [heq hx]; exact hb)
  rw [eventually_nhdsWithin_iff] at h1 ⊢
  filter_upwards [h1] with y hy hys
  change -lowerHalfRelaxedLimit l v y < b
  rw [← show upperHalfRelaxedLimit l (fun i y ↦ -v i y) y = -lowerHalfRelaxedLimit l v y from
    heq hys]
  exact hy hys

private lemma continuous_hessianOperator_of_contDiff_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hφ : ContDiff ℝ ⊤ φ) :
    Continuous (TauCeti.hessianOperator φ) := by
  have heq : TauCeti.hessianOperator φ = fderiv ℝ (∇ φ) :=
    funext fun x ↦ (TauCeti.fderiv_gradient φ x).symm
  rw [heq]
  exact (hφ.gradient_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuous_fderiv one_ne_zero

private lemma gradient_add_const_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → ℝ} {c : ℝ} {x : H} (hφ : DifferentiableAt ℝ φ x) :
    ∇ (fun y ↦ φ y + c) x = ∇ φ x := by
  rw [gradient, gradient, (hφ.hasFDerivAt.add_const c).fderiv]

private lemma hessianOperator_add_const_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {c : ℝ} {x : H}
    (hφ : ContDiff ℝ ⊤ φ) :
    TauCeti.hessianOperator (fun y ↦ φ y + c) x = TauCeti.hessianOperator φ x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (fun y ↦ φ y + c) = ∇ φ from
      funext fun y ↦ gradient_add_const_eq (hφ.differentiable (by simp) y)]

private lemma upperSemicontinuousOn_sub_continuous {H : Type*} [TopologicalSpace H]
    {w φ : H → ℝ} {K : Set H} (hw : UpperSemicontinuousOn w K) (hφ : Continuous φ) :
    UpperSemicontinuousOn (fun y ↦ w y - φ y) K := by
  intro y hy c hc
  have h1 := hw y hy (w y + (c - (w y - φ y)) / 2) (by linarith)
  have h2 := hφ.continuousAt.eventually
    (Ioi_mem_nhds (by linarith : φ y - (c - (w y - φ y)) / 2 < φ y))
  filter_upwards [h1, nhdsWithin_le_nhds h2] with z hz1 hz2
  linarith

private lemma lowerSemicontinuousOn_sub_continuous {H : Type*} [TopologicalSpace H]
    {w φ : H → ℝ} {K : Set H} (hw : LowerSemicontinuousOn w K) (hφ : Continuous φ) :
    LowerSemicontinuousOn (fun y ↦ w y - φ y) K := by
  rw [← upperSemicontinuousOn_neg_iff]
  have heq : (fun y ↦ -(w y - φ y)) = (fun y ↦ -w y - -φ y) := by ext y; ring
  change UpperSemicontinuousOn (fun y ↦ -(w y - φ y)) K
  rw [heq]
  exact upperSemicontinuousOn_sub_continuous (upperSemicontinuousOn_neg_iff.mpr hw) hφ.neg

private lemma tendsto_eval_of_tendstoLocallyUniformlyOn {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter ι} {Ω : Set H} (hΩ : IsOpen Ω)
    {F : ι → H → ℝ → H → (H →L[ℝ] H) → ℝ} {Flim : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hFlim_cont : Continuous
      (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_conv : TendstoLocallyUniformlyOn
      (fun i (q : H × ℝ × H × (H →L[ℝ] H)) ↦ F i q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2) l (Ω ×ˢ Set.univ))
    {iSeq : ℕ → ι} (hi : Tendsto iSeq atTop l)
    {qSeq : ℕ → H × ℝ × H × (H →L[ℝ] H)} {q₀ : H × ℝ × H × (H →L[ℝ] H)}
    (hq₀ : q₀.1 ∈ Ω) (hq : Tendsto qSeq atTop (𝓝 q₀)) :
    Tendsto (fun k ↦ F (iSeq k) (qSeq k).1 (qSeq k).2.1 (qSeq k).2.2.1 (qSeq k).2.2.2)
      atTop (𝓝 (Flim q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hmem : q₀ ∈ Ω ×ˢ (Set.univ : Set (ℝ × H × (H →L[ℝ] H))) := ⟨hq₀, mem_univ _⟩
  obtain ⟨t, ht_nhds, ht_ev⟩ :=
    (Metric.tendstoLocallyUniformlyOn_iff.mp hF_conv) (ε / 2) (half_pos hε) q₀ hmem
  rw [nhdsWithin_eq_nhds.mpr ((hΩ.prod isOpen_univ).mem_nhds hmem)] at ht_nhds
  have hcont_at : ∀ᶠ q in 𝓝 q₀,
      |Flim q.1 q.2.1 q.2.2.1 q.2.2.2 - Flim q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2| < ε / 2 :=
    Metric.tendsto_nhds.mp hFlim_cont.continuousAt.tendsto (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hi.eventually ht_ev).and ((hq.eventually ht_nhds).and (hq.eventually hcont_at)))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hF_bd, hq_t, hq_c⟩ := hN k hk
  have h1 : |Flim (qSeq k).1 (qSeq k).2.1 (qSeq k).2.2.1 (qSeq k).2.2.2 -
      F (iSeq k) (qSeq k).1 (qSeq k).2.1 (qSeq k).2.2.1 (qSeq k).2.2.2| < ε / 2 := by
    simpa [Real.dist_eq] using hF_bd (qSeq k) hq_t
  rw [Real.dist_eq]; rw [abs_lt] at h1 hq_c ⊢; constructor <;> linarith

private lemma subsolution_at_point_of_approx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Ω : Set H} (hΩ : IsOpen Ω)
    {F : ℕ → H → ℝ → H → (H →L[ℝ] H) → ℝ} {Flim : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hFlim_cont : Continuous
      (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_conv : TendstoLocallyUniformlyOn
      (fun k (q : H × ℝ × H × (H →L[ℝ] H)) ↦ F k q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2) atTop (Ω ×ˢ Set.univ))
    {W : H → ℝ} {x₀ : H} (hx₀ : x₀ ∈ Ω) {φ : H → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    (ht : TauCeti.PDE.StrictTouchesFromAboveOn Ω W φ x₀)
    {w : ℕ → H → ℝ} {zSeq : ℕ → H} (hz_lim : Tendsto zSeq atTop (𝓝 x₀))
    (hwz_lim : Tendsto (fun k ↦ w k (zSeq k)) atTop (𝓝 (W x₀)))
    (hw_usc : ∀ k, UpperSemicontinuousOn (w k) Ω)
    (hw_sub : ∀ k, IsViscositySubsolution (F k) Ω (w k))
    (hlimsup : ∀ {y : H}, y ∈ Ω → ∀ {pSeq : ℕ → H} {ψ : ℕ → ℕ},
      StrictMono ψ → (∀ k, pSeq k ∈ Ω) → Tendsto pSeq atTop (𝓝 y) →
      ∀ δ > 0, ∀ᶠ k in atTop, w (ψ k) (pSeq k) < W y + δ) :
    Flim x₀ (W x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0 := by
  rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at ht
  rcases ht with ⟨_, heq, hlt⟩
  rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)] at hlt
  have hcomb0 : ∀ᶠ y in 𝓝 x₀, y ∈ Ω ∧ (y ≠ x₀ → W y < φ y) :=
    (show ∀ᶠ y in 𝓝 x₀, y ∈ Ω from hΩ.mem_nhds hx₀).and hlt
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp hcomb0
  set r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  set K : Set H := closedBall x₀ r
  have hK_cpct : IsCompact K := isCompact_closedBall x₀ r
  have hK_Ω : K ⊆ Ω := fun y hy ↦ (hr₀_sub (lt_of_le_of_lt hy (half_lt_self hr₀_pos))).1
  have hK_strict : ∀ y ∈ K, y ≠ x₀ → W y < φ y := fun y hy hne ↦
    (hr₀_sub (lt_of_le_of_lt hy (half_lt_self hr₀_pos))).2 hne
  have hstep : ∀ k : ℕ, ∃ y ∈ K, IsMaxOn (fun y ↦ w k y - φ y) K y := fun k ↦
    (upperSemicontinuousOn_sub_continuous ((hw_usc k).mono hK_Ω)
      hφ.continuous).exists_isMaxOn ⟨x₀, mem_closedBall_self hr_pos.le⟩ hK_cpct
  choose ySeq hy_K hy_max using hstep
  obtain ⟨y_star, hy_star_K, ψ, hψ_mono, hyψ⟩ := hK_cpct.tendsto_subseq hy_K
  have hyψ' : Tendsto (fun k ↦ ySeq (ψ k)) atTop (𝓝 y_star) := hyψ
  have hz_K : ∀ᶠ k in atTop, zSeq (ψ k) ∈ K :=
    (hz_lim.comp hψ_mono.tendsto_atTop).eventually (closedBall_mem_nhds x₀ hr_pos)
  have hzφ_lim : Tendsto (fun k ↦ φ (zSeq (ψ k))) atTop (𝓝 (φ x₀)) :=
    (hφ.continuous.tendsto x₀).comp (hz_lim.comp hψ_mono.tendsto_atTop)
  have hwz_sub : Tendsto (fun k ↦ w (ψ k) (zSeq (ψ k))) atTop (𝓝 (W x₀)) :=
    hwz_lim.comp hψ_mono.tendsto_atTop
  have hy_star_eq : y_star = x₀ := by
    by_contra hne
    set δ : ℝ := φ y_star - W y_star
    have hδ : 0 < δ := sub_pos.mpr (hK_strict y_star hy_star_K hne)
    have hev_u := hlimsup (hK_Ω hy_star_K) hψ_mono (fun k ↦ hK_Ω (hy_K (ψ k))) hyψ' (δ / 4)
      (by positivity)
    have hev_φ := (hyψ'.eventually (Metric.tendsto_nhds.mp
      (hφ.continuous.tendsto y_star) (δ / 4) (by positivity))).and
      ((Metric.tendsto_atTop.mp hwz_sub (δ / 8) (by positivity) |> eventually_atTop.mpr).and
        (Metric.tendsto_atTop.mp hzφ_lim (δ / 8) (by positivity) |> eventually_atTop.mpr))
    obtain ⟨k, hku, hzk, hkφ, hkz1, hkz2⟩ := (hev_u.and (hz_K.and hev_φ)).exists
    have hmax : w (ψ k) (zSeq (ψ k)) - φ (zSeq (ψ k)) ≤
        w (ψ k) (ySeq (ψ k)) - φ (ySeq (ψ k)) := hy_max (ψ k) hzk
    rw [Real.dist_eq] at hkφ hkz1 hkz2
    linarith [(abs_lt.mp hkφ).1, (abs_lt.mp hkφ).2, (abs_lt.mp hkz1).1, (abs_lt.mp hkz1).2,
      (abs_lt.mp hkz2).1, (abs_lt.mp hkz2).2]
  rw [hy_star_eq] at hyψ'
  have hwy_lim : Tendsto (fun k ↦ w (ψ k) (ySeq (ψ k))) atTop (𝓝 (W x₀)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hev_u := hlimsup hx₀ hψ_mono (fun k ↦ hK_Ω (hy_K (ψ k))) hyψ' ε hε
    have hev_φ := (hyψ'.eventually (Metric.tendsto_nhds.mp
      (hφ.continuous.tendsto x₀) (ε / 3) (by positivity))).and
      ((Metric.tendsto_atTop.mp hwz_sub (ε / 3) (by positivity) |> eventually_atTop.mpr).and
        (Metric.tendsto_atTop.mp hzφ_lim (ε / 3) (by positivity) |> eventually_atTop.mpr))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev_u.and (hz_K.and hev_φ))
    refine ⟨N₁, fun k hk ↦ ?_⟩
    obtain ⟨hku, hzk, hkφ, hkz1, hkz2⟩ := hN₁ k hk
    have hmax : w (ψ k) (zSeq (ψ k)) - φ (zSeq (ψ k)) ≤
        w (ψ k) (ySeq (ψ k)) - φ (ySeq (ψ k)) := hy_max (ψ k) hzk
    rw [Real.dist_eq] at hkφ hkz1 hkz2 ⊢
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hkφ).1, (abs_lt.mp hkφ).2,
      (abs_lt.mp hkz1).1, (abs_lt.mp hkz2).2], by linarith⟩
  have hy_ball : ∀ᶠ k in atTop, ySeq (ψ k) ∈ ball x₀ r :=
    hyψ'.eventually (ball_mem_nhds x₀ hr_pos)
  have hineq : ∀ᶠ k in atTop, F (ψ k) (ySeq (ψ k)) (w (ψ k) (ySeq (ψ k)))
      (∇ φ (ySeq (ψ k))) (TauCeti.hessianOperator φ (ySeq (ψ k))) ≤ 0 := by
    filter_upwards [hy_ball] with k hball
    have hyΩ : ySeq (ψ k) ∈ Ω := hK_Ω (ball_subset_closedBall hball)
    set c : ℝ := w (ψ k) (ySeq (ψ k)) - φ (ySeq (ψ k))
    have htouch : TauCeti.PDE.TouchesFromAboveOn Ω (w (ψ k))
        (fun y ↦ φ y + c) (ySeq (ψ k)) := by
      refine TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hyΩ, by dsimp only [c]; ring, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hball)] with z hz
      have hmz : w (ψ k) z - φ z ≤ w (ψ k) (ySeq (ψ k)) - φ (ySeq (ψ k)) :=
        hy_max (ψ k) (ball_subset_closedBall hz)
      dsimp only [c]; linarith
    have hres := (isViscositySubsolution_iff.mp (hw_sub (ψ k))) (ySeq (ψ k)) hyΩ _
      ((hφ.contDiffAt.of_le (by simp)).add contDiffAt_const) htouch
    rwa [gradient_add_const_eq (hφ.differentiable (by simp) _),
      hessianOperator_add_const_eq hφ] at hres
  let qSeq : ℕ → H × ℝ × H × (H →L[ℝ] H) := fun k ↦
    (ySeq (ψ k), w (ψ k) (ySeq (ψ k)), ∇ φ (ySeq (ψ k)),
      TauCeti.hessianOperator φ (ySeq (ψ k)))
  have hq_lim : Tendsto qSeq atTop
      (𝓝 (x₀, W x₀, ∇ φ x₀, TauCeti.hessianOperator φ x₀)) := by
    rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
    exact hyψ'.prodMk (hwy_lim.prodMk
      (((hφ.continuous_gradient (by simp)).tendsto x₀).comp hyψ' |>.prodMk
        (((continuous_hessianOperator_of_contDiff_top hφ).tendsto x₀).comp hyψ')))
  exact le_of_tendsto (tendsto_eval_of_tendstoLocallyUniformlyOn hΩ hFlim_cont hF_conv
    hψ_mono.tendsto_atTop hx₀ hq_lim) hineq

/-- **Barles–Souganidis stability for viscosity subsolutions**: along a countably generated
nontrivial filter `l`, if `u` is locally bounded on open `Ω` along `l`, each `u i` is eventually
upper semicontinuous and a viscosity subsolution of `F i = 0` on `Ω`, and `F i` converges locally
uniformly on `Ω × ℝ × H × (H →L[ℝ] H)` to continuous `Flim`, then `upperHalfRelaxedLimit l u`
is a viscosity subsolution of `Flim = 0` on `Ω`. -/
theorem isViscositySubsolution_upperHalfRelaxedLimit
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {Ω : Set H} (hΩ : IsOpen Ω)
    {F : ι → H → ℝ → H → (H →L[ℝ] H) → ℝ} {Flim : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hFlim_cont : Continuous
      (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_conv : TendstoLocallyUniformlyOn
      (fun i (q : H × ℝ × H × (H →L[ℝ] H)) ↦ F i q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2) l (Ω ×ˢ Set.univ))
    {u : ι → H → ℝ} (hu_bdd : IsLocallyBoundedAlong l Ω u)
    (hu_usc : ∀ᶠ i in l, UpperSemicontinuousOn (u i) Ω)
    (hu_sub : ∀ᶠ i in l, IsViscositySubsolution (F i) Ω (u i)) :
    IsViscositySubsolution Flim Ω (upperHalfRelaxedLimit l u) := by
  refine ((tfae_isViscositySubsolution hFlim_cont).out 1 2).mpr fun x₀ hx₀ φ hφ ht ↦ ?_
  obtain ⟨iSeq, zSeq, hi_lim, hz_lim, hu_lim⟩ :=
    exists_tendsto_of_upperHalfRelaxedLimit hu_bdd hx₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hi_lim.eventually (hu_usc.and hu_sub))
  have hF_shift : TendstoLocallyUniformlyOn
      (fun k (q : H × ℝ × H × (H →L[ℝ] H)) ↦ F (iSeq (k + N₀)) q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2) atTop (Ω ×ˢ Set.univ) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hF_conv ⊢
    intro ε hε q hq
    obtain ⟨t, ht, hev⟩ := hF_conv ε hε q hq
    exact ⟨t, ht, (hi_lim.comp (tendsto_add_atTop_nat N₀)).eventually hev⟩
  refine subsolution_at_point_of_approx hΩ hFlim_cont hF_shift hx₀ hφ ht
    (hz_lim.comp (tendsto_add_atTop_nat N₀)) (hu_lim.comp (tendsto_add_atTop_nat N₀))
    (fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1)
    (fun k ↦ (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2)
    fun {y} hy {pSeq} {ψ} hψ_mono _ hp_lim δ hδ ↦ ?_
  have hi_sub : Tendsto (fun k ↦ iSeq (ψ k + N₀)) atTop l :=
    (hi_lim.comp (tendsto_add_atTop_nat N₀)).comp hψ_mono.tendsto_atTop
  exact (hi_sub.prodMk hp_lim).eventually
    (eventually_lt_of_upperHalfRelaxedLimit_lt hu_bdd hy (by linarith))

/-- **Barles–Souganidis stability for viscosity supersolutions**: dual of
`isViscositySubsolution_upperHalfRelaxedLimit` for `lowerHalfRelaxedLimit`. -/
theorem isViscositySupersolution_lowerHalfRelaxedLimit
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {Ω : Set H} (hΩ : IsOpen Ω)
    {F : ι → H → ℝ → H → (H →L[ℝ] H) → ℝ} {Flim : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hFlim_cont : Continuous
      (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_conv : TendstoLocallyUniformlyOn
      (fun i (q : H × ℝ × H × (H →L[ℝ] H)) ↦ F i q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2) l (Ω ×ˢ Set.univ))
    {v : ι → H → ℝ} (hv_bdd : IsLocallyBoundedAlong l Ω v)
    (hv_lsc : ∀ᶠ i in l, LowerSemicontinuousOn (v i) Ω)
    (hv_sup : ∀ᶠ i in l, IsViscositySupersolution (F i) Ω (v i)) :
    IsViscositySupersolution Flim Ω (lowerHalfRelaxedLimit l v) := by
  let negOp : (H → ℝ → H → (H →L[ℝ] H) → ℝ) → H → ℝ → H → (H →L[ℝ] H) → ℝ :=
    fun G x r p X ↦ -G x (-r) (-p) (-X)
  let inv : H × ℝ × H × (H →L[ℝ] H) → H × ℝ × H × (H →L[ℝ] H) :=
    fun q ↦ (q.1, -q.2.1, -q.2.2.1, -q.2.2.2)
  have hinv_cont : Continuous inv :=
    continuous_fst.prodMk (continuous_snd.fst.neg.prodMk
      (continuous_snd.snd.fst.neg.prodMk continuous_snd.snd.snd.neg))
  have hneg_cont : Continuous
      (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ negOp Flim q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    (hFlim_cont.comp hinv_cont).neg
  have hneg_conv : TendstoLocallyUniformlyOn
      (fun i (q : H × ℝ × H × (H →L[ℝ] H)) ↦ negOp (F i) q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q ↦ negOp Flim q.1 q.2.1 q.2.2.1 q.2.2.2) l (Ω ×ˢ Set.univ) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hF_conv ⊢
    intro ε hε q₀ hq₀
    have hinv_mem : inv q₀ ∈ Ω ×ˢ (Set.univ : Set (ℝ × H × (H →L[ℝ] H))) := ⟨hq₀.1, mem_univ _⟩
    obtain ⟨t, ht_nhds, ht_ev⟩ := hF_conv ε hε (inv q₀) hinv_mem
    have hopen : IsOpen (Ω ×ˢ (Set.univ : Set (ℝ × H × (H →L[ℝ] H)))) := hΩ.prod isOpen_univ
    rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds hinv_mem)] at ht_nhds
    rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds hq₀)]
    refine ⟨inv ⁻¹' t, hinv_cont.continuousAt.preimage_mem_nhds ht_nhds,
      ht_ev.mono fun i hi y hy ↦ ?_⟩
    simpa only [negOp, inv, Real.dist_eq, neg_sub_neg, abs_sub_comm] using hi (inv y) hy
  have hsub := isViscositySubsolution_upperHalfRelaxedLimit hΩ hneg_cont hneg_conv hv_bdd.neg
    (hv_lsc.mono fun _ hi ↦ upperSemicontinuousOn_neg_iff.mpr hi)
    (hv_sup.mono fun i hi ↦ isViscositySubsolution_neg_iff.mpr <| by
      have hF_eq : (fun x r p X ↦ -negOp (F i) x (-r) (-p) (-X)) = F i :=
        funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp only [negOp, neg_neg]
      have hv_eq : (-fun y ↦ -v i y) = v i := funext fun _ ↦ neg_neg _
      rwa [hF_eq, hv_eq])
  have heq : EqOn (upperHalfRelaxedLimit l (fun i y ↦ -v i y))
      (-(lowerHalfRelaxedLimit l v)) Ω := fun x hx ↦ upperHalfRelaxedLimit_neg hv_bdd hx
  have hsub' := (isViscositySubsolution_congr heq).mp hsub
  rw [isViscositySubsolution_neg_iff] at hsub'
  simpa only [negOp, neg_neg] using hsub'

/-- **Barles–Souganidis stability for coincident half-relaxed limits**: when `lowerHalfRelaxedLimit`
and `upperHalfRelaxedLimit` agree with `w` on open `Ω`, `w` is continuous on `Ω`, `u` converges
uniformly to `w` on every compact subset of `Ω`, and `w` is a viscosity solution of `Flim = 0`
on `Ω`. -/
theorem isViscositySolution_of_halfRelaxedLimit_eq
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {Ω : Set H} (hΩ : IsOpen Ω)
    {F : ι → H → ℝ → H → (H →L[ℝ] H) → ℝ} {Flim : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hFlim_cont : Continuous
      (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_conv : TendstoLocallyUniformlyOn
      (fun i (q : H × ℝ × H × (H →L[ℝ] H)) ↦ F i q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2) l (Ω ×ˢ Set.univ))
    {u : ι → H → ℝ} (hu_bdd : IsLocallyBoundedAlong l Ω u)
    (hu_cont : ∀ᶠ i in l, ContinuousOn (u i) Ω)
    (hu_sol : ∀ᶠ i in l, IsViscositySolution (F i) Ω (u i))
    {w : H → ℝ}
    (hlo : EqOn (lowerHalfRelaxedLimit l u) w Ω)
    (hhi : EqOn (upperHalfRelaxedLimit l u) w Ω) :
    ContinuousOn w Ω ∧ IsViscositySolution Flim Ω w ∧
      ∀ ⦃K : Set H⦄, IsCompact K → K ⊆ Ω → TendstoUniformlyOn u w l K := by
  have hsub := isViscositySubsolution_upperHalfRelaxedLimit hΩ hFlim_cont hF_conv hu_bdd
    (hu_cont.mono fun _ h ↦ h.upperSemicontinuousOn)
    (hu_sol.mono fun _ h ↦ (isViscositySolution_iff.mp h).1)
  have hsup := isViscositySupersolution_lowerHalfRelaxedLimit hΩ hFlim_cont hF_conv hu_bdd
    (hu_cont.mono fun _ h ↦ h.lowerSemicontinuousOn)
    (hu_sol.mono fun _ h ↦ (isViscositySolution_iff.mp h).2)
  have hsol : IsViscositySolution Flim Ω w :=
    isViscositySolution_iff.mpr ⟨(isViscositySubsolution_congr hhi).mp hsub,
      (isViscositySupersolution_congr hlo).mp hsup⟩
  have hconv := tendstoUniformlyOn_of_lowerHalfRelaxedLimit_eq_upperHalfRelaxedLimit
    hΩ hu_bdd hlo hhi
  exact ⟨hconv.1, hsol, hconv.2⟩

/-- **Barles–Souganidis convergence theorem via comparison**: on a bounded open set `Ω`, if `Flim`
satisfies the Crandall–Ishii–Lions comparison hypotheses, `F i → Flim` locally uniformly, `u i` are
locally bounded along `l` on `closure Ω` and eventually continuous viscosity solutions of `F i = 0`
on `Ω` satisfying `u^* ≤ u_*` on `frontier Ω`, then `u^* = u_*` on `closure Ω`, `u^*` is a
continuous viscosity solution of `Flim = 0` on `Ω`, and `u i → u^*` uniformly on every compact
subset `K ⊆ Ω`. -/
theorem tendstoUniformlyOn_of_comparison_halfRelaxedLimit
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {Ω : Set H} (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {F : ι → H → ℝ → H → (H →L[ℝ] H) → ℝ} {Flim : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hFlim_cont : Continuous
      (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2))
    {γ : ℝ} (hγ : 0 < γ)
    (hF_prop : ∀ x ∈ Ω, ∀ (r s : ℝ) (p : H) (X : H →L[ℝ] H),
      s ≤ r → γ * (r - s) ≤ Flim x r p X - Flim x s p X)
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    (hF_cil : IsCILStructuralModulus Flim Ω ω)
    (hF_conv : TendstoLocallyUniformlyOn
      (fun i (q : H × ℝ × H × (H →L[ℝ] H)) ↦ F i q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun q ↦ Flim q.1 q.2.1 q.2.2.1 q.2.2.2) l (Ω ×ˢ Set.univ))
    {u : ι → H → ℝ} (hu_bdd : IsLocallyBoundedAlong l (closure Ω) u)
    (hu_cont : ∀ᶠ i in l, ContinuousOn (u i) Ω)
    (hu_sol : ∀ᶠ i in l, IsViscositySolution (F i) Ω (u i))
    (hbd : ∀ x ∈ frontier Ω, upperHalfRelaxedLimit l u x ≤ lowerHalfRelaxedLimit l u x) :
    EqOn (lowerHalfRelaxedLimit l u) (upperHalfRelaxedLimit l u) (closure Ω) ∧
      ContinuousOn (upperHalfRelaxedLimit l u) Ω ∧
      IsViscositySolution Flim Ω (upperHalfRelaxedLimit l u) ∧
      ∀ ⦃K : Set H⦄, IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn u (upperHalfRelaxedLimit l u) l K := by
  have hu_bdd_Ω : IsLocallyBoundedAlong l Ω u := hu_bdd.mono subset_closure
  have hsub := isViscositySubsolution_upperHalfRelaxedLimit hΩ hFlim_cont hF_conv hu_bdd_Ω
    (hu_cont.mono fun _ h ↦ h.upperSemicontinuousOn)
    (hu_sol.mono fun _ h ↦ (isViscositySolution_iff.mp h).1)
  have hsup := isViscositySupersolution_lowerHalfRelaxedLimit hΩ hFlim_cont hF_conv hu_bdd_Ω
    (hu_cont.mono fun _ h ↦ h.lowerSemicontinuousOn)
    (hu_sol.mono fun _ h ↦ (isViscositySolution_iff.mp h).2)
  have hcmp := comparison_bounded_semicontinuous hΩ hΩ_bdd hFlim_cont hγ hF_prop hω hF_cil
    (upperSemicontinuousOn_upperHalfRelaxedLimit_of_bdd hu_bdd)
    (lowerSemicontinuousOn_lowerHalfRelaxedLimit_of_bdd hu_bdd) hsub hsup hbd
  have heq_cl : EqOn (lowerHalfRelaxedLimit l u) (upperHalfRelaxedLimit l u) (closure Ω) :=
    fun x hx ↦ le_antisymm (lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit hu_bdd hx) (hcmp x hx)
  have hmain := isViscositySolution_of_halfRelaxedLimit_eq hΩ hFlim_cont hF_conv hu_bdd_Ω
    hu_cont hu_sol (heq_cl.mono subset_closure) (fun _ _ ↦ rfl)
  exact ⟨heq_cl, hmain.1, hmain.2.1, hmain.2.2⟩

end BarlesSouganidis

/-! ### Section 2: Perron's Existence and Uniqueness on Bounded Open Domains -/

section PerronMethod

/-- The Perron admissible family of upper semicontinuous viscosity subsolutions on `Ω` bounded
between `u_minus` and `u_plus` on `Ω`. -/
def perronAdmissible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H) (u_minus u_plus : H → ℝ) : Set (H → ℝ) :=
  {w : H → ℝ | UpperSemicontinuousOn w Ω ∧ IsViscositySubsolution F Ω w ∧
    ∀ x ∈ Ω, u_minus x ≤ w x ∧ w x ≤ u_plus x}

/-- Definitional unfolding of `perronAdmissible`. -/
theorem perronAdmissible_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H)
    (u_minus u_plus : H → ℝ) :
    perronAdmissible F Ω u_minus u_plus =
      {w : H → ℝ | UpperSemicontinuousOn w Ω ∧ IsViscositySubsolution F Ω w ∧
        ∀ x ∈ Ω, u_minus x ≤ w x ∧ w x ≤ u_plus x} := by
  rw [perronAdmissible]

/-- Membership characterization for `perronAdmissible`. -/
theorem mem_perronAdmissible_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} {Ω : Set H}
    {u_minus u_plus w : H → ℝ} :
    w ∈ perronAdmissible F Ω u_minus u_plus ↔
      UpperSemicontinuousOn w Ω ∧ IsViscositySubsolution F Ω w ∧
        ∀ x ∈ Ω, u_minus x ≤ w x ∧ w x ≤ u_plus x := by
  rw [perronAdmissible_def]; rfl

/-- The pointwise Perron envelope `W(x) = sup {w(x) | w ∈ perronAdmissible F Ω u_minus u_plus}`. -/
def perronEnvelope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H) (u_minus u_plus : H → ℝ)
    (x : H) : ℝ :=
  sSup ((fun w : H → ℝ ↦ w x) '' perronAdmissible F Ω u_minus u_plus)

/-- Definitional unfolding of `perronEnvelope`. -/
theorem perronEnvelope_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H)
    (u_minus u_plus : H → ℝ) :
    perronEnvelope F Ω u_minus u_plus =
      fun x ↦ sSup ((fun w : H → ℝ ↦ w x) '' perronAdmissible F Ω u_minus u_plus) := by
  ext x; rw [perronEnvelope]

/-- Pointwise evaluation of `perronEnvelope`. -/
@[simp, grind =]
theorem perronEnvelope_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H)
    (u_minus u_plus : H → ℝ) (x : H) :
    perronEnvelope F Ω u_minus u_plus x =
      sSup ((fun w : H → ℝ ↦ w x) '' perronAdmissible F Ω u_minus u_plus) := by
  rw [perronEnvelope_def]

private lemma isLocallyBoundedOn_of_continuousOn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {s : Set H} (hs : IsOpen s)
    {u : H → ℝ} (hu : ContinuousOn u s) : IsLocallyBoundedOn u s := by
  rw [isLocallyBoundedOn_real_iff]
  intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
    (hu.mono ((closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub))
  refine ⟨ball x (r / 2), ball_mem_nhds x (half_pos hr_pos), M, fun y hy ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hM y (ball_subset_closedBall hy.1)

private lemma isLocallyBoundedOn_between {H : Type*} [TopologicalSpace H] {s : Set H}
    {u_minus u_plus w : H → ℝ} (hmin : IsLocallyBoundedOn u_minus s)
    (hplus : IsLocallyBoundedOn u_plus s) (hbd : ∀ x ∈ s, u_minus x ≤ w x ∧ w x ≤ u_plus x) :
    IsLocallyBoundedOn w s := by
  rw [isLocallyBoundedOn_real_iff] at hmin hplus ⊢
  intro x hx
  obtain ⟨U₁, hU₁, M₁, hM₁⟩ := hmin x hx
  obtain ⟨U₂, hU₂, M₂, hM₂⟩ := hplus x hx
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, max M₁ M₂, fun y hy ↦ ?_⟩
  have h1 := abs_le.mp (hM₁ y ⟨hy.1.1, hy.2⟩)
  have h2 := abs_le.mp (hM₂ y ⟨hy.1.2, hy.2⟩)
  have h3 := hbd y hy.2
  exact abs_le.mpr ⟨by linarith [le_max_left M₁ M₂], by linarith [le_max_right M₁ M₂]⟩

private lemma perronEnvelope_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} {Ω : Set H}
    {u_minus u_plus : H → ℝ} (hne : (perronAdmissible F Ω u_minus u_plus).Nonempty)
    {x : H} (hx : x ∈ Ω) :
    u_minus x ≤ perronEnvelope F Ω u_minus u_plus x ∧
      perronEnvelope F Ω u_minus u_plus x ≤ u_plus x := by
  obtain ⟨w₀, hw₀⟩ := hne
  have hbdd : BddAbove ((fun w : H → ℝ ↦ w x) '' perronAdmissible F Ω u_minus u_plus) :=
    ⟨u_plus x, by rintro r ⟨w, hw, rfl⟩; exact ((mem_perronAdmissible_iff.mp hw).2.2 x hx).2⟩
  refine ⟨?_, csSup_le ⟨w₀ x, w₀, hw₀, rfl⟩
    (by rintro r ⟨w, hw, rfl⟩; exact ((mem_perronAdmissible_iff.mp hw).2.2 x hx).2)⟩
  rw [perronEnvelope_apply]
  exact ((mem_perronAdmissible_iff.mp hw₀).2.2 x hx).1.trans (le_csSup hbdd ⟨w₀, hw₀, rfl⟩)

private lemma exists_seq_tendsto_uscEnvelope {H : Type*} [MetricSpace H] {Ω : Set H}
    {W : H → ℝ} {x₀ : H} (hx₀ : x₀ ∈ closure Ω)
    (hbd : ∃ U₀ ∈ 𝓝 x₀, ∃ M₀ : ℝ, ∀ y ∈ U₀ ∩ Ω, |W y| ≤ M₀) :
    ∃ zSeq : ℕ → H, (∀ k, zSeq k ∈ Ω) ∧ Tendsto zSeq atTop (𝓝 x₀) ∧
      Tendsto (fun k ↦ W (zSeq k)) atTop (𝓝 (uscEnvelope Ω W x₀)) := by
  obtain ⟨U₀, hU₀, M₀, hM₀⟩ := hbd
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU₀
  have hbdd_set :
      BddBelow ((fun V : Set H ↦ sSup (W '' (V ∩ Ω))) '' uscNbhdSet Ω W x₀) := by
    refine ⟨-M₀, ?_⟩
    rintro r ⟨V, hV, rfl⟩
    obtain ⟨hV_open, hxV, hV_bdd⟩ := mem_uscNbhdSet_iff.mp hV
    obtain ⟨y, ⟨hyV, hy_ball⟩, hyΩ⟩ := mem_closure_iff.mp hx₀ (V ∩ ball x₀ r₀)
      (hV_open.inter isOpen_ball) ⟨hxV, mem_ball_self hr₀_pos⟩
    exact (abs_le.mp (hM₀ y ⟨hr₀_sub hy_ball, hyΩ⟩)).1.trans
      (le_csSup hV_bdd ⟨y, ⟨hyV, hyΩ⟩, rfl⟩)
  have hstep : ∀ k : ℕ, ∃ z ∈ Ω, dist z x₀ < 1 / ((k : ℝ) + 1) ∧
      |W z - uscEnvelope Ω W x₀| < 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    set r_k : ℝ := min r₀ (1 / ((k : ℝ) + 1))
    have hrk_pos : 0 < r_k := lt_min hr₀_pos hε
    have hball_mem : ball x₀ r_k ∈ uscNbhdSet Ω W x₀ := by
      refine mem_uscNbhdSet_iff.mpr ⟨isOpen_ball, mem_ball_self hrk_pos, M₀, ?_⟩
      rintro r ⟨y, ⟨hy_b, hyΩ⟩, rfl⟩
      exact (abs_le.mp (hM₀ y ⟨hr₀_sub (ball_subset_ball (min_le_left _ _) hy_b), hyΩ⟩)).2
    obtain ⟨s, ⟨V, hV, rfl⟩, hs_lt⟩ := (csInf_lt_iff hbdd_set ⟨_, ball x₀ r_k, hball_mem, rfl⟩).mp
      (by linarith : uscEnvelope Ω W x₀ < uscEnvelope Ω W x₀ + 1 / ((k : ℝ) + 1))
    obtain ⟨hV_open, hxV, hV_bdd⟩ := mem_uscNbhdSet_iff.mp hV
    have hIV_mem : V ∩ ball x₀ r_k ∈ uscNbhdSet Ω W x₀ := by
      refine mem_uscNbhdSet_iff.mpr ⟨hV_open.inter isOpen_ball, ⟨hxV, mem_ball_self hrk_pos⟩,
        M₀, ?_⟩
      rintro r ⟨y, ⟨⟨_, hy_b⟩, hyΩ⟩, rfl⟩
      exact (abs_le.mp (hM₀ y ⟨hr₀_sub (ball_subset_ball (min_le_left _ _) hy_b), hyΩ⟩)).2
    have hle_sup : uscEnvelope Ω W x₀ ≤ sSup (W '' ((V ∩ ball x₀ r_k) ∩ Ω)) :=
      csInf_le hbdd_set ⟨V ∩ ball x₀ r_k, hIV_mem, rfl⟩
    obtain ⟨y₀, hy₀_IV, hy₀_Ω⟩ := mem_closure_iff.mp hx₀ (V ∩ ball x₀ r_k)
      (hV_open.inter isOpen_ball) ⟨hxV, mem_ball_self hrk_pos⟩
    have hne_s : (W '' ((V ∩ ball x₀ r_k) ∩ Ω)).Nonempty :=
      ⟨W y₀, y₀, ⟨hy₀_IV, hy₀_Ω⟩, rfl⟩
    obtain ⟨w, ⟨z, ⟨hz_IV, hz_Ω⟩, rfl⟩, hlt_w⟩ := exists_lt_of_lt_csSup hne_s
      (by linarith : uscEnvelope Ω W x₀ - 1 / ((k : ℝ) + 1) <
        sSup (W '' ((V ∩ ball x₀ r_k) ∩ Ω)))
    have hz_ub : W z ≤ sSup (W '' (V ∩ Ω)) := le_csSup hV_bdd ⟨z, ⟨hz_IV.1, hz_Ω⟩, rfl⟩
    exact ⟨z, hz_Ω, (mem_ball.mp hz_IV.2).trans_le (min_le_right _ _),
      abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose zSeq hzΩ hz_dist hz_val using hstep
  refine ⟨zSeq, hzΩ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hz_dist k).trans ?_⟩
    have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (Nat.add_le_add_right hk 1)
    exact (one_div_le_one_div_of_le (by positivity) hk').trans_lt hN
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (Nat.add_le_add_right hk 1)
    exact (hz_val k).trans ((one_div_le_one_div_of_le (by positivity) hk').trans_lt hN)

private lemma exists_seq_tendsto_lscEnvelope {H : Type*} [MetricSpace H] {Ω : Set H}
    {W : H → ℝ} {x₀ : H} (hx₀ : x₀ ∈ closure Ω)
    (hbd : ∃ U₀ ∈ 𝓝 x₀, ∃ M₀ : ℝ, ∀ y ∈ U₀ ∩ Ω, |W y| ≤ M₀) :
    ∃ zSeq : ℕ → H, (∀ k, zSeq k ∈ Ω) ∧ Tendsto zSeq atTop (𝓝 x₀) ∧
      Tendsto (fun k ↦ W (zSeq k)) atTop (𝓝 (lscEnvelope Ω W x₀)) := by
  obtain ⟨U₀, hU₀, M₀, hM₀⟩ := hbd
  obtain ⟨zSeq, hzΩ, hz_lim, hval⟩ := exists_seq_tendsto_uscEnvelope (W := -W) hx₀
    ⟨U₀, hU₀, M₀, fun y hy ↦ by simpa only [Pi.neg_apply, abs_neg] using hM₀ y hy⟩
  refine ⟨zSeq, hzΩ, hz_lim, ?_⟩
  have heq : lscEnvelope Ω W x₀ = -uscEnvelope Ω (-W) x₀ := by rw [uscEnvelope_neg, neg_neg]
  rw [heq]
  simpa only [Pi.neg_apply, neg_neg] using hval.neg

/-- **Perron's subsolution envelope theorem**: on an open subset `Ω` of a finite-dimensional real
inner product space `H`, if `F` is continuous and `u_minus ≤ u_plus` on `Ω` with `u_minus` a locally
bounded USC viscosity subsolution and `u_plus` a locally bounded USC majorant, then
`W := perronEnvelope F Ω u_minus u_plus` equals `uscEnvelope Ω W` on `Ω`, is upper semicontinuous
on `Ω`, and is itself a viscosity subsolution of `F = 0` on `Ω`. -/
theorem isViscositySubsolution_perronEnvelope
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF_cont : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    {Ω : Set H} (hΩ : IsOpen Ω) {u_minus u_plus : H → ℝ}
    (hu_minus_usc : UpperSemicontinuousOn u_minus Ω)
    (hu_minus_loc : IsLocallyBoundedOn u_minus Ω)
    (hu_minus_sub : IsViscositySubsolution F Ω u_minus)
    (hu_plus_usc : UpperSemicontinuousOn u_plus Ω)
    (hu_plus_loc : IsLocallyBoundedOn u_plus Ω)
    (hle : ∀ x ∈ Ω, u_minus x ≤ u_plus x) :
    let W := perronEnvelope F Ω u_minus u_plus
    EqOn (uscEnvelope Ω W) W Ω ∧ UpperSemicontinuousOn W Ω ∧ IsViscositySubsolution F Ω W := by
  intro W
  have hu_minus_mem : u_minus ∈ perronAdmissible F Ω u_minus u_plus :=
    mem_perronAdmissible_iff.mpr ⟨hu_minus_usc, hu_minus_sub, fun x hx ↦ ⟨le_rfl, hle x hx⟩⟩
  have hne : (perronAdmissible F Ω u_minus u_plus).Nonempty := ⟨u_minus, hu_minus_mem⟩
  have hW_bd : ∀ x ∈ Ω, u_minus x ≤ W x ∧ W x ≤ u_plus x := fun x hx ↦
    perronEnvelope_bounds hne hx
  have hW_loc : IsLocallyBoundedOn W Ω := isLocallyBoundedOn_between hu_minus_loc hu_plus_loc hW_bd
  let W_star : H → ℝ := uscEnvelope Ω W
  have hWstar_usc : UpperSemicontinuousOn W_star Ω := upperSemicontinuousOn_uscEnvelope hW_loc
  have hWstar_sub : IsViscositySubsolution F Ω W_star := by
    refine ((tfae_isViscositySubsolution hF_cont).out 1 2).mpr fun x₀ hx₀ φ hφ ht ↦ ?_
    have hbd_x₀ : ∃ U₀ ∈ 𝓝 x₀, ∃ M₀ : ℝ, ∀ y ∈ U₀ ∩ Ω, |W y| ≤ M₀ := by
      simpa only [Real.norm_eq_abs] using isLocallyBoundedOn_real_iff.mp hW_loc x₀ hx₀
    obtain ⟨zSeq, hzΩ, hz_lim, hz_val⟩ :=
      exists_seq_tendsto_uscEnvelope (subset_closure hx₀) hbd_x₀
    have hpick : ∀ k : ℕ, ∃ w ∈ perronAdmissible F Ω u_minus u_plus,
        W (zSeq k) - 1 / ((k : ℝ) + 1) < w (zSeq k) := fun k ↦ by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hne_s : ((fun w : H → ℝ ↦ w (zSeq k)) ''
          perronAdmissible F Ω u_minus u_plus).Nonempty :=
        ⟨u_minus (zSeq k), u_minus, hu_minus_mem, rfl⟩
      obtain ⟨s, ⟨w, hw, rfl⟩, hlt_s⟩ := exists_lt_of_lt_csSup hne_s
        (by linarith : W (zSeq k) - 1 / ((k : ℝ) + 1) < W (zSeq k))
      exact ⟨w, hw, hlt_s⟩
    choose wSeq hw_adm hw_gt using hpick
    have hwz_lim : Tendsto (fun k ↦ wSeq k (zSeq k)) atTop (𝓝 (W_star x₀)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hz_val (ε / 2) (by positivity)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have h1 := hN₂ k (le_of_max_le_right hk)
      have h2 : 1 / ((k : ℝ) + 1) < ε / 2 := by
        have hk' : (N₁ : ℝ) + 1 ≤ (k : ℝ) + 1 := by
          linarith [show (N₁ : ℝ) ≤ k from Nat.cast_le.mpr (le_of_max_le_left hk)]
        exact (one_div_le_one_div_of_le (by positivity) hk').trans_lt hN₁
      have hbdd : BddAbove ((fun w : H → ℝ ↦ w (zSeq k)) '' perronAdmissible F Ω u_minus u_plus) :=
        ⟨u_plus (zSeq k), by rintro r ⟨w, hw, rfl⟩; exact ((mem_perronAdmissible_iff.mp hw).2.2 _
          (hzΩ k)).2⟩
      have h3 : wSeq k (zSeq k) ≤ W (zSeq k) := le_csSup hbdd ⟨wSeq k, hw_adm k, rfl⟩
      have h4 := hw_gt k
      have h1' : |W (zSeq k) - W_star x₀| < ε / 2 := by
        simpa only [Real.dist_eq, W_star] using h1
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1').1, h2, h3, h4],
        by linarith [(abs_lt.mp h1').2, h2, h3, h4]⟩
    refine subsolution_at_point_of_approx hΩ hF_cont
      (Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε q _ ↦
        ⟨Set.univ, Filter.univ_mem, .of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε⟩)
      hx₀ hφ ht hz_lim hwz_lim (fun k ↦ (mem_perronAdmissible_iff.mp (hw_adm k)).1)
      (fun k ↦ (mem_perronAdmissible_iff.mp (hw_adm k)).2.1)
      fun {y} hy {pSeq} {ψ} hψ_mono hp_mem hp_lim δ hδ ↦ ?_
    have hev : ∀ᶠ k in atTop, W_star (pSeq k) < W_star y + δ :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
        (.of_forall hp_mem)).eventually (hWstar_usc y hy (W_star y + δ) (by linarith))
    refine hev.mono fun k hk ↦ lt_of_le_of_lt ?_ hk
    have hbdd : BddAbove ((fun w : H → ℝ ↦ w (pSeq k)) ''
        perronAdmissible F Ω u_minus u_plus) :=
      ⟨u_plus (pSeq k), by rintro r ⟨w, hw, rfl⟩; exact ((mem_perronAdmissible_iff.mp hw).2.2 _
        (hp_mem k)).2⟩
    exact (le_csSup hbdd ⟨wSeq (ψ k), hw_adm (ψ k), rfl⟩).trans (le_uscEnvelope hW_loc (hp_mem k))
  have hWstar_mem : W_star ∈ perronAdmissible F Ω u_minus u_plus :=
    mem_perronAdmissible_iff.mpr ⟨hWstar_usc, hWstar_sub, fun x hx ↦
      ⟨(hW_bd x hx).1.trans (le_uscEnvelope hW_loc hx),
       uscEnvelope_le_of_upperSemicontinuousOn hu_plus_usc (fun y hy ↦ (hW_bd y hy).2) hx⟩⟩
  have hWstar_le : ∀ x ∈ Ω, W_star x ≤ W x := fun x hx ↦ by
    have hbdd : BddAbove ((fun w : H → ℝ ↦ w x) '' perronAdmissible F Ω u_minus u_plus) :=
      ⟨u_plus x, by rintro r ⟨w, hw, rfl⟩; exact ((mem_perronAdmissible_iff.mp hw).2.2 x hx).2⟩
    exact le_csSup hbdd ⟨W_star, hWstar_mem, rfl⟩
  have heqOn : EqOn (uscEnvelope Ω W) W Ω := fun x hx ↦
    le_antisymm (hWstar_le x hx) (le_uscEnvelope hW_loc hx)
  have hW_usc : UpperSemicontinuousOn W Ω := fun x hx b hb ↦ by
    have h1 := hWstar_usc x hx b (by change uscEnvelope Ω W x < b; rw [heqOn hx]; exact hb)
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    filter_upwards [h1] with y hy hyΩ
    change W y < b; rw [← heqOn hyΩ]; exact hy hyΩ
  exact ⟨heqOn, hW_usc, (isViscositySubsolution_congr heqOn).mp hWstar_sub⟩

/-- **Perron's supersolution envelope theorem (bump-function argument)**: on an open subset `Ω` of
a finite-dimensional real inner product space `H`, if `F` is continuous and degenerate elliptic,
`u_minus` is a locally bounded USC viscosity subsolution on `Ω`, `u_plus` is a continuous viscosity
supersolution on `Ω`, and `u_minus ≤ u_plus` on `Ω`, then `lscEnvelope Ω (perronEnvelope ...)` is a
viscosity supersolution of `F = 0` on `Ω`. -/
theorem isViscositySupersolution_lscEnvelope_perronEnvelope
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF_cont : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_ell : IsDegenerateEllipticPDE F) {Ω : Set H} (hΩ : IsOpen Ω)
    {u_minus u_plus : H → ℝ}
    (hu_minus_usc : UpperSemicontinuousOn u_minus Ω)
    (hu_minus_loc : IsLocallyBoundedOn u_minus Ω)
    (hu_minus_sub : IsViscositySubsolution F Ω u_minus)
    (hu_plus_cont : ContinuousOn u_plus Ω)
    (hu_plus_sup : IsViscositySupersolution F Ω u_plus)
    (hle : ∀ x ∈ Ω, u_minus x ≤ u_plus x) :
    let W := perronEnvelope F Ω u_minus u_plus
    IsViscositySupersolution F Ω (lscEnvelope Ω W) := by
  classical
  intro W
  have hu_plus_loc := isLocallyBoundedOn_of_continuousOn hΩ hu_plus_cont
  obtain ⟨_, hW_usc, hW_sub⟩ := isViscositySubsolution_perronEnvelope hF_cont hΩ
    hu_minus_usc hu_minus_loc hu_minus_sub hu_plus_cont.upperSemicontinuousOn hu_plus_loc hle
  have hne : (perronAdmissible F Ω u_minus u_plus).Nonempty :=
    ⟨u_minus, mem_perronAdmissible_iff.mpr
      ⟨hu_minus_usc, hu_minus_sub, fun x hx ↦ ⟨le_rfl, hle x hx⟩⟩⟩
  have hW_bd : ∀ x ∈ Ω, u_minus x ≤ W x ∧ W x ≤ u_plus x := fun x hx ↦
    perronEnvelope_bounds hne hx
  have hW_loc : IsLocallyBoundedOn W Ω := isLocallyBoundedOn_between hu_minus_loc hu_plus_loc hW_bd
  let W_lsc : H → ℝ := lscEnvelope Ω W
  refine ((tfae_isViscositySupersolution hF_cont).out 1 2).mpr fun x₀ hx₀ φ hφ ht ↦ ?_
  by_contra! hlt_zero
  have hW_lsc_le_plus : ∀ y ∈ Ω, W_lsc y ≤ u_plus y := fun y hy ↦
    (lscEnvelope_le hW_loc hy).trans (hW_bd y hy).2
  have hlt_plus : W_lsc x₀ < u_plus x₀ := by
    refine lt_of_le_of_ne (hW_lsc_le_plus x₀ hx₀) fun heq ↦ ?_
    rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at ht
    have htouch_plus : TauCeti.PDE.TouchesFromBelowOn Ω u_plus φ x₀ := by
      refine TauCeti.PDE.touchesFromBelowOn_iff.mpr
        ⟨hx₀, by dsimp only [W_lsc] at heq; linarith, ?_⟩
      filter_upwards [ht.2.2, self_mem_nhdsWithin] with y hy hyΩ
      by_cases hyx : y = x₀
      · subst hyx; dsimp only [W_lsc] at heq; linarith [ht.2.1]
      · exact (hy hyx).le.trans (hW_lsc_le_plus y hyΩ)
    have hsup := (isViscositySupersolution_iff.mp hu_plus_sup) x₀ hx₀ φ
      (hφ.contDiffAt.of_le (by simp)) htouch_plus
    dsimp only [W_lsc] at heq; rw [← heq] at hsup; linarith
  rw [TauCeti.PDE.strictTouchesFromBelowOn_iff] at ht
  rcases ht with ⟨_, hWφ_eq, hstrict_below⟩
  rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)] at hstrict_below
  let G : H × ℝ → ℝ := fun q ↦ F q.1 (φ q.1 + q.2) (∇ φ q.1) (TauCeti.hessianOperator φ q.1)
  have hG_cont : Continuous G := hF_cont.comp (continuous_fst.prodMk
    (((hφ.continuous.comp continuous_fst).add continuous_snd).prodMk
      (((hφ.continuous_gradient (by simp)).comp continuous_fst).prodMk
        ((continuous_hessianOperator_of_contDiff_top hφ).comp continuous_fst))))
  have hG_neg : G (x₀, 0) < 0 := by simpa only [G, add_zero, ← hWφ_eq] using hlt_zero
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (hG_cont.continuousAt (Iio_mem_nhds hG_neg))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx₀)
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.mem_nhds_iff.mp hstrict_below
  have hgap_at : ContinuousAt (fun y ↦ u_plus y - φ y) x₀ :=
    ((hu_plus_cont x₀ hx₀).sub hφ.continuous.continuousWithinAt).continuousAt (hΩ.mem_nhds hx₀)
  obtain ⟨r₄, hr₄_pos, hr₄_sub⟩ := Metric.mem_nhds_iff.mp
    (hgap_at.eventually (Ioi_mem_nhds (by linarith : (u_plus x₀ - φ x₀) / 2 < u_plus x₀ - φ x₀)))
  set r : ℝ := min (r₁ / 2) (min (r₂ / 2) (min (r₃ / 2) (r₄ / 2)))
  have hr_pos : 0 < r := by positivity
  set δ₀ : ℝ := min (r₁ / 2) ((u_plus x₀ - φ x₀) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr₁_pos) (by linarith)
  have hball_Ω : closedBall x₀ r ⊆ Ω := fun y hy ↦ hr₂_sub (mem_ball.mpr
    ((mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr₂_pos)))))
  have hball_G : ∀ y ∈ closedBall x₀ r, ∀ t ∈ Icc (0 : ℝ) δ₀,
      F y (φ y + t) (∇ φ y) (TauCeti.hessianOperator φ y) ≤ 0 := fun y hy t ht ↦ by
    have hdist : dist (y, t) (x₀, (0 : ℝ)) < r₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨(mem_closedBall.mp hy).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁_pos)),
        ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁_pos))
    exact le_of_lt (hr₁_sub (mem_ball.mpr hdist))
  have hball_plus : ∀ y ∈ closedBall x₀ r, φ y + δ₀ ≤ u_plus y := fun y hy ↦ by
    have hgp : (u_plus x₀ - φ x₀) / 2 < u_plus y - φ y := hr₄_sub (mem_ball.mpr
      ((mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₄_pos))))))
    linarith [min_le_right (r₁ / 2) ((u_plus x₀ - φ x₀) / 2)]
  have hball_strict : ∀ y ∈ closedBall x₀ r, y ≠ x₀ → φ y < W_lsc y := fun y hy hne ↦
    hr₃_sub (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₃_pos)))))) hne
  set S : Set H := closedBall x₀ r \ ball x₀ (r / 2)
  have hS_cpct : IsCompact S := (isCompact_closedBall x₀ r).diff isOpen_ball
  obtain ⟨δ, hδ_pos, hδ_le, hδ_S⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ y ∈ S, φ y + δ < W y := by
    by_cases hSne : S.Nonempty
    · have hS_Ω : S ⊆ Ω := Set.sdiff_subset.trans hball_Ω
      obtain ⟨y_m, hy_mS, hy_min⟩ := (lowerSemicontinuousOn_sub_continuous
        ((lowerSemicontinuousOn_lscEnvelope hW_loc).mono hS_Ω) hφ.continuous).exists_isMinOn
        hSne hS_cpct
      have hy_m_ne : y_m ≠ x₀ := fun h ↦ by
        subst h; exact hy_mS.2 (mem_ball_self (half_pos hr_pos))
      have hm_pos : 0 < W_lsc y_m - φ y_m := sub_pos.mpr (hball_strict y_m hy_mS.1 hy_m_ne)
      refine ⟨min δ₀ ((W_lsc y_m - φ y_m) / 2), lt_min hδ₀_pos (half_pos hm_pos),
        min_le_left _ _, fun y hy ↦ ?_⟩
      have hmy : W_lsc y_m - φ y_m ≤ W_lsc y - φ y := hy_min hy
      have hmin_le : min δ₀ ((W_lsc y_m - φ y_m) / 2) ≤ (W_lsc y_m - φ y_m) / 2 := min_le_right _ _
      have hWlsc_le : W_lsc y ≤ W y := lscEnvelope_le hW_loc (hS_Ω hy)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      exact ⟨δ₀, hδ₀_pos, le_rfl, fun y hy ↦ by rw [hSne] at hy; exact hy.elim⟩
  let w_tilde : H → ℝ := fun y ↦ if y ∈ ball x₀ r then max (W y) (φ y + δ) else W y
  let U₁ : Set H := ball x₀ r
  let U₂ : Set H := (closedBall x₀ (r / 2))ᶜ
  have hU₁_open : IsOpen U₁ := isOpen_ball
  have hU₂_open : IsOpen U₂ := isClosed_closedBall.isOpen_compl
  have hcover : ∀ y : H, y ∈ U₁ ∨ y ∈ U₂ := fun y ↦ by
    by_cases hy : dist y x₀ ≤ r / 2
    · exact .inl (hy.trans_lt (half_lt_self hr_pos))
    · exact .inr hy
  have hw_U₁ : EqOn w_tilde (fun y ↦ max (W y) (φ y + δ)) U₁ := fun y hy ↦
    ite_eq_left_iff.mpr fun h ↦ (h hy).elim
  have hw_U₂ : EqOn w_tilde W U₂ := fun y hy ↦ by
    dsimp only [w_tilde]; split_ifs with hy1
    · exact max_eq_left (hδ_S y ⟨ball_subset_closedBall hy1,
        fun hy2 ↦ hy (ball_subset_closedBall hy2)⟩).le
    · rfl
  have hw_usc : UpperSemicontinuousOn w_tilde Ω := fun y hy b hb ↦ by
    rcases hcover y with hy1 | hy2
    · have husc_max : UpperSemicontinuousOn (fun z ↦ max (W z) (φ z + δ)) Ω :=
        hW_usc.sup (hφ.continuous.add continuous_const).continuousOn.upperSemicontinuousOn
      have h1 := husc_max y hy b
        (by change max (W y) (φ y + δ) < b
            rw [← show w_tilde y = max (W y) (φ y + δ) from hw_U₁ hy1]; exact hb)
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1, hU₁_open.mem_nhds hy1] with z hz1 hz2 hzΩ
      change w_tilde z < b
      rw [show w_tilde z = max (W z) (φ z + δ) from hw_U₁ hz2]; exact hz1 hzΩ
    · have h1 := hW_usc y hy b (by change W y < b; rw [← hw_U₂ hy2]; exact hb)
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1, hU₂_open.mem_nhds hy2] with z hz1 hz2 hzΩ
      change w_tilde z < b; rw [hw_U₂ hz2]; exact hz1 hzΩ
  have hw_sub : IsViscositySubsolution F Ω w_tilde := by
    rw [isViscositySubsolution_iff]
    intro y hy ψ hψ htouch
    rcases hcover y with hy1 | hy2
    · by_cases hcase : φ y + δ ≤ W y
      · have hweq : w_tilde y = W y := by rw [hw_U₁ hy1]; exact max_eq_left hcase
        have htouch_W : TauCeti.PDE.TouchesFromAboveOn Ω W ψ y := by
          rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch ⊢
          refine ⟨hy, hweq ▸ htouch.2.1, ?_⟩
          filter_upwards [htouch.2.2, nhdsWithin_le_nhds (hU₁_open.mem_nhds hy1)] with z hz1 hz2
          rw [hw_U₁ hz2] at hz1; exact (le_max_left _ _).trans hz1
        have hres := (isViscositySubsolution_iff.mp hW_sub) y hy ψ hψ htouch_W
        rwa [hweq]
      · have hcase' : W y < φ y + δ := not_le.mp hcase
        have hweq : w_tilde y = φ y + δ := by rw [hw_U₁ hy1]; exact max_eq_right hcase'.le
        have htouch_φ : TauCeti.PDE.TouchesFromAboveOn Ω (fun z ↦ φ z + δ) ψ y := by
          rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch ⊢
          refine ⟨hy, hweq ▸ htouch.2.1, ?_⟩
          filter_upwards [htouch.2.2, nhdsWithin_le_nhds (hU₁_open.mem_nhds hy1)] with z hz1 hz2
          rw [hw_U₁ hz2] at hz1; exact (le_max_right _ _).trans hz1
        have hjet_ψ := TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hψ htouch_φ
        have hφδ_c2 : ContDiffAt ℝ 2 (fun z ↦ φ z + δ) y :=
          (hφ.contDiffAt.of_le (by simp)).add contDiffAt_const
        obtain ⟨hgrad_eq, hhess_le⟩ :=
          TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ hφδ_c2 hjet_ψ
        rw [gradient_add_const_eq (hφ.differentiable (by simp) y)] at hgrad_eq
        rw [hessianOperator_add_const_eq hφ] at hhess_le
        have hsymm_ψ : (TauCeti.hessianOperator ψ y).IsSymmetric :=
          (TauCeti.PDE.mem_upperSemijet_iff.mp hjet_ψ).2.1
        have hsymm_φ : (TauCeti.hessianOperator φ y).IsSymmetric :=
          (hφ.contDiffAt.of_le (by simp)).isSelfAdjoint_hessianOperator.isSymmetric
        have hell := isDegenerateEllipticPDE_iff.mp hF_ell y (φ y + δ) (∇ φ y)
          (TauCeti.hessianOperator φ y) (TauCeti.hessianOperator ψ y) hsymm_φ hsymm_ψ hhess_le
        rw [hweq, hgrad_eq]
        exact hell.trans (hball_G y (ball_subset_closedBall hy1) δ ⟨hδ_pos.le, hδ_le⟩)
    · have hweq : w_tilde y = W y := hw_U₂ hy2
      have htouch_W : TauCeti.PDE.TouchesFromAboveOn Ω W ψ y := by
        rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch ⊢
        refine ⟨hy, hweq ▸ htouch.2.1, ?_⟩
        filter_upwards [htouch.2.2, nhdsWithin_le_nhds (hU₂_open.mem_nhds hy2)] with z hz1 hz2
        rwa [hw_U₂ hz2] at hz1
      have hres := (isViscositySubsolution_iff.mp hW_sub) y hy ψ hψ htouch_W
      rwa [hweq]
  have hw_bd : ∀ y ∈ Ω, u_minus y ≤ w_tilde y ∧ w_tilde y ≤ u_plus y := fun y hy ↦ by
    dsimp only [w_tilde]; split_ifs with hy1
    · refine ⟨(hW_bd y hy).1.trans (le_max_left _ _), max_le (hW_bd y hy).2 ?_⟩
      linarith [hball_plus y (ball_subset_closedBall hy1)]
    · exact hW_bd y hy
  have hw_le_W : ∀ y ∈ Ω, w_tilde y ≤ W y := fun y hy ↦ by
    have hbdd : BddAbove ((fun w : H → ℝ ↦ w y) '' perronAdmissible F Ω u_minus u_plus) :=
      ⟨u_plus y, by rintro r ⟨w, hw, rfl⟩; exact ((mem_perronAdmissible_iff.mp hw).2.2 y hy).2⟩
    exact le_csSup hbdd ⟨w_tilde, mem_perronAdmissible_iff.mpr ⟨hw_usc, hw_sub, hw_bd⟩, rfl⟩
  have hbd_x₀ : ∃ U₀ ∈ 𝓝 x₀, ∃ M₀ : ℝ, ∀ y ∈ U₀ ∩ Ω, |W y| ≤ M₀ := by
    simpa only [Real.norm_eq_abs] using isLocallyBoundedOn_real_iff.mp hW_loc x₀ hx₀
  obtain ⟨zSeq, hzΩ, hz_lim, hz_val⟩ :=
    exists_seq_tendsto_lscEnvelope (subset_closure hx₀) hbd_x₀
  have hev_all := (hz_lim.eventually (ball_mem_nhds x₀ hr_pos)).and
    ((hz_val.eventually (Iio_mem_nhds (by linarith : W_lsc x₀ < W_lsc x₀ + δ / 4))).and
      (((hφ.continuous.tendsto x₀).comp hz_lim).eventually
        (Ioi_mem_nhds (by linarith : φ x₀ - δ / 4 < φ x₀))))
  obtain ⟨k, hzk_ball, hzk_W, hzk_φ⟩ := hev_all.exists
  have hle_k := hw_le_W (zSeq k) (hzΩ k)
  rw [hw_U₁ hzk_ball] at hle_k
  have hφ_le : φ (zSeq k) + δ ≤ W (zSeq k) :=
    (le_max_right (W (zSeq k)) (φ (zSeq k) + δ)).trans hle_k
  dsimp only [W_lsc, Function.comp_apply] at hzk_W hzk_φ
  linarith [hWφ_eq]

private lemma upperSemicontinuousOn_closure_uscEnvelope {H : Type*} [MetricSpace H]
    {Ω : Set H} {W : H → ℝ} {M : ℝ} (hM : ∀ y ∈ Ω, |W y| ≤ M) :
    UpperSemicontinuousOn (uscEnvelope Ω W) (closure Ω) := by
  intro x hx b hb
  have hbd_set :
      ∀ z ∈ closure Ω, BddBelow ((fun V : Set H ↦ sSup (W '' (V ∩ Ω))) '' uscNbhdSet Ω W z) :=
    fun z hz ↦ ⟨-M, by
      rintro r ⟨V, hV, rfl⟩
      obtain ⟨hV_open, hzV, hV_bdd⟩ := mem_uscNbhdSet_iff.mp hV
      obtain ⟨y, hyV, hyΩ⟩ := mem_closure_iff.mp hz V hV_open hzV
      exact (abs_le.mp (hM y hyΩ)).1.trans (le_csSup hV_bdd ⟨y, ⟨hyV, hyΩ⟩, rfl⟩)⟩
  have hball_mem : ∀ z : H, ball z 1 ∈ uscNbhdSet Ω W z := fun z ↦
    mem_uscNbhdSet_iff.mpr ⟨isOpen_ball, mem_ball_self zero_lt_one, M, by
      rintro _ ⟨y, ⟨_, hyΩ⟩, rfl⟩; exact (abs_le.mp (hM y hyΩ)).2⟩
  obtain ⟨r, ⟨V, hV, rfl⟩, hrb⟩ :=
    (csInf_lt_iff (hbd_set x hx) ⟨_, ball x 1, hball_mem x, rfl⟩).mp hb
  obtain ⟨hV_open, hxV, hV_bdd⟩ := mem_uscNbhdSet_iff.mp hV
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hV_open.mem_nhds hxV] with y hyV hycl
  exact (csInf_le (hbd_set y hycl) ⟨V, mem_uscNbhdSet_iff.mpr ⟨hV_open, hyV, hV_bdd⟩, rfl⟩).trans_lt
    hrb

private lemma lowerSemicontinuousOn_closure_lscEnvelope {H : Type*} [MetricSpace H]
    {Ω : Set H} {W : H → ℝ} {M : ℝ} (hM : ∀ y ∈ Ω, |W y| ≤ M) :
    LowerSemicontinuousOn (lscEnvelope Ω W) (closure Ω) := by
  rw [← upperSemicontinuousOn_neg_iff]
  have hEq : -lscEnvelope Ω W = uscEnvelope Ω (-W) := funext fun x ↦ (uscEnvelope_neg Ω W x).symm
  rw [hEq]
  exact upperSemicontinuousOn_closure_uscEnvelope
    (fun y hy ↦ by simpa only [Pi.neg_apply, abs_neg] using hM y hy)

private lemma lscEnvelope_le_uscEnvelope_closure {H : Type*} [TopologicalSpace H]
    {Ω : Set H} {W : H → ℝ} {M : ℝ} (hM : ∀ y ∈ Ω, |W y| ≤ M)
    {x : H} (hx : x ∈ closure Ω) :
    lscEnvelope Ω W x ≤ uscEnvelope Ω W x := by
  have hball_lsc : univ ∈ lscNbhdSet Ω W x := mem_lscNbhdSet_iff.mpr
    ⟨isOpen_univ, mem_univ x, -M, by rintro _ ⟨y, ⟨_, hyΩ⟩, rfl⟩; exact (abs_le.mp (hM y hyΩ)).1⟩
  have hball_usc : univ ∈ uscNbhdSet Ω W x := mem_uscNbhdSet_iff.mpr
    ⟨isOpen_univ, mem_univ x, M, by rintro _ ⟨y, ⟨_, hyΩ⟩, rfl⟩; exact (abs_le.mp (hM y hyΩ)).2⟩
  refine csSup_le ⟨_, univ, hball_lsc, rfl⟩ ?_
  rintro r₁ ⟨U, hU, rfl⟩
  refine le_csInf ⟨_, univ, hball_usc, rfl⟩ ?_
  rintro r₂ ⟨V, hV, rfl⟩
  obtain ⟨hU_open, hxU, hU_bdd⟩ := mem_lscNbhdSet_iff.mp hU
  obtain ⟨hV_open, hxV, hV_bdd⟩ := mem_uscNbhdSet_iff.mp hV
  obtain ⟨y, ⟨hyU, hyV⟩, hyΩ⟩ :=
    mem_closure_iff.mp hx (U ∩ V) (hU_open.inter hV_open) ⟨hxU, hxV⟩
  exact (csInf_le hU_bdd ⟨y, ⟨hyU, hyΩ⟩, rfl⟩).trans (le_csSup hV_bdd ⟨y, ⟨hyV, hyΩ⟩, rfl⟩)

private lemma envelope_bounds_on_closure {H : Type*} [TopologicalSpace H]
    {Ω : Set H} {u_minus W u_plus : H → ℝ} {M : ℝ} (hM : ∀ y ∈ Ω, |W y| ≤ M)
    (hbd : ∀ y ∈ Ω, u_minus y ≤ W y ∧ W y ≤ u_plus y)
    (hmin_cont : ContinuousOn u_minus (closure Ω))
    (hplus_cont : ContinuousOn u_plus (closure Ω))
    {x : H} (hx : x ∈ closure Ω) :
    u_minus x ≤ lscEnvelope Ω W x ∧ uscEnvelope Ω W x ≤ u_plus x := by
  refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · have hev : ∀ᶠ y in 𝓝[closure Ω] x, u_minus x - ε < u_minus y :=
      hmin_cont x hx (Ioi_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hev
    have hU_mem : U ∈ lscNbhdSet Ω W x := mem_lscNbhdSet_iff.mpr
      ⟨hU_open, hxU, -M, by rintro _ ⟨y, ⟨_, hyΩ⟩, rfl⟩; exact (abs_le.mp (hM y hyΩ)).1⟩
    obtain ⟨y₀, hy₀U, hy₀Ω⟩ := mem_closure_iff.mp hx U hU_open hxU
    have hle_inf : u_minus x - ε ≤ sInf (W '' (U ∩ Ω)) := by
      refine le_csInf ⟨W y₀, y₀, ⟨hy₀U, hy₀Ω⟩, rfl⟩ ?_
      rintro r ⟨y, ⟨hyU, hyΩ⟩, rfl⟩
      have h1 : u_minus x - ε < u_minus y := hU_sub hyU (subset_closure hyΩ)
      linarith [(hbd y hyΩ).1]
    have hbdd : BddAbove ((fun V : Set H ↦ sInf (W '' (V ∩ Ω))) '' lscNbhdSet Ω W x) := by
      refine ⟨M, ?_⟩
      rintro r ⟨V, hV, rfl⟩
      obtain ⟨hV_open, hxV, _⟩ := mem_lscNbhdSet_iff.mp hV
      obtain ⟨y, hyV, hyΩ⟩ := mem_closure_iff.mp hx V hV_open hxV
      exact (csInf_le ⟨-M, by rintro _ ⟨z, ⟨_, hzΩ⟩, rfl⟩; exact (abs_le.mp (hM z hzΩ)).1⟩
        (show W y ∈ W '' (V ∩ Ω) from ⟨y, ⟨hyV, hyΩ⟩, rfl⟩)).trans (abs_le.mp (hM y hyΩ)).2
    have hle_lsc := hle_inf.trans (le_csSup hbdd ⟨U, hU_mem, rfl⟩)
    rw [← lscEnvelope_apply] at hle_lsc
    linarith [hle_lsc]
  · have hev : ∀ᶠ y in 𝓝[closure Ω] x, u_plus y < u_plus x + ε :=
      hplus_cont x hx (Iio_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hev
    have hV_mem : V ∈ uscNbhdSet Ω W x := mem_uscNbhdSet_iff.mpr
      ⟨hV_open, hxV, M, by rintro _ ⟨y, ⟨_, hyΩ⟩, rfl⟩; exact (abs_le.mp (hM y hyΩ)).2⟩
    obtain ⟨y₀, hy₀V, hy₀Ω⟩ := mem_closure_iff.mp hx V hV_open hxV
    have hsup_le : sSup (W '' (V ∩ Ω)) ≤ u_plus x + ε := by
      refine csSup_le ⟨W y₀, y₀, ⟨hy₀V, hy₀Ω⟩, rfl⟩ ?_
      rintro r ⟨y, ⟨hyV, hyΩ⟩, rfl⟩
      have h1 : u_plus y < u_plus x + ε := hV_sub hyV (subset_closure hyΩ)
      linarith [(hbd y hyΩ).2]
    have hbdd : BddBelow ((fun U : Set H ↦ sSup (W '' (U ∩ Ω))) '' uscNbhdSet Ω W x) := by
      refine ⟨-M, ?_⟩
      rintro r ⟨U, hU, rfl⟩
      obtain ⟨hU_open, hxU, hU_bdd⟩ := mem_uscNbhdSet_iff.mp hU
      obtain ⟨y, hyU, hyΩ⟩ := mem_closure_iff.mp hx U hU_open hxU
      exact (abs_le.mp (hM y hyΩ)).1.trans (le_csSup hU_bdd ⟨y, ⟨hyU, hyΩ⟩, rfl⟩)
    have hle_usc := (csInf_le hbdd ⟨V, hV_mem, rfl⟩).trans hsup_le
    rw [← uscEnvelope_apply] at hle_usc
    exact hle_usc

/-- **Perron Dirichlet existence and uniqueness theorem**: on a bounded open subset `Ω` of a
finite-dimensional real inner product space `H`, if `F` satisfies the Crandall–Ishii–Lions
comparison hypotheses and degenerate ellipticity, and `u_minus, u_plus` are continuous on
`closure Ω` serving as sub- and supersolution barriers matching Dirichlet boundary data `g` on
`frontier Ω`, then `u_sol := uscEnvelope Ω (perronEnvelope F Ω u_minus u_plus)` is continuous on
`closure Ω`, is the unique viscosity solution of `F = 0` on `Ω` agreeing with `g` on
`frontier Ω`. -/
theorem dirichlet_existsUnique_of_barriers
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Ω : Set H} (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF_cont : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_ell : IsDegenerateEllipticPDE F)
    {γ : ℝ} (hγ : 0 < γ)
    (hF_prop : ∀ x ∈ Ω, ∀ (r s : ℝ) (p : H) (X : H →L[ℝ] H),
      s ≤ r → γ * (r - s) ≤ F x r p X - F x s p X)
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    (hF_cil : IsCILStructuralModulus F Ω ω)
    {u_minus u_plus g : H → ℝ}
    (hu_minus_cont : ContinuousOn u_minus (closure Ω))
    (hu_plus_cont : ContinuousOn u_plus (closure Ω))
    (hu_minus_sub : IsViscositySubsolution F Ω u_minus)
    (hu_plus_sup : IsViscositySupersolution F Ω u_plus)
    (hbd_minus : EqOn u_minus g (frontier Ω))
    (hbd_plus : EqOn u_plus g (frontier Ω)) :
    let u_sol := uscEnvelope Ω (perronEnvelope F Ω u_minus u_plus)
    ContinuousOn u_sol (closure Ω) ∧ IsViscositySolution F Ω u_sol ∧
      EqOn u_sol g (frontier Ω) ∧
      ∀ v : H → ℝ, ContinuousOn v (closure Ω) → IsViscositySolution F Ω v →
        EqOn v g (frontier Ω) → EqOn v u_sol (closure Ω) := by
  intro u_sol
  have hle_cl : ∀ x ∈ closure Ω, u_minus x ≤ u_plus x :=
    comparison_bounded hΩ hΩ_bdd hF_cont hγ hF_prop hω hF_cil hu_minus_cont hu_plus_cont
      hu_minus_sub hu_plus_sup fun x hx ↦ by rw [hbd_minus hx, hbd_plus hx]
  have hle_Ω : ∀ x ∈ Ω, u_minus x ≤ u_plus x := fun x hx ↦ hle_cl x (subset_closure hx)
  have hu_minus_loc := isLocallyBoundedOn_of_continuousOn hΩ (hu_minus_cont.mono subset_closure)
  have hu_plus_loc := isLocallyBoundedOn_of_continuousOn hΩ (hu_plus_cont.mono subset_closure)
  obtain ⟨hEq_W, _, hW_sub⟩ := isViscositySubsolution_perronEnvelope hF_cont hΩ
    (hu_minus_cont.mono subset_closure).upperSemicontinuousOn hu_minus_loc hu_minus_sub
    (hu_plus_cont.mono subset_closure).upperSemicontinuousOn hu_plus_loc hle_Ω
  have hW_sup := isViscositySupersolution_lscEnvelope_perronEnvelope hF_cont hF_ell hΩ
    (hu_minus_cont.mono subset_closure).upperSemicontinuousOn hu_minus_loc hu_minus_sub
    (hu_plus_cont.mono subset_closure) hu_plus_sup hle_Ω
  by_cases hΩ_ne : Ω.Nonempty
  · obtain ⟨M₁, hM₁⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hu_minus_cont
    obtain ⟨M₂, hM₂⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hu_plus_cont
    have hne : (perronAdmissible F Ω u_minus u_plus).Nonempty :=
      ⟨u_minus, mem_perronAdmissible_iff.mpr
        ⟨(hu_minus_cont.mono subset_closure).upperSemicontinuousOn, hu_minus_sub,
          fun x hx ↦ ⟨le_rfl, hle_Ω x hx⟩⟩⟩
    have hW_bd : ∀ y ∈ Ω, u_minus y ≤ perronEnvelope F Ω u_minus u_plus y ∧
        perronEnvelope F Ω u_minus u_plus y ≤ u_plus y := fun y hy ↦ perronEnvelope_bounds hne hy
    have hM_W : ∀ y ∈ Ω, |perronEnvelope F Ω u_minus u_plus y| ≤ max M₁ M₂ := fun y hy ↦ by
      have ha1 := abs_le.mp (Real.norm_eq_abs _ ▸ hM₁ y (subset_closure hy))
      have ha2 := abs_le.mp (Real.norm_eq_abs _ ▸ hM₂ y (subset_closure hy))
      have h3 := hW_bd y hy
      exact abs_le.mpr ⟨by linarith [le_max_left M₁ M₂], by linarith [le_max_right M₁ M₂]⟩
    have hbd_cl : ∀ x ∈ closure Ω,
        u_minus x ≤ lscEnvelope Ω (perronEnvelope F Ω u_minus u_plus) x ∧
        u_sol x ≤ u_plus x := fun x hx ↦
      envelope_bounds_on_closure hM_W hW_bd hu_minus_cont hu_plus_cont hx
    have hbd_front : ∀ x ∈ frontier Ω,
        u_sol x ≤ lscEnvelope Ω (perronEnvelope F Ω u_minus u_plus) x := fun x hx ↦ by
      have hxcl := frontier_subset_closure hx
      have h1 := (hbd_cl x hxcl).2
      have h2 := (hbd_cl x hxcl).1
      rw [hbd_plus hx] at h1; rw [hbd_minus hx] at h2; exact h1.trans h2
    have hcmp := comparison_bounded_semicontinuous hΩ hΩ_bdd hF_cont hγ hF_prop hω hF_cil
      (upperSemicontinuousOn_closure_uscEnvelope hM_W)
      (lowerSemicontinuousOn_closure_lscEnvelope hM_W)
      ((isViscositySubsolution_congr hEq_W.symm).mp hW_sub) hW_sup hbd_front
    have heq_lsc_usc : EqOn (lscEnvelope Ω (perronEnvelope F Ω u_minus u_plus)) u_sol (closure Ω) :=
      fun x hx ↦ le_antisymm (lscEnvelope_le_uscEnvelope_closure hM_W hx) (hcmp x hx)
    have hlsc_sol : LowerSemicontinuousOn u_sol (closure Ω) := fun x hx a ha ↦ by
      have h1 := lowerSemicontinuousOn_closure_lscEnvelope hM_W x hx a
        (by change a < lscEnvelope Ω _ x; rw [heq_lsc_usc hx]; exact ha)
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1] with y hy hycl
      change a < u_sol y; rw [← heq_lsc_usc hycl]; exact hy hycl
    have hu_cont : ContinuousOn u_sol (closure Ω) :=
      continuousOn_iff_lower_upperSemicontinuousOn.mpr
        ⟨hlsc_sol, upperSemicontinuousOn_closure_uscEnvelope hM_W⟩
    have hu_sol_pde : IsViscositySolution F Ω u_sol :=
      isViscositySolution_iff.mpr ⟨(isViscositySubsolution_congr hEq_W.symm).mp hW_sub,
        (isViscositySupersolution_congr (heq_lsc_usc.mono subset_closure)).mp hW_sup⟩
    have hu_front : EqOn u_sol g (frontier Ω) := fun x hx ↦ by
      have hxcl := frontier_subset_closure hx
      have h1 := (hbd_cl x hxcl).1.trans (lscEnvelope_le_uscEnvelope_closure hM_W hxcl)
      have h2 := (hbd_cl x hxcl).2
      rw [hbd_minus hx] at h1; rw [hbd_plus hx] at h2; exact le_antisymm h2 h1
    refine ⟨hu_cont, hu_sol_pde, hu_front, fun v hv_cont hv_sol hv_bd x hx ↦ ?_⟩
    exact le_antisymm
      (comparison_bounded hΩ hΩ_bdd hF_cont hγ hF_prop hω hF_cil hv_cont hu_cont
        (isViscositySolution_iff.mp hv_sol).1 (isViscositySolution_iff.mp hu_sol_pde).2
        (fun y hy ↦ by rw [hv_bd hy, hu_front hy]) x hx)
      (comparison_bounded hΩ hΩ_bdd hF_cont hγ hF_prop hω hF_cil hu_cont hv_cont
        (isViscositySolution_iff.mp hu_sol_pde).1 (isViscositySolution_iff.mp hv_sol).2
        (fun y hy ↦ by rw [hu_front hy, hv_bd hy]) x hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hΩ_ne; subst hΩ_ne
    rw [closure_empty, frontier_empty]
    refine ⟨continuousOn_empty _, isViscositySolution_iff.mpr
      ⟨isViscositySubsolution_iff.mpr fun _ hx ↦ (Set.notMem_empty _ hx).elim,
       isViscositySupersolution_iff.mpr fun _ hx ↦ (Set.notMem_empty _ hx).elim⟩,
      eqOn_empty _ _, fun _ _ _ _ ↦ eqOn_empty _ _⟩

end PerronMethod

end Optimization
