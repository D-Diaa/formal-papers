/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.LimitingCalculus
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Extended-Real Subdifferential Regularity and Regular Calculus

Extended-real subdifferential regularity (`VariationalAnalysis.IsEpiSubdiffRegularAt`,
Rockafellar–Wets Def. 7.25), finite-dimensional equivalences with Clarke regularity and
Fréchet/limiting coincidence (Rockafellar–Wets Thm. 8.30, Cor. 8.11, Thm. 9.16), exact sum,
nonnegative scaling, and finite pointwise maximum calculus rules for `IsClarkeRegularAt`, and
concrete 1D/2D witnesses.

## Main declarations

- `VariationalAnalysis.IsEpiSubdiffRegularAt`: extended-real subdifferential regularity of
  `φ : E → EReal` at `x : E` via normal regularity of `epigraph φ` at `(x, (φ x).toReal)`.
- `VariationalAnalysis.IsClarkeRegularAt.tendsto_slope`,
  `VariationalAnalysis.IsClarkeRegularAt.toReal_clarkeDirDeriv_eq_of_tendsto`,
  `VariationalAnalysis.isClarkeRegularAt_of_hasStrictFDerivAt`,
  `VariationalAnalysis.isClarkeRegularAt_of_contDiffAt`,
  `VariationalAnalysis.isClarkeRegularAt_of_clarkeSubdiff_eq_frechetSubdiff`,
  `VariationalAnalysis.isClarkeRegularAt_of_convexOn_of_continuousAt`,
  `VariationalAnalysis.IsClarkeRegularAt.smul_of_nonneg`,
  `VariationalAnalysis.IsClarkeRegularAt.add`,
  `VariationalAnalysis.IsClarkeRegularAt.clarkeDirDeriv_add`,
  `VariationalAnalysis.clarkeSubdiff_add_subset_of_finiteDimensional`,
  `VariationalAnalysis.clarkeSubdiff_add_eq_of_isClarkeRegularAt`,
  `VariationalAnalysis.clarkeGradSubdiff_add_eq_of_isClarkeRegularAt`,
  `VariationalAnalysis.IsClarkeRegularAt.sup'`,
  `VariationalAnalysis.clarkeSubdiff_sup'_subset_of_finiteDimensional`,
  `VariationalAnalysis.clarkeSubdiff_sup'_eq_convexHull_of_isClarkeRegularAt`,
  `VariationalAnalysis.clarkeGradSubdiff_sup'_eq_convexHull_of_isClarkeRegularAt`,
  `VariationalAnalysis.clarkeSubdiff_subset_frechetSubdiff_of_isClarkeRegularAt`,
  `VariationalAnalysis.isClarkeRegularAt_iff_clarkeSubdiff_eq_frechetSubdiff`.
- `VariationalAnalysis.isEpiSubdiffRegularAt_charIndicator_iff_isNormallyRegularAt`,
  `VariationalAnalysis.isEpiSubdiffRegularAt_iff_limitingSubdiff_eq_and_horizon`,
  `VariationalAnalysis.IsEpiSubdiffRegularAt.erealClarkeSubdiff_eq_frechetSubdiff`,
  `VariationalAnalysis.isClarkeRegularAt_iff_isEpiSubdiffRegularAt_coe`,
  `VariationalAnalysis.isClarkeRegularAt_iff_limitingSubdiff_eq_frechetSubdiff`,
  `VariationalAnalysis.isClarkeRegularAt_iff_clarkeGradSubdiff_eq_innerFrechetSubdiff`.
- `VariationalAnalysis.not_clarkeSubdiff_add_eq_abs_neg_abs`,
  `VariationalAnalysis.isClarkeRegularAt_eucl2_max_witness`,
  `VariationalAnalysis.isEpiSubdiffRegularAt_charIndicator_Ici_zero`,
  `VariationalAnalysis.not_isEpiSubdiffRegularAt_charIndicator_coordAxesSet_zero`,
  `VariationalAnalysis.not_isEpiSubdiffRegularAt_coe_neg_abs_zero`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

private lemma innerSL_toDual_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm ξ) = ξ := by
  rw [← toDual_eq_innerSL, LinearIsometryEquiv.apply_symm_apply]

private lemma toDual_preimage_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Set (H →L[ℝ] ℝ)) :
    {g : H | innerSL ℝ g ∈ S} = (InnerProductSpace.toDual ℝ H) ⁻¹' S := by
  ext g; simp [toDual_eq_innerSL]

private lemma toDual_preimage_convexHull {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Set (H →L[ℝ] ℝ)) :
    (InnerProductSpace.toDual ℝ H) ⁻¹' convexHull ℝ S =
      convexHull ℝ ((InnerProductSpace.toDual ℝ H) ⁻¹' S) := by
  let Φ := InnerProductSpace.toDual ℝ H
  have hpre (T : Set (H →L[ℝ] ℝ)) : Φ ⁻¹' T = Φ.symm '' T := by
    ext g; exact ⟨fun hg ↦ ⟨Φ g, hg, Φ.symm_apply_apply g⟩, by rintro ⟨ξ, hξ, rfl⟩; simpa using hξ⟩
  rw [hpre, hpre]; exact Φ.toLinearEquiv.symm.toLinearMap.image_convexHull S

private lemma exists_eval_eq_of_dual_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : (E →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ v : E, ∀ ξ : E →L[ℝ] ℝ, Λ ξ = ξ v :=
  let g := Λ.toLinearMap.comp
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap
  ⟨(Module.evalEquiv ℝ E).symm g, fun ξ ↦ (Module.apply_evalEquiv_symm_apply ℝ E ξ g).symm⟩

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f L x) :
    IsLocallyLipschitzAt f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound zero_lt_one)
  refine ⟨‖L‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩
  have hbd : |f y - f z - L (y - z)| ≤ ‖y - z‖ := by
    have hmem : (y, z) ∈ Metric.ball (x, x) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
    simpa [one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |f y - f z| ≤ |f y - f z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (f y - f z - L (y - z)) (L (y - z))
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

private lemma tendsto_line_nhdsGT {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using hcont.tendsto (0 : ℝ)
  exact h0.mono_left nhdsWithin_le_nhds

private lemma ereal_limsup_le_of_eventually_le' {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma limsup_slice_le_clarkeDirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (x v : E) :
    Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      clarkeDirDeriv f x v := by
  rw [clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
  refine sInf_le_sInf fun a ha ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_const_nhds.prodMk tendsto_id
  exact hlim.eventually ha

private lemma ereal_le_limsup_slice_of_tendsto {f : ℝ → ℝ} {l : ℝ}
    (hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 l)) :
    (l : EReal) ≤ Filter.limsup (fun t : ℝ ↦ ((f t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
  have hc : Tendsto (fun t : ℝ ↦ ((f t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (l : EReal)) :=
    (EReal.continuous_coe_iff.2 continuous_id).tendsto l |>.comp hlim
  exact hc.limsup_eq.symm.le

private lemma tendsto_ereal_const_mul_pos {α : Type*} {l : Filter α} {u : α → EReal}
    {a : EReal} {c : ℝ} (hc : 0 < c) (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun x ↦ (c : EReal) * u x) l (𝓝 ((c : EReal) * a)) := by
  let f : EReal → EReal := fun y ↦ (c : EReal) * y
  have hmono : StrictMono f := fun y₁ y₂ hy ↦ by
    cases y₁ with
    | bot =>
      cases y₂ with
      | bot => exact absurd hy (lt_irrefl _)
      | coe r₂ =>
        change (c : EReal) * ⊥ < (c : EReal) * (r₂ : EReal)
        rw [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul]
        exact EReal.bot_lt_coe _
      | top =>
        change (c : EReal) * ⊥ < (c : EReal) * ⊤
        rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc]
        exact bot_lt_top
    | coe r₁ =>
      cases y₂ with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | coe r₂ =>
        change (c : EReal) * (r₁ : EReal) < (c : EReal) * (r₂ : EReal)
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
        exact mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.1 hy) hc
      | top =>
        change (c : EReal) * (r₁ : EReal) < (c : EReal) * ⊤
        rw [← EReal.coe_mul, EReal.coe_mul_top_of_pos hc]
        exact EReal.coe_lt_top _
    | top => exact absurd hy (not_lt_of_ge le_top)
  let e : EReal ≃o EReal :=
    { toFun := f
      invFun := fun y ↦ ((c⁻¹ : ℝ) : EReal) * y
      left_inv := fun y ↦ by
        cases y with
        | bot => simp [f, EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
        | top => simp [f, EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]
        | coe r =>
          change ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * (r : EReal)) = (r : EReal)
          rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
      right_inv := fun y ↦ by
        cases y with
        | bot => simp [f, EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
        | top => simp [f, EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]
        | coe r =>
          change (c : EReal) * (((c⁻¹ : ℝ) : EReal) * (r : EReal)) = (r : EReal)
          rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
      map_rel_iff' := @fun x y ↦ hmono.le_iff_le }
  exact (e.continuous.tendsto a).comp hu

private lemma clm_prod_real_decomp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : (E × ℝ) →L[ℝ] ℝ) :
    Φ = (Φ.comp (ContinuousLinearMap.inl ℝ E ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      Φ (0, 1) • ContinuousLinearMap.snd ℝ E ℝ :=
  ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
    have h : (v, t) = (v, 0) + t • ((0 : E), (1 : ℝ)) := by ext <;> simp
    change Φ (v, t) = Φ (v, 0) + Φ (0, 1) * t
    conv_lhs => rw [h]
    rw [Φ.map_add, Φ.map_smul, smul_eq_mul]
    ring

private lemma clm_prod_real_eq_smul_epigraphLinear {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : (E × ℝ) →L[ℝ] ℝ} {c : ℝ} (hc : c = -(Φ (0, 1))) (hc_pos : 0 < c) :
    c⁻¹ • Φ = epigraphLinear (c⁻¹ • Φ.comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
  ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ by
    have hdecomp := congrArg (· (v, t)) (clm_prod_real_decomp Φ)
    simp only [smul_apply, epigraphLinear_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at hdecomp ⊢
    rw [hdecomp, show Φ (0, 1) = -c by linarith]
    field_simp [hc_pos.ne']
    ring

private lemma snd_nonpos_of_mem_limitingNormalCone_epigraph {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {p : E × ℝ} {Φ : (E × ℝ) →L[ℝ] ℝ}
    (hΦ : Φ ∈ limitingNormalCone (epigraph f) p) : Φ (0, 1) ≤ 0 := by
  rcases hΦ with ⟨u, η, hmem, _, hη⟩
  refine le_of_tendsto' (((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.tendsto
    Φ).comp hη) fun n ↦ ?_
  have hηn := mem_frechetNormalCone_iff_exists_pos.1 (hmem n)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := hηn.2 ε hε
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have hsub : ((u n).1, (u n).2 + t) - u n = t • ((0 : E), (1 : ℝ)) := by ext <;> simp
  have hnorm : ‖((u n).1, (u n).2 + t) - u n‖ = t := by
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, Prod.norm_def]
    simp
  have hineq := hball ((u n).1, (u n).2 + t) (hηn.1.trans (EReal.coe_le_coe_iff.2 (by linarith)))
    (hnorm.symm ▸ half_lt_self hδ)
  rw [hnorm, hsub, (η n).map_smul, smul_eq_mul] at hineq
  change (η n) (0, 1) ≤ 0 + ε
  linarith [(mul_le_mul_iff_right₀ ht).1 (by linarith : t * (η n) (0, 1) ≤ t * ε)]

private lemma isLocallyLipschitzAt_sup'Aux {E ι : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (hs : s.Nonempty) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x) :
    IsLocallyLipschitzAt (fun z ↦ s.sup' hs fun l ↦ φ l z) x := by
  classical
  have hK : ∀ l : ι, ∃ K : ℝ, ∃ U ∈ 𝓝 x, l ∈ s →
      0 ≤ K ∧ ∀ y ∈ U, ∀ z ∈ U, |φ l y - φ l z| ≤ K * ‖y - z‖ := fun l ↦ by
    by_cases hl : l ∈ s
    · obtain ⟨K, hK0, U, hU, hlip⟩ := hφ l hl
      exact ⟨K, U, hU, fun _ ↦ ⟨hK0, hlip⟩⟩
    · exact ⟨0, Set.univ, univ_mem, fun h ↦ absurd h hl⟩
  choose K U hU hspec using hK
  refine ⟨s.sup' hs K, ?_, ⋂ l ∈ s, U l, (Filter.biInter_finset_mem s).2 fun l _ ↦ hU l,
    fun y hy z hz ↦ ?_⟩
  · obtain ⟨l₀, hl₀, _⟩ := Finset.exists_mem_eq_sup' hs K
    exact (hspec l₀ hl₀).1.trans (Finset.le_sup' K hl₀)
  · simp only [mem_iInter] at hy hz
    have h1 : s.sup' hs (fun l ↦ φ l y) - s.sup' hs (fun l ↦ φ l z) ≤
        (s.sup' hs K) * ‖y - z‖ := by
      obtain ⟨l₀, hl₀, hle₀⟩ := Finset.exists_mem_eq_sup' hs (fun l ↦ φ l y)
      rw [hle₀]
      have hsub := (abs_le.1 ((hspec l₀ hl₀).2 y (hy l₀ hl₀) z (hz l₀ hl₀))).2
      have hle_z : φ l₀ z ≤ s.sup' hs fun l ↦ φ l z := Finset.le_sup' (fun l ↦ φ l z) hl₀
      have hK_le : K l₀ * ‖y - z‖ ≤ (s.sup' hs K) * ‖y - z‖ :=
        mul_le_mul_of_nonneg_right (Finset.le_sup' K hl₀) (norm_nonneg _)
      linarith
    have h2 : s.sup' hs (fun l ↦ φ l z) - s.sup' hs (fun l ↦ φ l y) ≤
        (s.sup' hs K) * ‖y - z‖ := by
      obtain ⟨l₀, hl₀, hle₀⟩ := Finset.exists_mem_eq_sup' hs (fun l ↦ φ l z)
      rw [hle₀]
      have hsub := (abs_le.1 ((hspec l₀ hl₀).2 z (hz l₀ hl₀) y (hy l₀ hl₀))).2
      rw [norm_sub_rev] at hsub
      have hle_y : φ l₀ y ≤ s.sup' hs fun l ↦ φ l y := Finset.le_sup' (fun l ↦ φ l y) hl₀
      have hK_le : K l₀ * ‖y - z‖ ≤ (s.sup' hs K) * ‖y - z‖ :=
        mul_le_mul_of_nonneg_right (Finset.le_sup' K hl₀) (norm_nonneg _)
      linarith
    exact abs_le.2 ⟨by linarith, h1⟩

private lemma activeFinset_nonempty_aux {E ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (φ : ι → E → ℝ) (x : E) :
    (s.filter (fun l ↦ φ l x = s.sup' hs fun j ↦ φ j x)).Nonempty := by
  obtain ⟨l₀, hl₀, hle₀⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j x)
  exact ⟨l₀, Finset.mem_filter.2 ⟨hl₀, hle₀.symm⟩⟩

private lemma clarkeDirDeriv_sup'_le_aux {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (hs : s.Nonempty) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x) (v : E) :
    (clarkeDirDeriv (fun z ↦ s.sup' hs fun l ↦ φ l z) x v).toReal ≤
      (s.filter (fun l ↦ φ l x = s.sup' hs fun j ↦ φ j x)).sup'
        (activeFinset_nonempty_aux s hs φ x)
        (fun l ↦ (clarkeDirDeriv (φ l) x v).toReal) := by
  classical
  let Φ : E → ℝ := fun z ↦ s.sup' hs fun l ↦ φ l z
  let s_act : Finset ι := s.filter (fun l ↦ φ l x = Φ x)
  have hs_act : s_act.Nonempty := activeFinset_nonempty_aux s hs φ x
  obtain ⟨K_Φ, hK_Φ⟩ := isLocallyLipschitzAt_sup'Aux s hs hφ
  have hact_nhds : ∀ᶠ z in 𝓝 x, Φ z = s_act.sup' hs_act fun l ↦ φ l z := by
    have hall : ∀ᶠ z in 𝓝 x, ∀ l ∈ s, φ l x ≠ Φ x → φ l z < Φ z :=
      (Filter.eventually_all_finset s).2 fun l hl ↦ by
        by_cases heq : φ l x = Φ x
        · exact Eventually.of_forall fun _ hne ↦ absurd heq hne
        · have hlt : φ l x < Φ x := lt_of_le_of_ne (Finset.le_sup' (fun j ↦ φ j x) hl) heq
          have hpair : Tendsto (fun z ↦ (φ l z, Φ z)) (𝓝 x) (𝓝 (φ l x, Φ x)) :=
            (hφ l hl).continuousAt.tendsto.prodMk_nhds hK_Φ.continuousAt.tendsto
          exact (hpair.eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds hlt)).mono
            fun _ hz _ ↦ hz
    filter_upwards [hall] with z hz
    refine le_antisymm (Finset.sup'_le hs _ fun l hl ↦ ?_)
      (Finset.sup'_le hs_act _ fun l hl ↦ Finset.le_sup' (fun j ↦ φ j z) (Finset.mem_filter.1 hl).1)
    by_cases heq : φ l x = Φ x
    · exact Finset.le_sup' (fun j ↦ φ j z) (Finset.mem_filter.2 ⟨hl, heq⟩)
    · have hle_z : φ l z ≤ Φ z := (hz l hl heq).le
      obtain ⟨l₀, hl₀, hle₀⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j z)
      by_cases hl₀_act : φ l₀ x = Φ x
      · exact hle_z.trans_eq hle₀ |>.trans
          (Finset.le_sup' (fun j ↦ φ j z) (Finset.mem_filter.2 ⟨hl₀, hl₀_act⟩))
      · exact False.elim (not_lt.2 (Finset.le_sup' (fun j ↦ φ j z) hl) (by
          have h1 := hz l₀ hl₀ hl₀_act; linarith))
  have h_shear : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have h0 : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (x, (0 : ℝ))
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  let M : ℝ := s_act.sup' hs_act fun l ↦ (clarkeDirDeriv (φ l) x v).toReal
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmax_ev : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      (Φ (p.1 + p.2 • v) - Φ p.1) / p.2 ≤
        s_act.sup' hs_act fun l ↦ (φ l (p.1 + p.2 • v) - φ l p.1) / p.2 := by
    filter_upwards [h_shear.eventually hact_nhds,
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp1 hp2
    rw [hp1]
    obtain ⟨l₀, hl₀, hle₀⟩ := Finset.exists_mem_eq_sup' hs_act fun l ↦ φ l (p.1 + p.2 • v)
    refine le_trans ?_ (Finset.le_sup' (fun l ↦ (φ l (p.1 + p.2 • v) - φ l p.1) / p.2) hl₀)
    have hle_p1 : φ l₀ p.1 ≤ Φ p.1 :=
      Finset.le_sup' (fun l ↦ φ l p.1) (Finset.mem_filter.1 hl₀).1
    rw [hle₀]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hp2.2)
  have hall_l : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), ∀ l ∈ s_act,
      (φ l (p.1 + p.2 • v) - φ l p.1) / p.2 ≤ (clarkeDirDeriv (φ l) x v).toReal + ε :=
    (Filter.eventually_all_finset s_act).2 fun l hl ↦ by
      obtain ⟨_, hKl⟩ := hφ l (Finset.mem_filter.1 hl).1
      have hlt : clarkeDirDeriv (φ l) x v <
          (((clarkeDirDeriv (φ l) x v).toReal + ε : ℝ) : EReal) := by
        conv_lhs => rw [← hKl.coe_toReal_clarkeDirDeriv v]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [eventually_lt_of_limsup_lt hlt] with p hp
      exact (EReal.coe_lt_coe_iff.1 hp).le
  have hdir_le : clarkeDirDeriv Φ x v ≤ ((M + ε : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually_le' ?_
    filter_upwards [hmax_ev, hall_l] with p hmax hall
    rw [EReal.coe_le_coe_iff]
    refine hmax.trans (Finset.sup'_le hs_act _ fun l hl ↦ ?_)
    have h_le_M : (clarkeDirDeriv (φ l) x v).toReal ≤ M :=
      Finset.le_sup' (fun j ↦ (clarkeDirDeriv (φ j) x v).toReal) hl
    linarith [hall l hl]
  rw [← EReal.coe_le_coe_iff, hK_Φ.coe_toReal_clarkeDirDeriv v]
  exact hdir_le

/-! ### Extended-Real Subdifferential Regularity and Directional Slopes -/

section Definitions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional slope convergence in `ℝ` for a locally Lipschitz Clarke-regular function at `x`. -/
theorem IsClarkeRegularAt.tendsto_slope {f : E → ℝ} {x : E}
    (hf_lip : IsLocallyLipschitzAt f x) (hf : IsClarkeRegularAt f x) (v : E) :
    Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv f x v).toReal) := by
  have hr := (isClarkeRegularAt_iff_hasRightDirDerivAt hf_lip).1 hf v
  rwa [hasRightDirDerivAt_iff] at hr

/-- Identification of `(clarkeDirDeriv f x v).toReal` with any directional derivative limit under
`IsLocallyLipschitzAt f x` and `IsClarkeRegularAt f x`. -/
theorem IsClarkeRegularAt.toReal_clarkeDirDeriv_eq_of_tendsto {f : E → ℝ} {x v : E} {l : ℝ}
    (hf_lip : IsLocallyLipschitzAt f x) (hf : IsClarkeRegularAt f x)
    (hl : Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 l)) :
    (clarkeDirDeriv f x v).toReal = l :=
  tendsto_nhds_unique (hf.tendsto_slope hf_lip v) hl

/-- **Extended-real subdifferential regularity** of `φ : E → EReal` at `x : E` (Rockafellar–Wets
Def. 7.25): `φ x` is finite and `epigraph φ` is normally regular at `(x, (φ x).toReal)`. -/
@[expose] def IsEpiSubdiffRegularAt (φ : E → EReal) (x : E) : Prop :=
  φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ IsNormallyRegularAt (epigraph φ) (x, (φ x).toReal)

/-- Definitional unfolding of `VariationalAnalysis.IsEpiSubdiffRegularAt`. -/
theorem isEpiSubdiffRegularAt_def (φ : E → EReal) (x : E) :
    IsEpiSubdiffRegularAt φ x =
      (φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ IsNormallyRegularAt (epigraph φ) (x, (φ x).toReal)) := rfl

/-- Logical characterization of `VariationalAnalysis.IsEpiSubdiffRegularAt`. -/
@[simp, grind =]
theorem isEpiSubdiffRegularAt_iff {φ : E → EReal} {x : E} :
    IsEpiSubdiffRegularAt φ x ↔
      φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ IsNormallyRegularAt (epigraph φ) (x, (φ x).toReal) := Iff.rfl

/-- Epigraphical subdifferential regularity at `x` implies `φ x ≠ ⊥`. -/
theorem IsEpiSubdiffRegularAt.ne_bot {φ : E → EReal} {x : E} (hφ : IsEpiSubdiffRegularAt φ x) :
    φ x ≠ ⊥ := hφ.1

/-- Epigraphical subdifferential regularity at `x` implies `φ x ≠ ⊤`. -/
theorem IsEpiSubdiffRegularAt.ne_top {φ : E → EReal} {x : E} (hφ : IsEpiSubdiffRegularAt φ x) :
    φ x ≠ ⊤ := hφ.2.1

/-- Epigraphical subdifferential regularity at `x` implies normal regularity of `epigraph φ` at
`(x, (φ x).toReal)`. -/
theorem IsEpiSubdiffRegularAt.isNormallyRegularAt {φ : E → EReal} {x : E}
    (hφ : IsEpiSubdiffRegularAt φ x) :
    IsNormallyRegularAt (epigraph φ) (x, (φ x).toReal) := hφ.2.2

end Definitions

/-! ### Clarke Regularity Calculus Rules -/

section SeminormedCalculus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every strictly Fréchet differentiable function at `x` on a real normed space is Clarke regular
at `x`. -/
theorem isClarkeRegularAt_of_hasStrictFDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : F → ℝ} {f' : F →L[ℝ] ℝ} {x : F}
    (hf : HasStrictFDerivAt f f' x) : IsClarkeRegularAt f x :=
  (hasStrongDerivAt_of_hasStrictFDerivAt hf).isClarkeRegularAt

/-- Every `C¹` function at `x` on a real normed space is Clarke regular at `x`. -/
theorem isClarkeRegularAt_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 1 f x) :
    IsClarkeRegularAt f x :=
  isClarkeRegularAt_of_hasStrictFDerivAt (hf.hasStrictFDerivAt_fderiv one_ne_zero)

/-- If `f` is locally Lipschitz at `x` and `clarkeSubdiff f x = frechetSubdiff (coe ∘ f) x`, then
`f` is Clarke regular at `x`. -/
theorem isClarkeRegularAt_of_clarkeSubdiff_eq_frechetSubdiff {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x)
    (heq : clarkeSubdiff f x = frechetSubdiff (fun z ↦ (f z : EReal)) x) :
    IsClarkeRegularAt f x := by
  obtain ⟨K, hK⟩ := hf
  refine (isClarkeRegularAt_iff_hasRightDirDerivAt ⟨K, hK⟩).2 fun v ↦ ?_
  rw [hasRightDirDerivAt_iff]
  let M : ℝ := (clarkeDirDeriv f x v).toReal
  have hM_lt : ∀ ε > (0 : ℝ),
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (f (x + t • v) - f x) / t < M + ε := fun ε hε ↦ by
    have hlt : Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) < ((M + ε : ℝ) : EReal) := by
      refine (limsup_slice_le_clarkeDirDeriv f x v).trans_lt ?_
      rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]
      dsimp [M]; linarith
    filter_upwards [eventually_lt_of_limsup_lt hlt] with t ht
    exact EReal.coe_lt_coe_iff.1 ht
  have hM_ge : ∀ ε > (0 : ℝ),
      ∀ᶠ t in 𝓝[>] (0 : ℝ), M - ε ≤ (f (x + t • v) - f x) / t := fun ε hε ↦ by
    obtain ⟨ξ, hξ, hξv⟩ := hK.exists_mem_clarkeSubdiff_apply_eq v
    rw [heq, mem_frechetSubdiff_coe_iff] at hξ
    have hξv_r : ξ v = M := by
      dsimp [M]; rw [← EReal.toReal_coe (ξ v), hξv]
    let ε' : ℝ := ε / (‖v‖ + 1)
    filter_upwards [(tendsto_line_nhdsGT x v).eventually (hξ ε' (div_pos hε (by positivity))),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht_pos
    have ht0 : 0 < t := ht_pos
    rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht0.le] at ht
    have hbd : ε' * ‖v‖ ≤ ε := by
      dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
    rw [le_div_iff₀ ht0]
    nlinarith [hξv_r, mul_le_mul_of_nonneg_left hbd ht0.le]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hM_lt ε hε, hM_ge (ε / 2) (half_pos hε)] with t hlt hge
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Every convex function `f` continuous at `x` on a real normed space is Clarke regular at `x`. -/
theorem isClarkeRegularAt_of_convexOn_of_continuousAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : F → ℝ} {x : F} (hf : ConvexOn ℝ Set.univ f)
    (hcont : ContinuousAt f x) : IsClarkeRegularAt f x := by
  refine isClarkeRegularAt_of_clarkeSubdiff_eq_frechetSubdiff
    (isLocallyLipschitzAt_of_convexOn_of_continuousAt hf hcont) ?_
  refine Subset.antisymm ?_ (frechetSubdiff_coe_subset_clarkeSubdiff f x)
  rw [clarkeSubdiff_eq_subdifferential_of_convexOn hf hcont]
  exact subdifferential_subset_frechetSubdiff

/-- Nonnegative scalar multiplication preserves `IsClarkeRegularAt`. -/
theorem IsClarkeRegularAt.smul_of_nonneg {f : E → ℝ} {x : E} {c : ℝ}
    (hc : 0 ≤ c) (hf : IsClarkeRegularAt f x) : IsClarkeRegularAt (c • f) x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · intro v
    rw [zero_smul]
    simp [clarkeDirDeriv_zero_left]
  · intro v
    rw [clarkeDirDeriv_smul_left_of_pos hc_pos x v]
    have hmul : (fun t : ℝ ↦ ((((c • f) (x + t • v) - (c • f) x) / t : ℝ) : EReal)) =
        fun t : ℝ ↦ (c : EReal) * (((f (x + t • v) - f x) / t : ℝ) : EReal) := by
      ext t
      rw [← EReal.coe_mul]
      congr 1
      change (c * f (x + t • v) - c * f x) / t = c * ((f (x + t • v) - f x) / t)
      ring
    rw [hmul]
    exact tendsto_ereal_const_mul_pos hc_pos (hf v)

/-- Sum of two locally Lipschitz Clarke-regular functions is Clarke regular at `x`. -/
theorem IsClarkeRegularAt.add {f₁ f₂ : E → ℝ} {x : E}
    (hf₁_lip : IsLocallyLipschitzAt f₁ x) (hf₁ : IsClarkeRegularAt f₁ x)
    (hf₂_lip : IsLocallyLipschitzAt f₂ x) (hf₂ : IsClarkeRegularAt f₂ x) :
    IsClarkeRegularAt (f₁ + f₂) x := by
  obtain ⟨K₁, hK₁⟩ := hf₁_lip
  obtain ⟨K₂, hK₂⟩ := hf₂_lip
  have hsum_lip := hK₁.add hK₂
  have hlim_sum (v : E) :
      Tendsto (fun t : ℝ ↦ ((f₁ + f₂) (x + t • v) - (f₁ + f₂) x) / t) (𝓝[>] (0 : ℝ))
        (𝓝 ((clarkeDirDeriv f₁ x v).toReal + (clarkeDirDeriv f₂ x v).toReal)) := by
    simpa [Pi.add_apply, add_sub_add_comm, add_div] using
      (hf₁.tendsto_slope hK₁.isLocallyLipschitzAt v).add
        (hf₂.tendsto_slope hK₂.isLocallyLipschitzAt v)
  have hdir_eq (v : E) :
      (clarkeDirDeriv (f₁ + f₂) x v).toReal =
        (clarkeDirDeriv f₁ x v).toReal + (clarkeDirDeriv f₂ x v).toReal := by
    have hle := toReal_clarkeDirDeriv_add_le_add hK₁.isLocallyLipschitzAt
      hK₂.isLocallyLipschitzAt v
    have hge : (clarkeDirDeriv f₁ x v).toReal + (clarkeDirDeriv f₂ x v).toReal ≤
        (clarkeDirDeriv (f₁ + f₂) x v).toReal := by
      rw [← EReal.coe_le_coe_iff, hsum_lip.coe_toReal_clarkeDirDeriv v]
      exact (ereal_le_limsup_slice_of_tendsto (hlim_sum v)).trans
        (limsup_slice_le_clarkeDirDeriv (f₁ + f₂) x v)
    exact le_antisymm hle hge
  refine (isClarkeRegularAt_iff_hasRightDirDerivAt hsum_lip.isLocallyLipschitzAt).2 fun v ↦ ?_
  rw [hasRightDirDerivAt_iff, hdir_eq v]
  exact hlim_sum v

/-- Exact additivity of `clarkeDirDeriv` at a point where both summands are locally Lipschitz and
Clarke regular. -/
theorem IsClarkeRegularAt.clarkeDirDeriv_add {f₁ f₂ : E → ℝ} {x : E}
    (hf₁_lip : IsLocallyLipschitzAt f₁ x) (hf₁ : IsClarkeRegularAt f₁ x)
    (hf₂_lip : IsLocallyLipschitzAt f₂ x) (hf₂ : IsClarkeRegularAt f₂ x) (v : E) :
    clarkeDirDeriv (f₁ + f₂) x v = clarkeDirDeriv f₁ x v + clarkeDirDeriv f₂ x v := by
  obtain ⟨_, hK₁⟩ := hf₁_lip
  obtain ⟨_, hK₂⟩ := hf₂_lip
  obtain ⟨_, hKs⟩ := hK₁.isLocallyLipschitzAt.add hK₂.isLocallyLipschitzAt
  have hlim_sum : Tendsto (fun t : ℝ ↦ ((f₁ + f₂) (x + t • v) - (f₁ + f₂) x) / t)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((clarkeDirDeriv f₁ x v).toReal + (clarkeDirDeriv f₂ x v).toReal)) := by
    simpa [Pi.add_apply, add_sub_add_comm, add_div] using
      (hf₁.tendsto_slope hK₁.isLocallyLipschitzAt v).add
        (hf₂.tendsto_slope hK₂.isLocallyLipschitzAt v)
  have hreal := (hf₁.add hK₁.isLocallyLipschitzAt hK₂.isLocallyLipschitzAt
    hf₂).toReal_clarkeDirDeriv_eq_of_tendsto hKs.isLocallyLipschitzAt hlim_sum
  rw [← hKs.coe_toReal_clarkeDirDeriv v, hreal, EReal.coe_add,
    hK₁.coe_toReal_clarkeDirDeriv v, hK₂.coe_toReal_clarkeDirDeriv v]

/-- Finite pointwise maximum of locally Lipschitz functions which are Clarke regular on the active
index set is Clarke regular, with `clarkeDirDeriv` equal to the active maximum. -/
theorem IsClarkeRegularAt.sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x)
    (hreg : ∀ l ∈ s, φ l x = (s.sup' hs fun j ↦ φ j x) → IsClarkeRegularAt (φ l) x) :
    IsClarkeRegularAt (fun z ↦ s.sup' hs fun l ↦ φ l z) x ∧
      ∀ v : E, clarkeDirDeriv (fun z ↦ s.sup' hs fun l ↦ φ l z) x v =
        (s.filter (fun l ↦ φ l x = s.sup' hs fun j ↦ φ j x)).sup'
          (by
            obtain ⟨l₀, hl₀, hle₀⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j x)
            exact ⟨l₀, Finset.mem_filter.2 ⟨hl₀, hle₀.symm⟩⟩)
          (fun l ↦ clarkeDirDeriv (φ l) x v) := by
  classical
  let s_act : Finset ι := s.filter (fun l ↦ φ l x = s.sup' hs fun j ↦ φ j x)
  have hs_act : s_act.Nonempty := activeFinset_nonempty_aux s hs φ x
  let Φ : E → ℝ := fun z ↦ s.sup' hs fun l ↦ φ l z
  obtain ⟨K_Φ, hK_Φ⟩ := isLocallyLipschitzAt_sup'Aux s hs hφ
  have hsup_real (v : E) :
      (clarkeDirDeriv Φ x v).toReal =
        s_act.sup' hs_act fun l ↦ (clarkeDirDeriv (φ l) x v).toReal := by
    have hle_M := clarkeDirDeriv_sup'_le_aux s hs hφ v
    obtain ⟨l₀, hl₀, hM_eq⟩ :=
      Finset.exists_mem_eq_sup' hs_act fun l ↦ (clarkeDirDeriv (φ l) x v).toReal
    have hl₀_mem := Finset.mem_filter.1 hl₀
    have hreg₀ := hreg l₀ hl₀_mem.1 hl₀_mem.2
    have hge_M : s_act.sup' hs_act (fun l ↦ (clarkeDirDeriv (φ l) x v).toReal) ≤
        (clarkeDirDeriv Φ x v).toReal := by
      rw [hM_eq, ← EReal.coe_le_coe_iff, hK_Φ.coe_toReal_clarkeDirDeriv v]
      refine (ereal_le_limsup_slice_of_tendsto (hreg₀.tendsto_slope (hφ l₀ hl₀_mem.1) v)).trans ?_
      refine (Filter.limsup_le_limsup ?_).trans (limsup_slice_le_clarkeDirDeriv Φ x v)
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      rw [EReal.coe_le_coe_iff]
      have hle_t : φ l₀ (x + t • v) ≤ Φ (x + t • v) :=
        Finset.le_sup' (fun l ↦ φ l (x + t • v)) hl₀_mem.1
      exact div_le_div_of_nonneg_right (by linarith [hl₀_mem.2]) (le_of_lt ht)
    exact le_antisymm hle_M hge_M
  have htend (v : E) : Tendsto (fun t : ℝ ↦ (Φ (x + t • v) - Φ x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv Φ x v).toReal) := by
    obtain ⟨l₀, hl₀, hM_eq⟩ :=
      Finset.exists_mem_eq_sup' hs_act fun l ↦ (clarkeDirDeriv (φ l) x v).toReal
    have hl₀_mem := Finset.mem_filter.1 hl₀
    have hreg₀ := hreg l₀ hl₀_mem.1 hl₀_mem.2
    have hlim_lo : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (clarkeDirDeriv Φ x v).toReal - ε ≤ (Φ (x + t • v) - Φ x) / t := fun ε hε ↦ by
      have hlt := Metric.tendsto_nhds.1 (hreg₀.tendsto_slope (hφ l₀ hl₀_mem.1) v) ε hε
      filter_upwards [hlt, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht_pos
      have hdist := (abs_lt.1 (Real.dist_eq _ _ ▸ ht)).1
      have hle_t : φ l₀ (x + t • v) ≤ Φ (x + t • v) :=
        Finset.le_sup' (fun l ↦ φ l (x + t • v)) hl₀_mem.1
      have hdiv : (φ l₀ (x + t • v) - φ l₀ x) / t ≤ (Φ (x + t • v) - Φ x) / t :=
        div_le_div_of_nonneg_right (by linarith [hl₀_mem.2]) (le_of_lt ht_pos)
      rw [hsup_real v, hM_eq]; linarith
    have hlim_hi : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (Φ (x + t • v) - Φ x) / t < (clarkeDirDeriv Φ x v).toReal + ε := fun ε hε ↦ by
      have hlt : Filter.limsup (fun t : ℝ ↦ (((Φ (x + t • v) - Φ x) / t : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) < (((clarkeDirDeriv Φ x v).toReal + ε : ℝ) : EReal) := by
        refine (limsup_slice_le_clarkeDirDeriv Φ x v).trans_lt ?_
        conv_lhs => rw [← hK_Φ.coe_toReal_clarkeDirDeriv v]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [eventually_lt_of_limsup_lt hlt] with t ht
      exact EReal.coe_lt_coe_iff.1 ht
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hlim_lo (ε / 2) (half_pos hε), hlim_hi ε hε] with t hlo hhi
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine ⟨(isClarkeRegularAt_iff_hasRightDirDerivAt ⟨K_Φ, hK_Φ⟩).2 fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hasRightDirDerivAt_iff]; exact htend v
  · rw [← hK_Φ.coe_toReal_clarkeDirDeriv v, hsup_real v]
    obtain ⟨l₀, hl₀, hle₀⟩ :=
      Finset.exists_mem_eq_sup' hs_act fun l ↦ (clarkeDirDeriv (φ l) x v).toReal
    obtain ⟨_, hKl₀⟩ := hφ l₀ (Finset.mem_filter.1 hl₀).1
    refine le_antisymm ?_ ?_
    · rw [hle₀, hKl₀.coe_toReal_clarkeDirDeriv v]
      exact Finset.le_sup' (fun l ↦ clarkeDirDeriv (φ l) x v) hl₀
    · refine Finset.sup'_le hs_act _ fun l hl ↦ ?_
      obtain ⟨_, hKl⟩ := hφ l (Finset.mem_filter.1 hl).1
      rw [← hKl.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
      exact Finset.le_sup' (fun j ↦ (clarkeDirDeriv (φ j) x v).toReal) hl

end SeminormedCalculus

section FiniteDimNormedCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-dimensional dual-space Clarke sum inclusion:
`clarkeSubdiff (f₁ + f₂) x ⊆ clarkeSubdiff f₁ x + clarkeSubdiff f₂ x`. -/
theorem clarkeSubdiff_add_subset_of_finiteDimensional {f₁ f₂ : E → ℝ} {x : E}
    (hf₁ : IsLocallyLipschitzAt f₁ x) (hf₂ : IsLocallyLipschitzAt f₂ x) :
    clarkeSubdiff (f₁ + f₂) x ⊆ clarkeSubdiff f₁ x + clarkeSubdiff f₂ x := by
  obtain ⟨K₁, hK₁⟩ := hf₁
  obtain ⟨K₂, hK₂⟩ := hf₂
  have hcpt₁ : IsCompact (clarkeSubdiff f₁ x) :=
    (isCompact_closedBall (0 : E →L[ℝ] ℝ) K₁).of_isClosed_subset (isClosed_clarkeSubdiff f₁ x)
      fun _ hξ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using
        hK₁.norm_le_of_mem_clarkeSubdiff hξ
  have hcpt₂ : IsCompact (clarkeSubdiff f₂ x) :=
    (isCompact_closedBall (0 : E →L[ℝ] ℝ) K₂).of_isClosed_subset (isClosed_clarkeSubdiff f₂ x)
      fun _ hξ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using
        hK₂.norm_le_of_mem_clarkeSubdiff hξ
  have hconv : Convex ℝ (clarkeSubdiff f₁ x + clarkeSubdiff f₂ x) :=
    (convex_clarkeSubdiff f₁ x).add (convex_clarkeSubdiff f₂ x)
  have hclosed : IsClosed (clarkeSubdiff f₁ x + clarkeSubdiff f₂ x) := (hcpt₁.add hcpt₂).isClosed
  intro ξ hξ; by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  obtain ⟨v, hv⟩ := exists_eval_eq_of_dual_clm Λ
  obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := hK₁.exists_mem_clarkeSubdiff_apply_eq v
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := hK₂.exists_mem_clarkeSubdiff_apply_eq v
  have hsum_lt : ξ₁ v + ξ₂ v < ξ v := by
    have h1 := hlt (ξ₁ + ξ₂) (Set.add_mem_add hξ₁ hξ₂)
    rw [hv] at h1 hgt
    change (ξ₁ + ξ₂) v < α at h1
    change ξ₁ v + ξ₂ v < α at h1
    linarith
  have hξ_le : ξ v ≤ (clarkeDirDeriv (f₁ + f₂) x v).toReal :=
    EReal.coe_le_coe_iff.1 ((hξ v).trans_eq ((hK₁.add hK₂).coe_toReal_clarkeDirDeriv v).symm)
  have hadd_le := toReal_clarkeDirDeriv_add_le_add hK₁.isLocallyLipschitzAt
    hK₂.isLocallyLipschitzAt v
  have h1_eq : ξ₁ v = (clarkeDirDeriv f₁ x v).toReal := by rw [← EReal.toReal_coe (ξ₁ v), hξ₁_eq]
  have h2_eq : ξ₂ v = (clarkeDirDeriv f₂ x v).toReal := by rw [← EReal.toReal_coe (ξ₂ v), hξ₂_eq]
  linarith

/-- Exact dual-space sum rule for locally Lipschitz Clarke-regular functions in finite
dimensions. -/
theorem clarkeSubdiff_add_eq_of_isClarkeRegularAt {f₁ f₂ : E → ℝ} {x : E}
    (hf₁_lip : IsLocallyLipschitzAt f₁ x) (hf₁ : IsClarkeRegularAt f₁ x)
    (hf₂_lip : IsLocallyLipschitzAt f₂ x) (hf₂ : IsClarkeRegularAt f₂ x) :
    clarkeSubdiff (f₁ + f₂) x = clarkeSubdiff f₁ x + clarkeSubdiff f₂ x := by
  refine Subset.antisymm (clarkeSubdiff_add_subset_of_finiteDimensional hf₁_lip hf₂_lip) ?_
  rintro _ ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩ v
  rw [hf₁.clarkeDirDeriv_add hf₁_lip hf₂_lip hf₂ v]
  change ((ξ₁ v + ξ₂ v : ℝ) : EReal) ≤ _
  rw [EReal.coe_add]
  exact add_le_add (hξ₁ v) (hξ₂ v)

/-- Exact Hilbert-space primal sum rule for locally Lipschitz Clarke-regular functions. -/
theorem clarkeGradSubdiff_add_eq_of_isClarkeRegularAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f₁ f₂ : H → ℝ} {x : H}
    (hf₁_lip : IsLocallyLipschitzAt f₁ x) (hf₁ : IsClarkeRegularAt f₁ x)
    (hf₂_lip : IsLocallyLipschitzAt f₂ x) (hf₂ : IsClarkeRegularAt f₂ x) :
    clarkeGradSubdiff (f₁ + f₂) x = clarkeGradSubdiff f₁ x + clarkeGradSubdiff f₂ x := by
  refine Subset.antisymm (clarkeGradSubdiff_add_subset hf₁_lip hf₂_lip) ?_
  rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩ v
  rw [hf₁.clarkeDirDeriv_add hf₁_lip hf₂_lip hf₂ v]
  change ((innerSL ℝ (g₁ + g₂) v : ℝ) : EReal) ≤ _
  rw [innerSL_apply_apply, inner_add_left, EReal.coe_add]
  exact add_le_add (hg₁ v) (hg₂ v)

/-- Finite-dimensional pointwise maximum inclusion for Clarke generalized gradients
(Clarke 1990, Prop. 2.3.12): for locally Lipschitz `φ l`, `clarkeSubdiff (sup' φ) x` is contained
in the convex hull of the active subdifferentials. -/
theorem clarkeSubdiff_sup'_subset_of_finiteDimensional {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x) :
    clarkeSubdiff (fun z ↦ s.sup' hs fun l ↦ φ l z) x ⊆
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.sup' hs fun j ↦ φ j x),
        clarkeSubdiff (φ l) x) := by
  classical
  let s_act : Finset ι := s.filter (fun l ↦ φ l x = s.sup' hs fun j ↦ φ j x)
  have hs_act : s_act.Nonempty := activeFinset_nonempty_aux s hs φ x
  let Φ : E → ℝ := fun z ↦ s.sup' hs fun l ↦ φ l z
  let U_act : Set (E →L[ℝ] ℝ) := ⋃ l ∈ s_act, clarkeSubdiff (φ l) x
  have hU_cpt : IsCompact U_act := by
    refine s_act.isCompact_biUnion fun l hl ↦ ?_
    obtain ⟨Kl, hKl⟩ := hφ l (Finset.mem_filter.1 hl).1
    exact (isCompact_closedBall (0 : E →L[ℝ] ℝ) Kl).of_isClosed_subset
      (isClosed_clarkeSubdiff (φ l) x) fun _ hξ ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hKl.norm_le_of_mem_clarkeSubdiff hξ
  have hK_closed : IsClosed (convexHull ℝ U_act) := hU_cpt.convexHull.isClosed
  obtain ⟨_, hK_Φ⟩ := isLocallyLipschitzAt_sup'Aux s hs hφ
  intro ξ hξ; by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ U_act) hK_closed hnot
  obtain ⟨v, hv⟩ := exists_eval_eq_of_dual_clm Λ
  obtain ⟨l₀, hl₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' hs_act fun l ↦ (clarkeDirDeriv (φ l) x v).toReal
  obtain ⟨_, hKl₀⟩ := hφ l₀ (Finset.mem_filter.1 hl₀).1
  obtain ⟨η, hη, hη_eq⟩ := hKl₀.exists_mem_clarkeSubdiff_apply_eq v
  have hη_mem : η ∈ convexHull ℝ U_act :=
    subset_convexHull ℝ U_act (mem_biUnion hl₀ hη)
  have hη_lt : η v < ξ v := by
    have h1 := hlt η hη_mem
    rw [hv] at h1 hgt
    linarith
  have hη_real : η v = (clarkeDirDeriv (φ l₀) x v).toReal := by
    rw [← EReal.toReal_coe (η v), hη_eq]
  have hξ_le : ξ v ≤ (clarkeDirDeriv Φ x v).toReal :=
    EReal.coe_le_coe_iff.1 ((hξ v).trans_eq (hK_Φ.coe_toReal_clarkeDirDeriv v).symm)
  have hsup_le := clarkeDirDeriv_sup'_le_aux s hs hφ v
  change (clarkeDirDeriv Φ x v).toReal ≤
    s_act.sup' hs_act (fun l ↦ (clarkeDirDeriv (φ l) x v).toReal) at hsup_le
  linarith

/-- Exact finite-dimensional pointwise maximum rule for Clarke generalized gradients when the
active functions are Clarke regular at `x`. -/
theorem clarkeSubdiff_sup'_eq_convexHull_of_isClarkeRegularAt {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) {φ : ι → E → ℝ} {x : E}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x)
    (hreg : ∀ l ∈ s, φ l x = (s.sup' hs fun j ↦ φ j x) → IsClarkeRegularAt (φ l) x) :
    clarkeSubdiff (fun z ↦ s.sup' hs fun l ↦ φ l z) x =
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.sup' hs fun j ↦ φ j x),
        clarkeSubdiff (φ l) x) := by
  refine Subset.antisymm (clarkeSubdiff_sup'_subset_of_finiteDimensional s hs hφ)
    (convexHull_min ?_ (convex_clarkeSubdiff _ x))
  have hdir := (IsClarkeRegularAt.sup' s hs hφ hreg).2
  rintro ξ hξ
  simp only [mem_iUnion, exists_prop] at hξ
  obtain ⟨l, hl, hξl⟩ := hξ
  intro v
  rw [hdir v]
  exact (hξl v).trans (Finset.le_sup' (fun j ↦ clarkeDirDeriv (φ j) x v) hl)

/-- Exact Hilbert-space primal pointwise maximum rule for Clarke generalized gradients when the
active functions are Clarke regular at `x`. -/
theorem clarkeGradSubdiff_sup'_eq_convexHull_of_isClarkeRegularAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) {φ : ι → H → ℝ} {x : H}
    (hφ : ∀ l ∈ s, IsLocallyLipschitzAt (φ l) x)
    (hreg : ∀ l ∈ s, φ l x = (s.sup' hs fun j ↦ φ j x) → IsClarkeRegularAt (φ l) x) :
    clarkeGradSubdiff (fun z ↦ s.sup' hs fun l ↦ φ l z) x =
      convexHull ℝ (⋃ l ∈ s.filter (fun l ↦ φ l x = s.sup' hs fun j ↦ φ j x),
        clarkeGradSubdiff (φ l) x) := by
  change {g : H | innerSL ℝ g ∈ clarkeSubdiff (fun z ↦ s.sup' hs fun l ↦ φ l z) x} = _
  rw [toDual_preimage_eq, clarkeSubdiff_sup'_eq_convexHull_of_isClarkeRegularAt s hs hφ hreg,
    toDual_preimage_convexHull]
  congr 1; ext g
  simp only [mem_preimage, mem_iUnion, exists_prop, toDual_eq_innerSL, mem_clarkeGradSubdiff_iff]

/-- In finite dimensions, local Lipschitzness plus Clarke regularity at `x` forces
`clarkeSubdiff f x` into `frechetSubdiff (fun z ↦ (f z : EReal)) x`. -/
theorem clarkeSubdiff_subset_frechetSubdiff_of_isClarkeRegularAt {f : E → ℝ} {x : E}
    (hf_lip : IsLocallyLipschitzAt f x) (hf : IsClarkeRegularAt f x) :
    clarkeSubdiff f x ⊆ frechetSubdiff (fun z ↦ (f z : EReal)) x := by
  obtain ⟨K, hKf⟩ := hf_lip
  have hf_lip : IsLocallyLipschitzAt f x := ⟨K, hKf⟩
  obtain ⟨_, U, hU, hlip⟩ := hKf
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hU
  intro ξ hξ
  rw [mem_frechetSubdiff_coe_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hnot_ev⟩ := hnot
  have hex : ∀ n : ℕ, ∃ y : E, ‖y - x‖ < min (R / 2) ((1 : ℝ) / ((n : ℝ) + 1)) ∧
      f y < f x + ξ (y - x) - ε * ‖y - x‖ := fun n ↦ by
    by_contra hno
    push Not at hno
    refine hnot_ev (Filter.mem_of_superset
      (Metric.ball_mem_nhds x (lt_min (half_pos hR) (inv_nat_pos n))) fun y hy ↦ ?_)
    have hle := hno y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    exact not_lt.2 hle
  choose y hy_norm hy_lt using hex
  have hy_ne (n : ℕ) : y n ≠ x := fun h0 ↦ by
    have h1 := hy_lt n; rw [h0, sub_self, map_zero, norm_zero, mul_zero, sub_zero] at h1; linarith
  let t : ℕ → ℝ := fun n ↦ ‖y n - x‖
  have ht_pos (n : ℕ) : 0 < t n := norm_pos_iff.2 (sub_ne_zero.2 (hy_ne n))
  let v : ℕ → E := fun n ↦ (t n)⁻¹ • (y n - x)
  have hv_mem (n : ℕ) : v n ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2
      (ht_pos n).le), inv_mul_cancel₀ (ht_pos n).ne']
  obtain ⟨v₀, hv₀_sph, φ, hφ, hv_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hv_mem
  have ht_lim : Tendsto (t ∘ φ) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun k ↦ (ht_pos (φ k)).le)
      (fun k ↦ (hy_norm (φ k)).le.trans (min_le_right _ _))
      (tendsto_inv_nat.comp hφ.tendsto_atTop), Eventually.of_forall fun k ↦ ht_pos (φ k)⟩
  have h_slope_lim : Tendsto (fun k ↦ (f (x + t (φ k) • v₀) - f x) / t (φ k)) atTop
      (𝓝 (clarkeDirDeriv f x v₀).toReal) :=
    (hf.tendsto_slope hf_lip v₀).comp ht_lim
  have hy_eq (n : ℕ) : y n = x + t n • v n := by
    dsimp [v]; rw [smul_smul, mul_inv_cancel₀ (ht_pos n).ne', one_smul, add_sub_cancel]
  have hlip_bd (k : ℕ) :
      (f (x + t (φ k) • v₀) - f x) / t (φ k) - K * ‖v (φ k) - v₀‖ ≤
        ξ (v (φ k)) - ε := by
    have ht_lt : t (φ k) < R / 2 := (hy_norm (φ k)).trans_le (min_le_left _ _)
    have hy_U : y (φ k) ∈ U := hball (Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith))
    have hx_U : x + t (φ k) • v₀ ∈ U := hball <| Metric.mem_ball.2 <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos (φ k)).le,
        show ‖v₀‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_sph, mul_one]
      linarith
    have hdiff_f : f (x + t (φ k) • v₀) - f (y (φ k)) ≤ K * (t (φ k) * ‖v₀ - v (φ k)‖) := by
      have h1 := (abs_le.1 (hlip (x + t (φ k) • v₀) hx_U (y (φ k)) hy_U)).2
      have hvec : (x + t (φ k) • v₀) - y (φ k) = t (φ k) • (v₀ - v (φ k)) := by
        conv_lhs => rw [hy_eq (φ k)]
        rw [smul_sub]; abel
      rwa [hvec, norm_smul, Real.norm_of_nonneg (ht_pos (φ k)).le] at h1
    have hdiv1 : (f (x + t (φ k) • v₀) - f (y (φ k))) / t (φ k) ≤ K * ‖v (φ k) - v₀‖ := by
      rw [div_le_iff₀ (ht_pos (φ k)), norm_sub_rev]
      linarith
    have hdiv2 : (f (y (φ k)) - f x) / t (φ k) < ξ (v (φ k)) - ε := by
      rw [div_lt_iff₀ (ht_pos (φ k))]
      have h2 := hy_lt (φ k)
      have hξ_eq : ξ (y (φ k) - x) = t (φ k) * ξ (v (φ k)) := by
        conv_lhs => rw [show y (φ k) - x = t (φ k) • v (φ k) by dsimp [v]; rw [smul_smul,
          mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul], ξ.map_smul, smul_eq_mul]
      dsimp [t] at h2 ⊢
      nlinarith
    have hsplit : (f (x + t (φ k) • v₀) - f x) / t (φ k) =
        (f (x + t (φ k) • v₀) - f (y (φ k))) / t (φ k) + (f (y (φ k)) - f x) / t (φ k) := by
      ring
    linarith
  have hLHS : Tendsto (fun k ↦ (f (x + t (φ k) • v₀) - f x) / t (φ k) - K * ‖v (φ k) - v₀‖)
      atTop (𝓝 (clarkeDirDeriv f x v₀).toReal) := by
    have hnorm0 : Tendsto (fun k ↦ K * ‖v (φ k) - v₀‖) atTop (𝓝 0) := by
      simpa [sub_self, norm_zero, mul_zero] using
        ((hv_lim.sub_const v₀).norm.const_mul K)
    simpa using h_slope_lim.sub hnorm0
  have hRHS : Tendsto (fun k ↦ ξ (v (φ k)) - ε) atTop (𝓝 (ξ v₀ - ε)) :=
    ((ξ.continuous.tendsto v₀).comp hv_lim).sub_const ε
  have hle_lim : (clarkeDirDeriv f x v₀).toReal ≤ ξ v₀ - ε :=
    le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hlip_bd)
  obtain ⟨_, hKf⟩ := hf_lip
  have hξ_le : ξ v₀ ≤ (clarkeDirDeriv f x v₀).toReal :=
    EReal.coe_le_coe_iff.1 ((hξ v₀).trans_eq (hKf.coe_toReal_clarkeDirDeriv v₀).symm)
  linarith

/-- In finite dimensions, a locally Lipschitz function `f : E → ℝ` is Clarke regular at `x` iff
`clarkeSubdiff f x = frechetSubdiff (fun z ↦ (f z : EReal)) x`. -/
theorem isClarkeRegularAt_iff_clarkeSubdiff_eq_frechetSubdiff {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) :
    IsClarkeRegularAt f x ↔ clarkeSubdiff f x = frechetSubdiff (fun z ↦ (f z : EReal)) x :=
  ⟨fun hreg ↦ Subset.antisymm (clarkeSubdiff_subset_frechetSubdiff_of_isClarkeRegularAt hf hreg)
      (frechetSubdiff_coe_subset_clarkeSubdiff f x),
    fun heq ↦ isClarkeRegularAt_of_clarkeSubdiff_eq_frechetSubdiff hf heq⟩

end FiniteDimNormedCalculus

/-! ### Extended-Real Subdifferential Regularity Equivalences and Smooth Perturbation -/

section SubdiffRegularityEquivalences

/-- For any epigraphically subdifferentially regular `φ : E → EReal` at `x`,
`limitingSubdiff φ x = frechetSubdiff φ x`. -/
theorem IsEpiSubdiffRegularAt.limitingSubdiff_eq_frechetSubdiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} {x : E} (hφ : IsEpiSubdiffRegularAt φ x) :
    limitingSubdiff φ x = frechetSubdiff φ x := by
  set r : ℝ := (φ x).toReal
  have hr : φ x = (r : EReal) := (EReal.coe_toReal hφ.ne_top hφ.ne_bot).symm
  ext ξ
  rw [mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hr,
    mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr]
  exact Set.ext_iff.1 hφ.isNormallyRegularAt.2 (epigraphLinear ξ)

/-- Indicator regularity equivalence (Rockafellar–Wets Ex. 7.28): `charIndicator S` is
epigraphically subdifferentially regular at `x` iff `S` is normally regular at `x`. -/
theorem isEpiSubdiffRegularAt_charIndicator_iff_isNormallyRegularAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x : E} :
    IsEpiSubdiffRegularAt (charIndicator S) x ↔ IsNormallyRegularAt S x := by
  by_cases hx : x ∈ S
  · have hval : charIndicator S x = 0 := charIndicator_of_mem hx
    have hepi : epigraph (charIndicator S) = S ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨y, t⟩
      simp only [mem_epigraph_iff, mem_prod, mem_Ici]
      by_cases hy : y ∈ S
      · simp [hy]
      · simp [hy]
    simp only [isEpiSubdiffRegularAt_iff, hval, ne_eq, EReal.zero_ne_bot, EReal.zero_ne_top,
      not_false_eq_true, EReal.toReal_zero, true_and, isNormallyRegularAt_iff, hepi, mem_prod,
      mem_Ici, le_refl, and_true, hx]
    constructor
    · intro hN
      ext ξ
      refine ⟨fun hξ ↦ ?_, fun hξ ↦ frechetNormalCone_subset_limitingNormalCone S x hξ⟩
      have hξ0 : ξ.comp (.fst ℝ E ℝ) ∈ limitingNormalCone (S ×ˢ Set.Ici (0 : ℝ)) (x, 0) := by
        rw [mem_limitingNormalCone_prod_iff]
        refine ⟨by convert hξ using 2; ext; simp, ?_⟩
        have hz : (0 : ℝ →L[ℝ] ℝ) ∈ limitingNormalCone (Set.Ici (0 : ℝ)) 0 :=
          frechetNormalCone_subset_limitingNormalCone _ _
            (zero_mem_frechetNormalCone_iff.2 (Set.mem_Ici.2 le_rfl))
        convert hz using 2; ext; simp
      rw [hN, mem_frechetNormalCone_prod_iff] at hξ0
      convert hξ0.1 using 1; ext; simp
    · intro hN
      ext Φ
      rw [mem_limitingNormalCone_prod_iff, mem_frechetNormalCone_prod_iff, hN,
        limitingNormalCone_eq_frechetNormalCone_of_convex (convex_Ici (0 : ℝ))
          (Set.mem_Ici.2 le_rfl)]
  · have hval : charIndicator S x = ⊤ := charIndicator_of_notMem hx
    simp [isEpiSubdiffRegularAt_iff, isNormallyRegularAt_iff, hx]

/-- Primal Hilbert-space Fréchet/limiting equality under `IsEpiSubdiffRegularAt`. -/
theorem IsEpiSubdiffRegularAt.innerLimitingSubdiff_eq_innerFrechetSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x : H}
    (hφ : IsEpiSubdiffRegularAt φ x) : innerLimitingSubdiff φ x = innerFrechetSubdiff φ x := by
  ext g
  simp only [mem_innerLimitingSubdiff_iff, mem_innerFrechetSubdiff_iff,
    hφ.limitingSubdiff_eq_frechetSubdiff]

/-- Under `IsLocallyLowerSemicontinuousAt φ x` and `IsEpiSubdiffRegularAt φ x`, the extended-real
Clarke subdifferential coincides with the Fréchet subdifferential. -/
theorem IsEpiSubdiffRegularAt.erealClarkeSubdiff_eq_frechetSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x : H}
    (hφ_lsc : IsLocallyLowerSemicontinuousAt φ x) (hφ_reg : IsEpiSubdiffRegularAt φ x) :
    erealClarkeSubdiff φ x = frechetSubdiff φ x := by
  set r : ℝ := (φ x).toReal
  have hr : φ x = (r : EReal) := (EReal.coe_toReal hφ_lsc.ne_top hφ_lsc.ne_bot).symm
  ext ξ
  rw [mem_erealClarkeSubdiff_iff, hφ_reg.isNormallyRegularAt.2,
    (convex_frechetNormalCone (epigraph φ) (x, r)).convexHull_eq,
    (isClosed_frechetNormalCone (epigraph φ) (x, r)).closure_eq]
  refine ⟨fun ⟨_, _, h⟩ ↦
    (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr).2 h, fun h ↦
    ⟨hφ_lsc.ne_bot, hφ_lsc.ne_top,
      (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr).1 h⟩⟩

/-- Primal Hilbert-space extended-real Clarke/Fréchet equality under
`IsEpiSubdiffRegularAt`. -/
theorem IsEpiSubdiffRegularAt.innerErealClarkeSubdiff_eq_innerFrechetSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x : H}
    (hφ_lsc : IsLocallyLowerSemicontinuousAt φ x) (hφ_reg : IsEpiSubdiffRegularAt φ x) :
    innerErealClarkeSubdiff φ x = innerFrechetSubdiff φ x := by
  ext g
  simp only [mem_innerErealClarkeSubdiff_iff, mem_innerFrechetSubdiff_iff,
    hφ_reg.erealClarkeSubdiff_eq_frechetSubdiff hφ_lsc]

section FiniteDimHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Rockafellar–Wets Cor. 8.11 / Thm. 8.30**: for locally lower semicontinuous `φ : H → EReal`
at `x`, epigraphical subdifferential regularity at `x` holds if and only if
`limitingSubdiff φ x = frechetSubdiff φ x` and every `ξ ∈ horizonSubdiff φ x` satisfies
`ξ.comp (.fst ℝ H ℝ) ∈ frechetNormalCone (epigraph φ) (x, (φ x).toReal)`. -/
theorem isEpiSubdiffRegularAt_iff_limitingSubdiff_eq_and_horizon {φ : H → EReal} {x : H}
    (hφ : IsLocallyLowerSemicontinuousAt φ x) :
    IsEpiSubdiffRegularAt φ x ↔
      limitingSubdiff φ x = frechetSubdiff φ x ∧
        ∀ ξ ∈ horizonSubdiff φ x,
          ξ.comp (ContinuousLinearMap.fst ℝ H ℝ) ∈
            frechetNormalCone (epigraph φ) (x, (φ x).toReal) := by
  set r : ℝ := (φ x).toReal
  have hr : φ x = (r : EReal) := (EReal.coe_toReal hφ.ne_top hφ.ne_bot).symm
  constructor
  · intro hreg
    refine ⟨hreg.limitingSubdiff_eq_frechetSubdiff, fun ξ hξ ↦ ?_⟩
    rw [← hreg.isNormallyRegularAt.2]
    exact (mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hφ).2 hξ
  · rintro ⟨hlim_eq, hhor⟩
    refine ⟨hφ.ne_bot, hφ.ne_top, by simp [hr],
      Subset.antisymm ?_ (frechetNormalCone_subset_limitingNormalCone _ _)⟩
    intro Φ hΦ
    have hnp := snd_nonpos_of_mem_limitingNormalCone_epigraph hΦ
    rcases lt_or_eq_of_le hnp with hneg | hzero
    · let c : ℝ := -(Φ (0, 1))
      have hc : 0 < c := neg_pos.2 hneg
      let η : H →L[ℝ] ℝ := c⁻¹ • Φ.comp (ContinuousLinearMap.inl ℝ H ℝ)
      have h_epi : epigraphLinear η = c⁻¹ • Φ :=
        (clm_prod_real_eq_smul_epigraphLinear rfl hc).symm
      have hη_lim : η ∈ limitingSubdiff φ x := by
        rw [mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone hr, h_epi]
        exact smul_mem_limitingNormalCone (inv_nonneg.2 hc.le) hΦ
      rw [hlim_eq, mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr, h_epi] at hη_lim
      have hback := smul_mem_frechetNormalCone hc.le hη_lim
      rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hback
    · let ξ : H →L[ℝ] ℝ := Φ.comp (ContinuousLinearMap.inl ℝ H ℝ)
      have hΦ_eq : Φ = ξ.comp (ContinuousLinearMap.fst ℝ H ℝ) := by
        conv_lhs => rw [clm_prod_real_decomp Φ, hzero, zero_smul, add_zero]
      rw [hΦ_eq]
      refine hhor ξ ((mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hφ).1 ?_)
      rwa [← hΦ_eq]

/-- **Rockafellar–Wets Thm. 9.16** (6-way equivalence of Clarke regularity, epigraphical normal
regularity, and Fréchet/limiting/Clarke coincidence for locally Lipschitz functions on a
finite-dimensional real Hilbert space). -/
theorem isClarkeRegularAt_coe_tfae {f : H → ℝ} {x : H} (hf : IsLocallyLipschitzAt f x) :
    List.TFAE [
      IsClarkeRegularAt f x,
      IsEpiSubdiffRegularAt (fun z ↦ (f z : EReal)) x,
      clarkeSubdiff f x = frechetSubdiff (fun z ↦ (f z : EReal)) x,
      limitingSubdiff (fun z ↦ (f z : EReal)) x = frechetSubdiff (fun z ↦ (f z : EReal)) x,
      clarkeGradSubdiff f x = innerFrechetSubdiff (fun z ↦ (f z : EReal)) x,
      innerLimitingSubdiff (fun z ↦ (f z : EReal)) x =
        innerFrechetSubdiff (fun z ↦ (f z : EReal)) x
    ] := by
  have hlsc := hf.isLocallyLowerSemicontinuousAt_coe
  have hhor := horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt hf
  tfae_have 1 ↔ 3 := isClarkeRegularAt_iff_clarkeSubdiff_eq_frechetSubdiff hf
  tfae_have 2 → 4 := fun h ↦ h.limitingSubdiff_eq_frechetSubdiff
  tfae_have 4 → 2 := fun h ↦
    (isEpiSubdiffRegularAt_iff_limitingSubdiff_eq_and_horizon hlsc).2 ⟨h, fun ξ hξ ↦ by
      rw [hhor, mem_singleton_iff] at hξ
      subst hξ
      have h0 : (0 : (H × ℝ) →L[ℝ] ℝ) ∈ frechetNormalCone (epigraph (fun z ↦ (f z : EReal)))
          (x, (f x : ℝ)) := zero_mem_frechetNormalCone_iff.2 (by simp)
      simpa using h0⟩
  tfae_have 3 → 4 := fun h ↦ Subset.antisymm
    ((clarkeSubdiff_eq_convexHull_limitingSubdiff hf ▸ subset_convexHull ℝ _).trans h.le)
    (frechetSubdiff_subset_limitingSubdiff _ _)
  tfae_have 4 → 3 := fun h ↦ by
    rw [clarkeSubdiff_eq_convexHull_limitingSubdiff hf, h,
      (convex_frechetSubdiff _ _).convexHull_eq]
  tfae_have 3 ↔ 5 := by
    constructor
    · intro h; ext g; simp [h]
    · intro h; ext ξ
      have h1 := Set.ext_iff.1 h ((InnerProductSpace.toDual ℝ H).symm ξ)
      simpa [innerSL_toDual_symm] using h1
  tfae_have 4 ↔ 6 := by
    constructor
    · intro h; ext g; simp [h]
    · intro h; ext ξ
      have h1 := Set.ext_iff.1 h ((InnerProductSpace.toDual ℝ H).symm ξ)
      simpa [innerSL_toDual_symm] using h1
  tfae_finish

/-- Equivalence between `IsClarkeRegularAt f x` and
`IsEpiSubdiffRegularAt (fun z ↦ (f z : EReal)) x` for locally Lipschitz `f : H → ℝ` on
finite-dimensional `H`. -/
theorem isClarkeRegularAt_iff_isEpiSubdiffRegularAt_coe {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    IsClarkeRegularAt f x ↔ IsEpiSubdiffRegularAt (fun z ↦ (f z : EReal)) x :=
  (isClarkeRegularAt_coe_tfae hf).out 1 2

/-- Equivalence between `IsClarkeRegularAt f x` and `limitingSubdiff (coe ∘ f) x = frechetSubdiff
(coe ∘ f) x` for locally Lipschitz `f : H → ℝ` on finite-dimensional `H`. -/
theorem isClarkeRegularAt_iff_limitingSubdiff_eq_frechetSubdiff {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    IsClarkeRegularAt f x ↔
      limitingSubdiff (fun z ↦ (f z : EReal)) x = frechetSubdiff (fun z ↦ (f z : EReal)) x :=
  (isClarkeRegularAt_coe_tfae hf).out 1 4

/-- Equivalence between `IsClarkeRegularAt f x` and `clarkeGradSubdiff f x = innerFrechetSubdiff
(coe ∘ f) x` for locally Lipschitz `f : H → ℝ` on finite-dimensional `H`. -/
theorem isClarkeRegularAt_iff_clarkeGradSubdiff_eq_innerFrechetSubdiff {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    IsClarkeRegularAt f x ↔
      clarkeGradSubdiff f x = innerFrechetSubdiff (fun z ↦ (f z : EReal)) x :=
  (isClarkeRegularAt_coe_tfae hf).out 1 5

end FiniteDimHilbert

end SubdiffRegularityEquivalences

/-! ### Concrete 1D and 2D Witnesses -/

section Witnesses

/-- Sharpness witness for sum equality: `|·|` and `-|·|` satisfy
`clarkeSubdiff (f₁ + f₂) 0 = {0} ≠ clarkeSubdiff f₁ 0 + clarkeSubdiff f₂ 0`. -/
theorem not_clarkeSubdiff_add_eq_abs_neg_abs :
    clarkeSubdiff ((abs : ℝ → ℝ) + fun t : ℝ ↦ -|t|) 0 ≠
      clarkeSubdiff (abs : ℝ → ℝ) 0 + clarkeSubdiff (fun t : ℝ ↦ -|t|) 0 := by
  intro heq
  have hsum0 : (abs : ℝ → ℝ) + (fun t : ℝ ↦ -|t|) = 0 := funext fun t ↦ add_neg_cancel |t|
  have h1 : ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff (abs : ℝ → ℝ) 0 := by
    intro v
    change ((v : ℝ) : EReal) ≤ clarkeDirDeriv (fun t : ℝ ↦ ‖t‖) 0 v
    rw [clarkeDirDeriv_norm_zero v, EReal.coe_le_coe_iff, Real.norm_eq_abs]
    exact le_abs_self v
  have h2 : ContinuousLinearMap.id ℝ ℝ ∈ clarkeSubdiff (fun t : ℝ ↦ -|t|) 0 := by
    rw [clarkeSubdiff_neg_abs_zero]
    simp
  have hmem : (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∈
      clarkeSubdiff ((abs : ℝ → ℝ) + fun t : ℝ ↦ -|t|) 0 := by
    rw [heq, two_smul]
    exact Set.add_mem_add h1 h2
  rw [hsum0, clarkeSubdiff_zero, mem_singleton_iff] at hmem
  have hval := DFunLike.congr_fun hmem (1 : ℝ)
  simp at hval

/-- Positive 2D pointwise-maximum witness: `u ↦ max (u 0) (u 1)` on `EuclideanSpace ℝ (Fin 2)` is
Clarke regular at `0`, with Clarke generalized gradient equal to the convex hull of the two
coordinate projections. -/
theorem isClarkeRegularAt_eucl2_max_witness :
    IsClarkeRegularAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ max (u 0) (u 1)) 0 ∧
      clarkeGradSubdiff (fun u : EuclideanSpace ℝ (Fin 2) ↦ max (u 0) (u 1)) 0 =
        convexHull ℝ {EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} := by
  let s : Finset (Fin 2) := Finset.univ
  have hs : s.Nonempty := ⟨0, Finset.mem_univ 0⟩
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i u ↦ u i
  have hsup_eq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ max (u 0) (u 1)) =
      fun u ↦ s.sup' hs fun i ↦ φ i u := by
    ext u
    exact le_antisymm (max_le (Finset.le_sup' (fun i ↦ φ i u) (Finset.mem_univ 0))
      (Finset.le_sup' (fun i ↦ φ i u) (Finset.mem_univ 1)))
      (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
  have hφ_lip : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) 0 := fun i _ ↦
    isLocallyLipschitzAt_of_hasStrictFDerivAt
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasStrictFDerivAt)
  have hφ_reg : ∀ i ∈ s, φ i 0 = (s.sup' hs fun j ↦ φ j 0) → IsClarkeRegularAt (φ i) 0 :=
    fun i _ _ ↦
      isClarkeRegularAt_of_hasStrictFDerivAt
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasStrictFDerivAt
  rw [hsup_eq]
  refine ⟨(IsClarkeRegularAt.sup' s hs hφ_lip hφ_reg).1, ?_⟩
  rw [clarkeGradSubdiff_sup'_eq_convexHull_of_isClarkeRegularAt s hs hφ_lip hφ_reg]
  congr 1; ext g
  have hgrad (i : Fin 2) :
      clarkeGradSubdiff (φ i) 0 = {EuclideanSpace.single i (1 : ℝ)} := by
    have hsfd : HasStrictFDerivAt (φ i) (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) 0 := by
      have hproj : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
          innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
        ext v
        simp only [EuclideanSpace.proj, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · simp
      rw [← hproj]
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasStrictFDerivAt
    exact hsfd.clarkeGradSubdiff_eq_singleton
  have hact : s.filter (fun i ↦ φ i 0 = s.sup' hs fun j ↦ φ j 0) = Finset.univ := by
    ext i; simp [s, φ]
  rw [hact]
  simp [hgrad, Fin.exists_fin_two, eq_comm]

/-- Positive extended-real witness: `charIndicator (Set.Ici (0 : ℝ))` is epigraphically
subdifferentially regular at `0`. -/
theorem isEpiSubdiffRegularAt_charIndicator_Ici_zero :
    IsEpiSubdiffRegularAt (charIndicator (Set.Ici (0 : ℝ))) 0 :=
  isEpiSubdiffRegularAt_charIndicator_iff_isNormallyRegularAt.2
    ((convex_Ici (0 : ℝ)).isNormallyRegularAt (Set.mem_Ici.2 le_rfl))

/-- Negative extended-real witness: `charIndicator coordAxesSet` fails epigraphical
subdifferential regularity at `0`. -/
theorem not_isEpiSubdiffRegularAt_charIndicator_coordAxesSet_zero :
    ¬ IsEpiSubdiffRegularAt (charIndicator coordAxesSet) 0 := by
  rw [isEpiSubdiffRegularAt_charIndicator_iff_isNormallyRegularAt]
  exact not_isNormallyRegularAt_coordAxesSet_zero

/-- Negative real-coerced witness: `t ↦ (-|t| : EReal)` fails epigraphical subdifferential
regularity at `0`. -/
theorem not_isEpiSubdiffRegularAt_coe_neg_abs_zero :
    ¬ IsEpiSubdiffRegularAt (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 := by
  have hlip : IsLocallyLipschitzAt (fun t : ℝ ↦ -|t|) 0 := by
    simpa [Real.norm_eq_abs] using (isLocallyLipschitzWithAt_norm (0 : ℝ)).neg.isLocallyLipschitzAt
  rw [← isClarkeRegularAt_iff_isEpiSubdiffRegularAt_coe hlip]
  exact not_isClarkeRegularAt_neg_abs_zero.2.2

end Witnesses

end VariationalAnalysis
