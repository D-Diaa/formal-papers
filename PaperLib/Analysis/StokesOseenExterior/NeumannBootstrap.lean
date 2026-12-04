module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces

import PaperLib.Analysis.StokesOseenExterior.BoundaryFlattening
import PaperLib.Analysis.StokesOseenExterior.ExteriorSobolev
import PaperLib.Analysis.StokesOseenExterior.WholeSpaceResolvent
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# Boundary Neumann Regularity Bootstrap

This module proves the local boundary $L^q \to L^2$ regularity upgrade for weak Neumann harmonic
gradients near frontier points of a uniformly $C^{1,1}$ exterior domain
$\Omega \subset \mathbb{R}^3$.

## Main declarations

* `TauCeti.PDE.exists_nhds_memLp_two_at_frontier`: near every boundary point
  $z_0 \in \partial\Omega$, a weak Neumann harmonic gradient $g \in L^q(\Omega)$ ($1 < q < 2$)
  improves locally to $L^2$.
-/

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal ContDiff Gradient InnerProductSpace Distributions

namespace TauCeti.PDE

public section

section HalfBallBootstrap

private lemma normalReflection_zero_eq (w : Half3) :
    normalReflection Euclid2 0 w = normalLinearReflection Euclid2 w := by
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · simp [normalReflection_apply, normalLinearReflection_apply]
  · simp [normalReflection_apply, normalLinearReflection_apply]

private lemma memLp_of_halfBall_bound {r : ℝ} {p : ℝ≥0∞}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Half3 → E} {g : Half3 → F} {C : ℝ}
    (hf : MemLp f p (volume.restrict
      (ball (0 : Half3) (2 * r) ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3))))
    (hg_meas : AEStronglyMeasurable g
      (volume.restrict
        (ball (0 : Half3) (2 * r) ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3))))
    (hg_ball : ∀ w ∉ ball (0 : Half3) (2 * r), g w = 0)
    (hg_half : ∀ w, ¬ (0 < w.fst) → g w = 0)
    (hg_le : ∀ w ∈ ball (0 : Half3) (2 * r), 0 < w.fst → ‖g w‖ ≤ C * ‖f w‖) :
    MemLp g p volume := by
  let Bpos : Set Half3 :=
    ball (0 : Half3) (2 * r) ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3)
  have hBpos_meas : MeasurableSet Bpos :=
    isOpen_ball.measurableSet.inter (normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet
  have hg_ind : g = Bpos.indicator g := by
    funext w
    by_cases hw : w ∈ Bpos
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      by_cases hb : w ∈ ball (0 : Half3) (2 * r)
      · have hnotH : ¬ (0 < w.fst) := fun hpos ↦
          hw ⟨hb, (mem_normalHalfSpace (E := Euclid2) 0 w).2 hpos⟩
        exact hg_half w hnotH
      · exact hg_ball w hb
  rw [hg_ind, memLp_indicator_iff_restrict hBpos_meas.nullMeasurableSet]
  refine (hf.norm.const_mul C).mono' hg_meas ?_
  filter_upwards [ae_restrict_mem hBpos_meas] with w hw
  exact hg_le w hw.1 ((mem_normalHalfSpace (E := Euclid2) 0 w).1 hw.2)

private lemma aestronglyMeasurable_of_halfBall_support {r : ℝ}
    {F : Type*} [NormedAddCommGroup F] {g : Half3 → F}
    (hg : AEStronglyMeasurable g
      (volume.restrict
        (ball (0 : Half3) (2 * r) ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3))))
    (hg_ball : ∀ w ∉ ball (0 : Half3) (2 * r), g w = 0)
    (hg_half : ∀ w, ¬ (0 < w.fst) → g w = 0) :
    AEStronglyMeasurable g volume := by
  let Bpos : Set Half3 :=
    ball (0 : Half3) (2 * r) ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3)
  have hBpos_meas : MeasurableSet Bpos :=
    isOpen_ball.measurableSet.inter (normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet
  have hg_ind : g = Bpos.indicator g := by
    funext w
    by_cases hw : w ∈ Bpos
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      by_cases hb : w ∈ ball (0 : Half3) (2 * r)
      · exact hg_half w fun hpos ↦ hw ⟨hb, (mem_normalHalfSpace (E := Euclid2) 0 w).2 hpos⟩
      · exact hg_ball w hb
  rw [hg_ind]
  exact (aestronglyMeasurable_indicator_iff hBpos_meas).2 hg

private lemma gradient_comp_normalLinearReflection {φ : Half3 → ℝ}
    (hφ : Differentiable ℝ φ) (w : Half3) :
    ∇ (fun y ↦ φ (normalLinearReflection Euclid2 y)) w =
      normalLinearReflection Euclid2 (∇ φ (normalLinearReflection Euclid2 w)) := by
  let R : Half3 ≃ₗᵢ[ℝ] Half3 := normalLinearReflection Euclid2
  apply ext_inner_right ℝ; intro h
  have hd : HasFDerivAt (fun y ↦ φ (R y))
      ((fderiv ℝ φ (R w)).comp (R.toContinuousLinearEquiv : Half3 →L[ℝ] Half3)) w :=
    (hφ (R w)).hasFDerivAt.comp w (R.toContinuousLinearEquiv.hasFDerivAt (x := w))
  rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  change ⟪∇ φ (R w), R h⟫_ℝ = ⟪R (∇ φ (R w)), h⟫_ℝ
  rw [← R.inner_map_map (∇ φ (R w)) (R h)]
  exact congrArg (fun z ↦ ⟪R (∇ φ (R w)), z⟫_ℝ) (normalLinearReflection_normalLinearReflection h)

/-- Transport `exists_delta_wholeSpace_div_bootstrap` from `Euclid3` to `Half3` via `splitEquiv`. -/
private theorem half3_div_bootstrap {t t₁ : ℝ}
    (ht1 : 1 < t) (ht3 : t < 3) (ht_le : t ≤ t₁) (ht₁_le : t₁ ≤ 3 * t / (3 - t)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (vBar : Half3 → ℝ) (GBar : Half3 → Half3) (E : Half3 → (Half3 →L[ℝ] Half3))
        (FBar : Half3 → Half3) (hBar : Half3 → ℝ),
        HasWeakFDerivOn volume (⊤ : Opens Half3) vBar (fun w ↦ innerSL ℝ (GBar w)) →
        MemLp vBar (ENNReal.ofReal t) volume →
        MemLp GBar (ENNReal.ofReal t) volume →
        AEStronglyMeasurable E volume →
        (∀ w, ‖E w‖ ≤ δ) →
        MemLp FBar (ENNReal.ofReal t) volume →
        MemLp FBar (ENNReal.ofReal t₁) volume →
        MemLp hBar (ENNReal.ofReal t) volume →
        (∀ φ : 𝓓((⊤ : Opens Half3), ℝ),
          ∫ w : Half3, (⟪GBar w + E w (GBar w), ∇ (φ : Half3 → ℝ) w⟫_ℝ + vBar w * φ w) =
            (∫ w : Half3, ⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ) + ∫ w : Half3, hBar w * φ w) →
        MemLp vBar (ENNReal.ofReal t₁) volume ∧ MemLp GBar (ENNReal.ofReal t₁) volume := by
  obtain ⟨δ, hδ_pos, hboot⟩ :=
    PaperLib.Analysis.StokesOseenExterior.exists_delta_wholeSpace_div_bootstrap (n := 3)
      ht1 (by simpa using ht3) ht_le (by simpa using ht₁_le)
  refine ⟨δ, hδ_pos, fun vBar GBar E FBar hBar hvBar_wfd hvBar_t hGBar_t hE_meas hE_bd
    hFBar_t hFBar_t₁ hhBar_t hpde_half ↦ ?_⟩
  let pt : ℝ≥0∞ := ENNReal.ofReal t
  let pt₁ : ℝ≥0∞ := ENNReal.ofReal t₁
  let uE : Euclid3 → ℝ := vBar ∘ splitEquiv.symm
  let gE : Euclid3 → Euclid3 := fun x ↦ splitEquiv (GBar (splitEquiv.symm x))
  let EE : Euclid3 → (Euclid3 →L[ℝ] Euclid3) := fun x ↦
    splitEquiv.toContinuousLinearMap.comp
      ((E (splitEquiv.symm x)).comp splitEquiv.symm.toContinuousLinearMap)
  let FE : Euclid3 → Euclid3 := fun x ↦ splitEquiv (FBar (splitEquiv.symm x))
  let hE : Euclid3 → ℝ := hBar ∘ splitEquiv.symm
  have huE_wfd : HasWeakFDerivOn volume (⊤ : Opens Euclid3) uE (fun x ↦ innerSL ℝ (gE x)) := by
    have hraw := hvBar_wfd.comp_measurePreserving (U := (⊤ : Opens Euclid3))
      splitEquiv.symm.measurePreserving
      ((splitEquiv.symm.toContinuousLinearEquiv.contDiff
        (n := 1)).locallyLipschitz.locallyLipschitzOn (s := Set.univ))
      (mapsTo_univ _ _)
    refine hraw.congr_ae_deriv (ae_of_all _ fun x ↦ ContinuousLinearMap.ext fun h ↦ ?_)
    have hfd : fderiv ℝ (splitEquiv.symm : Euclid3 → Half3) x =
        splitEquiv.symm.toContinuousLinearMap :=
      (splitEquiv.symm.toContinuousLinearMap.hasFDerivAt (x := x)).fderiv
    rw [ContinuousLinearMap.comp_apply, hfd, innerSL_apply_apply, innerSL_apply_apply]
    exact (splitEquiv.inner_map_eq_flip (GBar (splitEquiv.symm x)) h).symm
  have huE_t : MemLp uE pt volume :=
    hvBar_t.comp_measurePreserving splitEquiv.symm.measurePreserving
  have hgE_t : MemLp gE pt volume :=
    splitEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hGBar_t.comp_measurePreserving splitEquiv.symm.measurePreserving)
  have hFE_t : MemLp FE pt volume :=
    splitEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hFBar_t.comp_measurePreserving splitEquiv.symm.measurePreserving)
  have hFE_t₁ : MemLp FE pt₁ volume :=
    splitEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hFBar_t₁.comp_measurePreserving splitEquiv.symm.measurePreserving)
  have hhE_t : MemLp hE pt volume :=
    hhBar_t.comp_measurePreserving splitEquiv.symm.measurePreserving
  have hEE_meas : AEStronglyMeasurable EE volume := by
    have h1 : AEStronglyMeasurable (fun x : Euclid3 ↦ E (splitEquiv.symm x)) volume :=
      hE_meas.comp_measurePreserving splitEquiv.symm.measurePreserving
    have hcomp_cont : Continuous fun T : Half3 →L[ℝ] Half3 ↦
        splitEquiv.toContinuousLinearMap.comp (T.comp splitEquiv.symm.toContinuousLinearMap) :=
      ((ContinuousLinearMap.compL ℝ Euclid3 Half3 Euclid3)
        splitEquiv.toContinuousLinearMap).continuous.comp
        ((ContinuousLinearMap.compL ℝ Euclid3 Half3 Half3).flip
          splitEquiv.symm.toContinuousLinearMap).continuous
    exact hcomp_cont.comp_aestronglyMeasurable h1
  have hEE_bd : ∀ᵐ x ∂volume, ‖EE x‖ ≤ δ := ae_of_all _ fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun y ↦ ?_
    change ‖splitEquiv (E (splitEquiv.symm x) (splitEquiv.symm y))‖ ≤ δ * ‖y‖
    rw [splitEquiv.norm_map]
    calc ‖E (splitEquiv.symm x) (splitEquiv.symm y)‖
        ≤ ‖E (splitEquiv.symm x)‖ * ‖splitEquiv.symm y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ δ * ‖y‖ := by
          rw [splitEquiv.symm.norm_map]
          exact mul_le_mul_of_nonneg_right (hE_bd (splitEquiv.symm x)) (norm_nonneg _)
  have hpde_euc : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      ∫ x : Euclid3, (⟪gE x + EE x (gE x), ∇ (φ : Euclid3 → ℝ) x⟫_ℝ + uE x * φ x) =
        (∫ x : Euclid3, ⟪FE x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ) + ∫ x : Euclid3, hE x * φ x := by
    intro φ
    let φH : 𝓓((⊤ : Opens Half3), ℝ) :=
      TestFunction.mk ((φ : Euclid3 → ℝ) ∘ splitEquiv)
        (φ.contDiff.comp splitEquiv.toContinuousLinearEquiv.contDiff)
        (HasCompactSupport.of_support_subset_isCompact
          (φ.hasCompactSupport.isCompact.image splitEquiv.symm.continuous) fun w hw ↦
            ⟨splitEquiv w, subset_tsupport _ hw, splitEquiv.symm_apply_apply w⟩)
        (subset_univ _)
    have hgrad_φH : ∀ w, ∇ (φH : Half3 → ℝ) w =
        splitEquiv.symm (∇ (φ : Euclid3 → ℝ) (splitEquiv w)) := fun w ↦ by
      apply ext_inner_right ℝ; intro h
      have hd : HasFDerivAt (φH : Half3 → ℝ)
          ((fderiv ℝ (φ : Euclid3 → ℝ) (splitEquiv w)).comp splitEquiv.toContinuousLinearMap) w :=
        (φ.contDiff.differentiable (by simp) (splitEquiv w)).hasFDerivAt.comp w
          (splitEquiv.toContinuousLinearMap.hasFDerivAt (x := w))
      rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
      change ⟪∇ (φ : Euclid3 → ℝ) (splitEquiv w), splitEquiv h⟫_ℝ =
        ⟪splitEquiv.symm (∇ (φ : Euclid3 → ℝ) (splitEquiv w)), h⟫_ℝ
      exact (splitEquiv.symm.inner_map_eq_flip _ _).symm
    have hmp := splitEquiv.measurePreserving
    have hme := splitEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have h1 := hmp.integral_comp hme
      (fun x ↦ ⟪gE x + EE x (gE x), ∇ (φ : Euclid3 → ℝ) x⟫_ℝ + uE x * φ x)
    have h2 := hmp.integral_comp hme (fun x ↦ ⟪FE x, ∇ (φ : Euclid3 → ℝ) x⟫_ℝ)
    have h3 := hmp.integral_comp hme (fun x ↦ hE x * φ x)
    rw [← h1, ← h2, ← h3]
    have hlhs : (fun w ↦ ⟪gE (splitEquiv w) + EE (splitEquiv w) (gE (splitEquiv w)),
          ∇ (φ : Euclid3 → ℝ) (splitEquiv w)⟫_ℝ + uE (splitEquiv w) * φ (splitEquiv w)) =
        fun w ↦ ⟪GBar w + E w (GBar w), ∇ (φH : Half3 → ℝ) w⟫_ℝ + vBar w * φH w := by
      funext w
      have hterm : gE (splitEquiv w) + EE (splitEquiv w) (gE (splitEquiv w)) =
          splitEquiv (GBar w + E w (GBar w)) := by
        change splitEquiv (GBar (splitEquiv.symm (splitEquiv w))) +
          splitEquiv (E (splitEquiv.symm (splitEquiv w))
            (splitEquiv.symm (splitEquiv (GBar (splitEquiv.symm (splitEquiv w)))))) = _
        rw [splitEquiv.symm_apply_apply, splitEquiv.symm_apply_apply, map_add]
      rw [hterm, hgrad_φH w, splitEquiv.inner_map_eq_flip]
      dsimp only [uE, φH, Function.comp_apply, TestFunction.coe_mk]
      rw [splitEquiv.symm_apply_apply]
    have hrhs1 : (fun w ↦ ⟪FE (splitEquiv w), ∇ (φ : Euclid3 → ℝ) (splitEquiv w)⟫_ℝ) =
        fun w ↦ ⟪FBar w, ∇ (φH : Half3 → ℝ) w⟫_ℝ := by
      funext w
      rw [hgrad_φH w]
      dsimp only [FE]
      rw [splitEquiv.symm_apply_apply, splitEquiv.inner_map_eq_flip]
    have hrhs2 : (fun w ↦ hE (splitEquiv w) * φ (splitEquiv w)) =
        fun w ↦ hBar w * φH w := by
      funext w
      dsimp only [hE, φH, Function.comp_apply, TestFunction.coe_mk]
      rw [splitEquiv.symm_apply_apply]
    rw [hlhs, hrhs1, hrhs2]
    exact hpde_half φH
  obtain ⟨huE_t₁, hgE_t₁⟩ := hboot uE gE EE FE hE huE_wfd huE_t hgE_t hEE_meas hEE_bd
    hFE_t hFE_t₁ hhE_t hpde_euc
  have hvBar_t₁ : MemLp vBar pt₁ volume := by
    have hEq : vBar = uE ∘ splitEquiv := by
      funext w; exact congrArg vBar (splitEquiv.symm_apply_apply w).symm
    rw [hEq]
    exact huE_t₁.comp_measurePreserving splitEquiv.measurePreserving
  have hGBar_t₁ : MemLp GBar pt₁ volume := by
    have hEq : GBar = fun w ↦ splitEquiv.symm (gE (splitEquiv w)) := by
      funext w
      dsimp only [gE]
      rw [splitEquiv.symm_apply_apply, splitEquiv.symm_apply_apply]
    rw [hEq]
    exact splitEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hgE_t₁.comp_measurePreserving splitEquiv.measurePreserving)
  exact ⟨hvBar_t₁, hGBar_t₁⟩

/-- Reflected weak whole-space divergence-form PDE on `Half3` derived from the half-ball weak
Neumann identity on `H₊`. -/
private theorem half3_reflected_neumann_pde {t r : ℝ} (ht1 : 1 < t)
    {η : Half3 → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ ball (0 : Half3) (2 * r))
    {A Abar : Half3 → (Half3 →L[ℝ] Half3)} {gFlat GPos FPos : Half3 → Half3}
    {vBar h0Pos : Half3 → ℝ}
    (hvBar_t : MemLp vBar (ENNReal.ofReal t) volume)
    (hAG_mem : MemLp (fun w ↦ Abar w (GPos w +
      normalLinearReflection Euclid2 (GPos (normalLinearReflection Euclid2 w))))
      (ENNReal.ofReal t) volume)
    (hFBar_t : MemLp (fun w ↦ FPos w +
      normalLinearReflection Euclid2 (FPos (normalLinearReflection Euclid2 w)))
      (ENNReal.ofReal t) volume)
    (hh0Pos_t : MemLp h0Pos (ENNReal.ofReal t) volume)
    (hGPos_zero : ∀ w, ¬ (0 < w.fst) → GPos w = 0)
    (hFPos_zero : ∀ w, ¬ (0 < w.fst) → FPos w = 0)
    (hh0Pos_zero : ∀ w, ¬ (0 < w.fst) → h0Pos w = 0)
    (hh0Pos_pos : ∀ w, 0 < w.fst → h0Pos w = -⟪A w (gFlat w), ∇ η w⟫_ℝ)
    (hAbar_symm : ∀ w, 0 < w.fst → ∀ x : Half3,
      Abar (normalLinearReflection Euclid2 w) (normalLinearReflection Euclid2 x) =
        normalLinearReflection Euclid2 (Abar w x))
    (hAbar_GPos : ∀ w, 0 < w.fst → Abar w (GPos w) = η w • A w (gFlat w) + FPos w)
    (hneum : ∀ ψ : Half3 → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Half3) (2 * r) →
      ∫ w in (normalHalfSpace (E := Euclid2) 0 : Set Half3), ⟪A w (gFlat w), ∇ ψ w⟫_ℝ = 0)
    (φ : 𝓓((⊤ : Opens Half3), ℝ)) :
    let R := normalLinearReflection Euclid2
    let GBar : Half3 → Half3 := fun w ↦ GPos w + R (GPos (R w))
    let FBar : Half3 → Half3 := fun w ↦ FPos w + R (FPos (R w))
    let hBar : Half3 → ℝ := fun w ↦ h0Pos w + h0Pos (R w) + vBar w
    ∫ w : Half3, (⟪Abar w (GBar w), ∇ (φ : Half3 → ℝ) w⟫_ℝ + vBar w * φ w) =
      (∫ w : Half3, ⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ) + ∫ w : Half3, hBar w * φ w := by
  let R : Half3 ≃ₗᵢ[ℝ] Half3 := normalLinearReflection Euclid2
  let GBar : Half3 → Half3 := fun w ↦ GPos w + R (GPos (R w))
  let FBar : Half3 → Half3 := fun w ↦ FPos w + R (FPos (R w))
  let hBar : Half3 → ℝ := fun w ↦ h0Pos w + h0Pos (R w) + vBar w
  let pt : ℝ≥0∞ := ENNReal.ofReal t
  have ht_ge1 : (1 : ℝ≥0∞) ≤ pt := ENNReal.one_le_ofReal.mpr ht1.le
  have hR_self : ∀ w, R (R w) = w := normalLinearReflection_normalLinearReflection
  have hR_symm : R.symm = R := by ext p; exact R.symm_apply_eq.2 (hR_self p).symm
  have hR_inner : ∀ a b : Half3, ⟪R a, b⟫_ℝ = ⟪a, R b⟫_ℝ := fun a b ↦ by
    rw [R.inner_map_eq_flip, hR_symm]
  have hR_me := R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hφ_cd : ContDiff ℝ ∞ (φ : Half3 → ℝ) := φ.contDiff
  have hφ_cs : HasCompactSupport (φ : Half3 → ℝ) := φ.hasCompactSupport
  have hφ_grad_cont : Continuous (∇ (φ : Half3 → ℝ)) :=
    (InnerProductSpace.toDual ℝ Half3).symm.continuous.comp (hφ_cd.continuous_fderiv (by simp))
  have hφ_grad_cs : HasCompactSupport (∇ (φ : Half3 → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun w hw ↦ by
      by_contra hnot
      have hev : (φ : Half3 → ℝ) =ᶠ[𝓝 w] 0 := by
        rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨(tsupport (φ : Half3 → ℝ))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
      exact hw (hev.gradient_eq.trans (gradient_fun_const w (0 : ℝ)))
  have hint_of_memLp_cs : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      {a b : Half3 → F}, MemLp a pt volume → Continuous b → HasCompactSupport b →
      Integrable (fun w ↦ ⟪a w, b w⟫_ℝ) volume := by
    intro F _ _ a b ha hb_cont hb_cs
    obtain ⟨Mb, hMb⟩ := hb_cont.bounded_above_of_compact_support hb_cs
    have ha_loc : IntegrableOn a (tsupport b) volume :=
      (ha.locallyIntegrable ht_ge1).integrableOn_isCompact hb_cs.isCompact
    have hdom : Integrable ((tsupport b).indicator (fun w ↦ ‖a w‖ * Mb)) volume := by
      rw [integrable_indicator_iff (isClosed_tsupport b).measurableSet]
      exact ha_loc.norm.mul_const Mb
    refine hdom.mono' (ha.aestronglyMeasurable.inner hb_cont.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ tsupport b
    · rw [indicator_of_mem hw]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hMb w) (norm_nonneg _))
    · rw [indicator_of_notMem hw, image_eq_zero_of_notMem_tsupport hw, inner_zero_right, norm_zero]
  have hI_AG : Integrable (fun w ↦ ⟪Abar w (GBar w), ∇ (φ : Half3 → ℝ) w⟫_ℝ) volume :=
    hint_of_memLp_cs hAG_mem hφ_grad_cont hφ_grad_cs
  have hI_v : Integrable (fun w ↦ vBar w * φ w) volume := by
    refine (hint_of_memLp_cs hvBar_t hφ_cd.continuous hφ_cs).congr (ae_of_all _ fun w ↦ ?_)
    change φ w * vBar w = vBar w * φ w; ring
  have hI_F : Integrable (fun w ↦ ⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ) volume :=
    hint_of_memLp_cs hFBar_t hφ_grad_cont hφ_grad_cs
  have hI_h0 : Integrable (fun w ↦ (h0Pos w + h0Pos (R w)) * φ w) volume := by
    have hsum : MemLp (fun w ↦ h0Pos w + h0Pos (R w)) pt volume :=
      hh0Pos_t.add (hh0Pos_t.comp_measurePreserving R.measurePreserving)
    refine (hint_of_memLp_cs hsum hφ_cd.continuous hφ_cs).congr (ae_of_all _ fun w ↦ ?_)
    change φ w * (h0Pos w + h0Pos (R w)) = (h0Pos w + h0Pos (R w)) * φ w; ring
  -- Cancel `∫ vBar * φ` from both sides and fold the remaining three integrals onto `H₊`.
  change ∫ w : Half3, (⟪Abar w (GBar w), ∇ (φ : Half3 → ℝ) w⟫_ℝ + vBar w * φ w) =
    (∫ w : Half3, ⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ) + ∫ w : Half3, hBar w * φ w
  rw [integral_add hI_AG hI_v]
  have hhBar_split : (fun w ↦ hBar w * φ w) =
      fun w ↦ (h0Pos w + h0Pos (R w)) * φ w + vBar w * φ w := by
    funext w; dsimp [hBar]; ring
  rw [hhBar_split, integral_add hI_h0 hI_v, ← add_assoc]
  congr 1
  rw [integral_half3_eq_setIntegral_halfSpace_add_reflect hI_AG,
    integral_half3_eq_setIntegral_halfSpace_add_reflect hI_F,
    integral_half3_eq_setIntegral_halfSpace_add_reflect hI_h0]
  have hI_F_H : IntegrableOn
      (fun w ↦ ⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ + ⟪FBar (R w), ∇ (φ : Half3 → ℝ) (R w)⟫_ℝ)
      (normalHalfSpace (E := Euclid2) 0 : Set Half3) volume :=
    hI_F.integrableOn.add ((R.measurePreserving.integrable_comp_emb hR_me).2 hI_F).integrableOn
  have hI_h0_H : IntegrableOn
      (fun w ↦ (h0Pos w + h0Pos (R w)) * φ w + (h0Pos (R w) + h0Pos (R (R w))) * φ (R w))
      (normalHalfSpace (E := Euclid2) 0 : Set Half3) volume :=
    hI_h0.integrableOn.add ((R.measurePreserving.integrable_comp_emb hR_me).2 hI_h0).integrableOn
  change ∫ w in (normalHalfSpace (E := Euclid2) 0 : Set Half3),
      (⟪Abar w (GBar w), ∇ (φ : Half3 → ℝ) w⟫_ℝ +
        ⟪Abar (R w) (GBar (R w)), ∇ (φ : Half3 → ℝ) (R w)⟫_ℝ) =
    (∫ w in (normalHalfSpace (E := Euclid2) 0 : Set Half3),
      (⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ + ⟪FBar (R w), ∇ (φ : Half3 → ℝ) (R w)⟫_ℝ)) +
    ∫ w in (normalHalfSpace (E := Euclid2) 0 : Set Half3),
      ((h0Pos w + h0Pos (R w)) * φ w + (h0Pos (R w) + h0Pos (R (R w))) * φ (R w))
  rw [← integral_add hI_F_H hI_h0_H]
  -- Apply `hneum` to the compactly supported `C^1` function `ψ w := η w * (φ w + φ (R w))`.
  let φSymm : Half3 → ℝ := fun w ↦ (φ : Half3 → ℝ) w + (φ : Half3 → ℝ) (R w)
  let ψ : Half3 → ℝ := fun w ↦ η w * φSymm w
  have hφSymm_cd : ContDiff ℝ ∞ φSymm :=
    hφ_cd.add (hφ_cd.comp R.toContinuousLinearEquiv.contDiff)
  have hψ_cd : ContDiff ℝ 1 ψ := (hη_cd.mul hφSymm_cd).of_le (by simp)
  have hψ_cs : HasCompactSupport ψ := hη_cs.mul_right
  have hψ_supp : tsupport ψ ⊆ ball (0 : Half3) (2 * r) :=
    (tsupport_mul_subset_left (f := η) (g := φSymm)).trans hη_supp
  have hneum_ψ : ∫ w in (normalHalfSpace (E := Euclid2) 0 : Set Half3),
      ⟪A w (gFlat w), ∇ ψ w⟫_ℝ = 0 := hneum ψ hψ_cd hψ_cs hψ_supp
  have hgrad_φSymm : ∀ w, ∇ φSymm w =
      ∇ (φ : Half3 → ℝ) w + R (∇ (φ : Half3 → ℝ) (R w)) := fun w ↦ by
    have h1 := ((hφ_cd.differentiable (by simp)) w).hasFDerivAt
    have h2 := ((hφ_cd.comp R.toContinuousLinearEquiv.contDiff).differentiable (by simp)
      w).hasFDerivAt
    have hsum : HasFDerivAt φSymm (fderiv ℝ (φ : Half3 → ℝ) w +
        fderiv ℝ ((φ : Half3 → ℝ) ∘ R) w) w := h1.add h2
    change (InnerProductSpace.toDual ℝ Half3).symm (fderiv ℝ φSymm w) = _
    rw [hsum.fderiv, map_add]
    congr 1
    exact gradient_comp_normalLinearReflection (hφ_cd.differentiable (by simp)) w
  have hgrad_ψ : ∀ w, ∇ ψ w = η w • ∇ φSymm w + φSymm w • ∇ η w := fun w ↦ by
    have h1 := (hη_cd.differentiable (by simp) w).hasFDerivAt
    have h2 := (hφSymm_cd.differentiable (by simp) w).hasFDerivAt
    have hmul : HasFDerivAt ψ (η w • fderiv ℝ φSymm w + φSymm w • fderiv ℝ η w) w :=
      h1.mul h2
    change (InnerProductSpace.toDual ℝ Half3).symm (fderiv ℝ ψ w) = _
    rw [hmul.fderiv, map_add, map_smul, map_smul]
    rfl
  -- Pointwise check on `H₊`: LHS integrand = RHS integrand + `⟪A w (gFlat w), ∇ ψ w⟫`.
  have hpt_H : ∀ w ∈ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
      ⟪Abar w (GBar w), ∇ (φ : Half3 → ℝ) w⟫_ℝ +
        ⟪Abar (R w) (GBar (R w)), ∇ (φ : Half3 → ℝ) (R w)⟫_ℝ =
      (⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ + ⟪FBar (R w), ∇ (φ : Half3 → ℝ) (R w)⟫_ℝ +
        ((h0Pos w + h0Pos (R w)) * φ w + (h0Pos (R w) + h0Pos (R (R w))) * φ (R w))) +
      ⟪A w (gFlat w), ∇ ψ w⟫_ℝ := fun w hw ↦ by
    have hwpos : 0 < w.fst := (mem_normalHalfSpace (E := Euclid2) 0 w).1 hw
    have hRw_not : ¬ (0 < (R w).fst) := by
      rw [show (R w).fst = -w.fst by simp [R, normalLinearReflection_apply]]; linarith
    have hGBar_w : GBar w = GPos w := by simp [GBar, hGPos_zero (R w) hRw_not]
    have hGBar_Rw : GBar (R w) = R (GPos w) := by
      simp [GBar, hGPos_zero (R w) hRw_not, hR_self]
    have hFBar_w : FBar w = FPos w := by simp [FBar, hFPos_zero (R w) hRw_not]
    have hFBar_Rw : FBar (R w) = R (FPos w) := by
      simp [FBar, hFPos_zero (R w) hRw_not, hR_self]
    have hh0_Rw : h0Pos (R w) = 0 := hh0Pos_zero (R w) hRw_not
    rw [hGBar_w, hGBar_Rw, hFBar_w, hFBar_Rw, hh0_Rw, hR_self, hAbar_symm w hwpos,
      hR_inner, hR_inner, ← inner_add_right, ← inner_add_right, ← hgrad_φSymm w,
      hAbar_GPos w hwpos, inner_add_left, inner_smul_left, hgrad_ψ w, inner_add_right,
      inner_smul_right, inner_smul_right, hh0Pos_pos w hwpos]
    simp only [φSymm, conj_trivial]
    ring
  have hI_LHS_H : IntegrableOn
      (fun w ↦ ⟪Abar w (GBar w), ∇ (φ : Half3 → ℝ) w⟫_ℝ +
        ⟪Abar (R w) (GBar (R w)), ∇ (φ : Half3 → ℝ) (R w)⟫_ℝ)
      (normalHalfSpace (E := Euclid2) 0 : Set Half3) volume :=
    hI_AG.integrableOn.add ((R.measurePreserving.integrable_comp_emb hR_me).2 hI_AG).integrableOn
  have hI_RHS_H : IntegrableOn
      (fun w ↦ ⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ + ⟪FBar (R w), ∇ (φ : Half3 → ℝ) (R w)⟫_ℝ +
        ((h0Pos w + h0Pos (R w)) * φ w + (h0Pos (R w) + h0Pos (R (R w))) * φ (R w)))
      (normalHalfSpace (E := Euclid2) 0 : Set Half3) volume :=
    hI_F_H.add hI_h0_H
  have hI_neum_H : IntegrableOn (fun w ↦ ⟪A w (gFlat w), ∇ ψ w⟫_ℝ)
      (normalHalfSpace (E := Euclid2) 0 : Set Half3) volume := by
    have hdiff : EqOn (fun w ↦ ⟪A w (gFlat w), ∇ ψ w⟫_ℝ)
        (fun w ↦ (⟪Abar w (GBar w), ∇ (φ : Half3 → ℝ) w⟫_ℝ +
          ⟪Abar (R w) (GBar (R w)), ∇ (φ : Half3 → ℝ) (R w)⟫_ℝ) -
          (⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ + ⟪FBar (R w), ∇ (φ : Half3 → ℝ) (R w)⟫_ℝ +
            ((h0Pos w + h0Pos (R w)) * φ w + (h0Pos (R w) + h0Pos (R (R w))) * φ (R w))))
        (normalHalfSpace (E := Euclid2) 0 : Set Half3) := fun w hw ↦ by
      linarith [hpt_H w hw]
    exact (hI_LHS_H.sub hI_RHS_H).congr_fun hdiff.symm
      (normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet
  rw [setIntegral_congr_fun (normalHalfSpace (E := Euclid2) 0).isOpen.measurableSet hpt_H,
    integral_add hI_RHS_H hI_neum_H, hneum_ψ, add_zero]

/-- One step of the flattened half-ball Neumann regularity bootstrap: if `A` is within `δ` of the
identity on `ball 0 (2r)`, `(uFlat, gFlat)` satisfies the weak divergence-form Neumann equation on
`ball 0 (2r) ∩ H₊`, and `uFlat ∈ L^t ∩ L^{t₁}`, `gFlat ∈ L^t`, then the cut-off even reflection
`(vBar, GBar)` belongs to `W^{1, t₁}(Half3)` and agrees with `(uFlat, gFlat)` on `ball 0 r ∩ H₊`. -/
private theorem local_halfBall_neumann_bootstrap_step {t t₁ : ℝ}
    (ht1 : 1 < t) (ht3 : t < 3) (ht_le : t ≤ t₁) (ht₁_le : t₁ ≤ 3 * t / (3 - t)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {r : ℝ} (_hr : 0 < r)
        {A : Half3 → (Half3 →L[ℝ] Half3)}
        (_hA_cont : Continuous A)
        (_hA_close : ∀ w ∈ ball (0 : Half3) (2 * r), ‖A w - ContinuousLinearMap.id ℝ Half3‖ ≤ δ)
        {uFlat : Half3 → ℝ} {gFlat : Half3 → Half3},
        let Bpos : Opens Half3 :=
          ⟨ball (0 : Half3) (2 * r) ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
            isOpen_ball.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩
        HasWeakFDerivOn volume Bpos uFlat (fun w ↦ innerSL ℝ (gFlat w)) →
        MemLp uFlat (ENNReal.ofReal t) (volume.restrict (Bpos : Set Half3)) →
        MemLp uFlat (ENNReal.ofReal t₁) (volume.restrict (Bpos : Set Half3)) →
        MemLp gFlat (ENNReal.ofReal t) (volume.restrict (Bpos : Set Half3)) →
        (∀ φ : Half3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ ball (0 : Half3) (2 * r) →
          ∫ w in (normalHalfSpace (E := Euclid2) 0 : Set Half3),
            ⟪A w (gFlat w), ∇ φ w⟫_ℝ = 0) →
        ∃ (vBar : Half3 → ℝ) (GBar : Half3 → Half3),
          HasWeakFDerivOn volume (⊤ : Opens Half3) vBar (fun w ↦ innerSL ℝ (GBar w)) ∧
          MemLp vBar (ENNReal.ofReal t₁) volume ∧
          MemLp GBar (ENNReal.ofReal t₁) volume ∧
          (∀ w ∈ ball (0 : Half3) r ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
            vBar w = uFlat w ∧ GBar w = gFlat w) := by
  obtain ⟨δ, hδ_pos, hboot⟩ := half3_div_bootstrap ht1 ht3 ht_le ht₁_le
  refine ⟨δ, hδ_pos, fun {r} hr {A} hA_cont hA_close {uFlat gFlat} hwfd hu_t hu_t₁ hg_t
    hneum ↦ ?_⟩
  let Bpos : Opens Half3 :=
    ⟨ball (0 : Half3) (2 * r) ∩ (normalHalfSpace (E := Euclid2) 0 : Set Half3),
      isOpen_ball.inter (normalHalfSpace (E := Euclid2) 0).isOpen⟩
  let R : Half3 ≃ₗᵢ[ℝ] Half3 := normalLinearReflection Euclid2
  have hR_self : ∀ w, R (R w) = w := normalLinearReflection_normalLinearReflection
  have hR_symm : R.symm = R := by ext p; exact R.symm_apply_eq.2 (hR_self p).symm
  have hR_inner : ∀ a b : Half3, ⟪R a, b⟫_ℝ = ⟪a, R b⟫_ℝ := fun a b ↦ by
    rw [R.inner_map_eq_flip, hR_symm]
  have hR_me := R.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have ht_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := ENNReal.one_le_ofReal.mpr ht1.le
  let pt : ℝ≥0∞ := ENNReal.ofReal t
  let pt₁ : ℝ≥0∞ := ENNReal.ofReal t₁
  -- Build symmetric cutoff `η` supported in `ball 0 (2 * r)`, equal to `1` on `closedBall 0 r`.
  obtain ⟨η, hη_cd, hη_cs, hη_supp, hη_one, hη_symm⟩ := exists_symmetric_cutoff_half3 hr
  have hη_grad_cont : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ Half3).symm.continuous.comp (hη_cd.continuous_fderiv (by simp))
  have hη_grad_cs : HasCompactSupport (∇ η) :=
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun w hw ↦ by
      by_contra hnot
      have hev : η =ᶠ[𝓝 w] 0 := by
        rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨(tsupport η)ᶜ, (isClosed_tsupport η).isOpen_compl.mem_nhds hnot,
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
      exact hw (hev.gradient_eq.trans (gradient_fun_const w (0 : ℝ)))
  obtain ⟨Mη, hMη⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_cs
  obtain ⟨Mgη, hMgη⟩ := hη_grad_cont.bounded_above_of_compact_support hη_grad_cs
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  have hMgη0 : 0 ≤ Mgη := (norm_nonneg _).trans (hMgη 0)
  have hη_zero_off : ∀ w ∉ ball (0 : Half3) (2 * r), η w = 0 := fun w hw ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hw (hη_supp hmem)
  have hgradη_zero_off : ∀ w ∉ ball (0 : Half3) (2 * r), ∇ η w = 0 := fun w hw ↦ by
    have hnot : w ∉ tsupport η := fun hmem ↦ hw (hη_supp hmem)
    have hev : η =ᶠ[𝓝 w] 0 := by
      rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      exact ⟨(tsupport η)ᶜ, (isClosed_tsupport η).isOpen_compl.mem_nhds hnot,
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
    exact hev.gradient_eq.trans (gradient_fun_const w (0 : ℝ))
  have hA_op_bd : ∀ w ∈ ball (0 : Half3) (2 * r), ‖A w‖ ≤ 1 + δ := fun w hw ↦ by
    have h1 := norm_add_le (A w - ContinuousLinearMap.id ℝ Half3) (ContinuousLinearMap.id ℝ Half3)
    rw [sub_add_cancel] at h1
    have hid : ‖ContinuousLinearMap.id ℝ Half3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hA_close w hw]
  -- Define half-space pieces and their even/odd reflections.
  let vPos : Half3 → ℝ := fun w ↦ if 0 < w.fst then η w * uFlat w else 0
  let GPos : Half3 → Half3 := fun w ↦ if 0 < w.fst then η w • gFlat w + uFlat w • ∇ η w else 0
  let vBar : Half3 → ℝ := fun w ↦ vPos w + vPos (R w)
  let GBar : Half3 → Half3 := fun w ↦ GPos w + R (GPos (R w))
  let FPos : Half3 → Half3 := fun w ↦ if 0 < w.fst then A w (uFlat w • ∇ η w) else 0
  let FBar : Half3 → Half3 := fun w ↦ FPos w + R (FPos (R w))
  let h0Pos : Half3 → ℝ := fun w ↦ if 0 < w.fst then -⟪A w (gFlat w), ∇ η w⟫_ℝ else 0
  let hBar : Half3 → ℝ := fun w ↦ h0Pos w + h0Pos (R w) + vBar w
  let Abar : Half3 → (Half3 →L[ℝ] Half3) := fun w ↦
    if ‖w‖ < 2 * r then
      if 0 < w.fst then A w
      else R.toContinuousLinearMap.comp ((A (R w)).comp R.toContinuousLinearMap)
    else ContinuousLinearMap.id ℝ Half3
  let E : Half3 → (Half3 →L[ℝ] Half3) := fun w ↦ Abar w - ContinuousLinearMap.id ℝ Half3
  -- Measurability & Lp membership of `vPos, GPos, FPos, h0Pos`.
  have hBpos_meas : MeasurableSet (Bpos : Set Half3) := Bpos.isOpen.measurableSet
  have hvPos_meas_B : AEStronglyMeasurable vPos (volume.restrict (Bpos : Set Half3)) := by
    refine (hη_cd.continuous.aestronglyMeasurable.mul hu_t.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hBpos_meas] with w hw
    have hwpos : 0 < w.fst := (mem_normalHalfSpace (E := Euclid2) 0 w).1 hw.2
    simp [vPos, hwpos]
  have hvPos_t : MemLp vPos pt volume :=
    memLp_of_halfBall_bound hu_t hvPos_meas_B
      (fun w hw ↦ by simp [vPos, hη_zero_off w hw])
      (fun w hw ↦ by simp [vPos, hw])
      (fun w _ hwpos ↦ by
        simp only [vPos, hwpos, ↓reduceIte, norm_mul]
        exact mul_le_mul_of_nonneg_right (hMη w) (norm_nonneg _))
  have hvPos_t₁ : MemLp vPos pt₁ volume :=
    memLp_of_halfBall_bound hu_t₁ hvPos_meas_B
      (fun w hw ↦ by simp [vPos, hη_zero_off w hw])
      (fun w hw ↦ by simp [vPos, hw])
      (fun w _ hwpos ↦ by
        simp only [vPos, hwpos, ↓reduceIte, norm_mul]
        exact mul_le_mul_of_nonneg_right (hMη w) (norm_nonneg _))
  have hGPos_t : MemLp GPos pt volume := by
    let G1 : Half3 → Half3 := fun w ↦ if 0 < w.fst then η w • gFlat w else 0
    let G2 : Half3 → Half3 := fun w ↦ if 0 < w.fst then uFlat w • ∇ η w else 0
    have hG1_meas : AEStronglyMeasurable G1 (volume.restrict (Bpos : Set Half3)) := by
      refine (hη_cd.continuous.aestronglyMeasurable.smul hg_t.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem hBpos_meas] with w hw
      have hwpos : 0 < w.fst := (mem_normalHalfSpace (E := Euclid2) 0 w).1 hw.2
      simp [G1, hwpos]
    have hG2_meas : AEStronglyMeasurable G2 (volume.restrict (Bpos : Set Half3)) := by
      refine (hu_t.aestronglyMeasurable.smul hη_grad_cont.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem hBpos_meas] with w hw
      have hwpos : 0 < w.fst := (mem_normalHalfSpace (E := Euclid2) 0 w).1 hw.2
      simp [G2, hwpos]
    have hG1_t : MemLp G1 pt volume :=
      memLp_of_halfBall_bound hg_t hG1_meas
        (fun w hw ↦ by simp [G1, hη_zero_off w hw])
        (fun w hw ↦ by simp [G1, hw])
        (fun w _ hwpos ↦ by
          simp only [G1, hwpos, ↓reduceIte, norm_smul]
          exact mul_le_mul_of_nonneg_right (hMη w) (norm_nonneg _))
    have hG2_t : MemLp G2 pt volume :=
      memLp_of_halfBall_bound hu_t hG2_meas
        (fun w hw ↦ by simp [G2, hgradη_zero_off w hw])
        (fun w hw ↦ by simp [G2, hw])
        (fun w _ hwpos ↦ by
          simp only [G2, hwpos, ↓reduceIte, norm_smul]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hMgη w) (norm_nonneg _))
    have hsum : GPos = fun w ↦ G1 w + G2 w := by
      funext w; by_cases h : 0 < w.fst <;> simp [GPos, G1, G2, h]
    rw [hsum]
    exact hG1_t.add hG2_t
  have hFPos_meas_B : AEStronglyMeasurable FPos (volume.restrict (Bpos : Set Half3)) := by
    have hinner_meas : AEStronglyMeasurable (fun w ↦ uFlat w • ∇ η w)
        (volume.restrict (Bpos : Set Half3)) :=
      hu_t.aestronglyMeasurable.smul hη_grad_cont.aestronglyMeasurable
    have happ_meas : AEStronglyMeasurable (fun w ↦ A w (uFlat w • ∇ η w))
        (volume.restrict (Bpos : Set Half3)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hA_cont.aestronglyMeasurable.prodMk hinner_meas)
    refine happ_meas.congr ?_
    filter_upwards [ae_restrict_mem hBpos_meas] with w hw
    have hwpos : 0 < w.fst := (mem_normalHalfSpace (E := Euclid2) 0 w).1 hw.2
    simp [FPos, hwpos]
  have hFPos_t : MemLp FPos pt volume :=
    memLp_of_halfBall_bound hu_t hFPos_meas_B
      (fun w hw ↦ by simp [FPos, hgradη_zero_off w hw])
      (fun w hw ↦ by simp [FPos, hw])
      (fun w hw hwpos ↦ by
        simp only [FPos, hwpos, ↓reduceIte]
        calc ‖A w (uFlat w • ∇ η w)‖
            ≤ ‖A w‖ * ‖uFlat w • ∇ η w‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A w‖ * (‖uFlat w‖ * ‖∇ η w‖) := by rw [norm_smul]
          _ ≤ (1 + δ) * (‖uFlat w‖ * Mgη) := by
              refine mul_le_mul (hA_op_bd w hw)
                (mul_le_mul_of_nonneg_left (hMgη w) (norm_nonneg _)) (by positivity) (by positivity)
          _ = ((1 + δ) * Mgη) * ‖uFlat w‖ := by ring)
  have hFPos_t₁ : MemLp FPos pt₁ volume :=
    memLp_of_halfBall_bound hu_t₁ hFPos_meas_B
      (fun w hw ↦ by simp [FPos, hgradη_zero_off w hw])
      (fun w hw ↦ by simp [FPos, hw])
      (fun w hw hwpos ↦ by
        simp only [FPos, hwpos, ↓reduceIte]
        calc ‖A w (uFlat w • ∇ η w)‖
            ≤ ‖A w‖ * ‖uFlat w • ∇ η w‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A w‖ * (‖uFlat w‖ * ‖∇ η w‖) := by rw [norm_smul]
          _ ≤ (1 + δ) * (‖uFlat w‖ * Mgη) := by
              refine mul_le_mul (hA_op_bd w hw)
                (mul_le_mul_of_nonneg_left (hMgη w) (norm_nonneg _)) (by positivity) (by positivity)
          _ = ((1 + δ) * Mgη) * ‖uFlat w‖ := by ring)
  have hh0Pos_meas_B : AEStronglyMeasurable h0Pos (volume.restrict (Bpos : Set Half3)) := by
    have hAg : AEStronglyMeasurable (fun w ↦ A w (gFlat w))
        (volume.restrict (Bpos : Set Half3)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hA_cont.aestronglyMeasurable.prodMk hg_t.aestronglyMeasurable)
    refine (hAg.inner hη_grad_cont.aestronglyMeasurable).neg.congr ?_
    filter_upwards [ae_restrict_mem hBpos_meas] with w hw
    have hwpos : 0 < w.fst := (mem_normalHalfSpace (E := Euclid2) 0 w).1 hw.2
    simp [h0Pos, hwpos]
  have hh0Pos_t : MemLp h0Pos pt volume :=
    memLp_of_halfBall_bound hg_t hh0Pos_meas_B
      (fun w hw ↦ by simp only [h0Pos, hgradη_zero_off w hw, inner_zero_right, neg_zero, ite_self])
      (fun w hw ↦ by simp [h0Pos, hw])
      (fun w hw hwpos ↦ by
        simp only [h0Pos, hwpos, ↓reduceIte, norm_neg]
        calc ‖⟪A w (gFlat w), ∇ η w⟫_ℝ‖
            ≤ ‖A w (gFlat w)‖ * ‖∇ η w‖ := norm_inner_le_norm _ _
          _ ≤ (‖A w‖ * ‖gFlat w‖) * Mgη :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hMgη w) (norm_nonneg _)
                (by positivity)
          _ ≤ ((1 + δ) * ‖gFlat w‖) * Mgη :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hA_op_bd w hw) (norm_nonneg _)) hMgη0
          _ = ((1 + δ) * Mgη) * ‖gFlat w‖ := by ring)
  -- Lp bounds for reflected fields `vBar, GBar, FBar, hBar`.
  have hvBar_t : MemLp vBar pt volume :=
    hvPos_t.add (hvPos_t.comp_measurePreserving R.measurePreserving)
  have hGBar_t : MemLp GBar pt volume :=
    hGPos_t.add
      (R.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
        (hGPos_t.comp_measurePreserving R.measurePreserving))
  have hFBar_t : MemLp FBar pt volume :=
    hFPos_t.add
      (R.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
        (hFPos_t.comp_measurePreserving R.measurePreserving))
  have hFBar_t₁ : MemLp FBar pt₁ volume :=
    hFPos_t₁.add
      (R.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
        (hFPos_t₁.comp_measurePreserving R.measurePreserving))
  have hhBar_t : MemLp hBar pt volume :=
    (hh0Pos_t.add (hh0Pos_t.comp_measurePreserving R.measurePreserving)).add hvBar_t
  -- Weak derivative of `(vBar, GBar)` on `⊤ : Opens Half3`.
  have hvPos_wfd : HasWeakFDerivOn volume (normalHalfSpace (E := Euclid2) 0)
      vPos (fun w ↦ innerSL ℝ (GPos w)) :=
    hasWeakFDerivOn_halfSpace_of_ball_cutoff hr hη_cd hη_supp hwfd
      (hvPos_t.locallyIntegrable ht_ge1) (hGPos_t.locallyIntegrable ht_ge1)
  have hvBar_wfd : HasWeakFDerivOn volume (⊤ : Opens Half3)
      vBar (fun w ↦ innerSL ℝ (GBar w)) := by
    have href := hvPos_wfd.add_comp_normalReflection
      (hvPos_t.locallyIntegrable ht_ge1) (hGPos_t.locallyIntegrable ht_ge1)
      (fun w hw ↦ by
        have hnot : ¬ (0 < w.fst) := fun hpos ↦ hw ((mem_normalHalfSpace (E := Euclid2) 0 w).2 hpos)
        simp [vPos, hnot])
      (fun w hw ↦ by
        have hnot : ¬ (0 < w.fst) := fun hpos ↦ hw ((mem_normalHalfSpace (E := Euclid2) 0 w).2 hpos)
        simp [GPos, hnot])
    refine (href.congr_ae (ae_of_all _ fun w ↦ ?_)).congr_ae_deriv (ae_of_all _ fun w ↦ ?_)
    · simp only [vBar, normalReflection_zero_eq]; rfl
    · simp only [GBar, normalReflection_zero_eq]; rfl
  -- Pointwise norm bound and measurability for `E = Abar - id`.
  have hE_meas : AEStronglyMeasurable E volume := by
    have hRconj_cont : Continuous fun w : Half3 ↦
        R.toContinuousLinearMap.comp ((A (R w)).comp R.toContinuousLinearMap) := by
      have hAR : Continuous fun w : Half3 ↦ A (R w) := hA_cont.comp R.continuous
      exact ((ContinuousLinearMap.compL ℝ Half3 Half3 Half3)
        R.toContinuousLinearMap).continuous.comp
        (((ContinuousLinearMap.compL ℝ Half3 Half3 Half3).flip
          R.toContinuousLinearMap).continuous.comp hAR)
    have hAbar_meas : Measurable Abar := by
      refine Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet ?_
        measurable_const
      exact Measurable.ite
        (isOpen_lt continuous_const (WithLp.fstL 2 ℝ ℝ Euclid2).continuous).measurableSet
        hA_cont.measurable hRconj_cont.measurable
    exact (hAbar_meas.sub measurable_const).aestronglyMeasurable
  have hE_bd : ∀ w, ‖E w‖ ≤ δ := fun w ↦ by
    by_cases hb : ‖w‖ < 2 * r
    · have hwb : w ∈ ball (0 : Half3) (2 * r) := mem_ball_zero_iff.2 hb
      by_cases hpos : 0 < w.fst
      · simpa [E, Abar, hb, hpos] using hA_close w hwb
      · have hRw_b : R w ∈ ball (0 : Half3) (2 * r) := by
          simpa [mem_ball_zero_iff, R.norm_map] using hb
        have hEq : E w = R.toContinuousLinearMap.comp
            ((A (R w) - ContinuousLinearMap.id ℝ Half3).comp R.toContinuousLinearMap) := by
          refine ContinuousLinearMap.ext fun p ↦ ?_
          simp [E, Abar, hb, hpos, hR_self]
        rw [hEq]
        refine ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun p ↦ ?_
        change ‖R ((A (R w) - ContinuousLinearMap.id ℝ Half3) (R p))‖ ≤ δ * ‖p‖
        rw [R.norm_map]
        calc ‖(A (R w) - ContinuousLinearMap.id ℝ Half3) (R p)‖
            ≤ ‖A (R w) - ContinuousLinearMap.id ℝ Half3‖ * ‖R p‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ δ * ‖p‖ := by
              rw [R.norm_map]
              exact mul_le_mul_of_nonneg_right (hA_close (R w) hRw_b) (norm_nonneg _)
    · simp [E, Abar, hb, hδ_pos.le]
  -- Reflection symmetry of `Abar` on `H₊`.
  have hAbar_symm : ∀ w, 0 < w.fst → ∀ x : Half3, Abar (R w) (R x) = R (Abar w x) := by
    intro w hwpos x
    have hRw_not : ¬ (0 < (R w).fst) := by
      rw [show (R w).fst = -w.fst by simp [R, normalLinearReflection_apply]]; linarith
    by_cases hb : ‖w‖ < 2 * r
    · simp [Abar, hb, hwpos, hRw_not, hR_self]
    · simp [Abar, hb]
  -- Weak whole-space divergence-form PDE on `Half3`.
  have hAG_mem : MemLp (fun w ↦ Abar w (GBar w)) pt volume := by
    have hE_G : MemLp (fun w ↦ E w (GBar w)) pt volume := by
      refine (hGBar_t.norm.const_mul δ).mono' ?_ (ae_of_all _ fun w ↦ ?_)
      · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hE_meas.prodMk hGBar_t.aestronglyMeasurable)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hE_bd w) (norm_nonneg _))
    have hEq : (fun w ↦ Abar w (GBar w)) = fun w ↦ GBar w + E w (GBar w) := by
      funext w; simp [E]
    rw [hEq]
    exact hGBar_t.add hE_G
  have hpde_half : ∀ φ : 𝓓((⊤ : Opens Half3), ℝ),
      ∫ w : Half3, (⟪GBar w + E w (GBar w), ∇ (φ : Half3 → ℝ) w⟫_ℝ + vBar w * φ w) =
        (∫ w : Half3, ⟪FBar w, ∇ (φ : Half3 → ℝ) w⟫_ℝ) + ∫ w : Half3, hBar w * φ w := by
    intro φ
    have hAG_eq : ∀ w, GBar w + E w (GBar w) = Abar w (GBar w) := fun w ↦ by simp [E]
    simp_rw [hAG_eq]
    exact half3_reflected_neumann_pde ht1 hη_cd hη_cs hη_supp hvBar_t hAG_mem hFBar_t hh0Pos_t
      (fun w hw ↦ by simp [GPos, hw])
      (fun w hw ↦ by simp [FPos, hw])
      (fun w hw ↦ by simp [h0Pos, hw])
      (fun w hw ↦ by simp [h0Pos, hw])
      hAbar_symm
      (fun w hwpos ↦ by
        by_cases hb : ‖w‖ < 2 * r
        · simp [Abar, hb, hwpos, GPos, FPos, map_add, map_smul]
        · have hnb : w ∉ ball (0 : Half3) (2 * r) := by simpa [mem_ball_zero_iff] using hb
          simp [Abar, hb, GPos, FPos, hη_zero_off w hnb, hgradη_zero_off w hnb])
      hneum φ
  obtain ⟨hvBar_t₁, hGBar_t₁⟩ :=
    hboot vBar GBar E FBar hBar hvBar_wfd hvBar_t hGBar_t hE_meas hE_bd hFBar_t hFBar_t₁ hhBar_t
      hpde_half
  refine ⟨vBar, GBar, hvBar_wfd, hvBar_t₁, hGBar_t₁, fun w ⟨hwB, hwH⟩ ↦ ?_⟩
  have hwpos : 0 < w.fst := (mem_normalHalfSpace (E := Euclid2) 0 w).1 hwH
  have hRw_not : ¬ (0 < (R w).fst) := by
    rw [show (R w).fst = -w.fst by simp [R, normalLinearReflection_apply]]; linarith
  have hηw : η w = 1 := hη_one (ball_subset_closedBall hwB)
  have hgradη_w : ∇ η w = 0 := by
    have hev : η =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := by
      rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
      exact ⟨ball (0 : Half3) r, isOpen_ball.mem_nhds hwB,
        fun y hy ↦ hη_one (ball_subset_closedBall hy)⟩
    exact hev.gradient_eq.trans (gradient_fun_const w (1 : ℝ))
  exact ⟨by simp [vBar, vPos, hwpos, hRw_not, hηw],
    by simp [GBar, GPos, hwpos, hRw_not, hηw, hgradη_w]⟩

end HalfBallBootstrap

/-- Near every boundary point $z_0 \in \partial\Omega$ of a uniformly $C^{1,1}$ exterior domain, a
weak Neumann harmonic gradient $g \in L^q(\Omega)$ ($1 < q < 2$) improves locally to $L^2$. -/
theorem exists_nhds_memLp_two_at_frontier {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ u (fun x ↦ innerSL ℝ (g x)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict Ω))
    (hneum : ∀ ψ : Euclid3 → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ x in Ω, ⟪g x, ∇ ψ x⟫_ℝ = 0)
    {z₀ : Euclid3} (hz₀ : z₀ ∈ frontier Ω) :
    ∃ U : Set Euclid3, IsOpen U ∧ z₀ ∈ U ∧ MemLp g 2 (volume.restrict (Ω ∩ U)) := by
  -- Shift `u` by the exterior Sobolev constant so `u₁ ∈ L^{3q/(3-q)}(Ω)`.
  obtain ⟨_, _, hsob⟩ := exterior_sobolev_scalar_real hΩ hq1 (by linarith : q < 3)
  obtain ⟨c, hu₁_mem, _⟩ := hsob u g hu hg
  let u₁ : Euclid3 → ℝ := fun x ↦ u x - c
  have hu₁_wfd : HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ u₁ (fun x ↦ innerSL ℝ (g x)) := by
    have hconst : HasWeakFDerivOn volume ⟨Ω, hΩ.isOpen⟩ (fun _ : Euclid3 ↦ c)
        (fun _ ↦ (0 : Euclid3 →L[ℝ] ℝ)) :=
      (hasWeakFDerivOn_gradient_of_contDiffOn (Ω := ⟨Ω, hΩ.isOpen⟩)
        (contDiffOn_const (c := c))).congr_ae_deriv
        (ae_of_all _ fun _ ↦ by simp)
    exact (hu.sub hconst).congr_ae_deriv (ae_of_all _ fun _ ↦ by simp)
  -- Intermediate exponent `t₁ = min 2 (3q/(3-q)) ∈ (3/2, 2]`.
  let qstar : ℝ := 3 * q / (3 - q)
  have hq3_pos : 0 < 3 - q := by linarith
  have hqstar_gt_32 : (3 / 2 : ℝ) < qstar := by
    dsimp [qstar]; rw [lt_div_iff₀ hq3_pos]; linarith
  have hq_lt_qstar : q < qstar := by
    dsimp [qstar]; rw [lt_div_iff₀ hq3_pos]; nlinarith
  let t₁ : ℝ := min 2 qstar
  have ht₁_gt_32 : (3 / 2 : ℝ) < t₁ := lt_min (by norm_num) hqstar_gt_32
  have ht₁_gt1 : 1 < t₁ := by linarith
  have ht₁_le2 : t₁ ≤ 2 := min_le_left _ _
  have ht₁_lt3 : t₁ < 3 := by linarith
  have hq_le_t₁ : q ≤ t₁ := le_min hq2.le hq_lt_qstar.le
  have ht₁_le_qstar : t₁ ≤ qstar := min_le_right _ _
  have h2_le_t₁star : 2 ≤ 3 * t₁ / (3 - t₁) := by
    rw [le_div_iff₀ (by linarith : 0 < 3 - t₁)]; linarith
  -- Obtain small-perturbation thresholds for step 1 `(q → t₁)` and step 2 `(t₁ → 2)`.
  obtain ⟨δ₁, hδ₁_pos, hstep1⟩ :=
    local_halfBall_neumann_bootstrap_step hq1 (by linarith) hq_le_t₁ ht₁_le_qstar
  obtain ⟨δ₂, hδ₂_pos, hstep2⟩ :=
    local_halfBall_neumann_bootstrap_step ht₁_gt1 ht₁_lt3 ht₁_le2 h2_le_t₁star
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  -- Build an orthogonal-at-origin boundary flattening chart at `z₀`.
  obtain ⟨fc⟩ := exists_flatBoundaryChart hΩ hz₀
  have hopen_close : IsOpen {w : Half3 | ‖fc.tensor w - ContinuousLinearMap.id ℝ Half3‖ < δ} :=
    isOpen_lt (continuous_norm.comp (fc.continuous_tensor.sub continuous_const)) continuous_const
  have h0_close :
      (0 : Half3) ∈ {w : Half3 | ‖fc.tensor w - ContinuousLinearMap.id ℝ Half3‖ < δ} := by
    simp [fc.tensor_zero, hδ_pos]
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen_close 0 h0_close
  let r : ℝ := min (fc.radius / 2) (r₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos fc.radius_pos) (half_pos hr₁_pos)
  have h2r_le_rad : 2 * r ≤ fc.radius := by
    have : r ≤ fc.radius / 2 := min_le_left _ _; linarith
  have h2r_le_r₁ : 2 * r ≤ r₁ := by
    have : r ≤ r₁ / 2 := min_le_right _ _; linarith
  have hA_close1 : ∀ w ∈ ball (0 : Half3) (2 * r),
      ‖fc.tensor w - ContinuousLinearMap.id ℝ Half3‖ ≤ δ₁ := fun w hw ↦
    ((hr₁_sub (Metric.ball_subset_ball h2r_le_r₁ hw)).le).trans (min_le_left _ _)
  have hA_close2 : ∀ w ∈ ball (0 : Half3) (2 * (r / 2)),
      ‖fc.tensor w - ContinuousLinearMap.id ℝ Half3‖ ≤ δ₂ := fun w hw ↦ by
    have hw' : w ∈ ball (0 : Half3) (2 * r) := Metric.ball_subset_ball (by linarith) hw
    exact ((hr₁_sub (Metric.ball_subset_ball h2r_le_r₁ hw')).le).trans (min_le_right _ _)
  -- Pull back `(u₁, g)` onto `ball 0 fc.radius ∩ H₊`.
  obtain ⟨hwfd_fc, hgFlat_fc, hneum_fc⟩ :=
    pullback_neumann_on_halfBall hΩ.isOpen fc hu₁_wfd hg hneum
  let uFlat : Half3 → ℝ := u₁ ∘ fc.map
  let gFlat : Half3 → Half3 := fun w ↦ (fc.deriv w : Half3 →L[ℝ] Euclid3).adjoint (g (fc.map w))
  let H : Opens Half3 := normalHalfSpace (E := Euclid2) 0
  let B2r : Opens Half3 := ⟨ball (0 : Half3) (2 * r) ∩ (H : Set Half3), isOpen_ball.inter H.isOpen⟩
  let Br : Opens Half3 := ⟨ball (0 : Half3) r ∩ (H : Set Half3), isOpen_ball.inter H.isOpen⟩
  have hB2r_sub_fc : (B2r : Set Half3) ⊆ ball (0 : Half3) fc.radius ∩ (H : Set Half3) :=
    inter_subset_inter_left _ (Metric.ball_subset_ball h2r_le_rad)
  have hBr_sub_B2r : (Br : Set Half3) ⊆ (B2r : Set Half3) :=
    inter_subset_inter_left _ (Metric.ball_subset_ball (by linarith))
  have hB2r_pre : (B2r : Set Half3) ⊆ fc.map ⁻¹' Ω := fun w ⟨hwB, hwH⟩ ↦
    (fc.mem_iff w (Metric.ball_subset_ball h2r_le_rad hwB)).2
      ((mem_normalHalfSpace (E := Euclid2) 0 w).1 hwH)
  have hB2r_fin : IsFiniteMeasure (volume.restrict (B2r : Set Half3)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩
  have hBr_fin : IsFiniteMeasure (volume.restrict (Br : Set Half3)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩
  have huFlat_qstar : MemLp uFlat (ENNReal.ofReal qstar) (volume.restrict (B2r : Set Half3)) := by
    have hmp_sub := fc.mp.restrict_preimage hΩ.isOpen.measurableSet
    exact (hu₁_mem.comp_measurePreserving hmp_sub).mono_measure
      (Measure.restrict_mono hB2r_pre le_rfl)
  have huFlat_t₁ : MemLp uFlat (ENNReal.ofReal t₁) (volume.restrict (B2r : Set Half3)) :=
    huFlat_qstar.mono_exponent (ENNReal.ofReal_le_ofReal ht₁_le_qstar)
  have huFlat_q : MemLp uFlat (ENNReal.ofReal q) (volume.restrict (B2r : Set Half3)) :=
    huFlat_t₁.mono_exponent (ENNReal.ofReal_le_ofReal hq_le_t₁)
  have hgFlat_q : MemLp gFlat (ENNReal.ofReal q) (volume.restrict (B2r : Set Half3)) :=
    hgFlat_fc.mono_measure (Measure.restrict_mono hB2r_sub_fc le_rfl)
  -- Step 1: bootstrap `(q → t₁)` from `ball 0 (2r)` to `ball 0 r`.
  obtain ⟨vBar₁, GBar₁, hvBar₁_wfd, hvBar₁_t₁, hGBar₁_t₁, hagree₁⟩ :=
    hstep1 hr_pos fc.continuous_tensor hA_close1 (hwfd_fc.mono hB2r_sub_fc) huFlat_q huFlat_t₁
      hgFlat_q (fun φ hφ hφc hφs ↦
        hneum_fc φ hφ hφc (hφs.trans (Metric.ball_subset_ball h2r_le_rad)))
  -- Use whole-space Sobolev on `vBar₁ ∘ splitEquiv.symm` to lift `uFlat` to `L²(Br)`.
  obtain ⟨_, _, hsob_top⟩ := exists_const_memLp_sobolev_top ht₁_gt1 ht₁_lt3
  have hv1E_wfd : HasWeakFDerivOn volume (⊤ : Opens Euclid3) (vBar₁ ∘ splitEquiv.symm)
      (fun x ↦ innerSL ℝ (splitEquiv (GBar₁ (splitEquiv.symm x)))) := by
    have hraw := hvBar₁_wfd.comp_measurePreserving (U := (⊤ : Opens Euclid3))
      splitEquiv.symm.measurePreserving
      ((splitEquiv.symm.toContinuousLinearEquiv.contDiff
        (n := 1)).locallyLipschitz.locallyLipschitzOn (s := Set.univ))
      (mapsTo_univ _ _)
    refine hraw.congr_ae_deriv (ae_of_all _ fun x ↦ ContinuousLinearMap.ext fun h ↦ ?_)
    have hfd : fderiv ℝ (splitEquiv.symm : Euclid3 → Half3) x =
        splitEquiv.symm.toContinuousLinearMap :=
      (splitEquiv.symm.toContinuousLinearMap.hasFDerivAt (x := x)).fderiv
    rw [ContinuousLinearMap.comp_apply, hfd, innerSL_apply_apply, innerSL_apply_apply]
    exact (splitEquiv.inner_map_eq_flip (GBar₁ (splitEquiv.symm x)) h).symm
  have hG1E_t₁ :
      MemLp (fun x ↦ splitEquiv (GBar₁ (splitEquiv.symm x))) (ENNReal.ofReal t₁) volume :=
    splitEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hGBar₁_t₁.comp_measurePreserving splitEquiv.symm.measurePreserving)
  obtain ⟨c₀, hv1_shift_mem, _⟩ := hsob_top _ _ hv1E_wfd hG1E_t₁
  have hvBar₁_shift_t₁star : MemLp (fun w ↦ vBar₁ w - c₀)
      (ENNReal.ofReal (3 * t₁ / (3 - t₁))) volume := by
    have hEq : (fun w ↦ vBar₁ w - c₀) =
        (fun x ↦ (vBar₁ ∘ splitEquiv.symm) x - c₀) ∘ splitEquiv := by
      funext w
      exact congrArg (fun z ↦ vBar₁ z - c₀) (splitEquiv.symm_apply_apply w).symm
    rw [hEq]
    exact hv1_shift_mem.comp_measurePreserving splitEquiv.measurePreserving
  have huFlat_2_Br : MemLp uFlat (ENNReal.ofReal 2) (volume.restrict (Br : Set Half3)) := by
    have hshift_2 : MemLp (fun w ↦ vBar₁ w - c₀) (ENNReal.ofReal 2)
        (volume.restrict (Br : Set Half3)) :=
      (hvBar₁_shift_t₁star.restrict (Br : Set Half3)).mono_exponent
        (ENNReal.ofReal_le_ofReal h2_le_t₁star)
    have hvBar₁_2 : MemLp vBar₁ (ENNReal.ofReal 2) (volume.restrict (Br : Set Half3)) := by
      have hEq : vBar₁ = fun w ↦ (vBar₁ w - c₀) + c₀ := by funext w; ring
      rw [hEq]
      exact hshift_2.add (memLp_const c₀)
    refine hvBar₁_2.ae_eq ?_
    filter_upwards [ae_restrict_mem Br.isOpen.measurableSet] with w hw
    exact (hagree₁ w hw).1
  have huFlat_t₁_Br : MemLp uFlat (ENNReal.ofReal t₁) (volume.restrict (Br : Set Half3)) :=
    huFlat_t₁.mono_measure (Measure.restrict_mono hBr_sub_B2r le_rfl)
  have hgFlat_t₁_Br : MemLp gFlat (ENNReal.ofReal t₁) (volume.restrict (Br : Set Half3)) := by
    refine (hGBar₁_t₁.restrict (Br : Set Half3)).ae_eq ?_
    filter_upwards [ae_restrict_mem Br.isOpen.measurableSet] with w hw
    exact (hagree₁ w hw).2
  -- Step 2: bootstrap `(t₁ → 2)` from `ball 0 r` (`= ball 0 (2 * (r / 2))`) to `ball 0 (r / 2)`.
  have h2r2 : 2 * (r / 2) = r := by ring
  let B_r2 : Opens Half3 :=
    ⟨ball (0 : Half3) (2 * (r / 2)) ∩ (H : Set Half3), isOpen_ball.inter H.isOpen⟩
  have hB_r2_eq : (B_r2 : Set Half3) = (Br : Set Half3) := by simp [B_r2, Br, h2r2]
  have hwfd_r2 : HasWeakFDerivOn volume B_r2 uFlat (fun w ↦ innerSL ℝ (gFlat w)) := by
    refine hwfd_fc.mono ?_
    change (B_r2 : Set Half3) ⊆ ball (0 : Half3) fc.radius ∩ (H : Set Half3)
    rw [hB_r2_eq]
    exact hBr_sub_B2r.trans hB2r_sub_fc
  obtain ⟨_, GBar₂, _, _, hGBar₂_2, hagree₂⟩ :=
    hstep2 (half_pos hr_pos) fc.continuous_tensor hA_close2 hwfd_r2
      (by rwa [hB_r2_eq]) (by rwa [hB_r2_eq]) (by rwa [hB_r2_eq])
      (fun φ hφ hφc hφs ↦ hneum_fc φ hφ hφc
        (hφs.trans (Metric.ball_subset_ball (by linarith))))
  -- Push back `GBar₂ ∈ L²` from `ball 0 (r/2) ∩ H₊` to `Ω ∩ fc.map '' ball 0 (r/2)`.
  let U : Set Euclid3 := fc.map '' ball (0 : Half3) (r / 2)
  have hU_open : IsOpen U := fc.map.isOpenMap _ isOpen_ball
  have hz₀_U : z₀ ∈ U := ⟨0, mem_ball_self (half_pos hr_pos), fc.map_zero⟩
  have hpre_eq : fc.map ⁻¹' (Ω ∩ U) = ball (0 : Half3) (r / 2) ∩ (H : Set Half3) := by
    ext w
    simp only [mem_preimage, mem_inter_iff, U, fc.map.injective.mem_set_image]
    constructor
    · rintro ⟨hwΩ, hwB⟩
      have hwrad : w ∈ ball (0 : Half3) fc.radius :=
        Metric.ball_subset_ball (by linarith) hwB
      exact ⟨hwB, (mem_normalHalfSpace (E := Euclid2) 0 w).2 ((fc.mem_iff w hwrad).1 hwΩ)⟩
    · rintro ⟨hwB, hwH⟩
      have hwrad : w ∈ ball (0 : Half3) fc.radius :=
        Metric.ball_subset_ball (by linarith) hwB
      exact ⟨(fc.mem_iff w hwrad).2 ((mem_normalHalfSpace (E := Euclid2) 0 w).1 hwH), hwB⟩
  have hgFlat_2_small : MemLp gFlat 2
      (volume.restrict (ball (0 : Half3) (r / 2) ∩ (H : Set Half3))) := by
    have h2eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [h2eq] at hGBar₂_2
    refine (hGBar₂_2.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.inter H.isOpen.measurableSet)]
      with w hw
    exact (hagree₂ w hw).2
  have hg_U_2 : MemLp g 2 (volume.restrict (Ω ∩ U)) := by
    have hmp_symm : MeasurePreserving fc.map.symm (volume.restrict (Ω ∩ U))
        (volume.restrict (ball (0 : Half3) (r / 2) ∩ (H : Set Half3))) := by
      have hsymm_mp : MeasurePreserving fc.map.symm volume volume :=
        fc.mp.symm fc.map.toMeasurableEquiv
      have hpre' : fc.map.symm ⁻¹' (ball (0 : Half3) (r / 2) ∩ (H : Set Half3)) = Ω ∩ U := by
        rw [← hpre_eq]; ext x; simp
      have h1 := hsymm_mp.restrict_preimage
        (s := ball (0 : Half3) (r / 2) ∩ (H : Set Half3))
        (isOpen_ball.measurableSet.inter H.isOpen.measurableSet)
      rwa [hpre'] at h1
    have hcomp_2 : MemLp (gFlat ∘ fc.map.symm) 2 (volume.restrict (Ω ∩ U)) :=
      hgFlat_2_small.comp_measurePreserving hmp_symm
    have hinv_cont : Continuous fun x : Euclid3 ↦
        ((fc.deriv (fc.map.symm x)).symm : Euclid3 →L[ℝ] Half3).adjoint := by
      have hfd_symm_cont : Continuous fun x : Euclid3 ↦
          ((fc.deriv (fc.map.symm x)).symm : Euclid3 →L[ℝ] Half3) := by
        have hEq : (fun x ↦ ((fc.deriv (fc.map.symm x)).symm : Euclid3 →L[ℝ] Half3)) =
            fderiv ℝ fc.map.symm := by
          funext x
          have h1 := ((fc.contDiff_symm.differentiable one_ne_zero) x).hasFDerivAt
          have h2 := (fc.hasFDerivAt_map (fc.map.symm x)).comp x h1
          have hid : (fc.map ∘ fc.map.symm : Euclid3 → Euclid3) = id := by
            funext y; simp
          rw [hid] at h2
          have hcomp_id : (fc.deriv (fc.map.symm x) : Half3 →L[ℝ] Euclid3).comp
              (fderiv ℝ fc.map.symm x) = ContinuousLinearMap.id ℝ Euclid3 := by
            rw [← h2.fderiv, fderiv_id]
          refine ContinuousLinearMap.ext fun v ↦ ?_
          apply (fc.deriv (fc.map.symm x)).injective
          have hv := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T v) hcomp_id
          simpa using hv.symm
        rw [hEq]
        exact fc.contDiff_symm.continuous_fderiv one_ne_zero
      exact ContinuousLinearMap.adjoint.continuous.comp hfd_symm_cont
    have hg_eq : g = fun x ↦ ((fc.deriv (fc.map.symm x)).symm : Euclid3 →L[ℝ] Half3).adjoint
        (gFlat (fc.map.symm x)) := by
      funext x
      apply ext_inner_right ℝ; intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      dsimp only [gFlat]
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp
    rw [hg_eq]
    refine (hcomp_2.norm.const_mul fc.derivBound).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hinv_cont.aestronglyMeasurable.prodMk hcomp_2.aestronglyMeasurable)
    · calc ‖((fc.deriv (fc.map.symm x)).symm : Euclid3 →L[ℝ] Half3).adjoint (gFlat (fc.map.symm x))‖
          ≤ ‖((fc.deriv (fc.map.symm x)).symm : Euclid3 →L[ℝ] Half3).adjoint‖ *
              ‖gFlat (fc.map.symm x)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖((fc.deriv (fc.map.symm x)).symm : Euclid3 →L[ℝ] Half3)‖ *
              ‖gFlat (fc.map.symm x)‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ fc.derivBound * ‖gFlat (fc.map.symm x)‖ :=
            mul_le_mul_of_nonneg_right (fc.norm_deriv_symm_le (fc.map.symm x)) (norm_nonneg _)
  exact ⟨U, hU_open, hz₀_U, hg_U_2⟩

end

end TauCeti.PDE
