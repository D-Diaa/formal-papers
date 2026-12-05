module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.CurveChainCollar
public import PaperLib.Topology.SurfaceMappingClass.CrossCoords

import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic

/-!
# Crossing-Box Coordinates and Collar Gluing for Curve-Chain Surgery

Auxiliary geometric infrastructure for `CurveChainSurgery.lean`:

1. `TopologicalSpace.glueCollarOfArcs`: glues two continuous families of arcs agreeing at `0` and
   `1` into a continuous map `Circle × Y → X` via `Real.arccos (θ : ℂ).re / Real.pi`.
2. `TopologicalSpace.CrossingBoxes` and `TopologicalSpace.exists_crossingBoxes`: constructs
   embedded collars and pairwise-disjoint crossing boxes around all `k ≥ 2` intersections of two
   distinct canonical closed geodesics avoiding a finite curve system `F`, together with coordinate
   identities, window localization, crossing-count bounds, and sign-adjusted monotonicity lemmas.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 2: Gluing Two Continuous Families of Arcs into a Circle Collar -/

section GlueCollar

/-- Half-circle parameter `θ ↦ arccos (θ.re) / π ∈ [0, 1]`, mapping `1 ↦ 0` and `-1 ↦ 1`. -/
def circleHalfParam (θ : Circle) : ℝ :=
  Real.arccos (θ : ℂ).re / Real.pi

/-- Continuity of `circleHalfParam`. -/
lemma continuous_circleHalfParam : Continuous circleHalfParam :=
  (Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val)).div_const _

/-- `circleHalfParam θ` always lies in `[0, 1]`. -/
lemma circleHalfParam_mem_Icc (θ : Circle) :
    circleHalfParam θ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le, ?_⟩
  rw [circleHalfParam, div_le_one Real.pi_pos]
  exact Real.arccos_le_pi _

/-- Characterization of `circleHalfParam θ = 0`. -/
lemma circleHalfParam_eq_zero_iff (θ : Circle) :
    circleHalfParam θ = 0 ↔ θ = 1 := by
  have hre_le : (θ : ℂ).re ≤ 1 := by
    have hnorm : ‖(θ : ℂ)‖ = 1 := by simp
    exact (Complex.re_le_norm (θ : ℂ)).trans_eq hnorm
  have hre_ge : -1 ≤ (θ : ℂ).re := by
    have hnorm : ‖(θ : ℂ)‖ = 1 := by simp
    have h1 := Complex.abs_re_le_norm (θ : ℂ)
    rw [hnorm] at h1
    linarith [(abs_le.mp h1).1]
  constructor
  · intro h
    have hac : Real.arccos (θ : ℂ).re = 0 := by
      rwa [circleHalfParam, div_eq_zero_iff, or_iff_left Real.pi_ne_zero] at h
    have hre : (θ : ℂ).re = 1 := by
      have := congrArg Real.cos hac
      rwa [Real.cos_arccos hre_ge hre_le, Real.cos_zero] at this
    have him : (θ : ℂ).im = 0 := by
      have hsq : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
        have h1 : Complex.normSq (θ : ℂ) = 1 := by simp [Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_apply] at h1
        nlinarith
      nlinarith
    apply Subtype.ext; apply Complex.ext <;> simp [hre, him]
  · rintro rfl
    simp [circleHalfParam]

@[simp] lemma circleHalfParam_one : circleHalfParam (1 : Circle) = 0 :=
  (circleHalfParam_eq_zero_iff 1).mpr rfl

/-- Characterization of `circleHalfParam θ = 1`. -/
lemma circleHalfParam_eq_one_iff (θ : Circle) :
    circleHalfParam θ = 1 ↔ θ = -1 := by
  have hre_le : (θ : ℂ).re ≤ 1 := by
    have hnorm : ‖(θ : ℂ)‖ = 1 := by simp
    exact (Complex.re_le_norm (θ : ℂ)).trans_eq hnorm
  have hre_ge : -1 ≤ (θ : ℂ).re := by
    have hnorm : ‖(θ : ℂ)‖ = 1 := by simp
    have h1 := Complex.abs_re_le_norm (θ : ℂ)
    rw [hnorm] at h1
    linarith [(abs_le.mp h1).1]
  constructor
  · intro h
    have hac : Real.arccos (θ : ℂ).re = Real.pi := by
      rwa [circleHalfParam, div_eq_one_iff_eq Real.pi_ne_zero] at h
    have hre : (θ : ℂ).re = -1 := by
      have := congrArg Real.cos hac
      rwa [Real.cos_arccos hre_ge hre_le, Real.cos_pi] at this
    have him : (θ : ℂ).im = 0 := by
      have hsq : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
        have h1 : Complex.normSq (θ : ℂ) = 1 := by simp [Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_apply] at h1
        nlinarith
      nlinarith
    apply Subtype.ext; apply Complex.ext <;> simp [hre, him]
  · rintro rfl
    simp [circleHalfParam, Real.pi_ne_zero]

@[simp] lemma circleHalfParam_neg_one : circleHalfParam (-1 : Circle) = 1 :=
  (circleHalfParam_eq_one_iff (-1)).mpr rfl

lemma circle_eq_of_circleHalfParam_eq {θ₁ θ₂ : Circle}
    (h : circleHalfParam θ₁ = circleHalfParam θ₂)
    (hsign : (0 ≤ (θ₁ : ℂ).im ∧ 0 ≤ (θ₂ : ℂ).im) ∨ ((θ₁ : ℂ).im ≤ 0 ∧ (θ₂ : ℂ).im ≤ 0)) :
    θ₁ = θ₂ := by
  have hac : Real.arccos (θ₁ : ℂ).re = Real.arccos (θ₂ : ℂ).re := by
    have := congrArg (· * Real.pi) h
    simpa [circleHalfParam, div_mul_cancel₀ _ Real.pi_ne_zero] using this
  have hre_bd : ∀ θ : Circle, -1 ≤ (θ : ℂ).re ∧ (θ : ℂ).re ≤ 1 := fun θ ↦ by
    have h1 := Complex.abs_re_le_norm (θ : ℂ)
    simp only [Circle.norm_coe] at h1
    exact abs_le.mp h1
  have hre : (θ₁ : ℂ).re = (θ₂ : ℂ).re := by
    have := congrArg Real.cos hac
    rwa [Real.cos_arccos (hre_bd θ₁).1 (hre_bd θ₁).2,
      Real.cos_arccos (hre_bd θ₂).1 (hre_bd θ₂).2] at this
  have hsq : ∀ θ : Circle, (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := fun θ ↦ by
    have h1 : Complex.normSq (θ : ℂ) = 1 := by simp [Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_apply] at h1
    nlinarith
  have him_sq : (θ₁ : ℂ).im ^ 2 = (θ₂ : ℂ).im ^ 2 := by
    linarith [hsq θ₁, hsq θ₂, congrArg (· ^ 2) hre]
  have him : (θ₁ : ℂ).im = (θ₂ : ℂ).im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with heq | hneg
    · exact heq
    · rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  exact Subtype.ext (Complex.ext hre him)

lemma circleHalfParam_surj_upper {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ θ : Circle, 0 ≤ (θ : ℂ).im ∧ circleHalfParam θ = t := by
  refine ⟨Circle.exp (Real.pi * t), ?_, ?_⟩
  · change 0 ≤ (Complex.exp (↑(Real.pi * t) * Complex.I)).im
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (mul_le_of_le_one_right Real.pi_pos.le ht.2)
  · dsimp only [circleHalfParam]
    change Real.arccos (Complex.exp (↑(Real.pi * t) * Complex.I)).re / Real.pi = t
    rw [Complex.exp_ofReal_mul_I_re,
      Real.arccos_cos (mul_nonneg Real.pi_pos.le ht.1)
        (mul_le_of_le_one_right Real.pi_pos.le ht.2),
      mul_div_cancel_left₀ t Real.pi_ne_zero]

lemma circleHalfParam_surj_lower {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ θ : Circle, (θ : ℂ).im ≤ 0 ∧ circleHalfParam θ = t := by
  refine ⟨Circle.exp (-(Real.pi * t)), ?_, ?_⟩
  · change (Complex.exp (↑(-(Real.pi * t)) * Complex.I)).im ≤ 0
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (mul_le_of_le_one_right Real.pi_pos.le ht.2))
  · dsimp only [circleHalfParam]
    change Real.arccos (Complex.exp (↑(-(Real.pi * t)) * Complex.I)).re / Real.pi = t
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Real.arccos_cos (mul_nonneg Real.pi_pos.le ht.1)
        (mul_le_of_le_one_right Real.pi_pos.le ht.2),
      mul_div_cancel_left₀ t Real.pi_ne_zero]

/-- Glues two families of arcs `P₁, P₂ : ℝ × Y → X` along `0` and `1` into `Circle × Y → X`. -/
def glueCollarOfArcs {X Y : Type*} (P₁ P₂ : ℝ × Y → X) : Circle × Y → X :=
  fun q ↦ if 0 ≤ (q.1 : ℂ).im then P₁ (circleHalfParam q.1, q.2)
    else P₂ (circleHalfParam q.1, q.2)

@[simp] lemma glueCollarOfArcs_of_im_nonneg {X Y : Type*} (P₁ P₂ : ℝ × Y → X)
    {q : Circle × Y} (hq : 0 ≤ (q.1 : ℂ).im) :
    glueCollarOfArcs P₁ P₂ q = P₁ (circleHalfParam q.1, q.2) := by
  simp [glueCollarOfArcs, hq]

@[simp] lemma glueCollarOfArcs_of_im_neg {X Y : Type*} (P₁ P₂ : ℝ × Y → X)
    {q : Circle × Y} (hq : (q.1 : ℂ).im < 0) :
    glueCollarOfArcs P₁ P₂ q = P₂ (circleHalfParam q.1, q.2) := by
  simp [glueCollarOfArcs, not_le.mpr hq]

lemma continuous_glueCollarOfArcs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P₁ P₂ : ℝ × Y → X} (hP₁ : Continuous P₁) (hP₂ : Continuous P₂)
    (h0 : ∀ y, P₁ (0, y) = P₂ (0, y)) (h1 : ∀ y, P₁ (1, y) = P₂ (1, y)) :
    Continuous (glueCollarOfArcs P₁ P₂) := by
  let S₁ : Set (Circle × Y) := {q | 0 ≤ (q.1 : ℂ).im}
  let S₂ : Set (Circle × Y) := {q | (q.1 : ℂ).im ≤ 0}
  have him_cont : Continuous (fun q : Circle × Y ↦ (q.1 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  have hS₁_closed : IsClosed S₁ := isClosed_le continuous_const him_cont
  have hS₂_closed : IsClosed S₂ := isClosed_le him_cont continuous_const
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext q; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂]
    exact le_total 0 (q.1 : ℂ).im
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁_closed hS₂_closed
  · refine (hP₁.comp ((continuous_circleHalfParam.comp continuous_fst).prodMk
      continuous_snd)).continuousOn.congr fun q hq ↦ ?_
    simp [glueCollarOfArcs, show 0 ≤ (q.1 : ℂ).im from hq]
  · refine (hP₂.comp ((continuous_circleHalfParam.comp continuous_fst).prodMk
      continuous_snd)).continuousOn.congr fun q hq ↦ ?_
    by_cases hpos : 0 ≤ (q.1 : ℂ).im
    · have him0 : (q.1 : ℂ).im = 0 := le_antisymm hq hpos
      have hre2 : (q.1 : ℂ).re ^ 2 = 1 := by
        have hsq : Complex.normSq (q.1 : ℂ) = 1 := by simp [Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_apply, him0] at hsq; nlinarith
      simp only [glueCollarOfArcs, hpos, ↓reduceIte, Function.comp_apply]
      rcases sq_eq_one_iff.mp hre2 with hre1 | hren1
      · have hq1 : q.1 = 1 := Subtype.ext (Complex.ext hre1 him0)
        rw [hq1, (circleHalfParam_eq_zero_iff 1).mpr rfl]; exact h0 q.2
      · have hqn1 : q.1 = -1 :=
          Subtype.ext (Complex.ext (by simpa using hren1) (by simpa using him0))
        rw [hqn1, (circleHalfParam_eq_one_iff (-1)).mpr rfl]; exact h1 q.2
    · simp [glueCollarOfArcs, hpos]

lemma image_glueCollarOfArcs_slice {X Y : Type*} {P₁ P₂ : ℝ × Y → X}
    (h0 : ∀ y, P₁ (0, y) = P₂ (0, y)) (h1 : ∀ y, P₁ (1, y) = P₂ (1, y)) (y : Y) :
    (fun θ : Circle ↦ glueCollarOfArcs P₁ P₂ (θ, y)) '' Set.univ =
      (fun t : ℝ ↦ P₁ (t, y)) '' Set.Icc 0 1 ∪ (fun t : ℝ ↦ P₂ (t, y)) '' Set.Icc 0 1 := by
  ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_union]
  constructor
  · rintro ⟨θ, rfl⟩
    by_cases hpos : 0 ≤ (θ : ℂ).im
    · left; exact ⟨circleHalfParam θ, circleHalfParam_mem_Icc θ, by simp [glueCollarOfArcs, hpos]⟩
    · right; exact ⟨circleHalfParam θ, circleHalfParam_mem_Icc θ, by simp [glueCollarOfArcs, hpos]⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · obtain ⟨θ, hθ_im, hθ_p⟩ := circleHalfParam_surj_upper ht
      exact ⟨θ, by simp [glueCollarOfArcs, hθ_im, hθ_p]⟩
    · obtain ⟨θ, hθ_im, hθ_p⟩ := circleHalfParam_surj_lower ht
      refine ⟨θ, ?_⟩
      by_cases hpos : 0 ≤ (θ : ℂ).im
      · have him0 : (θ : ℂ).im = 0 := le_antisymm hθ_im hpos
        have hre2 : (θ : ℂ).re ^ 2 = 1 := by
          have hsq : Complex.normSq (θ : ℂ) = 1 := by simp [Complex.normSq_eq_norm_sq]
          rw [Complex.normSq_apply, him0] at hsq; nlinarith
        simp only [glueCollarOfArcs, hpos, ↓reduceIte, hθ_p]
        rcases sq_eq_one_iff.mp hre2 with hre1 | hren1
        · have ht0 : t = 0 := hθ_p.symm.trans ((circleHalfParam_eq_zero_iff θ).mpr
            (Subtype.ext (Complex.ext hre1 him0)))
          rw [ht0]; exact h0 y
        · have ht1 : t = 1 := hθ_p.symm.trans ((circleHalfParam_eq_one_iff θ).mpr
            (Subtype.ext (Complex.ext (by simpa using hren1) (by simpa using him0))))
          rw [ht1]; exact h1 y
      · simp [glueCollarOfArcs, hpos, hθ_p]

end GlueCollar

/-! ### Section 3: Crossing-Box Coordinate Setup and Intersection-Number Reduction -/

section CrossingSurgery

/-- Local coordinate boxes around all intersection points of `geodesicSet hg α` and
`geodesicSet hg β`, disjoint from a background finite geodesic union `F`. -/
structure CrossingBoxes {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (α β : EssentialCurveClass (HyperbolicSurface g hg)) where
  /-- Number of transverse intersection points between `α` and `β`. -/
  k : ℕ
  hk_eq : k = (geodesicSet hg α ∩ geodesicSet hg β).ncard
  hk_ge : 2 ≤ k
  /-- Ordered intersection parameters along `geodesicSet hg β`. -/
  tB : Fin k ↪o ℝ
  htB_Ico : ∀ i, tB i ∈ Set.Ico 0
    (hyperbolicTranslationLength g hg (geodesicRep hg β).γ
      (geodesicRep hg β).mem (geodesicRep hg β).ne_one)
  htB_mem : ∀ i, hyperbolicSurfaceProj g hg
    (geodesicLine (hyperbolicAxisFrame g hg (geodesicRep hg β).γ
      (geodesicRep hg β).mem (geodesicRep hg β).ne_one) (tB i)) ∈ geodesicSet hg α
  htB_cover : ∀ t ∈ Set.Ico 0
    (hyperbolicTranslationLength g hg (geodesicRep hg β).γ
      (geodesicRep hg β).mem (geodesicRep hg β).ne_one),
    hyperbolicSurfaceProj g hg
      (geodesicLine (hyperbolicAxisFrame g hg (geodesicRep hg β).γ
        (geodesicRep hg β).mem (geodesicRep hg β).ne_one) t) ∈ geodesicSet hg α →
    ∃ i : Fin k, tB i = t
  /-- Corresponding intersection parameters along `geodesicSet hg α`. -/
  sA : Fin k → ℝ
  hsA_Ico : ∀ i, sA i ∈ Set.Ico 0
    (hyperbolicTranslationLength g hg (geodesicRep hg α).γ
      (geodesicRep hg α).mem (geodesicRep hg α).ne_one)
  hsA_inj : Function.Injective sA
  /-- Deck element translating `β`'s axis across `α`'s axis at the `i`-th intersection. -/
  δB : Fin k → PSL(2, ℝ)
  hδB_mem : ∀ i, δB i ∈ hyperbolicSurfaceGroup g hg
  hne_ax : ∀ i, Set.range (geodesicLine (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
      (geodesicRep hg α).mem (geodesicRep hg α).ne_one)) ≠
    Set.range (geodesicLine (δB i * hyperbolicAxisFrame g hg (geodesicRep hg β).γ
      (geodesicRep hg β).mem (geodesicRep hg β).ne_one))
  hint_ax : ∀ i, (Set.range (geodesicLine (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
      (geodesicRep hg α).mem (geodesicRep hg α).ne_one)) ∩
    Set.range (geodesicLine (δB i * hyperbolicAxisFrame g hg (geodesicRep hg β).γ
      (geodesicRep hg β).mem (geodesicRep hg β).ne_one))).Nonempty
  hPhi0_A : ∀ i, crossCoordsHomeo
      (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
        (geodesicRep hg α).mem (geodesicRep hg α).ne_one)
      (δB i * hyperbolicAxisFrame g hg (geodesicRep hg β).γ
        (geodesicRep hg β).mem (geodesicRep hg β).ne_one)
      (hne_ax i) (hint_ax i) (0, 0) =
    geodesicLine (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
      (geodesicRep hg α).mem (geodesicRep hg α).ne_one) (sA i)
  hPhi0_B : ∀ i, crossCoordsHomeo
      (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
        (geodesicRep hg α).mem (geodesicRep hg α).ne_one)
      (δB i * hyperbolicAxisFrame g hg (geodesicRep hg β).γ
        (geodesicRep hg β).mem (geodesicRep hg β).ne_one)
      (hne_ax i) (hint_ax i) (0, 0) =
    geodesicLine (δB i * hyperbolicAxisFrame g hg (geodesicRep hg β).γ
      (geodesicRep hg β).mem (geodesicRep hg β).ne_one) (tB i)
  /-- Longitudinal half-width of crossing boxes along `α`. -/
  dA : ℝ
  /-- Longitudinal half-width of crossing boxes along `β`. -/
  dB : ℝ
  hdA_pos : 0 < dA
  hdB_pos : 0 < dB
  hdA_len : 4 * dA < hyperbolicTranslationLength g hg (geodesicRep hg α).γ
      (geodesicRep hg α).mem (geodesicRep hg α).ne_one
  hdB_len : 4 * dB < hyperbolicTranslationLength g hg (geodesicRep hg β).γ
      (geodesicRep hg β).mem (geodesicRep hg β).ne_one
  hdA_gap : ∀ i j : Fin k, i ≠ j → ∀ m : ℤ,
    4 * dA < |sA i - sA j + (m : ℝ) * hyperbolicTranslationLength g hg (geodesicRep hg α).γ
      (geodesicRep hg α).mem (geodesicRep hg α).ne_one|
  hdB_gap : ∀ i j : Fin k, i ≠ j → ∀ m : ℤ,
    4 * dB < |tB i - tB j + (m : ℝ) * hyperbolicTranslationLength g hg (geodesicRep hg β).γ
      (geodesicRep hg β).mem (geodesicRep hg β).ne_one|
  /-- Normal collar half-width of `α`. -/
  ε : ℝ
  /-- Normal collar half-width of `β`. -/
  δ : ℝ
  hε_pos : 0 < ε
  hδ_pos : 0 < δ
  hembA : Topology.IsOpenEmbedding
    (((annularCoverHomeo hg (geodesicRep hg α).γ (geodesicRep hg α).mem
        (geodesicRep hg α).ne_one) ⁻¹'
      (Set.univ ×ˢ Set.Ioo (-(2 * ε)) (2 * ε))).domRestrict
      (annularCoverProj hg (geodesicRep hg α).γ (geodesicRep hg α).mem
        (geodesicRep hg α).ne_one))
  hembB : Topology.IsOpenEmbedding
    (((annularCoverHomeo hg (geodesicRep hg β).γ (geodesicRep hg β).mem
        (geodesicRep hg β).ne_one) ⁻¹'
      (Set.univ ×ˢ Set.Ioo (-(2 * δ)) (2 * δ))).domRestrict
      (annularCoverProj hg (geodesicRep hg β).γ (geodesicRep hg β).mem
        (geodesicRep hg β).ne_one))
  hUA_sub : geodesicCollarSet hg (geodesicRep hg α).mem (geodesicRep hg α).ne_one (2 * ε) ⊆
    (⋃ E ∈ F, geodesicSet hg E)ᶜ
  hUB_sub : geodesicCollarSet hg (geodesicRep hg β).mem (geodesicRep hg β).ne_one (2 * δ) ⊆
    (⋃ E ∈ F, geodesicSet hg E)ᶜ
  hosc : ∀ i (p : ℝ × ℝ), |p.1| ≤ 2 * ε → |p.2| ≤ 2 * δ →
    |geodesicCoordS (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
        (geodesicRep hg α).mem (geodesicRep hg α).ne_one)
      (crossCoordsHomeo (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
          (geodesicRep hg α).mem (geodesicRep hg α).ne_one)
        (δB i * hyperbolicAxisFrame g hg (geodesicRep hg β).γ
          (geodesicRep hg β).mem (geodesicRep hg β).ne_one)
        (hne_ax i) (hint_ax i) p) - sA i| < dA ∧
    |geodesicCoordS (δB i * hyperbolicAxisFrame g hg (geodesicRep hg β).γ
        (geodesicRep hg β).mem (geodesicRep hg β).ne_one)
      (crossCoordsHomeo (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
          (geodesicRep hg α).mem (geodesicRep hg α).ne_one)
        (δB i * hyperbolicAxisFrame g hg (geodesicRep hg β).γ
          (geodesicRep hg β).mem (geodesicRep hg β).ne_one)
        (hne_ax i) (hint_ax i) p) - tB i| < dB
  hinter_eq :
    geodesicCollarSet hg (geodesicRep hg α).mem (geodesicRep hg α).ne_one (2 * ε) ∩
      geodesicCollarSet hg (geodesicRep hg β).mem (geodesicRep hg β).ne_one (2 * δ) =
    ⋃ i : Fin k, hyperbolicSurfaceProj g hg ''
      (crossCoordsHomeo (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
          (geodesicRep hg α).mem (geodesicRep hg α).ne_one)
        (δB i * hyperbolicAxisFrame g hg (geodesicRep hg β).γ
          (geodesicRep hg β).mem (geodesicRep hg β).ne_one)
        (hne_ax i) (hint_ax i) ''
        (Set.Ioo (-(2 * ε)) (2 * ε) ×ˢ Set.Ioo (-(2 * δ)) (2 * δ)))

namespace CrossingBoxes

variable {g : ℕ} {hg : 2 ≤ g}
  {F : Finset (EssentialCurveClass (HyperbolicSurface g hg))}
  {α β : EssentialCurveClass (HyperbolicSurface g hg)}

/-- Hyperbolic axis frame for `α`. -/
abbrev hA (_cb : CrossingBoxes hg F α β) : PSL(2, ℝ) :=
  hyperbolicAxisFrame g hg (geodesicRep hg α).γ (geodesicRep hg α).mem (geodesicRep hg α).ne_one

/-- Hyperbolic axis frame for `β`. -/
abbrev hB (_cb : CrossingBoxes hg F α β) : PSL(2, ℝ) :=
  hyperbolicAxisFrame g hg (geodesicRep hg β).γ (geodesicRep hg β).mem (geodesicRep hg β).ne_one

/-- Hyperbolic translation length of `α`. -/
abbrev ℓA (_cb : CrossingBoxes hg F α β) : ℝ :=
  hyperbolicTranslationLength g hg (geodesicRep hg α).γ
    (geodesicRep hg α).mem (geodesicRep hg α).ne_one

/-- Hyperbolic translation length of `β`. -/
abbrev ℓB (_cb : CrossingBoxes hg F α β) : ℝ :=
  hyperbolicTranslationLength g hg (geodesicRep hg β).γ
    (geodesicRep hg β).mem (geodesicRep hg β).ne_one

lemma ℓA_pos (cb : CrossingBoxes hg F α β) : 0 < cb.ℓA :=
  hyperbolicTranslationLength_pos g hg (geodesicRep hg α).γ
    (geodesicRep hg α).mem (geodesicRep hg α).ne_one

lemma ℓB_pos (cb : CrossingBoxes hg F α β) : 0 < cb.ℓB :=
  hyperbolicTranslationLength_pos g hg (geodesicRep hg β).γ
    (geodesicRep hg β).mem (geodesicRep hg β).ne_one

/-- Crossing-box coordinate homeomorphism at the `i`-th intersection. -/
abbrev Φ (cb : CrossingBoxes hg F α β) (i : Fin cb.k) : ℝ × ℝ ≃ₜ ℍ :=
  crossCoordsHomeo cb.hA (cb.δB i * cb.hB) (cb.hne_ax i) (cb.hint_ax i)

/-- Longitudinal coordinate along `α` at `(r, ρ)` in the `i`-th crossing box. -/
def sABox (cb : CrossingBoxes hg F α β) (i : Fin cb.k) (r ρ : ℝ) : ℝ :=
  geodesicCoordS cb.hA (cb.Φ i (r, ρ))

/-- Longitudinal coordinate along `β` at `(r, ρ)` in the `i`-th crossing box. -/
def sBBox (cb : CrossingBoxes hg F α β) (i : Fin cb.k) (r ρ : ℝ) : ℝ :=
  geodesicCoordS (cb.δB i * cb.hB) (cb.Φ i (r, ρ))

/-- Projected Fermi coordinate map around `α`. -/
def cA (cb : CrossingBoxes hg F α β) (s r : ℝ) : HyperbolicSurface g hg :=
  hyperbolicSurfaceProj g hg (geodesicCoordInv cb.hA (s, r))

/-- Projected Fermi coordinate map around `β`. -/
def cB (cb : CrossingBoxes hg F α β) (s ρ : ℝ) : HyperbolicSurface g hg :=
  hyperbolicSurfaceProj g hg (geodesicCoordInv cb.hB (s, ρ))

lemma continuous_sABox (cb : CrossingBoxes hg F α β) (i : Fin cb.k) :
    Continuous (fun p : ℝ × ℝ ↦ cb.sABox i p.1 p.2) :=
  (continuous_fst.comp (geodesicCoordsHomeo cb.hA).continuous).comp (cb.Φ i).continuous

lemma continuous_sBBox (cb : CrossingBoxes hg F α β) (i : Fin cb.k) :
    Continuous (fun p : ℝ × ℝ ↦ cb.sBBox i p.1 p.2) :=
  (continuous_fst.comp (geodesicCoordsHomeo (cb.δB i * cb.hB)).continuous).comp (cb.Φ i).continuous

lemma continuous_cA (cb : CrossingBoxes hg F α β) :
    Continuous (fun p : ℝ × ℝ ↦ cb.cA p.1 p.2) :=
  (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp
    (geodesicCoordsHomeo cb.hA).symm.continuous

lemma continuous_cB (cb : CrossingBoxes hg F α β) :
    Continuous (fun p : ℝ × ℝ ↦ cb.cB p.1 p.2) :=
  (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp
    (geodesicCoordsHomeo cb.hB).symm.continuous

lemma cA_add_int (cb : CrossingBoxes hg F α β) (s r : ℝ) (m : ℤ) :
    cb.cA (s + (m : ℝ) * cb.ℓA) r = cb.cA s r := by
  set rA := geodesicRep hg α
  have hz : (rA.γ ^ m) • geodesicCoordInv cb.hA (s, r) =
      geodesicCoordInv cb.hA (s + (m : ℝ) * cb.ℓA, r) := by
    apply (geodesicCoordsHomeo cb.hA).injective
    apply Prod.ext
    · change geodesicCoordS cb.hA ((rA.γ ^ m) • geodesicCoordInv cb.hA (s, r)) =
        geodesicCoordS cb.hA (geodesicCoordInv cb.hA (s + (m : ℝ) * cb.ℓA, r))
      rw [geodesicCoordS_zpow_smul hg rA.mem rA.ne_one m, geodesicCoordS_geodesicCoordInv,
        geodesicCoordS_geodesicCoordInv]
    · change geodesicCoordR cb.hA ((rA.γ ^ m) • geodesicCoordInv cb.hA (s, r)) =
        geodesicCoordR cb.hA (geodesicCoordInv cb.hA (s + (m : ℝ) * cb.ℓA, r))
      rw [geodesicCoordR_zpow_smul hg rA.mem rA.ne_one m, geodesicCoordR_geodesicCoordInv,
        geodesicCoordR_geodesicCoordInv]
  dsimp only [cA]
  rw [← hz]
  let gm : hyperbolicSurfaceGroup g hg := ⟨rA.γ, rA.mem⟩ ^ m
  have hgm : (gm : PSL(2, ℝ)) = rA.γ ^ m := by simp [gm]
  rw [← hgm, ← Subgroup.smul_def, hyperbolicSurfaceProj_smul]

lemma cB_add_int (cb : CrossingBoxes hg F α β) (s ρ : ℝ) (m : ℤ) :
    cb.cB (s + (m : ℝ) * cb.ℓB) ρ = cb.cB s ρ := by
  set rB := geodesicRep hg β
  have hz : (rB.γ ^ m) • geodesicCoordInv cb.hB (s, ρ) =
      geodesicCoordInv cb.hB (s + (m : ℝ) * cb.ℓB, ρ) := by
    apply (geodesicCoordsHomeo cb.hB).injective
    apply Prod.ext
    · change geodesicCoordS cb.hB ((rB.γ ^ m) • geodesicCoordInv cb.hB (s, ρ)) =
        geodesicCoordS cb.hB (geodesicCoordInv cb.hB (s + (m : ℝ) * cb.ℓB, ρ))
      rw [geodesicCoordS_zpow_smul hg rB.mem rB.ne_one m, geodesicCoordS_geodesicCoordInv,
        geodesicCoordS_geodesicCoordInv]
    · change geodesicCoordR cb.hB ((rB.γ ^ m) • geodesicCoordInv cb.hB (s, ρ)) =
        geodesicCoordR cb.hB (geodesicCoordInv cb.hB (s + (m : ℝ) * cb.ℓB, ρ))
      rw [geodesicCoordR_zpow_smul hg rB.mem rB.ne_one m, geodesicCoordR_geodesicCoordInv,
        geodesicCoordR_geodesicCoordInv]
  dsimp only [cB]
  rw [← hz]
  let gm : hyperbolicSurfaceGroup g hg := ⟨rB.γ, rB.mem⟩ ^ m
  have hgm : (gm : PSL(2, ℝ)) = rB.γ ^ m := by simp [gm]
  rw [← hgm, ← Subgroup.smul_def, hyperbolicSurfaceProj_smul]

lemma cA_eq_iff (cb : CrossingBoxes hg F α β) {s₁ s₂ r₁ r₂ : ℝ}
    (hr₁ : |r₁| < 2 * cb.ε) (hr₂ : |r₂| < 2 * cb.ε) :
    cb.cA s₁ r₁ = cb.cA s₂ r₂ ↔ r₁ = r₂ ∧ ∃ m : ℤ, s₁ - s₂ = (m : ℝ) * cb.ℓA := by
  set rA := geodesicRep hg α
  constructor
  · intro h
    let q₁ := annularCoverQuot hg rA.γ rA.mem rA.ne_one (geodesicCoordInv cb.hA (s₁, r₁))
    let q₂ := annularCoverQuot hg rA.γ rA.mem rA.ne_one (geodesicCoordInv cb.hA (s₂, r₂))
    have hq₁_mem : q₁ ∈ (annularCoverHomeo hg rA.γ rA.mem rA.ne_one) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-(2 * cb.ε)) (2 * cb.ε)) := by
      rw [Set.mem_preimage, annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_geodesicCoordInv]
      exact ⟨trivial, abs_lt.mp hr₁⟩
    have hq₂_mem : q₂ ∈ (annularCoverHomeo hg rA.γ rA.mem rA.ne_one) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-(2 * cb.ε)) (2 * cb.ε)) := by
      rw [Set.mem_preimage, annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_geodesicCoordInv]
      exact ⟨trivial, abs_lt.mp hr₂⟩
    have hproj : annularCoverProj hg rA.γ rA.mem rA.ne_one q₁ =
        annularCoverProj hg rA.γ rA.mem rA.ne_one q₂ := h
    have hq_eq : q₁ = q₂ := congrArg Subtype.val
      (cb.hembA.injective (a₁ := ⟨q₁, hq₁_mem⟩) (a₂ := ⟨q₂, hq₂_mem⟩) hproj)
    have hhomeo := congrArg (annularCoverHomeo hg rA.γ rA.mem rA.ne_one) hq_eq
    rw [annularCoverHomeo_apply_geodesicCoord, annularCoverHomeo_apply_geodesicCoord,
      geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv,
      geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hhomeo
    have hfst := congrArg Prod.fst hhomeo
    have hsnd := congrArg Prod.snd hhomeo
    rw [circleExp2Pi_eq_iff] at hfst
    obtain ⟨m, hm⟩ := hfst
    refine ⟨hsnd, m, ?_⟩
    have hm' : s₁ / cb.ℓA = s₂ / cb.ℓA + (m : ℝ) := hm
    have hℓ_ne : cb.ℓA ≠ 0 := cb.ℓA_pos.ne'
    have := congrArg (· * cb.ℓA) hm'
    field_simp [hℓ_ne] at this
    linarith
  · rintro ⟨rfl, m, hm⟩
    have hs₁ : s₁ = s₂ + (m : ℝ) * cb.ℓA := by linarith
    rw [hs₁]; exact cb.cA_add_int s₂ r₁ m

lemma cB_eq_iff (cb : CrossingBoxes hg F α β) {s₁ s₂ ρ₁ ρ₂ : ℝ}
    (hρ₁ : |ρ₁| < 2 * cb.δ) (hρ₂ : |ρ₂| < 2 * cb.δ) :
    cb.cB s₁ ρ₁ = cb.cB s₂ ρ₂ ↔ ρ₁ = ρ₂ ∧ ∃ m : ℤ, s₁ - s₂ = (m : ℝ) * cb.ℓB := by
  set rB := geodesicRep hg β
  constructor
  · intro h
    let q₁ := annularCoverQuot hg rB.γ rB.mem rB.ne_one (geodesicCoordInv cb.hB (s₁, ρ₁))
    let q₂ := annularCoverQuot hg rB.γ rB.mem rB.ne_one (geodesicCoordInv cb.hB (s₂, ρ₂))
    have hq₁_mem : q₁ ∈ (annularCoverHomeo hg rB.γ rB.mem rB.ne_one) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-(2 * cb.δ)) (2 * cb.δ)) := by
      rw [Set.mem_preimage, annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_geodesicCoordInv]
      exact ⟨trivial, abs_lt.mp hρ₁⟩
    have hq₂_mem : q₂ ∈ (annularCoverHomeo hg rB.γ rB.mem rB.ne_one) ⁻¹'
        (Set.univ ×ˢ Set.Ioo (-(2 * cb.δ)) (2 * cb.δ)) := by
      rw [Set.mem_preimage, annularCoverHomeo_apply_geodesicCoord, geodesicCoordR_geodesicCoordInv]
      exact ⟨trivial, abs_lt.mp hρ₂⟩
    have hproj : annularCoverProj hg rB.γ rB.mem rB.ne_one q₁ =
        annularCoverProj hg rB.γ rB.mem rB.ne_one q₂ := h
    have hq_eq : q₁ = q₂ := congrArg Subtype.val
      (cb.hembB.injective (a₁ := ⟨q₁, hq₁_mem⟩) (a₂ := ⟨q₂, hq₂_mem⟩) hproj)
    have hhomeo := congrArg (annularCoverHomeo hg rB.γ rB.mem rB.ne_one) hq_eq
    rw [annularCoverHomeo_apply_geodesicCoord, annularCoverHomeo_apply_geodesicCoord,
      geodesicCoordS_geodesicCoordInv, geodesicCoordS_geodesicCoordInv,
      geodesicCoordR_geodesicCoordInv, geodesicCoordR_geodesicCoordInv] at hhomeo
    have hfst := congrArg Prod.fst hhomeo
    have hsnd := congrArg Prod.snd hhomeo
    rw [circleExp2Pi_eq_iff] at hfst
    obtain ⟨m, hm⟩ := hfst
    refine ⟨hsnd, m, ?_⟩
    have hm' : s₁ / cb.ℓB = s₂ / cb.ℓB + (m : ℝ) := hm
    have hℓ_ne : cb.ℓB ≠ 0 := cb.ℓB_pos.ne'
    have := congrArg (· * cb.ℓB) hm'
    field_simp [hℓ_ne] at this
    linarith
  · rintro ⟨rfl, m, hm⟩
    have hs₁ : s₁ = s₂ + (m : ℝ) * cb.ℓB := by linarith
    rw [hs₁]; exact cb.cB_add_int s₂ ρ₁ m

lemma cA_mem_collarA (cb : CrossingBoxes hg F α β) (s : ℝ) {r : ℝ} (hr : |r| < 2 * cb.ε) :
    cb.cA s r ∈ geodesicCollarSet hg (geodesicRep hg α).mem (geodesicRep hg α).ne_one (2 * cb.ε) :=
  ⟨geodesicCoordInv cb.hA (s, r), by
    rw [Set.mem_ofPred_eq, geodesicCoordR_geodesicCoordInv]; exact hr, rfl⟩

lemma cB_mem_collarB (cb : CrossingBoxes hg F α β) (s : ℝ) {ρ : ℝ} (hρ : |ρ| < 2 * cb.δ) :
    cb.cB s ρ ∈ geodesicCollarSet hg (geodesicRep hg β).mem (geodesicRep hg β).ne_one (2 * cb.δ) :=
  ⟨geodesicCoordInv cb.hB (s, ρ), by
    rw [Set.mem_ofPred_eq, geodesicCoordR_geodesicCoordInv]; exact hρ, rfl⟩

lemma cA_zero_mem (cb : CrossingBoxes hg F α β) (s : ℝ) :
    cb.cA s 0 ∈ geodesicSet hg α := by
  rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def]
  exact ⟨geodesicLine cb.hA s, ⟨s, rfl⟩, by simp [cA, geodesicCoordInv_zero]⟩

lemma cB_zero_mem (cb : CrossingBoxes hg F α β) (s : ℝ) :
    cb.cB s 0 ∈ geodesicSet hg β := by
  rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def]
  exact ⟨geodesicLine cb.hB s, ⟨s, rfl⟩, by simp [cB, geodesicCoordInv_zero]⟩

lemma cA_mem_A_iff (cb : CrossingBoxes hg F α β) (s : ℝ) {r : ℝ} (hr : |r| < 2 * cb.ε) :
    cb.cA s r ∈ geodesicSet hg α ↔ r = 0 := by
  constructor
  · intro hx
    rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hx
    obtain ⟨_, ⟨s₀, rfl⟩, hs₀⟩ := hx
    have h0 : cb.cA s₀ 0 = cb.cA s r := by simpa [cA, geodesicCoordInv_zero] using hs₀
    exact ((cb.cA_eq_iff (by simp [cb.hε_pos]) hr).mp h0).1.symm
  · rintro rfl; exact cb.cA_zero_mem s

lemma cB_mem_B_iff (cb : CrossingBoxes hg F α β) (s : ℝ) {ρ : ℝ} (hρ : |ρ| < 2 * cb.δ) :
    cb.cB s ρ ∈ geodesicSet hg β ↔ ρ = 0 := by
  constructor
  · intro hx
    rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hx
    obtain ⟨_, ⟨s₀, rfl⟩, hs₀⟩ := hx
    have h0 : cb.cB s₀ 0 = cb.cB s ρ := by simpa [cB, geodesicCoordInv_zero] using hs₀
    exact ((cb.cB_eq_iff (by simp [cb.hδ_pos]) hρ).mp h0).1.symm
  · rintro rfl; exact cb.cB_zero_mem s

lemma proj_Phi_eq_cA (cb : CrossingBoxes hg F α β) (i : Fin cb.k) (r ρ : ℝ) :
    hyperbolicSurfaceProj g hg (cb.Φ i (r, ρ)) = cb.cA (cb.sABox i r ρ) r := by
  dsimp only [cA, sABox]
  congr 1
  have hr : geodesicCoordR cb.hA (cb.Φ i (r, ρ)) = r :=
    geodesicCoordR_crossCoordsHomeo_left (cb.hne_ax i) (cb.hint_ax i) (r, ρ)
  have h1 : geodesicCoordInv cb.hA (geodesicCoordS cb.hA (cb.Φ i (r, ρ)), r) =
      geodesicCoordInv cb.hA (geodesicCoordS cb.hA (cb.Φ i (r, ρ)),
        geodesicCoordR cb.hA (cb.Φ i (r, ρ))) := by
    rw [hr]
  exact (h1.trans (geodesicCoordInv_geodesicCoord cb.hA (cb.Φ i (r, ρ)))).symm

lemma proj_Phi_eq_cB (cb : CrossingBoxes hg F α β) (i : Fin cb.k) (r ρ : ℝ) :
    hyperbolicSurfaceProj g hg (cb.Φ i (r, ρ)) = cb.cB (cb.sBBox i r ρ) ρ := by
  dsimp only [cB, sBBox]
  have hρ : geodesicCoordR (cb.δB i * cb.hB) (cb.Φ i (r, ρ)) = ρ :=
    geodesicCoordR_crossCoordsHomeo_right (cb.hne_ax i) (cb.hint_ax i) (r, ρ)
  have h1 : cb.Φ i (r, ρ) =
      geodesicCoordInv (cb.δB i * cb.hB)
        (geodesicCoordS (cb.δB i * cb.hB) (cb.Φ i (r, ρ)), ρ) := by
    have h0 : geodesicCoordInv (cb.δB i * cb.hB)
        (geodesicCoordS (cb.δB i * cb.hB) (cb.Φ i (r, ρ)), ρ) =
        geodesicCoordInv (cb.δB i * cb.hB)
          (geodesicCoordS (cb.δB i * cb.hB) (cb.Φ i (r, ρ)),
            geodesicCoordR (cb.δB i * cb.hB) (cb.Φ i (r, ρ))) := by
      rw [hρ]
    exact (h0.trans (geodesicCoordInv_geodesicCoord (cb.δB i * cb.hB) (cb.Φ i (r, ρ)))).symm
  have h2 : geodesicCoordInv (cb.δB i * cb.hB)
      (geodesicCoordS (cb.δB i * cb.hB) (cb.Φ i (r, ρ)), ρ) =
      (⟨cb.δB i, cb.hδB_mem i⟩ : hyperbolicSurfaceGroup g hg) •
        geodesicCoordInv cb.hB (geodesicCoordS (cb.δB i * cb.hB) (cb.Φ i (r, ρ)), ρ) := by
    apply (geodesicCoordsHomeo (cb.δB i * cb.hB)).injective
    apply Prod.ext
    · change geodesicCoordS (cb.δB i * cb.hB) _ = geodesicCoordS (cb.δB i * cb.hB) _
      rw [Subgroup.smul_def, geodesicCoordS_geodesicCoordInv, geodesicCoordS_mul_smul,
        geodesicCoordS_geodesicCoordInv]
    · change geodesicCoordR (cb.δB i * cb.hB) _ = geodesicCoordR (cb.δB i * cb.hB) _
      rw [Subgroup.smul_def, geodesicCoordR_geodesicCoordInv, geodesicCoordR_mul_smul,
        geodesicCoordR_geodesicCoordInv]
  conv_lhs => rw [h1, h2, hyperbolicSurfaceProj_smul]

lemma cA_eq_cB_box (cb : CrossingBoxes hg F α β) {sA' r sB' ρ : ℝ}
    (hr : |r| < 2 * cb.ε) (hρ : |ρ| < 2 * cb.δ) (heq : cb.cA sA' r = cb.cB sB' ρ) :
    ∃ i : Fin cb.k,
      (∃ m : ℤ, sA' - cb.sABox i r ρ = (m : ℝ) * cb.ℓA) ∧
      (∃ n : ℤ, sB' - cb.sBBox i r ρ = (n : ℝ) * cb.ℓB) ∧
      cb.cA sA' r = hyperbolicSurfaceProj g hg (cb.Φ i (r, ρ)) := by
  have hmem : cb.cA sA' r ∈
      geodesicCollarSet hg (geodesicRep hg α).mem (geodesicRep hg α).ne_one (2 * cb.ε) ∩
      geodesicCollarSet hg (geodesicRep hg β).mem (geodesicRep hg β).ne_one (2 * cb.δ) :=
    ⟨cb.cA_mem_collarA sA' hr, heq ▸ cb.cB_mem_collarB sB' hρ⟩
  rw [cb.hinter_eq, Set.mem_iUnion] at hmem
  obtain ⟨i, _, ⟨⟨r', ρ'⟩, ⟨hr', hρ'⟩, rfl⟩, hpeq⟩ := hmem
  have hr'_abs : |r'| < 2 * cb.ε := abs_lt.mpr hr'
  have hρ'_abs : |ρ'| < 2 * cb.δ := abs_lt.mpr hρ'
  have hA1 : cb.cA sA' r = cb.cA (cb.sABox i r' ρ') r' :=
    hpeq.symm.trans (cb.proj_Phi_eq_cA i r' ρ')
  have hB1 : cb.cB sB' ρ = cb.cB (cb.sBBox i r' ρ') ρ' :=
    (heq.symm.trans hpeq.symm).trans (cb.proj_Phi_eq_cB i r' ρ')
  obtain ⟨rfl, m, hm⟩ := (cb.cA_eq_iff hr hr'_abs).mp hA1
  obtain ⟨rfl, n, hn⟩ := (cb.cB_eq_iff hρ hρ'_abs).mp hB1
  exact ⟨i, ⟨m, hm⟩, ⟨n, hn⟩, hpeq.symm⟩

/-- First ordered intersection index (`0 : Fin cb.k`). -/
abbrev j₀ (cb : CrossingBoxes hg F α β) : Fin cb.k := ⟨0, by have := cb.hk_ge; omega⟩

/-- Second ordered intersection index (`1 : Fin cb.k`). -/
abbrev j₁ (cb : CrossingBoxes hg F α β) : Fin cb.k := ⟨1, by have := cb.hk_ge; omega⟩

lemma j₀_ne_j₁ (cb : CrossingBoxes hg F α β) : cb.j₀ ≠ cb.j₁ := by
  intro h; have h' := congrArg Fin.val h; dsimp [j₀, j₁] at h'; omega

lemma tB_j₀_lt_j₁ (cb : CrossingBoxes hg F α β) : cb.tB cb.j₀ < cb.tB cb.j₁ :=
  cb.tB.strictMono (show (cb.j₀ : Fin cb.k) < cb.j₁ by simp [Fin.lt_def])

lemma sBBox_in_window_imp_j0_or_j1 (cb : CrossingBoxes hg F α β)
    {i : Fin cb.k} {r ρ s : ℝ} {n : ℤ}
    (hr : |r| ≤ 2 * cb.ε) (hρ : |ρ| ≤ 2 * cb.δ)
    (hs_lo : cb.tB cb.j₀ - 2 * cb.dB < s) (hs_hi : s < cb.tB cb.j₁ + 2 * cb.dB)
    (hn : s - cb.sBBox i r ρ = (n : ℝ) * cb.ℓB) :
    (i = cb.j₀ ∨ i = cb.j₁) ∧ n = 0 := by
  have hdB := cb.hdB_pos
  have hoscB : |cb.sBBox i r ρ - cb.tB i| < cb.dB := (cb.hosc i (r, ρ) hr hρ).2
  have h1 : |s - (cb.tB i + (n : ℝ) * cb.ℓB)| < cb.dB := by
    have : s - (cb.tB i + (n : ℝ) * cb.ℓB) = cb.sBBox i r ρ - cb.tB i := by linarith
    rw [this]; exact hoscB
  have hti_lo : cb.tB cb.j₀ - 3 * cb.dB < cb.tB i + (n : ℝ) * cb.ℓB := by
    linarith [(abs_lt.mp h1).2]
  have hti_hi : cb.tB i + (n : ℝ) * cb.ℓB < cb.tB cb.j₁ + 3 * cb.dB := by
    linarith [(abs_lt.mp h1).1]
  have hn0 : n = 0 := by
    have ht0 : cb.tB cb.j₀ ∈ Set.Ico 0 cb.ℓB := cb.htB_Ico cb.j₀
    have ht1 : cb.tB cb.j₁ ∈ Set.Ico 0 cb.ℓB := cb.htB_Ico cb.j₁
    have hti : cb.tB i ∈ Set.Ico 0 cb.ℓB := cb.htB_Ico i
    have hlenB : 4 * cb.dB < cb.ℓB := cb.hdB_len
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have hsub : cb.tB i + (n : ℝ) * cb.ℓB ≤ cb.tB i - cb.ℓB := by
        nlinarith [cb.ℓB_pos]
      by_cases hi0 : i = cb.j₀
      · subst hi0; linarith [hlenB, hdB]
      · have hgap : 4 * cb.dB < |cb.tB i - cb.tB cb.j₀ + ((-1 : ℤ) : ℝ) * cb.ℓB| :=
          cb.hdB_gap i cb.j₀ hi0 (-1)
        have hlt0 : cb.tB i - cb.tB cb.j₀ + ((-1 : ℤ) : ℝ) * cb.ℓB < 0 := by
          push_cast; linarith [hti.2, ht0.1]
        rw [abs_of_neg hlt0] at hgap
        push_cast at hgap
        linarith [hdB]
    · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      have hadd : cb.tB i + cb.ℓB ≤ cb.tB i + (n : ℝ) * cb.ℓB := by
        nlinarith [cb.ℓB_pos]
      by_cases hi1 : i = cb.j₁
      · subst hi1; linarith [hlenB, hdB]
      · have hgap : 4 * cb.dB < |cb.tB i - cb.tB cb.j₁ + ((1 : ℤ) : ℝ) * cb.ℓB| :=
          cb.hdB_gap i cb.j₁ hi1 1
        have hpos0 : 0 < cb.tB i - cb.tB cb.j₁ + ((1 : ℤ) : ℝ) * cb.ℓB := by
          push_cast; linarith [hti.1, ht1.2]
        rw [abs_of_pos hpos0] at hgap
        push_cast at hgap
        linarith [hdB]
  refine ⟨?_, hn0⟩
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at hti_lo hti_hi
  by_contra hneither
  push Not at hneither
  have hi_gt : (cb.j₁ : Fin cb.k) < i := by
    rw [Fin.lt_def]
    change 1 < i.1
    have h0 : i.1 ≠ 0 := fun h ↦ hneither.1 (Fin.ext h)
    have h1' : i.1 ≠ 1 := fun h ↦ hneither.2 (Fin.ext h)
    omega
  have hti_gt : cb.tB cb.j₁ < cb.tB i := cb.tB.strictMono hi_gt
  have hgap := cb.hdB_gap i cb.j₁ hneither.2 0
  rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (sub_pos.mpr hti_gt)] at hgap
  linarith

lemma cA_inter_B_encard_le (cb : CrossingBoxes hg F α β)
    {r a b : ℝ} (hr : |r| < 2 * cb.ε)
    (hmiss0 : ∀ m : ℤ, cb.sABox cb.j₀ r 0 + (m : ℝ) * cb.ℓA ∉ Set.Icc a b)
    (hmiss1 : ∀ m : ℤ, cb.sABox cb.j₁ r 0 + (m : ℝ) * cb.ℓA ∉ Set.Icc a b) :
    (((fun s : ℝ ↦ cb.cA s r) '' Set.Icc a b) ∩ geodesicSet hg β).encard ≤
      ((cb.k - 2 : ℕ) : ℕ∞) := by
  classical
  have hex : ∀ x : ↥(((fun s : ℝ ↦ cb.cA s r) '' Set.Icc a b) ∩ geodesicSet hg β),
      ∃ i : Fin cb.k, i ≠ cb.j₀ ∧ i ≠ cb.j₁ ∧ x.1 = hyperbolicSurfaceProj g hg (cb.Φ i (r, 0)) := by
    rintro ⟨x, ⟨s, hsIcc, rfl⟩, hxB⟩
    rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hxB
    obtain ⟨_, ⟨sB', rfl⟩, hsB'⟩ := hxB
    have heq : cb.cA s r = cb.cB sB' 0 := by simpa [cB, geodesicCoordInv_zero] using hsB'.symm
    obtain ⟨i, ⟨m, hm⟩, -, hpeq⟩ := cb.cA_eq_cB_box hr (by simp [cb.hδ_pos]) heq
    have hs_eq : s = cb.sABox i r 0 + (m : ℝ) * cb.ℓA := by linarith
    have hi0 : i ≠ cb.j₀ := by rintro rfl; exact hmiss0 m (hs_eq ▸ hsIcc)
    have hi1 : i ≠ cb.j₁ := by rintro rfl; exact hmiss1 m (hs_eq ▸ hsIcc)
    exact ⟨i, hi0, hi1, hpeq⟩
  let S : Finset (Fin cb.k) := (Finset.univ.erase cb.j₀).erase cb.j₁
  let φ : ↥(((fun s : ℝ ↦ cb.cA s r) '' Set.Icc a b) ∩ geodesicSet hg β) → ↥(S : Set (Fin cb.k)) :=
    fun x ↦ ⟨(hex x).choose, by
      simp only [Finset.mem_coe, S, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨(hex x).choose_spec.2.1, (hex x).choose_spec.1⟩⟩
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hi : (hex x).choose = (hex y).choose := congrArg Subtype.val hxy
    have hx := (hex x).choose_spec.2.2
    have hy := (hex y).choose_spec.2.2
    rw [← hi] at hy
    exact Subtype.ext (hx.trans hy.symm)
  have hScard : S.card = cb.k - 2 := by
    have hj1_mem : cb.j₁ ∈ Finset.univ.erase cb.j₀ :=
      Finset.mem_erase.mpr ⟨cb.j₀_ne_j₁.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hj1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
    omega
  rw [← hScard, ← Set.encard_coe_eq_coe_finsetCard S]
  exact (ENat.card_coe_set_eq _).symm.trans_le
    ((ENat.card_le_card_of_injective hφ_inj).trans_eq (ENat.card_coe_set_eq _))

/-- Transverse crossing sign (`Bool`) at the `i`-th intersection. -/
def sgn (cb : CrossingBoxes hg F α β) (i : Fin cb.k) : Bool := by
  classical
  exact decide (crossingSign cb.hA (cb.δB i * cb.hB))

/-- Exit side sign along `α` at `j₀`. -/
def σ₀ (cb : CrossingBoxes hg F α β) : ℝ := if cb.sgn cb.j₀ then 1 else -1

/-- Exit side sign along `α` at `j₁`. -/
def σ₁ (cb : CrossingBoxes hg F α β) : ℝ := if cb.sgn cb.j₁ then -1 else 1

/-- Exit side sign along `β` at `j₀`. -/
def τ₀ (cb : CrossingBoxes hg F α β) : ℝ := if cb.sgn cb.j₀ then -1 else 1

/-- Exit side sign along `β` at `j₁`. -/
def τ₁ (cb : CrossingBoxes hg F α β) : ℝ := if cb.sgn cb.j₁ then 1 else -1

lemma σ₀_def (cb : CrossingBoxes hg F α β) :
    cb.σ₀ = if cb.sgn cb.j₀ then 1 else -1 := rfl

lemma σ₁_def (cb : CrossingBoxes hg F α β) :
    cb.σ₁ = if cb.sgn cb.j₁ then -1 else 1 := rfl

lemma τ₀_def (cb : CrossingBoxes hg F α β) :
    cb.τ₀ = if cb.sgn cb.j₀ then -1 else 1 := rfl

lemma τ₁_def (cb : CrossingBoxes hg F α β) :
    cb.τ₁ = if cb.sgn cb.j₁ then 1 else -1 := rfl

lemma cA_eq_proj_geodesicCoordInv (cb : CrossingBoxes hg F α β) (s r : ℝ) :
    cb.cA s r = hyperbolicSurfaceProj g hg (geodesicCoordInv cb.hA (s, r)) := rfl

lemma abs_σ₀ (cb : CrossingBoxes hg F α β) : |cb.σ₀| = 1 := by
  dsimp only [σ₀]; split_ifs <;> norm_num

lemma abs_σ₁ (cb : CrossingBoxes hg F α β) : |cb.σ₁| = 1 := by
  dsimp only [σ₁]; split_ifs <;> norm_num

lemma abs_τ₀ (cb : CrossingBoxes hg F α β) : |cb.τ₀| = 1 := by
  dsimp only [τ₀]; split_ifs <;> norm_num

lemma abs_τ₁ (cb : CrossingBoxes hg F α β) : |cb.τ₁| = 1 := by
  dsimp only [τ₁]; split_ifs <;> norm_num

lemma σ₀_sq (cb : CrossingBoxes hg F α β) : cb.σ₀ * cb.σ₀ = 1 := by
  dsimp only [σ₀]; split_ifs <;> norm_num

lemma τ₀_sq (cb : CrossingBoxes hg F α β) : cb.τ₀ * cb.τ₀ = 1 := by
  dsimp only [τ₀]; split_ifs <;> norm_num

lemma strictMono_sB_j₀ (cb : CrossingBoxes hg F α β) (ρ : ℝ) :
    StrictMono (fun r : ℝ ↦ cb.sBBox cb.j₀ (cb.σ₀ * r) ρ) := by
  intro r₁ r₂ hlt
  dsimp only [sBBox, σ₀]
  by_cases hs : cb.sgn cb.j₀ = true
  · simp only [hs, ↓reduceIte, one_mul]
    have hc : crossingSign cb.hA (cb.δB cb.j₀ * cb.hB) := by
      simpa [sgn] using hs
    exact strictMono_geodesicCoordS_right_of_crossingSign (cb.hne_ax cb.j₀) (cb.hint_ax cb.j₀) hc ρ
      hlt
  · have hsf : cb.sgn cb.j₀ = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    have hc : ¬ crossingSign cb.hA (cb.δB cb.j₀ * cb.hB) := by
      simpa [sgn] using hsf
    exact strictAnti_geodesicCoordS_right_of_not_crossingSign (cb.hne_ax cb.j₀) (cb.hint_ax cb.j₀)
      hc ρ (neg_lt_neg hlt)

lemma strictAnti_sB_j₁ (cb : CrossingBoxes hg F α β) (ρ : ℝ) :
    StrictAnti (fun r : ℝ ↦ cb.sBBox cb.j₁ (cb.σ₁ * r) ρ) := by
  intro r₁ r₂ hlt
  dsimp only [sBBox, σ₁]
  by_cases hs : cb.sgn cb.j₁ = true
  · simp only [hs, ↓reduceIte, neg_one_mul]
    have hc : crossingSign cb.hA (cb.δB cb.j₁ * cb.hB) := by
      simpa [sgn] using hs
    exact strictMono_geodesicCoordS_right_of_crossingSign (cb.hne_ax cb.j₁) (cb.hint_ax cb.j₁) hc ρ
      (neg_lt_neg hlt)
  · have hsf : cb.sgn cb.j₁ = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hc : ¬ crossingSign cb.hA (cb.δB cb.j₁ * cb.hB) := by
      simpa [sgn] using hsf
    exact strictAnti_geodesicCoordS_right_of_not_crossingSign (cb.hne_ax cb.j₁) (cb.hint_ax cb.j₁)
      hc ρ hlt

lemma strictMono_sA_j₀ (cb : CrossingBoxes hg F α β) (r : ℝ) :
    StrictMono (fun ρ : ℝ ↦ cb.sABox cb.j₀ r (cb.τ₀ * ρ)) := by
  intro ρ₁ ρ₂ hlt
  dsimp only [sABox, τ₀]
  by_cases hs : cb.sgn cb.j₀ = true
  · simp only [hs, ↓reduceIte, neg_one_mul]
    have hc : crossingSign cb.hA (cb.δB cb.j₀ * cb.hB) := by
      simpa [sgn] using hs
    exact strictAnti_geodesicCoordS_left_of_crossingSign (cb.hne_ax cb.j₀) (cb.hint_ax cb.j₀) hc r
      (neg_lt_neg hlt)
  · have hsf : cb.sgn cb.j₀ = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hc : ¬ crossingSign cb.hA (cb.δB cb.j₀ * cb.hB) := by
      simpa [sgn] using hsf
    exact strictMono_geodesicCoordS_left_of_not_crossingSign (cb.hne_ax cb.j₀) (cb.hint_ax cb.j₀)
      hc r hlt

lemma strictAnti_sA_j₁ (cb : CrossingBoxes hg F α β) (r : ℝ) :
    StrictAnti (fun ρ : ℝ ↦ cb.sABox cb.j₁ r (cb.τ₁ * ρ)) := by
  intro ρ₁ ρ₂ hlt
  dsimp only [sABox, τ₁]
  by_cases hs : cb.sgn cb.j₁ = true
  · simp only [hs, ↓reduceIte, one_mul]
    have hc : crossingSign cb.hA (cb.δB cb.j₁ * cb.hB) := by
      simpa [sgn] using hs
    exact strictAnti_geodesicCoordS_left_of_crossingSign (cb.hne_ax cb.j₁) (cb.hint_ax cb.j₁) hc r
      hlt
  · have hsf : cb.sgn cb.j₁ = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    have hc : ¬ crossingSign cb.hA (cb.δB cb.j₁ * cb.hB) := by
      simpa [sgn] using hsf
    exact strictMono_geodesicCoordS_left_of_not_crossingSign (cb.hne_ax cb.j₁) (cb.hint_ax cb.j₁)
      hc r (neg_lt_neg hlt)

/-- Circular-arc length and endpoint-avoidance bounds along `A` between two distinct crossing
boxes `i ≠ j`. Given `x` near `sA i` and `y` near `sA j` (within `dA`), setting
`y' := if sA i < sA j then y else y + ℓA` ensures `2 * dA < y' - x < ℓA - 2 * dA`, and every
`ℤ • ℓA`-translate of a point `z` near `sA i` with `z < x` (or `w` near `sA j` with `y < w`)
lies strictly outside `[x, y']`. -/
lemma sA_arc_bounds (cb : CrossingBoxes hg F α β) {i j : Fin cb.k} (hij : i ≠ j)
    {x y : ℝ} (hx : |x - cb.sA i| < cb.dA) (hy : |y - cb.sA j| < cb.dA) :
    let y' : ℝ := if cb.sA i < cb.sA j then y else y + cb.ℓA
    2 * cb.dA < y' - x ∧ y' - x < cb.ℓA - 2 * cb.dA ∧
    (∀ z : ℝ, |z - cb.sA i| < cb.dA → z < x → ∀ m : ℤ, z + (m : ℝ) * cb.ℓA ∉ Set.Icc x y') ∧
    (∀ w : ℝ, |w - cb.sA j| < cb.dA → y < w → ∀ m : ℤ, w + (m : ℝ) * cb.ℓA ∉ Set.Icc x y') := by
  intro y'
  have hiIco : cb.sA i ∈ Set.Ico 0 cb.ℓA := cb.hsA_Ico i
  have hjIco : cb.sA j ∈ Set.Ico 0 cb.ℓA := cb.hsA_Ico j
  have hne : cb.sA i ≠ cb.sA j := fun h ↦ hij (cb.hsA_inj h)
  have hlen : 4 * cb.dA < cb.ℓA := cb.hdA_len
  have hbounds : 2 * cb.dA < y' - x ∧ y' - x < cb.ℓA - 2 * cb.dA := by
    dsimp only [y']
    split_ifs with hlt
    · have hg0 : 4 * cb.dA < |cb.sA j - cb.sA i + ((0 : ℤ) : ℝ) * cb.ℓA| :=
        cb.hdA_gap j i hij.symm 0
      rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (sub_pos.mpr hlt)] at hg0
      have hg1 : 4 * cb.dA < |cb.sA j - cb.sA i + ((-1 : ℤ) : ℝ) * cb.ℓA| :=
        cb.hdA_gap j i hij.symm (-1)
      have hneg : cb.sA j - cb.sA i + ((-1 : ℤ) : ℝ) * cb.ℓA < 0 := by
        push_cast; linarith [hiIco.1, hjIco.2]
      rw [abs_of_neg hneg] at hg1; push_cast at hg1
      exact ⟨by linarith [(abs_lt.mp hx).2, (abs_lt.mp hy).1],
        by linarith [(abs_lt.mp hx).1, (abs_lt.mp hy).2]⟩
    · have hgt : cb.sA j < cb.sA i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have hg0 : 4 * cb.dA < |cb.sA i - cb.sA j + ((0 : ℤ) : ℝ) * cb.ℓA| :=
        cb.hdA_gap i j hij 0
      rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (sub_pos.mpr hgt)] at hg0
      have hg1 : 4 * cb.dA < |cb.sA i - cb.sA j + ((-1 : ℤ) : ℝ) * cb.ℓA| :=
        cb.hdA_gap i j hij (-1)
      have hneg : cb.sA i - cb.sA j + ((-1 : ℤ) : ℝ) * cb.ℓA < 0 := by
        push_cast; linarith [hiIco.2, hjIco.1]
      rw [abs_of_neg hneg] at hg1; push_cast at hg1
      exact ⟨by linarith [(abs_lt.mp hx).2, (abs_lt.mp hy).1],
        by linarith [(abs_lt.mp hx).1, (abs_lt.mp hy).2]⟩
  refine ⟨hbounds.1, hbounds.2, ?_, ?_⟩
  · intro z hz hzx m hm
    rcases le_or_gt m 0 with hm0 | hmpos
    · have : (m : ℝ) * cb.ℓA ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) cb.ℓA_pos.le
      linarith [hm.1]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
      have : cb.ℓA ≤ (m : ℝ) * cb.ℓA := by nlinarith [cb.ℓA_pos]
      have hxz : x - z < 2 * cb.dA := by linarith [(abs_lt.mp hx).2, (abs_lt.mp hz).1]
      linarith [hm.2, hbounds.2]
  · intro w hw hyw m hm
    let m₁ : ℤ := if cb.sA i < cb.sA j then 0 else 1
    have hy'_eq : y' = y + (m₁ : ℝ) * cb.ℓA := by
      dsimp only [y', m₁]; split_ifs <;> simp
    rcases le_or_gt m₁ m with hge | hlt
    · have : (m₁ : ℝ) * cb.ℓA ≤ (m : ℝ) * cb.ℓA :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hge) cb.ℓA_pos.le
      linarith [hm.2, hy'_eq]
    · have hle : (m : ℝ) ≤ (m₁ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have : (m : ℝ) * cb.ℓA ≤ (m₁ : ℝ) * cb.ℓA - cb.ℓA := by nlinarith [cb.ℓA_pos]
      have hwy : w - y < 2 * cb.dA := by linarith [(abs_lt.mp hw).2, (abs_lt.mp hy).1]
      linarith [hm.1, hbounds.2, hy'_eq]

end CrossingBoxes

lemma exists_circular_gap {k : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {s : Fin k → ℝ} (hs_Ico : ∀ i, s i ∈ Set.Ico 0 ℓ) (hs_inj : Function.Injective s) :
    ∃ d > 0, 4 * d < ℓ ∧ ∀ i j : Fin k, i ≠ j → ∀ m : ℤ, 4 * d < |s i - s j + (m : ℝ) * ℓ| := by
  classical
  let gaps : Finset ℝ :=
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2)).image
      (fun p ↦ min |s p.1 - s p.2| (ℓ - |s p.1 - s p.2|))
  let gMin : ℝ := if hg : gaps.Nonempty then min (ℓ / 2) (gaps.min' hg) else ℓ / 2
  have hgMin_pos : 0 < gMin := by
    dsimp only [gMin]
    split_ifs with hg
    · refine lt_min (half_pos hℓ) ?_
      rw [Finset.lt_min'_iff]
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := hy
      have hij : i ≠ j := (Finset.mem_filter.mp hp).2
      have hne : s i ≠ s j := fun h ↦ hij (hs_inj h)
      have habs_pos : 0 < |s i - s j| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have habs_lt : |s i - s j| < ℓ := by
        rw [abs_lt]
        exact ⟨by linarith [(hs_Ico i).1, (hs_Ico j).2], by linarith [(hs_Ico i).2, (hs_Ico j).1]⟩
      exact lt_min habs_pos (sub_pos.mpr habs_lt)
    · exact half_pos hℓ
  refine ⟨gMin / 5, by positivity, ?_, ?_⟩
  · have hle : gMin ≤ ℓ / 2 := by
      dsimp only [gMin]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    linarith
  · intro i j hij m
    have hmem : min |s i - s j| (ℓ - |s i - s j|) ∈ gaps :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    have hg_ne : gaps.Nonempty := ⟨_, hmem⟩
    have hle_min : gMin ≤ min |s i - s j| (ℓ - |s i - s j|) := by
      dsimp only [gMin]; simp only [hg_ne, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.min'_le _ _ hmem)
    have h4d_lt : 4 * (gMin / 5) < min |s i - s j| (ℓ - |s i - s j|) := by linarith
    have habs_lt : |s i - s j| < ℓ := by
      rw [abs_lt]
      exact ⟨by linarith [(hs_Ico i).1, (hs_Ico j).2], by linarith [(hs_Ico i).2, (hs_Ico j).1]⟩
    have hbound : min |s i - s j| (ℓ - |s i - s j|) ≤ |s i - s j + (m : ℝ) * ℓ| := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
          have : 1 ≤ |m| := Int.one_le_abs hm0
          exact_mod_cast this
        have htri := abs_sub_abs_le_abs_sub ((m : ℝ) * ℓ) (-(s i - s j))
        have hmul : |(m : ℝ) * ℓ| = |(m : ℝ)| * ℓ := by
          rw [abs_mul, abs_of_pos hℓ]
        have h1 : ℓ - |s i - s j| ≤ |(m : ℝ) * ℓ| - |-(s i - s j)| := by
          rw [hmul, abs_neg]; nlinarith
        have h2 : |(m : ℝ) * ℓ - -(s i - s j)| = |s i - s j + (m : ℝ) * ℓ| := by ring_nf
        exact (min_le_right _ _).trans (h1.trans (htri.trans_eq h2))
    exact lt_of_lt_of_le h4d_lt hbound

lemma exists_crossingBoxes {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαβ_ne : α ≠ β)
    (hα_disj : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hβ_disj : ∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E))
    (hk_ge : 2 ≤ (geodesicSet hg α ∩ geodesicSet hg β).ncard) :
    Nonempty (CrossingBoxes hg F α β) := by
  classical
  set rA := geodesicRep hg α
  set rB := geodesicRep hg β
  set hA := hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one
  set hB := hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one
  set ℓA := hyperbolicTranslationLength g hg rA.γ rA.mem rA.ne_one
  set ℓB := hyperbolicTranslationLength g hg rB.γ rB.mem rB.ne_one
  have hℓA : 0 < ℓA := hyperbolicTranslationLength_pos g hg rA.γ rA.mem rA.ne_one
  have hℓB : 0 < ℓB := hyperbolicTranslationLength_pos g hg rB.γ rB.mem rB.ne_one
  have hAB_fin : (geodesicSet hg α ∩ geodesicSet hg β).Finite :=
    finite_inter_geodesicSet hg hαβ_ne
  set k : ℕ := (geodesicSet hg α ∩ geodesicSet hg β).ncard
  -- Parametrize `A ∩ B` by `TB ⊆ [0, ℓB)` via `t ↦ pr (geodesicLine hB t)`.
  let projB : ℝ → HyperbolicSurface g hg := fun t ↦ hyperbolicSurfaceProj g hg (geodesicLine hB t)
  have hprojB_inj : Set.InjOn projB (Set.Ico 0 ℓB) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have hmap := closedGeodesicMap_injective_of_axis_disjoint hg rB.mem rB.ne_one rB.prim
      rB.axis_disj
    have heq_map : closedGeodesicMap hg rB.γ rB.mem rB.ne_one
        (Circle.exp (2 * Real.pi * (t₁ / ℓB))) =
        closedGeodesicMap hg rB.γ rB.mem rB.ne_one
        (Circle.exp (2 * Real.pi * (t₂ / ℓB))) := by
      rw [closedGeodesicMap_apply_exp, closedGeodesicMap_apply_exp,
        div_mul_cancel₀ _ hℓB.ne', div_mul_cancel₀ _ hℓB.ne']
      exact h
    obtain ⟨m, hm⟩ := circleExp2Pi_eq_iff.mp (hmap heq_map)
    have hmul : t₁ - t₂ = (m : ℝ) * ℓB := by
      have := congrArg (· * ℓB) hm
      field_simp [hℓB.ne'] at this
      linarith
    have hm0 : m = 0 := by
      by_contra hne
      have habs : ℓB ≤ |t₁ - t₂| := by
        rw [hmul, abs_mul, abs_of_pos hℓB]
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        nlinarith
      have hlt : |t₁ - t₂| < ℓB :=
        abs_lt.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
      linarith
    rw [hm0, Int.cast_zero, zero_mul] at hmul; linarith
  have hprojB_surj : ∀ x ∈ geodesicSet hg β, ∃ t ∈ Set.Ico 0 ℓB, projB t = x := by
    intro x hx
    rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hx
    obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hx
    set m : ℤ := ⌊s / ℓB⌋
    refine ⟨s - (m : ℝ) * ℓB, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hle : (m : ℝ) ≤ s / ℓB := Int.floor_le _
        have := mul_le_mul_of_nonneg_right hle hℓB.le
        rwa [div_mul_cancel₀ _ hℓB.ne', ← sub_nonneg] at this
      · have hlt : s / ℓB < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have := mul_lt_mul_of_pos_right hlt hℓB
        rw [div_mul_cancel₀ _ hℓB.ne'] at this
        linarith
    · dsimp only [projB]
      have hz : (rB.γ ^ (-m)) • geodesicLine hB s = geodesicLine hB (s - (m : ℝ) * ℓB) := by
        rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg rB.mem rB.ne_one (-m) s]
        congr 1; push_cast; ring
      let gm : hyperbolicSurfaceGroup g hg := ⟨rB.γ, rB.mem⟩ ^ (-m)
      have hgm : (gm : PSL(2, ℝ)) = rB.γ ^ (-m) := by simp [gm]
      rw [← hz, ← hgm, ← Subgroup.smul_def, hyperbolicSurfaceProj_smul]
  let TB : Set ℝ := {t ∈ Set.Ico 0 ℓB | projB t ∈ geodesicSet hg α}
  have him_TB : projB '' TB = geodesicSet hg α ∩ geodesicSet hg β := by
    ext x; constructor
    · rintro ⟨t, ⟨-, htA⟩, rfl⟩
      refine ⟨htA, ?_⟩
      rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def]
      exact ⟨geodesicLine hB t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨hxA, hxB⟩
      obtain ⟨t, htIco, rfl⟩ := hprojB_surj x hxB
      exact ⟨t, ⟨htIco, hxA⟩, rfl⟩
  have hTB_fin : TB.Finite :=
    Set.Finite.of_finite_image (f := projB) (by rwa [him_TB]) (hprojB_inj.mono fun t ht ↦ ht.1)
  have hTB_card : hTB_fin.toFinset.card = k := by
    have him_eq : hTB_fin.toFinset.image projB = hAB_fin.toFinset := by
      ext x
      simp only [Finset.mem_image, Set.Finite.mem_toFinset]
      rw [← him_TB]; rfl
    have hinj_fin : Set.InjOn projB (hTB_fin.toFinset : Set ℝ) := by
      rw [Set.Finite.coe_toFinset]; exact hprojB_inj.mono fun t ht ↦ ht.1
    calc hTB_fin.toFinset.card
        = (hTB_fin.toFinset.image projB).card := (Finset.card_image_of_injOn hinj_fin).symm
      _ = hAB_fin.toFinset.card := by rw [him_eq]
      _ = k := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  let tB : Fin k ↪o ℝ := hTB_fin.toFinset.orderEmbOfFin hTB_card
  have htB_mem_TB : ∀ i : Fin k, tB i ∈ TB := fun i ↦ by
    have h1 : tB i ∈ hTB_fin.toFinset := Finset.orderEmbOfFin_mem _ hTB_card i
    exact (Set.Finite.mem_toFinset hTB_fin).mp h1
  have htB_cover : ∀ t ∈ Set.Ico 0 ℓB, projB t ∈ geodesicSet hg α → ∃ i : Fin k, tB i = t := by
    intro t htIco htA
    have hmem : t ∈ (hTB_fin.toFinset : Set ℝ) := by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact ⟨htIco, htA⟩
    rw [← Finset.range_orderEmbOfFin hTB_fin.toFinset hTB_card] at hmem
    exact Set.mem_range.mp hmem
  -- Similarly choose `sA i ∈ [0, ℓA)` and `δB i ∈ Γ` for each `i : Fin k`.
  have hprojA_surj : ∀ x ∈ geodesicSet hg α, ∃ s ∈ Set.Ico 0 ℓA,
      hyperbolicSurfaceProj g hg (geodesicLine hA s) = x := by
    intro x hx
    rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def] at hx
    obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hx
    set m : ℤ := ⌊s / ℓA⌋
    refine ⟨s - (m : ℝ) * ℓA, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hle : (m : ℝ) ≤ s / ℓA := Int.floor_le _
        have := mul_le_mul_of_nonneg_right hle hℓA.le
        rwa [div_mul_cancel₀ _ hℓA.ne', ← sub_nonneg] at this
      · have hlt : s / ℓA < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have := mul_lt_mul_of_pos_right hlt hℓA
        rw [div_mul_cancel₀ _ hℓA.ne'] at this
        linarith
    · have hz : (rA.γ ^ (-m)) • geodesicLine hA s = geodesicLine hA (s - (m : ℝ) * ℓA) := by
        rw [zpow_smul_geodesicLine_hyperbolicAxisFrame hg rA.mem rA.ne_one (-m) s]
        congr 1; push_cast; ring
      let gm : hyperbolicSurfaceGroup g hg := ⟨rA.γ, rA.mem⟩ ^ (-m)
      have hgm : (gm : PSL(2, ℝ)) = rA.γ ^ (-m) := by simp [gm]
      rw [← hz, ← hgm, ← Subgroup.smul_def, hyperbolicSurfaceProj_smul]
  have hsA_ex : ∀ i : Fin k, ∃ s ∈ Set.Ico 0 ℓA,
      hyperbolicSurfaceProj g hg (geodesicLine hA s) = projB (tB i) := fun i ↦
    hprojA_surj (projB (tB i)) (htB_mem_TB i).2
  choose sA hsA_Ico hsA_proj using hsA_ex
  have hsA_inj : Function.Injective sA := fun i j hij ↦ by
    have h1 : projB (tB i) = projB (tB j) := by
      rw [← hsA_proj i, ← hsA_proj j, hij]
    exact tB.injective (hprojB_inj (htB_mem_TB i).1 (htB_mem_TB j).1 h1)
  have hδB_ex : ∀ i : Fin k, ∃ δ : hyperbolicSurfaceGroup g hg,
      (δ : PSL(2, ℝ)) • geodesicLine hB (tB i) = geodesicLine hA (sA i) := fun i ↦ by
    obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg
      (geodesicLine hA (sA i)) (geodesicLine hB (tB i))).mp (hsA_proj i)
    exact ⟨δ, hδ⟩
  choose δB_sub hδB_eq using hδB_ex
  let δB : Fin k → PSL(2, ℝ) := fun i ↦ (δB_sub i : PSL(2, ℝ))
  have hne_ax : ∀ i : Fin k,
      Set.range (geodesicLine hA) ≠ Set.range (geodesicLine (δB i * hB)) := by
    intro i heq
    have hAB_eq : geodesicSet hg α = geodesicSet hg β := by
      rw [geodesicSet_def, geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis,
        closedGeodesicSet_eq_image_hyperbolicAxis, hyperbolicAxis_def, hyperbolicAxis_def,
        heq, ← smul_range_geodesicLine]
      ext x; simp only [Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, (hyperbolicSurfaceProj_smul g hg (δB_sub i) z).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨δB i • z, ⟨z, hz, rfl⟩, hyperbolicSurfaceProj_smul g hg (δB_sub i) z⟩
    exact hαβ_ne ((geodesicSet_eq_iff hg).mp hAB_eq)
  have hint_ax : ∀ i : Fin k,
      (Set.range (geodesicLine hA) ∩ Set.range (geodesicLine (δB i * hB))).Nonempty := fun i ↦
    ⟨geodesicLine hA (sA i), ⟨sA i, rfl⟩, ⟨tB i, by rw [← smul_geodesicLine, hδB_eq i]⟩⟩
  have hPhi0_A : ∀ i : Fin k,
      crossCoordsHomeo hA (δB i * hB) (hne_ax i) (hint_ax i) (0, 0) = geodesicLine hA (sA i) :=
    fun i ↦ geodesicLine_inter_subsingleton (hne_ax i)
      (crossCoordsHomeo_zero_mem (hne_ax i) (hint_ax i))
      ⟨⟨sA i, rfl⟩, ⟨tB i, by rw [← smul_geodesicLine, hδB_eq i]⟩⟩
  have hPhi0_B : ∀ i : Fin k,
      crossCoordsHomeo hA (δB i * hB) (hne_ax i) (hint_ax i) (0, 0) =
        geodesicLine (δB i * hB) (tB i) := fun i ↦ by
    rw [hPhi0_A i, ← smul_geodesicLine, hδB_eq i]
  obtain ⟨dA, hdA_pos, hdA_len, hdA_gap⟩ := exists_circular_gap hℓA hsA_Ico hsA_inj
  obtain ⟨dB, hdB_pos, hdB_len, hdB_gap⟩ :=
    exists_circular_gap hℓB (fun i ↦ (htB_mem_TB i).1) tB.injective
  have hK_closed : IsClosed (⋃ E ∈ F, geodesicSet hg E) :=
    isClosed_biUnion_finset fun E _ ↦ isClosed_geodesicSet hg E
  have hAB_sub : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ∪
      closedGeodesicSet hg rB.γ rB.mem rB.ne_one ⊆ (⋃ E ∈ F, geodesicSet hg E)ᶜ := by
    rw [← geodesicSet_def, ← geodesicSet_def, Set.subset_compl_iff_disjoint_right,
      Set.disjoint_union_left]
    refine ⟨Set.disjoint_iUnion₂_right.mpr fun E hEF ↦ hα_disj E hEF,
      Set.disjoint_iUnion₂_right.mpr fun E hEF ↦ hβ_disj E hEF⟩
  have hcover_boxes : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ∩
      closedGeodesicSet hg rB.γ rB.mem rB.ne_one ⊆
      ⋃ i : Fin k, Set.singleton (hyperbolicSurfaceProj g hg
        (crossCoordsHomeo hA (δB i * hB) (hne_ax i) (hint_ax i) (0, 0))) := by
    rw [← geodesicSet_def, ← geodesicSet_def, ← him_TB]
    rintro _ ⟨t, ⟨htIco, htA⟩, rfl⟩
    obtain ⟨i, rfl⟩ := htB_cover t htIco htA
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change projB (tB i) = hyperbolicSurfaceProj g hg _; rw [hPhi0_A i, hsA_proj i]
  obtain ⟨ε, hε_pos, δ, hδ_pos, hembA, hembB, hUA_sub, hUB_sub, hosc0, hinter_eq⟩ :=
    exists_collar_crossing_boxes hg rA.mem rA.ne_one rA.prim rA.axis_disj
      rB.mem rB.ne_one rB.prim rB.axis_disj δB (fun i ↦ (δB_sub i).2) hne_ax hint_ax
      hcover_boxes hK_closed.isOpen_compl hAB_sub hdA_pos hdB_pos
  have hosc : ∀ i (p : ℝ × ℝ), |p.1| ≤ 2 * ε → |p.2| ≤ 2 * δ →
      |geodesicCoordS hA (crossCoordsHomeo hA (δB i * hB) (hne_ax i) (hint_ax i) p) - sA i| < dA ∧
      |geodesicCoordS (δB i * hB) (crossCoordsHomeo hA (δB i * hB) (hne_ax i) (hint_ax i) p) -
        tB i| < dB := by
    intro i p hp1 hp2
    have h0 := hosc0 i p hp1 hp2
    have hsA0 : geodesicCoordS hA (crossCoordsHomeo hA (δB i * hB) (hne_ax i) (hint_ax i) (0, 0)) =
        sA i := by
      rw [hPhi0_A i, ← geodesicCoordInv_zero, geodesicCoordS_geodesicCoordInv]
    have htB0 : geodesicCoordS (δB i * hB)
        (crossCoordsHomeo hA (δB i * hB) (hne_ax i) (hint_ax i) (0, 0)) = tB i := by
      rw [hPhi0_B i, ← geodesicCoordInv_zero, geodesicCoordS_geodesicCoordInv]
    rwa [hsA0, htB0] at h0
  exact ⟨{
    k := k
    hk_eq := rfl
    hk_ge := hk_ge
    tB := tB
    htB_Ico := fun i ↦ (htB_mem_TB i).1
    htB_mem := fun i ↦ (htB_mem_TB i).2
    htB_cover := htB_cover
    sA := sA
    hsA_Ico := hsA_Ico
    hsA_inj := hsA_inj
    δB := δB
    hδB_mem := fun i ↦ (δB_sub i).2
    hne_ax := hne_ax
    hint_ax := hint_ax
    hPhi0_A := hPhi0_A
    hPhi0_B := hPhi0_B
    dA := dA
    dB := dB
    hdA_pos := hdA_pos
    hdB_pos := hdB_pos
    hdA_len := hdA_len
    hdB_len := hdB_len
    hdA_gap := hdA_gap
    hdB_gap := hdB_gap
    ε := ε
    δ := δ
    hε_pos := hε_pos
    hδ_pos := hδ_pos
    hembA := hembA
    hembB := hembB
    hUA_sub := hUA_sub
    hUB_sub := hUB_sub
    hosc := hosc
    hinter_eq := hinter_eq }⟩

end CrossingSurgery

end TopologicalSpace
