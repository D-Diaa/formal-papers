module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.UniformSpace.CompactConvergence

import PaperLib.Topology.CompactOpen.Ascoli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bebutov Shift Dynamical Systems and Translation-Compact Functions

This module formalizes the Bebutov metric on the continuous function space $C(\mathbb{R}, E)$,
the Bebutov time-shift flow, translation hulls, translation-compact (Lagrange-stable) functions,
and the Bochner--Bronsteyn--Sell--Sibirsky characterization together with canonical witnesses in
$C(\mathbb{R}, \mathbb{R})$:

1. **Bebutov distance and metric (`PaperLib.ContinuousMap.bebutovDist`,
   `PaperLib.ContinuousMap.bebutovMetricSpace`)**: the truncated supremum distance
   $d_{\mathrm{Beb}}(f_1, f_2) = \sup_{L > 0} \min\{\sup_{|t| \le L} d_E(f_1(t), f_2(t)), L^{-1}\}$
   for a pseudometric or metric target $E$, metric axioms, uniformity equivalence with the
   compact-convergence uniformity (`ContinuousMap.compactConvergenceUniformSpace`), convergence
   characterization `PaperLib.ContinuousMap.tendsto_bebutovDist_iff_tendsto`, and completeness when
   $E$ is complete.
2. **Bebutov shift flow, hull, and strict invariance (`PaperLib.Dynamics.bebutovShift`,
   `PaperLib.Dynamics.bebutovHull`, `PaperLib.Dynamics.bebutovHullFlow`)**: the jointly continuous
   $\mathbb{R}$-flow $(h, f) \mapsto (t \mapsto f(t + h))$ on $C(\mathbb{R}, E)$, the translation
   hull $H(f) = \overline{\{f^h \mid h \in \mathbb{R}\}}$, its strict invariance, the restricted
   hull flow, range-closure containment $\overline{g(\mathbb{R})} \subseteq
   \overline{f(\mathbb{R})}$, and pointwise norm bounds.
3. **Translation-compactness and Bochner--Bronsteyn--Sell--Sibirsky characterization
   (`PaperLib.Dynamics.IsTranslationCompact`, `PaperLib.Dynamics.isTranslationCompact_iff`)**:
   compactness of $H(f)$ in $C(\mathbb{R}, E)$ characterized on Hausdorff uniform spaces by
   compactness of $\overline{f(\mathbb{R})}$ together with uniform continuity of $f$ (and by total
   boundedness of $f(\mathbb{R})$ plus uniform continuity when $E$ is complete), together with
   range boundedness.
4. **Canonical witnesses**: $t \mapsto \sin t$ is translation-compact in
   $C(\mathbb{R}, \mathbb{R})$, while $\mathrm{id}_{\mathbb{R}}$ is uniformly continuous yet fails
   translation-compactness.

## Main declarations

- `PaperLib.ContinuousMap.bebutovDist`, `PaperLib.ContinuousMap.bebutovDist_def`,
  `PaperLib.ContinuousMap.bebutovDist_nonneg`, `PaperLib.ContinuousMap.bebutovDist_self`,
  `PaperLib.ContinuousMap.bebutovDist_comm`, `PaperLib.ContinuousMap.bebutovDist_triangle`,
  `PaperLib.ContinuousMap.bebutovDist_eq_zero_iff`, `PaperLib.ContinuousMap.bebutovDist_le_iff`,
  `PaperLib.ContinuousMap.le_bebutovDist_of_mem_Icc`,
  `PaperLib.ContinuousMap.tendsto_bebutovDist_iff_tendsto`,
  `PaperLib.ContinuousMap.bebutovPseudoMetricSpace`,
  `PaperLib.ContinuousMap.bebutovMetricSpace`,
  `PaperLib.ContinuousMap.completeSpace_bebutovMetricSpace`: the Bebutov metric and
  compact-convergence equivalence.
- `PaperLib.Dynamics.bebutovShift`, `PaperLib.Dynamics.bebutovShift_apply`,
  `PaperLib.Dynamics.bebutovShift_apply_apply`: the continuous Bebutov shift flow on
  $C(\mathbb{R}, E)$.
- `PaperLib.Dynamics.bebutovHull`, `PaperLib.Dynamics.bebutovHull_def`,
  `PaperLib.Dynamics.mem_bebutovHull_self`, `PaperLib.Dynamics.bebutovShift_mem_bebutovHull`,
  `PaperLib.Dynamics.isInvariant_bebutovHull`, `PaperLib.Dynamics.isStrictlyInvariant_bebutovHull`,
  `PaperLib.Dynamics.bebutovHullFlow`,
  `PaperLib.Dynamics.range_subset_closure_range_of_mem_bebutovHull`,
  `PaperLib.Dynamics.norm_apply_le_of_mem_bebutovHull`: the Bebutov hull, its invariance and
  restricted flow, and range-closure / norm bounds.
- `PaperLib.Dynamics.IsTranslationCompact`, `PaperLib.Dynamics.isTranslationCompact_def`,
  `PaperLib.Dynamics.isTranslationCompact_iff_isCompact_bebutovHull`,
  `PaperLib.Dynamics.IsTranslationCompact.isCompact_bebutovHull`,
  `PaperLib.Dynamics.IsTranslationCompact.compactSpace_bebutovHull`,
  `PaperLib.Dynamics.IsTranslationCompact.isBounded_range`,
  `PaperLib.Dynamics.isTranslationCompact_iff`,
  `PaperLib.Dynamics.isTranslationCompact_iff_totallyBounded`: translation-compactness and the
  Bochner--Bronsteyn--Sell--Sibirsky characterization.
- `PaperLib.Dynamics.isTranslationCompact_sin`, `PaperLib.Dynamics.not_isTranslationCompact_id`:
  positive and negative witnesses in $C(\mathbb{R}, \mathbb{R})$.

## References

- G. R. Sell, *Topological Dynamics and Ordinary Differential Equations*, Van Nostrand Reinhold,
  London, 1971.
- V. V. Chepyzhov and M. I. Vishik, *Attractors for Equations of Mathematical Physics*,
  Colloquium Publications, vol. 49, American Mathematical Society, 2002.
  DOI: `10.1090/coll/049`, ISBN: `978-0-8218-2950-9`.
- P. E. Kloeden and M. Rasmussen, *Nonautonomous Dynamical Systems*, Mathematical Surveys and
  Monographs, vol. 176, American Mathematical Society, 2011.
  DOI: `10.1090/surv/176`, ISBN: `978-0-8218-6871-3`.
-/

public section

open Filter Function Set TopologicalSpace Topology UniformSpace
open scoped Uniformity

/-! ### Bebutov distance and metric on `C(ℝ, E)` -/

namespace PaperLib.ContinuousMap

section BebutovDist

variable {E : Type*} [PseudoMetricSpace E]

private lemma bebutovInnerSet_nonempty (f₁ f₂ : C(ℝ, E)) {L : ℝ} (hL : 0 ≤ L) :
    {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L}.Nonempty :=
  ⟨dist (f₁ 0) (f₂ 0), 0, ⟨neg_nonpos.mpr hL, hL⟩, rfl⟩

private lemma bebutovInnerSet_bddAbove (f₁ f₂ : C(ℝ, E)) (L : ℝ) :
    BddAbove {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L} :=
  (isCompact_Icc.image (f₁.continuous.dist f₂.continuous)).bddAbove

private lemma bebutovInner_nonneg (f₁ f₂ : C(ℝ, E)) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ sSup {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L} :=
  dist_nonneg.trans <|
    le_csSup (bebutovInnerSet_bddAbove f₁ f₂ L) ⟨0, ⟨neg_nonpos.mpr hL, hL⟩, rfl⟩

private lemma bebutovOuterSet_nonempty (f₁ f₂ : C(ℝ, E)) :
    ((fun L : ℝ ↦ min (sSup {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L}) L⁻¹) ''
      Set.Ioi (0 : ℝ)).Nonempty :=
  ⟨_, 1, zero_lt_one, rfl⟩

private lemma bebutovOuterSet_bddAbove (f₁ f₂ : C(ℝ, E)) :
    BddAbove ((fun L : ℝ ↦ min (sSup {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L}) L⁻¹) ''
      Set.Ioi (0 : ℝ)) := by
  refine ⟨max (sSup {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-1 : ℝ) 1}) 1, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  rcases le_or_gt L 1 with hL1 | h1L
  · have hsub : {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L} ⊆
        {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-1 : ℝ) 1} :=
      image_mono (Icc_subset_Icc (neg_le_neg hL1) hL1)
    exact (min_le_left _ _).trans
      ((csSup_le_csSup (bebutovInnerSet_bddAbove f₁ f₂ 1)
        (bebutovInnerSet_nonempty f₁ f₂ hL.le) hsub).trans (le_max_left _ _))
  · exact (min_le_right _ _).trans ((inv_le_one_of_one_le₀ h1L.le).trans (le_max_right _ _))

private lemma min_add_le_min_add_min {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    min (u + v) c ≤ min u c + min v c := by
  rcases le_total u c with huc | hcu
  · rcases le_total v c with hvc | hcv
    · rw [min_eq_left huc, min_eq_left hvc]
      exact min_le_left _ _
    · rw [min_eq_right hcv]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min hu hc))
  · rw [min_eq_right hcu]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hv hc))

/-- The Bebutov distance between two continuous maps `f₁, f₂ : C(ℝ, E)` valued in a pseudometric
space `E`, defined by
$d_{\mathrm{Beb}}(f_1, f_2) = \sup_{L > 0} \min\{\sup_{|t| \le L} d_E(f_1(t), f_2(t)), L^{-1}\}$. -/
noncomputable def bebutovDist (f₁ f₂ : C(ℝ, E)) : ℝ :=
  sSup ((fun L : ℝ ↦ min (sSup {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L}) L⁻¹) ''
    Set.Ioi (0 : ℝ))

/-- Definitional unfolding of `PaperLib.ContinuousMap.bebutovDist`. -/
theorem bebutovDist_def (f₁ f₂ : C(ℝ, E)) :
    bebutovDist f₁ f₂ =
      sSup ((fun L : ℝ ↦ min (sSup {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L}) L⁻¹) ''
        Set.Ioi (0 : ℝ)) := by
  rfl

/-- Lower bound on `PaperLib.ContinuousMap.bebutovDist` from any point in `[-L, L]` for
`L > 0`. -/
theorem le_bebutovDist_of_mem_Icc {f₁ f₂ : C(ℝ, E)} {L t : ℝ} (hL : 0 < L)
    (ht : t ∈ Set.Icc (-L) L) :
    min (dist (f₁ t) (f₂ t)) L⁻¹ ≤ bebutovDist f₁ f₂ := by
  have hinner : dist (f₁ t) (f₂ t) ≤ sSup {dist (f₁ s) (f₂ s) | s ∈ Set.Icc (-L) L} :=
    le_csSup (bebutovInnerSet_bddAbove f₁ f₂ L) ⟨t, ht, rfl⟩
  have hmin : min (dist (f₁ t) (f₂ t)) L⁻¹ ≤
      min (sSup {dist (f₁ s) (f₂ s) | s ∈ Set.Icc (-L) L}) L⁻¹ :=
    min_le_min_right L⁻¹ hinner
  exact hmin.trans (le_csSup (bebutovOuterSet_bddAbove f₁ f₂) ⟨L, hL, rfl⟩)

/-- Upper-bound characterization of `PaperLib.ContinuousMap.bebutovDist`. -/
theorem bebutovDist_le_iff {f₁ f₂ : C(ℝ, E)} {r : ℝ} :
    bebutovDist f₁ f₂ ≤ r ↔
      ∀ L > 0, ∀ t ∈ Set.Icc (-L) L, min (dist (f₁ t) (f₂ t)) L⁻¹ ≤ r := by
  refine ⟨fun h L hL t ht ↦ (le_bebutovDist_of_mem_Icc hL ht).trans h, fun h ↦ ?_⟩
  refine csSup_le (bebutovOuterSet_nonempty f₁ f₂) ?_
  rintro _ ⟨L, hL, rfl⟩
  rcases le_or_gt L⁻¹ r with hinv | hinv
  · exact (min_le_right _ _).trans hinv
  · have hpts : ∀ t ∈ Set.Icc (-L) L, dist (f₁ t) (f₂ t) ≤ r := fun t ht ↦ by
      rcases min_le_iff.mp (h L hL t ht) with hdt | hbad
      · exact hdt
      · exact False.elim (lt_irrefl r (hinv.trans_le hbad))
    refine (min_le_left _ _).trans (csSup_le (bebutovInnerSet_nonempty f₁ f₂ hL.le) ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact hpts t ht

/-- Pointwise distance bound on `[-L, L]` extracted from a strict `bebutovDist` bound. -/
theorem dist_lt_of_bebutovDist_lt {f₁ f₂ : C(ℝ, E)} {δ L t : ℝ} (hδ : bebutovDist f₁ f₂ < δ)
    (hL : 0 < L) (hδL : δ ≤ L⁻¹) (ht : t ∈ Set.Icc (-L) L) :
    dist (f₁ t) (f₂ t) < δ := by
  have hmin : min (dist (f₁ t) (f₂ t)) L⁻¹ < δ :=
    (le_bebutovDist_of_mem_Icc hL ht).trans_lt hδ
  rcases min_lt_iff.mp hmin with hlt | hbad
  · exact hlt
  · exact False.elim (lt_irrefl δ (hδL.trans_lt hbad))

/-- The Bebutov distance is nonnegative. -/
theorem bebutovDist_nonneg (f₁ f₂ : C(ℝ, E)) : 0 ≤ bebutovDist f₁ f₂ := by
  have h := le_bebutovDist_of_mem_Icc (f₁ := f₁) (f₂ := f₂) zero_lt_one (t := 0)
    ⟨by norm_num, by norm_num⟩
  exact (le_min dist_nonneg (by norm_num)).trans h

/-- Every map has Bebutov distance zero to itself. -/
@[simp]
theorem bebutovDist_self (f : C(ℝ, E)) : bebutovDist f f = 0 := by
  refine le_antisymm ?_ (bebutovDist_nonneg f f)
  rw [bebutovDist_le_iff]
  intro L _ t _
  rw [dist_self]
  exact min_le_left 0 L⁻¹

/-- The Bebutov distance is symmetric. -/
theorem bebutovDist_comm (f₁ f₂ : C(ℝ, E)) : bebutovDist f₁ f₂ = bebutovDist f₂ f₁ := by
  simp only [bebutovDist_def, dist_comm]

/-- The Bebutov distance satisfies the triangle inequality. -/
theorem bebutovDist_triangle (f₁ f₂ f₃ : C(ℝ, E)) :
    bebutovDist f₁ f₃ ≤ bebutovDist f₁ f₂ + bebutovDist f₂ f₃ := by
  refine csSup_le (bebutovOuterSet_nonempty f₁ f₃) ?_
  rintro _ ⟨L, hL, rfl⟩
  have htri : sSup {dist (f₁ t) (f₃ t) | t ∈ Set.Icc (-L) L} ≤
      sSup {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L} +
        sSup {dist (f₂ t) (f₃ t) | t ∈ Set.Icc (-L) L} := by
    refine csSup_le (bebutovInnerSet_nonempty f₁ f₃ hL.le) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h12 : dist (f₁ t) (f₂ t) ≤ sSup {dist (f₁ s) (f₂ s) | s ∈ Set.Icc (-L) L} :=
      le_csSup (bebutovInnerSet_bddAbove f₁ f₂ L) ⟨t, ht, rfl⟩
    have h23 : dist (f₂ t) (f₃ t) ≤ sSup {dist (f₂ s) (f₃ s) | s ∈ Set.Icc (-L) L} :=
      le_csSup (bebutovInnerSet_bddAbove f₂ f₃ L) ⟨t, ht, rfl⟩
    exact (dist_triangle (f₁ t) (f₂ t) (f₃ t)).trans (add_le_add h12 h23)
  have hmin : min (sSup {dist (f₁ t) (f₃ t) | t ∈ Set.Icc (-L) L}) L⁻¹ ≤
      min (sSup {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L}) L⁻¹ +
        min (sSup {dist (f₂ t) (f₃ t) | t ∈ Set.Icc (-L) L}) L⁻¹ :=
    (min_le_min_right L⁻¹ htri).trans <|
      min_add_le_min_add_min (bebutovInner_nonneg f₁ f₂ hL.le)
        (bebutovInner_nonneg f₂ f₃ hL.le) (inv_nonneg.mpr hL.le)
  have h1 : min (sSup {dist (f₁ t) (f₂ t) | t ∈ Set.Icc (-L) L}) L⁻¹ ≤ bebutovDist f₁ f₂ :=
    le_csSup (bebutovOuterSet_bddAbove f₁ f₂) ⟨L, hL, rfl⟩
  have h2 : min (sSup {dist (f₂ t) (f₃ t) | t ∈ Set.Icc (-L) L}) L⁻¹ ≤ bebutovDist f₂ f₃ :=
    le_csSup (bebutovOuterSet_bddAbove f₂ f₃) ⟨L, hL, rfl⟩
  exact hmin.trans (add_le_add h1 h2)

variable (E) in
/-- The compact-convergence uniformity on `C(ℝ, E)` coincides with the uniformity induced by
`PaperLib.ContinuousMap.bebutovDist`. -/
theorem uniformity_compactConvergence_eq_bebutov :
    (𝓤 C(ℝ, E)) = ⨅ ε > 0, 𝓟 {fg : C(ℝ, E) × C(ℝ, E) | bebutovDist fg.1 fg.2 < ε} := by
  let m₀ : PseudoMetricSpace C(ℝ, E) :=
    { dist := bebutovDist
      dist_self := bebutovDist_self
      dist_comm := bebutovDist_comm
      dist_triangle := bebutovDist_triangle }
  have hcc : (𝓤 C(ℝ, E)).HasBasis (fun p : Set ℝ × ℝ ↦ IsCompact p.1 ∧ 0 < p.2)
      fun p ↦ {fg : C(ℝ, E) × C(ℝ, E) | ∀ t ∈ p.1, dist (fg.1 t) (fg.2 t) < p.2} :=
    Metric.uniformity_basis_dist.compactConvergenceUniformity
  have hbeb : (𝓤[m₀.toUniformSpace]).HasBasis
      (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {fg : C(ℝ, E) × C(ℝ, E) | bebutovDist fg.1 fg.2 < ε} :=
    @Metric.uniformity_basis_dist C(ℝ, E) m₀
  refine le_antisymm ?_ ?_
  · refine (hcc.le_basis_iff hbeb).mpr fun ε hε ↦ ?_
    let L : ℝ := 2 / ε
    have hL : 0 < L := div_pos two_pos hε
    refine ⟨⟨Set.Icc (-L) L, ε / 2⟩, ⟨isCompact_Icc, half_pos hε⟩, fun fg hfg ↦ ?_⟩
    have hle : bebutovDist fg.1 fg.2 ≤ ε / 2 := by
      rw [bebutovDist_le_iff]
      intro L' _ t ht'
      rcases le_or_gt L' L with hL'L | hLL'
      · have ht : t ∈ Set.Icc (-L) L := Icc_subset_Icc (neg_le_neg hL'L) hL'L ht'
        exact (min_le_left _ _).trans (hfg t ht).le
      · have hinv : L'⁻¹ ≤ ε / 2 := by
          have h1 : L'⁻¹ < L⁻¹ := (inv_lt_inv₀ (hL.trans hLL') hL).mpr hLL'
          have hL_inv : L⁻¹ = ε / 2 := by simp [L]
          exact (hL_inv ▸ h1).le
        exact (min_le_right _ _).trans hinv
    exact hle.trans_lt (half_lt_self hε)
  · refine (hbeb.le_basis_iff hcc).mpr fun ⟨K, ε⟩ ⟨hK, hε⟩ ↦ ?_
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let L : ℝ := max (max r 1) (2 / ε)
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_right r 1).trans (le_max_left _ _))
    have hinv_pos : 0 < L⁻¹ := inv_pos.mpr hL
    have hinv_lt : L⁻¹ < ε := by
      have h2e : 2 / ε ≤ L := le_max_right _ _
      have hle : L⁻¹ ≤ ε / 2 := by
        simpa using (inv_anti₀ (div_pos two_pos hε) h2e)
      exact hle.trans_lt (half_lt_self hε)
    refine ⟨L⁻¹, hinv_pos, fun fg hfg t htK ↦ ?_⟩
    have htr : |t| ≤ r := by
      simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hr htK
    have htL : t ∈ Set.Icc (-L) L :=
      abs_le.mp (htr.trans ((le_max_left r 1).trans (le_max_left _ _)))
    exact (dist_lt_of_bebutovDist_lt hfg hL le_rfl htL).trans hinv_lt

variable (E) in
/-- The Bebutov pseudometric space structure on `C(ℝ, E)` for `[PseudoMetricSpace E]`, replacing
the uniformity with `ContinuousMap.compactConvergenceUniformSpace` to avoid any uniform or
topological diamond. Defined as a `noncomputable def` rather than a global `instance`. -/
@[expose, instance_reducible]
noncomputable def bebutovPseudoMetricSpace : PseudoMetricSpace C(ℝ, E) :=
  let m₀ : PseudoMetricSpace C(ℝ, E) :=
    { dist := bebutovDist
      dist_self := bebutovDist_self
      dist_comm := bebutovDist_comm
      dist_triangle := bebutovDist_triangle }
  m₀.replaceUniformity (uniformity_compactConvergence_eq_bebutov (E := E))

@[simp]
theorem dist_bebutovPseudoMetricSpace (f₁ f₂ : C(ℝ, E)) :
    @dist C(ℝ, E) (bebutovPseudoMetricSpace E).toDist f₁ f₂ = bebutovDist f₁ f₂ :=
  rfl

/-- Convergence in the compact-open topology on `C(ℝ, E)` is equivalent to convergence to `0` in
the Bebutov distance. -/
theorem tendsto_bebutovDist_iff_tendsto {ι : Type*} {p : Filter ι} {F : ι → C(ℝ, E)}
    {f : C(ℝ, E)} :
    Tendsto (fun i ↦ bebutovDist (F i) f) p (𝓝 0) ↔ Tendsto F p (𝓝 f) := by
  have hbasis : (𝓤 C(ℝ, E)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      fun ε ↦ {fg : C(ℝ, E) × C(ℝ, E) | bebutovDist fg.1 fg.2 < ε} :=
    @Metric.uniformity_basis_dist C(ℝ, E) (bebutovPseudoMetricSpace E)
  have hnhds : (𝓝 f).HasBasis (fun ε : ℝ ↦ 0 < ε)
      fun ε ↦ {g : C(ℝ, E) | bebutovDist g f < ε} := by
    simpa [SetRel.ball, bebutovDist_comm] using nhds_basis_uniformity' hbasis (x := f)
  rw [Metric.tendsto_nhds, hnhds.tendsto_right_iff]
  simp only [Real.dist_eq, sub_zero, Set.mem_ofPred_eq]
  refine ⟨fun h ε hε ↦ (h ε hε).mono fun i hi ↦ ?_, fun h ε hε ↦ (h ε hε).mono fun i hi ↦ ?_⟩
  · rwa [abs_of_nonneg (bebutovDist_nonneg (F i) f)] at hi
  · rwa [abs_of_nonneg (bebutovDist_nonneg (F i) f)]

end BebutovDist

section BebutovMetric

variable {E : Type*} [MetricSpace E]

/-- Over a metric space `E`, `bebutovDist f₁ f₂ = 0` if and only if `f₁ = f₂`. -/
@[simp]
theorem bebutovDist_eq_zero_iff {f₁ f₂ : C(ℝ, E)} :
    bebutovDist f₁ f₂ = 0 ↔ f₁ = f₂ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact bebutovDist_self _⟩
  ext t
  let L : ℝ := max |t| 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht : t ∈ Set.Icc (-L) L := abs_le.mp (le_max_left _ _)
  have hmin : min (dist (f₁ t) (f₂ t)) L⁻¹ ≤ 0 :=
    (le_bebutovDist_of_mem_Icc hL ht).trans h.le
  rcases min_le_iff.mp hmin with hdt | hinv
  · exact eq_of_dist_eq_zero (le_antisymm hdt dist_nonneg)
  · exact False.elim (lt_irrefl (0 : ℝ) ((inv_pos.mpr hL).trans_le hinv))

variable (E) in
/-- The Bebutov metric space structure on `C(ℝ, E)` for `[MetricSpace E]`, replacing the
uniformity with `ContinuousMap.compactConvergenceUniformSpace` so its uniformity and topology
coincide definitionally with the compact-convergence uniformity and compact-open topology. Defined
as a `noncomputable def` rather than a global `instance`. -/
@[expose, instance_reducible]
noncomputable def bebutovMetricSpace : MetricSpace C(ℝ, E) :=
  let m₀ : MetricSpace C(ℝ, E) :=
    { dist := bebutovDist
      dist_self := bebutovDist_self
      dist_comm := bebutovDist_comm
      dist_triangle := bebutovDist_triangle
      eq_of_dist_eq_zero := bebutovDist_eq_zero_iff.mp }
  m₀.replaceUniformity (uniformity_compactConvergence_eq_bebutov (E := E))

@[simp]
theorem dist_bebutovMetricSpace (f₁ f₂ : C(ℝ, E)) :
    @dist C(ℝ, E) (bebutovMetricSpace E).toDist f₁ f₂ = bebutovDist f₁ f₂ :=
  rfl

variable (E) in
/-- When `(E, d_E)` is complete, `C(ℝ, E)` endowed with `PaperLib.ContinuousMap.bebutovMetricSpace`
is a complete metric space. -/
theorem completeSpace_bebutovMetricSpace [CompleteSpace E] :
    @CompleteSpace C(ℝ, E) (bebutovMetricSpace E).toUniformSpace :=
  inferInstance

/-- Sequential completeness in the Bebutov distance: if `(E, d_E)` is complete, every
`bebutovDist`-Cauchy sequence in `C(ℝ, E)` converges in `C(ℝ, E)`. -/
theorem exists_tendsto_of_cauchySeq_bebutovDist [CompleteSpace E] {u : ℕ → C(ℝ, E)}
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, bebutovDist (u m) (u n) < ε) :
    ∃ f : C(ℝ, E), Tendsto (fun n ↦ bebutovDist (u n) f) atTop (𝓝 0) := by
  let _ : MetricSpace C(ℝ, E) := bebutovMetricSpace E
  have hcs : CauchySeq u := Metric.cauchySeq_iff.mpr hu
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcs
  exact ⟨f, tendsto_bebutovDist_iff_tendsto.mpr hf⟩

end BebutovMetric

end PaperLib.ContinuousMap

/-! ### Bebutov shift flow, hull, and translation-compact functions -/

namespace PaperLib.Dynamics

section BebutovFlowAndHull

variable {E : Type*} [TopologicalSpace E]

variable (E) in
/-- The **Bebutov shift flow** $\sigma \colon \mathbb{R} \times C(\mathbb{R}, E) \to
C(\mathbb{R}, E)$, sending `(h, f)` to the time-`h` translate `t ↦ f (t + h)`. -/
def bebutovShift : Flow ℝ C(ℝ, E) where
  toFun h f := f.comp (_root_.ContinuousMap.addRight h)
  cont' := _root_.ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_eval.comp
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.add (continuous_fst.comp continuous_fst)))
  map_add' h₁ h₂ f := by
    ext t
    simp [add_assoc]
  map_zero' f := by
    ext t
    simp

/-- Unfolding of `PaperLib.Dynamics.bebutovShift` as precomposition with
`ContinuousMap.addRight`. -/
@[grind =]
theorem bebutovShift_apply (h : ℝ) (f : C(ℝ, E)) :
    bebutovShift E h f = f.comp (_root_.ContinuousMap.addRight h) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.bebutovShift`:
`(bebutovShift E h f) t = f (t + h)`. -/
@[simp, grind =]
theorem bebutovShift_apply_apply (h : ℝ) (f : C(ℝ, E)) (t : ℝ) :
    bebutovShift E h f t = f (t + h) := by
  rfl

/-- The **Bebutov hull** $H(f)$ of `f : C(ℝ, E)`, defined as the closure of its translation orbit
$\{f^h \mid h \in \mathbb{R}\}$ in the compact-open topology on $C(\mathbb{R}, E)$. -/
def bebutovHull (f : C(ℝ, E)) : Set C(ℝ, E) :=
  closure (Set.range fun h : ℝ ↦ bebutovShift E h f)

/-- Definitional unfolding of `PaperLib.Dynamics.bebutovHull`. -/
theorem bebutovHull_def (f : C(ℝ, E)) :
    bebutovHull f = closure (Set.range fun h : ℝ ↦ bebutovShift E h f) := by
  rfl

/-- The Bebutov hull `bebutovHull f` is closed in `C(ℝ, E)`. -/
theorem isClosed_bebutovHull (f : C(ℝ, E)) : IsClosed (bebutovHull f) :=
  isClosed_closure

/-- Every function `f : C(ℝ, E)` belongs to its own Bebutov hull `bebutovHull f`. -/
theorem mem_bebutovHull_self (f : C(ℝ, E)) : f ∈ bebutovHull f :=
  subset_closure ⟨0, (bebutovShift E).map_zero_apply f⟩

/-- Every Bebutov hull `bebutovHull f` is nonempty. -/
theorem nonempty_bebutovHull (f : C(ℝ, E)) : (bebutovHull f).Nonempty :=
  ⟨f, mem_bebutovHull_self f⟩

/-- Every time-`h` translate `bebutovShift E h f` belongs to `bebutovHull f`. -/
theorem bebutovShift_mem_bebutovHull (f : C(ℝ, E)) (h : ℝ) :
    bebutovShift E h f ∈ bebutovHull f :=
  subset_closure ⟨h, rfl⟩

/-- The Bebutov hull `bebutovHull f` is invariant under the Bebutov shift flow `bebutovShift E`. -/
theorem isInvariant_bebutovHull (f : C(ℝ, E)) :
    IsInvariant (bebutovShift E) (bebutovHull f) := by
  have horb : IsInvariant (bebutovShift E) (Set.range fun h : ℝ ↦ bebutovShift E h f) :=
    (bebutovShift E).isInvariant_orbit f
  exact fun t ↦ (horb t).closure ((bebutovShift E).continuous_toFun t)

/-- If `g ∈ bebutovHull f`, then every translate `bebutovShift E h g` also lies in `bebutovHull f`.
-/
theorem bebutovShift_mem_bebutovHull_of_mem {f g : C(ℝ, E)} (hg : g ∈ bebutovHull f) (h : ℝ) :
    bebutovShift E h g ∈ bebutovHull f :=
  isInvariant_bebutovHull f h hg

/-- The Bebutov hull `bebutovHull f` is strictly invariant under `bebutovShift E`:
`bebutovShift E h '' bebutovHull f = bebutovHull f` for all `h : ℝ`. -/
theorem isStrictlyInvariant_bebutovHull (f : C(ℝ, E)) (h : ℝ) :
    bebutovShift E h '' bebutovHull f = bebutovHull f :=
  ((bebutovShift E).isInvariant_iff_image_eq (bebutovHull f)).mp (isInvariant_bebutovHull f) h

/-- Restriction of the Bebutov shift flow `bebutovShift E` to the invariant hull `bebutovHull f`.
-/
def bebutovHullFlow (f : C(ℝ, E)) : Flow ℝ (bebutovHull f) :=
  (bebutovShift E).restrict (isInvariant_bebutovHull f)

/-- Definitional unfolding of `PaperLib.Dynamics.bebutovHullFlow`. -/
theorem bebutovHullFlow_def (f : C(ℝ, E)) :
    bebutovHullFlow f = (bebutovShift E).restrict (isInvariant_bebutovHull f) := by
  rfl

/-- Coercion of `PaperLib.Dynamics.bebutovHullFlow f h g` to `C(ℝ, E)` equals
`bebutovShift E h g.1`. -/
@[simp, grind =]
theorem coe_bebutovHullFlow_apply (f : C(ℝ, E)) (h : ℝ) (g : bebutovHull f) :
    ((bebutovHullFlow f h g : bebutovHull f) : C(ℝ, E)) = bebutovShift E h g.1 := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.bebutovHullFlow`. -/
@[grind =]
theorem bebutovHullFlow_apply_apply (f : C(ℝ, E)) (h : ℝ) (g : bebutovHull f) (t : ℝ) :
    ((bebutovHullFlow f h g : bebutovHull f) : C(ℝ, E)) t = g.1 (t + h) := by
  rfl

/-- Every function `g` in the Bebutov hull `bebutovHull f` satisfies
`Set.range g ⊆ closure (Set.range f)`. -/
theorem range_subset_closure_range_of_mem_bebutovHull {f g : C(ℝ, E)} (hg : g ∈ bebutovHull f) :
    Set.range g ⊆ closure (Set.range f) := by
  rintro _ ⟨t, rfl⟩
  have heval : (fun φ : C(ℝ, E) ↦ φ t) '' bebutovHull f ⊆
      closure ((fun φ : C(ℝ, E) ↦ φ t) '' Set.range fun h : ℝ ↦ bebutovShift E h f) :=
    image_closure_subset_closure_image (continuous_eval_const t)
  have himg : (fun φ : C(ℝ, E) ↦ φ t) '' (Set.range fun h : ℝ ↦ bebutovShift E h f) =
      Set.range f := by
    ext y
    simp only [mem_image, mem_range, exists_exists_eq_and, bebutovShift_apply_apply]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨t + h, hh⟩, fun ⟨s, hs⟩ ↦ ⟨s - t, by simpa [add_sub_cancel] using hs⟩⟩
  rw [himg] at heval
  exact heval ⟨g, hg, rfl⟩

/-- Every function `g` in the Bebutov hull `bebutovHull f` satisfies
`closure (Set.range g) ⊆ closure (Set.range f)`. -/
theorem closure_range_subset_closure_range_of_mem_bebutovHull {f g : C(ℝ, E)}
    (hg : g ∈ bebutovHull f) :
    closure (Set.range g) ⊆ closure (Set.range f) :=
  closure_minimal (range_subset_closure_range_of_mem_bebutovHull hg) isClosed_closure

/-- A continuous map `f : C(ℝ, E)` is **translation-compact** (or Lagrange-stable) if its
Bebutov hull `bebutovHull f` is compact in `C(ℝ, E)` with the compact-open topology. -/
def IsTranslationCompact (f : C(ℝ, E)) : Prop :=
  IsCompact (bebutovHull f)

/-- Definitional equality for `PaperLib.Dynamics.IsTranslationCompact`. -/
theorem isTranslationCompact_def (f : C(ℝ, E)) :
    IsTranslationCompact f = IsCompact (bebutovHull f) := by
  rfl

/-- Definitional equivalence for `PaperLib.Dynamics.IsTranslationCompact`. -/
@[grind =]
theorem isTranslationCompact_iff_isCompact_bebutovHull {f : C(ℝ, E)} :
    IsTranslationCompact f ↔ IsCompact (bebutovHull f) :=
  Iff.rfl

/-- The Bebutov hull of a translation-compact map is compact in `C(ℝ, E)`. -/
theorem IsTranslationCompact.isCompact_bebutovHull {f : C(ℝ, E)} (hf : IsTranslationCompact f) :
    IsCompact (bebutovHull f) :=
  hf

/-- The Bebutov hull subtype of a translation-compact map is a compact topological space. -/
theorem IsTranslationCompact.compactSpace_bebutovHull {f : C(ℝ, E)} (hf : IsTranslationCompact f) :
    CompactSpace (bebutovHull f) :=
  isCompact_iff_compactSpace.mp hf

end BebutovFlowAndHull

/-- If `E` is a seminormed (in particular, normed) group and `‖f s‖ ≤ C` for all `s : ℝ`, then
every `g ∈ bebutovHull f` satisfies `‖g t‖ ≤ C` for all `t : ℝ`. -/
theorem norm_apply_le_of_mem_bebutovHull {E : Type*} [SeminormedAddCommGroup E]
    {f g : C(ℝ, E)} (hg : g ∈ bebutovHull f) {C : ℝ} (hf : ∀ s : ℝ, ‖f s‖ ≤ C) (t : ℝ) :
    ‖g t‖ ≤ C := by
  have hclosed : IsClosed {y : E | ‖y‖ ≤ C} := isClosed_le continuous_norm continuous_const
  have hsub : closure (Set.range f) ⊆ {y : E | ‖y‖ ≤ C} :=
    closure_minimal (range_subset_iff.mpr hf) hclosed
  exact hsub (range_subset_closure_range_of_mem_bebutovHull hg (mem_range_self t))

/-! ### Bochner--Bronsteyn--Sell--Sibirsky characterization and witnesses -/

section Bochner

/-- If `f : C(ℝ, E)` is translation-compact with values in a uniform space `E`, then `Set.range f`
is totally bounded. -/
theorem IsTranslationCompact.totallyBounded_range {E : Type*} [UniformSpace E] {f : C(ℝ, E)}
    (hf : IsTranslationCompact f) :
    TotallyBounded (Set.range f) := by
  have hc : IsCompact ((fun g : C(ℝ, E) ↦ g 0) '' bebutovHull f) :=
    hf.isCompact_bebutovHull.image (continuous_eval_const 0)
  refine hc.totallyBounded.subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨bebutovShift E t f, bebutovShift_mem_bebutovHull f t, by simp⟩

/-- If `f : C(ℝ, E)` is translation-compact with values in a pseudometric (in particular, metric or
complete metric) space `E`, then `Set.range f` is bounded. -/
theorem IsTranslationCompact.isBounded_range {E : Type*} [PseudoMetricSpace E] {f : C(ℝ, E)}
    (hf : IsTranslationCompact f) :
    Bornology.IsBounded (Set.range f) :=
  hf.totallyBounded_range.isBounded

/-- If `f : C(ℝ, E)` is translation-compact and `E` is a Hausdorff uniform space, then
`closure (Set.range f)` is compact in `E`. -/
theorem IsTranslationCompact.isCompact_closure_range {E : Type*} [UniformSpace E] [T2Space E]
    {f : C(ℝ, E)} (hf : IsTranslationCompact f) :
    IsCompact (closure (Set.range f)) := by
  have heq : (fun g : C(ℝ, E) ↦ g 0) '' (Set.range fun h : ℝ ↦ bebutovShift E h f) =
      Set.range f := by
    ext y
    simp only [mem_image, mem_range, exists_exists_eq_and, bebutovShift_apply_apply, zero_add]
  have hc : IsCompact (closure ((fun g : C(ℝ, E) ↦ g 0) ''
      Set.range fun h : ℝ ↦ bebutovShift E h f)) :=
    PaperLib.ContinuousMap.isCompact_closure_eval_image (Y := E) hf.isCompact_bebutovHull 0
  rwa [heq] at hc

/-- **Bochner--Bronsteyn--Sell--Sibirsky characterization of translation-compactness**:
for a continuous map `f : C(ℝ, E)` into a Hausdorff uniform space `E` (in particular, any metric
or complete metric space), `f` is translation-compact if and only if `closure (Set.range f)` is
compact in `E` and `f` is uniformly continuous on `ℝ`. -/
theorem isTranslationCompact_iff {E : Type*} [UniformSpace E] [T2Space E] {f : C(ℝ, E)} :
    IsTranslationCompact f ↔ IsCompact (closure (Set.range f)) ∧ UniformContinuous f := by
  let S : Set C(ℝ, E) := Set.range fun h : ℝ ↦ bebutovShift E h f
  have hS_hull : bebutovHull f = closure S := rfl
  have heval_eq : ∀ x : ℝ, (fun g : C(ℝ, E) ↦ g x) '' S = Set.range f := fun x ↦ by
    ext y
    simp only [S, mem_image, mem_range, exists_exists_eq_and, bebutovShift_apply_apply]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨x + h, hh⟩, fun ⟨s, hs⟩ ↦ ⟨s - x, by simpa [add_sub_cancel] using hs⟩⟩
  have hequi_iff : Equicontinuous (fun g : S ↦ (g.1 : ℝ → E)) ↔ UniformContinuous f := by
    constructor
    · intro heq U hU
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (heq 0 U hU)
      refine Metric.uniformity_basis_dist.mem_iff.mpr ⟨δ, hδ, ?_⟩
      rintro ⟨a, b⟩ hab
      have hba : b - a ∈ Metric.ball (0 : ℝ) δ := by
        simpa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_sub_comm] using hab
      have hUab := hball hba ⟨bebutovShift E a f, a, rfl⟩
      simpa [bebutovShift_apply_apply] using hUab
    · intro huc x₀ U hU
      obtain ⟨δ, hδ, hδsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp (huc hU)
      filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
      rintro ⟨_, h, rfl⟩
      have hxy : (x₀ + h, x + h) ∈ {p : ℝ × ℝ | dist p.1 p.2 < δ} := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hx
      simpa [bebutovShift_apply_apply] using hδsub hxy
  rw [isTranslationCompact_iff_isCompact_bebutovHull, hS_hull,
    PaperLib.ContinuousMap.isCompact_closure_iff_equicontinuous, hequi_iff]
  simp only [heval_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 0, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, fun _ ↦ h1⟩⟩

/-- If `f : C(ℝ, E)` is translation-compact and `E` is a Hausdorff uniform space, then `f` is
uniformly continuous on `ℝ`. -/
theorem IsTranslationCompact.uniformContinuous {E : Type*} [UniformSpace E] [T2Space E]
    {f : C(ℝ, E)} (hf : IsTranslationCompact f) :
    UniformContinuous f :=
  (isTranslationCompact_iff.mp hf).2

/-- Over a complete Hausdorff uniform space `E` (in particular, any complete metric space),
`f : C(ℝ, E)` is translation-compact if and only if `Set.range f` is totally bounded and `f` is
uniformly continuous on `ℝ`. -/
theorem isTranslationCompact_iff_totallyBounded {E : Type*} [UniformSpace E] [CompleteSpace E]
    [T2Space E] {f : C(ℝ, E)} :
    IsTranslationCompact f ↔ TotallyBounded (Set.range f) ∧ UniformContinuous f := by
  rw [isTranslationCompact_iff]
  refine and_congr_left' ⟨fun hc ↦ hc.totallyBounded.subset subset_closure, fun htb ↦ ?_⟩
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩

end Bochner

section Witnesses

/-- In $C(\mathbb{R}, \mathbb{R})$, the sine function `t ↦ Real.sin t` is bounded and uniformly
continuous, hence translation-compact. -/
theorem isTranslationCompact_sin :
    IsTranslationCompact (⟨Real.sin, Real.continuous_sin⟩ : C(ℝ, ℝ)) := by
  refine isTranslationCompact_iff.mpr ⟨?_, Real.lipschitzWith_sin.uniformContinuous⟩
  have hsub : closure (Set.range Real.sin) ⊆ Set.Icc (-1 : ℝ) 1 :=
    closure_minimal (range_subset_iff.mpr Real.sin_mem_Icc) isClosed_Icc
  exact isCompact_Icc.of_isClosed_subset isClosed_closure hsub

/-- In $C(\mathbb{R}, \mathbb{R})$, the identity map `ContinuousMap.id ℝ` has unbounded range and
therefore fails to be translation-compact (despite being uniformly continuous). -/
theorem not_isTranslationCompact_id : ¬ IsTranslationCompact (_root_.ContinuousMap.id ℝ) := by
  intro h
  obtain ⟨r, hr⟩ := h.isBounded_range.subset_closedBall (0 : ℝ)
  have hmem : |r| + 1 ∈ Metric.closedBall (0 : ℝ) r := hr ⟨|r| + 1, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
  linarith [le_abs_self r]

/-- There exists a uniformly continuous map in $C(\mathbb{R}, \mathbb{R})$ that is not
translation-compact, witnessed by `ContinuousMap.id ℝ`. -/
theorem exists_uniformContinuous_not_isTranslationCompact :
    ∃ f : C(ℝ, ℝ), UniformContinuous f ∧ ¬ IsTranslationCompact f :=
  ⟨_root_.ContinuousMap.id ℝ, uniformContinuous_id, not_isTranslationCompact_id⟩

end Witnesses

end PaperLib.Dynamics
