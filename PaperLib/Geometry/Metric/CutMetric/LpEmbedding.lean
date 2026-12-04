module

public import PaperLib.Geometry.Metric.CutMetric.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import PaperLib.Geometry.Metric.CutMetric.Assouad
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count

/-!
# Isometric Embeddings of Finite Metric Spaces into $L_1$-Spaces

This module establishes the equivalence between isometric embeddability of a finite
pseudometric space $(X, d)$ into an $L_1$-space `MeasureTheory.Lp ℝ 1 μ`, membership in the cut
cone `PaperLib.Metric.InCutCone X`, and embeddability into a finite-dimensional rectilinear space
$\mathbb{R}^m_1$.

## Main definitions

- `PaperLib.Metric.IsL1Embeddable`: isometric embeddability of a pseudometric space into
  `MeasureTheory.Lp ℝ 1 μ` for some measure space `(Ω, μ)`.

## Main results

- `PaperLib.Metric.isL1Embeddable_def`, `PaperLib.Metric.isL1Embeddable_iff`
- `PaperLib.Metric.exists_isometry_lp_count_of_isRectilinearEmbeddable`:
  any rectilinear-embeddable space embeds isometrically into `Lp ℝ 1 Measure.count` on `Fin m`.
- `PaperLib.Metric.IsRectilinearEmbeddable.isL1Embeddable`:
  finite-dimensional rectilinear embeddability implies `PaperLib.Metric.IsL1Embeddable`.
- `PaperLib.Metric.inCutCone_of_isometry_lp`:
  any finite pseudometric space admitting an isometry into `MeasureTheory.Lp ℝ 1 μ` (for an
  arbitrary measure space `(Ω, μ)`) belongs to the cut cone `PaperLib.Metric.InCutCone X`,
  proved by integrating the cut indicator sets `{x | f x ω ≤ t}` over `μ.prod volume`.
- `PaperLib.Metric.isL1Embeddable_iff_inCutCone`,
  `PaperLib.Metric.isL1Embeddable_iff_exists_isRectilinearEmbeddable`:
  for finite pseudometric spaces, $L_1$-embeddability, cut-cone membership, and
  finite-dimensional rectilinear embeddability are mutually equivalent.

## References

- Michel Marie Deza and Monique Laurent, *Geometry of Cuts and Metrics*, Algorithms and
  Combinatorics 15, Springer, Berlin, 1997, `doi:10.1007/978-3-642-04295-9`.
- David Avis and Michel Deza, *The cut cone, $L^1$ embeddability, complexity, and multicommodity
  flows*, Networks 21 (1991), 595--617, `doi:10.1002/net.3230210602`.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer,
  New York, 2002, `doi:10.1007/978-1-4613-0039-7`.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace PaperLib.Metric

section LpEmbedding

/-- A pseudometric space `X` is *$L_1$-embeddable* if it admits an isometric embedding into
`MeasureTheory.Lp ℝ 1 μ` for some measurable space `Ω` and measure `μ : Measure Ω`. -/
def IsL1Embeddable (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (f : X → Lp ℝ 1 μ), Isometry f

/-- Definitional unfolding of `PaperLib.Metric.IsL1Embeddable`. -/
theorem isL1Embeddable_def (X : Type*) [PseudoMetricSpace X] :
    IsL1Embeddable X =
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (f : X → Lp ℝ 1 μ), Isometry f) := by
  rfl

/-- Logical characterization of `PaperLib.Metric.IsL1Embeddable`. -/
@[grind =]
theorem isL1Embeddable_iff {X : Type*} [PseudoMetricSpace X] :
    IsL1Embeddable X ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (f : X → Lp ℝ 1 μ), Isometry f :=
  Iff.rfl

/-- If `X` embeds isometrically into `PiLp 1 (fun _ : Fin m ↦ ℝ)`, then `X` embeds isometrically
into `Lp ℝ 1 Measure.count` on `Fin m`. -/
theorem exists_isometry_lp_count_of_isRectilinearEmbeddable {X : Type*} [PseudoMetricSpace X]
    {m : ℕ} (hm : IsRectilinearEmbeddable X m) :
    ∃ f : X → Lp ℝ 1 (Measure.count : Measure (Fin m)), Isometry f := by
  rw [isRectilinearEmbeddable_iff] at hm
  obtain ⟨g, hg⟩ := hm
  let toLpMap : X → Lp ℝ 1 (Measure.count : Measure (Fin m)) :=
    fun x ↦ MemLp.toLp (fun i ↦ (g x).ofLp i) MemLp.of_discrete
  refine ⟨toLpMap, isometry_iff_dist_eq.mpr fun x y ↦ ?_⟩
  rw [← hg.dist_eq x y, PiLp.dist_eq_of_L1, dist_eq_norm, Lp.norm_def]
  have hae : (↑↑(toLpMap x - toLpMap y) : Fin m → ℝ) =ᵐ[Measure.count]
      fun i ↦ (g x).ofLp i - (g y).ofLp i := by
    have hsub : (↑↑(toLpMap x - toLpMap y) : Fin m → ℝ) =ᵐ[Measure.count]
        (↑↑(toLpMap x) : Fin m → ℝ) - (↑↑(toLpMap y) : Fin m → ℝ) := Lp.coeFn_sub _ _
    have hx : (↑↑(toLpMap x) : Fin m → ℝ) =ᵐ[Measure.count] fun i ↦ (g x).ofLp i :=
      MemLp.coeFn_toLp _
    have hy : (↑↑(toLpMap y) : Fin m → ℝ) =ᵐ[Measure.count] fun i ↦ (g y).ofLp i :=
      MemLp.coeFn_toLp _
    filter_upwards [hsub, hx, hy] with i hi1 hi2 hi3
    simp only [Pi.sub_apply] at hi1
    rw [hi1, hi2, hi3]
  rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm
      (Measurable.aestronglyMeasurable (measurable_of_countable _)), lintegral_count]
  simp only [tsum_fintype, Real.eNorm_eq_ofReal_abs, ← Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)]

/-- Any pseudometric space embeddable into a finite-dimensional rectilinear space `ℝ^m_1` is
`L_1`-embeddable. -/
theorem IsRectilinearEmbeddable.isL1Embeddable {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    (hm : IsRectilinearEmbeddable X m) : IsL1Embeddable X := by
  obtain ⟨f, hf⟩ := exists_isometry_lp_count_of_isRectilinearEmbeddable hm
  exact ⟨Fin m, inferInstance, Measure.count, f, hf⟩

private lemma enorm_sub_eq_lintegral_ite (u v : ℝ) :
    ‖u - v‖ₑ = ∫⁻ t : ℝ, (if (u ≤ t ↔ v ≤ t) then (0 : ENNReal) else 1) ∂volume := by
  have hset : {t : ℝ | ¬ (u ≤ t ↔ v ≤ t)} =
      if u ≤ v then Set.Ico u v else Set.Ico v u := by
    ext t
    split_ifs with huv
    · simp only [Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · intro h
        by_cases hut : u ≤ t
        · exact ⟨hut, lt_of_not_ge fun hvt ↦ h ⟨fun _ ↦ hvt, fun _ ↦ hut⟩⟩
        · exact absurd ⟨fun h1 ↦ absurd h1 hut, fun h2 ↦ absurd (huv.trans h2) hut⟩ h
      · rintro ⟨hut, htv⟩ h
        exact absurd (h.1 hut) htv.not_ge
    · simp only [Set.mem_ofPred_eq, Set.mem_Ico]
      have hvu : v ≤ u := le_of_not_ge huv
      constructor
      · intro h
        by_cases hvt : v ≤ t
        · exact ⟨hvt, lt_of_not_ge fun hut ↦ h ⟨fun _ ↦ hvt, fun _ ↦ hut⟩⟩
        · exact absurd ⟨fun h1 ↦ absurd (hvu.trans h1) hvt, fun h2 ↦ absurd h2 hvt⟩ h
      · rintro ⟨hvt, htu⟩ h
        exact absurd (h.2 hvt) htu.not_ge
  have hind : (fun t : ℝ ↦ if (u ≤ t ↔ v ≤ t) then (0 : ENNReal) else 1) =
      ({t : ℝ | ¬ (u ≤ t ↔ v ≤ t)}).indicator (fun _ ↦ (1 : ENNReal)) := by
    ext t
    by_cases h : (u ≤ t ↔ v ≤ t) <;> simp [h]
  rw [hind, lintegral_indicator (by rw [hset]; split_ifs <;> exact measurableSet_Ico)]
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [hset]
  split_ifs with huv
  · rw [Real.volume_Ico, Real.eNorm_eq_ofReal_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr huv)]
  · have hvu : v ≤ u := le_of_not_ge huv
    rw [Real.volume_Ico, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr hvu)]

private lemma measurableSet_cutLevel_eq {X Ω : Type*} [Finite X] {mΩ : MeasurableSpace Ω}
    (g : X → Ω → ℝ) (hg : ∀ x : X, Measurable (g x)) (S : Set X) :
    MeasurableSet {p : Ω × ℝ | {x : X | g x p.1 ≤ p.2} = S} := by
  have heq : {p : Ω × ℝ | {x : X | g x p.1 ≤ p.2} = S} =
      (⋂ x ∈ S, {p : Ω × ℝ | g x p.1 ≤ p.2}) ∩
      (⋂ x ∈ Sᶜ, {p : Ω × ℝ | p.2 < g x p.1}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro h
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [← h] at hx; exact hx
      · rw [← h] at hx; exact lt_of_not_ge hx
    · rintro ⟨h1, h2⟩
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hle
        by_contra hx
        exact (h2 x hx).not_ge hle
      · intro hx
        exact h1 x hx
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.biInter (Set.to_countable S) fun x _ ↦ ?_
    exact measurableSet_le ((hg x).comp measurable_fst) measurable_snd
  · refine MeasurableSet.biInter (Set.to_countable Sᶜ) fun x _ ↦ ?_
    exact measurableSet_lt measurable_snd ((hg x).comp measurable_fst)

private lemma measurableSet_cutLevel_mem {X Ω : Type*} [Finite X] {mΩ : MeasurableSpace Ω}
    (g : X → Ω → ℝ) (hg : ∀ x : X, Measurable (g x)) (c : Cut X) :
    MeasurableSet {p : Ω × ℝ | ∃ S ∈ c, {x : X | g x p.1 ≤ p.2} = S} := by
  have hEc : {p : Ω × ℝ | ∃ S ∈ c, {x : X | g x p.1 ≤ p.2} = S} =
      {p : Ω × ℝ | {x : X | g x p.1 ≤ p.2} = c.sides.out.1} ∪
      {p : Ω × ℝ | {x : X | g x p.1 ≤ p.2} = (c.sides.out.1)ᶜ} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨S, hS, hEq⟩
      rcases c.eq_or_eq_compl_of_mem (Sym2.out_fst_mem c.sides) hS with rfl | rfl
      · exact Or.inl hEq
      · exact Or.inr hEq
    · rintro (hEq | hEq)
      · exact ⟨c.sides.out.1, Sym2.out_fst_mem c.sides, hEq⟩
      · exact ⟨(c.sides.out.1)ᶜ, c.compl_mem (Sym2.out_fst_mem c.sides), hEq⟩
  rw [hEc]
  exact (measurableSet_cutLevel_eq g hg _).union (measurableSet_cutLevel_eq g hg _)

private lemma lp_edist_eq_sum_cut_measure {X Ω : Type*} [PseudoMetricSpace X] [Fintype X]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (φ : X → Lp ℝ 1 μ) (hφ : Isometry φ)
    (E : Cut X → Set (Ω × ℝ))
    (hE_def : ∀ c, E c = {p : Ω × ℝ | ∃ S ∈ c, {x : X | (↑↑(φ x) : Ω → ℝ) p.1 ≤ p.2} = S})
    (hE_meas : ∀ c, MeasurableSet (E c))
    (hdisj : Pairwise (fun c₁ c₂ : Cut X ↦ Disjoint (E c₁) (E c₂))) (x y : X) :
    edist x y = ∑ c : Cut X, (μ.prod volume) (E c) * ENNReal.ofReal (c.cutDist x y) := by
  classical
  have hg_sm : ∀ z : X, StronglyMeasurable (↑↑(φ z) : Ω → ℝ) := fun z ↦
    (Lp.finStronglyMeasurable (φ z) one_ne_zero ENNReal.one_ne_top).stronglyMeasurable
  have hg_meas : ∀ z : X, Measurable (↑↑(φ z) : Ω → ℝ) := fun z ↦ (hg_sm z).measurable
  rw [← hφ.edist_eq x y, Lp.edist_def,
    eLpNorm_one_eq_lintegral_eNorm ((hg_sm x).sub (hg_sm y)).aestronglyMeasurable]
  simp_rw [Pi.sub_apply, enorm_sub_eq_lintegral_ite]
  let F : Ω × ℝ → ENNReal := fun p ↦
    if ((↑↑(φ x) : Ω → ℝ) p.1 ≤ p.2 ↔ (↑↑(φ y) : Ω → ℝ) p.1 ≤ p.2) then 0 else 1
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact MeasurableSet.iff (measurableSet_le ((hg_meas x).comp measurable_fst) measurable_snd)
      (measurableSet_le ((hg_meas y).comp measurable_fst) measurable_snd)
  rw [← lintegral_prod F hF_meas.aemeasurable]
  have hF_sum : ∀ p : Ω × ℝ, F p =
      ∑ c : Cut X, (E c).indicator (fun _ ↦ ENNReal.ofReal (c.cutDist x y)) p := by
    intro p
    let S : Set X := {z : X | (↑↑(φ z) : Ω → ℝ) p.1 ≤ p.2}
    by_cases hSne : S.Nonempty ∧ Sᶜ.Nonempty
    · let c₀ : Cut X := Cut.mk' S hSne.1 hSne.2
      have hp_c₀ : p ∈ E c₀ := (hE_def c₀).symm ▸ ⟨S, Cut.mem_mk'_iff.mpr (Or.inl rfl), rfl⟩
      rw [Finset.sum_eq_single c₀]
      · rw [Set.indicator_of_mem hp_c₀]
        dsimp only [F]
        rw [Cut.cutDist_mk']
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp [show (↑↑(φ x) : Ω → ℝ) p.1 ≤ p.2 from hx,
            show (↑↑(φ y) : Ω → ℝ) p.1 ≤ p.2 from hy, hx, hy]
        · simp [show (↑↑(φ x) : Ω → ℝ) p.1 ≤ p.2 from hx,
            show ¬ ((↑↑(φ y) : Ω → ℝ) p.1 ≤ p.2) from hy, hx, hy]
        · simp [show ¬ ((↑↑(φ x) : Ω → ℝ) p.1 ≤ p.2) from hx,
            show (↑↑(φ y) : Ω → ℝ) p.1 ≤ p.2 from hy, hx, hy]
        · simp [show ¬ ((↑↑(φ x) : Ω → ℝ) p.1 ≤ p.2) from hx,
            show ¬ ((↑↑(φ y) : Ω → ℝ) p.1 ≤ p.2) from hy, hx, hy]
      · intro c _ hne
        rw [Set.indicator_of_notMem]
        exact fun hpc ↦ (hdisj hne).notMem_of_mem_left hpc hp_c₀
      · intro hc₀; exact absurd (Finset.mem_univ c₀) hc₀
    · rw [Finset.sum_eq_zero]
      · dsimp only [F]
        rw [not_and_or] at hSne
        rcases hSne with hE | hU
        · rw [Set.not_nonempty_iff_eq_empty] at hE
          have hx_not : ¬ ((↑↑(φ x) : Ω → ℝ) p.1 ≤ p.2) :=
            fun h ↦ Set.eq_empty_iff_forall_notMem.mp hE x h
          have hy_not : ¬ ((↑↑(φ y) : Ω → ℝ) p.1 ≤ p.2) :=
            fun h ↦ Set.eq_empty_iff_forall_notMem.mp hE y h
          simp [hx_not, hy_not]
        · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hU
          have hx_mem : (↑↑(φ x) : Ω → ℝ) p.1 ≤ p.2 := show x ∈ S from hU.symm ▸ Set.mem_univ x
          have hy_mem : (↑↑(φ y) : Ω → ℝ) p.1 ≤ p.2 := show y ∈ S from hU.symm ▸ Set.mem_univ y
          simp [hx_mem, hy_mem]
      · intro c _
        rw [Set.indicator_of_notMem]
        intro hpc
        rw [hE_def] at hpc
        rcases hpc with ⟨T, hT, hEq⟩
        change S = T at hEq
        rw [hEq] at hSne
        exact hSne ⟨c.nonempty_of_mem_cut hT, c.nonempty_of_mem_cut (c.compl_mem hT)⟩
  simp_rw [hF_sum]
  rw [lintegral_finsetSum (Finset.univ : Finset (Cut X))
    (fun c _ ↦ measurable_const.indicator (hE_meas c))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [lintegral_indicator (hE_meas c), lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, mul_comm]

/-- If a finite pseudometric space `X` embeds isometrically into `MeasureTheory.Lp ℝ 1 μ` for
an arbitrary measure space `(Ω, μ)`, then its metric lies in the cut cone
(`PaperLib.Metric.InCutCone X`). -/
theorem inCutCone_of_isometry_lp {X : Type*} [PseudoMetricSpace X] [Finite X]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (φ : X → Lp ℝ 1 μ) (hφ : Isometry φ) : InCutCone X := by
  classical
  have := Fintype.ofFinite X
  have hg_meas : ∀ x : X, Measurable (↑↑(φ x) : Ω → ℝ) := fun x ↦
    (Lp.finStronglyMeasurable (φ x) one_ne_zero ENNReal.one_ne_top).stronglyMeasurable.measurable
  let E : Cut X → Set (Ω × ℝ) := fun c ↦
    {p : Ω × ℝ | ∃ S ∈ c, {x : X | (↑↑(φ x) : Ω → ℝ) p.1 ≤ p.2} = S}
  have hE_meas : ∀ c : Cut X, MeasurableSet (E c) :=
    fun c ↦ measurableSet_cutLevel_mem (fun x ↦ (↑↑(φ x) : Ω → ℝ)) hg_meas c
  have hdisj : Pairwise (fun c₁ c₂ : Cut X ↦ Disjoint (E c₁) (E c₂)) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro p ⟨S₁, hS₁, hEq₁⟩ ⟨S₂, hS₂, hEq₂⟩
    have hS : S₁ = S₂ := hEq₁.symm.trans hEq₂
    subst hS
    exact hne ((c₁.eq_mk'_of_mem hS₁).trans (c₂.eq_mk'_of_mem hS₂).symm)
  have hed : ∀ x y : X,
      edist x y = ∑ c : Cut X, (μ.prod volume) (E c) * ENNReal.ofReal (c.cutDist x y) :=
    lp_edist_eq_sum_cut_measure φ hφ E (fun _ ↦ rfl) hE_meas hdisj
  have hprod_fin : ∀ c : Cut X, (μ.prod volume) (E c) ≠ ⊤ := by
    intro c
    obtain ⟨x, hx⟩ := c.nonempty_of_mem_cut (Sym2.out_fst_mem c.sides)
    obtain ⟨y, hy⟩ := c.nonempty_of_mem_cut (c.compl_mem (Sym2.out_fst_mem c.sides))
    have hcd : c.cutDist x y = 1 := by
      rw [c.eq_mk'_of_mem (Sym2.out_fst_mem c.sides), Cut.cutDist_mk']
      have hy_not : y ∉ c.sides.out.1 := hy
      simp [hx, hy_not]
    have hle : (μ.prod volume) (E c) ≤ edist x y := by
      rw [hed x y]
      calc (μ.prod volume) (E c)
          = (μ.prod volume) (E c) * ENNReal.ofReal (c.cutDist x y) := by simp [hcd]
        _ ≤ ∑ c' : Cut X, (μ.prod volume) (E c') * ENNReal.ofReal (c'.cutDist x y) :=
          Finset.single_le_sum (f := fun c' : Cut X ↦
            (μ.prod volume) (E c') * ENNReal.ofReal (c'.cutDist x y))
            (fun _ _ ↦ bot_le) (Finset.mem_univ c)
    exact ne_top_of_le_ne_top (edist_ne_top x y) hle
  let w : Cut X → ℝ := fun c ↦ ((μ.prod volume) (E c)).toReal
  let C : Finset (Cut X) := Finset.univ.filter fun c ↦ 0 < w c
  rw [inCutCone_iff]
  refine ⟨C, w, hasCutDecomposition_iff.mpr
    ⟨fun c hc ↦ (Finset.mem_filter.mp hc).2, fun x y ↦ ?_⟩⟩
  rw [cutSumDist_def]
  have hdist : dist x y = ∑ c : Cut X, w c * c.cutDist x y := by
    have hed_eq := hed x y
    rw [edist_dist] at hed_eq
    have htoReal := congrArg ENNReal.toReal hed_eq
    rw [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_sum (fun c _ ↦
      ENNReal.mul_ne_top (hprod_fin c) ENNReal.ofReal_ne_top)] at htoReal
    rw [htoReal]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Cut.cutDist_nonneg c x y)]
  rw [hdist]
  refine (Finset.sum_subset (Finset.subset_univ C) fun c _ hc ↦ ?_).symm
  have hw0 : w c = 0 := by
    have hnot : ¬ 0 < w c := by simpa [C] using hc
    exact le_antisymm (le_of_not_gt hnot) ENNReal.toReal_nonneg
  simp [hw0]

/-- A finite pseudometric space embeds isometrically into an $L_1$-space if and only if its
metric lies in the cut cone (`PaperLib.Metric.InCutCone X`). -/
theorem isL1Embeddable_iff_inCutCone {X : Type*} [PseudoMetricSpace X] [Finite X] :
    IsL1Embeddable X ↔ InCutCone X := by
  constructor
  · rintro ⟨_, _, _, f, hf⟩
    exact inCutCone_of_isometry_lp f hf
  · intro h
    obtain ⟨m, hm⟩ := isRectilinearEmbeddable_iff_inCutCone.mpr h
    exact hm.isL1Embeddable

/-- A finite pseudometric space embeds isometrically into an $L_1$-space if and only if it embeds
isometrically into a finite-dimensional rectilinear space `ℝ^m_1`. -/
theorem isL1Embeddable_iff_exists_isRectilinearEmbeddable {X : Type*} [PseudoMetricSpace X]
    [Finite X] :
    IsL1Embeddable X ↔ ∃ m : ℕ, IsRectilinearEmbeddable X m :=
  isL1Embeddable_iff_inCutCone.trans isRectilinearEmbeddable_iff_inCutCone.symm

end LpEmbedding

end PaperLib.Metric
