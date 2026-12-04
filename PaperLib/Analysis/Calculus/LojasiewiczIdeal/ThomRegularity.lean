module

public import PaperLib.Analysis.Calculus.LojasiewiczIdeal.Basic
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Thom's Regularity Theorem for Łojasiewicz Ideals

This module defines smooth embedded submanifold points (`PaperLib.Manifold.IsSmoothPoint`) and the
smooth locus (`PaperLib.Manifold.smoothLocus`) of an arbitrary subset of a real manifold, proves
openness and locality of the smooth locus, establishes existence of non-flat points on
empty-interior zero loci of Łojasiewicz ideals, proves the graph pullback lemma and Thom's 1967
regularity theorem (openness and density of the smooth locus of the zero set of any Łojasiewicz
ideal in a finite-dimensional real normed space), and derives the topological obstruction to the
Łojasiewicz property together with the Cantor-set counterexample.

## Main definitions

* `PaperLib.Manifold.IsSmoothPoint`: points of a subset `Z` of a real manifold admitting an open
  neighborhood in which `Z` is a `C^r` embedded submanifold of some dimension `k`.
* `PaperLib.Manifold.smoothLocus`: the set of all `C^r` smooth points of `Z`.

## Main results

* `PaperLib.Manifold.isSmoothPoint_mono_regularity`,
  `PaperLib.Manifold.isSmoothPoint_inter_isOpen`, `PaperLib.Manifold.smoothLocus_inter_isOpen`,
  `PaperLib.Manifold.isOpen_smoothLocus`, `PaperLib.Manifold.isSmoothPoint_of_isOpen_mem`,
  `PaperLib.Manifold.isSmoothPoint_iff_exists_sliceChart`,
  `PaperLib.Manifold.isSmoothPoint_preimage_cle`, and
  `PaperLib.Manifold.isSmoothPoint_image_cle_iff`: openness, locality, slice-chart
  characterization, and continuous linear equivalence invariance of smooth points.
* `PaperLib.Ideal.exists_not_isInfinitelyFlatAt_of_hasLojasiewiczIneqOn` and
  `PaperLib.Ideal.IsLojasiewiczIdeal.exists_not_isInfinitelyFlatAt_of_interior_eq_empty`: on a
  proper real normed space, if `smoothZeroLocus I ∩ U₀` is nonempty and has empty interior, a
  Łojasiewicz witness cannot be flat at every point of `smoothZeroLocus I ∩ U₀`.
* `PaperLib.Ideal.IsLojasiewiczIdeal.map_compRightAlgHom_insertNth_graph` and
  `PaperLib.Manifold.isSmoothPoint_insertNth_graph`: pulling a Łojasiewicz ideal back to an open
  subset of a codimension-`1` coordinate hyperplane when its zero locus lies in a smooth graph,
  and lifting smooth points back to the graph.
* `PaperLib.Ideal.IsLojasiewiczIdeal.dense_isSmoothPoint`,
  `PaperLib.Ideal.isOpen_smoothLocus_smoothZeroLocus`,
  `PaperLib.Ideal.IsLojasiewiczIdeal.dense_smoothLocus`, and
  `PaperLib.Ideal.IsLojasiewiczIdeal.isOpen_and_dense_smoothLocus`: Thom's regularity theorem on
  any finite-dimensional real normed space.
* `PaperLib.Ideal.not_isLojasiewiczIdeal_of_smoothLocus_eq_empty`,
  `PaperLib.Manifold.isSmoothPoint_singleton`, `PaperLib.Manifold.smoothLocus_singleton`,
  `PaperLib.Manifold.isSmoothPoint_singleton_real`, `PaperLib.Manifold.smoothLocus_singleton_real`,
  `PaperLib.Manifold.smoothLocus_cantorSet_eq_empty`, and
  `PaperLib.Ideal.exists_not_isLojasiewiczIdeal_zeroLocus_cantorSet`: converse obstruction and
  singleton/Cantor-set witnesses on `ℝ`.

## References

* Jacek Bochnak, Michel Coste, and Marie-Françoise Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* Lars Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  DOI `10.1007/978-3-642-61497-2`.
* René Thom, *Ensembles et morphismes stratifiés*, Bulletin of the American Mathematical Society
  75 (1969), 240–284, DOI `10.1090/s0002-9904-1969-12138-5`.
* Stanisław Łojasiewicz, *Sur le problème de la division*, Studia Mathematica 18 (1959), 87–136,
  DOI `10.4064/sm-18-1-87-136`.
* Edward Bierstone and Pierre D. Milman, *Semianalytic and subanalytic sets*, Publications
  Mathématiques de l'IHÉS 67 (1988), 5–42, DOI `10.1007/bf02699126`.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace PaperLib

section SmoothPoint

namespace Manifold

section Defs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A point `x` of a subset `Z` of a charted real manifold `(M, I)` is a `C^r` **smooth point**
of `Z` if there exist `k : ℕ` and an open neighborhood `U` of `x` such that `Z ∩ U` is a
`k`-dimensional `C^r` embedded submanifold of `M`. -/
def IsSmoothPoint (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (Z : Set M) (x : M) : Prop :=
  x ∈ Z ∧ ∃ (k : ℕ) (U : Set M),
    IsOpen U ∧ x ∈ U ∧ _root_.Manifold.IsEmbeddedSubmanifold I r k (Z ∩ U)

/-- The `C^r` **smooth locus** of a subset `Z` of a charted real manifold `(M, I)`, consisting of
all `C^r` smooth points of `Z`. -/
def smoothLocus (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (Z : Set M) : Set M :=
  {x | IsSmoothPoint I r Z x}

/-- Definitional unfolding of `PaperLib.Manifold.IsSmoothPoint`. -/
theorem isSmoothPoint_def (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (Z : Set M) (x : M) :
    IsSmoothPoint I r Z x =
      (x ∈ Z ∧ ∃ (k : ℕ) (U : Set M),
        IsOpen U ∧ x ∈ U ∧ _root_.Manifold.IsEmbeddedSubmanifold I r k (Z ∩ U)) := by
  rfl

/-- Logical characterization of `PaperLib.Manifold.IsSmoothPoint`. -/
theorem isSmoothPoint_iff (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (Z : Set M) (x : M) :
    IsSmoothPoint I r Z x ↔
      x ∈ Z ∧ ∃ (k : ℕ) (U : Set M),
        IsOpen U ∧ x ∈ U ∧ _root_.Manifold.IsEmbeddedSubmanifold I r k (Z ∩ U) := by
  rfl

/-- Definitional unfolding of `PaperLib.Manifold.smoothLocus`. -/
theorem smoothLocus_def (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (Z : Set M) :
    smoothLocus I r Z = {x | IsSmoothPoint I r Z x} := by
  rfl

@[simp, grind =]
theorem mem_smoothLocus_iff (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (Z : Set M) {x : M} :
    x ∈ smoothLocus I r Z ↔ IsSmoothPoint I r Z x := by
  rfl

/-- The smooth locus of `Z` is contained in `Z`. -/
theorem smoothLocus_subset (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (Z : Set M) :
    smoothLocus I r Z ⊆ Z :=
  fun _ h ↦ h.1

/-- Every smooth point of `Z` belongs to `Z`. -/
theorem IsSmoothPoint.mem {I : ModelWithCorners ℝ E H} {r : ℕ∞ω} {Z : Set M} {x : M}
    (hx : IsSmoothPoint I r Z x) : x ∈ Z :=
  hx.1

@[simp]
theorem smoothLocus_empty (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) :
    smoothLocus I r (∅ : Set M) = ∅ :=
  Set.subset_empty_iff.mp (smoothLocus_subset I r ∅)

/-- Regularity monotonicity: a `C^r` smooth point of `Z` is also a `C^{r'}` smooth point for
every `r' ≤ r`. -/
theorem isSmoothPoint_mono_regularity {I : ModelWithCorners ℝ E H} {r r' : ℕ∞ω} (hrr' : r' ≤ r)
    {Z : Set M} {x : M} (hx : IsSmoothPoint I r Z x) :
    IsSmoothPoint I r' Z x := by
  obtain ⟨hxZ, k, U, hU, hxU, hsub⟩ := hx
  exact ⟨hxZ, k, U, hU, hxU, _root_.Manifold.isEmbeddedSubmanifold_mono_regularity hrr' hsub⟩

/-- Regularity monotonicity for the smooth locus. -/
theorem smoothLocus_mono_regularity (I : ModelWithCorners ℝ E H) {r r' : ℕ∞ω} (hrr' : r' ≤ r)
    (Z : Set M) :
    smoothLocus I r Z ⊆ smoothLocus I r' Z :=
  fun _ hx ↦ isSmoothPoint_mono_regularity hrr' hx

/-- Smoothness of a point is local: intersecting `Z` with an open set `U₀` restricts the smooth
points to those lying in `U₀`. -/
theorem isSmoothPoint_inter_isOpen (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) {Z U₀ : Set M}
    (hU₀ : IsOpen U₀) {x : M} :
    IsSmoothPoint I r (Z ∩ U₀) x ↔ IsSmoothPoint I r Z x ∧ x ∈ U₀ := by
  constructor
  · rintro ⟨⟨hxZ, hxU₀⟩, k, U, hU, hxU, hsub⟩
    refine ⟨⟨hxZ, k, U ∩ U₀, hU.inter hU₀, ⟨hxU, hxU₀⟩, ?_⟩, hxU₀⟩
    rwa [show Z ∩ (U ∩ U₀) = (Z ∩ U₀) ∩ U by ext z; simp only [Set.mem_inter_iff]; tauto]
  · rintro ⟨⟨hxZ, k, U, hU, hxU, hsub⟩, hxU₀⟩
    refine ⟨⟨hxZ, hxU₀⟩, k, U, hU, hxU, ?_⟩
    rw [show (Z ∩ U₀) ∩ U = (Z ∩ U) ∩ U₀ by ext z; simp only [Set.mem_inter_iff]; tauto]
    exact _root_.Manifold.isEmbeddedSubmanifold_inter_isOpen hsub hU₀

/-- The smooth locus of `Z ∩ U₀` for an open set `U₀` equals `(smoothLocus I r Z) ∩ U₀`. -/
theorem smoothLocus_inter_isOpen (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) {Z U₀ : Set M}
    (hU₀ : IsOpen U₀) :
    smoothLocus I r (Z ∩ U₀) = smoothLocus I r Z ∩ U₀ := by
  ext x; simp [isSmoothPoint_inter_isOpen I r hU₀]

/-- The smooth locus of any subset `Z ⊆ M` is open in the subspace topology of `Z`. -/
theorem isOpen_smoothLocus (I : ModelWithCorners ℝ E H) (r : ℕ∞ω) (Z : Set M) :
    IsOpen ((Subtype.val : Z → M) ⁻¹' smoothLocus I r Z) := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, hxZ⟩ hx
  obtain ⟨_, k, U, hU, hxU, hsub⟩ := (mem_smoothLocus_iff I r Z).mp hx
  refine ⟨(Subtype.val : Z → M) ⁻¹' U, ?_, hU.preimage continuous_subtype_val, hxU⟩
  rintro ⟨y, hyZ⟩ hyU
  exact ⟨hyZ, k, U, hU, hyU, hsub⟩

/-- Every point in an open subset `U ⊆ Z` of a finite-dimensional boundaryless `C^r` manifold is a
`C^r` smooth point of `Z`. -/
theorem isSmoothPoint_of_isOpen_mem {I : ModelWithCorners ℝ E H} {r : ℕ∞ω}
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I r M]
    {Z U : Set M} (hU : IsOpen U) (hUZ : U ⊆ Z) {x : M} (hxU : x ∈ U) :
    IsSmoothPoint I r Z x := by
  refine ⟨hUZ hxU, Module.finrank ℝ E, U, hU, hxU, ?_⟩
  rw [Set.inter_eq_right.mpr hUZ]
  exact _root_.Manifold.isEmbeddedSubmanifold_isOpen (I := I) (r := r) hU

/-- A point `x ∈ Z` admitting a `C^r` ambient slice chart into any finite-dimensional product
`F × G` with `finrank ℝ F + finrank ℝ G = finrank ℝ E` is a `C^r` smooth point of `Z`. -/
theorem isSmoothPoint_of_sliceChart {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {I : ModelWithCorners ℝ E H} {r : ℕ∞ω} {Z : Set M} {x : M} (hxZ : x ∈ Z)
    (hdim : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ E)
    {e : OpenPartialHomeomorph M (F × G)} (hxs : x ∈ e.source)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) Z)
    (he : ContMDiffOn I 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) I r e.symm e.target) :
    IsSmoothPoint I r Z x := by
  refine ⟨hxZ, Module.finrank ℝ F, e.source, e.open_source, hxs, ?_⟩
  refine _root_.Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := F) (G := G) rfl hdim
    fun y ⟨_, hys⟩ ↦ ?_
  refine ⟨e, hys, TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_, he, hesymm⟩
  rw [Set.mem_inter_iff, and_iff_left hz]
  exact hslice.mem_iff hz

/-- Single-chart characterization of `PaperLib.Manifold.IsSmoothPoint`: `x` is a `C^r` smooth point
of `Z` if and only if `x ∈ Z` and some `C^r` ambient slice chart around `x` flattens `Z` onto
`Set.univ ×ˢ {0}` in `(Fin k → ℝ) × (Fin (finrank ℝ E - k) → ℝ)`. -/
theorem isSmoothPoint_iff_exists_sliceChart (I : ModelWithCorners ℝ E H) (r : ℕ∞ω)
    (Z : Set M) (x : M) :
    IsSmoothPoint I r Z x ↔
      x ∈ Z ∧ ∃ k : ℕ, k ≤ Module.finrank ℝ E ∧
        ∃ e : OpenPartialHomeomorph M ((Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)),
          x ∈ e.source ∧
          TauCeti.IsSliceChart e
            (Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - k) → ℝ))) Z ∧
          ContMDiffOn I 𝓘(ℝ, (Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)) r e e.source ∧
          ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × (Fin (Module.finrank ℝ E - k) → ℝ)) I r
            e.symm e.target := by
  constructor
  · rintro ⟨hxZ, k, U, hU, hxU, hsub⟩
    obtain ⟨hk, hcharts⟩ := (_root_.Manifold.isEmbeddedSubmanifold_def I r k (Z ∩ U)).mp hsub
    obtain ⟨e, hxs, hslice, he, hesymm⟩ := hcharts x ⟨hxZ, hxU⟩
    refine ⟨hxZ, k, hk, e.restrOpen U hU, ⟨hxs, hxU⟩, hslice.of_inter hU, ?_, ?_⟩
    · exact he.mono (by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left)
    · refine hesymm.mono fun w hw ↦ ?_
      change w ∈ (e.restrOpen U hU).toPartialEquiv.target at hw
      rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
      exact hw.1
  · rintro ⟨hxZ, k, hk, e, hxs, hslice, he, hesymm⟩
    exact isSmoothPoint_of_sliceChart hxZ
      (by simp only [Module.finrank_fin_fun]; omega) hxs hslice he hesymm

end Defs

section CLETransfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pulling a subset back along a continuous linear equivalence preserves `C^r` smooth points. -/
theorem isSmoothPoint_preimage_cle (Φ : E ≃L[ℝ] F) {r : ℕ∞ω} {Z : Set F} {x : E}
    (hx : IsSmoothPoint 𝓘(ℝ, F) r Z (Φ x)) :
    IsSmoothPoint 𝓘(ℝ, E) r (Φ ⁻¹' Z) x := by
  obtain ⟨hxZ, k, hk, e, hxs, hslice, he, hesymm⟩ :=
    (isSmoothPoint_iff_exists_sliceChart 𝓘(ℝ, F) r Z (Φ x)).mp hx
  let e₀ : OpenPartialHomeomorph E F := Φ.toHomeomorph.toOpenPartialHomeomorph
  let e' : OpenPartialHomeomorph E ((Fin k → ℝ) × (Fin (Module.finrank ℝ F - k) → ℝ)) :=
    e₀.trans e
  have hdim : Module.finrank ℝ (Fin k → ℝ) +
      Module.finrank ℝ (Fin (Module.finrank ℝ F - k) → ℝ) = Module.finrank ℝ E := by
    simp only [Module.finrank_fin_fun, Nat.add_sub_of_le hk]
    exact Φ.toLinearEquiv.finrank_eq.symm
  have he'_src : e'.source = Φ ⁻¹' e.source := by
    rw [OpenPartialHomeomorph.trans_source]; ext z; simp [e₀]
  have he'_tgt : e'.target = e.target := by
    rw [OpenPartialHomeomorph.trans_target]; ext w; simp [e₀]
  refine isSmoothPoint_of_sliceChart (I := 𝓘(ℝ, E)) (hxZ : x ∈ Φ ⁻¹' Z) hdim
    (by rw [he'_src, Set.mem_preimage]; exact hxs) ?_ ?_ ?_
  · refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [he'_src, Set.mem_preimage] at hz
    change Φ z ∈ Z ↔ e (Φ z) ∈ Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ F - k) → ℝ))
    exact hslice.mem_iff hz
  · rw [contMDiffOn_iff_contDiffOn]
    have hfun : (⇑e' : E → _) = e ∘ Φ := rfl
    rw [hfun, he'_src]
    exact (contMDiffOn_iff_contDiffOn.mp he).comp Φ.contDiff.contDiffOn fun _ hz ↦ hz
  · rw [contMDiffOn_iff_contDiffOn]
    have hfun : (⇑e'.symm : _ → E) = Φ.symm ∘ e.symm := rfl
    rw [hfun, he'_tgt]
    exact Φ.symm.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp hesymm)

/-- Characterization of smooth points of a preimage under a continuous linear equivalence. -/
theorem isSmoothPoint_preimage_cle_iff (Φ : E ≃L[ℝ] F) (r : ℕ∞ω) (Z : Set F) (x : E) :
    IsSmoothPoint 𝓘(ℝ, E) r (Φ ⁻¹' Z) x ↔ IsSmoothPoint 𝓘(ℝ, F) r Z (Φ x) := by
  refine ⟨fun hx ↦ ?_, isSmoothPoint_preimage_cle Φ⟩
  have h := isSmoothPoint_preimage_cle Φ.symm (Z := Φ ⁻¹' Z) (x := Φ x)
    (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx)
  simpa only [Set.preimage_preimage, ContinuousLinearEquiv.apply_symm_apply,
    Set.preimage_id'] using h

/-- Characterization of smooth points of an image under a continuous linear equivalence. -/
theorem isSmoothPoint_image_cle_iff (Φ : E ≃L[ℝ] F) (r : ℕ∞ω) (Z : Set E) (y : F) :
    IsSmoothPoint 𝓘(ℝ, F) r (Φ '' Z) y ↔ IsSmoothPoint 𝓘(ℝ, E) r Z (Φ.symm y) := by
  have himg : (Φ '' Z) = Φ.symm ⁻¹' Z := Φ.toHomeomorph.image_eq_preimage_symm Z
  rw [himg]
  exact isSmoothPoint_preimage_cle_iff Φ.symm r Z y

end CLETransfer

end Manifold

end SmoothPoint

section NonFlatPoint

namespace Ideal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Non-flat points on empty-interior zero loci**: if `U₀ ≤ Ω` is an open subset on which
`smoothZeroLocus I ∩ U₀` is nonempty and has empty interior, and `g` satisfies the Łojasiewicz
inequality on `Ω` with respect to `smoothZeroLocus I`, then `ContMDiffMap.extendZero g` cannot be
flat at every point of `smoothZeroLocus I ∩ U₀`. -/
theorem exists_not_isInfinitelyFlatAt_of_hasLojasiewiczIneqOn {Ω U₀ : TopologicalSpace.Opens E}
    {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} (hU₀ : U₀ ≤ Ω)
    (hne : (smoothZeroLocus I ∩ (U₀ : Set E)).Nonempty)
    (hint : interior (smoothZeroLocus I ∩ (U₀ : Set E)) = ∅)
    {g : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯}
    (hg_loj : ContMDiffMap.HasLojasiewiczIneqOn Ω (ContMDiffMap.extendZero g)
      (smoothZeroLocus I)) :
    ∃ a ∈ smoothZeroLocus I ∩ (U₀ : Set E),
      ¬ ContDiff.IsInfinitelyFlatAt (ContMDiffMap.extendZero g) a := by
  obtain ⟨z₀, hz₀_mem, hz₀_U₀⟩ := hne
  obtain ⟨R, hR, hball_R⟩ := Metric.isOpen_iff.mp U₀.isOpen z₀ hz₀_U₀
  set r : ℝ := R / 4
  have hr : 0 < r := by positivity
  have hball_3r : Metric.closedBall z₀ (3 * r) ⊆ (U₀ : Set E) :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball_R
  have hy_exists : ∃ y ∈ Metric.ball z₀ r, y ∉ smoothZeroLocus I ∩ (U₀ : Set E) := by
    by_contra hsub
    push Not at hsub
    have hz₀_int : z₀ ∈ interior (smoothZeroLocus I ∩ (U₀ : Set E)) :=
      mem_interior.mpr ⟨Metric.ball z₀ r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    rw [hint] at hz₀_int
    exact hz₀_int
  obtain ⟨y, hy_ball, hy_not⟩ := hy_exists
  have hy_U₀ : y ∈ (U₀ : Set E) :=
    hball_3r (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy_ball).le.trans (by linarith)))
  have hy_notZ : y ∉ smoothZeroLocus I := fun h ↦ hy_not ⟨h, hy_U₀⟩
  set K₀ : Set E := smoothZeroLocus I ∩ Metric.closedBall z₀ (2 * r)
  have hK₀_compact : IsCompact K₀ :=
    isCompact_smoothZeroLocus_inter I (isCompact_closedBall z₀ (2 * r))
      ((Metric.closedBall_subset_closedBall (by linarith)).trans (hball_3r.trans hU₀))
  have hK₀_ne : K₀.Nonempty := ⟨z₀, hz₀_mem, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨a, ha_K₀, ha_min⟩ :=
    hK₀_compact.exists_isMinOn hK₀_ne (continuous_const.dist continuous_id).continuousOn
  have ha_Z : a ∈ smoothZeroLocus I := ha_K₀.1
  have ha_lt_r : dist y a < r :=
    (ha_min ⟨hz₀_mem, Metric.mem_closedBall_self (by positivity)⟩).trans_lt
      (Metric.mem_ball.mp hy_ball)
  have ha_dist_z₀ : dist a z₀ < 2 * r := calc
    dist a z₀ ≤ dist a y + dist y z₀ := dist_triangle a y z₀
    _ = dist y a + dist y z₀ := by rw [dist_comm a y]
    _ < r + r := add_lt_add ha_lt_r (Metric.mem_ball.mp hy_ball)
    _ = 2 * r := by ring
  have ha_U₀ : a ∈ (U₀ : Set E) :=
    hball_3r (Metric.mem_closedBall.mpr (ha_dist_z₀.le.trans (by linarith)))
  refine ⟨a, ⟨ha_Z, ha_U₀⟩, fun hflat ↦ ?_⟩
  set ρ : ℝ := dist y a
  have hρ_pos : 0 < ρ := dist_pos.mpr fun h ↦ hy_notZ (h ▸ ha_Z)
  have hdist_all : ∀ z ∈ smoothZeroLocus I, ρ ≤ dist y z := fun z hzZ ↦ by
    by_cases hz2r : z ∈ Metric.closedBall z₀ (2 * r)
    · exact ha_min ⟨hzZ, hz2r⟩
    · have hz_gt : 2 * r < dist z z₀ := lt_of_not_ge (Metric.mem_closedBall.not.mp hz2r)
      have htri : dist z z₀ ≤ dist y z + dist y z₀ := by
        simpa only [dist_comm y z] using dist_triangle z y z₀
      have hyz₀ : dist y z₀ < r := Metric.mem_ball.mp hy_ball
      linarith
  have hball_a_sub : Metric.closedBall a ρ ⊆ (Ω : Set E) := by
    refine fun z hz ↦ hU₀ (hball_3r (Metric.mem_closedBall.mpr ?_))
    have hza : dist z a ≤ ρ := Metric.mem_closedBall.mp hz
    linarith [dist_triangle z a z₀]
  have hZne : (smoothZeroLocus I).Nonempty := ⟨a, ha_Z⟩
  rw [ContMDiffMap.hasLojasiewiczIneqOn_iff_infDist _ _ hZne] at hg_loj
  obtain ⟨C, hC, ν, hν, hbound⟩ :=
    hg_loj (Metric.closedBall a ρ) (isCompact_closedBall a ρ) hball_a_sub
  obtain ⟨r', hr', _, hflat_bound⟩ :=
    ContDiffOn.exists_norm_le_mul_norm_sub_pow_of_isInfinitelyFlatAt
      Ω.isOpen (hU₀ ha_U₀) (ContMDiffMap.contDiffOn_extendZero g) hflat
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ν < N := exists_nat_gt ν
  obtain ⟨M, hM, hMbound⟩ := hflat_bound N
  set d : ℝ := (N : ℝ) - ν
  have hd : 0 < d := sub_pos.mpr hN
  set t : ℝ := min (1 : ℝ) (min (r' / ρ) ((C / (2 * M)) ^ d⁻¹ / ρ))
  have ht_pos : 0 < t := lt_min one_pos (lt_min (div_pos hr' hρ_pos)
    (div_pos (Real.rpow_pos_of_pos (by positivity) _) hρ_pos))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht_r' : t * ρ ≤ r' := (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) hρ_pos.le).trans_eq (div_mul_cancel₀ r' hρ_pos.ne')
  have ht_d : t * ρ ≤ (C / (2 * M)) ^ d⁻¹ := (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) hρ_pos.le).trans_eq
    (div_mul_cancel₀ _ hρ_pos.ne')
  set x : E := a + t • (y - a)
  have hx_norm : ‖x - a‖ = t * ρ := by
    rw [show x - a = t • (y - a) by simp [x], norm_smul, Real.norm_of_nonneg ht_pos.le,
      ← dist_eq_norm]
  have hx_ball_ρ : x ∈ Metric.closedBall a ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hx_norm]
    exact mul_le_of_le_one_left hρ_pos.le ht1
  have hx_ball_r' : x ∈ Metric.closedBall a r' := by
    rw [Metric.mem_closedBall, dist_eq_norm, hx_norm]; exact ht_r'
  have hx_infDist : t * ρ ≤ Metric.infDist x (smoothZeroLocus I) := by
    refine (Metric.le_infDist hZne).mpr fun z hzZ ↦ ?_
    have hyx : dist y x = (1 - t) * ρ := by
      have heq : y - x = (1 - t) • (y - a) := by dsimp [x]; rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), ← dist_eq_norm]
    linarith [dist_triangle y x z, hdist_all z hzZ]
  have h1 : C * (t * ρ) ^ ν ≤ |ContMDiffMap.extendZero g x| :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg ht_pos.le hρ_pos.le) hx_infDist hν)
      hC.le).trans (hbound x hx_ball_ρ)
  have h2 : |ContMDiffMap.extendZero g x| ≤ M * (t * ρ) ^ N := by
    simpa only [Real.norm_eq_abs, hx_norm] using hMbound x hx_ball_r'
  have hMt : M * (t * ρ) ^ d < C := by
    have hpow : (t * ρ) ^ d ≤ C / (2 * M) :=
      (Real.rpow_le_rpow (mul_nonneg ht_pos.le hρ_pos.le) ht_d hd.le).trans_eq
        (Real.rpow_inv_rpow (by positivity) hd.ne')
    calc M * (t * ρ) ^ d ≤ M * (C / (2 * M)) := mul_le_mul_of_nonneg_left hpow hM.le
      _ = C / 2 := by field_simp
      _ < C := half_lt_self hC
  have h3 : M * (t * ρ) ^ N < C * (t * ρ) ^ ν := by
    have htrν : 0 < (t * ρ) ^ ν := Real.rpow_pos_of_pos (mul_pos ht_pos hρ_pos) ν
    calc M * (t * ρ) ^ N
        = M * ((t * ρ) ^ d * (t * ρ) ^ ν) := by
          rw [← Real.rpow_natCast (t * ρ) N, ← Real.rpow_add (mul_pos ht_pos hρ_pos),
            sub_add_cancel]
      _ = (M * (t * ρ) ^ d) * (t * ρ) ^ ν := (mul_assoc _ _ _).symm
      _ < C * (t * ρ) ^ ν := mul_lt_mul_of_pos_right hMt htrν
  linarith

/-- If `I` is a Łojasiewicz ideal on `Ω` and `U₀ ≤ Ω` is an open set such that
`smoothZeroLocus I ∩ U₀` is nonempty and has empty interior, then some Łojasiewicz witness `g ∈ I`
is not flat at some point `a ∈ smoothZeroLocus I ∩ U₀`. -/
theorem IsLojasiewiczIdeal.exists_not_isInfinitelyFlatAt_of_interior_eq_empty
    {Ω U₀ : TopologicalSpace.Opens E} {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯}
    (hI : IsLojasiewiczIdeal I) (hU₀ : U₀ ≤ Ω)
    (hne : (smoothZeroLocus I ∩ (U₀ : Set E)).Nonempty)
    (hint : interior (smoothZeroLocus I ∩ (U₀ : Set E)) = ∅) :
    ∃ g ∈ I, ∃ a ∈ smoothZeroLocus I ∩ (U₀ : Set E),
      ¬ ContDiff.IsInfinitelyFlatAt (ContMDiffMap.extendZero g) a := by
  obtain ⟨_, g, hg_mem, hg_loj⟩ := (isLojasiewiczIdeal_iff I).mp hI
  obtain ⟨a, ha_mem, ha_notflat⟩ :=
    exists_not_isInfinitelyFlatAt_of_hasLojasiewiczIneqOn hU₀ hne hint hg_loj
  exact ⟨g, hg_mem, a, ha_mem, ha_notflat⟩

end Ideal

end NonFlatPoint

section PullbackHelpers

private theorem ideal_map_compRightAlgHom_fg_and_zeroLocus {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : TopologicalSpace.Opens E} {W : TopologicalSpace.Opens F}
    (Ψ : C^∞⟮𝓘(ℝ, F), W; 𝓘(ℝ, E), Ω⟯)
    {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} (hI : I.FG) :
    let J := I.map (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ Ψ).toRingHom
    J.FG ∧ Ideal.smoothZeroLocus J =
      {u : F | ∃ hu : u ∈ W, (Ψ ⟨u, hu⟩ : E) ∈ Ideal.smoothZeroLocus I} := by
  classical
  intro J
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS⟩ := hI
    refine ⟨S.image (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ Ψ).toRingHom, ?_⟩
    rw [Finset.coe_image, ← _root_.Ideal.map_span, hS]
  · ext u
    rw [Ideal.mem_smoothZeroLocus_iff]
    constructor
    · rintro ⟨hu, hJu⟩
      refine ⟨hu, (Ideal.mem_smoothZeroLocus_iff I).mpr ⟨(Ψ ⟨u, hu⟩).2, fun f hf ↦ ?_⟩⟩
      have h := hJu (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ Ψ f)
        (_root_.Ideal.mem_map_of_mem _ hf)
      rw [_root_.ContMDiffMap.compRightAlgHom_apply, _root_.ContMDiffMap.comp_apply] at h
      exact h
    · rintro ⟨hu, hIu⟩
      obtain ⟨_, hI_at⟩ := (Ideal.mem_smoothZeroLocus_iff I).mp hIu
      refine ⟨hu, fun f hf ↦ ?_⟩
      change f ∈ _root_.Ideal.map (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ Ψ).toRingHom I at hf
      rw [_root_.Ideal.map] at hf
      induction hf using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨f₀, hf₀, rfl⟩
        change (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ Ψ f₀) ⟨u, hu⟩ = 0
        rw [_root_.ContMDiffMap.compRightAlgHom_apply, _root_.ContMDiffMap.comp_apply]
        exact hI_at f₀ hf₀
      | zero => rfl
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]

private theorem hasLojasiewiczIneqOn_compRightAlgHom {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : TopologicalSpace.Opens E} {W : TopologicalSpace.Opens F}
    (Ψ : C^∞⟮𝓘(ℝ, F), W; 𝓘(ℝ, E), Ω⟯)
    {g : C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} {X : Set E} {Y : Set F}
    (hg_loj : ContMDiffMap.HasLojasiewiczIneqOn Ω (ContMDiffMap.extendZero g) X)
    {M : ℝ} (hM_pos : 0 < M)
    (hdist : ∀ u (hu : u ∈ W), (ENNReal.ofReal M)⁻¹ * Metric.infEDist u Y ≤
      Metric.infEDist (Ψ ⟨u, hu⟩ : E) X) :
    ContMDiffMap.HasLojasiewiczIneqOn W
      (ContMDiffMap.extendZero (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ Ψ g)) Y := by
  rw [ContMDiffMap.hasLojasiewiczIneqOn_iff]
  intro K hK hKW
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨1, one_pos, 0, le_rfl, fun _ h ↦ h.elim⟩
  have hK_W : IsCompact ((Subtype.val : W → F) ⁻¹' K) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hK
    ext u
    exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hu ↦ ⟨⟨u, hKW hu⟩, hu, rfl⟩⟩
  let K' : Set E := (fun w : W ↦ (Ψ w : E)) '' ((Subtype.val : W → F) ⁻¹' K)
  have hK'_compact : IsCompact K' :=
    hK_W.image (continuous_subtype_val.comp Ψ.contMDiff.continuous)
  have hK'_sub : K' ⊆ (Ω : Set E) := by rintro _ ⟨w, _, rfl⟩; exact (Ψ w).2
  obtain ⟨C, hC, ν, hν, hbound⟩ :=
    (ContMDiffMap.hasLojasiewiczIneqOn_iff _ _ _).mp hg_loj K' hK'_compact hK'_sub
  refine ⟨C / M ^ ν, div_pos hC (Real.rpow_pos_of_pos hM_pos _), ν, hν, fun u huK ↦ ?_⟩
  have huW : u ∈ W := hKW huK
  have hpow : ((ENNReal.ofReal M)⁻¹ * Metric.infEDist u Y) ^ ν ≤
      Metric.infEDist (Ψ ⟨u, huW⟩ : E) X ^ ν :=
    ENNReal.rpow_le_rpow (hdist u huW) hν
  have hcoeff : ENNReal.ofReal (C / M ^ ν) = ENNReal.ofReal C * ((ENNReal.ofReal M)⁻¹) ^ ν := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_inv_of_pos
      (Real.rpow_pos_of_pos hM_pos _), ← ENNReal.ofReal_rpow_of_pos hM_pos, ENNReal.inv_rpow]
  have hext_eq : ContMDiffMap.extendZero (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ Ψ g) u =
      ContMDiffMap.extendZero g (Ψ ⟨u, huW⟩ : E) := by
    rw [ContMDiffMap.extendZero_of_mem _ huW, ContMDiffMap.extendZero_of_mem _ (Ψ ⟨u, huW⟩).2]
    simp [_root_.ContMDiffMap.compRightAlgHom_apply]
  rw [hext_eq, hcoeff]
  calc ENNReal.ofReal C * ((ENNReal.ofReal M)⁻¹) ^ ν * Metric.infEDist u Y ^ ν
      = ENNReal.ofReal C * (((ENNReal.ofReal M)⁻¹) ^ ν * Metric.infEDist u Y ^ ν) :=
        mul_assoc _ _ _
    _ = ENNReal.ofReal C * ((ENNReal.ofReal M)⁻¹ * Metric.infEDist u Y) ^ ν := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hν]
    _ ≤ ENNReal.ofReal C * Metric.infEDist (Ψ ⟨u, huW⟩ : E) X ^ ν := by gcongr
    _ ≤ ENNReal.ofReal |ContMDiffMap.extendZero g (Ψ ⟨u, huW⟩ : E)| :=
        hbound _ ⟨⟨u, huW⟩, huK, rfl⟩

end PullbackHelpers

section GraphPullback

private noncomputable def coordDropCLM (n : ℕ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (i.removeNth x)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _)

@[simp]
private theorem coordDropCLM_apply (n : ℕ) (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) :
    coordDropCLM n i x j = x (i.succAbove j) :=
  rfl

private theorem norm_coordDropCLM_le (n : ℕ) (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖coordDropCLM n i x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
  exact le_add_of_nonneg_left (sq_nonneg _)

private noncomputable def coordInsertCLE (n : ℕ) (i : Fin (n + 1)) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (i.insertNth p.2 p.1)
  invFun x := (coordDropCLM n i x, x i)
  left_inv p := by ext <;> simp [coordDropCLM]
  right_inv x := by ext; simp [coordDropCLM]
  map_add' _ _ := by ext j; cases j using Fin.succAboveCases i <;> simp
  map_smul' _ _ := by ext j; cases j using Fin.succAboveCases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    cases j using Fin.succAboveCases i
    · simp [continuous_snd]
    · simp only [Fin.insertNth_apply_succAbove]
      exact (PiLp.continuous_apply 2 _ _).comp continuous_fst
  continuous_invFun := (coordDropCLM n i).continuous.prodMk (PiLp.continuous_apply 2 _ i)

@[simp]
private theorem coordInsertCLE_apply_same (n : ℕ) (i : Fin (n + 1))
    (u : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    coordInsertCLE n i (u, s) i = s := by
  simp [coordInsertCLE]

@[simp]
private theorem coordDropCLM_coordInsertCLE (n : ℕ) (i : Fin (n + 1))
    (u : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    coordDropCLM n i (coordInsertCLE n i (u, s)) = u := by
  ext; simp [coordInsertCLE, coordDropCLM]

@[simp]
private theorem coordInsertCLE_coordDropCLM (n : ℕ) (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    coordInsertCLE n i (coordDropCLM n i x, x i) = x :=
  (coordInsertCLE n i).right_inv x

@[simp]
private theorem coordInsertCLE_zero_one (n : ℕ) (i : Fin (n + 1)) :
    coordInsertCLE n i (0, 1) = EuclideanSpace.single i (1 : ℝ) := by
  ext j; cases j using Fin.succAboveCases i <;> simp [coordInsertCLE]

/-- **Graph pullback of Łojasiewicz ideals**: if a Łojasiewicz ideal `I` on an open set
`U ⊆ ℝ^{n+1}` has `smoothZeroLocus I` contained in the graph of a smooth map `φ : W → ℝ` over an
open set `W ⊆ ℝ^n` along coordinate `i`, then pulling `I` back along the graph map `Γ` yields a
Łojasiewicz ideal on `W` whose zero locus is the coordinate projection of `smoothZeroLocus I`. -/
theorem Ideal.IsLojasiewiczIdeal.map_compRightAlgHom_insertNth_graph {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (i : Fin (n + 1)) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (Γ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), W; 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), U⟯)
    (hΓ_eq : ∀ u : W,
      (Γ u : EuclideanSpace ℝ (Fin (n + 1))) = WithLp.toLp 2 (i.insertNth (φ u.1) u.1))
    {I : _root_.Ideal C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), U; 𝓘(ℝ, ℝ), ℝ⟯}
    (hI : Ideal.IsLojasiewiczIdeal I)
    (hZ : Ideal.smoothZeroLocus I ⊆
      Set.range fun u : W ↦ (Γ u : EuclideanSpace ℝ (Fin (n + 1)))) :
    let J := I.map (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ Γ).toRingHom
    Ideal.IsLojasiewiczIdeal J ∧
      Ideal.smoothZeroLocus J =
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ WithLp.toLp 2 (i.removeNth x)) ''
          Ideal.smoothZeroLocus I := by
  intro J
  obtain ⟨hI_fg, g, hg_mem, hg_loj⟩ := (Ideal.isLojasiewiczIdeal_iff I).mp hI
  obtain ⟨hJ_fg, hJ_zero⟩ := ideal_map_compRightAlgHom_fg_and_zeroLocus Γ hI_fg
  have hJ_proj : Ideal.smoothZeroLocus J =
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ WithLp.toLp 2 (i.removeNth x)) ''
        Ideal.smoothZeroLocus I := by
    ext u
    rw [hJ_zero]
    constructor
    · rintro ⟨hu, hIu⟩
      refine ⟨Γ ⟨u, hu⟩, hIu, ?_⟩
      change coordDropCLM n i (Γ ⟨u, hu⟩ : EuclideanSpace ℝ (Fin (n + 1))) = u
      rw [hΓ_eq ⟨u, hu⟩]; exact coordDropCLM_coordInsertCLE n i u (φ u)
    · rintro ⟨x, hxI, rfl⟩
      obtain ⟨⟨v, hv⟩, hΓv⟩ := hZ hxI
      dsimp only at hΓv
      have hv_eq : coordDropCLM n i x = v := by
        rw [← hΓv, hΓ_eq ⟨v, hv⟩]; exact coordDropCLM_coordInsertCLE n i v (φ v)
      have hv_mem : coordDropCLM n i x ∈ W := hv_eq ▸ hv
      refine ⟨hv_mem, ?_⟩
      have hΓ_back : (Γ ⟨coordDropCLM n i x, hv_mem⟩ : EuclideanSpace ℝ (Fin (n + 1))) = x := by
        rw [show (⟨coordDropCLM n i x, hv_mem⟩ : W) = ⟨v, hv⟩ from Subtype.ext hv_eq, hΓv]
      change (Γ ⟨coordDropCLM n i x, hv_mem⟩ : EuclideanSpace ℝ (Fin (n + 1))) ∈
        Ideal.smoothZeroLocus I
      rwa [hΓ_back]
  refine ⟨(Ideal.isLojasiewiczIdeal_iff J).mpr
    ⟨hJ_fg, _root_.ContMDiffMap.compRightAlgHom ℝ ℝ Γ g, _root_.Ideal.mem_map_of_mem _ hg_mem, ?_⟩,
    hJ_proj⟩
  refine hasLojasiewiczIneqOn_compRightAlgHom Γ hg_loj one_pos fun u huW ↦ ?_
  rw [ENNReal.ofReal_one, inv_one, one_mul]
  refine Metric.le_infEDist.mpr fun z hzI ↦ ?_
  have hzJ : coordDropCLM n i z ∈ Ideal.smoothZeroLocus J := by rw [hJ_proj]; exact ⟨z, hzI, rfl⟩
  refine (Metric.infEDist_le_edist_of_mem hzJ).trans ?_
  have hu_drop : u = coordDropCLM n i (Γ ⟨u, huW⟩ : EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [hΓ_eq ⟨u, huW⟩]; exact (coordDropCLM_coordInsertCLE n i u (φ u)).symm
  calc edist u (coordDropCLM n i z)
      = edist (coordDropCLM n i (Γ ⟨u, huW⟩ : EuclideanSpace ℝ (Fin (n + 1))))
          (coordDropCLM n i z) := congrArg (edist · _) hu_drop
    _ = ENNReal.ofReal ‖coordDropCLM n i ((Γ ⟨u, huW⟩ : _) - z)‖ := by
        rw [edist_dist, dist_eq_norm, map_sub]
    _ ≤ ENNReal.ofReal ‖(Γ ⟨u, huW⟩ : _) - z‖ :=
        ENNReal.ofReal_le_ofReal (norm_coordDropCLM_le n i _)
    _ = edist (Γ ⟨u, huW⟩ : EuclideanSpace ℝ (Fin (n + 1))) z := by rw [edist_dist, dist_eq_norm]

private noncomputable def graphShearHomeomorph {n : ℕ}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (i : Fin (n + 1))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ W) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin n) × ℝ) where
  toFun x := (coordDropCLM n i x, x i - φ (coordDropCLM n i x))
  invFun p := coordInsertCLE n i (p.1, p.2 + φ p.1)
  source := (coordDropCLM n i) ⁻¹' (W : Set (EuclideanSpace ℝ (Fin n)))
  target := (W : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.univ
  map_source' _ hx := ⟨hx, Set.mem_univ _⟩
  map_target' p hp := by
    change coordDropCLM n i (coordInsertCLE n i (p.1, p.2 + φ p.1)) ∈ W
    rw [coordDropCLM_coordInsertCLE]; exact hp.1
  left_inv' x _ := by
    change coordInsertCLE n i (coordDropCLM n i x,
      (x i - φ (coordDropCLM n i x)) + φ (coordDropCLM n i x)) = x
    rw [sub_add_cancel]; exact coordInsertCLE_coordDropCLM n i x
  right_inv' p _ := by
    ext
    · change (coordDropCLM n i (coordInsertCLE n i (p.1, p.2 + φ p.1))) _ = p.1 _
      rw [coordDropCLM_coordInsertCLE]
    · change coordInsertCLE n i (p.1, p.2 + φ p.1) i -
        φ (coordDropCLM n i (coordInsertCLE n i (p.1, p.2 + φ p.1))) = p.2
      rw [coordInsertCLE_apply_same, coordDropCLM_coordInsertCLE, add_sub_cancel_right]
  open_source := W.isOpen.preimage (coordDropCLM n i).continuous
  open_target := W.isOpen.prod isOpen_univ
  continuousOn_toFun :=
    (coordDropCLM n i).continuous.continuousOn.prodMk
      ((PiLp.continuous_apply 2 _ i).continuousOn.sub
        (hφ.comp (coordDropCLM n i).continuous.continuousOn fun _ hx ↦ hx))
  continuousOn_invFun :=
    (coordInsertCLE n i).continuous.continuousOn.comp
      (continuous_fst.continuousOn.prodMk
        (continuous_snd.continuousOn.add
          (hφ.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)))
      (Set.mapsTo_univ _ _)

/-- **Lifting smooth points from a smooth graph**: if `Z ⊆ ℝ^{n+1}` is contained in the graph of a
`C^r` function `φ` over an open set `W ⊆ ℝ^n` along coordinate `i`, then every `C^r` smooth point
`u₁` of `W ∩ Γ ⁻¹' Z` lifts to a `C^r` smooth point `Γ u₁` of `Z`. -/
theorem Manifold.isSmoothPoint_insertNth_graph {n : ℕ} {r : ℕ∞ω}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (i : Fin (n + 1))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : _root_.ContDiffOn ℝ r φ W)
    {Z : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hZ : Z ⊆
      (fun u ↦ WithLp.toLp 2 (i.insertNth (φ u) u)) '' (W : Set (EuclideanSpace ℝ (Fin n))))
    {u₁ : EuclideanSpace ℝ (Fin n)}
    (hu₁ : Manifold.IsSmoothPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
      ((W : Set (EuclideanSpace ℝ (Fin n))) ∩
        (fun u ↦ WithLp.toLp 2 (i.insertNth (φ u) u)) ⁻¹' Z) u₁) :
    Manifold.IsSmoothPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) r Z
      (WithLp.toLp 2 (i.insertNth (φ u₁) u₁)) := by
  let Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u ↦ WithLp.toLp 2 (i.insertNth (φ u) u)
  let Z' : Set (EuclideanSpace ℝ (Fin n)) := (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Γ ⁻¹' Z
  obtain ⟨hu₁Z', k, hk, e, hu₁_src, hslice, he, hesymm⟩ :=
    (Manifold.isSmoothPoint_iff_exists_sliceChart 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r Z' u₁).mp hu₁
  have hk' : k ≤ n := by simpa only [finrank_euclideanSpace_fin] using hk
  let Φ_shear := graphShearHomeomorph (W := W) i hφ.continuousOn
  let A : (((Fin k → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - k) → ℝ)) × ℝ)
      ≃L[ℝ]
      ((Fin k → ℝ) × ((Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - k) → ℝ) × ℝ)) :=
    ContinuousLinearEquiv.prodAssoc ℝ (Fin k → ℝ)
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - k) → ℝ) ℝ
  let e_prod := e.prod (OpenPartialHomeomorph.refl ℝ)
  let e' := (Φ_shear.trans e_prod).transHomeomorph A.toHomeomorph
  have hΓ_eq : ∀ u, Γ u = coordInsertCLE n i (u, φ u) := fun _ ↦ rfl
  have hΓu₁_src : Γ u₁ ∈ e'.source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.prod_source]
    refine ⟨?_, ?_, Set.mem_univ _⟩
    · change coordDropCLM n i (Γ u₁) ∈ W
      rw [hΓ_eq, coordDropCLM_coordInsertCLE]; exact hu₁Z'.1
    · change coordDropCLM n i (Γ u₁) ∈ e.source
      rw [hΓ_eq, coordDropCLM_coordInsertCLE]; exact hu₁_src
  have hdim : Module.finrank ℝ (Fin k → ℝ) +
      Module.finrank ℝ ((Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - k) → ℝ) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin,
      Module.finrank_self]
    omega
  have hslice' : TauCeti.IsSliceChart e' (Set.univ ×ˢ ({0} : Set _)) Z := by
    refine TauCeti.isSliceChart_iff.2 fun x hx ↦ ?_
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.prod_source] at hx
    rcases hx with ⟨hxW, hx_e, _⟩
    have hxW' : coordDropCLM n i x ∈ W := hxW
    have hx_e' : coordDropCLM n i x ∈ e.source := hx_e
    have he'_val : (e' x).2 = ((e (coordDropCLM n i x)).2, x i - φ (coordDropCLM n i x)) := rfl
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, he'_val,
      Prod.mk_eq_zero, sub_eq_zero]
    constructor
    · intro hxZ
      obtain ⟨v, _, hv_eq⟩ := hZ hxZ
      have hv_drop : coordDropCLM n i x = v := by
        dsimp only at hv_eq; rw [← hv_eq]; exact coordDropCLM_coordInsertCLE n i v (φ v)
      have hx_eq_Γ : x = Γ (coordDropCLM n i x) := by rw [hv_drop]; exact hv_eq.symm
      refine ⟨?_, ?_⟩
      · have hdrop_Z' : coordDropCLM n i x ∈ Z' :=
          ⟨hxW', show Γ (coordDropCLM n i x) ∈ Z from hx_eq_Γ ▸ hxZ⟩
        simpa only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] using
          (hslice.mem_iff hx_e').mp hdrop_Z'
      · conv_lhs => rw [hx_eq_Γ, hΓ_eq, coordInsertCLE_apply_same]
    · rintro ⟨he_zero, hxi⟩
      have hdrop_Z' : coordDropCLM n i x ∈ Z' := (hslice.mem_iff hx_e').mpr (by simp [he_zero])
      have hx_eq_Γ : x = Γ (coordDropCLM n i x) := by
        conv_lhs => rw [← coordInsertCLE_coordDropCLM n i x, hxi]
        rfl
      rw [hx_eq_Γ]; exact hdrop_Z'.2
  let T := (Fin k → ℝ) × ((Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - k) → ℝ) × ℝ)
  have he'_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, T) r e' e'.source := by
    rw [contMDiffOn_iff_contDiffOn]
    have hΦ_cd : _root_.ContDiffOn ℝ r Φ_shear Φ_shear.source := by
      change _root_.ContDiffOn ℝ r
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (coordDropCLM n i x, x i - φ (coordDropCLM n i x))) Φ_shear.source
      exact (coordDropCLM n i).contDiff.contDiffOn.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) i :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff.contDiffOn.sub
          (hφ.comp (coordDropCLM n i).contDiff.contDiffOn fun _ hx ↦ hx))
    have he_prod_cd : _root_.ContDiffOn ℝ r e_prod e_prod.source := by
      rw [OpenPartialHomeomorph.prod_source]
      exact (contMDiffOn_iff_contDiffOn.mp he).prodMap contDiffOn_id
    have htrans_cd :
        _root_.ContDiffOn ℝ r (Φ_shear.trans e_prod) (Φ_shear.trans e_prod).source :=
      he_prod_cd.comp
        (hΦ_cd.mono (by rw [OpenPartialHomeomorph.trans_source]; exact inter_subset_left))
        fun _ hx ↦ by rw [OpenPartialHomeomorph.trans_source] at hx; exact hx.2
    have hfun : (⇑e' : EuclideanSpace ℝ (Fin (n + 1)) → _) = A ∘ (Φ_shear.trans e_prod) := rfl
    rw [hfun, OpenPartialHomeomorph.transHomeomorph_source]
    exact A.contDiff.comp_contDiffOn htrans_cd
  have he'_symm_cd : ContMDiffOn 𝓘(ℝ, T) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) r
      e'.symm e'.target := by
    rw [contMDiffOn_iff_contDiffOn]
    have hΦ_symm_cd : _root_.ContDiffOn ℝ r Φ_shear.symm Φ_shear.target :=
      (coordInsertCLE n i).contDiff.contDiffOn.comp
        (contDiffOn_fst.prodMk (contDiffOn_snd.add
          (hφ.comp contDiffOn_fst fun _ hp ↦ hp.1)))
        (Set.mapsTo_univ _ _)
    have he_prod_symm_cd : _root_.ContDiffOn ℝ r e_prod.symm e_prod.target := by
      rw [OpenPartialHomeomorph.prod_target]
      exact (contMDiffOn_iff_contDiffOn.mp hesymm).prodMap contDiffOn_id
    have hfun : (⇑e'.symm : T → EuclideanSpace ℝ (Fin (n + 1))) =
        Φ_shear.symm ∘ e_prod.symm ∘ A.symm := rfl
    rw [hfun]
    have h1 : _root_.ContDiffOn ℝ r (e_prod.symm ∘ A.symm) e'.target :=
      he_prod_symm_cd.comp A.symm.contDiff.contDiffOn fun _ hy ↦ by
        rw [OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.trans_target] at hy
        exact hy.1
    exact hΦ_symm_cd.comp h1 fun _ hy ↦ by
      rw [OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.trans_target] at hy
      exact hy.2
  change Manifold.IsSmoothPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) r Z (Γ u₁)
  exact Manifold.isSmoothPoint_of_sliceChart (hu₁Z'.2 : Γ u₁ ∈ Z) hdim hΓu₁_src hslice'
    he'_cd he'_symm_cd

end GraphPullback

section ThomRegularity

private lemma exists_multilinear_apply_single_ne_zero {d : ℕ} :
    ∀ (k : ℕ) (M : (EuclideanSpace ℝ (Fin d)) [×k]→L[ℝ] ℝ), M ≠ 0 →
      ∃ u : Fin k → Fin d, M (fun j ↦ EuclideanSpace.single (u j) (1 : ℝ)) ≠ 0
  | 0, M, hM => by
    refine ⟨Fin.elim0, fun h ↦ hM ?_⟩
    ext v
    have hv : v = fun j ↦ EuclideanSpace.single (Fin.elim0 j) (1 : ℝ) := by
      ext j; exact Fin.elim0 j
    rw [hv]; exact h.trans (zero_apply _).symm
  | k + 1, M, hM => by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ((EuclideanSpace ℝ (Fin d)) [×k]→L[ℝ] ℝ) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ M
    have hL : L ≠ 0 := by
      intro h0
      apply hM
      ext v
      have hv := congrArg (fun f ↦ f (v 0) (Fin.tail v)) h0
      simp only [zero_apply, L, continuousMultilinearCurryLeftEquiv_apply] at hv
      simpa only [Fin.cons_self_tail, zero_apply] using hv
    have hx_exists : ∃ x : EuclideanSpace ℝ (Fin d), L x ≠ 0 := by
      by_contra h; push Not at h; exact hL (ContinuousLinearMap.ext h)
    obtain ⟨x, hx⟩ := hx_exists
    have hx_sum : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hi_exists : ∃ i : Fin d, L (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
      by_contra h; push Not at h; apply hx
      rw [hx_sum, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, h i, smul_zero]
    obtain ⟨i₀, hi₀⟩ := hi_exists
    obtain ⟨u', hu'⟩ := exists_multilinear_apply_single_ne_zero k _ hi₀
    let u : Fin (k + 1) → Fin d := Fin.cons (α := fun _ ↦ Fin d) i₀ u'
    refine ⟨u, ?_⟩
    let v : Fin (k + 1) → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ EuclideanSpace.single (u j) (1 : ℝ)
    intro h0
    apply hu'
    have h_eq : L (v 0) (Fin.tail v) = M v := by
      change (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ M) (v 0) (Fin.tail v) = M v
      rw [continuousMultilinearCurryLeftEquiv_apply, Fin.cons_self_tail]
    have hv0 : v 0 = EuclideanSpace.single i₀ (1 : ℝ) := rfl
    have hvtail : Fin.tail v = fun j ↦ EuclideanSpace.single (u' j) (1 : ℝ) := rfl
    rw [← hv0, ← hvtail, h_eq]
    exact h0

private lemma exists_nonvanishing_coord_deriv_of_interior_eq_empty {n : ℕ}
    {Ω U₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {I : _root_.Ideal C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), Ω; 𝓘(ℝ, ℝ), ℝ⟯}
    (hI : Ideal.IsLojasiewiczIdeal I) (hU₀ : U₀ ≤ Ω)
    (hne : (Ideal.smoothZeroLocus I ∩ (U₀ : Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty)
    (hint :
      interior (Ideal.smoothZeroLocus I ∩ (U₀ : Set (EuclideanSpace ℝ (Fin (n + 1))))) = ∅) :
    ∃ a₀ ∈ Ideal.smoothZeroLocus I ∩ (U₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (i : Fin (n + 1)) (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        _root_.ContDiffOn ℝ ∞ F U₀ ∧
        (∀ z ∈ Ideal.smoothZeroLocus I ∩ (U₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))), F z = 0) ∧
        fderiv ℝ F a₀ (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
  classical
  obtain ⟨g, hg_mem, a, ha_mem, ha_notflat⟩ :=
    hI.exists_not_isInfinitelyFlatAt_of_interior_eq_empty hU₀ hne hint
  let P : ℕ → Prop := fun k ↦ ∃ h ∈ I,
    ∃ z ∈ Ideal.smoothZeroLocus I ∩ (U₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      iteratedFDeriv ℝ k (ContMDiffMap.extendZero h) z ≠ 0
  have hP : ∃ k, P k := by
    rw [ContDiff.isInfinitelyFlatAt_iff] at ha_notflat
    push Not at ha_notflat
    obtain ⟨k, hk⟩ := ha_notflat
    exact ⟨k, g, hg_mem, a, ha_mem, hk⟩
  set p := Nat.find hP
  have hp : P p := Nat.find_spec hP
  have hp_ne_zero : p ≠ 0 := by
    intro hp0
    obtain ⟨h, hhI, z, ⟨hzZ, _⟩, hnz⟩ := hp0 ▸ hp
    obtain ⟨hzΩ, hIz⟩ := (Ideal.mem_smoothZeroLocus_iff I).mp hzZ
    have hz_val : ContMDiffMap.extendZero h z = 0 := by
      rw [ContMDiffMap.extendZero_of_mem _ hzΩ]; exact hIz h hhI
    apply hnz
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, hz_val, norm_zero]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp_ne_zero
  obtain ⟨h₀, hh₀I, a₀, ha₀_mem, hnz⟩ := hm ▸ hp
  obtain ⟨u, hu⟩ := exists_multilinear_apply_single_ne_zero (m + 1) _ hnz
  let i : Fin (n + 1) := u 0
  let v' : Fin m → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k ↦ EuclideanSpace.single (u k.succ) (1 : ℝ)
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ iteratedFDeriv ℝ m (ContMDiffMap.extendZero h₀) x v'
  refine ⟨a₀, ha₀_mem, i, F, ?_, ?_, ?_⟩
  · intro x hx
    have hcd : ContDiffAt ℝ ∞ (ContMDiffMap.extendZero h₀) x :=
      (ContMDiffMap.contDiffOn_extendZero h₀).contDiffAt (Ω.isOpen.mem_nhds (hU₀ hx))
    exact ((ContinuousMultilinearMap.apply ℝ _ ℝ v').contDiff.contDiffAt.comp x
      (hcd.iteratedFDeriv_right (by simp))).contDiffWithinAt
  · intro z hz
    have hm_not : ¬ P m := Nat.find_min hP (by omega)
    have hzero : iteratedFDeriv ℝ m (ContMDiffMap.extendZero h₀) z = 0 := by
      by_contra hne_z; exact hm_not ⟨h₀, hh₀I, z, hz, hne_z⟩
    simp [F, hzero]
  · have hcd : ContDiffAt ℝ ∞ (ContMDiffMap.extendZero h₀) a₀ :=
      (ContMDiffMap.contDiffOn_extendZero h₀).contDiffAt (Ω.isOpen.mem_nhds (hU₀ ha₀_mem.2))
    have hm_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ m (ContMDiffMap.extendZero h₀)) a₀ :=
      (hcd.iteratedFDeriv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiableAt (by simp)
    change fderiv ℝ (fun x ↦ iteratedFDeriv ℝ m (ContMDiffMap.extendZero h₀) x v') a₀
      (EuclideanSpace.single i (1 : ℝ)) ≠ 0
    rw [fderiv_continuousMultilinear_apply_const_apply hm_diff v'
      (EuclideanSpace.single i (1 : ℝ))]
    have h_eq : ((fderiv ℝ (iteratedFDeriv ℝ m (ContMDiffMap.extendZero h₀)) a₀)
        (EuclideanSpace.single i (1 : ℝ))) v' =
        iteratedFDeriv ℝ (m + 1) (ContMDiffMap.extendZero h₀) a₀
          (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace.single i (1 : ℝ)) v') := by
      rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    rw [h_eq]
    have hcons : Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace.single i (1 : ℝ)) v' =
        fun k ↦ EuclideanSpace.single (u k) (1 : ℝ) := by
      ext k; cases k using Fin.cases <;> rfl
    rwa [hcons]

private lemma exists_graph_trap_of_fderiv_single_ne_zero {n : ℕ}
    {U₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a₀ : EuclideanSpace ℝ (Fin (n + 1))} (ha₀ : a₀ ∈ U₀)
    {i : Fin (n + 1)} {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF_cd : _root_.ContDiffOn ℝ ∞ F U₀) (hF_a₀ : F a₀ = 0)
    (hF_deriv : fderiv ℝ F a₀ (EuclideanSpace.single i (1 : ℝ)) ≠ 0) :
    ∃ (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
      (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      U ≤ U₀ ∧ a₀ ∈ U ∧ coordDropCLM n i a₀ ∈ W ∧ _root_.ContDiffOn ℝ ∞ φ W ∧
      (∀ u ∈ W, WithLp.toLp 2 (i.insertNth (φ u) u) ∈ U) ∧
      (∀ x ∈ U, F x = 0 → ∃ u ∈ W, WithLp.toLp 2 (i.insertNth (φ u) u) = x) := by
  let f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ F (coordInsertCLE n i p)
  let s : Set (EuclideanSpace ℝ (Fin n) × ℝ) := (coordInsertCLE n i) ⁻¹' (U₀ : Set _)
  have hs : IsOpen s := U₀.isOpen.preimage (coordInsertCLE n i).continuous
  let u₀ : EuclideanSpace ℝ (Fin n) × ℝ := (coordDropCLM n i a₀, a₀ i)
  have hu₀ : u₀ ∈ s := by simpa [s, u₀] using ha₀
  have hf : _root_.ContDiffOn ℝ ∞ f s :=
    hF_cd.comp (coordInsertCLE n i).contDiff.contDiffOn fun _ h ↦ h
  let L : ℝ →L[ℝ] ℝ :=
    fderiv ℝ f u₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hf_fderiv : fderiv ℝ f u₀ =
      (fderiv ℝ F a₀).comp (coordInsertCLE n i :
        (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
    have hF_diff : HasFDerivAt F (fderiv ℝ F a₀) (coordInsertCLE n i u₀) := by
      rw [show coordInsertCLE n i u₀ = a₀ from coordInsertCLE_coordDropCLM n i a₀]
      exact ((hF_cd.contDiffAt (U₀.isOpen.mem_nhds ha₀)).differentiableAt (by simp)).hasFDerivAt
    exact (hF_diff.comp u₀ (coordInsertCLE n i).hasFDerivAt).fderiv
  have hL1 : L 1 ≠ 0 := by
    change fderiv ℝ f u₀ (0, 1) ≠ 0
    rw [hf_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      coordInsertCLE_zero_one]
    exact hF_deriv
  have hi : L.IsInvertible := by
    let eL : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun t ↦ L 1 * t
        invFun := fun t ↦ (L 1)⁻¹ * t
        left_inv := fun t ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hL1, one_mul]
        right_inv := fun t ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hL1, one_mul]
        map_add' := fun a b ↦ mul_add (L 1) a b
        map_smul' := fun c a ↦ by simp [mul_left_comm]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    refine ⟨eL, ContinuousLinearMap.ext fun t ↦ ?_⟩
    change L 1 * t = L t
    conv_rhs => rw [← mul_one t, ← smul_eq_mul]
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨W₀, hW₀_open, hu₀_W₀, hφ_W₀⟩ :=
    hf.exists_isOpen_contDiffOn_implicitFunction hs hu₀ (by simp) hi
  let φ := (hf.contDiffAt (hs.mem_nhds hu₀)).implicitFunction (by simp) hi
  have hφ_self : φ (coordDropCLM n i a₀) = a₀ i :=
    (hf.contDiffAt (hs.mem_nhds hu₀)).implicitFunction_apply_self (by simp) hi
  have hφ_iff : ∀ᶠ v in 𝓝 u₀, f v = 0 ↔ φ v.1 = v.2 := by
    have h := (hf.contDiffAt (hs.mem_nhds hu₀)).eventually_apply_eq_iff_implicitFunction
      (by simp) hi
    have hfu₀ : f u₀ = 0 := by simpa [f, u₀] using hF_a₀
    simpa only [hfu₀] using h
  obtain ⟨A, hA, B, hB, hAB⟩ :=
    mem_nhds_prod_iff.mp (Filter.inter_mem (hs.mem_nhds hu₀) hφ_iff)
  obtain ⟨W₁, hW₁_sub, hW₁_open, hW₁_mem⟩ := mem_nhds_iff.mp hA
  obtain ⟨V₁, hV₁_sub, hV₁_open, hV₁_mem⟩ := mem_nhds_iff.mp hB
  let W_set : Set (EuclideanSpace ℝ (Fin n)) := W₁ ∩ (W₀ ∩ φ ⁻¹' V₁)
  have hW_open : IsOpen W_set :=
    hW₁_open.inter (hφ_W₀.continuousOn.isOpen_inter_preimage hW₀_open hV₁_open)
  have ha₀_W : coordDropCLM n i a₀ ∈ W_set :=
    ⟨hW₁_mem, hu₀_W₀, by simpa only [Set.mem_preimage, hφ_self] using hV₁_mem⟩
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨W_set, hW_open⟩
  let U_set : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (coordInsertCLE n i).symm ⁻¹' (W_set ×ˢ V₁)
  have hU_open : IsOpen U_set :=
    (hW_open.prod hV₁_open).preimage (coordInsertCLE n i).symm.continuous
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨U_set, hU_open⟩
  have hU_le : U ≤ U₀ := fun x hx ↦ by
    change coordDropCLM n i x ∈ W_set ∧ x i ∈ V₁ at hx
    have hprod : (coordDropCLM n i x, x i) ∈ A ×ˢ B := ⟨hW₁_sub hx.1.1, hV₁_sub hx.2⟩
    simpa [s] using (hAB hprod).1
  refine ⟨W, U, φ, hU_le, ⟨ha₀_W, hV₁_mem⟩, ha₀_W, hφ_W₀.mono fun _ hw ↦ hw.2.1,
    fun u hu ↦ ?_, fun x hx hFx ↦ ?_⟩
  · change (coordDropCLM n i (coordInsertCLE n i (u, φ u)),
      coordInsertCLE n i (u, φ u) i) ∈ W_set ×ˢ V₁
    rw [coordDropCLM_coordInsertCLE, coordInsertCLE_apply_same]; exact ⟨hu, hu.2.2⟩
  · change coordDropCLM n i x ∈ W_set ∧ x i ∈ V₁ at hx
    have hprod : (coordDropCLM n i x, x i) ∈ A ×ˢ B := ⟨hW₁_sub hx.1.1, hV₁_sub hx.2⟩
    have hiff := (hAB hprod).2
    have hφx : φ (coordDropCLM n i x) = x i := hiff.mp (by simpa [f] using hFx)
    refine ⟨coordDropCLM n i x, hx.1, ?_⟩
    change coordInsertCLE n i (coordDropCLM n i x, φ (coordDropCLM n i x)) = x
    rw [hφx]; exact coordInsertCLE_coordDropCLM n i x

private theorem thom_regularity_euclideanSpace :
    ∀ (n : ℕ) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (I : _root_.Ideal C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), Ω; 𝓘(ℝ, ℝ), ℝ⟯),
      Ideal.IsLojasiewiczIdeal I → ∀ x₀ ∈ Ideal.smoothZeroLocus I,
      ∀ U₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)), U₀ ≤ Ω → x₀ ∈ U₀ →
        ∃ p ∈ U₀, Manifold.IsSmoothPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (Ideal.smoothZeroLocus I) p
  | 0, Ω, I, _, x₀, hx₀, U₀, _, hx₀U₀ =>
    ⟨x₀, hx₀U₀, Manifold.isSmoothPoint_of_isOpen_mem U₀.isOpen
      (fun x _ ↦ by rwa [Subsingleton.elim x x₀]) hx₀U₀⟩
  | n + 1, Ω, I, hI, x₀, hx₀, U₀, hU₀, hx₀U₀ => by
    by_cases hint :
        interior (Ideal.smoothZeroLocus I ∩ (U₀ : Set (EuclideanSpace ℝ (Fin (n + 1))))) = ∅
    · obtain ⟨a₀, ⟨ha₀Z, ha₀U₀⟩, i, F, hF_cd, hF_zero, hF_deriv⟩ :=
        exists_nonvanishing_coord_deriv_of_interior_eq_empty hI hU₀ ⟨x₀, hx₀, hx₀U₀⟩ hint
      obtain ⟨W, U, φ, hU_le_U₀, ha₀U, hu₀_W, hφ_cd, hΓU, hU_trap⟩ :=
        exists_graph_trap_of_fderiv_single_ne_zero ha₀U₀ hF_cd
          (hF_zero a₀ ⟨ha₀Z, ha₀U₀⟩) hF_deriv
      have hUΩ : U ≤ Ω := hU_le_U₀.trans hU₀
      let I_U := I.map (_root_.ContMDiffMap.restrictRingHom 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, ℝ) ℝ hUΩ)
      have hI_U : Ideal.IsLojasiewiczIdeal I_U := hI.map_restrictRingHom hUΩ
      have hI_U_zero : Ideal.smoothZeroLocus I_U = Ideal.smoothZeroLocus I ∩ (U : Set _) :=
        Ideal.smoothZeroLocus_map_restrictRingHom hUΩ I
      let Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun u ↦ WithLp.toLp 2 (i.insertNth (φ u) u)
      have hΓ_cd : _root_.ContDiffOn ℝ ∞ Γ W :=
        (coordInsertCLE n i).contDiff.comp_contDiffOn (contDiffOn_id.prodMk hφ_cd)
      let Γ_map : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), W;
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), U⟯ :=
        ⟨fun u ↦ ⟨Γ u.1, hΓU u.1 u.2⟩, (ContMDiff.subtypeVal_comp_iff U _).mp fun u ↦
          contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr
            (hΓ_cd.contDiffAt (W.isOpen.mem_nhds u.2)))⟩
      have hZ_trap : Ideal.smoothZeroLocus I_U ⊆ Set.range fun u : W ↦ (Γ_map u : _) := by
        intro x hx; rw [hI_U_zero] at hx
        obtain ⟨u, huW, hu_eq⟩ := hU_trap x hx.2 (hF_zero x ⟨hx.1, hU_le_U₀ hx.2⟩)
        exact ⟨⟨u, huW⟩, hu_eq⟩
      obtain ⟨hJ, hJ_zero⟩ := hI_U.map_compRightAlgHom_insertNth_graph i Γ_map
        (fun _ ↦ rfl) hZ_trap
      set J := I_U.map (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ Γ_map).toRingHom
      have ha₀_IU : a₀ ∈ Ideal.smoothZeroLocus I_U := hI_U_zero ▸ ⟨ha₀Z, ha₀U⟩
      have hu₀_J : coordDropCLM n i a₀ ∈ Ideal.smoothZeroLocus J := by
        rw [hJ_zero]; exact ⟨a₀, ha₀_IU, rfl⟩
      obtain ⟨u₁, hu₁W, hu₁_sm⟩ :=
        thom_regularity_euclideanSpace n W J hJ (coordDropCLM n i a₀) hu₀_J W le_rfl hu₀_W
      have hJ_pre : Ideal.smoothZeroLocus J = (W : Set _) ∩ Γ ⁻¹' Ideal.smoothZeroLocus I_U := by
        ext u
        rw [hJ_zero]
        constructor
        · rintro ⟨x, hxIU, rfl⟩
          obtain ⟨⟨v, hv⟩, hΓv⟩ := hZ_trap hxIU
          have hv_eq : coordDropCLM n i x = v := by
            dsimp only [Γ_map] at hΓv; rw [← hΓv]; exact coordDropCLM_coordInsertCLE n i v (φ v)
          have hmemW : coordDropCLM n i x ∈ W := hv_eq ▸ hv
          refine ⟨hmemW, ?_⟩
          change Γ (coordDropCLM n i x) ∈ Ideal.smoothZeroLocus I_U
          rw [show Γ (coordDropCLM n i x) = x from hv_eq ▸ hΓv]; exact hxIU
        · rintro ⟨_, hu_pre⟩; exact ⟨Γ u, hu_pre, coordDropCLM_coordInsertCLE n i u (φ u)⟩
      rw [hJ_pre] at hu₁_sm
      have hp₁_sm := Manifold.isSmoothPoint_insertNth_graph i hφ_cd
        (fun x hx ↦ let ⟨u, hu⟩ := hZ_trap hx; ⟨u.1, u.2, hu⟩) hu₁_sm
      rw [hI_U_zero] at hp₁_sm
      exact ⟨Γ u₁, hU_le_U₀ (hΓU u₁ hu₁W), ((Manifold.isSmoothPoint_inter_isOpen
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ U.isOpen).mp hp₁_sm).1⟩
    · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hint
      exact ⟨p, (interior_subset hp).2, Manifold.isSmoothPoint_of_isOpen_mem isOpen_interior
        (interior_subset.trans Set.inter_subset_left) hp⟩

private noncomputable def clePullOpens {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) (Ω : TopologicalSpace.Opens E) :
    TopologicalSpace.Opens F :=
  ⟨Φ.symm ⁻¹' (Ω : Set E), Ω.isOpen.preimage Φ.symm.continuous⟩

private noncomputable def clePullMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) (Ω : TopologicalSpace.Opens E) :
    C^∞⟮𝓘(ℝ, F), clePullOpens Φ Ω; 𝓘(ℝ, E), Ω⟯ :=
  ⟨fun y ↦ ⟨Φ.symm y.1, y.2⟩, (ContMDiff.subtypeVal_comp_iff Ω _).mp
    (fun _ ↦ contMDiffAt_subtype_iff.mpr
      (contMDiffAt_iff_contDiffAt.mpr Φ.symm.contDiff.contDiffAt))⟩

private theorem isLojasiewiczIdeal_map_cle {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E ≃L[ℝ] F) (Ω : TopologicalSpace.Opens E)
    {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯} (hI : Ideal.IsLojasiewiczIdeal I) :
    let I' := I.map (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ (clePullMap Φ Ω)).toRingHom
    Ideal.IsLojasiewiczIdeal I' ∧ Ideal.smoothZeroLocus I' = Φ '' Ideal.smoothZeroLocus I := by
  intro I'
  obtain ⟨hI_fg, g, hg_mem, hg_loj⟩ := (Ideal.isLojasiewiczIdeal_iff I).mp hI
  obtain ⟨hI'_fg, hI'_zero⟩ := ideal_map_compRightAlgHom_fg_and_zeroLocus (clePullMap Φ Ω) hI_fg
  have hZ' : Ideal.smoothZeroLocus I' = Φ '' Ideal.smoothZeroLocus I := by
    rw [hI'_zero]
    ext y
    constructor
    · rintro ⟨_, hmem⟩; exact ⟨Φ.symm y, hmem, Φ.apply_symm_apply y⟩
    · rintro ⟨x, hxI, rfl⟩
      refine ⟨by simpa [clePullOpens] using Ideal.smoothZeroLocus_subset I hxI, ?_⟩
      change Φ.symm (Φ x) ∈ Ideal.smoothZeroLocus I
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hxI
  refine ⟨(Ideal.isLojasiewiczIdeal_iff I').mpr
    ⟨hI'_fg, _root_.ContMDiffMap.compRightAlgHom ℝ ℝ (clePullMap Φ Ω) g,
      _root_.Ideal.mem_map_of_mem _ hg_mem, ?_⟩, hZ'⟩
  set M : ℝ := max 1 ‖(Φ : E →L[ℝ] F)‖
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine hasLojasiewiczIneqOn_compRightAlgHom (clePullMap Φ Ω) hg_loj hM_pos fun y _ ↦ ?_
  refine Metric.le_infEDist.mpr fun w hwI ↦ ?_
  have hΦw : Φ w ∈ Ideal.smoothZeroLocus I' := by rw [hZ']; exact ⟨w, hwI, rfl⟩
  have hsub : y - Φ w = Φ (Φ.symm y - w) := by rw [map_sub, Φ.apply_symm_apply]
  have hnorm : ‖Φ (Φ.symm y - w)‖ ≤ M * ‖Φ.symm y - w‖ :=
    ((Φ : E →L[ℝ] F).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hed_le : edist y (Φ w) ≤ ENNReal.ofReal M * edist (Φ.symm y) w := by
    calc edist y (Φ w) = ENNReal.ofReal ‖Φ (Φ.symm y - w)‖ := by
          rw [edist_dist, dist_eq_norm, hsub]
      _ ≤ ENNReal.ofReal (M * ‖Φ.symm y - w‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal M * edist (Φ.symm y) w := by
          rw [ENNReal.ofReal_mul hM_pos.le, edist_dist, dist_eq_norm]
  have hinf := (Metric.infEDist_le_edist_of_mem hΦw).trans hed_le
  calc (ENNReal.ofReal M)⁻¹ * Metric.infEDist y (Ideal.smoothZeroLocus I')
      ≤ (ENNReal.ofReal M)⁻¹ * (ENNReal.ofReal M * edist (Φ.symm y) w) := by gcongr
    _ = edist (Φ.symm y) w := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]

namespace Ideal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Thom's regularity theorem (pointwise density form)**: if `I` is a Łojasiewicz ideal on an open
subset `Ω` of a finite-dimensional real normed space `E`, then every open neighborhood of every
point `x₀ ∈ smoothZeroLocus I` contains a `C^∞` smooth point of `smoothZeroLocus I`. -/
theorem IsLojasiewiczIdeal.dense_isSmoothPoint [FiniteDimensional ℝ E]
    {Ω : TopologicalSpace.Opens E} {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯}
    (hI : IsLojasiewiczIdeal I) :
    ∀ x₀ ∈ smoothZeroLocus I, ∀ U : Set E, IsOpen U → x₀ ∈ U →
      ∃ p ∈ U, Manifold.IsSmoothPoint 𝓘(ℝ, E) ∞ (smoothZeroLocus I) p := by
  intro x₀ hx₀ U hU hx₀U
  let n : ℕ := Module.finrank ℝ E
  let Φ : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin n)) (by simp [n])).toContinuousLinearEquiv
  obtain ⟨hI', hZ'⟩ := isLojasiewiczIdeal_map_cle Φ Ω hI
  let U₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Φ.symm ⁻¹' (U ∩ Ω), (hU.inter Ω.isOpen).preimage Φ.symm.continuous⟩
  have hU₀Ω' : U₀ ≤ clePullOpens Φ Ω := fun _ hy ↦ hy.2
  have hx₀Ω : x₀ ∈ Ω := smoothZeroLocus_subset I hx₀
  let I' := I.map (_root_.ContMDiffMap.compRightAlgHom ℝ ℝ (clePullMap Φ Ω)).toRingHom
  have hΦx₀_Z : Φ x₀ ∈ smoothZeroLocus I' := by rw [hZ']; exact ⟨x₀, hx₀, rfl⟩
  have hΦx₀_U₀ : Φ x₀ ∈ U₀ := by
    change Φ.symm (Φ x₀) ∈ U ∩ Ω
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using ⟨hx₀U, hx₀Ω⟩
  obtain ⟨q, hqU₀, hq_sm⟩ :=
    thom_regularity_euclideanSpace n (clePullOpens Φ Ω) I' hI' (Φ x₀) hΦx₀_Z U₀ hU₀Ω' hΦx₀_U₀
  rw [hZ', Manifold.isSmoothPoint_image_cle_iff Φ ∞ (smoothZeroLocus I) q] at hq_sm
  exact ⟨Φ.symm q, hqU₀.1, hq_sm⟩

/-- The smooth locus of `smoothZeroLocus I` is unconditionally open in the subspace topology of
`smoothZeroLocus I`. -/
theorem isOpen_smoothLocus_smoothZeroLocus
    {Ω : TopologicalSpace.Opens E} (I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsOpen {x : smoothZeroLocus I |
      Manifold.IsSmoothPoint 𝓘(ℝ, E) ∞ (smoothZeroLocus I) x.1} :=
  Manifold.isOpen_smoothLocus 𝓘(ℝ, E) ∞ (smoothZeroLocus I)

/-- **Thom's regularity theorem (density of smooth locus)**: for any Łojasiewicz ideal `I` on an
open subset of a finite-dimensional real normed space `E`, the smooth locus is dense in
`smoothZeroLocus I` with respect to the subspace topology. -/
theorem IsLojasiewiczIdeal.dense_smoothLocus [FiniteDimensional ℝ E]
    {Ω : TopologicalSpace.Opens E} {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯}
    (hI : IsLojasiewiczIdeal I) :
    Dense {x : smoothZeroLocus I |
      Manifold.IsSmoothPoint 𝓘(ℝ, E) ∞ (smoothZeroLocus I) x.1} := by
  rw [dense_iff_inter_open]
  intro V hV ⟨⟨x₀, hx₀⟩, hx₀V⟩
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  have hx₀U : x₀ ∈ U := by
    have : (⟨x₀, hx₀⟩ : smoothZeroLocus I) ∈ (Subtype.val ⁻¹' U) := hUV ▸ hx₀V
    exact this
  obtain ⟨p, hpU, hp_sm⟩ := hI.dense_isSmoothPoint x₀ hx₀ U hU hx₀U
  refine ⟨⟨p, hp_sm.mem⟩, ?_, hp_sm⟩
  rw [← hUV]
  exact hpU

/-- **Thom's regularity theorem (openness and density of smooth locus)**: for any Łojasiewicz ideal
`I` on an open subset of a finite-dimensional real normed space `E`, the smooth locus is open and
dense in `smoothZeroLocus I` with respect to the subspace topology. -/
theorem IsLojasiewiczIdeal.isOpen_and_dense_smoothLocus [FiniteDimensional ℝ E]
    {Ω : TopologicalSpace.Opens E} {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯}
    (hI : IsLojasiewiczIdeal I) :
    IsOpen {x : smoothZeroLocus I |
        Manifold.IsSmoothPoint 𝓘(ℝ, E) ∞ (smoothZeroLocus I) x.1} ∧
      Dense {x : smoothZeroLocus I |
        Manifold.IsSmoothPoint 𝓘(ℝ, E) ∞ (smoothZeroLocus I) x.1} :=
  ⟨isOpen_smoothLocus_smoothZeroLocus I, hI.dense_smoothLocus⟩

end Ideal

end ThomRegularity

section ObstructionAndWitnesses

namespace Ideal

/-- **Topological obstruction to the Łojasiewicz property**: if `smoothZeroLocus I` is nonempty
yet has empty smooth locus, then `I` cannot be a Łojasiewicz ideal. -/
theorem not_isLojasiewiczIdeal_of_smoothLocus_eq_empty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : TopologicalSpace.Opens E} {I : _root_.Ideal C^∞⟮𝓘(ℝ, E), Ω; 𝓘(ℝ, ℝ), ℝ⟯}
    (hne : (smoothZeroLocus I).Nonempty)
    (hempty : Manifold.smoothLocus 𝓘(ℝ, E) ∞ (smoothZeroLocus I) = ∅) :
    ¬ IsLojasiewiczIdeal I := by
  intro hI
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨p, -, hp_sm⟩ := hI.dense_isSmoothPoint x₀ hx₀ Set.univ isOpen_univ trivial
  have hp_mem : p ∈ Manifold.smoothLocus 𝓘(ℝ, E) ∞ (smoothZeroLocus I) := hp_sm
  rw [hempty] at hp_mem
  exact hp_mem

end Ideal

namespace Manifold

/-- Every point `y` is a `C^r` smooth point of the singleton `{y}` in a finite-dimensional
boundaryless `C^r` manifold. -/
theorem isSmoothPoint_singleton {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] {r : ℕ∞ω} [IsManifold I r M]
    (y : M) :
    IsSmoothPoint I r ({y} : Set M) y := by
  refine ⟨rfl, 0, Set.univ, isOpen_univ, trivial, ?_⟩
  rw [Set.inter_univ]
  exact _root_.Manifold.isEmbeddedSubmanifold_singleton (I := I) (r := r) y

/-- The `C^r` smooth locus of a singleton `{y}` in a finite-dimensional boundaryless `C^r`
manifold is `{y}`. -/
theorem smoothLocus_singleton {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] {r : ℕ∞ω} [IsManifold I r M]
    (y : M) :
    smoothLocus I r ({y} : Set M) = {y} := by
  refine Set.Subset.antisymm (smoothLocus_subset I r {y}) fun z hz ↦ ?_
  rcases hz with rfl
  exact isSmoothPoint_singleton z

/-- Positive witness on `ℝ`: `0` is a `C^∞` smooth point of `{0} ⊆ ℝ`. -/
theorem isSmoothPoint_singleton_real :
    IsSmoothPoint 𝓘(ℝ) ∞ ({0} : Set ℝ) 0 :=
  isSmoothPoint_singleton (0 : ℝ)

/-- Positive witness on `ℝ`: `smoothLocus 𝓘(ℝ) ∞ ({0} : Set ℝ) = {0}`. -/
theorem smoothLocus_singleton_real :
    smoothLocus 𝓘(ℝ) ∞ ({0} : Set ℝ) = {0} :=
  smoothLocus_singleton (0 : ℝ)

private lemma exists_dist_le_pow_notMem_preCantorSet :
    ∀ (n : ℕ) (x : ℝ), x ∈ preCantorSet n →
      ∃ z ∈ Set.Icc (0 : ℝ) 1, |z - x| ≤ (3⁻¹ : ℝ) ^ n ∧ z ∉ preCantorSet (n + 1)
  | 0, x, hx => by
    rw [preCantorSet_zero, Set.mem_Icc] at hx
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rw [pow_zero, abs_le]; constructor <;> linarith
    · rw [preCantorSet_succ, preCantorSet_zero]
      rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩) <;> rw [Set.mem_Icc] at hu <;> linarith
  | n + 1, x, hx => by
    rw [preCantorSet_succ] at hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨z₀, hz₀_Icc, hdist, hz₀_not⟩ := exists_dist_le_pow_notMem_preCantorSet n u hu
      refine ⟨z₀ / 3, ⟨by linarith [hz₀_Icc.1], by linarith [hz₀_Icc.2]⟩, ?_, ?_⟩
      · rw [pow_succ, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hdist (by norm_num)
      · rw [preCantorSet_succ]
        rintro (⟨w, hw, heq⟩ | ⟨w, hw, heq⟩)
        · rw [show w = z₀ by linarith] at hw; exact hz₀_not hw
        · have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := preCantorSet_subset_unitInterval hw
          linarith [hz₀_Icc.2, hw_Icc.1]
    · obtain ⟨z₀, hz₀_Icc, hdist, hz₀_not⟩ := exists_dist_le_pow_notMem_preCantorSet n u hu
      refine ⟨(2 + z₀) / 3, ⟨by linarith [hz₀_Icc.1], by linarith [hz₀_Icc.2]⟩, ?_, ?_⟩
      · have hsub : (2 + z₀) / 3 - (2 + u) / 3 = (z₀ - u) / 3 := by ring
        rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), pow_succ, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hdist (by norm_num)
      · rw [preCantorSet_succ]
        rintro (⟨w, hw, heq⟩ | ⟨w, hw, heq⟩)
        · have hw_Icc : w ∈ Set.Icc (0 : ℝ) 1 := preCantorSet_subset_unitInterval hw
          linarith [hz₀_Icc.1, hw_Icc.2]
        · rw [show w = z₀ by linarith] at hw; exact hz₀_not hw

/-- The middle-thirds Cantor set has empty `C^r` smooth locus in `ℝ` for every regularity `r`. -/
theorem smoothLocus_cantorSet_eq_empty (r : ℕ∞ω) :
    smoothLocus 𝓘(ℝ) r cantorSet = ∅ := by
  ext x
  simp only [mem_smoothLocus_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hxC, k, U, hU, hxU, hsub⟩
  have hsub_le : k ≤ Module.finrank ℝ ℝ :=
    ((_root_.Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ) r k _).mp hsub).1
  have hk : k ≤ 1 := by simpa only [Module.finrank_self] using hsub_le
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · obtain ⟨V, hV_open, hV_eq⟩ :=
      isDiscrete_iff_forall_mem_exists_isOpen.mp hsub.isDiscrete_of_dim_zero x ⟨hxC, hxU⟩
    let h := cantorSetHomeomorphNatToBool
    let y : ℕ → Bool := h ⟨x, hxC⟩
    let ySeq : ℕ → (ℕ → Bool) := fun n ↦ Function.update y n (!y n)
    have hySeq_tendsto : Tendsto ySeq atTop (𝓝 y) := by
      rw [tendsto_pi_nhds]
      intro m
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop m] with n hn
      exact (Function.update_of_ne hn.ne (!y n) y).symm
    let xSeq : ℕ → ℝ := fun n ↦ (h.symm (ySeq n) : ℝ)
    have hxSeq_tendsto : Tendsto xSeq atTop (𝓝 x) := by
      have hx_eq : ((h.symm y : cantorSet) : ℝ) = x := by simp [y]
      rw [← hx_eq]
      exact continuous_subtype_val.continuousAt.tendsto.comp
        (h.symm.continuous.continuousAt.tendsto.comp hySeq_tendsto)
    have hmem_UV : ∀ᶠ n in atTop, xSeq n ∈ V ∩ U :=
      hxSeq_tendsto.eventually ((hV_open.inter hU).mem_nhds ⟨by
        have : x ∈ V ∩ (cantorSet ∩ U) := hV_eq ▸ rfl
        exact this.1, hxU⟩)
    obtain ⟨n, hn⟩ := hmem_UV.exists
    have hn_mem : xSeq n ∈ V ∩ (cantorSet ∩ U) := ⟨hn.1, (h.symm (ySeq n)).2, hn.2⟩
    rw [hV_eq, Set.mem_singleton_iff] at hn_mem
    have h_sub_eq : h.symm (ySeq n) = ⟨x, hxC⟩ := Subtype.ext hn_mem
    have hy_eq : ySeq n = y := by
      simpa only [y, Homeomorph.apply_symm_apply] using congrArg h h_sub_eq
    have hcontr := congrFun hy_eq n
    dsimp only [ySeq] at hcontr
    rw [Function.update_self] at hcontr
    exact Bool.not_ne_self _ hcontr
  · obtain ⟨_, hcharts⟩ :=
      (_root_.Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ) r 1 (cantorSet ∩ U)).mp hsub
    obtain ⟨e, hxs, hslice, _, _⟩ := hcharts x ⟨hxC, hxU⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp e.open_source x hxs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (3⁻¹ : ℝ) < 1)
    obtain ⟨z, _, hzx, hz_not⟩ :=
      exists_dist_le_pow_notMem_preCantorSet n x (Set.mem_iInter.mp hxC n)
    have hz_ball : z ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq]; exact hzx.trans_lt hn
    have hz_slice : z ∈ cantorSet ∩ U := by
      rw [hslice.mem_iff (hball hz_ball)]
      refine ⟨Set.mem_univ _, funext fun j ↦ ?_⟩
      have h0 : Module.finrank ℝ ℝ - 1 = 0 := by simp
      exact Fin.elim0 (h0 ▸ j)
    exact hz_not (Set.mem_iInter.mp hz_slice.1 (n + 1))

end Manifold

namespace Ideal

/-- **Cantor-set converse failure witness**: there exists a nonnegative `C^∞` function `f` on `ℝ`
whose principal ideal `(f)` has zero locus equal to `cantorSet`, yet `(f)` is not a Łojasiewicz
ideal. -/
theorem exists_not_isLojasiewiczIdeal_zeroLocus_cantorSet :
    ∃ f : C^∞⟮𝓘(ℝ), (⊤ : TopologicalSpace.Opens ℝ); 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, 0 ≤ f x) ∧
      smoothZeroLocus (_root_.Ideal.span {f}) = cantorSet ∧
      ¬ IsLojasiewiczIdeal (_root_.Ideal.span {f}) := by
  obtain ⟨f, hf_nonneg, hf_zero⟩ := ContMDiffMap.exists_nonneg_smoothZeroLocus_eq_of_isClosed
    (Ω := (⊤ : TopologicalSpace.Opens ℝ)) (Z := cantorSet) (Set.subset_univ _)
    (isClosed_cantorSet.preimage continuous_subtype_val)
  refine ⟨f, hf_nonneg, hf_zero, ?_⟩
  apply not_isLojasiewiczIdeal_of_smoothLocus_eq_empty
  · rw [hf_zero]; exact ⟨0, zero_mem_cantorSet⟩
  · rw [hf_zero]; exact Manifold.smoothLocus_cantorSet_eq_empty ∞

end Ideal

end ObstructionAndWitnesses

end PaperLib
