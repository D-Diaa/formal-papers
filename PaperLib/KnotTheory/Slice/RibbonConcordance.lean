module

public import TauCeti.Geometry.Manifold.LocallyFlat.Concordance.Basic
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Concordance
public import TauCeti.KnotTheory.ConnectedSum.Concordance
public import TauCeti.KnotTheory.Slice.Basic
public import TauCeti.KnotTheory.SmoothCircle

import PaperLib.KnotTheory.Slice.AmbientIsotopy
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Morse.Lemma
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Morse.ModelTransport
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.KnotTheory.ConnectedSum.Position
import TauCeti.KnotTheory.Slice.Concordance

/-!
# Ribbon Concordance of Knots

This module formalizes **ribbon concordance** (`K₀ ≤_r K₁`, written `K₁ ≥ K₀` in Gordon 1981)
directly on `TauCeti`'s smooth collared concordance carrier `TauCeti.SmoothEmbedding.Concordance`:

1. **Morse index and local maxima on boundaryless manifolds**: on any finite-dimensional
   boundaryless smooth manifold `M`, a critical point of a Morse function is a local maximum
   (`IsLocalMax`) if and only if its Morse index equals `Module.finrank ℝ E` (proven under
   standard Lean axioms via `TauCeti.BoundarylessModel` and `TauCeti.MorseChart`). For `Circle × ℝ`
   (`dim = 2`), `manifoldMorseIndex ≠ 2` is equivalent to index `< 2`, i.e., `0` or `1`, and to
   the absence of local maxima.
2. **Height function on a smooth concordance**: for `F : SmoothEmbedding.Concordance f g`, the
   projection `F.height p := (F p).2` is smooth, equals `Prod.snd` on the uniform end collars
   `t ≤ ε` and `t ≥ 1 - ε`, is proper for compact Hausdorff sources, has all critical points in
   `M × Ioo 0 1` (compact and finite when Morse), and makes every `t ∉ Ioo 0 1` a regular value.
3. **Ribbon concordance, preorder structure, and ribbon knots**:
   `TauCeti.SmoothEmbedding.Concordance.IsRibbonConcordance` requires `F.height` to be Morse
   (`TauCeti.IsMorse`) with no critical points of index `2`, `KnotTheory.Slice.RibbonConcordant`
   (`K₀ ≤_r K₁`) asserts the existence of a ribbon concordance from `K₀` to `K₁`, and
   `KnotTheory.Slice.IsRibbonKnot K` means `RibbonConcordant unknot K`. We prove reflexivity,
   transitivity under concordance stacking, closure under diffeotopies, smooth ambient isotopy,
   smooth isotopy, ambient and circle diffeomorphisms (hence `rotate`, `reverse`), connected sum
   in connected-sum position, forgetfulness to smooth and topological concordance and topological
   sliceness, time-reversal index duality (`2 - ind`) for `F.symm`, and base-case witnesses under
   standard Lean axioms.

## Main declarations

* `TauCeti.IsMorse.isLocalMax_iff_mem_criticalPoints_and_manifoldMorseIndex_eq_finrank`.
* `TauCeti.SmoothEmbedding.Concordance.height`, `contMDiff_height`, `isProperMap_height`,
  `criticalPoints_height_subset_Ioo`, `isRegularValue_height_of_nonpos`,
  `isRegularValue_height_of_one_le`, `finite_criticalPoints_height`.
* `TauCeti.SmoothEmbedding.Concordance.IsRibbonConcordance`, `isRibbonConcordance_iff`,
  `isRibbonConcordance_iff_lt_two`, `isRibbonConcordance_iff_eq_zero_or_one`,
  `isRibbonConcordance_iff_not_isLocalMax`, `IsRibbonConcordance.connectedSum`,
  `isRibbonConcordance_symm_iff_forall_ne_zero`.
* `KnotTheory.Slice.isMorse_snd`, `notMem_criticalPoints_snd`, `height_refl`,
  `height_ofDiffeotopy`, `isRibbonConcordance_refl`, `isRibbonConcordance_trans`.
* `KnotTheory.Slice.RibbonConcordant`, `ribbonConcordant_iff`,
  `RibbonConcordant.refl`, `RibbonConcordant.trans`, `RibbonConcordant.concordant`,
  `RibbonConcordant.topologicallyConcordant`, `RibbonConcordant.isTopologicallySlice_iff`,
  `RibbonConcordant.of_smoothAmbientIsotopic`, `RibbonConcordant.of_smoothIsotopic`,
  `RibbonConcordant.connectedSum`, `IsRibbonKnot`, `isRibbonKnot_unknot`,
  `IsRibbonKnot.isTopologicallySlice`, `IsRibbonKnot.of_ribbonConcordant`.
-/

public section

noncomputable section

open Filter Function Metric Module Set Topology
open scoped ContDiff EuclideanSpace Manifold

/-! ### 1. Local Maxima and Maximal Morse Index on Boundaryless Manifolds -/

namespace TauCeti.IsMorse

section MorseMax

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {x : M}

private theorem isLocalMax_of_manifoldMorseIndex_eq_finrank
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hcrit : IsManifoldNondegenerateCriticalPoint I f x)
    (hind : manifoldMorseIndex I f x = Module.finrank ℝ E) :
    IsLocalMax f x := by
  let e := BoundarylessModel.homeomorph I M
  let f' : BoundarylessModel I M → ℝ := f ∘ e.symm
  have hcont : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' := by
    have hs := (BoundarylessModel.diffeomorph I (M := M) ∞).symm.contMDiff
    rw [BoundarylessModel.coe_diffeomorph_symm] at hs
    exact hf.comp hs
  have hcrit' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f' (e x) := by
    rw [BoundarylessModel.isManifoldNondegenerateCriticalPoint_iff, Homeomorph.symm_apply_apply]
    exact hcrit
  have hind' : manifoldMorseIndex 𝓘(ℝ, E) f' (e x) = Module.finrank ℝ E := by
    rw [BoundarylessModel.manifoldMorseIndex_eq, Homeomorph.symm_apply_apply]
    exact hind
  obtain ⟨φ⟩ := hcrit'.nonempty_morseChart (Eventually.of_forall fun _ ↦ hcont.contMDiffAt)
  have hcard : ({i : Fin (Module.finrank ℝ E) | φ.weight i < 0} : Set _).ncard =
      (univ : Set (Fin (Module.finrank ℝ E))).ncard := by
    rw [φ.ncard_weight_neg, hind', ncard_univ, Nat.card_fin]
  have hset : {i : Fin (Module.finrank ℝ E) | φ.weight i < 0} = univ :=
    Set.eq_of_subset_of_ncard_le (subset_univ _) hcard.ge Set.finite_univ
  have hneg : ∀ i, φ.weight i = -1 := fun i ↦ by
    have hi : φ.weight i < 0 := by
      have : i ∈ ({j : Fin (Module.finrank ℝ E) | φ.weight j < 0} : Set _) := by
        rw [hset]
        exact mem_univ i
      exact this
    rcases φ.weight_eq_neg_one_or_eq_one i with h1 | h1
    · exact h1
    · linarith
  have hmax' : IsLocalMax f' (e x) := by
    refine eventually_of_mem (φ.toChart.open_source.mem_nhds φ.mem_source) fun y hy ↦ ?_
    rw [φ.eq_quadratic y hy]
    have hsum : ∑ i, φ.weight i * (φ.coord (φ.toChart y) i) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ by
        rw [hneg i]
        nlinarith [sq_nonneg (φ.coord (φ.toChart y) i)]
    linarith
  have hmax_symm : IsLocalMax (f' ∘ e) x := hmax'.comp_continuous e.continuous.continuousAt
  simpa [f', Function.comp_def, e.symm_apply_apply] using hmax_symm

private theorem isLocalMax_iff_manifoldMorseIndex_eq_finrank
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hcrit : IsManifoldNondegenerateCriticalPoint I f x) :
    IsLocalMax f x ↔ manifoldMorseIndex I f x = Module.finrank ℝ E := by
  constructor
  · intro hmax
    have h0 : manifoldMorseIndex I (-f) x = 0 :=
      manifoldMorseIndex_eq_zero_of_isLocalMin (hf.neg.contMDiffAt.of_le (by simp))
        (IsLocalMax.neg hmax)
    have hsum := hcrit.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    omega
  · exact isLocalMax_of_manifoldMorseIndex_eq_finrank hf hcrit

/-- For a Morse function on a finite-dimensional boundaryless manifold, a point is a local maximum
if and only if it is a critical point of Morse index equal to the manifold dimension. -/
theorem isLocalMax_iff_mem_criticalPoints_and_manifoldMorseIndex_eq_finrank
    (hf : IsMorse I f) :
    IsLocalMax f x ↔
      x ∈ criticalPoints I f ∧ manifoldMorseIndex I f x = Module.finrank ℝ E := by
  constructor
  · intro hmax
    have hx : x ∈ criticalPoints I f := hmax.mem_criticalPoints
    have hcrit := hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx
    exact ⟨hx, (isLocalMax_iff_manifoldMorseIndex_eq_finrank hf.contMDiff hcrit).1 hmax⟩
  · rintro ⟨hx, hind⟩
    exact isLocalMax_of_manifoldMorseIndex_eq_finrank hf.contMDiff
      (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx) hind

end MorseMax

end TauCeti.IsMorse

namespace KnotTheory.Slice

open TauCeti TauCeti.SmoothEmbedding

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

section SndHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- On `M × ℝ`, `Prod.snd` has no critical points. -/
theorem notMem_criticalPoints_snd (p : M × ℝ) :
    p ∉ criticalPoints (I.prod 𝓘(ℝ)) (Prod.snd : M × ℝ → ℝ) := by
  intro hp
  rw [mem_criticalPoints_iff_mfderiv_eq_zero] at hp
  have hmf : mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd : M × ℝ → ℝ) p =
      ContinuousLinearMap.snd ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ) p.2) :=
    mfderiv_snd (I := I) (I' := 𝓘(ℝ))
  have hval : mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd : M × ℝ → ℝ) p (0, (1 : ℝ)) = 1 := by
    rw [hmf]
    rfl
  rw [hp] at hval
  change (0 : ℝ) = 1 at hval
  norm_num at hval

/-- `Prod.snd : M × ℝ → ℝ` is a Morse function with empty critical set. -/
theorem isMorse_snd [I.Boundaryless] :
    IsMorse (I.prod 𝓘(ℝ)) (Prod.snd : M × ℝ → ℝ) := by
  rw [isMorse_iff]
  refine ⟨contMDiff_snd, fun p hp ↦ ?_⟩
  exfalso
  apply notMem_criticalPoints_snd (I := I) p
  rw [mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]
  exact hp

/-- On `Circle × ℝ`, the model space has dimension `2`. -/
private theorem finrank_circleProdReal :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := by
  rw [finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

/-- On `Circle × ℝ`, every Morse index is at most `2`. -/
theorem manifoldMorseIndex_circleProdReal_le_two (h : Circle × ℝ → ℝ) (p : Circle × ℝ) :
    manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) h p ≤ 2 :=
  finrank_circleProdReal ▸ manifoldMorseIndex_le_finrank

end SndHelpers

private theorem mem_criticalPoints_congr_of_eventuallyEq
    {EM HM X : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace X] [ChartedSpace HM X]
    {h₁ h₂ : X → ℝ} {p : X} (hev : h₁ =ᶠ[𝓝 p] h₂) :
    p ∈ criticalPoints IM h₁ ↔ p ∈ criticalPoints IM h₂ := by
  rw [mem_criticalPoints_iff_mfderiv_eq_zero, mem_criticalPoints_iff_mfderiv_eq_zero,
    hev.mfderiv_eq]
  constructor
  · intro h
    ext v
    have hv := congrArg (fun L ↦ L v) h
    exact (tangentSpaceCast 𝓘(ℝ) (h₂ p) (h₁ p)).injective (by simpa using hv)
  · intro h
    rw [h, ContinuousLinearMap.comp_zero]

private theorem isMorse_comp_diffeomorph
    {EM HM M M' : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [TopologicalSpace M'] [ChartedSpace HM M'] [IsManifold IM ∞ M']
    (e : M' ≃ₘ^∞⟮IM, IM⟯ M) {h : M → ℝ} (hh : IsMorse IM h) :
    IsMorse IM (h ∘ e) := by
  rw [isMorseOn_univ.symm, isMorseOn_iff_criticalPoints]
  refine ⟨(hh.contMDiff.comp e.contMDiff).contMDiffOn, ?_⟩
  intro x _ hcrit
  have hloc := e.isLocalDiffeomorph x
  rw [hloc.mem_criticalPoints_comp_iff (by simp)] at hcrit
  exact (hloc.isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).2
    (hh.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hcrit)

private theorem isMorse_comp_diffeomorph_iff
    {EM HM M M' : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [TopologicalSpace M'] [ChartedSpace HM M'] [IsManifold IM ∞ M']
    (e : M' ≃ₘ^∞⟮IM, IM⟯ M) (h : M → ℝ) :
    IsMorse IM (h ∘ e) ↔ IsMorse IM h := by
  refine ⟨fun he ↦ ?_, isMorse_comp_diffeomorph e⟩
  have hcomp : h = (h ∘ e) ∘ e.symm := by funext x; simp
  rw [hcomp]
  exact isMorse_comp_diffeomorph e.symm he

private def reverseTimeDiffeomorph :
    (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ), (𝓡 1).prod 𝓘(ℝ)⟯ (Circle × ℝ) :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (Diffeomorph.smulAdd ∞ (-1) 1 (by norm_num))

private theorem reverseTimeDiffeomorph_apply (w : Circle) (s : ℝ) :
    reverseTimeDiffeomorph (w, s) = (w, 1 - s) := by
  refine Prod.ext rfl ?_
  simp [reverseTimeDiffeomorph, Diffeomorph.smulAdd_apply]
  ring

end KnotTheory.Slice

/-! ### 2. Height Function of a Smooth Concordance -/

namespace TauCeti.SmoothEmbedding.Concordance

section Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} {f g : SmoothEmbedding I J n M N}

/-- The height function `p ↦ (F p).2` on the source cylinder `M × ℝ` of a smooth concordance
`F : Concordance f g`. -/
def height (F : Concordance f g) (p : M × ℝ) : ℝ :=
  (F p).2

/-- Unfolding lemma for `SmoothEmbedding.Concordance.height`. -/
theorem height_def (F : Concordance f g) (p : M × ℝ) :
    F.height p = (F p).2 := by
  rfl

/-- Evaluating `SmoothEmbedding.Concordance.height` at `(x, t)`. -/
@[simp, grind =]
theorem height_apply (F : Concordance f g) (x : M) (t : ℝ) :
    F.height (x, t) = (F (x, t)).2 := by
  rfl

/-- The height function of a `C^n` concordance is `C^n`. -/
theorem contMDiff_height (F : Concordance f g) :
    ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) n F.height :=
  contMDiff_snd.comp F.toSmoothEmbedding.contMDiff

/-- The height function of a concordance is continuous. -/
@[continuity, fun_prop]
theorem continuous_height (F : Concordance f g) : Continuous F.height :=
  continuous_snd.comp F.toSmoothEmbedding.isEmbedding.continuous

/-- On the initial collar `t ≤ 0`, the height function equals the time coordinate `t`. -/
theorem height_of_nonpos (F : Concordance f g) (x : M) {t : ℝ} (ht : t ≤ 0) :
    F.height (x, t) = t := by
  simp [height_apply, F.isCollaredTrack.apply_of_nonpos x ht]

/-- On the final collar `1 ≤ t`, the height function equals the time coordinate `t`. -/
theorem height_of_one_le (F : Concordance f g) (x : M) {t : ℝ} (ht : 1 ≤ t) :
    F.height (x, t) = t := by
  simp [height_apply, F.isCollaredTrack.apply_of_one_le x ht]

/-- There exists `ε > 0` such that `F.height (x, t) = t` for all `t ≤ ε`. -/
theorem exists_pos_height_eq_left (F : Concordance f g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : M) (t : ℝ), t ≤ ε → F.height (x, t) = t := by
  obtain ⟨ε, hε, hF⟩ := F.isCollaredTrack.exists_pos_apply_eq_left
  exact ⟨ε, hε, fun x t ht ↦ by simp [height_apply, hF x t ht]⟩

/-- There exists `ε > 0` such that `F.height (x, t) = t` for all `1 - ε ≤ t`. -/
theorem exists_pos_height_eq_right (F : Concordance f g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : M) (t : ℝ), 1 - ε ≤ t → F.height (x, t) = t := by
  obtain ⟨ε, hε, hF⟩ := F.isCollaredTrack.exists_pos_apply_eq_right
  exact ⟨ε, hε, fun x t ht ↦ by simp [height_apply, hF x t ht]⟩

/-- For a compact Hausdorff source `M`, the height function `F.height : M × ℝ → ℝ` is proper. -/
theorem isProperMap_height [CompactSpace M] (F : Concordance f g) :
    IsProperMap F.height := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨F.continuous_height, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set B := max R 1
  have hsub : F.height ⁻¹' K ⊆ (univ : Set M) ×ˢ Icc (-B) B := by
    rintro ⟨x, t⟩ hx
    refine ⟨mem_univ x, ?_⟩
    have hK_le : |F.height (x, t)| ≤ R := by
      have hm := mem_closedBall_zero_iff.1 (hR hx)
      simpa only [Real.norm_eq_abs] using hm
    have h1 : -B ≤ t := by
      rcases le_or_gt 0 t with ht0 | ht0
      · linarith [le_max_right R 1]
      · have heq := F.height_of_nonpos x ht0.le
        rw [heq] at hK_le
        linarith [(abs_le.1 hK_le).1, le_max_left R 1]
    have h2 : t ≤ B := by
      rcases le_or_gt t 1 with ht1 | ht1
      · exact ht1.trans (le_max_right R 1)
      · have heq := F.height_of_one_le x ht1.le
        rw [heq] at hK_le
        linarith [(abs_le.1 hK_le).2, le_max_left R 1]
    exact ⟨h1, h2⟩
  exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
    (hK.isClosed.preimage F.continuous_height) hsub

section HeightCritical

/-- Every critical point of `F.height` lies in the open slab `M × Ioo 0 1` (in fact inside a
uniform compact subinterval `[ε, 1 - ε]`). -/
theorem exists_pos_criticalPoints_height_subset (F : Concordance f g) :
    ∃ ε : ℝ, 0 < ε ∧
      criticalPoints (I.prod 𝓘(ℝ)) F.height ⊆ (univ : Set M) ×ˢ Icc ε (1 - ε) := by
  obtain ⟨ε₀, hε₀, hL⟩ := F.exists_pos_height_eq_left
  obtain ⟨ε₁, hε₁, hR⟩ := F.exists_pos_height_eq_right
  set ε := min ε₀ ε₁ / 2
  have hε : 0 < ε := half_pos (lt_min hε₀ hε₁)
  refine ⟨ε, hε, ?_⟩
  rintro ⟨x, t⟩ hp
  refine ⟨mem_univ x, ?_, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hev : F.height =ᶠ[𝓝 (x, t)] (Prod.snd : M × ℝ → ℝ) := by
      filter_upwards [isOpen_lt continuous_snd continuous_const |>.mem_nhds (hlt.trans
        (div_lt_self (lt_min hε₀ hε₁) (by norm_num : (1 : ℝ) < 2)))] with q hq
      exact hL q.1 q.2 (hq.le.trans (min_le_left _ _))
    exact KnotTheory.Slice.notMem_criticalPoints_snd (I := I) (x, t)
      ((KnotTheory.Slice.mem_criticalPoints_congr_of_eventuallyEq hev).1 hp)
  · by_contra hlt
    rw [not_le] at hlt
    have hgt : 1 - min ε₀ ε₁ < t := by
      have : ε < min ε₀ ε₁ := div_lt_self (lt_min hε₀ hε₁) (by norm_num : (1 : ℝ) < 2)
      linarith
    have hev : F.height =ᶠ[𝓝 (x, t)] (Prod.snd : M × ℝ → ℝ) := by
      filter_upwards [isOpen_lt continuous_const continuous_snd |>.mem_nhds hgt] with q hq
      exact hR q.1 q.2 (by linarith [min_le_right ε₀ ε₁, hq])
    exact KnotTheory.Slice.notMem_criticalPoints_snd (I := I) (x, t)
      ((KnotTheory.Slice.mem_criticalPoints_congr_of_eventuallyEq hev).1 hp)

/-- All critical points of `F.height` lie in `M × Ioo 0 1`. -/
theorem criticalPoints_height_subset_Ioo (F : Concordance f g) :
    criticalPoints (I.prod 𝓘(ℝ)) F.height ⊆ (univ : Set M) ×ˢ Ioo 0 1 := by
  obtain ⟨ε, hε, hsub⟩ := F.exists_pos_criticalPoints_height_subset
  refine hsub.trans (prod_mono_right fun t ht ↦ ?_)
  rcases le_or_gt ε (1 - ε) with h | h
  · exact ⟨hε.trans_le ht.1, ht.2.trans_lt (by linarith)⟩
  · linarith [ht.1, ht.2]

/-- No point with `t ≤ 0` is critical for `F.height`. -/
theorem notMem_criticalPoints_height_of_nonpos (F : Concordance f g) (x : M) {t : ℝ}
    (ht : t ≤ 0) : (x, t) ∉ criticalPoints (I.prod 𝓘(ℝ)) F.height := fun hc ↦ by
  have h := (F.criticalPoints_height_subset_Ioo hc).2.1
  linarith

/-- No point with `1 ≤ t` is critical for `F.height`. -/
theorem notMem_criticalPoints_height_of_one_le (F : Concordance f g) (x : M) {t : ℝ}
    (ht : 1 ≤ t) : (x, t) ∉ criticalPoints (I.prod 𝓘(ℝ)) F.height := fun hc ↦ by
  have h := (F.criticalPoints_height_subset_Ioo hc).2.2
  linarith

/-- Every `c ≤ 0` is a regular value of `F.height`. -/
theorem isRegularValue_height_of_nonpos (F : Concordance f g) {c : ℝ} (hc : c ≤ 0) :
    IsRegularValue (I.prod 𝓘(ℝ)) 𝓘(ℝ) F.height c := by
  rw [isRegularValue_iff_notMem_image_criticalPoints]
  rintro ⟨⟨x, t⟩, hcrit, hval⟩
  have ht : t ∈ Ioo 0 1 := (F.criticalPoints_height_subset_Ioo hcrit).2
  have h0 : 0 < (F (x, t)).2 :=
    (F.isCollaredTrack.snd_apply_mem_Ioo x t ht).1
  change (F (x, t)).2 = c at hval
  linarith

/-- Every `1 ≤ c` is a regular value of `F.height`. -/
theorem isRegularValue_height_of_one_le (F : Concordance f g) {c : ℝ} (hc : 1 ≤ c) :
    IsRegularValue (I.prod 𝓘(ℝ)) 𝓘(ℝ) F.height c := by
  rw [isRegularValue_iff_notMem_image_criticalPoints]
  rintro ⟨⟨x, t⟩, hcrit, hval⟩
  have ht : t ∈ Ioo 0 1 := (F.criticalPoints_height_subset_Ioo hcrit).2
  have h1 : (F (x, t)).2 < 1 :=
    (F.isCollaredTrack.snd_apply_mem_Ioo x t ht).2
  change (F (x, t)).2 = c at hval
  linarith

/-- For a compact source `M`, the critical set of `F.height` is compact (provided `1 ≤ n`). -/
theorem isCompact_criticalPoints_height [CompactSpace M] [IsManifold I ∞ M]
    (F : Concordance f g) (hn : 1 ≤ n) :
    IsCompact (criticalPoints (I.prod 𝓘(ℝ)) F.height) := by
  have hc : IsClosed (criticalPoints (I.prod 𝓘(ℝ)) F.height) :=
    isClosed_criticalPoints (F.contMDiff_height.of_le hn)
  have hsub : criticalPoints (I.prod 𝓘(ℝ)) F.height ⊆ (univ : Set M) ×ˢ Icc 0 1 :=
    (F.criticalPoints_height_subset_Ioo).trans (prod_mono_right Ioo_subset_Icc_self)
  exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hc hsub

/-- When `M` is compact and `F.height` is Morse (e.g., for a smooth concordance on `Circle`),
`F.height` has only finitely many critical points. -/
theorem finite_criticalPoints_height [CompactSpace M] [IsManifold I ∞ M] (F : Concordance f g)
    (hM : IsMorse (I.prod 𝓘(ℝ)) F.height) :
    (criticalPoints (I.prod 𝓘(ℝ)) F.height).Finite := by
  have hcomp : IsCompact (F.height ⁻¹' Icc 0 1) := by
    have : F.height ⁻¹' Icc 0 1 = (univ : Set M) ×ˢ Icc 0 1 := by
      ext ⟨x, t⟩
      simp only [mem_preimage, height_apply, F.isCollaredTrack.snd_apply_mem_Icc_iff,
        mem_prod, mem_univ, true_and]
    rw [this]
    exact isCompact_univ.prod isCompact_Icc
  have hfin := hM.finite_criticalPoints_inter hcomp
  refine hfin.subset fun ⟨x, t⟩ hp ↦ ⟨hp, ?_⟩
  change F.height (x, t) ∈ Icc 0 1
  have ht : t ∈ Ioo 0 1 := (F.criticalPoints_height_subset_Ioo hp).2
  exact Ioo_subset_Icc_self (F.isCollaredTrack.snd_apply_mem_Ioo x t ht)

end HeightCritical

section Operations

/-- The height function of `F.transDiffeomorph e` equals `F.height`. -/
@[simp]
theorem height_transDiffeomorph {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold J n P] (F : Concordance f g) (e : N ≃ₘ^n⟮J, J⟯ P) :
    (F.transDiffeomorph e).height = F.height := by
  funext ⟨x, t⟩
  simp [height_apply]

/-- The height function of `F.compDiffeomorph e` is `F.height ∘ (e × id)`. -/
@[simp]
theorem height_compDiffeomorph {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I n M'] (F : Concordance f g) (e : M' ≃ₘ^n⟮I, I⟯ M) :
    (F.compDiffeomorph e).height = F.height ∘ Prod.map e _root_.id := by
  funext ⟨x, t⟩
  simp [height_apply]

/-- The height function of `F.symm` sends `(x, t)` to `1 - F.height (x, 1 - t)`. -/
theorem height_symm [IsManifold I n M] [IsManifold J n N] (F : Concordance f g) (x : M) (t : ℝ) :
    F.symm.height (x, t) = 1 - F.height (x, 1 - t) := by
  simp [height_apply]

end Operations

end Height

/-! ### 3. Ribbon Concordance of Knots in Spheres -/

section Ribbon

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- A smooth concordance `F : Concordance K₀ K₁` between knots in `Sⁿ` is a **ribbon concordance**
(`K₀ ≤_r K₁`, written `K₁ ≥ K₀` in Gordon 1981) if its height function `F.height : S¹ × ℝ → ℝ`
is a Morse function (`TauCeti.IsMorse`) with no critical points of Morse index `2` (equivalently,
all critical points have index `0` or `1`, i.e., no local maxima). -/
def IsRibbonConcordance {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (F : Concordance K₀ K₁) : Prop :=
  IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height ∧
    ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
      manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p ≠ 2

/-- Definitional unfolding of `IsRibbonConcordance`. -/
theorem isRibbonConcordance_def {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (F : Concordance K₀ K₁) :
    F.IsRibbonConcordance ↔
      IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height ∧
        ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
          manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p ≠ 2 :=
  Iff.rfl

/-- Logical characterization of `IsRibbonConcordance`. -/
theorem isRibbonConcordance_iff {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (F : Concordance K₀ K₁) :
    F.IsRibbonConcordance ↔
      IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height ∧
        ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
          manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p ≠ 2 :=
  Iff.rfl

/-- The height function of a ribbon concordance is Morse. -/
theorem IsRibbonConcordance.isMorse_height {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    {F : Concordance K₀ K₁} (hF : F.IsRibbonConcordance) :
    IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height :=
  hF.1

/-- At every critical point of a ribbon concordance, the Morse index is strictly less than `2`. -/
theorem IsRibbonConcordance.manifoldMorseIndex_lt_two
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {F : Concordance K₀ K₁}
    (hF : F.IsRibbonConcordance) {p : Circle × ℝ}
    (hp : p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height) :
    manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p < 2 :=
  lt_of_le_of_ne (KnotTheory.Slice.manifoldMorseIndex_circleProdReal_le_two F.height p) (hF.2 p hp)

/-- At every critical point of a ribbon concordance, the Morse index is `0` or `1`. -/
theorem IsRibbonConcordance.manifoldMorseIndex_eq_zero_or_one
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {F : Concordance K₀ K₁}
    (hF : F.IsRibbonConcordance) {p : Circle × ℝ}
    (hp : p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height) :
    manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p = 0 ∨
      manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p = 1 := by
  have hlt := hF.manifoldMorseIndex_lt_two hp
  omega

/-- A smooth concordance is a ribbon concordance if and only if its height function is Morse and
every critical point has Morse index strictly less than `2`. -/
theorem isRibbonConcordance_iff_lt_two {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (F : Concordance K₀ K₁) :
    F.IsRibbonConcordance ↔
      IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height ∧
        ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
          manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p < 2 :=
  ⟨fun h ↦ ⟨h.1, fun _ hp ↦ h.manifoldMorseIndex_lt_two hp⟩,
   fun h ↦ ⟨h.1, fun p hp ↦ (h.2 p hp).ne⟩⟩

/-- A smooth concordance is a ribbon concordance if and only if its height function is Morse and
every critical point has Morse index `0` (local minimum) or `1` (saddle). -/
theorem isRibbonConcordance_iff_eq_zero_or_one
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (F : Concordance K₀ K₁) :
    F.IsRibbonConcordance ↔
      IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height ∧
        ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
          manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p = 0 ∨
            manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p = 1 :=
  ⟨fun h ↦ ⟨h.1, fun _ hp ↦ h.manifoldMorseIndex_eq_zero_or_one hp⟩,
   fun h ↦ ⟨h.1, fun p hp ↦ by rcases h.2 p hp with h0 | h1 <;> omega⟩⟩

/-- **Gordon's local-maximum characterization**: a smooth concordance `F : Concordance K₀ K₁` is
a ribbon concordance if and only if `F.height` is Morse and has **no local maxima** on `S¹ × ℝ`. -/
theorem isRibbonConcordance_iff_not_isLocalMax
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (F : Concordance K₀ K₁) :
    F.IsRibbonConcordance ↔
      IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height ∧ ∀ p : Circle × ℝ, ¬ IsLocalMax F.height p := by
  refine and_congr_right fun hM ↦ ?_
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 :=
    KnotTheory.Slice.finrank_circleProdReal
  constructor
  · intro hne p hmax
    obtain ⟨hcrit, hind⟩ :=
      (IsMorse.isLocalMax_iff_mem_criticalPoints_and_manifoldMorseIndex_eq_finrank hM).1 hmax
    rw [hdim] at hind
    exact hne p hcrit hind
  · intro hnomax p hcrit hind
    apply hnomax p
    exact (IsMorse.isLocalMax_iff_mem_criticalPoints_and_manifoldMorseIndex_eq_finrank hM).2
      ⟨hcrit, hdim.symm ▸ hind⟩

/-- A ribbon concordance has no local maxima of its height function. -/
theorem IsRibbonConcordance.not_isLocalMax
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {F : Concordance K₀ K₁}
    (hF : F.IsRibbonConcordance) (p : Circle × ℝ) :
    ¬ IsLocalMax F.height p :=
  ((isRibbonConcordance_iff_not_isLocalMax F).1 hF).2 p

/-- Ambient diffeomorphisms preserve the ribbon concordance property. -/
@[simp]
theorem isRibbonConcordance_transDiffeomorph_iff
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [Fact (finrank ℝ E' = n + 1)]
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (F : Concordance K₀ K₁)
    (e : sphere (0 : E) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ sphere (0 : E') 1) :
    (F.transDiffeomorph e).IsRibbonConcordance ↔ F.IsRibbonConcordance := by
  simp [IsRibbonConcordance, height_transDiffeomorph]

/-- Reparametrizing the circle by a smooth self-diffeomorphism preserves the ribbon concordance
property. -/
@[simp]
theorem isRibbonConcordance_compDiffeomorph_iff
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (F : Concordance K₀ K₁)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
    (F.compDiffeomorph e).IsRibbonConcordance ↔ F.IsRibbonConcordance := by
  let ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ), (𝓡 1).prod 𝓘(ℝ)⟯ (Circle × ℝ) :=
    e.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  have hheight : (F.compDiffeomorph e).height = F.height ∘ ψ := by
    funext ⟨x, t⟩
    simp [height_apply, ψ]
  rw [isRibbonConcordance_def, isRibbonConcordance_def, hheight,
    KnotTheory.Slice.isMorse_comp_diffeomorph_iff ψ]
  refine and_congr_right fun hM ↦ ⟨fun h p hp h2 ↦ ?_, fun h p hp h2 ↦ ?_⟩
  · have hloc := ψ.isLocalDiffeomorph (ψ.symm p)
    have hcrit' : ψ.symm p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) (F.height ∘ ψ) := by
      rw [hloc.mem_criticalPoints_comp_iff (by simp), ψ.apply_symm_apply]
      exact hp
    have hind := hloc.manifoldMorseIndex_comp (by simp)
      (hM.contMDiff.contMDiffAt.of_le (by simp)) (by simpa [ψ.apply_symm_apply] using hp)
    rw [ψ.apply_symm_apply] at hind
    exact h (ψ.symm p) hcrit' (hind.trans h2)
  · have hloc := ψ.isLocalDiffeomorph p
    have hcrit' : ψ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height :=
      (hloc.mem_criticalPoints_comp_iff (by simp)).1 hp
    have hind := hloc.manifoldMorseIndex_comp (by simp)
      (hM.contMDiff.contMDiffAt.of_le (by simp)) hcrit'
    exact h (ψ p) hcrit' (hind.symm.trans h2)

/-- Connected sum of two ribbon concordances in connected-sum position is a ribbon
concordance. -/
theorem IsRibbonConcordance.connectedSum
    {ι : ℂ →ₗᵢ[ℝ] E} {K₁ K₁' K₂ K₂' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    {F₁ : Concordance K₁ K₁'} {F₂ : Concordance K₂ K₂'}
    (hpos₁ : F₁.IsConnectedSumPosition ι) (hpos₂ : F₂.IsConnectedSumPosition ι)
    (hF₁ : F₁.IsRibbonConcordance) (hF₂ : F₂.IsRibbonConcordance) :
    (F₁.connectedSum F₂ hpos₁ hpos₂).IsRibbonConcordance := by
  have him : Continuous fun q : Circle × ℝ ↦ (q.1 : ℂ).im := by fun_prop
  let Upos : Set (Circle × ℝ) := {q | 0 < (q.1 : ℂ).im}
  let Uneg : Set (Circle × ℝ) := {q | (q.1 : ℂ).im < 0}
  have hUpos : IsOpen Upos := isOpen_lt continuous_const him
  have hUneg : IsOpen Uneg := isOpen_lt him continuous_const
  have heq_pos : EqOn (F₁.connectedSum F₂ hpos₁ hpos₂).height F₁.height Upos := fun ⟨z, t⟩ hq ↦ by
    rw [height_apply, Concordance.connectedSum_apply_of_im_nonneg hpos₁ hpos₂ hq.le, height_apply]
  let negC : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ), (𝓡 1).prod 𝓘(ℝ)⟯ (Circle × ℝ) :=
    (circleRotationHom (-1)).prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  have hnegC : ∀ q : Circle × ℝ, negC q = (-q.1, q.2) := fun ⟨z, t⟩ ↦
    Prod.ext (by simp [negC, circleRotationHom_apply_apply]) rfl
  have heq_neg : EqOn (F₁.connectedSum F₂ hpos₁ hpos₂).height (F₂.height ∘ negC) Uneg :=
    fun ⟨z, t⟩ hq ↦ by
      rw [Function.comp_apply, hnegC (z, t), height_apply,
        Concordance.connectedSum_apply_of_im_neg hpos₁ hpos₂ hq, height_apply]
      rfl
  have hev_snd_of_im_zero : ∀ p : Circle × ℝ, (p.1 : ℂ).im = 0 →
      (F₁.connectedSum F₂ hpos₁ hpos₂).height =ᶠ[𝓝 p] Prod.snd := fun p hp ↦ by
    have hev1 := hpos₁.eventuallyEq_prodMap hp.le
    have hcont_neg : Continuous fun q : Circle × ℝ ↦ (-q.1, q.2) := by fun_prop
    have hev2 : (fun q : Circle × ℝ ↦ (F₂ (-q.1, q.2)).2) =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [(hcont_neg.tendsto p).eventually
        (hpos₂.eventuallyEq_prodMap (p := (-p.1, p.2)) (by simpa using hp.ge))] with q hq
      rw [hq]
      rfl
    have hev1' : (fun q : Circle × ℝ ↦ (F₁ q).2) =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [hev1] with q hq
      rw [hq]
      rfl
    filter_upwards [hev1', hev2] with q hq1 hq2
    rcases le_or_gt 0 (q.1 : ℂ).im with hq | hq
    · rw [height_apply, Concordance.connectedSum_apply_of_im_nonneg hpos₁ hpos₂ hq]
      exact hq1
    · rw [height_apply, Concordance.connectedSum_apply_of_im_neg hpos₁ hpos₂ hq]
      exact hq2
  have hM_neg : IsMorse ((𝓡 1).prod 𝓘(ℝ)) (F₂.height ∘ negC) :=
    (KnotTheory.Slice.isMorse_comp_diffeomorph_iff negC F₂.height).2 hF₂.1
  have hM : IsMorse ((𝓡 1).prod 𝓘(ℝ)) (F₁.connectedSum F₂ hpos₁ hpos₂).height := by
    rw [← isMorseOn_univ]
    refine isMorseOn_of_forall_exists_mem_nhds fun p _ ↦ ?_
    rcases lt_trichotomy (p.1 : ℂ).im 0 with hp | hp | hp
    · exact ⟨Uneg, hUneg.mem_nhds hp, (hM_neg.isMorseOn Uneg).congr hUneg heq_neg⟩
    · obtain ⟨V, hVp, hVeq⟩ := eventuallyEq_iff_exists_mem.1 (hev_snd_of_im_zero p hp)
      obtain ⟨W, hWV, hWo, hWp⟩ := _root_.mem_nhds_iff.mp hVp
      exact ⟨W, hWo.mem_nhds hWp,
        (KnotTheory.Slice.isMorse_snd.isMorseOn W).congr hWo (fun q hq ↦ hVeq (hWV hq))⟩
    · exact ⟨Upos, hUpos.mem_nhds hp, (hF₁.1.isMorseOn Upos).congr hUpos heq_pos⟩
  refine ⟨hM, fun p hp h2 ↦ ?_⟩
  rcases lt_trichotomy (p.1 : ℂ).im 0 with hp0 | hp0 | hp0
  · have hev : (F₁.connectedSum F₂ hpos₁ hpos₂).height =ᶠ[𝓝 p] (F₂.height ∘ negC) :=
      eventuallyEq_of_mem (hUneg.mem_nhds hp0) heq_neg
    have hcrit := (KnotTheory.Slice.mem_criticalPoints_congr_of_eventuallyEq hev).1 hp
    rw [manifoldMorseIndex_congr_of_eventuallyEq hev] at h2
    have hloc := negC.isLocalDiffeomorph p
    have hcrit2 : negC p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F₂.height :=
      (hloc.mem_criticalPoints_comp_iff (by simp)).1 hcrit
    have hind2 := hloc.manifoldMorseIndex_comp (by simp)
      (hF₂.1.contMDiff.contMDiffAt.of_le (by simp)) hcrit2
    exact hF₂.2 (negC p) hcrit2 (hind2.symm.trans h2)
  · exact KnotTheory.Slice.notMem_criticalPoints_snd p
      ((KnotTheory.Slice.mem_criticalPoints_congr_of_eventuallyEq
        (hev_snd_of_im_zero p hp0)).1 hp)
  · have hev : (F₁.connectedSum F₂ hpos₁ hpos₂).height =ᶠ[𝓝 p] F₁.height :=
      eventuallyEq_of_mem (hUpos.mem_nhds hp0) heq_pos
    have hcrit := (KnotTheory.Slice.mem_criticalPoints_congr_of_eventuallyEq hev).1 hp
    rw [manifoldMorseIndex_congr_of_eventuallyEq hev] at h2
    exact hF₁.2 p hcrit h2

private theorem height_symm_eq_comp
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (F : Concordance K₀ K₁) :
    F.symm.height = (fun y : ℝ ↦ 1 - y) ∘ (F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) := by
  funext ⟨w, s⟩
  rw [Function.comp_apply, Function.comp_apply,
    KnotTheory.Slice.reverseTimeDiffeomorph_apply, height_symm]

/-- Reversing a concordance sends critical points `(z, t)` of `F.height` to critical points
`(z, 1 - t)` of `F.symm.height`, and complements their Morse indices in dimension `2`. -/
theorem mem_criticalPoints_symm_height_iff
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (F : Concordance K₀ K₁)
    (z : Circle) (t : ℝ) :
    (z, t) ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.symm.height ↔
      (z, 1 - t) ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height := by
  rw [height_symm_eq_comp]
  have hdiff : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ)
      (F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) (z, t) :=
    ((F.contMDiff_height.comp KnotTheory.Slice.reverseTimeDiffeomorph.contMDiff).contMDiffAt
      |>.mdifferentiableAt (by simp))
  have hd : deriv (fun y : ℝ ↦ 1 - y)
      ((F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) (z, t)) ≠ 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ)
        ((F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) (z, t)) := by
      simpa using (hasDerivAt_id _).const_sub (1 : ℝ)
    rw [h1.deriv]
    norm_num
  rw [mem_criticalPoints_scalar_comp_iff hdiff hd]
  have hloc := KnotTheory.Slice.reverseTimeDiffeomorph.isLocalDiffeomorph (z, t)
  rw [hloc.mem_criticalPoints_comp_iff (by simp),
    KnotTheory.Slice.reverseTimeDiffeomorph_apply]

/-- At a critical point `(z, t)` of `F.symm.height`, the Morse indices of `F.symm.height` at
`(z, t)` and `F.height` at `(z, 1 - t)` sum to `2` (provided `F.height` is Morse). -/
theorem manifoldMorseIndex_symm_height_add
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (F : Concordance K₀ K₁)
    (hM : IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height) {z : Circle} {t : ℝ}
    (hp : (z, t) ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.symm.height) :
    manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.symm.height (z, t) +
      manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height (z, 1 - t) = 2 := by
  have hp0 : (z, 1 - t) ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height :=
    (mem_criticalPoints_symm_height_iff F z t).1 hp
  have hM1 : IsMorse ((𝓡 1).prod 𝓘(ℝ))
      (F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) :=
    (KnotTheory.Slice.isMorse_comp_diffeomorph_iff
      KnotTheory.Slice.reverseTimeDiffeomorph F.height).2 hM
  have hloc := KnotTheory.Slice.reverseTimeDiffeomorph.isLocalDiffeomorph (z, t)
  have hp1 : (z, t) ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ))
      (F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) := by
    rw [hloc.mem_criticalPoints_comp_iff (by simp),
      KnotTheory.Slice.reverseTimeDiffeomorph_apply]
    exact hp0
  have hnondeg1 := hM1.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp1
  have hphi : ContDiffAt ℝ 2 (fun y : ℝ ↦ 1 - y)
      ((F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) (z, t)) :=
    contDiffAt_const.sub contDiffAt_id
  have hphi' : deriv (fun y : ℝ ↦ 1 - y)
      ((F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) (z, t)) < 0 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ)
        ((F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) (z, t)) := by
      simpa using (hasDerivAt_id _).const_sub (1 : ℝ)
    rw [h1.deriv]
    norm_num
  have hsum := hnondeg1.manifoldMorseIndex_scalar_comp_add_manifoldMorseIndex_eq_finrank hphi hphi'
  have hind := hloc.manifoldMorseIndex_comp (by simp)
    (hM.contMDiff.contMDiffAt.of_le (by simp))
    ((KnotTheory.Slice.reverseTimeDiffeomorph_apply z t).symm ▸ hp0)
  rw [KnotTheory.Slice.reverseTimeDiffeomorph_apply] at hind
  rw [← height_symm_eq_comp, hind, KnotTheory.Slice.finrank_circleProdReal] at hsum
  exact hsum

/-- A reversed concordance `F.symm` is a ribbon concordance if and only if `F.height` is Morse
with no critical points of Morse index `0` (no local minima). -/
theorem isRibbonConcordance_symm_iff_forall_ne_zero
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (F : Concordance K₀ K₁) :
    F.symm.IsRibbonConcordance ↔
      IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height ∧
        ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height,
          manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p ≠ 0 := by
  have hM_iff : IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.symm.height ↔
      IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height := by
    have hphi : ∀ p : Circle × ℝ,
        ContDiffAt ℝ ∞ (fun y : ℝ ↦ 1 - y)
          ((F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) p) :=
      fun _ ↦ contDiffAt_const.sub contDiffAt_id
    have hphi' : ∀ p : Circle × ℝ,
        deriv (fun y : ℝ ↦ 1 - y)
          ((F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) p) ≠ 0 :=
      fun p ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ)
            ((F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph) p) := by
          simpa using (hasDerivAt_id _).const_sub (1 : ℝ)
        rw [h1.deriv]
        norm_num
    constructor
    · intro hs
      have h1 : IsMorse ((𝓡 1).prod 𝓘(ℝ)) ((fun y : ℝ ↦ 1 - y) ∘ F.symm.height) :=
        hs.scalar_comp (fun _ ↦ contDiffAt_const.sub contDiffAt_id) (fun p ↦ by
          have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) (F.symm.height p) := by
            simpa using (hasDerivAt_id _).const_sub (1 : ℝ)
          rw [h1.deriv]
          norm_num)
      have h2 : (fun y : ℝ ↦ 1 - y) ∘ F.symm.height =
          F.height ∘ KnotTheory.Slice.reverseTimeDiffeomorph := by
        funext ⟨w, s⟩
        simp only [Function.comp_apply, KnotTheory.Slice.reverseTimeDiffeomorph_apply,
          height_symm, sub_sub_cancel]
      rw [h2, KnotTheory.Slice.isMorse_comp_diffeomorph_iff
        KnotTheory.Slice.reverseTimeDiffeomorph] at h1
      exact h1
    · intro hM
      rw [height_symm_eq_comp]
      exact ((KnotTheory.Slice.isMorse_comp_diffeomorph_iff
        KnotTheory.Slice.reverseTimeDiffeomorph F.height).2 hM).scalar_comp hphi hphi'
  rw [isRibbonConcordance_def, hM_iff]
  refine and_congr_right fun hM ↦ ⟨fun hs ⟨z, t⟩ hcrit h0 ↦ ?_, fun h0 ⟨z, t⟩ hcrit h2 ↦ ?_⟩
  · have hcrit' : (z, 1 - t) ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.symm.height := by
      rw [mem_criticalPoints_symm_height_iff, sub_sub_cancel]
      exact hcrit
    have hsum := manifoldMorseIndex_symm_height_add F hM hcrit'
    rw [sub_sub_cancel, h0] at hsum
    exact hs (z, 1 - t) hcrit' (by omega)
  · have hcrit' := (mem_criticalPoints_symm_height_iff F z t).1 hcrit
    have hsum := manifoldMorseIndex_symm_height_add F hM hcrit
    rw [h2] at hsum
    exact h0 (z, 1 - t) hcrit' (by omega)

end Ribbon

end TauCeti.SmoothEmbedding.Concordance

/-! ### 4. Preorder, Operations, Ribbon Knots, and Witnesses -/

namespace KnotTheory.Slice

open TauCeti TauCeti.SmoothEmbedding TauCeti.SmoothCircleEmbedding

section OperationsAndPreorder

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} {f g : SmoothEmbedding I J n M N}

/-- The height function of the constant concordance `Concordance.refl f` is `Prod.snd`. -/
@[simp]
theorem height_refl [IsManifold I n M] [IsManifold J n N] (f : SmoothEmbedding I J n M N) :
    (Concordance.refl f).height = Prod.snd := by
  funext ⟨x, t⟩
  simp [Concordance.height_apply]

/-- The height function of `Concordance.ofDiffeotopy` is `Prod.snd`. -/
@[simp]
theorem height_ofDiffeotopy [IsManifold I n M] [IsManifold J n N] (hn : n ≤ ∞)
    (Φ : Diffeotopy J n N) (f : SmoothEmbedding I J n M N) :
    (Concordance.ofDiffeotopy hn Φ f).height = Prod.snd := by
  funext ⟨x, t⟩
  simp [Concordance.height_apply]

/-- The height function of `Concordance.ofSourceDiffeotopy` is `Prod.snd`. -/
@[simp]
theorem height_ofSourceDiffeotopy [IsManifold I n M] [IsManifold J n N] (hn : n ≤ ∞)
    (Ψ : Diffeotopy I n M) (f : SmoothEmbedding I J n M N) :
    (Concordance.ofSourceDiffeotopy hn Ψ f).height = Prod.snd := by
  funext ⟨x, t⟩
  simp [Concordance.height_apply]

/-- The height function of `Concordance.ofDiffeotopies` is `Prod.snd`. -/
@[simp]
theorem height_ofDiffeotopies [IsManifold I n M] [IsManifold J n N] (hn : n ≤ ∞)
    (Φ : Diffeotopy J n N) (Ψ : Diffeotopy I n M) (f : SmoothEmbedding I J n M N) :
    (Concordance.ofDiffeotopies hn Φ Ψ f).height = Prod.snd := by
  funext ⟨x, t⟩
  simp [Concordance.height_apply]

/-- The height function of `Concordance.ofSmoothIsotopy` is `Prod.snd`. -/
@[simp]
theorem height_ofSmoothIsotopy [FiniteDimensional ℝ E'] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] [CompactSpace M] [T2Space N]
    (Φ : SmoothIsotopy f.toContMDiffMap g.toContMDiffMap) (hn : 1 ≤ n) (hn' : n ≤ ∞) :
    (Concordance.ofSmoothIsotopy Φ hn hn').height = Prod.snd := by
  funext ⟨x, t⟩
  simp [Concordance.height_apply]

end OperationsAndPreorder

section RibbonSphere

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- Any concordance whose height function has no critical points (e.g. product, diffeotopy, or
isotopy traces) is a ribbon concordance. -/
theorem isRibbonConcordance_of_criticalPoints_eq_empty
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {F : Concordance K₀ K₁}
    (hM : IsMorse ((𝓡 1).prod 𝓘(ℝ)) F.height)
    (hempty : criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height = ∅) :
    F.IsRibbonConcordance :=
  ⟨hM, fun p hp ↦ by simp [hempty] at hp⟩

/-- The constant concordance `Concordance.refl K` is a ribbon concordance. -/
theorem isRibbonConcordance_refl (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    (Concordance.refl K).IsRibbonConcordance := by
  refine ⟨by rw [height_refl]; exact isMorse_snd, fun p hp ↦ ?_⟩
  rw [height_refl] at hp
  exact absurd hp (notMem_criticalPoints_snd p)

/-- The trace `Concordance.ofDiffeotopy` of an ambient diffeotopy is a ribbon concordance. -/
theorem isRibbonConcordance_ofDiffeotopy
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1))
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    (Concordance.ofDiffeotopy (le_rfl : (∞ : ℕ∞ω) ≤ ∞) Φ K).IsRibbonConcordance := by
  refine ⟨by rw [height_ofDiffeotopy]; exact isMorse_snd, fun p hp ↦ ?_⟩
  rw [height_ofDiffeotopy] at hp
  exact absurd hp (notMem_criticalPoints_snd p)

/-- The trace `Concordance.ofSourceDiffeotopy` of a circle diffeotopy is a ribbon concordance. -/
theorem isRibbonConcordance_ofSourceDiffeotopy
    (Ψ : Diffeotopy (𝓡 1) ∞ Circle)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    (Concordance.ofSourceDiffeotopy (le_rfl : (∞ : ℕ∞ω) ≤ ∞) Ψ K).IsRibbonConcordance := by
  refine ⟨by rw [height_ofSourceDiffeotopy]; exact isMorse_snd, fun p hp ↦ ?_⟩
  rw [height_ofSourceDiffeotopy] at hp
  exact absurd hp (notMem_criticalPoints_snd p)

/-- The joint trace `Concordance.ofDiffeotopies` is a ribbon concordance. -/
theorem isRibbonConcordance_ofDiffeotopies
    (Φ : Diffeotopy (𝓡 n) ∞ (sphere (0 : E) 1)) (Ψ : Diffeotopy (𝓡 1) ∞ Circle)
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    (Concordance.ofDiffeotopies (le_rfl : (∞ : ℕ∞ω) ≤ ∞) Φ Ψ K).IsRibbonConcordance := by
  refine ⟨by rw [height_ofDiffeotopies]; exact isMorse_snd, fun p hp ↦ ?_⟩
  rw [height_ofDiffeotopies] at hp
  exact absurd hp (notMem_criticalPoints_snd p)

/-- The collared trace `Concordance.ofSmoothIsotopy` of a smooth isotopy is a ribbon
concordance. -/
theorem isRibbonConcordance_ofSmoothIsotopy
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (Φ : SmoothIsotopy K₀.toContMDiffMap K₁.toContMDiffMap) :
    (Concordance.ofSmoothIsotopy Φ (by simp) (le_rfl : (∞ : ℕ∞ω) ≤ ∞)).IsRibbonConcordance := by
  refine ⟨by rw [height_ofSmoothIsotopy]; exact isMorse_snd, fun p hp ↦ ?_⟩
  rw [height_ofSmoothIsotopy] at hp
  exact absurd hp (notMem_criticalPoints_snd p)

private theorem isRibbonConcordance_trans_half {h : Circle × ℝ → ℝ}
    (hh : IsMorse ((𝓡 1).prod 𝓘(ℝ)) h)
    (hno2 : ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) h,
      manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) h p ≠ 2)
    (a b : ℝ) (ha : 0 < a) (c : ℝ) :
    let ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ), (𝓡 1).prod 𝓘(ℝ)⟯ (Circle × ℝ) :=
      (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (Diffeomorph.smulAdd ∞ a b ha.ne')
    let g : Circle × ℝ → ℝ := fun p ↦ (h (ψ p) + c) / 3
    IsMorse ((𝓡 1).prod 𝓘(ℝ)) g ∧
      ∀ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) g,
        manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) g p ≠ 2 := by
  intro ψ g
  let φ : ℝ → ℝ := fun y ↦ (y + c) / 3
  have hg_eq : g = φ ∘ (h ∘ ψ) := rfl
  have hM1 : IsMorse ((𝓡 1).prod 𝓘(ℝ)) (h ∘ ψ) := (isMorse_comp_diffeomorph_iff ψ h).2 hh
  have hφ : ∀ p : Circle × ℝ, ContDiffAt ℝ ∞ φ ((h ∘ ψ) p) := fun _ ↦
    ((contDiffAt_id.add contDiffAt_const).div_const 3)
  have hφ' : ∀ p : Circle × ℝ, deriv φ ((h ∘ ψ) p) ≠ 0 := fun p ↦ by
    have hd : HasDerivAt φ (1 / 3 : ℝ) ((h ∘ ψ) p) := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y + c) 1 ((h ∘ ψ) p) := (hasDerivAt_id _).add_const c
      simpa [φ] using h1.div_const 3
    rw [hd.deriv]
    norm_num
  have hM2 : IsMorse ((𝓡 1).prod 𝓘(ℝ)) g := by
    rw [hg_eq]
    exact hM1.scalar_comp hφ hφ'
  refine ⟨hM2, fun p hp h2 ↦ ?_⟩
  have hloc := ψ.isLocalDiffeomorph p
  have hp1 : p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) (h ∘ ψ) := by
    rw [hg_eq] at hp
    exact (mem_criticalPoints_scalar_comp_iff
      (hM1.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (hφ' p)).1 hp
  have hp0 : ψ p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) h :=
    (hloc.mem_criticalPoints_comp_iff (by simp)).1 hp1
  have hnondeg1 := hM1.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp1
  have hd_neg : deriv (fun y ↦ -φ y) ((h ∘ ψ) p) < 0 := by
    have hd : HasDerivAt (fun y ↦ -φ y) (-(1 / 3 : ℝ)) ((h ∘ ψ) p) :=
      (((hasDerivAt_id _).add_const c).div_const 3).fun_neg
    rw [hd.deriv]
    norm_num
  have hsum_neg := hnondeg1.manifoldMorseIndex_scalar_comp_add_manifoldMorseIndex_eq_finrank
    (φ := fun y ↦ -φ y) ((hφ p).neg.of_le (by simp)) hd_neg
  have hsum_g := (hM2.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    hp).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  have hneg_eq : (-g) = (fun y ↦ -φ y) ∘ (h ∘ ψ) := rfl
  rw [← hneg_eq] at hsum_neg
  have hind_eq : manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) g p =
      manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) (h ∘ ψ) p := by omega
  have hind_comp := hloc.manifoldMorseIndex_comp (by simp)
    (hh.contMDiff.contMDiffAt.of_le (by simp)) hp0
  exact hno2 (ψ p) hp0 (hind_comp.symm.trans (hind_eq.symm.trans h2))

/-- **Stacking two ribbon concordances produces a ribbon concordance.** If `F : Concordance K₀ K₁`
and `G : Concordance K₁ K₂` are ribbon concordances, then `F.trans G : Concordance K₀ K₂` is also
a ribbon concordance. -/
theorem isRibbonConcordance_trans
    {K₀ K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    {F : Concordance K₀ K₁} {G : Concordance K₁ K₂}
    (hF : F.IsRibbonConcordance) (hG : G.IsRibbonConcordance) :
    (F.trans G).IsRibbonConcordance := by
  let U₁ : Set (Circle × ℝ) := {p | p.2 < 2 / 3}
  let U₂ : Set (Circle × ℝ) := {p | 1 / 3 < p.2}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_snd continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_snd
  let ψ₁ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ), (𝓡 1).prod 𝓘(ℝ)⟯ (Circle × ℝ) :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (Diffeomorph.smulAdd ∞ 3 0 (by norm_num))
  let ψ₂ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ), (𝓡 1).prod 𝓘(ℝ)⟯ (Circle × ℝ) :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (Diffeomorph.smulAdd ∞ 3 (-2) (by norm_num))
  let g₁ : Circle × ℝ → ℝ := fun p ↦ (F.height (ψ₁ p) + 0) / 3
  let g₂ : Circle × ℝ → ℝ := fun p ↦ (G.height (ψ₂ p) + 2) / 3
  have heq₁ : EqOn (F.trans G).height g₁ U₁ := fun ⟨z, t⟩ ht ↦ by
    have hst := F.isCollaredTrack.stack_eqOn_lower G.isCollaredTrack ht
    have hψ : ψ₁ (z, t) = (z, 3 * t) :=
      Prod.ext rfl (by simp [ψ₁, Diffeomorph.smulAdd_apply])
    rw [Concordance.height_apply, Concordance.coe_trans, hst, TauCeti.conjTime_apply]
    simp only [g₁, hψ, Concordance.height_apply, add_zero, sub_zero]
  have heq₂ : EqOn (F.trans G).height g₂ U₂ := fun ⟨z, t⟩ ht ↦ by
    have hst := F.isCollaredTrack.stack_eqOn_upper G.isCollaredTrack ht
    have hψ : ψ₂ (z, t) = (z, 3 * t + (-2)) :=
      Prod.ext rfl (by simp [ψ₂, Diffeomorph.smulAdd_apply])
    rw [Concordance.height_apply, Concordance.coe_trans, hst, TauCeti.conjTime_apply]
    simp only [g₂, hψ, Concordance.height_apply, sub_neg_eq_add]
  have hg₁_m := isRibbonConcordance_trans_half hF.1 hF.2 3 0 (by norm_num) 0
  have hg₂_m := isRibbonConcordance_trans_half hG.1 hG.2 3 (-2) (by norm_num) 2
  have hg₁ : IsMorse ((𝓡 1).prod 𝓘(ℝ)) g₁ := hg₁_m.1
  have hg₂ : IsMorse ((𝓡 1).prod 𝓘(ℝ)) g₂ := hg₂_m.1
  have hM : IsMorse ((𝓡 1).prod 𝓘(ℝ)) (F.trans G).height := by
    rw [← isMorseOn_univ]
    refine isMorseOn_of_forall_exists_mem_nhds fun p _ ↦ ?_
    rcases lt_or_ge p.2 (2 / 3) with hp | hp
    · exact ⟨U₁, hU₁.mem_nhds hp, (hg₁.isMorseOn U₁).congr hU₁ heq₁⟩
    · have hp2 : 1 / 3 < p.2 := by linarith
      exact ⟨U₂, hU₂.mem_nhds hp2, (hg₂.isMorseOn U₂).congr hU₂ heq₂⟩
  refine ⟨hM, fun p hp h2 ↦ ?_⟩
  rcases lt_or_ge p.2 (2 / 3) with hp1 | hp1
  · have hev : (F.trans G).height =ᶠ[𝓝 p] g₁ := eventuallyEq_of_mem (hU₁.mem_nhds hp1) heq₁
    have hcrit := (mem_criticalPoints_congr_of_eventuallyEq hev).1 hp
    rw [manifoldMorseIndex_congr_of_eventuallyEq hev] at h2
    exact hg₁_m.2 p hcrit h2
  · have hp2 : 1 / 3 < p.2 := by linarith
    have hev : (F.trans G).height =ᶠ[𝓝 p] g₂ := eventuallyEq_of_mem (hU₂.mem_nhds hp2) heq₂
    have hcrit := (mem_criticalPoints_congr_of_eventuallyEq hev).1 hp
    rw [manifoldMorseIndex_congr_of_eventuallyEq hev] at h2
    exact hg₂_m.2 p hcrit h2

/-- **Sharpness of the no-local-maxima condition**: if a Morse concordance `F` has a critical
point of index `0` (a local minimum), then its reversal `F.symm` is **not** a ribbon
concordance. -/
theorem not_isRibbonConcordance_symm_of_exists_index_zero
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} {F : Concordance K₀ K₁}
    {p : Circle × ℝ} (hp : p ∈ criticalPoints ((𝓡 1).prod 𝓘(ℝ)) F.height)
    (h0 : manifoldMorseIndex ((𝓡 1).prod 𝓘(ℝ)) F.height p = 0) :
    ¬ F.symm.IsRibbonConcordance := fun hsymm ↦
  ((Concordance.isRibbonConcordance_symm_iff_forall_ne_zero F).1 hsymm).2 p hp h0

/-- `K₀` is **ribbon concordant** to `K₁` (`K₀ ≤_r K₁`, written `K₁ ≥ K₀` in Gordon 1981) if
there exists a smooth ribbon concordance `F : Concordance K₀ K₁` (i.e., a collared concordance
whose height function is Morse with no critical points of index `2`). -/
def RibbonConcordant (K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : Prop :=
  ∃ F : Concordance K₀ K₁, F.IsRibbonConcordance

/-- Definitional unfolding of `RibbonConcordant`. -/
theorem ribbonConcordant_def (K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    RibbonConcordant K₀ K₁ ↔ ∃ F : Concordance K₀ K₁, F.IsRibbonConcordance :=
  Iff.rfl

/-- Logical characterization of `RibbonConcordant`. -/
theorem ribbonConcordant_iff (K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    RibbonConcordant K₀ K₁ ↔ ∃ F : Concordance K₀ K₁, F.IsRibbonConcordance :=
  Iff.rfl

/-- A ribbon concordance witnesses `RibbonConcordant`. -/
theorem RibbonConcordant.of_isRibbonConcordance
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    {F : Concordance K₀ K₁} (hF : F.IsRibbonConcordance) :
    RibbonConcordant K₀ K₁ :=
  ⟨F, hF⟩

/-- Ribbon concordance implies smooth concordance. -/
theorem RibbonConcordant.concordant
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : RibbonConcordant K₀ K₁) : Concordant K₀ K₁ :=
  let ⟨F, _⟩ := h
  Concordant.of_concordance F

/-- Ribbon concordance implies topological concordance with tangential model `ℝ¹` and
complementary normal model `ℝⁿ⁻¹`. -/
theorem RibbonConcordant.topologicallyConcordant
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : RibbonConcordant K₀ K₁) :
    TopologicallyConcordant (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin (n - 1))) K₀ K₁ :=
  h.concordant.topologicallyConcordant

/-- Ribbon concordant knots are topologically slice together. -/
theorem RibbonConcordant.isTopologicallySlice_iff
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : RibbonConcordant K₀ K₁) :
    IsTopologicallySlice K₀ ↔ IsTopologicallySlice K₁ :=
  h.concordant.isTopologicallySlice_iff

/-- Ribbon concordance is reflexive (`K ≤_r K`). -/
@[refl]
theorem RibbonConcordant.refl (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    RibbonConcordant K K :=
  ⟨Concordance.refl K, isRibbonConcordance_refl K⟩

/-- Ribbon concordance is transitive (`K₀ ≤_r K₁ → K₁ ≤_r K₂ → K₀ ≤_r K₂`). -/
@[trans]
theorem RibbonConcordant.trans
    {K₀ K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h₀₁ : RibbonConcordant K₀ K₁) (h₁₂ : RibbonConcordant K₁ K₂) :
    RibbonConcordant K₀ K₂ := by
  obtain ⟨F, hF⟩ := h₀₁
  obtain ⟨G, hG⟩ := h₁₂
  exact ⟨F.trans G, isRibbonConcordance_trans hF hG⟩

/-- Smoothly ambient-isotopic knots are ribbon concordant in both directions. -/
theorem RibbonConcordant.of_smoothAmbientIsotopic
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : SmoothEmbedding.SmoothAmbientIsotopic K₀ K₁) : RibbonConcordant K₀ K₁ := by
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.mp h
  have hK : K₀.transDiffeomorph Φ.final = K₁ := SmoothEmbedding.ext fun x ↦ by simp [hΦ x]
  rw [← hK]
  exact ⟨Concordance.ofDiffeotopy (le_rfl : (∞ : ℕ∞ω) ≤ ∞) Φ K₀,
    isRibbonConcordance_ofDiffeotopy Φ K₀⟩

/-- Smoothly isotopic knots are ribbon concordant. -/
theorem RibbonConcordant.of_smoothIsotopic
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : SmoothIsotopic K₀.toContMDiffMap K₁.toContMDiffMap) : RibbonConcordant K₀ K₁ := by
  obtain ⟨Φ⟩ := smoothIsotopic_def.mp h
  exact ⟨Concordance.ofSmoothIsotopy Φ (by simp) (le_rfl : (∞ : ℕ∞ω) ≤ ∞),
    isRibbonConcordance_ofSmoothIsotopy Φ⟩

/-- An ambient diffeomorphism preserves ribbon concordance. -/
theorem RibbonConcordant.transDiffeomorph
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [Fact (finrank ℝ E' = n + 1)]
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : RibbonConcordant K₀ K₁)
    (e : sphere (0 : E) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ sphere (0 : E') 1) :
    RibbonConcordant (K₀.transDiffeomorph e) (K₁.transDiffeomorph e) :=
  let ⟨F, hF⟩ := h
  ⟨F.transDiffeomorph e, (Concordance.isRibbonConcordance_transDiffeomorph_iff F e).2 hF⟩

/-- An ambient linear isometry equivalence preserves ribbon concordance. -/
theorem RibbonConcordant.mapLinearIsometryEquiv
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [Fact (finrank ℝ E' = n + 1)]
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : RibbonConcordant K₀ K₁) (e : E ≃ₗᵢ[ℝ] E') :
    RibbonConcordant
      (K₀.transDiffeomorph (e.unitSphereDiffeomorph (n := n) (k := n) ∞))
      (K₁.transDiffeomorph (e.unitSphereDiffeomorph (n := n) (k := n) ∞)) :=
  h.transDiffeomorph (e.unitSphereDiffeomorph (n := n) (k := n) ∞)

/-- Reparametrizing the circle by a smooth diffeomorphism preserves ribbon concordance. -/
theorem RibbonConcordant.compDiffeomorph
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (h : RibbonConcordant K₀ K₁) (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
    RibbonConcordant (K₀.compDiffeomorph e) (K₁.compDiffeomorph e) :=
  let ⟨F, hF⟩ := h
  ⟨F.compDiffeomorph e, (Concordance.isRibbonConcordance_compDiffeomorph_iff F e).2 hF⟩

/-- Rotating both knots preserves ribbon concordance. -/
@[simp]
theorem ribbonConcordant_rotate_iff
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (a : Circle) :
    RibbonConcordant (K₀.rotate a) (K₁.rotate a) ↔ RibbonConcordant K₀ K₁ := by
  have hr₀ : K₀.rotate a = K₀.compDiffeomorph (circleRotationHom a) :=
    SmoothEmbedding.ext fun x ↦ by
      simp [SmoothCircleEmbedding.rotate_apply, SmoothEmbedding.compDiffeomorph_apply,
        circleRotationHom_apply_apply]
  have hr₁ : K₁.rotate a = K₁.compDiffeomorph (circleRotationHom a) :=
    SmoothEmbedding.ext fun x ↦ by
      simp [SmoothCircleEmbedding.rotate_apply, SmoothEmbedding.compDiffeomorph_apply,
        circleRotationHom_apply_apply]
  constructor
  · intro h
    have h' := h.compDiffeomorph (circleRotationHom a⁻¹)
    have h0 : (K₀.rotate a).compDiffeomorph (circleRotationHom a⁻¹) = K₀ :=
      SmoothEmbedding.ext fun x ↦ by
        rw [SmoothEmbedding.compDiffeomorph_apply, SmoothCircleEmbedding.rotate_apply,
          circleRotationHom_apply_apply, mul_inv_cancel_left]
    have h1 : (K₁.rotate a).compDiffeomorph (circleRotationHom a⁻¹) = K₁ :=
      SmoothEmbedding.ext fun x ↦ by
        rw [SmoothEmbedding.compDiffeomorph_apply, SmoothCircleEmbedding.rotate_apply,
          circleRotationHom_apply_apply, mul_inv_cancel_left]
    rwa [h0, h1] at h'
  · intro h
    rw [hr₀, hr₁]
    exact h.compDiffeomorph (circleRotationHom a)

/-- Reversing the orientation of both knots preserves ribbon concordance. -/
@[simp]
theorem ribbonConcordant_reverse_iff
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} :
    RibbonConcordant K₀.reverse K₁.reverse ↔ RibbonConcordant K₀ K₁ := by
  have hr₀ : K₀.reverse = K₀.compDiffeomorph circleReflection :=
    SmoothEmbedding.ext fun x ↦ by
      simp [SmoothCircleEmbedding.reverse_apply, SmoothEmbedding.compDiffeomorph_apply,
        circleReflection_apply]
  have hr₁ : K₁.reverse = K₁.compDiffeomorph circleReflection :=
    SmoothEmbedding.ext fun x ↦ by
      simp [SmoothCircleEmbedding.reverse_apply, SmoothEmbedding.compDiffeomorph_apply,
        circleReflection_apply]
  constructor
  · intro h
    have h' := h.compDiffeomorph circleReflection
    have h0 : K₀.reverse.compDiffeomorph circleReflection = K₀ :=
      SmoothEmbedding.ext fun x ↦ by
        simp [SmoothCircleEmbedding.reverse_apply, SmoothEmbedding.compDiffeomorph_apply,
          circleReflection_apply]
    have h1 : K₁.reverse.compDiffeomorph circleReflection = K₁ :=
      SmoothEmbedding.ext fun x ↦ by
        simp [SmoothCircleEmbedding.reverse_apply, SmoothEmbedding.compDiffeomorph_apply,
          circleReflection_apply]
    rwa [h0, h1] at h'
  · intro h
    rw [hr₀, hr₁]
    exact h.compDiffeomorph circleReflection

/-- Connected sum respects ribbon concordance in connected-sum position. -/
theorem RibbonConcordant.connectedSum
    {ι : ℂ →ₗᵢ[ℝ] E} {K₁ K₁' K₂ K₂' : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    {F₁ : Concordance K₁ K₁'} {F₂ : Concordance K₂ K₂'}
    (hpos₁ : F₁.IsConnectedSumPosition ι) (hpos₂ : F₂.IsConnectedSumPosition ι)
    (hF₁ : F₁.IsRibbonConcordance) (hF₂ : F₂.IsRibbonConcordance) :
    RibbonConcordant (connectedSum K₁ K₂ hpos₁.initial hpos₂.initial)
      (connectedSum K₁' K₂' hpos₁.final hpos₂.final) :=
  ⟨F₁.connectedSum F₂ hpos₁ hpos₂, hF₁.connectedSum hpos₁ hpos₂ hF₂⟩

end RibbonSphere

section RibbonKnot

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- A smooth knot `K` in `S³` is a **ribbon knot** if the unknot is ribbon concordant to `K`
(`unknot ≤_r K`). -/
def IsRibbonKnot
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  RibbonConcordant unknot K

/-- Definitional unfolding of `IsRibbonKnot`. -/
theorem isRibbonKnot_def
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsRibbonKnot K ↔ RibbonConcordant unknot K :=
  Iff.rfl

/-- Logical characterization of `IsRibbonKnot`. -/
@[simp, grind =]
theorem isRibbonKnot_iff
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsRibbonKnot K ↔ RibbonConcordant unknot K :=
  Iff.rfl

/-- The unknot is a ribbon knot. -/
theorem isRibbonKnot_unknot : IsRibbonKnot unknot :=
  RibbonConcordant.refl unknot

/-- Every ribbon knot in `S³` is topologically slice. -/
theorem IsRibbonKnot.isTopologicallySlice
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsRibbonKnot K) : IsTopologicallySlice K :=
  h.isTopologicallySlice_iff.mp isTopologicallySlice_unknot

/-- Ribbon knots are closed upward under ribbon concordance. -/
theorem IsRibbonKnot.of_ribbonConcordant
    {K₀ K₁ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₀ : IsRibbonKnot K₀) (h₀₁ : RibbonConcordant K₀ K₁) : IsRibbonKnot K₁ :=
  h₀.trans h₀₁

end RibbonKnot

/-! ### 5. Base-Case Witnesses (Under Standard Lean Axioms) -/

section Witnesses

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- Base-case witness: the constant concordance on `unknot` is a ribbon concordance. -/
theorem isRibbonConcordance_refl_unknot :
    (SmoothEmbedding.Concordance.refl unknot).IsRibbonConcordance :=
  isRibbonConcordance_refl unknot

/-- Base-case witness: `unknot` is ribbon concordant to itself. -/
theorem ribbonConcordant_unknot_self : RibbonConcordant unknot unknot :=
  RibbonConcordant.refl unknot

/-- Base-case witness: any great circle in `Sⁿ` is ribbon concordant to itself. -/
theorem ribbonConcordant_greatCircle_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (ι : ℂ →ₗᵢ[ℝ] E) :
    RibbonConcordant (greatCircle (n := n) ι) (greatCircle (n := n) ι) :=
  RibbonConcordant.refl _

end Witnesses

end KnotTheory.Slice

end
