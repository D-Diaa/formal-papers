module

public import PaperLib.Dynamics.Surface.SingularFoliation
public import Mathlib.Analysis.Real.Sqrt

/-!
# Planar Coordinate, One-Prong Spine, and Four-Prong Saddle Singular Foliations

This module constructs concrete singular foliations on `ℝ × ℝ` accompanying
`PaperLib.Dynamics.Surface.SingularFoliation`:

1. `Dynamics.planarHorizontalFoliation` and `Dynamics.planarVerticalFoliation`: the regular
   coordinate-line foliations (`Sing = ∅`, `P ≡ 2`, `I = 0`, `2` global plaque separatrices at
   every point), intertwined by `Homeomorph.prodComm ℝ ℝ`.
2. `Dynamics.planarOneProngFoliation`: the planar `1`-prong spine given by level sets of
   `φ(x, y) = √(x² + y²) - x`, with `Sing = {(0, 0)}`, `P(0, 0) = 1`, `I = 1`, and `1` plaque
   separatrix at `(0, 0)` both globally and on every open square `(-r, r)²`.
3. `Dynamics.planarFourProngFoliation`: the planar `4`-prong hyperbolic saddle `x y = const` with
   merged coordinate axes at `(0, 0)`, `Sing = {(0, 0)}`, `P(0, 0) = 4`, `I = -2`, and `4` plaque
   separatrices at `(0, 0)` both globally and on every open square `(-r, r)²`.
4. Explicit transverse/non-transverse arc, leaf-isotopic/non-leaf-isotopic arc, and adapted
   sphere (`χ = 2`), torus (`χ = 0`), and genus-`2` (`χ = -2`) `FoliatedRectComplex` witnesses.

## Main declarations

- `Dynamics.ncard_punctured_eq_two_of_retraction`: topological retraction criterion showing that
  puncturing a plaque parametrized by a real subset with two nonempty preconnected sides yields
  exactly two connected components.
- `Dynamics.planarHorizontalFoliation`, `Dynamics.planarVerticalFoliation`: regular horizontal and
  vertical coordinate singular foliations on `ℝ × ℝ`.
- `Dynamics.planarSpinePotential`, `Dynamics.planarOneProngFoliation`: planar `1`-prong spine
  level-set potential `√(x² + y²) - x` and singular foliation on `ℝ × ℝ`.
- `Dynamics.planarFourProngLeaf`, `Dynamics.planarFourProngFoliation`: planar `4`-prong hyperbolic
  saddle leaves and singular foliation on `ℝ × ℝ`.
- `Dynamics.instNontrivialFoliatedRectComplexPlanarHorizontal`,
  `Dynamics.exists_foliatedRectComplex_sphere_torus_genusTwo`: nontriviality and closed-surface
  realization witnesses for `Dynamics.FoliatedRectComplex`.
-/

public section

namespace Dynamics

section ClopenPartitionHelpers

private lemma isPathConnected_Ioi_zero : IsPathConnected (Set.Ioi (0 : ℝ)) :=
  ⟨1, zero_lt_one, fun {y} (hy : 0 < y) ↦ ⟨{
    toFun := fun t ↦ (1 - (t : ℝ)) + (t : ℝ) * y
    continuous_toFun := (continuous_const.sub continuous_subtype_val).add
      (continuous_subtype_val.mul continuous_const)
    source' := by simp
    target' := by simp }, fun t ↦ by
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · simp [← ht0]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos ht0 hy)⟩⟩

private lemma ncard_components_of_clopen_partition {S : Type*} [TopologicalSpace S]
    {X : Set S} {k : ℕ} {C V : Fin k → Set S}
    (hunion : X = ⋃ i : Fin k, C i) (hne : ∀ i : Fin k, (C i).Nonempty)
    (hpre : ∀ i : Fin k, IsPreconnected (C i)) (hopen : ∀ i : Fin k, IsOpen (V i))
    (hinter : ∀ i : Fin k, X ∩ V i = C i) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    {D : Set S | ∃ y ∈ X, D = connectedComponentIn X y}.ncard = k := by
  have hcomp : ∀ i : Fin k, ∀ y ∈ C i, connectedComponentIn X y = C i := fun i y hy ↦ by
    refine Set.Subset.antisymm (fun z hz ↦ by_contra fun hzC ↦ ?_)
      ((hpre i).subset_connectedComponentIn hy (hinter i ▸ Set.inter_subset_left))
    let W : Set S := ⋃ j ∈ ({i}ᶜ : Set (Fin k)), V j
    rcases Set.mem_iUnion.mp (hunion ▸ connectedComponentIn_subset X y hz) with ⟨j₀, hzj₀⟩
    have hj₀ : j₀ ≠ i := fun heq ↦ hzC (heq ▸ hzj₀)
    have hcover : connectedComponentIn X y ⊆ V i ∪ W := fun w hw ↦ by
      rcases Set.mem_iUnion.mp (hunion ▸ connectedComponentIn_subset X y hw) with ⟨j, hwj⟩
      exact if hij : j = i then Or.inl (hinter i ▸ hij ▸ hwj).2
        else Or.inr (Set.mem_biUnion hij (hinter j ▸ hwj).2)
    rcases isPreconnected_connectedComponentIn (V i) W (hopen i) (isOpen_biUnion fun j _ ↦ hopen j)
      hcover ⟨y, mem_connectedComponentIn (hinter i ▸ hy).1, (hinter i ▸ hy).2⟩
      ⟨z, hz, Set.mem_biUnion hj₀ (hinter j₀ ▸ hzj₀).2⟩ with ⟨w, hwcc, hwVi, hwW⟩
    rcases Set.mem_iUnion₂.mp hwW with ⟨j, hj, hwVj⟩
    have hwX : w ∈ X := connectedComponentIn_subset X y hwcc
    have hwi : w ∈ C i := hinter i ▸ ⟨hwX, hwVi⟩
    have hwj : w ∈ C j := hinter j ▸ ⟨hwX, hwVj⟩
    exact Set.disjoint_left.mp (hdisj (Ne.symm hj)) hwi hwj
  have hset : {D : Set S | ∃ y ∈ X, D = connectedComponentIn X y} = Set.range C := by
    ext D; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨y, hyX, hD⟩ ↦ let ⟨i, hyi⟩ := Set.mem_iUnion.mp (hunion ▸ hyX)
        ⟨i, (hcomp i y hyi).symm.trans hD.symm⟩,
      fun ⟨i, hD⟩ ↦ let ⟨y, hyi⟩ := hne i
        ⟨y, (hinter i ▸ hyi).1, hD.symm.trans (hcomp i y hyi).symm⟩⟩
  have hinj : Function.Injective C := fun i j hij ↦ by_contra fun hne_ij ↦
    let ⟨y, hyi⟩ := hne i; Set.disjoint_left.mp (hdisj hne_ij) hyi (hij ▸ hyi)
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- If a subset `P` of a topological space admits a continuous coordinate projection `π : S → ℝ`
with a continuous section `ι : ℝ → S` on `I ⊆ ℝ` forming a mutual inverse between `I` and `P`, and
puncturing `I` at `π x` (`x ∈ P`) leaves two nonempty preconnected sides `I ∩ (-∞, π x)` and
`I ∩ (π x, ∞)`, then `P \ {x}` has exactly two connected components. -/
theorem ncard_punctured_eq_two_of_retraction {S : Type*} [TopologicalSpace S]
    {P : Set S} {I : Set ℝ} {π : S → ℝ} {ι : ℝ → S} {x : S}
    (hπ : Continuous π) (hι : ContinuousOn ι I) (hιP : ∀ t ∈ I, ι t ∈ P) (hπI : ∀ p ∈ P, π p ∈ I)
    (hleft : ∀ t ∈ I, π (ι t) = t) (hright : ∀ p ∈ P, ι (π p) = p)
    (hpreL : IsPreconnected (I ∩ Set.Iio (π x))) (hpreR : IsPreconnected (I ∩ Set.Ioi (π x)))
    (hneL : (I ∩ Set.Iio (π x)).Nonempty) (hneR : (I ∩ Set.Ioi (π x)).Nonempty) (hx : x ∈ P) :
    {D : Set S | ∃ y ∈ P \ {x}, D = connectedComponentIn (P \ {x}) y}.ncard = 2 := by
  let C : Fin 2 → Set S := fun i ↦ if i.1 = 0 then {p ∈ P | π p < π x} else {p ∈ P | π x < π p}
  let V : Fin 2 → Set S := fun i ↦ if i.1 = 0 then {p | π p < π x} else {p | π x < π p}
  have himgL : ι '' (I ∩ Set.Iio (π x)) = {p ∈ P | π p < π x} := Set.ext fun p ↦
    ⟨fun ⟨t, ⟨htI, htx⟩, htp⟩ ↦ ⟨htp ▸ hιP t htI, htp ▸ (hleft t htI).symm ▸ htx⟩,
      fun ⟨hpP, hpx⟩ ↦ ⟨π p, ⟨hπI p hpP, hpx⟩, hright p hpP⟩⟩
  have himgR : ι '' (I ∩ Set.Ioi (π x)) = {p ∈ P | π x < π p} := Set.ext fun p ↦
    ⟨fun ⟨t, ⟨htI, htx⟩, htp⟩ ↦ ⟨htp ▸ hιP t htI, htp ▸ (hleft t htI).symm ▸ htx⟩,
      fun ⟨hpP, hpx⟩ ↦ ⟨π p, ⟨hπI p hpP, hpx⟩, hright p hpP⟩⟩
  refine ncard_components_of_clopen_partition (C := C) (V := V) ?_ ?_ ?_ ?_ ?_ ?_
  · ext p; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion, Fin.exists_fin_two, C]
    dsimp
    refine ⟨fun ⟨hpP, hne⟩ ↦ (lt_or_gt_of_ne fun heq ↦ hne
        ((hright p hpP).symm.trans ((congr_arg ι heq).trans (hright x hx)))).imp
        (fun hlt ↦ ⟨hpP, hlt⟩) fun hgt ↦ ⟨hpP, hgt⟩, ?_⟩
    rintro (⟨hpP, hlt⟩ | ⟨hpP, hgt⟩)
    · exact ⟨hpP, fun heq ↦ hlt.ne (congr_arg π heq)⟩
    · exact ⟨hpP, fun heq ↦ hgt.ne' (congr_arg π heq)⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> dsimp [C]
    · rw [← himgL]; exact hneL.image ι
    · rw [← himgR]; exact hneR.image ι
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> dsimp [C]
    · rw [← himgL]; exact hpreL.image ι (hι.mono Set.inter_subset_left)
    · rw [← himgR]; exact hpreR.image ι (hι.mono Set.inter_subset_left)
  · exact Fin.forall_fin_two.mpr ⟨isOpen_lt hπ continuous_const, isOpen_lt continuous_const hπ⟩
  · refine Fin.forall_fin_two.mpr ⟨Set.ext fun p ↦ ?_, Set.ext fun p ↦ ?_⟩
    · exact ⟨fun ⟨⟨hpP, _⟩, hlt⟩ ↦ ⟨hpP, hlt⟩,
        fun ⟨hpP, hlt⟩ ↦ ⟨⟨hpP, fun heq ↦ hlt.ne (congr_arg π heq)⟩, hlt⟩⟩
    · exact ⟨fun ⟨⟨hpP, _⟩, hgt⟩ ↦ ⟨hpP, hgt⟩,
        fun ⟨hpP, hgt⟩ ↦ ⟨⟨hpP, fun heq ↦ hgt.ne' (congr_arg π heq)⟩, hgt⟩⟩
  · refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ False.elim (h rfl), fun _ ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun h ↦ False.elim (h rfl)⟩⟩ <;>
      exact Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ (lt_trans hp₁.2 hp₂.2).false.elim

end ClopenPartitionHelpers

section PlanarCoordinateModels

/-- Standard nonsingular horizontal coordinate foliation on `ℝ × ℝ` with leaves `{q | q.2 = p.2}`,
empty singular set, and constant prong multiplicity `2`. -/
@[expose]
def planarHorizontalFoliation : SingularFoliation (ℝ × ℝ) where
  leaf p := {q : ℝ × ℝ | q.2 = p.2}
  singularities := ∅
  prongs _ := 2
  mem_leaf_self _ := rfl
  leaf_eq_of_mem {_ _} hy := Set.ext fun _ ↦ ⟨fun h ↦ h.trans hy, fun h ↦ h.trans hy.symm⟩
  isPathConnected_leaf p := by
    have heq : (fun t : ℝ ↦ (t, p.2)) '' Set.univ = {q : ℝ × ℝ | q.2 = p.2} :=
      Set.ext fun ⟨a, b⟩ ↦ ⟨fun ⟨_, _, h⟩ ↦ (Prod.ext_iff.mp h).2.symm,
        fun hb ↦ ⟨a, trivial, Prod.ext rfl hb.symm⟩⟩
    exact heq ▸ isPathConnected_univ.image (Continuous.prodMk_left p.2)
  finite_singularities := Set.finite_empty
  prongs_of_notMem _ := rfl
  prongs_of_mem hs := False.elim hs

/-- The leaf of `planarHorizontalFoliation` through `p` is the horizontal line `{q | q.2 = p.2}`.
-/
@[simp, grind =]
theorem planarHorizontalFoliation_leaf (p : ℝ × ℝ) :
    planarHorizontalFoliation.leaf p = {q : ℝ × ℝ | q.2 = p.2} := rfl

/-- `planarHorizontalFoliation` has empty singular set. -/
@[simp, grind =]
theorem planarHorizontalFoliation_singularities :
    planarHorizontalFoliation.singularities = ∅ := rfl

/-- Every point of `ℝ × ℝ` has prong multiplicity `2` in `planarHorizontalFoliation`. -/
@[simp, grind =]
theorem planarHorizontalFoliation_prongs (p : ℝ × ℝ) :
    planarHorizontalFoliation.prongs p = 2 := rfl

/-- The Euler–Poincaré singular index sum of `planarHorizontalFoliation` is `0`. -/
@[simp, grind =]
theorem eulerPoincareSum_planarHorizontalFoliation :
    planarHorizontalFoliation.eulerPoincareSum = 0 :=
  planarHorizontalFoliation.eulerPoincareSum_of_singularities_eq_empty rfl

/-- Every point of `ℝ × ℝ` has `2` global plaque separatrices in `planarHorizontalFoliation`. -/
theorem ncard_plaqueSeparatrices_planarHorizontalFoliation (p : ℝ × ℝ) :
    (planarHorizontalFoliation.plaqueSeparatrices Set.univ p).ncard = 2 := by
  rw [planarHorizontalFoliation.plaqueSeparatrices_def,
    planarHorizontalFoliation.plaqueComponent_univ]
  exact ncard_punctured_eq_two_of_retraction (I := Set.univ) continuous_fst
    (Continuous.prodMk_left p.2).continuousOn (fun _ _ ↦ rfl) (fun _ _ ↦ trivial)
    (fun _ _ ↦ rfl) (fun _ hq ↦ Prod.ext rfl hq.symm)
    (Set.univ_inter _ ▸ isPreconnected_Iio) (Set.univ_inter _ ▸ isPreconnected_Ioi)
    ⟨p.1 - 1, trivial, Set.mem_Iio.mpr (by linarith)⟩
    ⟨p.1 + 1, trivial, Set.mem_Ioi.mpr (by linarith)⟩ rfl

/-- Standard nonsingular vertical coordinate foliation on `ℝ × ℝ` with leaves `{q | q.1 = p.1}`,
empty singular set, and constant prong multiplicity `2`. -/
@[expose]
def planarVerticalFoliation : SingularFoliation (ℝ × ℝ) where
  leaf p := {q : ℝ × ℝ | q.1 = p.1}
  singularities := ∅
  prongs _ := 2
  mem_leaf_self _ := rfl
  leaf_eq_of_mem {_ _} hy := Set.ext fun _ ↦ ⟨fun h ↦ h.trans hy, fun h ↦ h.trans hy.symm⟩
  isPathConnected_leaf p := by
    have heq : (fun t : ℝ ↦ (p.1, t)) '' Set.univ = {q : ℝ × ℝ | q.1 = p.1} :=
      Set.ext fun ⟨a, b⟩ ↦ ⟨fun ⟨_, _, h⟩ ↦ (Prod.ext_iff.mp h).1.symm,
        fun ha ↦ ⟨b, trivial, Prod.ext ha.symm rfl⟩⟩
    exact heq ▸ isPathConnected_univ.image (Continuous.prodMk_right p.1)
  finite_singularities := Set.finite_empty
  prongs_of_notMem _ := rfl
  prongs_of_mem hs := False.elim hs

/-- The leaf of `planarVerticalFoliation` through `p` is the vertical line `{q | q.1 = p.1}`. -/
@[simp, grind =]
theorem planarVerticalFoliation_leaf (p : ℝ × ℝ) :
    planarVerticalFoliation.leaf p = {q : ℝ × ℝ | q.1 = p.1} := rfl

/-- `planarVerticalFoliation` has empty singular set. -/
@[simp, grind =]
theorem planarVerticalFoliation_singularities :
    planarVerticalFoliation.singularities = ∅ := rfl

/-- Every point of `ℝ × ℝ` has prong multiplicity `2` in `planarVerticalFoliation`. -/
@[simp, grind =]
theorem planarVerticalFoliation_prongs (p : ℝ × ℝ) :
    planarVerticalFoliation.prongs p = 2 := rfl

/-- The Euler–Poincaré singular index sum of `planarVerticalFoliation` is `0`. -/
@[simp, grind =]
theorem eulerPoincareSum_planarVerticalFoliation :
    planarVerticalFoliation.eulerPoincareSum = 0 :=
  planarVerticalFoliation.eulerPoincareSum_of_singularities_eq_empty rfl

/-- Coordinate swap `(x, y) ↦ (y, x)` pushes `planarHorizontalFoliation` forward to
`planarVerticalFoliation`. -/
theorem map_prodComm_planarHorizontalFoliation :
    planarHorizontalFoliation.map (Homeomorph.prodComm ℝ ℝ) = planarVerticalFoliation := by
  refine SingularFoliation.ext_of_leaf_prongs (fun ⟨x, y⟩ ↦ Set.ext fun ⟨a, b⟩ ↦ ?_) fun _ ↦ rfl
  simp only [SingularFoliation.map_leaf, Homeomorph.prodComm_symm, Homeomorph.coe_prodComm,
    Prod.swap_prod_mk, planarHorizontalFoliation_leaf, planarVerticalFoliation_leaf,
    Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  exact ⟨fun ⟨u, v, hv, heq⟩ ↦ (Prod.mk.inj heq).1.symm.trans hv, fun ha ↦ ⟨b, a, ha, rfl⟩⟩

/-- Every point of `ℝ × ℝ` has `2` global plaque separatrices in `planarVerticalFoliation`. -/
theorem ncard_plaqueSeparatrices_planarVerticalFoliation (p : ℝ × ℝ) :
    (planarVerticalFoliation.plaqueSeparatrices Set.univ p).ncard = 2 := by
  have hswap := planarHorizontalFoliation.ncard_plaqueSeparatrices_map
    (Homeomorph.prodComm ℝ ℝ) Set.univ p.swap
  have huniv : (Homeomorph.prodComm ℝ ℝ) '' Set.univ = Set.univ :=
    Set.image_univ.trans (Homeomorph.prodComm ℝ ℝ).surjective.range_eq
  rw [map_prodComm_planarHorizontalFoliation, huniv,
    show (Homeomorph.prodComm ℝ ℝ) p.swap = p from Prod.swap_swap p] at hswap
  exact hswap.trans (ncard_plaqueSeparatrices_planarHorizontalFoliation p.swap)

end PlanarCoordinateModels

section PlanarOneProngSpine

/-- Spine level-set potential `φ(x, y) := √(x² + y²) - x` on `ℝ × ℝ`. -/
@[expose]
noncomputable def planarSpinePotential (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.1

/-- Definitional equation for `planarSpinePotential`. -/
theorem planarSpinePotential_def (p : ℝ × ℝ) :
    planarSpinePotential p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.1 := rfl

/-- The spine potential vanishes at the origin `(0, 0)`. -/
@[simp, grind =]
theorem planarSpinePotential_zero : planarSpinePotential (0, 0) = 0 := by
  simp [planarSpinePotential_def]

/-- The spine potential `φ(x, y) = √(x² + y²) - x` is nonnegative everywhere on `ℝ × ℝ`. -/
theorem planarSpinePotential_nonneg (p : ℝ × ℝ) : 0 ≤ planarSpinePotential p := by
  rw [planarSpinePotential_def]
  have hle : p.1 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
    (le_abs_self p.1).trans (Real.sqrt_sq_eq_abs p.1 ▸ Real.sqrt_le_sqrt (by nlinarith))
  linarith

private lemma planarSpinePotential_eq_zero_iff {p : ℝ × ℝ} :
    planarSpinePotential p = 0 ↔ 0 ≤ p.1 ∧ p.2 = 0 := by
  rw [planarSpinePotential_def, sub_eq_zero]
  refine ⟨fun h ↦ ⟨h ▸ Real.sqrt_nonneg _, sq_eq_zero_iff.mp ?_⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx]⟩
  linarith [(Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)).symm.trans (by rw [h])]

private lemma planarSpinePotential_level_of_pos {p₀ p : ℝ × ℝ}
    (hc : 0 < planarSpinePotential p₀) :
    planarSpinePotential p = planarSpinePotential p₀ ↔
      p.1 = (p.2 ^ 2 - planarSpinePotential p₀ ^ 2) / (2 * planarSpinePotential p₀) := by
  set c := planarSpinePotential p₀
  have hc2 : 2 * c ≠ 0 := by positivity
  rw [planarSpinePotential_def, sub_eq_iff_eq_add]
  refine ⟨fun h ↦ (eq_div_iff hc2).mpr ?_, fun h ↦ ?_⟩
  · linarith [(Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)).symm.trans (by rw [h])]
  · have hsq : p.1 ^ 2 + p.2 ^ 2 = (c + p.1) ^ 2 := by rw [h]; field_simp; ring
    have hpos : 0 ≤ c + p.1 := by
      have hsum : c + (p.2 ^ 2 - c ^ 2) / (2 * c) = (p.2 ^ 2 + c ^ 2) / (2 * c) := by
        field_simp; ring
      rw [h]; linarith [div_pos (by positivity : 0 < p.2 ^ 2 + c ^ 2) (by positivity : 0 < 2 * c)]
    rw [hsq, Real.sqrt_sq hpos]

/-- Planar `1`-prong spine singular foliation on `ℝ × ℝ` whose leaves are the level sets of
`φ(x, y) = √(x² + y²) - x`, with singular set `{(0, 0)}` and prong count `1` at `(0, 0)`. -/
@[expose]
noncomputable def planarOneProngFoliation : SingularFoliation (ℝ × ℝ) where
  leaf p := {q : ℝ × ℝ | planarSpinePotential q = planarSpinePotential p}
  singularities := {(0, 0)}
  prongs p := by classical exact if p = (0, 0) then 1 else 2
  mem_leaf_self _ := rfl
  leaf_eq_of_mem {_ _} hy := Set.ext fun _ ↦ ⟨fun h ↦ h.trans hy, fun h ↦ h.trans hy.symm⟩
  isPathConnected_leaf p := by
    rcases eq_or_lt_of_le (planarSpinePotential_nonneg p) with hc | hc
    · have hl : {q : ℝ × ℝ | planarSpinePotential q = planarSpinePotential p} =
          (fun t : ℝ ↦ (t ^ 2, (0 : ℝ))) '' Set.univ := by
        ext ⟨a, b⟩
        simp only [Set.mem_ofPred_eq, ← hc, planarSpinePotential_eq_zero_iff, Set.mem_image,
          Set.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨ha, hb⟩ ↦ ⟨Real.sqrt a, Real.sq_sqrt ha, hb.symm⟩,
          fun ⟨t, ha, hb⟩ ↦ ⟨ha ▸ sq_nonneg t, hb.symm⟩⟩
      exact hl ▸ isPathConnected_univ.image ((continuous_pow 2).prodMk continuous_const)
    · have hl : {q : ℝ × ℝ | planarSpinePotential q = planarSpinePotential p} =
          (fun y : ℝ ↦ ((y ^ 2 - planarSpinePotential p ^ 2) /
            (2 * planarSpinePotential p), y)) '' Set.univ := by
        ext ⟨a, b⟩; rw [Set.mem_ofPred_eq, planarSpinePotential_level_of_pos hc]
        simp only [Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ha ↦ ⟨b, ha.symm, rfl⟩, fun ⟨_, ha, hb⟩ ↦ hb ▸ ha.symm⟩
      exact hl ▸ isPathConnected_univ.image ((((continuous_pow 2).sub continuous_const).div_const
        (2 * planarSpinePotential p)).prodMk continuous_id)
  finite_singularities := Set.finite_singleton (0, 0)
  prongs_of_notMem {p} hp := by
    classical exact ite_eq_right_iff.mpr fun h ↦ False.elim (hp (Set.mem_singleton_iff.mpr h))
  prongs_of_mem {p} hp := by
    classical
    exact Or.inl (ite_eq_left_iff.mpr fun h ↦ False.elim (h (Set.mem_singleton_iff.mp hp)))

/-- Leaves of `planarOneProngFoliation` are level sets of `planarSpinePotential`. -/
@[simp, grind =]
theorem planarOneProngFoliation_leaf (p : ℝ × ℝ) :
    planarOneProngFoliation.leaf p =
      {q : ℝ × ℝ | planarSpinePotential q = planarSpinePotential p} := rfl

/-- The singular set of `planarOneProngFoliation` is `{(0, 0)}`. -/
@[simp, grind =]
theorem planarOneProngFoliation_singularities :
    planarOneProngFoliation.singularities = {(0, 0)} := rfl

/-- The origin `(0, 0)` has prong count `1` in `planarOneProngFoliation`. -/
@[simp, grind =]
theorem planarOneProngFoliation_prongs_zero : planarOneProngFoliation.prongs (0, 0) = 1 := by
  classical simp [planarOneProngFoliation]

/-- Every regular point `p ≠ (0, 0)` of `planarOneProngFoliation` has prong count `2`. -/
theorem planarOneProngFoliation_prongs_of_ne {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    planarOneProngFoliation.prongs p = 2 := by
  classical simp [planarOneProngFoliation, hp]

/-- The Euler–Poincaré singular index sum of `planarOneProngFoliation` is `1`. -/
@[simp, grind =]
theorem eulerPoincareSum_planarOneProngFoliation :
    planarOneProngFoliation.eulerPoincareSum = 1 := by
  rw [planarOneProngFoliation.eulerPoincareSum_of_singularities_eq_singleton
    planarOneProngFoliation_singularities, planarOneProngFoliation_prongs_zero]; norm_num

private lemma isPreconnected_pos_ray_fst (r : ℝ) :
    IsPreconnected {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < r ∧ p.2 = 0} := by
  have himg : (fun t : ℝ ↦ (t, (0 : ℝ))) '' Set.Ioo 0 r =
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < r ∧ p.2 = 0} :=
    Set.ext fun ⟨a, b⟩ ↦ ⟨fun ⟨t, ht, h⟩ ↦ ⟨(Prod.ext_iff.mp h).1 ▸ ht.1,
      (Prod.ext_iff.mp h).1 ▸ ht.2, (Prod.ext_iff.mp h).2.symm⟩,
      fun ⟨ha, har, hb⟩ ↦ ⟨a, ⟨ha, har⟩, Prod.ext rfl hb.symm⟩⟩
  exact himg ▸ isPreconnected_Ioo.image _ (Continuous.prodMk_left 0).continuousOn

/-- At `(0, 0)`, `planarOneProngFoliation` has `1` global plaque separatrix. -/
theorem ncard_plaqueSeparatrices_planarOneProngFoliation_zero :
    (planarOneProngFoliation.plaqueSeparatrices Set.univ (0, 0)).ncard = 1 := by
  rw [planarOneProngFoliation.plaqueSeparatrices_def, planarOneProngFoliation.plaqueComponent_univ]
  have hX : planarOneProngFoliation.leaf (0, 0) \ {(0, 0)} =
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0} := Set.ext fun ⟨a, b⟩ ↦ by
    simp only [Set.mem_sdiff, planarOneProngFoliation_leaf, planarSpinePotential_zero,
      Set.mem_ofPred_eq, planarSpinePotential_eq_zero_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      not_and]
    exact ⟨fun ⟨⟨ha, hb⟩, hne⟩ ↦ ⟨lt_of_le_of_ne ha fun h0 ↦ hne h0.symm hb, hb⟩,
      fun ⟨ha, hb⟩ ↦ ⟨⟨ha.le, hb⟩, fun h0 _ ↦ ha.ne' h0⟩⟩
  have himg : (fun t : ℝ ↦ (t, (0 : ℝ))) '' Set.Ioi 0 = {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0} :=
    Set.ext fun ⟨a, b⟩ ↦ ⟨fun ⟨t, ht, h⟩ ↦ ⟨(Prod.ext_iff.mp h).1 ▸ ht,
      (Prod.ext_iff.mp h).2.symm⟩, fun ⟨ha, hb⟩ ↦ ⟨a, ha, Prod.ext rfl hb.symm⟩⟩
  rw [hX]
  exact ncard_components_of_clopen_partition (k := 1)
    (C := fun _ ↦ {p : ℝ × ℝ | 0 < p.1 ∧ p.2 = 0}) (V := fun _ ↦ Set.univ)
    (Set.ext fun x ↦ ⟨fun hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩,
      fun hx ↦ let ⟨_, h⟩ := Set.mem_iUnion.mp hx; h⟩)
    (fun _ ↦ ⟨(1, 0), zero_lt_one, rfl⟩)
    (fun _ ↦ himg ▸ isPreconnected_Ioi.image _ (Continuous.prodMk_left 0).continuousOn)
    (fun _ ↦ isOpen_univ) (fun _ ↦ Set.inter_univ _)
    (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)))

/-- On every open square `(-r, r) × (-r, r)` (`r > 0`) around `(0, 0)`, `planarOneProngFoliation`
realizes its prong count `P(0, 0) = 1` locally via `1` plaque separatrix. -/
theorem planarOneProngFoliation_local_prongs_zero {r : ℝ} (hr : 0 < r) :
    (planarOneProngFoliation.plaqueSeparatrices
      (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r) (0, 0)).ncard =
      planarOneProngFoliation.prongs (0, 0) := by
  rw [planarOneProngFoliation_prongs_zero, planarOneProngFoliation.plaqueSeparatrices_def,
    planarOneProngFoliation.plaqueComponent_def]
  have hinter : planarOneProngFoliation.leaf (0, 0) ∩ (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < r ∧ p.2 = 0} := Set.ext fun ⟨a, b⟩ ↦ by
    simp only [Set.mem_inter_iff, planarOneProngFoliation_leaf, planarSpinePotential_zero,
      Set.mem_ofPred_eq, planarSpinePotential_eq_zero_iff, Set.mem_prod, Set.mem_Ioo]
    exact ⟨fun ⟨⟨ha, hb⟩, ⟨_, har⟩, _⟩ ↦ ⟨ha, har, hb⟩,
      fun ⟨ha, har, hb⟩ ↦ ⟨⟨ha, hb⟩, ⟨by linarith, har⟩, hb ▸ ⟨by linarith, hr⟩⟩⟩
  have hseg : (fun t : ℝ ↦ (t, (0 : ℝ))) '' Set.Ico 0 r =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < r ∧ p.2 = 0} :=
    Set.ext fun ⟨a, b⟩ ↦ ⟨fun ⟨t, ht, h⟩ ↦ ⟨(Prod.ext_iff.mp h).1 ▸ ht.1,
      (Prod.ext_iff.mp h).1 ▸ ht.2, (Prod.ext_iff.mp h).2.symm⟩,
      fun ⟨ha, har, hb⟩ ↦ ⟨a, ⟨ha, har⟩, Prod.ext rfl hb.symm⟩⟩
  have hcomp : connectedComponentIn
      (planarOneProngFoliation.leaf (0, 0) ∩ (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r)) (0, 0) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < r ∧ p.2 = 0} := by
    rw [hinter]
    exact (hseg ▸ isPreconnected_Ico.image _ (Continuous.prodMk_left 0).continuousOn
      : IsPreconnected _).connectedComponentIn ⟨le_rfl, hr, rfl⟩
  have hpunc : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < r ∧ p.2 = 0} \ {(0, 0)} =
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < r ∧ p.2 = 0} := Set.ext fun ⟨a, b⟩ ↦ by
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, not_and]
    exact ⟨fun ⟨⟨ha, har, hb⟩, hne⟩ ↦ ⟨lt_of_le_of_ne ha fun h0 ↦ hne h0.symm hb, har, hb⟩,
      fun ⟨ha, har, hb⟩ ↦ ⟨⟨ha.le, har, hb⟩, fun h0 _ ↦ ha.ne' h0⟩⟩
  rw [hcomp, hpunc]
  exact ncard_components_of_clopen_partition (k := 1)
    (C := fun _ ↦ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < r ∧ p.2 = 0}) (V := fun _ ↦ Set.univ)
    (Set.ext fun x ↦ ⟨fun hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩,
      fun hx ↦ let ⟨_, h⟩ := Set.mem_iUnion.mp hx; h⟩)
    (fun _ ↦ ⟨(r / 2, 0), by linarith, by linarith, rfl⟩)
    (fun _ ↦ isPreconnected_pos_ray_fst r) (fun _ ↦ isOpen_univ) (fun _ ↦ Set.inter_univ _)
    (fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)))

end PlanarOneProngSpine

section PlanarFourProngSaddle

/-- Leaf of the planar `4`-prong hyperbolic saddle foliation (`x y = const` with coordinate axes
merged at `(0, 0)`). -/
@[expose]
def planarFourProngLeaf (p₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p₀.1 * p₀.2 = 0 ∧ p.1 * p.2 = 0 ∨
    p₀.1 * p₀.2 ≠ 0 ∧ p.1 * p.2 = p₀.1 * p₀.2 ∧ 0 < p.1 * p₀.1}

/-- Definitional equation for `planarFourProngLeaf`. -/
theorem planarFourProngLeaf_def (p₀ : ℝ × ℝ) :
    planarFourProngLeaf p₀ =
      {p : ℝ × ℝ | p₀.1 * p₀.2 = 0 ∧ p.1 * p.2 = 0 ∨
        p₀.1 * p₀.2 ≠ 0 ∧ p.1 * p.2 = p₀.1 * p₀.2 ∧ 0 < p.1 * p₀.1} := rfl

/-- When `p₀` lies on the coordinate cross `x y = 0`, its saddle leaf is the entire cross. -/
theorem planarFourProngLeaf_of_mul_eq_zero {p₀ : ℝ × ℝ} (hp₀ : p₀.1 * p₀.2 = 0) :
    planarFourProngLeaf p₀ = {p : ℝ × ℝ | p.1 * p.2 = 0} := by
  ext p; simp [planarFourProngLeaf_def, hp₀]

/-- Off the coordinate cross (`x₀ y₀ ≠ 0`), the saddle leaf is the hyperbola branch in `p₀`'s
quadrant. -/
theorem planarFourProngLeaf_of_mul_ne_zero {p₀ : ℝ × ℝ} (hp₀ : p₀.1 * p₀.2 ≠ 0) :
    planarFourProngLeaf p₀ = {p : ℝ × ℝ | p.1 * p.2 = p₀.1 * p₀.2 ∧ 0 < p.1 * p₀.1} := by
  ext p; simp [planarFourProngLeaf_def, hp₀]

private lemma planarFourProngLeaf_div_pos {p₀ p : ℝ × ℝ} (hp₀ : p₀.1 * p₀.2 ≠ 0)
    (hp : p ∈ planarFourProngLeaf p₀) : 0 < p.1 / p₀.1 := by
  rw [planarFourProngLeaf_of_mul_ne_zero hp₀] at hp
  have hdiv : p.1 / p₀.1 = (p.1 * p₀.1) / p₀.1 ^ 2 := by
    rw [sq, mul_div_mul_right _ _ (left_ne_zero_of_mul hp₀)]
  exact hdiv ▸ div_pos hp.2 (sq_pos_of_ne_zero (left_ne_zero_of_mul hp₀))

private lemma planarFourProngLeaf_retract {p₀ p : ℝ × ℝ} (hp₀ : p₀.1 * p₀.2 ≠ 0)
    (hp : p ∈ planarFourProngLeaf p₀) : (p₀.1 * (p.1 / p₀.1), p₀.2 / (p.1 / p₀.1)) = p := by
  rw [planarFourProngLeaf_of_mul_ne_zero hp₀] at hp
  refine Prod.ext (mul_div_cancel₀ p.1 (left_ne_zero_of_mul hp₀)) ?_
  rw [div_div_eq_mul_div, div_eq_iff (left_ne_zero_of_mul (hp.1.trans_ne hp₀)),
    mul_comm p₀.2, ← hp.1, mul_comm]

/-- Planar `4`-prong hyperbolic saddle singular foliation on `ℝ × ℝ` given by the level curves of
`x y` with the coordinate axes merged at `(0, 0)`, singular set `{(0, 0)}`, and prong count `4` at
`(0, 0)`. -/
@[expose]
noncomputable def planarFourProngFoliation : SingularFoliation (ℝ × ℝ) where
  leaf := planarFourProngLeaf
  singularities := {(0, 0)}
  prongs p := by classical exact if p = (0, 0) then 4 else 2
  mem_leaf_self p₀ := by
    by_cases hp₀ : p₀.1 * p₀.2 = 0
    · exact Or.inl ⟨hp₀, hp₀⟩
    · exact Or.inr ⟨hp₀, rfl, mul_self_pos.mpr (left_ne_zero_of_mul hp₀)⟩
  leaf_eq_of_mem {p₀ q} hq := by
    by_cases hp₀ : p₀.1 * p₀.2 = 0
    · rw [planarFourProngLeaf_of_mul_eq_zero hp₀] at hq ⊢
      exact planarFourProngLeaf_of_mul_eq_zero hq
    · rw [planarFourProngLeaf_of_mul_ne_zero hp₀] at hq ⊢
      have hq_ne : q.1 * q.2 ≠ 0 := hq.1.trans_ne hp₀
      rw [planarFourProngLeaf_of_mul_ne_zero hq_ne]
      have hq1_sq : 0 < q.1 * q.1 := mul_self_pos.mpr (left_ne_zero_of_mul hq_ne)
      have hp1_sq : 0 < p₀.1 * p₀.1 := mul_self_pos.mpr (left_ne_zero_of_mul hp₀)
      exact Set.ext fun r ↦ ⟨fun ⟨hr, hrq⟩ ↦ ⟨hr.trans hq.1, by nlinarith [hq.2]⟩,
        fun ⟨hr, hrp⟩ ↦ ⟨hr.trans hq.1.symm, by nlinarith [hq.2]⟩⟩
  isPathConnected_leaf p₀ := by
    by_cases hp₀ : p₀.1 * p₀.2 = 0
    · rw [planarFourProngLeaf_of_mul_eq_zero hp₀]
      exact ⟨(0, 0), by simp, fun {p} (hp : p.1 * p.2 = 0) ↦ ⟨{
        toFun := fun t ↦ ((t : ℝ) * p.1, (t : ℝ) * p.2)
        continuous_toFun := (continuous_subtype_val.mul continuous_const).prodMk
          (continuous_subtype_val.mul continuous_const)
        source' := by simp
        target' := by simp }, fun t ↦ by
          change (t : ℝ) * p.1 * ((t : ℝ) * p.2) = 0
          calc (t : ℝ) * p.1 * ((t : ℝ) * p.2) = (t : ℝ) ^ 2 * (p.1 * p.2) := by ring
            _ = 0 := by rw [hp, mul_zero]⟩⟩
    · have himg : (fun t : ℝ ↦ (p₀.1 * t, p₀.2 / t)) '' Set.Ioi 0 = planarFourProngLeaf p₀ :=
        Set.ext fun p ↦ ⟨fun ⟨t, (ht : 0 < t), htp⟩ ↦ htp ▸
          (planarFourProngLeaf_of_mul_ne_zero hp₀).symm ▸
            ⟨by dsimp; field_simp, by
              dsimp; nlinarith [mul_self_pos.mpr (left_ne_zero_of_mul hp₀)]⟩,
          fun hp ↦ ⟨p.1 / p₀.1, planarFourProngLeaf_div_pos hp₀ hp,
            planarFourProngLeaf_retract hp₀ hp⟩⟩
      exact himg ▸ isPathConnected_Ioi_zero.image'
        ((continuous_const.mul continuous_id).continuousOn.prodMk
          (continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht))
  finite_singularities := Set.finite_singleton (0, 0)
  prongs_of_notMem {p} hp := by
    classical exact ite_eq_right_iff.mpr fun h ↦ False.elim (hp (Set.mem_singleton_iff.mpr h))
  prongs_of_mem {p} hp := by
    classical
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Set.mem_singleton_iff.mp hp))]
    exact Or.inr (by decide)

/-- The leaf of `planarFourProngFoliation` through `p` is `planarFourProngLeaf p`. -/
@[simp, grind =]
theorem planarFourProngFoliation_leaf (p : ℝ × ℝ) :
    planarFourProngFoliation.leaf p = planarFourProngLeaf p := rfl

/-- The singular set of `planarFourProngFoliation` is `{(0, 0)}`. -/
@[simp, grind =]
theorem planarFourProngFoliation_singularities :
    planarFourProngFoliation.singularities = {(0, 0)} := rfl

/-- The origin `(0, 0)` has prong count `4` in `planarFourProngFoliation`. -/
@[simp, grind =]
theorem planarFourProngFoliation_prongs_zero : planarFourProngFoliation.prongs (0, 0) = 4 := by
  classical simp [planarFourProngFoliation]

/-- Every regular point `p ≠ (0, 0)` of `planarFourProngFoliation` has prong count `2`. -/
theorem planarFourProngFoliation_prongs_of_ne {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    planarFourProngFoliation.prongs p = 2 := by
  classical simp [planarFourProngFoliation, hp]

/-- The Euler–Poincaré singular index sum of `planarFourProngFoliation` is `-2`. -/
@[simp, grind =]
theorem eulerPoincareSum_planarFourProngFoliation :
    planarFourProngFoliation.eulerPoincareSum = -2 := by
  rw [planarFourProngFoliation.eulerPoincareSum_of_singularities_eq_singleton
    planarFourProngFoliation_singularities, planarFourProngFoliation_prongs_zero]; norm_num

private lemma ncard_four_axis_rays {I : Set ℝ} (hpre : IsPreconnected I)
    (hpos : ∀ t ∈ I, 0 < t) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    {D : Set (ℝ × ℝ) | ∃ y ∈ {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ I ∨ |p.2| ∈ I)},
      D = connectedComponentIn {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ I ∨ |p.2| ∈ I)} y}.ncard
      = 4 := by
  set X := {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ I ∨ |p.2| ∈ I)}
  let C : Fin 4 → Set (ℝ × ℝ) := fun i ↦
    if i.1 = 0 then {p | 0 < p.1 ∧ p.1 ∈ I ∧ p.2 = 0}
    else if i.1 = 1 then {p | p.1 < 0 ∧ -p.1 ∈ I ∧ p.2 = 0}
    else if i.1 = 2 then {p | p.1 = 0 ∧ 0 < p.2 ∧ p.2 ∈ I}
    else {p | p.1 = 0 ∧ p.2 < 0 ∧ -p.2 ∈ I}
  let V : Fin 4 → Set (ℝ × ℝ) := fun i ↦
    if i.1 = 0 then {p | 0 < p.1} else if i.1 = 1 then {p | p.1 < 0}
    else if i.1 = 2 then {p | 0 < p.2} else {p | p.2 < 0}
  have h0not : (0 : ℝ) ∉ I := fun h0 ↦ (lt_irrefl 0) (hpos 0 h0)
  have ht0_pos : 0 < t₀ := hpos t₀ ht₀
  refine ncard_components_of_clopen_partition (C := C) (V := V) ?_ ?_ ?_ ?_ ?_ ?_
  · ext ⟨a, b⟩
    simp only [X, C, Set.mem_iUnion, Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero,
      or_false, Set.mem_ofPred_eq, mul_eq_zero]; dsimp
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, haI | hbI⟩
      · exact False.elim (h0not (by simpa using haI))
      · rcases lt_trichotomy b 0 with hb | rfl | hb
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hb, by simpa [abs_of_neg hb] using hbI⟩))
        · exact False.elim (h0not (by simpa using hbI))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hb, by simpa [abs_of_pos hb] using hbI⟩))
      · rcases lt_trichotomy a 0 with ha | rfl | ha
        · exact Or.inr (Or.inl ⟨ha, by simpa [abs_of_neg ha] using haI, rfl⟩)
        · exact False.elim (h0not (by simpa using haI))
        · exact Or.inl ⟨ha, by simpa [abs_of_pos ha] using haI, rfl⟩
      · exact False.elim (h0not (by simpa using hbI))
    · rintro (⟨ha, haI, rfl⟩ | ⟨ha, haI, rfl⟩ | ⟨rfl, hb, hbI⟩ | ⟨rfl, hb, hbI⟩)
      · exact ⟨Or.inr rfl, Or.inl (by simpa [abs_of_pos ha] using haI)⟩
      · exact ⟨Or.inr rfl, Or.inl (by simpa [abs_of_neg ha] using haI)⟩
      · exact ⟨Or.inl rfl, Or.inr (by simpa [abs_of_pos hb] using hbI)⟩
      · exact ⟨Or.inl rfl, Or.inr (by simpa [abs_of_neg hb] using hbI)⟩
  · exact Fin.forall_fin_succ.mpr ⟨⟨(t₀, 0), ht0_pos, ht₀, rfl⟩, Fin.forall_fin_succ.mpr
      ⟨⟨(-t₀, 0), by linarith, by simpa using ht₀, rfl⟩, Fin.forall_fin_succ.mpr
        ⟨⟨(0, t₀), rfl, ht0_pos, ht₀⟩, Fin.forall_fin_succ.mpr
          ⟨⟨(0, -t₀), rfl, by linarith, by simpa using ht₀⟩, Fin.forall_fin_zero.mpr trivial⟩⟩⟩⟩
  · have hp0 : (fun t ↦ (t, (0 : ℝ))) '' I = C 0 := Set.ext fun ⟨a, b⟩ ↦
      ⟨fun ⟨t, ht, h⟩ ↦ ⟨(Prod.ext_iff.mp h).1 ▸ hpos t ht, (Prod.ext_iff.mp h).1 ▸ ht,
        (Prod.ext_iff.mp h).2.symm⟩, fun ⟨_, haI, hb⟩ ↦ ⟨a, haI, Prod.ext rfl hb.symm⟩⟩
    have hp1 : (fun t ↦ (-t, (0 : ℝ))) '' I = C 1 := Set.ext fun ⟨a, b⟩ ↦
      ⟨fun ⟨t, ht, h⟩ ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨by dsimp; linarith [hpos t ht], by simpa using ht, rfl⟩,
        fun ⟨_, haI, hb⟩ ↦ ⟨-a, haI, Prod.ext (neg_neg a) hb.symm⟩⟩
    have hp2 : (fun t ↦ ((0 : ℝ), t)) '' I = C 2 := Set.ext fun ⟨a, b⟩ ↦
      ⟨fun ⟨t, ht, h⟩ ↦ ⟨(Prod.ext_iff.mp h).1.symm, (Prod.ext_iff.mp h).2 ▸ hpos t ht,
        (Prod.ext_iff.mp h).2 ▸ ht⟩, fun ⟨ha, _, hbI⟩ ↦ ⟨b, hbI, Prod.ext ha.symm rfl⟩⟩
    have hp3 : (fun t ↦ ((0 : ℝ), -t)) '' I = C 3 := Set.ext fun ⟨a, b⟩ ↦
      ⟨fun ⟨t, ht, h⟩ ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨rfl, by dsimp; linarith [hpos t ht], by simpa using ht⟩,
        fun ⟨ha, _, hbI⟩ ↦ ⟨-b, hbI, Prod.ext ha.symm (neg_neg b)⟩⟩
    exact Fin.forall_fin_succ.mpr
      ⟨hp0 ▸ hpre.image _ (Continuous.prodMk_left 0).continuousOn, Fin.forall_fin_succ.mpr
        ⟨hp1 ▸ hpre.image _ (continuous_neg.prodMk continuous_const).continuousOn,
          Fin.forall_fin_succ.mpr
            ⟨hp2 ▸ hpre.image _ (Continuous.prodMk_right 0).continuousOn, Fin.forall_fin_succ.mpr
              ⟨hp3 ▸ hpre.image _ (continuous_const.prodMk continuous_neg).continuousOn,
                Fin.forall_fin_zero.mpr trivial⟩⟩⟩⟩
  · exact Fin.forall_fin_succ.mpr ⟨isOpen_lt continuous_const continuous_fst,
      Fin.forall_fin_succ.mpr ⟨isOpen_lt continuous_fst continuous_const, Fin.forall_fin_succ.mpr
        ⟨isOpen_lt continuous_const continuous_snd, Fin.forall_fin_succ.mpr
          ⟨isOpen_lt continuous_snd continuous_const, Fin.forall_fin_zero.mpr trivial⟩⟩⟩⟩
  · refine Fin.forall_fin_succ.mpr ⟨Set.ext fun ⟨a, b⟩ ↦ ?_, Fin.forall_fin_succ.mpr
      ⟨Set.ext fun ⟨a, b⟩ ↦ ?_, Fin.forall_fin_succ.mpr ⟨Set.ext fun ⟨a, b⟩ ↦ ?_,
        Fin.forall_fin_succ.mpr ⟨Set.ext fun ⟨a, b⟩ ↦ ?_, Fin.forall_fin_zero.mpr trivial⟩⟩⟩⟩ <;>
      simp only [X, C, V, Fin.isValue, Set.mem_inter_iff, Set.mem_ofPred_eq, mul_eq_zero] <;> dsimp
    · refine ⟨fun ⟨⟨hab, hI⟩, ha⟩ ↦ ?_, fun ⟨ha, haI, hb⟩ ↦
        ⟨⟨Or.inr hb, Or.inl (by simpa [abs_of_pos ha] using haI)⟩, ha⟩⟩
      have hb : b = 0 := hab.resolve_left ha.ne'
      exact ⟨ha, by simpa [abs_of_pos ha] using hI.resolve_right (by simp [hb, h0not]), hb⟩
    · refine ⟨fun ⟨⟨hab, hI⟩, ha⟩ ↦ ?_, fun ⟨ha, haI, hb⟩ ↦
        ⟨⟨Or.inr hb, Or.inl (by simpa [abs_of_neg ha] using haI)⟩, ha⟩⟩
      have hb : b = 0 := hab.resolve_left ha.ne
      exact ⟨ha, by simpa [abs_of_neg ha] using hI.resolve_right (by simp [hb, h0not]), hb⟩
    · refine ⟨fun ⟨⟨hab, hI⟩, hb⟩ ↦ ?_, fun ⟨ha, hb, hbI⟩ ↦
        ⟨⟨Or.inl ha, Or.inr (by simpa [abs_of_pos hb] using hbI)⟩, hb⟩⟩
      have ha : a = 0 := hab.resolve_right hb.ne'
      exact ⟨ha, hb, by simpa [abs_of_pos hb] using hI.resolve_left (by simp [ha, h0not])⟩
    · refine ⟨fun ⟨⟨hab, hI⟩, hb⟩ ↦ ?_, fun ⟨ha, hb, hbI⟩ ↦
        ⟨⟨Or.inl ha, Or.inr (by simpa [abs_of_neg hb] using hbI)⟩, hb⟩⟩
      have ha : a = 0 := hab.resolve_right hb.ne
      exact ⟨ha, hb, by simpa [abs_of_neg hb] using hI.resolve_left (by simp [ha, h0not])⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hval : i ≠ j := fun h ↦ hij (Fin.ext h)
    refine Set.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      try exact hval rfl
    all_goals simp only [C] at h₁ h₂; dsimp at h₁ h₂; linarith

/-- At `(0, 0)`, `planarFourProngFoliation` has `4` global plaque separatrices (the four open
coordinate half-axes). -/
theorem ncard_plaqueSeparatrices_planarFourProngFoliation_zero :
    (planarFourProngFoliation.plaqueSeparatrices Set.univ (0, 0)).ncard = 4 := by
  rw [planarFourProngFoliation.plaqueSeparatrices_def,
    planarFourProngFoliation.plaqueComponent_univ, planarFourProngFoliation_leaf,
    planarFourProngLeaf_of_mul_eq_zero (by simp)]
  have hpunc : {p : ℝ × ℝ | p.1 * p.2 = 0} \ {(0, 0)} =
      {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ Set.Ioi (0 : ℝ) ∨ |p.2| ∈ Set.Ioi (0 : ℝ))} := by
    ext ⟨a, b⟩
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, not_and,
      Set.mem_Ioi, abs_pos]
    exact ⟨fun ⟨hab, hne⟩ ↦ ⟨hab, by by_contra! h; exact hne h.1 h.2⟩,
      fun ⟨hab, hor⟩ ↦ ⟨hab, fun ha hb ↦ hor.elim (fun h ↦ h ha) fun h ↦ h hb⟩⟩
  rw [hpunc]
  exact ncard_four_axis_rays isPreconnected_Ioi (fun _ ht ↦ ht) zero_lt_one

/-- On every open square `(-r, r) × (-r, r)` (`r > 0`) around `(0, 0)`, `planarFourProngFoliation`
realizes its prong count `P(0, 0) = 4` locally via `4` plaque separatrices. -/
theorem planarFourProngFoliation_local_prongs_zero {r : ℝ} (hr : 0 < r) :
    (planarFourProngFoliation.plaqueSeparatrices
      (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r) (0, 0)).ncard =
      planarFourProngFoliation.prongs (0, 0) := by
  rw [planarFourProngFoliation_prongs_zero, planarFourProngFoliation.plaqueSeparatrices_def,
    planarFourProngFoliation.plaqueComponent_def, planarFourProngFoliation_leaf,
    planarFourProngLeaf_of_mul_eq_zero (by simp)]
  let cross : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 * p.2 = 0} ∩ (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r)
  have hpc : IsPathConnected cross :=
    ⟨(0, 0), ⟨by simp, ⟨by linarith, hr⟩, ⟨by linarith, hr⟩⟩,
      fun {p} ⟨hp0, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦ ⟨{
        toFun := fun t ↦ ((t : ℝ) * p.1, (t : ℝ) * p.2)
        continuous_toFun := (continuous_subtype_val.mul continuous_const).prodMk
          (continuous_subtype_val.mul continuous_const)
        source' := by simp
        target' := by simp }, fun t ↦ ⟨by
          change (t : ℝ) * p.1 * ((t : ℝ) * p.2) = 0
          calc (t : ℝ) * p.1 * ((t : ℝ) * p.2) = (t : ℝ) ^ 2 * (p.1 * p.2) := by ring
            _ = 0 := by rw [hp0, mul_zero],
          ⟨by dsimp; nlinarith [t.2.1, t.2.2], by dsimp; nlinarith [t.2.1, t.2.2]⟩,
          ⟨by dsimp; nlinarith [t.2.1, t.2.2], by dsimp; nlinarith [t.2.1, t.2.2]⟩⟩⟩⟩
  have hcomp : connectedComponentIn cross (0, 0) = cross :=
    hpc.isConnected.isPreconnected.connectedComponentIn
      ⟨by simp, ⟨by linarith, hr⟩, ⟨by linarith, hr⟩⟩
  have hpunc : cross \ {(0, 0)} =
      {p : ℝ × ℝ | p.1 * p.2 = 0 ∧ (|p.1| ∈ Set.Ioo 0 r ∨ |p.2| ∈ Set.Ioo 0 r)} := by
    ext ⟨a, b⟩
    simp only [cross, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Ioo, Set.mem_singleton_iff, Prod.mk.injEq, not_and, abs_pos, abs_lt]
    refine ⟨fun ⟨⟨hab, ha, hb⟩, hne⟩ ↦ ⟨hab, ?_⟩, fun ⟨hab, hor⟩ ↦ ⟨⟨hab, ?_⟩, ?_⟩⟩
    · by_cases ha0 : a = 0
      · exact Or.inr ⟨hne ha0, hb⟩
      · exact Or.inl ⟨ha0, ha⟩
    · rcases hor with ⟨ha0, ha⟩ | ⟨hb0, hb⟩
      · have hb0 : b = 0 := (mul_eq_zero.mp hab).resolve_left ha0
        exact ⟨ha, hb0 ▸ ⟨by linarith, hr⟩⟩
      · have ha0 : a = 0 := (mul_eq_zero.mp hab).resolve_right hb0
        exact ⟨ha0 ▸ ⟨by linarith, hr⟩, hb⟩
    · exact fun ha0 hb0 ↦ hor.elim (fun h ↦ h.1 ha0) fun h ↦ h.1 hb0
  change {C : Set (ℝ × ℝ) | ∃ y ∈ connectedComponentIn cross (0, 0) \ {(0, 0)},
    C = connectedComponentIn (connectedComponentIn cross (0, 0) \ {(0, 0)}) y}.ncard = 4
  rw [hcomp, hpunc]
  exact ncard_four_axis_rays isPreconnected_Ioo (fun _ ht ↦ ht.1)
    (t₀ := r / 2) ⟨by linarith, by linarith⟩

end PlanarFourProngSaddle

section WitnessesAndComplexes

/-- Vertical unit segment `s ↦ (x₀, s)` on `ℝ × ℝ` is transverse to `planarHorizontalFoliation`. -/
theorem isTransverseArc_planarHorizontalFoliation_verticalSeg (x₀ : ℝ) :
    planarHorizontalFoliation.IsTransverseArc (fun s : ℝ ↦ (x₀, s)) := by
  refine SingularFoliation.IsTransverseArc.of_leaf_injOn
    (Continuous.prodMk_right x₀).continuousOn (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)
    (by simp) fun s₁ _ s₂ _ hleaf ↦ ?_
  dsimp only at hleaf
  have hmem : (x₀, s₁) ∈ planarHorizontalFoliation.leaf (x₀, s₁) := rfl
  rw [hleaf] at hmem; exact hmem

/-- Horizontal unit segment `s ↦ (s, y₀)` is not transverse to `planarHorizontalFoliation`. -/
theorem not_isTransverseArc_planarHorizontalFoliation_horizontalSeg (y₀ : ℝ) :
    ¬ planarHorizontalFoliation.IsTransverseArc (fun s : ℝ ↦ (s, y₀)) := by
  intro h
  obtain ⟨U, _, δ, hδ, hsub, hinj⟩ := h.local_plaque_injOn (t := 0) ⟨le_rfl, zero_le_one⟩
  set s := min (δ / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs1 : s ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hsd : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hseg : IsPreconnected ((fun u : ℝ ↦ (u, y₀)) '' Set.Icc 0 s) :=
    isPreconnected_Icc.image _ (Continuous.prodMk_left y₀).continuousOn
  have hseg_sub : (fun u : ℝ ↦ (u, y₀)) '' Set.Icc 0 s ⊆
      planarHorizontalFoliation.leaf (0, y₀) ∩ U := by
    rintro _ ⟨u, ⟨hu0, hus⟩, rfl⟩
    exact ⟨rfl, hsub ⟨u, ⟨⟨hu0, hus.trans hs1⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩⟩
  have hmem : (s, y₀) ∈ planarHorizontalFoliation.plaqueComponent U (0, y₀) := by
    rw [planarHorizontalFoliation.plaqueComponent_def]
    exact hseg.subset_connectedComponentIn ⟨0, ⟨le_rfl, hs0.le⟩, rfl⟩ hseg_sub
      ⟨s, ⟨hs0.le, le_rfl⟩, rfl⟩
  have heq : planarHorizontalFoliation.plaqueComponent U (s, y₀) =
      planarHorizontalFoliation.plaqueComponent U (0, y₀) := by
    simp only [planarHorizontalFoliation.plaqueComponent_def] at hmem ⊢
    have hlf : planarHorizontalFoliation.leaf (s, y₀) =
        planarHorizontalFoliation.leaf (0, y₀) := by simp
    rw [hlf]
    exact (connectedComponentIn_eq hmem).symm
  exact hs0.ne' (hinj ⟨⟨hs0.le, hs1⟩, ⟨by linarith, by linarith⟩⟩
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩ heq)

/-- Any two vertical unit segments `s ↦ (x₀, s)` and `s ↦ (x₁, s)` are leaf-isotopic for
`planarHorizontalFoliation`. -/
theorem areLeafIsotopic_planarHorizontalFoliation_verticalSeg (x₀ x₁ : ℝ) :
    planarHorizontalFoliation.AreLeafIsotopic (fun s ↦ (x₀, s)) (fun s ↦ (x₁, s)) := by
  rw [planarHorizontalFoliation.areLeafIsotopic_iff]
  refine ⟨fun p ↦ ((1 - p.2) * x₀ + p.2 * x₁, p.1), ?_⟩
  rw [planarHorizontalFoliation.isLeafIsotopy_iff]
  exact ⟨((((continuous_const.sub continuous_snd).mul continuous_const).add
      (continuous_snd.mul continuous_const)).prodMk continuous_fst).continuousOn,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun t _ ↦ isTransverseArc_planarHorizontalFoliation_verticalSeg ((1 - t) * x₀ + t * x₁),
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Vertically shifting `s ↦ (0, s)` to `s ↦ (0, s + 1)` leaves the initial horizontal leaf, so the
two transverse arcs are not leaf-isotopic for `planarHorizontalFoliation`. -/
theorem not_areLeafIsotopic_planarHorizontalFoliation_shifted :
    ¬ planarHorizontalFoliation.AreLeafIsotopic (fun s ↦ (0, s)) (fun s ↦ (0, s + 1)) :=
  fun h ↦ by have hm := h.apply_zero_mem_leaf; simp at hm

private def rectSideGlue {numFaces numEdges : ℕ} (hside : numFaces * 4 = numEdges * 2) :
    Fin numFaces × Fin 4 ≃ Fin numEdges × Fin 2 :=
  finProdFinEquiv.trans <| (finCongr hside).trans finProdFinEquiv.symm

private def constProngCornerEquiv {S : Type*} [TopologicalSpace S] {F : SingularFoliation S}
    {vertices : Finset S} {n m numFaces : ℕ} (eV : Fin n ≃ vertices)
    (hm : ∀ v : vertices, 2 * F.prongs v.1 = m) (hcard : numFaces * 4 = n * m) :
    Fin numFaces × Fin 4 ≃ Σ v : vertices, Fin (2 * F.prongs v.1) :=
  finProdFinEquiv.trans <| (finCongr hcard).trans <| finProdFinEquiv.symm.trans <|
    (Equiv.prodCongrLeft fun _ ↦ eV).trans <| (Equiv.sigmaEquivProd vertices (Fin m)).symm.trans <|
      Equiv.sigmaCongrRight fun v ↦ finCongr (hm v).symm

private def indexedSheetFoliation (n : ℕ) (F : SingularFoliation (ℝ × ℝ)) :
    SingularFoliation (Fin n × (ℝ × ℝ)) where
  leaf ix := Prod.mk ix.1 '' F.leaf ix.2
  singularities := Set.univ ×ˢ F.singularities
  prongs ix := F.prongs ix.2
  mem_leaf_self ix := ⟨ix.2, F.mem_leaf_self ix.2, rfl⟩
  leaf_eq_of_mem {ix jy} h := by
    rcases ix, jy, h with ⟨⟨i, x⟩, ⟨j, y⟩, ⟨z, hz, hzij⟩⟩
    rcases Prod.mk.inj hzij with ⟨rfl, rfl⟩; simp [F.leaf_eq_of_mem hz]
  isPathConnected_leaf ix := (F.isPathConnected_leaf ix.2).image (Continuous.prodMk_right ix.1)
  finite_singularities := Set.finite_univ.prod F.finite_singularities
  prongs_of_notMem {ix} h := F.prongs_of_notMem fun hx ↦ h ⟨trivial, hx⟩
  prongs_of_mem {ix} h := F.prongs_of_mem h.2

private def originSheetEmb (n : ℕ) : Fin n ↪ Fin n × (ℝ × ℝ) where
  toFun i := (i, (0, 0))
  inj' _ _ h := (Prod.mk.inj h).1

private def originSheetVertices (n : ℕ) : Finset (Fin n × (ℝ × ℝ)) :=
  Finset.univ.map (originSheetEmb n)

private def originSheetVerticesEquiv (n : ℕ) : Fin n ≃ originSheetVertices n where
  toFun i := ⟨originSheetEmb n i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  invFun v := v.1.1
  left_inv _ := rfl
  right_inv v := by
    rcases Finset.mem_map.mp v.2 with ⟨i, _, hi⟩
    exact Subtype.ext ((congr_arg (originSheetEmb n) (congr_arg Prod.fst hi).symm).trans hi)

private lemma snd_originSheetVertices {n : ℕ} (v : originSheetVertices n) : v.1.2 = (0, 0) := by
  rcases Finset.mem_map.mp v.2 with ⟨i, _, hi⟩; exact (congr_arg Prod.snd hi).symm

/-- `Nontrivial` witness for `FoliatedRectComplex planarHorizontalFoliation` via `1`-square and
`2`-square torus complexes of Euler characteristic `0`. -/
scoped instance instNontrivialFoliatedRectComplexPlanarHorizontal :
    Nontrivial (FoliatedRectComplex planarHorizontalFoliation) := by
  let V₁ : Finset (ℝ × ℝ) := {(0, 0)}
  let V₂ : Finset (ℝ × ℝ) := {(0, 0), (1, 0)}
  have hmem0 : ((0 : ℝ), (0 : ℝ)) ∈ V₂ := by simp [V₂]
  have hmem1 : ((1 : ℝ), (0 : ℝ)) ∈ V₂ := by simp [V₂]
  let e₁ : Fin 1 ≃ V₁ :=
    { toFun := fun _ ↦ ⟨(0, 0), Finset.mem_singleton_self _⟩
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun v ↦ Subtype.ext (Finset.mem_singleton.mp v.2).symm }
  let e₂ : Fin 2 ≃ V₂ :=
    { toFun := fun i ↦ if i.1 = 0 then ⟨(0, 0), hmem0⟩ else ⟨(1, 0), hmem1⟩
      invFun := fun v ↦ if v.1.1 = 0 then 0 else 1
      left_inv := fun ⟨i, hi⟩ ↦ by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> norm_num
      right_inv := fun ⟨p, hp⟩ ↦ by
        rcases (by simpa [V₂] using hp : p = (0, 0) ∨ p = (1, 0)) with rfl | rfl <;>
          exact Subtype.ext (by norm_num) }
  let C₁ : FoliatedRectComplex planarHorizontalFoliation :=
    { vertices := V₁, vertices_nonempty := Finset.singleton_nonempty _,
      singularities_subset := Set.empty_subset _, numEdges := 2, numFaces := 1,
      numFaces_pos := le_rfl, sideGlue := rectSideGlue rfl,
      cornerEquiv := constProngCornerEquiv e₁ (fun _ ↦ rfl) rfl }
  let C₂ : FoliatedRectComplex planarHorizontalFoliation :=
    { vertices := V₂, vertices_nonempty := ⟨(0, 0), hmem0⟩,
      singularities_subset := Set.empty_subset _, numEdges := 4, numFaces := 2,
      numFaces_pos := by decide, sideGlue := rectSideGlue rfl,
      cornerEquiv := constProngCornerEquiv e₂ (fun _ ↦ rfl) rfl }
  exact ⟨C₁, C₂, fun h ↦ by simpa [C₁, C₂] using congr_arg FoliatedRectComplex.numFaces h⟩

/-- Concrete realization witnesses for foliated rectangular complexes at sphere (`χ = 2`), torus
(`χ = 0`), and genus-`2` (`χ = -2`) Euler characteristics. -/
theorem exists_foliatedRectComplex_sphere_torus_genusTwo :
    (∃ (S : Type) (_ : TopologicalSpace S) (F : SingularFoliation S) (C : FoliatedRectComplex F),
      C.eulerChar = 2 ∧ ∀ s ∈ F.singularities, F.prongs s = 1) ∧
    (∃ (S : Type) (_ : TopologicalSpace S) (F : SingularFoliation S) (C : FoliatedRectComplex F),
      C.eulerChar = 0 ∧ ∀ s ∈ F.singularities, F.prongs s ≠ 1) ∧
    (∃ (S : Type) (_ : TopologicalSpace S) (F : SingularFoliation S) (C : FoliatedRectComplex F),
      C.eulerChar = 2 - 2 * (2 : ℤ)) := by
  refine ⟨⟨Fin 4 × (ℝ × ℝ), inferInstance, indexedSheetFoliation 4 planarOneProngFoliation,
    { vertices := originSheetVertices 4
      vertices_nonempty := ⟨originSheetEmb 4 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
      singularities_subset := fun ⟨i, p⟩ ⟨_, hp⟩ ↦ by
        obtain rfl : p = (0, 0) := Set.mem_singleton_iff.mp hp
        exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      numEdges := 4, numFaces := 2, numFaces_pos := by decide, sideGlue := rectSideGlue rfl
      cornerEquiv := constProngCornerEquiv (m := 2) (originSheetVerticesEquiv 4)
        (fun v ↦ by
          change 2 * planarOneProngFoliation.prongs v.1.2 = 2
          rw [snd_originSheetVertices v, planarOneProngFoliation_prongs_zero]) rfl },
    by simp [FoliatedRectComplex.eulerChar_def, originSheetVertices],
    fun ⟨_, p⟩ ⟨_, hp⟩ ↦ by
      obtain rfl : p = (0, 0) := Set.mem_singleton_iff.mp hp
      exact planarOneProngFoliation_prongs_zero⟩,
    ⟨ℝ × ℝ, inferInstance, planarHorizontalFoliation,
      { vertices := {(0, 0)}, vertices_nonempty := Finset.singleton_nonempty _,
        singularities_subset := Set.empty_subset _, numEdges := 2, numFaces := 1,
        numFaces_pos := le_rfl, sideGlue := rectSideGlue rfl,
        cornerEquiv := constProngCornerEquiv
          { toFun := fun _ ↦ ⟨(0, 0), Finset.mem_singleton_self _⟩, invFun := fun _ ↦ 0,
            left_inv := fun _ ↦ Subsingleton.elim _ _,
            right_inv := fun v ↦ Subtype.ext (Finset.mem_singleton.mp v.2).symm }
          (fun _ ↦ rfl) rfl },
      by simp [FoliatedRectComplex.eulerChar_def], fun _ hs ↦ False.elim hs⟩,
    ⟨Fin 2 × (ℝ × ℝ), inferInstance, indexedSheetFoliation 2 planarFourProngFoliation,
      { vertices := originSheetVertices 2
        vertices_nonempty := ⟨originSheetEmb 2 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
        singularities_subset := fun ⟨i, p⟩ ⟨_, hp⟩ ↦ by
          obtain rfl : p = (0, 0) := Set.mem_singleton_iff.mp hp
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        numEdges := 8, numFaces := 4, numFaces_pos := by decide, sideGlue := rectSideGlue rfl
        cornerEquiv := constProngCornerEquiv (m := 8) (originSheetVerticesEquiv 2)
          (fun v ↦ by
            change 2 * planarFourProngFoliation.prongs v.1.2 = 8
            rw [snd_originSheetVertices v, planarFourProngFoliation_prongs_zero]) rfl },
      by simp [FoliatedRectComplex.eulerChar_def, originSheetVertices]⟩⟩

end WitnessesAndComplexes

end Dynamics
