module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TauCeti.Geometry.Manifold.SmoothEmbedding.SmoothAmbientIsotopy.Basic
public import TauCeti.KnotTheory.SmoothCircle
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Unknot
public import TauCeti.Topology.MappingTorus.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Fibered Knots and Canonical Stereographic Embedding into `S³`

This module provides (under standard Lean axioms) topological foundations for fibered knots and the
canonical stereographic embedding of `ℝ³` into `S³`:

1. **Fibered knots (`PaperLib.KnotTheory.FloerHomology.IsFiberedKnot`)**: a loop `f : Circle → X`
   in a topological space `X` is *fibered* when it admits a solid torus neighbourhood
   `Φ : SolidTorus → X` whose exterior `knotExterior (Φ := Φ)` fibers over the circle
   (`TauCeti.FibersOverCircle`). We establish invariance under ambient homeomorphisms, circle
   reparametrizations, ambient diffeomorphisms, and smooth ambient isotopies; prove that every
   trivial product `F × Circle` (with `F` nonempty) fibers over the circle via
   `MappingTorus (Homeomorph.refl F) ≃ₜ F × UnitAddCircle`; deduce that the unknot
   `TauCeti.unknot` is fibered (`PaperLib.KnotTheory.FloerHomology.isFiberedKnot_unknot`); and
   record the non-tautology witness that constant loops are not fibered
   (`PaperLib.KnotTheory.FloerHomology.not_isFiberedKnot_const`).
2. **Canonical stereographic embedding
   (`PaperLib.KnotTheory.FloerHomology.stereographicInvThree`)**:
   inverse stereographic projection from `stereographicNorthPole = (0, 0, 0, 1) ∈ S³` embeds `ℝ³`
   openly into `S³`, extends every self-homeomorphism of `ℝ³` to a self-homeomorphism of `S³`
   (`PaperLib.KnotTheory.FloerHomology.extendHomeomorphToSphere`), and maps the circle of
   radius `2` in the `xy`-plane onto `Set.range TauCeti.unknot`.

## Main definitions

- `PaperLib.KnotTheory.FloerHomology.MappingTorus.homeomorphProdUnitAddCircle`: canonical
  identification `MappingTorus (Homeomorph.refl F) ≃ₜ F × UnitAddCircle`.
- `PaperLib.KnotTheory.FloerHomology.IsFiberedKnot`: fiberedness predicate for loops `Circle → X`
  via circle-fibered solid torus exteriors.
- `PaperLib.KnotTheory.FloerHomology.stereographicNorthPole`,
  `PaperLib.KnotTheory.FloerHomology.euclideanThreeEquivOrth`,
  `PaperLib.KnotTheory.FloerHomology.onePointEuclideanThreeHomeoSphere`,
  `PaperLib.KnotTheory.FloerHomology.stereographicInvThree`,
  `PaperLib.KnotTheory.FloerHomology.extendHomeomorphToSphere`: canonical inverse stereographic
  embedding of `ℝ³` into `S³` and one-point-compactification extension of self-homeomorphisms.

## Main results

- `PaperLib.KnotTheory.FloerHomology.fibersOverCircle_prod_circle`,
  `PaperLib.KnotTheory.FloerHomology.fibersOverCircle_solidTorus`: fibering over the circle for
  products `F × Circle` (with `F` nonempty) and `SolidTorus`.
- `PaperLib.KnotTheory.FloerHomology.isFiberedKnot_iff`,
  `PaperLib.KnotTheory.FloerHomology.IsFiberedKnot.of_homeomorph`,
  `PaperLib.KnotTheory.FloerHomology.isFiberedKnot_comp_homeomorph_iff`,
  `PaperLib.KnotTheory.FloerHomology.IsFiberedKnot.comp_circleHomeomorph`,
  `PaperLib.KnotTheory.FloerHomology.isFiberedKnot_comp_circleHomeomorph_iff`,
  `PaperLib.KnotTheory.FloerHomology.isFiberedKnot_transDiffeomorph`,
  `PaperLib.KnotTheory.FloerHomology.isFiberedKnot_transDiffeomorph_iff`,
  `PaperLib.KnotTheory.FloerHomology.IsFiberedKnot.of_smoothAmbientIsotopic`,
  `PaperLib.KnotTheory.FloerHomology.isFiberedKnot_iff_of_smoothAmbientIsotopic`,
  `PaperLib.KnotTheory.FloerHomology.isFiberedKnot_unknot`,
  `PaperLib.KnotTheory.FloerHomology.not_isFiberedKnot_const`:
  characterizations, invariances, unknot witness, and non-tautology constant-loop witness for
  fibered knots.
- `PaperLib.KnotTheory.FloerHomology.norm_stereographicNorthPole`,
  `PaperLib.KnotTheory.FloerHomology.coe_euclideanThreeEquivOrth_apply`,
  `PaperLib.KnotTheory.FloerHomology.onePointEuclideanThreeHomeoSphere_coe`,
  `PaperLib.KnotTheory.FloerHomology.onePointEuclideanThreeHomeoSphere_infty`,
  `PaperLib.KnotTheory.FloerHomology.stereographicInvThree_eq_stereoInvFun`,
  `PaperLib.KnotTheory.FloerHomology.isOpenEmbedding_stereographicInvThree`,
  `PaperLib.KnotTheory.FloerHomology.isEmbedding_stereographicInvThree`,
  `PaperLib.KnotTheory.FloerHomology.extendHomeomorphToSphere_refl`,
  `PaperLib.KnotTheory.FloerHomology.extendHomeomorphToSphere_symm`,
  `PaperLib.KnotTheory.FloerHomology.extendHomeomorphToSphere_trans`,
  `PaperLib.KnotTheory.FloerHomology.extendHomeomorphToSphere_northPole`,
  `PaperLib.KnotTheory.FloerHomology.extendHomeomorphToSphere_stereographicInvThree`,
  `PaperLib.KnotTheory.FloerHomology.image_stereographicInvThree_circle_radius_two`:
  explicit formulas, openness, embedding, extension functoriality, and radius-`2` circle unknot
  image.

## References

- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, 1976,
  ISBN `0-914098-16-0`.
- G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics **5**,
  Walter de Gruyter, Berlin, 2003, `doi:10.1515/9783110198034`, ISBN `3-11-017005-1`.
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer-Verlag, New York, 1997, `doi:10.1007/978-1-4612-0691-0`, ISBN `0-387-98254-X`.
-/

public section

universe u

open Metric Set Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace PaperLib.KnotTheory.FloerHomology

open TauCeti

/-! ### Part 1: Trivial mapping tori and the canonical fibered-knot predicate -/

section FiberedKnot

private lemma homeomorph_refl_zpow_apply {F : Type*} [TopologicalSpace F] (n : ℤ) (x : F) :
    (Homeomorph.refl F ^ n) x = x := by
  have h1 : Homeomorph.refl F = (1 : F ≃ₜ F) := rfl
  rw [h1, one_zpow]
  rfl

/-- The mapping torus of the identity homeomorphism on `F` is canonically homeomorphic to
`F × UnitAddCircle`. -/
noncomputable def MappingTorus.homeomorphProdUnitAddCircle (F : Type*) [TopologicalSpace F] :
    TauCeti.MappingTorus (Homeomorph.refl F) ≃ₜ F × UnitAddCircle := by
  let f : TauCeti.MappingTorus (Homeomorph.refl F) → F × UnitAddCircle :=
    TauCeti.MappingTorus.lift (Homeomorph.refl F)
      (fun p ↦ (p.1, (p.2 : UnitAddCircle))) fun n x t ↦ by
      dsimp only
      have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
      rw [homeomorph_refl_zpow_apply, AddCircle.coe_add, hn, add_zero]
  have hf_mk : ∀ (x : F) (t : ℝ),
      f (TauCeti.MappingTorus.mk (Homeomorph.refl F) x t) = (x, (t : UnitAddCircle)) :=
    fun x t ↦ TauCeti.MappingTorus.lift_mk (Homeomorph.refl F) _ _ x t
  have hf_cont : Continuous f :=
    TauCeti.MappingTorus.continuous_lift (Homeomorph.refl F) _
      (continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))
  have hf_comp : f ∘ (fun p : F × ℝ ↦ TauCeti.MappingTorus.mk (Homeomorph.refl F) p.1 p.2) =
      Prod.map id ((↑) : ℝ → UnitAddCircle) := funext fun p ↦ hf_mk p.1 p.2
  have hf_inj : Function.Injective f := by
    intro a b hab
    obtain ⟨⟨x, t⟩, rfl⟩ := TauCeti.MappingTorus.mk_surjective (Homeomorph.refl F) a
    obtain ⟨⟨y, s⟩, rfl⟩ := TauCeti.MappingTorus.mk_surjective (Homeomorph.refl F) b
    rw [hf_mk, hf_mk] at hab
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd hab).symm)
    rw [TauCeti.MappingTorus.mk_eq_iff]
    refine ⟨-n, ?_, ?_⟩
    · rw [homeomorph_refl_zpow_apply]
      exact (congrArg Prod.fst hab).symm
    · simp only [zsmul_eq_mul, mul_one] at hn
      push_cast
      linarith
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨⟨x, t⟩, hxt⟩ := (Function.surjective_id.prodMap QuotientAddGroup.mk_surjective) q
    exact ⟨TauCeti.MappingTorus.mk (Homeomorph.refl F) x t, (hf_mk x t).trans hxt⟩
  have hf_open : IsOpenMap f := by
    intro U hU
    have himg : f '' U = Prod.map id ((↑) : ℝ → UnitAddCircle) ''
        ((fun p : F × ℝ ↦ TauCeti.MappingTorus.mk (Homeomorph.refl F) p.1 p.2) ⁻¹' U) := by
      rw [← hf_comp, Set.image_comp,
        Set.image_preimage_eq U (TauCeti.MappingTorus.mk_surjective (Homeomorph.refl F))]
    rw [himg]
    exact (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe) _
      (hU.preimage (TauCeti.MappingTorus.continuous_mk (Homeomorph.refl F)))
  have hf_emb : IsOpenEmbedding f :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj hf_open
  exact (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).toHomeomorphOfIsInducing
    hf_emb.isEmbedding.isInducing

/-- Evaluation of `MappingTorus.homeomorphProdUnitAddCircle` on a quotient class
`TauCeti.MappingTorus.mk (Homeomorph.refl F) x t`. -/
@[simp]
theorem MappingTorus.homeomorphProdUnitAddCircle_mk {F : Type*} [TopologicalSpace F]
    (x : F) (t : ℝ) :
    MappingTorus.homeomorphProdUnitAddCircle F
        (TauCeti.MappingTorus.mk (Homeomorph.refl F) x t) =
      (x, (t : UnitAddCircle)) :=
  TauCeti.MappingTorus.lift_mk (Homeomorph.refl F) _ _ x t

/-- Any product `F × Circle` with a nonempty topological space `F` fibers over the circle, via the
trivial mapping torus `MappingTorus (Homeomorph.refl F)`. -/
theorem fibersOverCircle_prod_circle (F : Type*) [TopologicalSpace F] [Nonempty F] :
    FibersOverCircle (F × Circle) := by
  let e : F × Circle ≃ₜ TauCeti.MappingTorus (Homeomorph.refl F) :=
    ((Homeomorph.refl F).prodCongr (AddCircle.homeomorphCircle one_ne_zero).symm).trans
      (MappingTorus.homeomorphProdUnitAddCircle F).symm
  exact e.fibersOverCircle (fibersOverCircle_mappingTorus (Homeomorph.refl F))

/-- The closed solid torus `D² × S¹` fibers over the circle. -/
theorem fibersOverCircle_solidTorus : FibersOverCircle SolidTorus :=
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, by simp⟩⟩
  fibersOverCircle_prod_circle (closedBall (0 : ℂ) 1)

/-- A loop `f : Circle → X` in a topological space `X` is a **fibered knot** when it admits a solid
torus neighbourhood `Φ : SolidTorus → X` whose exterior `knotExterior (Φ := Φ)` fibers over the
circle (`TauCeti.FibersOverCircle`). -/
@[expose]
def IsFiberedKnot {X : Type*} [TopologicalSpace X] (f : Circle → X) : Prop :=
  ∃ Φ : SolidTorus → X,
    IsSolidTorusNeighborhood f Φ ∧ FibersOverCircle (knotExterior (Φ := Φ))

/-- Defining characterization of `PaperLib.KnotTheory.FloerHomology.IsFiberedKnot`. -/
@[grind =]
theorem isFiberedKnot_iff {X : Type*} [TopologicalSpace X] {f : Circle → X} :
    IsFiberedKnot f ↔
      ∃ Φ : SolidTorus → X,
        IsSolidTorusNeighborhood f Φ ∧ FibersOverCircle (knotExterior (Φ := Φ)) :=
  Iff.rfl

private theorem image_knotExterior_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (Φ : SolidTorus → X) :
    e '' knotExterior (Φ := Φ) = knotExterior (Φ := e ∘ Φ) := by
  ext y
  simp only [mem_image, mem_knotExterior, image_comp]
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hze⟩
    exact hx (e.injective hze ▸ hz)
  · intro hy
    exact ⟨e.symm y, fun h ↦ hy ⟨e.symm y, h, e.apply_symm_apply y⟩, e.apply_symm_apply y⟩

/-- Homeomorphic ambient transport preserves fibered knots. -/
theorem IsFiberedKnot.of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Circle → X} (h : IsFiberedKnot f) (e : X ≃ₜ Y) :
    IsFiberedKnot (e ∘ f) := by
  obtain ⟨Φ, hΦ, hfib⟩ := h
  refine ⟨e ∘ Φ, hΦ.comp e.isOpenEmbedding, ?_⟩
  let he : knotExterior (Φ := e ∘ Φ) ≃ₜ knotExterior (Φ := Φ) :=
    (Homeomorph.setCongr (image_knotExterior_comp e Φ).symm).trans (e.image _).symm
  exact he.fibersOverCircle hfib

/-- Being a fibered knot is invariant under postcomposition by an ambient homeomorphism. -/
@[simp]
theorem isFiberedKnot_comp_homeomorph_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : Circle → X) :
    IsFiberedKnot (e ∘ f) ↔ IsFiberedKnot f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_homeomorph e⟩
  have hback : e.symm ∘ (e ∘ f) = f := funext fun z ↦ e.symm_apply_apply (f z)
  simpa only [hback] using h.of_homeomorph e.symm

private theorem knotExterior_comp_prodMap {X : Type*} (Φ : SolidTorus → X) (g : Circle ≃ₜ Circle) :
    knotExterior (Φ := Φ ∘ Prod.map id g) = knotExterior (Φ := Φ) := by
  ext x
  simp only [mem_knotExterior, image_comp]
  have himg : Prod.map id g '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} := by
    ext p
    refine ⟨fun ⟨_, hq, hEq⟩ ↦ hEq ▸ hq,
      fun hp ↦ ⟨(p.1, g.symm p.2), hp, Prod.ext rfl (g.apply_symm_apply p.2)⟩⟩
  rw [himg]

/-- Reparametrizing the circle by a self-homeomorphism preserves fibered knots. -/
theorem IsFiberedKnot.comp_circleHomeomorph {X : Type*} [TopologicalSpace X]
    {f : Circle → X} (h : IsFiberedKnot f) (g : Circle ≃ₜ Circle) :
    IsFiberedKnot (f ∘ g) := by
  obtain ⟨Φ, hΦ, hfib⟩ := h
  refine ⟨Φ ∘ Prod.map id g, hΦ.comp_prodMap g, ?_⟩
  exact (Homeomorph.setCongr (knotExterior_comp_prodMap Φ g)).fibersOverCircle hfib

/-- Being a fibered knot is invariant under circle reparametrization. -/
@[simp]
theorem isFiberedKnot_comp_circleHomeomorph_iff {X : Type*} [TopologicalSpace X]
    (f : Circle → X) (g : Circle ≃ₜ Circle) :
    IsFiberedKnot (f ∘ g) ↔ IsFiberedKnot f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_circleHomeomorph g⟩
  have hback : (f ∘ g) ∘ g.symm = f := funext fun z ↦ congrArg f (g.apply_symm_apply z)
  simpa only [hback] using h.comp_circleHomeomorph g.symm

/-- Transporting a smooth circle embedding by an ambient diffeomorphism preserves fiberedness. -/
theorem isFiberedKnot_transDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M P : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {K : SmoothCircleEmbedding I M} (h : IsFiberedKnot (K : Circle → M))
    (φ : M ≃ₘ⟮I, I⟯ P) :
    IsFiberedKnot (K.transDiffeomorph φ : Circle → P) := by
  have hcoe : (K.transDiffeomorph φ : Circle → P) = φ.toHomeomorph ∘ (K : Circle → M) :=
    funext fun z ↦ SmoothEmbedding.transDiffeomorph_apply K φ z
  rw [hcoe]
  exact h.of_homeomorph φ.toHomeomorph

/-- Being a fibered knot is invariant under ambient diffeomorphisms of smooth circle embeddings. -/
theorem isFiberedKnot_transDiffeomorph_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M P : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    (K : SmoothCircleEmbedding I M) (φ : M ≃ₘ⟮I, I⟯ P) :
    IsFiberedKnot (K.transDiffeomorph φ : Circle → P) ↔ IsFiberedKnot (K : Circle → M) := by
  have hcoe : (K.transDiffeomorph φ : Circle → P) = φ.toHomeomorph ∘ (K : Circle → M) :=
    funext fun z ↦ SmoothEmbedding.transDiffeomorph_apply K φ z
  rw [hcoe, isFiberedKnot_comp_homeomorph_iff]

/-- Smoothly ambient isotopic smooth circle embeddings are fibered simultaneously. -/
theorem IsFiberedKnot.of_smoothAmbientIsotopic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    {K₁ K₂ : SmoothCircleEmbedding I M}
    (hK : K₁.SmoothAmbientIsotopic K₂) (hfib : IsFiberedKnot (K₁ : Circle → M)) :
    IsFiberedKnot (K₂ : Circle → M) := by
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.mp hK
  have hcoe : (K₂ : Circle → M) = Φ.final.toHomeomorph ∘ (K₁ : Circle → M) :=
    funext fun z ↦ (hΦ z).symm
  rw [hcoe]
  exact hfib.of_homeomorph Φ.final.toHomeomorph

/-- Smoothly ambient isotopic smooth circle embeddings have the same fiberedness status. -/
theorem isFiberedKnot_iff_of_smoothAmbientIsotopic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    {K₁ K₂ : SmoothCircleEmbedding I M} (hK : K₁.SmoothAmbientIsotopic K₂) :
    IsFiberedKnot (K₁ : Circle → M) ↔ IsFiberedKnot (K₂ : Circle → M) :=
  ⟨fun h ↦ h.of_smoothAmbientIsotopic hK, fun h ↦ h.of_smoothAmbientIsotopic hK.symm⟩

/-- **The unknot in `S³` is fibered**: its standard solid torus neighbourhood has exterior
homeomorphic to `SolidTorus = D² × S¹`, which fibers over the circle with disc fiber. -/
theorem isFiberedKnot_unknot :
    IsFiberedKnot (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨unknotSolidTorus, isSolidTorusNeighborhood_unknotSolidTorus,
    unknotExteriorHomeomorph.fibersOverCircle fibersOverCircle_solidTorus⟩

/-- Non-tautology witness for `PaperLib.KnotTheory.FloerHomology.IsFiberedKnot`: no constant loop
is fibered, since a solid torus neighbourhood restricts to an injective map on the core circle. -/
theorem not_isFiberedKnot_const {X : Type*} [TopologicalSpace X] (x₀ : X) :
    ¬ IsFiberedKnot (fun _ : Circle ↦ x₀) := by
  rintro ⟨Φ, hΦ, -⟩
  have h1 : Φ (0, (1 : Circle)) = Φ (0, (-1 : Circle)) := by
    rw [hΦ.apply_zero, hΦ.apply_zero]
  have h2 := congrArg Prod.snd (hΦ.isEmbedding.injective h1)
  have hne : (1 : Circle) ≠ -1 := fun heq ↦ by
    have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) heq
    norm_num at hre
  exact hne h2

/-- Non-vacuity and non-tautology witness for `PaperLib.KnotTheory.FloerHomology.IsFiberedKnot` on
the nontrivial ambient three-sphere `S³`: `S³` supports both a fibered knot (`unknot`) and a
non-fibered loop. -/
example :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      (∃ f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsFiberedKnot f) ∧
      (∃ f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ¬ IsFiberedKnot f) := by
  refine ⟨⟨⟨unknot 1, unknot (-1), fun h ↦ ?_⟩⟩,
    ⟨unknot, isFiberedKnot_unknot⟩,
    ⟨fun _ ↦ unknot 1, not_isFiberedKnot_const (unknot 1)⟩⟩
  have h1 : (1 : Circle) = -1 := unknot.isEmbedding.injective h
  have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) h1
  norm_num at hre

end FiberedKnot

/-! ### Part 2: Canonical stereographic embedding of `ℝ³` into `S³` -/

section StereographicThree

/-- The fourth standard basis vector `(0, 0, 0, 1) ∈ ℝ⁴`, used as the stereographic projection pole
for embedding `ℝ³` into `S³`. -/
@[expose]
noncomputable def stereographicNorthPole : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single 3 1

/-- The stereographic north pole has unit norm. -/
theorem norm_stereographicNorthPole : ‖stereographicNorthPole‖ = 1 := by
  simp [stereographicNorthPole]

/-- Canonical linear isometric identification of `ℝ³` with the orthogonal hyperplane
`(ℝ ∙ stereographicNorthPole)ᗮ ⊆ ℝ⁴`, sending `(x, y, z)` to `(x, y, z, 0)`. -/
noncomputable def euclideanThreeEquivOrth :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] (ℝ ∙ stereographicNorthPole)ᗮ where
  toFun p :=
    ⟨WithLp.toLp 2 ![p 0, p 1, p 2, 0], by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [stereographicNorthPole, EuclideanSpace.inner_single_left]⟩
  invFun q := WithLp.toLp 2 ![q.1 0, q.1 1, q.1 2]
  map_add' _ _ := Subtype.ext (by ext i; fin_cases i <;> simp)
  map_smul' _ _ := Subtype.ext (by ext i; fin_cases i <;> simp)
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv q := Subtype.ext <| by
    have hq3 : (q : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
      simpa [stereographicNorthPole, EuclideanSpace.inner_single_left] using
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.2
    ext i; fin_cases i <;> simp [hq3]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(WithLp.toLp 2 ![p 0, p 1, p 2, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ‖p‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    simp

/-- Underlying `ℝ⁴`-vector of `euclideanThreeEquivOrth p` obtained by appending `0` as the fourth
coordinate. -/
@[simp]
theorem coe_euclideanThreeEquivOrth_apply (p : EuclideanSpace ℝ (Fin 3)) :
    (euclideanThreeEquivOrth p : EuclideanSpace ℝ (Fin 4)) =
      WithLp.toLp 2 ![p 0, p 1, p 2, 0] :=
  (rfl)

/-- Canonical homeomorphism from the one-point compactification `OnePoint ℝ³` to the unit
three-sphere `S³`, sending `∞` to `stereographicNorthPole` and `p ∈ ℝ³` to its inverse
stereographic image. -/
noncomputable def onePointEuclideanThreeHomeoSphere :
    OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  euclideanThreeEquivOrth.toHomeomorph.onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere norm_stereographicNorthPole)

/-- `onePointEuclideanThreeHomeoSphere` sends the point at infinity `OnePoint.infty` to
`PaperLib.KnotTheory.FloerHomology.stereographicNorthPole`. -/
@[simp]
theorem onePointEuclideanThreeHomeoSphere_infty :
    onePointEuclideanThreeHomeoSphere (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin 3))) =
      ⟨stereographicNorthPole, mem_sphere_zero_iff_norm.mpr norm_stereographicNorthPole⟩ := by
  change onePointHyperplaneHomeoUnitSphere norm_stereographicNorthPole OnePoint.infty = _
  exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _

/-- Canonical inverse stereographic embedding of `ℝ³` into the unit three-sphere `S³` from
`stereographicNorthPole = (0, 0, 0, 1)`. -/
noncomputable def stereographicInvThree (p : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  onePointEuclideanThreeHomeoSphere (p : OnePoint (EuclideanSpace ℝ (Fin 3)))

/-- On finite points `p ∈ ℝ³`, `onePointEuclideanThreeHomeoSphere` agrees with
`PaperLib.KnotTheory.FloerHomology.stereographicInvThree`. -/
theorem onePointEuclideanThreeHomeoSphere_coe (p : EuclideanSpace ℝ (Fin 3)) :
    onePointEuclideanThreeHomeoSphere (p : OnePoint (EuclideanSpace ℝ (Fin 3))) =
      stereographicInvThree p := by
  rfl

/-- Explicit formula for `PaperLib.KnotTheory.FloerHomology.stereographicInvThree` in terms of
`stereoInvFun`. -/
theorem stereographicInvThree_eq_stereoInvFun (p : EuclideanSpace ℝ (Fin 3)) :
    stereographicInvThree p =
      stereoInvFun norm_stereographicNorthPole (euclideanThreeEquivOrth p) := by
  change onePointHyperplaneHomeoUnitSphere norm_stereographicNorthPole
      ((euclideanThreeEquivOrth p : (ℝ ∙ stereographicNorthPole)ᗮ) :
        OnePoint (ℝ ∙ stereographicNorthPole)ᗮ) = _
  exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ _

/-- `PaperLib.KnotTheory.FloerHomology.stereographicInvThree` is an open embedding of `ℝ³` into
`S³`. -/
theorem isOpenEmbedding_stereographicInvThree : IsOpenEmbedding stereographicInvThree :=
  onePointEuclideanThreeHomeoSphere.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

/-- `PaperLib.KnotTheory.FloerHomology.stereographicInvThree` is a topological embedding of `ℝ³`
into `S³`. -/
theorem isEmbedding_stereographicInvThree : IsEmbedding stereographicInvThree :=
  isOpenEmbedding_stereographicInvThree.isEmbedding

/-- Every self-homeomorphism `h : ℝ³ ≃ₜ ℝ³` extends canonically via one-point compactification
(`OnePoint.onePointCongr`) to a self-homeomorphism of `S³` fixing the north pole. -/
noncomputable def extendHomeomorphToSphere
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  onePointEuclideanThreeHomeoSphere.symm.trans
    (h.onePointCongr.trans onePointEuclideanThreeHomeoSphere)

/-- Extending the identity homeomorphism of `ℝ³` yields the identity homeomorphism of `S³`. -/
@[simp]
theorem extendHomeomorphToSphere_refl :
    extendHomeomorphToSphere (Homeomorph.refl (EuclideanSpace ℝ (Fin 3))) =
      Homeomorph.refl _ := by
  refine Homeomorph.ext fun x ↦ ?_
  dsimp [extendHomeomorphToSphere, Homeomorph.onePointCongr]
  simp

/-- Extending the inverse homeomorphism yields the inverse extended homeomorphism on `S³`. -/
@[simp]
theorem extendHomeomorphToSphere_symm
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    (extendHomeomorphToSphere h).symm = extendHomeomorphToSphere h.symm := by
  exact Homeomorph.ext fun x ↦ rfl

/-- Extension of self-homeomorphisms of `ℝ³` to `S³` respects `Homeomorph.trans`. -/
theorem extendHomeomorphToSphere_trans
    (h₁ h₂ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    extendHomeomorphToSphere (h₁.trans h₂) =
      (extendHomeomorphToSphere h₁).trans (extendHomeomorphToSphere h₂) := by
  refine Homeomorph.ext fun x ↦ ?_
  dsimp [extendHomeomorphToSphere, Homeomorph.onePointCongr]
  simp only [Homeomorph.symm_apply_apply]
  cases onePointEuclideanThreeHomeoSphere.symm x <;> rfl

/-- Every extended homeomorphism `extendHomeomorphToSphere h` fixes `stereographicNorthPole`. -/
@[simp]
theorem extendHomeomorphToSphere_northPole
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    extendHomeomorphToSphere h
        ⟨stereographicNorthPole, mem_sphere_zero_iff_norm.mpr norm_stereographicNorthPole⟩ =
      ⟨stereographicNorthPole, mem_sphere_zero_iff_norm.mpr norm_stereographicNorthPole⟩ := by
  rw [← onePointEuclideanThreeHomeoSphere_infty]
  change onePointEuclideanThreeHomeoSphere
      (h.onePointCongr (onePointEuclideanThreeHomeoSphere.symm
        (onePointEuclideanThreeHomeoSphere OnePoint.infty))) =
    onePointEuclideanThreeHomeoSphere OnePoint.infty
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- On the image of `stereographicInvThree`, `extendHomeomorphToSphere h` acts as `h`. -/
@[simp]
theorem extendHomeomorphToSphere_stereographicInvThree
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    extendHomeomorphToSphere h (stereographicInvThree p) = stereographicInvThree (h p) := by
  simp [extendHomeomorphToSphere, stereographicInvThree]

/-- Under `stereographicInvThree`, the circle of radius `2` in the `xy`-plane maps onto the image
of `TauCeti.unknot`. -/
theorem image_stereographicInvThree_circle_radius_two :
    stereographicInvThree ''
        {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = 4 ∧ p 2 = 0} =
      Set.range (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hnorm_sq : ∀ p : EuclideanSpace ℝ (Fin 3),
      p 0 ^ 2 + p 1 ^ 2 = 4 → p 2 = 0 → ‖euclideanThreeEquivOrth p‖ ^ 2 = 4 := by
    intro p hsq hp2
    rw [euclideanThreeEquivOrth.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simpa [Real.norm_eq_abs, sq_abs, hp2] using hsq
  ext y
  constructor
  · rintro ⟨p, ⟨hsq, hp2⟩, rfl⟩
    have hunit : (p 0 / 2 : ℝ) ^ 2 + (p 1 / 2 : ℝ) ^ 2 = 1 := by linarith
    let z : Circle := Circle.homeomorphSphere.symm
      ⟨(p 0 / 2 : ℝ) + (p 1 / 2 : ℝ) * Complex.I, by
        rw [mem_sphere_zero_iff_norm, Complex.norm_add_mul_I, hunit, Real.sqrt_one]⟩
    refine ⟨z, Subtype.ext ?_⟩
    rw [coe_unknot_apply, stereographicInvThree_eq_stereoInvFun, stereoInvFun_apply,
      hnorm_sq p hsq hp2]
    ext i; fin_cases i <;> simp [z, hp2] <;> ring
  · rintro ⟨z, rfl⟩
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 * (z : ℂ).re, 2 * (z : ℂ).im, 0]
    have hsq : p 0 ^ 2 + p 1 ^ 2 = 4 := by
      have hreim := Circle.re_sq_add_im_sq z
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hp2 : p 2 = 0 := rfl
    refine ⟨p, ⟨hsq, hp2⟩, Subtype.ext ?_⟩
    rw [coe_unknot_apply, stereographicInvThree_eq_stereoInvFun, stereoInvFun_apply,
      hnorm_sq p hsq hp2]
    ext i; fin_cases i <;> simp [p] <;> ring

end StereographicThree

end PaperLib.KnotTheory.FloerHomology
