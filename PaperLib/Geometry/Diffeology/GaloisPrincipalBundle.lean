module

public import PaperLib.AlgebraicTopology.UniversalCover.GaloisCover
public import PaperLib.Geometry.Diffeology.PrincipalBundle
public import TauCeti.Geometry.Diffeology.Manifold

import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Classification.RecoveredSubgroup

/-!
# Galois Covers as Diffeological Principal Bundles

This module bridges regular connected covering spaces (`AlgebraicTopology.GaloisCover`) and
diffeological principal bundles (`Diffeology.PrincipalBundle`), proved solely under standard Lean
axioms:

1. **Continuous-plot diffeologies (`Diffeology.ContinuousPlots`)**: diffeological spaces whose
   Cartesian plots are continuous with respect to an ambient topology, including manifold-compatible
   diffeologies (`TauCeti.manifoldDiffeology`) and discrete diffeologies (`⊥`). Every open set in
   such a space is `D`-open, and any group with the discrete diffeology `⊥` is a diffeological
   group.
2. **Covering diffeology (`AlgebraicTopology.GaloisCover.coveringDiffeology`)**: for a Galois cover
   `C : AlgebraicTopology.GaloisCover L` over a continuous-plot base `L`, the diffeology on
   `C.Carrier` whose plots are continuous maps lifting plots of `L` along `C.projCarrier`.
3. **Principal bundle structure and Galois extensions**: equipping `C.galoisGroup` with the discrete
   diffeology `⊥` and right action `MulOpposite.op φ • e = φ⁻¹ • e` turns `C.projCarrier` into a
   diffeological principal `C.galoisGroup`-bundle `C.toPrincipalBundle`, together with the extension
   predicate `Diffeology.PrincipalBundle.IsGaloisExtension`.
4. **Concrete witnesses over `ℝ` and `Circle`**: positive and negative witnesses contrasting the
   trivial Galois cover of `ℝ` and the universal Galois cover of `Circle`.
-/

public section

noncomputable section

open Function Set TauCeti.Diffeology
open scoped ContDiff Topology Manifold

namespace Diffeology

/-! ### 1. Continuous-plot diffeologies and discrete diffeological groups -/

/-- Typeclass asserting that every Cartesian plot `EuclideanSpace ℝ (Fin n) → X` of a diffeological
space `X` is continuous with respect to an ambient topology on `X`. -/
class ContinuousPlots (X : Type*) [TopologicalSpace X] [DiffeologicalSpace X] : Prop where
  /-- Every plot `EuclideanSpace ℝ (Fin n) → X` is continuous. -/
  continuous_of_isPlot : ∀ {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → X}, IsPlot p → Continuous p

/-- Characterization of `ContinuousPlots X`. -/
theorem continuousPlots_iff (X : Type*) [TopologicalSpace X] [DiffeologicalSpace X] :
    ContinuousPlots X ↔ ∀ {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → X}, IsPlot p → Continuous p :=
  ⟨fun h ↦ h.continuous_of_isPlot, fun h ↦ ⟨h⟩⟩

/-- Any manifold-compatible diffeology (including `TauCeti.manifoldDiffeology`) has continuous
plots. -/
instance instContinuousPlotsOfIsContMDiffCompatible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [DiffeologicalSpace M] [TauCeti.IsContMDiffCompatible E M] :
    ContinuousPlots M where
  continuous_of_isPlot hp := (TauCeti.IsContMDiffCompatible.isPlot_iff.mp hp).continuous

/-- Every discrete diffeological space has continuous plots with respect to any topology. -/
instance instContinuousPlotsOfIsDiscreteDiffeology
    {X : Type*} [TopologicalSpace X] [DiffeologicalSpace X] [IsDiscreteDiffeology X] :
    ContinuousPlots X where
  continuous_of_isPlot {n p} hp := by
    have hconst : p = fun _ ↦ p 0 := funext fun z ↦ IsDiscreteDiffeology.isPlot_iff.mp hp z 0
    rw [hconst]
    exact continuous_const

/-- The bottom (discrete) diffeology `⊥` on any topological space has continuous plots. -/
instance instContinuousPlotsBot (X : Type*) [TopologicalSpace X] :
    @ContinuousPlots X _ ⊥ :=
  @instContinuousPlotsOfIsDiscreteDiffeology X _ ⊥ (@IsDiscreteDiffeology.mk X ⊥ rfl)

/-- In a continuous-plot diffeological space, every topologically open set is `D`-open. -/
theorem IsOpen.isOpen_dTopology {X : Type*} [TopologicalSpace X] [DiffeologicalSpace X]
    [ContinuousPlots X] {U : Set X} (hU : IsOpen U) : IsOpen[dTopology] U :=
  (@isOpen_iff_preimages_plots X _).mpr fun _ _ hp ↦
    (ContinuousPlots.continuous_of_isPlot hp).isOpen_preimage U hU

/-- Every group equipped with the discrete diffeology `⊥` is a diffeological group. -/
instance instIsDiffeologicalGroupBot (G : Type*) [Group G] :
    @IsDiffeologicalGroup G ⊥ _ := by
  let _ : DiffeologicalSpace G := ⊥
  refine
    { dSmooth_mul := fun n p hp ↦ ?_
      dSmooth_inv := dSmooth_bot _ }
  have h1 := isPlot_bot_iff.mp (isPlot_prod_iff.mp hp).1
  have h2 := isPlot_bot_iff.mp (isPlot_prod_iff.mp hp).2
  refine isPlot_bot_iff.mpr fun z w ↦ ?_
  change (p z).1 * (p z).2 = (p w).1 * (p w).2
  rw [show (p z).1 = (p w).1 from h1 z w, show (p z).2 = (p w).2 from h2 z w]

end Diffeology

namespace AlgebraicTopology

namespace GaloisCover

open Diffeology

/-! ### 2. Covering diffeology on the carrier of a Galois cover -/

section CoveringDiffeology

variable {L : Type*} [TopologicalSpace L] [DiffeologicalSpace L] [ContinuousPlots L]

omit [ContinuousPlots L] in
private lemma coveringDiffeology_locality (C : GaloisCover L) {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → C.Carrier}
    (hp : ∀ x : EuclideanSpace ℝ (Fin n), ∃ u : Set (EuclideanSpace ℝ (Fin n)), IsOpen u ∧ x ∈ u ∧
      ∀ {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)},
        (∀ y, g y ∈ u) → ContDiff ℝ ∞ g →
        Continuous (p ∘ g) ∧ IsPlot (C.projCarrier ∘ (p ∘ g))) :
    Continuous p ∧ IsPlot (C.projCarrier ∘ p) := by
  refine ⟨continuous_iff_continuousAt.mpr fun x ↦ ?_, DiffeologicalSpace.locality fun x ↦ ?_⟩
  · obtain ⟨u, hu, hxu, h⟩ := hp x
    obtain ⟨ε, hε, hbu⟩ := Metric.isOpen_iff.mp hu x hxu
    let φ := OpenPartialHomeomorph.univBall x ε
    have htarget : φ.target = Metric.ball x ε := OpenPartialHomeomorph.univBall_target x hε
    have hφu : ∀ y, φ y ∈ u := fun y ↦
      hbu (htarget ▸ φ.map_source (by simp [φ, OpenPartialHomeomorph.univBall_source]))
    have hcont : Continuous (p ∘ φ) := (h hφu OpenPartialHomeomorph.contDiff_univBall).1
    have hcontAt : ContinuousAt ((p ∘ φ) ∘ φ.symm) x :=
      hcont.continuousAt.comp (φ.continuousAt_symm (htarget ▸ Metric.mem_ball_self hε))
    refine hcontAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with y hy
    exact (congrArg p (φ.right_inv (htarget ▸ hy))).symm
  · obtain ⟨u, hu, hxu, h⟩ := hp x
    exact ⟨u, hu, hxu, fun hg hf ↦ (h hg hf).2⟩

/-- The **covering diffeology** on the carrier of a Galois cover `C : GaloisCover L`: plots
`EuclideanSpace ℝ (Fin n) → C.Carrier` are continuous maps whose composition with `C.projCarrier`
is a plot of `L`. -/
@[instance_reducible]
def coveringDiffeology (C : GaloisCover L) : DiffeologicalSpace C.Carrier where
  plots n := {p : EuclideanSpace ℝ (Fin n) → C.Carrier | Continuous p ∧ IsPlot (C.projCarrier ∘ p)}
  constant_plots {n} _ := ⟨continuous_const, isPlot_const⟩
  plot_reparam hp hf := ⟨hp.1.comp hf.continuous, DiffeologicalSpace.plot_reparam hp.2 hf⟩
  locality hp := coveringDiffeology_locality C hp

omit [ContinuousPlots L] in
/-- A Cartesian map into `C.Carrier` is a plot for `C.coveringDiffeology` if and only if it is
continuous and its projection along `C.projCarrier` is a plot of `L`. -/
@[simp]
theorem isPlot_coveringDiffeology_iff (C : GaloisCover L) {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → C.Carrier} :
    @IsPlot _ C.coveringDiffeology n p ↔ Continuous p ∧ IsPlot (C.projCarrier ∘ p) :=
  Iff.rfl

/-- Canonical diffeological space instance on `C.Carrier` given by `C.coveringDiffeology`. -/
instance instDiffeologicalSpaceCarrier (C : GaloisCover L) : DiffeologicalSpace C.Carrier :=
  C.coveringDiffeology

omit [ContinuousPlots L] in
/-- The covering projection `C.projCarrier : C.Carrier → L` is diffeologically smooth. -/
@[fun_prop]
theorem dSmooth_projCarrier (C : GaloisCover L) : DSmooth C.projCarrier :=
  fun _ _ hp ↦ (C.isPlot_coveringDiffeology_iff.mp hp).2

end CoveringDiffeology

/-! ### 3. Galois covers as diffeological principal bundles -/

section PrincipalBundleStructure

variable {X : Type*} [TopologicalSpace X]

/-- Right action of `C.galoisGroupᵐᵒᵖ` on `C.Carrier` given by `op φ • e = φ⁻¹ • e`. -/
instance instMulActionOppositeCarrier (C : GaloisCover X) :
    MulAction C.galoisGroupᵐᵒᵖ C.Carrier where
  smul φ e := φ.unop⁻¹ • e
  one_smul e := by
    change (1 : C.galoisGroup)⁻¹ • e = e
    simp
  mul_smul φ ψ e := by
    rcases φ with ⟨φ⟩
    rcases ψ with ⟨ψ⟩
    change (ψ * φ)⁻¹ • e = φ⁻¹ • (ψ⁻¹ • e)
    rw [mul_inv_rev, mul_smul]

/-- Evaluation formula for the right `C.galoisGroup`-action on `C.Carrier`. -/
@[simp]
theorem op_smul_carrier (C : GaloisCover X) (φ : C.galoisGroup) (e : C.Carrier) :
    MulOpposite.op φ • e = φ⁻¹ • e :=
  rfl

/-- Scoped discrete diffeology `⊥` on `C.galoisGroup`. -/
scoped instance instDiffeologicalSpaceGaloisGroup (C : GaloisCover X) :
    DiffeologicalSpace C.galoisGroup :=
  ⊥

end PrincipalBundleStructure

section ToPrincipalBundle

variable {L : Type*} [TopologicalSpace L] [DiffeologicalSpace L] [ContinuousPlots L]

private def trivializationInv (C : GaloisCover L) {U : Set L} {b₀ : L}
    (H : (C.projCarrier ⁻¹' U) ≃ₜ U × (C.projCarrier ⁻¹' {b₀}))
    (hH : ∀ x, (H x).1.1 = C.projCarrier x.1) (e₀ : C.projCarrier ⁻¹' {b₀})
    (y : U × C.galoisGroup) : C.projCarrier ⁻¹' U :=
  ⟨MulOpposite.op y.2 • (H.symm (y.1, e₀)).1, by
    change (C.projCarrier ∘ y.2⁻¹.1) (H.symm (y.1, e₀)).1 ∈ U
    rw [deck.comp_eq, ← hH (H.symm (y.1, e₀)), H.apply_symm_apply]
    exact y.1.2⟩

private def trivializationGroupCoord (C : GaloisCover L) {U : Set L} {b₀ : L}
    (H : (C.projCarrier ⁻¹' U) ≃ₜ U × (C.projCarrier ⁻¹' {b₀}))
    (hH : ∀ x, (H x).1.1 = C.projCarrier x.1) (e₀ : C.projCarrier ⁻¹' {b₀})
    (x : C.projCarrier ⁻¹' U) : C.galoisGroup :=
  let u : U := ⟨C.projCarrier x.1, x.2⟩
  let su : C.projCarrier ⁻¹' {u.1} :=
    ⟨(H.symm (u, e₀)).1, by
      change C.projCarrier (H.symm (u, e₀)).1 = u.1
      rw [← hH (H.symm (u, e₀)), H.apply_symm_apply]⟩
  ((C.isGaloisCover_projCarrier.deckEquivFiber su).symm ⟨x.1, rfl⟩)⁻¹

omit [DiffeologicalSpace L] [ContinuousPlots L] in
private lemma trivializationInv_groupCoord (C : GaloisCover L) {U : Set L} {b₀ : L}
    (H : (C.projCarrier ⁻¹' U) ≃ₜ U × (C.projCarrier ⁻¹' {b₀}))
    (hH : ∀ x, (H x).1.1 = C.projCarrier x.1) (e₀ : C.projCarrier ⁻¹' {b₀})
    (x : C.projCarrier ⁻¹' U) :
    trivializationInv C H hH e₀ (⟨C.projCarrier x.1, x.2⟩,
      trivializationGroupCoord C H hH e₀ x) = x := by
  apply Subtype.ext
  let u : U := ⟨C.projCarrier x.1, x.2⟩
  let su : C.projCarrier ⁻¹' {u.1} :=
    ⟨(H.symm (u, e₀)).1, by
      change C.projCarrier (H.symm (u, e₀)).1 = u.1
      rw [← hH (H.symm (u, e₀)), H.apply_symm_apply]⟩
  have happly :=
    (C.isGaloisCover_projCarrier.deckEquivFiber su).apply_symm_apply ⟨x.1, rfl⟩
  rw [IsGaloisCover.deckEquivFiber_apply] at happly
  have hval := congrArg Subtype.val happly
  change ((C.isGaloisCover_projCarrier.deckEquivFiber su).symm ⟨x.1, rfl⟩).1
    (H.symm (u, e₀)).1 = x.1 at hval
  change ((C.isGaloisCover_projCarrier.deckEquivFiber su).symm ⟨x.1, rfl⟩)⁻¹⁻¹.1
    (H.symm (u, e₀)).1 = x.1
  rwa [inv_inv]

omit [DiffeologicalSpace L] [ContinuousPlots L] in
private lemma trivializationGroupCoord_inv (C : GaloisCover L) {U : Set L} {b₀ : L}
    (H : (C.projCarrier ⁻¹' U) ≃ₜ U × (C.projCarrier ⁻¹' {b₀}))
    (hH : ∀ x, (H x).1.1 = C.projCarrier x.1) (e₀ : C.projCarrier ⁻¹' {b₀})
    (y : U × C.galoisGroup) :
    trivializationGroupCoord C H hH e₀ (trivializationInv C H hH e₀ y) = y.2 := by
  let z := trivializationInv C H hH e₀ y
  have huz : (⟨C.projCarrier z.1, z.2⟩ : U) = y.1 := by
    apply Subtype.ext
    change (C.projCarrier ∘ y.2⁻¹.1) (H.symm (y.1, e₀)).1 = y.1.1
    rw [deck.comp_eq, ← hH (H.symm (y.1, e₀)), H.apply_symm_apply]
  have h1 := congrArg Subtype.val (trivializationInv_groupCoord C H hH e₀ z)
  dsimp only [trivializationInv] at h1
  rw [huz] at h1
  let su : C.projCarrier ⁻¹' {y.1.1} :=
    ⟨(H.symm (y.1, e₀)).1, by
      change C.projCarrier (H.symm (y.1, e₀)).1 = y.1.1
      rw [← hH (H.symm (y.1, e₀)), H.apply_symm_apply]⟩
  have hfib : (C.isGaloisCover_projCarrier.deckEquivFiber su)
      (trivializationGroupCoord C H hH e₀ z)⁻¹ =
      (C.isGaloisCover_projCarrier.deckEquivFiber su) y.2⁻¹ := by
    rw [IsGaloisCover.deckEquivFiber_apply, IsGaloisCover.deckEquivFiber_apply]
    exact Subtype.ext h1
  have heq : (trivializationGroupCoord C H hH e₀ z)⁻¹ = y.2⁻¹ :=
    (C.isGaloisCover_projCarrier.deckEquivFiber su).injective hfib
  exact inv_injective heq

omit [DiffeologicalSpace L] [ContinuousPlots L] in
private lemma continuous_trivializationGroupCoord (C : GaloisCover L) {U : Set L} {b₀ : L}
    (H : (C.projCarrier ⁻¹' U) ≃ₜ U × (C.projCarrier ⁻¹' {b₀}))
    (hH : ∀ x, (H x).1.1 = C.projCarrier x.1) (e₀ : C.projCarrier ⁻¹' {b₀}) :
    @Continuous (C.projCarrier ⁻¹' U) C.galoisGroup _ ⊥
      (trivializationGroupCoord C H hH e₀) := by
  let _ : TopologicalSpace C.galoisGroup := ⊥
  rw [continuous_iff_continuousAt]
  intro x₀
  let g₀ := trivializationGroupCoord C H hH e₀ x₀
  let σ : C.projCarrier ⁻¹' U → C.projCarrier ⁻¹' U :=
    fun x ↦ trivializationInv C H hH e₀ (⟨C.projCarrier x.1, x.2⟩, g₀)
  have hσ_cont : Continuous σ := by
    refine Continuous.subtype_mk ?_ _
    have hs : Continuous
        (fun x : C.projCarrier ⁻¹' U ↦ (H.symm (⟨C.projCarrier x.1, x.2⟩, e₀)).1) :=
      continuous_subtype_val.comp (H.symm.continuous.comp
        ((C.isCoveringMap_projCarrier.continuous.comp continuous_subtype_val).subtype_mk _
          |>.prodMk continuous_const))
    exact g₀⁻¹.1.continuous.comp hs
  have hσ_x₀ : σ x₀ = x₀ := trivializationInv_groupCoord C H hH e₀ x₀
  have hproj_σ : ∀ x, C.projCarrier (σ x).1 = C.projCarrier x.1 := fun x ↦ by
    change (C.projCarrier ∘ g₀⁻¹.1) (H.symm (⟨C.projCarrier x.1, x.2⟩, e₀)).1 = _
    rw [deck.comp_eq, ← hH (H.symm _), H.apply_symm_apply]
  obtain ⟨e, hx₀e, he⟩ := C.isCoveringMap_projCarrier.isLocalHomeomorph x₀.1
  have hopen : IsOpen {x : C.projCarrier ⁻¹' U | x.1 ∈ e.source ∧ (σ x).1 ∈ e.source} :=
    (e.open_source.preimage continuous_subtype_val).inter
      (e.open_source.preimage (continuous_subtype_val.comp hσ_cont))
  have hx₀_mem : x₀ ∈ {x : C.projCarrier ⁻¹' U | x.1 ∈ e.source ∧ (σ x).1 ∈ e.source} :=
    ⟨hx₀e, by rw [hσ_x₀]; exact hx₀e⟩
  refine (continuousAt_const (y := g₀)).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hx₀_mem] with x hx
  have heq_e : e (σ x).1 = e x.1 := by
    rw [← he]
    exact hproj_σ x
  have hσ_eq : σ x = x := Subtype.ext (e.injOn hx.2 hx.1 heq_e)
  calc
    trivializationGroupCoord C H hH e₀ x =
        trivializationGroupCoord C H hH e₀ (σ x) := congrArg _ hσ_eq.symm
    _ = g₀ := trivializationGroupCoord_inv C H hH e₀ (⟨C.projCarrier x.1, x.2⟩, g₀)

/-- Every Galois cover `C : GaloisCover L` over a continuous-plot diffeological space `L` is
canonically a diffeological principal `C.galoisGroup`-bundle over `L`. -/
@[expose]
def toPrincipalBundle (C : GaloisCover L) :
    PrincipalBundle C.galoisGroup L C.Carrier where
  proj := C.projCarrier
  dSmooth_proj := C.dSmooth_projCarrier
  dSmooth_smul := fun n p hp ↦ by
    have h1 := C.isPlot_coveringDiffeology_iff.mp (isPlot_prod_iff.mp hp).1
    have h2 := isPlot_bot_iff.mp (isPlot_prod_iff.mp hp).2
    refine C.isPlot_coveringDiffeology_iff.mpr ⟨?_, ?_⟩
    · have hconst : ((fun q : C.Carrier × C.galoisGroup ↦ MulOpposite.op q.2 • q.1) ∘ p) =
          fun z ↦ (p 0).2⁻¹.1 (p z).1 :=
        funext fun z ↦ by
          change (p z).2⁻¹.1 (p z).1 = (p 0).2⁻¹.1 (p z).1
          rw [show (p z).2 = (p 0).2 from h2 z 0]
      rw [hconst]
      exact (p 0).2⁻¹.1.continuous.comp h1.1
    · have hproj : C.projCarrier ∘
          ((fun q : C.Carrier × C.galoisGroup ↦ MulOpposite.op q.2 • q.1) ∘ p) =
          C.projCarrier ∘ (Prod.fst ∘ p) :=
        funext fun z ↦ congrFun (deck.comp_eq (p z).2⁻¹) (p z).1
      rw [hproj]
      exact h1.2
  proj_smul e φ := congrFun (deck.comp_eq φ⁻¹) e
  localTriv b := by
    obtain ⟨_, U, hbU, hU, _, H, hH⟩ := C.isCoveringMap_projCarrier b
    obtain ⟨e₀⟩ := C.isGaloisCover_projCarrier.nonempty_fiber b
    let toFun : (C.projCarrier ⁻¹' U) → U × C.galoisGroup :=
      fun x ↦ (⟨C.projCarrier x.1, x.2⟩, trivializationGroupCoord C H hH e₀ x)
    let invFun : U × C.galoisGroup → (C.projCarrier ⁻¹' U) :=
      trivializationInv C H hH e₀
    refine ⟨{
      baseSet := U
      isOpen_baseSet := hU.isOpen_dTopology
      equiv := {
        toFun := toFun
        invFun := invFun
        left_inv := fun x ↦ trivializationInv_groupCoord C H hH e₀ x
        right_inv := fun y ↦ Prod.ext (Subtype.ext (by
          change (C.projCarrier ∘ y.2⁻¹.1) (H.symm (y.1, e₀)).1 = y.1.1
          rw [deck.comp_eq, ← hH (H.symm (y.1, e₀)), H.apply_symm_apply]))
          (trivializationGroupCoord_inv C H hH e₀ y)
        dSmooth_toFun := by
          refine ((C.dSmooth_projCarrier.comp dSmooth_subtype_val).subtype_mk _).prodMk ?_
          intro n p hp
          have hp_cont : Continuous p :=
            Topology.IsInducing.subtypeVal.continuous_iff.mpr
              (C.isPlot_coveringDiffeology_iff.mp (isPlot_subtype_iff.mp hp)).1
          let _ : TopologicalSpace C.galoisGroup := ⊥
          have _ : DiscreteTopology C.galoisGroup := ⟨rfl⟩
          have hcomp_cont : Continuous ((Prod.snd ∘ toFun) ∘ p) :=
            (continuous_trivializationGroupCoord C H hH e₀).comp hp_cont
          exact isPlot_bot_iff.mpr fun z w ↦
            IsPreconnected.constant isConnected_univ.isPreconnected
              hcomp_cont.continuousOn (Set.mem_univ z) (Set.mem_univ w)
        dSmooth_invFun := by
          intro n p hp
          refine isPlot_subtype_iff.mpr (C.isPlot_coveringDiffeology_iff.mpr ⟨?_, ?_⟩)
          · have hp1 : Continuous (Prod.fst ∘ p) :=
              Topology.IsInducing.subtypeVal.continuous_iff.mpr
                (ContinuousPlots.continuous_of_isPlot
                  (isPlot_subtype_iff.mp (isPlot_prod_iff.mp hp).1))
            have hp2 := isPlot_bot_iff.mp (isPlot_prod_iff.mp hp).2
            have hconst : (Subtype.val ∘ (invFun ∘ p)) =
                fun z ↦ (p 0).2⁻¹.1 (H.symm ((p z).1, e₀)).1 :=
              funext fun z ↦ by
                change (p z).2⁻¹.1 (H.symm ((p z).1, e₀)).1 = _
                rw [show (p z).2 = (p 0).2 from hp2 z 0]
            rw [hconst]
            exact (p 0).2⁻¹.1.continuous.comp
              (continuous_subtype_val.comp (H.symm.continuous.comp (hp1.prodMk continuous_const)))
          · have hproj : C.projCarrier ∘ (Subtype.val ∘ (invFun ∘ p)) =
                Subtype.val ∘ (Prod.fst ∘ p) :=
              funext fun z ↦ by
                change (C.projCarrier ∘ (p z).2⁻¹.1) (H.symm ((p z).1, e₀)).1 = (p z).1.1
                rw [deck.comp_eq, ← hH (H.symm ((p z).1, e₀)), H.apply_symm_apply]
            rw [hproj]
            exact isPlot_subtype_iff.mp (isPlot_prod_iff.mp hp).1 }
      proj_equiv := fun _ ↦ rfl
      equiv_smul := fun x g hx ↦ by
        refine Prod.ext (Subtype.ext ?_) ?_
        · exact congrFun (deck.comp_eq g⁻¹) x.1
        · let u : U := ⟨C.projCarrier x.1, x.2⟩
          let su : C.projCarrier ⁻¹' {u.1} :=
            ⟨(H.symm (u, e₀)).1, by
              change C.projCarrier (H.symm (u, e₀)).1 = u.1
              rw [← hH (H.symm (u, e₀)), H.apply_symm_apply]⟩
          have h1 := congrArg Subtype.val
            (trivializationInv_groupCoord C H hH e₀ ⟨MulOpposite.op g • x.1, hx⟩)
          have h2 := congrArg Subtype.val (trivializationInv_groupCoord C H hH e₀ x)
          dsimp only [trivializationInv] at h1 h2
          have hu_eq : (⟨C.projCarrier (MulOpposite.op g • x.1), hx⟩ : U) = u :=
            Subtype.ext (congrFun (deck.comp_eq g⁻¹) x.1)
          rw [hu_eq] at h1
          have hact : (trivializationGroupCoord C H hH e₀ ⟨MulOpposite.op g • x.1, hx⟩)⁻¹ •
              (H.symm (u, e₀)).1 =
              (trivializationGroupCoord C H hH e₀ x * g)⁻¹ • (H.symm (u, e₀)).1 := by
            rw [show MulOpposite.op (trivializationGroupCoord C H hH e₀ ⟨MulOpposite.op g • x.1,
              hx⟩) •
                (H.symm (u, e₀)).1 =
                (trivializationGroupCoord C H hH e₀ ⟨MulOpposite.op g • x.1, hx⟩)⁻¹ •
                  (H.symm (u, e₀)).1 from rfl] at h1
            rw [show MulOpposite.op (trivializationGroupCoord C H hH e₀ x) •
                (H.symm (u, e₀)).1 =
                (trivializationGroupCoord C H hH e₀ x)⁻¹ • (H.symm (u, e₀)).1 from rfl] at h2
            rw [h1, mul_inv_rev, mul_smul, h2]
            rfl
          have hfib : (C.isGaloisCover_projCarrier.deckEquivFiber su)
              (trivializationGroupCoord C H hH e₀ ⟨MulOpposite.op g • x.1, hx⟩)⁻¹ =
              (C.isGaloisCover_projCarrier.deckEquivFiber su)
                (trivializationGroupCoord C H hH e₀ x * g)⁻¹ := by
            rw [IsGaloisCover.deckEquivFiber_apply, IsGaloisCover.deckEquivFiber_apply]
            exact Subtype.ext hact
          have hinv_eq := (C.isGaloisCover_projCarrier.deckEquivFiber su).injective hfib
          exact inv_injective hinv_eq }, hbU⟩

/-- The projection of `C.toPrincipalBundle` is `C.projCarrier`. -/
@[simp]
theorem toPrincipalBundle_proj (C : GaloisCover L) :
    C.toPrincipalBundle.proj = C.projCarrier :=
  rfl

/-- Evaluation of `C.toPrincipalBundle.proj` on a point of `C.Carrier`. -/
@[simp]
theorem toPrincipalBundle_proj_apply (C : GaloisCover L) (e : C.Carrier) :
    C.toPrincipalBundle.proj e = C.projCarrier e :=
  rfl

end ToPrincipalBundle

end GaloisCover

end AlgebraicTopology

/-! ### 4. Galois extension predicate for diffeological principal bundles -/

namespace Diffeology

namespace PrincipalBundle

open AlgebraicTopology

/-- A diffeological principal `H`-bundle `P` over `L` is a **Galois extension** of a Galois cover
`C : GaloisCover L` along a normal subgroup `N ◁ H` and a group isomorphism
`e : (H ⧸ N) ≃* C.galoisGroup` if there exists an `e`-equivariant diffeomorphism
`QuotientTotal P N ≃ᵈ C.Carrier` commuting with the projections to `L`. -/
@[expose]
def IsGaloisExtension {H L T : Type*} [Group H] [DiffeologicalSpace H]
    [IsDiffeologicalGroup H] [TopologicalSpace L] [DiffeologicalSpace L]
    [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : PrincipalBundle H L T) (N : Subgroup H) [N.Normal]
    (C : GaloisCover L) (e : (H ⧸ N) ≃* C.galoisGroup) : Prop :=
  ∃ φ : QuotientTotal P N ≃ᵈ C.Carrier,
    (∀ q : QuotientTotal P N, C.projCarrier (φ q) = (P.quotient N).proj q) ∧
    (∀ (q : QuotientTotal P N) (g : H ⧸ N),
      φ (MulOpposite.op g • q) = MulOpposite.op (e g) • φ q)

/-- Definitional formula for `PrincipalBundle.IsGaloisExtension`. -/
theorem isGaloisExtension_def {H L T : Type*} [Group H] [DiffeologicalSpace H]
    [IsDiffeologicalGroup H] [TopologicalSpace L] [DiffeologicalSpace L]
    [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : PrincipalBundle H L T) (N : Subgroup H) [N.Normal]
    (C : GaloisCover L) (e : (H ⧸ N) ≃* C.galoisGroup) :
    P.IsGaloisExtension N C e =
      ∃ φ : QuotientTotal P N ≃ᵈ C.Carrier,
        (∀ q : QuotientTotal P N, C.projCarrier (φ q) = (P.quotient N).proj q) ∧
        (∀ (q : QuotientTotal P N) (g : H ⧸ N),
          φ (MulOpposite.op g • q) = MulOpposite.op (e g) • φ q) :=
  rfl

/-- Characterization of `PrincipalBundle.IsGaloisExtension`. -/
@[simp]
theorem isGaloisExtension_iff {H L T : Type*} [Group H] [DiffeologicalSpace H]
    [IsDiffeologicalGroup H] [TopologicalSpace L] [DiffeologicalSpace L]
    [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]
    (P : PrincipalBundle H L T) (N : Subgroup H) [N.Normal]
    (C : GaloisCover L) (e : (H ⧸ N) ≃* C.galoisGroup) :
    P.IsGaloisExtension N C e ↔
      ∃ φ : QuotientTotal P N ≃ᵈ C.Carrier,
        (∀ q : QuotientTotal P N, C.projCarrier (φ q) = (P.quotient N).proj q) ∧
        (∀ (q : QuotientTotal P N) (g : H ⧸ N),
          φ (MulOpposite.op g • q) = MulOpposite.op (e g) • φ q) :=
  Iff.rfl

end PrincipalBundle

end Diffeology

namespace AlgebraicTopology

namespace GaloisCover

open Diffeology

section ExtensionAndWitnesses

/-- Every Galois cover `C` is a Galois extension of itself along the trivial normal subgroup `⊥`. -/
theorem toPrincipalBundle_isGaloisExtension {L : Type*} [TopologicalSpace L]
    [DiffeologicalSpace L] [ContinuousPlots L] (C : GaloisCover L) :
    C.toPrincipalBundle.IsGaloisExtension ⊥ C QuotientGroup.quotientBot := by
  let P := C.toPrincipalBundle
  let toFun : PrincipalBundle.QuotientTotal P ⊥ → C.Carrier :=
    Quotient.lift id fun p q h ↦ by
      obtain ⟨⟨k, hk⟩, hkp⟩ := PrincipalBundle.QuotientTotal.mk_eq_mk_iff.mp (Quotient.sound h)
      rw [Subgroup.mem_bot] at hk
      subst hk
      simpa using hkp
  let invFun : C.Carrier → PrincipalBundle.QuotientTotal P ⊥ :=
    PrincipalBundle.QuotientTotal.mk
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    dSmooth_toFun := dSmooth_id.quotient_lift _
    dSmooth_invFun := PrincipalBundle.QuotientTotal.dSmooth_mk },
    fun q ↦ Quotient.inductionOn q fun x ↦ by
      rw [PrincipalBundle.quotient_proj_mk]
      rfl,
    fun q g ↦ Quotient.inductionOn₂ q g fun _ _ ↦ rfl⟩

/-! ### 5. Positive and negative 0-axiom witnesses over `ℝ` and `Circle` -/

/-- Positive witness over `ℝ`: the trivial Galois cover of `ℝ` yields a diffeological principal
bundle over `ℝ` with trivial (`Subsingleton`) structure group. -/
theorem realTrivialPrincipalBundle_witness :
    ∃ (G : Type) (_ : Group G) (_ : DiffeologicalSpace G) (_ : IsDiffeologicalGroup G)
      (T : Type) (_ : DiffeologicalSpace T) (_ : MulAction Gᵐᵒᵖ T)
      (_ : PrincipalBundle G ℝ T), Subsingleton G :=
  ⟨(trivial ℝ).galoisGroup, inferInstance, ⊥, instIsDiffeologicalGroupBot _,
    (trivial ℝ).Carrier, inferInstance, inferInstance,
    (trivial ℝ).toPrincipalBundle, subsingleton_galoisGroup_trivial ℝ⟩

/-- Positive witness over `Circle`: equipping `Circle` with
`TauCeti.manifoldDiffeology (EuclideanSpace ℝ (Fin 1)) Circle`, the universal Galois cover at
`1 : Circle` yields a diffeological principal bundle whose structure group is nontrivial,
infinite, and isomorphic to `Multiplicative ℤ`. -/
theorem circleUniversalPrincipalBundle_witness :
    let _ : DiffeologicalSpace Circle :=
      TauCeti.manifoldDiffeology (EuclideanSpace ℝ (Fin 1)) Circle
    ∃ (G : Type) (_ : Group G) (_ : DiffeologicalSpace G) (_ : IsDiffeologicalGroup G)
      (T : Type) (_ : DiffeologicalSpace T) (_ : MulAction Gᵐᵒᵖ T)
      (_ : PrincipalBundle G Circle T),
      Nontrivial G ∧ Infinite G ∧ Nonempty (G ≃* Multiplicative ℤ) := by
  let _ : DiffeologicalSpace Circle :=
    TauCeti.manifoldDiffeology (EuclideanSpace ℝ (Fin 1)) Circle
  let C := universal (1 : Circle)
  exact ⟨C.galoisGroup, inferInstance, ⊥, instIsDiffeologicalGroupBot _,
    C.Carrier, inferInstance, inferInstance, C.toPrincipalBundle,
    witness_circle_universal_nontrivial_infinite.1,
    witness_circle_universal_nontrivial_infinite.2,
    ⟨circleUniversalGaloisGroupMulEquiv⟩⟩

private lemma exists_homeomorph_subgroupQuotient_bot_circle :
    ∃ h₀ : (universal (1 : Circle)).Carrier ≃ₜ
        TauCeti.UniversalCover.SubgroupQuotient (1 : Circle) ⊥,
      ∀ y : (universal (1 : Circle)).Carrier,
        TauCeti.UniversalCover.subgroupQuotientProj (1 : Circle) ⊥ (h₀ y) =
          (universal (1 : Circle)).projCarrier y := by
  have huniv : universal (1 : Circle) =
      ofIsGaloisCover (isGaloisCover_universalCover_proj (1 : Circle)) :=
    universal_def (1 : Circle)
  generalize hG : universal (1 : Circle) = G at huniv
  subst huniv
  let h₁ := ofIsGaloisCoverCarrierHomeomorph (isGaloisCover_universalCover_proj (1 : Circle))
  let h₂ := TauCeti.UniversalCover.subgroupQuotientBotHomeomorph (1 : Circle)
  refine ⟨h₁.trans h₂, fun y ↦ ?_⟩
  rw [Homeomorph.trans_apply]
  have hcoe : h₂ (h₁ y) = TauCeti.UniversalCover.subgroupQuotientMap (1 : Circle) ⊥ (h₁ y) :=
    congrFun (TauCeti.UniversalCover.coe_subgroupQuotientBotHomeomorph (1 : Circle)) _
  rw [hcoe]
  exact (congrFun
    (TauCeti.UniversalCover.subgroupQuotientProj_comp_subgroupQuotientMap (1 : Circle) ⊥)
    (h₁ y)).trans (proj_ofIsGaloisCoverCarrierHomeomorph _ y)

/-- Negative witness over `Circle`: for any diffeological group `H` and group isomorphism
`e : (H ⧸ (⊥ : Subgroup H)) ≃* (universal (1 : Circle)).galoisGroup`, the trivial principal
`H`-bundle over `Circle` is not a Galois extension of `universal (1 : Circle)` along `⊥`
(since a diffeological isomorphism over `Circle` would yield a continuous global section of the
universal cover of `Circle`, forcing `π₁(Circle, 1)` to be trivial). -/
theorem not_isGaloisExtension_trivial_of_universal_circle.{u} :
    let _ : DiffeologicalSpace Circle :=
      TauCeti.manifoldDiffeology (EuclideanSpace ℝ (Fin 1)) Circle
    ∀ (H : Type u) [Group H] [DiffeologicalSpace H] [IsDiffeologicalGroup H]
      (e : (H ⧸ (⊥ : Subgroup H)) ≃* (universal (1 : Circle)).galoisGroup),
      ¬ (PrincipalBundle.trivial H Circle).IsGaloisExtension ⊥ (universal (1 : Circle)) e := by
  intro _ H _ _ _ e ⟨φ, hproj, _⟩
  let _ : DiffeologicalSpace Circle :=
    TauCeti.manifoldDiffeology (EuclideanSpace ℝ (Fin 1)) Circle
  let C := universal (1 : Circle)
  let s : Circle → PrincipalBundle.QuotientTotal (PrincipalBundle.trivial H Circle) ⊥ :=
    fun z ↦ PrincipalBundle.QuotientTotal.mk ⟨z, 1⟩
  have hs_smooth : DSmooth s :=
    PrincipalBundle.QuotientTotal.dSmooth_mk.comp
      (TrivialPrincipalTotal.dSmooth_mk.comp (dSmooth_id.prodMk dSmooth_const))
  let σ : Circle → C.Carrier := φ ∘ s
  have hσ_smooth : DSmooth σ := φ.dSmooth_toFun.comp hs_smooth
  have hσ_proj : ∀ z : Circle, C.projCarrier (σ z) = z := fun z ↦ by
    change C.projCarrier (φ (s z)) = z
    rw [hproj (s z)]
    simp [s]
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨c, _, hz₀, hc_smooth, hc_inv⟩ :=
      TauCeti.exists_contMDiff_parametrization (E := EuclideanSpace ℝ (Fin 1)) (n := ⊤) z₀
    have hplot : IsPlot (σ ∘ c) :=
      hσ_smooth _ c (TauCeti.IsContMDiffCompatible.isPlot_iff.mpr hc_smooth)
    have hcont1 : Continuous (σ ∘ c) := (isPlot_coveringDiffeology_iff C).mp hplot |>.1
    have hcontAt : ContinuousAt ((σ ∘ c) ∘ c.symm) z₀ :=
      hcont1.continuousAt.comp
        ((hc_inv.continuousOn z₀ hz₀).continuousAt (c.open_target.mem_nhds hz₀))
    refine hcontAt.congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.mem_nhds hz₀] with z hz
    exact (congrArg σ (c.right_inv hz)).symm
  obtain ⟨h₀, hcomp₀⟩ := exists_homeomorph_subgroupQuotient_bot_circle
  let b₂ := TauCeti.UniversalCover.SubgroupQuotient.basepoint (1 : Circle) ⊥
  have hb₂ : TauCeti.UniversalCover.subgroupQuotientProj (1 : Circle) ⊥ b₂ = 1 :=
    TauCeti.UniversalCover.subgroupQuotientProj_basepoint (1 : Circle) ⊥
  have hpe : TauCeti.UniversalCover.subgroupQuotientProj (1 : Circle) ⊥ (h₀ (σ 1)) =
      TauCeti.UniversalCover.subgroupQuotientProj (1 : Circle) ⊥ b₂ := by
    rw [hcomp₀ (σ 1), hσ_proj 1, hb₂]
  obtain ⟨ψ, hψ⟩ :=
    (isGaloisCover_subgroupQuotientProj (1 : Circle) ⊥).exists_deck_apply_eq hpe
  let h : C.Carrier ≃ₜ TauCeti.UniversalCover.SubgroupQuotient (1 : Circle) ⊥ := h₀.trans ψ.1
  have hcomp : ∀ y : C.Carrier,
      TauCeti.UniversalCover.subgroupQuotientProj (1 : Circle) ⊥ (h y) = C.projCarrier y :=
    fun y ↦ (congrFun (deck.comp_eq ψ) (h₀ y)).trans (hcomp₀ y)
  have hsec_cont : Continuous (h ∘ σ) := h.continuous.comp hσ_cont
  have hsec_base : (h ∘ σ) 1 = b₂ := hψ
  let fMap : C(Circle, TauCeti.UniversalCover.SubgroupQuotient (1 : Circle) ⊥) :=
    ⟨h ∘ σ, hsec_cont⟩
  let gMap : C(TauCeti.UniversalCover.SubgroupQuotient (1 : Circle) ⊥, Circle) :=
    ⟨TauCeti.UniversalCover.subgroupQuotientProj (1 : Circle) ⊥,
      TauCeti.UniversalCover.continuous_subgroupQuotientProj (1 : Circle) ⊥⟩
  have hsec_comp : gMap.comp fMap = ContinuousMap.id Circle := by
    ext z
    exact congrArg Subtype.val ((hcomp (σ z)).trans (hσ_proj z))
  have hsub_circle : Subsingleton (FundamentalGroup Circle 1) := by
    refine ⟨fun γ₁ γ₂ ↦ ?_⟩
    have hmem : ∀ γ : FundamentalGroup Circle 1,
        γ ∈ (FundamentalGroup.mapOfEq gMap hb₂).range := fun γ ↦ by
      refine ⟨FundamentalGroup.mapOfEq fMap hsec_base γ, ?_⟩
      have hc := FundamentalGroup.mapOfEq_comp (f := fMap) (g := gMap) hsec_base hb₂ γ
      simpa [hsec_comp] using hc
    have h1 := hmem γ₁
    have h2 := hmem γ₂
    rw [TauCeti.UniversalCover.range_mapOfEq_subgroupQuotientProj (1 : Circle) ⊥] at h1 h2
    exact (Subgroup.mem_bot.mp h1).trans (Subgroup.mem_bot.mp h2).symm
  exact not_subsingleton_iff_nontrivial.2 (Circle.nontrivial_fundamentalGroup 1) hsub_circle

end ExtensionAndWitnesses

end GaloisCover

end AlgebraicTopology
