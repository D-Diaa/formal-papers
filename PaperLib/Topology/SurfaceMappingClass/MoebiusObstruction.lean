module

public import PaperLib.LowDimTopology.ThreeManifold.MappingTorus
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.Topology.MappingTorus.Covering

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.LinearAlgebra.Determinant
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.Topology.MappingTorus.LocalProduct

/-!
# Non-Orientability of the Open Möbius Strip and Embedded Möbius Obstruction

This module defines the open Möbius strip `OpenMoebius := TauCeti.MappingTorus (Homeomorph.neg ℝ)`
together with its standard two-dimensional charted-space structure `chartedSpaceOpenMoebius`, and
proves that neither `OpenMoebius` nor any Hausdorff topological 2-manifold admitting an open
embedding of `OpenMoebius` carries a `TauCeti.HomologicalOrientation`.

## Main declarations

- `Homeomorph.MappingClassGroup.OpenMoebius`: the open Möbius strip as the mapping torus of
  negation on `ℝ`.
- `Homeomorph.MappingClassGroup.chartedSpaceOpenMoebius`: the canonical `ChartedSpace (ℝ × ℝ)`
  atlas on `OpenMoebius` pushed forward from the covering map `ℝ × ℝ → OpenMoebius`.
- `Homeomorph.MappingClassGroup.not_nonempty_homologicalOrientation_openMoebius`: `OpenMoebius`
  admits no homological orientation for any 2-dimensional real normed model `E` and `ChartedSpace`
  atlas.
- `Homeomorph.MappingClassGroup.not_nonempty_homologicalOrientation_of_isOpenEmbedding_openMoebius`:
  no Hausdorff topological 2-manifold admitting an open embedding from `OpenMoebius` carries a
  homological orientation.
-/

public section

noncomputable section

open CategoryTheory Module Set Topology TopologicalSpace
open scoped Manifold PaperLib.MappingTorus

namespace Homeomorph.MappingClassGroup

/-- The open Möbius strip, realized as the mapping torus of negation `x ↦ -x` on `ℝ`. -/
abbrev OpenMoebius : Type :=
  TauCeti.MappingTorus (Homeomorph.neg ℝ)

/-- The cylinder covering map `ℝ × ℝ → OpenMoebius` is a local homeomorphism. -/
theorem isLocalHomeomorph_openMoebiusCover :
    IsLocalHomeomorph (TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ)) := by
  let _ := TauCeti.MappingTorus.action (Homeomorph.neg ℝ)
  exact (TauCeti.MappingTorus.isAddQuotientCoveringMap_coverMap
    (Homeomorph.neg ℝ)).isLocalHomeomorph

/-- The cylinder covering map `ℝ × ℝ → OpenMoebius` is surjective. -/
theorem surjective_openMoebiusCover :
    Function.Surjective (TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ)) := fun z ↦ by
  obtain ⟨p, rfl⟩ := TauCeti.MappingTorus.mk_surjective (Homeomorph.neg ℝ) z
  exact ⟨p, TauCeti.MappingTorus.coverMap_apply (Homeomorph.neg ℝ) p⟩

/-- Canonical `ChartedSpace (ℝ × ℝ)` structure on `OpenMoebius`, pushed forward along the covering
quotient `ℝ × ℝ → OpenMoebius`. -/
@[instance_reducible]
def chartedSpaceOpenMoebius : ChartedSpace (ℝ × ℝ) OpenMoebius :=
  isLocalHomeomorph_openMoebiusCover.chartedSpace surjective_openMoebiusCover

/-- Definitional characterization of `chartedSpaceOpenMoebius` as the charted space pushed forward
along `TauCeti.MappingTorus.coverMap (Homeomorph.neg ℝ)`. -/
theorem chartedSpaceOpenMoebius_def :
    chartedSpaceOpenMoebius =
      isLocalHomeomorph_openMoebiusCover.chartedSpace surjective_openMoebiusCover :=
  (rfl)

section Nonorientability

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open strip `{x : E | (e x).2 ∈ (a, a + 1)}` pulled back along `e : E ≃L[ℝ] ℝ × ℝ`. -/
private def openStrip (e : E ≃L[ℝ] ℝ × ℝ) (a : ℝ) : Opens E :=
  ⟨{x : E | (e x).2 ∈ Ioo a (a + 1)},
    isOpen_Ioo.preimage (continuous_snd.comp e.continuous)⟩

omit [NormedSpace ℝ E] in
/-- Subtype inclusion of an `Opens E` into `E` is an open embedding (typed directly on `↥U`). -/
private theorem isOpenEmbedding_opensVal (U : Opens E) :
    IsOpenEmbedding (Subtype.val : U → E) :=
  U.isOpen.isOpenEmbedding_subtypeVal

/-- Homeomorphism identifying `openStrip e a` with the product cylinder `ℝ × Ioo a (a + 1)`. -/
private def openStripHomeomorph (e : E ≃L[ℝ] ℝ × ℝ) (a : ℝ) :
    openStrip e a ≃ₜ ℝ × Ioo a (a + 1) :=
  { toFun := fun x ↦ ((e x.1).1, ⟨(e x.1).2, x.2⟩)
    invFun := fun p ↦ ⟨e.symm (p.1, p.2.1),
      show (e (e.symm (p.1, p.2.1))).2 ∈ Ioo a (a + 1) from
        congrArg Prod.snd (e.apply_symm_apply (p.1, p.2.1)) ▸ p.2.2⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun p ↦ _root_.Prod.ext
      (congrArg (fun q : ℝ × ℝ ↦ q.1) (e.apply_symm_apply (p.1, p.2.1)))
      (Subtype.ext (congrArg (fun q : ℝ × ℝ ↦ q.2) (e.apply_symm_apply (p.1, p.2.1))))
    continuous_toFun :=
      (continuous_fst.comp (e.continuous.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _)
    continuous_invFun :=
      (e.symm.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }

/-- Each open strip of unit height is connected. -/
private theorem connectedSpace_openStrip (e : E ≃L[ℝ] ℝ × ℝ) (a : ℝ) :
    ConnectedSpace (openStrip e a) := by
  have hIoo : ConnectedSpace (Ioo a (a + 1)) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by linarith))
  exact (openStripHomeomorph e a).symm.surjective.connectedSpace
    (openStripHomeomorph e a).symm.continuous

/-- The quotient map `openStrip e a → OpenMoebius` is an open embedding. -/
private theorem isOpenEmbedding_stripMk (e : E ≃L[ℝ] ℝ × ℝ) (a : ℝ) :
    IsOpenEmbedding (fun x : openStrip e a ↦
      TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (e x.1).1 (e x.1).2) := by
  have hcomp :
      (fun x : openStrip e a ↦
        TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (e x.1).1 (e x.1).2) =
      (fun p : ℝ × Ioo a (a + 1) ↦
        TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) p.1 p.2) ∘ openStripHomeomorph e a := by
    ext x
    rfl
  rw [hcomp]
  exact (TauCeti.MappingTorus.isOpenEmbedding_mk_Ioo (Homeomorph.neg ℝ) a).comp
    (openStripHomeomorph e a).isOpenEmbedding

/-- The deck transformation `x ↦ e⁻¹ (-(e x).1, (e x).2 + 1)` on `E` covering `OpenMoebius`. -/
private def deckHomeomorph (e : E ≃L[ℝ] ℝ × ℝ) : E ≃ₜ E :=
  e.toHomeomorph.trans
    ((TauCeti.MappingTorus.deck (Homeomorph.neg ℝ)).trans e.toHomeomorph.symm)

/-- Linear reflection `x ↦ e⁻¹ (-(e x).1, (e x).2)`, the derivative of `deckHomeomorph`. -/
private def deckLinear (e : E ≃L[ℝ] ℝ × ℝ) : E →L[ℝ] E :=
  let reflProd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  e.symm.toContinuousLinearMap.comp (reflProd.comp e.toContinuousLinearMap)

/-- `deckHomeomorph e` is affine with linear part `deckLinear e`. -/
private theorem deckHomeomorph_eq_add (e : E ≃L[ℝ] ℝ × ℝ) (x : E) :
    deckHomeomorph e x = deckLinear e x + e.symm (0, 1) := by
  apply e.injective
  apply Prod.ext <;> simp [deckHomeomorph, deckLinear]

/-- The determinant of `deckLinear e` is `-1`. -/
private theorem det_deckLinear (e : E ≃L[ℝ] ℝ × ℝ) : (deckLinear e).det = -1 := by
  let reflProd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hlin : (deckLinear e : E →ₗ[ℝ] E) =
      e.symm.toLinearEquiv.toLinearMap.comp
        ((reflProd : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp e.toLinearEquiv.toLinearMap) := rfl
  have hdet_conj : (deckLinear e).det = reflProd.det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, hlin]
    exact LinearMap.det_conj (reflProd : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) e.symm.toLinearEquiv
  have hprod : (reflProd : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      LinearMap.prodMap (-LinearMap.id) LinearMap.id := by
    ext <;> simp [reflProd]
  rw [hdet_conj, ContinuousLinearMap.det, hprod, LinearMap.det_prodMap, LinearMap.det_ring,
    LinearMap.det_ring]
  norm_num

variable [FiniteDimensional ℝ E]

/-- Any homeomorphism `T : E ≃ₜ E` fixing a local orientation of `ω` at `b` has local index `1`
at `b`. -/
private theorem localIndex_eq_one_of_comap_apply (hE : Module.finrank ℝ E = 2)
    (ω : TauCeti.HomologicalOrientation E E 2) (T : E ≃ₜ E) (b : E)
    (hb : ω.comap T.isOpenEmbedding b = ω b) :
    ω.localIndex ω (T : C(E, E)) b = 1 := by
  rw [ω.localIndex_eq_iff ω hE (T : C(E, E)) rfl isOpen_univ (mem_univ b)
    (fun _ _ hz ↦ T.injective hz), one_zsmul]
  have hcomp : ((T : C(E, E)).restrict univ) =
      (T : C(E, E)).comp ⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩ :=
    ContinuousMap.ext fun _ ↦ rfl
  have hpre₁ : (⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩ :
      C((univ : Set E), E)) ⁻¹' {b} ⊆ {⟨b, mem_univ b⟩} :=
    fun _ hz ↦ Subtype.ext hz
  have hpre₂ : (T : C(E, E)) ⁻¹' {T b} ⊆ {b} :=
    fun _ hz ↦ T.injective hz
  have hpre : ((T : C(E, E)).restrict univ) ⁻¹' {T b} ⊆ {⟨b, mem_univ b⟩} :=
    fun _ hz ↦ Subtype.ext (T.injective (by simpa using hz))
  have hstep := ConcreteCategory.congr_hom
    ((TauCeti.localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) hcomp hpre 2).trans
      (TauCeti.localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩
        (T : C(E, E)) hpre₁ hpre₂ 2).symm)
    ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨b, mem_univ b⟩ 2).symm
      (ω b)).val
  rw [hstep, ConcreteCategory.comp_apply,
    isOpen_univ.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
      ⟨b, mem_univ b⟩ (ω b) hpre₁]
  have hT := congrArg Subtype.val
    (TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply ω T.isOpenEmbedding b)
  rw [hb, IsOpenEmbedding.coe_localOrientationEquiv,
    TauCeti.localHomologyIsoOfIsOpenEmbedding_hom] at hT
  exact hT

/-- If `o` pulls back on the first strip to the standard orientation `ω`, then comparing along the
untwisted and twisted overlaps yields a contradiction via `det (deckLinear e) = -1`. -/
private theorem false_of_comap_first_strip [ChartedSpace E OpenMoebius]
    (hE : Module.finrank ℝ E = 2) (e : E ≃L[ℝ] ℝ × ℝ)
    (ω : TauCeti.HomologicalOrientation E E 2) (o : TauCeti.HomologicalOrientation OpenMoebius E 2)
    (ho₁ : o.comap (isOpenEmbedding_stripMk e (-1 / 4)) =
      ω.comap (isOpenEmbedding_opensVal (openStrip e (-1 / 4)))) :
    False := by
  let U₁ : Opens E := openStrip e (-1 / 4)
  let U₂ : Opens E := openStrip e (1 / 4)
  let hι₁ := isOpenEmbedding_opensVal U₁
  let hι₂ := isOpenEmbedding_opensVal U₂
  let hj₁ := isOpenEmbedding_stripMk e (-1 / 4)
  let hj₂ := isOpenEmbedding_stripMk e (1 / 4)
  let _ : ConnectedSpace U₂ := connectedSpace_openStrip e (1 / 4)
  -- Determine the sign of `o` on `U₂` using the untwisted overlap `U₁ ∩ U₂` around `(0, 1/2)`.
  have ho₂ : o.comap hj₂ = ω.comap hι₂ := by
    rcases TauCeti.HomologicalOrientation.eq_or_eq_neg hE (ω.comap hι₂) (o.comap hj₂) with h | h
    · exact h
    · exfalso
      let V₁ : Opens E := U₁ ⊓ U₂
      have haV₁ : e.symm (0, 1 / 2) ∈ V₁ := by
        refine ⟨?_, ?_⟩ <;> simp [U₁, U₂, openStrip] <;> norm_num
      let _ : Nonempty V₁ := ⟨⟨e.symm (0, 1 / 2), haV₁⟩⟩
      let k₁ : V₁ → U₁ := Set.inclusion inf_le_left
      let k₂ : V₁ → U₂ := Set.inclusion inf_le_right
      have hk₁ : IsOpenEmbedding k₁ :=
        IsOpenEmbedding.inclusion inf_le_left (V₁.isOpen.preimage continuous_subtype_val)
      have hk₂ : IsOpenEmbedding k₂ :=
        IsOpenEmbedding.inclusion inf_le_right (V₁.isOpen.preimage continuous_subtype_val)
      have hneg : -((ω.comap hι₂).comap hk₂) = (ω.comap hι₂).comap hk₂ := by
        calc
          -((ω.comap hι₂).comap hk₂)
              = (-(ω.comap hι₂)).comap hk₂ := (TauCeti.HomologicalOrientation.comap_neg _ _).symm
          _ = (o.comap hj₂).comap hk₂ := by rw [h]
          _ = o.comap (hj₂.comp hk₂) := TauCeti.HomologicalOrientation.comap_comap _ _ _
          _ = o.comap (hj₁.comp hk₁) := TauCeti.HomologicalOrientation.comap_congr _ _ _ rfl
          _ = (o.comap hj₁).comap hk₁ := (TauCeti.HomologicalOrientation.comap_comap _ _ _).symm
          _ = (ω.comap hι₁).comap hk₁ := by rw [ho₁]
          _ = ω.comap (hι₁.comp hk₁) := TauCeti.HomologicalOrientation.comap_comap _ _ _
          _ = ω.comap (hι₂.comp hk₂) := TauCeti.HomologicalOrientation.comap_congr _ _ _ rfl
          _ = (ω.comap hι₂).comap hk₂ := (TauCeti.HomologicalOrientation.comap_comap _ _ _).symm
      exact TauCeti.HomologicalOrientation.neg_ne hE ((ω.comap hι₂).comap hk₂) hneg
  -- Compare `o` across the twisted overlap `V₂` mapped into `U₂` by `deckHomeomorph e`.
  let T : E ≃ₜ E := deckHomeomorph e
  let V₂ : Opens E :=
    ⟨{x : E | (e x).2 ∈ Ioo (-1 / 4 : ℝ) (1 / 4)},
      isOpen_Ioo.preimage (continuous_snd.comp e.continuous)⟩
  let hιV₂ := isOpenEmbedding_opensVal V₂
  have hV₂U₁ : V₂ ≤ U₁ := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  let m₁ : V₂ → U₁ := Set.inclusion hV₂U₁
  have hm₁ : IsOpenEmbedding m₁ :=
    IsOpenEmbedding.inclusion hV₂U₁ (V₂.isOpen.preimage continuous_subtype_val)
  let m₂ : V₂ → U₂ := fun x ↦ ⟨T x.1, by
    change (e (T x.1)).2 ∈ Ioo (1 / 4 : ℝ) (1 / 4 + 1)
    have hT : (e (T x.1)).2 = (e x.1).2 + 1 := by simp [T, deckHomeomorph]
    rw [hT]
    exact ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
  have hm₂ : IsOpenEmbedding m₂ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((T.continuous.comp continuous_subtype_val).subtype_mk _)
      (fun x y hxy ↦ Subtype.ext (T.injective (congrArg Subtype.val hxy))) ?_
    intro s hs
    have hopen : IsOpen (T '' (Subtype.val '' s)) :=
      T.isOpenMap _ (V₂.isOpen.isOpenMap_subtype_val _ hs)
    have hpre : m₂ '' s = Subtype.val ⁻¹' (T '' (Subtype.val '' s)) := by
      ext u
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hu⟩
        exact ⟨x, hx, Subtype.ext hu⟩
    rw [hpre]
    exact hopen.preimage continuous_subtype_val
  have hdeck_eq :
      (fun x : V₂ ↦
        TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (e (m₂ x).1).1 (e (m₂ x).1).2) =
      (fun x : V₂ ↦
        TauCeti.MappingTorus.mk (Homeomorph.neg ℝ) (e (m₁ x).1).1 (e (m₁ x).1).2) := by
    funext x
    have h1 : (e (m₂ x).1).1 = -(e x.1).1 := by simp [m₂, T, deckHomeomorph]
    have h2 : (e (m₂ x).1).2 = (e x.1).2 + 1 := by simp [m₂, T, deckHomeomorph]
    rw [h1, h2]
    exact TauCeti.MappingTorus.mk_apply_add_one (Homeomorph.neg ℝ) (e x.1).1 (e x.1).2
  have hcomap_V₂ : (ω.comap T.isOpenEmbedding).comap hιV₂ = ω.comap hιV₂ := by
    calc
      (ω.comap T.isOpenEmbedding).comap hιV₂
          = ω.comap (T.isOpenEmbedding.comp hιV₂) :=
              TauCeti.HomologicalOrientation.comap_comap _ _ _
      _ = ω.comap (hι₂.comp hm₂) := TauCeti.HomologicalOrientation.comap_congr _ _ _ rfl
      _ = (ω.comap hι₂).comap hm₂ := (TauCeti.HomologicalOrientation.comap_comap _ _ _).symm
      _ = (o.comap hj₂).comap hm₂ := by rw [ho₂]
      _ = o.comap (hj₂.comp hm₂) := TauCeti.HomologicalOrientation.comap_comap _ _ _
      _ = o.comap (hj₁.comp hm₁) := TauCeti.HomologicalOrientation.comap_congr _ _ _ hdeck_eq
      _ = (o.comap hj₁).comap hm₁ := (TauCeti.HomologicalOrientation.comap_comap _ _ _).symm
      _ = (ω.comap hι₁).comap hm₁ := by rw [ho₁]
      _ = ω.comap (hι₁.comp hm₁) := TauCeti.HomologicalOrientation.comap_comap _ _ _
      _ = ω.comap hιV₂ := TauCeti.HomologicalOrientation.comap_congr _ _ _ rfl
  -- Evaluate at `b = e⁻¹ (0, 0) ∈ V₂` and compare the local index of `T` with `sign (det dT)`.
  let b : E := e.symm (0, 0)
  have hbV₂ : b ∈ V₂ := by simp [b, V₂]; norm_num
  have hb_eq : ω.comap T.isOpenEmbedding b = ω b := by
    have hpt := congrArg (fun f ↦ hιV₂.localOrientationEquiv ⟨b, hbV₂⟩ 2 (f ⟨b, hbV₂⟩)) hcomap_V₂
    simpa only [TauCeti.HomologicalOrientation.localOrientationEquiv_comap_apply] using hpt
  have hidx₁ : ω.localIndex ω (T : C(E, E)) b = 1 :=
    localIndex_eq_one_of_comap_apply hE ω T b hb_eq
  have hderiv : HasFDerivAt (T : E → E) (deckLinear e) b := by
    have hfun : (T : E → E) = fun x ↦ deckLinear e x + e.symm (0, 1) :=
      funext (deckHomeomorph_eq_add e)
    rw [hfun]
    exact (deckLinear e).hasFDerivAt.add_const (e.symm (0, 1))
  have hdet : (deckLinear e).det = -1 := det_deckLinear e
  have hidx₂ : ω.localIndex ω (T : C(E, E)) b = -1 := by
    rw [ω.localIndex_eq_sign_det hE hderiv (by rw [hdet]; norm_num), hdet]
    norm_num
  linarith

end Nonorientability

/-- The open Möbius strip admits no homological orientation for any 2-dimensional real normed
model `E` and `ChartedSpace E OpenMoebius` atlas. -/
theorem not_nonempty_homologicalOrientation_openMoebius {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E OpenMoebius]
    (hE : Module.finrank ℝ E = 2) :
    ¬ Nonempty (TauCeti.HomologicalOrientation OpenMoebius E 2) := by
  rintro ⟨o⟩
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ) := by simp [hE]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hdim
  obtain ⟨ω⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) (E := E) hE
  let _ : ConnectedSpace (openStrip e (-1 / 4)) := connectedSpace_openStrip e (-1 / 4)
  let hι₁ := isOpenEmbedding_opensVal (openStrip e (-1 / 4))
  let hj₁ := isOpenEmbedding_stripMk e (-1 / 4)
  rcases TauCeti.HomologicalOrientation.eq_or_eq_neg hE (ω.comap hι₁) (o.comap hj₁) with h | h
  · exact false_of_comap_first_strip hE e ω o h
  · refine false_of_comap_first_strip hE e ω (-o) ?_
    rw [TauCeti.HomologicalOrientation.comap_neg, h, neg_neg]

/-- No Hausdorff topological 2-manifold admitting an open embedding from the open Möbius strip
carries a homological orientation. -/
theorem not_nonempty_homologicalOrientation_of_isOpenEmbedding_openMoebius {S E : Type}
    [TopologicalSpace S] [T2Space S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E S] (hE : Module.finrank ℝ E = 2)
    {j : OpenMoebius → S} (hj : Topology.IsOpenEmbedding j) :
    ¬ Nonempty (TauCeti.HomologicalOrientation S E 2) := by
  rintro ⟨o⟩
  let _ : ChartedSpace E OpenMoebius := hj.isLocalHomeomorph.chartedSpaceComap
  exact not_nonempty_homologicalOrientation_openMoebius hE ⟨o.comap hj⟩

end Homeomorph.MappingClassGroup
