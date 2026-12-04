/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Equivariant.TriangulatedSliceTower
public import PaperLib.AlgebraicTopology.Spectra.SequentialSpectrum
public import PaperLib.AlgebraicTopology.Spectra.Stable.OrthogonalGroupAction
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Topology.MappingSpace.Based

import PaperLib.AlgebraicTopology.DyerLashof.InfiniteLoopSpace
import PaperLib.Topology.Homotopy.OrbitCategory
import TauCeti.Topology.Homotopy.Cube.Sphere
import TauCeti.Topology.MappingSpace.Sphere.Basic

/-!
# Pointed $G$-Spaces, Genuine $G$-Equivariant Orthogonal Spectra, and HHR Slice Bounds

Under standard Lean axioms, this module develops genuine equivariant stable homotopical
foundations extending `PaperLib.AlgebraicTopology.Spectra.Stable.OrthogonalGroupAction`,
`PaperLib.AlgebraicTopology.Spectra.SequentialSpectrum`, and
`PaperLib.AlgebraicTopology.Equivariant.TriangulatedSliceTower`:

1. **Pointed `G`-spaces and loop spaces**: `PaperLib.AlgebraicTopology.BasedGSpace`, morphisms
   and fixed-point functors `fixedPoints` / `fixedPointsMap`, based loop spaces `loopSpace`, the
   canonical pointed homeomorphism `(Ω X)^H ≅ Ω(X^H)` (`loopFixedPointsIso`), proper-family
   singular isotropy loci `properFamilyLocus`, Euclidean sphere loop spaces `basedLoopN` with the
   identification `basedLoopOneIsoLoopSpace`, and `RO(G)` representation loop spaces
   `repLoopSpace`.
2. **Genuine `G`-equivariant orthogonal spectra**:
   `PaperLib.AlgebraicTopology.EquivariantOrthogonalSpectrum` with jointly continuous commuting
   `O(n)`-actions and `(O(n) × O(m))`-equivariant iterated adjoint structure maps
   `E_n ⟶ Map_*(S^m, E_{n+m})`, twisted representation evaluation `eval`, representation-indexed
   adjoint maps `repAdjointStructureMap`, Lewis–May categorical fixed-point spectra
   `categoricalFixedSpectrumFunctor`, and `RO(G)`-delooping `IsGenuineOmegaSpectrum` implying that
   every `E^H` is a sequential `Ω`-spectrum.
3. **HHR regular-slice bounds**: Hill–Hopkins–Ravenel regular-slice dimension `k · |H|`
   (`hhrRegularSliceDim`) for finite groups `G`, subgroup monotonicity
   `hhrRegularSliceDim_mono_subgroup`, and downward slice propagation
   `isSliceGE_of_hhrRegularSliceDim` along `CategoryTheory.IsSliceFiltration`.

## Main definitions

* `PaperLib.AlgebraicTopology.BasedGSpace`, `PaperLib.AlgebraicTopology.BasedGSpace.Hom`,
  `PaperLib.AlgebraicTopology.BasedGSpace.fixedPoints`,
  `PaperLib.AlgebraicTopology.BasedGSpace.loopSpace`,
  `PaperLib.AlgebraicTopology.BasedGSpace.loopFixedPointsIso`,
  `PaperLib.AlgebraicTopology.BasedGSpace.basedLoopN`,
  `PaperLib.AlgebraicTopology.BasedGSpace.repLoopSpace`
* `PaperLib.AlgebraicTopology.EquivariantOrthogonalSpectrum`,
  `PaperLib.AlgebraicTopology.EquivariantOrthogonalSpectrum.Hom`,
  `PaperLib.AlgebraicTopology.EquivariantOrthogonalSpectrum.eval`,
  `PaperLib.AlgebraicTopology.EquivariantOrthogonalSpectrum.repAdjointStructureMap`,
  `PaperLib.AlgebraicTopology.EquivariantOrthogonalSpectrum.categoricalFixedSpectrumFunctor`,
  `PaperLib.AlgebraicTopology.EquivariantOrthogonalSpectrum.IsGenuineOmegaSpectrum`
* `PaperLib.AlgebraicTopology.hhrRegularSliceDim`

## Main results

* `PaperLib.AlgebraicTopology.BasedGSpace.basedLoopOneIsoLoopSpace`,
  `PaperLib.AlgebraicTopology.BasedGSpace.basedLoopOneIsoLoopSpace_naturality`
* `PaperLib.AlgebraicTopology.BasedGSpace.subsingleton_fixedPoints_top_signReflect`,
  `PaperLib.AlgebraicTopology.BasedGSpace.nontrivial_fixedPoints_bot_signReflect`
* `PaperLib.AlgebraicTopology.EquivariantOrthogonalSpectrum`
  (`isGenuineOmegaSpectrum_iff`, `isOmegaSpectrum_categoricalFixedSpectrum`)
* `PaperLib.AlgebraicTopology.hhrRegularSliceDim_mono_subgroup`,
  `PaperLib.AlgebraicTopology.isSliceGE_of_hhrRegularSliceDim`

## References

* L. G. Lewis Jr., J. P. May, and M. Steinberger, *Equivariant stable homotopy theory*,
  Lecture Notes in Math. 1213, Springer-Verlag, 1986.
* M. A. Mandell and J. P. May, *Equivariant orthogonal spectra and $S$-modules*,
  Mem. Amer. Math. Soc. 159 (2002), no. 755.
* M. A. Hill, M. J. Hopkins, and D. C. Ravenel, *On the nonexistence of elements of Kervaire
  invariant one*, Ann. of Math. (2) 184 (2016), no. 1, 1–262.
* S. Schwede, *Global homotopy theory*, New Math. Monogr. 34, Cambridge Univ. Press, 2018.
-/

public section

open CategoryTheory TauCeti
open scoped OnePoint

universe v u w

namespace PaperLib.AlgebraicTopology

/-! ### 1. Pointed `G`-Spaces, `(Ω X)^H ≅ Ω(X^H)`, and Representation Loop Spaces -/

/-- A **pointed `G`-space** (`BasedGSpace G`) is a pointed topological space equipped with a
continuous `G`-action fixing the basepoint. -/
structure BasedGSpace (G : Type u) [Group G] where
  /-- Underlying pointed topological space. -/
  toBased : BasedTopologicalSpace.{w}
  /-- Action of `G` on the underlying carrier. -/
  [mulAction : MulAction G toBased.carrier]
  /-- Continuity of scalar multiplication by each element of `G`. -/
  [continuousConstSMul : ContinuousConstSMul G toBased.carrier]
  /-- Every element of `G` fixes the basepoint. -/
  smul_basepoint : ∀ g : G, g • toBased.basepoint = toBased.basepoint

attribute [instance] BasedGSpace.mulAction BasedGSpace.continuousConstSMul
attribute [simp] BasedGSpace.smul_basepoint

namespace BasedGSpace

variable {G : Type u} [Group G]

/-- A pointed `G`-equivariant continuous map between pointed `G`-spaces. -/
@[ext]
structure Hom (X Y : BasedGSpace.{u, w} G) where
  /-- Underlying pointed continuous map. -/
  toBasedHom : BasedTopologicalSpace.Hom X.toBased Y.toBased
  /-- `G`-equivariance on points. -/
  map_smul : ∀ (g : G) (x : X.toBased.carrier), toBasedHom (g • x) = g • toBasedHom x

/-- Category structure on `BasedGSpace G`. -/
instance instCategory : Category (BasedGSpace.{u, w} G) where
  Hom := Hom
  id X := ⟨BasedTopologicalSpace.Hom.id X.toBased, fun _ _ ↦ by simp⟩
  comp f g := ⟨g.toBasedHom.comp f.toBasedHom, fun γ x ↦ by simp [f.map_smul, g.map_smul]⟩
  id_comp f := Hom.ext (BasedTopologicalSpace.Hom.comp_id f.toBasedHom)
  comp_id f := Hom.ext (BasedTopologicalSpace.Hom.id_comp f.toBasedHom)
  assoc f g h := Hom.ext
    (BasedTopologicalSpace.Hom.comp_assoc h.toBasedHom g.toBasedHom f.toBasedHom).symm

/-- Pointed `H`-fixed-point space `X^H` of a pointed `G`-space `X`. -/
abbrev fixedPoints (H : Subgroup G) (X : BasedGSpace.{u, w} G) : BasedTopologicalSpace.{w} where
  carrier := MulAction.fixedPoints H X.toBased.carrier
  basepoint := ⟨X.toBased.basepoint, fun h ↦ X.smul_basepoint h.1⟩

/-- Induced pointed map `X^H ⟶ Y^H` for a pointed `G`-equivariant map `f : X ⟶ Y`. -/
@[expose] def fixedPointsMap (H : Subgroup G) {X Y : BasedGSpace.{u, w} G} (f : Hom X Y) :
    X.fixedPoints H ⟶ Y.fixedPoints H where
  toContinuousMap :=
    { toFun := fun (x : (X.fixedPoints H).carrier) ↦ ⟨f.toBasedHom x.1, fun h ↦ by
        have hx : (h : G) • x.1 = x.1 := x.2 h
        change (h : G) • f.toBasedHom x.1 = f.toBasedHom x.1
        rw [← f.map_smul, hx]⟩
      continuous_toFun :=
        (f.toBasedHom.toContinuousMap.continuous.comp continuous_subtype_val).subtype_mk _ }
  map_basepoint := Subtype.ext f.toBasedHom.map_basepoint

/-- Identity preservation for `BasedGSpace.fixedPointsMap`. -/
@[simp]
theorem fixedPointsMap_id (H : Subgroup G) (X : BasedGSpace.{u, w} G) :
    fixedPointsMap H (𝟙 X) = 𝟙 (X.fixedPoints H) := by
  refine BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun x ↦ Subtype.ext ?_)
  rw [BasedTopologicalSpace.id_eq_hom_id, BasedTopologicalSpace.Hom.toContinuousMap_id]
  exact BasedTopologicalSpace.Hom.id_apply x.1

/-- Composition preservation for `BasedGSpace.fixedPointsMap`. -/
@[simp]
theorem fixedPointsMap_comp (H : Subgroup G) {X Y Z : BasedGSpace.{u, w} G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    fixedPointsMap H (f ≫ g) = fixedPointsMap H f ≫ fixedPointsMap H g := by
  refine BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun x ↦ Subtype.ext ?_)
  rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.Hom.toContinuousMap_comp,
    ContinuousMap.comp_apply]
  exact BasedTopologicalSpace.Hom.comp_apply (Hom.toBasedHom g) (Hom.toBasedHom f) x.1

/-- Pointwise `G`-action on a based loop `γ` in `X`. -/
@[expose] def smulLoop (X : BasedGSpace.{u, w} G) (g : G)
    (γ : Path X.toBased.basepoint X.toBased.basepoint) :
    Path X.toBased.basepoint X.toBased.basepoint where
  toFun t := g • γ t
  continuous_toFun := (continuous_const_smul g).comp γ.continuous_toFun
  source' := by rw [γ.source, X.smul_basepoint]
  target' := by rw [γ.target, X.smul_basepoint]

/-- Pointwise `G`-action on the based loop space `Path X.toBased.basepoint X.toBased.basepoint`. -/
local instance instMulActionLoopPath (X : BasedGSpace.{u, w} G) :
    MulAction G (Path X.toBased.basepoint X.toBased.basepoint) where
  smul := smulLoop X
  one_smul γ := Path.ext <| funext fun t ↦ one_smul G (γ t)
  mul_smul g₁ g₂ γ := Path.ext <| funext fun t ↦ mul_smul g₁ g₂ (γ t)

/-- Continuity of scalar multiplication by each element of `G` on based loops in `X`. -/
local instance instContinuousConstSMulLoopPath (X : BasedGSpace.{u, w} G) :
    ContinuousConstSMul G (Path X.toBased.basepoint X.toBased.basepoint) where
  continuous_const_smul g :=
    Path.continuous_uncurry_iff.mp ((continuous_const_smul g).comp continuous_eval)

/-- Pointed `G`-space of based loops `Ω X`, with pointwise `G`-action `(g • γ)(t) = g • γ(t)`. -/
abbrev loopSpace (X : BasedGSpace.{u, w} G) : BasedGSpace.{u, w} G where
  toBased := X.toBased.loopSpace
  mulAction := instMulActionLoopPath X
  continuousConstSMul := instContinuousConstSMulLoopPath X
  smul_basepoint g := Path.ext <| funext fun _ ↦ X.smul_basepoint g

/-- Induced `G`-equivariant loop map `Ω f : Ω X ⟶ Ω Y` of `f : X ⟶ Y`. -/
@[expose] def Hom.loopSpace {X Y : BasedGSpace.{u, w} G} (f : Hom X Y) :
    Hom X.loopSpace Y.loopSpace where
  toBasedHom := f.toBasedHom.loopSpace
  map_smul g (γ : Path X.toBased.basepoint X.toBased.basepoint) := Path.ext <| funext fun t ↦ by
    have hL := BasedTopologicalSpace.Hom.loopSpace_apply' f.toBasedHom (smulLoop X g γ) t
    have hR := BasedTopologicalSpace.Hom.loopSpace_apply' f.toBasedHom γ t
    exact hL.trans ((f.map_smul g (γ t)).trans (congrArg (g • ·) hR.symm))

/-- Canonical isomorphism `(Ω X)^H ≅ Ω(X^H)` in `BasedTopologicalSpace.{w}` identifying `H`-fixed
based loops in `X` with based loops in `X^H`. -/
@[expose] def loopFixedPointsIso (H : Subgroup G) (X : BasedGSpace.{u, w} G) :
    X.loopSpace.fixedPoints H ≅
      PaperLib.BasedTopologicalSpace.loopFunctor.obj (X.fixedPoints H) where
  hom :=
    { toContinuousMap :=
        { toFun := fun (γ : (X.loopSpace.fixedPoints H).carrier) ↦
            ({ toFun := fun t ↦
                 ⟨Path.toContinuousMap γ.1 t,
                  fun h ↦ congrArg (fun q : Path X.toBased.basepoint X.toBased.basepoint ↦
                    q.toContinuousMap t) (γ.2 h)⟩
               continuous_toFun := (Path.toContinuousMap γ.1).continuous.subtype_mk _
               source' := Subtype.ext (Path.source γ.1)
               target' := Subtype.ext (Path.target γ.1) }
              : Path (X.fixedPoints H).basepoint (X.fixedPoints H).basepoint)
          continuous_toFun := by
            let hval : @Continuous (X.loopSpace.fixedPoints H).carrier
                (Path X.toBased.basepoint X.toBased.basepoint)
                (X.loopSpace.fixedPoints H).topologicalSpace _ Subtype.val :=
              @continuous_subtype_val X.loopSpace.toBased.carrier
                X.loopSpace.toBased.topologicalSpace _
            have hev : Continuous (fun p : (X.loopSpace.fixedPoints H).carrier × unitInterval ↦
                Path.toContinuousMap p.1.1 p.2) :=
              (continuous_eval (X := unitInterval) (Y := X.toBased.carrier)
                (F := Path X.toBased.basepoint X.toBased.basepoint)).comp
                ((hval.comp continuous_fst).prodMk continuous_snd)
            exact Path.continuous_uncurry_iff.mp (hev.subtype_mk _) }
      map_basepoint := Path.ext <| funext fun _ ↦ rfl }
  inv :=
    { toContinuousMap :=
        { toFun := fun (γ : Path (X.fixedPoints H).basepoint (X.fixedPoints H).basepoint) ↦
            ⟨{ toFun := fun t ↦ (γ t).1
               continuous_toFun := continuous_subtype_val.comp γ.continuous_toFun
               source' := congrArg Subtype.val γ.source
               target' := congrArg Subtype.val γ.target },
             fun h ↦ Path.ext <| funext fun t ↦ (γ t).2 h⟩
          continuous_toFun := Continuous.subtype_mk
            (Path.continuous_uncurry_iff.mp (continuous_subtype_val.comp
              (continuous_eval (X := unitInterval) (Y := (X.fixedPoints H).carrier)
                (F := Path (X.fixedPoints H).basepoint (X.fixedPoints H).basepoint)))) _ }
      map_basepoint := Subtype.ext <| Path.ext <| funext fun _ ↦ rfl }
  hom_inv_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun _ ↦
    Subtype.ext <| Path.ext <| funext fun _ ↦ by
      rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.Hom.toContinuousMap_comp,
        BasedTopologicalSpace.id_eq_hom_id, BasedTopologicalSpace.Hom.toContinuousMap_id]
      rfl
  inv_hom_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun _ ↦
    Path.ext <| funext fun _ ↦ by
      rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.Hom.toContinuousMap_comp,
        BasedTopologicalSpace.id_eq_hom_id, BasedTopologicalSpace.Hom.toContinuousMap_id]
      rfl

/-- Proper-supergroup singular locus `X^{> H} = ⋃_{K > H} X^K` inside `X`. -/
def properFamilyLocus (H : Subgroup G) (X : BasedGSpace.{u, w} G) : Set X.toBased.carrier :=
  ⋃ (K : Subgroup G) (_ : H < K), MulAction.fixedPoints K X.toBased.carrier

/-- Unfolding formula for `BasedGSpace.properFamilyLocus`. -/
theorem properFamilyLocus_def (H : Subgroup G) (X : BasedGSpace.{u, w} G) :
    X.properFamilyLocus H =
      ⋃ (K : Subgroup G) (_ : H < K), MulAction.fixedPoints K X.toBased.carrier := by
  rw [properFamilyLocus]

/-- Pointed `C₂`-space given by `MulAction.SignReflectReal` based at `0`. -/
def signReflectBasedGSpace : BasedGSpace.{0, 0} (Multiplicative (ZMod 2)) where
  toBased := { carrier := MulAction.SignReflectReal, basepoint := ⟨0⟩ }
  smul_basepoint g := by ext; simp [MulAction.SignReflectReal.smul_val]

/-- Full `C₂`-fixed points of `signReflectBasedGSpace` consist solely of `0`. -/
theorem subsingleton_fixedPoints_top_signReflect :
    Subsingleton (signReflectBasedGSpace.fixedPoints ⊤).carrier := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (MulAction.SignReflectReal.ext ?_)⟩
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hval : ∀ z : MulAction.SignReflectReal, σ • z = z → z.val = 0 := fun z hz ↦ by
    have hs := congrArg MulAction.SignReflectReal.val hz
    rw [MulAction.SignReflectReal.smul_val] at hs
    have h1 : (-1 : ℝ) * z.val = z.val := by simpa [σ] using hs
    linarith
  exact (hval x (hx ⟨σ, Subgroup.mem_top σ⟩)).trans (hval y (hy ⟨σ, Subgroup.mem_top σ⟩)).symm

/-- Underlying (`⊥`-fixed) points of `signReflectBasedGSpace` are nontrivial (`≃ ℝ`). -/
theorem nontrivial_fixedPoints_bot_signReflect :
    Nontrivial (signReflectBasedGSpace.fixedPoints ⊥).carrier :=
  ⟨⟨⟨0⟩, fun ⟨g, hg⟩ ↦ by
      change g • (⟨0⟩ : MulAction.SignReflectReal) = _
      rw [Subgroup.mem_bot.mp hg, one_smul]⟩,
   ⟨⟨1⟩, fun ⟨g, hg⟩ ↦ by
      change g • (⟨1⟩ : MulAction.SignReflectReal) = _
      rw [Subgroup.mem_bot.mp hg, one_smul]⟩,
   fun h ↦ by
      have := congrArg (fun z : (signReflectBasedGSpace.fixedPoints ⊥).carrier ↦ z.1.val) h
      norm_num at this⟩

/-- Pointed `G`-space of based maps `Map_*(S^m, X)` out of `S^m = OnePoint (ℝ^m)` with
trivial `G`-action on `S^m` and pointwise `G`-action on `X`. -/
@[expose] def basedLoopN (m : ℕ) (X : BasedGSpace.{u, w} G) : BasedGSpace.{u, w} G :=
  let toB : BasedTopologicalSpace.{w} :=
    { carrier := BasedMap (OnePoint (EuclideanSpace ℝ (Fin m))) X.toBased.carrier
        ∞ X.toBased.basepoint
      basepoint := ⟨ContinuousMap.const _ X.toBased.basepoint, ContinuousMap.const_apply _ _⟩ }
  let smulFn : G → toB.carrier → toB.carrier := fun g f ↦
    BasedMap.map ⟨(g • ·), continuous_const_smul g⟩ (X.smul_basepoint g) f
  let mAct : MulAction G toB.carrier :=
    { smul := smulFn
      one_smul f := Subtype.ext <| ContinuousMap.ext fun v ↦ by
        change (smulFn 1 f).1 v = f.1 v
        rw [BasedMap.map_apply]; exact one_smul G (f.1 v)
      mul_smul g₁ g₂ f := Subtype.ext <| ContinuousMap.ext fun v ↦ by
        change (smulFn (g₁ * g₂) f).1 v = (smulFn g₁ (smulFn g₂ f)).1 v
        rw [BasedMap.map_apply, BasedMap.map_apply, BasedMap.map_apply]
        exact mul_smul g₁ g₂ (f.1 v) }
  let cAct : @ContinuousConstSMul G toB.carrier _ mAct.toSMul :=
    @ContinuousConstSMul.mk G toB.carrier _ mAct.toSMul fun g ↦
      BasedMap.continuous_map ⟨(g • ·), continuous_const_smul g⟩ (X.smul_basepoint g)
  @BasedGSpace.mk G _ toB mAct cAct fun g ↦
    Subtype.ext <| ContinuousMap.ext fun v ↦
      (BasedMap.map_apply ⟨(g • ·), continuous_const_smul g⟩ (X.smul_basepoint g) _ v).trans
        (X.smul_basepoint g)

/-- Pointwise evaluation of the `G`-action on `basedLoopN m X`. -/
@[simp]
theorem basedLoopN_smul_apply {m : ℕ} {X : BasedGSpace.{u, w} G} (g : G)
    (f : (X.basedLoopN m).toBased.carrier) (v : OnePoint (EuclideanSpace ℝ (Fin m))) :
    (g • f).1 v = g • f.1 v :=
  BasedMap.map_apply ⟨(g • ·), continuous_const_smul g⟩ (X.smul_basepoint g) f v

/-- Induced `G`-equivariant map `basedLoopN m X ⟶ basedLoopN m Y`. -/
@[expose] def Hom.basedLoopN {X Y : BasedGSpace.{u, w} G} (m : ℕ) (f : Hom X Y) :
    Hom (X.basedLoopN m) (Y.basedLoopN m) where
  toBasedHom :=
    { toContinuousMap :=
        ⟨BasedMap.map f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint,
          BasedMap.continuous_map _ _⟩
      map_basepoint := Subtype.ext <| ContinuousMap.ext fun _ ↦
        (BasedMap.map_apply f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint _ _).trans
          f.toBasedHom.map_basepoint }
  map_smul g (γ : (X.basedLoopN m).toBased.carrier) :=
    Subtype.ext <| ContinuousMap.ext fun v ↦ by
      rw [basedLoopN_smul_apply]
      have hL : (BasedMap.map f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint
            (g • γ)).1 v =
          f.toBasedHom.toContinuousMap ((g • γ).1 v) :=
        BasedMap.map_apply f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint (g • γ) v
      have hR : (BasedMap.map f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint γ).1 v =
          f.toBasedHom.toContinuousMap (γ.1 v) :=
        BasedMap.map_apply f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint γ v
      change (BasedMap.map f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint
          (g • γ)).1 v =
        g • (BasedMap.map f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint γ).1 v
      rw [hL, hR, basedLoopN_smul_apply]
      exact f.map_smul g (γ.1 v)

private lemma Hom.basedLoopN_id (m : ℕ) (X : BasedGSpace.{u, w} G) :
    (Hom.basedLoopN m (𝟙 X) : X.basedLoopN m ⟶ X.basedLoopN m) = 𝟙 (X.basedLoopN m) := by
  refine Hom.ext <| BasedTopologicalSpace.Hom.ext <|
    ContinuousMap.ext fun φ ↦ Subtype.ext <| ContinuousMap.ext fun v ↦ ?_
  let φ₀ : BasedMap (OnePoint (EuclideanSpace ℝ (Fin m))) X.toBased.carrier
      ∞ X.toBased.basepoint := φ
  change (BasedMap.map (BasedTopologicalSpace.Hom.id X.toBased).toContinuousMap
      (BasedTopologicalSpace.Hom.id X.toBased).map_basepoint φ₀).1 v =
    ((BasedTopologicalSpace.Hom.id (X.basedLoopN m).toBased).toContinuousMap φ).1 v
  rw [BasedMap.map_apply, BasedTopologicalSpace.Hom.toContinuousMap_id,
    BasedTopologicalSpace.Hom.toContinuousMap_id]; rfl

private lemma Hom.basedLoopN_comp (m : ℕ) {X Y Z : BasedGSpace.{u, w} G} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (Hom.basedLoopN m (f ≫ g) : X.basedLoopN m ⟶ Z.basedLoopN m) =
      @CategoryStruct.comp _ instCategory.toCategoryStruct
        (X.basedLoopN m) (Y.basedLoopN m) (Z.basedLoopN m)
        (Hom.basedLoopN m f) (Hom.basedLoopN m g) := by
  refine Hom.ext <| BasedTopologicalSpace.Hom.ext <|
    ContinuousMap.ext fun φ ↦ Subtype.ext <| ContinuousMap.ext fun v ↦ ?_
  let φ₀ : BasedMap (OnePoint (EuclideanSpace ℝ (Fin m))) X.toBased.carrier
      ∞ X.toBased.basepoint := φ
  have hL : (BasedMap.map (g.toBasedHom.comp f.toBasedHom).toContinuousMap
        (g.toBasedHom.comp f.toBasedHom).map_basepoint φ₀).1 v =
      g.toBasedHom.toContinuousMap (f.toBasedHom.toContinuousMap (φ₀.1 v)) := by
    rw [BasedMap.map_apply, BasedTopologicalSpace.Hom.toContinuousMap_comp,
      ContinuousMap.comp_apply]
  have hR : (((Hom.basedLoopN m g).toBasedHom.comp
        (Hom.basedLoopN m f).toBasedHom).toContinuousMap φ).1 v =
      g.toBasedHom.toContinuousMap (f.toBasedHom.toContinuousMap (φ₀.1 v)) := by
    rw [BasedTopologicalSpace.Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    change (BasedMap.map g.toBasedHom.toContinuousMap g.toBasedHom.map_basepoint
      (BasedMap.map f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint φ₀)).1 v = _
    rw [BasedMap.map_apply, BasedMap.map_apply]
  exact hL.trans hR.symm

private noncomputable def euclideanOneHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ (Fin 1 → ℝ) where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).continuous
  continuous_invFun := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuous

private noncomputable def onePointEuclideanOneEquivSphereOne :
    OnePoint (EuclideanSpace ℝ (Fin 1)) ≃ₜ
      (BasedTopologicalSpace.pointedSphere 1).carrier :=
  (Homeomorph.onePointCongr euclideanOneHomeomorph).trans
    (TauCeti.onePointHomeomorphSphere 1 (BasedTopologicalSpace.pointedSphere 1).basepoint)

private lemma onePointEuclideanOneEquivSphereOne_infty :
    onePointEuclideanOneEquivSphereOne (∞ : OnePoint (EuclideanSpace ℝ (Fin 1))) =
      (BasedTopologicalSpace.pointedSphere 1).basepoint :=
  TauCeti.onePointHomeomorphSphere_infty 1 (BasedTopologicalSpace.pointedSphere 1).basepoint

private lemma onePointEuclideanOneEquivSphereOne_symm_basepoint :
    onePointEuclideanOneEquivSphereOne.symm
        (BasedTopologicalSpace.pointedSphere 1).basepoint = ∞ :=
  onePointEuclideanOneEquivSphereOne.symm_apply_eq.mpr
    onePointEuclideanOneEquivSphereOne_infty.symm

private noncomputable def onePointToSphereOneMap :
    C(OnePoint (EuclideanSpace ℝ (Fin 1)), (BasedTopologicalSpace.pointedSphere 1).carrier) :=
  ⟨onePointEuclideanOneEquivSphereOne, onePointEuclideanOneEquivSphereOne.continuous⟩

private noncomputable def sphereOneToOnePointMap :
    C((BasedTopologicalSpace.pointedSphere 1).carrier, OnePoint (EuclideanSpace ℝ (Fin 1))) :=
  ⟨onePointEuclideanOneEquivSphereOne.symm, onePointEuclideanOneEquivSphereOne.symm.continuous⟩

/-- Canonical `G`-equivariant isomorphism `basedLoopN 1 X ≅ X.loopSpace` identifying based maps
out of `OnePoint (ℝ^1)` with based loops `Path x₀ x₀`. -/
noncomputable def basedLoopOneIsoLoopSpace (X : BasedGSpace.{u, w} G) :
    X.basedLoopN 1 ≅ X.loopSpace :=
  let s₀ := (BasedTopologicalSpace.pointedSphere 1).basepoint
  let e := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 1 X.toBased s₀
  let homB : X.basedLoopN 1 ⟶ X.loopSpace :=
    { toBasedHom :=
        { toContinuousMap :=
            ⟨fun φ ↦ e ⟨φ.1.comp sphereOneToOnePointMap, by
                change φ.1 (onePointEuclideanOneEquivSphereOne.symm s₀) = X.toBased.basepoint
                rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]; exact φ.2⟩,
              e.continuous.comp (Continuous.subtype_mk
                ((ContinuousMap.continuous_precomp sphereOneToOnePointMap).comp
                  continuous_subtype_val) fun φ ↦ by
                  change φ.1 (onePointEuclideanOneEquivSphereOne.symm s₀) = X.toBased.basepoint
                  rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]; exact φ.2)⟩
          map_basepoint :=
            BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_const 1 X.toBased s₀ }
      map_smul g φ := by
        let φ' : BasedMap (BasedTopologicalSpace.pointedSphere 1).carrier X.toBased.carrier
            s₀ X.toBased.basepoint :=
          ⟨φ.1.comp sphereOneToOnePointMap, by
            change φ.1 (onePointEuclideanOneEquivSphereOne.symm s₀) = X.toBased.basepoint
            rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]; exact φ.2⟩
        let gm : BasedTopologicalSpace.Hom X.toBased X.toBased :=
          ⟨⟨(g • ·), continuous_const_smul g⟩, X.smul_basepoint g⟩
        have hmap : (⟨(g • φ).1.comp sphereOneToOnePointMap, by
              change (g • φ).1 (onePointEuclideanOneEquivSphereOne.symm s₀) = X.toBased.basepoint
              rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]; exact (g • φ).2⟩ :
              BasedMap _ _ s₀ X.toBased.basepoint) =
            BasedMap.map gm.toContinuousMap gm.map_basepoint φ' := by
          apply Subtype.ext; apply ContinuousMap.ext; intro s
          change (g • φ).1 (onePointEuclideanOneEquivSphereOne.symm s) =
            (BasedMap.map gm.toContinuousMap gm.map_basepoint φ').1 s
          rw [basedLoopN_smul_apply, BasedMap.map_apply]; rfl
        have hiter : gm.iteratedLoopSpace 1 = gm.loopSpace :=
          (BasedTopologicalSpace.Hom.iteratedLoopSpace_succ gm 0).trans
            (BasedTopologicalSpace.Hom.iteratedLoopSpace_zero gm.loopSpace)
        have hnat := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_map
          1 gm s₀ φ'
        exact (congrArg e hmap).trans (hnat.trans (by
          rw [hiter]
          exact Path.ext <| funext fun t ↦
            BasedTopologicalSpace.Hom.loopSpace_apply' gm (e φ') t)) }
  let invB : X.loopSpace ⟶ X.basedLoopN 1 :=
    { toBasedHom :=
        { toContinuousMap :=
            ⟨fun γ ↦ ⟨(e.symm γ).1.comp onePointToSphereOneMap, by
                change (e.symm γ).1 (onePointEuclideanOneEquivSphereOne ∞) = X.toBased.basepoint
                rw [onePointEuclideanOneEquivSphereOne_infty]; exact (e.symm γ).2⟩,
              Continuous.subtype_mk ((ContinuousMap.continuous_precomp onePointToSphereOneMap).comp
                ((@continuous_subtype_val C((BasedTopologicalSpace.pointedSphere 1).carrier,
                  X.toBased.carrier) _ _).comp e.symm.continuous)) fun γ ↦ by
                  change (e.symm γ).1 (onePointEuclideanOneEquivSphereOne ∞) = X.toBased.basepoint
                  rw [onePointEuclideanOneEquivSphereOne_infty]; exact (e.symm γ).2⟩
          map_basepoint := by
            apply Subtype.ext; apply ContinuousMap.ext; intro z
            have hconst : e.symm (X.toBased.iteratedLoopSpace 1).basepoint =
                ⟨ContinuousMap.const _ X.toBased.basepoint, ContinuousMap.const_apply _ _⟩ :=
              e.symm_apply_eq.mpr
                (BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_const
                  1 X.toBased s₀).symm
            change ((e.symm (X.toBased.iteratedLoopSpace 1).basepoint).1
              (onePointEuclideanOneEquivSphereOne z)) = X.toBased.basepoint
            rw [hconst]; rfl }
      map_smul g γ := by
        let gm : BasedTopologicalSpace.Hom X.toBased X.toBased :=
          ⟨⟨(g • ·), continuous_const_smul g⟩, X.smul_basepoint g⟩
        have hiter : gm.iteratedLoopSpace 1 = gm.loopSpace :=
          (BasedTopologicalSpace.Hom.iteratedLoopSpace_succ gm 0).trans
            (BasedTopologicalSpace.Hom.iteratedLoopSpace_zero gm.loopSpace)
        have hgLoop : gm.loopSpace γ = smulLoop X g γ :=
          Path.ext <| funext fun t ↦ BasedTopologicalSpace.Hom.loopSpace_apply' gm γ t
        have hnat := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_map
          1 gm s₀ (e.symm γ)
        have happly : gm.iteratedLoopSpace 1 (e (e.symm γ)) = gm.iteratedLoopSpace 1 γ :=
          congrArg (gm.iteratedLoopSpace 1) (e.apply_symm_apply γ)
        have hinv : e.symm (gm.iteratedLoopSpace 1 γ) =
            BasedMap.map gm.toContinuousMap gm.map_basepoint (e.symm γ) :=
          e.symm_apply_eq.mpr (happly.symm.trans hnat.symm)
        have hgg : smulLoop X g γ = gm.iteratedLoopSpace 1 γ :=
          hgLoop.symm.trans (congrArg (fun ψ ↦ ψ γ) hiter.symm)
        apply Subtype.ext; apply ContinuousMap.ext; intro z
        rw [basedLoopN_smul_apply]
        change (e.symm (smulLoop X g γ)).1 (onePointEuclideanOneEquivSphereOne z) =
          g • (e.symm γ).1 (onePointEuclideanOneEquivSphereOne z)
        rw [hgg, hinv]
        exact BasedMap.map_apply gm.toContinuousMap gm.map_basepoint (e.symm γ)
          (onePointEuclideanOneEquivSphereOne z) }
  { hom := homB
    inv := invB
    hom_inv_id := Hom.ext <| BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun φ ↦ by
      have hL : ((homB ≫ invB : X.basedLoopN 1 ⟶ X.basedLoopN 1)).toBasedHom.toContinuousMap φ =
          invB.toBasedHom.toContinuousMap (homB.toBasedHom.toContinuousMap φ) :=
        congrArg (fun k : C(_, _) ↦ k φ)
          (BasedTopologicalSpace.Hom.toContinuousMap_comp invB.toBasedHom homB.toBasedHom)
      have hR : ((𝟙 (X.basedLoopN 1) : Hom _ _)).toBasedHom.toContinuousMap φ = φ :=
        congrArg (fun k : C(_, _) ↦ k φ) (BasedTopologicalSpace.Hom.toContinuousMap_id _)
      refine hL.trans (Subtype.ext <| ContinuousMap.ext fun z ↦ ?_) |>.trans hR.symm
      change ((e.symm (e _)).1 (onePointEuclideanOneEquivSphereOne z)) = φ.1 z
      rw [e.symm_apply_apply]
      exact congrArg φ.1 (onePointEuclideanOneEquivSphereOne.symm_apply_apply z)
    inv_hom_id := Hom.ext <| BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun γ ↦ by
      have hL : ((invB ≫ homB : X.loopSpace ⟶ X.loopSpace)).toBasedHom.toContinuousMap γ =
          homB.toBasedHom.toContinuousMap (invB.toBasedHom.toContinuousMap γ) :=
        congrArg (fun k : C(_, _) ↦ k γ)
          (BasedTopologicalSpace.Hom.toContinuousMap_comp homB.toBasedHom invB.toBasedHom)
      have hR : ((𝟙 X.loopSpace : Hom _ _)).toBasedHom.toContinuousMap γ = γ :=
        congrArg (fun k : C(_, _) ↦ k γ) (BasedTopologicalSpace.Hom.toContinuousMap_id _)
      refine hL.trans ((congrArg e ?_).trans (e.apply_symm_apply γ)) |>.trans hR.symm
      apply Subtype.ext; apply ContinuousMap.ext; intro w
      exact congrArg (e.symm γ).1 (onePointEuclideanOneEquivSphereOne.apply_symm_apply w) }

/-- Naturality of `basedLoopOneIsoLoopSpace` with respect to pointed `G`-equivariant maps. -/
theorem basedLoopOneIsoLoopSpace_naturality {X Y : BasedGSpace.{u, w} G} (f : Hom X Y) :
    (basedLoopOneIsoLoopSpace X).hom ≫ Hom.loopSpace f =
      Hom.basedLoopN 1 f ≫ (basedLoopOneIsoLoopSpace Y).hom := by
  refine BasedGSpace.Hom.ext <| BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun φ ↦ ?_
  change ((Hom.loopSpace f).toBasedHom.comp
      (basedLoopOneIsoLoopSpace X).hom.toBasedHom).toContinuousMap φ =
    ((basedLoopOneIsoLoopSpace Y).hom.toBasedHom.comp
      (Hom.basedLoopN 1 f).toBasedHom).toContinuousMap φ
  rw [BasedTopologicalSpace.Hom.toContinuousMap_comp,
    BasedTopologicalSpace.Hom.toContinuousMap_comp,
    ContinuousMap.comp_apply, ContinuousMap.comp_apply]
  let s₀ := (BasedTopologicalSpace.pointedSphere 1).basepoint
  let eX := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 1 X.toBased s₀
  let eY := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 1 Y.toBased s₀
  let φ' : BasedMap (BasedTopologicalSpace.pointedSphere 1).carrier X.toBased.carrier
      s₀ X.toBased.basepoint :=
    ⟨φ.1.comp sphereOneToOnePointMap, by
      change φ.1 (onePointEuclideanOneEquivSphereOne.symm s₀) = X.toBased.basepoint
      rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]; exact φ.2⟩
  let φ'' : BasedMap (BasedTopologicalSpace.pointedSphere 1).carrier Y.toBased.carrier
      s₀ Y.toBased.basepoint :=
    ⟨((Hom.basedLoopN 1 f).toBasedHom.toContinuousMap φ).1.comp sphereOneToOnePointMap, by
      change ((Hom.basedLoopN 1 f).toBasedHom.toContinuousMap φ).1
        (onePointEuclideanOneEquivSphereOne.symm s₀) = Y.toBased.basepoint
      rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]
      exact ((Hom.basedLoopN 1 f).toBasedHom.toContinuousMap φ).2⟩
  have hmap : φ'' = BasedMap.map f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint φ' := by
    apply Subtype.ext; apply ContinuousMap.ext; intro s
    have h1 := BasedMap.map_apply f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint φ
      (onePointEuclideanOneEquivSphereOne.symm s)
    have h2 := BasedMap.map_apply f.toBasedHom.toContinuousMap f.toBasedHom.map_basepoint φ' s
    exact h1.trans h2.symm
  have hiter : f.toBasedHom.iteratedLoopSpace 1 = f.toBasedHom.loopSpace :=
    (BasedTopologicalSpace.Hom.iteratedLoopSpace_succ f.toBasedHom 0).trans
      (BasedTopologicalSpace.Hom.iteratedLoopSpace_zero f.toBasedHom.loopSpace)
  have hnat := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_map
    1 f.toBasedHom s₀ φ'
  have hlhs : (Hom.loopSpace f).toBasedHom.toContinuousMap
      ((basedLoopOneIsoLoopSpace X).hom.toBasedHom.toContinuousMap φ) =
      f.toBasedHom.iteratedLoopSpace 1 (eX φ') := by
    have hloop : (Hom.loopSpace f).toBasedHom.toContinuousMap
        ((basedLoopOneIsoLoopSpace X).hom.toBasedHom.toContinuousMap φ) =
        f.toBasedHom.loopSpace (eX φ') := by
      dsimp only [basedLoopOneIsoLoopSpace, Hom.loopSpace]
      exact congrArg f.toBasedHom.loopSpace (congrArg eX (Subtype.ext rfl))
    exact hloop.trans (congrArg (fun ψ ↦ ψ (eX φ')) hiter.symm)
  have hrhs : (basedLoopOneIsoLoopSpace Y).hom.toBasedHom.toContinuousMap
      ((Hom.basedLoopN 1 f).toBasedHom.toContinuousMap φ) = eY φ'' := by
    dsimp only [basedLoopOneIsoLoopSpace]; exact congrArg eY (Subtype.ext rfl)
  exact hlhs.trans (hnat.symm.trans (congrArg eY hmap.symm)) |>.trans hrhs.symm

/-- Representation loop space `Ω^W X = Map_*(S^W, X)` with conjugation `G`-action
`(g • f)(z) = g • f(W(g⁻¹) z)`. -/
@[expose] noncomputable def repLoopSpace (W : OrthogonalRep G)
    (X : BasedGSpace.{u, w} G) : BasedGSpace.{u, w} G :=
  let toB : BasedTopologicalSpace.{w} :=
    { carrier := BasedMap (OnePoint (EuclideanSpace ℝ (Fin W.dim))) X.toBased.carrier
        ∞ X.toBased.basepoint
      basepoint := ⟨ContinuousMap.const _ X.toBased.basepoint, ContinuousMap.const_apply _ _⟩ }
  let gInvMap : G → C(OnePoint (EuclideanSpace ℝ (Fin W.dim)),
      OnePoint (EuclideanSpace ℝ (Fin W.dim))) := fun g ↦
    ⟨Homeomorph.onePointCongr (W.ρ g⁻¹).toHomeomorph, (Homeomorph.onePointCongr _).continuous⟩
  let smulFn : G → toB.carrier → toB.carrier := fun g f ↦
    ⟨⟨fun z ↦ g • f.1 (gInvMap g z),
        (continuous_const_smul g).comp (f.1.continuous.comp (gInvMap g).continuous)⟩,
      by simp [gInvMap, Homeomorph.onePointCongr_apply, f.2]⟩
  let mAct : MulAction G toB.carrier :=
    { smul := smulFn
      one_smul f := Subtype.ext <| ContinuousMap.ext fun z ↦ by
        change (1 : G) • f.1 (Homeomorph.onePointCongr (W.ρ (1⁻¹ : G)).toHomeomorph z) = f.1 z
        simp [Homeomorph.onePointCongr_apply, one_smul]
      mul_smul g₁ g₂ f := Subtype.ext <| ContinuousMap.ext fun z ↦ by
        change (g₁ * g₂) • f.1 (Homeomorph.onePointCongr (W.ρ (g₁ * g₂)⁻¹).toHomeomorph z) =
          g₁ • (g₂ • f.1 (Homeomorph.onePointCongr (W.ρ g₂⁻¹).toHomeomorph
            (Homeomorph.onePointCongr (W.ρ g₁⁻¹).toHomeomorph z)))
        simp only [Homeomorph.onePointCongr_apply, LinearIsometryEquiv.coe_toHomeomorph]
        have hcomp : OnePoint.map (W.ρ (g₁ * g₂)⁻¹) z =
            OnePoint.map (W.ρ g₂⁻¹) (OnePoint.map (W.ρ g₁⁻¹) z) := by
          rw [mul_inv_rev, map_mul]
          change OnePoint.map ((W.ρ g₂⁻¹) ∘ (W.ρ g₁⁻¹)) z = _
          rw [OnePoint.map_comp]; rfl
        rw [hcomp, mul_smul] }
  let cAct : @ContinuousConstSMul G toB.carrier _ mAct.toSMul :=
    @ContinuousConstSMul.mk G toB.carrier _ mAct.toSMul fun g ↦ continuous_induced_rng.2
      (((ContinuousMap.continuous_postcomp ⟨(g • ·), continuous_const_smul g⟩).comp
        (ContinuousMap.continuous_precomp (gInvMap g))).comp continuous_subtype_val)
  @BasedGSpace.mk G _ toB mAct cAct fun g ↦
    Subtype.ext <| ContinuousMap.ext fun _ ↦ X.smul_basepoint g

/-- Pointwise evaluation of the conjugation `G`-action on `repLoopSpace W X`. -/
@[simp]
theorem repLoopSpace_smul_apply (W : OrthogonalRep G)
    (X : BasedGSpace.{u, w} G) (g : G) (f : (repLoopSpace W X).toBased.carrier)
    (z : OnePoint (EuclideanSpace ℝ (Fin W.dim))) :
    (g • f).1 z = g • f.1 (OnePoint.map (W.ρ g⁻¹) z) := by
  change g • f.1 (Homeomorph.onePointCongr (W.ρ g⁻¹).toHomeomorph z) = _
  rw [Homeomorph.onePointCongr_apply]; rfl

end BasedGSpace

/-! ### 2. Genuine `G`-Equivariant Orthogonal Spectra and `RO(G)` Delooping -/

/-- A **genuine `G`-equivariant orthogonal spectrum** consists of pointed `G`-spaces `level n`
equipped with jointly continuous commuting `O(n)`-automorphism actions and `(G × O(n) × O(m))`-
equivariant iterated adjoint structure maps `E_n ⟶ Map_*(S^m, E_{n+m})` satisfying unitality and
associativity. -/
structure EquivariantOrthogonalSpectrum (G : Type u) [Group G] where
  /-- Level-`n` pointed `G`-space. -/
  level : ℕ → BasedGSpace.{u, w} G
  /-- Commuting orthogonal `O(n)`-action on `level n` by `G`-equivariant pointed automorphisms. -/
  orthAct : ∀ n : ℕ, ↥(Matrix.orthogonalGroup (Fin n) ℝ) →* Aut (level n)
  /-- Joint continuity of the `O(n)`-action on `level n`. -/
  continuous_orthAct : ∀ n : ℕ, Continuous (fun p :
      ↥(Matrix.orthogonalGroup (Fin n) ℝ) × (level n).toBased.carrier ↦
    ((orthAct n p.1).asIso.hom : level n ⟶ level n).toBasedHom p.2)
  /-- `G`-equivariant iterated adjoint structure morphism `E_n ⟶ Map_*(S^m, E_{n+m})`. -/
  iteratedAdjointMap : ∀ n m : ℕ, level n ⟶ BasedGSpace.basedLoopN m (level (n + m))
  /-- Unitality at `m = 0`: evaluating `iteratedAdjointMap n 0 x` at `0 ∈ S^0` gives `x`. -/
  iteratedAdjointMap_unit : ∀ (n : ℕ) (x : (level n).toBased.carrier),
    ((iteratedAdjointMap n 0).toBasedHom x).1 (OnePoint.some 0) = x
  /-- `(O(n) × O(m))`-equivariance of `iteratedAdjointMap n m`. -/
  iteratedAdjointMap_orth : ∀ (n m : ℕ)
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ)) (B : ↥(Matrix.orthogonalGroup (Fin m) ℝ))
    (x : (level n).toBased.carrier) (v : OnePoint (EuclideanSpace ℝ (Fin m))),
    ((iteratedAdjointMap n m).toBasedHom ((orthAct n A).asIso.hom.toBasedHom x)).1
        (OnePoint.map (orthGroupToLinearIsometryEquiv B) v) =
      (orthAct (n + m) (orthBlockDiag A B)).asIso.hom.toBasedHom
        (((iteratedAdjointMap n m).toBasedHom x).1 v)
  /-- Associativity of iterated adjoint structure maps with `smashOnePoint`. -/
  iteratedAdjointMap_assoc : ∀ (n m₁ m₂ : ℕ) (x : (level n).toBased.carrier)
    (v₁ : OnePoint (EuclideanSpace ℝ (Fin m₁))) (v₂ : OnePoint (EuclideanSpace ℝ (Fin m₂))),
    cast (congrArg (fun k ↦ (level k).toBased.carrier) (Nat.add_assoc n m₁ m₂))
      (((iteratedAdjointMap (n + m₁) m₂).toBasedHom
        (((iteratedAdjointMap n m₁).toBasedHom x).1 v₁)).1 v₂) =
      ((iteratedAdjointMap n (m₁ + m₂)).toBasedHom x).1 (smashOnePoint v₁ v₂)

namespace EquivariantOrthogonalSpectrum

section General

variable {G : Type u} [Group G]

/-- Derived `G`-equivariant adjoint structure map `E_n ⟶ Ω(E_{n+1})`. -/
@[expose] noncomputable def adjointStructureMap
    (E : EquivariantOrthogonalSpectrum.{u, w} G) (n : ℕ) :
    E.level n ⟶ (E.level (n + 1)).loopSpace :=
  E.iteratedAdjointMap n 1 ≫ (BasedGSpace.basedLoopOneIsoLoopSpace (E.level (n + 1))).hom

/-- Morphism of `G`-equivariant orthogonal spectra: levelwise pointed `G`-equivariant maps
intertwining both the `O(n)`-actions and the iterated adjoint structure maps. -/
@[ext]
structure Hom (E F : EquivariantOrthogonalSpectrum.{u, w} G) where
  /-- Level-`n` pointed `G`-equivariant map. -/
  app : ∀ n : ℕ, E.level n ⟶ F.level n
  /-- Equivariance with respect to the orthogonal `O(n)`-action. -/
  comm_orth : ∀ (n : ℕ) (γ : ↥(Matrix.orthogonalGroup (Fin n) ℝ)),
    (E.orthAct n γ).asIso.hom ≫ app n = app n ≫ (F.orthAct n γ).asIso.hom
  /-- Compatibility with iterated adjoint structure maps. -/
  comm_iteratedAdjoint : ∀ n m : ℕ,
    E.iteratedAdjointMap n m ≫ BasedGSpace.Hom.basedLoopN m (app (n + m)) =
      app n ≫ F.iteratedAdjointMap n m

/-- Derived compatibility of `Hom` with the degree-`1` adjoint structure maps. -/
theorem Hom.comm_adjoint {E F : EquivariantOrthogonalSpectrum.{u, w} G} (f : Hom E F) (n : ℕ) :
    E.adjointStructureMap n ≫ BasedGSpace.Hom.loopSpace (f.app (n + 1)) =
      f.app n ≫ F.adjointStructureMap n := by
  dsimp only [adjointStructureMap]
  rw [Category.assoc, BasedGSpace.basedLoopOneIsoLoopSpace_naturality (f.app (n + 1)),
    ← Category.assoc, f.comm_iteratedAdjoint n 1, Category.assoc]

/-- Category structure on `EquivariantOrthogonalSpectrum G`. -/
instance instCategory : Category (EquivariantOrthogonalSpectrum.{u, w} G) where
  Hom := Hom
  id E :=
    { app := fun n ↦ 𝟙 (E.level n)
      comm_orth := fun _ _ ↦ by simp
      comm_iteratedAdjoint := fun n m ↦ by
        rw [BasedGSpace.Hom.basedLoopN_id, Category.comp_id, Category.id_comp] }
  comp {X Y Z} f g :=
    { app := fun n ↦ f.app n ≫ g.app n
      comm_orth := fun n γ ↦ by
        rw [← Category.assoc, f.comm_orth n γ, Category.assoc, g.comm_orth n γ, Category.assoc]
      comm_iteratedAdjoint := fun n m ↦ by
        rw [BasedGSpace.Hom.basedLoopN_comp, ← Category.assoc, f.comm_iteratedAdjoint n m,
          Category.assoc, g.comm_iteratedAdjoint n m, Category.assoc] }
  id_comp f := Hom.ext <| funext fun n ↦ Category.id_comp (f.app n)
  comp_id f := Hom.ext <| funext fun n ↦ Category.comp_id (f.app n)
  assoc f g h := Hom.ext <| funext fun n ↦ Category.assoc (f.app n) (g.app n) (h.app n)

/-- Twisted evaluation `E(V)` of a `G`-equivariant orthogonal spectrum `E` at an orthogonal
`G`-representation `V`, with `G`-action `g •_V x = orthAct V(g) (g • x)`. -/
@[expose] noncomputable def eval (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (V : OrthogonalRep G) : BasedGSpace.{u, w} G :=
  let smul0 : G → (E.level V.dim).toBased.carrier → (E.level V.dim).toBased.carrier :=
    fun g x ↦ ((E.orthAct V.dim (V.toOrthogonalGroup g)).asIso.hom).toBasedHom (g • x)
  let mAct : MulAction G (E.level V.dim).toBased.carrier :=
    { smul := smul0
      one_smul x := by
        change ((E.orthAct V.dim (V.toOrthogonalGroup 1)).asIso.hom).toBasedHom ((1 : G) • x) = x
        rw [map_one, map_one, one_smul]
        change (BasedTopologicalSpace.Hom.id (E.level V.dim).toBased) x = x
        exact BasedTopologicalSpace.Hom.id_apply x
      mul_smul g₁ g₂ x := by
        change ((E.orthAct V.dim (V.toOrthogonalGroup (g₁ * g₂))).asIso.hom).toBasedHom
            ((g₁ * g₂) • x) =
          ((E.orthAct V.dim (V.toOrthogonalGroup g₁)).asIso.hom).toBasedHom
            (g₁ • ((E.orthAct V.dim (V.toOrthogonalGroup g₂)).asIso.hom).toBasedHom (g₂ • x))
        rw [map_mul, map_mul, mul_smul]
        have hcomm := ((E.orthAct V.dim (V.toOrthogonalGroup g₂)).asIso.hom).map_smul g₁ (g₂ • x)
        rw [← hcomm]
        change (((E.orthAct V.dim (V.toOrthogonalGroup g₁)).asIso.hom.toBasedHom).comp
            ((E.orthAct V.dim (V.toOrthogonalGroup g₂)).asIso.hom.toBasedHom)) (g₁ • g₂ • x) = _
        exact BasedTopologicalSpace.Hom.comp_apply _ _ (g₁ • g₂ • x) }
  let cAct : @ContinuousConstSMul G (E.level V.dim).toBased.carrier _ mAct.toSMul :=
    @ContinuousConstSMul.mk G (E.level V.dim).toBased.carrier _ mAct.toSMul
      (fun g ↦ ((E.orthAct V.dim (V.toOrthogonalGroup g)).asIso.hom.toBasedHom.toContinuousMap
        |>.continuous).comp (@continuous_const_smul G (E.level V.dim).toBased.carrier _ _
          (E.level V.dim).continuousConstSMul g))
  @BasedGSpace.mk G _ (E.level V.dim).toBased mAct cAct fun g ↦ by
    change smul0 g (E.level V.dim).toBased.basepoint = (E.level V.dim).toBased.basepoint
    dsimp only [smul0]
    rw [(E.level V.dim).smul_basepoint g]
    exact ((E.orthAct V.dim (V.toOrthogonalGroup g)).asIso.hom).toBasedHom.map_basepoint

/-- Evaluation of the twisted `G`-action on `E.eval V`. -/
@[simp]
theorem eval_smul (E : EquivariantOrthogonalSpectrum.{u, w} G) (V : OrthogonalRep G)
    (g : G) (x : (E.eval V).toBased.carrier) :
    (g • x : (E.eval V).toBased.carrier) =
      ((E.orthAct V.dim (V.toOrthogonalGroup g)).asIso.hom).toBasedHom
        (@HSMul.hSMul G (E.level V.dim).toBased.carrier (E.level V.dim).toBased.carrier
          instHSMul g x) := rfl

/-- `G`-equivariant representation-indexed adjoint structure morphism
`E(V) ⟶ Ω^W E(V ⊕ W)`. -/
@[expose] noncomputable def repAdjointStructureMap (E : EquivariantOrthogonalSpectrum.{u, w} G)
    (V W : OrthogonalRep G) :
    E.eval V ⟶ BasedGSpace.repLoopSpace W (E.eval (V.add W)) where
  toBasedHom := (E.iteratedAdjointMap V.dim W.dim).toBasedHom
  map_smul g x := by
    apply Subtype.ext; apply ContinuousMap.ext; intro z
    let z' := OnePoint.map (W.ρ g⁻¹) z
    have hz : OnePoint.map (orthGroupToLinearIsometryEquiv (W.toOrthogonalGroup g)) z' = z := by
      rw [OrthogonalRep.orthGroupToLinearIsometryEquiv_toOrthogonalGroup]
      change (OnePoint.map (W.ρ g) ∘ OnePoint.map (W.ρ g⁻¹)) z = z
      rw [← OnePoint.map_comp, show (W.ρ g ∘ W.ρ g⁻¹) = id by ext v; simp, OnePoint.map_id]; rfl
    let x₀ : (E.level V.dim).toBased.carrier := x
    have hG := congrArg (fun q : BasedMap _ _ _ _ ↦ q.1 z')
      ((E.iteratedAdjointMap V.dim W.dim).map_smul g x₀)
    have hO := E.iteratedAdjointMap_orth V.dim W.dim
      (V.toOrthogonalGroup g) (W.toOrthogonalGroup g) (g • x₀) z'
    rw [hz] at hO
    have hgAct : (E.orthAct (V.dim + W.dim)
          (orthBlockDiag (V.toOrthogonalGroup g) (W.toOrthogonalGroup g))).asIso.hom =
        (E.orthAct (V.add W).dim ((V.add W).toOrthogonalGroup g)).asIso.hom := by
      have hM : orthBlockDiag (V.toOrthogonalGroup g) (W.toOrthogonalGroup g) =
          (V.add W).toOrthogonalGroup g :=
        (orthGroupToLinearIsometryEquiv_injective
          (OrthogonalRep.toOrthogonalGroup_add_apply V W g)).symm
      change (E.orthAct (V.add W).dim
            (orthBlockDiag (V.toOrthogonalGroup g) (W.toOrthogonalGroup g))).asIso.hom =
          (E.orthAct (V.add W).dim ((V.add W).toOrthogonalGroup g)).asIso.hom
      rw [hM]
    rw [E.eval_smul, BasedGSpace.repLoopSpace_smul_apply, E.eval_smul]
    change ((E.iteratedAdjointMap V.dim W.dim).toBasedHom
        ((E.orthAct V.dim (V.toOrthogonalGroup g)).asIso.hom.toBasedHom (g • x₀))).1 z =
      ((E.orthAct (V.add W).dim ((V.add W).toOrthogonalGroup g)).asIso.hom).toBasedHom
        (g • ((E.iteratedAdjointMap V.dim W.dim).toBasedHom x₀).1 z')
    rw [hO, hgAct]; rw [BasedGSpace.basedLoopN_smul_apply] at hG
    exact congrArg ((E.orthAct (V.add W).dim ((V.add W).toOrthogonalGroup g)).asIso.hom).toBasedHom
      hG

/-- Lewis–May categorical `H`-fixed-point sequential spectrum `E^H` with levels `(E_n)^H` and
structure maps `(E_n)^H ⟶ (Ω E_{n+1})^H ≅ Ω((E_{n+1})^H)`. -/
@[expose] noncomputable def categoricalFixedSpectrum (H : Subgroup G)
    (E : EquivariantOrthogonalSpectrum.{u, w} G) : PaperLib.TopSequentialSpectrum.{w} where
  level n := (E.level n).fixedPoints H
  adjointStructureMap n :=
    BasedGSpace.fixedPointsMap H (E.adjointStructureMap n) ≫
      (BasedGSpace.loopFixedPointsIso H (E.level (n + 1))).hom

/-- Functorial Lewis–May categorical `H`-fixed-point functor
`EquivariantOrthogonalSpectrum G ⥤ PaperLib.TopSequentialSpectrum`. -/
@[expose] noncomputable def categoricalFixedSpectrumFunctor (H : Subgroup G) :
    EquivariantOrthogonalSpectrum.{u, w} G ⥤ PaperLib.TopSequentialSpectrum.{w} where
  obj := categoricalFixedSpectrum H
  map {E F} f :=
    let f' : Hom E F := f
    { app := fun n ↦ BasedGSpace.fixedPointsMap H (f'.app n)
      comm := fun n ↦ by
        have hcomm := congrArg (BasedGSpace.fixedPointsMap H) (f'.comm_adjoint n)
        rw [BasedGSpace.fixedPointsMap_comp, BasedGSpace.fixedPointsMap_comp] at hcomm
        have hnat : (BasedGSpace.loopFixedPointsIso H (E.level (n + 1))).hom ≫
            PaperLib.BasedTopologicalSpace.loopFunctor.map
              (BasedGSpace.fixedPointsMap H (f'.app (n + 1))) =
            BasedGSpace.fixedPointsMap H (BasedGSpace.Hom.loopSpace (f'.app (n + 1))) ≫
            (BasedGSpace.loopFixedPointsIso H (F.level (n + 1))).hom := by
          refine BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun γ ↦ ?_)
          refine Path.ext <| funext fun t ↦ Subtype.ext ?_
          rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.comp_eq_hom_comp,
            BasedTopologicalSpace.Hom.toContinuousMap_comp,
            BasedTopologicalSpace.Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
            ContinuousMap.comp_apply, PaperLib.BasedTopologicalSpace.loopFunctor_map]
          have hL := BasedTopologicalSpace.Hom.loopSpace_apply'
            (BasedGSpace.fixedPointsMap H (f'.app (n + 1)))
            ((BasedGSpace.loopFixedPointsIso H (E.level (n + 1))).hom.toContinuousMap γ) t
          have hR := BasedTopologicalSpace.Hom.loopSpace_apply'
            (BasedGSpace.Hom.toBasedHom (f'.app (n + 1))) γ.1 t
          exact (congrArg Subtype.val hL).trans hR.symm
        change (BasedGSpace.fixedPointsMap H (E.adjointStructureMap n) ≫
            (BasedGSpace.loopFixedPointsIso H (E.level (n + 1))).hom) ≫
            PaperLib.BasedTopologicalSpace.loopFunctor.map
              (BasedGSpace.fixedPointsMap H (f'.app (n + 1))) =
          BasedGSpace.fixedPointsMap H (f'.app n) ≫
            BasedGSpace.fixedPointsMap H (F.adjointStructureMap n) ≫
            (BasedGSpace.loopFixedPointsIso H (F.level (n + 1))).hom
        rw [Category.assoc, hnat, ← Category.assoc, hcomm, Category.assoc] }
  map_id E :=
    PaperLib.TopSequentialSpectrum.hom_ext fun n ↦ BasedGSpace.fixedPointsMap_id H (E.level n)
  map_comp {E F K} f g := PaperLib.TopSequentialSpectrum.hom_ext fun n ↦
    BasedGSpace.fixedPointsMap_comp H (f.app n) (g.app n)

/-- A `G`-equivariant orthogonal spectrum `E` is a **genuine `G`-`Ω`-spectrum** if it satisfies
`RO(G)`-delooping at all finite-dimensional orthogonal `G`-representations `V, W`: for every
subgroup `H ≤ G`, the fixed-point map `E(V)^H ⟶ (Ω^W E(V ⊕ W))^H` is a weak homotopy
equivalence. -/
class IsGenuineOmegaSpectrum (E : EquivariantOrthogonalSpectrum.{u, w} G) : Prop where
  /-- Representation-indexed fixed-point weak homotopy equivalence at all `H ≤ G` and `V, W`. -/
  isWeakHomotopyEquivalence_repFixed : ∀ (H : Subgroup G) (V W : OrthogonalRep G),
    (BasedGSpace.fixedPointsMap H
      (E.repAdjointStructureMap V W)).toContinuousMap.IsWeakHomotopyEquivalence

/-- Characterization of `IsGenuineOmegaSpectrum`. -/
theorem isGenuineOmegaSpectrum_iff (E : EquivariantOrthogonalSpectrum.{u, w} G) :
    E.IsGenuineOmegaSpectrum ↔ ∀ (H : Subgroup G) (V W : OrthogonalRep G),
      (BasedGSpace.fixedPointsMap H
        (E.repAdjointStructureMap V W)).toContinuousMap.IsWeakHomotopyEquivalence :=
  ⟨fun h ↦ h.isWeakHomotopyEquivalence_repFixed, fun h ↦ ⟨h⟩⟩

/-- For every genuine `G`-`Ω`-spectrum `E` and subgroup `H ≤ G`, the categorical fixed-point
spectrum `E^H` is an `Ω`-spectrum in `PaperLib.TopSequentialSpectrum`. -/
instance isOmegaSpectrum_categoricalFixedSpectrum (E : EquivariantOrthogonalSpectrum.{u, w} G)
    [E.IsGenuineOmegaSpectrum] (H : Subgroup G) :
    (E.categoricalFixedSpectrum H).IsOmegaSpectrum where
  isWeakHomotopyEquivalence_adjointStructureMap n := by
    let V := OrthogonalRep.trivial G n
    let W := OrthogonalRep.trivial G 1
    let htriv : ∀ h : H, (V.add W).toOrthogonalGroup h.1 = 1 := fun h ↦ by
      have hlin := OrthogonalRep.toOrthogonalGroup_add_apply V W h.1
      rw [show orthBlockDiag (V.toOrthogonalGroup h.1) (W.toOrthogonalGroup h.1) = 1 by
        simp [V, W]] at hlin
      exact orthGroupToLinearIsometryEquiv_injective hlin
    have hidV : ((1 : Aut (E.level V.dim)).asIso.hom).toBasedHom =
        BasedTopologicalSpace.Hom.id _ := rfl
    have hidVW : ((1 : Aut (E.level (V.add W).dim)).asIso.hom).toBasedHom =
        BasedTopologicalSpace.Hom.id _ := rfl
    let hV : ((E.level n).fixedPoints H).carrier ≃ₜ ((E.eval V).fixedPoints H).carrier :=
      { toFun := fun x ↦ ⟨x.1, fun h ↦ by
          let y : (E.eval V).toBased.carrier := x.1
          change h • y = y
          rw [Subgroup.smul_def, E.eval_smul, OrthogonalRep.toOrthogonalGroup_trivial, map_one,
            hidV, BasedTopologicalSpace.Hom.id_apply]
          exact x.2 h⟩
        invFun := fun x ↦ ⟨x.1, fun h ↦ by
          have hx := x.2 h
          rwa [Subgroup.smul_def, E.eval_smul, OrthogonalRep.toOrthogonalGroup_trivial, map_one,
            hidV, BasedTopologicalSpace.Hom.id_apply] at hx⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    have hsmulEq : ∀ (h : H)
        (fLoop : (BasedGSpace.basedLoopN 1 (E.level (n + 1))).toBased.carrier)
        (fRep : (BasedGSpace.repLoopSpace W (E.eval (V.add W))).toBased.carrier)
        (_ : fLoop.1 = fRep.1)
        (z : OnePoint (EuclideanSpace ℝ (Fin 1))),
        ((h : G) • fLoop).1 z = ((h : G) • fRep).1 z := by
      intro h fLoop fRep hf z
      have h1 := BasedGSpace.repLoopSpace_smul_apply W (E.eval (V.add W)) h.1 fRep z
      rw [show W.ρ (h : G)⁻¹ = 1 from rfl, LinearIsometryEquiv.coe_one, OnePoint.map_id] at h1
      have h1' : ((h : G) • fRep).1 z =
          (h : G) • (fLoop.1 z : (E.level (n + 1)).toBased.carrier) := by
        refine h1.trans ?_
        change (h : G) • (fRep.1 z : (E.eval (V.add W)).toBased.carrier) = _
        rw [E.eval_smul, htriv h, map_one, hidVW, BasedTopologicalSpace.Hom.id_apply, hf]; rfl
      have h2 : ((h : G) • fLoop).1 z =
          (h : G) • (fLoop.1 z : (E.level (n + 1)).toBased.carrier) :=
        BasedGSpace.basedLoopN_smul_apply (m := 1) (X := E.level (n + 1)) h.1 fLoop z
      exact h2.trans h1'.symm
    let hW : ((BasedGSpace.repLoopSpace W (E.eval (V.add W))).fixedPoints H).carrier ≃ₜ
        ((BasedGSpace.basedLoopN 1 (E.level (n + 1))).fixedPoints H).carrier :=
      { toFun := fun f ↦ ⟨f.1, fun h ↦ Subtype.ext <| ContinuousMap.ext fun z ↦
          (hsmulEq h f.1 f.1 rfl z).trans (congrArg (fun q : BasedMap _ _ _ _ ↦ q.1 z) (f.2 h))⟩
        invFun := fun f ↦ ⟨f.1, fun h ↦ Subtype.ext <| ContinuousMap.ext fun z ↦
          (hsmulEq h f.1 f.1 rfl z).symm.trans
            (congrArg (fun q : BasedMap _ _ _ _ ↦ q.1 z) (f.2 h))⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    let eB := BasedGSpace.fixedPointsMap H
      (BasedGSpace.basedLoopOneIsoLoopSpace (E.level (n + 1))).hom
    let eBI := BasedGSpace.fixedPointsMap H
      (BasedGSpace.basedLoopOneIsoLoopSpace (E.level (n + 1))).inv
    let hB : ((BasedGSpace.basedLoopN 1 (E.level (n + 1))).fixedPoints H).carrier ≃ₜ
        ((E.level (n + 1)).loopSpace.fixedPoints H).carrier :=
      { toFun := eB.toContinuousMap, invFun := eBI.toContinuousMap
        left_inv := fun γ ↦ by
          have hc := congrArg (fun ψ ↦ (BasedGSpace.fixedPointsMap H ψ).toContinuousMap γ)
            (BasedGSpace.basedLoopOneIsoLoopSpace (E.level (n + 1))).hom_inv_id
          rwa [BasedGSpace.fixedPointsMap_comp, BasedTopologicalSpace.comp_eq_hom_comp,
            BasedTopologicalSpace.Hom.toContinuousMap_comp, BasedGSpace.fixedPointsMap_id,
            BasedTopologicalSpace.id_eq_hom_id, BasedTopologicalSpace.Hom.toContinuousMap_id] at hc
        right_inv := fun γ ↦ by
          have hc := congrArg (fun ψ ↦ (BasedGSpace.fixedPointsMap H ψ).toContinuousMap γ)
            (BasedGSpace.basedLoopOneIsoLoopSpace (E.level (n + 1))).inv_hom_id
          rwa [BasedGSpace.fixedPointsMap_comp, BasedTopologicalSpace.comp_eq_hom_comp,
            BasedTopologicalSpace.Hom.toContinuousMap_comp, BasedGSpace.fixedPointsMap_id,
            BasedTopologicalSpace.id_eq_hom_id, BasedTopologicalSpace.Hom.toContinuousMap_id] at hc
        continuous_toFun := eB.toContinuousMap.continuous
        continuous_invFun := eBI.toContinuousMap.continuous }
    let eIso := BasedGSpace.loopFixedPointsIso H (E.level (n + 1))
    let he : ((E.level (n + 1)).loopSpace.fixedPoints H).carrier ≃ₜ
        (PaperLib.BasedTopologicalSpace.loopFunctor.obj
          ((E.level (n + 1)).fixedPoints H)).carrier :=
      { toFun := eIso.hom.toContinuousMap, invFun := eIso.inv.toContinuousMap
        left_inv := fun γ ↦ by
          have hc := congrArg (fun φ : BasedTopologicalSpace.Hom _ _ ↦ φ.toContinuousMap γ)
            eIso.hom_inv_id
          rwa [BasedTopologicalSpace.comp_eq_hom_comp,
            BasedTopologicalSpace.Hom.toContinuousMap_comp, BasedTopologicalSpace.id_eq_hom_id,
            BasedTopologicalSpace.Hom.toContinuousMap_id] at hc
        right_inv := fun γ ↦ by
          have hc := congrArg (fun φ : BasedTopologicalSpace.Hom _ _ ↦ φ.toContinuousMap γ)
            eIso.inv_hom_id
          rwa [BasedTopologicalSpace.comp_eq_hom_comp,
            BasedTopologicalSpace.Hom.toContinuousMap_comp, BasedTopologicalSpace.id_eq_hom_id,
            BasedTopologicalSpace.Hom.toContinuousMap_id] at hc
        continuous_toFun := eIso.hom.toContinuousMap.continuous
        continuous_invFun := eIso.inv.toContinuousMap.continuous }
    have hadj : ((E.categoricalFixedSpectrum H).adjointStructureMap n).toContinuousMap =
        he.toHomotopyEquiv.toFun.comp (hB.toHomotopyEquiv.toFun.comp
          (hW.toHomotopyEquiv.toFun.comp
            ((BasedGSpace.fixedPointsMap H (E.repAdjointStructureMap V W)).toContinuousMap.comp
              hV.toHomotopyEquiv.toFun))) := by
      ext x
      have h1 : ((E.categoricalFixedSpectrum H).adjointStructureMap n).toContinuousMap x =
          eIso.hom.toContinuousMap
            ((BasedGSpace.fixedPointsMap H (E.adjointStructureMap n)).toContinuousMap x) := by
        change (eIso.hom.comp
            (BasedGSpace.fixedPointsMap H (E.adjointStructureMap n))).toContinuousMap x = _
        exact congrArg (fun k : C(_, _) ↦ k x) (BasedTopologicalSpace.Hom.toContinuousMap_comp _ _)
      have h2 : (E.adjointStructureMap n).toBasedHom x.1 =
          (BasedGSpace.basedLoopOneIsoLoopSpace (E.level (n + 1))).hom.toBasedHom
            ((E.iteratedAdjointMap n 1).toBasedHom x.1) :=
        BasedTopologicalSpace.Hom.comp_apply _ _ x.1
      exact h1.trans (congrArg eIso.hom.toContinuousMap (Subtype.ext h2))
    rw [hadj]
    exact he.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
      (hB.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
        (hW.toHomotopyEquiv.isWeakHomotopyEquivalence.comp
          ((IsGenuineOmegaSpectrum.isWeakHomotopyEquivalence_repFixed H V W).comp
            hV.toHomotopyEquiv.isWeakHomotopyEquivalence)))

end General

end EquivariantOrthogonalSpectrum

/-! ### 3. Hill–Hopkins–Ravenel Regular-Slice Bounds -/

/-- **Hill–Hopkins–Ravenel regular-slice dimension** `k · |H| ∈ ℤ` of the regular representation
slice cell `G₊ ∧_H S^{k ρ_H}` for a finite group `G`. -/
@[expose] noncomputable def hhrRegularSliceDim {G : Type u} [Group G]
    (H : Subgroup G) (k : ℤ) : ℤ :=
  k * (Nat.card H : ℤ)

/-- Unfolding formula for `hhrRegularSliceDim`. -/
theorem hhrRegularSliceDim_def {G : Type u} [Group G] (H : Subgroup G) (k : ℤ) :
    hhrRegularSliceDim H k = k * (Nat.card H : ℤ) :=
  rfl

/-- For a finite group `G`, `K ≤ H`, and `0 ≤ k`, `hhrRegularSliceDim K k ≤ hhrRegularSliceDim H k`,
and `|K|` divides `|H|`. -/
theorem hhrRegularSliceDim_mono_subgroup {G : Type u} [Group G] [Finite G]
    {K H : Subgroup G} (hKH : K ≤ H) {k : ℤ} (hk : 0 ≤ k) :
    hhrRegularSliceDim K k ≤ hhrRegularSliceDim H k ∧ Nat.card K ∣ Nat.card H := by
  have hdvd : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le hKH
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hle : Nat.card K ≤ Nat.card H := Nat.le_of_dvd hpos hdvd
  rw [hhrRegularSliceDim_def, hhrRegularSliceDim_def]
  exact ⟨mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) hk, hdvd⟩

/-- Downward HHR slice propagation along a `CategoryTheory.IsSliceFiltration`: if `X` is slice
`≥ k · |H|` and `d ≤ k · |K|` with `K ≤ H` and `0 ≤ k`, then `X` is slice `≥ d`. -/
theorem isSliceGE_of_hhrRegularSliceDim {G : Type u} [Group G] [Finite G]
    {C : Type v} [Category.{w} C] [Limits.HasZeroObject C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {τ : ℤ → ObjectProperty C} [CategoryTheory.IsSliceFiltration τ]
    {K H : Subgroup G} (hKH : K ≤ H) {k d : ℤ} (hk : 0 ≤ k)
    (hd : d ≤ hhrRegularSliceDim K k) {X : C}
    (hX : CategoryTheory.IsSliceGE τ (hhrRegularSliceDim H k) X) :
    CategoryTheory.IsSliceGE τ d X :=
  hX.mono CategoryTheory.IsSliceFiltration.antitone
    (hd.trans (hhrRegularSliceDim_mono_subgroup hKH hk).1)

end PaperLib.AlgebraicTopology
