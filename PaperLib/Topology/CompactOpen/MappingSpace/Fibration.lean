module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.Homotopy.Extension.NDRPair
public import TauCeti.Topology.Homotopy.HurewiczFibration.PathPullback
public import TauCeti.Topology.MappingSpace.Evaluation
public import TauCeti.Topology.MappingSpace.Fibration

import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.CompactOpen
import TauCeti.Topology.Homotopy.Extension.HomotopyEquivRel
import TauCeti.Topology.Homotopy.HomotopyEquiv
import TauCeti.Topology.Homotopy.OpenBoxLifting

/-!
# Restriction Hurewicz Fibrations, Singleton NDR Pairs, and Fiber Homotopy Invariance

For `A ⊆ K` and `g : C(A, X)`, the relative mapping space `PaperLib.RelMap K X A g` is the fiber
over `g` of bundled restriction `PaperLib.ContinuousMap.restrictContinuousMap X A : C(K, X) →
C(A, X)` in the compact-open topology. This module establishes: (1) universal lifts, Hausdorff
closed embeddings, functorial postcomposition, fiber homeomorphisms, and singleton identification
with `TauCeti.BasedMap`; (2) explicit radial and chordal norm-cutoff singleton NDR pairs in
arbitrary real normed spaces and on their unit spheres (with uniform chord lower bound `1 / 4`);
(3) pointed evaluation Hurewicz fibrations and path fiber transport for closed cofibration
basepoints and all Euclidean spheres `S^k` (`k : ℕ`); (4) homotopy invariance of `RelMap` and
`BasedMap` under unbased target homotopy equivalences `ψ : X ≃ₕ Y`; and (5) contractibility of
`TauCeti.BasedMap B X b₀ x₀` for pointedly contractible domains `(B, b₀)`, cofibration basepoint
upgrade, and witnesses on `(I, 0)`, normed spaces, and `(Circle, 1)`.

## Main definitions

* `PaperLib.ContinuousMap.restrictContinuousMap`,
  `PaperLib.ContinuousMap.restrictFiberHomeomorphRelMap`, `PaperLib.RelMap`,
  `PaperLib.RelMap.lift`, `PaperLib.RelMap.map`, `PaperLib.RelMap.mapContinuousMap`,
  `PaperLib.RelMap.singletonHomeomorphBasedMap`,
  `PaperLib.mappingSpaceEvalFiberHomeomorphBasedMap`.
* `PaperLib.NDRPair.singletonNormed`, `PaperLib.sphereSingletonChord`,
  `PaperLib.NDRPair.singletonSphere`.
* `PaperLib.HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath`,
  `PaperLib.HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath`,
  `PaperLib.NDRPair.basedMapHomotopyEquivOfPath`, `PaperLib.basedMapSphereHomotopyEquivOfPath`,
  `PaperLib.HasHomotopyExtensionProperty.relMapHomotopyEquiv`,
  `PaperLib.NDRPair.relMapHomotopyEquiv`,
  `PaperLib.HasHomotopyExtensionProperty.basedMapHomotopyEquiv`,
  `PaperLib.NDRPair.basedMapHomotopyEquiv`, `PaperLib.basedMapSphereHomotopyEquiv`.

## Main results

* `PaperLib.RelMap.isClosedEmbedding_subtypeVal`,
  `PaperLib.hasHomotopyExtensionProperty_singleton_normed`,
  `PaperLib.one_fourth_le_norm_sphereSingletonChord`,
  `PaperLib.hasHomotopyExtensionProperty_singleton_sphere_normed`.
* `PaperLib.HasHomotopyExtensionProperty.isHurewiczFibration_restrictContinuousMap`,
  `PaperLib.NDRPair.isHurewiczFibration_mappingSpaceEval`.
* `PaperLib.BasedMap.contractibleSpace_of_id_homotopicRel_const`,
  `PaperLib.HasHomotopyExtensionProperty.id_homotopicRel_const_of_contractibleSpace`,
  `PaperLib.HasHomotopyExtensionProperty.contractibleSpace_basedMap`,
  `PaperLib.BasedMap.instContractibleSpaceUnitIntervalZero`,
  `PaperLib.BasedMap.contractibleSpace_normed`,
  `PaperLib.BasedMap.not_contractibleSpace_circle_one`.

## References

* W. Hurewicz, *On the concept of fiber space*, Proc. Natl. Acad. Sci. USA 41 (1955), 956–961,
  DOI `10.1073/pnas.41.11.956`.
* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. 78 (1963), 223–255,
  DOI `10.2307/1970341`.
* A. Strøm, *Note on cofibrations*, Math. Scand. 19 (1966), 11–14,
  DOI `10.7146/math.scand.a-10791`.
* A. Strøm, *Note on cofibrations II*, Math. Scand. 22 (1968), 130–142,
  DOI `10.7146/math.scand.a-10877`.
* G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer, 1978,
  DOI `10.1007/978-1-4612-6318-0`.
* E. H. Spanier, *Algebraic Topology*, Springer, 1981, DOI `10.1007/978-1-4684-9322-1`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
-/

public section

namespace PaperLib

open Set Topology unitInterval TauCeti
open scoped ContinuousMap

universe w u v v'

/-! ### Bundled subspace restriction and relative extension mapping spaces -/

namespace ContinuousMap

section Restrict

variable {K : Type u} [TopologicalSpace K]

/-- Subspace restriction `f ↦ f.restrict A` as a bundled continuous map `C(K, X) → C(A, X)` for the
compact-open topologies. -/
def restrictContinuousMap (X : Type v) [TopologicalSpace X] (A : Set K) : C(C(K, X), C(A, X)) :=
  ⟨fun f ↦ f.restrict A, _root_.ContinuousMap.continuous_restrict A⟩

/-- Definitional formula for `PaperLib.ContinuousMap.restrictContinuousMap`. -/
theorem restrictContinuousMap_def (X : Type v) [TopologicalSpace X] (A : Set K) :
    restrictContinuousMap X A =
      ⟨fun f ↦ f.restrict A, _root_.ContinuousMap.continuous_restrict A⟩ :=
  (rfl)

@[simp, grind =]
theorem restrictContinuousMap_apply {X : Type v} [TopologicalSpace X] (A : Set K) (f : C(K, X)) :
    restrictContinuousMap X A f = f.restrict A := (rfl)

end Restrict

end ContinuousMap

/-- The relative extension mapping space `Map_rel(K, A; X, g)`: continuous maps `f : C(K, X)` whose
restriction to `A ⊆ K` equals `g : C(A, X)`, equipped with the compact-open subspace topology. -/
abbrev RelMap (K X : Type*) [TopologicalSpace K] [TopologicalSpace X] (A : Set K)
    (g : C(A, X)) :=
  {f : C(K, X) // f.restrict A = g}

namespace RelMap

section Basic

variable {K : Type u} {X : Type v} [TopologicalSpace K] [TopologicalSpace X] {A : Set K}
  {g : C(A, X)}
/-- Two relative extensions of `g` are equal when they agree at every point of `K`. -/
@[scoped ext] theorem ext {f₁ f₂ : RelMap K X A g} (h : ∀ k : K, f₁.1 k = f₂.1 k) : f₁ = f₂ :=
  Subtype.ext (_root_.ContinuousMap.ext h)

@[scoped simp] theorem restrict_eq (f : RelMap K X A g) : f.1.restrict A = g := f.2

@[scoped simp]
theorem apply_coe (f : RelMap K X A g) (a : A) : f.1 a = g a :=
  _root_.ContinuousMap.congr_fun f.2 a

/-- Every map in `PaperLib.RelMap K X A g` agrees with `g` at points belonging to `A`. -/
theorem apply_of_mem (f : RelMap K X A g) {k : K} (hk : k ∈ A) : f.1 k = g ⟨k, hk⟩ :=
  f.apply_coe ⟨k, hk⟩

/-- Universal property of `PaperLib.RelMap`: a continuous family `F : C(Y, C(K, X))` whose
restriction to `A` is constantly `g` lifts continuously into `RelMap K X A g`. -/
def lift {Y : Type w} [TopologicalSpace Y] (F : C(Y, C(K, X)))
    (hF : ∀ y, (F y).restrict A = g) : C(Y, RelMap K X A g) :=
  ⟨fun y ↦ ⟨F y, hF y⟩, F.continuous.subtype_mk hF⟩

/-- Definitional formula for `PaperLib.RelMap.lift`. -/
theorem lift_def {Y : Type w} [TopologicalSpace Y] (F : C(Y, C(K, X)))
    (hF : ∀ y, (F y).restrict A = g) :
    lift F hF = ⟨fun y ↦ ⟨F y, hF y⟩, F.continuous.subtype_mk hF⟩ := (rfl)

@[simp, grind =] theorem lift_apply_val {Y : Type w} [TopologicalSpace Y] (F : C(Y, C(K, X)))
    (hF : ∀ y, (F y).restrict A = g) (y : Y) : (lift F hF y).1 = F y := (rfl)

@[simp, grind =] theorem subtypeVal_comp_lift {Y : Type w} [TopologicalSpace Y] (F : C(Y, C(K, X)))
    (hF : ∀ y, (F y).restrict A = g) :
    (_root_.ContinuousMap.subtypeVal {f : C(K, X) | f.restrict A = g}).comp (lift F hF) = F := (rfl)

/-- Uniqueness of continuous lifts into `PaperLib.RelMap K X A g`. -/
theorem lift_unique {Y : Type w} [TopologicalSpace Y] (F : C(Y, C(K, X)))
    (hF : ∀ y, (F y).restrict A = g) (L : C(Y, RelMap K X A g))
    (hL : (_root_.ContinuousMap.subtypeVal {f : C(K, X) | f.restrict A = g}).comp L = F) :
    L = lift F hF := by
  ext y k
  exact DFunLike.congr_fun (DFunLike.congr_fun hL y) k

end Basic

section Closed

variable {K : Type u} {X : Type v} [TopologicalSpace K] [TopologicalSpace X] [T2Space X]
  {A : Set K}
/-- When `X` is Hausdorff, `{f : C(K, X) | f.restrict A = g}` is closed in `C(K, X)`. -/
theorem isClosed_setOf_restrict_eq (g : C(A, X)) :
    IsClosed {f : C(K, X) | f.restrict A = g} :=
  isClosed_singleton.preimage (_root_.ContinuousMap.continuous_restrict A)

/-- When `X` is Hausdorff, the inclusion of `PaperLib.RelMap K X A g` into `C(K, X)` is a closed
embedding. -/
theorem isClosedEmbedding_subtypeVal (g : C(A, X)) :
    IsClosedEmbedding (Subtype.val : RelMap K X A g → C(K, X)) :=
  (isClosed_setOf_restrict_eq g).isClosedEmbedding_subtypeVal

end Closed

section Map

variable {K : Type u} {X : Type v} {Y : Type v'} [TopologicalSpace K] [TopologicalSpace X]
  [TopologicalSpace Y] {A : Set K} {g : C(A, X)}
/-- Covariant postcomposition of relative maps along a continuous map `ψ : C(X, Y)`. -/
def map (ψ : C(X, Y)) (f : RelMap K X A g) : RelMap K Y A (ψ.comp g) :=
  ⟨ψ.comp f.1, _root_.ContinuousMap.ext fun a ↦ by simp⟩

/-- Definitional formula for `PaperLib.RelMap.map`. -/
theorem map_def (ψ : C(X, Y)) (f : RelMap K X A g) :
    map ψ f = ⟨ψ.comp f.1, _root_.ContinuousMap.ext fun a ↦ by simp⟩ := (rfl)

/-- The underlying continuous map of `PaperLib.RelMap.map ψ f` is `ψ.comp f.1`. -/
@[grind =] theorem coe_map (ψ : C(X, Y)) (f : RelMap K X A g) : (map ψ f).1 = ψ.comp f.1 := (rfl)

@[simp, grind =]
theorem map_apply (ψ : C(X, Y)) (f : RelMap K X A g) (k : K) : (map ψ f).1 k = ψ (f.1 k) := (rfl)

theorem map_id (f : RelMap K X A g) : map (_root_.ContinuousMap.id X) f = f := (rfl)

@[simp] theorem map_comp {Z : Type w} [TopologicalSpace Z] (ψ' : C(Y, Z)) (ψ : C(X, Y))
    (f : RelMap K X A g) : map ψ' (map ψ f) = map (ψ'.comp ψ) f := (rfl)

/-- Postcomposition `PaperLib.RelMap.map ψ` is continuous for the compact-open subspace
topologies. -/
theorem continuous_map (ψ : C(X, Y)) :
    Continuous (map (K := K) (A := A) (g := g) ψ) :=
  ((_root_.ContinuousMap.continuous_postcomp ψ).comp continuous_subtype_val).subtype_mk _

/-- Postcomposition along `ψ : C(X, Y)` as a bundled continuous map of relative extension spaces. -/
def mapContinuousMap (ψ : C(X, Y)) : C(RelMap K X A g, RelMap K Y A (ψ.comp g)) :=
  ⟨map ψ, continuous_map ψ⟩

/-- Definitional formula for `PaperLib.RelMap.mapContinuousMap`. -/
theorem mapContinuousMap_def (ψ : C(X, Y)) :
    mapContinuousMap (K := K) (A := A) (g := g) ψ = ⟨map ψ, continuous_map ψ⟩ := (rfl)

@[simp, grind =] theorem mapContinuousMap_apply (ψ : C(X, Y)) (f : RelMap K X A g) :
    mapContinuousMap ψ f = map ψ f := (rfl)

@[simp, grind =] theorem mapContinuousMap_id :
    mapContinuousMap (K := K) (A := A) (g := g) (_root_.ContinuousMap.id X) =
      _root_.ContinuousMap.id (RelMap K X A g) := (rfl)

/-- Functorial composition law for bundled postcomposition `PaperLib.RelMap.mapContinuousMap`. -/
@[simp, grind =] theorem mapContinuousMap_comp {Z : Type w} [TopologicalSpace Z] (ψ' : C(Y, Z))
    (ψ : C(X, Y)) :
    (mapContinuousMap ψ').comp (mapContinuousMap (K := K) (A := A) (g := g) ψ) =
      mapContinuousMap (ψ'.comp ψ) := (rfl)

end Map

section Singleton

variable {K : Type u} {X : Type v} [TopologicalSpace K] [TopologicalSpace X]
/-- Over a singleton `{b₀} ⊆ K`, the relative extension space for the constant map at `x₀` is
canonically homeomorphic to `TauCeti.BasedMap K X b₀ x₀`. -/
def singletonHomeomorphBasedMap (b₀ : K) (x₀ : X) :
    RelMap K X {b₀} (_root_.ContinuousMap.const ({b₀} : Set K) x₀) ≃ₜ
      TauCeti.BasedMap K X b₀ x₀ where
  toFun f := ⟨f.1, f.apply_coe ⟨b₀, rfl⟩⟩
  invFun f := ⟨f.1, _root_.ContinuousMap.ext fun ⟨_, hk⟩ ↦ hk.symm ▸ f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- Underlying-map formula for `PaperLib.RelMap.singletonHomeomorphBasedMap`. -/
theorem singletonHomeomorphBasedMap_def (b₀ : K) (x₀ : X) :
    Subtype.val ∘ singletonHomeomorphBasedMap b₀ x₀ =
      (Subtype.val : RelMap K X {b₀} (_root_.ContinuousMap.const ({b₀} : Set K) x₀) → C(K, X)) :=
  (rfl)

@[simp, grind =] theorem coe_singletonHomeomorphBasedMap (b₀ : K) (x₀ : X)
    (f : RelMap K X {b₀} (_root_.ContinuousMap.const ({b₀} : Set K) x₀)) :
    (singletonHomeomorphBasedMap b₀ x₀ f).1 = f.1 := (rfl)

@[simp, grind =]
theorem coe_singletonHomeomorphBasedMap_symm (b₀ : K) (x₀ : X) (f : TauCeti.BasedMap K X b₀ x₀) :
    ((singletonHomeomorphBasedMap b₀ x₀).symm f).1 = f.1 := (rfl)

/-- Naturality of `singletonHomeomorphBasedMap` with respect to postcomposition `ψ : C(X, Y)`. -/
theorem singletonHomeomorphBasedMap_map {Y : Type v'} [TopologicalSpace Y] (b₀ : K) (x₀ : X)
    (ψ : C(X, Y)) (f : RelMap K X {b₀} (_root_.ContinuousMap.const ({b₀} : Set K) x₀)) :
    singletonHomeomorphBasedMap b₀ (ψ x₀) (map ψ f) =
      TauCeti.BasedMap.map ψ rfl (singletonHomeomorphBasedMap b₀ x₀ f) := by
  apply Subtype.ext
  ext k
  change (map ψ f).1 k = (TauCeti.BasedMap.map ψ rfl (singletonHomeomorphBasedMap b₀ x₀ f)).1 k
  rw [TauCeti.BasedMap.map_apply]
  rfl

end Singleton

end RelMap

/-- Canonical homeomorphism between the preimage fiber of `TauCeti.mappingSpaceEval b₀` over `x₀`
and `TauCeti.BasedMap K X b₀ x₀`. -/
def mappingSpaceEvalFiberHomeomorphBasedMap {K : Type u} {X : Type v} [TopologicalSpace K]
    [TopologicalSpace X] (b₀ : K) (x₀ : X) :
    (mappingSpaceEval (X := X) b₀) ⁻¹' {x₀} ≃ₜ TauCeti.BasedMap K X b₀ x₀ where
  toFun f := ⟨f.1,
    by simpa only [mem_preimage, mem_singleton_iff, mappingSpaceEval_apply] using f.2⟩
  invFun f := ⟨f.1, by simp [f.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- Underlying-map formula for `PaperLib.mappingSpaceEvalFiberHomeomorphBasedMap`. -/
theorem mappingSpaceEvalFiberHomeomorphBasedMap_def {K : Type u} {X : Type v}
    [TopologicalSpace K] [TopologicalSpace X] (b₀ : K) (x₀ : X) :
    Subtype.val ∘ mappingSpaceEvalFiberHomeomorphBasedMap b₀ x₀ =
      (Subtype.val : (mappingSpaceEval (X := X) b₀) ⁻¹' {x₀} → C(K, X)) := (rfl)

@[simp, grind =]
theorem coe_mappingSpaceEvalFiberHomeomorphBasedMap {K : Type u} {X : Type v} [TopologicalSpace K]
    [TopologicalSpace X] (b₀ : K) (x₀ : X) (f : (mappingSpaceEval (X := X) b₀) ⁻¹' {x₀}) :
    (mappingSpaceEvalFiberHomeomorphBasedMap b₀ x₀ f).1 = f.1 := (rfl)

@[simp, grind =] theorem coe_mappingSpaceEvalFiberHomeomorphBasedMap_symm {K : Type u} {X : Type v}
    [TopologicalSpace K] [TopologicalSpace X] (b₀ : K) (x₀ : X) (f : TauCeti.BasedMap K X b₀ x₀) :
    ((mappingSpaceEvalFiberHomeomorphBasedMap b₀ x₀).symm f).1 = f.1 := (rfl)

namespace ContinuousMap
/-- Canonical homeomorphism between the preimage fiber of `restrictContinuousMap X A` over
`g : C(A, X)` and `PaperLib.RelMap K X A g`. -/
def restrictFiberHomeomorphRelMap {K : Type u} {X : Type v} [TopologicalSpace K]
    [TopologicalSpace X] {A : Set K} (g : C(A, X)) :
    (restrictContinuousMap X A) ⁻¹' {g} ≃ₜ RelMap K X A g where
  toFun f := ⟨f.1,
    by simpa only [mem_preimage, mem_singleton_iff, restrictContinuousMap_apply] using f.2⟩
  invFun f := ⟨f.1, by simp [f.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- Underlying-map formula for `PaperLib.ContinuousMap.restrictFiberHomeomorphRelMap`. -/
theorem restrictFiberHomeomorphRelMap_def {K : Type u} {X : Type v} [TopologicalSpace K]
    [TopologicalSpace X] {A : Set K} (g : C(A, X)) :
    Subtype.val ∘ restrictFiberHomeomorphRelMap g =
      (Subtype.val : (restrictContinuousMap X A) ⁻¹' {g} → C(K, X)) := (rfl)

@[simp, grind =]
theorem coe_restrictFiberHomeomorphRelMap {K : Type u} {X : Type v} [TopologicalSpace K]
    [TopologicalSpace X] {A : Set K} (g : C(A, X)) (f : (restrictContinuousMap X A) ⁻¹' {g}) :
    (restrictFiberHomeomorphRelMap g f).1 = f.1 := (rfl)

@[simp, grind =]
theorem coe_restrictFiberHomeomorphRelMap_symm {K : Type u} {X : Type v} [TopologicalSpace K]
    [TopologicalSpace X] {A : Set K} (g : C(A, X)) (f : RelMap K X A g) :
    ((restrictFiberHomeomorphRelMap g).symm f).1 = f.1 := (rfl)

end ContinuousMap

/-! ### Explicit norm-cutoff singleton NDR pairs in real normed spaces and unit spheres -/

section NormedNDR

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace NDRPair
/-- Explicit radial norm-cutoff NDR data for a singleton `{x₀}` in an arbitrary real normed vector
space `E`, with control `x ↦ min(1, 2‖x - x₀‖)` and radial cutoff deformation
`(t, x) ↦ (1 - α) • x + α • x₀` where `α = t * max(0, min(1, 2 - 2‖x - x₀‖))`. -/
noncomputable def singletonNormed (x₀ : E) : TauCeti.NDRPair ({x₀} : Set E) where
  control := ⟨fun x ↦ projIcc 0 1 zero_le_one (2 * ‖x - x₀‖), by fun_prop⟩
  control_eq_zero_iff x := by
    rw [_root_.ContinuousMap.coe_mk, projIcc_eq_zero, mem_singleton_iff]
    exact ⟨fun h ↦ sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith)), fun h ↦ by simp [h]⟩
  deformation :=
    ⟨fun p ↦
      (1 - (p.1 : ℝ) * projIcc 0 1 zero_le_one (2 - 2 * ‖p.2 - x₀‖)) • p.2 +
        ((p.1 : ℝ) * projIcc 0 1 zero_le_one (2 - 2 * ‖p.2 - x₀‖)) • x₀,
      by fun_prop⟩
  deformation_zero x := by simp
  deformation_of_mem t x hx := by
    rw [mem_singleton_iff.1 hx, _root_.ContinuousMap.coe_mk, ← add_smul, sub_add_cancel, one_smul]
  deformation_one_mem {x} hx := by
    have hlt : 2 * ‖x - x₀‖ < 1 := by
      have hcoe : (projIcc 0 1 zero_le_one (2 * ‖x - x₀‖) : ℝ) < 1 := Subtype.coe_lt_coe.2 hx
      rw [coe_projIcc, max_eq_right (le_min zero_le_one (by positivity))] at hcoe
      exact (min_lt_iff.1 hcoe).resolve_left (lt_irrefl 1)
    have hproj : projIcc 0 1 zero_le_one (2 - 2 * ‖x - x₀‖) = 1 :=
      projIcc_eq_one.2 (by linarith)
    simp [hproj]

/-- Control-function formula for `PaperLib.NDRPair.singletonNormed`. -/
theorem singletonNormed_def (x₀ : E) :
    ((singletonNormed x₀).control : E → I) =
      fun x ↦ projIcc 0 1 zero_le_one (2 * ‖x - x₀‖) := (rfl)

@[simp, grind =] theorem singletonNormed_control_apply (x₀ x : E) :
    (singletonNormed x₀).control x = projIcc 0 1 zero_le_one (2 * ‖x - x₀‖) := (rfl)

/-- Real-valued formula `min 1 (2 * ‖x - x₀‖)` for the control function of `singletonNormed x₀`. -/
theorem coe_singletonNormed_control (x₀ x : E) :
    ((singletonNormed x₀).control x : ℝ) = min 1 (2 * ‖x - x₀‖) := by
  rw [singletonNormed_control_apply, coe_projIcc]
  exact max_eq_right (le_min zero_le_one (by positivity))

@[simp, grind =] theorem singletonNormed_deformation_apply (x₀ : E) (t : I) (x : E) :
    (singletonNormed x₀).deformation (t, x) =
      (1 - (t : ℝ) * projIcc 0 1 zero_le_one (2 - 2 * ‖x - x₀‖)) • x +
        ((t : ℝ) * projIcc 0 1 zero_le_one (2 - 2 * ‖x - x₀‖)) • x₀ := (rfl)

end NDRPair

/-- Every singleton `{x₀}` in a real normed vector space `E` has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_singleton_normed (x₀ : E) :
    TauCeti.HasHomotopyExtensionProperty ({x₀} : Set E) :=
  (NDRPair.singletonNormed x₀).hasHomotopyExtensionProperty

/-- Auxiliary unnormalized chordal cutoff vector `(1 - β) • x + β • s₀` in `E` for `s₀` and
`p = (t, x)` on the unit sphere `Metric.sphere (0 : E) 1`, where
`β = t * max(0, min(1, 3 - 4‖x - s₀‖))`. -/
noncomputable def sphereSingletonChord (s₀ : Metric.sphere (0 : E) 1)
    (p : I × Metric.sphere (0 : E) 1) : E :=
  let β : ℝ := (p.1 : ℝ) * projIcc 0 1 zero_le_one (3 - 4 * ‖(p.2 : E) - (s₀ : E)‖)
  (1 - β) • (p.2 : E) + β • (s₀ : E)

/-- Definitional formula for `PaperLib.sphereSingletonChord`. -/
theorem sphereSingletonChord_def (s₀ : Metric.sphere (0 : E) 1) :
    sphereSingletonChord s₀ = fun p ↦
      (1 - (p.1 : ℝ) * projIcc 0 1 zero_le_one (3 - 4 * ‖(p.2 : E) - (s₀ : E)‖)) • (p.2 : E) +
        ((p.1 : ℝ) * projIcc 0 1 zero_le_one (3 - 4 * ‖(p.2 : E) - (s₀ : E)‖)) • (s₀ : E) := (rfl)

@[grind =] theorem sphereSingletonChord_apply (s₀ : Metric.sphere (0 : E) 1)
    (p : I × Metric.sphere (0 : E) 1) :
    sphereSingletonChord s₀ p =
      (1 - (p.1 : ℝ) * projIcc 0 1 zero_le_one (3 - 4 * ‖(p.2 : E) - (s₀ : E)‖)) • (p.2 : E) +
        ((p.1 : ℝ) * projIcc 0 1 zero_le_one (3 - 4 * ‖(p.2 : E) - (s₀ : E)‖)) • (s₀ : E) := (rfl)

/-- Continuity of the unnormalized spherical cutoff chord `sphereSingletonChord s₀`. -/
@[fun_prop] theorem continuous_sphereSingletonChord (s₀ : Metric.sphere (0 : E) 1) :
    Continuous (sphereSingletonChord s₀) := by
  rw [sphereSingletonChord_def]
  fun_prop

/-- Uniform positive lower bound `1 / 4 ≤ ‖sphereSingletonChord s₀ p‖` across `[0, 1] × S(E)` in
every real normed space `E`. -/
theorem one_fourth_le_norm_sphereSingletonChord (s₀ : Metric.sphere (0 : E) 1)
    (p : I × Metric.sphere (0 : E) 1) :
    (1 : ℝ) / 4 ≤ ‖sphereSingletonChord s₀ p‖ := by
  obtain ⟨t, x⟩ := p
  have hx_norm : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hs_norm : ‖(s₀ : E)‖ = 1 := norm_eq_of_mem_sphere s₀
  set c : I := projIcc 0 1 zero_le_one (3 - 4 * ‖(x : E) - (s₀ : E)‖)
  set β : ℝ := (t : ℝ) * (c : ℝ)
  change (1 : ℝ) / 4 ≤ ‖(1 - β) • (x : E) + β • (s₀ : E)‖
  rcases le_or_gt ‖(x : E) - (s₀ : E)‖ (3 / 4) with hle | hgt
  · have hβ_nonneg : 0 ≤ β := mul_nonneg t.2.1 c.2.1
    have hβ_le_one : β ≤ 1 := (mul_le_of_le_one_right t.2.1 c.2.2).trans t.2.2
    have hrewrite : (1 - β) • (x : E) + β • (s₀ : E) =
        (s₀ : E) - (1 - β) • ((s₀ : E) - (x : E)) := by
      rw [smul_sub, sub_sub_eq_add_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    have hsub_norm : ‖(1 - β) • ((s₀ : E) - (x : E))‖ ≤ 3 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
      nlinarith [norm_nonneg ((x : E) - (s₀ : E))]
    have hrev := norm_sub_norm_le (s₀ : E) ((1 - β) • ((s₀ : E) - (x : E)))
    rw [hrewrite]
    linarith
  · have hc0 : c = 0 := projIcc_eq_zero.2 (by linarith)
    have hβ0 : β = 0 := by simp [β, hc0]
    rw [hβ0, sub_zero, one_smul, zero_smul, add_zero, hx_norm]
    norm_num

/-- The unnormalized chord `sphereSingletonChord s₀ p` never vanishes on `[0, 1] × S(E)`. -/
theorem sphereSingletonChord_ne_zero (s₀ : Metric.sphere (0 : E) 1)
    (p : I × Metric.sphere (0 : E) 1) :
    sphereSingletonChord s₀ p ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (one_fourth_le_norm_sphereSingletonChord s₀ p))

/-- Radial normalization of `sphereSingletonChord s₀ p` lies on the unit sphere `S(E)`. -/
theorem norm_inv_smul_sphereSingletonChord_mem_sphere (s₀ : Metric.sphere (0 : E) 1)
    (p : I × Metric.sphere (0 : E) 1) :
    ‖sphereSingletonChord s₀ p‖⁻¹ • sphereSingletonChord s₀ p ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_smul_inv_norm (sphereSingletonChord_ne_zero s₀ p)

namespace NDRPair

/-- Explicit normalized chordal NDR data for any basepoint `{s₀}` of the unit sphere
`Metric.sphere (0 : E) 1` in an arbitrary real normed vector space `E`. -/
noncomputable def singletonSphere (s₀ : Metric.sphere (0 : E) 1) :
    TauCeti.NDRPair ({s₀} : Set (Metric.sphere (0 : E) 1)) where
  control := ⟨fun x ↦ projIcc 0 1 zero_le_one (2 * ‖(x : E) - (s₀ : E)‖), by fun_prop⟩
  control_eq_zero_iff x := by
    rw [_root_.ContinuousMap.coe_mk, projIcc_eq_zero, mem_singleton_iff, ← Subtype.coe_inj]
    exact ⟨fun h ↦ sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith)), fun h ↦ by simp [h]⟩
  deformation :=
    ⟨fun p ↦ ⟨‖sphereSingletonChord s₀ p‖⁻¹ • sphereSingletonChord s₀ p,
        norm_inv_smul_sphereSingletonChord_mem_sphere s₀ p⟩,
      (((continuous_sphereSingletonChord s₀).norm.inv₀ fun p ↦
          norm_ne_zero_iff.2 (sphereSingletonChord_ne_zero s₀ p)).smul
        (continuous_sphereSingletonChord s₀)).subtype_mk _⟩
  deformation_zero x := by
    apply Subtype.ext
    change ‖sphereSingletonChord s₀ (0, x)‖⁻¹ • sphereSingletonChord s₀ (0, x) = (x : E)
    have hw : sphereSingletonChord s₀ (0, x) = (x : E) := by simp [sphereSingletonChord_apply]
    rw [hw, norm_eq_of_mem_sphere x, inv_one, one_smul]
  deformation_of_mem t x hx := by
    rw [mem_singleton_iff.1 hx]
    apply Subtype.ext
    change ‖sphereSingletonChord s₀ (t, s₀)‖⁻¹ • sphereSingletonChord s₀ (t, s₀) = (s₀ : E)
    have hw : sphereSingletonChord s₀ (t, s₀) = (s₀ : E) := by
      simp [sphereSingletonChord_apply, ← add_smul]
    rw [hw, norm_eq_of_mem_sphere s₀, inv_one, one_smul]
  deformation_one_mem {x} hx := by
    rw [mem_singleton_iff]
    apply Subtype.ext
    change ‖sphereSingletonChord s₀ (1, x)‖⁻¹ • sphereSingletonChord s₀ (1, x) = (s₀ : E)
    have hlt : 2 * ‖(x : E) - (s₀ : E)‖ < 1 := by
      have hcoe : (projIcc 0 1 zero_le_one (2 * ‖(x : E) - (s₀ : E)‖) : ℝ) < 1 :=
        Subtype.coe_lt_coe.2 hx
      rw [coe_projIcc, max_eq_right (le_min zero_le_one (by positivity))] at hcoe
      exact (min_lt_iff.1 hcoe).resolve_left (lt_irrefl 1)
    have hproj : projIcc 0 1 zero_le_one (3 - 4 * ‖(x : E) - (s₀ : E)‖) = 1 :=
      projIcc_eq_one.2 (by linarith)
    have hw : sphereSingletonChord s₀ (1, x) = (s₀ : E) := by
      simp [sphereSingletonChord_apply, hproj]
    rw [hw, norm_eq_of_mem_sphere s₀, inv_one, one_smul]

/-- Control-function formula for `PaperLib.NDRPair.singletonSphere`. -/
theorem singletonSphere_def (s₀ : Metric.sphere (0 : E) 1) :
    ((singletonSphere s₀).control : Metric.sphere (0 : E) 1 → I) =
      fun x : Metric.sphere (0 : E) 1 ↦ projIcc 0 1 zero_le_one (2 * ‖(x : E) - (s₀ : E)‖) := (rfl)

@[simp, grind =] theorem singletonSphere_control_apply (s₀ x : Metric.sphere (0 : E) 1) :
    (singletonSphere s₀).control x = projIcc 0 1 zero_le_one (2 * ‖(x : E) - (s₀ : E)‖) := (rfl)

/-- Real-valued formula `min 1 (2 * ‖x - s₀‖)` for the control function of `singletonSphere s₀`. -/
theorem coe_singletonSphere_control (s₀ x : Metric.sphere (0 : E) 1) :
    ((singletonSphere s₀).control x : ℝ) = min 1 (2 * ‖(x : E) - (s₀ : E)‖) := by
  rw [singletonSphere_control_apply, coe_projIcc]
  exact max_eq_right (le_min zero_le_one (by positivity))

@[simp, grind =] theorem coe_singletonSphere_deformation_apply (s₀ : Metric.sphere (0 : E) 1)
    (p : I × Metric.sphere (0 : E) 1) :
    ((singletonSphere s₀).deformation p : E) =
      ‖sphereSingletonChord s₀ p‖⁻¹ • sphereSingletonChord s₀ p := (rfl)

end NDRPair

/-- Every singleton `{s₀}` on the unit sphere `Metric.sphere (0 : E) 1` of any real normed vector
space `E` has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_singleton_sphere_normed (s₀ : Metric.sphere (0 : E) 1) :
    TauCeti.HasHomotopyExtensionProperty ({s₀} : Set (Metric.sphere (0 : E) 1)) :=
  (NDRPair.singletonSphere s₀).hasHomotopyExtensionProperty

end NormedNDR

/-! ### Pointed evaluation Hurewicz fibrations and path fiber transport -/

private def restrictEndpointHomeomorph {K : Type u} {X : Type v} [TopologicalSpace K]
    [TopologicalSpace X] {A : Set K} {g g' : C(A, X)} (h : g = g') :
    (PaperLib.ContinuousMap.restrictContinuousMap X A) ⁻¹' {g} ≃ₜ RelMap K X A g' where
  toFun f := ⟨f.1, by
    simpa only [mem_preimage, mem_singleton_iff,
      PaperLib.ContinuousMap.restrictContinuousMap_apply, ← h]
      using f.2⟩
  invFun f := ⟨f.1, by simp [h, f.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private def evalEndpointHomeomorph {K : Type u} {X : Type v} [TopologicalSpace K]
    [TopologicalSpace X] {b₀ : K} {x x' : X} (h : x = x') :
    (mappingSpaceEval (X := X) b₀) ⁻¹' {x} ≃ₜ TauCeti.BasedMap K X b₀ x' where
  toFun f := ⟨f.1, by
    simpa only [mem_preimage, mem_singleton_iff, mappingSpaceEval_apply, ← h] using f.2⟩
  invFun f := ⟨f.1, by simp [h, f.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

section EvaluationFibration

variable {K : Type u} {X : Type v} [TopologicalSpace K] [TopologicalSpace X]

/-- Bundled form of `TauCeti.HasHomotopyExtensionProperty.isHurewiczFibration_restrict` for
`PaperLib.ContinuousMap.restrictContinuousMap X A`. -/
theorem HasHomotopyExtensionProperty.isHurewiczFibration_restrictContinuousMap
    [LocallyCompactSpace K] {A : Set K} (hA : TauCeti.HasHomotopyExtensionProperty A)
    (hAc : IsClosed A) :
    IsHurewiczFibration.{w} (PaperLib.ContinuousMap.restrictContinuousMap X A) := by
  convert hA.isHurewiczFibration_restrict hAc using 1
  ext f
  rfl

/-- NDR-pair form of pointed evaluation Hurewicz fibration: when `K` is locally compact and
`{b₀} ⊆ K` carries NDR data, `mappingSpaceEval b₀ : C(K, X) → X` is a Hurewicz fibration across all
universes. -/
theorem NDRPair.isHurewiczFibration_mappingSpaceEval [LocallyCompactSpace K] {b₀ : K}
    (N : TauCeti.NDRPair ({b₀} : Set K)) :
    IsHurewiczFibration.{w} (mappingSpaceEval (X := X) b₀) :=
  N.hasHomotopyExtensionProperty.isHurewiczFibration_mappingSpaceEval N.isClosed

/-- Path-pullback fiber transport for relative mapping spaces: when `K` is locally compact and
`A ⊆ K` is closed with the homotopy extension property, any path `Γ : Path g₀ g₁` in `C(A, X)`
induces a homotopy equivalence `RelMap K X A g₀ ≃ₕ RelMap K X A g₁`. -/
noncomputable def HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath [LocallyCompactSpace K]
    {A : Set K} (hA : TauCeti.HasHomotopyExtensionProperty A) (hAc : IsClosed A) {g₀ g₁ : C(A, X)}
    (Γ : Path g₀ g₁) : RelMap K X A g₀ ≃ₕ RelMap K X A g₁ :=
  ((restrictEndpointHomeomorph Γ.source).symm.toHomotopyEquiv.trans
    (PathPullback.fiberHomotopyEquiv (α := Γ.toContinuousMap)
      (HasHomotopyExtensionProperty.isHurewiczFibration_restrictContinuousMap (X := X) hA hAc)
      0 1)).trans
    (restrictEndpointHomeomorph Γ.target).toHomotopyEquiv

@[simp, grind =]
theorem HasHomotopyExtensionProperty.coe_relMapHomotopyEquivOfPath_apply [LocallyCompactSpace K]
    {A : Set K} (hA : TauCeti.HasHomotopyExtensionProperty A) (hAc : IsClosed A) {g₀ g₁ : C(A, X)}
    (Γ : Path g₀ g₁) (f : RelMap K X A g₀) :
    (HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath hA hAc Γ f).1 =
      (PathPullback.toFiber (α := Γ.toContinuousMap)
        (HasHomotopyExtensionProperty.isHurewiczFibration_restrictContinuousMap (X := X) hA hAc) 1
        (PathPullback.inclusion 0 ⟨f.1, by simp [Γ.source, f.2]⟩)).1 := by
  rw [relMapHomotopyEquivOfPath, _root_.ContinuousMap.HomotopyEquiv.trans_apply,
    _root_.ContinuousMap.HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
    Homeomorph.coe_toHomotopyEquiv, PathPullback.fiberHomotopyEquiv_apply]; rfl

/-- Underlying-map formula for `PaperLib.HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath`. -/
theorem HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath_def [LocallyCompactSpace K]
    {A : Set K} (hA : TauCeti.HasHomotopyExtensionProperty A) (hAc : IsClosed A) {g₀ g₁ : C(A, X)}
    (Γ : Path g₀ g₁) :
    Subtype.val ∘ HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath hA hAc Γ =
      fun f : RelMap K X A g₀ ↦ (PathPullback.toFiber (α := Γ.toContinuousMap)
        (HasHomotopyExtensionProperty.isHurewiczFibration_restrictContinuousMap (X := X) hA hAc) 1
        (PathPullback.inclusion 0 ⟨f.1, by simp [Γ.source, f.2]⟩)).1 :=
  funext (HasHomotopyExtensionProperty.coe_relMapHomotopyEquivOfPath_apply hA hAc Γ)

@[simp, grind =]
theorem HasHomotopyExtensionProperty.coe_relMapHomotopyEquivOfPath_symm_apply
    [LocallyCompactSpace K] {A : Set K} (hA : TauCeti.HasHomotopyExtensionProperty A)
    (hAc : IsClosed A) {g₀ g₁ : C(A, X)} (Γ : Path g₀ g₁) (f : RelMap K X A g₁) :
    ((HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath hA hAc Γ).symm f).1 =
      (PathPullback.toFiber (α := Γ.toContinuousMap)
        (HasHomotopyExtensionProperty.isHurewiczFibration_restrictContinuousMap (X := X) hA hAc) 0
        (PathPullback.inclusion 1 ⟨f.1, by simp [Γ.target, f.2]⟩)).1 := by
  rw [relMapHomotopyEquivOfPath, _root_.ContinuousMap.HomotopyEquiv.symm_trans,
    _root_.ContinuousMap.HomotopyEquiv.symm_trans, _root_.ContinuousMap.HomotopyEquiv.trans_apply,
    _root_.ContinuousMap.HomotopyEquiv.trans_apply, ← Homeomorph.symm_toHomotopyEquiv,
    ← Homeomorph.symm_toHomotopyEquiv, Homeomorph.symm_symm, Homeomorph.coe_toHomotopyEquiv,
    Homeomorph.coe_toHomotopyEquiv, PathPullback.fiberHomotopyEquiv_symm_apply]; rfl

/-- Path-pullback fiber transport for based mapping spaces: when `K` is locally compact and
`{b₀} ⊆ K` is closed and has the homotopy extension property, any path `γ : Path x₀ x₁` in `X`
induces a homotopy equivalence `TauCeti.BasedMap K X b₀ x₀ ≃ₕ TauCeti.BasedMap K X b₀ x₁`. -/
noncomputable def HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath [LocallyCompactSpace K]
    {b₀ : K} (hb : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set K))
    (hbc : IsClosed ({b₀} : Set K)) {x₀ x₁ : X} (γ : Path x₀ x₁) :
    TauCeti.BasedMap K X b₀ x₀ ≃ₕ TauCeti.BasedMap K X b₀ x₁ :=
  ((evalEndpointHomeomorph γ.source).symm.toHomotopyEquiv.trans
    (PathPullback.fiberHomotopyEquiv (α := γ.toContinuousMap)
      (hb.isHurewiczFibration_mappingSpaceEval (X := X) hbc) 0 1)).trans
    (evalEndpointHomeomorph γ.target).toHomotopyEquiv

@[simp, grind =]
theorem HasHomotopyExtensionProperty.coe_basedMapHomotopyEquivOfPath_apply [LocallyCompactSpace K]
    {b₀ : K} (hb : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set K))
    (hbc : IsClosed ({b₀} : Set K)) {x₀ x₁ : X} (γ : Path x₀ x₁) (f : TauCeti.BasedMap K X b₀ x₀) :
    (HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath hb hbc γ f).1 =
      (PathPullback.toFiber (α := γ.toContinuousMap)
        (hb.isHurewiczFibration_mappingSpaceEval (X := X) hbc) 1
        (PathPullback.inclusion 0 ⟨f.1, by simp [γ.source, f.2]⟩)).1 := by
  rw [basedMapHomotopyEquivOfPath, _root_.ContinuousMap.HomotopyEquiv.trans_apply,
    _root_.ContinuousMap.HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
    Homeomorph.coe_toHomotopyEquiv, PathPullback.fiberHomotopyEquiv_apply]; rfl

/-- Underlying-map formula for
`PaperLib.HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath`. -/
theorem HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath_def [LocallyCompactSpace K]
    {b₀ : K} (hb : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set K))
    (hbc : IsClosed ({b₀} : Set K)) {x₀ x₁ : X} (γ : Path x₀ x₁) :
    Subtype.val ∘ HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath hb hbc γ =
      fun f : TauCeti.BasedMap K X b₀ x₀ ↦ (PathPullback.toFiber (α := γ.toContinuousMap)
        (hb.isHurewiczFibration_mappingSpaceEval (X := X) hbc) 1
        (PathPullback.inclusion 0 ⟨f.1, by simp [γ.source, f.2]⟩)).1 :=
  funext (HasHomotopyExtensionProperty.coe_basedMapHomotopyEquivOfPath_apply hb hbc γ)

@[simp, grind =]
theorem HasHomotopyExtensionProperty.coe_basedMapHomotopyEquivOfPath_symm_apply
    [LocallyCompactSpace K] {b₀ : K} (hb : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set K))
    (hbc : IsClosed ({b₀} : Set K)) {x₀ x₁ : X} (γ : Path x₀ x₁) (f : TauCeti.BasedMap K X b₀ x₁) :
    ((HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath hb hbc γ).symm f).1 =
      (PathPullback.toFiber (α := γ.toContinuousMap)
        (hb.isHurewiczFibration_mappingSpaceEval (X := X) hbc) 0
        (PathPullback.inclusion 1 ⟨f.1, by simp [γ.target, f.2]⟩)).1 := by
  rw [basedMapHomotopyEquivOfPath, _root_.ContinuousMap.HomotopyEquiv.symm_trans,
    _root_.ContinuousMap.HomotopyEquiv.symm_trans, _root_.ContinuousMap.HomotopyEquiv.trans_apply,
    _root_.ContinuousMap.HomotopyEquiv.trans_apply, ← Homeomorph.symm_toHomotopyEquiv,
    ← Homeomorph.symm_toHomotopyEquiv, Homeomorph.symm_symm, Homeomorph.coe_toHomotopyEquiv,
    Homeomorph.coe_toHomotopyEquiv, PathPullback.fiberHomotopyEquiv_symm_apply]; rfl

/-- NDR-pair form of path fiber transport on based mapping spaces. -/
noncomputable def NDRPair.basedMapHomotopyEquivOfPath [LocallyCompactSpace K] {b₀ : K}
    (N : TauCeti.NDRPair ({b₀} : Set K)) {x₀ x₁ : X} (γ : Path x₀ x₁) :
    TauCeti.BasedMap K X b₀ x₀ ≃ₕ TauCeti.BasedMap K X b₀ x₁ :=
  HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath
    N.hasHomotopyExtensionProperty N.isClosed γ

/-- Definitional formula for `PaperLib.NDRPair.basedMapHomotopyEquivOfPath`. -/
theorem NDRPair.basedMapHomotopyEquivOfPath_def [LocallyCompactSpace K] {b₀ : K}
    (N : TauCeti.NDRPair ({b₀} : Set K)) {x₀ x₁ : X} (γ : Path x₀ x₁) :
    NDRPair.basedMapHomotopyEquivOfPath N γ =
      HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath
        N.hasHomotopyExtensionProperty N.isClosed γ := (rfl)

@[simp, grind =] theorem NDRPair.coe_basedMapHomotopyEquivOfPath_apply [LocallyCompactSpace K]
    {b₀ : K} (N : TauCeti.NDRPair ({b₀} : Set K)) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (f : TauCeti.BasedMap K X b₀ x₀) :
    (NDRPair.basedMapHomotopyEquivOfPath N γ f).1 =
      (HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath
        N.hasHomotopyExtensionProperty N.isClosed γ f).1 := (rfl)

@[simp, grind =] theorem NDRPair.coe_basedMapHomotopyEquivOfPath_symm_apply [LocallyCompactSpace K]
    {b₀ : K} (N : TauCeti.NDRPair ({b₀} : Set K)) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (f : TauCeti.BasedMap K X b₀ x₁) :
    ((NDRPair.basedMapHomotopyEquivOfPath N γ).symm f).1 =
      ((HasHomotopyExtensionProperty.basedMapHomotopyEquivOfPath
        N.hasHomotopyExtensionProperty N.isClosed γ).symm f).1 := (rfl)

/-- For every `k : ℕ`, every basepoint `s₀ ∈ S^k`, and every path `γ : Path x₀ x₁` in `X`, the
endpoint based sphere mapping fibers `TauCeti.BasedMap S^k X s₀ x₀` and
`TauCeti.BasedMap S^k X s₀ x₁` are homotopy equivalent. -/
noncomputable def basedMapSphereHomotopyEquivOfPath (k : ℕ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {x₀ x₁ : X} (γ : Path x₀ x₁) :
    TauCeti.BasedMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x₀ ≃ₕ
      TauCeti.BasedMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x₁ :=
  NDRPair.basedMapHomotopyEquivOfPath (NDRPair.singletonSphere s₀) γ

/-- Definitional formula for `PaperLib.basedMapSphereHomotopyEquivOfPath`. -/
theorem basedMapSphereHomotopyEquivOfPath_def (k : ℕ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {x₀ x₁ : X} (γ : Path x₀ x₁) :
    basedMapSphereHomotopyEquivOfPath k s₀ γ =
      NDRPair.basedMapHomotopyEquivOfPath (NDRPair.singletonSphere s₀) γ := (rfl)

@[simp, grind =] theorem coe_basedMapSphereHomotopyEquivOfPath_apply (k : ℕ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (f : TauCeti.BasedMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x₀) :
    (basedMapSphereHomotopyEquivOfPath k s₀ γ f).1 =
      (NDRPair.basedMapHomotopyEquivOfPath (NDRPair.singletonSphere s₀) γ f).1 := (rfl)

@[simp, grind =] theorem coe_basedMapSphereHomotopyEquivOfPath_symm_apply (k : ℕ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {x₀ x₁ : X} (γ : Path x₀ x₁)
    (f : TauCeti.BasedMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x₁) :
    ((basedMapSphereHomotopyEquivOfPath k s₀ γ).symm f).1 =
      ((NDRPair.basedMapHomotopyEquivOfPath (NDRPair.singletonSphere s₀) γ).symm f).1 := (rfl)

end EvaluationFibration

/-! ### Homotopy invariance of restriction fibers under unbased target homotopy equivalences -/

section TargetHomotopyInvariance

variable {K : Type u} {X : Type v} {Y : Type v'} [TopologicalSpace K] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- Transporting `φ' ∘ h` along `t ↦ F_t ∘ g` produces a left homotopy inverse to postcomposition
`RelMap.mapContinuousMap φ` on relative extension fibers. -/
private theorem relMapHomotopyEquivOfPath_comp_map_homotopic [LocallyCompactSpace K] {A : Set K}
    (hA : TauCeti.HasHomotopyExtensionProperty A) (hAc : IsClosed A) {φ : C(X, Y)} {φ' : C(Y, X)}
    (F : (φ'.comp φ).Homotopy (_root_.ContinuousMap.id X)) (g : C(A, X)) :
    let Γ : Path (φ'.comp (φ.comp g)) g :=
      { toFun := fun t ↦ (F.toContinuousMap.curry t).comp g
        continuous_toFun :=
          (_root_.ContinuousMap.continuous_precomp g).comp F.toContinuousMap.curry.continuous
        source' := _root_.ContinuousMap.ext fun a ↦ F.apply_zero (g a)
        target' := _root_.ContinuousMap.ext fun a ↦ F.apply_one (g a) }
    (((HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath hA hAc Γ).toFun.comp
        (RelMap.mapContinuousMap φ')).comp
      (RelMap.mapContinuousMap φ)).Homotopic (_root_.ContinuousMap.id (RelMap K X A g)) := by
  intro Γ
  let hp : IsHurewiczFibration.{max u v} (PaperLib.ContinuousMap.restrictContinuousMap X A) :=
    HasHomotopyExtensionProperty.isHurewiczFibration_restrictContinuousMap hA hAc
  obtain ⟨G, hG₀, hGproj, hG₁⟩ :=
    PathPullback.exists_toFiber_eq_lift (α := Γ.toContinuousMap) hp 1
  let e₀ : C(RelMap K X A (φ'.comp (φ.comp g)),
      (PaperLib.ContinuousMap.restrictContinuousMap X A) ⁻¹' {Γ.toContinuousMap 0}) :=
    ((restrictEndpointHomeomorph Γ.source).symm : C(_, _))
  let y₀ : C(RelMap K X A g,
      (PaperLib.ContinuousMap.restrictContinuousMap X A) ⁻¹' {Γ.toContinuousMap 0}) :=
    e₀.comp ((RelMap.mapContinuousMap φ').comp (RelMap.mapContinuousMap φ))
  let γFam : C(RelMap K X A g × I, C(A, X)) := Γ.toContinuousMap.comp _root_.ContinuousMap.snd
  let α₁ : C(RelMap K X A g × I, C(K, X)) :=
    ⟨fun q ↦ (G (q.2, PathPullback.inclusion 0 (y₀ q.1))).val.2, by fun_prop⟩
  let α₂ : C(RelMap K X A g × I, C(K, X)) :=
    (F.toContinuousMap.comp
      ⟨fun q : (RelMap K X A g × I) × K ↦ (q.1.2, q.1.1.1 q.2),
        (continuous_snd.comp continuous_fst).prodMk (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          continuous_snd))⟩).curry
  have hα₁ :
      ∀ f t, PaperLib.ContinuousMap.restrictContinuousMap X A (α₁ (f, t)) = γFam (f, t) := by
    intro f t
    have h := (G (t, PathPullback.inclusion 0 (y₀ f))).property
    rw [← PathPullback.projection_apply, hGproj, PathPullback.projection_apply,
      PathPullback.inclusion_val, Set.Icc.convexComb_zero_one] at h
    exact h.symm
  have hα₂ :
      ∀ f t, PaperLib.ContinuousMap.restrictContinuousMap X A (α₂ (f, t)) = γFam (f, t) := by
    intro f t
    ext a
    exact congrArg (fun x ↦ F (t, x)) (f.apply_coe a)
  have hstart : ∀ f, α₁ (f, 0) = α₂ (f, 0) := by
    intro f
    have hinit : α₁ (f, 0) = φ'.comp (φ.comp f.1) := by
      change (G (0, PathPullback.inclusion 0 (y₀ f))).val.2 = φ'.comp (φ.comp f.1)
      rw [hG₀, PathPullback.inclusion_val]
      rfl
    rw [hinit]
    ext k
    exact (F.apply_zero (f.1 k)).symm
  obtain ⟨K_hom, hK₀, hK₁, hKfib⟩ :=
    hp.exists_homotopy_endpoints γFam α₁ α₂ hα₁ hα₂ hstart
  have hfib_g : ∀ f s, (K_hom (f, s)).restrict A = g := fun f s ↦ by
    simpa using (hKfib f s).trans Γ.target
  refine ⟨{
    toFun := fun z ↦ ⟨K_hom (z.2, z.1), hfib_g z.2 z.1⟩
    continuous_toFun :=
      (K_hom.continuous.comp (continuous_snd.prodMk continuous_fst)).subtype_mk _
    map_zero_left := fun f ↦ Subtype.ext ?_
    map_one_left := fun f ↦ Subtype.ext ?_ }⟩
  · change K_hom (f, 0) =
      (((HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath hA hAc Γ).toFun.comp
          (RelMap.mapContinuousMap φ')).comp
        (RelMap.mapContinuousMap φ) f).1
    rw [hK₀ f]
    have hrhs :
        (((HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath hA hAc Γ).toFun.comp
            (RelMap.mapContinuousMap φ')).comp
          (RelMap.mapContinuousMap φ) f).1 =
        (PathPullback.toFiber hp 1 (PathPullback.inclusion 0 (y₀ f))).1 :=
      congrArg Subtype.val (PathPullback.fiberHomotopyEquiv_apply hp 0 1 (y₀ f))
    exact (hG₁ (PathPullback.inclusion 0 (y₀ f))).symm.trans hrhs.symm
  · change K_hom (f, 1) = f.1
    rw [hK₁ f]
    ext k
    exact F.apply_one (f.1 k)

/-- **Homotopy invariance of relative mapping fibers under unbased target homotopy equivalences.**
When `K` is locally compact and `A ⊆ K` is closed with the homotopy extension property, every
unbased homotopy equivalence `ψ : X ≃ₕ Y` and map `g : C(A, X)` induce a homotopy equivalence
`RelMap K X A g ≃ₕ RelMap K Y A (ψ.toFun.comp g)` with forward map
`RelMap.mapContinuousMap ψ.toFun`. -/
noncomputable def HasHomotopyExtensionProperty.relMapHomotopyEquiv [LocallyCompactSpace K]
    {A : Set K} (hA : TauCeti.HasHomotopyExtensionProperty A) (hAc : IsClosed A) (ψ : X ≃ₕ Y)
    (g : C(A, X)) : RelMap K X A g ≃ₕ RelMap K Y A (ψ.toFun.comp g) :=
  let F := ψ.left_inv.some
  let F' := ψ.right_inv.some
  let Γ : Path (ψ.invFun.comp (ψ.toFun.comp g)) g :=
    { toFun := fun t ↦ (F.toContinuousMap.curry t).comp g
      continuous_toFun :=
        (_root_.ContinuousMap.continuous_precomp g).comp F.toContinuousMap.curry.continuous
      source' := _root_.ContinuousMap.ext fun a ↦ F.apply_zero (g a)
      target' := _root_.ContinuousMap.ext fun a ↦ F.apply_one (g a) }
  let T₀ := HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath hA hAc Γ
  let Φ₀ : C(RelMap K Y A (ψ.toFun.comp g), RelMap K X A g) :=
    T₀.toFun.comp (RelMap.mapContinuousMap ψ.invFun)
  have hL₀ : (Φ₀.comp (RelMap.mapContinuousMap ψ.toFun)).Homotopic
      (_root_.ContinuousMap.id (RelMap K X A g)) :=
    relMapHomotopyEquivOfPath_comp_map_homotopic hA hAc F g
  let g' : C(A, Y) := ψ.toFun.comp g
  let Γ' : Path (ψ.toFun.comp (ψ.invFun.comp g')) g' :=
    { toFun := fun t ↦ (F'.toContinuousMap.curry t).comp g'
      continuous_toFun :=
        (_root_.ContinuousMap.continuous_precomp g').comp F'.toContinuousMap.curry.continuous
      source' := _root_.ContinuousMap.ext fun a ↦ F'.apply_zero (g' a)
      target' := _root_.ContinuousMap.ext fun a ↦ F'.apply_one (g' a) }
  let Φ₁ : C(RelMap K X A (ψ.invFun.comp g'), RelMap K Y A g') :=
    (HasHomotopyExtensionProperty.relMapHomotopyEquivOfPath hA hAc Γ').toFun.comp
      (RelMap.mapContinuousMap ψ.toFun)
  have hL₁ : (Φ₁.comp (RelMap.mapContinuousMap ψ.invFun)).Homotopic
      (_root_.ContinuousMap.id (RelMap K Y A g')) :=
    relMapHomotopyEquivOfPath_comp_map_homotopic hA hAc F' g'
  have hK : ((Φ₁.comp T₀.invFun).comp Φ₀).Homotopic
      (_root_.ContinuousMap.id (RelMap K Y A g')) := by
    have hmid :
        (Φ₁.comp ((T₀.invFun.comp T₀.toFun).comp (RelMap.mapContinuousMap ψ.invFun))).Homotopic
          (Φ₁.comp (RelMap.mapContinuousMap ψ.invFun)) := by
      simpa only [_root_.ContinuousMap.id_comp] using
        (_root_.ContinuousMap.Homotopic.refl Φ₁).comp
          (T₀.left_inv.comp
            (_root_.ContinuousMap.Homotopic.refl (RelMap.mapContinuousMap ψ.invFun)))
    exact hmid.trans hL₁
  { toFun := RelMap.mapContinuousMap ψ.toFun
    invFun := Φ₀
    left_inv := hL₀
    right_inv := _root_.ContinuousMap.Homotopic.comp_homotopic_id_of_comp_homotopic_id hL₀ hK }

/-- Forward-map formula for `PaperLib.HasHomotopyExtensionProperty.relMapHomotopyEquiv`. -/
theorem HasHomotopyExtensionProperty.relMapHomotopyEquiv_def [LocallyCompactSpace K] {A : Set K}
    (hA : TauCeti.HasHomotopyExtensionProperty A) (hAc : IsClosed A) (ψ : X ≃ₕ Y) (g : C(A, X)) :
    (HasHomotopyExtensionProperty.relMapHomotopyEquiv hA hAc ψ g).toFun =
      RelMap.mapContinuousMap ψ.toFun := (rfl)

@[simp, grind =]
theorem HasHomotopyExtensionProperty.relMapHomotopyEquiv_apply [LocallyCompactSpace K] {A : Set K}
    (hA : TauCeti.HasHomotopyExtensionProperty A) (hAc : IsClosed A) (ψ : X ≃ₕ Y) (g : C(A, X))
    (f : RelMap K X A g) :
    HasHomotopyExtensionProperty.relMapHomotopyEquiv hA hAc ψ g f = RelMap.map ψ.toFun f := (rfl)

/-- NDR-pair form of target homotopy invariance on relative extension spaces. -/
noncomputable def NDRPair.relMapHomotopyEquiv [LocallyCompactSpace K] {A : Set K}
    (N : TauCeti.NDRPair A) (ψ : X ≃ₕ Y) (g : C(A, X)) :
    RelMap K X A g ≃ₕ RelMap K Y A (ψ.toFun.comp g) :=
  HasHomotopyExtensionProperty.relMapHomotopyEquiv N.hasHomotopyExtensionProperty N.isClosed ψ g

/-- Definitional formula for `PaperLib.NDRPair.relMapHomotopyEquiv`. -/
theorem NDRPair.relMapHomotopyEquiv_def [LocallyCompactSpace K] {A : Set K}
    (N : TauCeti.NDRPair A) (ψ : X ≃ₕ Y) (g : C(A, X)) :
    NDRPair.relMapHomotopyEquiv (K := K) N ψ g =
      HasHomotopyExtensionProperty.relMapHomotopyEquiv
        N.hasHomotopyExtensionProperty N.isClosed ψ g := (rfl)

@[simp, grind =] theorem NDRPair.relMapHomotopyEquiv_apply [LocallyCompactSpace K] {A : Set K}
    (N : TauCeti.NDRPair A) (ψ : X ≃ₕ Y) (g : C(A, X)) (f : RelMap K X A g) :
    NDRPair.relMapHomotopyEquiv N ψ g f = RelMap.map ψ.toFun f := (rfl)

/-- **Homotopy invariance of based mapping spaces under unbased target homotopy equivalences.**
When `K` is locally compact and `{b₀} ⊆ K` is closed and has the homotopy extension property, every
unbased homotopy equivalence `ψ : X ≃ₕ Y` and point `x₀ : X` induce a homotopy equivalence
`TauCeti.BasedMap K X b₀ x₀ ≃ₕ TauCeti.BasedMap K Y b₀ (ψ x₀)` acting by postcomposition with
`ψ`. -/
noncomputable def HasHomotopyExtensionProperty.basedMapHomotopyEquiv [LocallyCompactSpace K]
    {b₀ : K} (hb : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set K))
    (hbc : IsClosed ({b₀} : Set K)) (ψ : X ≃ₕ Y) (x₀ : X) :
    TauCeti.BasedMap K X b₀ x₀ ≃ₕ TauCeti.BasedMap K Y b₀ (ψ x₀) :=
  ((RelMap.singletonHomeomorphBasedMap b₀ x₀).symm.toHomotopyEquiv.trans
    (HasHomotopyExtensionProperty.relMapHomotopyEquiv hb hbc ψ
      (_root_.ContinuousMap.const ({b₀} : Set K) x₀))).trans
    (RelMap.singletonHomeomorphBasedMap b₀ (ψ x₀)).toHomotopyEquiv

/-- Definitional formula for `PaperLib.HasHomotopyExtensionProperty.basedMapHomotopyEquiv`. -/
theorem HasHomotopyExtensionProperty.basedMapHomotopyEquiv_def [LocallyCompactSpace K] {b₀ : K}
    (hb : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set K)) (hbc : IsClosed ({b₀} : Set K))
    (ψ : X ≃ₕ Y) (x₀ : X) :
    HasHomotopyExtensionProperty.basedMapHomotopyEquiv hb hbc ψ x₀ =
      ((RelMap.singletonHomeomorphBasedMap b₀ x₀).symm.toHomotopyEquiv.trans
        (HasHomotopyExtensionProperty.relMapHomotopyEquiv hb hbc ψ
          (_root_.ContinuousMap.const ({b₀} : Set K) x₀))).trans
        (RelMap.singletonHomeomorphBasedMap b₀ (ψ x₀)).toHomotopyEquiv := (rfl)

@[simp, grind =]
theorem HasHomotopyExtensionProperty.basedMapHomotopyEquiv_apply [LocallyCompactSpace K] {b₀ : K}
    (hb : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set K)) (hbc : IsClosed ({b₀} : Set K))
    (ψ : X ≃ₕ Y) (x₀ : X) (f : TauCeti.BasedMap K X b₀ x₀) :
    HasHomotopyExtensionProperty.basedMapHomotopyEquiv hb hbc ψ x₀ f =
      TauCeti.BasedMap.map ψ.toFun rfl f :=
  Subtype.ext (_root_.ContinuousMap.ext fun k ↦ (TauCeti.BasedMap.map_apply ψ.toFun rfl f k).symm)

/-- NDR-pair form of target homotopy invariance for based mapping spaces. -/
noncomputable def NDRPair.basedMapHomotopyEquiv [LocallyCompactSpace K] {b₀ : K}
    (N : TauCeti.NDRPair ({b₀} : Set K)) (ψ : X ≃ₕ Y) (x₀ : X) :
    TauCeti.BasedMap K X b₀ x₀ ≃ₕ TauCeti.BasedMap K Y b₀ (ψ x₀) :=
  HasHomotopyExtensionProperty.basedMapHomotopyEquiv N.hasHomotopyExtensionProperty N.isClosed ψ x₀

/-- Definitional formula for `PaperLib.NDRPair.basedMapHomotopyEquiv`. -/
theorem NDRPair.basedMapHomotopyEquiv_def [LocallyCompactSpace K] {b₀ : K}
    (N : TauCeti.NDRPair ({b₀} : Set K)) (ψ : X ≃ₕ Y) (x₀ : X) :
    NDRPair.basedMapHomotopyEquiv N ψ x₀ =
      HasHomotopyExtensionProperty.basedMapHomotopyEquiv
        N.hasHomotopyExtensionProperty N.isClosed ψ x₀ := (rfl)

@[simp, grind =] theorem NDRPair.basedMapHomotopyEquiv_apply [LocallyCompactSpace K] {b₀ : K}
    (N : TauCeti.NDRPair ({b₀} : Set K)) (ψ : X ≃ₕ Y) (x₀ : X) (f : TauCeti.BasedMap K X b₀ x₀) :
    NDRPair.basedMapHomotopyEquiv N ψ x₀ f = TauCeti.BasedMap.map ψ.toFun rfl f :=
  HasHomotopyExtensionProperty.basedMapHomotopyEquiv_apply
    N.hasHomotopyExtensionProperty N.isClosed ψ x₀ f

/-- Every unbased homotopy equivalence `ψ : X ≃ₕ Y` induces a homotopy equivalence
`TauCeti.BasedMap S^k X s₀ x₀ ≃ₕ TauCeti.BasedMap S^k Y s₀ (ψ x₀)` for all `k : ℕ` (including
`k = 0`) and every basepoint `s₀ ∈ S^k` and `x₀ : X`. -/
noncomputable def basedMapSphereHomotopyEquiv (k : ℕ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (ψ : X ≃ₕ Y) (x₀ : X) :
    TauCeti.BasedMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x₀ ≃ₕ
      TauCeti.BasedMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) Y s₀ (ψ x₀) :=
  NDRPair.basedMapHomotopyEquiv (NDRPair.singletonSphere s₀) ψ x₀

/-- Definitional formula for `PaperLib.basedMapSphereHomotopyEquiv`. -/
theorem basedMapSphereHomotopyEquiv_def (k : ℕ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (ψ : X ≃ₕ Y) (x₀ : X) :
    basedMapSphereHomotopyEquiv k s₀ ψ x₀ =
      NDRPair.basedMapHomotopyEquiv (NDRPair.singletonSphere s₀) ψ x₀ := (rfl)

@[simp, grind =] theorem basedMapSphereHomotopyEquiv_apply (k : ℕ)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (ψ : X ≃ₕ Y) (x₀ : X)
    (f : TauCeti.BasedMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x₀) :
    basedMapSphereHomotopyEquiv k s₀ ψ x₀ f = TauCeti.BasedMap.map ψ.toFun rfl f :=
  NDRPair.basedMapHomotopyEquiv_apply (NDRPair.singletonSphere s₀) ψ x₀ f

end TargetHomotopyInvariance

/-! ### Pointedly contractible domains and non-vacuity / sharpness witnesses -/

section PointedlyContractible

private theorem continuous_precomp_prod_aux {P A B X : Type*} [TopologicalSpace P]
    [LocallyCompactSpace P] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (H : C(P × A, B)) :
    Continuous (fun q : P × C(B, X) ↦ q.2.comp (H.curry q.1)) := by
  simp_rw [continuous_iff_continuousAt, ContinuousAt, _root_.ContinuousMap.tendsto_nhds_compactOpen]
  rintro ⟨p₀, f₀⟩ K hK U hU hKU
  obtain ⟨S, V, hS, _, hpS, hKV, hSV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := p₀)) hK
      ((hU.preimage f₀.continuous).preimage H.continuous) (by
        rintro ⟨p, a⟩ ⟨hp, ha⟩
        rw [mem_singleton_iff] at hp; subst hp; exact hKU ha)
  obtain ⟨J, hJc, hpJ, hJS⟩ := exists_compact_subset hS (hpS rfl)
  have hMc : IsCompact (H '' (J ×ˢ K)) := (hJc.prod hK).image H.continuous
  have hMU : MapsTo f₀ (H '' (J ×ˢ K)) U := by
    rintro _ ⟨⟨p, a⟩, ⟨hp, ha⟩, rfl⟩
    exact hSV ⟨hJS hp, hKV ha⟩
  refine Filter.eventually_of_mem (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hpJ)
    (_root_.ContinuousMap.eventually_mapsTo hMc hU hMU)) ?_
  rintro ⟨p, f⟩ ⟨hp, hf⟩ a ha
  exact hf ⟨(p, a), ⟨hp, ha⟩, rfl⟩

/-- If `(B, b₀)` is pointedly contractible in the sense that `ContinuousMap.id B` is homotopic to
`ContinuousMap.const B b₀` relative to `{b₀}`, then `TauCeti.BasedMap B X b₀ x₀` is contractible
for every topological space `X` and `x₀ : X`, without any local compactness or separation
assumption on `B` or `X`. -/
theorem BasedMap.contractibleSpace_of_id_homotopicRel_const {B : Type u} {X : Type v}
    [TopologicalSpace B] [TopologicalSpace X] {b₀ : B}
    (hB : (_root_.ContinuousMap.id B).HomotopicRel (_root_.ContinuousMap.const B b₀) {b₀})
    (x₀ : X) :
    ContractibleSpace (TauCeti.BasedMap B X b₀ x₀) := by
  obtain ⟨H⟩ := hB
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_root_.ContinuousMap.const B x₀, rfl⟩, ⟨{
    toFun := fun q ↦ ⟨q.2.1.comp (H.toContinuousMap.curry q.1),
      (congrArg q.2.1 (H.eq_fst q.1 (rfl : b₀ ∈ ({b₀} : Set B)))).trans q.2.2⟩
    continuous_toFun := ((continuous_precomp_prod_aux H.toContinuousMap).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun f ↦
      Subtype.ext (_root_.ContinuousMap.ext fun b ↦ congrArg f.1 (H.apply_zero b))
    map_one_left := fun f ↦ Subtype.ext (_root_.ContinuousMap.ext fun b ↦
      (congrArg f.1 (H.apply_one b)).trans f.2) }⟩⟩

/-- If `B` is unpointedly contractible and `{b₀} ⊆ B` has the homotopy extension property, then
`ContinuousMap.id B` is homotopic to `ContinuousMap.const B b₀` relative to `{b₀}`. -/
theorem HasHomotopyExtensionProperty.id_homotopicRel_const_of_contractibleSpace {B : Type u}
    [TopologicalSpace B] [ContractibleSpace B] {b₀ : B}
    (hb : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set B)) :
    (_root_.ContinuousMap.id B).HomotopicRel (_root_.ContinuousMap.const B b₀) {b₀} := by
  obtain ⟨h⟩ := ContractibleSpace.hequiv B ({b₀} : Set B)
  have huniv :
      TauCeti.HasHomotopyExtensionProperty ({(⟨b₀, rfl⟩ : ({b₀} : Set B))} : Set ({b₀} : Set B)) :=
    by
      convert isClopen_univ.hasHomotopyExtensionProperty using 1
      ext z
      simp [Subsingleton.elim z ⟨b₀, rfl⟩]
  obtain ⟨g, hg, hgh, -⟩ :=
    hb.exists_basedInverse_homotopicRel huniv h (Subsingleton.elim _ _)
  have hconst : g.comp h.toFun = _root_.ContinuousMap.const B b₀ :=
    _root_.ContinuousMap.ext fun b ↦ (congrArg g (Subsingleton.elim (h b) ⟨b₀, rfl⟩)).trans hg
  exact hconst ▸ hgh.symm

/-- If `B` is contractible and `{b₀} ⊆ B` has the homotopy extension property, then
`TauCeti.BasedMap B X b₀ x₀` is contractible for every topological space `X` and `x₀ : X`. -/
theorem HasHomotopyExtensionProperty.contractibleSpace_basedMap {B : Type u} {X : Type v}
    [TopologicalSpace B] [ContractibleSpace B] [TopologicalSpace X] {b₀ : B}
    (hb : TauCeti.HasHomotopyExtensionProperty ({b₀} : Set B)) (x₀ : X) :
    ContractibleSpace (TauCeti.BasedMap B X b₀ x₀) :=
  BasedMap.contractibleSpace_of_id_homotopicRel_const
    (HasHomotopyExtensionProperty.id_homotopicRel_const_of_contractibleSpace hb) x₀

/-- The unit interval `I` is pointedly contractible to `0 : I` relative to `{0}`. -/
theorem id_homotopicRel_const_zero_unitInterval :
    (_root_.ContinuousMap.id I).HomotopicRel (_root_.ContinuousMap.const I (0 : I)) {(0 : I)} :=
  ⟨{ toFun := fun p ↦ σ p.1 * p.2
     continuous_toFun := by fun_prop
     map_zero_left := fun s ↦ by simp
     map_one_left := fun s ↦ by simp
     prop' := fun t s hs ↦ by simp [mem_singleton_iff.1 hs] }⟩

/-- Positive witness: the based path space `TauCeti.BasedMap I X 0 x₀` of paths in `X` starting at
`x₀` is contractible for every topological space `X` and `x₀ : X`. -/
scoped instance BasedMap.instContractibleSpaceUnitIntervalZero {X : Type v} [TopologicalSpace X]
    (x₀ : X) : ContractibleSpace (TauCeti.BasedMap I X 0 x₀) :=
  BasedMap.contractibleSpace_of_id_homotopicRel_const id_homotopicRel_const_zero_unitInterval x₀

/-- Positive witness exercising basepoint cofibration upgrade: for any real normed space `E` and any
basepoint `v₀ : E`, `TauCeti.BasedMap E X v₀ x₀` is contractible for every topological space `X`
and `x₀ : X`. -/
theorem BasedMap.contractibleSpace_normed {E : Type u} {X : Type v} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (v₀ : E) (x₀ : X) :
    ContractibleSpace (TauCeti.BasedMap E X v₀ x₀) :=
  HasHomotopyExtensionProperty.contractibleSpace_basedMap
    (hasHomotopyExtensionProperty_singleton_normed v₀) x₀

/-- Sharpness witness: `TauCeti.BasedMap Circle Circle 1 1` is not contractible, because its
constant loop has winding degree `0` whereas `Circle.expLoop` has winding degree `1`. -/
theorem BasedMap.not_contractibleSpace_circle_one :
    ¬ ContractibleSpace (TauCeti.BasedMap Circle Circle 1 1) := by
  intro hc
  have hpath : ContractibleSpace (Path (1 : Circle) 1) :=
    (basedMapCircleOneHomeomorphPath (1 : Circle)).symm.toHomotopyEquiv.contractibleSpace
  obtain ⟨γ⟩ := PathConnectedSpace.joined (Path.refl (1 : Circle)) Circle.expLoop
  have hhom : (Path.refl (1 : Circle)).Homotopic Circle.expLoop :=
    ⟨{ toFun := fun p ↦ γ p.1 p.2
       continuous_toFun :=
         continuous_eval.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
       map_zero_left := fun t ↦ by simp
       map_one_left := fun t ↦ by simp
       prop' := fun s x hx ↦ by rcases hx with rfl | rfl <;> simp }⟩
  have hdeg := Circle.degree_eq_of_homotopic hhom
  rw [Circle.degree_refl, Circle.degree_expLoop] at hdeg
  exact zero_ne_one hdeg

end PointedlyContractible

end PaperLib
