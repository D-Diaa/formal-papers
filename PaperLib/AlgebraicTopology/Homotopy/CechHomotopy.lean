module

public import PaperLib.AlgebraicTopology.Homotopy.PointedCechCover
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Covering

import PaperLib.AlgebraicTopology.Homotopy.VisualBoundaryCech
import PaperLib.Geometry.Metric.BusemannSpace
import PaperLib.Geometry.Metric.CATZeroBoundary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.HomotopyEquiv

/-!
# Čech Homotopy Groups and the Fundamental Group at Infinity

This module defines pointed open covers (`TopologicalSpace.PointedOpenCover`), nerve bonding
homomorphisms, Čech homotopy groups `TopologicalSpace.CechHomotopyGroup` and
`TopologicalSpace.CechFundamentalGroup`, and the fundamental group at infinity
`Metric.FundamentalGroupAtInfinity` along a unit-speed geodesic ray (delegating nerve contiguity and
ray-tail transport to `PaperLib.AlgebraicTopology.Homotopy.PointedCechCover`), and establishes
unconditional vanishing on `ℝ`-trees, Conner and Fischer's visual-boundary isomorphism theorem for
proper `CAT(0)` spaces under standard Lean axioms, and sharpness counterexamples on the Euclidean
half-cylinder `S¹ × [0, ∞)` when the `CAT(0)` hypothesis is dropped.

## Main definitions

- `TopologicalSpace.PointedOpenCover`, `TopologicalSpace.PointedOpenCover.trivial`,
  `TopologicalSpace.PointedOpenCover.instInhabited`, `TopologicalSpace.PointedOpenCover.nerve`,
  `TopologicalSpace.PointedOpenCover.baseVertex`, `TopologicalSpace.PointedOpenCover.Refines`,
  `TopologicalSpace.PointedOpenCover.inter`,
  `TopologicalSpace.PointedOpenCover.bondingHomotopyGroup`,
  `TopologicalSpace.PointedOpenCover.bondingPiOne`, `TopologicalSpace.cechHomotopySubgroup`,
  `TopologicalSpace.CechHomotopyGroup`, `TopologicalSpace.cechFundamentalSubgroup`,
  `TopologicalSpace.CechFundamentalGroup`.
- `Metric.rayEscapeTime`, `Metric.rayComplementBasepoint`, `Metric.bondingAtInfinity`,
  `Metric.fundamentalGroupAtInfinitySubgroup`, `Metric.FundamentalGroupAtInfinity`.
- `Metric.HalfCylinder`, `Metric.halfCylinderBase`, `Metric.halfCylinderRay`, `Metric.iciPosRay`.
- `PaperLib.Metric.fundamentalGroupAtInfinityMulEquiv`,
  `PaperLib.Metric.connerFischerBoundaryEquiv`.

## Main results

- `TopologicalSpace.PointedOpenCover.Refines.refl`,
  `TopologicalSpace.PointedOpenCover.Refines.trans`,
  `TopologicalSpace.PointedOpenCover.inter_refines_left`,
  `TopologicalSpace.PointedOpenCover.inter_refines_right`,
  `TopologicalSpace.PointedOpenCover.bondingHomotopyGroup_refl`,
  `TopologicalSpace.PointedOpenCover.bondingHomotopyGroup_trans`,
  `TopologicalSpace.PointedOpenCover.bondingPiOne_refl`,
  `TopologicalSpace.PointedOpenCover.bondingPiOne_trans`,
  `TopologicalSpace.subsingleton_cechHomotopyGroup_of_subsingleton`,
  `TopologicalSpace.subsingleton_cechFundamentalGroup_of_subsingleton`.
- `Metric.rayEscapeTime_nonneg`, `Metric.not_mem_of_rayEscapeTime_le`, `Metric.rayEscapeTime_mono`,
  `Metric.bondingAtInfinity_refl`, `Metric.bondingAtInfinity_trans`.
- `Metric.subsingleton_fundamentalGroupAtInfinity_of_isRealTree`,
  `Metric.injective_of_isRealTree`: vanishing of `FundamentalGroupAtInfinity` on `ℝ`-trees.
- `Metric.conner_fischer_boundary_cech_iso`: unconditional Conner--Fischer visual-boundary
  isomorphism for proper `CAT(0)` spaces under standard Lean axioms.
- `Metric.iciPosRay_apply`, `Metric.nonempty_connerFischerMulEquiv_ici`: base case on `[0, ∞)`.
- `Metric.subsingleton_geodesicRay_halfCylinder`,
  `Metric.nontrivial_fundamentalGroupAtInfinity_halfCylinder`,
  `Metric.isEmpty_connerFischerMulEquiv_halfCylinder`: sharpness counterexample on `S¹ × [0, ∞)`.

## References

* G. R. Conner and H. Fischer, *The fundamental group of a visual boundary versus the fundamental
  group at infinity*, Topology Appl. **129** (2003), no. 1, 73–78,
  doi:10.1016/S0166-8641(02)00140-2, Corollary 3.7.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, Berlin (1999), Chapter II.8,
  ISBN 978-3-540-64324-1, doi:10.1007/978-3-662-12494-9.
-/

public section

open Set Topology ContinuousMap

namespace TopologicalSpace

universe u

/-- A **pointed open cover** of `(X, x₀)` consists of an index type `Idx : Type u`, a distinguished
base index `base : Idx`, and nonempty open sets `sets i ⊆ X` covering `X` with `x₀ ∈ sets base`. -/
structure PointedOpenCover (X : Type u) [TopologicalSpace X] (x₀ : X) : Type (u + 1) where
  /-- Cover index type. -/
  Idx : Type u
  /-- Distinguished index whose open set contains `x₀`. -/
  base : Idx
  /-- Underlying family of open sets. -/
  sets : Idx → Set X
  /-- Openness of each cover member. -/
  isOpen_sets : ∀ i, IsOpen (sets i)
  /-- Nonemptiness of each cover member. -/
  nonempty_sets : ∀ i, (sets i).Nonempty
  /-- Basepoint membership `x₀ ∈ sets base`. -/
  mem_base : x₀ ∈ sets base
  /-- Global covering condition. -/
  iUnion_eq_univ : (⋃ i, sets i) = Set.univ

namespace PointedOpenCover

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

private def toCechOpenCover (U : PointedOpenCover X x₀) :
    PaperLib.TopologicalSpace.CechOpenCover X x₀ where
  Idx := U.Idx
  base := U.base
  sets := U.sets
  isOpen_sets := U.isOpen_sets
  nonempty_sets := U.nonempty_sets
  mem_base := U.mem_base
  iUnion_eq_univ := U.iUnion_eq_univ

private def ofCechOpenCover (U : PaperLib.TopologicalSpace.CechOpenCover X x₀) :
    PointedOpenCover X x₀ where
  Idx := U.Idx
  base := U.base
  sets := U.sets
  isOpen_sets := U.isOpen_sets
  nonempty_sets := U.nonempty_sets
  mem_base := U.mem_base
  iUnion_eq_univ := U.iUnion_eq_univ

variable (X x₀) in
/-- Single-element pointed open cover `(PUnit, unit, Set.univ)` of `(X, x₀)`. -/
abbrev trivial : PointedOpenCover X x₀ where
  Idx := PUnit.{u + 1}
  base := PUnit.unit
  sets _ := Set.univ
  isOpen_sets _ := isOpen_univ
  nonempty_sets _ := ⟨x₀, mem_univ x₀⟩
  mem_base := mem_univ x₀
  iUnion_eq_univ := iUnion_const Set.univ

variable (X x₀) in
instance instInhabited : Inhabited (PointedOpenCover X x₀) :=
  ⟨trivial X x₀⟩

/-- Nerve `N(U)` of a pointed open cover as an `AbstractSimplicialComplex` on `U.Idx`. -/
abbrev nerve (U : PointedOpenCover X x₀) : AbstractSimplicialComplex U.Idx :=
  AbstractSimplicialComplex.nerve U.sets U.nonempty_sets

/-- Distinguished base vertex `vertex U.nerve U.base` in the geometric realization `|N(U)|`. -/
noncomputable abbrev baseVertex (U : PointedOpenCover X x₀) : U.nerve.Realization :=
  AbstractSimplicialComplex.vertex U.nerve U.base

/-- A pointed open cover `V` **refines** `U` if there exists a pointed map `φ : V.Idx → U.Idx`
with `φ V.base = U.base` and `V.sets j ⊆ U.sets (φ j)` for every `j : V.Idx`. -/
def Refines (V U : PointedOpenCover X x₀) : Prop :=
  ∃ φ : V.Idx → U.Idx, φ V.base = U.base ∧ ∀ j : V.Idx, V.sets j ⊆ U.sets (φ j)

/-- Pointed refinement is reflexive. -/
theorem Refines.refl (U : PointedOpenCover X x₀) : U.Refines U :=
  ⟨id, rfl, fun _ ↦ Subset.rfl⟩

/-- Pointed refinement is transitive. -/
theorem Refines.trans {W V U : PointedOpenCover X x₀}
    (hWV : W.Refines V) (hVU : V.Refines U) : W.Refines U := by
  obtain ⟨φ, hφ0, hφ⟩ := hWV
  obtain ⟨ψ, hψ0, hψ⟩ := hVU
  exact ⟨ψ ∘ φ, by simp [hφ0, hψ0], fun k ↦ (hφ k).trans (hψ (φ k))⟩

/-- Common pointed refinement `U ∧ V` indexed by pairs `(i, j)` with nonempty intersection
`U.sets i ∩ V.sets j`. -/
def inter (U V : PointedOpenCover X x₀) : PointedOpenCover X x₀ where
  Idx := { p : U.Idx × V.Idx // (U.sets p.1 ∩ V.sets p.2).Nonempty }
  base := ⟨(U.base, V.base), ⟨x₀, U.mem_base, V.mem_base⟩⟩
  sets p := U.sets p.1.1 ∩ V.sets p.1.2
  isOpen_sets p := (U.isOpen_sets p.1.1).inter (V.isOpen_sets p.1.2)
  nonempty_sets p := p.2
  mem_base := ⟨U.mem_base, V.mem_base⟩
  iUnion_eq_univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hxU : x ∈ ⋃ i, U.sets i := U.iUnion_eq_univ.symm ▸ mem_univ x
    have hxV : x ∈ ⋃ j, V.sets j := V.iUnion_eq_univ.symm ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxV
    exact ⟨⟨(i, j), ⟨x, hi, hj⟩⟩, hi, hj⟩

/-- `U.inter V` refines `U`. -/
theorem inter_refines_left (U V : PointedOpenCover X x₀) : (U.inter V).Refines U :=
  ⟨fun p ↦ p.1.1, rfl, fun _ ↦ inter_subset_left⟩

/-- `U.inter V` refines `V`. -/
theorem inter_refines_right (U V : PointedOpenCover X x₀) : (U.inter V).Refines V :=
  ⟨fun p ↦ p.1.2, rfl, fun _ ↦ inter_subset_right⟩

section NerveBonding

private theorem toCechOpenCover_refines {V U : PointedOpenCover X x₀} (h : V.Refines U) :
    V.toCechOpenCover.Refines U.toCechOpenCover :=
  (PaperLib.TopologicalSpace.CechOpenCover.refines_iff _ _).mpr h

private theorem ofCechOpenCover_refines
    {V U : PaperLib.TopologicalSpace.CechOpenCover X x₀} (h : V.Refines U) :
    (PointedOpenCover.ofCechOpenCover V).Refines (PointedOpenCover.ofCechOpenCover U) :=
  (PaperLib.TopologicalSpace.CechOpenCover.refines_iff _ _).mp h

/-- Canonical bonding homomorphism `π_{n+1}(|N(V)|, *_V) →* π_{n+1}(|N(U)|, *_U)` induced by a
pointed cover refinement `V.Refines U`. -/
noncomputable def bondingHomotopyGroup (n : ℕ) {V U : PointedOpenCover X x₀}
    (h : V.Refines U) :
    HomotopyGroup (Fin (n + 1)) V.nerve.Realization V.baseVertex →*
      HomotopyGroup (Fin (n + 1)) U.nerve.Realization U.baseVertex :=
  PaperLib.TopologicalSpace.CechOpenCover.bondingHomotopyGroup n
    (V := V.toCechOpenCover) (U := U.toCechOpenCover) (toCechOpenCover_refines h)

/-- `bondingHomotopyGroup` sends the reflexive refinement to the identity homomorphism. -/
theorem bondingHomotopyGroup_refl (n : ℕ) (U : PointedOpenCover X x₀) :
    bondingHomotopyGroup n (Refines.refl U) =
      MonoidHom.id (HomotopyGroup (Fin (n + 1)) U.nerve.Realization U.baseVertex) :=
  PaperLib.TopologicalSpace.CechOpenCover.bondingHomotopyGroup_refl n U.toCechOpenCover

/-- `bondingHomotopyGroup` is functorial under composition of pointed refinements. -/
theorem bondingHomotopyGroup_trans (n : ℕ) {W V U : PointedOpenCover X x₀}
    (hWV : W.Refines V) (hVU : V.Refines U) :
    bondingHomotopyGroup n (hWV.trans hVU) =
      (bondingHomotopyGroup n hVU).comp (bondingHomotopyGroup n hWV) :=
  PaperLib.TopologicalSpace.CechOpenCover.bondingHomotopyGroup_trans n
    (W := W.toCechOpenCover) (V := V.toCechOpenCover) (U := U.toCechOpenCover)
    (toCechOpenCover_refines hWV) (toCechOpenCover_refines hVU)

/-- Canonical bonding homomorphism `π₁(|N(V)|, *_V) →* π₁(|N(U)|, *_U)` induced by a pointed cover
refinement `V.Refines U`. -/
noncomputable def bondingPiOne {V U : PointedOpenCover X x₀} (h : V.Refines U) :
    FundamentalGroup V.nerve.Realization V.baseVertex →*
      FundamentalGroup U.nerve.Realization U.baseVertex :=
  PaperLib.TopologicalSpace.CechOpenCover.bondingPiOne
    (V := V.toCechOpenCover) (U := U.toCechOpenCover) (toCechOpenCover_refines h)

/-- `bondingPiOne` sends the reflexive refinement to the identity homomorphism. -/
theorem bondingPiOne_refl (U : PointedOpenCover X x₀) :
    bondingPiOne (Refines.refl U) =
      MonoidHom.id (FundamentalGroup U.nerve.Realization U.baseVertex) :=
  PaperLib.TopologicalSpace.CechOpenCover.bondingPiOne_refl U.toCechOpenCover

/-- `bondingPiOne` is functorial under composition of pointed refinements. -/
theorem bondingPiOne_trans {W V U : PointedOpenCover X x₀}
    (hWV : W.Refines V) (hVU : V.Refines U) :
    bondingPiOne (hWV.trans hVU) = (bondingPiOne hVU).comp (bondingPiOne hWV) :=
  PaperLib.TopologicalSpace.CechOpenCover.bondingPiOne_trans
    (W := W.toCechOpenCover) (V := V.toCechOpenCover) (U := U.toCechOpenCover)
    (toCechOpenCover_refines hWV) (toCechOpenCover_refines hVU)

end NerveBonding
end PointedOpenCover

/-- Inverse-limit subgroup of coherent threads in `∏_U π_{n+1}(|N(U)|, *_U)`. -/
noncomputable def cechHomotopySubgroup (n : ℕ) (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subgroup (∀ U : PointedOpenCover X x₀,
      HomotopyGroup (Fin (n + 1)) U.nerve.Realization U.baseVertex) where
  carrier := { s | ∀ ⦃V U : PointedOpenCover X x₀⦄ (h : V.Refines U),
    PointedOpenCover.bondingHomotopyGroup n h (s V) = s U }
  one_mem' _ _ _ := map_one _
  mul_mem' ha hb _ _ h := by simp only [Pi.mul_apply, map_mul, ha h, hb h]
  inv_mem' ha _ _ h := by simp only [Pi.inv_apply, map_inv, ha h]

/-- The `(n + 1)`-st **Čech homotopy group** `π̌_{n+1}(X, x₀)`. -/
abbrev CechHomotopyGroup (n : ℕ) (X : Type u) [TopologicalSpace X] (x₀ : X) : Type (u + 1) :=
  cechHomotopySubgroup n X x₀

/-- Inverse-limit subgroup of coherent threads in `∏_U π₁(|N(U)|, *_U)`. -/
noncomputable def cechFundamentalSubgroup (X : Type u) [TopologicalSpace X] (x₀ : X) :
    Subgroup (∀ U : PointedOpenCover X x₀,
      FundamentalGroup U.nerve.Realization U.baseVertex) where
  carrier := { s | ∀ ⦃V U : PointedOpenCover X x₀⦄ (h : V.Refines U),
    PointedOpenCover.bondingPiOne h (s V) = s U }
  one_mem' _ _ _ := map_one _
  mul_mem' ha hb _ _ h := by simp only [Pi.mul_apply, map_mul, ha h, hb h]
  inv_mem' ha _ _ h := by simp only [Pi.inv_apply, map_inv, ha h]

/-- The **Čech fundamental group** `π̌₁(X, x₀)`. -/
abbrev CechFundamentalGroup (X : Type u) [TopologicalSpace X] (x₀ : X) : Type (u + 1) :=
  cechFundamentalSubgroup X x₀

private noncomputable def cechHomotopyGroupEquiv (n : ℕ) (X : Type u) [TopologicalSpace X]
    (x₀ : X) :
    PaperLib.TopologicalSpace.CechCoverHomotopyGroup n X x₀ ≃* CechHomotopyGroup n X x₀ where
  toFun s := ⟨fun U ↦ s.1 U.toCechOpenCover, fun _ _ h ↦
    (PaperLib.TopologicalSpace.mem_cechCoverHomotopySubgroup_iff _).mp s.2
      (PointedOpenCover.toCechOpenCover_refines h)⟩
  invFun s := ⟨fun U ↦ s.1 (PointedOpenCover.ofCechOpenCover U),
    (PaperLib.TopologicalSpace.mem_cechCoverHomotopySubgroup_iff _).mpr fun _ _ h ↦
      s.2 (PointedOpenCover.ofCechOpenCover_refines h)⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  map_mul' _ _ := rfl

private noncomputable def cechFundamentalGroupEquiv (X : Type u) [TopologicalSpace X] (x₀ : X) :
    PaperLib.TopologicalSpace.CechCoverFundamentalGroup X x₀ ≃* CechFundamentalGroup X x₀ where
  toFun s := ⟨fun U ↦ s.1 U.toCechOpenCover, fun _ _ h ↦
    (PaperLib.TopologicalSpace.mem_cechCoverFundamentalSubgroup_iff _).mp s.2
      (PointedOpenCover.toCechOpenCover_refines h)⟩
  invFun s := ⟨fun U ↦ s.1 (PointedOpenCover.ofCechOpenCover U),
    (PaperLib.TopologicalSpace.mem_cechCoverFundamentalSubgroup_iff _).mpr fun _ _ h ↦
      s.2 (PointedOpenCover.ofCechOpenCover_refines h)⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  map_mul' _ _ := rfl

/-- On a subsingleton space `X`, every Čech homotopy group `CechHomotopyGroup n X x₀` is trivial. -/
theorem subsingleton_cechHomotopyGroup_of_subsingleton (n : ℕ) (X : Type u)
    [TopologicalSpace X] [Subsingleton X] (x₀ : X) :
    Subsingleton (CechHomotopyGroup n X x₀) :=
  have : Subsingleton (PaperLib.TopologicalSpace.CechCoverHomotopyGroup n X x₀) :=
    PaperLib.TopologicalSpace.subsingleton_cechCoverHomotopyGroup_of_subsingleton n X x₀
  (cechHomotopyGroupEquiv n X x₀).symm.toEquiv.subsingleton

/-- On a subsingleton space `X`, the Čech fundamental group `CechFundamentalGroup X x₀` is
trivial. -/
theorem subsingleton_cechFundamentalGroup_of_subsingleton (X : Type u)
    [TopologicalSpace X] [Subsingleton X] (x₀ : X) :
    Subsingleton (CechFundamentalGroup X x₀) :=
  have : Subsingleton (PaperLib.TopologicalSpace.CechCoverFundamentalGroup X x₀) :=
    PaperLib.TopologicalSpace.subsingleton_cechCoverFundamentalGroup_of_subsingleton X x₀
  (cechFundamentalGroupEquiv X x₀).symm.toEquiv.subsingleton

end TopologicalSpace

namespace Metric

open _root_.TopologicalSpace PaperLib.Metric

universe u

section PiOneAtInfinity

variable {X : Type u} [MetricSpace X] {x₀ : X}

/-- Canonical escape time `t_K(w) ≥ 1` beyond which the geodesic ray `w` stays outside `K ⊆ X`. -/
noncomputable def rayEscapeTime (w : GeodesicRay x₀) (K : Compacts X) : ℝ :=
  rayTailEscapeTime w K

/-- Escape time is always nonnegative (`0 ≤ rayEscapeTime w K`). -/
theorem rayEscapeTime_nonneg (w : GeodesicRay x₀) (K : Compacts X) :
    0 ≤ rayEscapeTime w K :=
  rayTailEscapeTime_nonneg w K

/-- For every compact `K ⊆ X` and `s ≥ rayEscapeTime w K`, `w s ∉ K`. -/
theorem not_mem_of_rayEscapeTime_le (w : GeodesicRay x₀) (K : Compacts X)
    {s : Ici (0 : ℝ)} (hs : rayEscapeTime w K ≤ (s : ℝ)) :
    w s ∉ (K : Set X) :=
  not_mem_of_rayTailEscapeTime_le w K hs

/-- Escape times are monotone under inclusion of compact sets `K₁ ≤ K₂`. -/
theorem rayEscapeTime_mono (w : GeodesicRay x₀) {K₁ K₂ : Compacts X} (h : K₁ ≤ K₂) :
    rayEscapeTime w K₁ ≤ rayEscapeTime w K₂ :=
  rayTailEscapeTime_mono w h

/-- Canonical basepoint `w (rayEscapeTime w K)` in the complement `(K : Set X)ᶜ`. -/
noncomputable abbrev rayComplementBasepoint (w : GeodesicRay x₀) (K : Compacts X) :
    ↥((K : Set X)ᶜ) :=
  ⟨w ⟨rayEscapeTime w K, mem_Ici.mpr (rayEscapeTime_nonneg w K)⟩,
    not_mem_of_rayEscapeTime_le w K le_rfl⟩

/-- Bonding homomorphism `π₁(X \ K₂, p_{K₂}(w)) →* π₁(X \ K₁, p_{K₁}(w))` induced by `K₁ ≤ K₂`. -/
noncomputable def bondingAtInfinity (w : GeodesicRay x₀) {K₁ K₂ : Compacts X} (h : K₁ ≤ K₂) :
    FundamentalGroup (↥((K₂ : Set X)ᶜ)) (rayComplementBasepoint w K₂) →*
      FundamentalGroup (↥((K₁ : Set X)ᶜ)) (rayComplementBasepoint w K₁) :=
  rayTailBonding w h

/-- `bondingAtInfinity` is the identity on `K ≤ K`. -/
theorem bondingAtInfinity_refl (w : GeodesicRay x₀) (K : Compacts X) :
    bondingAtInfinity w (le_rfl : K ≤ K) =
      MonoidHom.id (FundamentalGroup (↥((K : Set X)ᶜ)) (rayComplementBasepoint w K)) :=
  rayTailBonding_refl w K

/-- `bondingAtInfinity` is contravariantly functorial under `K₁ ≤ K₂ ≤ K₃`. -/
theorem bondingAtInfinity_trans (w : GeodesicRay x₀) {K₁ K₂ K₃ : Compacts X}
    (h₁₂ : K₁ ≤ K₂) (h₂₃ : K₂ ≤ K₃) :
    bondingAtInfinity w (h₁₂.trans h₂₃) =
      (bondingAtInfinity w h₁₂).comp (bondingAtInfinity w h₂₃) :=
  rayTailBonding_trans w h₁₂ h₂₃

variable (X) in
/-- Inverse-limit subgroup of coherent threads in `∏_{K : Compacts X} π₁(X \ K, p_K(w))`. -/
noncomputable def fundamentalGroupAtInfinitySubgroup (w : GeodesicRay x₀) :
    Subgroup (∀ K : Compacts X,
      FundamentalGroup (↥((K : Set X)ᶜ)) (rayComplementBasepoint w K)) :=
  rayTailPiOneSubgroup X w

variable (X) in
/-- The **fundamental group at infinity** `π₁^∞(X, w)` along a geodesic ray `w`. -/
abbrev FundamentalGroupAtInfinity (w : GeodesicRay x₀) : Type u :=
  fundamentalGroupAtInfinitySubgroup X w

end PiOneAtInfinity

section RealTreeAndConnerFischer

private theorem catZeroRadialFlow_mem_path_image_of_isRealTree {T : Type u} [MetricSpace T]
    [IsRealTree T] {p : T} (γ : Path p p) (t s : unitInterval) :
    let _ : TauCeti.IsCATZeroSpace T := IsRealTree.toIsCATZeroSpace
    catZeroRadialFlow p (t : ℝ) (γ s) ∈ range γ := by
  let _ : TauCeti.IsCATZeroSpace T := IsRealTree.toIsCATZeroSpace
  set m := catZeroRadialFlow p (t : ℝ) (γ s)
  by_cases hmp : m = p
  · exact ⟨0, by rw [γ.source]; exact hmp.symm⟩
  · by_contra hnot
    have hne : ∀ u : unitInterval, γ u ≠ m := fun u hu ↦ hnot ⟨u, hu⟩
    let U : Set (↥({m}ᶜ : Set T)) := { z | 0 < gromovProduct m p z.1 }
    have hU_open : IsOpen U := by
      let g : ↥({m}ᶜ : Set T) → ℝ := fun z ↦ (dist m p + dist m z.1 - dist p z.1) * (1 / 2)
      have hg : Continuous g :=
        (((continuous_const (y := dist m p)).add
          ((continuous_const (y := m)).dist continuous_subtype_val)).sub
          ((continuous_const (y := p)).dist continuous_subtype_val)).mul continuous_const
      exact isOpen_lt continuous_const (hg.congr fun z ↦ by
        dsimp only [g]; rw [gromovProduct_eq]; ring)
    have hUc_open : IsOpen Uᶜ := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hgp0 : gromovProduct m p z.1 ≤ 0 := not_lt.mp hz
      have hpos : 0 < dist m z.1 := dist_pos.mpr (Ne.symm z.2)
      filter_upwards [isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
        |>.mem_nhds (show dist z.1 z.1 < dist m z.1 by rw [dist_self]; exact hpos)] with y hy
      change ¬ (0 < gromovProduct m p y.1)
      push Not
      have hzy : 0 < gromovProduct m y.1 z.1 := by
        rw [gromovProduct_eq]
        have htri : dist m z.1 ≤ dist m y.1 + dist y.1 z.1 := dist_triangle m y.1 z.1
        linarith
      have hmin := IsRealTree.min_le_gromovProduct m p y.1 z.1
      rcases min_le_iff.mp (hmin.trans hgp0) with h1 | h2
      · exact h1
      · linarith
    let f : unitInterval → ↥({m}ᶜ : Set T) := fun u ↦ ⟨γ u, hne u⟩
    have hf_cont : Continuous f := Continuous.subtype_mk γ.continuous _
    have h0_mem : (0 : unitInterval) ∈ f ⁻¹' U := by
      change 0 < gromovProduct m p (γ 0)
      rw [γ.source, gromovProduct_eq, dist_self]
      linarith [dist_pos.mpr hmp]
    have hs_not : s ∉ f ⁻¹' U := by
      change ¬ (0 < gromovProduct m p (γ s))
      push Not
      have htI : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨t.2.1, t.2.2⟩
      have hd1 := dist_self_catZeroRadialFlow p (γ s) htI
      have hd2 := dist_catZeroRadialFlow_base p (γ s) htI
      rw [gromovProduct_eq, dist_comm m (γ s), dist_comm p (γ s), hd1, hd2]
      linarith
    have hclopen : IsClopen (f ⁻¹' U) :=
      ⟨(isOpen_compl_iff.mp hUc_open).preimage hf_cont, hU_open.preimage hf_cont⟩
    have huniv : f ⁻¹' U = Set.univ :=
      hclopen.eq_univ ⟨0, h0_mem⟩
    exact hs_not (huniv.symm ▸ mem_univ s)

/-- On every `ℝ`-tree `T`, the fundamental group at infinity `FundamentalGroupAtInfinity T w` is
trivial (`Subsingleton`). -/
theorem subsingleton_fundamentalGroupAtInfinity_of_isRealTree (T : Type u) [MetricSpace T]
    [IsRealTree T] {x₀ : T} (w : GeodesicRay x₀) :
    Subsingleton (FundamentalGroupAtInfinity T w) := by
  let _ : TauCeti.IsCATZeroSpace T := IsRealTree.toIsCATZeroSpace
  have hK : ∀ K : Compacts T,
      Subsingleton (FundamentalGroup (↥((K : Set T)ᶜ)) (rayComplementBasepoint w K)) := fun K ↦ by
    set p₀ := rayComplementBasepoint w K
    have hloop : ∀ γ : Path p₀ p₀, γ.Homotopic (Path.refl p₀) := fun γ ↦ by
      let γT : Path p₀.1 p₀.1 := γ.map continuous_subtype_val
      have hmem : ∀ q : unitInterval × unitInterval,
          catZeroRadialFlow p₀.1 (q.1 : ℝ) (γT q.2) ∈ ((K : Set T)ᶜ) := fun q ↦ by
        obtain ⟨u, hu⟩ := catZeroRadialFlow_mem_path_image_of_isRealTree γT q.1 q.2
        change catZeroRadialFlow p₀.1 (q.1 : ℝ) (γT q.2) ∉ (K : Set T)
        rw [← hu]
        exact (γ u).2
      refine ⟨{
        toFun := fun q ↦ ⟨catZeroRadialFlow p₀.1 (q.1 : ℝ) (γT q.2), hmem q⟩
        continuous_toFun := Continuous.subtype_mk
          ((continuous_catZeroRadialFlow_unitInterval p₀.1).comp
            (continuous_fst.prodMk (γT.continuous.comp continuous_snd))) hmem
        map_zero_left := fun s ↦ Subtype.ext (catZeroRadialFlow_zero p₀.1 (γ s).1)
        map_one_left := fun _ ↦ Subtype.ext (catZeroRadialFlow_one p₀.1 _)
        prop' := fun t s hs ↦ by
          rcases hs with rfl | rfl
          · apply Subtype.ext
            change catZeroRadialFlow p₀.1 (t : ℝ) (γT 0) = (γ 0).1
            rw [γT.source, γ.source, catZeroRadialFlow_self]
          · apply Subtype.ext
            change catZeroRadialFlow p₀.1 (t : ℝ) (γT 1) = (γ 1).1
            rw [γT.target, γ.target, catZeroRadialFlow_self] }⟩
    refine ⟨fun a b ↦ ?_⟩
    have hone : ∀ g : FundamentalGroup (↥((K : Set T)ᶜ)) p₀, g = 1 := fun g ↦ by
      rw [← FundamentalGroup.fromPath_mk_out g]
      have hg : Path.Homotopic.Quotient.mk g.toPath.out =
          Path.Homotopic.Quotient.mk (Path.refl p₀) := Quotient.sound (hloop g.toPath.out)
      rw [hg]
      rfl
    exact (hone a).trans (hone b).symm
  exact ⟨fun x y ↦ Subtype.ext (funext fun K ↦ Subsingleton.elim (x.1 K) (y.1 K))⟩

/-- Every group homomorphism out of `FundamentalGroupAtInfinity T w` on an `ℝ`-tree `T` is
injective. -/
theorem injective_of_isRealTree {T : Type u} [MetricSpace T] [IsRealTree T] {x₀ : T}
    (w : GeodesicRay x₀) {G : Type*} [Group G]
    (φ : FundamentalGroupAtInfinity T w →* G) : Function.Injective φ := by
  have := subsingleton_fundamentalGroupAtInfinity_of_isRealTree T w
  exact Function.injective_of_subsingleton φ

/-- **Conner--Fischer Visual Boundary Isomorphism Theorem** (G. R. Conner and H. Fischer, *The
fundamental group of a visual boundary versus the fundamental group at infinity*, Topology Appl. 129
(2003), no. 1, 73--78, DOI: 10.1016/S0166-8641(02)00140-2, Corollary 3.7): if `X` is a proper
`CAT(0)` metric space and `w : Metric.GeodesicRay x₀`, then `FundamentalGroupAtInfinity X w` is
isomorphic to `CechFundamentalGroup (Metric.GeodesicRay x₀) w` (without requiring path-connectivity,
local path-connectivity, or semilocally simple connectivity of `Metric.GeodesicRay x₀`).

Proved unconditionally under standard Lean axioms via
`PaperLib.Metric.visualBoundaryCechEquiv`. -/
theorem conner_fischer_boundary_cech_iso (X : Type u) [MetricSpace X] [ProperSpace X]
    [TauCeti.IsCATZeroSpace X] {x₀ : X} (w : GeodesicRay x₀) :
    Nonempty (FundamentalGroupAtInfinity X w ≃* CechFundamentalGroup (GeodesicRay x₀) w) :=
  ⟨(MulEquiv.refl _).trans
    ((PaperLib.Metric.visualBoundaryCechEquiv w).trans
      (_root_.TopologicalSpace.cechFundamentalGroupEquiv _ w))⟩

/-- Canonical positive ray `t ↦ t` on `[0, ∞) = Set.Ici (0 : ℝ)` based at `0`. -/
@[expose] noncomputable def iciPosRay : GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ)) :=
  ⟨⟨id, continuous_id⟩, rfl, fun _ _ ↦ rfl⟩

/-- Evaluation of `Metric.iciPosRay` at `t : Set.Ici (0 : ℝ)`. -/
@[simp]
theorem iciPosRay_apply (t : Ici (0 : ℝ)) : iciPosRay t = t := rfl

private theorem properSpace_of_isClosed {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {S : Set Y} (hS : IsClosed S) : ProperSpace S :=
  ⟨fun x r ↦ by
    have heq : (closedBall x r : Set S) = Subtype.val ⁻¹' closedBall x.1 r := rfl
    rw [heq]
    exact hS.isClosedEmbedding_subtypeVal.isCompact_preimage
      (ProperSpace.isCompact_closedBall x.1 r)⟩

private theorem subsingleton_geodesicRay_ici :
    Subsingleton (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) := by
  refine ⟨fun γ₁ γ₂ ↦ GeodesicRay.ext fun t ↦ Subtype.ext ?_⟩
  have h1 := γ₁.dist_apply_base t
  rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (γ₁ t).2] at h1
  have h2 := γ₂.dist_apply_base t
  rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (γ₂ t).2] at h2
  exact h1.trans h2.symm

/-- Unmarked base case of `conner_fischer_boundary_cech_iso` on the Euclidean half-line `[0, ∞)`
proved unconditionally under standard Lean axioms. -/
theorem nonempty_connerFischerMulEquiv_ici :
    ProperSpace (Ici (0 : ℝ)) ∧ TauCeti.IsCATZeroSpace (Ici (0 : ℝ)) ∧
    PathConnectedSpace (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) ∧
    LocallyPathConnectedSpace (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) ∧
    TauCeti.SemilocallySimplyConnectedSpace (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) ∧
    Nonempty (FundamentalGroupAtInfinity (Ici (0 : ℝ)) iciPosRay ≃*
      CechFundamentalGroup (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) iciPosRay) := by
  have hproper : ProperSpace (Ici (0 : ℝ)) := properSpace_of_isClosed isClosed_Ici
  have hgeod : TauCeti.IsGeodesicSpace (Ici (0 : ℝ)) := by
    refine ⟨fun x y ↦ ⟨fun t ↦
      let u : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
      ⟨(1 - u) * x.1 + u * y.1, by
        have hu := (projIcc (0 : ℝ) 1 zero_le_one t).2
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) x.2) (mul_nonneg hu.1 y.2)⟩, ?_⟩⟩
    refine
      { source := Subtype.ext (by simp)
        target := Subtype.ext (by simp)
        dist_eq := fun s hs t ht ↦ ?_ }
    change |((1 - (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) * x.1 +
        (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * y.1) -
      ((1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) * x.1 +
        (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) * y.1)| = |s - t| * |x.1 - y.1|
    rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
    have hring : ((1 - s) * x.1 + s * y.1) - ((1 - t) * x.1 + t * y.1) =
        -(s - t) * (x.1 - y.1) := by ring
    rw [hring, abs_mul, abs_neg]
  have hisom : Isometry (Subtype.val : Ici (0 : ℝ) → ℝ) := fun _ _ ↦ rfl
  have htree : IsRealTree (Ici (0 : ℝ)) :=
    { toIsGeodesicSpace := hgeod
      isGromovHyperbolicWith_zero :=
        hisom.isGromovHyperbolicWith Metric.isRealTree_real.isGromovHyperbolicWith_zero }
  have hcat : TauCeti.IsCATZeroSpace (Ici (0 : ℝ)) :=
    @IsRealTree.toIsCATZeroSpace (Ici (0 : ℝ)) _ htree
  have : Subsingleton (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) := subsingleton_geodesicRay_ici
  have : Nonempty (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) := ⟨iciPosRay⟩
  have : DiscreteTopology (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) :=
    discreteTopology_iff_forall_isOpen.mpr fun s ↦ by
      by_cases h : iciPosRay ∈ s
      · have hs : s = Set.univ :=
          eq_univ_of_forall fun r ↦ Subsingleton.elim r iciPosRay ▸ h
        rw [hs]; exact isOpen_univ
      · have hs : s = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun r hr ↦ h (Subsingleton.elim iciPosRay r ▸ hr)
        rw [hs]; exact isOpen_empty
  have hpath : PathConnectedSpace (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) :=
    inferInstance
  have hloc : LocallyPathConnectedSpace (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) :=
    inferInstance
  have hsemi : TauCeti.SemilocallySimplyConnectedSpace
      (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) :=
    ⟨fun r ↦ semilocallySimplyConnectedAt_def.mpr ⟨Set.univ, Filter.univ_mem, fun γ _ ↦ by
      have hγ : γ = Path.refl r := Path.ext (funext fun t ↦ Subsingleton.elim (γ t) (Path.refl r t))
      rw [hγ]⟩⟩
  have : Subsingleton (FundamentalGroupAtInfinity (Ici (0 : ℝ)) iciPosRay) :=
    @subsingleton_fundamentalGroupAtInfinity_of_isRealTree (Ici (0 : ℝ)) _ htree _ iciPosRay
  have : Subsingleton
      (CechFundamentalGroup (GeodesicRay (⟨0, le_rfl⟩ : Ici (0 : ℝ))) iciPosRay) :=
    subsingleton_cechFundamentalGroup_of_subsingleton _ iciPosRay
  refine ⟨hproper, hcat, hpath, hloc, hsemi, ⟨{
    toFun := fun _ ↦ 1
    invFun := fun _ ↦ 1
    left_inv := fun x ↦ Subsingleton.elim _ x
    right_inv := fun y ↦ Subsingleton.elim _ y
    map_mul' := fun _ _ ↦ (mul_one 1).symm }⟩⟩

section HalfCylinderCounterexample

/-- The flat Euclidean half-cylinder `S¹ × [0, ∞)` modeled as the closed upper half-subspace of
`WithLp 2 (UnitAddCircle × ℝ)`. -/
abbrev HalfCylinder : Type :=
  { p : WithLp 2 (UnitAddCircle × ℝ) // 0 ≤ (WithLp.ofLp p).2 }

private theorem isClosed_halfCylinderSet :
    IsClosed { p : WithLp 2 (UnitAddCircle × ℝ) | 0 ≤ (WithLp.ofLp p).2 } :=
  isClosed_le continuous_const (continuous_snd.comp (WithLp.homeomorphProd 2 _ _).continuous)

scoped instance instProperSpaceHalfCylinder : ProperSpace HalfCylinder := by
  have : ProperSpace (WithLp 2 (UnitAddCircle × ℝ)) := by
    refine ⟨fun x r ↦ ?_⟩
    let e := WithLp.homeomorphProd 2 UnitAddCircle ℝ
    have hsub : closedBall x r ⊆ e.symm '' (Set.univ ×ˢ closedBall (e x).2 (max 0 r)) := by
      intro y hy
      refine ⟨e y, ⟨mem_univ _, ?_⟩, e.symm_apply_apply y⟩
      rw [mem_closedBall, Real.dist_eq]
      have hd : dist y x ≤ max 0 r := (mem_closedBall.mp hy).trans (le_max_right 0 r)
      have hsq : ‖y - x‖ ^ 2 = ‖(WithLp.ofLp (y - x)).1‖ ^ 2 +
          ‖(WithLp.ofLp (y - x)).2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (y - x)
      have hle : |(e y).2 - (e x).2| ^ 2 ≤ ‖y - x‖ ^ 2 := by
        have h2 : ‖(WithLp.ofLp (y - x)).2‖ = |(e y).2 - (e x).2| := Real.norm_eq_abs _
        rw [hsq, h2]
        nlinarith [sq_nonneg ‖(WithLp.ofLp (y - x)).1‖]
      have habs : |(e y).2 - (e x).2| ≤ dist y x := by
        rw [dist_eq_norm, ← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hle
      exact habs.trans hd
    exact ((isCompact_univ.prod (ProperSpace.isCompact_closedBall _ _)).image
      e.symm.continuous).of_isClosed_subset isClosed_closedBall hsub
  exact properSpace_of_isClosed isClosed_halfCylinderSet

private theorem dist_sq_halfCylinder (p q : HalfCylinder) :
    dist p q ^ 2 =
      ‖(WithLp.ofLp p.1).1 - (WithLp.ofLp q.1).1‖ ^ 2 +
        ((WithLp.ofLp p.1).2 - (WithLp.ofLp q.1).2) ^ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

scoped instance instIsGeodesicSpaceHalfCylinder : TauCeti.IsGeodesicSpace HalfCylinder := by
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (WithLp.ofLp p.1).1
  obtain ⟨draw, hdraw⟩ := QuotientAddGroup.mk_surjective
    ((WithLp.ofLp q.1).1 - (WithLp.ofLp p.1).1)
  let b : ℝ := draw - round draw
  have hb_coe : (b : UnitAddCircle) = (WithLp.ofLp q.1).1 - (WithLp.ofLp p.1).1 := by
    dsimp only [b]
    rw [QuotientAddGroup.mk_sub, hdraw]
    have hint : ((round draw : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨round draw, by simp⟩
    rw [hint, sub_zero]
  have hb_abs : |b| = ‖(WithLp.ofLp q.1).1 - (WithLp.ofLp p.1).1‖ := by
    rw [← hdraw, UnitAddCircle.norm_eq]
  have hb_half : |b| ≤ 1 / 2 := by
    rw [hb_abs]
    simpa using AddCircle.norm_le_half_period (p := (1 : ℝ))
      (x := (WithLp.ofLp q.1).1 - (WithLp.ofLp p.1).1) one_ne_zero
  let γ : ℝ → HalfCylinder := fun t ↦
    let u : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
    ⟨WithLp.toLp 2 (((a + u * b : ℝ) : UnitAddCircle),
        (1 - u) * (WithLp.ofLp p.1).2 + u * (WithLp.ofLp q.1).2),
      by
        have hu := (projIcc (0 : ℝ) 1 zero_le_one t).2
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) p.2) (mul_nonneg hu.1 q.2)⟩
  refine ⟨γ,
    { source := Subtype.ext <| congrArg (WithLp.toLp 2) <| Prod.ext
        (by simp [projIcc_left, ha]) (by simp [projIcc_left])
      target := Subtype.ext <| congrArg (WithLp.toLp 2) <| Prod.ext
        (by simp [projIcc_right, ha, hb_coe]) (by simp [projIcc_right])
      dist_eq := fun s hs t ht ↦ ?_ }⟩
  have hsq : dist (γ s) (γ t) ^ 2 = (|s - t| * dist p q) ^ 2 := by
    rw [dist_sq_halfCylinder, mul_pow, sq_abs, dist_sq_halfCylinder]
    dsimp only [γ]
    rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
    have h1 : (((a + s * b : ℝ) : UnitAddCircle) - ((a + t * b : ℝ) : UnitAddCircle)) =
        (((s - t) * b : ℝ) : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_sub]; congr 1; ring
    have hst_le : |s - t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hnorm1 : ‖(((s - t) * b : ℝ) : UnitAddCircle)‖ = |s - t| * |b| := by
      rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
        (by rw [abs_mul, abs_one]; nlinarith [abs_nonneg (s - t), abs_nonneg b]), abs_mul]
    have h2 : (((1 - s) * (WithLp.ofLp p.1).2 + s * (WithLp.ofLp q.1).2) -
        ((1 - t) * (WithLp.ofLp p.1).2 + t * (WithLp.ofLp q.1).2)) =
        -(s - t) * ((WithLp.ofLp p.1).2 - (WithLp.ofLp q.1).2) := by ring
    change ‖((a + s * b : ℝ) : UnitAddCircle) - ((a + t * b : ℝ) : UnitAddCircle)‖ ^ 2 +
        (((1 - s) * (WithLp.ofLp p.1).2 + s * (WithLp.ofLp q.1).2) -
          ((1 - t) * (WithLp.ofLp p.1).2 + t * (WithLp.ofLp q.1).2)) ^ 2 = _
    rw [h1, hnorm1, hb_abs, h2, norm_sub_rev (WithLp.ofLp q.1).1 (WithLp.ofLp p.1).1]
    have hst_sq : |s - t| ^ 2 = (s - t) ^ 2 := sq_abs (s - t)
    linear_combination (‖(WithLp.ofLp p.1).1 - (WithLp.ofLp q.1).1‖ ^ 2) * hst_sq
  rw [← Real.sqrt_sq dist_nonneg,
    ← Real.sqrt_sq (mul_nonneg (abs_nonneg _) dist_nonneg), hsq]

private def halfCylinderHomeomorphProd : HalfCylinder ≃ₜ UnitAddCircle × Ici (0 : ℝ) where
  toFun p := ((WithLp.ofLp p.1).1, ⟨(WithLp.ofLp p.1).2, p.2⟩)
  invFun q := ⟨WithLp.toLp 2 (q.1, q.2.1), q.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext rfl (Subtype.ext rfl)
  continuous_toFun :=
    (continuous_fst.comp ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).continuous.comp
      continuous_subtype_val)).prodMk
      (Continuous.subtype_mk
        (continuous_snd.comp ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).continuous.comp
          continuous_subtype_val)) _)
  continuous_invFun :=
    Continuous.subtype_mk
      ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).symm.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

private def halfCylinderHomotopyEquivCircle : HalfCylinder ≃ₕ UnitAddCircle where
  toFun := ⟨fun p ↦ (WithLp.ofLp p.1).1,
    continuous_fst.comp ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).continuous.comp
      continuous_subtype_val)⟩
  invFun := ⟨fun θ ↦ ⟨WithLp.toLp 2 (θ, 0), le_rfl⟩,
    Continuous.subtype_mk
      ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) _⟩
  left_inv := ⟨{
    toFun := fun q ↦ ⟨WithLp.toLp 2 ((WithLp.ofLp q.2.1).1,
        (q.1 : ℝ) * (WithLp.ofLp q.2.1).2),
      mul_nonneg q.1.2.1 q.2.2⟩
    continuous_toFun := Continuous.subtype_mk
      ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).symm.continuous.comp
        ((continuous_fst.comp ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).continuous.comp
          (continuous_subtype_val.comp continuous_snd))).prodMk
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_snd.comp ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).continuous.comp
              (continuous_subtype_val.comp continuous_snd)))))) _
    map_zero_left := fun p ↦ Subtype.ext <| congrArg (WithLp.toLp 2) <|
      Prod.ext rfl (by simp)
    map_one_left := fun p ↦ Subtype.ext <|
      (WithLp.equiv 2 (UnitAddCircle × ℝ)).injective <|
        (Prod.ext rfl (by simp) :
          WithLp.ofLp (WithLp.toLp 2 ((WithLp.ofLp p.1).1, (1 : ℝ) * (WithLp.ofLp p.1).2)) =
            WithLp.ofLp p.1) }⟩
  right_inv := ContinuousMap.Homotopic.refl _

scoped instance instPathConnectedSpaceHalfCylinder : PathConnectedSpace HalfCylinder := by
  have : PathConnectedSpace UnitAddCircle :=
    QuotientAddGroup.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  have : PathConnectedSpace (Ici (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Ici (0 : ℝ)).isPathConnected ⟨0, le_rfl⟩)
  exact halfCylinderHomeomorphProd.symm.surjective.pathConnectedSpace
    halfCylinderHomeomorphProd.symm.continuous

scoped instance instLocallyPathConnectedSpaceHalfCylinder :
    LocallyPathConnectedSpace HalfCylinder :=
  LocallyPathConnectedSpace.of_bases
    (fun _ ↦ Metric.nhds_basis_ball)
    (fun x r hr ↦ ⟨x, Metric.mem_ball_self hr, fun y hy ↦ by
      let _ : TauCeti.IsGeodesicSpace HalfCylinder := instIsGeodesicSpaceHalfCylinder
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
      refine ⟨{
        toFun := fun u ↦ γ (u : ℝ)
        continuous_toFun := hγ.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2
        source' := hγ.source
        target' := hγ.target }, fun u ↦ ?_⟩
      change dist (γ (u : ℝ)) x < r
      rw [dist_comm, hγ.dist_source_apply u.2]
      have hxy : dist x y < r := by rw [dist_comm]; exact Metric.mem_ball.mp hy
      have hle : (u : ℝ) * dist x y ≤ 1 * dist x y :=
        mul_le_mul_of_nonneg_right u.2.2 dist_nonneg
      linarith⟩)

scoped instance instSemilocallySimplyConnectedSpaceHalfCylinder :
    TauCeti.SemilocallySimplyConnectedSpace HalfCylinder := by
  have : TauCeti.SemilocallySimplyConnectedSpace UnitAddCircle :=
    TauCeti.SemilocallySimplyConnectedSpace.of_isCoveringMap
      (AddCircle.isCoveringMap_coe (p := (1 : ℝ))) QuotientAddGroup.mk_surjective
  exact (ContinuousMap.HomotopyEquiv.semilocallySimplyConnectedSpace_iff
    halfCylinderHomotopyEquivCircle).mpr inferInstance

/-- Canonical basepoint `(0, 0)` on `HalfCylinder`. -/
abbrev halfCylinderBase : HalfCylinder :=
  ⟨WithLp.toLp 2 (0, 0), le_rfl⟩

/-- Canonical vertical geodesic ray `t ↦ (0, t)` on `HalfCylinder` based at `halfCylinderBase`. -/
noncomputable abbrev halfCylinderRay : GeodesicRay halfCylinderBase where
  val :=
    { toFun := fun t ↦ ⟨WithLp.toLp 2 (0, t.1), mem_Ici.mp t.2⟩
      continuous_toFun := Continuous.subtype_mk
        ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).symm.continuous.comp
          (continuous_const.prodMk continuous_subtype_val)) _ }
  property := ⟨rfl, fun s t ↦ by
    have hsq : dist (⟨WithLp.toLp 2 (0, s.1), mem_Ici.mp s.2⟩ : HalfCylinder)
        ⟨WithLp.toLp 2 (0, t.1), mem_Ici.mp t.2⟩ ^ 2 = (s.1 - t.1) ^ 2 := by
      rw [dist_sq_halfCylinder]; simp
    have hd : dist (⟨WithLp.toLp 2 (0, s.1), mem_Ici.mp s.2⟩ : HalfCylinder)
        ⟨WithLp.toLp 2 (0, t.1), mem_Ici.mp t.2⟩ = |s.1 - t.1| := by
      rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]
    exact hd⟩

/-- Every unit-speed geodesic ray in `HalfCylinder` starting at `halfCylinderBase` coincides with
`halfCylinderRay`; hence `GeodesicRay halfCylinderBase` is a subsingleton. -/
theorem subsingleton_geodesicRay_halfCylinder :
    Subsingleton (GeodesicRay halfCylinderBase) := by
  have hunique : ∀ γ : GeodesicRay halfCylinderBase, γ = halfCylinderRay := fun γ ↦ by
    ext t
    rcases eq_or_lt_of_le t.2 with ht0 | ht_pos
    · have ht_eq : t = ⟨0, le_rfl⟩ := Subtype.ext ht0.symm
      rw [ht_eq, γ.apply_zero, halfCylinderRay.apply_zero]
    · have hθ0 : (WithLp.ofLp (γ t).1).1 = 0 := by
        by_contra hne
        set α : ℝ := ‖(WithLp.ofLp (γ t).1).1‖
        have hα_pos : 0 < α := norm_pos_iff.mpr hne
        set r₀ : ℝ := (WithLp.ofLp (γ t).1).2
        have hr₀_nn : 0 ≤ r₀ := (γ t).2
        have ht_sq : α ^ 2 + r₀ ^ 2 = (t : ℝ) ^ 2 := by
          have hd := γ.dist_apply_base t
          have hsq := dist_sq_halfCylinder (γ t) halfCylinderBase
          rw [hd] at hsq
          dsimp only [halfCylinderBase] at hsq
          simp only [sub_zero] at hsq
          exact hsq.symm
        have hr₀_lt : r₀ < (t : ℝ) := by
          by_contra hge; push Not at hge
          have h1 : (t : ℝ) ^ 2 ≤ r₀ ^ 2 :=
            sq_le_sq' (by linarith [t.2]) hge
          linarith [sq_pos_of_pos hα_pos]
        set δ : ℝ := (t : ℝ) - r₀
        let T : ℝ := max ((t : ℝ) + 1) ((1 + δ ^ 2) / (2 * δ))
        have hT_gt : (t : ℝ) < T := by
          linarith [le_max_left ((t : ℝ) + 1) ((1 + δ ^ 2) / (2 * δ))]
        have hT_nn : 0 ≤ T := le_trans t.2 hT_gt.le
        let T' : Ici (0 : ℝ) := ⟨T, hT_nn⟩
        have hstep_sq : dist (γ T') (γ t) ^ 2 = (T - (t : ℝ)) ^ 2 := by
          rw [γ.dist_apply T' t, sq_abs]
        have hstep_r : ((WithLp.ofLp (γ T').1).2 - r₀) ^ 2 ≤ (T - (t : ℝ)) ^ 2 := by
          rw [← hstep_sq, dist_sq_halfCylinder]
          nlinarith [sq_nonneg ‖(WithLp.ofLp (γ T').1).1 - (WithLp.ofLp (γ t).1).1‖]
        have hrT_le : (WithLp.ofLp (γ T').1).2 ≤ T - δ := by
          have habs : |(WithLp.ofLp (γ T').1).2 - r₀| ≤ T - (t : ℝ) := by
            rw [← Real.sqrt_sq (abs_nonneg _),
              ← Real.sqrt_sq (by linarith : 0 ≤ T - (t : ℝ)), sq_abs]
            exact Real.sqrt_le_sqrt hstep_r
          linarith [(abs_le.mp habs).2]
        have hθT_le : ‖(WithLp.ofLp (γ T').1).1‖ ≤ 1 / 2 := by
          simpa using AddCircle.norm_le_half_period (p := (1 : ℝ))
            (x := (WithLp.ofLp (γ T').1).1) one_ne_zero
        have hT_sq : ‖(WithLp.ofLp (γ T').1).1‖ ^ 2 + (WithLp.ofLp (γ T').1).2 ^ 2 = T ^ 2 := by
          have hd := γ.dist_apply_base T'
          have hsq := dist_sq_halfCylinder (γ T') halfCylinderBase
          rw [hd] at hsq
          dsimp only [halfCylinderBase] at hsq
          simp only [sub_zero] at hsq
          exact hsq.symm
        have hθT_sq : ‖(WithLp.ofLp (γ T').1).1‖ ^ 2 ≤ 1 / 4 := by
          have hnn := norm_nonneg (WithLp.ofLp (γ T').1).1
          nlinarith
        have h2δT : 1 + δ ^ 2 ≤ 2 * δ * T := by
          have hmax : (1 + δ ^ 2) / (2 * δ) ≤ T := le_max_right _ _
          have hpos2 : 0 < 2 * δ := by positivity
          linarith [(div_le_iff₀ hpos2).mp hmax]
        have hrT_nn : 0 ≤ (WithLp.ofLp (γ T').1).2 := (γ T').2
        have hrT_sq : (WithLp.ofLp (γ T').1).2 ^ 2 ≤ (T - δ) ^ 2 :=
          sq_le_sq' (by linarith) hrT_le
        linarith [show (T - δ) ^ 2 = T ^ 2 - 2 * δ * T + δ ^ 2 by ring]
      have hr_eq : (WithLp.ofLp (γ t).1).2 = (t : ℝ) := by
        have hd := γ.dist_apply_base t
        have hsq := dist_sq_halfCylinder (γ t) halfCylinderBase
        rw [hd, hθ0] at hsq
        simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add] at hsq
        have habs : |(WithLp.ofLp (γ t).1).2| = (t : ℝ) := by
          rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq t.2]
        rwa [abs_of_nonneg (γ t).2] at habs
      have hp : WithLp.equiv 2 (UnitAddCircle × ℝ) (γ t).1 =
          WithLp.equiv 2 (UnitAddCircle × ℝ) (halfCylinderRay t).1 := Prod.ext hθ0 hr_eq
      exact (WithLp.equiv 2 (UnitAddCircle × ℝ)).injective hp
  exact ⟨fun γ₁ γ₂ ↦ (hunique γ₁).trans (hunique γ₂).symm⟩

private noncomputable def halfCylinderSafeHeight (K : Compacts HalfCylinder) : ℝ :=
  let R := Classical.choose (K.isCompact.isBounded.subset_closedBall halfCylinderBase)
  max (rayEscapeTime halfCylinderRay K) (max 0 R + 1)

private theorem rayEscapeTime_le_safeHeight (K : Compacts HalfCylinder) :
    rayEscapeTime halfCylinderRay K ≤ halfCylinderSafeHeight K :=
  le_max_left _ _

private theorem safeHeight_nonneg (K : Compacts HalfCylinder) :
    0 ≤ halfCylinderSafeHeight K :=
  (rayEscapeTime_nonneg halfCylinderRay K).trans (rayEscapeTime_le_safeHeight K)

private theorem slice_not_mem_of_safeHeight_le (K : Compacts HalfCylinder)
    (θ : UnitAddCircle) {z : ℝ} (hz : halfCylinderSafeHeight K ≤ z) :
    (⟨WithLp.toLp 2 (θ, z), (safeHeight_nonneg K).trans hz⟩ : HalfCylinder) ∉
      (K : Set HalfCylinder) := by
  intro hmem
  have hR := Classical.choose_spec (K.isCompact.isBounded.subset_closedBall halfCylinderBase) hmem
  set R := Classical.choose (K.isCompact.isBounded.subset_closedBall halfCylinderBase)
  rw [mem_closedBall] at hR
  have hz_gt : max 0 R + 1 ≤ z := (le_max_right _ _).trans hz
  have hz_nn : 0 ≤ z := (safeHeight_nonneg K).trans hz
  let p : HalfCylinder := ⟨WithLp.toLp 2 (θ, z), hz_nn⟩
  have hsq := dist_sq_halfCylinder p halfCylinderBase
  dsimp only [p, halfCylinderBase] at hsq
  simp only [sub_zero] at hsq
  have hz_le_dist : z ≤ dist p halfCylinderBase := by
    have hle : √(z ^ 2) ≤ √(dist p halfCylinderBase ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [hsq]
      nlinarith [sq_nonneg ‖θ‖]
    rwa [Real.sqrt_sq hz_nn, Real.sqrt_sq dist_nonneg] at hle
  linarith [le_max_right (0 : ℝ) R]

private noncomputable def circleLoopAt (K : Compacts HalfCylinder) {H : ℝ}
    (hH : halfCylinderSafeHeight K ≤ H) :
    Path
      (⟨⟨WithLp.toLp 2 (0, H), (safeHeight_nonneg K).trans hH⟩,
        slice_not_mem_of_safeHeight_le K 0 hH⟩ : ↥((K : Set HalfCylinder)ᶜ))
      ⟨⟨WithLp.toLp 2 (0, H), (safeHeight_nonneg K).trans hH⟩,
        slice_not_mem_of_safeHeight_le K 0 hH⟩ where
  toFun s :=
    ⟨⟨WithLp.toLp 2 (AddCircle.zsmulLoop (1 : ℝ) 0 1 s, H),
        (safeHeight_nonneg K).trans hH⟩,
      slice_not_mem_of_safeHeight_le K _ hH⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).symm.continuous.comp
      ((AddCircle.zsmulLoop (1 : ℝ) 0 1).continuous.prodMk continuous_const)) _) _
  source' := Subtype.ext <| Subtype.ext <| (WithLp.equiv 2 (UnitAddCircle × ℝ)).injective <|
    Prod.ext (by simp) rfl
  target' := Subtype.ext <| Subtype.ext <| (WithLp.equiv 2 (UnitAddCircle × ℝ)).injective <|
    Prod.ext (by simp) rfl

private theorem rayTailEscapeTime_le_safeHeight (K : Compacts HalfCylinder) :
    rayTailEscapeTime halfCylinderRay K ≤ halfCylinderSafeHeight K :=
  rayEscapeTime_le_safeHeight K

private noncomputable def lassoClassAt (K : Compacts HalfCylinder) {H : ℝ}
    (hH : halfCylinderSafeHeight K ≤ H) :
    FundamentalGroup (↥((K : Set HalfCylinder)ᶜ))
      (rayTailBasepoint halfCylinderRay K) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (rayTailPath halfCylinderRay le_rfl
      ((rayTailEscapeTime_le_safeHeight K).trans hH))).symm
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleLoopAt K hH)))

private theorem lassoClassAt_indep (K : Compacts HalfCylinder) {H₁ H₂ : ℝ}
    (hH₁ : halfCylinderSafeHeight K ≤ H₁) (h₁₂ : H₁ ≤ H₂) :
    lassoClassAt K (hH₁.trans h₁₂) = lassoClassAt K hH₁ := by
  let Sc := ↥((K : Set HalfCylinder)ᶜ)
  let Φ : C(unitInterval × UnitAddCircle, Sc) :=
    { toFun := fun q ↦
        ⟨⟨WithLp.toLp 2 (q.2, (1 - (q.1 : ℝ)) * H₁ + (q.1 : ℝ) * H₂),
            add_nonneg (mul_nonneg (sub_nonneg.mpr q.1.2.2) ((safeHeight_nonneg K).trans hH₁))
              (mul_nonneg q.1.2.1 (((safeHeight_nonneg K).trans hH₁).trans h₁₂))⟩,
          slice_not_mem_of_safeHeight_le K q.2 (by
            have hnn : 0 ≤ (q.1 : ℝ) * (H₂ - H₁) :=
              mul_nonneg q.1.2.1 (sub_nonneg.mpr h₁₂)
            linarith)⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).symm.continuous.comp
          (continuous_snd.prodMk
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              continuous_const).add
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))) _) _ }
  let f₀ : C(UnitAddCircle, Sc) :=
    ⟨fun θ ↦ ⟨⟨WithLp.toLp 2 (θ, H₁), (safeHeight_nonneg K).trans hH₁⟩,
        slice_not_mem_of_safeHeight_le K θ hH₁⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const)) _) _⟩
  let f₁ : C(UnitAddCircle, Sc) :=
    ⟨fun θ ↦ ⟨⟨WithLp.toLp 2 (θ, H₂), ((safeHeight_nonneg K).trans hH₁).trans h₁₂⟩,
        slice_not_mem_of_safeHeight_le K θ (hH₁.trans h₁₂)⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        ((WithLp.homeomorphProd 2 UnitAddCircle ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const)) _) _⟩
  let Hmap : f₀.Homotopy f₁ :=
    { toContinuousMap := Φ
      map_zero_left := fun _ ↦ Subtype.ext <| Subtype.ext <| congrArg (WithLp.toLp 2) <|
        Prod.ext rfl (by simp)
      map_one_left := fun _ ↦ Subtype.ext <| Subtype.ext <| congrArg (WithLp.toLp 2) <|
        Prod.ext rfl (by simp) }
  let g₀ : FundamentalGroup UnitAddCircle (0 : UnitAddCircle) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((AddCircle.zsmulLoop (1 : ℝ) 0 1).cast (by simp) (by simp)))
  have hf₀_g : FundamentalGroup.map f₀ 0 g₀ =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleLoopAt K hH₁)) := by
    rw [TauCeti.FundamentalGroup.map_fromPath]
    exact congrArg FundamentalGroup.fromPath
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl)))
  have hf₁_g : FundamentalGroup.map f₁ 0 g₀ =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleLoopAt K (hH₁.trans h₁₂))) := by
    rw [TauCeti.FundamentalGroup.map_fromPath]
    exact congrArg FundamentalGroup.fromPath
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl)))
  have heval_path : Hmap.evalAt 0 =
      rayTailPath halfCylinderRay ((rayTailEscapeTime_le_safeHeight K).trans hH₁) h₁₂ := by
    refine Path.ext (funext fun u ↦ Subtype.ext ?_)
    rw [rayTailPath_apply]
    rfl
  have hrel := ContinuousMap.Homotopy.fundamentalGroupMulEquivOfPath_evalAt_map Hmap 0 g₀
  rw [hf₀_g, hf₁_g, heval_path] at hrel
  dsimp only [lassoClassAt]
  rw [← hrel]
  have hhom := rayTailPath_trans_homotopic halfCylinderRay le_rfl
    ((rayTailEscapeTime_le_safeHeight K).trans hH₁) h₁₂
  have heq_equiv : FundamentalGroup.fundamentalGroupMulEquivOfPath
      (rayTailPath halfCylinderRay le_rfl
        ((rayTailEscapeTime_le_safeHeight K).trans (hH₁.trans h₁₂))) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (rayTailPath halfCylinderRay le_rfl ((rayTailEscapeTime_le_safeHeight K).trans hH₁))).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (rayTailPath halfCylinderRay ((rayTailEscapeTime_le_safeHeight K).trans hH₁) h₁₂)) := by
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    exact fundamentalGroupMulEquivOfPath_congr hhom.symm
  rw [heq_equiv, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]

/-- `FundamentalGroupAtInfinity HalfCylinder halfCylinderRay` is nontrivial (`Nontrivial`). -/
theorem nontrivial_fundamentalGroupAtInfinity_halfCylinder :
    Nontrivial (FundamentalGroupAtInfinity HalfCylinder halfCylinderRay) := by
  let thread : ∀ K : Compacts HalfCylinder,
      FundamentalGroup (↥((K : Set HalfCylinder)ᶜ))
        (rayTailBasepoint halfCylinderRay K) :=
    fun K ↦ lassoClassAt K le_rfl
  have hcoh : ∀ ⦃K₁ K₂ : Compacts HalfCylinder⦄ (h : K₁ ≤ K₂),
      rayTailBonding halfCylinderRay h (thread K₂) = thread K₁ := by
    intro K₁ K₂ h
    let H := max (halfCylinderSafeHeight K₁) (halfCylinderSafeHeight K₂)
    have hH₁ : halfCylinderSafeHeight K₁ ≤ H := le_max_left _ _
    have hH₂ : halfCylinderSafeHeight K₂ ≤ H := le_max_right _ _
    dsimp only [thread]
    rw [← lassoClassAt_indep K₂ le_rfl hH₂, ← lassoClassAt_indep K₁ le_rfl hH₁]
    dsimp only [lassoClassAt]
    have hcomp := DFunLike.congr_fun
      (rayTailBonding_comp_rayTailPath halfCylinderRay h
        ((rayTailEscapeTime_le_safeHeight K₂).trans (le_rfl.trans hH₂)))
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (circleLoopAt K₂ (le_rfl.trans hH₂))))
    dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hcomp
    rw [hcomp]
    congr 1
    rw [FundamentalGroup.mapOfEq_rfl, TauCeti.FundamentalGroup.map_fromPath]
    exact congrArg FundamentalGroup.fromPath
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ ↦ rfl)))
  let thr : FundamentalGroupAtInfinity HalfCylinder halfCylinderRay :=
    (⟨thread, (mem_rayTailPiOneSubgroup_iff thread).mpr hcoh⟩ :
      RayFundamentalGroupAtInfinity HalfCylinder halfCylinderRay)
  refine ⟨⟨thr, 1, fun heq ↦ ?_⟩⟩
  have hbot : thread ⊥ = 1 := congrFun (congrArg Subtype.val heq) ⊥
  dsimp only [thread, lassoClassAt] at hbot
  have h1 : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (circleLoopAt ⊥ (le_rfl : halfCylinderSafeHeight ⊥ ≤ _))) = 1 :=
    (MulEquiv.map_eq_one_iff _).mp hbot
  let projCircle : C(↥(((⊥ : Compacts HalfCylinder) : Set HalfCylinder)ᶜ), UnitAddCircle) :=
    ⟨fun z ↦ (WithLp.ofLp z.1.1).1,
      continuous_fst.comp ((WithLp.homeomorphProd 2 _ _).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val))⟩
  let p_bot : ↥(((⊥ : Compacts HalfCylinder) : Set HalfCylinder)ᶜ) :=
    ⟨⟨WithLp.toLp 2 (0, halfCylinderSafeHeight ⊥),
        (safeHeight_nonneg ⊥).trans le_rfl⟩,
      slice_not_mem_of_safeHeight_le ⊥ 0 le_rfl⟩
  have hproj1 : FundamentalGroup.mapOfEq projCircle (rfl : projCircle p_bot = (0 : UnitAddCircle))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleLoopAt ⊥ le_rfl))) = 1 := by
    rw [h1, map_one]
  rw [FundamentalGroup.mapOfEq_rfl, TauCeti.FundamentalGroup.map_fromPath] at hproj1
  have h0_eq : ((0 : ℝ) : UnitAddCircle) = 0 := QuotientAddGroup.mk_zero _
  have hloop_eq : (circleLoopAt ⊥ le_rfl).map projCircle.continuous =
      (AddCircle.zsmulLoop (1 : ℝ) 0 1).cast h0_eq h0_eq := by
    ext s; rfl
  rw [hloop_eq] at hproj1
  have hwind0 : AddCircle.windingNumber (p := (1 : ℝ)) (x := ((0 : ℝ) : UnitAddCircle)) 1 = 0 :=
    map_one (AddCircle.windingNumberIso (p := (1 : ℝ)) ((0 : ℝ) : UnitAddCircle)).toMonoidHom
  have hwind1 : AddCircle.windingNumber (p := (1 : ℝ)) (x := ((0 : ℝ) : UnitAddCircle))
      (.of (.mk (AddCircle.zsmulLoop (1 : ℝ) 0 1))) = 1 :=
    AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1
  have hsame : (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop (1 : ℝ) 0 1)) :
      FundamentalGroup UnitAddCircle ((0 : ℝ) : UnitAddCircle)) = 1 := by
    cases h0_eq
    exact hproj1
  change AddCircle.windingNumber (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop (1 : ℝ) 0 1))) = 1 at hwind1
  rw [hsame] at hwind1
  exact one_ne_zero (hwind1.symm.trans hwind0)

/-- Dropping `TauCeti.IsCATZeroSpace` in `conner_fischer_boundary_cech_iso` makes the visual
boundary isomorphism false on `HalfCylinder` (even though `HalfCylinder` is a proper geodesic
metric space admitting a universal cover and `GeodesicRay halfCylinderBase` is a contractible
singleton). -/
theorem isEmpty_connerFischerMulEquiv_halfCylinder :
    IsEmpty (FundamentalGroupAtInfinity HalfCylinder halfCylinderRay ≃*
      CechFundamentalGroup (GeodesicRay halfCylinderBase) halfCylinderRay) := by
  refine ⟨fun e ↦ ?_⟩
  have : Subsingleton (GeodesicRay halfCylinderBase) := subsingleton_geodesicRay_halfCylinder
  have : Subsingleton (CechFundamentalGroup (GeodesicRay halfCylinderBase) halfCylinderRay) :=
    subsingleton_cechFundamentalGroup_of_subsingleton _ halfCylinderRay
  obtain ⟨a, b, hab⟩ := nontrivial_fundamentalGroupAtInfinity_halfCylinder
  exact hab (e.injective (Subsingleton.elim (e a) (e b)))

end HalfCylinderCounterexample

end RealTreeAndConnerFischer

end Metric

namespace PaperLib.Metric

open _root_.Metric _root_.TopologicalSpace

universe u

/-- Canonical identification `_root_.Metric.FundamentalGroupAtInfinity X w ≃*
PaperLib.Metric.RayFundamentalGroupAtInfinity X w`. -/
noncomputable def fundamentalGroupAtInfinityMulEquiv (X : Type u) [MetricSpace X] {x₀ : X}
    (w : GeodesicRay x₀) :
    _root_.Metric.FundamentalGroupAtInfinity X w ≃*
      PaperLib.Metric.RayFundamentalGroupAtInfinity X w :=
  MulEquiv.refl _

/-- Explicit Conner--Fischer visual-boundary isomorphism
`_root_.Metric.FundamentalGroupAtInfinity X w ≃* CechFundamentalGroup (GeodesicRay x₀) w`
under standard Lean axioms. -/
noncomputable def connerFischerBoundaryEquiv (X : Type u) [MetricSpace X] [ProperSpace X]
    [TauCeti.IsCATZeroSpace X] {x₀ : X} (w : GeodesicRay x₀) :
    _root_.Metric.FundamentalGroupAtInfinity X w ≃*
      CechFundamentalGroup (GeodesicRay x₀) w :=
  (fundamentalGroupAtInfinityMulEquiv X w).trans
    ((PaperLib.Metric.visualBoundaryCechEquiv w).trans
      (_root_.TopologicalSpace.cechFundamentalGroupEquiv _ w))

end PaperLib.Metric
