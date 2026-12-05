module

public import PaperLib.Order.Betweenness.MedianAlgebra.Separation
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Topological Median Algebras, Local Open-Convexity, Cube Characterization, and Separation

Foundational theory of topological median algebras inside `namespace PaperLib`, extending
`PaperLib.Order.Betweenness.MedianAlgebra.Separation`:

1. **Topological median algebras and morphisms**: `PaperLib.MedianAlgebra.ContinuousMedian`,
   `PaperLib.Continuous.median`, coordinate projections, instances on `Bool`, `ZMod 2`, `Pi`,
   `Prod`, order topologies, and subalgebras, `PaperLib.ContinuousMedianHom`, and
   `PaperLib.ContinuousMedianEquiv`.
2. **Local convexity, local open-convexity, and sclocc spaces**:
   `PaperLib.MedianAlgebra.LocallyConvexMedian`,
   `PaperLib.MedianAlgebra.LocallyOpenConvexMedian`, `PaperLib.MedianAlgebra.IsSclocc`, permanence
   under products, subalgebras, and equivalences, closure stability, closed convex neighborhood
   bases, and cubes.
3. **Closed intervals, gate projections, and clopen half-spaces**:
   `PaperLib.MedianAlgebra.isClosed_interval`, `PaperLib.MedianAlgebra.IsGateConvex.isClosed`,
   `PaperLib.MedianAlgebra.IsConvex.isGateConvex_of_isClosed`,
   `PaperLib.MedianAlgebra.continuous_gateProj`, `PaperLib.MedianAlgebra.IsAdmissibleHalfSpace`,
   `PaperLib.MedianAlgebra.IsClopenHalfSpace`, `PaperLib.MedianAlgebra.clopenWalls`,
   `PaperLib.MedianAlgebra.countable_clopenWalls`, and clopen half-spaces/walls on cubes `I → Bool`.
4. **Cube characterization and separation**:
   `PaperLib.MedianAlgebra.isTransverseWalls_clopen_iff_pairwise`,
   `PaperLib.MedianAlgebra.exists_continuousMedianEquiv_cube_iff`,
   `PaperLib.MedianAlgebra.exists_countable_continuousMedianEquiv_cube_iff`,
   `PaperLib.MedianAlgebra.exists_isOpen_sepHalfSpace`, and
   `PaperLib.MedianAlgebra.exists_isAdmissible_sepHalfSpace`.
5. **Nontrivial witnesses**: `IsSclocc (ℕ → Bool)`, `IsSclocc unitInterval` with an admissible
   non-clopen half-space, non-compactness of discrete `ℕ`, and a non-clopen half-space on
   `ℕ → Bool`.

## Main declarations

- `PaperLib.MedianAlgebra.ContinuousMedian`, `PaperLib.Continuous.median`,
  `PaperLib.ContinuousMedianHom`, `PaperLib.ContinuousMedianEquiv`
- `PaperLib.MedianAlgebra.LocallyConvexMedian`, `PaperLib.MedianAlgebra.LocallyOpenConvexMedian`,
  `PaperLib.MedianAlgebra.IsSclocc`, `PaperLib.MedianAlgebra.IsConvex.closure`,
  `PaperLib.IsMedianSubalgebra.closure`,
  `PaperLib.MedianAlgebra.exists_isClosed_isConvex_nhd_subset`,
  `PaperLib.MedianAlgebra.IsSclocc.pi`, `PaperLib.MedianAlgebra.isSclocc_pi_bool`,
  `PaperLib.MedianAlgebra.IsSclocc.closedSubalgebra`
- `PaperLib.MedianAlgebra.isClosed_interval`, `PaperLib.MedianAlgebra.IsGateConvex.isClosed`,
  `PaperLib.MedianAlgebra.IsConvex.isGateConvex_of_isClosed`,
  `PaperLib.MedianAlgebra.continuous_gateProj`, `PaperLib.MedianAlgebra.IsAdmissibleHalfSpace`,
  `PaperLib.MedianAlgebra.IsClopenHalfSpace`, `PaperLib.MedianAlgebra.clopenWalls`,
  `PaperLib.MedianAlgebra.countable_clopenWalls`,
  `PaperLib.MedianAlgebra.isClopen_halfSpace_pi_bool_iff`,
  `PaperLib.MedianAlgebra.isSeparatingWalls_clopenWalls_pi_bool`,
  `PaperLib.MedianAlgebra.areTransverseWalls_clopenWalls_pi_bool`
- `PaperLib.MedianAlgebra.isTransverseWalls_clopen_iff_pairwise`,
  `PaperLib.MedianAlgebra.wallEvalContinuousEquiv`,
  `PaperLib.MedianAlgebra.continuousMedianEquiv_wall_of_separating_transverse`,
  `PaperLib.MedianAlgebra.exists_continuousMedianEquiv_cube_iff`,
  `PaperLib.MedianAlgebra.exists_countable_continuousMedianEquiv_cube_iff`,
  `PaperLib.MedianAlgebra.exists_isOpen_sepHalfSpace`,
  `PaperLib.MedianAlgebra.exists_isAdmissible_sepHalfSpace`
-/

public section

namespace PaperLib

open scoped Topology

/-! ### Topological median algebras and continuous morphisms -/

section ContinuousMedianClass

namespace MedianAlgebra
/-- A topological median algebra is a median algebra with a continuous ternary `median` map. -/
class ContinuousMedian (M : Type*) [MedianAlgebra M] [TopologicalSpace M] : Prop where
  /-- Continuity of the ternary median map. -/
  continuous_median : Continuous (fun p : M × M × M ↦ median p.1 p.2.1 p.2.2)
end MedianAlgebra

section ContinuousMedianLemmas
variable {α M : Type*} [TopologicalSpace α] [MedianAlgebra M] [TopologicalSpace M]
  [MedianAlgebra.ContinuousMedian M]

/-- Composition of three continuous maps with `MedianAlgebra.median` is continuous. -/
theorem Continuous.median {f g h : α → M} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous (fun x ↦ median (f x) (g x) (h x)) :=
  (MedianAlgebra.ContinuousMedian.continuous_median (M := M)).comp (hf.prodMk (hg.prodMk hh))

namespace MedianAlgebra
theorem continuous_median_left (y z : M) : Continuous (fun x ↦ median x y z) :=
  Continuous.median continuous_id continuous_const continuous_const

theorem continuous_median_mid (x z : M) : Continuous (fun y ↦ median x y z) :=
  Continuous.median continuous_const continuous_id continuous_const

theorem continuous_median_right (x y : M) : Continuous (fun z ↦ median x y z) :=
  Continuous.median continuous_const continuous_const continuous_id

theorem continuous_median_pair_left (x : M) : Continuous (fun p : M × M ↦ median x p.1 p.2) :=
  Continuous.median continuous_const continuous_fst continuous_snd

theorem continuous_median_pair_right (z : M) : Continuous (fun p : M × M ↦ median p.1 p.2 z) :=
  Continuous.median continuous_fst continuous_snd continuous_const
end MedianAlgebra
end ContinuousMedianLemmas

/-- Discrete topology makes `Bool` a topological median algebra. -/
instance Bool.instContinuousMedian : MedianAlgebra.ContinuousMedian Bool :=
  ⟨continuous_of_discreteTopology⟩

/-- Discrete topology makes `ZMod 2` a topological median algebra. -/
instance ZMod.instContinuousMedianTwo : MedianAlgebra.ContinuousMedian (ZMod 2) :=
  ⟨continuous_of_discreteTopology⟩

/-- Arbitrary product of topological median algebras is a topological median algebra. -/
instance Pi.instContinuousMedian {ι : Type*} {M : ι → Type*} [∀ i, MedianAlgebra (M i)]
    [∀ i, TopologicalSpace (M i)] [∀ i, MedianAlgebra.ContinuousMedian (M i)] :
    MedianAlgebra.ContinuousMedian (∀ i, M i) :=
  ⟨continuous_pi fun i ↦ Continuous.median ((continuous_apply i).comp continuous_fst)
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd))⟩

/-- Binary product of topological median algebras is a topological median algebra. -/
instance Prod.instContinuousMedian {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    [TopologicalSpace M] [TopologicalSpace N] [MedianAlgebra.ContinuousMedian M]
    [MedianAlgebra.ContinuousMedian N] : MedianAlgebra.ContinuousMedian (M × N) :=
  ⟨(Continuous.median (continuous_fst.comp continuous_fst)
      (continuous_fst.comp (continuous_fst.comp continuous_snd))
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
    (Continuous.median (continuous_snd.comp continuous_fst)
      (continuous_snd.comp (continuous_fst.comp continuous_snd))
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))⟩

/-- Any median subalgebra of a topological median algebra inherits `ContinuousMedian`. -/
instance Subtype.instContinuousMedian {M : Type*} [MedianAlgebra M] [TopologicalSpace M]
    [MedianAlgebra.ContinuousMedian M] (S : Set M) [IsMedianSubalgebra S] :
    MedianAlgebra.ContinuousMedian S :=
  ⟨Continuous.subtype_mk (Continuous.median (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))) _⟩
end ContinuousMedianClass

section ContinuousMorphisms

/-- A continuous homomorphism of topological median algebras `M → N`. -/
structure ContinuousMedianHom (M N : Type*) [MedianAlgebra M] [MedianAlgebra N]
    [TopologicalSpace M] [TopologicalSpace N] extends MedianHom M N where
  /-- Continuity of the underlying map. -/
  continuous_toFun : Continuous toFun

namespace ContinuousMedianHom
variable {M N P : Type*} [MedianAlgebra M] [MedianAlgebra N] [MedianAlgebra P]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
instance instFunLike : FunLike (ContinuousMedianHom M N) M N where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk mf _ => cases g with | mk mg _ => congr 1; exact DFunLike.coe_injective h

instance instContinuousMapClass : ContinuousMapClass (ContinuousMedianHom M N) M N where
  map_continuous f := f.continuous_toFun

@[ext] theorem ext {f g : ContinuousMedianHom M N} (h : ∀ x : M, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] lemma coe_toMedianHom (f : ContinuousMedianHom M N) : ⇑f.toMedianHom = f := rfl

@[simp] lemma coe_mk (f : MedianHom M N) (hf : Continuous f) : ⇑(mk f hf) = f := rfl

/-- Underlying continuous map `C(M, N)` of a `ContinuousMedianHom`. -/
@[expose] def toContinuousMap (f : ContinuousMedianHom M N) : C(M, N) := ⟨f, f.continuous_toFun⟩

@[simp] lemma coe_toContinuousMap (f : ContinuousMedianHom M N) : ⇑f.toContinuousMap = f := rfl

protected theorem continuous (f : ContinuousMedianHom M N) : Continuous f := f.continuous_toFun

@[simp, grind =] theorem map_median (f : ContinuousMedianHom M N) (x y z : M) :
    f (median x y z) = median (f x) (f y) (f z) := f.toMedianHom.map_median x y z

variable (M) in
/-- Identity continuous median homomorphism on `M`. -/
@[expose] protected def id : ContinuousMedianHom M M := ⟨MedianHom.id M, continuous_id⟩

@[simp, grind =] lemma id_apply (x : M) : ContinuousMedianHom.id M x = x := rfl

/-- Composition of continuous median homomorphisms. -/
@[expose] def comp (g : ContinuousMedianHom N P) (f : ContinuousMedianHom M N) :
    ContinuousMedianHom M P :=
  ⟨g.toMedianHom.comp f.toMedianHom, g.continuous.comp f.continuous⟩

@[simp, grind =] lemma comp_apply (g : ContinuousMedianHom N P) (f : ContinuousMedianHom M N)
    (x : M) : (g.comp f) x = g (f x) := rfl

@[simp] lemma comp_id (f : ContinuousMedianHom M N) : f.comp (ContinuousMedianHom.id M) = f := rfl

@[simp] lemma id_comp (f : ContinuousMedianHom M N) : (ContinuousMedianHom.id N).comp f = f := rfl

/-- Continuous subtype inclusion `S → M` of a median subalgebra `S`. -/
@[expose] def subtypeHom (S : Set M) [IsMedianSubalgebra S] : ContinuousMedianHom S M :=
  ⟨IsMedianSubalgebra.subtypeHom S, continuous_subtype_val⟩

@[simp, grind =] lemma subtypeHom_apply (S : Set M) [IsMedianSubalgebra S] (x : S) :
    subtypeHom S x = x := rfl

/-- Continuous coordinate projection `(∀ i, N i) → N i`. -/
@[expose] def proj {ι : Type*} {N : ι → Type*} [∀ i, MedianAlgebra (N i)]
    [∀ i, TopologicalSpace (N i)] (i : ι) : ContinuousMedianHom (∀ i, N i) (N i) :=
  ⟨Pi.projMedianHom i, continuous_apply i⟩

@[simp, grind =] lemma proj_apply {ι : Type*} {N : ι → Type*} [∀ i, MedianAlgebra (N i)]
    [∀ i, TopologicalSpace (N i)] (i : ι) (f : ∀ i, N i) : proj i f = f i := rfl

/-- Universal continuous pairing homomorphism into an indexed product of median algebras. -/
@[expose] def medianHomPi {ι : Type*} {N : ι → Type*} [∀ i, MedianAlgebra (N i)]
    [∀ i, TopologicalSpace (N i)] (f : ∀ i, ContinuousMedianHom M (N i)) :
    ContinuousMedianHom M (∀ i, N i) :=
  ⟨Pi.medianHomPi fun i ↦ (f i).toMedianHom, continuous_pi fun i ↦ (f i).continuous⟩

@[simp, grind =] lemma medianHomPi_apply {ι : Type*} {N : ι → Type*} [∀ i, MedianAlgebra (N i)]
    [∀ i, TopologicalSpace (N i)] (f : ∀ i, ContinuousMedianHom M (N i)) (x : M) (i : ι) :
    medianHomPi f x i = f i x := rfl
end ContinuousMedianHom

/-- A topological median algebra isomorphism `M ≃ₜ N` preserving `median` and homeomorphic on
topologies. -/
structure ContinuousMedianEquiv (M N : Type*) [MedianAlgebra M] [MedianAlgebra N]
    [TopologicalSpace M] [TopologicalSpace N] extends MedianEquiv M N where
  /-- Continuity of the forward map. -/
  continuous_toFun : Continuous toFun
  /-- Continuity of the inverse map. -/
  continuous_invFun : Continuous invFun

namespace ContinuousMedianEquiv
variable {M N P : Type*} [MedianAlgebra M] [MedianAlgebra N] [MedianAlgebra P]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
instance instEquivLike : EquivLike (ContinuousMedianEquiv M N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk me₁ _ _ => cases e₂ with | mk me₂ _ _ =>
    congr 1; exact DFunLike.coe_injective h₁

@[ext] theorem ext {e₁ e₂ : ContinuousMedianEquiv M N} (h : ∀ x : M, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp] lemma coe_toMedianEquiv (e : ContinuousMedianEquiv M N) : ⇑e.toMedianEquiv = e := rfl

@[simp] lemma coe_mk (e : MedianEquiv M N) (hf : Continuous e) (hg : Continuous e.symm) :
    ⇑(mk e hf hg) = e := rfl

/-- Underlying homeomorphism `M ≃ₜ N` of a `ContinuousMedianEquiv`. -/
@[expose] def toHomeomorph (e : ContinuousMedianEquiv M N) : M ≃ₜ N :=
  ⟨e.toEquiv, e.continuous_toFun, e.continuous_invFun⟩

@[simp] lemma coe_toHomeomorph (e : ContinuousMedianEquiv M N) : ⇑e.toHomeomorph = e := rfl

/-- Underlying `ContinuousMedianHom` of a `ContinuousMedianEquiv`. -/
@[expose] def toContinuousMedianHom (e : ContinuousMedianEquiv M N) : ContinuousMedianHom M N :=
  ⟨e.toMedianEquiv.toMedianHom, e.continuous_toFun⟩

@[simp] lemma coe_toContinuousMedianHom (e : ContinuousMedianEquiv M N) :
    ⇑e.toContinuousMedianHom = e := rfl

protected theorem continuous (e : ContinuousMedianEquiv M N) : Continuous e := e.continuous_toFun

protected theorem bijective (e : ContinuousMedianEquiv M N) : Function.Bijective e :=
  EquivLike.bijective e

protected theorem injective (e : ContinuousMedianEquiv M N) : Function.Injective e :=
  EquivLike.injective e

protected theorem surjective (e : ContinuousMedianEquiv M N) : Function.Surjective e :=
  EquivLike.surjective e

@[simp, grind =] theorem map_median (e : ContinuousMedianEquiv M N) (x y z : M) :
    e (median x y z) = median (e x) (e y) (e z) := e.map_median' x y z

variable (M) in
/-- Identity continuous median equivalence on `M`. -/
@[expose, refl] def refl : ContinuousMedianEquiv M M :=
  ⟨MedianEquiv.refl M, continuous_id, continuous_id⟩

@[simp, grind =] lemma refl_apply (x : M) : refl M x = x := rfl

/-- Inverse of a continuous median equivalence. -/
@[expose, symm] def symm (e : ContinuousMedianEquiv M N) : ContinuousMedianEquiv N M :=
  ⟨e.toMedianEquiv.symm, e.continuous_invFun, e.continuous_toFun⟩

protected theorem continuous_symm (e : ContinuousMedianEquiv M N) : Continuous e.symm :=
  e.continuous_invFun

@[simp, grind =] lemma symm_symm (e : ContinuousMedianEquiv M N) : e.symm.symm = e := rfl

@[simp, grind =] lemma symm_apply_apply (e : ContinuousMedianEquiv M N) (x : M) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

@[simp, grind =] lemma apply_symm_apply (e : ContinuousMedianEquiv M N) (y : N) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Composition of continuous median equivalences in diagram order. -/
@[expose, trans] def trans (e₁ : ContinuousMedianEquiv M N) (e₂ : ContinuousMedianEquiv N P) :
    ContinuousMedianEquiv M P :=
  ⟨e₁.toMedianEquiv.trans e₂.toMedianEquiv,
    e₂.continuous.comp e₁.continuous, e₁.continuous_symm.comp e₂.continuous_symm⟩

@[simp, grind =] lemma trans_apply (e₁ : ContinuousMedianEquiv M N)
    (e₂ : ContinuousMedianEquiv N P) (x : M) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Upgrades any continuous bijective `ContinuousMedianHom` from a compact space to a Hausdorff
space to a `ContinuousMedianEquiv`. -/
@[expose] noncomputable def ofContinuousBijective [CompactSpace M] [T2Space N]
    (f : ContinuousMedianHom M N) (hf : Function.Bijective f) : ContinuousMedianEquiv M N :=
  let h : M ≃ₜ N := f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
  ⟨{ toEquiv := h.toEquiv, map_median' := f.map_median }, h.continuous_toFun, h.continuous_invFun⟩

@[simp, grind =] lemma ofContinuousBijective_apply [CompactSpace M] [T2Space N]
    (f : ContinuousMedianHom M N) (hf : Function.Bijective f) (x : M) :
    ofContinuousBijective f hf x = f x := rfl
end ContinuousMedianEquiv

end ContinuousMorphisms

/-! ### Local convexity, local open-convexity, and sclocc spaces -/

namespace MedianAlgebra
open scoped Topology

section LocalConvexity

/-- A topological median algebra is **locally convex** if every point has a neighborhood basis of
convex neighborhoods. -/
class LocallyConvexMedian (M : Type*) [MedianAlgebra M] [TopologicalSpace M] : Prop where
  /-- Existence of a convex neighborhood inside every neighborhood of a point. -/
  nhd_basis_convex : ∀ x : M, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConvex V

@[grind =] theorem locallyConvexMedian_iff {M : Type*} [MedianAlgebra M] [TopologicalSpace M] :
    LocallyConvexMedian M ↔ ∀ x : M, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConvex V :=
  ⟨fun h ↦ h.nhd_basis_convex, fun h ↦ ⟨h⟩⟩

/-- A topological median algebra is **locally open-convex** if every point has a neighborhood basis
of open convex neighborhoods. -/
class LocallyOpenConvexMedian (M : Type*) [MedianAlgebra M] [TopologicalSpace M] : Prop where
  /-- Existence of an open convex neighborhood inside every neighborhood of a point. -/
  open_nhd_basis_convex :
    ∀ x : M, ∀ U ∈ 𝓝 x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConvex V

@[grind =] theorem locallyOpenConvexMedian_iff {M : Type*} [MedianAlgebra M] [TopologicalSpace M] :
    LocallyOpenConvexMedian M ↔
      ∀ x : M, ∀ U ∈ 𝓝 x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConvex V :=
  ⟨fun h ↦ h.open_nhd_basis_convex, fun h ↦ ⟨h⟩⟩

/-- Every locally open-convex median algebra is locally convex. -/
instance (priority := 100) LocallyOpenConvexMedian.toLocallyConvexMedian (M : Type*)
    [MedianAlgebra M] [TopologicalSpace M] [LocallyOpenConvexMedian M] :
    LocallyConvexMedian M :=
  ⟨fun x U hU ↦ let ⟨V, hVo, hxV, hVU, hVc⟩ := LocallyOpenConvexMedian.open_nhd_basis_convex x U hU
    ⟨V, hVo.mem_nhds hxV, hVU, hVc⟩⟩

/-- Every discrete topological median algebra is locally open-convex. -/
theorem locallyOpenConvexMedian_of_discreteTopology (M : Type*) [MedianAlgebra M]
    [TopologicalSpace M] [DiscreteTopology M] : LocallyOpenConvexMedian M :=
  ⟨fun x _ hU ↦ ⟨{x}, isOpen_discrete _, rfl,
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU), isConvex_singleton x⟩⟩

private lemma ordConnected_isConvex {L : Type*} [LinearOrder L] {S : Set L}
    (hS : S.OrdConnected) : @IsConvex L DistribLattice.toMedianAlgebra S := fun x hx y hy u hu ↦ by
  rw [@DistribLattice.interval_eq_Icc L _ x y] at hu
  rcases le_total x y with hxy | hyx
  · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy] at hu; exact hS.out hx hy hu
  · rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx] at hu; exact hS.out hy hx hu

/-- Every linear order with the order topology carries a continuous median operation. -/
theorem continuousMedian_of_orderTopology (L : Type*) [LinearOrder L] [TopologicalSpace L]
    [OrderTopology L] : @ContinuousMedian L DistribLattice.toMedianAlgebra _ :=
  let _ := DistribLattice.toMedianAlgebra (α := L)
  ⟨by
    rw [show (fun p : L × L × L ↦ median p.1 p.2.1 p.2.2) = fun p ↦ (p.1 ⊓ p.2.1) ⊔
        (p.2.1 ⊓ p.2.2) ⊔ (p.2.2 ⊓ p.1) from
      funext fun p ↦ DistribLattice.toMedianAlgebra_median p.1 p.2.1 p.2.2]
    exact ((continuous_fst.min (continuous_fst.comp continuous_snd)).max
      ((continuous_fst.comp continuous_snd).min (continuous_snd.comp continuous_snd))).max
      ((continuous_snd.comp continuous_snd).min continuous_fst)⟩

/-- Every linear order with the order topology is locally open-convex. -/
theorem locallyOpenConvexMedian_of_orderTopology (L : Type*) [LinearOrder L] [TopologicalSpace L]
    [OrderTopology L] : @LocallyOpenConvexMedian L DistribLattice.toMedianAlgebra _ :=
  let _ := DistribLattice.toMedianAlgebra (α := L)
  ⟨fun x U hU ↦ by
    by_cases hl : ∃ l, l < x <;> by_cases hu : ∃ u, x < u
    · obtain ⟨l, u, hx, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' hl hu).mp hU
      exact ⟨Set.Ioo l u, isOpen_Ioo, hx, hsub, ordConnected_isConvex Set.ordConnected_Ioo⟩
    · obtain ⟨l, hlx, hsub⟩ := exists_Ioc_subset_of_mem_nhds hU hl
      exact ⟨Set.Ioi l, isOpen_Ioi, hlx, fun y hy ↦ hsub ⟨hy, not_lt.mp fun h ↦ hu ⟨y, h⟩⟩,
        ordConnected_isConvex Set.ordConnected_Ioi⟩
    · obtain ⟨u, hxu, hsub⟩ := exists_Ico_subset_of_mem_nhds hU hu
      exact ⟨Set.Iio u, isOpen_Iio, hxu, fun y hy ↦ hsub ⟨not_lt.mp fun h ↦ hl ⟨y, h⟩, hy⟩,
        ordConnected_isConvex Set.ordConnected_Iio⟩
    · exact ⟨Set.univ, isOpen_univ, trivial, fun y _ ↦ (le_antisymm
        (not_lt.mp fun h ↦ hu ⟨y, h⟩) (not_lt.mp fun h ↦ hl ⟨y, h⟩)) ▸ mem_of_mem_nhds hU,
        isConvex_univ⟩⟩

end LocalConvexity

end MedianAlgebra

section LocalConvexityInstances

open MedianAlgebra

instance Bool.instLocallyOpenConvexMedian : LocallyOpenConvexMedian Bool :=
  locallyOpenConvexMedian_of_discreteTopology Bool

instance ZMod.instLocallyOpenConvexMedianTwo : LocallyOpenConvexMedian (ZMod 2) :=
  locallyOpenConvexMedian_of_discreteTopology (ZMod 2)

instance Pi.instLocallyConvexMedian {ι : Type*} {N : ι → Type*}
    [∀ i, MedianAlgebra (N i)] [∀ i, TopologicalSpace (N i)]
    [∀ i, LocallyConvexMedian (N i)] : LocallyConvexMedian (∀ i, N i) := ⟨fun f U hU ↦ by
  obtain ⟨O, hOU, hOo, hfO⟩ := mem_nhds_iff.mp hU
  obtain ⟨I, u, huo, hI⟩ := isOpen_pi_iff.mp hOo f hfO; classical
  choose V hVnhd hVu hVc using fun i : I ↦
    LocallyConvexMedian.nhd_basis_convex (f i.1) (u i.1) ((huo i.1 i.2).1.mem_nhds (huo i.1 i.2).2)
  exact ⟨⋂ i : I, (Pi.projMedianHom i.1) ⁻¹' (V i),
    Filter.iInter_mem.mpr fun i ↦ (continuous_apply i.1).continuousAt (hVnhd i),
    fun g hg ↦ hOU (hI fun i hi ↦ hVu ⟨i, hi⟩ (Set.mem_iInter.mp hg ⟨i, hi⟩)),
    IsConvex.iInter fun i ↦ (hVc i).preimage (Pi.projMedianHom i.1)⟩⟩

instance Pi.instLocallyOpenConvexMedian {ι : Type*} {N : ι → Type*}
    [∀ i, MedianAlgebra (N i)] [∀ i, TopologicalSpace (N i)]
    [∀ i, LocallyOpenConvexMedian (N i)] : LocallyOpenConvexMedian (∀ i, N i) := ⟨fun f U hU ↦ by
  obtain ⟨O, hOU, hOo, hfO⟩ := mem_nhds_iff.mp hU
  obtain ⟨I, u, huo, hI⟩ := isOpen_pi_iff.mp hOo f hfO; classical
  choose V hVo hfV hVu hVc using fun i : I ↦ LocallyOpenConvexMedian.open_nhd_basis_convex
    (f i) (u i) ((huo i.1 i.2).1.mem_nhds (huo i.1 i.2).2)
  exact ⟨⋂ i : I, (Pi.projMedianHom i.1) ⁻¹' (V i),
    isOpen_iInter_of_finite fun i ↦ (hVo i).preimage (continuous_apply i.1), Set.mem_iInter.mpr hfV,
    fun g hg ↦ hOU (hI fun i hi ↦ hVu ⟨i, hi⟩ (Set.mem_iInter.mp hg ⟨i, hi⟩)),
    IsConvex.iInter fun i ↦ (hVc i).preimage (Pi.projMedianHom i.1)⟩⟩

instance Prod.instLocallyConvexMedian {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    [TopologicalSpace M] [TopologicalSpace N] [LocallyConvexMedian M] [LocallyConvexMedian N] :
    LocallyConvexMedian (M × N) := ⟨fun p U hU ↦ by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V₁, hV₁, hV₁A, hV₁c⟩ := LocallyConvexMedian.nhd_basis_convex p.1 A hA
  obtain ⟨V₂, hV₂, hV₂B, hV₂c⟩ := LocallyConvexMedian.nhd_basis_convex p.2 B hB
  exact ⟨(Prod.fstMedianHom ⁻¹' V₁) ∩ (Prod.sndMedianHom ⁻¹' V₂),
    Filter.inter_mem (continuous_fst.continuousAt hV₁) (continuous_snd.continuousAt hV₂),
    fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ hAB ⟨hV₁A hx, hV₂B hy⟩,
    (hV₁c.preimage Prod.fstMedianHom).inter (hV₂c.preimage Prod.sndMedianHom)⟩⟩

instance Prod.instLocallyOpenConvexMedian {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    [TopologicalSpace M] [TopologicalSpace N] [LocallyOpenConvexMedian M]
    [LocallyOpenConvexMedian N] : LocallyOpenConvexMedian (M × N) := ⟨fun p U hU ↦ by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V₁, hV₁o, hpV₁, hV₁A, hV₁c⟩ := LocallyOpenConvexMedian.open_nhd_basis_convex p.1 A hA
  obtain ⟨V₂, hV₂o, hpV₂, hV₂B, hV₂c⟩ := LocallyOpenConvexMedian.open_nhd_basis_convex p.2 B hB
  exact ⟨(Prod.fstMedianHom ⁻¹' V₁) ∩ (Prod.sndMedianHom ⁻¹' V₂),
    (hV₁o.preimage continuous_fst).inter (hV₂o.preimage continuous_snd), ⟨hpV₁, hpV₂⟩,
    fun ⟨_, _⟩ ⟨hx, hy⟩ ↦ hAB ⟨hV₁A hx, hV₂B hy⟩,
    (hV₁c.preimage Prod.fstMedianHom).inter (hV₂c.preimage Prod.sndMedianHom)⟩⟩

instance Subtype.instLocallyConvexMedian {M : Type*} [MedianAlgebra M]
    [TopologicalSpace M] [LocallyConvexMedian M] (S : Set M) [IsMedianSubalgebra S] :
    LocallyConvexMedian S := ⟨fun x U hU ↦ by
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp (nhds_subtype S x ▸ hU)
  obtain ⟨V, hVnhd, hVW, hVc⟩ := LocallyConvexMedian.nhd_basis_convex (x : M) W hW
  exact ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hVnhd,
    (Set.preimage_mono hVW).trans hWU, hVc.preimage (IsMedianSubalgebra.subtypeHom S)⟩⟩

instance Subtype.instLocallyOpenConvexMedian {M : Type*} [MedianAlgebra M]
    [TopologicalSpace M] [LocallyOpenConvexMedian M] (S : Set M) [IsMedianSubalgebra S] :
    LocallyOpenConvexMedian S := ⟨fun x U hU ↦ by
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp (nhds_subtype S x ▸ hU)
  obtain ⟨V, hVo, hxV, hVW, hVc⟩ := LocallyOpenConvexMedian.open_nhd_basis_convex (x : M) W hW
  exact ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, hxV,
    (Set.preimage_mono hVW).trans hWU, hVc.preimage (IsMedianSubalgebra.subtypeHom S)⟩⟩

end LocalConvexityInstances

section EquivTransport

open MedianAlgebra

variable {M N : Type*} [MedianAlgebra M] [MedianAlgebra N] [TopologicalSpace M] [TopologicalSpace N]

/-- Transport of `ContinuousMedian` backwards along a `ContinuousMedianEquiv`. -/
theorem ContinuousMedianEquiv.continuousMedian (e : ContinuousMedianEquiv M N)
    [ContinuousMedian N] : ContinuousMedian M := ⟨by
  rw [show (fun p : M × M × M ↦ median p.1 p.2.1 p.2.2) =
      fun p ↦ e.symm (median (e p.1) (e p.2.1) (e p.2.2)) from by ext ⟨x, y, z⟩; simp]
  exact e.continuous_symm.comp (Continuous.median (e.continuous.comp continuous_fst)
    (e.continuous.comp (continuous_fst.comp continuous_snd))
    (e.continuous.comp (continuous_snd.comp continuous_snd)))⟩

/-- Transport of `LocallyOpenConvexMedian` backwards along a `ContinuousMedianEquiv`. -/
theorem ContinuousMedianEquiv.locallyOpenConvexMedian (e : ContinuousMedianEquiv M N)
    [LocallyOpenConvexMedian N] : LocallyOpenConvexMedian M := ⟨fun x U hU ↦ by
  have hU' : U ∈ 𝓝 (e.symm (e x)) := by simpa using hU
  obtain ⟨V, hVo, hxV, hVU, hVc⟩ :=
    LocallyOpenConvexMedian.open_nhd_basis_convex (e x) _ (e.continuous_symm.continuousAt hU')
  exact ⟨e ⁻¹' V, hVo.preimage e.continuous, hxV, fun y hy ↦ by
    have hy' : e.symm (e y) ∈ U := hVU hy; simpa using hy',
    hVc.preimage e.toMedianEquiv.toMedianHom⟩⟩

end EquivTransport

namespace MedianAlgebra

section ScloccDef
/-- A topological median algebra is **sclocc** if it has a continuous median operation and is
locally open-convex, compact, Hausdorff, and second countable. -/
@[expose] def IsSclocc (M : Type*) [MedianAlgebra M] [TopologicalSpace M] : Prop :=
  ContinuousMedian M ∧ LocallyOpenConvexMedian M ∧ CompactSpace M ∧ T2Space M ∧
    SecondCountableTopology M

lemma isSclocc_def (M : Type*) [MedianAlgebra M] [TopologicalSpace M] :
    IsSclocc M = (ContinuousMedian M ∧ LocallyOpenConvexMedian M ∧ CompactSpace M ∧ T2Space M ∧
      SecondCountableTopology M) := rfl

lemma isSclocc_iff {M : Type*} [MedianAlgebra M] [TopologicalSpace M] :
    IsSclocc M ↔ ContinuousMedian M ∧ LocallyOpenConvexMedian M ∧ CompactSpace M ∧ T2Space M ∧
      SecondCountableTopology M := Iff.rfl
end ScloccDef

section EquivAndSclocc
variable {M N : Type*} [MedianAlgebra M] [MedianAlgebra N] [TopologicalSpace M] [TopologicalSpace N]

theorem IsSclocc.continuousMedian (h : IsSclocc M) : ContinuousMedian M := h.1

theorem IsSclocc.locallyOpenConvexMedian (h : IsSclocc M) : LocallyOpenConvexMedian M := h.2.1

theorem IsSclocc.locallyConvexMedian (h : IsSclocc M) : LocallyConvexMedian M :=
  let _ := h.2.1; inferInstance

theorem IsSclocc.compactSpace (h : IsSclocc M) : CompactSpace M := h.2.2.1

theorem IsSclocc.t2Space (h : IsSclocc M) : T2Space M := h.2.2.2.1

theorem IsSclocc.secondCountableTopology (h : IsSclocc M) : SecondCountableTopology M := h.2.2.2.2

/-- Countable products of sclocc median algebras are sclocc. -/
theorem IsSclocc.pi {ι : Type*} [Countable ι] {P : ι → Type*} [∀ i, MedianAlgebra (P i)]
    [∀ i, TopologicalSpace (P i)] (hP : ∀ i, IsSclocc (P i)) : IsSclocc (∀ i, P i) := by
  let _ := fun i ↦ (hP i).1; let _ := fun i ↦ (hP i).2.1; let _ := fun i ↦ (hP i).2.2.1
  let _ := fun i ↦ (hP i).2.2.2.1; let _ := fun i ↦ (hP i).2.2.2.2
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Binary products of sclocc median algebras are sclocc. -/
theorem IsSclocc.prod (hM : IsSclocc M) (hN : IsSclocc N) : IsSclocc (M × N) := by
  let _ := hM.1; let _ := hM.2.1; let _ := hM.2.2.1; let _ := hM.2.2.2.1; let _ := hM.2.2.2.2
  let _ := hN.1; let _ := hN.2.1; let _ := hN.2.2.1; let _ := hN.2.2.2.1; let _ := hN.2.2.2.2
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Every closed median subalgebra of a sclocc median algebra is sclocc. -/
theorem IsSclocc.closedSubalgebra (hM : IsSclocc M) (S : Set M) [IsMedianSubalgebra S]
    (hS : IsClosed S) : IsSclocc S := by
  let _ := hM.1; let _ := hM.2.1; let _ := hM.2.2.1; let _ := hM.2.2.2.1; let _ := hM.2.2.2.2
  exact ⟨inferInstance, inferInstance, isCompact_iff_compactSpace.mp hS.isCompact,
    inferInstance, inferInstance⟩

/-- Every Boolean cube `I → Bool` (for arbitrary `I`) is compact Hausdorff and locally
open-convex. -/
theorem cube_locallyOpenConvex_compact (I : Type*) :
    ContinuousMedian (I → Bool) ∧ LocallyOpenConvexMedian (I → Bool) ∧
      CompactSpace (I → Bool) ∧ T2Space (I → Bool) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Every countable Boolean cube `I → Bool` is a sclocc median algebra. -/
theorem isSclocc_pi_bool (I : Type*) [Countable I] : IsSclocc (I → Bool) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end EquivAndSclocc

end MedianAlgebra

/-- Invariance of `IsSclocc` under topological median algebra isomorphism. -/
theorem ContinuousMedianEquiv.isSclocc_iff {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    [TopologicalSpace M] [TopologicalSpace N] (e : ContinuousMedianEquiv M N) :
    MedianAlgebra.IsSclocc M ↔ MedianAlgebra.IsSclocc N := by
  constructor <;> intro h <;> let _ := h.1 <;> let _ := h.2.1 <;> let _ := h.2.2.1 <;>
    let _ := h.2.2.2.1 <;> let _ := h.2.2.2.2
  · exact ⟨e.symm.continuousMedian, e.symm.locallyOpenConvexMedian, e.toHomeomorph.compactSpace,
      e.symm.toHomeomorph.isEmbedding.t2Space,
      e.symm.toHomeomorph.isEmbedding.secondCountableTopology⟩
  · exact ⟨e.continuousMedian, e.locallyOpenConvexMedian, e.symm.toHomeomorph.compactSpace,
      e.toHomeomorph.isEmbedding.t2Space, e.toHomeomorph.isEmbedding.secondCountableTopology⟩

namespace MedianAlgebra

section Closures
variable {M : Type*} [MedianAlgebra M] [TopologicalSpace M]

/-- In a topological median algebra, the closure of a convex set is convex. -/
theorem IsConvex.closure [ContinuousMedian M] {C : Set M} (hC : IsConvex C) :
    IsConvex (_root_.closure C) := fun x hx y hy u hu ↦ by
  let F : M × M × M → M := fun p ↦ median p.1 p.2.1 p.2.2
  have hcl : _root_.closure C ×ˢ (_root_.closure C ×ˢ Set.univ) ⊆ F ⁻¹' _root_.closure C := by
    rw [← closure_univ, ← closure_prod_eq, ← closure_prod_eq]
    exact closure_minimal (fun ⟨_, _, _⟩ ⟨ha, hb, _⟩ ↦
      subset_closure (hC ha hb (median_mem_interval _ _ _)))
      (isClosed_closure.preimage ContinuousMedian.continuous_median)
  rw [← mem_interval_iff.mp hu]; exact hcl (a := (x, y, u)) ⟨hx, hy, trivial⟩

/-- In a regular locally open-convex topological median algebra, every point has a neighborhood
basis of closed convex neighborhoods. -/
theorem exists_isClosed_isConvex_nhd_subset [RegularSpace M] [LocallyOpenConvexMedian M]
    [ContinuousMedian M] (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, IsClosed K ∧ IsConvex K ∧ K ⊆ U := by
  obtain ⟨K, hKnhd, hKclosed, hKU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨V, hVo, hxV, hVK, hVc⟩ := LocallyOpenConvexMedian.open_nhd_basis_convex x K hKnhd
  exact ⟨_root_.closure V, Filter.mem_of_superset (hVo.mem_nhds hxV) subset_closure,
    isClosed_closure, hVc.closure, (closure_minimal hVK hKclosed).trans hKU⟩

end Closures

end MedianAlgebra

/-- In a topological median algebra, the closure of a median subalgebra is a median subalgebra. -/
theorem IsMedianSubalgebra.closure {M : Type*} [MedianAlgebra M] [TopologicalSpace M]
    [MedianAlgebra.ContinuousMedian M] {S : Set M} (hS : IsMedianSubalgebra S) :
    IsMedianSubalgebra (_root_.closure S) := ⟨fun x y z hx hy hz ↦ by
  let F : M × M × M → M := fun p ↦ median p.1 p.2.1 p.2.2
  have hcl : _root_.closure S ×ˢ (_root_.closure S ×ˢ _root_.closure S) ⊆
      F ⁻¹' _root_.closure S := by
    rw [← closure_prod_eq, ← closure_prod_eq]
    exact closure_minimal (fun ⟨_, _, _⟩ ⟨ha, hb, hc⟩ ↦ subset_closure (hS.median_mem ha hb hc))
      (isClosed_closure.preimage MedianAlgebra.ContinuousMedian.continuous_median)
  exact hcl (a := (x, y, z)) ⟨hx, hy, hz⟩⟩

namespace MedianAlgebra

/-! ### Closed intervals, continuous gate projections, and clopen half-spaces -/

section GateAndHalfSpaceTopology
variable {M : Type*} [MedianAlgebra M] [TopologicalSpace M]

/-- In a Hausdorff topological median algebra, every median interval `interval x y` is closed. -/
theorem isClosed_interval [T2Space M] [ContinuousMedian M] (x y : M) : IsClosed (interval x y) :=
  isClosed_eq (continuous_median_right x y) continuous_id

/-- In a Hausdorff topological median algebra, every gate-convex set is closed. -/
theorem IsGateConvex.isClosed [T2Space M] [ContinuousMedian M] {C : Set M}
    (hC : IsGateConvex C) : IsClosed C := by
  rw [← closure_subset_iff_isClosed]; intro y hy
  have hS : IsClosed {z : M | median y z (gateProj C hC y) = gateProj C hC y} :=
    isClosed_eq (continuous_median_mid y (gateProj C hC y)) continuous_const
  have hCS : C ⊆ {z : M | median y z (gateProj C hC y) = gateProj C hC y} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq, ← mem_interval_iff]; exact mem_interval_gateProj C hC y hz
  have hyS := closure_minimal hCS hS hy
  rw [Set.mem_ofPred_eq, median_self_left] at hyS; exact hyS ▸ gateProj_mem C hC y

/-- In a `T₁` locally convex topological median algebra, every gate-convex set is closed. -/
theorem IsGateConvex.isClosed_of_locallyConvex [T1Space M] [LocallyConvexMedian M] {C : Set M}
    (hC : IsGateConvex C) : IsClosed C := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
  have hyx : gateProj C hC x ≠ x := fun h ↦ hx (h ▸ gateProj_mem C hC x)
  obtain ⟨V, hVnhd, hVy, hVc⟩ := LocallyConvexMedian.nhd_basis_convex x ({gateProj C hC x}ᶜ)
    (isOpen_compl_singleton.mem_nhds hyx.symm)
  exact Filter.mem_of_superset hVnhd fun _ hzV hzC ↦
    hVy (hVc (mem_of_mem_nhds hVnhd) hzV (mem_interval_gateProj C hC x hzC)) rfl

/-- In a compact Hausdorff topological median algebra, every nonempty closed convex subset is
gate-convex. -/
theorem IsConvex.isGateConvex_of_isClosed [CompactSpace M] [T2Space M] [ContinuousMedian M]
    {C : Set M} (hCconv : IsConvex C) (hCne : C.Nonempty) (hCclosed : IsClosed C) :
    IsGateConvex C := fun x ↦ by
  let F : C → Set M := fun z ↦ C ∩ interval x z.1
  have hfin : ∀ t : Finset C, (Set.univ ∩ ⋂ z ∈ t, F z).Nonempty := fun t ↦ by
    rcases t.eq_empty_or_nonempty with rfl | htne
    · obtain ⟨z₀, hz₀⟩ := hCne; exact ⟨z₀, by simp⟩
    · rw [Set.univ_inter]
      refine sInter_finset_nonempty_of_pairwise_nonempty_inter htne
        (fun z _ ↦ hCconv.inter (isConvex_interval x z.1)) fun z₁ _ z₂ _ ↦ ?_
      refine ⟨median x z₁.1 z₂.1, ⟨?_, median_mem_interval x z₁.1 z₂.1⟩, ?_,
        median_comm_right x z₂.1 z₁.1 ▸ median_mem_interval x z₂.1 z₁.1⟩
      · rw [median_rotate]; exact hCconv z₁.2 z₂.2 (median_mem_interval z₁.1 z₂.1 x)
      · rw [median_rotate]; exact hCconv z₁.2 z₂.2 (median_mem_interval z₁.1 z₂.1 x)
  obtain ⟨y, -, hy⟩ := isCompact_univ.inter_iInter_nonempty F
    (fun z ↦ hCclosed.inter (isClosed_interval x z.1)) hfin
  obtain ⟨z₀, hz₀⟩ := hCne
  exact ⟨y, (Set.mem_iInter.mp hy ⟨z₀, hz₀⟩).1, fun z hz ↦ (Set.mem_iInter.mp hy ⟨z, hz⟩).2⟩

/-- In a compact Hausdorff topological median algebra, a nonempty subset is gate-convex iff it is
closed and convex. -/
theorem isGateConvex_iff_isClosed_and_isConvex [CompactSpace M] [T2Space M] [ContinuousMedian M]
    {C : Set M} (hCne : C.Nonempty) : IsGateConvex C ↔ IsClosed C ∧ IsConvex C :=
  ⟨fun h ↦ ⟨h.isClosed, h.isConvex⟩, fun ⟨hcl, hcv⟩ ↦ hcv.isGateConvex_of_isClosed hCne hcl⟩

/-- In a compact Hausdorff topological median algebra, the gate projection onto any gate-convex
subset is continuous. -/
theorem continuous_gateProj [CompactSpace M] [T2Space M] [ContinuousMedian M]
    {C : Set M} (hC : IsGateConvex C) : Continuous (gateProj C hC) := by
  rw [continuous_iff_isClosed_graph]
  have hgraph : (gateProj C hC).graph =
      {p : M × M | p.2 ∈ C} ∩ ⋂ z ∈ C, {p : M × M | median p.1 z p.2 = p.2} := by
    ext ⟨x, y⟩; simp only [Function.graph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      ← mem_interval_iff]; rw [eq_comm, eq_gateProj_iff hC, isGate_iff]
  rw [hgraph]; exact (hC.isClosed.preimage continuous_snd).inter (isClosed_biInter fun _ _ ↦
    isClosed_eq (Continuous.median continuous_fst continuous_const continuous_snd) continuous_snd)

/-- A half-space `h` is **admissible** if `h` is open and `hᶜ` has nonempty interior. -/
@[expose] def IsAdmissibleHalfSpace (h : Set M) : Prop :=
  IsHalfSpace h ∧ IsOpen h ∧ (interior hᶜ).Nonempty

lemma isAdmissibleHalfSpace_def (h : Set M) :
    IsAdmissibleHalfSpace h = (IsHalfSpace h ∧ IsOpen h ∧ (interior hᶜ).Nonempty) := rfl

@[grind =] lemma isAdmissibleHalfSpace_iff {h : Set M} :
    IsAdmissibleHalfSpace h ↔ IsHalfSpace h ∧ IsOpen h ∧ (interior hᶜ).Nonempty := Iff.rfl

theorem IsAdmissibleHalfSpace.isHalfSpace {h : Set M} (hh : IsAdmissibleHalfSpace h) :
    IsHalfSpace h := hh.1

theorem IsAdmissibleHalfSpace.isOpen {h : Set M} (hh : IsAdmissibleHalfSpace h) : IsOpen h := hh.2.1

theorem IsAdmissibleHalfSpace.interior_compl_nonempty {h : Set M}
    (hh : IsAdmissibleHalfSpace h) : (interior hᶜ).Nonempty := hh.2.2

/-- A half-space `h` is **clopen** if `h` is both open and closed. -/
@[expose] def IsClopenHalfSpace (h : Set M) : Prop := IsHalfSpace h ∧ IsClopen h

lemma isClopenHalfSpace_def (h : Set M) :
    IsClopenHalfSpace h = (IsHalfSpace h ∧ IsClopen h) := rfl

@[simp, grind =] lemma isClopenHalfSpace_iff {h : Set M} :
    IsClopenHalfSpace h ↔ IsHalfSpace h ∧ IsClopen h := Iff.rfl

theorem IsClopenHalfSpace.compl {h : Set M} (hh : IsClopenHalfSpace h) :
    IsClopenHalfSpace hᶜ := ⟨hh.1.compl, hh.2.compl⟩

theorem IsClopenHalfSpace.isAdmissibleHalfSpace {h : Set M} (hh : IsClopenHalfSpace h) :
    IsAdmissibleHalfSpace h :=
  ⟨hh.1, hh.2.isOpen, by rw [hh.2.compl.isOpen.interior_eq]; exact hh.1.compl_nonempty⟩

variable (M) in
/-- The set of clopen half-spaces in `M`. -/
@[expose] def clopenHalfSpaces : Set (HalfSpace M) := {h : HalfSpace M | IsClopen (h : Set M)}

lemma clopenHalfSpaces_def :
    clopenHalfSpaces M = {h : HalfSpace M | IsClopen (h : Set M)} := rfl

@[simp, grind =] lemma mem_clopenHalfSpaces_iff {h : HalfSpace M} :
    h ∈ clopenHalfSpaces M ↔ IsClopen (h : Set M) := Iff.rfl

variable (M) in
/-- The set of clopen walls in `M` (walls admitting a clopen half-space representative). -/
@[expose] def clopenWalls : Set (Wall M) :=
  {w : Wall M | ∃ h : HalfSpace M, h.toWall = w ∧ IsClopen (h : Set M)}

lemma clopenWalls_def :
    clopenWalls M = {w : Wall M | ∃ h : HalfSpace M, h.toWall = w ∧ IsClopen (h : Set M)} := rfl

@[grind =] lemma mem_clopenWalls_iff {w : Wall M} :
    w ∈ clopenWalls M ↔ ∃ h : HalfSpace M, h.toWall = w ∧ IsClopen (h : Set M) := Iff.rfl

/-- If `w ∈ clopenWalls M`, any half-space representative `h` of `w` is clopen. -/
theorem isClopen_of_toWall_mem_clopenWalls {h : HalfSpace M} (hw : h.toWall ∈ clopenWalls M) :
    IsClopen (h : Set M) := by
  obtain ⟨_, hh', hcl⟩ := hw
  rcases Wall.mk_eq_mk_iff.mp hh' with rfl | rfl
  · exact hcl
  · exact by simpa using hcl.compl

/-- The characteristic homomorphism `h.toMedianHom : M → Bool` of a clopen half-space is
continuous. -/
theorem HalfSpace.continuous_toMedianHom {h : HalfSpace M} (hcl : IsClopen (h : Set M)) :
    Continuous h.toMedianHom := by
  rw [continuous_discrete_rng]; intro b; cases b
  · exact (by ext x; simp : h.toMedianHom ⁻¹' {false} = (h : Set M)ᶜ) ▸ hcl.compl.isOpen
  · exact (by ext x; simp : h.toMedianHom ⁻¹' {true} = (h : Set M)) ▸ hcl.isOpen

/-- Every compact second-countable space has countably many clopen subsets, and hence countably
many clopen walls. -/
theorem countable_clopenWalls [CompactSpace M] [SecondCountableTopology M] :
    (clopenWalls M).Countable := by
  let B := TopologicalSpace.countableBasis M
  let F : Finset B → Set M := fun s ↦ ⋃ b ∈ s, (b : Set M)
  have hcl_sub : {s : Set M | IsClopen s} ⊆ Set.range F := fun s hs ↦ by
    have hcov : s ⊆ ⋃ b : {b : B // (b : Set M) ⊆ s}, (b.1 : Set M) := fun x hx ↦ by
      obtain ⟨b, hbB, hxb, hbs⟩ :=
        (TopologicalSpace.isBasis_countableBasis M).mem_nhds_iff.mp (hs.isOpen.mem_nhds hx)
      exact Set.mem_iUnion.mpr ⟨⟨⟨b, hbB⟩, hbs⟩, hxb⟩
    obtain ⟨t, ht⟩ := hs.isClosed.isCompact.elim_finite_subcover
      (fun b : {b : B // (b : Set M) ⊆ s} ↦ (b.1 : Set M))
      (fun b ↦ TopologicalSpace.isOpen_of_mem_countableBasis b.1.2) hcov
    classical
    refine ⟨t.image Subtype.val, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · rcases Set.mem_iUnion₂.mp hx with ⟨_, hb, hxb⟩
      rcases Finset.mem_image.mp hb with ⟨⟨_, hbs⟩, _, rfl⟩; exact hbs hxb
    · obtain ⟨b, hbt, hxb⟩ := Set.mem_iUnion₂.mp (ht hx)
      exact Set.mem_iUnion₂.mpr ⟨b.1, Finset.mem_image_of_mem _ hbt, hxb⟩
  have : Countable {s : Set M | IsClopen s} := ((Set.countable_range F).mono hcl_sub).to_subtype
  have hcnt : (clopenHalfSpaces M).Countable := Set.countable_coe_iff.mp
    (Function.Injective.countable (f := fun h : clopenHalfSpaces M ↦
      (⟨(h.1 : Set M), h.2⟩ : {s : Set M | IsClopen s})) fun _ _ heq ↦
      Subtype.ext (SetLike.coe_injective (congrArg Subtype.val heq)))
  have himg : clopenWalls M ⊆ HalfSpace.toWall '' clopenHalfSpaces M := by
    rintro w ⟨h, hw, hcl⟩; exact ⟨h, hcl, hw⟩
  exact (hcnt.image HalfSpace.toWall).mono himg

private lemma coord_set_unique {I : Type*} {i₁ i₂ : I} {b₁ b₂ : Bool}
    (h : {f : I → Bool | f i₁ = b₁} = {f : I → Bool | f i₂ = b₂}) : i₁ = i₂ ∧ b₁ = b₂ := by
  classical
  have hi : i₁ = i₂ := by
    by_contra hne
    have hu : (fun k : I ↦ if k = i₁ then b₁ else !b₂) ∈ {f : I → Bool | f i₁ = b₁} := by simp
    rw [h, Set.mem_ofPred_eq] at hu; simp only [Ne.symm hne, ↓reduceIte, Bool.not_eq_self] at hu
  exact ⟨hi, by have hc : (fun _ : I ↦ b₁) ∈ {f : I → Bool | f i₂ = b₂} := h ▸ rfl; exact hc⟩

private lemma isClopen_coord_pi_bool {I : Type*} (i : I) (b : Bool) :
    IsHalfSpace {f : I → Bool | f i = b} ∧ IsClopen {f : I → Bool | f i = b} := by
  refine ⟨⟨⟨fun _ ↦ b, rfl⟩, ⟨fun _ ↦ !b, by simp⟩, ?_, ?_⟩,
    (isClopen_discrete {b}).preimage (continuous_apply i)⟩
  · intro f hf g hg u hu
    have hk := congrFun (mem_interval_iff.mp hu) i; rw [Set.mem_ofPred_eq] at hf hg ⊢
    rw [Pi.median_apply, hf, hg, median_self_left] at hk; exact hk.symm
  · intro f hf g hg u hu
    have hk := congrFun (mem_interval_iff.mp hu) i
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hf hg ⊢; rw [Pi.median_apply] at hk
    intro hui; cases hfi : f i <;> cases hgi : g i <;> cases hb : b <;> cases hui' : u i <;>
      simp_all

/-- Every clopen half-space of a Boolean cube `I → Bool` is a unique coordinate half-space
`{f | f i = b}`. -/
theorem isClopen_halfSpace_pi_bool_iff {I : Type*} (h : Set (I → Bool)) :
    IsHalfSpace h ∧ IsClopen h ↔ ∃! p : I × Bool, h = {f : I → Bool | f p.1 = p.2} := by
  constructor
  · rintro ⟨hh, hcl⟩
    have hcov : ∀ f ∈ h, ∃ t : Finset I,
        f ∈ {g : I → Bool | ∀ i ∈ t, g i = f i} ∧ {g : I → Bool | ∀ i ∈ t, g i = f i} ⊆ h := by
      intro f hf; obtain ⟨t, u, huo, hsub⟩ := isOpen_pi_iff.mp hcl.isOpen f hf
      exact ⟨t, fun _ _ ↦ rfl, fun g hg ↦ hsub fun i hi ↦ (hg i hi) ▸ (huo i hi).2⟩
    classical
    choose t ht_mem ht_sub using hcov
    let U (f : h) : Set (I → Bool) := {g : I → Bool | ∀ i ∈ t f.1 f.2, g i = f.1 i}
    have hUo (f : h) : IsOpen (U f) := by
      rw [show U f = ⋂ i ∈ t f.1 f.2, (fun g : I → Bool ↦ g i) ⁻¹' {f.1 i} by ext g; simp [U]]
      exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)
    obtain ⟨K, hK⟩ := hcl.isClosed.isCompact.elim_finite_subcover U hUo
      fun f hf ↦ Set.mem_iUnion.mpr ⟨⟨f, hf⟩, ht_mem f hf⟩
    let S : Finset I := K.biUnion fun f ↦ t f.1 f.2
    have hdep : ∀ g₁ g₂ : I → Bool, (∀ i ∈ S, g₁ i = g₂ i) → (g₁ ∈ h ↔ g₂ ∈ h) := by
      suffices hfwd : ∀ g₁ g₂ : I → Bool, (∀ i ∈ S, g₁ i = g₂ i) → g₁ ∈ h → g₂ ∈ h from
        fun g₁ g₂ hS ↦ ⟨hfwd g₁ g₂ hS, hfwd g₂ g₁ fun i hi ↦ (hS i hi).symm⟩
      intro g₁ g₂ hS hg₁; obtain ⟨_, ⟨f, rfl⟩, hfU⟩ := hK hg₁
      obtain ⟨hfK, hfg₁⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hfU
      exact ht_sub f.1 f.2 fun i hi ↦
        (hS i (Finset.mem_biUnion.mpr ⟨f, hfK, hi⟩)).symm.trans (hfg₁ i hi)
    let r : MedianHom (I → Bool) (S → Bool) := ⟨fun g i ↦ g i.1, fun _ _ _ ↦ rfl⟩
    let e : MedianHom (S → Bool) (I → Bool) :=
      ⟨fun v i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else false, fun _ _ _ ↦ by
        ext i; simp only [Pi.median_apply]; split_ifs <;> rfl⟩
    have hre (g : I → Bool) : e (r g) ∈ h ↔ g ∈ h := hdep _ _ fun i hi ↦ by simp [e, r, hi]
    have he_hs : IsHalfSpace (e ⁻¹' h) := ⟨let ⟨g, hg⟩ := hh.nonempty; ⟨r g, (hre g).mpr hg⟩,
      let ⟨g, hg⟩ := hh.compl_nonempty; ⟨r g, fun hm ↦ hg ((hre g).mp hm)⟩,
      hh.isConvex.preimage e, hh.compl_isConvex.preimage e⟩
    let eqFin : S ≃ Fin S.card := S.equivFin
    let φ : MedianEquiv (Fin S.card → Bool) (S → Bool) :=
      ⟨{ toFun := fun v i ↦ v (eqFin i), invFun := fun w k ↦ w (eqFin.symm k),
         left_inv := fun _ ↦ funext fun _ ↦ by simp,
         right_inv := fun _ ↦ funext fun _ ↦ by simp }, fun _ _ _ ↦ rfl⟩
    obtain ⟨⟨k₀, b₀⟩, hk₀, -⟩ := (isHalfSpace_fin_bool_iff _).mp
      (he_hs.preimage_of_surjective (f := φ.toMedianHom) φ.surjective)
    let i₀ : S := eqFin.symm k₀
    have heq_h : h = {g : I → Bool | g i₀.1 = b₀} := by
      ext g; rw [← hre g]; simpa [φ, i₀, r] using Set.ext_iff.mp hk₀ (φ.symm (r g))
    exact ⟨(i₀.1, b₀), heq_h, fun ⟨j, b⟩ hj ↦
      let ⟨hij, hbb⟩ := coord_set_unique (hj.symm.trans heq_h); Prod.ext hij hbb⟩
  · rintro ⟨⟨i, b⟩, rfl, -⟩; exact isClopen_coord_pi_bool i b

/-- The clopen walls of any Boolean cube `I → Bool` are separating. -/
theorem isSeparatingWalls_clopenWalls_pi_bool (I : Type*) :
    IsSeparatingWalls (clopenWalls (I → Bool)) := by
  rw [isSeparatingWalls_iff_exists_halfSpace]; intro f g hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; have hcl := isClopen_coord_pi_bool i (f i)
  let h : HalfSpace (I → Bool) := ⟨{u : I → Bool | u i = f i}, hcl.1⟩
  exact ⟨h, ⟨h, rfl, hcl.2⟩, rfl, fun hg ↦ hi hg.symm⟩

/-- Any two distinct clopen walls of a Boolean cube `I → Bool` are transverse. -/
theorem areTransverseWalls_clopenWalls_pi_bool {I : Type*} {w₁ w₂ : Wall (I → Bool)}
    (hw₁ : w₁ ∈ clopenWalls (I → Bool)) (hw₂ : w₂ ∈ clopenWalls (I → Bool)) (hne : w₁ ≠ w₂) :
    AreTransverseWalls w₁ w₂ := by
  classical
  obtain ⟨h₁, rfl, hcl₁⟩ := hw₁; obtain ⟨h₂, rfl, hcl₂⟩ := hw₂
  obtain ⟨⟨i₁, b₁⟩, hh₁, -⟩ := (isClopen_halfSpace_pi_bool_iff _).mp ⟨h₁.isHalfSpace, hcl₁⟩
  obtain ⟨⟨i₂, b₂⟩, hh₂, -⟩ := (isClopen_halfSpace_pi_bool_iff _).mp ⟨h₂.isHalfSpace, hcl₂⟩
  have hi_ne : i₁ ≠ i₂ := by
    rintro rfl; apply hne
    have hcomp (b : Bool) (h1 : (h₁ : Set (I → Bool)) = {f | f i₁ = b})
        (h2 : (h₂ : Set (I → Bool)) = {f | f i₁ = !b}) : h₁.toWall = h₂.toWall := by
      rw [← h₂.toWall_compl]; refine congrArg HalfSpace.toWall (SetLike.coe_injective ?_)
      rw [h1, HalfSpace.coe_compl, h2]; ext f; simp
    cases hb : b₁ <;> cases hb' : b₂
    · exact congrArg HalfSpace.toWall (SetLike.coe_injective (hh₁.trans (hb ▸ hb' ▸ hh₂.symm)))
    · exact hcomp false (hb ▸ hh₁) (by simpa [hb'] using hh₂)
    · exact hcomp true (hb ▸ hh₁) (by simpa [hb'] using hh₂)
    · exact congrArg HalfSpace.toWall (SetLike.coe_injective (hh₁.trans (hb ▸ hb' ▸ hh₂.symm)))
  rw [areTransverseWalls_iff, hh₁, hh₂]
  have pt (c₁ c₂ : Bool) : ∃ f : I → Bool, f i₁ = c₁ ∧ f i₂ = c₂ :=
    ⟨fun k ↦ if k = i₁ then c₁ else c₂, by simp, by simp [hi_ne.symm]⟩
  obtain ⟨f₁₁, hf₁₁⟩ := pt b₁ b₂; obtain ⟨f₁₀, hf₁₀⟩ := pt b₁ (!b₂)
  obtain ⟨f₀₁, hf₀₁⟩ := pt (!b₁) b₂; obtain ⟨f₀₀, hf₀₀⟩ := pt (!b₁) (!b₂)
  exact ⟨⟨f₁₁, hf₁₁.1, hf₁₁.2⟩, ⟨f₁₀, hf₁₀.1, by simp [hf₁₀.2]⟩,
    ⟨f₀₁, by simp [hf₀₁.1], hf₀₁.2⟩, ⟨f₀₀, by simp [hf₀₀.1], by simp [hf₀₀.2]⟩⟩

end GateAndHalfSpaceTopology

/-! ### Cube characterization and topological separation -/

section CubeAndSeparation
variable {M : Type*} [MedianAlgebra M] [TopologicalSpace M]

/-- In a compact topological median algebra, a family of clopen walls is transverse iff
its distinct elements are pairwise transverse. -/
theorem isTransverseWalls_clopen_iff_pairwise [Nonempty M] [CompactSpace M]
    {W : Set (Wall M)} (hW : W ⊆ clopenWalls M) :
    IsTransverseWalls W ↔ W.Pairwise AreTransverseWalls := by
  classical
  let σ : W → HalfSpace M := fun w ↦ (hW w.2).choose
  have hσ : ∀ w : W, (σ w).toWall = w.1 := fun w ↦ (hW w.2).choose_spec.1
  have hσ_cl : ∀ w : W, IsClopen (σ w : Set M) := fun w ↦ (hW w.2).choose_spec.2
  rw [isTransverseWalls_iff hσ]; constructor
  · intro hsurj w₁ hw₁ w₂ hw₂ hne
    have h1 : w₁ = (σ ⟨w₁, hw₁⟩).toWall := (hσ ⟨w₁, hw₁⟩).symm
    have h2 : w₂ = (σ ⟨w₂, hw₂⟩).toWall := (hσ ⟨w₂, hw₂⟩).symm
    rw [h1, h2, areTransverseWalls_iff]
    have quad (b₁ b₂ : Bool) : ∃ x : M,
        (if b₁ then x ∈ σ ⟨w₁, hw₁⟩ else x ∉ σ ⟨w₁, hw₁⟩) ∧
        (if b₂ then x ∈ σ ⟨w₂, hw₂⟩ else x ∉ σ ⟨w₂, hw₂⟩) := by
      obtain ⟨x, hx⟩ := hsurj (fun w : W ↦ if w.1 = w₁ then b₁ else b₂)
      have hx1 : (σ ⟨w₁, hw₁⟩).toMedianHom x = b₁ := by
        simpa only [wallEvalHom_apply, ↓reduceIte] using congrFun hx ⟨w₁, hw₁⟩
      have hx2 : (σ ⟨w₂, hw₂⟩).toMedianHom x = b₂ := by
        simpa only [wallEvalHom_apply, hne.symm, ↓reduceIte] using congrFun hx ⟨w₂, hw₂⟩
      refine ⟨x, ?_, ?_⟩
      · cases b₁ <;> [exact ((σ ⟨w₁, hw₁⟩).toMedianHom_eq_false_iff x).mp hx1;
          exact ((σ ⟨w₁, hw₁⟩).toMedianHom_eq_true_iff x).mp hx1]
      · cases b₂ <;> [exact ((σ ⟨w₂, hw₂⟩).toMedianHom_eq_false_iff x).mp hx2;
          exact ((σ ⟨w₂, hw₂⟩).toMedianHom_eq_true_iff x).mp hx2]
    exact ⟨quad true true, quad true false, quad false true, quad false false⟩
  · intro hpw g
    let C : W → Set M := fun w ↦ if g w then (σ w : Set M) else (σ w : Set M)ᶜ
    have hCclosed : ∀ w : W, IsClosed (C w) := fun w ↦ by
      cases hgw : g w <;> simp only [C, hgw, Bool.false_eq_true, ↓reduceIte]
      exacts [(hσ_cl w).compl.isClosed, (hσ_cl w).isClosed]
    have hfin : ∀ t : Finset W, (Set.univ ∩ ⋂ w ∈ t, C w).Nonempty := fun t ↦ by
      let W' : Set (Wall M) := (t.image Subtype.val : Finset (Wall M))
      have hW'sub : W' ⊆ W := fun u hu ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu; exact v.2
      have hT : IsTransverseWalls W' := (isTransverseWalls_finite_iff_pairwise
        (Finset.finite_toSet _)).mpr fun u₁ hu₁ u₂ hu₂ hne ↦ hpw (hW'sub hu₁) (hW'sub hu₂) hne
      obtain ⟨x, hx⟩ := hT (fun w ↦ σ ⟨w.1, hW'sub w.2⟩) (fun w ↦ hσ _)
        fun w ↦ g ⟨w.1, hW'sub w.2⟩
      refine ⟨x, trivial, Set.mem_iInter₂.mpr fun w hw ↦ ?_⟩
      have hxw := congrFun hx ⟨w.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hw)⟩
      simp only [wallEvalHom_apply] at hxw
      cases hgw : g w <;> simp only [C, hgw, Bool.false_eq_true, ↓reduceIte,
        Set.mem_compl_iff, SetLike.mem_coe]
      · exact (σ w).toMedianHom_eq_false_iff x |>.mp (by simpa [hgw] using hxw)
      · exact (σ w).toMedianHom_eq_true_iff x |>.mp (by simpa [hgw] using hxw)
    obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty C hCclosed hfin
    refine ⟨x, funext fun w ↦ ?_⟩; have hxw := Set.mem_iInter.mp hx w
    cases hgw : g w <;> simp only [C, hgw, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
      SetLike.mem_coe] at hxw
    · rw [wallEvalHom_apply]; exact ((σ w).toMedianHom_eq_false_iff x).mpr hxw
    · rw [wallEvalHom_apply]; exact ((σ w).toMedianHom_eq_true_iff x).mpr hxw

/-- The clopen walls of any Boolean cube `I → Bool` are transverse. -/
theorem isTransverseWalls_clopenWalls_pi_bool (I : Type*) :
    IsTransverseWalls (clopenWalls (I → Bool)) :=
  (isTransverseWalls_clopen_iff_pairwise Set.Subset.rfl).mpr
    fun _ hw₁ _ hw₂ hne ↦ areTransverseWalls_clopenWalls_pi_bool hw₁ hw₂ hne

/-- Continuous median equivalence `M ≃ₜ (W → Bool)` built from a separating, pairwise transverse
family of clopen walls `W` and a clopen section `σ`. -/
@[expose] noncomputable def wallEvalContinuousEquiv [Nonempty M] [CompactSpace M]
    {W : Set (Wall M)} (hW : W ⊆ clopenWalls M)
    (hsep : IsSeparatingWalls W) (hpw : W.Pairwise AreTransverseWalls)
    (σ : W → HalfSpace M) (hσ : ∀ w, (σ w).toWall = w.1) : ContinuousMedianEquiv M (W → Bool) :=
  ContinuousMedianEquiv.ofContinuousBijective
    ⟨wallEvalHom σ hσ, continuous_pi fun w ↦
      HalfSpace.continuous_toMedianHom (isClopen_of_toWall_mem_clopenWalls (hσ w ▸ hW w.2))⟩
    ⟨hsep σ hσ, (isTransverseWalls_clopen_iff_pairwise hW).mpr hpw σ hσ⟩

/-- A compact topological median algebra admits a continuous median isomorphism to a cube
`W → Bool` whenever `W ⊆ clopenWalls M` is separating and pairwise transverse. -/
theorem continuousMedianEquiv_wall_of_separating_transverse [Nonempty M] [CompactSpace M]
    {W : Set (Wall M)} (hW : W ⊆ clopenWalls M)
    (hsep : IsSeparatingWalls W) (hpw : W.Pairwise AreTransverseWalls) :
    Nonempty (ContinuousMedianEquiv M (W → Bool)) := by
  classical
  exact ⟨wallEvalContinuousEquiv hW hsep hpw (fun w ↦ (hW w.2).choose)
    fun w ↦ (hW w.2).choose_spec.1⟩

/-- **Open half-space separation**: in a compact Hausdorff topological median algebra, any disjoint
nonempty open convex set `U` and closed convex set `C` are separated by an open half-space. -/
theorem exists_isOpen_sepHalfSpace [CompactSpace M] [T2Space M] [ContinuousMedian M]
    {U C : Set M} (hUconv : IsConvex U) (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hCconv : IsConvex C) (hCclosed : IsClosed C) (hCne : C.Nonempty) (hd : Disjoint U C) :
    ∃ h : HalfSpace M, IsOpen (h : Set M) ∧ h ∈ sepHalfSpaces U C := by
  obtain ⟨c, hcC, hsep_eq⟩ :=
    exists_sepHalfSpaces_eq_singleton (hCconv.isGateConvex_of_isClosed hCne hCclosed) hUne
  let 𝔓 : Set (Set M) := {V : Set M | IsOpen V ∧ IsConvex V ∧ U ⊆ V ∧ c ∉ V}
  obtain ⟨H, _, hHmax⟩ := zorn_subset_nonempty 𝔓 (fun k hk hchain ⟨V₀, hV₀⟩ ↦ by
    refine ⟨⋃₀ k, ⟨isOpen_sUnion fun V hV ↦ (hk hV).1, ?_,
      (hk hV₀).2.2.1.trans (Set.subset_sUnion_of_mem hV₀),
      fun ⟨V, hV, hcV⟩ ↦ (hk hV).2.2.2 hcV⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro x ⟨V₁, hV₁, hx⟩ y ⟨V₂, hV₂, hy⟩ u hu
    rcases hchain.total hV₁ hV₂ with h12 | h21
    · exact Set.subset_sUnion_of_mem hV₂ ((hk hV₂).2.1 (h12 hx) hy hu)
    · exact Set.subset_sUnion_of_mem hV₁ ((hk hV₁).2.1 hx (h21 hy) hu)) U
    ⟨hUopen, hUconv, Set.Subset.rfl, fun hcU ↦ Set.disjoint_left.mp hd hcU hcC⟩
  obtain ⟨hHopen, hHconv, hUH, hcH⟩ := hHmax.prop
  have hHcconv : IsConvex Hᶜ := fun x hx y hy z hz ↦ by
    by_contra hzH; have hzH' : z ∈ H := not_not.mp hzH; let ω := median x z c
    by_cases hω : ω ∈ H
    · let π₁ : MedianHom M M := ⟨fun t ↦ median ω c t, fun a b d ↦ median_distrib_three ω c a b d⟩
      let V := π₁ ⁻¹' H
      have hHV : H ⊆ V := fun t ht ↦ hHconv ht hω
        (interval_comm ω t ▸ (isGate_interval ω c t).2 ω (left_mem_interval ω c))
      have hV𝔓 : V ∈ 𝔓 := ⟨hHopen.preimage (continuous_median_right ω c), hHconv.preimage π₁,
        hUH.trans hHV, fun hmc ↦ hcH (by simpa [V, π₁, median_self_right] using hmc)⟩
      have hxV : x ∈ V := by
        have hπx : π₁ x = ω := by
          calc median ω c x = median x ω c := (median_rotate x ω c).symm
            _ = median x (median x c z) c := by simp only [ω, median_comm_right x z c]
            _ = median x c z := by rw [median_comm_right x _ c, median_absorb_right]
            _ = ω := median_comm_right x c z
        change π₁ x ∈ H; rwa [hπx]
      exact hx (hHmax.eq_of_le hV𝔓 hHV ▸ hxV)
    · let π₂ : MedianHom M M := ⟨fun t ↦ median ω z t, fun a b d ↦ median_distrib_three ω z a b d⟩
      let V := π₂ ⁻¹' H
      have hHV : H ⊆ V := fun t ht ↦ hHconv ht hzH'
        (interval_comm z t ▸ (isGate_interval ω z t).2 z (right_mem_interval ω z))
      have hV𝔓 : V ∈ 𝔓 := by
        refine ⟨hHopen.preimage (continuous_median_right ω z), hHconv.preimage π₂, hUH.trans hHV,
          fun hmc ↦ hω ?_⟩
        have hsub : interval ω z ⊆ interval x z := by
          rw [interval_comm ω z, interval_comm x z]
          exact interval_subset_of_mem (interval_comm x z ▸ median_mem_interval x z c)
        have hcomp := gateProj_subset_comp hsub (isGateConvex_interval x z)
          (isGateConvex_interval ω z) c
        rw [gateProj_interval x z c, gateProj_interval ω z (median x z c),
          gateProj_interval ω z c] at hcomp
        change median ω z (median x z c) = median ω z c at hcomp
        exact (hcomp.symm.trans (median_self_mid ω z)) ▸ (hmc : median ω z c ∈ H)
      have hyV : y ∈ V := by
        have hzy : median y z ω = z := by
          calc median y z ω = median y z (median x z ω) := by rw [median_absorb_right x z c]
            _ = median (median y z x) (median y z z) ω := median_distrib_right y z x z ω
            _ = z := by rw [(median_rotate x y z).symm.trans (mem_interval_iff.mp hz),
                median_self_right, median_self_left]
        change π₂ y ∈ H; rw [show π₂ y = z from (median_comm_outer ω z y).trans hzy]; exact hzH'
      exact hy (hHmax.eq_of_le hV𝔓 hHV ▸ hyV)
  let h : HalfSpace M := ⟨H, hUne.mono hUH, ⟨c, hcH⟩, hHconv, hHcconv⟩
  have h_sep : h.compl ∈ sepHalfSpaces {c} U := by
    simp only [mem_sepHalfSpaces_iff, separates_iff, HalfSpace.coe_compl,
      Set.singleton_subset_iff, Set.mem_compl_iff, _root_.compl_compl]; exact ⟨hcH, hUH⟩
  rw [← hsep_eq, mem_sepHalfSpaces_iff, separates_compl_iff] at h_sep; exact ⟨h, hHopen, h_sep⟩

/-- **Admissible half-space separation**: in a compact Hausdorff locally open-convex topological
median algebra, any two disjoint nonempty closed convex sets are separated by an admissible
half-space. -/
theorem exists_isAdmissible_sepHalfSpace [CompactSpace M] [T2Space M] [ContinuousMedian M]
    [LocallyOpenConvexMedian M] {C C' : Set M} (hCconv : IsConvex C) (hCclosed : IsClosed C)
    (hCne : C.Nonempty) (hC'conv : IsConvex C') (hC'closed : IsClosed C') (hC'ne : C'.Nonempty)
    (hd : Disjoint C C') :
    ∃ h : HalfSpace M, IsAdmissibleHalfSpace (h : Set M) ∧ h ∈ sepHalfSpaces C C' := by
  obtain ⟨c, hcC, hsep1⟩ :=
    exists_sepHalfSpaces_eq_singleton (hCconv.isGateConvex_of_isClosed hCne hCclosed) hC'ne
  obtain ⟨c', hc'C', hsep2⟩ := exists_sepHalfSpaces_eq_singleton
    (hC'conv.isGateConvex_of_isClosed hC'ne hC'closed) (Set.singleton_nonempty c)
  obtain ⟨O₁, O₂, hO₁o, hO₂o, hcO₁, hc'O₂, hdisjO⟩ :=
    t2_separation (fun h : c = c' ↦ Set.disjoint_left.mp hd hcC (h ▸ hc'C'))
  obtain ⟨K₁, hK₁nhd, _, _, hK₁O₁⟩ := exists_isClosed_isConvex_nhd_subset c (hO₁o.mem_nhds hcO₁)
  obtain ⟨U, hUo, hcU, hUK₁, hUc⟩ := LocallyOpenConvexMedian.open_nhd_basis_convex c K₁ hK₁nhd
  obtain ⟨K₂, hK₂nhd, hK₂closed, hK₂conv, hK₂O₂⟩ :=
    exists_isClosed_isConvex_nhd_subset c' (hO₂o.mem_nhds hc'O₂)
  obtain ⟨V, hVK₂, hVo, hc'V⟩ := mem_nhds_iff.mp hK₂nhd
  obtain ⟨h, hopen, hsepUK₂⟩ := exists_isOpen_sepHalfSpace hUc hUo ⟨c, hcU⟩
    hK₂conv hK₂closed ⟨c', mem_of_mem_nhds hK₂nhd⟩ (hdisjO.mono (hUK₁.trans hK₁O₁) hK₂O₂)
  have hsep_pt : h ∈ sepHalfSpaces {c} {c'} := ⟨Set.singleton_subset_iff.mpr (hsepUK₂.1 hcU),
    Set.singleton_subset_iff.mpr (hsepUK₂.2 (mem_of_mem_nhds hK₂nhd))⟩
  have hsepCC' : h ∈ sepHalfSpaces C C' := by
    rw [hsep1]; have hcomp : h.compl ∈ sepHalfSpaces {c'} {c} := separates_compl_iff.mpr hsep_pt
    rw [← hsep2] at hcomp; exact separates_compl_iff.mp hcomp
  exact ⟨h, ⟨h.isHalfSpace, hopen, ⟨c', interior_maximal (hVK₂.trans hsepUK₂.2) hVo hc'V⟩⟩,
    hsepCC'⟩

end CubeAndSeparation

section CubeCharacterization

/-- **Cube characterization**: a nonempty compact topological median algebra is continuously
isomorphic to a Boolean cube `I → Bool` iff its clopen walls are separating and pairwise
transverse. -/
theorem exists_continuousMedianEquiv_cube_iff.{u} {M : Type u} [MedianAlgebra M]
    [TopologicalSpace M] [Nonempty M] [CompactSpace M] :
    (∃ I : Type u, Nonempty (ContinuousMedianEquiv M (I → Bool))) ↔
      IsSeparatingWalls (clopenWalls M) ∧ (clopenWalls M).Pairwise AreTransverseWalls := by
  constructor
  · rintro ⟨I, ⟨e⟩⟩; refine ⟨?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_⟩
    · rw [isSeparatingWalls_iff_exists_halfSpace]; intro x y hxy
      obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h ↦ hxy (e.injective h)
      have hcoord := isClopen_coord_pi_bool i (e x i)
      let h' : HalfSpace M := ⟨e ⁻¹' {f : I → Bool | f i = e x i},
        hcoord.1.preimage_of_surjective (f := e.toMedianEquiv.toMedianHom) e.surjective⟩
      exact ⟨h', ⟨h', rfl, hcoord.2.preimage e.continuous⟩, rfl, fun hy ↦ hi hy.symm⟩
    · obtain ⟨h₁, rfl, hcl₁⟩ := hw₁; obtain ⟨h₂, rfl, hcl₂⟩ := hw₂
      let h₁' : HalfSpace (I → Bool) := ⟨e.symm ⁻¹' (h₁ : Set M),
        h₁.isHalfSpace.preimage_of_surjective (f := e.symm.toMedianEquiv.toMedianHom)
          e.symm.surjective⟩
      let h₂' : HalfSpace (I → Bool) := ⟨e.symm ⁻¹' (h₂ : Set M),
        h₂.isHalfSpace.preimage_of_surjective (f := e.symm.toMedianEquiv.toMedianHom)
          e.symm.surjective⟩
      have hw_ne : h₁'.toWall ≠ h₂'.toWall := fun heq ↦ hne <| by
        rw [Wall.mk_eq_mk_iff] at heq ⊢
        rcases heq with h | h
        · left; ext x; have hx := Set.ext_iff.mp (congrArg SetLike.coe h) (e x)
          change e.symm (e x) ∈ (h₁ : Set M) ↔ e.symm (e x) ∈ (h₂ : Set M) at hx; simpa using hx
        · right; ext x; have hx := Set.ext_iff.mp (congrArg SetLike.coe h) (e x)
          change e.symm (e x) ∈ (h₁ : Set M) ↔ e.symm (e x) ∉ (h₂ : Set M) at hx; simpa using hx
      obtain ⟨⟨f₁₁, hf₁₁⟩, ⟨f₁₀, hf₁₀⟩, ⟨f₀₁, hf₀₁⟩, ⟨f₀₀, hf₀₀⟩⟩ :=
        areTransverseWalls_iff.mp (areTransverseWalls_clopenWalls_pi_bool
          ⟨h₁', rfl, hcl₁.preimage e.continuous_symm⟩ ⟨h₂', rfl, hcl₂.preimage e.continuous_symm⟩
          hw_ne)
      exact areTransverseWalls_iff.mpr
        ⟨⟨e.symm f₁₁, hf₁₁⟩, ⟨e.symm f₁₀, hf₁₀⟩, ⟨e.symm f₀₁, hf₀₁⟩, ⟨e.symm f₀₀, hf₀₀⟩⟩
  · rintro ⟨hsep, hpw⟩
    exact ⟨clopenWalls M,
      continuousMedianEquiv_wall_of_separating_transverse Set.Subset.rfl hsep hpw⟩

/-- Second-countable refinement of the cube characterization: if `M` is also second countable,
then `M` is continuously isomorphic to a countable Boolean cube `I → Bool` iff its clopen walls
are separating and pairwise transverse. -/
theorem exists_countable_continuousMedianEquiv_cube_iff.{u} {M : Type u} [MedianAlgebra M]
    [TopologicalSpace M] [Nonempty M] [CompactSpace M] [SecondCountableTopology M] :
    (∃ I : Type u, Countable I ∧ Nonempty (ContinuousMedianEquiv M (I → Bool))) ↔
      IsSeparatingWalls (clopenWalls M) ∧ (clopenWalls M).Pairwise AreTransverseWalls := by
  constructor
  · rintro ⟨I, _, h⟩; exact exists_continuousMedianEquiv_cube_iff.mp ⟨I, h⟩
  · intro h; have : Countable (clopenWalls M) := countable_clopenWalls
    exact ⟨clopenWalls M, inferInstance,
      continuousMedianEquiv_wall_of_separating_transverse Set.Subset.rfl h.1 h.2⟩

end CubeCharacterization

end MedianAlgebra

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive nontrivial witness: the Cantor cube `ℕ → Bool` is a sclocc median algebra. -/
theorem isSclocc_nat_bool : MedianAlgebra.IsSclocc (ℕ → Bool) := MedianAlgebra.isSclocc_pi_bool ℕ

/-- Positive nontrivial witness: median intervals in `ℕ → Bool` are closed. -/
theorem isClosed_interval_natBool :
    IsClosed (MedianAlgebra.interval (fun _ : ℕ ↦ false) (fun n ↦ decide (n % 2 = 0))) :=
  MedianAlgebra.isClosed_interval _ _

/-- Positive nontrivial witness: `{f : Fin 2 → Bool | f 0 = false}` is a clopen half-space in
`Fin 2 → Bool`. -/
theorem isClopenHalfSpace_subcube_finTwoBool :
    MedianAlgebra.IsClopenHalfSpace {f : Fin 2 → Bool | f 0 = false} :=
  ⟨MedianAlgebra.isHalfSpace_coord (0 : Fin 2) false,
    (isClopen_discrete {false}).preimage (continuous_apply 0)⟩

/-- Positive nontrivial witness: the unit interval `[0, 1]` with `DistribLattice.toMedianAlgebra`
is a connected sclocc median algebra. -/
theorem isSclocc_unitInterval :
    @MedianAlgebra.IsSclocc unitInterval DistribLattice.toMedianAlgebra _ :=
  let _ := @DistribLattice.toMedianAlgebra unitInterval _
  ⟨MedianAlgebra.continuousMedian_of_orderTopology unitInterval,
    MedianAlgebra.locallyOpenConvexMedian_of_orderTopology unitInterval,
    inferInstance, inferInstance, inferInstance⟩

/-- Separating witness on `unitInterval`: `{x : unitInterval | (x : ℝ) < 1 / 2}` is an admissible
open half-space that is not clopen. -/
theorem exists_isAdmissible_not_isClopen_halfSpace_unitInterval :
    let _ := @DistribLattice.toMedianAlgebra unitInterval _
    ∃ h : MedianAlgebra.HalfSpace unitInterval,
      MedianAlgebra.IsAdmissibleHalfSpace (h : Set unitInterval) ∧
      ¬ IsClopen (h : Set unitInterval) := by
  let _ := @DistribLattice.toMedianAlgebra unitInterval _
  let S : Set unitInterval := {x : unitInterval | (x : ℝ) < 1 / 2}
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  have hcne : Sᶜ.Nonempty := ⟨1, by simp [S]; norm_num⟩
  let h : MedianAlgebra.HalfSpace unitInterval := ⟨S, hne, hcne,
    MedianAlgebra.ordConnected_isConvex
      ⟨fun _ _ _ hy _ hz ↦ lt_of_le_of_lt (Subtype.coe_le_coe.mpr hz.2) hy⟩,
    MedianAlgebra.ordConnected_isConvex
      ⟨fun _ hx _ _ _ hz ↦ not_lt.mpr (le_trans (not_lt.mp hx) (Subtype.coe_le_coe.mpr hz.1))⟩⟩
  refine ⟨h, ⟨h.isHalfSpace, isOpen_lt continuous_subtype_val continuous_const,
    ⟨1, interior_maximal (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
      (isOpen_lt continuous_const continuous_subtype_val) (by norm_num)⟩⟩, fun hcl ↦ ?_⟩
  rcases isClopen_iff.mp hcl with h0 | h1
  · exact hne.ne_empty h0
  · exact hcne.ne_empty (by change (h : Set unitInterval)ᶜ = ∅; rw [h1, Set.compl_univ])

/-- Negative witness: `ℕ` with the discrete topology and `DistribLattice.toMedianAlgebra` is
locally open-convex, Hausdorff, and second countable, yet fails `IsSclocc` because it is not
compact. -/
theorem not_isSclocc_nat : ¬ @MedianAlgebra.IsSclocc ℕ DistribLattice.toMedianAlgebra _ := fun h ↦
  Set.infinite_univ (α := ℕ) ((@isCompact_univ ℕ _ h.2.2.1).finite_of_discrete)

/-- Negative nontrivial witness: `ℕ → Bool` admits a half-space that is not clopen. -/
theorem exists_not_isClopen_halfSpace_nat_bool :
    ∃ h : MedianAlgebra.HalfSpace (ℕ → Bool), ¬ IsClopen (h : Set (ℕ → Bool)) := by
  let A : Set (ℕ → Bool) := {f : ℕ → Bool | ∃ N, ∀ n ≥ N, f n = false}
  let B : Set (ℕ → Bool) := {f : ℕ → Bool | ∃ N, ∀ n ≥ N, f n = true}
  have hconv (b : Bool) : MedianAlgebra.IsConvex {f : ℕ → Bool | ∃ N, ∀ n ≥ N, f n = b} := by
    rintro f ⟨Nf, hf⟩ g ⟨Ng, hg⟩ u hu; refine ⟨max Nf Ng, fun n hn ↦ ?_⟩
    have hun := congrFun (MedianAlgebra.mem_interval_iff.mp hu) n
    rw [Pi.median_apply, hf n (le_trans (le_max_left _ _) hn),
      hg n (le_trans (le_max_right _ _) hn), MedianAlgebra.median_self_left] at hun; exact hun.symm
  obtain ⟨h, hsep⟩ := MedianAlgebra.nonempty_sepHalfSpaces_of_disjoint (hconv false) (hconv true)
    ⟨fun _ ↦ false, 0, fun _ _ ↦ rfl⟩ ⟨fun _ ↦ true, 0, fun _ _ ↦ rfl⟩
    (Set.disjoint_left.mpr fun _ ⟨_, hf⟩ ⟨_, hg⟩ ↦ Bool.false_ne_true
      ((hf _ (le_max_left _ _)).symm.trans (hg _ (le_max_right _ _))))
  refine ⟨h, fun hcl ↦ ?_⟩
  obtain ⟨⟨i, b⟩, hi, -⟩ := (MedianAlgebra.isClopen_halfSpace_pi_bool_iff _).mp ⟨h.isHalfSpace, hcl⟩
  let f₀ : ℕ → Bool := Function.update (fun _ ↦ false) i (!b)
  have hf₀h : f₀ ∈ (h : Set (ℕ → Bool)) :=
    hsep.1 ⟨i + 1, fun n hn ↦ by simp [f₀, show n ≠ i by omega]⟩
  rw [hi, Set.mem_ofPred_eq] at hf₀h; simp [f₀] at hf₀h

end Witnesses

end PaperLib

end
