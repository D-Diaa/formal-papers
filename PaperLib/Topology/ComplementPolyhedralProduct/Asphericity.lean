module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.ToricTopology.MomentAngle
public import PaperLib.Topology.ComplementPolyhedralProduct.Basic
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

import PaperLib.AlgebraicTopology.Homotopy.EilenbergMacLane.OpenCoverGluing
import PaperLib.Topology.CWComplex.LocalConnectivity
import PaperLib.Topology.TopologicalSpace.ComplementPolyhedralProduct.DiscreteCone
import PaperLib.Topology.TopologicalSpace.ComplementPolyhedralProduct.FlagAsphericity
import PaperLib.Topology.ComplementPolyhedralProduct.Functoriality
import PaperLib.Topology.TopologicalSpace.ComplementPolyhedralProduct.UniversalCoverPair
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Topology.CWComplex.Classical.Disk
import TauCeti.Topology.CWComplex.Classical.Image
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.TotallyDisconnected

/-!
# Asphericity of Polyhedral Products and Aspherical CW Pairs

For a family of topological pairs $(X_i, B_i)_{i \in \iota}$ and an abstract simplicial complex
$K$ on $\iota$, this module formalizes aspherical pairs (`TopologicalSpace.IsAsphericalPair`),
coordinate-retraction necessity of factor asphericity, concrete positive and negative pair
witnesses on $([-1, 1], \{-1, 1\})$, $([-1, 1], [-1, 1])$, and $(\mathbb{D}^2, \mathbb{S}^1)$,
and Davis's flag-asphericity characterization for polyhedral products over finite families of CW
pairs (M. W. Davis, *Right-angularity, flag complexes, asphericity*, Geom. Dedicata 159 (2012),
239--262; V. M. Buchstaber and T. E. Panov, *Toric Topology*, Math. Surveys Monogr. 204, Amer.
Math. Soc., 2015), completely under standard Lean axioms.

## Main declarations

- `TopologicalSpace.IsAsphericalPair`: predicate that $X$ is path-connected and aspherical, every
  path component of $B \subseteq X$ has trivial $\pi_{n+2}(B, b)$, and $B \hookrightarrow X$
  injects on $\pi_1$ at all basepoints $b \in B$.
- `TopologicalSpace.isAspherical_factor_of_isAspherical_polyhedralProduct`: coordinate-retract
  necessity of factor asphericity under standard Lean axioms.
- `TopologicalSpace.isAsphericalPair_unitIntervalBoundary`,
  `TopologicalSpace.cwComplexUnitIntervalBoundary`,
  `TopologicalSpace.relCWComplexUnitIntervalBoundary`,
  `TopologicalSpace.not_exists_homotopyEquiv_unitIntervalBoundary`: $([-1, 1], \{-1, 1\})$ is a
  nontrivial aspherical CW pair under standard Lean axioms.
- `TopologicalSpace.isAsphericalPair_univ_of_isAspherical`,
  `TopologicalSpace.exists_not_isFlag_isAspherical_polyhedralProduct_of_homotopyEquiv`:
  sharpness of non-homotopy-equivalence on $\partial \Delta^2$ over $\mathrm{Fin}\,3$ under
  standard Lean axioms.
- `TopologicalSpace.not_isAsphericalPair_unitComplexCircle`,
  `TopologicalSpace.isAspherical_polyhedralProduct_unitComplexCircle_top_fin_one`:
  $(\mathbb{D}^2, \mathbb{S}^1)$ is not an aspherical pair, yet over the cone $\top$ on
  $\mathrm{Fin}\,1$ its polyhedral product is aspherical under standard Lean axioms.
- `TopologicalSpace.davis_isAspherical_polyhedralProduct`,
  `TopologicalSpace.davis_isFlag_of_isAspherical_polyhedralProduct`,
  `TopologicalSpace.davis_isAspherical_polyhedralProduct_iff_isFlag`,
  `TopologicalSpace.davis_forall_isAspherical_polyhedralProduct_iff_isFlag`,
  `TopologicalSpace.isAspherical_realMomentAngleComplex_iff_isFlag`: Davis's sufficiency,
  necessity, and flag-asphericity equivalence theorems proved under standard Lean axioms.

## References

- M. W. Davis, *Right-angularity, flag complexes, asphericity*, Geom. Dedicata 159 (2012),
  239--262.
- V. M. Buchstaber and T. E. Panov, *Toric Topology*, Math. Surveys Monogr. 204, Amer. Math. Soc.,
  2015.
-/

public section

universe u v

open scoped Topology Topology.Homotopy ContinuousMap

namespace TopologicalSpace

open PaperLib.TopologicalSpace

/-! ### Aspherical pairs and homotopy-group criteria -/

section AsphericalPair

/-- A subspace $B \subseteq X$ forms an *aspherical pair* $(X, B)$ if $X$ is path-connected and
aspherical at every basepoint, every path component of $B$ has trivial higher homotopy groups
$\pi_{n+2}(B, b)$ for all $b \in B$ and $n \in \mathbb{N}$, and the subspace inclusion
$B \hookrightarrow X$ induces an injective map $\pi_1(B, b) \to \pi_1(X, b)$ at every basepoint
$b \in B$. -/
def IsAsphericalPair {X : Type u} [TopologicalSpace X] (B : Set X) : Prop :=
  PathConnectedSpace X ∧
    (∀ x : X, TauCeti.IsAspherical X x) ∧
    (∀ (b : B) (n : ℕ), Subsingleton (π_ (n + 2) B b)) ∧
    (∀ b : B, Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 B b → π_ 1 X b.1))

/-- Definitional unfolding of `TopologicalSpace.IsAsphericalPair`. -/
lemma isAsphericalPair_def {X : Type u} [TopologicalSpace X] (B : Set X) :
    IsAsphericalPair B =
      (PathConnectedSpace X ∧ (∀ x : X, TauCeti.IsAspherical X x) ∧
        (∀ (b : B) (n : ℕ), Subsingleton (π_ (n + 2) B b)) ∧
        (∀ b : B, Function.Injective
          (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
            π_ 1 B b → π_ 1 X b.1))) := by rfl

@[simp, grind =] theorem isAsphericalPair_iff {X : Type u} [TopologicalSpace X] {B : Set X} :
    IsAsphericalPair B ↔
      PathConnectedSpace X ∧ (∀ x : X, TauCeti.IsAspherical X x) ∧
        (∀ (b : B) (n : ℕ), Subsingleton (π_ (n + 2) B b)) ∧
        (∀ b : B, Function.Injective
          (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
            π_ 1 B b → π_ 1 X b.1)) := by rfl

/-- An aspherical pair $(X, B)$ has a path-connected ambient space $X$. -/
theorem IsAsphericalPair.pathConnectedSpace {X : Type u} [TopologicalSpace X] {B : Set X}
    (h : IsAsphericalPair B) : PathConnectedSpace X := by exact h.1

/-- Every point of the ambient space $X$ of an aspherical pair $(X, B)$ is aspherical. -/
theorem IsAsphericalPair.isAspherical {X : Type u} [TopologicalSpace X] {B : Set X}
    (h : IsAsphericalPair B) (x : X) : TauCeti.IsAspherical X x := by exact h.2.1 x

/-- Every basepoint $b \in B$ of an aspherical pair $(X, B)$ has trivial $\pi_{n+2}(B, b)$. -/
theorem IsAsphericalPair.subsingleton_homotopyGroup {X : Type u} [TopologicalSpace X] {B : Set X}
    (h : IsAsphericalPair B) (b : B) (n : ℕ) : Subsingleton (π_ (n + 2) B b) := by
  exact h.2.2.1 b n

/-- In an aspherical pair $(X, B)$, $B \hookrightarrow X$ injects on $\pi_1$ at all $b \in B$. -/
theorem IsAsphericalPair.injective_homotopyGroup_map {X : Type u} [TopologicalSpace X] {B : Set X}
    (h : IsAsphericalPair B) (b : B) :
    Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 B b → π_ 1 X b.1) := by exact h.2.2.2 b

/-- Whenever $\pi_1(B, b)$ is a subsingleton, $\pi_1(B, b) \to \pi_1(X, b)$ is injective. -/
theorem injective_homotopyGroup_map_subtype_of_subsingleton {X : Type u} [TopologicalSpace X]
    {B : Set X} {b : B} [Subsingleton (π_ 1 B b)] :
    Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 B b → π_ 1 X b.1) := fun _ _ _ ↦ Subsingleton.elim _ _

/-- When $\pi_1(X, b)$ is a subsingleton, the inclusion-induced map $\pi_1(B, b) \to \pi_1(X, b)$
is injective if and only if $\pi_1(B, b)$ is a subsingleton. -/
theorem injective_homotopyGroup_map_subtype_iff_subsingleton {X : Type u} [TopologicalSpace X]
    {B : Set X} {b : B} [Subsingleton (π_ 1 X b.1)] :
    Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 B b → π_ 1 X b.1) ↔ Subsingleton (π_ 1 B b) :=
  ⟨fun hinj ↦ hinj.subsingleton, fun _ ↦ injective_homotopyGroup_map_subtype_of_subsingleton⟩

/-- Any totally disconnected subspace $B \subseteq X$ of a path-connected aspherical space $X$
forms an aspherical pair $(X, B)$. -/
theorem isAsphericalPair_of_totallyDisconnectedSpace {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (hX : ∀ x : X, TauCeti.IsAspherical X x) (B : Set X)
    [TotallyDisconnectedSpace B] : IsAsphericalPair B := by
  exact ⟨inferInstance, hX, fun _ _ ↦ inferInstance,
    fun _ ↦ injective_homotopyGroup_map_subtype_of_subsingleton⟩

/-- Any discrete subspace $B \subseteq X$ of a path-connected aspherical space $X$ forms an
aspherical pair $(X, B)$. -/
theorem isAsphericalPair_of_discreteTopology {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (hX : ∀ x : X, TauCeti.IsAspherical X x) (B : Set X)
    [DiscreteTopology B] : IsAsphericalPair B :=
  isAsphericalPair_of_totallyDisconnectedSpace hX B

/-- For any path-connected aspherical space $X$, the improper pair $(X, X)$ (`B = Set.univ`) is an
aspherical pair. -/
theorem isAsphericalPair_univ_of_isAspherical {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (hX : ∀ x : X, TauCeti.IsAspherical X x) :
    IsAsphericalPair (Set.univ : Set X) := by
  refine ⟨inferInstance, hX, fun b n ↦ ?_, fun b ↦ ?_⟩
  · have := (hX (Homeomorph.Set.univ X b)).subsingleton_homotopyGroup n
    exact
      (HomotopyGroup.homeomorphEquiv (N := Fin (n + 2)) (Homeomorph.Set.univ X) b).subsingleton
  · exact (HomotopyGroup.homeomorphEquiv (N := Fin 1) (Homeomorph.Set.univ X) b).injective

end AsphericalPair

/-! ### Necessity of factor asphericity via coordinate retractions -/

section FactorNecessity

/-- When every subset $B_i \subseteq X_i$ is nonempty, the polyhedral product over `K.faceIdeal`
is nonempty for any abstract simplicial complex $K$. -/
theorem nonempty_polyhedralProduct_faceIdeal {ι : Type*} {X : ι → Type*} {B : ∀ i, Set (X i)}
    (K : AbstractSimplicialComplex ι) (hB : ∀ i, (B i).Nonempty) :
    Nonempty (polyhedralProduct B K.faceIdeal) := by
  refine ⟨⟨fun i ↦ (hB i).some, mem_polyhedralProduct_iff.mpr ?_⟩⟩
  have hsupp : polyhedralSupport B (fun i ↦ (hB i).some) = (∅ : Finset ι) := by
    ext i; simp [(hB i).some_mem]
  rw [hsupp]
  exact AbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (Or.inl rfl)

/-- If the polyhedral product `polyhedralProduct B K.faceIdeal` over an abstract simplicial
complex $K$ is aspherical and every $B_j$ is nonempty, then every path-connected coordinate space
$X_i$ is aspherical. -/
theorem isAspherical_factor_of_isAspherical_polyhedralProduct
    {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {B : ∀ i, Set (X i)}
    (K : AbstractSimplicialComplex ι) (hB : ∀ j, (B j).Nonempty)
    (i : ι) [PathConnectedSpace (X i)] {z₀ : polyhedralProduct B K.faceIdeal}
    (hasph : TauCeti.IsAspherical (polyhedralProduct B K.faceIdeal) z₀) (x : X i) :
    TauCeti.IsAspherical (X i) x := by
  classical
  let b : ∀ j, B j := fun j ↦ ⟨(hB j).some, (hB j).some_mem⟩
  have hs_mem : ∀ y : X i,
      Function.update (fun j ↦ (b j).1) i y ∈ polyhedralProduct B K.faceIdeal := fun y ↦ by
    rw [mem_polyhedralProduct_iff]
    have hsub : polyhedralSupport B (Function.update (fun j ↦ (b j).1) i y) ⊆
        (({i} : Finset ι) : Set ι) := fun j hj ↦ by
      by_contra hne
      have hji : j ≠ i := by simpa using hne
      exact hj (by simp [Function.update_of_ne hji, (b j).2])
    exact K.faceIdeal.lower hsub
      (AbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (Or.inr (K.singleton_mem i)))
  have hs_cont : Continuous (fun y : X i ↦ Function.update (fun j ↦ (b j).1) i y) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa using continuous_id'
    · simpa [Function.update_of_ne hji] using continuous_const
  let s : C(X i, polyhedralProduct B K.faceIdeal) :=
    ⟨fun y ↦ ⟨Function.update (fun j ↦ (b j).1) i y, hs_mem y⟩, hs_cont.subtype_mk hs_mem⟩
  let r : C(polyhedralProduct B K.faceIdeal, X i) :=
    ⟨fun z ↦ z.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  have hrs : r.comp s = ContinuousMap.id (X i) := by ext y; simp [r, s]
  refine TauCeti.IsAspherical.mk inferInstance fun n ↦ ?_
  have := (hasph.of_basepoint (s x)).subsingleton_homotopyGroup n
  have hinj : Function.Injective (HomotopyGroup.map (N := Fin (n + 2)) s rfl) :=
    Function.LeftInverse.injective fun a ↦
      HomotopyGroup.map_map_of_comp_eq_id r s rfl (DFunLike.congr_fun hrs x) hrs a
  exact hinj.subsingleton

end FactorNecessity

/-! ### Base case $([-1, 1], \{-1, 1\})$: nontrivial aspherical CW pair -/

section UnitIntervalPair

private lemma contractibleSpace_icc_neg_one_one : ContractibleSpace (Set.Icc (-1 : ℝ) 1) :=
  (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

private lemma isAspherical_icc_neg_one_one (x : Set.Icc (-1 : ℝ) 1) :
    TauCeti.IsAspherical (Set.Icc (-1 : ℝ) 1) x := by
  have := contractibleSpace_icc_neg_one_one
  exact TauCeti.IsAspherical.mk inferInstance fun _ ↦ inferInstance

/-- The two-point boundary `unitIntervalBoundary` $\{-1, 1\} \subseteq [-1, 1]$ carries the
discrete topology. -/
instance discreteTopology_unitIntervalBoundary : DiscreteTopology unitIntervalBoundary := by
  have hfin : unitIntervalBoundary.Finite := by
    have heq : unitIntervalBoundary =
        ({⟨-1, by norm_num⟩, ⟨1, by norm_num⟩} : Set (Set.Icc (-1 : ℝ) 1)) := by
      ext x; simp [mem_unitIntervalBoundary_iff, Subtype.ext_iff]
    exact heq ▸ (Set.finite_singleton _).insert _
  have : Finite unitIntervalBoundary := hfin.to_subtype
  exact discreteTopology_iff_forall_isOpen.mpr fun s ↦ isClosed_compl_iff.mp sᶜ.toFinite.isClosed

/-- The real moment-angle coordinate pair $([-1, 1], \{-1, 1\})$ is an aspherical pair. -/
theorem isAsphericalPair_unitIntervalBoundary : IsAsphericalPair unitIntervalBoundary := by
  have := contractibleSpace_icc_neg_one_one
  exact isAsphericalPair_of_discreteTopology isAspherical_icc_neg_one_one unitIntervalBoundary

/-- Classical CW structure on `unitIntervalBoundary` $\{-1, 1\} \subseteq [-1, 1]$ as a closed
discrete subspace. -/
@[instance_reducible]
noncomputable def cwComplexUnitIntervalBoundary : Topology.CWComplex unitIntervalBoundary :=
  Topology.CWComplex.OfDiscreteClosed
    (isDiscrete_iff_discreteTopology.mpr inferInstance) isClosed_unitIntervalBoundary

private lemma closedBall_fin_one_mem_icc (x : Metric.closedBall (0 : Fin 1 → ℝ) 1) :
    x.1 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx : ‖x.1 0‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp x.2) 0
  exact abs_le.mp (Real.norm_eq_abs _ ▸ hx)

private noncomputable def diskOneHomeomorphIcc : TopCat.disk.{0} 1 ≃ₜ Set.Icc (-1 : ℝ) 1 :=
  (TauCeti.diskHomeomorphClosedBall 1).trans
    { toFun := fun x ↦ ⟨x.1 0, closedBall_fin_one_mem_icc x⟩
      invFun := fun y ↦ ⟨fun _ ↦ y.1, by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro _; rw [Real.norm_eq_abs]; exact abs_le.mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun y ↦ Subtype.ext rfl
      continuous_toFun :=
        ((continuous_apply 0).comp continuous_subtype_val).subtype_mk closedBall_fin_one_mem_icc
      continuous_invFun := by fun_prop }

/-- Classical relative CW structure on $[-1, 1]$ relative to its boundary $\{-1, 1\}$, transported
from `TauCeti.diskRelCWComplex 1`. -/
@[instance_reducible]
noncomputable def relCWComplexUnitIntervalBoundary :
    Topology.RelCWComplex (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) unitIntervalBoundary :=
  @Topology.IsClosedEmbedding.relCWComplex _ _ _ _ _ diskOneHomeomorphIcc.isClosedEmbedding
    Set.univ (Set.range (TopCat.diskBoundaryInclusion.{0} 1))
    (TauCeti.diskRelCWComplex.{0} 1) Set.univ unitIntervalBoundary
    (Set.image_univ.trans diskOneHomeomorphIcc.surjective.range_eq)
    (by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_unitIntervalBoundary_iff_abs_eq_one]
        have hnorm : ‖(TauCeti.diskHomeomorphClosedBall 1 z : Fin 1 → ℝ)‖ = 1 :=
          (TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff z).mpr hz
        simpa [diskOneHomeomorphIcc, Pi.norm_def] using hnorm
      · intro hy
        refine ⟨diskOneHomeomorphIcc.symm y, ?_, diskOneHomeomorphIcc.apply_symm_apply y⟩
        rw [← TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff]
        have hy' : |(y : ℝ)| = 1 := mem_unitIntervalBoundary_iff_abs_eq_one.mp hy
        simpa [diskOneHomeomorphIcc, Pi.norm_def] using hy')

/-- No homotopy equivalence exists between `unitIntervalBoundary` $\{-1, 1\}$ and $[-1, 1]$; in
particular, the inclusion `unitIntervalBoundary ↪ [-1, 1]` is not a homotopy equivalence. -/
theorem not_exists_homotopyEquiv_unitIntervalBoundary :
    ¬ ∃ e : ContinuousMap.HomotopyEquiv unitIntervalBoundary (Set.Icc (-1 : ℝ) 1),
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩ := by
  rintro ⟨e, _⟩
  have := contractibleSpace_icc_neg_one_one
  have hpc : PathConnectedSpace unitIntervalBoundary := e.symm.pathConnectedSpace
  let b₀ : unitIntervalBoundary := ⟨⟨-1, by norm_num⟩, Or.inl rfl⟩
  let b₁ : unitIntervalBoundary := ⟨⟨1, by norm_num⟩, Or.inr rfl⟩
  obtain ⟨γ⟩ := hpc.joined b₀ b₁
  have heq : b₀ = b₁ :=
    (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩
  have hval : (-1 : ℝ) = 1 := congrArg (fun u : unitIntervalBoundary ↦ (u.1 : ℝ)) heq
  norm_num at hval

end UnitIntervalPair

/-! ### Sharpness witnesses under standard Lean axioms -/

section SharpnessWitnesses

/-- The improper pair $([-1, 1], [-1, 1])$ (`B = Set.univ`) is an aspherical pair. -/
theorem isAsphericalPair_univ_icc :
    IsAsphericalPair (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) := by
  have := contractibleSpace_icc_neg_one_one
  exact isAsphericalPair_univ_of_isAspherical isAspherical_icc_neg_one_one

/-- For any abstract simplicial complex $K$ on $\iota$, the polyhedral product of the improper
pairs $(X_i, X_i)$ (`B_i = Set.univ`) is canonically homeomorphic to $\prod_{i \in \iota} X_i$. -/
def polyhedralProductUnivHomeomorph {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    (K : AbstractSimplicialComplex ι) :
    polyhedralProduct (fun i ↦ (Set.univ : Set (X i))) K.faceIdeal ≃ₜ (∀ i, X i) :=
  have hne : K.faceIdeal ≠ ⊥ := fun hbot ↦ by
    have hemp : ((∅ : Finset ι) : Set ι) ∈ K.faceIdeal :=
      AbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (Or.inl rfl)
    rw [hbot] at hemp; exact hemp
  (Homeomorph.setCongr (polyhedralProduct_univ_pair X hne)).trans (Homeomorph.Set.univ (∀ i, X i))

/-- Over any index type $\iota$ and any abstract simplicial complex $K$ on $\iota$, the polyhedral
product of $([-1, 1], [-1, 1])$ over `K.faceIdeal` is aspherical at every basepoint. -/
theorem isAspherical_polyhedralProduct_univ_icc {ι : Type*} (K : AbstractSimplicialComplex ι)
    (z₀ : polyhedralProduct (fun _ : ι ↦ (Set.univ : Set (Set.Icc (-1 : ℝ) 1))) K.faceIdeal) :
    TauCeti.IsAspherical
      (polyhedralProduct (fun _ : ι ↦ (Set.univ : Set (Set.Icc (-1 : ℝ) 1))) K.faceIdeal) z₀ := by
  let e := polyhedralProductUnivHomeomorph (fun _ : ι ↦ Set.Icc (-1 : ℝ) 1) K
  have hpi : TauCeti.IsAspherical (ι → Set.Icc (-1 : ℝ) 1) (e z₀) :=
    TauCeti.IsAspherical.pi fun _ ↦ isAspherical_icc_neg_one_one _
  have hpc := @Homeomorph.pathConnectedSpace _ _ _ _ hpi.pathConnectedSpace e.symm
  refine TauCeti.IsAspherical.mk hpc fun n ↦ ?_
  have := hpi.subsingleton_homotopyGroup n
  exact (HomotopyGroup.homeomorphEquiv (N := Fin (n + 2)) e z₀).subsingleton

/-- Sharpness of the non-homotopy-equivalence hypothesis in flag necessity: on $\mathrm{Fin}\,3$,
there exists a non-flag simplicial complex ($\partial \Delta^2$) whose polyhedral product over the
aspherical pairs $([-1, 1], [-1, 1])$ is nonempty and aspherical at every basepoint. -/
theorem exists_not_isFlag_isAspherical_polyhedralProduct_of_homotopyEquiv :
    ∃ K : AbstractSimplicialComplex (Fin 3), ¬ K.IsFlag ∧
      Nonempty
        (polyhedralProduct (fun _ : Fin 3 ↦ (Set.univ : Set (Set.Icc (-1 : ℝ) 1))) K.faceIdeal) ∧
      ∀ z₀ :
        polyhedralProduct (fun _ : Fin 3 ↦ (Set.univ : Set (Set.Icc (-1 : ℝ) 1))) K.faceIdeal,
        TauCeti.IsAspherical
          (polyhedralProduct (fun _ : Fin 3 ↦ (Set.univ : Set (Set.Icc (-1 : ℝ) 1))) K.faceIdeal)
          z₀ :=
  ⟨AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3),
    AbstractSimplicialComplex.not_isFlag_simplexBoundaryUniv_fin_three,
    nonempty_polyhedralProduct_faceIdeal _ fun _ ↦ ⟨⟨0, by norm_num⟩, Set.mem_univ _⟩,
    isAspherical_polyhedralProduct_univ_icc _⟩

/-- Canonical homeomorphism between `unitComplexCircle` $\{z \in \mathbb{D}^2 \mid \|z\| = 1\}$
and `Circle`. -/
def unitComplexCircleHomeomorphCircle : unitComplexCircle ≃ₜ Circle where
  toFun z := ⟨z.1.1, mem_sphere_zero_iff_norm.mpr z.2⟩
  invFun u := ⟨⟨u.1, Metric.sphere_subset_closedBall u.2⟩, mem_sphere_zero_iff_norm.mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma contractibleSpace_unitComplexDisk : ContractibleSpace unitComplexDisk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The complex moment-angle coordinate pair $(\mathbb{D}^2, \mathbb{S}^1)$ is *not* an aspherical
pair, because $\pi_1(\mathbb{S}^1) \cong \mathbb{Z}$ is nontrivial while $\mathbb{D}^2$ is
contractible. -/
theorem not_isAsphericalPair_unitComplexCircle : ¬ IsAsphericalPair unitComplexCircle := by
  intro hpair
  have := contractibleSpace_unitComplexDisk
  let b₀ : unitComplexCircle := unitComplexCircleHomeomorphCircle.symm 1
  have hsub : Subsingleton (π_ 1 unitComplexCircle b₀) :=
    injective_homotopyGroup_map_subtype_iff_subsingleton.mp (hpair.injective_homotopyGroup_map b₀)
  have hnontriv_circle : Nontrivial (π_ 1 Circle (1 : Circle)) :=
    HomotopyGroup.pi1EquivFundamentalGroup.nontrivial_congr.mpr
      (Circle.nontrivial_fundamentalGroup 1)
  have hnontriv_b₀ : Nontrivial (π_ 1 unitComplexCircle b₀) :=
    (HomotopyGroup.homeomorphEquiv (N := Fin 1) unitComplexCircleHomeomorphCircle.symm
      (1 : Circle)).symm.nontrivial_congr.mpr hnontriv_circle
  exact not_subsingleton_iff_nontrivial.mpr hnontriv_b₀ hsub

/-- Sharpness of cone-freeness for converse pair asphericity: over the single-vertex cone complex
$\top : \mathrm{AbstractSimplicialComplex}\,(\mathrm{Fin}\,1)$, the polyhedral product of the
non-aspherical pair $(\mathbb{D}^2, \mathbb{S}^1)$ is aspherical at every basepoint. -/
theorem isAspherical_polyhedralProduct_unitComplexCircle_top_fin_one
    (z₀ : polyhedralProduct (fun _ : Fin 1 ↦ unitComplexCircle)
      (⊤ : AbstractSimplicialComplex (Fin 1)).faceIdeal) :
    TauCeti.IsAspherical
      (polyhedralProduct (fun _ : Fin 1 ↦ unitComplexCircle)
        (⊤ : AbstractSimplicialComplex (Fin 1)).faceIdeal) z₀ := by
  have htop : (⊤ : AbstractSimplicialComplex (Fin 1)).faceIdeal = ⊤ :=
    LowerSet.ext (Set.eq_univ_of_forall fun _ _ hσ _ ↦
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hσ)
  let e : polyhedralProduct (fun _ : Fin 1 ↦ unitComplexCircle)
      (⊤ : AbstractSimplicialComplex (Fin 1)).faceIdeal ≃ₜ unitComplexDisk :=
    ((Homeomorph.setCongr (by rw [htop, polyhedralProduct_top])).trans
      (Homeomorph.Set.univ (Fin 1 → unitComplexDisk))).trans
      (Homeomorph.funUnique (Fin 1) unitComplexDisk)
  have := contractibleSpace_unitComplexDisk
  have hd : TauCeti.IsAspherical unitComplexDisk (e z₀) :=
    TauCeti.IsAspherical.mk inferInstance fun _ ↦ inferInstance
  have hpc := @Homeomorph.pathConnectedSpace _ _ _ _ hd.pathConnectedSpace e.symm
  refine TauCeti.IsAspherical.mk hpc fun n ↦ ?_
  have := hd.subsingleton_homotopyGroup n
  exact (HomotopyGroup.homeomorphEquiv (N := Fin (n + 2)) e z₀).subsingleton

end SharpnessWitnesses

/-! ### Davis's flag-asphericity theorem for polyhedral products of CW pairs -/

section DavisTheorem

/-- Universal-cover and discrete-cone reduction setup for a finite family of Hausdorff CW pairs
`(X i, B i)` with nonempty `B i` and aspherical pair property. -/
private lemma universalCover_polyhedralProduct_setup
    {ι : Type u} [Finite ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    {B : ∀ i, Set (X i)} [∀ i, Topology.CWComplex (B i)]
    [∀ i, Topology.RelCWComplex (Set.univ : Set (X i)) (B i)]
    (hB : ∀ i, (B i).Nonempty) (hpair : ∀ i, IsAsphericalPair (B i))
    (K : AbstractSimplicialComplex ι) (z₀ : polyhedralProduct B K.faceIdeal) :
    let x₀ : ∀ i, X i := fun i ↦ z₀.1 i
    let E : ι → Type v := fun i ↦ TauCeti.UniversalCover (x₀ i)
    let p : ∀ i, E i → X i := fun i ↦ TauCeti.UniversalCover.proj (x₀ := x₀ i)
    let Btilde : ∀ i, Set (E i) := fun i ↦ p i ⁻¹' B i
    let Λ : ι → Type v := fun i ↦ ZerothHomotopy (Btilde i)
    (∀ i, Nonempty (Λ i)) ∧
      PathConnectedSpace (polyhedralProduct Btilde K.faceIdeal) ∧
      (∃ (pZ : polyhedralProduct Btilde K.faceIdeal → polyhedralProduct B K.faceIdeal)
         (zt₀ : polyhedralProduct Btilde K.faceIdeal),
        IsCoveringMap pZ ∧ Function.Surjective pZ ∧ pZ zt₀ = z₀) ∧
      Nonempty (polyhedralProduct Btilde K.faceIdeal ≃ₕ
        polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal) := by
  let x₀ : ∀ i, X i := fun i ↦ z₀.1 i
  let E : ι → Type v := fun i ↦ TauCeti.UniversalCover (x₀ i)
  let p : ∀ i, E i → X i := fun i ↦ TauCeti.UniversalCover.proj (x₀ := x₀ i)
  let Btilde : ∀ i, Set (E i) := fun i ↦ p i ⁻¹' B i
  let Λ : ι → Type v := fun i ↦ ZerothHomotopy (Btilde i)
  have hPC_X : ∀ i, PathConnectedSpace (X i) := fun i ↦ (hpair i).pathConnectedSpace
  have hLPC : ∀ i, LocallyPathConnectedSpace (X i) := fun i ↦
    PaperLib.Topology.RelCWComplex.locallyPathConnectedSpace_univ_of_cwComplex_base (B := B i)
  have hSLSC : ∀ i, TauCeti.SemilocallySimplyConnectedSpace (X i) := fun i ↦
    PaperLib.Topology.RelCWComplex.semilocallySimplyConnectedSpace_univ_of_cwComplex_base (B := B i)
  have hp : ∀ i, IsCoveringMap (p i) := fun i ↦ TauCeti.UniversalCover.isCoveringMap (x₀ i)
  have hp_surj : ∀ i, Function.Surjective (p i) := fun i ↦
    TauCeti.UniversalCover.proj_surjective
  have hBtilde_ne : ∀ i, (Btilde i).Nonempty := fun i ↦ by
    obtain ⟨b, hb⟩ := hB i
    obtain ⟨e, he⟩ := hp_surj i b
    exact ⟨e, by change p i e ∈ B i; rw [he]; exact hb⟩
  have hPC_tilde : PathConnectedSpace (polyhedralProduct Btilde K.faceIdeal) :=
    pathConnectedSpace_polyhedralProduct hBtilde_ne K
  let P : (∀ i, E i) → (∀ i, X i) := fun e i ↦ p i (e i)
  have hP : IsCoveringMap P := PaperLib.AlgebraicTopology.isCoveringMap_piMap hp
  have hpre : P ⁻¹' polyhedralProduct B K.faceIdeal = polyhedralProduct Btilde K.faceIdeal := by
    ext e
    simp only [Set.mem_preimage, mem_polyhedralProduct_iff]
    have hsupp : polyhedralSupport B (P e) = polyhedralSupport Btilde e := by
      ext i; rfl
    rw [hsupp]
  let pZ : polyhedralProduct Btilde K.faceIdeal → polyhedralProduct B K.faceIdeal :=
    fun e ↦ ⟨P e.1, by
      have he : e.1 ∈ P ⁻¹' polyhedralProduct B K.faceIdeal := hpre.symm ▸ e.2
      exact he⟩
  have hpZ : IsCoveringMap pZ := by
    have hrest : IsCoveringMap
        (fun e : P ⁻¹' polyhedralProduct B K.faceIdeal ↦
          (⟨P e.1, e.2⟩ : polyhedralProduct B K.faceIdeal)) :=
      PaperLib.AlgebraicTopology.isCoveringMap_restrictPreimage hP (polyhedralProduct B K.faceIdeal)
    let hcongr : polyhedralProduct Btilde K.faceIdeal ≃ₜ P ⁻¹' polyhedralProduct B K.faceIdeal :=
      Homeomorph.setCongr hpre.symm
    have hcomp : pZ =
        (fun e : P ⁻¹' polyhedralProduct B K.faceIdeal ↦
          (⟨P e.1, e.2⟩ : polyhedralProduct B K.faceIdeal)) ∘ hcongr := rfl
    rw [hcomp]
    exact hrest.comp_homeomorph hcongr
  have hpZ_surj : Function.Surjective pZ := fun z ↦ by
    choose e he using fun i ↦ hp_surj i (z.1 i)
    have hPe : P e = z.1 := funext he
    have he_mem : e ∈ polyhedralProduct Btilde K.faceIdeal := by
      rw [← hpre, Set.mem_preimage, hPe]
      exact z.2
    exact ⟨⟨e, he_mem⟩, Subtype.ext hPe⟩
  obtain ⟨zt₀, hzt₀⟩ := hpZ_surj z₀
  have hpair_red := fun i ↦
    exists_pairHomotopyEquiv_universalCover_discreteCone (X := X i) (B := B i)
      (hB i) (hpair i).isAspherical (hpair i).subsingleton_homotopyGroup
      (hpair i).injective_homotopyGroup_map (x₀ i)
  have hΛ : ∀ i, Nonempty (Λ i) := fun i ↦ (hpair_red i).1
  choose f g hf hg hH_gf hH_fg using fun i ↦ (hpair_red i).2
  choose H_gf hH_gf_maps using hH_gf
  choose H_fg hH_fg_maps using hH_fg
  let hEq : polyhedralProduct Btilde K.faceIdeal ≃ₕ
      polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal :=
    polyhedralProductHomotopyEquiv K.faceIdeal f g hf hg H_gf hH_gf_maps H_fg hH_fg_maps
  exact ⟨hΛ, hPC_tilde, ⟨pZ, zt₀, hpZ, hpZ_surj, hzt₀⟩, ⟨hEq⟩⟩

/-- Sufficiency direction of Davis's asphericity theorem (M. W. Davis, *Right-angularity, flag
complexes, asphericity*, Geom. Dedicata 159 (2012), 239--262): for a finite family of Hausdorff CW
pairs $(X_i, B_i)$ with each $B_i$ nonempty and each $(X_i, B_i)$ an aspherical pair, if $K$ is a
flag simplicial complex on $\iota$, then `polyhedralProduct B K.faceIdeal` is aspherical at every
basepoint. -/
theorem davis_isAspherical_polyhedralProduct
    {ι : Type u} [Finite ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    {B : ∀ i, Set (X i)} [∀ i, Topology.CWComplex (B i)]
    [∀ i, Topology.RelCWComplex (Set.univ : Set (X i)) (B i)]
    (hB : ∀ i, (B i).Nonempty) (hpair : ∀ i, IsAsphericalPair (B i))
    {K : AbstractSimplicialComplex ι} (hK : K.IsFlag) (z₀ : polyhedralProduct B K.faceIdeal) :
    TauCeti.IsAspherical (polyhedralProduct B K.faceIdeal) z₀ := by
  obtain ⟨hΛ, hPC_tilde, ⟨pZ, zt₀, hpZ, hpZ_surj, hzt₀⟩, ⟨hEq⟩⟩ :=
    universalCover_polyhedralProduct_setup hB hpair K z₀
  have hCone_asph := isAspherical_polyhedralProduct_discreteCone_of_isFlag hK (hEq zt₀)
  have hTilde_asph : TauCeti.IsAspherical _ zt₀ := by
    refine TauCeti.IsAspherical.mk hPC_tilde fun n ↦ ?_
    have := hCone_asph.subsingleton_homotopyGroup n
    exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin (n + 2)) hEq zt₀).subsingleton
  exact hpZ.isAspherical hpZ_surj hzt₀ hTilde_asph

/-- Necessity of flagness in Davis's asphericity theorem (M. W. Davis, *Right-angularity, flag
complexes, asphericity*, Geom. Dedicata 159 (2012), 239--262): for a finite family of Hausdorff CW
pairs $(X_i, B_i)$ with each $B_i$ nonempty, each $(X_i, B_i)$ an aspherical pair, and no
inclusion $B_i \hookrightarrow X_i$ a homotopy equivalence, if `polyhedralProduct B K.faceIdeal`
is aspherical at some basepoint, then $K$ is a flag simplicial complex. -/
theorem davis_isFlag_of_isAspherical_polyhedralProduct
    {ι : Type u} [Finite ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    {B : ∀ i, Set (X i)} [∀ i, Topology.CWComplex (B i)]
    [∀ i, Topology.RelCWComplex (Set.univ : Set (X i)) (B i)]
    (hB : ∀ i, (B i).Nonempty) (hpair : ∀ i, IsAsphericalPair (B i))
    (hnontriv : ∀ i, ¬ ∃ e : ContinuousMap.HomotopyEquiv (B i) (X i),
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩)
    {K : AbstractSimplicialComplex ι} {z₀ : polyhedralProduct B K.faceIdeal}
    (hasph : TauCeti.IsAspherical (polyhedralProduct B K.faceIdeal) z₀) :
    K.IsFlag := by
  classical
  by_contra hnotFlag
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isFlag_iff,
    PreAbstractSimplicialComplex.isFlag_iff_card_le_two_of_isMinimalNonFace] at hnotFlag
  push Not at hnotFlag
  obtain ⟨S, hSmin_pre, hScard_gt⟩ := hnotFlag
  obtain ⟨hSne, hSnotK, hSprop⟩ := PreAbstractSimplicialComplex.isMinimalNonFace_iff.mp hSmin_pre
  obtain ⟨hΛ, hPC_tilde, ⟨pZ, zt₀, hpZ, _, hzt₀⟩, ⟨hEq⟩⟩ :=
    universalCover_polyhedralProduct_setup hB hpair K z₀
  let x₀ : ∀ i, X i := fun i ↦ z₀.1 i
  let Λ : ι → Type v := fun i ↦
    ZerothHomotopy (TauCeti.UniversalCover.proj (x₀ := x₀ i) ⁻¹' B i)
  have hTilde_asph : TauCeti.IsAspherical _ zt₀ := hpZ.isAspherical_totalSpace hzt₀ hasph
  let ZCone := polyhedralProduct (fun i ↦ DiscreteCone.baseSet (Λ i)) K.faceIdeal
  have hb₀_mem : ∀ i : ι, DiscreteCone.base (Classical.arbitrary (Λ i)) ∈
      DiscreteCone.baseSet (Λ i) := fun i ↦ by
    rw [DiscreteCone.baseSet_def]
    exact ⟨Classical.arbitrary (Λ i), rfl⟩
  have hPC_cone : PathConnectedSpace ZCone :=
    pathConnectedSpace_polyhedralProduct (fun i ↦ ⟨_, hb₀_mem i⟩) K
  have hCone_asph : TauCeti.IsAspherical ZCone (hEq zt₀) := by
    refine TauCeti.IsAspherical.mk hPC_cone fun n ↦ ?_
    have := hTilde_asph.subsingleton_homotopyGroup n
    exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin (n + 2)) hEq zt₀).symm.subsingleton
  have hΛ_nontriv : ∀ i : ι, Nontrivial (Λ i) := fun i ↦ by
    have : PathConnectedSpace (X i) := (hpair i).pathConnectedSpace
    exact nontrivial_zerothHomotopy_preimage_of_not_homotopyEquiv (hB i) (hpair i).isAspherical
      (hpair i).subsingleton_homotopyGroup (hpair i).injective_homotopyGroup_map (hnontriv i) (x₀ i)
  let k : ℕ := S.card
  let n : ℕ := k - 3
  have hk_eq : k = n + 3 := by omega
  have _ : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let eS : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  choose ι_i ρ_i hρι_i hι_maps hρ_maps using fun i : ι ↦
    DiscreteCone.exists_pairRetract_icc_of_nontrivial (Λ := Λ i)
  let ZCube := polyhedralProduct (fun _ : Fin k ↦ unitIntervalBoundary)
    (AbstractSimplicialComplex.simplexBoundaryUniv (Fin k)).faceIdeal
  let b₀ : ∀ i : ι, DiscreteCone (Λ i) := fun i ↦ DiscreteCone.base (Classical.arbitrary (Λ i))
  let sFun : ZCube → ∀ i : ι, DiscreteCone (Λ i) := fun y i ↦
    if hi : i ∈ S then ι_i i (y.1 (eS.symm ⟨i, hi⟩)) else b₀ i
  have hs_mem : ∀ y : ZCube, sFun y ∈ ZCone := fun y ↦ by
    rw [mem_polyhedralProduct_iff, AbstractSimplicialComplex.mem_faceIdeal_iff]
    intro τ hτne hτsub
    have hτS : τ ⊆ S := fun i hi ↦ by
      have hsupp : i ∈ polyhedralSupport (fun j ↦ DiscreteCone.baseSet (Λ j)) (sFun y) :=
        hτsub hi
      rw [mem_polyhedralSupport_iff] at hsupp
      by_contra hiS
      exact hsupp (by simp [sFun, hiS, b₀, hb₀_mem i])
    have hy_ne_univ : polyhedralSupport (fun _ : Fin k ↦ unitIntervalBoundary) y.1 ≠ Set.univ := by
      have hy := mem_polyhedralProduct_iff.mp y.2
      rw [AbstractSimplicialComplex.faceIdeal_simplexBoundaryUniv,
        mem_faceIdeal_preSimplexBoundary_iff] at hy
      exact hy
    have hτ_ne_S : τ ≠ S := by
      intro hEqS
      apply hy_ne_univ
      ext j
      simp only [Set.mem_univ, iff_true, mem_polyhedralSupport_iff]
      intro hjB
      have heSj_mem : (eS j).1 ∈ τ := hEqS ▸ (eS j).2
      have hsupp : (eS j).1 ∈ polyhedralSupport (fun i ↦ DiscreteCone.baseSet (Λ i)) (sFun y) :=
        hτsub heSj_mem
      rw [mem_polyhedralSupport_iff] at hsupp
      have hsymm : eS.symm ⟨(eS j).1, (eS j).2⟩ = j := eS.symm_apply_apply j
      have hsval : sFun y (eS j).1 = ι_i (eS j).1 (y.1 j) := by
        simp only [sFun, (eS j).2, dite_true, hsymm]
      rw [hsval] at hsupp
      exact hsupp (hι_maps (eS j).1 hjB)
    exact hSprop hτne (lt_of_le_of_ne hτS hτ_ne_S)
  have hs_cont : Continuous sFun := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ S
    · have heq : (fun y : ZCube ↦ sFun y i) =
          fun y : ZCube ↦ ι_i i (y.1 (eS.symm ⟨i, hi⟩)) := by
        ext y; simp [sFun, hi]
      rw [heq]
      exact (ι_i i).continuous.comp ((continuous_apply _).comp continuous_subtype_val)
    · have heq : (fun y : ZCube ↦ sFun y i) = fun _ ↦ b₀ i := by
        ext y; simp [sFun, hi]
      rw [heq]
      exact continuous_const
  let s : C(ZCube, ZCone) := ⟨fun y ↦ ⟨sFun y, hs_mem y⟩, hs_cont.subtype_mk hs_mem⟩
  let rFun : ZCone → Fin k → Set.Icc (-1 : ℝ) 1 := fun z j ↦ ρ_i (eS j).1 (z.1 (eS j).1)
  have hr_mem : ∀ z : ZCone, rFun z ∈ ZCube := fun z ↦ by
    rw [mem_polyhedralProduct_iff, AbstractSimplicialComplex.faceIdeal_simplexBoundaryUniv,
      mem_faceIdeal_preSimplexBoundary_iff]
    intro huniv
    have hSsub : (S : Set ι) ⊆ polyhedralSupport (fun i ↦ DiscreteCone.baseSet (Λ i)) z.1 := by
      intro i hi
      let j : Fin k := eS.symm ⟨i, hi⟩
      have hj_supp : j ∈ polyhedralSupport (fun _ : Fin k ↦ unitIntervalBoundary) (rFun z) := by
        rw [huniv]; trivial
      rw [mem_polyhedralSupport_iff] at hj_supp
      rw [mem_polyhedralSupport_iff]
      intro hzB
      have hej : (eS j).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
      exact hj_supp (hρ_maps (eS j).1 (hej.symm ▸ hzB))
    have hSK : S ∈ K :=
      (AbstractSimplicialComplex.mem_faceIdeal_iff.mp (mem_polyhedralProduct_iff.mp z.2)) hSne hSsub
    exact hSnotK hSK
  have hr_cont : Continuous rFun :=
    continuous_pi fun j ↦ (ρ_i (eS j).1).continuous.comp ((continuous_apply (eS j).1).comp
      continuous_subtype_val)
  let r : C(ZCone, ZCube) := ⟨fun z ↦ ⟨rFun z, hr_mem z⟩, hr_cont.subtype_mk hr_mem⟩
  have hrs : r.comp s = ContinuousMap.id ZCube := by
    ext y j
    change (ρ_i (eS j).1 (sFun y (eS j).1) : ℝ) = (y.1 j : ℝ)
    have hsymm : eS.symm ⟨(eS j).1, (eS j).2⟩ = j := eS.symm_apply_apply j
    have hsval : sFun y (eS j).1 = ι_i (eS j).1 (y.1 j) := by
      simp only [sFun, (eS j).2, dite_true, hsymm]
    rw [hsval]
    exact congrArg Subtype.val (DFunLike.congr_fun (hρι_i (eS j).1) (y.1 j))
  have hZCube_ne : Nonempty ZCube :=
    nonempty_polyhedralProduct_faceIdeal (B := fun _ : Fin k ↦ unitIntervalBoundary)
      (AbstractSimplicialComplex.simplexBoundaryUniv (Fin k))
      (fun _ ↦ ⟨⟨1, by norm_num⟩, Or.inr rfl⟩)
  obtain ⟨y₀⟩ := hZCube_ne
  have hsub_cone : Subsingleton (π_ (n + 2) ZCone (s y₀)) :=
    (hCone_asph.of_basepoint (s y₀)).subsingleton_homotopyGroup n
  have hinj : Function.Injective (HomotopyGroup.map (N := Fin (n + 2)) s rfl :
      π_ (n + 2) ZCube y₀ → π_ (n + 2) ZCone (s y₀)) :=
    Function.LeftInverse.injective fun a ↦
      HomotopyGroup.map_map_of_comp_eq_id r s rfl (DFunLike.congr_fun hrs y₀) hrs a
  have hsub_cube : Subsingleton (π_ (n + 2) ZCube y₀) := hinj.subsingleton
  let hSph : ZCube ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    polyhedralProductUnitIntervalBoundarySimplexBoundaryHomeomorphSphere k
  have hsub_sph :
      Subsingleton (π_ (n + 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (hSph y₀)) :=
    (HomotopyGroup.homeomorphEquiv (N := Fin (n + 2)) hSph y₀).symm.subsingleton
  have hnontriv_sph :
      Nontrivial (π_ (n + 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (hSph y₀)) :=
    TauCeti.nontrivial_homotopyGroup_sphere
      (E := EuclideanSpace ℝ (Fin k)) (n := n)
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact hk_eq) (hSph y₀)
  exact not_subsingleton_iff_nontrivial.mpr hnontriv_sph hsub_sph

/-- Davis's flag-asphericity equivalence at a basepoint: for a finite family of nontrivial
aspherical Hausdorff CW pairs $(X_i, B_i)$ with each $B_i$ nonempty, the polyhedral product
`polyhedralProduct B K.faceIdeal` is aspherical at $z_0$ if and only if $K$ is a flag complex. -/
theorem davis_isAspherical_polyhedralProduct_iff_isFlag
    {ι : Type u} [Finite ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    {B : ∀ i, Set (X i)} [∀ i, Topology.CWComplex (B i)]
    [∀ i, Topology.RelCWComplex (Set.univ : Set (X i)) (B i)]
    (hB : ∀ i, (B i).Nonempty) (hpair : ∀ i, IsAsphericalPair (B i))
    (hnontriv : ∀ i, ¬ ∃ e : ContinuousMap.HomotopyEquiv (B i) (X i),
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩)
    {K : AbstractSimplicialComplex ι} (z₀ : polyhedralProduct B K.faceIdeal) :
    TauCeti.IsAspherical (polyhedralProduct B K.faceIdeal) z₀ ↔ K.IsFlag :=
  ⟨davis_isFlag_of_isAspherical_polyhedralProduct hB hpair hnontriv,
    fun hK ↦ davis_isAspherical_polyhedralProduct hB hpair hK z₀⟩

/-- Universal-basepoint form of Davis's flag-asphericity equivalence: for a finite family of
nontrivial aspherical Hausdorff CW pairs $(X_i, B_i)$ with each $B_i$ nonempty, every basepoint of
`polyhedralProduct B K.faceIdeal` is aspherical if and only if $K$ is a flag complex. -/
theorem davis_forall_isAspherical_polyhedralProduct_iff_isFlag
    {ι : Type u} [Finite ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    {B : ∀ i, Set (X i)} [∀ i, Topology.CWComplex (B i)]
    [∀ i, Topology.RelCWComplex (Set.univ : Set (X i)) (B i)]
    (hB : ∀ i, (B i).Nonempty) (hpair : ∀ i, IsAsphericalPair (B i))
    (hnontriv : ∀ i, ¬ ∃ e : ContinuousMap.HomotopyEquiv (B i) (X i),
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩)
    {K : AbstractSimplicialComplex ι} :
    (∀ z₀ : polyhedralProduct B K.faceIdeal,
      TauCeti.IsAspherical (polyhedralProduct B K.faceIdeal) z₀) ↔ K.IsFlag := by
  obtain ⟨z₀⟩ := nonempty_polyhedralProduct_faceIdeal K hB
  exact ⟨fun hall ↦ davis_isFlag_of_isAspherical_polyhedralProduct hB hpair hnontriv (hall z₀),
    fun hK z ↦ davis_isAspherical_polyhedralProduct hB hpair hK z⟩

/-- Specialization of Davis's theorem to the real moment-angle complex
$\mathbb{R}\mathcal{Z}_K = ([-1, 1], \{-1, 1\})^K$: for a finite vertex type $\iota$ and
$K : \mathrm{AbstractSimplicialComplex}\,\iota$, `realMomentAngleComplex K.faceIdeal` is
aspherical at $z_0$ if and only if $K$ is a flag complex. -/
theorem isAspherical_realMomentAngleComplex_iff_isFlag
    {ι : Type u} [Finite ι] (K : AbstractSimplicialComplex ι)
    (z₀ : realMomentAngleComplex K.faceIdeal) :
    TauCeti.IsAspherical (realMomentAngleComplex K.faceIdeal) z₀ ↔ K.IsFlag := by
  have : Topology.CWComplex unitIntervalBoundary := cwComplexUnitIntervalBoundary
  have : Topology.RelCWComplex (Set.univ : Set (Set.Icc (-1 : ℝ) 1)) unitIntervalBoundary :=
    relCWComplexUnitIntervalBoundary
  have hB : ∀ _ : ι, unitIntervalBoundary.Nonempty := fun _ ↦ ⟨⟨1, by norm_num⟩, Or.inr rfl⟩
  exact davis_isAspherical_polyhedralProduct_iff_isFlag hB
    (fun _ ↦ isAsphericalPair_unitIntervalBoundary)
    (fun _ ↦ not_exists_homotopyEquiv_unitIntervalBoundary) z₀

end DavisTheorem

end TopologicalSpace
