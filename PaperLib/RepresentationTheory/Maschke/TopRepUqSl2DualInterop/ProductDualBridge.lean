module

public import PaperLib.RepresentationTheory.Induction.Monomial
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.QuantumGroups.UqSl2.Dual.LadderModule
public import TauCeti.RepresentationTheory.Continuous.TopRep.Products
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import TauCeti.RepresentationTheory.Induction.Artin.Corollary
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
public import TauCeti.RepresentationTheory.Induction.Mackey.Dihedral

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Discrete
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.QuantumGroups.UqSl2.Antipode
import TauCeti.QuantumGroups.UqSl2.Basic
import TauCeti.QuantumGroups.UqSl2.CompleteReducibility
import TauCeti.QuantumGroups.UqSl2.LadderModule.Schur
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.LinearCharacter
import TauCeti.Topology.Algebra.MulAction.Discrete

/-!
# Topological Products, Finite-Quotient Maschke Projectors, $U_q(\mathfrak{sl}_2)$
Biduality, and Dihedral Monomial Witness Bridge

Bridges `TopRep.pi` stabilizers and `IsSmoothDiscrete` permanence, continuous `TopRep` Maschke
averaging and finite-quotient projectors (`ofDiscreteModule` and Frobenius reciprocity),
`TauCeti.UqSl2.doubleDualEquiv` naturality/idempotent/Hopf-bidual/ladder compatibility, and
dihedral monomial Artin character-sum and product witnesses under standard Lean axioms.

## Main declarations

* `topRep_pi_stabilizer_openInter`, `isSmoothDiscrete_topRep_pi_iff`, `topRepPiInvariantsEquiv`,
  `topRep_piIsoPi_invariantsFunctor_compat`, `topRepMaschkeAverage`,
  `topRep_maschke_projection_exists`, `finiteQuotientInvariantsProjector`,
  `piFiniteQuotientInvariantsProjector`, `discreteTopRep_finiteQuotient_maschke_compat`.
* `uqSl2_doubleDualEquiv_intertwiner_simp`, `uqSl2_doubleDualEquiv_idempotent_proj_compat`,
  `uqSl2_doubleDualEquiv_eq_unitEvalEquiv`,
  `uqSl2_ladderModule_doubleDual_contragredient_intertwiner`, `dihedralMonomial_artinSum_witness`,
  `dihedralRatMonomial_artinDetermination_witness`, `topRep_pi_finiteQuotient_witness`,
  `uqSl2_doubleDualEquiv_ladder_witness`.

## Formalization notes

 All results are verified under standard Lean axioms.
-/

public section

namespace RepresentationTheory.ArtinTopRepUqDualInterop

open CategoryTheory CategoryTheory.Limits

universe u v w t

/-! ### Section 1: Topological Product Stabilizers, `piLift`, and Smooth Discrete Permanence -/

section TopRepProducts

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Monoid G]

/-- In `TopRep.pi X`, the stabilizer of `x` is contained in the stabilizer of each `x i`. -/
theorem topRep_pi_stabilizer_subset_factor {ι : Type w} (X : ι → TopRep.{t} R G)
    (x : (TopRep.pi X).V) (i : ι) :
    {g : G | (TopRep.pi X).ρ g x = x} ⊆ {g : G | (X i).ρ g (x i) = x i} := by
  rw [TopRep.pi_stabilizer_eq_iInter]; exact Set.iInter_subset _ i

/-- Pointwise stabilization in `TopRep.pi X` holds iff it holds coordinatewise. -/
@[scoped simp]
theorem topRep_pi_stabilizer_mem_iff {ι : Type w} (X : ι → TopRep.{t} R G)
    (x : (TopRep.pi X).V) (g : G) :
    (TopRep.pi X).ρ g x = x ↔ ∀ i, (X i).ρ g (x i) = x i :=
  funext_iff

/-- **Openness of finite-product point stabilizers in `TopRep`.** -/
theorem topRep_pi_stabilizer_openInter [TopologicalSpace G] {ι : Type w} [Finite ι]
    (X : ι → TopRep.{t} R G) (x : (TopRep.pi X).V)
    (hx : ∀ i, IsOpen {g : G | (X i).ρ g (x i) = x i}) :
    IsOpen {g : G | (TopRep.pi X).ρ g x = x} := by
  rw [TopRep.pi_stabilizer_eq_iInter]; exact isOpen_iInter_of_finite hx

/-- When every coordinate outside `S : Set ι` is `G`-invariant, the stabilizer of `x` in
`TopRep.pi X` is the intersection over `i ∈ S` of the coordinate stabilizers. -/
theorem topRep_pi_stabilizer_eq_biInter_of_invariants {ι : Type w} (X : ι → TopRep.{t} R G)
    (x : (TopRep.pi X).V) {S : Set ι} (hinv : ∀ i, i ∉ S → x i ∈ (X i).ρ.invariants) :
    {g : G | (TopRep.pi X).ρ g x = x} = ⋂ i ∈ S, {g : G | (X i).ρ g (x i) = x i} := by
  classical
  ext g; simp only [Set.mem_ofPred_eq, Set.mem_iInter, topRep_pi_stabilizer_mem_iff]
  exact ⟨fun h i _ ↦ h i, fun h i ↦
    if hi : i ∈ S then h i hi else (ContRepresentation.mem_invariants (x i)).mp (hinv i hi) g⟩

/-- If only finitely many coordinates of `x` fail to be `G`-invariant and those coordinates have
open stabilizers, then the stabilizer of `x` in `TopRep.pi X` is open. -/
theorem topRep_pi_stabilizer_open_of_finite_noninvariant [TopologicalSpace G] {ι : Type w}
    (X : ι → TopRep.{t} R G) (x : (TopRep.pi X).V) {S : Set ι} (hS : S.Finite)
    (hinv : ∀ i, i ∉ S → x i ∈ (X i).ρ.invariants)
    (hx : ∀ i ∈ S, IsOpen {g : G | (X i).ρ g (x i) = x i}) :
    IsOpen {g : G | (TopRep.pi X).ρ g x = x} := by
  rw [topRep_pi_stabilizer_eq_biInter_of_invariants X x hinv]; exact hS.isOpen_biInter hx

/-- **Smooth discrete permanence for finite products.** -/
theorem isSmoothDiscrete_topRep_pi [TopologicalSpace G] {ι : Type w} [Finite ι]
    (X : ι → TopRep.{t} R G) (hX : ∀ i, TauCeti.IsSmoothDiscrete R (X i)) :
    TauCeti.IsSmoothDiscrete R (TopRep.pi X) := by
  have : ∀ i, DiscreteTopology (X i).V := fun i ↦ (hX i).discreteTopology
  exact ⟨inferInstance, fun x ↦
    topRep_pi_stabilizer_openInter X x fun i ↦ (hX i).stabilizer_isOpen (x i)⟩

/-- Conversely, if `TopRep.pi X` is smooth discrete, every factor `X i` is smooth discrete. -/
theorem isSmoothDiscrete_factor_of_topRep_pi [TopologicalSpace G] {ι : Type w}
    (X : ι → TopRep.{t} R G) (hX : TauCeti.IsSmoothDiscrete R (TopRep.pi X)) (i : ι) :
    TauCeti.IsSmoothDiscrete R (X i) := by
  classical
  let singleVec : (X i).V → (TopRep.pi X).V := fun v j ↦ if h : j = i then h ▸ v else 0
  have hsingle_inj : Function.Injective singleVec := fun v₁ v₂ h ↦ by
    simpa only [singleVec, dite_eq_left rfl] using congrFun h i
  have hsingle_cont : Continuous singleVec := continuous_pi fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rw [show (fun v : (X j).V ↦ singleVec v j) = id from funext fun _ ↦ dite_eq_left rfl]
      exact continuous_id
    · simpa only [singleVec, dite_eq_right hj] using continuous_const
  have : DiscreteTopology (TopRep.pi X).V := hX.discreteTopology
  refine ⟨.of_continuous_injective hsingle_cont hsingle_inj, fun v ↦ ?_⟩
  have hstab : {g : G | (X i).ρ g v = v} =
      {g : G | (TopRep.pi X).ρ g (singleVec v) = singleVec v} := by
    ext g; simp only [Set.mem_ofPred_eq, topRep_pi_stabilizer_mem_iff]
    refine ⟨fun hv j ↦ ?_, fun h ↦ by simpa only [singleVec, dite_eq_left rfl] using h i⟩
    by_cases hj : j = i
    · subst hj; simpa only [singleVec, dite_eq_left rfl] using hv
    · simp only [singleVec, dite_eq_right hj, map_zero]
  rw [hstab]; exact hX.stabilizer_isOpen (singleVec v)

/-- Over a finite index type, `TopRep.pi X` is smooth discrete iff every factor `X i` is. -/
theorem isSmoothDiscrete_topRep_pi_iff [TopologicalSpace G] {ι : Type w} [Finite ι]
    (X : ι → TopRep.{t} R G) :
    TauCeti.IsSmoothDiscrete R (TopRep.pi X) ↔ ∀ i, TauCeti.IsSmoothDiscrete R (X i) :=
  ⟨isSmoothDiscrete_factor_of_topRep_pi X, isSmoothDiscrete_topRep_pi X⟩

/-- The stabilizer of `TopRep.piLift X f a` equals the intersection of factor stabilizers. -/
theorem topRep_piLift_stabilizer_eq_iInter {ι : Type w} {A : TopRep.{max w t} R G}
    (X : ι → TopRep.{max w t} R G) (f : ∀ i, A ⟶ X i) (a : A.V) :
    {g : G | (TopRep.pi X).ρ g ((TopRep.piLift X f).hom a) = (TopRep.piLift X f).hom a} =
      ⋂ i, {g : G | (X i).ρ g ((f i).hom a) = (f i).hom a} := by
  rw [TopRep.pi_stabilizer_eq_iInter]; ext g
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, TopRep.piLift_hom_apply]

/-- The stabilizer of `a : A.V` is contained in the stabilizer of `TopRep.piLift X f a`. -/
theorem topRep_stabilizer_subset_piLift_stabilizer {ι : Type w} {A : TopRep.{max w t} R G}
    (X : ι → TopRep.{max w t} R G) (f : ∀ i, A ⟶ X i) (a : A.V) :
    {g : G | A.ρ g a = a} ⊆
      {g : G | (TopRep.pi X).ρ g ((TopRep.piLift X f).hom a) = (TopRep.piLift X f).hom a} := by
  intro g hg; simp only [Set.mem_ofPred_eq] at hg ⊢; rw [← TopRep.hom_comm_apply, hg]

/-- When `TopRep.piLift X f` is injective, the stabilizer of `a : A.V` equals the intersection of
the stabilizers of `(f i).hom a`. -/
theorem topRep_stabilizer_eq_iInter_of_piLift_injective {ι : Type w} {A : TopRep.{max w t} R G}
    (X : ι → TopRep.{max w t} R G) (f : ∀ i, A ⟶ X i)
    (hf : Function.Injective (TopRep.piLift X f).hom) (a : A.V) :
    {g : G | A.ρ g a = a} = ⋂ i, {g : G | (X i).ρ g ((f i).hom a) = (f i).hom a} := by
  rw [← topRep_piLift_stabilizer_eq_iInter X f a]; ext g
  simp only [Set.mem_ofPred_eq, ← TopRep.hom_comm_apply, hf.eq_iff]

/-- A vector in `TopRep.pi X` is `G`-invariant iff each coordinate `x i` is `G`-invariant. -/
theorem topRep_pi_invariants_iff {ι : Type w} (X : ι → TopRep.{t} R G)
    (x : (TopRep.pi X).V) :
    x ∈ (TopRep.pi X).ρ.invariants ↔ ∀ i, x i ∈ (X i).ρ.invariants := by
  simp only [ContRepresentation.mem_invariants]
  exact ⟨fun h i g ↦ congrFun (h g) i, fun h g ↦ funext fun i ↦ h i g⟩

/-- Continuous `R`-linear equivalence identifying `(TopRep.pi X).ρ.invariants` with the product
of the factor invariants `(X i).ρ.invariants`. -/
@[expose]
def topRepPiInvariantsEquiv {ι : Type w} (X : ι → TopRep.{t} R G) :
    (TopRep.pi X).ρ.invariants ≃L[R] (∀ i, (X i).ρ.invariants) where
  toFun x i := ⟨x.1 i, (topRep_pi_invariants_iff X x.1).mp x.2 i⟩
  invFun y := ⟨fun i ↦ (y i).1, (topRep_pi_invariants_iff X _).mpr fun i ↦ (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun i ↦
    Continuous.subtype_mk ((continuous_apply i).comp
      (continuous_subtype_val : Continuous (Subtype.val : (TopRep.pi X).ρ.invariants →
        (TopRep.pi X).V))) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦
    (continuous_subtype_val : Continuous (Subtype.val : (X i).ρ.invariants → (X i).V)).comp
      (continuous_apply i)) _

@[simp]
theorem topRepPiInvariantsEquiv_apply {ι : Type w} (X : ι → TopRep.{t} R G)
    (x : (TopRep.pi X).ρ.invariants) (i : ι) :
    ((topRepPiInvariantsEquiv X x i : (X i).ρ.invariants) : (X i).V) = x.1 i := rfl

@[simp]
theorem topRepPiInvariantsEquiv_symm_apply {ι : Type w} (X : ι → TopRep.{t} R G)
    (y : ∀ i, (X i).ρ.invariants) (i : ι) :
    ((topRepPiInvariantsEquiv X).symm y : (TopRep.pi X).V) i = (y i : (X i).V) := rfl

/-- Compatibility of `TopRep.piIsoPi` with invariant subspaces. -/
theorem topRep_piIsoPi_invariants_compat {ι : Type w} (X : ι → TopRep.{w} R G)
    (v : (∏ᶜ X).ρ.invariants) (i : ι) :
    (((TopRep.piIsoPi X).hom.hom.mapInvariants v : (TopRep.pi X).ρ.invariants) :
        (TopRep.pi X).V) i =
      (((Limits.Pi.π X i).hom.mapInvariants v : (X i).ρ.invariants) : (X i).V) := by
  simp only [ContIntertwiningMap.mapInvariants_apply]
  simpa only [TopRep.comp_apply, TopRep.piπ_hom_apply] using
    congrArg (fun φ : ∏ᶜ X ⟶ X i ↦ φ v.1) (TopRep.piIsoPi_hom_piπ X i)

/-- Functorial invariants compatibility for `TopRep.piIsoPi`. -/
theorem topRep_piIsoPi_invariantsFunctor_compat {G : Type v} [Group G]
    {ι : Type w} (X : ι → TopRep.{w} R G) (i : ι) :
    (TopRep.invariantsFunctor R G).map (TopRep.piIsoPi X).hom ≫
        (TopRep.invariantsFunctor R G).map (TopRep.piπ X i) =
      (TopRep.invariantsFunctor R G).map (Limits.Pi.π X i) ∧
    (TopRep.invariantsFunctor R G).map (TopRep.piIsoPi X).inv ≫
        (TopRep.invariantsFunctor R G).map (Limits.Pi.π X i) =
      (TopRep.invariantsFunctor R G).map (TopRep.piπ X i) :=
  ⟨by rw [← Functor.map_comp, TopRep.piIsoPi_hom_piπ],
    by rw [← Functor.map_comp, TopRep.piIsoPi_inv_π]⟩

end TopRepProducts

/-! ### Section 2: Semisimple Finite-Quotient Maschke Projections in `TopRep` and `TopRep.piLift` -/

section TopRepMaschke

variable {k : Type u} [CommRing k] [TopologicalSpace k]

omit [TopologicalSpace k] in
private theorem isUnit_unitInv_mul {a : k} (ha : IsUnit a) :
    ((ha.unit⁻¹ : kˣ) : k) * a = 1 := by
  have h : ((ha.unit⁻¹ : kˣ) : k) * (ha.unit : k) = 1 := by simp
  rwa [ha.unit_spec] at h

/-- **Maschke's averaging operator in `TopRep k Q`** for a finite group `Q` with
`IsUnit (Nat.card Q : k)`. -/
noncomputable def topRepMaschkeAverage {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) (Y₁ Y₂ : TopRep.{w} k Q) (f : Y₁.V →L[k] Y₂.V) :
    Y₁ ⟶ Y₂ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  refine TopRep.ofHom
    ⟨((hQ.unit⁻¹ : kˣ) : k) • ∑ q : Q, (Y₂.ρ q).comp (f.comp (Y₁.ρ q⁻¹)), fun q₀ ↦ ?_⟩
  ext x; simp only [ContinuousLinearMap.comp_apply, smul_apply, sum_apply, map_smul, map_sum]
  congr 1; refine Fintype.sum_equiv (Equiv.mulLeft q₀⁻¹) _ _ fun q ↦ ?_
  dsimp only [Equiv.coe_mulLeft]
  rw [mul_inv_rev, inv_inv, ← mul_apply_eq_comp (Y₂.ρ q₀), ← map_mul, mul_inv_cancel_left,
    ← mul_apply_eq_comp (Y₁.ρ q⁻¹), ← map_mul]

/-- Evaluation of `topRepMaschkeAverage` on a vector `x : Y₁.V`. -/
@[simp]
theorem topRepMaschkeAverage_apply {Q : Type v} [Group Q] [Fintype Q]
    (hQ : IsUnit (Nat.card Q : k)) (Y₁ Y₂ : TopRep.{w} k Q) (f : Y₁.V →L[k] Y₂.V)
    (x : Y₁.V) :
    (topRepMaschkeAverage hQ Y₁ Y₂ f).hom x =
      ((hQ.unit⁻¹ : kˣ) : k) • ∑ q : Q, Y₂.ρ q (f (Y₁.ρ q⁻¹ x)) := by
  classical
  dsimp only [topRepMaschkeAverage]; rw [TopRep.hom_ofHom]
  have hmk : ∀ (g : Y₁.V →L[k] Y₂.V) hg,
      (⟨g, hg⟩ : ContIntertwiningMap Y₁.ρ Y₂.ρ) x = g x := fun _ _ ↦ rfl
  rw [hmk, Subsingleton.elim (Fintype.ofFinite Q) ‹Fintype Q›]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply]

/-- Averaging the continuous linear map underlying a `Q`-equivariant morphism returns `f`. -/
theorem topRepMaschkeAverage_of_hom {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) {Y₁ Y₂ : TopRep.{w} k Q} (f : Y₁ ⟶ Y₂) :
    topRepMaschkeAverage hQ Y₁ Y₂ f.hom.toContinuousLinearMap = f := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  apply TopRep.hom_ext; ext x
  change (topRepMaschkeAverage hQ Y₁ Y₂ f.hom.toContinuousLinearMap).hom x = f.hom x
  rw [topRepMaschkeAverage_apply]
  have hterm (q : Q) : Y₂.ρ q (f.hom.toContinuousLinearMap (Y₁.ρ q⁻¹ x)) = f.hom x := by
    rw [ContIntertwiningMap.toContinuousLinearMap_apply, ← TopRep.hom_comm_apply,
      ContRepresentation.apply_inv_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, isUnit_unitInv_mul hQ, one_smul]

/-- Averaging the continuous identity map gives the identity morphism in `TopRep k Q`. -/
@[simp]
theorem topRepMaschkeAverage_id {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) (Y : TopRep.{w} k Q) :
    topRepMaschkeAverage hQ Y Y (ContinuousLinearMap.id k Y.V) = 𝟙 Y :=
  topRepMaschkeAverage_of_hom hQ (𝟙 Y)

/-- Precomposing with a `Q`-equivariant morphism commutes out of `topRepMaschkeAverage`. -/
theorem topRepMaschkeAverage_comp_left {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) {Y₀ Y₁ Y₂ : TopRep.{w} k Q} (φ : Y₀ ⟶ Y₁)
    (f : Y₁.V →L[k] Y₂.V) :
    topRepMaschkeAverage hQ Y₀ Y₂ (f.comp φ.hom.toContinuousLinearMap) =
      φ ≫ topRepMaschkeAverage hQ Y₁ Y₂ f := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  apply TopRep.hom_ext; ext x
  change (topRepMaschkeAverage hQ Y₀ Y₂ (f.comp φ.hom.toContinuousLinearMap)).hom x =
    (topRepMaschkeAverage hQ Y₁ Y₂ f).hom (φ.hom x)
  simp only [topRepMaschkeAverage_apply, ContinuousLinearMap.comp_apply,
    ContIntertwiningMap.toContinuousLinearMap_apply]
  congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [TopRep.hom_comm_apply]

/-- Postcomposing with a `Q`-equivariant morphism commutes out of `topRepMaschkeAverage`. -/
theorem topRepMaschkeAverage_comp_right {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) {Y₁ Y₂ Y₃ : TopRep.{w} k Q} (f : Y₁.V →L[k] Y₂.V)
    (ψ : Y₂ ⟶ Y₃) :
    topRepMaschkeAverage hQ Y₁ Y₃ (ψ.hom.toContinuousLinearMap.comp f) =
      topRepMaschkeAverage hQ Y₁ Y₂ f ≫ ψ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  apply TopRep.hom_ext; ext x
  change (topRepMaschkeAverage hQ Y₁ Y₃ (ψ.hom.toContinuousLinearMap.comp f)).hom x =
    ψ.hom ((topRepMaschkeAverage hQ Y₁ Y₂ f).hom x)
  simp only [topRepMaschkeAverage_apply, ContinuousLinearMap.comp_apply,
    ContIntertwiningMap.toContinuousLinearMap_apply, map_smul, map_sum]
  congr 1; exact Finset.sum_congr rfl fun q _ ↦ (TopRep.hom_comm_apply ψ q _).symm

/-- If `f` lands in a `Q`-invariant submodule `W ≤ Y₂.V`, then `topRepMaschkeAverage` does too. -/
theorem topRepMaschkeAverage_mem_submodule {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) {Y₁ Y₂ : TopRep.{w} k Q} (f : Y₁.V →L[k] Y₂.V)
    (W : Submodule k Y₂.V) (hW : ∀ q : Q, ∀ w ∈ W, Y₂.ρ q w ∈ W)
    (hf : ∀ x : Y₁.V, f x ∈ W) (x : Y₁.V) :
    (topRepMaschkeAverage hQ Y₁ Y₂ f).hom x ∈ W := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [topRepMaschkeAverage_apply]; exact W.smul_mem _ (W.sum_mem fun q _ ↦ hW q _ (hf _))

/-- If `f` restricts to the identity on `W ≤ Y.V`, `topRepMaschkeAverage` fixes `W`. -/
theorem topRepMaschkeAverage_apply_of_mem {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) {Y : TopRep.{w} k Q} (f : Y.V →L[k] Y.V)
    (W : Submodule k Y.V) (hW : ∀ q : Q, ∀ w ∈ W, Y.ρ q w ∈ W)
    (hf : ∀ w ∈ W, f w = w) {w : Y.V} (hw : w ∈ W) :
    (topRepMaschkeAverage hQ Y Y f).hom w = w := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [topRepMaschkeAverage_apply]
  have hterm (q : Q) : Y.ρ q (f (Y.ρ q⁻¹ w)) = w := by
    rw [hf _ (hW q⁻¹ w hw), ContRepresentation.apply_inv_apply]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, isUnit_unitInv_mul hQ, one_smul]

/-- Averaging a projection onto a `Q`-invariant submodule `W` gives a `Q`-equivariant `IsProj`. -/
theorem isProj_topRepMaschkeAverage {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) {Y : TopRep.{w} k Q} (f : Y.V →L[k] Y.V)
    (W : Submodule k Y.V) (hW : ∀ q : Q, ∀ w ∈ W, Y.ρ q w ∈ W)
    (hf₁ : ∀ y : Y.V, f y ∈ W) (hf₂ : ∀ w ∈ W, f w = w) :
    LinearMap.IsProj W (topRepMaschkeAverage hQ Y Y f).hom :=
  ⟨topRepMaschkeAverage_mem_submodule hQ f W hW hf₁,
    fun _ hw ↦ topRepMaschkeAverage_apply_of_mem hQ f W hW hf₂ hw⟩

/-- Averaging a continuous linear projection onto `W` produces an idempotent endomorphism. -/
theorem topRepMaschkeAverage_proj_idempotent {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) {Y : TopRep.{w} k Q} (f : Y.V →L[k] Y.V)
    (W : Submodule k Y.V) (hW : ∀ q : Q, ∀ w ∈ W, Y.ρ q w ∈ W)
    (hf₁ : ∀ y : Y.V, f y ∈ W) (hf₂ : ∀ w ∈ W, f w = w) :
    topRepMaschkeAverage hQ Y Y f ≫ topRepMaschkeAverage hQ Y Y f =
      topRepMaschkeAverage hQ Y Y f := by
  ext y; exact topRepMaschkeAverage_apply_of_mem hQ f W hW hf₂
    (topRepMaschkeAverage_mem_submodule hQ f W hW hf₁ y)

/-- **Continuous Maschke projection existence in `TopRep k Q`**. -/
theorem topRep_maschke_projection_exists {Q : Type v} [Group Q] [Finite Q]
    (hQ : IsUnit (Nat.card Q : k)) (Y : TopRep.{w} k Q) (W : Submodule k Y.V)
    (hW : ∀ q : Q, ∀ w ∈ W, Y.ρ q w ∈ W) (π : Y.V →L[k] Y.V) (hπ : LinearMap.IsProj W π) :
    ∃ P : Y ⟶ Y, P ≫ P = P ∧ LinearMap.IsProj W P.hom ∧
      IsCompl W (LinearMap.ker P.hom.toLinearMap) :=
  have hp := isProj_topRepMaschkeAverage hQ π W hW hπ.map_mem hπ.map_id
  ⟨topRepMaschkeAverage hQ Y Y π,
    topRepMaschkeAverage_proj_idempotent hQ π W hW hπ.map_mem hπ.map_id, hp,
    LinearMap.IsProj.isCompl ⟨hp.1, hp.2⟩⟩

end TopRepMaschke

/-- Over a field `k`, every `Q`-invariant submodule `W` of a discrete `TopRep k Q` representation
admits a `Q`-equivariant continuous idempotent projection onto `W`. -/
theorem topRep_maschke_projection_exists_of_discrete {k : Type u} [Field k] [TopologicalSpace k]
    {Q : Type v} [Group Q] [Finite Q] (hQ : IsUnit (Nat.card Q : k)) (Y : TopRep.{w} k Q)
    [DiscreteTopology Y.V] (W : Submodule k Y.V) (hW : ∀ q : Q, ∀ w ∈ W, Y.ρ q w ∈ W) :
    ∃ P : Y ⟶ Y, P ≫ P = P ∧ LinearMap.IsProj W P.hom ∧
      IsCompl W (LinearMap.ker P.hom.toLinearMap) := by
  obtain ⟨K, hK⟩ := W.exists_isCompl
  let π : Y.V →L[k] Y.V := ⟨W.subtype.comp (W.projectionOnto K hK), continuous_of_discreteTopology⟩
  have hπ : LinearMap.IsProj W π := ⟨fun _ ↦ Submodule.coe_mem _, fun w hw ↦ by
    change ((W.projectionOnto K hK w : W) : Y.V) = w; rw [W.projectionOnto_apply_of_mem_left hK hw]⟩
  exact topRep_maschke_projection_exists hQ Y W hW π hπ

section FiniteQuotientProjector

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]

private def quotientContRep (N : Subgroup G) [N.Normal] (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) : ContRepresentation k (G ⧸ N) X.V :=
  ContRepresentation.ofMonoidHom
    (QuotientGroup.lift N X.ρ.toMonoidHom fun n hn ↦ by ext x; exact hX n hn x)

private theorem quotientContRep_out (N : Subgroup G) [N.Normal] (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) (q : G ⧸ N) (x : X.V) :
    quotientContRep N X hX q x = X.ρ q.out x := by
  have hq : (q.out : G ⧸ N) = q := Quotient.out_eq' q
  conv_lhs => rw [← hq]
  rfl

/-- **Finite-quotient Maschke invariants projector** on `X : TopRep k G` when `N ⊴ G` acts
trivially and `IsUnit (N.index : k)`. -/
noncomputable def finiteQuotientInvariantsProjector (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hN : IsUnit (N.index : k)) (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) : X ⟶ X := by
  classical
  let ρQ := quotientContRep N X hX
  have hQ : IsUnit (Nat.card (G ⧸ N) : k) := by simpa only [Subgroup.index] using hN
  let PAvg := topRepMaschkeAverage hQ (TopRep.of (ContRepresentation.trivial k (G ⧸ N) X.V))
    (TopRep.of ρQ) (ContinuousLinearMap.id k X.V)
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  refine TopRep.ofHom ⟨PAvg.hom.toContinuousLinearMap, fun g ↦ ?_⟩
  ext x
  have hleft : PAvg.hom (X.ρ g x) = PAvg.hom x := by
    rw [topRepMaschkeAverage_apply, topRepMaschkeAverage_apply]; congr 1
    refine Fintype.sum_equiv (Equiv.mulRight (g : G ⧸ N)) _ _ fun q ↦ ?_
    change ρQ q (ρQ (g : G ⧸ N) x) = ρQ (q * (g : G ⧸ N)) x; rw [map_mul, mul_apply_eq_comp]
  exact hleft.trans (TopRep.hom_comm_apply PAvg (g : G ⧸ N) x)

/-- Pointwise coset-representative formula for `finiteQuotientInvariantsProjector`. -/
@[simp]
theorem finiteQuotientInvariantsProjector_apply (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    [Fintype (G ⧸ N)] (hN : IsUnit (N.index : k)) (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) (x : X.V) :
    (finiteQuotientInvariantsProjector N hN X hX).hom x =
      ((hN.unit⁻¹ : kˣ) : k) • ∑ q : G ⧸ N, X.ρ q.out x := by
  classical
  dsimp only [finiteQuotientInvariantsProjector]; rw [TopRep.hom_ofHom]
  have hQ : IsUnit (Nat.card (G ⧸ N) : k) := by simpa only [Subgroup.index] using hN
  change (topRepMaschkeAverage (Q := G ⧸ N) hQ
    (TopRep.of (ContRepresentation.trivial k (G ⧸ N) X.V))
    (TopRep.of (quotientContRep N X hX)) (ContinuousLinearMap.id k X.V)).hom x = _
  rw [topRepMaschkeAverage_apply]; congr 1
  exact Fintype.sum_equiv (Equiv.refl (G ⧸ N)) _ _ fun q ↦ quotientContRep_out N X hX q x

/-- Every image vector of `finiteQuotientInvariantsProjector` lies in `X.ρ.invariants`. -/
theorem finiteQuotientInvariantsProjector_mem_invariants (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (hN : IsUnit (N.index : k)) (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) (x : X.V) :
    (finiteQuotientInvariantsProjector N hN X hX).hom x ∈ X.ρ.invariants := by
  classical
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  intro g; rw [finiteQuotientInvariantsProjector_apply, map_smul, map_sum]; congr 1
  let ρQ := quotientContRep N X hX
  have hterm (q : G ⧸ N) : X.ρ g (X.ρ q.out x) = ρQ ((g : G ⧸ N) * q) x := by
    rw [← quotientContRep_out N X hX q x]
    change (ρQ (g : G ⧸ N)) (ρQ q x) = _; rw [← mul_apply_eq_comp, ← map_mul]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft (g : G ⧸ N))
    (fun q ↦ ρQ ((g : G ⧸ N) * q) x) (fun q ↦ X.ρ q.out x)
    fun q ↦ quotientContRep_out N X hX ((g : G ⧸ N) * q) x

/-- `finiteQuotientInvariantsProjector` fixes every `G`-invariant vector. -/
theorem finiteQuotientInvariantsProjector_apply_of_mem_invariants (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (hN : IsUnit (N.index : k)) (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) {x : X.V} (hx : x ∈ X.ρ.invariants) :
    (finiteQuotientInvariantsProjector N hN X hX).hom x = x := by
  classical
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  rw [finiteQuotientInvariantsProjector_apply]
  simp_rw [fun q : G ⧸ N ↦ hx q.out, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    ← Subgroup.index_eq_card, ← Nat.cast_smul_eq_nsmul k, smul_smul, isUnit_unitInv_mul hN,
    one_smul]

/-- `finiteQuotientInvariantsProjector` is idempotent in `TopRep k G`. -/
theorem finiteQuotientInvariantsProjector_comp_self (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (hN : IsUnit (N.index : k)) (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) :
    finiteQuotientInvariantsProjector N hN X hX ≫
        finiteQuotientInvariantsProjector N hN X hX =
      finiteQuotientInvariantsProjector N hN X hX := by
  ext x; exact finiteQuotientInvariantsProjector_apply_of_mem_invariants N hN X hX
    (finiteQuotientInvariantsProjector_mem_invariants N hN X hX x)

/-- `finiteQuotientInvariantsProjector` is a projection onto `X.ρ.invariants`. -/
theorem isProj_finiteQuotientInvariantsProjector (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hN : IsUnit (N.index : k)) (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) :
    LinearMap.IsProj X.ρ.invariants (finiteQuotientInvariantsProjector N hN X hX).hom :=
  ⟨finiteQuotientInvariantsProjector_mem_invariants N hN X hX,
    fun _ hx ↦ finiteQuotientInvariantsProjector_apply_of_mem_invariants N hN X hX hx⟩

/-- **Maschke complement of invariants for finite quotients**. -/
theorem isCompl_invariants_ker_finiteQuotient (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hN : IsUnit (N.index : k)) (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) :
    IsCompl X.ρ.invariants
      (LinearMap.ker (finiteQuotientInvariantsProjector N hN X hX).hom.toLinearMap) :=
  have hp := isProj_finiteQuotientInvariantsProjector N hN X hX
  LinearMap.IsProj.isCompl ⟨hp.1, hp.2⟩

/-- Every projected vector has full group stabilizer `Set.univ`. -/
theorem finiteQuotientInvariantsProjector_stabilizer_eq_univ (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (hN : IsUnit (N.index : k)) (X : TopRep.{w} k G)
    (hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x) (x : X.V) :
    {g : G | X.ρ g ((finiteQuotientInvariantsProjector N hN X hX).hom x) =
        (finiteQuotientInvariantsProjector N hN X hX).hom x} = Set.univ := by
  ext g; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact finiteQuotientInvariantsProjector_mem_invariants N hN X hX x g

/-- **Product lift of finite-quotient Maschke invariants projectors.** -/
noncomputable def piFiniteQuotientInvariantsProjector {ι : Type w}
    (X : ι → TopRep.{max w t} k G) (N : ι → Subgroup G) [∀ i, (N i).Normal]
    [∀ i, (N i).FiniteIndex] (hN : ∀ i, IsUnit ((N i).index : k))
    (hX : ∀ i, ∀ n ∈ N i, ∀ x : (X i).V, (X i).ρ n x = x) :
    TopRep.pi X ⟶ TopRep.pi X :=
  TopRep.piLift X fun i ↦
    TopRep.piπ X i ≫ finiteQuotientInvariantsProjector (N i) (hN i) (X i) (hX i)

@[simp]
theorem piFiniteQuotientInvariantsProjector_piπ {ι : Type w} (X : ι → TopRep.{max w t} k G)
    (N : ι → Subgroup G) [∀ i, (N i).Normal] [∀ i, (N i).FiniteIndex]
    (hN : ∀ i, IsUnit ((N i).index : k))
    (hX : ∀ i, ∀ n ∈ N i, ∀ x : (X i).V, (X i).ρ n x = x) (i : ι) :
    piFiniteQuotientInvariantsProjector X N hN hX ≫ TopRep.piπ X i =
      TopRep.piπ X i ≫ finiteQuotientInvariantsProjector (N i) (hN i) (X i) (hX i) :=
  TopRep.piLift_piπ X _ i

@[simp]
theorem piFiniteQuotientInvariantsProjector_hom_apply {ι : Type w}
    (X : ι → TopRep.{max w t} k G) (N : ι → Subgroup G) [∀ i, (N i).Normal]
    [∀ i, (N i).FiniteIndex] (hN : ∀ i, IsUnit ((N i).index : k))
    (hX : ∀ i, ∀ n ∈ N i, ∀ x : (X i).V, (X i).ρ n x = x)
    (x : (TopRep.pi X).V) (i : ι) :
    (piFiniteQuotientInvariantsProjector X N hN hX).hom x i =
      (finiteQuotientInvariantsProjector (N i) (hN i) (X i) (hX i)).hom (x i) := by
  have h := congrArg (fun φ : TopRep.pi X ⟶ X i ↦ φ x)
    (piFiniteQuotientInvariantsProjector_piπ X N hN hX i)
  simpa only [TopRep.comp_apply, TopRep.piπ_hom_apply] using h

theorem piFiniteQuotientInvariantsProjector_comp_self {ι : Type w}
    (X : ι → TopRep.{max w t} k G) (N : ι → Subgroup G) [∀ i, (N i).Normal]
    [∀ i, (N i).FiniteIndex] (hN : ∀ i, IsUnit ((N i).index : k))
    (hX : ∀ i, ∀ n ∈ N i, ∀ x : (X i).V, (X i).ρ n x = x) :
    piFiniteQuotientInvariantsProjector X N hN hX ≫
        piFiniteQuotientInvariantsProjector X N hN hX =
      piFiniteQuotientInvariantsProjector X N hN hX := by
  apply TopRep.pi_hom_ext X; intro i; rw [Category.assoc, piFiniteQuotientInvariantsProjector_piπ,
    ← Category.assoc, piFiniteQuotientInvariantsProjector_piπ, Category.assoc,
    finiteQuotientInvariantsProjector_comp_self]

theorem piFiniteQuotientInvariantsProjector_mem_invariants {ι : Type w}
    (X : ι → TopRep.{max w t} k G) (N : ι → Subgroup G) [∀ i, (N i).Normal]
    [∀ i, (N i).FiniteIndex] (hN : ∀ i, IsUnit ((N i).index : k))
    (hX : ∀ i, ∀ n ∈ N i, ∀ x : (X i).V, (X i).ρ n x = x) (x : (TopRep.pi X).V) :
    (piFiniteQuotientInvariantsProjector X N hN hX).hom x ∈ (TopRep.pi X).ρ.invariants := by
  rw [topRep_pi_invariants_iff]; intro i; rw [piFiniteQuotientInvariantsProjector_hom_apply]
  exact finiteQuotientInvariantsProjector_mem_invariants (N i) (hN i) (X i) (hX i) (x i)

theorem piFiniteQuotientInvariantsProjector_apply_of_mem_invariants {ι : Type w}
    (X : ι → TopRep.{max w t} k G) (N : ι → Subgroup G) [∀ i, (N i).Normal]
    [∀ i, (N i).FiniteIndex] (hN : ∀ i, IsUnit ((N i).index : k))
    (hX : ∀ i, ∀ n ∈ N i, ∀ x : (X i).V, (X i).ρ n x = x)
    {x : (TopRep.pi X).V} (hx : x ∈ (TopRep.pi X).ρ.invariants) :
    (piFiniteQuotientInvariantsProjector X N hN hX).hom x = x := by
  funext i; rw [piFiniteQuotientInvariantsProjector_hom_apply]
  exact finiteQuotientInvariantsProjector_apply_of_mem_invariants (N i) (hN i) (X i) (hX i)
    ((topRep_pi_invariants_iff X x).mp hx i)

theorem isCompl_pi_invariants_ker_piFiniteQuotient {ι : Type w}
    (X : ι → TopRep.{max w t} k G) (N : ι → Subgroup G) [∀ i, (N i).Normal]
    [∀ i, (N i).FiniteIndex] (hN : ∀ i, IsUnit ((N i).index : k))
    (hX : ∀ i, ∀ n ∈ N i, ∀ x : (X i).V, (X i).ρ n x = x) :
    IsCompl (TopRep.pi X).ρ.invariants
      (LinearMap.ker (piFiniteQuotientInvariantsProjector X N hN hX).hom.toLinearMap) :=
  LinearMap.IsProj.isCompl
    ⟨piFiniteQuotientInvariantsProjector_mem_invariants X N hN hX,
      fun _ hx ↦ piFiniteQuotientInvariantsProjector_apply_of_mem_invariants X N hN hX hx⟩

/-- **Openness of point stabilizers for finite products of open-kernel quotients.** -/
theorem topRep_pi_finiteQuotient_stabilizer_open [TopologicalSpace G] [SeparatelyContinuousMul G]
    {ι : Type w} [Finite ι] (X : ι → TopRep.{t} k G) (N : ι → Subgroup G)
    (hNopen : ∀ i, IsOpen (N i : Set G))
    (hX : ∀ i, ∀ n ∈ N i, ∀ x : (X i).V, (X i).ρ n x = x) (x : (TopRep.pi X).V) :
    IsOpen {g : G | (TopRep.pi X).ρ g x = x} := by
  refine topRep_pi_stabilizer_openInter X x fun i ↦ ?_
  let stab : Subgroup G :=
    { carrier := {g : G | (X i).ρ g (x i) = x i}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, mul_apply_eq_comp, hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h1 : (X i).ρ a⁻¹ ((X i).ρ a (x i)) = (X i).ρ a⁻¹ (x i) := congrArg _ ha
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
        exact h1.symm }
  change IsOpen (stab : Set G)
  exact Subgroup.isOpen_mono (fun n hn ↦ hX i n hn (x i)) (hNopen i)

end FiniteQuotientProjector

section DiscreteAdjunctionCompat

/-- Finite-quotient invariants projector in `FDRep k G`. -/
noncomputable def finiteQuotientInvariantsProjectorFDRep {k : Type u} [Field k] {G : Type v}
    [Group G] (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hN : IsUnit (N.index : k))
    (B : FDRep k G) (hB : ∀ n ∈ N, ∀ b : B, B.ρ n b = b) : B ⟶ B := by
  classical
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let Bq : Representation k (G ⧸ N) B :=
    QuotientGroup.lift N B.ρ fun n hn ↦ LinearMap.ext fun b ↦ hB n hn b
  let f : B →ₗ[k] B := ((hN.unit⁻¹ : kˣ) : k) • ∑ q : G ⧸ N, Bq q
  refine ⟨InducedCategory.homMk (ModuleCat.ofHom f), fun g ↦
    InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun b ↦ ?_))⟩
  have hleft : f (B.ρ g b) = f b := by
    simp only [f, LinearMap.smul_apply, LinearMap.sum_apply]; congr 1
    refine Fintype.sum_equiv (Equiv.mulRight (g : G ⧸ N)) _ _ fun q ↦ ?_
    change Bq q (Bq (g : G ⧸ N) b) = Bq (q * (g : G ⧸ N)) b; rw [map_mul, mul_apply_eq_comp]
  have hright : B.ρ g (f b) = f b := by
    simp only [f, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (g : G ⧸ N)) _ _ fun q ↦ ?_
    change Bq (g : G ⧸ N) (Bq q b) = Bq ((g : G ⧸ N) * q) b; rw [map_mul, mul_apply_eq_comp]
  simpa [FDRep.hom_hom_action_ρ] using (hright.trans hleft.symm).symm

/-- Pointwise formula for `finiteQuotientInvariantsProjectorFDRep`. -/
@[simp]
theorem finiteQuotientInvariantsProjectorFDRep_apply {k : Type u} [Field k] {G : Type v}
    [Group G] (N : Subgroup G) [N.Normal] [N.FiniteIndex] [Fintype (G ⧸ N)]
    (hN : IsUnit (N.index : k)) (B : FDRep k G) (hB : ∀ n ∈ N, ∀ b : B, B.ρ n b = b)
    (b : B) :
    (finiteQuotientInvariantsProjectorFDRep N hN B hB).hom.hom.hom b =
      ((hN.unit⁻¹ : kˣ) : k) • ∑ q : G ⧸ N, B.ρ q.out b := by
  classical
  dsimp only [finiteQuotientInvariantsProjectorFDRep]
  simp only [InducedCategory.homMk_hom, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    LinearMap.sum_apply]
  rw [Subsingleton.elim (Fintype.ofFinite (G ⧸ N)) ‹Fintype (G ⧸ N)›]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq : (q.out : G ⧸ N) = q := Quotient.out_eq' q
  conv_lhs => rw [← hq]
  rfl

/-- Equivariance of an endomorphism of `FDRep.of (Representation.ofDistribMulAction k G M)` on
the underlying `k`-module `M`. -/
theorem fdRep_ofDistribMulAction_comm_apply {k : Type u} [Field k] {G : Type v} [Group G]
    {M : Type u} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [DistribMulAction G M] [SMulCommClass G k M]
    (P : FDRep.of (Representation.ofDistribMulAction k G M) ⟶
      FDRep.of (Representation.ofDistribMulAction k G M))
    (γ : G) (x : M) :
    (P.hom.hom.hom : M →ₗ[k] M) (γ • x) = γ • (P.hom.hom.hom : M →ₗ[k] M) x := by
  have hc : P.hom.hom.hom ((FDRep.of (Representation.ofDistribMulAction k G M)).ρ γ x) =
      (FDRep.of (Representation.ofDistribMulAction k G M)).ρ γ (P.hom.hom.hom x) :=
    LinearMap.congr_fun (FDRep.hom_hom_hom_comm P γ) x
  rwa [FDRep.of_ρ', Representation.ofDistribMulAction_apply_apply] at hc

/-- **Compatibility of finite-quotient Maschke projection with `TauCeti.ofDiscreteModule` and
Frobenius reciprocity (`TauCeti.resIndFDRepAdjunction` / `FDRep.resIndFDRepHomEquiv`).** -/
theorem discreteTopRep_finiteQuotient_maschke_compat {k : Type u} [Field k] [TopologicalSpace k]
    {G : Type v} [Group G] (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hN : IsUnit (N.index : k)) {M : Type u} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G k M] [ContinuousSMul k M]
    (hM : ∀ n ∈ N, ∀ m : M, n • m = m) (A : FDRep k N)
    (f : Subgroup.resFDRep N (FDRep.of (Representation.ofDistribMulAction k G M)) ⟶ A)
    (g_ind : TauCeti.indFDRep A ⟶ FDRep.of (Representation.ofDistribMulAction k G M))
    (g : G) (m : M) :
    let X := TauCeti.ofDiscreteModule k G M
    let B := FDRep.of (Representation.ofDistribMulAction k G M)
    let PTop := finiteQuotientInvariantsProjector N hN X hM
    let PFD := finiteQuotientInvariantsProjectorFDRep N hN B hM
    PTop = TauCeti.ofDiscreteModuleMap (PFD.hom.hom.hom : M →ₗ[k] M)
      (fdRep_ofDistribMulAction_comm_apply PFD) ∧
    FDRep.resIndFDRepHomEquiv A B
        ((Action.res (FGModuleCat k) N.subtype).map PFD ≫ f) =
      PFD ≫ FDRep.resIndFDRepHomEquiv A B f ∧
    FDRep.indResFDRepHomEquiv A B (g_ind ≫ PFD) =
      FDRep.indResFDRepHomEquiv A B g_ind ≫ (Action.res (FGModuleCat k) N.subtype).map PFD ∧
    (FDRep.resIndFDRepHomEquiv A B
        ((Action.res (FGModuleCat k) N.subtype).map PFD ≫ f)).hom.hom.hom (g • m) =
      (FDRep.resIndFDRepHomEquiv A B f).hom.hom.hom (PTop.hom m) := by
  classical
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  intro X B PTop PFD
  have hX : ∀ n ∈ N, ∀ x : X.V, X.ρ n x = x := hM
  have heq : PTop = TauCeti.ofDiscreteModuleMap (PFD.hom.hom.hom : M →ₗ[k] M)
      (fdRep_ofDistribMulAction_comm_apply PFD) := by
    ext x; let xm : M := x
    change (finiteQuotientInvariantsProjector N hN X hX).hom x =
      (TauCeti.ofDiscreteModuleMap (PFD.hom.hom.hom : M →ₗ[k] M)
        (fdRep_ofDistribMulAction_comm_apply PFD)).hom xm
    have hPFD : PFD.hom.hom.hom xm = ((hN.unit⁻¹ : kˣ) : k) • ∑ q : G ⧸ N, B.ρ q.out xm :=
      finiteQuotientInvariantsProjectorFDRep_apply N hN B hM xm
    rw [TauCeti.ofDiscreteModuleMap_hom_apply, finiteQuotientInvariantsProjector_apply, hPFD]; rfl
  have hres : FDRep.resIndFDRepHomEquiv A B
      ((Action.res (FGModuleCat k) N.subtype).map PFD ≫ f) =
      PFD ≫ FDRep.resIndFDRepHomEquiv A B f := by
    rw [FDRep.resIndFDRepHomEquiv_apply, FDRep.resIndFDRepHomEquiv_apply,
      TauCeti.resIndFDRepAdjunction.homEquiv_naturality_left, Category.assoc]
  have hind : FDRep.indResFDRepHomEquiv A B (g_ind ≫ PFD) =
      FDRep.indResFDRepHomEquiv A B g_ind ≫ (Action.res (FGModuleCat k) N.subtype).map PFD := by
    rw [FDRep.indResFDRepHomEquiv_apply, FDRep.indResFDRepHomEquiv_apply, ← Category.assoc,
      TauCeti.indResFDRepAdjunction.homEquiv_naturality_right]
  refine ⟨heq, hres, hind, ?_⟩; rw [hres]
  have hP_eval : PFD.hom.hom.hom (g • m) = PTop.hom m := by
    let mx : X.V := m
    have hc : (finiteQuotientInvariantsProjector N hN X hX).hom (X.ρ g mx) =
        (finiteQuotientInvariantsProjector N hN X hX).hom mx := by
      rw [TopRep.hom_comm_apply]
      exact finiteQuotientInvariantsProjector_mem_invariants N hN X hX mx g
    have h1 : PTop.hom (g • m) = (TauCeti.ofDiscreteModuleMap (PFD.hom.hom.hom : M →ₗ[k] M)
        (fdRep_ofDistribMulAction_comm_apply PFD)).hom (g • m) := congrArg (·.hom (g • m)) heq
    have hPTop_eq : (finiteQuotientInvariantsProjector N hN X hX).hom (g • m) =
        PFD.hom.hom.hom (g • m) := h1.trans (TauCeti.ofDiscreteModuleMap_hom_apply _ _ (g • m))
    exact hPTop_eq.symm.trans
      ((congrArg _ (TauCeti.ofDiscreteModule_ρ_apply_apply g m).symm).trans hc)
  change (FDRep.resIndFDRepHomEquiv A B f).hom.hom.hom (PFD.hom.hom.hom (g • m)) = _
  rw [hP_eval]

end DiscreteAdjunctionCompat

/-! ### Section 3: Quantum `U_q(sl₂)` Biduality Intertwiners & Ladder-Module Compatibility -/

section UqSl2Biduality

variable {q : ℂ} [Fact (q ≠ 0)]

/-- **Natural equivariant intertwining for `TauCeti.UqSl2.doubleDualEquiv`.** -/
@[scoped simp]
theorem uqSl2_doubleDualEquiv_intertwiner_simp {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module (TauCeti.UqSl2 q) W]
    [IsScalarTower ℂ (TauCeti.UqSl2 q) W] [FiniteDimensional ℂ W]
    (f : V →ₗ[TauCeti.UqSl2 q] W) (a : TauCeti.UqSl2 q) (v : V) :
    (f.restrictScalars ℂ).dualMap.dualMap (TauCeti.UqSl2.doubleDualEquiv q V (a • v)) =
      (Algebra.lsmul ℂ ℂ W).hopfDual.hopfDual a (TauCeti.UqSl2.doubleDualEquiv q W (f v)) := by
  rw [LinearMap.uqSl2_doubleDualEquiv_natural, f.map_smul, TauCeti.UqSl2.doubleDualEquiv_smul]

/-- Inverse naturality of `TauCeti.UqSl2.doubleDualEquiv.symm`. -/
theorem uqSl2_doubleDualEquiv_symm_dualMap_dualMap {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module (TauCeti.UqSl2 q) W]
    [IsScalarTower ℂ (TauCeti.UqSl2 q) W] [FiniteDimensional ℂ W]
    (f : V →ₗ[TauCeti.UqSl2 q] W) (Φ : Module.Dual ℂ (Module.Dual ℂ V)) :
    f ((TauCeti.UqSl2.doubleDualEquiv q V).symm Φ) =
      (TauCeti.UqSl2.doubleDualEquiv q W).symm ((f.restrictScalars ℂ).dualMap.dualMap Φ) := by
  apply (TauCeti.UqSl2.doubleDualEquiv q W).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearMap.uqSl2_doubleDualEquiv_natural,
    LinearEquiv.apply_symm_apply]

/-- Conjugating a `UqSl2 q`-linear map `f` by `doubleDualEquiv` yields `dualMap.dualMap`. -/
theorem uqSl2_doubleDualEquiv_comp_conj {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module (TauCeti.UqSl2 q) W]
    [IsScalarTower ℂ (TauCeti.UqSl2 q) W] [FiniteDimensional ℂ W]
    (f : V →ₗ[TauCeti.UqSl2 q] W) :
    (TauCeti.UqSl2.doubleDualEquiv q W).toLinearMap ∘ₗ f.restrictScalars ℂ ∘ₗ
        (TauCeti.UqSl2.doubleDualEquiv q V).symm.toLinearMap =
      (f.restrictScalars ℂ).dualMap.dualMap := by
  ext Φ φ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply,
    uqSl2_doubleDualEquiv_symm_dualMap_dualMap, LinearEquiv.apply_symm_apply]

/-- For a `UqSl2 q`-endomorphism `p`, conjugation by `doubleDualEquiv` equals `dualMap.dualMap`. -/
theorem uqSl2_doubleDualEquiv_conj_end {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    (p : Module.End (TauCeti.UqSl2 q) V) :
    (TauCeti.UqSl2.doubleDualEquiv q V).conj (p.restrictScalars ℂ) =
      (p.restrictScalars ℂ).dualMap.dualMap :=
  uqSl2_doubleDualEquiv_comp_conj p

/-- `(doubleDualEquiv q V).symm` intertwines the double contragredient action. -/
theorem uqSl2_doubleDualEquiv_symm_hopfDual {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    (a : TauCeti.UqSl2 q) (Φ : Module.Dual ℂ (Module.Dual ℂ V)) :
    (TauCeti.UqSl2.doubleDualEquiv q V).symm
        ((Algebra.lsmul ℂ ℂ V).hopfDual.hopfDual a Φ) =
      a • (TauCeti.UqSl2.doubleDualEquiv q V).symm Φ := by
  apply (TauCeti.UqSl2.doubleDualEquiv q V).injective
  rw [LinearEquiv.apply_symm_apply, TauCeti.UqSl2.doubleDualEquiv_smul,
    LinearEquiv.apply_symm_apply]

/-- **Commutation of `doubleDualEquiv` with any `UqSl2 q`-equivariant idempotent projector**. -/
theorem uqSl2_doubleDualEquiv_idempotent_proj_compat {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    (p : Module.End (TauCeti.UqSl2 q) V) (hp : IsIdempotentElem p) :
    ((p.restrictScalars ℂ).dualMap.dualMap ∘ₗ
          (TauCeti.UqSl2.doubleDualEquiv q V).toLinearMap =
        (TauCeti.UqSl2.doubleDualEquiv q V).toLinearMap ∘ₗ p.restrictScalars ℂ) ∧
      IsIdempotentElem ((p.restrictScalars ℂ).dualMap.dualMap) ∧
      Submodule.map (TauCeti.UqSl2.doubleDualEquiv q V).toLinearMap
          (LinearMap.range (p.restrictScalars ℂ)) =
        LinearMap.range ((p.restrictScalars ℂ).dualMap.dualMap) := by
  have hcomm :
      (p.restrictScalars ℂ).dualMap.dualMap ∘ₗ (TauCeti.UqSl2.doubleDualEquiv q V).toLinearMap =
        (TauCeti.UqSl2.doubleDualEquiv q V).toLinearMap ∘ₗ p.restrictScalars ℂ := by
    ext v φ; exact congrArg (· φ) (LinearMap.uqSl2_doubleDualEquiv_natural p v)
  refine ⟨hcomm, ?_, ?_⟩
  · rw [IsIdempotentElem, Module.End.mul_eq_comp, LinearMap.dualMap_comp_dualMap,
      LinearMap.dualMap_comp_dualMap, ← LinearMap.restrictScalars_comp,
      ← Module.End.mul_eq_comp, hp.eq]
  · rw [← LinearMap.range_comp, ← hcomm, LinearMap.range_comp,
      LinearEquiv.range (TauCeti.UqSl2.doubleDualEquiv q V), Submodule.map_top]

/-- At generic `q`, every `UqSl2 q`-submodule `U` of a finite-dimensional module `V` admits an
equivariant idempotent projector compatible with `doubleDualEquiv`. -/
theorem uqSl2_exists_idempotent_proj_doubleDual_compat_of_isGeneric
    (hq : TauCeti.IsGenericQuantumParameter q) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    (U : Submodule (TauCeti.UqSl2 q) V) :
    ∃ p : Module.End (TauCeti.UqSl2 q) V,
      IsIdempotentElem p ∧ LinearMap.range p = U ∧
        ∀ v : V,
          (p.restrictScalars ℂ).dualMap.dualMap (TauCeti.UqSl2.doubleDualEquiv q V v) =
            TauCeti.UqSl2.doubleDualEquiv q V (p v) := by
  obtain ⟨K, hK⟩ := (TauCeti.UqSl2.isSemisimpleModule_of_finiteDimensional hq).exists_isCompl U
  let proj : V →ₗ[TauCeti.UqSl2 q] U := U.projectionOnto K hK
  let p : Module.End (TauCeti.UqSl2 q) V := U.subtype.comp proj
  refine ⟨p, ?_, ?_, fun v ↦ LinearMap.uqSl2_doubleDualEquiv_natural p v⟩
  · rw [IsIdempotentElem, Module.End.mul_eq_comp]; ext v
    exact congrArg Subtype.val (U.projectionOnto_apply_of_mem_left hK (Submodule.coe_mem (proj v)))
  · refine le_antisymm (by rintro _ ⟨v, rfl⟩; exact Submodule.coe_mem _) fun u hu ↦ ⟨u, ?_⟩
    exact congrArg Subtype.val (U.projectionOnto_apply_of_mem_left hK hu)

/-- **Weight-space scaling of `doubleDualEquiv`**. -/
theorem uqSl2_doubleDualEquiv_weightSpace_mul_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    {μ : ℂ} {v : V} (hv : v ∈ TauCeti.UqSl2.weightSpace q V μ) (φ : Module.Dual ℂ V) :
    μ * TauCeti.UqSl2.doubleDualEquiv q V v φ = φ v := by
  rw [TauCeti.UqSl2.doubleDualEquiv_apply, TauCeti.UqSl2.kInv_smul_of_mem_weightSpace hv,
    map_smul, smul_eq_mul]
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [TauCeti.UqSl2.weightSpace_zero, Submodule.mem_bot] at hv; simp [hv]
  · rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul]

/-- Explicit inverse-weight scaling on weight vectors: `doubleDualEquiv q V v φ = μ⁻¹ * φ v`. -/
theorem uqSl2_doubleDualEquiv_weightSpace_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    {μ : ℂ} {v : V} (hv : v ∈ TauCeti.UqSl2.weightSpace q V μ) (φ : Module.Dual ℂ V) :
    TauCeti.UqSl2.doubleDualEquiv q V v φ = μ⁻¹ * φ v := by
  rw [TauCeti.UqSl2.doubleDualEquiv_apply, TauCeti.UqSl2.kInv_smul_of_mem_weightSpace hv,
    map_smul, smul_eq_mul]

/-- Squared antipode conjugation identity in `TauCeti.UqSl2 q` using `(kUnit q)⁻¹`. -/
theorem uqSl2_antipode_antipode_kUnitInv (a : TauCeti.UqSl2 q) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a) =
      (((TauCeti.UqSl2.kUnit q)⁻¹ : (TauCeti.UqSl2 q)ˣ) : TauCeti.UqSl2 q) * a *
        ↑(((TauCeti.UqSl2.kUnit q)⁻¹ : (TauCeti.UqSl2 q)ˣ))⁻¹ := by
  rw [TauCeti.UqSl2.val_inv_kUnit, inv_inv, TauCeti.UqSl2.val_kUnit]
  exact TauCeti.UqSl2.antipode_antipode q a

/-- **Bridge between `TauCeti.UqSl2.doubleDualEquiv` and
`TauCeti.BialgebraModule.unitEvalEquiv`**. -/
theorem uqSl2_doubleDualEquiv_eq_unitEvalEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V] [FiniteDimensional ℂ V]
    (v : V) (ψ : TauCeti.BialgebraModule.Dual ℂ (TauCeti.UqSl2 q) V) :
    TauCeti.BialgebraModule.dualEquiv ℂ (TauCeti.UqSl2 q)
        (TauCeti.BialgebraModule.Dual ℂ (TauCeti.UqSl2 q) V)
        (TauCeti.BialgebraModule.unitEvalEquiv ℂ (TauCeti.UqSl2 q) V
          (TauCeti.UqSl2.kUnit q)⁻¹ uqSl2_antipode_antipode_kUnitInv v) ψ =
      TauCeti.UqSl2.doubleDualEquiv q V v
        (TauCeti.BialgebraModule.dualEquiv ℂ (TauCeti.UqSl2 q) V ψ) := by
  rw [TauCeti.BialgebraModule.dualEquiv_unitEvalEquiv_apply, TauCeti.UqSl2.doubleDualEquiv_apply,
    TauCeti.UqSl2.val_inv_kUnit]

/-- `LinearEquiv` form of `uqSl2_doubleDualEquiv_eq_unitEvalEquiv`. -/
theorem uqSl2_doubleDualEquiv_linearEquiv_eq_unitEvalEquiv {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module (TauCeti.UqSl2 q) V] [IsScalarTower ℂ (TauCeti.UqSl2 q) V]
    [FiniteDimensional ℂ V] :
    TauCeti.UqSl2.doubleDualEquiv q V =
      ((TauCeti.BialgebraModule.unitEvalEquiv ℂ (TauCeti.UqSl2 q) V
          (TauCeti.UqSl2.kUnit q)⁻¹ uqSl2_antipode_antipode_kUnitInv).restrictScalars ℂ).trans
        ((TauCeti.BialgebraModule.dualEquiv ℂ (TauCeti.UqSl2 q)
            (TauCeti.BialgebraModule.Dual ℂ (TauCeti.UqSl2 q) V)).trans
          (TauCeti.BialgebraModule.dualEquiv ℂ (TauCeti.UqSl2 q) V).symm.dualMap) := by
  ext v φ
  have h := uqSl2_doubleDualEquiv_eq_unitEvalEquiv v
    ((TauCeti.BialgebraModule.dualEquiv ℂ (TauCeti.UqSl2 q) V).symm φ)
  simpa only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.dualMap_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply] using h.symm

omit [Fact (q ≠ 0)] in
private theorem prod_zpow_range_sub_two_mul (hq : q ≠ 0) (m : ℕ) :
    (∏ t ∈ Finset.range m, q ^ ((m : ℤ) - 2 * (t : ℤ))) = q ^ (m : ℤ) := by
  have hsum : (∑ t ∈ Finset.range m, ((m : ℤ) - 2 * (t : ℤ))) = (m : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : (2 : ℤ) * ∑ t ∈ Finset.range m, (t : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      induction m with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    linarith
  have hprod (n : ℕ) (f : ℕ → ℤ) :
      (∏ t ∈ Finset.range n, q ^ f t) = q ^ (∑ t ∈ Finset.range n, f t) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, zpow_add₀ hq]
  rw [hprod m _, hsum]

/-- **Compatibility of `doubleDualEquiv` and `LadderModule.contragredientEquiv` via Schur's
lemma**. -/
theorem uqSl2_ladderModule_doubleDual_contragredient_intertwiner
    (hq : TauCeti.IsGenericQuantumParameter q) (m : ℕ) (ε : ℤˣ)
    (v : TauCeti.UqSl2.LadderModule q m ε) :
    (TauCeti.UqSl2.LadderModule.contragredientEquiv (q := q) (m := m) (ε := ε) hq).symm.dualMap
        (TauCeti.UqSl2.LadderModule.contragredientEquiv hq v) =
      ((-1 : ℂ) ^ m * (ε : ℂ) ^ (m + 1)) •
        TauCeti.UqSl2.doubleDualEquiv q (TauCeti.UqSl2.LadderModule q m ε) v := by
  let L := TauCeti.UqSl2.LadderModule q m ε
  let C := TauCeti.UqSl2.LadderModule.contragredientEquiv (q := q) (m := m) (ε := ε) hq
  let D := TauCeti.UqSl2.doubleDualEquiv q L
  let Tlin : L →ₗ[ℂ] L := D.symm.toLinearMap ∘ₗ C.symm.dualMap.toLinearMap ∘ₗ C.toLinearMap
  have hT_smul (a : TauCeti.UqSl2 q) (x : L) : Tlin (a • x) = a • Tlin x := by
    change D.symm (C.symm.dualMap (C (TauCeti.UqSl2.LadderModule.rep q m ε a x))) =
      a • D.symm (C.symm.dualMap (C x))
    rw [TauCeti.UqSl2.LadderModule.contragredientEquiv_intertwines]
    have hdual : C.symm.dualMap ((TauCeti.UqSl2.LadderModule.rep q m ε).hopfDual a (C x)) =
        (TauCeti.UqSl2.LadderModule.rep q m ε).hopfDual.hopfDual a (C.symm.dualMap (C x)) := by
      ext φ; simp only [LinearEquiv.dualMap_apply, AlgHom.hopfDual_apply]
      exact congrArg (C x) (TauCeti.UqSl2.LadderModule.contragredientEquiv_symm_intertwines hq
        (HopfAlgebra.antipode ℂ a) φ).symm
    have hrep_eq : (TauCeti.UqSl2.LadderModule.rep q m ε).hopfDual.hopfDual a =
        (Algebra.lsmul ℂ ℂ L).hopfDual.hopfDual a := by
      ext Φ φ; simp only [AlgHom.hopfDual_apply]; congr 1
    rw [hdual, hrep_eq, uqSl2_doubleDualEquiv_symm_hopfDual]
  let T : Module.End (TauCeti.UqSl2 q) L :=
    { toFun := Tlin, map_add' := Tlin.map_add, map_smul' := hT_smul }
  have hSchur (x : L) : T x = TauCeti.UqSl2.LadderModule.schurScalar T • x :=
    TauCeti.UqSl2.LadderModule.apply_eq_schurScalar_smul hq T x
  have hCm0 :
      C (TauCeti.UqSl2.LadderModule.vec q m ε m) (TauCeti.UqSl2.LadderModule.vec q m ε 0) =
        (-(ε : ℂ)) ^ m * q ^ (m : ℤ) := by
    rw [TauCeti.UqSl2.LadderModule.contragredientEquiv_vec_apply_vec, zero_add,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    have hprod : (∏ t ∈ Finset.range m, (-(ε : ℂ) * q ^ ((m : ℤ) - 2 * ((0 : ℤ) + (t : ℤ))) *
        TauCeti.quantumInteger q ((0 : ℤ) + (t : ℤ) + 1))) =
        ((-(ε : ℂ)) ^ m * q ^ (m : ℤ)) * TauCeti.quantumFactorial q m := by
      simp only [zero_add]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        prod_zpow_range_sub_two_mul hq.ne_zero m, TauCeti.quantumFactorial_def]
    rw [hprod, mul_left_comm, mul_assoc, inv_mul_cancel₀ (TauCeti.quantumFactorial_ne_zero hq m),
      mul_one]
  have hD_eval :
      D (TauCeti.UqSl2.LadderModule.vec q m ε 0) (C (TauCeti.UqSl2.LadderModule.vec q m ε m)) =
        (ε : ℂ) * (-(ε : ℂ)) ^ m := by
    rw [TauCeti.UqSl2.doubleDualEquiv_apply, TauCeti.UqSl2.LadderModule.kInv_smul_vec,
      map_smul, smul_eq_mul, hCm0, show (ε : ℂ) * q ^ (2 * (0 : ℤ) - (m : ℤ)) *
        ((-(ε : ℂ)) ^ m * q ^ (m : ℤ)) =
        (ε : ℂ) * (-(ε : ℂ)) ^ m * (q ^ (-(m : ℤ)) * q ^ (m : ℤ)) by ring_nf,
      ← zpow_add₀ hq.ne_zero, neg_add_cancel, zpow_zero, mul_one]
  have hC_eval : C.symm.dualMap (C (TauCeti.UqSl2.LadderModule.vec q m ε 0))
      (C (TauCeti.UqSl2.LadderModule.vec q m ε m)) = 1 := by
    simp only [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
    rw [TauCeti.UqSl2.LadderModule.contragredientEquiv_vec_zero, Module.Basis.coord_apply,
      TauCeti.UqSl2.LadderModule.basis_repr_vec, Fin.val_last,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hscalar :
      TauCeti.UqSl2.LadderModule.schurScalar T = (-1 : ℂ) ^ m * (ε : ℂ) ^ (m + 1) := by
    have hT0' := congrArg (fun Φ : Module.Dual ℂ (Module.Dual ℂ L) ↦
      Φ (C (TauCeti.UqSl2.LadderModule.vec q m ε m))) (D.apply_symm_apply
        (C.symm.dualMap (C (TauCeti.UqSl2.LadderModule.vec q m ε 0))))
    change D (T (TauCeti.UqSl2.LadderModule.vec q m ε 0))
      (C (TauCeti.UqSl2.LadderModule.vec q m ε m)) = _ at hT0'
    rw [hSchur _, map_smul, LinearMap.smul_apply, smul_eq_mul, hD_eval, hC_eval] at hT0'
    have hsign_sq : ((ε : ℂ) * (-(ε : ℂ)) ^ m) * ((-1 : ℂ) ^ m * (ε : ℂ) ^ (m + 1)) = 1 := by
      have heps : (ε : ℂ) * ε = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
      rw [neg_eq_neg_one_mul (ε : ℂ), mul_pow, pow_succ (ε : ℂ) m,
        show (ε : ℂ) * ((-1 : ℂ) ^ m * (ε : ℂ) ^ m) * ((-1 : ℂ) ^ m * ((ε : ℂ) ^ m * ε)) =
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((ε : ℂ) ^ m * ε ^ m) * (ε * ε) by ring,
        ← mul_pow, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, heps, one_pow]
      simp only [mul_one]
    simpa only [mul_assoc, hsign_sq, mul_one, one_mul] using
      congrArg (· * ((-1 : ℂ) ^ m * (ε : ℂ) ^ (m + 1))) hT0'
  have hTv : D (T v) = ((-1 : ℂ) ^ m * (ε : ℂ) ^ (m + 1)) • D v := by
    rw [hSchur v, hscalar, map_smul]
  exact (D.apply_symm_apply (C.symm.dualMap (C v))).symm.trans hTv

end UqSl2Biduality

/-! ### Section 4: Dihedral Monomial Artin Sum & Interoperability Witnesses -/

section Witnesses

/-- Reflection-parity linear character `DihedralGroup 4 →* ℚˣ`. -/
@[expose]
noncomputable def dihedralReflectionSignChar : DihedralGroup 4 →* ℚˣ where
  toFun g := match g with | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => -1
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]

@[simp]
theorem dihedralReflectionSignChar_r (i : ZMod 4) :
    (dihedralReflectionSignChar (DihedralGroup.r i) : ℚ) = 1 := rfl

@[simp]
theorem dihedralReflectionSignChar_sr (i : ZMod 4) :
    (dihedralReflectionSignChar (DihedralGroup.sr i) : ℚ) = -1 := rfl

/-- Alternating rotation character `dihedralRotations 4 →* ℚˣ` sending `r i` to `(-1)^i`. -/
noncomputable def dihedralRotParityChar : TauCeti.dihedralRotations 4 →* ℚˣ :=
  TauCeti.dihedralRotationChar (n := 4) (ζ := (-1 : ℚˣ)) (by decide)

@[simp]
theorem coe_dihedralRotParityChar_r (i : ZMod 4) :
    (dihedralRotParityChar ⟨DihedralGroup.r i, TauCeti.r_mem_dihedralRotations i⟩ : ℚ) =
      (-1 : ℚ) ^ i.val := by
  rw [dihedralRotParityChar, TauCeti.dihedralRotationChar_r, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]

/-- Trivial and sign `ℚ`-representations of `DihedralGroup 4` as a `Fin 2`-indexed family. -/
@[expose]
noncomputable def dihedralTopRepPair : Fin 2 → TopRep.{0} ℚ (DihedralGroup 4)
  | 0 => TopRep.of (ContRepresentation.trivial ℚ (DihedralGroup 4) ℚ)
  | 1 => TopRep.of <| ContRepresentation.ofMonoidHom
      { toFun := fun g ↦ (dihedralReflectionSignChar g : ℚ) • ContinuousLinearMap.id ℚ ℚ
        map_one' := by ext; simp
        map_mul' := fun a b ↦ by
          ext; simp only [map_mul, Units.val_mul, smul_apply, ContinuousLinearMap.id_apply,
            mul_apply_eq_comp, smul_eq_mul]; ring }

private def dihedralFourEquiv : DihedralGroup 4 ≃ ZMod 4 ⊕ ZMod 4 where
  toFun | DihedralGroup.r j => Sum.inl j | DihedralGroup.sr j => Sum.inr j
  invFun := Sum.elim DihedralGroup.r DihedralGroup.sr
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with j | j <;> rfl

private theorem character_indFDRep_dihedralRotations_r {k : Type*} [Field k]
    [NeZero (2 : k)] (ψ : TauCeti.dihedralRotations 4 →* kˣ) (i : ZMod 4) :
    (TauCeti.indFDRep (FDRep.ofLinearCharacter ψ)).character (DihedralGroup.r i) =
      (ψ ⟨DihedralGroup.r i, TauCeti.r_mem_dihedralRotations i⟩ : k) +
        (ψ ⟨DihedralGroup.r (-i), TauCeti.r_mem_dihedralRotations (-i)⟩ : k) := by
  classical
  have _ : Fintype (DihedralGroup 4) := Fintype.ofFinite _
  have hcard4 : (Nat.card (TauCeti.dihedralRotations 4) : k) = 4 := by
    rw [TauCeti.card_dihedralRotations]; norm_num
  have h4ne : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)
  rw [TauCeti.character_ind (hcard4 ▸ h4ne.isUnit) (FDRep.ofLinearCharacter ψ) _, hcard4]
  have hsum :
      (∑ x : DihedralGroup 4,
          if h : x⁻¹ * DihedralGroup.r i * x ∈ TauCeti.dihedralRotations 4 then
            (FDRep.ofLinearCharacter ψ).character ⟨x⁻¹ * DihedralGroup.r i * x, h⟩
          else 0) =
        (4 : k) * ((ψ ⟨DihedralGroup.r i, TauCeti.r_mem_dihedralRotations i⟩ : k) +
          (ψ ⟨DihedralGroup.r (-i), TauCeti.r_mem_dihedralRotations (-i)⟩ : k)) := by
    rw [Fintype.sum_equiv dihedralFourEquiv _ (Sum.elim
      (fun _ : ZMod 4 ↦ (ψ ⟨DihedralGroup.r i, TauCeti.r_mem_dihedralRotations i⟩ : k))
      (fun _ : ZMod 4 ↦ (ψ ⟨DihedralGroup.r (-i), TauCeti.r_mem_dihedralRotations (-i)⟩ : k)))
      fun x ↦ by
        cases x with
        | r j =>
          have hconj : (DihedralGroup.r j)⁻¹ * DihedralGroup.r i * DihedralGroup.r j =
              DihedralGroup.r i := by simp [DihedralGroup.inv_r, DihedralGroup.r_mul_r]
          rw [dite_eq_left (by rw [hconj]; exact TauCeti.r_mem_dihedralRotations i)]
          simp only [FDRep.char_ofLinearCharacter,
            dihedralFourEquiv]; congr 2; exact Subtype.ext hconj
        | sr j =>
          have hconj : (DihedralGroup.sr j)⁻¹ * DihedralGroup.r i * DihedralGroup.sr j =
              DihedralGroup.r (-i) := by
            simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
            congr 1; ring
          rw [dite_eq_left (by rw [hconj]; exact TauCeti.r_mem_dihedralRotations (-i))]
          simp only [FDRep.char_ofLinearCharacter,
            dihedralFourEquiv]; congr 2; exact Subtype.ext hconj]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]; ring
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]

private theorem dihedralRotations_four_sum {k : Type*} [Field k] (W : FDRep k (DihedralGroup 4)) :
    W.subgroupCharacterSum (TauCeti.dihedralRotations 4) =
      W.character (DihedralGroup.r 0) + W.character (DihedralGroup.r 1) +
        W.character (DihedralGroup.r 2) + W.character (DihedralGroup.r 3) := by
  let _ : Fintype (TauCeti.dihedralRotations 4) := Fintype.ofFinite _
  rw [FDRep.subgroupCharacterSum_eq_sum]
  let e : TauCeti.dihedralRotations 4 ≃ ZMod 4 :=
    (TauCeti.dihedralRotationsMulEquiv 4).toEquiv.trans Multiplicative.toAdd
  rw [Fintype.sum_equiv e _ (fun i : ZMod 4 ↦ W.character (DihedralGroup.r i)) fun x ↦ by
    have hcoe : ((e.symm (e x) : TauCeti.dihedralRotations 4) : DihedralGroup 4) = x :=
      congrArg Subtype.val (e.left_inv x)
    have hsymm : (e.symm (e x) : DihedralGroup 4) = DihedralGroup.r (e x) :=
      TauCeti.coe_dihedralRotationsMulEquiv_symm (Multiplicative.ofAdd (e x))
    rw [← hcoe, hsymm]]
  exact Fin.sum_univ_four fun i : ZMod 4 ↦ W.character (DihedralGroup.r i)

private theorem subgroupCharacterSum_zpowers_involution {k : Type*} [Field k]
    (W : FDRep k (DihedralGroup 4)) {x : DihedralGroup 4} (hx1 : x ≠ 1) (hx2 : x ^ 2 = 1) :
    W.subgroupCharacterSum (Subgroup.zpowers x) = W.character 1 + W.character x := by
  let C := Subgroup.zpowers x
  let _ : Fintype C := Fintype.ofFinite C
  rw [FDRep.subgroupCharacterSum_eq_sum]
  have hmem (g : DihedralGroup 4) : g ∈ C ↔ g = 1 ∨ g = x := by
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨?_, by rintro (rfl | rfl); exacts [⟨0, zpow_zero _⟩, ⟨1, zpow_one _⟩]⟩
    rintro ⟨n, rfl⟩; have hsq : x ^ (2 : ℤ) = 1 := by norm_cast
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, hsq, one_zpow]
    · right; rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  classical
  let e : C ≃ Bool :=
    { toFun := fun y ↦ decide (y.1 = 1)
      invFun := fun b ↦ if b then 1 else ⟨x, Subgroup.mem_zpowers x⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by rcases (hmem y).mp hy with rfl | rfl <;> simp [hx1])
      right_inv := fun b ↦ by cases b <;> simp [hx1] }
  rw [Fintype.sum_equiv e _ (fun b : Bool ↦ if b then W.character 1 else W.character x)
    fun ⟨y, hy⟩ ↦ by rcases (hmem y).mp hy with rfl | rfl <;> simp [e, hx1]]; simp

/-- **Dihedral monomial Artin character-sum witness.** -/
theorem dihedralMonomial_artinSum_witness :
    let W : FDRep ℂ (DihedralGroup 4) :=
      TauCeti.indFDRep (FDRep.ofLinearCharacter TauCeti.dihedralGroupFourRotationChar)
    W.IsMonomial ∧
      CategoryTheory.Simple W ∧
      Module.finrank ℂ W = 2 ∧
      W.ρ.ker = ⊥ ∧
      W.subgroupCharacterSum ⊥ = 2 ∧
      W.subgroupCharacterSum (TauCeti.dihedralRotations 4) = 0 ∧
      W.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))) = 0 ∧
      W.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4))) = 2 ∧
      W.subgroupCharacterSum ⊤ = 0 := by
  classical
  intro W
  have hmon : W.IsMonomial := ⟨TauCeti.dihedralRotations 4, inferInstance,
    TauCeti.dihedralGroupFourRotationChar, ⟨Iso.refl W⟩⟩
  have hker : W.ρ.ker = ⊥ := by
    dsimp only [W]
    rw [FDRep.ker_indFDRep_ofLinearCharacter,
      (MonoidHom.ker_eq_bot_iff _).mpr TauCeti.dihedralGroupFourRotationChar_injective,
      Subgroup.map_bot]
    exact le_bot_iff.mp (Subgroup.normalCore_le ⊥)
  have hr (i : ZMod 4) :
      W.character (DihedralGroup.r i) = Complex.I ^ i.val + Complex.I ^ (-i).val := by
    dsimp only [W]
    rw [character_indFDRep_dihedralRotations_r, TauCeti.coe_dihedralGroupFourRotationChar_r,
      TauCeti.coe_dihedralGroupFourRotationChar_r]
  have hsr (i : ZMod 4) : W.character (DihedralGroup.sr i) = 0 :=
    TauCeti.character_indFDRep_eq_zero_of_notMem _ (TauCeti.sr_notMem_dihedralRotations i)
  have h0 : W.character (DihedralGroup.r 0) = 2 := by rw [hr]; norm_num
  have h1 : W.character (DihedralGroup.r 1) = 0 := by
    rw [hr]; change Complex.I ^ 1 + Complex.I ^ 3 = 0; linear_combination Complex.I * Complex.I_sq
  have h2 : W.character (DihedralGroup.r 2) = -2 := by
    rw [hr]; change Complex.I ^ 2 + Complex.I ^ 2 = -2; rw [Complex.I_sq]; norm_num
  have h3 : W.character (DihedralGroup.r 3) = 0 := by
    rw [hr]; change Complex.I ^ 3 + Complex.I ^ 1 = 0; linear_combination Complex.I * Complex.I_sq
  have hbot : W.subgroupCharacterSum ⊥ = 2 := by
    let _ : Fintype (⊥ : Subgroup (DihedralGroup 4)) := Fintype.ofFinite _
    rw [FDRep.subgroupCharacterSum_eq_sum]
    have e : (⊥ : Subgroup (DihedralGroup 4)) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ 1, fun ⟨x, hx⟩ ↦ Subtype.ext (Subgroup.mem_bot.mp hx).symm, fun () ↦ rfl⟩
    rw [Fintype.sum_equiv e _ (fun _ ↦ W.character 1) fun x ↦ by rw [Subgroup.mem_bot.mp x.2],
      Fintype.sum_unique, DihedralGroup.one_def]; exact h0
  have hrot : W.subgroupCharacterSum (TauCeti.dihedralRotations 4) = 0 := by
    rw [dihedralRotations_four_sum, h0, h1, h2, h3]; norm_num
  have hr2 : W.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))) = 0 := by
    rw [subgroupCharacterSum_zpowers_involution W
      (by rw [DihedralGroup.one_def]; intro h; exact absurd (DihedralGroup.r.inj h) (by decide))
      (by rw [pow_two, DihedralGroup.r_mul_r]; rfl), DihedralGroup.one_def, h0, h2]; norm_num
  have hsr0 : W.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4))) = 2 := by
    rw [subgroupCharacterSum_zpowers_involution W (TauCeti.dihedralSr_ne_one (n := 4) 0)
      (by rw [pow_two, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def]),
      DihedralGroup.one_def, h0, hsr]; norm_num
  have htop : W.subgroupCharacterSum (⊤ : Subgroup (DihedralGroup 4)) = 0 := by
    let _ : Fintype (⊤ : Subgroup (DihedralGroup 4)) := Fintype.ofFinite _
    let _ : Fintype (DihedralGroup 4) := Fintype.ofFinite _
    rw [FDRep.subgroupCharacterSum_eq_sum,
      Fintype.sum_equiv (Subgroup.topEquiv.toEquiv.trans dihedralFourEquiv) _
        (Sum.elim (fun i : ZMod 4 ↦ W.character (DihedralGroup.r i))
          (fun i : ZMod 4 ↦ W.character (DihedralGroup.sr i)))
        fun ⟨x, _⟩ ↦ by cases x <;> rfl, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hsumr : (∑ i : ZMod 4, W.character (DihedralGroup.r i)) =
        W.character (DihedralGroup.r 0) + W.character (DihedralGroup.r 1) +
          W.character (DihedralGroup.r 2) + W.character (DihedralGroup.r 3) := Fin.sum_univ_four _
    rw [Finset.sum_eq_zero (fun i _ ↦ hsr i), add_zero, hsumr, h0, h1, h2, h3]; norm_num
  exact ⟨hmon, TauCeti.simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar,
    TauCeti.finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar,
    hker, hbot, hrot, hr2, hsr0, htop⟩

/-- **Rational dihedral monomial Artin determination witness.** -/
theorem dihedralRatMonomial_artinDetermination_witness :
    let W₁ : FDRep ℚ (DihedralGroup 4) :=
      TauCeti.indFDRep (FDRep.ofLinearCharacter (1 : TauCeti.dihedralRotations 4 →* ℚˣ))
    let W₁' : FDRep ℚ (DihedralGroup 4) :=
      FDRep.ofLinearCharacter (1 : DihedralGroup 4 →* ℚˣ) ⊞
        FDRep.ofLinearCharacter dihedralReflectionSignChar
    let W₂ : FDRep ℚ (DihedralGroup 4) :=
      TauCeti.indFDRep (FDRep.ofLinearCharacter dihedralRotParityChar)
    W₁.IsMonomial ∧ W₂.IsMonomial ∧
      (∀ C : Subgroup (DihedralGroup 4), IsCyclic C →
        W₁.subgroupCharacterSum C = W₁'.subgroupCharacterSum C) ∧
      Nonempty (W₁ ≅ W₁') ∧ W₁'.IsMonomial ∧
      W₁.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))) = 8 ∧
      W₂.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))) = 0 ∧
      IsEmpty (W₁ ≅ W₂) := by
  classical
  intro W₁ W₁' W₂
  have hmon1 : W₁.IsMonomial := ⟨TauCeti.dihedralRotations 4, inferInstance, 1, ⟨Iso.refl W₁⟩⟩
  have hmon2 : W₂.IsMonomial :=
    ⟨TauCeti.dihedralRotations 4, inferInstance, dihedralRotParityChar, ⟨Iso.refl W₂⟩⟩
  have hW1_char (g : DihedralGroup 4) : W₁.character g = W₁'.character g := by
    dsimp only [W₁, W₁']
    rw [FDRep.char_biprod, Pi.add_apply, FDRep.char_ofLinearCharacter, FDRep.char_ofLinearCharacter]
    cases g with
    | r i => rw [character_indFDRep_dihedralRotations_r, dihedralReflectionSignChar_r]; simp
    | sr i =>
      rw [TauCeti.character_indFDRep_eq_zero_of_notMem _ (TauCeti.sr_notMem_dihedralRotations i),
        dihedralReflectionSignChar_sr]; norm_num
  have hsum_eq (C : Subgroup (DihedralGroup 4)) (_ : IsCyclic C) :
      W₁.subgroupCharacterSum C = W₁'.subgroupCharacterSum C := by
    let _ : Fintype C := Fintype.ofFinite C
    rw [FDRep.subgroupCharacterSum_eq_sum, FDRep.subgroupCharacterSum_eq_sum]
    exact Finset.sum_congr rfl fun c _ ↦ hW1_char c.1
  have hiso : Nonempty (W₁ ≅ W₁') :=
    FDRep.nonempty_iso_of_subgroupCharacterSum_eq_cyclic W₁ W₁' hsum_eq
  have hmon1' : W₁'.IsMonomial := by obtain ⟨e⟩ := hiso; exact hmon1.of_iso e
  have hzpowers_r1 :
      Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4)) = TauCeti.dihedralRotations 4 := by
    apply le_antisymm
    · rw [Subgroup.zpowers_le]; exact TauCeti.r_mem_dihedralRotations 1
    · intro g hg; obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hg
      exact ⟨(i.val : ℤ), by fin_cases i <;> rfl⟩
  have hsum1 :
      W₁.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))) = 8 := by
    rw [hzpowers_r1, dihedralRotations_four_sum]
    have hconst (i : ZMod 4) : W₁.character (DihedralGroup.r i) = 2 := by
      dsimp only [W₁]; rw [character_indFDRep_dihedralRotations_r]; norm_num
    simp_rw [hconst]; norm_num
  have hsum2 :
      W₂.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))) = 0 := by
    rw [hzpowers_r1, dihedralRotations_four_sum]
    have hW2r (i : ZMod 4) :
        W₂.character (DihedralGroup.r i) = (-1 : ℚ) ^ i.val + (-1 : ℚ) ^ (-i).val := by
      dsimp only [W₂]; rw [character_indFDRep_dihedralRotations_r, coe_dihedralRotParityChar_r,
        coe_dihedralRotParityChar_r]
    simp_rw [hW2r]
    change (-1 : ℚ) ^ 0 + (-1) ^ 0 + ((-1) ^ 1 + (-1) ^ 3) +
      ((-1) ^ 2 + (-1) ^ 2) + ((-1) ^ 3 + (-1) ^ 1) = 0
    norm_num
  have hnoiso : IsEmpty (W₁ ≅ W₂) := ⟨fun e ↦ by
    have hseq : W₁.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))) =
        W₂.subgroupCharacterSum (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))) := by
      let _ : Fintype (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 4))) := Fintype.ofFinite _
      rw [FDRep.subgroupCharacterSum_eq_sum, FDRep.subgroupCharacterSum_eq_sum, FDRep.char_iso e]
    rw [hsum1, hsum2] at hseq; norm_num at hseq⟩
  exact ⟨hmon1, hmon2, hsum_eq, hiso, hmon1', hsum1, hsum2, hnoiso⟩

/-- **Nontrivial `TopRep.pi` finite-quotient Maschke projector witness**. -/
theorem topRep_pi_finiteQuotient_witness :
    let X := dihedralTopRepPair
    let N : Fin 2 → Subgroup (DihedralGroup 4) := fun i ↦ match i with
      | 0 => ⊤
      | 1 => TauCeti.dihedralRotations 4
    have hNorm : ∀ i, (N i).Normal := fun i ↦ by fin_cases i <;> infer_instance
    have hFin : ∀ i, (N i).FiniteIndex := fun i ↦ by fin_cases i <;> infer_instance
    have hUnit : ∀ i, IsUnit ((N i).index : ℚ) := fun i ↦ by
      fin_cases i <;> simp [N, TauCeti.index_dihedralRotations]
    have hTriv : ∀ i, ∀ n ∈ N i, ∀ x : (X i).V, (X i).ρ n x = x := fun i n hn x ↦ by
      fin_cases i
      · rfl
      · obtain ⟨j, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hn
        dsimp only [X, dihedralTopRepPair] at x ⊢
        change ((dihedralReflectionSignChar (DihedralGroup.r j) : ℚ) •
          ContinuousLinearMap.id ℚ ℚ) x = x
        rw [dihedralReflectionSignChar_r, one_smul, ContinuousLinearMap.id_apply]
    let P := @piFiniteQuotientInvariantsProjector ℚ _ _ (DihedralGroup 4) _ (Fin 2) X N hNorm hFin
      hUnit hTriv
    (∀ x : (TopRep.pi X).V,
        @IsOpen (DihedralGroup 4) ⊥ {g : DihedralGroup 4 | (TopRep.pi X).ρ g x = x}) ∧
      P ≫ P = P ∧ P ≠ 0 ∧ P ≠ 𝟙 (TopRep.pi X) ∧
      (∀ x : (TopRep.pi X).V, P.hom x ∈ (TopRep.pi X).ρ.invariants) ∧
      (P.hom (fun i ↦ match i with | 0 => (1 : ℚ) | 1 => (1 : ℚ)) 0 : ℚ) = (1 : ℚ) ∧
      (P.hom (fun i ↦ match i with | 0 => (1 : ℚ) | 1 => (1 : ℚ)) 1 : ℚ) = (0 : ℚ) := by
  intro X N hNorm hFin hUnit hTriv P
  have hopen (x : (TopRep.pi X).V) :
      @IsOpen (DihedralGroup 4) ⊥ {g : DihedralGroup 4 | (TopRep.pi X).ρ g x = x} := by
    let _ : TopologicalSpace (DihedralGroup 4) := ⊥
    have hdisc : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
    have hsep : SeparatelyContinuousMul (DihedralGroup 4) := inferInstance
    exact @topRep_pi_finiteQuotient_stabilizer_open ℚ _ _ (DihedralGroup 4) _ ⊥ hsep (Fin 2) _
      X N (fun i ↦ isOpen_discrete _) hTriv x
  let ones : (TopRep.pi X).V := fun i ↦ match i with | 0 => (1 : ℚ) | 1 => (1 : ℚ)
  have hP0 : (P.hom ones 0 : ℚ) = (1 : ℚ) := by
    rw [piFiniteQuotientInvariantsProjector_hom_apply]
    exact finiteQuotientInvariantsProjector_apply_of_mem_invariants (N 0) (hUnit 0) (X 0)
      (hTriv 0) fun _ ↦ rfl
  have hP1 : (P.hom ones 1 : ℚ) = (0 : ℚ) := by
    have hinv := piFiniteQuotientInvariantsProjector_mem_invariants X N hUnit hTriv ones
    have hsr := (topRep_pi_invariants_iff X _).mp hinv 1 (DihedralGroup.sr 0)
    let y : ℚ := P.hom ones 1
    have hsr' : ((-1 : ℚ) • ContinuousLinearMap.id ℚ ℚ) y = y := by
      simpa only [dihedralReflectionSignChar_sr] using
        (show ((dihedralReflectionSignChar (DihedralGroup.sr 0) : ℚ) •
            ContinuousLinearMap.id ℚ ℚ) y = y from hsr)
    rw [smul_apply, ContinuousLinearMap.id_apply, neg_smul, one_smul] at hsr'
    change y = (0 : ℚ); linarith
  have hne0 : P ≠ 0 := fun h0 ↦ by
    have hz := congrArg (fun φ : TopRep.pi X ⟶ TopRep.pi X ↦ (φ.hom ones 0 : ℚ)) h0
    rw [hP0, TopRep.hom_zero, ContIntertwiningMap.zero_apply] at hz
    exact one_ne_zero (show (1 : ℚ) = 0 from hz)
  have hne1 : P ≠ 𝟙 (TopRep.pi X) := fun h1 ↦ by
    have ho := congrArg (fun φ : TopRep.pi X ⟶ TopRep.pi X ↦ (φ.hom ones 1 : ℚ)) h1
    rw [hP1, TopRep.hom_id, ContIntertwiningMap.id_apply] at ho
    exact zero_ne_one (show (0 : ℚ) = 1 from ho)
  exact ⟨hopen, piFiniteQuotientInvariantsProjector_comp_self X N hUnit hTriv, hne0, hne1,
    piFiniteQuotientInvariantsProjector_mem_invariants X N hUnit hTriv, hP0, hP1⟩

/-- **Concrete `LadderModule 2 1 1` biduality and contragredient witness**. -/
theorem uqSl2_doubleDualEquiv_ladder_witness :
    let _ : Fact ((2 : ℂ) ≠ 0) := ⟨two_ne_zero⟩
    ∃ hq : TauCeti.IsGenericQuantumParameter (2 : ℂ),
      let L := TauCeti.UqSl2.LadderModule (2 : ℂ) 1 1
      let v₀ := TauCeti.UqSl2.LadderModule.vec (2 : ℂ) 1 1 0
      let v₁ := TauCeti.UqSl2.LadderModule.vec (2 : ℂ) 1 1 1
      let C := TauCeti.UqSl2.LadderModule.contragredientEquiv (q := (2 : ℂ)) (m := 1) (ε := 1) hq
      Module.finrank ℂ L = 2 ∧
        v₀ ∈ TauCeti.UqSl2.weightSpace (2 : ℂ) L 2 ∧
        (2 : ℂ) * TauCeti.UqSl2.doubleDualEquiv (2 : ℂ) L v₀ (C v₁) = C v₁ v₀ ∧
        TauCeti.UqSl2.doubleDualEquiv (2 : ℂ) L v₀ (C v₁) = -1 ∧
        C.symm.dualMap (C v₀) = -(TauCeti.UqSl2.doubleDualEquiv (2 : ℂ) L v₀) ∧
        TauCeti.UqSl2.doubleDualEquiv (2 : ℂ) L (TauCeti.UqSl2.f (2 : ℂ) • v₀) =
          (Algebra.lsmul ℂ ℂ L).hopfDual.hopfDual (TauCeti.UqSl2.f (2 : ℂ))
            (TauCeti.UqSl2.doubleDualEquiv (2 : ℂ) L v₀) := by
  let _ : Fact ((2 : ℂ) ≠ 0) := ⟨two_ne_zero⟩
  have hq : TauCeti.IsGenericQuantumParameter (2 : ℂ) := by
    rw [TauCeti.isGenericQuantumParameter_iff]; refine ⟨two_ne_zero, fun n hn hc ↦ ?_⟩
    have hnat : 2 ^ n = 1 := by exact_mod_cast hc
    have hlt : 1 < 2 ^ n := Nat.one_lt_pow hn.ne' (by decide); omega
  refine ⟨hq, ?_⟩; dsimp only
  let L := TauCeti.UqSl2.LadderModule (2 : ℂ) 1 1
  let v₀ := TauCeti.UqSl2.LadderModule.vec (2 : ℂ) 1 1 0
  let v₁ := TauCeti.UqSl2.LadderModule.vec (2 : ℂ) 1 1 1
  let C := TauCeti.UqSl2.LadderModule.contragredientEquiv (q := (2 : ℂ)) (m := 1) (ε := 1) hq
  have hdim : Module.finrank ℂ L = 2 := TauCeti.UqSl2.LadderModule.finrank_eq
  have hv₀ : v₀ ∈ TauCeti.UqSl2.weightSpace (2 : ℂ) L 2 := by
    dsimp only [L, v₀]
    rw [TauCeti.UqSl2.mem_weightSpace_iff, TauCeti.UqSl2.LadderModule.k_smul_vec]; norm_num
  have hmul := uqSl2_doubleDualEquiv_weightSpace_mul_apply hv₀ (C v₁)
  have hCv₁0 : C v₁ v₀ = -2 := by
    have h := TauCeti.UqSl2.LadderModule.contragredientEquiv_vec_apply_vec
      (q := (2 : ℂ)) (m := 1) (ε := 1) hq 1 0
    simp only [Nat.cast_one, Nat.cast_zero, zero_add, Finset.prod_range_one,
      TauCeti.quantumFactorial_one, TauCeti.quantumInteger_one hq.sub_inv_ne_zero,
      Units.val_one, Int.cast_one, inv_one, one_mul, mul_one, ite_true] at h
    norm_num at h; exact h
  have heval : TauCeti.UqSl2.doubleDualEquiv (2 : ℂ) L v₀ (C v₁) = -1 := by
    rw [hCv₁0] at hmul; linear_combination hmul / 2
  have hsign : C.symm.dualMap (C v₀) = -(TauCeti.UqSl2.doubleDualEquiv (2 : ℂ) L v₀) := by
    simpa only [pow_one, Units.val_one, Int.cast_one, one_pow, mul_one, neg_smul, one_smul]
      using uqSl2_ladderModule_doubleDual_contragredient_intertwiner hq 1 1 v₀
  have hf : TauCeti.UqSl2.doubleDualEquiv (2 : ℂ) L (TauCeti.UqSl2.f (2 : ℂ) • v₀) =
      (Algebra.lsmul ℂ ℂ L).hopfDual.hopfDual (TauCeti.UqSl2.f (2 : ℂ))
        (TauCeti.UqSl2.doubleDualEquiv (2 : ℂ) L v₀) :=
    @TauCeti.UqSl2.doubleDualEquiv_smul (2 : ℂ) ⟨two_ne_zero⟩ L _ _ _ _ _
      (TauCeti.UqSl2.f (2 : ℂ)) v₀
  exact ⟨hdim, hv₀, hmul, heval, hsign, hf⟩

end Witnesses

end RepresentationTheory.ArtinTopRepUqDualInterop
