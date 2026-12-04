module

public import PaperLib.GroupTheory.Amenable.CompactFixedPoint
public import PaperLib.GroupTheory.Amenable.PestovOrder
public import PaperLib.ModelTheory.Fraisse.NesetrilRodl
public import PaperLib.ModelTheory.Fraisse.RamseyTransfer
public import Mathlib.ModelTheory.Order
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Algebra.Group.Perm

/-!
# The Kechris–Pestov–Todorčević (KPT) Correspondence

This module formalizes the Kechris–Pestov–Todorčević correspondence under standard Lean axioms for
locally finite ultrahomogeneous first-order structures over arbitrary languages and universes.

First, we equip the automorphism group `M ≃[L] M` of any `L`-structure `M` with its
pointwise-convergence topology induced from `_root_.Equiv.Perm M` (with the discrete topology on
`M`, independent of any ambient topology on `M`), prove that `g ↦ g.toEquiv` is a closed embedding,
establish continuity of point evaluation and group operations (`T2Space`, `IsTopologicalGroup`, and
`PolishSpace` for countable `M`), characterize the open/closed pointwise stabilizer basis
(`Equiv.fixingSubgroup`), and lift conjugations and `∅`-definable expansions to topological group
isomorphisms (`ContinuousMulEquiv`).

Second, we prove both directions of the KPT correspondence:
- `IsLocallyFiniteStructure.isExtremelyAmenable_aut_of_isRamseyClass` via the finite-oscillation
  criterion `TauCeti.isExtremelyAmenable_iff_forall_finset_exists_oscillation`;
- `IsUltrahomogeneous.isRamseyClass_age_of_isExtremelyAmenable` via the compact Hausdorff space of
  `r`-colorings `(A ↪[L] M) → Fin r`, the closed `G`-invariant locus of bad colorings (nonempty by
  the finite intersection property on finitely generated substructures), and
  `TopologicalGroup.IsExtremelyAmenable.exists_fixedPoint`.

Third, we introduce substructure copies `SubstructureCopy L A B` (`\binom{B}{A}`), the substructure
partition arrow `SubstructurePartitionArrow`, and `IsSubstructureRamseyClass`, show their
equivalence with `PartitionArrow` and `IsRamseyClass` under rigidity (`Subsingleton (A ≃[L] A)`),
prove rigidity for finite strictly linearly ordered structures (`IsLinearlyOrderedRel`), and
deduce the KPT equivalence for rigid and linearly ordered Fraïssé limits together with concrete
witnesses on `(ℚ, ≤)` and `(ℕ, Language.empty)`.

## Main declarations

- `PaperLib.FirstOrder.Language.Equiv.instTopologicalSpace`,
  `PaperLib.FirstOrder.Language.Equiv.isEmbedding_toEquiv`,
  `PaperLib.FirstOrder.Language.Equiv.isClosedEmbedding_toEquiv`,
  `PaperLib.FirstOrder.Language.Equiv.continuous_apply`,
  `PaperLib.FirstOrder.Language.Equiv.continuous_inv_apply`,
  `PaperLib.FirstOrder.Language.Equiv.continuous_iff_apply`,
  `PaperLib.FirstOrder.Language.Equiv.instT2Space`,
  `PaperLib.FirstOrder.Language.Equiv.instIsTopologicalGroup`,
  `PaperLib.FirstOrder.Language.Equiv.instPolishSpace`,
  `PaperLib.FirstOrder.Language.Equiv.fixingSubgroup`,
  `PaperLib.FirstOrder.Language.Equiv.isClosed_fixingSubgroup`,
  `PaperLib.FirstOrder.Language.Equiv.isOpen_fixingSubgroup`,
  `PaperLib.FirstOrder.Language.Equiv.hasBasis_nhds_one_fixingSubgroup`,
  `PaperLib.FirstOrder.Language.Equiv.hasBasis_nhds_one_fixingSubgroup_finset`,
  `PaperLib.FirstOrder.Language.Equiv.continuousMulEquivCongr`,
  `PaperLib.FirstOrder.Language.autContinuousMulEquivOfDefinable`:
  pointwise-convergence topology on `M ≃[L] M`, stabilizer basis, and topological group
  isomorphism transfer.
- `PaperLib.FirstOrder.Language.IsLocallyFiniteStructure.isExtremelyAmenable_aut_of_isRamseyClass`,
  `PaperLib.FirstOrder.Language.IsUltrahomogeneous.isRamseyClass_age_of_isExtremelyAmenable`,
  `PaperLib.FirstOrder.Language.isExtremelyAmenable_aut_iff_isRamseyClass`,
  `PaperLib.FirstOrder.Language.IsFraisseLimit.isExtremelyAmenable_aut_iff_isRamseyClass`:
  bidirectional KPT correspondence.
- `PaperLib.FirstOrder.Language.SubstructureCopy`,
  `PaperLib.FirstOrder.Language.SubstructureCopy.ofEmbedding`,
  `PaperLib.FirstOrder.Language.SubstructureCopy.map`,
  `PaperLib.FirstOrder.Language.SubstructurePartitionArrow`,
  `PaperLib.FirstOrder.Language.IsSubstructureRamseyClass`,
  `PaperLib.FirstOrder.Language.partitionArrow_implies_substructurePartitionArrow`,
  `PaperLib.FirstOrder.Language.substructurePartitionArrow_iff_partitionArrow`,
  `PaperLib.FirstOrder.Language.isSubstructureRamseyClass_iff_isRamseyClass_of_rigid`,
  `PaperLib.FirstOrder.Language.subsingleton_equiv_of_isLinearlyOrderedRel`, and (in
  `PaperLib.FirstOrder.Language`)
  `IsFraisseLimit.isExtremelyAmenable_aut_iff_isSubstructureRamseyClass_of_rigid`,
  `IsFraisseLimit.isExtremelyAmenable_aut_iff_isSubstructureRamseyClass_of_isLinearlyOrderedRel`:
  substructure-copy Ramsey property, rigidity equivalence, and Fraïssé specialization.
- `PaperLib.FirstOrder.Language.isExtremelyAmenable_aut_rat_order`,
  `PaperLib.FirstOrder.Language.not_isExtremelyAmenable_aut_nat_empty`:
  concrete positive and negative dynamical witnesses.
-/

public section

universe u v u' v' w w₁ w₂ w₃

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure
  _root_.CategoryTheory _root_.Filter _root_.Function _root_.Set _root_.Topology
open scoped _root_.BoundedContinuousFunction PaperLib.FirstOrder.Language.AutGroup

/-! ### 1. Pointwise Topology on First-Order Automorphism Groups -/

section AutomorphismTopology

/-- Scoped pointwise-convergence topology on the first-order automorphism group `M ≃[L] M`, induced
from `_root_.Equiv.Perm M` equipped with the discrete topology on `M` (independent of any ambient
topology on `M`). Activate via `open scoped PaperLib.FirstOrder.Language.AutTopology`. -/
@[expose, instance_reducible]
def Equiv.instTopologicalSpace (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    TopologicalSpace (M ≃[L] M) :=
  let _ : TopologicalSpace M := ⊥
  TopologicalSpace.induced (fun g : M ≃[L] M ↦ g.toEquiv) _root_.Equiv.Perm.instTopologicalSpace

namespace AutTopology
attribute [scoped instance] PaperLib.FirstOrder.Language.Equiv.instTopologicalSpace
end AutTopology

open scoped PaperLib.FirstOrder.Language.AutTopology

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The forgetful map `g ↦ g.toEquiv` is a topological embedding into `_root_.Equiv.Perm M`
equipped with the discrete topology on `M`. -/
theorem Equiv.isEmbedding_toEquiv :
    @Topology.IsEmbedding (M ≃[L] M) (_root_.Equiv.Perm M) _
      (@_root_.Equiv.Perm.instTopologicalSpace M ⊥) (fun g : M ≃[L] M ↦ g.toEquiv) :=
  let _ : TopologicalSpace M := ⊥
  ⟨⟨rfl⟩, fun _ _ h ↦ _root_.FirstOrder.Language.Equiv.ext fun x ↦ _root_.Equiv.congr_fun h x⟩

/-- The forgetful map `g ↦ g.toEquiv` is a closed topological embedding into `_root_.Equiv.Perm M`
equipped with the discrete topology on `M`. -/
theorem Equiv.isClosedEmbedding_toEquiv :
    @Topology.IsClosedEmbedding (M ≃[L] M) (_root_.Equiv.Perm M) _
      (@_root_.Equiv.Perm.instTopologicalSpace M ⊥) (fun g : M ≃[L] M ↦ g.toEquiv) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  refine ⟨Equiv.isEmbedding_toEquiv, ?_⟩
  have hrange :
      Set.range (fun g : M ≃[L] M ↦ g.toEquiv) =
        (⋂ (n : ℕ) (f : L.Functions n) (x : Fin n → M),
          {σ : _root_.Equiv.Perm M |
            σ (Structure.funMap f x) = Structure.funMap f (σ ∘ x)}) ∩
        (⋂ (n : ℕ) (R : L.Relations n) (x : Fin n → M),
          {σ : _root_.Equiv.Perm M |
            Structure.RelMap R (σ ∘ x) ↔ Structure.RelMap R x}) := by
    ext σ
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨fun n f x ↦ g.map_fun f x, fun n R x ↦ g.map_rel R x⟩
    · rintro ⟨hfun, hrel⟩
      refine ⟨{ toEquiv := σ
                map_fun' := @fun n f x ↦ by
                  simpa [_root_.Equiv.toFun_as_coe] using hfun n f x
                map_rel' := @fun n R x ↦ by
                  simpa [_root_.Equiv.toFun_as_coe] using hrel n R x }, rfl⟩
  rw [hrange]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun n ↦ isClosed_iInter fun f ↦ isClosed_iInter fun x ↦ ?_
    have hcont1 : Continuous (fun σ : _root_.Equiv.Perm M ↦ σ (Structure.funMap f x)) :=
      _root_.Equiv.Perm.continuous_apply _
    have hcont2 : Continuous (fun σ : _root_.Equiv.Perm M ↦ Structure.funMap f (σ ∘ x)) :=
      continuous_of_discreteTopology.comp
        (continuous_pi fun i ↦ _root_.Equiv.Perm.continuous_apply (x i))
    exact isClosed_eq hcont1 hcont2
  · refine isClosed_iInter fun n ↦ isClosed_iInter fun R ↦ isClosed_iInter fun x ↦ ?_
    have hcont : Continuous (fun σ : _root_.Equiv.Perm M ↦ fun i : Fin n ↦ σ (x i)) :=
      continuous_pi fun i ↦ _root_.Equiv.Perm.continuous_apply (x i)
    exact (isClosed_discrete {y : Fin n → M | Structure.RelMap R y ↔ Structure.RelMap R x}).preimage
      hcont

/-- Point evaluation `g ↦ g a` is continuous from `M ≃[L] M` to `M` with the discrete topology. -/
theorem Equiv.continuous_apply (a : M) :
    @Continuous (M ≃[L] M) M _ ⊥ (fun g ↦ g a) :=
  let _ : TopologicalSpace M := ⊥
  (_root_.Equiv.Perm.continuous_apply a).comp Equiv.isEmbedding_toEquiv.continuous

/-- Inverse point evaluation `g ↦ g⁻¹ a` is continuous from `M ≃[L] M` to `M` with the discrete
topology. -/
theorem Equiv.continuous_inv_apply (a : M) :
    @Continuous (M ≃[L] M) M _ ⊥ (fun g ↦ g⁻¹ a) :=
  let _ : TopologicalSpace M := ⊥
  (_root_.Equiv.Perm.continuous_inv_apply a).comp Equiv.isEmbedding_toEquiv.continuous

/-- A map into `M ≃[L] M` is continuous if and only if every point evaluation into discrete `M` is
continuous. -/
theorem Equiv.continuous_iff_apply {X : Type*} [TopologicalSpace X] {f : X → M ≃[L] M} :
    Continuous f ↔ ∀ a : M, @Continuous X M _ ⊥ (fun x ↦ f x a) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  rw [Equiv.isEmbedding_toEquiv.continuous_iff]
  exact _root_.Equiv.Perm.continuous_iff_apply

/-- The pointwise-convergence topology on `M ≃[L] M` is Hausdorff (scoped in
`PaperLib.FirstOrder.Language.AutTopology`). -/
theorem Equiv.instT2Space : T2Space (M ≃[L] M) :=
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  Equiv.isEmbedding_toEquiv.t2Space

/-- `M ≃[L] M` is a topological group in the pointwise-convergence topology (scoped in
`PaperLib.FirstOrder.Language.AutTopology`). -/
theorem Equiv.instIsTopologicalGroup : IsTopologicalGroup (M ≃[L] M) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  exact
    { continuous_mul := Equiv.continuous_iff_apply.2 fun a ↦ by
        change Continuous (fun p : (M ≃[L] M) × (M ≃[L] M) ↦ p.1 (p.2 a))
        have heval : Continuous (fun q : (M ≃[L] M) × M ↦ q.1 q.2) :=
          continuous_prod_of_discrete_right.2 fun b ↦ Equiv.continuous_apply b
        exact heval.comp (continuous_fst.prodMk ((Equiv.continuous_apply a).comp continuous_snd))
      continuous_inv := Equiv.continuous_iff_apply.2 fun a ↦ Equiv.continuous_inv_apply a }

/-- When `M` is countable, `M ≃[L] M` is a Polish space in the pointwise-convergence topology
(scoped in `PaperLib.FirstOrder.Language.AutTopology`). -/
theorem Equiv.instPolishSpace [Countable M] : PolishSpace (M ≃[L] M) :=
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  Equiv.isClosedEmbedding_toEquiv.polishSpace

namespace AutTopology
attribute [scoped instance] PaperLib.FirstOrder.Language.Equiv.instT2Space
  PaperLib.FirstOrder.Language.Equiv.instIsTopologicalGroup
  PaperLib.FirstOrder.Language.Equiv.instPolishSpace
end AutTopology

open scoped PaperLib.FirstOrder.Language.AutTopology

variable (L M) in
/-- Pointwise stabilizer subgroup of a subset `s : Set M` in `M ≃[L] M`. -/
@[expose]
def Equiv.fixingSubgroup (s : Set M) : Subgroup (M ≃[L] M) where
  carrier := {g : M ≃[L] M | ∀ x ∈ s, g x = x}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x hx := by rw [Equiv.mul_apply, hh x hx, hg x hx]
  inv_mem' {g} hg x hx := by
    rw [Equiv.inv_apply]
    change g.toEquiv.symm x = x
    rw [g.toEquiv.symm_apply_eq]
    exact (hg x hx).symm

variable (L M) in
/-- Definitional carrier formula for `PaperLib.FirstOrder.Language.Equiv.fixingSubgroup`. -/
theorem Equiv.fixingSubgroup_def (s : Set M) :
    (Equiv.fixingSubgroup L M s : Set (M ≃[L] M)) = {g : M ≃[L] M | ∀ x ∈ s, g x = x} := rfl

@[grind =]
theorem Equiv.mem_fixingSubgroup_iff {s : Set M} {g : M ≃[L] M} :
    g ∈ Equiv.fixingSubgroup L M s ↔ ∀ x ∈ s, g x = x := Iff.rfl

private theorem preimage_perm_fixingSubgroup (s : Set M) :
    (fun g : M ≃[L] M ↦ g.toEquiv) ⁻¹'
        (_root_.fixingSubgroup (_root_.Equiv.Perm M) s : Set (_root_.Equiv.Perm M)) =
      (Equiv.fixingSubgroup L M s : Set (M ≃[L] M)) := by
  ext g
  simp only [Set.mem_preimage, SetLike.mem_coe, _root_.mem_fixingSubgroup_iff,
    _root_.Equiv.Perm.smul_def, Equiv.mem_fixingSubgroup_iff]
  rfl

/-- Every pointwise stabilizer `Equiv.fixingSubgroup L M s` is closed in `M ≃[L] M`. -/
theorem Equiv.isClosed_fixingSubgroup (s : Set M) :
    IsClosed (Equiv.fixingSubgroup L M s : Set (M ≃[L] M)) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  rw [← preimage_perm_fixingSubgroup s]
  exact (_root_.Equiv.Perm.isClosed_fixingSubgroup s).preimage Equiv.isEmbedding_toEquiv.continuous

/-- Every pointwise stabilizer `Equiv.fixingSubgroup L M s` of a finite set `s` is open in
`M ≃[L] M`. -/
theorem Equiv.isOpen_fixingSubgroup {s : Set M} (hs : s.Finite) :
    IsOpen (Equiv.fixingSubgroup L M s : Set (M ≃[L] M)) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  rw [← preimage_perm_fixingSubgroup s]
  exact (_root_.Equiv.Perm.isOpen_fixingSubgroup hs).preimage Equiv.isEmbedding_toEquiv.continuous

/-- Pointwise stabilizers of finite sets form a neighborhood basis at `1` in `M ≃[L] M`. -/
theorem Equiv.hasBasis_nhds_one_fixingSubgroup :
    (𝓝 (1 : M ≃[L] M)).HasBasis (fun s : Set M ↦ s.Finite)
      (fun s ↦ (Equiv.fixingSubgroup L M s : Set (M ≃[L] M))) := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  rw [Equiv.isEmbedding_toEquiv.isInducing.nhds_eq_comap]
  change (Filter.comap (fun g : M ≃[L] M ↦ g.toEquiv) (𝓝 (1 : _root_.Equiv.Perm M))).HasBasis _ _
  convert (_root_.Equiv.Perm.hasBasis_nhds_one_fixingSubgroup (α := M)).comap
    (fun g : M ≃[L] M ↦ g.toEquiv) using 1
  funext s
  exact (preimage_perm_fixingSubgroup s).symm

/-- Pointwise stabilizers of `Finset M`s form a neighborhood basis at `1` in `M ≃[L] M`. -/
theorem Equiv.hasBasis_nhds_one_fixingSubgroup_finset :
    (𝓝 (1 : M ≃[L] M)).HasBasis (fun _ : Finset M ↦ True)
      (fun s ↦ (Equiv.fixingSubgroup L M (s : Set M) : Set (M ≃[L] M))) := by
  rw [Filter.hasBasis_iff]
  intro t
  rw [Equiv.hasBasis_nhds_one_fixingSubgroup.mem_iff]
  constructor
  · rintro ⟨s, hs, hsub⟩
    refine ⟨hs.toFinset, trivial, ?_⟩
    simpa [hs.coe_toFinset] using hsub
  · rintro ⟨s, -, hsub⟩
    exact ⟨(s : Set M), s.finite_toSet, hsub⟩

end AutomorphismTopology

open scoped PaperLib.FirstOrder.Language.AutTopology

section TopologicalGroupTransfer

/-- Conjugation by an `L`-isomorphism `e : M ≃[L] N` induces a topological group isomorphism
`(M ≃[L] M) ≃ₜ* (N ≃[L] N)` in the pointwise-convergence topologies. -/
@[expose]
def Equiv.continuousMulEquivCongr {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    (M ≃[L] M) ≃ₜ* (N ≃[L] N) where
  toFun g := e.comp (g.comp e.symm)
  invFun h := e.symm.comp (h.comp e)
  left_inv g := _root_.FirstOrder.Language.Equiv.ext fun x ↦ by simp
  right_inv h := _root_.FirstOrder.Language.Equiv.ext fun y ↦ by simp
  map_mul' g₁ g₂ := _root_.FirstOrder.Language.Equiv.ext fun y ↦ by simp
  continuous_toFun := Equiv.continuous_iff_apply.2 fun b ↦ by
    let _ : TopologicalSpace N := ⊥
    have : DiscreteTopology N := ⟨rfl⟩
    refine continuous_discrete_rng.2 fun y ↦ ?_
    have hpre :
        (fun g : M ≃[L] M ↦ (e.comp (g.comp e.symm)) b) ⁻¹' {y} =
          (fun g : M ≃[L] M ↦ g (e.symm b)) ⁻¹' {e.symm y} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff,
        _root_.FirstOrder.Language.Equiv.comp_apply]
      exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
    rw [hpre]
    let _ : TopologicalSpace M := ⊥
    exact (@isOpen_discrete M ⊥ ⟨rfl⟩ {e.symm y}).preimage (Equiv.continuous_apply (e.symm b))
  continuous_invFun := Equiv.continuous_iff_apply.2 fun a ↦ by
    let _ : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    refine continuous_discrete_rng.2 fun x ↦ ?_
    have hpre :
        (fun h : N ≃[L] N ↦ (e.symm.comp (h.comp e)) a) ⁻¹' {x} =
          (fun h : N ≃[L] N ↦ h (e a)) ⁻¹' {e x} := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff,
        _root_.FirstOrder.Language.Equiv.comp_apply]
      exact ⟨fun hh ↦ by rw [← hh, e.apply_symm_apply], fun hh ↦ by rw [hh, e.symm_apply_apply]⟩
    rw [hpre]
    let _ : TopologicalSpace N := ⊥
    exact (@isOpen_discrete N ⊥ ⟨rfl⟩ {e x}).preimage (Equiv.continuous_apply (e a))

@[simp, grind =]
theorem Equiv.continuousMulEquivCongr_apply {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (g : M ≃[L] M) (y : N) :
    Equiv.continuousMulEquivCongr e g y = e (g (e.symm y)) := rfl

@[simp, grind =]
theorem Equiv.continuousMulEquivCongr_symm_apply {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (h : N ≃[L] N) (x : M) :
    (Equiv.continuousMulEquivCongr e).symm h x = e.symm (h (e x)) := rfl

/-- Topological group isomorphism `(M ≃[L₁] M) ≃ₜ* (M ≃[L₂] M)` for `∅`-definable expansions
along `φ : L₁ →ᴸ L₂`. -/
@[expose]
def autContinuousMulEquivOfDefinable {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}} {M : Type w}
    [Language.Structure L₁ M] [Language.Structure L₂ M] (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x}) :
    (M ≃[L₁] M) ≃ₜ* (M ≃[L₂] M) where
  toMulEquiv := autMulEquivOfDefinable φ hfun hrel
  continuous_toFun := Equiv.continuous_iff_apply.2 fun a ↦ Equiv.continuous_apply a
  continuous_invFun := Equiv.continuous_iff_apply.2 fun a ↦ Equiv.continuous_apply a

@[simp, grind =]
theorem autContinuousMulEquivOfDefinable_apply {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    {M : Type w} [Language.Structure L₁ M] [Language.Structure L₂ M] (φ : L₁ →ᴸ L₂)
    [φ.IsExpansionOn M]
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x})
    (g : M ≃[L₁] M) (x : M) :
    autContinuousMulEquivOfDefinable φ hfun hrel g x = g x := rfl

@[simp, grind =]
theorem autContinuousMulEquivOfDefinable_symm_apply {L₁ : Language.{u, v}}
    {L₂ : Language.{u', v'}} {M : Type w} [Language.Structure L₁ M] [Language.Structure L₂ M]
    (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (hfun : ∀ {n : ℕ} (F : L₂.Functions n),
      IsEmptyDefinableFun L₁ (@Structure.funMap L₂ M _ n F))
    (hrel : ∀ {n : ℕ} (R : L₂.Relations n),
      (∅ : Set M).Definable L₁ {x : Fin n → M | @Structure.RelMap L₂ M _ n R x})
    (g : M ≃[L₂] M) (x : M) :
    (autContinuousMulEquivOfDefinable φ hfun hrel).symm g x = g x := rfl

end TopologicalGroupTransfer

/-! ### 2. Bidirectional Kechris–Pestov–Todorčević Correspondence -/

section KPTCorrespondence

/-- **KPT Correspondence (Ramsey $\implies$ Extreme Amenability)**: if `M` is locally finite and
ultrahomogeneous in `L` and `L.age M` is a Ramsey class, then `M ≃[L] M` is extremely amenable in
the pointwise-convergence topology. -/
theorem IsLocallyFiniteStructure.isExtremelyAmenable_aut_of_isRamseyClass
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hlf : IsLocallyFiniteStructure L M) (hUH : L.IsUltrahomogeneous M)
    (hram : IsRamseyClass (L.age M)) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) := by
  classical
  refine TauCeti.isExtremelyAmenable_iff_forall_finset_exists_oscillation.2 fun F S ε hε ↦ ?_
  have hU_mem : {u : M ≃[L] M | ∀ f ∈ S, ∀ z : M ≃[L] M,
      ‖(f : (M ≃[L] M) →ᵇ ℂ) (u * z) - (f : (M ≃[L] M) →ᵇ ℂ) z‖ < ε / 6} ∈
        𝓝 (1 : M ≃[L] M) := by
    have hfin : ∀ f ∈ S, ∀ᶠ u in 𝓝 (1 : M ≃[L] M), ∀ z : M ≃[L] M,
        ‖(f : (M ≃[L] M) →ᵇ ℂ) (u * z) - (f : (M ≃[L] M) →ᵇ ℂ) z‖ < ε / 6 :=
      fun f _ ↦ TauCeti.mem_complexUCB_iff.mp f.2 (ε / 6) (by positivity)
    exact (Filter.eventually_all_finset S).mpr hfin
  obtain ⟨s₀, -, hs₀U⟩ := Equiv.hasBasis_nhds_one_fixingSubgroup_finset.mem_iff.mp hU_mem
  let A : L.Substructure M := Substructure.closure L (s₀ : Set M)
  let sB : Finset M := s₀ ∪ F.biUnion fun g ↦ s₀.image fun a ↦ g⁻¹ a
  let B : L.Substructure M := Substructure.closure L (sB : Set M)
  have hA_fin : Finite A := hlf s₀
  have hB_fin : Finite B := hlf sB
  have hA_fg : A.FG := Substructure.FG.of_finite
  have hB_fg : B.FG := Substructure.FG.of_finite
  have hfix : ∀ z₁ z₂ : M ≃[L] M, (∀ a : A, z₁⁻¹ a.1 = z₂⁻¹ a.1) →
      ∀ f ∈ S, ‖(f : (M ≃[L] M) →ᵇ ℂ) z₁ - (f : (M ≃[L] M) →ᵇ ℂ) z₂‖ < ε / 6 := by
    intro z₁ z₂ heq f hf
    have hu : z₁ * z₂⁻¹ ∈ Equiv.fixingSubgroup L M (s₀ : Set M) := by
      rw [Equiv.mem_fixingSubgroup_iff]
      intro a ha
      have haA : a ∈ A := Substructure.subset_closure ha
      have hinv := heq ⟨a, haA⟩
      change z₁ (z₂⁻¹ a) = a
      rw [← hinv]
      exact z₁.apply_symm_apply a
    have hmem := hs₀U hu f hf z₂
    simpa [mul_assoc] using hmem
  let Φ : (M ≃[L] M) → (↥S → ℂ) := fun z f ↦ (f.1 : (M ≃[L] M) →ᵇ ℂ) z
  let K : Set (↥S → ℂ) := Set.pi Set.univ fun f : ↥S ↦ Metric.closedBall (0 : ℂ) ‖f.1‖
  have hK : IsCompact K := isCompact_univ_pi fun f ↦ isCompact_closedBall (0 : ℂ) ‖f.1‖
  have hΦK : ∀ z : M ≃[L] M, Φ z ∈ K := fun z f _ ↦ by
    simpa [Φ, Metric.mem_closedBall, dist_zero_right] using
      (f.1 : (M ≃[L] M) →ᵇ ℂ).norm_coe_le_norm z
  obtain ⟨t, htfin, hKsub⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 6) (by positivity)
  have ht_fintype : Fintype ↥t := htfin.fintype
  let m : ℕ := Fintype.card ↥t
  let r : ℕ := max 2 m
  have hr2 : 2 ≤ r := le_max_left 2 m
  have hmr : m ≤ r := le_max_right 2 m
  have hex_y : ∀ α : A ↪[L] M, ∃ y : M ≃[L] M, ∀ a : A, y⁻¹ a.1 = α a := fun α ↦ by
    obtain ⟨g, hg⟩ := hUH A hA_fg α
    refine ⟨g⁻¹, fun a ↦ ?_⟩
    simpa [Equiv.inv_apply] using (DFunLike.congr_fun hg a).symm
  choose y_of hy_of using hex_y
  have hex_col : ∀ α : A ↪[L] M, ∃ c : ↥t, Φ (y_of α) ∈ Metric.ball c.1 (ε / 6) := fun α ↦ by
    obtain ⟨c, hc, hball⟩ := Set.mem_iUnion₂.mp (hKsub (hΦK (y_of α)))
    exact ⟨⟨c, hc⟩, hball⟩
  choose col hcol using hex_col
  let χ : (A ↪[L] M) → Fin r := fun α ↦ Fin.castLE hmr (Fintype.equivFin ↥t (col α))
  obtain ⟨C, hCM, harrowC⟩ :=
    isRamseyClass_iff.mp hram hr2 (age.fg_substructure hA_fg) (age.fg_substructure hB_fg)
  obtain ⟨eCM⟩ := hCM.2
  have harrowM : PartitionArrow L A B M r := PartitionArrow.of_embedding_right eCM harrowC
  obtain ⟨β, hβ⟩ := partitionArrow_iff.mp harrowM χ
  obtain ⟨y, hy⟩ := hUH B hB_fg β
  let x : M ≃[L] M := y⁻¹
  have hAB : A ≤ B := Substructure.closure_mono Finset.subset_union_left
  let ι : A ↪[L] B := Substructure.inclusion hAB
  refine ⟨x, fun g hg f hf ↦ ?_⟩
  have hle_g : A ≤ B.comap (g⁻¹).toHom := Substructure.closure_le.mpr fun a ha ↦ by
    change g⁻¹ a ∈ B
    refine Substructure.subset_closure (Finset.mem_union_right _ ?_)
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ ha⟩
  let αg : A ↪[L] B :=
    ((g⁻¹).toEmbedding.comp A.subtype).codRestrict B fun a ↦ by change g⁻¹ a.1 ∈ B; exact hle_g a.2
  have hχ_eq : χ (β.comp αg) = χ (β.comp ι) := hβ αg ι
  have hcol_eq : col (β.comp αg) = col (β.comp ι) :=
    (Fintype.equivFin ↥t).injective (Fin.castLE_injective hmr hχ_eq)
  have hx_eq : ∀ a : A, x⁻¹ a.1 = (β.comp ι) a := fun a ↦ by
    change y a.1 = β (ι a)
    simpa [ι] using (DFunLike.congr_fun hy (ι a)).symm
  have hgx_eq : ∀ a : A, (g * x)⁻¹ a.1 = (β.comp αg) a := fun a ↦ by
    have hinv : (g * x)⁻¹ a.1 = y (g⁻¹ a.1) := by simp [x, mul_inv_rev]
    rw [hinv]
    simpa [αg] using (DFunLike.congr_fun hy (αg a)).symm
  have h1 : ‖(f : (M ≃[L] M) →ᵇ ℂ) (g * x) -
      (f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp αg))‖ < ε / 6 :=
    hfix (g * x) (y_of (β.comp αg)) (fun a ↦ (hgx_eq a).trans (hy_of (β.comp αg) a).symm) f hf
  have h2 : ‖(f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp αg)) -
      (col (β.comp ι)).1 ⟨f, hf⟩‖ < ε / 6 := by
    have hb : ‖Φ (y_of (β.comp αg)) - (col (β.comp ι)).1‖ < ε / 6 := by
      simpa [Metric.mem_ball, dist_eq_norm, hcol_eq] using hcol (β.comp αg)
    exact (norm_le_pi_norm (Φ (y_of (β.comp αg)) - (col (β.comp ι)).1) ⟨f, hf⟩).trans_lt hb
  have h3 : ‖(col (β.comp ι)).1 ⟨f, hf⟩ -
      (f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp ι))‖ < ε / 6 := by
    have hb : ‖Φ (y_of (β.comp ι)) - (col (β.comp ι)).1‖ < ε / 6 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hcol (β.comp ι)
    rw [norm_sub_rev]
    exact (norm_le_pi_norm (Φ (y_of (β.comp ι)) - (col (β.comp ι)).1) ⟨f, hf⟩).trans_lt hb
  have h4 : ‖(f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp ι)) -
      (f : (M ≃[L] M) →ᵇ ℂ) x‖ < ε / 6 := by
    rw [norm_sub_rev]
    exact hfix x (y_of (β.comp ι)) (fun a ↦ (hx_eq a).trans (hy_of (β.comp ι) a).symm) f hf
  have htri : ‖(f : (M ≃[L] M) →ᵇ ℂ) (g * x) - (f : (M ≃[L] M) →ᵇ ℂ) x‖ ≤
      ‖(f : (M ≃[L] M) →ᵇ ℂ) (g * x) - (f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp αg))‖ +
        ‖(f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp αg)) - (col (β.comp ι)).1 ⟨f, hf⟩‖ +
        ‖(col (β.comp ι)).1 ⟨f, hf⟩ - (f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp ι))‖ +
        ‖(f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp ι)) - (f : (M ≃[L] M) →ᵇ ℂ) x‖ := by
    simp only [← dist_eq_norm]
    calc dist ((f : (M ≃[L] M) →ᵇ ℂ) (g * x)) ((f : (M ≃[L] M) →ᵇ ℂ) x)
        ≤ dist ((f : (M ≃[L] M) →ᵇ ℂ) (g * x)) ((f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp αg))) +
            dist ((f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp αg))) ((col (β.comp ι)).1 ⟨f, hf⟩) +
            dist ((col (β.comp ι)).1 ⟨f, hf⟩) ((f : (M ≃[L] M) →ᵇ ℂ) x) :=
          dist_triangle4 _ _ _ _
      _ ≤ dist ((f : (M ≃[L] M) →ᵇ ℂ) (g * x)) ((f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp αg))) +
            dist ((f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp αg))) ((col (β.comp ι)).1 ⟨f, hf⟩) +
            (dist ((col (β.comp ι)).1 ⟨f, hf⟩) ((f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp ι))) +
              dist ((f : (M ≃[L] M) →ᵇ ℂ) (y_of (β.comp ι))) ((f : (M ≃[L] M) →ᵇ ℂ) x)) := by
          gcongr; exact dist_triangle _ _ _
      _ = _ := by ring
  linarith

/-- **KPT Correspondence (Extreme Amenability $\implies$ Ramsey)**: if `M` is locally finite and
ultrahomogeneous in `L` and `M ≃[L] M` is extremely amenable in the pointwise-convergence
topology, then `L.age M` is a Ramsey class. -/
theorem IsUltrahomogeneous.isRamseyClass_age_of_isExtremelyAmenable
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hUH : L.IsUltrahomogeneous M) (hlf : IsLocallyFiniteStructure L M)
    (hEA : TauCeti.IsExtremelyAmenable (M ≃[L] M)) :
    IsRamseyClass (L.age M) := by
  classical
  rw [isRamseyClass_iff]
  intro r hr A hA B hB
  by_contra hno
  push Not at hno
  have hFinA : Finite A := hlf.finite_of_mem_age hA
  have hFinB : Finite B := hlf.finite_of_mem_age hB
  have : Fintype B := Fintype.ofFinite B
  have : Finite (A ↪[L] B) :=
    Finite.of_injective (fun α : A ↪[L] B ↦ (α : A → B)) DFunLike.coe_injective
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let Y₀ := (A ↪[L] M) → Fin r
  let Kβ (β : B ↪[L] M) : Set Y₀ :=
    {χ : Y₀ | ∃ α₁ α₂ : A ↪[L] B, χ (β.comp α₁) ≠ χ (β.comp α₂)}
  have hKβ_closed : ∀ β : B ↪[L] M, IsClosed (Kβ β) := fun β ↦ by
    have hEq : Kβ β = ⋃ α₁ : A ↪[L] B, ⋃ α₂ : A ↪[L] B,
        {χ : Y₀ | χ (β.comp α₁) ≠ χ (β.comp α₂)} := by
      ext χ
      simp [Kβ]
    rw [hEq]
    refine isClosed_iUnion_of_finite fun α₁ ↦ isClosed_iUnion_of_finite fun α₂ ↦ ?_
    have hcont : Continuous (fun χ : Y₀ ↦ (χ (β.comp α₁), χ (β.comp α₂))) :=
      (continuous_apply (β.comp α₁)).prodMk (continuous_apply (β.comp α₂))
    exact (isClosed_discrete {p : Fin r × Fin r | p.1 ≠ p.2}).preimage hcont
  let X : Set Y₀ := ⋂ β : B ↪[L] M, Kβ β
  have hX_closed : IsClosed X := isClosed_iInter hKβ_closed
  have hfip : ∀ I : Finset (B ↪[L] M), (Set.univ ∩ ⋂ β ∈ I, Kβ β).Nonempty := by
    intro I
    let sS : Finset M := I.biUnion fun β ↦ Finset.univ.image β
    let S : L.Substructure M := Substructure.closure L (sS : Set M)
    have hS_fg : S.FG := Substructure.fg_closure sS.finite_toSet
    have hnot : ¬ PartitionArrow L A B S r := hno (Bundled.mk S) (age.fg_substructure hS_fg)
    rw [partitionArrow_iff] at hnot
    push Not at hnot
    obtain ⟨χS, hχS⟩ := hnot
    let χ : Y₀ := fun γ ↦
      if h : ∀ a : A, γ a ∈ S then χS (γ.codRestrict S h) else ⟨0, by omega⟩
    refine ⟨χ, Set.mem_univ _, Set.mem_iInter₂.2 fun β hβI ↦ ?_⟩
    have hβS : ∀ b : B, β b ∈ S := fun b ↦ Substructure.subset_closure
      (Finset.mem_biUnion.2 ⟨β, hβI, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
    obtain ⟨α₁, α₂, hne⟩ := hχS (β.codRestrict S hβS)
    have hval : ∀ α : A ↪[L] B, χ (β.comp α) = χS ((β.codRestrict S hβS).comp α) := fun α ↦ by
      have hαS : ∀ a : A, (β.comp α) a ∈ S := fun a ↦ hβS (α a)
      dsimp only [χ]
      split_ifs
      congr 1
    refine ⟨α₁, α₂, ?_⟩
    rw [hval α₁, hval α₂]
    exact hne
  obtain ⟨χ_init, -, hχ_init⟩ := isCompact_univ.inter_iInter_nonempty Kβ hKβ_closed hfip
  have hX_ne : Nonempty X := ⟨⟨χ_init, hχ_init⟩⟩
  let actY : MulAction (M ≃[L] M) Y₀ :=
    { smul := fun g χ α ↦ χ (g⁻¹.toEmbedding.comp α)
      one_smul := fun χ ↦ rfl
      mul_smul := fun g₁ g₂ χ ↦ by
        funext α
        change χ ((g₁ * g₂)⁻¹.toEmbedding.comp α) =
          χ (g₂⁻¹.toEmbedding.comp (g₁⁻¹.toEmbedding.comp α))
        have hcomp : (g₁ * g₂)⁻¹.toEmbedding.comp α =
            g₂⁻¹.toEmbedding.comp (g₁⁻¹.toEmbedding.comp α) := by
          ext a
          simp [mul_inv_rev]
        rw [hcomp] }
  have hcont_actY : @ContinuousSMul (M ≃[L] M) Y₀ actY.toSMul _ _ := by
    let _ : SMul (M ≃[L] M) Y₀ := actY.toSMul
    refine ⟨continuous_pi_iff.2 fun α ↦ ?_⟩
    obtain ⟨sA, hsA⟩ := hA.1.out
    refine continuous_iff_continuousAt.2 fun ⟨g₀, χ₀⟩ ↦ ?_
    let sM : Finset M := sA.image α
    let U : Set (M ≃[L] M) :=
      {g : M ≃[L] M | g * g₀⁻¹ ∈ Equiv.fixingSubgroup L M (sM : Set M)}
    have hU_open : IsOpen U :=
      (Equiv.isOpen_fixingSubgroup sM.finite_toSet).preimage (continuous_id.mul continuous_const)
    have hg₀U : g₀ ∈ U := by
      simp [U, Equiv.mem_fixingSubgroup_iff]
    let V : Set Y₀ :=
      (fun χ : Y₀ ↦ χ (g₀⁻¹.toEmbedding.comp α)) ⁻¹' {χ₀ (g₀⁻¹.toEmbedding.comp α)}
    have hV_open : IsOpen V :=
      (isOpen_discrete {χ₀ (g₀⁻¹.toEmbedding.comp α)}).preimage
        (continuous_apply (g₀⁻¹.toEmbedding.comp α))
    have hχ₀V : χ₀ ∈ V := rfl
    refine tendsto_def.2 fun W hW ↦ ?_
    have hmemW : χ₀ (g₀⁻¹.toEmbedding.comp α) ∈ W := mem_of_mem_nhds hW
    refine mem_nhds_iff.2 ⟨U ×ˢ V, ?_, hU_open.prod hV_open, ⟨hg₀U, hχ₀V⟩⟩
    rintro ⟨g, χ⟩ ⟨hgU, hχV⟩
    have heq_on : Set.EqOn (g⁻¹.toHom.comp α.toHom) (g₀⁻¹.toHom.comp α.toHom) (sA : Set A) := by
      intro a ha
      have haM : α a ∈ sM := Finset.mem_image_of_mem _ ha
      have hfix : (g * g₀⁻¹) (α a) = α a := (Equiv.mem_fixingSubgroup_iff.1 hgU) (α a) haM
      change g⁻¹ (α a) = g₀⁻¹ (α a)
      have hinv := congrArg (fun z : M ↦ g⁻¹ z) hfix
      simpa [Equiv.mul_apply] using hinv.symm
    have hcomp_eq : g⁻¹.toEmbedding.comp α = g₀⁻¹.toEmbedding.comp α :=
      Embedding.toHom_injective (Hom.eq_of_eqOn_dense hsA heq_on)
    have hχV' : χ (g₀⁻¹.toEmbedding.comp α) = χ₀ (g₀⁻¹.toEmbedding.comp α) := hχV
    change χ (g⁻¹.toEmbedding.comp α) ∈ W
    rw [hcomp_eq, hχV']
    exact hmemW
  have hX_inv : ∀ (g : M ≃[L] M) (χ : Y₀), χ ∈ X → actY.smul g χ ∈ X := by
    intro g χ hχ
    rw [Set.mem_iInter] at hχ ⊢
    intro β
    obtain ⟨α₁, α₂, hne⟩ := hχ (g⁻¹.toEmbedding.comp β)
    refine ⟨α₁, α₂, ?_⟩
    change χ (g⁻¹.toEmbedding.comp (β.comp α₁)) ≠ χ (g⁻¹.toEmbedding.comp (β.comp α₂))
    rw [← Embedding.comp_assoc, ← Embedding.comp_assoc]
    exact hne
  let actX : MulAction (M ≃[L] M) X :=
    { smul := fun g χ ↦ ⟨actY.smul g χ.1, hX_inv g χ.1 χ.2⟩
      one_smul := fun χ ↦ Subtype.ext (actY.one_smul χ.1)
      mul_smul := fun g₁ g₂ χ ↦ Subtype.ext (actY.mul_smul g₁ g₂ χ.1) }
  have hcont_actX : @ContinuousSMul (M ≃[L] M) X actX.toSMul _ _ := by
    let _ : SMul (M ≃[L] M) Y₀ := actY.toSMul
    let _ : SMul (M ≃[L] M) X := actX.toSMul
    refine ⟨Continuous.subtype_mk ?_ _⟩
    exact hcont_actY.continuous_smul.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hX_compact : CompactSpace X := isCompact_iff_compactSpace.mp hX_closed.isCompact
  have hX_t2 : T2Space X := inferInstance
  obtain ⟨⟨χ₀, hχ₀X⟩, hχ₀_fix⟩ :=
    @TopologicalGroup.IsExtremelyAmenable.exists_fixedPoint (M ≃[L] M) _ _ _ hEA
      X _ hX_compact hX_t2 hX_ne actX hcont_actX
  obtain ⟨β₀⟩ := hB.2
  obtain ⟨α₁, α₂, hne⟩ := Set.mem_iInter.1 hχ₀X β₀
  let γ₁ : A ↪[L] M := β₀.comp α₁
  let γ₂ : A ↪[L] M := β₀.comp α₂
  have hS₁_fg : γ₁.toHom.range.FG := hA.1.range γ₁.toHom
  obtain ⟨g, hg⟩ := hUH γ₁.toHom.range hS₁_fg (γ₂.comp γ₁.equivRange.symm.toEmbedding)
  have hg_comp : g⁻¹.toEmbedding.comp γ₂ = γ₁ := by
    ext a
    have ha := DFunLike.congr_fun hg (γ₁.equivRange a)
    simp only [Embedding.comp_apply, _root_.FirstOrder.Language.Equiv.coe_toEmbedding,
      _root_.FirstOrder.Language.Equiv.symm_apply_apply,
      Substructure.coe_subtype, Embedding.equivRange_apply] at ha
    change g⁻¹ (γ₂ a) = γ₁ a
    rw [ha]
    exact g.symm_apply_apply (γ₁ a)
  have hfix_val := congrArg (fun z : X ↦ z.1 γ₂) (hχ₀_fix g)
  change χ₀ (g⁻¹.toEmbedding.comp γ₂) = χ₀ γ₂ at hfix_val
  rw [hg_comp] at hfix_val
  exact hne hfix_val

/-- **Bidirectional KPT Correspondence**: for any locally finite ultrahomogeneous `L`-structure
`M`, the automorphism group `M ≃[L] M` (with the pointwise-convergence topology) is extremely
amenable if and only if `L.age M` is a Ramsey class. -/
theorem isExtremelyAmenable_aut_iff_isRamseyClass {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hUH : L.IsUltrahomogeneous M) (hlf : IsLocallyFiniteStructure L M) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔ IsRamseyClass (L.age M) :=
  ⟨fun hEA ↦ IsUltrahomogeneous.isRamseyClass_age_of_isExtremelyAmenable hUH hlf hEA,
    fun hram ↦ hlf.isExtremelyAmenable_aut_of_isRamseyClass hUH hram⟩

/-- **KPT Correspondence for Fraïssé limits**: for any locally finite Fraïssé limit `M` of a
class `K`, `M ≃[L] M` is extremely amenable if and only if `K` is a Ramsey class. -/
theorem IsFraisseLimit.isExtremelyAmenable_aut_iff_isRamseyClass {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : IsFraisseLimit K M) (hlf : IsLocallyFiniteStructure L M) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔ IsRamseyClass K := by
  rw [← hF.age]
  exact PaperLib.FirstOrder.Language.isExtremelyAmenable_aut_iff_isRamseyClass
    hF.ultrahomogeneous hlf

end KPTCorrespondence

/-! ### 3. Substructure-Copy Ramsey Property and Rigidity -/

section SubstructureCopies

/-- The type `\binom{B}{A}` of substructures of `B` isomorphic to `A`. -/
@[expose]
def SubstructureCopy (L : Language.{u, v}) (A : Type w₁) (B : Type w₂)
    [L.Structure A] [L.Structure B] : Type w₂ :=
  {S : L.Substructure B // Nonempty (S ≃[L] A)}

namespace SubstructureCopy

variable {L : Language.{u, v}} {A : Type w₁} {B : Type w₂} {C : Type w₃}
  [L.Structure A] [L.Structure B] [L.Structure C]

@[ext]
theorem ext {S T : SubstructureCopy L A B} (h : S.1 = T.1) : S = T :=
  Subtype.ext h

/-- The substructure copy of `A` in `B` induced by the range of an embedding `f : A ↪[L] B`. -/
@[expose]
noncomputable def ofEmbedding (f : A ↪[L] B) : SubstructureCopy L A B :=
  ⟨f.toHom.range, ⟨f.equivRange.symm⟩⟩

@[simp]
theorem val_ofEmbedding (f : A ↪[L] B) : (ofEmbedding f).1 = f.toHom.range := rfl

/-- Lift an `A`-copy inside `B₀.1` to an `A`-copy inside `C` along `B₀ : SubstructureCopy L B C`. -/
@[expose]
noncomputable def map (B₀ : SubstructureCopy L B C) (A₀ : SubstructureCopy L A B₀.1) :
    SubstructureCopy L A C :=
  ⟨Substructure.map B₀.1.subtype.toHom A₀.1,
    ⟨A₀.2.some.comp (B₀.1.subtype.substructureEquivMap A₀.1).symm⟩⟩

@[simp]
theorem val_map (B₀ : SubstructureCopy L B C) (A₀ : SubstructureCopy L A B₀.1) :
    (map B₀ A₀).1 = Substructure.map B₀.1.subtype.toHom A₀.1 := rfl

end SubstructureCopy

/-- Substructure-copy Erdős–Rado partition arrow `C → (B)^A_r` for colorings of
`SubstructureCopy L A C`. -/
@[expose]
def SubstructurePartitionArrow (L : Language.{u, v}) (A : Type w₁) (B : Type w₂) (C : Type w₃)
    [L.Structure A] [L.Structure B] [L.Structure C] (r : ℕ) : Prop :=
  ∀ χ : SubstructureCopy L A C → Fin r,
    ∃ B₀ : SubstructureCopy L B C,
      ∀ A₁ A₂ : SubstructureCopy L A B₀.1,
        χ (SubstructureCopy.map B₀ A₁) = χ (SubstructureCopy.map B₀ A₂)

/-- Definitional equality for `PaperLib.FirstOrder.Language.SubstructurePartitionArrow`. -/
theorem substructurePartitionArrow_def (L : Language.{u, v}) (A : Type w₁) (B : Type w₂)
    (C : Type w₃) [L.Structure A] [L.Structure B] [L.Structure C] (r : ℕ) :
    SubstructurePartitionArrow L A B C r =
      ∀ χ : SubstructureCopy L A C → Fin r,
        ∃ B₀ : SubstructureCopy L B C,
          ∀ A₁ A₂ : SubstructureCopy L A B₀.1,
            χ (SubstructureCopy.map B₀ A₁) = χ (SubstructureCopy.map B₀ A₂) := rfl

@[grind =]
theorem substructurePartitionArrow_iff {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    {C : Type w₃} [L.Structure A] [L.Structure B] [L.Structure C] {r : ℕ} :
    SubstructurePartitionArrow L A B C r ↔
      ∀ χ : SubstructureCopy L A C → Fin r,
        ∃ B₀ : SubstructureCopy L B C,
          ∀ A₁ A₂ : SubstructureCopy L A B₀.1,
            χ (SubstructureCopy.map B₀ A₁) = χ (SubstructureCopy.map B₀ A₂) := Iff.rfl

/-- A class `K` of bundled `L`-structures is a substructure Ramsey class if for every `r ≥ 2` and
all `A, B ∈ K`, there exists `C ∈ K` witnessing `SubstructurePartitionArrow L A B C r`. -/
@[expose]
def IsSubstructureRamseyClass {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃A : Bundled.{w} L.Structure⦄, A ∈ K →
    ∀ ⦃B : Bundled.{w} L.Structure⦄, B ∈ K →
      ∃ C ∈ K, SubstructurePartitionArrow L A B C r

/-- Definitional equality for `PaperLib.FirstOrder.Language.IsSubstructureRamseyClass`. -/
theorem isSubstructureRamseyClass_def {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) :
    IsSubstructureRamseyClass K =
      ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃A : Bundled.{w} L.Structure⦄, A ∈ K →
        ∀ ⦃B : Bundled.{w} L.Structure⦄, B ∈ K →
          ∃ C ∈ K, SubstructurePartitionArrow L A B C r := rfl

@[grind =]
theorem isSubstructureRamseyClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    IsSubstructureRamseyClass K ↔
      ∀ ⦃r : ℕ⦄, 2 ≤ r → ∀ ⦃A : Bundled.{w} L.Structure⦄, A ∈ K →
        ∀ ⦃B : Bundled.{w} L.Structure⦄, B ∈ K →
          ∃ C ∈ K, SubstructurePartitionArrow L A B C r := Iff.rfl

private theorem map_eq_ofEmbedding {L : Language.{u, v}} {A : Type w₁} {B : Type w₂} {C : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure C] (β : B ↪[L] C) (eB : β.toHom.range ≃[L] B)
    (heB : β.toHom.range.subtype.comp eB.symm.toEmbedding = β)
    (A₀ : SubstructureCopy L A β.toHom.range) :
    SubstructureCopy.map (⟨β.toHom.range, ⟨eB⟩⟩ : SubstructureCopy L B C) A₀ =
      SubstructureCopy.ofEmbedding
        (β.comp ((eB.toEmbedding.comp A₀.1.subtype).comp A₀.2.some.symm.toEmbedding)) := by
  ext x
  simp only [SubstructureCopy.val_ofEmbedding, Embedding.coe_toHom, Substructure.coe_subtype,
    Hom.mem_range, Embedding.comp_apply, _root_.FirstOrder.Language.Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨y, hy⟩, hyA, rfl⟩
    refine ⟨A₀.2.some ⟨⟨y, hy⟩, hyA⟩, ?_⟩
    have hcoe := DFunLike.congr_fun heB (eB ⟨y, hy⟩)
    simp only [Embedding.comp_apply, _root_.FirstOrder.Language.Equiv.coe_toEmbedding,
      _root_.FirstOrder.Language.Equiv.symm_apply_apply, Substructure.coe_subtype] at hcoe
    simpa [_root_.FirstOrder.Language.Equiv.symm_apply_apply] using hcoe.symm
  · rintro ⟨a, rfl⟩
    let y : β.toHom.range := A₀.1.subtype (A₀.2.some.symm a)
    refine ⟨y, (A₀.2.some.symm a).2, ?_⟩
    have hcoe := DFunLike.congr_fun heB (eB y)
    simp only [Embedding.comp_apply, _root_.FirstOrder.Language.Equiv.coe_toEmbedding,
      _root_.FirstOrder.Language.Equiv.symm_apply_apply, Substructure.coe_subtype] at hcoe
    simpa [y] using hcoe

private theorem ofEmbedding_comp_eq_map {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    {C : Type w₃} [L.Structure A] [L.Structure B] [L.Structure C]
    (B₀ : SubstructureCopy L B C) (β : B ↪[L] C)
    (hβ : β = B₀.1.subtype.comp B₀.2.some.symm.toEmbedding) (α : A ↪[L] B) :
    SubstructureCopy.ofEmbedding (β.comp α) =
      SubstructureCopy.map B₀
        (SubstructureCopy.ofEmbedding (B₀.2.some.symm.toEmbedding.comp α)) := by
  ext x
  simp only [SubstructureCopy.val_ofEmbedding, SubstructureCopy.val_map, Hom.mem_range,
    Embedding.coe_toHom, Embedding.comp_apply, _root_.FirstOrder.Language.Equiv.coe_toEmbedding,
    Substructure.mem_map, Substructure.coe_subtype]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨B₀.2.some.symm (α a), ⟨a, rfl⟩, ?_⟩
    simp [hβ]
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, by simp [hβ]⟩

/-- The embedding partition arrow always implies the substructure-copy partition arrow (without any
rigidity hypothesis). -/
theorem partitionArrow_implies_substructurePartitionArrow {L : Language.{u, v}} {A : Type w₁}
    {B : Type w₂} {C : Type w₃} [L.Structure A] [L.Structure B] [L.Structure C] {r : ℕ}
    (h : PartitionArrow L A B C r) : SubstructurePartitionArrow L A B C r := by
  intro χ
  obtain ⟨β, hβ⟩ := (partitionArrow_iff.1 h) fun γ ↦ χ (SubstructureCopy.ofEmbedding γ)
  let B₀ : SubstructureCopy L B C := SubstructureCopy.ofEmbedding β
  have heB : β.toHom.range.subtype.comp β.equivRange.symm.symm.toEmbedding = β := by
    ext b
    rfl
  refine ⟨B₀, fun A₁ A₂ ↦ ?_⟩
  have hm₁ := map_eq_ofEmbedding β β.equivRange.symm heB A₁
  have hm₂ := map_eq_ofEmbedding β β.equivRange.symm heB A₂
  change χ (SubstructureCopy.map ⟨β.toHom.range, ⟨β.equivRange.symm⟩⟩ A₁) =
      χ (SubstructureCopy.map ⟨β.toHom.range, ⟨β.equivRange.symm⟩⟩ A₂)
  rw [hm₁, hm₂]
  exact hβ _ _

private theorem ofEmbedding_bijective_of_subsingleton {L : Language.{u, v}} {A : Type w₁}
    {C : Type w₃} [L.Structure A] [L.Structure C] (hrig : Subsingleton (A ≃[L] A)) :
    Function.Bijective (SubstructureCopy.ofEmbedding (L := L) (A := A) (B := C)) := by
  refine ⟨fun γ₁ γ₂ h ↦ ?_, fun S ↦ ?_⟩
  · have hr : γ₁.toHom.range = γ₂.toHom.range := congrArg Subtype.val h
    let inc : γ₁.toHom.range ≃[L] γ₂.toHom.range :=
      { toFun := fun x ↦ ⟨x.1, hr ▸ x.2⟩
        invFun := fun y ↦ ⟨y.1, hr.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_fun' := fun _ _ ↦ rfl
        map_rel' := fun _ _ ↦ Iff.rfl }
    let ψ : A ≃[L] A := (γ₂.equivRange.symm.comp inc).comp γ₁.equivRange
    have hψ : ψ = _root_.FirstOrder.Language.Equiv.refl L A := Subsingleton.elim _ _
    ext a
    have ha := DFunLike.congr_fun hψ a
    rw [_root_.FirstOrder.Language.Equiv.refl_apply] at ha
    calc γ₁ a = (γ₁.equivRange a : C) := rfl
      _ = (inc (γ₁.equivRange a) : C) := rfl
      _ = (γ₂.equivRange (γ₂.equivRange.symm (inc (γ₁.equivRange a))) : C) := by
          rw [_root_.FirstOrder.Language.Equiv.apply_symm_apply]
      _ = γ₂ (ψ a) := rfl
      _ = γ₂ a := by rw [ha]
  · let γ : A ↪[L] C := S.1.subtype.comp S.2.some.symm.toEmbedding
    refine ⟨γ, SubstructureCopy.ext ?_⟩
    ext x
    simp only [SubstructureCopy.val_ofEmbedding, Hom.mem_range, Embedding.coe_toHom,
      Embedding.comp_apply, Substructure.coe_subtype,
      _root_.FirstOrder.Language.Equiv.coe_toEmbedding, γ]
    refine ⟨?_, fun hx ↦ ⟨S.2.some ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨a, rfl⟩
    exact (S.2.some.symm a).2

/-- When `A` is rigid (`Subsingleton (A ≃[L] A)`), the substructure-copy partition arrow
`SubstructurePartitionArrow L A B C r` is equivalent to `PartitionArrow L A B C r` for all
`r : ℕ`. -/
theorem substructurePartitionArrow_iff_partitionArrow {L : Language.{u, v}} {A : Type w₁}
    {B : Type w₂} {C : Type w₃} [L.Structure A] [L.Structure B] [L.Structure C]
    (hrig : Subsingleton (A ≃[L] A)) {r : ℕ} :
    SubstructurePartitionArrow L A B C r ↔ PartitionArrow L A B C r := by
  refine ⟨fun hsub ↦ ?_, partitionArrow_implies_substructurePartitionArrow⟩
  rw [partitionArrow_iff]
  intro χ
  let e := _root_.Equiv.ofBijective _ (ofEmbedding_bijective_of_subsingleton (C := C) hrig)
  obtain ⟨B₀, hB₀⟩ := (substructurePartitionArrow_iff.1 hsub) (fun S ↦ χ (e.symm S))
  let β : B ↪[L] C := B₀.1.subtype.comp B₀.2.some.symm.toEmbedding
  refine ⟨β, fun α₁ α₂ ↦ ?_⟩
  have h₁ : χ (β.comp α₁) =
      (fun S ↦ χ (e.symm S)) (SubstructureCopy.ofEmbedding (β.comp α₁)) := by
    change _ = χ (e.symm (e (β.comp α₁)))
    rw [e.symm_apply_apply]
  have h₂ : χ (β.comp α₂) =
      (fun S ↦ χ (e.symm S)) (SubstructureCopy.ofEmbedding (β.comp α₂)) := by
    change _ = χ (e.symm (e (β.comp α₂)))
    rw [e.symm_apply_apply]
  rw [h₁, h₂, ofEmbedding_comp_eq_map B₀ β rfl α₁, ofEmbedding_comp_eq_map B₀ β rfl α₂]
  exact hB₀ _ _

/-- For any class `K` of rigid `L`-structures, `IsSubstructureRamseyClass K` is equivalent to
`IsRamseyClass K`. -/
theorem isSubstructureRamseyClass_iff_isRamseyClass_of_rigid {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (hrig : ∀ A ∈ K, Subsingleton (A ≃[L] A)) :
    IsSubstructureRamseyClass K ↔ IsRamseyClass K := by
  simp only [isSubstructureRamseyClass_iff, isRamseyClass_iff]
  refine forall_congr' fun r ↦ forall_congr' fun _ ↦
    forall_congr' fun A ↦ forall_congr' fun hA ↦
    forall_congr' fun B ↦ forall_congr' fun _ ↦
    exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  exact substructurePartitionArrow_iff_partitionArrow (hrig A hA)

/-- Every finite `L`-structure linearly ordered by a strict binary relation symbol `lt` is rigid:
its automorphism group is a subsingleton. -/
theorem subsingleton_equiv_of_isLinearlyOrderedRel {L : Language.{u, v}} (lt : L.Relations 2)
    (A : Type w) [Finite A] [L.Structure A] (hord : IsLinearlyOrderedRel lt A) :
    Subsingleton (A ≃[L] A) := by
  classical
  let _ : LinearOrder A :=
    @linearOrderOfSTO A (fun x y ↦ Structure.RelMap lt ![x, y]) hord (Classical.decRel _)
  refine ⟨fun g₁ g₂ ↦ ?_⟩
  suffices h : ∀ g : A ≃[L] A, ∀ x : A, g x = x from
    _root_.FirstOrder.Language.Equiv.ext fun x ↦ (h g₁ x).trans (h g₂ x).symm
  intro g x
  have hstrict : StrictMono g := fun a b hab ↦ by
    have hcomp : g ∘ ![a, b] = ![g a, g b] := by funext i; fin_cases i <;> rfl
    change Structure.RelMap lt ![g a, g b]
    rw [← hcomp, g.map_rel]
    exact hab
  refine wellFounded_lt.induction (C := fun z ↦ g z = z) x fun a ih ↦ ?_
  rcases lt_trichotomy (g a) a with hlt | heq | hgt
  · exact absurd (g.injective (ih (g a) hlt)) (ne_of_lt hlt)
  · exact heq
  · obtain ⟨b, hb⟩ := g.surjective a
    rcases lt_trichotomy b a with hba | rfl | hab
    · exact absurd (hb.symm.trans (ih b hba)) (ne_of_gt hba)
    · rw [hb] at hgt
      exact (lt_irrefl b hgt).elim
    · have hlt' : g a < g b := hstrict hab
      rw [hb] at hlt'
      exact (lt_asymm hgt hlt').elim

/-- **KPT Correspondence for rigid Fraïssé limits**: if `M` is a locally finite Fraïssé limit of a
class `K` of rigid structures, then `M ≃[L] M` is extremely amenable if and only if `K` is a
substructure Ramsey class. -/
theorem IsFraisseLimit.isExtremelyAmenable_aut_iff_isSubstructureRamseyClass_of_rigid
    {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : IsFraisseLimit K M) (hlf : IsLocallyFiniteStructure L M)
    (hrig : ∀ A ∈ K, Subsingleton (A ≃[L] A)) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔ IsSubstructureRamseyClass K :=
  (IsFraisseLimit.isExtremelyAmenable_aut_iff_isRamseyClass hF hlf).trans
    (isSubstructureRamseyClass_iff_isRamseyClass_of_rigid hrig).symm

/-- **KPT Correspondence for linearly ordered Fraïssé limits**: if `M` is a locally finite Fraïssé
limit of `K` equipped with a strict linear order relation `lt`, then `M ≃[L] M` is extremely
amenable if and only if `K` is a substructure Ramsey class. -/
theorem IsFraisseLimit.isExtremelyAmenable_aut_iff_isSubstructureRamseyClass_of_isLinearlyOrderedRel
    {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable M]
    (hF : IsFraisseLimit K M) (hlf : IsLocallyFiniteStructure L M)
    {lt : L.Relations 2} (hord : IsLinearlyOrderedRel lt M) :
    TauCeti.IsExtremelyAmenable (M ≃[L] M) ↔ IsSubstructureRamseyClass K := by
  refine IsFraisseLimit.isExtremelyAmenable_aut_iff_isSubstructureRamseyClass_of_rigid
    hF hlf fun A hA ↦ ?_
  have hAge : A ∈ L.age M := hF.age.symm ▸ hA
  have hfin : Finite A := hlf.finite_of_mem_age hAge
  obtain ⟨e⟩ := hAge.2
  exact subsingleton_equiv_of_isLinearlyOrderedRel lt A (hord.of_embedding e)

end SubstructureCopies

/-! ### 4. Concrete Positive and Negative KPT Witnesses -/

section Witnesses

/-- **Positive KPT witness**: the automorphism group `ℚ ≃[Language.order] ℚ` of `(ℚ, ≤)` with the
pointwise-convergence topology is extremely amenable. -/
theorem isExtremelyAmenable_aut_rat_order :
    let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    TauCeti.IsExtremelyAmenable (ℚ ≃[Language.order] ℚ) := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  have hUH : Language.order.IsUltrahomogeneous ℚ :=
    (isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable).2
      (dlo_isExtensionPair ℚ ℚ)
  have hlf : IsLocallyFiniteStructure Language.order ℚ :=
    IsLocallyFiniteStructure.of_isRelational Language.order ℚ
  exact hlf.isExtremelyAmenable_aut_of_isRamseyClass hUH isRamseyClass_age_rat_order

/-- **Negative KPT witness**: the symmetric group `ℕ ≃[Language.empty] ℕ` in the pointwise
topology is not extremely amenable because the class of finite sets is not a Ramsey class. -/
theorem not_isExtremelyAmenable_aut_nat_empty :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    ¬ TauCeti.IsExtremelyAmenable (ℕ ≃[Language.empty] ℕ) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  dsimp only
  have hF := empty.isFraisseLimit_of_countable_infinite ℕ
  have hlf : IsLocallyFiniteStructure Language.empty ℕ :=
    IsLocallyFiniteStructure.of_isRelational Language.empty ℕ
  rw [IsFraisseLimit.isExtremelyAmenable_aut_iff_isRamseyClass hF hlf]
  exact not_isRamseyClass_empty_finite

end Witnesses

end PaperLib.FirstOrder.Language
