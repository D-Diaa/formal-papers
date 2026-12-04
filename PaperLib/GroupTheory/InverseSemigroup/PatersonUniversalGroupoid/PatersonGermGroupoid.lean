module

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.Topology.EtaleGroupoid.PartialAction
public import PaperLib.Topology.EtaleGroupoid.GermGroupoid
public import PaperLib.Topology.EtaleGroupoid.Bisection
public import PaperLib.Algebra.Algebra.SteinbergAlgebra.Basic
public import Mathlib.Topology.InductiveDimension.Classes

import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.SetNotation
import Mathlib.Tactic.ByContra
import Mathlib.Topology.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sets.Opens

/-!
# Paterson's Universal Groupoid and Filter Spectrum

This module develops Paterson's universal groupoid model for an arbitrary inverse semigroup $S$
(`InverseSemigroup S`) and connects it to the bisection representation of $S$, proved under
standard Lean axioms:

1. **Filter / character spectrum (`FilterSpectrum S`)**: nonempty multiplicative characters
   $\chi : E(S) \to \mathrm{Bool}$ on `Semigroup.IdempotentPoset S`, equipped with the product
   topology. We prove `T2Space`, `ZeroDimensionalSpace`, and `LocallyCompactSpace` (since
   multiplicative maps form a closed subset of the compact Hausdorff zero-dimensional space
   $E(S) \to \mathrm{Bool}$, and removing the zero character leaves an open locally compact
   subset), establish clopenness and compactness of cylinder sets `cylinderSet e`, and show that
   for finite $S$ the spectrum is finite discrete compact and bijective to $E(S)$ via principal
   filters `principalEquiv`.
2. **Paterson genuine action and universal groupoid (`PatersonGroupoid S`)**: the canonical
   conjugation partial homeomorphisms `patersonPartialHomeomorph S s` from `cylinderSet (domIdem s)`
   to `cylinderSet (ranIdem s)` assemble into `patersonAction S : InverseSemigroup.GenuineAction`,
   whose germ groupoid `PatersonGroupoid S` is an ample topological groupoid
   (`PaperLib.CategoryTheory.IsAmpleGroupoid`). The canonical compact open bisection slices
   `patersonSlice S s` and `patersonSliceBisection S s` induce an injective star-preserving
   homomorphism `patersonSliceHom` reflecting `NaturalLE`
   (`inverseSemigroup_germGroupoid_bisectionIso`).
-/

public section

namespace PaperLib.GroupTheory.SteinbergEilenbergWreath

open _root_.InverseSemigroup _root_.CategoryTheory Set Topology

universe u

/-! ### 1. Filter / Character Spectrum of the Idempotent Semilattice -/

/-- Nonempty semilattice characters $\chi : E(S) \to \mathrm{Bool}$ (equivalently, proper filters
on `Semigroup.IdempotentPoset S`) forming the unit space of Paterson's universal groupoid. -/
structure FilterSpectrum (S : Type u) [InverseSemigroup S] where
  /-- Underlying Boolean character on `Semigroup.IdempotentPoset S`. -/
  toFun : Semigroup.IdempotentPoset S → Bool
  /-- Multiplicativity with respect to the meet semilattice operation on idempotents. -/
  map_inf' : ∀ e f : Semigroup.IdempotentPoset S, toFun (e ⊓ f) = (toFun e && toFun f)
  /-- Properness / nonemptiness: at least one idempotent evaluates to `true`. -/
  exists_true' : ∃ e : Semigroup.IdempotentPoset S, toFun e = true

namespace FilterSpectrum

section Basic

variable {S : Type u} [InverseSemigroup S]

/-- Coercion from `FilterSpectrum S` to Boolean functions on `Semigroup.IdempotentPoset S`. -/
instance instFunLike : FunLike (FilterSpectrum S) (Semigroup.IdempotentPoset S) Bool where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for semilattice characters in `FilterSpectrum S`. -/
@[ext]
theorem ext {χ ψ : FilterSpectrum S} (h : ∀ e : Semigroup.IdempotentPoset S, χ e = ψ e) :
    χ = ψ :=
  DFunLike.ext χ ψ h

/-- Identification of `FilterSpectrum.toFun` with `DFunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (χ : FilterSpectrum S) : χ.toFun = ⇑χ := rfl

/-- Evaluation of a constructed `FilterSpectrum` element. -/
@[simp, grind =]
theorem coe_mk (f : Semigroup.IdempotentPoset S → Bool)
    (hm : ∀ e f_1, f (e ⊓ f_1) = (f e && f f_1)) (he : ∃ e, f e = true) :
    ⇑(⟨f, hm, he⟩ : FilterSpectrum S) = f := rfl

/-- Every character in `FilterSpectrum S` preserves binary meets in
`Semigroup.IdempotentPoset S`. -/
@[simp, grind =]
theorem map_inf (χ : FilterSpectrum S) (e f : Semigroup.IdempotentPoset S) :
    χ (e ⊓ f) = (χ e && χ f) :=
  χ.map_inf' e f

/-- A character evaluates to `true` on `e ⊓ f` iff it evaluates to `true` on both `e` and `f`. -/
theorem map_inf_eq_true_iff (χ : FilterSpectrum S) {e f : Semigroup.IdempotentPoset S} :
    χ (e ⊓ f) = true ↔ χ e = true ∧ χ f = true := by
  rw [map_inf, Bool.and_eq_true]

/-- Every character in `FilterSpectrum S` evaluates to `true` at some idempotent. -/
theorem exists_true (χ : FilterSpectrum S) : ∃ e : Semigroup.IdempotentPoset S, χ e = true :=
  χ.exists_true'

/-- Characters in `FilterSpectrum S` are upward closed on `true`-valued idempotents. -/
theorem map_eq_true_of_le (χ : FilterSpectrum S) {e f : Semigroup.IdempotentPoset S}
    (hef : e ≤ f) (he : χ e = true) : χ f = true := by
  have h : χ (e ⊓ f) = true := by rwa [inf_of_le_left hef]
  exact (χ.map_inf_eq_true_iff.mp h).2

end Basic

section Topology

variable {S : Type u} [InverseSemigroup S]

/-- Product-subspace topology on `FilterSpectrum S` induced from
`Semigroup.IdempotentPoset S → Bool` with discrete topology on `Bool`. -/
instance instTopologicalSpace : TopologicalSpace (FilterSpectrum S) :=
  TopologicalSpace.induced (DFunLike.coe : FilterSpectrum S → Semigroup.IdempotentPoset S → Bool)
    inferInstance

/-- The coercion `DFunLike.coe : FilterSpectrum S → Semigroup.IdempotentPoset S → Bool` is a
topological embedding. -/
theorem isEmbedding_coe :
    Topology.IsEmbedding (DFunLike.coe : FilterSpectrum S → Semigroup.IdempotentPoset S → Bool) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

/-- Evaluation at any idempotent `e` is continuous on `FilterSpectrum S`. -/
theorem continuous_eval (e : Semigroup.IdempotentPoset S) :
    Continuous (fun χ : FilterSpectrum S ↦ χ e) :=
  (continuous_apply e).comp isEmbedding_coe.continuous

/-- The filter spectrum `FilterSpectrum S` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (FilterSpectrum S) :=
  isEmbedding_coe.t2Space

private def charSet :
    Set (Semigroup.IdempotentPoset S → Bool) :=
  {f | ∀ e g : Semigroup.IdempotentPoset S, f (e ⊓ g) = (f e && f g)}

private theorem isClosed_charSet : IsClosed (charSet (S := S)) := by
  have heq : charSet (S := S) =
      ⋂ (e : Semigroup.IdempotentPoset S) (g : Semigroup.IdempotentPoset S),
        {f : Semigroup.IdempotentPoset S → Bool | f (e ⊓ g) = (f e && f g)} := by
    ext f; simp [charSet]
  rw [heq]
  refine isClosed_iInter fun e ↦ isClosed_iInter fun g ↦ ?_
  have h1 : Continuous (fun p : Bool × Bool ↦ p.1 && p.2) := continuous_of_discreteTopology
  have h2 : Continuous (fun f : Semigroup.IdempotentPoset S → Bool ↦ (f e, f g)) :=
    (continuous_apply e).prodMk (continuous_apply g)
  exact isClosed_eq (continuous_apply (e ⊓ g)) (h1.comp h2)

private theorem range_coe_eq :
    Set.range (DFunLike.coe : FilterSpectrum S → Semigroup.IdempotentPoset S → Bool) =
      charSet ∩ ({fun _ ↦ false}ᶜ) := by
  ext f
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, charSet,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨χ, rfl⟩
    refine ⟨fun e g ↦ χ.map_inf e g, fun h ↦ ?_⟩
    obtain ⟨e, he⟩ := χ.exists_true
    have hf : (χ : Semigroup.IdempotentPoset S → Bool) e = false := congrFun h e
    exact absurd (he.symm.trans hf) (by decide)
  · rintro ⟨hmult, hne⟩
    have hex : ∃ e : Semigroup.IdempotentPoset S, f e = true := by
      by_contra hnone
      push Not at hnone
      apply hne
      funext e
      cases hfe : f e
      · rfl
      · exact False.elim (hnone e hfe)
    exact ⟨⟨f, hmult, hex⟩, rfl⟩

/-- The filter spectrum `FilterSpectrum S` is locally compact (`LocallyCompactSpace`). -/
instance instLocallyCompactSpace : LocallyCompactSpace (FilterSpectrum S) := by
  have hopen : IsOpen (({fun _ ↦ false} : Set (Semigroup.IdempotentPoset S → Bool))ᶜ) :=
    isClosed_singleton.isOpen_compl
  have hlc : IsLocallyClosed
      (Set.range (DFunLike.coe : FilterSpectrum S → Semigroup.IdempotentPoset S → Bool)) := by
    rw [range_coe_eq]
    exact (isClosed_charSet (S := S)).isLocallyClosed.inter hopen.isLocallyClosed
  exact isEmbedding_coe.isInducing.locallyCompactSpace hlc

/-- The filter spectrum `FilterSpectrum S` is zero-dimensional (`ZeroDimensionalSpace`). -/
instance instZeroDimensionalSpace : ZeroDimensionalSpace (FilterSpectrum S) := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) ?_
  intro χ U hχU hUo
  rw [isEmbedding_coe.isInducing.isOpen_iff] at hUo
  obtain ⟨V, hVo, hVeq⟩ := hUo
  have hχV : (χ : Semigroup.IdempotentPoset S → Bool) ∈ V := by
    rw [← hVeq] at hχU
    exact hχU
  obtain ⟨I, t, ht_open, ht_sub⟩ :=
    isOpen_pi_iff.mp hVo (χ : Semigroup.IdempotentPoset S → Bool) hχV
  let W : Set (FilterSpectrum S) := {ψ | ∀ e ∈ I, ψ e = χ e}
  have hW_eq : W = ⋂ e ∈ (I : Set (Semigroup.IdempotentPoset S)),
      (fun ψ : FilterSpectrum S ↦ ψ e) ⁻¹' {χ e} := by
    ext ψ; simp [W]
  have hW_clopen : IsClopen W := by
    rw [hW_eq]
    exact isClopen_biInter_finset fun e _ ↦
      (isClopen_discrete {χ e}).preimage (continuous_eval e)
  refine ⟨W, hW_clopen, fun e _ ↦ rfl, fun ψ hψW ↦ ?_⟩
  rw [← hVeq, Set.mem_preimage]
  refine ht_sub fun e he ↦ ?_
  rw [hψW e he]
  exact (ht_open e he).2

/-- Basic clopen compact cylinder set
$D_e = \{\chi \in \widehat{E(S)} \mid \chi(e) = \mathrm{true}\}$
associated to an idempotent $e \in E(S)$. -/
@[expose] def cylinderSet (e : Semigroup.IdempotentPoset S) :
    Set (FilterSpectrum S) :=
  {χ | χ e = true}

/-- Definitional unfolding of `FilterSpectrum.cylinderSet`. -/
theorem cylinderSet_def (e : Semigroup.IdempotentPoset S) :
    cylinderSet e = {χ | χ e = true} := rfl

/-- Membership characterization for `FilterSpectrum.cylinderSet`. -/
@[simp, grind =]
theorem mem_cylinderSet_iff {e : Semigroup.IdempotentPoset S} {χ : FilterSpectrum S} :
    χ ∈ cylinderSet e ↔ χ e = true := Iff.rfl

/-- Every cylinder set `cylinderSet e` is open in `FilterSpectrum S`. -/
theorem isOpen_cylinderSet (e : Semigroup.IdempotentPoset S) : IsOpen (cylinderSet e) :=
  (isOpen_discrete {true}).preimage (continuous_eval e)

/-- Every cylinder set `cylinderSet e` is closed in `FilterSpectrum S`. -/
theorem isClosed_cylinderSet (e : Semigroup.IdempotentPoset S) : IsClosed (cylinderSet e) :=
  (isClosed_discrete {true}).preimage (continuous_eval e)

/-- Every cylinder set `cylinderSet e` is clopen in `FilterSpectrum S`. -/
theorem isClopen_cylinderSet (e : Semigroup.IdempotentPoset S) : IsClopen (cylinderSet e) :=
  ⟨isClosed_cylinderSet e, isOpen_cylinderSet e⟩

/-- Every cylinder set `cylinderSet e` is compact in `FilterSpectrum S`. -/
theorem isCompact_cylinderSet (e : Semigroup.IdempotentPoset S) : IsCompact (cylinderSet e) := by
  have himg : (DFunLike.coe : FilterSpectrum S → Semigroup.IdempotentPoset S → Bool) ''
      cylinderSet e =
      charSet ∩ {f : Semigroup.IdempotentPoset S → Bool | f e = true} := by
    ext f
    simp only [Set.mem_image, mem_cylinderSet_iff, Set.mem_inter_iff, charSet, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨χ, hχ, rfl⟩; exact ⟨fun a b ↦ χ.map_inf a b, hχ⟩,
      fun ⟨hm, hfe⟩ ↦ ⟨⟨f, hm, ⟨e, hfe⟩⟩, hfe, rfl⟩⟩
  have hclosed : IsClosed
      ((DFunLike.coe : FilterSpectrum S → Semigroup.IdempotentPoset S → Bool) ''
        cylinderSet e) := by
    rw [himg]
    exact (isClosed_charSet (S := S)).inter (isClosed_eq (continuous_apply e) continuous_const)
  exact isEmbedding_coe.isCompact_iff.mpr hclosed.isCompact

/-- Cylinder sets preserve binary meets as intersections: `D_e ∩ D_f = D_{e ⊓ f}`. -/
@[simp, grind =]
theorem cylinderSet_inter (e f : Semigroup.IdempotentPoset S) :
    cylinderSet e ∩ cylinderSet f = cylinderSet (e ⊓ f) := by
  ext χ
  simp only [Set.mem_inter_iff, mem_cylinderSet_iff, map_inf_eq_true_iff]

/-- Inclusion of idempotents induces inclusion of cylinder sets. -/
theorem cylinderSet_mono {e f : Semigroup.IdempotentPoset S} (hef : e ≤ f) :
    cylinderSet e ⊆ cylinderSet f :=
  fun _ hχ ↦ FilterSpectrum.map_eq_true_of_le _ hef hχ

/-- Cylinder sets cover `FilterSpectrum S`. -/
theorem iUnion_cylinderSet :
    (⋃ e : Semigroup.IdempotentPoset S, cylinderSet e) = Set.univ :=
  Set.eq_univ_of_forall fun χ ↦ Set.mem_iUnion.mpr χ.exists_true

/-- Principal semilattice character $\chi_e(f) = \mathrm{decide}(e \le f)$ corresponding to the
principal filter $\uparrow e$ in $E(S)$. -/
@[expose] noncomputable def principal (e : Semigroup.IdempotentPoset S) : FilterSpectrum S where
  toFun f := @decide (e ≤ f) (Classical.propDecidable _)
  map_inf' f g := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, le_inf_iff]
  exists_true' := ⟨e, by simp only [decide_eq_true_eq, le_rfl]⟩

/-- Evaluation of the principal character `FilterSpectrum.principal e` at `f`. -/
@[simp, grind =]
theorem principal_apply (e f : Semigroup.IdempotentPoset S) :
    principal e f = @decide (e ≤ f) (Classical.propDecidable _) := rfl

/-- Membership of a principal character in a cylinder set: $\chi_e \in D_f \iff e \le f$. -/
@[grind =]
theorem mem_cylinderSet_principal_iff {e f : Semigroup.IdempotentPoset S} :
    principal e ∈ cylinderSet f ↔ e ≤ f := by
  classical
  simp only [mem_cylinderSet_iff, principal_apply, decide_eq_true_eq]

/-- Every cylinder set `cylinderSet e` is nonempty, witnessed by `principal e`. -/
theorem cylinderSet_nonempty (e : Semigroup.IdempotentPoset S) : (cylinderSet e).Nonempty :=
  ⟨principal e, mem_cylinderSet_principal_iff.mpr le_rfl⟩

/-- The principal character map `e ↦ principal e` is injective. -/
theorem principal_injective : Function.Injective (principal (S := S)) := fun e f h ↦ by
  have he : principal e ∈ cylinderSet f := h ▸ mem_cylinderSet_principal_iff.mpr le_rfl
  have hf : principal f ∈ cylinderSet e := h.symm ▸ mem_cylinderSet_principal_iff.mpr le_rfl
  exact le_antisymm (mem_cylinderSet_principal_iff.mp he) (mem_cylinderSet_principal_iff.mp hf)

/-- Equality characterization for principal characters. -/
@[simp, grind =]
theorem principal_inj {e f : Semigroup.IdempotentPoset S} :
    principal e = principal f ↔ e = f :=
  principal_injective.eq_iff

end Topology

/-- When `Semigroup.IdempotentPoset S` is nontrivial, `FilterSpectrum S` is nontrivial. -/
instance instNontrivial (S : Type u) [InverseSemigroup S]
    [Nontrivial (Semigroup.IdempotentPoset S)] :
    Nontrivial (FilterSpectrum S) :=
  let ⟨e, f, hef⟩ := exists_pair_ne (Semigroup.IdempotentPoset S)
  ⟨⟨principal e, principal f, fun h ↦ hef (principal_injective h)⟩⟩

section FiniteSpecialization

variable {S : Type u} [InverseSemigroup S] [Finite S]

/-- When `S` is finite, `FilterSpectrum S` is finite. -/
instance instFinite : Finite (FilterSpectrum S) := by
  have hfinIdem : Finite (Semigroup.IdempotentPoset S) :=
    Finite.of_injective (fun e : Semigroup.IdempotentPoset S ↦ e.val) fun _ _ h ↦
      Semigroup.IdempotentPoset.ext h
  exact Finite.of_injective (DFunLike.coe : FilterSpectrum S → Semigroup.IdempotentPoset S → Bool)
    DFunLike.coe_injective

/-- When `S` is finite, `FilterSpectrum S` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (FilterSpectrum S) :=
  DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton

/-- When `S` is finite, `FilterSpectrum S` is compact. -/
instance instCompactSpace : CompactSpace (FilterSpectrum S) :=
  Finite.compactSpace

/-- On a finite inverse semigroup, every semilattice character in `FilterSpectrum S` is
principal. -/
theorem exists_eq_principal (χ : FilterSpectrum S) :
    ∃ e : Semigroup.IdempotentPoset S, χ = principal e := by
  classical
  have hfinIdem : Finite (Semigroup.IdempotentPoset S) :=
    Finite.of_injective (fun e : Semigroup.IdempotentPoset S ↦ e.val) fun _ _ h ↦
      Semigroup.IdempotentPoset.ext h
  let _ : Fintype (Semigroup.IdempotentPoset S) := Fintype.ofFinite _
  let F : Finset (Semigroup.IdempotentPoset S) := Finset.univ.filter (fun f ↦ χ f = true)
  obtain ⟨e₀, he₀⟩ := χ.exists_true
  have hF : F.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  let m : Semigroup.IdempotentPoset S := F.inf' hF id
  have hm_true : χ m = true :=
    Finset.inf'_induction hF id (p := fun a ↦ χ a = true)
      (fun a ha b hb ↦ by rw [map_inf, ha, hb]; rfl)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  refine ⟨m, FilterSpectrum.ext fun f ↦ ?_⟩
  by_cases hmf : m ≤ f
  · rw [principal_apply, decide_eq_true hmf]
    exact χ.map_eq_true_of_le hmf hm_true
  · rw [principal_apply, decide_eq_false hmf]
    by_contra hf
    have hft : χ f = true := Bool.eq_true_of_not_eq_false hf
    exact hmf (Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hft⟩))

end FiniteSpecialization

section PrincipalEquiv

/-- Canonical bijection `Semigroup.IdempotentPoset S ≃ FilterSpectrum S` for finite `S`. -/
@[expose] noncomputable def principalEquiv (S : Type u) [InverseSemigroup S] [Finite S] :
    Semigroup.IdempotentPoset S ≃ FilterSpectrum S :=
  Equiv.ofBijective principal
    ⟨principal_injective, fun χ ↦ (exists_eq_principal χ).imp fun _ h ↦ h.symm⟩

/-- Forward evaluation of `FilterSpectrum.principalEquiv`. -/
@[simp, grind =]
theorem principalEquiv_apply (S : Type u) [InverseSemigroup S] [Finite S]
    (e : Semigroup.IdempotentPoset S) :
    principalEquiv S e = principal e := rfl

/-- Left inverse cancellation for `FilterSpectrum.principalEquiv`. -/
@[simp, grind =]
theorem principalEquiv_symm_principal (S : Type u) [InverseSemigroup S] [Finite S]
    (e : Semigroup.IdempotentPoset S) :
    (principalEquiv S).symm (principal e) = e :=
  (principalEquiv S).left_inv e

/-- Right inverse cancellation for `FilterSpectrum.principalEquiv`. -/
@[simp, grind =]
theorem principal_principalEquiv_symm (S : Type u) [InverseSemigroup S] [Finite S]
    (χ : FilterSpectrum S) :
    principal ((principalEquiv S).symm χ) = χ :=
  (principalEquiv S).right_inv χ

end PrincipalEquiv

end FilterSpectrum

/-! ### 2. Paterson Genuine Action, Universal Germ Groupoid, and Bisection Embedding -/

section IdempotentProjections

variable {S : Type u} [InverseSemigroup S]

/-- Domain idempotent projection `domIdem s = ⟨star s * s, ...⟩` in
`Semigroup.IdempotentPoset S`. -/
@[expose] def domIdem (s : S) : Semigroup.IdempotentPoset S :=
  ⟨star s * s, star_mul_self_mem_idempotents s⟩

/-- Underlying element of `domIdem s`. -/
@[simp, grind =]
theorem val_domIdem (s : S) : (domIdem s).val = star s * s := rfl

/-- Range idempotent projection `ranIdem s = ⟨s * star s, ...⟩` in
`Semigroup.IdempotentPoset S`. -/
@[expose] def ranIdem (s : S) : Semigroup.IdempotentPoset S :=
  ⟨s * star s, mul_star_self_mem_idempotents s⟩

/-- Underlying element of `ranIdem s`. -/
@[simp, grind =]
theorem val_ranIdem (s : S) : (ranIdem s).val = s * star s := rfl

/-- Domain projection of `star s` equals `ranIdem s`. -/
@[simp, grind =]
theorem domIdem_star (s : S) : domIdem (star s) = ranIdem s :=
  Semigroup.IdempotentPoset.ext (by simp only [val_domIdem, star_star, val_ranIdem])

/-- Range projection of `star s` equals `domIdem s`. -/
@[simp, grind =]
theorem ranIdem_star (s : S) : ranIdem (star s) = domIdem s :=
  Semigroup.IdempotentPoset.ext (by simp only [val_ranIdem, star_star, val_domIdem])

/-- Domain projection of an idempotent is itself. -/
@[simp, grind =]
theorem domIdem_of_idempotent (e : Semigroup.IdempotentPoset S) : domIdem e.val = e :=
  Semigroup.IdempotentPoset.ext <| by
    rw [val_domIdem, star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq]

/-- Range projection of an idempotent is itself. -/
@[simp, grind =]
theorem ranIdem_of_idempotent (e : Semigroup.IdempotentPoset S) : ranIdem e.val = e :=
  Semigroup.IdempotentPoset.ext <| by
    rw [val_ranIdem, star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq]

/-- Conjugation of an idempotent `e` by `s`: `conjIdem s e = ⟨star s * e.val * s, ...⟩`. -/
@[expose] def conjIdem (s : S) (e : Semigroup.IdempotentPoset S) : Semigroup.IdempotentPoset S :=
  ⟨star s * e.val * s, conj_mem_idempotents s e.isIdempotent⟩

/-- Underlying element of `conjIdem s e`. -/
@[simp, grind =]
theorem val_conjIdem (s : S) (e : Semigroup.IdempotentPoset S) :
    (conjIdem s e).val = star s * e.val * s := rfl

/-- Domain projection is monotone with respect to `NaturalLE`. -/
theorem domIdem_mono {a b : S} (h : NaturalLE a b) : domIdem a ≤ domIdem b := by
  rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left, val_domIdem, val_domIdem]
  obtain ⟨e, he, rfl⟩ := (exists_mul_idempotent_iff a b).mpr h
  have hsb := star_mul_self_mem_idempotents b
  rw [star_mul, star_eq_self_of_mem_idempotents he]
  calc
    e * star b * (b * e) * (star b * b) = e * ((star b * b) * e) * (star b * b) := by
      simp only [mul_assoc]
    _ = e * (e * ((star b * b) * (star b * b))) := by
      rw [InverseSemigroup.comm_of_idempotent hsb he]; simp only [mul_assoc]
    _ = e * star b * (b * e) := by
      rw [mem_idempotents_iff.mp hsb, InverseSemigroup.comm_of_idempotent he hsb]
      simp only [mul_assoc]

/-- Domain projection of a composable product `a * b` (when `domIdem a = ranIdem b`) is
`domIdem b`. -/
theorem domIdem_mul_of_dom_eq_ran {a b : S} (h : domIdem a = ranIdem b) :
    domIdem (a * b) = domIdem b := by
  ext
  have hv : star a * a = b * star b := congrArg Semigroup.IdempotentPoset.val h
  simp only [val_domIdem, star_mul]
  calc
    star b * star a * (a * b) = star b * ((star a * a) * b) := by simp only [mul_assoc]
    _ = star b * b := by rw [hv, InverseSemigroup.mul_star_mul_self b]

/-- Conjugation by `s` distributes over binary meets of idempotents. -/
theorem conjIdem_inf (s : S) (e f : Semigroup.IdempotentPoset S) :
    conjIdem s (e ⊓ f) = conjIdem s e ⊓ conjIdem s f := by
  ext
  simp only [val_conjIdem, Semigroup.IdempotentPoset.val_inf]
  calc
    star s * (e.val * f.val) * s = (star s * s * star s) * (e.val * f.val) * s := by
      rw [star_mul_self_mul_star s]
    _ = star s * ((s * star s) * e.val) * f.val * s := by simp only [mul_assoc]
    _ = star s * (e.val * (s * star s)) * f.val * s := by
      rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents s) e.isIdempotent]
    _ = (star s * e.val * s) * (star s * f.val * s) := by simp only [mul_assoc]

/-- Conjugation by `s` sends `ranIdem s` to `domIdem s`. -/
theorem conjIdem_ranIdem (s : S) : conjIdem s (ranIdem s) = domIdem s := by
  ext
  simp only [val_conjIdem, val_ranIdem, val_domIdem, ← mul_assoc, star_mul_self_mul_star]

/-- Conjugation by a product `s * t` composes in reverse order. -/
theorem conjIdem_mul (s t : S) (e : Semigroup.IdempotentPoset S) :
    conjIdem (s * t) e = conjIdem t (conjIdem s e) := by
  ext
  simp only [val_conjIdem, star_mul, mul_assoc]

/-- Conjugating by `star s` then by `s` restricts to `domIdem s ⊓ e`. -/
theorem conjIdem_star_conjIdem (s : S) (e : Semigroup.IdempotentPoset S) :
    conjIdem s (conjIdem (star s) e) = domIdem s ⊓ e := by
  ext
  simp only [val_conjIdem, star_star, Semigroup.IdempotentPoset.val_inf, val_domIdem]
  calc
    star s * (s * e.val * star s) * s = (star s * s) * (e.val * (star s * s)) := by
      simp only [mul_assoc]
    _ = (star s * s) * ((star s * s) * e.val) := by
      rw [InverseSemigroup.comm_of_idempotent e.isIdempotent (star_mul_self_mem_idempotents s)]
    _ = (star s * s) * e.val := by
      rw [← mul_assoc, mem_idempotents_iff.mp (star_mul_self_mem_idempotents s)]

/-- Every conjugate `conjIdem s e` lies below `domIdem s`. -/
theorem conjIdem_le_domIdem (s : S) (e : Semigroup.IdempotentPoset S) :
    conjIdem s e ≤ domIdem s := by
  rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left, val_conjIdem, val_domIdem]
  calc
    star s * e.val * s * (star s * s) = star s * e.val * (s * star s * s) := by
      simp only [mul_assoc]
    _ = star s * e.val * s := by rw [InverseSemigroup.mul_star_mul_self s]

end IdempotentProjections

section PatersonActionAndGroupoid

/-- The open partial homeomorphism $\varphi_s : D_{s^* s} \to D_{s s^*}$ on `FilterSpectrum S`
sending $\chi \mapsto (e \mapsto \chi(s^* e s))$. -/
@[expose] noncomputable def patersonPartialHomeomorph (S : Type u) [InverseSemigroup S] (s : S) :
    OpenPartialHomeomorph (FilterSpectrum S) (FilterSpectrum S) where
  toFun χ := @dite _ (χ ∈ FilterSpectrum.cylinderSet (domIdem s)) (Classical.propDecidable _)
    (fun h ↦ ⟨fun e ↦ χ (conjIdem s e), fun e f ↦ by rw [conjIdem_inf, χ.map_inf],
      ⟨ranIdem s, by rw [conjIdem_ranIdem]; exact h⟩⟩)
    (fun _ ↦ χ)
  invFun χ := @dite _ (χ ∈ FilterSpectrum.cylinderSet (domIdem (star s)))
    (Classical.propDecidable _)
    (fun h ↦ ⟨fun e ↦ χ (conjIdem (star s) e), fun e f ↦ by rw [conjIdem_inf, χ.map_inf],
      ⟨ranIdem (star s), by rw [conjIdem_ranIdem]; exact h⟩⟩)
    (fun _ ↦ χ)
  source := FilterSpectrum.cylinderSet (domIdem s)
  target := FilterSpectrum.cylinderSet (ranIdem s)
  map_source' χ hχ := by
    rw [FilterSpectrum.mem_cylinderSet_iff, dite_eq_left hχ, FilterSpectrum.coe_mk,
      conjIdem_ranIdem]
    exact FilterSpectrum.mem_cylinderSet_iff.mp hχ
  map_target' χ hχ := by
    have hχ' : χ ∈ FilterSpectrum.cylinderSet (domIdem (star s)) := by rwa [domIdem_star]
    rw [FilterSpectrum.mem_cylinderSet_iff, dite_eq_left hχ', FilterSpectrum.coe_mk,
      ← ranIdem_star, conjIdem_ranIdem]
    exact FilterSpectrum.mem_cylinderSet_iff.mp hχ'
  left_inv' χ hχ := by
    refine FilterSpectrum.ext fun e ↦ ?_
    have hψ :
        (@dite (FilterSpectrum S) (χ ∈ FilterSpectrum.cylinderSet (domIdem s))
          (Classical.propDecidable _)
          (fun h ↦ ⟨fun e ↦ χ (conjIdem s e), fun a b ↦ by rw [conjIdem_inf, χ.map_inf],
            ⟨ranIdem s, by rw [conjIdem_ranIdem]; exact h⟩⟩)
          (fun _ ↦ χ)) ∈ FilterSpectrum.cylinderSet (domIdem (star s)) := by
      rw [domIdem_star, FilterSpectrum.mem_cylinderSet_iff, dite_eq_left hχ,
        FilterSpectrum.coe_mk, conjIdem_ranIdem]
      exact FilterSpectrum.mem_cylinderSet_iff.mp hχ
    rw [dite_eq_left hψ, FilterSpectrum.coe_mk, dite_eq_left hχ, FilterSpectrum.coe_mk,
      conjIdem_star_conjIdem, χ.map_inf, FilterSpectrum.mem_cylinderSet_iff.mp hχ, Bool.true_and]
  right_inv' χ hχ := by
    have hχ' : χ ∈ FilterSpectrum.cylinderSet (domIdem (star s)) := by rwa [domIdem_star]
    refine FilterSpectrum.ext fun e ↦ ?_
    have hψ :
        (@dite (FilterSpectrum S) (χ ∈ FilterSpectrum.cylinderSet (domIdem (star s)))
          (Classical.propDecidable _)
          (fun h ↦ ⟨fun e ↦ χ (conjIdem (star s) e),
            fun a b ↦ by rw [conjIdem_inf, χ.map_inf],
            ⟨ranIdem (star s), by rw [conjIdem_ranIdem]; exact h⟩⟩)
          (fun _ ↦ χ)) ∈ FilterSpectrum.cylinderSet (domIdem s) := by
      rw [FilterSpectrum.mem_cylinderSet_iff, dite_eq_left hχ', FilterSpectrum.coe_mk,
        ← ranIdem_star, conjIdem_ranIdem]
      exact FilterSpectrum.mem_cylinderSet_iff.mp hχ'
    have hconj : conjIdem (star s) (conjIdem s e) = domIdem (star s) ⊓ e := by
      simpa only [star_star] using conjIdem_star_conjIdem (star s) e
    rw [dite_eq_left hψ, FilterSpectrum.coe_mk, dite_eq_left hχ', FilterSpectrum.coe_mk, hconj,
      χ.map_inf, FilterSpectrum.mem_cylinderSet_iff.mp hχ', Bool.true_and]
  open_source := FilterSpectrum.isOpen_cylinderSet (domIdem s)
  open_target := FilterSpectrum.isOpen_cylinderSet (ranIdem s)
  continuousOn_toFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    refine FilterSpectrum.isEmbedding_coe.continuous_iff.mpr ?_
    refine continuous_pi fun e ↦ ?_
    have heq :
        (fun χ : FilterSpectrum.cylinderSet (domIdem s) ↦
          (DFunLike.coe ∘
            (FilterSpectrum.cylinderSet (domIdem s)).domRestrict
              (fun χ : FilterSpectrum S ↦
                @dite _ (χ ∈ FilterSpectrum.cylinderSet (domIdem s)) (Classical.propDecidable _)
                  (fun h ↦ (⟨fun e ↦ χ (conjIdem s e),
                    fun a b ↦ by rw [conjIdem_inf, χ.map_inf],
                    ⟨ranIdem s, by rw [conjIdem_ranIdem]; exact h⟩⟩ : FilterSpectrum S))
                  (fun _ ↦ χ))) χ e) =
          fun χ ↦ χ.1 (conjIdem s e) := by
      ext χ
      dsimp only [Function.comp_apply, Set.domRestrict_apply]
      have hχ : χ.1 ∈ FilterSpectrum.cylinderSet (domIdem s) := χ.2
      simp only [hχ, ↓reduceDIte, FilterSpectrum.coe_mk]
    rw [heq]
    exact (FilterSpectrum.continuous_eval (conjIdem s e)).comp continuous_subtype_val
  continuousOn_invFun := by
    classical
    rw [← domIdem_star s, continuousOn_iff_continuous_domRestrict]
    refine FilterSpectrum.isEmbedding_coe.continuous_iff.mpr ?_
    refine continuous_pi fun e ↦ ?_
    have heq :
        (fun χ : FilterSpectrum.cylinderSet (domIdem (star s)) ↦
          (DFunLike.coe ∘
            (FilterSpectrum.cylinderSet (domIdem (star s))).domRestrict
              (fun χ : FilterSpectrum S ↦
                @dite _ (χ ∈ FilterSpectrum.cylinderSet (domIdem (star s)))
                  (Classical.propDecidable _)
                  (fun h ↦ (⟨fun e ↦ χ (conjIdem (star s) e),
                    fun a b ↦ by rw [conjIdem_inf, χ.map_inf],
                    ⟨ranIdem (star s), by rw [conjIdem_ranIdem]; exact h⟩⟩ : FilterSpectrum S))
                  (fun _ ↦ χ))) χ e) =
          fun χ ↦ χ.1 (conjIdem (star s) e) := by
      ext χ
      dsimp only [Function.comp_apply, Set.domRestrict_apply]
      have hχ : χ.1 ∈ FilterSpectrum.cylinderSet (domIdem (star s)) := χ.2
      simp only [hχ, ↓reduceDIte, FilterSpectrum.coe_mk]
    rw [heq]
    exact (FilterSpectrum.continuous_eval (conjIdem (star s) e)).comp continuous_subtype_val

/-- Source of `patersonPartialHomeomorph S s` is `FilterSpectrum.cylinderSet (domIdem s)`. -/
@[simp, grind =]
theorem patersonPartialHomeomorph_source (S : Type u) [InverseSemigroup S] (s : S) :
    (patersonPartialHomeomorph S s).source = FilterSpectrum.cylinderSet (domIdem s) := rfl

/-- Target of `patersonPartialHomeomorph S s` is `FilterSpectrum.cylinderSet (ranIdem s)`. -/
@[simp, grind =]
theorem patersonPartialHomeomorph_target (S : Type u) [InverseSemigroup S] (s : S) :
    (patersonPartialHomeomorph S s).target = FilterSpectrum.cylinderSet (ranIdem s) := rfl

/-- Pointwise evaluation of `patersonPartialHomeomorph S s` on its domain. -/
@[simp, grind =]
theorem patersonPartialHomeomorph_apply_eval {S : Type u} [InverseSemigroup S] {s : S}
    {χ : FilterSpectrum S} (hχ : χ ∈ FilterSpectrum.cylinderSet (domIdem s))
    (e : Semigroup.IdempotentPoset S) :
    patersonPartialHomeomorph S s χ e = χ (conjIdem s e) := by
  change (patersonPartialHomeomorph S s).toFun χ e = χ (conjIdem s e)
  dsimp only [patersonPartialHomeomorph]
  rw [dite_eq_left hχ, FilterSpectrum.coe_mk]

/-- Evaluation of `patersonPartialHomeomorph S s` on `principal (domIdem s)` gives
`principal (ranIdem s)`. -/
@[simp, grind =]
theorem patersonPartialHomeomorph_principal_domIdem {S : Type u} [InverseSemigroup S] (s : S) :
    patersonPartialHomeomorph S s (FilterSpectrum.principal (domIdem s)) =
      FilterSpectrum.principal (ranIdem s) := by
  refine FilterSpectrum.ext fun e ↦ ?_
  have hmem : FilterSpectrum.principal (domIdem s) ∈ FilterSpectrum.cylinderSet (domIdem s) :=
    FilterSpectrum.mem_cylinderSet_principal_iff.mpr le_rfl
  rw [patersonPartialHomeomorph_apply_eval hmem, FilterSpectrum.principal_apply,
    FilterSpectrum.principal_apply]
  classical
  rw [decide_eq_decide]
  simp only [Semigroup.IdempotentPoset.le_iff_mul_eq_left, val_domIdem, val_conjIdem, val_ranIdem]
  constructor
  · intro h
    have hmul := congrArg (fun x ↦ s * x * star s) h
    have hlhs : s * (star s * s * (star s * e.val * s)) * star s = (s * star s) * e.val := by
      calc
        s * (star s * s * (star s * e.val * s)) * star s
            = (s * star s * s) * star s * e.val * (s * star s) := by simp only [mul_assoc]
        _ = (s * star s) * e.val * (s * star s) := by
            rw [InverseSemigroup.mul_star_mul_self s]
        _ = (s * star s) * ((s * star s) * e.val) := by
            rw [mul_assoc, InverseSemigroup.comm_of_idempotent e.isIdempotent
              (mul_star_self_mem_idempotents s)]
        _ = (s * star s) * e.val := by
            rw [← mul_assoc, mem_idempotents_iff.mp (mul_star_self_mem_idempotents s)]
    have hrhs : s * (star s * s) * star s = s * star s := by
      rw [← mul_assoc s (star s) s, InverseSemigroup.mul_star_mul_self s]
    exact (hlhs.symm.trans hmul).trans hrhs
  · intro h
    calc
      star s * s * (star s * e.val * s) = (star s * s * star s) * e.val * s := by
        simp only [mul_assoc]
      _ = star s * e.val * s := by rw [star_mul_self_mul_star s]
      _ = star s * ((s * star s) * e.val) * s := by
        calc
          star s * e.val * s = (star s * s * star s) * e.val * s := by
            rw [star_mul_self_mul_star s]
          _ = star s * ((s * star s) * e.val) * s := by simp only [mul_assoc]
      _ = star s * s := by rw [h, ← mul_assoc, star_mul_self_mul_star s]

/-- Paterson's canonical genuine action of an inverse semigroup `S` on `FilterSpectrum S`. -/
@[expose] noncomputable def patersonAction (S : Type u) [InverseSemigroup S] :
    GenuineAction S (FilterSpectrum S) :=
  GenuineAction.ofOpenPartialHomeomorph (patersonPartialHomeomorph S)
    (fun s t χ ↦ by
      simp only [patersonPartialHomeomorph_source, FilterSpectrum.mem_cylinderSet_iff]
      have hst : domIdem (s * t) = conjIdem t (domIdem s) := by
        ext; simp only [val_domIdem, val_conjIdem, star_mul, mul_assoc]
      rw [hst]
      constructor
      · intro h
        have hdomt : χ (domIdem t) = true :=
          χ.map_eq_true_of_le (conjIdem_le_domIdem t (domIdem s)) h
        refine ⟨hdomt, ?_⟩
        rw [patersonPartialHomeomorph_apply_eval hdomt]
        exact h
      · rintro ⟨hdomt, hdoms⟩
        rwa [patersonPartialHomeomorph_apply_eval hdomt] at hdoms)
    (fun s t χ hχt hχs ↦ by
      have hχst : χ ∈ (patersonPartialHomeomorph S (s * t)).source := by
        simp only [patersonPartialHomeomorph_source,
          FilterSpectrum.mem_cylinderSet_iff] at hχt hχs ⊢
        have hst : domIdem (s * t) = conjIdem t (domIdem s) := by
          ext; simp only [val_domIdem, val_conjIdem, star_mul, mul_assoc]
        rw [hst, ← patersonPartialHomeomorph_apply_eval hχt]
        exact hχs
      refine FilterSpectrum.ext fun e ↦ ?_
      rw [patersonPartialHomeomorph_apply_eval hχst, patersonPartialHomeomorph_apply_eval hχs,
        patersonPartialHomeomorph_apply_eval hχt, conjIdem_mul])
    (by
      refine eq_univ_of_forall fun χ ↦ ?_
      obtain ⟨e, he⟩ := χ.exists_true
      refine mem_iUnion.mpr ⟨e.val, mem_iUnion.mpr ⟨e.isIdempotent, ?_⟩⟩
      rwa [patersonPartialHomeomorph_source, domIdem_of_idempotent])

/-- Domain of `s` under `patersonAction S` is `FilterSpectrum.cylinderSet (domIdem s)`. -/
@[simp, grind =]
theorem patersonAction_dom (S : Type u) [InverseSemigroup S] (s : S) :
    (patersonAction S).toPartialAction.dom s = FilterSpectrum.cylinderSet (domIdem s) :=
  GenuineAction.dom_ofOpenPartialHomeomorph _ _ _ _ s

/-- Image of `s` under `patersonAction S` is `FilterSpectrum.cylinderSet (ranIdem s)`. -/
@[simp, grind =]
theorem patersonAction_im (S : Type u) [InverseSemigroup S] (s : S) :
    (patersonAction S).toPartialAction.im s = FilterSpectrum.cylinderSet (ranIdem s) :=
  GenuineAction.im_ofOpenPartialHomeomorph _ _ _ _ s

/-- Pointwise evaluation of `patersonAction S` on `χ ∈ dom s`. -/
@[simp, grind =]
theorem patersonAction_act {S : Type u} [InverseSemigroup S] {s : S} {χ : FilterSpectrum S}
    (hχ : χ ∈ (patersonAction S).toPartialAction.dom s) (e : Semigroup.IdempotentPoset S) :
    (patersonAction S).toPartialAction.act s χ hχ e = χ (conjIdem s e) := by
  have hact :
      (patersonAction S).toPartialAction.act s χ hχ = patersonPartialHomeomorph S s χ :=
    GenuineAction.act_ofOpenPartialHomeomorph _ _ _ _ s _
  rw [hact]
  exact patersonPartialHomeomorph_apply_eval (patersonAction_dom S s ▸ hχ) e

/-- Paterson's universal groupoid $\mathcal{G}_u(S)$ realized as the germ groupoid of
`patersonAction S`. -/
abbrev PatersonGroupoid (S : Type u) [InverseSemigroup S] : Type u :=
  GermGroupoid (patersonAction S).toPartialAction

/-- The object space of `PatersonGroupoid S` is Hausdorff (`T2Space`). -/
instance instT2SpacePatersonGroupoid (S : Type u) [InverseSemigroup S] :
    T2Space (PatersonGroupoid S) :=
  (GermGroupoid.objHomeomorph (patersonAction S).toPartialAction).isEmbedding.t2Space

/-- The object space of `PatersonGroupoid S` is locally compact (`LocallyCompactSpace`). -/
instance instLocallyCompactSpacePatersonGroupoid (S : Type u) [InverseSemigroup S] :
    LocallyCompactSpace (PatersonGroupoid S) :=
  (GermGroupoid.objHomeomorph _).isOpenEmbedding.locallyCompactSpace

/-- The object space of `PatersonGroupoid S` is zero-dimensional (`ZeroDimensionalSpace`). -/
instance instZeroDimensionalSpacePatersonGroupoid (S : Type u) [InverseSemigroup S] :
    ZeroDimensionalSpace (PatersonGroupoid S) := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  have hb := isTopologicalBasis_isClopen (X := FilterSpectrum S)
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) ?_
  intro x U hxU hUo
  let e := GermGroupoid.objHomeomorph (patersonAction S).toPartialAction
  obtain ⟨W, hWc, hxeW, hWU⟩ := hb.mem_nhds_iff.mp
    ((hUo.preimage e.symm.continuous).mem_nhds (by simpa [e] using hxU))
  refine ⟨e.symm '' W, ?_, ⟨e x, hxeW, e.symm_apply_apply x⟩, ?_⟩
  · have hpre : e.symm '' W = e ⁻¹' W := by
      ext z
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ by subst hyz; simpa using hy,
        fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩⟩
    rw [hpre]
    exact ⟨hWc.isClosed.preimage e.continuous, hWc.isOpen.preimage e.continuous⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hWU hy

private theorem continuous_germMk_dom {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]
    (θ : PartialAction S X) (s : S) :
    Continuous (fun x : θ.dom s ↦ θ.germMk s x.1 x.2) := by
  refine θ.isTopologicalBasis_germBasis.continuous_iff.mpr ?_
  rintro _ ⟨t, V, hV, _, rfl⟩
  have hpre : (fun x : θ.dom s ↦ θ.germMk s x.1 x.2) ⁻¹' θ.basicGermSet t V =
      ⋃ (r : S) (_ : NaturalLE r s ∧ NaturalLE r t), Subtype.val ⁻¹' (V ∩ θ.dom r) := by
    ext ⟨x, hxs⟩
    simp only [Set.mem_preimage, WeakPartialAction.mem_basicGermSet_iff, Set.mem_iUnion,
      Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨y, hyV, hyt, heq⟩
      obtain ⟨hyx, r, hxr, hrt, hrs⟩ := WeakPartialAction.germMk_eq_germMk_iff.mp heq
      subst hyx
      exact ⟨r, ⟨hrs, hrt⟩, hyV, hxr⟩
    · rintro ⟨r, ⟨hrs, hrt⟩, hxV, hxr⟩
      exact ⟨x, hxV, θ.dom_mono hrt hxr,
        (θ.germMk_eq_of_naturalLE hrt hxr _).symm.trans (θ.germMk_eq_of_naturalLE hrs hxr hxs)⟩
  rw [hpre]
  exact isOpen_iUnion fun r ↦ isOpen_iUnion fun _ ↦
    (hV.inter (θ.isOpen_dom r)).preimage continuous_subtype_val

private theorem isCompact_basicGermSet {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]
    (θ : PartialAction S X) (s : S) {U : Set X} (hUc : IsCompact U) (hUs : U ⊆ θ.dom s) :
    IsCompact (θ.basicGermSet s U) := by
  let K : Set (θ.dom s) := Subtype.val ⁻¹' U
  have hKc : IsCompact K := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Set.image_preimage_eq_inter_range,
      Subtype.range_coe, Set.inter_eq_left.mpr hUs]
    exact hUc
  have himg : (fun x : θ.dom s ↦ θ.germMk s x.1 x.2) '' K = θ.basicGermSet s U := by
    ext g
    simp only [Set.mem_image, Set.mem_preimage, K, WeakPartialAction.mem_basicGermSet_iff,
      Subtype.exists]
    exact ⟨by rintro ⟨σ, hσs, hσU, rfl⟩; exact ⟨σ, hσU, hσs, rfl⟩,
      by rintro ⟨σ, hσU, hσs, rfl⟩; exact ⟨σ, hσs, hσU, rfl⟩⟩
  rw [← himg]
  exact hKc.image (continuous_germMk_dom θ s)

private theorem isOpenBisection_basicGermSet {S X : Type*} [InverseSemigroup S] [TopologicalSpace X]
    (θ : PartialAction S X) (s : S) {U : Set X} (hUo : IsOpen U) (hUs : U ⊆ θ.dom s) :
    PaperLib.CategoryTheory.IsOpenBisection
      ((GermGroupoid.totalEquiv θ).symm '' θ.basicGermSet s U) := by
  let B : Set (Quiver.Total (GermGroupoid θ)) :=
    (GermGroupoid.totalEquiv θ).symm '' θ.basicGermSet s U
  have hBo : IsOpen B := by
    change IsOpen ((GermGroupoid.totalHomeomorph θ).symm '' θ.basicGermSet s U)
    rw [(GermGroupoid.totalHomeomorph θ).symm.isOpen_image]
    exact θ.isTopologicalBasis_germBasis.isOpen ⟨s, U, hUo, hUs, rfl⟩
  have hB_left_mem : ∀ b : B, b.1.left.toObj ∈ U := fun ⟨b, hb⟩ ↦ by
    obtain ⟨g, ⟨σ, hσU, hσs, rfl⟩, hgb⟩ := hb
    have hb_eq : GermGroupoid.totalEquiv θ b = θ.germMk s σ hσs := by
      simpa using congrArg (GermGroupoid.totalEquiv θ) hgb.symm
    have hleft : b.left.toObj = σ :=
      (GermGroupoid.germSource_totalEquiv θ b).symm.trans
        (congrArg θ.germSource hb_eq)
    exact hleft ▸ hσU
  let φ : B ≃ₜ U :=
    { toFun b := ⟨b.1.left.toObj, hB_left_mem b⟩
      invFun u := ⟨(GermGroupoid.totalEquiv θ).symm (θ.germMk s u.1 (hUs u.2)),
        ⟨_, ⟨u.1, u.2, hUs u.2, rfl⟩, rfl⟩⟩
      left_inv b := by
        obtain ⟨b, hb⟩ := b
        obtain ⟨g, ⟨σ, hσU, hσs, rfl⟩, hgb⟩ := hb
        have hb_eq : GermGroupoid.totalEquiv θ b = θ.germMk s σ hσs := by
          simpa using congrArg (GermGroupoid.totalEquiv θ) hgb.symm
        have hleft : b.left.toObj = σ :=
          (GermGroupoid.germSource_totalEquiv θ b).symm.trans
            (congrArg θ.germSource hb_eq)
        apply Subtype.ext
        apply (GermGroupoid.totalEquiv θ).injective
        rw [(GermGroupoid.totalEquiv θ).apply_symm_apply, hb_eq]
        subst hleft
        rfl
      right_inv u := Subtype.ext rfl
      continuous_toFun :=
        (((GermGroupoid.objHomeomorph θ).continuous.comp
          (TauCeti.IsTopologicalGroupoid.continuous_source.comp
            continuous_subtype_val))).subtype_mk _
      continuous_invFun := by
        have h1 : Continuous (fun u : U ↦ (⟨u.1, hUs u.2⟩ : θ.dom s)) :=
          continuous_subtype_val.subtype_mk _
        have h2 : Continuous (fun u : U ↦ θ.germMk s u.1 (hUs u.2)) :=
          (continuous_germMk_dom θ s).comp h1
        exact ((GermGroupoid.totalHomeomorph θ).symm.continuous.comp h2).subtype_mk _ }
  have hfacL : B.domRestrict Quiver.Total.left =
      ⇑(GermGroupoid.objHomeomorph θ).symm ∘ Subtype.val ∘ φ := by
    funext b; exact GermGroupoid.ext rfl
  have hfacR : B.domRestrict Quiver.Total.right =
      ⇑(GermGroupoid.objHomeomorph θ).symm ∘ (Subtype.val : θ.im s → X) ∘ θ.homeomorph s ∘
        (fun u : U ↦ (⟨u.1, hUs u.2⟩ : θ.dom s)) ∘ φ := by
    funext b
    apply GermGroupoid.ext
    change b.1.right.toObj = θ.act s b.1.left.toObj (hUs (hB_left_mem b))
    obtain ⟨b, hb⟩ := b
    obtain ⟨g, ⟨σ, hσU, hσs, rfl⟩, hgb⟩ := hb
    have hb_eq : GermGroupoid.totalEquiv θ b = θ.germMk s σ hσs := by
      simpa using congrArg (GermGroupoid.totalEquiv θ) hgb.symm
    have hleft : b.left.toObj = σ :=
      (GermGroupoid.germSource_totalEquiv θ b).symm.trans
        (congrArg θ.germSource hb_eq)
    have hright : b.right.toObj = θ.act s σ hσs :=
      (GermGroupoid.germTarget_totalEquiv θ b).symm.trans
        (congrArg θ.germTarget hb_eq)
    subst hleft
    exact hright
  refine ⟨hBo, ?_, ?_⟩
  · rw [hfacL]
    exact (GermGroupoid.objHomeomorph θ).symm.isOpenEmbedding.comp
      (hUo.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding)
  · rw [hfacR]
    have hincl : Topology.IsOpenEmbedding (fun u : U ↦ (⟨u.1, hUs u.2⟩ : θ.dom s)) :=
      .inclusion hUs (hUo.preimage continuous_subtype_val)
    exact (GermGroupoid.objHomeomorph θ).symm.isOpenEmbedding.comp
      ((θ.isOpen_im s).isOpenEmbedding_subtypeVal.comp
        ((θ.homeomorph s).isOpenEmbedding.comp (hincl.comp φ.isOpenEmbedding)))

/-- Paterson's universal groupoid `PatersonGroupoid S` is an ample topological groupoid. -/
noncomputable instance instIsAmpleGroupoidPatersonGroupoid (S : Type u) [InverseSemigroup S] :
    PaperLib.CategoryTheory.IsAmpleGroupoid (PatersonGroupoid S) where
  toIsTopologicalGroupoid :=
    InverseSemigroup.instIsTopologicalGroupoidGermGroupoid (patersonAction S).toPartialAction
  exists_topologicalBasis := by
    let θ := (patersonAction S).toPartialAction
    let ℬ₀ : Set (Set θ.GermSpace) :=
      {C | ∃ (s : S) (W : Set (FilterSpectrum S)),
        IsCompact W ∧ IsOpen W ∧ W ⊆ θ.dom s ∧ C = θ.basicGermSet s W}
    have hℬ₀_basis : TopologicalSpace.IsTopologicalBasis ℬ₀ := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨s, W, _, hWo, hWs, rfl⟩
        exact θ.isTopologicalBasis_germBasis.isOpen ⟨s, W, hWo, hWs, rfl⟩
      · intro g O hgO hOo
        obtain ⟨_, ⟨s, V, hVo, hVs, rfl⟩, ⟨χ, hχV, hχs, rfl⟩, hsubO⟩ :=
          θ.isTopologicalBasis_germBasis.mem_nhds_iff.mp (hOo.mem_nhds hgO)
        obtain ⟨W, hWc, hχW, hWV⟩ :=
          (isTopologicalBasis_isClopen (X := FilterSpectrum S)).mem_nhds_iff.mp
            (hVo.mem_nhds hχV)
        have hWs : W ⊆ θ.dom s := hWV.trans hVs
        have hWdom : W ⊆ FilterSpectrum.cylinderSet (domIdem s) := by
          change W ⊆ (patersonAction S).toPartialAction.dom s at hWs
          rwa [patersonAction_dom] at hWs
        have hWcomp : IsCompact W :=
          (FilterSpectrum.isCompact_cylinderSet (domIdem s)).of_isClosed_subset hWc.isClosed hWdom
        exact ⟨θ.basicGermSet s W, ⟨s, W, hWcomp, hWc.isOpen, hWs, rfl⟩,
          ⟨χ, hχW, hχs, rfl⟩, fun g' ⟨y, hyW, hys, hy_eq⟩ ↦ hsubO ⟨y, hWV hyW, hys, hy_eq⟩⟩
    let ℬ : Set (Set (Quiver.Total (PatersonGroupoid S))) :=
      {B | ∃ (s : S) (W : Set (FilterSpectrum S)),
        IsCompact W ∧ IsOpen W ∧ W ⊆ θ.dom s ∧
          B = (GermGroupoid.totalEquiv θ).symm '' θ.basicGermSet s W}
    refine ⟨ℬ, TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, ?_⟩
    · rintro _ ⟨s, W, _, hWo, hWs, rfl⟩
      change IsOpen ((GermGroupoid.totalHomeomorph θ).symm '' θ.basicGermSet s W)
      rw [(GermGroupoid.totalHomeomorph θ).symm.isOpen_image]
      exact θ.isTopologicalBasis_germBasis.isOpen ⟨s, W, hWo, hWs, rfl⟩
    · intro a U haU hUo
      let e := GermGroupoid.totalHomeomorph θ
      have haV : e a ∈ e.symm ⁻¹' U := by simpa [e] using haU
      obtain ⟨C, ⟨s, W, hWcomp, hWo, hWs, rfl⟩, haC, hCU⟩ :=
        hℬ₀_basis.mem_nhds_iff.mp ((hUo.preimage e.symm.continuous).mem_nhds haV)
      refine ⟨e.symm '' θ.basicGermSet s W, ⟨s, W, hWcomp, hWo, hWs, ?_⟩,
        ⟨e a, haC, e.symm_apply_apply a⟩, fun _ ⟨g, hg, hge⟩ ↦ hge ▸ hCU hg⟩
      rw [GermGroupoid.coe_totalHomeomorph_symm]
    · rintro _ ⟨s, W, hWcomp, hWo, hWs, rfl⟩
      refine ⟨?_, isOpenBisection_basicGermSet θ s hWo hWs⟩
      change IsCompact ((GermGroupoid.totalHomeomorph θ).symm '' θ.basicGermSet s W)
      exact (isCompact_basicGermSet θ s hWcomp hWs).image
        (GermGroupoid.totalHomeomorph θ).symm.continuous

/-- The canonical compact open bisection slice $U_s \subseteq \mathcal{G}_u(S)$ associated to an
element $s \in S$. -/
@[expose] noncomputable def patersonSlice (S : Type u) [InverseSemigroup S] (s : S) :
    Set (Quiver.Total (PatersonGroupoid S)) :=
  (GermGroupoid.totalEquiv (patersonAction S).toPartialAction).symm ''
    (patersonAction S).toPartialAction.basicGermSet s ((patersonAction S).toPartialAction.dom s)

/-- Definitional unfolding of `patersonSlice`. -/
theorem patersonSlice_def (S : Type u) [InverseSemigroup S] (s : S) :
    patersonSlice S s =
      (GermGroupoid.totalEquiv (patersonAction S).toPartialAction).symm ''
        (patersonAction S).toPartialAction.basicGermSet s
          ((patersonAction S).toPartialAction.dom s) := rfl

/-- Membership characterization of `patersonSlice S s`. -/
theorem mem_patersonSlice_iff {S : Type u} [InverseSemigroup S] {s : S}
    {a : Quiver.Total (PatersonGroupoid S)} :
    a ∈ patersonSlice S s ↔
      GermGroupoid.totalEquiv (patersonAction S).toPartialAction a ∈
        (patersonAction S).toPartialAction.basicGermSet s
          ((patersonAction S).toPartialAction.dom s) := by
  rw [patersonSlice_def, (GermGroupoid.totalEquiv _).image_symm_eq_preimage, Set.mem_preimage]

/-- Every Paterson slice `patersonSlice S s` is open in `Quiver.Total (PatersonGroupoid S)`. -/
theorem isOpen_patersonSlice (S : Type u) [InverseSemigroup S] (s : S) :
    IsOpen (patersonSlice S s) := by
  let θ := (patersonAction S).toPartialAction
  change IsOpen ((GermGroupoid.totalHomeomorph θ).symm '' θ.basicGermSet s (θ.dom s))
  rw [(GermGroupoid.totalHomeomorph θ).symm.isOpen_image]
  exact θ.isTopologicalBasis_germBasis.isOpen ⟨s, θ.dom s, θ.isOpen_dom s, Subset.rfl, rfl⟩

/-- Every Paterson slice `patersonSlice S s` is compact in `Quiver.Total (PatersonGroupoid S)`. -/
theorem isCompact_patersonSlice (S : Type u) [InverseSemigroup S] (s : S) :
    IsCompact (patersonSlice S s) := by
  let θ := (patersonAction S).toPartialAction
  change IsCompact ((GermGroupoid.totalHomeomorph θ).symm '' θ.basicGermSet s (θ.dom s))
  have hdom : IsCompact (θ.dom s) := by
    rw [patersonAction_dom]
    exact FilterSpectrum.isCompact_cylinderSet (domIdem s)
  exact (isCompact_basicGermSet θ s hdom Subset.rfl).image
    (GermGroupoid.totalHomeomorph θ).symm.continuous

/-- Every Paterson slice `patersonSlice S s` is an open bisection of `PatersonGroupoid S`. -/
theorem isOpenBisection_patersonSlice (S : Type u) [InverseSemigroup S] (s : S) :
    PaperLib.CategoryTheory.IsOpenBisection (patersonSlice S s) := by
  let θ := (patersonAction S).toPartialAction
  exact isOpenBisection_basicGermSet θ s (θ.isOpen_dom s) Subset.rfl

/-- Groupoid multiplication of Paterson slices corresponds to multiplication in `S`:
`bisectionMul (patersonSlice S s) (patersonSlice S t) = patersonSlice S (s * t)`. -/
theorem patersonSlice_mul (S : Type u) [InverseSemigroup S] (s t : S) :
    PaperLib.CategoryTheory.bisectionMul (patersonSlice S s) (patersonSlice S t) =
      patersonSlice S (s * t) := by
  let θ := (patersonAction S).toPartialAction
  ext a
  rw [PaperLib.CategoryTheory.mem_bisectionMul_iff, mem_patersonSlice_iff]
  constructor
  · rintro ⟨u, hu, v, hv, hvu, rfl⟩
    rw [mem_patersonSlice_iff] at hu hv
    obtain ⟨τ, _, hτs, hu_eq⟩ := hu
    obtain ⟨σ, _, hσt, hv_eq⟩ := hv
    have hτ_eq : τ = θ.act t σ hσt := by
      have h1 : τ = θ.germSource (GermGroupoid.totalEquiv θ u) :=
        congrArg θ.germSource hu_eq
      have h2 : θ.germSource (GermGroupoid.totalEquiv θ u) = u.left.toObj :=
        GermGroupoid.germSource_totalEquiv θ u
      have h3 : u.left.toObj = v.right.toObj := congrArg GermGroupoid.toObj hvu.symm
      have h4 : v.right.toObj = θ.germTarget (GermGroupoid.totalEquiv θ v) :=
        (GermGroupoid.germTarget_totalEquiv θ v).symm
      have h5 : θ.germTarget (GermGroupoid.totalEquiv θ v) = θ.act t σ hσt := by
        rw [← hv_eq]; rfl
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    refine ⟨σ, θ.dom_comp_subset s t ⟨hσt, hτ_eq ▸ hτs⟩,
      θ.dom_comp_subset s t ⟨hσt, hτ_eq ▸ hτs⟩, ?_⟩
    rw [GermGroupoid.totalEquiv_comp]
    exact ((θ.germComp_congr hu_eq.symm hv_eq.symm _ hτ_eq).trans
      (θ.germComp_mk hτs hσt hτ_eq)).symm
  · rintro ⟨σ, _, hσst, h_eq⟩
    have hmul : θ.dom (s * t) = {σ | ∃ hσ : σ ∈ θ.dom t, θ.act t σ hσ ∈ θ.dom s} :=
      (patersonAction S).dom_mul s t
    have hσ_decomp : ∃ hσt : σ ∈ θ.dom t, θ.act t σ hσt ∈ θ.dom s :=
      (Set.ext_iff.mp hmul σ).mp hσst
    obtain ⟨hσt, hτs⟩ := hσ_decomp
    let u : Quiver.Total (PatersonGroupoid S) :=
      (GermGroupoid.totalEquiv θ).symm (θ.germMk s (θ.act t σ hσt) hτs)
    let v : Quiver.Total (PatersonGroupoid S) :=
      (GermGroupoid.totalEquiv θ).symm (θ.germMk t σ hσt)
    have hvu : v.right = u.left := GermGroupoid.ext <| by
      have hr : v.right.toObj = θ.act t σ hσt := by
        rw [← GermGroupoid.germTarget_totalEquiv θ v]
        change θ.germTarget ((GermGroupoid.totalEquiv θ)
          ((GermGroupoid.totalEquiv θ).symm _)) = _
        rw [(GermGroupoid.totalEquiv θ).apply_symm_apply, θ.germTarget_mk]
      have hl : u.left.toObj = θ.act t σ hσt := by
        rw [← GermGroupoid.germSource_totalEquiv θ u]
        change θ.germSource ((GermGroupoid.totalEquiv θ)
          ((GermGroupoid.totalEquiv θ).symm _)) = _
        rw [(GermGroupoid.totalEquiv θ).apply_symm_apply, θ.germSource_mk]
      exact hr.trans hl.symm
    refine ⟨u, mem_patersonSlice_iff.mpr ⟨_, hτs, hτs,
      (GermGroupoid.totalEquiv θ).apply_symm_apply _⟩,
      v, mem_patersonSlice_iff.mpr ⟨_, hσt, hσt, (GermGroupoid.totalEquiv θ).apply_symm_apply _⟩,
      hvu, ?_⟩
    apply (GermGroupoid.totalEquiv θ).injective
    rw [GermGroupoid.totalEquiv_comp, ← h_eq]
    refine (θ.germComp_congr ((GermGroupoid.totalEquiv θ).apply_symm_apply _)
      ((GermGroupoid.totalEquiv θ).apply_symm_apply _) _ rfl).trans ?_
    exact θ.germComp_mk hτs hσt rfl

/-- Groupoid inversion of Paterson slices corresponds to `star`:
`bisectionInv (patersonSlice S s) = patersonSlice S (star s)`. -/
theorem patersonSlice_star (S : Type u) [InverseSemigroup S] (s : S) :
    PaperLib.CategoryTheory.bisectionInv (patersonSlice S s) = patersonSlice S (star s) := by
  let θ := (patersonAction S).toPartialAction
  have hsub : ∀ x : S,
      PaperLib.CategoryTheory.bisectionInv (patersonSlice S x) ⊆ patersonSlice S (star x) :=
    fun x a ha ↦ by
      rw [PaperLib.CategoryTheory.mem_bisectionInv_iff, mem_patersonSlice_iff] at ha
      obtain ⟨σ, _, hσx, ha_eq⟩ := ha
      rw [mem_patersonSlice_iff]
      have ha_inv : a =
        (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (PatersonGroupoid S)).geomInv := by
        cases a; simp [Quiver.Total.geomInv_def]
      refine ⟨θ.act x σ hσx, θ.act_mem_dom_star x hσx, θ.act_mem_dom_star x hσx, ?_⟩
      calc
        θ.germMk (star x) (θ.act x σ hσx) (θ.act_mem_dom_star x hσx)
            = θ.germInv (θ.germMk x σ hσx) := (θ.germInv_mk x σ hσx).symm
        _ = θ.germInv (GermGroupoid.totalEquiv θ ⟨a.right, a.left, inv a.hom⟩) := by rw [ha_eq]
        _ = GermGroupoid.totalEquiv θ a := by
            conv_rhs => rw [ha_inv]
            exact (GermGroupoid.totalEquiv_geomInv θ _).symm
  refine Subset.antisymm (hsub s) ?_
  intro a ha
  refine PaperLib.CategoryTheory.mem_bisectionInv_iff.mpr ?_
  have ha' : a.geomInv ∈ PaperLib.CategoryTheory.bisectionInv (patersonSlice S (star s)) := by
    rw [PaperLib.CategoryTheory.mem_bisectionInv_iff]
    cases a
    simpa [Quiver.Total.geomInv_def] using ha
  have h2 := hsub (star s) ha'
  rw [star_star] at h2
  exact h2

/-- Inclusion of Paterson slices coincides with the natural partial order `NaturalLE`. -/
theorem patersonSlice_subset_iff {S : Type u} [InverseSemigroup S] {s t : S} :
    patersonSlice S s ⊆ patersonSlice S t ↔ NaturalLE s t := by
  let θ := (patersonAction S).toPartialAction
  constructor
  · intro hsub
    let χ₀ : FilterSpectrum S := FilterSpectrum.principal (domIdem s)
    have hχ₀s : χ₀ ∈ θ.dom s := by
      rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff]
    let a : Quiver.Total (PatersonGroupoid S) :=
      (GermGroupoid.totalEquiv θ).symm (θ.germMk s χ₀ hχ₀s)
    have has : a ∈ patersonSlice S s := mem_patersonSlice_iff.mpr
      ⟨χ₀, hχ₀s, hχ₀s, (GermGroupoid.totalEquiv θ).apply_symm_apply _⟩
    obtain ⟨χ₁, _, hχ₁t, h_eq⟩ := mem_patersonSlice_iff.mp (hsub has)
    rw [(GermGroupoid.totalEquiv θ).apply_symm_apply] at h_eq
    obtain ⟨_, r, hχ₀r, hrs, hrt⟩ := WeakPartialAction.germMk_eq_germMk_iff.mp h_eq.symm
    have hdom_le : domIdem s ≤ domIdem r := by
      rw [patersonAction_dom, FilterSpectrum.mem_cylinderSet_principal_iff] at hχ₀r
      exact hχ₀r
    have hrs_eq : r = s * (star r * r) :=
      (naturalLE_iff.mp hrs).trans (mul_assoc s (star r) r)
    have hrt_eq : r = t * (star r * r) :=
      (naturalLE_iff.mp hrt).trans (mul_assoc t (star r) r)
    have hsr_mul : (star r * r) * (star s * s) = star s * s := by
      rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents r)
        (star_mul_self_mem_idempotents s)]
      exact (Semigroup.IdempotentPoset.le_iff_mul_eq_left.mp hdom_le)
    rw [naturalLE_iff]
    calc
      s = s * (star s * s) :=
        (InverseSemigroup.mul_star_mul_self s).symm.trans (mul_assoc s (star s) s)
      _ = s * ((star r * r) * (star s * s)) := by rw [hsr_mul]
      _ = (s * (star r * r)) * (star s * s) := (mul_assoc _ _ _).symm
      _ = r * (star s * s) := congrArg (· * (star s * s)) hrs_eq.symm
      _ = (t * (star r * r)) * (star s * s) := congrArg (· * (star s * s)) hrt_eq
      _ = t * ((star r * r) * (star s * s)) := mul_assoc _ _ _
      _ = t * (star s * s) := by rw [hsr_mul]
      _ = t * star s * s := (mul_assoc _ _ _).symm
  · intro hst a ha
    rw [mem_patersonSlice_iff] at ha ⊢
    obtain ⟨χ, _, hχs, h_eq⟩ := ha
    exact ⟨χ, θ.dom_mono hst hχs, θ.dom_mono hst hχs,
      (θ.germMk_eq_of_naturalLE hst hχs (θ.dom_mono hst hχs)).symm.trans h_eq⟩

/-- Bundled open bisection
`patersonSliceBisection S s : CategoryTheory.Bisection (PatersonGroupoid S)`. -/
@[expose] noncomputable def patersonSliceBisection (S : Type u) [InverseSemigroup S] (s : S) :
    CategoryTheory.Bisection (PatersonGroupoid S) where
  carrier := patersonSlice S s
  isOpen' := isOpen_patersonSlice S s
  injOn_left' := (isOpenBisection_patersonSlice S s).injOn_left
  injOn_right' := (isOpenBisection_patersonSlice S s).injOn_right

/-- Underlying set coercion of `patersonSliceBisection S s` is `patersonSlice S s`. -/
@[simp, norm_cast, grind =]
theorem coe_patersonSliceBisection (S : Type u) [InverseSemigroup S] (s : S) :
    (patersonSliceBisection S s : Set (Quiver.Total (PatersonGroupoid S))) = patersonSlice S s :=
  rfl

/-- Membership in `patersonSliceBisection S s` is membership in `patersonSlice S s`. -/
@[simp, grind =]
theorem mem_patersonSliceBisection_iff {S : Type u} [InverseSemigroup S] {s : S}
    {a : Quiver.Total (PatersonGroupoid S)} :
    a ∈ patersonSliceBisection S s ↔ a ∈ patersonSlice S s := Iff.rfl

/-- Multiplication of `patersonSliceBisection` corresponds to multiplication in `S`. -/
theorem patersonSliceBisection_mul (S : Type u) [InverseSemigroup S] (s t : S) :
    patersonSliceBisection S (s * t) = patersonSliceBisection S s * patersonSliceBisection S t := by
  apply SetLike.ext'
  rw [coe_patersonSliceBisection, Bisection.coe_mul, coe_patersonSliceBisection,
    coe_patersonSliceBisection]
  have heq : Quiver.Total.setMul (patersonSlice S s) (patersonSlice S t) =
      PaperLib.CategoryTheory.bisectionMul (patersonSlice S s) (patersonSlice S t) := by
    ext γ
    simp only [Quiver.Total.mem_setMul_iff, PaperLib.CategoryTheory.mem_bisectionMul_iff,
      Quiver.Total.geomComp_def]
    exact ⟨fun ⟨u, hu, v, hv, h, hc⟩ ↦ ⟨u, hu, v, hv, h.symm, hc⟩,
      fun ⟨u, hu, v, hv, h, hc⟩ ↦ ⟨u, hu, v, hv, h.symm, hc⟩⟩
  rw [heq, patersonSlice_mul]

/-- Involution `star` on `patersonSliceBisection` corresponds to `star` in `S`. -/
theorem patersonSliceBisection_star (S : Type u) [InverseSemigroup S] (s : S) :
    patersonSliceBisection S (star s) = star (patersonSliceBisection S s) := by
  apply SetLike.ext'
  rw [coe_patersonSliceBisection, Bisection.coe_star, coe_patersonSliceBisection]
  have heq : Quiver.Total.setInv (patersonSlice S s) =
      PaperLib.CategoryTheory.bisectionInv (patersonSlice S s) := by
    ext γ
    rw [Quiver.Total.mem_setInv_iff, PaperLib.CategoryTheory.mem_bisectionInv_iff]
    rfl
  rw [heq, patersonSlice_star]

/-- Order comparison on `patersonSliceBisection` coincides with `NaturalLE`. -/
theorem patersonSliceBisection_le_iff {S : Type u} [InverseSemigroup S] {s t : S} :
    patersonSliceBisection S s ≤ patersonSliceBisection S t ↔ NaturalLE s t :=
  patersonSlice_subset_iff

/-- The slice map `s ↦ patersonSliceBisection S s` is injective. -/
theorem patersonSliceBisection_injective (S : Type u) [InverseSemigroup S] :
    Function.Injective (patersonSliceBisection S) := fun _ _ h ↦
  NaturalLE.antisymm (patersonSliceBisection_le_iff.mp h.le)
    (patersonSliceBisection_le_iff.mp h.ge)

/-- Canonical semigroup homomorphism `S →ₙ* CategoryTheory.Bisection (PatersonGroupoid S)`
sending `s ↦ patersonSliceBisection S s`. -/
@[expose] noncomputable def patersonSliceHom (S : Type u) [InverseSemigroup S] :
    S →ₙ* CategoryTheory.Bisection (PatersonGroupoid S) where
  toFun := patersonSliceBisection S
  map_mul' := patersonSliceBisection_mul S

/-- Evaluation of `patersonSliceHom S` at `s` is `patersonSliceBisection S s`. -/
@[simp, grind =]
theorem patersonSliceHom_apply (S : Type u) [InverseSemigroup S] (s : S) :
    patersonSliceHom S s = patersonSliceBisection S s := rfl

/-- **Paterson slice representation theorem**: for any inverse semigroup `S`, `patersonSliceHom S`
is an injective star-preserving semigroup homomorphism into
`CategoryTheory.Bisection (PatersonGroupoid S)` that preserves and reflects the natural partial
order `NaturalLE`, and the compact open bisections `patersonSlice S s` realize `S` inside the
bisection calculus (`bisectionMul` and `bisectionInv`). -/
theorem inverseSemigroup_germGroupoid_bisectionIso (S : Type u) [InverseSemigroup S] :
    Function.Injective (patersonSliceHom S) ∧
    (∀ s : S, patersonSliceHom S (star s) = star (patersonSliceHom S s)) ∧
    (∀ s t : S, NaturalLE s t ↔ patersonSliceHom S s ≤ patersonSliceHom S t) ∧
    (∀ s t : S,
      PaperLib.CategoryTheory.bisectionMul (patersonSlice S s) (patersonSlice S t) =
        patersonSlice S (s * t)) ∧
    (∀ s : S,
      PaperLib.CategoryTheory.bisectionInv (patersonSlice S s) = patersonSlice S (star s)) :=
  ⟨patersonSliceBisection_injective S,
   patersonSliceBisection_star S,
   fun _ _ ↦ patersonSliceBisection_le_iff.symm,
   patersonSlice_mul S,
   patersonSlice_star S⟩

end PatersonActionAndGroupoid

end PaperLib.GroupTheory.SteinbergEilenbergWreath

