/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.LinearYoneda

/-!
# Adapted Hodge Basis and Three-Way Cochain Projections on `WreathCB`

Building on `GlWreathModel`, this module constructs the adapted Hodge basis
`wreathAdaptedBasis` (`H^d ⊕ B^d ⊕ L^d`), harmonic projection `wreathPiH`, single-factor
contracting homotopy `wreathSG`, tensor-power basis `wreathPowBasis`, and `C_ℓ`-equivariant
cochain projections (`wreathProjPred`) splitting `WreathCB` into constant harmonic, free-orbit
harmonic, and acyclic summands.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 2. Adapted Hodge Basis of `WreathCG`, Tensor Basis of `WreathCB`, and 3-Way Projections -/

section HodgeBasis

variable (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Coboundary subspace `B^d = range(δ_G^{d-1}) ≤ WreathCG G ℓ d` (`B^0 = ⊥`). -/
def wreathCobSub : (d : ℕ) → Submodule (ZMod ℓ) (WreathCG G ℓ d)
  | 0 => ⊥
  | d + 1 => LinearMap.range (wreathDG G ℓ d)

theorem mem_wreathCobSub_succ (d : ℕ) (x : WreathCG G ℓ (d + 1)) :
    x ∈ wreathCobSub G ℓ (d + 1) ↔ ∃ u : WreathCG G ℓ d, wreathDG G ℓ d u = x := by
  rfl

/-- Cocycle subspace `Z^d = ker(δ_G^d) ≤ WreathCG G ℓ d`. -/
def wreathCocSub (d : ℕ) : Submodule (ZMod ℓ) (WreathCG G ℓ d) :=
  LinearMap.ker (wreathDG G ℓ d)

private lemma wreathCobSub_le_cocSub (d : ℕ) : wreathCobSub G ℓ d ≤ wreathCocSub G ℓ d := by
  cases d with
  | zero => exact bot_le
  | succ d => rintro _ ⟨f, rfl⟩; exact wreathDG_comp_wreathDG G ℓ d f

/-- Chosen harmonic complement `H^d ≤ Z^d` satisfying `B^d ⊕ H^d = Z^d`. -/
def wreathHarmSub (d : ℕ) : Submodule (ZMod ℓ) (WreathCG G ℓ d) :=
  (Classical.choose (Submodule.exists_isCompl
    ((wreathCobSub G ℓ d).comap (wreathCocSub G ℓ d).subtype))).map (wreathCocSub G ℓ d).subtype

theorem wreathHarmSub_le_cocSub (d : ℕ) : wreathHarmSub G ℓ d ≤ wreathCocSub G ℓ d := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

theorem isCompl_wreathCob_harm (d : ℕ) :
    Disjoint (wreathCobSub G ℓ d) (wreathHarmSub G ℓ d) ∧
      wreathCobSub G ℓ d ⊔ wreathHarmSub G ℓ d = wreathCocSub G ℓ d := by
  have hc := Classical.choose_spec (Submodule.exists_isCompl
    ((wreathCobSub G ℓ d).comap (wreathCocSub G ℓ d).subtype))
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hxB ⟨⟨x', hxZ⟩, hxH, rfl⟩
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hc.disjoint _ hxB hxH)
  · apply le_antisymm (sup_le (wreathCobSub_le_cocSub G ℓ d) (wreathHarmSub_le_cocSub G ℓ d))
    intro x hxZ
    have hmem : (⟨x, hxZ⟩ : wreathCocSub G ℓ d) ∈
        (wreathCobSub G ℓ d).comap (wreathCocSub G ℓ d).subtype ⊔
          Classical.choose (Submodule.exists_isCompl
            ((wreathCobSub G ℓ d).comap (wreathCocSub G ℓ d).subtype)) := by
      rw [hc.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨⟨b, _⟩, hb, ⟨h, hhZ⟩, hh, hbh⟩
    have hadd : b + h = x := congrArg Subtype.val hbh
    rw [← hadd]; exact Submodule.add_mem_sup hb ⟨⟨h, hhZ⟩, hh, rfl⟩

/-- Chosen primitive complement `L^d` satisfying `Z^d ⊕ L^d = WreathCG G ℓ d`. -/
def wreathPrimSub (d : ℕ) : Submodule (ZMod ℓ) (WreathCG G ℓ d) :=
  Classical.choose (Submodule.exists_isCompl (wreathCocSub G ℓ d))

theorem isCompl_wreathCoc_prim (d : ℕ) : IsCompl (wreathCocSub G ℓ d) (wreathPrimSub G ℓ d) :=
  Classical.choose_spec (Submodule.exists_isCompl (wreathCocSub G ℓ d))

/-- Finite index set of the chosen basis of `wreathHarmSub G ℓ d`. -/
abbrev WreathHarmIdx (d : ℕ) : Type :=
  Fin (Module.finrank (ZMod ℓ) (wreathHarmSub G ℓ d))

/-- Finite index set of the chosen basis of `wreathPrimSub G ℓ d`. -/
abbrev WreathPrimIdx (d : ℕ) : Type :=
  Fin (Module.finrank (ZMod ℓ) (wreathPrimSub G ℓ d))

/-- Finite index set of the coboundary basis `B^d`. -/
@[expose] def WreathCobIdx : ℕ → Type
  | 0 => PEmpty
  | d + 1 => WreathPrimIdx G ℓ d

instance instFintypeWreathCobIdx (d : ℕ) : Fintype (WreathCobIdx G ℓ d) := by
  cases d with
  | zero => exact inferInstanceAs (Fintype PEmpty)
  | succ d => exact inferInstanceAs (Fintype (Fin _))

/-- Three-way adapted basis index set for `WreathCG G ℓ d`: harmonic ⊕ primitive ⊕ coboundary. -/
abbrev WreathAdaptedIdx (d : ℕ) : Type :=
  WreathHarmIdx G ℓ d ⊕ (WreathPrimIdx G ℓ d ⊕ WreathCobIdx G ℓ d)

variable [Finite G]

/-- Chosen `ZMod ℓ`-basis of `wreathHarmSub G ℓ d`. -/
def wreathHarmBasis (d : ℕ) : Module.Basis (WreathHarmIdx G ℓ d) (ZMod ℓ) (wreathHarmSub G ℓ d) :=
  Module.finBasis (ZMod ℓ) (wreathHarmSub G ℓ d)

/-- Chosen `ZMod ℓ`-basis of `wreathPrimSub G ℓ d`. -/
def wreathPrimBasis (d : ℕ) : Module.Basis (WreathPrimIdx G ℓ d) (ZMod ℓ) (wreathPrimSub G ℓ d) :=
  Module.finBasis (ZMod ℓ) (wreathPrimSub G ℓ d)

/-- Adapted basis vectors of `WreathCG G ℓ d`. -/
def wreathAdaptedVec : (d : ℕ) → WreathAdaptedIdx G ℓ d → WreathCG G ℓ d
  | d, Sum.inl i => (wreathHarmBasis G ℓ d i).1
  | d, Sum.inr (Sum.inl i) => (wreathPrimBasis G ℓ d i).1
  | 0, Sum.inr (Sum.inr e) => e.elim
  | d + 1, Sum.inr (Sum.inr i) => wreathDG G ℓ d (wreathPrimBasis G ℓ d i).1

theorem wreathDG_adaptedVec_harm (d : ℕ) (i : WreathHarmIdx G ℓ d) :
    wreathDG G ℓ d (wreathAdaptedVec G ℓ d (Sum.inl i)) = 0 :=
  wreathHarmSub_le_cocSub G ℓ d (wreathHarmBasis G ℓ d i).2

theorem wreathAdaptedVec_harm_def (d : ℕ) (i : WreathHarmIdx G ℓ d) :
    wreathAdaptedVec G ℓ d (Sum.inl i) = (wreathHarmBasis G ℓ d i).1 := by rfl

theorem wreathDG_adaptedVec_prim (d : ℕ) (i : WreathPrimIdx G ℓ d) :
    wreathDG G ℓ d (wreathAdaptedVec G ℓ d (Sum.inr (Sum.inl i))) =
      wreathAdaptedVec G ℓ (d + 1) (Sum.inr (Sum.inr i)) := by rfl

theorem wreathDG_adaptedVec_cob (d : ℕ) (i : WreathCobIdx G ℓ d) :
    wreathDG G ℓ d (wreathAdaptedVec G ℓ d (Sum.inr (Sum.inr i))) = 0 := by
  cases d with
  | zero => exact i.elim
  | succ d => exact wreathDG_comp_wreathDG G ℓ d (wreathPrimBasis G ℓ d i).1

omit [Finite G] in
private lemma wreathDG_injOn_primSub (d : ℕ) :
    Set.InjOn (wreathDG G ℓ d) (wreathPrimSub G ℓ d : Set (WreathCG G ℓ d)) := by
  intro x hx y hy hxy
  have hsub : x - y ∈ wreathCocSub G ℓ d := by
    change wreathDG G ℓ d (x - y) = 0; rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp (isCompl_wreathCoc_prim G ℓ d).disjoint _ hsub
    (Submodule.sub_mem _ hx hy))

omit [Finite G] in
private lemma range_wreathDG_eq_map_primSub (d : ℕ) :
    wreathCobSub G ℓ (d + 1) = (wreathPrimSub G ℓ d).map (wreathDG G ℓ d) := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    have hf : f ∈ wreathCocSub G ℓ d ⊔ wreathPrimSub G ℓ d := by
      rw [(isCompl_wreathCoc_prim G ℓ d).sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hf with ⟨z, hz, l, hl, rfl⟩
    have hz0 : wreathDG G ℓ d z = 0 := hz
    exact ⟨l, hl, by rw [map_add, hz0, zero_add]⟩
  · rintro _ ⟨l, -, rfl⟩; exact ⟨l, rfl⟩

/-- `wreathAdaptedVec G ℓ d` forms a `ZMod ℓ`-basis of `WreathCG G ℓ d`. -/
def wreathAdaptedBasis (d : ℕ) :
    Module.Basis (WreathAdaptedIdx G ℓ d) (ZMod ℓ) (WreathCG G ℓ d) := by
  refine Module.Basis.mk (v := wreathAdaptedVec G ℓ d) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
    set vH := ∑ i : WreathHarmIdx G ℓ d, c (Sum.inl i) • wreathAdaptedVec G ℓ d (Sum.inl i)
    set vL := ∑ i : WreathPrimIdx G ℓ d,
      c (Sum.inr (Sum.inl i)) • wreathAdaptedVec G ℓ d (Sum.inr (Sum.inl i))
    set vB := ∑ i : WreathCobIdx G ℓ d,
      c (Sum.inr (Sum.inr i)) • wreathAdaptedVec G ℓ d (Sum.inr (Sum.inr i))
    have hvH : vH ∈ wreathHarmSub G ℓ d := Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (wreathHarmBasis G ℓ d i).2
    have hvL : vL ∈ wreathPrimSub G ℓ d := Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (wreathPrimBasis G ℓ d i).2
    have hvB : vB ∈ wreathCobSub G ℓ d := by
      cases d with
      | zero => exact Submodule.sum_mem _ fun i _ ↦ i.elim
      | succ d => exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ ⟨(wreathPrimBasis G ℓ d i).1, rfl⟩
    have hZ : vH + vB ∈ wreathCocSub G ℓ d := Submodule.add_mem _
      (wreathHarmSub_le_cocSub G ℓ d hvH) (wreathCobSub_le_cocSub G ℓ d hvB)
    have hsum : (vH + vB) + vL = 0 := by rw [← hc]; abel
    have hvL0 : vL = 0 := Submodule.disjoint_def.mp (isCompl_wreathCoc_prim G ℓ d).disjoint _
      (by rw [eq_neg_of_add_eq_zero_right hsum]; exact Submodule.neg_mem _ hZ) hvL
    have hvHB0 : vH + vB = 0 := by rwa [hvL0, add_zero] at hsum
    have hvH0 : vH = 0 := Submodule.disjoint_def.mp (isCompl_wreathCob_harm G ℓ d).1 _
      (by rw [eq_neg_of_add_eq_zero_left hvHB0]; exact Submodule.neg_mem _ hvB) hvH
    have hvB0 : vB = 0 := by rwa [hvH0, zero_add] at hvHB0
    rintro (i | i | i)
    · exact Fintype.linearIndependent_iff.mp (wreathHarmBasis G ℓ d).linearIndependent
        (fun j ↦ c (Sum.inl j)) (Subtype.ext (by simpa [vH, wreathAdaptedVec] using hvH0)) i
    · exact Fintype.linearIndependent_iff.mp (wreathPrimBasis G ℓ d).linearIndependent
        (fun j ↦ c (Sum.inr (Sum.inl j)))
        (Subtype.ext (by simpa [vL, wreathAdaptedVec] using hvL0)) i
    · cases d with
      | zero => exact i.elim
      | succ d =>
        have hmap : wreathDG G ℓ d (∑ j : WreathPrimIdx G ℓ d,
            c (Sum.inr (Sum.inr j)) • (wreathPrimBasis G ℓ d j).1) = 0 := by
          rw [map_sum]; simp_rw [map_smul]
          refine (Finset.sum_congr (s₂ := @Finset.univ (WreathCobIdx G ℓ (d + 1))
              (instFintypeWreathCobIdx G ℓ (d + 1))) ?_ fun _ _ ↦ rfl).trans hvB0
          exact congrArg (@Finset.univ (WreathPrimIdx G ℓ d)) (Subsingleton.elim _ _)
        have h0 := wreathDG_injOn_primSub G ℓ d
          (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (wreathPrimBasis G ℓ d j).2)
          (Submodule.zero_mem _) (by simpa using hmap)
        exact Fintype.linearIndependent_iff.mp (wreathPrimBasis G ℓ d).linearIndependent
          (fun j ↦ c (Sum.inr (Sum.inr j))) (Subtype.ext (by simpa using h0)) i
  · rw [top_le_iff, eq_top_iff]; intro f _
    have hf : f ∈ wreathCocSub G ℓ d ⊔ wreathPrimSub G ℓ d := by
      rw [(isCompl_wreathCoc_prim G ℓ d).sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hf with ⟨z, hz, l, hl, rfl⟩
    rw [← (isCompl_wreathCob_harm G ℓ d).2] at hz
    rcases Submodule.mem_sup.mp hz with ⟨b, hb, h, hh, rfl⟩
    have hmemH : h ∈ Submodule.span (ZMod ℓ) (Set.range (wreathAdaptedVec G ℓ d)) := by
      have hval : ∑ i, (wreathHarmBasis G ℓ d).repr ⟨h, hh⟩ i •
          wreathAdaptedVec G ℓ d (Sum.inl i) = h := by
        have hs := congrArg Subtype.val ((wreathHarmBasis G ℓ d).sum_repr ⟨h, hh⟩)
        rw [Submodule.coe_sum] at hs
        exact hs
      rw [← hval]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    have hmemL : l ∈ Submodule.span (ZMod ℓ) (Set.range (wreathAdaptedVec G ℓ d)) := by
      have hval : ∑ i, (wreathPrimBasis G ℓ d).repr ⟨l, hl⟩ i •
          wreathAdaptedVec G ℓ d (Sum.inr (Sum.inl i)) = l := by
        have hs := congrArg Subtype.val ((wreathPrimBasis G ℓ d).sum_repr ⟨l, hl⟩)
        rw [Submodule.coe_sum] at hs
        exact hs
      rw [← hval]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩)
    have hmemB : b ∈ Submodule.span (ZMod ℓ) (Set.range (wreathAdaptedVec G ℓ d)) := by
      cases d with
      | zero =>
        have hb0 : b = 0 := hb
        rw [hb0]; exact Submodule.zero_mem _
      | succ d =>
        rw [range_wreathDG_eq_map_primSub G ℓ d] at hb
        rcases hb with ⟨u, hu, rfl⟩
        have hval :
            ∑ i, (wreathPrimBasis G ℓ d).repr ⟨u, hu⟩ i • (wreathPrimBasis G ℓ d i).1 = u := by
          have hs := congrArg Subtype.val ((wreathPrimBasis G ℓ d).sum_repr ⟨u, hu⟩)
          rw [Submodule.coe_sum] at hs
          exact hs
        rw [← hval, map_sum]
        exact Submodule.sum_mem _ fun i _ ↦ by
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr i), rfl⟩)
    exact Submodule.add_mem _ (Submodule.add_mem _ hmemB hmemH) hmemL

theorem wreathAdaptedBasis_apply (d : ℕ) (i : WreathAdaptedIdx G ℓ d) :
    wreathAdaptedBasis G ℓ d i = wreathAdaptedVec G ℓ d i := by simp [wreathAdaptedBasis]

/-- Harmonic projection `πH : WreathCG G ℓ d →ₗ WreathCG G ℓ d` onto `H^d`. -/
def wreathPiH (d : ℕ) : WreathCG G ℓ d →ₗ[ZMod ℓ] WreathCG G ℓ d :=
  (wreathAdaptedBasis G ℓ d).constr (ZMod ℓ) fun
    | Sum.inl i => wreathAdaptedVec G ℓ d (Sum.inl i)
    | Sum.inr _ => 0

/-- Contracting homotopy `sG : WreathCG G ℓ (d + 1) →ₗ WreathCG G ℓ d` inverting `δ_G`. -/
def wreathSG (d : ℕ) : WreathCG G ℓ (d + 1) →ₗ[ZMod ℓ] WreathCG G ℓ d :=
  (wreathAdaptedBasis G ℓ (d + 1)).constr (ZMod ℓ) fun
    | Sum.inr (Sum.inr j) => wreathAdaptedVec G ℓ d (Sum.inr (Sum.inl j))
    | _ => 0

theorem wreathPiH_sG (d : ℕ) (u : WreathCG G ℓ (d + 1)) :
    wreathPiH G ℓ d (wreathSG G ℓ d u) = 0 := by
  have h : (wreathPiH G ℓ d).comp (wreathSG G ℓ d) = 0 :=
    (wreathAdaptedBasis G ℓ (d + 1)).ext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, wreathSG, Module.Basis.constr_basis]
      cases j with
      | inl _ => exact map_zero _
      | inr jk =>
        cases jk with
        | inl _ => exact map_zero _
        | inr k =>
          dsimp only
          have hv' : wreathAdaptedVec G ℓ d (Sum.inr (Sum.inl (k : WreathPrimIdx G ℓ d))) =
              wreathAdaptedBasis G ℓ d (Sum.inr (Sum.inl (k : WreathPrimIdx G ℓ d))) :=
            (wreathAdaptedBasis_apply G ℓ d _).symm
          rw [hv', wreathPiH, Module.Basis.constr_basis]
  exact LinearMap.congr_fun h u

theorem wreathDG_piH (d : ℕ) (f : WreathCG G ℓ d) : wreathDG G ℓ d (wreathPiH G ℓ d f) = 0 := by
  have h : (wreathDG G ℓ d).comp (wreathPiH G ℓ d) = 0 :=
    (wreathAdaptedBasis G ℓ d).ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, wreathPiH, Module.Basis.constr_basis]
      cases i with
      | inl j => exact wreathDG_adaptedVec_harm G ℓ d j
      | inr _ => exact map_zero _
  exact LinearMap.congr_fun h f

theorem wreathPiH_dG (d : ℕ) (f : WreathCG G ℓ d) :
    wreathPiH G ℓ (d + 1) (wreathDG G ℓ d f) = 0 := by
  have h : (wreathPiH G ℓ (d + 1)).comp (wreathDG G ℓ d) = 0 :=
    (wreathAdaptedBasis G ℓ d).ext fun i ↦ by
      have hv : wreathAdaptedBasis G ℓ d i = wreathAdaptedVec G ℓ d i := by
        simp [wreathAdaptedBasis]
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hv]
      cases i with
      | inl j => rw [wreathDG_adaptedVec_harm, map_zero]
      | inr jk =>
        cases jk with
        | inl j =>
          rw [wreathDG_adaptedVec_prim]
          have hv' : wreathAdaptedVec G ℓ (d + 1) (Sum.inr (Sum.inr j)) =
              wreathAdaptedBasis G ℓ (d + 1) (Sum.inr (Sum.inr j)) := by simp [wreathAdaptedBasis]
          rw [hv', wreathPiH, Module.Basis.constr_basis]
        | inr k => rw [wreathDG_adaptedVec_cob, map_zero]
  exact LinearMap.congr_fun h f

theorem wreathSG_dG_zero (f : WreathCG G ℓ 0) :
    wreathSG G ℓ 0 (wreathDG G ℓ 0 f) = f - wreathPiH G ℓ 0 f := by
  have h : (wreathSG G ℓ 0).comp (wreathDG G ℓ 0) = LinearMap.id - wreathPiH G ℓ 0 :=
    (wreathAdaptedBasis G ℓ 0).ext fun i ↦ by
      have hv : wreathAdaptedBasis G ℓ 0 i = wreathAdaptedVec G ℓ 0 i := by
        simp [wreathAdaptedBasis]
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [wreathPiH, Module.Basis.constr_basis, hv]
      cases i with
      | inl j => rw [wreathDG_adaptedVec_harm, map_zero, sub_self]
      | inr jk =>
        cases jk with
        | inl j =>
          rw [wreathDG_adaptedVec_prim, sub_zero]
          have hv' : wreathAdaptedVec G ℓ 1 (Sum.inr (Sum.inr j)) =
              wreathAdaptedBasis G ℓ 1 (Sum.inr (Sum.inr j)) := by simp [wreathAdaptedBasis]
          rw [hv', wreathSG, Module.Basis.constr_basis]
        | inr e => exact e.elim
  exact LinearMap.congr_fun h f

theorem wreathDG_sG_add_sG_dG (d : ℕ) (f : WreathCG G ℓ (d + 1)) :
    wreathDG G ℓ d (wreathSG G ℓ d f) + wreathSG G ℓ (d + 1) (wreathDG G ℓ (d + 1) f) =
      f - wreathPiH G ℓ (d + 1) f := by
  have h : (wreathDG G ℓ d).comp (wreathSG G ℓ d) +
      (wreathSG G ℓ (d + 1)).comp (wreathDG G ℓ (d + 1)) = LinearMap.id - wreathPiH G ℓ (d + 1) :=
    (wreathAdaptedBasis G ℓ (d + 1)).ext fun i ↦ by
      have hv : wreathAdaptedBasis G ℓ (d + 1) i = wreathAdaptedVec G ℓ (d + 1) i := by
        simp [wreathAdaptedBasis]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [wreathPiH, Module.Basis.constr_basis, wreathSG, Module.Basis.constr_basis, hv]
      cases i with
      | inl j => rw [map_zero, wreathDG_adaptedVec_harm, map_zero, add_zero, sub_self]
      | inr jk =>
        cases jk with
        | inl j =>
          rw [map_zero, zero_add, sub_zero, wreathDG_adaptedVec_prim]
          have hv' : wreathAdaptedVec G ℓ (d + 2) (Sum.inr (Sum.inr j)) =
              wreathAdaptedBasis G ℓ (d + 2) (Sum.inr (Sum.inr j)) := by simp [wreathAdaptedBasis]
          rw [hv', wreathSG, Module.Basis.constr_basis]
        | inr k =>
          rw [wreathDG_adaptedVec_cob, map_zero, add_zero, sub_zero]
          change wreathDG G ℓ d
              (wreathAdaptedVec G ℓ d (Sum.inr (Sum.inl (k : WreathPrimIdx G ℓ d)))) =
            wreathAdaptedVec G ℓ (d + 1) (Sum.inr (Sum.inr k))
          exact wreathDG_adaptedVec_prim G ℓ d k
  exact LinearMap.congr_fun h f

/-- Degree vectors `deg : ZMod ℓ → ℕ` summing to `m`. -/
abbrev WreathDegVec (m : ℕ) : Type :=
  { deg : ZMod ℓ → ℕ // ∑ i : ZMod ℓ, deg i = m }

instance instFintypeWreathDegVec (m : ℕ) : Fintype (WreathDegVec ℓ m) := by
  let f : WreathDegVec ℓ m → (ZMod ℓ → Fin (m + 1)) := fun d i ↦
    ⟨d.1 i, Nat.lt_succ_of_le (by
      calc d.1 i ≤ ∑ j : ZMod ℓ, d.1 j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = m := d.2)⟩
  exact Fintype.ofInjective f fun d₁ d₂ h ↦ Subtype.ext (funext fun i ↦
    congrArg Fin.val (congrFun h i))

/-- Index type for the tensor-power basis of `WreathCB G ℓ m`. -/
abbrev WreathPowIdx (m : ℕ) : Type :=
  Σ deg : WreathDegVec ℓ m, ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (deg.1 i)

/-- Tensor-power basis vector `eB p ∈ WreathCB G ℓ m`. -/
def wreathPowBasisVec {m : ℕ} (p : WreathPowIdx G ℓ m) : WreathCB G ℓ m :=
  powCochain G ℓ p.1.1 p.1.2 (fun i ↦ wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))

theorem wreathPowBasisVec_def {m : ℕ} (p : WreathPowIdx G ℓ m) :
    wreathPowBasisVec G ℓ p =
      powCochain G ℓ p.1.1 p.1.2 (fun i ↦ wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i)) := by rfl

private lemma finsupp_finset_sum_apply {α β γ : Type*} [AddCommMonoid β] (s : Finset γ)
    (f : γ → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx _ih => simp [Finset.sum_insert hx]

private def evalWCG {d : ℕ} (f : WreathCG G ℓ d) (x : NonDegTuple G d) : ZMod ℓ :=
  f.hom (Finsupp.single x (1 : ZMod ℓ))

private def dualMat (d : ℕ) (r : RootedNonDeg G d) (i : WreathAdaptedIdx G ℓ d) : ZMod ℓ := by
  classical
  exact (wreathAdaptedBasis G ℓ d).repr ((wreathCGEquivFun G ℓ d).symm (Pi.single r (1 : ZMod ℓ))) i

private lemma rep_hom_add' {H : Type} [Group H] {A B : Rep (ZMod ℓ) H} (f g : A ⟶ B) (v : A) :
    (f + g).hom v = f.hom v + g.hom v := by rfl

private lemma rep_hom_smul' {H : Type} [Group H] {A B : Rep (ZMod ℓ) H} (c : ZMod ℓ) (f : A ⟶ B)
    (v : A) : (c • f).hom v = c • f.hom v := by rfl

private lemma dualMat_left_inv (d : ℕ) (i j : WreathAdaptedIdx G ℓ d)
    [DecidableEq (WreathAdaptedIdx G ℓ d)] [Fintype (RootedNonDeg G d)] :
    ∑ r : RootedNonDeg G d,
      dualMat G ℓ d r j * evalWCG G ℓ (wreathAdaptedVec G ℓ d i) r.1 =
      if i = j then 1 else 0 := by
  classical
  have heq : (wreathCGEquivFun G ℓ d) (wreathAdaptedVec G ℓ d i) =
      ∑ r : RootedNonDeg G d,
        evalWCG G ℓ (wreathAdaptedVec G ℓ d i) r.1 • Pi.single r (1 : ZMod ℓ) := by
    funext s; rw [Finset.sum_apply, Finset.sum_eq_single s]
    · simp [wreathCGEquivFun_apply, evalWCG]
    · intro r _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : wreathAdaptedVec G ℓ d i =
      ∑ r : RootedNonDeg G d,
        evalWCG G ℓ (wreathAdaptedVec G ℓ d i) r.1 •
          (wreathCGEquivFun G ℓ d).symm (Pi.single r (1 : ZMod ℓ)) := by
    apply (wreathCGEquivFun G ℓ d).injective
    rw [map_sum]; simp_rw [map_smul, LinearEquiv.apply_symm_apply]; exact heq
  have h2 := congrArg (fun f ↦ (wreathAdaptedBasis G ℓ d).repr f j) h1
  have hv : wreathAdaptedVec G ℓ d i = wreathAdaptedBasis G ℓ d i := by simp [wreathAdaptedBasis]
  rw [hv, Module.Basis.repr_self, Finsupp.single_apply, map_sum,
    finsupp_finset_sum_apply] at h2
  rw [h2]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm, hv]; rfl

private lemma dualMat_right_inv (d : ℕ) (r s : RootedNonDeg G d)
    [DecidableEq (RootedNonDeg G d)] :
    ∑ i : WreathAdaptedIdx G ℓ d,
      dualMat G ℓ d r i * evalWCG G ℓ (wreathAdaptedVec G ℓ d i) s.1 =
      if r = s then 1 else 0 := by
  have h1 := congrArg (fun f ↦ (wreathCGEquivFun G ℓ d f) s)
    ((wreathAdaptedBasis G ℓ d).sum_repr
      ((wreathCGEquivFun G ℓ d).symm (Pi.single r (1 : ZMod ℓ))))
  rw [LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply] at h1
  have hrhs : Pi.single (M := fun _ ↦ ZMod ℓ) r (1 : ZMod ℓ) s = if r = s then 1 else 0 := by
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  rw [← hrhs, ← h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : wreathAdaptedBasis G ℓ d i = wreathAdaptedVec G ℓ d i := by simp [wreathAdaptedBasis]
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hv, wreathCGEquivFun_apply]
  congr 1; unfold dualMat
  congr 3; funext t; by_cases htr : t = r <;> simp [htr]

private def tupleOfRooted {m : ℕ} (deg : WreathDegVec ℓ m)
    (r : ∀ i : ZMod ℓ, RootedNonDeg G (deg.1 i)) : PowCell (NonDegTuple G) ℓ m :=
  ⟨fun i ↦ ⟨deg.1 i, (r i).1⟩, deg.2⟩

/-- Coordinate extraction `wreathPowCoord : WreathCB G ℓ m →ₗ (WreathPowIdx G ℓ m → ZMod ℓ)`. -/
def wreathPowCoord (m : ℕ) : WreathCB G ℓ m →ₗ[ZMod ℓ] (WreathPowIdx G ℓ m → ZMod ℓ) where
  toFun F p :=
    let : ∀ i : ZMod ℓ, Fintype (RootedNonDeg G (p.1.1 i)) := fun _ ↦ Fintype.ofFinite _
    ∑ r : ∀ i : ZMod ℓ, RootedNonDeg G (p.1.1 i),
      (∏ i : ZMod ℓ, dualMat G ℓ (p.1.1 i) (r i) (p.2 i)) *
        F.hom (Finsupp.single (tupleOfRooted G ℓ p.1 r) (1 : ZMod ℓ))
  map_add' F₁ F₂ := funext fun p ↦ by
    let : ∀ i : ZMod ℓ, Fintype (RootedNonDeg G (p.1.1 i)) := fun _ ↦ Fintype.ofFinite _
    change ∑ r : ∀ i : ZMod ℓ, RootedNonDeg G (p.1.1 i),
        (∏ i : ZMod ℓ, dualMat G ℓ (p.1.1 i) (r i) (p.2 i)) *
          (F₁ + F₂).hom (Finsupp.single (tupleOfRooted G ℓ p.1 r) (1 : ZMod ℓ)) =
      (∑ r : ∀ i : ZMod ℓ, RootedNonDeg G (p.1.1 i),
        (∏ i : ZMod ℓ, dualMat G ℓ (p.1.1 i) (r i) (p.2 i)) *
          F₁.hom (Finsupp.single (tupleOfRooted G ℓ p.1 r) (1 : ZMod ℓ))) +
      (∑ r : ∀ i : ZMod ℓ, RootedNonDeg G (p.1.1 i),
        (∏ i : ZMod ℓ, dualMat G ℓ (p.1.1 i) (r i) (p.2 i)) *
          F₂.hom (Finsupp.single (tupleOfRooted G ℓ p.1 r) (1 : ZMod ℓ)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let v : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X m) :=
      Finsupp.single (tupleOfRooted G ℓ p.1 r) (1 : ZMod ℓ)
    change _ * (F₁ + F₂).hom v = _ * F₁.hom v + _ * F₂.hom v
    rw [rep_hom_add']; ring
  map_smul' c F := funext fun p ↦ by
    let : ∀ i : ZMod ℓ, Fintype (RootedNonDeg G (p.1.1 i)) := fun _ ↦ Fintype.ofFinite _
    change ∑ r : ∀ i : ZMod ℓ, RootedNonDeg G (p.1.1 i),
        (∏ i : ZMod ℓ, dualMat G ℓ (p.1.1 i) (r i) (p.2 i)) *
          (c • F).hom (Finsupp.single (tupleOfRooted G ℓ p.1 r) (1 : ZMod ℓ)) =
      c * ∑ r : ∀ i : ZMod ℓ, RootedNonDeg G (p.1.1 i),
        (∏ i : ZMod ℓ, dualMat G ℓ (p.1.1 i) (r i) (p.2 i)) *
          F.hom (Finsupp.single (tupleOfRooted G ℓ p.1 r) (1 : ZMod ℓ))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let v : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X m) :=
      Finsupp.single (tupleOfRooted G ℓ p.1 r) (1 : ZMod ℓ)
    change _ * (c • F).hom v = c * (_ * F.hom v)
    rw [rep_hom_smul', smul_eq_mul]; ring

theorem wreathPowCoord_powBasisVec {m : ℕ} (p q : WreathPowIdx G ℓ m)
    [DecidableEq (WreathPowIdx G ℓ m)] :
    wreathPowCoord G ℓ m (wreathPowBasisVec G ℓ p) q = if p = q then 1 else 0 := by
  classical
  let : ∀ d, Fintype (RootedNonDeg G d) := fun _ ↦ Fintype.ofFinite _
  dsimp only [wreathPowCoord, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hdeg : p.1 = q.1
  · rcases p with ⟨deg, ι⟩; rcases q with ⟨deg', κ⟩; dsimp only at hdeg; subst hdeg
    have hterm : ∀ r : ∀ i : ZMod ℓ, RootedNonDeg G (deg.1 i),
        (∏ i : ZMod ℓ, dualMat G ℓ (deg.1 i) (r i) (κ i)) *
          (wreathPowBasisVec G ℓ ⟨deg, ι⟩).hom
            (Finsupp.single (tupleOfRooted G ℓ deg r) (1 : ZMod ℓ)) =
        ∏ i : ZMod ℓ, (dualMat G ℓ (deg.1 i) (r i) (κ i) *
          evalWCG G ℓ (wreathAdaptedVec G ℓ (deg.1 i) (ι i)) (r i).1) :=
      fun r ↦ by
        have hpc : (wreathPowBasisVec G ℓ ⟨deg, ι⟩).hom
            (Finsupp.single (tupleOfRooted G ℓ deg r) (1 : ZMod ℓ)) =
            ∏ i : ZMod ℓ, evalWCG G ℓ (wreathAdaptedVec G ℓ (deg.1 i) (ι i)) (r i).1 := by
          unfold wreathPowBasisVec
          rw [powCochain_apply_single]
          have hcond : ∀ i : ZMod ℓ, ((tupleOfRooted G ℓ deg r).val i).1 = deg.1 i := fun _ ↦ rfl
          exact dite_eq_left hcond
        rw [hpc, ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r,
      ← Fintype.prod_sum (fun i r ↦ dualMat G ℓ (deg.1 i) r (κ i) *
        evalWCG G ℓ (wreathAdaptedVec G ℓ (deg.1 i) (ι i)) r.1)]
    have hprod : (∏ i : ZMod ℓ, ∑ r : RootedNonDeg G (deg.1 i),
        dualMat G ℓ (deg.1 i) r (κ i) *
          evalWCG G ℓ (wreathAdaptedVec G ℓ (deg.1 i) (ι i)) r.1) =
        ∏ i : ZMod ℓ, if ι i = κ i then (1 : ZMod ℓ) else 0 :=
      Finset.prod_congr rfl fun i _ ↦ dualMat_left_inv G ℓ (deg.1 i) (ι i) (κ i)
    rw [hprod]
    by_cases hικ : ι = κ
    · subst hικ; simp
    · rw [ite_eq_right (fun h ↦ hικ (by cases h; rfl))]
      have hex : ∃ i : ZMod ℓ, ι i ≠ κ i := by
        by_contra hall; push Not at hall; exact hικ (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  · rw [ite_eq_right (fun h ↦ hdeg (congrArg Sigma.fst h))]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    unfold wreathPowBasisVec; rw [powCochain_apply_single]
    have hnot : ¬ ∀ i : ZMod ℓ, ((tupleOfRooted G ℓ q.1 r).val i).1 = p.1.1 i := fun hall ↦
      hdeg (Subtype.ext (funext fun i ↦ (hall i).symm))
    rw [dite_eq_right hnot, mul_zero]

theorem sum_wreathPowCoord_powBasisVec (m : ℕ) (F : WreathCB G ℓ m) :
    ∑ p : WreathPowIdx G ℓ m, wreathPowCoord G ℓ m F p • wreathPowBasisVec G ℓ p = F := by
  classical
  let : ∀ d, Fintype (RootedNonDeg G d) := fun _ ↦ Fintype.ofFinite _
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ m) ↦ LinearMap.ext_ring ?_
  change (∑ p : WreathPowIdx G ℓ m,
      wreathPowCoord G ℓ m F p • wreathPowBasisVec G ℓ p).hom (Finsupp.single x (1 : ZMod ℓ)) =
    F.hom (Finsupp.single x (1 : ZMod ℓ))
  let degX : WreathDegVec ℓ m := ⟨x.deg, x.sum_deg⟩
  let rX : ∀ i : ZMod ℓ, RootedNonDeg G (degX.1 i) := fun i ↦ rootOfNonDeg G (x.val i).2
  have hx_eq : x = (tupleOfRooted G ℓ degX rX).mulBase (fun i ↦ (x.val i).2.1 0) := by
    apply PowCell.ext; funext i
    refine Sigma.ext rfl (heq_of_eq (mulLeft_rootOfNonDeg G (x.val i).2).symm)
  rw [hx_eq, wreathCB_eval_mulBase, wreathCB_eval_mulBase]
  let v0 : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X m) :=
    Finsupp.single (tupleOfRooted G ℓ degX rX) (1 : ZMod ℓ)
  change (∑ p : WreathPowIdx G ℓ m,
      wreathPowCoord G ℓ m F p • wreathPowBasisVec G ℓ p).hom v0 = F.hom v0
  rw [rep_hom_finset_sum, Fintype.sum_sigma]
  rw [Finset.sum_eq_single degX]
  · change ∑ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (degX.1 i),
        wreathPowCoord G ℓ m F ⟨degX, ι⟩ * (wreathPowBasisVec G ℓ ⟨degX, ι⟩).hom v0 = F.hom v0
    have hterm : ∀ (ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (degX.1 i)),
        wreathPowCoord G ℓ m F ⟨degX, ι⟩ * (wreathPowBasisVec G ℓ ⟨degX, ι⟩).hom v0 =
        ∑ r : ∀ i : ZMod ℓ, RootedNonDeg G (degX.1 i),
          F.hom (Finsupp.single (tupleOfRooted G ℓ degX r) (1 : ZMod ℓ)) *
            ∏ i : ZMod ℓ, (dualMat G ℓ (degX.1 i) (r i) (ι i) *
              evalWCG G ℓ (wreathAdaptedVec G ℓ (degX.1 i) (ι i)) (rX i).1) := by
      intro ι
      have hpc : (wreathPowBasisVec G ℓ ⟨degX, ι⟩).hom v0 =
          ∏ i : ZMod ℓ, evalWCG G ℓ (wreathAdaptedVec G ℓ (degX.1 i) (ι i)) (rX i).1 := by
        change (powCochain G ℓ degX.1 degX.2 _).hom
          (Finsupp.single (tupleOfRooted G ℓ degX rX) (1 : ZMod ℓ)) = _
        rw [powCochain_apply_single]
        exact dite_eq_left (fun _ ↦ rfl)
      rw [hpc]
      dsimp only [wreathPowCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.prod_mul_distrib]; ring
    rw [Finset.sum_congr rfl fun ι _ ↦ hterm ι, Finset.sum_comm]
    rw [Finset.sum_eq_single rX]
    · rw [← Finset.mul_sum,
        ← Fintype.prod_sum (fun i ι ↦ dualMat G ℓ (degX.1 i) (rX i) ι *
          evalWCG G ℓ (wreathAdaptedVec G ℓ (degX.1 i) ι) (rX i).1)]
      have h1 : (∏ i : ZMod ℓ, ∑ ι : WreathAdaptedIdx G ℓ (degX.1 i),
          dualMat G ℓ (degX.1 i) (rX i) ι *
            evalWCG G ℓ (wreathAdaptedVec G ℓ (degX.1 i) ι) (rX i).1) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by rw [dualMat_right_inv, ite_eq_left rfl]
      rw [h1, mul_one]
    · intro r _ hne
      rw [← Finset.mul_sum,
        ← Fintype.prod_sum (fun i ι ↦ dualMat G ℓ (degX.1 i) (r i) ι *
          evalWCG G ℓ (wreathAdaptedVec G ℓ (degX.1 i) ι) (rX i).1)]
      have hex : ∃ i : ZMod ℓ, r i ≠ rX i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have h0 : (∏ i : ZMod ℓ, ∑ ι : WreathAdaptedIdx G ℓ (degX.1 i),
          dualMat G ℓ (degX.1 i) (r i) ι *
            evalWCG G ℓ (wreathAdaptedVec G ℓ (degX.1 i) ι) (rX i).1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [dualMat_right_inv, ite_eq_right hi₀])
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro deg _ hne
    refine Finset.sum_eq_zero fun ι _ ↦ ?_
    rw [rep_hom_smul']
    change _ • (powCochain G ℓ deg.1 deg.2 _).hom
      (Finsupp.single (tupleOfRooted G ℓ degX rX) (1 : ZMod ℓ)) = 0
    rw [powCochain_apply_single]
    have hnot : ¬ ∀ i : ZMod ℓ, ((tupleOfRooted G ℓ degX rX).val i).1 = deg.1 i := fun hall ↦
      hne (Subtype.ext (funext fun i ↦ (hall i).symm))
    rw [dite_eq_right hnot, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `wreathPowBasisVec` is a `ZMod ℓ`-basis of `WreathCB G ℓ m`. -/
def wreathPowBasis (m : ℕ) : Module.Basis (WreathPowIdx G ℓ m) (ZMod ℓ) (WreathCB G ℓ m) :=
  Module.Basis.mk (v := wreathPowBasisVec G ℓ)
    (Fintype.linearIndependent_iff.mpr fun c hc p ↦ by
      classical
      have h := congrArg (fun F ↦ wreathPowCoord G ℓ m F p) hc
      rw [map_zero, map_sum, Finset.sum_apply, Finset.sum_eq_single p] at h
      · rw [map_smul, Pi.smul_apply, wreathPowCoord_powBasisVec, ite_eq_left rfl, smul_eq_mul,
          mul_one] at h; exact h
      · intro q _ hqp
        rw [map_smul, Pi.smul_apply, wreathPowCoord_powBasisVec, ite_eq_right hqp, smul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h')
    (by
      rw [top_le_iff, eq_top_iff]; intro F _
      rw [← sum_wreathPowCoord_powBasisVec G ℓ m F]
      exact Submodule.sum_mem _ fun p _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

theorem wreathPowBasis_apply (m : ℕ) (p : WreathPowIdx G ℓ m) :
    wreathPowBasis G ℓ m p = wreathPowBasisVec G ℓ p := by simp [wreathPowBasis]

/-- Left `C_ℓ`-shift on `WreathPowIdx G ℓ m`. -/
def wreathShiftIdx {m : ℕ} (q : CyclicGrp ℓ) (p : WreathPowIdx G ℓ m) : WreathPowIdx G ℓ m :=
  let σ := cyclicShiftPerm q⁻¹
  ⟨⟨p.1.1 ∘ σ, (Equiv.sum_comp σ p.1.1).trans p.1.2⟩, fun j ↦ p.2 (σ j)⟩

omit [Finite G] in
theorem wreathShiftIdx_eval {m : ℕ} (q : CyclicGrp ℓ) (p : WreathPowIdx G ℓ m) (j : ZMod ℓ) :
    (⟨(wreathShiftIdx G ℓ q p).1.1 j, (wreathShiftIdx G ℓ q p).2 j⟩ :
      Σ d, WreathAdaptedIdx G ℓ d) =
      ⟨p.1.1 (cyclicShiftPerm q⁻¹ j), p.2 (cyclicShiftPerm q⁻¹ j)⟩ := by rfl

omit [Finite G] in
@[simp]
theorem wreathShiftIdx_one {m : ℕ} (p : WreathPowIdx G ℓ m) : wreathShiftIdx G ℓ 1 p = p := by
  rcases p with ⟨⟨deg, hdeg⟩, ι⟩
  have h : ∀ (τ : Equiv.Perm (ZMod ℓ)), τ = 1 →
      (⟨⟨deg ∘ τ, (Equiv.sum_comp τ deg).trans hdeg⟩, fun j ↦ ι (τ j)⟩ : WreathPowIdx G ℓ m) =
        ⟨⟨deg, hdeg⟩, ι⟩ := by rintro _ rfl; rfl
  exact h (cyclicShiftPerm (1 : CyclicGrp ℓ)⁻¹) (by rw [inv_one, cyclicShiftPerm_one])

omit [Finite G] in
theorem wreathShiftIdx_mul {m : ℕ} (q₁ q₂ : CyclicGrp ℓ) (p : WreathPowIdx G ℓ m) :
    wreathShiftIdx G ℓ (q₁ * q₂) p = wreathShiftIdx G ℓ q₁ (wreathShiftIdx G ℓ q₂ p) := by
  rcases p with ⟨⟨deg, hdeg⟩, ι⟩
  have h : ∀ (τ : Equiv.Perm (ZMod ℓ)), τ = cyclicShiftPerm q₂⁻¹ * cyclicShiftPerm q₁⁻¹ →
      (⟨⟨deg ∘ τ, (Equiv.sum_comp τ deg).trans hdeg⟩, fun j ↦ ι (τ j)⟩ : WreathPowIdx G ℓ m) =
        wreathShiftIdx G ℓ q₁ (wreathShiftIdx G ℓ q₂ ⟨⟨deg, hdeg⟩, ι⟩) := by rintro _ rfl; rfl
  exact h (cyclicShiftPerm (q₁ * q₂)⁻¹) (by rw [mul_inv_rev, cyclicShiftPerm_mul])

theorem wreathActC_powBasisVec {m : ℕ} (q : CyclicGrp ℓ) (p : WreathPowIdx G ℓ m) :
    wreathActC G ℓ q (wreathPowBasisVec G ℓ p) =
      koszulSign (cyclicShiftPerm q⁻¹) (wreathShiftIdx G ℓ q p).1.1 •
        wreathPowBasisVec G ℓ (wreathShiftIdx G ℓ q p) :=
  wreathActC_powCochain G ℓ q p.1.1 p.1.2 (fun i ↦ wreathAdaptedVec G ℓ (p.1.1 i) (p.2 i))

/-- Constant harmonic index predicate on `WreathPowIdx`. -/
def isConstHarmIdx {m : ℕ} (p : WreathPowIdx G ℓ m) : Prop :=
  ∃ (d : ℕ) (j : WreathHarmIdx G ℓ d), ∀ i : ZMod ℓ,
    (⟨p.1.1 i, p.2 i⟩ : Σ k, WreathAdaptedIdx G ℓ k) = ⟨d, Sum.inl j⟩

/-- All-harmonic index predicate on `WreathPowIdx`. -/
def isAllHarmIdx {m : ℕ} (p : WreathPowIdx G ℓ m) : Prop :=
  ∀ i : ZMod ℓ, ∃ j : WreathHarmIdx G ℓ (p.1.1 i), p.2 i = Sum.inl j

/-- Free-orbit harmonic index predicate on `WreathPowIdx`. -/
def isFreeHarmIdx {m : ℕ} (p : WreathPowIdx G ℓ m) : Prop :=
  isAllHarmIdx G ℓ p ∧ ¬ isConstHarmIdx G ℓ p

/-- Acyclic (non-all-harmonic) index predicate on `WreathPowIdx`. -/
def isAcyclicIdx {m : ℕ} (p : WreathPowIdx G ℓ m) : Prop :=
  ¬ isAllHarmIdx G ℓ p

omit [Finite G] in
theorem isConstHarmIdx_iff {m : ℕ} (p : WreathPowIdx G ℓ m) :
    isConstHarmIdx G ℓ p ↔ ∃ (d : ℕ) (j : WreathHarmIdx G ℓ d), ∀ i : ZMod ℓ,
      (⟨p.1.1 i, p.2 i⟩ : Σ k, WreathAdaptedIdx G ℓ k) = ⟨d, Sum.inl j⟩ := by rfl

omit [Finite G] in
theorem isAllHarmIdx_iff {m : ℕ} (p : WreathPowIdx G ℓ m) :
    isAllHarmIdx G ℓ p ↔ ∀ i : ZMod ℓ, ∃ j : WreathHarmIdx G ℓ (p.1.1 i), p.2 i = Sum.inl j := by
  rfl

omit [Finite G] in
theorem isFreeHarmIdx_iff {m : ℕ} (p : WreathPowIdx G ℓ m) :
    isFreeHarmIdx G ℓ p ↔ isAllHarmIdx G ℓ p ∧ ¬ isConstHarmIdx G ℓ p := by rfl

omit [Finite G] in
theorem isAcyclicIdx_iff {m : ℕ} (p : WreathPowIdx G ℓ m) :
    isAcyclicIdx G ℓ p ↔ ¬ isAllHarmIdx G ℓ p := by rfl

omit [Finite G] in
theorem wreathShiftIdx_const {m : ℕ} (q : CyclicGrp ℓ) (p : WreathPowIdx G ℓ m) :
    isConstHarmIdx G ℓ (wreathShiftIdx G ℓ q p) ↔ isConstHarmIdx G ℓ p := by
  let σ := cyclicShiftPerm q⁻¹
  constructor
  · rintro ⟨d, j, h⟩
    refine ⟨d, j, fun i ↦ ?_⟩
    have hstep : ∀ k : ZMod ℓ, k = i →
        (⟨p.1.1 k, p.2 k⟩ : Σ n, WreathAdaptedIdx G ℓ n) = ⟨d, Sum.inl j⟩ →
        (⟨p.1.1 i, p.2 i⟩ : Σ n, WreathAdaptedIdx G ℓ n) = ⟨d, Sum.inl j⟩ := by
      rintro _ rfl hk; exact hk
    exact hstep (σ (σ.symm i)) (σ.apply_symm_apply i) (h (σ.symm i))
  · rintro ⟨d, j, h⟩; exact ⟨d, j, fun i ↦ h (σ i)⟩

omit [Finite G] in
theorem wreathShiftIdx_allHarm {m : ℕ} (q : CyclicGrp ℓ) (p : WreathPowIdx G ℓ m) :
    isAllHarmIdx G ℓ (wreathShiftIdx G ℓ q p) ↔ isAllHarmIdx G ℓ p := by
  let σ := cyclicShiftPerm q⁻¹
  constructor
  · intro h i
    have hstep : ∀ k : ZMod ℓ, k = i →
        (∃ j : WreathHarmIdx G ℓ (p.1.1 k), p.2 k = Sum.inl j) →
        (∃ j : WreathHarmIdx G ℓ (p.1.1 i), p.2 i = Sum.inl j) := by
      rintro _ rfl hk; exact hk
    exact hstep (σ (σ.symm i)) (σ.apply_symm_apply i) (h (σ.symm i))
  · intro h i; exact h (σ i)

omit [Finite G] in
theorem wreathShiftIdx_free {m : ℕ} (q : CyclicGrp ℓ) (p : WreathPowIdx G ℓ m) :
    isFreeHarmIdx G ℓ (wreathShiftIdx G ℓ q p) ↔ isFreeHarmIdx G ℓ p :=
  and_congr (wreathShiftIdx_allHarm G ℓ q p) (not_congr (wreathShiftIdx_const G ℓ q p))

omit [Finite G] in
theorem wreathShiftIdx_acyclic {m : ℕ} (q : CyclicGrp ℓ) (p : WreathPowIdx G ℓ m) :
    isAcyclicIdx G ℓ (wreathShiftIdx G ℓ q p) ↔ isAcyclicIdx G ℓ p :=
  not_congr (wreathShiftIdx_allHarm G ℓ q p)

/-- Coordinate projection on `WreathCB G ℓ m` keeping only indices satisfying `P`. -/
def wreathProjPred (m : ℕ) (P : WreathPowIdx G ℓ m → Prop) :
    WreathCB G ℓ m →ₗ[ZMod ℓ] WreathCB G ℓ m := by
  classical
  exact (wreathPowBasis G ℓ m).constr (ZMod ℓ) fun p ↦ if P p then wreathPowBasisVec G ℓ p else 0

theorem wreathProjPred_powBasisVec (m : ℕ) (P : WreathPowIdx G ℓ m → Prop)
    (p : WreathPowIdx G ℓ m) [Decidable (P p)] :
    wreathProjPred G ℓ m P (wreathPowBasisVec G ℓ p) =
      if P p then wreathPowBasisVec G ℓ p else 0 := by
  have hv : wreathPowBasisVec G ℓ p = wreathPowBasis G ℓ m p := by simp [wreathPowBasis]
  conv_lhs => rw [hv, wreathProjPred, Module.Basis.constr_basis]
  by_cases hp : P p <;> simp [hp]

theorem wreathProjPred_comm_actC (m : ℕ) (P : WreathPowIdx G ℓ m → Prop)
    (hP : ∀ q p, P (wreathShiftIdx G ℓ q p) ↔ P p) (q : CyclicGrp ℓ) (F : WreathCB G ℓ m) :
    wreathProjPred G ℓ m P (wreathActC G ℓ q F) = wreathActC G ℓ q (wreathProjPred G ℓ m P F) := by
  classical
  have h : (wreathProjPred G ℓ m P).comp (wreathActC G ℓ q) =
      (wreathActC G ℓ q).comp (wreathProjPred G ℓ m P) :=
    (wreathPowBasis G ℓ m).ext fun p ↦ by
      have hv : wreathPowBasis G ℓ m p = wreathPowBasisVec G ℓ p := by simp [wreathPowBasis]
      simp only [LinearMap.comp_apply, hv, wreathActC_powBasisVec, map_zsmul,
        wreathProjPred_powBasisVec]
      by_cases hp : P p
      · rw [ite_eq_left ((hP q p).mpr hp), ite_eq_left hp, wreathActC_powBasisVec]
      · rw [ite_eq_right (mt (hP q p).mp hp), ite_eq_right hp, smul_zero, map_zero]
  exact LinearMap.congr_fun h F

theorem wreathProjPred_comm_cycOp (m s : ℕ) (P : WreathPowIdx G ℓ m → Prop)
    (hP : ∀ q p, P (wreathShiftIdx G ℓ q p) ↔ P p) (F : WreathCB G ℓ m) :
    wreathProjPred G ℓ m P (wreathCycOp G ℓ s F) =
      wreathCycOp G ℓ s (wreathProjPred G ℓ m P F) := by
  rw [wreathCycOp_def]
  split_ifs
  · simp [wreathProjPred_comm_actC G ℓ m P hP]
  · simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, wreathProjPred_comm_actC G ℓ m P hP]

/-- `wreathProjPred (isAllHarmIdx)` acts on any `powCochain deg f` by applying `wreathPiH` on
every coordinate! -/
theorem wreathProjAllHarm_powCochain {m : ℕ} (deg : ZMod ℓ → ℕ) (hdeg : ∑ i, deg i = m)
    (f : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)) :
    wreathProjPred G ℓ m (isAllHarmIdx G ℓ) (powCochain G ℓ deg hdeg f) =
      powCochain G ℓ deg hdeg (fun i ↦ wreathPiH G ℓ (deg i) (f i)) := by
  classical
  have hexp : ∀ (g : ∀ i : ZMod ℓ, WreathCG G ℓ (deg i)),
      powCochain G ℓ deg hdeg g =
        ∑ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (deg i),
          (∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (deg i)).repr (g i) (ι i)) •
            wreathPowBasisVec G ℓ ⟨⟨deg, hdeg⟩, ι⟩ := fun g ↦ by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun (x : PowCell (NonDegTuple G) ℓ m) ↦ LinearMap.ext_ring ?_
    change (powCochain G ℓ deg hdeg g).hom (Finsupp.single x (1 : ZMod ℓ)) =
      (∑ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (deg i),
        (∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (deg i)).repr (g i) (ι i)) •
          wreathPowBasisVec G ℓ ⟨⟨deg, hdeg⟩, ι⟩).hom (Finsupp.single x (1 : ZMod ℓ))
    let vx : ((normBarPowResolution (ZMod ℓ) G ℓ).complex.X m) := Finsupp.single x (1 : ZMod ℓ)
    rw [powCochain_apply_single]
    change _ = (∑ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (deg i),
      (∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (deg i)).repr (g i) (ι i)) •
        wreathPowBasisVec G ℓ ⟨⟨deg, hdeg⟩, ι⟩).hom vx
    rw [rep_hom_finset_sum]
    by_cases hx : ∀ i : ZMod ℓ, (x.val i).1 = deg i
    · rw [dite_eq_left hx]
      have hterm : ∀ ι : ∀ i : ZMod ℓ, WreathAdaptedIdx G ℓ (deg i),
          ((∏ i : ZMod ℓ, (wreathAdaptedBasis G ℓ (deg i)).repr (g i) (ι i)) •
            wreathPowBasisVec G ℓ ⟨⟨deg, hdeg⟩, ι⟩).hom vx =
          ∏ i : ZMod ℓ, ((wreathAdaptedBasis G ℓ (deg i)).repr (g i) (ι i) *
            evalWCG G ℓ (wreathAdaptedVec G ℓ (deg i) (ι i)) ((hx i) ▸ (x.val i).2)) := by
        intro ι
        rw [rep_hom_smul', smul_eq_mul]
        have hpc : (wreathPowBasisVec G ℓ ⟨⟨deg, hdeg⟩, ι⟩).hom vx =
            ∏ i : ZMod ℓ,
              evalWCG G ℓ (wreathAdaptedVec G ℓ (deg i) (ι i)) ((hx i) ▸ (x.val i).2) := by
          change (powCochain G ℓ deg hdeg _).hom (Finsupp.single x (1 : ZMod ℓ)) = _
          rw [powCochain_apply_single]
          exact dite_eq_left hx
        rw [hpc, ← Finset.prod_mul_distrib]
      change (∏ i : ZMod ℓ, evalWCG G ℓ (g i) ((hx i) ▸ (x.val i).2)) = _
      rw [Finset.sum_congr rfl fun ι _ ↦ hterm ι,
        ← Fintype.prod_sum (fun i j ↦ ((wreathAdaptedBasis G ℓ (deg i)).repr (g i)) j *
          evalWCG G ℓ (wreathAdaptedVec G ℓ (deg i) j) ((hx i) ▸ (x.val i).2))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsr := (wreathAdaptedBasis G ℓ (deg i)).sum_repr (g i)
      let vi : ((normBarResolution (ZMod ℓ) G).complex.X (deg i)) :=
        Finsupp.single ((hx i) ▸ (x.val i).2) (1 : ZMod ℓ)
      have hval := congrArg (fun φ : WreathCG G ℓ (deg i) ↦ φ.hom vi) hsr
      rw [rep_hom_finset_sum] at hval
      change (g i).hom vi = _
      rw [← hval]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv : wreathAdaptedBasis G ℓ (deg i) j = wreathAdaptedVec G ℓ (deg i) j := by
        simp [wreathAdaptedBasis]
      rw [rep_hom_smul', smul_eq_mul, hv]; rfl
    · rw [dite_eq_right hx]
      symm
      refine Finset.sum_eq_zero fun ι _ ↦ ?_
      rw [rep_hom_smul']
      change _ • (powCochain G ℓ deg hdeg _).hom (Finsupp.single x (1 : ZMod ℓ)) = 0
      rw [powCochain_apply_single, dite_eq_right hx, smul_zero]
  rw [hexp f, hexp (fun i ↦ wreathPiH G ℓ (deg i) (f i)), map_sum]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [map_smul, wreathProjPred_powBasisVec]
  have hpi_repr : ∀ (d : ℕ) (u : WreathCG G ℓ d) (j : WreathAdaptedIdx G ℓ d),
      (wreathAdaptedBasis G ℓ d).repr (wreathPiH G ℓ d u) j =
        match j with
        | Sum.inl _ => (wreathAdaptedBasis G ℓ d).repr u j
        | Sum.inr _ => 0 := fun d u j ↦ by
    have hsr := (wreathAdaptedBasis G ℓ d).sum_repr u
    conv_lhs => rw [← hsr, map_sum, map_sum, finsupp_finset_sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        wreathPiH, Module.Basis.constr_basis]
      cases j with
      | inl k =>
        dsimp only
        have hv : wreathAdaptedVec G ℓ d (Sum.inl k) = wreathAdaptedBasis G ℓ d (Sum.inl k) := by
          simp [wreathAdaptedBasis]
        rw [hv, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      | inr k => simp
    · intro k _ hne
      rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, wreathPiH, Module.Basis.constr_basis]
      cases k with
      | inl a =>
        dsimp only
        have hv : wreathAdaptedVec G ℓ d (Sum.inl a) = wreathAdaptedBasis G ℓ d (Sum.inl a) := by
          simp [wreathAdaptedBasis]
        rw [hv, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero]
      | inr _ => simp
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hall : isAllHarmIdx G ℓ ⟨⟨deg, hdeg⟩, ι⟩
  · rw [ite_eq_left hall]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    obtain ⟨j, hj⟩ := hall i
    dsimp only at hj
    rw [hpi_repr, hj]
  · rw [ite_eq_right hall, smul_zero]
    have hex : ∃ i : ZMod ℓ, ¬ ∃ j, ι i = Sum.inl j := by
      by_contra h; push Not at h; exact hall h
    rcases hex with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : ZMod ℓ,
        (wreathAdaptedBasis G ℓ (deg i)).repr (wreathPiH G ℓ (deg i) (f i)) (ι i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hpi_repr]
      cases h : ι i₀ with
      | inl j => exact absurd ⟨j, h⟩ hi₀
      | inr _ => rfl
    rw [hprod0, zero_smul]

theorem wreathDB_powBasisVec_of_allHarm {m : ℕ} (p : WreathPowIdx G ℓ m)
    (hp : isAllHarmIdx G ℓ p) : wreathDB G ℓ m (wreathPowBasisVec G ℓ p) = 0 := by
  unfold wreathPowBasisVec; rw [wreathDB_powCochain]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  obtain ⟨j, hj⟩ := hp r
  rw [powCochain_eq_zero_of_coord_zero G ℓ _ _ _ r (by
    simp only [↓reduceDIte, hj, wreathDG_adaptedVec_harm]
    have h0 : ∀ (a b : ℕ) (h : a = b), (h.symm ▸ (0 : WreathCG G ℓ b) : WreathCG G ℓ a) = 0 := by
      rintro _ _ rfl; rfl
    exact h0 _ _ (Function.update_self r _ p.1.1)), smul_zero]

theorem wreathProjAllHarm_dB_eq_zero (m : ℕ) (F : WreathCB G ℓ m) :
    wreathProjPred G ℓ (m + 1) (isAllHarmIdx G ℓ) (wreathDB G ℓ m F) = 0 := by
  classical
  have h : (wreathProjPred G ℓ (m + 1) (isAllHarmIdx G ℓ)).comp (wreathDB G ℓ m) = 0 :=
    (wreathPowBasis G ℓ m).ext fun p ↦ by
      have hv : wreathPowBasis G ℓ m p = wreathPowBasisVec G ℓ p := by simp [wreathPowBasis]
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hv]
      unfold wreathPowBasisVec
      rw [wreathDB_powCochain, map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [map_zsmul, wreathProjAllHarm_powCochain]
      rw [powCochain_eq_zero_of_coord_zero G ℓ _ _ _ r (by
        simp only [↓reduceDIte]
        have hc : ∀ (a : ℕ) (h : a = p.1.1 r + 1) (u : WreathCG G ℓ (p.1.1 r)),
            wreathPiH G ℓ a (h.symm ▸ wreathDG G ℓ (p.1.1 r) u) = 0 := by
          rintro _ rfl u; exact wreathPiH_dG G ℓ (p.1.1 r) u
        exact hc _ (Function.update_self r _ p.1.1) _), smul_zero]
  exact LinearMap.congr_fun h F

theorem wreathProjFree_dB_eq_zero (m : ℕ) (F : WreathCB G ℓ m) :
    wreathProjPred G ℓ (m + 1) (isFreeHarmIdx G ℓ) (wreathDB G ℓ m F) = 0 := by
  classical
  have hcomp : wreathProjPred G ℓ (m + 1) (isFreeHarmIdx G ℓ) ∘ₗ
      wreathProjPred G ℓ (m + 1) (isAllHarmIdx G ℓ) =
      wreathProjPred G ℓ (m + 1) (isFreeHarmIdx G ℓ) :=
    (wreathPowBasis G ℓ (m + 1)).ext fun p ↦ by
      have hv : wreathPowBasis G ℓ (m + 1) p = wreathPowBasisVec G ℓ p := by simp [wreathPowBasis]
      simp only [LinearMap.comp_apply, hv, wreathProjPred_powBasisVec]
      by_cases hf : isFreeHarmIdx G ℓ p
      · rw [ite_eq_left hf.1, wreathProjPred_powBasisVec, ite_eq_left hf]
      · by_cases ha : isAllHarmIdx G ℓ p
        · rw [ite_eq_left ha, wreathProjPred_powBasisVec, ite_eq_right hf]
        · rw [ite_eq_right ha, map_zero, ite_eq_right hf]
  rw [← LinearMap.congr_fun hcomp (wreathDB G ℓ m F), LinearMap.comp_apply,
    wreathProjAllHarm_dB_eq_zero, map_zero]

theorem wreathProjConst_dB_eq_zero (m : ℕ) (F : WreathCB G ℓ m) :
    wreathProjPred G ℓ (m + 1) (isConstHarmIdx G ℓ) (wreathDB G ℓ m F) = 0 := by
  classical
  have hcomp : wreathProjPred G ℓ (m + 1) (isConstHarmIdx G ℓ) ∘ₗ
      wreathProjPred G ℓ (m + 1) (isAllHarmIdx G ℓ) =
      wreathProjPred G ℓ (m + 1) (isConstHarmIdx G ℓ) :=
    (wreathPowBasis G ℓ (m + 1)).ext fun p ↦ by
      have hv : wreathPowBasis G ℓ (m + 1) p = wreathPowBasisVec G ℓ p := by simp [wreathPowBasis]
      simp only [LinearMap.comp_apply, hv, wreathProjPred_powBasisVec]
      by_cases hc : isConstHarmIdx G ℓ p
      · have ha : isAllHarmIdx G ℓ p := fun i ↦ by
          rcases hc with ⟨d, j, h⟩
          cases Sigma.mk.inj_iff.mp (h i) with
          | intro hd hj => subst hd; exact ⟨j, eq_of_heq hj⟩
        rw [ite_eq_left ha, wreathProjPred_powBasisVec, ite_eq_left hc]
      · by_cases ha : isAllHarmIdx G ℓ p
        · rw [ite_eq_left ha, wreathProjPred_powBasisVec, ite_eq_right hc]
        · rw [ite_eq_right ha, map_zero, ite_eq_right hc]
  rw [← LinearMap.congr_fun hcomp (wreathDB G ℓ m F), LinearMap.comp_apply,
    wreathProjAllHarm_dB_eq_zero, map_zero]

theorem wreathProjAcyclic_comm_dB (m : ℕ) (F : WreathCB G ℓ m) :
    wreathProjPred G ℓ (m + 1) (isAcyclicIdx G ℓ) (wreathDB G ℓ m F) =
      wreathDB G ℓ m (wreathProjPred G ℓ m (isAcyclicIdx G ℓ) F) := by
  classical
  have hadd : ∀ (k : ℕ) (x : WreathCB G ℓ k),
      wreathProjPred G ℓ k (isAllHarmIdx G ℓ) x +
        wreathProjPred G ℓ k (isAcyclicIdx G ℓ) x = x := by
    intro k
    have h : wreathProjPred G ℓ k (isAllHarmIdx G ℓ) +
        wreathProjPred G ℓ k (isAcyclicIdx G ℓ) = LinearMap.id :=
      (wreathPowBasis G ℓ k).ext fun p ↦ by
        have hv : wreathPowBasis G ℓ k p = wreathPowBasisVec G ℓ p := by simp [wreathPowBasis]
        simp only [LinearMap.add_apply, LinearMap.id_apply, hv, wreathProjPred_powBasisVec]
        by_cases ha : isAllHarmIdx G ℓ p
        · rw [ite_eq_left ha, ite_eq_right (fun h : isAcyclicIdx G ℓ p ↦ h ha), add_zero]
        · have hac : isAcyclicIdx G ℓ p := ha
          rw [ite_eq_right ha, ite_eq_left hac, zero_add]
    exact LinearMap.congr_fun h
  have hd_all : wreathDB G ℓ m (wreathProjPred G ℓ m (isAllHarmIdx G ℓ) F) = 0 := by
    have h : (wreathDB G ℓ m).comp (wreathProjPred G ℓ m (isAllHarmIdx G ℓ)) = 0 :=
      (wreathPowBasis G ℓ m).ext fun p ↦ by
        have hv : wreathPowBasis G ℓ m p = wreathPowBasisVec G ℓ p := by simp [wreathPowBasis]
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, hv, wreathProjPred_powBasisVec]
        split_ifs with ha
        · exact wreathDB_powBasisVec_of_allHarm G ℓ p ha
        · exact map_zero _
    exact LinearMap.congr_fun h F
  have h1 := hadd (m + 1) (wreathDB G ℓ m F)
  rw [wreathProjAllHarm_dB_eq_zero, zero_add] at h1
  have h2 := congrArg (wreathDB G ℓ m) (hadd m F)
  rw [map_add, hd_all, zero_add] at h2
  exact h1.trans h2.symm

end HodgeBasis

end PaperLib.Algebra.KTheory.QuillenFiniteField
