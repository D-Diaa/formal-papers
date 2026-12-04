module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.CompactGroup.Cardinal
public import PaperLib.Topology.CompactGroup.StructurePillars

import PaperLib.Topology.Algebra.Group.BohrTopology
import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
import PaperLib.Topology.Algebra.Group.KakutaniKodaira
import PaperLib.Topology.Algebra.Group.OpenMapping
import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Compactness.CountableNetwork
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Algebra.Group.OpenSubgroup.SigmaCompact

/-!
# Density–Weight Inequality for Compact Groups and Comfort–Itzkowitz Monotonicity

This module proves the two culminating cardinal-invariant theorems for compact and locally compact
topological groups:

1. **Compact density–weight inequality (`TopologicalGroup.topologicalDensity_le_of_compact`)**:
   for every compact Hausdorff topological group $G$ and every infinite cardinal
   $\kappa \ge \aleph_0$ satisfying $w(G) \le 2^\kappa$, one has $d(G) \le \kappa$. The proof
   runs in four stages:
   - *Stage 1 (connected compact Hausdorff abelian groups)*:
     `PontryaginDual.topologicalWeight_eq_mk_pontryaginDual` bounds $\#\widehat{A} \le 2^\kappa$.
     Connectedness of $A$ forces $\widehat{A}$ to be torsion-free, so
     `Additive (PontryaginDual A)` injects into its $\mathbb{Q}$-divisible hull
     $V = \mathrm{DivisibleHull}(\mathrm{Additive}\,\widehat{A})$, whose $\mathbb{Q}$-vector-space
     basis $J$ satisfies $\#J \le \#\widehat{A} \le 2^\kappa$. Dualizing the direct-sum
     decomposition $V \cong \bigoplus_J \mathbb{Q}$ and extending circle-valued characters from
     $\widehat{A}$ to $V$ yields a continuous surjection from
     $\prod_{j \in J} \widehat{\mathbb{Q}}$ onto $A$, where $\widehat{\mathbb{Q}}$ embeds into
     $\mathbb{T}^{\mathbb{Q}}$ and is therefore second-countable. Generalized Pondiczery then
     gives $d(A) \le \kappa$.
   - *Stage 2 (semisimple connected compact groups)*:
     `semisimple_connected_compact_quotient_center` writes
     $G / Z(G) \simeq_t^* \prod_{i \in I} S_i$ with each $S_i$ a nontrivial compact
     finite-dimensional smooth real Lie group (hence second-countable) and
     $\#I \le \max(\aleph_0, w(G / Z(G))) \le 2^\kappa$; generalized Pondiczery together with
     Ivanovskii's profinite density bound on $Z(G)$ yields $d(G) \le \kappa$.
   - *Stage 3 (connected compact Hausdorff groups)*: `connected_compact_levi_malcev` factors
     $G = Z_0(G) \cdot [G, G]$ as a continuous image of $Z_0(G) \times [G, G]$.
   - *Stage 4 (arbitrary compact Hausdorff groups)*: reduction via $G^\circ$ and the profinite
     quotient $G / G^\circ$.

2. **Comfort–Itzkowitz Density Theorem
   (`TopologicalGroup.topologicalDensity_le_of_isClosed_subgroup`)**:
   for every locally compact Hausdorff topological group $G$ and closed subgroup $N \le G$,
   $d(N) \le d(G)$; in particular, every closed subgroup of a separable locally compact Hausdorff
   group is separable (`TopologicalGroup.separableSpace_of_isClosed_subgroup`).

3. **Concrete witnesses and sharpness**:
   exact density of `CantorGroup`, separability of every closed subgroup of
   `Multiplicative ℝ × Circle × CantorGroup`, and a separable compact Hausdorff space
   (`Ultrafilter ℕ`) containing a closed non-separable subspace (the Stone–Čech remainder
   $\beta\mathbb{N} \setminus \mathbb{N}$).

## Main declarations

- `TopologicalGroup.topologicalDensity_le_of_compact_abelian_connected`,
  `TopologicalGroup.topologicalDensity_le_of_semisimpleConnectedCompact`,
  `TopologicalGroup.topologicalDensity_le_of_compact_connected`,
  `TopologicalGroup.topologicalDensity_le_of_compact`: compact density–weight inequality at all
  four stages.
- `TopologicalGroup.topologicalDensity_le_of_isClosed_subgroup`,
  `TopologicalGroup.separableSpace_of_isClosed_subgroup`: Comfort–Itzkowitz monotonicity of
  topological density for closed subgroups of locally compact Hausdorff groups.
- `TopologicalGroup.topologicalDensity_cantorGroup`,
  `TopologicalGroup.separableSpace_subgroup_real_circle_cantor`,
  `TopologicalGroup.exists_compact_t2_separable_closed_not_separable`: concrete witnesses and
  sharpness.
-/

public section

open Cardinal Set Topology TopologicalSpace
open scoped Pointwise

namespace TopologicalGroup

/-! ### 1. Connected Abelian Stage via Pontryagin Duality and Divisible Hull -/

section Stage1Abelian

universe u

private def DiscreteMul (α : Type*) : Type _ := α

private instance (α : Type*) [Group α] : Group (DiscreteMul α) :=
  inferInstanceAs (Group α)

private instance (α : Type*) [CommGroup α] : CommGroup (DiscreteMul α) :=
  inferInstanceAs (CommGroup α)

private instance (α : Type*) : TopologicalSpace (DiscreteMul α) := ⊥

private instance (α : Type*) : DiscreteTopology (DiscreteMul α) := ⟨rfl⟩

private instance (α : Type*) [Group α] : IsTopologicalGroup (DiscreteMul α) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private lemma continuous_pontryaginDual_eval_const {G : Type*} [Monoid G] [TopologicalSpace G]
    (g : G) : Continuous (fun χ : PontryaginDual G ↦ χ g) :=
  (ContinuousMonoidHom.instContinuousEvalConst G Circle).continuous_eval_const g

private lemma topologicalDensity_pontryaginDual_discreteRat_le_aleph0 :
    topologicalDensity (PontryaginDual (DiscreteMul (Multiplicative ℚ))) ≤ ℵ₀ := by
  let ι : PontryaginDual (DiscreteMul (Multiplicative ℚ)) →
      (DiscreteMul (Multiplicative ℚ) → Circle) := fun χ q ↦ χ q
  have hcont : Continuous ι := continuous_pi fun q ↦ continuous_pontryaginDual_eval_const q
  have hinj : Function.Injective ι := fun _ _ h ↦ PontryaginDual.ext fun q ↦ congrFun h q
  have hemb : IsEmbedding ι := (hcont.isClosedEmbedding hinj).isEmbedding
  have _ : Countable (DiscreteMul (Multiplicative ℚ)) :=
    (inferInstance : Countable ℚ)
  have _ : SecondCountableTopology (PontryaginDual (DiscreteMul (Multiplicative ℚ))) :=
    hemb.secondCountableTopology
  exact (topologicalDensity_le_piWeight _).trans
    ((piWeight_le_topologicalWeight _).trans
      (secondCountableTopology_iff_topologicalWeight_le_aleph0.mp inferInstance))

private lemma exists_ratDivisibleHull_surjection_of_connectedSpace
    (A : Type u) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [ConnectedSpace A] :
    ∃ (J : Type u), #J ≤ #(PontryaginDual A) ∧
      ∃ (f : (J → ULift.{u} (PontryaginDual (DiscreteMul (Multiplicative ℚ)))) → A),
        Continuous f ∧ Function.Surjective f := by
  classical
  let D := Additive (PontryaginDual A)
  have _ : HasUniqueDiv D :=
    { nsmul_right_injective := fun n hn a b hab ↦ Additive.toMul.injective <|
        (PontryaginDual.instHasUniqueRootsOfPreconnectedSpace A).pow_left_injective hn <| by
          have h1 : Additive.toMul (n • a) = Additive.toMul (n • b) := congrArg Additive.toMul hab
          rwa [toMul_nsmul, toMul_nsmul] at h1 }
  let V := DivisibleHull D
  let b := Module.Basis.ofVectorSpace ℚ V
  let J : Type u := ↥(Module.Basis.ofVectorSpaceIndex ℚ V)
  have hJ_card : #J ≤ #D := by
    let g₀ : D × ℕ+ → V := fun p ↦ DivisibleHull.mk p.1 p.2
    have hg₀_surj : Function.Surjective g₀ := fun v ↦ by
      induction v using DivisibleHull.ind with
      | mk m s => exact ⟨(m, s), rfl⟩
    have hV_le : #V ≤ #(D × ℕ+) := Cardinal.mk_le_of_surjective hg₀_surj
    by_cases hD_fin : Finite D
    · have _ : Finite (PontryaginDual A) := hD_fin
      have _ : CompactSpace (PontryaginDual A) := Finite.compactSpace
      have _ : Finite (PontryaginDual (PontryaginDual A)) := inferInstance
      have _ : Finite A := Finite.of_equiv _ (PontryaginDual.compactEvalEquiv A).toEquiv.symm
      have _ : DiscreteTopology A := Finite.instDiscreteTopology
      have _ : Subsingleton A := ⟨fun a b ↦ by
        rcases isClopen_iff.mp
            ⟨isClosed_discrete ({a} : Set A), isOpen_discrete ({a} : Set A)⟩ with h0 | h1
        · exact (Set.notMem_empty a (h0 ▸ Set.mem_singleton a)).elim
        · exact (Set.mem_singleton_iff.mp (h1 ▸ Set.mem_univ b)).symm⟩
      have _ : Subsingleton (PontryaginDual A) :=
        ⟨fun χ₁ χ₂ ↦ PontryaginDual.ext fun a ↦ by
          rw [Subsingleton.elim a 1, _root_.map_one, _root_.map_one]⟩
      have _ : Subsingleton D := inferInstance
      have _ : Subsingleton V := ⟨fun x y ↦ by
        induction x using DivisibleHull.ind with | mk m s =>
        induction y using DivisibleHull.ind with | mk m' s' =>
        rw [Subsingleton.elim m 0, Subsingleton.elim m' 0, DivisibleHull.mk_zero,
          DivisibleHull.mk_zero]⟩
      have hJ_empty : IsEmpty J := ⟨fun j ↦ b.ne_zero j (Subsingleton.elim _ _)⟩
      simp
    · have _ : Infinite D := not_finite_iff_infinite.mp hD_fin
      have hD_inf : ℵ₀ ≤ #D := Cardinal.aleph0_le_mk D
      have hV_le_D : #V ≤ #D := by
        refine hV_le.trans ?_
        rw [Cardinal.mk_prod, Cardinal.lift_uzero]
        have hPNat : Cardinal.lift.{u, 0} #ℕ+ = (ℵ₀ : Cardinal.{u}) := by
          have heq : (#ℕ+ : Cardinal.{0}) = ℵ₀ := by
            simpa only [Cardinal.mk_nat] using Cardinal.mk_congr Equiv.pnatEquivNat
          rw [heq, Cardinal.lift_aleph0]
        rw [hPNat]
        exact (mul_le_mul' le_rfl hD_inf).trans_eq (Cardinal.mul_eq_self hD_inf)
      exact (Cardinal.mk_le_of_injective b.injective).trans hV_le_D
  let _ : DiscreteTopology (PontryaginDual A) := inferInstance
  let ιM : PontryaginDual A →ₜ* DiscreteMul (Multiplicative V) :=
    { toFun := fun χ ↦ Multiplicative.ofAdd (DivisibleHull.coeAddMonoidHom D (Additive.ofMul χ))
      map_one' := by
        change Multiplicative.ofAdd (DivisibleHull.coeAddMonoidHom D 0) = (1 : Multiplicative V)
        rw [map_zero, ofAdd_zero]
      map_mul' := fun χ₁ χ₂ ↦ by
        change Multiplicative.ofAdd
          (DivisibleHull.coeAddMonoidHom D (Additive.ofMul χ₁ + Additive.ofMul χ₂)) =
          Multiplicative.ofAdd (DivisibleHull.coeAddMonoidHom D (Additive.ofMul χ₁)) *
            Multiplicative.ofAdd (DivisibleHull.coeAddMonoidHom D (Additive.ofMul χ₂))
        rw [map_add, ofAdd_add]
      continuous_toFun := continuous_of_discreteTopology }
  let res : (J → ULift.{u} (PontryaginDual (DiscreteMul (Multiplicative ℚ)))) →
      PontryaginDual (DiscreteMul (Multiplicative V)) := fun g ↦
    { toFun := fun v ↦ ∏ j ∈ (b.repr (Multiplicative.toAdd v)).support,
        (g j).down (Multiplicative.ofAdd (b.repr (Multiplicative.toAdd v) j))
      map_one' := by
        change ∏ j ∈ (b.repr (0 : V)).support, _ = 1
        simp
      map_mul' := fun x y ↦ by
        let xV : V := Multiplicative.toAdd x
        let yV : V := Multiplicative.toAdd y
        change ∏ j ∈ (b.repr (xV + yV)).support,
            (g j).down (Multiplicative.ofAdd ((b.repr (xV + yV)) j)) =
          (∏ j ∈ (b.repr xV).support, (g j).down (Multiplicative.ofAdd ((b.repr xV) j))) *
            (∏ j ∈ (b.repr yV).support, (g j).down (Multiplicative.ofAdd ((b.repr yV) j)))
        rw [map_add]
        let f₁ := b.repr xV
        let f₂ := b.repr yV
        let S := f₁.support ∪ f₂.support
        have hs1 : (f₁ + f₂).support ⊆ S := Finsupp.support_add
        have h1 : ∀ j ∈ S, j ∉ (f₁ + f₂).support →
            (g j).down (Multiplicative.ofAdd ((f₁ + f₂) j)) = 1 := fun j _ hj ↦ by
          rw [Finsupp.notMem_support_iff.mp hj, ofAdd_zero]
          exact _root_.map_one (g j).down
        have h2 : ∀ j ∈ S, j ∉ f₁.support →
            (g j).down (Multiplicative.ofAdd (f₁ j)) = 1 := fun j _ hj ↦ by
          rw [Finsupp.notMem_support_iff.mp hj, ofAdd_zero]
          exact _root_.map_one (g j).down
        have h3 : ∀ j ∈ S, j ∉ f₂.support →
            (g j).down (Multiplicative.ofAdd (f₂ j)) = 1 := fun j _ hj ↦ by
          rw [Finsupp.notMem_support_iff.mp hj, ofAdd_zero]
          exact _root_.map_one (g j).down
        rw [Finset.prod_subset hs1 h1, Finset.prod_subset Finset.subset_union_left h2,
          Finset.prod_subset Finset.subset_union_right h3, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Finsupp.add_apply, ofAdd_add]
        exact _root_.map_mul (g j).down _ _
      continuous_toFun := continuous_of_discreteTopology }
  have hres_cont : Continuous res := by
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry res ?_
    rw [continuous_prod_of_discrete_right]
    intro v
    let s : Finset J := (b.repr (Multiplicative.toAdd v)).support
    have hcont_j : ∀ j : J,
        Continuous (fun g : J → ULift.{u} (PontryaginDual (DiscreteMul (Multiplicative ℚ))) ↦
          (g j).down (Multiplicative.ofAdd (b.repr (Multiplicative.toAdd v) j))) := fun j ↦ by
      have h1 : Continuous (fun χ : PontryaginDual (DiscreteMul (Multiplicative ℚ)) ↦
          χ (Multiplicative.ofAdd (b.repr (Multiplicative.toAdd v) j))) :=
        continuous_pontryaginDual_eval_const _
      have h2 :
          Continuous (fun g : J → ULift.{u} (PontryaginDual (DiscreteMul (Multiplicative ℚ))) ↦
            (g j).down) :=
        continuous_uliftDown.comp (continuous_apply j)
      exact h1.comp h2
    have hprod_cont : ∀ t : Finset J,
        Continuous (fun g : J → ULift.{u} (PontryaginDual (DiscreteMul (Multiplicative ℚ))) ↦
          ∏ j ∈ t, (g j).down (Multiplicative.ofAdd (b.repr (Multiplicative.toAdd v) j))) := by
      intro t
      induction t using Finset.induction with
      | empty => simpa using continuous_const
      | @insert j t' hj ih =>
        have hfun : (fun g : J → ULift.{u} (PontryaginDual (DiscreteMul (Multiplicative ℚ))) ↦
            ∏ i ∈ insert j t',
              (g i).down (Multiplicative.ofAdd (b.repr (Multiplicative.toAdd v) i))) =
            fun g ↦ (g j).down (Multiplicative.ofAdd (b.repr (Multiplicative.toAdd v) j)) *
              ∏ i ∈ t', (g i).down (Multiplicative.ofAdd (b.repr (Multiplicative.toAdd v) i)) :=
          funext fun g ↦ Finset.prod_insert hj
        rw [hfun]
        exact (hcont_j j).mul ih
    exact hprod_cont s
  have hres_surj : Function.Surjective res := by
    intro ψ
    refine ⟨fun j ↦ ULift.up
      { toFun := fun q ↦ ψ (Multiplicative.ofAdd ((Multiplicative.toAdd q) • b j))
        map_one' := by
          change ψ (Multiplicative.ofAdd ((0 : ℚ) • b j)) = 1
          rw [zero_smul, ofAdd_zero]
          exact _root_.map_one ψ
        map_mul' := fun q₁ q₂ ↦ by
          change ψ (Multiplicative.ofAdd
            ((Multiplicative.toAdd q₁ + Multiplicative.toAdd q₂) • b j)) =
            ψ (Multiplicative.ofAdd (Multiplicative.toAdd q₁ • b j)) *
              ψ (Multiplicative.ofAdd (Multiplicative.toAdd q₂ • b j))
          rw [add_smul, ofAdd_add]
          exact _root_.map_mul ψ _ _
        continuous_toFun := continuous_of_discreteTopology }, ?_⟩
    refine PontryaginDual.ext fun v ↦ ?_
    have hv_sum : (v : Multiplicative V) =
        ∏ j ∈ (b.repr (Multiplicative.toAdd v)).support,
          Multiplicative.ofAdd (b.repr (Multiplicative.toAdd v) j • b j) := by
      have hlin := b.linearCombination_repr (Multiplicative.toAdd v)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      exact (congrArg Multiplicative.ofAdd hlin.symm).trans (ofAdd_sum _ _)
    have hψ_prod : ψ v = ∏ j ∈ (b.repr (Multiplicative.toAdd v)).support,
        ψ (Multiplicative.ofAdd (b.repr (Multiplicative.toAdd v) j • b j)) := by
      conv_lhs => rw [show v = (v : Multiplicative V) from rfl, hv_sum]
      exact _root_.map_prod (ψ.toMonoidHom : DiscreteMul (Multiplicative V) →* Circle) _ _
    exact hψ_prod.symm
  let dualIncl : PontryaginDual (DiscreteMul (Multiplicative V)) →ₜ*
      PontryaginDual (PontryaginDual A) :=
    PontryaginDual.map ιM
  have hdualIncl_surj : Function.Surjective dualIncl := by
    intro Φ
    let eCircle := TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
    let χAdd : D →+ UnitAddCircle :=
      { toFun := fun x ↦ eCircle.symm (Additive.ofMul (Φ (Additive.toMul x)))
        map_zero' := by simp
        map_add' := fun x₁ x₂ ↦ by
          change eCircle.symm (Additive.ofMul (Φ (Additive.toMul x₁ * Additive.toMul x₂))) = _
          rw [_root_.map_mul, ofMul_mul, map_add] }
    let fAdd : D →+ V := DivisibleHull.coeAddMonoidHom D
    have hfAdd_inj : Function.Injective fAdd := DivisibleHull.coe_injective
    obtain ⟨ψAdd, hψAdd⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hfAdd_inj χAdd
    refine ⟨{ toFun := fun v ↦ Additive.toMul (eCircle (ψAdd (Multiplicative.toAdd v)))
              map_one' := by
                change Additive.toMul (eCircle (ψAdd (0 : V))) = 1
                rw [map_zero, map_zero, toMul_zero]
              map_mul' := fun v₁ v₂ ↦ by
                change Additive.toMul (eCircle (ψAdd (Multiplicative.toAdd v₁ +
                    Multiplicative.toAdd v₂))) =
                  Additive.toMul (eCircle (ψAdd (Multiplicative.toAdd v₁))) *
                    Additive.toMul (eCircle (ψAdd (Multiplicative.toAdd v₂)))
                rw [map_add, map_add, toMul_add]
              continuous_toFun := continuous_of_discreteTopology }, ?_⟩
    refine PontryaginDual.ext fun χ ↦ ?_
    have h1 := DFunLike.congr_fun hψAdd (Additive.ofMul χ)
    change ψAdd (fAdd (Additive.ofMul χ)) = χAdd (Additive.ofMul χ) at h1
    change Additive.toMul (eCircle (ψAdd (fAdd (Additive.ofMul χ)))) = Φ χ
    rw [h1]
    simp [χAdd]
  let f : (J → ULift.{u} (PontryaginDual (DiscreteMul (Multiplicative ℚ)))) → A :=
    fun g ↦ (PontryaginDual.compactEvalEquiv A).symm (dualIncl (res g))
  have hf_cont : Continuous f :=
    (PontryaginDual.compactEvalEquiv A).symm.continuous.comp (dualIncl.continuous.comp hres_cont)
  have hf_surj : Function.Surjective f :=
    (PontryaginDual.compactEvalEquiv A).symm.surjective.comp (hdualIncl_surj.comp hres_surj)
  exact ⟨J, hJ_card, f, hf_cont, hf_surj⟩

/-- **Compact density–weight inequality (Stage 1: connected compact Hausdorff abelian groups)**:
for every compact Hausdorff connected abelian topological group $A$ and every infinite cardinal
$\kappa \ge \aleph_0$ satisfying $w(A) \le 2^\kappa$, one has $d(A) \le \kappa$. -/
theorem topologicalDensity_le_of_compact_abelian_connected (A : Type u) [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [ConnectedSpace A]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hw : topologicalWeight A ≤ 2 ^ κ) :
    topologicalDensity A ≤ κ := by
  obtain ⟨J, hJ_card, f, hf_cont, hf_surj⟩ :=
    exists_ratDivisibleHull_surjection_of_connectedSpace A
  have hJ_le : #J ≤ 2 ^ κ :=
    hJ_card.trans ((PontryaginDual.topologicalWeight_eq_mk_pontryaginDual A).symm.trans_le hw)
  have hd_q :
      topologicalDensity (ULift.{u} (PontryaginDual (DiscreteMul (Multiplicative ℚ)))) ≤ κ := by
    rw [topologicalDensity_uLift]
    exact (Cardinal.lift_le.mpr topologicalDensity_pontryaginDual_discreteRat_le_aleph0).trans
      (by simpa using hκ)
  have hd_pi :
      topologicalDensity (J → ULift.{u} (PontryaginDual (DiscreteMul (Multiplicative ℚ)))) ≤ κ :=
    topologicalDensity_pi_le_of_card_le_two_pow hκ hJ_le fun _ ↦ hd_q
  exact (topologicalDensity_le_of_continuous_surjective hf_cont hf_surj).trans hd_pi

end Stage1Abelian

/-! ### 2. Semisimple Connected, General Connected, and Arbitrary Compact Stages -/

section Stages234

universe u

private lemma card_index_le_max_aleph0_topologicalWeight_of_pi {I : Type u} (S : I → Type u)
    [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)] [∀ i, T1Space (S i)]
    [∀ i, Nontrivial (S i)] :
    #I ≤ max ℵ₀ (topologicalWeight (∀ i, S i)) := by
  classical
  obtain ⟨ℬ, hℬ_basis, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight (∀ i, S i)
  choose s hs using fun i : I ↦ exists_ne (1 : S i)
  have hcov : ∀ i : I, ∃ B ∈ ℬ, (1 : ∀ j, S j) ∈ B ∧ ∀ x ∈ B, x i ≠ s i := fun i ↦ by
    have hopen : IsOpen {x : ∀ j, S j | x i ≠ s i} :=
      isClosed_singleton.isOpen_compl.preimage (continuous_apply i)
    have h1 : (1 : ∀ j, S j) ∈ {x : ∀ j, S j | x i ≠ s i} := Ne.symm (hs i)
    exact hℬ_basis.exists_subset_of_mem_open h1 hopen
  choose B_of hB_mem hB_one hB_sub using hcov
  let ℬ₁ : Type u := {B : Set (∀ j, S j) // B ∈ ℬ ∧ (1 : ∀ j, S j) ∈ B}
  have hfin : ∀ b : ℬ₁, Set.Finite {i : I | ∀ x ∈ b.1, x i ≠ s i} := fun b ↦ by
    obtain ⟨F, U, hU, hFU⟩ := isOpen_pi_iff.mp (hℬ_basis.isOpen b.2.1) 1 b.2.2
    refine F.finite_toSet.subset fun i hi ↦ ?_
    by_contra hiF
    let y : ∀ j, S j := Function.update (1 : ∀ j, S j) i (s i)
    have hyF : y ∈ Set.pi (F : Set I) U := fun j hjF ↦ by
      have hji : j ≠ i := fun h ↦ hiF (h ▸ hjF)
      simpa [y, hji] using (hU j hjF).2
    have hyB : y ∈ b.1 := hFU hyF
    exact hi y hyB (by simp [y])
  have hI_eq : (Set.univ : Set I) = ⋃ b : ℬ₁, {i : I | ∀ x ∈ b.1, x i ≠ s i} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨⟨B_of i, hB_mem i, hB_one i⟩, hB_sub i⟩
  have hI_le : #I ≤ #(Σ b : ℬ₁, {i : I | ∀ x ∈ b.1, x i ≠ s i}) := by
    let g : (Σ b : ℬ₁, {i : I | ∀ x ∈ b.1, x i ≠ s i}) → I := fun p ↦ p.2.1
    have hg_surj : Function.Surjective g := fun i ↦ by
      have hi : i ∈ ⋃ b : ℬ₁, {i : I | ∀ x ∈ b.1, x i ≠ s i} := hI_eq ▸ Set.mem_univ i
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hi
      exact ⟨⟨b, ⟨i, hb⟩⟩, rfl⟩
    exact Cardinal.mk_le_of_surjective hg_surj
  have hℬ₁_le : #ℬ₁ ≤ #↥ℬ :=
    Cardinal.mk_le_of_injective (f := fun b : ℬ₁ ↦ (⟨b.1, b.2.1⟩ : ↥ℬ))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥ℬ → Set (∀ j, S j)) h)
  calc
    #I ≤ #(Σ b : ℬ₁, {i : I | ∀ x ∈ b.1, x i ≠ s i}) := hI_le
    _ = Cardinal.sum (fun b : ℬ₁ ↦ #{i : I | ∀ x ∈ b.1, x i ≠ s i}) := by
      simp only [Cardinal.mk_sigma]
    _ ≤ Cardinal.sum (fun _ : ℬ₁ ↦ ℵ₀) := Cardinal.sum_le_sum _ _ fun b ↦
      (Cardinal.lt_aleph0_iff_finite.mpr (hfin b)).le
    _ = #ℬ₁ * ℵ₀ := Cardinal.sum_const' _ _
    _ ≤ #↥ℬ * ℵ₀ := mul_le_mul' hℬ₁_le le_rfl
    _ = topologicalWeight (∀ i, S i) * ℵ₀ := by rw [hℬ_card]
    _ ≤ max ℵ₀ (topologicalWeight (∀ i, S i)) * max ℵ₀ (topologicalWeight (∀ i, S i)) :=
      mul_le_mul' (le_max_right _ _) (le_max_left _ _)
    _ = max ℵ₀ (topologicalWeight (∀ i, S i)) := Cardinal.mul_eq_self (le_max_left _ _)

private lemma secondCountableTopology_of_compactSpace_isFiniteDimRealLieGroup
    {S : Type u} [Group S] [TopologicalSpace S] [CompactSpace S]
    (hS : IsFiniteDimRealLieGroup S) : SecondCountableTopology S := by
  obtain ⟨_, d, cs, _⟩ := hS
  let _ := cs
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) S

/-- **Compact density–weight inequality (Stage 2: semisimple connected compact groups)**:
for every semisimple connected compact group $G$ and every infinite cardinal
$\kappa \ge \aleph_0$ satisfying $w(G) \le 2^\kappa$, one has $d(G) \le \kappa$. -/
@[megatheorem_corollary]
theorem topologicalDensity_le_of_semisimpleConnectedCompact (G : Type u) [Group G]
    [TopologicalSpace G] (hG : IsSemisimpleConnectedCompact G) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hw : topologicalWeight G ≤ 2 ^ κ) :
    topologicalDensity G ≤ κ := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : CompactSpace G := hG.compactSpace
  have _ : T2Space G := hG.t2Space
  have _ : ConnectedSpace G := hG.connectedSpace
  have hZ_td : TotallyDisconnectedSpace (Subgroup.center G) := hG.totallyDisconnectedSpace_center
  obtain ⟨I, S, _, _, _, _, _, hS_simple, hS_lie, _, ⟨e⟩⟩ :=
    hG.exists_quotient_center_pi_simple_lie
  have hS_t1 : ∀ i : I, T1Space (S i) := fun i ↦ (hS_lie i).t2Space.t1Space
  have hS_nontriv : ∀ i : I, Nontrivial (S i) := fun i ↦ (hS_simple i).toNontrivial
  have hZ_w : topologicalWeight (Subgroup.center G) ≤ 2 ^ κ :=
    (topologicalWeight_le_of_isEmbedding IsEmbedding.subtypeVal).trans hw
  have hZ_d : topologicalDensity (Subgroup.center G) ≤ κ :=
    topologicalDensity_le_of_profinite hκ hZ_w
  have hP_w : topologicalWeight (∀ i, S i) ≤ 2 ^ κ := by
    rw [← e.toHomeomorph.topologicalWeight_eq]
    exact (topologicalWeight_quotient_le G (Subgroup.center G)).trans hw
  have hI_le : #I ≤ 2 ^ κ :=
    (card_index_le_max_aleph0_topologicalWeight_of_pi S).trans
      (max_le ((Cardinal.cantor κ).le.trans' hκ) hP_w)
  have hS_d : ∀ i : I, topologicalDensity (S i) ≤ κ := fun i ↦ by
    have _ : SecondCountableTopology (S i) :=
      secondCountableTopology_of_compactSpace_isFiniteDimRealLieGroup (hS_lie i)
    exact (topologicalDensity_le_piWeight (S i)).trans
      ((piWeight_le_topologicalWeight (S i)).trans
        ((secondCountableTopology_iff_topologicalWeight_le_aleph0.mp inferInstance).trans hκ))
  have hP_d : topologicalDensity (∀ i, S i) ≤ κ :=
    topologicalDensity_pi_le_of_card_le_two_pow hκ hI_le hS_d
  have hQ_d : topologicalDensity (G ⧸ Subgroup.center G) ≤ κ := by
    rwa [e.toHomeomorph.topologicalDensity_eq]
  exact topologicalDensity_le_of_quotient (Subgroup.center G) hκ hZ_d hQ_d

/-- **Compact density–weight inequality (Stage 3: connected compact Hausdorff groups)**:
for every compact Hausdorff connected topological group $G$ and every infinite cardinal
$\kappa \ge \aleph_0$ satisfying $w(G) \le 2^\kappa$, one has $d(G) \le \kappa$. -/
@[megatheorem_corollary]
theorem topologicalDensity_le_of_compact_connected (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hw : topologicalWeight G ≤ 2 ^ κ) :
    topologicalDensity G ≤ κ := by
  let Z₀ := Subgroup.centerConnectedComponent G
  let G' := commutator G
  have hG'_cl : IsClosed (G' : Set G) := isClosed_commutator_of_connected_compact G
  have hG'_semi : IsSemisimpleConnectedCompact G' := isSemisimpleConnectedCompact_commutator G
  have hsup : Z₀ ⊔ G' = ⊤ := centerConnectedComponent_sup_commutator G
  have _ : CompactSpace Z₀ :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_centerConnectedComponent G).isCompact
  have _ : CompactSpace G' := isCompact_iff_compactSpace.mp hG'_cl.isCompact
  have _ : ConnectedSpace Z₀ := inferInstance
  have hZ₀_comm : IsMulCommutative Z₀ := inferInstance
  let cZ₀ : CommGroup Z₀ :=
    { (inferInstance : Group Z₀) with
      mul_comm := hZ₀_comm.is_comm.comm }
  have hZ₀_tg : @IsTopologicalGroup Z₀ _ cZ₀.toGroup := inferInstance
  have hZ₀_w : topologicalWeight Z₀ ≤ 2 ^ κ :=
    (topologicalWeight_le_of_isEmbedding IsEmbedding.subtypeVal).trans hw
  have hG'_w : topologicalWeight G' ≤ 2 ^ κ :=
    (topologicalWeight_le_of_isEmbedding IsEmbedding.subtypeVal).trans hw
  have hZ₀_d : topologicalDensity Z₀ ≤ κ :=
    @topologicalDensity_le_of_compact_abelian_connected Z₀ cZ₀ inferInstance hZ₀_tg
      inferInstance inferInstance inferInstance κ hκ hZ₀_w
  have hG'_d : topologicalDensity G' ≤ κ :=
    topologicalDensity_le_of_semisimpleConnectedCompact G' hG'_semi hκ hG'_w
  let mulMap : Z₀ × G' → G := fun p ↦ (p.1 : G) * (p.2 : G)
  have hmul_cont : Continuous mulMap :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hmul_surj : Function.Surjective mulMap := fun g ↦ by
    obtain ⟨z, hz, c, hc, rfl⟩ := Subgroup.exists_mul_eq_of_normal_of_sup_eq_top hsup g
    exact ⟨(⟨z, hz⟩, ⟨c, hc⟩), rfl⟩
  have hprod_d : topologicalDensity (Z₀ × G') ≤ κ := by
    obtain ⟨D₁, hD₁_dense, hD₁_card⟩ := exists_dense_card_eq_topologicalDensity Z₀
    obtain ⟨D₂, hD₂_dense, hD₂_card⟩ := exists_dense_card_eq_topologicalDensity G'
    have hD_dense : Dense (D₁ ×ˢ D₂) := hD₁_dense.prod hD₂_dense
    calc
      topologicalDensity (Z₀ × G') ≤ #(D₁ ×ˢ D₂) := topologicalDensity_le_card_of_dense hD_dense
      _ = #D₁ * #D₂ := by
        rw [Cardinal.mk_congr (Equiv.Set.prod D₁ D₂), Cardinal.mk_prod, Cardinal.lift_id,
          Cardinal.lift_id]
      _ = topologicalDensity Z₀ * topologicalDensity G' := by rw [hD₁_card, hD₂_card]
      _ ≤ κ * κ := mul_le_mul' hZ₀_d hG'_d
      _ = κ := Cardinal.mul_eq_self hκ
  exact (topologicalDensity_le_of_continuous_surjective hmul_cont hmul_surj).trans hprod_d

/-- **Compact density–weight inequality (Stage 4: arbitrary compact Hausdorff groups)**:
for every compact Hausdorff topological group $G$ and every infinite cardinal
$\kappa \ge \aleph_0$ satisfying $w(G) \le 2^\kappa$, one has $d(G) \le \kappa$. -/
@[megatheorem_corollary]
theorem topologicalDensity_le_of_compact (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hw : topologicalWeight G ≤ 2 ^ κ) :
    topologicalDensity G ≤ κ := by
  let G₀ := Subgroup.connectedComponentOfOne G
  have hG₀_cl : IsClosed (G₀ : Set G) := Subgroup.isClosed_connectedComponentOfOne
  have _ : CompactSpace G₀ := isCompact_iff_compactSpace.mp hG₀_cl.isCompact
  have _ : ConnectedSpace G₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have _ : TotallyDisconnectedSpace (G ⧸ G₀) := inferInstance
  have hG₀_w : topologicalWeight G₀ ≤ 2 ^ κ :=
    (topologicalWeight_le_of_isEmbedding IsEmbedding.subtypeVal).trans hw
  have hQ_w : topologicalWeight (G ⧸ G₀) ≤ 2 ^ κ :=
    (topologicalWeight_quotient_le G G₀).trans hw
  have hG₀_d : topologicalDensity G₀ ≤ κ :=
    topologicalDensity_le_of_compact_connected G₀ hκ hG₀_w
  have hQ_d : topologicalDensity (G ⧸ G₀) ≤ κ :=
    topologicalDensity_le_of_profinite hκ hQ_w
  exact topologicalDensity_le_of_quotient G₀ hκ hG₀_d hQ_d

end Stages234

/-! ### 3. Comfort–Itzkowitz Density Monotonicity for Closed Subgroups -/

section ComfortItzkowitz

universe u

@[megatheorem_corollary]
private lemma topologicalDensity_le_of_isClosed_subgroup_of_aleph0_le {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (N : Subgroup G) (hN_cl : IsClosed (N : Set G)) (hinf : ℵ₀ ≤ topologicalDensity G) :
    topologicalDensity N ≤ topologicalDensity G := by
  classical
  let κ : Cardinal.{u} := topologicalDensity G
  obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity G
  obtain ⟨U₀, _, hU₀_sc⟩ := (isSigmaCompact_empty (X := G)).exists_openSubgroup
  have _ : SigmaCompactSpace U₀ := isSigmaCompact_iff_sigmaCompactSpace.mp hU₀_sc
  have _ : LocallyCompactSpace U₀ := U₀.isOpen.locallyCompactSpace
  have hU₀_d : topologicalDensity U₀ ≤ κ := by
    have hD_inter : Dense {d : U₀ | (d.1 : G) ∈ D} := by
      rw [dense_iff_inter_open]
      intro W hW ⟨u, huW⟩
      obtain ⟨O, hO_open, rfl⟩ := isOpen_induced_iff.mp hW
      have hOU_open : IsOpen (O ∩ (U₀ : Set G)) := hO_open.inter U₀.isOpen
      have hOU_ne : (O ∩ (U₀ : Set G)).Nonempty := ⟨u.1, huW, u.2⟩
      obtain ⟨d, ⟨hdO, hdU⟩, hdD⟩ := hD_dense.inter_open_nonempty _ hOU_open hOU_ne
      exact ⟨⟨d, hdU⟩, hdO, hdD⟩
    have hinj :
        Function.Injective (fun d : {d : U₀ | (d.1 : G) ∈ D} ↦ (⟨d.1.1, d.2⟩ : ↥D)) := by
      intro a b h
      ext
      exact congrArg (Subtype.val : D → G) h
    exact (topologicalDensity_le_card_of_dense hD_inter).trans
      ((Cardinal.mk_le_of_injective hinj).trans hD_card.le)
  have hU₀_w : topologicalWeight U₀ ≤ 2 ^ κ :=
    (topologicalWeight_le_two_pow_topologicalDensity U₀).trans
      (Cardinal.power_le_power_left two_ne_zero hU₀_d)
  obtain ⟨K, hK_comp, hK_norm, -, -, -, hQ_sc, hQ_lc, -, hQ_t2⟩ :=
    exists_compact_normal_subgroup_subset_metrizable_quotient
      (Filter.univ_mem : (Set.univ : Set U₀) ∈ 𝓝 1)
  let N₀ : Subgroup U₀ := N.subgroupOf U₀.toSubgroup
  have hN₀_cl : IsClosed (N₀ : Set U₀) := hN_cl.preimage continuous_subtype_val
  have hK_isComp : IsCompact (K : Set U₀) := isCompact_iff_compactSpace.mpr hK_comp
  have hK_cl : IsClosed (K : Set U₀) := hK_isComp.isClosed
  have hNK_cl : IsClosed ((N₀ ⊓ K : Subgroup U₀) : Set U₀) := hN₀_cl.inter hK_cl
  have _ : CompactSpace ↥(N₀ ⊓ K) := by
    have hsub : ((N₀ ⊓ K : Subgroup U₀) : Set U₀) ⊆ K := fun _ h ↦ h.2
    exact isCompact_iff_compactSpace.mp (hK_isComp.of_isClosed_subset hNK_cl hsub)
  have hNK_w : topologicalWeight ↥(N₀ ⊓ K) ≤ 2 ^ κ :=
    (topologicalWeight_le_of_isEmbedding IsEmbedding.subtypeVal).trans hU₀_w
  have hNK_d : topologicalDensity ↥(N₀ ⊓ K) ≤ κ :=
    topologicalDensity_le_of_compact _ hinf hNK_w
  let π : U₀ →* U₀ ⧸ K := QuotientGroup.mk' K
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have hQ_cl : IsClosed ((N₀.map π : Subgroup (U₀ ⧸ K)) : Set (U₀ ⧸ K)) := by
    change IsClosed (π '' (N₀ : Set U₀))
    rw [← (QuotientGroup.isQuotientMap_mk K).isClosed_preimage]
    have hpre : (QuotientGroup.mk : U₀ → U₀ ⧸ K) ⁻¹' (π '' (N₀ : Set U₀)) =
        (N₀ : Set U₀) * (K : Set U₀) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, Set.mem_mul]
      constructor
      · rintro ⟨n, hn, hqn⟩
        have hk : n⁻¹ * u ∈ K := QuotientGroup.eq.mp hqn
        exact ⟨n, hn, n⁻¹ * u, hk, mul_inv_cancel_left n u⟩
      · rintro ⟨n, hn, k, hk, rfl⟩
        refine ⟨n, hn, QuotientGroup.eq.mpr ?_⟩
        simpa using K.inv_mem hk
    rw [hpre, ← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    have hdisj : Disjoint (({z} : Set U₀) ×ˢ (K : Set U₀))
        ((fun p : U₀ × U₀ ↦ p.1 * p.2⁻¹) ⁻¹' (N₀ : Set U₀)) := by
      rw [Set.disjoint_left]
      rintro ⟨u, k⟩ ⟨rfl, hk⟩ hnk
      exact hz ⟨u * k⁻¹, hnk, k, hk, inv_mul_cancel_right u k⟩
    have hclosed : IsClosed ((fun p : U₀ × U₀ ↦ p.1 * p.2⁻¹) ⁻¹' (N₀ : Set U₀)) :=
      hN₀_cl.preimage (continuous_fst.mul continuous_snd.inv)
    obtain ⟨W, V, hW_open, -, hzW, hKV, hsub⟩ :=
      generalized_tube_lemma isCompact_singleton hK_isComp hclosed.isOpen_compl
        (Set.subset_compl_iff_disjoint_right.mpr hdisj)
    refine ⟨W, fun w hw ⟨n, hn, k', hk', heq⟩ ↦ hsub (Set.mk_mem_prod hw (hKV hk')) ?_,
      hW_open, hzW rfl⟩
    have hnk : w * k'⁻¹ = n := by rw [← heq]; group
    change w * k'⁻¹ ∈ (N₀ : Set U₀)
    rwa [hnk]
  have _ : LocallyCompactSpace ↥(N₀.map π) := hQ_cl.locallyCompactSpace
  have _ : BaireSpace ↥(N₀.map π) := BaireSpace.of_t2Space_locallyCompactSpace
  have _ : SigmaCompactSpace N₀ := hN₀_cl.sigmaCompactSpace
  have _ : SecondCountableTopology ↥(N₀.map π) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  let qBar : N₀ →* ↥(N₀.map π) :=
    { toFun := fun n ↦ ⟨π n.1, Subgroup.mem_map_of_mem π n.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b ↦ Subtype.ext (map_mul π a.1 b.1) }
  have hqBar_cont : Continuous qBar := (hπ_cont.comp continuous_subtype_val).subtype_mk _
  have hqBar_surj : Function.Surjective qBar := by
    rintro ⟨_, n, hn, rfl⟩
    exact ⟨⟨n, hn⟩, rfl⟩
  have hqBar_open : IsOpenMap qBar := MonoidHom.isOpenMap_of_sigmaCompact qBar hqBar_surj hqBar_cont
  have hqBar_ker_mem : ∀ n : N₀, n ∈ qBar.ker ↔ n.1 ∈ N₀ ⊓ K := fun n ↦ by
    simp only [MonoidHom.mem_ker, Subgroup.mem_inf, Subtype.ext_iff, OneMemClass.coe_one]
    change π n.1 = 1 ↔ n.1 ∈ N₀ ∧ n.1 ∈ K
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨fun hnK ↦ ⟨n.2, hnK⟩, fun h ↦ h.2⟩
  have hker_eq : ↥qBar.ker ≃ₜ ↥(N₀ ⊓ K) :=
    { toFun := fun x ↦ ⟨x.1.1, (hqBar_ker_mem x.1).mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, (hqBar_ker_mem ⟨y.1, y.2.1⟩).mpr y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hqBar_ker_d : topologicalDensity qBar.ker ≤ κ := by
    rw [hker_eq.topologicalDensity_eq]
    exact hNK_d
  have hQ_sub_w : topologicalWeight ↥(N₀.map π) ≤ ℵ₀ :=
    secondCountableTopology_iff_topologicalWeight_le_aleph0.mp inferInstance
  have hQ_sub_d : topologicalDensity ↥(N₀.map π) ≤ κ :=
    (topologicalDensity_le_piWeight _).trans
      ((piWeight_le_topologicalWeight _).trans (hQ_sub_w.trans hinf))
  have hN₀_d : topologicalDensity N₀ ≤ κ :=
    (topologicalDensity_le_ker_mul_of_isOpenMap_surjective hqBar_cont hqBar_open hqBar_surj).trans
      ((mul_le_mul' hqBar_ker_d hQ_sub_d).trans_eq (Cardinal.mul_eq_self hinf))
  obtain ⟨S₀, hS₀_dense, hS₀_card⟩ := exists_dense_card_eq_topologicalDensity N₀
  let D' : Set ↥D := {d : ↥D | ((d.1 : G) • (U₀ : Set G) ∩ (N : Set G)).Nonempty}
  have hex_n : ∀ d : D', ∃ n : N, (n.1 : G) ∈ (d.1.1 : G) • (U₀ : Set G) := fun d ↦ by
    obtain ⟨y, hyu, hyN⟩ := d.2
    exact ⟨⟨y, hyN⟩, hyu⟩
  choose nOf hnOf using hex_n
  let S : Set N := {y : N | ∃ (d : D') (s : ↥S₀), y = nOf d * ⟨s.1.1.1, s.1.2⟩}
  have hS_dense : Dense S := by
    rw [dense_iff_inter_open]
    intro W hW ⟨x, hxW⟩
    obtain ⟨O, hO_open, rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨d₀, ⟨hd₀_coset, hd₀O⟩, hd₀D⟩ :=
      hD_dense.inter_open_nonempty ((x.1 • (U₀ : Set G)) ∩ O)
        ((U₀.isOpen.smul x.1).inter hO_open) ⟨x.1, ⟨1, U₀.one_mem, mul_one _⟩, hxW⟩
    have hd₀U : (d₀ • (U₀ : Set G) ∩ (N : Set G)).Nonempty := by
      obtain ⟨u, hu, rfl⟩ := hd₀_coset
      exact ⟨x.1, ⟨u⁻¹, U₀.inv_mem hu, by simp [mul_assoc]⟩, x.2⟩
    let d : D' := ⟨⟨d₀, hd₀D⟩, hd₀U⟩
    have hn_inv : (nOf d).1⁻¹ * x.1 ∈ U₀ := by
      obtain ⟨u₁, hu₁, hu₁_eq⟩ := hnOf d
      obtain ⟨u₂, hu₂, hu₂_eq⟩ := hd₀_coset
      have h1 : (nOf d).1 = d₀ * u₁ := hu₁_eq.symm
      have h2 : d₀ = x.1 * u₂ := hu₂_eq.symm
      have heq : (nOf d).1⁻¹ * x.1 = u₁⁻¹ * u₂⁻¹ := by
        rw [h1, h2]
        group
      exact heq ▸ U₀.mul_mem (U₀.inv_mem hu₁) (U₀.inv_mem hu₂)
    let x₀ : N₀ := ⟨⟨(nOf d).1⁻¹ * x.1, hn_inv⟩, N.mul_mem (N.inv_mem (nOf d).2) x.2⟩
    let W₀ : Set N₀ := (fun s : N₀ ↦ (nOf d).1 * (s.1 : G)) ⁻¹' O
    have hW₀_open : IsOpen W₀ :=
      hO_open.preimage (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val))
    have hx₀W₀ : x₀ ∈ W₀ := by
      change (nOf d).1 * ((nOf d).1⁻¹ * x.1) ∈ O
      simpa using hxW
    obtain ⟨s, hsW₀, hsS₀⟩ := hS₀_dense.inter_open_nonempty W₀ hW₀_open ⟨x₀, hx₀W₀⟩
    exact ⟨nOf d * ⟨s.1.1, s.2⟩, hsW₀, d, ⟨s, hsS₀⟩, rfl⟩
  have hS_card : #S ≤ κ := by
    let ψ : D' × ↥S₀ → S := fun p ↦ ⟨nOf p.1 * ⟨p.2.1.1.1, p.2.1.2⟩, p.1, p.2, rfl⟩
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨_, d, s, rfl⟩
      exact ⟨(d, s), rfl⟩
    calc
      #S ≤ #(D' × ↥S₀) := Cardinal.mk_le_of_surjective hψ_surj
      _ = #D' * #↥S₀ := by simp only [Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ #↥D * #↥S₀ :=
        mul_le_mul' (Cardinal.mk_le_of_injective (f := Subtype.val) Subtype.val_injective) le_rfl
      _ = topologicalDensity G * topologicalDensity N₀ := by rw [hD_card, hS₀_card]
      _ ≤ κ * κ := mul_le_mul' le_rfl hN₀_d
      _ = κ := Cardinal.mul_eq_self hinf
  exact (topologicalDensity_le_card_of_dense hS_dense).trans hS_card

/-- **Comfort–Itzkowitz density theorem** (Comfort–Itzkowitz, 1977): for every locally compact
Hausdorff topological group $G$ and every closed subgroup $N \le G$, the subspace density satisfies
$d(N) \le d(G)$. -/
@[megatheorem_corollary]
theorem topologicalDensity_le_of_isClosed_subgroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (N : Subgroup G)
    (hN_cl : IsClosed (N : Set G)) :
    topologicalDensity N ≤ topologicalDensity G := by
  by_cases hinf : ℵ₀ ≤ topologicalDensity G
  · exact topologicalDensity_le_of_isClosed_subgroup_of_aleph0_le N hN_cl hinf
  · have hlt : topologicalDensity G < ℵ₀ := not_le.mp hinf
    obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity G
    have hD_fin : Finite D := Cardinal.lt_aleph0_iff_finite.mp (hD_card ▸ hlt)
    have hD_set_fin : D.Finite := Set.finite_coe_iff.mp hD_fin
    have hD_closed : IsClosed D := hD_set_fin.isClosed
    have hD_univ : D = Set.univ := by rw [← hD_closed.closure_eq, hD_dense.closure_eq]
    have hG_fin : Finite G := Set.finite_univ_iff.mp (hD_univ ▸ hD_set_fin)
    have _ : Finite N := inferInstance
    have hinj : Function.Injective (Subtype.val : N → G) := Subtype.val_injective
    have hle : #N ≤ #G := Cardinal.mk_le_of_injective hinj
    have _ : DiscreteTopology G := inferInstance
    have hG_d : topologicalDensity G = #G := by
      refine le_antisymm (topologicalDensity_le_mk G) ?_
      rw [← hD_card, hD_univ]
      simp
    exact (topologicalDensity_le_mk N).trans (hle.trans_eq hG_d.symm)

/-- Corollary of the Comfort–Itzkowitz density theorem: every closed subgroup of a separable
locally compact Hausdorff topological group is separable. -/
@[megatheorem_corollary]
theorem separableSpace_of_isClosed_subgroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SeparableSpace G]
    (N : Subgroup G) (hN_cl : IsClosed (N : Set G)) :
    SeparableSpace N := by
  have hd : topologicalDensity G ≤ ℵ₀ := by
    obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense G
    exact (topologicalDensity_le_card_of_dense hD_dense).trans
      (Cardinal.mk_le_aleph0_iff.mpr hD_cnt)
  have hNd : topologicalDensity N ≤ ℵ₀ :=
    (topologicalDensity_le_of_isClosed_subgroup N hN_cl).trans hd
  obtain ⟨S, hS_dense, hS_card⟩ := exists_dense_card_eq_topologicalDensity N
  exact ⟨⟨S, Cardinal.le_aleph0_iff_set_countable.mp (hS_card.trans_le hNd), hS_dense⟩⟩

end ComfortItzkowitz

/-! ### 4. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Positive witness: `CantorGroup` has topological density $\aleph_0$ (proved under standard Lean
axioms via the profinite density–weight inequality). -/
theorem topologicalDensity_cantorGroup :
    topologicalDensity CantorGroup = ℵ₀ := by
  refine le_antisymm ?_ ?_
  · have hsc : SecondCountableTopology CantorGroup := inferInstance
    have hw : topologicalWeight CantorGroup ≤ 2 ^ (ℵ₀ : Cardinal.{0}) :=
      (secondCountableTopology_iff_topologicalWeight_le_aleph0.mp hsc).trans
        (Cardinal.cantor ℵ₀).le
    exact topologicalDensity_le_of_profinite le_rfl hw
  · obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity CantorGroup
    rw [← hD_card]
    by_contra! hlt
    have hD_fin : D.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hlt)
    have hD_univ : D = Set.univ := by rw [← hD_fin.isClosed.closure_eq, hD_dense.closure_eq]
    have hfin : Finite CantorGroup := Set.finite_univ_iff.mp (hD_univ ▸ hD_fin)
    have : Infinite CantorGroup := by
      refine Infinite.of_injective
        (fun n : ℕ ↦ Function.update (1 : CantorGroup) n ⟨-1, Or.inr rfl⟩)
        fun m n hmn ↦ ?_
      by_contra hne
      have hval := congrArg (fun f : CantorGroup ↦ (f m : Circle)) hmn
      have hupd : (Function.update (1 : CantorGroup) m ⟨-1, Or.inr rfl⟩ m : Circle) =
          (Function.update (1 : CantorGroup) n ⟨-1, Or.inr rfl⟩ m : Circle) := hval
      rw [Function.update_self, Function.update_of_ne hne] at hupd
      have h1 : (-1 : ℂ) = 1 := congrArg (Subtype.val : Circle → ℂ) hupd
      norm_num at h1
    exact not_finite CantorGroup

/-- Positive witness: every subgroup of the separable metrizable locally compact Hausdorff group
`Multiplicative ℝ × Circle × CantorGroup` is separable (under standard Lean axioms). -/
theorem separableSpace_subgroup_real_circle_cantor
    (N : Subgroup (Multiplicative ℝ × Circle × CantorGroup)) :
    SeparableSpace N := by
  have _ : SecondCountableTopology N := IsEmbedding.subtypeVal.secondCountableTopology
  exact inferInstance

/-- **Sharpness of subgroup structure in Comfort–Itzkowitz**: there exists a separable compact
Hausdorff space $X$ (`Ultrafilter ℕ`, i.e. $\beta\mathbb{N}$) and a closed subspace
$R \subseteq X$ (the Stone–Čech remainder $\beta\mathbb{N} \setminus \mathbb{N}$) that is **not**
separable (`ℵ₀ < topologicalDensity R`). -/
theorem exists_compact_t2_separable_closed_not_separable :
    ∃ (X : Type) (_ : TopologicalSpace X),
      CompactSpace X ∧ T2Space X ∧ SeparableSpace X ∧
      ∃ (R : Set X), IsClosed R ∧ ℵ₀ < topologicalDensity R := by
  let R : Set (Ultrafilter ℕ) := (Set.range (pure : ℕ → Ultrafilter ℕ))ᶜ
  have hisOpen_pure : ∀ n : ℕ, IsOpen ({pure n} : Set (Ultrafilter ℕ)) := fun n ↦ by
    have heq : ({pure n} : Set (Ultrafilter ℕ)) = {u : Ultrafilter ℕ | {n} ∈ u} := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr h)⟩
    rw [heq]
    exact ultrafilter_isOpen_basic {n}
  have hR_cl : IsClosed R :=
    isClosed_compl_iff.mpr (by
      rw [← Set.iUnion_of_singleton_coe (Set.range (pure : ℕ → Ultrafilter ℕ))]
      exact isOpen_iUnion fun ⟨_, n, rfl⟩ ↦ hisOpen_pure n)
  have hX_sep : SeparableSpace (Ultrafilter ℕ) :=
    ⟨⟨Set.range (pure : ℕ → Ultrafilter ℕ), Set.countable_range _, denseRange_pure⟩⟩
  refine ⟨Ultrafilter ℕ, inferInstance, inferInstance, inferInstance, hX_sep, R, hR_cl, ?_⟩
  let prefixCode : (ℕ → Bool) → ℕ → ℕ :=
    fun f n ↦ Encodable.encode (List.ofFn fun k : Fin n ↦ f k)
  let B : (ℕ → Bool) → Set ℕ := fun f ↦ Set.range (prefixCode f)
  have hprefix_inj : ∀ f : ℕ → Bool, Function.Injective (prefixCode f) := fun f m n hmn ↦ by
    have heq : (List.ofFn fun k : Fin m ↦ f k) = List.ofFn fun k : Fin n ↦ f k :=
      Encodable.encode_injective hmn
    have hlen := congrArg List.length heq
    simpa only [List.length_ofFn] using hlen
  have hB_inf : ∀ f : ℕ → Bool, (B f).Infinite := fun f ↦
    Set.infinite_range_of_injective (hprefix_inj f)
  have hB_disj : ∀ {f g : ℕ → Bool}, f ≠ g → (B f ∩ B g).Finite := by
    intro f g hne
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    refine (Finset.image (prefixCode f) (Finset.range (m + 1))).finite_toSet.subset ?_
    rintro x ⟨⟨n, rfl⟩, ⟨n', hn'⟩⟩
    have hlist : (List.ofFn fun k : Fin n' ↦ g k) = List.ofFn fun k : Fin n ↦ f k :=
      Encodable.encode_injective hn'
    have hlen : n' = n := by simpa only [List.length_ofFn] using congrArg List.length hlist
    rw [hlen] at hlist
    refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, rfl⟩
    by_contra! hge
    have hm_lt : m < n := by omega
    have hget := congrArg (fun l : List Bool ↦ l[m]?) hlist
    simp only [List.getElem?_ofFn] at hget
    split_ifs at hget
    exact hm (Option.some.inj hget).symm
  let Uopen : (ℕ → Bool) → Set R := fun f ↦
    (Subtype.val : R → Ultrafilter ℕ) ⁻¹' {u : Ultrafilter ℕ | B f ∈ u}
  have hU_open : ∀ f, IsOpen (Uopen f) := fun f ↦
    (ultrafilter_isOpen_basic (B f)).preimage continuous_subtype_val
  have hU_ne : ∀ f, (Uopen f).Nonempty := fun f ↦ by
    have hneBot : (Filter.cofinite ⊓ Filter.principal (B f)).NeBot :=
      Filter.cofinite_inf_principal_neBot_iff.mpr (hB_inf f)
    obtain ⟨u, hu_co⟩ :=
      Filter.exists_ultrafilter_le (Filter.cofinite ⊓ Filter.principal (B f))
    refine ⟨⟨u, ?_⟩, hu_co (Filter.mem_inf_of_right (Filter.mem_principal_self _))⟩
    rintro ⟨n, rfl⟩
    have hco : ({n}ᶜ : Set ℕ) ∈ (pure n : Ultrafilter ℕ) :=
      hu_co (Filter.mem_inf_of_left (Filter.mem_cofinite.mpr (by simp)))
    exact hco rfl
  have hU_disj : Pairwise (Function.onFun Disjoint Uopen) := by
    intro f g hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨u, huR⟩ huf hug
    have hinter : B f ∩ B g ∈ u := Filter.inter_mem huf hug
    have hfin := hB_disj hne
    obtain ⟨n, hn⟩ : ∃ n, {n} ∈ u := by
      by_contra! hall
      have hcompl : ∀ n ∈ B f ∩ B g, ({n}ᶜ : Set ℕ) ∈ u := fun n _ ↦
        Ultrafilter.compl_mem_iff_notMem.mpr (hall n)
      have hbi : (⋂ n ∈ B f ∩ B g, ({n}ᶜ : Set ℕ)) ∈ u :=
        (Filter.biInter_mem hfin).mpr hcompl
      have hempty : (B f ∩ B g) ∩ (⋂ n ∈ B f ∩ B g, ({n}ᶜ : Set ℕ)) = ∅ := by
        ext n
        simp
      have : (∅ : Set ℕ) ∈ u := hempty ▸ Filter.inter_mem hinter hbi
      exact Ultrafilter.empty_notMem this
    have hu_pure : u = pure n := Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr hn)
    exact huR ⟨n, hu_pure.symm⟩
  by_contra! hle
  obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity R
  have hD_cnt : D.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hD_card.trans_le hle)
  have hchoice : ∀ f : ℕ → Bool, ∃ d : D, (d.1 : R) ∈ Uopen f := fun f ↦ by
    obtain ⟨x, hxU, hxD⟩ := hD_dense.inter_open_nonempty (Uopen f) (hU_open f) (hU_ne f)
    exact ⟨⟨x, hxD⟩, hxU⟩
  choose φ hφ using hchoice
  have hφ_inj : Function.Injective φ := fun f g hfg ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hU_disj hne) (hφ f) (hfg ▸ hφ g)
  have hle_cnt : #(ℕ → Bool) ≤ ℵ₀ :=
    (Cardinal.mk_le_of_injective hφ_inj).trans (Cardinal.mk_le_aleph0_iff.mpr hD_cnt)
  have hcantor : (ℵ₀ : Cardinal.{0}) < #(ℕ → Bool) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero, Cardinal.lift_id]
    exact Cardinal.cantor ℵ₀
  exact not_lt_of_ge hle_cnt hcantor

end Witnesses

end TopologicalGroup
