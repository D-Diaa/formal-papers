/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Hyperspace.Chabauty
public import TauCeti.GroupTheory.LimitGroup.MarkedGroup

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Chabauty Space of Subgroups of Discrete Groups

This module develops the Chabauty space `PaperLib.Subgroup.ChabautySpace G` of all subgroups of a
discrete group `G` under standard Lean axioms, equipped with the compact, Hausdorff, totally
disconnected (and second-countable metrizable for countable `G`) topology induced by the Boolean
indicator embedding `PaperLib.Subgroup.chabautyIndicator : ChabautySpace G → (G → Bool)`:

1. **Topological carrier and Boolean cylinder basis**:
   `PaperLib.Subgroup.chabautyIndicator` is a closed topological embedding into the Cantor space
   `G → Bool`, characterizing convergence via eventual pointwise membership
   (`PaperLib.Subgroup.tendsto_chabautySpace_iff`), and the Boolean cylinders
   `PaperLib.Subgroup.chabautyCylinder I J` form a clopen topological basis
   (`PaperLib.Subgroup.isClopen_chabautyCylinder`,
   `PaperLib.Subgroup.isTopologicalBasis_chabautyCylinder`).
2. **Conjugation action and hyperspace comparison**:
   conjugation `(g, H) ↦ g • H` yields a continuous `MulAction G (ChabautySpace G)` for discrete
   `G`, and `PaperLib.Subgroup.ChabautySpace.homeomorphChabautySubgroupsDiscrete` identifies
   `ChabautySpace G` with `TopologicalGroup.ChabautySubgroups G` for the discrete topology on `G`.
3. **Closed loci, finite generation, and marked groups**:
   both the normal-subgroup locus (`PaperLib.Subgroup.isClosed_normalChabautyLocus`) and the
   abelian-subgroup locus (`PaperLib.Subgroup.isClosed_commutativeChabautyLocus`) are closed;
   `TauCeti.LimitGroup.MarkedGroup n` is homeomorphic onto the normal locus in
   `ChabautySpace (FreeGroup (Fin n))`
   (`PaperLib.Subgroup.markedGroupHomeomorphNormalChabautyLocus`); a subgroup `H ≤ G` is finitely
   generated iff its upper cone `{K | H ≤ K.toSubgroup}` is open
   (`PaperLib.Subgroup.fg_iff_isOpen_upperCone_chabautySpace`); and the factorial subgroups
   `PaperLib.Subgroup.factorialIntSubgroup k` converge to `⟨⊥⟩` in
   `ChabautySpace (Multiplicative ℤ)`, showing `{⟨⊥⟩}` is not isolated.

## Main definitions

* `PaperLib.Subgroup.ChabautySpace`: bundled space of subgroups of a group `G`, carrying the
  Chabauty topology.
* `PaperLib.Subgroup.chabautyIndicator`: canonical indicator map `ChabautySpace G → (G → Bool)`.
* `PaperLib.Subgroup.chabautyCylinder`: Boolean cylinder `{H | I ⊆ H ∧ Disjoint H J}` for finite
  `I, J : Finset G`.
* `PaperLib.Subgroup.instMulActionChabautySpace`,
  `PaperLib.Subgroup.instContinuousSMulChabautySpace`: continuous conjugation action of discrete
  `G` on `ChabautySpace G`.
* `PaperLib.Subgroup.ChabautySpace.homeomorphChabautySubgroupsDiscrete`: canonical homeomorphism
  between `ChabautySpace G` and discrete-topology `TopologicalGroup.ChabautySubgroups G`.
* `PaperLib.Subgroup.factorialIntSubgroup`: factorial subgroup `(k + 1)! • ℤ` in
  `ChabautySpace (Multiplicative ℤ)`.
* `PaperLib.Subgroup.markedGroupHomeomorphNormalChabautyLocus`: homeomorphism from
  `TauCeti.LimitGroup.MarkedGroup n` onto the normal locus in
  `ChabautySpace (FreeGroup (Fin n))`.

## Main results

* `PaperLib.Subgroup.isClosedEmbedding_chabautyIndicator`,
  `PaperLib.Subgroup.tendsto_chabautySpace_iff`, `PaperLib.Subgroup.isClopen_chabautyCylinder`,
  `PaperLib.Subgroup.isTopologicalBasis_chabautyCylinder`: closed Boolean embedding, filter
  convergence, and clopen cylinder basis.
* `PaperLib.Subgroup.isClosed_normalChabautyLocus`,
  `PaperLib.Subgroup.isClosed_commutativeChabautyLocus`: closedness of the normal and abelian
  subgroup loci.
* `PaperLib.Subgroup.fg_iff_isOpen_upperCone_chabautySpace`: characterization of finite generation
  by openness of the upper cone in `ChabautySpace G`.
* `PaperLib.Subgroup.tendsto_factorialIntSubgroup_bot`,
  `PaperLib.Subgroup.not_isOpen_singleton_bot_chabautySpace_int`: convergence of factorial
  subgroups to `⟨⊥⟩` and non-isolation of `{⟨⊥⟩}` in `ChabautySpace (Multiplicative ℤ)`.

## References

* C. Chabauty, *Limite d'ensembles et géométrie des nombres*, *Bull. Soc. Math. France* **78**
  (1950), 143–151.
* C. Champetier and V. Guirardel, *Limit groups as limits of free groups*, *Israel J. Math.*
  **146** (2005), §2.1, Definition 2.1, and §2.3, Definition 2.4.
* [N. Bourbaki, *Elements of mathematics. General topology. Part 1*][bourbaki1966] (1966), Hermann,
  Paris; Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont., Ch. I, §§4, 9–10,
  MR205210.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (1977), Springer-Verlag, Ch. I (Free
  Groups and Presentations), ISBN 3-540-07642-5.
* [R. Engelking, *General topology*][engelking1989] (1989), Sigma Series in Pure Mathematics 6,
  viii+529, Chapters 2, 3, and 4, ISBN 3-88538-006-4, MR1039321.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–5, 12,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Chabauty space, subgroup topology, Boolean cylinder, marked groups, discrete groups
-/

public section

open Filter Function Set Topology
open scoped Pointwise

namespace PaperLib

namespace Subgroup

private lemma isClosed_boolCoord3 {G : Type*} (a b c : G) (P : Bool → Bool → Bool → Prop) :
    IsClosed {f : G → Bool | P (f a) (f b) (f c)} :=
  (isClosed_discrete {t : Bool × Bool × Bool | P t.1 t.2.1 t.2.2}).preimage
    (f := fun f : G → Bool ↦ (f a, f b, f c)) (by fun_prop)

section ChabautySpace

variable (G : Type*) [Group G]

/-- The **Chabauty space of subgroups** `PaperLib.Subgroup.ChabautySpace G` of a group `G`,
carrying the compact Hausdorff totally disconnected topology induced by the indicator embedding into
`G → Bool` (and homeomorphic to `TopologicalGroup.ChabautySubgroups G` under the discrete topology
on `G`). -/
@[ext]
structure ChabautySpace where
  /-- Underlying subgroup `H ≤ G`. -/
  toSubgroup : _root_.Subgroup G

variable {G}

/-- Membership coercion viewing a point of `ChabautySpace G` as a subset of `G`. -/
instance instSetLikeChabautySpace : SetLike (ChabautySpace G) G where
  coe H := H.toSubgroup
  coe_injective _ _ h := ChabautySpace.ext (SetLike.coe_injective h)

/-- `SubgroupClass` instance equipping `ChabautySpace G` with subgroup closure laws. -/
instance instSubgroupClassChabautySpace : SubgroupClass (ChabautySpace G) G where
  mul_mem {H _ _} := H.toSubgroup.mul_mem
  one_mem H := H.toSubgroup.one_mem
  inv_mem {H _} := H.toSubgroup.inv_mem

/-- Canonical default element `⟨⊥⟩` of `ChabautySpace G`. -/
instance instInhabitedChabautySpace : Inhabited (ChabautySpace G) := ⟨⟨⊥⟩⟩

/-- Recovering the underlying subgroup from `ChabautySpace.mk`. -/
@[simp]
theorem toSubgroup_mk (H : _root_.Subgroup G) : (⟨H⟩ : ChabautySpace G).toSubgroup = H :=
  rfl

/-- Definitional characterization of membership in `ChabautySpace G`. -/
@[simp, grind =]
lemma mem_chabautySpace_iff {H : ChabautySpace G} {g : G} : g ∈ H ↔ g ∈ H.toSubgroup :=
  Iff.rfl

/-- Underlying carrier set of `H.toSubgroup` agrees with `(H : Set G)`. -/
@[simp, grind =]
theorem coe_toSubgroup (H : ChabautySpace G) : (H.toSubgroup : Set G) = H :=
  rfl

/-- `ChabautySpace.toSubgroup` is injective. -/
theorem toSubgroup_injective : Injective (ChabautySpace.toSubgroup (G := G)) :=
  fun _ _ h ↦ ChabautySpace.ext h

/-- Canonical indicator embedding `ChabautySpace G → (G → Bool)` sending `H` to `1_H`. -/
noncomputable def chabautyIndicator (H : ChabautySpace G) (g : G) : Bool :=
  @decide (g ∈ H.toSubgroup) (Classical.propDecidable _)

/-- `chabautyIndicator` is injective: distinct points of `ChabautySpace G` have distinct
indicator functions. -/
theorem chabautyIndicator_injective : Injective (chabautyIndicator (G := G)) := by
  intro H₁ H₂ heq
  ext g
  have hg := congrFun heq g
  dsimp only [chabautyIndicator] at hg
  exact decide_eq_decide.mp hg

/-- Topology on `ChabautySpace G` induced by `chabautyIndicator` into `G → Bool`. -/
noncomputable instance instTopologicalSpaceChabautySpace : TopologicalSpace (ChabautySpace G) :=
  TopologicalSpace.induced chabautyIndicator inferInstance

/-- `chabautyIndicator` is topology-inducing by definition of the Chabauty topology. -/
theorem isInducing_chabautyIndicator : IsInducing (chabautyIndicator (G := G)) :=
  ⟨rfl⟩

/-- `chabautyIndicator` is a topological embedding into `G → Bool`. -/
theorem isEmbedding_chabautyIndicator : IsEmbedding (chabautyIndicator (G := G)) :=
  ⟨isInducing_chabautyIndicator, chabautyIndicator_injective⟩

/-- `chabautyIndicator` is continuous into `G → Bool`. -/
@[fun_prop]
theorem continuous_chabautyIndicator : Continuous (chabautyIndicator (G := G)) :=
  isInducing_chabautyIndicator.continuous

/-- Every coordinate evaluation `H ↦ chabautyIndicator H g` is continuous. -/
@[fun_prop]
theorem continuous_chabautyIndicator_apply (g : G) :
    Continuous fun H : ChabautySpace G ↦ chabautyIndicator H g :=
  (continuous_apply g).comp continuous_chabautyIndicator

/-- `chabautyIndicator` has closed range in `G → Bool`, cut out by the subgroup axioms `1 ∈ H`,
`x ∈ H ⇒ x⁻¹ ∈ H`, and `x, y ∈ H ⇒ x * y ∈ H`. -/
theorem isClosed_range_chabautyIndicator :
    IsClosed (Set.range (chabautyIndicator (G := G))) := by
  classical
  let S_one : Set (G → Bool) := {f | f 1 = true}
  let S_inv : Set (G → Bool) := ⋂ x : G, {f | f x = true → f x⁻¹ = true}
  let S_mul : Set (G → Bool) := ⋂ x : G, ⋂ y : G, {f | f x = true → f y = true → f (x * y) = true}
  have h_eq : Set.range (chabautyIndicator (G := G)) = S_one ∩ S_inv ∩ S_mul := by
    ext f
    constructor
    · rintro ⟨H, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [S_one, chabautyIndicator]
      · simp only [S_inv, Set.mem_iInter, Set.mem_ofPred_eq, chabautyIndicator, decide_eq_true_eq]
        exact fun x hx ↦ H.toSubgroup.inv_mem hx
      · simp only [S_mul, Set.mem_iInter, Set.mem_ofPred_eq, chabautyIndicator, decide_eq_true_eq]
        exact fun x y hx hy ↦ H.toSubgroup.mul_mem hx hy
    · rintro ⟨⟨hf1, hfinv⟩, hfmul⟩
      let H : _root_.Subgroup G :=
        { carrier := {x : G | f x = true}
          one_mem' := hf1
          inv_mem' := fun hx ↦ (Set.mem_iInter.mp hfinv _) hx
          mul_mem' := fun hx hy ↦ (Set.mem_iInter.mp (Set.mem_iInter.mp hfmul _) _) hx hy }
      refine ⟨⟨H⟩, funext fun x ↦ ?_⟩
      dsimp only [chabautyIndicator, H]
      cases hfx : f x <;> simp [hfx]
  rw [h_eq]
  have h1 : IsClosed S_one := isClosed_boolCoord3 1 1 1 fun u _ _ ↦ u = true
  have h2 : IsClosed S_inv :=
    isClosed_iInter fun x ↦ isClosed_boolCoord3 x x⁻¹ 1 fun u v _ ↦ u = true → v = true
  have h3 : IsClosed S_mul := isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_boolCoord3 x y (x * y) fun u v w ↦ u = true → v = true → w = true
  exact (h1.inter h2).inter h3

/-- `chabautyIndicator` is a closed topological embedding into `G → Bool`. -/
theorem isClosedEmbedding_chabautyIndicator :
    IsClosedEmbedding (chabautyIndicator (G := G)) :=
  ⟨isEmbedding_chabautyIndicator, isClosed_range_chabautyIndicator⟩

/-- `ChabautySpace G` is compact. -/
instance instCompactSpaceChabautySpace : CompactSpace (ChabautySpace G) :=
  (isClosedEmbedding_chabautyIndicator (G := G)).compactSpace

/-- `ChabautySpace G` is Hausdorff. -/
instance instT2SpaceChabautySpace : T2Space (ChabautySpace G) :=
  (isEmbedding_chabautyIndicator (G := G)).t2Space

/-- `ChabautySpace G` is totally disconnected. -/
instance instTotallyDisconnectedSpaceChabautySpace : TotallyDisconnectedSpace (ChabautySpace G) :=
  (isEmbedding_chabautyIndicator (G := G)).isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- `ChabautySpace G` is second countable whenever `G` is countable. -/
instance instSecondCountableTopologyChabautySpace [Countable G] :
    SecondCountableTopology (ChabautySpace G) :=
  (isInducing_chabautyIndicator (G := G)).secondCountableTopology

/-- `ChabautySpace G` is metrizable whenever `G` is countable. -/
instance instMetrizableSpaceChabautySpace [Countable G] :
    TopologicalSpace.MetrizableSpace (ChabautySpace G) :=
  (isEmbedding_chabautyIndicator (G := G)).metrizableSpace

/-- Evaluation of `chabautyIndicator H g` equals `true` iff `g ∈ H.toSubgroup`. -/
@[simp]
lemma chabautyIndicator_eq_true_iff {H : ChabautySpace G} {g : G} :
    chabautyIndicator H g = true ↔ g ∈ H.toSubgroup := by
  classical
  simp [chabautyIndicator]

/-- Evaluation of `chabautyIndicator H g` equals `false` iff `g ∉ H.toSubgroup`. -/
@[simp]
theorem chabautyIndicator_eq_false_iff {H : ChabautySpace G} {g : G} :
    chabautyIndicator H g = false ↔ g ∉ H.toSubgroup := by
  rw [Bool.eq_false_iff, ne_eq, chabautyIndicator_eq_true_iff]

/-- For every `g : G`, the locus `{H : ChabautySpace G | g ∈ H}` is clopen. -/
theorem isClopen_setOf_mem (g : G) : IsClopen {H : ChabautySpace G | g ∈ H} := by
  convert (isClopen_discrete {true}).preimage (continuous_chabautyIndicator_apply g) using 1
  ext H
  simp

/-- Characterization of convergence in `ChabautySpace G`: a filter `l` converges to `H` along `f`
iff for every `g : G`, eventually `g ∈ f a ↔ g ∈ H`. -/
theorem tendsto_chabautySpace_iff {α : Type*} {l : Filter α} {f : α → ChabautySpace G}
    {H : ChabautySpace G} :
    Tendsto f l (𝓝 H) ↔ ∀ g : G, ∀ᶠ a in l, (g ∈ f a ↔ g ∈ H) := by
  rw [isInducing_chabautyIndicator.tendsto_nhds_iff, tendsto_pi_nhds]
  refine forall_congr' fun g ↦ ?_
  rw [nhds_discrete, tendsto_pure]
  refine Filter.eventually_congr (Eventually.of_forall fun a ↦ ?_)
  simp [chabautyIndicator, decide_eq_decide]

/-- The **Chabauty cylinder** `U(I, J) = {H : ChabautySpace G | I ⊆ H ∧ Disjoint H J}` for finite
subsets `I, J : Finset G`. -/
def chabautyCylinder (I J : Finset G) : Set (ChabautySpace G) :=
  {H : ChabautySpace G | (I : Set G) ⊆ (H : Set G) ∧ Disjoint (H : Set G) (J : Set G)}

/-- Definitional unfolding of `chabautyCylinder`. -/
lemma chabautyCylinder_def (I J : Finset G) :
    chabautyCylinder I J =
      {H : ChabautySpace G | (I : Set G) ⊆ (H : Set G) ∧ Disjoint (H : Set G) (J : Set G)} := by
  rfl

/-- Membership characterization for `chabautyCylinder I J`. -/
@[grind =]
lemma mem_chabautyCylinder_iff {I J : Finset G} {H : ChabautySpace G} :
    H ∈ chabautyCylinder I J ↔ (∀ x ∈ I, x ∈ H) ∧ (∀ y ∈ J, y ∉ H) := by
  simp [chabautyCylinder, Set.subset_def, Set.disjoint_right]

/-- The empty Chabauty cylinder `chabautyCylinder ∅ ∅` equals `Set.univ`. -/
@[simp]
theorem chabautyCylinder_empty_empty :
    chabautyCylinder (∅ : Finset G) ∅ = Set.univ := by
  ext H
  simp [mem_chabautyCylinder_iff]

/-- Every Chabauty cylinder `chabautyCylinder I J` is clopen in `ChabautySpace G`. -/
theorem isClopen_chabautyCylinder (I J : Finset G) :
    IsClopen (chabautyCylinder I J) := by
  let U : Set (G → Bool) :=
    ((I : Set G).pi fun _ ↦ {true}) ∩ ((J : Set G).pi fun _ ↦ {false})
  have hpre : chabautyIndicator ⁻¹' U = chabautyCylinder I J := by
    ext H
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff, chabautyIndicator_eq_true_iff, chabautyIndicator_eq_false_iff,
      mem_chabautyCylinder_iff, mem_chabautySpace_iff, U]
  have hU : IsClopen U := by
    refine IsClopen.inter ?_ ?_
    · refine ⟨isClosed_set_pi fun _ _ ↦ isClosed_discrete _,
        isOpen_set_pi I.finite_toSet fun _ _ ↦ isOpen_discrete _⟩
    · refine ⟨isClosed_set_pi fun _ _ ↦ isClosed_discrete _,
        isOpen_set_pi J.finite_toSet fun _ _ ↦ isOpen_discrete _⟩
  rw [← hpre]
  exact hU.preimage continuous_chabautyIndicator

/-- The family of Chabauty cylinders `chabautyCylinder I J` forms a clopen basis of
`ChabautySpace G`. -/
theorem isTopologicalBasis_chabautyCylinder :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun p : Finset G × Finset G ↦ chabautyCylinder p.1 p.2) := by
  classical
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨p, hp⟩ ↦ hp ▸ (isClopen_chabautyCylinder p.1 p.2).isOpen) fun H U hHU hUopen ↦ ?_
  obtain ⟨V, hVopen, hpre⟩ := isInducing_chabautyIndicator.isOpen_iff.mp hUopen
  have hHV : chabautyIndicator H ∈ V := by rw [← hpre] at hHU; exact hHU
  obtain ⟨K, t, ht, hKsub⟩ := isOpen_pi_iff.mp hVopen (chabautyIndicator H) hHV
  let I : Finset G := K.filter fun g ↦ g ∈ H
  let J : Finset G := K.filter fun g ↦ g ∉ H
  refine ⟨chabautyCylinder I J, ⟨(I, J), rfl⟩, ?_, fun H' hH' ↦ ?_⟩
  · rw [mem_chabautyCylinder_iff]
    exact ⟨fun g hg ↦ (Finset.mem_filter.mp hg).2, fun g hg ↦ (Finset.mem_filter.mp hg).2⟩
  · rw [← hpre, Set.mem_preimage]
    refine hKsub fun g hgK ↦ ?_
    have hsame : chabautyIndicator H' g = chabautyIndicator H g := by
      rw [Bool.eq_iff_iff, chabautyIndicator_eq_true_iff, chabautyIndicator_eq_true_iff]
      by_cases hgH : g ∈ H
      · exact ⟨fun _ ↦ hgH, fun _ ↦ (mem_chabautyCylinder_iff.mp hH').1 g
          (Finset.mem_filter.mpr ⟨hgK, hgH⟩)⟩
      · exact ⟨fun h ↦ False.elim ((mem_chabautyCylinder_iff.mp hH').2 g
          (Finset.mem_filter.mpr ⟨hgK, hgH⟩) h), fun h ↦ False.elim (hgH h)⟩
    rw [hsame]
    exact (ht g hgK).2

/-- Conjugation action `(g, H) ↦ g • H` on `ChabautySpace G`, sending `H` to
`{x : G | g⁻¹ * x * g ∈ H}`. -/
instance instMulActionChabautySpace : MulAction G (ChabautySpace G) where
  smul g H :=
    ⟨{ carrier := {x : G | g⁻¹ * x * g ∈ H}
       one_mem' := by simp
       mul_mem' := fun {a b} ha hb ↦ by
         change g⁻¹ * (a * b) * g ∈ H
         rw [show g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) by group]
         exact H.toSubgroup.mul_mem ha hb
       inv_mem' := fun {a} ha ↦ by
         change g⁻¹ * a⁻¹ * g ∈ H
         rw [show g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ by group]
         exact H.toSubgroup.inv_mem ha }⟩
  one_smul H := ChabautySpace.ext (SetLike.ext fun x ↦ by change 1⁻¹ * x * 1 ∈ H ↔ x ∈ H; simp)
  mul_smul g₁ g₂ H := ChabautySpace.ext (SetLike.ext fun x ↦ by
    change (g₁ * g₂)⁻¹ * x * (g₁ * g₂) ∈ H ↔ g₂⁻¹ * (g₁⁻¹ * x * g₁) * g₂ ∈ H
    simp [mul_assoc])

/-- Underlying subgroup of a conjugation-translated point `g • H` in `ChabautySpace G`. -/
@[simp, grind =]
theorem toSubgroup_smul (g : G) (H : ChabautySpace G) :
    (g • H).toSubgroup = H.toSubgroup.comap (MulAut.conj g⁻¹).toMonoidHom := by
  ext x
  change g⁻¹ * x * g ∈ H.toSubgroup ↔ (MulAut.conj g⁻¹) x ∈ H.toSubgroup
  simp

/-- Membership characterization for conjugation `g • H` in `ChabautySpace G`. -/
@[grind =]
lemma mem_smul_chabautySpace_iff {g : G} {H : ChabautySpace G} {x : G} :
    x ∈ g • H ↔ g⁻¹ * x * g ∈ H :=
  Iff.rfl

/-- Conjugation fixes the trivial subgroup `⟨⊥⟩` in `ChabautySpace G`. -/
@[simp, grind =]
theorem smul_bot (g : G) : g • (⟨⊥⟩ : ChabautySpace G) = ⟨⊥⟩ := by
  ext x
  change g⁻¹ * x * g ∈ (⊥ : _root_.Subgroup G) ↔ x ∈ (⊥ : _root_.Subgroup G)
  simp only [_root_.Subgroup.mem_bot]
  exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg (g * ·) h, fun h ↦ by simp [h]⟩

/-- Conjugation fixes the improper subgroup `⟨⊤⟩` in `ChabautySpace G`. -/
@[simp, grind =]
theorem smul_top (g : G) : g • (⟨⊤⟩ : ChabautySpace G) = ⟨⊤⟩ := by
  ext x
  simp [toSubgroup_smul]

/-- Under the discrete topology on `G`, `g • H` is jointly continuous on `G × ChabautySpace G`. -/
instance instContinuousSMulChabautySpace [TopologicalSpace G] [DiscreteTopology G] :
    ContinuousSMul G (ChabautySpace G) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, H₀⟩
    rw [ContinuousAt, tendsto_chabautySpace_iff]
    intro x
    have hg_ev : ∀ᶠ p : G × ChabautySpace G in 𝓝 (g₀, H₀), p.1 = g₀ := by
      have hopen : IsOpen ({g₀} ×ˢ Set.univ : Set (G × ChabautySpace G)) :=
        (isOpen_discrete _).prod isOpen_univ
      filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with p hp using hp.1
    have hH_ev : ∀ᶠ p : G × ChabautySpace G in 𝓝 (g₀, H₀),
        (g₀⁻¹ * x * g₀ ∈ p.2 ↔ g₀⁻¹ * x * g₀ ∈ H₀) :=
      tendsto_chabautySpace_iff.mp
        (continuousAt_snd : ContinuousAt Prod.snd (g₀, H₀)) (g₀⁻¹ * x * g₀)
    filter_upwards [hg_ev, hH_ev] with p hp1 hp2
    rw [mem_smul_chabautySpace_iff, hp1, hp2, mem_smul_chabautySpace_iff]

end ChabautySpace

/-- Canonical homeomorphism between `ChabautySpace G` and the discrete-topology
`TopologicalGroup.ChabautySubgroups G`. -/
noncomputable def ChabautySpace.homeomorphChabautySubgroupsDiscrete (G : Type*) [Group G] :
    let _ : TopologicalSpace G := ⊥
    ChabautySpace G ≃ₜ TopologicalGroup.ChabautySubgroups G := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : LocallyCompactSpace G :=
    ⟨fun x _ hU ↦ ⟨{x}, (isOpen_discrete _).mem_nhds rfl,
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU), isCompact_singleton⟩⟩
  have : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let e : ChabautySpace G ≃ TopologicalGroup.ChabautySubgroups G :=
    { toFun := fun H ↦
        { toClosedSubgroup :=
            { toSubgroup := H.toSubgroup
              isClosed' := isClosed_discrete _ } }
      invFun := fun C ↦ ⟨C.toClosedSubgroup.toSubgroup⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcont : Continuous e := by
    rw [TopologicalGroup.ChabautySubgroups.isInducing_toChabautyCloseds.continuous_iff,
      continuous_iff_continuousAt]
    intro H₀
    rw [ContinuousAt, TopologicalSpace.ChabautyCloseds.tendsto_nhds_iff]
    constructor
    · intro K hK hdisj
      have hK_fin : K.Finite := hK.finite_of_discrete
      have hmem : H₀ ∈ chabautyCylinder ∅ hK_fin.toFinset := by
        rw [mem_chabautyCylinder_iff]
        refine ⟨fun _ h ↦ by simp at h, fun y hy hyH₀ ↦ ?_⟩
        exact Set.disjoint_left.mp hdisj hyH₀ (hK_fin.mem_toFinset.mp hy)
      have hopenC := (isClopen_chabautyCylinder ∅ hK_fin.toFinset).isOpen.mem_nhds hmem
      filter_upwards [hopenC] with H hH
      change Disjoint ((e H).toChabautyCloseds : Set G) K
      rw [TopologicalGroup.ChabautySubgroups.coe_toChabautyCloseds, Set.disjoint_left]
      intro y hyH hyK
      exact (mem_chabautyCylinder_iff.mp hH).2 y (hK_fin.mem_toFinset.mpr hyK) hyH
    · intro U _ ⟨x₀, hx₀H₀, hx₀U⟩
      have hmemC : H₀ ∈ chabautyCylinder {x₀} ∅ :=
        mem_chabautyCylinder_iff.mpr
          ⟨fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ hx₀H₀, fun _ h ↦ by simp at h⟩
      have hopenC := (isClopen_chabautyCylinder {x₀} ∅).isOpen.mem_nhds hmemC
      filter_upwards [hopenC] with H hH
      refine ⟨x₀, (mem_chabautyCylinder_iff.mp hH).1 x₀ (Finset.mem_singleton_self x₀), hx₀U⟩
  exact hcont.homeoOfEquivCompactToT2

/-- Membership in `ChabautySpace.homeomorphChabautySubgroupsDiscrete G H` agrees with membership
in `H`. -/
theorem ChabautySpace.mem_homeomorphChabautySubgroupsDiscrete (G : Type*) [Group G]
    (H : ChabautySpace G) (g : G) :
    let _ : TopologicalSpace G := ⊥
    g ∈ ChabautySpace.homeomorphChabautySubgroupsDiscrete G H ↔ g ∈ H := by
  rfl

/-- Recovering the underlying subgroup from the inverse of
`ChabautySpace.homeomorphChabautySubgroupsDiscrete`. -/
theorem ChabautySpace.toSubgroup_homeomorphChabautySubgroupsDiscrete_symm (G : Type*) [Group G] :
    let _ : TopologicalSpace G := ⊥
    ∀ C : TopologicalGroup.ChabautySubgroups G,
      ((ChabautySpace.homeomorphChabautySubgroupsDiscrete G).symm C).toSubgroup =
        C.toClosedSubgroup.toSubgroup := by
  intro _ C
  rfl

section ChabautyLoci

/-- The locus of normal subgroups of `G` is closed in `ChabautySpace G`. -/
theorem isClosed_normalChabautyLocus (G : Type*) [Group G] :
    IsClosed {H : ChabautySpace G | H.toSubgroup.Normal} := by
  have heq : {H : ChabautySpace G | H.toSubgroup.Normal} =
      ⋂ g : G, ⋂ x : G, {H : ChabautySpace G | x ∈ H → g * x * g⁻¹ ∈ H} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_chabautySpace_iff]
    exact ⟨fun hN g x hx ↦ hN.conj_mem x hx g,
      fun h ↦ ⟨fun x hx g ↦ h g x hx⟩⟩
  rw [heq]
  refine isClosed_iInter fun g ↦ isClosed_iInter fun x ↦ ?_
  have heq' : {H : ChabautySpace G | x ∈ H → g * x * g⁻¹ ∈ H} =
      chabautyCylinder ∅ {x} ∪ chabautyCylinder {g * x * g⁻¹} ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_union, mem_chabautyCylinder_iff, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, Finset.mem_singleton, forall_eq, true_and, and_true]
    tauto
  rw [heq']
  exact (isClopen_chabautyCylinder ∅ {x}).isClosed.union
    (isClopen_chabautyCylinder {g * x * g⁻¹} ∅).isClosed

/-- The locus of abelian subgroups of `G` is closed in `ChabautySpace G`. -/
theorem isClosed_commutativeChabautyLocus (G : Type*) [Group G] :
    IsClosed {H : ChabautySpace G | IsMulCommutative H.toSubgroup} := by
  have heq : {H : ChabautySpace G | IsMulCommutative H.toSubgroup} =
      ⋂ x : G, ⋂ y : G, {H : ChabautySpace G | x ∈ H → y ∈ H → x * y = y * x} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_chabautySpace_iff]
    constructor
    · intro hcomm x y hx hy
      have hc := hcomm.1.comm ⟨x, hx⟩ ⟨y, hy⟩
      exact congrArg Subtype.val hc
    · intro h
      exact ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (h x y hx hy)⟩⟩
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
  by_cases hxy : x * y = y * x
  · have huniv : {H : ChabautySpace G | x ∈ H → y ∈ H → x * y = y * x} = Set.univ := by
      ext H; simp [hxy]
    rw [huniv]; exact isClosed_univ
  · have hcl : {H : ChabautySpace G | x ∈ H → y ∈ H → x * y = y * x} =
        chabautyCylinder ∅ {x} ∪ chabautyCylinder ∅ {y} := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_union, mem_chabautyCylinder_iff, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, Finset.mem_singleton, forall_eq, true_and, hxy]
      tauto
    rw [hcl]
    exact (isClopen_chabautyCylinder ∅ {x}).isClosed.union
      (isClopen_chabautyCylinder ∅ {y}).isClosed

/-- A subgroup `H : _root_.Subgroup G` is finitely generated (`H.FG`) iff its upper cone
`{K : ChabautySpace G | H ≤ K.toSubgroup}` is open in `ChabautySpace G`. -/
theorem fg_iff_isOpen_upperCone_chabautySpace {G : Type*} [Group G] (H : _root_.Subgroup G) :
    H.FG ↔ IsOpen {K : ChabautySpace G | H ≤ K.toSubgroup} := by
  classical
  constructor
  · rw [_root_.Subgroup.fg_iff]
    rintro ⟨S, hS, hSfin⟩
    let I := hSfin.toFinset
    have heq : {K : ChabautySpace G | H ≤ K.toSubgroup} = chabautyCylinder I ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, mem_chabautyCylinder_iff, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true, mem_chabautySpace_iff]
      constructor
      · intro hHK x hxI
        have hxS : x ∈ S := hSfin.mem_toFinset.mp hxI
        exact hHK (hS ▸ _root_.Subgroup.subset_closure hxS)
      · intro hIK
        rw [← hS, _root_.Subgroup.closure_le]
        intro x hxS
        exact hIK x (hSfin.mem_toFinset.mpr hxS)
    rw [heq]
    exact (isClopen_chabautyCylinder I ∅).isOpen
  · intro hopen
    have hH : (⟨H⟩ : ChabautySpace G) ∈ {K : ChabautySpace G | H ≤ K.toSubgroup} :=
      show H ≤ H from le_rfl
    obtain ⟨U, ⟨⟨I, J⟩, rfl⟩, hHIJ, hU_sub⟩ :=
      isTopologicalBasis_chabautyCylinder.exists_subset_of_mem_open hH hopen
    have hJ_disj : ∀ y ∈ J, y ∉ H := (mem_chabautyCylinder_iff.mp hHIJ).2
    have hI_sub_H : (I : Set G) ⊆ (H : Set G) := (mem_chabautyCylinder_iff.mp hHIJ).1
    have hcl_in :
        (⟨_root_.Subgroup.closure (I : Set G)⟩ : ChabautySpace G) ∈ chabautyCylinder I J := by
      rw [mem_chabautyCylinder_iff]
      refine ⟨fun x hx ↦ _root_.Subgroup.subset_closure hx, fun y hy hy_cl ↦ ?_⟩
      have hyH : y ∈ H := (_root_.Subgroup.closure_le H).mpr hI_sub_H hy_cl
      exact hJ_disj y hy hyH
    have hH_le_cl : H ≤ _root_.Subgroup.closure (I : Set G) := hU_sub hcl_in
    rw [_root_.Subgroup.fg_iff]
    refine ⟨(I : Set G), le_antisymm ((_root_.Subgroup.closure_le H).mpr hI_sub_H) hH_le_cl,
      I.finite_toSet⟩

/-- Factorial subgroup sequence `(k + 1)! • ℤ ≤ Multiplicative ℤ` as a sequence in
`ChabautySpace (Multiplicative ℤ)`. -/
def factorialIntSubgroup (k : ℕ) : ChabautySpace (Multiplicative ℤ) :=
  ⟨AddSubgroup.toSubgroup (AddSubgroup.zmultiples (Nat.factorial (k + 1) : ℤ))⟩

/-- Membership characterization for `factorialIntSubgroup k`. -/
theorem mem_factorialIntSubgroup_iff {k : ℕ} {g : Multiplicative ℤ} :
    g ∈ factorialIntSubgroup k ↔ (Nat.factorial (k + 1) : ℤ) ∣ g.toAdd := by
  change g.toAdd ∈ AddSubgroup.zmultiples (Nat.factorial (k + 1) : ℤ) ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [← hm, mul_comm, smul_eq_mul]⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm, mul_comm, smul_eq_mul]⟩⟩

/-- In `ChabautySpace (Multiplicative ℤ)`, the sequence `(k + 1)! • ℤ` converges to `⟨⊥⟩`,
witnessing that `⟨⊥⟩` is not isolated in `ChabautySpace (Multiplicative ℤ)`. -/
theorem tendsto_factorialIntSubgroup_bot :
    Tendsto factorialIntSubgroup atTop (𝓝 ⟨⊥⟩) := by
  rw [tendsto_chabautySpace_iff]
  intro g
  by_cases hg : g = 1
  · subst hg
    exact Eventually.of_forall fun k ↦ by simp
  · have hnz : g.toAdd ≠ 0 := fun h0 ↦ hg (Multiplicative.toAdd.injective h0)
    refine eventually_atTop.mpr ⟨g.toAdd.natAbs, fun k hk ↦ ?_⟩
    have hnot : g ∉ factorialIntSubgroup k := by
      intro hmem
      obtain ⟨m, hm⟩ := mem_factorialIntSubgroup_iff.mp hmem
      have hdvd : Nat.factorial (k + 1) ∣ g.toAdd.natAbs := by
        refine ⟨m.natAbs, ?_⟩
        simpa [Int.natAbs_mul] using congrArg Int.natAbs hm
      have hle : Nat.factorial (k + 1) ≤ g.toAdd.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hdvd
      have hlt : g.toAdd.natAbs < Nat.factorial (k + 1) :=
        Nat.lt_of_le_of_lt hk
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.self_le_factorial (k + 1)))
      omega
    simp [hnot, hg]

/-- `{⟨⊥⟩}` is not isolated (not open as a singleton) in `ChabautySpace (Multiplicative ℤ)`. -/
theorem not_isOpen_singleton_bot_chabautySpace_int :
    ¬ IsOpen ({(⟨⊥⟩ : ChabautySpace (Multiplicative ℤ))} :
      Set (ChabautySpace (Multiplicative ℤ))) := by
  intro hopen
  have hmem := hopen.mem_nhds rfl
  have hev := Filter.tendsto_def.mp tendsto_factorialIntSubgroup_bot _ hmem
  rw [Filter.mem_atTop_sets] at hev
  obtain ⟨N, hN⟩ := hev
  have hN1 : factorialIntSubgroup N = ⟨⊥⟩ := by
    have hmem' := hN N le_rfl
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using hmem'
  have hgen : Multiplicative.ofAdd (Nat.factorial (N + 1) : ℤ) ∈ factorialIntSubgroup N :=
    mem_factorialIntSubgroup_iff.mpr dvd_rfl
  rw [hN1] at hgen
  have h0 : (Nat.factorial (N + 1) : ℤ) = 0 := by
    simpa [mem_chabautySpace_iff] using hgen
  have hpos : 0 < Nat.factorial (N + 1) := Nat.factorial_pos (N + 1)
  omega

end ChabautyLoci

section MarkedGroupBridge

open TauCeti.LimitGroup

/-- Continuous homeomorphism from the space of `n`-marked groups `TauCeti.LimitGroup.MarkedGroup n`
onto the closed normal locus `{H : ChabautySpace (FreeGroup (Fin n)) | H.toSubgroup.Normal}` inside
`ChabautySpace (FreeGroup (Fin n))`. -/
noncomputable def markedGroupHomeomorphNormalChabautyLocus (n : ℕ) :
    MarkedGroup n ≃ₜ {H : ChabautySpace (FreeGroup (Fin n)) | H.toSubgroup.Normal} :=
  let toFun : MarkedGroup n →
      {H : ChabautySpace (FreeGroup (Fin n)) | H.toSubgroup.Normal} :=
    fun N ↦ ⟨⟨N.ker⟩, N.normal⟩
  let invFun : {H : ChabautySpace (FreeGroup (Fin n)) | H.toSubgroup.Normal} →
      MarkedGroup n :=
    fun H ↦ @MarkedGroup.mk n H.1.toSubgroup H.2
  let e : MarkedGroup n ≃
      {H : ChabautySpace (FreeGroup (Fin n)) | H.toSubgroup.Normal} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun N ↦ MarkedGroup.ext rfl
      right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl }
  have hcont : Continuous e := by
    rw [continuous_induced_rng, continuous_iff_continuousAt]
    intro N₀
    rw [ContinuousAt, tendsto_chabautySpace_iff]
    intro w
    have hclopen := MarkedGroup.isClopen_setOf_mem_ker w
    by_cases hw : w ∈ N₀.ker
    · filter_upwards [hclopen.isOpen.mem_nhds hw] with N hN
      simp [e, toFun, hw, hN]
    · filter_upwards [hclopen.compl.isOpen.mem_nhds hw] with N hN
      have hN' : w ∉ N.ker := hN
      simp [e, toFun, hw, hN']
  have : CompactSpace (MarkedGroup n) := inferInstance
  have : T2Space {H : ChabautySpace (FreeGroup (Fin n)) | H.toSubgroup.Normal} :=
    inferInstance
  hcont.homeoOfEquivCompactToT2

/-- Forward evaluation of `markedGroupHomeomorphNormalChabautyLocus` preserves the underlying
kernel subgroup. -/
@[simp]
theorem markedGroupHomeomorphNormalChabautyLocus_apply_toSubgroup (n : ℕ) (N : MarkedGroup n) :
    ((markedGroupHomeomorphNormalChabautyLocus n N :
      ChabautySpace (FreeGroup (Fin n))).toSubgroup) = N.ker := by
  rfl

/-- Inverse evaluation of `markedGroupHomeomorphNormalChabautyLocus` preserves the underlying
subgroup. -/
@[simp]
theorem ker_markedGroupHomeomorphNormalChabautyLocus_symm (n : ℕ)
    (H : {H : ChabautySpace (FreeGroup (Fin n)) | H.toSubgroup.Normal}) :
    ((markedGroupHomeomorphNormalChabautyLocus n).symm H).ker = H.1.toSubgroup := by
  rfl

end MarkedGroupBridge

-- Non-vacuity and locus-separation benchmark on `Equiv.Perm (Fin 3)` and `Multiplicative ℤ`:
-- `⟨⊤⟩` is normal and non-commutative, a transposition subgroup is commutative and non-normal,
-- and `{⟨⊥⟩}` is closed without being open in `ChabautySpace (Multiplicative ℤ)`.
example :
    ∃ (H₁ H₂ : ChabautySpace (Equiv.Perm (Fin 3))),
      (H₁.toSubgroup.Normal ∧ ¬ IsMulCommutative H₁.toSubgroup) ∧
      (IsMulCommutative H₂.toSubgroup ∧ ¬ H₂.toSubgroup.Normal) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨⟨⊤⟩, ⟨_root_.Subgroup.zpowers σ⟩, ⟨inferInstance, fun hcomm ↦ ?_⟩,
    ⟨inferInstance, fun hnorm ↦ ?_⟩⟩
  · have hmul := congrArg Subtype.val
      (hcomm.1.comm ⟨σ, _root_.Subgroup.mem_top σ⟩ ⟨τ, _root_.Subgroup.mem_top τ⟩)
    revert hmul
    decide
  · have hmem : τ * σ * τ⁻¹ ∈ _root_.Subgroup.zpowers σ :=
      hnorm.conj_mem σ (_root_.Subgroup.mem_zpowers σ) τ
    rw [_root_.Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hσ2 : σ ^ (2 : ℤ) = 1 := by decide
    have hk' : σ ^ (k % 2) = τ * σ * τ⁻¹ := by
      have hdiv := Int.mul_ediv_add_emod k 2
      rw [← hdiv, zpow_add, zpow_mul, hσ2, one_zpow, one_mul] at hk
      exact hk
    have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hcases with h | h <;> rw [h] at hk' <;> revert hk' <;> decide

end Subgroup

end PaperLib
