/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.BoundedLipschitz
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Topology.MetricSpace.Isometry.Group

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Polish Isometry Groups and Baire-Category Dense Conjugacy Classes

This module develops two topological-group tools used in the automorphism-group theory of
countable metric structures, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Dense Conjugacy Class Criterion (Tent–Ziegler; Kechris–Rosendal)**: in any second-countable
   Baire topological group `G`, there exists an element whose conjugacy class is dense in `G` if
   and only if every pair of nonempty open sets `U, V ⊆ G` admits a conjugate of `U` meeting `V`.
2. **Polish Topology and Pointwise-Stabilizer Basis for Countable Isometry Groups**: for any
   countable metric space `X` whose point stabilizers `{g : X ≃ᵢ X | g x = x}` are open in the
   pointwise convergence (= compact-open) topology from
   `TauCeti.Topology.MetricSpace.Isometry.Group`, finite pointwise agreement sets form a
   neighborhood basis, `X ≃ᵢ X` admits a closed embedding into `(X → ℕ) × (X → ℕ)` and is
   therefore Polish, and every pointwise stabilizer `fixingSubgroup (X ≃ᵢ X) S` is closed, Polish,
   Baire, and second-countable.
3. **Nontrivial Witness**: `ℤ` with its standard metric satisfies the hypotheses of the Polish
   isometry group theorem.

## Main results

* `Metric.exists_dense_conjugacyClass_iff`: Baire-category characterization of dense conjugacy
  classes in second-countable Baire topological groups.
* `Metric.isOpen_isometryEquiv_apply_eq`, `Metric.isOpen_isometryEquiv_finset_eq`,
  `Metric.mem_nhds_isometryEquiv_iff_finset_eq`, `Metric.isOpen_isometryEquiv_iff_finset_eq`:
  finite pointwise-agreement neighborhood and open-set basis when point stabilizers are open.
* `Metric.polishSpace_isometryEquiv_of_countable_of_isOpen_stabilizer`: Polishness of `X ≃ᵢ X` for
  countable metric spaces with open point stabilizers.
* `Metric.isClosed_fixingSubgroup_isometryEquiv`,
  `Metric.polishSpace_fixingSubgroup_isometryEquiv`,
  `Metric.baireSpace_fixingSubgroup_isometryEquiv`,
  `Metric.secondCountableTopology_fixingSubgroup_isometryEquiv`,
  `Metric.mem_nhds_fixingSubgroup_isometryEquiv_iff_finset_eq`,
  `Metric.isOpen_fixingSubgroup_isometryEquiv_iff_finset_eq`: closedness, Polish/Baire/
  second-countable structure, and induced neighborhood basis for `fixingSubgroup (X ≃ᵢ X) S`.
* `Metric.polishSpace_isometryEquiv_int`: nontrivial witness `PolishSpace (ℤ ≃ᵢ ℤ)`.

## References

* Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics,
  vol. 156, Springer, 1995, doi:10.1007/978-1-4612-4190-4.
* Alexander S. Kechris and Christian Rosendal, *Turbulence, amalgamation, and generic
  automorphisms of homogeneous structures*, Proc. London Math. Soc. (3) 94 (2007), no. 2,
  302–350, doi:10.1112/plms/pdl007, arXiv:math/0409567.
* Katrin Tent and Martin Ziegler, *On the isometry group of the Urysohn space*, J. London Math.
  Soc. (2) 87 (2013), no. 1, 289–302, doi:10.1112/jlms/jds027, arXiv:1109.3811.

## Tags

Polish group, isometry group, Baire category, dense conjugacy class, fixing subgroup
-/

public section

open Filter Function Set TopologicalSpace Topology

namespace Metric

/-! ### Baire-Category Criterion for a Dense Conjugacy Class -/

/-- **Dense conjugacy class criterion (Tent--Ziegler; Kechris--Rosendal).**
In a second-countable Baire topological group `G`, there exists `g : G` whose conjugacy class
`{x : G | ∃ h : G, x = h * g * h⁻¹}` is dense in `G` if and only if for all nonempty open sets
`U, V ⊆ G` there exists `h : G` such that `(fun x ↦ h * x * h⁻¹) '' U` meets `V`. -/
theorem exists_dense_conjugacyClass_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [BaireSpace G] :
    (∃ g : G, Dense {x : G | ∃ h : G, x = h * g * h⁻¹}) ↔
      ∀ U V : Set G, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ h : G, ((fun x ↦ h * x * h⁻¹) '' U ∩ V).Nonempty := by
  constructor
  · rintro ⟨g, hg⟩ U V hU hUne hV hVne
    obtain ⟨u, huU, h₁, rfl⟩ := hg.inter_open_nonempty U hU hUne
    obtain ⟨v, hvV, h₂, rfl⟩ := hg.inter_open_nonempty V hV hVne
    refine ⟨h₂ * h₁⁻¹, h₂ * g * h₂⁻¹, ⟨h₁ * g * h₁⁻¹, huU, ?_⟩, hvV⟩
    group
  · intro hconj
    obtain ⟨B, hB_cnt, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis G
    let Bne : Set (Set G) := {V ∈ B | V.Nonempty}
    have hBne_cnt : Bne.Countable := hB_cnt.mono fun _ hV ↦ hV.1
    let W : Set G → Set G := fun V ↦ ⋃ h : G, (fun x : G ↦ h * x * h⁻¹) ⁻¹' V
    have hW_open : ∀ V ∈ Bne, IsOpen (W V) := fun V hV ↦
      isOpen_iUnion fun h ↦
        (hB_basis.isOpen hV.1).preimage
          ((continuous_const.mul continuous_id).mul continuous_const)
    have hW_dense : ∀ V ∈ Bne, Dense (W V) := fun V hV ↦ by
      rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨h, y, ⟨u, huU, rfl⟩, hyV⟩ := hconj U V hU hUne (hB_basis.isOpen hV.1) hV.2
      exact ⟨u, huU, mem_iUnion.mpr ⟨h, hyV⟩⟩
    have hD_dense : Dense (⋂ V ∈ Bne, W V) :=
      dense_biInter_of_isOpen hW_open hBne_cnt hW_dense
    obtain ⟨g, hg⟩ := hD_dense.nonempty
    refine ⟨g, dense_iff_inter_open.mpr fun O hO hOne ↦ ?_⟩
    obtain ⟨x, hxO⟩ := hOne
    obtain ⟨V, hVB, hxV, hVO⟩ := hB_basis.mem_nhds_iff.mp (hO.mem_nhds hxO)
    have hgW : g ∈ W V := mem_iInter₂.mp hg V ⟨hVB, ⟨x, hxV⟩⟩
    obtain ⟨h, hh⟩ := mem_iUnion.mp hgW
    exact ⟨h * g * h⁻¹, hVO hh, h, rfl⟩

/-! ### Open Neighborhood Basis and Polish Structure on Countable Isometry Groups -/

section CountableIsometryGroup

variable {X : Type*} [MetricSpace X]

/-- If point stabilizers in `X ≃ᵢ X` are open, then `{g : X ≃ᵢ X | g x = y}` is open for all
`x, y : X`. -/
theorem isOpen_isometryEquiv_apply_eq
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) (x y : X) :
    IsOpen {g : X ≃ᵢ X | g x = y} := by
  by_cases hne : ({g : X ≃ᵢ X | g x = y} : Set (X ≃ᵢ X)).Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    have hEq : {g : X ≃ᵢ X | g x = y} =
        (fun g : X ≃ᵢ X ↦ g₀⁻¹ * g) ⁻¹' {k : X ≃ᵢ X | k x = x} := by
      ext g
      simp only [mem_preimage, mem_ofPred_eq, IsometryEquiv.mul_apply]
      constructor
      · intro hgx
        rw [hgx, ← hg₀, IsometryEquiv.inv_apply_self]
      · intro hk
        calc g x = g₀ (g₀⁻¹ (g x)) := (g₀.apply_inv_self _).symm
          _ = g₀ x := by rw [hk]
          _ = y := hg₀
    rw [hEq]
    exact (hopen x).preimage (continuous_const.mul continuous_id)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isOpen_empty

/-- If point stabilizers in `X ≃ᵢ X` are open, then every finite pointwise-agreement set
`{g : X ≃ᵢ X | ∀ x ∈ F, g x = g₀ x}` is open. -/
theorem isOpen_isometryEquiv_finset_eq
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) (F : Finset X) (g₀ : X ≃ᵢ X) :
    IsOpen {g : X ≃ᵢ X | ∀ x ∈ F, g x = g₀ x} := by
  have hEq : {g : X ≃ᵢ X | ∀ x ∈ F, g x = g₀ x} =
      ⋂ x ∈ (F : Set X), {g : X ≃ᵢ X | g x = g₀ x} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_coe]
  rw [hEq]
  exact F.finite_toSet.isOpen_biInter fun x _ ↦ isOpen_isometryEquiv_apply_eq hopen x (g₀ x)

/-- Characterization of neighborhoods in `X ≃ᵢ X` by finite pointwise agreement sets when point
stabilizers are open. -/
theorem mem_nhds_isometryEquiv_iff_finset_eq
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) {g₀ : X ≃ᵢ X} {U : Set (X ≃ᵢ X)} :
    U ∈ 𝓝 g₀ ↔ ∃ F : Finset X, {g : X ≃ᵢ X | ∀ x ∈ F, g x = g₀ x} ⊆ U := by
  constructor
  · intro hU
    rw [IsometryEquiv.isInducing_coe.nhds_eq_comap] at hU
    obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU
    rw [nhds_pi, Filter.mem_pi'] at hW
    obtain ⟨F, t, ht, htW⟩ := hW
    refine ⟨F, fun g hg ↦ hWU (htW fun x hx ↦ ?_)⟩
    rw [hg x hx]
    exact mem_of_mem_nhds (ht x)
  · rintro ⟨F, hFU⟩
    exact mem_of_superset
      ((isOpen_isometryEquiv_finset_eq hopen F g₀).mem_nhds fun _ _ ↦ rfl) hFU

/-- Characterization of open sets in `X ≃ᵢ X` by finite pointwise agreement sets when point
stabilizers are open. -/
theorem isOpen_isometryEquiv_iff_finset_eq
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) {U : Set (X ≃ᵢ X)} :
    IsOpen U ↔ ∀ g₀ ∈ U, ∃ F : Finset X, {g : X ≃ᵢ X | ∀ x ∈ F, g x = g₀ x} ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  simp only [mem_nhds_isometryEquiv_iff_finset_eq hopen]

private theorem continuous_encode_isometryEquiv [Encodable X]
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) :
    Continuous (fun (g : X ≃ᵢ X) (x : X) ↦ Encodable.encode (g x)) := by
  refine continuous_pi fun x ↦ ?_
  rw [continuous_discrete_rng]
  intro n
  by_cases hne : ((fun g : X ≃ᵢ X ↦ Encodable.encode (g x)) ⁻¹' {n}).Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    have hEq : (fun g : X ≃ᵢ X ↦ Encodable.encode (g x)) ⁻¹' {n} =
        {g : X ≃ᵢ X | g x = g₀ x} := by
      ext g
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq] at hg₀ ⊢
      rw [← hg₀]
      exact Encodable.encode_injective.eq_iff
    rw [hEq]
    exact isOpen_isometryEquiv_apply_eq hopen x (g₀ x)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isOpen_empty

private theorem isInducing_encode_isometryEquiv [Encodable X]
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) :
    IsInducing (fun (g : X ≃ᵢ X) (x : X) ↦ Encodable.encode (g x)) := by
  let φ : (X ≃ᵢ X) → (X → ℕ) := fun g x ↦ Encodable.encode (g x)
  have hφ_cont : Continuous φ := continuous_encode_isometryEquiv hopen
  rw [isInducing_iff_nhds]
  intro g₀
  refine le_antisymm (tendsto_iff_comap.mp (hφ_cont.tendsto g₀)) ?_
  intro U hU
  obtain ⟨F, hFU⟩ := (mem_nhds_isometryEquiv_iff_finset_eq hopen).mp hU
  let W : Set (X → ℕ) := {f | ∀ x ∈ F, f x = Encodable.encode (g₀ x)}
  have hW_open : IsOpen W := by
    have hEq : W = ⋂ x ∈ (F : Set X), (fun f : X → ℕ ↦ f x) ⁻¹' {Encodable.encode (g₀ x)} := by
      ext f
      simp only [W, mem_ofPred_eq, mem_iInter, Finset.mem_coe, mem_preimage, mem_singleton_iff]
    rw [hEq]
    exact F.finite_toSet.isOpen_biInter fun x _ ↦
      (isOpen_discrete _).preimage (continuous_apply x)
  refine mem_comap.mpr ⟨W, hW_open.mem_nhds fun _ _ ↦ rfl, ?_⟩
  intro g hg
  exact hFU fun x hx ↦ Encodable.encode_injective (hg x hx)

private theorem isClosed_range_encode_prod_inv [Encodable X] :
    IsClosed (Set.range (fun g : X ≃ᵢ X ↦
      (fun x ↦ Encodable.encode (g x), fun x ↦ Encodable.encode (g⁻¹ x)))) := by
  let φ : (X ≃ᵢ X) → (X → ℕ) := fun g x ↦ Encodable.encode (g x)
  let ψ : (X ≃ᵢ X) → (X → ℕ) × (X → ℕ) := fun g ↦ (φ g, φ g⁻¹)
  let S₁ : Set ((X → ℕ) × (X → ℕ)) :=
    ⋂ x : X, {p | p.1 x ∈ Set.range (Encodable.encode : X → ℕ)}
  let S₂ : Set ((X → ℕ) × (X → ℕ)) :=
    ⋂ y : X, {p | p.2 y ∈ Set.range (Encodable.encode : X → ℕ)}
  let S₃ : Set ((X → ℕ) × (X → ℕ)) :=
    ⋂ x : X, ⋂ y : X, {p | p.1 x = Encodable.encode y ↔ p.2 y = Encodable.encode x}
  let S₄ : Set ((X → ℕ) × (X → ℕ)) :=
    ⋂ x : X, ⋂ y : X, ⋂ a : X, ⋂ b : X,
      {p | p.1 x = Encodable.encode a → p.1 y = Encodable.encode b → dist a b = dist x y}
  have hRange : Set.range ψ = S₁ ∩ S₂ ∩ S₃ ∩ S₄ := by
    ext ⟨f, k⟩
    constructor
    · rintro ⟨g, hgk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgk
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact mem_iInter.mpr fun x ↦ ⟨g x, rfl⟩
      · exact mem_iInter.mpr fun y ↦ ⟨g⁻¹ y, rfl⟩
      · refine mem_iInter.mpr fun x ↦ mem_iInter.mpr fun y ↦ ?_
        change Encodable.encode (g x) = Encodable.encode y ↔
          Encodable.encode (g⁻¹ y) = Encodable.encode x
        simp only [Encodable.encode_injective.eq_iff]
        exact ⟨fun h ↦ by rw [← h, IsometryEquiv.inv_apply_self],
          fun h ↦ by rw [← h, IsometryEquiv.apply_inv_self]⟩
      · refine mem_iInter.mpr fun x ↦ mem_iInter.mpr fun y ↦
          mem_iInter.mpr fun a ↦ mem_iInter.mpr fun b ↦ ?_
        intro hxa hyb
        have ha : g x = a := Encodable.encode_injective hxa
        have hb : g y = b := Encodable.encode_injective hyb
        rw [← ha, ← hb, g.dist_eq]
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      choose f₀ hf₀ using fun x : X ↦ mem_iInter.mp h₁ x
      choose k₀ hk₀ using fun y : X ↦ mem_iInter.mp h₂ y
      have hleft : ∀ x : X, k₀ (f₀ x) = x := fun x ↦ by
        have hiff := mem_iInter.mp (mem_iInter.mp h₃ x) (f₀ x)
        exact Encodable.encode_injective ((hk₀ (f₀ x)).trans (hiff.mp (hf₀ x).symm))
      have hright : ∀ y : X, f₀ (k₀ y) = y := fun y ↦ by
        have hiff := mem_iInter.mp (mem_iInter.mp h₃ (k₀ y)) y
        exact Encodable.encode_injective ((hf₀ (k₀ y)).trans (hiff.mpr (hk₀ y).symm))
      have hisom : Isometry f₀ := Isometry.of_dist_eq fun x y ↦
        mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp h₄ x) y)
          (f₀ x)) (f₀ y) (hf₀ x).symm (hf₀ y).symm
      refine ⟨⟨⟨f₀, k₀, hleft, hright⟩, hisom⟩,
        Prod.ext (funext fun x ↦ hf₀ x) (funext fun y ↦ hk₀ y)⟩
  rw [show (fun g : X ≃ᵢ X ↦
      (fun x ↦ Encodable.encode (g x), fun x ↦ Encodable.encode (g⁻¹ x))) = ψ from rfl, hRange]
  have hS₁ : IsClosed S₁ := isClosed_iInter fun x ↦
    (isClosed_discrete _).preimage ((continuous_apply x).comp continuous_fst)
  have hS₂ : IsClosed S₂ := isClosed_iInter fun y ↦
    (isClosed_discrete _).preimage ((continuous_apply y).comp continuous_snd)
  have hS₃ : IsClosed S₃ := isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ by
    let ev : ((X → ℕ) × (X → ℕ)) → ℕ × ℕ := fun p ↦ (p.1 x, p.2 y)
    have hev : Continuous ev :=
      ((continuous_apply x).comp continuous_fst).prodMk ((continuous_apply y).comp continuous_snd)
    exact (isClosed_discrete
      {q : ℕ × ℕ | q.1 = Encodable.encode y ↔ q.2 = Encodable.encode x}).preimage hev
  have hS₄ : IsClosed S₄ := isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ by
      let ev : ((X → ℕ) × (X → ℕ)) → ℕ × ℕ := fun p ↦ (p.1 x, p.1 y)
      have hev : Continuous ev :=
        ((continuous_apply x).comp continuous_fst).prodMk ((continuous_apply y).comp continuous_fst)
      exact (isClosed_discrete
        {q : ℕ × ℕ | q.1 = Encodable.encode a → q.2 = Encodable.encode b →
          dist a b = dist x y}).preimage hev
  exact ((hS₁.inter hS₂).inter hS₃).inter hS₄

/-- **Polish isometry group theorem.** If `X` is a countable metric space and every point
stabilizer `{g : X ≃ᵢ X | g x = x}` is open in the pointwise convergence (= compact-open)
topology, then `X ≃ᵢ X` is a Polish space (via a closed embedding into `(X → ℕ) × (X → ℕ)`). -/
theorem polishSpace_isometryEquiv_of_countable_of_isOpen_stabilizer [Countable X]
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) :
    PolishSpace (X ≃ᵢ X) := by
  classical
  let _ : Encodable X := Encodable.ofCountable X
  let φ : (X ≃ᵢ X) → (X → ℕ) := fun g x ↦ Encodable.encode (g x)
  let ψ : (X ≃ᵢ X) → (X → ℕ) × (X → ℕ) := fun g ↦ (φ g, φ g⁻¹)
  have hφ_cont : Continuous φ := continuous_encode_isometryEquiv hopen
  have hψ_cont : Continuous ψ := hφ_cont.prodMk (hφ_cont.comp IsometryEquiv.continuous_symm)
  have hψ_ind : IsInducing ψ :=
    IsInducing.of_comp hψ_cont continuous_fst (isInducing_encode_isometryEquiv hopen)
  have hψ_inj : Injective ψ := fun g₁ g₂ h ↦
    IsometryEquiv.ext fun x ↦ Encodable.encode_injective (congrFun (congrArg Prod.fst h) x)
  have hClosedEmb : IsClosedEmbedding ψ := ⟨⟨hψ_ind, hψ_inj⟩, isClosed_range_encode_prod_inv⟩
  exact hClosedEmb.polishSpace

/-! ### Pointwise Stabilizer Subgroups -/

/-- For any subset `S : Set X` of a metric space `X`, the pointwise stabilizer
`fixingSubgroup (X ≃ᵢ X) S` is closed in `X ≃ᵢ X`. -/
theorem isClosed_fixingSubgroup_isometryEquiv (S : Set X) :
    IsClosed (fixingSubgroup (X ≃ᵢ X) S : Set (X ≃ᵢ X)) := by
  have hEq : (fixingSubgroup (X ≃ᵢ X) S : Set (X ≃ᵢ X)) =
      ⋂ x ∈ S, {g : X ≃ᵢ X | g x = x} := by
    ext g
    simp only [SetLike.mem_coe, mem_fixingSubgroup_iff, IsometryEquiv.smul_def, mem_iInter,
      mem_ofPred_eq]
  rw [hEq]
  exact isClosed_biInter fun x _ ↦
    isClosed_eq (IsometryEquiv.continuous_iff.mp continuous_id x) continuous_const

/-- For any countable metric space `X` with open point stabilizers and any `S : Set X`, the
pointwise stabilizer `fixingSubgroup (X ≃ᵢ X) S` is a Polish space. -/
theorem polishSpace_fixingSubgroup_isometryEquiv [Countable X]
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) (S : Set X) :
    PolishSpace (fixingSubgroup (X ≃ᵢ X) S) := by
  have : PolishSpace (X ≃ᵢ X) :=
    polishSpace_isometryEquiv_of_countable_of_isOpen_stabilizer hopen
  exact (isClosed_fixingSubgroup_isometryEquiv S).polishSpace

/-- For any countable metric space `X` with open point stabilizers and any `S : Set X`, the
pointwise stabilizer `fixingSubgroup (X ≃ᵢ X) S` is a Baire space. -/
theorem baireSpace_fixingSubgroup_isometryEquiv [Countable X]
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) (S : Set X) :
    BaireSpace (fixingSubgroup (X ≃ᵢ X) S) := by
  have : PolishSpace (fixingSubgroup (X ≃ᵢ X) S) :=
    polishSpace_fixingSubgroup_isometryEquiv hopen S
  infer_instance

/-- For any countable metric space `X` with open point stabilizers and any `S : Set X`, the
pointwise stabilizer `fixingSubgroup (X ≃ᵢ X) S` is second-countable. -/
theorem secondCountableTopology_fixingSubgroup_isometryEquiv [Countable X]
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) (S : Set X) :
    SecondCountableTopology (fixingSubgroup (X ≃ᵢ X) S) := by
  have : PolishSpace (fixingSubgroup (X ≃ᵢ X) S) :=
    polishSpace_fixingSubgroup_isometryEquiv hopen S
  infer_instance

/-- Neighborhood basis of finite pointwise agreement sets inside the pointwise stabilizer
`fixingSubgroup (X ≃ᵢ X) S`. -/
theorem mem_nhds_fixingSubgroup_isometryEquiv_iff_finset_eq
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) (S : Set X)
    {g₀ : fixingSubgroup (X ≃ᵢ X) S}
    {U : Set (fixingSubgroup (X ≃ᵢ X) S)} :
    U ∈ 𝓝 g₀ ↔
      ∃ F : Finset X,
        {g : fixingSubgroup (X ≃ᵢ X) S |
          ∀ x ∈ F, (g : X ≃ᵢ X) x = (g₀ : X ≃ᵢ X) x} ⊆ U := by
  rw [nhds_induced]
  constructor
  · rintro ⟨V, hV, hVU⟩
    obtain ⟨F, hFV⟩ := (mem_nhds_isometryEquiv_iff_finset_eq hopen).mp hV
    exact ⟨F, fun g hg ↦ hVU (hFV hg)⟩
  · rintro ⟨F, hFU⟩
    exact ⟨{g : X ≃ᵢ X | ∀ x ∈ F, g x = (g₀ : X ≃ᵢ X) x},
      (isOpen_isometryEquiv_finset_eq hopen F g₀.1).mem_nhds fun _ _ ↦ rfl,
      fun g hg ↦ hFU hg⟩

/-- Open-set characterization by finite pointwise agreement sets inside the pointwise stabilizer
`fixingSubgroup (X ≃ᵢ X) S`. -/
theorem isOpen_fixingSubgroup_isometryEquiv_iff_finset_eq
    (hopen : ∀ x : X, IsOpen {g : X ≃ᵢ X | g x = x}) (S : Set X)
    {U : Set (fixingSubgroup (X ≃ᵢ X) S)} :
    IsOpen U ↔
      ∀ g₀ ∈ U, ∃ F : Finset X,
        {g : fixingSubgroup (X ≃ᵢ X) S |
          ∀ x ∈ F, (g : X ≃ᵢ X) x = (g₀ : X ≃ᵢ X) x} ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  simp only [mem_nhds_fixingSubgroup_isometryEquiv_iff_finset_eq hopen S]

end CountableIsometryGroup

/-! ### Nontrivial Witness -/

/-- Nontrivial witness: the isometry group `ℤ ≃ᵢ ℤ` of the integers with their standard metric is
a Polish space via `polishSpace_isometryEquiv_of_countable_of_isOpen_stabilizer`. -/
theorem polishSpace_isometryEquiv_int : PolishSpace (ℤ ≃ᵢ ℤ) :=
  polishSpace_isometryEquiv_of_countable_of_isOpen_stabilizer fun n ↦
    (isOpen_discrete ({n} : Set ℤ)).preimage (IsometryEquiv.continuous_iff.mp continuous_id n)

end Metric
