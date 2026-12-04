/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Sets.LowerPowerspace

/-!
# Fiberwise Lower Powerspaces and Quasi-Polish Permanence

This module develops the fiberwise lower powerspace
$\mathcal{F}_X(Y) := \sum_{x \in X} \mathcal{F}(p^{-1}(\{x\}))$ associated to a map $p : Y \to X$
into a topological space $X$ from a topological space $Y$, its fiberwise diamond subbasic sets
$\Diamond_X U$, its fiberwise basis evaluation embedding into $X \times \mathbb{S}^I$ (modeled on
`X × (ι → Prop)`), $T_0$ separation, the four-clause Heyting-implication range formula in
`X × (ℕ → Prop)`, and permanence of quasi-Polish spaces
(`TopologicalSpace.IsQuasiPolishSpace`) under
`PaperLib.TopologicalSpace.FiberwiseLowerPowerspace` along continuous maps, proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace`: the fiberwise lower powerspace
  $\mathcal{F}_X(Y)$ of pairs `(base, fiber)` with `fiber : LowerPowerspace (p ⁻¹' {base})`.
- `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.equivSigma`: canonical equivalence between
  `FiberwiseLowerPowerspace p` and `Σ x : X, LowerPowerspace (p ⁻¹' {x})`.
- `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.botSection`: empty-fiber section
  `x ↦ ⟨x, ⊥⟩`.
- `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.diamond`: subbasic fiberwise diamond sets
  $\Diamond_X U$.
- `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.basisEval`: fiberwise basis evaluation map
  into `X × (ι → Prop)`.
- `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.instTopologicalSpace`: lower Vietoris
  fiberwise topology on `FiberwiseLowerPowerspace p`.
- `PaperLib.TopologicalSpace.fiberwiseSierpinskiTopAt`: open coordinate cylinder in
  `X × (ℕ → Prop)`.

## Main results

- `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.continuous_base`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.isOpen_diamond`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.continuous_iff`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.continuous_botSection`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.continuous_basisEval`: continuity, openness,
  and universal property of the fiberwise lower Vietoris topology.
- `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.isEmbedding_botSection`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.isEmbedding_basisEval`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.instT0Space`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.t0Space_iff`: topological embeddings and
  exact equivalence `T0Space (FiberwiseLowerPowerspace p) ↔ T0Space X`.
- `PaperLib.TopologicalSpace.exists_mem_fiber_of_positeCoverSet_interleaved`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.range_basisEval`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.isQuasiPolishSpace`: interleaved posite-cover
  chain convergence into fibers of continuous maps, explicit $\boldsymbol{\Pi}^0_2$ range formula
  for `basisEval`, and quasi-Polishness of `FiberwiseLowerPowerspace p` when `X` and `Y` are
  quasi-Polish and `p` is continuous.
- `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.isQuasiPolishSpace_id_prop`,
  `PaperLib.TopologicalSpace.FiberwiseLowerPowerspace.not_isQuasiPolishSpace_id_top_bool`: positive
  Sierpiński witness and negative indiscrete-`Bool` separation witness.

## References

* M. de Brecht, *Quasi-Polish spaces*, *Annals of Pure and Applied Logic* 164 (2013), no. 3,
  356--381.
* [G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*][GierzEtAl1980] (1980), Springer-Verlag, Berlin--New York,
  ISBN 3-540-10111-X, MR614752.
* [S. Vickers, *Topology via Logic*][Vickers1989] (1989), Cambridge University Press,
  ISBN 0-521-57651-2.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Ch. 1--2, ISBN 3-88538-006-4, MR1039321.
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Springer-Verlag, New York, Ch. I, Section 3; Ch. II, Section 11,
  doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.

## Tags

lower powerspace, fiberwise powerspace, Vietoris topology, quasi-Polish, Sierpiński space
-/

public section

open Filter Function Set Topology _root_.TopologicalSpace

namespace PaperLib.TopologicalSpace

/-- The **fiberwise lower powerspace**
$\mathcal{F}_X(Y) := \sum_{x \in X} \mathcal{F}(p^{-1}(\{x\}))$ of a map `p : Y → X`
from a topological space `Y` into a type `X`, consisting of a base point
`base : X` and an element `fiber : LowerPowerspace (p ⁻¹' {base})` of the lower powerspace of the
fiber over `base`. -/
structure FiberwiseLowerPowerspace {X Y : Type*} [TopologicalSpace Y] (p : Y → X) where
  /-- Base point in `X`. -/
  base : X
  /-- Closed subset of the fiber `p ⁻¹' {base}` equipped with the lower Vietoris topology. -/
  fiber : LowerPowerspace (p ⁻¹' {base})

namespace FiberwiseLowerPowerspace

section Defs
variable {X Y : Type*} [TopologicalSpace Y]

/-- Two elements of `FiberwiseLowerPowerspace p` are equal when their `base` points are equal and
their `fiber` components are heterogeneously equal. -/
@[ext]
theorem ext {p : Y → X} {w₁ w₂ : FiberwiseLowerPowerspace p} (hbase : w₁.base = w₂.base)
    (hfiber : w₁.fiber ≍ w₂.fiber) : w₁ = w₂ := by
  rcases w₁ with ⟨b₁, f₁⟩
  rcases w₂ with ⟨b₂, f₂⟩
  dsimp only at hbase hfiber
  subst hbase
  rw [eq_of_heq hfiber]

/-- Canonical equivalence between `FiberwiseLowerPowerspace p` and the dependent sum
`Σ x : X, LowerPowerspace (p ⁻¹' {x})`. -/
def equivSigma (p : Y → X) :
    FiberwiseLowerPowerspace p ≃ Σ x : X, LowerPowerspace (p ⁻¹' {x}) where
  toFun w := ⟨w.base, w.fiber⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv w := by cases w; rfl
  right_inv s := by cases s; rfl

/-- Forward evaluation of `FiberwiseLowerPowerspace.equivSigma`. -/
@[simp, grind =]
theorem equivSigma_apply {p : Y → X} (w : FiberwiseLowerPowerspace p) :
    equivSigma p w = ⟨w.base, w.fiber⟩ := by
  rfl

/-- Inverse evaluation of `FiberwiseLowerPowerspace.equivSigma`. -/
@[simp, grind =]
theorem equivSigma_symm_apply (p : Y → X) (s : Σ x : X, LowerPowerspace (p ⁻¹' {x})) :
    (equivSigma p).symm s = ⟨s.1, s.2⟩ := by
  rfl

/-- Empty-fiber section sending `x : X` to `⟨x, ⊥⟩ : FiberwiseLowerPowerspace p`. -/
def botSection (p : Y → X) (x : X) : FiberwiseLowerPowerspace p := ⟨x, ⊥⟩

/-- Definitional unfolding of `FiberwiseLowerPowerspace.botSection`. -/
theorem botSection_def (p : Y → X) (x : X) : botSection p x = ⟨x, ⊥⟩ := by
  rfl

/-- The base point of `botSection p x` is `x`. -/
@[simp, grind =]
theorem botSection_base (p : Y → X) (x : X) : (botSection p x).base = x := by
  rfl

/-- The fiber component of `botSection p x` is `⊥`. -/
@[simp, grind =]
theorem botSection_fiber (p : Y → X) (x : X) : (botSection p x).fiber = ⊥ := by
  rfl

/-- Default element `⟨default, ⊥⟩` of `FiberwiseLowerPowerspace p` when `X` is inhabited. -/
instance instInhabited [Inhabited X] (p : Y → X) : Inhabited (FiberwiseLowerPowerspace p) :=
  ⟨botSection p default⟩

/-- `FiberwiseLowerPowerspace p` is nontrivial whenever the base type `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] (p : Y → X) : Nontrivial (FiberwiseLowerPowerspace p) := by
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  exact ⟨botSection p x₁, botSection p x₂, fun h ↦ hne (congr_arg base h)⟩

/-- The fiberwise diamond set $\Diamond_X U$ of `U : Set Y`, consisting of those `w` whose closed
fiber `(w.fiber : Set (p ⁻¹' {w.base}))` meets `Subtype.val ⁻¹' U`. -/
def diamond (p : Y → X) (U : Set Y) : Set (FiberwiseLowerPowerspace p) :=
  {w | ((w.fiber : Set (p ⁻¹' {w.base})) ∩ Subtype.val ⁻¹' U).Nonempty}

/-- Definitional unfolding of `FiberwiseLowerPowerspace.diamond`. -/
theorem diamond_def (p : Y → X) (U : Set Y) :
    diamond p U =
      {w : FiberwiseLowerPowerspace p |
        ((w.fiber : Set (p ⁻¹' {w.base})) ∩ Subtype.val ⁻¹' U).Nonempty} := by
  rfl

/-- Membership characterization of `FiberwiseLowerPowerspace.diamond`. -/
@[simp, grind =]
theorem mem_diamond {p : Y → X} {U : Set Y} {w : FiberwiseLowerPowerspace p} :
    w ∈ diamond p U ↔ ((w.fiber : Set (p ⁻¹' {w.base})) ∩ Subtype.val ⁻¹' U).Nonempty :=
  Iff.rfl

/-- Membership in `FiberwiseLowerPowerspace.diamond p U` is equivalent to membership of `w.fiber`
in `LowerPowerspace.diamond (Subtype.val ⁻¹' U)`. -/
theorem mem_diamond_iff_fiber_mem_diamond {p : Y → X} {U : Set Y}
    {w : FiberwiseLowerPowerspace p} :
    w ∈ diamond p U ↔
      w.fiber ∈ LowerPowerspace.diamond ((Subtype.val : p ⁻¹' {w.base} → Y) ⁻¹' U) :=
  LowerPowerspace.mem_diamond.symm

/-- No empty-fiber section point `botSection p x` belongs to `diamond p U`. -/
theorem botSection_notMem_diamond (p : Y → X) (x : X) (U : Set Y) :
    botSection p x ∉ diamond p U :=
  fun ⟨y, hy, _⟩ ↦ LowerPowerspace.notMem_bot y hy

/-- The preimage of `diamond p U` under the empty-fiber section `botSection p` is empty. -/
@[simp, grind =]
theorem preimage_botSection_diamond (p : Y → X) (U : Set Y) :
    botSection p ⁻¹' diamond p U = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x ↦ botSection_notMem_diamond p x U

/-- The fiberwise diamond of the empty set is empty. -/
@[simp, grind =]
theorem diamond_empty (p : Y → X) : diamond p (∅ : Set Y) = ∅ := by
  ext w
  simp only [mem_diamond, preimage_empty, inter_empty, Set.not_nonempty_empty,
    mem_empty_iff_false]

/-- Monotonicity of `FiberwiseLowerPowerspace.diamond p` under subset inclusion. -/
@[gcongr]
theorem diamond_mono (p : Y → X) {U V : Set Y} (h : U ⊆ V) : diamond p U ⊆ diamond p V :=
  fun _ ⟨y, hyF, hyU⟩ ↦ ⟨y, hyF, h hyU⟩

/-- `FiberwiseLowerPowerspace.diamond p` distributes over binary unions. -/
@[simp, grind =]
theorem diamond_union (p : Y → X) (U V : Set Y) :
    diamond p (U ∪ V) = diamond p U ∪ diamond p V := by
  ext w
  simp only [mem_diamond, preimage_union, inter_union_distrib_left, union_nonempty, mem_union]

/-- `FiberwiseLowerPowerspace.diamond p` commutes with arbitrary indexed unions. -/
@[simp, grind =]
theorem diamond_iUnion {ι : Sort*} (p : Y → X) (f : ι → Set Y) :
    diamond p (⋃ i, f i) = ⋃ i, diamond p (f i) := by
  ext w
  simp only [mem_diamond, mem_iUnion]
  exact ⟨fun ⟨y, hyF, hyU⟩ ↦ let ⟨i, hyi⟩ := mem_iUnion.mp hyU; ⟨i, y, hyF, hyi⟩,
    fun ⟨i, y, hyF, hyi⟩ ↦ ⟨y, hyF, mem_iUnion.mpr ⟨i, hyi⟩⟩⟩

/-- `FiberwiseLowerPowerspace.diamond p` commutes with bounded indexed unions. -/
theorem diamond_biUnion {ι : Type*} (p : Y → X) (s : Set ι) (f : ι → Set Y) :
    diamond p (⋃ i ∈ s, f i) = ⋃ i ∈ s, diamond p (f i) := by
  simp only [diamond_iUnion]

/-- Fiberwise basis evaluation map
$\mathrm{emb}_{p, B} : \mathcal{F}_X(Y) \to X \times \mathbb{S}^I$ sending `w` to
`(w.base, fun i ↦ w ∈ diamond p (B i))`. -/
def basisEval {ι : Type*} (p : Y → X) (B : ι → Set Y) (w : FiberwiseLowerPowerspace p) :
    X × (ι → Prop) :=
  (w.base, fun i ↦ w ∈ diamond p (B i))

/-- Definitional unfolding of `FiberwiseLowerPowerspace.basisEval`. -/
theorem basisEval_def {ι : Type*} (p : Y → X) (B : ι → Set Y) (w : FiberwiseLowerPowerspace p) :
    basisEval p B w = (w.base, fun i ↦ w ∈ diamond p (B i)) := by
  rfl

/-- First coordinate of `FiberwiseLowerPowerspace.basisEval p B w` is `w.base`. -/
@[simp, grind =]
theorem basisEval_fst {ι : Type*} (p : Y → X) (B : ι → Set Y) (w : FiberwiseLowerPowerspace p) :
    (basisEval p B w).1 = w.base := by
  rfl

/-- Second coordinate evaluation of `FiberwiseLowerPowerspace.basisEval p B w` at `i : ι`. -/
@[simp, grind =]
theorem basisEval_snd_apply {ι : Type*} (p : Y → X) (B : ι → Set Y)
    (w : FiberwiseLowerPowerspace p) (i : ι) :
    (basisEval p B w).2 i ↔
      ((w.fiber : Set (p ⁻¹' {w.base})) ∩ Subtype.val ⁻¹' B i).Nonempty :=
  Iff.rfl

end Defs

section Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Topology on `FiberwiseLowerPowerspace p`, defined as the coarsest topology making `base`
continuous and making `diamond p U` open for every open `U : Set Y`. -/
instance instTopologicalSpace (p : Y → X) : TopologicalSpace (FiberwiseLowerPowerspace p) :=
  induced base ‹TopologicalSpace X› ⊓
    generateFrom {W | ∃ U : Set Y, IsOpen U ∧ W = diamond p U}

/-- Continuity of the base projection `FiberwiseLowerPowerspace.base`. -/
@[fun_prop]
theorem continuous_base (p : Y → X) : Continuous (base (p := p)) :=
  continuous_iff_le_induced.mpr inf_le_left

/-- Whenever `U ⊆ Y` is open, `diamond p U` is open in `FiberwiseLowerPowerspace p`. -/
theorem isOpen_diamond (p : Y → X) {U : Set Y} (hU : IsOpen U) : IsOpen (diamond p U) :=
  @IsOpen.mono _ (instTopologicalSpace p)
    (generateFrom {W | ∃ U : Set Y, IsOpen U ∧ W = diamond p U}) (diamond p U)
    (isOpen_generateFrom_of_mem ⟨U, hU, rfl⟩) inf_le_right

/-- Universal property of the fiberwise lower Vietoris topology: a map
`f : Z → FiberwiseLowerPowerspace p` is continuous if and only if `base ∘ f` is continuous and
`f ⁻¹' diamond p U` is open for every open `U ⊆ Y`. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {p : Y → X}
    {f : Z → FiberwiseLowerPowerspace p} :
    Continuous f ↔
      Continuous (base ∘ f) ∧ ∀ U : Set Y, IsOpen U → IsOpen (f ⁻¹' diamond p U) := by
  rw [continuous_iff_le_induced, instTopologicalSpace, induced_inf, le_inf_iff,
    induced_compose, ← continuous_iff_le_induced, ← continuous_iff_le_induced,
    continuous_generateFrom_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h U hU ↦ h _ ⟨U, hU, rfl⟩, by rintro h _ ⟨U, hU, rfl⟩; exact h U hU⟩

/-- Continuity of `FiberwiseLowerPowerspace.basisEval p B` when every `B i` is open in `Y`. -/
@[fun_prop]
theorem continuous_basisEval {ι : Type*} (p : Y → X) {B : ι → Set Y}
    (hB : ∀ i, IsOpen (B i)) : Continuous (basisEval p B) :=
  (continuous_base p).prodMk
    (continuous_pi fun i ↦ continuous_Prop.mpr (isOpen_diamond p (hB i)))

/-- For every map `p : Y → X`, the empty-fiber section
`botSection p : X → FiberwiseLowerPowerspace p` is a topological embedding. -/
theorem isEmbedding_botSection (p : Y → X) : IsEmbedding (botSection p) := by
  have hind : IsInducing (botSection p) := by
    rw [isInducing_iff, instTopologicalSpace, induced_inf, induced_compose]
    have hfst : base ∘ botSection p = id := rfl
    rw [hfst, induced_id]
    refine le_antisymm (le_inf le_rfl ?_) inf_le_left
    rw [induced_generateFrom_eq, le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨_, ⟨U, _, rfl⟩, rfl⟩
    rw [preimage_botSection_diamond]
    exact isOpen_empty
  exact ⟨hind, fun _ _ h ↦ congr_arg base h⟩

/-- Continuity of the empty-fiber section `FiberwiseLowerPowerspace.botSection p`. -/
@[fun_prop]
theorem continuous_botSection (p : Y → X) : Continuous (botSection p) :=
  (isEmbedding_botSection p).continuous

/-- Whenever `Set.range B` forms a topological basis of `Y`, `basisEval p B` is a topological
embedding of `FiberwiseLowerPowerspace p` into `X × (ι → Prop)`. -/
theorem isEmbedding_basisEval {ι : Type*} (p : Y → X) {B : ι → Set Y}
    (hB : IsTopologicalBasis (Set.range B)) : IsEmbedding (basisEval p B) := by
  -- Step 1: Identify the diamond subbasis with the basis-indexed subbasis.
  have hB_open : ∀ i, IsOpen (B i) := fun i ↦ hB.isOpen ⟨i, rfl⟩
  have h_gen : generateFrom {W | ∃ U : Set Y, IsOpen U ∧ W = diamond p U} =
      generateFrom (Set.range fun i : ι ↦ diamond p (B i)) := by
    refine le_antisymm ?_ ?_
    · rw [le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨i, rfl⟩
      exact isOpen_generateFrom_of_mem ⟨B i, hB_open i, rfl⟩
    · rw [le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨U, hU, rfl⟩
      have hU_union : U = ⋃ i ∈ {i : ι | B i ⊆ U}, B i := Subset.antisymm
        (fun y hyU ↦ let ⟨_, ⟨i, rfl⟩, hyi, hiU⟩ := hB.exists_subset_of_mem_open hyU hU
          mem_iUnion₂.mpr ⟨i, hiU, hyi⟩)
        (iUnion₂_subset fun _ hi ↦ hi)
      rw [hU_union, diamond_biUnion]
      exact @isOpen_iUnion _ _ (generateFrom (Set.range fun i ↦ diamond p (B i))) _ fun i ↦
        @isOpen_iUnion _ _ (generateFrom (Set.range fun i ↦ diamond p (B i))) _ fun _ ↦
          isOpen_generateFrom_of_mem (mem_range_self i)
  -- Step 2: Verify that `basisEval p B` is topologically inducing.
  have h_ind : IsInducing (basisEval p B) := by
    rw [isInducing_iff, instTopologicalSpace, h_gen]
    have h_prod : (instTopologicalSpaceProd : TopologicalSpace (X × (ι → Prop))) =
        induced Prod.fst ‹TopologicalSpace X› ⊓ induced Prod.snd Pi.topologicalSpace := rfl
    rw [h_prod, induced_inf, induced_compose, induced_compose, Pi.topologicalSpace, induced_iInf]
    simp_rw [induced_compose]
    congr 1
    simp_rw [Function.comp_def, basisEval, fun i ↦ induced_mem_eq_generateFrom (diamond p (B i))]
    refine le_antisymm ?_ ?_
    · rw [le_iInf_iff]
      intro i
      rw [le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨rfl⟩
      exact isOpen_generateFrom_of_mem ⟨i, rfl⟩
    · rw [le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨i, rfl⟩
      exact iInf_le (fun j ↦ generateFrom {diamond p (B j)}) i _ (isOpen_generateFrom_of_mem rfl)
  -- Step 3: Deduce injectivity fiberwise from `LowerPowerspace.isEmbedding_basisEval`.
  refine ⟨h_ind, fun ⟨x₁, F₁⟩ ⟨x₂, F₂⟩ hw ↦ ?_⟩
  have hx : x₁ = x₂ := congr_arg Prod.fst hw
  subst hx
  congr 1
  have hB_sub : IsTopologicalBasis
      (Set.range fun i : ι ↦ (Subtype.val : p ⁻¹' {x₁} → Y) ⁻¹' B i) := by
    have hr : (Set.range fun i : ι ↦ (Subtype.val : p ⁻¹' {x₁} → Y) ⁻¹' B i) =
        (preimage (Subtype.val : p ⁻¹' {x₁} → Y)) '' Set.range B := by
      ext s
      simp only [mem_range, mem_image, exists_exists_eq_and]
    exact hr ▸ IsInducing.subtypeVal.isTopologicalBasis hB
  refine (LowerPowerspace.isEmbedding_basisEval hB_sub).injective (funext fun i ↦ propext ?_)
  rw [LowerPowerspace.basisEval_apply, LowerPowerspace.basisEval_apply]
  exact iff_of_eq (congr_fun (congr_arg Prod.snd hw) i)

/-- Whenever `X` is $T_0$, `FiberwiseLowerPowerspace p` is a $T_0$ space. -/
instance instT0Space [T0Space X] (p : Y → X) : T0Space (FiberwiseLowerPowerspace p) :=
  (isEmbedding_basisEval p (B := (Subtype.val : {U : Set Y // IsOpen U} → Set Y))
    ((Subtype.range_coe_subtype (p := (IsOpen : Set Y → Prop))).symm ▸
      isTopologicalBasis_opens (α := Y))).t0Space

/-- `FiberwiseLowerPowerspace p` is a $T_0$ space if and only if `X` is a $T_0$ space. -/
theorem t0Space_iff (p : Y → X) : T0Space (FiberwiseLowerPowerspace p) ↔ T0Space X :=
  ⟨fun _ ↦ (isEmbedding_botSection p).t0Space, fun _ ↦ inferInstance⟩

end Topology
end FiberwiseLowerPowerspace

section FiberwiseSierpinski
variable {X : Type*}

/-- Subbasic coordinate cylinder $T_n := \{(x, z) \in X \times \mathbb{S}^{\mathbb{N}} \mid
z(n) = \top\}$, modeled as `{q : X × (ℕ → Prop) | q.2 n}`. -/
def fiberwiseSierpinskiTopAt (X : Type*) (n : ℕ) : Set (X × (ℕ → Prop)) :=
  {q | q.2 n}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.fiberwiseSierpinskiTopAt`. -/
theorem fiberwiseSierpinskiTopAt_def (X : Type*) (n : ℕ) :
    fiberwiseSierpinskiTopAt X n = {q : X × (ℕ → Prop) | q.2 n} := by
  rfl

/-- Membership characterization of `PaperLib.TopologicalSpace.fiberwiseSierpinskiTopAt`. -/
@[simp, grind =]
theorem mem_fiberwiseSierpinskiTopAt {n : ℕ} {q : X × (ℕ → Prop)} :
    q ∈ fiberwiseSierpinskiTopAt X n ↔ q.2 n :=
  Iff.rfl

/-- For every topological space `X` and `n : ℕ`, `fiberwiseSierpinskiTopAt X n` is open in
`X × (ℕ → Prop)`. -/
theorem isOpen_fiberwiseSierpinskiTopAt [TopologicalSpace X] (n : ℕ) :
    IsOpen (fiberwiseSierpinskiTopAt X n) :=
  continuous_Prop.mp ((continuous_apply n).comp continuous_snd)

end FiberwiseSierpinski

section QuasiPolishRange
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Interleaved posite-cover fiber convergence**: if `X` is $T_0$ with countable open basis `V`,
`Y` has countable open basis `U` with `Set.range (sierpinskiEval U) = ⋂ j, (A j ⇨ B j)` for open
`A j`, `p : Y → X` is continuous, and `(x, C)` satisfies upward closure, posite-cover splitting,
base-compatibility outward implication, and fiberwise refinement inward implication, then every
`u₀ ∈ C` meets the fiber over `x` outside `⋃ m ∈ Cᶜ, U m`. -/
theorem exists_mem_fiber_of_positeCoverSet_interleaved [T0Space X] {p : Y → X} (hp : Continuous p)
    {V : ℕ → Set X} (hV : IsTopologicalBasis (Set.range V))
    {U : ℕ → Set Y} (hU : IsTopologicalBasis (Set.range U))
    {A B : ℕ → Set (ℕ → Prop)} (hA_open : ∀ j, IsOpen (A j))
    (hrange : Set.range (sierpinskiEval U) = ⋂ j : ℕ, (A j ⇨ B j))
    {epair : ℕ → ℕ × Finset ℕ} (hepair : Function.Surjective epair)
    {x : X} {C : Set ℕ}
    (h_up : ∀ ⦃n₁ n₂ : ℕ⦄, U n₁ ⊆ U n₂ → n₁ ∈ C → n₂ ∈ C)
    (h_cov : ∀ k : ℕ, (Nat.unpair k).2 ∈ C →
      ∃ m ∈ positeCoverSet U A B (epair (Nat.unpair k).1).1 (epair (Nat.unpair k).1).2
        (Nat.unpair k).2, m ∈ C)
    (h_out : ∀ ⦃n m : ℕ⦄, U n ⊆ p ⁻¹' (V m) → n ∈ C → x ∈ V m)
    (h_in : ∀ (m u : ℕ), x ∈ V m ∧ u ∈ C → ∃ n : ℕ, U n ⊆ U u ∩ p ⁻¹' (V m) ∧ n ∈ C)
    {u₀ : ℕ} (hu₀ : u₀ ∈ C) :
    ∃ y : p ⁻¹' {x}, y.1 ∉ ⋃ m ∈ Cᶜ, U m ∧ y.1 ∈ U u₀ := by
  -- Step 1: Construct one-step fiber-interleaving choice and the chain `(u s)`.
  have hV_open : ∀ m, IsOpen (V m) := fun m ↦ hV.isOpen ⟨m, rfl⟩
  let cov (k : ℕ) : Set ℕ :=
    positeCoverSet U A B (epair (Nat.unpair k).1).1 (epair (Nat.unpair k).1).2 (Nat.unpair k).2
  have h_next : ∀ (s u_cur : ℕ), u_cur ∈ C →
      ∃ w : ℕ, w ∈ cov (Nat.pair (Nat.unpair s).1 u_cur) ∧ w ∈ C ∧
        (x ∈ V (Nat.unpair (Nat.unpair s).2).2 →
          U w ⊆ p ⁻¹' (V (Nat.unpair (Nat.unpair s).2).2)) := by
    intro s u_cur hu_cur
    obtain ⟨v, hv_cov, hv_C⟩ :=
      h_cov (Nat.pair (Nat.unpair s).1 u_cur) (by simpa only [Nat.unpair_pair] using hu_cur)
    by_cases hxV : x ∈ V (Nat.unpair (Nat.unpair s).2).2
    · obtain ⟨w, hw_sub, hw_C⟩ := h_in (Nat.unpair (Nat.unpair s).2).2 v ⟨hxV, hv_C⟩
      simp only [cov, mem_positeCoverSet] at hv_cov ⊢
      refine ⟨w, ⟨(hw_sub.trans inter_subset_left).trans hv_cov.1, fun hcond ↦ ?_⟩,
        hw_C, fun _ ↦ hw_sub.trans inter_subset_right⟩
      obtain ⟨J, hJB, hJ⟩ := hv_cov.2 hcond
      exact ⟨J, hJB, fun m hm ↦ (hw_sub.trans inter_subset_left).trans (hJ m hm)⟩
    · exact ⟨v, hv_cov, hv_C, fun hxV' ↦ False.elim (hxV hxV')⟩
  classical
  let step : ℕ → ℕ → ℕ := fun s u_cur ↦
    if hu : u_cur ∈ C then (h_next s u_cur hu).choose else u_cur
  let u : ℕ → ℕ := fun s ↦ Nat.recOn s u₀ step
  have hu_spec : ∀ s : ℕ, u s ∈ C →
      u (s + 1) ∈ cov (Nat.pair (Nat.unpair s).1 (u s)) ∧ u (s + 1) ∈ C ∧
        (x ∈ V (Nat.unpair (Nat.unpair s).2).2 →
          U (u (s + 1)) ⊆ p ⁻¹' (V (Nat.unpair (Nat.unpair s).2).2)) := by
    intro s hus
    simp only [u, step, hus, ↓reduceDIte]
    exact (h_next s (u s) hus).choose_spec
  have hu_mem : ∀ s : ℕ, u s ∈ C := fun s ↦ by
    induction s with
    | zero => exact hu₀
    | succ s ih => exact (hu_spec s ih).2.1
  -- Step 2: Realize the chain limit `y : Y` via posite-cover chain convergence.
  have hu_cov : ∀ s : ℕ, u (s + 1) ∈
      positeCoverSet U A B (epair (Nat.unpair s).1).1 (epair (Nat.unpair s).1).2 (u s) :=
    fun s ↦ by simpa only [cov, Nat.unpair_pair] using (hu_spec s (hu_mem s)).1
  obtain ⟨y, hy⟩ := exists_mem_of_positeCoverSet_chain hA_open hrange hepair hu_cov
  -- Step 3: Prove `p y = x` via `sierpinskiEval` and exclude `U m` for `m ∉ C`.
  have hpy : p y = x := by
    refine (isEmbedding_sierpinskiEval hV).injective (funext fun m ↦ propext ?_)
    rw [sierpinskiEval_apply, sierpinskiEval_apply]
    constructor
    · intro hpym
      obtain ⟨_, ⟨n, rfl⟩, hyn, hn_sub⟩ :=
        hU.exists_subset_of_mem_open hpym ((hV_open m).preimage hp)
      obtain ⟨s, hs⟩ := (hy n).mp hyn
      exact h_out hn_sub (h_up hs (hu_mem s))
    · intro hxm
      let s := Nat.pair 0 (Nat.pair 0 m)
      have hm_eq : (Nat.unpair (Nat.unpair s).2).2 = m := by
        simp only [s, Nat.unpair_pair]
      have h_sub := (hu_spec s (hu_mem s)).2.2 (hm_eq.symm ▸ hxm)
      rw [hm_eq] at h_sub
      exact h_sub ((hy (u (s + 1))).mpr ⟨s + 1, Subset.rfl⟩)
  refine ⟨⟨y, mem_preimage.mpr (mem_singleton_iff.mpr hpy)⟩, fun hym ↦ ?_,
    (hy u₀).mpr ⟨0, Subset.rfl⟩⟩
  obtain ⟨m, hmC, hym⟩ := mem_iUnion₂.mp hym
  obtain ⟨s, hs⟩ := (hy m).mp hym
  exact hmC (h_up hs (hu_mem s))

namespace FiberwiseLowerPowerspace

/-- **Explicit four-clause $\boldsymbol{\Pi}^0_2$ range formula** for `basisEval p U` into
`X × (ℕ → Prop)` when `X` is $T_0$ with countable open basis `V`, `Y` has countable open basis `U`
with `Set.range (sierpinskiEval U) = ⋂ j, (A j ⇨ B j)` for open `A j, B j`, and `p` is
continuous. -/
theorem range_basisEval [T0Space X] {p : Y → X} (hp : Continuous p)
    {V : ℕ → Set X} (hV : IsTopologicalBasis (Set.range V))
    {U : ℕ → Set Y} (hU : IsTopologicalBasis (Set.range U))
    {A B : ℕ → Set (ℕ → Prop)} (hA_open : ∀ j, IsOpen (A j)) (hB_open : ∀ j, IsOpen (B j))
    (hrange : Set.range (sierpinskiEval U) = ⋂ j : ℕ, (A j ⇨ B j))
    {epair : ℕ → ℕ × Finset ℕ} (hepair : Function.Surjective epair) :
    Set.range (basisEval p U) =
      (⋂ q : {q : ℕ × ℕ // U q.1 ⊆ U q.2},
        (fiberwiseSierpinskiTopAt X q.1.1 ⇨ fiberwiseSierpinskiTopAt X q.1.2)) ∩
      ((⋂ k : ℕ,
        (fiberwiseSierpinskiTopAt X (Nat.unpair k).2 ⇨
          ⋃ m ∈ positeCoverSet U A B (epair (Nat.unpair k).1).1 (epair (Nat.unpair k).1).2
            (Nat.unpair k).2, fiberwiseSierpinskiTopAt X m)) ∩
      ((⋂ q : {q : ℕ × ℕ // U q.1 ⊆ p ⁻¹' (V q.2)},
        (fiberwiseSierpinskiTopAt X q.1.1 ⇨ (V q.1.2 ×ˢ Set.univ))) ∩
      (⋂ q : ℕ × ℕ,
        (((V q.1 ×ˢ Set.univ) ∩ fiberwiseSierpinskiTopAt X q.2) ⇨
          ⋃ n ∈ {n : ℕ | U n ⊆ U q.2 ∩ p ⁻¹' (V q.1)}, fiberwiseSierpinskiTopAt X n)))) := by
  have hV_open : ∀ m, IsOpen (V m) := fun m ↦ hV.isOpen ⟨m, rfl⟩
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ hU.isOpen ⟨n, rfl⟩
  ext ⟨x, z⟩
  simp only [mem_range, mem_inter_iff, mem_iInter, mem_himp_iff, mem_fiberwiseSierpinskiTopAt,
    mem_prod, mem_univ, and_true, mem_iUnion, exists_prop, Subtype.forall, Prod.forall,
    mem_ofPred_eq]
  constructor
  -- Step 1: Forward inclusion: verify all four range clauses on `w : FiberwiseLowerPowerspace p`.
  · rintro ⟨w, h_eq⟩
    have hx : w.base = x := congr_arg Prod.fst h_eq
    have hz : ∀ n, z n ↔ ((w.fiber : Set (p ⁻¹' {w.base})) ∩ Subtype.val ⁻¹' U n).Nonempty :=
      fun n ↦ by
        simpa only [basisEval_snd_apply] using
          (iff_of_eq (congr_fun (congr_arg Prod.snd h_eq) n)).symm
    simp_rw [hz]
    refine ⟨fun n₁ n₂ hsub ⟨y, hyF, hyn₁⟩ ↦ ⟨y, hyF, hsub hyn₁⟩,
      ⟨fun k ⟨y, hyF, hyk⟩ ↦ ?_, ⟨fun n m hsub ⟨y, _, hyn⟩ ↦ ?_,
        fun m u ⟨hxVm, y, hyF, hyu⟩ ↦ ?_⟩⟩⟩
    · rw [mem_preimage, eq_biUnion_positeCoverSet hU hB_open hrange (epair (Nat.unpair k).1).1
        (epair (Nat.unpair k).1).2 (Nat.unpair k).2] at hyk
      obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp hyk
      exact ⟨m, hm, y, hyF, hym⟩
    · rw [← hx, ← mem_singleton_iff.mp y.2]
      exact hsub hyn
    · have hpy : y.1 ∈ U u ∩ p ⁻¹' (V m) :=
        ⟨hyu, by rw [mem_preimage, mem_singleton_iff.mp y.2, hx]; exact hxVm⟩
      obtain ⟨_, ⟨n, rfl⟩, hyn, hn_sub⟩ :=
        hU.exists_subset_of_mem_open hpy ((hU_open u).inter ((hV_open m).preimage hp))
      exact ⟨n, hn_sub, y, hyF, hyn⟩
  -- Step 2: Reverse inclusion: reconstruct the closed fiber `F` and match basis evaluations.
  · rintro ⟨h_up, h_cov, h_out, h_in⟩
    let C : Set ℕ := {n : ℕ | z n}
    let F : LowerPowerspace (p ⁻¹' {x}) :=
      ⟨⟨(⋃ m ∈ Cᶜ, Subtype.val ⁻¹' U m)ᶜ,
        isClosed_compl_iff.mpr
          (isOpen_biUnion fun m _ ↦ (hU_open m).preimage continuous_subtype_val)⟩⟩
    refine ⟨⟨x, F⟩, Prod.ext rfl (funext fun u₀ ↦ propext ?_)⟩
    simp only [basisEval_snd_apply, F, LowerPowerspace.coe_mk, Closeds.coe_mk]
    refine ⟨fun ⟨y, hyF, hyu₀⟩ ↦ ?_, fun hu₀ ↦ ?_⟩
    · by_contra hu₀
      exact hyF (mem_iUnion₂.mpr ⟨u₀, hu₀, hyu₀⟩)
    · obtain ⟨y, hyF, hyu₀⟩ := exists_mem_fiber_of_positeCoverSet_interleaved hp hV hU
        hA_open hrange hepair h_up h_cov h_out h_in hu₀
      refine ⟨y, fun h ↦ hyF ?_, hyu₀⟩
      obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨m, hm, hym⟩

/-- **Quasi-Polishness of the fiberwise lower powerspace**: if `X` and `Y` are quasi-Polish spaces
and `p : Y → X` is continuous, then `FiberwiseLowerPowerspace p` is quasi-Polish. -/
theorem isQuasiPolishSpace [IsQuasiPolishSpace X] [IsQuasiPolishSpace Y] {p : Y → X}
    (hp : Continuous p) : IsQuasiPolishSpace (FiberwiseLowerPowerspace p) := by
  obtain ⟨V, _, hV_open, hV⟩ := exists_nat_open_basis_zero_univ X
  obtain ⟨U, _, _, hU⟩ := exists_nat_open_basis_zero_univ Y
  obtain ⟨A, B, hA_open, hB_open, hrange⟩ :=
    isPi0Two_iff.mp (IsQuasiPolishSpace.isPi0Two_range_sierpinskiEval hU)
  obtain ⟨epair, hepair⟩ := exists_surjective_nat (ℕ × Finset ℕ)
  refine IsQuasiPolishSpace.of_isEmbedding (isEmbedding_basisEval p hU) ?_
  rw [range_basisEval hp hV hU hA_open hB_open hrange hepair]
  refine IsPi0Two.inter ?_ (IsPi0Two.inter ?_ (IsPi0Two.inter ?_ ?_))
  · exact IsPi0Two.iInter_countable fun q ↦
      IsPi0Two.himp_of_isOpen (isOpen_fiberwiseSierpinskiTopAt q.1.1)
        (isOpen_fiberwiseSierpinskiTopAt q.1.2)
  · exact IsPi0Two.iInter_nat fun k ↦
      IsPi0Two.himp_of_isOpen (isOpen_fiberwiseSierpinskiTopAt (Nat.unpair k).2)
        (isOpen_biUnion fun m _ ↦ isOpen_fiberwiseSierpinskiTopAt m)
  · exact IsPi0Two.iInter_countable fun q ↦
      IsPi0Two.himp_of_isOpen (isOpen_fiberwiseSierpinskiTopAt q.1.1)
        ((hV_open q.1.2).prod isOpen_univ)
  · exact IsPi0Two.iInter_countable fun q ↦
      IsPi0Two.himp_of_isOpen
        (((hV_open q.1).prod isOpen_univ).inter (isOpen_fiberwiseSierpinskiTopAt q.2))
        (isOpen_biUnion fun n _ ↦ isOpen_fiberwiseSierpinskiTopAt n)

end FiberwiseLowerPowerspace
end QuasiPolishRange

namespace FiberwiseLowerPowerspace

/-- Positive non-vacuity witness on `[Nontrivial]` Sierpiński space `Prop`: the fiberwise lower
powerspace of `id : Prop → Prop` is quasi-Polish. -/
theorem isQuasiPolishSpace_id_prop :
    IsQuasiPolishSpace (FiberwiseLowerPowerspace (id : Prop → Prop)) :=
  isQuasiPolishSpace continuous_id

/-- Negative separation witness on `[Nontrivial]` `Bool`: when `Bool` carries the indiscrete
topology `⊤`, `FiberwiseLowerPowerspace (id : Bool → Bool)` is not quasi-Polish. -/
theorem not_isQuasiPolishSpace_id_top_bool :
    ¬ @IsQuasiPolishSpace (@FiberwiseLowerPowerspace Bool Bool ⊤ id)
      (@instTopologicalSpace Bool Bool ⊤ ⊤ id) := by
  let instBool : TopologicalSpace Bool := ⊤
  intro hqp
  have instT0 : T0Space Bool := (t0Space_iff (id : Bool → Bool)).mp hqp.t0Space
  have hins : Inseparable true false := inseparable_iff_forall_isOpen.mpr fun U hU ↦ by
    rw [isOpen_top_iff] at hU
    rcases hU with rfl | rfl <;> simp only [mem_empty_iff_false, mem_univ]
  exact Bool.noConfusion hins.eq

end FiberwiseLowerPowerspace
end PaperLib.TopologicalSpace
