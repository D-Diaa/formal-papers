/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Topology
public import PaperLib.Combinatorics.SimpleGraph.Tangle.CriticalVertex
public import PaperLib.Topology.Compactification.Basic

/-!
# Diestel's Tangle Compactification and Combinatorial End Compactification

This module constructs Diestel's tangle compactification $|G|_\Theta = G \sqcup \Theta$
(`SimpleGraph.TangleCompactification G`) of an arbitrary simple graph `G : SimpleGraph V`
(with no topological assumptions on `V`), proves its compactification properties, identifies
it with the combinatorial Freudenthal end compactification $|G| = G \sqcup \Omega$
(`SimpleGraph.EndCompactification G`) for locally finite connected graphs, characterizes
Hausdorffness of $|G|_\Theta$ by local finiteness of `G`, and proves that the edge-interior-free
subspace $|G|_\Theta \setminus \mathring{E}$ (`SimpleGraph.VertexTangleSpace G`) is always
compact Hausdorff.

## Main declarations

* Tangle regions, basic opens, and topology of $|G|_\Theta$:
  `SimpleGraph.TangleCompactification`, `SimpleGraph.tangleCompInl`, `SimpleGraph.tangleCompInr`,
  `SimpleGraph.oneComplexTangleRegion`, `SimpleGraph.oneComplexTangleRegion_eq_subcomplex_sdiff`,
  `SimpleGraph.oneComplexTangleRegion_eq_compl_subcomplex`, `SimpleGraph.tangleCompBasicOpen`,
  `SimpleGraph.tangleCompactificationSubbasis`,
  `SimpleGraph.instTopologicalSpaceTangleCompactification`,
  `SimpleGraph.isTopologicalBasis_tangleCompactificationSubbasis`,
  `SimpleGraph.isOpen_tangleCompBasicOpen`, `SimpleGraph.isOpen_image_tangleCompInl`
* Compactification properties and remainder:
  `SimpleGraph.isOpenEmbedding_tangleCompInl`, `SimpleGraph.denseRange_tangleCompInl`,
  `SimpleGraph.isDenseEmbedding_tangleCompInl`, `SimpleGraph.isClosedEmbedding_tangleCompInr`,
  `SimpleGraph.tangleCompRemainderHomeomorph`,
  `SimpleGraph.instCompactSpaceTangleCompactification`,
  `SimpleGraph.totallyDisconnectedSpace_tangleCompRemainder`
* Combinatorial end compactification $|G|$ and locally finite coincidence:
  `SimpleGraph.endCylinder`, `SimpleGraph.instTopologicalSpaceGraphEnd`,
  `SimpleGraph.EndCompactification`, `SimpleGraph.endCompInl`, `SimpleGraph.endCompInr`,
  `SimpleGraph.endCompBasicOpen`, `SimpleGraph.instTopologicalSpaceEndCompactification`,
  `SimpleGraph.endHomeomorphInfTangleOfLocallyFinite`,
  `SimpleGraph.tangleCompHomeomorphEndCompOfLocallyFinite`
* Hausdorffness, $|G|_\Theta \setminus \mathring{E}$, and witnesses:
  `SimpleGraph.t2Space_tangleCompactification_of_locallyFinite`,
  `SimpleGraph.isHausdorffCompactification_tangleCompInl_of_locallyFinite`,
  `SimpleGraph.t2Space_tangleCompactification_iff_locallyFinite`,
  `SimpleGraph.VertexTangleSpace`, `SimpleGraph.isClosed_compl_innerEdgeSet_tangleComp`,
  `SimpleGraph.instCompactSpaceVertexTangleSpace`, `SimpleGraph.instT2SpaceVertexTangleSpace`,
  witnesses on `SimpleGraph.hasse ℤ` and `SimpleGraph.natStar`
-/

@[expose] public section

namespace SimpleGraph

noncomputable section

universe u

/-! ### 1. Carrier, Tangle Regions, and Topology of $|G|_\Theta$ -/

section TangleCompTopology

variable {V : Type u} (G : SimpleGraph V)

private lemma adj_of_mem_edgeSet {e : G.edgeSet} {u w : V}
    (hu : u ∈ e.1) (hw : w ∈ e.1) (hne : u ≠ w) : G.Adj u w := by
  have hother := Sym2.other_spec hu
  have hw' : w = Sym2.Mem.other hu := (Sym2.mem_iff.mp (hother.symm ▸ hw)).resolve_left hne.symm
  rw [← G.mem_edgeSet, hw', hother]; exact e.2

/-- Diestel's tangle compactification carrier $|G|_\Theta = G \sqcup \Theta$, formed as the
disjoint union of the topological 1-complex `G.OneComplex` and the tangle space `G.InfTangle`. -/
def TangleCompactification : Type u := G.OneComplex ⊕ G.InfTangle

/-- Canonical inclusion of `G.OneComplex` into `G.TangleCompactification`. -/
def tangleCompInl (x : G.OneComplex) : G.TangleCompactification := Sum.inl x

/-- Canonical inclusion of `G.InfTangle` into `G.TangleCompactification`. -/
def tangleCompInr (τ : G.InfTangle) : G.TangleCompactification := Sum.inr τ

/-- Case eliminator out of `G.TangleCompactification`. -/
def tangleCompElim {α : Sort*} (f : G.OneComplex → α) (g : G.InfTangle → α) :
    G.TangleCompactification → α := Sum.elim f g

lemma tangleCompactification_def : G.TangleCompactification = (G.OneComplex ⊕ G.InfTangle) := rfl

lemma tangleCompInl_def (x : G.OneComplex) : G.tangleCompInl x = Sum.inl x := rfl

lemma tangleCompInr_def (τ : G.InfTangle) : G.tangleCompInr τ = Sum.inr τ := rfl

@[simp, grind =] theorem tangleCompElim_inl {α : Sort*} (f : G.OneComplex → α)
    (g : G.InfTangle → α) (x : G.OneComplex) : G.tangleCompElim f g (G.tangleCompInl x) = f x := rfl

@[simp, grind =] theorem tangleCompElim_inr {α : Sort*} (f : G.OneComplex → α)
    (g : G.InfTangle → α) (τ : G.InfTangle) : G.tangleCompElim f g (G.tangleCompInr τ) = g τ := rfl

/-- Case-split eliminator for `SimpleGraph.TangleCompactification`. -/
@[elab_as_elim]
theorem tangleComp_ind {P : G.TangleCompactification → Prop}
    (hl : ∀ x : G.OneComplex, P (G.tangleCompInl x))
    (hr : ∀ τ : G.InfTangle, P (G.tangleCompInr τ)) (z : G.TangleCompactification) : P z :=
  Sum.casesOn z hl hr

/-- The inclusion `G.tangleCompInl` is injective. -/
theorem tangleCompInl_injective : Function.Injective G.tangleCompInl := Sum.inl_injective

/-- The inclusion `G.tangleCompInr` is injective. -/
theorem tangleCompInr_injective : Function.Injective G.tangleCompInr := Sum.inr_injective

@[simp, grind =] theorem tangleCompInl_inj {x y : G.OneComplex} :
    G.tangleCompInl x = G.tangleCompInl y ↔ x = y := G.tangleCompInl_injective.eq_iff

@[simp, grind =] theorem tangleCompInr_inj {τ₁ τ₂ : G.InfTangle} :
    G.tangleCompInr τ₁ = G.tangleCompInr τ₂ ↔ τ₁ = τ₂ := G.tangleCompInr_injective.eq_iff

@[simp] theorem tangleCompInl_ne_tangleCompInr {x : G.OneComplex} {τ : G.InfTangle} :
    G.tangleCompInl x ≠ G.tangleCompInr τ := Sum.inl_ne_inr

@[simp] theorem tangleCompInr_ne_tangleCompInl {τ : G.InfTangle} {x : G.OneComplex} :
    G.tangleCompInr τ ≠ G.tangleCompInl x := Sum.inr_ne_inl

@[simp] theorem preimage_tangleCompInl_image_tangleCompInl (s : Set G.OneComplex) :
    G.tangleCompInl ⁻¹' (G.tangleCompInl '' s) = s := G.tangleCompInl_injective.preimage_image s

@[simp] theorem preimage_tangleCompInr_image_tangleCompInl (s : Set G.OneComplex) :
    G.tangleCompInr ⁻¹' (G.tangleCompInl '' s) = ∅ := by ext τ; simp

/-- The complement of `Set.range G.tangleCompInl` is `Set.range G.tangleCompInr`. -/
theorem compl_range_tangleCompInl :
    (Set.range G.tangleCompInl)ᶜ = Set.range G.tangleCompInr :=
  Set.isCompl_range_inl_range_inr.compl_eq

/-- Every tangle point `G.tangleCompInr τ` lies outside `Set.range G.tangleCompInl`. -/
theorem tangleCompInr_notMem_range_tangleCompInl (τ : G.InfTangle) :
    G.tangleCompInr τ ∉ Set.range G.tangleCompInl := fun ⟨_, hx⟩ ↦
  G.tangleCompInl_ne_tangleCompInr hx

/-- The 1-complex part $\bigcup \mathcal{C} \cup \mathring{E}(X, \bigcup \mathcal{C})$ of a
tangle neighborhood associated to a finite vertex set $X$ and a family
$\mathcal{C} \subseteq \mathcal{C}_X$ of components of $G - X$. -/
def oneComplexTangleRegion (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    Set G.OneComplex :=
  G.subcomplex (G.compUnion 𝒞) ∪ G.innerEdges (G.cutEdgeSet (X : Set V) (G.compUnion 𝒞))

lemma oneComplexTangleRegion_def (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.oneComplexTangleRegion X 𝒞 =
      G.subcomplex (G.compUnion 𝒞) ∪ G.innerEdges (G.cutEdgeSet (X : Set V) (G.compUnion 𝒞)) := rfl

@[simp, grind =] theorem vertexMap_mem_oneComplexTangleRegion_iff {X : Finset V}
    {𝒞 : Set (G.ComponentCompl (X : Set V))} {v : V} :
    G.vertexMap v ∈ G.oneComplexTangleRegion X 𝒞 ↔ v ∈ G.compUnion 𝒞 := by
  simp [oneComplexTangleRegion_def]

/-- An interior edge point `G.edgeMap e t` ($0 < t < 1$) belongs to
`G.oneComplexTangleRegion X 𝒞` iff at least one endpoint of `e` lies in $V[\mathcal{C}]$. -/
theorem edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff {X : Finset V}
    {𝒞 : Set (G.ComponentCompl (X : Set V))} {e : G.edgeSet} {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    G.edgeMap e t ∈ G.oneComplexTangleRegion X 𝒞 ↔ ∃ v ∈ e.1, v ∈ G.compUnion 𝒞 := by
  rw [oneComplexTangleRegion_def, Set.mem_union, G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht,
    G.edgeMap_mem_innerEdges_iff, G.mem_cutEdgeSet_iff]
  refine ⟨fun h ↦ h.elim (fun hall ↦ ⟨G.defaultOrientation.src e, G.defaultOrientation.src_mem e,
    hall _ (G.defaultOrientation.src_mem e)⟩) (fun ⟨⟨u, _, v, hv, heq⟩, _⟩ ↦
      ⟨v, heq ▸ Sym2.mem_mk_right u v, hv⟩), fun ⟨v, hve, hvC⟩ ↦ ?_⟩
  let u : V := Sym2.Mem.other hve
  have hmk : s(v, u) = e.1 := Sym2.other_spec hve
  have hadj : G.Adj v u := by rw [← G.mem_edgeSet, hmk]; exact e.2
  by_cases huX : u ∈ (X : Set V)
  · exact Or.inr ⟨⟨u, huX, v, hvC, hmk.symm.trans Sym2.eq_swap⟩, ht⟩
  · left
    obtain ⟨C, hC, hvC'⟩ := (mem_compUnion_iff G).mp hvC
    have huC : u ∈ G.compUnion 𝒞 :=
      (mem_compUnion_iff G).mpr ⟨C, hC, ComponentCompl.mem_of_adj v u hvC' huX hadj⟩
    intro w hw; rw [← hmk, Sym2.mem_iff] at hw
    exact hw.elim (fun h ↦ h ▸ hvC) (fun h ↦ h ▸ huC)

/-- Exact subcomplex-difference description:
$\bigcup \mathcal{C} \cup \mathring{E}(X, \bigcup \mathcal{C}) =
G[X \cup V[\mathcal{C}]] \setminus G[X]$. -/
theorem oneComplexTangleRegion_eq_subcomplex_sdiff (X : Finset V)
    (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.oneComplexTangleRegion X 𝒞 =
      G.subcomplex ((X : Set V) ∪ G.compUnion 𝒞) \ G.subcomplex (X : Set V) := by
  ext x; induction x using G.oneComplex_ind with
  | hv v =>
    simp only [vertexMap_mem_oneComplexTangleRegion_iff, Set.mem_sdiff,
      vertexMap_mem_subcomplex_iff, Set.mem_union]
    exact ⟨fun hv ↦ ⟨Or.inr hv, Set.disjoint_left.mp (compUnion_disjoint_finset 𝒞) hv⟩,
      fun ⟨hor, hnot⟩ ↦ hor.resolve_left hnot⟩
  | he e t ht =>
    rw [G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht, Set.mem_sdiff,
      G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht, G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht]
    refine ⟨fun ⟨v, hve, hvC⟩ ↦ ⟨fun w hw ↦ ?_, fun hall ↦
        Set.disjoint_left.mp (compUnion_disjoint_finset 𝒞) hvC (hall v hve)⟩,
      fun ⟨hall, hnot⟩ ↦ by
        push Not at hnot; obtain ⟨v, hve, hvX⟩ := hnot
        exact ⟨v, hve, (hall v hve).resolve_left hvX⟩⟩
    rcases eq_or_ne w v with rfl | hne
    · exact Or.inr hvC
    · by_cases hwX : w ∈ (X : Set V)
      · exact Or.inl hwX
      · obtain ⟨C, hC, hvC'⟩ := (mem_compUnion_iff G).mp hvC
        exact Or.inr ((mem_compUnion_iff G).mpr
          ⟨C, hC, ComponentCompl.mem_of_adj v w hvC' hwX (G.adj_of_mem_edgeSet hve hw hne.symm)⟩)

/-- Complement-subcomplex formula:
$\bigcup \mathcal{C} \cup \mathring{E}(X, \bigcup \mathcal{C}) =
(G[X \cup V[\mathcal{C}^c]])^c$. -/
theorem oneComplexTangleRegion_eq_compl_subcomplex (X : Finset V)
    (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.oneComplexTangleRegion X 𝒞 = (G.subcomplex ((X : Set V) ∪ G.compUnion 𝒞ᶜ))ᶜ := by
  ext x
  have hcompl : (X : Set V) ∪ G.compUnion 𝒞ᶜ = (G.compUnion 𝒞)ᶜ := by
    simpa [compl_compl] using union_compUnion_compl (G := G) (X := X) 𝒞ᶜ
  induction x using G.oneComplex_ind with
  | hv v => simp [hcompl]
  | he e t ht =>
    rw [G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht, Set.mem_compl_iff,
      G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht, hcompl]; simp

/-- Every tangle region `G.oneComplexTangleRegion X 𝒞` is open in `G.OneComplex`. -/
theorem isOpen_oneComplexTangleRegion (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    IsOpen (G.oneComplexTangleRegion X 𝒞) := by
  rw [G.oneComplexTangleRegion_eq_compl_subcomplex]; exact (G.isClosed_subcomplex _).isOpen_compl

@[simp] theorem oneComplexTangleRegion_empty (X : Finset V) : G.oneComplexTangleRegion X ∅ = ∅ := by
  ext x; induction x using G.oneComplex_ind with
  | hv v => simp
  | he e t ht => simp [G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht]

@[simp] theorem oneComplexTangleRegion_univ (X : Finset V) :
    G.oneComplexTangleRegion X Set.univ = (G.subcomplex (X : Set V))ᶜ := by
  rw [G.oneComplexTangleRegion_eq_compl_subcomplex, Set.compl_univ, compUnion_empty,
    Set.union_empty]

private lemma oneComplexTangleRegion_subset_of_compUnion_subset {X₁ X₂ : Finset V}
    {𝒞₁ : Set (G.ComponentCompl (X₁ : Set V))} {𝒞₂ : Set (G.ComponentCompl (X₂ : Set V))}
    (h : G.compUnion 𝒞₁ ⊆ G.compUnion 𝒞₂) :
    G.oneComplexTangleRegion X₁ 𝒞₁ ⊆ G.oneComplexTangleRegion X₂ 𝒞₂ := fun x hx ↦ by
  induction x using G.oneComplex_ind with
  | hv v =>
    exact G.vertexMap_mem_oneComplexTangleRegion_iff.mpr
      (h (G.vertexMap_mem_oneComplexTangleRegion_iff.mp hx))
  | he e t ht =>
    obtain ⟨v, hve, hv⟩ := (G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht).mp hx
    exact (G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht).mpr ⟨v, hve, h hv⟩

/-- Monotonicity of `G.oneComplexTangleRegion X` in the component family. -/
theorem oneComplexTangleRegion_mono {X : Finset V}
    {𝒞₁ 𝒞₂ : Set (G.ComponentCompl (X : Set V))} (h : 𝒞₁ ⊆ 𝒞₂) :
    G.oneComplexTangleRegion X 𝒞₁ ⊆ G.oneComplexTangleRegion X 𝒞₂ :=
  G.oneComplexTangleRegion_subset_of_compUnion_subset (compUnion_mono h)

/-- Pulling back a component family along a bonding map shrinks the tangle region. -/
theorem oneComplexTangleRegion_preimage_compBondMap_subset {X Y : Finset V} (h : X ⊆ Y)
    (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.oneComplexTangleRegion Y (G.compBondMap h ⁻¹' 𝒞) ⊆ G.oneComplexTangleRegion X 𝒞 :=
  G.oneComplexTangleRegion_subset_of_compUnion_subset
    (by rw [G.compUnion_preimage_compBondMap h 𝒞]; exact Set.sdiff_subset)

/-- `G.oneComplexTangleRegion X` preserves binary intersections. -/
theorem oneComplexTangleRegion_inter (X : Finset V)
    (𝒞₁ 𝒞₂ : Set (G.ComponentCompl (X : Set V))) :
    G.oneComplexTangleRegion X (𝒞₁ ∩ 𝒞₂) =
      G.oneComplexTangleRegion X 𝒞₁ ∩ G.oneComplexTangleRegion X 𝒞₂ := by
  refine Set.Subset.antisymm
    (Set.subset_inter (G.oneComplexTangleRegion_mono Set.inter_subset_left)
      (G.oneComplexTangleRegion_mono Set.inter_subset_right))
    fun x ⟨hx₁, hx₂⟩ ↦ ?_
  induction x using G.oneComplex_ind with
  | hv v =>
    rw [vertexMap_mem_oneComplexTangleRegion_iff, compUnion_inter]
    exact ⟨G.vertexMap_mem_oneComplexTangleRegion_iff.mp hx₁,
      G.vertexMap_mem_oneComplexTangleRegion_iff.mp hx₂⟩
  | he e t ht =>
    obtain ⟨u, hue, hu₁⟩ := (G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht).mp hx₁
    obtain ⟨w, hwe, hw₂⟩ := (G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht).mp hx₂
    rw [G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht]
    rcases eq_or_ne u w with rfl | hne
    · exact ⟨u, hue, by rw [compUnion_inter]; exact ⟨hu₁, hw₂⟩⟩
    · obtain ⟨C₁, hC₁, huC₁⟩ := (mem_compUnion_iff G).mp hu₁
      obtain ⟨C₂, hC₂, hwC₂⟩ := (mem_compUnion_iff G).mp hw₂
      have hwC₁ : w ∈ C₁ := ComponentCompl.mem_of_adj u w huC₁ (C₂.notMem_of_mem hwC₂)
        (G.adj_of_mem_edgeSet hue hwe hne)
      have hCeq : C₁ = C₂ :=
        ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨w, hwC₁, hwC₂⟩)
      exact ⟨u, hue, (mem_compUnion_iff G).mpr ⟨C₁, ⟨hC₁, hCeq ▸ hC₂⟩, huC₁⟩⟩

/-- `G.oneComplexTangleRegion X` distributes over unions of singleton component families. -/
theorem oneComplexTangleRegion_biUnion (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.oneComplexTangleRegion X 𝒞 = ⋃ C ∈ 𝒞, G.oneComplexTangleRegion X {C} := by
  ext x; induction x using G.oneComplex_ind with
  | hv v => simp [Set.mem_iUnion]
  | he e t ht =>
    simp only [G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht, Set.mem_iUnion,
      mem_compUnion_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨v, hve, C, hC, hvC⟩ ↦ ⟨C, hC, v, hve, C, rfl, hvC⟩,
      fun ⟨_, hC, v, hve, D, hDC, hvD⟩ ↦ ⟨v, hve, D, hDC ▸ hC, hvD⟩⟩

/-- The basic tangle open set $\mathcal{O}_{|G|_\Theta}(X, \mathcal{C}) =
\bigcup \mathcal{C} \cup \mathring{E}(X, \bigcup \mathcal{C}) \cup
\{\tau \in \Theta \mid \mathcal{C} \in U(\tau, X)\}$ in `G.TangleCompactification`. -/
def tangleCompBasicOpen (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    Set G.TangleCompactification :=
  G.tangleCompInl '' G.oneComplexTangleRegion X 𝒞 ∪
    G.tangleCompInr '' {τ : G.InfTangle | 𝒞 ∈ G.tangleUltrafilter τ X}

lemma tangleCompBasicOpen_def (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.tangleCompBasicOpen X 𝒞 =
      G.tangleCompInl '' G.oneComplexTangleRegion X 𝒞 ∪
        G.tangleCompInr '' {τ : G.InfTangle | 𝒞 ∈ G.tangleUltrafilter τ X} := rfl

@[simp, grind =] theorem tangleCompInl_mem_tangleCompBasicOpen_iff {X : Finset V}
    {𝒞 : Set (G.ComponentCompl (X : Set V))} {x : G.OneComplex} :
    G.tangleCompInl x ∈ G.tangleCompBasicOpen X 𝒞 ↔ x ∈ G.oneComplexTangleRegion X 𝒞 := by
  simp [tangleCompBasicOpen_def]

@[simp, grind =] theorem tangleCompInr_mem_tangleCompBasicOpen_iff {X : Finset V}
    {𝒞 : Set (G.ComponentCompl (X : Set V))} {τ : G.InfTangle} :
    G.tangleCompInr τ ∈ G.tangleCompBasicOpen X 𝒞 ↔ 𝒞 ∈ G.tangleUltrafilter τ X := by
  simp [tangleCompBasicOpen_def]

@[simp] theorem preimage_tangleCompInl_tangleCompBasicOpen (X : Finset V)
    (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.tangleCompInl ⁻¹' G.tangleCompBasicOpen X 𝒞 = G.oneComplexTangleRegion X 𝒞 := by ext x; simp

@[simp] theorem preimage_tangleCompInr_tangleCompBasicOpen (X : Finset V)
    (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.tangleCompInr ⁻¹' G.tangleCompBasicOpen X 𝒞 =
      {τ : G.InfTangle | 𝒞 ∈ G.tangleUltrafilter τ X} := by ext τ; simp

@[simp] theorem tangleCompBasicOpen_empty (X : Finset V) : G.tangleCompBasicOpen X ∅ = ∅ := by
  ext z; induction z using G.tangleComp_ind with
  | hl x => simp
  | hr τ =>
    simp only [tangleCompInr_mem_tangleCompBasicOpen_iff, Set.mem_empty_iff_false, iff_false]
    exact Filter.empty_notMem _

/-- Monotonicity of `G.tangleCompBasicOpen X` in the component family. -/
theorem tangleCompBasicOpen_mono {X : Finset V} {𝒞₁ 𝒞₂ : Set (G.ComponentCompl (X : Set V))}
    (h : 𝒞₁ ⊆ 𝒞₂) : G.tangleCompBasicOpen X 𝒞₁ ⊆ G.tangleCompBasicOpen X 𝒞₂ := fun z hz ↦ by
  induction z using G.tangleComp_ind with
  | hl x =>
    exact G.tangleCompInl_mem_tangleCompBasicOpen_iff.mpr
      (G.oneComplexTangleRegion_mono h (G.tangleCompInl_mem_tangleCompBasicOpen_iff.mp hz))
  | hr τ =>
    exact G.tangleCompInr_mem_tangleCompBasicOpen_iff.mpr
      (Filter.mem_of_superset (G.tangleCompInr_mem_tangleCompBasicOpen_iff.mp hz) h)

/-- `G.tangleCompBasicOpen X` preserves binary intersections. -/
theorem tangleCompBasicOpen_inter (X : Finset V) (𝒞₁ 𝒞₂ : Set (G.ComponentCompl (X : Set V))) :
    G.tangleCompBasicOpen X (𝒞₁ ∩ 𝒞₂) =
      G.tangleCompBasicOpen X 𝒞₁ ∩ G.tangleCompBasicOpen X 𝒞₂ := by
  ext z; induction z using G.tangleComp_ind with
  | hl x => simp [G.oneComplexTangleRegion_inter]
  | hr τ =>
    simp only [tangleCompInr_mem_tangleCompBasicOpen_iff, Set.mem_inter_iff]
    exact Filter.inter_mem_iff

/-- Disjoint component families at the same separator yield disjoint basic tangle opens. -/
theorem disjoint_tangleCompBasicOpen {X : Finset V} {𝒞₁ 𝒞₂ : Set (G.ComponentCompl (X : Set V))}
    (h : Disjoint 𝒞₁ 𝒞₂) :
    Disjoint (G.tangleCompBasicOpen X 𝒞₁) (G.tangleCompBasicOpen X 𝒞₂) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← G.tangleCompBasicOpen_inter,
    Set.disjoint_iff_inter_eq_empty.mp h, G.tangleCompBasicOpen_empty]

/-- Pulling back a component family along a bonding map shrinks the basic tangle open. -/
theorem tangleCompBasicOpen_preimage_compBondMap_subset {X Y : Finset V} (h : X ⊆ Y)
    (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    G.tangleCompBasicOpen Y (G.compBondMap h ⁻¹' 𝒞) ⊆ G.tangleCompBasicOpen X 𝒞 := fun z hz ↦ by
  induction z using G.tangleComp_ind with
  | hl x =>
    exact G.tangleCompInl_mem_tangleCompBasicOpen_iff.mpr
      (G.oneComplexTangleRegion_preimage_compBondMap_subset h 𝒞
        (G.tangleCompInl_mem_tangleCompBasicOpen_iff.mp hz))
  | hr τ =>
    rw [tangleCompInr_mem_tangleCompBasicOpen_iff] at hz ⊢
    rw [← G.tangleUltrafilter_bond τ h, mem_ultrafilterBondMap_iff]; exact hz

/-- The generating family of open sets for Diestel's tangle compactification $|G|_\Theta$,
consisting of images of open sets of `G.OneComplex` and basic tangle opens
`G.tangleCompBasicOpen X 𝒞`. -/
def tangleCompactificationSubbasis : Set (Set G.TangleCompactification) :=
  {s | ∃ U : Set G.OneComplex, IsOpen U ∧ s = G.tangleCompInl '' U} ∪
    {s | ∃ (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))),
      s = G.tangleCompBasicOpen X 𝒞}

lemma tangleCompactificationSubbasis_def :
    G.tangleCompactificationSubbasis =
      {s | ∃ U : Set G.OneComplex, IsOpen U ∧ s = G.tangleCompInl '' U} ∪
        {s | ∃ (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))),
          s = G.tangleCompBasicOpen X 𝒞} := rfl

/-- Diestel's tangle compactification topology on `G.TangleCompactification`. -/
instance instTopologicalSpaceTangleCompactification :
    TopologicalSpace G.TangleCompactification :=
  TopologicalSpace.generateFrom G.tangleCompactificationSubbasis

private lemma isOpen_preimage_tangleCompInl_of_mem_subbasis {s : Set G.TangleCompactification}
    (hs : s ∈ G.tangleCompactificationSubbasis) : IsOpen (G.tangleCompInl ⁻¹' s) := by
  rcases hs with ⟨U, hU, rfl⟩ | ⟨X, 𝒞, rfl⟩
  · simpa using hU
  · simpa using G.isOpen_oneComplexTangleRegion X 𝒞

/-- The generating family `G.tangleCompactificationSubbasis` is a topological basis for
`G.TangleCompactification`. -/
theorem isTopologicalBasis_tangleCompactificationSubbasis :
    TopologicalSpace.IsTopologicalBasis G.tangleCompactificationSubbasis where
  exists_subset_inter := fun t₁ ht₁ t₂ ht₂ z ⟨hz₁, hz₂⟩ ↦ by
    induction z using G.tangleComp_ind with
    | hl x =>
      let U : Set G.OneComplex := G.tangleCompInl ⁻¹' (t₁ ∩ t₂)
      exact ⟨G.tangleCompInl '' U, Or.inl ⟨U,
        (G.isOpen_preimage_tangleCompInl_of_mem_subbasis ht₁).inter
          (G.isOpen_preimage_tangleCompInl_of_mem_subbasis ht₂), rfl⟩,
        ⟨x, ⟨hz₁, hz₂⟩, rfl⟩, Set.image_preimage_subset _ _⟩
    | hr τ =>
      classical
      rcases ht₁ with ⟨_, _, rfl⟩ | ⟨X₁, 𝒞₁, rfl⟩
      · rcases hz₁ with ⟨_, _, hx⟩; exact absurd hx G.tangleCompInl_ne_tangleCompInr
      rcases ht₂ with ⟨_, _, rfl⟩ | ⟨X₂, 𝒞₂, rfl⟩
      · rcases hz₂ with ⟨_, _, hx⟩; exact absurd hx G.tangleCompInl_ne_tangleCompInr
      let Y : Finset V := X₁ ∪ X₂
      let 𝒟₁ : Set (G.ComponentCompl (Y : Set V)) := G.compBondMap Finset.subset_union_left ⁻¹' 𝒞₁
      let 𝒟₂ : Set (G.ComponentCompl (Y : Set V)) := G.compBondMap Finset.subset_union_right ⁻¹' 𝒞₂
      refine ⟨G.tangleCompBasicOpen Y (𝒟₁ ∩ 𝒟₂), Or.inr ⟨Y, 𝒟₁ ∩ 𝒟₂, rfl⟩, ?_, ?_⟩
      · rw [tangleCompInr_mem_tangleCompBasicOpen_iff] at hz₁ hz₂ ⊢
        refine Filter.inter_mem ?_ ?_
        · change G.compBondMap Finset.subset_union_left ⁻¹' 𝒞₁ ∈ G.tangleUltrafilter τ Y
          rwa [← mem_ultrafilterBondMap_iff, G.tangleUltrafilter_bond τ Finset.subset_union_left]
        · change G.compBondMap Finset.subset_union_right ⁻¹' 𝒞₂ ∈ G.tangleUltrafilter τ Y
          rwa [← mem_ultrafilterBondMap_iff, G.tangleUltrafilter_bond τ Finset.subset_union_right]
      · rw [G.tangleCompBasicOpen_inter]
        exact Set.inter_subset_inter
          (G.tangleCompBasicOpen_preimage_compBondMap_subset Finset.subset_union_left 𝒞₁)
          (G.tangleCompBasicOpen_preimage_compBondMap_subset Finset.subset_union_right 𝒞₂)
  sUnion_eq := by
    ext z; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    induction z using G.tangleComp_ind with
    | hl x =>
      exact ⟨G.tangleCompInl '' Set.univ, Or.inl ⟨Set.univ, isOpen_univ, rfl⟩, ⟨x, trivial, rfl⟩⟩
    | hr τ =>
      exact ⟨G.tangleCompBasicOpen ∅ Set.univ, Or.inr ⟨∅, Set.univ, rfl⟩,
        G.tangleCompInr_mem_tangleCompBasicOpen_iff.mpr Filter.univ_mem⟩
  eq_generateFrom := rfl

/-- Every basic tangle open `G.tangleCompBasicOpen X 𝒞` is open in `G.TangleCompactification`. -/
theorem isOpen_tangleCompBasicOpen (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))) :
    IsOpen (G.tangleCompBasicOpen X 𝒞) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨X, 𝒞, rfl⟩)

/-- The canonical inclusion `G.tangleCompInl` is continuous. -/
@[continuity, fun_prop]
theorem continuous_tangleCompInl : Continuous G.tangleCompInl :=
  continuous_generateFrom_iff.mpr fun _ hs ↦ G.isOpen_preimage_tangleCompInl_of_mem_subbasis hs

/-- The image of `U ⊆ G.OneComplex` under `G.tangleCompInl` is open iff `U` is open. -/
@[simp] theorem isOpen_image_tangleCompInl {U : Set G.OneComplex} :
    IsOpen (G.tangleCompInl '' U) ↔ IsOpen U :=
  ⟨fun h ↦ by simpa using h.preimage G.continuous_tangleCompInl,
   fun hU ↦ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)⟩

/-- Explicit characterization of open sets in `G.TangleCompactification`. -/
theorem isOpen_tangleCompactification_iff {s : Set G.TangleCompactification} :
    IsOpen s ↔
      IsOpen (G.tangleCompInl ⁻¹' s) ∧
        ∀ τ : G.InfTangle, G.tangleCompInr τ ∈ s →
          ∃ (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))),
            𝒞 ∈ G.tangleUltrafilter τ X ∧ G.tangleCompBasicOpen X 𝒞 ⊆ s := by
  refine ⟨fun hs ↦ ⟨hs.preimage G.continuous_tangleCompInl, fun τ hτ ↦ ?_⟩, fun ⟨hU, hτ⟩ ↦ ?_⟩
  · obtain ⟨B, hB, hτB, hBs⟩ :=
      G.isTopologicalBasis_tangleCompactificationSubbasis.exists_subset_of_mem_open hτ hs
    rcases hB with ⟨_, _, rfl⟩ | ⟨X, 𝒞, rfl⟩
    · rcases hτB with ⟨_, _, hx⟩; exact absurd hx G.tangleCompInl_ne_tangleCompInr
    · exact ⟨X, 𝒞, G.tangleCompInr_mem_tangleCompBasicOpen_iff.mp hτB, hBs⟩
  · rw [isOpen_iff_forall_mem_open]
    intro z hz; induction z using G.tangleComp_ind with
    | hl x =>
      exact ⟨G.tangleCompInl '' (G.tangleCompInl ⁻¹' s),
        Set.image_preimage_subset _ _, G.isOpen_image_tangleCompInl.mpr hU, ⟨x, hz, rfl⟩⟩
    | hr τ =>
      obtain ⟨X, 𝒞, h𝒞, hsub⟩ := hτ τ hz
      exact ⟨G.tangleCompBasicOpen X 𝒞, hsub, G.isOpen_tangleCompBasicOpen X 𝒞,
        G.tangleCompInr_mem_tangleCompBasicOpen_iff.mpr h𝒞⟩

end TangleCompTopology

/-! ### 2. Compactification Properties and Remainder of $|G|_\Theta$ -/

section TangleCompProperties

variable {V : Type u} (G : SimpleGraph V)

/-- The canonical inclusion `G.tangleCompInl` is an open map. -/
theorem isOpenMap_tangleCompInl : IsOpenMap G.tangleCompInl :=
  fun _ hU ↦ G.isOpen_image_tangleCompInl.mpr hU

/-- The canonical inclusion `G.tangleCompInl : G.OneComplex → G.TangleCompactification` is an open
topological embedding. -/
theorem isOpenEmbedding_tangleCompInl : Topology.IsOpenEmbedding G.tangleCompInl :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    G.continuous_tangleCompInl G.tangleCompInl_injective G.isOpenMap_tangleCompInl

/-- The 1-complex `G.OneComplex` is dense in `G.TangleCompactification`. -/
theorem denseRange_tangleCompInl : DenseRange G.tangleCompInl := by
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun z ↦ mem_closure_iff.mpr fun o ho hzo ↦ ?_
  induction z using G.tangleComp_ind with
  | hl x => exact ⟨G.tangleCompInl x, hzo, Set.mem_range_self x⟩
  | hr τ =>
    obtain ⟨X, 𝒞, h𝒞, hsub⟩ := (G.isOpen_tangleCompactification_iff.mp ho).2 τ hzo
    obtain ⟨v, hv⟩ := (compUnion_infinite_of_mem_tangleUltrafilter h𝒞).nonempty
    exact ⟨G.tangleCompInl (G.vertexMap v),
      hsub (G.tangleCompInl_mem_tangleCompBasicOpen_iff.mpr
        (G.vertexMap_mem_oneComplexTangleRegion_iff.mpr hv)), Set.mem_range_self _⟩

/-- The canonical inclusion `G.tangleCompInl : G.OneComplex → G.TangleCompactification` is a dense
topological embedding. -/
theorem isDenseEmbedding_tangleCompInl : IsDenseEmbedding G.tangleCompInl :=
  { G.isOpenEmbedding_tangleCompInl.isEmbedding with dense := G.denseRange_tangleCompInl }

/-- The canonical inclusion `G.tangleCompInr : G.InfTangle → G.TangleCompactification` is
continuous. -/
@[continuity, fun_prop]
theorem continuous_tangleCompInr : Continuous G.tangleCompInr :=
  continuous_generateFrom_iff.mpr fun _ hs ↦ by
    rcases hs with ⟨_, _, rfl⟩ | ⟨X, 𝒞, rfl⟩
    · simp
    · simpa using G.isOpen_tangleBasicOpen X 𝒞

/-- Every open neighborhood of an $\aleph_0$-tangle $\tau$ in `G.InfTangle` contains a basic
tangle cylinder $\{\tau' \mid \mathcal{C} \in U(\tau', X)\}$. -/
theorem exists_tangleBasicOpen_subset_of_isOpen {W : Set G.InfTangle} (hW : IsOpen W)
    {τ : G.InfTangle} (hτ : τ ∈ W) :
    ∃ (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))),
      𝒞 ∈ G.tangleUltrafilter τ X ∧ {τ' : G.InfTangle | 𝒞 ∈ G.tangleUltrafilter τ' X} ⊆ W := by
  classical
  have hW_lim : IsOpen (G.infTangleHomeomorphUltrafilterLim.symm ⁻¹' W) :=
    hW.preimage G.infTangleHomeomorphUltrafilterLim.continuous_symm
  obtain ⟨V₀, hV₀_open, hV₀_eq⟩ := isOpen_induced_iff.mp hW_lim
  have hmem : (G.infTangleToUltrafilterLim τ).1 ∈ V₀ := by
    have : G.infTangleToUltrafilterLim τ ∈ G.infTangleHomeomorphUltrafilterLim.symm ⁻¹' W := by
      simpa using hτ
    rwa [← hV₀_eq] at this
  obtain ⟨I, U, hU, hpi⟩ := isOpen_pi_iff.mp hV₀_open _ hmem
  have hex : ∀ X ∈ I, ∃ 𝒞 : Set (G.ComponentCompl (X : Set V)),
      𝒞 ∈ G.tangleUltrafilter τ X ∧
        {u : Ultrafilter (G.ComponentCompl (X : Set V)) | 𝒞 ∈ u} ⊆ U X := fun X hX ↦ by
    obtain ⟨_, ⟨𝒞, rfl⟩, hτB, hBU⟩ :=
      ultrafilterBasis_is_basis.exists_subset_of_mem_open (hU X hX).2 (hU X hX).1
    exact ⟨𝒞, hτB, hBU⟩
  choose 𝒞 h𝒞_mem h𝒞_sub using hex
  let Y : Finset V := I.biUnion id
  let 𝒟 : Set (G.ComponentCompl (Y : Set V)) :=
    ⋂ X ∈ I, if hX : X ∈ I then
      G.compBondMap (Finset.subset_biUnion_of_mem id hX) ⁻¹' 𝒞 X hX else Set.univ
  refine ⟨Y, 𝒟, ?_, fun τ' hτ' ↦ ?_⟩
  · change 𝒟 ∈ (G.tangleUltrafilter τ Y : Filter _)
    refine (Filter.biInter_finset_mem I).mpr fun X hX ↦ ?_
    simp only [hX, ↓reduceDIte]
    change G.compBondMap (Finset.subset_biUnion_of_mem id hX) ⁻¹' 𝒞 X hX ∈ G.tangleUltrafilter τ Y
    rw [← mem_ultrafilterBondMap_iff, G.tangleUltrafilter_bond τ]; exact h𝒞_mem X hX
  · have hmem' : (G.infTangleToUltrafilterLim τ').1 ∈ V₀ := by
      refine hpi fun X hX ↦ h𝒞_sub X hX ?_
      have hX' : X ∈ I := hX
      change 𝒞 X hX' ∈ G.tangleUltrafilter τ' (id X)
      rw [← G.tangleUltrafilter_bond τ' (Finset.subset_biUnion_of_mem id hX'),
        mem_ultrafilterBondMap_iff]
      exact Filter.mem_of_superset hτ' ((Set.biInter_subset_of_mem hX').trans (by simp [hX']))
    have hpre : G.infTangleToUltrafilterLim τ' ∈
        G.infTangleHomeomorphUltrafilterLim.symm ⁻¹' W := by rwa [← hV₀_eq]
    simpa using hpre

/-- The canonical inclusion `G.tangleCompInr : G.InfTangle → G.TangleCompactification` is a closed
topological embedding. -/
theorem isClosedEmbedding_tangleCompInr : Topology.IsClosedEmbedding G.tangleCompInr := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    G.continuous_tangleCompInr G.tangleCompInr_injective fun F hF ↦ ?_
  suffices IsOpen ((G.tangleCompInr '' F)ᶜ : Set G.TangleCompactification) from
    isOpen_compl_iff.mp this
  rw [G.isOpen_tangleCompactification_iff]
  refine ⟨by have hpre : G.tangleCompInl ⁻¹' (G.tangleCompInr '' F)ᶜ = Set.univ := by ext x; simp
             exact hpre ▸ isOpen_univ, fun τ hτ ↦ ?_⟩
  obtain ⟨X, 𝒞, h𝒞, hsub⟩ :=
    G.exists_tangleBasicOpen_subset_of_isOpen hF.isOpen_compl (fun h ↦ hτ ⟨τ, h, rfl⟩)
  exact ⟨X, 𝒞, h𝒞, fun _ hz ⟨_, hτ'F, heq⟩ ↦
    hsub (G.tangleCompInr_mem_tangleCompBasicOpen_iff.mp (heq ▸ hz)) hτ'F⟩

/-- Canonical homeomorphism between the tangle space `G.InfTangle` and the compactification
remainder `(Set.range G.tangleCompInl)ᶜ` in `G.TangleCompactification`. -/
def tangleCompRemainderHomeomorph :
    G.InfTangle ≃ₜ ↥(Set.range G.tangleCompInl : Set G.TangleCompactification)ᶜ :=
  G.isClosedEmbedding_tangleCompInr.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr G.compl_range_tangleCompInl.symm)

@[simp, grind =] theorem tangleCompRemainderHomeomorph_apply (τ : G.InfTangle) :
    ((G.tangleCompRemainderHomeomorph τ :
      ↥(Set.range G.tangleCompInl : Set G.TangleCompactification)ᶜ) :
      G.TangleCompactification) = G.tangleCompInr τ := rfl

@[simp, grind =] theorem tangleCompRemainderHomeomorph_symm_apply (τ : G.InfTangle) :
    G.tangleCompRemainderHomeomorph.symm
      ⟨G.tangleCompInr τ, G.tangleCompInr_notMem_range_tangleCompInl τ⟩ = τ :=
  G.tangleCompRemainderHomeomorph.symm_apply_apply τ

/-- The remainder `(Set.range G.tangleCompInl)ᶜ` of `G.TangleCompactification` is totally
disconnected. -/
theorem totallyDisconnectedSpace_tangleCompRemainder :
    TotallyDisconnectedSpace ↥(Set.range G.tangleCompInl : Set G.TangleCompactification)ᶜ := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro z
  refine Set.Subset.antisymm (fun z' hz' ↦ ?_) (Set.singleton_subset_iff.mpr mem_connectedComponent)
  have hmap := G.tangleCompRemainderHomeomorph.symm.continuous.mapsTo_connectedComponent z hz'
  rw [connectedComponent_eq_singleton] at hmap
  exact Set.mem_singleton_iff.mpr
    (G.tangleCompRemainderHomeomorph.symm.injective (Set.mem_singleton_iff.mp hmap))

/-- Diestel's tangle compactification `G.TangleCompactification` is compact for every simple graph
`G`. -/
instance instCompactSpaceTangleCompactification : CompactSpace G.TangleCompactification := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} O hO hcov ↦ ?_⟩
  have hex : ∀ τ : G.InfTangle, ∃ (i : ι) (X : Finset V) (𝒞 : Set (G.ComponentCompl (X : Set V))),
      𝒞 ∈ G.tangleUltrafilter τ X ∧ G.tangleCompBasicOpen X 𝒞 ⊆ O i := fun τ ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (G.tangleCompInr τ)))
    obtain ⟨X, 𝒞, h𝒞, hsub⟩ := (G.isOpen_tangleCompactification_iff.mp (hO i)).2 τ hi
    exact ⟨i, X, 𝒞, h𝒞, hsub⟩
  choose idx Xf 𝒞f h𝒞f hsubf using hex
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun τ ↦ {τ' : G.InfTangle | 𝒞f τ ∈ G.tangleUltrafilter τ' (Xf τ)})
    (fun τ ↦ G.isOpen_tangleBasicOpen (Xf τ) (𝒞f τ))
    (fun τ _ ↦ Set.mem_iUnion.mpr ⟨τ, h𝒞f τ⟩)
  let X : Finset V := F.biUnion Xf
  let 𝒟 : Set (G.ComponentCompl (X : Set V)) :=
    (⋃ (τ : G.InfTangle) (hτ : τ ∈ F),
      G.compBondMap (Finset.subset_biUnion_of_mem Xf hτ) ⁻¹' 𝒞f τ)ᶜ
  have h𝒟_fin : (G.compUnion 𝒟).Finite := by
    by_contra hinf
    obtain ⟨τ₀, hτ₀⟩ := exists_infTangle_mem_tangleUltrafilter hinf
    obtain ⟨τ, hτF, hτ₀_mem⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ τ₀))
    have hpull : G.compBondMap (Finset.subset_biUnion_of_mem Xf hτF) ⁻¹' 𝒞f τ ∈
        G.tangleUltrafilter τ₀ X := by
      rwa [← mem_ultrafilterBondMap_iff, G.tangleUltrafilter_bond τ₀]
    exact Filter.empty_notMem _ (Filter.mem_of_superset (Filter.inter_mem hτ₀ hpull)
      fun _ ⟨hCD, hCpull⟩ ↦ hCD (Set.mem_iUnion₂.mpr ⟨τ, hτF, hCpull⟩))
  let W : Set V := (X : Set V) ∪ G.compUnion 𝒟
  have hW_comp : IsCompact (G.subcomplex W) :=
    G.isCompact_subcomplex_of_finite (X.finite_toSet.union h𝒟_fin)
  obtain ⟨J, hJcov⟩ := hW_comp.elim_finite_subcover
    (fun i ↦ G.tangleCompInl ⁻¹' O i) (fun i ↦ (hO i).preimage G.continuous_tangleCompInl)
    fun x _ ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (G.tangleCompInl x)))
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine ⟨J ∪ F.image idx, fun z _ ↦ Set.mem_iUnion₂.mpr ?_⟩
  induction z using G.tangleComp_ind with
  | hl x =>
    by_cases hxW : x ∈ G.subcomplex W
    · obtain ⟨j, hjJ, hxj⟩ := Set.mem_iUnion₂.mp (hJcov hxW)
      exact ⟨j, Finset.mem_union_left _ hjJ, hxj⟩
    · have hex_v : ∃ v : V, v ∉ W ∧
          (x = G.vertexMap v ∨ ∃ (e : G.edgeSet) (t : unitInterval),
            t ∈ Set.Ioo (0 : unitInterval) 1 ∧ x = G.edgeMap e t ∧ v ∈ e.1) := by
        induction x using G.oneComplex_ind with
        | hv v => exact ⟨v, fun hvW ↦ hxW (G.vertexMap_mem_subcomplex_iff.mpr hvW), Or.inl rfl⟩
        | he e t ht =>
          have hnot : ¬ ∀ v ∈ e.1, v ∈ W :=
            fun hall ↦ hxW ((G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht).mpr hall)
          push Not at hnot; obtain ⟨v, hve, hvW⟩ := hnot
          exact ⟨v, hvW, Or.inr ⟨e, t, ht, rfl, hve⟩⟩
      obtain ⟨v, hvW, hx_cases⟩ := hex_v
      have hvX : v ∉ (X : Set V) := fun hvX ↦ hvW (Or.inl hvX)
      have hC_notD : G.componentComplMk hvX ∉ 𝒟 := fun hmem ↦
        hvW (Or.inr ((mem_compUnion_iff G).mpr ⟨_, hmem, G.componentComplMk_mem hvX⟩))
      obtain ⟨τ, hτF, hC_pull⟩ := Set.mem_iUnion₂.mp (not_not.mp hC_notD)
      have hv_reg :
          v ∈ G.compUnion (G.compBondMap (Finset.subset_biUnion_of_mem Xf hτF) ⁻¹' 𝒞f τ) :=
        (mem_compUnion_iff G).mpr ⟨G.componentComplMk hvX, hC_pull, G.componentComplMk_mem hvX⟩
      have hx_reg : x ∈ G.oneComplexTangleRegion (Xf τ) (𝒞f τ) :=
        G.oneComplexTangleRegion_preimage_compBondMap_subset
          (Finset.subset_biUnion_of_mem Xf hτF) (𝒞f τ) <| by
          rcases hx_cases with rfl | ⟨e, t, ht, rfl, hve⟩
          · exact G.vertexMap_mem_oneComplexTangleRegion_iff.mpr hv_reg
          · exact (G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff ht).mpr ⟨v, hve, hv_reg⟩
      exact ⟨idx τ, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hτF),
        hsubf τ (G.tangleCompInl_mem_tangleCompBasicOpen_iff.mpr hx_reg)⟩
  | hr τ' =>
    obtain ⟨τ, hτF, hτ'mem⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ τ'))
    exact ⟨idx τ, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hτF),
      hsubf τ (G.tangleCompInr_mem_tangleCompBasicOpen_iff.mpr hτ'mem)⟩

end TangleCompProperties

/-! ### 3. End Space, Combinatorial End Compactification $|G|$, and Locally Finite Coincidence -/

section EndCompactification

variable {V : Type u} (G : SimpleGraph V)

/-- Basic cylinder $\{\omega \in \Omega(G) \mid C(X, \omega) = C\}$ in `G.GraphEnd`. -/
def endCylinder (X : Finset V) (C : G.ComponentCompl (X : Set V)) : Set G.GraphEnd :=
  {ω : G.GraphEnd | ω.endComponent X.finite_toSet = C}

lemma endCylinder_def (X : Finset V) (C : G.ComponentCompl (X : Set V)) :
    G.endCylinder X C = {ω : G.GraphEnd | ω.endComponent X.finite_toSet = C} := rfl

@[simp, grind =] theorem mem_endCylinder_iff {X : Finset V} {C : G.ComponentCompl (X : Set V)}
    {ω : G.GraphEnd} : ω ∈ G.endCylinder X C ↔ ω.endComponent X.finite_toSet = C := Iff.rfl

/-- The basis of cylinder sets for the canonical topology on `G.GraphEnd`. -/
def endSpaceBasis : Set (Set G.GraphEnd) :=
  {s | ∃ (X : Finset V) (C : G.ComponentCompl (X : Set V)), s = G.endCylinder X C}

/-- The canonical end-space topology on `G.GraphEnd`, generated by `G.endCylinder X C`. -/
instance instTopologicalSpaceGraphEnd : TopologicalSpace G.GraphEnd :=
  TopologicalSpace.generateFrom G.endSpaceBasis

/-- Every end cylinder `G.endCylinder X C` is open in `G.GraphEnd`. -/
theorem isOpen_endCylinder (X : Finset V) (C : G.ComponentCompl (X : Set V)) :
    IsOpen (G.endCylinder X C) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨X, C, rfl⟩

/-- The canonical injection `G.endTangle : G.GraphEnd → G.InfTangle` is continuous. -/
@[continuity, fun_prop]
theorem continuous_endTangle : Continuous G.endTangle := by
  rw [continuous_induced_rng]
  refine continuous_induced_rng.mpr (continuous_pi fun X ↦ continuous_generateFrom_iff.mpr ?_)
  rintro _ ⟨𝒞, rfl⟩
  have hpre : (fun ω : G.GraphEnd ↦ G.tangleUltrafilter (G.endTangle ω) X) ⁻¹' {u | 𝒞 ∈ u} =
      ⋃ C ∈ 𝒞, G.endCylinder X C := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, G.endTangle_tangleUltrafilter_eq_pure,
      Ultrafilter.mem_pure, Set.mem_iUnion, mem_endCylinder_iff]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hC, heq⟩ ↦ heq ▸ hC⟩
  change IsOpen ((fun ω : G.GraphEnd ↦ G.tangleUltrafilter (G.endTangle ω) X) ⁻¹' {u | 𝒞 ∈ u})
  rw [hpre]; exact isOpen_biUnion fun C _ ↦ G.isOpen_endCylinder X C

/-- The canonical injection `G.endTangle : G.GraphEnd → G.InfTangle` is a topological embedding
for every simple graph `G`. -/
theorem isEmbedding_endTangle : Topology.IsEmbedding G.endTangle := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp G.continuous_endTangle) (le_generateFrom ?_)⟩,
    G.endTangle_injective⟩
  rintro _ ⟨X, C, rfl⟩
  refine ⟨{τ : G.InfTangle | {C} ∈ G.tangleUltrafilter τ X}, G.isOpen_tangleBasicOpen X {C}, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, G.endTangle_tangleUltrafilter_eq_pure,
    Ultrafilter.mem_pure, Set.mem_singleton_iff, mem_endCylinder_iff]

/-- Diestel's combinatorial end compactification carrier $|G| = G \sqcup \Omega$, formed as the
disjoint union of `G.OneComplex` and `G.GraphEnd`. -/
def EndCompactification : Type u := G.OneComplex ⊕ G.GraphEnd

/-- Canonical inclusion of `G.OneComplex` into `G.EndCompactification`. -/
def endCompInl (x : G.OneComplex) : G.EndCompactification := Sum.inl x

/-- Canonical inclusion of `G.GraphEnd` into `G.EndCompactification`. -/
def endCompInr (ω : G.GraphEnd) : G.EndCompactification := Sum.inr ω

/-- Case eliminator out of `G.EndCompactification`. -/
def endCompElim {α : Sort*} (f : G.OneComplex → α) (g : G.GraphEnd → α) :
    G.EndCompactification → α := Sum.elim f g

lemma endCompactification_def : G.EndCompactification = (G.OneComplex ⊕ G.GraphEnd) := rfl

lemma endCompInl_def (x : G.OneComplex) : G.endCompInl x = Sum.inl x := rfl

lemma endCompInr_def (ω : G.GraphEnd) : G.endCompInr ω = Sum.inr ω := rfl

@[simp, grind =] theorem endCompElim_inl {α : Sort*} (f : G.OneComplex → α) (g : G.GraphEnd → α)
    (x : G.OneComplex) : G.endCompElim f g (G.endCompInl x) = f x := rfl

@[simp, grind =] theorem endCompElim_inr {α : Sort*} (f : G.OneComplex → α) (g : G.GraphEnd → α)
    (ω : G.GraphEnd) : G.endCompElim f g (G.endCompInr ω) = g ω := rfl

/-- Case-split eliminator for `SimpleGraph.EndCompactification`. -/
@[elab_as_elim]
theorem endComp_ind {P : G.EndCompactification → Prop}
    (hl : ∀ x : G.OneComplex, P (G.endCompInl x))
    (hr : ∀ ω : G.GraphEnd, P (G.endCompInr ω)) (z : G.EndCompactification) : P z :=
  Sum.casesOn z hl hr

/-- The inclusion `G.endCompInl` is injective. -/
theorem endCompInl_injective : Function.Injective G.endCompInl := Sum.inl_injective

/-- The inclusion `G.endCompInr` is injective. -/
theorem endCompInr_injective : Function.Injective G.endCompInr := Sum.inr_injective

@[simp, grind =] theorem endCompInl_inj {x y : G.OneComplex} :
    G.endCompInl x = G.endCompInl y ↔ x = y := G.endCompInl_injective.eq_iff

@[simp, grind =] theorem endCompInr_inj {ω₁ ω₂ : G.GraphEnd} :
    G.endCompInr ω₁ = G.endCompInr ω₂ ↔ ω₁ = ω₂ := G.endCompInr_injective.eq_iff

@[simp] theorem endCompInl_ne_endCompInr {x : G.OneComplex} {ω : G.GraphEnd} :
    G.endCompInl x ≠ G.endCompInr ω := Sum.inl_ne_inr

@[simp] theorem endCompInr_ne_endCompInl {ω : G.GraphEnd} {x : G.OneComplex} :
    G.endCompInr ω ≠ G.endCompInl x := Sum.inr_ne_inl

@[simp] theorem preimage_endCompInl_image_endCompInl (s : Set G.OneComplex) :
    G.endCompInl ⁻¹' (G.endCompInl '' s) = s := G.endCompInl_injective.preimage_image s

/-- Basic open neighborhood $\widehat{C}(X, C) = C \cup \mathring{E}(X, C) \cup
\{\omega \in \Omega(G) \mid C(X, \omega) = C\}$ in `G.EndCompactification`. -/
def endCompBasicOpen (X : Finset V) (C : G.ComponentCompl (X : Set V)) :
    Set G.EndCompactification :=
  G.endCompInl '' G.oneComplexTangleRegion X {C} ∪ G.endCompInr '' G.endCylinder X C

lemma endCompBasicOpen_def (X : Finset V) (C : G.ComponentCompl (X : Set V)) :
    G.endCompBasicOpen X C =
      G.endCompInl '' G.oneComplexTangleRegion X {C} ∪ G.endCompInr '' G.endCylinder X C := rfl

@[simp, grind =] theorem endCompInl_mem_endCompBasicOpen_iff {X : Finset V}
    {C : G.ComponentCompl (X : Set V)} {x : G.OneComplex} :
    G.endCompInl x ∈ G.endCompBasicOpen X C ↔ x ∈ G.oneComplexTangleRegion X {C} := by
  simp [endCompBasicOpen_def]

@[simp, grind =] theorem endCompInr_mem_endCompBasicOpen_iff {X : Finset V}
    {C : G.ComponentCompl (X : Set V)} {ω : G.GraphEnd} :
    G.endCompInr ω ∈ G.endCompBasicOpen X C ↔ ω.endComponent X.finite_toSet = C := by
  simp [endCompBasicOpen_def]

/-- The generating family of open sets for Diestel's combinatorial end compactification $|G|$. -/
def endCompactificationBasis : Set (Set G.EndCompactification) :=
  {s | ∃ U : Set G.OneComplex, IsOpen U ∧ s = G.endCompInl '' U} ∪
    {s | ∃ (X : Finset V) (C : G.ComponentCompl (X : Set V)), s = G.endCompBasicOpen X C}

/-- Diestel's combinatorial end-compactification topology on `G.EndCompactification`. -/
instance instTopologicalSpaceEndCompactification : TopologicalSpace G.EndCompactification :=
  TopologicalSpace.generateFrom G.endCompactificationBasis

private lemma isOpen_preimage_endCompInl_of_mem_basis {s : Set G.EndCompactification}
    (hs : s ∈ G.endCompactificationBasis) : IsOpen (G.endCompInl ⁻¹' s) := by
  rcases hs with ⟨U, hU, rfl⟩ | ⟨X, C, rfl⟩
  · simpa using hU
  · have hpre : G.endCompInl ⁻¹' G.endCompBasicOpen X C = G.oneComplexTangleRegion X {C} := by
      ext x; simp
    rw [hpre]; exact G.isOpen_oneComplexTangleRegion X {C}

private lemma endCompBasicOpen_subset_of_hom {X Y : Finset V} (h : X ⊆ Y)
    {D : G.ComponentCompl (Y : Set V)} {C : G.ComponentCompl (X : Set V)}
    (hDC : G.compBondMap h D = C) :
    G.endCompBasicOpen Y D ⊆ G.endCompBasicOpen X C := fun z hz ↦ by
  induction z using G.endComp_ind with
  | hl x =>
    rw [endCompInl_mem_endCompBasicOpen_iff] at hz ⊢
    exact G.oneComplexTangleRegion_preimage_compBondMap_subset h {C}
      (G.oneComplexTangleRegion_mono (Set.singleton_subset_iff.mpr hDC) hz)
  | hr ω =>
    rw [endCompInr_mem_endCompBasicOpen_iff] at hz ⊢
    rw [← hDC, compBondMap_apply, ← hz, ← GraphEnd.toEnd_component, ← GraphEnd.toEnd_component]
    exact («end».hom_component ω.toEnd h).symm

/-- The generating family `G.endCompactificationBasis` is a topological basis for
`G.EndCompactification`. -/
theorem isTopologicalBasis_endCompactificationBasis :
    TopologicalSpace.IsTopologicalBasis G.endCompactificationBasis where
  exists_subset_inter := fun t₁ ht₁ t₂ ht₂ z ⟨hz₁, hz₂⟩ ↦ by
    induction z using G.endComp_ind with
    | hl x =>
      let U : Set G.OneComplex := G.endCompInl ⁻¹' (t₁ ∩ t₂)
      exact ⟨G.endCompInl '' U, Or.inl ⟨U,
        (G.isOpen_preimage_endCompInl_of_mem_basis ht₁).inter
          (G.isOpen_preimage_endCompInl_of_mem_basis ht₂), rfl⟩,
        ⟨x, ⟨hz₁, hz₂⟩, rfl⟩, Set.image_preimage_subset _ _⟩
    | hr ω =>
      classical
      rcases ht₁ with ⟨_, _, rfl⟩ | ⟨X₁, C₁, rfl⟩
      · rcases hz₁ with ⟨_, _, hx⟩; exact absurd hx G.endCompInl_ne_endCompInr
      rcases ht₂ with ⟨_, _, rfl⟩ | ⟨X₂, C₂, rfl⟩
      · rcases hz₂ with ⟨_, _, hx⟩; exact absurd hx G.endCompInl_ne_endCompInr
      rw [endCompInr_mem_endCompBasicOpen_iff] at hz₁ hz₂
      let Y : Finset V := X₁ ∪ X₂
      let D : G.ComponentCompl (Y : Set V) := ω.endComponent Y.finite_toSet
      have hD₁ : G.compBondMap Finset.subset_union_left D = C₁ := by
        dsimp only [D]; rw [compBondMap_apply, ← hz₁, ← GraphEnd.toEnd_component,
          ← GraphEnd.toEnd_component]
        exact «end».hom_component ω.toEnd Finset.subset_union_left
      have hD₂ : G.compBondMap Finset.subset_union_right D = C₂ := by
        dsimp only [D]; rw [compBondMap_apply, ← hz₂, ← GraphEnd.toEnd_component,
          ← GraphEnd.toEnd_component]
        exact «end».hom_component ω.toEnd Finset.subset_union_right
      exact ⟨G.endCompBasicOpen Y D, Or.inr ⟨Y, D, rfl⟩,
        G.endCompInr_mem_endCompBasicOpen_iff.mpr rfl,
        Set.subset_inter (G.endCompBasicOpen_subset_of_hom Finset.subset_union_left hD₁)
          (G.endCompBasicOpen_subset_of_hom Finset.subset_union_right hD₂)⟩
  sUnion_eq := by
    ext z; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    induction z using G.endComp_ind with
    | hl x =>
      exact ⟨G.endCompInl '' Set.univ, Or.inl ⟨Set.univ, isOpen_univ, rfl⟩, ⟨x, trivial, rfl⟩⟩
    | hr ω =>
      exact ⟨G.endCompBasicOpen ∅ (ω.endComponent (∅ : Finset V).finite_toSet),
        Or.inr ⟨∅, _, rfl⟩, G.endCompInr_mem_endCompBasicOpen_iff.mpr rfl⟩
  eq_generateFrom := rfl

/-- Every basic end open `G.endCompBasicOpen X C` is open in `G.EndCompactification`. -/
theorem isOpen_endCompBasicOpen (X : Finset V) (C : G.ComponentCompl (X : Set V)) :
    IsOpen (G.endCompBasicOpen X C) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨X, C, rfl⟩)

/-- The canonical inclusion `G.endCompInl` is continuous. -/
@[continuity, fun_prop]
theorem continuous_endCompInl : Continuous G.endCompInl :=
  continuous_generateFrom_iff.mpr fun _ hs ↦ G.isOpen_preimage_endCompInl_of_mem_basis hs

/-- The image of `U ⊆ G.OneComplex` under `G.endCompInl` is open iff `U` is open. -/
@[simp] theorem isOpen_image_endCompInl {U : Set G.OneComplex} :
    IsOpen (G.endCompInl '' U) ↔ IsOpen U :=
  ⟨fun h ↦ by simpa using h.preimage G.continuous_endCompInl,
   fun hU ↦ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)⟩

/-- The canonical inclusion `G.endCompInl : G.OneComplex → G.EndCompactification` is an open
topological embedding. -/
theorem isOpenEmbedding_endCompInl : Topology.IsOpenEmbedding G.endCompInl :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    G.continuous_endCompInl G.endCompInl_injective fun _ hU ↦ G.isOpen_image_endCompInl.mpr hU

/-- The canonical inclusion `G.endCompInl` has dense range. -/
theorem denseRange_endCompInl : DenseRange G.endCompInl := by
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun z ↦ mem_closure_iff.mpr fun o ho hzo ↦ ?_
  induction z using G.endComp_ind with
  | hl x => exact ⟨G.endCompInl x, hzo, Set.mem_range_self x⟩
  | hr ω =>
    obtain ⟨B, hB, hωB, hBo⟩ :=
      G.isTopologicalBasis_endCompactificationBasis.exists_subset_of_mem_open hzo ho
    rcases hB with ⟨_, _, rfl⟩ | ⟨X, C, rfl⟩
    · rcases hωB with ⟨_, _, hx⟩; exact absurd hx G.endCompInl_ne_endCompInr
    · obtain ⟨v, hv⟩ := C.nonempty
      exact ⟨G.endCompInl (G.vertexMap v),
        hBo (G.endCompInl_mem_endCompBasicOpen_iff.mpr
          (G.vertexMap_mem_oneComplexTangleRegion_iff.mpr
            ((mem_compUnion_iff G).mpr ⟨C, rfl, hv⟩))), Set.mem_range_self _⟩

/-- The canonical comparison map `G.EndCompactification → G.TangleCompactification`, fixing
`G.OneComplex` and sending each end $\omega$ to its end tangle $\tau_\omega$. -/
def endCompToTangleComp : G.EndCompactification → G.TangleCompactification :=
  G.endCompElim G.tangleCompInl (G.tangleCompInr ∘ G.endTangle)

@[simp, grind =] theorem endCompToTangleComp_inl (x : G.OneComplex) :
    G.endCompToTangleComp (G.endCompInl x) = G.tangleCompInl x := rfl

@[simp, grind =] theorem endCompToTangleComp_inr (ω : G.GraphEnd) :
    G.endCompToTangleComp (G.endCompInr ω) = G.tangleCompInr (G.endTangle ω) := rfl

/-- The canonical comparison map `G.endCompToTangleComp` is continuous for every simple graph. -/
@[continuity, fun_prop]
theorem continuous_endCompToTangleComp : Continuous G.endCompToTangleComp := by
  refine continuous_generateFrom_iff.mpr fun s hs ↦ ?_
  rcases hs with ⟨U, hU, rfl⟩ | ⟨X, 𝒞, rfl⟩
  · have hpre : G.endCompToTangleComp ⁻¹' (G.tangleCompInl '' U) = G.endCompInl '' U := by
      ext z; induction z using G.endComp_ind <;> simp
    rw [hpre]; exact G.isOpen_image_endCompInl.mpr hU
  · have hpre : G.endCompToTangleComp ⁻¹' G.tangleCompBasicOpen X 𝒞 =
        ⋃ C ∈ 𝒞, G.endCompBasicOpen X C := by
      ext z; induction z using G.endComp_ind with
      | hl x =>
        simp only [Set.mem_preimage, endCompToTangleComp_inl,
          tangleCompInl_mem_tangleCompBasicOpen_iff, Set.mem_iUnion,
          endCompInl_mem_endCompBasicOpen_iff]
        rw [G.oneComplexTangleRegion_biUnion X 𝒞, Set.mem_iUnion₂]
      | hr ω =>
        simp only [Set.mem_preimage, endCompToTangleComp_inr,
          tangleCompInr_mem_tangleCompBasicOpen_iff, G.endTangle_tangleUltrafilter_eq_pure,
          Ultrafilter.mem_pure, Set.mem_iUnion, endCompInr_mem_endCompBasicOpen_iff]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hC, heq⟩ ↦ heq ▸ hC⟩
    rw [hpre]; exact isOpen_biUnion fun C _ ↦ G.isOpen_endCompBasicOpen X C

/-- For a locally finite connected graph `G`, `G.endTangle` is a homeomorphism
`G.GraphEnd ≃ₜ G.InfTangle`. -/
def endHomeomorphInfTangleOfLocallyFinite
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (hconn : G.Connected) :
    G.GraphEnd ≃ₜ G.InfTangle where
  toEquiv := @endEquivInfTangleOfLocallyFinite V G (fun v ↦ (hloc v).fintype) hconn
  continuous_toFun := G.isEmbedding_endTangle.continuous
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    let _ : G.LocallyFinite := fun v ↦ (hloc v).fintype
    let e : G.GraphEnd ≃ G.InfTangle := G.endEquivInfTangleOfLocallyFinite hconn
    have heq : e.invFun ⁻¹' U = G.endTangle '' U := by
      ext τ; refine ⟨fun h ↦ ⟨e.symm τ, h, e.apply_symm_apply τ⟩, fun ⟨ω, hω, h⟩ ↦ ?_⟩
      subst h; change e.symm (e ω) ∈ U; simpa using hω
    change IsOpen (e.invFun ⁻¹' U); rw [heq]
    obtain ⟨W, hWopen, hWU⟩ := G.isEmbedding_endTangle.isInducing.isOpen_iff.mp hU
    rwa [← hWU, (G.bijective_endTangle_of_locallyFinite hconn).2.image_preimage]

@[simp, grind =] theorem endHomeomorphInfTangleOfLocallyFinite_apply
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (hconn : G.Connected) (ω : G.GraphEnd) :
    G.endHomeomorphInfTangleOfLocallyFinite hloc hconn ω = G.endTangle ω := rfl

@[simp, grind =] theorem endHomeomorphInfTangleOfLocallyFinite_symm_endTangle
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (hconn : G.Connected) (ω : G.GraphEnd) :
    (G.endHomeomorphInfTangleOfLocallyFinite hloc hconn).symm (G.endTangle ω) = ω :=
  (G.endHomeomorphInfTangleOfLocallyFinite hloc hconn).symm_apply_apply ω

/-- For a locally finite connected graph `G`, Diestel's tangle compactification
`G.TangleCompactification` coincides canonically with the combinatorial Freudenthal end
compactification `G.EndCompactification`, fixing `G.OneComplex` and acting via the inverse of
`G.endTangle` on `G.InfTangle`. -/
def tangleCompHomeomorphEndCompOfLocallyFinite
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (hconn : G.Connected) :
    G.TangleCompactification ≃ₜ G.EndCompactification :=
  let toF : G.TangleCompactification → G.EndCompactification :=
    G.tangleCompElim G.endCompInl
      (G.endCompInr ∘ (G.endHomeomorphInfTangleOfLocallyFinite hloc hconn).symm)
  { toFun := toF
    invFun := G.endCompToTangleComp
    left_inv := fun z ↦ by
      induction z using G.tangleComp_ind with
      | hl x => rfl
      | hr τ =>
        change G.tangleCompInr
          (G.endHomeomorphInfTangleOfLocallyFinite hloc hconn
            ((G.endHomeomorphInfTangleOfLocallyFinite hloc hconn).symm τ)) = G.tangleCompInr τ
        rw [Homeomorph.apply_symm_apply]
    right_inv := fun z ↦ by
      induction z using G.endComp_ind with
      | hl x => rfl
      | hr ω =>
        change G.endCompInr
          ((G.endHomeomorphInfTangleOfLocallyFinite hloc hconn).symm (G.endTangle ω)) =
          G.endCompInr ω
        rw [G.endHomeomorphInfTangleOfLocallyFinite_symm_endTangle]
    continuous_toFun := continuous_generateFrom_iff.mpr fun s hs ↦ by
      rcases hs with ⟨U, hU, rfl⟩ | ⟨X, C, rfl⟩
      · have hpre : toF ⁻¹' (G.endCompInl '' U) = G.tangleCompInl '' U := by
          ext z; induction z using G.tangleComp_ind <;> simp [toF]
        rw [hpre]; exact G.isOpen_image_tangleCompInl.mpr hU
      · have hpre : toF ⁻¹' G.endCompBasicOpen X C = G.tangleCompBasicOpen X {C} := by
          ext z; induction z using G.tangleComp_ind with
          | hl x => simp [toF]
          | hr τ =>
            let e := G.endHomeomorphInfTangleOfLocallyFinite hloc hconn
            simp only [Set.mem_preimage, toF, tangleCompElim_inr, Function.comp_apply,
              endCompInr_mem_endCompBasicOpen_iff, tangleCompInr_mem_tangleCompBasicOpen_iff]
            have hτ : τ = G.endTangle (e.symm τ) := (e.apply_symm_apply τ).symm
            conv_rhs => rw [hτ]
            rw [G.endTangle_tangleUltrafilter_eq_pure, Ultrafilter.mem_pure, Set.mem_singleton_iff]
        rw [hpre]; exact G.isOpen_tangleCompBasicOpen X {C}
    continuous_invFun := G.continuous_endCompToTangleComp }

@[simp, grind =] theorem tangleCompHomeomorphEndCompOfLocallyFinite_inl
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (hconn : G.Connected) (x : G.OneComplex) :
    G.tangleCompHomeomorphEndCompOfLocallyFinite hloc hconn (G.tangleCompInl x) =
      G.endCompInl x := rfl

@[simp, grind =] theorem tangleCompHomeomorphEndCompOfLocallyFinite_inr
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (hconn : G.Connected) (τ : G.InfTangle) :
    G.tangleCompHomeomorphEndCompOfLocallyFinite hloc hconn (G.tangleCompInr τ) =
      G.endCompInr ((G.endHomeomorphInfTangleOfLocallyFinite hloc hconn).symm τ) := rfl

@[simp, grind =] theorem tangleCompHomeomorphEndCompOfLocallyFinite_symm_inl
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (hconn : G.Connected) (x : G.OneComplex) :
    (G.tangleCompHomeomorphEndCompOfLocallyFinite hloc hconn).symm (G.endCompInl x) =
      G.tangleCompInl x := rfl

@[simp, grind =] theorem tangleCompHomeomorphEndCompOfLocallyFinite_symm_inr
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (hconn : G.Connected) (ω : G.GraphEnd) :
    (G.tangleCompHomeomorphEndCompOfLocallyFinite hloc hconn).symm (G.endCompInr ω) =
      G.tangleCompInr (G.endTangle ω) := rfl

end EndCompactification

/-! ### 4. Hausdorffness Characterization and $|G|_\Theta \setminus \mathring{E}$ -/

section HausdorffAndVertexTangleSpace

variable {V : Type u} (G : SimpleGraph V)

private lemma exists_disjoint_open_tangleCompInr {τ₁ τ₂ : G.InfTangle} (hne : τ₁ ≠ τ₂) :
    ∃ U₁ U₂ : Set G.TangleCompactification,
      IsOpen U₁ ∧ IsOpen U₂ ∧ G.tangleCompInr τ₁ ∈ U₁ ∧ G.tangleCompInr τ₂ ∈ U₂ ∧
        Disjoint U₁ U₂ := by
  have hex : ∃ X : Finset V, G.tangleUltrafilter τ₁ X ≠ G.tangleUltrafilter τ₂ X := by
    by_contra hall; push Not at hall
    exact hne (G.infTangleEquivUltrafilterLim.injective (Subtype.ext (funext hall)))
  obtain ⟨X, hX⟩ := hex
  have hexC : ∃ 𝒞 : Set (G.ComponentCompl (X : Set V)),
      𝒞 ∈ G.tangleUltrafilter τ₁ X ∧ 𝒞 ∉ G.tangleUltrafilter τ₂ X := by
    by_contra hall; push Not at hall
    exact hX (Ultrafilter.ext fun 𝒞 ↦
      ⟨hall 𝒞, fun h₂ ↦ by_contra fun h₁ ↦
        Ultrafilter.compl_mem_iff_notMem.mp (hall 𝒞ᶜ (Ultrafilter.compl_mem_iff_notMem.mpr h₁)) h₂⟩)
  obtain ⟨𝒞, h𝒞₁, h𝒞₂⟩ := hexC
  exact ⟨G.tangleCompBasicOpen X 𝒞, G.tangleCompBasicOpen X 𝒞ᶜ,
    G.isOpen_tangleCompBasicOpen X 𝒞, G.isOpen_tangleCompBasicOpen X 𝒞ᶜ,
    G.tangleCompInr_mem_tangleCompBasicOpen_iff.mpr h𝒞₁,
    G.tangleCompInr_mem_tangleCompBasicOpen_iff.mpr (Ultrafilter.compl_mem_iff_notMem.mpr h𝒞₂),
    G.disjoint_tangleCompBasicOpen disjoint_compl_right⟩

private lemma exists_disjoint_open_inl_inr_of_locallyFinite
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (x : G.OneComplex) (τ : G.InfTangle) :
    ∃ U₁ U₂ : Set G.TangleCompactification,
      IsOpen U₁ ∧ IsOpen U₂ ∧ G.tangleCompInl x ∈ U₁ ∧ G.tangleCompInr τ ∈ U₂ ∧
        Disjoint U₁ U₂ := by
  classical
  induction x using G.oneComplex_ind with
  | hv v =>
    let X : Finset V := insert v (hloc v).toFinset
    refine ⟨G.tangleCompInl '' G.vertexStar v, G.tangleCompBasicOpen X Set.univ,
      G.isOpen_image_tangleCompInl.mpr (G.isOpen_vertexStar v),
      G.isOpen_tangleCompBasicOpen X Set.univ,
      ⟨G.vertexMap v, G.vertexMap_mem_vertexStar_iff.mpr rfl, rfl⟩,
      G.tangleCompInr_mem_tangleCompBasicOpen_iff.mpr Filter.univ_mem, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hreg
    rw [tangleCompInl_mem_tangleCompBasicOpen_iff, G.oneComplexTangleRegion_univ] at hreg
    refine hreg ?_; induction y using G.oneComplex_ind with
    | hv w =>
      exact G.vertexMap_mem_subcomplex_iff.mpr
        ((G.vertexMap_mem_vertexStar_iff.mp hy) ▸ Finset.mem_coe.mpr (Finset.mem_insert_self v _))
    | he e t ht =>
      have hve : v ∈ e.1 := by
        rcases G.edgeMap_mem_vertexStar_iff.mp hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hv, _⟩
        · exact absurd ht.1 (lt_irrefl _)
        · exact absurd ht.2 (lt_irrefl _)
        · exact hv
      refine (G.edgeMap_mem_subcomplex_of_mem_Ioo_iff ht).mpr fun w hw ↦ ?_
      rcases eq_or_ne w v with rfl | hne
      · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          ((hloc v).mem_toFinset.mpr (G.adj_of_mem_edgeSet hve hw hne.symm)))
  | he e t ht =>
    let X : Finset V := {G.defaultOrientation.src e, G.defaultOrientation.dst e}
    refine ⟨G.tangleCompInl '' G.innerEdge e, G.tangleCompBasicOpen X Set.univ,
      G.isOpen_image_tangleCompInl.mpr (G.isOpen_innerEdge e),
      G.isOpen_tangleCompBasicOpen X Set.univ,
      ⟨G.edgeMap e t, G.edgeMap_mem_innerEdge_iff.mpr ⟨rfl, ht⟩, rfl⟩,
      G.tangleCompInr_mem_tangleCompBasicOpen_iff.mpr Filter.univ_mem, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ hreg
    rw [tangleCompInl_mem_tangleCompBasicOpen_iff, G.oneComplexTangleRegion_univ] at hreg
    refine hreg ((G.edgeMap_mem_subcomplex_of_mem_Ioo_iff hs).mpr fun w hw ↦ ?_)
    rcases G.defaultOrientation.mem_iff.mp hw with rfl | rfl <;> simp [X]

/-- If `G` is locally finite, then Diestel's tangle compactification `G.TangleCompactification`
is Hausdorff ($T_2$). -/
theorem t2Space_tangleCompactification_of_locallyFinite
    (hloc : ∀ v : V, (G.neighborSet v).Finite) :
    T2Space G.TangleCompactification := ⟨fun z₁ z₂ hne ↦ by
  induction z₁ using G.tangleComp_ind with
  | hl x₁ =>
    induction z₂ using G.tangleComp_ind with
    | hl x₂ =>
      obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hdisj⟩ :=
        t2_separation (fun h ↦ hne (congrArg G.tangleCompInl h))
      exact ⟨G.tangleCompInl '' U₁, G.tangleCompInl '' U₂,
        G.isOpen_image_tangleCompInl.mpr hU₁, G.isOpen_image_tangleCompInl.mpr hU₂,
        ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩,
        Set.disjoint_image_of_injective G.tangleCompInl_injective hdisj⟩
    | hr τ₂ => exact G.exists_disjoint_open_inl_inr_of_locallyFinite hloc x₁ τ₂
  | hr τ₁ =>
    induction z₂ using G.tangleComp_ind with
    | hl x₂ =>
      obtain ⟨U₁, U₂, hU₁, hU₂, hx₂, hτ₁, hdisj⟩ :=
        G.exists_disjoint_open_inl_inr_of_locallyFinite hloc x₂ τ₁
      exact ⟨U₂, U₁, hU₂, hU₁, hτ₁, hx₂, hdisj.symm⟩
    | hr τ₂ =>
      exact G.exists_disjoint_open_tangleCompInr (fun h ↦ hne (congrArg G.tangleCompInr h))⟩

/-- If `G` is locally finite, then `G.tangleCompInl : G.OneComplex → G.TangleCompactification` is
a Hausdorff compactification of `G.OneComplex`. -/
theorem isHausdorffCompactification_tangleCompInl_of_locallyFinite
    (hloc : ∀ v : V, (G.neighborSet v).Finite) :
    TopologicalSpace.IsHausdorffCompactification G.tangleCompInl :=
  ⟨inferInstance, G.t2Space_tangleCompactification_of_locallyFinite hloc,
    G.isDenseEmbedding_tangleCompInl⟩

/-- Diestel's tangle compactification `G.TangleCompactification` is Hausdorff if and only if `G`
is locally finite. -/
theorem t2Space_tangleCompactification_iff_locallyFinite :
    T2Space G.TangleCompactification ↔ ∀ v : V, (G.neighborSet v).Finite := by
  refine ⟨fun hT2 v ↦ ?_, G.t2Space_tangleCompactification_of_locallyFinite⟩
  by_contra hinf; change (G.neighborSet v).Infinite at hinf; classical
  have hneBot : (Filter.cofinite ⊓ Filter.principal (G.neighborSet v)).NeBot :=
    hinf.cofinite_inf_principal_neBot
  let F : Ultrafilter V := Ultrafilter.of (Filter.cofinite ⊓ Filter.principal (G.neighborSet v))
  have hF_le : (F : Filter V) ≤ Filter.cofinite ⊓ Filter.principal (G.neighborSet v) :=
    Ultrafilter.of_le _
  have hF_nbr : G.neighborSet v ∈ F := (hF_le.trans inf_le_right) (Filter.mem_principal_self _)
  have hF_compl : ∀ Y : Finset V, (Y : Set V)ᶜ ∈ F := fun Y ↦
    (hF_le.trans inf_le_left) Y.finite_toSet.compl_mem_cofinite
  have hnonempty : ∀ Y : Finset V, Nonempty (G.ComponentCompl (Y : Set V)) := fun Y ↦ by
    obtain ⟨w, hw⟩ := (hinf.sdiff Y.finite_toSet).nonempty; exact ⟨G.componentComplMk hw.2⟩
  let compOf (Y : Finset V) (w : V) : G.ComponentCompl (Y : Set V) :=
    if h : w ∉ (Y : Set V) then G.componentComplMk h else (hnonempty Y).some
  have hcompOf_eq : ∀ {Y : Finset V} {w : V} (hw : w ∉ (Y : Set V)),
      compOf Y w = G.componentComplMk hw := fun hw ↦ dite_eq_left_of_eq_true (eq_true hw)
  let u : G.UltrafilterLim :=
    ⟨fun Y ↦ F.map (compOf Y), fun Y₁ Y₂ h₁₂ ↦ by
      change (F.map (compOf Y₂)).map (G.compBondMap h₁₂) = F.map (compOf Y₁)
      rw [Ultrafilter.map_map]; ext 𝒟; simp only [Ultrafilter.mem_map]
      have h_eq : (G.compBondMap h₁₂ ∘ compOf Y₂) ⁻¹' 𝒟 ∩ (Y₂ : Set V)ᶜ =
          compOf Y₁ ⁻¹' 𝒟 ∩ (Y₂ : Set V)ᶜ := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
          Function.comp_apply]
        refine and_congr_left fun hw₂ ↦ ?_
        have hw₁ : w ∉ (Y₁ : Set V) := fun hw₁ ↦ hw₂ (Finset.coe_subset.mpr h₁₂ hw₁)
        rw [hcompOf_eq hw₂, hcompOf_eq hw₁, compBondMap_apply, ComponentCompl.hom_mk]
      exact ⟨fun hm ↦ Filter.mem_of_superset (h_eq ▸ Filter.inter_mem hm (hF_compl Y₂))
          Set.inter_subset_left,
        fun hm ↦ Filter.mem_of_superset (h_eq.symm ▸ Filter.inter_mem hm (hF_compl Y₂))
          Set.inter_subset_left⟩⟩
  let τ : G.InfTangle := G.ultrafilterLimToInfTangle u
  have hτ_eq : ∀ Y : Finset V, G.tangleUltrafilter τ Y = F.map (compOf Y) := fun Y ↦
    congrArg (fun x : G.UltrafilterLim ↦ x.1 Y)
      (G.infTangleToUltrafilterLim_ultrafilterLimToInfTangle u)
  obtain ⟨U, W, hU, hW, hvU, hτW, hdisj⟩ :=
    @t2_separation _ _ hT2 (G.tangleCompInl (G.vertexMap v)) (G.tangleCompInr τ)
      G.tangleCompInl_ne_tangleCompInr
  obtain ⟨X, 𝒞, h𝒞, hsubW⟩ := (G.isOpen_tangleCompactification_iff.mp hW).2 τ hτW
  obtain ⟨r, -, hrU⟩ := (G.nhds_basis_halfOpenStar v).mem_iff.mp
    ((hU.preimage G.continuous_tangleCompInl).mem_nhds hvU)
  rw [hτ_eq X] at h𝒞; change compOf X ⁻¹' 𝒞 ∈ F at h𝒞
  obtain ⟨w, ⟨hwC, hw_adj⟩, hwX⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem h𝒞 hF_nbr) (hF_compl X))
  have hw_compUnion : w ∈ G.compUnion 𝒞 := by
    change compOf X w ∈ 𝒞 at hwC; rw [hcompOf_eq hwX] at hwC
    exact (mem_compUnion_iff G).mpr ⟨G.componentComplMk hwX, hwC, G.componentComplMk_mem hwX⟩
  let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hw_adj⟩
  have hve : e ∈ G.incidentEdges v := Sym2.mem_mk_left v w
  have h0r : (0 : ℝ) < (r ⟨e, hve⟩).1 := Subtype.coe_lt_coe.mpr (r ⟨e, hve⟩).2.1
  have hr1 : ((r ⟨e, hve⟩).1 : ℝ) < 1 := Subtype.coe_lt_coe.mpr (r ⟨e, hve⟩).2.2
  let t : unitInterval := ⟨(r ⟨e, hve⟩).1.1 / 2, by linarith, by linarith⟩
  have ht_lt : t < (r ⟨e, hve⟩).1 := Subtype.coe_lt_coe.mp (by dsimp [t]; linarith)
  have ht_Ioo : t ∈ Set.Ioo (0 : unitInterval) 1 :=
    ⟨Subtype.coe_lt_coe.mp (by dsimp [t]; linarith), lt_trans ht_lt (r ⟨e, hve⟩).2.2⟩
  refine Set.disjoint_left.mp hdisj
    (hrU ((G.edgeMapFrom_mem_halfOpenStar_iff ⟨e, hve⟩).mpr ht_lt))
    (hsubW (G.tangleCompInl_mem_tangleCompBasicOpen_iff.mpr ?_))
  rw [edgeMapFrom_def]
  exact (G.edgeMap_mem_oneComplexTangleRegion_of_mem_Ioo_iff
    (G.orientParam_mem_Ioo (G.orientAt v) G.defaultOrientation e ht_Ioo)).mpr
    ⟨w, Sym2.mem_mk_right v w, hw_compUnion⟩

/-- The edge-interior-free subspace $|G|_\Theta \setminus \mathring{E}$ of Diestel's tangle
compactification, consisting of all vertices and all $\aleph_0$-tangles of `G`. -/
abbrev VertexTangleSpace : Type u :=
  {z : G.TangleCompactification // z ∉ G.tangleCompInl '' G.innerEdgeSet}

/-- The vertex `v` viewed as an element of `G.VertexTangleSpace`. -/
def vertexTangleOfVertex (v : V) : G.VertexTangleSpace :=
  ⟨G.tangleCompInl (G.vertexMap v), fun ⟨_, hx, heq⟩ ↦
    G.vertexMap_notMem_innerEdgeSet v (G.tangleCompInl_injective heq ▸ hx)⟩

@[simp, grind =] theorem coe_vertexTangleOfVertex (v : V) :
    (G.vertexTangleOfVertex v : G.TangleCompactification) = G.tangleCompInl (G.vertexMap v) := rfl

/-- The complement `(G.tangleCompInl '' G.innerEdgeSet)ᶜ` is closed in
`G.TangleCompactification`. -/
theorem isClosed_compl_innerEdgeSet_tangleComp :
    IsClosed (G.tangleCompInl '' G.innerEdgeSet)ᶜ :=
  (G.isOpen_image_tangleCompInl.mpr G.isOpen_innerEdgeSet).isClosed_compl

/-- The edge-interior-free subspace $|G|_\Theta \setminus \mathring{E}$ is compact for every
simple graph `G`. -/
instance instCompactSpaceVertexTangleSpace : CompactSpace G.VertexTangleSpace :=
  isCompact_iff_compactSpace.mp G.isClosed_compl_innerEdgeSet_tangleComp.isCompact

/-- Every vertex point of `G.VertexTangleSpace` is isolated (its singleton is open). -/
theorem isOpen_singleton_vertexTangleSpace (v : V) :
    IsOpen ({G.vertexTangleOfVertex v} : Set G.VertexTangleSpace) := by
  have hpre :
      (Subtype.val : G.VertexTangleSpace → G.TangleCompactification) ⁻¹'
        (G.tangleCompInl '' G.vertexStar v) = {G.vertexTangleOfVertex v} := by
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, coe_vertexTangleOfVertex]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun h ↦ h ▸ ⟨G.vertexMap v,
      G.vertexMap_mem_vertexStar_iff.mpr rfl, rfl⟩⟩
    subst hxz; induction x using G.oneComplex_ind with
    | hv w =>
      exact congrArg (G.tangleCompInl ∘ G.vertexMap) (G.vertexMap_mem_vertexStar_iff.mp hx)
    | he e t ht =>
      exact absurd ⟨G.edgeMap e t, G.edgeMap_mem_innerEdgeSet_iff.mpr ht, rfl⟩ hz
  rw [← hpre]
  exact (G.isOpen_image_tangleCompInl.mpr (G.isOpen_vertexStar v)).preimage continuous_subtype_val

/-- The edge-interior-free subspace $|G|_\Theta \setminus \mathring{E}$ is Hausdorff ($T_2$) for
every simple graph `G` (even when `G` is not locally finite). -/
instance instT2SpaceVertexTangleSpace : T2Space G.VertexTangleSpace := ⟨fun z₁ z₂ hne ↦ by
  have hcases : ∀ z : G.VertexTangleSpace,
      (∃ v : V, z = G.vertexTangleOfVertex v) ∨ (∃ τ : G.InfTangle, z.1 = G.tangleCompInr τ) :=
    fun ⟨z, hz⟩ ↦ by
      induction z using G.tangleComp_ind with
      | hl x =>
        induction x using G.oneComplex_ind with
        | hv v => exact Or.inl ⟨v, Subtype.ext rfl⟩
        | he e t ht =>
          exact absurd ⟨G.edgeMap e t, G.edgeMap_mem_innerEdgeSet_iff.mpr ht, rfl⟩ hz
      | hr τ => exact Or.inr ⟨τ, rfl⟩
  have hsep_v : ∀ (a b : G.VertexTangleSpace) (v : V), a = G.vertexTangleOfVertex v → a ≠ b →
      ∃ U₁ U₂ : Set G.VertexTangleSpace,
        IsOpen U₁ ∧ IsOpen U₂ ∧ a ∈ U₁ ∧ b ∈ U₂ ∧ Disjoint U₁ U₂ := by
    intro a b v rfl hab
    rcases hcases b with ⟨w, rfl⟩ | ⟨τ, hbτ⟩
    · exact ⟨{G.vertexTangleOfVertex v}, {G.vertexTangleOfVertex w},
        G.isOpen_singleton_vertexTangleSpace v, G.isOpen_singleton_vertexTangleSpace w,
        rfl, rfl, Set.disjoint_singleton.mpr hab⟩
    · refine ⟨{G.vertexTangleOfVertex v},
        (Subtype.val : G.VertexTangleSpace → G.TangleCompactification) ⁻¹'
          G.tangleCompBasicOpen {v} Set.univ, G.isOpen_singleton_vertexTangleSpace v,
        (G.isOpen_tangleCompBasicOpen {v} Set.univ).preimage continuous_subtype_val,
        rfl, ?_, Set.disjoint_singleton_left.mpr ?_⟩
      · change b.1 ∈ G.tangleCompBasicOpen {v} Set.univ
        rw [hbτ, tangleCompInr_mem_tangleCompBasicOpen_iff]; exact Filter.univ_mem
      · change G.tangleCompInl (G.vertexMap v) ∉ G.tangleCompBasicOpen {v} Set.univ
        rw [tangleCompInl_mem_tangleCompBasicOpen_iff,
          vertexMap_mem_oneComplexTangleRegion_iff, compUnion_univ]; simp
  rcases hcases z₁ with ⟨v₁, hv₁⟩ | ⟨τ₁, hτ₁⟩
  · exact hsep_v z₁ z₂ v₁ hv₁ hne
  · rcases hcases z₂ with ⟨v₂, hv₂⟩ | ⟨τ₂, hτ₂⟩
    · obtain ⟨U₁, U₂, hU₁, hU₂, hz₂, hz₁, hdisj⟩ := hsep_v z₂ z₁ v₂ hv₂ hne.symm
      exact ⟨U₂, U₁, hU₂, hU₁, hz₁, hz₂, hdisj.symm⟩
    · have hτne : τ₁ ≠ τ₂ := fun h ↦ hne (Subtype.ext (hτ₁.trans ((congrArg _ h).trans hτ₂.symm)))
      obtain ⟨U₁, U₂, hU₁, hU₂, h₁, h₂, hdisj⟩ := G.exists_disjoint_open_tangleCompInr hτne
      exact ⟨Subtype.val ⁻¹' U₁, Subtype.val ⁻¹' U₂,
        hU₁.preimage continuous_subtype_val, hU₂.preimage continuous_subtype_val,
        show z₁.1 ∈ U₁ from hτ₁ ▸ h₁, show z₂.1 ∈ U₂ from hτ₂ ▸ h₂,
        hdisj.preimage Subtype.val⟩⟩

end HausdorffAndVertexTangleSpace

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Positive nontrivial witness: the locally finite two-way infinite path `SimpleGraph.hasse ℤ`
has a Hausdorff tangle compactification. -/
theorem t2Space_tangleCompactification_hasse_int : T2Space (hasse ℤ).TangleCompactification := by
  refine (hasse ℤ).t2Space_tangleCompactification_of_locallyFinite fun v ↦
    ((Set.finite_singleton (v + 1)).insert (v - 1)).subset fun w hw ↦ ?_
  rcases adj_hasse_int_iff.mp hw with h | h <;> simp <;> omega

/-- Positive nontrivial witness: `SimpleGraph.tangleCompInl` is a Hausdorff compactification of
`(SimpleGraph.hasse ℤ).OneComplex`. -/
theorem isHausdorffCompactification_tangleCompInl_hasse_int :
    TopologicalSpace.IsHausdorffCompactification (hasse ℤ).tangleCompInl :=
  ⟨inferInstance, t2Space_tangleCompactification_hasse_int,
    (hasse ℤ).isDenseEmbedding_tangleCompInl⟩

/-- Negative nontrivial witness: the tangle compactification of the infinite star
`SimpleGraph.natStar` is not Hausdorff. -/
theorem not_t2Space_tangleCompactification_natStar : ¬ T2Space natStar.TangleCompactification := by
  rw [natStar.t2Space_tangleCompactification_iff_locallyFinite]; push Not
  refine ⟨none, (Set.infinite_range_of_injective (Option.some_injective ℕ)).mono ?_⟩
  rintro _ ⟨n, rfl⟩; exact Or.inl ⟨rfl, n, rfl⟩

end Witnesses

end

end SimpleGraph
