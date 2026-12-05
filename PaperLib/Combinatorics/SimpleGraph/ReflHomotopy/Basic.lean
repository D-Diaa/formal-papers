module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.VertexSpan.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Reflexive Graph Homomorphisms, Strong Homotopy, and Lattice Adjacency

This module develops reflexive graph homomorphisms `G →ᵣ H`, strong (categorical product)
homotopy `IsReflHomotopyOn` / `ReflHomotopicOn` relative to a vertex subset `A`, equivalence and
congruence laws, step extension, the one-step homotopy criterion, and the integer-lattice
$c_k$-adjacency graphs `cAdjGraph` together with digital intervals and digital spheres.

## Main declarations

- **Reflexive homomorphisms**: `PaperLib.SimpleGraph.ReflHom` (`→ᵣ`),
  `PaperLib.SimpleGraph.ReflHom.ext`, `PaperLib.SimpleGraph.ReflHom.id`,
  `PaperLib.SimpleGraph.ReflHom.comp`, `PaperLib.SimpleGraph.ReflHom.const`,
  `PaperLib.SimpleGraph.ReflHom.fst`, `PaperLib.SimpleGraph.ReflHom.snd`,
  `PaperLib.SimpleGraph.ReflHom.prodMk`, `PaperLib.SimpleGraph.ReflHom.prodMap`,
  `PaperLib.SimpleGraph.Hom.toReflHom`, `PaperLib.SimpleGraph.Iso.toReflHom`,
  `PaperLib.SimpleGraph.ReflHom.induce`, `PaperLib.SimpleGraph.ReflHom.ofLE`,
  `PaperLib.SimpleGraph.ReflHom.map_adjOrEq`.
- **Strong homotopy & congruence**: `PaperLib.SimpleGraph.IsReflHomotopyOn`,
  `PaperLib.SimpleGraph.IsReflHomotopy`, `PaperLib.SimpleGraph.ReflHomotopicOn`,
  `PaperLib.SimpleGraph.ReflHomotopic`, `PaperLib.SimpleGraph.ReflHomotopicOn.refl`,
  `PaperLib.SimpleGraph.ReflHomotopicOn.symm`, `PaperLib.SimpleGraph.ReflHomotopicOn.trans`,
  `PaperLib.SimpleGraph.equivalence_reflHomotopicOn`,
  `PaperLib.SimpleGraph.equivalence_reflHomotopic`, `PaperLib.SimpleGraph.ReflHomotopicOn.mono`,
  `PaperLib.SimpleGraph.ReflHomotopicOn.comp_left`,
  `PaperLib.SimpleGraph.ReflHomotopicOn.comp_right`,
  `PaperLib.SimpleGraph.ReflHomotopicOn.prodMk`,
  `PaperLib.SimpleGraph.IsReflHomotopyOn.extend_steps`.
- **One-step criterion**: `PaperLib.SimpleGraph.oneStepReflHom`,
  `PaperLib.SimpleGraph.isReflHomotopyOn_one_of_forall`,
  `PaperLib.SimpleGraph.reflHomotopicOn_of_oneStep`.
- **Lattice $c_k$-adjacency & spheres**: `PaperLib.Combinatorics.Grid.cAdjGraph`,
  `PaperLib.Combinatorics.Grid.cAdjGraph_one_eq_intLatticeGraph`,
  `PaperLib.Combinatorics.Grid.cAdjGraph_self_adj_iff`,
  `PaperLib.Combinatorics.Grid.cAdjGraph_self_adjOrEq_iff`,
  `PaperLib.Combinatorics.Grid.digitalIntervalSet`,
  `PaperLib.Combinatorics.Grid.digitalIntervalIsoPathGraph`,
  `PaperLib.Combinatorics.Grid.digitalSphereFinset`,
  `PaperLib.Combinatorics.Grid.digitalSphereGraph`,
  `PaperLib.Combinatorics.Grid.digitalSpherePos`,
  `PaperLib.Combinatorics.Grid.digitalSphereNeg`,
  `PaperLib.Combinatorics.Grid.digitalSphereGraph_adjOrEq_iff`.
- **Witnesses**: `PaperLib.Combinatorics.Grid.reflHom_pathGraph_three_to_top`,
  `PaperLib.Combinatorics.Grid.not_hom_pathGraph_three_to_top_collapse`.

## References

- D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2007
  (DOI: 10.1007/978-3-540-71962-5).
- A. Dochtermann, *Hom complexes and homotopy theory in the category of graphs*,
  European J. Combin. 30 (2009), 490–509 (online 2008; DOI: 10.1016/j.ejc.2008.04.009).
- E. Babson, H. Barcelo, M. de Longueville, and R. Laubenbacher, *Homotopy theory of graphs*,
  J. Algebraic Combin. 24 (2006), 31–44 (DOI: 10.1007/s10801-006-9100-0).
- L. Boxer, *A classical construction for the digital fundamental group*,
  J. Math. Imaging Vision 10 (1999), 51–62 (DOI: 10.1023/a:1008370600456).
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Reflexive Graph Homomorphisms -/

section ReflHomAPI

variable {V V₁ V₂ W W₁ W₂ U : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph V₁}
  {G₂ : SimpleGraph V₂} {H : SimpleGraph W} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
  {K : SimpleGraph U}

/-- A reflexive graph homomorphism `G →ᵣ H` is a map `V → W` preserving `SimpleGraph.AdjOrEq`,
so adjacent or equal vertices map to adjacent or equal vertices. -/
abbrev ReflHom {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :=
  RelHom G.AdjOrEq H.AdjOrEq

/-- Scoped infix notation `G →ᵣ H` for reflexive graph homomorphisms
`PaperLib.SimpleGraph.ReflHom`. -/
scoped infixl:50 " →ᵣ " => ReflHom

namespace ReflHom

/-- A reflexive homomorphism maps reflexively adjacent vertices to reflexively adjacent vertices. -/
theorem map_adjOrEq (f : G →ᵣ H) {u v : V} (h : G.AdjOrEq u v) : H.AdjOrEq (f u) (f v) :=
  f.map_rel' h

/-- Extensionality for reflexive graph homomorphisms. -/
theorem ext ⦃f g : G →ᵣ H⦄ (h : ∀ x, f x = g x) : f = g := RelHom.ext h

/-- The identity reflexive graph homomorphism on `G`. -/
@[expose, refl]
protected def id {G : SimpleGraph V} : G →ᵣ G := RelHom.id G.AdjOrEq

lemma id_def (G : SimpleGraph V) : (ReflHom.id : G →ᵣ G) = RelHom.id G.AdjOrEq := rfl

@[simp, norm_cast] lemma coe_id (G : SimpleGraph V) : ⇑(ReflHom.id : G →ᵣ G) = id := rfl

/-- Pointwise evaluation of `PaperLib.SimpleGraph.ReflHom.id`. -/
@[grind =] lemma id_apply (G : SimpleGraph V) (x : V) : (ReflHom.id : G →ᵣ G) x = x := rfl

/-- Composition of reflexive graph homomorphisms. -/
@[expose]
protected def comp (g : H →ᵣ K) (f : G →ᵣ H) : G →ᵣ K := RelHom.comp g f

lemma comp_def (g : H →ᵣ K) (f : G →ᵣ H) : g.comp f = RelHom.comp g f := rfl

@[simp] theorem coe_comp (g : H →ᵣ K) (f : G →ᵣ H) : ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of `PaperLib.SimpleGraph.ReflHom.comp`. -/
@[grind =] lemma comp_apply (g : H →ᵣ K) (f : G →ᵣ H) (x : V) : (g.comp f) x = g (f x) := rfl

/-- Associativity of composition for reflexive graph homomorphisms. -/
theorem comp_assoc (h : K →ᵣ H₁) (g : H →ᵣ K) (f : G →ᵣ H) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp, grind =] theorem comp_id (f : G →ᵣ H) : f.comp ReflHom.id = f := rfl

@[simp, grind =] theorem id_comp (f : G →ᵣ H) : ReflHom.id.comp f = f := rfl

/-- Constant reflexive graph homomorphism sending every vertex of `G` to `w` in `H`. -/
@[expose]
protected def const (G : SimpleGraph V) (H : SimpleGraph W) (w : W) : G →ᵣ H where
  toFun _ := w
  map_rel' _ := H.adjOrEq_refl w

lemma const_def (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    ReflHom.const G H w = ⟨fun _ ↦ w, fun _ ↦ H.adjOrEq_refl w⟩ := rfl

@[simp, grind =] lemma const_apply (G : SimpleGraph V) (H : SimpleGraph W) (w : W) (x : V) :
    ReflHom.const G H w x = w := rfl

/-- First coordinate projection from a strong product `G ⊠ H` as a reflexive homomorphism. -/
@[expose]
protected def fst (G : SimpleGraph V) (H : SimpleGraph W) : G ⊠ H →ᵣ G where
  toFun := Prod.fst
  map_rel' h := (strongProd_adjOrEq_iff.mp h).1

lemma fst_def (G : SimpleGraph V) (H : SimpleGraph W) :
    ReflHom.fst G H = ⟨Prod.fst, fun h ↦ (strongProd_adjOrEq_iff.mp h).1⟩ := rfl

@[simp, grind =] lemma fst_apply (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    ReflHom.fst G H p = p.1 := rfl

/-- Second coordinate projection from a strong product `G ⊠ H` as a reflexive homomorphism. -/
@[expose]
protected def snd (G : SimpleGraph V) (H : SimpleGraph W) : G ⊠ H →ᵣ H where
  toFun := Prod.snd
  map_rel' h := (strongProd_adjOrEq_iff.mp h).2

lemma snd_def (G : SimpleGraph V) (H : SimpleGraph W) :
    ReflHom.snd G H = ⟨Prod.snd, fun h ↦ (strongProd_adjOrEq_iff.mp h).2⟩ := rfl

@[simp, grind =] lemma snd_apply (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    ReflHom.snd G H p = p.2 := rfl

/-- Pairing of two reflexive homomorphisms `f : G →ᵣ H₁` and `g : G →ᵣ H₂` into `H₁ ⊠ H₂`. -/
@[expose]
protected def prodMk (f : G →ᵣ H₁) (g : G →ᵣ H₂) : G →ᵣ H₁ ⊠ H₂ where
  toFun x := (f x, g x)
  map_rel' h := strongProd_adjOrEq_iff.mpr ⟨f.map_adjOrEq h, g.map_adjOrEq h⟩

lemma prodMk_def (f : G →ᵣ H₁) (g : G →ᵣ H₂) :
    ReflHom.prodMk f g = ⟨fun x ↦ (f x, g x),
      fun h ↦ strongProd_adjOrEq_iff.mpr ⟨f.map_adjOrEq h, g.map_adjOrEq h⟩⟩ := rfl

@[simp, grind =] lemma prodMk_apply (f : G →ᵣ H₁) (g : G →ᵣ H₂) (x : V) :
    ReflHom.prodMk f g x = (f x, g x) := rfl

@[simp] lemma fst_comp_prodMk (f : G →ᵣ H₁) (g : G →ᵣ H₂) :
    (ReflHom.fst H₁ H₂).comp (ReflHom.prodMk f g) = f := rfl

@[simp] lemma snd_comp_prodMk (f : G →ᵣ H₁) (g : G →ᵣ H₂) :
    (ReflHom.snd H₁ H₂).comp (ReflHom.prodMk f g) = g := rfl

/-- Product of two reflexive homomorphisms `G₁ →ᵣ H₁` and `G₂ →ᵣ H₂` on strong products. -/
@[expose]
protected def prodMap (f : G₁ →ᵣ H₁) (g : G₂ →ᵣ H₂) : G₁ ⊠ G₂ →ᵣ H₁ ⊠ H₂ where
  toFun p := (f p.1, g p.2)
  map_rel' h :=
    let ⟨h1, h2⟩ := strongProd_adjOrEq_iff.mp h
    strongProd_adjOrEq_iff.mpr ⟨f.map_adjOrEq h1, g.map_adjOrEq h2⟩

lemma prodMap_def (f : G₁ →ᵣ H₁) (g : G₂ →ᵣ H₂) :
    ReflHom.prodMap f g = ⟨fun p ↦ (f p.1, g p.2), fun h ↦
      let ⟨h1, h2⟩ := strongProd_adjOrEq_iff.mp h
      strongProd_adjOrEq_iff.mpr ⟨f.map_adjOrEq h1, g.map_adjOrEq h2⟩⟩ := rfl

@[simp, grind =] lemma prodMap_apply (f : G₁ →ᵣ H₁) (g : G₂ →ᵣ H₂) (p : V₁ × V₂) :
    ReflHom.prodMap f g p = (f p.1, g p.2) := rfl

@[simp] lemma prodMap_id (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ReflHom.prodMap (ReflHom.id : G₁ →ᵣ G₁) (ReflHom.id : G₂ →ᵣ G₂) = ReflHom.id := rfl

@[simp] lemma prodMap_comp (f' : H₁ →ᵣ K) (g' : H₂ →ᵣ G) (f : G₁ →ᵣ H₁) (g : G₂ →ᵣ H₂) :
    (ReflHom.prodMap f' g').comp (ReflHom.prodMap f g) =
      ReflHom.prodMap (f'.comp f) (g'.comp g) := rfl

/-- Inclusion of an induced subgraph `G.induce s` into `G` as a reflexive homomorphism. -/
@[expose]
protected def induce (G : SimpleGraph V) (s : Set V) : G.induce s →ᵣ G where
  toFun := Subtype.val
  map_rel' h := (adjOrEq_iff.mp h).elim (fun h' ↦ Or.inl (induce_adj.mp h'))
    (fun h' ↦ Or.inr (congrArg Subtype.val h'))

lemma induce_def (G : SimpleGraph V) (s : Set V) :
    (ReflHom.induce G s : s → V) = Subtype.val := rfl

@[simp, grind =] lemma induce_apply (G : SimpleGraph V) (s : Set V) (x : s) :
    ReflHom.induce G s x = x.1 := rfl

/-- Inclusion reflexive homomorphism from a smaller graph `G₁ ≤ G₂` to `G₂`. -/
@[expose]
protected def ofLE {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : G₁ →ᵣ G₂ where
  toFun := id
  map_rel' hxy := (adjOrEq_iff.mp hxy).elim (fun hadj ↦ Or.inl (h hadj)) Or.inr

lemma ofLE_def {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : (ReflHom.ofLE h : V → V) = id := rfl

@[simp, grind =] lemma ofLE_apply {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (x : V) :
    ReflHom.ofLE h x = x := rfl

end ReflHom

/-- View a strict graph homomorphism `G →g H` as a reflexive graph homomorphism `G →ᵣ H`. -/
@[expose]
def Hom.toReflHom (f : G →g H) : G →ᵣ H where
  toFun := f
  map_rel' h := (adjOrEq_iff.mp h).elim (fun hadj ↦ Or.inl (f.map_adj hadj))
    (fun heq ↦ Or.inr (congrArg f heq))

lemma Hom.toReflHom_def (f : G →g H) : (Hom.toReflHom f : V → W) = f := rfl

@[simp, grind =] lemma Hom.toReflHom_apply (f : G →g H) (x : V) : Hom.toReflHom f x = f x := rfl

@[simp] lemma Hom.toReflHom_id (G : SimpleGraph V) :
    Hom.toReflHom (_root_.SimpleGraph.Hom.id : G →g G) = ReflHom.id := rfl

@[simp] lemma Hom.toReflHom_comp (g : H →g K) (f : G →g H) :
    Hom.toReflHom (g.comp f) = (Hom.toReflHom g).comp (Hom.toReflHom f) := rfl

/-- View a graph isomorphism `G ≃g H` as a reflexive graph homomorphism `G →ᵣ H`. -/
@[expose]
def Iso.toReflHom (e : G ≃g H) : G →ᵣ H := Hom.toReflHom e.toHom

lemma Iso.toReflHom_def (e : G ≃g H) : Iso.toReflHom e = Hom.toReflHom e.toHom := rfl

@[simp, grind =] lemma Iso.toReflHom_apply (e : G ≃g H) (x : V) : Iso.toReflHom e x = e x := rfl

@[simp] lemma Iso.toReflHom_refl (G : SimpleGraph V) :
    Iso.toReflHom (_root_.SimpleGraph.Iso.refl : G ≃g G) = ReflHom.id := rfl

@[simp] lemma Iso.toReflHom_comp (e₂ : H ≃g K) (e₁ : G ≃g H) :
    Iso.toReflHom (e₂.comp e₁) = (Iso.toReflHom e₂).comp (Iso.toReflHom e₁) := rfl

end ReflHomAPI

/-! ### 2. Strong Homotopy, Equivalence, Congruence, and Step Extension -/

section StrongHomotopy

variable {V W U W₁ W₂ : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}

/-- A reflexive homomorphism `F : G ⊠ pathGraph (k + 1) →ᵣ H` is a `k`-step strong homotopy from
`f` to `g` relative to `A : Set V` if `F(x, 0) = f x`, `F(x, Fin.last k) = g x` for all `x`, and
`F(a, t) = f a` for all `a ∈ A` and all `t`. -/
def IsReflHomotopyOn (A : Set V) (f g : G →ᵣ H) (k : ℕ)
    (F : G ⊠ pathGraph (k + 1) →ᵣ H) : Prop :=
  (∀ x, F (x, 0) = f x) ∧ (∀ x, F (x, Fin.last k) = g x) ∧ ∀ a ∈ A, ∀ t, F (a, t) = f a

lemma isReflHomotopyOn_def (A : Set V) (f g : G →ᵣ H) (k : ℕ)
    (F : G ⊠ pathGraph (k + 1) →ᵣ H) : IsReflHomotopyOn A f g k F =
      ((∀ x, F (x, 0) = f x) ∧ (∀ x, F (x, Fin.last k) = g x) ∧ ∀ a ∈ A, ∀ t, F (a, t) = f a) := by
  rfl

@[grind =] lemma isReflHomotopyOn_iff {A : Set V} {f g : G →ᵣ H} {k : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} : IsReflHomotopyOn A f g k F ↔
      (∀ x, F (x, 0) = f x) ∧ (∀ x, F (x, Fin.last k) = g x) ∧ ∀ a ∈ A, ∀ t, F (a, t) = f a :=
  Iff.rfl

/-- Initial-time slice `F (x, 0) = f x` of a relative strong homotopy. -/
theorem IsReflHomotopyOn.map_zero {A : Set V} {f g : G →ᵣ H} {k : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hF : IsReflHomotopyOn A f g k F) (x : V) :
    F (x, 0) = f x := hF.1 x

/-- Terminal-time slice `F (x, Fin.last k) = g x` of a relative strong homotopy. -/
theorem IsReflHomotopyOn.map_last {A : Set V} {f g : G →ᵣ H} {k : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hF : IsReflHomotopyOn A f g k F) (x : V) :
    F (x, Fin.last k) = g x := hF.2.1 x

/-- Stationarity on the relative subset `A` along a strong homotopy. -/
theorem IsReflHomotopyOn.map_mem {A : Set V} {f g : G →ᵣ H} {k : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hF : IsReflHomotopyOn A f g k F) {a : V} (ha : a ∈ A)
    (t : Fin (k + 1)) : F (a, t) = f a := hF.2.2 a ha t

/-- Endpoints of a relative strong homotopy agree on `A`. -/
theorem IsReflHomotopyOn.eq_on {A : Set V} {f g : G →ᵣ H} {k : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hF : IsReflHomotopyOn A f g k F) {a : V} (ha : a ∈ A) :
    f a = g a := (hF.map_mem ha (Fin.last k)).symm.trans (hF.map_last a)

/-- Unconstrained `k`-step strong homotopy from `f` to `g` (relative to `∅`). -/
def IsReflHomotopy (f g : G →ᵣ H) (k : ℕ) (F : G ⊠ pathGraph (k + 1) →ᵣ H) : Prop :=
  IsReflHomotopyOn ∅ f g k F

lemma isReflHomotopy_def (f g : G →ᵣ H) (k : ℕ) (F : G ⊠ pathGraph (k + 1) →ᵣ H) :
    IsReflHomotopy f g k F = IsReflHomotopyOn ∅ f g k F := by rfl

@[grind =] lemma isReflHomotopy_iff {f g : G →ᵣ H} {k : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} :
    IsReflHomotopy f g k F ↔ (∀ x, F (x, 0) = f x) ∧ (∀ x, F (x, Fin.last k) = g x) := by
  simp [IsReflHomotopy, isReflHomotopyOn_iff]

/-- Two reflexive homomorphisms `f, g : G →ᵣ H` are strongly homotopic relative to `A : Set V`
if there exist `k : ℕ` and a `k`-step strong homotopy from `f` to `g` relative to `A`. -/
def ReflHomotopicOn (A : Set V) (f g : G →ᵣ H) : Prop := ∃ k F, IsReflHomotopyOn A f g k F

lemma reflHomotopicOn_def (A : Set V) (f g : G →ᵣ H) :
    ReflHomotopicOn A f g = ∃ k F, IsReflHomotopyOn A f g k F := by rfl

/-- Unconstrained strong homotopy equivalence `f ≃ g` (relative to `∅`). -/
def ReflHomotopic (f g : G →ᵣ H) : Prop := ReflHomotopicOn ∅ f g

lemma reflHomotopic_def (f g : G →ᵣ H) : ReflHomotopic f g = ReflHomotopicOn ∅ f g := by rfl

/-- Existence characterization of `PaperLib.SimpleGraph.ReflHomotopic`. -/
theorem reflHomotopic_iff {f g : G →ᵣ H} :
    ReflHomotopic f g ↔ ∃ k F, IsReflHomotopy f g k F := Iff.rfl

/-- Reflexive homomorphisms that are strongly homotopic relative to `A` agree on `A`. -/
theorem ReflHomotopicOn.eq_on {A : Set V} {f g : G →ᵣ H} (h : ReflHomotopicOn A f g)
    {a : V} (ha : a ∈ A) : f a = g a := let ⟨_, _, hF⟩ := h; hF.eq_on ha

/-- Monotonicity of `IsReflHomotopyOn` under shrinking the fixed vertex set `B ⊆ A`. -/
theorem IsReflHomotopyOn.mono {A B : Set V} {f g : G →ᵣ H} {k : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hAB : B ⊆ A) (hF : IsReflHomotopyOn A f g k F) :
    IsReflHomotopyOn B f g k F := ⟨hF.1, hF.2.1, fun _ ha t ↦ hF.map_mem (hAB ha) t⟩

/-- Monotonicity of `ReflHomotopicOn` under shrinking the fixed vertex set `B ⊆ A`. -/
theorem ReflHomotopicOn.mono {A B : Set V} {f g : G →ᵣ H} (hAB : B ⊆ A)
    (h : ReflHomotopicOn A f g) : ReflHomotopicOn B f g :=
  let ⟨k, F, hF⟩ := h; ⟨k, F, hF.mono hAB⟩

/-- Any relative strong homotopy yields an unconstrained strong homotopy. -/
theorem ReflHomotopicOn.reflHomotopic {A : Set V} {f g : G →ᵣ H} (h : ReflHomotopicOn A f g) :
    ReflHomotopic f g := h.mono (Set.empty_subset A)

private lemma pathGraph_adjOrEq_mk {n a b : ℕ} {ha : a < n} {hb : b < n}
    (h : a = b ∨ a + 1 = b ∨ b + 1 = a) :
    (pathGraph n).AdjOrEq ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [adjOrEq_iff, pathGraph_adj]
  rcases h with rfl | h1 | h2
  · exact Or.inr rfl
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)

/-- Clamp a path vertex in `pathGraph (k' + 1)` into `pathGraph (k + 1)` via `t ↦ min t k`. -/
def ReflHom.clampPath (k k' : ℕ) : pathGraph (k' + 1) →ᵣ pathGraph (k + 1) where
  toFun t := ⟨min t.1 k, Nat.lt_succ_of_le (min_le_right t.1 k)⟩
  map_rel' {t t'} h := by
    rw [adjOrEq_iff, pathGraph_adj] at h
    refine pathGraph_adjOrEq_mk ?_
    rcases h with (h1 | h2) | rfl <;> omega

lemma ReflHom.clampPath_def (k k' : ℕ) (t : Fin (k' + 1)) :
    ReflHom.clampPath k k' t = ⟨min t.1 k, Nat.lt_succ_of_le (min_le_right t.1 k)⟩ := by rfl

@[simp, grind =] lemma ReflHom.clampPath_val (k k' : ℕ) (t : Fin (k' + 1)) :
    (ReflHom.clampPath k k' t).1 = min t.1 k := by rfl

/-- Extend a `k`-step homotopy `F : G ⊠ pathGraph (k + 1) →ᵣ H` to `k'` steps by clamping time
via `t ↦ min t k`, staying stationary at time `k` for `t ≥ k`. -/
def ReflHom.extendSteps {k : ℕ} (F : G ⊠ pathGraph (k + 1) →ᵣ H) (k' : ℕ) :
    G ⊠ pathGraph (k' + 1) →ᵣ H :=
  F.comp (ReflHom.prodMap ReflHom.id (ReflHom.clampPath k k'))

lemma ReflHom.extendSteps_def {k : ℕ} (F : G ⊠ pathGraph (k + 1) →ᵣ H) (k' : ℕ) :
    F.extendSteps k' = F.comp (ReflHom.prodMap ReflHom.id (ReflHom.clampPath k k')) := by rfl

@[simp, grind =] lemma ReflHom.extendSteps_apply {k : ℕ} (F : G ⊠ pathGraph (k + 1) →ᵣ H)
    (k' : ℕ) (p : V × Fin (k' + 1)) :
    F.extendSteps k' p = F (p.1, ReflHom.clampPath k k' p.2) := by rfl

/-- For `t ≤ k`, `ReflHom.extendSteps` agrees with `F`. -/
theorem ReflHom.extendSteps_apply_of_le {k k' : ℕ} (F : G ⊠ pathGraph (k + 1) →ᵣ H) (x : V)
    {t : Fin (k' + 1)} (ht : t.1 ≤ k) :
    F.extendSteps k' (x, t) = F (x, ⟨t.1, Nat.lt_succ_of_le ht⟩) := by
  have hclamp : ReflHom.clampPath k k' t = ⟨t.1, Nat.lt_succ_of_le ht⟩ := by
    ext; simp [Nat.min_eq_left ht]
  simp [hclamp]

/-- Extending a `k`-step strong homotopy `F` to `k' ≥ k` steps via `ReflHom.extendSteps` yields
a `k'`-step strong homotopy between the same endpoints relative to `A`. -/
theorem IsReflHomotopyOn.extend_steps {A : Set V} {f g : G →ᵣ H} {k k' : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hF : IsReflHomotopyOn A f g k F) (hk : k ≤ k') :
    IsReflHomotopyOn A f g k' (F.extendSteps k') := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun _ ha t ↦ ?_⟩
  · have h0 : ReflHom.clampPath k k' 0 = 0 := by ext; simp
    simpa [h0] using hF.map_zero x
  · have hlast : ReflHom.clampPath k k' (Fin.last k') = Fin.last k := by
      ext; simp [Nat.min_eq_right hk]
    simpa [hlast] using hF.map_last x
  · simpa using hF.map_mem ha (ReflHom.clampPath k k' t)

/-- For times `t ≥ k`, `IsReflHomotopyOn.extend_steps` remains stationary at `g`. -/
theorem IsReflHomotopyOn.extendSteps_apply_of_ge {A : Set V} {f g : G →ᵣ H} {k k' : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hF : IsReflHomotopyOn A f g k F) (x : V)
    {t : Fin (k' + 1)} (ht : k ≤ t.1) : F.extendSteps k' (x, t) = g x := by
  have hlast : ReflHom.clampPath k k' t = Fin.last k := by ext; simp [Nat.min_eq_right ht]
  simpa [hlast] using hF.map_last x

private lemma concat_adj_aux {k₁ k₂ : ℕ} (F₁ : G ⊠ pathGraph (k₁ + 1) →ᵣ H)
    (F₂ : G ⊠ pathGraph (k₂ + 1) →ᵣ H) (hagree : ∀ x, F₁ (x, Fin.last k₁) = F₂ (x, 0))
    {x x' : V} (hx : G.AdjOrEq x x') {t t' : Fin (k₁ + k₂ + 1)} (ht : t.1 ≤ k₁)
    (ht' : ¬ t'.1 ≤ k₁) (htt' : (pathGraph (k₁ + k₂ + 1)).AdjOrEq t t') :
    H.AdjOrEq (F₁ (x, ⟨t.1, Nat.lt_succ_of_le ht⟩)) (F₂ (x', ⟨t'.1 - k₁, by omega⟩)) := by
  rw [adjOrEq_iff, pathGraph_adj] at htt'
  have htk : t.1 = k₁ ∧ t'.1 = k₁ + 1 := by rcases htt' with (h1 | h2) | rfl <;> omega
  have hfin : (⟨t.1, Nat.lt_succ_of_le ht⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by ext; exact htk.1
  rw [hfin, hagree x]
  exact F₂.map_adjOrEq (strongProd_adjOrEq_iff.mpr
    ⟨hx, pathGraph_adjOrEq_mk (ha := Nat.zero_lt_succ k₂) (hb := by omega)
      (Or.inr (Or.inl (by omega)))⟩)

private def concatReflHom {k₁ k₂ : ℕ} (F₁ : G ⊠ pathGraph (k₁ + 1) →ᵣ H)
    (F₂ : G ⊠ pathGraph (k₂ + 1) →ᵣ H) (hagree : ∀ x, F₁ (x, Fin.last k₁) = F₂ (x, 0)) :
    G ⊠ pathGraph (k₁ + k₂ + 1) →ᵣ H where
  toFun p :=
    if ht : p.2.1 ≤ k₁ then F₁ (p.1, ⟨p.2.1, Nat.lt_succ_of_le ht⟩)
    else F₂ (p.1, ⟨p.2.1 - k₁, by omega⟩)
  map_rel' {p q} hpq := by
    rcases p with ⟨x, t⟩; rcases q with ⟨x', t'⟩
    obtain ⟨hx, htt'⟩ := strongProd_adjOrEq_iff.mp hpq
    dsimp only at hx htt'
    by_cases ht : t.1 ≤ k₁ <;> by_cases ht' : t'.1 ≤ k₁
    · simp only [ht, ↓reduceDIte, ht']; rw [adjOrEq_iff, pathGraph_adj] at htt'
      exact F₁.map_adjOrEq (strongProd_adjOrEq_iff.mpr
        ⟨hx, pathGraph_adjOrEq_mk (by rcases htt' with (h1 | h2) | rfl <;> omega)⟩)
    · simp only [ht, ↓reduceDIte, ht']; exact concat_adj_aux F₁ F₂ hagree hx ht ht' htt'
    · simp only [ht, ↓reduceDIte, ht']
      exact H.adjOrEq_symm
        (concat_adj_aux F₁ F₂ hagree (G.adjOrEq_symm hx) ht' ht ((pathGraph _).adjOrEq_symm htt'))
    · simp only [ht, ↓reduceDIte, ht']; rw [adjOrEq_iff, pathGraph_adj] at htt'
      exact F₂.map_adjOrEq (strongProd_adjOrEq_iff.mpr
        ⟨hx, pathGraph_adjOrEq_mk (by rcases htt' with (h1 | h2) | rfl <;> omega)⟩)

/-- Reflexivity of `PaperLib.SimpleGraph.ReflHomotopicOn`. -/
theorem ReflHomotopicOn.refl (A : Set V) (f : G →ᵣ H) : ReflHomotopicOn A f f := by
  refine ⟨0, f.comp (ReflHom.fst G (pathGraph 1)), ?_⟩
  simp [isReflHomotopyOn_iff, Fin.last_zero]

/-- Symmetry of `PaperLib.SimpleGraph.ReflHomotopicOn` via reversing the path interval. -/
theorem ReflHomotopicOn.symm {A : Set V} {f g : G →ᵣ H} (h : ReflHomotopicOn A f g) :
    ReflHomotopicOn A g f := by
  obtain ⟨k, F, hF⟩ := h
  let F' : G ⊠ pathGraph (k + 1) →ᵣ H :=
    F.comp (ReflHom.prodMap ReflHom.id (Iso.toReflHom (TauCeti.pathGraphRevIso (k + 1))))
  refine ⟨k, F', fun x ↦ by simp [F', hF.map_last x], fun x ↦ by simp [F', hF.map_zero x],
    fun _ ha t ↦ by simp [F', hF.map_mem ha, hF.eq_on ha]⟩

/-- Transitivity of `PaperLib.SimpleGraph.ReflHomotopicOn` via path concatenation. -/
theorem ReflHomotopicOn.trans {A : Set V} {f g h : G →ᵣ H} (h₁ : ReflHomotopicOn A f g)
    (h₂ : ReflHomotopicOn A g h) : ReflHomotopicOn A f h := by
  obtain ⟨k₁, F₁, hF₁⟩ := h₁
  obtain ⟨k₂, F₂, hF₂⟩ := h₂
  have hagree : ∀ x, F₁ (x, Fin.last k₁) = F₂ (x, 0) := fun x ↦
    (hF₁.map_last x).trans (hF₂.map_zero x).symm
  refine ⟨k₁ + k₂, concatReflHom F₁ F₂ hagree,
    fun x ↦ by simp [concatReflHom, hF₁.map_zero x], fun x ↦ ?_, fun _ ha t ↦ ?_⟩
  · dsimp [concatReflHom]
    split_ifs with hle
    · have hk₂ : k₂ = 0 := by omega
      subst hk₂
      rw [show (⟨k₁ + 0, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ from Fin.ext (by simp)]
      exact (hF₁.map_last x).trans ((hF₂.map_zero x).symm.trans (hF₂.map_last x))
    · have hlast : (⟨k₁ + k₂ - k₁, by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ :=
        Fin.ext (by dsimp; omega)
      rw [hlast]; exact hF₂.map_last x
  · dsimp [concatReflHom]
    split_ifs <;> [exact hF₁.map_mem ha _; exact (hF₂.map_mem ha _).trans (hF₁.eq_on ha).symm]

/-- Relative strong homotopy `ReflHomotopicOn A` is an equivalence relation on `G →ᵣ H`. -/
theorem equivalence_reflHomotopicOn (G : SimpleGraph V) (H : SimpleGraph W) (A : Set V) :
    Equivalence (ReflHomotopicOn (G := G) (H := H) A) where
  refl := ReflHomotopicOn.refl A; symm := ReflHomotopicOn.symm; trans := ReflHomotopicOn.trans

/-- Reflexivity of `PaperLib.SimpleGraph.ReflHomotopic`. -/
theorem ReflHomotopic.refl (f : G →ᵣ H) : ReflHomotopic f f := ReflHomotopicOn.refl ∅ f

/-- Symmetry of `PaperLib.SimpleGraph.ReflHomotopic`. -/
theorem ReflHomotopic.symm {f g : G →ᵣ H} (h : ReflHomotopic f g) : ReflHomotopic g f :=
  ReflHomotopicOn.symm h

/-- Transitivity of `PaperLib.SimpleGraph.ReflHomotopic`. -/
theorem ReflHomotopic.trans {f g h : G →ᵣ H} (h₁ : ReflHomotopic f g)
    (h₂ : ReflHomotopic g h) : ReflHomotopic f h := ReflHomotopicOn.trans h₁ h₂

/-- Strong homotopy `ReflHomotopic` is an equivalence relation on `G →ᵣ H`. -/
theorem equivalence_reflHomotopic (G : SimpleGraph V) (H : SimpleGraph W) :
    Equivalence (ReflHomotopic (G := G) (H := H)) := equivalence_reflHomotopicOn G H ∅

/-- Post-composition with `m : H →ᵣ K` preserves `IsReflHomotopyOn`. -/
theorem IsReflHomotopyOn.comp_left {A : Set V} {f g : G →ᵣ H} {k : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hF : IsReflHomotopyOn A f g k F) (m : H →ᵣ K) :
    IsReflHomotopyOn A (m.comp f) (m.comp g) k (m.comp F) :=
  ⟨fun x ↦ congrArg m (hF.map_zero x), fun x ↦ congrArg m (hF.map_last x),
    fun _ ha t ↦ congrArg m (hF.map_mem ha t)⟩

/-- Post-composition with `m : H →ᵣ K` preserves `ReflHomotopicOn`. -/
theorem ReflHomotopicOn.comp_left {A : Set V} {f g : G →ᵣ H} (h : ReflHomotopicOn A f g)
    (m : H →ᵣ K) : ReflHomotopicOn A (m.comp f) (m.comp g) :=
  let ⟨k, F, hF⟩ := h; ⟨k, m.comp F, hF.comp_left m⟩

/-- Pre-composition with `m : K →ᵣ G` preserves `IsReflHomotopyOn` over `m ⁻¹' A`. -/
theorem IsReflHomotopyOn.comp_right {A : Set V} {f g : G →ᵣ H} {k : ℕ}
    {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hF : IsReflHomotopyOn A f g k F) (m : K →ᵣ G) :
    IsReflHomotopyOn (m ⁻¹' A) (f.comp m) (g.comp m) k
      (F.comp (ReflHom.prodMap m ReflHom.id)) :=
  ⟨fun x ↦ hF.map_zero (m x), fun x ↦ hF.map_last (m x), fun _ ha t ↦ hF.map_mem ha t⟩

/-- Pre-composition with `m : K →ᵣ G` preserves `ReflHomotopicOn` over `m ⁻¹' A`. -/
theorem ReflHomotopicOn.comp_right {A : Set V} {f g : G →ᵣ H} (h : ReflHomotopicOn A f g)
    (m : K →ᵣ G) : ReflHomotopicOn (m ⁻¹' A) (f.comp m) (g.comp m) :=
  let ⟨k, F, hF⟩ := h; ⟨k, F.comp (ReflHom.prodMap m ReflHom.id), hF.comp_right m⟩

/-- Pairing into strong products `H₁ ⊠ H₂` preserves `ReflHomotopicOn`. -/
theorem ReflHomotopicOn.prodMk {A : Set V} {f₁ g₁ : G →ᵣ H₁} {f₂ g₂ : G →ᵣ H₂}
    (h₁ : ReflHomotopicOn A f₁ g₁) (h₂ : ReflHomotopicOn A f₂ g₂) :
    ReflHomotopicOn A (ReflHom.prodMk f₁ f₂) (ReflHom.prodMk g₁ g₂) := by
  obtain ⟨k₁, F₁, hF₁⟩ := h₁
  obtain ⟨k₂, F₂, hF₂⟩ := h₂
  have hF₁' := hF₁.extend_steps (le_max_left k₁ k₂)
  have hF₂' := hF₂.extend_steps (le_max_right k₁ k₂)
  refine ⟨max k₁ k₂, ReflHom.prodMk (F₁.extendSteps (max k₁ k₂)) (F₂.extendSteps (max k₁ k₂)),
    fun x ↦ by simp [hF₁'.map_zero x, hF₂'.map_zero x],
    fun x ↦ by simp [hF₁'.map_last x, hF₂'.map_last x],
    fun _ ha t ↦ by simp [hF₁'.map_mem ha t, hF₂'.map_mem ha t]⟩

/-- Post-composition with `m : H →ᵣ K` preserves `ReflHomotopic`. -/
theorem ReflHomotopic.comp_left {f g : G →ᵣ H} (h : ReflHomotopic f g) (m : H →ᵣ K) :
    ReflHomotopic (m.comp f) (m.comp g) := ReflHomotopicOn.comp_left h m

/-- Pre-composition with `m : K →ᵣ G` preserves `ReflHomotopic`. -/
theorem ReflHomotopic.comp_right {f g : G →ᵣ H} (h : ReflHomotopic f g) (m : K →ᵣ G) :
    ReflHomotopic (f.comp m) (g.comp m) := by
  rw [reflHomotopic_def] at h ⊢; simpa using ReflHomotopicOn.comp_right h m

/-- Pairing into strong products `H₁ ⊠ H₂` preserves `ReflHomotopic`. -/
theorem ReflHomotopic.prodMk {f₁ g₁ : G →ᵣ H₁} {f₂ g₂ : G →ᵣ H₂}
    (h₁ : ReflHomotopic f₁ g₁) (h₂ : ReflHomotopic f₂ g₂) :
    ReflHomotopic (ReflHom.prodMk f₁ f₂) (ReflHom.prodMk g₁ g₂) := ReflHomotopicOn.prodMk h₁ h₂

/-! ### 3. One-Step Homotopy Criterion -/

/-- The 1-step reflexive homotopy `G ⊠ pathGraph 2 →ᵣ H` interpolating between `f` at `0`
and `g` at `1` when `G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')`. -/
def oneStepReflHom (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) : G ⊠ pathGraph 2 →ᵣ H where
  toFun p := if p.2 = 0 then f p.1 else g p.1
  map_rel' {p q} hpq := by
    rcases p with ⟨x, t⟩; rcases q with ⟨x', t'⟩
    obtain ⟨hx, _⟩ := strongProd_adjOrEq_iff.mp hpq
    fin_cases t <;> fin_cases t'
    · exact f.map_adjOrEq hx
    · exact hfg x x' hx
    · exact H.adjOrEq_symm (hfg x' x (G.adjOrEq_symm hx))
    · exact g.map_adjOrEq hx

lemma oneStepReflHom_def (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) :
    (oneStepReflHom f g hfg : V × Fin 2 → W) = fun p ↦ if p.2 = 0 then f p.1 else g p.1 := by rfl

@[simp, grind =] lemma oneStepReflHom_apply (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) (p : V × Fin 2) :
    oneStepReflHom f g hfg p = if p.2 = 0 then f p.1 else g p.1 := by rfl

/-- Slice at time `0` of `PaperLib.SimpleGraph.oneStepReflHom`. -/
lemma oneStepReflHom_zero (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) (x : V) :
    oneStepReflHom f g hfg (x, 0) = f x := by rfl

/-- Slice at time `1` of `PaperLib.SimpleGraph.oneStepReflHom`. -/
lemma oneStepReflHom_one (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) (x : V) :
    oneStepReflHom f g hfg (x, 1) = g x := by rfl

/-- **One-step homotopy criterion (explicit homotopy)**: if `f, g : G →ᵣ H` agree on `A` and
satisfy `H.AdjOrEq (f x) (g x')` whenever `G.AdjOrEq x x'`, then `oneStepReflHom f g hfg`
is a 1-step strong homotopy from `f` to `g` relative to `A`. -/
theorem isReflHomotopyOn_one_of_forall {A : Set V} {f g : G →ᵣ H} (hA : ∀ a ∈ A, f a = g a)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) :
    IsReflHomotopyOn A f g 1 (oneStepReflHom f g hfg) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun a ha t ↦ ?_⟩
  fin_cases t <;> [rfl; exact (hA a ha).symm]

/-- **One-step homotopy criterion**: if `f, g : G →ᵣ H` agree on `A` and satisfy
`H.AdjOrEq (f x) (g x')` whenever `G.AdjOrEq x x'`, then `ReflHomotopicOn A f g`. -/
theorem reflHomotopicOn_of_oneStep {A : Set V} {f g : G →ᵣ H} (hA : ∀ a ∈ A, f a = g a)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) : ReflHomotopicOn A f g :=
  ⟨1, oneStepReflHom f g hfg, isReflHomotopyOn_one_of_forall hA hfg⟩

end StrongHomotopy

end PaperLib.SimpleGraph

/-! ### 4. Lattice $c_k$-Adjacency Graphs, Digital Intervals, Digital Spheres, and Witnesses -/

namespace PaperLib.Combinatorics.Grid

open SimpleGraph
open PaperLib.SimpleGraph
open _root_.Combinatorics.Grid

/-- The $c_k$-adjacency graph on $\mathbb{Z}^d$ (`Fin d → ℤ`): distinct lattice points $x \ne y$
are adjacent if and only if $\|x - y\|_\infty \le 1$ and $\|x - y\|_1 \le k$. -/
def cAdjGraph (d k : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := x ≠ y ∧ intLInfDist x y ≤ 1 ∧ intL1Dist x y ≤ k
  symm.symm _ _ h :=
    ⟨h.1.symm, by rw [intLInfDist_comm]; exact h.2.1, by rw [intL1Dist_comm]; exact h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency in `PaperLib.Combinatorics.Grid.cAdjGraph` is decidable. -/
instance instDecidableRelCAdjGraphAdj (d k : ℕ) : DecidableRel (cAdjGraph d k).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ intLInfDist x y ≤ 1 ∧ intL1Dist x y ≤ k))

lemma cAdjGraph_def (d k : ℕ) : cAdjGraph d k =
    { Adj := fun x y ↦ x ≠ y ∧ intLInfDist x y ≤ 1 ∧ intL1Dist x y ≤ k
      symm.symm := fun _ _ h ↦
        ⟨h.1.symm, by rw [intLInfDist_comm]; exact h.2.1, by rw [intL1Dist_comm]; exact h.2.2⟩
      loopless.irrefl := fun _ h ↦ h.1 rfl } := by rfl

@[simp, grind =] lemma cAdjGraph_adj {d k : ℕ} {x y : Fin d → ℤ} :
    (cAdjGraph d k).Adj x y ↔ x ≠ y ∧ intLInfDist x y ≤ 1 ∧ intL1Dist x y ≤ k := Iff.rfl

/-- Characterization of reflexive adjacency `AdjOrEq` in
`PaperLib.Combinatorics.Grid.cAdjGraph`. -/
theorem cAdjGraph_adjOrEq_iff {d k : ℕ} {x y : Fin d → ℤ} :
    (cAdjGraph d k).AdjOrEq x y ↔ intLInfDist x y ≤ 1 ∧ intL1Dist x y ≤ k := by
  rw [adjOrEq_iff, cAdjGraph_adj]
  refine ⟨by rintro (⟨_, hinf, hl1⟩ | rfl); exacts [⟨hinf, hl1⟩, by simp], fun ⟨hinf, hl1⟩ ↦ ?_⟩
  by_cases hxy : x = y <;> [exact Or.inr hxy; exact Or.inl ⟨hxy, hinf, hl1⟩]

/-- Monotonicity of `PaperLib.Combinatorics.Grid.cAdjGraph` in the parameter $k$. -/
theorem cAdjGraph_mono (d : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : cAdjGraph d k₁ ≤ cAdjGraph d k₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.trans hk⟩

/-- On $\mathbb{Z}^d$, the $c_1$-adjacency graph `cAdjGraph d 1` coincides with the nearest-neighbor
integer lattice graph `SimpleGraph.intLatticeGraph d`. -/
theorem cAdjGraph_one_eq_intLatticeGraph (d : ℕ) : cAdjGraph d 1 = intLatticeGraph d := by
  ext x y
  rw [cAdjGraph_adj, intLatticeGraph_adj_iff_intL1Dist_eq_one]
  refine ⟨fun ⟨hne, _, hl1⟩ ↦ ?_, fun hl1 ↦ ⟨?_, ?_, hl1.le⟩⟩
  · have hnz : intL1Dist x y ≠ 0 := mt intL1Dist_eq_zero_iff.mp hne
    exact le_antisymm hl1 (Nat.pos_of_ne_zero hnz)
  · rintro rfl; simp at hl1
  · exact (intLInfDist_le_intL1Dist x y).trans hl1.le

/-- On $\mathbb{Z}^d$, `cAdjGraph d d` relates distinct points $x \ne y$ if and only if
$\|x - y\|_\infty \le 1$. -/
theorem cAdjGraph_self_adj_iff {d : ℕ} {x y : Fin d → ℤ} :
    (cAdjGraph d d).Adj x y ↔ x ≠ y ∧ intLInfDist x y ≤ 1 := by
  rw [cAdjGraph_adj]
  refine ⟨fun ⟨hne, hinf, _⟩ ↦ ⟨hne, hinf⟩, fun ⟨hne, hinf⟩ ↦ ⟨hne, hinf, ?_⟩⟩
  exact (intL1Dist_le_mul_intLInfDist x y).trans (by simpa using Nat.mul_le_mul_left d hinf)

/-- On $\mathbb{Z}^d$, reflexive adjacency in `cAdjGraph d d` holds if and only if
$\|x - y\|_\infty \le 1$. -/
theorem cAdjGraph_self_adjOrEq_iff {d : ℕ} {x y : Fin d → ℤ} :
    (cAdjGraph d d).AdjOrEq x y ↔ intLInfDist x y ≤ 1 := by
  rw [cAdjGraph_adjOrEq_iff]
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, (intL1Dist_le_mul_intLInfDist x y).trans (by simpa using Nat.mul_le_mul_left d h)⟩⟩

/-- The digital interval $I_m = \{x \in \mathbb{Z}^1 \mid 0 \le x_0 \le m\}$. -/
def digitalIntervalSet (m : ℕ) : Set (Fin 1 → ℤ) := {x | 0 ≤ x 0 ∧ x 0 ≤ m}

lemma digitalIntervalSet_def (m : ℕ) :
    digitalIntervalSet m = {x : Fin 1 → ℤ | 0 ≤ x 0 ∧ x 0 ≤ m} := by rfl

@[simp, grind =] lemma mem_digitalIntervalSet {m : ℕ} {x : Fin 1 → ℤ} :
    x ∈ digitalIntervalSet m ↔ 0 ≤ x 0 ∧ x 0 ≤ (m : ℤ) := Iff.rfl

/-- The induced subgraph of `cAdjGraph 1 1` on `digitalIntervalSet m` is isomorphic to
`pathGraph (m + 1)`. -/
def digitalIntervalIsoPathGraph (m : ℕ) :
    (cAdjGraph 1 1).induce (digitalIntervalSet m) ≃g pathGraph (m + 1) where
  toFun x := ⟨(x.1 0).toNat, by have hx := mem_digitalIntervalSet.mp x.2; omega⟩
  invFun i := ⟨fun _ ↦ (i.1 : ℤ), mem_digitalIntervalSet.mpr ⟨Int.natCast_nonneg _, by omega⟩⟩
  left_inv x := by ext j; fin_cases j; exact Int.toNat_of_nonneg (mem_digitalIntervalSet.mp x.2).1
  right_inv i := by ext; simp
  map_rel_iff' {x y} := by
    rw [induce_adj, cAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_adj, Fin.sum_univ_one,
      pathGraph_adj]
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (mem_digitalIntervalSet.mp x.2).1
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (mem_digitalIntervalSet.mp y.2).1
    simp only [Equiv.coe_fn_mk, ha, hb, Int.toNat_natCast, ← Int.natCast_natAbs]; omega

@[simp, grind =] lemma digitalIntervalIsoPathGraph_apply (m : ℕ) (x : digitalIntervalSet m) :
    (digitalIntervalIsoPathGraph m x).1 = (x.1 0).toNat := by rfl

@[simp, grind =] lemma digitalIntervalIsoPathGraph_symm_apply (m : ℕ) (i : Fin (m + 1))
    (j : Fin 1) : ((digitalIntervalIsoPathGraph m).symm i : Fin 1 → ℤ) j = i.1 := by rfl

/-- The finite set of $2(n + 1)$ vertices $\{\pm e_0, \dots, \pm e_n\} \subset \mathbb{Z}^{n+1}$
forming the digital $n$-sphere. -/
def digitalSphereFinset (n : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  (Finset.univ.image fun i : Fin (n + 1) ↦ intAxisPoint (n + 1) i 1) ∪
    (Finset.univ.image fun i : Fin (n + 1) ↦ intAxisPoint (n + 1) i (-1))

lemma digitalSphereFinset_def (n : ℕ) : digitalSphereFinset n =
    (Finset.univ.image fun i : Fin (n + 1) ↦ intAxisPoint (n + 1) i 1) ∪
      (Finset.univ.image fun i : Fin (n + 1) ↦ intAxisPoint (n + 1) i (-1)) := by rfl

@[simp, grind =] lemma mem_digitalSphereFinset {n : ℕ} {x : Fin (n + 1) → ℤ} :
    x ∈ digitalSphereFinset n ↔
      ∃ i : Fin (n + 1), x = intAxisPoint (n + 1) i 1 ∨ x = intAxisPoint (n + 1) i (-1) := by
  rw [digitalSphereFinset_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  refine ⟨by rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, by simp⟩,
    by rintro ⟨i, rfl | rfl⟩ <;> [exact Or.inl ⟨i, Finset.mem_univ i, rfl⟩;
      exact Or.inr ⟨i, Finset.mem_univ i, rfl⟩]⟩

/-- The digital $n$-sphere `digitalSphereFinset n` has cardinality $2(n + 1)$. -/
@[simp, grind =] theorem card_digitalSphereFinset (n : ℕ) :
    (digitalSphereFinset n).card = 2 * (n + 1) := by
  have heq : digitalSphereFinset n = intLatticeNeighbors (0 : Fin (n + 1) → ℤ) := by
    ext x
    rw [mem_digitalSphereFinset, mem_intLatticeNeighbors,
      intLatticeGraph_adj_iff_exists_unique_coord]
    constructor
    · rintro ⟨i, rfl | rfl⟩ <;> exact ⟨i, fun j hj ↦ by simp [hj], by simp⟩
    · rintro ⟨i, hzero, habs⟩
      simp only [Pi.zero_apply, zero_sub, abs_neg, abs_eq (zero_le_one' ℤ)] at habs
      refine ⟨i, habs.imp (fun h ↦ funext fun j ↦ ?_) (fun h ↦ funext fun j ↦ ?_)⟩ <;>
        · by_cases hj : j = i <;> [(subst hj; simp [h]); simp [hj, (hzero j hj).symm]]
  rw [heq, card_intLatticeNeighbors]

/-- The digital $n$-sphere graph on `digitalSphereFinset n` induced by `cAdjGraph (n + 1) n`. -/
def digitalSphereGraph (n : ℕ) : SimpleGraph (digitalSphereFinset n) :=
  (cAdjGraph (n + 1) n).induce (digitalSphereFinset n : Set _)

/-- Adjacency in `PaperLib.Combinatorics.Grid.digitalSphereGraph` is decidable. -/
instance instDecidableRelDigitalSphereGraphAdj (n : ℕ) :
    DecidableRel (digitalSphereGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((cAdjGraph (n + 1) n).Adj u.1 v.1))

lemma digitalSphereGraph_def (n : ℕ) :
    digitalSphereGraph n = (cAdjGraph (n + 1) n).induce (digitalSphereFinset n : Set _) := by rfl

@[simp, grind =] lemma digitalSphereGraph_adj {n : ℕ} {u v : digitalSphereFinset n} :
    (digitalSphereGraph n).Adj u v ↔ (cAdjGraph (n + 1) n).Adj u.1 v.1 := Iff.rfl

/-- The positive axis vertex $+e_i$ of `PaperLib.Combinatorics.Grid.digitalSphereFinset` `n`. -/
def digitalSpherePos (n : ℕ) (i : Fin (n + 1)) : digitalSphereFinset n :=
  ⟨intAxisPoint (n + 1) i 1, mem_digitalSphereFinset.mpr ⟨i, Or.inl rfl⟩⟩

lemma digitalSpherePos_def (n : ℕ) (i : Fin (n + 1)) : digitalSpherePos n i =
    ⟨intAxisPoint (n + 1) i 1, mem_digitalSphereFinset.mpr ⟨i, Or.inl rfl⟩⟩ := by rfl

@[simp, grind =] lemma digitalSpherePos_coe (n : ℕ) (i : Fin (n + 1)) :
    (digitalSpherePos n i : Fin (n + 1) → ℤ) = intAxisPoint (n + 1) i 1 := by rfl

/-- The negative axis vertex $-e_i$ of `PaperLib.Combinatorics.Grid.digitalSphereFinset` `n`. -/
def digitalSphereNeg (n : ℕ) (i : Fin (n + 1)) : digitalSphereFinset n :=
  ⟨intAxisPoint (n + 1) i (-1), mem_digitalSphereFinset.mpr ⟨i, Or.inr rfl⟩⟩

lemma digitalSphereNeg_def (n : ℕ) (i : Fin (n + 1)) : digitalSphereNeg n i =
    ⟨intAxisPoint (n + 1) i (-1), mem_digitalSphereFinset.mpr ⟨i, Or.inr rfl⟩⟩ := by rfl

@[simp, grind =] lemma digitalSphereNeg_coe (n : ℕ) (i : Fin (n + 1)) :
    (digitalSphereNeg n i : Fin (n + 1) → ℤ) = intAxisPoint (n + 1) i (-1) := by rfl

private lemma intLInfDist_intAxisPoint_le_one {d : ℕ} {i j : Fin d} {s₁ s₂ : ℤ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hij : i ≠ j) :
    intLInfDist (intAxisPoint d i s₁) (intAxisPoint d j s₂) ≤ 1 := by
  refine intLInfDist_le_iff.mpr fun k ↦ ?_
  by_cases hki : k = i <;> by_cases hkj : k = j
  · exact absurd (hki.symm.trans hkj) hij
  · subst hki; simp only [intAxisPoint_apply_self, intAxisPoint_apply_of_ne _ _ hij, sub_zero]
    rcases hs₁ with rfl | rfl <;> decide
  · subst hkj; simp only [intAxisPoint_apply_of_ne _ _ (Ne.symm hij), intAxisPoint_apply_self,
      zero_sub, Int.natAbs_neg]
    rcases hs₂ with rfl | rfl <;> decide
  · simp [hki, hkj]

private lemma intL1Dist_intAxisPoint_eq_two {d : ℕ} {i j : Fin d} {s₁ s₂ : ℤ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (hij : i ≠ j) :
    intL1Dist (intAxisPoint d i s₁) (intAxisPoint d j s₂) = 2 := by
  rw [intL1Dist_def, intL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hsum0 : ∑ k ∈ (Finset.univ.erase i).erase j,
      ((intAxisPoint d i s₁ - intAxisPoint d j s₂) k).natAbs = 0 := Finset.sum_eq_zero fun k hk ↦ by
    simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
  rw [hsum0, add_zero]
  simp only [Pi.sub_apply, intAxisPoint_apply, ↓reduceIte, hij, Ne.symm hij, sub_zero, zero_sub,
    Int.natAbs_neg]
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> decide

private lemma digitalSphere_mem_sign {n : ℕ} (u : digitalSphereFinset n) :
    ∃ (i : Fin (n + 1)) (s : ℤ), (s = 1 ∨ s = -1) ∧ u.1 = intAxisPoint (n + 1) i s := by
  obtain ⟨i, hi | hi⟩ := mem_digitalSphereFinset.mp u.2
  · exact ⟨i, 1, Or.inl rfl, hi⟩
  · exact ⟨i, -1, Or.inr rfl, hi⟩

/-- For every `n ≥ 2`, two vertices of `digitalSphereGraph n` are reflexively adjacent if and
only if they are non-antipodal: `u ≠ -v`. -/
theorem digitalSphereGraph_adjOrEq_iff {n : ℕ} (hn : 2 ≤ n) (u v : digitalSphereFinset n) :
    (digitalSphereGraph n).AdjOrEq u v ↔ (u : Fin (n + 1) → ℤ) ≠ -(v : Fin (n + 1) → ℤ) := by
  have hsub : (digitalSphereGraph n).AdjOrEq u v ↔ (cAdjGraph (n + 1) n).AdjOrEq u.1 v.1 := by
    rw [adjOrEq_iff, adjOrEq_iff, digitalSphereGraph_adj, Subtype.ext_iff]
  rw [hsub, cAdjGraph_adjOrEq_iff]
  obtain ⟨i, s₁, hs₁, hu⟩ := digitalSphere_mem_sign u
  obtain ⟨j, s₂, hs₂, hv⟩ := digitalSphere_mem_sign v
  rw [hu, hv]
  by_cases hij : i = j
  · subst hij
    by_cases hs : s₁ = s₂
    · subst hs; simp only [intLInfDist_self, Nat.zero_le, intL1Dist_self, and_self, true_iff]
      intro h; have hi := congr_fun h i; simp only [Pi.neg_apply, intAxisPoint_apply_self] at hi
      omega
    · have hsopp : s₁ = -s₂ := by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
      subst hsopp
      refine ⟨fun ⟨hinf, _⟩ ↦ ?_, fun hne ↦ absurd (intAxisPoint_neg _ _ _).symm hne⟩
      have h2 := (intLInfDist_le_iff.mp hinf) i; simp only [intAxisPoint_apply_self] at h2; omega
  · refine ⟨fun _ h ↦ ?_, fun _ ↦
        ⟨intLInfDist_intAxisPoint_le_one hs₁ hs₂ hij,
          (intL1Dist_intAxisPoint_eq_two hs₁ hs₂ hij).symm ▸ hn⟩⟩
    have hi := congr_fun h i
    simp only [Pi.neg_apply, intAxisPoint_apply_self, intAxisPoint_apply_of_ne _ _ hij,
      neg_zero] at hi
    rcases hs₁ with rfl | rfl <;> simp at hi

/-! ### 5. Concrete Witnesses -/

/-- Witness separating reflexive homomorphisms from strict graph homomorphisms: there exists a
reflexive homomorphism `pathGraph 3 →ᵣ (⊤ : SimpleGraph (Fin 3))` collapsing vertices `0` and `1`
while sending `2` to `1`. -/
theorem reflHom_pathGraph_three_to_top :
    ∃ f : pathGraph 3 →ᵣ (⊤ : SimpleGraph (Fin 3)), f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 1 :=
  ⟨⟨fun i ↦ if i = 2 then 1 else 0, fun {u v} _ ↦ by
    rw [adjOrEq_iff, top_adj]
    exact ne_or_eq (if u = 2 then (1 : Fin 3) else 0) (if v = 2 then 1 else 0)⟩, rfl, rfl, rfl⟩

/-- No strict graph homomorphism `pathGraph 3 →g (⊤ : SimpleGraph (Fin 3))` can collapse an edge
of `pathGraph 3` (`f 0 = f 1` or `f 1 = f 2`). -/
theorem not_hom_pathGraph_three_to_top_collapse :
    ¬ ∃ f : pathGraph 3 →g (⊤ : SimpleGraph (Fin 3)), f 0 = f 1 ∨ f 1 = f 2 := by
  rintro ⟨f, h01 | h12⟩
  · exact (f.map_adj (pathGraph_adj.mpr (Or.inl rfl))) h01
  · exact (f.map_adj (pathGraph_adj.mpr (Or.inl rfl))) h12

private lemma digitalSphere_two_adj {u v : digitalSphereFinset 2}
    (hne0 : (u : Fin 3 → ℤ) 0 ≠ (v : Fin 3 → ℤ) 0)
    (hopp0 : (u : Fin 3 → ℤ) 0 ≠ -(v : Fin 3 → ℤ) 0) : (digitalSphereGraph 2).Adj u v := by
  have hne : u ≠ v := fun h ↦ hne0 (congr_fun (congrArg Subtype.val h) 0)
  have h1 := (digitalSphereGraph_adjOrEq_iff (n := 2) (by decide) u v).mpr
    fun h ↦ hopp0 (congr_fun h 0)
  exact (adjOrEq_iff.mp h1).resolve_right hne

-- Concrete adjacency witness on the 6-point digital 2-sphere `digitalSphereGraph 2`: distinct
-- non-antipodal basis vectors `+e₀`, `+e₁`, `-e₁` are adjacent.
example :
    (digitalSphereFinset 2).card = 6 ∧
      (digitalSphereGraph 2).Adj (digitalSpherePos 2 0) (digitalSpherePos 2 1) ∧
      (digitalSphereGraph 2).Adj (digitalSpherePos 2 0) (digitalSphereNeg 2 1) :=
  ⟨by simp, digitalSphere_two_adj (by simp) (by simp), digitalSphere_two_adj (by simp) (by simp)⟩

-- Concrete non-adjacency witness on the digital 2-sphere `digitalSphereGraph 2`: opposite basis
-- vectors `+e₀` and `-e₀` are neither adjacent nor reflexively adjacent.
example :
    ¬ (digitalSphereGraph 2).Adj (digitalSpherePos 2 0) (digitalSphereNeg 2 0) ∧
      ¬ (digitalSphereGraph 2).AdjOrEq (digitalSpherePos 2 0) (digitalSphereNeg 2 0) := by
  have hnot : ¬ (digitalSphereGraph 2).AdjOrEq (digitalSpherePos 2 0) (digitalSphereNeg 2 0) := by
    rw [digitalSphereGraph_adjOrEq_iff (by decide)]
    push Not; simp
  exact ⟨fun hadj ↦ hnot (Or.inl hadj), hnot⟩

end PaperLib.Combinatorics.Grid
