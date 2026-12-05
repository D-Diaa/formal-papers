module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Automorphism Groups of Simple Graphs: Frucht and de Groot–Sabidussi Theorems

This module proves **Frucht's Theorem** (1939) for finite groups and the
**de Groot–Sabidussi Theorem** (1959/1960) for arbitrary groups in full universe-polymorphic
generality on Mathlib's `SimpleGraph V` and its automorphism group `Γ ≃g Γ`:

1. **Complement automorphism isomorphism**: `SimpleGraph.complAutMulEquiv` constructs `(Γ ≃g Γ) ≃*
   (Γᶜ ≃g Γᶜ)`, yielding `SimpleGraph.exists_nonempty_edgeSet_of_nontrivial_of_iso`.
2. **Six-vertex rigid graph**: `SimpleGraph.rigidSixGraph` on `Fin 6` (triangle `{0, 1, 2}` plus
   `2 - 3 - 4` and `1 - 5`) has `6` edges and trivial automorphism group, contrasted with `K_2`.
3. **Unified well-ordered Cayley–anchor graph**: for any group `G : Type u`,
   `SimpleGraph.fruchtGraph G` on `SimpleGraph.FruchtVertex G : Type u` combines subdivided colored
   Cayley arcs, a rigid `WellOrderingRel` half-graph on colors and steps, and a `5`-clique of
   anchors with pendant paths of lengths `1, …, 5`. It always has non-empty edge set, has
   `2 * |G| ^ 2 + 3 * |G| + 20` vertices when `G` is finite, and satisfies
   `SimpleGraph.fruchtLeftMulIso G : G ≃* (fruchtGraph G ≃g fruchtGraph G)`.
4. **Universality theorems**: `SimpleGraph.exists_simpleGraph_aut_mulEquiv` (de Groot–Sabidussi),
   `SimpleGraph.exists_finite_simpleGraph_aut_mulEquiv`, and
   `SimpleGraph.exists_fintype_simpleGraph_aut_mulEquiv` (Frucht).

## Main declarations

- Complement automorphisms: `SimpleGraph.complAut`, `SimpleGraph.complAutMulEquiv`,
  `SimpleGraph.exists_nonempty_edgeSet_of_nontrivial_of_iso`,
  `SimpleGraph.edgeSet_eq_empty_of_subsingleton`.
- Six-vertex rigid graph & contrast: `SimpleGraph.rigidSixGraph`,
  `SimpleGraph.rigidSixGraph_edgeSet_nonempty`, `SimpleGraph.rigidSixGraph_card_edgeFinset`,
  `SimpleGraph.rigidSixGraph_aut_eq_one`, `SimpleGraph.instSubsingletonAutRigidSixGraph`,
  `SimpleGraph.nontrivial_aut_top_fin_two`.
- Unified Frucht–Sabidussi graph: `SimpleGraph.FruchtVertex`,
  `SimpleGraph.FruchtVertex.equivSum`, `SimpleGraph.card_fruchtVertex`, `SimpleGraph.fruchtGraph`,
  `SimpleGraph.fruchtGraph_edgeSet_nonempty`, `SimpleGraph.fruchtLeftMulAut`,
  `SimpleGraph.fruchtLeftMulIso`.
- Main universality theorems: `SimpleGraph.exists_simpleGraph_aut_mulEquiv`,
  `SimpleGraph.exists_finite_simpleGraph_aut_mulEquiv`,
  `SimpleGraph.exists_fintype_simpleGraph_aut_mulEquiv`.
-/

public section

universe u

namespace SimpleGraph

/-! ### 1. Complement Automorphism Isomorphism -/

section ComplementAut

variable {V : Type*}

/-- Every automorphism of `Γ` is also an automorphism of `Γᶜ`, acting identically on vertices. -/
@[expose]
def complAut (Γ : SimpleGraph V) (φ : Γ ≃g Γ) : Γᶜ ≃g Γᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by simp [compl_adj, EmbeddingLike.apply_eq_iff_eq, φ.map_rel_iff]

/-- Definitional unfolding of `complAut` on vertices. -/
lemma complAut_def (Γ : SimpleGraph V) (φ : Γ ≃g Γ) : (complAut Γ φ : V → V) = φ := rfl

@[simp, grind =] lemma complAut_apply (Γ : SimpleGraph V) (φ : Γ ≃g Γ) (v : V) :
    complAut Γ φ v = φ v := rfl

@[simp, grind =] lemma complAut_symm_apply (Γ : SimpleGraph V) (φ : Γ ≃g Γ) (v : V) :
    (complAut Γ φ).symm v = φ.symm v := rfl

/-- The canonical group isomorphism `(Γ ≃g Γ) ≃* (Γᶜ ≃g Γᶜ)` (`prop:sg_compl_aut_iso`). -/
@[expose]
def complAutMulEquiv (Γ : SimpleGraph V) : (Γ ≃g Γ) ≃* (Γᶜ ≃g Γᶜ) where
  toFun := complAut Γ
  invFun φ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' {v w} := by
        have h := @RelIso.map_rel_iff _ _ _ _ φ v w
        simp only [compl_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq] at h
        by_cases hvw : v = w
        · subst hvw; simp
        · simpa [hvw] using not_congr h }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Definitional unfolding of `complAutMulEquiv`. -/
lemma complAutMulEquiv_def (Γ : SimpleGraph V) (φ : Γ ≃g Γ) :
    complAutMulEquiv Γ φ = complAut Γ φ := rfl

@[simp, grind =] lemma complAutMulEquiv_apply (Γ : SimpleGraph V) (φ : Γ ≃g Γ) (v : V) :
    complAutMulEquiv Γ φ v = φ v := rfl

@[simp, grind =] lemma complAutMulEquiv_symm_apply (Γ : SimpleGraph V) (φ : Γᶜ ≃g Γᶜ) (v : V) :
    (complAutMulEquiv Γ).symm φ v = φ v := rfl

/-- On a `[Nontrivial V]` carrier, every `Γ` admits a graph `Γ'` on `V` with non-empty edge set and
isomorphic automorphism group (`prop:sg_compl_aut_iso`). -/
theorem exists_nonempty_edgeSet_of_nontrivial_of_iso [Nontrivial V] (Γ : SimpleGraph V) :
    ∃ Γ' : SimpleGraph V, Γ'.edgeSet.Nonempty ∧ Nonempty ((Γ ≃g Γ) ≃* (Γ' ≃g Γ')) := by
  by_cases h : Γ.edgeSet.Nonempty
  · exact ⟨Γ, h, ⟨MulEquiv.refl (Γ ≃g Γ)⟩⟩
  · refine ⟨Γᶜ, ?_, ⟨complAutMulEquiv Γ⟩⟩
    have hbot : Γ = ⊥ := not_imp_comm.mp edgeSet_nonempty.mpr h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    exact ⟨s(x, y), by rw [mem_edgeSet, hbot, compl_bot, top_adj]; exact hxy⟩

/-- Sharpness of `[Nontrivial V]` in `exists_nonempty_edgeSet_of_nontrivial_of_iso`: on a
subsingleton vertex type, every simple graph has empty edge set (`rem:sg_frucht_witnesses`). -/
theorem edgeSet_eq_empty_of_subsingleton [Subsingleton V] (Γ : SimpleGraph V) :
    Γ.edgeSet = ∅ := by ext e; exact Sym2.ind (fun u v ↦ by simp [Subsingleton.elim u v]) e

end ComplementAut

/-! ### 2. Explicit Six-Vertex Rigid Graph and Contrast Witness -/

section RigidSixGraph

/-- The 6-vertex, 6-edge asymmetric simple graph on `Fin 6` consisting of the triangle `{0, 1, 2}`
with attached paths `2 - 3 - 4` and `1 - 5` (`def:sg_rigid_six`). -/
@[expose]
def rigidSixGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 1 ∧ j = 5)

/-- Definitional characterization of `rigidSixGraph`. -/
lemma rigidSixGraph_def :
    rigidSixGraph = SimpleGraph.fromRel fun i j : Fin 6 ↦
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 1 ∧ j = 5) := rfl

/-- Explicit symmetric characterization of adjacency in `rigidSixGraph`. -/
@[simp, grind =]
theorem rigidSixGraph_adj (i j : Fin 6) :
    rigidSixGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> simp [rigidSixGraph]

/-- Decidable adjacency instance for `rigidSixGraph`. -/
instance instDecidableRelRigidSixGraphAdj : DecidableRel rigidSixGraph.Adj := fun i j ↦
  decidable_of_iff _ (rigidSixGraph_adj i j).symm

/-- `rigidSixGraph` has non-empty edge set (`prop:sg_rigid_six_aut`). -/
theorem rigidSixGraph_edgeSet_nonempty : rigidSixGraph.edgeSet.Nonempty := ⟨s(0, 1), by simp⟩

/-- `rigidSixGraph` has exactly `6` edges (`prop:sg_rigid_six_aut`). -/
theorem rigidSixGraph_card_edgeFinset : rigidSixGraph.edgeFinset.card = 6 := by decide

private lemma rigidSixGraph_degree_vals :
    rigidSixGraph.degree 0 = 2 ∧ rigidSixGraph.degree 1 = 3 ∧ rigidSixGraph.degree 2 = 3 ∧
    rigidSixGraph.degree 3 = 2 ∧ rigidSixGraph.degree 4 = 1 ∧ rigidSixGraph.degree 5 = 1 := by
  decide

/-- Every automorphism of `rigidSixGraph` is the identity (`prop:sg_rigid_six_aut`). -/
theorem rigidSixGraph_aut_eq_one (φ : rigidSixGraph ≃g rigidSixGraph) : φ = 1 := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := rigidSixGraph_degree_vals
  have hdeg : ∀ v, rigidSixGraph.degree (φ v) = rigidSixGraph.degree v := fun v ↦ φ.degree_eq v
  have h4 : φ 4 = 4 := by
    have h4d := hdeg 4; have h3d := hdeg 3
    have h34 : rigidSixGraph.Adj (φ 3) (φ 4) := φ.map_rel_iff.mpr (by decide)
    have hv : φ 4 = 4 ∨ φ 4 = 5 := by generalize φ 4 = w at h4d; fin_cases w <;> simp_all
    refine hv.resolve_right fun h ↦ ?_
    rw [h] at h34
    have hu : φ 3 = 1 := by generalize φ 3 = u at h34; fin_cases u <;> simp_all
    rw [hu, hd1, hd3] at h3d; omega
  have h5 : φ 5 = 5 := by
    have h5d := hdeg 5
    have hv : φ 5 = 4 ∨ φ 5 = 5 := by generalize φ 5 = w at h5d; fin_cases w <;> simp_all
    exact hv.resolve_left fun h ↦ by have := φ.injective (h.trans h4.symm); omega
  have h3 : φ 3 = 3 := by
    have h34 : rigidSixGraph.Adj (φ 3) 4 := h4 ▸ φ.map_rel_iff.mpr (by decide)
    generalize φ 3 = u at h34; fin_cases u <;> simp_all
  have h1 : φ 1 = 1 := by
    have h15 : rigidSixGraph.Adj (φ 1) 5 := h5 ▸ φ.map_rel_iff.mpr (by decide)
    generalize φ 1 = u at h15; fin_cases u <;> simp_all
  have h2 : φ 2 = 2 := by
    have h2d := hdeg 2
    have hv : φ 2 = 1 ∨ φ 2 = 2 := by generalize φ 2 = w at h2d; fin_cases w <;> simp_all
    exact hv.resolve_left fun h ↦ by have := φ.injective (h.trans h1.symm); omega
  have h0 : φ 0 = 0 := by
    have h0d := hdeg 0
    have hv : φ 0 = 0 ∨ φ 0 = 3 := by generalize φ 0 = w at h0d; fin_cases w <;> simp_all
    exact hv.resolve_right fun h ↦ by have := φ.injective (h.trans h3.symm); omega
  apply RelIso.ext; intro v; fin_cases v <;> simp [h0, h1, h2, h3, h4, h5]

/-- The automorphism group of `rigidSixGraph` is a subsingleton (`prop:sg_rigid_six_aut`). -/
instance instSubsingletonAutRigidSixGraph : Subsingleton (rigidSixGraph ≃g rigidSixGraph) :=
  ⟨fun φ ψ ↦ (rigidSixGraph_aut_eq_one φ).trans (rigidSixGraph_aut_eq_one ψ).symm⟩

/-- Contrast witness (`prop:sg_rigid_six_aut`, `rem:sg_frucht_witnesses`): `K_2` on `Fin 2` has a
nontrivial automorphism group. -/
theorem nontrivial_aut_top_fin_two :
    Nontrivial ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) := by
  refine ⟨1, SimpleGraph.Iso.completeGraph (Equiv.swap 0 1), fun h ↦ ?_⟩
  have h0 : (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0 := DFunLike.congr_fun h 0
  simp at h0

end RigidSixGraph

/-! ### 3. Unified Well-Ordered Cayley–Anchor Construction -/

/-- Vertex type for the unified Frucht / de Groot–Sabidussi graph associated to `G : Type u`
(`def:sg_frucht_graph`), of cardinality `2 * |G| ^ 2 + 3 * |G| + 20` when `G` is finite. -/
inductive FruchtVertex (G : Type u) : Type u
  /-- Group element vertices `v(g)`. -/
  | vert : G → FruchtVertex G
  /-- First subdivision vertices `a(g, s)` for Cayley arcs `(g, g * s)` of color `s`. -/
  | arcA : G → G → FruchtVertex G
  /-- Second subdivision vertices `b(g, s)` for Cayley arcs `(g, g * s)` of color `s`. -/
  | arcB : G → G → FruchtVertex G
  /-- Color vertices `c(s)`. -/
  | color : G → FruchtVertex G
  /-- Half-graph step vertices `p(s)` locking the well-order on colors. -/
  | step : G → FruchtVertex G
  /-- Anchor clique vertices `u_k` (`k : Fin 5`) separating the five main vertex classes. -/
  | anchor : Fin 5 → FruchtVertex G
  /-- Pendant tail vertices `t_{k, j}` (`j : Fin (k.val + 1)`) giving `anchor k` tail `k + 1`. -/
  | tail : (k : Fin 5) → Fin (k.val + 1) → FruchtVertex G
  deriving DecidableEq

namespace FruchtVertex

/-- `FruchtVertex G` always has at least two distinct vertices (`anchor 0 ≠ anchor 1`). -/
instance instNontrivial (G : Type u) : Nontrivial (FruchtVertex G) := ⟨anchor 0, anchor 1, by simp⟩

/-- Equivalence decomposing `FruchtVertex G` into sums, products, and sigma types. -/
@[expose]
def equivSum (G : Type u) :
    FruchtVertex G ≃
      G ⊕ (G × G) ⊕ (G × G) ⊕ G ⊕ G ⊕ Fin 5 ⊕ Sigma (fun k : Fin 5 ↦ Fin (k.val + 1)) where
  toFun
    | vert g => .inl g | arcA g s => .inr (.inl (g, s)) | arcB g s => .inr (.inr (.inl (g, s)))
    | color s => .inr (.inr (.inr (.inl s))) | step s => .inr (.inr (.inr (.inr (.inl s))))
    | anchor k => .inr (.inr (.inr (.inr (.inr (.inl k)))))
    | tail k j => .inr (.inr (.inr (.inr (.inr (.inr ⟨k, j⟩)))))
  invFun
    | .inl g => vert g | .inr (.inl (g, s)) => arcA g s | .inr (.inr (.inl (g, s))) => arcB g s
    | .inr (.inr (.inr (.inl s))) => color s | .inr (.inr (.inr (.inr (.inl s)))) => step s
    | .inr (.inr (.inr (.inr (.inr (.inl k))))) => anchor k
    | .inr (.inr (.inr (.inr (.inr (.inr ⟨k, j⟩))))) => tail k j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with g | ⟨g, s⟩ | ⟨g, s⟩ | s | s | k | ⟨k, j⟩ <;> rfl

@[simp, grind =] lemma equivSum_vert {G : Type u} (g : G) : equivSum G (vert g) = Sum.inl g := rfl

/-- `Fintype` instance on `FruchtVertex G` induced by `equivSum G` whenever `G` is a `Fintype`. -/
instance instFintype (G : Type u) [Fintype G] : Fintype (FruchtVertex G) :=
  Fintype.ofEquiv _ (equivSum G).symm

/-- `Finite` instance on `FruchtVertex G` whenever `G` is `Finite`. -/
instance instFinite (G : Type u) [Finite G] : Finite (FruchtVertex G) := by
  cases nonempty_fintype G; infer_instance

/-- Left-multiplication action on `FruchtVertex G` (`thm:sg_frucht_left_mul_iso`). -/
@[expose]
def leftMul {G : Type u} [Mul G] (h : G) : FruchtVertex G → FruchtVertex G
  | vert g => vert (h * g) | arcA g s => arcA (h * g) s | arcB g s => arcB (h * g) s
  | color s => color s | step s => step s | anchor k => anchor k | tail k j => tail k j

end FruchtVertex

/-- Exact cardinality formula `|FruchtVertex G| = 2 * |G| ^ 2 + 3 * |G| + 20` for finite `G`
(`def:sg_frucht_graph`). -/
theorem card_fruchtVertex (G : Type u) [Fintype G] :
    Fintype.card (FruchtVertex G) = 2 * Fintype.card G ^ 2 + 3 * Fintype.card G + 20 := by
  rw [Fintype.card_congr (FruchtVertex.equivSum G)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  have htail : (∑ k : Fin 5, (k.val + 1)) = 15 := by decide
  rw [htail]; ring

private def fruchtLe {α : Type u} (x y : α) : Prop := WellOrderingRel x y ∨ x = y

private lemma fruchtLe_refl {α : Type u} (x : α) : fruchtLe x x := Or.inr rfl

private lemma fruchtLe_antisymm {α : Type u} {x y : α} (hxy : fruchtLe x y) (hyx : fruchtLe y x) :
    x = y := hxy.elim (fun h₁ ↦ hyx.elim (fun h₂ ↦ False.elim (asymm h₁ h₂)) Eq.symm) id

private lemma fruchtLe_trans {α : Type u} {x y z : α} (hxy : fruchtLe x y) (hyz : fruchtLe y z) :
    fruchtLe x z :=
  hxy.elim (fun h₁ ↦ hyz.elim (fun h₂ ↦ Or.inl (_root_.trans h₁ h₂)) (fun h₂ ↦ h₂ ▸ Or.inl h₁))
    (fun h₁ ↦ h₁ ▸ hyz)

private lemma fruchtLe_iff_forall {α : Type u} (x y : α) :
    fruchtLe x y ↔ ∀ t : α, fruchtLe t x → fruchtLe t y :=
  ⟨fun hxy _ htx ↦ fruchtLe_trans htx hxy, fun h ↦ h x (fruchtLe_refl x)⟩

private lemma eq_of_fruchtLe_equiv {α : Type u} (π : α ≃ α)
    (hπ : ∀ x y : α, fruchtLe x y ↔ fruchtLe (π x) (π y)) (x : α) : π x = x := by
  induction x using WellOrderingRel.isWellOrder.wf.induction with
  | h x ih =>
    rcases trichotomous_of WellOrderingRel (π x) x with hlt | heq | hgt
    · exact False.elim (irrefl x (π.injective (ih (π x) hlt) ▸ hlt))
    · exact heq
    · exfalso; let z := π.symm x
      rcases (hπ z x).mpr ((π.apply_symm_apply x).symm ▸ Or.inl hgt) with hlt' | heq'
      · exact irrefl z (((π.apply_symm_apply x).symm.trans (ih z hlt')) ▸ hlt')
      · exact irrefl x (((π.apply_symm_apply x).symm.trans (congrArg π heq')).symm ▸ hgt)

private def fruchtRel (G : Type u) [Mul G] : FruchtVertex G → FruchtVertex G → Prop
  | .anchor k₁, .anchor k₂ => k₁ ≠ k₂
  | .anchor k, .tail k' j => k = k' ∧ j.val = 0
  | .tail k₁ j₁, .tail k₂ j₂ => k₁ = k₂ ∧ j₁.val + 1 = j₂.val
  | .anchor 0, .vert _ | .anchor 1, .arcA _ _ | .anchor 2, .arcB _ _
  | .anchor 3, .color _ | .anchor 4, .step _ => True
  | .vert g, .arcA g' _ => g = g' | .arcA g s, .arcB g' s' => g = g' ∧ s = s'
  | .arcB g s, .vert h => g * s = h | .arcA _ s, .color s' => s = s'
  | .step s, .color t => fruchtLe t s | _, _ => False

private lemma fruchtRel_irrefl (G : Type u) [Mul G] (v : FruchtVertex G) : ¬ fruchtRel G v v := by
  cases v with
  | anchor _ => exact fun h ↦ h rfl | tail _ _ => rintro ⟨_, hj⟩; omega
  | vert _ | arcA _ _ | arcB _ _ | color _ | step _ => exact id

private lemma leftMul_mul {G : Type u} [Semigroup G] (h₁ h₂ : G) (v : FruchtVertex G) :
    FruchtVertex.leftMul h₁ (FruchtVertex.leftMul h₂ v) = FruchtVertex.leftMul (h₁ * h₂) v := by
  cases v <;> simp [FruchtVertex.leftMul, mul_assoc]

private lemma leftMul_one {G : Type u} [MulOneClass G] (v : FruchtVertex G) :
    FruchtVertex.leftMul (1 : G) v = v := by cases v <;> simp [FruchtVertex.leftMul]

private lemma leftMul_rel {G : Type u} [Semigroup G] {h : G} {u v : FruchtVertex G}
    (huv : fruchtRel G u v) :
    fruchtRel G (FruchtVertex.leftMul h u) (FruchtVertex.leftMul h v) := by
  cases u with
  | vert _ => cases v with | arcA _ _ => exact congrArg (h * ·) huv | _ => exact huv
  | arcA _ _ => cases v with | arcB _ _ => exact ⟨congrArg (h * ·) huv.1, huv.2⟩ | _ => exact huv
  | arcB g s => cases v with
    | vert g' => change h * g * s = h * g'; rw [mul_assoc, huv] | _ => exact huv
  | color _ | step _ | tail _ _ => cases v <;> exact huv
  | anchor k => cases v with
    | anchor _ | tail _ _ => exact huv | _ => fin_cases k <;> exact huv

/-- The unified well-ordered Cayley–anchor simple graph `Γ_G` (`def:sg_frucht_graph`). -/
def fruchtGraph (G : Type u) [Group G] : SimpleGraph (FruchtVertex G) where
  Adj u v := fruchtRel G u v ∨ fruchtRel G v u
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun v h ↦ h.elim (fruchtRel_irrefl G v) (fruchtRel_irrefl G v)⟩

/-- `fruchtGraph G` always has non-empty edge set (`def:sg_frucht_graph`). -/
theorem fruchtGraph_edgeSet_nonempty (G : Type u) [Group G] :
    (fruchtGraph G).edgeSet.Nonempty := by
  refine ⟨s(.anchor 0, .anchor 1), ?_⟩
  change ((0 : Fin 5) ≠ 1) ∨ ((1 : Fin 5) ≠ 0); exact Or.inl (by decide)

section FruchtAdjAPI

variable {G : Type u} [Group G]

@[simp, grind =] lemma fruchtGraph_adj_anchor_anchor (k₁ k₂ : Fin 5) :
    (fruchtGraph G).Adj (.anchor k₁) (.anchor k₂) ↔ k₁ ≠ k₂ := by
  simp [fruchtGraph, fruchtRel, ne_comm]

@[simp, grind =] lemma fruchtGraph_adj_anchor_tail (k k' : Fin 5) (j : Fin (k'.val + 1)) :
    (fruchtGraph G).Adj (.anchor k) (.tail k' j) ↔ k = k' ∧ j.val = 0 := by
  simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_tail_anchor (k : Fin 5) (j : Fin (k.val + 1)) (k' : Fin 5) :
    (fruchtGraph G).Adj (.tail k j) (.anchor k') ↔ k' = k ∧ j.val = 0 := by
  rw [adj_comm, fruchtGraph_adj_anchor_tail]

@[simp, grind =] lemma fruchtGraph_adj_tail_tail (k₁ : Fin 5) (j₁ : Fin (k₁.val + 1))
    (k₂ : Fin 5) (j₂ : Fin (k₂.val + 1)) :
    (fruchtGraph G).Adj (.tail k₁ j₁) (.tail k₂ j₂) ↔
      (k₁ = k₂ ∧ j₁.val + 1 = j₂.val) ∨ (k₂ = k₁ ∧ j₂.val + 1 = j₁.val) := by
  simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_anchor_vert (k : Fin 5) (g : G) :
    (fruchtGraph G).Adj (.anchor k) (.vert g) ↔ k = 0 := by
  fin_cases k <;> simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_anchor_arcA (k : Fin 5) (g s : G) :
    (fruchtGraph G).Adj (.anchor k) (.arcA g s) ↔ k = 1 := by
  fin_cases k <;> simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_anchor_arcB (k : Fin 5) (g s : G) :
    (fruchtGraph G).Adj (.anchor k) (.arcB g s) ↔ k = 2 := by
  fin_cases k <;> simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_anchor_color (k : Fin 5) (s : G) :
    (fruchtGraph G).Adj (.anchor k) (.color s) ↔ k = 3 := by
  fin_cases k <;> simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_anchor_step (k : Fin 5) (s : G) :
    (fruchtGraph G).Adj (.anchor k) (.step s) ↔ k = 4 := by
  fin_cases k <;> simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_vert_arcA (g g' s : G) :
    (fruchtGraph G).Adj (.vert g) (.arcA g' s) ↔ g = g' := by simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_arcA_arcB (g s g' s' : G) :
    (fruchtGraph G).Adj (.arcA g s) (.arcB g' s') ↔ g = g' ∧ s = s' := by
  simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_arcB_vert (g s h : G) :
    (fruchtGraph G).Adj (.arcB g s) (.vert h) ↔ g * s = h := by simp [fruchtGraph, fruchtRel]

@[simp, grind =] lemma fruchtGraph_adj_arcA_color (g s s' : G) :
    (fruchtGraph G).Adj (.arcA g s) (.color s') ↔ s = s' := by simp [fruchtGraph, fruchtRel]

end FruchtAdjAPI

/-- Explicit graph automorphism of `fruchtGraph G` induced by left multiplication by `h : G`
(`thm:sg_frucht_left_mul_iso`). -/
def fruchtLeftMulAut (G : Type u) [Group G] (h : G) : fruchtGraph G ≃g fruchtGraph G where
  toFun := FruchtVertex.leftMul h
  invFun := FruchtVertex.leftMul h⁻¹
  left_inv v := by rw [leftMul_mul, inv_mul_cancel, leftMul_one]
  right_inv v := by rw [leftMul_mul, mul_inv_cancel, leftMul_one]
  map_rel_iff' {u v} := by
    change (fruchtRel G (FruchtVertex.leftMul h u) (FruchtVertex.leftMul h v) ∨
        fruchtRel G (FruchtVertex.leftMul h v) (FruchtVertex.leftMul h u)) ↔
      (fruchtRel G u v ∨ fruchtRel G v u)
    refine ⟨fun huv ↦ ?_, fun huv ↦ huv.elim (Or.inl ∘ leftMul_rel) (Or.inr ∘ leftMul_rel)⟩
    simpa only [leftMul_mul, inv_mul_cancel, leftMul_one] using
      huv.elim (Or.inl ∘ leftMul_rel (h := h⁻¹)) (Or.inr ∘ leftMul_rel (h := h⁻¹))

/-- Unfolding lemma expressing `fruchtLeftMulAut` via `FruchtVertex.leftMul`. -/
lemma fruchtLeftMulAut_def {G : Type u} [Group G] (h : G) :
    (fruchtLeftMulAut G h : FruchtVertex G → FruchtVertex G) = FruchtVertex.leftMul h := by rfl

section LeftMulSimp

variable {G : Type u} [Group G]

@[simp, grind =] lemma fruchtLeftMulAut_vert (h g : G) :
    fruchtLeftMulAut G h (.vert g) = .vert (h * g) := by rfl

@[simp, grind =] lemma fruchtLeftMulAut_arcA (h g s : G) :
    fruchtLeftMulAut G h (.arcA g s) = .arcA (h * g) s := by rfl

@[simp, grind =] lemma fruchtLeftMulAut_arcB (h g s : G) :
    fruchtLeftMulAut G h (.arcB g s) = .arcB (h * g) s := by rfl

@[simp, grind =] lemma fruchtLeftMulAut_color (h s : G) :
    fruchtLeftMulAut G h (.color s) = .color s := by rfl

@[simp, grind =] lemma fruchtLeftMulAut_step (h s : G) :
    fruchtLeftMulAut G h (.step s) = .step s := by rfl

@[simp, grind =] lemma fruchtLeftMulAut_anchor (h : G) (k : Fin 5) :
    fruchtLeftMulAut G h (.anchor k) = .anchor k := by rfl

@[simp, grind =] lemma fruchtLeftMulAut_tail (h : G) (k : Fin 5) (j : Fin (k.val + 1)) :
    fruchtLeftMulAut G h (.tail k j) = .tail k j := by rfl

end LeftMulSimp

section BackboneRigidity

private def hasDegOne {V : Type*} (Γ : SimpleGraph V) (v : V) : Prop :=
  ∃ w, ∀ u, Γ.Adj v u ↔ u = w

private def hasDegTwo {V : Type*} (Γ : SimpleGraph V) (v : V) : Prop :=
  ∃ w₁ w₂, w₁ ≠ w₂ ∧ ∀ u, Γ.Adj v u ↔ u = w₁ ∨ u = w₂

private lemma adj_map_symm {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ) (v u : V) :
    Γ.Adj (φ v) u ↔ Γ.Adj v (φ.symm u) := by
  conv_lhs => rw [← φ.apply_symm_apply u, φ.map_rel_iff]

private lemma hasDegOne_map {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ) {v : V} :
    hasDegOne Γ (φ v) ↔ hasDegOne Γ v := by
  have himp : ∀ (ψ : Γ ≃g Γ) {x : V}, hasDegOne Γ x → hasDegOne Γ (ψ x) :=
    fun ψ _ ⟨w, hw⟩ ↦ ⟨ψ w, fun u ↦ by rw [adj_map_symm ψ, hw, RelIso.symm_apply_eq]⟩
  exact ⟨fun h ↦ by simpa using himp φ.symm h, himp φ⟩

private lemma hasDegTwo_map {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ) {v : V} :
    hasDegTwo Γ (φ v) ↔ hasDegTwo Γ v := by
  have himp : ∀ (ψ : Γ ≃g Γ) {x : V}, hasDegTwo Γ x → hasDegTwo Γ (ψ x) :=
    fun ψ _ ⟨w₁, w₂, hne, hw⟩ ↦ ⟨ψ w₁, ψ w₂, fun h ↦ hne (ψ.injective h), fun u ↦ by
      rw [adj_map_symm ψ, hw, RelIso.symm_apply_eq, RelIso.symm_apply_eq]⟩
  exact ⟨fun h ↦ by simpa using himp φ.symm h, himp φ⟩

private lemma not_hasDegOne_of_two_adj {V : Type*} {Γ : SimpleGraph V} {v w₁ w₂ : V}
    (hne : w₁ ≠ w₂) (h₁ : Γ.Adj v w₁) (h₂ : Γ.Adj v w₂) : ¬ hasDegOne Γ v :=
  fun ⟨_, hw⟩ ↦ hne (((hw w₁).mp h₁).trans ((hw w₂).mp h₂).symm)

private def tailTip (G : Type u) (k : Fin 5) : FruchtVertex G :=
  .tail k ⟨k.val, Nat.lt_succ_self k.val⟩

private def tailChain (G : Type u) (k : Fin 5) (m : ℕ) : FruchtVertex G :=
  if _ : m ≤ k.val then .tail k ⟨k.val - m, by omega⟩ else .anchor k

variable {G : Type u} [Group G]

private lemma fruchtGraph_adj_step_color (s t : G) :
    (fruchtGraph G).Adj (.step s) (.color t) ↔ fruchtLe t s := by simp [fruchtGraph, fruchtRel]

private lemma fruchtGraph_adj_tail_iff (k : Fin 5) (j : Fin (k.val + 1)) (w : FruchtVertex G) :
    (fruchtGraph G).Adj (.tail k j) w ↔
      (w = .anchor k ∧ j.val = 0) ∨
      ∃ j' : Fin (k.val + 1), w = .tail k j' ∧ (j.val + 1 = j'.val ∨ j'.val + 1 = j.val) := by
  cases w with
  | anchor k' => simp [fruchtGraph_adj_tail_anchor]
  | tail k' j' =>
    simp only [fruchtGraph_adj_tail_tail, reduceCtorEq, false_and, false_or]
    refine ⟨?_, fun ⟨j'', hj'', h⟩ ↦ ?_⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩); exacts [⟨j', rfl, Or.inl h⟩, ⟨j', rfl, Or.inr h⟩]
    · injection hj'' with hk hj_eq; subst hk; cases eq_of_heq hj_eq
      exact h.elim (fun h1 ↦ Or.inl ⟨rfl, h1⟩) (fun h2 ↦ Or.inr ⟨rfl, h2⟩)
  | vert _ | arcA _ _ | arcB _ _ | color _ | step _ => simp [fruchtGraph, fruchtRel]

private lemma not_hasDegTwo_anchor (k : Fin 5) : ¬ hasDegTwo (fruchtGraph G) (.anchor k) := by
  obtain ⟨a, b, c, hab, hac, hbc, hak, hbk, hck⟩ :
      ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ k ∧ b ≠ k ∧ c ≠ k := by revert k; decide
  rintro ⟨_, _, _, hw⟩
  rcases (hw (.anchor a)).mp ((fruchtGraph_adj_anchor_anchor k a).mpr hak.symm) with h0 | h0 <;>
    rcases (hw (.anchor b)).mp ((fruchtGraph_adj_anchor_anchor k b).mpr hbk.symm) with h1 | h1 <;>
    rcases (hw (.anchor c)).mp ((fruchtGraph_adj_anchor_anchor k c).mpr hck.symm) with h2 | h2
  all_goals first
    | exact hab (FruchtVertex.anchor.inj (h0.trans h1.symm))
    | exact hac (FruchtVertex.anchor.inj (h0.trans h2.symm))
    | exact hbc (FruchtVertex.anchor.inj (h1.trans h2.symm))

private lemma tail_internal_neighbors (k : Fin 5) (j : Fin (k.val + 1)) (hjk : j.val < k.val) :
    let prev : FruchtVertex G :=
      if _ : j.val = 0 then .anchor k else .tail k ⟨j.val - 1, by omega⟩
    let next : FruchtVertex G := .tail k ⟨j.val + 1, by omega⟩
    prev ≠ next ∧ ∀ u, (fruchtGraph G).Adj (.tail k j) u ↔ u = prev ∨ u = next := by
  intro prev next; refine ⟨?_, fun u ↦ ?_⟩
  · by_cases hj0 : j.val = 0
    · simp [prev, next, hj0]
    · simp only [prev, next, hj0, ↓reduceDIte]
      intro h; injection h with _ hj_eq; have hv := congrArg Fin.val hj_eq; dsimp at hv; omega
  · rw [fruchtGraph_adj_tail_iff]
    by_cases hj0 : j.val = 0
    · simp only [prev, next, hj0, ↓reduceDIte, and_true, zero_add]
      refine or_congr_right ⟨?_, fun h ↦ h ▸ ⟨⟨1, by omega⟩, rfl, Or.inl rfl⟩⟩
      rintro ⟨j', rfl, h1 | h2⟩; · congr 1; apply Fin.ext; dsimp; omega
      · omega
    · simp only [prev, next, hj0, ↓reduceDIte, and_false, false_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨j', rfl, h1 | h2⟩
        · right; congr 1; apply Fin.ext; dsimp; omega
        · left; congr 1; apply Fin.ext; dsimp; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨j.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
        · exact ⟨⟨j.val + 1, by omega⟩, rfl, Or.inl rfl⟩

private lemma tailChain_step_one (k : Fin 5) (u : FruchtVertex G) :
    (fruchtGraph G).Adj (tailChain G k 0) u ↔ u = tailChain G k 1 := by
  have h0 : tailChain G k 0 = tailTip G k := by simp [tailChain, tailTip]
  rw [h0]; dsimp [tailTip, tailChain]; rw [fruchtGraph_adj_tail_iff]
  by_cases hk0 : k.val = 0
  · simp only [hk0, and_true, show ¬ (1 ≤ 0) by omega, ↓reduceDIte]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨j', _, h1 | h2⟩); · exact h
    · have := j'.isLt; omega
    · omega
  · simp only [hk0, and_false, false_or, show 1 ≤ k.val by omega, ↓reduceDIte]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨k.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩⟩
    rintro ⟨j', rfl, h1 | h2⟩
    · have := j'.isLt; omega
    · congr 1; apply Fin.ext; dsimp; omega

private lemma hasDegOne_fruchtGraph_iff (v : FruchtVertex G) :
    hasDegOne (fruchtGraph G) v ↔ ∃ k : Fin 5, v = tailTip G k := by
  refine ⟨fun hv ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ ⟨tailChain G k 1, fun u ↦ by
    simpa [tailChain, tailTip] using tailChain_step_one (G := G) k u⟩⟩
  cases v with
  | vert g => exact False.elim (not_hasDegOne_of_two_adj (by simp)
      ((fruchtGraph_adj_anchor_vert 0 g).mpr rfl).symm
      ((fruchtGraph_adj_vert_arcA g g 1).mpr rfl) hv)
  | arcA g s => exact False.elim (not_hasDegOne_of_two_adj (by simp)
      ((fruchtGraph_adj_anchor_arcA 1 g s).mpr rfl).symm
      ((fruchtGraph_adj_arcA_arcB g s g s).mpr ⟨rfl, rfl⟩) hv)
  | arcB g s => exact False.elim (not_hasDegOne_of_two_adj (by simp)
      ((fruchtGraph_adj_anchor_arcB 2 g s).mpr rfl).symm
      ((fruchtGraph_adj_arcB_vert g s (g * s)).mpr rfl) hv)
  | color s => exact False.elim (not_hasDegOne_of_two_adj (by simp)
      ((fruchtGraph_adj_anchor_color 3 s).mpr rfl).symm
      ((fruchtGraph_adj_arcA_color 1 s s).mpr rfl).symm hv)
  | step s => exact False.elim (not_hasDegOne_of_two_adj (by simp)
      ((fruchtGraph_adj_anchor_step 4 s).mpr rfl).symm
      ((fruchtGraph_adj_step_color s s).mpr (fruchtLe_refl s)) hv)
  | anchor k =>
    obtain ⟨m₁, m₂, hm12, hm1, hm2⟩ : ∃ m₁ m₂ : Fin 5, m₁ ≠ m₂ ∧ m₁ ≠ k ∧ m₂ ≠ k := by
      clear hv; revert k; decide
    exact False.elim (not_hasDegOne_of_two_adj (by simp [hm12])
      ((fruchtGraph_adj_anchor_anchor k m₁).mpr hm1.symm)
      ((fruchtGraph_adj_anchor_anchor k m₂).mpr hm2.symm) hv)
  | tail k j =>
    by_cases hjk : j.val < k.val
    · obtain ⟨hne, hiff⟩ := tail_internal_neighbors (G := G) k j hjk
      exact False.elim (not_hasDegOne_of_two_adj hne ((hiff _).mpr (Or.inl rfl))
        ((hiff _).mpr (Or.inr rfl)) hv)
    · refine ⟨k, ?_⟩; dsimp [tailTip]; congr 1; apply Fin.ext; dsimp; have := j.isLt; omega

private lemma tailChain_step_succ (k : Fin 5) {m : ℕ} (hm0 : 1 ≤ m) (hmk : m ≤ k.val) :
    tailChain G k (m - 1) ≠ tailChain G k (m + 1) ∧
    ∀ u, (fruchtGraph G).Adj (tailChain G k m) u ↔
      u = tailChain G k (m + 1) ∨ u = tailChain G k (m - 1) := by
  have hcur : tailChain G k m = .tail k ⟨k.val - m, by omega⟩ := by simp [tailChain, hmk]
  have hprev : tailChain G k (m - 1) = .tail k ⟨k.val - m + 1, by omega⟩ := by
    simp only [tailChain, show m - 1 ≤ k.val by omega, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have hnext : tailChain G k (m + 1) =
      if _ : k.val - m = 0 then .anchor k else .tail k ⟨k.val - m - 1, by omega⟩ := by
    by_cases h0 : k.val - m = 0
    · simp [tailChain, h0, show ¬ (m + 1 ≤ k.val) by omega]
    · simp only [tailChain, show m + 1 ≤ k.val by omega, ↓reduceDIte, h0]; congr 1
  obtain ⟨hne, hiff⟩ := tail_internal_neighbors (G := G) k ⟨k.val - m, by omega⟩ (by dsimp; omega)
  dsimp only at hne hiff; rw [← hnext, ← hprev] at hne hiff
  exact ⟨hne.symm, fun u ↦ by rw [hcur]; exact hiff u⟩

private lemma map_tailChain_eq (φ : fruchtGraph G ≃g fruchtGraph G) (k k' : Fin 5)
    (h0 : φ (tailTip G k) = tailTip G k') :
    ∀ m ≤ k.val + 1, m ≤ k'.val + 1 → φ (tailChain G k m) = tailChain G k' m := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmk hmk'
    match m with
    | 0 => simpa [tailChain, tailTip] using h0
    | 1 =>
      have hadj := φ.map_rel_iff.mpr ((tailChain_step_one (G := G) k _).mpr rfl)
      rw [ih 0 (by omega) (by omega) (by omega)] at hadj; exact (tailChain_step_one k' _).mp hadj
    | m + 2 =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hadj := φ.map_rel_iff.mpr ((tailChain_step_succ (G := G) k hm1 (by omega)).2 _ |>.mpr
        (Or.inl rfl))
      rw [ih (m + 1) (by omega) (by omega) (by omega)] at hadj
      refine ((tailChain_step_succ k' hm1 (by omega)).2 _).mp hadj |>.resolve_right fun h ↦ ?_
      have hprev := ih m (by omega) (by omega) (by omega)
      exact (tailChain_step_succ k hm1 (by omega)).1 (φ.injective (h.trans hprev.symm)).symm

private lemma tailTip_index_le (φ : fruchtGraph G ≃g fruchtGraph G) {k k' : Fin 5}
    (hk' : φ (tailTip G k) = tailTip G k') : k'.val ≤ k.val := by
  by_contra hlt; push Not at hlt
  have hmap := map_tailChain_eq φ k k' hk' (k.val + 1) le_rfl (by omega)
  simp only [tailChain, show ¬ (k.val + 1 ≤ k.val) by omega, ↓reduceDIte] at hmap
  obtain ⟨hne, hiff⟩ := tail_internal_neighbors (G := G) k' ⟨k'.val - (k.val + 1), by omega⟩
    (by dsimp; omega)
  have hd2 : hasDegTwo (fruchtGraph G) (tailChain G k' (k.val + 1)) := by
    simp only [tailChain, show k.val + 1 ≤ k'.val by omega, ↓reduceDIte]; exact ⟨_, _, hne, hiff⟩
  exact not_hasDegTwo_anchor k ((hasDegTwo_map φ).mp (hmap ▸ hd2))

private lemma aut_fixes_tail_and_anchor (φ : fruchtGraph G ≃g fruchtGraph G) :
    (∀ k : Fin 5, φ (.anchor k) = .anchor k) ∧
    (∀ (k : Fin 5) (j : Fin (k.val + 1)), φ (.tail k j) = .tail k j) := by
  have htip : ∀ k : Fin 5, φ (tailTip G k) = tailTip G k := fun k ↦ by
    obtain ⟨k', hk'⟩ := (hasDegOne_fruchtGraph_iff _).mp
      ((hasDegOne_map φ).mpr ((hasDegOne_fruchtGraph_iff _).mpr ⟨k, rfl⟩))
    have hsymm : φ.symm (tailTip G k') = tailTip G k := by simp [← hk']
    exact Fin.ext (le_antisymm (tailTip_index_le φ.symm hsymm) (tailTip_index_le φ hk')) ▸ hk'
  refine ⟨fun k ↦ by simpa [tailChain] using
      map_tailChain_eq φ k k (htip k) (k.val + 1) le_rfl le_rfl, fun k j ↦ ?_⟩
  have h := map_tailChain_eq φ k k (htip k) (k.val - j.val) (by omega) (by omega)
  have hsub : tailChain G k (k.val - j.val) = .tail k j := by
    simp only [tailChain, show k.val - j.val ≤ k.val by omega, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; have := j.isLt; omega
  rwa [hsub] at h

private lemma aut_preserves_class {φ : fruchtGraph G ≃g fruchtGraph G}
    (hanc : ∀ k : Fin 5, φ (.anchor k) = .anchor k)
    (htail : ∀ (k : Fin 5) (j : Fin (k.val + 1)), φ (.tail k j) = .tail k j)
    (k : Fin 5) {v : FruchtVertex G} (hadj : (fruchtGraph G).Adj (.anchor k) v)
    (hna : ∀ m, v ≠ .anchor m) (hnt : ∀ m j, v ≠ .tail m j) :
    (fruchtGraph G).Adj (.anchor k) (φ v) ∧
      (∀ m, φ v ≠ .anchor m) ∧ (∀ m j, φ v ≠ .tail m j) :=
  ⟨by have := φ.map_rel_iff.mpr hadj; rwa [hanc k] at this,
    fun m hm ↦ hna m (φ.injective (hm.trans (hanc m).symm)),
    fun m j hmj ↦ hnt m j (φ.injective (hmj.trans (htail m j).symm))⟩

private lemma aut_preserves_classes (φ : fruchtGraph G ≃g fruchtGraph G) :
    (∀ g : G, ∃ g' : G, φ (.vert g) = .vert g') ∧
    (∀ g s : G, ∃ g' s' : G, φ (.arcA g s) = .arcA g' s') ∧
    (∀ g s : G, ∃ g' s' : G, φ (.arcB g s) = .arcB g' s') ∧
    (∀ s : G, ∃ s' : G, φ (.color s) = .color s') ∧
    (∀ s : G, ∃ s' : G, φ (.step s) = .step s') := by
  obtain ⟨hanc, htail⟩ := aut_fixes_tail_and_anchor φ
  refine ⟨fun g ↦ ?_, fun g s ↦ ?_, fun g s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨_, hna, hnt⟩ := aut_preserves_class hanc htail 0
      ((fruchtGraph_adj_anchor_vert 0 g).mpr rfl) (by simp) (by simp)
    cases hφ : φ (.vert g) with
    | anchor m => exact (hna m hφ).elim | tail m j => exact (hnt m j hφ).elim | _ => simp_all
  · obtain ⟨_, hna, hnt⟩ := aut_preserves_class hanc htail 1
      ((fruchtGraph_adj_anchor_arcA 1 g s).mpr rfl) (by simp) (by simp)
    cases hφ : φ (.arcA g s) with
    | anchor m => exact (hna m hφ).elim | tail m j => exact (hnt m j hφ).elim | _ => simp_all
  · obtain ⟨_, hna, hnt⟩ := aut_preserves_class hanc htail 2
      ((fruchtGraph_adj_anchor_arcB 2 g s).mpr rfl) (by simp) (by simp)
    cases hφ : φ (.arcB g s) with
    | anchor m => exact (hna m hφ).elim | tail m j => exact (hnt m j hφ).elim | _ => simp_all
  · obtain ⟨_, hna, hnt⟩ := aut_preserves_class hanc htail 3
      ((fruchtGraph_adj_anchor_color 3 s).mpr rfl) (by simp) (by simp)
    cases hφ : φ (.color s) with
    | anchor m => exact (hna m hφ).elim | tail m j => exact (hnt m j hφ).elim | _ => simp_all
  · obtain ⟨_, hna, hnt⟩ := aut_preserves_class hanc htail 4
      ((fruchtGraph_adj_anchor_step 4 s).mpr rfl) (by simp) (by simp)
    cases hφ : φ (.step s) with
    | anchor m => exact (hna m hφ).elim | tail m j => exact (hnt m j hφ).elim | _ => simp_all

private noncomputable def liftClassEquiv {φ : fruchtGraph G ≃g fruchtGraph G}
    {ι : G → FruchtVertex G} (hι : Function.Injective ι)
    (hfwd : ∀ s : G, ∃ s' : G, φ (ι s) = ι s')
    (hinv : ∀ s : G, ∃ s' : G, φ.symm (ι s) = ι s') : G ≃ G where
  toFun s := Classical.choose (hfwd s)
  invFun s := Classical.choose (hinv s)
  left_inv s := hι <| (Classical.choose_spec (hinv _)).symm.trans <| by
    simpa using (congrArg φ.symm (Classical.choose_spec (hfwd s))).symm
  right_inv s := hι <| (Classical.choose_spec (hfwd _)).symm.trans <| by
    simpa using (congrArg φ (Classical.choose_spec (hinv s))).symm

private lemma aut_fixes_step_and_color (φ : fruchtGraph G ≃g fruchtGraph G) :
    (∀ s : G, φ (.step s) = .step s) ∧ (∀ s : G, φ (.color s) = .color s) := by
  obtain ⟨_, _, _, hcol, hstp⟩ := aut_preserves_classes φ
  obtain ⟨_, _, _, hcol_inv, hstp_inv⟩ := aut_preserves_classes φ.symm
  let π : G ≃ G := liftClassEquiv (fun _ _ ↦ FruchtVertex.step.inj) hstp hstp_inv
  have hπ_spec : ∀ s : G, φ (.step s) = .step (π s) := fun s ↦ Classical.choose_spec (hstp s)
  let τ : G ≃ G := liftClassEquiv (fun _ _ ↦ FruchtVertex.color.inj) hcol hcol_inv
  have hτ_spec : ∀ s : G, φ (.color s) = .color (τ s) := fun s ↦ Classical.choose_spec (hcol s)
  have hπ_order : ∀ s₁ s₂ : G, fruchtLe s₁ s₂ ↔ fruchtLe (π s₁) (π s₂) := fun s₁ s₂ ↦ by
    rw [fruchtLe_iff_forall s₁ s₂, fruchtLe_iff_forall (π s₁) (π s₂)]
    simp_rw [← fruchtGraph_adj_step_color]
    refine ⟨fun h t' ht' ↦ ?_, fun h t ht ↦ ?_⟩
    · have ht₂ := h (τ.symm t')
        (by rwa [← φ.map_rel_iff, hπ_spec, hτ_spec, τ.apply_symm_apply])
      rwa [← φ.map_rel_iff, hπ_spec, hτ_spec, τ.apply_symm_apply] at ht₂
    · have ht₂ := h (τ t) (by rwa [← hπ_spec, ← hτ_spec, φ.map_rel_iff])
      rwa [← hπ_spec, ← hτ_spec, φ.map_rel_iff] at ht₂
  have hstp_fix : ∀ s : G, φ (.step s) = .step s :=
    fun s ↦ (hπ_spec s).trans (congrArg FruchtVertex.step (eq_of_fruchtLe_equiv π hπ_order s))
  refine ⟨hstp_fix, fun t ↦ ?_⟩
  have hiff : ∀ s : G, fruchtLe t s ↔ fruchtLe (τ t) s := fun s ↦ by
    rw [← fruchtGraph_adj_step_color, ← fruchtGraph_adj_step_color]
    conv_lhs => rw [← φ.map_rel_iff, hstp_fix, hτ_spec]
  rw [hτ_spec, fruchtLe_antisymm ((hiff t).mp (fruchtLe_refl t))
    ((hiff (τ t)).mpr (fruchtLe_refl (τ t)))]

private lemma exists_fruchtLeftMulAut_eq (φ : fruchtGraph G ≃g fruchtGraph G) :
    ∃ h : G, fruchtLeftMulAut G h = φ := by
  classical
  obtain ⟨hanc, htail⟩ := aut_fixes_tail_and_anchor φ
  obtain ⟨hv, ha, hb, _, _⟩ := aut_preserves_classes φ
  obtain ⟨hstp, hcol⟩ := aut_fixes_step_and_color φ
  let α : G → G := fun g ↦ Classical.choose (hv g)
  have hα : ∀ g : G, φ (.vert g) = .vert (α g) := fun g ↦ Classical.choose_spec (hv g)
  have hA : ∀ g s : G, φ (.arcA g s) = .arcA (α g) s := fun g s ↦ by
    obtain ⟨g', s', hgs⟩ := ha g s
    have hadj_v : (fruchtGraph G).Adj (.vert (α g)) (.arcA g' s') := by
      rw [← hα, ← hgs, φ.map_rel_iff]; exact (fruchtGraph_adj_vert_arcA g g s).mpr rfl
    have hadj_c : (fruchtGraph G).Adj (.arcA g' s') (.color s) := by
      rw [← hgs, ← hcol s, φ.map_rel_iff]; exact (fruchtGraph_adj_arcA_color g s s).mpr rfl
    rw [hgs, ← (fruchtGraph_adj_vert_arcA _ _ _).mp hadj_v,
      (fruchtGraph_adj_arcA_color _ _ _).mp hadj_c]
  have hB : ∀ g s : G, φ (.arcB g s) = .arcB (α g) s := fun g s ↦ by
    obtain ⟨g', s', hgs⟩ := hb g s
    have hadj_a : (fruchtGraph G).Adj (.arcA (α g) s) (.arcB g' s') := by
      rw [← hA, ← hgs, φ.map_rel_iff]; exact (fruchtGraph_adj_arcA_arcB g s g s).mpr ⟨rfl, rfl⟩
    obtain ⟨hg', hs'⟩ := (fruchtGraph_adj_arcA_arcB _ _ _ _).mp hadj_a; rw [hgs, ← hg', ← hs']
  have hmul : ∀ g s : G, α (g * s) = α g * s := fun g s ↦ by
    have hadj_bv : (fruchtGraph G).Adj (.arcB (α g) s) (.vert (α (g * s))) := by
      rw [← hB, ← hα, φ.map_rel_iff]; exact (fruchtGraph_adj_arcB_vert g s (g * s)).mpr rfl
    exact ((fruchtGraph_adj_arcB_vert _ _ _).mp hadj_bv).symm
  refine ⟨α 1, ?_⟩
  have hα_mul : ∀ g : G, α g = α 1 * g := fun g ↦ by simpa using hmul 1 g
  apply RelIso.ext; intro v; cases v with
  | vert g => rw [fruchtLeftMulAut_vert, hα, ← hα_mul]
  | arcA g s => rw [fruchtLeftMulAut_arcA, hA, ← hα_mul]
  | arcB g s => rw [fruchtLeftMulAut_arcB, hB, ← hα_mul]
  | color s => rw [fruchtLeftMulAut_color, hcol] | step s => rw [fruchtLeftMulAut_step, hstp]
  | anchor k => rw [fruchtLeftMulAut_anchor, hanc] | tail k j => rw [fruchtLeftMulAut_tail, htail]

end BackboneRigidity

/-! ### 4. Group Isomorphism, Frucht's Theorem, and de Groot–Sabidussi Theorem -/

/-- The canonical left-multiplication group isomorphism `G ≃* (fruchtGraph G ≃g fruchtGraph G)`
(`thm:sg_frucht_left_mul_iso`). -/
noncomputable def fruchtLeftMulIso (G : Type u) [Group G] :
    G ≃* (fruchtGraph G ≃g fruchtGraph G) :=
  MulEquiv.ofBijective
    ({ toFun := fruchtLeftMulAut G
       map_one' := by apply RelIso.ext; intro v; exact leftMul_one v
       map_mul' h₁ h₂ := by apply RelIso.ext; intro v; exact (leftMul_mul h₁ h₂ v).symm } :
      G →* (fruchtGraph G ≃g fruchtGraph G))
    ⟨fun h₁ h₂ heq ↦ by
      have h : fruchtLeftMulAut G h₁ (.vert 1) = fruchtLeftMulAut G h₂ (.vert 1) :=
        DFunLike.congr_fun heq (.vert 1)
      rw [fruchtLeftMulAut_vert, fruchtLeftMulAut_vert, mul_one, mul_one] at h
      exact FruchtVertex.vert.inj h,
     fun φ ↦ exists_fruchtLeftMulAut_eq φ⟩

/-- Unfolding lemma expressing `fruchtLeftMulIso` via `fruchtLeftMulAut`. -/
lemma fruchtLeftMulIso_def (G : Type u) [Group G] (h : G) :
    fruchtLeftMulIso G h = fruchtLeftMulAut G h := by rfl

section IsoSimp

variable {G : Type u} [Group G]

@[simp, grind =] lemma fruchtLeftMulIso_apply_vert (h g : G) :
    fruchtLeftMulIso G h (.vert g) = .vert (h * g) := by rfl

@[simp, grind =] lemma fruchtLeftMulIso_apply_arcA (h g s : G) :
    fruchtLeftMulIso G h (.arcA g s) = .arcA (h * g) s := by rfl

@[simp, grind =] lemma fruchtLeftMulIso_apply_arcB (h g s : G) :
    fruchtLeftMulIso G h (.arcB g s) = .arcB (h * g) s := by rfl

@[simp, grind =] lemma fruchtLeftMulIso_apply_color (h s : G) :
    fruchtLeftMulIso G h (.color s) = .color s := by rfl

@[simp, grind =] lemma fruchtLeftMulIso_apply_step (h s : G) :
    fruchtLeftMulIso G h (.step s) = .step s := by rfl

@[simp, grind =] lemma fruchtLeftMulIso_apply_anchor (h : G) (k : Fin 5) :
    fruchtLeftMulIso G h (.anchor k) = .anchor k := by rfl

@[simp, grind =] lemma fruchtLeftMulIso_apply_tail (h : G) (k : Fin 5) (j : Fin (k.val + 1)) :
    fruchtLeftMulIso G h (.tail k j) = .tail k j := by rfl

@[simp, grind =] lemma fruchtLeftMulIso_symm_vert_one (φ : fruchtGraph G ≃g fruchtGraph G) :
    .vert ((fruchtLeftMulIso G).symm φ) = φ (.vert 1) := by
  have h := DFunLike.congr_fun ((fruchtLeftMulIso G).apply_symm_apply φ) (.vert 1)
  rwa [fruchtLeftMulIso_apply_vert, mul_one] at h

end IsoSimp

/-- **de Groot–Sabidussi Theorem** (`thm:sg_degroot_sabidussi`): every abstract group `G : Type u`
is isomorphic to the automorphism group `Γ ≃g Γ` of a simple graph `Γ` (in the same universe `u`)
with non-empty edge set. -/
theorem exists_simpleGraph_aut_mulEquiv (G : Type u) [Group G] :
    ∃ (V : Type u) (Γ : SimpleGraph V),
      Γ.edgeSet.Nonempty ∧ Nonempty (G ≃* (Γ ≃g Γ)) :=
  ⟨FruchtVertex G, fruchtGraph G, fruchtGraph_edgeSet_nonempty G, ⟨fruchtLeftMulIso G⟩⟩

/-- **Frucht's Theorem** (`Finite` version, `thm:sg_frucht_finite`): every finite group
`G : Type u` is isomorphic to the automorphism group `Γ ≃g Γ` of a finite simple graph `Γ` (in the
same universe `u`) with non-empty edge set. -/
theorem exists_finite_simpleGraph_aut_mulEquiv (G : Type u) [Group G] [Finite G] :
    ∃ (V : Type u) (_ : Finite V) (Γ : SimpleGraph V),
      Γ.edgeSet.Nonempty ∧ Nonempty (G ≃* (Γ ≃g Γ)) :=
  ⟨FruchtVertex G, inferInstance, fruchtGraph G, fruchtGraph_edgeSet_nonempty G,
    ⟨fruchtLeftMulIso G⟩⟩

/-- **Frucht's Theorem** (`Fintype` version, `thm:sg_frucht_finite`): every finite group
`G : Type u` is isomorphic to the automorphism group `Γ ≃g Γ` of a `Fintype` simple graph `Γ` (in
the same universe `u`) with non-empty edge set. -/
theorem exists_fintype_simpleGraph_aut_mulEquiv (G : Type u) [Group G] [Finite G] :
    ∃ (V : Type u) (_ : Fintype V) (Γ : SimpleGraph V),
      Γ.edgeSet.Nonempty ∧ Nonempty (G ≃* (Γ ≃g Γ)) := by
  have : Fintype G := Fintype.ofFinite G
  exact ⟨FruchtVertex G, inferInstance, fruchtGraph G, fruchtGraph_edgeSet_nonempty G,
    ⟨fruchtLeftMulIso G⟩⟩

end SimpleGraph

end
