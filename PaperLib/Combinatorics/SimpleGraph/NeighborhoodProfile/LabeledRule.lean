module

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodProfile.RootedBall
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Labeled Rooted Graphs, Local Rules, Nested-Ball Locality, and Product-Measure Invariance

Bundled vertex-labeled rooted finite simple graphs `PaperLib.SimpleGraph.LabeledRootedGraph`,
root-and-label-preserving graph isomorphisms `PaperLib.SimpleGraph.LabeledRootedIso`, labeled
rooted isomorphism classes `PaperLib.SimpleGraph.LabeledRootedGraphClass`, labeled rooted closed
`r`-balls `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBall` and
`PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass`, local rules
`PaperLib.SimpleGraph.FiniteGraph.evalLocalRule`, invariance under graph isomorphisms,
adjacency-closed embeddings, disjoint unions, and replications, nested `(δ + r)`-ball locality of
local rules, and product-measure (`MeasureTheory.Measure.pi`) restriction and rooted-isomorphism
invariance on rooted `r`-balls.

## Main declarations

- `PaperLib.SimpleGraph.LabeledRootedGraph`,
  `PaperLib.SimpleGraph.LabeledRootedGraph.rootLabel`,
  `PaperLib.SimpleGraph.LabeledRootedIso`,
  `PaperLib.SimpleGraph.LabeledRootedGraph.IsIso`,
  `PaperLib.SimpleGraph.LabeledRootedGraph.isoSetoid`,
  `PaperLib.SimpleGraph.LabeledRootedGraph.exists_isIso_nontrivial`,
  `PaperLib.SimpleGraph.LabeledRootedGraph.exists_not_isIso_nontrivial`,
  `PaperLib.SimpleGraph.LabeledRootedGraphClass`,
  `PaperLib.SimpleGraph.LabeledRootedGraphClass.mk`,
  `PaperLib.SimpleGraph.LabeledRootedGraphClass.ind`,
  `PaperLib.SimpleGraph.LabeledRootedGraphClass.lift`,
  `PaperLib.SimpleGraph.LabeledRootedGraphClass.toRootedGraphClass`,
  `PaperLib.SimpleGraph.LabeledRootedGraphClass.rootLabel`.
- `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBall`,
  `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass`,
  `PaperLib.SimpleGraph.FiniteGraph.evalLocalRule`,
  `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass_eq_of_iso`,
  `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass_eq_of_adj_closed`,
  `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass_disjUnion_inl`,
  `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass_disjUnion_inr`,
  `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass_sigma`,
  `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass_replicate`,
  `PaperLib.SimpleGraph.FiniteGraph.evalLocalRule_disjUnion_inl`,
  `PaperLib.SimpleGraph.FiniteGraph.evalLocalRule_disjUnion_inr`,
  `PaperLib.SimpleGraph.FiniteGraph.evalLocalRule_sigma`,
  `PaperLib.SimpleGraph.FiniteGraph.evalLocalRule_replicate`.
- `PaperLib.SimpleGraph.mem_closedBallFinset_add_of_mem`,
  `PaperLib.SimpleGraph.FiniteGraph.map_mem_closedBallFinset_of_rootedIso_add`,
  `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass_evalLocalRule_eq_of_add`,
  `PaperLib.SimpleGraph.FiniteGraph.evalLocalRule_comp_eq_of_add`.
- `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClassOfRestr`,
  `PaperLib.SimpleGraph.FiniteGraph.labeledRootedBallClass_eq_ofRestr`,
  `PaperLib.SimpleGraph.FiniteGraph.integral_pi_labeledRootedBallClass_eq_restr`,
  `PaperLib.SimpleGraph.FiniteGraph.integrable_pi_labeledRootedBallClass_iff_restr`,
  `PaperLib.SimpleGraph.FiniteGraph.ae_pi_labeledRootedBallClass_iff_restr`,
  `PaperLib.SimpleGraph.FiniteGraph.integral_pi_labeledRootedBallClass_eq_of_rootedBallClass_eq`,
  `PaperLib.SimpleGraph.FiniteGraph.integrable_pi_labeledRootedBallClass_iff_of_rootedBallClass_eq`,
  `PaperLib.SimpleGraph.FiniteGraph.ae_pi_labeledRootedBallClass_iff_of_rootedBallClass_eq`.
-/

public section

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

/-! ### Labeled Rooted Finite Graphs and Isomorphism Classes -/

/-- A bundled rooted finite simple graph equipped with a vertex-labeling function into `L`. -/
structure LabeledRootedGraph (L : Type*) where
  /-- The underlying rooted finite simple graph. -/
  rooted : RootedGraph
  /-- The vertex-labeling function on `rooted.base.V`. -/
  label : rooted.base.V → L

namespace LabeledRootedGraph

/-- The label at the distinguished root vertex of a `LabeledRootedGraph`. -/
@[expose] def rootLabel {L : Type*} (H : LabeledRootedGraph L) : L := H.label H.rooted.root

theorem rootLabel_def {L : Type*} (H : LabeledRootedGraph L) :
    H.rootLabel = H.label H.rooted.root := rfl

end LabeledRootedGraph

/-- A root-preserving and label-preserving graph isomorphism between two `LabeledRootedGraph`s. -/
structure LabeledRootedIso {L : Type*} (H₁ H₂ : LabeledRootedGraph L) where
  /-- The underlying rooted graph isomorphism. -/
  toRootedIso : RootedIso H₁.rooted H₂.rooted
  /-- The isomorphism preserves vertex labels. -/
  map_label' : ∀ v : H₁.rooted.base.V, H₂.label (toRootedIso v) = H₁.label v

namespace LabeledRootedIso

section Basic
variable {L : Type*}

/-- `FunLike` instance viewing a `LabeledRootedIso` as a function on vertex types. -/
instance instFunLike (H₁ H₂ : LabeledRootedGraph L) :
    FunLike (LabeledRootedIso H₁ H₂) H₁.rooted.base.V H₂.rooted.base.V where
  coe e := e.toRootedIso
  coe_injective := by
    rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ h
    have he : e₁ = e₂ := DFunLike.coe_injective h
    subst he; rfl

@[ext] theorem ext {H₁ H₂ : LabeledRootedGraph L} {e₁ e₂ : LabeledRootedIso H₁ H₂}
    (h : ∀ v, e₁ v = e₂ v) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toRootedIso {H₁ H₂ : LabeledRootedGraph L} (e : LabeledRootedIso H₁ H₂)
    (v : H₁.rooted.base.V) : e.toRootedIso v = e v := rfl

@[simp, grind =] theorem map_root {H₁ H₂ : LabeledRootedGraph L} (e : LabeledRootedIso H₁ H₂) :
    e H₁.rooted.root = H₂.rooted.root := e.toRootedIso.map_root

@[simp, grind =] theorem map_label {H₁ H₂ : LabeledRootedGraph L} (e : LabeledRootedIso H₁ H₂)
    (v : H₁.rooted.base.V) : H₂.label (e v) = H₁.label v := e.map_label' v

@[simp] theorem map_adj_iff {H₁ H₂ : LabeledRootedGraph L} (e : LabeledRootedIso H₁ H₂)
    (u v : H₁.rooted.base.V) :
    H₂.rooted.base.graph.Adj (e u) (e v) ↔ H₁.rooted.base.graph.Adj u v :=
  e.toRootedIso.map_adj_iff u v

/-- The identity labeled rooted isomorphism on `H : LabeledRootedGraph L`. -/
@[expose] def refl (H : LabeledRootedGraph L) : LabeledRootedIso H H where
  toRootedIso := RootedIso.refl H.rooted
  map_label' _ := rfl

@[simp, grind =] theorem refl_apply (H : LabeledRootedGraph L) (v : H.rooted.base.V) :
    refl H v = v := rfl

/-- The inverse of a labeled rooted isomorphism. -/
@[expose] def symm {H₁ H₂ : LabeledRootedGraph L} (e : LabeledRootedIso H₁ H₂) :
    LabeledRootedIso H₂ H₁ where
  toRootedIso := e.toRootedIso.symm
  map_label' w := by
    have h := e.map_label' (e.toRootedIso.symm w)
    rw [e.toRootedIso.apply_symm_apply] at h
    exact h.symm

@[simp, grind =] theorem symm_apply_apply {H₁ H₂ : LabeledRootedGraph L}
    (e : LabeledRootedIso H₁ H₂) (v : H₁.rooted.base.V) :
    e.symm (e v) = v := e.toRootedIso.symm_apply_apply v

@[simp, grind =] theorem apply_symm_apply {H₁ H₂ : LabeledRootedGraph L}
    (e : LabeledRootedIso H₁ H₂) (w : H₂.rooted.base.V) :
    e (e.symm w) = w := e.toRootedIso.apply_symm_apply w

@[simp] theorem symm_symm {H₁ H₂ : LabeledRootedGraph L} (e : LabeledRootedIso H₁ H₂) :
    e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of labeled rooted isomorphisms. -/
@[expose] def trans {H₁ H₂ H₃ : LabeledRootedGraph L} (e₁ : LabeledRootedIso H₁ H₂)
    (e₂ : LabeledRootedIso H₂ H₃) : LabeledRootedIso H₁ H₃ where
  toRootedIso := e₁.toRootedIso.trans e₂.toRootedIso
  map_label' v := by
    change H₃.label (e₂ (e₁ v)) = H₁.label v
    rw [e₂.map_label, e₁.map_label]

@[simp, grind =] theorem trans_apply {H₁ H₂ H₃ : LabeledRootedGraph L}
    (e₁ : LabeledRootedIso H₁ H₂) (e₂ : LabeledRootedIso H₂ H₃) (v : H₁.rooted.base.V) :
    (e₁.trans e₂) v = e₂ (e₁ v) := rfl

@[simp] theorem refl_trans {H₁ H₂ : LabeledRootedGraph L} (e : LabeledRootedIso H₁ H₂) :
    (refl H₁).trans e = e := ext fun _ ↦ rfl

@[simp] theorem trans_refl {H₁ H₂ : LabeledRootedGraph L} (e : LabeledRootedIso H₁ H₂) :
    e.trans (refl H₂) = e := ext fun _ ↦ rfl

end Basic

end LabeledRootedIso

namespace LabeledRootedGraph

section Iso
variable {L : Type*}

/-- Two `LabeledRootedGraph`s are isomorphic when there is a root-preserving and label-preserving
graph isomorphism `LabeledRootedIso H₁ H₂`. -/
@[expose] def IsIso (H₁ H₂ : LabeledRootedGraph L) : Prop := Nonempty (LabeledRootedIso H₁ H₂)

theorem isIso_def (H₁ H₂ : LabeledRootedGraph L) :
    H₁.IsIso H₂ = Nonempty (LabeledRootedIso H₁ H₂) := rfl

@[simp, grind =] theorem isIso_iff {H₁ H₂ : LabeledRootedGraph L} :
    H₁.IsIso H₂ ↔ Nonempty (LabeledRootedIso H₁ H₂) := Iff.rfl

/-- Lift an explicit labeled rooted isomorphism to `LabeledRootedGraph.IsIso`. -/
theorem IsIso.of_iso {H₁ H₂ : LabeledRootedGraph L} (e : LabeledRootedIso H₁ H₂) :
    H₁.IsIso H₂ := ⟨e⟩

/-- Reflexivity of `PaperLib.SimpleGraph.LabeledRootedGraph.IsIso`. -/
@[refl] theorem IsIso.refl (H : LabeledRootedGraph L) : H.IsIso H := ⟨LabeledRootedIso.refl H⟩

/-- Symmetry of `PaperLib.SimpleGraph.LabeledRootedGraph.IsIso`. -/
@[symm] theorem IsIso.symm {H₁ H₂ : LabeledRootedGraph L} (h : H₁.IsIso H₂) : H₂.IsIso H₁ :=
  h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `PaperLib.SimpleGraph.LabeledRootedGraph.IsIso`. -/
@[trans] theorem IsIso.trans {H₁ H₂ H₃ : LabeledRootedGraph L} (h₁ : H₁.IsIso H₂)
    (h₂ : H₂.IsIso H₃) : H₁.IsIso H₃ := h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- `PaperLib.SimpleGraph.LabeledRootedGraph.IsIso` is an equivalence relation on
`LabeledRootedGraph L`. -/
theorem IsIso.equivalence : Equivalence (IsIso (L := L)) :=
  ⟨IsIso.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Labeled rooted isomorphism implies isomorphism of the underlying rooted graphs. -/
theorem IsIso.toRooted {H₁ H₂ : LabeledRootedGraph L} (h : H₁.IsIso H₂) :
    H₁.rooted.IsIso H₂.rooted := h.elim fun e ↦ RootedGraph.IsIso.of_iso e.toRootedIso

/-- Isomorphic labeled rooted graphs have equal root labels. -/
theorem IsIso.rootLabel_eq {H₁ H₂ : LabeledRootedGraph L} (h : H₁.IsIso H₂) :
    H₁.rootLabel = H₂.rootLabel := by
  obtain ⟨e⟩ := h
  rw [rootLabel_def, rootLabel_def, ← e.map_root, e.map_label]

/-- Setoid of labeled rooted finite simple graphs under root-and-label-preserving isomorphism. -/
@[expose] def isoSetoid : Setoid (LabeledRootedGraph L) := ⟨IsIso, IsIso.equivalence⟩

theorem isoSetoid_def : isoSetoid (L := L) = ⟨IsIso, IsIso.equivalence⟩ := rfl

@[simp, grind =] theorem isoSetoid_r_iff {H₁ H₂ : LabeledRootedGraph L} :
    isoSetoid.r H₁ H₂ ↔ H₁.IsIso H₂ := Iff.rfl

end Iso

/-- Positive `[Nontrivial]` witness on `Fin 2` with `Bool` labels: swapping vertices of `⊤`
together with their labels yields distinct but isomorphic labeled rooted graphs. -/
theorem exists_isIso_nontrivial :
    ∃ H₁ H₂ : LabeledRootedGraph Bool,
      Nontrivial H₁.rooted.base.V ∧ H₁ ≠ H₂ ∧ H₁.IsIso H₂ := by
  let G : FiniteGraph := ⟨Fin 2, (⊤ : SimpleGraph (Fin 2))⟩
  let H₁ : LabeledRootedGraph Bool := ⟨⟨G, (0 : Fin 2)⟩, fun v ↦ v == 0⟩
  let H₂ : LabeledRootedGraph Bool := ⟨⟨G, (1 : Fin 2)⟩, fun v ↦ v == 1⟩
  refine ⟨H₁, H₂, inferInstance, ?_, ⟨?_⟩⟩
  · intro heq
    have hroot : HEq H₁.rooted.root H₂.rooted.root := by rw [heq]
    exact zero_ne_one (eq_of_heq hroot)
  · exact
      { toRootedIso :=
          { toIso :=
              { toEquiv := Equiv.swap (0 : Fin 2) 1
                map_rel_iff' := by
                  intro a b
                  change (⊤ : SimpleGraph (Fin 2)).Adj (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) ↔
                    (⊤ : SimpleGraph (Fin 2)).Adj a b
                  simp }
            map_root' := by change Equiv.swap (0 : Fin 2) 1 0 = 1; simp }
        map_label' := fun v ↦ by fin_cases v <;> decide }

/-- Negative `[Nontrivial]` witness on `Fin 2` with `Bool` labels: two labelings of the same rooted
graph on `Fin 2` with different root labels are not labeled-rooted-isomorphic. -/
theorem exists_not_isIso_nontrivial :
    ∃ H₁ H₂ : LabeledRootedGraph Bool,
      Nontrivial H₁.rooted.base.V ∧ Nontrivial H₂.rooted.base.V ∧ ¬ H₁.IsIso H₂ := by
  let R : RootedGraph := ⟨⟨Fin 2, (⊤ : SimpleGraph (Fin 2))⟩, (0 : Fin 2)⟩
  let H₁ : LabeledRootedGraph Bool := ⟨R, fun _ ↦ true⟩
  let H₂ : LabeledRootedGraph Bool := ⟨R, fun _ ↦ false⟩
  refine ⟨H₁, H₂, inferInstance, inferInstance, fun hiso ↦ ?_⟩
  have hrl := hiso.rootLabel_eq
  rw [rootLabel_def, rootLabel_def] at hrl
  exact Bool.noConfusion hrl

end LabeledRootedGraph

/-- Isomorphism classes of `L`-labeled rooted finite simple graphs. -/
@[expose] def LabeledRootedGraphClass.{u} (L : Type u) : Type (max 1 u) :=
  Quotient (LabeledRootedGraph.isoSetoid (L := L))

namespace LabeledRootedGraphClass

section QuotientAPI
variable {L : Type*}

/-- Quotient map sending a labeled rooted finite graph to its isomorphism class. -/
@[expose] def mk (H : LabeledRootedGraph L) : LabeledRootedGraphClass L :=
  Quotient.mk LabeledRootedGraph.isoSetoid H

theorem mk_def (H : LabeledRootedGraph L) :
    mk H = Quotient.mk LabeledRootedGraph.isoSetoid H := rfl

theorem mk_eq_iff {H₁ H₂ : LabeledRootedGraph L} : mk H₁ = mk H₂ ↔ H₁.IsIso H₂ :=
  Quotient.eq (r := LabeledRootedGraph.isoSetoid)

/-- Induction principle for `PaperLib.SimpleGraph.LabeledRootedGraphClass`. -/
theorem ind {p : LabeledRootedGraphClass L → Prop} (h : ∀ H : LabeledRootedGraph L, p (mk H))
    (q : LabeledRootedGraphClass L) : p q := Quotient.ind h q

/-- Lift an isomorphism-invariant function from `LabeledRootedGraph L` to
`LabeledRootedGraphClass L`. -/
@[expose] def lift {α : Sort*} (f : LabeledRootedGraph L → α)
    (hf : ∀ H₁ H₂, H₁.IsIso H₂ → f H₁ = f H₂) : LabeledRootedGraphClass L → α :=
  Quotient.lift f hf

@[simp, grind =] theorem lift_mk {α : Sort*} (f : LabeledRootedGraph L → α)
    (hf : ∀ H₁ H₂, H₁.IsIso H₂ → f H₁ = f H₂) (H : LabeledRootedGraph L) :
    lift f hf (mk H) = f H := rfl

/-- Every labeled rooted isomorphism class has a representative `LabeledRootedGraph L`. -/
theorem exists_rep (q : LabeledRootedGraphClass L) : ∃ H : LabeledRootedGraph L, mk H = q :=
  Quotient.exists_rep q

/-- Forget vertex labels to obtain the underlying unlabeled `RootedGraphClass`. -/
@[expose] def toRootedGraphClass : LabeledRootedGraphClass L → RootedGraphClass :=
  lift (fun H ↦ RootedGraphClass.mk H.rooted)
    fun _ _ h ↦ RootedGraphClass.mk_eq_iff.mpr h.toRooted

theorem toRootedGraphClass_def (q : LabeledRootedGraphClass L) :
    q.toRootedGraphClass =
      lift (fun H ↦ RootedGraphClass.mk H.rooted)
        (fun _ _ h ↦ RootedGraphClass.mk_eq_iff.mpr h.toRooted) q := rfl

@[simp, grind =] theorem toRootedGraphClass_mk (H : LabeledRootedGraph L) :
    (mk H).toRootedGraphClass = RootedGraphClass.mk H.rooted := rfl

/-- Extract the label at the root vertex of a `LabeledRootedGraphClass L`. -/
@[expose] def rootLabel : LabeledRootedGraphClass L → L :=
  lift LabeledRootedGraph.rootLabel fun _ _ h ↦ h.rootLabel_eq

theorem rootLabel_def (q : LabeledRootedGraphClass L) :
    q.rootLabel = lift LabeledRootedGraph.rootLabel (fun _ _ h ↦ h.rootLabel_eq) q := rfl

@[simp, grind =] theorem rootLabel_mk (H : LabeledRootedGraph L) :
    (mk H).rootLabel = H.rootLabel := rfl

end QuotientAPI

end LabeledRootedGraphClass

/-! ### Labeled Rooted `r`-Balls and Local Rules -/

namespace FiniteGraph

section LabeledBall
variable {L L₁ L₂ : Type*}

/-- The labeled rooted closed `r`-ball around `x : G.V` in `G : FiniteGraph` equipped with vertex
labels `f : G.V → L`. -/
@[expose, reducible] noncomputable def labeledRootedBall (G : FiniteGraph) (r : ℕ) (f : G.V → L)
    (x : G.V) : LabeledRootedGraph L where
  rooted := G.rootedBall r x
  label v := f v.1

theorem labeledRootedBall_def (G : FiniteGraph) (r : ℕ) (f : G.V → L) (x : G.V) :
    G.labeledRootedBall r f x = ⟨G.rootedBall r x, fun v ↦ f v.1⟩ := rfl

theorem labeledRootedBall_rooted (G : FiniteGraph) (r : ℕ) (f : G.V → L) (x : G.V) :
    (G.labeledRootedBall r f x).rooted = G.rootedBall r x := rfl

theorem labeledRootedBall_label (G : FiniteGraph) (r : ℕ) (f : G.V → L) (x : G.V)
    (v : (G.rootedBall r x).base.V) :
    (G.labeledRootedBall r f x).label v = f v.1 := rfl

theorem labeledRootedBall_rootLabel (G : FiniteGraph) (r : ℕ) (f : G.V → L) (x : G.V) :
    (G.labeledRootedBall r f x).rootLabel = f x := rfl

/-- The labeled rooted isomorphism class of the closed `r`-ball around `x : G.V` in `G` with
vertex labels `f : G.V → L`. -/
@[expose] noncomputable def labeledRootedBallClass (G : FiniteGraph) (r : ℕ) (f : G.V → L)
    (x : G.V) : LabeledRootedGraphClass L :=
  LabeledRootedGraphClass.mk (G.labeledRootedBall r f x)

theorem labeledRootedBallClass_def (G : FiniteGraph) (r : ℕ) (f : G.V → L) (x : G.V) :
    G.labeledRootedBallClass r f x = LabeledRootedGraphClass.mk (G.labeledRootedBall r f x) := rfl

theorem labeledRootedBallClass_eq_iff {G₁ G₂ : FiniteGraph} {r₁ r₂ : ℕ}
    {f₁ : G₁.V → L} {f₂ : G₂.V → L} {x₁ : G₁.V} {x₂ : G₂.V} :
    G₁.labeledRootedBallClass r₁ f₁ x₁ = G₂.labeledRootedBallClass r₂ f₂ x₂ ↔
      (G₁.labeledRootedBall r₁ f₁ x₁).IsIso (G₂.labeledRootedBall r₂ f₂ x₂) :=
  LabeledRootedGraphClass.mk_eq_iff

@[simp, grind =] theorem toRootedGraphClass_labeledRootedBallClass (G : FiniteGraph) (r : ℕ)
    (f : G.V → L) (x : G.V) :
    (G.labeledRootedBallClass r f x).toRootedGraphClass = G.rootedBallClass r x := rfl

@[simp, grind =] theorem rootLabel_labeledRootedBallClass (G : FiniteGraph) (r : ℕ) (f : G.V → L)
    (x : G.V) : (G.labeledRootedBallClass r f x).rootLabel = f x := rfl

/-- Evaluate a radius-`r` local rule `Φ : LabeledRootedGraphClass L₁ → L₂` at vertex `x : G.V` on
input vertex labeling `f : G.V → L₁`. -/
@[expose] noncomputable def evalLocalRule (G : FiniteGraph) (r : ℕ)
    (Φ : LabeledRootedGraphClass L₁ → L₂) (f : G.V → L₁) (x : G.V) : L₂ :=
  Φ (G.labeledRootedBallClass r f x)

theorem evalLocalRule_def (G : FiniteGraph) (r : ℕ) (Φ : LabeledRootedGraphClass L₁ → L₂)
    (f : G.V → L₁) :
    G.evalLocalRule r Φ f = fun x ↦ Φ (G.labeledRootedBallClass r f x) := rfl

@[simp, grind =] theorem evalLocalRule_apply (G : FiniteGraph) (r : ℕ)
    (Φ : LabeledRootedGraphClass L₁ → L₂) (f : G.V → L₁) (x : G.V) :
    G.evalLocalRule r Φ f x = Φ (G.labeledRootedBallClass r f x) := rfl

/-! ### Invariance Under Isomorphisms, Adjacency-Closed Embeddings, and Disjoint Unions -/

/-- Graph isomorphisms compatible with vertex labelings preserve labeled rooted `r`-ball classes. -/
theorem labeledRootedBallClass_eq_of_iso {G₁ G₂ : FiniteGraph} (e : G₁.graph ≃g G₂.graph)
    (r : ℕ) {f₁ : G₁.V → L} {f₂ : G₂.V → L} (hf : ∀ v, f₂ (e v) = f₁ v) (x : G₁.V) :
    G₁.labeledRootedBallClass r f₁ x = G₂.labeledRootedBallClass r f₂ (e x) := by
  rw [labeledRootedBallClass_eq_iff, LabeledRootedGraph.isIso_iff]
  exact ⟨{ toRootedIso := rootedBallIsoOfIso e r x
           map_label' := fun v ↦ by
             change f₂ (rootedBallIsoOfIso e r x v).1 = f₁ v.1
             rw [rootedBallIsoOfIso_apply]
             exact hf v.1 }⟩

/-- Adjacency-closed graph embeddings compatible with vertex labelings preserve labeled rooted
`r`-ball classes. -/
theorem labeledRootedBallClass_eq_of_adj_closed {G₁ G₂ : FiniteGraph} (e : G₁.graph ↪g G₂.graph)
    (hclosed : ∀ u v, G₂.graph.Adj (e u) v → ∃ w, e w = v) (r : ℕ)
    {f₁ : G₁.V → L} {f₂ : G₂.V → L} (hf : ∀ v, f₂ (e v) = f₁ v) (x : G₁.V) :
    G₁.labeledRootedBallClass r f₁ x = G₂.labeledRootedBallClass r f₂ (e x) := by
  rw [labeledRootedBallClass_eq_iff, LabeledRootedGraph.isIso_iff]
  exact ⟨{ toRootedIso := rootedBallIsoOfAdjClosed e hclosed r x
           map_label' := fun v ↦ by
             change f₂ (rootedBallIsoOfAdjClosed e hclosed r x v).1 = f₁ v.1
             rw [rootedBallIsoOfAdjClosed_apply]
             exact hf v.1 }⟩

/-- Left inclusion into a binary disjoint union preserves labeled rooted `r`-ball classes. -/
@[simp, grind =] theorem labeledRootedBallClass_disjUnion_inl (G₁ G₂ : FiniteGraph) (r : ℕ)
    (f : (G₁.disjUnion G₂).V → L) (x : G₁.V) :
    (G₁.disjUnion G₂).labeledRootedBallClass r f (.inl x) =
      G₁.labeledRootedBallClass r (fun v ↦ f (.inl v)) x := by
  rw [← disjUnionInlEmb_apply G₁ G₂ x]
  exact (labeledRootedBallClass_eq_of_adj_closed (disjUnionInlEmb G₁ G₂)
    (disjUnionInlEmb_adj_closed G₁ G₂) r (fun v ↦ by rw [disjUnionInlEmb_apply]) x).symm

/-- Right inclusion into a binary disjoint union preserves labeled rooted `r`-ball classes. -/
@[simp, grind =] theorem labeledRootedBallClass_disjUnion_inr (G₁ G₂ : FiniteGraph) (r : ℕ)
    (f : (G₁.disjUnion G₂).V → L) (x : G₂.V) :
    (G₁.disjUnion G₂).labeledRootedBallClass r f (.inr x) =
      G₂.labeledRootedBallClass r (fun v ↦ f (.inr v)) x := by
  rw [← disjUnionInrEmb_apply G₁ G₂ x]
  exact (labeledRootedBallClass_eq_of_adj_closed (disjUnionInrEmb G₁ G₂)
    (disjUnionInrEmb_adj_closed G₁ G₂) r (fun v ↦ by rw [disjUnionInrEmb_apply]) x).symm

/-- Component inclusion into a finite sigma disjoint union preserves labeled rooted `r`-ball
classes. -/
@[simp, grind =] theorem labeledRootedBallClass_sigma {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : ι → FiniteGraph) (r : ℕ) (f : (FiniteGraph.sigma G).V → L) (i : ι) (x : (G i).V) :
    (FiniteGraph.sigma G).labeledRootedBallClass r f ⟨i, x⟩ =
      (G i).labeledRootedBallClass r (fun v ↦ f ⟨i, v⟩) x := by
  rw [← sigmaEmb_apply G i x]
  exact (labeledRootedBallClass_eq_of_adj_closed (sigmaEmb G i) (sigmaEmb_adj_closed G i) r
    (fun v ↦ by rw [sigmaEmb_apply]) x).symm

/-- Copy inclusion into a replication preserves labeled rooted `r`-ball classes. -/
@[simp, grind =] theorem labeledRootedBallClass_replicate (k : ℕ) (G : FiniteGraph) (r : ℕ)
    (f : (replicate k G).V → L) (i : Fin k) (x : G.V) :
    (replicate k G).labeledRootedBallClass r f (i, x) =
      G.labeledRootedBallClass r (fun v ↦ f (i, v)) x := by
  rw [← replicateEmb_apply k G i x]
  exact (labeledRootedBallClass_eq_of_adj_closed (replicateEmb k G i)
    (replicateEmb_adj_closed k G i) r (fun v ↦ by rw [replicateEmb_apply]) x).symm

/-- Evaluating a local rule on the left summand of a binary disjoint union depends only on the
left summand's labeling. -/
theorem evalLocalRule_disjUnion_inl (G₁ G₂ : FiniteGraph) (r : ℕ)
    (Φ : LabeledRootedGraphClass L₁ → L₂) (f : (G₁.disjUnion G₂).V → L₁) (x : G₁.V) :
    (G₁.disjUnion G₂).evalLocalRule r Φ f (.inl x) =
      G₁.evalLocalRule r Φ (fun v ↦ f (.inl v)) x := by
  rw [evalLocalRule_apply, evalLocalRule_apply, labeledRootedBallClass_disjUnion_inl]

/-- Evaluating a local rule on the right summand of a binary disjoint union depends only on the
right summand's labeling. -/
theorem evalLocalRule_disjUnion_inr (G₁ G₂ : FiniteGraph) (r : ℕ)
    (Φ : LabeledRootedGraphClass L₁ → L₂) (f : (G₁.disjUnion G₂).V → L₁) (x : G₂.V) :
    (G₁.disjUnion G₂).evalLocalRule r Φ f (.inr x) =
      G₂.evalLocalRule r Φ (fun v ↦ f (.inr v)) x := by
  rw [evalLocalRule_apply, evalLocalRule_apply, labeledRootedBallClass_disjUnion_inr]

/-- Evaluating a local rule on a summand of a sigma disjoint union depends only on that summand's
labeling. -/
theorem evalLocalRule_sigma {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → FiniteGraph) (r : ℕ)
    (Φ : LabeledRootedGraphClass L₁ → L₂) (f : (FiniteGraph.sigma G).V → L₁) (i : ι)
    (x : (G i).V) :
    (FiniteGraph.sigma G).evalLocalRule r Φ f ⟨i, x⟩ =
      (G i).evalLocalRule r Φ (fun v ↦ f ⟨i, v⟩) x := by
  rw [evalLocalRule_apply, evalLocalRule_apply, labeledRootedBallClass_sigma]

/-- Evaluating a local rule on the `i`-th copy of `replicate k G` depends only on the `i`-th copy's
labeling. -/
theorem evalLocalRule_replicate (k : ℕ) (G : FiniteGraph) (r : ℕ)
    (Φ : LabeledRootedGraphClass L₁ → L₂) (f : (replicate k G).V → L₁) (i : Fin k) (x : G.V) :
    (replicate k G).evalLocalRule r Φ f (i, x) =
      G.evalLocalRule r Φ (fun v ↦ f (i, v)) x := by
  rw [evalLocalRule_apply, evalLocalRule_apply, labeledRootedBallClass_replicate]

end LabeledBall

end FiniteGraph

/-! ### Nested `(δ + r)`-Ball Locality of Local Rules -/

/-- Triangle-inequality nesting of closed metric balls: a vertex within distance `r` of a vertex
in the `δ`-ball around `x` lies in the `(δ + r)`-ball around `x`. -/
theorem mem_closedBallFinset_add_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x y z : V} {δ r : ℕ} (hy : y ∈ G.closedBallFinset x δ) (hz : z ∈ G.closedBallFinset y r) :
    z ∈ G.closedBallFinset x (δ + r) := by
  rw [mem_closedBallFinset] at hy hz ⊢
  calc
    G.edist x z ≤ G.edist x y + G.edist y z := G.edist_triangle
    _ ≤ (δ : ℕ∞) + (r : ℕ∞) := add_le_add hy hz
    _ = ((δ + r : ℕ) : ℕ∞) := (Nat.cast_add δ r).symm

namespace FiniteGraph

private lemma edist_le_of_walk_closedBall {G : FiniteGraph} {x : G.V} {R : ℕ}
    {a b : G.V} (p : G.graph.Walk a b)
    (hp : ∀ w ∈ p.support, w ∈ G.graph.closedBallFinset x R) :
    (G.rootedBall R x).base.graph.edist
        ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩ ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have ha := hp a List.mem_cons_self
    have hb := hp b (List.mem_cons_of_mem a q.start_mem_support)
    have hq : ∀ w ∈ q.support, w ∈ G.graph.closedBallFinset x R := fun w hw ↦
      hp w (List.mem_cons_of_mem a hw)
    have hadj' : (G.rootedBall R x).base.graph.Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
      (rootedBall_adj G R x ⟨a, ha⟩ ⟨b, hb⟩).mpr hadj
    calc
      (G.rootedBall R x).base.graph.edist ⟨a, ha⟩
          ⟨c, hp c (List.mem_cons_of_mem a q.end_mem_support)⟩
        ≤ (G.rootedBall R x).base.graph.edist ⟨a, ha⟩ ⟨b, hb⟩ +
            (G.rootedBall R x).base.graph.edist ⟨b, hb⟩
              ⟨c, hp c (List.mem_cons_of_mem a q.end_mem_support)⟩ :=
          (G.rootedBall R x).base.graph.edist_triangle
      _ ≤ 1 + (q.length : ℕ∞) := add_le_add (SimpleGraph.Walk.cons hadj' .nil).edist_le (ih hq)
      _ = ((q.length + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

private lemma edist_val_le_rootedBall {G : FiniteGraph} {x : G.V} {R : ℕ}
    (u v : (G.rootedBall R x).base.V) :
    G.graph.edist u.1 v.1 ≤ (G.rootedBall R x).base.graph.edist u v := by
  let emb : (G.rootedBall R x).base.graph →g G.graph :=
    { toFun := Subtype.val, map_rel' := fun h ↦ (rootedBall_adj G R x _ _).mp h }
  exact emb.edist_le u v

private lemma edist_rootedBall_eq_of_add {G : FiniteGraph} {x : G.V} {δ r : ℕ}
    {y z : (G.rootedBall (δ + r) x).base.V} (hy : y.1 ∈ G.graph.closedBallFinset x δ)
    (hdist : G.graph.edist y.1 z.1 ≤ r) :
    (G.rootedBall (δ + r) x).base.graph.edist y z = G.graph.edist y.1 z.1 := by
  refine le_antisymm ?_ (edist_val_le_rootedBall y z)
  obtain ⟨p, hp⟩ := G.graph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hdist)
  have hlen : (p.length : ℕ∞) ≤ r := hp.trans_le hdist
  have hsupp : ∀ w ∈ p.support, w ∈ G.graph.closedBallFinset x (δ + r) := fun w hw ↦
    mem_closedBallFinset_add_of_mem hy <| mem_closedBallFinset.mpr <|
      (p.takeUntil w hw).edist_le.trans
        ((Nat.cast_le.mpr (p.length_takeUntil_le_length hw)).trans hlen)
  exact (edist_le_of_walk_closedBall (G := G) (x := x) (R := δ + r) p hsupp).trans_eq hp

private lemma edist_le_r_iff_in_rootedBall_add {G : FiniteGraph} {x : G.V} {δ r : ℕ}
    {y z : (G.rootedBall (δ + r) x).base.V} (hy : y.1 ∈ G.graph.closedBallFinset x δ) :
    (G.rootedBall (δ + r) x).base.graph.edist y z ≤ r ↔ z.1 ∈ G.graph.closedBallFinset y.1 r := by
  refine ⟨fun h ↦ mem_closedBallFinset.mpr ((edist_val_le_rootedBall y z).trans h), fun h ↦ ?_⟩
  rw [mem_closedBallFinset] at h; rw [edist_rootedBall_eq_of_add hy h]; exact h

private lemma rootedBall_edist_root_eq {G : FiniteGraph} {x : G.V} {R : ℕ}
    (y : (G.rootedBall R x).base.V) :
    (G.rootedBall R x).base.graph.edist (G.rootedBall R x).root y = G.graph.edist x y.1 := by
  have hy := mem_closedBallFinset.mp y.2
  refine le_antisymm ?_ (by
    simpa [rootedBall_root] using edist_val_le_rootedBall (G.rootedBall R x).root y)
  obtain ⟨p, hp⟩ := G.graph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hy)
  have hlen : (p.length : ℕ∞) ≤ R := hp.trans_le hy
  have hsupp : ∀ w ∈ p.support, w ∈ G.graph.closedBallFinset x R := fun w hw ↦
    mem_closedBallFinset.mpr <| (p.takeUntil w hw).edist_le.trans
      ((Nat.cast_le.mpr (p.length_takeUntil_le_length hw)).trans hlen)
  exact (edist_le_of_walk_closedBall (G := G) (x := x) (R := R) p hsupp).trans_eq hp

/-- Under a rooted isomorphism `e` between closed `(δ + r)`-balls around `x₁` and `x₂`, any vertex
`y` in the `δ`-ball around `x₁` maps into the `δ`-ball around `x₂`, and `e` restricts to a rooted
isomorphism between the closed `r`-balls around `y` and `(e y').1`. -/
theorem map_mem_closedBallFinset_of_rootedIso_add {G₁ G₂ : FiniteGraph} {δ r : ℕ}
    {x₁ : G₁.V} {x₂ : G₂.V}
    (e : RootedIso (G₁.rootedBall (δ + r) x₁) (G₂.rootedBall (δ + r) x₂))
    {y : G₁.V} (hy : y ∈ G₁.graph.closedBallFinset x₁ δ) :
    let y' : (G₁.rootedBall (δ + r) x₁).base.V :=
      ⟨y, closedBallFinset_mono (Nat.le_add_right δ r) hy⟩
    (e y').1 ∈ G₂.graph.closedBallFinset x₂ δ ∧
      ∃ e_y : RootedIso (G₁.rootedBall r y) (G₂.rootedBall r (e y').1),
        ∀ z : (G₁.rootedBall r y).base.V,
          (e_y z).1 = (e ⟨z.1, mem_closedBallFinset_add_of_mem hy z.2⟩).1 := by
  intro y'
  have hy2 : (e y').1 ∈ G₂.graph.closedBallFinset x₂ δ := by
    rw [mem_closedBallFinset, ← rootedBall_edist_root_eq (G := G₂) (x := x₂) (R := δ + r) (e y'),
      ← e.map_root]
    have hed : (G₂.rootedBall (δ + r) x₂).base.graph.edist
        (e (G₁.rootedBall (δ + r) x₁).root) (e y') =
        (G₁.rootedBall (δ + r) x₁).base.graph.edist (G₁.rootedBall (δ + r) x₁).root y' :=
      e.toIso.edist_eq _ _
    rw [hed, rootedBall_edist_root_eq (G := G₁) (x := x₁) (R := δ + r) y']
    exact mem_closedBallFinset.mp hy
  refine ⟨hy2, ?_⟩
  have hfwd : ∀ z : (G₁.rootedBall r y).base.V,
      (e ⟨z.1, mem_closedBallFinset_add_of_mem hy z.2⟩).1 ∈
        G₂.graph.closedBallFinset (e y').1 r := fun z ↦ by
    rw [← edist_le_r_iff_in_rootedBall_add (G := G₂) (x := x₂) (δ := δ) (r := r)
      (y := e y') (z := e ⟨z.1, mem_closedBallFinset_add_of_mem hy z.2⟩) hy2]
    change (G₂.rootedBall (δ + r) x₂).base.graph.edist (e.toIso y') (e.toIso _) ≤ r
    rw [e.toIso.edist_eq]
    exact (edist_le_r_iff_in_rootedBall_add (G := G₁) (x := x₁) (δ := δ) (r := r)
      (y := y') (z := ⟨z.1, mem_closedBallFinset_add_of_mem hy z.2⟩) hy).mpr z.2
  have hbwd : ∀ w : (G₂.rootedBall r (e y').1).base.V,
      (e.symm ⟨w.1, mem_closedBallFinset_add_of_mem hy2 w.2⟩).1 ∈
        G₁.graph.closedBallFinset y r := fun w ↦ by
    rw [← edist_le_r_iff_in_rootedBall_add (G := G₁) (x := x₁) (δ := δ) (r := r)
      (y := y') (z := e.symm ⟨w.1, mem_closedBallFinset_add_of_mem hy2 w.2⟩) hy]
    change (G₁.rootedBall (δ + r) x₁).base.graph.edist y' (e.toIso.symm _) ≤ r
    have heq : (G₁.rootedBall (δ + r) x₁).base.graph.edist y'
        (e.toIso.symm ⟨w.1, mem_closedBallFinset_add_of_mem hy2 w.2⟩) =
        (G₂.rootedBall (δ + r) x₂).base.graph.edist (e.toIso y')
          ⟨w.1, mem_closedBallFinset_add_of_mem hy2 w.2⟩ := by
      rw [← e.toIso.edist_eq, e.toIso.apply_symm_apply]
    rw [heq]
    exact (edist_le_r_iff_in_rootedBall_add (G := G₂) (x := x₂) (δ := δ) (r := r)
      (y := e y') (z := ⟨w.1, mem_closedBallFinset_add_of_mem hy2 w.2⟩) hy2).mpr w.2
  refine ⟨{ toIso :=
              { toFun := fun z ↦ ⟨(e ⟨z.1, mem_closedBallFinset_add_of_mem hy z.2⟩).1, hfwd z⟩
                invFun := fun w ↦
                  ⟨(e.symm ⟨w.1, mem_closedBallFinset_add_of_mem hy2 w.2⟩).1, hbwd w⟩
                left_inv := fun z ↦ Subtype.ext <| by
                  dsimp only; exact congrArg Subtype.val (e.symm_apply_apply _)
                right_inv := fun w ↦ Subtype.ext <| by
                  dsimp only; exact congrArg Subtype.val (e.apply_symm_apply _)
                map_rel_iff' := by
                  intro u v
                  change G₂.graph.Adj (e ⟨u.1, _⟩).1 (e ⟨v.1, _⟩).1 ↔ G₁.graph.Adj u.1 v.1
                  rw [← rootedBall_adj G₂ (δ + r) x₂, e.map_adj_iff, rootedBall_adj] }
            map_root' := Subtype.ext rfl }, fun _ ↦ rfl⟩

/-- Nested `(δ + r)`-ball locality of local rules: if the labeled `(δ + r)`-balls around `x₁` in
`(G₁, f₁)` and around `x₂` in `(G₂, f₂)` are isomorphic, then the `δ`-balls around `x₁` and `x₂`
labeled by the radius-`r` local rule `Φ` are also isomorphic. -/
theorem labeledRootedBallClass_evalLocalRule_eq_of_add {L₁ L₂ : Type*}
    {G₁ G₂ : FiniteGraph} {δ r : ℕ} (Φ : LabeledRootedGraphClass L₁ → L₂)
    {f₁ : G₁.V → L₁} {f₂ : G₂.V → L₁} {x₁ : G₁.V} {x₂ : G₂.V}
    (h : G₁.labeledRootedBallClass (δ + r) f₁ x₁ = G₂.labeledRootedBallClass (δ + r) f₂ x₂) :
    G₁.labeledRootedBallClass δ (G₁.evalLocalRule r Φ f₁) x₁ =
      G₂.labeledRootedBallClass δ (G₂.evalLocalRule r Φ f₂) x₂ := by
  rw [labeledRootedBallClass_eq_iff, LabeledRootedGraph.isIso_iff] at h ⊢
  obtain ⟨e⟩ := h
  let eR : RootedIso (G₁.rootedBall (δ + r) x₁) (G₂.rootedBall (δ + r) x₂) := e.toRootedIso
  refine ⟨{ toRootedIso :=
              { toIso :=
                  { toFun := fun y ↦
                      ⟨(eR ⟨y.1, closedBallFinset_mono (Nat.le_add_right δ r) y.2⟩).1,
                        (map_mem_closedBallFinset_of_rootedIso_add eR y.2).1⟩
                    invFun := fun w ↦
                      ⟨(eR.symm ⟨w.1, closedBallFinset_mono (Nat.le_add_right δ r) w.2⟩).1,
                        (map_mem_closedBallFinset_of_rootedIso_add eR.symm w.2).1⟩
                    left_inv := fun y ↦ Subtype.ext <| by
                      dsimp only; exact congrArg Subtype.val (eR.symm_apply_apply _)
                    right_inv := fun w ↦ Subtype.ext <| by
                      dsimp only; exact congrArg Subtype.val (eR.apply_symm_apply _)
                    map_rel_iff' := by
                      intro u v
                      change G₂.graph.Adj (eR ⟨u.1, _⟩).1 (eR ⟨v.1, _⟩).1 ↔ G₁.graph.Adj u.1 v.1
                      rw [← rootedBall_adj G₂ (δ + r) x₂, eR.map_adj_iff, rootedBall_adj] }
                map_root' := Subtype.ext <| by
                  simpa [rootedBall_root] using congrArg Subtype.val eR.map_root }
            map_label' := fun y ↦ ?_ }⟩
  change G₂.evalLocalRule r Φ f₂
      (eR ⟨y.1, closedBallFinset_mono (Nat.le_add_right δ r) y.2⟩).1 =
    G₁.evalLocalRule r Φ f₁ y.1
  rw [evalLocalRule_apply, evalLocalRule_apply]
  congr 1; symm
  rw [labeledRootedBallClass_eq_iff, LabeledRootedGraph.isIso_iff]
  obtain ⟨_, e_y, he_y⟩ := map_mem_closedBallFinset_of_rootedIso_add eR y.2
  refine ⟨{ toRootedIso := e_y, map_label' := fun z ↦ ?_ }⟩
  change f₂ (e_y z).1 = f₁ z.1
  rw [he_y z]
  exact e.map_label ⟨z.1, mem_closedBallFinset_add_of_mem y.2 z.2⟩

/-- Composition locality: composing a radius-`δ` local rule `Ψ` with a radius-`r` local rule `Φ`
produces a value depending only on the labeled `(δ + r)`-ball around the vertex. -/
theorem evalLocalRule_comp_eq_of_add {L₁ L₂ L₃ : Type*} {G₁ G₂ : FiniteGraph} {δ r : ℕ}
    (Ψ : LabeledRootedGraphClass L₂ → L₃) (Φ : LabeledRootedGraphClass L₁ → L₂)
    {f₁ : G₁.V → L₁} {f₂ : G₂.V → L₁} {x₁ : G₁.V} {x₂ : G₂.V}
    (h : G₁.labeledRootedBallClass (δ + r) f₁ x₁ = G₂.labeledRootedBallClass (δ + r) f₂ x₂) :
    G₁.evalLocalRule δ Ψ (G₁.evalLocalRule r Φ f₁) x₁ =
      G₂.evalLocalRule δ Ψ (G₂.evalLocalRule r Φ f₂) x₂ := by
  rw [evalLocalRule_apply, evalLocalRule_apply,
    labeledRootedBallClass_evalLocalRule_eq_of_add Φ h]

/-! ### Product-Measure (`Measure.pi`) Restriction and Isomorphism Invariance on `r`-Balls -/

section ProductMeasure
open MeasureTheory

/-- The labeled rooted `r`-ball isomorphism class around `x : G.V` constructed directly from a
vertex labeling `ω` restricted to the ball vertices `(G.rootedBall r x).base.V`. -/
@[expose] noncomputable def labeledRootedBallClassOfRestr {L : Type*} (G : FiniteGraph) (r : ℕ)
    (x : G.V) (ω : (G.rootedBall r x).base.V → L) : LabeledRootedGraphClass L :=
  LabeledRootedGraphClass.mk ⟨G.rootedBall r x, ω⟩

theorem labeledRootedBallClassOfRestr_def {L : Type*} (G : FiniteGraph) (r : ℕ) (x : G.V)
    (ω : (G.rootedBall r x).base.V → L) :
    G.labeledRootedBallClassOfRestr r x ω = LabeledRootedGraphClass.mk ⟨G.rootedBall r x, ω⟩ := rfl

/-- `G.labeledRootedBallClass r f x` depends on `f : G.V → L` only through its restriction to the
closed `r`-ball around `x`. -/
theorem labeledRootedBallClass_eq_ofRestr {L : Type*} (G : FiniteGraph) (r : ℕ) (f : G.V → L)
    (x : G.V) :
    G.labeledRootedBallClass r f x = G.labeledRootedBallClassOfRestr r x (fun v ↦ f v.1) := rfl

private lemma labeledRootedBallClassOfRestr_comp_piCongrLeft {L : Type*} [MeasurableSpace L]
    {G₁ G₂ : FiniteGraph} {r : ℕ} {x₁ : G₁.V} {x₂ : G₂.V}
    (e : RootedIso (G₁.rootedBall r x₁) (G₂.rootedBall r x₂))
    (ω : (G₁.rootedBall r x₁).base.V → L) :
    G₂.labeledRootedBallClassOfRestr r x₂
        (MeasurableEquiv.piCongrLeft (fun _ ↦ L) e.toIso.toEquiv ω) =
      G₁.labeledRootedBallClassOfRestr r x₁ ω := by
  symm
  rw [labeledRootedBallClassOfRestr_def, labeledRootedBallClassOfRestr_def,
    LabeledRootedGraphClass.mk_eq_iff, LabeledRootedGraph.isIso_iff]
  refine ⟨{ toRootedIso := e, map_label' := fun v ↦ ?_ }⟩
  change MeasurableEquiv.piCongrLeft (fun _ ↦ L) e.toIso.toEquiv ω (e.toIso.toEquiv v) = ω v
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (G₂.rootedBall r x₂).base.V ↦ L) (e := e.toIso.toEquiv) ω v

private noncomputable abbrev piBallMeasure {L : Type*} [MeasurableSpace L] (μ : Measure L)
    (G : FiniteGraph) (r : ℕ) (x : G.V) : Measure ((G.rootedBall r x).base.V → L) :=
  Measure.pi (fun _ : (G.rootedBall r x).base.V ↦ μ)

private noncomputable abbrev piOutsideBallMeasure {L : Type*} [MeasurableSpace L] (μ : Measure L)
    (G : FiniteGraph) (r : ℕ) (x : G.V) :
    Measure ({v : G.V // ¬ v ∈ (G.graph.closedBallFinset x r : Set G.V)} → L) :=
  Measure.pi (fun _ : {v : G.V // ¬ v ∈ (G.graph.closedBallFinset x r : Set G.V)} ↦ μ)

private lemma measurePreserving_piRestrictBall {L : Type*} [MeasurableSpace L] (μ : Measure L)
    [IsProbabilityMeasure μ] (G : FiniteGraph) (r : ℕ) (x : G.V) :
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : G.V ↦ L)
        (fun v : G.V ↦ v ∈ (G.graph.closedBallFinset x r : Set G.V)))
      (Measure.pi (fun _ : G.V ↦ μ))
      ((piBallMeasure μ G r x).prod (piOutsideBallMeasure μ G r x)) := by
  let p : G.V → Prop := fun v ↦ v ∈ (G.graph.closedBallFinset x r : Set G.V)
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (α := fun _ : G.V ↦ L) (fun _ ↦ μ) p
  have hpi : (@Measure.pi {v : G.V // p v} (fun _ ↦ L) (Subtype.fintype p)
      (fun _ ↦ ‹MeasurableSpace L›) (fun _ ↦ μ)) = piBallMeasure μ G r x := by
    congr 1; exact Subsingleton.elim _ _
  rwa [hpi] at hmp

private lemma ae_prod_fst_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {p : α → Prop} :
    (∀ᵐ z ∂μ.prod ν, p z.1) ↔ ∀ᵐ x ∂μ, p x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae h⟩
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  have hne : (ae ν).NeBot := MeasureTheory.ae_neBot.mpr (IsProbabilityMeasure.ne_zero ν)
  exact hx.exists.choose_spec

section Integrability
variable {L E : Type*} [MeasurableSpace L] (μ : Measure L) [IsProbabilityMeasure μ]
  [NormedAddCommGroup E]

/-- Integrability of a function of `G.labeledRootedBallClass r f x` under the i.i.d. product
probability measure on `G.V → L` is equivalent to integrability over the restricted `r`-ball
labeling space. -/
theorem integrable_pi_labeledRootedBallClass_iff_restr (G : FiniteGraph) (r : ℕ) (x : G.V)
    (Ψ : LabeledRootedGraphClass L → E) :
    Integrable (fun f : G.V → L ↦ Ψ (G.labeledRootedBallClass r f x))
        (Measure.pi (fun _ : G.V ↦ μ)) ↔
      Integrable (fun ω : (G.rootedBall r x).base.V → L ↦
          Ψ (G.labeledRootedBallClassOfRestr r x ω))
        (Measure.pi (fun _ : (G.rootedBall r x).base.V ↦ μ)) := by
  have hcomp := (measurePreserving_piRestrictBall μ G r x).integrable_comp_emb
    (g := fun z ↦ Ψ (G.labeledRootedBallClassOfRestr r x z.1))
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : G.V ↦ L)
      (fun v : G.V ↦ v ∈ (G.graph.closedBallFinset x r : Set G.V))).measurableEmbedding
  change Integrable (fun f : G.V → L ↦ Ψ (G.labeledRootedBallClass r f x))
      (Measure.pi (fun _ : G.V ↦ μ)) ↔ _ at hcomp
  rw [hcomp]
  exact Integrable.comp_fst_iff (E := E) (μ := piBallMeasure μ G r x)
    (ν := piOutsideBallMeasure μ G r x)
    (f := fun ω ↦ Ψ (G.labeledRootedBallClassOfRestr r x ω))
    (IsProbabilityMeasure.ne_zero (piOutsideBallMeasure μ G r x))

/-- If two rooted `r`-balls `(G₁, x₁)` and `(G₂, x₂)` have the same rooted isomorphism class, then
integrability of `Ψ ∘ labeledRootedBallClass` under i.i.d. `μ` labelings agrees on `G₁` and
`G₂`. -/
theorem integrable_pi_labeledRootedBallClass_iff_of_rootedBallClass_eq {G₁ G₂ : FiniteGraph}
    {r : ℕ} {x₁ : G₁.V} {x₂ : G₂.V} (h : G₁.rootedBallClass r x₁ = G₂.rootedBallClass r x₂)
    (Ψ : LabeledRootedGraphClass L → E) :
    Integrable (fun f : G₁.V → L ↦ Ψ (G₁.labeledRootedBallClass r f x₁))
        (Measure.pi (fun _ : G₁.V ↦ μ)) ↔
      Integrable (fun f : G₂.V → L ↦ Ψ (G₂.labeledRootedBallClass r f x₂))
        (Measure.pi (fun _ : G₂.V ↦ μ)) := by
  rw [integrable_pi_labeledRootedBallClass_iff_restr μ G₁ r x₁ Ψ,
    integrable_pi_labeledRootedBallClass_iff_restr μ G₂ r x₂ Ψ]
  obtain ⟨e⟩ := RootedGraph.isIso_iff.mp (rootedBallClass_eq_iff.mp h)
  let mp := MeasureTheory.measurePreserving_piCongrLeft
    (α := fun _ : (G₂.rootedBall r x₂).base.V ↦ L) (fun _ ↦ μ) e.toIso.toEquiv
  rw [← mp.integrable_comp_emb (g := fun ω ↦ Ψ (G₂.labeledRootedBallClassOfRestr r x₂ ω))
    (MeasurableEquiv.piCongrLeft (fun _ : (G₂.rootedBall r x₂).base.V ↦ L)
      e.toIso.toEquiv).measurableEmbedding]
  have hfun :
      (fun ω ↦ Ψ (G₂.labeledRootedBallClassOfRestr r x₂
        (MeasurableEquiv.piCongrLeft (fun _ ↦ L) e.toIso.toEquiv ω))) =
      (fun ω ↦ Ψ (G₁.labeledRootedBallClassOfRestr r x₁ ω)) := funext fun ω ↦
    congrArg Ψ (labeledRootedBallClassOfRestr_comp_piCongrLeft e ω)
  rw [Function.comp_def, hfun]

section Integrals
variable [NormedSpace ℝ E]

/-- Integrating any function of `G.labeledRootedBallClass r f x` against the i.i.d. product
probability measure on `G.V → L` reduces to integrating over the vertices of the `r`-ball alone. -/
theorem integral_pi_labeledRootedBallClass_eq_restr (G : FiniteGraph) (r : ℕ) (x : G.V)
    (Ψ : LabeledRootedGraphClass L → E) :
    ∫ f : G.V → L, Ψ (G.labeledRootedBallClass r f x) ∂Measure.pi (fun _ : G.V ↦ μ) =
      ∫ ω : (G.rootedBall r x).base.V → L,
        Ψ (G.labeledRootedBallClassOfRestr r x ω)
          ∂Measure.pi (fun _ : (G.rootedBall r x).base.V ↦ μ) := by
  have hcomp := (measurePreserving_piRestrictBall μ G r x).integral_comp'
    (fun z ↦ Ψ (G.labeledRootedBallClassOfRestr r x z.1))
  change (∫ f : G.V → L, Ψ (G.labeledRootedBallClass r f x) ∂Measure.pi (fun _ : G.V ↦ μ)) = _
    at hcomp
  rw [hcomp, integral_fun_fst (μ := piBallMeasure μ G r x) (ν := piOutsideBallMeasure μ G r x)
    (fun ω ↦ Ψ (G.labeledRootedBallClassOfRestr r x ω))]
  simp [piBallMeasure]

/-- If two rooted `r`-balls `(G₁, x₁)` and `(G₂, x₂)` have the same rooted isomorphism class, then
any function of the random labeled `r`-ball has the same Bochner integral under i.i.d. `μ`
labelings of `G₁` and `G₂`. -/
theorem integral_pi_labeledRootedBallClass_eq_of_rootedBallClass_eq {G₁ G₂ : FiniteGraph} {r : ℕ}
    {x₁ : G₁.V} {x₂ : G₂.V} (h : G₁.rootedBallClass r x₁ = G₂.rootedBallClass r x₂)
    (Ψ : LabeledRootedGraphClass L → E) :
    ∫ f : G₁.V → L, Ψ (G₁.labeledRootedBallClass r f x₁) ∂Measure.pi (fun _ : G₁.V ↦ μ) =
      ∫ f : G₂.V → L, Ψ (G₂.labeledRootedBallClass r f x₂) ∂Measure.pi (fun _ : G₂.V ↦ μ) := by
  rw [integral_pi_labeledRootedBallClass_eq_restr μ G₁ r x₁ Ψ,
    integral_pi_labeledRootedBallClass_eq_restr μ G₂ r x₂ Ψ]
  obtain ⟨e⟩ := RootedGraph.isIso_iff.mp (rootedBallClass_eq_iff.mp h)
  let mp := MeasureTheory.measurePreserving_piCongrLeft
    (α := fun _ : (G₂.rootedBall r x₂).base.V ↦ L) (fun _ ↦ μ) e.toIso.toEquiv
  rw [← mp.integral_comp' (fun ω ↦ Ψ (G₂.labeledRootedBallClassOfRestr r x₂ ω))]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦
    congrArg Ψ (labeledRootedBallClassOfRestr_comp_piCongrLeft e ω).symm

end Integrals
end Integrability

section AlmostEverywhere
variable {L : Type*} [MeasurableSpace L] (μ : Measure L) [IsProbabilityMeasure μ]

private lemma ae_comp_measurableEquiv_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} {e : α ≃ᵐ β} (hmp : MeasurePreserving e μ₁ μ₂)
    {P : β → Prop} : (∀ᵐ x ∂μ₁, P (e x)) ↔ ∀ᵐ y ∂μ₂, P y := by
  rw [← hmp.map_eq, ← MeasurableEquiv.map_ae e μ₁]; rfl

/-- Almost-everywhere properties of `G.labeledRootedBallClass r f x` under the i.i.d. product
probability measure on `G.V → L` reduce to the restricted `r`-ball labeling space. -/
theorem ae_pi_labeledRootedBallClass_iff_restr (G : FiniteGraph) (r : ℕ) (x : G.V)
    (P : LabeledRootedGraphClass L → Prop) :
    (∀ᵐ f ∂Measure.pi (fun _ : G.V ↦ μ), P (G.labeledRootedBallClass r f x)) ↔
      ∀ᵐ ω ∂Measure.pi (fun _ : (G.rootedBall r x).base.V ↦ μ),
        P (G.labeledRootedBallClassOfRestr r x ω) := by
  have hcomp := ae_comp_measurableEquiv_iff (measurePreserving_piRestrictBall μ G r x)
    (P := fun z ↦ P (G.labeledRootedBallClassOfRestr r x z.1))
  change (∀ᵐ f ∂Measure.pi (fun _ : G.V ↦ μ), P (G.labeledRootedBallClass r f x)) ↔ _ at hcomp
  rw [hcomp]
  exact ae_prod_fst_iff (μ := piBallMeasure μ G r x) (ν := piOutsideBallMeasure μ G r x)
    (p := fun ω ↦ P (G.labeledRootedBallClassOfRestr r x ω))

/-- If two rooted `r`-balls `(G₁, x₁)` and `(G₂, x₂)` have the same rooted isomorphism class, then
almost-everywhere properties of the random labeled `r`-ball under i.i.d. `μ` labelings are
equivalent on `G₁` and `G₂`. -/
theorem ae_pi_labeledRootedBallClass_iff_of_rootedBallClass_eq {G₁ G₂ : FiniteGraph} {r : ℕ}
    {x₁ : G₁.V} {x₂ : G₂.V} (h : G₁.rootedBallClass r x₁ = G₂.rootedBallClass r x₂)
    (P : LabeledRootedGraphClass L → Prop) :
    (∀ᵐ f ∂Measure.pi (fun _ : G₁.V ↦ μ), P (G₁.labeledRootedBallClass r f x₁)) ↔
      ∀ᵐ f ∂Measure.pi (fun _ : G₂.V ↦ μ), P (G₂.labeledRootedBallClass r f x₂) := by
  rw [ae_pi_labeledRootedBallClass_iff_restr μ G₁ r x₁ P,
    ae_pi_labeledRootedBallClass_iff_restr μ G₂ r x₂ P]
  obtain ⟨e⟩ := RootedGraph.isIso_iff.mp (rootedBallClass_eq_iff.mp h)
  let mp := MeasureTheory.measurePreserving_piCongrLeft
    (α := fun _ : (G₂.rootedBall r x₂).base.V ↦ L) (fun _ ↦ μ) e.toIso.toEquiv
  rw [← ae_comp_measurableEquiv_iff mp
    (P := fun ω ↦ P (G₂.labeledRootedBallClassOfRestr r x₂ ω))]
  simp_rw [labeledRootedBallClassOfRestr_comp_piCongrLeft e]

end AlmostEverywhere

end ProductMeasure

end FiniteGraph

end PaperLib.SimpleGraph

