module

public import PaperLib.Combinatorics.LocalGraphTopology.Completeness

/-!
# Doubly-Rooted Graphs and Their Complete Local Ultrametric Space

Develops the quotient space `SimpleGraph.DoublyLocallyFiniteRootedClass` of doubly-rooted
connected locally finite countable graphs modulo doubly-pointed graph isomorphism, the root-swap
involution and forgetful root projections, the radius-`R` agreement relation, and completeness of
the doubly-rooted local ultrametric `SimpleGraph.doublyLocalDist`:
- **Doubly-rooted graphs and isomorphism classes**: `DoublyRootedGraph`, doubly-pointed
  isomorphisms (`DoublyPointedIso`, `IsDoublyPointedIso`), isomorphism classes
  (`DoublyRootedClass`, `DoublyLocallyFiniteRootedClass`), the root-swap involution `rootSwap`,
  forgetful root projections `fstRoot` and `sndRoot`, and inter-root distance `rootDist`.
- **Radius-`R` agreement and doubly-rooted local ultrametric**: `GraphAgreesUpTo`,
  `DoublyRootedClass.AgreesUpTo`, the ultrametric `doublyLocalDist`, its threshold equivalence
  `doublyLocalDist_le_half_pow_iff`, ultrametric inequality `doublyLocalDist_ultrametric`,
  separation of points `eq_of_forall_agreesUpTo`, and completeness of
  `DoublyLocallyFiniteRootedClass` (`instMetricSpaceDoublyLocallyFiniteRootedClass`,
  `instCompleteSpaceDoublyLocallyFiniteRootedClass`).

## Main declarations

- `SimpleGraph.DoublyRootedGraph`, `SimpleGraph.DoublyPointedIso`,
  `SimpleGraph.IsDoublyPointedIso`, `SimpleGraph.DoublyRootedClass`,
  `SimpleGraph.DoublyLocallyFiniteRootedClass`,
  `SimpleGraph.DoublyLocallyFiniteRootedClass.rootSwap`,
  `SimpleGraph.DoublyLocallyFiniteRootedClass.fstRoot`,
  `SimpleGraph.DoublyLocallyFiniteRootedClass.sndRoot`,
  `SimpleGraph.DoublyRootedClass.rootDist`.
- `SimpleGraph.GraphAgreesUpTo`, `SimpleGraph.DoublyRootedClass.AgreesUpTo`,
  `SimpleGraph.doublyLocalDist`, `SimpleGraph.eq_of_forall_agreesUpTo`,
  `SimpleGraph.doublyLocalDist_le_half_pow_iff`, `SimpleGraph.doublyLocalDist_ultrametric`,
  `SimpleGraph.instMetricSpaceDoublyLocallyFiniteRootedClass`,
  `SimpleGraph.instCompleteSpaceDoublyLocallyFiniteRootedClass`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Doubly-Rooted Graphs and Doubly-Pointed Isomorphisms -/

section DoublyRootedCarriers

/-- A connected countable simple graph on a subset of `ℕ` with two distinguished roots. -/
structure DoublyRootedGraph extends CountableGraph where
  /-- The first distinguished root vertex. -/
  root₁ : verts
  /-- The second distinguished root vertex. -/
  root₂ : verts

namespace DoublyRootedGraph

/-- Extensionality for `DoublyRootedGraph`. -/
@[ext] theorem ext {z₁ z₂ : DoublyRootedGraph} (hb : z₁.toCountableGraph = z₂.toCountableGraph)
    (hr₁ : HEq z₁.root₁ z₂.root₁) (hr₂ : HEq z₁.root₂ z₂.root₂) : z₁ = z₂ := by
  cases z₁; cases z₂; simp only at hb hr₁ hr₂; subst hb; subst hr₁; subst hr₂; rfl

/-- Forget the second root to obtain a `RootedCountableGraph` rooted at `root₁`. -/
def toRooted₁ (z : DoublyRootedGraph) : RootedCountableGraph := ⟨z.toCountableGraph, z.root₁⟩

/-- Forget the first root to obtain a `RootedCountableGraph` rooted at `root₂`. -/
def toRooted₂ (z : DoublyRootedGraph) : RootedCountableGraph := ⟨z.toCountableGraph, z.root₂⟩

/-- Exchange the two distinguished roots of a `DoublyRootedGraph`. -/
def swapRoots (z : DoublyRootedGraph) : DoublyRootedGraph := ⟨z.toCountableGraph, z.root₂, z.root₁⟩

/-- Swapping roots twice recovers the original `DoublyRootedGraph`. -/
@[simp, grind =] theorem swapRoots_swapRoots (z : DoublyRootedGraph) :
    z.swapRoots.swapRoots = z := rfl

/-- Graph distance between the two roots of a `DoublyRootedGraph`. -/
noncomputable def rootDist (z : DoublyRootedGraph) : ℕ := z.graph.dist z.root₁ z.root₂

/-- Realize any doubly-rooted connected graph on a countable vertex type as a
`DoublyRootedGraph`. -/
noncomputable def ofCountable {V : Type*} [Countable V] (G : SimpleGraph V) (hconn : G.Connected)
    (o x : V) : DoublyRootedGraph :=
  ⟨CountableGraph.ofCountable G hconn,
    CountableGraph.ofCountableIso G hconn o, CountableGraph.ofCountableIso G hconn x⟩

end DoublyRootedGraph

/-- A graph isomorphism between doubly-rooted simple graphs preserving both roots. -/
@[ext] structure DoublyPointedIso {V W : Type*} (G : SimpleGraph V) (o₁ x₁ : V)
    (H : SimpleGraph W) (o₂ x₂ : W) where
  /-- The underlying graph isomorphism. -/
  toIso : G ≃g H
  /-- The isomorphism sends the first root `o₁` to `o₂`. -/
  map_root₁' : toIso o₁ = o₂
  /-- The isomorphism sends the second root `x₁` to `x₂`. -/
  map_root₂' : toIso x₁ = x₂

namespace DoublyPointedIso
variable {V W X : Type*} {G : SimpleGraph V} {o₁ x₁ : V} {H : SimpleGraph W} {o₂ x₂ : W}
  {K : SimpleGraph X} {o₃ x₃ : X}

/-- `FunLike` instance viewing a `DoublyPointedIso` as a function on vertex types. -/
instance instFunLike : FunLike (DoublyPointedIso G o₁ x₁ H o₂ x₂) V W where
  coe e := e.toIso
  coe_injective _ _ h := DoublyPointedIso.ext (DFunLike.coe_injective h)

@[simp] theorem coe_toIso (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) (v : V) : e.toIso v = e v := rfl

@[simp, grind =] theorem map_root₁ (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) : e o₁ = o₂ :=
  e.map_root₁'

@[simp, grind =] theorem map_root₂ (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) : e x₁ = x₂ :=
  e.map_root₂'

@[simp] theorem map_adj_iff (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) {u v : V} :
    H.Adj (e u) (e v) ↔ G.Adj u v := e.toIso.map_adj_iff

/-- The identity `DoublyPointedIso` on a doubly-rooted simple graph. -/
def refl (G : SimpleGraph V) (o x : V) : DoublyPointedIso G o x G o x := ⟨Iso.refl, rfl, rfl⟩

/-- The inverse of a `DoublyPointedIso`. -/
def symm (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) : DoublyPointedIso H o₂ x₂ G o₁ x₁ :=
  ⟨e.toIso.symm, e.toIso.symm_apply_eq.mpr e.map_root₁'.symm,
    e.toIso.symm_apply_eq.mpr e.map_root₂'.symm⟩

/-- Transitivity (composition) of `DoublyPointedIso`s. -/
def trans (e₁ : DoublyPointedIso G o₁ x₁ H o₂ x₂) (e₂ : DoublyPointedIso H o₂ x₂ K o₃ x₃) :
    DoublyPointedIso G o₁ x₁ K o₃ x₃ :=
  ⟨e₁.toIso.trans e₂.toIso,
    by change e₂.toIso (e₁.toIso o₁) = o₃; rw [e₁.map_root₁', e₂.map_root₁'],
    by change e₂.toIso (e₁.toIso x₁) = x₃; rw [e₁.map_root₂', e₂.map_root₂']⟩

/-- Swap the roles of the two roots in a `DoublyPointedIso`. -/
def swap (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) : DoublyPointedIso G x₁ o₁ H x₂ o₂ :=
  ⟨e.toIso, e.map_root₂', e.map_root₁'⟩

/-- Forget the second root to obtain a `PointedIso` at the first root. -/
def toPointedIso₁ (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) : PointedIso G o₁ H o₂ :=
  ⟨e.toIso, e.map_root₁'⟩

/-- Forget the first root to obtain a `PointedIso` at the second root. -/
def toPointedIso₂ (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) : PointedIso G x₁ H x₂ :=
  ⟨e.toIso, e.map_root₂'⟩

/-- A `DoublyPointedIso` preserves extended graph distance between the two roots. -/
theorem edist_eq (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) : H.edist o₂ x₂ = G.edist o₁ x₁ := by
  have h1 : H.edist (e o₁) (e x₁) ≤ G.edist o₁ x₁ := e.toIso.toHom.edist_le o₁ x₁
  have h2 : G.edist (e.symm o₂) (e.symm x₂) ≤ H.edist o₂ x₂ := e.symm.toIso.toHom.edist_le o₂ x₂
  rw [e.map_root₁, e.map_root₂] at h1
  rw [e.symm.map_root₁, e.symm.map_root₂] at h2
  exact le_antisymm h1 h2

/-- A `DoublyPointedIso` preserves graph distance between the two roots. -/
theorem dist_eq (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) : H.dist o₂ x₂ = G.dist o₁ x₁ := by
  simp [SimpleGraph.dist, e.edist_eq]

/-- Restrict a `DoublyPointedIso` to closed `r`-balls around the primary roots whenever the
secondary root `x₁` lies in `G.closedBallSet o₁ r`. -/
def restrictClosedBall (e : DoublyPointedIso G o₁ x₁ H o₂ x₂) (r : ℕ)
    (hx : x₁ ∈ G.closedBallSet o₁ r) :
    DoublyPointedIso
      (G.closedBallGraph o₁ r) (G.closedBallRoot o₁ r) ⟨x₁, hx⟩
      (H.closedBallGraph o₂ r) (H.closedBallRoot o₂ r)
      ⟨x₂, e.map_root₂' ▸ e.toPointedIso₁.toPointedCopy.mapsTo_closedBallSet r hx⟩ :=
  ⟨(e.toPointedIso₁.restrictClosedBall r).toIso, Subtype.ext e.map_root₁', Subtype.ext e.map_root₂'⟩

end DoublyPointedIso

/-- Two doubly-rooted simple graphs are doubly-pointed-isomorphic when `DoublyPointedIso` is
nonempty. -/
def IsDoublyPointedIso {V W : Type*} (G : SimpleGraph V) (o₁ x₁ : V)
    (H : SimpleGraph W) (o₂ x₂ : W) : Prop :=
  Nonempty (DoublyPointedIso G o₁ x₁ H o₂ x₂)

theorem isDoublyPointedIso_def {V W : Type*} (G : SimpleGraph V) (o₁ x₁ : V)
    (H : SimpleGraph W) (o₂ x₂ : W) :
    IsDoublyPointedIso G o₁ x₁ H o₂ x₂ = Nonempty (DoublyPointedIso G o₁ x₁ H o₂ x₂) := rfl

@[simp, grind =] theorem isDoublyPointedIso_iff {V W : Type*} {G : SimpleGraph V} {o₁ x₁ : V}
    {H : SimpleGraph W} {o₂ x₂ : W} :
    IsDoublyPointedIso G o₁ x₁ H o₂ x₂ ↔ Nonempty (DoublyPointedIso G o₁ x₁ H o₂ x₂) := Iff.rfl

/-- Reflexivity of `SimpleGraph.IsDoublyPointedIso`. -/
theorem IsDoublyPointedIso.refl {V : Type*} (G : SimpleGraph V) (o x : V) :
    IsDoublyPointedIso G o x G o x := ⟨DoublyPointedIso.refl G o x⟩

/-- Symmetry of `SimpleGraph.IsDoublyPointedIso`. -/
theorem IsDoublyPointedIso.symm {V W : Type*} {G : SimpleGraph V} {o₁ x₁ : V}
    {H : SimpleGraph W} {o₂ x₂ : W} (h : IsDoublyPointedIso G o₁ x₁ H o₂ x₂) :
    IsDoublyPointedIso H o₂ x₂ G o₁ x₁ := h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `SimpleGraph.IsDoublyPointedIso`. -/
theorem IsDoublyPointedIso.trans {V W X : Type*} {G : SimpleGraph V} {o₁ x₁ : V}
    {H : SimpleGraph W} {o₂ x₂ : W} {K : SimpleGraph X} {o₃ x₃ : X}
    (h₁ : IsDoublyPointedIso G o₁ x₁ H o₂ x₂) (h₂ : IsDoublyPointedIso H o₂ x₂ K o₃ x₃) :
    IsDoublyPointedIso G o₁ x₁ K o₃ x₃ := h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- Doubly-pointed isomorphism relation on `DoublyRootedGraph`. -/
def DoublyRootedGraph.IsIso (z₁ z₂ : DoublyRootedGraph) : Prop :=
  IsDoublyPointedIso z₁.graph z₁.root₁ z₁.root₂ z₂.graph z₂.root₁ z₂.root₂

theorem DoublyRootedGraph.isIso_def (z₁ z₂ : DoublyRootedGraph) :
    z₁.IsIso z₂ = IsDoublyPointedIso z₁.graph z₁.root₁ z₁.root₂ z₂.graph z₂.root₁ z₂.root₂ := rfl

@[simp, grind =] theorem DoublyRootedGraph.isIso_iff {z₁ z₂ : DoublyRootedGraph} :
    z₁.IsIso z₂ ↔ IsDoublyPointedIso z₁.graph z₁.root₁ z₁.root₂ z₂.graph z₂.root₁ z₂.root₂ :=
  Iff.rfl

/-- Setoid of `DoublyRootedGraph` under doubly-pointed graph isomorphism. -/
def DoublyRootedGraph.isoSetoid : Setoid DoublyRootedGraph where
  r := DoublyRootedGraph.IsIso
  iseqv := ⟨fun _ ↦ IsDoublyPointedIso.refl _ _ _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Doubly-rooted isomorphism classes of countable connected simple graphs (`Type 0` carrier). -/
def DoublyRootedClass : Type := Quotient DoublyRootedGraph.isoSetoid

namespace DoublyRootedClass

/-- Quotient map sending a `DoublyRootedGraph` to its doubly-rooted isomorphism class. -/
def mk (z : DoublyRootedGraph) : DoublyRootedClass := Quotient.mk DoublyRootedGraph.isoSetoid z

theorem mk_def (z : DoublyRootedGraph) :
    mk z = Quotient.mk DoublyRootedGraph.isoSetoid z := rfl

theorem mk_eq_iff {z₁ z₂ : DoublyRootedGraph} : mk z₁ = mk z₂ ↔ z₁.IsIso z₂ :=
  Quotient.eq (r := DoublyRootedGraph.isoSetoid)

/-- Induction principle for `DoublyRootedClass`. -/
theorem ind {p : DoublyRootedClass → Prop} (h : ∀ z : DoublyRootedGraph, p (mk z))
    (c : DoublyRootedClass) : p c := Quotient.ind h c

/-- Lift a doubly-pointed-isomorphism-invariant function from `DoublyRootedGraph` to
`DoublyRootedClass`. -/
def lift {α : Sort*} (f : DoublyRootedGraph → α) (hf : ∀ z₁ z₂, z₁.IsIso z₂ → f z₁ = f z₂) :
    DoublyRootedClass → α := Quotient.lift f hf

@[simp, grind =] theorem lift_mk {α : Sort*} (f : DoublyRootedGraph → α)
    (hf : ∀ z₁ z₂, z₁.IsIso z₂ → f z₁ = f z₂) (z : DoublyRootedGraph) :
    lift f hf (mk z) = f z := rfl

/-- Every doubly-rooted countable isomorphism class has a representative. -/
theorem exists_rep (c : DoublyRootedClass) : ∃ z : DoublyRootedGraph, mk z = c :=
  Quotient.exists_rep c

/-- Local finiteness lifted to doubly-rooted countable isomorphism classes. -/
def IsLocallyFinite : DoublyRootedClass → Prop :=
  lift (fun z ↦ z.IsLocallyFinite) (fun _ _ h ↦ h.elim fun e ↦ propext e.toIso.isLocallyFinite_iff)

@[simp, grind =] theorem isLocallyFinite_mk (z : DoublyRootedGraph) :
    (mk z).IsLocallyFinite ↔ z.IsLocallyFinite := Iff.rfl

/-- Graph distance between the two roots lifted to `DoublyRootedClass`. -/
noncomputable def rootDist : DoublyRootedClass → ℕ :=
  lift (fun z ↦ z.rootDist) (fun _ _ h ↦ h.elim fun e ↦ e.dist_eq.symm)

@[simp, grind =] theorem rootDist_mk (z : DoublyRootedGraph) :
    (mk z).rootDist = z.rootDist := rfl

end DoublyRootedClass

/-- Locally finite doubly-rooted countable isomorphism classes (`Type 0` carrier). -/
abbrev DoublyLocallyFiniteRootedClass : Type := {z : DoublyRootedClass // z.IsLocallyFinite}

namespace DoublyLocallyFiniteRootedClass

/-- The root-swap involution `[(G, o, x)] ↦ [(G, x, o)]` on `DoublyLocallyFiniteRootedClass`. -/
noncomputable def rootSwap : DoublyLocallyFiniteRootedClass ≃ DoublyLocallyFiniteRootedClass where
  toFun z :=
    ⟨DoublyRootedClass.lift (fun w ↦ DoublyRootedClass.mk w.swapRoots)
      (fun _ _ h ↦ DoublyRootedClass.mk_eq_iff.mpr (h.elim fun e ↦ ⟨e.swap⟩)) z.1,
      DoublyRootedClass.ind (p := fun c ↦ c.IsLocallyFinite →
        (DoublyRootedClass.lift (fun w ↦ DoublyRootedClass.mk w.swapRoots)
          (fun _ _ h ↦ DoublyRootedClass.mk_eq_iff.mpr (h.elim fun e ↦ ⟨e.swap⟩))
          c).IsLocallyFinite)
        (fun _ hw ↦ hw) z.1 z.2⟩
  invFun z :=
    ⟨DoublyRootedClass.lift (fun w ↦ DoublyRootedClass.mk w.swapRoots)
      (fun _ _ h ↦ DoublyRootedClass.mk_eq_iff.mpr (h.elim fun e ↦ ⟨e.swap⟩)) z.1,
      DoublyRootedClass.ind (p := fun c ↦ c.IsLocallyFinite →
        (DoublyRootedClass.lift (fun w ↦ DoublyRootedClass.mk w.swapRoots)
          (fun _ _ h ↦ DoublyRootedClass.mk_eq_iff.mpr (h.elim fun e ↦ ⟨e.swap⟩))
          c).IsLocallyFinite)
        (fun _ hw ↦ hw) z.1 z.2⟩
  left_inv z := by
    refine Subtype.ext ?_
    obtain ⟨w, hw⟩ := DoublyRootedClass.exists_rep z.1
    have hz : z = ⟨DoublyRootedClass.mk w, hw ▸ z.2⟩ := Subtype.ext hw.symm
    rw [hz]; rfl
  right_inv z := by
    refine Subtype.ext ?_
    obtain ⟨w, hw⟩ := DoublyRootedClass.exists_rep z.1
    have hz : z = ⟨DoublyRootedClass.mk w, hw ▸ z.2⟩ := Subtype.ext hw.symm
    rw [hz]; rfl

@[simp, grind =] theorem rootSwap_apply_mk (w : DoublyRootedGraph) (hw : w.IsLocallyFinite) :
    rootSwap ⟨DoublyRootedClass.mk w, hw⟩ = ⟨DoublyRootedClass.mk w.swapRoots, hw⟩ := rfl

@[simp] theorem rootSwap_symm : rootSwap.symm = rootSwap := rfl

@[simp, grind =] theorem rootSwap_involutive (z : DoublyLocallyFiniteRootedClass) :
    rootSwap (rootSwap z) = z := rootSwap.left_inv z

@[simp, grind =] theorem rootDist_rootSwap (z : DoublyLocallyFiniteRootedClass) :
    (rootSwap z).1.rootDist = z.1.rootDist := by
  obtain ⟨w, hw⟩ := DoublyRootedClass.exists_rep z.1
  have hz : z = ⟨DoublyRootedClass.mk w, hw ▸ z.2⟩ := Subtype.ext hw.symm
  rw [hz]
  exact w.graph.dist_comm

/-- Forgetful projection `[(G, o, x)] ↦ [(G, o)]` onto the first root. -/
def fstRoot (z : DoublyLocallyFiniteRootedClass) : LocallyFiniteRootedClass :=
  ⟨DoublyRootedClass.lift (fun w ↦ RootedCountableClass.mk w.toRooted₁)
    (fun _ _ h ↦ RootedCountableClass.mk_eq_iff.mpr (h.elim fun e ↦ ⟨e.toPointedIso₁⟩)) z.1,
    DoublyRootedClass.ind (p := fun c ↦ c.IsLocallyFinite →
      (DoublyRootedClass.lift (fun w ↦ RootedCountableClass.mk w.toRooted₁)
        (fun _ _ h ↦ RootedCountableClass.mk_eq_iff.mpr (h.elim fun e ↦ ⟨e.toPointedIso₁⟩))
        c).IsLocallyFinite)
      (fun _ hw ↦ hw) z.1 z.2⟩

@[simp, grind =] theorem fstRoot_mk (w : DoublyRootedGraph) (hw : w.IsLocallyFinite) :
    fstRoot ⟨DoublyRootedClass.mk w, hw⟩ = ⟨RootedCountableClass.mk w.toRooted₁, hw⟩ := rfl

/-- Forgetful projection `[(G, o, x)] ↦ [(G, x)]` onto the second root. -/
def sndRoot (z : DoublyLocallyFiniteRootedClass) : LocallyFiniteRootedClass :=
  ⟨DoublyRootedClass.lift (fun w ↦ RootedCountableClass.mk w.toRooted₂)
    (fun _ _ h ↦ RootedCountableClass.mk_eq_iff.mpr (h.elim fun e ↦ ⟨e.toPointedIso₂⟩)) z.1,
    DoublyRootedClass.ind (p := fun c ↦ c.IsLocallyFinite →
      (DoublyRootedClass.lift (fun w ↦ RootedCountableClass.mk w.toRooted₂)
        (fun _ _ h ↦ RootedCountableClass.mk_eq_iff.mpr (h.elim fun e ↦ ⟨e.toPointedIso₂⟩))
        c).IsLocallyFinite)
      (fun _ hw ↦ hw) z.1 z.2⟩

@[simp, grind =] theorem sndRoot_mk (w : DoublyRootedGraph) (hw : w.IsLocallyFinite) :
    sndRoot ⟨DoublyRootedClass.mk w, hw⟩ = ⟨RootedCountableClass.mk w.toRooted₂, hw⟩ := rfl

/-- The second-root projection equals `fstRoot ∘ rootSwap`. -/
theorem sndRoot_eq_fstRoot_comp_rootSwap : sndRoot = fstRoot ∘ rootSwap := by
  ext z : 1
  obtain ⟨w, hw⟩ := DoublyRootedClass.exists_rep z.1
  have hz : z = ⟨DoublyRootedClass.mk w, hw ▸ z.2⟩ := Subtype.ext hw.symm
  rw [hz]; rfl

end DoublyLocallyFiniteRootedClass

end DoublyRootedCarriers

/-! ### Polish Ultrametric Space on `DoublyLocallyFiniteRootedClass` -/

section DoublyRootedMetric

/-- Concrete representative-level agreement up to radius `R` around the primary roots. -/
def GraphAgreesUpTo (z₁ z₂ : DoublyRootedGraph) (R : ℕ) : Prop :=
  ∃ (h₁ : z₁.root₂ ∈ z₁.graph.closedBallSet z₁.root₁ R)
    (h₂ : z₂.root₂ ∈ z₂.graph.closedBallSet z₂.root₁ R),
    IsDoublyPointedIso
      (z₁.graph.closedBallGraph z₁.root₁ R) (z₁.graph.closedBallRoot z₁.root₁ R) ⟨z₁.root₂, h₁⟩
      (z₂.graph.closedBallGraph z₂.root₁ R) (z₂.graph.closedBallRoot z₂.root₁ R) ⟨z₂.root₂, h₂⟩

/-- Pointed-isomorphic doubly-rooted graphs agree up to the same radius. -/
theorem graphAgreesUpTo_congr {z₁ z₂ w₁ w₂ : DoublyRootedGraph} {R : ℕ}
    (h₁ : z₁.IsIso w₁) (h₂ : z₂.IsIso w₂) (h : GraphAgreesUpTo z₁ z₂ R) :
    GraphAgreesUpTo w₁ w₂ R := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨hx₁, hx₂, ⟨e⟩⟩ := h
  have hwx₁ : w₁.root₂ ∈ w₁.graph.closedBallSet w₁.root₁ R :=
    e₁.map_root₂ ▸ e₁.toPointedIso₁.toPointedCopy.mapsTo_closedBallSet R hx₁
  have hwx₂ : w₂.root₂ ∈ w₂.graph.closedBallSet w₂.root₁ R :=
    e₂.map_root₂ ▸ e₂.toPointedIso₁.toPointedCopy.mapsTo_closedBallSet R hx₂
  have r₁ : DoublyPointedIso
      (w₁.graph.closedBallGraph w₁.root₁ R) (w₁.graph.closedBallRoot w₁.root₁ R) ⟨w₁.root₂, hwx₁⟩
      (z₁.graph.closedBallGraph z₁.root₁ R) (z₁.graph.closedBallRoot z₁.root₁ R) ⟨z₁.root₂, hx₁⟩ :=
    { toIso := (e₁.symm.toPointedIso₁.restrictClosedBall R).toIso
      map_root₁' := Subtype.ext e₁.symm.map_root₁
      map_root₂' := Subtype.ext e₁.symm.map_root₂ }
  have r₂ : DoublyPointedIso
      (z₂.graph.closedBallGraph z₂.root₁ R) (z₂.graph.closedBallRoot z₂.root₁ R) ⟨z₂.root₂, hx₂⟩
      (w₂.graph.closedBallGraph w₂.root₁ R) (w₂.graph.closedBallRoot w₂.root₁ R) ⟨w₂.root₂, hwx₂⟩ :=
    { toIso := (e₂.toPointedIso₁.restrictClosedBall R).toIso
      map_root₁' := Subtype.ext e₂.map_root₁
      map_root₂' := Subtype.ext e₂.map_root₂ }
  exact ⟨hwx₁, hwx₂, ⟨(r₁.trans e).trans r₂⟩⟩

/-- Two doubly-rooted countable graph classes agree up to radius `R` around their primary roots if
both have inter-root distance at most `R` and their closed `R`-balls around the primary roots are
doubly-pointed isomorphic. -/
def DoublyRootedClass.AgreesUpTo (z₁ z₂ : DoublyRootedClass) (R : ℕ) : Prop :=
  Quotient.lift₂ (fun w₁ w₂ ↦ GraphAgreesUpTo w₁ w₂ R)
    (fun _ _ _ _ (h₁ : DoublyRootedGraph.IsIso _ _) (h₂ : DoublyRootedGraph.IsIso _ _) ↦
      propext ⟨graphAgreesUpTo_congr h₁ h₂, graphAgreesUpTo_congr h₁.symm h₂.symm⟩) z₁ z₂

@[simp, grind =] theorem DoublyRootedClass.agreesUpTo_mk_iff {w₁ w₂ : DoublyRootedGraph} {R : ℕ} :
    (DoublyRootedClass.mk w₁).AgreesUpTo (DoublyRootedClass.mk w₂) R ↔ GraphAgreesUpTo w₁ w₂ R :=
  Iff.rfl

private lemma mem_closedBallSet_iff_dist_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (o x : V) (R : ℕ) : x ∈ G.closedBallSet o R ↔ G.dist o x ≤ R := by
  rw [mem_closedBallSet, ← (hconn o x).coe_dist_eq_edist]
  exact Nat.cast_le

private lemma agreesUpTo_refl_of_rootDist_le {z : DoublyRootedClass} {R : ℕ}
    (hR : z.rootDist ≤ R) : z.AgreesUpTo z R := by
  obtain ⟨w, rfl⟩ := DoublyRootedClass.exists_rep z
  have hx : w.root₂ ∈ w.graph.closedBallSet w.root₁ R :=
    (mem_closedBallSet_iff_dist_le w.connected w.root₁ w.root₂ R).mpr hR
  exact ⟨hx, hx, IsDoublyPointedIso.refl _ _ _⟩

private lemma agreesUpTo_symm {z₁ z₂ : DoublyRootedClass} {R : ℕ} (h : z₁.AgreesUpTo z₂ R) :
    z₂.AgreesUpTo z₁ R := by
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep z₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep z₂
  obtain ⟨h₁, h₂, e⟩ := h
  exact ⟨h₂, h₁, e.symm⟩

private lemma agreesUpTo_trans {z₁ z₂ z₃ : DoublyRootedClass} {R : ℕ}
    (h₁₂ : z₁.AgreesUpTo z₂ R) (h₂₃ : z₂.AgreesUpTo z₃ R) : z₁.AgreesUpTo z₃ R := by
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep z₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep z₂
  obtain ⟨w₃, rfl⟩ := DoublyRootedClass.exists_rep z₃
  obtain ⟨hx₁, hx₂, e₁₂⟩ := h₁₂
  obtain ⟨_, hx₃, e₂₃⟩ := h₂₃
  exact ⟨hx₁, hx₃, e₁₂.trans e₂₃⟩

private lemma agreesUpTo_rootDist_eq {z₁ z₂ : DoublyRootedClass} {R : ℕ}
    (h : z₁.AgreesUpTo z₂ R) : z₁.rootDist = z₂.rootDist ∧ z₁.rootDist ≤ R := by
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep z₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep z₂
  obtain ⟨hx₁, hx₂, ⟨e⟩⟩ := h
  have hd : (w₂.graph.closedBallGraph w₂.root₁ R).dist
      (w₂.graph.closedBallRoot w₂.root₁ R) ⟨w₂.root₂, hx₂⟩ =
      (w₁.graph.closedBallGraph w₁.root₁ R).dist
        (w₁.graph.closedBallRoot w₁.root₁ R) ⟨w₁.root₂, hx₁⟩ := e.dist_eq
  have hb₁ : (w₁.graph.closedBallGraph w₁.root₁ R).dist
      (w₁.graph.closedBallRoot w₁.root₁ R) ⟨w₁.root₂, hx₁⟩ = w₁.graph.dist w₁.root₁ w₁.root₂ := by
    simp [SimpleGraph.dist, edist_closedBallGraph_root]
  have hb₂ : (w₂.graph.closedBallGraph w₂.root₁ R).dist
      (w₂.graph.closedBallRoot w₂.root₁ R) ⟨w₂.root₂, hx₂⟩ = w₂.graph.dist w₂.root₁ w₂.root₂ := by
    simp [SimpleGraph.dist, edist_closedBallGraph_root]
  rw [hb₁, hb₂] at hd
  exact ⟨hd.symm, (mem_closedBallSet_iff_dist_le w₁.connected w₁.root₁ w₁.root₂ R).mp hx₁⟩

private lemma agreesUpTo_of_le {z₁ z₂ : DoublyRootedClass} {k m : ℕ}
    (h : z₁.AgreesUpTo z₂ m) (hk : z₁.rootDist ≤ k) (hkm : k ≤ m) : z₁.AgreesUpTo z₂ k := by
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep z₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep z₂
  obtain ⟨hd_eq, _⟩ := agreesUpTo_rootDist_eq h
  obtain ⟨hx₁m, hx₂m, ⟨e⟩⟩ := h
  have hx₁k : w₁.root₂ ∈ w₁.graph.closedBallSet w₁.root₁ k :=
    (mem_closedBallSet_iff_dist_le w₁.connected w₁.root₁ w₁.root₂ k).mpr hk
  have hx₂k : w₂.root₂ ∈ w₂.graph.closedBallSet w₂.root₁ k :=
    (mem_closedBallSet_iff_dist_le w₂.connected w₂.root₁ w₂.root₂ k).mpr (by
      change (DoublyRootedClass.mk w₂).rootDist ≤ k; rw [← hd_eq]; exact hk)
  let rBall : (w₁.graph.closedBallGraph w₁.root₁ m).closedBallSet
      (w₁.graph.closedBallRoot w₁.root₁ m) k :=
    ⟨⟨w₁.root₂, hx₁m⟩, by rw [mem_closedBallSet, edist_closedBallGraph_root]; exact hx₁k⟩
  let e_res := e.toPointedIso₁.restrictClosedBall k
  let e_comp := ((nestedClosedBallPointedIso w₁.graph w₁.root₁ hkm).symm.trans e_res).trans
    (nestedClosedBallPointedIso w₂.graph w₂.root₁ hkm)
  refine ⟨hx₁k, hx₂k, ⟨{ toIso := e_comp.toIso, map_root₁' := e_comp.map_root, map_root₂' := ?_ }⟩⟩
  apply Subtype.ext
  change ((nestedClosedBallPointedIso w₂.graph w₂.root₁ hkm)
    (e_res ((nestedClosedBallPointedIso w₁.graph w₁.root₁ hkm).symm ⟨w₁.root₂, hx₁k⟩))).1 = w₂.root₂
  have hsub : (nestedClosedBallPointedIso w₁.graph w₁.root₁ hkm).symm ⟨w₁.root₂, hx₁k⟩ = rBall :=
    Subtype.ext (Subtype.ext rfl)
  rw [hsub]
  exact congrArg Subtype.val e.map_root₂

private lemma agreesUpTo_ballClass_eq {z₁ z₂ : DoublyLocallyFiniteRootedClass} {R : ℕ}
    (h : z₁.1.AgreesUpTo z₂.1 R) :
    (DoublyLocallyFiniteRootedClass.fstRoot z₁).1.ballClass R =
      (DoublyLocallyFiniteRootedClass.fstRoot z₂).1.ballClass R := by
  rcases z₁ with ⟨c₁, hc₁⟩
  rcases z₂ with ⟨c₂, hc₂⟩
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep c₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep c₂
  obtain ⟨_, _, ⟨e⟩⟩ := h
  dsimp [DoublyLocallyFiniteRootedClass.fstRoot]
  rw [RootedCountableClass.mk_eq_iff]
  exact ⟨(w₁.toRooted₁.closedBallPointedIso R).trans
    (e.toPointedIso₁.trans (w₂.toRooted₁.closedBallPointedIso R).symm)⟩

private def iterStepDoubly {X : ℕ → Type*} (π : ∀ n, X (n + 1) → X n) (m : ℕ) :
    ∀ d : ℕ, X (m + d) → X m
  | 0, x => x
  | d + 1, x => iterStepDoubly π m d (π (m + d) x)

private lemma cast_transitionDoubly {X : ℕ → Type*} (π : ∀ n, X (n + 1) → X n) {a b : ℕ}
    (h : b = a) (x : X (a + 1)) : π b (congrArg (· + 1) h ▸ x) = h ▸ π a x := by
  subst h; rfl

private lemma iterStepDoubly_add {X : ℕ → Type*} (π : ∀ n, X (n + 1) → X n) (m d₁ d₂ : ℕ)
    (x : X (m + (d₁ + d₂))) :
    iterStepDoubly π m d₁ (iterStepDoubly π (m + d₁) d₂ (Nat.add_assoc m d₁ d₂ ▸ x)) =
      iterStepDoubly π m (d₁ + d₂) x := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
    change iterStepDoubly π m d₁ (iterStepDoubly π (m + d₁) d₂
      (π (m + d₁ + d₂) (congrArg (· + 1) (Nat.add_assoc m d₁ d₂) ▸ x))) =
      iterStepDoubly π m (d₁ + d₂) (π (m + (d₁ + d₂)) x)
    rw [cast_transitionDoubly π (Nat.add_assoc m d₁ d₂) x, ih (π (m + (d₁ + d₂)) x)]

private lemma exists_compatible_seq_doubly {X : ℕ → Type*} [∀ n, Finite (X n)]
    [∀ n, Nonempty (X n)] (π : ∀ n, X (n + 1) → X n) :
    ∃ x : ∀ n, X n, ∀ n, π n (x (n + 1)) = x n := by
  let Ext (n : ℕ) (a : X n) : Prop := ∀ d : ℕ, ∃ y : X (n + d), iterStepDoubly π n d y = a
  have h0 : ∃ a : X 0, Ext 0 a := by
    obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber
      (fun k ↦ iterStepDoubly π 0 k (Classical.arbitrary (X (0 + k))))
    refine ⟨a, fun d ↦ ?_⟩
    obtain ⟨m, hm, hdm⟩ := (Set.infinite_coe_iff.mp ha).exists_gt d
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hdm)
    exact ⟨iterStepDoubly π (0 + d) e
      (Nat.add_assoc 0 d e ▸ Classical.arbitrary (X (0 + (d + e)))),
      (iterStepDoubly_add π 0 d e _).trans hm⟩
  have hstep : ∀ (n : ℕ) (a : X n), Ext n a → ∃ b : X (n + 1), π n b = a ∧ Ext (n + 1) b := by
    intro n a ha
    let g : ℕ → X (n + 1) := fun d ↦
      iterStepDoubly π (n + 1) d (Nat.add_assoc n 1 d ▸ (ha (1 + d)).choose)
    obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber g
    refine ⟨b, ?_, fun d ↦ ?_⟩
    · obtain ⟨d, hd⟩ := (Set.infinite_coe_iff.mp hb).nonempty
      have hbd : g d = b := hd
      rw [← hbd]
      exact (iterStepDoubly_add π n 1 d (ha (1 + d)).choose).trans (ha (1 + d)).choose_spec
    · obtain ⟨m, hm, hdm⟩ := (Set.infinite_coe_iff.mp hb).exists_gt d
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hdm)
      exact ⟨iterStepDoubly π (n + 1 + d) e
        (Nat.add_assoc (n + 1) d e ▸ Nat.add_assoc n 1 (d + e) ▸ (ha (1 + (d + e))).choose),
        (iterStepDoubly_add π (n + 1) d e _).trans hm⟩
  let seq : ∀ n, {a : X n // Ext n a} := Nat.rec ⟨h0.choose, h0.choose_spec⟩
    (fun n prev ↦ ⟨(hstep n prev.1 prev.2).choose, (hstep n prev.1 prev.2).choose_spec.2⟩)
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (hstep n (seq n).1 (seq n).2).choose_spec.1⟩

/-- Two locally finite doubly-rooted graph classes agreeing up to arbitrarily large radii are
equal. -/
theorem eq_of_forall_agreesUpTo {z₁ z₂ : DoublyLocallyFiniteRootedClass}
    (hall : ∀ R : ℕ, ∃ m ≥ R, z₁.1.AgreesUpTo z₂.1 m) : z₁ = z₂ := by
  refine Subtype.ext ?_
  rcases z₁ with ⟨c₁, hc₁⟩
  rcases z₂ with ⟨c₂, hc₂⟩
  obtain ⟨w₁, rfl⟩ := DoublyRootedClass.exists_rep c₁
  obtain ⟨w₂, rfl⟩ := DoublyRootedClass.exists_rep c₂
  have hlf₁ : w₁.IsLocallyFinite := hc₁
  have hlf₂ : w₂.IsLocallyFinite := hc₂
  rw [DoublyRootedClass.mk_eq_iff]
  obtain ⟨m₀, _, hm₀⟩ := hall 0
  obtain ⟨hd_eq, hk₀⟩ := agreesUpTo_rootDist_eq hm₀
  let k₀ := w₁.rootDist
  have hball : ∀ r : ℕ, GraphAgreesUpTo w₁ w₂ (k₀ + r) := fun r ↦ by
    obtain ⟨m, hm, hzm⟩ := hall (k₀ + r)
    exact agreesUpTo_of_le hzm
      (by rw [DoublyRootedClass.rootDist_mk]; exact Nat.le_add_right k₀ r) hm
  let I (r : ℕ) :=
    {e : PointedIso (w₁.graph.closedBallGraph w₁.root₁ (k₀ + r))
      (w₁.graph.closedBallRoot w₁.root₁ (k₀ + r))
      (w₂.graph.closedBallGraph w₂.root₁ (k₀ + r))
      (w₂.graph.closedBallRoot w₂.root₁ (k₀ + r)) //
      (e ⟨w₁.root₂, (mem_closedBallSet_iff_dist_le w₁.connected w₁.root₁ w₁.root₂ (k₀ + r)).mpr
        (Nat.le_add_right k₀ r)⟩).1 = w₂.root₂}
  have _ : ∀ r, Nonempty (I r) := fun r ↦ by
    obtain ⟨_, _, ⟨e⟩⟩ := hball r
    exact ⟨⟨e.toPointedIso₁, congrArg Subtype.val e.map_root₂⟩⟩
  have _ : ∀ r, Finite (I r) := fun r ↦ by
    have _ := (hlf₁.finite_closedBallSet w₁.root₁ (k₀ + r)).to_subtype
    have _ := (hlf₂.finite_closedBallSet w₂.root₁ (k₀ + r)).to_subtype
    exact Finite.of_injective
      (fun e : I r ↦ (e.1 : w₁.graph.closedBallSet w₁.root₁ (k₀ + r) →
        w₂.graph.closedBallSet w₂.root₁ (k₀ + r)))
      fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h)
  obtain ⟨seq, hseq⟩ := exists_compatible_seq_doubly (X := I) fun r e ↦
    ⟨(nestedClosedBallPointedIso w₁.graph w₁.root₁ (Nat.le_succ (k₀ + r))).symm.trans
      ((e.1.restrictClosedBall (k₀ + r)).trans
        (nestedClosedBallPointedIso w₂.graph w₂.root₁ (Nat.le_succ (k₀ + r)))),
      by
        have hsub : (nestedClosedBallPointedIso w₁.graph w₁.root₁ (Nat.le_succ (k₀ + r))).symm
            ⟨w₁.root₂, (mem_closedBallSet_iff_dist_le w₁.connected w₁.root₁ w₁.root₂ (k₀ + r)).mpr
              (Nat.le_add_right k₀ r)⟩ =
            ⟨⟨w₁.root₂, (mem_closedBallSet_iff_dist_le w₁.connected w₁.root₁ w₁.root₂
              (k₀ + (r + 1))).mpr (Nat.le_add_right k₀ (r + 1))⟩,
              by rw [mem_closedBallSet, edist_closedBallGraph_root]
                 exact (mem_closedBallSet_iff_dist_le w₁.connected w₁.root₁ w₁.root₂ (k₀ + r)).mpr
                   (Nat.le_add_right k₀ r)⟩ :=
          Subtype.ext (Subtype.ext rfl)
        change ((nestedClosedBallPointedIso w₂.graph w₂.root₁ (Nat.le_succ (k₀ + r)))
          ((e.1.restrictClosedBall (k₀ + r))
            ((nestedClosedBallPointedIso w₁.graph w₁.root₁ (Nat.le_succ (k₀ + r))).symm _))).1 = _
        rw [hsub]
        exact e.2⟩
  have hstep_val : ∀ r (u : w₁.graph.closedBallSet w₁.root₁ (k₀ + r)),
      ((seq (r + 1)).1 ⟨u.1, closedBallSet_mono w₁.graph w₁.root₁ (Nat.le_succ _) u.2⟩ :
        w₂.verts) = ((seq r).1 u : w₂.verts) := fun r u ↦
    congrArg (fun f : I r ↦ (f.1 u : w₂.verts)) (hseq r)
  have hcompat : ∀ (m n : ℕ) (hmn : m ≤ n) (u : w₁.graph.closedBallSet w₁.root₁ (k₀ + m)),
      ((seq n).1 ⟨u.1, closedBallSet_mono w₁.graph w₁.root₁ (Nat.add_le_add_left hmn k₀) u.2⟩ :
        w₂.verts) = ((seq m).1 u : w₂.verts) := by
    intro m n hmn u
    induction n with
    | zero => cases Nat.eq_zero_of_le_zero hmn; rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
        exact (hstep_val n ⟨u.1, closedBallSet_mono w₁.graph w₁.root₁
          (Nat.add_le_add_left hmn' k₀) u.2⟩).trans (ih hmn')
  have hcompat_symm : ∀ (m n : ℕ) (hmn : m ≤ n) (y : w₂.graph.closedBallSet w₂.root₁ (k₀ + m)),
      (((seq n).1.symm ⟨y.1, closedBallSet_mono w₂.graph w₂.root₁
        (Nat.add_le_add_left hmn k₀) y.2⟩ : w₁.verts)) = (((seq m).1.symm y : w₁.verts)) := by
    intro m n hmn y
    let x := (seq m).1.symm y
    have hfx : (seq n).1 ⟨x.1, closedBallSet_mono w₁.graph w₁.root₁
        (Nat.add_le_add_left hmn k₀) x.2⟩ =
        ⟨y.1, closedBallSet_mono w₂.graph w₂.root₁ (Nat.add_le_add_left hmn k₀) y.2⟩ :=
      Subtype.ext ((hcompat m n hmn x).trans (congrArg Subtype.val ((seq m).1.apply_symm_apply y)))
    have hinv := congrArg (fun z ↦ (((seq n).1.symm z : w₁.verts))) hfx.symm
    rw [(seq n).1.symm_apply_apply] at hinv; exact hinv
  let F : w₁.verts → w₂.verts := fun u ↦
    ((seq (w₁.graph.dist w₁.root₁ u)).1 ⟨u, closedBallSet_mono w₁.graph w₁.root₁
      (Nat.le_add_left _ k₀)
      (by rw [mem_closedBallSet, (w₁.connected w₁.root₁ u).coe_dist_eq_edist])⟩ :
      w₂.verts)
  let Ginv : w₂.verts → w₁.verts := fun y ↦
    (((seq (w₂.graph.dist w₂.root₁ y)).1.symm ⟨y, closedBallSet_mono w₂.graph w₂.root₁
      (Nat.le_add_left _ k₀)
      (by rw [mem_closedBallSet, (w₂.connected w₂.root₁ y).coe_dist_eq_edist])⟩ :
      w₁.verts))
  have hF_eq : ∀ r u (hu : u ∈ w₁.graph.closedBallSet w₁.root₁ (k₀ + r)),
      F u = ((seq r).1 ⟨u, hu⟩ : w₂.verts) := by
    intro r u hu
    have hle : w₁.graph.dist w₁.root₁ u ≤ k₀ + r := by
      rw [mem_closedBallSet, ← (w₁.connected w₁.root₁ u).coe_dist_eq_edist] at hu
      exact Nat.cast_le.mp hu
    exact (hcompat (w₁.graph.dist w₁.root₁ u) (k₀ + r) hle _).symm.trans
      (hcompat r (k₀ + r) (Nat.le_add_left r k₀) ⟨u, hu⟩)
  have hGinv_eq : ∀ r y (hy : y ∈ w₂.graph.closedBallSet w₂.root₁ (k₀ + r)),
      Ginv y = (((seq r).1.symm ⟨y, hy⟩ : w₁.verts)) := by
    intro r y hy
    have hle : w₂.graph.dist w₂.root₁ y ≤ k₀ + r := by
      rw [mem_closedBallSet, ← (w₂.connected w₂.root₁ y).coe_dist_eq_edist] at hy
      exact Nat.cast_le.mp hy
    exact (hcompat_symm (w₂.graph.dist w₂.root₁ y) (k₀ + r) hle _).symm.trans
      (hcompat_symm r (k₀ + r) (Nat.le_add_left r k₀) ⟨y, hy⟩)
  refine ⟨{ toIso := { toEquiv := ⟨F, Ginv, ?_, ?_⟩, map_rel_iff' := ?_ },
            map_root₁' := ?_, map_root₂' := ?_ }⟩
  · intro u
    let r := max (w₁.graph.dist w₁.root₁ u) (w₂.graph.dist w₂.root₁ (F u))
    have hFu : F u ∈ w₂.graph.closedBallSet w₂.root₁ (k₀ + r) :=
      closedBallSet_mono w₂.graph w₂.root₁ ((le_max_right _ _).trans (Nat.le_add_left _ k₀))
        (by rw [mem_closedBallSet, (w₂.connected w₂.root₁ (F u)).coe_dist_eq_edist])
    have hu : u ∈ w₁.graph.closedBallSet w₁.root₁ (k₀ + r) :=
      closedBallSet_mono w₁.graph w₁.root₁ ((le_max_left _ _).trans (Nat.le_add_left _ k₀))
        (by rw [mem_closedBallSet, (w₁.connected w₁.root₁ u).coe_dist_eq_edist])
    rw [hGinv_eq r (F u) hFu,
      show (⟨F u, hFu⟩ : w₂.graph.closedBallSet w₂.root₁ (k₀ + r)) = (seq r).1 ⟨u, hu⟩ from
        Subtype.ext (hF_eq r u hu),
      (seq r).1.symm_apply_apply]
  · intro y
    let r := max (w₁.graph.dist w₁.root₁ (Ginv y)) (w₂.graph.dist w₂.root₁ y)
    have hGy : Ginv y ∈ w₁.graph.closedBallSet w₁.root₁ (k₀ + r) :=
      closedBallSet_mono w₁.graph w₁.root₁ ((le_max_left _ _).trans (Nat.le_add_left _ k₀))
        (by rw [mem_closedBallSet, (w₁.connected w₁.root₁ (Ginv y)).coe_dist_eq_edist])
    have hy : y ∈ w₂.graph.closedBallSet w₂.root₁ (k₀ + r) :=
      closedBallSet_mono w₂.graph w₂.root₁ ((le_max_right _ _).trans (Nat.le_add_left _ k₀))
        (by rw [mem_closedBallSet, (w₂.connected w₂.root₁ y).coe_dist_eq_edist])
    rw [hF_eq r (Ginv y) hGy,
      show (⟨Ginv y, hGy⟩ : w₁.graph.closedBallSet w₁.root₁ (k₀ + r)) = (seq r).1.symm ⟨y, hy⟩ from
        Subtype.ext (hGinv_eq r y hy),
      (seq r).1.apply_symm_apply]
  · intro u₁ u₂
    let r := max (w₁.graph.dist w₁.root₁ u₁) (w₁.graph.dist w₁.root₁ u₂)
    change w₂.graph.Adj (F u₁) (F u₂) ↔ w₁.graph.Adj u₁ u₂
    rw [hF_eq r u₁ (closedBallSet_mono w₁.graph w₁.root₁
          ((le_max_left _ _).trans (Nat.le_add_left _ k₀))
          (by rw [mem_closedBallSet, (w₁.connected w₁.root₁ u₁).coe_dist_eq_edist])),
        hF_eq r u₂ (closedBallSet_mono w₁.graph w₁.root₁
          ((le_max_right _ _).trans (Nat.le_add_left _ k₀))
          (by rw [mem_closedBallSet, (w₁.connected w₁.root₁ u₂).coe_dist_eq_edist]))]
    exact (seq r).1.map_adj_iff
  · change F w₁.root₁ = w₂.root₁
    rw [hF_eq 0 w₁.root₁ (by simp)]
    exact congrArg Subtype.val (seq 0).1.map_root
  · change F w₁.root₂ = w₂.root₂
    rw [hF_eq 0 w₁.root₂ (by simpa [k₀, DoublyRootedGraph.rootDist] using
      (mem_closedBallSet_iff_dist_le w₁.connected w₁.root₁ w₁.root₂ k₀).mpr le_rfl)]
    exact (seq 0).2

/-- The doubly-rooted local ultrametric distance on `DoublyRootedClass`: `0` if `z₁` and `z₂`
agree on arbitrarily large balls around the primary root, `1` if they do not agree even at
radius `z₁.rootDist`, and `(1 / 2 : ℝ) ^ (R + 1)` where `R` is the largest radius at which
they agree otherwise. -/
noncomputable def doublyLocalDist (z₁ z₂ : DoublyRootedClass) : ℝ := by
  classical
  exact if h : ∀ R : ℕ, ∃ m ≥ R, z₁.AgreesUpTo z₂ m then 0
    else if h0 : z₁.AgreesUpTo z₂ z₁.rootDist then
      (1 / 2 : ℝ) ^ ((z₁.rootDist + Nat.find (not_forall.mp
        (fun hall : ∀ d : ℕ, z₁.AgreesUpTo z₂ (z₁.rootDist + d) ↦
          h fun R ↦ ⟨z₁.rootDist + R, Nat.le_add_left R _, hall R⟩)) - 1) + 1)
    else 1

private lemma one_le_find_doubly_ne {z₁ z₂ : DoublyRootedClass}
    (h0 : z₁.AgreesUpTo z₂ z₁.rootDist)
    [DecidablePred fun d : ℕ ↦ ¬ z₁.AgreesUpTo z₂ (z₁.rootDist + d)]
    (hex : ∃ d : ℕ, ¬ z₁.AgreesUpTo z₂ (z₁.rootDist + d)) : 1 ≤ Nat.find hex := by
  by_contra hlt
  have hf : Nat.find hex = 0 := by omega
  have hspec := Nat.find_spec hex
  rw [hf, Nat.add_zero] at hspec
  exact hspec h0

/-- `doublyLocalDist` is nonnegative. -/
theorem doublyLocalDist_nonneg (z₁ z₂ : DoublyRootedClass) : 0 ≤ doublyLocalDist z₁ z₂ := by
  classical
  unfold doublyLocalDist; split_ifs
  exacts [le_rfl, by positivity, zero_le_one]

/-- `doublyLocalDist` is at most `1`. -/
theorem doublyLocalDist_le_one (z₁ z₂ : DoublyRootedClass) : doublyLocalDist z₁ z₂ ≤ 1 := by
  classical
  unfold doublyLocalDist; split_ifs
  · exact zero_le_one
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact le_rfl

/-- `doublyLocalDist` vanishes on the diagonal. -/
theorem doublyLocalDist_self (z : DoublyRootedClass) : doublyLocalDist z z = 0 := by
  classical
  have hall : ∀ R : ℕ, ∃ m ≥ R, z.AgreesUpTo z m := fun R ↦
    ⟨max R z.rootDist, le_max_left _ _, agreesUpTo_refl_of_rootDist_le (le_max_right _ _)⟩
  simp [doublyLocalDist, hall]

private lemma half_pow_succ_le_iff {a b : ℕ} :
    (1 / 2 : ℝ) ^ (a + 1) ≤ (1 / 2 : ℝ) ^ (b + 1) ↔ b ≤ a := by
  refine ⟨fun h ↦ ?_, fun h ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right h 1)⟩
  by_contra hlt
  have h1 : (2 : ℝ) ^ (a + 1) < (2 : ℝ) ^ (b + 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hstrict : (1 / 2 : ℝ) ^ (b + 1) < (1 / 2 : ℝ) ^ (a + 1) := by
    simpa [one_div] using inv_strictAnti₀ (by positivity) h1
  linarith

/-- Threshold characterization of the doubly-rooted local ultrametric:
`doublyLocalDist z₁ z₂ ≤ (1 / 2) ^ (R + 1)` if and only if `z₁` and `z₂` agree up to some
radius `m ≥ R`. -/
theorem doublyLocalDist_le_half_pow_iff {z₁ z₂ : DoublyRootedClass} {R : ℕ} :
    doublyLocalDist z₁ z₂ ≤ (1 / 2 : ℝ) ^ (R + 1) ↔ ∃ m ≥ R, z₁.AgreesUpTo z₂ m := by
  classical
  unfold doublyLocalDist; split_ifs with hall h0
  · exact ⟨fun _ ↦ hall R, fun _ ↦ by positivity⟩
  · set hex : ∃ d : ℕ, ¬ z₁.AgreesUpTo z₂ (z₁.rootDist + d) := not_forall.mp
      (fun h ↦ hall fun r ↦ ⟨z₁.rootDist + r, Nat.le_add_left r _, h r⟩)
    set d := Nat.find hex
    have hd1 : 1 ≤ d := one_le_find_doubly_ne h0 hex
    rw [half_pow_succ_le_iff]
    refine ⟨fun hR ↦ ?_, fun ⟨m, hmR, hzm⟩ ↦ ?_⟩
    · refine ⟨z₁.rootDist + (d - 1), by omega, ?_⟩
      by_contra hnot
      have hle := Nat.find_min' hex hnot
      omega
    · obtain ⟨_, hkm⟩ := agreesUpTo_rootDist_eq hzm
      have hsub : z₁.AgreesUpTo z₂ (z₁.rootDist + (R - z₁.rootDist)) := by
        rcases le_total R z₁.rootDist with hle | hge
        · rw [Nat.sub_eq_zero_of_le hle, Nat.add_zero]; exact h0
        · rw [Nat.add_sub_cancel' hge]; exact agreesUpTo_of_le hzm hge hmR
      have hlt : R - z₁.rootDist < d := by
        by_contra hge
        have hle' : z₁.rootDist + d ≤ m := by omega
        exact Nat.find_spec hex (agreesUpTo_of_le hzm (Nat.le_add_right _ _) hle')
      omega
  · refine ⟨fun h ↦ ?_, fun ⟨m, _, hzm⟩ ↦ absurd (agreesUpTo_of_le hzm le_rfl
      (agreesUpTo_rootDist_eq hzm).2) h0⟩
    have hlt : (1 / 2 : ℝ) ^ (R + 1) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero R)
    linarith

private lemma doublyLocalDist_lt_one_iff {z₁ z₂ : DoublyRootedClass} :
    doublyLocalDist z₁ z₂ < 1 ↔ ∃ m : ℕ, z₁.AgreesUpTo z₂ m := by
  classical
  unfold doublyLocalDist; split_ifs with hall h0
  · obtain ⟨m, _, hm⟩ := hall 0
    exact ⟨fun _ ↦ ⟨m, hm⟩, fun _ ↦ zero_lt_one⟩
  · refine ⟨fun _ ↦ ⟨z₁.rootDist, h0⟩, fun _ ↦ ?_⟩
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
  · exact ⟨fun h ↦ absurd h (lt_irrefl _),
      fun ⟨m, hm⟩ ↦ absurd (agreesUpTo_of_le hm le_rfl (agreesUpTo_rootDist_eq hm).2) h0⟩

/-- `doublyLocalDist z₁ z₂ = 0` if and only if `z₁` and `z₂` agree up to arbitrarily large
radii around the primary root. -/
theorem doublyLocalDist_eq_zero_iff {z₁ z₂ : DoublyRootedClass} :
    doublyLocalDist z₁ z₂ = 0 ↔ ∀ R : ℕ, ∃ m ≥ R, z₁.AgreesUpTo z₂ m := by
  classical
  unfold doublyLocalDist; split_ifs with hall h0
  · exact ⟨fun _ ↦ hall, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by positivity), fun h ↦ absurd h hall⟩
  · exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd h hall⟩

/-- `doublyLocalDist` is symmetric. -/
theorem doublyLocalDist_comm (z₁ z₂ : DoublyRootedClass) :
    doublyLocalDist z₁ z₂ = doublyLocalDist z₂ z₁ := by
  have hlt1 : doublyLocalDist z₁ z₂ < 1 ↔ doublyLocalDist z₂ z₁ < 1 := by
    rw [doublyLocalDist_lt_one_iff, doublyLocalDist_lt_one_iff]
    exact ⟨fun ⟨m, h⟩ ↦ ⟨m, agreesUpTo_symm h⟩, fun ⟨m, h⟩ ↦ ⟨m, agreesUpTo_symm h⟩⟩
  have h0 : doublyLocalDist z₁ z₂ = 0 ↔ doublyLocalDist z₂ z₁ = 0 := by
    rw [doublyLocalDist_eq_zero_iff, doublyLocalDist_eq_zero_iff]
    exact ⟨fun hall R ↦ let ⟨m, hm, h⟩ := hall R; ⟨m, hm, agreesUpTo_symm h⟩,
      fun hall R ↦ let ⟨m, hm, h⟩ := hall R; ⟨m, hm, agreesUpTo_symm h⟩⟩
  by_cases hz : doublyLocalDist z₁ z₂ = 0
  · rw [hz, (h0.mp hz).symm]
  · by_cases h1 : doublyLocalDist z₁ z₂ < 1
    · classical
      have h1' : doublyLocalDist z₂ z₁ < 1 := hlt1.mp h1
      have hz' : doublyLocalDist z₂ z₁ ≠ 0 := mt h0.mpr hz
      have hall₁ : ¬ ∀ R : ℕ, ∃ m ≥ R, z₁.AgreesUpTo z₂ m := mt doublyLocalDist_eq_zero_iff.mpr hz
      have hall₂ : ¬ ∀ R : ℕ, ∃ m ≥ R, z₂.AgreesUpTo z₁ m := mt doublyLocalDist_eq_zero_iff.mpr hz'
      have h0₁ : z₁.AgreesUpTo z₂ z₁.rootDist := by
        obtain ⟨m, hm⟩ := doublyLocalDist_lt_one_iff.mp h1
        exact agreesUpTo_of_le hm le_rfl (agreesUpTo_rootDist_eq hm).2
      have h0₂ : z₂.AgreesUpTo z₁ z₂.rootDist := by
        obtain ⟨m, hm⟩ := doublyLocalDist_lt_one_iff.mp h1'
        exact agreesUpTo_of_le hm le_rfl (agreesUpTo_rootDist_eq hm).2
      have hv₁ : doublyLocalDist z₁ z₂ =
          (1 / 2 : ℝ) ^ ((z₁.rootDist + Nat.find (not_forall.mp
            (fun hall : ∀ d : ℕ, z₁.AgreesUpTo z₂ (z₁.rootDist + d) ↦
              hall₁ fun R ↦ ⟨z₁.rootDist + R, Nat.le_add_left R _, hall R⟩)) - 1) + 1) := by
        unfold doublyLocalDist; simp only [hall₁, h0₁, ↓reduceDIte]
      have hv₂ : doublyLocalDist z₂ z₁ =
          (1 / 2 : ℝ) ^ ((z₂.rootDist + Nat.find (not_forall.mp
            (fun hall : ∀ d : ℕ, z₂.AgreesUpTo z₁ (z₂.rootDist + d) ↦
              hall₂ fun R ↦ ⟨z₂.rootDist + R, Nat.le_add_left R _, hall R⟩)) - 1) + 1) := by
        unfold doublyLocalDist; simp only [hall₂, h0₂, ↓reduceDIte]
      rw [hv₁, hv₂]
      congr 2
      have heq_rt : z₁.rootDist = z₂.rootDist := (agreesUpTo_rootDist_eq h0₁).1
      set hex₁ := not_forall.mp (fun h ↦ hall₁ fun r ↦ ⟨z₁.rootDist + r, Nat.le_add_left r _, h r⟩)
      set hex₂ := not_forall.mp (fun h ↦ hall₂ fun r ↦ ⟨z₂.rootDist + r, Nat.le_add_left r _, h r⟩)
      have hfind : Nat.find hex₁ = Nat.find hex₂ := by
        apply le_antisymm
        · refine Nat.find_min' hex₁ fun h ↦ ?_
          have h' : z₂.AgreesUpTo z₁ (z₁.rootDist + Nat.find hex₂) := agreesUpTo_symm h
          rw [heq_rt] at h'
          exact Nat.find_spec hex₂ h'
        · refine Nat.find_min' hex₂ fun h ↦ ?_
          have h' : z₁.AgreesUpTo z₂ (z₂.rootDist + Nat.find hex₁) := agreesUpTo_symm h
          rw [← heq_rt] at h'
          exact Nat.find_spec hex₁ h'
      omega
    · have hge1 : 1 ≤ doublyLocalDist z₁ z₂ := not_lt.mp h1
      have hge1' : 1 ≤ doublyLocalDist z₂ z₁ := not_lt.mp (mt hlt1.mpr h1)
      exact (le_antisymm (doublyLocalDist_le_one z₁ z₂) hge1).trans
        (le_antisymm (doublyLocalDist_le_one z₂ z₁) hge1').symm

/-- `doublyLocalDist` satisfies the strong triangle (ultrametric) inequality. -/
theorem doublyLocalDist_ultrametric (z₁ z₂ z₃ : DoublyRootedClass) :
    doublyLocalDist z₁ z₃ ≤ max (doublyLocalDist z₁ z₂) (doublyLocalDist z₂ z₃) := by
  by_cases h1 : max (doublyLocalDist z₁ z₂) (doublyLocalDist z₂ z₃) = 1
  · rw [h1]; exact doublyLocalDist_le_one z₁ z₃
  · have hlt1 : max (doublyLocalDist z₁ z₂) (doublyLocalDist z₂ z₃) < 1 :=
      lt_of_le_of_ne (max_le (doublyLocalDist_le_one z₁ z₂) (doublyLocalDist_le_one z₂ z₃)) h1
    by_cases h0 : max (doublyLocalDist z₁ z₂) (doublyLocalDist z₂ z₃) = 0
    · have h12 : doublyLocalDist z₁ z₂ = 0 :=
        le_antisymm ((le_max_left _ _).trans_eq h0) (doublyLocalDist_nonneg _ _)
      have h23 : doublyLocalDist z₂ z₃ = 0 :=
        le_antisymm ((le_max_right _ _).trans_eq h0) (doublyLocalDist_nonneg _ _)
      rw [h0]
      refine le_of_eq (doublyLocalDist_eq_zero_iff.mpr fun R ↦ ?_)
      obtain ⟨m₁, hm₁, hz₁₂⟩ := (doublyLocalDist_eq_zero_iff.mp h12) R
      obtain ⟨m₂, hm₂, hz₂₃⟩ := (doublyLocalDist_eq_zero_iff.mp h23) m₁
      obtain ⟨hd₁₂, _⟩ := agreesUpTo_rootDist_eq hz₁₂
      exact ⟨m₁, hm₁, agreesUpTo_trans hz₁₂
        (agreesUpTo_of_le hz₂₃ (hd₁₂ ▸ (agreesUpTo_rootDist_eq hz₁₂).2) hm₂)⟩
    · have hpos : 0 < max (doublyLocalDist z₁ z₂) (doublyLocalDist z₂ z₃) :=
        lt_of_le_of_ne (le_max_of_le_left (doublyLocalDist_nonneg _ _)) (Ne.symm h0)
      have h_eq_pow : ∀ a b : DoublyRootedClass,
          0 < doublyLocalDist a b → doublyLocalDist a b < 1 →
            ∃ R : ℕ, doublyLocalDist a b = (1 / 2 : ℝ) ^ (R + 1) := by
        intro a b hpos' hlt1'
        classical
        unfold doublyLocalDist at hpos' hlt1' ⊢
        split_ifs at hpos' hlt1' ⊢ with hall h0'
        · linarith
        · exact ⟨_, rfl⟩
        · linarith
      have hex_max : ∃ R : ℕ,
          max (doublyLocalDist z₁ z₂) (doublyLocalDist z₂ z₃) = (1 / 2 : ℝ) ^ (R + 1) := by
        rcases le_total (doublyLocalDist z₁ z₂) (doublyLocalDist z₂ z₃) with hle | hge
        · rw [max_eq_right hle] at hpos hlt1 ⊢
          exact h_eq_pow z₂ z₃ hpos hlt1
        · rw [max_eq_left hge] at hpos hlt1 ⊢
          exact h_eq_pow z₁ z₂ hpos hlt1
      obtain ⟨R, hR⟩ := hex_max
      rw [hR, doublyLocalDist_le_half_pow_iff]
      have h12 : doublyLocalDist z₁ z₂ ≤ (1 / 2 : ℝ) ^ (R + 1) := hR ▸ le_max_left _ _
      have h23 : doublyLocalDist z₂ z₃ ≤ (1 / 2 : ℝ) ^ (R + 1) := hR ▸ le_max_right _ _
      obtain ⟨m₁, hm₁, hz₁₂⟩ := doublyLocalDist_le_half_pow_iff.mp h12
      obtain ⟨m₂, hm₂, hz₂₃⟩ := doublyLocalDist_le_half_pow_iff.mp h23
      let m := min m₁ m₂
      obtain ⟨hd₁₂, hm₁_rt⟩ := agreesUpTo_rootDist_eq hz₁₂
      have hz₁₂' : z₁.AgreesUpTo z₂ m :=
        agreesUpTo_of_le hz₁₂ (le_min hm₁_rt (hd₁₂ ▸ (agreesUpTo_rootDist_eq hz₂₃).2))
          (min_le_left _ _)
      have hz₂₃' : z₂.AgreesUpTo z₃ m :=
        agreesUpTo_of_le hz₂₃ (le_min (hd₁₂.symm ▸ hm₁_rt) (agreesUpTo_rootDist_eq hz₂₃).2)
          (min_le_right _ _)
      exact ⟨m, le_min hm₁ hm₂, agreesUpTo_trans hz₁₂' hz₂₃'⟩

/-- The doubly-rooted `PseudoMetricSpace` structure on `DoublyRootedClass`. -/
noncomputable instance instPseudoMetricSpaceDoublyRootedClass :
    PseudoMetricSpace DoublyRootedClass where
  dist := doublyLocalDist
  dist_self := doublyLocalDist_self
  dist_comm := doublyLocalDist_comm
  dist_triangle z₁ z₂ z₃ := (doublyLocalDist_ultrametric z₁ z₂ z₃).trans
    (max_le (le_add_of_nonneg_right (doublyLocalDist_nonneg _ _))
      (le_add_of_nonneg_left (doublyLocalDist_nonneg _ _)))

/-- The doubly-rooted `MetricSpace` structure on `DoublyLocallyFiniteRootedClass`. -/
noncomputable instance instMetricSpaceDoublyLocallyFiniteRootedClass :
    MetricSpace DoublyLocallyFiniteRootedClass where
  toPseudoMetricSpace := Subtype.pseudoMetricSpace
  eq_of_dist_eq_zero h :=
    eq_of_forall_agreesUpTo (doublyLocalDist_eq_zero_iff.mp h)

private lemma exists_half_pow_succ_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, (1 / 2 : ℝ) ^ (R + 1) < ε := by
  obtain ⟨N, hN⟩ := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) |>.eventually (gt_mem_nhds hε) |>.exists
  exact ⟨N, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)) hN⟩

/-- `DoublyLocallyFiniteRootedClass` is a complete metric space under `doublyLocalDist`. -/
instance instCompleteSpaceDoublyLocallyFiniteRootedClass :
    CompleteSpace DoublyLocallyFiniteRootedClass := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  classical
  have hN0_ex : ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀, Dist.dist (u m) (u n) < 1 :=
    Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  let N₀ := hN0_ex.choose
  have hN0 := hN0_ex.choose_spec
  let k₀ := (u N₀).1.rootDist
  have hrootDist : ∀ n ≥ N₀, (u n).1.rootDist = k₀ := fun n hn ↦ by
    obtain ⟨m, hm⟩ := doublyLocalDist_lt_one_iff.mp (hN0 n hn N₀ le_rfl)
    exact (agreesUpTo_rootDist_eq hm).1
  have hNr_ex : ∀ r : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      ∀ m ≥ N, ∀ n ≥ N, Dist.dist (u m) (u n) ≤ (1 / 2 : ℝ) ^ (k₀ + r + 1) := fun r ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ (k₀ + r + 1)) (by positivity)
    exact ⟨max N₀ N, le_max_left _ _, fun m hm n hn ↦
      (hN m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)).le⟩
  let N : ℕ → ℕ :=
    Nat.rec (hNr_ex 0).choose (fun r prev ↦ max prev (hNr_ex (r + 1)).choose)
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun r ↦ le_max_left _ _
  have hN_ge : ∀ r : ℕ, N₀ ≤ N r := fun r ↦ by
    induction r with
    | zero => exact (hNr_ex 0).choose_spec.1
    | succ r ih => exact ih.trans (le_max_left _ _)
  have hN_spec : ∀ r m n, N r ≤ m → N r ≤ n →
      Dist.dist (u m) (u n) ≤ (1 / 2 : ℝ) ^ (k₀ + r + 1) := fun r ↦ by
    induction r with
    | zero => exact fun m n hm hn ↦ (hNr_ex 0).choose_spec.2 m hm n hn
    | succ r _ =>
      intro m n hm hn
      exact (hNr_ex (r + 1)).choose_spec.2 m ((le_max_right _ _).trans hm)
        n ((le_max_right _ _).trans hn)
  have hN_agree : ∀ r m n, N r ≤ m → N r ≤ n → (u m).1.AgreesUpTo (u n).1 (k₀ + r) := by
    intro r m n hm hn
    obtain ⟨s, hs, hsmn⟩ := doublyLocalDist_le_half_pow_iff.mp (hN_spec r m n hm hn)
    exact agreesUpTo_of_le hsmn
      (by rw [hrootDist m ((hN_ge r).trans hm)]; exact Nat.le_add_right _ _) hs
  have hfst_cauchy : CauchySeq (fun n ↦ DoublyLocallyFiniteRootedClass.fstRoot (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt ε⁻¹
    have hexp : Real.exp (-(r : ℝ)) < ε := by
      rw [Real.exp_neg]
      have h1 : ε⁻¹ < Real.exp (r : ℝ) := hr.trans (by linarith [Real.add_one_le_exp (r : ℝ)])
      simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos (r : ℝ)) (inv_pos.mpr hε)).mpr h1
    refine ⟨N r, fun m hm n hn ↦ lt_of_le_of_lt ?_ hexp⟩
    refine localDist_le_exp_neg_iff.mpr ?_
    exact RootedCountableClass.ballClass_eq_of_le (Nat.le_add_left r k₀)
      (agreesUpTo_ballClass_eq (hN_agree r m n hm hn))
  obtain ⟨yLim, hyLim⟩ := cauchySeq_tendsto_of_complete hfst_cauchy
  have hyLim_ball : ∀ r : ℕ,
      yLim.1.ballClass (k₀ + r) = (DoublyLocallyFiniteRootedClass.fstRoot (u (N r))).1.ballClass
        (k₀ + r) := by
    intro r
    obtain ⟨M, hM⟩ := LocallyFiniteRootedClass.tendsto_atTop_iff.mp hyLim (k₀ + r)
    let m := max M (N r)
    rw [← hM m (le_max_left _ _)]
    exact agreesUpTo_ballClass_eq (hN_agree r m (N r) (le_max_right _ _) le_rfl)
  obtain ⟨wLim, hwLim⟩ := RootedCountableClass.exists_rep yLim.1
  have hwLim_lf : wLim.IsLocallyFinite :=
    (RootedCountableClass.isLocallyFinite_mk wLim).mp (hwLim ▸ yLim.2)
  let rep : ℕ → DoublyRootedGraph := fun r ↦ (DoublyRootedClass.exists_rep (u (N r)).1).choose
  have hrep_mk : ∀ r : ℕ, DoublyRootedClass.mk (rep r) = (u (N r)).1 :=
    fun r ↦ (DoublyRootedClass.exists_rep (u (N r)).1).choose_spec
  have hrep_rt : ∀ r : ℕ, (rep r).rootDist = k₀ := fun r ↦ by
    rw [← DoublyRootedClass.rootDist_mk, hrep_mk, hrootDist (N r) (hN_ge r)]
  let F : ℕ → Set (wLim.graph.closedBallSet wLim.root k₀) := fun r ↦
    {x : wLim.graph.closedBallSet wLim.root k₀ |
      ∃ e : PointedIso ((rep r).graph.closedBallGraph (rep r).root₁ (k₀ + r))
        ((rep r).graph.closedBallRoot (rep r).root₁ (k₀ + r))
        (wLim.graph.closedBallGraph wLim.root (k₀ + r))
        (wLim.graph.closedBallRoot wLim.root (k₀ + r)),
        (e ⟨(rep r).root₂,
          (mem_closedBallSet_iff_dist_le (rep r).connected (rep r).root₁ (rep r).root₂ (k₀ + r)).mpr
            (by rw [← DoublyRootedGraph.rootDist, hrep_rt r]; exact Nat.le_add_right k₀ r)⟩).1 =
          x.1}
  have hF_ne : ∀ r : ℕ, (F r).Nonempty := fun r ↦ by
    have hball : RootedCountableClass.mk ((rep r).toRooted₁.closedBall (k₀ + r)) =
        RootedCountableClass.mk (wLim.closedBall (k₀ + r)) := by
      rw [← RootedCountableClass.ballClass_mk, ← RootedCountableClass.ballClass_mk, hwLim]
      have hfst : RootedCountableClass.mk (rep r).toRooted₁ =
          (DoublyLocallyFiniteRootedClass.fstRoot (u (N r))).1 := by
        have hmk := hrep_mk r
        have huN : u (N r) = ⟨DoublyRootedClass.mk (rep r), hmk ▸ (u (N r)).2⟩ :=
          Subtype.ext hmk.symm
        rw [huN]; rfl
      rw [hfst, ← hyLim_ball r]
    obtain ⟨e₀⟩ := RootedCountableClass.mk_eq_iff.mp hball
    let e := ((rep r).toRooted₁.closedBallPointedIso (k₀ + r)).symm.trans
      (e₀.trans (wLim.closedBallPointedIso (k₀ + r)))
    let y_ball := e ⟨(rep r).root₂,
      (mem_closedBallSet_iff_dist_le (rep r).connected (rep r).root₁ (rep r).root₂ (k₀ + r)).mpr
        (by rw [← DoublyRootedGraph.rootDist, hrep_rt r]; exact Nat.le_add_right k₀ r)⟩
    have hy_mem : y_ball.1 ∈ wLim.graph.closedBallSet wLim.root k₀ := by
      rw [mem_closedBallSet_iff_dist_le wLim.connected]
      have hd : (wLim.graph.closedBallGraph wLim.root (k₀ + r)).dist
          (wLim.graph.closedBallRoot wLim.root (k₀ + r)) y_ball =
          ((rep r).graph.closedBallGraph (rep r).root₁ (k₀ + r)).dist
            ((rep r).graph.closedBallRoot (rep r).root₁ (k₀ + r))
            ⟨(rep r).root₂,
              (mem_closedBallSet_iff_dist_le (rep r).connected (rep r).root₁ (rep r).root₂
                (k₀ + r)).mpr
                (by rw [← DoublyRootedGraph.rootDist, hrep_rt r]
                    exact Nat.le_add_right k₀ r)⟩ := by
        have hdist := e.toIso.dist_eq
          (u := (rep r).graph.closedBallRoot (rep r).root₁ (k₀ + r))
          (v := ⟨(rep r).root₂,
            (mem_closedBallSet_iff_dist_le (rep r).connected (rep r).root₁ (rep r).root₂
              (k₀ + r)).mpr
              (by rw [← DoublyRootedGraph.rootDist, hrep_rt r]
                  exact Nat.le_add_right k₀ r)⟩)
        have hroot_e : e.toIso ((rep r).graph.closedBallRoot (rep r).root₁ (k₀ + r)) =
            wLim.graph.closedBallRoot wLim.root (k₀ + r) := e.map_root
        change (wLim.ballGraph (k₀ + r)).dist
          (wLim.graph.closedBallRoot wLim.root (k₀ + r))
          (e.toIso ⟨(rep r).root₂,
            (mem_closedBallSet_iff_dist_le (rep r).connected (rep r).root₁ (rep r).root₂
              (k₀ + r)).mpr
              (by rw [← DoublyRootedGraph.rootDist, hrep_rt r]
                  exact Nat.le_add_right k₀ r)⟩) = _
        rw [← hroot_e]
        exact hdist
      rw [← show (wLim.graph.closedBallGraph wLim.root (k₀ + r)).dist
          (wLim.graph.closedBallRoot wLim.root (k₀ + r)) y_ball =
          wLim.graph.dist wLim.root y_ball.1 by
        simp [SimpleGraph.dist, edist_closedBallGraph_root], hd]
      have hrt_eq : ((rep r).graph.closedBallGraph (rep r).root₁ (k₀ + r)).dist
          ((rep r).graph.closedBallRoot (rep r).root₁ (k₀ + r))
          ⟨(rep r).root₂,
            (mem_closedBallSet_iff_dist_le (rep r).connected (rep r).root₁ (rep r).root₂
              (k₀ + r)).mpr
              (by rw [← DoublyRootedGraph.rootDist, hrep_rt r]
                  exact Nat.le_add_right k₀ r)⟩ = (rep r).rootDist := by
        simp [SimpleGraph.dist, edist_closedBallGraph_root, DoublyRootedGraph.rootDist]
      rw [hrt_eq, hrep_rt r]
    exact ⟨⟨y_ball.1, hy_mem⟩, e, rfl⟩
  have hF_anti : ∀ r : ℕ, F (r + 1) ⊆ F r := by
    intro r x ⟨e₁, hx₁⟩
    have hag : GraphAgreesUpTo (rep r) (rep (r + 1)) (k₀ + r) := by
      rw [← DoublyRootedClass.agreesUpTo_mk_iff, hrep_mk r, hrep_mk (r + 1)]
      exact hN_agree r (N r) (N (r + 1)) le_rfl (hN_mono (Nat.le_succ r))
    obtain ⟨_, _, ⟨e_ag⟩⟩ := hag
    let e_res :=
      (nestedClosedBallPointedIso (rep (r + 1)).graph (rep (r + 1)).root₁
        (Nat.le_succ (k₀ + r))).symm.trans
      ((e₁.restrictClosedBall (k₀ + r)).trans
        (nestedClosedBallPointedIso wLim.graph wLim.root (Nat.le_succ (k₀ + r))))
    refine ⟨e_ag.toPointedIso₁.trans e_res, ?_⟩
    have hstep1 : e_ag.toPointedIso₁ ⟨(rep r).root₂,
        (mem_closedBallSet_iff_dist_le (rep r).connected (rep r).root₁ (rep r).root₂ (k₀ + r)).mpr
          (by rw [← DoublyRootedGraph.rootDist, hrep_rt r]; exact Nat.le_add_right k₀ r)⟩ =
        ⟨(rep (r + 1)).root₂,
          (mem_closedBallSet_iff_dist_le (rep (r + 1)).connected (rep (r + 1)).root₁
            (rep (r + 1)).root₂ (k₀ + r)).mpr
            (by rw [← DoublyRootedGraph.rootDist, hrep_rt (r + 1)]
                exact Nat.le_add_right k₀ r)⟩ :=
      Subtype.ext (congrArg Subtype.val e_ag.map_root₂)
    have hstep2 : (nestedClosedBallPointedIso (rep (r + 1)).graph (rep (r + 1)).root₁
        (Nat.le_succ (k₀ + r))).symm
        ⟨(rep (r + 1)).root₂,
          (mem_closedBallSet_iff_dist_le (rep (r + 1)).connected (rep (r + 1)).root₁
            (rep (r + 1)).root₂ (k₀ + r)).mpr
            (by rw [← DoublyRootedGraph.rootDist, hrep_rt (r + 1)]
                exact Nat.le_add_right k₀ r)⟩ =
        ⟨⟨(rep (r + 1)).root₂,
          (mem_closedBallSet_iff_dist_le (rep (r + 1)).connected (rep (r + 1)).root₁
            (rep (r + 1)).root₂ (k₀ + (r + 1))).mpr
            (by rw [← DoublyRootedGraph.rootDist, hrep_rt (r + 1)]
                exact Nat.le_add_right k₀ (r + 1))⟩,
          by rw [mem_closedBallSet, edist_closedBallGraph_root]
             exact (mem_closedBallSet_iff_dist_le (rep (r + 1)).connected (rep (r + 1)).root₁
               (rep (r + 1)).root₂ (k₀ + r)).mpr
               (by rw [← DoublyRootedGraph.rootDist, hrep_rt (r + 1)]
                   exact Nat.le_add_right k₀ r)⟩ :=
      Subtype.ext (Subtype.ext rfl)
    change (e_res (e_ag.toPointedIso₁ _)).1 = x.1
    rw [hstep1]
    change ((nestedClosedBallPointedIso wLim.graph wLim.root (Nat.le_succ (k₀ + r)))
      ((e₁.restrictClosedBall (k₀ + r))
        ((nestedClosedBallPointedIso (rep (r + 1)).graph (rep (r + 1)).root₁
          (Nat.le_succ (k₀ + r))).symm _))).1 = x.1
    rw [hstep2]
    exact hx₁
  have _ : Finite (wLim.graph.closedBallSet wLim.root k₀) :=
    (hwLim_lf.finite_closedBallSet wLim.root k₀).to_subtype
  obtain ⟨xLim, hxLim_inf⟩ := Finite.exists_infinite_fiber (fun r : ℕ ↦ (hF_ne r).choose)
  have hxLim_mem : ∀ r : ℕ, xLim ∈ F r := by
    intro r
    obtain ⟨s, hs_eq, hrs⟩ := (Set.infinite_coe_iff.mp hxLim_inf).exists_gt r
    have hmem_s : xLim ∈ F s := hs_eq ▸ (hF_ne s).choose_spec
    exact antitone_nat_of_succ_le hF_anti (le_of_lt hrs) hmem_s
  let w_lim : DoublyRootedGraph :=
    { toCountableGraph := wLim.toCountableGraph, root₁ := wLim.root, root₂ := xLim.1 }
  have hw_lim_lf : (DoublyRootedClass.mk w_lim).IsLocallyFinite := hwLim_lf
  let zLim : DoublyLocallyFiniteRootedClass := ⟨DoublyRootedClass.mk w_lim, hw_lim_lf⟩
  refine ⟨zLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_half_pow_succ_lt hε
  refine ⟨N r, fun n hn ↦ lt_of_le_of_lt ?_ hr⟩
  change doublyLocalDist (u n).1 zLim.1 ≤ (1 / 2 : ℝ) ^ (r + 1)
  refine le_trans ?_
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : r + 1 ≤ k₀ + r + 1))
  rw [doublyLocalDist_le_half_pow_iff]
  refine ⟨k₀ + r, le_rfl, ?_⟩
  obtain ⟨e_r, he_r⟩ := hxLim_mem r
  have hrep_lim : (u (N r)).1.AgreesUpTo zLim.1 (k₀ + r) := by
    rw [← hrep_mk r, DoublyRootedClass.agreesUpTo_mk_iff]
    have hrt_rep : (rep r).root₂ ∈ (rep r).graph.closedBallSet (rep r).root₁ (k₀ + r) :=
      (mem_closedBallSet_iff_dist_le (rep r).connected (rep r).root₁ (rep r).root₂ (k₀ + r)).mpr
        (by rw [← DoublyRootedGraph.rootDist, hrep_rt r]; exact Nat.le_add_right k₀ r)
    have hrt_lim : w_lim.root₂ ∈ w_lim.graph.closedBallSet w_lim.root₁ (k₀ + r) :=
      (mem_closedBallSet_iff_dist_le w_lim.connected w_lim.root₁ w_lim.root₂ (k₀ + r)).mpr
        (((mem_closedBallSet_iff_dist_le wLim.connected wLim.root xLim.1 k₀).mp xLim.2).trans
          (Nat.le_add_right k₀ r))
    exact ⟨hrt_rep, hrt_lim,
      ⟨{ toIso := e_r.toIso, map_root₁' := e_r.map_root, map_root₂' := Subtype.ext he_r }⟩⟩
  obtain ⟨_, hrt_nr⟩ := agreesUpTo_rootDist_eq hrep_lim
  exact agreesUpTo_trans (hN_agree r n (N r) hn le_rfl)
    (agreesUpTo_of_le hrep_lim hrt_nr le_rfl)

end DoublyRootedMetric

end SimpleGraph

