module

public import PaperLib.Combinatorics.SimpleGraph.ReflHomotopy.Basic

/-!
# Spider Moves on Reflexive Graph Homomorphisms

This module develops single-vertex spider moves `IsSpiderMoveAt`, the constructive single-point
update `spiderMoveUpdate`, the existential spider-move relations `IsSpiderMove` and
`IsSpiderMoveOff`, soundness of finite spider-move sequences for relative strong homotopy, and
the finite Chih–Scull–Staecker Spider-Move Theorem characterizing `ReflHomotopicOn` and
`ReflHomotopic` via `Relation.ReflTransGen`.

## Main declarations

- **Single-vertex spider moves & updates**: `PaperLib.SimpleGraph.IsSpiderMoveAt`,
  `PaperLib.SimpleGraph.isSpiderMoveAt_def`, `PaperLib.SimpleGraph.isSpiderMoveAt_iff`,
  `PaperLib.SimpleGraph.IsSpiderMoveAt.eq_of_ne`,
  `PaperLib.SimpleGraph.IsSpiderMoveAt.adjOrEq_self`,
  `PaperLib.SimpleGraph.IsSpiderMoveAt.adjOrEq_of_adjOrEq`,
  `PaperLib.SimpleGraph.IsSpiderMoveAt.symm`, `PaperLib.SimpleGraph.IsSpiderMoveAt.oneStep`,
  `PaperLib.SimpleGraph.IsSpiderMoveAt.reflHomotopicOn`,
  `PaperLib.SimpleGraph.IsSpiderMoveAt.reflHomotopic`,
  `PaperLib.SimpleGraph.IsSpiderMoveAt.isSpiderMove`, `PaperLib.SimpleGraph.spiderMoveUpdate`,
  `PaperLib.SimpleGraph.spiderMoveUpdate_def`,
  `PaperLib.SimpleGraph.spiderMoveUpdate_apply_self`,
  `PaperLib.SimpleGraph.spiderMoveUpdate_apply_ne`,
  `PaperLib.SimpleGraph.isSpiderMoveAt_spiderMoveUpdate`,
  `PaperLib.SimpleGraph.reflHomotopicOn_spiderMoveUpdate`,
  `PaperLib.SimpleGraph.reflHomotopic_spiderMoveUpdate`.
- **Existential spider moves & soundness**: `PaperLib.SimpleGraph.IsSpiderMove`,
  `PaperLib.SimpleGraph.isSpiderMove_def`, `PaperLib.SimpleGraph.isSpiderMove_iff`,
  `PaperLib.SimpleGraph.IsSpiderMove.symm`, `PaperLib.SimpleGraph.IsSpiderMove.reflHomotopic`,
  `PaperLib.SimpleGraph.IsSpiderMoveOff`, `PaperLib.SimpleGraph.isSpiderMoveOff_def`,
  `PaperLib.SimpleGraph.isSpiderMoveOff_iff`, `PaperLib.SimpleGraph.IsSpiderMoveOff.symm`,
  `PaperLib.SimpleGraph.IsSpiderMoveOff.mono`,
  `PaperLib.SimpleGraph.IsSpiderMoveOff.isSpiderMove`,
  `PaperLib.SimpleGraph.IsSpiderMoveOff.reflHomotopicOn`,
  `PaperLib.SimpleGraph.ReflTransGen.isSpiderMoveOff_reflHomotopicOn`,
  `PaperLib.SimpleGraph.ReflTransGen.isSpiderMove_reflHomotopic`.
- **Chih–Scull–Staecker Spider-Move Theorem & induction**:
  `PaperLib.SimpleGraph.spiderMoveOff_iff_reflHomotopicOn`,
  `PaperLib.SimpleGraph.spiderMove_iff_reflHomotopic`,
  `PaperLib.SimpleGraph.ReflHomotopicOn.spider_induction`,
  `PaperLib.SimpleGraph.ReflHomotopic.spider_induction`.

## References

- T. Chih and L. Scull, *A homotopy category for graphs*, J. Algebraic Combin. (2020)
  (DOI: 10.1007/s10801-020-00960-5).
- A. Dochtermann, *Hom complexes and homotopy theory in the category of graphs*,
  European J. Combin. 30 (2009), 490–509 (online 2008; DOI: 10.1016/j.ejc.2008.04.009).
- E. Babson, H. Barcelo, M. de Longueville, and R. Laubenbacher, *Homotopy theory of graphs*,
  J. Algebraic Combin. 24 (2006), 31–44 (DOI: 10.1007/s10801-006-9100-0).
- D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2007
  (DOI: 10.1007/978-3-540-71962-5).
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Single-Vertex Spider Moves and Constructive Pointwise Updates -/

section SpiderMoveAt

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two reflexive homomorphisms `f, g : G →ᵣ H` differ by a spider move at `a : V` when they
agree away from `a`, `H.AdjOrEq (f a) (g a)`, and `H.AdjOrEq (g a) (f x)` for every `x`
reflexively adjacent to `a` in `G`. -/
def IsSpiderMoveAt (a : V) (f g : G →ᵣ H) : Prop :=
  (∀ x ≠ a, f x = g x) ∧ H.AdjOrEq (f a) (g a) ∧ ∀ x, G.AdjOrEq a x → H.AdjOrEq (g a) (f x)

lemma isSpiderMoveAt_def (a : V) (f g : G →ᵣ H) :
    IsSpiderMoveAt a f g =
      ((∀ x ≠ a, f x = g x) ∧ H.AdjOrEq (f a) (g a) ∧
        ∀ x, G.AdjOrEq a x → H.AdjOrEq (g a) (f x)) := by rfl

@[grind =] lemma isSpiderMoveAt_iff {a : V} {f g : G →ᵣ H} :
    IsSpiderMoveAt a f g ↔
      (∀ x ≠ a, f x = g x) ∧ H.AdjOrEq (f a) (g a) ∧
        ∀ x, G.AdjOrEq a x → H.AdjOrEq (g a) (f x) := Iff.rfl

/-- Reflexive homomorphisms related by a spider move at `a` agree at all vertices `x ≠ a`. -/
theorem IsSpiderMoveAt.eq_of_ne {a : V} {f g : G →ᵣ H} (h : IsSpiderMoveAt a f g)
    {x : V} (hx : x ≠ a) : f x = g x := h.1 x hx

/-- A spider move at `a` moves `f a` to a reflexively adjacent vertex `g a` in `H`. -/
theorem IsSpiderMoveAt.adjOrEq_self {a : V} {f g : G →ᵣ H} (h : IsSpiderMoveAt a f g) :
    H.AdjOrEq (f a) (g a) := h.2.1

/-- Under a spider move from `f` to `g` at `a`, `g a` is reflexively adjacent in `H` to `f x`
for every `x` reflexively adjacent to `a` in `G`. -/
theorem IsSpiderMoveAt.adjOrEq_of_adjOrEq {a : V} {f g : G →ᵣ H} (h : IsSpiderMoveAt a f g)
    {x : V} (hx : G.AdjOrEq a x) : H.AdjOrEq (g a) (f x) := h.2.2 x hx

/-- Symmetry of `PaperLib.SimpleGraph.IsSpiderMoveAt`: if `g` is a spider move from `f` at `a`,
then `f` is a spider move from `g` at `a`. -/
theorem IsSpiderMoveAt.symm {a : V} {f g : G →ᵣ H} (h : IsSpiderMoveAt a f g) :
    IsSpiderMoveAt a g f := by
  refine ⟨fun x hx ↦ (h.eq_of_ne hx).symm, H.adjOrEq_symm h.adjOrEq_self, fun x hx ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa; exact h.adjOrEq_self
  · rw [← h.eq_of_ne hxa]; exact f.map_adjOrEq hx

/-- Any spider move `IsSpiderMoveAt a f g` satisfies the one-step homotopy condition
`G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')`. -/
theorem IsSpiderMoveAt.oneStep {a : V} {f g : G →ᵣ H} (h : IsSpiderMoveAt a f g)
    (x x' : V) (hxx' : G.AdjOrEq x x') : H.AdjOrEq (f x) (g x') := by
  by_cases hx' : x' = a
  · subst hx'; exact H.adjOrEq_symm (h.adjOrEq_of_adjOrEq (G.adjOrEq_symm hxx'))
  · rw [← h.eq_of_ne hx']; exact f.map_adjOrEq hxx'

/-- A spider move at `a ∉ A` induces a strong homotopy relative to `A`. -/
theorem IsSpiderMoveAt.reflHomotopicOn {A : Set V} {a : V} {f g : G →ᵣ H}
    (h : IsSpiderMoveAt a f g) (ha : a ∉ A) : ReflHomotopicOn A f g :=
  reflHomotopicOn_of_oneStep (fun _ hx ↦ h.eq_of_ne fun hxa ↦ ha (hxa ▸ hx)) h.oneStep

/-- Any single-vertex spider move induces an unconstrained strong homotopy. -/
theorem IsSpiderMoveAt.reflHomotopic {a : V} {f g : G →ᵣ H} (h : IsSpiderMoveAt a f g) :
    ReflHomotopic f g := by
  rw [reflHomotopic_def]
  exact h.reflHomotopicOn (Set.notMem_empty a)

/-- Constructive single-vertex spider-move update of `f : G →ᵣ H`, sending `a ↦ b'` and fixing
all `x ≠ a`, whenever `H.AdjOrEq (f a) b'` and `H.AdjOrEq b' (f x)` for all `G.AdjOrEq a x`. -/
noncomputable def spiderMoveUpdate (f : G →ᵣ H) (a : V) (b' : W)
    (hb : H.AdjOrEq (f a) b') (hadj : ∀ x, G.AdjOrEq a x → H.AdjOrEq b' (f x)) : G →ᵣ H := by
  classical
  exact
    { toFun := fun x ↦ if x = a then b' else f x
      map_rel' := fun {x y} hxy ↦ by
        by_cases hx : x = a <;> by_cases hy : y = a
        · subst hx hy; simp only [↓reduceIte]; exact H.adjOrEq_refl b'
        · subst hx; simp only [↓reduceIte, hy]; exact hadj y hxy
        · subst hy; simp only [hx, ↓reduceIte]
          exact H.adjOrEq_symm (hadj x (G.adjOrEq_symm hxy))
        · simp only [hx, ↓reduceIte, hy]; exact f.map_adjOrEq hxy }

lemma spiderMoveUpdate_def (f : G →ᵣ H) (a : V) (b' : W)
    (hb : H.AdjOrEq (f a) b') (hadj : ∀ x, G.AdjOrEq a x → H.AdjOrEq b' (f x)) :
    (spiderMoveUpdate f a b' hb hadj : V → W) = by
      classical exact fun x ↦ if x = a then b' else f x := by rfl

@[simp, grind =] lemma spiderMoveUpdate_apply_self (f : G →ᵣ H) (a : V) (b' : W)
    (hb : H.AdjOrEq (f a) b') (hadj : ∀ x, G.AdjOrEq a x → H.AdjOrEq b' (f x)) :
    spiderMoveUpdate f a b' hb hadj a = b' := by
  classical exact ite_eq_left rfl

@[simp, grind =] lemma spiderMoveUpdate_apply_ne (f : G →ᵣ H) (a : V) (b' : W)
    (hb : H.AdjOrEq (f a) b') (hadj : ∀ x, G.AdjOrEq a x → H.AdjOrEq b' (f x))
    {x : V} (hx : x ≠ a) : spiderMoveUpdate f a b' hb hadj x = f x := by
  classical exact ite_eq_right hx

/-- The single-point update `spiderMoveUpdate f a b' hb hadj` is obtained from `f` by a spider
move at `a`. -/
theorem isSpiderMoveAt_spiderMoveUpdate (f : G →ᵣ H) (a : V) (b' : W)
    (hb : H.AdjOrEq (f a) b') (hadj : ∀ x, G.AdjOrEq a x → H.AdjOrEq b' (f x)) :
    IsSpiderMoveAt a f (spiderMoveUpdate f a b' hb hadj) :=
  ⟨fun x hx ↦ (spiderMoveUpdate_apply_ne f a b' hb hadj hx).symm,
    by simpa using hb, fun x hx ↦ by simpa using hadj x hx⟩

/-- Updating `f` at a vertex `a ∉ A` via `spiderMoveUpdate` yields a strong homotopy relative to
`A`. -/
theorem reflHomotopicOn_spiderMoveUpdate {A : Set V} (f : G →ᵣ H) (a : V) (b' : W)
    (hb : H.AdjOrEq (f a) b') (hadj : ∀ x, G.AdjOrEq a x → H.AdjOrEq b' (f x))
    (ha : a ∉ A) : ReflHomotopicOn A f (spiderMoveUpdate f a b' hb hadj) :=
  (isSpiderMoveAt_spiderMoveUpdate f a b' hb hadj).reflHomotopicOn ha

/-- Updating `f` at any vertex via `spiderMoveUpdate` yields an unconstrained strong homotopy. -/
theorem reflHomotopic_spiderMoveUpdate (f : G →ᵣ H) (a : V) (b' : W)
    (hb : H.AdjOrEq (f a) b') (hadj : ∀ x, G.AdjOrEq a x → H.AdjOrEq b' (f x)) :
    ReflHomotopic f (spiderMoveUpdate f a b' hb hadj) :=
  (isSpiderMoveAt_spiderMoveUpdate f a b' hb hadj).reflHomotopic

end SpiderMoveAt

/-! ### 2. Existential Spider-Move Relations and Soundness -/

section SpiderMoveRelation

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two reflexive homomorphisms `f, g : G →ᵣ H` are related by a spider move (`IsSpiderMove f g`)
if there exists a vertex `a : V` such that `IsSpiderMoveAt a f g`. -/
def IsSpiderMove (f g : G →ᵣ H) : Prop := ∃ a, IsSpiderMoveAt a f g

lemma isSpiderMove_def (f g : G →ᵣ H) : IsSpiderMove f g = ∃ a, IsSpiderMoveAt a f g := by rfl

@[grind =] lemma isSpiderMove_iff {f g : G →ᵣ H} :
    IsSpiderMove f g ↔ ∃ a, IsSpiderMoveAt a f g := Iff.rfl

/-- Any single-vertex spider move induces an unconstrained existential spider move. -/
theorem IsSpiderMoveAt.isSpiderMove {a : V} {f g : G →ᵣ H} (h : IsSpiderMoveAt a f g) :
    IsSpiderMove f g := ⟨a, h⟩

/-- Symmetry of `PaperLib.SimpleGraph.IsSpiderMove`. -/
theorem IsSpiderMove.symm {f g : G →ᵣ H} (h : IsSpiderMove f g) : IsSpiderMove g f :=
  let ⟨a, ha⟩ := h; ⟨a, ha.symm⟩

/-- A single spider move induces a strong homotopy. -/
theorem IsSpiderMove.reflHomotopic {f g : G →ᵣ H} (h : IsSpiderMove f g) : ReflHomotopic f g :=
  let ⟨_, ha⟩ := h; ha.reflHomotopic

/-- Two reflexive homomorphisms `f, g : G →ᵣ H` are related by a spider move off `A : Set V`
(`IsSpiderMoveOff A f g`) if there exists `a ∉ A` with `IsSpiderMoveAt a f g`. -/
def IsSpiderMoveOff (A : Set V) (f g : G →ᵣ H) : Prop := ∃ a ∉ A, IsSpiderMoveAt a f g

lemma isSpiderMoveOff_def (A : Set V) (f g : G →ᵣ H) :
    IsSpiderMoveOff A f g = ∃ a ∉ A, IsSpiderMoveAt a f g := by rfl

@[grind =] lemma isSpiderMoveOff_iff {A : Set V} {f g : G →ᵣ H} :
    IsSpiderMoveOff A f g ↔ ∃ a ∉ A, IsSpiderMoveAt a f g := Iff.rfl

/-- Symmetry of `PaperLib.SimpleGraph.IsSpiderMoveOff`. -/
theorem IsSpiderMoveOff.symm {A : Set V} {f g : G →ᵣ H} (h : IsSpiderMoveOff A f g) :
    IsSpiderMoveOff A g f :=
  let ⟨a, ha, hmove⟩ := h; ⟨a, ha, hmove.symm⟩

/-- Monotonicity of `IsSpiderMoveOff` under shrinking the fixed vertex subset `B ⊆ A`. -/
theorem IsSpiderMoveOff.mono {A B : Set V} {f g : G →ᵣ H} (hAB : B ⊆ A)
    (h : IsSpiderMoveOff A f g) : IsSpiderMoveOff B f g :=
  let ⟨a, ha, hmove⟩ := h; ⟨a, fun hb ↦ ha (hAB hb), hmove⟩

/-- Dropping the fixed set turns `IsSpiderMoveOff A f g` into `IsSpiderMove f g`. -/
theorem IsSpiderMoveOff.isSpiderMove {A : Set V} {f g : G →ᵣ H} (h : IsSpiderMoveOff A f g) :
    IsSpiderMove f g :=
  let ⟨a, _, hmove⟩ := h; ⟨a, hmove⟩

/-- A spider move at a vertex outside `A` yields a strong homotopy relative to `A`. -/
theorem IsSpiderMoveOff.reflHomotopicOn {A : Set V} {f g : G →ᵣ H} (h : IsSpiderMoveOff A f g) :
    ReflHomotopicOn A f g :=
  let ⟨_, ha, hmove⟩ := h; hmove.reflHomotopicOn ha

/-- Any finite sequence of spider moves outside `A` yields a strong homotopy relative to `A`. -/
theorem ReflTransGen.isSpiderMoveOff_reflHomotopicOn {A : Set V} {f g : G →ᵣ H}
    (h : Relation.ReflTransGen (IsSpiderMoveOff A) f g) : ReflHomotopicOn A f g := by
  induction h with
  | refl => exact ReflHomotopicOn.refl A f
  | tail _ hstep ih => exact ih.trans hstep.reflHomotopicOn

/-- Any finite sequence of unconstrained spider moves yields a strong homotopy. -/
theorem ReflTransGen.isSpiderMove_reflHomotopic {f g : G →ᵣ H}
    (h : Relation.ReflTransGen IsSpiderMove f g) : ReflHomotopic f g := by
  induction h with
  | refl => exact ReflHomotopic.refl f
  | tail _ hstep ih => exact ih.trans hstep.reflHomotopic

end SpiderMoveRelation

/-! ### 3. Chih–Scull–Staecker Spider-Move Theorem and Induction Principles -/

section SpiderMoveTheorem

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def sliceAt {k : ℕ} (F : G ⊠ pathGraph (k + 1) →ᵣ H) (t : Fin (k + 1)) : G →ᵣ H where
  toFun x := F (x, t)
  map_rel' h :=
    F.map_adjOrEq (strongProd_adjOrEq_iff.mpr ⟨h, (pathGraph (k + 1)).adjOrEq_refl t⟩)

private def updateSubset [DecidableEq V] (S : Finset V) (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) : G →ᵣ H where
  toFun x := if x ∈ S then g x else f x
  map_rel' {x x'} hxx' := by
    by_cases hx : x ∈ S <;> by_cases hx' : x' ∈ S
    · simp only [hx, ↓reduceIte, hx']; exact g.map_adjOrEq hxx'
    · simp only [hx, ↓reduceIte, hx']
      exact H.adjOrEq_symm (hfg x' x (G.adjOrEq_symm hxx'))
    · simp only [hx, ↓reduceIte, hx']; exact hfg x x' hxx'
    · simp only [hx, ↓reduceIte, hx']; exact f.map_adjOrEq hxx'

private lemma updateSubset_apply [DecidableEq V] (S : Finset V) (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) (x : V) :
    updateSubset S f g hfg x = if x ∈ S then g x else f x := rfl

private lemma updateSubset_apply_mem [DecidableEq V] {S : Finset V} (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) {x : V} (hx : x ∈ S) :
    updateSubset S f g hfg x = g x := by
  rw [updateSubset_apply, ite_eq_left hx]

private lemma updateSubset_apply_notMem [DecidableEq V] {S : Finset V} (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) {x : V} (hx : x ∉ S) :
    updateSubset S f g hfg x = f x := by
  rw [updateSubset_apply, ite_eq_right hx]

private lemma isSpiderMoveAt_updateSubset_insert [DecidableEq V] {S : Finset V} {a : V}
    (ha : a ∉ S) (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) :
    IsSpiderMoveAt a (updateSubset S f g hfg) (updateSubset (insert a S) f g hfg) := by
  refine ⟨fun x hx ↦ ?_, ?_, fun x hax ↦ ?_⟩
  · by_cases hxS : x ∈ S
    · rw [updateSubset_apply_mem _ _ _ hxS,
        updateSubset_apply_mem _ _ _ (Finset.mem_insert_of_mem hxS)]
    · rw [updateSubset_apply_notMem _ _ _ hxS,
        updateSubset_apply_notMem _ _ _ (by simp [hx, hxS])]
  · rw [updateSubset_apply_notMem _ _ _ ha,
      updateSubset_apply_mem _ _ _ (Finset.mem_insert_self a S)]
    exact hfg a a (G.adjOrEq_refl a)
  · rw [updateSubset_apply_mem _ _ _ (Finset.mem_insert_self a S)]
    by_cases hxS : x ∈ S
    · rw [updateSubset_apply_mem _ _ _ hxS]; exact g.map_adjOrEq hax
    · rw [updateSubset_apply_notMem _ _ _ hxS]
      exact H.adjOrEq_symm (hfg x a (G.adjOrEq_symm hax))

private lemma reflTransGen_isSpiderMoveOff_updateSubset [DecidableEq V] {A : Set V}
    (S : Finset V) (hS : ∀ a ∈ S, a ∉ A) (f g : G →ᵣ H)
    (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) :
    Relation.ReflTransGen (IsSpiderMoveOff A) f (updateSubset S f g hfg) := by
  induction S using Finset.induction with
  | empty =>
    have heq : updateSubset ∅ f g hfg = f := ReflHom.ext fun x ↦
      updateSubset_apply_notMem f g hfg (Finset.notMem_empty x)
    rw [heq]
  | insert a S ha ih =>
    have haA : a ∉ A := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ x ∈ S, x ∉ A := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    exact (ih hS').tail ⟨a, haA, isSpiderMoveAt_updateSubset_insert ha f g hfg⟩

private lemma reflTransGen_isSpiderMoveOff_of_oneStep [Finite V] {A : Set V} {f g : G →ᵣ H}
    (hA : ∀ a ∈ A, f a = g a) (hfg : ∀ x x', G.AdjOrEq x x' → H.AdjOrEq (f x) (g x')) :
    Relation.ReflTransGen (IsSpiderMoveOff A) f g := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let U : Finset V := Finset.univ.filter (· ∉ A)
  have hU : ∀ a ∈ U, a ∉ A := fun a ha ↦ (Finset.mem_filter.mp ha).2
  have heq : updateSubset U f g hfg = g := ReflHom.ext fun x ↦ by
    by_cases hx : x ∈ U
    · exact updateSubset_apply_mem f g hfg hx
    · have hxA : x ∈ A := by
        by_contra hnot; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnot⟩)
      exact (updateSubset_apply_notMem f g hfg hx).trans (hA x hxA)
  simpa [heq] using reflTransGen_isSpiderMoveOff_updateSubset U hU f g hfg

private lemma reflTransGen_isSpiderMoveOff_sliceAt [Finite V] {A : Set V} {f g : G →ᵣ H}
    {k : ℕ} {F : G ⊠ pathGraph (k + 1) →ᵣ H} (hF : IsReflHomotopyOn A f g k F) :
    ∀ m (hm : m ≤ k),
      Relation.ReflTransGen (IsSpiderMoveOff A) (sliceAt F 0)
        (sliceAt F ⟨m, Nat.lt_succ_of_le hm⟩) := by
  intro m hm
  induction m with
  | zero => exact Relation.ReflTransGen.refl
  | succ m ih =>
    refine (ih (Nat.le_of_succ_le hm)).trans ?_
    refine reflTransGen_isSpiderMoveOff_of_oneStep (fun a ha ↦ ?_) (fun x x' hxx' ↦ ?_)
    · change F (a, _) = F (a, _)
      rw [hF.map_mem ha, hF.map_mem ha]
    · change H.AdjOrEq (F (x, _)) (F (x', _))
      exact F.map_adjOrEq (strongProd_adjOrEq_iff.mpr
        ⟨hxx', Or.inl (pathGraph_adj.mpr (Or.inl rfl))⟩)

/-- **Chih–Scull–Staecker Spider-Move Theorem (relative form)**: on a finite domain graph `G`,
two reflexive homomorphisms `f, g : G →ᵣ H` are strongly homotopic relative to `A : Set V` if
and only if `g` can be reached from `f` by a finite sequence of spider moves outside `A`. -/
theorem spiderMoveOff_iff_reflHomotopicOn [Finite V] {A : Set V} {f g : G →ᵣ H} :
    ReflHomotopicOn A f g ↔ Relation.ReflTransGen (IsSpiderMoveOff A) f g := by
  refine ⟨fun h ↦ ?_, ReflTransGen.isSpiderMoveOff_reflHomotopicOn⟩
  rw [reflHomotopicOn_def] at h
  rcases h with ⟨k, F, hF⟩
  have h0 : sliceAt F 0 = f := ReflHom.ext fun x ↦ hF.map_zero x
  have hlast : sliceAt F ⟨k, Nat.lt_succ_self k⟩ = g :=
    ReflHom.ext fun x ↦ hF.map_last x
  simpa [h0, hlast] using reflTransGen_isSpiderMoveOff_sliceAt hF k (le_refl k)

/-- **Chih–Scull–Staecker Spider-Move Theorem (unconstrained form)**: on a finite domain graph `G`,
two reflexive homomorphisms `f, g : G →ᵣ H` are strongly homotopic if and only if `g` can be
reached from `f` by a finite sequence of spider moves. -/
theorem spiderMove_iff_reflHomotopic [Finite V] {f g : G →ᵣ H} :
    ReflHomotopic f g ↔ Relation.ReflTransGen IsSpiderMove f g := by
  have hempty : IsSpiderMoveOff (G := G) (H := H) ∅ = IsSpiderMove := by
    funext u v; exact propext ⟨fun ⟨a, _, h⟩ ↦ ⟨a, h⟩, fun ⟨a, h⟩ ↦ ⟨a, Set.notMem_empty a, h⟩⟩
  rw [reflHomotopic_def, spiderMoveOff_iff_reflHomotopicOn, hempty]

/-- Spider-move induction principle relative to `A`: if `Q : (G →ᵣ H) → α` is invariant under
every spider move outside `A`, then `Q f = Q g` whenever `ReflHomotopicOn A f g` (for finite
domain `V`). -/
theorem ReflHomotopicOn.spider_induction [Finite V] {α : Sort*} {A : Set V}
    {f g : G →ᵣ H} (h : ReflHomotopicOn A f g) (Q : (G →ᵣ H) → α)
    (hstep : ∀ u v, IsSpiderMoveOff A u v → Q u = Q v) : Q f = Q g := by
  have hrt := spiderMoveOff_iff_reflHomotopicOn.mp h
  clear h
  induction hrt with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (hstep _ _ hs)

/-- Unconstrained spider-move induction principle: if `Q : (G →ᵣ H) → α` is invariant under
every spider move, then `Q f = Q g` whenever `ReflHomotopic f g` (for finite domain `V`). -/
theorem ReflHomotopic.spider_induction [Finite V] {α : Sort*} {f g : G →ᵣ H}
    (h : ReflHomotopic f g) (Q : (G →ᵣ H) → α)
    (hstep : ∀ u v, IsSpiderMove u v → Q u = Q v) : Q f = Q g := by
  rw [reflHomotopic_def] at h
  exact ReflHomotopicOn.spider_induction h Q fun u v huv ↦ hstep u v huv.isSpiderMove

end SpiderMoveTheorem

/-! ### 4. Concrete Witnesses -/

section Witnesses

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private noncomputable def pathGraph3Step1 : pathGraph 3 →ᵣ pathGraph 3 :=
  spiderMoveUpdate (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3) 2 1
    (adjOrEq_iff.mpr (Or.inl (pathGraph_adj.mpr (Or.inr rfl))))
    fun x hx ↦ by
      rw [adjOrEq_iff, pathGraph_adj] at hx
      rcases fin_three_cases x with rfl | rfl | rfl
      · simp at hx
      · exact (pathGraph 3).adjOrEq_refl 1
      · exact adjOrEq_iff.mpr (Or.inl (pathGraph_adj.mpr (Or.inl rfl)))

private lemma pathGraph3Step1_eval :
    pathGraph3Step1 0 = 0 ∧ pathGraph3Step1 1 = 1 ∧ pathGraph3Step1 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pathGraph3Step1, spiderMoveUpdate_apply_ne _ _ _ _ _ (by decide)]; rfl
  · rw [pathGraph3Step1, spiderMoveUpdate_apply_ne _ _ _ _ _ (by decide)]; rfl
  · rw [pathGraph3Step1, spiderMoveUpdate_apply_self]

private noncomputable def pathGraph3Step2 : pathGraph 3 →ᵣ pathGraph 3 :=
  spiderMoveUpdate pathGraph3Step1 1 0
    (by
      rw [pathGraph3Step1_eval.2.1]
      exact adjOrEq_iff.mpr (Or.inl (pathGraph_adj.mpr (Or.inr rfl))))
    fun x hx ↦ by
      rw [adjOrEq_iff, pathGraph_adj] at hx
      rcases fin_three_cases x with rfl | rfl | rfl
      · rw [pathGraph3Step1_eval.1]; exact (pathGraph 3).adjOrEq_refl 0
      · rw [pathGraph3Step1_eval.2.1]
        exact adjOrEq_iff.mpr (Or.inl (pathGraph_adj.mpr (Or.inl rfl)))
      · rw [pathGraph3Step1_eval.2.2]
        exact adjOrEq_iff.mpr (Or.inl (pathGraph_adj.mpr (Or.inl rfl)))

private lemma pathGraph3Step2_eval :
    pathGraph3Step2 0 = 0 ∧ pathGraph3Step2 1 = 0 ∧ pathGraph3Step2 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pathGraph3Step2, spiderMoveUpdate_apply_ne _ _ _ _ _ (by decide), pathGraph3Step1_eval.1]
  · rw [pathGraph3Step2, spiderMoveUpdate_apply_self]
  · rw [pathGraph3Step2, spiderMoveUpdate_apply_ne _ _ _ _ _ (by decide),
      pathGraph3Step1_eval.2.2]

private noncomputable def pathGraph3Step3 : pathGraph 3 →ᵣ pathGraph 3 :=
  spiderMoveUpdate pathGraph3Step2 2 0
    (by
      rw [pathGraph3Step2_eval.2.2]
      exact adjOrEq_iff.mpr (Or.inl (pathGraph_adj.mpr (Or.inr rfl))))
    fun x hx ↦ by
      rw [adjOrEq_iff, pathGraph_adj] at hx
      rcases fin_three_cases x with rfl | rfl | rfl
      · simp at hx
      · rw [pathGraph3Step2_eval.2.1]; exact (pathGraph 3).adjOrEq_refl 0
      · rw [pathGraph3Step2_eval.2.2]
        exact adjOrEq_iff.mpr (Or.inl (pathGraph_adj.mpr (Or.inl rfl)))

private lemma pathGraph3Step3_eq_const :
    pathGraph3Step3 = ReflHom.const (pathGraph 3) (pathGraph 3) 0 := by
  refine ReflHom.ext fun x ↦ ?_
  rcases fin_three_cases x with rfl | rfl | rfl
  · rw [pathGraph3Step3, spiderMoveUpdate_apply_ne _ _ _ _ _ (by decide),
      pathGraph3Step2_eval.1]; rfl
  · rw [pathGraph3Step3, spiderMoveUpdate_apply_ne _ _ _ _ _ (by decide),
      pathGraph3Step2_eval.2.1]; rfl
  · rw [pathGraph3Step3, spiderMoveUpdate_apply_self]; rfl

private lemma pathGraph3_id_to_const_zero :
    Relation.ReflTransGen (IsSpiderMoveOff ({0} : Set (Fin 3)))
      (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
      (ReflHom.const (pathGraph 3) (pathGraph 3) 0) := by
  have h1 : IsSpiderMoveOff ({0} : Set (Fin 3)) ReflHom.id pathGraph3Step1 :=
    ⟨2, by simp, isSpiderMoveAt_spiderMoveUpdate _ _ _ _ _⟩
  have h2 : IsSpiderMoveOff ({0} : Set (Fin 3)) pathGraph3Step1 pathGraph3Step2 :=
    ⟨1, by simp, isSpiderMoveAt_spiderMoveUpdate _ _ _ _ _⟩
  have h3 : IsSpiderMoveOff ({0} : Set (Fin 3)) pathGraph3Step2 pathGraph3Step3 :=
    ⟨2, by simp, isSpiderMoveAt_spiderMoveUpdate _ _ _ _ _⟩
  rw [← pathGraph3Step3_eq_const]
  exact ((Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)).trans
    (Relation.ReflTransGen.single h3)

-- Concrete spider-move witness on `pathGraph 3`: `ReflHom.id` admits an explicit single-vertex
-- spider move at `2` collapsing `2 ↦ 1`, cannot reach
-- `ReflHom.const (pathGraph 3) (pathGraph 3) 0` in a single spider move at `0`, and contracts to
-- the constant map `0` via three spider moves (and hence is strongly homotopic to it).
example :
    (∃ g : pathGraph 3 →ᵣ pathGraph 3,
      IsSpiderMoveAt (2 : Fin 3) ReflHom.id g ∧ g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 1) ∧
      ¬ IsSpiderMoveAt (0 : Fin 3) ReflHom.id (ReflHom.const (pathGraph 3) (pathGraph 3) 0) ∧
      Relation.ReflTransGen IsSpiderMove
        (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
        (ReflHom.const (pathGraph 3) (pathGraph 3) 0) ∧
      ReflHomotopic
        (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
        (ReflHom.const (pathGraph 3) (pathGraph 3) 0) := by
  have hrt : Relation.ReflTransGen IsSpiderMove
      (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
      (ReflHom.const (pathGraph 3) (pathGraph 3) 0) :=
    Relation.ReflTransGen.mono (fun _ _ h ↦ h.isSpiderMove) _ _ pathGraph3_id_to_const_zero
  refine ⟨⟨pathGraph3Step1, isSpiderMoveAt_spiderMoveUpdate _ _ _ _ _, pathGraph3Step1_eval⟩,
    fun h0 ↦ ?_, hrt, spiderMove_iff_reflHomotopic.mpr hrt⟩
  have h1 := h0.eq_of_ne (by decide : (1 : Fin 3) ≠ 0)
  exact absurd h1 (by simp)

-- Concrete relative spider-move witness on `pathGraph 3`: fixing `{0}`, `ReflHom.id` contracts
-- to `ReflHom.const (pathGraph 3) (pathGraph 3) 0` by spider moves outside `{0}` (and is strongly
-- homotopic relative to `{0}`), whereas fixing both endpoints `{0, 2}` obstructs both strong
-- homotopy and spider-move reachability.
example :
    Relation.ReflTransGen (IsSpiderMoveOff ({0} : Set (Fin 3)))
      (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
      (ReflHom.const (pathGraph 3) (pathGraph 3) 0) ∧
      ReflHomotopicOn ({0} : Set (Fin 3))
        (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
        (ReflHom.const (pathGraph 3) (pathGraph 3) 0) ∧
      ¬ ReflHomotopicOn ({0, 2} : Set (Fin 3))
        (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
        (ReflHom.const (pathGraph 3) (pathGraph 3) 0) ∧
      ¬ Relation.ReflTransGen (IsSpiderMoveOff ({0, 2} : Set (Fin 3)))
        (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
        (ReflHom.const (pathGraph 3) (pathGraph 3) 0) := by
  have hrel0 : ReflHomotopicOn ({0} : Set (Fin 3))
      (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
      (ReflHom.const (pathGraph 3) (pathGraph 3) 0) :=
    ReflTransGen.isSpiderMoveOff_reflHomotopicOn pathGraph3_id_to_const_zero
  have hnot : ¬ ReflHomotopicOn ({0, 2} : Set (Fin 3))
      (ReflHom.id : pathGraph 3 →ᵣ pathGraph 3)
      (ReflHom.const (pathGraph 3) (pathGraph 3) 0) := fun h ↦ by
    have h2 := h.eq_on (by simp : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)))
    exact absurd h2 (by simp)
  exact ⟨pathGraph3_id_to_const_zero, hrel0, hnot,
    fun h ↦ hnot (ReflTransGen.isSpiderMoveOff_reflHomotopicOn h)⟩

end Witnesses

end PaperLib.SimpleGraph
