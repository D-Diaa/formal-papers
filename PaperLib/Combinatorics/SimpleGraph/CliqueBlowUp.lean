module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Fiberwise Clique Blow-Up of Simple Graphs

This module develops the **fiberwise clique blow-up** `SimpleGraph.cliqueBlowUp G F` of a simple
graph `G : SimpleGraph V` along a vertex-indexed family of types `F : V → Type*`:

Unlike independent-set blow-ups (such as `SimpleGraph.IsBlowupOf`, where each vertex fiber forms
an independent set), the fiberwise clique blow-up makes every vertex fiber `{v} × F v` into a
**clique** while completely joining distinct fibers `{u} × F u` and `{v} × F v` whenever
`G.Adj u v`.

1. **Construction and adjacency**: `SimpleGraph.cliqueBlowUp`, `SimpleGraph.cliqueBlowUp_def`,
   `SimpleGraph.cliqueBlowUp_adj`, `SimpleGraph.cliqueBlowUp_adj_mk_self`,
   `SimpleGraph.cliqueBlowUp_adj_of_fst_ne`, `SimpleGraph.cliqueBlowUp_fiber_isClique`, and
   `SimpleGraph.cliqueBlowUp_isCompleteBetween_of_adj`.
2. **Functoriality and connectivity**: fiber-equivalence isomorphism
   `SimpleGraph.cliqueBlowUpIsoOfFiberEquiv` (`cliqueBlowUpIsoOfFiberEquiv_apply`,
   `cliqueBlowUpIsoOfFiberEquiv_symm_apply`), isolated-vertex clique components
   (`SimpleGraph.cliqueBlowUp_isolated_connectedComponent_supp`,
   `SimpleGraph.cliqueBlowUp_isolated_isClique`), reachability invariance
   `SimpleGraph.cliqueBlowUp_reachable_iff`, connected-component bijection
   `SimpleGraph.cliqueBlowUpConnectedComponentEquiv` (`cliqueBlowUpConnectedComponentEquiv_mk`,
   `cliqueBlowUpConnectedComponentEquiv_symm_mk`), and connectedness equivalence
   `SimpleGraph.cliqueBlowUp_connected_iff`.
3. **Concrete witnesses**: non-uniform fiberwise clique blow-ups over `⊤ : SimpleGraph (Fin 2)` and
   `⊥ : SimpleGraph (Fin 2)` along `Fin 2`/`Fin 3` fibers, illustrating cliques, isolated-vertex
   components, connectedness vs. disconnectedness, and sharpness of the nonempty-fiber hypothesis.

## Main declarations

- **Construction & adjacency**: `SimpleGraph.cliqueBlowUp`, `SimpleGraph.cliqueBlowUp_def`,
  `SimpleGraph.cliqueBlowUp_adj`, `SimpleGraph.cliqueBlowUp_adj_mk_self`,
  `SimpleGraph.cliqueBlowUp_adj_of_fst_ne`, `SimpleGraph.cliqueBlowUp_fiber_isClique`,
  `SimpleGraph.cliqueBlowUp_isCompleteBetween_of_adj`.
- **Isomorphisms & connectivity**: `SimpleGraph.cliqueBlowUpIsoOfFiberEquiv`,
  `SimpleGraph.cliqueBlowUpIsoOfFiberEquiv_apply`,
  `SimpleGraph.cliqueBlowUpIsoOfFiberEquiv_symm_apply`,
  `SimpleGraph.cliqueBlowUp_isolated_connectedComponent_supp`,
  `SimpleGraph.cliqueBlowUp_isolated_isClique`, `SimpleGraph.cliqueBlowUp_reachable_iff`,
  `SimpleGraph.cliqueBlowUpConnectedComponentEquiv`,
  `SimpleGraph.cliqueBlowUpConnectedComponentEquiv_mk`,
  `SimpleGraph.cliqueBlowUpConnectedComponentEquiv_symm_mk`,
  `SimpleGraph.cliqueBlowUp_connected_iff`.
- **Concrete witnesses**: `SimpleGraph.cliqueBlowUp_top_fin_two_connected`,
  `SimpleGraph.cliqueBlowUp_top_fin_two_isClique_univ`,
  `SimpleGraph.cliqueBlowUp_bot_fin_two_not_connected`,
  `SimpleGraph.cliqueBlowUp_bot_fin_two_isolated_isClique`,
  `SimpleGraph.cliqueBlowUp_bot_fin_two_not_reachable`,
  `SimpleGraph.cliqueBlowUp_bot_fin_two_emptyFiber_connected`.
-/

public section

namespace SimpleGraph

section CliqueBlowUp

variable {V V₁ V₂ : Type*} (G : SimpleGraph V) (F : V → Type*)

/-- The fiberwise clique blow-up `G.cliqueBlowUp F` of a simple graph `G : SimpleGraph V` along a
vertex-indexed family of types `F : V → Type*`, defined on `Σ v : V, F v` by making every fiber
`{v} × F v` a clique and joining distinct fibers `v₁ ≠ v₂` completely whenever `G.Adj v₁ v₂`. -/
def cliqueBlowUp : SimpleGraph (Σ v : V, F v) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm (fun hadj ↦ G.symm.symm _ _ hadj)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.cliqueBlowUp`. -/
theorem cliqueBlowUp_def :
    G.cliqueBlowUp F =
      { Adj := fun x y ↦ x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm (fun hadj ↦ G.symm.symm _ _ hadj)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `SimpleGraph.cliqueBlowUp`. -/
@[simp, grind =]
theorem cliqueBlowUp_adj (x y : Σ v : V, F v) :
    (G.cliqueBlowUp F).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) := by rfl

/-- Within a single fiber `v : V`, two elements `⟨v, a⟩` and `⟨v, b⟩` are adjacent in
`G.cliqueBlowUp F` if and only if `a ≠ b`. -/
theorem cliqueBlowUp_adj_mk_self {v : V} {a b : F v} :
    (G.cliqueBlowUp F).Adj ⟨v, a⟩ ⟨v, b⟩ ↔ a ≠ b := by
  simp [cliqueBlowUp_adj]

/-- Across distinct fibers `x.1 ≠ y.1`, adjacency in `G.cliqueBlowUp F` coincides with
`G.Adj x.1 y.1`. -/
theorem cliqueBlowUp_adj_of_fst_ne {x y : Σ v : V, F v} (h : x.1 ≠ y.1) :
    (G.cliqueBlowUp F).Adj x y ↔ G.Adj x.1 y.1 := by
  have hne : x ≠ y := fun hxy ↦ h (congrArg Sigma.fst hxy)
  simp [cliqueBlowUp_adj, h, hne]

/-- Every fiber `{x : Σ w : V, F w | x.1 = v}` is a clique in `G.cliqueBlowUp F`. -/
theorem cliqueBlowUp_fiber_isClique (v : V) :
    (G.cliqueBlowUp F).IsClique {x : Σ w : V, F w | x.1 = v} := by
  intro x hx y hy hne
  exact (cliqueBlowUp_adj G F x y).mpr ⟨hne, Or.inl (hx.trans hy.symm)⟩

/-- Distinct fibers over adjacent vertices `G.Adj u v` are completely joined in
`G.cliqueBlowUp F`. -/
theorem cliqueBlowUp_isCompleteBetween_of_adj {u v : V} (h : G.Adj u v) :
    (G.cliqueBlowUp F).IsCompleteBetween
      {x : Σ w : V, F w | x.1 = u} {y : Σ w : V, F w | y.1 = v} := by
  intro x hx y hy
  have hfst : x.1 ≠ y.1 := hx ▸ hy ▸ G.ne_of_adj h
  exact (cliqueBlowUp_adj_of_fst_ne G F hfst).mpr (hx ▸ hy ▸ h)

/-- An isomorphism `eV : G₁ ≃g G₂` together with fiber equivalences `eF : ∀ v, F₁ v ≃ F₂ (eV v)`
induces a graph isomorphism `G₁.cliqueBlowUp F₁ ≃g G₂.cliqueBlowUp F₂`. -/
def cliqueBlowUpIsoOfFiberEquiv {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {F₁ : V₁ → Type*} {F₂ : V₂ → Type*}
    (eV : G₁ ≃g G₂) (eF : ∀ v, F₁ v ≃ F₂ (eV v)) :
    G₁.cliqueBlowUp F₁ ≃g G₂.cliqueBlowUp F₂ where
  toEquiv := Equiv.sigmaCongr eV.toEquiv eF
  map_rel_iff' {x y} := by
    let Φ := Equiv.sigmaCongr eV.toEquiv eF
    change (G₂.cliqueBlowUp F₂).Adj (Φ x) (Φ y) ↔ (G₁.cliqueBlowUp F₁).Adj x y
    rw [cliqueBlowUp_adj, cliqueBlowUp_adj, Φ.injective.ne_iff]
    have hfst1 : (Φ x).1 = eV x.1 := rfl
    have hfst2 : (Φ y).1 = eV y.1 := rfl
    rw [hfst1, hfst2, eV.injective.eq_iff, eV.map_rel_iff]

/-- Forward evaluation of `SimpleGraph.cliqueBlowUpIsoOfFiberEquiv`. -/
@[simp]
theorem cliqueBlowUpIsoOfFiberEquiv_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {F₁ : V₁ → Type*} {F₂ : V₂ → Type*}
    (eV : G₁ ≃g G₂) (eF : ∀ v, F₁ v ≃ F₂ (eV v)) (v : V₁) (a : F₁ v) :
    cliqueBlowUpIsoOfFiberEquiv eV eF ⟨v, a⟩ = ⟨eV v, eF v a⟩ := by rfl

/-- Inverse evaluation of `SimpleGraph.cliqueBlowUpIsoOfFiberEquiv` on `⟨eV v, b⟩`. -/
@[simp]
theorem cliqueBlowUpIsoOfFiberEquiv_symm_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {F₁ : V₁ → Type*} {F₂ : V₂ → Type*}
    (eV : G₁ ≃g G₂) (eF : ∀ v, F₁ v ≃ F₂ (eV v)) (v : V₁) (b : F₂ (eV v)) :
    (cliqueBlowUpIsoOfFiberEquiv eV eF).symm ⟨eV v, b⟩ = ⟨v, (eF v).symm b⟩ := by
  rw [RelIso.symm_apply_eq]
  simp

private lemma cliqueBlowUp_fst_eq_of_walk_isolated {v : V} (hv : G.IsIsolated v)
    {x y : Σ w : V, F w} (p : (G.cliqueBlowUp F).Walk x y) (hx : x.1 = v) : y.1 = v := by
  induction p with
  | nil => exact hx
  | @cons a b c hadj _ ih =>
    rcases (cliqueBlowUp_adj G F a b).mp hadj with ⟨_, hEq | hG⟩
    · exact ih (hEq.symm.trans hx)
    · exact absurd (hx ▸ hG) (hv b.1)

/-- If `v : V` is isolated in `G` and `a : F v`, the connected component of `⟨v, a⟩` in
`G.cliqueBlowUp F` has vertex support `{x : Σ w : V, F w | x.1 = v}`. -/
theorem cliqueBlowUp_isolated_connectedComponent_supp {v : V} (hv : G.IsIsolated v) (a : F v) :
    ((G.cliqueBlowUp F).connectedComponentMk ⟨v, a⟩).supp =
      {x : Σ w : V, F w | x.1 = v} := by
  ext x
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p⟩
    exact cliqueBlowUp_fst_eq_of_walk_isolated G F hv p.reverse rfl
  · intro hx
    rcases eq_or_ne x ⟨v, a⟩ with hEq | hne
    · rw [hEq]
    · exact ((cliqueBlowUp_adj G F x ⟨v, a⟩).mpr ⟨hne, Or.inl hx⟩).reachable

/-- An isolated vertex `v` of `G` produces a connected component `{x : Σ w : V, F w | x.1 = v}` of
`G.cliqueBlowUp F` that is a clique. -/
theorem cliqueBlowUp_isolated_isClique {v : V} (hv : G.IsIsolated v) (a : F v) :
    (G.cliqueBlowUp F).IsClique ((G.cliqueBlowUp F).connectedComponentMk ⟨v, a⟩).supp := by
  rw [cliqueBlowUp_isolated_connectedComponent_supp G F hv a]
  exact cliqueBlowUp_fiber_isClique G F v

private lemma cliqueBlowUp_reachable_of_fst_reachable [∀ v, Nonempty (F v)]
    {u w : V} (a : F u) (h : G.Reachable u w) :
    ∀ c : F w, (G.cliqueBlowUp F).Reachable ⟨u, a⟩ ⟨w, c⟩ := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl =>
    intro c
    rcases eq_or_ne a c with rfl | hac
    · exact .rfl
    · exact ((cliqueBlowUp_adj_mk_self G F).mpr hac).reachable
  | @tail y z _ hyz ih =>
    intro c
    obtain ⟨d⟩ := ‹∀ v, Nonempty (F v)› y
    have hadj : (G.cliqueBlowUp F).Adj ⟨y, d⟩ ⟨z, c⟩ :=
      (cliqueBlowUp_adj_of_fst_ne G F (G.ne_of_adj hyz)).mpr hyz
    exact (ih d).trans hadj.reachable

/-- When every fiber `F v` is nonempty, two vertices `x` and `y` are reachable in
`G.cliqueBlowUp F` if and only if `x.1` and `y.1` are reachable in `G`. -/
theorem cliqueBlowUp_reachable_iff [∀ v, Nonempty (F v)] (x y : Σ v : V, F v) :
    (G.cliqueBlowUp F).Reachable x y ↔ G.Reachable x.1 y.1 := by
  constructor
  · intro hreach
    rw [reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact .rfl
    | @tail b c _ hadj ih =>
      rcases (cliqueBlowUp_adj G F b c).mp hadj with ⟨_, hEq | hG⟩
      · exact hEq ▸ ih
      · exact ih.trans hG.reachable
  · intro hreach
    rcases x with ⟨u, a⟩
    rcases y with ⟨w, c⟩
    exact cliqueBlowUp_reachable_of_fst_reachable G F a hreach c

/-- When every fiber `F v` is nonempty, `Sigma.fst` induces a canonical bijection between the
connected components of `G.cliqueBlowUp F` and those of `G`. -/
noncomputable def cliqueBlowUpConnectedComponentEquiv [∀ v, Nonempty (F v)] :
    (G.cliqueBlowUp F).ConnectedComponent ≃ G.ConnectedComponent where
  toFun := ConnectedComponent.lift (fun x ↦ G.connectedComponentMk x.1) fun _ _ p _ ↦
    ConnectedComponent.eq.mpr ((cliqueBlowUp_reachable_iff G F _ _).mp p.reachable)
  invFun := ConnectedComponent.lift
    (fun v ↦ (G.cliqueBlowUp F).connectedComponentMk ⟨v, Classical.arbitrary (F v)⟩)
    fun _ _ p _ ↦ ConnectedComponent.eq.mpr ((cliqueBlowUp_reachable_iff G F _ _).mpr p.reachable)
  left_inv C := ConnectedComponent.ind
    (fun x ↦ ConnectedComponent.eq.mpr ((cliqueBlowUp_reachable_iff G F _ x).mpr .rfl)) C
  right_inv C := ConnectedComponent.ind (fun _ ↦ rfl) C

/-- Forward evaluation of `SimpleGraph.cliqueBlowUpConnectedComponentEquiv` on components. -/
@[simp]
theorem cliqueBlowUpConnectedComponentEquiv_mk [∀ v, Nonempty (F v)] (x : Σ v : V, F v) :
    cliqueBlowUpConnectedComponentEquiv G F ((G.cliqueBlowUp F).connectedComponentMk x) =
      G.connectedComponentMk x.1 := by rfl

/-- Inverse evaluation of `SimpleGraph.cliqueBlowUpConnectedComponentEquiv` on components. -/
@[simp]
theorem cliqueBlowUpConnectedComponentEquiv_symm_mk [∀ v, Nonempty (F v)] (v : V) :
    (cliqueBlowUpConnectedComponentEquiv G F).symm (G.connectedComponentMk v) =
      (G.cliqueBlowUp F).connectedComponentMk ⟨v, Classical.arbitrary (F v)⟩ := by rfl

/-- When every fiber `F v` is nonempty, `G.cliqueBlowUp F` is connected if and only if `G` is
connected. -/
theorem cliqueBlowUp_connected_iff [∀ v, Nonempty (F v)] :
    (G.cliqueBlowUp F).Connected ↔ G.Connected := by
  rw [connected_iff_exists_forall_reachable, connected_iff_exists_forall_reachable]
  constructor
  · rintro ⟨⟨v, _⟩, h⟩
    exact ⟨v, fun w ↦ (cliqueBlowUp_reachable_iff G F ⟨v, _⟩ ⟨w, Classical.arbitrary (F w)⟩).mp
      (h ⟨w, Classical.arbitrary (F w)⟩)⟩
  · rintro ⟨v, h⟩
    obtain ⟨a⟩ := ‹∀ w, Nonempty (F w)› v
    exact ⟨⟨v, a⟩, fun y ↦ (cliqueBlowUp_reachable_iff G F ⟨v, a⟩ y).mpr (h y.1)⟩

end CliqueBlowUp

section Witnesses

/-- The fiberwise clique blow-up of `⊤ : SimpleGraph (Fin 2)` along the non-uniform fiber family
`Fin 2` (over `0`) and `Fin 3` (over `1`) is connected. -/
theorem cliqueBlowUp_top_fin_two_connected :
    ((⊤ : SimpleGraph (Fin 2)).cliqueBlowUp fun i : Fin 2 ↦ Fin (i.val + 2)).Connected :=
  ((⊤ : SimpleGraph (Fin 2)).cliqueBlowUp_connected_iff _).mpr connected_top

/-- In the fiberwise clique blow-up of `⊤ : SimpleGraph (Fin 2)` along `Fin 2` and `Fin 3`, all
five vertices form a single clique (`K₅`). -/
theorem cliqueBlowUp_top_fin_two_isClique_univ :
    ((⊤ : SimpleGraph (Fin 2)).cliqueBlowUp fun i : Fin 2 ↦ Fin (i.val + 2)).IsClique
      Set.univ := by
  intro x _ y _ hne
  rcases eq_or_ne x.1 y.1 with hfst | hfst
  · exact (cliqueBlowUp_adj _ _ x y).mpr ⟨hne, Or.inl hfst⟩
  · exact (cliqueBlowUp_adj _ _ x y).mpr ⟨hne, Or.inr hfst⟩

/-- The fiberwise clique blow-up of the edgeless graph `⊥ : SimpleGraph (Fin 2)` along `Fin 2` and
`Fin 3` fibers is disconnected. -/
theorem cliqueBlowUp_bot_fin_two_not_connected :
    ¬ ((⊥ : SimpleGraph (Fin 2)).cliqueBlowUp fun i : Fin 2 ↦ Fin (i.val + 2)).Connected := by
  rw [(⊥ : SimpleGraph (Fin 2)).cliqueBlowUp_connected_iff]
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected 0 1
  cases p with
  | cons hadj _ => exact hadj

/-- Both isolated vertices `0` and `1` of `⊥ : SimpleGraph (Fin 2)` induce clique connected
components (of sizes `2` and `3`) in the fiberwise clique blow-up along `Fin 2` and `Fin 3`. -/
theorem cliqueBlowUp_bot_fin_two_isolated_isClique :
    ((⊥ : SimpleGraph (Fin 2)).cliqueBlowUp fun i : Fin 2 ↦ Fin (i.val + 2)).IsClique
      (((⊥ : SimpleGraph (Fin 2)).cliqueBlowUp fun i : Fin 2 ↦ Fin (i.val + 2)).connectedComponentMk
        ⟨0, 0⟩).supp ∧
    ((⊥ : SimpleGraph (Fin 2)).cliqueBlowUp fun i : Fin 2 ↦ Fin (i.val + 2)).IsClique
      (((⊥ : SimpleGraph (Fin 2)).cliqueBlowUp fun i : Fin 2 ↦ Fin (i.val + 2)).connectedComponentMk
        ⟨1, 0⟩).supp := by
  refine ⟨cliqueBlowUp_isolated_isClique (⊥ : SimpleGraph (Fin 2)) _ (fun _ h ↦ h) 0,
    cliqueBlowUp_isolated_isClique (⊥ : SimpleGraph (Fin 2)) _ (fun _ h ↦ h) 0⟩

/-- In the fiberwise clique blow-up of `⊥ : SimpleGraph (Fin 2)` along `Fin 2` and `Fin 3`,
vertices in distinct fibers are unreachable from one another. -/
theorem cliqueBlowUp_bot_fin_two_not_reachable :
    ¬ ((⊥ : SimpleGraph (Fin 2)).cliqueBlowUp fun i : Fin 2 ↦ Fin (i.val + 2)).Reachable
      ⟨0, 0⟩ ⟨1, 0⟩ := by
  rw [cliqueBlowUp_reachable_iff]
  rintro ⟨p⟩
  cases p with
  | cons hadj _ => exact hadj

/-- Sharpness of `[∀ v, Nonempty (F v)]` in `SimpleGraph.cliqueBlowUp_connected_iff`: although
`⊥ : SimpleGraph (Fin 2)` is disconnected, its fiberwise clique blow-up with fiber `Fin 2` over `0`
and empty fiber `Empty` over `1` is connected. -/
theorem cliqueBlowUp_bot_fin_two_emptyFiber_connected :
    ((⊥ : SimpleGraph (Fin 2)).cliqueBlowUp fun i : Fin 2 ↦
      if i = 0 then Fin 2 else Empty).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, (0 : Fin 2)⟩, ?_⟩
  rintro ⟨i, a⟩
  rcases i with ⟨_ | _ | n, hi⟩
  · rcases eq_or_ne (⟨0, (0 : Fin 2)⟩ : Σ j : Fin 2, if j = 0 then Fin 2 else Empty)
        ⟨⟨0, hi⟩, a⟩ with hEq | hne
    · rw [← hEq]
    · exact ((cliqueBlowUp_adj (⊥ : SimpleGraph (Fin 2))
        (fun j : Fin 2 ↦ if j = 0 then Fin 2 else Empty)
        ⟨0, (0 : Fin 2)⟩ ⟨⟨0, hi⟩, a⟩).mpr ⟨hne, Or.inl rfl⟩).reachable
  · change Empty at a
    exact Empty.elim a
  · omega

end Witnesses

end SimpleGraph
