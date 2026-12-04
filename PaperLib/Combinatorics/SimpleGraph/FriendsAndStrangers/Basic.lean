module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fintype.Perm
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.GroupTheory.Perm.Sign

/-!
# Friends-and-Strangers Graphs: Foundations, Symmetries, Bipartiteness, and Bridges

This module develops the foundational theory of the friends-and-strangers graph
`PaperLib.SimpleGraph.friendsAndStrangers X Y` (`\mathsf{FS}(X, Y)`) associated to two simple
graphs `X : SimpleGraph V` and `Y : SimpleGraph W`. Vertices of `friendsAndStrangers X Y` are
bijections `σ : V ≃ W`, and two bijections are adjacent when one arises from the other by a
single friendly swap across an edge `u ~ v` of `X` whose occupants `σ u ~ σ v` are adjacent
in `Y`.

## Main declarations

- `PaperLib.SimpleGraph.friendsAndStrangers`, `PaperLib.SimpleGraph.friendsAndStrangers_def`,
  `PaperLib.SimpleGraph.friendsAndStrangers_adj`,
  `PaperLib.SimpleGraph.friendsAndStrangers_adj_swap_iff`,
  `PaperLib.SimpleGraph.friendsAndStrangers_adj_iff_friendSwap`,
  `PaperLib.SimpleGraph.friendsAndStrangers_adj_swap`,
  `PaperLib.SimpleGraph.friendsAndStrangers_adj_friendSwap`,
  `PaperLib.SimpleGraph.friendsAndStrangers_bot_left`,
  `PaperLib.SimpleGraph.friendsAndStrangers_bot_right`,
  `PaperLib.SimpleGraph.friendsAndStrangers_ne_bot_of_exists_adj`,
  `PaperLib.SimpleGraph.instDecidableRelFriendsAndStrangersAdj`: core definition, swap
  characterizations, non-triviality, and decidable adjacency.
- `PaperLib.SimpleGraph.friendsAndStrangersSymmEquiv`,
  `PaperLib.SimpleGraph.friendsAndStrangersSymmIso`,
  `PaperLib.SimpleGraph.friendsAndStrangersCongr`,
  `PaperLib.SimpleGraph.friendsAndStrangers_mono`,
  `PaperLib.SimpleGraph.friendsAndStrangersInduceEmb`: exchange isomorphism
  `\mathsf{FS}(X, Y) \cong \mathsf{FS}(Y, X)`, functorial congruence, monotonicity, and
  complement-fixing induced-subgraph embeddings.
- `PaperLib.SimpleGraph.friendsAndStrangers_colorable_two`,
  `PaperLib.SimpleGraph.even_length_walk_friendsAndStrangers`,
  `PaperLib.SimpleGraph.Reachable.reachable_apply`,
  `PaperLib.SimpleGraph.Reachable.reachable_symm_apply`: two-colorability (bipartiteness),
  closed-walk parity, and component invariance under friendly reachability.
- `PaperLib.SimpleGraph.not_preconnected_friendsAndStrangers_of_not_preconnected`,
  `PaperLib.SimpleGraph.not_connected_friendsAndStrangers_of_not_connected`,
  `PaperLib.SimpleGraph.not_connected_friendsAndStrangers_of_isCutVertex`: disconnectedness
  criteria from disconnected factor graphs and simultaneous cut vertices.
- `PaperLib.SimpleGraph.friendsAndStrangers_top_right_adj_iff`,
  `PaperLib.SimpleGraph.friendsAndStrangers_top_left_adj_iff`,
  `PaperLib.SimpleGraph.card_edgeFinset_friendsAndStrangers`: complete-graph specialization and
  exact edge count `#E(\mathsf{FS}(X, Y)) = |E(X)| |E(Y)| (|V| - 2)!`.
- `PaperLib.SimpleGraph.cycleGraph_eq_pathGraph_sup`,
  `PaperLib.SimpleGraph.friendsAndStrangers_pathGraph_le_cycleGraph`,
  `PaperLib.SimpleGraph.cycleGraphDeleteEdgePathIso`,
  `PaperLib.SimpleGraph.friendsAndStrangersCycleDeleteEdgeIso`: structural bridges
  between path graphs and cycle graphs (`3 ≤ n` for single-edge deletion).
- Concrete non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Core definition and adjacency characterizations -/

section Core

variable {V W : Type*}

/-- The friends-and-strangers graph `friendsAndStrangers X Y` on bijections `V ≃ W`: two
bijections `σ₁, σ₂ : V ≃ W` are adjacent if and only if they exchange the values at two
adjacent vertices `u ~ v` of `X` whose images `σ₁ u ~ σ₁ v` are adjacent in `Y`, while fixing all
other vertices. Defined without decidable-equality assumptions on `V` or `W`. -/
def friendsAndStrangers (X : SimpleGraph V) (Y : SimpleGraph W) : SimpleGraph (V ≃ W) where
  Adj σ₁ σ₂ :=
    ∃ u v : V, X.Adj u v ∧ Y.Adj (σ₁ u) (σ₁ v) ∧
      σ₂ u = σ₁ v ∧ σ₂ v = σ₁ u ∧ ∀ z : V, z ≠ u → z ≠ v → σ₂ z = σ₁ z
  symm := ⟨fun _ _ ⟨u, v, hX, hY, huv, hvu, hrest⟩ ↦
    ⟨u, v, hX, huv ▸ hvu ▸ hY.symm, hvu.symm, huv.symm,
      fun z hzu hzv ↦ (hrest z hzu hzv).symm⟩⟩
  loopless := ⟨fun σ ⟨_, _, hX, _, huv, _, _⟩ ↦ hX.ne (σ.injective huv)⟩

lemma friendsAndStrangers_def (X : SimpleGraph V) (Y : SimpleGraph W) (σ₁ σ₂ : V ≃ W) :
    (friendsAndStrangers X Y).Adj σ₁ σ₂ =
      (∃ u v : V, X.Adj u v ∧ Y.Adj (σ₁ u) (σ₁ v) ∧
        σ₂ u = σ₁ v ∧ σ₂ v = σ₁ u ∧ ∀ z : V, z ≠ u → z ≠ v → σ₂ z = σ₁ z) := by
  rfl

@[simp, grind =]
lemma friendsAndStrangers_adj {X : SimpleGraph V} {Y : SimpleGraph W} {σ₁ σ₂ : V ≃ W} :
    (friendsAndStrangers X Y).Adj σ₁ σ₂ ↔
      ∃ u v : V, X.Adj u v ∧ Y.Adj (σ₁ u) (σ₁ v) ∧
        σ₂ u = σ₁ v ∧ σ₂ v = σ₁ u ∧ ∀ z : V, z ≠ u → z ≠ v → σ₂ z = σ₁ z :=
  Iff.rfl

/-- Vertex-swap precomposition characterization of adjacency in `friendsAndStrangers X Y`. -/
theorem friendsAndStrangers_adj_swap_iff [DecidableEq V] {X : SimpleGraph V}
    {Y : SimpleGraph W} {σ₁ σ₂ : V ≃ W} :
    (friendsAndStrangers X Y).Adj σ₁ σ₂ ↔
      ∃ u v : V, X.Adj u v ∧ Y.Adj (σ₁ u) (σ₁ v) ∧ σ₂ = (Equiv.swap u v).trans σ₁ := by
  rw [friendsAndStrangers_adj]
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨huv, hvu, hrest⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · ext x
    simp only [Equiv.trans_apply]
    by_cases hxu : x = u
    · rw [hxu, huv, Equiv.swap_apply_left]
    · by_cases hxv : x = v
      · rw [hxv, hvu, Equiv.swap_apply_right]
      · rw [hrest x hxu hxv, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  · subst hEq
    exact ⟨by simp, by simp, fun z hzu hzv ↦ by simp [Equiv.swap_apply_of_ne_of_ne hzu hzv]⟩

/-- Friend-swap postcomposition characterization of adjacency in `friendsAndStrangers X Y`. -/
theorem friendsAndStrangers_adj_iff_friendSwap [DecidableEq W] {X : SimpleGraph V}
    {Y : SimpleGraph W} {σ₁ σ₂ : V ≃ W} :
    (friendsAndStrangers X Y).Adj σ₁ σ₂ ↔
      ∃ a b : W, Y.Adj a b ∧ X.Adj (σ₁.symm a) (σ₁.symm b) ∧
        σ₂ = σ₁.trans (Equiv.swap a b) := by
  rw [friendsAndStrangers_adj]
  constructor
  · rintro ⟨u, v, hX, hY, huv, hvu, hrest⟩
    refine ⟨σ₁ u, σ₁ v, hY, by simpa using hX, ?_⟩
    ext z
    simp only [Equiv.trans_apply]
    by_cases hzu : z = u
    · rw [hzu, huv, Equiv.swap_apply_left]
    · by_cases hzv : z = v
      · rw [hzv, hvu, Equiv.swap_apply_right]
      · rw [hrest z hzu hzv,
          Equiv.swap_apply_of_ne_of_ne (σ₁.injective.ne hzu) (σ₁.injective.ne hzv)]
  · rintro ⟨a, b, hY, hX, rfl⟩
    refine ⟨σ₁.symm a, σ₁.symm b, hX, by simpa using hY, by simp, by simp, fun z hza hzb ↦ ?_⟩
    have h1 : σ₁ z ≠ a := fun h ↦ hza (σ₁.eq_symm_apply.mpr h)
    have h2 : σ₁ z ≠ b := fun h ↦ hzb (σ₁.eq_symm_apply.mpr h)
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Swapping `σ` across an edge `u ~ v` of `X` whose images `σ u ~ σ v` are adjacent in `Y`
produces an adjacent bijection in `friendsAndStrangers X Y`. -/
theorem friendsAndStrangers_adj_swap [DecidableEq V] {X : SimpleGraph V} {Y : SimpleGraph W}
    (σ : V ≃ W) {u v : V} (hX : X.Adj u v) (hY : Y.Adj (σ u) (σ v)) :
    (friendsAndStrangers X Y).Adj σ ((Equiv.swap u v).trans σ) :=
  friendsAndStrangers_adj_swap_iff.mpr ⟨u, v, hX, hY, rfl⟩

/-- Swapping two friends `a ~ b` of `Y` standing on adjacent positions in `X` produces an
adjacent bijection in `friendsAndStrangers X Y`. -/
theorem friendsAndStrangers_adj_friendSwap [DecidableEq W] {X : SimpleGraph V}
    {Y : SimpleGraph W} (σ : V ≃ W) {a b : W} (hY : Y.Adj a b)
    (hX : X.Adj (σ.symm a) (σ.symm b)) :
    (friendsAndStrangers X Y).Adj σ (σ.trans (Equiv.swap a b)) :=
  friendsAndStrangers_adj_iff_friendSwap.mpr ⟨a, b, hY, hX, rfl⟩

@[simp]
theorem friendsAndStrangers_bot_left (Y : SimpleGraph W) :
    friendsAndStrangers (⊥ : SimpleGraph V) Y = ⊥ := by
  ext; simp

@[simp]
theorem friendsAndStrangers_bot_right (X : SimpleGraph V) :
    friendsAndStrangers X (⊥ : SimpleGraph W) = ⊥ := by
  ext; simp

/-- If `V ≃ W` is nonempty and both `X` and `Y` contain at least one edge, then
`friendsAndStrangers X Y` is not the edgeless graph `⊥`. -/
theorem friendsAndStrangers_ne_bot_of_exists_adj {X : SimpleGraph V} {Y : SimpleGraph W}
    (hbij : Nonempty (V ≃ W)) (hX : ∃ u v : V, X.Adj u v) (hY : ∃ a b : W, Y.Adj a b) :
    friendsAndStrangers X Y ≠ ⊥ := by
  classical
  obtain ⟨e⟩ := hbij
  obtain ⟨u, v, huv⟩ := hX
  obtain ⟨a, b, hab⟩ := hY
  let σ₀ : V ≃ W := e.trans (Equiv.swap (e u) a)
  let σ : V ≃ W := σ₀.trans (Equiv.swap (σ₀ v) b)
  have hσ₀u : σ₀ u = a := by simp [σ₀]
  have hσ₀v_ne : σ₀ v ≠ a := by
    rw [← hσ₀u]
    exact σ₀.injective.ne huv.ne.symm
  have hσu : σ u = a := by
    simp [σ, hσ₀u, Equiv.swap_apply_of_ne_of_ne hσ₀v_ne.symm hab.ne]
  have hσv : σ v = b := by simp [σ]
  rw [ne_bot_iff_exists_adj]
  exact ⟨σ, (Equiv.swap u v).trans σ,
    friendsAndStrangers_adj_swap σ huv (by rwa [hσu, hσv])⟩

instance instDecidableRelFriendsAndStrangersAdj [Fintype V] [DecidableEq V] [DecidableEq W]
    (X : SimpleGraph V) (Y : SimpleGraph W) [DecidableRel X.Adj] [DecidableRel Y.Adj] :
    DecidableRel (friendsAndStrangers X Y).Adj :=
  fun _ _ ↦ decidable_of_iff' _ friendsAndStrangers_adj_swap_iff

end Core

/-! ### Symmetry, congruence, monotonicity, and induced-subgraph embeddings -/

section Functoriality

variable {V W V₁ V₂ W₁ W₂ : Type*}

/-- Bijection inversion equivalence `(V ≃ W) ≃ (W ≃ V)`. -/
def friendsAndStrangersSymmEquiv (V W : Type*) : (V ≃ W) ≃ (W ≃ V) where
  toFun := Equiv.symm
  invFun := Equiv.symm
  left_inv _ := Equiv.symm_symm _
  right_inv _ := Equiv.symm_symm _

lemma friendsAndStrangersSymmEquiv_def (V W : Type*) :
    (friendsAndStrangersSymmEquiv V W : (V ≃ W) → (W ≃ V)) = Equiv.symm := by rfl

@[simp, grind =]
lemma friendsAndStrangersSymmEquiv_apply (σ : V ≃ W) :
    friendsAndStrangersSymmEquiv V W σ = σ.symm := by rfl

@[simp, grind =]
lemma friendsAndStrangersSymmEquiv_symm_apply (τ : W ≃ V) :
    (friendsAndStrangersSymmEquiv V W).symm τ = τ.symm := by rfl

private lemma friendsAndStrangers_adj_symm_of_adj {X : SimpleGraph V} {Y : SimpleGraph W}
    {σ₁ σ₂ : V ≃ W} (h : (friendsAndStrangers X Y).Adj σ₁ σ₂) :
    (friendsAndStrangers Y X).Adj σ₁.symm σ₂.symm := by
  obtain ⟨u, v, hX, hY, huv, hvu, hrest⟩ := h
  refine ⟨σ₁ u, σ₁ v, hY, by simpa using hX, ?_, ?_, ?_⟩
  · exact σ₂.symm_apply_eq.mpr hvu.symm |>.trans (σ₁.symm_apply_apply v).symm
  · exact σ₂.symm_apply_eq.mpr huv.symm |>.trans (σ₁.symm_apply_apply u).symm
  · intro w hwa hwb
    have hzu : σ₁.symm w ≠ u := fun hEq ↦ hwa (σ₁.symm_apply_eq.mp hEq)
    have hzv : σ₁.symm w ≠ v := fun hEq ↦ hwb (σ₁.symm_apply_eq.mp hEq)
    exact σ₂.symm_apply_eq.mpr ((hrest (σ₁.symm w) hzu hzv).trans (σ₁.apply_symm_apply w)).symm

/-- Position–person symmetry isomorphism: `friendsAndStrangers X Y ≃g friendsAndStrangers Y X`
sending `σ ↦ σ.symm`. -/
def friendsAndStrangersSymmIso (X : SimpleGraph V) (Y : SimpleGraph W) :
    friendsAndStrangers X Y ≃g friendsAndStrangers Y X where
  toEquiv := friendsAndStrangersSymmEquiv V W
  map_rel_iff' := by
    exact ⟨friendsAndStrangers_adj_symm_of_adj, fun h ↦ by
      simpa only [friendsAndStrangersSymmEquiv_apply, Equiv.symm_symm] using
        friendsAndStrangers_adj_symm_of_adj h⟩

lemma friendsAndStrangersSymmIso_def (X : SimpleGraph V) (Y : SimpleGraph W) :
    (friendsAndStrangersSymmIso X Y).toEquiv = friendsAndStrangersSymmEquiv V W := by rfl

@[simp, grind =]
lemma friendsAndStrangersSymmIso_apply (X : SimpleGraph V) (Y : SimpleGraph W) (σ : V ≃ W) :
    friendsAndStrangersSymmIso X Y σ = σ.symm := by rfl

@[simp, grind =]
lemma friendsAndStrangersSymmIso_symm_apply (X : SimpleGraph V) (Y : SimpleGraph W) (τ : W ≃ V) :
    (friendsAndStrangersSymmIso X Y).symm τ = τ.symm := by rfl

private lemma friendsAndStrangers_adj_congr {X₁ : SimpleGraph V₁} {X₂ : SimpleGraph V₂}
    {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂} (φ : X₁ ≃g X₂) (ψ : Y₁ ≃g Y₂)
    {σ₁ σ₂ : V₁ ≃ W₁} (h : (friendsAndStrangers X₁ Y₁).Adj σ₁ σ₂) :
    (friendsAndStrangers X₂ Y₂).Adj
      (Equiv.equivCongr φ.toEquiv ψ.toEquiv σ₁)
      (Equiv.equivCongr φ.toEquiv ψ.toEquiv σ₂) := by
  obtain ⟨u, v, hX, hY, huv, hvu, hrest⟩ := h
  have hφ : ∀ z : V₁, φ.toEquiv.symm (φ z) = z := fun z ↦ φ.symm_apply_apply z
  refine ⟨φ u, φ v, φ.map_adj_iff.mpr hX, ?_, ?_, ?_, ?_⟩
  · simp [Equiv.equivCongr, hφ, ψ.map_adj_iff.mpr hY]
  · simp [Equiv.equivCongr, hφ, huv]
  · simp [Equiv.equivCongr, hφ, hvu]
  · intro z hzu hzv
    have hφu : φ.toEquiv.symm z ≠ u := fun hEq ↦ hzu (φ.toEquiv.symm_apply_eq.mp hEq)
    have hφv : φ.toEquiv.symm z ≠ v := fun hEq ↦ hzv (φ.toEquiv.symm_apply_eq.mp hEq)
    simp [Equiv.equivCongr, hrest (φ.toEquiv.symm z) hφu hφv]

/-- Functoriality of `friendsAndStrangers` along graph isomorphisms `φ : X₁ ≃g X₂` and
`ψ : Y₁ ≃g Y₂`. -/
def friendsAndStrangersCongr {X₁ : SimpleGraph V₁} {X₂ : SimpleGraph V₂}
    {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂} (φ : X₁ ≃g X₂) (ψ : Y₁ ≃g Y₂) :
    friendsAndStrangers X₁ Y₁ ≃g friendsAndStrangers X₂ Y₂ where
  toEquiv := Equiv.equivCongr φ.toEquiv ψ.toEquiv
  map_rel_iff' := by
    intro σ₁ σ₂
    refine ⟨fun h ↦ ?_, friendsAndStrangers_adj_congr φ ψ⟩
    have h' := friendsAndStrangers_adj_congr φ.symm ψ.symm h
    have hc : ∀ σ : V₁ ≃ W₁, Equiv.equivCongr φ.symm.toEquiv ψ.symm.toEquiv
        (Equiv.equivCongr φ.toEquiv ψ.toEquiv σ) = σ := by
      intro σ
      ext x
      change ψ.toEquiv.symm (ψ.toEquiv (σ (φ.toEquiv.symm (φ.toEquiv x)))) = σ x
      rw [φ.toEquiv.symm_apply_apply, ψ.toEquiv.symm_apply_apply]
    simpa [hc] using h'

lemma friendsAndStrangersCongr_def {X₁ : SimpleGraph V₁} {X₂ : SimpleGraph V₂}
    {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂} (φ : X₁ ≃g X₂) (ψ : Y₁ ≃g Y₂) :
    (friendsAndStrangersCongr φ ψ).toEquiv = Equiv.equivCongr φ.toEquiv ψ.toEquiv := by rfl

@[simp, grind =]
lemma friendsAndStrangersCongr_apply {X₁ : SimpleGraph V₁} {X₂ : SimpleGraph V₂}
    {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂} (φ : X₁ ≃g X₂) (ψ : Y₁ ≃g Y₂) (σ : V₁ ≃ W₁) :
    friendsAndStrangersCongr φ ψ σ = (φ.toEquiv.symm.trans σ).trans ψ.toEquiv := by rfl

@[simp, grind =]
lemma friendsAndStrangersCongr_symm_apply {X₁ : SimpleGraph V₁} {X₂ : SimpleGraph V₂}
    {Y₁ : SimpleGraph W₁} {Y₂ : SimpleGraph W₂} (φ : X₁ ≃g X₂) (ψ : Y₁ ≃g Y₂) (τ : V₂ ≃ W₂) :
    (friendsAndStrangersCongr φ ψ).symm τ = (φ.toEquiv.trans τ).trans ψ.toEquiv.symm := by rfl

/-- Monotonicity of `friendsAndStrangers` in both graph arguments. -/
@[gcongr, mono]
theorem friendsAndStrangers_mono {X₁ X₂ : SimpleGraph V} {Y₁ Y₂ : SimpleGraph W}
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    friendsAndStrangers X₁ Y₁ ≤ friendsAndStrangers X₂ Y₂ := by
  rintro σ₁ σ₂ ⟨u, v, hXu, hYu, hrest⟩
  exact ⟨u, v, hX hXu, hY hYu, hrest⟩

/-- Extending bijections `τ : s ≃ t` by a fixed complement bijection
`σ₀ : {v : V // v ∉ s} ≃ {w : W // w ∉ t}` gives a graph embedding from
`friendsAndStrangers (X.induce s) (Y.induce t)` into `friendsAndStrangers X Y`. -/
noncomputable def friendsAndStrangersInduceEmb (X : SimpleGraph V) (Y : SimpleGraph W)
    {s : Set V} {t : Set W} (σ₀ : {v : V // v ∉ s} ≃ {w : W // w ∉ t}) :
    friendsAndStrangers (X.induce s) (Y.induce t) ↪g friendsAndStrangers X Y := by
  classical
  let extend : (s ≃ t) → (V ≃ W) := fun τ ↦
    { toFun := fun v ↦ if hv : v ∈ s then (τ ⟨v, hv⟩ : W) else (σ₀ ⟨v, hv⟩ : W)
      invFun := fun w ↦ if hw : w ∈ t then (τ.symm ⟨w, hw⟩ : V) else (σ₀.symm ⟨w, hw⟩ : V)
      left_inv := fun v ↦ by
        by_cases hv : v ∈ s
        · simp [hv, (τ ⟨v, hv⟩).2]
        · simp [hv, (σ₀ ⟨v, hv⟩).2]
      right_inv := fun w ↦ by
        by_cases hw : w ∈ t
        · simp [hw, (τ.symm ⟨w, hw⟩).2]
        · simp [hw, (σ₀.symm ⟨w, hw⟩).2] }
  have hm : ∀ (τ : s ≃ t) {v : V} (hv : v ∈ s), extend τ v = τ ⟨v, hv⟩ :=
    fun τ v hv ↦ by simp [extend, hv]
  have hnm : ∀ (τ : s ≃ t) {v : V} (hv : v ∉ s), extend τ v = σ₀ ⟨v, hv⟩ :=
    fun τ v hv ↦ by simp [extend, hv]
  exact
    { toFun := extend
      inj' := fun τ₁ τ₂ h ↦ by
        ext ⟨v, hv⟩
        have hv' := congrArg (fun e : V ≃ W ↦ e v) h
        simpa [hm _ hv] using hv'
      map_rel_iff' := by
        intro τ₁ τ₂
        change (friendsAndStrangers X Y).Adj (extend τ₁) (extend τ₂) ↔
          (friendsAndStrangers (X.induce s) (Y.induce t)).Adj τ₁ τ₂
        constructor
        · rintro ⟨u, v, hX, hY, huv, hvu, hrest⟩
          have hu : u ∈ s := by
            by_contra hu'
            have h1 : extend τ₁ u = extend τ₁ v := by
              rw [hnm τ₁ hu', ← hnm τ₂ hu']; exact huv
            exact hX.ne ((extend τ₁).injective h1)
          have hv : v ∈ s := by
            by_contra hv'
            have h1 : extend τ₁ v = extend τ₁ u := by
              rw [hnm τ₁ hv', ← hnm τ₂ hv']; exact hvu
            exact hX.ne ((extend τ₁).injective h1).symm
          refine ⟨⟨u, hu⟩, ⟨v, hv⟩, hX, ?_, ?_, ?_, ?_⟩
          · simpa [induce_adj, hm τ₁ hu, hm τ₁ hv] using hY
          · exact Subtype.ext <| by simpa [hm τ₂ hu, hm τ₁ hv] using huv
          · exact Subtype.ext <| by simpa [hm τ₂ hv, hm τ₁ hu] using hvu
          · intro z hzu hzv
            apply Subtype.ext
            simpa [hm τ₂ z.2, hm τ₁ z.2] using
              hrest z.1 (fun h ↦ hzu (Subtype.ext h)) (fun h ↦ hzv (Subtype.ext h))
        · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, hX, hY, huv, hvu, hrest⟩
          refine ⟨u, v, hX, ?_, ?_, ?_, ?_⟩
          · simpa [hm τ₁ hu, hm τ₁ hv] using hY
          · simpa [hm τ₂ hu, hm τ₁ hv] using congrArg Subtype.val huv
          · simpa [hm τ₂ hv, hm τ₁ hu] using congrArg Subtype.val hvu
          · intro z hzu hzv
            by_cases hz : z ∈ s
            · have hz1 : (⟨z, hz⟩ : s) ≠ ⟨u, hu⟩ := fun h ↦ hzu (congrArg Subtype.val h)
              have hz2 : (⟨z, hz⟩ : s) ≠ ⟨v, hv⟩ := fun h ↦ hzv (congrArg Subtype.val h)
              simpa [hm τ₂ hz, hm τ₁ hz] using congrArg Subtype.val (hrest ⟨z, hz⟩ hz1 hz2)
            · simp [hnm _ hz] }

@[simp, grind =]
lemma friendsAndStrangersInduceEmb_apply_mem (X : SimpleGraph V) (Y : SimpleGraph W)
    {s : Set V} {t : Set W} (σ₀ : {v : V // v ∉ s} ≃ {w : W // w ∉ t}) (τ : s ≃ t)
    {v : V} (hv : v ∈ s) :
    friendsAndStrangersInduceEmb X Y σ₀ τ v = τ ⟨v, hv⟩ := by
  classical
  change (if h : v ∈ s then (τ ⟨v, h⟩ : W) else (σ₀ ⟨v, h⟩ : W)) = _
  simp [hv]

@[simp, grind =]
lemma friendsAndStrangersInduceEmb_apply_notMem (X : SimpleGraph V) (Y : SimpleGraph W)
    {s : Set V} {t : Set W} (σ₀ : {v : V // v ∉ s} ≃ {w : W // w ∉ t}) (τ : s ≃ t)
    {v : V} (hv : v ∉ s) :
    friendsAndStrangersInduceEmb X Y σ₀ τ v = σ₀ ⟨v, hv⟩ := by
  classical
  change (if h : v ∈ s then (τ ⟨v, h⟩ : W) else (σ₀ ⟨v, h⟩ : W)) = _
  simp [hv]

lemma friendsAndStrangersInduceEmb_def (X : SimpleGraph V) (Y : SimpleGraph W)
    {s : Set V} {t : Set W} (σ₀ : {v : V // v ∉ s} ≃ {w : W // w ∉ t}) (τ : s ≃ t)
    [DecidablePred (· ∈ s)] (v : V) :
    friendsAndStrangersInduceEmb X Y σ₀ τ v =
      if hv : v ∈ s then (τ ⟨v, hv⟩ : W) else (σ₀ ⟨v, hv⟩ : W) := by
  by_cases hv : v ∈ s
  · simp [hv]
  · simp [hv]

@[simp, grind =]
lemma friendsAndStrangersInduceEmb_symm_apply_mem (X : SimpleGraph V) (Y : SimpleGraph W)
    {s : Set V} {t : Set W} (σ₀ : {v : V // v ∉ s} ≃ {w : W // w ∉ t}) (τ : s ≃ t)
    {w : W} (hw : w ∈ t) :
    (friendsAndStrangersInduceEmb X Y σ₀ τ).symm w = τ.symm ⟨w, hw⟩ := by
  classical
  change (if h : w ∈ t then (τ.symm ⟨w, h⟩ : V) else (σ₀.symm ⟨w, h⟩ : V)) = _
  simp [hw]

@[simp, grind =]
lemma friendsAndStrangersInduceEmb_symm_apply_notMem (X : SimpleGraph V) (Y : SimpleGraph W)
    {s : Set V} {t : Set W} (σ₀ : {v : V // v ∉ s} ≃ {w : W // w ∉ t}) (τ : s ≃ t)
    {w : W} (hw : w ∉ t) :
    (friendsAndStrangersInduceEmb X Y σ₀ τ).symm w = σ₀.symm ⟨w, hw⟩ := by
  classical
  change (if h : w ∈ t then (τ.symm ⟨w, h⟩ : V) else (σ₀.symm ⟨w, h⟩ : V)) = _
  simp [hw]

end Functoriality

/-! ### Bipartiteness, closed-walk parity, and component reachability -/

section BipartiteAndReachable

variable {V W : Type*}

/-- Every finite friends-and-strangers graph is `2`-colorable (bipartite), using the parity of
`σ.trans σ₀.symm` relative to a base bijection `σ₀ : V ≃ W`. -/
theorem friendsAndStrangers_colorable_two [Finite V]
    (X : SimpleGraph V) (Y : SimpleGraph W) :
    (friendsAndStrangers X Y).Colorable 2 := by
  classical
  rcases isEmpty_or_nonempty (V ≃ W) with _ | hne
  · exact Colorable.of_isEmpty 2
  · obtain ⟨σ₀⟩ := hne
    have := Fintype.ofFinite V
    refine ⟨Coloring.mk
      (fun σ : V ≃ W ↦ if Equiv.Perm.sign (σ.trans σ₀.symm) = 1 then (0 : Fin 2) else 1) ?_⟩
    intro σ₁ σ₂ hadj
    obtain ⟨u, v, hX, _, hEq⟩ := friendsAndStrangers_adj_swap_iff.mp hadj
    have htrans : σ₂.trans σ₀.symm = (Equiv.swap u v).trans (σ₁.trans σ₀.symm) := by
      rw [hEq]; ext x; rfl
    have hsign : Equiv.Perm.sign (σ₂.trans σ₀.symm) = -Equiv.Perm.sign (σ₁.trans σ₀.symm) := by
      rw [htrans, Equiv.Perm.sign_trans, Equiv.Perm.sign_swap hX.ne]; simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign (σ₁.trans σ₀.symm)) with h1 | h1 <;>
      simp [hsign, h1]

private lemma exists_finset_walk_support_fixed {X : SimpleGraph V} {Y : SimpleGraph W} :
    ∀ {σ₁ σ₂ : V ≃ W} (p : (friendsAndStrangers X Y).Walk σ₁ σ₂),
      ∃ S : Finset V, ∀ σ ∈ p.support, ∀ z ∉ S, σ z = σ₁ z
  | _, _, .nil => ⟨∅, fun σ hσ z _ ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hσ; rw [hσ]⟩
  | _, _, .cons h p => by
      classical
      obtain ⟨u, v, _, _, _, _, hrest⟩ := friendsAndStrangers_adj.mp h
      obtain ⟨S', hS'⟩ := exists_finset_walk_support_fixed p
      refine ⟨insert u (insert v S'), fun σ hσ z hz ↦ ?_⟩
      simp only [Finset.mem_insert, not_or] at hz
      rcases List.mem_cons.mp hσ with rfl | hmem
      · rfl
      · exact (hS' σ hmem z hz.2.2).trans (hrest z hz.1 hz.2.1)

private noncomputable def restrictEquivToFinset (S : Finset V) (σ₀ σ : V ≃ W)
    (hfix : ∀ z ∉ S, σ z = σ₀ z) : (S : Set V) ≃ σ₀ '' (S : Set V) where
  toFun v := ⟨σ v.1, by
    by_contra hmem
    have hw : σ₀ (σ₀.symm (σ v.1)) = σ v.1 := σ₀.apply_symm_apply (σ v.1)
    have hnot : σ₀.symm (σ v.1) ∉ S := fun hs ↦ hmem ⟨_, hs, hw⟩
    have heq : σ (σ₀.symm (σ v.1)) = σ v.1 := (hfix _ hnot).trans hw
    exact hnot ((σ.injective heq).symm ▸ v.2)⟩
  invFun w := ⟨σ.symm w.1, by
    obtain ⟨x, hx, hxw⟩ := w.2
    by_contra hns
    have h1x := hfix _ hns
    rw [σ.apply_symm_apply, ← hxw] at h1x
    have hmem : σ.symm w.1 ∈ S := by
      rw [← hxw, ← σ₀.injective h1x]
      exact hx
    exact hns hmem⟩
  left_inv v := Subtype.ext (σ.symm_apply_apply v.1)
  right_inv w := Subtype.ext (σ.apply_symm_apply w.1)

private lemma exists_walk_induce_of_fix {X : SimpleGraph V} {Y : SimpleGraph W}
    (S : Finset V) (σ₀ : V ≃ W) :
    ∀ {σ₁ σ₂ : V ≃ W} (p : (friendsAndStrangers X Y).Walk σ₁ σ₂),
      (∀ σ ∈ p.support, ∀ z ∉ S, σ z = σ₀ z) →
      ∀ (τ₁ τ₂ : (S : Set V) ≃ σ₀ '' (S : Set V)),
        (∀ x : (S : Set V), (τ₁ x : W) = σ₁ x.1) →
        (∀ x : (S : Set V), (τ₂ x : W) = σ₂ x.1) →
        ∃ q : (friendsAndStrangers (X.induce (S : Set V))
          (Y.induce (σ₀ '' (S : Set V)))).Walk τ₁ τ₂, q.length = p.length
  | σ₁, _, .nil, _, τ₁, τ₂, h1, h2 => by
      have heq : τ₁ = τ₂ := Equiv.ext fun x ↦ Subtype.ext ((h1 x).trans (h2 x).symm)
      subst heq
      exact ⟨.nil, rfl⟩
  | σ₁, σ₃, .cons (v := σ₂) h p, hfix, τ₁, τ₃, h1, h3 => by
      have hp_fix : ∀ σ ∈ p.support, ∀ z ∉ S, σ z = σ₀ z :=
        fun σ hσ ↦ hfix σ (List.mem_cons_of_mem _ hσ)
      have hfix1 : ∀ z ∉ S, σ₁ z = σ₀ z := hfix σ₁ (Walk.start_mem_support _)
      have hfix2 : ∀ z ∉ S, σ₂ z = σ₀ z := hp_fix σ₂ (Walk.start_mem_support _)
      let τ₂ := restrictEquivToFinset S σ₀ σ₂ hfix2
      obtain ⟨q, hq⟩ := exists_walk_induce_of_fix S σ₀ p hp_fix τ₂ τ₃ (fun _ ↦ rfl) h3
      obtain ⟨u, v, hX, hY, huv, hvu, hrest⟩ := friendsAndStrangers_adj.mp h
      have hu : u ∈ S := by
        by_contra hu'
        have hσ : σ₁ u = σ₁ v := ((hfix1 u hu').trans (hfix2 u hu').symm).trans huv
        exact hX.ne (σ₁.injective hσ)
      have hv : v ∈ S := by
        by_contra hv'
        have hσ : σ₁ v = σ₁ u := ((hfix1 v hv').trans (hfix2 v hv').symm).trans hvu
        exact hX.ne (σ₁.injective hσ).symm
      have hadj : (friendsAndStrangers (X.induce (S : Set V))
          (Y.induce (σ₀ '' (S : Set V)))).Adj τ₁ τ₂ := by
        refine ⟨⟨u, hu⟩, ⟨v, hv⟩, hX, ?_, ?_, ?_, ?_⟩
        · simpa [induce_adj, h1 ⟨u, hu⟩, h1 ⟨v, hv⟩] using hY
        · exact Subtype.ext ((h1 ⟨v, hv⟩).trans huv.symm).symm
        · exact Subtype.ext ((h1 ⟨u, hu⟩).trans hvu.symm).symm
        · intro z hzu hzv
          apply Subtype.ext
          exact (hrest z.1 (fun heq ↦ hzu (Subtype.ext heq))
            (fun heq ↦ hzv (Subtype.ext heq))).trans (h1 z).symm
      exact ⟨.cons hadj q, by simp [hq]⟩

/-- Every closed walk in `friendsAndStrangers X Y` has even length (without finiteness
hypotheses on `V` or `W`). -/
theorem even_length_walk_friendsAndStrangers {X : SimpleGraph V} {Y : SimpleGraph W}
    {σ : V ≃ W} (p : (friendsAndStrangers X Y).Walk σ σ) : Even p.length := by
  obtain ⟨S, hfix⟩ := exists_finset_walk_support_fixed p
  let τ := restrictEquivToFinset S σ σ (fun _ _ ↦ rfl)
  obtain ⟨q, hq⟩ := exists_walk_induce_of_fix S σ p hfix τ τ (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [← hq]
  have : Finite (S : Set V) := S.finite_toSet.to_subtype
  exact isBipartite_iff_forall_walk_even_length.mp
    (friendsAndStrangers_colorable_two (X.induce (S : Set V)) (Y.induce (σ '' (S : Set V))))
    τ q

private lemma adj_apply_reachable {X : SimpleGraph V} {Y : SimpleGraph W}
    {σ₁ σ₂ : V ≃ W} (h : (friendsAndStrangers X Y).Adj σ₁ σ₂) (z : V) :
    Y.Reachable (σ₁ z) (σ₂ z) := by
  classical
  obtain ⟨u, v, _, hY, huv, hvu, hrest⟩ := h
  by_cases hzu : z = u
  · rw [hzu, huv]; exact hY.reachable
  · by_cases hzv : z = v
    · rw [hzv, hvu]; exact hY.symm.reachable
    · rw [hrest z hzu hzv]

/-- Friendly reachability preserves the connected component of each person in `Y`: if `σ`
reaches `τ` in `friendsAndStrangers X Y`, then `σ v` and `τ v` are reachable in `Y`. -/
theorem Reachable.reachable_apply {X : SimpleGraph V} {Y : SimpleGraph W} {σ τ : V ≃ W}
    (h : (friendsAndStrangers X Y).Reachable σ τ) (v : V) :
    Y.Reachable (σ v) (τ v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (adj_apply_reachable hadj _).trans ih

/-- Friendly reachability preserves the connected component of each position in `X`: if `σ`
reaches `τ` in `friendsAndStrangers X Y`, then `σ.symm w` and `τ.symm w` are reachable in `X`. -/
theorem Reachable.reachable_symm_apply {X : SimpleGraph V} {Y : SimpleGraph W} {σ τ : V ≃ W}
    (h : (friendsAndStrangers X Y).Reachable σ τ) (w : W) :
    X.Reachable (σ.symm w) (τ.symm w) :=
  Reachable.reachable_apply (h.map (friendsAndStrangersSymmIso X Y).toHom) w

end BipartiteAndReachable

/-! ### Disconnectedness and cut-vertex obstructions -/

section ConnectivityObstructions

variable {V W : Type*}

private lemma not_preconnected_friendsAndStrangers_of_not_preconnected_right
    {X : SimpleGraph V} {Y : SimpleGraph W} (e : V ≃ W) (hY : ¬ Y.Preconnected) :
    ¬ (friendsAndStrangers X Y).Preconnected := by
  classical
  intro hconn
  rw [Preconnected] at hY
  push Not at hY
  obtain ⟨a, b, hab⟩ := hY
  let τ : V ≃ W := e.trans (Equiv.swap a b)
  have hreach := Reachable.reachable_apply (hconn e τ) (e.symm a)
  have h1 : e (e.symm a) = a := e.apply_symm_apply a
  have h2 : τ (e.symm a) = b := by simp [τ]
  rw [h1, h2] at hreach
  exact hab hreach

/-- If `V ≃ W` is nonempty and either `X` or `Y` is not preconnected, then
`friendsAndStrangers X Y` is not preconnected. -/
theorem not_preconnected_friendsAndStrangers_of_not_preconnected
    {X : SimpleGraph V} {Y : SimpleGraph W} (hbij : Nonempty (V ≃ W))
    (hXY : ¬ X.Preconnected ∨ ¬ Y.Preconnected) :
    ¬ (friendsAndStrangers X Y).Preconnected := by
  obtain ⟨e⟩ := hbij
  rcases hXY with hX | hY
  · intro hconn
    have hconn' := (friendsAndStrangersSymmIso X Y).preconnected_iff.mp hconn
    exact not_preconnected_friendsAndStrangers_of_not_preconnected_right e.symm hX hconn'
  · exact not_preconnected_friendsAndStrangers_of_not_preconnected_right e hY

/-- On nonempty vertex types `V` and `W`, if either `X` or `Y` is disconnected, then
`friendsAndStrangers X Y` is disconnected. -/
theorem not_connected_friendsAndStrangers_of_not_connected [Nonempty V] [Nonempty W]
    {X : SimpleGraph V} {Y : SimpleGraph W} (hXY : ¬ X.Connected ∨ ¬ Y.Connected) :
    ¬ (friendsAndStrangers X Y).Connected := by
  intro hconn
  have hXY' : ¬ X.Preconnected ∨ ¬ Y.Preconnected := by
    rcases hXY with hX | hY
    · exact Or.inl fun hp ↦ hX ⟨hp⟩
    · exact Or.inr fun hp ↦ hY ⟨hp⟩
  exact not_preconnected_friendsAndStrangers_of_not_preconnected hconn.nonempty hXY'
    hconn.preconnected

private lemma cut_partition_of_isCutVertex {U : Type*} {G : SimpleGraph U} {z₀ : U}
    (hz₀ : G.IsCutVertex z₀) :
    ∃ A B : Set U, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = {z : U | z ≠ z₀} ∧
      (∀ a ∈ A, ∀ z : U, G.Adj a z → z ∈ A ∨ z = z₀) := by
  obtain ⟨u, v, hu, hv, _, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hz₀
  let S : Set U := {z | z ≠ z₀}
  let A : Set U := {z | ∃ hz : z ∈ S, (G.induce S).Reachable ⟨u, hu⟩ ⟨z, hz⟩}
  let B : Set U := S \ A
  refine ⟨A, B, ⟨u, hu, Reachable.refl _⟩, ⟨v, hv, ?_⟩, disjoint_sdiff_self_right, ?_, ?_⟩
  · rintro ⟨_, ⟨p⟩⟩
    have hp : z₀ ∈ p.support.map (Embedding.induce S).toHom :=
      Walk.support_map (Embedding.induce S).toHom p ▸ hall (p.map (Embedding.induce S).toHom)
    rw [List.mem_map] at hp
    obtain ⟨z, _, hz⟩ := hp
    exact z.2 hz
  · exact Set.union_sdiff_cancel fun z hz ↦ hz.1
  · rintro a ⟨_, ha⟩ z haz
    by_cases hz₀' : z = z₀
    · exact Or.inr hz₀'
    · exact Or.inl ⟨hz₀', ha.trans (Adj.reachable haz)⟩

private lemma cut_inv_step {X : SimpleGraph V} {Y : SimpleGraph W}
    {x₀ : V} {A B : Set V}
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = {x : V | x ≠ x₀})
    {y₀ : W} {C : Set W}
    (hC_closed : ∀ c ∈ C, ∀ w : W, Y.Adj c w → w ∈ C ∨ w = y₀)
    (hA_closed : ∀ a ∈ A, ∀ z : V, X.Adj a z → z ∈ A ∨ z = x₀)
    {σ τ : V ≃ W} (hadj : (friendsAndStrangers X Y).Adj σ τ)
    (hInv : (∀ a ∈ A, σ a ∈ C ∪ {y₀}) ∧ (σ.symm y₀ ∈ A → σ x₀ ∈ C)) :
    (∀ a ∈ A, τ a ∈ C ∪ {y₀}) ∧ (τ.symm y₀ ∈ A → τ x₀ ∈ C) := by
  classical
  have hx₀A : x₀ ∉ A := fun hx ↦ by
    have h : x₀ ∈ A ∪ B := Or.inl hx
    rw [hAB_union] at h
    exact h rfl
  have step_Ax₀ : ∀ u v : V, Y.Adj (σ u) (σ v) →
      τ u = σ v → τ v = σ u → (∀ z : V, z ≠ u → z ≠ v → τ z = σ z) →
      u ∈ A → v = x₀ →
      (∀ a ∈ A, τ a ∈ C ∪ {y₀}) ∧ (τ.symm y₀ ∈ A → τ x₀ ∈ C) := by
    intro u v hY huv hvu hrest huA rfl
    by_cases hpre : σ.symm y₀ ∈ A
    · refine ⟨fun a ha ↦ ?_, fun hτpre ↦ ?_⟩
      · by_cases hau : a = u
        · rw [hau, huv]; exact Or.inl (hInv.2 hpre)
        · rw [hrest a hau (fun hEq ↦ hx₀A (hEq ▸ ha))]; exact hInv.1 a ha
      · have hσu_ne : σ u ≠ y₀ := fun hEq ↦ hx₀A <|
          (τ.symm_apply_eq.mpr (hvu.trans hEq).symm) ▸ hτpre
        rw [hvu]; exact (hInv.1 u huA).resolve_right hσu_ne
    · have hσA_C : ∀ a ∈ A, σ a ∈ C := fun a ha ↦
        (hInv.1 a ha).resolve_right fun hEq ↦ hpre (σ.symm_apply_eq.mpr hEq.symm ▸ ha)
      refine ⟨fun a ha ↦ ?_, fun _ ↦ ?_⟩
      · by_cases hau : a = u
        · rw [hau, huv]; exact hC_closed (σ u) (hσA_C u huA) (σ v) hY
        · rw [hrest a hau (fun hEq ↦ hx₀A (hEq ▸ ha))]; exact Or.inl (hσA_C a ha)
      · rw [hvu]; exact hσA_C u huA
  have step_Bx₀ : ∀ u v : V, Y.Adj (σ u) (σ v) →
      τ u = σ v → τ v = σ u → (∀ z : V, z ≠ u → z ≠ v → τ z = σ z) →
      u = x₀ → v ∈ B →
      (∀ a ∈ A, τ a ∈ C ∪ {y₀}) ∧ (τ.symm y₀ ∈ A → τ x₀ ∈ C) := by
    intro u v hY huv _ hrest rfl hvB
    have hvA' : v ∉ A := fun hvA ↦ hAB_disj.le_bot ⟨hvA, hvB⟩
    refine ⟨fun a ha ↦ ?_, fun hτpre ↦ ?_⟩
    · rw [hrest a (fun h ↦ hx₀A (h ▸ ha)) (fun h ↦ hvA' (h ▸ ha))]; exact hInv.1 a ha
    · have hσpre : σ.symm y₀ ∈ A := by
        have ha1 : τ.symm y₀ ≠ u := fun h ↦ hx₀A (h ▸ hτpre)
        have ha2 : τ.symm y₀ ≠ v := fun h ↦ hvA' (h ▸ hτpre)
        have heq : σ (τ.symm y₀) = y₀ := by rw [← hrest _ ha1 ha2, τ.apply_symm_apply]
        exact (σ.symm_apply_eq.mpr heq.symm) ▸ hτpre
      have hσv_ne : σ v ≠ y₀ := fun hEq ↦ hvA' ((σ.symm_apply_eq.mpr hEq.symm) ▸ hσpre)
      rw [huv]; exact (hC_closed (σ u) (hInv.2 hσpre) (σ v) hY).resolve_right hσv_ne
  obtain ⟨u, v, hX, hY, huv, hvu, hrest⟩ := friendsAndStrangers_adj.mp hadj
  have hmem : ∀ x : V, x ∈ A ∨ x = x₀ ∨ x ∈ B := fun x ↦ by
    by_cases hx : x = x₀
    · exact Or.inr (Or.inl hx)
    · exact (show x ∈ A ∪ B by rw [hAB_union]; exact hx).elim Or.inl (Or.inr ∘ Or.inr)
  rcases hmem u with huA | rfl | huB <;> rcases hmem v with hvA | rfl | hvB
  · refine ⟨fun a ha ↦ ?_, fun hτpre ↦ ?_⟩
    · by_cases hau : a = u
      · rw [hau, huv]; exact hInv.1 v hvA
      · by_cases hav : a = v
        · rw [hav, hvu]; exact hInv.1 u huA
        · rw [hrest a hau hav]; exact hInv.1 a ha
    · rw [hrest x₀ (fun h ↦ hx₀A (h ▸ huA)) (fun h ↦ hx₀A (h ▸ hvA))]
      apply hInv.2
      by_cases htu : τ.symm y₀ = u
      · have heq : σ v = y₀ := by rw [← huv, ← htu, τ.apply_symm_apply]
        exact (σ.symm_apply_eq.mpr heq.symm) ▸ hvA
      · by_cases htv : τ.symm y₀ = v
        · have heq : σ u = y₀ := by rw [← hvu, ← htv, τ.apply_symm_apply]
          exact (σ.symm_apply_eq.mpr heq.symm) ▸ huA
        · have heq : σ (τ.symm y₀) = y₀ := by rw [← hrest _ htu htv, τ.apply_symm_apply]
          exact (σ.symm_apply_eq.mpr heq.symm) ▸ hτpre
  · exact step_Ax₀ u v hY huv hvu hrest huA rfl
  · rcases hA_closed u huA v hX with hvA | rfl
    · exact (hAB_disj.le_bot ⟨hvA, hvB⟩).elim
    · have hvAB : v ∈ A ∪ B := Or.inr hvB
      rw [hAB_union] at hvAB
      exact (hvAB rfl).elim
  · exact step_Ax₀ v u hY.symm hvu huv (fun z hzv hzu ↦ hrest z hzu hzv) hvA rfl
  · exact (hX.ne rfl).elim
  · exact step_Bx₀ u v hY huv hvu hrest rfl hvB
  · rcases hA_closed v hvA u hX.symm with huA | rfl
    · exact (hAB_disj.le_bot ⟨huA, huB⟩).elim
    · have huAB : u ∈ A ∪ B := Or.inr huB
      rw [hAB_union] at huAB
      exact (huAB rfl).elim
  · exact step_Bx₀ v u hY.symm hvu huv (fun z hzv hzu ↦ hrest z hzu hzv) rfl huB
  · have huA' : u ∉ A := fun huA ↦ hAB_disj.le_bot ⟨huA, huB⟩
    have hvA' : v ∉ A := fun hvA ↦ hAB_disj.le_bot ⟨hvA, hvB⟩
    refine ⟨fun a ha ↦ ?_, fun hτpre ↦ ?_⟩
    · rw [hrest a (fun h ↦ huA' (h ▸ ha)) (fun h ↦ hvA' (h ▸ ha))]; exact hInv.1 a ha
    · have hux₀ : x₀ ≠ u := fun h ↦ by
        have hu : u ∈ A ∪ B := Or.inr huB; rw [hAB_union] at hu; exact hu h.symm
      have hvx₀ : x₀ ≠ v := fun h ↦ by
        have hv : v ∈ A ∪ B := Or.inr hvB; rw [hAB_union] at hv; exact hv h.symm
      rw [hrest x₀ hux₀ hvx₀]
      apply hInv.2
      have heq : σ (τ.symm y₀) = y₀ := by
        rw [← hrest _ (fun h ↦ huA' (h ▸ hτpre)) (fun h ↦ hvA' (h ▸ hτpre)),
          τ.apply_symm_apply]
      exact (σ.symm_apply_eq.mpr heq.symm) ▸ hτpre

private lemma not_connected_friendsAndStrangers_of_cut_partition [Finite V] [Finite W]
    {X : SimpleGraph V} {Y : SimpleGraph W} (e : V ≃ W)
    {x₀ : V} {A B : Set V} (hAne : A.Nonempty)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = {x : V | x ≠ x₀})
    (hA_closed : ∀ a ∈ A, ∀ z : V, X.Adj a z → z ∈ A ∨ z = x₀)
    {y₀ : W} {C D : Set W} (hDne : D.Nonempty)
    (hCD_disj : Disjoint C D) (hCD_union : C ∪ D = {y : W | y ≠ y₀})
    (hC_closed : ∀ c ∈ C, ∀ w : W, Y.Adj c w → w ∈ C ∨ w = y₀)
    (hcard : A.ncard ≤ C.ncard) :
    ¬ (friendsAndStrangers X Y).Connected := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have hAC_le : Fintype.card A ≤ Fintype.card C := by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hcard
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hAC_le
  let C' : Set W := Subtype.val '' Set.range f
  have hinj : Function.Injective (fun a : A ↦ (f a : W)) := fun _ _ h ↦ f.injective (Subtype.ext h)
  have hmemC' : ∀ c : C', c.1 ∈ Set.range (fun a : A ↦ (f a : W)) := fun c ↦ by
    obtain ⟨_, ⟨a, rfl⟩, hca⟩ := c.2
    exact ⟨a, hca⟩
  let hf_emb : A ≃ C' :=
    { toFun := fun a ↦ ⟨(f a : W), f a, ⟨a, rfl⟩, rfl⟩
      invFun := fun c ↦ (Equiv.ofInjective _ hinj).symm ⟨c.1, hmemC' c⟩
      left_inv := fun a ↦ (Equiv.ofInjective _ hinj).symm_apply_apply a
      right_inv := fun c ↦ Subtype.ext <| by
        simpa [Equiv.ofInjective] using congrArg Subtype.val
          ((Equiv.ofInjective (fun a : A ↦ (f a : W)) hinj).apply_symm_apply ⟨c.1, hmemC' c⟩) }
  have hC'_sub : C' ⊆ C := by rintro w ⟨_, ⟨a, rfl⟩, rfl⟩; exact (f a).2
  have hcard_compl : Fintype.card {v : V // v ∉ A} = Fintype.card {w : W // w ∉ C'} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr e,
      Fintype.card_congr hf_emb]
  let g := Fintype.equivOfCardEq hcard_compl
  let σ₁ : V ≃ W :=
    { toFun := fun v ↦ if hv : v ∈ A then (hf_emb ⟨v, hv⟩ : W) else (g ⟨v, hv⟩ : W)
      invFun := fun w ↦ if hw : w ∈ C' then (hf_emb.symm ⟨w, hw⟩ : V) else (g.symm ⟨w, hw⟩ : V)
      left_inv := fun v ↦ by
        by_cases hv : v ∈ A
        · simp [hv, (hf_emb ⟨v, hv⟩).2]
        · simp [hv, (g ⟨v, hv⟩).2]
      right_inv := fun w ↦ by
        by_cases hw : w ∈ C'
        · simp [hw, (hf_emb.symm ⟨w, hw⟩).2]
        · simp [hw, (g.symm ⟨w, hw⟩).2] }
  have hInv₁ : (∀ a ∈ A, σ₁ a ∈ C ∪ {y₀}) ∧ (σ₁.symm y₀ ∈ A → σ₁ x₀ ∈ C) := by
    have hσ₁A : ∀ a ∈ A, σ₁ a ∈ C := fun a ha ↦ by
      have : σ₁ a = (hf_emb ⟨a, ha⟩ : W) := by simp [σ₁, ha]
      exact this ▸ hC'_sub (hf_emb ⟨a, ha⟩).2
    refine ⟨fun a ha ↦ Or.inl (hσ₁A a ha), fun hpre ↦ ?_⟩
    have hy₀C : y₀ ∉ C := fun hy ↦ by
      have hy' : y₀ ∈ C ∪ D := Or.inl hy; rw [hCD_union] at hy'; exact hy' rfl
    exact (hy₀C (by simpa using hσ₁A (σ₁.symm y₀) hpre)).elim
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨d₀, hd₀⟩ := hDne
  let σ₂ : V ≃ W := e.trans (Equiv.swap (e a₀) d₀)
  have hσ₂a₀ : σ₂ a₀ = d₀ := by simp [σ₂]
  have hd₀_not : d₀ ∉ C ∪ {y₀} := by
    rintro (hdC | hy₀)
    · exact hCD_disj.le_bot ⟨hdC, hd₀⟩
    · have : y₀ ∈ C ∪ D := Or.inr (hy₀ ▸ hd₀); rw [hCD_union] at this; exact this rfl
  intro hconn
  obtain ⟨p⟩ := hconn.preconnected σ₁ σ₂
  have hwalk : ∀ {τ₁ τ₂ : V ≃ W}, (friendsAndStrangers X Y).Walk τ₁ τ₂ →
      ((∀ a ∈ A, τ₁ a ∈ C ∪ {y₀}) ∧ (τ₁.symm y₀ ∈ A → τ₁ x₀ ∈ C)) →
      ((∀ a ∈ A, τ₂ a ∈ C ∪ {y₀}) ∧ (τ₂.symm y₀ ∈ A → τ₂ x₀ ∈ C)) := by
    intro τ₁ τ₂ q hq
    induction q with
    | nil => exact hq
    | cons hadj _ ih =>
        exact ih (cut_inv_step hAB_disj hAB_union hC_closed hA_closed hadj hq)
  exact hd₀_not (hσ₂a₀ ▸ (hwalk p hInv₁).1 a₀ ha₀)

/-- If finite graphs `X` and `Y` both possess a cut vertex, then `friendsAndStrangers X Y` is
disconnected (even when `|V| ≠ |W|`, where the vertex set `V ≃ W` is empty). -/
theorem not_connected_friendsAndStrangers_of_isCutVertex [Finite V] [Finite W]
    {X : SimpleGraph V} {Y : SimpleGraph W} {x₀ : V} {y₀ : W}
    (hx₀ : X.IsCutVertex x₀) (hy₀ : Y.IsCutVertex y₀) :
    ¬ (friendsAndStrangers X Y).Connected := by
  intro hconn
  obtain ⟨e⟩ := hconn.nonempty
  obtain ⟨A, B, hAne, hBne, hAB_disj, hAB_union, hA_closed⟩ := cut_partition_of_isCutVertex hx₀
  obtain ⟨C, D, hCne, hDne, hCD_disj, hCD_union, hC_closed⟩ := cut_partition_of_isCutVertex hy₀
  rcases le_or_gt A.ncard C.ncard with hle | hlt
  · exact not_connected_friendsAndStrangers_of_cut_partition e
      hAne hAB_disj hAB_union hA_closed hDne hCD_disj hCD_union hC_closed hle hconn
  · have hconn' := (friendsAndStrangersSymmIso X Y).connected_iff.mp hconn
    exact not_connected_friendsAndStrangers_of_cut_partition e.symm
      hCne hCD_disj hCD_union hC_closed hBne hAB_disj hAB_union hA_closed hlt.le hconn'

end ConnectivityObstructions

/-! ### Complete-graph specialization and exact edge count -/

section EdgeCount

variable {V W : Type*}

/-- Adjacency in `friendsAndStrangers X ⊤` (token swapping on `X`) reduces to transposing along an
edge of `X`. -/
theorem friendsAndStrangers_top_right_adj_iff [DecidableEq V] {X : SimpleGraph V}
    {σ₁ σ₂ : V ≃ W} :
    (friendsAndStrangers X (⊤ : SimpleGraph W)).Adj σ₁ σ₂ ↔
      ∃ u v : V, X.Adj u v ∧ σ₂ = (Equiv.swap u v).trans σ₁ := by
  rw [friendsAndStrangers_adj_swap_iff]
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun hX ↦ ?_
  simp [top_adj, σ₁.injective.ne hX.ne]

/-- Adjacency in `friendsAndStrangers ⊤ Y` reduces to transposing two friends across an edge of
`Y`. -/
theorem friendsAndStrangers_top_left_adj_iff [DecidableEq W] {Y : SimpleGraph W}
    {σ₁ σ₂ : V ≃ W} :
    (friendsAndStrangers (⊤ : SimpleGraph V) Y).Adj σ₁ σ₂ ↔
      ∃ a b : W, Y.Adj a b ∧ σ₂ = σ₁.trans (Equiv.swap a b) := by
  rw [friendsAndStrangers_adj_iff_friendSwap]
  refine exists_congr fun a ↦ exists_congr fun b ↦ and_congr_right fun hY ↦ ?_
  simp [top_adj, σ₁.symm.injective.ne hY.ne]

private noncomputable def fsDartFiberEquiv [DecidableEq V] {X : SimpleGraph V} {Y : SimpleGraph W}
    (d : (friendsAndStrangers X Y).Dart) :
    { p : X.Dart × (V ≃ W) // p.2 = d.fst ∧ Y.Adj (p.2 p.1.fst) (p.2 p.1.snd) ∧
      d.snd = (Equiv.swap p.1.fst p.1.snd).trans p.2 } ≃ Bool := by
  classical
  have hAdj := friendsAndStrangers_adj_swap_iff.mp d.adj
  let u := hAdj.choose
  have huSpec := hAdj.choose_spec
  let v := huSpec.choose
  have hvSpec := huSpec.choose_spec
  have hX : X.Adj u v := hvSpec.1
  have hY : Y.Adj (d.fst u) (d.fst v) := hvSpec.2.1
  have hEq : d.snd = (Equiv.swap u v).trans d.fst := hvSpec.2.2
  have hunique : ∀ d' : X.Dart, d.snd = (Equiv.swap d'.fst d'.snd).trans d.fst →
      d' = ⟨(u, v), hX⟩ ∨ d' = ⟨(v, u), hX.symm⟩ := by
    intro d' hd'
    have hsw : Equiv.swap d'.fst d'.snd = Equiv.swap u v := by
      ext z
      exact d.fst.injective (congrArg (fun e : V ≃ W ↦ e z) (hd'.symm.trans hEq))
    have hmem : ∀ x, x = d'.fst ∨ x = d'.snd ↔ x = u ∨ x = v := fun x ↦ by
      have hx : Equiv.swap d'.fst d'.snd x ≠ x ↔ Equiv.swap u v x ≠ x := by rw [hsw]
      rw [Equiv.swap_apply_ne_self_iff, Equiv.swap_apply_ne_self_iff] at hx
      simpa [d'.fst_ne_snd, hX.ne] using hx
    rcases (hmem d'.fst).mp (Or.inl rfl) with h1 | h1 <;>
      rcases (hmem d'.snd).mp (Or.inr rfl) with h2 | h2
    · exact (d'.fst_ne_snd (h1.trans h2.symm)).elim
    · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
    · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))
    · exact (d'.fst_ne_snd (h1.trans h2.symm)).elim
  have hne_pair : (⟨(v, u), hX.symm⟩ : X.Dart) ≠ ⟨(u, v), hX⟩ :=
    fun hne ↦ hX.ne (congrArg (fun d₀ : X.Dart ↦ d₀.fst) hne).symm
  exact
    { toFun := fun q ↦ decide (q.1.1 = ⟨(u, v), hX⟩)
      invFun := fun b ↦ if b then
          ⟨(⟨(u, v), hX⟩, d.fst), rfl, hY, hEq⟩
        else
          ⟨(⟨(v, u), hX.symm⟩, d.fst), rfl, hY.symm, by rw [Equiv.swap_comm]; exact hEq⟩
      left_inv := by
        rintro ⟨⟨d', σ'⟩, hσ', _, hd'⟩
        dsimp at hσ' hd'
        subst hσ'
        rcases hunique d' hd' with rfl | rfl
        · simp
        · simp [hne_pair]
      right_inv := fun b ↦ by cases b <;> simp [hne_pair] }

private noncomputable def xyDartFiberEquiv {X : SimpleGraph V} {Y : SimpleGraph W}
    (dX : X.Dart) (dY : Y.Dart) :
    { σ : V ≃ W // σ dX.fst = dY.fst ∧ σ dX.snd = dY.snd } ≃
      ({z : V // z ≠ dX.fst ∧ z ≠ dX.snd} ≃ {w : W // w ≠ dY.fst ∧ w ≠ dY.snd}) := by
  classical
  exact
    { toFun := fun ⟨σ, h1, h2⟩ ↦
        { toFun := fun ⟨z, hz1, hz2⟩ ↦ ⟨σ z,
            fun hEq ↦ hz1 (σ.injective (hEq.trans h1.symm)),
            fun hEq ↦ hz2 (σ.injective (hEq.trans h2.symm))⟩
          invFun := fun ⟨w, hw1, hw2⟩ ↦ ⟨σ.symm w,
            fun hEq ↦ hw1 (by rw [← h1, ← hEq, σ.apply_symm_apply]),
            fun hEq ↦ hw2 (by rw [← h2, ← hEq, σ.apply_symm_apply])⟩
          left_inv := fun z ↦ Subtype.ext (σ.symm_apply_apply z.1)
          right_inv := fun w ↦ Subtype.ext (σ.apply_symm_apply w.1) }
      invFun := fun τ ↦
        ⟨{ toFun := fun z ↦ if h1 : z = dX.fst then dY.fst else
              if h2 : z = dX.snd then dY.snd else (τ ⟨z, h1, h2⟩ : W)
           invFun := fun w ↦ if h1 : w = dY.fst then dX.fst else
              if h2 : w = dY.snd then dX.snd else (τ.symm ⟨w, h1, h2⟩ : V)
           left_inv := fun z ↦ by
             by_cases hz1 : z = dX.fst
             · simp [hz1]
             · by_cases hz2 : z = dX.snd
               · simp [hz2, dY.fst_ne_snd.symm]
               · have hτ := (τ ⟨z, hz1, hz2⟩).2
                 simp [hz1, hz2, hτ.1, hτ.2]
           right_inv := fun w ↦ by
             by_cases hw1 : w = dY.fst
             · simp [hw1]
             · by_cases hw2 : w = dY.snd
               · simp [hw2, dX.fst_ne_snd.symm]
               · have hτ := (τ.symm ⟨w, hw1, hw2⟩).2
                 simp [hw1, hw2, hτ.1, hτ.2] },
         by simp, by simp [dX.fst_ne_snd.symm]⟩
      left_inv := by
        rintro ⟨σ, h1, h2⟩
        apply Subtype.ext
        ext z
        by_cases hz1 : z = dX.fst
        · simp [hz1, h1]
        · by_cases hz2 : z = dX.snd
          · simp [hz2, h2]
          · simp [hz1, hz2]
      right_inv := fun τ ↦ by
        ext ⟨z, hz1, hz2⟩
        simp [hz1, hz2] }

/-- Exact edge-count formula for finite friends-and-strangers graphs on equal-size vertex sets:
`(friendsAndStrangers X Y).edgeFinset.card = X.edgeFinset.card * Y.edgeFinset.card * (|V| - 2)!`.
-/
theorem card_edgeFinset_friendsAndStrangers [Fintype V] [Fintype W]
    {X : SimpleGraph V} {Y : SimpleGraph W}
    [Fintype X.edgeSet] [Fintype Y.edgeSet] [Fintype (friendsAndStrangers X Y).edgeSet]
    (hVW : Fintype.card V = Fintype.card W) :
    (friendsAndStrangers X Y).edgeFinset.card =
      X.edgeFinset.card * Y.edgeFinset.card * Nat.factorial (Fintype.card V - 2) := by
  classical
  let T := { p : X.Dart × (V ≃ W) // Y.Adj (p.2 p.1.fst) (p.2 p.1.snd) }
  let eLeft : T ≃ Σ d : (friendsAndStrangers X Y).Dart,
      { p : X.Dart × (V ≃ W) // p.2 = d.fst ∧ Y.Adj (p.2 p.1.fst) (p.2 p.1.snd) ∧
        d.snd = (Equiv.swap p.1.fst p.1.snd).trans p.2 } :=
    { toFun := fun ⟨⟨d, σ⟩, hY⟩ ↦
        ⟨⟨(σ, (Equiv.swap d.fst d.snd).trans σ), friendsAndStrangers_adj_swap σ d.adj hY⟩,
          ⟨(d, σ), rfl, hY, rfl⟩⟩
      invFun := fun ⟨_, ⟨⟨d, σ⟩, _, hY, _⟩⟩ ↦ ⟨(d, σ), hY⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := by
        rintro ⟨⟨⟨σ₁, σ₂⟩, hAdj⟩, ⟨⟨d, σ⟩, h1, hY, hEq⟩⟩
        dsimp at h1 hEq
        cases h1
        cases hEq
        rfl }
  let eRight : T ≃ Σ p : X.Dart × Y.Dart,
      { σ : V ≃ W // σ p.1.fst = p.2.fst ∧ σ p.1.snd = p.2.snd } :=
    { toFun := fun ⟨⟨dX, σ⟩, hY⟩ ↦ ⟨(dX, ⟨(σ dX.fst, σ dX.snd), hY⟩), ⟨σ, rfl, rfl⟩⟩
      invFun := fun ⟨⟨dX, dY⟩, ⟨σ, h1, h2⟩⟩ ↦ ⟨⟨dX, σ⟩, by rw [h1, h2]; exact dY.adj⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := by
        rintro ⟨⟨dX, ⟨⟨a, b⟩, hY⟩⟩, ⟨σ, h1, h2⟩⟩
        dsimp at h1 h2
        subst h1
        subst h2
        rfl }
  have hcardL : Fintype.card T = 2 * Fintype.card (friendsAndStrangers X Y).Dart := by
    rw [Fintype.card_congr eLeft, Fintype.card_sigma]
    simp only [Fintype.card_congr (fsDartFiberEquiv _), Fintype.card_bool, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  have hcardR : Fintype.card T =
      Fintype.card X.Dart * Fintype.card Y.Dart * Nat.factorial (Fintype.card V - 2) := by
    rw [Fintype.card_congr eRight, Fintype.card_sigma]
    have hfib : ∀ p : X.Dart × Y.Dart,
        Fintype.card { σ : V ≃ W // σ p.1.fst = p.2.fst ∧ σ p.1.snd = p.2.snd } =
          Nat.factorial (Fintype.card V - 2) := by
      rintro ⟨dX, dY⟩
      rw [Fintype.card_congr (xyDartFiberEquiv dX dY)]
      have hSV : Fintype.card {z : V // z ≠ dX.fst ∧ z ≠ dX.snd} = Fintype.card V - 2 := by
        have h1 : Fintype.card {z : V // z ∉ ({dX.fst, dX.snd} : Finset V)} =
            Fintype.card V - 2 := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair dX.fst_ne_snd]
        exact (Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ by simp)).trans h1
      have hSW : Fintype.card {w : W // w ≠ dY.fst ∧ w ≠ dY.snd} = Fintype.card V - 2 := by
        have h1 : Fintype.card {w : W // w ∉ ({dY.fst, dY.snd} : Finset W)} =
            Fintype.card W - 2 := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair dY.fst_ne_snd]
        exact (Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ by simp)).trans
          (h1.trans (by rw [hVW]))
      let eSVW := Fintype.equivOfCardEq (hSV.trans hSW.symm)
      rw [Fintype.card_equiv eSVW, hSV]
    simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
  have hXdart : Fintype.card X.Dart = 2 * X.edgeFinset.card := by
    have h := X.dart_card_eq_twice_card_edges
    simp only [edgeFinset_card, Fintype.card_eq_nat_card] at h ⊢
    exact h
  have hYdart : Fintype.card Y.Dart = 2 * Y.edgeFinset.card := by
    have h := Y.dart_card_eq_twice_card_edges
    simp only [edgeFinset_card, Fintype.card_eq_nat_card] at h ⊢
    exact h
  have hFSdart : Fintype.card (friendsAndStrangers X Y).Dart =
      2 * (friendsAndStrangers X Y).edgeFinset.card := by
    have h := (friendsAndStrangers X Y).dart_card_eq_twice_card_edges
    simp only [edgeFinset_card, Fintype.card_eq_nat_card] at h ⊢
    exact h
  have hEq : 4 * (friendsAndStrangers X Y).edgeFinset.card =
      4 * (X.edgeFinset.card * Y.edgeFinset.card * Nat.factorial (Fintype.card V - 2)) := by
    have h4 := hcardL.symm.trans hcardR
    rw [hFSdart, hXdart, hYdart] at h4
    calc 4 * (friendsAndStrangers X Y).edgeFinset.card
        = 2 * (2 * (friendsAndStrangers X Y).edgeFinset.card) := by rw [← Nat.mul_assoc]
      _ = 2 * X.edgeFinset.card * (2 * Y.edgeFinset.card) * (Fintype.card V - 2).factorial := h4
      _ = 4 * (X.edgeFinset.card * Y.edgeFinset.card * (Fintype.card V - 2).factorial) := by
          rw [show (4 : ℕ) = 2 * 2 from rfl]
          ac_rfl
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hEq

end EdgeCount

/-! ### Path and cycle graph bridges -/

section ConcreteBridges

variable {W : Type*}

/-- For `n ≥ 1`, `cycleGraph n` is the join of `pathGraph n` and the wraparound edge
`{0, n - 1}`. -/
theorem cycleGraph_eq_pathGraph_sup {n : ℕ} (hn : 1 ≤ n) :
    cycleGraph n = pathGraph n ⊔
      fromEdgeSet {s(⟨0, hn⟩, ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)} := by
  rcases Nat.lt_trichotomy n 2 with hlt | rfl | hgt
  · have hn1 : n = 1 := by omega
    subst hn1
    ext u v
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
    simp
  · ext u v
    fin_cases u <;> fin_cases v <;> simp [cycleGraph_adj, pathGraph_adj]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    ext u v
    have hone : (1 : Fin (m + 3)).val = 1 := by simp
    simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq,
      cycleGraph_adj, pathGraph_adj, Fin.ext_iff]
    constructor
    · rintro (h | h)
      · have hval : (u - v).val = 1 := by rw [h, hone]
        by_cases hvu : v.val ≤ u.val
        · rw [Fin.sub_val_of_le hvu] at hval
          exact Or.inl (Or.inr (by omega))
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))] at hval
          refine Or.inr ⟨Or.inl ⟨?_, ?_⟩, ?_⟩ <;> omega
      · have hval : (v - u).val = 1 := by rw [h, hone]
        by_cases huv : u.val ≤ v.val
        · rw [Fin.sub_val_of_le huv] at hval
          exact Or.inl (Or.inl (by omega))
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))] at hval
          refine Or.inr ⟨Or.inr ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro ((h | h) | ⟨⟨hu, hv⟩ | ⟨hu, hv⟩, _⟩)
      · refine Or.inr ?_
        rw [Fin.sub_val_of_le (by omega), hone]
        omega
      · refine Or.inl ?_
        rw [Fin.sub_val_of_le (by omega), hone]
        omega
      · refine Or.inl ?_
        have hu0 : u.val = 0 := by simpa using hu
        have hv1 : v.val = m + 2 := by simpa using hv
        have hlt : u < v := Fin.lt_def.mpr (by omega)
        rw [Fin.coe_sub_iff_lt.mpr hlt, hu0, hv1, hone]
        omega
      · refine Or.inr ?_
        have hu1 : u.val = m + 2 := by simpa using hu
        have hv0 : v.val = 0 := by simpa using hv
        have hlt : v < u := Fin.lt_def.mpr (by omega)
        rw [Fin.coe_sub_iff_lt.mpr hlt, hu1, hv0, hone]
        omega

/-- Subgraph inclusion `friendsAndStrangers (pathGraph n) Y ≤ friendsAndStrangers (cycleGraph n) Y`.
-/
theorem friendsAndStrangers_pathGraph_le_cycleGraph (n : ℕ) (Y : SimpleGraph W) :
    friendsAndStrangers (pathGraph n) Y ≤ friendsAndStrangers (cycleGraph n) Y :=
  friendsAndStrangers_mono pathGraph_le_cycleGraph le_rfl

/-- For `n ≥ 3` and any vertex `i : Fin n`, deleting the cycle edge `s(i, i + 1)` from
`cycleGraph n` produces a graph isomorphic to `pathGraph n`, with inverse given by rotation
`j ↦ j + (i + 1)`. (Note: false for `n = 2`, where `cycleGraph 2` has only one edge.) -/
def cycleGraphDeleteEdgePathIso {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).deleteEdges {s(i, i + 1)} ≃g pathGraph n where
  toEquiv :=
    { toFun := fun j ↦ j - (i + 1)
      invFun := fun j ↦ j + (i + 1)
      left_inv := fun j ↦ sub_add_cancel j (i + 1)
      right_inv := fun j ↦ add_sub_cancel_right j (i + 1) }
  map_rel_iff' := by
    intro a b
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    set x : Fin (m + 3) := a - (i + 1)
    set y : Fin (m + 3) := b - (i + 1)
    have hxy_sub : a - b = x - y := by dsimp [x, y]; rw [sub_sub_sub_cancel_right]
    have hyx_sub : b - a = y - x := by dsimp [x, y]; rw [sub_sub_sub_cancel_right]
    have ha_eq : a = i ↔ x = -1 := by
      dsimp [x]; rw [sub_eq_iff_eq_add]; constructor <;> intro h <;> simp [h]
    have hb_eq : b = i ↔ y = -1 := by
      dsimp [y]; rw [sub_eq_iff_eq_add]; constructor <;> intro h <;> simp [h]
    have ha_eq1 : a = i + 1 ↔ x = 0 := by dsimp [x]; rw [sub_eq_zero, eq_comm]
    have hb_eq1 : b = i + 1 ↔ y = 0 := by dsimp [y]; rw [sub_eq_zero, eq_comm]
    simp only [Equiv.coe_fn_mk, pathGraph_adj, deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, not_or, not_and, cycleGraph_adj, hxy_sub, hyx_sub, ha_eq, hb_eq,
      ha_eq1, hb_eq1]
    have hneg : ((-1 : Fin (m + 3)).val) = m + 2 := by
      rw [Fin.val_neg]; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
    have hone : (1 : Fin (m + 3)).val = 1 := by simp
    have hzero : (0 : Fin (m + 3)).val = 0 := by simp
    constructor
    · rintro (h | h)
      · refine ⟨Or.inr ?_, fun _ hy ↦ ?_, fun hx hy ↦ ?_⟩
        · ext; rw [Fin.sub_val_of_le (by omega), hone]; omega
        · have : y.val = 0 := by simpa [hzero] using congrArg Fin.val hy
          omega
        · have : x.val = 0 := by simpa [hzero] using congrArg Fin.val hx
          have : y.val = m + 2 := by rw [hy, hneg]
          omega
      · refine ⟨Or.inl ?_, fun hx hy ↦ ?_, fun hx _ ↦ ?_⟩
        · ext; rw [Fin.sub_val_of_le (by omega), hone]; omega
        · have : y.val = 0 := by simpa [hzero] using congrArg Fin.val hy
          have : x.val = m + 2 := by rw [hx, hneg]
          omega
        · have : x.val = 0 := by simpa [hzero] using congrArg Fin.val hx
          omega
    · rintro ⟨h | h, h1, h2⟩
      · have hval : (x - y).val = 1 := by rw [h, hone]
        by_cases hyx : y.val ≤ x.val
        · rw [Fin.sub_val_of_le hyx] at hval; exact Or.inr (by omega)
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))] at hval
          exact (h2 (Fin.ext (by rw [hzero]; omega)) (Fin.ext (by rw [hneg]; omega))).elim
      · have hval : (y - x).val = 1 := by rw [h, hone]
        by_cases hxy : x.val ≤ y.val
        · rw [Fin.sub_val_of_le hxy] at hval; exact Or.inl (by omega)
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))] at hval
          exact (h1 (Fin.ext (by rw [hneg]; omega)) (Fin.ext (by rw [hzero]; omega))).elim

lemma cycleGraphDeleteEdgePathIso_def {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    cycleGraphDeleteEdgePathIso hn i j = j - (i + 1) := by rfl

@[simp, grind =]
lemma cycleGraphDeleteEdgePathIso_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    cycleGraphDeleteEdgePathIso hn i j = j - (i + 1) := by rfl

@[simp, grind =]
lemma cycleGraphDeleteEdgePathIso_symm_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraphDeleteEdgePathIso hn i).symm j = j + (i + 1) := by rfl

/-- Lifting single-edge deletion on `cycleGraph n` (`n ≥ 3`) to an isomorphism
`friendsAndStrangers ((cycleGraph n).deleteEdges {s(i, i + 1)}) Y ≃g`
`friendsAndStrangers (pathGraph n) Y`. -/
def friendsAndStrangersCycleDeleteEdgeIso {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (i : Fin n) (Y : SimpleGraph W) :
    friendsAndStrangers ((cycleGraph n).deleteEdges {s(i, i + 1)}) Y ≃g
      friendsAndStrangers (pathGraph n) Y :=
  friendsAndStrangersCongr (cycleGraphDeleteEdgePathIso hn i) Iso.refl

lemma friendsAndStrangersCycleDeleteEdgeIso_def {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (i : Fin n) (Y : SimpleGraph W) :
    friendsAndStrangersCycleDeleteEdgeIso hn i Y =
      friendsAndStrangersCongr (cycleGraphDeleteEdgePathIso hn i) Iso.refl := by rfl

@[simp, grind =]
lemma friendsAndStrangersCycleDeleteEdgeIso_apply {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (i : Fin n) (Y : SimpleGraph W) (σ : Fin n ≃ W) :
    friendsAndStrangersCycleDeleteEdgeIso hn i Y σ =
      ((cycleGraphDeleteEdgePathIso hn i).toEquiv.symm.trans σ) := by
  rfl

@[simp, grind =]
lemma friendsAndStrangersCycleDeleteEdgeIso_symm_apply {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (i : Fin n) (Y : SimpleGraph W) (τ : Fin n ≃ W) :
    (friendsAndStrangersCycleDeleteEdgeIso hn i Y).symm τ =
      ((cycleGraphDeleteEdgePathIso hn i).toEquiv.trans τ) := by
  rfl

end ConcreteBridges

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive adjacency witness: `Equiv.refl (Fin 3)` and `Equiv.swap 0 1` are adjacent in
`friendsAndStrangers (pathGraph 3) (cycleGraph 3)`. -/
theorem exists_adj_friendsAndStrangers_fin3 :
    (friendsAndStrangers (pathGraph 3) (cycleGraph 3)).Adj
      (Equiv.refl (Fin 3)) (Equiv.swap 0 1) := by
  refine friendsAndStrangers_adj_swap (Equiv.refl (Fin 3)) ?_ ?_
  · simp [pathGraph_adj]
  · simp [cycleGraph_adj]

/-- Negative non-adjacency witness: `Equiv.refl (Fin 3)` and `Equiv.swap 0 2` are not adjacent in
`friendsAndStrangers (pathGraph 3) (pathGraph 3)`. -/
theorem exists_not_adj_friendsAndStrangers_fin3 :
    ¬ (friendsAndStrangers (pathGraph 3) (pathGraph 3)).Adj
      (Equiv.refl (Fin 3)) (Equiv.swap 0 2) := by
  rw [friendsAndStrangers_adj_swap_iff]
  rintro ⟨u, v, hX, _, hEq⟩
  have h1 : (Equiv.swap (0 : Fin 3) 2) u = Equiv.swap u v u := by
    simpa using congrArg (fun f : Equiv.Perm (Fin 3) ↦ f u) hEq
  have h2 : (Equiv.swap (0 : Fin 3) 2) v = Equiv.swap u v v := by
    simpa using congrArg (fun f : Equiv.Perm (Fin 3) ↦ f v) hEq
  fin_cases u <;> fin_cases v <;> revert hX h1 h2 <;> decide

/-- Disconnectedness witness for `not_connected_friendsAndStrangers_of_isCutVertex`: both copies
of `pathGraph 3` have cut vertex `1`, so `friendsAndStrangers (pathGraph 3) (pathGraph 3)` is
disconnected. -/
theorem not_connected_friendsAndStrangers_pathGraph_three :
    ¬ (friendsAndStrangers (pathGraph 3) (pathGraph 3)).Connected := by
  have hcut : (pathGraph 3).IsCutVertex (1 : Fin 3) := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨0, 2, by decide, by decide, preconnected_pathGraph 3 0 2, fun p ↦ ?_⟩
    exact Walk.mem_support_hasse_of_ge_of_le (α := Fin 3) p (by decide) (by decide)
  exact not_connected_friendsAndStrangers_of_isCutVertex hcut hcut

/-- Sharpness witness for `not_connected_friendsAndStrangers_of_isCutVertex`: `pathGraph 3` has
cut vertex `1`, whereas `cycleGraph 3 = K₃` has no cut vertex, and
`friendsAndStrangers (pathGraph 3) (cycleGraph 3)` IS connected. -/
theorem connected_friendsAndStrangers_pathGraph_cycleGraph_three :
    (friendsAndStrangers (pathGraph 3) (cycleGraph 3)).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨(1 : Equiv.Perm (Fin 3)), fun σ ↦ ?_⟩
  have hmem : σ ∈ Submonoid.closure (Set.range fun i : Fin 2 ↦ Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ 2]; trivial
  have hadj : ∀ (τ : Equiv.Perm (Fin 3)) (i : Fin 2),
      (friendsAndStrangers (pathGraph 3) (cycleGraph 3)).Adj τ
        (τ * Equiv.swap i.castSucc i.succ) := fun τ i ↦ by
    refine friendsAndStrangers_adj_swap τ ?_ ?_
    · simp [pathGraph_adj]
    · rw [cycleGraph_three_eq_top, top_adj]
      exact τ.injective.ne (i.castSucc_lt_succ).ne
  have hgen : ∀ x ∈ Submonoid.closure (Set.range fun i : Fin 2 ↦ Equiv.swap i.castSucc i.succ),
      ∀ τ : Equiv.Perm (Fin 3),
        (friendsAndStrangers (pathGraph 3) (cycleGraph 3)).Reachable τ (τ * x) := by
    intro x hx
    refine Submonoid.closure_induction (motive := fun x _ ↦ ∀ τ : Equiv.Perm (Fin 3),
      (friendsAndStrangers (pathGraph 3) (cycleGraph 3)).Reachable τ (τ * x))
      ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩ τ; exact (hadj τ i).reachable
    · intro τ; simp
    · intro a b _ _ ha hb τ; rw [← mul_assoc]; exact (ha τ).trans (hb (τ * a))
  simpa using hgen σ hmem 1

/-- Sharpness witness for `3 ≤ n`: `(cycleGraph 2).deleteEdges {s(0, 1)}` is edgeless (`⊥`),
whereas `pathGraph 2 = ⊤`, so they are not isomorphic at `n = 2`. -/
theorem not_nonempty_deleteEdges_cycleGraph_two_iso_pathGraph :
    ¬ Nonempty (((cycleGraph 2).deleteEdges {s((0 : Fin 2), 1)}) ≃g pathGraph 2) := by
  rintro ⟨φ⟩
  have hne : φ 0 ≠ φ 1 := φ.injective.ne (by decide)
  have h1 : (pathGraph 2).Adj (φ 0) (φ 1) := by rw [pathGraph_adj]; omega
  have h2 := φ.map_adj_iff.mp h1
  simp [deleteEdges_adj] at h2

/-- Concrete edge-count check via `card_edgeFinset_friendsAndStrangers`:
`(friendsAndStrangers (pathGraph 3) (pathGraph 3)).edgeFinset.card = 4`. -/
theorem card_edgeFinset_friendsAndStrangers_pathGraph_three :
    (friendsAndStrangers (pathGraph 3) (pathGraph 3)).edgeFinset.card = 4 := by
  rw [card_edgeFinset_friendsAndStrangers rfl]
  have hcard : (pathGraph 3).edgeFinset.card = 2 := by decide
  rw [hcard]
  decide

end Witnesses

end PaperLib.SimpleGraph
