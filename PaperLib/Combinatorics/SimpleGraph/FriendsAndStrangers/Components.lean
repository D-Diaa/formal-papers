module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.FriendsAndStrangers.Basic
public import PaperLib.Combinatorics.SimpleGraph.FriendsAndStrangers.FlipEquiv

/-!
# Connected Components of Friends-and-Strangers Graphs on Paths and Cycles

This module characterizes the connected components of `friendsAndStrangers (pathGraph n) Y` and
`friendsAndStrangers (cycleGraph n) Y` in terms of acyclic orientations of `Yᶜ`, linear extension
sets, and double-flip equivalence classes.

## Main declarations

- **Path-base component decomposition**:
  `PaperLib.SimpleGraph.friendsAndStrangers_pathGraph_adj_ofEquivFin_eq`,
  `PaperLib.SimpleGraph.Reachable.ofEquivFin_eq_of_pathGraph`,
  `PaperLib.SimpleGraph.friendsAndStrangers_pathGraph_reachable_of_ofEquivFin_eq`,
  `PaperLib.SimpleGraph.friendsAndStrangers_pathGraph_reachable_iff`,
  `PaperLib.SimpleGraph.supp_connectedComponentMk_friendsAndStrangers_pathGraph`,
  `PaperLib.SimpleGraph.connectedComponentMk_friendsAndStrangers_pathGraph_eq`,
  `PaperLib.SimpleGraph.AcyclicOrientation.exists_isLinearExtensionOf_of_equiv`,
  `PaperLib.SimpleGraph.pathGraphComponent`,
  `PaperLib.SimpleGraph.pathGraphComponentEquiv`,
  `PaperLib.SimpleGraph.pathGraphComponentsIso`.
- **Double-flip reachability API and quotient**:
  `PaperLib.SimpleGraph.AcyclicOrientation.DoubleFlipReachableLe`,
  `PaperLib.SimpleGraph.AcyclicOrientation.doubleFlipEquiv_iff_exists_doubleFlipReachableLe`,
  `PaperLib.SimpleGraph.AcyclicOrientation.doubleFlipSetoid`.
- **Cycle-base component decomposition**:
  `PaperLib.SimpleGraph.friendsAndStrangers_cycleGraph_adj_doubleFlipStep`,
  `PaperLib.SimpleGraph.AcyclicOrientation.DoubleFlipReachableLe.of_walk_cycleGraph`,
  `PaperLib.SimpleGraph.Reachable.doubleFlipEquiv_of_cycleGraph`,
  `PaperLib.SimpleGraph.friendsAndStrangers_cycleGraph_reachable_iff`,
  `PaperLib.SimpleGraph.cycleGraphLinearExtensionSet`,
  `PaperLib.SimpleGraph.supp_connectedComponentMk_friendsAndStrangers_cycleGraph`,
  `PaperLib.SimpleGraph.cycleGraphComponent`,
  `PaperLib.SimpleGraph.cycleGraphComponentEquiv`,
  `PaperLib.SimpleGraph.cycleGraphComponentsIso`.
-/

public section

open Function Relation

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Connected components of `friendsAndStrangers (pathGraph n) Y` -/

section PathComponents

private lemma swap_lt_swap_iff_of_pathAdj {n : ℕ} {a b x y : Fin n}
    (hadj : (pathGraph n).Adj a b) (hne : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) :
    Equiv.swap a b x < Equiv.swap a b y ↔ x < y := by
  have hab : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by simpa [pathGraph_adj] using hadj
  have hne_ab : a ≠ b := hadj.ne
  by_cases hxa : x = a
  · by_cases hya : y = a
    · simp [hxa, hya]
    · by_cases hyb : y = b
      · exact (hne (Or.inl ⟨hxa, hyb⟩)).elim
      · have hya' : y.1 ≠ a.1 := fun h ↦ hya (Fin.ext h)
        have hyb' : y.1 ≠ b.1 := fun h ↦ hyb (Fin.ext h)
        rw [hxa, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
        simp only [Fin.lt_def]; omega
  · by_cases hxb : x = b
    · by_cases hya : y = a
      · exact (hne (Or.inr ⟨hxb, hya⟩)).elim
      · by_cases hyb : y = b
        · simp [hxb, hyb]
        · have hya' : y.1 ≠ a.1 := fun h ↦ hya (Fin.ext h)
          have hyb' : y.1 ≠ b.1 := fun h ↦ hyb (Fin.ext h)
          rw [hxb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
          simp only [Fin.lt_def]; omega
    · have hxa' : x.1 ≠ a.1 := fun h ↦ hxa (Fin.ext h)
      have hxb' : x.1 ≠ b.1 := fun h ↦ hxb (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      by_cases hya : y = a
      · rw [hya, Equiv.swap_apply_left]; simp only [Fin.lt_def]; omega
      · by_cases hyb : y = b
        · rw [hyb, Equiv.swap_apply_right]; simp only [Fin.lt_def]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]

/-- A single friendly swap along `pathGraph n` preserves
`AcyclicOrientation.ofEquivFin Yᶜ σ.symm`. -/
theorem friendsAndStrangers_pathGraph_adj_ofEquivFin_eq {n : ℕ} {W : Type*}
    {Y : SimpleGraph W} {σ₁ σ₂ : Fin n ≃ W}
    (h : (friendsAndStrangers (pathGraph n) Y).Adj σ₁ σ₂) :
    AcyclicOrientation.ofEquivFin Yᶜ σ₁.symm = AcyclicOrientation.ofEquivFin Yᶜ σ₂.symm := by
  obtain ⟨a, b, hX, hY, hEq⟩ := friendsAndStrangers_adj_swap_iff.mp h
  ext u v
  rw [AcyclicOrientation.ofEquivFin_adj_iff, AcyclicOrientation.ofEquivFin_adj_iff]
  refine and_congr_right fun hc ↦ ?_
  have hsymm : ∀ w : W, σ₂.symm w = Equiv.swap a b (σ₁.symm w) := fun w ↦ by
    have : σ₂.symm = σ₁.symm.trans (Equiv.swap a b) := by
      rw [hEq, Equiv.symm_trans, Equiv.symm_swap]
    rw [this]; rfl
  rw [hsymm u, hsymm v]
  refine (swap_lt_swap_iff_of_pathAdj hX ?_).symm
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · have hu' : u = σ₁ a := σ₁.symm_apply_eq.mp hu
    have hv' : v = σ₁ b := σ₁.symm_apply_eq.mp hv
    subst hu' hv'; exact hc.2 hY
  · have hu' : u = σ₁ b := σ₁.symm_apply_eq.mp hu
    have hv' : v = σ₁ a := σ₁.symm_apply_eq.mp hv
    subst hu' hv'; exact hc.2 hY.symm

/-- Reachability in `friendsAndStrangers (pathGraph n) Y` preserves
`AcyclicOrientation.ofEquivFin Yᶜ σ.symm`. -/
theorem Reachable.ofEquivFin_eq_of_pathGraph {n : ℕ} {W : Type*} {Y : SimpleGraph W}
    {σ τ : Fin n ≃ W} (h : (friendsAndStrangers (pathGraph n) Y).Reachable σ τ) :
    AcyclicOrientation.ofEquivFin Yᶜ σ.symm = AcyclicOrientation.ofEquivFin Yᶜ τ.symm := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (friendsAndStrangers_pathGraph_adj_ofEquivFin_eq hadj).trans ih

private lemma pathGraph_reachable_step_match_at {n : ℕ} {W : Type*} {Y : SimpleGraph W}
    (τ : Fin n ≃ W) (k : ℕ) (hk : k < n) :
    ∀ (d : ℕ) (σ : Fin n ≃ W),
      AcyclicOrientation.ofEquivFin Yᶜ σ.symm = AcyclicOrientation.ofEquivFin Yᶜ τ.symm →
      (∀ j : Fin n, j.1 < k → σ j = τ j) → (σ.symm (τ ⟨k, hk⟩)).1 - k = d →
      ∃ σ' : Fin n ≃ W, (friendsAndStrangers (pathGraph n) Y).Reachable σ σ' ∧
        AcyclicOrientation.ofEquivFin Yᶜ σ'.symm = AcyclicOrientation.ofEquivFin Yᶜ τ.symm ∧
        (∀ j : Fin n, j.1 < k + 1 → σ' j = τ j) := by
  intro d; induction d with
  | zero =>
    intro σ hα hagree hd
    have hge : k ≤ (σ.symm (τ ⟨k, hk⟩)).1 := by
      by_contra hlt; push Not at hlt
      have heq := hagree (σ.symm (τ ⟨k, hk⟩)) hlt
      rw [σ.apply_symm_apply] at heq
      have h1 : (σ.symm (τ ⟨k, hk⟩)).1 = k :=
        (by simpa using congrArg Fin.val (τ.injective heq) : k = _).symm
      omega
    have hfin : σ.symm (τ ⟨k, hk⟩) = ⟨k, hk⟩ :=
      Fin.ext (show (σ.symm (τ ⟨k, hk⟩)).1 = k by omega)
    have hsk : σ ⟨k, hk⟩ = τ ⟨k, hk⟩ := by conv_lhs => rw [← hfin, σ.apply_symm_apply]
    refine ⟨σ, .refl _, hα, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · exact hagree j hj'
    · have : j = ⟨k, hk⟩ := Fin.ext hj'; rw [this, hsk]
  | succ d ih =>
    intro σ hα hagree hd
    let m := (σ.symm (τ ⟨k, hk⟩)).1
    have hdm : m - k = d + 1 := hd
    have hkm : k < m := by omega
    let i : Fin n := ⟨m - 1, by omega⟩
    let j : Fin n := ⟨m, (σ.symm (τ ⟨k, hk⟩)).isLt⟩
    have him : i.1 = m - 1 := rfl
    have hjm : j.1 = m := rfl
    have hσj : σ j = τ ⟨k, hk⟩ := by
      have : j = σ.symm (τ ⟨k, hk⟩) := Fin.ext rfl
      rw [this, σ.apply_symm_apply]
    have hpath : (pathGraph n).Adj i j := by
      rw [pathGraph_adj]; exact Or.inl (by dsimp [i, j]; omega)
    have hne : σ i ≠ σ j := σ.injective.ne hpath.ne
    have hτ_lt : τ.symm (σ j) < τ.symm (σ i) := by
      rw [hσj, Equiv.symm_apply_apply]; by_contra hle; rw [not_lt, Fin.le_def] at hle
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have h1 := hagree (τ.symm (σ i)) hlt
        rw [τ.apply_symm_apply] at h1
        have h1' := congrArg Fin.val (σ.injective h1)
        have hlt' : (τ.symm (σ i)).1 < k := Fin.lt_def.mp hlt
        omega
      · have h1 : τ (τ.symm (σ i)) = τ ⟨k, hk⟩ := congrArg τ (Fin.ext heq)
        rw [τ.apply_symm_apply] at h1
        exact hne (h1.trans hσj.symm)
    have hnot_compl : ¬ (Yᶜ).Adj (σ i) (σ j) := fun hc ↦ by
      have h1 := (AcyclicOrientation.ofEquivFin_adj_iff Yᶜ σ.symm (σ i) (σ j)).mpr
        ⟨hc, by simp only [Equiv.symm_apply_apply, Fin.lt_def]; omega⟩
      rw [hα, AcyclicOrientation.ofEquivFin_adj_iff] at h1; exact lt_asymm h1.2 hτ_lt
    have hadj_fs := friendsAndStrangers_adj_swap σ hpath (by_contra fun hnY ↦ hnot_compl ⟨hne, hnY⟩)
    let σ₁ : Fin n ≃ W := (Equiv.swap i j).trans σ
    have hα₁ := (friendsAndStrangers_pathGraph_adj_ofEquivFin_eq hadj_fs).symm.trans hα
    have hagree₁ : ∀ x : Fin n, x.1 < k → σ₁ x = τ x := fun x hx ↦ by
      change σ (Equiv.swap i j x) = τ x
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt (by omega)) (Fin.ne_of_lt (by omega))]
      exact hagree x hx
    have hsymm₁ : σ₁.symm (τ ⟨k, hk⟩) = i := σ₁.injective <| by
      rw [σ₁.apply_symm_apply]; change τ ⟨k, hk⟩ = σ (Equiv.swap i j i)
      rw [Equiv.swap_apply_left, hσj]
    obtain ⟨σ', hreach, hα', hagree'⟩ := ih σ₁ hα₁ hagree₁ (by rw [hsymm₁]; omega)
    exact ⟨σ', hadj_fs.reachable.trans hreach, hα', hagree'⟩

/-- Two configurations `σ, τ : Fin n ≃ W` with the same induced acyclic orientation on `Yᶜ` are
reachable in `friendsAndStrangers (pathGraph n) Y`. -/
theorem friendsAndStrangers_pathGraph_reachable_of_ofEquivFin_eq {n : ℕ} {W : Type*}
    {Y : SimpleGraph W} {σ τ : Fin n ≃ W}
    (h : AcyclicOrientation.ofEquivFin Yᶜ σ.symm = AcyclicOrientation.ofEquivFin Yᶜ τ.symm) :
    (friendsAndStrangers (pathGraph n) Y).Reachable σ τ := by
  have haux : ∀ (m k : ℕ), k + m = n → ∀ σ : Fin n ≃ W,
      AcyclicOrientation.ofEquivFin Yᶜ σ.symm = AcyclicOrientation.ofEquivFin Yᶜ τ.symm →
      (∀ j : Fin n, j.1 < k → σ j = τ j) →
      (friendsAndStrangers (pathGraph n) Y).Reachable σ τ := fun m ↦ by
    induction m with
    | zero =>
      intro k hk σ _ hagree
      have heq : σ = τ := Equiv.ext fun j ↦ hagree j (by omega)
      rw [heq]
    | succ m ih =>
      intro k hk σ hα hagree
      obtain ⟨σ', hreach, hα', hagree'⟩ :=
        pathGraph_reachable_step_match_at τ k (by omega)
          ((σ.symm (τ ⟨k, by omega⟩)).1 - k) σ hα hagree rfl
      exact hreach.trans (ih (k + 1) (by omega) σ' hα' hagree')
  exact haux n 0 (zero_add n) σ h fun j hj ↦ (Nat.not_lt_zero _ hj).elim

/-- **Defant–Kravitz path-base reachability characterization**: two bijections
`σ, τ : Fin n ≃ W` lie in the same connected component of `friendsAndStrangers (pathGraph n) Y`
if and only if they induce the same acyclic orientation on `Yᶜ`. -/
theorem friendsAndStrangers_pathGraph_reachable_iff {n : ℕ} {W : Type*} {Y : SimpleGraph W}
    {σ τ : Fin n ≃ W} :
    (friendsAndStrangers (pathGraph n) Y).Reachable σ τ ↔
      AcyclicOrientation.ofEquivFin Yᶜ σ.symm = AcyclicOrientation.ofEquivFin Yᶜ τ.symm :=
  ⟨Reachable.ofEquivFin_eq_of_pathGraph, friendsAndStrangers_pathGraph_reachable_of_ofEquivFin_eq⟩

/-- **Vertex-set characterization of path-base components**: for any
`ρ : (Yᶜ).AcyclicOrientation` and any linear extension `σ` of `ρ`, the connected component of
`friendsAndStrangers (pathGraph n) Y` containing `σ` has vertex set
`AcyclicOrientation.linearExtensionSet ρ`. -/
theorem supp_connectedComponentMk_friendsAndStrangers_pathGraph {n : ℕ} {W : Type*}
    {Y : SimpleGraph W} {ρ : (Yᶜ).AcyclicOrientation} {σ : Fin n ≃ W}
    (hσ : AcyclicOrientation.IsLinearExtensionOf ρ σ) :
    ((friendsAndStrangers (pathGraph n) Y).connectedComponentMk σ).supp =
      AcyclicOrientation.linearExtensionSet ρ := by
  ext τ
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
    AcyclicOrientation.mem_linearExtensionSet_iff, friendsAndStrangers_pathGraph_reachable_iff]
  have hρ := AcyclicOrientation.unique_ofLinearExtension hσ
  refine ⟨fun heq ↦ ?_, fun hτ ↦
    (hρ.symm.trans (AcyclicOrientation.unique_ofLinearExtension hτ)).symm⟩
  have heq' : AcyclicOrientation.ofEquivFin Yᶜ σ.symm = AcyclicOrientation.ofEquivFin Yᶜ τ.symm :=
    heq.symm
  rw [← hρ] at heq'; rw [heq']; exact AcyclicOrientation.ofEquivFin_symm_isLinearExtensionOf τ

/-- Two linear extensions of the same acyclic orientation `ρ` on `Yᶜ` determine the same
connected component of `friendsAndStrangers (pathGraph n) Y`. -/
theorem connectedComponentMk_friendsAndStrangers_pathGraph_eq {n : ℕ} {W : Type*}
    {Y : SimpleGraph W} {ρ : (Yᶜ).AcyclicOrientation} {σ₁ σ₂ : Fin n ≃ W}
    (h₁ : AcyclicOrientation.IsLinearExtensionOf ρ σ₁)
    (h₂ : AcyclicOrientation.IsLinearExtensionOf ρ σ₂) :
    (friendsAndStrangers (pathGraph n) Y).connectedComponentMk σ₁ =
      (friendsAndStrangers (pathGraph n) Y).connectedComponentMk σ₂ :=
  ConnectedComponent.sound (friendsAndStrangers_pathGraph_reachable_iff.mpr
    ((AcyclicOrientation.unique_ofLinearExtension h₁).symm.trans
      (AcyclicOrientation.unique_ofLinearExtension h₂)))

/-- Existence of a linear extension `σ : Fin n ≃ W` of `ρ` whenever `Fin n ≃ W` is nonempty. -/
theorem AcyclicOrientation.exists_isLinearExtensionOf_of_equiv {n : ℕ} {W : Type*}
    {G : SimpleGraph W} (hbij : Nonempty (Fin n ≃ W)) (ρ : G.AcyclicOrientation) :
    ∃ σ : Fin n ≃ W, AcyclicOrientation.IsLinearExtensionOf ρ σ := by
  obtain ⟨e⟩ := hbij
  have : Fintype W := Fintype.ofEquiv (Fin n) e
  have hcard : Fintype.card W = n := by rw [← Fintype.card_congr e, Fintype.card_fin]
  obtain ⟨σ₀, hσ₀⟩ := AcyclicOrientation.exists_isLinearExtensionOf ρ
  refine ⟨(finCongr hcard.symm).trans σ₀, ?_⟩
  rw [AcyclicOrientation.isLinearExtensionOf_iff_adj_lt] at hσ₀ ⊢
  intro u v huv
  simpa only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.lt_def, Fin.val_cast]
    using hσ₀ huv

/-- The unique connected component `H_α` of `friendsAndStrangers (pathGraph n) Y` whose vertex set
is `AcyclicOrientation.linearExtensionSet ρ`, when `Fin n ≃ W` is nonempty. -/
noncomputable def pathGraphComponent {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (ρ : (Yᶜ).AcyclicOrientation) :
    (friendsAndStrangers (pathGraph n) Y).ConnectedComponent :=
  (friendsAndStrangers (pathGraph n) Y).connectedComponentMk
    (AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ).choose

/-- Definitional characterization of `PaperLib.SimpleGraph.pathGraphComponent`. -/
theorem pathGraphComponent_eq_mk {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) {ρ : (Yᶜ).AcyclicOrientation} {σ : Fin n ≃ W}
    (hσ : AcyclicOrientation.IsLinearExtensionOf ρ σ) :
    pathGraphComponent Y hbij ρ = (friendsAndStrangers (pathGraph n) Y).connectedComponentMk σ :=
  connectedComponentMk_friendsAndStrangers_pathGraph_eq
    (AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ).choose_spec hσ

@[simp, grind =]
theorem supp_pathGraphComponent {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (ρ : (Yᶜ).AcyclicOrientation) :
    (pathGraphComponent Y hbij ρ).supp = AcyclicOrientation.linearExtensionSet ρ :=
  supp_connectedComponentMk_friendsAndStrangers_pathGraph
    (AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ).choose_spec

@[grind =]
theorem mem_supp_pathGraphComponent_iff {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (ρ : (Yᶜ).AcyclicOrientation) (σ : Fin n ≃ W) :
    σ ∈ (pathGraphComponent Y hbij ρ).supp ↔ AcyclicOrientation.IsLinearExtensionOf ρ σ := by
  rw [supp_pathGraphComponent, AcyclicOrientation.mem_linearExtensionSet_iff]

@[simp, grind =]
theorem pathGraphComponent_ofEquivFin {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (σ : Fin n ≃ W) :
    pathGraphComponent Y hbij (AcyclicOrientation.ofEquivFin Yᶜ σ.symm) =
      (friendsAndStrangers (pathGraph n) Y).connectedComponentMk σ :=
  pathGraphComponent_eq_mk Y hbij (AcyclicOrientation.ofEquivFin_symm_isLinearExtensionOf σ)

/-- Canonical bijection
`(Yᶜ).AcyclicOrientation ≃ (friendsAndStrangers (pathGraph n) Y).ConnectedComponent` when
`Fin n ≃ W` is nonempty. -/
noncomputable def pathGraphComponentEquiv {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) :
    (Yᶜ).AcyclicOrientation ≃ (friendsAndStrangers (pathGraph n) Y).ConnectedComponent where
  toFun := pathGraphComponent Y hbij
  invFun c := c.lift (fun σ ↦ AcyclicOrientation.ofEquivFin Yᶜ σ.symm) fun _ _ p _ ↦
    friendsAndStrangers_pathGraph_reachable_iff.mp p.reachable
  left_inv ρ := by
    obtain ⟨σ, hσ⟩ := AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ
    rw [pathGraphComponent_eq_mk Y hbij hσ]
    exact (AcyclicOrientation.unique_ofLinearExtension hσ).symm
  right_inv c := by
    induction c using ConnectedComponent.ind with
    | h σ => exact pathGraphComponent_ofEquivFin Y hbij σ

@[simp, grind =]
theorem pathGraphComponentEquiv_apply {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (ρ : (Yᶜ).AcyclicOrientation) :
    pathGraphComponentEquiv Y hbij ρ = pathGraphComponent Y hbij ρ := by rfl

@[simp, grind =]
theorem pathGraphComponentEquiv_symm_mk {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (σ : Fin n ≃ W) :
    (pathGraphComponentEquiv Y hbij).symm
      ((friendsAndStrangers (pathGraph n) Y).connectedComponentMk σ) =
        AcyclicOrientation.ofEquivFin Yᶜ σ.symm := by rfl

/-- **Direct-sum decomposition**: `friendsAndStrangers (pathGraph n) Y` is
isomorphic to `sigmaGraph` over `ρ : (Yᶜ).AcyclicOrientation` of the induced subgraphs on
`AcyclicOrientation.linearExtensionSet ρ`. -/
noncomputable def pathGraphComponentsIso {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) :
    friendsAndStrangers (pathGraph n) Y ≃g
      sigmaGraph fun ρ : (Yᶜ).AcyclicOrientation ↦
        (friendsAndStrangers (pathGraph n) Y).induce (AcyclicOrientation.linearExtensionSet ρ) :=
  (friendsAndStrangers (pathGraph n) Y).connectedComponentSigmaIso.trans <|
    sigmaGraphCongrIso (pathGraphComponentEquiv Y hbij).symm fun c ↦
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, by
          have heq : c.supp =
              AcyclicOrientation.linearExtensionSet ((pathGraphComponentEquiv Y hbij).symm c) := by
            rw [← supp_pathGraphComponent Y hbij ((pathGraphComponentEquiv Y hbij).symm c),
              ← pathGraphComponentEquiv_apply, (pathGraphComponentEquiv Y hbij).apply_symm_apply]
          exact heq ▸ hσ⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, by
          change σ ∈ c.supp
          have heq : AcyclicOrientation.linearExtensionSet
              ((pathGraphComponentEquiv Y hbij).symm c) = c.supp := by
            rw [← supp_pathGraphComponent Y hbij ((pathGraphComponentEquiv Y hbij).symm c),
              ← pathGraphComponentEquiv_apply, (pathGraphComponentEquiv Y hbij).apply_symm_apply]
          exact heq ▸ hσ⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }

@[simp]
theorem pathGraphComponentsIso_apply {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (σ : Fin n ≃ W) :
    pathGraphComponentsIso Y hbij σ =
      ⟨AcyclicOrientation.ofEquivFin Yᶜ σ.symm,
        ⟨σ, AcyclicOrientation.mem_linearExtensionSet_iff.mpr
          (AcyclicOrientation.ofEquivFin_symm_isLinearExtensionOf σ)⟩⟩ := by
  simp [pathGraphComponentsIso]; rfl

end PathComponents

/-! ### 2. Double-flip reachability, quotient, and cycle-base components -/

namespace AcyclicOrientation

section DoubleFlipAPI

variable {V : Type*} {G : SimpleGraph V}

/-- Reachability from `ρ₁` to `ρ₂` in at most `k` double-flips. -/
inductive DoubleFlipReachableLe : ℕ → G.AcyclicOrientation → G.AcyclicOrientation → Prop
  | refl (k : ℕ) (ρ : G.AcyclicOrientation) : DoubleFlipReachableLe k ρ ρ
  | step {k : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation} :
      DoubleFlipStep ρ₁ ρ₂ → DoubleFlipReachableLe k ρ₂ ρ₃ → DoubleFlipReachableLe (k + 1) ρ₁ ρ₃

lemma DoubleFlipReachableLe.mono {k m : ℕ} (hkm : k ≤ m) {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : DoubleFlipReachableLe k ρ₁ ρ₂) : DoubleFlipReachableLe m ρ₁ ρ₂ := by
  induction h generalizing m with
  | refl => exact .refl m _
  | step hab _ ih => cases m with | zero => omega | succ m' => exact .step hab (ih (by omega))

lemma DoubleFlipReachableLe.trans {k m : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : DoubleFlipReachableLe k ρ₁ ρ₂) (h₂ : DoubleFlipReachableLe m ρ₂ ρ₃) :
    DoubleFlipReachableLe (k + m) ρ₁ ρ₃ := by
  induction h₁ generalizing m with
  | refl k' _ => simpa [Nat.add_comm] using h₂.mono (Nat.le_add_right m k')
  | step hab _ ih => rw [Nat.add_right_comm]; exact .step hab (ih h₂)

lemma DoubleFlipReachableLe.concat {k : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : DoubleFlipReachableLe k ρ₁ ρ₂) (h₂ : DoubleFlipStep ρ₂ ρ₃) :
    DoubleFlipReachableLe (k + 1) ρ₁ ρ₃ :=
  h₁.trans (.step h₂ (.refl 0 ρ₃))

lemma DoubleFlipReachableLe.symm {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : DoubleFlipReachableLe k ρ₁ ρ₂) : DoubleFlipReachableLe k ρ₂ ρ₁ := by
  induction h with
  | refl m ρ => exact .refl m ρ
  | step hstep _ ih => exact ih.concat hstep.symm

lemma DoubleFlipReachableLe.doubleFlipEquiv {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : DoubleFlipReachableLe k ρ₁ ρ₂) : DoubleFlipEquiv ρ₁ ρ₂ := by
  induction h with
  | refl => exact .refl _
  | step hstep _ ih => exact (DoubleFlipEquiv.single hstep).trans ih

/-- Double-flip equivalence holds iff `ρ₂` is reachable from `ρ₁` in finitely many double-flips. -/
theorem doubleFlipEquiv_iff_exists_doubleFlipReachableLe {ρ₁ ρ₂ : G.AcyclicOrientation} :
    DoubleFlipEquiv ρ₁ ρ₂ ↔ ∃ k : ℕ, DoubleFlipReachableLe k ρ₁ ρ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.doubleFlipEquiv⟩
  induction h with
  | refl => exact ⟨0, .refl 0 ρ₁⟩
  | tail _ hstep ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, hk.concat hstep⟩

variable (G) in
/-- The `Setoid` on `G.AcyclicOrientation` induced by `DoubleFlipEquiv`. -/
@[expose] def doubleFlipSetoid : Setoid G.AcyclicOrientation where
  r := DoubleFlipEquiv
  iseqv := equivalence_doubleFlipEquiv

@[simp, grind =]
theorem doubleFlipSetoid_iff {ρ₁ ρ₂ : G.AcyclicOrientation} :
    (doubleFlipSetoid G).r ρ₁ ρ₂ ↔ DoubleFlipEquiv ρ₁ ρ₂ := Iff.rfl

@[simp, grind =]
theorem quotient_doubleFlipSetoid_eq_iff {ρ₁ ρ₂ : G.AcyclicOrientation} :
    (⟦ρ₁⟧ : Quotient (doubleFlipSetoid G)) = ⟦ρ₂⟧ ↔ DoubleFlipEquiv ρ₁ ρ₂ :=
  Quotient.eq

end DoubleFlipAPI

end AcyclicOrientation

section CycleComponents

private lemma cycleGraph_adj_split {n : ℕ} (hn : 1 ≤ n) {a b : Fin n}
    (h : (cycleGraph n).Adj a b) :
    (pathGraph n).Adj a b ∨
      ((a = ⟨0, hn⟩ ∧ b = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∨
        (a = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∧ b = ⟨0, hn⟩)) := by
  rw [cycleGraph_eq_pathGraph_sup hn, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff] at h
  exact h.imp_right And.left

/-- A single friendly swap along `cycleGraph n` produces at most one `DoubleFlipStep` on
`AcyclicOrientation.ofEquivFin Yᶜ σ.symm`. -/
theorem friendsAndStrangers_cycleGraph_adj_doubleFlipStep {n : ℕ} {W : Type*}
    {Y : SimpleGraph W} {σ₁ σ₂ : Fin n ≃ W}
    (h : (friendsAndStrangers (cycleGraph n) Y).Adj σ₁ σ₂) :
    AcyclicOrientation.ofEquivFin Yᶜ σ₁.symm = AcyclicOrientation.ofEquivFin Yᶜ σ₂.symm ∨
      AcyclicOrientation.DoubleFlipStep
        (AcyclicOrientation.ofEquivFin Yᶜ σ₁.symm)
        (AcyclicOrientation.ofEquivFin Yᶜ σ₂.symm) := by
  obtain ⟨a, b, hX, hY, hEq⟩ := friendsAndStrangers_adj_swap_iff.mp h
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.isLt
  rcases cycleGraph_adj_split hn hX with hpath | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · subst hEq
    exact Or.inl (friendsAndStrangers_pathGraph_adj_ofEquivFin_eq
      (friendsAndStrangers_adj_swap σ₁ hpath hY))
  · refine Or.inr ?_
    have hnot : ¬ (Yᶜ).Adj (σ₁ ⟨0, hn⟩) (σ₁ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := fun hc ↦ hc.2 hY
    have hlin₂ := AcyclicOrientation.isLinearExtensionOf_doubleFlip_swap
      (AcyclicOrientation.ofEquivFin_symm_isLinearExtensionOf (G := Yᶜ) σ₁) hn hnot hY.ne
    rw [← hEq] at hlin₂; rw [← AcyclicOrientation.unique_ofLinearExtension hlin₂]
    exact AcyclicOrientation.doubleFlipStep_of_doubleFlip _ _ _ _ _ hnot hY.ne
  · refine Or.inr ?_
    have hnot : ¬ (Yᶜ).Adj (σ₁ ⟨0, hn⟩) (σ₁ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :=
      fun hc ↦ hc.2 hY.symm
    have hlin₂ := AcyclicOrientation.isLinearExtensionOf_doubleFlip_swap
      (AcyclicOrientation.ofEquivFin_symm_isLinearExtensionOf (G := Yᶜ) σ₁) hn hnot hY.symm.ne
    have hσ₂ : σ₂ = (Equiv.swap ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).trans σ₁ := by
      rw [Equiv.swap_comm]; exact hEq
    rw [← hσ₂] at hlin₂; rw [← AcyclicOrientation.unique_ofLinearExtension hlin₂]
    exact AcyclicOrientation.doubleFlipStep_of_doubleFlip _ _ _ _ _ hnot hY.symm.ne

/-- Any walk in `friendsAndStrangers (cycleGraph n) Y` of length `L` yields
`DoubleFlipReachableLe L` between the corresponding acyclic orientations of `Yᶜ`. -/
theorem AcyclicOrientation.DoubleFlipReachableLe.of_walk_cycleGraph {n : ℕ} {W : Type*}
    {Y : SimpleGraph W} {σ τ : Fin n ≃ W} (p : (friendsAndStrangers (cycleGraph n) Y).Walk σ τ) :
    AcyclicOrientation.DoubleFlipReachableLe p.length
      (AcyclicOrientation.ofEquivFin Yᶜ σ.symm)
      (AcyclicOrientation.ofEquivFin Yᶜ τ.symm) := by
  induction p with
  | nil => exact .refl 0 _
  | cons hadj _ ih =>
    rw [Walk.length_cons]
    rcases friendsAndStrangers_cycleGraph_adj_doubleFlipStep hadj with heq | hstep
    · rw [heq]; exact ih.mono (Nat.le_succ _)
    · exact .step hstep ih

/-- Reachability in `friendsAndStrangers (cycleGraph n) Y` implies `DoubleFlipEquiv` on the
induced acyclic orientations of `Yᶜ`. -/
theorem Reachable.doubleFlipEquiv_of_cycleGraph {n : ℕ} {W : Type*} {Y : SimpleGraph W}
    {σ τ : Fin n ≃ W} (h : (friendsAndStrangers (cycleGraph n) Y).Reachable σ τ) :
    AcyclicOrientation.DoubleFlipEquiv
      (AcyclicOrientation.ofEquivFin Yᶜ σ.symm)
      (AcyclicOrientation.ofEquivFin Yᶜ τ.symm) :=
  let ⟨p⟩ := h; (AcyclicOrientation.DoubleFlipReachableLe.of_walk_cycleGraph p).doubleFlipEquiv

private lemma exists_linearExtension_zero_last {n : ℕ} {W : Type*} {G : SimpleGraph W}
    {ρ : G.AcyclicOrientation} {σ : Fin n ≃ W}
    (hσ : AcyclicOrientation.IsLinearExtensionOf ρ σ)
    {s t : W} (hs : ρ.toDigraph.IsSource s) (ht : ρ.toDigraph.IsSink t) (hne : s ≠ t) :
    ∃ (hn : 2 ≤ n) (σ' : Fin n ≃ W),
      AcyclicOrientation.IsLinearExtensionOf ρ σ' ∧
        σ' ⟨0, by omega⟩ = s ∧ σ' ⟨n - 1, by omega⟩ = t := by
  classical
  have : Fintype W := Fintype.ofEquiv (Fin n) σ
  have hcard : Fintype.card W = n := by rw [← Fintype.card_congr σ, Fintype.card_fin]
  have hn : 2 ≤ n := by rw [← hcard]; exact Fintype.one_lt_card_iff.mpr ⟨s, t, hne⟩
  have : NeZero n := ⟨by omega⟩
  let key : W → ℕ := fun w ↦ if w = s then 0 else if w = t then n + 1 else (σ.symm w).1 + 1
  have hkey_inj : Function.Injective key := fun u v huv ↦ by
    have hsu := (σ.symm u).isLt; have hsv := (σ.symm v).isLt
    dsimp [key] at huv
    by_cases hus : u = s <;> by_cases hvs : v = s
    · exact hus.trans hvs.symm
    · simp only [hus, hvs, ↓reduceIte] at huv; split_ifs at huv
    · simp only [hus, hvs, ↓reduceIte] at huv; split_ifs at huv
    · simp only [hus, hvs, ↓reduceIte] at huv
      by_cases hut : u = t <;> by_cases hvt : v = t
      · exact hut.trans hvt.symm
      · simp only [hut, hvt, ↓reduceIte] at huv; omega
      · simp only [hut, hvt, ↓reduceIte] at huv; omega
      · simp only [hut, hvt, ↓reduceIte] at huv; exact σ.symm.injective (Fin.ext (by omega))
  let S : Finset ℕ := Finset.univ.image key
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, hcard]
  let e : Fin n ≃o S := S.orderIsoOfFin hScard
  let eW : W ≃ S := Equiv.ofBijective
    (fun w ↦ ⟨key w, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hkey_inj (congrArg Subtype.val h), by rw [Fintype.card_coe, hScard, hcard]⟩)
  let σ' : Fin n ≃ W := e.toEquiv.trans eW.symm
  have hkey_σ' : ∀ i : Fin n, key (σ' i) = (e i).1 := fun i ↦
    congrArg Subtype.val (eW.apply_symm_apply (e i))
  have hlin' : AcyclicOrientation.IsLinearExtensionOf ρ σ' := by
    rw [AcyclicOrientation.isLinearExtensionOf_iff_adj_lt] at hσ ⊢
    intro u v huv
    have hkey_lt : key u < key v := by
      have hus : v ≠ s := fun h ↦ hs u (h ▸ huv)
      have hut : u ≠ t := fun h ↦ ht v (h ▸ huv)
      dsimp [key]
      by_cases h1 : u = s <;> by_cases h2 : v = t
      · simp only [h1, h2, hne.symm, ↓reduceIte]; omega
      · simp only [h1, hus, h2, ↓reduceIte]; omega
      · simp only [h1, hut, h2, hne.symm, ↓reduceIte]
        have := (σ.symm u).isLt; omega
      · simp only [h1, hut, hus, h2, ↓reduceIte]
        exact Nat.add_lt_add_right (Fin.lt_def.mp (hσ huv)) 1
    by_contra hle; rw [not_lt] at hle
    have hle' : (e (σ'.symm v)).1 ≤ (e (σ'.symm u)).1 := e.le_iff_le.mpr hle
    rw [← hkey_σ', ← hkey_σ', σ'.apply_symm_apply, σ'.apply_symm_apply] at hle'; omega
  have he0 : (e ⟨0, by omega⟩).1 = 0 := by
    have h0m : 0 ∈ S := Finset.mem_image.mpr ⟨s, Finset.mem_univ s, by simp [key]⟩
    have hle : (e ⟨0, by omega⟩).1 ≤ 0 := Subtype.coe_le_coe.mpr <| by
      simpa using e.monotone (Fin.zero_le (e.symm ⟨0, h0m⟩))
    omega
  have hen1 : (e ⟨n - 1, by omega⟩).1 = n + 1 := by
    have hnm : n + 1 ∈ S :=
      Finset.mem_image.mpr ⟨t, Finset.mem_univ t, by simp [key, hne.symm]⟩
    have hle : n + 1 ≤ (e ⟨n - 1, by omega⟩).1 := Subtype.coe_le_coe.mpr <| by
      simpa using e.monotone
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt (e.symm ⟨n + 1, hnm⟩).isLt) :
          e.symm ⟨n + 1, hnm⟩ ≤ (⟨n - 1, by omega⟩ : Fin n))
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (e ⟨n - 1, by omega⟩).2
    have hle2 : key w ≤ n + 1 := by
      dsimp [key]; split_ifs <;>
        [omega; omega; exact Nat.succ_le_of_lt (Nat.lt_succ_of_lt (σ.symm w).isLt)]
    omega
  refine ⟨hn, σ', hlin', hkey_inj (by rw [hkey_σ', he0]; simp [key]),
    hkey_inj (by rw [hkey_σ', hen1]; simp [key, hne.symm])⟩

private lemma reachable_cycleGraph_of_doubleFlipStep {n : ℕ} {W : Type*} {Y : SimpleGraph W}
    {ρ₁ ρ₂ : (Yᶜ).AcyclicOrientation} (hstep : AcyclicOrientation.DoubleFlipStep ρ₁ ρ₂)
    {σ τ : Fin n ≃ W}
    (hσ : AcyclicOrientation.IsLinearExtensionOf ρ₁ σ)
    (hτ : AcyclicOrientation.IsLinearExtensionOf ρ₂ τ) :
    (friendsAndStrangers (cycleGraph n) Y).Reachable σ τ := by
  have pathReach := fun {σ' τ' : Fin n ≃ W} {ρ : (Yᶜ).AcyclicOrientation}
      (h1 : AcyclicOrientation.IsLinearExtensionOf ρ σ')
      (h2 : AcyclicOrientation.IsLinearExtensionOf ρ τ') ↦
    (friendsAndStrangers_pathGraph_reachable_of_ofEquivFin_eq
      ((AcyclicOrientation.unique_ofLinearExtension h1).symm.trans
        (AcyclicOrientation.unique_ofLinearExtension h2))).mono
      (friendsAndStrangers_pathGraph_le_cycleGraph n Y)
  rcases hstep.eq_or_exists_doubleFlip with rfl | ⟨s, t, hs, ht, hadj, hne, rfl⟩
  · exact pathReach hσ hτ
  · obtain ⟨hn2, σ₁, hσ₁, hs0, ht1⟩ := exists_linearExtension_zero_last hσ hs ht hne
    let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨n - 1, by omega⟩
    have hcyc : (cycleGraph n).Adj i0 i1 := by
      rw [cycleGraph_eq_pathGraph_sup (by omega), sup_adj, fromEdgeSet_adj,
        Set.mem_singleton_iff, Sym2.eq_iff]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Fin.ne_of_lt (show (0 : ℕ) < n - 1 by omega)⟩
    have hadj_fs := friendsAndStrangers_adj_swap σ₁ hcyc
      (by rw [hs0, ht1]; exact by_contra fun hnY ↦ hadj ⟨hne, hnY⟩)
    have hσ₂ : AcyclicOrientation.IsLinearExtensionOf
        (AcyclicOrientation.doubleFlip ρ₁ s t hs ht hadj)
        ((Equiv.swap i0 i1).trans σ₁) := by
      simpa [i0, i1, hs0, ht1] using AcyclicOrientation.isLinearExtensionOf_doubleFlip_swap hσ₁
        (by omega) (by rw [hs0, ht1]; exact hadj) (by rw [hs0, ht1]; exact hne)
    exact (pathReach hσ hσ₁).trans (hadj_fs.reachable.trans (pathReach hσ₂ hτ))

/-- **Defant–Kravitz cycle-base reachability characterization**: two
bijections `σ, τ : Fin n ≃ W` lie in the same connected component of
`friendsAndStrangers (cycleGraph n) Y` if and only if their induced acyclic orientations on `Yᶜ`
are double-flip equivalent. -/
theorem friendsAndStrangers_cycleGraph_reachable_iff {n : ℕ} {W : Type*} {Y : SimpleGraph W}
    {σ τ : Fin n ≃ W} :
    (friendsAndStrangers (cycleGraph n) Y).Reachable σ τ ↔
      AcyclicOrientation.DoubleFlipEquiv
        (AcyclicOrientation.ofEquivFin Yᶜ σ.symm)
        (AcyclicOrientation.ofEquivFin Yᶜ τ.symm) := by
  refine ⟨Reachable.doubleFlipEquiv_of_cycleGraph, fun h ↦ ?_⟩
  have hgen : ∀ {ρ₁ ρ₂ : (Yᶜ).AcyclicOrientation}, AcyclicOrientation.DoubleFlipEquiv ρ₁ ρ₂ →
      ∀ {σ₁ σ₂ : Fin n ≃ W},
        AcyclicOrientation.IsLinearExtensionOf ρ₁ σ₁ →
        AcyclicOrientation.IsLinearExtensionOf ρ₂ σ₂ →
        (friendsAndStrangers (cycleGraph n) Y).Reachable σ₁ σ₂ := fun hde ↦ by
    induction hde with
    | refl =>
      intro σ₁ σ₂ h₁ h₂
      exact (friendsAndStrangers_pathGraph_reachable_of_ofEquivFin_eq
        ((AcyclicOrientation.unique_ofLinearExtension h₁).symm.trans
          (AcyclicOrientation.unique_ofLinearExtension h₂))).mono
        (friendsAndStrangers_pathGraph_le_cycleGraph n Y)
    | @tail ρ₂ ρ₃ _ hstep ih =>
      intro σ₁ σ₃ h₁ h₃
      obtain ⟨σ₂, h₂⟩ := AcyclicOrientation.exists_isLinearExtensionOf_of_equiv ⟨σ₁⟩ ρ₂
      exact (ih h₁ h₂).trans (reachable_cycleGraph_of_doubleFlipStep hstep h₂ h₃)
  exact hgen h (AcyclicOrientation.ofEquivFin_symm_isLinearExtensionOf σ)
    (AcyclicOrientation.ofEquivFin_symm_isLinearExtensionOf τ)

/-- The set `ℒ([α]_≈)` of linear extensions of orientations in a double-flip quotient class
`q : Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ)`. -/
def cycleGraphLinearExtensionSet {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (q : Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ)) : Set (Fin n ≃ W) :=
  Quotient.lift
    (fun ρ : (Yᶜ).AcyclicOrientation ↦
      AcyclicOrientation.doubleFlipLinearExtensionSet (n := n) ρ)
    (fun _ _ h ↦ AcyclicOrientation.doubleFlipLinearExtensionSet_eq_of_doubleFlipEquiv h) q

@[simp, grind =]
theorem cycleGraphLinearExtensionSet_mk {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (ρ : (Yᶜ).AcyclicOrientation) :
    cycleGraphLinearExtensionSet (n := n) Y ⟦ρ⟧ =
      AcyclicOrientation.doubleFlipLinearExtensionSet ρ := by rfl

@[grind =]
theorem mem_cycleGraphLinearExtensionSet_iff {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    {ρ : (Yᶜ).AcyclicOrientation} {σ : Fin n ≃ W} :
    σ ∈ cycleGraphLinearExtensionSet Y ⟦ρ⟧ ↔
      AcyclicOrientation.DoubleFlipEquiv ρ (AcyclicOrientation.ofEquivFin Yᶜ σ.symm) := by
  rw [cycleGraphLinearExtensionSet_mk, AcyclicOrientation.mem_doubleFlipLinearExtensionSet_iff]
  refine ⟨fun ⟨ρ', hde, hlin⟩ ↦ ?_,
    fun hde ↦ ⟨_, hde, AcyclicOrientation.ofEquivFin_symm_isLinearExtensionOf σ⟩⟩
  rwa [AcyclicOrientation.unique_ofLinearExtension hlin] at hde

/-- **Vertex-set characterization of cycle-base components**: for any
`ρ : (Yᶜ).AcyclicOrientation` and `σ ∈ AcyclicOrientation.doubleFlipLinearExtensionSet ρ`, the
connected component of `friendsAndStrangers (cycleGraph n) Y` containing `σ` has vertex set
`AcyclicOrientation.doubleFlipLinearExtensionSet ρ`. -/
theorem supp_connectedComponentMk_friendsAndStrangers_cycleGraph {n : ℕ} {W : Type*}
    {Y : SimpleGraph W} {ρ : (Yᶜ).AcyclicOrientation} {σ : Fin n ≃ W}
    (hσ : σ ∈ AcyclicOrientation.doubleFlipLinearExtensionSet ρ) :
    ((friendsAndStrangers (cycleGraph n) Y).connectedComponentMk σ).supp =
      AcyclicOrientation.doubleFlipLinearExtensionSet ρ := by
  rw [← cycleGraphLinearExtensionSet_mk]
  have hde := (mem_cycleGraphLinearExtensionSet_iff Y).mp hσ
  ext τ
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
    friendsAndStrangers_cycleGraph_reachable_iff, mem_cycleGraphLinearExtensionSet_iff]
  exact ⟨fun h ↦ hde.trans h.symm, fun h ↦ (hde.symm.trans h).symm⟩

/-- The unique connected component `H_{[α]_≈}` of `friendsAndStrangers (cycleGraph n) Y`
associated to `q : Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ)` when `Fin n ≃ W` is
nonempty. -/
noncomputable def cycleGraphComponent {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W))
    (q : Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ)) :
    (friendsAndStrangers (cycleGraph n) Y).ConnectedComponent :=
  Quotient.liftOn q
    (fun ρ ↦ (friendsAndStrangers (cycleGraph n) Y).connectedComponentMk
      (AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ).choose)
    (fun ρ₁ ρ₂ hde ↦ ConnectedComponent.sound
      (friendsAndStrangers_cycleGraph_reachable_iff.mpr <| by
        have h1 := AcyclicOrientation.unique_ofLinearExtension
          (AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ₁).choose_spec
        have h2 := AcyclicOrientation.unique_ofLinearExtension
          (AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ₂).choose_spec
        rw [← h1, ← h2]; exact hde))

/-- `cycleGraphComponent` on `⟦ρ⟧` equals the connected component of any
`σ ∈ AcyclicOrientation.doubleFlipLinearExtensionSet ρ`. -/
theorem cycleGraphComponent_mk_eq_mk {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) {ρ : (Yᶜ).AcyclicOrientation} {σ : Fin n ≃ W}
    (hσ : σ ∈ AcyclicOrientation.doubleFlipLinearExtensionSet ρ) :
    cycleGraphComponent Y hbij ⟦ρ⟧ =
      (friendsAndStrangers (cycleGraph n) Y).connectedComponentMk σ := by
  apply ConnectedComponent.sound
  rw [friendsAndStrangers_cycleGraph_reachable_iff,
    ← AcyclicOrientation.unique_ofLinearExtension
      (AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ).choose_spec]
  exact (mem_cycleGraphLinearExtensionSet_iff Y).mp hσ

@[simp, grind =]
theorem supp_cycleGraphComponent {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W))
    (q : Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ)) :
    (cycleGraphComponent Y hbij q).supp = cycleGraphLinearExtensionSet Y q := by
  induction q using Quotient.ind with
  | _ ρ =>
    exact supp_connectedComponentMk_friendsAndStrangers_cycleGraph
      (AcyclicOrientation.mem_doubleFlipLinearExtensionSet_iff.mpr ⟨ρ, .refl _,
        (AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ).choose_spec⟩)

@[grind =]
theorem mem_supp_cycleGraphComponent_iff {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W))
    (q : Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ)) (σ : Fin n ≃ W) :
    σ ∈ (cycleGraphComponent Y hbij q).supp ↔ σ ∈ cycleGraphLinearExtensionSet Y q := by
  rw [supp_cycleGraphComponent]

@[simp, grind =]
theorem cycleGraphComponent_mk_ofEquivFin {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (σ : Fin n ≃ W) :
    cycleGraphComponent Y hbij ⟦AcyclicOrientation.ofEquivFin Yᶜ σ.symm⟧ =
      (friendsAndStrangers (cycleGraph n) Y).connectedComponentMk σ :=
  cycleGraphComponent_mk_eq_mk Y hbij ((mem_cycleGraphLinearExtensionSet_iff Y).mpr (.refl _))

/-- Canonical bijection
`Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ) ≃
  (friendsAndStrangers (cycleGraph n) Y).ConnectedComponent`
when `Fin n ≃ W` is nonempty. -/
noncomputable def cycleGraphComponentEquiv {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) :
    Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ) ≃
      (friendsAndStrangers (cycleGraph n) Y).ConnectedComponent where
  toFun := cycleGraphComponent Y hbij
  invFun c := c.lift
    (fun σ ↦ Quotient.mk (AcyclicOrientation.doubleFlipSetoid Yᶜ)
      (AcyclicOrientation.ofEquivFin Yᶜ σ.symm))
    (fun σ₁ σ₂ p _ ↦ by
      have hde : AcyclicOrientation.DoubleFlipEquiv
          (AcyclicOrientation.ofEquivFin Yᶜ σ₁.symm)
          (AcyclicOrientation.ofEquivFin Yᶜ σ₂.symm) :=
        friendsAndStrangers_cycleGraph_reachable_iff.mp p.reachable
      exact Quotient.sound hde)
  left_inv q := by
    induction q using Quotient.ind with
    | _ ρ =>
      obtain ⟨σ, hσ⟩ := AcyclicOrientation.exists_isLinearExtensionOf_of_equiv hbij ρ
      rw [cycleGraphComponent_mk_eq_mk Y hbij
        (AcyclicOrientation.mem_doubleFlipLinearExtensionSet_iff.mpr ⟨ρ, .refl _, hσ⟩)]
      exact Quotient.sound (s := AcyclicOrientation.doubleFlipSetoid Yᶜ)
        (by rw [← AcyclicOrientation.unique_ofLinearExtension hσ])
  right_inv c := by
    induction c using ConnectedComponent.ind with
    | h σ => exact cycleGraphComponent_mk_ofEquivFin Y hbij σ

@[simp, grind =]
theorem cycleGraphComponentEquiv_apply {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (q : Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ)) :
    cycleGraphComponentEquiv Y hbij q = cycleGraphComponent Y hbij q := by rfl

@[simp, grind =]
theorem cycleGraphComponentEquiv_symm_mk {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (σ : Fin n ≃ W) :
    (cycleGraphComponentEquiv Y hbij).symm
      ((friendsAndStrangers (cycleGraph n) Y).connectedComponentMk σ) =
        ⟦AcyclicOrientation.ofEquivFin Yᶜ σ.symm⟧ := by rfl

/-- **Direct-sum decomposition**: `friendsAndStrangers (cycleGraph n) Y` is
isomorphic to `sigmaGraph` over `q : Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ)` of the
induced subgraphs on `cycleGraphLinearExtensionSet Y q`. -/
noncomputable def cycleGraphComponentsIso {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) :
    friendsAndStrangers (cycleGraph n) Y ≃g
      sigmaGraph fun q : Quotient (AcyclicOrientation.doubleFlipSetoid Yᶜ) ↦
        (friendsAndStrangers (cycleGraph n) Y).induce (cycleGraphLinearExtensionSet Y q) :=
  (friendsAndStrangers (cycleGraph n) Y).connectedComponentSigmaIso.trans <|
    sigmaGraphCongrIso (cycleGraphComponentEquiv Y hbij).symm fun c ↦
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, by
          have heq : c.supp =
              cycleGraphLinearExtensionSet Y ((cycleGraphComponentEquiv Y hbij).symm c) := by
            rw [← supp_cycleGraphComponent Y hbij ((cycleGraphComponentEquiv Y hbij).symm c),
              ← cycleGraphComponentEquiv_apply, (cycleGraphComponentEquiv Y hbij).apply_symm_apply]
          exact heq ▸ hσ⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, by
          change σ ∈ c.supp
          have heq : cycleGraphLinearExtensionSet Y ((cycleGraphComponentEquiv Y hbij).symm c) =
              c.supp := by
            rw [← supp_cycleGraphComponent Y hbij ((cycleGraphComponentEquiv Y hbij).symm c),
              ← cycleGraphComponentEquiv_apply, (cycleGraphComponentEquiv Y hbij).apply_symm_apply]
          exact heq ▸ hσ⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }

@[simp]
theorem cycleGraphComponentsIso_apply {n : ℕ} {W : Type*} (Y : SimpleGraph W)
    (hbij : Nonempty (Fin n ≃ W)) (σ : Fin n ≃ W) :
    cycleGraphComponentsIso Y hbij σ =
      ⟨⟦AcyclicOrientation.ofEquivFin Yᶜ σ.symm⟧,
        ⟨σ, (mem_cycleGraphLinearExtensionSet_iff Y).mpr (.refl _)⟩⟩ := by
  simp [cycleGraphComponentsIso]; rfl

end CycleComponents

end PaperLib.SimpleGraph
