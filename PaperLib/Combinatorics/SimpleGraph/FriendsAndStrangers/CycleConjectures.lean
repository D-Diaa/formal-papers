module

public import PaperLib.Combinatorics.SimpleGraph.FriendsAndStrangers.CycleConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Quadratic Diameter and Double-Flip Conjectures on Cycle-Base Friends-and-Strangers Graphs

This module formalizes the canonical Defant–Kravitz quadratic diameter and double-flip
conjectures, establishes real-constant and `Fintype`-polymorphic equivalences, proves under
standard Lean axioms the conditional reduction from `CycleQuadraticDiameterConjecture` to
`DoubleFlipQuadraticConjecture`, proves unconditional base cases (`n ≤ 2` and star graphs
`starGraph r`), and provides concrete positive and sharpness witnesses on `Fin 3` and `Fin 4`.

## Main declarations

- **Canonical open conjectures**:
  `PaperLib.SimpleGraph.CycleQuadraticDiameterConjecture`,
  `PaperLib.SimpleGraph.cycleQuadraticDiameterConjecture_def`,
  `PaperLib.SimpleGraph.cycleQuadraticDiameterConjecture_iff`,
  `PaperLib.SimpleGraph.cycleQuadraticDiameterConjecture_iff_real`,
  `PaperLib.SimpleGraph.CycleQuadraticDiameterConjecture.exists_const_fintype`,
  `PaperLib.SimpleGraph.cycleQuadraticDiameterConjecture_iff_exists_fintype`,
  `PaperLib.SimpleGraph.DoubleFlipQuadraticConjecture`,
  `PaperLib.SimpleGraph.doubleFlipQuadraticConjecture_def`,
  `PaperLib.SimpleGraph.doubleFlipQuadraticConjecture_iff`,
  `PaperLib.SimpleGraph.DoubleFlipQuadraticConjecture.exists_const_fintype`,
  `PaperLib.SimpleGraph.doubleFlipQuadraticConjecture_iff_exists_fintype`.
- **Conditional reduction and unconditional partial bounds**:
  `PaperLib.SimpleGraph.doubleFlipQuadraticConjecture_of_cycleQuadraticDiameterConjecture`,
  `PaperLib.SimpleGraph.diam_cycleGraph_le`,
  `PaperLib.SimpleGraph.diam_friendsAndStrangers_cycleGraph_starGraph_le`,
  `PaperLib.SimpleGraph.doubleFlipReachableLe_zero_of_card_le_two`,
  `PaperLib.SimpleGraph.diam_friendsAndStrangers_cycleGraph_le_of_le_two`.
- **Non-vacuity and sharpness witnesses**:
  `PaperLib.SimpleGraph.card_connectedComponent_friendsAndStrangers_pathGraph_starGraph_three`,
  `PaperLib.SimpleGraph.connected_friendsAndStrangers_cycleGraph_starGraph_three`,
  `PaperLib.SimpleGraph.not_connected_friendsAndStrangers_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_connected_friendsAndStrangers_cycleGraph_four_triangle_plus_isolated`.
-/

public section

open Function Relation

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Canonical open conjectures -/

section OpenConjectures

/-- **Cycle Quadratic Diameter Conjecture**: there exists a universal
constant `C : ℕ` such that for every `n : ℕ` and every `n`-vertex simple graph `Y`, every
connected component of `friendsAndStrangers (cycleGraph n) Y` has diameter at most `C * n ^ 2`. -/
def CycleQuadraticDiameterConjecture : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (Y : SimpleGraph (Fin n))
    (c : (friendsAndStrangers (cycleGraph n) Y).ConnectedComponent),
      c.toSimpleGraph.diam ≤ C * n ^ 2

/-- Definitional expansion of `PaperLib.SimpleGraph.CycleQuadraticDiameterConjecture`. -/
theorem cycleQuadraticDiameterConjecture_def :
    CycleQuadraticDiameterConjecture =
      (∃ C : ℕ, ∀ (n : ℕ) (Y : SimpleGraph (Fin n))
        (c : (friendsAndStrangers (cycleGraph n) Y).ConnectedComponent),
          c.toSimpleGraph.diam ≤ C * n ^ 2) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.CycleQuadraticDiameterConjecture`. -/
@[grind =]
theorem cycleQuadraticDiameterConjecture_iff :
    CycleQuadraticDiameterConjecture ↔
      ∃ C : ℕ, ∀ (n : ℕ) (Y : SimpleGraph (Fin n))
        (c : (friendsAndStrangers (cycleGraph n) Y).ConnectedComponent),
          c.toSimpleGraph.diam ≤ C * n ^ 2 := Iff.rfl

/-- Real-constant equivalence for `PaperLib.SimpleGraph.CycleQuadraticDiameterConjecture`. -/
theorem cycleQuadraticDiameterConjecture_iff_real :
    CycleQuadraticDiameterConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Y : SimpleGraph (Fin n))
        (c : (friendsAndStrangers (cycleGraph n) Y).ConnectedComponent),
          (c.toSimpleGraph.diam : ℝ) ≤ C * (n : ℝ) ^ 2 := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨max (C : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun n Y c ↦ ?_⟩,
    fun ⟨C, _, hC⟩ ↦ ⟨Nat.ceil C, fun n Y c ↦ ?_⟩⟩
  · have hnat : (c.toSimpleGraph.diam : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hC n Y c
    exact hnat.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hreal : (c.toSimpleGraph.diam : ℝ) ≤ ((Nat.ceil C : ℕ) : ℝ) * (n : ℝ) ^ 2 :=
      (hC n Y c).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (sq_nonneg _))
    exact_mod_cast hreal

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.diam = H.diam := by
  have he : G.ediam = H.ediam := by
    simp only [ediam_def]
    refine le_antisymm (iSup_le fun ⟨u, v⟩ ↦ ?_) (iSup_le fun ⟨x, y⟩ ↦ ?_)
    · rw [← φ.edist_eq u v]; exact le_iSup (fun p : W × W ↦ H.edist p.1 p.2) (φ u, φ v)
    · rw [← φ.symm.edist_eq x y]
      exact le_iSup (fun p : V × V ↦ G.edist p.1 p.2) (φ.symm x, φ.symm y)
  simp only [diam, he]

private def connectedComponentIsoOfGraphIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g (H.connectedComponentMk (φ c.out)).toSimpleGraph where
  toEquiv :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨φ v, by
        have hv' : G.connectedComponentMk v = c := hv
        have hr : G.Reachable c.out v := ConnectedComponent.exact ((Quot.out_eq c).trans hv'.symm)
        exact ConnectedComponent.sound (hr.map φ.toHom).symm⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨φ.symm w, by
        have hw' : H.connectedComponentMk w = H.connectedComponentMk (φ c.out) := hw
        have hr : H.Reachable (φ c.out) w := ConnectedComponent.exact hw'.symm
        have h2 := hr.map φ.symm.toHom
        change G.Reachable (φ.symm (φ c.out)) (φ.symm w) at h2
        rw [φ.symm_apply_apply] at h2
        exact (ConnectedComponent.sound h2).symm.trans (Quot.out_eq c)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (φ.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.apply_symm_apply w) }
  map_rel_iff' := fun {_ _} ↦ φ.map_rel_iff

/-- Instantiating `PaperLib.SimpleGraph.CycleQuadraticDiameterConjecture` on an arbitrary finite
vertex type `W`. -/
theorem CycleQuadraticDiameterConjecture.exists_const_fintype
    (h : CycleQuadraticDiameterConjecture) :
    ∃ C : ℕ, ∀ {W : Type*} [Fintype W] (Y : SimpleGraph W)
      (c : (friendsAndStrangers (cycleGraph (Fintype.card W)) Y).ConnectedComponent),
        c.toSimpleGraph.diam ≤ C * (Fintype.card W) ^ 2 := by
  obtain ⟨C, hC⟩ := h; refine ⟨C, fun {W} _ Y c ↦ ?_⟩
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let Y₀ : SimpleGraph (Fin (Fintype.card W)) := Y.comap e
  let φ : friendsAndStrangers (cycleGraph (Fintype.card W)) Y₀ ≃g
      friendsAndStrangers (cycleGraph (Fintype.card W)) Y :=
    friendsAndStrangersCongr Iso.refl ⟨e, fun {_ _} ↦ Iff.rfl⟩
  let c₀ := (friendsAndStrangers (cycleGraph (Fintype.card W)) Y₀).connectedComponentMk
    (φ.symm c.out)
  have hc_eq : c = (friendsAndStrangers (cycleGraph (Fintype.card W)) Y).connectedComponentMk
      (φ c₀.out) := by
    have h2 := (ConnectedComponent.exact (Quot.out_eq c₀).symm).map φ.toHom
    change (friendsAndStrangers (cycleGraph (Fintype.card W)) Y).Reachable
      (φ (φ.symm c.out)) (φ c₀.out) at h2
    rw [φ.apply_symm_apply] at h2
    exact (Quot.out_eq c).symm.trans (ConnectedComponent.sound h2)
  have hcomp_iso : c₀.toSimpleGraph ≃g c.toSimpleGraph :=
    (connectedComponentIsoOfGraphIso φ c₀).trans
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hc_eq.symm ▸ hx⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, hc_eq ▸ hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  rw [← iso_diam_eq hcomp_iso]
  exact hC (Fintype.card W) Y₀ c₀

/-- Arbitrary-`Fintype` equivalence for
`PaperLib.SimpleGraph.CycleQuadraticDiameterConjecture`. -/
theorem cycleQuadraticDiameterConjecture_iff_exists_fintype :
    CycleQuadraticDiameterConjecture ↔
      ∃ C : ℕ, ∀ {W : Type} [Fintype W] (Y : SimpleGraph W)
        (c : (friendsAndStrangers (cycleGraph (Fintype.card W)) Y).ConnectedComponent),
          c.toSimpleGraph.diam ≤ C * (Fintype.card W) ^ 2 := by
  refine ⟨fun h ↦ let ⟨C, hC⟩ := h.exists_const_fintype; ⟨C, fun Y c ↦ hC Y c⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun n Y c ↦ ?_⟩⟩
  have h := hC Y; rw [Fintype.card_fin] at h; exact h c

/-- **Double-Flip Quadratic Conjecture**: there exists a universal
constant `C : ℕ` such that any two double-flip equivalent acyclic orientations `α, β` of an
`n`-vertex simple graph `G` are connected by at most `C * n ^ 2` double-flips. -/
def DoubleFlipQuadraticConjecture : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α β : G.AcyclicOrientation),
    AcyclicOrientation.DoubleFlipEquiv α β →
      AcyclicOrientation.DoubleFlipReachableLe (C * n ^ 2) α β

/-- Definitional expansion of `PaperLib.SimpleGraph.DoubleFlipQuadraticConjecture`. -/
theorem doubleFlipQuadraticConjecture_def :
    DoubleFlipQuadraticConjecture =
      (∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α β : G.AcyclicOrientation),
        AcyclicOrientation.DoubleFlipEquiv α β →
          AcyclicOrientation.DoubleFlipReachableLe (C * n ^ 2) α β) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.DoubleFlipQuadraticConjecture`. -/
@[grind =]
theorem doubleFlipQuadraticConjecture_iff :
    DoubleFlipQuadraticConjecture ↔
      ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α β : G.AcyclicOrientation),
        AcyclicOrientation.DoubleFlipEquiv α β →
          AcyclicOrientation.DoubleFlipReachableLe (C * n ^ 2) α β := Iff.rfl

private def acyclicOrientationCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (α : G.AcyclicOrientation) : H.AcyclicOrientation where
  toDigraph := ⟨fun u v ↦ α.toDigraph.Adj (φ.symm u) (φ.symm v)⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      exact fun h1 h2 ↦ α.not_adj_symm h1 h2
    · ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj]
      change α.toDigraph.Adj (φ.symm u) (φ.symm v) ∨ α.toDigraph.Adj (φ.symm v) (φ.symm u) ↔
        H.Adj u v
      rw [← α.adj_iff_or_rev, φ.symm.map_adj_iff]
  isAcyclic := by
    have hlift : ∀ {u v : W},
        TransGen (fun x y : W ↦ α.toDigraph.Adj (φ.symm x) (φ.symm y)) u v →
        TransGen α.toDigraph.Adj (φ.symm u) (φ.symm v) := fun h ↦ by
      induction h with | single hx => exact .single hx | tail _ hx ih => exact ih.tail hx
    exact fun w hw ↦ α.isAcyclic (φ.symm w) (hlift hw)

@[simp]
private lemma acyclicOrientationCongr_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (α : G.AcyclicOrientation) (u v : W) :
    (acyclicOrientationCongr φ α).toDigraph.Adj u v ↔
      α.toDigraph.Adj (φ.symm u) (φ.symm v) := Iff.rfl

private lemma acyclicOrientationCongr_inFlipStep {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {α₁ α₂ : G.AcyclicOrientation}
    (h : AcyclicOrientation.InFlipStep α₁ α₂) :
    AcyclicOrientation.InFlipStep (acyclicOrientationCongr φ α₁)
      (acyclicOrientationCongr φ α₂) := by
  obtain ⟨s, hs, rfl⟩ := AcyclicOrientation.inFlipStep_iff_exists_inFlip.mp h
  have hs' : (acyclicOrientationCongr φ α₁).toDigraph.IsSource (φ s) := by
    rw [Digraph.isSource_iff] at hs ⊢; intro u hu
    rw [acyclicOrientationCongr_adj, φ.symm_apply_apply] at hu; exact hs (φ.symm u) hu
  refine AcyclicOrientation.inFlipStep_iff_exists_inFlip.mpr ⟨φ s, hs', ?_⟩
  ext u v; rw [acyclicOrientationCongr_adj, AcyclicOrientation.inFlip_toDigraph_adj,
    AcyclicOrientation.inFlip_toDigraph_adj, acyclicOrientationCongr_adj,
    acyclicOrientationCongr_adj]
  simp [φ.symm_apply_eq]

private lemma acyclicOrientationCongr_doubleFlipStep {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {α₁ α₂ : G.AcyclicOrientation}
    (h : AcyclicOrientation.DoubleFlipStep α₁ α₂) :
    AcyclicOrientation.DoubleFlipStep (acyclicOrientationCongr φ α₁)
      (acyclicOrientationCongr φ α₂) := by
  obtain ⟨s, t, hs, ht, hadj, hne, ρm, h1, h2⟩ := h
  have hs' : (acyclicOrientationCongr φ α₁).toDigraph.IsSource (φ s) := by
    rw [Digraph.isSource_iff] at hs ⊢; intro u hu
    rw [acyclicOrientationCongr_adj, φ.symm_apply_apply] at hu; exact hs (φ.symm u) hu
  have ht' : (acyclicOrientationCongr φ α₁).toDigraph.IsSink (φ t) := by
    rw [Digraph.isSink_iff] at ht ⊢; intro w hw
    rw [acyclicOrientationCongr_adj, φ.symm_apply_apply] at hw; exact ht (φ.symm w) hw
  exact ⟨φ s, φ t, hs', ht', fun hadj' ↦ hadj (φ.map_adj_iff.mp hadj'),
    φ.injective.ne hne, acyclicOrientationCongr φ ρm,
    acyclicOrientationCongr_inFlipStep φ h1, acyclicOrientationCongr_inFlipStep φ h2⟩

private lemma acyclicOrientationCongr_doubleFlipEquiv {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {α₁ α₂ : G.AcyclicOrientation}
    (h : AcyclicOrientation.DoubleFlipEquiv α₁ α₂) :
    AcyclicOrientation.DoubleFlipEquiv (acyclicOrientationCongr φ α₁)
      (acyclicOrientationCongr φ α₂) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (.single (acyclicOrientationCongr_doubleFlipStep φ hstep))

private lemma acyclicOrientationCongr_doubleFlipReachableLe {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} {α₁ α₂ : G.AcyclicOrientation}
    (h : AcyclicOrientation.DoubleFlipReachableLe k α₁ α₂) :
    AcyclicOrientation.DoubleFlipReachableLe k (acyclicOrientationCongr φ α₁)
      (acyclicOrientationCongr φ α₂) := by
  induction h with
  | refl k' _ => exact .refl k' _
  | step hstep _ ih => exact .step (acyclicOrientationCongr_doubleFlipStep φ hstep) ih

private lemma acyclicOrientationCongr_symm_self {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (α : H.AcyclicOrientation) :
    acyclicOrientationCongr φ (acyclicOrientationCongr φ.symm α) = α := by
  ext u v; simp

/-- Instantiating `PaperLib.SimpleGraph.DoubleFlipQuadraticConjecture` on an arbitrary finite
vertex type `W`. -/
theorem DoubleFlipQuadraticConjecture.exists_const_fintype
    (h : DoubleFlipQuadraticConjecture) :
    ∃ C : ℕ, ∀ {W : Type*} [Fintype W] (G : SimpleGraph W) (α β : G.AcyclicOrientation),
      AcyclicOrientation.DoubleFlipEquiv α β →
        AcyclicOrientation.DoubleFlipReachableLe (C * (Fintype.card W) ^ 2) α β := by
  obtain ⟨C, hC⟩ := h; refine ⟨C, fun {W} _ G α β hde ↦ ?_⟩
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let φ : G.comap e ≃g G := ⟨e, fun {_ _} ↦ Iff.rfl⟩
  have hreach := acyclicOrientationCongr_doubleFlipReachableLe φ
    (hC _ (G.comap e) _ _ (acyclicOrientationCongr_doubleFlipEquiv φ.symm hde))
  rwa [acyclicOrientationCongr_symm_self, acyclicOrientationCongr_symm_self] at hreach

/-- Arbitrary-`Fintype` equivalence for
`PaperLib.SimpleGraph.DoubleFlipQuadraticConjecture`. -/
theorem doubleFlipQuadraticConjecture_iff_exists_fintype :
    DoubleFlipQuadraticConjecture ↔
      ∃ C : ℕ, ∀ {W : Type} [Fintype W] (G : SimpleGraph W) (α β : G.AcyclicOrientation),
        AcyclicOrientation.DoubleFlipEquiv α β →
          AcyclicOrientation.DoubleFlipReachableLe (C * (Fintype.card W) ^ 2) α β := by
  refine ⟨fun h ↦ let ⟨C, hC⟩ := h.exists_const_fintype; ⟨C, fun G α β hde ↦ hC G α β hde⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun n G α β hde ↦ ?_⟩⟩
  simpa only [Fintype.card_fin] using hC G α β hde

/-- **Conditional reduction under standard Lean axioms**: `CycleQuadraticDiameterConjecture` implies
`DoubleFlipQuadraticConjecture`. -/
theorem doubleFlipQuadraticConjecture_of_cycleQuadraticDiameterConjecture
    (h : CycleQuadraticDiameterConjecture) : DoubleFlipQuadraticConjecture := by
  classical
  obtain ⟨C, hC⟩ := h; refine ⟨C, fun n G α β hde ↦ ?_⟩
  let φ : (Gᶜ)ᶜ ≃g G := ⟨Equiv.refl _, fun {u v} ↦ by simp⟩
  let α' := acyclicOrientationCongr φ.symm α; let β' := acyclicOrientationCongr φ.symm β
  obtain ⟨σ, hσ⟩ := AcyclicOrientation.exists_isLinearExtensionOf_of_equiv ⟨Equiv.refl (Fin n)⟩ α'
  obtain ⟨τ, hτ⟩ := AcyclicOrientation.exists_isLinearExtensionOf_of_equiv ⟨Equiv.refl (Fin n)⟩ β'
  have hreach : (friendsAndStrangers (cycleGraph n) Gᶜ).Reachable σ τ := by
    rw [friendsAndStrangers_cycleGraph_reachable_iff,
      ← AcyclicOrientation.unique_ofLinearExtension hσ,
      ← AcyclicOrientation.unique_ofLinearExtension hτ]
    exact acyclicOrientationCongr_doubleFlipEquiv φ.symm hde
  let c := (friendsAndStrangers (cycleGraph n) Gᶜ).connectedComponentMk σ
  have hτ_mem : τ ∈ c.supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact hreach.symm
  have hσ_mem : σ ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff]
  have : Nonempty c := ⟨⟨σ, hσ_mem⟩⟩
  have hconn : c.toSimpleGraph.Connected := c.connected_toSimpleGraph
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨σ, hσ_mem⟩ ⟨τ, hτ_mem⟩
  have hdist_le : c.toSimpleGraph.dist ⟨σ, hσ_mem⟩ ⟨τ, hτ_mem⟩ ≤ C * n ^ 2 :=
    (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)).trans (hC n Gᶜ c)
  let q : (friendsAndStrangers (cycleGraph n) Gᶜ).Walk σ τ := p.map c.toSimpleGraph_hom
  have hq_len : q.length ≤ C * n ^ 2 := (Walk.length_map _ _).trans_le (hp ▸ hdist_le)
  have hwalk_de := AcyclicOrientation.DoubleFlipReachableLe.of_walk_cycleGraph q
  rw [← AcyclicOrientation.unique_ofLinearExtension hσ,
    ← AcyclicOrientation.unique_ofLinearExtension hτ] at hwalk_de
  simpa [α', β', acyclicOrientationCongr_symm_self] using
    acyclicOrientationCongr_doubleFlipReachableLe φ (hwalk_de.mono hq_len)

/-- Upper bound on the diameter of `cycleGraph m` (`1 ≤ m`): `(cycleGraph m).diam ≤ m / 2`. -/
theorem diam_cycleGraph_le {m : ℕ} (hm : 1 ≤ m) : (cycleGraph m).diam ≤ m / 2 := by
  have : NeZero m := ⟨by omega⟩
  have hwalk_add : ∀ (u : Fin m) (k : ℕ),
      ∃ p : (cycleGraph m).Walk u (u + ⟨k % m, Nat.mod_lt k (by omega)⟩), p.length ≤ k := by
    intro u k; induction k with
    | zero => exact ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      rcases Nat.eq_or_lt_of_le hm with rfl | hm2
      · exact ⟨Walk.nil.copy rfl (Subsingleton.elim _ _), by simp⟩
      · let v := u + ⟨k % m, Nat.mod_lt k (by omega)⟩
        let w := u + ⟨(k + 1) % m, Nat.mod_lt (k + 1) (by omega)⟩
        have hw : w = v + 1 := by
          ext; dsimp [v, w]
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.add_mod, add_assoc]
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
        have hadj : (cycleGraph (t + 2)).Adj v w := by
          rw [hw, cycleGraph_adj]; exact Or.inr (add_sub_cancel_left v 1)
        exact ⟨p.concat hadj, by rw [Walk.length_concat]; omega⟩
  have hed : (cycleGraph m).ediam ≤ (m / 2 : ℕ) := ediam_le_of_edist_le fun u v ↦ by
    let d := (v - u).1
    rcases le_or_gt d (m / 2) with hd | hd
    · obtain ⟨p, hp⟩ := hwalk_add u d
      have huv : u + ⟨d % m, Nat.mod_lt d (by omega)⟩ = v := Fin.ext (by
        simp [d, Nat.mod_eq_of_lt (v - u).isLt, add_sub_cancel])
      exact (edist_le (p.copy rfl huv)).trans
        (by simpa using ENat.natCast_le_natCast.mpr (hp.trans hd))
    · let d' := (u - v).1
      have hd'_le : d' ≤ m / 2 := by
        have hne : v - u ≠ 0 := fun h ↦ by
          have : u = v := (sub_eq_zero.mp h).symm; subst this; simp [d] at hd
        have hvu : d' = m - d := by
          dsimp [d, d']; rw [show u - v = -(v - u) from (neg_sub v u).symm, Fin.val_neg]
          simp only [hne, ↓reduceIte]
        omega
      obtain ⟨p, hp⟩ := hwalk_add v d'
      have hvu : v + ⟨d' % m, Nat.mod_lt d' (by omega)⟩ = u := Fin.ext (by
        simp [d', Nat.mod_eq_of_lt (u - v).isLt, add_sub_cancel])
      exact (edist_le (p.copy rfl hvu).reverse).trans
        (by simpa using ENat.natCast_le_natCast.mpr (hp.trans hd'_le))
  exact ENat.toNat_le_of_le_natCast hed

/-- Unconditional quadratic diameter bound on all star graphs (`2 ≤ n`): every component of
`friendsAndStrangers (cycleGraph n) (starGraph r)` has diameter at most `n ^ 2`. -/
theorem diam_friendsAndStrangers_cycleGraph_starGraph_le {n : ℕ} (hn : 2 ≤ n) {W : Type*}
    (r : W) (c : (friendsAndStrangers (cycleGraph n) (starGraph r)).ConnectedComponent) :
    c.toSimpleGraph.diam ≤ n ^ 2 := by
  rw [← iso_diam_eq (cycleGraphStarGraphComponentIso hn r c)]
  calc (cycleGraph (n * (n - 1))).diam ≤ n * (n - 1) / 2 :=
        diam_cycleGraph_le (Nat.mul_pos (by omega) (by omega))
    _ ≤ n * (n - 1) := Nat.div_le_self _ 2
    _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    _ = n ^ 2 := (sq n).symm

/-- Unconditional base case (`n ≤ 2`) for `PaperLib.SimpleGraph.DoubleFlipQuadraticConjecture`: for
`n ≤ 2`, `DoubleFlipEquiv α β` implies `α = β`, hence `DoubleFlipReachableLe 0 α β`. -/
theorem doubleFlipReachableLe_zero_of_card_le_two {n : ℕ} (hn : n ≤ 2)
    (G : SimpleGraph (Fin n)) (α β : G.AcyclicOrientation)
    (h : AcyclicOrientation.DoubleFlipEquiv α β) :
    AcyclicOrientation.DoubleFlipReachableLe 0 α β := by
  have heq : ∀ {ρ₁ ρ₂ : G.AcyclicOrientation},
      AcyclicOrientation.DoubleFlipStep ρ₁ ρ₂ → ρ₁ = ρ₂ := by
    intro ρ₁ ρ₂ hstep
    rcases hstep.eq_or_exists_doubleFlip with rfl | ⟨s, t, hs, ht, hadj, hne, rfl⟩
    · rfl
    · have hn2 : n = 2 := by
        have hlt : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨s, t, hne⟩
        rw [Fintype.card_fin] at hlt; omega
      subst hn2
      have hG_bot : ∀ x y : Fin 2, ¬ G.Adj x y := fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> fin_cases s <;> fin_cases t <;>
          first | exact (hne rfl).elim | exact (G.irrefl hxy) | exact hadj hxy | exact hadj hxy.symm
      ext u v; exact ⟨fun h ↦ (hG_bot u v (ρ₁.adj_of_toDigraph_adj h)).elim,
        fun h ↦ (hG_bot u v (AcyclicOrientation.adj_of_toDigraph_adj _ h)).elim⟩
  have hid : α = β := by
    induction h with | refl => rfl | tail _ hstep ih => exact ih.trans (heq hstep)
  subst hid; exact .refl 0 α

/-- Unconditional base case (`n ≤ 2`) for
`PaperLib.SimpleGraph.CycleQuadraticDiameterConjecture`. -/
theorem diam_friendsAndStrangers_cycleGraph_le_of_le_two {n : ℕ} (hn : n ≤ 2)
    (Y : SimpleGraph (Fin n)) (c : (friendsAndStrangers (cycleGraph n) Y).ConnectedComponent) :
    c.toSimpleGraph.diam ≤ n ^ 2 := by
  refine ENat.toNat_le_of_le_natCast (ediam_le_of_edist_le fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ ?_)
  rcases eq_or_ne σ τ with rfl | hne
  · simp
  · have h2 : n = 2 := by
      by_contra hn2
      have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
      exact hne (Subsingleton.elim σ τ)
    subst h2
    obtain ⟨p⟩ := c.reachable_of_mem_supp hσ hτ
    have hadj : c.toSimpleGraph.Adj ⟨σ, hσ⟩ ⟨τ, hτ⟩ := by
      cases p with
      | nil => exact (hne rfl).elim
      | @cons _ z _ hadj _ =>
        have hz : z = τ := by
          have hne1 : σ ≠ z := hadj.ne
          fin_cases σ <;> fin_cases z <;> fin_cases τ <;>
            first | exact (hne rfl).elim | exact (hne1 rfl).elim | rfl
        subst hz; exact hadj
    exact (edist_le (Walk.cons hadj .nil)).trans (by norm_num)

end OpenConjectures

/-! ### 2. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isAcyclic_fin_of_no_two_step {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → G.Adj x y → G.Adj y z → False) :
    G.IsAcyclic := by
  intro v p hp
  have hlen := hp.three_le_length
  exact h (p.getVert 0) (p.getVert 1) (p.getVert 2)
    (p.adj_getVert_succ (by omega)).ne (p.adj_getVert_succ (by omega)).ne
    (hp.getVert_injOn'.ne (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) (by decide : (0 : ℕ) ≠ 2))
    (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ (by omega))

/-- Positive witness for path-base component decomposition:
`friendsAndStrangers (pathGraph 3) (starGraph 0)` has exactly `2` connected components. -/
theorem card_connectedComponent_friendsAndStrangers_pathGraph_starGraph_three :
    Fintype.card (friendsAndStrangers (pathGraph 3) (starGraph (0 : Fin 3))).ConnectedComponent =
      2 := by
  classical
  rw [← Fintype.card_congr (pathGraphComponentEquiv (starGraph (0 : Fin 3)) ⟨Equiv.refl (Fin 3)⟩)]
  let ρ₁ : (starGraph (0 : Fin 3))ᶜ.AcyclicOrientation :=
    AcyclicOrientation.ofEquivFin _ (Equiv.refl (Fin 3))
  let ρ₂ : (starGraph (0 : Fin 3))ᶜ.AcyclicOrientation :=
    AcyclicOrientation.ofEquivFin _ (Equiv.swap 1 2)
  have hne : ρ₁ ≠ ρ₂ := fun h ↦ by
    have h12 : ρ₁.toDigraph.Adj 1 2 :=
      (AcyclicOrientation.ofEquivFin_adj_iff _ _ _ _).mpr (by decide)
    have h2 : ρ₂.toDigraph.Adj 1 2 := h ▸ h12
    rw [AcyclicOrientation.ofEquivFin_adj_iff] at h2
    exact absurd h2.2 (by decide)
  have honly_base : ∀ u v : Fin 3, (starGraph (0 : Fin 3))ᶜ.Adj u v →
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by decide
  have hall : ∀ ρ : (starGraph (0 : Fin 3))ᶜ.AcyclicOrientation, ρ = ρ₁ ∨ ρ = ρ₂ := fun ρ ↦ by
    rcases ρ.adj_iff_or_rev.mp (by decide : (starGraph (0 : Fin 3))ᶜ.Adj 1 2) with h | h
    · refine Or.inl ?_; ext u v; rw [AcyclicOrientation.ofEquivFin_adj_iff]
      refine ⟨fun huv ↦ ?_, fun h1 ↦ ?_⟩
      · rcases honly_base u v (ρ.adj_of_toDigraph_adj huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · exact (ρ.not_adj_symm h huv).elim
      · have h12 : u = 1 ∧ v = 2 := by
          have : ∀ a b : Fin 3,
              (starGraph (0 : Fin 3))ᶜ.Adj a b ∧
                (Equiv.refl (Fin 3)).symm a < (Equiv.refl (Fin 3)).symm b →
              a = 1 ∧ b = 2 := by decide
          exact this u v h1
        rw [h12.1, h12.2]; exact h
    · refine Or.inr ?_; ext u v; rw [AcyclicOrientation.ofEquivFin_adj_iff]
      refine ⟨fun huv ↦ ?_, fun h1 ↦ ?_⟩
      · rcases honly_base u v (ρ.adj_of_toDigraph_adj huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (ρ.not_adj_symm h huv).elim
        · decide
      · have h21 : u = 2 ∧ v = 1 := by
          have : ∀ a b : Fin 3,
              (starGraph (0 : Fin 3))ᶜ.Adj a b ∧
                (Equiv.swap (1 : Fin 3) 2).symm a < (Equiv.swap (1 : Fin 3) 2).symm b →
              a = 2 ∧ b = 1 := by decide
          exact this u v h1
        rw [h21.1, h21.2]; exact h
  have huniv : (Finset.univ : Finset (starGraph (0 : Fin 3))ᶜ.AcyclicOrientation) = {ρ₁, ρ₂} := by
    ext ρ; simp [hall ρ]
  rw [Fintype.card_eq_nat_card, Nat.card_eq_fintype_card]
  change (Finset.univ : Finset (starGraph (0 : Fin 3))ᶜ.AcyclicOrientation).card = 2
  rw [huniv, Finset.card_pair hne]

/-- Positive witness for cycle connectivity and star-on-cycle structure:
`friendsAndStrangers (cycleGraph 3) (starGraph 0)` is connected and its unique component is
isomorphic to `cycleGraph 6`. -/
theorem connected_friendsAndStrangers_cycleGraph_starGraph_three :
    (friendsAndStrangers (cycleGraph 3) (starGraph (0 : Fin 3))).Connected ∧
      ∀ c : (friendsAndStrangers (cycleGraph 3) (starGraph (0 : Fin 3))).ConnectedComponent,
        Nonempty (cycleGraph 6 ≃g c.toSimpleGraph) := by
  refine ⟨?_, fun c ↦
    ⟨cycleGraphStarGraphComponentIso (by decide) 0 c⟩⟩
  rw [connected_friendsAndStrangers_cycleGraph_iff_forall_dvd (by decide) (Fintype.card_fin 3)]
  refine ⟨isAcyclic_fin_of_no_two_step _ (by decide), fun d hd ↦ ?_⟩
  have hno0 : ∀ w : Fin 3, ¬ (starGraph (0 : Fin 3))ᶜ.Adj 0 w := by decide
  have hsupp : ((starGraph (0 : Fin 3))ᶜ.connectedComponentMk 0).supp = {0} := by
    ext x; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ .refl _⟩
    cases p.reverse with
    | nil => rfl
    | @cons _ w _ hadj _ => exact (hno0 w hadj).elim
  have hcard1 : Nat.card ((starGraph (0 : Fin 3))ᶜ.connectedComponentMk 0) = 1 := by
    rw [← ConnectedComponent.ncard_supp, hsupp, Set.ncard_singleton]
  exact Nat.eq_one_of_dvd_one (hcard1 ▸ hd _)

private lemma cycleGraph_four_compl_walk_parity {a b : Fin 4} (q : (cycleGraph 4)ᶜ.Walk a b) :
    (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) := by
  have hadj_par : ∀ u w : Fin 4, (cycleGraph 4)ᶜ.Adj u w → (u = 0 ∨ u = 2) → (w = 0 ∨ w = 2) := by
    decide
  intro ha; induction q with
  | nil => exact ha
  | @cons u w _ hadj _ ih => exact ih (hadj_par u w hadj ha)

/-- Sharpness witness for the `gcd = 1` condition in the cycle connectivity criterion:
`(cycleGraph 4)ᶜ` is a forest (two disjoint edges `{0, 2}` and `{1, 3}`), yet `gcd(2, 2) = 2 ≠ 1`,
so `friendsAndStrangers (cycleGraph 4) (cycleGraph 4)` is disconnected. -/
theorem not_connected_friendsAndStrangers_cycleGraph_four :
    (cycleGraph 4)ᶜ.IsAcyclic ∧
      ¬ (friendsAndStrangers (cycleGraph 4) (cycleGraph 4)).Connected := by
  refine ⟨isAcyclic_fin_of_no_two_step _ (by decide), fun hconn ↦ ?_⟩
  rw [connected_friendsAndStrangers_cycleGraph_iff_forall_dvd (by decide) (Fintype.card_fin 4)]
    at hconn
  have hnot02 : ∀ a : Fin 4, ¬ (a = 0 ∨ a = 2) → a = 1 ∨ a = 3 := by decide
  have hnot13 : ∀ b : Fin 4, ¬ (b = 1 ∨ b = 3) → b = 0 ∨ b = 2 := by decide
  have hall4 : ∀ v : Fin 4, v = 0 ∨ v = 2 ∨ v = 1 ∨ v = 3 := by decide
  have h2 : (2 : ℕ) = 1 := hconn.2 2 fun c ↦ by
    have hmem : ∀ a b : Fin 4, (cycleGraph 4)ᶜ.Reachable a b ↔
        ((a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∨ (a = 1 ∨ a = 3) ∧ (b = 1 ∨ b = 3)) := by
      refine fun a b ↦ ⟨fun ⟨q⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases ha : a = 0 ∨ a = 2
        · exact Or.inl ⟨ha, cycleGraph_four_compl_walk_parity q ha⟩
        · refine Or.inr ⟨hnot02 a ha, ?_⟩
          by_contra hb
          exact ha (cycleGraph_four_compl_walk_parity q.reverse (hnot13 b hb))
      · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          [rcases ha with rfl | rfl <;> rcases hb with rfl | rfl;
           rcases ha with rfl | rfl <;> rcases hb with rfl | rfl] <;>
          first | exact .refl _ | exact Adj.reachable (by decide)
    have hsupp : ∃ a b : Fin 4, a ≠ b ∧ c.supp = {a, b} := by
      have hv : c = (cycleGraph 4)ᶜ.connectedComponentMk c.out := (Quot.out_eq c).symm
      rcases hall4 c.out with h | h | h | h
      · refine ⟨0, 2, by decide, ?_⟩; ext x
        rw [hv, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hmem]; simp [h]
      · refine ⟨0, 2, by decide, ?_⟩; ext x
        rw [hv, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hmem]; simp [h]
      · refine ⟨1, 3, by decide, ?_⟩; ext x
        rw [hv, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hmem]; simp [h]
      · refine ⟨1, 3, by decide, ?_⟩; ext x
        rw [hv, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hmem]; simp [h]
    obtain ⟨a, b, hab, hset⟩ := hsupp
    rw [← ConnectedComponent.ncard_supp, hset, Set.ncard_pair hab]
  omega

/-- Sharpness witness for `IsAcyclic` in the cycle connectivity criterion: for `n = 4` and
`Y = (fromEdgeSet {s(0, 1), s(1, 2), s(2, 0)})ᶜ`, `Yᶜ` has component sizes `3` and `1` (hence
`gcd(3, 1) = 1`), yet contains a `3`-cycle, so `friendsAndStrangers (cycleGraph 4) Y` is
disconnected. -/
theorem not_connected_friendsAndStrangers_cycleGraph_four_triangle_plus_isolated :
    let Y : SimpleGraph (Fin 4) := (fromEdgeSet {s((0 : Fin 4), 1), s(1, 2), s(2, 0)})ᶜ
    (∀ d : ℕ, (∀ c : (Yᶜ).ConnectedComponent, d ∣ Nat.card c) → d = 1) ∧
      ¬ (friendsAndStrangers (cycleGraph 4) Y).Connected := by
  intro Y
  have hY_c : Yᶜ = fromEdgeSet {s((0 : Fin 4), 1), s(1, 2), s(2, 0)} := compl_compl _
  have hno3 : ∀ w : Fin 4,
      ¬ (fromEdgeSet {s((0 : Fin 4), 1), s(1, 2), s(2, 0)}).Adj 3 w := by decide
  have hgcd : ∀ d : ℕ, (∀ c : (Yᶜ).ConnectedComponent, d ∣ Nat.card c) → d = 1 := by
    intro d hd
    have hsupp3 : ((Yᶜ).connectedComponentMk 3).supp = {3} := by
      ext x; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ .refl _⟩
      cases p.reverse with
      | nil => rfl
      | @cons _ w _ hadj _ => rw [hY_c] at hadj; exact (hno3 w hadj).elim
    have hcard1 : Nat.card ((Yᶜ).connectedComponentMk 3) = 1 := by
      rw [← ConnectedComponent.ncard_supp, hsupp3, Set.ncard_singleton]
    exact Nat.eq_one_of_dvd_one (hcard1 ▸ hd _)
  refine ⟨hgcd, fun hconn ↦ ?_⟩
  rw [connected_friendsAndStrangers_cycleGraph_iff_forall_dvd (by decide) (Fintype.card_fin 4)]
    at hconn
  let tri : (Yᶜ).Walk (0 : Fin 4) 0 :=
    Walk.cons (show (Yᶜ).Adj 0 1 by rw [hY_c, fromEdgeSet_adj]; decide)
      (Walk.cons (show (Yᶜ).Adj 1 2 by rw [hY_c, fromEdgeSet_adj]; decide)
        (Walk.cons (show (Yᶜ).Adj 2 0 by rw [hY_c, fromEdgeSet_adj]; decide) .nil))
  exact hconn.1 tri ⟨⟨⟨by simp [tri]⟩, by simp [tri]⟩, by simp [tri]⟩

end Witnesses

end PaperLib.SimpleGraph
