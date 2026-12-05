module

public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Fortuin–Kasteleyn Random Cluster Measures, Bond Percolation, Ising Bridge, and FKG Monotonicity

Finite-volume Fortuin–Kasteleyn (FK) random cluster model on finite graphs `G : SimpleGraph V`
over `G.edgeSet → Bool`: open-edge/component counts, single-edge-flip jumps and supermodularity,
FK weights/partition/measure, exact $q = 1$ bond percolation bridge, exact $q = 2$ Edwards–Sokal
and Ising partition bridge, Holley/FKG monotonicity for $q \ge 1$, $K_2$/$K_3$ witnesses, and
$q = 1/2$ sharpness.
-/

@[expose] public section

namespace SimpleGraph

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Open-edge and connected-component statistics -/

section OpenEdgeCount

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of open edges $o(\omega) = |\{e \in E(G) \mid \omega(e) = \mathrm{true}\}|$. -/
def openEdgeCount (ω : G.edgeSet → Bool) : ℕ := (Finset.univ.filter fun e ↦ ω e = true).card

/-- Definitional unfolding of `openEdgeCount`. -/
theorem openEdgeCount_def (ω : G.edgeSet → Bool) :
    G.openEdgeCount ω = (Finset.univ.filter fun e ↦ ω e = true).card := rfl

@[simp, grind =] theorem openEdgeCount_false : G.openEdgeCount (fun _ ↦ false) = 0 := by
  simp [openEdgeCount_def]

@[simp, grind =] theorem openEdgeCount_true :
    G.openEdgeCount (fun _ ↦ true) = Fintype.card G.edgeSet := by simp [openEdgeCount_def]

/-- Every bond configuration has at most `Fintype.card G.edgeSet` open edges. -/
theorem openEdgeCount_le_card_edgeSet (ω : G.edgeSet → Bool) :
    G.openEdgeCount ω ≤ Fintype.card G.edgeSet :=
  (Finset.card_filter_le (Finset.univ : Finset G.edgeSet) _).trans_eq Finset.card_univ

/-- `openEdgeCount` is monotone on bond configurations. -/
theorem openEdgeCount_mono : Monotone G.openEdgeCount := fun _ _ hle ↦
  Finset.card_le_card fun e he ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact Bool.le_iff_imp.mp (hle e) he

/-- Lattice modularity of `openEdgeCount`. -/
theorem openEdgeCount_sup_add_inf (ω ω' : G.edgeSet → Bool) :
    G.openEdgeCount (ω ⊔ ω') + G.openEdgeCount (ω ⊓ ω') =
      G.openEdgeCount ω + G.openEdgeCount ω' := by
  classical
  rw [openEdgeCount_def, openEdgeCount_def, openEdgeCount_def, openEdgeCount_def,
    show (Finset.univ.filter fun e ↦ (ω ⊔ ω') e = true) =
      (Finset.univ.filter fun e ↦ ω e = true) ∪ (Finset.univ.filter fun e ↦ ω' e = true) by
        ext e; simp [Pi.sup_apply],
    show (Finset.univ.filter fun e ↦ (ω ⊓ ω') e = true) =
      (Finset.univ.filter fun e ↦ ω e = true) ∩ (Finset.univ.filter fun e ↦ ω' e = true) by
        ext e; simp [Pi.inf_apply],
    Finset.card_union_add_card_inter]

end OpenEdgeCount

section OpenComponentCount

variable {V : Type*}

/-- Number of connected components $k(\omega)$ of `G.bondOpenGraph ω`. -/
noncomputable def openComponentCount (G : SimpleGraph V) (ω : G.edgeSet → Bool) : ℕ :=
  Nat.card (G.bondOpenGraph ω).ConnectedComponent

/-- Definitional unfolding of `openComponentCount`. -/
theorem openComponentCount_def (G : SimpleGraph V) (ω : G.edgeSet → Bool) :
    G.openComponentCount ω = Nat.card (G.bondOpenGraph ω).ConnectedComponent := rfl

@[simp, grind =] theorem openComponentCount_false [Fintype V] (G : SimpleGraph V) :
    G.openComponentCount (fun _ ↦ false) = Fintype.card V := by
  rw [openComponentCount_def, bondOpenGraph_false]
  let e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent :=
    Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
      ⟨fun _ _ h ↦ by simpa [ConnectedComponent.eq, reachable_bot] using h, fun c ↦ c.exists_rep⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]

@[simp, grind =] theorem openComponentCount_true (G : SimpleGraph V) :
    G.openComponentCount (fun _ ↦ true) = Nat.card G.ConnectedComponent := by
  rw [openComponentCount_def, bondOpenGraph_true]

/-- On any nonempty finite graph, every configuration has at least one open component. -/
theorem openComponentCount_pos [Finite V] [Nonempty V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) : 0 < G.openComponentCount ω := Nat.card_pos

/-- On any finite graph, `openComponentCount` is at most `Fintype.card V`. -/
theorem openComponentCount_le_card [Fintype V] (G : SimpleGraph V) (ω : G.edgeSet → Bool) :
    G.openComponentCount ω ≤ Fintype.card V :=
  (Nat.card_le_card_of_surjective (G.bondOpenGraph ω).connectedComponentMk
    Quot.mk_surjective).trans_eq (Nat.card_eq_fintype_card (α := V))

/-- Adding open edges cannot increase the number of connected components. -/
theorem openComponentCount_anti [Finite V] (G : SimpleGraph V) : Antitone G.openComponentCount :=
  fun _ _ hle ↦ Nat.card_le_card_of_surjective
    (ConnectedComponent.map (Hom.ofLE (G.bondOpenGraph_mono hle)))
    (ConnectedComponent.surjective_map_ofLE (G.bondOpenGraph_mono hle))

end OpenComponentCount

/-! ### Exact single-edge-flip component jump and lattice supermodularity -/

section ComponentJumpAndSupermodularity

variable {V : Type*}

private lemma reachable_sup_edge_iff (H : SimpleGraph V) (u v x y : V) :
    (H ⊔ edge u v).Reachable x y ↔
      H.Reachable x y ∨ (H.Reachable x u ∧ H.Reachable v y) ∨
        (H.Reachable x v ∧ H.Reachable u y) := by
  constructor
  · intro h; rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl (Reachable.refl _)
    | tail _ hadj ih =>
      rcases hadj with hH | hedge
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.trans hH.reachable)
        · exact Or.inr (Or.inl ⟨h1, h2.trans hH.reachable⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans hH.reachable⟩)
      · rcases (by simpa [edge_adj] using hedge : (_ = u ∧ _ = v ∨ _ = v ∧ _ = u) ∧ _).1 with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl ⟨h1, Reachable.refl _⟩)
        · exact Or.inr (Or.inl ⟨h1, Reachable.refl _⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, Reachable.refl _⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, Reachable.refl _⟩)
  · have hbridge : (H ⊔ edge u v).Reachable u v := by
      by_cases huv : u = v
      · subst huv; exact Reachable.refl _
      · exact (show (H ⊔ edge u v).Adj u v from Or.inr (by simp [edge_adj, huv])).reachable
    rintro (hxy | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩)
    · exact hxy.mono le_sup_left
    · exact (hxu.mono le_sup_left).trans (hbridge.trans (hvy.mono le_sup_left))
    · exact (hxv.mono le_sup_left).trans (hbridge.symm.trans (huy.mono le_sup_left))

private lemma map_ofLE_sup_edge_eq_iff (H : SimpleGraph V) (u v : V)
    (c₁ c₂ : H.ConnectedComponent) :
    c₁.map (Hom.ofLE (le_sup_left : H ≤ H ⊔ edge u v)) =
        c₂.map (Hom.ofLE (le_sup_left : H ≤ H ⊔ edge u v)) ↔
      c₁ = c₂ ∨ (c₁ = H.connectedComponentMk u ∧ c₂ = H.connectedComponentMk v) ∨
        (c₁ = H.connectedComponentMk v ∧ c₂ = H.connectedComponentMk u) := by
  refine ConnectedComponent.ind₂ (fun x y ↦ ?_) c₁ c₂
  simp only [ConnectedComponent.map_mk, ConnectedComponent.eq, Hom.ofLE_apply,
    reachable_sup_edge_iff, reachable_comm (u := v) (v := y), reachable_comm (u := u) (v := y)]

private lemma card_connectedComponent_sup_edge_of_reachable {H : SimpleGraph V}
    {u v : V} (huv : H.Reachable u v) :
    Nat.card (H ⊔ edge u v).ConnectedComponent = Nat.card H.ConnectedComponent := by
  let f := ConnectedComponent.map (Hom.ofLE (le_sup_left : H ≤ H ⊔ edge u v))
  refine (Nat.card_congr (Equiv.ofBijective f
    ⟨fun c₁ c₂ h ↦ ?_, ConnectedComponent.surjective_map_ofLE le_sup_left⟩)).symm
  rcases (map_ofLE_sup_edge_eq_iff H u v c₁ c₂).mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact ConnectedComponent.sound huv
  · exact (ConnectedComponent.sound huv).symm

private lemma card_connectedComponent_sup_edge_of_not_reachable [Finite V] {H : SimpleGraph V}
    {u v : V} (huv : ¬H.Reachable u v) :
    Nat.card (H ⊔ edge u v).ConnectedComponent + 1 = Nat.card H.ConnectedComponent := by
  classical
  let f := ConnectedComponent.map (Hom.ofLE (le_sup_left : H ≤ H ⊔ edge u v))
  let cu := H.connectedComponentMk u; let cv := H.connectedComponentMk v
  have hcu_ne : cu ≠ cv := fun h ↦ huv (ConnectedComponent.exact h)
  let g : {c : H.ConnectedComponent // c ≠ cv} → (H ⊔ edge u v).ConnectedComponent := fun c ↦ f c.1
  have hg_bij : Function.Bijective g := by
    refine ⟨fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ h ↦ Subtype.ext ?_, fun d ↦ ?_⟩
    · rcases (map_ofLE_sup_edge_eq_iff H u v c₁ c₂).mp h with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · exact (h₂ rfl).elim
      · exact (h₁ rfl).elim
    · obtain ⟨c, rfl⟩ := ConnectedComponent.surjective_map_ofLE le_sup_left d
      by_cases hc : c = cv
      · subst hc
        exact ⟨⟨cu, hcu_ne⟩,
          (map_ofLE_sup_edge_eq_iff H u v cu cv).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨⟨c, hc⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg_bij)]
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_unique]
  have : 0 < Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cv⟩; omega

private lemma bondOpenGraph_setCoord_true_eq_sup_edge (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) {u v : V} (he : s(u, v) ∈ G.edgeSet) :
    G.bondOpenGraph (setCoord ω ⟨s(u, v), he⟩ true) =
      G.bondOpenGraph (setCoord ω ⟨s(u, v), he⟩ false) ⊔ edge u v := by
  ext x y; simp only [bondOpenGraph_adj, sup_adj, edge_adj]
  constructor
  · rintro ⟨hxy, hω⟩
    by_cases hp : s(x, y) = s(u, v)
    · exact Or.inr ⟨Sym2.eq_iff.mp hp, hxy.ne⟩
    · have hne : (⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ : G.edgeSet) ≠ ⟨s(u, v), he⟩ :=
        fun h ↦ hp (congrArg Subtype.val h)
      rw [setCoord_of_ne _ true hne] at hω; exact Or.inl ⟨hxy, by rwa [setCoord_of_ne _ false hne]⟩
  · rintro (⟨hxy, hω⟩ | ⟨hp, _⟩)
    · by_cases hne : (⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ : G.edgeSet) = ⟨s(u, v), he⟩
      · rw [hne, setCoord_same] at hω; cases hω
      · rw [setCoord_of_ne _ false hne] at hω; exact ⟨hxy, by rwa [setCoord_of_ne _ true hne]⟩
    · have hs : s(x, y) = s(u, v) := Sym2.eq_iff.mpr hp
      have hxy : G.Adj x y := G.mem_edgeSet.mp (hs ▸ he)
      refine ⟨hxy, ?_⟩
      rw [show (⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ : G.edgeSet) = ⟨s(u, v), he⟩ from Subtype.ext hs,
        setCoord_same]

/-- **Single-edge-flip invariance**: opening $e = \{u, v\}$ when $u, v$ are already connected
preserves `openComponentCount`. -/
theorem openComponentCount_setCoord_true_eq_of_reachable (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) {u v : V} (he : s(u, v) ∈ G.edgeSet)
    (hreach : (G.bondOpenGraph (setCoord ω ⟨s(u, v), he⟩ false)).Reachable u v) :
    G.openComponentCount (setCoord ω ⟨s(u, v), he⟩ true) =
      G.openComponentCount (setCoord ω ⟨s(u, v), he⟩ false) := by
  rw [openComponentCount_def, openComponentCount_def, bondOpenGraph_setCoord_true_eq_sup_edge]
  exact card_connectedComponent_sup_edge_of_reachable hreach

/-- **Single-edge-flip merge**: opening $e = \{u, v\}$ when $u, v$ are disconnected reduces
`openComponentCount` by $1$. -/
theorem openComponentCount_setCoord_true_add_one_eq_of_not_reachable [Finite V]
    (G : SimpleGraph V) (ω : G.edgeSet → Bool) {u v : V} (he : s(u, v) ∈ G.edgeSet)
    (hnot : ¬(G.bondOpenGraph (setCoord ω ⟨s(u, v), he⟩ false)).Reachable u v) :
    G.openComponentCount (setCoord ω ⟨s(u, v), he⟩ true) + 1 =
      G.openComponentCount (setCoord ω ⟨s(u, v), he⟩ false) := by
  rw [openComponentCount_def, openComponentCount_def, bondOpenGraph_setCoord_true_eq_sup_edge]
  exact card_connectedComponent_sup_edge_of_not_reachable hnot

/-- Closing a single edge increases `openComponentCount` by at most $1$. -/
theorem openComponentCount_setCoord_false_le_true_add_one [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (e : G.edgeSet) :
    G.openComponentCount (setCoord ω e false) ≤ G.openComponentCount (setCoord ω e true) + 1 := by
  rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with
  | _ u v =>
    by_cases hr : (G.bondOpenGraph (setCoord ω ⟨s(u, v), he₀⟩ false)).Reachable u v
    · have := G.openComponentCount_setCoord_true_eq_of_reachable ω he₀ hr; omega
    · have := G.openComponentCount_setCoord_true_add_one_eq_of_not_reachable ω he₀ hr; omega

/-- Single-edge-flip jump bound:
$k(\omega^{e \leftarrow \mathrm{false}}) - k(\omega^{e \leftarrow \mathrm{true}}) \le 1$. -/
theorem openComponentCount_setCoord_false_sub_true_le_one [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (e : G.edgeSet) :
    G.openComponentCount (setCoord ω e false) - G.openComponentCount (setCoord ω e true) ≤ 1 := by
  have := G.openComponentCount_setCoord_false_le_true_add_one ω e; omega

private lemma bondOpenGraph_sup (G : SimpleGraph V) (ω ω' : G.edgeSet → Bool) :
    G.bondOpenGraph (ω ⊔ ω') = G.bondOpenGraph ω ⊔ G.bondOpenGraph ω' := by
  ext u v; simp only [bondOpenGraph_adj, sup_adj, Pi.sup_apply]
  constructor
  · rintro ⟨h, hω⟩; cases h1 : ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩
    · exact Or.inr ⟨h, by simpa [h1] using hω⟩
    · exact Or.inl ⟨h, h1⟩
  · rintro (⟨h, hω⟩ | ⟨h, hω⟩) <;> exact ⟨h, by simp [hω]⟩

private lemma bondOpenGraph_inf (G : SimpleGraph V) (ω ω' : G.edgeSet → Bool) :
    G.bondOpenGraph (ω ⊓ ω') = G.bondOpenGraph ω ⊓ G.bondOpenGraph ω' := by
  ext u v; simp only [bondOpenGraph_adj, inf_adj, Pi.inf_apply]
  constructor
  · rintro ⟨h, hω⟩; cases h1 : ω ⟨s(u, v), G.mem_edgeSet.mpr h⟩ <;> simp_all
  · rintro ⟨⟨h, h1⟩, ⟨_, h2⟩⟩; exact ⟨h, by simp [h1, h2]⟩

private lemma card_connectedComponent_supermodular [Finite V] (H₁ H₂ : SimpleGraph V) :
    Nat.card H₁.ConnectedComponent + Nat.card H₂.ConnectedComponent ≤
      Nat.card (H₁ ⊔ H₂).ConnectedComponent + Nat.card (H₁ ⊓ H₂).ConnectedComponent := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let edgesOf (S : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hstep {A B : SimpleGraph V} (hAB : A ≤ B) (u v : V) :
      Nat.card B.ConnectedComponent + Nat.card (A ⊔ edge u v).ConnectedComponent ≤
        Nat.card A.ConnectedComponent + Nat.card (B ⊔ edge u v).ConnectedComponent := by
    by_cases hrA : A.Reachable u v
    · have := card_connectedComponent_sup_edge_of_reachable hrA
      have := card_connectedComponent_sup_edge_of_reachable (hrA.mono hAB); omega
    · have := card_connectedComponent_sup_edge_of_not_reachable hrA
      by_cases hrB : B.Reachable u v
      · have := card_connectedComponent_sup_edge_of_reachable hrB; omega
      · have := card_connectedComponent_sup_edge_of_not_reachable hrB; omega
  have hadd : ∀ (S : Finset (Sym2 V)) (A B : SimpleGraph V), A ≤ B →
      Nat.card B.ConnectedComponent + Nat.card (A ⊔ edgesOf S).ConnectedComponent ≤
        Nat.card A.ConnectedComponent + Nat.card (B ⊔ edgesOf S).ConnectedComponent := by
    intro S; induction S using Finset.induction with
    | empty =>
      intro A B _; rw [show edgesOf ∅ = ⊥ by simp [edgesOf], sup_bot_eq, sup_bot_eq, add_comm]
    | insert e s _ ih =>
      intro A B hAB; induction e using Sym2.ind with
      | _ u v =>
        have hsup (H : SimpleGraph V) :
            H ⊔ edgesOf (insert s(u, v) s) = (H ⊔ edgesOf s) ⊔ edge u v := by
          ext x y; simp only [sup_adj, edgesOf, fromEdgeSet_adj, Finset.coe_insert,
            Set.mem_insert_iff, Finset.mem_coe, edge_adj, Sym2.eq_iff]; tauto
        rw [hsup A, hsup B]
        have := hstep (sup_le_sup_right hAB (edgesOf s)) u v; have := ih A B hAB; omega
  have hmain := hadd H₂.edgeFinset (H₁ ⊓ H₂) H₁ inf_le_left
  rw [show edgesOf H₂.edgeFinset = H₂ by ext x y; simp [edgesOf],
    sup_eq_right.mpr inf_le_right] at hmain; omega

/-- **Lattice supermodularity of `openComponentCount`**:
$k(\omega) + k(\omega') \le k(\omega \vee \omega') + k(\omega \wedge \omega')$. -/
theorem openComponentCount_add_le_sup_add_inf [Finite V] (G : SimpleGraph V)
    (ω ω' : G.edgeSet → Bool) :
    G.openComponentCount ω + G.openComponentCount ω' ≤
      G.openComponentCount (ω ⊔ ω') + G.openComponentCount (ω ⊓ ω') := by
  simp only [openComponentCount_def, bondOpenGraph_sup, bondOpenGraph_inf]
  exact card_connectedComponent_supermodular (G.bondOpenGraph ω) (G.bondOpenGraph ω')

end ComponentJumpAndSupermodularity

/-! ### Fortuin–Kasteleyn weights, partition function, and probability measure -/

section FKWeight

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Unnormalized Fortuin–Kasteleyn weight $W_{G, q, w}(\omega) = q^{k(\omega)} w^{o(\omega)}$. -/
noncomputable def fkWeight (q w : ℝ) (ω : G.edgeSet → Bool) : ℝ :=
  q ^ G.openComponentCount ω * w ^ G.openEdgeCount ω

/-- Definitional unfolding of `fkWeight`. -/
theorem fkWeight_def (q w : ℝ) (ω : G.edgeSet → Bool) :
    G.fkWeight q w ω = q ^ G.openComponentCount ω * w ^ G.openEdgeCount ω := rfl

/-- When $q \ge 0$ and $w \ge 0$, every FK weight is nonnegative. -/
theorem fkWeight_nonneg {q w : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) (ω : G.edgeSet → Bool) :
    0 ≤ G.fkWeight q w ω := mul_nonneg (pow_nonneg hq _) (pow_nonneg hw _)

/-- When $q > 0$ and $w > 0$, every FK weight is strictly positive. -/
theorem fkWeight_pos {q w : ℝ} (hq : 0 < q) (hw : 0 < w) (ω : G.edgeSet → Bool) :
    0 < G.fkWeight q w ω := mul_pos (pow_pos hq _) (pow_pos hw _)

@[simp, grind =] theorem fkWeight_one_q (w : ℝ) (ω : G.edgeSet → Bool) :
    G.fkWeight 1 w ω = w ^ G.openEdgeCount ω := by simp [fkWeight_def]

@[simp, grind =] theorem fkWeight_false (q w : ℝ) :
    G.fkWeight q w (fun _ ↦ false) = q ^ Fintype.card V := by simp [fkWeight_def]

@[simp, grind =] theorem fkWeight_true (q w : ℝ) :
    G.fkWeight q w (fun _ ↦ true) =
      q ^ Nat.card G.ConnectedComponent * w ^ Fintype.card G.edgeSet := by simp [fkWeight_def]

private lemma prod_ite_eq_pow_openEdgeCount (w : ℝ) (ω : G.edgeSet → Bool) :
    (∏ e : G.edgeSet, if ω e then w else 1) = w ^ G.openEdgeCount ω := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, openEdgeCount_def]

end FKWeight

section FKPartitionAndMeasure

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Fortuin–Kasteleyn partition function $Z_G(q, w) = \sum_\omega q^{k(\omega)} w^{o(\omega)}$. -/
noncomputable def fkPartition (q w : ℝ) : ℝ := ∑ ω : G.edgeSet → Bool, G.fkWeight q w ω

/-- Definitional unfolding of `fkPartition`. -/
theorem fkPartition_def (q w : ℝ) :
    G.fkPartition q w = ∑ ω : G.edgeSet → Bool, G.fkWeight q w ω := rfl

/-- When $q > 0$ and $w \ge 0$, the FK partition function is strictly positive. -/
theorem fkPartition_pos {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) : 0 < G.fkPartition q w :=
  Finset.sum_pos' (fun ω _ ↦ G.fkWeight_nonneg hq.le hw ω)
    ⟨fun _ ↦ false, Finset.mem_univ _, by rw [fkWeight_false]; exact pow_pos hq _⟩

/-- Exact $q = 1$ partition function evaluation: $Z_G(1, w) = (1 + w)^{|E(G)|}$. -/
@[simp] theorem fkPartition_one_q (w : ℝ) :
    G.fkPartition 1 w = (1 + w) ^ Fintype.card G.edgeSet := by
  rw [fkPartition_def]; simp_rw [fkWeight_one_q, ← G.prod_ite_eq_pow_openEdgeCount w]
  rw [← Fintype.prod_sum (fun (_ : G.edgeSet) (b : Bool) ↦ if b then w else 1)]
  simp [Fintype.univ_bool, add_comm]

/-- Fortuin–Kasteleyn random-cluster measure $\phi_{G, q, w}$ on `G.edgeSet → Bool`. -/
noncomputable def fkMeasure (q w : ℝ) : Measure (G.edgeSet → Bool) :=
  Measure.count.withDensity fun ω ↦ ENNReal.ofReal (G.fkWeight q w ω / G.fkPartition q w)

/-- Definitional unfolding of `fkMeasure`. -/
theorem fkMeasure_def (q w : ℝ) : G.fkMeasure q w =
    Measure.count.withDensity fun ω ↦ ENNReal.ofReal (G.fkWeight q w ω / G.fkPartition q w) := rfl

/-- Bridge identifying `G.fkMeasure q w` with `ProbabilityTheory.latticeGibbsMeasure`. -/
theorem fkMeasure_eq_latticeGibbsMeasure (q w : ℝ) :
    G.fkMeasure q w = latticeGibbsMeasure (G.fkWeight q w) := by
  rw [fkMeasure_def, latticeGibbsMeasure_def]; ext s hs
  rw [withDensity_apply _ hs, lintegral_fintype]
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ s <;> simp [hω, fkPartition_def]

/-- For $q > 0$ and $w \ge 0$, `G.fkMeasure q w` is a probability measure. -/
theorem isProbabilityMeasure_fkMeasure {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) :
    IsProbabilityMeasure (G.fkMeasure q w) :=
  G.fkMeasure_eq_latticeGibbsMeasure q w ▸
    isProbabilityMeasure_latticeGibbsMeasure (G.fkWeight_nonneg hq.le hw) (G.fkPartition_pos hq hw)

/-- Typeclass `IsProbabilityMeasure` instance for `G.fkMeasure q w`. -/
instance instIsProbabilityMeasureFkMeasure (q w : ℝ) [Fact (0 < q)] [Fact (0 ≤ w)] :
    IsProbabilityMeasure (G.fkMeasure q w) := G.isProbabilityMeasure_fkMeasure Fact.out Fact.out

@[simp, grind =] theorem fkMeasure_singleton (q w : ℝ) (ω : G.edgeSet → Bool) :
    G.fkMeasure q w {ω} = ENNReal.ofReal (G.fkWeight q w ω / G.fkPartition q w) := by
  rw [fkMeasure_def, withDensity_apply _ (measurableSet_singleton ω), Measure.restrict_singleton,
    Measure.count_singleton, one_smul, lintegral_dirac]

@[simp, grind =] theorem fkMeasure_real_singleton {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w)
    (ω : G.edgeSet → Bool) : (G.fkMeasure q w).real {ω} = G.fkWeight q w ω / G.fkPartition q w := by
  rw [measureReal_def, fkMeasure_singleton]
  exact ENNReal.toReal_ofReal (div_nonneg (G.fkWeight_nonneg hq.le hw ω)
    (G.fkPartition_pos hq hw).le)

/-- Real-valued probability of an event under `G.fkMeasure q w` when $q > 0$ and $w \ge 0$. -/
theorem fkMeasure_real_apply {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (s : Set (G.edgeSet → Bool)) :
    (G.fkMeasure q w).real s = (∑ ω, s.indicator (G.fkWeight q w) ω) / G.fkPartition q w := by
  rw [fkMeasure_eq_latticeGibbsMeasure, latticeGibbsMeasure_real_apply (G.fkWeight_nonneg hq.le hw),
    fkPartition_def]

/-- Bochner expectation under `G.fkMeasure q w` when $q > 0$ and $w \ge 0$. -/
theorem integral_fkMeasure {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (f : (G.edgeSet → Bool) → ℝ) :
    ∫ ω, f ω ∂G.fkMeasure q w = (∑ ω, G.fkWeight q w ω * f ω) / G.fkPartition q w := by
  rw [fkMeasure_eq_latticeGibbsMeasure, integral_latticeGibbsMeasure (G.fkWeight_nonneg hq.le hw),
    fkPartition_def]

end FKPartitionAndMeasure

/-! ### Exact $q = 1$ bond percolation bridge -/

section BondPercolationBridge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma measure_eq_of_singleton_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; ext s _
  have hsum (ρ : Measure α) : ρ s = ∑ x ∈ s.toFinset, ρ {x} := by
    conv_lhs => rw [show s = ⋃ x ∈ s.toFinset, ({x} : Set α) by ext x; simp]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun x _ ↦ measurableSet_singleton x)
  rw [hsum μ, hsum ν]; exact Finset.sum_congr rfl fun x _ ↦ h x

/-- **Exact $q = 1$ bond percolation bridge**: `G.fkMeasure 1 w = G.bondMeasure p` at
$p = w / (1 + w)$ for all $w \ge 0$. -/
theorem fkMeasure_one_q_eq_bondMeasure {w : ℝ} (hw : 0 ≤ w) :
    G.fkMeasure 1 w =
      G.bondMeasure ⟨w / (1 + w), div_nonneg hw (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩ := by
  set p : unitInterval :=
    ⟨w / (1 + w), div_nonneg hw (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have h1w : 0 < 1 + w := by linarith
  have h1mp : (1 : ℝ) - w / (1 + w) = 1 / (1 + w) := by field_simp [h1w.ne']; ring
  refine measure_eq_of_singleton_finite fun ω ↦ ?_
  rw [fkMeasure_singleton, fkWeight_one_q, fkPartition_one_q, bondMeasure_def,
    bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
  have hfac (e : G.edgeSet) :
      (if ω e then (unitInterval.toNNReal p : ℝ≥0∞)
        else (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞)) =
        ENNReal.ofReal (if ω e then w / (1 + w) else 1 / (1 + w)) := by
    cases ω e
    · simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_nnreal_eq,
        unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, p, h1mp]
    · simp only [↓reduceIte, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, p]
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg fun e _ ↦ by cases ω e <;> simp [div_nonneg, hw, h1w.le]]
  congr 1
  rw [show (∏ e : G.edgeSet, if ω e then w / (1 + w) else 1 / (1 + w)) =
      (∏ e : G.edgeSet, if ω e then w else 1) / ∏ _ : G.edgeSet, (1 + w) by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun e _ ↦ by cases ω e <;> simp,
    G.prod_ite_eq_pow_openEdgeCount w, Finset.prod_const, Finset.card_univ]

end BondPercolationBridge

/-! ### Exact $q = 2$ Edwards–Sokal / Ising partition function bridge -/

section EdwardsSokalIsingBridge

variable {V : Type*}

/-- Indicator testing whether $\sigma : V \to \mathrm{Bool}$ agrees on the endpoints of $e$. -/
def spinAgreesOnEdge (σ : V → Bool) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ σ u == σ v, fun u v ↦ by dsimp only; cases σ u <;> cases σ v <;> rfl⟩ e

/-- Definitional unfolding of `spinAgreesOnEdge`. -/
theorem spinAgreesOnEdge_def (σ : V → Bool) (e : Sym2 V) :
    spinAgreesOnEdge σ e =
      Sym2.lift ⟨fun u v ↦ σ u == σ v,
        fun u v ↦ by dsimp only; cases σ u <;> cases σ v <;> rfl⟩ e := rfl

@[simp, grind =] theorem spinAgreesOnEdge_mk (σ : V → Bool) (u v : V) :
    spinAgreesOnEdge σ s(u, v) = (σ u == σ v) := rfl

theorem spinAgreesOnEdge_eq_true (σ : V → Bool) (u v : V) :
    spinAgreesOnEdge σ s(u, v) = true ↔ σ u = σ v := by simp [spinAgreesOnEdge_mk]

private lemma card_compatible_spins [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : G.edgeSet → Bool) :
    (Finset.univ.filter fun σ : V → Bool ↦
        ∀ e : G.edgeSet, ω e = true → spinAgreesOnEdge σ e.1 = true).card =
      2 ^ G.openComponentCount ω := by
  classical
  let H := G.bondOpenGraph ω
  let P (σ : V → Bool) : Prop := ∀ e : G.edgeSet, ω e = true → spinAgreesOnEdge σ e.1 = true
  have hconst : ∀ {σ}, P σ → ∀ {u v}, H.Reachable u v → σ u = σ v := by
    intro σ hσ u v hreach; rw [reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => rfl
    | tail _ hadj ih =>
      rcases hadj with ⟨hG, hω⟩
      exact ih.trans ((spinAgreesOnEdge_eq_true σ _ _).mp (hσ ⟨s(_, _), G.mem_edgeSet.mpr hG⟩ hω))
  let φ : {σ : V → Bool // P σ} ≃ (H.ConnectedComponent → Bool) :=
    { toFun := fun ⟨σ, hσ⟩ ↦ Quot.lift σ fun _ _ hr ↦ hconst hσ hr
      invFun := fun f ↦ ⟨fun v ↦ f (H.connectedComponentMk v), fun ⟨e, he⟩ hω ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          rw [spinAgreesOnEdge_eq_true]
          exact congrArg f (ConnectedComponent.connectedComponentMk_eq_of_adj
            (show H.Adj u v from ⟨G.mem_edgeSet.mp he, hω⟩))⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun c ↦ c.ind fun _ ↦ rfl }
  have hcard : (Finset.univ.filter fun σ : V → Bool ↦ P σ).card =
      Nat.card {σ : V → Bool // P σ} := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, Nat.card_congr φ, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, openComponentCount_def]

/-- **Edwards–Sokal $q = 2$ expansion identity**:
$\sum_\sigma \prod_{e \in E(G)} (1 + w\,\mathbf{1}_{\sigma \text{ on } e}) = Z_G(2, w)$. -/
theorem sum_prod_one_add_mul_spinAgreesOnEdge_eq_fkPartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℝ) :
    (∑ σ : V → Bool, ∏ e : G.edgeSet,
        (1 + w * if spinAgreesOnEdge σ e.1 then (1 : ℝ) else 0)) =
      G.fkPartition 2 w := by
  classical
  have hexpand (σ : V → Bool) :
      (∏ e : G.edgeSet, (1 + w * if spinAgreesOnEdge σ e.1 then (1 : ℝ) else 0)) =
        ∑ ω : G.edgeSet → Bool, ∏ e : G.edgeSet,
          if ω e then (if spinAgreesOnEdge σ e.1 then w else 0) else 1 := by
    rw [← Fintype.prod_sum (fun (e : G.edgeSet) (b : Bool) ↦
      if b then (if spinAgreesOnEdge σ e.1 then w else 0) else 1)]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true]
    cases spinAgreesOnEdge σ e.1 <;> simp [add_comm]
  simp_rw [hexpand]; rw [Finset.sum_comm, fkPartition_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hterm (σ : V → Bool) :
      (∏ e : G.edgeSet, if ω e then (if spinAgreesOnEdge σ e.1 then w else 0) else 1) =
        if ∀ e : G.edgeSet, ω e = true → spinAgreesOnEdge σ e.1 = true then
          w ^ G.openEdgeCount ω else 0 := by
    by_cases hcomp : ∀ e : G.edgeSet, ω e = true → spinAgreesOnEdge σ e.1 = true
    · rw [ite_eq_left hcomp, ← G.prod_ite_eq_pow_openEdgeCount w]
      exact Finset.prod_congr rfl fun e _ ↦ by cases hω : ω e <;> simp [hcomp e, hω]
    · rw [ite_eq_right hcomp]; push Not at hcomp; obtain ⟨e, hω, hdis⟩ := hcomp
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [hω, hdis])
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    G.card_compatible_spins ω, Nat.cast_pow, Nat.cast_ofNat, fkWeight_def]

/-- Exact edge-sum formula for the zero-field Ising Hamiltonian on `G.adjMatrix ℝ`. -/
theorem isingHamiltonian_adjMatrix_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (σ : V → Bool) :
    isingHamiltonian (G.adjMatrix ℝ) 0 σ =
      -∑ e : G.edgeSet, if spinAgreesOnEdge σ e.1 then (1 : ℝ) else -1 := by
  classical
  let g (e : Sym2 V) : ℝ := if spinAgreesOnEdge σ e then (1 : ℝ) else -1
  have hg (u v : V) : isingSpin (σ u) * isingSpin (σ v) = g s(u, v) := by
    cases h1 : σ u <;> cases h2 : σ v <;> simp [g, h1, h2]
  have hdouble : (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * isingSpin (σ i) * isingSpin (σ j)) =
      ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', show (∑ p : V × V,
        G.adjMatrix ℝ p.1 p.2 * isingSpin (σ p.1) * isingSpin (σ p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), g s(p.1, p.2) by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by by_cases h : G.Adj i j <;> simp [h, hg]]
    exact Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩) (fun _ _ ↦ rfl)
  have hdart : (∑ d : G.Dart, g d.edge) = 2 * ∑ e : G.edgeSet, g e.1 := by
    rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
      (fun d ↦ g d.edge), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [show (Finset.univ.filter fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e) =
        Finset.univ.filter fun d : G.Dart ↦ d.edge = e.1 by ext d; simp [Subtype.ext_iff],
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2],
      Finset.sum_const, G.dart_edge_fiber_card e.1 e.2, nsmul_eq_mul, Nat.cast_ofNat]
  rw [isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, hdouble, hdart]; ring

/-- **Edwards–Sokal / Ising partition bridge**:
$e^{\beta |E(G)|}\, Z^{\mathrm{Ising}}_V(\beta, A_G, 0) = Z_G(2, e^{2\beta} - 1)$. -/
theorem exp_mul_isingPartition_adjMatrix_zero_eq_fkPartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    Real.exp (β * Fintype.card G.edgeSet) * isingPartition β (G.adjMatrix ℝ) 0 =
      G.fkPartition 2 (Real.exp (2 * β) - 1) := by
  rw [isingPartition_eq_tsum, tsum_fintype, Finset.mul_sum,
    ← G.sum_prod_one_add_mul_spinAgreesOnEdge_eq_fkPartition (Real.exp (2 * β) - 1)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [isingBoltzmannWeight_def, G.isingHamiltonian_adjMatrix_zero σ, mul_neg, neg_mul, neg_neg,
    ← Real.exp_add, Finset.mul_sum, show β * Fintype.card G.edgeSet =
      ∑ _ : G.edgeSet, β by simp [mul_comm], ← Finset.sum_add_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun e _ ↦ by
    cases spinAgreesOnEdge σ e.1 <;> simp [Real.exp_zero, two_mul]

/-- Equivalent form:
$Z^{\mathrm{Ising}}_V(\beta, A_G, 0) = e^{-\beta |E(G)|}\, Z_G(2, e^{2\beta} - 1)$. -/
theorem isingPartition_adjMatrix_zero_eq_fkPartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    isingPartition β (G.adjMatrix ℝ) 0 =
      Real.exp (-β * Fintype.card G.edgeSet) * G.fkPartition 2 (Real.exp (2 * β) - 1) := by
  rw [← G.exp_mul_isingPartition_adjMatrix_zero_eq_fkPartition β, ← mul_assoc, ← Real.exp_add]
  ring_nf; simp

end EdwardsSokalIsingBridge

/-! ### Holley domination, log-supermodularity, and FKG inequalities for $q \ge 1$ -/

section HolleyWeight

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Holley domination for FK weights**: $1 \le q_1$, $0 \le q_2 \le q_1$, and $0 \le w_1 \le w_2$
imply `HolleyDominates (G.fkWeight q₁ w₁) (G.fkWeight q₂ w₂)`. -/
theorem holleyDominates_fkWeight {q₁ q₂ w₁ w₂ : ℝ} (hq₁ : 1 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hq : q₂ ≤ q₁) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    HolleyDominates (G.fkWeight q₁ w₁) (G.fkWeight q₂ w₂) := by
  have hq₁_nn := zero_le_one.trans hq₁; have hw₂_nn := hw₁.trans hw
  refine ⟨G.fkWeight_nonneg hq₁_nn hw₁, G.fkWeight_nonneg hq₂ hw₂_nn, fun ω ω' ↦ ?_⟩
  simp only [fkWeight_def]
  have hk_inf := G.openComponentCount_anti (inf_le_left : ω ⊓ ω' ≤ ω)
  have hk_sup := G.openComponentCount_anti (le_sup_right : ω' ≤ ω ⊔ ω')
  have hk_super := G.openComponentCount_add_le_sup_add_inf ω ω'
  have ho_inf := G.openEdgeCount_mono (inf_le_left : ω ⊓ ω' ≤ ω)
  have ho_mod := G.openEdgeCount_sup_add_inf ω ω'
  set d₁ := G.openComponentCount (ω ⊓ ω') - G.openComponentCount ω
  set d₂ := G.openComponentCount ω' - G.openComponentCount (ω ⊔ ω')
  set m := G.openEdgeCount ω - G.openEdgeCount (ω ⊓ ω')
  have hq_ineq : q₁ ^ G.openComponentCount ω * q₂ ^ G.openComponentCount ω' ≤
      q₂ ^ G.openComponentCount (ω ⊔ ω') * q₁ ^ G.openComponentCount (ω ⊓ ω') := by
    rw [show G.openComponentCount (ω ⊓ ω') = G.openComponentCount ω + d₁ by omega,
      show G.openComponentCount ω' = G.openComponentCount (ω ⊔ ω') + d₂ by omega, pow_add, pow_add]
    have := (pow_le_pow_left₀ hq₂ hq d₂).trans (pow_le_pow_right₀ hq₁ (by omega : d₂ ≤ d₁))
    nlinarith [mul_nonneg (pow_nonneg hq₁_nn (G.openComponentCount ω))
      (pow_nonneg hq₂ (G.openComponentCount (ω ⊔ ω')))]
  have hw_ineq : w₁ ^ G.openEdgeCount ω * w₂ ^ G.openEdgeCount ω' ≤
      w₂ ^ G.openEdgeCount (ω ⊔ ω') * w₁ ^ G.openEdgeCount (ω ⊓ ω') := by
    rw [show G.openEdgeCount ω = G.openEdgeCount (ω ⊓ ω') + m by omega,
      show G.openEdgeCount (ω ⊔ ω') = G.openEdgeCount ω' + m by omega, pow_add, pow_add]
    have := pow_le_pow_left₀ hw₁ hw m
    nlinarith [mul_nonneg (pow_nonneg hw₁ (G.openEdgeCount (ω ⊓ ω')))
      (pow_nonneg hw₂_nn (G.openEdgeCount ω'))]
  have := mul_le_mul hq_ineq hw_ineq (mul_nonneg (pow_nonneg hw₁ _) (pow_nonneg hw₂_nn _))
    (mul_nonneg (pow_nonneg hq₂ _) (pow_nonneg hq₁_nn _))
  linarith

/-- **FKG log-supermodularity for $q \ge 1$**. -/
theorem isLogSupermodular_fkWeight {q w : ℝ} (hq : 1 ≤ q) (hw : 0 ≤ w) :
    IsLogSupermodular (G.fkWeight q w) :=
  isLogSupermodular_iff_holleyDominates.mpr
    (G.holleyDominates_fkWeight hq (zero_le_one.trans hq) le_rfl hw le_rfl)

end HolleyWeight

section HolleyAndFKGMeasure

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Holley stochastic comparison for FK measures**: increasing $w$ or decreasing $q$ (with
$1 \le q_1$, $0 < q_2 \le q_1$, $0 \le w_1 \le w_2$) stochastically increases `fkMeasure`. -/
theorem holley_integral_fkMeasure {q₁ q₂ w₁ w₂ : ℝ} (hq₁ : 1 ≤ q₁) (hq₂ : 0 < q₂)
    (hq : q₂ ≤ q₁) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) {f : (G.edgeSet → Bool) → ℝ}
    (hf : Monotone f) : ∫ ω, f ω ∂G.fkMeasure q₁ w₁ ≤ ∫ ω, f ω ∂G.fkMeasure q₂ w₂ := by
  rw [fkMeasure_eq_latticeGibbsMeasure, fkMeasure_eq_latticeGibbsMeasure]
  exact holley_integral_latticeGibbsMeasure (G.holleyDominates_fkWeight hq₁ hq₂.le hq hw₁ hw)
    (G.fkPartition_pos (zero_lt_one.trans_le hq₁) hw₁) (G.fkPartition_pos hq₂ (hw₁.trans hw)) hf

/-- **FKG positive correlation for FK expectations ($q \ge 1$)**. -/
theorem fkg_integral_fkMeasure {q w : ℝ} (hq : 1 ≤ q) (hw : 0 ≤ w)
    {f g : (G.edgeSet → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∫ ω, f ω ∂G.fkMeasure q w) * (∫ ω, g ω ∂G.fkMeasure q w) ≤
      ∫ ω, f ω * g ω ∂G.fkMeasure q w :=
  G.fkMeasure_eq_latticeGibbsMeasure q w ▸
    fkg_integral_latticeGibbsMeasure (G.isLogSupermodular_fkWeight hq hw)
      (G.fkPartition_pos (zero_lt_one.trans_le hq) hw) hf hg

/-- **FKG positive correlation for increasing events ($q \ge 1$)**. -/
theorem fkg_fkMeasure_real_inter_isUpperSet {q w : ℝ} (hq : 1 ≤ q) (hw : 0 ≤ w)
    {U W : Set (G.edgeSet → Bool)} (hU : IsUpperSet U) (hW : IsUpperSet W) :
    (G.fkMeasure q w).real U * (G.fkMeasure q w).real W ≤ (G.fkMeasure q w).real (U ∩ W) :=
  G.fkMeasure_eq_latticeGibbsMeasure q w ▸
    fkg_latticeGibbsMeasure_real_inter_isUpperSet (G.isLogSupermodular_fkWeight hq hw)
      (G.fkPartition_pos (zero_lt_one.trans_le hq) hw) hU hW

/-- **Domination of $q \ge 1$ FK measures by bond percolation**:
$\phi_{G, q, w}(U) \le \mathbb{P}_{G, w/(1 + w)}^{\mathrm{bond}}(U)$ for increasing events $U$. -/
theorem fkMeasure_real_le_bondMeasure_real_of_isUpperSet {q w : ℝ} (hq : 1 ≤ q) (hw : 0 ≤ w)
    {U : Set (G.edgeSet → Bool)} (hU : IsUpperSet U) :
    (G.fkMeasure q w).real U ≤
      (G.bondMeasure ⟨w / (1 + w), div_nonneg hw (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩).real U := by
  have hmU : MeasurableSet U := (measurableSpace_pi_bool_eq_top (ι := G.edgeSet)).symm ▸ trivial
  have hle := G.holley_integral_fkMeasure hq zero_lt_one hq hw le_rfl (f := U.indicator 1)
    fun x y hxy ↦ by
      by_cases hx : x ∈ U
      · simp [hx, hU hxy hx]
      · by_cases hy : y ∈ U <;> simp [hx, hy]
  rwa [G.fkMeasure_one_q_eq_bondMeasure hw, integral_indicator_one hmU,
    integral_indicator_one hmU] at hle

end HolleyAndFKGMeasure

/-! ### Concrete `[Nontrivial]` witnesses on $K_2$ and $K_3$ -/

section ConcreteWitnesses

/-- Exact FK partition function of $K_2$: $Z_{K_2}(q, w) = q^2 + q w$. -/
theorem fkPartition_top_finTwo (q w : ℝ) :
    (⊤ : SimpleGraph (Fin 2)).fkPartition q w = q ^ 2 + q * w := by
  let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by decide⟩
  have huniq : ∀ e : (⊤ : SimpleGraph (Fin 2)).edgeSet, e = e₀ := fun ⟨e, he⟩ ↦ by
    revert he; refine Sym2.ind (fun u v he ↦ ?_) e
    have huv : u ≠ v := (⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp he
    fin_cases u <;> fin_cases v <;>
      first | exact (huv rfl).elim | rfl | exact Subtype.ext Sym2.eq_swap
  have hpair : (Finset.univ : Finset ((⊤ : SimpleGraph (Fin 2)).edgeSet → Bool)) =
      {fun _ ↦ false, fun _ ↦ true} := by
    ext ω; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h : ω e₀ <;> [left; right] <;> (ext e; rw [huniq e, h])
  rw [fkPartition_def, hpair, Finset.sum_pair (fun h ↦ by simpa using congr_fun h e₀),
    fkWeight_false, fkWeight_true, Fintype.card_eq_one_iff.mpr ⟨e₀, huniq⟩,
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr connected_top]; norm_num

/-- Concrete $q = 1$ bond percolation bridge witness on $K_2$ at $w = 1$ ($p = 1/2$). -/
theorem fkMeasure_top_finTwo_one_q_eq_bondMeasure :
    (⊤ : SimpleGraph (Fin 2)).fkMeasure 1 1 =
      (⊤ : SimpleGraph (Fin 2)).bondMeasure ⟨1 / 2, by norm_num, by norm_num⟩ := by
  convert (⊤ : SimpleGraph (Fin 2)).fkMeasure_one_q_eq_bondMeasure (w := 1) zero_le_one using 2
  ext; norm_num

/-- Concrete $q = 2$ Edwards–Sokal / Ising partition witness on $K_2$. -/
theorem isingPartition_top_finTwo_eq_fkPartition (β : ℝ) :
    isingPartition β ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 0 =
      2 * Real.exp β + 2 * Real.exp (-β) := by
  have hcardE : Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
    rw [← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]; decide
  rw [(⊤ : SimpleGraph (Fin 2)).isingPartition_adjMatrix_zero_eq_fkPartition β, hcardE,
    fkPartition_top_finTwo]
  have : Real.exp (-β) * Real.exp (2 * β) = Real.exp β := by rw [← Real.exp_add]; congr 1; ring
  push_cast; rw [mul_one]; linarith

private lemma finThree_edge_cases (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    e = ⟨s(0, 1), by decide⟩ ∨ e = ⟨s(1, 2), by decide⟩ ∨ e = ⟨s(0, 2), by decide⟩ := by
  rcases e with ⟨e₀, he₀⟩; revert he₀; refine Sym2.ind (fun u v he₀ ↦ ?_) e₀
  have huv : u ≠ v := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp he₀
  simp only [Subtype.ext_iff]; fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim | decide

private lemma openEdgeCount_top_finThree (ω : (⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) :
    (⊤ : SimpleGraph (Fin 3)).openEdgeCount ω =
      (if ω ⟨s(0, 1), by decide⟩ then 1 else 0) + (if ω ⟨s(1, 2), by decide⟩ then 1 else 0) +
        (if ω ⟨s(0, 2), by decide⟩ then 1 else 0) := by
  rw [openEdgeCount_def, show (Finset.univ : Finset (⊤ : SimpleGraph (Fin 3)).edgeSet) =
    {⟨s(0, 1), by decide⟩, ⟨s(1, 2), by decide⟩, ⟨s(0, 2), by decide⟩} by
      ext e; simpa using finThree_edge_cases e]
  cases h1 : ω ⟨s(0, 1), by decide⟩ <;> cases h2 : ω ⟨s(1, 2), by decide⟩ <;>
    cases h3 : ω ⟨s(0, 2), by decide⟩ <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, h3]

private lemma openComponentCount_top_finThree_of_eq (ω : (⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) :
    (⊤ : SimpleGraph (Fin 3)).openComponentCount ω =
      if (⊤ : SimpleGraph (Fin 3)).openEdgeCount ω = 0 then 3
      else if (⊤ : SimpleGraph (Fin 3)).openEdgeCount ω = 1 then 2 else 1 := by
  have hstar (c a b : Fin 3) (hca : ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).Adj c a)
      (hcb : ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).Adj c b)
      (hcov : ∀ v : Fin 3, v = c ∨ v = a ∨ v = b) :
      (⊤ : SimpleGraph (Fin 3)).openComponentCount ω = 1 := by
    have hrc (v : Fin 3) : ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).Reachable v c := by
      rcases hcov v with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact hca.symm.reachable
      · exact hcb.symm.reachable
    exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr
      (Connected.mk fun x y ↦ (hrc x).trans (hrc y).symm)
  have hone {u v : Fin 3} (he : s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet)
      (hω : ω = setCoord (fun _ ↦ false) ⟨s(u, v), he⟩ true) :
      (⊤ : SimpleGraph (Fin 3)).openComponentCount ω = 2 := by
    have hf : setCoord (fun _ : (⊤ : SimpleGraph (Fin 3)).edgeSet ↦ false)
        ⟨s(u, v), he⟩ false = fun _ ↦ false := by
      ext x; by_cases hx : x = ⟨s(u, v), he⟩ <;> simp [hx, setCoord_of_ne]
    have hstep :=
      (⊤ : SimpleGraph (Fin 3)).openComponentCount_setCoord_true_add_one_eq_of_not_reachable
        (fun _ ↦ false) he (by
          rw [hf, bondOpenGraph_false, reachable_bot]
          exact (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp he)
    rw [hf, openComponentCount_false] at hstep; rw [hω]; norm_num at hstep ⊢; omega
  rw [openEdgeCount_top_finThree]
  cases h1 : ω ⟨s(0, 1), by decide⟩ <;> cases h2 : ω ⟨s(1, 2), by decide⟩ <;>
    cases h3 : ω ⟨s(0, 2), by decide⟩ <;>
    simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add, Nat.reduceAdd,
      Nat.reduceEqDiff]
  · rw [show ω = fun _ ↦ false by ext e; rcases finThree_edge_cases e with rfl | rfl | rfl <;>
      assumption, openComponentCount_false]; decide
  · exact hone (u := 0) (v := 2) (by decide) (by ext e; rcases finThree_edge_cases e with
      rfl | rfl | rfl <;> simp [h1, h2, h3, setCoord_same, setCoord_of_ne])
  · exact hone (u := 1) (v := 2) (by decide) (by ext e; rcases finThree_edge_cases e with
      rfl | rfl | rfl <;> simp [h1, h2, h3, setCoord_same, setCoord_of_ne])
  · exact hstar 2 0 1 (show ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).Adj 0 2 from
      ⟨by decide, h3⟩).symm (show ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).Adj 1 2 from
      ⟨by decide, h2⟩).symm (by decide)
  · exact hone (u := 0) (v := 1) (by decide) (by ext e; rcases finThree_edge_cases e with
      rfl | rfl | rfl <;> simp [h1, h2, h3, setCoord_same, setCoord_of_ne])
  · exact hstar 0 1 2 ⟨by decide, h1⟩ ⟨by decide, h3⟩ (by decide)
  · exact hstar 1 0 2 (show ((⊤ : SimpleGraph (Fin 3)).bondOpenGraph ω).Adj 0 1 from
      ⟨by decide, h1⟩).symm ⟨by decide, h2⟩ (by decide)
  · exact hstar 0 1 2 ⟨by decide, h1⟩ ⟨by decide, h3⟩ (by decide)

/-- Exact FK partition function of $K_3$:
$Z_{K_3}(q, w) = q^3 + 3 q^2 w + 3 q w^2 + q w^3$. -/
theorem fkPartition_top_finThree (q w : ℝ) :
    (⊤ : SimpleGraph (Fin 3)).fkPartition q w =
      q ^ 3 + 3 * q ^ 2 * w + 3 * q * w ^ 2 + q * w ^ 3 := by
  let eqv : (Bool × Bool × Bool) ≃ ((⊤ : SimpleGraph (Fin 3)).edgeSet → Bool) :=
    { toFun := fun ⟨a, b, c⟩ e ↦
        if e = ⟨s(0, 1), by decide⟩ then a else if e = ⟨s(1, 2), by decide⟩ then b else c
      invFun := fun ω ↦
        (ω ⟨s(0, 1), by decide⟩, ω ⟨s(1, 2), by decide⟩, ω ⟨s(0, 2), by decide⟩)
      left_inv := fun ⟨a, b, c⟩ ↦ by simp
      right_inv := fun ω ↦ by
        ext e; rcases finThree_edge_cases e with rfl | rfl | rfl <;> simp }
  rw [fkPartition_def, ← Equiv.sum_comp eqv]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fkWeight_def,
    openComponentCount_top_finThree_of_eq, openEdgeCount_top_finThree, eqv, Equiv.coe_fn_mk]
  norm_num; ring

/-- Concrete $q = 2$ Edwards–Sokal / Ising partition witness on $K_3$. -/
theorem isingPartition_top_finThree_eq_fkPartition (β : ℝ) :
    isingPartition β ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 =
      2 * Real.exp (3 * β) + 6 * Real.exp (-β) := by
  have hcardE : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
    rw [← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]; decide
  rw [(⊤ : SimpleGraph (Fin 3)).isingPartition_adjMatrix_zero_eq_fkPartition β, hcardE,
    fkPartition_top_finThree]
  have : Real.exp (-β * 3) * Real.exp (2 * β) ^ 3 = Real.exp (3 * β) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have : Real.exp (-β * 3) * Real.exp (2 * β) = Real.exp (-β) := by
    rw [← Real.exp_add]; congr 1; ring
  push_cast; linarith

/-- **Sharpness counterexample ($q < 1$)**: on $K_3$, the strictly positive FK weight at
$q = 1/2, w = 1$ fails `IsLogSupermodular`. -/
theorem not_isLogSupermodular_fkWeight_top_finThree_half :
    ¬ IsLogSupermodular ((⊤ : SimpleGraph (Fin 3)).fkWeight (1 / 2) 1) := by
  let ω₁ : (⊤ : SimpleGraph (Fin 3)).edgeSet → Bool :=
    fun e ↦ decide (e = ⟨s(0, 1), by decide⟩ ∨ e = ⟨s(1, 2), by decide⟩)
  let ω₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet → Bool := fun e ↦ decide (e = ⟨s(0, 2), by decide⟩)
  have hsup : ω₁ ⊔ ω₂ = fun _ ↦ true := by
    ext e; rcases finThree_edge_cases e with rfl | rfl | rfl <;>
      simp only [Pi.sup_apply, ω₁, ω₂] <;> decide
  have hinf : ω₁ ⊓ ω₂ = fun _ ↦ false := by
    ext e; rcases finThree_edge_cases e with rfl | rfl | rfl <;>
      simp only [Pi.inf_apply, ω₁, ω₂] <;> decide
  rintro ⟨_, hle⟩; have hbad := hle ω₁ ω₂
  rw [hsup, hinf, fkWeight_true, fkWeight_false, fkWeight_def, fkWeight_def,
    openComponentCount_top_finThree_of_eq, openComponentCount_top_finThree_of_eq,
    openEdgeCount_top_finThree, openEdgeCount_top_finThree,
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr connected_top] at hbad
  simp only [ω₁, ω₂] at hbad; norm_num at hbad

end ConcreteWitnesses

end SimpleGraph
