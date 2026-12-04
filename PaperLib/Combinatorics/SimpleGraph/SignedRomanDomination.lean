module

public import PaperLib.Combinatorics.Domination.Basic

/-!
# Signed and Signed Total Roman Domination

Reusable foundations for the signed Roman domination problem (SRDP) and signed total
Roman domination problem (STRDP) on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Signed Roman values and weights**: `PaperLib.SimpleGraph.IsSignedRomanValue`,
  `PaperLib.SimpleGraph.signedRomanValueFinset`,
  `PaperLib.SimpleGraph.mem_signedRomanValueFinset_iff`,
  `PaperLib.SimpleGraph.signedRomanWeight`,
  `PaperLib.SimpleGraph.signedRomanWeight_const_one`,
  `PaperLib.SimpleGraph.Iso.signedRomanWeight_comp`.
- **Neighborhood sums**: `PaperLib.SimpleGraph.signedRomanOpenNeighborSum`,
  `PaperLib.SimpleGraph.signedRomanClosedNeighborSum`,
  `PaperLib.SimpleGraph.signedRomanClosedNeighborSum_eq_add_signedRomanOpenNeighborSum`,
  `PaperLib.SimpleGraph.Iso.signedRomanOpenNeighborSum_comp`,
  `PaperLib.SimpleGraph.Iso.signedRomanClosedNeighborSum_comp`.
- **Dominating functions**: `PaperLib.SimpleGraph.IsSignedRomanDom`,
  `PaperLib.SimpleGraph.IsSignedTotalRomanDom`,
  `PaperLib.SimpleGraph.isSignedRomanDom_const_one`,
  `PaperLib.SimpleGraph.exists_isSignedRomanDom`,
  `PaperLib.SimpleGraph.isSignedTotalRomanDom_const_one_of_forall_nonempty`,
  `PaperLib.SimpleGraph.exists_isSignedTotalRomanDom_iff`,
  `PaperLib.SimpleGraph.Iso.isSignedRomanDom_comp_iff`,
  `PaperLib.SimpleGraph.Iso.isSignedTotalRomanDom_comp_iff`.
- **Finsets and domination numbers**: `PaperLib.SimpleGraph.signedRomanDomFinset`,
  `PaperLib.SimpleGraph.signedTotalRomanDomFinset`,
  `PaperLib.SimpleGraph.signedRomanDomNumber`,
  `PaperLib.SimpleGraph.exists_isSignedRomanDom_weight_eq_signedRomanDomNumber`,
  `PaperLib.SimpleGraph.signedRomanDomNumber_le_of_isSignedRomanDom`,
  `PaperLib.SimpleGraph.signedRomanDomNumber_le_card`,
  `PaperLib.SimpleGraph.neg_card_le_signedRomanDomNumber`,
  `PaperLib.SimpleGraph.Iso.signedRomanDomNumber_eq`,
  `PaperLib.SimpleGraph.signedTotalRomanDomNumber`,
  `PaperLib.SimpleGraph.signedTotalRomanDomNumber_eq_top_iff`,
  `PaperLib.SimpleGraph.exists_isSignedTotalRomanDom_weight_eq_signedTotalRomanDomNumber`,
  `PaperLib.SimpleGraph.signedTotalRomanDomNumber_le_of_isSignedTotalRomanDom`,
  `PaperLib.SimpleGraph.signedTotalRomanDomNumber_eq_coe_iff_isLeast`,
  `PaperLib.SimpleGraph.Iso.signedTotalRomanDomNumber_eq`.
- **Non-vacuity and separation witnesses**:
  `PaperLib.SimpleGraph.signedRomanDomNumber_of_isEmpty`,
  `PaperLib.SimpleGraph.signedTotalRomanDomNumber_of_isEmpty`,
  `PaperLib.SimpleGraph.signedRomanDomNumber_top_fin_two`,
  `PaperLib.SimpleGraph.signedTotalRomanDomNumber_top_fin_two`,
  `PaperLib.SimpleGraph.signedRomanDomNumber_bot_fin_two`,
  `PaperLib.SimpleGraph.signedTotalRomanDomNumber_bot_fin_two`,
  `PaperLib.SimpleGraph.exists_isSignedTotalRomanDom_not_isSignedRomanDom`,
  `PaperLib.SimpleGraph.exists_isSignedRomanDom_not_isSignedTotalRomanDom`.
-/

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Signed Roman Values and Weights -/

section ValuesAndWeights

variable {V W : Type*}

/-- An integer `z` is a **signed Roman value** if `z ∈ {-1, 1, 2}`. -/
def IsSignedRomanValue (z : ℤ) : Prop := z = -1 ∨ z = 1 ∨ z = 2

lemma isSignedRomanValue_def (z : ℤ) : IsSignedRomanValue z = (z = -1 ∨ z = 1 ∨ z = 2) := by rfl

@[simp, grind =]
lemma isSignedRomanValue_iff (z : ℤ) : IsSignedRomanValue z ↔ z = -1 ∨ z = 1 ∨ z = 2 := Iff.rfl

lemma isSignedRomanValue_neg_one : IsSignedRomanValue (-1) := Or.inl rfl

lemma isSignedRomanValue_one : IsSignedRomanValue 1 := Or.inr (Or.inl rfl)

lemma isSignedRomanValue_two : IsSignedRomanValue 2 := Or.inr (Or.inr rfl)

lemma IsSignedRomanValue.neg_one_le {z : ℤ} (hz : IsSignedRomanValue z) : -1 ≤ z := by
  rcases hz with rfl | rfl | rfl <;> omega

lemma IsSignedRomanValue.le_two {z : ℤ} (hz : IsSignedRomanValue z) : z ≤ 2 := by
  rcases hz with rfl | rfl | rfl <;> omega

lemma IsSignedRomanValue.ne_zero {z : ℤ} (hz : IsSignedRomanValue z) : z ≠ 0 := by
  rcases hz with rfl | rfl | rfl <;> omega

/-- The canonical finset `{-1, 1, 2} : Finset ℤ` of signed Roman values. -/
def signedRomanValueFinset : Finset ℤ := {-1, 1, 2}

lemma signedRomanValueFinset_def : signedRomanValueFinset = ({-1, 1, 2} : Finset ℤ) := by rfl

@[simp, grind =]
lemma mem_signedRomanValueFinset_iff (z : ℤ) :
    z ∈ signedRomanValueFinset ↔ IsSignedRomanValue z := by
  simp [signedRomanValueFinset, isSignedRomanValue_iff]

/-- The **total weight** $\omega(f) = \sum_{v \in V} f(v)$ of a vertex weight function `f`. -/
def signedRomanWeight [Fintype V] (f : V → ℤ) : ℤ := ∑ v : V, f v

lemma signedRomanWeight_def [Fintype V] (f : V → ℤ) :
    signedRomanWeight f = ∑ v : V, f v := by rfl

@[simp]
lemma signedRomanWeight_const_one [Fintype V] :
    signedRomanWeight (fun _ : V ↦ (1 : ℤ)) = (Fintype.card V : ℤ) := by
  simp [signedRomanWeight]

@[simp]
lemma signedRomanWeight_const_neg_one [Fintype V] :
    signedRomanWeight (fun _ : V ↦ (-1 : ℤ)) = -(Fintype.card V : ℤ) := by
  simp [signedRomanWeight]

@[simp]
lemma signedRomanWeight_const_two [Fintype V] :
    signedRomanWeight (fun _ : V ↦ (2 : ℤ)) = 2 * (Fintype.card V : ℤ) := by
  simp [signedRomanWeight, mul_comm]

lemma Iso.signedRomanWeight_comp [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W → ℤ) : signedRomanWeight (fun v ↦ g (e v)) = signedRomanWeight g :=
  Fintype.sum_equiv e.toEquiv (fun v ↦ g (e v)) g fun _ ↦ rfl

end ValuesAndWeights

/-! ### 2. Open and Closed Neighborhood Sums -/

section NeighborSums

variable {V W : Type*}

/-- The **open neighborhood sum** $s_G^{\mathrm{tot}}(f, v) = \sum_{u \in N_G(v)} f(u)$. -/
noncomputable def signedRomanOpenNeighborSum [Fintype V] (G : SimpleGraph V) (f : V → ℤ)
    (v : V) : ℤ := by
  classical exact ∑ u ∈ G.neighborFinset v, f u

lemma signedRomanOpenNeighborSum_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℤ) (v : V) : signedRomanOpenNeighborSum G f v = ∑ u ∈ G.neighborFinset v, f u := by
  classical
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

/-- Helper rewriting `signedRomanOpenNeighborSum` cleanly as a `Finset.sum` under a caller's
`Fintype`. -/
theorem signedRomanOpenNeighborSum_eq_sum_filter [Fintype V] (G : SimpleGraph V) (f : V → ℤ)
    (v : V) [DecidablePred fun u ↦ G.Adj v u] :
    signedRomanOpenNeighborSum G f v = ∑ u ∈ Finset.univ.filter (fun u ↦ G.Adj v u), f u := by
  classical
  rw [signedRomanOpenNeighborSum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

/-- The **closed neighborhood sum** $s_G(f, v) = \sum_{u \in N_G[v]} f(u)$. -/
noncomputable def signedRomanClosedNeighborSum [Fintype V] (G : SimpleGraph V) (f : V → ℤ)
    (v : V) : ℤ := by
  classical exact ∑ u ∈ G.closedNeighborFinset v, f u

lemma signedRomanClosedNeighborSum_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f : V → ℤ) (v : V) :
    signedRomanClosedNeighborSum G f v = ∑ u ∈ G.closedNeighborFinset v, f u := by
  classical
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

/-- Closed neighborhood sum splits as `f v + signedRomanOpenNeighborSum G f v`. -/
theorem signedRomanClosedNeighborSum_eq_add_signedRomanOpenNeighborSum [Fintype V]
    (G : SimpleGraph V) (f : V → ℤ) (v : V) :
    signedRomanClosedNeighborSum G f v = f v + signedRomanOpenNeighborSum G f v := by
  classical
  rw [signedRomanClosedNeighborSum, signedRomanOpenNeighborSum, G.closedNeighborFinset_def]
  exact Finset.sum_insert (G.notMem_neighborFinset_self v)

/-- Helper rewriting `signedRomanClosedNeighborSum` cleanly as a `Finset.sum` over
`u = v ∨ G.Adj v u`. -/
theorem signedRomanClosedNeighborSum_eq_sum_filter [Fintype V] (G : SimpleGraph V) (f : V → ℤ)
    (v : V) [DecidablePred fun u ↦ u = v ∨ G.Adj v u] :
    signedRomanClosedNeighborSum G f v =
      ∑ u ∈ Finset.univ.filter (fun u ↦ u = v ∨ G.Adj v u), f u := by
  classical
  rw [signedRomanClosedNeighborSum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

@[simp]
lemma signedRomanOpenNeighborSum_bot [Fintype V] (f : V → ℤ) (v : V) :
    signedRomanOpenNeighborSum (⊥ : SimpleGraph V) f v = 0 := by
  classical simp [signedRomanOpenNeighborSum]

@[simp]
lemma signedRomanOpenNeighborSum_zero [Fintype V] (G : SimpleGraph V) (v : V) :
    signedRomanOpenNeighborSum G (fun _ ↦ 0) v = 0 := by
  classical simp [signedRomanOpenNeighborSum]

@[simp]
lemma signedRomanClosedNeighborSum_bot [Fintype V] (f : V → ℤ) (v : V) :
    signedRomanClosedNeighborSum (⊥ : SimpleGraph V) f v = f v := by
  simp [signedRomanClosedNeighborSum_eq_add_signedRomanOpenNeighborSum]

@[simp]
lemma signedRomanOpenNeighborSum_const_one [Fintype V] (G : SimpleGraph V) (v : V) :
    signedRomanOpenNeighborSum G (fun _ ↦ 1) v = ((G.neighborSet v).ncard : ℤ) := by
  classical
  rw [signedRomanOpenNeighborSum, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Set.ncard_coe_finset]
  simp [SimpleGraph.coe_neighborFinset]

@[simp]
lemma signedRomanClosedNeighborSum_const_one [Fintype V] (G : SimpleGraph V) (v : V) :
    signedRomanClosedNeighborSum G (fun _ ↦ 1) v = 1 + ((G.neighborSet v).ncard : ℤ) := by
  simp [signedRomanClosedNeighborSum_eq_add_signedRomanOpenNeighborSum]

lemma Iso.signedRomanOpenNeighborSum_comp [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (g : W → ℤ) (v : V) :
    signedRomanOpenNeighborSum G (fun u ↦ g (e u)) v =
      signedRomanOpenNeighborSum H g (e v) := by
  classical
  rw [signedRomanOpenNeighborSum, signedRomanOpenNeighborSum]
  refine Finset.sum_bij (fun u _ ↦ e u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact e.map_adj_iff.mpr hu
  · intro u₁ _ u₂ _ h
    exact e.injective h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact e.map_adj_iff.mp (by simpa using hw)
  · intro _ _; rfl

lemma Iso.signedRomanClosedNeighborSum_comp [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (g : W → ℤ) (v : V) :
    signedRomanClosedNeighborSum G (fun u ↦ g (e u)) v =
      signedRomanClosedNeighborSum H g (e v) := by
  rw [signedRomanClosedNeighborSum_eq_add_signedRomanOpenNeighborSum,
    signedRomanClosedNeighborSum_eq_add_signedRomanOpenNeighborSum,
    Iso.signedRomanOpenNeighborSum_comp e g v]

end NeighborSums

/-! ### 3. Signed and Signed Total Roman Dominating Functions -/

section DominatingFunctions

variable {V W : Type*}

/-- A function `f : V → ℤ` is a **signed Roman dominating function** (SRDF) of `G` if
every vertex gets a value in `{-1, 1, 2}`, every vertex assigned `-1` has a neighbor assigned `2`,
and every closed neighborhood sum is at least `1`. -/
def IsSignedRomanDom [Fintype V] (G : SimpleGraph V) (f : V → ℤ) : Prop :=
  (∀ v, IsSignedRomanValue (f v)) ∧
    (∀ v, f v = -1 → ∃ u, G.Adj v u ∧ f u = 2) ∧
    (∀ v, 1 ≤ signedRomanClosedNeighborSum G f v)

/-- A function `f : V → ℤ` is a **signed total Roman dominating function** (STRDF) of `G` if
every vertex gets a value in `{-1, 1, 2}`, every vertex assigned `-1` has a neighbor assigned `2`,
and every open neighborhood sum is at least `1`. -/
def IsSignedTotalRomanDom [Fintype V] (G : SimpleGraph V) (f : V → ℤ) : Prop :=
  (∀ v, IsSignedRomanValue (f v)) ∧
    (∀ v, f v = -1 → ∃ u, G.Adj v u ∧ f u = 2) ∧
    (∀ v, 1 ≤ signedRomanOpenNeighborSum G f v)

lemma isSignedRomanDom_def [Fintype V] (G : SimpleGraph V) (f : V → ℤ) :
    IsSignedRomanDom G f =
      ((∀ v, IsSignedRomanValue (f v)) ∧
        (∀ v, f v = -1 → ∃ u, G.Adj v u ∧ f u = 2) ∧
        (∀ v, 1 ≤ signedRomanClosedNeighborSum G f v)) := by rfl

lemma isSignedTotalRomanDom_def [Fintype V] (G : SimpleGraph V) (f : V → ℤ) :
    IsSignedTotalRomanDom G f =
      ((∀ v, IsSignedRomanValue (f v)) ∧
        (∀ v, f v = -1 → ∃ u, G.Adj v u ∧ f u = 2) ∧
        (∀ v, 1 ≤ signedRomanOpenNeighborSum G f v)) := by rfl

@[grind =]
lemma isSignedRomanDom_iff [Fintype V] (G : SimpleGraph V) (f : V → ℤ) :
    IsSignedRomanDom G f ↔
      (∀ v, IsSignedRomanValue (f v)) ∧
        (∀ v, f v = -1 → ∃ u, G.Adj v u ∧ f u = 2) ∧
        (∀ v, 1 ≤ signedRomanClosedNeighborSum G f v) := Iff.rfl

@[grind =]
lemma isSignedTotalRomanDom_iff [Fintype V] (G : SimpleGraph V) (f : V → ℤ) :
    IsSignedTotalRomanDom G f ↔
      (∀ v, IsSignedRomanValue (f v)) ∧
        (∀ v, f v = -1 → ∃ u, G.Adj v u ∧ f u = 2) ∧
        (∀ v, 1 ≤ signedRomanOpenNeighborSum G f v) := Iff.rfl

/-- The constant function `1` is always a signed Roman dominating function. -/
theorem isSignedRomanDom_const_one [Fintype V] (G : SimpleGraph V) :
    IsSignedRomanDom G (fun _ ↦ 1) :=
  ⟨fun _ ↦ isSignedRomanValue_one, fun _ h ↦ absurd h (by norm_num), fun v ↦ by
    rw [signedRomanClosedNeighborSum_const_one]
    have hnonneg : (0 : ℤ) ≤ ((G.neighborSet v).ncard : ℤ) := Int.natCast_nonneg _
    linarith⟩

/-- Every finite graph admits a signed Roman dominating function. -/
theorem exists_isSignedRomanDom [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → ℤ, IsSignedRomanDom G f :=
  ⟨fun _ ↦ 1, isSignedRomanDom_const_one G⟩

/-- Any vertex in a graph admitting a signed total Roman dominating function has a neighbor. -/
theorem neighborSet_nonempty_of_isSignedTotalRomanDom [Fintype V] {G : SimpleGraph V}
    {f : V → ℤ} (hf : IsSignedTotalRomanDom G f) (v : V) :
    (G.neighborSet v).Nonempty := by
  classical
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hfin : G.neighborFinset v = ∅ := by
    rw [← Finset.coe_eq_empty, SimpleGraph.coe_neighborFinset, hne]
  have hsum : signedRomanOpenNeighborSum G f v = 0 := by simp [signedRomanOpenNeighborSum, hfin]
  have h1 := hf.2.2 v
  linarith

/-- If `G` has no isolated vertices, the constant function `1` is a signed total Roman
dominating function. -/
theorem isSignedTotalRomanDom_const_one_of_forall_nonempty [Fintype V] {G : SimpleGraph V}
    (hne : ∀ v, (G.neighborSet v).Nonempty) :
    IsSignedTotalRomanDom G (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ isSignedRomanValue_one, fun _ h ↦ absurd h (by norm_num), fun v ↦ ?_⟩
  classical
  rw [signedRomanOpenNeighborSum_const_one]
  obtain ⟨u, hu⟩ := hne v
  have hpos : 0 < (G.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hu⟩
  have hcard : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
    rw [← Set.ncard_coe_finset]
    simp [SimpleGraph.coe_neighborFinset]
  have hncard : 0 < (G.neighborSet v).ncard := hcard ▸ hpos
  exact_mod_cast hncard

/-- A finite graph admits a signed total Roman dominating function if and only if it has no
isolated vertices. -/
theorem exists_isSignedTotalRomanDom_iff [Fintype V] (G : SimpleGraph V) :
    (∃ f : V → ℤ, IsSignedTotalRomanDom G f) ↔ ∀ v, (G.neighborSet v).Nonempty :=
  ⟨fun ⟨_, hf⟩ ↦ neighborSet_nonempty_of_isSignedTotalRomanDom hf,
    fun hne ↦ ⟨fun _ ↦ 1, isSignedTotalRomanDom_const_one_of_forall_nonempty hne⟩⟩

lemma Iso.isSignedRomanDom_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : W → ℤ) :
    IsSignedRomanDom G (fun v ↦ g (e v)) ↔ IsSignedRomanDom H g := by
  simp only [isSignedRomanDom_iff]
  refine ⟨fun ⟨hval, hdom, hsum⟩ ↦ ⟨fun w ↦ by simpa using hval (e.symm w), ?_, ?_⟩,
      fun ⟨hval, hdom, hsum⟩ ↦ ⟨fun v ↦ hval (e v), ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨u, hu, hu2⟩ := hdom (e.symm w) (by simpa using hw)
    exact ⟨e u, by simpa using e.map_adj_iff.mpr hu, hu2⟩
  · intro w
    simpa [Iso.signedRomanClosedNeighborSum_comp e g (e.symm w)] using hsum (e.symm w)
  · intro v hv
    obtain ⟨w, hw, hw2⟩ := hdom (e v) hv
    exact ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), by simpa using hw2⟩
  · intro v
    rw [Iso.signedRomanClosedNeighborSum_comp e g v]
    exact hsum (e v)

lemma Iso.isSignedTotalRomanDom_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (g : W → ℤ) :
    IsSignedTotalRomanDom G (fun v ↦ g (e v)) ↔ IsSignedTotalRomanDom H g := by
  simp only [isSignedTotalRomanDom_iff]
  refine ⟨fun ⟨hval, hdom, hsum⟩ ↦ ⟨fun w ↦ by simpa using hval (e.symm w), ?_, ?_⟩,
      fun ⟨hval, hdom, hsum⟩ ↦ ⟨fun v ↦ hval (e v), ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨u, hu, hu2⟩ := hdom (e.symm w) (by simpa using hw)
    exact ⟨e u, by simpa using e.map_adj_iff.mpr hu, hu2⟩
  · intro w
    simpa [Iso.signedRomanOpenNeighborSum_comp e g (e.symm w)] using hsum (e.symm w)
  · intro v hv
    obtain ⟨w, hw, hw2⟩ := hdom (e v) hv
    exact ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), by simpa using hw2⟩
  · intro v
    rw [Iso.signedRomanOpenNeighborSum_comp e g v]
    exact hsum (e v)

end DominatingFunctions

/-! ### 4. Finsets and Signed Roman Domination Numbers -/

section DominationNumbers

variable {V W : Type*}

/-- The finite set of all signed Roman dominating functions on `G`. -/
noncomputable def signedRomanDomFinset [Fintype V] (G : SimpleGraph V) : Finset (V → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : V ↦ signedRomanValueFinset).filter fun f ↦ IsSignedRomanDom G f

lemma signedRomanDomFinset_def [Fintype V] (G : SimpleGraph V) :
    signedRomanDomFinset G =
      let _ := Classical.propDecidable
      let _ := Classical.decEq V
      (Fintype.piFinset fun _ : V ↦ signedRomanValueFinset).filter fun f ↦
        IsSignedRomanDom G f := by
  classical
  ext f
  simp [signedRomanDomFinset]

@[simp, grind =]
lemma mem_signedRomanDomFinset [Fintype V] (G : SimpleGraph V) (f : V → ℤ) :
    f ∈ signedRomanDomFinset G ↔ IsSignedRomanDom G f := by
  classical
  simp only [signedRomanDomFinset, Finset.mem_filter, Fintype.mem_piFinset,
    mem_signedRomanValueFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

lemma signedRomanDomFinset_nonempty [Fintype V] (G : SimpleGraph V) :
    (signedRomanDomFinset G).Nonempty :=
  ⟨fun _ ↦ 1, (mem_signedRomanDomFinset G _).mpr (isSignedRomanDom_const_one G)⟩

/-- The finite set of all signed total Roman dominating functions on `G`. -/
noncomputable def signedTotalRomanDomFinset [Fintype V] (G : SimpleGraph V) :
    Finset (V → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : V ↦ signedRomanValueFinset).filter
    fun f ↦ IsSignedTotalRomanDom G f

@[simp, grind =]
lemma mem_signedTotalRomanDomFinset [Fintype V] (G : SimpleGraph V) (f : V → ℤ) :
    f ∈ signedTotalRomanDomFinset G ↔ IsSignedTotalRomanDom G f := by
  classical
  simp only [signedTotalRomanDomFinset, Finset.mem_filter, Fintype.mem_piFinset,
    mem_signedRomanValueFinset_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

lemma signedTotalRomanDomFinset_nonempty_iff [Fintype V] (G : SimpleGraph V) :
    (signedTotalRomanDomFinset G).Nonempty ↔ ∀ v, (G.neighborSet v).Nonempty := by
  simp only [Finset.Nonempty, mem_signedTotalRomanDomFinset]
  exact exists_isSignedTotalRomanDom_iff G

/-- The **signed Roman domination number** $\gamma_{sR}(G) \in \mathbb{Z}$, defined as the minimum
weight $\omega(f)$ over all signed Roman dominating functions of `G`. -/
noncomputable def signedRomanDomNumber [Fintype V] (G : SimpleGraph V) : ℤ :=
  ((signedRomanDomFinset G).image signedRomanWeight).min'
    ((signedRomanDomFinset_nonempty G).image signedRomanWeight)

lemma signedRomanDomNumber_def [Fintype V] (G : SimpleGraph V) :
    signedRomanDomNumber G =
      ((signedRomanDomFinset G).image signedRomanWeight).min'
        ((signedRomanDomFinset_nonempty G).image signedRomanWeight) := by rfl

/-- Every finite graph admits a signed Roman dominating function achieving
`signedRomanDomNumber G`. -/
theorem exists_isSignedRomanDom_weight_eq_signedRomanDomNumber [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → ℤ, IsSignedRomanDom G f ∧ signedRomanWeight f = signedRomanDomNumber G := by
  have hmem : signedRomanDomNumber G ∈ (signedRomanDomFinset G).image signedRomanWeight :=
    Finset.min'_mem _ _
  obtain ⟨f, hf, hwt⟩ := Finset.mem_image.mp hmem
  exact ⟨f, (mem_signedRomanDomFinset G f).mp hf, hwt⟩

/-- Upper bound on `signedRomanDomNumber G` from any signed Roman dominating function. -/
theorem signedRomanDomNumber_le_of_isSignedRomanDom [Fintype V] {G : SimpleGraph V} {f : V → ℤ}
    (hf : IsSignedRomanDom G f) : signedRomanDomNumber G ≤ signedRomanWeight f :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((mem_signedRomanDomFinset G f).mpr hf))

/-- Trivial upper bound $\gamma_{sR}(G) \le |V|$ via the constant `+1` assignment. -/
theorem signedRomanDomNumber_le_card [Fintype V] (G : SimpleGraph V) :
    signedRomanDomNumber G ≤ (Fintype.card V : ℤ) := by
  simpa using signedRomanDomNumber_le_of_isSignedRomanDom (isSignedRomanDom_const_one G)

/-- Lower bound $-|V| \le \gamma_{sR}(G)$ since every value in `{-1, 1, 2}` is at least `-1`. -/
theorem neg_card_le_signedRomanDomNumber [Fintype V] (G : SimpleGraph V) :
    -(Fintype.card V : ℤ) ≤ signedRomanDomNumber G := by
  obtain ⟨f, hf, hwt⟩ := exists_isSignedRomanDom_weight_eq_signedRomanDomNumber G
  rw [← hwt, signedRomanWeight_def]
  have hle : ∑ _v : V, (-1 : ℤ) ≤ ∑ v : V, f v :=
    Finset.sum_le_sum fun v _ ↦ (hf.1 v).neg_one_le
  simpa using hle

/-- Graph isomorphism preserves `signedRomanDomNumber`. -/
theorem Iso.signedRomanDomNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : signedRomanDomNumber G = signedRomanDomNumber H := by
  obtain ⟨f, hf, hwtG⟩ := exists_isSignedRomanDom_weight_eq_signedRomanDomNumber G
  obtain ⟨g, hg, hwtH⟩ := exists_isSignedRomanDom_weight_eq_signedRomanDomNumber H
  refine le_antisymm ?_ ?_
  · rw [← hwtH, ← Iso.signedRomanWeight_comp e g]
    exact signedRomanDomNumber_le_of_isSignedRomanDom ((Iso.isSignedRomanDom_comp_iff e g).mpr hg)
  · rw [← hwtG, ← Iso.signedRomanWeight_comp e.symm f]
    exact signedRomanDomNumber_le_of_isSignedRomanDom
      ((Iso.isSignedRomanDom_comp_iff e.symm f).mpr hf)

/-- The **signed total Roman domination number** $\gamma_{stR}(G) \in \mathrm{WithTop}\ \mathbb{Z}$,
taking value `⊤` when `G` has an isolated vertex and the minimum STRDF weight otherwise. -/
noncomputable def signedTotalRomanDomNumber [Fintype V] (G : SimpleGraph V) : WithTop ℤ :=
  ((signedTotalRomanDomFinset G).image signedRomanWeight).min

lemma signedTotalRomanDomNumber_def [Fintype V] (G : SimpleGraph V) :
    signedTotalRomanDomNumber G =
      ((signedTotalRomanDomFinset G).image signedRomanWeight).min := by rfl

/-- `signedTotalRomanDomNumber G = ⊤` if and only if `G` has an isolated vertex. -/
theorem signedTotalRomanDomNumber_eq_top_iff [Fintype V] (G : SimpleGraph V) :
    signedTotalRomanDomNumber G = ⊤ ↔ ∃ v, G.neighborSet v = ∅ := by
  rw [signedTotalRomanDomNumber_def, Finset.min_eq_top, Finset.image_eq_empty,
    ← Finset.not_nonempty_iff_eq_empty, signedTotalRomanDomFinset_nonempty_iff]
  push Not
  simp

/-- When `G` has no isolated vertices, `signedTotalRomanDomNumber G` is achieved by an STRDF. -/
theorem exists_isSignedTotalRomanDom_weight_eq_signedTotalRomanDomNumber [Fintype V]
    {G : SimpleGraph V} (hne : ∀ v, (G.neighborSet v).Nonempty) :
    ∃ f : V → ℤ, IsSignedTotalRomanDom G f ∧
      (signedRomanWeight f : WithTop ℤ) = signedTotalRomanDomNumber G := by
  have himg : ((signedTotalRomanDomFinset G).image signedRomanWeight).Nonempty :=
    ((signedTotalRomanDomFinset_nonempty_iff G).mpr hne).image _
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty himg
  obtain ⟨f, hf, hwt⟩ := Finset.mem_image.mp (Finset.mem_of_min hm)
  refine ⟨f, (mem_signedTotalRomanDomFinset G f).mp hf, ?_⟩
  rw [hwt, signedTotalRomanDomNumber_def]
  exact hm.symm

/-- Upper bound on `signedTotalRomanDomNumber G` from any signed total Roman dominating
function. -/
theorem signedTotalRomanDomNumber_le_of_isSignedTotalRomanDom [Fintype V] {G : SimpleGraph V}
    {f : V → ℤ} (hf : IsSignedTotalRomanDom G f) :
    signedTotalRomanDomNumber G ≤ (signedRomanWeight f : WithTop ℤ) :=
  Finset.min_le (Finset.mem_image_of_mem _ ((mem_signedTotalRomanDomFinset G f).mpr hf))

/-- Exact `IsLeast` characterization of `signedTotalRomanDomNumber G` as a finite integer `m`. -/
theorem signedTotalRomanDomNumber_eq_coe_iff_isLeast [Fintype V] (G : SimpleGraph V) (m : ℤ) :
    signedTotalRomanDomNumber G = (m : WithTop ℤ) ↔
      IsLeast {w : ℤ | ∃ f : V → ℤ, IsSignedTotalRomanDom G f ∧ signedRomanWeight f = w} m := by
  constructor
  · intro hm
    have hne : ∀ v, (G.neighborSet v).Nonempty := by
      by_contra hiso
      push Not at hiso
      obtain ⟨v, hv⟩ := hiso
      have htop := (signedTotalRomanDomNumber_eq_top_iff G).mpr ⟨v, hv⟩
      rw [hm] at htop
      exact WithTop.coe_ne_top htop
    obtain ⟨f, hf, hwt⟩ := exists_isSignedTotalRomanDom_weight_eq_signedTotalRomanDomNumber hne
    have hfm : signedRomanWeight f = m := WithTop.coe_injective (hwt.trans hm)
    refine ⟨⟨f, hf, hfm⟩, ?_⟩
    rintro w ⟨g, hg, rfl⟩
    exact WithTop.coe_le_coe.mp (hm ▸ signedTotalRomanDomNumber_le_of_isSignedTotalRomanDom hg)
  · rintro ⟨⟨f, hf, rfl⟩, hmin⟩
    refine le_antisymm (signedTotalRomanDomNumber_le_of_isSignedTotalRomanDom hf) ?_
    have hne : ∀ v, (G.neighborSet v).Nonempty :=
      (exists_isSignedTotalRomanDom_iff G).mp ⟨f, hf⟩
    obtain ⟨g, hg, hwtg⟩ := exists_isSignedTotalRomanDom_weight_eq_signedTotalRomanDomNumber hne
    rw [← hwtg]
    exact WithTop.coe_le_coe.mpr (hmin ⟨g, hg, rfl⟩)

/-- Graph isomorphism preserves `signedTotalRomanDomNumber`. -/
theorem Iso.signedTotalRomanDomNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    signedTotalRomanDomNumber G = signedTotalRomanDomNumber H := by
  by_cases hne : ∀ v, (G.neighborSet v).Nonempty
  · have hneH : ∀ w, (H.neighborSet w).Nonempty := fun w ↦ by
      obtain ⟨u, hu⟩ := hne (e.symm w)
      exact ⟨e u, by simpa using e.map_adj_iff.mpr hu⟩
    obtain ⟨f, hf, hwtG⟩ :=
      exists_isSignedTotalRomanDom_weight_eq_signedTotalRomanDomNumber hne
    obtain ⟨g, hg, hwtH⟩ :=
      exists_isSignedTotalRomanDom_weight_eq_signedTotalRomanDomNumber hneH
    refine le_antisymm ?_ ?_
    · rw [← hwtH, ← Iso.signedRomanWeight_comp e g]
      exact signedTotalRomanDomNumber_le_of_isSignedTotalRomanDom
        ((Iso.isSignedTotalRomanDom_comp_iff e g).mpr hg)
    · rw [← hwtG, ← Iso.signedRomanWeight_comp e.symm f]
      exact signedTotalRomanDomNumber_le_of_isSignedTotalRomanDom
        ((Iso.isSignedTotalRomanDom_comp_iff e.symm f).mpr hf)
  · push Not at hne
    obtain ⟨v, hv⟩ := hne
    have hv' : G.neighborSet v = ∅ := hv
    have hw' : H.neighborSet (e v) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
      (Set.eq_empty_iff_forall_notMem.mp hv' (e.symm w))
        (e.map_adj_iff.mp (by simpa using hw))
    rw [(signedTotalRomanDomNumber_eq_top_iff G).mpr ⟨v, hv'⟩,
      (signedTotalRomanDomNumber_eq_top_iff H).mpr ⟨e v, hw'⟩]

end DominationNumbers

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- On an empty vertex type, the signed Roman domination number is `0`. -/
@[simp]
theorem signedRomanDomNumber_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    signedRomanDomNumber G = 0 := by
  obtain ⟨f, _, hwt⟩ := exists_isSignedRomanDom_weight_eq_signedRomanDomNumber G
  rw [← hwt, signedRomanWeight_def, Fintype.sum_empty]

/-- On an empty vertex type, the signed total Roman domination number is `(0 : ℤ)`. -/
@[simp]
theorem signedTotalRomanDomNumber_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : signedTotalRomanDomNumber G = (0 : ℤ) := by
  obtain ⟨f, _, hwt⟩ :=
    exists_isSignedTotalRomanDom_weight_eq_signedTotalRomanDomNumber (G := G) isEmptyElim
  rw [← hwt, signedRomanWeight_def, Fintype.sum_empty]

/-- Canonical witness: $\gamma_{sR}(K_2) = 1$, attained by `(2, -1)`. -/
theorem signedRomanDomNumber_top_fin_two :
    signedRomanDomNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
  let f : Fin 2 → ℤ := ![2, -1]
  have hf : IsSignedRomanDom (⊤ : SimpleGraph (Fin 2)) f := by
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;> simp [f]
    · fin_cases v
      · simp [f] at hv
      · exact ⟨0, by decide, by simp [f]⟩
    · rw [signedRomanClosedNeighborSum_eq_sum_filter (⊤ : SimpleGraph (Fin 2)) f v]
      have hfil : Finset.univ.filter (fun u : Fin 2 ↦ u = v ∨ (⊤ : SimpleGraph (Fin 2)).Adj v u) =
          {0, 1} := by
        ext u; fin_cases v <;> fin_cases u <;> simp
      rw [hfil, Finset.sum_pair (by decide)]
      simp [f]
  have hwt : signedRomanWeight f = 1 := by simp [signedRomanWeight, Fin.sum_univ_two, f]
  refine le_antisymm
    (hwt ▸ signedRomanDomNumber_le_of_isSignedRomanDom hf) ?_
  obtain ⟨g, hg, hwtg⟩ :=
    exists_isSignedRomanDom_weight_eq_signedRomanDomNumber (⊤ : SimpleGraph (Fin 2))
  rw [← hwtg, signedRomanWeight_def, Fin.sum_univ_two]
  have h0 := hg.2.2 0
  rw [signedRomanClosedNeighborSum_eq_sum_filter (⊤ : SimpleGraph (Fin 2)) g 0] at h0
  have hfil : Finset.univ.filter (fun u : Fin 2 ↦ u = 0 ∨ (⊤ : SimpleGraph (Fin 2)).Adj 0 u) =
      {0, 1} := by
    ext u; fin_cases u <;> simp
  rw [hfil, Finset.sum_pair (by decide)] at h0
  exact h0

/-- Canonical witness: $\gamma_{stR}(K_2) = (2 : \mathbb{Z})$, attained by `(1, 1)`. -/
theorem signedTotalRomanDomNumber_top_fin_two :
    signedTotalRomanDomNumber (⊤ : SimpleGraph (Fin 2)) = (2 : ℤ) := by
  have hne : ∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).neighborSet v).Nonempty := fun v ↦ by
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hconst : signedRomanWeight (fun _ : Fin 2 ↦ (1 : ℤ)) = 2 := by simp
  refine le_antisymm ?_ ?_
  · rw [← hconst]
    exact signedTotalRomanDomNumber_le_of_isSignedTotalRomanDom
      (isSignedTotalRomanDom_const_one_of_forall_nonempty hne)
  · obtain ⟨g, hg, hwtg⟩ :=
      exists_isSignedTotalRomanDom_weight_eq_signedTotalRomanDomNumber hne
    rw [← hwtg]
    have h0 := hg.2.2 0
    have h1 := hg.2.2 1
    rw [signedRomanOpenNeighborSum_eq_sum_filter (⊤ : SimpleGraph (Fin 2)) g 0] at h0
    rw [signedRomanOpenNeighborSum_eq_sum_filter (⊤ : SimpleGraph (Fin 2)) g 1] at h1
    have hf0 : Finset.univ.filter (fun u : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)).Adj 0 u) = {1} := by
      ext u; fin_cases u <;> simp
    have hf1 : Finset.univ.filter (fun u : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)).Adj 1 u) = {0} := by
      ext u; fin_cases u <;> simp
    rw [hf0, Finset.sum_singleton] at h0
    rw [hf1, Finset.sum_singleton] at h1
    have hsum : signedRomanWeight g = g 0 + g 1 := by simp [signedRomanWeight, Fin.sum_univ_two]
    exact WithTop.coe_le_coe.mpr (by omega)

/-- Canonical witness: $\gamma_{sR}(\overline{K_2}) = 2$, attained by `(1, 1)`. -/
theorem signedRomanDomNumber_bot_fin_two :
    signedRomanDomNumber (⊥ : SimpleGraph (Fin 2)) = 2 := by
  refine le_antisymm ((signedRomanDomNumber_le_card (⊥ : SimpleGraph (Fin 2))).trans_eq (by simp))
    ?_
  obtain ⟨g, hg, hwtg⟩ :=
    exists_isSignedRomanDom_weight_eq_signedRomanDomNumber (⊥ : SimpleGraph (Fin 2))
  rw [← hwtg, signedRomanWeight_def, Fin.sum_univ_two]
  have h0 := hg.2.2 0
  have h1 := hg.2.2 1
  simp only [signedRomanClosedNeighborSum_bot] at h0 h1
  omega

/-- Canonical witness: $\gamma_{stR}(\overline{K_2}) = \top$ because every vertex is isolated. -/
theorem signedTotalRomanDomNumber_bot_fin_two :
    signedTotalRomanDomNumber (⊥ : SimpleGraph (Fin 2)) = ⊤ :=
  (signedTotalRomanDomNumber_eq_top_iff (⊥ : SimpleGraph (Fin 2))).mpr ⟨0, by simp⟩

/-- Witness that `IsSignedTotalRomanDom` does not imply `IsSignedRomanDom`: on $C_4$, the function
`(-1, 2, 2, -1)` is a signed total Roman dominating function with closed sum `0 < 1` at `0`. -/
theorem exists_isSignedTotalRomanDom_not_isSignedRomanDom :
    ∃ (G : SimpleGraph (Fin 4)) (f : Fin 4 → ℤ),
      IsSignedTotalRomanDom G f ∧ ¬ IsSignedRomanDom G f := by
  let c4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b : Fin 4 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0)
  let f : Fin 4 → ℤ := ![-1, 2, 2, -1]
  have hf_tot : IsSignedTotalRomanDom c4 f := by
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;> simp [f]
    · fin_cases v
      · exact ⟨1, by simp [c4], by simp [f]⟩
      · simp [f] at hv
      · simp [f] at hv
      · exact ⟨2, by simp [c4], by simp [f]⟩
    · rw [signedRomanOpenNeighborSum_eq_sum_filter c4 f v]
      have h0 : Finset.univ.filter (fun u : Fin 4 ↦ c4.Adj 0 u) = {1, 3} := by
        ext u; fin_cases u <;> simp [c4]
      have h1 : Finset.univ.filter (fun u : Fin 4 ↦ c4.Adj 1 u) = {0, 2} := by
        ext u; fin_cases u <;> simp [c4]
      have h2 : Finset.univ.filter (fun u : Fin 4 ↦ c4.Adj 2 u) = {1, 3} := by
        ext u; fin_cases u <;> simp [c4]
      have h3 : Finset.univ.filter (fun u : Fin 4 ↦ c4.Adj 3 u) = {0, 2} := by
        ext u; fin_cases u <;> simp [c4]
      fin_cases v
      · change 1 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin 4 ↦ c4.Adj 0 u), f u
        rw [h0, Finset.sum_pair (by decide)]; simp [f]
      · change 1 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin 4 ↦ c4.Adj 1 u), f u
        rw [h1, Finset.sum_pair (by decide)]; simp [f]
      · change 1 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin 4 ↦ c4.Adj 2 u), f u
        rw [h2, Finset.sum_pair (by decide)]; simp [f]
      · change 1 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin 4 ↦ c4.Adj 3 u), f u
        rw [h3, Finset.sum_pair (by decide)]; simp [f]
  refine ⟨c4, f, hf_tot, fun hf_srd ↦ ?_⟩
  have h0 := hf_srd.2.2 0
  rw [signedRomanClosedNeighborSum_eq_add_signedRomanOpenNeighborSum] at h0
  have hop0 : signedRomanOpenNeighborSum c4 f 0 = 1 := by
    rw [signedRomanOpenNeighborSum_eq_sum_filter c4 f 0]
    have hfil : Finset.univ.filter (fun u : Fin 4 ↦ c4.Adj 0 u) = {1, 3} := by
      ext u; fin_cases u <;> simp [c4]
    rw [hfil, Finset.sum_pair (by decide)]; simp [f]
  have hf0 : f 0 = -1 := by simp [f]
  omega

/-- Witness that `IsSignedRomanDom` does not imply `IsSignedTotalRomanDom`: on $K_2$, `(2, -1)`
is an SRDF whose open neighborhood sum at `0` is `-1 < 1`. -/
theorem exists_isSignedRomanDom_not_isSignedTotalRomanDom :
    ∃ (G : SimpleGraph (Fin 2)) (f : Fin 2 → ℤ),
      IsSignedRomanDom G f ∧ ¬ IsSignedTotalRomanDom G f := by
  let f : Fin 2 → ℤ := ![2, -1]
  have hf_srd : IsSignedRomanDom (⊤ : SimpleGraph (Fin 2)) f := by
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;> simp [f]
    · fin_cases v
      · simp [f] at hv
      · exact ⟨0, by decide, by simp [f]⟩
    · rw [signedRomanClosedNeighborSum_eq_sum_filter (⊤ : SimpleGraph (Fin 2)) f v]
      have hfil : Finset.univ.filter (fun u : Fin 2 ↦ u = v ∨ (⊤ : SimpleGraph (Fin 2)).Adj v u) =
          {0, 1} := by
        ext u; fin_cases v <;> fin_cases u <;> simp
      rw [hfil, Finset.sum_pair (by decide)]
      simp [f]
  refine ⟨⊤, f, hf_srd, fun hf_tot ↦ ?_⟩
  have h0 := hf_tot.2.2 0
  have hop0 : signedRomanOpenNeighborSum (⊤ : SimpleGraph (Fin 2)) f 0 = -1 := by
    rw [signedRomanOpenNeighborSum_eq_sum_filter (⊤ : SimpleGraph (Fin 2)) f 0]
    have hfil : Finset.univ.filter (fun u : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)).Adj 0 u) = {1} := by
      ext u; fin_cases u <;> simp
    rw [hfil, Finset.sum_singleton]; simp [f]
  omega

end Witnesses

end PaperLib.SimpleGraph
