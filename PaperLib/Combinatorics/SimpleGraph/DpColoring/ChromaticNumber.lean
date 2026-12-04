module

public import PaperLib.Combinatorics.SimpleGraph.DpColoring.Fractional

/-!
# Choice Number and DP-Chromatic Number Bridges

Bridges between the multiple-coloring invariants in
`PaperLib.Combinatorics.SimpleGraph.DpColoring.{Basic,Fractional}` and the canonical integral
invariants `SimpleGraph.listChromaticNumber` (`PlanarColoring`) and
`SimpleGraph.dpChromaticNumber` (`DPColoring`), together with boundary values, fractional bounds,
and exact values on `K₂` and `K₃`.

## Main declarations

* Monotonicity and `(·, 1)` bridges: `SimpleGraph.IsMultiListColorable.mono_left`,
  `SimpleGraph.IsMultiChoosable.mono_left`,
  `SimpleGraph.isMultiListColorable_one_iff_isListColorable`,
  `SimpleGraph.isMultiChoosable_one_iff_isChoosable`,
  `SimpleGraph.isMultiDpColorable_single_one_iff_isDPColorable`,
  `SimpleGraph.IsDPColorable.isMultiChoosable`,
  `SimpleGraph.IsMultiChoosable.isColorable`,
  `SimpleGraph.Colorable.isAbColorable_one`.
* Boundary values and integer hierarchy:
  `SimpleGraph.listChromaticNumber_eq_zero_of_isEmpty`,
  `SimpleGraph.listChromaticNumber_pos_of_nonempty`,
  `SimpleGraph.listChromaticNumber_le_card`,
  `SimpleGraph.dpChromaticNumber_eq_zero_of_isEmpty`,
  `SimpleGraph.dpChromaticNumber_pos_of_nonempty`,
  `SimpleGraph.dpChromaticNumber_le_card`,
  `SimpleGraph.chromaticNumber_le_listChromaticNumber`.
* Fractional bridges:
  `SimpleGraph.fractionalChoiceNumber_le_listChromaticNumber`,
  `SimpleGraph.fractionalDpChromaticNumber_le_dpChromaticNumber`,
  `SimpleGraph.strongFractionalChoiceNumber_ge_listChromaticNumber_sub_one`,
  `SimpleGraph.strongFractionalDpChromaticNumber_ge_dpChromaticNumber_sub_one`.
* Witnesses on complete graphs:
  `SimpleGraph.dpChromaticNumber_completeGraph_fin_two`,
  `SimpleGraph.listChromaticNumber_completeGraph_fin_two`,
  `SimpleGraph.dpChromaticNumber_completeGraph_fin_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Monotonicity and Bridges to Canonical List and DP Invariants -/

section Bridges

variable {V : Type*}

/-- Enlarging each vertex's available color list preserves `(L, g)`-list-colorability. -/
theorem IsMultiListColorable.mono_left {G : SimpleGraph V} {L₁ L₂ : V → Finset ℕ} {g : V → ℕ}
    (hsub : ∀ v, L₁ v ⊆ L₂ v) (h : G.IsMultiListColorable L₁ g) :
    G.IsMultiListColorable L₂ g := by
  obtain ⟨φ, hφ⟩ := h
  rw [isMultiListColoring_iff] at hφ
  exact ⟨φ, isMultiListColoring_iff.mpr ⟨fun v ↦ (hφ.1 v).trans (hsub v), hφ.2.1, hφ.2.2⟩⟩

/-- Enlarging list size preserves `(a, b)`-choosability. -/
theorem IsMultiChoosable.mono_left {G : SimpleGraph V} {a₁ a₂ b : ℕ} (ha : a₁ ≤ a₂)
    (h : G.IsMultiChoosable a₁ b) : G.IsMultiChoosable a₂ b := by
  classical
  intro L hL
  have hex : ∀ v : V, ∃ s : Finset ℕ, s ⊆ L v ∧ s.card = a₁ := fun v ↦
    Finset.exists_subset_card_eq (ha.trans_eq (hL v).symm)
  choose L₁ hL₁ using hex
  exact (h L₁ fun v ↦ (hL₁ v).2).mono_left fun v ↦ (hL₁ v).1

/-- Multiple `(L, 1)`-list-colorability coincides with `SimpleGraph.IsListColorable L`. -/
theorem isMultiListColorable_one_iff_isListColorable {G : SimpleGraph V} {L : V → Finset ℕ} :
    G.IsMultiListColorable L (fun _ ↦ 1) ↔ G.IsListColorable L := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩
    rw [isMultiListColoring_iff] at hφ
    have hex : ∀ v : V, ∃ c : ℕ, φ v = {c} := fun v ↦ Finset.card_eq_one.mp (hφ.2.1 v)
    choose c hc using hex
    refine isListColorable_iff.mpr ⟨c, isListColoring_iff.mpr ⟨fun v ↦ ?_, fun u v huv hEq ↦ ?_⟩⟩
    · exact hφ.1 v (hc v ▸ Finset.mem_singleton_self _)
    · have hu : c u ∈ φ u := hc u ▸ Finset.mem_singleton_self (c u)
      have hv : c u ∈ φ v := hEq ▸ (hc v ▸ Finset.mem_singleton_self (c v))
      exact Finset.disjoint_left.mp (hφ.2.2 huv) hu hv
  · rintro ⟨c, hc⟩
    rw [isListColoring_iff] at hc
    refine ⟨fun v ↦ {c v}, isMultiListColoring_iff.mpr
      ⟨fun v x hx ↦ (Finset.mem_singleton.mp hx) ▸ hc.1 v,
        fun v ↦ Finset.card_singleton _,
        fun u v huv ↦ Finset.disjoint_singleton.mpr (hc.2 huv)⟩⟩

/-- `(k, 1)`-choosability coincides with `SimpleGraph.IsChoosable k`. -/
theorem isMultiChoosable_one_iff_isChoosable {G : SimpleGraph V} {k : ℕ} :
    G.IsMultiChoosable k 1 ↔ G.IsChoosable k := by
  classical
  constructor
  · intro h L hL
    have hex : ∀ v : V, ∃ s : Finset ℕ, s ⊆ L v ∧ s.card = k :=
      fun v ↦ Finset.exists_subset_card_eq (hL v)
    choose L₁ hL₁ using hex
    exact isMultiListColorable_one_iff_isListColorable.mp
      ((h L₁ fun v ↦ (hL₁ v).2).mono_left fun v ↦ (hL₁ v).1)
  · intro h L hL
    exact isMultiListColorable_one_iff_isListColorable.mpr (h L fun v ↦ (hL v).ge)

/-- For finite graphs, `(k, 1)`-DP-colorability coincides with `SimpleGraph.IsDPColorable`. -/
theorem isMultiDpColorable_single_one_iff_isDPColorable [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.IsMultiDpColorable (fun _ ↦ k) (fun _ ↦ 1) ↔ G.IsDPColorable (fun _ ↦ k) :=
  isMultiDpColorable_one_iff_isDPColorable

/-- Every `k`-DP-colorable graph is `(k, 1)`-choosable. -/
theorem IsDPColorable.isMultiChoosable {G : SimpleGraph V} {k : ℕ}
    (h : G.IsDPColorable (fun _ ↦ k)) : G.IsMultiChoosable k 1 :=
  isMultiChoosable_one_iff_isChoosable.mpr h.isChoosable

/-- Every `(k, 1)`-choosable graph is `k`-colorable. -/
theorem IsMultiChoosable.isColorable {G : SimpleGraph V} {k : ℕ}
    (h : G.IsMultiChoosable k 1) : G.Colorable k :=
  (isMultiChoosable_one_iff_isChoosable.mp h).colorable

/-- Every `a`-colorable graph is `(a, 1)`-colorable. -/
theorem Colorable.isAbColorable_one {G : SimpleGraph V} {a : ℕ} (h : G.Colorable a) :
    G.IsAbColorable a 1 := by
  obtain ⟨c⟩ := h
  refine ⟨fun v ↦ {c v}, isMultiColoring_iff.mpr
    ⟨fun v ↦ Finset.card_singleton (c v),
      fun u v huv ↦ Finset.disjoint_singleton.mpr (c.valid huv)⟩⟩

end Bridges

/-! ### 2. Boundary Values and Integer Hierarchy -/

section BoundaryAndHierarchy

variable {V : Type*}

/-- Any graph on an empty vertex type has list chromatic number `0`. -/
@[simp] theorem listChromaticNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.listChromaticNumber = 0 := by
  have h0 : G.IsChoosable 0 := fun _ _ ↦ isListColorable_iff.mpr
    ⟨fun v ↦ IsEmpty.elim ‹IsEmpty V› v, fun v ↦ IsEmpty.elim ‹IsEmpty V› v,
      fun u ↦ IsEmpty.elim ‹IsEmpty V› u⟩
  exact Nat.eq_zero_of_le_zero ((G.listChromaticNumber_le_iff 0).mpr h0)

/-- Every finite graph on a nonempty vertex type has list chromatic number at least `1`. -/
theorem listChromaticNumber_pos_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.listChromaticNumber := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_contra! hlt
  have h0 : G.listChromaticNumber = 0 := by omega
  obtain ⟨c, hcL, _⟩ := (h0 ▸ G.isChoosable_listChromaticNumber) (fun _ ↦ ∅) fun _ ↦ le_rfl
  exact Finset.notMem_empty _ (hcL v₀)

/-- For a finite graph, `ch(G) ≤ |V|`. -/
theorem listChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.listChromaticNumber ≤ Fintype.card V :=
  (G.listChromaticNumber_le_iff (Fintype.card V)).mpr <| by
    simpa [Nat.card_eq_fintype_card] using G.isChoosable_nat_card

/-- Any graph on an empty vertex type has DP-chromatic number `0`. -/
@[simp] theorem dpChromaticNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.dpChromaticNumber = 0 := by
  have h0 : G.IsDPColorable (fun _ ↦ 0) := fun _ ↦
    ⟨fun v ↦ IsEmpty.elim ‹IsEmpty V› v, fun u ↦ IsEmpty.elim ‹IsEmpty V› u⟩
  exact Nat.eq_zero_of_le_zero ((G.dpChromaticNumber_le_iff 0).mpr h0)

/-- Every finite graph on a nonempty vertex type has DP-chromatic number at least `1`. -/
theorem dpChromaticNumber_pos_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.dpChromaticNumber := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact G.isDPColorable_dpChromaticNumber.one_le v₀

/-- For a finite graph, `χ_DP(G) ≤ |V|`. -/
theorem dpChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.dpChromaticNumber ≤ Fintype.card V :=
  (G.dpChromaticNumber_le_iff (Fintype.card V)).mpr <| by
    simpa [Nat.card_eq_fintype_card] using G.isDPColorable_nat_card

/-- For finite graphs, the chromatic number is at most the list chromatic number in `ℕ∞`. -/
theorem chromaticNumber_le_listChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ (G.listChromaticNumber : ℕ∞) :=
  G.isChoosable_listChromaticNumber.colorable.chromaticNumber_le

end BoundaryAndHierarchy

/-! ### 3. Fractional Bridges -/

section FractionalBridges

variable {V : Type*}

/-- For finite graphs, the fractional choice number is at most the list chromatic number. -/
theorem fractionalChoiceNumber_le_listChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.fractionalChoiceNumber ≤ (G.listChromaticNumber : ℝ) := by
  have hk : G.IsMultiChoosable G.listChromaticNumber 1 :=
    isMultiChoosable_one_iff_isChoosable.mpr G.isChoosable_listChromaticNumber
  exact csInf_le (bddBelow_fractionalChoiceSet G)
    ⟨G.listChromaticNumber, 1, Nat.zero_lt_one, hk, by simp⟩

/-- For finite graphs, the fractional DP-chromatic number is at most the DP-chromatic number. -/
theorem fractionalDpChromaticNumber_le_dpChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.fractionalDpChromaticNumber ≤ (G.dpChromaticNumber : ℝ) := by
  have hk : G.IsMultiDpColorable (fun _ ↦ G.dpChromaticNumber) (fun _ ↦ 1) :=
    isMultiDpColorable_one_iff_isDPColorable.mpr G.isDPColorable_dpChromaticNumber
  exact csInf_le (bddBelow_fractionalDpSet G)
    ⟨G.dpChromaticNumber, 1, Nat.zero_lt_one, hk, by simp⟩

/-- For finite graphs, `ch(G) - 1 ≤ ch_f*(G)`. -/
theorem strongFractionalChoiceNumber_ge_listChromaticNumber_sub_one [Finite V]
    (G : SimpleGraph V) :
    (G.listChromaticNumber : ℝ) - 1 ≤ G.strongFractionalChoiceNumber := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [strongFractionalChoiceNumber_of_isEmpty]
  · have hpos : 1 ≤ G.listChromaticNumber := listChromaticNumber_pos_of_nonempty G
    refine le_csInf (nonempty_strongFractionalChoiceSet G) fun r hr ↦ ?_
    by_contra! hlt
    have hr_le : r ≤ ((G.listChromaticNumber - 1 : ℕ) : ℝ) / (1 : ℕ) := by
      rw [Nat.cast_sub hpos]
      simpa using hlt.le
    have hch : G.IsChoosable (G.listChromaticNumber - 1) :=
      isMultiChoosable_one_iff_isChoosable.mp
        (hr (G.listChromaticNumber - 1) 1 Nat.zero_lt_one hr_le)
    have hle : G.listChromaticNumber ≤ G.listChromaticNumber - 1 :=
      (G.listChromaticNumber_le_iff _).mpr hch
    omega

/-- For finite graphs, `χ_DP(G) - 1 ≤ χ_DP**(G)`. -/
theorem strongFractionalDpChromaticNumber_ge_dpChromaticNumber_sub_one [Finite V]
    (G : SimpleGraph V) :
    (G.dpChromaticNumber : ℝ) - 1 ≤ G.strongFractionalDpChromaticNumber := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [strongFractionalDpChromaticNumber_of_isEmpty]
  · have hpos : 1 ≤ G.dpChromaticNumber := dpChromaticNumber_pos_of_nonempty G
    refine le_csInf (nonempty_strongFractionalDpSet G) fun r hr ↦ ?_
    by_contra! hlt
    have hr_le : r ≤ ((G.dpChromaticNumber - 1 : ℕ) : ℝ) / (1 : ℕ) := by
      rw [Nat.cast_sub hpos]
      simpa using hlt.le
    have hdp : G.IsDPColorable (fun _ ↦ G.dpChromaticNumber - 1) :=
      isMultiDpColorable_one_iff_isDPColorable.mp
        (hr (G.dpChromaticNumber - 1) 1 Nat.zero_lt_one hr_le)
    have hle : G.dpChromaticNumber ≤ G.dpChromaticNumber - 1 :=
      (G.dpChromaticNumber_le_iff _).mpr hdp
    omega

end FractionalBridges

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- `K₂` has DP-chromatic number `2`. -/
theorem dpChromaticNumber_completeGraph_fin_two :
    (completeGraph (Fin 2)).dpChromaticNumber = 2 := by
  refine le_antisymm
    (((completeGraph (Fin 2)).dpChromaticNumber_le_iff 2).mpr
      isDPColorable_completeGraph_fin_two_two) ?_
  by_contra! hlt
  have hdp :
      (completeGraph (Fin 2)).IsDPColorable (fun _ ↦ (completeGraph (Fin 2)).dpChromaticNumber) :=
    (completeGraph (Fin 2)).isDPColorable_dpChromaticNumber
  exact not_isDPColorable_completeGraph_fin_two_one (hdp.mono fun _ ↦ by omega)

/-- `K₂` has list chromatic number `2`. -/
theorem listChromaticNumber_completeGraph_fin_two :
    (completeGraph (Fin 2)).listChromaticNumber = 2 := by
  refine le_antisymm
    (((completeGraph (Fin 2)).listChromaticNumber_le_dpChromaticNumber).trans_eq
      dpChromaticNumber_completeGraph_fin_two) ?_
  have h2 : (2 : ℕ∞) ≤ ((completeGraph (Fin 2)).listChromaticNumber : ℕ∞) := by
    calc (2 : ℕ∞) = (completeGraph (Fin 2)).chromaticNumber := by
          rw [completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin]
          rfl
      _ ≤ ((completeGraph (Fin 2)).listChromaticNumber : ℕ∞) :=
          chromaticNumber_le_listChromaticNumber _
  exact_mod_cast h2

/-- `K₃` has DP-chromatic number `3`. -/
theorem dpChromaticNumber_completeGraph_fin_three :
    (completeGraph (Fin 3)).dpChromaticNumber = 3 := by
  have hle : (completeGraph (Fin 3)).dpChromaticNumber ≤ 3 := by
    simpa using dpChromaticNumber_le_card (completeGraph (Fin 3))
  refine le_antisymm hle ?_
  by_contra! hlt
  have hdp :
      (completeGraph (Fin 3)).IsDPColorable (fun _ ↦ (completeGraph (Fin 3)).dpChromaticNumber) :=
    (completeGraph (Fin 3)).isDPColorable_dpChromaticNumber
  exact not_isDPColorable_completeGraph_fin_three_two (hdp.mono fun _ ↦ by omega)

end Witnesses

end SimpleGraph
