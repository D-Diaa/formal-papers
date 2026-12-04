module

public import TauCeti.Order.Northcott.Basic

/-!
# Finite Sublevel Sets, Counting Functions, and Height Isolation for Northcott Maps

For a function `h : α → β` satisfying Mathlib's `Northcott h` property (`{a | h a ≤ b}` is finite
for every `b : β`), this module packages the sublevel sets as finite sets
`PaperLib.Northcott.sublevelFinset` and defines the associated sublevel counting function
`PaperLib.Northcott.countingFunction`, generalizing `TauCeti.normLE` from natural-valued functions
with real cutoffs to arbitrary ordered codomains. It also establishes the discrete height-isolation
principle and its auxiliary-quantity gap corollary.

## Main declarations

* `PaperLib.Northcott.sublevelFinset`: the finite sublevel carrier `{a : α | h a ≤ b}` as a
  `Finset α`.
* `PaperLib.Northcott.sublevelFinset_eq_normLE_natCast` and
  `PaperLib.Northcott.normLE_eq_sublevelFinset_natFloor`: compatibility bridges with
  `TauCeti.normLE`.
* `PaperLib.Northcott.countingFunction`: the cardinality `#(sublevelFinset h b)` of the sublevel
  set at `b`.
* `PaperLib.Northcott.tendsto_countingFunction_atTop`: on an infinite domain, `countingFunction h`
  tends to `Filter.atTop` along `Filter.atTop`.
* `PaperLib.Northcott.exists_gt_forall_le_and_sublevelFinset_eq` and
  `PaperLib.Northcott.exists_gt_forall_le_and_sublevelFinset_eq_of_infinite`: discrete isolation of
  the least `h`-value strictly above `b`, with constancy of `sublevelFinset` and `countingFunction`
  on `[b, h a₀)`.
* `PaperLib.Northcott.exists_gt_imp_lt_of_northcott`: auxiliary-quantity isolation gap above any
  threshold `c₀` in a linear order with no maximum element.
-/

public section

namespace PaperLib.Northcott

/-! ### Finite sublevel sets and counting function under `[LE β]` -/

section LE

variable {α β : Type*} [LE β] (h : α → β) [Northcott h]

/-- The finite sublevel set `{a : α | h a ≤ b}` of a Northcott map `h : α → β` at cutoff `b`,
packaged as a `Finset α`. -/
noncomputable def sublevelFinset (b : β) : Finset α :=
  (_root_.Northcott.finite_le (h := h) b).toFinset

/-- Unfolded characterization of `sublevelFinset` via `Set.Finite.toFinset`. -/
theorem sublevelFinset_def (b : β) :
    sublevelFinset h b = (_root_.Northcott.finite_le (h := h) b).toFinset := by
  rw [sublevelFinset]

/-- An element belongs to `sublevelFinset h b` if and only if its `h`-value is at most `b`. -/
@[simp, grind =]
theorem mem_sublevelFinset {a : α} {b : β} : a ∈ sublevelFinset h b ↔ h a ≤ b :=
  (_root_.Northcott.finite_le (h := h) b).mem_toFinset

/-- Coercing `sublevelFinset h b` to `Set α` recovers the sublevel set `{a : α | h a ≤ b}`. -/
@[simp]
theorem coe_sublevelFinset (b : β) : (sublevelFinset h b : Set α) = {a : α | h a ≤ b} :=
  (_root_.Northcott.finite_le (h := h) b).coe_toFinset

/-- `sublevelFinset h b` is empty if and only if no element satisfies `h a ≤ b`. -/
theorem sublevelFinset_eq_empty_iff_forall_not_le (b : β) :
    sublevelFinset h b = ∅ ↔ ∀ a, ¬ h a ≤ b := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_sublevelFinset]

/-- The finite sublevel set `sublevelFinset h b` is nonempty if and only if some element has
`h`-value at most `b`. -/
theorem sublevelFinset_nonempty_iff (b : β) :
    (sublevelFinset h b).Nonempty ↔ ∃ a, h a ≤ b := by
  simp only [Finset.Nonempty, mem_sublevelFinset]

/-- The sublevel counting function of a Northcott map `h : α → β`, sending `b : β` to the number of
elements `a : α` satisfying `h a ≤ b`. -/
noncomputable def countingFunction (b : β) : ℕ :=
  (sublevelFinset h b).card

/-- Function-level unfolding equation for `countingFunction`. -/
theorem countingFunction_def : countingFunction h = fun b ↦ (sublevelFinset h b).card := by
  ext b
  rw [countingFunction]

/-- Evaluating `countingFunction h` at `b` gives the cardinality of `sublevelFinset h b`. -/
@[simp, grind =]
theorem countingFunction_apply (b : β) : countingFunction h b = (sublevelFinset h b).card := by
  rw [countingFunction]

/-- `countingFunction h b` equals the sum of `1` over `sublevelFinset h b`. -/
theorem countingFunction_eq_sum_ones (b : β) :
    countingFunction h b = ∑ _ ∈ sublevelFinset h b, 1 := by
  rw [countingFunction_apply, Finset.card_eq_sum_ones]

/-- `countingFunction h b` agrees with `Set.ncard` of `{a : α | h a ≤ b}`. -/
theorem countingFunction_eq_ncard (b : β) :
    countingFunction h b = {a : α | h a ≤ b}.ncard :=
  (Set.ncard_eq_toFinset_card {a : α | h a ≤ b} (_root_.Northcott.finite_le (h := h) b)).symm

/-- `countingFunction h b` agrees with `Nat.card` of the sublevel subtype `{a : α // h a ≤ b}`. -/
theorem countingFunction_eq_natCard (b : β) :
    countingFunction h b = Nat.card {a : α // h a ≤ b} := by
  rw [countingFunction_eq_ncard, ← Nat.card_coe_set_eq, Set.coe_ofPred]

/-- `countingFunction h b` vanishes if and only if no element satisfies `h a ≤ b`. -/
theorem countingFunction_eq_zero_iff_forall_not_le {b : β} :
    countingFunction h b = 0 ↔ ∀ a, ¬ h a ≤ b := by
  rw [countingFunction_apply, Finset.card_eq_zero, sublevelFinset_eq_empty_iff_forall_not_le]

/-- `countingFunction h b` is positive if and only if some element has `h`-value at most `b`. -/
theorem countingFunction_pos_iff {b : β} :
    0 < countingFunction h b ↔ ∃ a, h a ≤ b := by
  rw [countingFunction_apply, Finset.card_pos, sublevelFinset_nonempty_iff]

/-- Precomposing a Northcott map `h : α → β` with an equivalence `e : γ ≃ α` preserves the sublevel
counting function at every cutoff `b`. -/
theorem countingFunction_comp_equiv {γ : Type*} (e : γ ≃ α) [Northcott (h ∘ e)] (b : β) :
    countingFunction (h ∘ e) b = countingFunction h b := by
  rw [countingFunction_apply, countingFunction_apply]
  refine Finset.card_bij (fun c _ ↦ e c) (fun c hc ↦ ?_) (fun _ _ _ _ hce ↦ e.injective hce)
    (fun a ha ↦ ⟨e.symm a, ?_, e.apply_symm_apply a⟩)
  · exact (mem_sublevelFinset h).mpr ((mem_sublevelFinset (h ∘ e)).mp hc)
  · rw [mem_sublevelFinset, Function.comp_apply, e.apply_symm_apply]
    exact (mem_sublevelFinset h).mp ha

end LE

/-! ### Monotonicity, exhaustion, and growth under `[Preorder β]` -/

section Preorder

variable {α β : Type*} [Preorder β] (h : α → β) [Northcott h]

/-- Enlarging the cutoff in a preordered codomain enlarges `sublevelFinset h`. -/
theorem sublevelFinset_mono : Monotone (sublevelFinset h) :=
  fun _ _ hb _ ha ↦ (mem_sublevelFinset h).mpr (((mem_sublevelFinset h).mp ha).trans hb)

/-- The sublevel sets `sublevelFinset h b` cover the entire domain as `b` ranges over a preordered
codomain `β`. -/
theorem iUnion_sublevelFinset : (⋃ b : β, (sublevelFinset h b : Set α)) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun a ↦ Set.mem_iUnion.mpr ⟨h a, (mem_sublevelFinset h).mpr le_rfl⟩

/-- Along `Filter.atTop` on a preordered codomain `β`, `sublevelFinset h` tends to `Filter.atTop`
on `Finset α` (which is proper whenever `β` is nonempty and upward-directed, for instance under
`[SemilatticeSup β] [Nonempty β]`). -/
theorem tendsto_sublevelFinset_atTop :
    Filter.Tendsto (sublevelFinset h) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_finset_of_monotone (sublevelFinset_mono h) fun a ↦
    ⟨h a, (mem_sublevelFinset h).mpr le_rfl⟩

/-- The sublevel counting function of a Northcott map into a preordered codomain is monotone. -/
theorem countingFunction_mono : Monotone (countingFunction h) :=
  fun _ _ hb ↦ Finset.card_le_card (sublevelFinset_mono h hb)

/-- On an infinite domain `α`, the sublevel counting function `countingFunction h` tends to
`Filter.atTop` along `Filter.atTop` on `β`. -/
theorem tendsto_countingFunction_atTop [Infinite α] :
    Filter.Tendsto (countingFunction h) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun n ↦ ?_
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α n
  filter_upwards [(tendsto_sublevelFinset_atTop h).eventually (Filter.eventually_ge_atTop s)]
    with b hb
  rw [countingFunction_apply, ← hs]
  exact Finset.card_le_card hb

end Preorder

/-! ### Empty-sublevel criteria and height isolation under `[LinearOrder β]` -/

section LinearOrder

variable {α β : Type*} [LinearOrder β] (h : α → β) [Northcott h]

/-- For a linearly ordered codomain `β`, `sublevelFinset h b` is empty if and only if every element
has `h`-value strictly greater than `b`. -/
theorem sublevelFinset_eq_empty_iff (b : β) :
    sublevelFinset h b = ∅ ↔ ∀ a, b < h a := by
  simp only [sublevelFinset_eq_empty_iff_forall_not_le, not_le]

/-- For a linearly ordered codomain `β`, `countingFunction h b` vanishes if and only if every
element has `h`-value strictly greater than `b`. -/
theorem countingFunction_eq_zero_iff {b : β} :
    countingFunction h b = 0 ↔ ∀ a, b < h a := by
  rw [countingFunction_apply, Finset.card_eq_zero, sublevelFinset_eq_empty_iff]

/-- **Northcott discrete height-isolation gap.** Whenever `{a : α | b < h a}` is nonempty, there
exists `a₀ : α` attaining the minimum of `h` on `{a | b < h a}`; consequently no `h`-values lie in
the open interval `(b, h a₀)`, and both `sublevelFinset h` and `countingFunction h` are constant on
`[b, h a₀)`. -/
theorem exists_gt_forall_le_and_sublevelFinset_eq {b : β} (hne : {a : α | b < h a}.Nonempty) :
    ∃ a₀ : α, b < h a₀ ∧ (∀ a, b < h a → h a₀ ≤ h a) ∧
      ∀ c, b ≤ c → c < h a₀ →
        sublevelFinset h c = sublevelFinset h b ∧
          countingFunction h c = countingFunction h b := by
  obtain ⟨a₀, ha₀, hmin⟩ := _root_.Northcott.exists_min_image h {a : α | b < h a} hne
  refine ⟨a₀, ha₀, fun a ha ↦ hmin a ha, fun c hbc hca₀ ↦ ?_⟩
  have hsub : sublevelFinset h c = sublevelFinset h b := by
    ext a
    rw [mem_sublevelFinset, mem_sublevelFinset]
    exact ⟨fun hac ↦ le_of_not_gt fun hba ↦ (hac.trans_lt hca₀).not_ge (hmin a hba),
      fun hab ↦ hab.trans hbc⟩
  exact ⟨hsub, by rw [countingFunction_apply, countingFunction_apply, hsub]⟩

/-- On an infinite domain `α`, `{a : α | b < h a}` is automatically nonempty at every cutoff `b`,
yielding a least `h`-value strictly above `b` and constancy of `sublevelFinset h` and
`countingFunction h` on `[b, h a₀)`. -/
theorem exists_gt_forall_le_and_sublevelFinset_eq_of_infinite [Infinite α] (b : β) :
    ∃ a₀ : α, b < h a₀ ∧ (∀ a, b < h a → h a₀ ≤ h a) ∧
      ∀ c, b ≤ c → c < h a₀ →
        sublevelFinset h c = sublevelFinset h b ∧
          countingFunction h c = countingFunction h b := by
  have hne : {a : α | b < h a}.Nonempty := by
    obtain ⟨a, -, hba⟩ := (Set.infinite_univ.sdiff (_root_.Northcott.finite_le (h := h) b)).nonempty
    exact ⟨a, lt_of_not_ge hba⟩
  exact exists_gt_forall_le_and_sublevelFinset_eq h hne

/-- **Auxiliary-quantity Northcott isolation gap.** Let `h : α → β` be Northcott into a linear
order `β`, and let `d : α → γ` map into a linear order `γ` with no maximum element. For every
threshold `c₀ : γ` and height bound `B : β`, there exists `δ > c₀` such that every `a : α` with
`c₀ < d a < δ` satisfies `B < h a`. -/
theorem exists_gt_imp_lt_of_northcott {γ : Type*} [LinearOrder γ] [NoMaxOrder γ]
    (d : α → γ) (c₀ : γ) (B : β) :
    ∃ δ > c₀, ∀ a : α, c₀ < d a → d a < δ → B < h a := by
  let S : Finset γ := ((sublevelFinset h B).filter (fun a ↦ c₀ < d a)).image d
  rcases S.eq_empty_or_nonempty with hS | hS
  · obtain ⟨δ, hδ⟩ := exists_gt c₀
    refine ⟨δ, hδ, fun a hca _ ↦ lt_of_not_ge fun hBa ↦ ?_⟩
    have hd : d a ∈ S :=
      Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨(mem_sublevelFinset h).mpr hBa, hca⟩)
    rw [hS] at hd
    exact Finset.notMem_empty (d a) hd
  · refine ⟨S.min' hS, (Finset.lt_min'_iff S hS).mpr fun y hy ↦ ?_,
      fun a hca hda ↦ lt_of_not_ge fun hBa ↦ hda.not_ge ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp ha).2
    · exact S.min'_le (d a)
        (Finset.mem_image_of_mem d (Finset.mem_filter.mpr ⟨(mem_sublevelFinset h).mpr hBa, hca⟩))

end LinearOrder

/-! ### Compatibility with `TauCeti.normLE` and strict monotonicity example -/

section NormLEBridge

variable {α : Type*} (N : α → ℕ) [Northcott N]

/-- At a natural cutoff `n : ℕ`, `sublevelFinset N n` coincides with `TauCeti.normLE N (n : ℝ)`. -/
theorem sublevelFinset_eq_normLE_natCast (n : ℕ) :
    sublevelFinset N n = TauCeti.normLE N (n : ℝ) := by
  ext a
  rw [mem_sublevelFinset, TauCeti.mem_normLE_natCast]

/-- For a nonnegative real cutoff `x`, `TauCeti.normLE N x` coincides with `sublevelFinset N ⌊x⌋₊`.
The hypothesis `0 ≤ x` guards against `Nat.floor` clamping negative reals to `0`. -/
theorem normLE_eq_sublevelFinset_natFloor {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.normLE N x = sublevelFinset N ⌊x⌋₊ := by
  rw [TauCeti.normLE_eq_normLE_natFloor N hx, sublevelFinset_eq_normLE_natCast]

end NormLEBridge

/-- On `ℕ`, the identity function is Northcott and its sublevel counting function `n ↦ n + 1` is
strictly monotone. -/
theorem exists_countingFunction_strictMono :
    ∃ (f : ℕ → ℕ) (hf : Northcott f), StrictMono (@countingFunction ℕ ℕ _ f hf) := by
  let hf : Northcott (id : ℕ → ℕ) := ⟨Set.finite_le_nat⟩
  refine ⟨id, hf, ?_⟩
  have hcard (n : ℕ) : @countingFunction ℕ ℕ _ id hf n = n + 1 := by
    have hsub : @sublevelFinset ℕ ℕ _ id hf n = Finset.range (n + 1) := by
      ext k
      rw [@mem_sublevelFinset ℕ ℕ _ id hf, Finset.mem_range]
      exact Nat.lt_succ_iff.symm
    rw [@countingFunction_apply ℕ ℕ _ id hf, hsub, Finset.card_range]
  intro m n hmn
  rw [hcard m, hcard n]
  exact Nat.add_lt_add_right hmn 1

end PaperLib.Northcott

end
