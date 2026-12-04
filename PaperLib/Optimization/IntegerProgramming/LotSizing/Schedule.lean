module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Finite-Horizon Discrete Lot-Sizing Replenishment Schedules

Foundational representations, equivalences, block-sum bridges, reverse-lexicographic enumeration,
and three-period neighborhood flips for finite-horizon discrete lot-sizing replenishment schedules
over `N` periods (`Fin N`), grounded in `Composition N` from
`Mathlib.Combinatorics.Enumerative.Composition`.

## Main definitions

- **Schedule predicates**: `PaperLib.Optimization.LotSizing.IsBinSchedule` and
  `PaperLib.Optimization.LotSizing.IsRunSchedule`, with constructive `DecidablePred` instances.
- **Canonical maps and equivalences**: `PaperLib.Optimization.LotSizing.binScheduleOfComp`,
  `PaperLib.Optimization.LotSizing.compOfBinSchedule`,
  `PaperLib.Optimization.LotSizing.compositionEquivBinSchedule`,
  `PaperLib.Optimization.LotSizing.runScheduleOfBin`,
  `PaperLib.Optimization.LotSizing.binOfRunSchedule`,
  `PaperLib.Optimization.LotSizing.binScheduleEquivRunSchedule`,
  `PaperLib.Optimization.LotSizing.runScheduleOfComp`, and
  `PaperLib.Optimization.LotSizing.compositionEquivRunSchedule`.
- **Order-period, enumeration, and neighborhood constructions**:
  `PaperLib.Optimization.LotSizing.blockFinset`,
  `PaperLib.Optimization.LotSizing.orderPeriodFinset`,
  `PaperLib.Optimization.LotSizing.binTailNat`,
  `PaperLib.Optimization.LotSizing.revLexEquiv`, and
  `PaperLib.Optimization.LotSizing.flipConsecThree`.

## Main results

- **Exact enumeration**: `PaperLib.Optimization.LotSizing.card_binSchedule` and
  `PaperLib.Optimization.LotSizing.card_runSchedule`.
- **Order-period and block-sum bridges**:
  `PaperLib.Optimization.LotSizing.card_orderPeriodFinset_runScheduleOfComp`,
  `PaperLib.Optimization.LotSizing.runScheduleOfComp_sizeUpTo`,
  `PaperLib.Optimization.LotSizing.runScheduleOfComp_eq_zero_of_interior`,
  `PaperLib.Optimization.LotSizing.sum_orderPeriod_runScheduleOfComp`, and
  `PaperLib.Optimization.LotSizing.sum_double_blockFinset_runScheduleOfComp`.
- **Reverse-lexicographic characterization and endpoints**:
  `PaperLib.Optimization.LotSizing.binScheduleOfComp_revLexEquiv_symm`,
  `PaperLib.Optimization.LotSizing.binScheduleOfComp_revLexEquiv_symm_eq_true_iff`,
  `PaperLib.Optimization.LotSizing.binTailNat_binScheduleOfComp_revLexEquiv_symm`,
  `PaperLib.Optimization.LotSizing.revLexEquiv_symm_zero`,
  `PaperLib.Optimization.LotSizing.revLexEquiv_symm_last`, and `2 ≤ N` endpoint formulas for rows
  `1` and `2 ^ (N - 1) - 2`.
- **Consecutive three-period flip**:
  `PaperLib.Optimization.LotSizing.isBinSchedule_flipConsecThree`,
  `PaperLib.Optimization.LotSizing.flipConsecThree_involutive`, and
  `PaperLib.Optimization.LotSizing.flipConsecThree_ne_self`.

## References

- Y. Pochet and L. A. Wolsey, *Production Planning by Mixed Integer Programming*, Springer, 2006,
  `doi:10.1007/0-387-33477-7`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
- W. L. Maxwell, "The scheduling of economic lot sizes," *Naval Research Logistics Quarterly*,
  1964, `doi:10.1002/nav.3800110202`.
-/

public section

namespace PaperLib.Optimization.LotSizing

/-! ### Binary and run-length schedule predicates -/

section Predicates

/-- A Boolean setup vector `b : Fin N → Bool` is a valid binary lot-sizing schedule if whenever
`0 < N`, an order is placed in period `0`. -/
@[expose] def IsBinSchedule {N : ℕ} (b : Fin N → Bool) : Prop :=
  ∀ h : 0 < N, b ⟨0, h⟩ = true

/-- Definitional unfolding of `IsBinSchedule`. -/
theorem isBinSchedule_def {N : ℕ} (b : Fin N → Bool) :
    IsBinSchedule b ↔ ∀ h : 0 < N, b ⟨0, h⟩ = true :=
  Iff.rfl

/-- Implicit-argument characterization of `IsBinSchedule`. -/
theorem isBinSchedule_iff {N : ℕ} {b : Fin N → Bool} :
    IsBinSchedule b ↔ ∀ h : 0 < N, b ⟨0, h⟩ = true :=
  Iff.rfl

/-- Constructive decidability of `IsBinSchedule`. -/
instance instDecidablePredIsBinSchedule {N : ℕ} : DecidablePred (IsBinSchedule (N := N)) :=
  fun b ↦
    if h : 0 < N then
      decidable_of_iff (b ⟨0, h⟩ = true) ⟨fun hb _ ↦ hb, fun hb ↦ hb h⟩
    else isTrue fun h0 ↦ absurd h0 h

/-- Every `Fin 0 → Bool` vector is vacuously a valid binary schedule. -/
theorem isBinSchedule_zero (b : Fin 0 → Bool) : IsBinSchedule b :=
  fun h ↦ absurd h (Nat.not_lt_zero 0)

/-- The constant-`true` Boolean vector is a valid binary schedule for every horizon `N`. -/
theorem isBinSchedule_const_true (N : ℕ) : IsBinSchedule (fun _ : Fin N ↦ true) :=
  fun _ ↦ rfl

/-- Over a positive horizon `0 < N`, `IsBinSchedule b` reduces to `b ⟨0, hN⟩ = true`. -/
theorem isBinSchedule_iff_of_pos {N : ℕ} (hN : 0 < N) {b : Fin N → Bool} :
    IsBinSchedule b ↔ b ⟨0, hN⟩ = true :=
  ⟨fun hb ↦ hb hN, fun hb _ ↦ hb⟩

/-- Extracting period `0` of a valid binary schedule over a positive horizon. -/
theorem IsBinSchedule.head_eq_true {N : ℕ} {b : Fin N → Bool} (hb : IsBinSchedule b) (hN : 0 < N) :
    b ⟨0, hN⟩ = true :=
  hb hN

/-- A run-length vector `f : Fin N → ℕ` is a valid lot-sizing run schedule if period `0` starts
a positive run (for `0 < N`), each positive run stays within `N`, interior periods have value `0`,
and any period immediately after a run before `N` starts a positive run. -/
@[expose] def IsRunSchedule {N : ℕ} (f : Fin N → ℕ) : Prop :=
  (∀ h : 0 < N, 0 < f ⟨0, h⟩) ∧
    (∀ i : Fin N, f i = 0 ∨ (0 < f i ∧ i.1 + f i ≤ N)) ∧
    (∀ i l : Fin N, 0 < f i → i.1 < l.1 → l.1 < i.1 + f i → f l = 0) ∧
    (∀ i : Fin N, 0 < f i → ∀ h : i.1 + f i < N, 0 < f ⟨i.1 + f i, h⟩)

/-- Definitional unfolding of `IsRunSchedule`. -/
theorem isRunSchedule_def {N : ℕ} (f : Fin N → ℕ) :
    IsRunSchedule f ↔
      (∀ h : 0 < N, 0 < f ⟨0, h⟩) ∧
        (∀ i : Fin N, f i = 0 ∨ (0 < f i ∧ i.1 + f i ≤ N)) ∧
        (∀ i l : Fin N, 0 < f i → i.1 < l.1 → l.1 < i.1 + f i → f l = 0) ∧
        (∀ i : Fin N, 0 < f i → ∀ h : i.1 + f i < N, 0 < f ⟨i.1 + f i, h⟩) :=
  Iff.rfl

/-- Implicit-argument characterization of `IsRunSchedule`. -/
theorem isRunSchedule_iff {N : ℕ} {f : Fin N → ℕ} :
    IsRunSchedule f ↔
      (∀ h : 0 < N, 0 < f ⟨0, h⟩) ∧
        (∀ i : Fin N, f i = 0 ∨ (0 < f i ∧ i.1 + f i ≤ N)) ∧
        (∀ i l : Fin N, 0 < f i → i.1 < l.1 → l.1 < i.1 + f i → f l = 0) ∧
        (∀ i : Fin N, 0 < f i → ∀ h : i.1 + f i < N, 0 < f ⟨i.1 + f i, h⟩) :=
  Iff.rfl

private instance instDecidablePosHead {N : ℕ} (f : Fin N → ℕ) :
    Decidable (∀ h : 0 < N, 0 < f ⟨0, h⟩) :=
  if h : 0 < N then decidable_of_iff (0 < f ⟨0, h⟩) ⟨fun hf _ ↦ hf, fun hf ↦ hf h⟩
  else isTrue fun h0 ↦ absurd h0 h

private instance instDecidableNextPos {N : ℕ} (f : Fin N → ℕ) (i : Fin N) :
    Decidable (0 < f i → ∀ h : i.1 + f i < N, 0 < f ⟨i.1 + f i, h⟩) :=
  if h : i.1 + f i < N then
    decidable_of_iff (0 < f i → 0 < f ⟨i.1 + f i, h⟩) ⟨fun hf hi _ ↦ hf hi, fun hf hi ↦ hf hi h⟩
  else isTrue fun _ h' ↦ absurd h' h

/-- Constructive decidability of `IsRunSchedule`. -/
instance instDecidablePredIsRunSchedule {N : ℕ} : DecidablePred (IsRunSchedule (N := N)) :=
  fun f ↦
    decidable_of_iff
      ((∀ h : 0 < N, 0 < f ⟨0, h⟩) ∧
        (∀ i : Fin N, f i = 0 ∨ (0 < f i ∧ i.1 + f i ≤ N)) ∧
        (∀ i l : Fin N, 0 < f i → i.1 < l.1 → l.1 < i.1 + f i → f l = 0) ∧
        (∀ i : Fin N, 0 < f i → ∀ h : i.1 + f i < N, 0 < f ⟨i.1 + f i, h⟩))
      Iff.rfl

/-- Every `Fin 0 → ℕ` vector is vacuously a valid run schedule. -/
theorem isRunSchedule_zero (f : Fin 0 → ℕ) : IsRunSchedule f :=
  ⟨fun h ↦ absurd h (Nat.not_lt_zero 0), fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- In a valid run schedule over a positive horizon, period `0` starts a positive run. -/
theorem IsRunSchedule.head_pos {N : ℕ} {f : Fin N → ℕ} (hf : IsRunSchedule f) (hN : 0 < N) :
    0 < f ⟨0, hN⟩ :=
  hf.1 hN

/-- Every positive run in a valid run schedule stays within the horizon `N`. -/
theorem IsRunSchedule.add_le {N : ℕ} {f : Fin N → ℕ} (hf : IsRunSchedule f) {i : Fin N}
    (hi : 0 < f i) : i.1 + f i ≤ N := by
  rcases hf.2.1 i with h0 | ⟨_, hle⟩ <;> [omega; exact hle]

/-- Every interior period strictly inside a positive run has run length `0`. -/
theorem IsRunSchedule.eq_zero_of_lt {N : ℕ} {f : Fin N → ℕ} (hf : IsRunSchedule f) {i l : Fin N}
    (hi : 0 < f i) (hil : i.1 < l.1) (hli : l.1 < i.1 + f i) : f l = 0 :=
  hf.2.2.1 i l hi hil hli

/-- The period immediately following a positive run inside the horizon starts a positive run. -/
theorem IsRunSchedule.next_pos {N : ℕ} {f : Fin N → ℕ} (hf : IsRunSchedule f) {i : Fin N}
    (hi : 0 < f i) (h : i.1 + f i < N) : 0 < f ⟨i.1 + f i, h⟩ :=
  hf.2.2.2 i hi h

/-- Characterization of `IsRunSchedule` stating the horizon bound as `0 < f i → i.1 + f i ≤ N`. -/
theorem isRunSchedule_iff_pos_imp {N : ℕ} {f : Fin N → ℕ} :
    IsRunSchedule f ↔
      (∀ h : 0 < N, 0 < f ⟨0, h⟩) ∧
        (∀ i : Fin N, 0 < f i → i.1 + f i ≤ N) ∧
        (∀ i l : Fin N, 0 < f i → i.1 < l.1 → l.1 < i.1 + f i → f l = 0) ∧
        (∀ i : Fin N, 0 < f i → ∀ h : i.1 + f i < N, 0 < f ⟨i.1 + f i, h⟩) := by
  refine ⟨fun hf ↦ ⟨hf.1, fun _ hi ↦ hf.add_le hi, hf.2.2.1, hf.2.2.2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun i ↦ ?_, h3, h4⟩⟩
  rcases Nat.eq_zero_or_pos (f i) with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr ⟨hpos, h2 i hpos⟩

end Predicates

/-! ### Canonical maps and bundled equivalences -/

section Equivalences

private theorem sizeUpTo_lt_sizeUpTo_iff {N : ℕ} (c : Composition N) {a b : ℕ}
    (ha : a ≤ c.length) (hb : b ≤ c.length) :
    c.sizeUpTo a < c.sizeUpTo b ↔ a < b := by
  have h := c.boundary.strictMono.lt_iff_lt
    (a := (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (c.length + 1)))
    (b := (⟨b, Nat.lt_succ_of_le hb⟩ : Fin (c.length + 1)))
  simpa [Composition.boundary, Fin.lt_def] using h

private theorem sizeUpTo_le_sizeUpTo_iff {N : ℕ} (c : Composition N) {a b : ℕ}
    (ha : a ≤ c.length) (hb : b ≤ c.length) :
    c.sizeUpTo a ≤ c.sizeUpTo b ↔ a ≤ b := by
  have h := c.boundary.le_iff_le
    (a := (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (c.length + 1)))
    (b := (⟨b, Nat.lt_succ_of_le hb⟩ : Fin (c.length + 1)))
  simpa [Composition.boundary, Fin.le_def] using h

private theorem mem_boundaries_iff_exists_sizeUpTo {N : ℕ} (c : Composition N) (x : Fin (N + 1)) :
    x ∈ c.boundaries ↔ ∃ r : Fin (c.length + 1), c.sizeUpTo r = x.1 := by
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Fin.ext_iff]
  rfl

private theorem boundaries_eq_of_comp_eq {N : ℕ} {c₁ c₂ : Composition N}
    (h : c₁.boundaries = c₂.boundaries) : c₁ = c₂ :=
  (compositionEquiv N).injective (CompositionAsSet.ext h)

private theorem boundaries_ones_eq (N : ℕ) : (Composition.ones N).boundaries = Finset.univ := by
  ext ⟨k, hk⟩
  rw [mem_boundaries_iff_exists_sizeUpTo]
  simp only [Composition.ones_sizeUpTo, Finset.mem_univ, iff_true]
  exact ⟨⟨k, by simpa using hk⟩, Nat.min_eq_left (Nat.le_of_lt_succ hk)⟩

private theorem boundaries_single_eq {N : ℕ} (hN : 0 < N) :
    (Composition.single N hN).boundaries = {0, Fin.last N} := by
  ext x
  rw [mem_boundaries_iff_exists_sizeUpTo]
  have hlen : (Composition.single N hN).sizeUpTo 1 = N := by
    simpa using (Composition.single N hN).sizeUpTo_length
  simp only [Composition.single_length, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_zero, Fin.val_last]
  constructor
  · rintro ⟨⟨r, hr⟩, hrx⟩
    rcases r with _ | _ | r <;> [exact Or.inl (by simpa using hrx.symm);
      exact Or.inr (by dsimp at hrx; omega); omega]
  · rintro (hx | hx)
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨⟨1, by omega⟩, by dsimp; omega⟩

/-- Binary setup schedule associated with a composition `c : Composition N`, placing an order at
period `i` iff `i.castSucc` is a block boundary of `c`. -/
@[expose] def binScheduleOfComp {N : ℕ} (c : Composition N) : Fin N → Bool :=
  fun i ↦ decide (i.castSucc ∈ c.boundaries)

/-- Definitional unfolding of `binScheduleOfComp`. -/
theorem binScheduleOfComp_def {N : ℕ} (c : Composition N) :
    binScheduleOfComp c = fun i ↦ decide (i.castSucc ∈ c.boundaries) :=
  rfl

theorem binScheduleOfComp_apply {N : ℕ} (c : Composition N) (i : Fin N) :
    binScheduleOfComp c i = decide (i.castSucc ∈ c.boundaries) :=
  rfl

theorem binScheduleOfComp_eq_true_iff {N : ℕ} {c : Composition N} {i : Fin N} :
    binScheduleOfComp c i = true ↔ i.castSucc ∈ c.boundaries := by
  simp [binScheduleOfComp_apply]

/-- The binary schedule induced by any composition `c : Composition N` satisfies `IsBinSchedule`. -/
theorem isBinSchedule_binScheduleOfComp {N : ℕ} (c : Composition N) :
    IsBinSchedule (binScheduleOfComp c) := by
  intro _
  rw [binScheduleOfComp_apply, decide_eq_true_eq]
  exact c.toCompositionAsSet.zero_mem

/-- The binary schedule of `Composition.ones N` is identically `true`. -/
theorem binScheduleOfComp_ones (N : ℕ) :
    binScheduleOfComp (Composition.ones N) = fun _ ↦ true := by
  funext i
  simp [binScheduleOfComp_apply, boundaries_ones_eq]

/-- The binary schedule of `Composition.single N hN` is `true` only at period `0`. -/
theorem binScheduleOfComp_single {N : ℕ} (hN : 0 < N) :
    binScheduleOfComp (Composition.single N hN) = fun i ↦ decide (i.1 = 0) := by
  funext i
  rw [binScheduleOfComp_apply, boundaries_single_eq hN]
  have hne : i.castSucc ≠ Fin.last N := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  simp [Fin.ext_iff, hne]

/-- Construct the `Composition N` corresponding to a valid binary setup schedule `b`. -/
@[expose] def compOfBinSchedule {N : ℕ} (b : Fin N → Bool) (hb : IsBinSchedule b) :
    Composition N :=
  CompositionAsSet.toComposition
    { boundaries := Finset.univ.filter fun x : Fin (N + 1) ↦
        (if h : x.1 < N then b ⟨x.1, h⟩ else true) = true
      zero_mem := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]
        by_cases h : 0 < N
        · simp [h, hb h]
        · simp [h]
      getLast_mem := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, lt_self_iff_false,
          dite_false] }

@[simp]
theorem mem_boundaries_compOfBinSchedule {N : ℕ} (b : Fin N → Bool) (hb : IsBinSchedule b)
    (x : Fin (N + 1)) :
    x ∈ (compOfBinSchedule b hb).boundaries ↔
      (if h : x.1 < N then b ⟨x.1, h⟩ else true) = true := by
  simp [compOfBinSchedule]

@[simp]
theorem binScheduleOfComp_compOfBinSchedule {N : ℕ} (b : Fin N → Bool) (hb : IsBinSchedule b) :
    binScheduleOfComp (compOfBinSchedule b hb) = b := by
  funext i
  cases hbi : b i <;> simp [binScheduleOfComp_apply, i.isLt, hbi]

@[simp]
theorem compOfBinSchedule_binScheduleOfComp {N : ℕ} (c : Composition N) :
    compOfBinSchedule (binScheduleOfComp c) (isBinSchedule_binScheduleOfComp c) = c := by
  refine boundaries_eq_of_comp_eq ?_
  ext x
  rw [mem_boundaries_compOfBinSchedule]
  by_cases h : x.1 < N
  · simp only [h, dite_true, binScheduleOfComp_eq_true_iff]
    rfl
  · have hx : x = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hx
    simpa [h] using c.toCompositionAsSet.getLast_mem

/-- Equivalence between `Composition N` and valid binary schedules `{ b // IsBinSchedule b }`. -/
@[expose] def compositionEquivBinSchedule (N : ℕ) :
    Composition N ≃ { b : Fin N → Bool // IsBinSchedule b } where
  toFun c := ⟨binScheduleOfComp c, isBinSchedule_binScheduleOfComp c⟩
  invFun b := compOfBinSchedule b.1 b.2
  left_inv := compOfBinSchedule_binScheduleOfComp
  right_inv b := Subtype.ext (binScheduleOfComp_compOfBinSchedule b.1 b.2)

@[simp]
theorem compositionEquivBinSchedule_apply (N : ℕ) (c : Composition N) :
    (compositionEquivBinSchedule N c : Fin N → Bool) = binScheduleOfComp c :=
  rfl

@[simp]
theorem compositionEquivBinSchedule_symm_apply (N : ℕ)
    (b : { b : Fin N → Bool // IsBinSchedule b }) :
    (compositionEquivBinSchedule N).symm b = compOfBinSchedule b.1 b.2 :=
  rfl

/-- Run-length vector induced by a Boolean vector `b : Fin N → Bool`: returns `0` when
`b i = false`, and otherwise the distance to the next `j > i` with `b j = true` (or `N - i.1`
when no later `true` period exists). -/
@[expose] def runScheduleOfBin {N : ℕ} (b : Fin N → Bool) : Fin N → ℕ := fun i ↦
  if b i then
    let later := Finset.univ.filter fun j : Fin N ↦ i.1 < j.1 ∧ b j = true
    if h : later.Nonempty then (later.min' h).1 - i.1 else N - i.1
  else 0

/-- Definitional unfolding of `runScheduleOfBin`. -/
theorem runScheduleOfBin_def {N : ℕ} (b : Fin N → Bool) (i : Fin N) :
    runScheduleOfBin b i =
      if b i then
        let later := Finset.univ.filter fun j : Fin N ↦ i.1 < j.1 ∧ b j = true
        if h : later.Nonempty then (later.min' h).1 - i.1 else N - i.1
      else 0 :=
  rfl

/-- If `b i = false`, then `runScheduleOfBin b i = 0`. -/
theorem runScheduleOfBin_of_false {N : ℕ} {b : Fin N → Bool} {i : Fin N} (hi : b i = false) :
    runScheduleOfBin b i = 0 := by
  simp [runScheduleOfBin_def, hi]

private theorem runScheduleOfBin_pos_spec {N : ℕ} (b : Fin N → Bool) {i : Fin N}
    (hbi : b i = true) :
    0 < runScheduleOfBin b i ∧
      i.1 + runScheduleOfBin b i ≤ N ∧
      (∀ l : Fin N, i.1 < l.1 → l.1 < i.1 + runScheduleOfBin b i → b l = false) ∧
      (∀ h : i.1 + runScheduleOfBin b i < N, b ⟨i.1 + runScheduleOfBin b i, h⟩ = true) := by
  rw [runScheduleOfBin_def, hbi]
  simp only [↓reduceIte]
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have _hlt := (Finset.min' _ hne).isLt
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro l hil hli
      by_contra hbl
      have hl_mem : l ∈ Finset.univ.filter fun j : Fin N ↦ i.1 < j.1 ∧ b j = true := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hil, Bool.eq_true_of_not_eq_false hbl⟩
      have hle :
          ((Finset.univ.filter fun j : Fin N ↦ i.1 < j.1 ∧ b j = true).min' hne).1 ≤ l.1 :=
        Finset.min'_le _ l hl_mem
      omega
    · intro h
      have heq :
          (⟨i.1 + (((Finset.univ.filter fun j : Fin N ↦ i.1 < j.1 ∧ b j = true).min' hne).1 -
              i.1), h⟩ : Fin N) =
            (Finset.univ.filter fun j : Fin N ↦ i.1 < j.1 ∧ b j = true).min' hne := by
        ext; dsimp; omega
      rw [heq]
      exact hmem.2
  · have hiN := i.isLt
    refine ⟨by omega, by omega, ?_, fun h ↦ by omega⟩
    intro l hil _
    by_contra hbl
    exact hne ⟨l, (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hil, Bool.eq_true_of_not_eq_false hbl⟩)⟩

private theorem runScheduleOfBin_eq_of_spec {N : ℕ} (b : Fin N → Bool) {i : Fin N}
    (hbi : b i = true) {k : ℕ} (hk_pos : 0 < k) (hk_le : i.1 + k ≤ N)
    (hint : ∀ l : Fin N, i.1 < l.1 → l.1 < i.1 + k → b l = false)
    (hnext : ∀ h : i.1 + k < N, b ⟨i.1 + k, h⟩ = true) :
    runScheduleOfBin b i = k := by
  have hsp := runScheduleOfBin_pos_spec b hbi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hltN : i.1 + runScheduleOfBin b i < N := by omega
    have hb_true := hsp.2.2.2 hltN
    have hb_false := hint ⟨i.1 + runScheduleOfBin b i, hltN⟩ (by dsimp; omega) (by dsimp; omega)
    rw [hb_true] at hb_false
    cases hb_false
  · have hkN : i.1 + k < N := by omega
    have hb_true := hnext hkN
    have hb_false := hsp.2.2.1 ⟨i.1 + k, hkN⟩ (by dsimp; omega) (by dsimp; omega)
    rw [hb_true] at hb_false
    cases hb_false

/-- `runScheduleOfBin b i` is positive if and only if `b i = true`. -/
theorem runScheduleOfBin_pos_iff {N : ℕ} {b : Fin N → Bool} {i : Fin N} :
    0 < runScheduleOfBin b i ↔ b i = true := by
  cases hbi : b i
  · simp [runScheduleOfBin_of_false hbi]
  · simp [(runScheduleOfBin_pos_spec b hbi).1]

/-- `runScheduleOfBin b i` vanishes if and only if `b i = false`. -/
theorem runScheduleOfBin_eq_zero_iff {N : ℕ} {b : Fin N → Bool} {i : Fin N} :
    runScheduleOfBin b i = 0 ↔ b i = false := by
  cases hbi : b i
  · simp [runScheduleOfBin_of_false hbi]
  · simp [(runScheduleOfBin_pos_spec b hbi).1.ne']

/-- Any valid binary schedule maps under `runScheduleOfBin` to a valid run schedule. -/
theorem isRunSchedule_runScheduleOfBin {N : ℕ} (b : Fin N → Bool) (hb : IsBinSchedule b) :
    IsRunSchedule (runScheduleOfBin b) := by
  refine ⟨fun hN ↦ runScheduleOfBin_pos_iff.mpr (hb hN), fun i ↦ ?_, ?_, ?_⟩
  · cases hbi : b i
    · exact Or.inl (runScheduleOfBin_of_false hbi)
    · have hsp := runScheduleOfBin_pos_spec b hbi
      exact Or.inr ⟨hsp.1, hsp.2.1⟩
  · intro i l hi hil hli
    rw [runScheduleOfBin_eq_zero_iff]
    exact (runScheduleOfBin_pos_spec b (runScheduleOfBin_pos_iff.mp hi)).2.2.1 l hil hli
  · intro i hi h
    rw [runScheduleOfBin_pos_iff]
    exact (runScheduleOfBin_pos_spec b (runScheduleOfBin_pos_iff.mp hi)).2.2.2 h

/-- Binary setup schedule associated with a run-length vector `f : Fin N → ℕ`: period `i` has an
order iff `0 < f i`. -/
@[expose] def binOfRunSchedule {N : ℕ} (f : Fin N → ℕ) : Fin N → Bool :=
  fun i ↦ decide (0 < f i)

/-- Definitional unfolding of `binOfRunSchedule`. -/
theorem binOfRunSchedule_def {N : ℕ} (f : Fin N → ℕ) :
    binOfRunSchedule f = fun i ↦ decide (0 < f i) :=
  rfl

theorem binOfRunSchedule_apply {N : ℕ} (f : Fin N → ℕ) (i : Fin N) :
    binOfRunSchedule f i = decide (0 < f i) :=
  rfl

/-- Any valid run schedule maps under `binOfRunSchedule` to a valid binary schedule. -/
theorem isBinSchedule_binOfRunSchedule {N : ℕ} {f : Fin N → ℕ} (hf : IsRunSchedule f) :
    IsBinSchedule (binOfRunSchedule f) := by
  intro hN
  rw [binOfRunSchedule_apply, decide_eq_true_eq]
  exact hf.head_pos hN

@[simp]
theorem binOfRunSchedule_runScheduleOfBin {N : ℕ} (b : Fin N → Bool) :
    binOfRunSchedule (runScheduleOfBin b) = b := by
  funext i
  cases hbi : b i <;> simp [binOfRunSchedule_apply, runScheduleOfBin_pos_iff, hbi]

/-- Recover a valid run-length schedule `f` from `binOfRunSchedule f`. -/
theorem runScheduleOfBin_binOfRunSchedule {N : ℕ} {f : Fin N → ℕ} (hf : IsRunSchedule f) :
    runScheduleOfBin (binOfRunSchedule f) = f := by
  funext i
  by_cases hi : 0 < f i
  · exact runScheduleOfBin_eq_of_spec (binOfRunSchedule f)
      (by simp [binOfRunSchedule_apply, hi]) hi (hf.add_le hi)
      (fun l hil hli ↦ by simp [binOfRunSchedule_apply, hf.eq_zero_of_lt hi hil hli])
      (fun h ↦ by simp [binOfRunSchedule_apply, hf.next_pos hi h])
  · have hfi0 : f i = 0 := by omega
    rw [runScheduleOfBin_of_false (by simp [binOfRunSchedule_apply, hfi0]), hfi0]

/-- Equivalence between valid binary schedules and valid run schedules. -/
@[expose] def binScheduleEquivRunSchedule (N : ℕ) :
    { b : Fin N → Bool // IsBinSchedule b } ≃ { f : Fin N → ℕ // IsRunSchedule f } where
  toFun b := ⟨runScheduleOfBin b.1, isRunSchedule_runScheduleOfBin b.1 b.2⟩
  invFun f := ⟨binOfRunSchedule f.1, isBinSchedule_binOfRunSchedule f.2⟩
  left_inv b := Subtype.ext (binOfRunSchedule_runScheduleOfBin b.1)
  right_inv f := Subtype.ext (runScheduleOfBin_binOfRunSchedule f.2)

@[simp]
theorem binScheduleEquivRunSchedule_apply (N : ℕ)
    (b : { b : Fin N → Bool // IsBinSchedule b }) :
    (binScheduleEquivRunSchedule N b : Fin N → ℕ) = runScheduleOfBin b.1 :=
  rfl

@[simp]
theorem binScheduleEquivRunSchedule_symm_apply (N : ℕ)
    (f : { f : Fin N → ℕ // IsRunSchedule f }) :
    ((binScheduleEquivRunSchedule N).symm f : Fin N → Bool) = binOfRunSchedule f.1 :=
  rfl

/-- Run-length schedule associated with a composition `c : Composition N`. -/
@[expose] def runScheduleOfComp {N : ℕ} (c : Composition N) : Fin N → ℕ :=
  runScheduleOfBin (binScheduleOfComp c)

/-- Definitional unfolding of `runScheduleOfComp`. -/
theorem runScheduleOfComp_def {N : ℕ} (c : Composition N) :
    runScheduleOfComp c = runScheduleOfBin (binScheduleOfComp c) :=
  rfl

/-- The run schedule induced by any composition `c : Composition N` satisfies `IsRunSchedule`. -/
theorem isRunSchedule_runScheduleOfComp {N : ℕ} (c : Composition N) :
    IsRunSchedule (runScheduleOfComp c) :=
  isRunSchedule_runScheduleOfBin (binScheduleOfComp c) (isBinSchedule_binScheduleOfComp c)

@[simp]
theorem binOfRunSchedule_runScheduleOfComp {N : ℕ} (c : Composition N) :
    binOfRunSchedule (runScheduleOfComp c) = binScheduleOfComp c :=
  binOfRunSchedule_runScheduleOfBin (binScheduleOfComp c)

/-- Equivalence between `Composition N` and valid run schedules `{ f // IsRunSchedule f }`. -/
@[expose] def compositionEquivRunSchedule (N : ℕ) :
    Composition N ≃ { f : Fin N → ℕ // IsRunSchedule f } :=
  (compositionEquivBinSchedule N).trans (binScheduleEquivRunSchedule N)

@[simp]
theorem compositionEquivRunSchedule_apply (N : ℕ) (c : Composition N) :
    (compositionEquivRunSchedule N c : Fin N → ℕ) = runScheduleOfComp c :=
  rfl

@[simp]
theorem compositionEquivRunSchedule_symm_apply (N : ℕ)
    (f : { f : Fin N → ℕ // IsRunSchedule f }) :
    (compositionEquivRunSchedule N).symm f =
      compOfBinSchedule (binOfRunSchedule f.1) (isBinSchedule_binOfRunSchedule f.2) :=
  rfl

/-- `Fintype` instance on valid run schedules `{ f : Fin N → ℕ // IsRunSchedule f }`, transported
from `Composition N` via `compositionEquivRunSchedule`. -/
instance instFintypeRunSchedule (N : ℕ) : Fintype { f : Fin N → ℕ // IsRunSchedule f } :=
  Fintype.ofEquiv (Composition N) (compositionEquivRunSchedule N)

/-- Exact count of valid binary schedules on horizon `N`: `2 ^ (N - 1)`. -/
theorem card_binSchedule (N : ℕ) :
    Fintype.card { b : Fin N → Bool // IsBinSchedule b } = 2 ^ (N - 1) := by
  rw [← composition_card N]
  exact Fintype.card_congr (compositionEquivBinSchedule N).symm

/-- Exact count of valid run schedules on horizon `N`: `2 ^ (N - 1)`. -/
theorem card_runSchedule (N : ℕ) :
    Fintype.card { f : Fin N → ℕ // IsRunSchedule f } = 2 ^ (N - 1) := by
  rw [← composition_card N]
  exact Fintype.card_congr (compositionEquivRunSchedule N).symm

/-- The run schedule of `Composition.ones N` is identically `1`. -/
@[simp]
theorem runScheduleOfComp_ones (N : ℕ) :
    runScheduleOfComp (Composition.ones N) = fun _ ↦ 1 := by
  have h : IsRunSchedule (fun _ : Fin N ↦ 1) := by
    refine ⟨fun _ ↦ Nat.zero_lt_one, fun i ↦ Or.inr ⟨Nat.zero_lt_one, i.isLt⟩, ?_, ?_⟩
    · intro i l _ hil hli; dsimp at hli; omega
    · intro _ _ _; exact Nat.zero_lt_one
  have heq : binOfRunSchedule (fun _ : Fin N ↦ 1) = binScheduleOfComp (Composition.ones N) := by
    rw [binScheduleOfComp_ones]; funext i; simp [binOfRunSchedule_apply]
  rw [runScheduleOfComp_def, ← heq, runScheduleOfBin_binOfRunSchedule h]

/-- The run schedule of `Composition.single N hN` places a single block of length `N` at period `0`.
-/
@[simp]
theorem runScheduleOfComp_single {N : ℕ} (hN : 0 < N) :
    runScheduleOfComp (Composition.single N hN) = fun i ↦ if i.1 = 0 then N else 0 := by
  let f : Fin N → ℕ := fun i ↦ if i.1 = 0 then N else 0
  have hf : IsRunSchedule f := by
    refine ⟨fun _ ↦ by simp [f, hN], fun i ↦ ?_, ?_, ?_⟩
    · by_cases hi : i.1 = 0 <;> simp [f, hi, hN]
    · intro i l hi hil _
      by_cases hi0 : i.1 = 0
      · simp [f, show l.1 ≠ 0 by omega]
      · simp [f, hi0] at hi
    · intro i hi h
      by_cases hi0 : i.1 = 0 <;> simp [f, hi0] at hi h
  have heq : binOfRunSchedule f = binScheduleOfComp (Composition.single N hN) := by
    rw [binScheduleOfComp_single hN]
    funext i
    by_cases hi : i.1 = 0 <;> simp [binOfRunSchedule_apply, f, hi, hN]
  rw [runScheduleOfComp_def, ← heq, runScheduleOfBin_binOfRunSchedule hf]

end Equivalences

/-! ### Order-period and block-sum bridges -/

section Bridges

/-- Half-open discrete period block `{ l : Fin N | i ≤ l.1 ∧ l.1 < j }` as a `Finset (Fin N)`. -/
@[expose] def blockFinset (N i j : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun l : Fin N ↦ i ≤ l.1 ∧ l.1 < j

/-- Definitional unfolding of `blockFinset`. -/
theorem blockFinset_def (N i j : ℕ) :
    blockFinset N i j = Finset.univ.filter fun l : Fin N ↦ i ≤ l.1 ∧ l.1 < j :=
  rfl

@[simp, grind =]
theorem mem_blockFinset {N i j : ℕ} {l : Fin N} :
    l ∈ blockFinset N i j ↔ i ≤ l.1 ∧ l.1 < j := by
  simp [blockFinset]

/-- `blockFinset N i j` is empty whenever `j ≤ i`. -/
theorem blockFinset_empty_of_le {N i j : ℕ} (hij : j ≤ i) : blockFinset N i j = ∅ := by
  ext l; simp only [mem_blockFinset, Finset.notMem_empty, iff_false]; omega

/-- A zero-length block finset `blockFinset N i i` is empty. -/
@[simp]
theorem blockFinset_self_empty (N i : ℕ) : blockFinset N i i = ∅ :=
  blockFinset_empty_of_le le_rfl

/-- Every block finset on horizon `0` is empty. -/
@[simp]
theorem blockFinset_zero (i j : ℕ) : blockFinset 0 i j = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- When `i < j` and `i < N`, the left endpoint `⟨i, hiN⟩` belongs to `blockFinset N i j`. -/
theorem mem_blockFinset_self {N i j : ℕ} (hi : i < j) (hiN : i < N) :
    ⟨i, hiN⟩ ∈ blockFinset N i j :=
  mem_blockFinset.mpr ⟨le_rfl, hi⟩

/-- Cardinality of `blockFinset N i j` when `j ≤ N`. -/
theorem card_blockFinset {N i j : ℕ} (hj : j ≤ N) : (blockFinset N i j).card = j - i := by
  have hbij : (blockFinset N i j).card = (Finset.Ico i j).card := by
    refine Finset.card_bij (fun l _ ↦ l.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro l hl; exact Finset.mem_Ico.mpr (mem_blockFinset.mp hl)
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk.2 hj⟩, mem_blockFinset.mpr hk, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Finset of active order periods `{ i : Fin N | 0 < f i }` of a run-length vector `f`. -/
@[expose] def orderPeriodFinset {N : ℕ} (f : Fin N → ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ 0 < f i

/-- Definitional unfolding of `orderPeriodFinset`. -/
theorem orderPeriodFinset_def {N : ℕ} (f : Fin N → ℕ) :
    orderPeriodFinset f = Finset.univ.filter fun i ↦ 0 < f i :=
  rfl

@[simp, grind =]
theorem mem_orderPeriodFinset {N : ℕ} {f : Fin N → ℕ} {i : Fin N} :
    i ∈ orderPeriodFinset f ↔ 0 < f i := by
  simp [orderPeriodFinset]

/-- `orderPeriodFinset` on horizon `0` is empty. -/
@[simp]
theorem orderPeriodFinset_zero (f : Fin 0 → ℕ) : orderPeriodFinset f = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- An index `i : Fin N` is an order period of `runScheduleOfComp c` iff `i.castSucc` is a
boundary of `c`. -/
theorem mem_orderPeriodFinset_runScheduleOfComp {N : ℕ} {c : Composition N} {i : Fin N} :
    i ∈ orderPeriodFinset (runScheduleOfComp c) ↔ i.castSucc ∈ c.boundaries := by
  rw [mem_orderPeriodFinset, runScheduleOfComp_def, runScheduleOfBin_pos_iff,
    binScheduleOfComp_eq_true_iff]

/-- Every block start `c.sizeUpTo r` for `r < c.length` lies strictly inside `N`. -/
theorem sizeUpTo_lt_of_lt_length {N : ℕ} (c : Composition N) {r : ℕ} (hr : r < c.length) :
    c.sizeUpTo r < N :=
  lt_of_lt_of_le (c.sizeUpTo_strict_mono hr) (c.sizeUpTo_le (r + 1))

/-- At the `r`-th block start `c.sizeUpTo r`, `runScheduleOfComp c` equals `c.blocksFun r`. -/
theorem runScheduleOfComp_sizeUpTo {N : ℕ} (c : Composition N) (r : Fin c.length) :
    runScheduleOfComp c ⟨c.sizeUpTo r, sizeUpTo_lt_of_lt_length c r.2⟩ = c.blocksFun r := by
  let i : Fin N := ⟨c.sizeUpTo r, sizeUpTo_lt_of_lt_length c r.2⟩
  have hmem : i.castSucc ∈ c.boundaries :=
    (mem_boundaries_iff_exists_sizeUpTo c i.castSucc).mpr ⟨r.castSucc, rfl⟩
  have hbi : binScheduleOfComp c i = true := binScheduleOfComp_eq_true_iff.mpr hmem
  have hsucc : c.sizeUpTo ((r : ℕ) + 1) = c.sizeUpTo r + c.blocksFun r := c.sizeUpTo_succ' r
  refine runScheduleOfBin_eq_of_spec (binScheduleOfComp c) hbi (c.one_le_blocksFun r)
    (by dsimp [i]; rw [← hsucc]; exact c.sizeUpTo_le _) ?_ ?_
  · intro l hil hli
    by_contra hbl
    have hl_mem : l.castSucc ∈ c.boundaries :=
      binScheduleOfComp_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hbl)
    rcases (mem_boundaries_iff_exists_sizeUpTo c l.castSucc).mp hl_mem with ⟨k, hk⟩
    have hkr : (r : ℕ) < k.1 := by
      rw [← sizeUpTo_lt_sizeUpTo_iff c (le_of_lt r.2) (Nat.le_of_lt_succ k.2)]
      exact hk.symm ▸ hil
    have hk_ge : c.sizeUpTo ((r : ℕ) + 1) ≤ c.sizeUpTo k.1 :=
      (sizeUpTo_le_sizeUpTo_iff c (Nat.succ_le_of_lt r.2) (Nat.le_of_lt_succ k.2)).mpr hkr
    dsimp [i] at hli
    change c.sizeUpTo k.1 = l.1 at hk
    omega
  · intro h
    rw [binScheduleOfComp_eq_true_iff, mem_boundaries_iff_exists_sizeUpTo]
    refine ⟨⟨(r : ℕ) + 1, by omega⟩, ?_⟩
    dsimp [i]
    omega

/-- Adding the run length at `c.sizeUpTo r` advances to the next block boundary. -/
theorem sizeUpTo_add_runScheduleOfComp {N : ℕ} (c : Composition N) (r : Fin c.length) :
    c.sizeUpTo r + runScheduleOfComp c ⟨c.sizeUpTo r, sizeUpTo_lt_of_lt_length c r.2⟩ =
      c.sizeUpTo ((r : ℕ) + 1) := by
  rw [runScheduleOfComp_sizeUpTo, c.sizeUpTo_succ']

/-- Every period `l` strictly inside block `r` (`c.sizeUpTo r < l.1 < c.sizeUpTo (r + 1)`) has
`runScheduleOfComp c l = 0`. -/
theorem runScheduleOfComp_eq_zero_of_interior {N : ℕ} (c : Composition N) (r : Fin c.length)
    {l : Fin N} (hl₁ : c.sizeUpTo r < l.1) (hl₂ : l.1 < c.sizeUpTo ((r : ℕ) + 1)) :
    runScheduleOfComp c l = 0 := by
  refine (isRunSchedule_runScheduleOfComp c).eq_zero_of_lt
    (i := ⟨c.sizeUpTo r, sizeUpTo_lt_of_lt_length c r.2⟩) ?_ hl₁ ?_
  · rw [runScheduleOfComp_sizeUpTo]; exact c.one_le_blocksFun r
  · change l.1 < c.sizeUpTo r + runScheduleOfComp c ⟨c.sizeUpTo r, sizeUpTo_lt_of_lt_length c r.2⟩
    rw [sizeUpTo_add_runScheduleOfComp]; exact hl₂

private theorem eq_sizeUpTo_index_of_mem_orderPeriodFinset {N : ℕ} {c : Composition N} {i : Fin N}
    (hi : i ∈ orderPeriodFinset (runScheduleOfComp c)) :
    i.1 = c.sizeUpTo (c.index i) := by
  have hle : c.sizeUpTo (c.index i) ≤ i.1 := c.sizeUpTo_index_le i
  have hlt : i.1 < c.sizeUpTo ((c.index i : ℕ) + 1) := c.lt_sizeUpTo_index_succ i
  by_contra hne
  have hz := runScheduleOfComp_eq_zero_of_interior c (c.index i) (lt_of_le_of_ne hle (Ne.symm hne))
    hlt
  rw [mem_orderPeriodFinset] at hi
  omega

private theorem sizeUpTo_inj_fin {N : ℕ} (c : Composition N) {r₁ r₂ : Fin c.length}
    (h : c.sizeUpTo r₁ = c.sizeUpTo r₂) : r₁ = r₂ := by
  rw [Fin.ext_iff]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hs := (sizeUpTo_lt_sizeUpTo_iff c (le_of_lt r₁.2) (le_of_lt r₂.2)).mpr hlt; omega
  · have hs := (sizeUpTo_lt_sizeUpTo_iff c (le_of_lt r₂.2) (le_of_lt r₁.2)).mpr hlt; omega

/-- The number of order periods of `runScheduleOfComp c` equals `c.length`. -/
theorem card_orderPeriodFinset_runScheduleOfComp {N : ℕ} (c : Composition N) :
    (orderPeriodFinset (runScheduleOfComp c)).card = c.length := by
  symm
  calc
    c.length = (Finset.univ : Finset (Fin c.length)).card := (Finset.card_fin c.length).symm
    _ = (orderPeriodFinset (runScheduleOfComp c)).card := by
      refine Finset.card_bij
        (fun r _ ↦ ⟨c.sizeUpTo r, sizeUpTo_lt_of_lt_length c r.2⟩) ?_ ?_ ?_
      · intro r _
        rw [mem_orderPeriodFinset, runScheduleOfComp_sizeUpTo]
        exact c.one_le_blocksFun r
      · intro _ _ _ _ h; exact sizeUpTo_inj_fin c (congrArg Fin.val h)
      · intro i hi
        exact ⟨c.index i, Finset.mem_univ _,
          Fin.ext (eq_sizeUpTo_index_of_mem_orderPeriodFinset hi).symm⟩

/-- Reindexing a sum over `orderPeriodFinset (runScheduleOfComp c)` of any function `g i (i + f i)`
as a sum over the `c.length` block intervals `(c.sizeUpTo r, c.sizeUpTo (r + 1))`. -/
theorem sum_orderPeriod_runScheduleOfComp {N : ℕ} {R : Type*} [AddCommMonoid R]
    (c : Composition N) (g : ℕ → ℕ → R) :
    (∑ i ∈ orderPeriodFinset (runScheduleOfComp c),
        g i.1 (i.1 + runScheduleOfComp c i)) =
      ∑ r : Fin c.length, g (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)) := by
  symm
  refine Finset.sum_bij
    (fun r _ ↦ ⟨c.sizeUpTo r, sizeUpTo_lt_of_lt_length c r.2⟩) ?_ ?_ ?_ ?_
  · intro r _; rw [mem_orderPeriodFinset, runScheduleOfComp_sizeUpTo]; exact c.one_le_blocksFun r
  · intro _ _ _ _ h; exact sizeUpTo_inj_fin c (congrArg Fin.val h)
  · intro i hi
    exact ⟨c.index i, Finset.mem_univ _,
      Fin.ext (eq_sizeUpTo_index_of_mem_orderPeriodFinset hi).symm⟩
  · intro r _; dsimp; rw [sizeUpTo_add_runScheduleOfComp]

/-- Double-sum bridge collapsing a horizon-wide sum over `i : Fin N` and
`l ∈ blockFinset N i.1 (i.1 + runScheduleOfComp c i)` to a sum over the `c.length` blocks. -/
theorem sum_double_blockFinset_runScheduleOfComp {N : ℕ} {R : Type*} [AddCommMonoid R]
    (c : Composition N) (h : ℕ → Fin N → R) :
    (∑ i : Fin N, ∑ l ∈ blockFinset N i.1 (i.1 + runScheduleOfComp c i), h i.1 l) =
      ∑ r : Fin c.length,
        ∑ l ∈ blockFinset N (c.sizeUpTo r) (c.sizeUpTo ((r : ℕ) + 1)), h (c.sizeUpTo r) l := by
  have hsplit :
      (∑ i : Fin N, ∑ l ∈ blockFinset N i.1 (i.1 + runScheduleOfComp c i), h i.1 l) =
        ∑ i ∈ orderPeriodFinset (runScheduleOfComp c),
          ∑ l ∈ blockFinset N i.1 (i.1 + runScheduleOfComp c i), h i.1 l := by
    rw [← Finset.sum_subset (Finset.subset_univ (orderPeriodFinset (runScheduleOfComp c)))]
    intro i _ hnot
    rw [mem_orderPeriodFinset] at hnot
    have hz : runScheduleOfComp c i = 0 := by omega
    rw [hz, add_zero, blockFinset_self_empty, Finset.sum_empty]
  rw [hsplit]
  exact sum_orderPeriod_runScheduleOfComp c (fun a b ↦ ∑ l ∈ blockFinset N a b, h a l)

end Bridges

/-! ### Reverse-lexicographic enumeration -/

section RevLex

/-- Binary tail integer encoded by bits `1, ..., N - 1` of `b : Fin N → Bool`, with bit `k + 1`
weighted by `2 ^ (N - 2 - k)`. -/
@[expose] def binTailNat {N : ℕ} (b : Fin N → Bool) : ℕ :=
  ∑ k : Fin (N - 1), if b ⟨k.1 + 1, by omega⟩ then 2 ^ (N - 2 - k.1) else 0

/-- Definitional unfolding of `binTailNat`. -/
theorem binTailNat_def {N : ℕ} (b : Fin N → Bool) :
    binTailNat b =
      ∑ k : Fin (N - 1), if b ⟨k.1 + 1, by omega⟩ then 2 ^ (N - 2 - k.1) else 0 :=
  rfl

private def tailNat (M : ℕ) (t : Fin M → Bool) : ℕ :=
  ∑ k : Fin M, if t k then 2 ^ (M - 1 - k.1) else 0

private def natTail (M m : ℕ) : Fin M → Bool :=
  fun k ↦ (m / 2 ^ (M - 1 - k.1)) % 2 == 1

private theorem tailNat_succ (m : ℕ) (t : Fin (m + 1) → Bool) :
    tailNat (m + 1) t = (if t 0 then 2 ^ m else 0) + tailNat m (fun j ↦ t j.succ) := by
  dsimp [tailNat]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : m - (j.1 + 1) = m - 1 - j.1 := by omega
  rw [hsub]

private theorem tailNat_lt : ∀ (M : ℕ) (t : Fin M → Bool), tailNat M t < 2 ^ M
  | 0, _ => by simp [tailNat]
  | m + 1, t => by
    rw [tailNat_succ]
    have ih := tailNat_lt m (fun j ↦ t j.succ)
    have _hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    split_ifs <;> omega

private theorem div_pow_mod_two_eq_add {e m q r : ℕ} (he : e < m) :
    ((q * 2 ^ m + r) / 2 ^ e) % 2 = (r / 2 ^ e) % 2 := by
  have hm : m = e + (1 + (m - e - 1)) := by omega
  have hmul : q * 2 ^ m = (q * 2 * 2 ^ (m - e - 1)) * 2 ^ e := by
    conv_lhs => rw [hm, pow_add, pow_add, pow_one]
    ac_rfl
  rw [hmul, add_comm ((q * 2 * 2 ^ (m - e - 1)) * 2 ^ e) r,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos e), add_comm,
    show q * 2 * 2 ^ (m - e - 1) = 2 * (q * 2 ^ (m - e - 1)) by ac_rfl,
    Nat.mul_add_mod]

private theorem natTail_tailNat : ∀ (M : ℕ) (t : Fin M → Bool), natTail M (tailNat M t) = t
  | 0, _ => funext fun k ↦ k.elim0
  | m + 1, t => by
    funext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · have h0 : natTail (m + 1) (tailNat (m + 1) t) 0 =
          ((tailNat (m + 1) t / 2 ^ m) % 2 == 1) := by dsimp [natTail]
      rw [h0, tailNat_succ]
      have hr : tailNat m (fun j ↦ t j.succ) < 2 ^ m := tailNat_lt m _
      cases ht0 : t 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.div_eq_of_lt hr]; rfl
      · simp only [↓reduceIte]
        rw [add_comm (2 ^ m), Nat.add_div_right _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hr,
          zero_add]
        rfl
    · have hj : natTail (m + 1) (tailNat (m + 1) t) j.succ =
          ((tailNat (m + 1) t / 2 ^ (m - 1 - j.1)) % 2 == 1) := by
        dsimp [natTail]
        rw [show m - (j.1 + 1) = m - 1 - j.1 by omega]
      rw [hj, tailNat_succ]
      have he : m - 1 - j.1 < m := by omega
      have hih := congrFun (natTail_tailNat m (fun j' ↦ t j'.succ)) j
      dsimp [natTail] at hih
      cases ht0 : t 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact hih
      · simp only [↓reduceIte]
        rw [← one_mul (2 ^ m), div_pow_mod_two_eq_add he]
        exact hih

private theorem tailNat_natTail :
    ∀ (M m : ℕ), m < 2 ^ M → tailNat M (natTail M m) = m
  | 0, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp [tailNat]
  | m + 1, x, hx => by
    rw [tailNat_succ]
    have _hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    have hq_lt : x / 2 ^ m < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]; omega
    have hr_lt : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (Nat.two_pow_pos m)
    have hsplit : x = (x / 2 ^ m) * 2 ^ m + x % 2 ^ m := by
      have h := Nat.div_add_mod x (2 ^ m); rw [mul_comm] at h; exact h.symm
    have h0_eq : natTail (m + 1) x 0 = ((x / 2 ^ m) % 2 == 1) := by dsimp [natTail]
    have hbit0 :
        (if natTail (m + 1) x 0 then 2 ^ m else 0) = (x / 2 ^ m) * 2 ^ m := by
      rw [h0_eq]
      have hq_le : x / 2 ^ m ≤ 1 := Nat.lt_succ_iff.mp hq_lt
      rcases Nat.eq_zero_or_pos (x / 2 ^ m) with hq | hq
      · simp [hq]
      · have hq1 : x / 2 ^ m = 1 := le_antisymm hq_le hq
        simp [hq1]
    have htail :
        (fun j : Fin m ↦ natTail (m + 1) x j.succ) = natTail m (x % 2 ^ m) := by
      funext j
      have hj : natTail (m + 1) x j.succ = ((x / 2 ^ (m - 1 - j.1)) % 2 == 1) := by
        dsimp [natTail]
        rw [show m - (j.1 + 1) = m - 1 - j.1 by omega]
      rw [hj]
      have he : m - 1 - j.1 < m := by omega
      conv_lhs => rw [hsplit, div_pow_mod_two_eq_add he]
      rfl
    rw [hbit0, htail, tailNat_natTail m (x % 2 ^ m) hr_lt]
    exact hsplit.symm

private theorem binTailNat_eq_tailNat {N : ℕ} (b : Fin N → Bool) :
    binTailNat b = tailNat (N - 1) (fun k : Fin (N - 1) ↦ b ⟨k.1 + 1, by omega⟩) := by
  dsimp [binTailNat, tailNat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : N - 2 - k.1 = N - 1 - 1 - k.1 := by omega
  rw [hsub]

/-- `binTailNat b` is strictly less than `2 ^ (N - 1)`. -/
theorem binTailNat_lt {N : ℕ} (b : Fin N → Bool) : binTailNat b < 2 ^ (N - 1) := by
  rw [binTailNat_eq_tailNat]
  exact tailNat_lt (N - 1) _

private theorem revLexInv_tail {N : ℕ} (m : ℕ) (k : Fin (N - 1)) :
    (if (⟨k.1 + 1, by omega⟩ : Fin N).1 = 0 then true
      else (m / 2 ^ (N - 1 - (⟨k.1 + 1, by omega⟩ : Fin N).1)) % 2 == 1) =
      natTail (N - 1) m k := by
  dsimp [natTail]
  have hsub : N - 1 - (k.1 + 1) = N - 1 - 1 - k.1 := by omega
  simp [hsub]

private theorem revLexInv_binSchedule {N : ℕ} {b : Fin N → Bool} (hb : IsBinSchedule b) :
    (fun i : Fin N ↦
        if i.1 = 0 then true else (binTailNat b / 2 ^ (N - 1 - i.1)) % 2 == 1) = b := by
  have hinv := natTail_tailNat (N - 1) (fun k : Fin (N - 1) ↦ b ⟨k.1 + 1, by omega⟩)
  rw [← binTailNat_eq_tailNat] at hinv
  funext i
  by_cases hi0 : i.1 = 0
  · have hi : i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := Fin.ext hi0
    rw [hi, hb (Nat.zero_lt_of_lt i.isLt)]
    simp
  · let k : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
    have hk_eq := congrFun hinv k
    rw [← revLexInv_tail (N := N) (binTailNat b) k] at hk_eq
    have hik : (⟨k.1 + 1, by omega⟩ : Fin N) = i := Fin.ext (by simp [k]; omega)
    rw [hik] at hk_eq
    exact hk_eq

/-- Reverse-lexicographic enumeration `Composition N ≃ Fin (2 ^ (N - 1))` for `1 ≤ N`, ordering
compositions from `Composition.ones N` at row `0` down to `Composition.single N hN` at the last
row `2 ^ (N - 1) - 1`. -/
@[expose] def revLexEquiv (N : ℕ) (hN : 1 ≤ N) : Composition N ≃ Fin (2 ^ (N - 1)) where
  toFun c :=
    ⟨2 ^ (N - 1) - 1 - binTailNat (binScheduleOfComp c), by
      have _hpos := Nat.two_pow_pos (N - 1)
      have hlt := binTailNat_lt (binScheduleOfComp c)
      omega⟩
  invFun r :=
    compOfBinSchedule
      (fun i : Fin N ↦
        if i.1 = 0 then true
        else ((2 ^ (N - 1) - 1 - r.1) / 2 ^ (N - 1 - i.1)) % 2 == 1)
      (by intro _; simp)
  left_inv c := by
    dsimp
    have _hpos := Nat.two_pow_pos (N - 1)
    have hlt := binTailNat_lt (binScheduleOfComp c)
    have hrev : 2 ^ (N - 1) - 1 - (2 ^ (N - 1) - 1 - binTailNat (binScheduleOfComp c)) =
        binTailNat (binScheduleOfComp c) := by omega
    simp only [hrev, revLexInv_binSchedule (isBinSchedule_binScheduleOfComp c),
      compOfBinSchedule_binScheduleOfComp]
  right_inv r := by
    ext
    dsimp
    simp only [binScheduleOfComp_compOfBinSchedule]
    rw [binTailNat_eq_tailNat]
    have htail :
        (fun k : Fin (N - 1) ↦
          if (⟨k.1 + 1, by omega⟩ : Fin N).1 = 0 then true
          else ((2 ^ (N - 1) - 1 - r.1) /
            2 ^ (N - 1 - (⟨k.1 + 1, by omega⟩ : Fin N).1)) % 2 == 1) =
          natTail (N - 1) (2 ^ (N - 1) - 1 - r.1) :=
      funext (revLexInv_tail _)
    rw [htail, tailNat_natTail (N - 1) (2 ^ (N - 1) - 1 - r.1) (by
      have hr := r.isLt; have _hpos := Nat.two_pow_pos (N - 1); omega)]
    have hr := r.isLt
    omega

theorem revLexEquiv_apply (N : ℕ) (hN : 1 ≤ N) (c : Composition N) :
    revLexEquiv N hN c =
      ⟨2 ^ (N - 1) - 1 - binTailNat (binScheduleOfComp c), by
        have hlt := binTailNat_lt (binScheduleOfComp c)
        omega⟩ :=
  rfl

theorem revLexEquiv_symm_apply (N : ℕ) (hN : 1 ≤ N) (r : Fin (2 ^ (N - 1))) :
    (revLexEquiv N hN).symm r =
      compOfBinSchedule
        (fun i : Fin N ↦
          if i.1 = 0 then true
          else ((2 ^ (N - 1) - 1 - r.1) / 2 ^ (N - 1 - i.1)) % 2 == 1)
        (by intro _; simp) :=
  rfl

private theorem tailNat_const_true : ∀ M : ℕ, tailNat M (fun _ ↦ true) = 2 ^ M - 1
  | 0 => by simp [tailNat]
  | m + 1 => by
    rw [tailNat_succ, tailNat_const_true m]
    have _hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    have hpos := Nat.two_pow_pos m
    dsimp; omega

private theorem binTailNat_const_true (N : ℕ) :
    binTailNat (fun _ : Fin N ↦ true) = 2 ^ (N - 1) - 1 := by
  rw [binTailNat_eq_tailNat]; exact tailNat_const_true (N - 1)

/-- Under `revLexEquiv N hN`, `Composition.ones N` maps to row `0`. -/
theorem revLexEquiv_ones (N : ℕ) (hN : 1 ≤ N) :
    revLexEquiv N hN (Composition.ones N) = 0 := by
  ext
  simp [revLexEquiv_apply, binScheduleOfComp_ones, binTailNat_const_true]

/-- Under `(revLexEquiv N hN).symm`, row `0` maps to `Composition.ones N`. -/
theorem revLexEquiv_symm_zero (N : ℕ) (hN : 1 ≤ N) :
    (revLexEquiv N hN).symm 0 = Composition.ones N :=
  (revLexEquiv N hN).symm_apply_eq.mpr (revLexEquiv_ones N hN).symm

/-- Under `revLexEquiv N hN`, `Composition.single N hN` maps to the last row `2 ^ (N - 1) - 1`. -/
theorem revLexEquiv_single (N : ℕ) (hN : 1 ≤ N) :
    revLexEquiv N hN (Composition.single N hN) =
      ⟨2 ^ (N - 1) - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one⟩ := by
  have hz : binTailNat (binScheduleOfComp (Composition.single N hN)) = 0 := by
    rw [binScheduleOfComp_single hN, binTailNat_def]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  ext; rw [revLexEquiv_apply]; dsimp; rw [hz]; rfl

/-- Under `(revLexEquiv N hN).symm`, the last row `2 ^ (N - 1) - 1` maps to
`Composition.single N hN`. -/
theorem revLexEquiv_symm_last (N : ℕ) (hN : 1 ≤ N) :
    (revLexEquiv N hN).symm
        ⟨2 ^ (N - 1) - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one⟩ =
      Composition.single N hN :=
  (revLexEquiv N hN).symm_apply_eq.mpr (revLexEquiv_single N hN).symm

/-- Variant of `revLexEquiv_symm_last` stated via `Fin.last`. -/
theorem revLexEquiv_symm_cast_last (N : ℕ) (hN : 1 ≤ N) :
    (revLexEquiv N hN).symm
        ((Fin.last (2 ^ (N - 1) - 1)).cast (Nat.sub_add_cancel Nat.one_le_two_pow)) =
      Composition.single N hN :=
  revLexEquiv_symm_last N hN

private theorem binSchedule_row_one {N : ℕ} (hN : 2 ≤ N) :
    binScheduleOfComp
        (((Composition.ones (N - 2)).append (Composition.single 2 (by decide))).cast
          (by omega) : Composition N) =
      fun i : Fin N ↦ decide (i.1 + 1 < N) := by
  set c : Composition N :=
    ((Composition.ones (N - 2)).append (Composition.single 2 (by decide))).cast (by omega)
  have hlen : c.length = N - 1 := by
    simp only [c, Composition.cast_blocks, Composition.append_blocks, Composition.ones_blocks,
      Composition.single_blocks, Composition.length, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  have hblocks : c.blocks = List.replicate (N - 2) 1 ++ [2] := by simp [c]
  funext i
  rw [binScheduleOfComp_apply, decide_eq_decide, mem_boundaries_iff_exists_sizeUpTo]
  constructor
  · rintro ⟨r, hr⟩
    dsimp at hr
    have hr' : r.1 ≤ N - 1 := by omega
    rcases lt_or_eq_of_le hr' with hlt | heq
    · have hsu : c.sizeUpTo r.1 = r.1 := by
        dsimp [Composition.sizeUpTo]
        rw [hblocks, List.take_append_of_le_length (by simp; omega), List.take_replicate]
        simp [Nat.min_eq_left (by omega : r.1 ≤ N - 2)]
      omega
    · have hsu : c.sizeUpTo r.1 = N := by rw [heq, ← hlen]; exact c.sizeUpTo_length
      omega
  · intro hi
    refine ⟨⟨i.1, by omega⟩, ?_⟩
    dsimp [Composition.sizeUpTo]
    rw [hblocks, List.take_append_of_le_length (by simp; omega), List.take_replicate]
    simp [Nat.min_eq_left (by omega : i.1 ≤ N - 2)]

/-- For `2 ≤ N`, the composition at row `1` of `revLexEquiv N _` has blocks `[1, ..., 1, 2]`. -/
theorem revLexEquiv_symm_one {N : ℕ} (hN : 2 ≤ N) :
    (revLexEquiv N (by omega)).symm ⟨1, Nat.one_lt_two_pow (by omega)⟩ =
      ((Composition.ones (N - 2)).append (Composition.single 2 (by decide))).cast
        (by omega) := by
  set c : Composition N :=
    ((Composition.ones (N - 2)).append (Composition.single 2 (by decide))).cast (by omega)
  rw [(revLexEquiv N (by omega)).symm_apply_eq]
  have hc_bin : binScheduleOfComp c = fun i : Fin N ↦ decide (i.1 + 1 < N) :=
    binSchedule_row_one hN
  have htail : binTailNat (binScheduleOfComp c) = 2 ^ (N - 1) - 2 := by
    rw [hc_bin, binTailNat_def]
    have hsplit : (∑ k : Fin (N - 1), 2 ^ (N - 2 - k.1)) = 2 ^ (N - 1) - 1 := by
      simpa [binTailNat_def] using binTailNat_const_true N
    let lastK : Fin (N - 1) := ⟨N - 2, by omega⟩
    have hlhs :
        (∑ k : Fin (N - 1), if decide (k.1 + 1 + 1 < N) then 2 ^ (N - 2 - k.1) else 0) =
          ∑ k ∈ Finset.univ.erase lastK, 2 ^ (N - 2 - k.1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastK)]
      have hlast0 : (if decide (lastK.1 + 1 + 1 < N) then 2 ^ (N - 2 - lastK.1) else 0) = 0 := by
        have hnot : ¬ (lastK.1 + 1 + 1 < N) := by simp [lastK]; omega
        simp [hnot]
      rw [hlast0, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ lastK := (Finset.mem_erase.mp hk).1
      have hk_lt : k.1 + 1 + 1 < N := by
        have hkN := k.isLt; have hkv : k.1 ≠ N - 2 := fun hv ↦ hne (Fin.ext hv); omega
      simp [hk_lt]
    have hterm : 2 ^ (N - 2 - lastK.1) = 1 := by simp [lastK]
    have htotal : 1 + ∑ k ∈ Finset.univ.erase lastK, 2 ^ (N - 2 - k.1) = 2 ^ (N - 1) - 1 := by
      rw [← hsplit]
      conv_rhs =>
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin (N - 1) ↦ 2 ^ (N - 2 - k.1))
          (Finset.mem_univ lastK), hterm]
    rw [hlhs]
    omega
  ext
  simp only [revLexEquiv_apply, htail]
  have hle : 2 ≤ 2 ^ (N - 1) := by
    simpa [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ N - 1)
  omega

/-- For `2 ≤ N`, the binary schedule at row `1` of `revLexEquiv N _` is `true` at all periods
except `N - 1`. -/
theorem binScheduleOfComp_revLexEquiv_symm_one {N : ℕ} (hN : 2 ≤ N) :
    binScheduleOfComp ((revLexEquiv N (by omega)).symm ⟨1, Nat.one_lt_two_pow (by omega)⟩) =
      fun i : Fin N ↦ decide (i.1 + 1 < N) := by
  rw [revLexEquiv_symm_one hN, binSchedule_row_one hN]

/-- For `2 ≤ N`, the run schedule at row `1` of `revLexEquiv N _` is `[1, ..., 1, 2, 0]`. -/
theorem runScheduleOfComp_revLexEquiv_symm_one {N : ℕ} (hN : 2 ≤ N) :
    runScheduleOfComp ((revLexEquiv N (by omega)).symm ⟨1, Nat.one_lt_two_pow (by omega)⟩) =
      fun i : Fin N ↦ if i.1 + 2 < N then 1 else if i.1 + 2 = N then 2 else 0 := by
  let f : Fin N → ℕ := fun i ↦ if i.1 + 2 < N then 1 else if i.1 + 2 = N then 2 else 0
  have hf : IsRunSchedule f := by
    refine ⟨fun _ ↦ by dsimp [f]; split_ifs <;> omega, fun i ↦ ?_, ?_, ?_⟩
    · have hiN := i.isLt; dsimp [f]; split_ifs <;> omega
    · intro i l hi hil hli
      have _hiN := i.isLt; have _hlN := l.isLt
      dsimp [f] at hi hli ⊢; split_ifs at hi hli ⊢ <;> omega
    · intro i hi h
      have _hiN := i.isLt; dsimp [f] at hi h ⊢; split_ifs at hi h ⊢ <;> omega
  have heq :
      binOfRunSchedule f =
        binScheduleOfComp ((revLexEquiv N (by omega)).symm
          ⟨1, Nat.one_lt_two_pow (by omega)⟩) := by
    rw [binScheduleOfComp_revLexEquiv_symm_one hN]
    funext i; have hiN := i.isLt; dsimp [binOfRunSchedule, f]
    split_ifs <;> simp <;> omega
  rw [runScheduleOfComp_def, ← heq, runScheduleOfBin_binOfRunSchedule hf]

private theorem binSchedule_row_sub_two {N : ℕ} (hN : 2 ≤ N) :
    binScheduleOfComp
        (((Composition.single (N - 1) (by omega)).append (Composition.single 1 (by decide))).cast
          (by omega) : Composition N) =
      fun i : Fin N ↦ decide (i.1 = 0 ∨ i.1 = N - 1) := by
  set c : Composition N :=
    ((Composition.single (N - 1) (by omega)).append (Composition.single 1 (by decide))).cast
      (by omega)
  have hlen : c.length = 2 := by simp [c, Composition.length]
  have hblocks : c.blocks = [N - 1, 1] := by simp [c]
  funext i
  rw [binScheduleOfComp_apply, decide_eq_decide, mem_boundaries_iff_exists_sizeUpTo]
  constructor
  · rintro ⟨⟨r, hr_lt⟩, hr⟩
    dsimp at hr
    have hr2 : r < 3 := by omega
    rcases r with _ | _ | _ | r
    · left; simpa using hr.symm
    · right
      have hsu : c.sizeUpTo 1 = N - 1 := by dsimp [Composition.sizeUpTo]; rw [hblocks]; simp
      simpa [hsu] using hr.symm
    · have hsu : c.sizeUpTo 2 = N := by rw [← hlen]; exact c.sizeUpTo_length
      have hiN := i.isLt
      rw [hsu] at hr
      omega
    · omega
  · rintro (hi0 | hiN)
    · exact ⟨0, by simp [hi0]⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have hsu : c.sizeUpTo 1 = N - 1 := by dsimp [Composition.sizeUpTo]; rw [hblocks]; simp
      change c.sizeUpTo 1 = i.1
      rw [hsu]
      omega

/-- For `2 ≤ N`, the composition at row `2 ^ (N - 1) - 2` of `revLexEquiv N _` has blocks
`[N - 1, 1]`. -/
theorem revLexEquiv_symm_sub_two {N : ℕ} (hN : 2 ≤ N) :
    (revLexEquiv N (by omega)).symm
        ⟨2 ^ (N - 1) - 2, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩ =
      ((Composition.single (N - 1) (by omega)).append (Composition.single 1 (by decide))).cast
        (by omega) := by
  set c : Composition N :=
    ((Composition.single (N - 1) (by omega)).append (Composition.single 1 (by decide))).cast
      (by omega)
  rw [(revLexEquiv N (by omega)).symm_apply_eq]
  have hc_bin : binScheduleOfComp c = fun i : Fin N ↦ decide (i.1 = 0 ∨ i.1 = N - 1) :=
    binSchedule_row_sub_two hN
  have htail : binTailNat (binScheduleOfComp c) = 1 := by
    rw [hc_bin, binTailNat_def]
    let lastK : Fin (N - 1) := ⟨N - 2, by omega⟩
    rw [Finset.sum_eq_single lastK]
    · simp [lastK, show N - 2 + 1 = N - 1 by omega]
    · intro k _ hne
      have _hk_lt := k.isLt
      have hk_ne : k.1 ≠ N - 2 := fun hv ↦ hne (Fin.ext hv)
      have hneN : k.1 + 1 ≠ N - 1 := by omega
      simp [hneN]
    · intro hnot; exact absurd (Finset.mem_univ lastK) hnot
  ext; simp [revLexEquiv_apply, htail]; omega

/-- For `2 ≤ N`, the binary schedule at row `2 ^ (N - 1) - 2` of `revLexEquiv N _` is `true`
exactly at periods `0` and `N - 1`. -/
theorem binScheduleOfComp_revLexEquiv_symm_sub_two {N : ℕ} (hN : 2 ≤ N) :
    binScheduleOfComp ((revLexEquiv N (by omega)).symm
        ⟨2 ^ (N - 1) - 2, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩) =
      fun i : Fin N ↦ decide (i.1 = 0 ∨ i.1 = N - 1) := by
  rw [revLexEquiv_symm_sub_two hN, binSchedule_row_sub_two hN]

/-- For `2 ≤ N`, the run schedule at row `2 ^ (N - 1) - 2` of `revLexEquiv N _` is
`[N - 1, 0, ..., 0, 1]`. -/
theorem runScheduleOfComp_revLexEquiv_symm_sub_two {N : ℕ} (hN : 2 ≤ N) :
    runScheduleOfComp ((revLexEquiv N (by omega)).symm
        ⟨2 ^ (N - 1) - 2, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩) =
      fun i : Fin N ↦ if i.1 = 0 then N - 1 else if i.1 = N - 1 then 1 else 0 := by
  let f : Fin N → ℕ := fun i ↦ if i.1 = 0 then N - 1 else if i.1 = N - 1 then 1 else 0
  have hf : IsRunSchedule f := by
    refine ⟨fun _ ↦ by dsimp [f]; omega, fun i ↦ ?_, ?_, ?_⟩
    · have hiN := i.isLt; dsimp [f]; split_ifs <;> omega
    · intro i l hi hil hli
      have _hiN := i.isLt; have _hlN := l.isLt
      dsimp [f] at hi hli ⊢; split_ifs at hi hli ⊢ <;> omega
    · intro i hi h
      have _hiN := i.isLt; dsimp [f] at hi h ⊢; split_ifs at hi h ⊢ <;> omega
  have heq :
      binOfRunSchedule f =
        binScheduleOfComp ((revLexEquiv N (by omega)).symm
          ⟨2 ^ (N - 1) - 2, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩) := by
    rw [binScheduleOfComp_revLexEquiv_symm_sub_two hN]
    funext i; have _hiN := i.isLt; dsimp [binOfRunSchedule, f]
    split_ifs with h1 h2
    · simp [h1, show 0 < N - 1 by omega]
    · simp [h2]
    · simp [h1, h2]
  rw [runScheduleOfComp_def, ← heq, runScheduleOfBin_binOfRunSchedule hf]

end RevLex

/-! ### Consecutive three-period flip -/

section FlipConsecThree

/-- Toggle the three consecutive periods `{k, k + 1, k + 2}` inside `Fin N` on a Boolean vector
`b : Fin N → Bool`. -/
@[expose] def flipConsecThree {N : ℕ} (k : ℕ) (b : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ if k ≤ i.1 ∧ i.1 < k + 3 then !b i else b i

/-- Definitional unfolding of `flipConsecThree`. -/
theorem flipConsecThree_def {N : ℕ} (k : ℕ) (b : Fin N → Bool) :
    flipConsecThree k b = fun i ↦ if k ≤ i.1 ∧ i.1 < k + 3 then !b i else b i :=
  rfl

theorem flipConsecThree_apply {N : ℕ} (k : ℕ) (b : Fin N → Bool) (i : Fin N) :
    flipConsecThree k b i = if k ≤ i.1 ∧ i.1 < k + 3 then !b i else b i :=
  rfl

/-- Toggling `{k, k + 1, k + 2}` with `1 ≤ k` preserves `IsBinSchedule`. -/
theorem isBinSchedule_flipConsecThree {N : ℕ} {k : ℕ} (hk : 1 ≤ k) {b : Fin N → Bool}
    (hb : IsBinSchedule b) : IsBinSchedule (flipConsecThree k b) := by
  intro hN
  simp [flipConsecThree_apply, show k ≠ 0 by omega, hb hN]

/-- `flipConsecThree k` is an involution on `Fin N → Bool`. -/
theorem flipConsecThree_involutive {N : ℕ} (k : ℕ) :
    Function.Involutive (flipConsecThree (N := N) k) := by
  intro b; funext i; rw [flipConsecThree_apply, flipConsecThree_apply]; split_ifs <;> simp

@[simp]
theorem flipConsecThree_flipConsecThree {N : ℕ} (k : ℕ) (b : Fin N → Bool) :
    flipConsecThree k (flipConsecThree k b) = b :=
  flipConsecThree_involutive k b

/-- Whenever `k < N`, flipping `{k, k + 1, k + 2}` strictly changes the Boolean vector `b`. -/
theorem flipConsecThree_ne_self_of_lt {N : ℕ} {k : ℕ} (hk : k < N) (b : Fin N → Bool) :
    flipConsecThree k b ≠ b := by
  intro heq
  have hval := congrFun heq ⟨k, hk⟩
  simp only [flipConsecThree_apply, le_refl, Nat.lt_add_of_pos_right (by decide : 0 < 3),
    and_self, ↓reduceIte] at hval
  cases hbk : b ⟨k, hk⟩ <;> simp [hbk] at hval

/-- Whenever `{k, k + 1, k + 2}` fits inside `Fin N` (`k + 2 < N`), `flipConsecThree k b ≠ b`. -/
theorem flipConsecThree_ne_self {N : ℕ} {k : ℕ} (hk : k + 2 < N) (b : Fin N → Bool) :
    flipConsecThree k b ≠ b :=
  flipConsecThree_ne_self_of_lt (by omega) b

end FlipConsecThree

/-! ### Non-vacuity and sharpness witnesses on `N = 3` -/

section Witnesses

/-- Positive witness: `![1, 2, 0]` is a valid run schedule on `N = 3`. -/
private theorem isRunSchedule_witness_three : IsRunSchedule ![1, 2, 0] := by
  decide

/-- Negative sharpness witness: `![1, 0, 1]` fails `IsRunSchedule` because period `0 + 1 = 1` does
not start a positive run. -/
private theorem not_isRunSchedule_gap_three : ¬ IsRunSchedule ![1, 0, 1] := by
  decide

/-- Negative sharpness witness: `![2, 1, 0]` fails `IsRunSchedule` because the interior period `1`
of the length-`2` run starting at `0` is nonzero. -/
private theorem not_isRunSchedule_overlap_three : ¬ IsRunSchedule ![2, 1, 0] := by
  decide

/-- Positive witness: `![true, false, true]` is a valid binary schedule on `N = 3`. -/
private theorem isBinSchedule_witness_three : IsBinSchedule ![true, false, true] := by
  decide

/-- Negative sharpness witness: `![false, true, true]` fails `IsBinSchedule` because period `0` is
`false`. -/
private theorem not_isBinSchedule_zero_false_three : ¬ IsBinSchedule ![false, true, true] := by
  decide

end Witnesses

end PaperLib.Optimization.LotSizing
