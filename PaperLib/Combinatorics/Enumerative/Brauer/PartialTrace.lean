module

public import PaperLib.Combinatorics.Enumerative.Brauer.Closure

/-!
# Partial Trace, Tower Bimodularity, and Markov Moves on Brauer Diagrams

This module constructs the one-strand partial trace and detached-loop indicator on Brauer diagrams
`TauCeti.BrauerDiagram (k + 1)` and proves their splice case-split formulas, horizontal-reflection
symmetry, state-sum extension laws along `Fin.snoc`, iterated closure identity, tower section and
two-sided bimodularity properties with respect to `PaperLib.BrauerDiagram.addStrand`, Markov
moves on cap-cup and transposition generators, and planarity preservation.

On `k + 1` strands, `PaperLib.BrauerDiagram.partialTrace D : BrauerDiagram k` contracts the
rightmost pair `(Sum.inl (Fin.last k), Sum.inr (Fin.last k))` via
`TauCeti.PerfectMatching.reconnect` and restriction along
`PaperLib.BrauerDiagram.partialTraceBoundaryEquiv k`, while
`PaperLib.BrauerDiagram.partialTraceLoop D` records (`1` or `0`) whether that rightmost pair was
already an arc of `D`.

When `D.val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k)`, `partialTrace D` restricts `D` directly
and every label `c : ι` extends an arc-constant labelling of `partialTrace D` along `Fin.snoc`;
when `D.val (Sum.inl (Fin.last k)) ≠ Sum.inr (Fin.last k)`, `partialTrace D` splices the distinct
partners `y₀ ≠ y₁` of `Sum.inl (Fin.last k)` and `Sum.inr (Fin.last k)` in `Fin k ⊕ Fin k` and a
unique label `c` extends an arc-constant labelling. Counting `Fin 2`-valued extensions yields
iterated closure, left and right conditional-expectation bimodularity and loop-count conservation,
Markov generator identities, and `PaperLib.BrauerDiagram.IsPlanar.partialTrace` together with a
two-strand converse counterexample.

## Main definitions

- `PaperLib.BrauerDiagram.partialTraceLoop`, `PaperLib.BrauerDiagram.partialTraceBoundaryEquiv`,
  `PaperLib.BrauerDiagram.partialTrace`.

## Main results

- `PaperLib.BrauerDiagram.partialTrace_val_apply`,
  `PaperLib.BrauerDiagram.partialTrace_val_of_eq`,
  `PaperLib.BrauerDiagram.exists_splice_endpoints_of_ne`,
  `PaperLib.BrauerDiagram.flip_partialTrace`, `PaperLib.BrauerDiagram.partialTraceLoop_flip`.
- `PaperLib.BrauerDiagram.isConstantOnArcs_snoc_iff_of_eq`,
  `PaperLib.BrauerDiagram.isConstantOnArcs_snoc_iff_of_ne`,
  `PaperLib.BrauerDiagram.exists_isConstantOnArcs_snoc_iff`,
  `PaperLib.BrauerDiagram.natCard_isConstantOnArcs_snoc`,
  `PaperLib.BrauerDiagram.closureLoopCount_partialTrace_add`.
- `PaperLib.BrauerDiagram.partialTrace_addStrand`,
  `PaperLib.BrauerDiagram.partialTrace_composeDiagram_addStrand_left`,
  `PaperLib.BrauerDiagram.middleLoopCount_addStrand_left_add_partialTraceLoop`,
  `PaperLib.BrauerDiagram.partialTrace_composeDiagram_addStrand_right`,
  `PaperLib.BrauerDiagram.middleLoopCount_addStrand_right_add_partialTraceLoop`.
- `PaperLib.BrauerDiagram.partialTrace_capCup_last`,
  `PaperLib.BrauerDiagram.partialTrace_permToBrauer_swap_last`,
  `PaperLib.BrauerDiagram.IsPlanar.partialTrace`,
  `PaperLib.BrauerDiagram.exists_not_isPlanar_partialTrace_isPlanar`.

## References

- R. Brauer, *On Algebras Which are Connected with the Semisimple Continuous Groups*, Ann. of Math.
  **38** (1937), 857–872 (DOI: 10.2307/1968843).
- H. Wenzl, *On the Structure of Brauer's Centralizer Algebras*, Ann. of Math. **128** (1988),
  173–193 (DOI: 10.2307/1971466).
- L. H. Kauffman and S. Lins, *Temperley–Lieb Recoupling Theory and Invariants of 3-Manifolds*,
  Princeton Univ. Press, 1994 (DOI: 10.1515/9781400882533).
-/

public section

open Equiv

namespace PaperLib

open TauCeti

namespace BrauerDiagram

open TauCeti.BrauerDiagram

/-! ### Partial trace and detached-loop indicator on `k + 1` strands -/

/-- Indicator (`0` or `1`) of whether closing the rightmost strand of `D : BrauerDiagram (k + 1)`
detaches a loop, equal to `1` iff `D` joins `Sum.inl (Fin.last k)` to `Sum.inr (Fin.last k)`. -/
@[expose]
def partialTraceLoop {k : ℕ} (D : BrauerDiagram (k + 1)) : ℕ :=
  if D.val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k) then 1 else 0

/-- Unfolding formula for `BrauerDiagram.partialTraceLoop`. -/
theorem partialTraceLoop_def {k : ℕ} (D : BrauerDiagram (k + 1)) :
    partialTraceLoop D = if D.val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k) then 1 else 0 :=
  rfl

/-- The partial-trace loop indicator is at most `1`. -/
theorem partialTraceLoop_le_one {k : ℕ} (D : BrauerDiagram (k + 1)) : partialTraceLoop D ≤ 1 := by
  rw [partialTraceLoop_def]; split_ifs <;> omega

/-- `partialTraceLoop D = 1` iff `D` joins `Sum.inl (Fin.last k)` to `Sum.inr (Fin.last k)`. -/
theorem partialTraceLoop_eq_one_iff {k : ℕ} {D : BrauerDiagram (k + 1)} :
    partialTraceLoop D = 1 ↔ D.val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k) := by
  rw [partialTraceLoop_def]; split_ifs with h <;> simp [h]

/-- `partialTraceLoop D = 0` iff `D` does not join `Sum.inl (Fin.last k)` to
`Sum.inr (Fin.last k)`. -/
theorem partialTraceLoop_eq_zero_iff {k : ℕ} {D : BrauerDiagram (k + 1)} :
    partialTraceLoop D = 0 ↔ D.val (Sum.inl (Fin.last k)) ≠ Sum.inr (Fin.last k) := by
  rw [partialTraceLoop_def]; split_ifs with h <;> simp [h]

private theorem map_castSucc_ne_last {k : ℕ} (x : Fin k ⊕ Fin k) :
    Sum.map Fin.castSucc Fin.castSucc x ≠ Sum.inl (Fin.last k) ∧
      Sum.map Fin.castSucc Fin.castSucc x ≠ Sum.inr (Fin.last k) := by
  rcases x with i | j <;> simp [Fin.castSucc_ne_last]

private theorem exists_last_or_map_castSucc {k : ℕ} (z : Fin (k + 1) ⊕ Fin (k + 1)) :
    z = Sum.inl (Fin.last k) ∨ z = Sum.inr (Fin.last k) ∨
      ∃ x : Fin k ⊕ Fin k, z = Sum.map Fin.castSucc Fin.castSucc x := by
  rcases z with i | j
  · exact i.lastCases (.inl rfl) fun i₀ ↦ .inr (.inr ⟨Sum.inl i₀, rfl⟩)
  · exact j.lastCases (.inr (.inl rfl)) fun j₀ ↦ .inr (.inr ⟨Sum.inr j₀, rfl⟩)

/-- Canonical equivalence between `Fin k ⊕ Fin k` and the boundary of a `(k + 1)`-strand diagram
with `Sum.inl (Fin.last k)` and `Sum.inr (Fin.last k)` deleted, via `Fin.castSucc`. -/
@[expose]
def partialTraceBoundaryEquiv (k : ℕ) :
    Fin k ⊕ Fin k ≃
      {x : Fin (k + 1) ⊕ Fin (k + 1) //
        x ≠ Sum.inl (Fin.last k) ∧ x ≠ Sum.inr (Fin.last k)} where
  toFun x := ⟨Sum.map Fin.castSucc Fin.castSucc x, by
    rcases x with i | j <;> simp [Fin.castSucc_ne_last]⟩
  invFun y := match y with
    | ⟨Sum.inl i, h⟩ => Sum.inl (i.castPred fun hi ↦ h.1 (congrArg Sum.inl hi))
    | ⟨Sum.inr j, h⟩ => Sum.inr (j.castPred fun hj ↦ h.2 (congrArg Sum.inr hj))
  left_inv x := by rcases x with i | j <;> simp
  right_inv y := by rcases y with ⟨i | j, h⟩ <;> simp

/-- Underlying boundary point of `partialTraceBoundaryEquiv k x`. -/
@[simp, grind =]
theorem coe_partialTraceBoundaryEquiv_apply (k : ℕ) (x : Fin k ⊕ Fin k) :
    (partialTraceBoundaryEquiv k x : Fin (k + 1) ⊕ Fin (k + 1)) =
      Sum.map Fin.castSucc Fin.castSucc x :=
  rfl

/-- Inverse of `partialTraceBoundaryEquiv` on an embedded boundary point. -/
@[simp, grind =]
theorem partialTraceBoundaryEquiv_symm_map (k : ℕ) (x : Fin k ⊕ Fin k)
    (hx : Sum.map Fin.castSucc Fin.castSucc x ≠ Sum.inl (Fin.last k) ∧
      Sum.map Fin.castSucc Fin.castSucc x ≠ Sum.inr (Fin.last k)) :
    (partialTraceBoundaryEquiv k).symm ⟨Sum.map Fin.castSucc Fin.castSucc x, hx⟩ = x :=
  (Equiv.symm_apply_eq _).mpr rfl

/-- Partial trace of `D : BrauerDiagram (k + 1)` on `k` strands, obtained by reconnecting
`Sum.inl (Fin.last k)` with `Sum.inr (Fin.last k)` and restricting along
`partialTraceBoundaryEquiv k`. -/
@[expose]
def partialTrace {k : ℕ} (D : BrauerDiagram (k + 1)) : BrauerDiagram k :=
  TauCeti.PerfectMatching.congr (partialTraceBoundaryEquiv k).symm
    ((D.reconnect (Sum.inl (Fin.last k)) (Sum.inr (Fin.last k))).restrict
      (TauCeti.PerfectMatching.reconnect_val_self Sum.inr_ne_inl))

/-- Unfolding formula for `BrauerDiagram.partialTrace`. -/
theorem partialTrace_def {k : ℕ} (D : BrauerDiagram (k + 1)) :
    partialTrace D =
      TauCeti.PerfectMatching.congr (partialTraceBoundaryEquiv k).symm
        ((D.reconnect (Sum.inl (Fin.last k)) (Sum.inr (Fin.last k))).restrict
          (TauCeti.PerfectMatching.reconnect_val_self Sum.inr_ne_inl)) :=
  rfl

/-- Explicit partner formula for `partialTrace D` on `x' = Sum.map Fin.castSucc Fin.castSucc x`. -/
theorem partialTrace_val_apply {k : ℕ} (D : BrauerDiagram (k + 1)) (x : Fin k ⊕ Fin k) :
    Sum.map Fin.castSucc Fin.castSucc ((partialTrace D).val x) =
      if D.val (Sum.map Fin.castSucc Fin.castSucc x) = Sum.inl (Fin.last k) then
        D.val (Sum.inr (Fin.last k))
      else if D.val (Sum.map Fin.castSucc Fin.castSucc x) = Sum.inr (Fin.last k) then
        D.val (Sum.inl (Fin.last k))
      else
        D.val (Sum.map Fin.castSucc Fin.castSucc x) := by
  have hrec : Sum.map Fin.castSucc Fin.castSucc ((partialTrace D).val x) =
      (D.reconnect (Sum.inl (Fin.last k)) (Sum.inr (Fin.last k))).val
        (Sum.map Fin.castSucc Fin.castSucc x) := by
    rw [← coe_partialTraceBoundaryEquiv_apply, partialTrace_def,
      TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      TauCeti.PerfectMatching.restrict_apply_coe, coe_partialTraceBoundaryEquiv_apply]
  rw [hrec]
  have hx' := map_castSucc_ne_last x
  by_cases h₁ : D.val (Sum.map Fin.castSucc Fin.castSucc x) = Sum.inl (Fin.last k)
  · rw [ite_eq_left h₁, ← D.apply_eq_of_apply_eq h₁]
    exact TauCeti.PerfectMatching.reconnect_val_val_self Sum.inr_ne_inl
  · rw [ite_eq_right h₁]
    by_cases h₂ : D.val (Sum.map Fin.castSucc Fin.castSucc x) = Sum.inr (Fin.last k)
    · rw [ite_eq_left h₂, ← D.apply_eq_of_apply_eq h₂]
      exact TauCeti.PerfectMatching.reconnect_val_val_right Sum.inr_ne_inl
    · rw [ite_eq_right h₂]
      exact TauCeti.PerfectMatching.reconnect_val_of_ne hx'.1 hx'.2
        (fun h ↦ h₁ (D.apply_eq_of_apply_eq h.symm))
        (fun h ↦ h₂ (D.apply_eq_of_apply_eq h.symm))

/-! ### Case-split characterization and reflection symmetry of partial trace -/

/-- When `D` joins `Sum.inl (Fin.last k)` to `Sum.inr (Fin.last k)`, `partialTrace D` acts on
every embedded boundary point `x : Fin k ⊕ Fin k` identically to `D`. -/
theorem partialTrace_val_of_eq {k : ℕ} {D : BrauerDiagram (k + 1)}
    (h : D.val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k)) (x : Fin k ⊕ Fin k) :
    Sum.map Fin.castSucc Fin.castSucc ((partialTrace D).val x) =
      D.val (Sum.map Fin.castSucc Fin.castSucc x) := by
  have hx := map_castSucc_ne_last x
  rw [partialTrace_val_apply,
    ite_eq_right fun h₁ ↦ hx.2 (by rw [← D.apply_eq_of_apply_eq h₁, h]),
    ite_eq_right fun h₂ ↦ hx.1 (D.val.injective (h₂.trans h.symm))]

/-- If `D` matches `Sum.inl (Fin.last k)` with `y₀` and `Sum.inr (Fin.last k)` with `y₁` in the
embedded `k`-strand boundary, then `partialTrace D` maps `y₀` to `y₁`. -/
theorem partialTrace_val_of_ne_left {k : ℕ} {D : BrauerDiagram (k + 1)} {y₀ y₁ : Fin k ⊕ Fin k}
    (hy₀ : D.val (Sum.inl (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₀)
    (hy₁ : D.val (Sum.inr (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₁) :
    (partialTrace D).val y₀ = y₁ :=
  (Sum.map_injective.mpr ⟨Fin.castSucc_injective k, Fin.castSucc_injective k⟩) <| by
    rw [partialTrace_val_apply, ite_eq_left (D.apply_eq_of_apply_eq hy₀), hy₁]

/-- If `D` matches `Sum.inl (Fin.last k)` with `y₀` and `Sum.inr (Fin.last k)` with `y₁` in the
embedded `k`-strand boundary, then `partialTrace D` maps `y₁` to `y₀`. -/
theorem partialTrace_val_of_ne_right {k : ℕ} {D : BrauerDiagram (k + 1)} {y₀ y₁ : Fin k ⊕ Fin k}
    (hy₀ : D.val (Sum.inl (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₀)
    (hy₁ : D.val (Sum.inr (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₁) :
    (partialTrace D).val y₁ = y₀ :=
  (partialTrace D).apply_eq_of_apply_eq (partialTrace_val_of_ne_left hy₀ hy₁)

/-- If `D` matches `Sum.inl (Fin.last k)` with `y₀` and `Sum.inr (Fin.last k)` with `y₁` in the
embedded `k`-strand boundary, then `partialTrace D` agrees with `D` on every `x` distinct from `y₀`
and `y₁`. -/
theorem partialTrace_val_of_ne_other {k : ℕ} {D : BrauerDiagram (k + 1)} {y₀ y₁ x : Fin k ⊕ Fin k}
    (hy₀ : D.val (Sum.inl (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₀)
    (hy₁ : D.val (Sum.inr (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₁)
    (hx₀ : x ≠ y₀) (hx₁ : x ≠ y₁) :
    Sum.map Fin.castSucc Fin.castSucc ((partialTrace D).val x) =
      D.val (Sum.map Fin.castSucc Fin.castSucc x) := by
  have hinj := Sum.map_injective.mpr ⟨Fin.castSucc_injective k, Fin.castSucc_injective k⟩
  rw [partialTrace_val_apply,
    ite_eq_right fun h₁ ↦ hx₀ (hinj ((D.apply_eq_of_apply_eq h₁).symm.trans hy₀)),
    ite_eq_right fun h₂ ↦ hx₁ (hinj ((D.apply_eq_of_apply_eq h₂).symm.trans hy₁))]

/-- When `D` does not join `Sum.inl (Fin.last k)` to `Sum.inr (Fin.last k)`, their partners in `D`
are distinct embedded boundary vertices `y₀ ≠ y₁` that `partialTrace D` pairs with each other while
acting as `D` on all remaining boundary points `x ∉ {y₀, y₁}`. -/
theorem exists_splice_endpoints_of_ne {k : ℕ} {D : BrauerDiagram (k + 1)}
    (h : D.val (Sum.inl (Fin.last k)) ≠ Sum.inr (Fin.last k)) :
    ∃ y₀ y₁ : Fin k ⊕ Fin k,
      D.val (Sum.inl (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₀ ∧
      D.val (Sum.inr (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₁ ∧
      y₀ ≠ y₁ ∧
      (partialTrace D).val y₀ = y₁ ∧
      (partialTrace D).val y₁ = y₀ ∧
      ∀ x : Fin k ⊕ Fin k, x ≠ y₀ → x ≠ y₁ →
        Sum.map Fin.castSucc Fin.castSucc ((partialTrace D).val x) =
          D.val (Sum.map Fin.castSucc Fin.castSucc x) := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin k ⊕ Fin k,
      D.val (Sum.inl (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₀ :=
    (exists_last_or_map_castSucc (D.val (Sum.inl (Fin.last k)))).resolve_left
      (D.apply_ne _) |>.resolve_left h
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Fin k ⊕ Fin k,
      D.val (Sum.inr (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₁ :=
    (exists_last_or_map_castSucc (D.val (Sum.inr (Fin.last k)))).resolve_left
      (fun h' ↦ h (D.apply_eq_of_apply_eq h')) |>.resolve_left (D.apply_ne _)
  refine ⟨y₀, y₁, hy₀, hy₁, ?_, partialTrace_val_of_ne_left hy₀ hy₁,
    partialTrace_val_of_ne_right hy₀ hy₁,
    fun x hx₀ hx₁ ↦ partialTrace_val_of_ne_other hy₀ hy₁ hx₀ hx₁⟩
  rintro rfl
  exact Sum.inl_ne_inr (D.val.injective (hy₀.trans hy₁.symm))

/-- Vertical reflection commutes with `partialTrace`. -/
@[simp, grind =]
theorem flip_partialTrace {k : ℕ} (D : BrauerDiagram (k + 1)) :
    (partialTrace D).flip = partialTrace D.flip := by
  have hswap : ∀ y : Fin k ⊕ Fin k,
      (Sum.map Fin.castSucc Fin.castSucc y).swap = Sum.map Fin.castSucc Fin.castSucc y.swap :=
    fun y ↦ by rcases y with i | j <;> rfl
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  apply Sum.map_injective.mpr ⟨Fin.castSucc_injective k, Fin.castSucc_injective k⟩
  rw [flip_val, ← hswap, partialTrace_val_apply D x.swap, partialTrace_val_apply D.flip x,
    flip_val, hswap, flip_val_inl, flip_val_inr]
  rcases _h : D.val (Sum.map Fin.castSucc Fin.castSucc x.swap) with i | j
  · by_cases hi : i = Fin.last k <;> simp [hi]
  · by_cases hj : j = Fin.last k <;> simp [hj]

/-- Vertical reflection preserves `partialTraceLoop`. -/
@[simp, grind =]
theorem partialTraceLoop_flip {k : ℕ} (D : BrauerDiagram (k + 1)) :
    partialTraceLoop D.flip = partialTraceLoop D := by
  rw [partialTraceLoop_def, partialTraceLoop_def, flip_val_inl]
  by_cases h : D.val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k)
  · simp [h, D.apply_eq_of_apply_eq h]
  · have h' : (D.val (Sum.inr (Fin.last k))).swap ≠ Sum.inr (Fin.last k) := fun h₁ ↦
      h (D.apply_eq_of_apply_eq (by simpa using congrArg Sum.swap h₁))
    simp [h, h']

/-! ### Iterated closure, tower bimodularity, Markov moves, and planarity preservation -/

section SnocStateSum

private theorem elim_snoc_map_castSucc {k : ℕ} {ι : Type*} (u v : Fin k → ι) (c : ι)
    (x : Fin k ⊕ Fin k) :
    Sum.elim (Fin.snoc u c) (Fin.snoc v c) (Sum.map Fin.castSucc Fin.castSucc x) =
      Sum.elim u v x := by
  rcases x with i | j <;> simp

/-- Detached-loop branch of the state-sum extension law at strand `k`: when `D` joins
`Sum.inl (Fin.last k)` to `Sum.inr (Fin.last k)`, for any `c : ι` the extended labelling
`Sum.elim (Fin.snoc u c) (Fin.snoc v c)` is constant on the arcs of `D` if and only if
`Sum.elim u v` is constant on the arcs of `partialTrace D`. -/
theorem isConstantOnArcs_snoc_iff_of_eq {k : ℕ} {ι : Type*} {D : BrauerDiagram (k + 1)}
    (hloop : D.val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k)) (u v : Fin k → ι) (c : ι) :
    D.IsConstantOnArcs (Sum.elim (Fin.snoc u c) (Fin.snoc v c)) ↔
      (partialTrace D).IsConstantOnArcs (Sum.elim u v) := by
  simp only [isConstantOnArcs_def]
  refine ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · simpa only [← partialTrace_val_of_eq hloop x, elim_snoc_map_castSucc] using
      h (Sum.map Fin.castSucc Fin.castSucc x)
  · rcases exists_last_or_map_castSucc z with rfl | rfl | ⟨x, rfl⟩
    · simp [hloop]
    · simp [D.apply_eq_of_apply_eq hloop]
    · simpa only [← partialTrace_val_of_eq hloop x, elim_snoc_map_castSucc] using h x

/-- Spliced-strand branch of the state-sum extension law in embedded coordinates: if `D` maps
`Sum.inl (Fin.last k)` to the embedded boundary point `y₀`, then
`Sum.elim (Fin.snoc u c) (Fin.snoc v c)` is constant on the arcs of `D` if and only if
`Sum.elim u v` is constant on the arcs of `partialTrace D` and `c = Sum.elim u v y₀`. -/
theorem isConstantOnArcs_snoc_iff_of_val_eq_map {k : ℕ} {ι : Type*} {D : BrauerDiagram (k + 1)}
    {y₀ : Fin k ⊕ Fin k}
    (hy₀ : D.val (Sum.inl (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₀)
    (u v : Fin k → ι) (c : ι) :
    D.IsConstantOnArcs (Sum.elim (Fin.snoc u c) (Fin.snoc v c)) ↔
      (partialTrace D).IsConstantOnArcs (Sum.elim u v) ∧ c = Sum.elim u v y₀ := by
  have hnoloop : D.val (Sum.inl (Fin.last k)) ≠ Sum.inr (Fin.last k) := by
    rw [hy₀]; exact (map_castSucc_ne_last y₀).2
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : Fin k ⊕ Fin k,
      D.val (Sum.inr (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₁ :=
    (exists_last_or_map_castSucc (D.val (Sum.inr (Fin.last k)))).resolve_left
      (fun h ↦ hnoloop (D.apply_eq_of_apply_eq h)) |>.resolve_left (D.apply_ne _)
  have hpt₀ := partialTrace_val_of_ne_left hy₀ hy₁
  have hpt₁ := partialTrace_val_of_ne_right hy₀ hy₁
  simp only [isConstantOnArcs_def]
  constructor
  · intro h
    have hc₀ : c = Sum.elim u v y₀ := by
      simpa [hy₀, elim_snoc_map_castSucc] using (h (Sum.inl (Fin.last k))).symm
    have hc₁ : c = Sum.elim u v y₁ := by
      simpa [hy₁, elim_snoc_map_castSucc] using (h (Sum.inr (Fin.last k))).symm
    refine ⟨fun x ↦ ?_, hc₀⟩
    rcases eq_or_ne x y₀ with rfl | hx₀
    · rw [hpt₀, ← hc₁, ← hc₀]
    · rcases eq_or_ne x y₁ with rfl | hx₁
      · rw [hpt₁, ← hc₀, ← hc₁]
      · simpa only [← partialTrace_val_of_ne_other hy₀ hy₁ hx₀ hx₁, elim_snoc_map_castSucc] using
          h (Sum.map Fin.castSucc Fin.castSucc x)
  · rintro ⟨hpt, rfl⟩ z
    have hy₁_eq : Sum.elim u v y₁ = Sum.elim u v y₀ := hpt₀ ▸ hpt y₀
    rcases exists_last_or_map_castSucc z with rfl | rfl | ⟨x, rfl⟩
    · simp [hy₀, elim_snoc_map_castSucc]
    · simp [hy₁, elim_snoc_map_castSucc, hy₁_eq]
    · rcases eq_or_ne x y₀ with rfl | hx₀
      · simp [D.apply_eq_of_apply_eq hy₀, elim_snoc_map_castSucc]
      · rcases eq_or_ne x y₁ with rfl | hx₁
        · simp [D.apply_eq_of_apply_eq hy₁, elim_snoc_map_castSucc, hy₁_eq]
        · simpa only [← partialTrace_val_of_ne_other hy₀ hy₁ hx₀ hx₁, elim_snoc_map_castSucc] using
            hpt x

/-- Spliced-strand branch of the state-sum extension law at strand `k`: when `D` does not join
`Sum.inl (Fin.last k)` to `Sum.inr (Fin.last k)`, `Sum.elim (Fin.snoc u c) (Fin.snoc v c)` is
constant on the arcs of `D` if and only if `Sum.elim u v` is constant on the arcs of
`partialTrace D` and `c` equals the `(u, v)`-label at `D.val (Sum.inl (Fin.last k))`. -/
theorem isConstantOnArcs_snoc_iff_of_ne {k : ℕ} {ι : Type*} {D : BrauerDiagram (k + 1)}
    (h : D.val (Sum.inl (Fin.last k)) ≠ Sum.inr (Fin.last k)) (u v : Fin k → ι) (c : ι) :
    D.IsConstantOnArcs (Sum.elim (Fin.snoc u c) (Fin.snoc v c)) ↔
      (partialTrace D).IsConstantOnArcs (Sum.elim u v) ∧
        c = Sum.elim u v ((partialTraceBoundaryEquiv k).symm
          ⟨D.val (Sum.inl (Fin.last k)), D.apply_ne _, h⟩) := by
  set y₀ : Fin k ⊕ Fin k :=
    (partialTraceBoundaryEquiv k).symm ⟨D.val (Sum.inl (Fin.last k)), D.apply_ne _, h⟩
  have hy₀ : D.val (Sum.inl (Fin.last k)) = Sum.map Fin.castSucc Fin.castSucc y₀ := by
    simp [y₀, ← coe_partialTraceBoundaryEquiv_apply]
  exact isConstantOnArcs_snoc_iff_of_val_eq_map hy₀ u v c

/-- State-sum extension characterization for `partialTrace`: over a nonempty label type `ι`,
`u, v : Fin k → ι` extend via some `c : ι` to an arc-constant labelling of `D` if and only if
`Sum.elim u v` is constant on the arcs of `partialTrace D`. -/
theorem exists_isConstantOnArcs_snoc_iff {k : ℕ} {ι : Type*} [Nonempty ι]
    (D : BrauerDiagram (k + 1)) (u v : Fin k → ι) :
    (∃ c : ι, D.IsConstantOnArcs (Sum.elim (Fin.snoc u c) (Fin.snoc v c))) ↔
      (partialTrace D).IsConstantOnArcs (Sum.elim u v) := by
  by_cases hloop : D.val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k)
  · simp [isConstantOnArcs_snoc_iff_of_eq hloop]
  · simp [isConstantOnArcs_snoc_iff_of_ne hloop]

/-- State-sum fiber cardinality for `partialTrace`: whenever `Sum.elim u v` is constant on the arcs
of `partialTrace D`, the number of extensions `c : ι` making
`Sum.elim (Fin.snoc u c) (Fin.snoc v c)` constant on the arcs of `D` is
`Nat.card ι ^ partialTraceLoop D`. -/
theorem natCard_isConstantOnArcs_snoc {k : ℕ} {ι : Type*} {D : BrauerDiagram (k + 1)}
    {u v : Fin k → ι} (h : (partialTrace D).IsConstantOnArcs (Sum.elim u v)) :
    Nat.card {c : ι // D.IsConstantOnArcs (Sum.elim (Fin.snoc u c) (Fin.snoc v c))} =
      Nat.card ι ^ partialTraceLoop D := by
  by_cases hloop : D.val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k)
  · rw [partialTraceLoop_eq_one_iff.mpr hloop, pow_one]
    exact Nat.card_congr
      ((Equiv.subtypeEquivRight fun c ↦ isConstantOnArcs_snoc_iff_of_eq hloop u v c).trans
        (Equiv.subtypeUnivEquiv fun _ ↦ h))
  · rw [partialTraceLoop_eq_zero_iff.mpr hloop, pow_zero]
    have : Unique {c : ι // D.IsConstantOnArcs (Sum.elim (Fin.snoc u c) (Fin.snoc v c))} :=
      { default := ⟨_, (isConstantOnArcs_snoc_iff_of_ne hloop u v _).mpr ⟨h, rfl⟩⟩
        uniq := fun c ↦ Subtype.ext ((isConstantOnArcs_snoc_iff_of_ne hloop u v c.1).mp c.2).2 }
    exact Nat.card_unique

/-- Iterated closure identity: taking the partial trace on the rightmost strand and then closing
the remaining `k` strands produces the same total loop count as closing `D` directly. -/
theorem closureLoopCount_partialTrace_add {k : ℕ} (D : BrauerDiagram (k + 1)) :
    closureLoopCount (partialTrace D) + partialTraceLoop D = closureLoopCount D := by
  apply Nat.pow_right_injective (le_refl 2); dsimp only
  rw [two_pow_closureLoopCount D]
  let e : (Σ u : {u : Fin k → Fin 2 // (partialTrace D).IsConstantOnArcs (Sum.elim u u)},
        {c : Fin 2 // D.IsConstantOnArcs (Sum.elim (Fin.snoc u.1 c) (Fin.snoc u.1 c))}) ≃
      {w : Fin (k + 1) → Fin 2 // D.IsConstantOnArcs (Sum.elim w w)} :=
    Equiv.ofBijective (fun q ↦ ⟨Fin.snoc q.1.1 q.2.1, q.2.2⟩)
      ⟨fun q₁ q₂ h ↦ by
        have hval := congrArg Subtype.val h
        have hu : q₁.1 = q₂.1 := Subtype.ext (by
          simpa only [Fin.init_snoc] using congrArg Fin.init hval)
        have hc : q₁.2.1 = q₂.2.1 := by
          simpa only [Fin.snoc_last] using congrArg (· (Fin.last k)) hval
        rcases q₁ with ⟨u₁, c₁, hc₁⟩
        rcases q₂ with ⟨u₂, c₂, hc₂⟩
        subst hu
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hc)),
      fun w ↦ by
        have hw : D.IsConstantOnArcs
            (Sum.elim (Fin.snoc (Fin.init w.1) (w.1 (Fin.last k)))
              (Fin.snoc (Fin.init w.1) (w.1 (Fin.last k)))) := by
          simpa only [Fin.snoc_init_self] using w.2
        exact ⟨⟨⟨Fin.init w.1, (exists_isConstantOnArcs_snoc_iff D _ _).mp ⟨_, hw⟩⟩,
          ⟨w.1 (Fin.last k), hw⟩⟩, Subtype.ext (Fin.snoc_init_self w.1)⟩⟩
  classical
  rw [Nat.card_congr e.symm, Nat.card_sigma,
    Finset.sum_congr rfl fun u _ ↦ natCard_isConstantOnArcs_snoc (ι := Fin 2) u.2,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← two_pow_closureLoopCount, Nat.card_fin, ← pow_add]

end SnocStateSum

/-- Partial trace is a left inverse to adjoining a vertical strand on the right. -/
@[simp, grind =]
theorem partialTrace_addStrand {k : ℕ} (D : BrauerDiagram k) :
    partialTrace (addStrand D) = D := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  apply Sum.map_injective.mpr ⟨Fin.castSucc_injective k, Fin.castSucc_injective k⟩
  rw [partialTrace_val_of_eq (addStrand_val_inl_last D)]
  rcases x with i | j <;> simp

/-- Adjoining a vertical strand on the right and taking the partial trace closes one loop. -/
@[simp, grind =]
theorem partialTraceLoop_addStrand {k : ℕ} (D : BrauerDiagram k) :
    partialTraceLoop (addStrand D) = 1 :=
  partialTraceLoop_eq_one_iff.mpr (addStrand_val_inl_last D)

section TowerBimodularity

private theorem isConstantOnArcs_addStrand_snoc_iff {k : ℕ} {ι : Type*}
    (A : BrauerDiagram k) (u v : Fin k → ι) (a b : ι) :
    (addStrand A).IsConstantOnArcs (Sum.elim (Fin.snoc u a) (Fin.snoc v b)) ↔
      A.IsConstantOnArcs (Sum.elim u v) ∧ a = b := by
  have hmap : ∀ y : Fin k ⊕ Fin k,
      Sum.elim (Fin.snoc u a) (Fin.snoc v b) (Sum.map Fin.castSucc Fin.castSucc y) =
        Sum.elim u v y := fun y ↦ by rcases y with i | j <;> simp
  simp only [isConstantOnArcs_def]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, by simpa using (h (Sum.inl (Fin.last k))).symm⟩, ?_⟩
  · rcases x with i | j
    · simpa [addStrand_val_inl_castSucc, hmap] using h (Sum.inl i.castSucc)
    · simpa [addStrand_val_inr_castSucc, hmap] using h (Sum.inr j.castSucc)
  · rintro ⟨hA, rfl⟩ z
    rcases exists_last_or_map_castSucc z with rfl | rfl | ⟨i | j, rfl⟩
    · simp
    · simp
    · simpa [addStrand_val_inl_castSucc, hmap] using hA (Sum.inl i)
    · simpa [addStrand_val_inr_castSucc, hmap] using hA (Sum.inr j)

private theorem isConstantOnArcs_composeDiagram_iff {k : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    (D₁ D₂ : BrauerDiagram k) (u v : Fin k → ι) :
    (composeDiagram D₁ D₂).IsConstantOnArcs (Sum.elim u v) ↔
      ∃ m : Fin k → ι,
        D₁.IsConstantOnArcs (Sum.elim m v) ∧ D₂.IsConstantOnArcs (Sum.elim u m) := by
  refine ⟨fun hC ↦ ?_, fun ⟨m, h₁, h₂⟩ ↦ h₁.composeDiagram h₂⟩
  have hpos : 0 < Nat.card {m : Fin k → ι //
      D₁.IsConstantOnArcs (Sum.elim m v) ∧ D₂.IsConstantOnArcs (Sum.elim u m)} := by
    rw [natCard_middleLabelling hC]; exact Nat.pow_pos Nat.card_pos
  obtain ⟨⟨m, hm⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨m, hm⟩

/-- Left tower bimodularity of `partialTrace`: stacking `addStrand A` above `D` and tracing out
the rightmost strand coincides with stacking `A` above `partialTrace D`. -/
theorem partialTrace_composeDiagram_addStrand_left {k : ℕ} (A : BrauerDiagram k)
    (D : BrauerDiagram (k + 1)) :
    partialTrace (composeDiagram (addStrand A) D) = composeDiagram A (partialTrace D) := by
  obtain ⟨ℓ, hℓ⟩ := exists_forall_isConstantOnArcs_iff_eq (ι := Fin (k + 1)) (by simp)
    (composeDiagram A (partialTrace D))
  have hℓ_elim : Sum.elim (ℓ ∘ Sum.inl) (ℓ ∘ Sum.inr) = ℓ := by ext (i | j) <;> rfl
  refine (hℓ _).mp ?_
  rw [← hℓ_elim, ← exists_isConstantOnArcs_snoc_iff]
  have hbase : (composeDiagram A (partialTrace D)).IsConstantOnArcs
      (Sum.elim (ℓ ∘ Sum.inl) (ℓ ∘ Sum.inr)) := hℓ_elim.symm ▸ (hℓ _).mpr rfl
  obtain ⟨m, hAm, hDm⟩ := (isConstantOnArcs_composeDiagram_iff A (partialTrace D) _ _).mp hbase
  obtain ⟨c, hc⟩ := (exists_isConstantOnArcs_snoc_iff D (ℓ ∘ Sum.inl) m).mpr hDm
  exact ⟨c,
    ((isConstantOnArcs_addStrand_snoc_iff A m (ℓ ∘ Sum.inr) c c).mpr ⟨hAm, rfl⟩).composeDiagram
      hc⟩

/-- Left loop-count conservation for `partialTrace`: when `addStrand A` is stacked above `D`, the
sum of the middle-loop count and the partial-trace loop indicator of the composite equals the sum
of the middle-loop count of `A` above `partialTrace D` and `partialTraceLoop D`. -/
theorem middleLoopCount_addStrand_left_add_partialTraceLoop {k : ℕ} (A : BrauerDiagram k)
    (D : BrauerDiagram (k + 1)) :
    middleLoopCount (addStrand A) D + partialTraceLoop (composeDiagram (addStrand A) D) =
      middleLoopCount A (partialTrace D) + partialTraceLoop D := by
  apply Nat.pow_right_injective (le_refl 2); dsimp only
  let u₀ : Fin k → Fin 2 := fun _ ↦ 0
  have hconst : ∀ G : BrauerDiagram k, G.IsConstantOnArcs (Sum.elim u₀ u₀) := fun G ↦
    (G.isConstantOnArcs_def _).mpr fun x ↦ by
      have hzero : ∀ y : Fin k ⊕ Fin k, Sum.elim u₀ u₀ y = 0 := fun y ↦ by rcases y <;> rfl
      rw [hzero, hzero]
  let T := {p : Fin 2 × (Fin (k + 1) → Fin 2) //
    (addStrand A).IsConstantOnArcs (Sum.elim p.2 (Fin.snoc u₀ p.1)) ∧
      D.IsConstantOnArcs (Sum.elim (Fin.snoc u₀ p.1) p.2)}
  have hway1 : Nat.card T =
      2 ^ (middleLoopCount (addStrand A) D +
        partialTraceLoop (composeDiagram (addStrand A) D)) := by
    let e₁ : T ≃
        Σ c : {c : Fin 2 // (composeDiagram (addStrand A) D).IsConstantOnArcs
            (Sum.elim (Fin.snoc u₀ c) (Fin.snoc u₀ c))},
          {w : Fin (k + 1) → Fin 2 //
            (addStrand A).IsConstantOnArcs (Sum.elim w (Fin.snoc u₀ c.1)) ∧
              D.IsConstantOnArcs (Sum.elim (Fin.snoc u₀ c.1) w)} :=
      { toFun := fun p ↦ ⟨⟨p.1.1, p.2.1.composeDiagram p.2.2⟩, ⟨p.1.2, p.2⟩⟩
        invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hptC : (partialTrace (composeDiagram (addStrand A) D)).IsConstantOnArcs
        (Sum.elim u₀ u₀) :=
      partialTrace_composeDiagram_addStrand_left A D ▸ hconst _
    classical
    rw [Nat.card_congr e₁, Nat.card_sigma,
      Finset.sum_congr rfl fun c _ ↦ natCard_middleLabelling (ι := Fin 2) c.2,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      natCard_isConstantOnArcs_snoc (ι := Fin 2) hptC, Nat.card_fin, ← pow_add, add_comm]
  have hway2 : Nat.card T = 2 ^ (middleLoopCount A (partialTrace D) + partialTraceLoop D) := by
    let e₂ : (Σ m : {m : Fin k → Fin 2 //
            A.IsConstantOnArcs (Sum.elim m u₀) ∧
              (partialTrace D).IsConstantOnArcs (Sum.elim u₀ m)},
          {c : Fin 2 // D.IsConstantOnArcs (Sum.elim (Fin.snoc u₀ c) (Fin.snoc m.1 c))}) ≃ T :=
      Equiv.ofBijective
        (fun q ↦ ⟨(q.2.1, Fin.snoc q.1.1 q.2.1),
          (isConstantOnArcs_addStrand_snoc_iff A _ _ _ _).mpr ⟨q.1.2.1, rfl⟩, q.2.2⟩)
        ⟨fun q₁ q₂ h ↦ by
          have hval := congrArg Subtype.val h
          have hc : q₁.2.1 = q₂.2.1 := congrArg Prod.fst hval
          have hm : q₁.1 = q₂.1 := Subtype.ext (by
            simpa only [Fin.init_snoc] using congrArg Fin.init (congrArg Prod.snd hval))
          rcases q₁ with ⟨m₁, c₁, hc₁⟩
          rcases q₂ with ⟨m₂, c₂, hc₂⟩
          subst hm
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext hc)),
        fun p ↦ by
          have hA' : (addStrand A).IsConstantOnArcs
              (Sum.elim (Fin.snoc (Fin.init p.1.2) (p.1.2 (Fin.last k)))
                (Fin.snoc u₀ p.1.1)) := by
            simpa only [Fin.snoc_init_self] using p.2.1
          obtain ⟨hAm, hdc⟩ := (isConstantOnArcs_addStrand_snoc_iff A _ _ _ _).mp hA'
          have hDc : D.IsConstantOnArcs
              (Sum.elim (Fin.snoc u₀ p.1.1) (Fin.snoc (Fin.init p.1.2) p.1.1)) := by
            have hD' : D.IsConstantOnArcs (Sum.elim (Fin.snoc u₀ p.1.1)
                (Fin.snoc (Fin.init p.1.2) (p.1.2 (Fin.last k)))) := by
              simpa only [Fin.snoc_init_self] using p.2.2
            rwa [hdc] at hD'
          exact ⟨⟨⟨Fin.init p.1.2, hAm,
            (exists_isConstantOnArcs_snoc_iff D u₀ (Fin.init p.1.2)).mp ⟨p.1.1, hDc⟩⟩,
            ⟨p.1.1, hDc⟩⟩,
            Subtype.ext (Prod.ext rfl (by dsimp only; rw [← hdc, Fin.snoc_init_self]))⟩⟩
    classical
    rw [Nat.card_congr e₂.symm, Nat.card_sigma,
      Finset.sum_congr rfl fun m _ ↦ natCard_isConstantOnArcs_snoc (ι := Fin 2) m.2.2,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      natCard_middleLabelling (ι := Fin 2) (hconst (composeDiagram A (partialTrace D))),
      Nat.card_fin, ← pow_add]
  rw [← hway1, hway2]

/-- Right tower bimodularity of `partialTrace`: stacking `D` above `addStrand B` and tracing out
the rightmost strand coincides with stacking `partialTrace D` above `B`. -/
theorem partialTrace_composeDiagram_addStrand_right {k : ℕ} (D : BrauerDiagram (k + 1))
    (B : BrauerDiagram k) :
    partialTrace (composeDiagram D (addStrand B)) = composeDiagram (partialTrace D) B := by
  apply flip_injective
  rw [flip_partialTrace, flip_composeDiagram, flip_addStrand,
    partialTrace_composeDiagram_addStrand_left, ← flip_partialTrace, ← flip_composeDiagram]

/-- Right loop-count conservation for `partialTrace`: when `D` is stacked above `addStrand B`, the
sum of the middle-loop count and the partial-trace loop indicator of the composite equals the sum
of the middle-loop count of `partialTrace D` above `B` and `partialTraceLoop D`. -/
theorem middleLoopCount_addStrand_right_add_partialTraceLoop {k : ℕ} (D : BrauerDiagram (k + 1))
    (B : BrauerDiagram k) :
    middleLoopCount D (addStrand B) + partialTraceLoop (composeDiagram D (addStrand B)) =
      middleLoopCount (partialTrace D) B + partialTraceLoop D := by
  have h := middleLoopCount_addStrand_left_add_partialTraceLoop B.flip D.flip
  rwa [← flip_addStrand, middleLoopCount_flip, ← flip_composeDiagram, partialTraceLoop_flip,
    ← flip_partialTrace, middleLoopCount_flip, partialTraceLoop_flip] at h

end TowerBimodularity

/-! ### Markov moves on generators and planarity preservation -/

/-- First Markov move for a cap-cup generator: tracing out the rightmost strand of
`capCup a.castSucc (Fin.last k)` pulls the bent strand straight into `permToBrauer 1`. -/
@[simp, grind =]
theorem partialTrace_capCup_last {k : ℕ} (a : Fin k) :
    partialTrace (capCup a.castSucc (Fin.last k)) = permToBrauer 1 := by
  have hne : a.castSucc ≠ Fin.last k := Fin.castSucc_ne_last a
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  apply Sum.map_injective.mpr ⟨Fin.castSucc_injective k, Fin.castSucc_injective k⟩
  rw [partialTrace_val_apply]
  rcases x with i | j
  · rcases eq_or_ne i a with rfl | hia
    · simp [capCup_val_inl_left hne, capCup_val_inr_right hne, Equiv.Perm.one_def]
    · simp [capCup_val_inl_of_ne ((Fin.castSucc_injective k).ne hia) (Fin.castSucc_ne_last i),
        Fin.castSucc_ne_last, Equiv.Perm.one_def]
  · rcases eq_or_ne j a with rfl | hja
    · simp [capCup_val_inr_left hne, capCup_val_inl_right hne, Equiv.Perm.one_def]
    · simp [capCup_val_inr_of_ne ((Fin.castSucc_injective k).ne hja) (Fin.castSucc_ne_last j),
        Fin.castSucc_ne_last, Equiv.Perm.one_def]

/-- Tracing out the rightmost strand of `capCup a.castSucc (Fin.last k)` closes no detached loop.
-/
@[simp, grind =]
theorem partialTraceLoop_capCup_last {k : ℕ} (a : Fin k) :
    partialTraceLoop (capCup a.castSucc (Fin.last k)) = 0 := by
  rw [partialTraceLoop_eq_zero_iff, capCup_val_inl_right (Fin.castSucc_ne_last a)]
  exact Sum.inl_ne_inr

/-- Markov stabilization move for a transposition generator: tracing out the rightmost strand of
`permToBrauer (Equiv.swap a.castSucc (Fin.last k))` untwists the crossing into `permToBrauer 1`. -/
@[simp, grind =]
theorem partialTrace_permToBrauer_swap_last {k : ℕ} (a : Fin k) :
    partialTrace (permToBrauer (Equiv.swap a.castSucc (Fin.last k))) = permToBrauer 1 := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  apply Sum.map_injective.mpr ⟨Fin.castSucc_injective k, Fin.castSucc_injective k⟩
  rw [partialTrace_val_apply]
  rcases x with i | j
  · rcases eq_or_ne i a with rfl | hia
    · simp [Equiv.Perm.one_def]
    · simp [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective k).ne hia)
        (Fin.castSucc_ne_last i), Fin.castSucc_ne_last, Equiv.Perm.one_def]
  · rcases eq_or_ne j a with rfl | hja
    · simp [Equiv.Perm.one_def]
    · simp [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective k).ne hja)
        (Fin.castSucc_ne_last j), Fin.castSucc_ne_last, Equiv.Perm.one_def]

/-- Tracing out the rightmost strand of `permToBrauer (Equiv.swap a.castSucc (Fin.last k))` closes
no detached loop. -/
@[simp, grind =]
theorem partialTraceLoop_permToBrauer_swap_last {k : ℕ} (a : Fin k) :
    partialTraceLoop (permToBrauer (Equiv.swap a.castSucc (Fin.last k))) = 0 := by
  rw [partialTraceLoop_eq_zero_iff, permToBrauer_val_inl, Equiv.swap_apply_right]
  exact Sum.inr_injective.ne (Fin.castSucc_ne_last a)

/-- Planarity is preserved under `partialTrace`: in the counterclockwise boundary numbering,
`Sum.inl (Fin.last k)` and `Sum.inr (Fin.last k)` occupy consecutive positions `k` and `k + 1`, so
`partialTrace D` corresponds to planar contraction `PlanarMatching.contract`. -/
theorem IsPlanar.partialTrace {k : ℕ} {D : BrauerDiagram (k + 1)} (hD : D.IsPlanar) :
    (partialTrace D).IsPlanar := by
  set e₁ := finSumFinRevEquiv (k + 1) (k + 1) ((k + 1) + (k + 1)) rfl
  set e₀ := finSumFinRevEquiv k k (k + k) rfl
  have hc : (k + 1) + (k + 1) = (k + k) + 2 := by omega
  let a₀ : Fin ((k + k) + 1) := ⟨k, by omega⟩
  let x : PlanarMatching ((k + 1) + (k + 1)) := (PlanarMatching.brauerDiagramEquiv (k + 1)).symm
    ⟨D, hD⟩
  let x' : PlanarMatching ((k + k) + 2) := PlanarMatching.cast hc x
  let w : PlanarMatching (k + k) := x'.contract a₀
  have hxval : ∀ z : Fin (k + 1) ⊕ Fin (k + 1),
      x'.1.val (Fin.cast hc (e₁ z)) = Fin.cast hc (e₁ (D.val z)) := fun z ↦ by
    rw [PlanarMatching.cast_apply_val_apply]
    have hx : (PlanarMatching.brauerDiagramEquiv (k + 1) x : BrauerDiagram (k + 1)) = D := by
      simp [x]
    rw [← hx, PlanarMatching.coe_brauerDiagramEquiv_apply, TauCeti.PerfectMatching.congr_val_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
  have ha_inl : Fin.cast hc (e₁ (Sum.inl (Fin.last k))) = a₀.castSucc := by ext; simp [e₁, a₀]
  have ha_inr : Fin.cast hc (e₁ (Sum.inr (Fin.last k))) = a₀.succ := by ext; simp [e₁, a₀]
  have hskip : ∀ y : Fin k ⊕ Fin k,
      a₀.castSucc.succAbove (a₀.succAbove (e₀ y)) =
        Fin.cast hc (e₁ (Sum.map Fin.castSucc Fin.castSucc y)) := fun y ↦ by
    rcases y with i | j
    · have hi := i.isLt
      rw [Fin.succAbove_of_castSucc_lt a₀ _ (by simp [Fin.lt_def, e₀, a₀, hi]),
        Fin.succAbove_of_castSucc_lt a₀.castSucc _ (by simp [Fin.lt_def, e₀, a₀, hi])]
      ext; simp [e₀, e₁]
    · have hj := j.isLt
      rw [Fin.succAbove_of_le_castSucc a₀ _ (by simp [Fin.le_def, e₀, a₀]),
        Fin.succAbove_of_le_castSucc a₀.castSucc _ (by
          simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, finSumFinRevEquiv_inr_val, e₀, a₀]
          omega)]
      ext
      simp only [Fin.val_succ, finSumFinRevEquiv_inr_val, Sum.map_inr, Fin.val_cast,
        Fin.val_castSucc, e₀, e₁]
      omega
  have heq : BrauerDiagram.partialTrace D = PlanarMatching.brauerDiagramEquiv k w := by
    refine Subtype.ext (Equiv.ext fun y ↦ ?_)
    apply Sum.map_injective.mpr ⟨Fin.castSucc_injective k, Fin.castSucc_injective k⟩
    apply e₁.injective
    apply (Fin.cast_injective hc)
    have hw : e₀ ((PlanarMatching.brauerDiagramEquiv k w : BrauerDiagram k).val y) =
        w.1.val (e₀ y) := by
      rw [PlanarMatching.coe_brauerDiagramEquiv_apply, TauCeti.PerfectMatching.congr_val_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply]
    have hcontract := PlanarMatching.succAbove_succAbove_contract_val x' a₀ (e₀ y)
    rw [← hskip ((PlanarMatching.brauerDiagramEquiv k w : BrauerDiagram k).val y), hw]
    change _ = a₀.castSucc.succAbove (a₀.succAbove ((x'.contract a₀).1.val (e₀ y)))
    rw [hcontract, hskip, ← ha_inl, ← ha_inr, hxval, hxval, hxval]
    simp only [(Fin.cast_injective hc).eq_iff, e₁.injective.eq_iff, partialTrace_val_apply]
    split_ifs <;> rfl
  rw [heq]
  exact (PlanarMatching.brauerDiagramEquiv k w).2

/-- Converse failure for `IsPlanar.partialTrace`: on two strands, the crossing diagram
`permToBrauer (Equiv.swap 0 1)` is non-planar, whereas its partial trace `permToBrauer 1` on one
strand is planar. -/
theorem exists_not_isPlanar_partialTrace_isPlanar :
    ∃ D : BrauerDiagram 2, ¬ D.IsPlanar ∧ (partialTrace D).IsPlanar := by
  refine ⟨permToBrauer (Equiv.swap 0 1), ?_, ?_⟩
  · rw [isPlanar_permToBrauer_iff]; decide
  · have hswap : Equiv.swap (0 : Fin 2) 1 = Equiv.swap (0 : Fin 1).castSucc (Fin.last 1) := rfl
    rw [hswap, partialTrace_permToBrauer_swap_last, isPlanar_permToBrauer_iff]

end BrauerDiagram

end PaperLib
