module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Topology.EMetricSpace.Component

/-!
# Diaz–Margolis Fixed-Point Alternative

This module formalizes the Diaz–Margolis fixed-point alternative (1968) for contractions on
complete extended metric spaces via `ContractingWith` and `TauCeti`'s metric and completeness
instances on clopen components `Metric.eball x ∞`: one finite step propagates to all later steps,
`edist x (J x) ≠ ⊤` makes `Metric.eball x ∞` forward-invariant, and in a complete space either all
steps equal `⊤` or all steps from some `n₀ > 0` onward are finite and `J^[n] x` converges to the
unique fixed point in `Metric.eball (J^[n₀] x) ∞`, with geometric tail and residual bounds, plus
two-component witnesses `TwoSheetedReal`, `twoSheetedFlip`, and `twoSheetedDelayed`.

## Main declarations

- `LipschitzWith.edist_iterate_succ_le_pow_sub`,
  `LipschitzWith.edist_iterate_succ_lt_top_of_lt_top`, `LipschitzWith.mapsTo_eball_top`,
  `ContractingWith.restrict_eball_top`, `ContractingWith.existsUnique_fixedPoint_eball_top`:
  step-finiteness propagation, forward invariance, and component contraction fixed point.
- `ContractingWith.diazMargolisIndex`, `ContractingWith.diazMargolisFixedPoint`,
  `ContractingWith.edist_iterate_diazMargolisFixedPoint_le`,
  `ContractingWith.diaz_margolis_alternative`, `ContractingWith.diaz_margolis_alternative_xor`:
  threshold index, component fixed point, tail geometric bound, and Diaz–Margolis dichotomy.
- `ContractingWith.toReal_edist_efixedPoint_le_div_of_edist_le`,
  `ContractingWith.dist_eball_top_le_div_of_edist_le`,
  `ContractingWith.exists_fixedPoint_of_edist_le`,
  `ContractingWith.existsUnique_fixedPoint_mem_eball_top`: initial-step (`n₀ = 0`) a priori bounds.
- `TwoSheetedReal`, `twoSheetedFlip`, `twoSheetedDelayed`, `twoSheetedHalve`: complete
  two-component extended metric space and contractions realizing the all-infinite branch, delayed
  finite-step convergence, and componentwise fixed-point multiplicity.
-/

@[expose] public section

open Filter Function Set
open scoped NNReal ENNReal Topology

namespace LipschitzWith
section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] {L : ℝ≥0} {J : X → X}

/-- Iterating `LipschitzWith L J` from index `m` to `n ≥ m` bounds the `n`-th step distance by
`(L : ℝ≥0∞) ^ (n - m) * edist (J^[m] x) (J^[m + 1] x)`. -/
theorem edist_iterate_succ_le_pow_sub (hJ : LipschitzWith L J) (x : X) {m n : ℕ} (hmn : m ≤ n) :
    edist (J^[n] x) (J^[n + 1] x) ≤ (L : ℝ≥0∞) ^ (n - m) * edist (J^[m] x) (J^[m + 1] x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hgeom := hJ.edist_iterate_succ_le_geometric (J^[m] x) k
  rw [← iterate_add_apply, ← iterate_add_apply] at hgeom
  have h1 : k + m = m + k := Nat.add_comm k m
  have h2 : k + 1 + m = m + k + 1 := by omega
  have hsub : m + k - m = k := by omega
  rw [h1, h2, ← iterate_succ_apply' J m x] at hgeom
  rw [hsub, mul_comm]
  exact hgeom

/-- Finite step distance at index `m` under `LipschitzWith L J` propagates to all `n ≥ m`. -/
theorem edist_iterate_succ_lt_top_of_lt_top (hJ : LipschitzWith L J) {x : X} {m n : ℕ}
    (hm : edist (J^[m] x) (J^[m + 1] x) < ⊤) (hmn : m ≤ n) :
    edist (J^[n] x) (J^[n + 1] x) < ⊤ :=
  (hJ.edist_iterate_succ_le_pow_sub x hmn).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hm)

/-- If `J` is `LipschitzWith L` and `edist x (J x) ≠ ⊤`, then `J` preserves `Metric.eball x ∞`. -/
theorem mapsTo_eball_top (hJ : LipschitzWith L J) {x : X} (hx : edist x (J x) ≠ ⊤) :
    MapsTo J (Metric.eball x ∞) (Metric.eball x ∞) := by
  intro y hy; rw [Metric.mem_eball] at hy ⊢
  refine (edist_triangle (J y) (J x) x).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact (hJ y x).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy)
  · rw [edist_comm]; exact hx.lt_top

end PseudoEMetricSpace
end LipschitzWith

namespace ContractingWith
section EMetricSpace

variable {X : Type*} [EMetricSpace X] {L : ℝ≥0} {J : X → X}

/-- Finite step distance at index `m` under `ContractingWith L J` propagates to all `n ≥ m`. -/
theorem edist_iterate_succ_lt_top_of_lt_top (hJ : ContractingWith L J) {x : X} {m n : ℕ}
    (hm : edist (J^[m] x) (J^[m + 1] x) < ⊤) (hmn : m ≤ n) :
    edist (J^[n] x) (J^[n + 1] x) < ⊤ :=
  hJ.toLipschitzWith.edist_iterate_succ_lt_top_of_lt_top hm hmn

/-- If `J` is `ContractingWith L` and `edist x (J x) ≠ ⊤`, then `J` preserves `Metric.eball x ∞`. -/
theorem mapsTo_eball_top (hJ : ContractingWith L J) {x : X} (hx : edist x (J x) ≠ ⊤) :
    MapsTo J (Metric.eball x ∞) (Metric.eball x ∞) :=
  hJ.toLipschitzWith.mapsTo_eball_top hx

/-- Restricting `J` to `Metric.eball x ∞` (when `edist x (J x) ≠ ⊤`) preserves `ContractingWith`. -/
theorem restrict_eball_top (hJ : ContractingWith L J) {x : X} (hx : edist x (J x) ≠ ⊤) :
    ContractingWith L
      ((hJ.mapsTo_eball_top hx).restrict J (Metric.eball x ∞) (Metric.eball x ∞)) :=
  hJ.restrict (hJ.mapsTo_eball_top hx)

variable (J) in
/-- Strictly positive threshold index `n₀` from which all subsequent step distances remain `< ⊤`. -/
noncomputable def diazMargolisIndex (x : X) (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    ℕ := Classical.choose hfin + 1

variable (J) in
/-- Explicit formula for `ContractingWith.diazMargolisIndex`. -/
theorem diazMargolisIndex_def (x : X) (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    diazMargolisIndex J x hfin = Classical.choose hfin + 1 := rfl

/-- The threshold index `ContractingWith.diazMargolisIndex` is strictly positive. -/
theorem diazMargolisIndex_pos {x : X} (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    0 < diazMargolisIndex J x hfin := Nat.succ_pos _

/-- Every step distance for `n ≥ diazMargolisIndex J x hfin` is strictly less than `⊤`. -/
theorem edist_iterate_succ_lt_top_of_ge_diazMargolisIndex (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) {n : ℕ}
    (hn : diazMargolisIndex J x hfin ≤ n) : edist (J^[n] x) (J^[n + 1] x) < ⊤ :=
  hJ.edist_iterate_succ_lt_top_of_lt_top (Classical.choose_spec hfin).lt_top
    ((Nat.le_succ _).trans hn)

/-- At `J^[diazMargolisIndex J x hfin] x`, the one-step extended distance under `J` is finite. -/
theorem edist_diazMargolisIndex_ne_top (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    edist (J^[diazMargolisIndex J x hfin] x) (J (J^[diazMargolisIndex J x hfin] x)) ≠ ⊤ := by
  rw [← iterate_succ_apply' J (diazMargolisIndex J x hfin) x]
  exact (hJ.edist_iterate_succ_lt_top_of_ge_diazMargolisIndex hfin le_rfl).ne

/-- A finite upper bound `edist (J x) x ≤ C` with `C : ℝ≥0` implies `edist x (J x) ≠ ⊤`. -/
theorem edist_ne_top_of_edist_symm_le {x : X} {C : ℝ≥0} (hC : edist (J x) x ≤ (C : ℝ≥0∞)) :
    edist x (J x) ≠ ⊤ := by
  rw [edist_comm]; exact (hC.trans_lt ENNReal.coe_lt_top).ne

section CompleteSpace

variable [CompleteSpace X]

/-- On a complete extended metric space, the restriction of `J` to `Metric.eball x ∞` (when
`edist x (J x) ≠ ⊤`) admits a unique fixed point in `Metric.eball x ∞`. -/
theorem existsUnique_fixedPoint_eball_top (hJ : ContractingWith L J) {x : X}
    (hx : edist x (J x) ≠ ⊤) :
    ∃! y : Metric.eball x ∞,
      IsFixedPt ((hJ.mapsTo_eball_top hx).restrict J (Metric.eball x ∞) (Metric.eball x ∞)) y := by
  have : Nonempty (Metric.eball x ∞) := ⟨⟨x, Metric.mem_eball_self ENNReal.coe_lt_top⟩⟩
  let f' := (hJ.mapsTo_eball_top hx).restrict J (Metric.eball x ∞) (Metric.eball x ∞)
  have hJ' : ContractingWith L f' := hJ.restrict_eball_top hx
  exact ⟨hJ'.fixedPoint f', hJ'.fixedPoint_isFixedPt, fun y hy ↦ hJ'.fixedPoint_unique hy⟩

/-- Any fixed point `y` of `J` with `edist x y < ⊤` equals `hJ.efixedPoint J x hx`. -/
theorem eq_efixedPoint_of_edist_lt_top_of_isFixedPt (hJ : ContractingWith L J) {x : X}
    (hx : edist x (J x) ≠ ⊤) {y : X} (hy_dist : edist x y < ⊤) (hy_fix : IsFixedPt J y) :
    y = hJ.efixedPoint J x hx := by
  refine (hJ.eq_or_edist_eq_top_of_fixedPoints hy_fix (hJ.efixedPoint_isFixedPt hx)).resolve_right
    (ne_of_lt ((edist_triangle y x (hJ.efixedPoint J x hx)).trans_lt ?_))
  rw [edist_comm y x]; exact ENNReal.add_lt_top.2 ⟨hy_dist, hJ.edist_efixedPoint_lt_top hx⟩

/-- Fixed points of `J` inside `Metric.eball x ∞` form `{hJ.efixedPoint J x hx}`. -/
theorem fixedPoints_inter_eball_top_eq_singleton (hJ : ContractingWith L J) {x : X}
    (hx : edist x (J x) ≠ ⊤) : fixedPoints J ∩ Metric.eball x ∞ = {hJ.efixedPoint J x hx} := by
  ext y; simp only [mem_inter_iff, mem_fixedPoints, Metric.mem_eball, mem_singleton_iff]
  refine ⟨fun ⟨hy_fix, hy_dist⟩ ↦ ?_, fun hy_eq ↦ ?_⟩
  · exact hJ.eq_efixedPoint_of_edist_lt_top_of_isFixedPt hx (edist_comm x y ▸ hy_dist) hy_fix
  · rw [hy_eq, edist_comm]; exact ⟨hJ.efixedPoint_isFixedPt hx, hJ.edist_efixedPoint_lt_top hx⟩

/-- Residual bound `edist y yStar ≤ edist (J y) y / (1 - L)` whenever `edist x y < ⊤`. -/
theorem edist_efixedPoint_le_of_edist_lt_top (hJ : ContractingWith L J) {x : X}
    (hx : edist x (J x) ≠ ⊤) {y : X} (hy_dist : edist x y < ⊤) :
    edist y (hJ.efixedPoint J x hx) ≤ edist (J y) y / (1 - (L : ℝ≥0∞)) := by
  have hy_ne : edist y (hJ.efixedPoint J x hx) ≠ ⊤ := by
    refine ne_of_lt ((edist_triangle y x (hJ.efixedPoint J x hx)).trans_lt ?_)
    rw [edist_comm y x]; exact ENNReal.add_lt_top.2 ⟨hy_dist, hJ.edist_efixedPoint_lt_top hx⟩
  rw [edist_comm (J y) y]; exact hJ.edist_le_of_fixedPoint hy_ne (hJ.efixedPoint_isFixedPt hx)

/-- Symmetric form of `ContractingWith.edist_efixedPoint_le_of_edist_lt_top`. -/
theorem edist_efixedPoint_le_of_edist_lt_top' (hJ : ContractingWith L J) {x : X}
    (hx : edist x (J x) ≠ ⊤) {y : X} (hy_dist : edist x y < ⊤) :
    edist y (hJ.efixedPoint J x hx) ≤ edist y (J y) / (1 - (L : ℝ≥0∞)) := by
  rw [edist_comm y (J y)]; exact hJ.edist_efixedPoint_le_of_edist_lt_top hx hy_dist

variable (J) in
/-- Unique fixed point of `J` in `Metric.eball (J^[diazMargolisIndex J x hfin] x) ∞`. -/
noncomputable def diazMargolisFixedPoint (hJ : ContractingWith L J) (x : X)
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) : X :=
  hJ.efixedPoint J (J^[diazMargolisIndex J x hfin] x) (hJ.edist_diazMargolisIndex_ne_top hfin)

variable (J) in
/-- Explicit definition of `ContractingWith.diazMargolisFixedPoint`. -/
theorem diazMargolisFixedPoint_def (hJ : ContractingWith L J) (x : X)
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    hJ.diazMargolisFixedPoint J x hfin =
      hJ.efixedPoint J (J^[diazMargolisIndex J x hfin] x)
        (hJ.edist_diazMargolisIndex_ne_top hfin) := rfl

/-- `ContractingWith.diazMargolisFixedPoint` is a fixed point of `J`. -/
@[simp] theorem diazMargolisFixedPoint_isFixedPt (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    IsFixedPt J (hJ.diazMargolisFixedPoint J x hfin) :=
  hJ.efixedPoint_isFixedPt (hJ.edist_diazMargolisIndex_ne_top hfin)

/-- Evaluating `J` at `ContractingWith.diazMargolisFixedPoint` returns it unchanged. -/
theorem apply_diazMargolisFixedPoint (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    J (hJ.diazMargolisFixedPoint J x hfin) = hJ.diazMargolisFixedPoint J x hfin :=
  hJ.diazMargolisFixedPoint_isFixedPt hfin

/-- The full Picard sequence `n ↦ J^[n] x` converges to `diazMargolisFixedPoint`. -/
theorem tendsto_iterate_diazMargolisFixedPoint (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    Tendsto (fun n ↦ J^[n] x) atTop (𝓝 (hJ.diazMargolisFixedPoint J x hfin)) := by
  rw [← tendsto_add_atTop_iff_nat (diazMargolisIndex J x hfin)]
  refine (hJ.tendsto_iterate_efixedPoint (hJ.edist_diazMargolisIndex_ne_top hfin)).congr fun k ↦ ?_
  exact (iterate_add_apply J k (diazMargolisIndex J x hfin) x).symm

/-- Distance from `J^[diazMargolisIndex J x hfin] x` to `diazMargolisFixedPoint` is finite. -/
theorem edist_diazMargolisFixedPoint_lt_top (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    edist (J^[diazMargolisIndex J x hfin] x) (hJ.diazMargolisFixedPoint J x hfin) < ⊤ :=
  hJ.edist_efixedPoint_lt_top (hJ.edist_diazMargolisIndex_ne_top hfin)

/-- `diazMargolisFixedPoint` belongs to `Metric.eball (J^[diazMargolisIndex J x hfin] x) ∞`. -/
theorem diazMargolisFixedPoint_mem_eball_top (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    hJ.diazMargolisFixedPoint J x hfin ∈ Metric.eball (J^[diazMargolisIndex J x hfin] x) ∞ := by
  rw [Metric.mem_eball, edist_comm]; exact hJ.edist_diazMargolisFixedPoint_lt_top hfin

/-- Uniqueness of `diazMargolisFixedPoint` among fixed points in its component. -/
theorem eq_diazMargolisFixedPoint_of_isFixedPt (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) {y : X}
    (hy_dist : edist (J^[diazMargolisIndex J x hfin] x) y < ⊤) (hy_fix : IsFixedPt J y) :
    y = hJ.diazMargolisFixedPoint J x hfin :=
  hJ.eq_efixedPoint_of_edist_lt_top_of_isFixedPt (hJ.edist_diazMargolisIndex_ne_top hfin)
    hy_dist hy_fix

/-- Fixed points of `J` in `Metric.eball (J^[diazMargolisIndex J x hfin] x) ∞` form a singleton. -/
theorem fixedPoints_inter_eball_top_diazMargolis_eq_singleton (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) :
    fixedPoints J ∩ Metric.eball (J^[diazMargolisIndex J x hfin] x) ∞ =
      {hJ.diazMargolisFixedPoint J x hfin} :=
  hJ.fixedPoints_inter_eball_top_eq_singleton (hJ.edist_diazMargolisIndex_ne_top hfin)

/-- Residual error estimate `edist y yStar ≤ edist (J y) y / (1 - L)` on the component. -/
theorem edist_diazMargolisFixedPoint_le (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) {y : X}
    (hy_dist : edist (J^[diazMargolisIndex J x hfin] x) y < ⊤) :
    edist y (hJ.diazMargolisFixedPoint J x hfin) ≤ edist (J y) y / (1 - (L : ℝ≥0∞)) :=
  hJ.edist_efixedPoint_le_of_edist_lt_top (hJ.edist_diazMargolisIndex_ne_top hfin) hy_dist

/-- Symmetric residual error estimate `edist y yStar ≤ edist y (J y) / (1 - L)`. -/
theorem edist_diazMargolisFixedPoint_le' (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) {y : X}
    (hy_dist : edist (J^[diazMargolisIndex J x hfin] x) y < ⊤) :
    edist y (hJ.diazMargolisFixedPoint J x hfin) ≤ edist y (J y) / (1 - (L : ℝ≥0∞)) :=
  hJ.edist_efixedPoint_le_of_edist_lt_top' (hJ.edist_diazMargolisIndex_ne_top hfin) hy_dist

/-- Tail geometric convergence estimate from `diazMargolisIndex J x hfin` onward. -/
theorem edist_iterate_diazMargolisFixedPoint_le (hJ : ContractingWith L J) {x : X}
    (hfin : ∃ m : ℕ, edist (J^[m] x) (J^[m + 1] x) ≠ ⊤) {n : ℕ}
    (hn : diazMargolisIndex J x hfin ≤ n) :
    edist (J^[n] x) (hJ.diazMargolisFixedPoint J x hfin) ≤
      edist (J^[diazMargolisIndex J x hfin] x) (J^[diazMargolisIndex J x hfin + 1] x) *
        (L : ℝ≥0∞) ^ (n - diazMargolisIndex J x hfin) / (1 - (L : ℝ≥0∞)) := by
  have hle := hJ.apriori_edist_iterate_efixedPoint_le (hJ.edist_diazMargolisIndex_ne_top hfin)
    (n - diazMargolisIndex J x hfin)
  rwa [← iterate_add_apply, Nat.sub_add_cancel hn,
    ← iterate_succ_apply' J (diazMargolisIndex J x hfin) x] at hle

/-- **Diaz–Margolis fixed-point theorem of the alternative**: on a complete extended metric space
`X`, for every contraction `J : X → X` with constant `L < 1` and every `x : X`, either all step
distances `edist (J^[n] x) (J^[n + 1] x)` equal `⊤`, or there exist `n₀ > 0` and a fixed point
`yStar` of `J` such that all steps from `n₀` onward are finite, `J^[n] x` converges to `yStar`,
`yStar` is the unique fixed point in `{y : X | edist (J^[n₀] x) y < ⊤}`, and
`edist y yStar ≤ edist (J y) y / (1 - L)` on that component. -/
theorem diaz_margolis_alternative (hJ : ContractingWith L J) (x : X) :
    (∀ n : ℕ, edist (J^[n] x) (J^[n + 1] x) = ⊤) ∨
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ yStar : X,
        (∀ n ≥ n₀, edist (J^[n] x) (J^[n + 1] x) < ⊤) ∧ IsFixedPt J yStar ∧
        Tendsto (fun n ↦ J^[n] x) atTop (𝓝 yStar) ∧ edist (J^[n₀] x) yStar < ⊤ ∧
        (∀ y : X, edist (J^[n₀] x) y < ⊤ → IsFixedPt J y → y = yStar) ∧
        (∀ y : X, edist (J^[n₀] x) y < ⊤ → edist y yStar ≤ edist (J y) y / (1 - (L : ℝ≥0∞))) := by
  by_cases hall : ∀ n : ℕ, edist (J^[n] x) (J^[n + 1] x) = ⊤
  · exact Or.inl hall
  · push Not at hall
    refine Or.inr ⟨diazMargolisIndex J x hall, diazMargolisIndex_pos hall,
      hJ.diazMargolisFixedPoint J x hall,
      fun n hn ↦ hJ.edist_iterate_succ_lt_top_of_ge_diazMargolisIndex hall hn,
      hJ.diazMargolisFixedPoint_isFixedPt hall, hJ.tendsto_iterate_diazMargolisFixedPoint hall,
      hJ.edist_diazMargolisFixedPoint_lt_top hall,
      fun y hy hfy ↦ hJ.eq_diazMargolisFixedPoint_of_isFixedPt hall hy hfy,
      fun y hy ↦ hJ.edist_diazMargolisFixedPoint_le hall hy⟩

/-- Exclusive-or (`Xor`) formulation of the **Diaz–Margolis fixed-point alternative**, including
the tail geometric convergence bound from `n₀` onward. -/
theorem diaz_margolis_alternative_xor (hJ : ContractingWith L J) (x : X) :
    Xor (∀ n : ℕ, edist (J^[n] x) (J^[n + 1] x) = ⊤)
      (∃ n₀ : ℕ, 0 < n₀ ∧ ∃ yStar : X,
        (∀ n ≥ n₀, edist (J^[n] x) (J^[n + 1] x) < ⊤) ∧ IsFixedPt J yStar ∧
        Tendsto (fun n ↦ J^[n] x) atTop (𝓝 yStar) ∧ edist (J^[n₀] x) yStar < ⊤ ∧
        (∀ y : X, edist (J^[n₀] x) y < ⊤ → IsFixedPt J y → y = yStar) ∧
        (∀ y : X, edist (J^[n₀] x) y < ⊤ → edist y yStar ≤ edist (J y) y / (1 - (L : ℝ≥0∞))) ∧
        ∀ n ≥ n₀, edist (J^[n] x) yStar ≤
          edist (J^[n₀] x) (J^[n₀ + 1] x) * (L : ℝ≥0∞) ^ (n - n₀) / (1 - (L : ℝ≥0∞))) := by
  by_cases hall : ∀ n : ℕ, edist (J^[n] x) (J^[n + 1] x) = ⊤
  · refine Or.inl ⟨hall, ?_⟩
    rintro ⟨n₀, -, -, hfin, -⟩
    exact (hfin n₀ le_rfl).ne (hall n₀)
  · push Not at hall
    refine Or.inr ⟨⟨diazMargolisIndex J x hall, diazMargolisIndex_pos hall,
      hJ.diazMargolisFixedPoint J x hall,
      fun n hn ↦ hJ.edist_iterate_succ_lt_top_of_ge_diazMargolisIndex hall hn,
      hJ.diazMargolisFixedPoint_isFixedPt hall, hJ.tendsto_iterate_diazMargolisFixedPoint hall,
      hJ.edist_diazMargolisFixedPoint_lt_top hall,
      fun y hy hfy ↦ hJ.eq_diazMargolisFixedPoint_of_isFixedPt hall hy hfy,
      fun y hy ↦ hJ.edist_diazMargolisFixedPoint_le hall hy,
      fun n hn ↦ hJ.edist_iterate_diazMargolisFixedPoint_le hall hn⟩, ?_⟩
    obtain ⟨m, hm⟩ := hall
    exact fun htop ↦ hm (htop m)

/-- Initial-step bound in `ℝ≥0∞`: `edist (J x) x ≤ C` implies `edist x yStar ≤ C / (1 - L)`. -/
theorem edist_efixedPoint_le_div_of_edist_le (hJ : ContractingWith L J) {x : X} {C : ℝ≥0}
    (hC : edist (J x) x ≤ (C : ℝ≥0∞)) :
    edist x (hJ.efixedPoint J x (edist_ne_top_of_edist_symm_le hC)) ≤
      (C : ℝ≥0∞) / (1 - (L : ℝ≥0∞)) := by
  refine (hJ.edist_efixedPoint_le (edist_ne_top_of_edist_symm_le hC)).trans ?_
  rw [edist_comm x (J x)]; exact ENNReal.div_le_div_right hC (1 - (L : ℝ≥0∞))

/-- Initial-step bound coerced from `ℝ≥0`: `edist x yStar ≤ ↑(C / (1 - L))`. -/
theorem edist_efixedPoint_le_coe_div_of_edist_le (hJ : ContractingWith L J) {x : X} {C : ℝ≥0}
    (hC : edist (J x) x ≤ (C : ℝ≥0∞)) :
    edist x (hJ.efixedPoint J x (edist_ne_top_of_edist_symm_le hC)) ≤
      ((C / (1 - L) : ℝ≥0) : ℝ≥0∞) := by
  have h1L : (1 : ℝ≥0) - L ≠ 0 := (tsub_pos_iff_lt.2 hJ.1).ne'
  rw [ENNReal.coe_div h1L, ENNReal.coe_sub, ENNReal.coe_one]
  exact hJ.edist_efixedPoint_le_div_of_edist_le hC

/-- Real-valued initial-step a priori bound: `(edist x yStar).toReal ≤ C / (1 - L)`. -/
theorem toReal_edist_efixedPoint_le_div_of_edist_le (hJ : ContractingWith L J) {x : X} {C : ℝ≥0}
    (hC : edist (J x) x ≤ (C : ℝ≥0∞)) :
    (edist x (hJ.efixedPoint J x (edist_ne_top_of_edist_symm_le hC))).toReal ≤
      (C : ℝ) / (1 - (L : ℝ)) := by
  have hle := hJ.edist_efixedPoint_le_coe_div_of_edist_le hC
  have htr := ENNReal.toReal_mono ENNReal.coe_ne_top hle
  rwa [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_sub hJ.1.le, NNReal.coe_one] at htr

/-- Immediate `n₀ = 0` specialization of the Diaz–Margolis alternative under `edist (J x) x ≤ C`. -/
theorem exists_fixedPoint_of_edist_le (hJ : ContractingWith L J) {x : X} {C : ℝ≥0}
    (hC : edist (J x) x ≤ (C : ℝ≥0∞)) :
    ∃ yStar : X, edist x yStar < ⊤ ∧ IsFixedPt J yStar ∧
      Tendsto (fun n ↦ J^[n] x) atTop (𝓝 yStar) ∧
      edist x yStar ≤ (C : ℝ≥0∞) / (1 - (L : ℝ≥0∞)) ∧
      (∀ y : X, edist x y < ⊤ → edist y yStar ≤ edist (J y) y / (1 - (L : ℝ≥0∞))) ∧
      ∀ y : X, edist x y < ⊤ → IsFixedPt J y → y = yStar := by
  have hx : edist x (J x) ≠ ⊤ := edist_ne_top_of_edist_symm_le hC
  refine ⟨hJ.efixedPoint J x hx, hJ.edist_efixedPoint_lt_top hx, hJ.efixedPoint_isFixedPt hx,
    hJ.tendsto_iterate_efixedPoint hx, hJ.edist_efixedPoint_le_div_of_edist_le hC,
    fun y hy ↦ hJ.edist_efixedPoint_le_of_edist_lt_top hx hy,
    fun y hy hfy ↦ hJ.eq_efixedPoint_of_edist_lt_top_of_isFixedPt hx hy hfy⟩

/-- If `edist x (J x) ≠ ⊤`, there is a unique point `yStar ∈ Metric.eball x ∞` fixed by `J`. -/
theorem existsUnique_fixedPoint_mem_eball_top (hJ : ContractingWith L J) {x : X}
    (hx : edist x (J x) ≠ ⊤) : ∃! yStar : X, yStar ∈ Metric.eball x ∞ ∧ IsFixedPt J yStar := by
  refine ⟨hJ.efixedPoint J x hx, ⟨?_, hJ.efixedPoint_isFixedPt hx⟩, ?_⟩
  · rw [Metric.mem_eball, edist_comm]; exact hJ.edist_efixedPoint_lt_top hx
  · rintro y ⟨hy_mem, hy_fix⟩
    rw [Metric.mem_eball, edist_comm] at hy_mem
    exact hJ.eq_efixedPoint_of_edist_lt_top_of_isFixedPt hx hy_mem hy_fix

end CompleteSpace

/-- Induced finite-metric initial-step bound on `Metric.eball x ∞`: if `edist (J x) x ≤ C` and
`yStar ∈ Metric.eball x ∞` is fixed by `J`, then `dist ⟨x, hx₀⟩ ⟨yStar, hy⟩ ≤ C / (1 - L)`. -/
theorem dist_eball_top_le_div_of_edist_le (hJ : ContractingWith L J) {x yStar : X} {C : ℝ≥0}
    (hC : edist (J x) x ≤ (C : ℝ≥0∞)) (hx₀ : x ∈ Metric.eball x ∞)
    (hy : yStar ∈ Metric.eball x ∞) (hfix : IsFixedPt J yStar) :
    dist (⟨x, hx₀⟩ : Metric.eball x ∞) ⟨yStar, hy⟩ ≤ (C : ℝ) / (1 - (L : ℝ)) := by
  have hy_dist : edist x yStar < ⊤ := by simpa only [Metric.mem_eball, edist_comm] using hy
  have h1L : (1 : ℝ≥0) - L ≠ 0 := (tsub_pos_iff_lt.2 hJ.1).ne'
  have hle : edist x yStar ≤ ((C / (1 - L) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div h1L, ENNReal.coe_sub, ENNReal.coe_one]
    exact (hJ.edist_le_of_fixedPoint hy_dist.ne hfix).trans
      (by rw [edist_comm x (J x)]; exact ENNReal.div_le_div_right hC (1 - (L : ℝ≥0∞)))
  rw [dist_edist, Subtype.edist_mk_mk]
  have htr := ENNReal.toReal_mono ENNReal.coe_ne_top hle
  rwa [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_sub hJ.1.le, NNReal.coe_one] at htr

end EMetricSpace
end ContractingWith

section TwoSheetedWitnesses

/-- Two-sheeted copy of `ℝ` (`Bool × ℝ`) with Euclidean distance within each sheet and `⊤` across
distinct sheets. -/
@[ext]
structure TwoSheetedReal where
  /-- Boolean sheet index separating the two finite-distance components. -/
  sheet : Bool
  /-- Real coordinate along the sheet. -/
  coord : ℝ

namespace TwoSheetedReal

/-- `TwoSheetedReal` is nontrivial since its two sheets are distinct. -/
instance instNontrivial : Nontrivial TwoSheetedReal :=
  ⟨⟨false, 0⟩, ⟨true, 0⟩, fun h ↦ Bool.false_ne_true (congrArg sheet h)⟩

/-- Extended metric space structure on `TwoSheetedReal`. -/
noncomputable instance instEMetricSpace : EMetricSpace TwoSheetedReal where
  edist p q := if p.sheet = q.sheet then edist p.coord q.coord else ⊤
  edist_self p := by simp
  edist_comm p q := by by_cases hs : p.sheet = q.sheet <;> simp [hs, eq_comm, edist_comm]
  edist_triangle p q r := by
    by_cases hpq : p.sheet = q.sheet <;> by_cases hqr : q.sheet = r.sheet <;>
      simp_all [edist_triangle]
  eq_of_edist_eq_zero {p q} h := by
    split_ifs at h with hs
    · exact TwoSheetedReal.ext hs (eq_of_edist_eq_zero h)
    · exact False.elim (ENNReal.top_ne_zero h)

/-- Explicit formula for the extended distance on `TwoSheetedReal`. -/
theorem edist_def (p q : TwoSheetedReal) :
    edist p q = if p.sheet = q.sheet then edist p.coord q.coord else ⊤ := rfl

/-- Extended distance between two points on the same sheet `b` equals `edist x y`. -/
@[simp, grind =] theorem edist_mk_same (b : Bool) (x y : ℝ) :
    edist (⟨b, x⟩ : TwoSheetedReal) ⟨b, y⟩ = edist x y := by simp [edist_def]

/-- Extended distance on the same sheet equals the extended distance of coordinates. -/
theorem edist_of_sheet_eq {p q : TwoSheetedReal} (h : p.sheet = q.sheet) :
    edist p q = edist p.coord q.coord := by simp [edist_def, h]

/-- Extended distance across distinct sheets is `⊤`. -/
theorem edist_of_sheet_ne {p q : TwoSheetedReal} (h : p.sheet ≠ q.sheet) :
    edist p q = ⊤ := by simp [edist_def, h]

/-- `TwoSheetedReal` is complete because Cauchy sequences stabilize in one sheet. -/
instance instCompleteSpace : CompleteSpace TwoSheetedReal := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := (EMetric.cauchySeq_iff.1 hu) 1 zero_lt_one
  have hsheet : ∀ n ≥ N, (u n).sheet = (u N).sheet := fun n hn ↦ by
    by_contra hne; exact not_top_lt (edist_of_sheet_ne hne ▸ hN n hn N le_rfl)
  have hcoord : CauchySeq (fun n ↦ (u n).coord) := EMetric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨M, hM⟩ := (EMetric.cauchySeq_iff.1 hu) ε hε
    refine ⟨max N M, fun m hm n hn ↦ ?_⟩
    have hms := (hsheet m (le_of_max_le_left hm)).trans (hsheet n (le_of_max_le_left hn)).symm
    rw [← edist_of_sheet_eq hms]
    exact hM m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcoord
  refine ⟨⟨(u N).sheet, a⟩, EMetric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := (EMetric.tendsto_atTop.1 ha) ε hε
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hs : (u n).sheet = (⟨(u N).sheet, a⟩ : TwoSheetedReal).sheet :=
    hsheet n (le_of_max_le_left hn)
  rw [edist_of_sheet_eq hs]; exact hM n (le_of_max_le_right hn)

end TwoSheetedReal

private lemma edist_half_coord_le (x y : ℝ) :
    edist (x / 2) (y / 2) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * edist x y := by
  have hdist : dist (x / 2) (y / 2) = (1 / 2 : ℝ) * dist x y := by
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]; norm_num; ring
  rw [edist_dist, edist_dist, hdist, ENNReal.ofReal_mul (by positivity)]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← NNReal.coe_one, ← NNReal.coe_ofNat, ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal]
  rw [hhalf]

/-- Sheet-flipping halving map `(b, x) ↦ (!b, x / 2)` on `TwoSheetedReal`. -/
noncomputable def twoSheetedFlip (p : TwoSheetedReal) : TwoSheetedReal := ⟨!p.sheet, p.coord / 2⟩

/-- Explicit formula for `twoSheetedFlip`. -/
theorem twoSheetedFlip_def (p : TwoSheetedReal) : twoSheetedFlip p = ⟨!p.sheet, p.coord / 2⟩ := rfl

/-- Sheet index of `twoSheetedFlip p`. -/
@[simp, grind =] theorem twoSheetedFlip_sheet (p : TwoSheetedReal) :
    (twoSheetedFlip p).sheet = !p.sheet := rfl

/-- Real coordinate of `twoSheetedFlip p`. -/
@[simp, grind =] theorem twoSheetedFlip_coord (p : TwoSheetedReal) :
    (twoSheetedFlip p).coord = p.coord / 2 := rfl

/-- `twoSheetedFlip` is a global contraction on `TwoSheetedReal` with constant `1 / 2`. -/
theorem contractingWith_twoSheetedFlip : ContractingWith (1 / 2) twoSheetedFlip := by
  refine ⟨by norm_num, fun p q ↦ ?_⟩
  by_cases hs : p.sheet = q.sheet
  · have hs' : (twoSheetedFlip p).sheet = (twoSheetedFlip q).sheet := by simp [hs]
    rw [TwoSheetedReal.edist_of_sheet_eq hs', TwoSheetedReal.edist_of_sheet_eq hs,
      twoSheetedFlip_coord, twoSheetedFlip_coord]
    exact edist_half_coord_le p.coord q.coord
  · have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
    rw [TwoSheetedReal.edist_of_sheet_ne hs, ENNReal.mul_top hhalf]; exact le_top

/-- Along every Picard orbit of `twoSheetedFlip`, every step has infinite extended distance `⊤`. -/
theorem edist_iterate_twoSheetedFlip_eq_top (p : TwoSheetedReal) (n : ℕ) :
    edist (twoSheetedFlip^[n] p) (twoSheetedFlip^[n + 1] p) = ⊤ := by
  rw [iterate_succ_apply']; refine TwoSheetedReal.edist_of_sheet_ne ?_
  rw [twoSheetedFlip_sheet]; cases (twoSheetedFlip^[n] p).sheet <;> decide

/-- `twoSheetedFlip` has no fixed points in `TwoSheetedReal`. -/
theorem fixedPoints_twoSheetedFlip_eq_empty : fixedPoints twoSheetedFlip = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro p hp
  have hs := congrArg TwoSheetedReal.sheet hp.eq
  rw [twoSheetedFlip_sheet] at hs; cases b : p.sheet <;> simp_all

/-- Sheet-collapsing halving map `(b, x) ↦ (true, x / 2)` on `TwoSheetedReal`. -/
noncomputable def twoSheetedDelayed (p : TwoSheetedReal) : TwoSheetedReal := ⟨true, p.coord / 2⟩

/-- Explicit formula for `twoSheetedDelayed`. -/
theorem twoSheetedDelayed_def (p : TwoSheetedReal) :
    twoSheetedDelayed p = ⟨true, p.coord / 2⟩ := rfl

/-- Sheet index of `twoSheetedDelayed p`. -/
@[simp, grind =] theorem twoSheetedDelayed_sheet (p : TwoSheetedReal) :
    (twoSheetedDelayed p).sheet = true := rfl

/-- Real coordinate of `twoSheetedDelayed p`. -/
@[simp, grind =] theorem twoSheetedDelayed_coord (p : TwoSheetedReal) :
    (twoSheetedDelayed p).coord = p.coord / 2 := rfl

/-- `twoSheetedDelayed` is a global contraction on `TwoSheetedReal` with constant `1 / 2`. -/
theorem contractingWith_twoSheetedDelayed : ContractingWith (1 / 2) twoSheetedDelayed := by
  refine ⟨by norm_num, fun p q ↦ ?_⟩
  have hs' : (twoSheetedDelayed p).sheet = (twoSheetedDelayed q).sheet := by simp
  rw [TwoSheetedReal.edist_of_sheet_eq hs', twoSheetedDelayed_coord, twoSheetedDelayed_coord]
  by_cases hs : p.sheet = q.sheet
  · rw [TwoSheetedReal.edist_of_sheet_eq hs]; exact edist_half_coord_le p.coord q.coord
  · have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
    rw [TwoSheetedReal.edist_of_sheet_ne hs, ENNReal.mul_top hhalf]; exact le_top

/-- Starting at `⟨false, 2⟩`, step `n = 0` of `twoSheetedDelayed` has extended distance `⊤`. -/
theorem edist_twoSheetedDelayed_zero_eq_top :
    edist (twoSheetedDelayed^[0] ⟨false, 2⟩) (twoSheetedDelayed^[1] ⟨false, 2⟩) = ⊤ :=
  TwoSheetedReal.edist_of_sheet_ne (by decide)

/-- Starting at `⟨false, 2⟩`, step `n = 1` of `twoSheetedDelayed` has extended distance `1 / 2`. -/
theorem edist_twoSheetedDelayed_one_eq_half :
    edist (twoSheetedDelayed^[1] ⟨false, 2⟩) (twoSheetedDelayed^[2] ⟨false, 2⟩) = 1 / 2 := by
  have h1 : twoSheetedDelayed ⟨false, 2⟩ = ⟨true, 1⟩ := by ext <;> norm_num [twoSheetedDelayed_def]
  have h2 : twoSheetedDelayed^[2] ⟨false, 2⟩ = ⟨true, 1 / 2⟩ := by
    rw [iterate_succ_apply' twoSheetedDelayed 1, iterate_one, h1]
    ext <;> norm_num [twoSheetedDelayed_def]
  rw [iterate_one, h1, h2, TwoSheetedReal.edist_mk_same, edist_dist, Real.dist_eq]
  have habs : |(1 : ℝ) - 1 / 2| = ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  rw [habs, ENNReal.ofReal_coe_nnreal]; simp

/-- From every starting point `p : TwoSheetedReal`, the Picard iterates of `twoSheetedDelayed`
converge to `⟨true, 0⟩`. -/
theorem tendsto_iterate_twoSheetedDelayed (p : TwoSheetedReal) :
    Tendsto (fun n ↦ twoSheetedDelayed^[n] p) atTop (𝓝 ⟨true, 0⟩) := by
  have hfin : ∃ m : ℕ, edist (twoSheetedDelayed^[m] p) (twoSheetedDelayed^[m + 1] p) ≠ ⊤ := by
    refine ⟨1, ?_⟩
    have hs : (twoSheetedDelayed^[1] p).sheet = (twoSheetedDelayed^[2] p).sheet := by
      rw [iterate_one, iterate_succ_apply' twoSheetedDelayed 1, twoSheetedDelayed_sheet,
        twoSheetedDelayed_sheet]
    rw [TwoSheetedReal.edist_of_sheet_eq hs]; exact edist_ne_top _ _
  have hfix : IsFixedPt twoSheetedDelayed ⟨true, 0⟩ := by ext <;> norm_num [twoSheetedDelayed_def]
  have hdist : edist (twoSheetedDelayed^[ContractingWith.diazMargolisIndex
      twoSheetedDelayed p hfin] p) ⟨true, 0⟩ < ⊤ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (ContractingWith.diazMargolisIndex_pos hfin).ne'
    rw [hk, iterate_succ_apply' twoSheetedDelayed k p,
      TwoSheetedReal.edist_of_sheet_eq (twoSheetedDelayed_sheet _)]
    exact edist_lt_top _ _
  rw [contractingWith_twoSheetedDelayed.eq_diazMargolisFixedPoint_of_isFixedPt hfin hdist hfix]
  exact contractingWith_twoSheetedDelayed.tendsto_iterate_diazMargolisFixedPoint hfin

/-- Sheet-preserving halving map `(b, x) ↦ (b, x / 2)` on `TwoSheetedReal`, realizing distinct
fixed points across distinct finite-distance components. -/
noncomputable def twoSheetedHalve (p : TwoSheetedReal) : TwoSheetedReal := ⟨p.sheet, p.coord / 2⟩

/-- Explicit formula for `twoSheetedHalve`. -/
theorem twoSheetedHalve_def (p : TwoSheetedReal) : twoSheetedHalve p = ⟨p.sheet, p.coord / 2⟩ := rfl

/-- Sheet index of `twoSheetedHalve p`. -/
@[simp, grind =] theorem twoSheetedHalve_sheet (p : TwoSheetedReal) :
    (twoSheetedHalve p).sheet = p.sheet := rfl

/-- Real coordinate of `twoSheetedHalve p`. -/
@[simp, grind =] theorem twoSheetedHalve_coord (p : TwoSheetedReal) :
    (twoSheetedHalve p).coord = p.coord / 2 := rfl

/-- `twoSheetedHalve` is a global contraction on `TwoSheetedReal` with constant `1 / 2`. -/
theorem contractingWith_twoSheetedHalve : ContractingWith (1 / 2) twoSheetedHalve := by
  refine ⟨by norm_num, fun p q ↦ ?_⟩
  by_cases hs : p.sheet = q.sheet
  · have hs' : (twoSheetedHalve p).sheet = (twoSheetedHalve q).sheet := by simp [hs]
    rw [TwoSheetedReal.edist_of_sheet_eq hs', TwoSheetedReal.edist_of_sheet_eq hs,
      twoSheetedHalve_coord, twoSheetedHalve_coord]
    exact edist_half_coord_le p.coord q.coord
  · have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
    rw [TwoSheetedReal.edist_of_sheet_ne hs, ENNReal.mul_top hhalf]; exact le_top

/-- `⟨false, 0⟩` is a fixed point of `twoSheetedHalve` in the `false` sheet. -/
theorem isFixedPt_twoSheetedHalve_false_zero : IsFixedPt twoSheetedHalve ⟨false, 0⟩ := by
  ext <;> norm_num [twoSheetedHalve_def]

/-- `⟨true, 0⟩` is a fixed point of `twoSheetedHalve` in the `true` sheet. -/
theorem isFixedPt_twoSheetedHalve_true_zero : IsFixedPt twoSheetedHalve ⟨true, 0⟩ := by
  ext <;> norm_num [twoSheetedHalve_def]

end TwoSheetedWitnesses
