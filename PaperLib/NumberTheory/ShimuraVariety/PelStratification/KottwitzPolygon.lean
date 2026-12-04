module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Analysis.Convex.Sequence.SlopeData.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.Sequence.Order

/-!
# Kottwitz Admissible Newton Polygons, Mazur's Inequality, and PEL Duality

This module develops the combinatorics of Newton-above-Hodge polygon dominance, Mazur
admissibility, Kottwitz admissible Newton sets, and PEL polarization duality on finite slope
tuples `Fin d → Γ` over ordered additive commutative monoids and groups, bridged directly to
`TauCeti.prefixSum` and `TauCeti.FiniteSlopeData`.

For a slope vector `ν : Fin d → Γ` of horizontal length `d`, its `k`-th cumulative height is
`TauCeti.prefixSum k ν`. The Newton-above-Hodge dominance order
`PaperLib.KottwitzPolygon.PolygonLE μ ν` requires `TauCeti.prefixSum k μ ≤ TauCeti.prefixSum k ν`
for every `k : ℕ` together with endpoint equality `TauCeti.prefixSum d μ = TauCeti.prefixSum d ν`.
Relative to a Hodge slope vector `μ`, the Kottwitz admissible set
`PaperLib.KottwitzPolygon.kottwitzSet μ` consists of all nondecreasing tuples `ν` dominating `μ`,
while `PaperLib.KottwitzPolygon.polarizedKottwitzSet μ c` imposes `c`-self-duality
`ν i + ν i.rev = c` under the PEL polarization involution `PaperLib.KottwitzPolygon.pelDual c`.

## Main declarations

- `PaperLib.KottwitzPolygon.PolygonLE`, `PaperLib.KottwitzPolygon.polygonLE_iff`,
  `PaperLib.KottwitzPolygon.polygonLE_iff_forall_le`: Newton-above-Hodge polygon dominance order
  on `Fin d → Γ` and its bounded prefix-sum plus total-sum characterization.
- `PaperLib.KottwitzPolygon.IsMazurAdmissible`, `PaperLib.KottwitzPolygon.kottwitzSet`: Mazur
  admissibility of a slope tuple relative to `μ` and the Kottwitz admissible Newton set `ℬ(μ)`.
- `PaperLib.KottwitzPolygon.pelDual`, `PaperLib.KottwitzPolygon.pelDualEquiv`,
  `PaperLib.KottwitzPolygon.IsPelSelfDual`, `PaperLib.KottwitzPolygon.polarizedKottwitzSet`:
  PEL reversed-complement polarization involution `i ↦ c - ν i.rev`, `c`-self-duality, and the
  polarized Kottwitz Newton set `ℬ_pol(μ, c)`.
- `PaperLib.KottwitzPolygon.Monotone.pelDual`: PEL duality preserves monotonicity of slope
  tuples.
- `PaperLib.KottwitzPolygon.unitaryHodgeVec`, `PaperLib.KottwitzPolygon.siegelHodgeVec`: minuscule
  unitary Hodge vector `μ_{r, s} : Fin (r + s) → ℚ` of signature `(r, s)` and genus-`g` Siegel
  Hodge vector `μ_{g, g} : Fin (g + g) → ℚ`.
- `PaperLib.KottwitzPolygon.PolygonLE.refl`, `PaperLib.KottwitzPolygon.PolygonLE.trans`,
  `PaperLib.KottwitzPolygon.PolygonLE.antisymm`, `PaperLib.KottwitzPolygon.anchoredPolygon`,
  `PaperLib.KottwitzPolygon.polygonLE_iff_heights_anchoredPolygon`: partial-order laws for
  `PolygonLE` and exact bridge to `TauCeti.FiniteSlopeData.heights`.
- `PaperLib.KottwitzPolygon.PolygonLE.first_le`, `PaperLib.KottwitzPolygon.PolygonLE.last_le`,
  `PaperLib.KottwitzPolygon.first_le_and_le_last_of_mem_kottwitzSet`,
  `PaperLib.KottwitzPolygon.self_mem_kottwitzSet`,
  `PaperLib.KottwitzPolygon.polygonLE_of_mem_kottwitzSet`: extreme slope bounds `[μ_0, μ_{d - 1}]`
  and unique ordinary minimum `μ ∈ ℬ(μ)`.
- `PaperLib.KottwitzPolygon.prefixSum_pelDual`, `PaperLib.KottwitzPolygon.polygonLE_pelDual_iff`,
  `PaperLib.KottwitzPolygon.mem_kottwitzSet_pelDual_iff`: prefix-sum identity and order invariance
  of PEL duality.
- `PaperLib.KottwitzPolygon.isoclinicVec`, `PaperLib.KottwitzPolygon.polygonLE_isoclinicVec`,
  `PaperLib.KottwitzPolygon.isoclinicVec_mem_kottwitzSet`,
  `PaperLib.KottwitzPolygon.isoclinicVec_mem_polarizedKottwitzSet`: constant-slope basic Newton
  polygon and its maximality in `ℬ(μ)` and `ℬ_pol(μ, c)`.
- `PaperLib.KottwitzPolygon.mem_kottwitzSet_unitaryHodgeVec_iff`,
  `PaperLib.KottwitzPolygon.mem_polarizedKottwitzSet_siegelHodgeVec_iff`,
  `PaperLib.KottwitzPolygon.mem_polarizedKottwitzSet_siegelHodgeVec_iff_of_pos`: explicit
  slope-bound and sum characterizations of unitary and Siegel admissibility.
- `PaperLib.KottwitzPolygon.siegelGenusTwoKlingenVec`,
  `PaperLib.KottwitzPolygon.siegelGenusTwoSupersingularVec`,
  `PaperLib.KottwitzPolygon.siegelGenusTwo_strict_chain`,
  `PaperLib.KottwitzPolygon.siegelGenusTwoOutOfRangeVec`,
  `PaperLib.KottwitzPolygon.siegelGenusTwoUnpolarizedVec`: genus-`2` Siegel ordinary, Klingen, and
  supersingular witnesses forming a strict `3`-element chain in `ℬ_pol(μ_{2, 2}, 1)`, paired with
  non-admissible and unpolarized negative witnesses.
-/

public section

open Finset

namespace PaperLib.KottwitzPolygon

private lemma card_filter_lt_eq {d k : ℕ} (hk : k ≤ d) :
    #{i : Fin d | i.val < k} = k := by
  have hmap : ({i : Fin d | i.val < k} : Finset (Fin d)) = univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, card_map, card_fin]

private lemma card_filter_not_lt_eq {d k : ℕ} (hk : k ≤ d) :
    #{i : Fin d | ¬ i.val < k} = d - k := by
  have htot := card_filter_add_card_filter_not (fun i : Fin d ↦ i.val < k) (s := univ)
  rw [card_fin, card_filter_lt_eq hk] at htot
  omega

/-! ### 1. Polygon dominance, Mazur admissibility, PEL duality, and unitary/Siegel Hodge vectors -/

section PreorderDefs

variable {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]

/-- Newton-above-Hodge polygon dominance on length-`d` slope tuples: every cumulative prefix sum
of `μ` is at most the corresponding cumulative prefix sum of `ν`, and the total heights at `d`
agree. -/
def PolygonLE (μ ν : Fin d → Γ) : Prop :=
  (∀ k : ℕ, TauCeti.prefixSum k μ ≤ TauCeti.prefixSum k ν) ∧
    TauCeti.prefixSum d μ = TauCeti.prefixSum d ν

/-- Propositional unfolding of `PaperLib.KottwitzPolygon.PolygonLE`. -/
theorem polygonLE_def (μ ν : Fin d → Γ) :
    PolygonLE μ ν =
      ((∀ k : ℕ, TauCeti.prefixSum k μ ≤ TauCeti.prefixSum k ν) ∧
        TauCeti.prefixSum d μ = TauCeti.prefixSum d ν) := by
  rw [PolygonLE]

/-- Characterization of `PaperLib.KottwitzPolygon.PolygonLE` by all cumulative prefix-sum
inequalities and equality at `d`. -/
@[grind =]
theorem polygonLE_iff {μ ν : Fin d → Γ} :
    PolygonLE μ ν ↔
      (∀ k : ℕ, TauCeti.prefixSum k μ ≤ TauCeti.prefixSum k ν) ∧
        TauCeti.prefixSum d μ = TauCeti.prefixSum d ν := by
  rw [PolygonLE]

/-- `PolygonLE μ ν` holds if and only if `TauCeti.prefixSum k μ ≤ TauCeti.prefixSum k ν` for all
`k ≤ d` and the full coordinate sums agree. -/
theorem polygonLE_iff_forall_le {μ ν : Fin d → Γ} :
    PolygonLE μ ν ↔
      (∀ k ≤ d, TauCeti.prefixSum k μ ≤ TauCeti.prefixSum k ν) ∧ ∑ i, μ i = ∑ i, ν i := by
  rw [polygonLE_iff, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl]
  refine ⟨fun ⟨hle, hsum⟩ ↦ ⟨fun k _ ↦ hle k, hsum⟩, fun ⟨hle, hsum⟩ ↦ ⟨fun k ↦ ?_, hsum⟩⟩
  rcases le_total k d with hk | hk
  · exact hle k hk
  · rw [TauCeti.prefixSum_of_le hk, TauCeti.prefixSum_of_le hk, hsum]

/-- Mazur admissibility of a slope tuple `ν` relative to a Hodge tuple `μ`: `ν` is nondecreasing
and lies above `μ` in the polygon dominance order. -/
def IsMazurAdmissible (μ ν : Fin d → Γ) : Prop :=
  Monotone ν ∧ PolygonLE μ ν

/-- Propositional unfolding of `PaperLib.KottwitzPolygon.IsMazurAdmissible`. -/
theorem isMazurAdmissible_def (μ ν : Fin d → Γ) :
    IsMazurAdmissible μ ν = (Monotone ν ∧ PolygonLE μ ν) := by
  rw [IsMazurAdmissible]

/-- Characterization of `PaperLib.KottwitzPolygon.IsMazurAdmissible` as monotonicity together
with `PolygonLE`. -/
@[simp, grind =]
theorem isMazurAdmissible_iff {μ ν : Fin d → Γ} :
    IsMazurAdmissible μ ν ↔ Monotone ν ∧ PolygonLE μ ν := by
  rw [IsMazurAdmissible]

/-- The Kottwitz admissible Newton set `ℬ(μ)` of nondecreasing tuples `ν : Fin d → Γ` dominating
`μ` in the polygon order. -/
def kottwitzSet (μ : Fin d → Γ) : Set (Fin d → Γ) :=
  {ν | IsMazurAdmissible μ ν}

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.kottwitzSet`. -/
theorem kottwitzSet_def (μ : Fin d → Γ) :
    kottwitzSet μ = {ν | IsMazurAdmissible μ ν} := by
  rw [kottwitzSet]

/-- Membership characterization for `PaperLib.KottwitzPolygon.kottwitzSet`. -/
@[simp, grind =]
theorem mem_kottwitzSet_iff {μ ν : Fin d → Γ} :
    ν ∈ kottwitzSet μ ↔ IsMazurAdmissible μ ν := by
  rw [kottwitzSet]
  rfl

end PreorderDefs

section PelDualDefs

variable {d : ℕ} {Γ : Type*} [AddCommGroup Γ]

/-- The PEL reversed-complement dual tuple of polarization weight `c`, sending index `i` to
`c - ν i.rev`. -/
def pelDual (c : Γ) (ν : Fin d → Γ) : Fin d → Γ :=
  fun i ↦ c - ν i.rev

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.pelDual`. -/
theorem pelDual_def (c : Γ) (ν : Fin d → Γ) :
    pelDual c ν = fun i ↦ c - ν i.rev := by
  rfl

/-- Evaluation of `PaperLib.KottwitzPolygon.pelDual c ν` at index `i`. -/
@[simp, grind =]
theorem pelDual_apply (c : Γ) (ν : Fin d → Γ) (i : Fin d) :
    pelDual c ν i = c - ν i.rev := by
  rw [pelDual_def]

/-- PEL `c`-self-duality of a tuple `ν : Fin d → Γ`, requiring `pelDual c ν = ν`. -/
def IsPelSelfDual (c : Γ) (ν : Fin d → Γ) : Prop :=
  pelDual c ν = ν

/-- Propositional unfolding of `PaperLib.KottwitzPolygon.IsPelSelfDual`. -/
theorem isPelSelfDual_def (c : Γ) (ν : Fin d → Γ) :
    IsPelSelfDual c ν = (pelDual c ν = ν) := by
  rw [IsPelSelfDual]

/-- Characterization of `PaperLib.KottwitzPolygon.IsPelSelfDual` as `pelDual c ν = ν`. -/
@[simp, grind =]
theorem isPelSelfDual_iff {c : Γ} {ν : Fin d → Γ} :
    IsPelSelfDual c ν ↔ pelDual c ν = ν := by
  rw [IsPelSelfDual]

/-- A tuple `ν : Fin d → Γ` is `c`-self-dual if and only if `ν i + ν i.rev = c` for every
`i : Fin d`. -/
theorem isPelSelfDual_iff_forall_add_rev {c : Γ} {ν : Fin d → Γ} :
    IsPelSelfDual c ν ↔ ∀ i : Fin d, ν i + ν i.rev = c := by
  rw [isPelSelfDual_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [pelDual_apply, sub_eq_iff_eq_add, eq_comm, add_comm]

/-- The polarized Kottwitz Newton set `ℬ_pol(μ, c)` consisting of `c`-self-dual Mazur-admissible
tuples relative to `μ`. -/
def polarizedKottwitzSet [Preorder Γ] (μ : Fin d → Γ) (c : Γ) : Set (Fin d → Γ) :=
  {ν | IsMazurAdmissible μ ν ∧ IsPelSelfDual c ν}

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.polarizedKottwitzSet`. -/
theorem polarizedKottwitzSet_def [Preorder Γ] (μ : Fin d → Γ) (c : Γ) :
    polarizedKottwitzSet μ c = {ν | IsMazurAdmissible μ ν ∧ IsPelSelfDual c ν} := by
  rw [polarizedKottwitzSet]

/-- Membership characterization for `PaperLib.KottwitzPolygon.polarizedKottwitzSet`. -/
@[simp, grind =]
theorem mem_polarizedKottwitzSet_iff [Preorder Γ] {μ ν : Fin d → Γ} {c : Γ} :
    ν ∈ polarizedKottwitzSet μ c ↔ IsMazurAdmissible μ ν ∧ IsPelSelfDual c ν := by
  rw [polarizedKottwitzSet]
  rfl

end PelDualDefs

section UnitaryAndSiegelDefs

/-- The minuscule unitary Hodge slope vector `μ_{r, s} : Fin (r + s) → ℚ` of signature `(r, s)` in
ascending convention: `r` slopes equal to `0` followed by `s` slopes equal to `1`. -/
def unitaryHodgeVec (r s : ℕ) : Fin (r + s) → ℚ :=
  fun i ↦ if i.val < r then 0 else 1

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.unitaryHodgeVec`. -/
theorem unitaryHodgeVec_def (r s : ℕ) :
    unitaryHodgeVec r s = fun i ↦ if i.val < r then 0 else 1 := by
  rfl

/-- Evaluation of `PaperLib.KottwitzPolygon.unitaryHodgeVec r s` at index `i`. -/
@[simp, grind =]
theorem unitaryHodgeVec_apply (r s : ℕ) (i : Fin (r + s)) :
    unitaryHodgeVec r s i = if i.val < r then 0 else 1 := by
  rw [unitaryHodgeVec_def]

/-- Below index `r`, `unitaryHodgeVec r s` has slope `0`. -/
theorem unitaryHodgeVec_of_lt {r s : ℕ} {i : Fin (r + s)} (hi : i.val < r) :
    unitaryHodgeVec r s i = 0 := by
  simp [hi]

/-- From index `r` onward, `unitaryHodgeVec r s` has slope `1`. -/
theorem unitaryHodgeVec_of_le {r s : ℕ} {i : Fin (r + s)} (hi : r ≤ i.val) :
    unitaryHodgeVec r s i = 1 := by
  simp [not_lt.mpr hi]

/-- The minuscule unitary Hodge vector `unitaryHodgeVec r s` is nondecreasing. -/
theorem monotone_unitaryHodgeVec (r s : ℕ) : Monotone (unitaryHodgeVec r s) := by
  intro i j hij
  simp only [unitaryHodgeVec_apply]
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · simp [hi, hj]
  · simp [hi, hj]
  · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) hj) hi
  · simp [hi, hj]

/-- The prefix sum of `unitaryHodgeVec r s` at `k` equals `((min k (r + s) - r : ℕ) : ℚ)`, which is
`0` for `k ≤ r` and `k - r` for `r ≤ k ≤ r + s`. -/
theorem prefixSum_unitaryHodgeVec (r s k : ℕ) :
    TauCeti.prefixSum k (unitaryHodgeVec r s) = ((min k (r + s) - r : ℕ) : ℚ) := by
  have hfn := TauCeti.prefixSum_eq_sum_range (n := r + s) k
    (fun n : ℕ ↦ if n < r then (0 : ℚ) else 1)
  rw [unitaryHodgeVec_def, hfn]
  set m := min k (r + s)
  rcases le_or_gt m r with hmr | hmr
  · rw [Nat.sub_eq_zero_of_le hmr, Nat.cast_zero]
    exact sum_eq_zero fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
      absurd (lt_of_lt_of_le (mem_range.mp hi) hmr) h
  · rw [← sum_range_add_sum_Ico _ hmr.le]
    have hleft : ∑ i ∈ range r, (if i < r then (0 : ℚ) else 1) = 0 :=
      sum_eq_zero fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (mem_range.mp hi) h
    have hright : ∑ i ∈ Ico r m, (if i < r then (0 : ℚ) else 1) = ((m - r : ℕ) : ℚ) := by
      calc
        ∑ i ∈ Ico r m, (if i < r then (0 : ℚ) else 1)
          = ∑ _i ∈ Ico r m, (1 : ℚ) :=
            sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
              absurd h (not_lt.mpr (mem_Ico.mp hi).1)
        _ = ((m - r : ℕ) : ℚ) := by simp
    rw [hleft, zero_add, hright]

/-- The total slope sum of `unitaryHodgeVec r s` equals `s`. -/
theorem sum_unitaryHodgeVec (r s : ℕ) : ∑ i, unitaryHodgeVec r s i = (s : ℚ) := by
  rw [← TauCeti.prefixSum_of_le le_rfl, prefixSum_unitaryHodgeVec, min_self,
    Nat.add_sub_cancel_left]

/-- The genus-`g` Siegel Hodge slope vector `μ_{g, g} : Fin (g + g) → ℚ`, consisting of `g` slopes
equal to `0` followed by `g` slopes equal to `1`. -/
def siegelHodgeVec (g : ℕ) : Fin (g + g) → ℚ :=
  unitaryHodgeVec g g

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.siegelHodgeVec`. -/
theorem siegelHodgeVec_def (g : ℕ) : siegelHodgeVec g = unitaryHodgeVec g g := by
  rw [siegelHodgeVec]

/-- The genus-`g` Siegel Hodge slope vector is nondecreasing. -/
theorem monotone_siegelHodgeVec (g : ℕ) : Monotone (siegelHodgeVec g) := by
  rw [siegelHodgeVec_def]
  exact monotone_unitaryHodgeVec g g

/-- The genus-`g` Siegel Hodge slope vector is `1`-self-dual. -/
theorem isPelSelfDual_siegelHodgeVec (g : ℕ) : IsPelSelfDual 1 (siegelHodgeVec g) := by
  rw [isPelSelfDual_iff_forall_add_rev]
  intro i
  simp only [siegelHodgeVec_def, unitaryHodgeVec_apply, Fin.val_rev]
  have hi_lt : i.val < g + g := i.isLt
  by_cases hi : i.val < g <;> by_cases hrev : g + g - (i.val + 1) < g
  · omega
  · simp [hi, hrev]
  · simp [hi, hrev]
  · omega

end UnitaryAndSiegelDefs

/-! ### 2. Partial order structure, `FiniteSlopeData` bridge, and endpoint bounds -/

section OrderAndBridge

/-- Reflexivity of `PolygonLE`. -/
theorem PolygonLE.refl {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ] (μ : Fin d → Γ) :
    PolygonLE μ μ :=
  polygonLE_iff.mpr ⟨fun _ ↦ le_rfl, rfl⟩

/-- Transitivity of `PolygonLE`. -/
theorem PolygonLE.trans {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    {μ ν ρ : Fin d → Γ} (hμν : PolygonLE μ ν) (hνρ : PolygonLE ν ρ) :
    PolygonLE μ ρ := by
  rw [polygonLE_iff] at hμν hνρ ⊢
  exact ⟨fun k ↦ (hμν.1 k).trans (hνρ.1 k), hμν.2.trans hνρ.2⟩

/-- Antisymmetry of `PolygonLE` over a partially ordered left-cancellative additive commutative
monoid. -/
theorem PolygonLE.antisymm {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsLeftCancelAdd Γ] {μ ν : Fin d → Γ} (hμν : PolygonLE μ ν) (hνμ : PolygonLE ν μ) :
    μ = ν := by
  rw [polygonLE_iff] at hμν hνμ
  exact TauCeti.eq_of_forall_prefixSum_eq fun k ↦ le_antisymm (hμν.1 k) (hνμ.1 k)

/-- The `TauCeti.FiniteSlopeData` presentation of a nondecreasing slope tuple `ν : Fin d → Γ`
anchored at `(0, 0)` on `[0, d]`. -/
def anchoredPolygon {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    (ν : Fin d → Γ) (hν : Monotone ν) : TauCeti.FiniteSlopeData Γ :=
  ⟨0, 0, d, ν, hν⟩

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.anchoredPolygon`. -/
theorem anchoredPolygon_def {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    (ν : Fin d → Γ) (hν : Monotone ν) :
    anchoredPolygon ν hν = ⟨0, 0, d, ν, hν⟩ := by
  rw [anchoredPolygon]

/-- The starting abscissa of `anchoredPolygon ν hν` is `0`. -/
@[simp]
theorem anchoredPolygon_start {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    (ν : Fin d → Γ) (hν : Monotone ν) : (anchoredPolygon ν hν).start = 0 := by
  rw [anchoredPolygon]

/-- The initial height of `anchoredPolygon ν hν` is `0`. -/
@[simp]
theorem anchoredPolygon_initialHeight {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    (ν : Fin d → Γ) (hν : Monotone ν) : (anchoredPolygon ν hν).initialHeight = 0 := by
  rw [anchoredPolygon]

/-- The horizontal length of `anchoredPolygon ν hν` is `d`. -/
@[simp]
theorem anchoredPolygon_length {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    (ν : Fin d → Γ) (hν : Monotone ν) : (anchoredPolygon ν hν).length = d := by
  rw [anchoredPolygon]

/-- The slope sequence of `anchoredPolygon ν hν` recovers `ν` along `anchoredPolygon_length`. -/
@[simp]
theorem anchoredPolygon_slope {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    (ν : Fin d → Γ) (hν : Monotone ν) (i : Fin (anchoredPolygon ν hν).length) :
    (anchoredPolygon ν hν).slope i = ν (i.cast (anchoredPolygon_length ν hν)) := by
  rfl

/-- Bridge to `TauCeti.FiniteSlopeData.heights`: for nondecreasing tuples `μ, ν : Fin d → Γ`,
`PolygonLE μ ν` holds if and only if the anchored convex height sequence of `μ` lies pointwise
below that of `ν` and agrees with it at the right endpoint `d`. -/
theorem polygonLE_iff_heights_anchoredPolygon {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    [IsOrderedCancelAddMonoid Γ] {μ ν : Fin d → Γ} (hμ : Monotone μ) (hν : Monotone ν) :
    PolygonLE μ ν ↔
      (anchoredPolygon μ hμ).heights ≤ (anchoredPolygon ν hν).heights ∧
        (anchoredPolygon μ hμ).heights d = (anchoredPolygon ν hν).heights d := by
  rw [polygonLE_iff, anchoredPolygon_def, anchoredPolygon_def]
  have hle := TauCeti.FiniteSlopeData.heights_le_heights_iff
    (d := ⟨0, 0, d, μ, hμ⟩) (e := ⟨0, 0, d, ν, hν⟩) rfl rfl rfl
  have hdμ : (⟨0, 0, d, μ, hμ⟩ : TauCeti.FiniteSlopeData Γ).heights d =
      ((TauCeti.prefixSum d μ : Γ) : WithTop Γ) := by
    simpa using (⟨0, 0, d, μ, hμ⟩ : TauCeti.FiniteSlopeData Γ).heights_start_add (k := d) le_rfl
  have hdν : (⟨0, 0, d, ν, hν⟩ : TauCeti.FiniteSlopeData Γ).heights d =
      ((TauCeti.prefixSum d ν : Γ) : WithTop Γ) := by
    simpa using (⟨0, 0, d, ν, hν⟩ : TauCeti.FiniteSlopeData Γ).heights_start_add (k := d) le_rfl
  rw [hle, hdμ, hdν, WithTop.coe_inj]

/-- Lower extreme coordinate bound: if `PolygonLE μ ν` and `0 < d`, then `μ 0 ≤ ν 0`. -/
theorem PolygonLE.first_le {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    {μ ν : Fin d → Γ} (h : PolygonLE μ ν) (hd : 0 < d) :
    μ ⟨0, hd⟩ ≤ ν ⟨0, hd⟩ := by
  have h1 := (polygonLE_iff.mp h).1 1
  rwa [TauCeti.prefixSum_succ hd, TauCeti.prefixSum_succ hd, TauCeti.prefixSum_zero,
    TauCeti.prefixSum_zero, zero_add, zero_add] at h1

/-- Upper extreme coordinate bound: if `PolygonLE μ ν` and `0 < d`, then
`ν (d - 1) ≤ μ (d - 1)`. -/
theorem PolygonLE.last_le {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    [IsOrderedCancelAddMonoid Γ] {μ ν : Fin d → Γ} (h : PolygonLE μ ν) (hd : 0 < d) :
    ν ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≤ μ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  rcases polygonLE_iff.mp h with ⟨hle, hend⟩
  have hlt : d - 1 < d := Nat.sub_lt hd zero_lt_one
  have hsucc : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hsum : TauCeti.prefixSum (d - 1 + 1) ν = TauCeti.prefixSum (d - 1 + 1) μ := by
    rw [hsucc, hend.symm]
  rw [TauCeti.prefixSum_succ hlt, TauCeti.prefixSum_succ hlt] at hsum
  have hprev : TauCeti.prefixSum (d - 1) μ ≤ TauCeti.prefixSum (d - 1) ν := hle (d - 1)
  exact le_of_add_le_add_left (a := TauCeti.prefixSum (d - 1) ν) <| by
    calc
      TauCeti.prefixSum (d - 1) ν + ν ⟨d - 1, hlt⟩
        = TauCeti.prefixSum (d - 1) μ + μ ⟨d - 1, hlt⟩ := hsum
      _ ≤ TauCeti.prefixSum (d - 1) ν + μ ⟨d - 1, hlt⟩ :=
        add_le_add_left hprev (μ ⟨d - 1, hlt⟩)

/-- Every Mazur-admissible tuple `ν ∈ kottwitzSet μ` has all coordinates bounded in the closed
interval `[μ_0, μ_{d - 1}]` whenever `0 < d`. -/
theorem first_le_and_le_last_of_mem_kottwitzSet {d : ℕ} {Γ : Type*} [AddCommMonoid Γ]
    [Preorder Γ] [IsOrderedCancelAddMonoid Γ] {μ ν : Fin d → Γ}
    (hν : ν ∈ kottwitzSet μ) (hd : 0 < d) (i : Fin d) :
    μ ⟨0, hd⟩ ≤ ν i ∧ ν i ≤ μ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  rw [mem_kottwitzSet_iff, isMazurAdmissible_iff] at hν
  rcases hν with ⟨hmono, hpol⟩
  have h0 : (⟨0, hd⟩ : Fin d) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hlast : i ≤ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := Fin.mk_le_mk.mpr (by omega)
  exact ⟨(hpol.first_le hd).trans (hmono h0), (hmono hlast).trans (hpol.last_le hd)⟩

/-- Any nondecreasing Hodge vector `μ` belongs to its Kottwitz admissible set `kottwitzSet μ`
(representing the ordinary Newton polygon). -/
theorem self_mem_kottwitzSet {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    {μ : Fin d → Γ} (hμ : Monotone μ) : μ ∈ kottwitzSet μ := by
  rw [mem_kottwitzSet_iff, isMazurAdmissible_iff]
  exact ⟨hμ, PolygonLE.refl μ⟩

/-- The Hodge vector `μ` is a lower bound under `PolygonLE` for every `ν ∈ kottwitzSet μ`. -/
theorem polygonLE_of_mem_kottwitzSet {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    {μ ν : Fin d → Γ} (hν : ν ∈ kottwitzSet μ) : PolygonLE μ ν :=
  (isMazurAdmissible_iff.mp (mem_kottwitzSet_iff.mp hν)).2

/-- A nondecreasing `c`-self-dual Hodge vector `μ` belongs to `polarizedKottwitzSet μ c`. -/
theorem self_mem_polarizedKottwitzSet {d : ℕ} {Γ : Type*} [AddCommGroup Γ] [Preorder Γ]
    {μ : Fin d → Γ} {c : Γ} (hμ : Monotone μ) (hdual : IsPelSelfDual c μ) :
    μ ∈ polarizedKottwitzSet μ c := by
  rw [mem_polarizedKottwitzSet_iff]
  exact ⟨mem_kottwitzSet_iff.mp (self_mem_kottwitzSet hμ), hdual⟩

/-- The Hodge vector `μ` is a lower bound under `PolygonLE` for every
`ν ∈ polarizedKottwitzSet μ c`. -/
theorem polygonLE_of_mem_polarizedKottwitzSet {d : ℕ} {Γ : Type*} [AddCommGroup Γ] [Preorder Γ]
    {μ ν : Fin d → Γ} {c : Γ} (hν : ν ∈ polarizedKottwitzSet μ c) : PolygonLE μ ν :=
  (isMazurAdmissible_iff.mp (mem_polarizedKottwitzSet_iff.mp hν).1).2

end OrderAndBridge

/-! ### 3. PEL polarization involution, basic isoclinic maximum, and Unitary/Siegel criteria -/

section PelDualityInvolution

variable {d : ℕ} {Γ : Type*} [AddCommGroup Γ]

/-- The PEL duality map `pelDual c` is an involution on `Fin d → Γ`. -/
@[simp]
theorem pelDual_pelDual (c : Γ) (ν : Fin d → Γ) : pelDual c (pelDual c ν) = ν := by
  ext i
  simp

/-- The PEL polarization involution bundled as an equivalence `(Fin d → Γ) ≃ (Fin d → Γ)`. -/
def pelDualEquiv (d : ℕ) (c : Γ) : (Fin d → Γ) ≃ (Fin d → Γ) where
  toFun := pelDual c
  invFun := pelDual c
  left_inv := pelDual_pelDual c
  right_inv := pelDual_pelDual c

/-- Forward application of `PaperLib.KottwitzPolygon.pelDualEquiv`. -/
@[simp]
theorem pelDualEquiv_apply (d : ℕ) (c : Γ) (ν : Fin d → Γ) :
    pelDualEquiv d c ν = pelDual c ν := by
  rw [pelDualEquiv]
  rfl

/-- Inverse application of `PaperLib.KottwitzPolygon.pelDualEquiv`. -/
@[simp]
theorem pelDualEquiv_symm_apply (d : ℕ) (c : Γ) (ν : Fin d → Γ) :
    (pelDualEquiv d c).symm ν = pelDual c ν := by
  rw [pelDualEquiv]
  rfl

/-- PEL duality preserves monotonicity of slope tuples. -/
theorem Monotone.pelDual [Preorder Γ] [IsOrderedAddMonoid Γ]
    {ν : Fin d → Γ} (hν : Monotone ν) (c : Γ) : Monotone (pelDual c ν) := by
  intro i j hij
  simp only [pelDual_apply]
  exact sub_le_sub_left (hν (Fin.rev_le_rev.mpr hij)) c

/-- Exact prefix-sum formula for the PEL dual tuple: for `k ≤ d`,
`S_k(ν^∨_c) = k • c - (S_d(ν) - S_{d - k}(ν))`. -/
theorem prefixSum_pelDual {k : ℕ} (hk : k ≤ d) (c : Γ) (ν : Fin d → Γ) :
    TauCeti.prefixSum k (pelDual c ν) =
      k • c - (TauCeti.prefixSum d ν - TauCeti.prefixSum (d - k) ν) := by
  have hrev_sum :
      (∑ i : Fin d with i.val < k, ν i.rev) =
        TauCeti.prefixSum d ν - TauCeti.prefixSum (d - k) ν := by
    have hbij :
        (∑ i : Fin d with i.val < k, ν i.rev) =
          ∑ j : Fin d with ¬ j.val < d - k, ν j := by
      refine sum_bij (fun i _ ↦ i.rev) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_univ, true_and, Fin.val_rev] at hi ⊢
        have hi' : i.val < d := i.isLt
        omega
      · intro i₁ _ i₂ _ h
        exact Fin.rev_injective h
      · intro j hj
        refine ⟨j.rev, ?_, Fin.rev_rev j⟩
        simp only [mem_filter, mem_univ, true_and, Fin.val_rev] at hj ⊢
        have hj' : j.val < d := j.isLt
        omega
      · intro _ _
        rfl
    have hpart := sum_filter_add_sum_filter_not univ (fun j : Fin d ↦ j.val < d - k) ν
    rw [← TauCeti.prefixSum_def, ← TauCeti.prefixSum_of_le (k := d) le_rfl] at hpart
    rw [hbij]
    exact eq_sub_of_add_eq' hpart
  rw [TauCeti.prefixSum_def]
  simp only [pelDual_apply, sum_sub_distrib, sum_const, card_filter_lt_eq hk, hrev_sum]

/-- PEL duality preserves and reflects the polygon dominance order `PolygonLE`. -/
theorem polygonLE_pelDual_iff [Preorder Γ] [IsOrderedAddMonoid Γ]
    {μ ν : Fin d → Γ} (c : Γ) :
    PolygonLE (pelDual c μ) (pelDual c ν) ↔ PolygonLE μ ν := by
  have forward : ∀ {x y : Fin d → Γ}, PolygonLE x y → PolygonLE (pelDual c x) (pelDual c y) := by
    intro x y hxy
    rcases polygonLE_iff.mp hxy with ⟨hle, hend⟩
    rw [polygonLE_iff_forall_le]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [prefixSum_pelDual hk, prefixSum_pelDual hk, hend]
      exact sub_le_sub_left (sub_le_sub_left (hle (d - k)) (TauCeti.prefixSum d y)) (k • c)
    · rw [← TauCeti.prefixSum_of_le (k := d) le_rfl, ← TauCeti.prefixSum_of_le (k := d) le_rfl,
        prefixSum_pelDual le_rfl, prefixSum_pelDual le_rfl, Nat.sub_self, TauCeti.prefixSum_zero,
        TauCeti.prefixSum_zero, sub_zero, sub_zero, hend]
  exact ⟨fun h ↦ by simpa using forward h, forward⟩

/-- When `μ` is `c`-self-dual, `pelDual c ν` belongs to `kottwitzSet μ` if and only if `ν` belongs
to `kottwitzSet μ`. -/
theorem mem_kottwitzSet_pelDual_iff [Preorder Γ] [IsOrderedAddMonoid Γ]
    {μ ν : Fin d → Γ} {c : Γ} (hμ : IsPelSelfDual c μ) :
    pelDual c ν ∈ kottwitzSet μ ↔ ν ∈ kottwitzSet μ := by
  simp only [mem_kottwitzSet_iff, isMazurAdmissible_iff]
  have hμeq : pelDual c μ = μ := isPelSelfDual_iff.mp hμ
  refine ⟨fun ⟨hmono, hpol⟩ ↦ ?_, fun ⟨hmono, hpol⟩ ↦ ?_⟩
  · have hmono' : Monotone ν := by simpa using Monotone.pelDual hmono c
    rw [← hμeq] at hpol
    exact ⟨hmono', (polygonLE_pelDual_iff c).mp hpol⟩
  · refine ⟨Monotone.pelDual hmono c, ?_⟩
    rw [← hμeq]
    exact (polygonLE_pelDual_iff c).mpr hpol

end PelDualityInvolution

section IsoclinicMaximum

/-- The constant-slope (isoclinic) tuple `(γ, …, γ) : Fin d → Γ`. -/
def isoclinicVec (d : ℕ) {Γ : Type*} (γ : Γ) : Fin d → Γ :=
  fun _ ↦ γ

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.isoclinicVec`. -/
theorem isoclinicVec_def (d : ℕ) {Γ : Type*} (γ : Γ) :
    isoclinicVec d γ = fun _ ↦ γ := by
  rfl

/-- Evaluation of `PaperLib.KottwitzPolygon.isoclinicVec d γ` at any index `i`. -/
@[simp, grind =]
theorem isoclinicVec_apply (d : ℕ) {Γ : Type*} (γ : Γ) (i : Fin d) :
    isoclinicVec d γ i = γ := by
  rw [isoclinicVec_def]

/-- Every constant-slope tuple is nondecreasing. -/
theorem monotone_isoclinicVec (d : ℕ) {Γ : Type*} [Preorder Γ] (γ : Γ) :
    Monotone (isoclinicVec d γ) := by
  rw [isoclinicVec_def]
  exact monotone_const

/-- The `k`-th prefix sum of `isoclinicVec d γ` equals `min k d • γ`. -/
@[simp]
theorem prefixSum_isoclinicVec {d : ℕ} {Γ : Type*} [AddCommMonoid Γ] (k : ℕ) (γ : Γ) :
    TauCeti.prefixSum k (isoclinicVec d γ) = min k d • γ := by
  have hfn := TauCeti.prefixSum_eq_sum_range (n := d) k (fun _ : ℕ ↦ γ)
  rw [isoclinicVec_def, hfn, sum_const, card_range]

/-- The total slope sum of `isoclinicVec d γ` equals `d • γ`. -/
theorem sum_isoclinicVec (d : ℕ) {Γ : Type*} [AddCommMonoid Γ] (γ : Γ) :
    ∑ i, isoclinicVec d γ i = d • γ := by
  simp

/-- **Basic isoclinic upper bound.** Over a linearly ordered additive commutative group, every
nondecreasing tuple `ν : Fin d → Γ` of total height `TauCeti.prefixSum d ν = d • γ` lies below the
constant-slope tuple `isoclinicVec d γ` in `PolygonLE`. -/
theorem polygonLE_isoclinicVec {d : ℕ} {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {ν : Fin d → Γ} {γ : Γ}
    (hν : Monotone ν) (hsum : TauCeti.prefixSum d ν = d • γ) :
    PolygonLE ν (isoclinicVec d γ) := by
  rw [polygonLE_iff_forall_le]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [prefixSum_isoclinicVec, min_eq_left hk]
    rcases eq_or_ne d 0 with rfl | hd0
    · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simp
    · set A : Finset (Fin d) := univ.filter (fun i : Fin d ↦ i.val < k)
      set B : Finset (Fin d) := univ.filter (fun j : Fin d ↦ ¬ j.val < k)
      have hcardA : #A = k := card_filter_lt_eq hk
      have hcardB : #B = d - k := card_filter_not_lt_eq hk
      have hsumAB : ∑ i ∈ A, ν i + ∑ j ∈ B, ν j = d • γ := by
        have hpart := sum_filter_add_sum_filter_not univ (fun i : Fin d ↦ i.val < k) ν
        rwa [← TauCeti.prefixSum_of_le (k := d) le_rfl, hsum] at hpart
      have hcross : (d - k) • ∑ i ∈ A, ν i ≤ k • ∑ j ∈ B, ν j := by
        calc
          (d - k) • ∑ i ∈ A, ν i
            = ∑ _j ∈ B, ∑ i ∈ A, ν i := by rw [sum_const, hcardB]
          _ = ∑ i ∈ A, ∑ _j ∈ B, ν i := sum_comm
          _ ≤ ∑ i ∈ A, ∑ j ∈ B, ν j := by
            refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ hν ?_
            simp only [A, B, mem_filter, mem_univ, true_and, not_lt] at hi hj
            exact Fin.mk_le_mk.mpr (hi.le.trans hj)
          _ = ∑ _i ∈ A, ∑ j ∈ B, ν j := rfl
          _ = k • ∑ j ∈ B, ν j := by rw [sum_const, hcardA]
      have hmul : d • ∑ i ∈ A, ν i ≤ d • (k • γ) := by
        calc
          d • ∑ i ∈ A, ν i
            = (k + (d - k)) • ∑ i ∈ A, ν i := by rw [Nat.add_sub_of_le hk]
          _ = k • ∑ i ∈ A, ν i + (d - k) • ∑ i ∈ A, ν i := add_nsmul _ _ _
          _ ≤ k • ∑ i ∈ A, ν i + k • ∑ j ∈ B, ν j :=
            add_le_add_right hcross (k • ∑ i ∈ A, ν i)
          _ = k • (∑ i ∈ A, ν i + ∑ j ∈ B, ν j) := (nsmul_add _ _ _).symm
          _ = k • (d • γ) := by rw [hsumAB]
          _ = d • (k • γ) := by rw [← mul_nsmul, mul_comm, mul_nsmul]
      rw [TauCeti.prefixSum_def]
      exact le_of_nsmul_le_nsmul_right hd0 hmul
  · rw [← TauCeti.prefixSum_of_le (k := d) le_rfl, hsum, sum_isoclinicVec]

/-- Sum-form variant of `polygonLE_isoclinicVec`: if `Monotone ν` and `∑ i, ν i = d • γ`, then
`PolygonLE ν (isoclinicVec d γ)`. -/
theorem polygonLE_isoclinicVec_of_sum_eq {d : ℕ} {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {ν : Fin d → Γ} {γ : Γ}
    (hν : Monotone ν) (hsum : ∑ i, ν i = d • γ) :
    PolygonLE ν (isoclinicVec d γ) :=
  polygonLE_isoclinicVec hν ((TauCeti.prefixSum_of_le le_rfl ν).trans hsum)

/-- When `Monotone μ` and `TauCeti.prefixSum d μ = d • γ`, the constant-slope tuple
`isoclinicVec d γ` belongs to `kottwitzSet μ`. -/
theorem isoclinicVec_mem_kottwitzSet {d : ℕ} {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {μ : Fin d → Γ} {γ : Γ}
    (hμ : Monotone μ) (hsum : TauCeti.prefixSum d μ = d • γ) :
    isoclinicVec d γ ∈ kottwitzSet μ := by
  rw [mem_kottwitzSet_iff, isMazurAdmissible_iff]
  exact ⟨monotone_isoclinicVec d γ, polygonLE_isoclinicVec hμ hsum⟩

/-- When `TauCeti.prefixSum d μ = d • γ`, `isoclinicVec d γ` dominates every element of
`kottwitzSet μ` under `PolygonLE`. -/
theorem polygonLE_isoclinicVec_of_mem_kottwitzSet {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] {μ ν : Fin d → Γ} {γ : Γ}
    (hsum : TauCeti.prefixSum d μ = d • γ) (hν : ν ∈ kottwitzSet μ) :
    PolygonLE ν (isoclinicVec d γ) := by
  rw [mem_kottwitzSet_iff, isMazurAdmissible_iff] at hν
  exact polygonLE_isoclinicVec hν.1 ((polygonLE_iff.mp hν.2).2.symm.trans hsum)

/-- If `2 • γ = c`, then the constant-slope tuple `isoclinicVec d γ` is `c`-self-dual. -/
theorem isPelSelfDual_isoclinicVec {d : ℕ} {Γ : Type*} [AddCommGroup Γ] {γ c : Γ}
    (hγ : 2 • γ = c) : IsPelSelfDual c (isoclinicVec d γ) := by
  rw [isPelSelfDual_iff_forall_add_rev]
  intro _
  simpa [two_nsmul] using hγ

/-- When `Monotone μ`, `TauCeti.prefixSum d μ = d • γ`, and `2 • γ = c`, the constant-slope tuple
`isoclinicVec d γ` belongs to `polarizedKottwitzSet μ c`. -/
theorem isoclinicVec_mem_polarizedKottwitzSet {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] {μ : Fin d → Γ} {γ c : Γ}
    (hμ : Monotone μ) (hsum : TauCeti.prefixSum d μ = d • γ) (hγ : 2 • γ = c) :
    isoclinicVec d γ ∈ polarizedKottwitzSet μ c := by
  rw [mem_polarizedKottwitzSet_iff]
  exact ⟨mem_kottwitzSet_iff.mp (isoclinicVec_mem_kottwitzSet hμ hsum),
    isPelSelfDual_isoclinicVec hγ⟩

/-- When `TauCeti.prefixSum d μ = d • γ`, `isoclinicVec d γ` dominates every element of
`polarizedKottwitzSet μ c` under `PolygonLE`. -/
theorem polygonLE_isoclinicVec_of_mem_polarizedKottwitzSet {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] {μ ν : Fin d → Γ} {γ c : Γ}
    (hsum : TauCeti.prefixSum d μ = d • γ) (hν : ν ∈ polarizedKottwitzSet μ c) :
    PolygonLE ν (isoclinicVec d γ) := by
  rw [mem_polarizedKottwitzSet_iff, ← mem_kottwitzSet_iff] at hν
  exact polygonLE_isoclinicVec_of_mem_kottwitzSet hsum hν.1

end IsoclinicMaximum

section UnitaryAndSiegelAdmissibility

/-- **Minuscule unitary admissibility characterization.** A rational tuple `ν : Fin (r + s) → ℚ`
belongs to `kottwitzSet (unitaryHodgeVec r s)` if and only if `ν` is nondecreasing, every slope
lies in `[0, 1]`, and the total slope sum equals `s`. -/
theorem mem_kottwitzSet_unitaryHodgeVec_iff {r s : ℕ} {ν : Fin (r + s) → ℚ} :
    ν ∈ kottwitzSet (unitaryHodgeVec r s) ↔
      Monotone ν ∧ (∀ i, 0 ≤ ν i ∧ ν i ≤ 1) ∧ ∑ i, ν i = (s : ℚ) := by
  constructor
  · intro hν
    obtain ⟨hmono, hpol⟩ := isMazurAdmissible_iff.mp (mem_kottwitzSet_iff.mp hν)
    have hend := (polygonLE_iff.mp hpol).2
    rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
      sum_unitaryHodgeVec] at hend
    rcases eq_or_ne (r + s) 0 with hd0 | hd0
    · exact ⟨hmono, fun i ↦ Fin.elim0 (i.cast hd0), hend.symm⟩
    · have hd : 0 < r + s := Nat.pos_of_ne_zero hd0
      refine ⟨hmono, fun i ↦ ?_, hend.symm⟩
      obtain ⟨hlow, hhigh⟩ := first_le_and_le_last_of_mem_kottwitzSet hν hd i
      have hμ0 : (0 : ℚ) ≤ unitaryHodgeVec r s ⟨0, hd⟩ := by
        simp only [unitaryHodgeVec_apply]
        split_ifs <;> norm_num
      have hμlast : unitaryHodgeVec r s ⟨r + s - 1, Nat.sub_lt hd zero_lt_one⟩ ≤ 1 := by
        simp only [unitaryHodgeVec_apply]
        split_ifs <;> norm_num
      exact ⟨hμ0.trans hlow, hhigh.trans hμlast⟩
  · rintro ⟨hmono, hbnd, hsum⟩
    rw [mem_kottwitzSet_iff, isMazurAdmissible_iff]
    refine ⟨hmono, polygonLE_iff_forall_le.mpr ⟨fun k hk ↦ ?_, ?_⟩⟩
    · rw [prefixSum_unitaryHodgeVec, min_eq_left hk]
      rcases le_or_gt k r with hkr | hkr
      · rw [Nat.sub_eq_zero_of_le hkr, Nat.cast_zero, TauCeti.prefixSum_def]
        exact sum_nonneg fun i _ ↦ (hbnd i).1
      · have hpart := sum_filter_add_sum_filter_not univ (fun i : Fin (r + s) ↦ i.val < k) ν
        rw [← TauCeti.prefixSum_def, hsum] at hpart
        have htail : (∑ i : Fin (r + s) with ¬ i.val < k, ν i) ≤ ((r + s - k : ℕ) : ℚ) := by
          calc
            (∑ i : Fin (r + s) with ¬ i.val < k, ν i)
              ≤ ∑ _i : Fin (r + s) with ¬ _i.val < k, (1 : ℚ) :=
                sum_le_sum fun i _ ↦ (hbnd i).2
            _ = (#{i : Fin (r + s) | ¬ i.val < k} : ℚ) := by rw [sum_const, nsmul_one]
            _ = ((r + s - k : ℕ) : ℚ) := by rw [card_filter_not_lt_eq hk]
        have hcast : ((k - r : ℕ) : ℚ) + ((r + s - k : ℕ) : ℚ) = (s : ℚ) := by
          exact_mod_cast (by omega : (k - r) + (r + s - k) = s)
        linarith
    · rw [sum_unitaryHodgeVec, hsum]

/-- Twice the total coordinate sum of any `c`-self-dual tuple `ν : Fin d → Γ` equals `d • c`. -/
theorem two_smul_sum_eq_of_isPelSelfDual {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {c : Γ} {ν : Fin d → Γ} (hν : IsPelSelfDual c ν) :
    2 • ∑ i : Fin d, ν i = d • c := by
  have hrev : (∑ i : Fin d, ν i.rev) = ∑ i : Fin d, ν i :=
    Equiv.sum_comp Fin.revPerm ν
  calc
    2 • ∑ i : Fin d, ν i
      = (∑ i : Fin d, ν i) + ∑ i : Fin d, ν i.rev := by rw [two_nsmul, hrev]
    _ = ∑ i : Fin d, (ν i + ν i.rev) := sum_add_distrib.symm
    _ = ∑ _i : Fin d, c := sum_congr rfl fun i _ ↦ isPelSelfDual_iff_forall_add_rev.mp hν i
    _ = d • c := by simp

/-- Every `1`-self-dual rational tuple `ν : Fin (g + g) → ℚ` has total sum `g`. -/
theorem sum_eq_of_isPelSelfDual_one {g : ℕ} {ν : Fin (g + g) → ℚ}
    (hν : IsPelSelfDual 1 ν) : ∑ i : Fin (g + g), ν i = (g : ℚ) := by
  have h2 := two_smul_sum_eq_of_isPelSelfDual hν
  rw [two_nsmul, nsmul_one, Nat.cast_add] at h2
  linarith

/-- **Siegel polarized admissibility characterization.** A rational tuple `ν : Fin (g + g) → ℚ`
belongs to `polarizedKottwitzSet (siegelHodgeVec g) 1` if and only if `ν` is nondecreasing,
`1`-self-dual, and every slope is nonnegative. -/
theorem mem_polarizedKottwitzSet_siegelHodgeVec_iff {g : ℕ} {ν : Fin (g + g) → ℚ} :
    ν ∈ polarizedKottwitzSet (siegelHodgeVec g) 1 ↔
      Monotone ν ∧ IsPelSelfDual 1 ν ∧ ∀ i, 0 ≤ ν i := by
  rw [mem_polarizedKottwitzSet_iff, siegelHodgeVec_def, ← mem_kottwitzSet_iff,
    mem_kottwitzSet_unitaryHodgeVec_iff]
  refine ⟨fun ⟨⟨hmono, hbnd, _⟩, hdual⟩ ↦ ⟨hmono, hdual, fun i ↦ (hbnd i).1⟩,
    fun ⟨hmono, hdual, hnonneg⟩ ↦ ⟨⟨hmono, fun i ↦ ⟨hnonneg i, ?_⟩,
      sum_eq_of_isPelSelfDual_one hdual⟩, hdual⟩⟩
  have hpair := isPelSelfDual_iff_forall_add_rev.mp hdual i
  have hrev := hnonneg i.rev
  linarith

/-- **Half-interval Siegel characterization (`0 < g`).** When `0 < g`, a rational tuple
`ν : Fin (g + g) → ℚ` belongs to `polarizedKottwitzSet (siegelHodgeVec g) 1` if and only if `ν`
is nondecreasing, `1`-self-dual, `0 ≤ ν 0`, and `ν (g - 1) ≤ 1 / 2`. -/
theorem mem_polarizedKottwitzSet_siegelHodgeVec_iff_of_pos {g : ℕ} (hg : 0 < g)
    {ν : Fin (g + g) → ℚ} :
    ν ∈ polarizedKottwitzSet (siegelHodgeVec g) 1 ↔
      Monotone ν ∧ IsPelSelfDual 1 ν ∧
        0 ≤ ν ⟨0, Nat.add_pos_left hg g⟩ ∧
        ν ⟨g - 1, by omega⟩ ≤ 1 / 2 := by
  rw [mem_polarizedKottwitzSet_siegelHodgeVec_iff]
  refine ⟨fun ⟨hmono, hdual, hnonneg⟩ ↦ ⟨hmono, hdual, hnonneg _, ?_⟩,
    fun ⟨hmono, hdual, h0, _⟩ ↦ ⟨hmono, hdual, fun i ↦ ?_⟩⟩
  · set im1 : Fin (g + g) := ⟨g - 1, by omega⟩
    have hrev : im1.rev = ⟨g, by omega⟩ := by
      ext
      simp [im1, Fin.val_rev]
      omega
    have hle : im1 ≤ im1.rev := by
      rw [hrev]
      exact Fin.mk_le_mk.mpr (by omega)
    have hpair := isPelSelfDual_iff_forall_add_rev.mp hdual im1
    have hmono_mid : ν im1 ≤ ν im1.rev := hmono hle
    linarith
  · exact h0.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le _)))

end UnitaryAndSiegelAdmissibility

/-! ### 4. Genus-2 Siegel strata witnesses and strict dominance chain -/

section GenusTwoWitnesses

private lemma monotone_vec4 {a b c d : ℚ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Monotone (![a, b, c, d] : Fin (2 + 2) → ℚ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- The genus-`2` Klingen (`p`-rank `1`) Newton slope vector `(0, 1/2, 1/2, 1)` in
`Fin (2 + 2) → ℚ`. -/
def siegelGenusTwoKlingenVec : Fin (2 + 2) → ℚ :=
  ![0, 1 / 2, 1 / 2, 1]

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.siegelGenusTwoKlingenVec`. -/
theorem siegelGenusTwoKlingenVec_def :
    siegelGenusTwoKlingenVec = ![0, 1 / 2, 1 / 2, 1] := by
  rw [siegelGenusTwoKlingenVec]

/-- The genus-`2` supersingular (isoclinic) Newton slope vector `(1/2, 1/2, 1/2, 1/2)` in
`Fin (2 + 2) → ℚ`. -/
def siegelGenusTwoSupersingularVec : Fin (2 + 2) → ℚ :=
  isoclinicVec (2 + 2) (1 / 2)

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.siegelGenusTwoSupersingularVec`. -/
theorem siegelGenusTwoSupersingularVec_def :
    siegelGenusTwoSupersingularVec = isoclinicVec (2 + 2) (1 / 2) := by
  rw [siegelGenusTwoSupersingularVec]

/-- An out-of-range monotone rational slope vector `(-1, 0, 1, 2)` of sum `2` that violates Mazur
admissibility for `siegelHodgeVec 2`. -/
def siegelGenusTwoOutOfRangeVec : Fin (2 + 2) → ℚ :=
  ![-1, 0, 1, 2]

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.siegelGenusTwoOutOfRangeVec`. -/
theorem siegelGenusTwoOutOfRangeVec_def :
    siegelGenusTwoOutOfRangeVec = ![-1, 0, 1, 2] := by
  rw [siegelGenusTwoOutOfRangeVec]

/-- A unitary-admissible rational slope vector `(1/6, 1/3, 1/2, 1)` of sum `2` whose slopes lie in
`[0, 1]` while failing `1`-self-duality (`1/6 + 1 ≠ 1`). -/
def siegelGenusTwoUnpolarizedVec : Fin (2 + 2) → ℚ :=
  ![1 / 6, 1 / 3, 1 / 2, 1]

/-- Definitional unfolding of `PaperLib.KottwitzPolygon.siegelGenusTwoUnpolarizedVec`. -/
theorem siegelGenusTwoUnpolarizedVec_def :
    siegelGenusTwoUnpolarizedVec = ![1 / 6, 1 / 3, 1 / 2, 1] := by
  rw [siegelGenusTwoUnpolarizedVec]

/-- The ordinary genus-`2` Siegel Hodge vector `(0, 0, 1, 1)` belongs to
`polarizedKottwitzSet (siegelHodgeVec 2) 1`. -/
theorem siegelGenusTwo_ordinary_mem :
    siegelHodgeVec 2 ∈ polarizedKottwitzSet (siegelHodgeVec 2) 1 :=
  self_mem_polarizedKottwitzSet (monotone_siegelHodgeVec 2) (isPelSelfDual_siegelHodgeVec 2)

/-- The Klingen genus-`2` slope vector `(0, 1/2, 1/2, 1)` belongs to
`polarizedKottwitzSet (siegelHodgeVec 2) 1`. -/
theorem siegelGenusTwoKlingenVec_mem :
    siegelGenusTwoKlingenVec ∈ polarizedKottwitzSet (siegelHodgeVec 2) 1 := by
  rw [mem_polarizedKottwitzSet_siegelHodgeVec_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [siegelGenusTwoKlingenVec_def]
    exact monotone_vec4 (by norm_num) (by norm_num) (by norm_num)
  · rw [isPelSelfDual_iff_forall_add_rev]
    intro i
    fin_cases i <;> simp [siegelGenusTwoKlingenVec_def, Fin.rev] <;> norm_num
  · intro i
    fin_cases i <;> simp [siegelGenusTwoKlingenVec_def]

/-- The supersingular genus-`2` slope vector `(1/2, 1/2, 1/2, 1/2)` belongs to
`polarizedKottwitzSet (siegelHodgeVec 2) 1`. -/
theorem siegelGenusTwoSupersingularVec_mem :
    siegelGenusTwoSupersingularVec ∈ polarizedKottwitzSet (siegelHodgeVec 2) 1 := by
  rw [siegelGenusTwoSupersingularVec_def]
  refine isoclinicVec_mem_polarizedKottwitzSet (monotone_siegelHodgeVec 2) ?_ (by norm_num)
  rw [TauCeti.prefixSum_of_le le_rfl, siegelHodgeVec_def, sum_unitaryHodgeVec]
  norm_num

/-- The genus-`2` ordinary `(0, 0, 1, 1)`, Klingen `(0, 1/2, 1/2, 1)`, and supersingular
`(1/2, 1/2, 1/2, 1/2)` slope vectors form a strict `3`-element chain under `PolygonLE`. -/
theorem siegelGenusTwo_strict_chain :
    PolygonLE (siegelHodgeVec 2) siegelGenusTwoKlingenVec ∧
      ¬ PolygonLE siegelGenusTwoKlingenVec (siegelHodgeVec 2) ∧
      PolygonLE siegelGenusTwoKlingenVec siegelGenusTwoSupersingularVec ∧
      ¬ PolygonLE siegelGenusTwoSupersingularVec siegelGenusTwoKlingenVec := by
  have h1 : PolygonLE (siegelHodgeVec 2) siegelGenusTwoKlingenVec :=
    polygonLE_of_mem_polarizedKottwitzSet siegelGenusTwoKlingenVec_mem
  have h2 : PolygonLE siegelGenusTwoKlingenVec siegelGenusTwoSupersingularVec := by
    rw [siegelGenusTwoSupersingularVec_def]
    refine polygonLE_isoclinicVec_of_mem_polarizedKottwitzSet ?_ siegelGenusTwoKlingenVec_mem
    rw [TauCeti.prefixSum_of_le le_rfl, siegelHodgeVec_def, sum_unitaryHodgeVec]
    norm_num
  refine ⟨h1, fun h1' ↦ ?_, h2, fun h2' ↦ ?_⟩
  · have heq := PolygonLE.antisymm h1 h1'
    have hidx := congr_fun heq 1
    simp [siegelHodgeVec_def, unitaryHodgeVec_apply, siegelGenusTwoKlingenVec_def] at hidx
  · have heq := PolygonLE.antisymm h2 h2'
    have hidx := congr_fun heq 0
    simp [siegelGenusTwoKlingenVec_def, siegelGenusTwoSupersingularVec_def] at hidx

/-- Direct positive witness for `IsMazurAdmissible`: the genus-`2` Klingen slope vector
`(0, 1/2, 1/2, 1)` is Mazur-admissible relative to `siegelHodgeVec 2`. -/
theorem isMazurAdmissible_siegelGenusTwoKlingenVec :
    IsMazurAdmissible (siegelHodgeVec 2) siegelGenusTwoKlingenVec :=
  (mem_polarizedKottwitzSet_iff.mp siegelGenusTwoKlingenVec_mem).1

/-- Negative witness: `(-1, 0, 1, 2)` is monotone with sum `2`, yet does not belong to
`kottwitzSet (siegelHodgeVec 2)` because its extreme slopes leave `[0, 1]`. -/
theorem not_mem_kottwitzSet_siegelGenusTwoOutOfRangeVec :
    Monotone siegelGenusTwoOutOfRangeVec ∧
      ∑ i, siegelGenusTwoOutOfRangeVec i = 2 ∧
      siegelGenusTwoOutOfRangeVec ∉ kottwitzSet (siegelHodgeVec 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [siegelGenusTwoOutOfRangeVec_def]
    exact monotone_vec4 (by norm_num) (by norm_num) (by norm_num)
  · simp [Fin.sum_univ_four, siegelGenusTwoOutOfRangeVec_def]
  · rw [siegelHodgeVec_def, mem_kottwitzSet_unitaryHodgeVec_iff]
    intro ⟨_, hbnd, _⟩
    have h0 := (hbnd 0).1
    norm_num [siegelGenusTwoOutOfRangeVec_def] at h0

/-- Direct negative witness for `IsMazurAdmissible`: `(-1, 0, 1, 2)` is not Mazur-admissible
relative to `siegelHodgeVec 2`. -/
theorem not_isMazurAdmissible_siegelGenusTwoOutOfRangeVec :
    ¬ IsMazurAdmissible (siegelHodgeVec 2) siegelGenusTwoOutOfRangeVec := by
  rw [← mem_kottwitzSet_iff]
  exact not_mem_kottwitzSet_siegelGenusTwoOutOfRangeVec.2.2

/-- Unpolarized witness: `(1/6, 1/3, 1/2, 1)` belongs to `kottwitzSet (siegelHodgeVec 2)`. -/
theorem mem_kottwitzSet_siegelGenusTwoUnpolarizedVec :
    siegelGenusTwoUnpolarizedVec ∈ kottwitzSet (siegelHodgeVec 2) := by
  rw [siegelHodgeVec_def, mem_kottwitzSet_unitaryHodgeVec_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [siegelGenusTwoUnpolarizedVec_def]
    exact monotone_vec4 (by norm_num) (by norm_num) (by norm_num)
  · intro i
    fin_cases i <;> simp [siegelGenusTwoUnpolarizedVec_def] <;> norm_num
  · simp [Fin.sum_univ_four, siegelGenusTwoUnpolarizedVec_def]
    norm_num

/-- Direct negative witness for `IsPelSelfDual`: `(1/6, 1/3, 1/2, 1)` fails `1`-self-duality
because its outer entries sum to `7/6 ≠ 1`. -/
theorem not_isPelSelfDual_siegelGenusTwoUnpolarizedVec :
    ¬ IsPelSelfDual 1 siegelGenusTwoUnpolarizedVec := by
  rw [isPelSelfDual_iff_forall_add_rev]
  intro hdual
  have h0 := hdual 0
  simp [siegelGenusTwoUnpolarizedVec_def, Fin.rev] at h0

/-- Unpolarized negative witness: `(1/6, 1/3, 1/2, 1)` does not belong to
`polarizedKottwitzSet (siegelHodgeVec 2) 1` because it violates `1`-self-duality. -/
theorem not_mem_polarizedKottwitzSet_siegelGenusTwoUnpolarizedVec :
    siegelGenusTwoUnpolarizedVec ∉ polarizedKottwitzSet (siegelHodgeVec 2) 1 := fun h ↦
  not_isPelSelfDual_siegelGenusTwoUnpolarizedVec (mem_polarizedKottwitzSet_iff.mp h).2

end GenusTwoWitnesses

end PaperLib.KottwitzPolygon
