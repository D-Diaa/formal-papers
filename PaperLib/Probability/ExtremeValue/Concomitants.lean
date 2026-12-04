module

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Concomitants of Order Statistics and Joshi–Nagaraja Disintegration

This module develops the theory of concomitants of order statistics for paired real sequences
`((X j, Y j))_{j ∈ ℕ}` (or finite tuples `Fin n → ℝ × ℝ`), upper and lower concomitant blocks
around the threshold order statistic `X_{(n - k : n)}`, and the exact finite-sample
Joshi–Nagaraja conditional disintegration theorem for `(V₁, V₂)` given `X_{(n - k : n)}`.

1. **Concomitants of finite tuples and random sequences**:
   `concomitantIndex x i` (`Tuple.sort x i`), `concomitant x y i` (`y (Tuple.sort x i)`),
   `seqConcomitant X Y n r` (1-based `r ∈ {1, ..., n}`), `topConcomitantsMax X Y n k`
   (`V₁ = max_{r = n - k + 1}^n Y_{[r]}`), and `bulkConcomitantsMax X Y n k`
   (`V₂ = max_{r = 1}^{n - k} Y_{[r]}`), together with Borel measurability via stable-sort
   chamber decomposition, tie-free permutation invariance, and finite-sample monotonicity.
2. **Threshold conditional distributions `F₁`, `F₂`, `F₃`**:
   `condTailCDF` (`F₁(y ∣ x) = cond (P.map (X, Y)) ...`), `condBulkCDF` (`F₂(y ∣ x)`), and
   `condPointCDF` (`F₃(y ∣ x) = (condDistrib Y X P x).real (Set.Iic y)`), together with their
   exact formulas, measurability, `[0, 1]` bounds, and probability-integral identities.
3. **Joshi–Nagaraja finite-sample disintegration**:
   for i.i.d. pairs `(X_j, Y_j)` with atomless `X`-marginal `μ_X` and `0 < k < n`, conditioned
   on the `(n - k)`-th order statistic `X_{(n - k : n)} = x`, the upper concomitant block
   `{Y_{[n - k + 1]}, ..., Y_{[n]}}` behaves as `k` i.i.d. draws from `cond (P.map (X, Y)) ...`
   and the lower concomitant block `{Y_{[1]}, ..., Y_{[n - k]}}` consists of `n - k - 1` i.i.d.
   draws from the bulk slice `X ≤ x` and one draw from the conditional distribution at `X = x`,
   yielding the exact finite-sample joint CDF formula
   `P.real {V₁ ≤ v₁ ∧ V₂ ≤ v₂} = ∫ x, F₁^k * F₂^(n - k - 1) * F₃ dP_{X_{(n-k:n)}}`.

## Main declarations

* `ProbabilityTheory.concomitantIndex`, `ProbabilityTheory.concomitant`,
  `ProbabilityTheory.measurable_concomitantIndex`, `ProbabilityTheory.measurable_concomitant`:
  concomitant index and value maps with Borel measurability.
* `ProbabilityTheory.seqConcomitant`, `ProbabilityTheory.topConcomitantsMax`,
  `ProbabilityTheory.bulkConcomitantsMax`: 1-based prefix concomitants and Joshi–Nagaraja
  concomitant maxima `(V₁, V₂)`.
* `ProbabilityTheory.condTailCDF`, `ProbabilityTheory.condBulkCDF`,
  `ProbabilityTheory.condPointCDF`:
  conditional distribution functions `F₁(y ∣ x)`, `F₂(y ∣ x)`, and `F₃(y ∣ x)`.
* `ProbabilityTheory.measureReal_topConcomitantsMax_and_bulkConcomitantsMax_le_eq_integral`:
  exact finite-sample Joshi–Nagaraja bivariate CDF integral representation for `(V₁, V₂)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Concomitants of Finite Tuples and Prefix Concomitant Maxima -/

section ConcomitantsDefs

/-- The concomitant index of the `i`-th order statistic of `x : Fin n → ℝ`: the index
`Tuple.sort x i : Fin n` at which `TauCeti.orderStatistic i x` occurs. -/
noncomputable def concomitantIndex {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Fin n :=
  Tuple.sort x i

/-- Definitional unfolding of `ProbabilityTheory.concomitantIndex`. -/
lemma concomitantIndex_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    concomitantIndex x i = Tuple.sort x i := (rfl)

/-- The `i`-th concomitant value of `y : Fin n → ℝ` induced by `x : Fin n → ℝ`, namely
`y (Tuple.sort x i)`. -/
noncomputable def concomitant {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  y (Tuple.sort x i)

/-- Definitional unfolding of `ProbabilityTheory.concomitant`. -/
lemma concomitant_def {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    concomitant x y i = y (Tuple.sort x i) := (rfl)

/-- When `x` is strictly monotone, `Tuple.sort x` is the identity and `concomitant x y i = y i`. -/
@[simp]
lemma concomitant_of_strictMono {n : ℕ} {x y : Fin n → ℝ} (hx : StrictMono x) (i : Fin n) :
    concomitant x y i = y i := by
  rw [concomitant_def, Tuple.sort_eq_refl_iff_monotone.mpr hx.monotone, Equiv.coe_refl, id_eq]

/-- When `x` is injective (no ties), permuting `(x, y)` together leaves every concomitant
`concomitant x y i` invariant. -/
lemma concomitant_comp_perm_of_injective {n : ℕ} {x y : Fin n → ℝ} (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    concomitant (x ∘ σ) (y ∘ σ) i = concomitant x y i := by
  have hmono : StrictMono ((x ∘ σ) ∘ ((Tuple.sort x).trans σ.symm)) := by
    rw [show (x ∘ σ) ∘ ((Tuple.sort x).trans σ.symm) = x ∘ Tuple.sort x by ext r; simp]
    exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  have hsort : Tuple.sort (x ∘ σ) = (Tuple.sort x).trans σ.symm := by
    symm
    rw [Tuple.eq_sort_iff]
    refine ⟨hmono.monotone, fun j k _ heq ↦ ?_⟩
    have hj_eq : σ ((Tuple.sort x).trans σ.symm j) = σ ((Tuple.sort x).trans σ.symm k) :=
      hx heq
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      at hj_eq
    exact ((Tuple.sort x).injective hj_eq) ▸ le_rfl
  simp only [concomitant_def, hsort, Equiv.trans_apply, Function.comp_apply, Equiv.apply_symm_apply]

/-- Borel measurability of `x ↦ Tuple.sort x` into the discrete measurable space on
`Equiv.Perm (Fin n)`. -/
theorem measurable_concomitantIndex (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun σ _ ↦ ?_
  rw [show (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) ⁻¹' {σ} =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {f : Fin n → ℝ | f (σ i) ≤ f (σ j)}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j),
        ({f : Fin n → ℝ | f (σ i) = f (σ j)}ᶜ ∪ {f : Fin n → ℝ | σ i ≤ σ j})) by
    ext f
    simp [eq_comm (a := Tuple.sort f), Tuple.eq_sort_iff, Monotone, IsStable, imp_iff_not_or]]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl.union
        (MeasurableSet.const _))

/-- Joint Borel measurability of `(x, y) ↦ concomitant x y i`. -/
@[fun_prop]
theorem measurable_concomitant (n : ℕ) (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ concomitant p.1 p.2 i) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ concomitant p.1 p.2 i) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin n),
        if Tuple.sort p.1 = σ then p.2 (σ i) else 0 by
    ext p
    simp [concomitant_def]]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.ite ?_
    ((measurable_pi_apply (σ i)).comp measurable_snd) measurable_const
  have hm : MeasurableSet ((Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) ⁻¹' {σ}) :=
    (measurable_concomitantIndex n) MeasurableSet.of_discrete
  exact hm.preimage measurable_fst

/-- The `r`-th 1-based prefix concomitant `Y_{[r : n]}` of `((X j, Y j))_{j ∈ ℕ}` for
`1 ≤ r ≤ n`, returning `0` outside `{1, ..., n}`. -/
noncomputable def seqConcomitant {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n r : ℕ) (ω : Ω) : ℝ :=
  if h : 0 < r ∧ r ≤ n then
    concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨r - 1, by omega⟩
  else 0

/-- Definitional unfolding of `ProbabilityTheory.seqConcomitant`. -/
lemma seqConcomitant_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n r : ℕ) :
    seqConcomitant X Y n r = fun ω ↦
      if h : 0 < r ∧ r ≤ n then
        concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨r - 1, by omega⟩
      else 0 := (rfl)

/-- Evaluation of `seqConcomitant` on valid 1-based ranks `0 < r ∧ r ≤ n`. -/
lemma seqConcomitant_of_mem {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n r : ℕ} (hr : 0 < r ∧ r ≤ n)
    (ω : Ω) :
    seqConcomitant X Y n r ω =
      concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨r - 1, by omega⟩ := by
  simp [seqConcomitant_def, hr]

/-- Outside `1 ≤ r ≤ n`, `seqConcomitant` vanishes. -/
@[simp]
lemma seqConcomitant_of_not_mem {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n r : ℕ}
    (hr : ¬ (0 < r ∧ r ≤ n)) (ω : Ω) :
    seqConcomitant X Y n r ω = 0 := by
  simp [seqConcomitant_def, hr]

/-- Measurability of `seqConcomitant X Y n r` when all `X j` and `Y j` are measurable. -/
@[fun_prop]
theorem measurable_seqConcomitant {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j)) (n r : ℕ) :
    Measurable (seqConcomitant X Y n r) := by
  by_cases hr : 0 < r ∧ r ≤ n
  · rw [show seqConcomitant X Y n r =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ concomitant p.1 p.2 ⟨r - 1, by omega⟩) ∘
          (fun ω ↦ (fun j : Fin n ↦ X j ω, fun j : Fin n ↦ Y j ω)) by
      ext ω; exact seqConcomitant_of_mem X Y hr ω]
    exact (measurable_concomitant n ⟨r - 1, by omega⟩).comp
      ((measurable_pi_iff.mpr fun j : Fin n ↦ hX j).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦ hY j))
  · rw [show seqConcomitant X Y n r = fun _ ↦ (0 : ℝ) by
      ext ω; exact seqConcomitant_of_not_mem X Y hr ω]
    exact measurable_const

/-- The upper concomitant maximum `V₁ = max (Y_{[n - k + 1]}, ..., Y_{[n]})` over the concomitants
of the top `k` order statistics `X_{(n - k + 1 : n)}, ..., X_{(n : n)}` (returning `0` if `k = 0`
or `n < k`). -/
noncomputable def topConcomitantsMax {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  if h : 0 < k ∧ k ≤ n then
    let _ : Nonempty (Fin k) := ⟨⟨0, h.1⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦
      concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨n - k + i.1, by omega⟩)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.topConcomitantsMax`. -/
lemma topConcomitantsMax_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) :
    topConcomitantsMax X Y n k = fun ω ↦
      if h : 0 < k ∧ k ≤ n then
        let _ : Nonempty (Fin k) := ⟨⟨0, h.1⟩⟩
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦
          concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨n - k + i.1, by omega⟩)
      else 0 := (rfl)

/-- Evaluation of `topConcomitantsMax` when `0 < k ≤ n`. -/
lemma topConcomitantsMax_of_pos_le {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n k : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n) (ω : Ω) :
    let _ : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
    topConcomitantsMax X Y n k ω =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦
        concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨n - k + i.1, by omega⟩) := by
  simp only [topConcomitantsMax_def, hk0, hkn, and_self, ↓reduceDIte]

/-- The lower concomitant maximum `V₂ = max (Y_{[1]}, ..., Y_{[n - k]})` over the concomitants of
the remaining `n - k` order statistics `X_{(1 : n)}, ..., X_{(n - k : n)}` (returning `0` when
`n ≤ k`). -/
noncomputable def bulkConcomitantsMax {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  if h : k < n then
    let _ : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt h⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n - k) ↦
      concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨i.1, by omega⟩)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.bulkConcomitantsMax`. -/
lemma bulkConcomitantsMax_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) :
    bulkConcomitantsMax X Y n k = fun ω ↦
      if h : k < n then
        let _ : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt h⟩⟩
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n - k) ↦
          concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨i.1, by omega⟩)
      else 0 := (rfl)

/-- Evaluation of `bulkConcomitantsMax` when `k < n`. -/
lemma bulkConcomitantsMax_of_lt {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n k : ℕ} (hkn : k < n) (ω : Ω) :
    let _ : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hkn⟩⟩
    bulkConcomitantsMax X Y n k ω =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n - k) ↦
        concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨i.1, by omega⟩) := by
  simp only [bulkConcomitantsMax_def, hkn, ↓reduceDIte]

/-- Measurability of `topConcomitantsMax X Y n k` when all `X j` and `Y j` are measurable. -/
@[fun_prop]
theorem measurable_topConcomitantsMax {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j)) (n k : ℕ) :
    Measurable (topConcomitantsMax X Y n k) := by
  by_cases h : 0 < k ∧ k ≤ n
  · let _ : Nonempty (Fin k) := ⟨⟨0, h.1⟩⟩
    rw [show topConcomitantsMax X Y n k = fun ω ↦ ⨆ i : Fin k,
        concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨n - k + i.1, by omega⟩ by
      ext ω; rw [topConcomitantsMax_of_pos_le X Y h.1 h.2, Finset.sup'_univ_eq_ciSup]]
    refine Measurable.iSup fun i ↦ ?_
    change Measurable ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        concomitant p.1 p.2 ⟨n - k + i.1, by omega⟩) ∘
      (fun ω ↦ (fun j : Fin n ↦ X j ω, fun j : Fin n ↦ Y j ω)))
    exact (measurable_concomitant n ⟨n - k + i.1, by omega⟩).comp
      ((measurable_pi_iff.mpr fun j : Fin n ↦ hX j).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦ hY j))
  · rw [show topConcomitantsMax X Y n k = fun _ ↦ (0 : ℝ) by
      ext ω; exact dite_eq_right h]
    exact measurable_const

/-- Measurability of `bulkConcomitantsMax X Y n k` when all `X j` and `Y j` are measurable. -/
@[fun_prop]
theorem measurable_bulkConcomitantsMax {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j)) (n k : ℕ) :
    Measurable (bulkConcomitantsMax X Y n k) := by
  by_cases h : k < n
  · let _ : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt h⟩⟩
    rw [show bulkConcomitantsMax X Y n k = fun ω ↦ ⨆ i : Fin (n - k),
        concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω) ⟨i.1, by omega⟩ by
      ext ω; rw [bulkConcomitantsMax_of_lt X Y h, Finset.sup'_univ_eq_ciSup]]
    refine Measurable.iSup fun i ↦ ?_
    change Measurable ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        concomitant p.1 p.2 ⟨i.1, by omega⟩) ∘
      (fun ω ↦ (fun j : Fin n ↦ X j ω, fun j : Fin n ↦ Y j ω)))
    exact (measurable_concomitant n ⟨i.1, by omega⟩).comp
      ((measurable_pi_iff.mpr fun j : Fin n ↦ hX j).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦ hY j))
  · rw [show bulkConcomitantsMax X Y n k = fun _ ↦ (0 : ℝ) by
      ext ω; exact dite_eq_right h]
    exact measurable_const

/-- Event characterization `topConcomitantsMax X Y n k ω ≤ v₁` for `0 < k ≤ n`. -/
lemma topConcomitantsMax_le_iff {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n k : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n) (ω : Ω) (v₁ : ℝ) :
    topConcomitantsMax X Y n k ω ≤ v₁ ↔
      ∀ i : Fin k, concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω)
        ⟨n - k + i.1, by omega⟩ ≤ v₁ := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  rw [topConcomitantsMax_of_pos_le X Y hk0 hkn, Finset.sup'_le_iff]
  simp

/-- Event characterization `bulkConcomitantsMax X Y n k ω ≤ v₂` for `k < n`. -/
lemma bulkConcomitantsMax_le_iff {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n k : ℕ}
    (hkn : k < n) (ω : Ω) (v₂ : ℝ) :
    bulkConcomitantsMax X Y n k ω ≤ v₂ ↔
      ∀ i : Fin (n - k), concomitant (fun j : Fin n ↦ X j ω) (fun j : Fin n ↦ Y j ω)
        ⟨i.1, by omega⟩ ≤ v₂ := by
  let _ : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hkn⟩⟩
  rw [bulkConcomitantsMax_of_lt X Y hkn, Finset.sup'_le_iff]
  simp

/-- Increasing `k` increases `topConcomitantsMax` (it takes the maximum over a larger upper
block) and decreases `bulkConcomitantsMax` (it takes the maximum over a smaller lower block). -/
lemma topConcomitantsMax_mono_k {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂n : k₂ ≤ n) (ω : Ω) :
    topConcomitantsMax X Y n k₁ ω ≤ topConcomitantsMax X Y n k₂ ω := by
  let _ : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
  let _ : Nonempty (Fin k₂) := ⟨⟨0, hk₁.trans_le hk₁₂⟩⟩
  rw [topConcomitantsMax_of_pos_le X Y hk₁ (hk₁₂.trans hk₂n),
    topConcomitantsMax_of_pos_le X Y (hk₁.trans_le hk₁₂) hk₂n, Finset.sup'_le_iff]
  intro i _
  have hi_mem : (⟨(k₂ - k₁) + i.1, by omega⟩ : Fin k₂) ∈ Finset.univ := Finset.mem_univ _
  refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun j : Fin k₂ ↦
    concomitant (fun r : Fin n ↦ X r ω) (fun r : Fin n ↦ Y r ω) ⟨n - k₂ + j.1, by omega⟩) hi_mem)
  rw [show (⟨n - k₁ + i.1, by omega⟩ : Fin n) = ⟨n - k₂ + (k₂ - k₁ + i.1), by omega⟩ from
    Fin.ext (by dsimp; omega)]

/-- Decreasing `k` increases `bulkConcomitantsMax` (the lower concomitant block shrinks as `k`
grows). -/
lemma bulkConcomitantsMax_anti_k {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n k₁ k₂ : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂n : k₂ < n) (ω : Ω) :
    bulkConcomitantsMax X Y n k₂ ω ≤ bulkConcomitantsMax X Y n k₁ ω := by
  let _ : Nonempty (Fin (n - k₁)) := ⟨⟨0, Nat.sub_pos_of_lt (hk₁₂.trans_lt hk₂n)⟩⟩
  let _ : Nonempty (Fin (n - k₂)) := ⟨⟨0, Nat.sub_pos_of_lt hk₂n⟩⟩
  rw [bulkConcomitantsMax_of_lt X Y hk₂n, bulkConcomitantsMax_of_lt X Y (hk₁₂.trans_lt hk₂n),
    Finset.sup'_le_iff]
  intro i _
  have hi_mem : (⟨i.1, by omega⟩ : Fin (n - k₁)) ∈ Finset.univ := Finset.mem_univ _
  exact Finset.le_sup' (fun j : Fin (n - k₁) ↦
    concomitant (fun r : Fin n ↦ X r ω) (fun r : Fin n ↦ Y r ω) ⟨j.1, by omega⟩) hi_mem

/-- The overall sample maximum of `Y` across `{0, ..., n - 1}` equals
`max (topConcomitantsMax X Y n k ω) (bulkConcomitantsMax X Y n k ω)` whenever `0 < k < n`. -/
lemma max_topConcomitantsMax_bulkConcomitantsMax {Ω : Type*} (X Y : ℕ → Ω → ℝ) {n k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) (ω : Ω) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hk0.trans hkn⟩⟩
    max (topConcomitantsMax X Y n k ω) (bulkConcomitantsMax X Y n k ω) =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ Y j ω) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hk0.trans hkn⟩⟩
  let _ : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  let _ : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hkn⟩⟩
  rw [topConcomitantsMax_of_pos_le X Y hk0 hkn.le, bulkConcomitantsMax_of_lt X Y hkn]
  apply le_antisymm
  · refine max_le (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
    · exact Finset.le_sup' (fun j : Fin n ↦ Y j ω) (Finset.mem_univ _)
    · exact Finset.le_sup' (fun j : Fin n ↦ Y j ω) (Finset.mem_univ _)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    let σ := Tuple.sort (fun r : Fin n ↦ X r ω)
    let r : Fin n := σ.symm j
    have hj_eq : Y j ω = Y (σ r) ω := by simp [r]
    rw [hj_eq]
    by_cases hr : r.1 < n - k
    · let f_lo : Fin (n - k) → ℝ := fun i ↦ Y (σ ⟨i.1, by omega⟩) ω
      have h1 : Y (σ r) ω = f_lo ⟨r.1, hr⟩ := rfl
      have h2 := Finset.le_sup' f_lo (Finset.mem_univ ⟨r.1, hr⟩)
      exact le_max_of_le_right (h1 ▸ h2)
    · have hi_lt : r.1 - (n - k) < k := by omega
      let i0 : Fin k := ⟨r.1 - (n - k), hi_lt⟩
      let f_hi : Fin k → ℝ := fun i ↦ Y (σ ⟨n - k + i.1, by omega⟩) ω
      have hidx : (⟨n - k + i0.1, by omega⟩ : Fin n) = r := by
        ext; dsimp [i0]; omega
      have h1 : Y (σ r) ω = f_hi i0 := by dsimp [f_hi]; rw [hidx]
      have h2 := Finset.le_sup' f_hi (Finset.mem_univ i0)
      exact le_max_of_le_left (h1 ▸ h2)

end ConcomitantsDefs

/-! ### 2. Conditional Distribution Functions `F₁`, `F₂`, `F₃` -/

section ConditionalCDFs

/-- Conditional tail distribution function `F₁(y ∣ x) = P(Y ≤ y ∣ X > x)` for a pair `(X, Y)`
under `P`. Returns `0` when `P {ω | x < X ω} = 0`. -/
noncomputable def condTailCDF {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    (y x : ℝ) : ℝ :=
  (cond P {ω | x < X ω}).real {ω | Y ω ≤ y}

/-- Definitional unfolding of `ProbabilityTheory.condTailCDF`. -/
lemma condTailCDF_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) (y x : ℝ) :
    condTailCDF X Y P y x = (cond P {ω | x < X ω}).real {ω | Y ω ≤ y} := (rfl)

/-- Conditional bulk distribution function `F₂(y ∣ x) = P(Y ≤ y ∣ X ≤ x)` for a pair `(X, Y)`
under `P`. Returns `0` when `P {ω | X ω ≤ x} = 0`. -/
noncomputable def condBulkCDF {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    (y x : ℝ) : ℝ :=
  (cond P {ω | X ω ≤ x}).real {ω | Y ω ≤ y}

/-- Definitional unfolding of `ProbabilityTheory.condBulkCDF`. -/
lemma condBulkCDF_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) (y x : ℝ) :
    condBulkCDF X Y P y x = (cond P {ω | X ω ≤ x}).real {ω | Y ω ≤ y} := (rfl)

/-- Regular conditional point distribution function `F₃(y ∣ x) = P(Y ≤ y ∣ X = x)` implemented
via Mathlib's regular conditional distribution `condDistrib Y X P x`. -/
noncomputable def condPointCDF {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (y x : ℝ) : ℝ :=
  (condDistrib Y X P x).real (Set.Iic y)

/-- Definitional unfolding of `ProbabilityTheory.condPointCDF`. -/
lemma condPointCDF_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (y x : ℝ) :
    condPointCDF X Y P y x = (condDistrib Y X P x).real (Set.Iic y) := (rfl)

/-- Conditional distribution `F₁(y ∣ x) = P(Y ≤ y ∣ X > x)`. -/
lemma condTailCDF_eq_div {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : Measurable X) (y x : ℝ) :
    condTailCDF X Y P y x =
      P.real {ω | x < X ω ∧ Y ω ≤ y} / P.real {ω | x < X ω} := by
  have hm : MeasurableSet {ω | x < X ω} := hX measurableSet_Ioi
  rw [condTailCDF_def, measureReal_def, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul, ← measureReal_def, ← measureReal_def]
  rfl

lemma condBulkCDF_eq_div {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : Measurable X) (y x : ℝ) :
    condBulkCDF X Y P y x =
      P.real {ω | X ω ≤ x ∧ Y ω ≤ y} / P.real {ω | X ω ≤ x} := by
  have hm : MeasurableSet {ω | X ω ≤ x} := hX measurableSet_Iic
  rw [condBulkCDF_def, measureReal_def, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul, ← measureReal_def, ← measureReal_def]
  rfl

lemma condTailCDF_nonneg {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    (y x : ℝ) : 0 ≤ condTailCDF X Y P y x := measureReal_nonneg

lemma condBulkCDF_nonneg {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    (y x : ℝ) : 0 ≤ condBulkCDF X Y P y x := measureReal_nonneg

lemma condPointCDF_nonneg {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (y x : ℝ) : 0 ≤ condPointCDF X Y P y x := measureReal_nonneg

lemma condTailCDF_le_one {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (y x : ℝ) : condTailCDF X Y P y x ≤ 1 := by
  by_cases h0 : P {ω | x < X ω} = 0
  · rw [condTailCDF_def, cond_eq_zero_of_meas_eq_zero h0, measureReal_zero]
    exact zero_le_one
  · have : IsProbabilityMeasure (cond P {ω | x < X ω}) := cond_isProbabilityMeasure h0
    exact measureReal_le_one

lemma condBulkCDF_le_one {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (y x : ℝ) : condBulkCDF X Y P y x ≤ 1 := by
  by_cases h0 : P {ω | X ω ≤ x} = 0
  · rw [condBulkCDF_def, cond_eq_zero_of_meas_eq_zero h0, measureReal_zero]
    exact zero_le_one
  · have : IsProbabilityMeasure (cond P {ω | X ω ≤ x}) := cond_isProbabilityMeasure h0
    exact measureReal_le_one

lemma condPointCDF_le_one {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (y x : ℝ) : condPointCDF X Y P y x ≤ 1 := measureReal_le_one

@[fun_prop]
lemma measurable_condTailCDF {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : Measurable X) (y : ℝ) :
    Measurable (fun x ↦ condTailCDF X Y P y x) := by
  simp_rw [condTailCDF_eq_div hX y]
  have h1 : Antitone (fun x ↦ P.real {ω | x < X ω ∧ Y ω ≤ y}) := fun x₁ x₂ hx ↦
    measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨hx.trans_lt h1, h2⟩
  have h2 : Antitone (fun x ↦ P.real {ω | x < X ω}) := fun x₁ x₂ hx ↦
    measureReal_mono fun _ h1 ↦ hx.trans_lt h1
  exact h1.measurable.div h2.measurable

@[fun_prop]
lemma measurable_condBulkCDF {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : Measurable X) (y : ℝ) :
    Measurable (fun x ↦ condBulkCDF X Y P y x) := by
  simp_rw [condBulkCDF_eq_div hX y]
  have h1 : Monotone (fun x ↦ P.real {ω | X ω ≤ x ∧ Y ω ≤ y}) := fun x₁ x₂ hx ↦
    measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.trans hx, h2⟩
  have h2 : Monotone (fun x ↦ P.real {ω | X ω ≤ x}) := fun x₁ x₂ hx ↦
    measureReal_mono fun _ h1 ↦ h1.trans hx
  exact h1.measurable.div h2.measurable

@[fun_prop]
lemma measurable_condPointCDF {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (y : ℝ) :
    Measurable (fun x ↦ condPointCDF X Y P y x) :=
  (Kernel.measurable_coe (condDistrib Y X P) measurableSet_Iic).ennreal_toReal

/-- Map representation of `condTailCDF`: equals
`(cond (P.map (X, Y)) (Ioi x ×ˢ univ)).real (univ ×ˢ Iic y)`. -/
lemma condTailCDF_eq_map {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : Measurable X) (hY : Measurable Y) (y x : ℝ) :
    condTailCDF X Y P y x =
      (cond (P.map fun ω ↦ (X ω, Y ω)) (Set.Ioi x ×ˢ Set.univ)).real (Set.univ ×ˢ Set.Iic y) := by
  have hm1 : MeasurableSet {ω | x < X ω} := hX measurableSet_Ioi
  have hm2 : MeasurableSet (Set.Ioi x ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hpre1 : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.Ioi x ×ˢ (Set.univ : Set ℝ)) = {ω | x < X ω} := by
    ext ω; simp
  have hpre2 : (fun ω ↦ (X ω, Y ω)) ⁻¹'
      ((Set.Ioi x ×ˢ (Set.univ : Set ℝ)) ∩ (Set.univ ×ˢ Set.Iic y)) =
      {ω | x < X ω} ∩ {ω | Y ω ≤ y} := by
    ext ω; simp
  rw [condTailCDF_def, measureReal_def, measureReal_def, cond_apply hm1, cond_apply hm2,
    Measure.map_apply (hX.prodMk hY) hm2,
    Measure.map_apply (hX.prodMk hY) (hm2.inter (MeasurableSet.univ.prod measurableSet_Iic)),
    hpre1, hpre2]

/-- Integral representation of `P.real {X ∈ A ∧ Y ≤ y}` in terms of `condPointCDF`. -/
lemma measureReal_Ioc_and_le_eq_integral_condPointCDF {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hX : Measurable X) (hY : Measurable Y)
    {A : Set ℝ} (hA : MeasurableSet A) (y : ℝ) :
    P.real {ω | X ω ∈ A ∧ Y ω ≤ y} = ∫ x in A, condPointCDF X Y P y x ∂(P.map X) := by
  have hpre : {ω | X ω ∈ A ∧ Y ω ≤ y} = (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ Set.Iic y) := by
    ext ω; simp
  have _ : IsFiniteMeasure (P.map fun ω ↦ (X ω, Y ω)) := inferInstance
  rw [hpre, ← map_measureReal_apply (hX.prodMk hY) (hA.prod measurableSet_Iic)]
  have hdis := compProd_map_condDistrib (μ := P) hX.aemeasurable hY.aemeasurable
  rw [← hdis, measureReal_def, Measure.compProd_apply_prod hA measurableSet_Iic]
  have hfin : ∀ᵐ x ∂(P.map X).restrict A, condDistrib Y X P x (Set.Iic y) < ⊤ :=
    Eventually.of_forall fun x ↦ measure_lt_top _ _
  rw [← integral_toReal ((Kernel.measurable_coe _ measurableSet_Iic).aemeasurable) hfin]
  rfl

end ConditionalCDFs

/-! ### 3. Joshi–Nagaraja Finite-Sample Joint Concomitant Disintegration -/

section JoshiNagarajaDisintegration

private def splitFinPermEquiv (m k : ℕ) :
    (Fin (m + 1 + k) → ℝ × ℝ) ≃ ((Fin m → ℝ × ℝ) × (ℝ × ℝ)) × (Fin k → ℝ × ℝ) where
  toFun z := ((fun i : Fin m ↦ z ⟨i.1, by omega⟩, z ⟨m, by omega⟩),
    fun j : Fin k ↦ z ⟨m + 1 + j.1, by omega⟩)
  invFun p r := if h1 : r.1 < m then p.1.1 ⟨r.1, h1⟩
    else if h2 : r.1 = m then p.1.2 else p.2 ⟨r.1 - (m + 1), by omega⟩
  left_inv z := by
    funext r; by_cases h1 : r.1 < m
    · simp [h1]
    · by_cases h2 : r.1 = m
      · have hr : (⟨m, by omega⟩ : Fin (m + 1 + k)) = r := Fin.ext h2.symm
        simp [h2, hr]
      · have hgt : m + 1 + (r.1 - (m + 1)) = r.1 := by omega
        simp [h1, h2, hgt]
  right_inv p := by
    rcases p with ⟨⟨u, q⟩, v⟩
    refine Prod.ext (Prod.ext (by funext i; simp [i.isLt]) (by simp)) ?_
    funext j; have h1 : ¬ m + 1 + j.1 < m := by omega
    have h2 : m + 1 + j.1 ≠ m := by omega
    have h3 : m + 1 + j.1 - (m + 1) = j.1 := by omega
    simp [h1, h2, h3]

private def splitFinPairMeasurableEquiv (m k : ℕ) :
    (Fin (m + 1 + k) → ℝ × ℝ) ≃ᵐ ((Fin m → ℝ × ℝ) × (ℝ × ℝ)) × (Fin k → ℝ × ℝ) where
  toEquiv := splitFinPermEquiv m k
  measurable_toFun := ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
    (measurable_pi_apply _)).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun r ↦ by
    dsimp [splitFinPermEquiv]; split_ifs
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    · exact measurable_snd.comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

private lemma measurePreserving_splitFinPair (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (m k : ℕ) :
    MeasurePreserving (splitFinPairMeasurableEquiv m k)
      (Measure.pi fun _ : Fin (m + 1 + k) ↦ ν)
      (((Measure.pi fun _ : Fin m ↦ ν).prod ν).prod (Measure.pi fun _ : Fin k ↦ ν)) := by
  refine ⟨(splitFinPairMeasurableEquiv m k).measurable, ?_⟩
  let e₁ : Fin (m + 1 + k) ≃ (Fin m ⊕ Unit) ⊕ Fin k :=
    { toFun := fun r ↦ if h1 : r.1 < m then Sum.inl (Sum.inl ⟨r.1, h1⟩)
        else if h2 : r.1 = m then Sum.inl (Sum.inr ()) else Sum.inr ⟨r.1 - (m + 1), by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl (Sum.inl i) => ⟨i.1, by omega⟩
        | Sum.inl (Sum.inr ()) => ⟨m, by omega⟩
        | Sum.inr j => ⟨m + 1 + j.1, by omega⟩
      left_inv := fun r ↦ by
        by_cases h1 : r.1 < m
        · simp [h1]
        · by_cases h2 : r.1 = m
          · have hr : (⟨m, by omega⟩ : Fin (m + 1 + k)) = r := Fin.ext h2.symm
            simp [h2, hr]
          · ext; simp [h1, h2]; omega
      right_inv := fun s ↦ by
        rcases s with (i | ⟨⟩) | j
        · simp [i.isLt]
        · simp
        · have h1 : ¬ m + 1 + j.1 < m := by omega
          have h2 : m + 1 + j.1 ≠ m := by omega
          have h3 : m + 1 + j.1 - (m + 1) = j.1 := by omega
          simp [h1, h2, h3] }
  let mp₁ : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ) e₁)
      (Measure.pi fun _ : Fin (m + 1 + k) ↦ ν)
      (Measure.pi fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ν) :=
    measurePreserving_piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ν) e₁
  let mp₂ : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ))
      (Measure.pi fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ν)
      ((Measure.pi fun _ : Fin m ⊕ Unit ↦ ν).prod (Measure.pi fun _ : Fin k ↦ ν)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ν)
  let mp₃ : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ × ℝ))
      (Measure.pi fun _ : Fin m ⊕ Unit ↦ ν)
      ((Measure.pi fun _ : Fin m ↦ ν).prod (Measure.pi fun _ : Unit ↦ ν)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ν)
  let mp₄ : MeasurePreserving (MeasurableEquiv.funUnique Unit (ℝ × ℝ))
      (Measure.pi fun _ : Unit ↦ ν) ν := measurePreserving_funUnique ν Unit
  let mp_left : MeasurePreserving
      (Prod.map id (MeasurableEquiv.funUnique Unit (ℝ × ℝ)) ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ × ℝ))
      (Measure.pi fun _ : Fin m ⊕ Unit ↦ ν) ((Measure.pi fun _ : Fin m ↦ ν).prod ν) :=
    ((MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ ν)).prod mp₄).comp mp₃
  let mp_all := (mp_left.prod (MeasurePreserving.id (Measure.pi fun _ : Fin k ↦ ν))).comp
    (mp₂.comp mp₁)
  have hfun : (splitFinPairMeasurableEquiv m k : (Fin (m + 1 + k) → ℝ × ℝ) → _) =
      Prod.map (Prod.map id (MeasurableEquiv.funUnique Unit (ℝ × ℝ)) ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ × ℝ)) id ∘
      MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ) ∘
      MeasurableEquiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ) e₁ := by
    funext z; refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext i
      change z ⟨i.1, _⟩ = (Equiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ) e₁ z)
        (Sum.inl (Sum.inl i))
      simpa [e₁] using (Equiv.piCongrLeft_apply_apply
        (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ) e₁ z (e₁.symm (Sum.inl (Sum.inl i)))).symm
    · change z ⟨m, _⟩ = (Equiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ) e₁ z)
        (Sum.inl (Sum.inr ()))
      simpa [e₁] using (Equiv.piCongrLeft_apply_apply
        (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ) e₁ z (e₁.symm (Sum.inl (Sum.inr ())))).symm
    · funext j
      change z ⟨m + 1 + j.1, _⟩ =
        (Equiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ) e₁ z) (Sum.inr j)
      have h1 : ¬ m + 1 + j.1 < m := by omega
      have h2 : m + 1 + j.1 ≠ m := by omega
      simpa [e₁, h1, h2] using (Equiv.piCongrLeft_apply_apply
        (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ × ℝ) e₁ z (e₁.symm (Sum.inr j))).symm
  have hres := mp_all.map_eq; rw [← hfun] at hres; exact hres

private lemma strictMono_splitFinPair_iff (m k : ℕ) (z : Fin (m + 1 + k) → ℝ × ℝ) :
    StrictMono (fun r ↦ (z r).1) ↔
      (StrictMono (fun i ↦ ((splitFinPairMeasurableEquiv m k z).1.1 i).1) ∧
          ∀ i : Fin m, ((splitFinPairMeasurableEquiv m k z).1.1 i).1 <
            ((splitFinPairMeasurableEquiv m k z).1.2).1) ∧
        (StrictMono (fun j ↦ ((splitFinPairMeasurableEquiv m k z).2 j).1) ∧
          ∀ j : Fin k, ((splitFinPairMeasurableEquiv m k z).1.2).1 <
            ((splitFinPairMeasurableEquiv m k z).2 j).1) := by
  change StrictMono (fun r ↦ (z r).1) ↔
    (StrictMono (fun i : Fin m ↦ (z ⟨i.1, by omega⟩).1) ∧
        ∀ i : Fin m, (z ⟨i.1, by omega⟩).1 < (z ⟨m, by omega⟩).1) ∧
      (StrictMono (fun j : Fin k ↦ (z ⟨m + 1 + j.1, by omega⟩).1) ∧
        ∀ j : Fin k, (z ⟨m, by omega⟩).1 < (z ⟨m + 1 + j.1, by omega⟩).1)
  constructor
  · intro hz; refine ⟨⟨fun i₁ i₂ h ↦ hz (Fin.mk_lt_mk.mpr h),
        fun i ↦ hz (Fin.mk_lt_mk.mpr i.isLt)⟩,
      ⟨fun j₁ j₂ h ↦ hz (Fin.mk_lt_mk.mpr (by omega)), fun j ↦ hz (Fin.mk_lt_mk.mpr (by omega))⟩⟩
  · rintro ⟨⟨hlo, hlo_lt⟩, ⟨hhi, hhi_gt⟩⟩ a b hab
    have hab' : a.1 < b.1 := hab
    by_cases ha : a.1 < m
    · by_cases hb : b.1 < m
      · exact hlo (a := ⟨a.1, ha⟩) (b := ⟨b.1, hb⟩) hab'
      · by_cases hbm : b.1 = m
        · have hb_eq : b = ⟨m, by omega⟩ := Fin.ext hbm
          simpa only [← hb_eq] using hlo_lt ⟨a.1, ha⟩
        · have hb_eq : b = ⟨m + 1 + (b.1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
          simpa only [← hb_eq] using (hlo_lt ⟨a.1, ha⟩).trans (hhi_gt ⟨b.1 - (m + 1), by omega⟩)
    · by_cases ham : a.1 = m
      · have ha_eq : a = ⟨m, by omega⟩ := Fin.ext ham
        have hb_eq : b = ⟨m + 1 + (b.1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        simpa only [← ha_eq, ← hb_eq] using hhi_gt ⟨b.1 - (m + 1), by omega⟩
      · have ha_eq : a = ⟨m + 1 + (a.1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        have hb_eq : b = ⟨m + 1 + (b.1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        simpa only [← ha_eq, ← hb_eq] using hhi (a := ⟨a.1 - (m + 1), by omega⟩)
          (b := ⟨b.1 - (m + 1), by omega⟩) (Fin.mk_lt_mk.mpr (by omega))

private lemma pair_chamber_decomp (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν.fst] (n : ℕ) {E : Set (Fin n → ℝ × ℝ)} (hE : MeasurableSet E) :
    (Measure.pi fun _ : Fin n ↦ ν) {z | (fun i ↦ z (Tuple.sort (fun j ↦ (z j).1) i)) ∈ E} =
      (n.factorial : ℝ≥0∞) *
        (Measure.pi fun _ : Fin n ↦ ν) (E ∩ {z | StrictMono (fun j ↦ (z j).1)}) := by
  classical
  let ρ : Measure (Fin n → ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let sortPair : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) :=
    fun z i ↦ z (Tuple.sort (fun j ↦ (z j).1) i)
  let C : Equiv.Perm (Fin n) → Set (Fin n → ℝ × ℝ) :=
    fun σ ↦ {z | StrictMono (fun i ↦ (z (σ i)).1)}
  have hmono : MeasurableSet {z : Fin n → ℝ × ℝ | StrictMono (fun j ↦ (z j).1)} :=
    TauCeti.measurableSet_setOf_strictMono.preimage
      (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
  have hC (σ : Equiv.Perm (Fin n)) : MeasurableSet (C σ) :=
    hmono.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))
  have hdis : Pairwise (fun σ τ ↦ Disjoint (C σ) (C τ)) := by
    intro σ τ hστ
    refine disjoint_left.mpr fun z hzσ hzτ ↦ hστ ?_
    have heq := Tuple.unique_monotone (f := fun j ↦ (z j).1) hzσ.monotone hzτ.monotone
    have hinj : Function.Injective (fun j ↦ (z j).1) := fun a b hab ↦ by
      have ha : (z (σ (σ.symm a))).1 = (z (σ (σ.symm b))).1 := by simpa using hab
      simpa using congrArg σ (hzσ.injective ha)
    exact DFunLike.ext _ _ fun i ↦ hinj (congrFun heq i)
  have hcover : ∀ᵐ z ∂ρ, z ∈ ⋃ σ, C σ := by
    have _ : NullSingletonClass (ν.map Prod.fst) := ‹NullSingletonClass ν.fst›
    have hne : ∀ᵐ z ∂ρ, ∀ i j : Fin n, i ≠ j → (z i).1 ≠ (z j).1 := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
      · have hmap : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1} :=
          measurableSet_eq_fun (measurable_fst.comp measurable_fst)
            (measurable_fst.comp measurable_snd)
        have hproj : Measurable (fun z : Fin n → ℝ × ℝ ↦ (z i, z j)) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have hset : {z : Fin n → ℝ × ℝ | ¬ (i ≠ j → (z i).1 ≠ (z j).1)} =
            (fun z ↦ (z i, z j)) ⁻¹' {p | p.1.1 = p.2.1} := by
          ext z; simp [hij]
        rw [ae_iff, hset, ← Measure.map_apply hproj hmap]
        have hpair : ρ.map (fun z ↦ (z i, z j)) = ν.prod ν := by
          have hind : IndepFun (fun z : Fin n → ℝ × ℝ ↦ z i) (fun z ↦ z j) ρ :=
            (iIndepFun_pi (X := fun _ ↦ (id : ℝ × ℝ → ℝ × ℝ)) fun _ ↦ aemeasurable_id).indepFun hij
          rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
              (measurable_pi_apply j).aemeasurable,
            (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq,
            (measurePreserving_eval (fun _ : Fin n ↦ ν) j).map_eq]
        rw [hpair, Measure.prod_apply hmap]
        have hnull (a : ℝ × ℝ) : ν {b : ℝ × ℝ | a.1 = b.1} = 0 := by
          have hpre : {b : ℝ × ℝ | a.1 = b.1} = Prod.fst ⁻¹' {a.1} := by ext b; simp [eq_comm]
          rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton a.1)]
          exact measure_singleton a.1
        simp [hnull]
    filter_upwards [hne] with z hz
    refine Set.mem_iUnion.mpr ⟨Tuple.sort (fun j ↦ (z j).1), ?_⟩
    exact (Tuple.monotone_sort (fun j ↦ (z j).1)).strictMono_of_injective
      ((Function.injective_iff_pairwise_ne.mpr hz).comp (Tuple.sort (fun j ↦ (z j).1)).injective)
  have hpart : ρ = Measure.sum fun σ ↦ ρ.restrict (C σ) := by
    rw [← Measure.restrict_iUnion hdis hC, Measure.restrict_eq_self_of_ae_mem hcover]
  have hsort_meas : Measurable sortPair := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have h1 : Measurable (fun z : Fin n → ℝ × ℝ ↦ (z (Tuple.sort (fun j ↦ (z j).1) i)).1) :=
      (measurable_concomitant n i).comp
        ((measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)))
    have h2 : Measurable (fun z : Fin n → ℝ × ℝ ↦ (z (Tuple.sort (fun j ↦ (z j).1) i)).2) :=
      (measurable_concomitant n i).comp
        ((measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j)))
    exact h1.prodMk h2
  have hterm (σ : Equiv.Perm (Fin n)) :
      (ρ.restrict (C σ)) (sortPair ⁻¹' E) = ρ (E ∩ {z | StrictMono (fun j ↦ (z j).1)}) := by
    have hperm : MeasurePreserving (fun z : Fin n → ℝ × ℝ ↦ z ∘ σ) ρ ρ := by
      convert measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) σ.symm using 1
      funext z i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hsort_eq : ∀ z ∈ C σ, sortPair z = z ∘ σ := fun z hz ↦ by
      have heq : Tuple.sort (fun j ↦ (z j).1) = σ := by
        symm
        rw [Tuple.eq_sort_iff]
        refine ⟨hz.monotone, fun i j _ heq_val ↦ ?_⟩
        have hij : i = j := hz.injective heq_val
        subst hij
        exact le_rfl
      funext i
      simp [sortPair, heq]
    have hpre_eq : C σ ∩ sortPair ⁻¹' E = C σ ∩ (fun z ↦ z ∘ σ) ⁻¹' E := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, hsort_eq z hz ▸ h⟩, fun ⟨hz, h⟩ ↦ ⟨hz, (hsort_eq z hz).symm ▸ h⟩⟩
    rw [Measure.restrict_apply (hsort_meas hE), Set.inter_comm (sortPair ⁻¹' E) (C σ), hpre_eq,
      show C σ = (fun z : Fin n → ℝ × ℝ ↦ z ∘ σ) ⁻¹' {z | StrictMono (fun j ↦ (z j).1)} from rfl,
      ← Set.preimage_inter, Set.inter_comm]
    exact hperm.measure_preimage (hE.inter hmono).nullMeasurableSet
  have hpre_eq : {z | sortPair z ∈ E} = sortPair ⁻¹' E := rfl
  change ρ {z | sortPair z ∈ E} = _
  rw [hpre_eq]; conv_lhs => rw [hpart]
  rw [Measure.sum_apply _ (hsort_meas hE)]
  simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]; rfl

private lemma slice_factor_chamber (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (m : ℕ) (S : Set ℝ) (hS : MeasurableSet S) (v : ℝ)
    (hnull : ν {p : ℝ × ℝ | p.1 ∈ S} ≠ 0 →
      ((Measure.pi fun _ : Fin m ↦ ν)
        {u | StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 ∈ S ∧ (u i).2 ≤ v} =
      ENNReal.ofReal ((cond ν (S ×ˢ Set.univ)).real (Set.univ ×ˢ Set.Iic v) ^ m) *
        ((Measure.pi fun _ : Fin m ↦ ν.fst)
          {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ S}))) :
    ((Measure.pi fun _ : Fin m ↦ ν)
      {u | StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 ∈ S ∧ (u i).2 ≤ v}) =
    ENNReal.ofReal ((cond ν (S ×ˢ Set.univ)).real (Set.univ ×ˢ Set.Iic v) ^ m) *
      ((Measure.pi fun _ : Fin m ↦ ν.fst)
        {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ S}) := by
  by_cases h0 : ν {p : ℝ × ℝ | p.1 ∈ S} = 0
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp only [pow_zero, ENNReal.ofReal_one, one_mul]
      have h1 : {u : Fin 0 → ℝ × ℝ | StrictMono (fun i ↦ (u i).1) ∧
          ∀ i : Fin 0, (u i).1 ∈ S ∧ (u i).2 ≤ v} = Set.univ := by
        ext u; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
      have h2 : {u : Fin 0 → ℝ | StrictMono u ∧ ∀ i : Fin 0, u i ∈ S} = Set.univ := by
        ext u; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
      rw [h1, h2, measure_univ, measure_univ]
    · have hmu0 : ν.fst S = 0 := by rw [Measure.fst_apply hS]; exact h0
      have h1 : (Measure.pi fun _ : Fin m ↦ ν)
          {u | StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 ∈ S ∧ (u i).2 ≤ v} = 0 := by
        refine le_antisymm ?_ bot_le
        have hsub : {u : Fin m → ℝ × ℝ | StrictMono (fun i ↦ (u i).1) ∧
            ∀ i : Fin m, (u i).1 ∈ S ∧ (u i).2 ≤ v} ⊆
            Set.univ.pi (fun _ : Fin m ↦ S ×ˢ Set.univ) :=
          fun u ⟨_, hu⟩ i _ ↦ ⟨(hu i).1, Set.mem_univ _⟩
        calc _ ≤ (Measure.pi fun _ : Fin m ↦ ν) (Set.univ.pi fun _ : Fin m ↦ S ×ˢ Set.univ) :=
            measure_mono hsub
          _ = ν (S ×ˢ Set.univ) ^ m := by simp [Measure.pi_pi]
          _ = 0 := by
            rw [show S ×ˢ (Set.univ : Set ℝ) = {p : ℝ × ℝ | p.1 ∈ S} by ext p; simp, h0,
              zero_pow hm0]
      have h2 : (Measure.pi fun _ : Fin m ↦ ν.fst)
          {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ S} = 0 := by
        refine le_antisymm ?_ bot_le
        have hsub : {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ S} ⊆
            Set.univ.pi (fun _ : Fin m ↦ S) := fun u ⟨_, hu⟩ i _ ↦ hu i
        calc _ ≤ (Measure.pi fun _ : Fin m ↦ ν.fst) (Set.univ.pi fun _ : Fin m ↦ S) :=
            measure_mono hsub
          _ = ν.fst S ^ m := by simp [Measure.pi_pi]
          _ = 0 := by rw [hmu0, zero_pow hm0]
      rw [h1, h2, mul_zero]
  · exact hnull h0

private lemma chamber_slice_eq_ofReal_mul (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν.fst] (m : ℕ) (S : Set ℝ) (hS : MeasurableSet S) (v : ℝ) :
    ((Measure.pi fun _ : Fin m ↦ ν)
      {u | StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 ∈ S ∧ (u i).2 ≤ v}) =
    ENNReal.ofReal ((cond ν (S ×ˢ Set.univ)).real (Set.univ ×ˢ Set.Iic v) ^ m) *
      ((Measure.pi fun _ : Fin m ↦ ν.fst)
        {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ S}) := by
  refine slice_factor_chamber ν m S hS v fun h0 ↦ ?_
  have hS_prod_ne0 : ν (S ×ˢ Set.univ) ≠ 0 := by
    simpa only [show S ×ˢ (Set.univ : Set ℝ) = {p : ℝ × ℝ | p.1 ∈ S} by ext p; simp] using h0
  have hS_prod_top : ν (S ×ˢ Set.univ) ≠ ⊤ := measure_ne_top ν _
  have hμS_ne0 : ν.fst S ≠ 0 := by rwa [Measure.fst_apply hS]
  have hμS_top : ν.fst S ≠ ⊤ := measure_ne_top ν.fst _
  let ν_S : Measure (ℝ × ℝ) := cond ν (S ×ˢ Set.univ)
  let _ : IsProbabilityMeasure ν_S := cond_isProbabilityMeasure hS_prod_ne0
  let _ : NullSingletonClass ν_S.fst := ⟨fun a ↦ by
    rw [Measure.fst_apply (measurableSet_singleton a), cond_apply (hS.prod MeasurableSet.univ),
      measure_mono_null Set.inter_subset_right
        (by rw [← Measure.fst_apply (measurableSet_singleton a)]; exact measure_singleton a),
      mul_zero]⟩
  let ρm : Measure (Fin m → ℝ × ℝ) := Measure.pi fun _ : Fin m ↦ ν
  have hpi_nu : (Measure.pi fun _ : Fin m ↦ ν_S) =
      ((ν (S ×ˢ Set.univ))⁻¹ ^ m) •
        ρm.restrict (Set.univ.pi fun _ : Fin m ↦ S ×ˢ Set.univ) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin m ↦ S ×ˢ Set.univ) =
        Set.univ.pi (fun i ↦ (S ×ˢ Set.univ) ∩ s i) := by ext u; simp [and_comm, forall_and]
    rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, Measure.pi_pi,
      smul_eq_mul, show (ν (S ×ˢ Set.univ))⁻¹ ^ m = ∏ _ : Fin m, (ν (S ×ˢ Set.univ))⁻¹ by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (cond_apply (hS.prod MeasurableSet.univ) ν (s i)).symm
  let E_v : Set (Fin m → ℝ × ℝ) := {u | ∀ i : Fin m, (u i).2 ≤ v}
  have hE_v : MeasurableSet E_v := by
    rw [show E_v = ⋂ i : Fin m, {u : Fin m → ℝ × ℝ | (u i).2 ≤ v} by ext u; simp [E_v]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (measurable_snd.comp (measurable_pi_apply i)) measurable_const
  have hch := pair_chamber_decomp ν_S m hE_v
  have hpi_v :
      (Measure.pi fun _ : Fin m ↦ ν_S)
          {u | (fun i ↦ u (Tuple.sort (fun j ↦ (u j).1) i)) ∈ E_v} =
        ENNReal.ofReal (ν_S.real (Set.univ ×ˢ Set.Iic v) ^ m) := by
    have hperm_inv :
        {u : Fin m → ℝ × ℝ | (fun i ↦ u (Tuple.sort (fun j ↦ (u j).1) i)) ∈ E_v} =
          Set.univ.pi (fun _ : Fin m ↦ Set.univ ×ˢ Set.Iic v) := by
      ext u; simp only [Set.mem_ofPred_eq, E_v, Set.mem_univ_pi, Set.mem_prod, Set.mem_univ,
        true_and]
      exact ⟨fun hu j ↦ by simpa using hu ((Tuple.sort (fun r ↦ (u r).1)).symm j), fun hu i ↦ hu _⟩
    rw [hperm_inv, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
      ENNReal.ofReal_pow measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hmono_nu : MeasurableSet {u : Fin m → ℝ × ℝ | StrictMono (fun i ↦ (u i).1)} :=
    TauCeti.measurableSet_setOf_strictMono.preimage
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hset_nu :
      E_v ∩ {u | StrictMono (fun i ↦ (u i).1)} ∩ (Set.univ.pi fun _ : Fin m ↦ S ×ˢ Set.univ) =
        {u | StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 ∈ S ∧ (u i).2 ≤ v} := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_v, Set.mem_univ_pi, Set.mem_prod,
      Set.mem_univ, and_true]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, fun i ↦ ⟨h3 i, h1 i⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨fun i ↦ (h2 i).2, h1⟩, fun i ↦ (h2 i).1⟩⟩
  rw [hpi_v, hpi_nu, smul_apply, Measure.restrict_apply (hE_v.inter hmono_nu), hset_nu,
    smul_eq_mul] at hch
  have hord_mu :
      (Measure.pi fun _ : Fin m ↦ ν.fst)
          {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ S} =
        (m.factorial : ℝ≥0∞)⁻¹ * ν.fst S ^ m := by
    let μ_S : Measure ℝ := cond ν.fst S
    let _ : IsProbabilityMeasure μ_S := cond_isProbabilityMeasure hμS_ne0
    let _ : NullSingletonClass μ_S := ⟨fun a ↦ by
      rw [cond_apply hS]
      exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_right (measure_singleton a))⟩
    have hpi_mu : (Measure.pi fun _ : Fin m ↦ μ_S) =
        ((ν.fst S)⁻¹ ^ m) •
          (Measure.pi fun _ : Fin m ↦ ν.fst).restrict (Set.univ.pi fun _ : Fin m ↦ S) := by
      refine Measure.pi_eq fun s hs ↦ ?_
      have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin m ↦ S) =
          Set.univ.pi (fun i ↦ S ∩ s i) := by ext u; simp [and_comm, forall_and]
      rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, Measure.pi_pi,
        smul_eq_mul, show (ν.fst S)⁻¹ ^ m = ∏ _ : Fin m, (ν.fst S)⁻¹ by simp,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (cond_apply hS ν.fst (s i)).symm
    have h1 : (Measure.pi fun _ : Fin m ↦ μ_S).map
        (fun u i ↦ TauCeti.orderStatistic i u) Set.univ = 1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ
    rw [TauCeti.Probability.map_orderStatistics_pi, smul_apply,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hpi_mu, smul_apply,
      Measure.restrict_apply TauCeti.measurableSet_setOf_strictMono, nsmul_eq_mul,
      smul_eq_mul] at h1
    rw [show {u : Fin m → ℝ | StrictMono u} ∩ (Set.univ.pi fun _ : Fin m ↦ S) =
        {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ S} by ext u; simp] at h1
    have hfac0 : (m.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac_top : (m.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hpow0 : ν.fst S ^ m ≠ 0 := pow_ne_zero m hμS_ne0
    have hpow_top : ν.fst S ^ m ≠ ⊤ := ENNReal.pow_ne_top hμS_top
    have hcancel : ((m.factorial : ℝ≥0∞)⁻¹ * ν.fst S ^ m) *
        ((m.factorial : ℝ≥0∞) * (ν.fst S)⁻¹ ^ m) = 1 := by
      rw [← ENNReal.inv_pow, mul_mul_mul_comm, ENNReal.inv_mul_cancel hfac0 hfac_top,
        ENNReal.mul_inv_cancel hpow0 hpow_top, mul_one]
    calc (Measure.pi fun _ : Fin m ↦ ν.fst)
          {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ S} = 1 * _ := (one_mul _).symm
      _ = ((m.factorial : ℝ≥0∞)⁻¹ * ν.fst S ^ m) *
            ((m.factorial : ℝ≥0∞) * ((ν.fst S)⁻¹ ^ m *
              (Measure.pi fun _ : Fin m ↦ ν.fst)
                {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ S})) := by
        rw [← hcancel]; ring
      _ = (m.factorial : ℝ≥0∞)⁻¹ * ν.fst S ^ m := by rw [h1, mul_one]
  have hfac0 : (m.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac_top : (m.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow0 : ν (S ×ˢ Set.univ) ^ m ≠ 0 := pow_ne_zero m hS_prod_ne0
  have hpow_top : ν (S ×ˢ Set.univ) ^ m ≠ ⊤ := ENNReal.pow_ne_top hS_prod_top
  have hS_eq : ν.fst S = ν (S ×ˢ Set.univ) := by rw [Measure.fst_apply hS]; congr 1; ext p; simp
  rw [hord_mu, hS_eq]
  have hinv_cancel :
      ((m.factorial : ℝ≥0∞) * (ν (S ×ˢ Set.univ))⁻¹ ^ m) *
        ((m.factorial : ℝ≥0∞)⁻¹ * ν (S ×ˢ Set.univ) ^ m) = 1 := by
    rw [← ENNReal.inv_pow, mul_mul_mul_comm, ENNReal.mul_inv_cancel hfac0 hfac_top,
      ENNReal.inv_mul_cancel hpow0 hpow_top, mul_one]
  calc ρm {u | StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 ∈ S ∧ (u i).2 ≤ v} =
        1 * _ := (one_mul _).symm
    _ = ((m.factorial : ℝ≥0∞)⁻¹ * ν (S ×ˢ Set.univ) ^ m) *
          ((m.factorial : ℝ≥0∞) * ((ν (S ×ˢ Set.univ))⁻¹ ^ m *
            ρm {u | StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 ∈ S ∧ (u i).2 ≤ v})) := by
      rw [← hinv_cancel]; ring
    _ = ((m.factorial : ℝ≥0∞)⁻¹ * ν (S ×ˢ Set.univ) ^ m) *
          ENNReal.ofReal (ν_S.real (Set.univ ×ˢ Set.Iic v) ^ m) := by rw [hch]
    _ = ENNReal.ofReal (ν_S.real (Set.univ ×ˢ Set.Iic v) ^ m) *
          ((m.factorial : ℝ≥0∞)⁻¹ * ν (S ×ˢ Set.univ) ^ m) := mul_comm _ _

/-- **Joshi–Nagaraja finite-sample joint concomitant disintegration**:
for i.i.d. bivariate real pairs `(X j, Y j)_{j ∈ ℕ}` with atomless `X`-marginal
`NullSingletonClass (P.map (X 0))` and integers `0 < k < n`, the finite-sample joint CDF of
`(V₁, V₂) = (topConcomitantsMax X Y n k, bulkConcomitantsMax X Y n k)` disintegrates against
the law of the threshold order statistic `X_{(n - k : n)}` as
`P.real {V₁ ≤ v₁ ∧ V₂ ≤ v₂} = ∫ x, F₁^k * F₂^(n - k - 1) * F₃ dP_{X_{(n - k : n)}}`. -/
theorem measureReal_topConcomitantsMax_and_bulkConcomitantsMax_le_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ} (hindep : iIndepFun (fun j ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ j, IdentDistrib (fun ω ↦ (X j ω, Y j ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j))
    [NullSingletonClass (P.map (X 0))] {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (v₁ v₂ : ℝ) :
    P.real {ω | topConcomitantsMax X Y n k ω ≤ v₁ ∧ bulkConcomitantsMax X Y n k ω ≤ v₂} =
      ∫ x, condTailCDF (X 0) (Y 0) P v₁ x ^ k *
          condBulkCDF (X 0) (Y 0) P v₂ x ^ (n - k - 1) *
          condPointCDF (X 0) (Y 0) P v₂ x
        ∂(P.map (thresholdOrderStat X n k)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + k := ⟨n - k - 1, by omega⟩
  rw [show m + 1 + k - k - 1 = m by omega]
  let ν : Measure (ℝ × ℝ) := P.map (fun ω ↦ (X 0 ω, Y 0 ω))
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff ((hX 0).prodMk (hY 0)).aemeasurable).mpr inferInstance
  have hν_fst : ν.fst = P.map (X 0) := Measure.fst_map_prodMk (hX 0) (hY 0)
  let _ : NullSingletonClass ν.fst := by rw [hν_fst]; infer_instance
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  let ρm : Measure (Fin m → ℝ × ℝ) := Measure.pi fun _ : Fin m ↦ ν
  let ρk : Measure (Fin k → ℝ × ℝ) := Measure.pi fun _ : Fin k ↦ ν
  let ρn : Measure (Fin (m + 1 + k) → ℝ × ℝ) := Measure.pi fun _ : Fin (m + 1 + k) ↦ ν
  let prefixZ : Ω → Fin (m + 1 + k) → ℝ × ℝ := fun ω j ↦ (X j ω, Y j ω)
  have hlaw_prefix : HasLaw prefixZ ρn P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun j ↦
      ⟨((hX j).prodMk (hY j)).aemeasurable, (hident j).map_eq⟩
  let E : Set (Fin (m + 1 + k) → ℝ × ℝ) :=
    {z | (∀ i : Fin m, (z ⟨i.1, by omega⟩).2 ≤ v₂) ∧
      (z ⟨m, by omega⟩).2 ≤ v₂ ∧
      ∀ j : Fin k, (z ⟨m + 1 + j.1, by omega⟩).2 ≤ v₁}
  have hE : MeasurableSet E := by
    rw [show E = ((⋂ i : Fin m, {z : Fin (m + 1 + k) → ℝ × ℝ | (z ⟨i.1, by omega⟩).2 ≤ v₂}) ∩
        {z | (z ⟨m, by omega⟩).2 ≤ v₂}) ∩
        (⋂ j : Fin k, {z : Fin (m + 1 + k) → ℝ × ℝ | (z ⟨m + 1 + j.1, by omega⟩).2 ≤ v₁}) by
      ext z; simp only [E, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; tauto]
    exact ((MeasurableSet.iInter fun i : Fin m ↦
      measurableSet_le (measurable_snd.comp (measurable_pi_apply _)) measurable_const).inter
      (measurableSet_le (measurable_snd.comp (measurable_pi_apply _)) measurable_const)).inter
      (MeasurableSet.iInter fun j : Fin k ↦
        measurableSet_le (measurable_snd.comp (measurable_pi_apply _)) measurable_const)
  have hpre_event :
      {ω | topConcomitantsMax X Y (m + 1 + k) k ω ≤ v₁ ∧
          bulkConcomitantsMax X Y (m + 1 + k) k ω ≤ v₂} =
        prefixZ ⁻¹' {z | (fun i ↦ z (Tuple.sort (fun j ↦ (z j).1) i)) ∈ E} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage,
      topConcomitantsMax_le_iff _ _ hk0 hkn.le, bulkConcomitantsMax_le_iff _ _ hkn, E]
    constructor
    · rintro ⟨htop, hbulk⟩; refine ⟨fun i ↦ ?_, ?_, fun j ↦ ?_⟩
      · simpa [concomitant_def, prefixZ] using hbulk ⟨i.1, by omega⟩
      · simpa [concomitant_def, prefixZ] using hbulk ⟨m, by omega⟩
      · have h := htop j
        simpa [concomitant_def, prefixZ, show m + 1 + k - k + j.1 = m + 1 + j.1 by omega] using h
    · rintro ⟨hlo, hmid, hhi⟩; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · have h := hhi j
        simpa [concomitant_def, prefixZ, show m + 1 + k - k + j.1 = m + 1 + j.1 by omega] using h
      · by_cases hi : i.1 < m
        · simpa [concomitant_def, prefixZ] using hlo ⟨i.1, hi⟩
        · have him : i.1 = m := by
            have hilt : i.1 < m + 1 + k - k := i.isLt
            omega
          have hi_eq : (⟨i.1, by omega⟩ : Fin (m + 1 + k)) = ⟨m, by omega⟩ := Fin.ext him
          simpa [concomitant_def, prefixZ, hi_eq] using hmid
  have hsort_meas : Measurable (fun z : Fin (m + 1 + k) → ℝ × ℝ ↦
      fun i ↦ z (Tuple.sort (fun j ↦ (z j).1) i)) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_concomitant (m + 1 + k) i).comp
        ((measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)))).prodMk
        ((measurable_concomitant (m + 1 + k) i).comp
          ((measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
            (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j))))
  have hP_eq :
      P {ω | topConcomitantsMax X Y (m + 1 + k) k ω ≤ v₁ ∧
          bulkConcomitantsMax X Y (m + 1 + k) k ω ≤ v₂} =
        ((m + 1 + k).factorial : ℝ≥0∞) * ρn (E ∩ {z | StrictMono (fun j ↦ (z j).1)}) := by
    rw [hpre_event, show {z : Fin (m + 1 + k) → ℝ × ℝ |
        (fun i ↦ z (Tuple.sort (fun j ↦ (z j).1) i)) ∈ E} =
        (fun z i ↦ z (Tuple.sort (fun j ↦ (z j).1) i)) ⁻¹' E from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw_prefix.aemeasurable (hsort_meas hE),
      hlaw_prefix.map_eq]
    exact pair_chamber_decomp ν (m + 1 + k) hE
  let S_lo : Set ((Fin m → ℝ × ℝ) × ℝ) :=
    {p | StrictMono (fun i ↦ (p.1 i).1) ∧ ∀ i : Fin m, (p.1 i).1 < p.2 ∧ (p.1 i).2 ≤ v₂}
  let S_hi : Set (ℝ × (Fin k → ℝ × ℝ)) :=
    {p | StrictMono (fun j ↦ (p.2 j).1) ∧ ∀ j : Fin k, p.1 < (p.2 j).1 ∧ (p.2 j).2 ≤ v₁}
  have hS_lo : MeasurableSet S_lo := by
    have h1 : MeasurableSet {u : Fin m → ℝ × ℝ | StrictMono (fun i ↦ (u i).1)} :=
      TauCeti.measurableSet_setOf_strictMono.preimage
        (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    rw [show S_lo = (Prod.fst ⁻¹' {u : Fin m → ℝ × ℝ | StrictMono (fun i ↦ (u i).1)}) ∩
        (⋂ i : Fin m, {p : (Fin m → ℝ × ℝ) × ℝ | (p.1 i).1 < p.2} ∩
          {p : (Fin m → ℝ × ℝ) × ℝ | (p.1 i).2 ≤ v₂}) by ext p; simp [S_lo]]
    exact (h1.preimage measurable_fst).inter (MeasurableSet.iInter fun i ↦
      (measurableSet_lt (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
        measurable_snd).inter
      (measurableSet_le (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
        measurable_const))
  have hS_hi : MeasurableSet S_hi := by
    have h1 : MeasurableSet {w : Fin k → ℝ × ℝ | StrictMono (fun j ↦ (w j).1)} :=
      TauCeti.measurableSet_setOf_strictMono.preimage
        (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
    rw [show S_hi = (Prod.snd ⁻¹' {w : Fin k → ℝ × ℝ | StrictMono (fun j ↦ (w j).1)}) ∩
        (⋂ j : Fin k, {p : ℝ × (Fin k → ℝ × ℝ) | p.1 < (p.2 j).1} ∩
          {p : ℝ × (Fin k → ℝ × ℝ) | (p.2 j).2 ≤ v₁}) by ext p; simp [S_hi]]
    exact (h1.preimage measurable_snd).inter (MeasurableSet.iInter fun j ↦
      (measurableSet_lt measurable_fst
        (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))).inter
      (measurableSet_le (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
        measurable_const))
  let E_split : Set (((Fin m → ℝ × ℝ) × (ℝ × ℝ)) × (Fin k → ℝ × ℝ)) :=
    {p | (p.1.1, p.1.2.1) ∈ S_lo ∧ p.1.2.2 ≤ v₂ ∧ (p.1.2.1, p.2) ∈ S_hi}
  have hE_split : MeasurableSet E_split :=
    (hS_lo.preimage ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))).inter
    ((measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_fst))
      measurable_const).inter
    (hS_hi.preimage ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      measurable_snd)))
  have hpre_split :
      splitFinPairMeasurableEquiv m k ⁻¹' E_split = E ∩ {z | StrictMono (fun j ↦ (z j).1)} := by
    ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, E_split, E,
      strictMono_splitFinPair_iff, S_lo, S_hi]
    change ((StrictMono (fun i : Fin m ↦ (z ⟨i.1, by omega⟩).1) ∧
          ∀ i : Fin m, (z ⟨i.1, by omega⟩).1 < (z ⟨m, by omega⟩).1 ∧
            (z ⟨i.1, by omega⟩).2 ≤ v₂) ∧ (z ⟨m, by omega⟩).2 ≤ v₂ ∧
        (StrictMono (fun j : Fin k ↦ (z ⟨m + 1 + j.1, by omega⟩).1) ∧
          ∀ j : Fin k, (z ⟨m, by omega⟩).1 < (z ⟨m + 1 + j.1, by omega⟩).1 ∧
            (z ⟨m + 1 + j.1, by omega⟩).2 ≤ v₁)) ↔
      ((∀ i : Fin m, (z ⟨i.1, by omega⟩).2 ≤ v₂) ∧ (z ⟨m, by omega⟩).2 ≤ v₂ ∧
          ∀ j : Fin k, (z ⟨m + 1 + j.1, by omega⟩).2 ≤ v₁) ∧
        ((StrictMono (fun i : Fin m ↦ (z ⟨i.1, by omega⟩).1) ∧
            ∀ i : Fin m, (z ⟨i.1, by omega⟩).1 < (z ⟨m, by omega⟩).1) ∧
          (StrictMono (fun j : Fin k ↦ (z ⟨m + 1 + j.1, by omega⟩).1) ∧
            ∀ j : Fin k, (z ⟨m, by omega⟩).1 < (z ⟨m + 1 + j.1, by omega⟩).1))
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩⟩
      exact ⟨⟨fun i ↦ (h2 i).2, h3, fun j ↦ (h5 j).2⟩,
        ⟨⟨h1, fun i ↦ (h2 i).1⟩, ⟨h4, fun j ↦ (h5 j).1⟩⟩⟩
    · rintro ⟨⟨h1, h2, h3⟩, ⟨⟨h4, h5⟩, ⟨h6, h7⟩⟩⟩
      exact ⟨⟨h4, fun i ↦ ⟨h5 i, h1 i⟩⟩, h2, ⟨h6, fun j ↦ ⟨h7 j, h3 j⟩⟩⟩
  have hρn_split :
      ρn (E ∩ {z | StrictMono (fun j ↦ (z j).1)}) = ((ρm.prod ν).prod ρk) E_split := by
    rw [← hpre_split]
    exact (measurePreserving_splitFinPair ν m k).measure_preimage hE_split.nullMeasurableSet
  let lo_mass : ℝ → ℝ≥0∞ :=
    fun x ↦ ρm {u | StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 < x ∧ (u i).2 ≤ v₂}
  let hi_mass : ℝ → ℝ≥0∞ :=
    fun x ↦ ρk {w | StrictMono (fun j ↦ (w j).1) ∧ ∀ j : Fin k, x < (w j).1 ∧ (w j).2 ≤ v₁}
  let lo_ord_mass : ℝ → ℝ≥0∞ :=
    fun x ↦ (Measure.pi fun _ : Fin m ↦ μ) {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i < x}
  let hi_ord_mass : ℝ → ℝ≥0∞ :=
    fun x ↦ (Measure.pi fun _ : Fin k ↦ μ) {w : Fin k → ℝ | StrictMono w ∧ ∀ j : Fin k, x < w j}
  have hlo_meas : Measurable lo_mass :=
    (show Monotone lo_mass from fun _ _ hx ↦ measure_mono fun _ ⟨hu, hlt⟩ ↦
      ⟨hu, fun i ↦ ⟨lt_of_lt_of_le (hlt i).1 hx, (hlt i).2⟩⟩).measurable
  have hhi_meas : Measurable hi_mass :=
    (show Antitone hi_mass from fun _ _ hx ↦ measure_mono fun _ ⟨hw, hgt⟩ ↦
      ⟨hw, fun j ↦ ⟨lt_of_le_of_lt hx (hgt j).1, (hgt j).2⟩⟩).measurable
  have hlo_ord_meas : Measurable lo_ord_mass :=
    (show Monotone lo_ord_mass from fun _ _ hx ↦
      measure_mono fun _ ⟨hu, hlt⟩ ↦ ⟨hu, fun i ↦ lt_of_lt_of_le (hlt i) hx⟩).measurable
  have hhi_ord_meas : Measurable hi_ord_mass :=
    (show Antitone hi_ord_mass from fun _ _ hx ↦
      measure_mono fun _ ⟨hw, hgt⟩ ↦ ⟨hw, fun j ↦ lt_of_le_of_lt hx (hgt j)⟩).measurable
  have hlo_factor (x : ℝ) :
      lo_mass x = ENNReal.ofReal (condBulkCDF (X 0) (Y 0) P v₂ x ^ m) * lo_ord_mass x := by
    have h1 := chamber_slice_eq_ofReal_mul ν m (Set.Iic x) measurableSet_Iic v₂
    have hcond_eq : condBulkCDF (X 0) (Y 0) P v₂ x =
        (cond ν (Set.Iic x ×ˢ Set.univ)).real (Set.univ ×ˢ Set.Iic v₂) := by
      have hm1 : MeasurableSet {ω | X 0 ω ≤ x} := (hX 0) measurableSet_Iic
      have hm2 : MeasurableSet (Set.Iic x ×ˢ (Set.univ : Set ℝ)) :=
        measurableSet_Iic.prod MeasurableSet.univ
      have hp1 : (fun ω ↦ (X 0 ω, Y 0 ω)) ⁻¹' (Set.Iic x ×ˢ Set.univ) = {ω | X 0 ω ≤ x} := by
        ext ω; simp
      have hp2 : (fun ω ↦ (X 0 ω, Y 0 ω)) ⁻¹'
          ((Set.Iic x ×ˢ Set.univ) ∩ (Set.univ ×ˢ Set.Iic v₂)) =
          {ω | X 0 ω ≤ x} ∩ {ω | Y 0 ω ≤ v₂} := by ext ω; simp
      rw [condBulkCDF_def, measureReal_def, measureReal_def, cond_apply hm1, cond_apply hm2,
        Measure.map_apply ((hX 0).prodMk (hY 0)) hm2,
        Measure.map_apply ((hX 0).prodMk (hY 0))
          (hm2.inter (MeasurableSet.univ.prod measurableSet_Iic)), hp1, hp2]
    have hset_nu :
        ρm {u | StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 ∈ Set.Iic x ∧ (u i).2 ≤ v₂} =
          lo_mass x := by
      refine measure_congr ?_
      have hzero : ρm {u : Fin m → ℝ × ℝ | ∃ i : Fin m, (u i).1 = x} = 0 := by
        rw [show {u : Fin m → ℝ × ℝ | ∃ i : Fin m, (u i).1 = x} =
            ⋃ i : Fin m, {u | (u i).1 = x} by ext u; simp]
        refine measure_iUnion_null fun i ↦ ?_
        have hpre : {u : Fin m → ℝ × ℝ | (u i).1 = x} =
            (fun u : Fin m → ℝ × ℝ ↦ (u i).1) ⁻¹' {x} := rfl
        have hm_i : Measurable (fun u : Fin m → ℝ × ℝ ↦ (u i).1) :=
          measurable_fst.comp (measurable_pi_apply i)
        rw [hpre, ← Measure.map_apply hm_i (measurableSet_singleton x)]
        have hmap : ρm.map (fun u : Fin m → ℝ × ℝ ↦ (u i).1) = μ := by
          change (ρm.map (Prod.fst ∘ fun u : Fin m → ℝ × ℝ ↦ u i)) = μ
          rw [← Measure.map_map measurable_fst (measurable_pi_apply i),
            (measurePreserving_eval (fun _ : Fin m ↦ ν) i).map_eq]
          change Measure.map Prod.fst (P.map (fun ω ↦ (X 0 ω, Y 0 ω))) = P.map (X 0)
          rw [Measure.map_map measurable_fst ((hX 0).prodMk (hY 0))]; rfl
        rw [hmap]; exact measure_singleton x
      filter_upwards [compl_mem_ae_iff.mpr hzero] with u hu
      have hu' : ∀ i : Fin m, (u i).1 ≠ x := fun i eq ↦ hu ⟨i, eq⟩
      change (StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 ≤ x ∧ (u i).2 ≤ v₂) ↔
        (StrictMono (fun i ↦ (u i).1) ∧ ∀ i : Fin m, (u i).1 < x ∧ (u i).2 ≤ v₂)
      exact ⟨fun ⟨hst, h⟩ ↦ ⟨hst, fun i ↦ ⟨lt_of_le_of_ne (h i).1 (hu' i), (h i).2⟩⟩,
        fun ⟨hst, h⟩ ↦ ⟨hst, fun i ↦ ⟨(h i).1.le, (h i).2⟩⟩⟩
    have hset_mu :
        (Measure.pi fun _ : Fin m ↦ μ)
            {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i ∈ Set.Iic x} = lo_ord_mass x := by
      refine measure_congr ?_
      have hzero : (Measure.pi fun _ : Fin m ↦ μ) {u : Fin m → ℝ | ∃ i : Fin m, u i = x} = 0 := by
        rw [show {u : Fin m → ℝ | ∃ i : Fin m, u i = x} =
            ⋃ i : Fin m, {u | u i = x} by ext u; simp]
        refine measure_iUnion_null fun i ↦ ?_
        have hpre : {u : Fin m → ℝ | u i = x} = (fun u : Fin m → ℝ ↦ u i) ⁻¹' {x} := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton x),
          (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq]
        exact measure_singleton x
      filter_upwards [compl_mem_ae_iff.mpr hzero] with u hu
      have hu' : ∀ i : Fin m, u i ≠ x := fun i eq ↦ hu ⟨i, eq⟩
      change (StrictMono u ∧ ∀ i : Fin m, u i ≤ x) ↔ (StrictMono u ∧ ∀ i : Fin m, u i < x)
      exact ⟨fun ⟨hst, h⟩ ↦ ⟨hst, fun i ↦ lt_of_le_of_ne (h i) (hu' i)⟩,
        fun ⟨hst, h⟩ ↦ ⟨hst, fun i ↦ (h i).le⟩⟩
    rw [← hset_nu, ← hset_mu, hcond_eq]; simpa only [hν_fst] using h1
  have hhi_factor (x : ℝ) :
      hi_mass x = ENNReal.ofReal (condTailCDF (X 0) (Y 0) P v₁ x ^ k) * hi_ord_mass x := by
    have h1 := chamber_slice_eq_ofReal_mul ν k (Set.Ioi x) measurableSet_Ioi v₁
    rw [← condTailCDF_eq_map (hX 0) (hY 0) v₁ x, hν_fst] at h1; exact h1
  have hdis_split :
      ((ρm.prod ν).prod ρk) E_split =
        ∫⁻ x, (lo_ord_mass x * hi_ord_mass x) *
            (ENNReal.ofReal (condTailCDF (X 0) (Y 0) P v₁ x ^ k) *
              ENNReal.ofReal (condBulkCDF (X 0) (Y 0) P v₂ x ^ m) *
              condDistrib (Y 0) (X 0) P x (Set.Iic v₂)) ∂μ := by
    rw [Measure.prod_apply hE_split]
    have hinner (p : (Fin m → ℝ × ℝ) × (ℝ × ℝ)) :
        ρk (Prod.mk p ⁻¹' E_split) =
          if (p.1, p.2.1) ∈ S_lo ∧ p.2.2 ≤ v₂ then hi_mass p.2.1 else 0 := by
      split_ifs with hp
      · congr 1; ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_split, S_hi]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hp.1, hp.2, h⟩⟩
      · have hemp : Prod.mk p ⁻¹' E_split = ∅ :=
          Set.eq_empty_of_forall_notMem fun (w : Fin k → ℝ × ℝ) hw ↦ hp ⟨hw.1, hw.2.1⟩
        rw [hemp, measure_empty]
    simp_rw [hinner]
    have hprod_meas : Measurable (fun p : (Fin m → ℝ × ℝ) × (ℝ × ℝ) ↦
        if (p.1, p.2.1) ∈ S_lo ∧ p.2.2 ≤ v₂ then hi_mass p.2.1 else 0) := by
      rw [show (fun p : (Fin m → ℝ × ℝ) × (ℝ × ℝ) ↦
          if (p.1, p.2.1) ∈ S_lo ∧ p.2.2 ≤ v₂ then hi_mass p.2.1 else 0) =
          {p : (Fin m → ℝ × ℝ) × (ℝ × ℝ) | (p.1, p.2.1) ∈ S_lo ∧ p.2.2 ≤ v₂}.indicator
            (fun p ↦ hi_mass p.2.1) by ext p; simp [Set.indicator]]
      exact (hhi_meas.comp (measurable_fst.comp measurable_snd)).indicator
        ((hS_lo.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
          (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const))
    rw [lintegral_prod_symm _ hprod_meas.aemeasurable]
    have hinner_nu (z : ℝ × ℝ) :
        ∫⁻ u, (if (u, z.1) ∈ S_lo ∧ z.2 ≤ v₂ then hi_mass z.1 else 0) ∂ρm =
          if z.2 ≤ v₂ then lo_mass z.1 * hi_mass z.1 else 0 := by
      by_cases hz2 : z.2 ≤ v₂
      · simp only [hz2, and_true, ↓reduceIte]
        have hsec : MeasurableSet {u : Fin m → ℝ × ℝ | (u, z.1) ∈ S_lo} :=
          hS_lo.preimage measurable_prodMk_right
        rw [show (fun u : Fin m → ℝ × ℝ ↦ if (u, z.1) ∈ S_lo then hi_mass z.1 else 0) =
            {u | (u, z.1) ∈ S_lo}.indicator (fun _ ↦ hi_mass z.1) by ext u; simp [Set.indicator],
          lintegral_indicator hsec, setLIntegral_const, mul_comm]; rfl
      · simp [hz2]
    simp_rw [hinner_nu]
    have hν_dis := compProd_map_condDistrib (μ := P) (hX 0).aemeasurable (hY 0).aemeasurable
    change ∫⁻ z, (if z.2 ≤ v₂ then lo_mass z.1 * hi_mass z.1 else 0)
        ∂(P.map fun a ↦ (X 0 a, Y 0 a)) = _
    rw [← hν_dis, Measure.lintegral_compProd (by
      rw [show (fun z : ℝ × ℝ ↦ if z.2 ≤ v₂ then lo_mass z.1 * hi_mass z.1 else 0) =
          (Set.univ ×ˢ Set.Iic v₂).indicator (fun z ↦ lo_mass z.1 * hi_mass z.1) by
        ext z; simp [Set.indicator]]
      exact ((hlo_meas.comp measurable_fst).mul (hhi_meas.comp measurable_fst)).indicator
        (MeasurableSet.univ.prod measurableSet_Iic))]
    refine lintegral_congr fun x ↦ ?_
    rw [show (fun y : ℝ ↦ if y ≤ v₂ then lo_mass x * hi_mass x else 0) =
        (Set.Iic v₂).indicator (fun _ ↦ lo_mass x * hi_mass x) by ext y; simp [Set.indicator],
      lintegral_indicator measurableSet_Iic, setLIntegral_const, hlo_factor x, hhi_factor x]; ring
  have hthr_law :
      P.map (thresholdOrderStat X (m + 1 + k) k) =
        μ.withDensity (fun x ↦ ((m + 1 + k).factorial : ℝ≥0∞) * lo_ord_mass x * hi_ord_mass x) := by
    let prefixX : Ω → Fin (m + 1 + k) → ℝ := fun ω j ↦ X j ω
    have hlaw_X : HasLaw prefixX (Measure.pi fun _ : Fin (m + 1 + k) ↦ μ) P :=
      ((hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)).precomp
        Fin.val_injective).hasLaw_pi fun j ↦
          ⟨(hX j).aemeasurable, by
            change Measure.map (Prod.fst ∘ fun ω ↦ (X j ω, Y j ω)) P = μ
            rw [← Measure.map_map measurable_fst ((hX j).prodMk (hY j)), (hident j).map_eq,
              Measure.map_map measurable_fst ((hX 0).prodMk (hY 0))]; rfl⟩
    have hthr_eq : thresholdOrderStat X (m + 1 + k) k =
        fun ω ↦ TauCeti.orderStatistic ⟨m, by omega⟩ (prefixX ω) := by
      ext ω; rw [thresholdOrderStat_eq_orderStatistic X hkn ω]; congr 1; apply Fin.ext; dsimp; omega
    ext B hB
    rw [Measure.map_apply (measurable_thresholdOrderStat hX (m + 1 + k) k) hB, hthr_eq]
    have h1 : P (prefixX ⁻¹' {y : Fin (m + 1 + k) → ℝ |
        TauCeti.orderStatistic ⟨m, by omega⟩ y ∈ B}) =
        (Measure.pi fun _ : Fin (m + 1 + k) ↦ μ)
          {y | TauCeti.orderStatistic ⟨m, by omega⟩ y ∈ B} := by
      have hm_ord : Measurable (fun y : Fin (m + 1 + k) → ℝ ↦
          TauCeti.orderStatistic ⟨m, by omega⟩ y) := TauCeti.measurable_orderStatistic _
      rw [show {y : Fin (m + 1 + k) → ℝ | TauCeti.orderStatistic ⟨m, by omega⟩ y ∈ B} =
          (fun y ↦ TauCeti.orderStatistic ⟨m, by omega⟩ y) ⁻¹' B from rfl,
        ← Measure.map_apply_of_aemeasurable hlaw_X.aemeasurable (hm_ord hB), hlaw_X.map_eq]
    change P (prefixX ⁻¹' {y | TauCeti.orderStatistic ⟨m, by omega⟩ y ∈ B}) = _
    rw [h1]
    have hord_pi :
        (Measure.pi fun _ : Fin (m + 1 + k) ↦ μ)
            {y | TauCeti.orderStatistic ⟨m, by omega⟩ y ∈ B} =
          ((Measure.pi fun _ : Fin (m + 1 + k) ↦ μ).map
            (fun y i ↦ TauCeti.orderStatistic i y)) {y | y ⟨m, by omega⟩ ∈ B} := by
      have hS_ord : Measurable (fun (y : Fin (m + 1 + k) → ℝ) i ↦ TauCeti.orderStatistic i y) :=
        measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i
      rw [show {y : Fin (m + 1 + k) → ℝ | y ⟨m, by omega⟩ ∈ B} =
          (fun y : Fin (m + 1 + k) → ℝ ↦ y ⟨m, by omega⟩) ⁻¹' B from rfl,
        Measure.map_apply hS_ord (hB.preimage (measurable_pi_apply _))]; rfl
    rw [hord_pi, TauCeti.Probability.map_orderStatistics_pi, smul_apply,
      show {y : Fin (m + 1 + k) → ℝ | y ⟨m, by omega⟩ ∈ B} =
        (fun y : Fin (m + 1 + k) → ℝ ↦ y ⟨m, by omega⟩) ⁻¹' B from rfl,
      Measure.restrict_apply (hB.preimage (measurable_pi_apply _)), nsmul_eq_mul,
      withDensity_apply _ hB]
    let splitXFun : (Fin (m + 1 + k) → ℝ) → ((Fin m → ℝ) × ℝ) × (Fin k → ℝ) :=
      fun y ↦ ((fun i : Fin m ↦ y ⟨i.1, by omega⟩, y ⟨m, by omega⟩),
        fun j : Fin k ↦ y ⟨m + 1 + j.1, by omega⟩)
    let splitXInv : (((Fin m → ℝ) × ℝ) × (Fin k → ℝ)) → Fin (m + 1 + k) → ℝ :=
      fun p r ↦ if h1 : r.1 < m then p.1.1 ⟨r.1, h1⟩
        else if _h2 : r.1 = m then p.1.2 else p.2 ⟨r.1 - (m + 1), by omega⟩
    let splitX : (Fin (m + 1 + k) → ℝ) ≃ᵐ ((Fin m → ℝ) × ℝ) × (Fin k → ℝ) :=
      { toFun := splitXFun, invFun := splitXInv
        left_inv := fun y ↦ by
          funext r; dsimp [splitXFun, splitXInv]
          split_ifs with h1 h2
          · exact congrArg y (Fin.ext rfl)
          · exact congrArg y (Fin.ext h2.symm)
          · exact congrArg y (Fin.ext (by dsimp; omega))
        right_inv := fun ⟨⟨u, q⟩, w⟩ ↦ by
          dsimp [splitXFun, splitXInv]
          refine Prod.ext (Prod.ext (by funext i; simp [i.isLt]) (by simp)) ?_
          funext j; have h1 : ¬ m + 1 + j.1 < m := by omega
          have h2 : m + 1 + j.1 ≠ m := by omega
          have h3 : m + 1 + j.1 - (m + 1) = j.1 := by omega
          simp [h1, h2, h3]
        measurable_toFun := ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
          (measurable_pi_apply _)).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
        measurable_invFun := by
          refine measurable_pi_iff.mpr fun r ↦ ?_
          change Measurable (fun p : ((Fin m → ℝ) × ℝ) × (Fin k → ℝ) ↦ splitXInv p r)
          by_cases h1 : r.1 < m
          · rw [show (fun p ↦ splitXInv p r) = fun p ↦ p.1.1 ⟨r.1, h1⟩ from
              funext fun _ ↦ dite_eq_left h1]
            exact (measurable_pi_apply (⟨r.1, h1⟩ : Fin m)).comp
              (measurable_fst.comp measurable_fst)
          · by_cases h2 : r.1 = m
            · rw [show (fun p ↦ splitXInv p r) = fun p ↦ p.1.2 from
                funext fun _ ↦ (dite_eq_right h1).trans (dite_eq_left h2)]
              exact measurable_snd.comp measurable_fst
            · rw [show (fun p ↦ splitXInv p r) = fun p ↦ p.2 ⟨r.1 - (m + 1), by omega⟩ from
                funext fun _ ↦ (dite_eq_right h1).trans (dite_eq_right h2)]
              exact (measurable_pi_apply (⟨r.1 - (m + 1), by omega⟩ : Fin k)).comp
                measurable_snd }
    have hmp_X : MeasurePreserving splitX (Measure.pi fun _ : Fin (m + 1 + k) ↦ μ)
        (((Measure.pi fun _ : Fin m ↦ μ).prod μ).prod (Measure.pi fun _ : Fin k ↦ μ)) := by
      have hμ_fst : μ = ν.map Prod.fst := by
        change P.map (X 0) = (P.map (fun ω ↦ (X 0 ω, Y 0 ω))).map Prod.fst
        rw [Measure.map_map measurable_fst ((hX 0).prodMk (hY 0))]; rfl
      have hmap_fst :
          Measure.pi (fun _ : Fin (m + 1 + k) ↦ μ) =
            (Measure.pi fun _ : Fin (m + 1 + k) ↦ ν).map (fun z i ↦ (z i).1) := by
        rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
        exact congrArg Measure.pi (funext fun _ ↦ hμ_fst)
      refine ⟨splitX.measurable, ?_⟩
      have hcomm : splitX ∘ (fun (z : Fin (m + 1 + k) → ℝ × ℝ) i ↦ (z i).1) =
          Prod.map (Prod.map (fun u i ↦ (u i).1) Prod.fst) (fun w j ↦ (w j).1) ∘
            splitFinPairMeasurableEquiv m k := by ext z <;> rfl
      have hmp_prod : MeasurePreserving
          (Prod.map (Prod.map (fun (u : Fin m → ℝ × ℝ) i ↦ (u i).1) Prod.fst)
            (fun (w : Fin k → ℝ × ℝ) j ↦ (w j).1))
          (((Measure.pi fun _ : Fin m ↦ ν).prod ν).prod (Measure.pi fun _ : Fin k ↦ ν))
          (((Measure.pi fun _ : Fin m ↦ μ).prod μ).prod (Measure.pi fun _ : Fin k ↦ μ)) := by
        have h1 : MeasurePreserving (fun (u : Fin m → ℝ × ℝ) i ↦ (u i).1)
            (Measure.pi fun _ : Fin m ↦ ν) (Measure.pi fun _ : Fin m ↦ μ) :=
          ⟨by fun_prop, by
            rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
            exact congrArg Measure.pi (funext fun _ ↦ hμ_fst.symm)⟩
        have h2 : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) ν μ := ⟨measurable_fst, hμ_fst.symm⟩
        have h3 : MeasurePreserving (fun (w : Fin k → ℝ × ℝ) j ↦ (w j).1)
            (Measure.pi fun _ : Fin k ↦ ν) (Measure.pi fun _ : Fin k ↦ μ) :=
          ⟨by fun_prop, by
            rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
            exact congrArg Measure.pi (funext fun _ ↦ hμ_fst.symm)⟩
        exact (h1.prod h2).prod h3
      rw [hmap_fst, Measure.map_map splitX.measurable (by fun_prop), hcomm,
        ← Measure.map_map hmp_prod.measurable (splitFinPairMeasurableEquiv m k).measurable,
        (measurePreserving_splitFinPair ν m k).map_eq, hmp_prod.map_eq]
    let S_loX : Set ((Fin m → ℝ) × ℝ) := {p | StrictMono p.1 ∧ ∀ i : Fin m, p.1 i < p.2}
    let S_hiX : Set (ℝ × (Fin k → ℝ)) := {p | StrictMono p.2 ∧ ∀ j : Fin k, p.1 < p.2 j}
    have hS_loX : MeasurableSet S_loX := by
      rw [show S_loX = (Prod.fst ⁻¹' {u : Fin m → ℝ | StrictMono u}) ∩
          (⋂ i : Fin m, {p : (Fin m → ℝ) × ℝ | p.1 i < p.2}) by ext p; simp [S_loX]]
      exact (TauCeti.measurableSet_setOf_strictMono.preimage measurable_fst).inter
        (MeasurableSet.iInter fun i ↦
          measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_snd)
    have hS_hiX : MeasurableSet S_hiX := by
      rw [show S_hiX = (Prod.snd ⁻¹' {w : Fin k → ℝ | StrictMono w}) ∩
          (⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | p.1 < p.2 j}) by ext p; simp [S_hiX]]
      exact (TauCeti.measurableSet_setOf_strictMono.preimage measurable_snd).inter
        (MeasurableSet.iInter fun j ↦
          measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
    let E_X : Set (((Fin m → ℝ) × ℝ) × (Fin k → ℝ)) :=
      {p | p.1 ∈ S_loX ∧ p.1.2 ∈ B ∧ (p.1.2, p.2) ∈ S_hiX}
    have hE_X : MeasurableSet E_X :=
      (hS_loX.preimage measurable_fst).inter
        ((hB.preimage (measurable_snd.comp measurable_fst)).inter
          (hS_hiX.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hpre_X : splitX ⁻¹' E_X =
        (fun y : Fin (m + 1 + k) → ℝ ↦ y ⟨m, by omega⟩) ⁻¹' B ∩ {y | StrictMono y} := by
      ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, E_X, S_loX, S_hiX]
      change (StrictMono (fun i : Fin m ↦ y ⟨i.1, by omega⟩) ∧
          ∀ i : Fin m, y ⟨i.1, by omega⟩ < y ⟨m, by omega⟩) ∧ y ⟨m, by omega⟩ ∈ B ∧
          (StrictMono (fun j : Fin k ↦ y ⟨m + 1 + j.1, by omega⟩) ∧
            ∀ j : Fin k, y ⟨m, by omega⟩ < y ⟨m + 1 + j.1, by omega⟩) ↔
          y ⟨m, by omega⟩ ∈ B ∧ StrictMono y
      constructor
      · rintro ⟨⟨hlo, hlo_lt⟩, hBm, ⟨hhi, hhi_gt⟩⟩
        refine ⟨hBm, fun a b hab ↦ ?_⟩
        by_cases ha : a.1 < m
        · by_cases hb : b.1 < m
          · exact hlo (a := ⟨a.1, ha⟩) (b := ⟨b.1, hb⟩) hab
          · by_cases hbm : b.1 = m
            · rw [show b = ⟨m, by omega⟩ from Fin.ext hbm]; exact hlo_lt ⟨a.1, ha⟩
            · rw [show b = ⟨m + 1 + (b.1 - (m + 1)), by omega⟩ from Fin.ext (by dsimp; omega)]
              exact (hlo_lt ⟨a.1, ha⟩).trans (hhi_gt ⟨b.1 - (m + 1), by omega⟩)
        · by_cases ham : a.1 = m
          · rw [show a = ⟨m, by omega⟩ from Fin.ext ham,
              show b = ⟨m + 1 + (b.1 - (m + 1)), by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hhi_gt ⟨b.1 - (m + 1), by omega⟩
          · rw [show a = ⟨m + 1 + (a.1 - (m + 1)), by omega⟩ from Fin.ext (by dsimp; omega),
              show b = ⟨m + 1 + (b.1 - (m + 1)), by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hhi (a := ⟨a.1 - (m + 1), by omega⟩) (b := ⟨b.1 - (m + 1), by omega⟩)
              (Fin.mk_lt_mk.mpr (by omega))
      · rintro ⟨hBm, hy⟩
        refine ⟨⟨fun i₁ i₂ h ↦ hy (Fin.mk_lt_mk.mpr h), fun i ↦ hy (Fin.mk_lt_mk.mpr i.isLt)⟩,
          hBm, ⟨fun j₁ j₂ h ↦ hy (Fin.mk_lt_mk.mpr (by omega)),
          fun j ↦ hy (Fin.mk_lt_mk.mpr (by omega))⟩⟩
    rw [← hpre_X, hmp_X.measure_preimage hE_X.nullMeasurableSet, Measure.prod_apply hE_X]
    have hinnerX (p : (Fin m → ℝ) × ℝ) :
        (Measure.pi fun _ : Fin k ↦ μ) (Prod.mk p ⁻¹' E_X) =
          if p ∈ S_loX ∧ p.2 ∈ B then hi_ord_mass p.2 else 0 := by
      split_ifs with hp
      · congr 1; ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_X, S_hiX]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hp.1, hp.2, h⟩⟩
      · have hemp : Prod.mk p ⁻¹' E_X = ∅ :=
          Set.eq_empty_of_forall_notMem fun (w : Fin k → ℝ) hw ↦ hp ⟨hw.1, hw.2.1⟩
        rw [hemp, measure_empty]
    simp_rw [hinnerX]
    have hprodX_meas : Measurable (fun p : (Fin m → ℝ) × ℝ ↦
        if p ∈ S_loX ∧ p.2 ∈ B then hi_ord_mass p.2 else 0) := by
      rw [show (fun p : (Fin m → ℝ) × ℝ ↦
          if p ∈ S_loX ∧ p.2 ∈ B then hi_ord_mass p.2 else 0) =
          (S_loX ∩ Prod.snd ⁻¹' B).indicator (hi_ord_mass ∘ Prod.snd) by
        ext p; simp [Set.indicator]]
      exact (hhi_ord_meas.comp measurable_snd).indicator
        (hS_loX.inter (hB.preimage measurable_snd))
    rw [lintegral_prod_symm _ hprodX_meas.aemeasurable]
    have hinner_q (x : ℝ) :
        ∫⁻ u, (if (u, x) ∈ S_loX ∧ x ∈ B then hi_ord_mass x else 0)
            ∂(Measure.pi fun _ : Fin m ↦ μ) =
          B.indicator (fun x ↦ lo_ord_mass x * hi_ord_mass x) x := by
      by_cases hxB : x ∈ B
      · simp only [hxB, and_true, Set.indicator_of_mem hxB]
        have hsec : MeasurableSet {u : Fin m → ℝ | (u, x) ∈ S_loX} :=
          hS_loX.preimage measurable_prodMk_right
        rw [show (fun u : Fin m → ℝ ↦ if (u, x) ∈ S_loX then hi_ord_mass x else 0) =
            {u | (u, x) ∈ S_loX}.indicator (fun _ ↦ hi_ord_mass x) by ext u; simp [Set.indicator],
          lintegral_indicator hsec, setLIntegral_const, mul_comm]; rfl
      · simp [hxB]
    simp_rw [hinner_q]
    have hm_ind : Measurable (B.indicator fun x ↦ lo_ord_mass x * hi_ord_mass x) :=
      (hlo_ord_meas.mul hhi_ord_meas).indicator hB
    rw [← lintegral_const_mul ((m + 1 + k).factorial : ℝ≥0∞) hm_ind, ← lintegral_indicator hB]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxB : x ∈ B <;> simp [hxB, mul_assoc]
  let g : ℝ → ℝ≥0∞ := fun x ↦ ((m + 1 + k).factorial : ℝ≥0∞) * lo_ord_mass x * hi_ord_mass x
  have hg_meas : Measurable g := (measurable_const.mul hlo_ord_meas).mul hhi_ord_meas
  let K_enn : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (condTailCDF (X 0) (Y 0) P v₁ x ^ k) *
      ENNReal.ofReal (condBulkCDF (X 0) (Y 0) P v₂ x ^ m) *
      condDistrib (Y 0) (X 0) P x (Set.Iic v₂)
  have hK_meas : Measurable K_enn :=
    (((measurable_condTailCDF (hX 0) v₁).pow_const k).ennreal_ofReal.mul
      (((measurable_condBulkCDF (hX 0) v₂).pow_const m).ennreal_ofReal)).mul
        (Kernel.measurable_coe (condDistrib (Y 0) (X 0) P) measurableSet_Iic)
  have hP_lint :
      P {ω | topConcomitantsMax X Y (m + 1 + k) k ω ≤ v₁ ∧
          bulkConcomitantsMax X Y (m + 1 + k) k ω ≤ v₂} =
        ∫⁻ x, K_enn x ∂(P.map (thresholdOrderStat X (m + 1 + k) k)) := by
    rw [hP_eq, hρn_split, hdis_split, hthr_law, lintegral_withDensity_eq_lintegral_mul₀
      hg_meas.aemeasurable hK_meas.aemeasurable]
    have hm1 : Measurable (fun x ↦ (lo_ord_mass x * hi_ord_mass x) * K_enn x) :=
      (hlo_ord_meas.mul hhi_ord_meas).mul hK_meas
    rw [← lintegral_const_mul ((m + 1 + k).factorial : ℝ≥0∞) hm1]
    exact lintegral_congr fun x ↦ by dsimp only [Pi.mul_apply, g]; ring
  have hK_fin : ∀ x, K_enn x < ⊤ := fun x ↦
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (measure_lt_top _ _)
  rw [measureReal_def, hP_lint, ← MeasureTheory.integral_toReal hK_meas.aemeasurable
    (Eventually.of_forall hK_fin)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [K_enn]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (condTailCDF_nonneg _ _ _ _ _) _),
    ENNReal.toReal_ofReal (pow_nonneg (condBulkCDF_nonneg _ _ _ _ _) _),
    ← measureReal_def, condPointCDF_def]

end JoshiNagarajaDisintegration

end ProbabilityTheory
