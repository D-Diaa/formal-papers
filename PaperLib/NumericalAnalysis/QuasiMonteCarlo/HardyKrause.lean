module

public import PaperLib.NumberTheory.Discrepancy.KoksmaHlawka
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Monoid

/-!
# Complete Monotonicity, Zero-Anchored Hardy–Krause Variation, and Koksma–Hlawka Bounds

This module extends `NumberTheory.Discrepancy.HardyKrauseVariation` and
`NumberTheory.Discrepancy.KoksmaHlawka` with multivariate hybrid points, face-restricted alternating
differences, complete monotonicity on $[0, 1]^d$, finite-measure and Radon–Nikodym integral
representations, the Aistleitner–Dick zero-anchored Hardy–Krause variation
$V_{\mathrm{HK}\mathbf{0}}$, reflection duality $V_{\mathrm{HK}\mathbf{0}}(\tilde{f}) =
V_{\mathrm{HK}}(f)$, the Koksma–Hlawka inequality for reflected completely monotone and
measure-represented integrands without continuity, and smooth two-dimensional mixed-partial
formulas. All results are proved under standard Lean axioms.

## Main declarations

- `QMC.hybridPoint`, `QMC.faceRestrictAt`, `QMC.faceRestrictZero`, `QMC.faceAlternatingDiff`:
  hybrid points, general and zero-anchored face restrictions, and face-restricted alternating
  differences built directly on `NumberTheory.Discrepancy.alternatingDiff`.
- `QMC.IsCompletelyMonotoneOnCube`, `QMC.isCompletelyMonotoneOnCube_prod`,
  `QMC.exists_nonconst_isCompletelyMonotoneOnCube`,
  `QMC.isCompletelyMonotoneOnCube_of_measureReal_repr`,
  `QMC.eq_integral_rnDeriv_of_absolutelyContinuous`: complete monotonicity on $[0, 1]^d$,
  separable product and non-constant witnesses, and measure/density representations.
- `QMC.hardyKrauseVariationZero`, `QMC.hardyKrauseVariationZero_reflect_eq`,
  `QMC.hardyKrauseVariationZero_of_isCompletelyMonotoneOnCube`,
  `QMC.hardyKrauseVariation_of_reflect_isCompletelyMonotoneOnCube`: zero-anchored Hardy–Krause
  variation via `NumberTheory.Discrepancy.vitaliVariation`, reflection duality with
  `NumberTheory.Discrepancy.hardyKrauseVariation`, and exact formulas $f(0) - f(1)$ under
  complete monotonicity.
- `QMC.abs_normLocalDiscrepancy_closedBox_le_starDiscrepancy`,
  `QMC.koksma_hlawka_of_reflect_isCompletelyMonotoneOnCube`,
  `QMC.koksma_hlawka_reflect_completelyMonotone`: closed-box discrepancy bound and continuity-free
  Koksma–Hlawka error bounds.
- `QMC.alternatingDiff_finTwo_eq_integral`, `QMC.integral_partials_finTwo_eq`,
  `QMC.hardyKrauseVariation_finTwo_of_nonneg_partials`,
  `QMC.isCompletelyMonotoneOnCube_finTwo_of_nonneg_partials`: smooth 2D mixed-partial formulas.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory NumberTheory.BracketingCover NumberTheory.Discrepancy Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace QMC

private lemma sum_powerset_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a : α} {s : Finset α} (ha : a ∉ s) (f : Finset α → β) :
    ∑ v ∈ (insert a s).powerset, f v =
      (∑ v ∈ s.powerset, f v) + ∑ v ∈ s.powerset, f (insert a v) := by
  rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      rcases Finset.mem_image.mp hv2 with ⟨w, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hv1 (Finset.mem_insert_self a w))),
    Finset.sum_image fun v₁ hv₁ v₂ hv₂ h ↦ by
      rw [← Finset.erase_insert fun hm ↦ ha (Finset.mem_powerset.mp hv₁ hm), h,
        Finset.erase_insert fun hm ↦ ha (Finset.mem_powerset.mp hv₂ hm)]]

private lemma one_sub_mem_closedUnitCube {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ closedUnitCube d) : (1 : Fin d → ℝ) - x ∈ closedUnitCube d :=
  mem_closedUnitCube_iff.mpr fun j ↦ by
    have hj := mem_closedUnitCube_iff.mp hx j
    simp only [Pi.sub_apply, Pi.one_apply]; exact ⟨by linarith [hj.2], by linarith [hj.1]⟩

private lemma unitCube_subset_closedUnitCube (d : ℕ) :
    unitCube d ⊆ closedUnitCube d := fun _ hx ↦ mem_closedUnitCube_iff.mpr fun j ↦
  let hj := PaperLib.MeasureTheory.mem_unitCube.mp hx j; ⟨hj.1, hj.2.le⟩

/-! ### 1. Hybrid Points, Face Restrictions, and Alternating Differences -/

section HybridAndAlternating

/-- Hybrid point taking coordinates of `x` on `u` and coordinates of `z` outside `u`. -/
def hybridPoint {ι : Type*} [DecidableEq ι] (x z : ι → ℝ) (u : Finset ι) : ι → ℝ :=
  fun j ↦ if j ∈ u then x j else z j

theorem hybridPoint_def {ι : Type*} [DecidableEq ι] (x z : ι → ℝ) (u : Finset ι) :
    hybridPoint x z u = fun j ↦ if j ∈ u then x j else z j := by rfl

@[simp, grind =] theorem hybridPoint_apply {ι : Type*} [DecidableEq ι]
    (x z : ι → ℝ) (u : Finset ι) (j : ι) :
    hybridPoint x z u j = if j ∈ u then x j else z j := by rfl

@[simp, grind =] theorem hybridPoint_empty {ι : Type*} [DecidableEq ι] (x z : ι → ℝ) :
    hybridPoint x z ∅ = z := by ext j; simp

@[simp, grind =] theorem hybridPoint_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x z : ι → ℝ) : hybridPoint x z Finset.univ = x := by ext j; simp

theorem hybridPoint_mem_closedUnitCube {d : ℕ} {x z : Fin d → ℝ}
    (hx : x ∈ closedUnitCube d) (hz : z ∈ closedUnitCube d) (u : Finset (Fin d)) :
    hybridPoint x z u ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun j ↦ by
  simp only [hybridPoint_apply]; split_ifs
  exacts [mem_closedUnitCube_iff.mp hx j, mem_closedUnitCube_iff.mp hz j]

theorem hybridPoint_insert {ι : Type*} [DecidableEq ι] (x z : ι → ℝ) (u : Finset ι) (j : ι) :
    hybridPoint x z (insert j u) = Function.update (hybridPoint x z u) j (x j) := by
  ext k; by_cases hk : k = j <;> simp [hk]

theorem hybridPoint_reflect {ι : Type*} [DecidableEq ι] (x z : ι → ℝ) (u : Finset ι) :
    (1 : ι → ℝ) - hybridPoint x z u = hybridPoint (1 - x) (1 - z) u := by
  ext j; simp only [Pi.sub_apply, Pi.one_apply, hybridPoint_apply]; split_ifs <;> rfl

private lemma hybridPoint_update_right_of_notMem {ι : Type*} [DecidableEq ι] (x z : ι → ℝ)
    {u : Finset ι} {j : ι} (hj : j ∉ u) (t : ℝ) :
    hybridPoint x (Function.update z j t) u = Function.update (hybridPoint x z u) j t := by
  ext k; by_cases hk : k = j <;> simp [hk, hj, Function.update_of_ne]

/-- Restriction of `f : (ι → ℝ) → ℝ` to the face indexed by `u`, fixing coordinates outside
`u` to `c`. At `c = 1`, this coincides with `NumberTheory.Discrepancy.faceRestrict f u`. -/
def faceRestrictAt {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι)
    (c : ι → ℝ) : (u → ℝ) → ℝ :=
  fun y ↦ f (fun i ↦ if h : i ∈ u then y ⟨i, h⟩ else c i)

theorem faceRestrictAt_def {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι)
    (c : ι → ℝ) :
    faceRestrictAt f u c = fun y ↦ f (fun i ↦ if h : i ∈ u then y ⟨i, h⟩ else c i) := by rfl

@[simp, grind =] theorem faceRestrictAt_apply {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (u : Finset ι) (c : ι → ℝ) (y : u → ℝ) :
    faceRestrictAt f u c y = f (fun i ↦ if h : i ∈ u then y ⟨i, h⟩ else c i) := by rfl

theorem faceRestrictAt_one_eq_faceRestrict {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (u : Finset ι) : faceRestrictAt f u 1 = faceRestrict f u := by
  ext y; rw [faceRestrictAt_apply, faceRestrict_apply]; rfl

/-- Zero-anchored restriction of `f` to the coordinate face indexed by `u`, setting coordinates
outside `u` to `0`. -/
def faceRestrictZero {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι) :
    (u → ℝ) → ℝ :=
  faceRestrictAt f u 0

theorem faceRestrictZero_def {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι) :
    faceRestrictZero f u = fun y ↦ f (fun i ↦ if h : i ∈ u then y ⟨i, h⟩ else 0) := by rfl

@[simp, grind =] theorem faceRestrictZero_apply {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (u : Finset ι) (y : u → ℝ) :
    faceRestrictZero f u y = f (fun i ↦ if h : i ∈ u then y ⟨i, h⟩ else 0) := by rfl

theorem faceRestrictZero_reflect_eq {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (u : Finset ι) (y : u → ℝ) :
    faceRestrictZero (fun x ↦ f (1 - x)) u y = faceRestrict f u (1 - y) := by
  rw [faceRestrictZero_apply, faceRestrict_apply]
  congr 1; ext i; by_cases hi : i ∈ u <;> simp [hi]

/-- Multivariate alternating difference of `f` over coordinate subset `u` between `x` and `z`,
fixing coordinates outside `u` to `x`, defined directly via
`NumberTheory.Discrepancy.alternatingDiff` on `faceRestrictAt f u x`. -/
def faceAlternatingDiff {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι)
    (x z : ι → ℝ) : ℝ :=
  NumberTheory.Discrepancy.alternatingDiff (faceRestrictAt f u x)
    (fun i : u ↦ x i.1) (fun i : u ↦ z i.1)

theorem faceAlternatingDiff_def {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι)
    (x z : ι → ℝ) :
    faceAlternatingDiff f u x z =
      NumberTheory.Discrepancy.alternatingDiff (faceRestrictAt f u x)
        (fun i : u ↦ x i.1) (fun i : u ↦ z i.1) := by rfl

/-- On `u = Finset.univ`, `faceAlternatingDiff` equals `NumberTheory.Discrepancy.alternatingDiff`.
-/
theorem faceAlternatingDiff_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (x z : ι → ℝ) :
    faceAlternatingDiff f Finset.univ x z = NumberTheory.Discrepancy.alternatingDiff f x z := by
  let e : (Finset.univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [faceAlternatingDiff_def,
    show faceRestrictAt f Finset.univ x = fun y ↦ f (y ∘ e.symm) by
      ext y; simp [faceRestrictAt_apply, e]; rfl]
  exact alternatingDiff_comp_equiv e f x z

/-- Explicit powerset sum expansion of `faceAlternatingDiff`:
$\Delta_u(f; x, z) = \sum_{v \subseteq u} (-1)^{|u| - |v|} f(z_v : x_{-v})$. -/
theorem faceAlternatingDiff_eq_sum {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (u : Finset ι)
    (x z : ι → ℝ) :
    faceAlternatingDiff f u x z =
      ∑ v ∈ u.powerset, (-1 : ℝ) ^ (u.card - v.card) * f (hybridPoint z x v) := by
  rw [faceAlternatingDiff_def, alternatingDiff_def]
  let e : Finset u ≃ {v : Finset ι // v ∈ u.powerset} :=
    { toFun := fun s ↦ ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩,
        Finset.mem_powerset.mpr fun i hi ↦ by
          rcases Finset.mem_map.mp hi with ⟨⟨j, hj⟩, _, rfl⟩; exact hj⟩
      invFun := fun ⟨v, _⟩ ↦ Finset.univ.filter fun i : u ↦ i.1 ∈ v
      left_inv := fun s ↦ by ext ⟨i, hi⟩; simp
      right_inv := fun ⟨v, hv⟩ ↦ by
        ext i; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨j, _, hj, hji⟩ ↦ hji ▸ hj,
          fun hi ↦ ⟨i, Finset.mem_powerset.mp hv hi, hi, rfl⟩⟩ }
  rw [← Finset.sum_coe_sort u.powerset]
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  have hmem : ∀ i : ι, i ∈ (e s).1 ↔ ∃ h : i ∈ u, ⟨i, h⟩ ∈ s := fun i ↦ by simp [e]
  have hcard : (Finset.univ \ s).card = u.card - (e s).1.card := by
    have hs_card : s.card = (e s).1.card := (Finset.card_map _).symm
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_coe,
      hs_card]
  rw [hcard]; congr 1
  simp only [faceRestrictAt_apply]; congr 1; ext i
  by_cases hiu : i ∈ u
  · by_cases his : ⟨i, hiu⟩ ∈ s <;> simp [hiu, his, hmem]
  · simp [hiu, hmem]

@[simp, grind =] theorem faceAlternatingDiff_empty {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x z : ι → ℝ) : faceAlternatingDiff f ∅ x z = f x := by
  simp [faceAlternatingDiff_eq_sum]

theorem faceAlternatingDiff_insert {ι : Type*} [DecidableEq ι] {u : Finset ι} {j : ι}
    (hj : j ∉ u) (f : (ι → ℝ) → ℝ) (x z : ι → ℝ) :
    faceAlternatingDiff f (insert j u) x z =
      faceAlternatingDiff f u (Function.update x j (z j)) z - faceAlternatingDiff f u x z := by
  rw [faceAlternatingDiff_eq_sum, sum_powerset_insert hj]
  have h1 : ∑ v ∈ u.powerset,
      (-1 : ℝ) ^ ((insert j u).card - v.card) * f (hybridPoint z x v) =
      -faceAlternatingDiff f u x z := by
    rw [faceAlternatingDiff_eq_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [Finset.card_insert_of_notMem hj,
        Nat.succ_sub (Finset.card_le_card (Finset.mem_powerset.mp hv)), pow_succ]; ring
  have h2 : ∑ v ∈ u.powerset, (-1 : ℝ) ^ ((insert j u).card - (insert j v).card) *
        f (hybridPoint z x (insert j v)) =
      faceAlternatingDiff f u (Function.update x j (z j)) z := by
    rw [faceAlternatingDiff_eq_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hjv : j ∉ v := fun hm ↦ hj (Finset.mem_powerset.mp hv hm)
    rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hjv, Nat.succ_sub_succ,
      hybridPoint_insert, hybridPoint_update_right_of_notMem z x hjv]
  rw [h1, h2]; ring

@[simp, grind =] theorem faceAlternatingDiff_singleton {ι : Type*} [DecidableEq ι] (j : ι)
    (f : (ι → ℝ) → ℝ) (x z : ι → ℝ) :
    faceAlternatingDiff f {j} x z = f (Function.update x j (z j)) - f x := by
  rw [show ({j} : Finset ι) = insert j ∅ from rfl,
    faceAlternatingDiff_insert (Finset.notMem_empty j), faceAlternatingDiff_empty,
    faceAlternatingDiff_empty]

theorem faceAlternatingDiff_congr_on {ι : Type*} [DecidableEq ι] {u : Finset ι}
    {f g : (ι → ℝ) → ℝ} {x₁ x₂ z₁ z₂ : ι → ℝ}
    (hfg : ∀ v ∈ u.powerset, f (hybridPoint z₁ x₁ v) = g (hybridPoint z₂ x₂ v)) :
    faceAlternatingDiff f u x₁ z₁ = faceAlternatingDiff g u x₂ z₂ := by
  rw [faceAlternatingDiff_eq_sum, faceAlternatingDiff_eq_sum]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [hfg v hv]

theorem faceAlternatingDiff_congr_right {ι : Type*} [DecidableEq ι] {u : Finset ι}
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) {z₁ z₂ : ι → ℝ} (hz : ∀ j ∈ u, z₁ j = z₂ j) :
    faceAlternatingDiff f u x z₁ = faceAlternatingDiff f u x z₂ :=
  faceAlternatingDiff_congr_on fun v hv ↦ congrArg f (by
    ext k; simp only [hybridPoint_apply]; split_ifs with hk
    exacts [hz k (Finset.mem_powerset.mp hv hk), rfl])

theorem faceAlternatingDiff_eq_zero_of_eq_on {ι : Type*} [DecidableEq ι] {u : Finset ι}
    (f : (ι → ℝ) → ℝ) {x z : ι → ℝ} (h : ∃ j ∈ u, x j = z j) :
    faceAlternatingDiff f u x z = 0 := by
  rcases h with ⟨j, hju, hjxz⟩
  rw [← Finset.insert_erase hju, faceAlternatingDiff_insert (Finset.notMem_erase j u),
    ← hjxz, Function.update_eq_self, sub_self]

theorem faceAlternatingDiff_const {ι : Type*} [DecidableEq ι] {u : Finset ι} (hu : u.Nonempty)
    (c : ℝ) (x z : ι → ℝ) : faceAlternatingDiff (fun _ ↦ c) u x z = 0 := by
  have : Nonempty u := Finset.Nonempty.coe_sort hu
  rw [faceAlternatingDiff_def]; exact alternatingDiff_const c _ _

theorem faceAlternatingDiff_add {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (f g : (ι → ℝ) → ℝ) (x z : ι → ℝ) :
    faceAlternatingDiff (f + g) u x z =
      faceAlternatingDiff f u x z + faceAlternatingDiff g u x z := by
  rw [faceAlternatingDiff_def,
    show faceRestrictAt (f + g) u x =
      fun y ↦ faceRestrictAt f u x y + faceRestrictAt g u x y from rfl]
  exact alternatingDiff_add _ _ _ _

theorem faceAlternatingDiff_smul {ι : Type*} [DecidableEq ι] (u : Finset ι) (c : ℝ)
    (f : (ι → ℝ) → ℝ) (x z : ι → ℝ) :
    faceAlternatingDiff (c • f) u x z = c * faceAlternatingDiff f u x z := by
  rw [faceAlternatingDiff_def,
    show faceRestrictAt (c • f) u x = fun y ↦ c * faceRestrictAt f u x y from rfl]
  exact alternatingDiff_const_mul c _ _ _

theorem faceAlternatingDiff_sub {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (f g : (ι → ℝ) → ℝ) (x z : ι → ℝ) :
    faceAlternatingDiff (f - g) u x z =
      faceAlternatingDiff f u x z - faceAlternatingDiff g u x z := by
  simp only [faceAlternatingDiff_eq_sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Reflection identity for `NumberTheory.Discrepancy.alternatingDiff`. -/
theorem alternatingDiff_reflect_fun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b : ι → ℝ) :
    NumberTheory.Discrepancy.alternatingDiff (fun y ↦ f (1 - y)) a b =
      (-1 : ℝ) ^ Fintype.card ι * NumberTheory.Discrepancy.alternatingDiff f (1 - b) (1 - a) := by
  rw [alternatingDiff_def, alternatingDiff_def, Finset.mul_sum]
  let inv : Finset ι ≃ Finset ι :=
    { toFun := fun s ↦ Finset.univ \ s
      invFun := fun s ↦ Finset.univ \ s
      left_inv := fun s ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  rw [← inv.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpt : (1 : ι → ℝ) - (fun i ↦ if i ∈ Finset.univ \ s then b i else a i) =
      fun i ↦ if i ∈ s then (1 - a) i else (1 - b) i := by
    ext i; by_cases hi : i ∈ s <;> simp [hi]
  have hcard : (Finset.univ \ (Finset.univ \ s)).card + (Finset.univ \ s).card =
      Fintype.card ι := by
    rw [show Finset.univ \ (Finset.univ \ s) = s by ext i; simp, add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  have hpow : (-1 : ℝ) ^ (Finset.univ \ (Finset.univ \ s)).card =
      (-1 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ (Finset.univ \ s).card := by
    rw [← pow_add, ← hcard, add_assoc, ← two_mul, pow_add, pow_mul]; norm_num
  simp only [inv, Equiv.coe_fn_mk, hpt, hpow, mul_assoc]

theorem faceAlternatingDiff_reflect_hybrid {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (f : (ι → ℝ) → ℝ) (x z : ι → ℝ) :
    faceAlternatingDiff (fun y ↦ f (1 - y)) u (1 - z) (1 - x) =
      (-1 : ℝ) ^ u.card * faceAlternatingDiff f u (hybridPoint x z u) z := by
  rw [faceAlternatingDiff_eq_sum, faceAlternatingDiff_eq_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun v _ ↦ u \ v) (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun v₁ hv₁ v₂ hv₂ h ↦ by
      rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hv₁), h,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hv₂)])
    (fun w hw ↦ ⟨u \ w, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hw)⟩) fun v hv ↦ ?_
  have hvsub := Finset.mem_powerset.mp hv; have hle := Finset.card_le_card hvsub
  have hcard : u.card - (u \ v).card = v.card := by rw [Finset.card_sdiff_of_subset hvsub]; omega
  have hsign : (-1 : ℝ) ^ (u.card - v.card) =
      (-1 : ℝ) ^ u.card * (-1 : ℝ) ^ (u.card - (u \ v).card) := by
    rw [hcard, ← pow_add, show u.card + v.card = (u.card - v.card) + 2 * v.card by omega,
      pow_add, pow_mul]; norm_num
  have hpt : (1 : ι → ℝ) - hybridPoint (1 - x) (1 - z) v =
      hybridPoint z (hybridPoint x z u) (u \ v) := by
    ext j; simp only [Pi.sub_apply, Pi.one_apply, hybridPoint_apply, Finset.mem_sdiff]
    by_cases hjv : j ∈ v; · simp [hvsub hjv, hjv]
    · by_cases hju : j ∈ u <;> simp [hju, hjv]
  rw [hpt, hsign, mul_assoc]

theorem faceAlternatingDiff_reflect {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (f : (ι → ℝ) → ℝ) {x z : ι → ℝ} (hxz : ∀ j ∉ u, x j = z j) :
    faceAlternatingDiff (fun y ↦ f (1 - y)) u (1 - z) (1 - x) =
      (-1 : ℝ) ^ u.card * faceAlternatingDiff f u x z := by
  rw [faceAlternatingDiff_reflect_hybrid, show hybridPoint x z u = x by
    ext j; simp only [hybridPoint_apply]; split_ifs with hj; exacts [rfl, (hxz j hj).symm]]

end HybridAndAlternating

/-! ### 2. Complete Monotonicity and Measure / Radon–Nikodym Representations -/

section CompleteMonotonicity

variable {d : ℕ}

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ is completely monotone on $[0, 1]^d$ if
$\Delta_u(f; x, z) \ge 0$ for every nonempty $u \subseteq \{0, \dots, d-1\}$ and
$x, z \in [0, 1]^d$ with $x_j \le z_j$ on $u$. -/
def IsCompletelyMonotoneOnCube (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ u : Finset (Fin d), u.Nonempty → ∀ x ∈ closedUnitCube d, ∀ z ∈ closedUnitCube d,
    (∀ j ∈ u, x j ≤ z j) → 0 ≤ faceAlternatingDiff f u x z

theorem isCompletelyMonotoneOnCube_def (f : (Fin d → ℝ) → ℝ) :
    IsCompletelyMonotoneOnCube f = (∀ u : Finset (Fin d), u.Nonempty →
      ∀ x ∈ closedUnitCube d, ∀ z ∈ closedUnitCube d,
        (∀ j ∈ u, x j ≤ z j) → 0 ≤ faceAlternatingDiff f u x z) := by rfl

theorem isCompletelyMonotoneOnCube_iff {f : (Fin d → ℝ) → ℝ} :
    IsCompletelyMonotoneOnCube f ↔ ∀ u : Finset (Fin d), u.Nonempty →
      ∀ x ∈ closedUnitCube d, ∀ z ∈ closedUnitCube d,
        (∀ j ∈ u, x j ≤ z j) → 0 ≤ faceAlternatingDiff f u x z := by rfl

theorem isCompletelyMonotoneOnCube_const (c : ℝ) :
    IsCompletelyMonotoneOnCube (fun _ : Fin d → ℝ ↦ c) := fun _ hu _ _ _ _ _ ↦ by
  rw [faceAlternatingDiff_const hu]

theorem IsCompletelyMonotoneOnCube.add {f g : (Fin d → ℝ) → ℝ}
    (hf : IsCompletelyMonotoneOnCube f) (hg : IsCompletelyMonotoneOnCube g) :
    IsCompletelyMonotoneOnCube (f + g) := fun u hu x hx z hz hxz ↦ by
  rw [faceAlternatingDiff_add]
  exact add_nonneg (hf u hu x hx z hz hxz) (hg u hu x hx z hz hxz)

theorem IsCompletelyMonotoneOnCube.smul {c : ℝ} (hc : 0 ≤ c) {f : (Fin d → ℝ) → ℝ}
    (hf : IsCompletelyMonotoneOnCube f) : IsCompletelyMonotoneOnCube (c • f) :=
  fun u hu x hx z hz hxz ↦ by
    rw [faceAlternatingDiff_smul]; exact mul_nonneg hc (hf u hu x hx z hz hxz)

theorem IsCompletelyMonotoneOnCube.mono_on {f : (Fin d → ℝ) → ℝ}
    (hf : IsCompletelyMonotoneOnCube f) : MonotoneOn f (closedUnitCube d) := by
  intro x hx z hz hxz
  have hstep : ∀ s : Finset (Fin d), f x ≤ f (hybridPoint z x s) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hdiff := hf {j} (Finset.singleton_nonempty j) (hybridPoint z x s)
        (hybridPoint_mem_closedUnitCube hz hx s) z hz fun k hk ↦ by
          rw [Finset.mem_singleton.mp hk, hybridPoint_apply,
            ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; exact hxz j
      rw [faceAlternatingDiff_singleton, sub_nonneg, ← hybridPoint_insert] at hdiff
      exact ih.trans hdiff
  simpa using hstep Finset.univ

theorem isCompletelyMonotoneOnCube_finOne_iff {f : (Fin 1 → ℝ) → ℝ} :
    IsCompletelyMonotoneOnCube f ↔ MonotoneOn f (closedUnitCube 1) := by
  refine ⟨IsCompletelyMonotoneOnCube.mono_on, fun hmono u hu x hx z hz hxz ↦ ?_⟩
  rcases hu with ⟨j, hj⟩
  have hu0 : u = {0} := by ext k; simp [Subsingleton.elim k 0, Subsingleton.elim j 0 ▸ hj]
  have hupd : Function.update x 0 (z 0) = z := by
    ext k; rw [Subsingleton.elim k 0, Function.update_self]
  rw [hu0, faceAlternatingDiff_singleton, hupd, sub_nonneg]
  exact hmono hx hz fun k ↦ by
    rw [Subsingleton.elim k 0]; exact hxz 0 (Subsingleton.elim j 0 ▸ hj)

theorem isCompletelyMonotoneOnCube_finOne_iff_Icc {f : (Fin 1 → ℝ) → ℝ} :
    IsCompletelyMonotoneOnCube f ↔ MonotoneOn (fun t ↦ f fun _ ↦ t) (Set.Icc (0 : ℝ) 1) := by
  rw [isCompletelyMonotoneOnCube_finOne_iff]
  refine ⟨fun h a ha b hb hab ↦ h (mem_closedUnitCube_iff.mpr fun _ ↦ ha)
      (mem_closedUnitCube_iff.mpr fun _ ↦ hb) fun _ ↦ hab, fun h x hx z hz hxz ↦ ?_⟩
  rw [show x = fun _ ↦ x 0 by ext i; rw [Subsingleton.elim i 0],
    show z = fun _ ↦ z 0 by ext i; rw [Subsingleton.elim i 0]]
  exact h (mem_closedUnitCube_iff.mp hx 0) (mem_closedUnitCube_iff.mp hz 0) (hxz 0)

/-- The coordinate product $x \mapsto \prod_{j=0}^{d-1} x_j$ is completely monotone on
$[0, 1]^d$. -/
theorem isCompletelyMonotoneOnCube_prod (d : ℕ) :
    IsCompletelyMonotoneOnCube (fun x : Fin d → ℝ ↦ ∏ j : Fin d, x j) := by
  intro u _ x hx z hz hxz
  rw [faceAlternatingDiff_def]
  have hfac : faceRestrictAt (fun w : Fin d → ℝ ↦ ∏ j : Fin d, w j) u x =
      fun y : u → ℝ ↦ (∏ k ∈ Finset.univ \ u, x k) * ∏ i : u, id (y i) := by
    ext y; rw [faceRestrictAt_apply, ← Finset.prod_sdiff (Finset.subset_univ u)]
    congr 1
    · exact Finset.prod_congr rfl fun k hk ↦ dite_eq_right_iff.mpr fun h ↦
        ((Finset.mem_sdiff.mp hk).2 h).elim
    · rw [← Finset.prod_coe_sort u]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  rw [hfac, alternatingDiff_const_mul, alternatingDiff_prod (fun (_ : u) ↦ id)]
  refine mul_nonneg (Finset.prod_nonneg fun k _ ↦ (mem_closedUnitCube_iff.mp hx k).1)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hxz i.1 i.2))

/-- Concrete non-constant witness for `IsCompletelyMonotoneOnCube` on `[0, 1]^2`. -/
theorem exists_nonconst_isCompletelyMonotoneOnCube :
    ∃ f : (Fin 2 → ℝ) → ℝ, IsCompletelyMonotoneOnCube f ∧ f 0 ≠ f 1 := by
  refine ⟨fun x ↦ ∏ j : Fin 2, x j, isCompletelyMonotoneOnCube_prod 2, ?_⟩
  norm_num [Fin.prod_univ_two]

private def mixedBox (u : Finset (Fin d)) (x z : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | (∀ k ∉ u, w k ∈ Set.Icc 0 (x k)) ∧ (∀ j ∈ u, w j ∈ Set.Ioc (x j) (z j))}

private lemma measurableSet_mixedBox (u : Finset (Fin d)) (x z : Fin d → ℝ) :
    MeasurableSet (mixedBox u x z) := by
  rw [show mixedBox u x z =
      Set.pi Set.univ fun k ↦ if k ∈ u then Set.Ioc (x k) (z k) else Set.Icc 0 (x k) by
    ext w; simp only [mixedBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun ⟨h1, h2⟩ k ↦ by split_ifs with hk; exacts [h2 k hk, h1 k hk],
      fun h ↦ ⟨fun k hk ↦ by simpa [hk] using h k, fun j hj ↦ by simpa [hj] using h j⟩⟩]
  exact MeasurableSet.univ_pi fun k ↦ by split_ifs; exacts [measurableSet_Ioc, measurableSet_Icc]

theorem faceAlternatingDiff_measureReal_closedBox (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν]
    (u : Finset (Fin d)) {x z : Fin d → ℝ} (hx : ∀ j ∈ u, 0 ≤ x j) (hxz : ∀ j ∈ u, x j ≤ z j) :
    faceAlternatingDiff (fun y ↦ ν.real (closedBox 0 y)) u x z =
      ν.real {w : Fin d → ℝ |
        (∀ k ∉ u, w k ∈ Set.Icc 0 (x k)) ∧ (∀ j ∈ u, w j ∈ Set.Ioc (x j) (z j))} := by
  change faceAlternatingDiff (fun y ↦ ν.real (closedBox 0 y)) u x z = ν.real (mixedBox u x z)
  induction u using Finset.induction_on generalizing x with
  | empty =>
    rw [faceAlternatingDiff_empty]; congr 1; ext w
    rw [mem_closedBox_iff_forall]; simp [mixedBox]
  | @insert j u hj ih =>
    rw [faceAlternatingDiff_insert hj]
    have hupd_ne : ∀ k ∈ u, Function.update x j (z j) k = x k := fun k hk ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hk hj) (z j) x
    rw [ih (fun k hk ↦ by rw [hupd_ne k hk]; exact hx k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ by rw [hupd_ne k hk]; exact hxz k (Finset.mem_insert_of_mem hk)),
      ih (fun k hk ↦ hx k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hxz k (Finset.mem_insert_of_mem hk))]
    have hxj0 := hx j (Finset.mem_insert_self j u)
    have hxjzj := hxz j (Finset.mem_insert_self j u)
    have hBA : mixedBox u x z ⊆ mixedBox u (Function.update x j (z j)) z := fun w ⟨h1, h2⟩ ↦
      ⟨fun k hk ↦ by
        by_cases hkj : k = j
        · subst hkj; rw [Function.update_self]; exact ⟨(h1 k hk).1, (h1 k hk).2.trans hxjzj⟩
        · rw [Function.update_of_ne hkj]; exact h1 k hk,
       fun i hi ↦ by rw [hupd_ne i hi]; exact h2 i hi⟩
    have hdiff : mixedBox u (Function.update x j (z j)) z \ mixedBox u x z =
        mixedBox (insert j u) x z := by
      ext w; simp only [mixedBox, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_insert, not_or]
      refine ⟨fun ⟨⟨hA1, hA2⟩, hnotB⟩ ↦
        ⟨fun k ⟨hkj, hku⟩ ↦ by simpa [Function.update_of_ne hkj] using hA1 k hku, fun i hi ↦ ?_⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨fun k hku ↦ ?_, fun i hiu ↦ by
          rw [hupd_ne i hiu]; exact h2 i (.inr hiu)⟩,
          fun hB ↦ not_lt_of_ge (hB.1 j hj).2 (h2 j (.inl rfl)).1⟩⟩
      · rcases hi with rfl | hiu
        · have hAj : w i ∈ Set.Icc 0 (z i) := by simpa [Function.update_self] using hA1 i hj
          refine ⟨lt_of_not_ge fun hle ↦ hnotB ⟨fun k hku ↦ ?_,
            fun l hlu ↦ by simpa [hupd_ne l hlu] using hA2 l hlu⟩, hAj.2⟩
          by_cases hki : k = i; · subst hki; exact ⟨hAj.1, hle⟩
          · simpa [Function.update_of_ne hki] using hA1 k hku
        · simpa [hupd_ne i hiu] using hA2 i hiu
      · by_cases hkj : k = j
        · subst hkj; rw [Function.update_self]
          exact ⟨hxj0.trans (h2 k (.inl rfl)).1.le, (h2 k (.inl rfl)).2⟩
        · rw [Function.update_of_ne hkj]; exact h1 k ⟨hkj, hku⟩
    rw [← hdiff, measureReal_sdiff hBA (measurableSet_mixedBox u x z)]

theorem faceAlternatingDiff_eq_measureReal_of_repr (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν]
    {c lam : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ x ∈ closedUnitCube d, f x = c + lam * ν.real (closedBox 0 x))
    {u : Finset (Fin d)} (hu : u.Nonempty) {x z : Fin d → ℝ} (hx : x ∈ closedUnitCube d)
    (hz : z ∈ closedUnitCube d) (hxz : ∀ j ∈ u, x j ≤ z j) :
    faceAlternatingDiff f u x z = lam * ν.real {w : Fin d → ℝ |
        (∀ k ∉ u, w k ∈ Set.Icc 0 (x k)) ∧ (∀ j ∈ u, w j ∈ Set.Ioc (x j) (z j))} := by
  rw [faceAlternatingDiff_congr_on (g := (fun _ ↦ c) + lam • fun y ↦ ν.real (closedBox 0 y))
      fun v _ ↦ hf _ (hybridPoint_mem_closedUnitCube hz hx v),
    faceAlternatingDiff_add, faceAlternatingDiff_const hu, zero_add, faceAlternatingDiff_smul,
    faceAlternatingDiff_measureReal_closedBox ν u
      (fun j _ ↦ (mem_closedUnitCube_iff.mp hx j).1) hxz]

theorem isCompletelyMonotoneOnCube_of_measureReal_repr (ν : Measure (Fin d → ℝ))
    [IsFiniteMeasure ν] {c lam : ℝ} (hlam : 0 ≤ lam) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ x ∈ closedUnitCube d, f x = c + lam * ν.real (closedBox 0 x)) :
    IsCompletelyMonotoneOnCube f := fun u hu x hx z hz hxz ↦ by
  rw [faceAlternatingDiff_eq_measureReal_of_repr ν hf hu hx hz hxz]
  exact mul_nonneg hlam measureReal_nonneg

theorem isCompletelyMonotoneOnCube_of_measureReal_repr_zero (ν : Measure (Fin d → ℝ))
    [IsFiniteMeasure ν] {lam : ℝ} (hlam : 0 ≤ lam) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ x ∈ closedUnitCube d, f x = f 0 + lam * ν.real (closedBox 0 x)) :
    IsCompletelyMonotoneOnCube f := isCompletelyMonotoneOnCube_of_measureReal_repr ν hlam hf

theorem eq_integral_rnDeriv_of_absolutelyContinuous (ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] (hsupp : ν (closedUnitCube d)ᶜ = 0)
    (hac : ν ≪ (volume : Measure (Fin d → ℝ))) :
    let g : (Fin d → ℝ) → ℝ := fun z ↦ (ν.rnDeriv volume z).toReal
    (∀ z, 0 ≤ g z) ∧ (∫ z in closedUnitCube d, g z = 1) ∧
      (∀ x ∈ closedUnitCube d, ν.real (closedBox 0 x) = ∫ z in closedBox 0 x, g z) := by
  intro g
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_, fun x _ ↦
    (Measure.setIntegral_toReal_rnDeriv hac (closedBox 0 x)).symm⟩
  have h1 := (prob_compl_eq_zero_iff (μ := ν) (measurableSet_closedUnitCube d)).mp hsupp
  rw [Measure.setIntegral_toReal_rnDeriv hac (closedUnitCube d), measureReal_def, h1,
    ENNReal.toReal_one]

theorem repr_eq_integral_rnDeriv_of_absolutelyContinuous (ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] (hac : ν ≪ (volume : Measure (Fin d → ℝ)))
    (c lam : ℝ) (x : Fin d → ℝ) :
    c + lam * ν.real (closedBox 0 x) =
      c + lam * ∫ z in closedBox 0 x, (ν.rnDeriv volume z).toReal := by
  rw [Measure.setIntegral_toReal_rnDeriv hac (closedBox 0 x)]

end CompleteMonotonicity

/-! ### 3. Zero-Anchored Hardy–Krause Variation and Exact Monotone Formulas -/

section ZeroAnchoredVariation

/-- Reversed `UnitGrid` with nodes `t'_i = 1 - t_{len - i}`. -/
def reverseUnitGrid (G : UnitGrid) : UnitGrid where
  len := G.len
  one_le_len := G.one_le_len
  pts := fun i ↦ 1 - G.pts i.rev
  strictMono := fun _ _ hij ↦ sub_lt_sub_left (G.strictMono (Fin.rev_lt_rev.mpr hij)) 1
  zero_eq := by simp [G.last_eq]
  last_eq := by simp [G.zero_eq]

@[simp] theorem reverseUnitGrid_len (G : UnitGrid) : (reverseUnitGrid G).len = G.len := by rfl

@[simp] theorem reverseUnitGrid_pts (G : UnitGrid) (i : Fin (G.len + 1)) :
    (reverseUnitGrid G).pts (Fin.cast (by rw [reverseUnitGrid_len]) i) = 1 - G.pts i.rev := by
  rfl

@[simp] theorem reverseUnitGrid_reverseUnitGrid (G : UnitGrid) :
    reverseUnitGrid (reverseUnitGrid G) = G := by
  cases G; simp [reverseUnitGrid]

/-- Zero-anchored Hardy–Krause variation $V_{\mathrm{HK}\mathbf{0}}(f) \in [0, \infty]$ of
$f : \mathbb{R}^\iota \to \mathbb{R}$ on $[0, 1]^\iota$, defined using
`NumberTheory.Discrepancy.vitaliVariation` on the zero-anchored coordinate face restrictions
`faceRestrictZero f u`. -/
noncomputable def hardyKrauseVariationZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
    vitaliVariation (faceRestrictZero f u)

theorem hardyKrauseVariationZero_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) :
    hardyKrauseVariationZero f =
      ∑ u ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        vitaliVariation (faceRestrictZero f u) := by rfl

private lemma gridVariation_faceRestrictZero_reflect {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (u : Finset ι) (G : u → UnitGrid) :
    gridVariation (faceRestrictZero (fun y ↦ f (1 - y)) u) G =
      gridVariation (faceRestrict f u) (fun i ↦ reverseUnitGrid (G i)) := by
  rw [gridVariation_def, gridVariation_def]
  let e : (∀ i : u, Fin (G i).len) ≃ (∀ i : u, Fin (reverseUnitGrid (G i)).len) :=
    { toFun := fun c i ↦ Fin.cast (reverseUnitGrid_len (G i)).symm (c i).rev
      invFun := fun c i ↦ (Fin.cast (reverseUnitGrid_len (G i)) (c i)).rev
      left_inv := fun c ↦ funext fun i ↦ Fin.ext (by simp)
      right_inv := fun c ↦ funext fun i ↦ Fin.ext (by simp) }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun cell _ ↦ ?_
  have hfun : faceRestrictZero (fun y ↦ f (1 - y)) u =
      fun w ↦ faceRestrict f u (1 - w) := funext (faceRestrictZero_reflect_eq f u)
  rw [hfun, alternatingDiff_reflect_fun, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  congr 2
  · ext i; simp only [gridHi_apply, gridLo_apply, e, Equiv.coe_fn_symm_mk,
      Pi.sub_apply, Pi.one_apply]
    rw [show (cell i).castSucc = Fin.cast (by rw [reverseUnitGrid_len])
        (Fin.cast (reverseUnitGrid_len (G i)) (cell i)).castSucc from Fin.ext (by simp),
      reverseUnitGrid_pts]
    congr 2; ext
    have hlt : (cell i).val < (G i).len := by
      simpa only [reverseUnitGrid_len] using (cell i).isLt
    simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc, Fin.val_cast]
    omega
  · ext i; simp only [gridLo_apply, gridHi_apply, e, Equiv.coe_fn_symm_mk,
      Pi.sub_apply, Pi.one_apply]
    rw [show (cell i).succ = Fin.cast (by rw [reverseUnitGrid_len])
        (Fin.cast (reverseUnitGrid_len (G i)) (cell i)).succ from Fin.ext (by simp),
      reverseUnitGrid_pts]
    congr 2; ext
    have hlt : (cell i).val < (G i).len := by
      simpa only [reverseUnitGrid_len] using (cell i).isLt
    simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ, Fin.val_cast]
    omega

/-- Reflection duality for face Vitali variations:
$V^{(u)}(\mathrm{faceRestrictZero}\,\tilde{f}\,u) = V^{(u)}(\mathrm{faceRestrict}\,f\,u)$. -/
theorem vitaliVariation_faceRestrictZero_reflect_eq {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (u : Finset ι) :
    vitaliVariation (faceRestrictZero (fun y ↦ f (1 - y)) u) =
      vitaliVariation (faceRestrict f u) := by
  rw [vitaliVariation_def, vitaliVariation_def]
  refine le_antisymm (iSup_le fun G ↦ ?_) (iSup_le fun G ↦ ?_)
  · rw [gridVariation_faceRestrictZero_reflect]
    exact le_iSup (fun Q : u → UnitGrid ↦ ENNReal.ofReal (gridVariation (faceRestrict f u) Q))
      (fun i ↦ reverseUnitGrid (G i))
  · have hG : G = fun i ↦ reverseUnitGrid (reverseUnitGrid (G i)) :=
      funext fun i ↦ (reverseUnitGrid_reverseUnitGrid (G i)).symm
    conv_lhs => rw [hG]
    rw [← gridVariation_faceRestrictZero_reflect f u (fun i ↦ reverseUnitGrid (G i))]
    exact le_iSup (fun Q : u → UnitGrid ↦
        ENNReal.ofReal (gridVariation (faceRestrictZero (fun y ↦ f (1 - y)) u) Q))
      (fun i ↦ reverseUnitGrid (G i))

/-- **Aistleitner–Dick reflection duality**: defining $\tilde{f}(y) \coloneqq f(\mathbf{1} - y)$,
$V_{\mathrm{HK}\mathbf{0}}(\tilde{f}) = V_{\mathrm{HK}}(f)$. -/
theorem hardyKrauseVariationZero_reflect_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) :
    hardyKrauseVariationZero (fun y ↦ f (1 - y)) = hardyKrauseVariation f := by
  rw [hardyKrauseVariationZero_def, hardyKrauseVariation_def]
  exact Finset.sum_congr rfl fun u _ ↦ vitaliVariation_faceRestrictZero_reflect_eq f u

theorem hardyKrauseVariationZero_toReal_reflect_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) :
    (hardyKrauseVariationZero (fun y ↦ f (1 - y))).toReal = (hardyKrauseVariation f).toReal := by
  rw [hardyKrauseVariationZero_reflect_eq]

private lemma sum_powerset_faceAlternatingDiff_zero {d : ℕ} (s : Finset (Fin d))
    (g : (Fin d → ℝ) → ℝ) :
    ∑ u ∈ s.powerset, faceAlternatingDiff g u 0 (hybridPoint 1 0 u) = g (hybridPoint 1 0 s) := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi]
    have h2 : ∑ u ∈ s.powerset,
        faceAlternatingDiff g (insert i u) 0 (hybridPoint 1 0 (insert i u)) =
        (∑ u ∈ s.powerset, faceAlternatingDiff (fun y ↦ g (Function.update y i 1)) u
          0 (hybridPoint 1 0 u)) -
        ∑ u ∈ s.powerset, faceAlternatingDiff g u 0 (hybridPoint 1 0 u) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hiu : i ∉ u := fun hm ↦ hi (Finset.mem_powerset.mp hu hm)
      have hhi : ∀ k ∈ u, hybridPoint (1 : Fin d → ℝ) 0 (insert i u) k =
          hybridPoint (1 : Fin d → ℝ) 0 u k := fun k hk ↦ by simp [hk]
      rw [faceAlternatingDiff_insert hiu, faceAlternatingDiff_congr_right g _ hhi,
        faceAlternatingDiff_congr_right g _ hhi,
        show hybridPoint (1 : Fin d → ℝ) 0 (insert i u) i = 1 by simp]
      exact congrArg (· - _) (faceAlternatingDiff_congr_on fun v hv ↦ by
        rw [hybridPoint_update_right_of_notMem _ _
          fun hm ↦ hiu (Finset.mem_powerset.mp hv hm)]).symm
    rw [h2, add_sub_cancel, ih, show (1 : ℝ) = (1 : Fin d → ℝ) i from rfl, ← hybridPoint_insert]

theorem sum_faceAlternatingDiff_nonempty_eq_sub {d : ℕ} (g : (Fin d → ℝ) → ℝ) :
    ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
      faceAlternatingDiff g u 0 (hybridPoint 1 0 u) = g 1 - g 0 := by
  have hall := sum_powerset_faceAlternatingDiff_zero (Finset.univ : Finset (Fin d)) g
  have hpart : (Finset.univ : Finset (Fin d)).powerset =
      insert ∅ ((Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty) := by
    ext u; simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty]; tauto
  rw [hpart, Finset.sum_insert (by simp), faceAlternatingDiff_empty, hybridPoint_univ] at hall
  linarith

theorem vitaliVariation_faceRestrictZero_of_isCompletelyMonotoneOnCube {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : IsCompletelyMonotoneOnCube g) {u : Finset (Fin d)}
    (hu : u.Nonempty) :
    vitaliVariation (faceRestrictZero g u) =
      ENNReal.ofReal (faceAlternatingDiff g u 0 (hybridPoint 1 0 u)) := by
  rw [vitaliVariation_def]
  have hconst (G : u → UnitGrid) :
      gridVariation (faceRestrictZero g u) G = faceAlternatingDiff g u 0 (hybridPoint 1 0 u) := by
    rw [gridVariation_def]
    have hnn : ∀ cell : ∀ i : u, Fin (G i).len,
        0 ≤ alternatingDiff (faceRestrictZero g u) (gridLo G cell) (gridHi G cell) :=
      fun cell ↦ by
      let x₀ : Fin d → ℝ := fun k ↦ if hk : k ∈ u then gridLo G cell ⟨k, hk⟩ else 0
      let z₀ : Fin d → ℝ := fun k ↦ if hk : k ∈ u then gridHi G cell ⟨k, hk⟩ else 0
      have hx₀ : x₀ ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun k ↦ by
        dsimp [x₀]; split_ifs with hk
        · rw [gridLo_apply]; exact (G ⟨k, hk⟩).pts_mem_Icc _
        · exact ⟨le_rfl, zero_le_one⟩
      have hz₀ : z₀ ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun k ↦ by
        dsimp [z₀]; split_ifs with hk
        · rw [gridHi_apply]; exact (G ⟨k, hk⟩).pts_mem_Icc _
        · exact ⟨le_rfl, zero_le_one⟩
      have hxz : ∀ k ∈ u, x₀ k ≤ z₀ k := fun k hk ↦ by
        simp only [x₀, z₀, hk, ↓reduceDIte, gridLo_apply, gridHi_apply]
        exact ((G ⟨k, hk⟩).castSucc_lt_succ _).le
      have hdiff := hg u hu x₀ hx₀ z₀ hz₀ hxz
      rw [faceAlternatingDiff_def] at hdiff
      have hfr : faceRestrictAt g u x₀ = faceRestrictZero g u := by
        ext y; simp only [faceRestrictAt_apply, faceRestrictZero_apply]; congr 1; ext k
        split_ifs with hk
        · rfl
        · simp [x₀, hk]
      have hx_eq : (fun i : u ↦ x₀ i.1) = gridLo G cell := by
        ext i; simp [x₀, i.2]
      have hz_eq : (fun i : u ↦ z₀ i.1) = gridHi G cell := by
        ext i; simp [z₀, i.2]
      rwa [hfr, hx_eq, hz_eq] at hdiff
    simp_rw [fun cell ↦ abs_of_nonneg (hnn cell)]
    have htel := (alternatingDiff_eq_sum_subgrid (faceRestrictZero g u) (0 : u → ℝ) (1 : u → ℝ)
      (fun i ↦ (G i).len) (fun i r ↦ (G i).pts r) (fun i ↦ (G i).zero_eq)
      (fun i ↦ (G i).last_eq)).symm
    have hsum_eq : (∑ cell : ∀ i : u, Fin (G i).len,
        alternatingDiff (faceRestrictZero g u) (gridLo G cell) (gridHi G cell)) =
        ∑ cell : ∀ i : u, Fin (G i).len, alternatingDiff (faceRestrictZero g u)
          (fun i ↦ (G i).pts (cell i).castSucc) (fun i ↦ (G i).pts (cell i).succ) :=
      Finset.sum_congr rfl fun cell _ ↦ by simp only [gridLo_def, gridHi_def]
    rw [hsum_eq, htel, faceAlternatingDiff_def]
    congr 1; ext i; simp [i.2]
  simp_rw [hconst]; exact ciSup_const

theorem hardyKrauseVariationZero_of_isCompletelyMonotoneOnCube {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : IsCompletelyMonotoneOnCube g) :
    hardyKrauseVariationZero g = ENNReal.ofReal (g 1 - g 0) := by
  rw [hardyKrauseVariationZero_def, Finset.sum_congr rfl fun u hu ↦
      vitaliVariation_faceRestrictZero_of_isCompletelyMonotoneOnCube hg
        (Finset.mem_filter.mp hu).2,
    ← ENNReal.ofReal_sum_of_nonneg, sum_faceAlternatingDiff_nonempty_eq_sub]
  exact fun u hu ↦ hg u (Finset.mem_filter.mp hu).2 0 (zero_mem_closedUnitCube d)
    (hybridPoint 1 0 u) (hybridPoint_mem_closedUnitCube (one_mem_closedUnitCube d)
      (zero_mem_closedUnitCube d) u) fun j hj ↦ by simp [hj]

theorem hardyKrauseVariationZero_toReal_of_isCompletelyMonotoneOnCube {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : IsCompletelyMonotoneOnCube g) :
    (hardyKrauseVariationZero g).toReal = g 1 - g 0 := by
  rw [hardyKrauseVariationZero_of_isCompletelyMonotoneOnCube hg,
    ENNReal.toReal_ofReal (sub_nonneg.mpr
      (hg.mono_on (zero_mem_closedUnitCube d) (one_mem_closedUnitCube d) fun _ ↦ zero_le_one))]

theorem hardyKrauseVariation_of_reflect_isCompletelyMonotoneOnCube {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCompletelyMonotoneOnCube (fun x ↦ f (1 - x))) :
    hardyKrauseVariation f = ENNReal.ofReal (f 0 - f 1) := by
  rw [← hardyKrauseVariationZero_reflect_eq,
    hardyKrauseVariationZero_of_isCompletelyMonotoneOnCube hf]; simp

theorem hardyKrauseVariation_ne_top_of_reflect_isCompletelyMonotoneOnCube {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsCompletelyMonotoneOnCube (fun x ↦ f (1 - x))) :
    hardyKrauseVariation f ≠ ⊤ := by
  rw [hardyKrauseVariation_of_reflect_isCompletelyMonotoneOnCube hf]; exact ENNReal.ofReal_ne_top

theorem hardyKrauseVariation_toReal_of_reflect_isCompletelyMonotoneOnCube {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsCompletelyMonotoneOnCube (fun x ↦ f (1 - x))) :
    (hardyKrauseVariation f).toReal = f 0 - f 1 := by
  rw [← hardyKrauseVariationZero_toReal_reflect_eq,
    hardyKrauseVariationZero_toReal_of_isCompletelyMonotoneOnCube hf]; simp

end ZeroAnchoredVariation

/-! ### 4. Koksma–Hlawka Bounds for Reflected Completely Monotone Functions -/

section KoksmaHlawka

theorem abs_normLocalDiscrepancy_closedBox_le_starDiscrepancy {d n : ℕ}
    (P : Fin n → Fin d → ℝ) (hP : ∀ i, P i ∈ PaperLib.MeasureTheory.unitCube d)
    {y : Fin d → ℝ} (hy : y ∈ closedUnitCube d) :
    |normLocalDiscrepancy P (closedBox 0 y)| ≤ starDiscrepancy P := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [starDiscrepancy_nonneg]
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let ym (m : ℕ) (j : Fin d) : ℝ := min 1 (y j + 1 / ((m : ℝ) + 1))
  have hym_mem (m : ℕ) : ym m ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun j ↦
    ⟨le_min zero_le_one (by linarith [(mem_closedUnitCube_iff.mp hy j).1,
      (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))]), min_le_left _ _⟩
  have hcnt_ev : ∀ᶠ m in atTop,
      pointCount P (anchoredBox (ym m)) = pointCount P (closedBox 0 y) := by
    have hall : ∀ᶠ m in atTop, ∀ i : Fin n, (P i ∈ anchoredBox (ym m) ↔ P i ∈ closedBox 0 y) :=
      Filter.eventually_all.mpr fun i ↦ by
        by_cases hmem : P i ∈ closedBox 0 y
        · exact Filter.Eventually.of_forall fun m ↦ ⟨fun _ ↦ hmem, fun _ ↦
            mem_anchoredBox_iff.mpr fun j ↦ ⟨(PaperLib.MeasureTheory.mem_unitCube.mp (hP i) j).1,
              lt_min (PaperLib.MeasureTheory.mem_unitCube.mp (hP i) j).2 (by linarith
                [(mem_closedBox_iff_forall.mp hmem j).2,
                 (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))])⟩⟩
        · rw [mem_closedBox_iff_forall] at hmem; push Not at hmem; rcases hmem with ⟨j, hj⟩
          obtain ⟨M, hM⟩ := exists_nat_one_div_lt
            (sub_pos.mpr (hj (PaperLib.MeasureTheory.mem_unitCube.mp (hP i) j).1))
          refine Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ⟨fun hanch ↦ ?_, fun hbox ↦ ?_⟩⟩
          · have hlt' := (mem_anchoredBox_iff.mp hanch j).2
            have hinv : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
            linarith [min_le_right (1 : ℝ) (y j + 1 / ((m : ℝ) + 1))]
          · linarith [(mem_closedBox_iff_forall.mp hbox j).2,
              hj (PaperLib.MeasureTheory.mem_unitCube.mp (hP i) j).1]
    filter_upwards [hall] with m hm
    rw [pointCount_eq_card_filter, pointCount_eq_card_filter]
    exact congrArg Finset.card (by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm i])
  have hvol_tendsto : Tendsto (fun m : ℕ ↦ volume.real (anchoredBox (ym m))) atTop
      (𝓝 (volume.real (closedBox 0 y))) := by
    simp_rw [fun m ↦ volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp (hym_mem m)).1,
      volume_real_closedBox_zero (mem_closedUnitCube_iff_le.mp hy).1]
    exact tendsto_finsetProd Finset.univ fun j _ ↦ by
      simpa [ym, one_div, min_eq_right (mem_closedUnitCube_iff.mp hy j).2] using
        (tendsto_const_nhds (x := (1 : ℝ))).min
          ((tendsto_const_nhds (x := y j)).add tendsto_one_div_add_atTop_nhds_zero_nat)
  have hdisc_tendsto : Tendsto (fun m : ℕ ↦ |normLocalDiscrepancy P (anchoredBox (ym m))|) atTop
      (𝓝 |normLocalDiscrepancy P (closedBox 0 y)|) := by
    have hcnt_t : Tendsto (fun m : ℕ ↦ (pointCount P (anchoredBox (ym m)) : ℝ) / (n : ℝ)) atTop
        (𝓝 ((pointCount P (closedBox 0 y) : ℝ) / (n : ℝ))) :=
      tendsto_const_nhds.congr' (by filter_upwards [hcnt_ev] with m hm; rw [hm])
    simpa [normLocalDiscrepancy_eq_sub P _ hn0] using (hvol_tendsto.sub hcnt_t).abs
  exact le_of_tendsto hdisc_tendsto (Filter.Eventually.of_forall fun m ↦
    abs_normLocalDiscrepancy_le_discrepancy P
      (mem_anchoredBoxes_iff.mpr ⟨ym m, hym_mem m, rfl⟩) (bddAbove_image_anchoredBoxes P))

/-- **Koksma–Hlawka bound for arbitrary reflected completely monotone functions**: if
$x \mapsto f(\mathbf{1} - x)$ is completely monotone on $[0, 1]^d$ (with no continuity or
measure-representation assumption), then
$|\frac{1}{n} \sum_i f(P_i) - \int_{[0, 1]^d} f| \le D^*(P) (f(\mathbf{0}) - f(\mathbf{1}))$. -/
theorem koksma_hlawka_of_reflect_isCompletelyMonotoneOnCube {d n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → Fin d → ℝ) (hP : ∀ i, P i ∈ unitCube d) {f : (Fin d → ℝ) → ℝ}
    (hcm : IsCompletelyMonotoneOnCube (fun x ↦ f (1 - x))) :
    |(∑ i : Fin n, f (P i)) / (n : ℝ) - ∫ x in closedUnitCube d, f x| ≤
      starDiscrepancy P * (f 0 - f 1) := by
  have hkh := NumberTheory.Discrepancy.koksma_hlawka hn
    (hardyKrauseVariation_ne_top_of_reflect_isCompletelyMonotoneOnCube hcm) hP
  rw [one_div_mul_eq_div,
    hardyKrauseVariation_toReal_of_reflect_isCompletelyMonotoneOnCube hcm, mul_comm] at hkh
  exact hkh

/-- Direct Fubini proof of the Koksma–Hlawka inequality for reflected measure-represented
integrands `f(1 - x) = c + λ ν([0, x])` without continuity. -/
theorem koksma_hlawka_reflect_completelyMonotone {d n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → Fin d → ℝ) (hP : ∀ i, P i ∈ PaperLib.MeasureTheory.unitCube d)
    (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν] (hsupp : ν (closedUnitCube d)ᶜ = 0)
    {c lam : ℝ} (hlam : 0 ≤ lam) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ x ∈ closedUnitCube d, f (1 - x) = c + lam * ν.real (closedBox 0 x)) :
    |(∑ i : Fin n, f (P i)) / (n : ℝ) - ∫ x in closedUnitCube d, f x| ≤
      starDiscrepancy P * (f 0 - f 1) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let μC : Measure (Fin d → ℝ) := volume.restrict (closedUnitCube d)
  let νC : Measure (Fin d → ℝ) := ν.restrict (closedUnitCube d)
  have : IsFiniteMeasure μC :=
    ⟨by rw [Measure.restrict_apply_univ, volume_closedUnitCube]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure νC := ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top ν _⟩
  let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {p | ∀ j : Fin d, 0 ≤ p.1 j ∧ p.1 j ≤ 1 - p.2 j}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ j : Fin d, ({p : (Fin d → ℝ) × (Fin d → ℝ) | 0 ≤ p.1 j} ∩
      {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 j ≤ 1 - p.2 j}) by ext p; simp [S]]
    exact MeasurableSet.iInter fun j ↦
      ((isClosed_le continuous_const ((continuous_apply j).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply j).comp continuous_fst)
          (continuous_const.sub ((continuous_apply j).comp continuous_snd)))).measurableSet
  let K (x z : Fin d → ℝ) : ℝ := S.indicator (1 : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ) (x, z)
  let B (z : Fin d → ℝ) : Set (Fin d → ℝ) := closedBox 0 (1 - z)
  have hK_box (x z : Fin d → ℝ) : K x z = (B z).indicator (1 : (Fin d → ℝ) → ℝ) x := by
    simp only [K, B, Set.indicator_apply, S, Set.mem_ofPred_eq, Pi.one_apply]
    congr 1; exact propext (mem_closedBox_iff_forall (x := 0) (y := 1 - z) (z := x)).symm
  have hK_symm (x : Fin d → ℝ) (hx : x ∈ closedUnitCube d) (z : Fin d → ℝ)
      (hz : z ∈ closedUnitCube d) : K x z = (B x).indicator (1 : (Fin d → ℝ) → ℝ) z := by
    simp only [K, B, Set.indicator_apply, S, Set.mem_ofPred_eq, Pi.one_apply]
    congr 1; rw [mem_closedBox_iff_forall]
    refine propext ⟨fun h j ↦ ⟨(mem_closedUnitCube_iff.mp hz j).1, by
      simp only [Pi.sub_apply, Pi.one_apply]; linarith [(h j).2]⟩, fun h j ↦ by
      have hj := h j; simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply] at hj
      exact ⟨(mem_closedUnitCube_iff.mp hx j).1, by linarith [hj.2]⟩⟩
  have hK_int_prod : Integrable (Function.uncurry K) (μC.prod νC) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hfx (x : Fin d → ℝ) (hx : x ∈ closedUnitCube d) :
      f x = c + lam * ∫ z in closedUnitCube d, K x z ∂ν := by
    have hf1 := hf (1 - x) (one_sub_mem_closedUnitCube hx)
    rw [show (1 : Fin d → ℝ) - (1 - x) = x by ext j; simp] at hf1
    rw [hf1]; congr 2
    rw [setIntegral_congr_fun (measurableSet_closedUnitCube d) (fun z hz ↦ hK_symm x hx z hz),
      integral_indicator_one (measurableSet_closedBox 0 (1 - x)),
      measureReal_restrict_apply (measurableSet_closedBox 0 (1 - x)), measureReal_def,
      measureReal_def]
    congr 1; change ν (B x) = _
    conv_lhs => rw [(Set.inter_union_sdiff (B x) (closedUnitCube d)).symm]
    have hdisj : Disjoint (B x ∩ closedUnitCube d) (B x \ closedUnitCube d) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [measure_union hdisj ((measurableSet_closedBox _ _).diff (measurableSet_closedUnitCube d)),
      measure_mono_null (fun _ (h : _ ∈ B x \ closedUnitCube d) ↦ h.2) hsupp, add_zero]
  have hK_int_z (x : Fin d → ℝ) (hx : x ∈ closedUnitCube d) : Integrable (fun z ↦ K x z) νC :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_closedBox 0 (1 - x))).congr
      (by filter_upwards [ae_restrict_mem (measurableSet_closedUnitCube d)] with z hz
          exact (hK_symm x hx z hz).symm)
  have hPi (i : Fin n) : P i ∈ closedUnitCube d := unitCube_subset_closedUnitCube d (hP i)
  have hvol_eq (z : Fin d → ℝ) (hz : z ∈ closedUnitCube d) :
      ∫ x in closedUnitCube d, K x z = volume.real (B z) := by
    rw [setIntegral_congr_fun (measurableSet_closedUnitCube d) (fun x _ ↦ hK_box x z),
      integral_indicator_one (measurableSet_closedBox 0 (1 - z)),
      measureReal_restrict_apply (measurableSet_closedBox 0 (1 - z)),
      Set.inter_eq_left.mpr (closedBox_subset_closedUnitCube (zero_mem_closedUnitCube d)
        (one_sub_mem_closedUnitCube hz))]
  have havg : (∑ i : Fin n, f (P i)) / (n : ℝ) =
      c + lam * ∫ z in closedUnitCube d, ((pointCount P (B z) : ℝ) / (n : ℝ)) ∂ν := by
    have hsum : ∑ i : Fin n, f (P i) =
        (n : ℝ) * c + lam * ∫ z in closedUnitCube d, (pointCount P (B z) : ℝ) ∂ν := by
      rw [Finset.sum_congr rfl fun i _ ↦ hfx (P i) (hPi i), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← MeasureTheory.integral_finsetSum _ fun i _ ↦ hK_int_z (P i) (hPi i)]
      exact congrArg₂ (· + ·) (by simp) (congrArg (lam * ·)
        (setIntegral_congr_fun (measurableSet_closedUnitCube d) fun z _ ↦ by
          rw [cast_pointCount_eq_sum_indicator]
          exact Finset.sum_congr rfl fun i _ ↦ hK_box (P i) z))
    rw [hsum, add_div, mul_div_cancel_left₀ _ hnr.ne', mul_div_assoc, ← integral_div]
  have hint : ∫ x in closedUnitCube d, f x =
      c + lam * ∫ z in closedUnitCube d, volume.real (B z) ∂ν := by
    rw [setIntegral_congr_fun (measurableSet_closedUnitCube d) hfx]
    have hK_left : Integrable (fun x ↦ ∫ z, K x z ∂νC) μC := hK_int_prod.integral_prod_left
    change ∫ x, (c + lam * ∫ z, K x z ∂νC) ∂μC = _
    rw [integral_add (integrable_const c) (hK_left.const_mul lam), integral_const, smul_eq_mul,
      measureReal_def, Measure.restrict_apply_univ, volume_closedUnitCube, ENNReal.toReal_one,
      one_mul, integral_const_mul, MeasureTheory.integral_integral_swap hK_int_prod]
    exact congrArg (c + lam * ·) (setIntegral_congr_fun (measurableSet_closedUnitCube d) hvol_eq)
  have hint_pt : Integrable (fun z ↦ (pointCount P (B z) : ℝ) / (n : ℝ)) νC :=
    ((MeasureTheory.integrable_finsetSum _ fun i _ ↦ hK_int_z (P i) (hPi i)).div_const _).congr
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [cast_pointCount_eq_sum_indicator]
        exact congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ ↦ hK_box (P i) z))
  have hint_vol : Integrable (fun z ↦ volume.real (B z)) νC :=
    hK_int_prod.integral_prod_right.congr (by
      filter_upwards [ae_restrict_mem (measurableSet_closedUnitCube d)] with z hz
      exact hvol_eq z hz)
  rw [havg, hint, add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub hint_pt hint_vol,
    abs_mul, abs_of_nonneg hlam]
  have hmeas_diff : MeasurableSet (closedUnitCube d \ ({0} : Set (Fin d → ℝ))) :=
    (measurableSet_closedUnitCube d).diff (measurableSet_singleton 0)
  have hbound :
      |∫ z in closedUnitCube d, ((pointCount P (B z) : ℝ) / (n : ℝ) - volume.real (B z)) ∂ν| ≤
      starDiscrepancy P * ν.real (closedUnitCube d \ {0}) := by
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hint_pt.sub hint_vol).abs
      ((integrable_const (starDiscrepancy P)).indicator hmeas_diff) ?_).trans_eq
        (by rw [integral_indicator hmeas_diff, Measure.restrict_restrict hmeas_diff,
              Set.inter_eq_left.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul, mul_comm]))
    filter_upwards [ae_restrict_mem (measurableSet_closedUnitCube d)] with z hz
    change |(pointCount P (B z) : ℝ) / (n : ℝ) - volume.real (B z)| ≤ _
    rw [← neg_normLocalDiscrepancy_eq_sub P _ hn0, abs_neg]; by_cases hz0 : z = 0
    · subst hz0
      have hcnt : pointCount P (B 0) = n := by
        rw [show B 0 = closedUnitCube d by simp [B], pointCount_eq_card_filter,
          Finset.filter_eq_self.mpr fun i _ ↦ hPi i, Finset.card_univ, Fintype.card_fin]
      rw [normLocalDiscrepancy_eq_sub P _ hn0, hcnt, show B 0 = closedUnitCube d by simp [B],
        volume_real_closedUnitCube, div_self hnr.ne', sub_self, abs_zero,
        Set.indicator_of_notMem (by simp)]
    · rw [Set.indicator_of_mem (show z ∈ closedUnitCube d \ {0} from ⟨hz, hz0⟩)]
      exact abs_normLocalDiscrepancy_closedBox_le_starDiscrepancy P hP
        (one_sub_mem_closedUnitCube hz)
  have hf01 : f 0 - f 1 = lam * ν.real (closedUnitCube d \ {0}) := by
    have hf0 := hf 1 (one_mem_closedUnitCube d); have hf1 := hf 0 (zero_mem_closedUnitCube d)
    rw [sub_self, closedBox_zero_one] at hf0
    rw [sub_zero, show closedBox (0 : Fin d → ℝ) 0 = {0} by
      ext w; simp only [mem_closedBox_iff, Set.mem_singleton_iff, le_antisymm_iff]; tauto] at hf1
    rw [hf0, hf1, measureReal_sdiff (Set.singleton_subset_iff.mpr (zero_mem_closedUnitCube d))
      (measurableSet_singleton 0)]; ring
  exact (mul_le_mul_of_nonneg_left hbound hlam).trans_eq (by rw [hf01]; ring)

end KoksmaHlawka

/-! ### 5. Two-Dimensional Smooth Mixed-Partial Formula -/

section SmoothFinTwo

private lemma mem0_Icc01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

private lemma mem1_Icc01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

private lemma Icc01_sub {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hb.2

private lemma fin2_nonempty_subsets :
    (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty =
      {{0}, {1}, (Finset.univ : Finset (Fin 2))} := by decide

private lemma vec2_mem_closedUnitCube {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : ![a, b] ∈ closedUnitCube 2 :=
  mem_closedUnitCube_iff.mpr fun i ↦ by fin_cases i; exacts [ha, hb]

private lemma eq_vec2 (x : Fin 2 → ℝ) : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl

private lemma update_vec2_zero (a b t : ℝ) :
    Function.update (![a, b] : Fin 2 → ℝ) 0 t = ![t, b] := by ext i; fin_cases i <;> simp

private lemma update_vec2_one (a b t : ℝ) :
    Function.update (![a, b] : Fin 2 → ℝ) 1 t = ![a, t] := by ext i; fin_cases i <;> simp

private lemma continuousOn_vec2_left {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContinuousOn g (closedUnitCube 2)) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ g ![t, b]) (Set.Icc (0 : ℝ) 1) :=
  hg.comp (continuous_pi fun i ↦ by fin_cases i <;> simpa using (by fun_prop)).continuousOn
    fun _ ht ↦ vec2_mem_closedUnitCube ht hb

private lemma continuousOn_vec2_right {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContinuousOn g (closedUnitCube 2)) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ g ![a, t]) (Set.Icc (0 : ℝ) 1) :=
  hg.comp (continuous_pi fun i ↦ by fin_cases i <;> simpa using (by fun_prop)).continuousOn
    fun _ ht ↦ vec2_mem_closedUnitCube ha ht

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc_sub {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) (φ φ' : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Icc (0 : ℝ) 1) t)
    (hcont : ContinuousOn φ' (Set.Icc (0 : ℝ) 1)) : ∫ t in a..b, φ' t = φ b - φ a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht ↦ (hd t (Icc01_sub ha hb ht)).continuousWithinAt.mono (Icc01_sub ha hb))
    (fun t ht ↦ have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩
      (hd t (Set.Ioo_subset_Icc_self ht01)).hasDerivAt (Icc_mem_nhds ht01.1 ht01.2))
    (hcont.mono (by rw [Set.uIcc_of_le hab]; exact Icc01_sub ha hb)).intervalIntegrable

private lemma sub_eq_integral_f1 {f f1 : (Fin 2 → ℝ) → ℝ}
    (hf1_cont : ContinuousOn f1 (closedUnitCube 2))
    (hf1 : ∀ x ∈ closedUnitCube 2,
      HasDerivWithinAt (fun t ↦ f (Function.update x 0 t)) (f1 x) (Set.Icc (0 : ℝ) 1) (x 0))
    {a b y : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : f ![b, y] - f ![a, y] = ∫ x1 in a..b, f1 ![x1, y] :=
  (integral_eq_sub_of_hasDerivWithinAt_Icc_sub ha hb hab (fun t ↦ f ![t, y]) (fun t ↦ f1 ![t, y])
    (fun t ht ↦ by simpa [update_vec2_zero] using hf1 ![t, y] (vec2_mem_closedUnitCube ht hy))
    (continuousOn_vec2_left hf1_cont hy)).symm

private lemma sub_eq_integral_f2 {f f2 : (Fin 2 → ℝ) → ℝ}
    (hf2_cont : ContinuousOn f2 (closedUnitCube 2))
    (hf2 : ∀ x ∈ closedUnitCube 2,
      HasDerivWithinAt (fun t ↦ f (Function.update x 1 t)) (f2 x) (Set.Icc (0 : ℝ) 1) (x 1))
    {x c d : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hcd : c ≤ d) :
    f ![x, d] - f ![x, c] = ∫ x2 in c..d, f2 ![x, x2] :=
  (integral_eq_sub_of_hasDerivWithinAt_Icc_sub hc hd hcd (fun t ↦ f ![x, t]) (fun t ↦ f2 ![x, t])
    (fun t ht ↦ by simpa [update_vec2_one] using hf2 ![x, t] (vec2_mem_closedUnitCube hx ht))
    (continuousOn_vec2_right hf2_cont hx)).symm

private lemma alternatingDiff_univ_finTwo (f : (Fin 2 → ℝ) → ℝ) (a b : Fin 2 → ℝ) :
    NumberTheory.Discrepancy.alternatingDiff f a b =
      f ![b 0, b 1] - f ![a 0, b 1] - f ![b 0, a 1] + f ![a 0, a 1] := by
  rw [← faceAlternatingDiff_univ,
    show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by ext i; fin_cases i <;> simp,
    faceAlternatingDiff_insert (by simp), faceAlternatingDiff_singleton,
    faceAlternatingDiff_singleton, eq_vec2 a, update_vec2_zero, update_vec2_one]
  simp [update_vec2_one]; ring

private lemma vitaliVariation_faceRestrict_of_nonneg {d : ℕ} {u : Finset (Fin d)}
    {f : (Fin d → ℝ) → ℝ}
    (h : ∀ (G : u → UnitGrid) (cell : ∀ i : u, Fin (G i).len),
      0 ≤ NumberTheory.Discrepancy.alternatingDiff (faceRestrict f u)
        (gridLo G cell) (gridHi G cell)) :
    vitaliVariation (faceRestrict f u) =
      ENNReal.ofReal (NumberTheory.Discrepancy.alternatingDiff (faceRestrict f u) 0 1) := by
  rw [vitaliVariation_def]
  have hconst (G : u → UnitGrid) :
      gridVariation (faceRestrict f u) G =
        NumberTheory.Discrepancy.alternatingDiff (faceRestrict f u) 0 1 := by
    rw [gridVariation_def]
    simp_rw [fun cell ↦ abs_of_nonneg (h G cell)]
    have hsum_eq : (∑ cell : ∀ i : u, Fin (G i).len,
        NumberTheory.Discrepancy.alternatingDiff (faceRestrict f u)
          (gridLo G cell) (gridHi G cell)) =
        ∑ cell : ∀ i : u, Fin (G i).len,
          NumberTheory.Discrepancy.alternatingDiff (faceRestrict f u)
            (fun i ↦ (G i).pts (cell i).castSucc) (fun i ↦ (G i).pts (cell i).succ) :=
      Finset.sum_congr rfl fun cell _ ↦ by simp only [gridLo_def, gridHi_def]
    rw [hsum_eq]
    exact (alternatingDiff_eq_sum_subgrid (faceRestrict f u) 0 1 (fun i ↦ (G i).len)
      (fun i r ↦ (G i).pts r) (fun i ↦ (G i).zero_eq) (fun i ↦ (G i).last_eq)).symm
  simp_rw [hconst]; exact ciSup_const

theorem alternatingDiff_finTwo_eq_integral {f f1 f12 : (Fin 2 → ℝ) → ℝ}
    (hf1_cont : ContinuousOn f1 (closedUnitCube 2))
    (hf12_cont : ContinuousOn f12 (closedUnitCube 2))
    (hf1 : ∀ x ∈ closedUnitCube 2,
      HasDerivWithinAt (fun t ↦ f (Function.update x 0 t)) (f1 x) (Set.Icc (0 : ℝ) 1) (x 0))
    (hf12 : ∀ x ∈ closedUnitCube 2,
      HasDerivWithinAt (fun t ↦ f1 (Function.update x 1 t)) (f12 x) (Set.Icc (0 : ℝ) 1) (x 1))
    {a b c d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hcd : c ≤ d) :
    NumberTheory.Discrepancy.alternatingDiff f ![a, c] ![b, d] =
      ∫ x1 in a..b, ∫ x2 in c..d, f12 ![x1, x2] := by
  have hi (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      IntervalIntegrable (fun t ↦ f1 ![t, y]) volume a b :=
    ((continuousOn_vec2_left hf1_cont hy).mono (by rw [Set.uIcc_of_le hab]; exact Icc01_sub ha hb)
      ).intervalIntegrable
  have htop := sub_eq_integral_f1 hf1_cont hf1 ha hb hab hd
  have hbot := sub_eq_integral_f1 hf1_cont hf1 ha hb hab hc
  have hsub := (intervalIntegral.integral_sub (μ := volume) (hi d hd) (hi c hc)).symm
  have hcongr : ∫ x1 in a..b, (f1 ![x1, d] - f1 ![x1, c]) =
      ∫ x1 in a..b, ∫ x2 in c..d, f12 ![x1, x2] := intervalIntegral.integral_congr fun x1 hx1 ↦ by
    rw [Set.uIcc_of_le hab] at hx1
    exact sub_eq_integral_f2 hf12_cont hf12 (Icc01_sub ha hb hx1) hc hd hcd
  rw [alternatingDiff_univ_finTwo]; simp; linarith

section SmoothFinTwoMain

variable {f f1 f2 f12 : (Fin 2 → ℝ) → ℝ}
  (hf1_cont : ContinuousOn f1 (closedUnitCube 2)) (hf2_cont : ContinuousOn f2 (closedUnitCube 2))
  (hf12_cont : ContinuousOn f12 (closedUnitCube 2))
  (hf1 : ∀ x ∈ closedUnitCube 2,
    HasDerivWithinAt (fun t ↦ f (Function.update x 0 t)) (f1 x) (Set.Icc (0 : ℝ) 1) (x 0))
  (hf2 : ∀ x ∈ closedUnitCube 2,
    HasDerivWithinAt (fun t ↦ f (Function.update x 1 t)) (f2 x) (Set.Icc (0 : ℝ) 1) (x 1))
  (hf12 : ∀ x ∈ closedUnitCube 2,
    HasDerivWithinAt (fun t ↦ f1 (Function.update x 1 t)) (f12 x) (Set.Icc (0 : ℝ) 1) (x 1))
include hf1_cont hf2_cont hf12_cont hf1 hf2 hf12

theorem integral_partials_finTwo_eq :
    (∫ x1 in (0 : ℝ)..1, f1 ![x1, 1]) + (∫ x2 in (0 : ℝ)..1, f2 ![1, x2]) +
      (∫ x1 in (0 : ℝ)..1, ∫ x2 in (0 : ℝ)..1, f12 ![x1, x2]) =
    3 * f ![1, 1] - 2 * f ![0, 1] - 2 * f ![1, 0] + f ![0, 0] := by
  have hi1 := sub_eq_integral_f1 hf1_cont hf1 mem0_Icc01 mem1_Icc01 zero_le_one mem1_Icc01
  have hi2 := sub_eq_integral_f2 hf2_cont hf2 mem1_Icc01 mem0_Icc01 mem1_Icc01 zero_le_one
  have hi12 := alternatingDiff_finTwo_eq_integral hf1_cont hf12_cont hf1 hf12
    mem0_Icc01 mem1_Icc01 zero_le_one mem0_Icc01 mem1_Icc01 zero_le_one
  rw [alternatingDiff_univ_finTwo] at hi12; simp at hi12; linarith

theorem hardyKrauseVariation_finTwo_of_nonneg_partials
    (hf1_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f1 ![t, 1])
    (hf2_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f2 ![1, t])
    (hf12_nonneg : ∀ x ∈ closedUnitCube 2, 0 ≤ f12 x) :
    hardyKrauseVariation f =
      ENNReal.ofReal (3 * f ![1, 1] - 2 * f ![0, 1] - 2 * f ![1, 0] + f ![0, 0]) := by
  have hface0 {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
      0 ≤ f ![b, 1] - f ![a, 1] := by
    rw [sub_eq_integral_f1 hf1_cont hf1 ha hb hab mem1_Icc01]
    exact intervalIntegral.integral_nonneg hab fun t ht ↦ hf1_nonneg t (Icc01_sub ha hb ht)
  have hface1 {c d : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hcd : c ≤ d) :
      0 ≤ f ![1, d] - f ![1, c] := by
    rw [sub_eq_integral_f2 hf2_cont hf2 mem1_Icc01 hc hd hcd]
    exact intervalIntegral.integral_nonneg hcd fun t ht ↦ hf2_nonneg t (Icc01_sub hc hd ht)
  have hface01 {a b c d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
      (hab : a ≤ b) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hcd : c ≤ d) :
      0 ≤ NumberTheory.Discrepancy.alternatingDiff f ![a, c] ![b, d] := by
    rw [alternatingDiff_finTwo_eq_integral hf1_cont hf12_cont hf1 hf12 ha hb hab hc hd hcd]
    exact intervalIntegral.integral_nonneg hab fun x1 hx1 ↦ intervalIntegral.integral_nonneg hcd
      fun x2 hx2 ↦ hf12_nonneg _
        (vec2_mem_closedUnitCube (Icc01_sub ha hb hx1) (Icc01_sub hc hd hx2))
  let e0 : Fin 1 ≃ ↥({0} : Finset (Fin 2)) :=
    ⟨fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩, fun _ ↦ 0,
      fun i ↦ Subsingleton.elim _ _, fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm⟩
  let e1 : Fin 1 ≃ ↥({1} : Finset (Fin 2)) :=
    ⟨fun _ ↦ ⟨1, Finset.mem_singleton_self 1⟩, fun _ ↦ 0,
      fun i ↦ Subsingleton.elim _ _, fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm⟩
  let e01 : Fin 2 ≃ ↥(Finset.univ : Finset (Fin 2)) :=
    ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hdiff0 (a b : ↥({0} : Finset (Fin 2)) → ℝ) :
      NumberTheory.Discrepancy.alternatingDiff (faceRestrict f {0}) a b =
        f ![b ⟨0, Finset.mem_singleton_self 0⟩, 1] -
          f ![a ⟨0, Finset.mem_singleton_self 0⟩, 1] := by
    rw [← alternatingDiff_comp_equiv e0 (faceRestrict f {0}) a b, alternatingDiff_one,
      faceRestrict_apply, faceRestrict_apply]
    exact congrArg₂ (· - ·)
      (congrArg f (by ext k; fin_cases k <;> simp [e0]))
      (congrArg f (by ext k; fin_cases k <;> simp [e0]))
  have hdiff1 (a b : ↥({1} : Finset (Fin 2)) → ℝ) :
      NumberTheory.Discrepancy.alternatingDiff (faceRestrict f {1}) a b =
        f ![1, b ⟨1, Finset.mem_singleton_self 1⟩] -
          f ![1, a ⟨1, Finset.mem_singleton_self 1⟩] := by
    rw [← alternatingDiff_comp_equiv e1 (faceRestrict f {1}) a b, alternatingDiff_one,
      faceRestrict_apply, faceRestrict_apply]
    exact congrArg₂ (· - ·)
      (congrArg f (by ext k; fin_cases k <;> simp [e1]))
      (congrArg f (by ext k; fin_cases k <;> simp [e1]))
  have hdiff01 (a b : ↥(Finset.univ : Finset (Fin 2)) → ℝ) :
      NumberTheory.Discrepancy.alternatingDiff (faceRestrict f Finset.univ) a b =
        NumberTheory.Discrepancy.alternatingDiff f
          ![a ⟨0, Finset.mem_univ 0⟩, a ⟨1, Finset.mem_univ 1⟩]
          ![b ⟨0, Finset.mem_univ 0⟩, b ⟨1, Finset.mem_univ 1⟩] := by
    rw [← alternatingDiff_comp_equiv e01 (faceRestrict f Finset.univ) a b]
    congr 1
    · ext x; simp [faceRestrict_apply, e01]
    · ext i; fin_cases i <;> simp [e01]
    · ext i; fin_cases i <;> simp [e01]
  have hv0 : vitaliVariation (faceRestrict f {0}) = ENNReal.ofReal (f ![1, 1] - f ![0, 1]) := by
    rw [vitaliVariation_faceRestrict_of_nonneg (fun G cell ↦ by
      rw [hdiff0, gridLo_apply, gridHi_apply]
      exact hface0 ((G _).pts_mem_Icc _) ((G _).pts_mem_Icc _) ((G _).castSucc_lt_succ _).le),
      hdiff0]
    simp
  have hv1 : vitaliVariation (faceRestrict f {1}) = ENNReal.ofReal (f ![1, 1] - f ![1, 0]) := by
    rw [vitaliVariation_faceRestrict_of_nonneg (fun G cell ↦ by
      rw [hdiff1, gridLo_apply, gridHi_apply]
      exact hface1 ((G _).pts_mem_Icc _) ((G _).pts_mem_Icc _) ((G _).castSucc_lt_succ _).le),
      hdiff1]
    simp
  have hv01 : vitaliVariation (faceRestrict f Finset.univ) =
      ENNReal.ofReal (f ![1, 1] - f ![0, 1] - f ![1, 0] + f ![0, 0]) := by
    rw [vitaliVariation_faceRestrict_of_nonneg (fun G cell ↦ by
      rw [hdiff01, gridLo_apply, gridLo_apply, gridHi_apply, gridHi_apply]
      exact hface01 ((G _).pts_mem_Icc _) ((G _).pts_mem_Icc _) ((G _).castSucc_lt_succ _).le
        ((G _).pts_mem_Icc _) ((G _).pts_mem_Icc _) ((G _).castSucc_lt_succ _).le),
      hdiff01, alternatingDiff_univ_finTwo]
    simp
  rw [hardyKrauseVariation_def, fin2_nonempty_subsets, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hv0, hv1, hv01]
  have hnn0 := hface0 mem0_Icc01 mem1_Icc01 zero_le_one
  have hnn1 := hface1 mem0_Icc01 mem1_Icc01 zero_le_one
  have hnn01 : 0 ≤ f ![1, 1] - f ![0, 1] - f ![1, 0] + f ![0, 0] := by
    have h := hface01 mem0_Icc01 mem1_Icc01 zero_le_one mem0_Icc01 mem1_Icc01 zero_le_one
    rw [alternatingDiff_univ_finTwo] at h; simpa using h
  rw [← ENNReal.ofReal_add hnn1 hnn01, ← ENNReal.ofReal_add hnn0 (add_nonneg hnn1 hnn01)]
  congr 1; ring

theorem hardyKrauseVariation_toReal_finTwo_of_nonneg_partials
    (hf1_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f1 ![t, 1])
    (hf2_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f2 ![1, t])
    (hf12_nonneg : ∀ x ∈ closedUnitCube 2, 0 ≤ f12 x) :
    (hardyKrauseVariation f).toReal =
      3 * f ![1, 1] - 2 * f ![0, 1] - 2 * f ![1, 0] + f ![0, 0] := by
  rw [hardyKrauseVariation_finTwo_of_nonneg_partials hf1_cont hf2_cont hf12_cont hf1 hf2 hf12
      hf1_nonneg hf2_nonneg hf12_nonneg, ENNReal.toReal_ofReal (by
      rw [← integral_partials_finTwo_eq hf1_cont hf2_cont hf12_cont hf1 hf2 hf12]
      exact add_nonneg (add_nonneg (intervalIntegral.integral_nonneg zero_le_one hf1_nonneg)
        (intervalIntegral.integral_nonneg zero_le_one hf2_nonneg))
        (intervalIntegral.integral_nonneg zero_le_one fun x1 hx1 ↦
          intervalIntegral.integral_nonneg zero_le_one fun x2 hx2 ↦
            hf12_nonneg ![x1, x2] (vec2_mem_closedUnitCube hx1 hx2)))]

theorem isCompletelyMonotoneOnCube_finTwo_of_nonneg_partials
    (hf1_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f1 ![t, 0])
    (hf2_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f2 ![0, t])
    (hf12_nonneg : ∀ x ∈ closedUnitCube 2, 0 ≤ f12 x) : IsCompletelyMonotoneOnCube f := by
  intro u hu x hx z hz hxz
  have hx0 := mem_closedUnitCube_iff.mp hx 0; have hx1 := mem_closedUnitCube_iff.mp hx 1
  have hz0 := mem_closedUnitCube_iff.mp hz 0; have hz1 := mem_closedUnitCube_iff.mp hz 1
  have hu_mem : u ∈ (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  rw [fin2_nonempty_subsets] at hu_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with rfl | rfl | rfl
  · have hle0 := hxz 0 (Finset.mem_singleton_self 0)
    rw [faceAlternatingDiff_singleton, eq_vec2 x, update_vec2_zero,
      sub_eq_integral_f1 hf1_cont hf1 hx0 hz0 hle0 hx1]
    refine intervalIntegral.integral_nonneg hle0 fun t ht ↦ ?_
    have ht01 := Icc01_sub hx0 hz0 ht
    have hinc := sub_eq_integral_f2 hf12_cont hf12 ht01 mem0_Icc01 hx1 hx1.1
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(x 1), f12 ![t, s] :=
      intervalIntegral.integral_nonneg hx1.1 fun s hs ↦
        hf12_nonneg ![t, s] (vec2_mem_closedUnitCube ht01 (Icc01_sub mem0_Icc01 hx1 hs))
    linarith [hf1_zero t ht01]
  · have hle1 := hxz 1 (Finset.mem_singleton_self 1)
    rw [faceAlternatingDiff_singleton, eq_vec2 x, update_vec2_one]
    have hbase : 0 ≤ f ![0, z 1] - f ![0, x 1] := by
      rw [sub_eq_integral_f2 hf2_cont hf2 mem0_Icc01 hx1 hz1 hle1]
      exact intervalIntegral.integral_nonneg hle1 fun t ht ↦ hf2_zero t (Icc01_sub hx1 hz1 ht)
    have hrect := alternatingDiff_finTwo_eq_integral hf1_cont hf12_cont hf1 hf12
      mem0_Icc01 hx0 hx0.1 hx1 hz1 hle1
    rw [alternatingDiff_univ_finTwo] at hrect; simp at hrect
    have hrect_nn : 0 ≤ ∫ s in (0 : ℝ)..(x 0), ∫ t in (x 1)..(z 1), f12 ![s, t] :=
      intervalIntegral.integral_nonneg hx0.1 fun s hs ↦
        intervalIntegral.integral_nonneg hle1 fun t ht ↦ hf12_nonneg ![s, t]
          (vec2_mem_closedUnitCube (Icc01_sub mem0_Icc01 hx0 hs) (Icc01_sub hx1 hz1 ht))
    linarith
  · have hle0 := hxz 0 (Finset.mem_univ 0); have hle1 := hxz 1 (Finset.mem_univ 1)
    rw [faceAlternatingDiff_univ, eq_vec2 x, eq_vec2 z,
      alternatingDiff_finTwo_eq_integral hf1_cont hf12_cont hf1 hf12 hx0 hz0 hle0 hx1 hz1 hle1]
    exact intervalIntegral.integral_nonneg hle0 fun x1 hx1' ↦
      intervalIntegral.integral_nonneg hle1 fun x2 hx2' ↦ hf12_nonneg ![x1, x2]
        (vec2_mem_closedUnitCube (Icc01_sub hx0 hz0 hx1') (Icc01_sub hx1 hz1 hx2'))

theorem isCompletelyMonotoneOnCube_finTwo_of_nonneg_on_cube
    (hf1_nonneg : ∀ x ∈ closedUnitCube 2, 0 ≤ f1 x)
    (hf2_nonneg : ∀ x ∈ closedUnitCube 2, 0 ≤ f2 x)
    (hf12_nonneg : ∀ x ∈ closedUnitCube 2, 0 ≤ f12 x) : IsCompletelyMonotoneOnCube f :=
  isCompletelyMonotoneOnCube_finTwo_of_nonneg_partials hf1_cont hf2_cont hf12_cont hf1 hf2 hf12
    (fun t ht ↦ hf1_nonneg ![t, 0] (vec2_mem_closedUnitCube ht mem0_Icc01))
    (fun t ht ↦ hf2_nonneg ![0, t] (vec2_mem_closedUnitCube mem0_Icc01 ht)) hf12_nonneg

end SmoothFinTwoMain

end SmoothFinTwo

end QMC
