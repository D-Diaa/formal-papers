module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Multidimensional $L_2$ and $L_\infty$ Geometric Discrepancy Foundations

Foundational theory of multidimensional unnormalized $L_2$ star, extreme, and periodic geometric
discrepancies and $L_\infty$ star and extreme discrepancies for $N$-point configurations
$\mathcal{P} : \mathrm{Fin}\,N \to \mathbb{R}^d$ on the half-open unit cube $[0, 1)^d$
(`PaperLib.MeasureTheory.unitCube d`).

## Main declarations

* `NumberTheory.Discrepancy.axisBox`, `NumberTheory.Discrepancy.periodicIco`,
  `NumberTheory.Discrepancy.periodicBox`: axis-aligned half-open and periodic boxes in
  $\mathbb{R}^d$ with measurability and Lebesgue volume formulas.
* `NumberTheory.Discrepancy.pointCount`, `NumberTheory.Discrepancy.localDiscrepancy`:
  point-counting function $A(\mathcal{P}, B)$ and unnormalized local discrepancy
  $\Delta(\mathcal{P}, B) = A(\mathcal{P}, B) - N \lambda(B)$.
* `NumberTheory.Discrepancy.l2StarDiscrepancySq`, `NumberTheory.Discrepancy.l2StarDiscrepancy`,
  `NumberTheory.Discrepancy.l2ExtremeDiscrepancySq`,
  `NumberTheory.Discrepancy.l2ExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.l2PeriodicDiscrepancySq`,
  `NumberTheory.Discrepancy.l2PeriodicDiscrepancy`:
  squared and unsquared unnormalized $L_2$ star, extreme, and periodic discrepancies, permutation
  invariance, and domination $L_{2, N}^{\mathrm{extr}}(\mathcal{P}) \le
  L_{2, N}^{\mathrm{per}}(\mathcal{P})$.
* `NumberTheory.Discrepancy.l2StarDiscrepancySq_eq_warnock`,
  `NumberTheory.Discrepancy.l2ExtremeDiscrepancySq_eq_warnock`,
  `NumberTheory.Discrepancy.l2PeriodicDiscrepancySq_eq_warnock`:
  Warnock's exact closed-form formulas for all dimensions $d \in \mathbb{N}$.
* `NumberTheory.Discrepancy.geomShift`,
  `NumberTheory.Discrepancy.l2PeriodicDiscrepancySq_eq_integral_geomShift`,
  `NumberTheory.Discrepancy.exists_geomShift_l2StarDiscrepancy_le_periodic`:
  coordinatewise geometric shifts modulo $1$ and Lev's geometric-shift identity.
* `NumberTheory.Discrepancy.linfStarDiscrepancy`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.linfStarDiscrepancy_le_extreme`,
  `NumberTheory.Discrepancy.linfExtremeDiscrepancy_le_two_pow_mul_star`:
  unnormalized $L_\infty$ star and extreme discrepancies and their equivalence
  $D_N^*(\mathcal{P}) \le D_N(\mathcal{P}) \le 2^d D_N^*(\mathcal{P})$.
-/

@[expose] public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace NumberTheory.Discrepancy

/-! ### 1. Boxes, Counts, and Local Discrepancy -/

/-- The axis-aligned half-open box $\prod_{i=1}^d [x_i, y_i) \subset \mathbb{R}^d$. -/
def axisBox {d : ℕ} (x y : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ico (x i) (y i)

theorem axisBox_def {d : ℕ} (x y : Fin d → ℝ) :
    axisBox x y = Set.pi Set.univ fun i ↦ Set.Ico (x i) (y i) := rfl

@[simp, grind =] theorem mem_axisBox {d : ℕ} {x y z : Fin d → ℝ} :
    z ∈ axisBox x y ↔ ∀ i, z i ∈ Set.Ico (x i) (y i) := by simp [axisBox]

@[measurability] theorem measurableSet_axisBox {d : ℕ} (x y : Fin d → ℝ) :
    MeasurableSet (axisBox x y) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Real-valued Lebesgue volume of `axisBox x y` when $x_i \le y_i$ for all $i$. -/
theorem volume_real_axisBox {d : ℕ} {x y : Fin d → ℝ} (hxy : ∀ i, x i ≤ y i) :
    volume.real (axisBox x y) = ∏ i : Fin d, (y i - x i) := by
  rw [measureReal_def, axisBox, Real.volume_pi_Ico, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr (hxy i))

/-- Real-valued Lebesgue volume of the anchored box `axisBox 0 t` when $0 \le t_i$ for all $i$. -/
theorem volume_real_axisBox_zero {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i) :
    volume.real (axisBox 0 t) = ∏ i : Fin d, t i := by
  simpa using volume_real_axisBox (x := 0) ht

/-- The 1D periodic half-open interval $I(x, y) \subset [0, 1)$: $[x, y)$ when $x < y$, and
$[x, 1) \cup [0, y)$ when $y \le x$. -/
noncomputable def periodicIco (x y : ℝ) : Set ℝ :=
  if x < y then Set.Ico x y else Set.Ico x 1 ∪ Set.Ico 0 y

theorem periodicIco_def (x y : ℝ) :
    periodicIco x y = if x < y then Set.Ico x y else Set.Ico x 1 ∪ Set.Ico 0 y := rfl

@[simp, grind =] theorem mem_periodicIco {x y z : ℝ} :
    z ∈ periodicIco x y ↔
      if x < y then z ∈ Set.Ico x y else z ∈ Set.Ico x 1 ∨ z ∈ Set.Ico 0 y := by
  rw [periodicIco_def]; split_ifs <;> simp

@[measurability] theorem measurableSet_periodicIco (x y : ℝ) :
    MeasurableSet (periodicIco x y) := by
  rw [periodicIco_def]; split_ifs <;>
    [exact measurableSet_Ico; exact measurableSet_Ico.union measurableSet_Ico]

/-- Lebesgue measure of `periodicIco x y` for $x, y \in [0, 1)$. -/
theorem volume_periodicIco {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    volume (periodicIco x y) = ENNReal.ofReal (if x < y then y - x else 1 - (x - y)) := by
  rw [periodicIco_def]; split_ifs with hxy
  · exact Real.volume_Ico
  · have hdisj : Disjoint (Set.Ico x 1) (Set.Ico 0 y) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (h1.1.trans_lt h2.2)
    rw [measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hy.1)]
    congr 1; ring

/-- Real-valued Lebesgue measure of `periodicIco x y` for $x, y \in [0, 1)$. -/
theorem volume_real_periodicIco {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    volume.real (periodicIco x y) = if x < y then y - x else 1 - (x - y) := by
  rw [measureReal_def, volume_periodicIco hx hy, ENNReal.toReal_ofReal]
  split_ifs <;> linarith [hx.2, hy.1]

/-- The $d$-dimensional periodic box $\prod_{i=1}^d I(x_i, y_i) \subset [0, 1)^d$. -/
noncomputable def periodicBox {d : ℕ} (x y : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ periodicIco (x i) (y i)

theorem periodicBox_def {d : ℕ} (x y : Fin d → ℝ) :
    periodicBox x y = Set.pi Set.univ fun i ↦ periodicIco (x i) (y i) := rfl

@[simp, grind =] theorem mem_periodicBox {d : ℕ} {x y z : Fin d → ℝ} :
    z ∈ periodicBox x y ↔ ∀ i, z i ∈ periodicIco (x i) (y i) := by simp [periodicBox]

@[measurability] theorem measurableSet_periodicBox {d : ℕ} (x y : Fin d → ℝ) :
    MeasurableSet (periodicBox x y) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_periodicIco _ _

/-- When $x_i < y_i$ for every coordinate $i$, `periodicBox x y` coincides with `axisBox x y`. -/
theorem periodicBox_eq_axisBox_of_lt {d : ℕ} {x y : Fin d → ℝ} (hxy : ∀ i, x i < y i) :
    periodicBox x y = axisBox x y := by
  ext z; simp [mem_periodicBox, mem_axisBox, periodicIco_def, hxy]

/-- Real-valued Lebesgue volume of `periodicBox x y` for $x, y \in [0, 1)^d$. -/
theorem volume_real_periodicBox {d : ℕ} {x y : Fin d → ℝ} (hx : x ∈ unitCube d)
    (hy : y ∈ unitCube d) :
    volume.real (periodicBox x y) =
      ∏ i : Fin d, if x i < y i then y i - x i else 1 - (x i - y i) := by
  rw [measureReal_def, periodicBox, volume_pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, volume_real_periodicIco (mem_unitCube.mp hx i) (mem_unitCube.mp hy i)]

/-- Number of points $A(\mathcal{P}, B) = |\{k \in \mathrm{Fin}\,N : P_k \in B\}|$ of a
configuration `P : Fin N → Fin d → ℝ` lying in `B`. -/
noncomputable def pointCount {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) : ℕ := by
  classical exact (Finset.univ.filter fun k ↦ P k ∈ B).card

theorem pointCount_def {d N : ℕ} (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    pointCount P B = (@Finset.filter (Fin N) (fun k ↦ P k ∈ B)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card := rfl

@[simp, grind =] theorem pointCount_eq_card_filter {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ))
    [DecidablePred fun k : Fin N ↦ P k ∈ B] :
    pointCount P B = (Finset.univ.filter fun k ↦ P k ∈ B).card := by
  rw [pointCount_def]; exact Subsingleton.elim (fun _ ↦ Classical.propDecidable _) _ ▸ rfl

theorem pointCount_empty {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    pointCount P (∅ : Set (Fin d → ℝ)) = 0 := by classical simp [pointCount_eq_card_filter]

theorem pointCount_univ {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    pointCount P (Set.univ : Set (Fin d → ℝ)) = N := by classical simp [pointCount_eq_card_filter]

/-- Point count is bounded above by the number of points $N$. -/
theorem pointCount_le {d N : ℕ} (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    pointCount P B ≤ N := by
  classical simpa [pointCount_eq_card_filter] using
    Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun k ↦ P k ∈ B)

/-- Expresses `(pointCount P B : ℝ)` as a finite sum of indicator values. -/
theorem cast_pointCount_eq_sum_indicator {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (B : Set (Fin d → ℝ)) :
    (pointCount P B : ℝ) = ∑ k : Fin N, B.indicator (1 : (Fin d → ℝ) → ℝ) (P k) := by
  classical
  rw [pointCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : P k ∈ B <;> simp [hk]

/-- Reindexing along `e : Fin M ≃ Fin N` preserves `pointCount`. -/
theorem pointCount_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ))
    (e : Fin M ≃ Fin N) : pointCount (P ∘ e) B = pointCount P B := by
  apply Nat.cast_injective (R := ℝ)
  rw [cast_pointCount_eq_sum_indicator, cast_pointCount_eq_sum_indicator]
  exact e.sum_comp fun k ↦ B.indicator (1 : (Fin d → ℝ) → ℝ) (P k)

/-- Unnormalized local discrepancy $\Delta(\mathcal{P}, B) = A(\mathcal{P}, B) - N \lambda(B)$. -/
noncomputable def localDiscrepancy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) : ℝ :=
  (pointCount P B : ℝ) - (N : ℝ) * volume.real B

theorem localDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    localDiscrepancy P B = (pointCount P B : ℝ) - (N : ℝ) * volume.real B := rfl

@[simp] theorem localDiscrepancy_empty {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    localDiscrepancy P (∅ : Set (Fin d → ℝ)) = 0 := by simp [localDiscrepancy_def]

/-- Reindexing along `e : Fin M ≃ Fin N` preserves `localDiscrepancy`. -/
theorem localDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ))
    (e : Fin M ≃ Fin N) : localDiscrepancy (P ∘ e) B = localDiscrepancy P B := by
  have hMN : M = N := by simpa using Fintype.card_congr e
  rw [localDiscrepancy_def, localDiscrepancy_def, pointCount_comp_equiv, hMN]

/-- If $\lambda(B) \le 1$, then $|\Delta(\mathcal{P}, B)| \le N$. -/
theorem abs_localDiscrepancy_le {d N : ℕ} (P : Fin N → Fin d → ℝ) {B : Set (Fin d → ℝ)}
    (hvol : volume.real B ≤ 1) : |localDiscrepancy P B| ≤ N := by
  rw [localDiscrepancy_def, abs_le]
  have h0 : (0 : ℝ) ≤ pointCount P B := Nat.cast_nonneg _
  have hN : (pointCount P B : ℝ) ≤ N := Nat.cast_le.mpr (pointCount_le P B)
  have hV : 0 ≤ volume.real B := measureReal_nonneg
  constructor <;> nlinarith

/-! ### 2. $L_2$ and $L_\infty$ Discrepancies and Basic Properties -/

/-- Squared unnormalized $L_2$ star discrepancy
$(L_{2, N}(\mathcal{P}))^2 = \int_{[0, 1)^d} \Delta(\mathcal{P}, [0, t))^2\, dt$. -/
noncomputable def l2StarDiscrepancySq {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  ∫ t in unitCube d, (localDiscrepancy P (axisBox 0 t)) ^ 2

theorem l2StarDiscrepancySq_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2StarDiscrepancySq P = ∫ t in unitCube d, (localDiscrepancy P (axisBox 0 t)) ^ 2 := rfl

/-- Unnormalized $L_2$ star discrepancy $L_{2, N}(\mathcal{P})$. -/
noncomputable def l2StarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  Real.sqrt (l2StarDiscrepancySq P)

theorem l2StarDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2StarDiscrepancy P = Real.sqrt (l2StarDiscrepancySq P) := rfl

/-- Squared unnormalized $L_2$ extreme discrepancy
$(L_{2, N}^{\mathrm{extr}}(\mathcal{P}))^2 = \int_{[0, 1)^d} \int_{\prod (x_i, 1)}
\Delta(\mathcal{P}, [x, y))^2\, dy\, dx$. -/
noncomputable def l2ExtremeDiscrepancySq {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  ∫ x in unitCube d, ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
    (localDiscrepancy P (axisBox x y)) ^ 2

theorem l2ExtremeDiscrepancySq_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2ExtremeDiscrepancySq P =
      ∫ x in unitCube d, ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (localDiscrepancy P (axisBox x y)) ^ 2 := rfl

/-- Unnormalized $L_2$ extreme discrepancy $L_{2, N}^{\mathrm{extr}}(\mathcal{P})$. -/
noncomputable def l2ExtremeDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  Real.sqrt (l2ExtremeDiscrepancySq P)

theorem l2ExtremeDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2ExtremeDiscrepancy P = Real.sqrt (l2ExtremeDiscrepancySq P) := rfl

/-- Squared unnormalized $L_2$ periodic discrepancy
$(L_{2, N}^{\mathrm{per}}(\mathcal{P}))^2 = \int_{[0, 1)^d} \int_{[0, 1)^d}
\Delta(\mathcal{P}, B(x, y))^2\, dy\, dx$. -/
noncomputable def l2PeriodicDiscrepancySq {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  ∫ x in unitCube d, ∫ y in unitCube d, (localDiscrepancy P (periodicBox x y)) ^ 2

theorem l2PeriodicDiscrepancySq_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2PeriodicDiscrepancySq P =
      ∫ x in unitCube d, ∫ y in unitCube d, (localDiscrepancy P (periodicBox x y)) ^ 2 := rfl

/-- Unnormalized $L_2$ periodic discrepancy $L_{2, N}^{\mathrm{per}}(\mathcal{P})$. -/
noncomputable def l2PeriodicDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  Real.sqrt (l2PeriodicDiscrepancySq P)

theorem l2PeriodicDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2PeriodicDiscrepancy P = Real.sqrt (l2PeriodicDiscrepancySq P) := rfl

/-- Coordinatewise geometric shift $\mathcal{P} + \delta \pmod 1$ defined by
$(\mathcal{P} + \delta)_{k, i} = \{P_{k, i} + \delta_i\}$. -/
noncomputable def geomShift {d N : ℕ} (P : Fin N → Fin d → ℝ) (δ : Fin d → ℝ) :
    Fin N → Fin d → ℝ :=
  fun k i ↦ Int.fract (P k i + δ i)

theorem geomShift_def {d N : ℕ} (P : Fin N → Fin d → ℝ) (δ : Fin d → ℝ) :
    geomShift P δ = fun k i ↦ Int.fract (P k i + δ i) := rfl

@[simp, grind =] theorem geomShift_apply {d N : ℕ} (P : Fin N → Fin d → ℝ) (δ : Fin d → ℝ)
    (k : Fin N) (i : Fin d) : geomShift P δ k i = Int.fract (P k i + δ i) := rfl

/-- Every point of a geometrically shifted configuration lies in $[0, 1)^d$. -/
theorem geomShift_mem_unitCube {d N : ℕ} (P : Fin N → Fin d → ℝ) (δ : Fin d → ℝ) (k : Fin N) :
    geomShift P δ k ∈ unitCube d :=
  mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Unnormalized $L_\infty$ star discrepancy
$D_N^*(\mathcal{P}) = \sup_{t \in [0, 1]^d} |\Delta(\mathcal{P}, [0, t))|$. -/
noncomputable def linfStarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  sSup ((fun t ↦ |localDiscrepancy P (axisBox 0 t)|) '' Set.Icc (0 : Fin d → ℝ) 1)

theorem linfStarDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfStarDiscrepancy P =
      sSup ((fun t ↦ |localDiscrepancy P (axisBox 0 t)|) '' Set.Icc (0 : Fin d → ℝ) 1) := rfl

/-- Unnormalized $L_\infty$ extreme discrepancy
$D_N(\mathcal{P}) = \sup_{x, y \in [0, 1]^d,\, x \le y} |\Delta(\mathcal{P}, [x, y))|$. -/
noncomputable def linfExtremeDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
    (∀ i, x i ≤ y i) ∧ r = |localDiscrepancy P (axisBox x y)|}

theorem linfExtremeDiscrepancy_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfExtremeDiscrepancy P =
      sSup {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
        (∀ i, x i ≤ y i) ∧ r = |localDiscrepancy P (axisBox x y)|} := rfl

/-- Nonnegativity of `l2StarDiscrepancySq`. -/
theorem l2StarDiscrepancySq_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ l2StarDiscrepancySq P := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `l2ExtremeDiscrepancySq`. -/
theorem l2ExtremeDiscrepancySq_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ l2ExtremeDiscrepancySq P := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `l2PeriodicDiscrepancySq`. -/
theorem l2PeriodicDiscrepancySq_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ l2PeriodicDiscrepancySq P := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `l2StarDiscrepancy`. -/
theorem l2StarDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ l2StarDiscrepancy P := Real.sqrt_nonneg _

/-- Nonnegativity of `l2ExtremeDiscrepancy`. -/
theorem l2ExtremeDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ l2ExtremeDiscrepancy P := Real.sqrt_nonneg _

/-- Nonnegativity of `l2PeriodicDiscrepancy`. -/
theorem l2PeriodicDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ l2PeriodicDiscrepancy P := Real.sqrt_nonneg _

@[simp, grind =] theorem l2StarDiscrepancy_sq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2StarDiscrepancy P ^ 2 = l2StarDiscrepancySq P := Real.sq_sqrt (l2StarDiscrepancySq_nonneg P)

@[simp, grind =] theorem l2ExtremeDiscrepancy_sq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2ExtremeDiscrepancy P ^ 2 = l2ExtremeDiscrepancySq P :=
  Real.sq_sqrt (l2ExtremeDiscrepancySq_nonneg P)

@[simp, grind =] theorem l2PeriodicDiscrepancy_sq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2PeriodicDiscrepancy P ^ 2 = l2PeriodicDiscrepancySq P :=
  Real.sq_sqrt (l2PeriodicDiscrepancySq_nonneg P)

/-- Permutation invariance of `l2StarDiscrepancySq`. -/
theorem l2StarDiscrepancySq_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : l2StarDiscrepancySq (P ∘ e) = l2StarDiscrepancySq P := by
  simp_rw [l2StarDiscrepancySq_def, localDiscrepancy_comp_equiv]

/-- Permutation invariance of `l2StarDiscrepancy`. -/
theorem l2StarDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : l2StarDiscrepancy (P ∘ e) = l2StarDiscrepancy P := by
  rw [l2StarDiscrepancy_def, l2StarDiscrepancy_def, l2StarDiscrepancySq_comp_equiv]

/-- Permutation invariance of `l2ExtremeDiscrepancySq`. -/
theorem l2ExtremeDiscrepancySq_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : l2ExtremeDiscrepancySq (P ∘ e) = l2ExtremeDiscrepancySq P := by
  simp_rw [l2ExtremeDiscrepancySq_def, localDiscrepancy_comp_equiv]

/-- Permutation invariance of `l2ExtremeDiscrepancy`. -/
theorem l2ExtremeDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : l2ExtremeDiscrepancy (P ∘ e) = l2ExtremeDiscrepancy P := by
  rw [l2ExtremeDiscrepancy_def, l2ExtremeDiscrepancy_def, l2ExtremeDiscrepancySq_comp_equiv]

/-- Permutation invariance of `l2PeriodicDiscrepancySq`. -/
theorem l2PeriodicDiscrepancySq_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : l2PeriodicDiscrepancySq (P ∘ e) = l2PeriodicDiscrepancySq P := by
  simp_rw [l2PeriodicDiscrepancySq_def, localDiscrepancy_comp_equiv]

/-- Permutation invariance of `l2PeriodicDiscrepancy`. -/
theorem l2PeriodicDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (e : Fin M ≃ Fin N) : l2PeriodicDiscrepancy (P ∘ e) = l2PeriodicDiscrepancy P := by
  rw [l2PeriodicDiscrepancy_def, l2PeriodicDiscrepancy_def, l2PeriodicDiscrepancySq_comp_equiv]

/-! ### 3. Domination and Warnock's Formulas for Star and Extreme $L_2$ Discrepancy -/

private lemma setIntegral_pi_prod {d : ℕ} (s : Fin d → Set ℝ) (f : Fin d → ℝ → ℝ) :
    ∫ x in Set.pi Set.univ s, ∏ i, f i (x i) = ∏ i, ∫ t in s i, f i t := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private lemma setIntegral_unitCube_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ∫ x in unitCube d, ∏ i, f i (x i) = ∏ i, ∫ t in Set.Ico (0 : ℝ) 1, f i t :=
  setIntegral_pi_prod (fun _ ↦ Set.Ico (0 : ℝ) 1) f

private lemma integrableOn_pi_prod {d : ℕ} {s : Fin d → Set ℝ}
    (hs_sub : ∀ i, s i ⊆ Set.Ico (0 : ℝ) 1) (hs_meas : ∀ i, MeasurableSet (s i))
    {h : Fin d → ℝ → ℝ} (hm : ∀ i, Measurable (h i)) (hb : ∀ i, ∀ t ∈ s i, |h i t| ≤ 1) :
    IntegrableOn (fun x : Fin d → ℝ ↦ ∏ i : Fin d, h i (x i))
      (Set.pi Set.univ s) volume := by
  have hS_vol : volume (Set.pi Set.univ s) < ⊤ :=
    (measure_mono (show Set.pi Set.univ s ⊆ unitCube d from fun x hx ↦
      mem_unitCube.mpr fun i ↦ hs_sub i (hx i (Set.mem_univ i)))).trans_lt
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
  refine IntegrableOn.of_bound hS_vol
    (Finset.measurable_prod _ fun i _ ↦ (hm i).comp (measurable_pi_apply i)).aestronglyMeasurable
    1 ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hs_meas)] with x hx
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
    fun i _ ↦ hb i (x i) (hx i (Set.mem_univ i))

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hf)]

private lemma setIntegral_Ico_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Ico a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma setIntegral_Ioo_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Ioo a b, f t = ∫ t in a..b, f t := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma intervalIntegral_quad (c₂ c₁ c₀ a b : ℝ) :
    ∫ t in a..b, (c₂ * t ^ 2 + c₁ * t + c₀) =
      c₂ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma intervalIntegral_lin (c₁ c₀ a b : ℝ) :
    ∫ t in a..b, (c₁ * t + c₀) = c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  simpa using intervalIntegral_quad 0 c₁ c₀ a b

private lemma sq_sum_sub_mul {N : ℕ} (a : Fin N → ℝ) (v : ℝ) :
    ((∑ k : Fin N, a k) - (N : ℝ) * v) ^ 2 =
      ((N : ℝ) ^ 2 * v ^ 2 - 2 * (N : ℝ) * ∑ k : Fin N, v * a k) +
        ∑ k : Fin N, ∑ l : Fin N, a k * a l := by
  have hmul : ∑ k : Fin N, v * a k = v * ∑ k : Fin N, a k := (Finset.mul_sum _ _ _).symm
  have hsq : (∑ k : Fin N, a k) ^ 2 = ∑ k : Fin N, ∑ l : Fin N, a k * a l := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hmul, ← hsq]; ring

private lemma measurable_coord_pair {d : ℕ} (i : Fin d) :
    Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ (q.1 i, q.2 i) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

private lemma measurable_periodicIco_indicator (p : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ (periodicIco q.1 q.2).indicator (1 : ℝ → ℝ) p := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2} := by
    have hEq : {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2} =
        ({q : ℝ × ℝ | q.1 < q.2} ∩ ({q | q.1 ≤ p} ∩ {q | p < q.2})) ∪
        ({q : ℝ × ℝ | q.1 < q.2}ᶜ ∩ (({q | q.1 ≤ p} ∩ {q | p < 1}) ∪
          ({q | 0 ≤ p} ∩ {q | p < q.2}))) := by
      ext ⟨u, v⟩; by_cases huv : u < v <;> simp [huv, Set.mem_Ico]
    rw [hEq]
    have hlt : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact (hlt.inter ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd))).union
      (hlt.compl.inter (((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const measurable_const)).union
        ((measurableSet_le measurable_const measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd))))
  have hfun : (fun q : ℝ × ℝ ↦ (periodicIco q.1 q.2).indicator (1 : ℝ → ℝ) p) =
      Set.indicator {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2} (fun _ ↦ (1 : ℝ)) := by
    ext q; by_cases h : p ∈ periodicIco q.1 q.2
    · rw [Set.indicator_of_mem h,
        Set.indicator_of_mem (s := {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2}) h]; rfl
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (s := {q : ℝ × ℝ | p ∈ periodicIco q.1 q.2}) h]
  rw [hfun]; exact measurable_const.indicator hmeas

private lemma indicator_pi_eq_prod {d : ℕ} (s : Fin d → Set ℝ) (p : Fin d → ℝ) :
    (Set.pi Set.univ s).indicator (1 : (Fin d → ℝ) → ℝ) p =
      ∏ i : Fin d, (s i).indicator (1 : ℝ → ℝ) (p i) := by
  by_cases h : p ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (h i (Set.mem_univ i)), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, p i ∉ s i := by simpa [Set.mem_pi] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm

private lemma measurable_periodicBox_indicator {d : ℕ} (p : Fin d → ℝ) :
    Measurable fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (periodicBox q.1 q.2).indicator (1 : (Fin d → ℝ) → ℝ) p := by
  simp_rw [periodicBox_def, indicator_pi_eq_prod]
  exact Finset.measurable_prod _ fun i _ ↦
    (measurable_periodicIco_indicator (p i)).comp (measurable_coord_pair i)

private noncomputable def periodicSqProxy {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (q : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ((∑ k : Fin N, (periodicBox q.1 q.2).indicator (1 : (Fin d → ℝ) → ℝ) (P k)) -
    (N : ℝ) * ∏ i : Fin d, if q.1 i < q.2 i then q.2 i - q.1 i else 1 - (q.1 i - q.2 i)) ^ 2

private lemma measurable_periodicSqProxy {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    Measurable (periodicSqProxy P) := by
  have hlen : Measurable fun q : ℝ × ℝ ↦
      if q.1 < q.2 then q.2 - q.1 else 1 - (q.1 - q.2) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (measurable_snd.sub measurable_fst) (measurable_const.sub (measurable_fst.sub measurable_snd))
  exact ((Finset.measurable_sum _ fun k _ ↦ measurable_periodicBox_indicator (P k)).sub
    (measurable_const.mul
      (Finset.measurable_prod _ fun i _ ↦ hlen.comp (measurable_coord_pair i)))).pow_const 2

private lemma periodicSqProxy_eq {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    periodicSqProxy P (x, y) = (localDiscrepancy P (periodicBox x y)) ^ 2 := by
  simp only [periodicSqProxy, localDiscrepancy_def, cast_pointCount_eq_sum_indicator,
    volume_real_periodicBox hx hy]

private lemma integrable_prod_periodic_sq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
    Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (localDiscrepancy P (periodicBox q.1 q.2)) ^ 2) (μ.prod μ) := by
  intro μ
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  have hmem : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d :=
    (Measure.ae_prod_iff_ae_ae
      (p := fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d)
      (((measurableSet_unitCube d).preimage measurable_fst).inter
        ((measurableSet_unitCube d).preimage measurable_snd))).mpr
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hx ↦
        (ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hy ↦ ⟨hx, hy⟩)
  refine (Integrable.of_bound (measurable_periodicSqProxy P).aestronglyMeasurable ((N : ℝ) ^ 2)
    (hmem.mono fun q ⟨hx, hy⟩ ↦ ?_)).congr
      (hmem.mono fun q ⟨hx, hy⟩ ↦ periodicSqProxy_eq P hx hy)
  have hvol : volume.real (periodicBox q.1 q.2) ≤ 1 := by
    rw [volume_real_periodicBox hx hy]
    refine Finset.prod_le_one₀ ?_ ?_ <;> intro i _ <;>
      [have hxi := mem_unitCube.mp hx i; have hxi := mem_unitCube.mp hx i] <;>
      [have hyi := mem_unitCube.mp hy i; have hyi := mem_unitCube.mp hy i] <;>
      split_ifs <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
  rw [periodicSqProxy_eq P hx hy, Real.norm_eq_abs, abs_sq]
  exact sq_le_sq.mpr ((abs_localDiscrepancy_le P hvol).trans (le_abs_self _))

/-- For every point configuration $\mathcal{P}$, the squared extreme $L_2$ discrepancy is at most
the squared periodic $L_2$ discrepancy. -/
theorem l2ExtremeDiscrepancySq_le_periodic {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2ExtremeDiscrepancySq P ≤ l2PeriodicDiscrepancySq P := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  let f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun q ↦ (localDiscrepancy P (periodicBox q.1 q.2)) ^ 2
  have hf_int : Integrable f (μ.prod μ) := integrable_prod_periodic_sq P
  let ltSet : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {q | ∀ i : Fin d, q.1 i < q.2 i}
  have hlt_meas : MeasurableSet ltSet := by
    rw [show ltSet = ⋂ i : Fin d, {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i < q.2 i} by
      ext; simp [ltSet]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  have hlt_int : Integrable (ltSet.indicator f) (μ.prod μ) := hf_int.indicator hlt_meas
  have hLHS : l2ExtremeDiscrepancySq P = ∫ x, (∫ y, ltSet.indicator f (x, y) ∂μ) ∂μ := by
    rw [l2ExtremeDiscrepancySq_def]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x hx ↦ ?_
    have hsub : Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) ⊆ unitCube d := fun y hy ↦
      mem_unitCube.mpr fun i ↦
        ⟨(mem_unitCube.mp hx i).1.trans (hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
    rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun y hy ↦ ?_
    by_cases hxy : ∀ i, x i < y i
    · have hyS : y ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) :=
        fun i _ ↦ ⟨hxy i, (mem_unitCube.mp hy i).2⟩
      simp only [Set.indicator_of_mem hyS, Set.indicator_of_mem (show (x, y) ∈ ltSet from hxy),
        f, periodicBox_eq_axisBox_of_lt hxy]
    · have hyS : y ∉ Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) :=
        fun h ↦ hxy fun i ↦ (h i (Set.mem_univ i)).1
      simp only [Set.indicator_of_notMem hyS,
        Set.indicator_of_notMem (show (x, y) ∉ ltSet from hxy)]
  rw [hLHS, l2PeriodicDiscrepancySq_def]
  change ∫ x, (∫ y, ltSet.indicator f (x, y) ∂μ) ∂μ ≤ ∫ x, (∫ y, f (x, y) ∂μ) ∂μ
  rw [← integral_prod _ hlt_int, ← integral_prod _ hf_int]
  exact integral_mono hlt_int hf_int fun q ↦ by
    by_cases hq : q ∈ ltSet <;> simp [hq, f, sq_nonneg]

/-- For every point configuration $\mathcal{P}$,
$L_{2, N}^{\mathrm{extr}}(\mathcal{P}) \le L_{2, N}^{\mathrm{per}}(\mathcal{P})$. -/
theorem l2ExtremeDiscrepancy_le_periodic {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    l2ExtremeDiscrepancy P ≤ l2PeriodicDiscrepancy P :=
  Real.sqrt_le_sqrt (l2ExtremeDiscrepancySq_le_periodic P)

private lemma setIntegral_sub_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {f g h : α → ℝ} (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ)
    (hh : IntegrableOn h S μ) :
    ∫ x in S, (f x - g x + h x) ∂μ =
      (∫ x in S, f x ∂μ) - (∫ x in S, g x ∂μ) + (∫ x in S, h x ∂μ) := by
  have h1 : ∫ x in S, (f x - g x + h x) ∂μ = (∫ x in S, (f x - g x) ∂μ) + ∫ x in S, h x ∂μ :=
    integral_add (hf.sub hg) hh
  have h2 : ∫ x in S, (f x - g x) ∂μ = (∫ x in S, f x ∂μ) - ∫ x in S, g x ∂μ := integral_sub hf hg
  rw [h1, h2]

private lemma setIntegral_pi_sq_sum_sub_mul {d N : ℕ} (s : Fin d → Set ℝ)
    (hs_sub : ∀ i, s i ⊆ Set.Ico (0 : ℝ) 1) (hs_meas : ∀ i, MeasurableSet (s i))
    (v : Fin d → ℝ → ℝ) (a : Fin N → Fin d → ℝ → ℝ)
    (hv_m : ∀ i, Measurable (v i)) (ha_m : ∀ k i, Measurable (a k i))
    (hv_b : ∀ i, ∀ t ∈ s i, |v i t| ≤ 1) (ha_b : ∀ k i t, |a k i t| ≤ 1) :
    ∫ x in Set.pi Set.univ s,
      ((∑ k : Fin N, ∏ i : Fin d, a k i (x i)) - (N : ℝ) * ∏ i : Fin d, v i (x i)) ^ 2 =
      ((N : ℝ) ^ 2 * (∏ i : Fin d, ∫ t in s i, (v i t) ^ 2) -
        2 * (N : ℝ) * (∑ k : Fin N, ∏ i : Fin d, ∫ t in s i, v i t * a k i t)) +
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, ∫ t in s i, a k i t * a l i t := by
  let S : Set (Fin d → ℝ) := Set.pi Set.univ s
  have h1 : IntegrableOn (fun x ↦ (N : ℝ) ^ 2 * ∏ i : Fin d, (v i (x i)) ^ 2) S volume :=
    (integrableOn_pi_prod hs_sub hs_meas (h := fun i t ↦ (v i t) ^ 2)
      (fun i ↦ (hv_m i).pow_const 2) fun i t ht ↦ by
      rw [abs_sq, ← sq_abs]; nlinarith [hv_b i t ht, abs_nonneg (v i t)]).const_mul _
  have h2 (k : Fin N) : IntegrableOn (fun x ↦ ∏ i : Fin d, v i (x i) * a k i (x i)) S volume :=
    integrableOn_pi_prod hs_sub hs_meas (h := fun i t ↦ v i t * a k i t)
      (fun i ↦ (hv_m i).mul (ha_m k i)) fun i t ht ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hv_b i t ht) (ha_b k i t) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
  have h3 (k l : Fin N) :
      IntegrableOn (fun x ↦ ∏ i : Fin d, a k i (x i) * a l i (x i)) S volume :=
    integrableOn_pi_prod hs_sub hs_meas (h := fun i t ↦ a k i t * a l i t)
      (fun i ↦ (ha_m k i).mul (ha_m l i)) fun i t _ ↦ by
      rw [abs_mul]
      exact (mul_le_mul (ha_b k i t) (ha_b l i t) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
  have h2s := (integrable_finsetSum Finset.univ fun k _ ↦ h2 k).const_mul (2 * (N : ℝ))
  have h3s := integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ h3 k l
  have hExp : (fun x : Fin d → ℝ ↦
      ((∑ k : Fin N, ∏ i : Fin d, a k i (x i)) - (N : ℝ) * ∏ i : Fin d, v i (x i)) ^ 2) =
      fun x ↦ ((N : ℝ) ^ 2 * (∏ i : Fin d, (v i (x i)) ^ 2) -
        2 * (N : ℝ) * ∑ k : Fin N, ∏ i : Fin d, v i (x i) * a k i (x i)) +
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, a k i (x i) * a l i (x i) := by
    ext x; rw [sq_sum_sub_mul]
    rw [show (∏ i : Fin d, v i (x i)) ^ 2 = ∏ i : Fin d, (v i (x i)) ^ 2 from
      (Finset.prod_pow Finset.univ 2 fun i ↦ v i (x i)).symm]
    simp_rw [← Finset.prod_mul_distrib]
  change ∫ x in S, ((∑ k, ∏ i, a k i (x i)) - (N : ℝ) * ∏ i, v i (x i)) ^ 2 = _
  rw [hExp, setIntegral_sub_add h1 h2s h3s, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ h2 k,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ h3 k l]
  dsimp only [S]
  have hS1 : ∫ x in Set.pi Set.univ s, ∏ i, (v i (x i)) ^ 2 =
      ∏ i, ∫ t in s i, (v i t) ^ 2 := setIntegral_pi_prod s (fun i t ↦ (v i t) ^ 2)
  have hS2 (k : Fin N) : ∫ x in Set.pi Set.univ s, ∏ i, v i (x i) * a k i (x i) =
      ∏ i, ∫ t in s i, v i t * a k i t := setIntegral_pi_prod s (fun i t ↦ v i t * a k i t)
  have hS3 (k : Fin N) :
      ∫ x in Set.pi Set.univ s, ∑ l, ∏ i, a k i (x i) * a l i (x i) =
      ∑ l, ∏ i, ∫ t in s i, a k i t * a l i t := by
    rw [integral_finsetSum _ fun l _ ↦ h3 k l]
    exact Finset.sum_congr rfl fun l _ ↦ setIntegral_pi_prod s (fun i t ↦ a k i t * a l i t)
  rw [hS1]; simp_rw [hS2, hS3]

private lemma cast_pointCount_axisBox {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (x y : Fin d → ℝ) :
    (pointCount P (axisBox x y) : ℝ) =
      ∑ k : Fin N, ∏ i : Fin d, (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (P k i) := by
  simp_rw [cast_pointCount_eq_sum_indicator, axisBox_def, indicator_pi_eq_prod]

private lemma measurable_indicator_Ico_right (a p : ℝ) :
    Measurable (fun b : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) p) := by
  by_cases hap : a ≤ p
  · rw [show (fun b : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) p) =
      (Set.Ioi p).indicator (fun _ ↦ (1 : ℝ)) from by
        ext b; by_cases hpb : p < b <;> simp [Set.mem_Ico, Set.mem_Ioi, hap, hpb]]
    exact measurable_const.indicator measurableSet_Ioi
  · rw [show (fun b : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) p) = fun _ ↦ 0 from by
      ext b; simp [Set.mem_Ico, hap]]
    exact measurable_const

private lemma integral_extreme_inner_sq {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∫ v in Set.Ioo u 1, (v - u) ^ 2 = (1 - u) ^ 3 / 3 := by
  rw [setIntegral_Ioo_eq_interval hu.2.le,
    show (fun v : ℝ ↦ (v - u) ^ 2) = fun v ↦ 1 * v ^ 2 + (-2 * u) * v + u ^ 2 by ext; ring,
    intervalIntegral_quad]; ring

private lemma integral_extreme_inner_cross {p u : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∫ v in Set.Ioo u 1, (v - u) * (Set.Ico u v).indicator (1 : ℝ → ℝ) p =
      (Set.Icc 0 p).indicator (fun u ↦ (p - 1) * u + (1 - p ^ 2) / 2) u := by
  by_cases hup : u ≤ p
  · have hcongr : Set.EqOn (fun v ↦ (v - u) * (Set.Ico u v).indicator (1 : ℝ → ℝ) p)
        ((Set.Ioo p 1).indicator fun v ↦ v - u) (Set.Ioo u 1) := fun v hv ↦ by
      by_cases hpv : p < v <;> simp [Set.mem_Ico, Set.mem_Ioo, hup, hpv, hv.2]
    have hsub : Set.Ioo p 1 ⊆ Set.Ioo u 1 := fun _ hv ↦ ⟨lt_of_le_of_lt hup hv.1, hv.2⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub, setIntegral_Ioo_eq_interval hp.2.le,
      show (fun v : ℝ ↦ v - u) = fun v ↦ 1 * v + (-u) by ext; ring, intervalIntegral_lin,
      Set.indicator_of_mem (show u ∈ Set.Icc 0 p from ⟨hu.1, hup⟩)]; ring
  · rw [Set.indicator_of_notMem (show u ∉ Set.Icc 0 p from fun h ↦ hup h.2)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ _ ↦ by simp [Set.mem_Ico, hup]

private lemma integral_extreme_inner_pair {p q u : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∫ v in Set.Ioo u 1,
      (Set.Ico u v).indicator (1 : ℝ → ℝ) p * (Set.Ico u v).indicator (1 : ℝ → ℝ) q =
      (Set.Icc 0 (min p q)).indicator (fun _ ↦ 1 - max p q) u := by
  by_cases hum : u ≤ min p q
  · have hup := hum.trans (min_le_left p q); have huq := hum.trans (min_le_right p q)
    have hcongr : Set.EqOn
        (fun v ↦ (Set.Ico u v).indicator (1 : ℝ → ℝ) p *
          (Set.Ico u v).indicator (1 : ℝ → ℝ) q)
        ((Set.Ioo (max p q) 1).indicator fun _ ↦ (1 : ℝ)) (Set.Ioo u 1) := fun v hv ↦ by
      by_cases hmv : max p q < v
      · simp [Set.mem_Ico, Set.mem_Ioo, hup, huq, hmv, hv.2, (le_max_left p q).trans_lt hmv,
          (le_max_right p q).trans_lt hmv]
      · rw [Set.indicator_of_notMem (by simp [Set.mem_Ioo, hmv])]
        rcases not_and_or.mp (max_lt_iff.not.mp hmv) with hp' | hq' <;> simp [Set.mem_Ico, *]
    have hsub : Set.Ioo (max p q) 1 ⊆ Set.Ioo u 1 :=
      fun _ hv ↦ ⟨lt_of_le_of_lt (hup.trans (le_max_left p q)) hv.1, hv.2⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le hp.2.le hq.2.le)),
      Set.indicator_of_mem (show u ∈ Set.Icc 0 (min p q) from ⟨hu.1, hum⟩)]
  · rw [Set.indicator_of_notMem (show u ∉ Set.Icc 0 (min p q) from fun h ↦ hum h.2)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun _ _ ↦ ?_
    rcases not_and_or.mp (le_min_iff.not.mp hum) with hp' | hq' <;> simp [Set.mem_Ico, *]

/-- Warnock's exact formula for the squared unnormalized $L_2$ star discrepancy of any point
configuration in $[0, 1)^d$ (valid for all $d \in \mathbb{N}$, including $d = 0$). -/
theorem l2StarDiscrepancySq_eq_warnock {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2StarDiscrepancySq P =
      (N : ℝ) ^ 2 / (3 : ℝ) ^ d -
        (2 * (N : ℝ) / (2 : ℝ) ^ d) * ∑ k : Fin N, ∏ i : Fin d, (1 - (P k i) ^ 2) +
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, (1 - max (P k i) (P l i)) := by
  have hEq : l2StarDiscrepancySq P =
      ∫ t in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
        ((∑ k : Fin N, ∏ i : Fin d, (Set.Ico 0 (t i)).indicator (1 : ℝ → ℝ) (P k i)) -
          (N : ℝ) * ∏ i : Fin d, t i) ^ 2 := by
    rw [l2StarDiscrepancySq_def, unitCube_def]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun t ht ↦ ?_
    rw [localDiscrepancy_def, cast_pointCount_axisBox,
      volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp ht i).1]; rfl
  rw [hEq, setIntegral_pi_sq_sum_sub_mul (fun _ ↦ Set.Ico (0 : ℝ) 1) (fun _ ↦ Subset.rfl)
    (fun _ ↦ measurableSet_Ico) (fun _ t ↦ t)
    (fun k i t ↦ (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (P k i))
    (fun _ ↦ measurable_id) (fun k i ↦ measurable_indicator_Ico_right 0 (P k i))
    (fun _ t ht ↦ by rw [abs_of_nonneg ht.1]; exact ht.2.le)
    (fun k i t ↦ by by_cases h : P k i ∈ Set.Ico 0 t <;> simp [h])]
  have h1 : ∫ t in Set.Ico (0 : ℝ) 1, t ^ 2 = 1 / 3 := by
    rw [setIntegral_Ico_eq_interval zero_le_one, integral_pow]; norm_num
  have h2 (k : Fin N) : (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1,
      t * (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (P k i)) =
      (1 / (2 : ℝ) ^ d) * ∏ i : Fin d, (1 - (P k i) ^ 2) := by
    have hi (i : Fin d) : ∫ t in Set.Ico (0 : ℝ) 1,
        t * (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (P k i) = (1 - (P k i) ^ 2) / 2 := by
      have hp := mem_unitCube.mp (hP k) i
      rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
      simpa [hp.1] using integral_extreme_inner_cross hp ⟨le_rfl, zero_lt_one⟩
    rw [Finset.prod_congr rfl fun i _ ↦ hi i, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; ring
  have h3 (k l : Fin N) : (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1,
      (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (P k i) *
        (Set.Ico 0 t).indicator (1 : ℝ → ℝ) (P l i)) =
      ∏ i : Fin d, (1 - max (P k i) (P l i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp := mem_unitCube.mp (hP k) i; have hq := mem_unitCube.mp (hP l) i
    rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    simpa [le_min hp.1 hq.1] using integral_extreme_inner_pair hp hq ⟨le_rfl, zero_lt_one⟩
  simp_rw [h1, h2, h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
    one_div, inv_pow]; ring

/-- Warnock's formula for $L_2$ star discrepancy written with $1 / 2^{d - 1}$ in positive
dimension $d \ge 1$. -/
theorem l2StarDiscrepancySq_eq_warnock_of_pos {d N : ℕ}
    (hd : 1 ≤ d) {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2StarDiscrepancySq P =
      (N : ℝ) ^ 2 / (3 : ℝ) ^ d -
        (1 / (2 : ℝ) ^ (d - 1)) * (N : ℝ) * ∑ k : Fin N, ∏ i : Fin d, (1 - (P k i) ^ 2) +
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, (1 - max (P k i) (P l i)) := by
  rw [l2StarDiscrepancySq_eq_warnock hP, show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) from by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]]
  ring

/-- Warnock's exact formula for the squared unnormalized $L_2$ extreme discrepancy of any point
configuration in $[0, 1)^d$ (valid for all $d \in \mathbb{N}$, including $d = 0$). -/
theorem l2ExtremeDiscrepancySq_eq_warnock {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2ExtremeDiscrepancySq P =
      (N : ℝ) ^ 2 / (12 : ℝ) ^ d -
        (2 * (N : ℝ) / (2 : ℝ) ^ d) * ∑ k : Fin N, ∏ i : Fin d, P k i * (1 - P k i) +
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i) := by
  let f1 (x : Fin d → ℝ) : ℝ := ∏ i : Fin d, (1 - x i) ^ 3 / 3
  let f2 (k : Fin N) (x : Fin d → ℝ) : ℝ :=
    ∏ i : Fin d, (Set.Icc 0 (P k i)).indicator (fun u ↦ (P k i - 1) * u + (1 - (P k i) ^ 2) / 2)
      (x i)
  let f3 (k l : Fin N) (x : Fin d → ℝ) : ℝ :=
    ∏ i : Fin d, (Set.Icc 0 (min (P k i) (P l i))).indicator
      (fun _ ↦ 1 - max (P k i) (P l i)) (x i)
  have hinner : Set.EqOn
      (fun x ↦ ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (localDiscrepancy P (axisBox x y)) ^ 2)
      (fun x ↦ ((N : ℝ) ^ 2 * f1 x - 2 * (N : ℝ) * ∑ k : Fin N, f2 k x) +
        ∑ k : Fin N, ∑ l : Fin N, f3 k l x) (unitCube d) := by
    intro x hx; dsimp only
    have hEq_y : ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (localDiscrepancy P (axisBox x y)) ^ 2 =
        ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
          ((∑ k : Fin N,
              ∏ i : Fin d, (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (P k i)) -
            (N : ℝ) * ∏ i : Fin d, (y i - x i)) ^ 2 := by
      refine setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y hy ↦ ?_
      rw [localDiscrepancy_def, cast_pointCount_axisBox,
        volume_real_axisBox fun i ↦ (hy i (Set.mem_univ i)).1.le]
    rw [hEq_y, setIntegral_pi_sq_sum_sub_mul (fun i ↦ Set.Ioo (x i) 1)
      (fun i _ hv ↦ ⟨(mem_unitCube.mp hx i).1.trans hv.1.le, hv.2⟩)
      (fun _ ↦ measurableSet_Ioo) (fun i v ↦ v - x i)
      (fun k i v ↦ (Set.Ico (x i) v).indicator (1 : ℝ → ℝ) (P k i))
      (fun _ ↦ measurable_id.sub measurable_const)
      (fun k i ↦ measurable_indicator_Ico_right (x i) (P k i))
      (fun i v hv ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
        linarith [(mem_unitCube.mp hx i).1, hv.2])
      (fun k i v ↦ by by_cases h : P k i ∈ Set.Ico (x i) v <;> simp [h])]
    dsimp only [f1, f2, f3]
    have h1x : ∏ i : Fin d, ∫ t in Set.Ioo (x i) 1, (t - x i) ^ 2 =
        ∏ i : Fin d, (1 - x i) ^ 3 / 3 :=
      Finset.prod_congr rfl fun i _ ↦ integral_extreme_inner_sq (mem_unitCube.mp hx i)
    have h2x : ∑ k : Fin N, ∏ i : Fin d, ∫ t in Set.Ioo (x i) 1,
        (t - x i) * (Set.Ico (x i) t).indicator (1 : ℝ → ℝ) (P k i) =
        ∑ k : Fin N, ∏ i : Fin d,
          (Set.Icc 0 (P k i)).indicator (fun u ↦ (P k i - 1) * u + (1 - (P k i) ^ 2) / 2)
            (x i) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦
        integral_extreme_inner_cross (mem_unitCube.mp (hP k) i) (mem_unitCube.mp hx i)
    have h3x : ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, ∫ t in Set.Ioo (x i) 1,
        (Set.Ico (x i) t).indicator (1 : ℝ → ℝ) (P k i) *
          (Set.Ico (x i) t).indicator (1 : ℝ → ℝ) (P l i) =
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d,
          (Set.Icc 0 (min (P k i) (P l i))).indicator
            (fun _ ↦ 1 - max (P k i) (P l i)) (x i) :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl
        fun i _ ↦ integral_extreme_inner_pair (mem_unitCube.mp (hP k) i)
          (mem_unitCube.mp (hP l) i) (mem_unitCube.mp hx i)
    rw [h1x, h2x, h3x]
  have hf1 : IntegrableOn (fun x ↦ (N : ℝ) ^ 2 * f1 x) (unitCube d) volume :=
    (integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
      (h := fun _ u ↦ (1 - u) ^ 3 / 3) (fun _ ↦ by fun_prop) fun _ u hu ↦ by
        have h0 : 0 ≤ 1 - u := by linarith [hu.2]
        have h1 : 1 - u ≤ 1 := by linarith [hu.1]
        rw [abs_of_nonneg (by positivity)]; linarith [pow_le_one₀ h0 h1 (n := 3)]).const_mul _
  have hf2 (k : Fin N) : IntegrableOn (f2 k) (unitCube d) volume :=
    integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
      (fun _ ↦ ((measurable_const.mul measurable_id).add measurable_const).indicator
        measurableSet_Icc) fun i u hu ↦ by
      have hp := mem_unitCube.mp (hP k) i
      by_cases h : u ∈ Set.Icc (0 : ℝ) (P k i)
      · rw [Set.indicator_of_mem h, abs_le]; constructor <;> nlinarith [hu.1, hu.2, hp.1, hp.2, h.2]
      · simp [h]
  have hf3 (k l : Fin N) : IntegrableOn (f3 k l) (unitCube d) volume :=
    integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
      (fun _ ↦ measurable_const.indicator measurableSet_Icc) fun i u _ ↦ by
      have hp := mem_unitCube.mp (hP k) i; have hq := mem_unitCube.mp (hP l) i
      by_cases h : u ∈ Set.Icc (0 : ℝ) (min (P k i) (P l i))
      · rw [Set.indicator_of_mem h, abs_of_nonneg (sub_nonneg.mpr (max_le hp.2.le hq.2.le))]
        linarith [hp.1, le_max_left (P k i) (P l i)]
      · simp [h]
  have hf2s := (integrable_finsetSum Finset.univ fun k _ ↦ hf2 k).const_mul (2 * (N : ℝ))
  have hf3s := integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hf3 k l
  rw [l2ExtremeDiscrepancySq_def, setIntegral_congr_fun (measurableSet_unitCube d) hinner,
    setIntegral_sub_add hf1 hf2s hf3s, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ hf2 k,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hf3 k l]
  have hI1 : ∫ x in unitCube d, f1 x = 1 / (12 : ℝ) ^ d := by
    rw [setIntegral_unitCube_prod (fun _ u ↦ (1 - u) ^ 3 / 3)]
    have h1 : ∫ u in Set.Ico (0 : ℝ) 1, (1 - u) ^ 3 / 3 = 1 / 12 := by
      rw [setIntegral_Ico_eq_interval zero_le_one,
        show (fun u : ℝ ↦ (1 - u) ^ 3 / 3) = fun u ↦ (1 / 3 : ℝ) * (1 - u) ^ 3 by ext; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 3) 1, integral_pow]; norm_num
    simp [h1]
  have hI2 (k : Fin N) : ∫ x in unitCube d, f2 k x =
      (1 / (2 : ℝ) ^ d) * ∏ i : Fin d, P k i * (1 - P k i) := by
    rw [setIntegral_unitCube_prod (fun i u ↦
      (Set.Icc 0 (P k i)).indicator (fun u ↦ (P k i - 1) * u + (1 - (P k i) ^ 2) / 2) u)]
    have hprod : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∫ u in Set.Ico (0 : ℝ) 1,
        (Set.Icc 0 (P k i)).indicator (fun u ↦ (P k i - 1) * u + (1 - (P k i) ^ 2) / 2) u =
        P k i * (1 - P k i) / 2 := fun i _ ↦ by
      have hp := mem_unitCube.mp (hP k) i
      have hsub : Set.Icc (0 : ℝ) (P k i) ⊆ Set.Ico 0 1 := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hp.2⟩
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
        setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hp.1,
        intervalIntegral_lin]; ring
    rw [Finset.prod_congr rfl hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; ring
  have hI3 (k l : Fin N) : ∫ x in unitCube d, f3 k l x =
      ∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i) := by
    rw [setIntegral_unitCube_prod (fun i u ↦
      (Set.Icc 0 (min (P k i) (P l i))).indicator (fun _ ↦ 1 - max (P k i) (P l i)) u)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp := mem_unitCube.mp (hP k) i; have hq := mem_unitCube.mp (hP l) i
    have hsub : Set.Icc (0 : ℝ) (min (P k i) (P l i)) ⊆ Set.Ico 0 1 :=
      fun _ hu ↦ ⟨hu.1, hu.2.trans_lt ((min_le_left _ _).trans_lt hp.2)⟩
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (le_min hp.1 hq.1), mul_sub, mul_one]
    rcases le_total (P k i) (P l i) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [hI1]
  simp_rw [hI2, integral_finsetSum _ fun l _ ↦ hf3 _ l, hI3, ← Finset.mul_sum]; ring

/-- Warnock's formula for $L_2$ extreme discrepancy written with $1 / 2^{d - 1}$ in positive
dimension $d \ge 1$. -/
theorem l2ExtremeDiscrepancySq_eq_warnock_of_pos {d N : ℕ}
    (hd : 1 ≤ d) {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2ExtremeDiscrepancySq P =
      (N : ℝ) ^ 2 / (12 : ℝ) ^ d -
        (1 / (2 : ℝ) ^ (d - 1)) * (N : ℝ) * ∑ k : Fin N, ∏ i : Fin d, P k i * (1 - P k i) +
        ∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i) := by
  rw [l2ExtremeDiscrepancySq_eq_warnock hP, show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) from by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]]
  ring

/-! ### 4. Lev's Geometric-Shift Identity and Periodic $L_2$ Warnock Formula -/

private lemma fract_sub_one_eq {x : ℝ} (h1 : 1 ≤ x) (h2 : x < 2) : Int.fract x = x - 1 := by
  conv_lhs => rw [show x = (x - 1) + 1 by ring]
  rw [Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private lemma fract_add_one_eq {x : ℝ} (h1 : -1 ≤ x) (h2 : x < 0) : Int.fract x = x + 1 := by
  rw [← Int.fract_add_one x, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private lemma measurePreserving_Ico_fract_add {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (t + c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hf : Measurable (fun t : ℝ ↦ Int.fract (t + c)) :=
    measurable_fract.comp (measurable_id.add measurable_const)
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
  have hA : ((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (0 : ℝ) (1 - c) =
      (· + c) ⁻¹' (s ∩ Set.Ico c 1) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨hts, h1, h2⟩ ↦
        ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith [hc.1], by linarith⟩] at hts,
          by linarith, by linarith⟩,
      fun ⟨hts, h1, h2⟩ ↦
        ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith [hc.1], by linarith⟩],
          by linarith [hc.1], by linarith⟩⟩
  have hB : ((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (1 - c) 1 =
      (· + (c - 1)) ⁻¹' (s ∩ Set.Ico 0 c) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor <;> rintro ⟨hts, h1, h2⟩
    · rw [fract_sub_one_eq (by linarith) (by linarith [hc.2])] at hts
      exact ⟨by convert hts using 1; ring, by linarith, by linarith [hc.2]⟩
    · rw [fract_sub_one_eq (by linarith) (by linarith [hc.2])]
      exact ⟨by convert hts using 1; ring, by linarith, by linarith [hc.2]⟩
  have hdisj1 : Disjoint (((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (0 : ℝ) (1 - c))
      (((fun t : ℝ ↦ Int.fract (t + c)) ⁻¹' s) ∩ Set.Ico (1 - c) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2.2 h2.2.1
  have hdisj2 : Disjoint (s ∩ Set.Ico 0 c) (s ∩ Set.Ico c 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2.2 h2.2.1
  conv_lhs => rw [← Set.Ico_union_Ico_eq_Ico (sub_nonneg.mpr hc.2.le) (by linarith [hc.1])]
  rw [Set.inter_union_distrib_left, measure_union hdisj1 ((hf hs).inter measurableSet_Ico), hA, hB,
    measure_preimage_add_right, measure_preimage_add_right, add_comm,
    ← measure_union hdisj2 (hs.inter measurableSet_Ico), ← Set.inter_union_distrib_left,
    Set.Ico_union_Ico_eq_Ico hc.1 hc.2.le]

private lemma measurePreserving_Ico_fract_sub {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (t - c))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  rcases eq_or_lt_of_le hc.1 with rfl | hc0
  · simpa using measurePreserving_Ico_fract_add (c := 0) ⟨le_rfl, zero_lt_one⟩
  · have hEq : (fun t : ℝ ↦ Int.fract (t - c)) = fun t ↦ Int.fract (t + (1 - c)) := by
      ext t; rw [show t + (1 - c) = (t - c) + 1 by ring, Int.fract_add_one]
    rw [hEq]; exact measurePreserving_Ico_fract_add ⟨by linarith [hc.2], by linarith⟩

private lemma measurePreserving_Ico_fract_neg :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (-t))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hf : Measurable (fun t : ℝ ↦ Int.fract (-t)) := measurable_fract.comp measurable_neg
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
    Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
  have hEq : ((fun t : ℝ ↦ Int.fract (-t)) ⁻¹' s) ∩ Set.Ioo (0 : ℝ) 1 =
      ((-1 : ℝ) * ·) ⁻¹' ((· + (1 : ℝ)) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1)) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨hts, h1, h2⟩
    · rw [fract_add_one_eq (by linarith) (by linarith)] at hts
      exact ⟨by convert hts using 1; ring, by linarith, by linarith⟩
    · rw [fract_add_one_eq (by linarith) (by linarith)]
      exact ⟨by convert hts using 1; ring, by linarith, by linarith⟩
  rw [hEq, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0), measure_preimage_add_right]
  norm_num

private lemma mem_Ico_fract_add_iff_periodicIco {p δ t : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Int.fract (p + δ) ∈ Set.Ico 0 t ↔
      p ∈ periodicIco (Int.fract (-δ)) (Int.fract (t - δ)) := by
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simp [periodicIco_def, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩,
      Int.fract_eq_self.mpr hp, ht.1]
  · have hu : Int.fract (-δ) = 1 - δ := by
      rw [fract_add_one_eq (by linarith [hδ.2]) (by linarith)]; ring
    by_cases hδt : δ ≤ t
    · have hv : Int.fract (t - δ) = t - δ :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [ht.2]⟩
      rw [hu, hv, periodicIco_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.2])]
      by_cases hpδ : p + δ < 1
      · rw [Int.fract_eq_self.mpr ⟨by linarith [hp.1], hpδ⟩]
        simp only [Set.mem_Ico, Set.mem_union]
        exact ⟨fun h ↦ Or.inr ⟨hp.1, by linarith [h.2]⟩, fun h ↦ h.elim (fun h ↦ by linarith [h.1])
          (fun h ↦ ⟨by linarith [hp.1, hδ0], by linarith [h.2]⟩)⟩
      · rw [fract_sub_one_eq (by linarith) (by linarith [hp.2, hδ.2])]
        simp only [Set.mem_Ico, Set.mem_union]
        exact ⟨fun _ ↦ Or.inl ⟨by linarith, hp.2⟩, fun _ ↦ ⟨by linarith, by linarith [hp.2]⟩⟩
    · have hv : Int.fract (t - δ) = 1 + t - δ := by
        rw [fract_add_one_eq (by linarith [ht.1, hδ.2]) (by linarith)]; ring
      rw [hu, hv, periodicIco_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.1]) h)]
      by_cases hpδ : p + δ < 1
      · rw [Int.fract_eq_self.mpr ⟨by linarith [hp.1], hpδ⟩]; simp only [Set.mem_Ico]
        exact ⟨fun h ↦ by linarith [h.2, hp.1], fun h ↦ by linarith [h.1]⟩
      · rw [fract_sub_one_eq (by linarith) (by linarith [hp.2, hδ.2])]; simp only [Set.mem_Ico]
        exact ⟨fun h ↦ ⟨by linarith, by linarith [h.2]⟩, fun h ↦ ⟨by linarith, by linarith [h.2]⟩⟩

private lemma volume_real_periodicIco_fract {δ t : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    volume.real (periodicIco (Int.fract (-δ)) (Int.fract (t - δ))) = t := by
  rw [volume_real_periodicIco ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simp [Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩, ht.1]
  · have hu : Int.fract (-δ) = 1 - δ := by
      rw [fract_add_one_eq (by linarith [hδ.2]) (by linarith)]; ring
    by_cases hδt : δ ≤ t
    · rw [hu, Int.fract_eq_self.mpr ⟨by linarith, by linarith [ht.2]⟩,
        ite_eq_right_iff.mpr (fun h ↦ by linarith [ht.2])]; ring
    · rw [hu, fract_add_one_eq (by linarith [ht.1, hδ.2]) (by linarith),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.1]) h)]; ring

/-- Lev's geometric-shift identity: for every point configuration $\mathcal{P}$ in $[0, 1)^d$, the
squared periodic $L_2$ discrepancy equals the average over $\delta \in [0, 1)^d$ of the squared
$L_2$ star discrepancy of the shifted configuration $\mathcal{P} + \delta \pmod 1$. -/
theorem l2PeriodicDiscrepancySq_eq_integral_geomShift {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2PeriodicDiscrepancySq P = ∫ δ in unitCube d, l2StarDiscrepancySq (geomShift P δ) := by
  have hμ_eq : volume.restrict (unitCube d) =
      Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
  have hcube_Ioo : volume.restrict (unitCube d) =
      volume.restrict (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)) := by
    rw [hμ_eq, volume_pi, Measure.restrict_pi_pi]
    exact congrArg Measure.pi <| funext fun _ ↦
      Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := (0 : ℝ)) (b := 1)).symm
  let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun δ i ↦ Int.fract (-δ i)
  have hψ_mp :
      MeasurePreserving ψ (volume.restrict (unitCube d)) (volume.restrict (unitCube d)) := by
    rw [hμ_eq]; exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_Ico_fract_neg
  have hshift (δ : Fin d → ℝ) (hδ : δ ∈ unitCube d) :
      l2StarDiscrepancySq (geomShift P δ) =
        ∫ y in unitCube d, (localDiscrepancy P (periodicBox (ψ δ) y)) ^ 2 := by
    let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun t i ↦ Int.fract (t i - δ i)
    have hφ_mp :
        MeasurePreserving φ (volume.restrict (unitCube d)) (volume.restrict (unitCube d)) := by
      rw [hμ_eq]; exact measurePreserving_pi _ _ fun i ↦
        measurePreserving_Ico_fract_sub (mem_unitCube.mp hδ i)
    have hcongr : Set.EqOn (fun t ↦ (localDiscrepancy (geomShift P δ) (axisBox 0 t)) ^ 2)
        (fun t ↦ (localDiscrepancy P (periodicBox (ψ δ) (φ t))) ^ 2)
        (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)) := fun t ht ↦ by
      dsimp only; congr 1
      rw [localDiscrepancy_def, localDiscrepancy_def, cast_pointCount_eq_sum_indicator,
        cast_pointCount_eq_sum_indicator,
        volume_real_axisBox_zero fun i ↦ (ht i (Set.mem_univ i)).1.le]
      have hcnt :
          ∑ k : Fin N, (axisBox 0 t).indicator (1 : (Fin d → ℝ) → ℝ) (geomShift P δ k) =
          ∑ k : Fin N,
            (periodicBox (ψ δ) (φ t)).indicator (1 : (Fin d → ℝ) → ℝ) (P k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hiff : geomShift P δ k ∈ axisBox 0 t ↔ P k ∈ periodicBox (ψ δ) (φ t) := by
          simp only [mem_axisBox, mem_periodicBox, geomShift_apply, Pi.zero_apply]
          exact forall_congr' fun i ↦ mem_Ico_fract_add_iff_periodicIco
            (mem_unitCube.mp (hP k) i) (mem_unitCube.mp hδ i) (ht i (Set.mem_univ i))
        by_cases hk : P k ∈ periodicBox (ψ δ) (φ t) <;>
          [simp [hiff.mpr hk, hk]; simp [hiff.not.mpr hk, hk]]
      have hvol : volume.real (periodicBox (ψ δ) (φ t)) = ∏ i : Fin d, t i := by
        rw [measureReal_def, periodicBox, volume_pi_pi, ENNReal.toReal_prod]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [← measureReal_def]; exact volume_real_periodicIco_fract
            (mem_unitCube.mp hδ i) (ht i (Set.mem_univ i))
      rw [hcnt, hvol]
    have hae_m : AEStronglyMeasurable
        (fun y : Fin d → ℝ ↦ (localDiscrepancy P (periodicBox (ψ δ) y)) ^ 2)
        (volume.restrict (unitCube d)) := by
      refine ((measurable_periodicSqProxy P).comp
        (show Measurable fun y : Fin d → ℝ ↦ (ψ δ, y) from
          measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with y hy
      exact periodicSqProxy_eq P
        (mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) hy
    rw [l2StarDiscrepancySq_def, hcube_Ioo,
      setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hcongr,
      ← hcube_Ioo]
    exact integral_comp_measurePreserving hφ_mp hae_m
  rw [setIntegral_congr_fun (measurableSet_unitCube d) hshift, l2PeriodicDiscrepancySq_def]
  exact (integral_comp_measurePreserving hψ_mp
    (integrable_prod_periodic_sq P).aestronglyMeasurable.integral_prod_right').symm

private lemma integral_Ico_one_sub_fract_sq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∫ δ in Set.Ico (0 : ℝ) 1, (1 - (Int.fract (x + δ)) ^ 2) = 2 / 3 := by
  have hEq := integral_comp_measurePreserving (measurePreserving_Ico_fract_add hx)
    (f := fun t : ℝ ↦ 1 - t ^ 2)
    (measurable_const.sub (measurable_id.pow_const 2)).aestronglyMeasurable
  have hEq' : ∫ δ in Set.Ico (0 : ℝ) 1, (1 - Int.fract (x + δ) ^ 2) =
      ∫ t in Set.Ico (0 : ℝ) 1, (1 - t ^ 2) := by simpa [add_comm] using hEq
  rw [hEq', setIntegral_Ico_eq_interval zero_le_one,
    show (fun t : ℝ ↦ 1 - t ^ 2) = fun t ↦ (-1) * t ^ 2 + 0 * t + 1 by ext; ring,
    intervalIntegral_quad]; norm_num

private lemma integral_Ico_one_sub_max_fract_of_le {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hb : b ∈ Set.Ico (0 : ℝ) 1) (hab : a ≤ b) :
    ∫ δ in Set.Ico (0 : ℝ) 1, (1 - max (Int.fract (a + δ)) (Int.fract (b + δ))) =
      1 / 2 - (b - a) + (b - a) ^ 2 := by
  set h : ℝ := b - a
  have hh0 : 0 ≤ h := sub_nonneg.mpr hab; have hh1 : h < 1 := by linarith [ha.1, hb.2]
  have hcomp : (fun δ : ℝ ↦ 1 - max (Int.fract (a + δ)) (Int.fract (b + δ))) =
      fun δ ↦ (fun u : ℝ ↦ 1 - max u (Int.fract (u + h))) (Int.fract (δ + a)) := by
    ext δ; have hfr : Int.fract (b + δ) = Int.fract (Int.fract (δ + a) + h) := by
      rw [show b + δ = (Int.fract (δ + a) + h) + (⌊δ + a⌋ : ℤ) by
          simp only [Int.fract, h]; ring, Int.fract_add_intCast]
    rw [add_comm a δ, hfr]
  have hm : Measurable (fun u : ℝ ↦ 1 - max u (Int.fract (u + h))) :=
    measurable_const.sub
      (measurable_id.max (measurable_fract.comp (measurable_id.add measurable_const)))
  rw [hcomp, integral_comp_measurePreserving (measurePreserving_Ico_fract_add ha)
    hm.aestronglyMeasurable]
  have hI {u₀ u₁ : ℝ} (hu₀ : 0 ≤ u₀) (hu₁ : u₁ ≤ 1) :
      IntegrableOn (fun u : ℝ ↦ 1 - max u (Int.fract (u + h))) (Set.Ico u₀ u₁) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg
      (sub_nonneg.mpr (max_le (hu.2.le.trans hu₁) (Int.fract_lt_one _).le))]
    linarith [le_max_left u (Int.fract (u + h)), hu₀.trans hu.1]
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 - h)) (Set.Ico (1 - h) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2 h2.1
  rw [← Set.Ico_union_Ico_eq_Ico (sub_nonneg.mpr hh1.le) (by linarith),
    setIntegral_union hdisj measurableSet_Ico (hI le_rfl (by linarith)) (hI (by linarith) le_rfl)]
  have hpart1 : ∫ u in Set.Ico (0 : ℝ) (1 - h), (1 - max u (Int.fract (u + h))) =
      (1 - h) ^ 2 / 2 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ 1 - max u (Int.fract (u + h)))
        (fun u ↦ (-1) * u + (1 - h)) (Set.Ico (0 : ℝ) (1 - h)) := fun u hu ↦ by
      dsimp only; rw [Int.fract_eq_self.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        max_eq_right (by linarith : u ≤ u + h)]; ring
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      setIntegral_Ico_eq_interval (sub_nonneg.mpr hh1.le), intervalIntegral_lin]; ring
  have hpart2 : ∫ u in Set.Ico (1 - h) 1, (1 - max u (Int.fract (u + h))) = h ^ 2 / 2 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ 1 - max u (Int.fract (u + h)))
        (fun u ↦ (-1) * u + 1) (Set.Ico (1 - h) 1) := fun u hu ↦ by
      dsimp only; rw [fract_sub_one_eq (by linarith [hu.1]) (by linarith [hu.2]),
        max_eq_left (by linarith : u + h - 1 ≤ u)]; ring
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      setIntegral_Ico_eq_interval (by linarith : 1 - h ≤ 1), intervalIntegral_lin]; ring
  rw [hpart1, hpart2]; ring

private lemma integral_Ico_one_sub_max_fract {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∫ δ in Set.Ico (0 : ℝ) 1, (1 - max (Int.fract (x + δ)) (Int.fract (y + δ))) =
      1 / 2 - |x - y| + (x - y) ^ 2 := by
  rcases le_total x y with hxy | hyx
  · rw [integral_Ico_one_sub_max_fract_of_le hx hy hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · simp_rw [max_comm (Int.fract (x + _))]
    rw [integral_Ico_one_sub_max_fract_of_le hy hx hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]

private lemma integrableOn_fract_warnock_terms {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    (∀ k : Fin N, IntegrableOn (fun δ : Fin d → ℝ ↦
      ∏ i : Fin d, (1 - (Int.fract (P k i + δ i)) ^ 2)) (unitCube d) volume) ∧
    (∀ k l : Fin N, IntegrableOn (fun δ : Fin d → ℝ ↦
      ∏ i : Fin d, (1 - max (Int.fract (P k i + δ i)) (Int.fract (P l i + δ i))))
      (unitCube d) volume) := by
  refine ⟨fun k ↦ integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
    (h := fun i u ↦ 1 - (Int.fract (P k i + u)) ^ 2)
    (fun i ↦ measurable_const.sub
      ((measurable_fract.comp (measurable_const.add measurable_id)).pow_const 2))
    fun i u _ ↦ by
      have hf0 := Int.fract_nonneg (P k i + u); have hf1 := Int.fract_lt_one (P k i + u)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith,
    fun k l ↦ integrableOn_pi_prod (fun _ ↦ Subset.rfl) (fun _ ↦ measurableSet_Ico)
      (h := fun i u ↦ 1 - max (Int.fract (P k i + u)) (Int.fract (P l i + u)))
      (fun i ↦ measurable_const.sub
        ((measurable_fract.comp (measurable_const.add measurable_id)).max
          (measurable_fract.comp (measurable_const.add measurable_id))))
      fun i u _ ↦ by
        have hf0 := Int.fract_nonneg (P k i + u); have hf1 := Int.fract_lt_one (P k i + u)
        have hf2 := Int.fract_lt_one (P l i + u)
        rw [abs_of_nonneg (sub_nonneg.mpr (max_le hf1.le hf2.le))]
        linarith [le_max_left (Int.fract (P k i + u)) (Int.fract (P l i + u))]⟩

private lemma l2StarDiscrepancySq_geomShift_integrable {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    IntegrableOn (fun δ : Fin d → ℝ ↦ l2StarDiscrepancySq (geomShift P δ))
      (unitCube d) volume := by
  have hvol_u : volume (unitCube d) ≠ ⊤ := by rw [volume_unitCube]; simp
  obtain ⟨hg2, hg3⟩ := integrableOn_fract_warnock_terms P
  rw [show (fun δ : Fin d → ℝ ↦ l2StarDiscrepancySq (geomShift P δ)) = fun δ ↦
      ((N : ℝ) ^ 2 / (3 : ℝ) ^ d - (2 * (N : ℝ) / (2 : ℝ) ^ d) *
        ∑ k : Fin N, ∏ i : Fin d, (1 - (Int.fract (P k i + δ i)) ^ 2)) +
        ∑ k : Fin N, ∑ l : Fin N,
          ∏ i : Fin d, (1 - max (Int.fract (P k i + δ i)) (Int.fract (P l i + δ i))) from
    funext fun δ ↦ l2StarDiscrepancySq_eq_warnock (geomShift_mem_unitCube P δ)]
  exact ((integrableOn_const (hs := hvol_u)).sub
    ((integrable_finsetSum Finset.univ fun k _ ↦ hg2 k).const_mul _)).add
    (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hg3 k l)

/-- Warnock's exact formula for the squared unnormalized $L_2$ periodic discrepancy of any point
configuration in $[0, 1)^d$ (valid for all $d \in \mathbb{N}$, including $d = 0$). -/
theorem l2PeriodicDiscrepancySq_eq_warnock {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    l2PeriodicDiscrepancySq P =
      -((N : ℝ) ^ 2 / (3 : ℝ) ^ d) +
        ∑ k : Fin N, ∑ l : Fin N,
          ∏ i : Fin d, (1 / 2 - |P k i - P l i| + (P k i - P l i) ^ 2) := by
  rw [l2PeriodicDiscrepancySq_eq_integral_geomShift hP]
  simp_rw [l2StarDiscrepancySq_eq_warnock (geomShift_mem_unitCube P _), geomShift_apply]
  have hvol_u : volume (unitCube d) ≠ ⊤ := by rw [volume_unitCube]; simp
  obtain ⟨hg2, hg3⟩ := integrableOn_fract_warnock_terms P
  have hg1 : IntegrableOn (fun _ : Fin d → ℝ ↦ (N : ℝ) ^ 2 / (3 : ℝ) ^ d) (unitCube d) volume :=
    integrableOn_const (hs := hvol_u)
  have hg2s := (integrable_finsetSum Finset.univ fun k _ ↦ hg2 k).const_mul
    (2 * (N : ℝ) / (2 : ℝ) ^ d)
  have hg3s := integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hg3 k l
  rw [setIntegral_sub_add hg1 hg2s hg3s, setIntegral_const, smul_eq_mul, volume_real_unitCube,
    one_mul, integral_const_mul, integral_finsetSum _ fun k _ ↦ hg2 k,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hg3 k l]
  have hI2 (k : Fin N) : ∫ δ in unitCube d,
      ∏ i : Fin d, (1 - (Int.fract (P k i + δ i)) ^ 2) = (2 / 3 : ℝ) ^ d := by
    rw [setIntegral_unitCube_prod (fun i t ↦ 1 - (Int.fract (P k i + t)) ^ 2)]
    simp_rw [fun i ↦ integral_Ico_one_sub_fract_sq (mem_unitCube.mp (hP k) i)]; simp [div_pow]
  have hI3 (k l : Fin N) : ∫ δ in unitCube d,
      ∏ i : Fin d, (1 - max (Int.fract (P k i + δ i)) (Int.fract (P l i + δ i))) =
      ∏ i : Fin d, (1 / 2 - |P k i - P l i| + (P k i - P l i) ^ 2) := by
    rw [setIntegral_unitCube_prod (fun i t ↦
      1 - max (Int.fract (P k i + t)) (Int.fract (P l i + t)))]
    exact Finset.prod_congr rfl fun i _ ↦
      integral_Ico_one_sub_max_fract (mem_unitCube.mp (hP k) i) (mem_unitCube.mp (hP l) i)
  simp_rw [hI2, integral_finsetSum _ fun l _ ↦ hg3 _ l, hI3, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, div_pow]
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h2ne]; ring

/-- For every point configuration $\mathcal{P}$ in $[0, 1)^d$, there exists a shift
$\delta \in [0, 1)^d$ whose $L_2$ star discrepancy does not exceed the periodic $L_2$ discrepancy
of $\mathcal{P}$. -/
theorem exists_geomShift_l2StarDiscrepancy_le_periodic {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    ∃ δ ∈ unitCube d, l2StarDiscrepancy (geomShift P δ) ≤ l2PeriodicDiscrepancy P := by
  by_contra h; push Not at h
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  let g (δ : Fin d → ℝ) : ℝ := l2StarDiscrepancySq (geomShift P δ) - l2PeriodicDiscrepancySq P
  have hg_pos : ∀ δ ∈ unitCube d, 0 < g δ := fun δ hδ ↦ by
    have hlt := h δ hδ
    rw [l2PeriodicDiscrepancy_def, l2StarDiscrepancy_def,
      Real.sqrt_lt_sqrt_iff (l2PeriodicDiscrepancySq_nonneg P)] at hlt
    exact sub_pos.mpr hlt
  have h1_int : Integrable (fun δ : Fin d → ℝ ↦ l2StarDiscrepancySq (geomShift P δ)) μ :=
    l2StarDiscrepancySq_geomShift_integrable P
  have hc_int : Integrable (fun _ : Fin d → ℝ ↦ l2PeriodicDiscrepancySq P) μ :=
    integrableOn_const (hs := by rw [volume_unitCube]; simp)
  have hg_int_zero : ∫ δ, g δ ∂μ = 0 := by
    rw [integral_sub h1_int hc_int, ← l2PeriodicDiscrepancySq_eq_integral_geomShift hP,
      setIntegral_const, smul_eq_mul, volume_real_unitCube, one_mul, sub_self]
  have hg_ae_zero : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem (measurableSet_unitCube d)).mono fun δ hδ ↦ (hg_pos δ hδ).le)
    (h1_int.sub hc_int)).mp hg_int_zero
  have hfalse : ∀ᵐ δ ∂μ, False := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d), hg_ae_zero] with δ hδ h0
    exact (hg_pos δ hδ).ne' h0
  rw [ae_iff] at hfalse
  have hzero : μ Set.univ = 0 := by simpa using hfalse
  rw [Measure.restrict_apply_univ, volume_unitCube] at hzero; exact one_ne_zero hzero

/-! ### 5. $L_\infty$ Discrepancy Equivalence and Nontrivial Witnesses -/

private lemma bddAbove_star_image {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    BddAbove ((fun t ↦ |localDiscrepancy P (axisBox 0 t)|) '' Set.Icc (0 : Fin d → ℝ) 1) := by
  refine ⟨(N : ℝ), ?_⟩; rintro _ ⟨t, ht, rfl⟩
  exact abs_localDiscrepancy_le P (by
    rw [volume_real_axisBox_zero fun i ↦ ht.1 i]
    exact Finset.prod_le_one₀ (fun i _ ↦ ht.1 i) (fun i _ ↦ ht.2 i))

private lemma bddAbove_extreme_set {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    BddAbove {r : ℝ | ∃ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (∀ i, x i ≤ y i) ∧ r = |localDiscrepancy P (axisBox x y)|} := by
  refine ⟨(N : ℝ), ?_⟩; rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  refine abs_localDiscrepancy_le P ?_
  rw [volume_real_axisBox hxy]
  exact Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hxy i)) fun i _ ↦ by
    have h0 : 0 ≤ x i := hx.1 i; have h1 : y i ≤ 1 := hy.2 i; linarith

/-- Pointwise bound on `|localDiscrepancy P (axisBox 0 t)|` by `linfStarDiscrepancy P`. -/
theorem abs_localDiscrepancy_le_linfStarDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {t : Fin d → ℝ} (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |localDiscrepancy P (axisBox 0 t)| ≤ linfStarDiscrepancy P :=
  le_csSup (bddAbove_star_image P) ⟨t, ht, rfl⟩

/-- Pointwise bound on `|localDiscrepancy P (axisBox x y)|` by `linfExtremeDiscrepancy P`. -/
theorem abs_localDiscrepancy_le_linfExtremeDiscrepancy {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hy : y ∈ Set.Icc (0 : Fin d → ℝ) 1) (hxy : ∀ i, x i ≤ y i) :
    |localDiscrepancy P (axisBox x y)| ≤ linfExtremeDiscrepancy P :=
  le_csSup (bddAbove_extreme_set P) ⟨x, hx, y, hy, hxy, rfl⟩

/-- Nonnegativity of `linfStarDiscrepancy`. -/
theorem linfStarDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ linfStarDiscrepancy P :=
  (abs_nonneg _).trans (abs_localDiscrepancy_le_linfStarDiscrepancy P ⟨le_rfl, fun _ ↦ zero_le_one⟩)

/-- Nonnegativity of `linfExtremeDiscrepancy`. -/
theorem linfExtremeDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ linfExtremeDiscrepancy P :=
  (abs_nonneg _).trans (abs_localDiscrepancy_le_linfExtremeDiscrepancy P
    ⟨le_rfl, fun _ ↦ zero_le_one⟩ ⟨le_rfl, fun _ ↦ zero_le_one⟩ fun _ ↦ le_rfl)

/-- The $L_\infty$ star discrepancy is bounded above by the $L_\infty$ extreme discrepancy:
$D_N^*(\mathcal{P}) \le D_N(\mathcal{P})$. -/
theorem linfStarDiscrepancy_le_extreme {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfStarDiscrepancy P ≤ linfExtremeDiscrepancy P := by
  rw [linfStarDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_localDiscrepancy_le_linfExtremeDiscrepancy P ⟨le_rfl, fun _ ↦ zero_le_one⟩ ht
    fun i ↦ ht.1 i

private lemma prod_sub_eq_sum_powerset {d : ℕ} (a b : Fin d → ℝ) :
    ∏ i : Fin d, (b i - a i) =
      ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
        ∏ i : Fin d, if i ∈ s then b i else a i := by
  rw [show ∏ i : Fin d, (b i - a i) =
        ∏ i ∈ (Finset.univ : Finset (Fin d)), (b i + (-a i)) from
      Finset.prod_congr rfl fun _ _ ↦ sub_eq_add_neg _ _, Finset.prod_add,
    show (Finset.univ : Finset (Fin d)).powerset = Finset.univ by ext; simp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_neg, ← mul_assoc, mul_comm (∏ i ∈ s, b i), mul_assoc]
  congr 1; symm; rw [Finset.prod_ite]; congr 1 <;>
    exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl

/-- Equivalence of $L_\infty$ extreme and star discrepancies via inclusion-exclusion:
$D_N(\mathcal{P}) \le 2^d D_N^*(\mathcal{P})$. -/
theorem linfExtremeDiscrepancy_le_two_pow_mul_star {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    linfExtremeDiscrepancy P ≤ (2 : ℝ) ^ d * linfStarDiscrepancy P := by
  rw [linfExtremeDiscrepancy_def]
  refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  let corner (s : Finset (Fin d)) : Fin d → ℝ := fun i ↦ if i ∈ s then y i else x i
  have hcorner_mem (s : Finset (Fin d)) : corner s ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨fun i ↦ by dsimp only [corner]; split_ifs <;> [exact hy.1 i; exact hx.1 i],
     fun i ↦ by dsimp only [corner]; split_ifs <;> [exact hy.2 i; exact hx.2 i]⟩
  have hvol : volume.real (axisBox x y) =
      ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
        volume.real (axisBox 0 (corner s)) := by
    rw [volume_real_axisBox hxy, prod_sub_eq_sum_powerset x y]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [volume_real_axisBox_zero fun i ↦ (hcorner_mem s).1 i]
  have hcnt : (pointCount P (axisBox x y) : ℝ) =
      ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
        (pointCount P (axisBox 0 (corner s)) : ℝ) := by
    rw [cast_pointCount_axisBox]
    have hterm (k : Fin N) : ∏ i : Fin d, (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (P k i) =
        ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
          ∏ i : Fin d, (Set.Ico 0 (corner s i)).indicator (1 : ℝ → ℝ) (P k i) := by
      have h1d (i : Fin d) : (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (P k i) =
          (Set.Ico 0 (y i)).indicator (1 : ℝ → ℝ) (P k i) -
            (Set.Ico 0 (x i)).indicator (1 : ℝ → ℝ) (P k i) := by
        by_cases h0 : 0 ≤ P k i
        · by_cases h1 : P k i < x i
          · simp [Set.mem_Ico, h0, h1, h1.trans_le (hxy i), not_le.mpr h1]
          · push Not at h1
            by_cases h2 : P k i < y i <;> simp [Set.mem_Ico, h0, h1, h2, not_lt.mpr h1]
        · simp [Set.mem_Ico, h0, show ¬ x i ≤ P k i from fun h ↦ h0 ((hx.1 i).trans h)]
      rw [Finset.prod_congr rfl fun i _ ↦ h1d i, prod_sub_eq_sum_powerset]
      refine Finset.sum_congr rfl fun s _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
      dsimp only [corner]; split_ifs <;> rfl
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum, cast_pointCount_axisBox]; simp only [Pi.zero_apply]
  have hloc : localDiscrepancy P (axisBox x y) =
      ∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
        localDiscrepancy P (axisBox 0 (corner s)) := by
    rw [localDiscrepancy_def, hcnt, hvol, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [localDiscrepancy_def]; ring
  rw [hloc]
  calc |∑ s : Finset (Fin d), (-1 : ℝ) ^ (Finset.univ \ s).card *
          localDiscrepancy P (axisBox 0 (corner s))|
      ≤ ∑ s : Finset (Fin d), |(-1 : ℝ) ^ (Finset.univ \ s).card *
          localDiscrepancy P (axisBox 0 (corner s))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Finset (Fin d), |localDiscrepancy P (axisBox 0 (corner s))| :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ _ : Finset (Fin d), linfStarDiscrepancy P :=
        Finset.sum_le_sum fun s _ ↦ abs_localDiscrepancy_le_linfStarDiscrepancy P (hcorner_mem s)
    _ = (2 : ℝ) ^ d * linfStarDiscrepancy P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Nontrivial witness: at $d = 1, N = 1, P(0) = 0$, the squared $L_2$ star discrepancy is $1/3$. -/
theorem l2StarDiscrepancySq_singleton_zero :
    l2StarDiscrepancySq (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) = 1 / 3 := by
  rw [l2StarDiscrepancySq_eq_warnock (P := fun _ _ ↦ 0) fun _ ↦ zero_mem_unitCube 1]; norm_num

/-- Nontrivial witness: at $d = 1, N = 1, P(0) = 0$, the squared $L_2$ extreme discrepancy is
$1/12$. -/
theorem l2ExtremeDiscrepancySq_singleton_zero :
    l2ExtremeDiscrepancySq (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) = 1 / 12 := by
  rw [l2ExtremeDiscrepancySq_eq_warnock (P := fun _ _ ↦ 0) fun _ ↦ zero_mem_unitCube 1]; norm_num

/-- Nontrivial witness: at $d = 1, N = 1, P(0) = 0$, the squared $L_2$ periodic discrepancy is
$1/6$. -/
theorem l2PeriodicDiscrepancySq_singleton_zero :
    l2PeriodicDiscrepancySq (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) = 1 / 6 := by
  rw [l2PeriodicDiscrepancySq_eq_warnock (P := fun _ _ ↦ 0) fun _ ↦ zero_mem_unitCube 1]; norm_num

end NumberTheory.Discrepancy
