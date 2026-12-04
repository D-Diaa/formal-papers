module

public import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Kakutani Skyscraper and Young Tower Infrastructure

Canonical pure formalization under standard Lean axioms of the discrete-time Kakutani skyscraper /
Young tower over a measurable space `(X, mX)` with base map `T : X → X` and return-time (roof)
function `R : X → ℕ`.

## Main definitions

- `PaperLib.Dynamics.YoungTower`, `PaperLib.Dynamics.YoungTower.baseIncl`,
  `PaperLib.Dynamics.YoungTower.baseSet`, `PaperLib.Dynamics.YoungTower.map`: tower carrier,
  base inclusion, base slice, and tower dynamics.
- `PaperLib.Dynamics.YoungTower.rawMeasure`, `PaperLib.Dynamics.YoungTower.measure`: unnormalized
  and normalized invariant tower measures.
- `PaperLib.Dynamics.YoungTower.truncSet`, `PaperLib.Dynamics.YoungTower.truncReturnTime`,
  `PaperLib.Dynamics.YoungTower.truncMap`, `PaperLib.Dynamics.YoungTower.truncMeasure`: truncated
  sub-tower `Δ_n`, first return time, induced map, and conditioned measure.

## Main results

- `PaperLib.Dynamics.YoungTower.map_iterate_of_lt`,
  `PaperLib.Dynamics.YoungTower.map_iterate_return`,
  `PaperLib.Dynamics.YoungTower.firstReturnTime_baseSet`: column orbits and base first return.
- `PaperLib.Dynamics.YoungTower.rawMeasure_univ`,
  `PaperLib.Dynamics.YoungTower.isProbabilityMeasure_measure`,
  `PaperLib.Dynamics.YoungTower.measurePreserving_map`,
  `PaperLib.Dynamics.YoungTower.measure_baseSet`,
  `PaperLib.Dynamics.YoungTower.measure_level_ge`,
  `PaperLib.Dynamics.YoungTower.measureReal_level_ge_le_of_moment`,
  `PaperLib.Dynamics.YoungTower.measureReal_excursion_ge_of_tail_lower`: invariance, normalization,
  and level/excursion tail estimates.
- `PaperLib.Dynamics.YoungTower.isProbabilityMeasure_truncMeasure`,
  `PaperLib.Dynamics.YoungTower.truncReturnTime_eq_firstReturnTime`,
  `PaperLib.Dynamics.YoungTower.measurePreserving_truncMap`,
  `PaperLib.Dynamics.YoungTower.integral_truncReturnTime`,
  `PaperLib.Dynamics.YoungTower.integrable_truncReturnTime_rpow`: truncated sub-tower invariance,
  Kac's formula, and moment inheritance.

## References

- V. Baladi, *Positive Transfer Operators and Decay of Correlations*, World Scientific, 2000,
  doi:10.1142/3657.
- L.-S. Young, *Statistical properties of dynamical systems with some hyperbolicity*, Ann. of Math.
  **147** (1998), 585–650, doi:10.2307/120960.
- L.-S. Young, *Recurrence times and rates of mixing*, Israel J. Math. **110** (1999), 153–188,
  doi:10.1007/bf02808180.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace PaperLib.Dynamics

section Carrier

variable {X : Type*}

/-- Canonical Kakutani skyscraper / Young tower over `(X, R)` with base coordinate `baseProj`,
level coordinate `level`, and roof bound `level < R baseProj`. -/
@[ext]
structure YoungTower (R : X → ℕ) where
  /-- Base coordinate in `X`. -/
  baseProj : X
  /-- Level coordinate in `ℕ`. -/
  level : ℕ
  /-- Roof bound `level < R baseProj`. -/
  level_lt : level < R baseProj

namespace YoungTower

attribute [simp] level_lt

lemma baseProj_mk {R : X → ℕ} (x : X) (n : ℕ) (hn : n < R x) :
    (YoungTower.mk (R := R) x n hn).baseProj = x := rfl

lemma level_mk {R : X → ℕ} (x : X) (n : ℕ) (hn : n < R x) :
    (YoungTower.mk (R := R) x n hn).level = n := rfl

/-- Canonical base inclusion `x ↦ (x, 0)` into `YoungTower R`. -/
@[expose] def baseIncl {R : X → ℕ} (hR : ∀ x, 1 ≤ R x) (x : X) : YoungTower R := ⟨x, 0, hR x⟩

@[simp] lemma baseProj_baseIncl {R : X → ℕ} (hR : ∀ x, 1 ≤ R x) (x : X) :
    (baseIncl hR x).baseProj = x := by rfl

@[simp] lemma level_baseIncl {R : X → ℕ} (hR : ∀ x, 1 ≤ R x) (x : X) :
    (baseIncl hR x).level = 0 := by rfl

lemma baseIncl_injective {R : X → ℕ} (hR : ∀ x, 1 ≤ R x) :
    Injective (baseIncl (R := R) hR) := fun _ _ h ↦ congrArg baseProj h

/-- The base slice `{ p : YoungTower R | p.level = 0 }` of the tower. -/
def baseSet (R : X → ℕ) : Set (YoungTower R) := { p | p.level = 0 }

lemma baseSet_def (R : X → ℕ) : baseSet R = { p | p.level = 0 } := by rfl

@[simp, grind =] lemma mem_baseSet_iff {R : X → ℕ} {p : YoungTower R} :
    p ∈ baseSet R ↔ p.level = 0 := by rfl

lemma baseIncl_mem_baseSet {R : X → ℕ} (hR : ∀ x, 1 ≤ R x) (x : X) :
    baseIncl hR x ∈ baseSet R := by rfl

/-- Tower dynamics `F : YoungTower R → YoungTower R`, climbing one level when
`p.level + 1 < R p.baseProj` and otherwise returning to `(T p.baseProj, 0)`. -/
def map {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) (p : YoungTower R) : YoungTower R :=
  if h : p.level + 1 < R p.baseProj then ⟨p.baseProj, p.level + 1, h⟩
  else ⟨T p.baseProj, 0, hR (T p.baseProj)⟩

lemma map_def {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) (p : YoungTower R) :
    map T hR p = if h : p.level + 1 < R p.baseProj then ⟨p.baseProj, p.level + 1, h⟩
      else ⟨T p.baseProj, 0, hR (T p.baseProj)⟩ := by rfl

@[simp] lemma map_of_lt {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {p : YoungTower R}
    (h : p.level + 1 < R p.baseProj) : map T hR p = ⟨p.baseProj, p.level + 1, h⟩ := by
  simp [map_def, h]

@[simp] lemma map_of_not_lt {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {p : YoungTower R}
    (h : ¬ p.level + 1 < R p.baseProj) : map T hR p = baseIncl hR (T p.baseProj) := by
  simp [map_def, h, baseIncl]

lemma map_of_eq {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {p : YoungTower R}
    (h : p.level + 1 = R p.baseProj) : map T hR p = baseIncl hR (T p.baseProj) :=
  map_of_not_lt T hR (by omega)

private lemma map_mk_of_lt {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {x : X} {k : ℕ}
    (hk : k < R x) (hlt : k + 1 < R x) : map T hR ⟨x, k, hk⟩ = ⟨x, k + 1, hlt⟩ :=
  map_of_lt T hR (p := ⟨x, k, hk⟩) hlt

private lemma map_mk_of_not_lt {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {x : X} {k : ℕ}
    (hk : k < R x) (hnot : ¬ k + 1 < R x) : map T hR ⟨x, k, hk⟩ = baseIncl hR (T x) :=
  map_of_not_lt T hR (p := ⟨x, k, hk⟩) hnot

lemma map_iterate_add_of_lt {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) :
    ∀ {k : ℕ} {p : YoungTower R} (hk : p.level + k < R p.baseProj),
      (map T hR)^[k] p = ⟨p.baseProj, p.level + k, hk⟩ := by
  intro k; induction k with
  | zero => intro _ _; exact YoungTower.ext rfl rfl
  | succ k ih =>
    intro p hk
    rw [iterate_succ_apply', ih (by omega : p.level + k < R p.baseProj), map_of_lt T hR hk]
    exact YoungTower.ext rfl (Nat.add_assoc _ _ _)

/-- Forward orbit along a column: for `k < R x`, `(map T hR)^[k] (x, 0) = (x, k)`. -/
theorem map_iterate_of_lt {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {x : X} {k : ℕ}
    (hk : k < R x) : (map T hR)^[k] (baseIncl hR x) = ⟨x, k, hk⟩ := by
  simpa using map_iterate_add_of_lt T hR (p := baseIncl hR x) (k := k) (by simpa using hk)

/-- Full return along a column: `(map T hR)^[R x] (x, 0) = (T x, 0)`. -/
theorem map_iterate_return {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) (x : X) :
    (map T hR)^[R x] (baseIncl hR x) = baseIncl hR (T x) := by
  have hk : R x - 1 < R x := Nat.sub_lt (hR x) zero_lt_one
  rw [← Nat.sub_add_cancel (hR x), iterate_succ_apply', map_iterate_of_lt T hR hk,
    map_mk_of_not_lt T hR hk (by omega)]

/-- First return time of `baseIncl hR x` to `baseSet R` under `YoungTower.map T hR` equals `R x`.
-/
theorem firstReturnTime_baseSet {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) (x : X) :
    MeasureTheory.firstReturnTime (map T hR) (baseSet R) (baseIncl hR x) = (R x : ℕ∞) := by
  rw [MeasureTheory.firstReturnTime_eq_nat_iff]
  refine ⟨hR x, by simp [map_iterate_return], fun m _ hmn ↦ ?_⟩
  rw [map_iterate_of_lt T hR hmn]; simp only [mem_baseSet_iff]; omega

end YoungTower

end Carrier

section Measurability

variable {X : Type*} [MeasurableSpace X]

namespace YoungTower

/-- Canonical measurable space on `YoungTower R`, induced by `p ↦ (p.baseProj, p.level)`. -/
instance instMeasurableSpace {R : X → ℕ} : MeasurableSpace (YoungTower R) :=
  MeasurableSpace.comap (fun p : YoungTower R ↦ (p.baseProj, p.level)) inferInstance

lemma measurable_iff {α : Type*} [MeasurableSpace α] {R : X → ℕ} {f : α → YoungTower R} :
    Measurable f ↔ Measurable (fun a ↦ (f a).baseProj) ∧ Measurable (fun a ↦ (f a).level) := by
  rw [measurable_iff_comap_le, instMeasurableSpace, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
  exact ⟨fun h ↦ ⟨measurable_fst.comp h, measurable_snd.comp h⟩,
    fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

lemma measurable_mk {α : Type*} [MeasurableSpace α] {R : X → ℕ}
    {f : α → X} {g : α → ℕ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ a, g a < R (f a)) :
    Measurable (fun a ↦ (⟨f a, g a, h a⟩ : YoungTower R)) :=
  measurable_iff.mpr ⟨hf, hg⟩

@[fun_prop] lemma measurable_baseProj {R : X → ℕ} : Measurable (baseProj (R := R)) :=
  (measurable_iff.mp measurable_id).1

@[fun_prop] lemma measurable_level {R : X → ℕ} : Measurable (level (R := R)) :=
  (measurable_iff.mp measurable_id).2

@[fun_prop] lemma measurable_baseIncl {R : X → ℕ} (hR : ∀ x, 1 ≤ R x) :
    Measurable (baseIncl (R := R) hR) :=
  measurable_mk measurable_id measurable_const hR

lemma measurableSet_baseSet {R : X → ℕ} : MeasurableSet (baseSet R) :=
  measurable_level (measurableSet_singleton 0)

@[fun_prop] lemma measurable_map {R : X → ℕ} {T : X → X} (hT : Measurable T) (hRm : Measurable R)
    (hR : ∀ x, 1 ≤ R x) : Measurable (map T hR) := by
  rw [measurable_iff]
  have hcond : MeasurableSet { p : YoungTower R | p.level + 1 < R p.baseProj } :=
    measurableSet_lt (measurable_level.add_const 1) (hRm.comp measurable_baseProj)
  constructor
  · have h1 : (fun p : YoungTower R ↦ (map T hR p).baseProj) = fun p ↦
        if p.level + 1 < R p.baseProj then p.baseProj else T p.baseProj := by
      funext p; by_cases h : p.level + 1 < R p.baseProj
      · rw [map_of_lt T hR h]; simp [h]
      · rw [map_of_not_lt T hR h]; simp [h]
    exact h1 ▸ Measurable.ite hcond measurable_baseProj (hT.comp measurable_baseProj)
  · have h2 : (fun p : YoungTower R ↦ (map T hR p).level) = fun p ↦
        if p.level + 1 < R p.baseProj then p.level + 1 else 0 := by
      funext p; by_cases h : p.level + 1 < R p.baseProj
      · rw [map_of_lt T hR h]; simp [h]
      · rw [map_of_not_lt T hR h]; simp [h]
    exact h2 ▸ Measurable.ite hcond (measurable_level.add_const 1) measurable_const

end YoungTower

end Measurability

section Measure

variable {X : Type*} [MeasurableSpace X]

namespace YoungTower

/-- Unnormalized tower measure on `YoungTower R`: sum over `k : ℕ` of the level-`k` pushforward
of `μX` restricted to `{ x | k < R x }`. -/
noncomputable def rawMeasure (μX : Measure X) (R : X → ℕ) : Measure (YoungTower R) :=
  Measure.sum fun k : ℕ ↦ (μX.comap ((↑) : { x : X // k < R x } → X)).map
    fun x : { x : X // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R)

lemma rawMeasure_apply {μX : Measure X} {R : X → ℕ} (hRm : Measurable R)
    {S : Set (YoungTower R)} (hS : MeasurableSet S) :
    rawMeasure μX R S = ∑' k : ℕ, μX { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ S } := by
  rw [rawMeasure, Measure.sum_apply _ hS]
  refine tsum_congr fun k ↦ ?_
  have hkm : MeasurableSet { x : X | k < R x } := measurableSet_lt measurable_const hRm
  have hmi : Measurable (fun x : { x : X // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R)) :=
    measurable_mk measurable_subtype_coe measurable_const (fun x ↦ x.2)
  rw [Measure.map_apply hmi hS, Measure.comap_apply ((↑) : { x : X // k < R x } → X)
    Subtype.coe_injective (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hkm).measurableSet_image' hs)
    μX (hmi hS)]
  refine congrArg μX (Set.ext fun x ↦ ?_)
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨y, hy, hyS, hyx⟩ ↦ ⟨hyx ▸ hy, by simpa [hyx] using hyS⟩,
    fun ⟨hx, hxS⟩ ↦ ⟨x, hx, hxS, rfl⟩⟩

private lemma lintegral_rawMeasure {μX : Measure X} {R : X → ℕ} (hRm : Measurable R)
    {f : YoungTower R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(rawMeasure μX R) = ∑' k : ℕ, ∫⁻ x in { x : X | k < R x },
      (fun x ↦ if h : k < R x then f ⟨x, k, h⟩ else 0) x ∂μX := by
  rw [rawMeasure, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  let g : X → ℝ≥0∞ := fun x ↦ if h : k < R x then f ⟨x, k, h⟩ else 0
  have hmi : Measurable (fun x : { x : X // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R)) :=
    measurable_mk measurable_subtype_coe measurable_const (fun x ↦ x.2)
  have hEq : (fun y : { x : X // k < R x } ↦ f ⟨y.1, k, y.2⟩) = fun y ↦ g y.1 := by
    ext y; simp [g, y.2]
  rw [lintegral_map hf hmi, hEq]
  exact lintegral_subtype_comap (measurableSet_lt measurable_const hRm) g

private lemma lintegral_natCast_sub {μX : Measure X} {R : X → ℕ} (hRm : Measurable R) (k : ℕ) :
    ∫⁻ x, ((R x - k : ℕ) : ℝ≥0∞) ∂μX =
      ∑' j : ℕ, if k ≤ j then μX { x : X | j < R x } else 0 := by
  have hind : (fun x : X ↦ ((R x - k : ℕ) : ℝ≥0∞)) =
      fun x ↦ ∑' j : ℕ, ({ y : X | k ≤ j ∧ j < R y }).indicator 1 x := by
    ext x
    have hsum : ∑ j ∈ Finset.Ico k (R x), ({ y : X | k ≤ j ∧ j < R y }).indicator
        (1 : X → ℝ≥0∞) x = ((R x - k : ℕ) : ℝ≥0∞) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun j hj ↦ by
        have h := Finset.mem_Ico.mp hj; simp [h.1, h.2]]
      simp
    rw [← hsum, tsum_eq_sum (s := Finset.Ico k (R x)) fun j hj ↦ by
      simp [show ¬ (k ≤ j ∧ j < R x) by simpa [Finset.mem_Ico] using hj]]
  have hm : ∀ j : ℕ, MeasurableSet { y : X | k ≤ j ∧ j < R y } := fun j ↦ by
    by_cases hkj : k ≤ j <;> [simpa [hkj] using measurableSet_lt measurable_const hRm; simp [hkj]]
  rw [hind, lintegral_tsum (f := fun j x ↦ ({ y : X | k ≤ j ∧ j < R y }).indicator
      (1 : X → ℝ≥0∞) x) fun j ↦ (measurable_const.indicator (hm j)).aemeasurable]
  refine tsum_congr fun j ↦ ?_
  rw [lintegral_indicator (hm j)]; by_cases hkj : k ≤ j <;> simp [hkj]

/-- Total mass of `YoungTower.rawMeasure μX R` equals `∫⁻ x, (R x : ℝ≥0∞) ∂μX`. -/
theorem rawMeasure_univ {μX : Measure X} {R : X → ℕ} (hRm : Measurable R) :
    rawMeasure μX R Set.univ = ∫⁻ x, (R x : ℝ≥0∞) ∂μX := by
  rw [rawMeasure_apply hRm MeasurableSet.univ]
  simpa using (lintegral_natCast_sub (μX := μX) hRm 0).symm

/-- Canonical normalized invariant tower measure `μ_Δ = (∫ R dμX)⁻¹ • rawMeasure μX R`. -/
noncomputable def measure (μX : Measure X) (R : X → ℕ) : Measure (YoungTower R) :=
  (∫⁻ x, (R x : ℝ≥0∞) ∂μX)⁻¹ • rawMeasure μX R

lemma measure_def (μX : Measure X) (R : X → ℕ) :
    measure μX R = (∫⁻ x, (R x : ℝ≥0∞) ∂μX)⁻¹ • rawMeasure μX R := by rfl

private lemma lintegral_roof_ne_zero {μX : Measure X} [IsProbabilityMeasure μX]
    {R : X → ℕ} (hR : ∀ x, 1 ≤ R x) : ∫⁻ x, (R x : ℝ≥0∞) ∂μX ≠ 0 :=
  (zero_lt_one.trans_le ((by simp : (1 : ℝ≥0∞) = ∫⁻ _x, (1 : ℝ≥0∞) ∂μX).trans_le
    (lintegral_mono fun x ↦ by exact_mod_cast hR x))).ne'

private lemma lintegral_roof_eq_ofReal {μX : Measure X} {R : X → ℕ}
    (hInt : Integrable (fun x ↦ (R x : ℝ)) μX) :
    ∫⁻ x, (R x : ℝ≥0∞) ∂μX = ENNReal.ofReal (∫ x, (R x : ℝ) ∂μX) := by
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  simp [ENNReal.ofReal_natCast]

private lemma lintegral_roof_toReal_eq {μX : Measure X} {R : X → ℕ}
    (hInt : Integrable (fun x ↦ (R x : ℝ)) μX) :
    (∫⁻ x, (R x : ℝ≥0∞) ∂μX).toReal = ∫ x, (R x : ℝ) ∂μX := by
  rw [lintegral_roof_eq_ofReal hInt,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

/-- When `μX` is a probability measure, `R ≥ 1`, and `R ∈ L¹(μX)`, `YoungTower.measure μX R` is a
probability measure. -/
theorem isProbabilityMeasure_measure {μX : Measure X} [IsProbabilityMeasure μX]
    {R : X → ℕ} (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x)
    (hInt : Integrable (fun x ↦ (R x : ℝ)) μX) : IsProbabilityMeasure (measure μX R) := by
  refine ⟨?_⟩
  rw [measure_def, smul_apply, smul_eq_mul, rawMeasure_univ hRm]
  exact ENNReal.inv_mul_cancel (lintegral_roof_ne_zero hR)
    ((lintegral_roof_eq_ofReal hInt ▸ ENNReal.ofReal_lt_top : ∫⁻ x, (R x : ℝ≥0∞) ∂μX < ⊤).ne)

private lemma sum_roof_inter_add_tail {μX : Measure X} {R : X → ℕ} (hRm : Measurable R)
    (hR : ∀ x, 1 ≤ R x) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    (∑ k ∈ Finset.range n, μX ({ x : X | R x = k + 1 } ∩ B)) + μX ({ x : X | n < R x } ∩ B) =
      μX B := by
  let P : ℕ → Set X := fun k ↦ { x : X | R x = k + 1 } ∩ B
  have hPdisj : Pairwise (Disjoint on P) := fun i j hij ↦ Set.disjoint_left.mpr
    fun _ ⟨hi, _⟩ ⟨hj, _⟩ ↦ hij (by change R _ = i + 1 at hi; change R _ = j + 1 at hj; omega)
  have htop : Disjoint (⋃ k ∈ Finset.range n, P k) ({ x : X | n < R x } ∩ B) :=
    Set.disjoint_left.mpr fun x ⟨s, ⟨k, hk⟩, hxs⟩ ⟨hx2, _⟩ ↦ by
      simp only [← hk, P, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range,
        Set.mem_ofPred_eq] at hxs hx2
      rcases hxs with ⟨_, _, _⟩; omega
  have hU : (⋃ k ∈ Finset.range n, P k) ∪ ({ x : X | n < R x } ∩ B) = B := by
    ext x
    refine ⟨fun hx ↦ hx.elim (fun h ↦ let ⟨_, _, _, hb⟩ := Set.mem_iUnion₂.mp h; hb) (·.2),
      fun hx ↦ ?_⟩
    by_cases h : n < R x
    · exact Or.inr ⟨h, hx⟩
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨R x - 1, Finset.mem_range.mpr (by have := hR x; omega),
        (Nat.sub_add_cancel (hR x)).symm, hx⟩)
  rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hPdisj hij)
      (fun k _ ↦ (hRm (measurableSet_singleton (k + 1))).inter hB),
    ← measure_union htop ((measurableSet_lt measurable_const hRm).inter hB), hU]

private lemma tsum_roof_inter {μX : Measure X} {R : X → ℕ} (hRm : Measurable R)
    (hR : ∀ x, 1 ≤ R x) {B : Set X} (hB : MeasurableSet B) :
    (∑' k : ℕ, μX ({ x : X | R x = k + 1 } ∩ B)) = μX B := by
  have hdisj : Pairwise (Disjoint on fun k ↦ { x : X | R x = k + 1 } ∩ B) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun _ ⟨hi, _⟩ ⟨hj, _⟩ ↦
      hij (by change R _ = i + 1 at hi; change R _ = j + 1 at hj; omega)
  have hU : (⋃ k : ℕ, { x : X | R x = k + 1 } ∩ B) = B := Set.ext fun x ↦
    ⟨fun h ↦ let ⟨_, _, hx⟩ := Set.mem_iUnion.mp h; hx,
      fun hx ↦ Set.mem_iUnion.mpr ⟨R x - 1, (Nat.sub_add_cancel (hR x)).symm, hx⟩⟩
  rw [← measure_iUnion hdisj fun k ↦ (hRm (measurableSet_singleton (k + 1))).inter hB, hU]

private lemma slice_map_split {μX : Measure X} {T : X → X} {R : X → ℕ}
    (hT : Measurable T) (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x)
    {S : Set (YoungTower R)} (hS : MeasurableSet S) (k : ℕ) :
    μX { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ map T hR ⁻¹' S } =
      μX { x : X | ∃ h : k + 1 < R x, ⟨x, k + 1, h⟩ ∈ S } +
        μX ({ x : X | R x = k + 1 } ∩ T ⁻¹' (baseIncl hR ⁻¹' S)) := by
  let A : Set X := { x : X | ∃ h : k + 1 < R x, ⟨x, k + 1, h⟩ ∈ S }
  let B : Set X := { x : X | R x = k + 1 } ∩ T ⁻¹' (baseIncl hR ⁻¹' S)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x ⟨hlt, _⟩ ⟨heq, _⟩ ↦ by
    change k + 1 < R x at hlt; change R x = k + 1 at heq; omega
  have hAB : { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ map T hR ⁻¹' S } = A ∪ B := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, A, B, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨hk, hmap⟩ ↦ ?_, ?_⟩
    · by_cases hk1 : k + 1 < R x
      · exact Or.inl ⟨hk1, by rwa [map_mk_of_lt T hR hk hk1] at hmap⟩
      · exact Or.inr ⟨by omega, by rwa [map_mk_of_not_lt T hR hk hk1] at hmap⟩
    · rintro (⟨hk1, _⟩ | ⟨heq, _⟩)
      · exact ⟨by omega, by rwa [map_mk_of_lt T hR (by omega) hk1]⟩
      · exact ⟨by omega, by rwa [map_mk_of_not_lt T hR (by omega) (by omega)]⟩
  exact (congrArg μX hAB).trans (measure_union hdisj
    ((hRm (measurableSet_singleton (k + 1))).inter (hT ((measurable_baseIncl hR) hS))))

/-- Tower dynamics `YoungTower.map T hR` preserves `YoungTower.measure μX R` whenever `T`
preserves `μX` and `R` is measurable. -/
theorem measurePreserving_map {μX : Measure X} {T : X → X} {R : X → ℕ}
    (hT : MeasurePreserving T μX μX) (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x) :
    MeasurePreserving (map T hR) (measure μX R) (measure μX R) := by
  have hmeas : Measurable (map T hR) := measurable_map hT.measurable hRm hR
  refine MeasurePreserving.smul_measure ⟨hmeas, Measure.ext fun S hS ↦ ?_⟩ _
  rw [Measure.map_apply hmeas hS, rawMeasure_apply hRm (hmeas hS), rawMeasure_apply hRm hS]
  simp_rw [slice_map_split hT.measurable hRm hR hS]
  rw [tsum_add, tsum_roof_inter hRm hR (hT.measurable ((measurable_baseIncl hR) hS)),
    hT.measure_preimage ((measurable_baseIncl hR) hS).nullMeasurableSet]
  have h0 : μX (baseIncl hR ⁻¹' S) = μX { x : X | ∃ h : 0 < R x, ⟨x, 0, h⟩ ∈ S } :=
    congrArg μX (Set.ext fun y ↦ ⟨fun hy ↦ ⟨hR y, hy⟩, fun ⟨_, hy⟩ ↦ hy⟩)
  rw [h0, add_comm, ← tsum_eq_zero_add'
    (f := fun k ↦ μX { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ S }) CompleteLattice.summable]

/-- The base slice `baseSet R` has `YoungTower.measure μX R` equal to
`(∫⁻ x, (R x : ℝ≥0∞) ∂μX)⁻¹`. -/
theorem measure_baseSet {μX : Measure X} [IsProbabilityMeasure μX] {R : X → ℕ}
    (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x) :
    measure μX R (baseSet R) = (∫⁻ x, (R x : ℝ≥0∞) ∂μX)⁻¹ := by
  rw [measure_def, smul_apply, smul_eq_mul, rawMeasure_apply hRm measurableSet_baseSet]
  have hsum : (∑' k : ℕ, μX { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ baseSet R }) = 1 := by
    rw [tsum_eq_single 0]
    · rw [show { x : X | ∃ h : 0 < R x, ⟨x, 0, h⟩ ∈ baseSet R } = Set.univ from
        Set.eq_univ_of_forall fun x ↦ ⟨hR x, rfl⟩, measure_univ]
    · intro k hk; exact (congrArg μX (Set.ext fun _ ↦ by simp [mem_baseSet_iff, hk])).trans
        measure_empty
  rw [hsum, mul_one]

/-- Exact level-tail formula: `YoungTower.measure μX R { p | k ≤ p.level }` equals
`(∫⁻ x, (R x : ℝ≥0∞) ∂μX)⁻¹ * ∫⁻ x, ((R x - k : ℕ) : ℝ≥0∞) ∂μX`. -/
theorem measure_level_ge {μX : Measure X} {R : X → ℕ} (hRm : Measurable R) (k : ℕ) :
    measure μX R { p : YoungTower R | k ≤ p.level } =
      (∫⁻ x, (R x : ℝ≥0∞) ∂μX)⁻¹ * ∫⁻ x, ((R x - k : ℕ) : ℝ≥0∞) ∂μX := by
  have hm : MeasurableSet { p : YoungTower R | k ≤ p.level } := measurable_level measurableSet_Ici
  rw [measure_def, smul_apply, smul_eq_mul, rawMeasure_apply hRm hm, lintegral_natCast_sub hRm k]
  refine congrArg _ (tsum_congr fun j ↦ ?_)
  by_cases hkj : k ≤ j <;> simp [hkj]

private lemma integral_roof_pos {μX : Measure X} [IsProbabilityMeasure μX]
    {R : X → ℕ} (hR : ∀ x, 1 ≤ R x) (hInt : Integrable (fun x ↦ (R x : ℝ)) μX) :
    0 < ∫ x, (R x : ℝ) ∂μX :=
  lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂μX).trans_le
    (integral_mono (integrable_const 1) hInt fun x ↦ by exact_mod_cast hR x)

/-- Upper polynomial tail bound on tower levels: if `ξ > 0` and `R ∈ L^{1+ξ}(μX)`, then for every
`k ≥ 1`, `μ_Δ.real { p | k ≤ p.level } ≤ ((∫ R^{1+ξ} dμX) / (∫ R dμX)) * k^{-ξ}`. -/
theorem measureReal_level_ge_le_of_moment {μX : Measure X} [IsProbabilityMeasure μX]
    {R : X → ℕ} (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x)
    {ξ : ℝ} (hξ : 0 < ξ) (hInt : Integrable (fun x ↦ (R x : ℝ) ^ (1 + ξ)) μX)
    {k : ℕ} (hk : 1 ≤ k) :
    (measure μX R).real { p : YoungTower R | k ≤ p.level } ≤
      ((∫ x, (R x : ℝ) ^ (1 + ξ) ∂μX) / (∫ x, (R x : ℝ) ∂μX)) * (k : ℝ) ^ (-ξ) := by
  have hIntR : Integrable (fun x ↦ (R x : ℝ)) μX := hInt.mono'
    (measurable_from_top.comp hRm).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR x : (1 : ℝ) ≤ R x)
        (by linarith : (1 : ℝ) ≤ 1 + ξ))
  have hIntSub : Integrable (fun x ↦ ((R x - k : ℕ) : ℝ)) μX := hIntR.mono'
    (measurable_from_top.comp (hRm.sub measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.sub_le (R x) k)
  have hI_pos : 0 < ∫ x, (R x : ℝ) ∂μX := integral_roof_pos hR hIntR
  have hpt : ∀ x : X, ((R x - k : ℕ) : ℝ) ≤ (R x : ℝ) ^ (1 + ξ) * (k : ℝ) ^ (-ξ) := fun x ↦ by
    by_cases hRx : R x ≤ k
    · simp only [Nat.sub_eq_zero_of_le hRx, Nat.cast_zero]; positivity
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hrpow_le : (k : ℝ) ^ ξ ≤ (R x : ℝ) ^ ξ :=
        Real.rpow_le_rpow hk_pos.le (by exact_mod_cast (lt_of_not_ge hRx).le) hξ.le
      calc ((R x - k : ℕ) : ℝ) ≤ (R x : ℝ) := by exact_mod_cast Nat.sub_le (R x) k
        _ = (R x : ℝ) * ((k : ℝ) ^ ξ * (k : ℝ) ^ (-ξ)) := by
          rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ (R x : ℝ) * ((R x : ℝ) ^ ξ * (k : ℝ) ^ (-ξ)) := by gcongr
        _ = (R x : ℝ) ^ (1 + ξ) * (k : ℝ) ^ (-ξ) := by
          rw [Real.rpow_add (by exact_mod_cast hR x), Real.rpow_one, mul_assoc]
  have hint_le : ∫ x, ((R x - k : ℕ) : ℝ) ∂μX ≤
      (∫ x, (R x : ℝ) ^ (1 + ξ) ∂μX) * (k : ℝ) ^ (-ξ) :=
    (integral_mono hIntSub (hInt.mul_const _) hpt).trans_eq (integral_mul_const _ _)
  rw [measureReal_def, measure_level_ge hRm k, ENNReal.toReal_mul, ENNReal.toReal_inv,
    lintegral_roof_toReal_eq hIntR, lintegral_roof_toReal_eq hIntSub, ← div_eq_inv_mul,
    div_mul_eq_mul_div]
  gcongr

/-- Melbourne-type polynomial lower excursion bound: if `μX.real { x | k < R x } ≥ c * k^{-(1+β)}`
for all `k ≥ 1`, then there exists `c' > 0` such that for all `N ≥ 1`,
`μ_Δ.real { p | p.level + N ≤ R p.baseProj } ≥ c' * N^{-β}`. -/
theorem measureReal_excursion_ge_of_tail_lower {μX : Measure X} [IsProbabilityMeasure μX]
    {R : X → ℕ} (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x)
    (hInt : Integrable (fun x ↦ (R x : ℝ)) μX)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (htail : ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ^ (-(1 + β)) ≤ μX.real { x | k < R x }) :
    ∃ c' > 0, ∀ N : ℕ, 1 ≤ N →
      c' * (N : ℝ) ^ (-β) ≤
        (measure μX R).real { p : YoungTower R | p.level + N ≤ R p.baseProj } := by
  have hI_pos : 0 < ∫ x, (R x : ℝ) ∂μX := integral_roof_pos hR hInt
  refine ⟨(c * (2 : ℝ) ^ (-(1 + β))) / (∫ x, (R x : ℝ) ∂μX), by positivity, fun N hN ↦ ?_⟩
  let E : Set (YoungTower R) := { p : YoungTower R | p.level + N ≤ R p.baseProj }
  have hEm : MeasurableSet E :=
    measurableSet_le (measurable_level.add_const N) (hRm.comp measurable_baseProj)
  have hraw_ge : ∑ j ∈ Finset.range N, μX { x : X | j + N < R x } ≤ rawMeasure μX R E := by
    rw [rawMeasure_apply hRm hEm]
    calc ∑ j ∈ Finset.range N, μX { x : X | j + N < R x }
        ≤ ∑ j ∈ Finset.range N, μX { x : X | ∃ h : j + 1 < R x, ⟨x, j + 1, h⟩ ∈ E } :=
          Finset.sum_le_sum fun j _ ↦ measure_mono fun x (hx : j + N < R x) ↦
            ⟨by omega, by change (j + 1) + N ≤ R x; omega⟩
      _ = ∑ l ∈ (Finset.range N).image (· + 1), μX { x : X | ∃ h : l < R x, ⟨x, l, h⟩ ∈ E } :=
          (Finset.sum_image (f := fun l ↦ μX { x : X | ∃ h : l < R x, ⟨x, l, h⟩ ∈ E })
            fun _ _ _ _ h ↦ by omega).symm
      _ ≤ ∑' l : ℕ, μX { x : X | ∃ h : l < R x, ⟨x, l, h⟩ ∈ E } := sum_le_tsum _
  have htop : rawMeasure μX R E ≠ ⊤ := ne_of_lt <| (measure_mono (Set.subset_univ E)).trans_lt
    (by rw [rawMeasure_univ hRm]; exact lintegral_roof_eq_ofReal hInt ▸ ENNReal.ofReal_lt_top)
  have hraw_real_ge : ∑ j ∈ Finset.range N, μX.real { x : X | j + N < R x } ≤
      (rawMeasure μX R).real E := by
    simpa [measureReal_def, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μX _] using
      ENNReal.toReal_mono htop hraw_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsum_ge : c * (2 : ℝ) ^ (-(1 + β)) * (N : ℝ) ^ (-β) ≤ (rawMeasure μX R).real E := by
    calc c * (2 : ℝ) ^ (-(1 + β)) * (N : ℝ) ^ (-β)
        = ∑ _j ∈ Finset.range N, (c * (2 : ℝ) ^ (-(1 + β)) * (N : ℝ) ^ (-(1 + β))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm (N : ℝ),
            mul_comm (N : ℝ) ((N : ℝ) ^ (-(1 + β))), ← Real.rpow_add_one hN_pos.ne']; ring_nf
      _ ≤ ∑ j ∈ Finset.range N, μX.real { x : X | j + N < R x } := Finset.sum_le_sum fun j hj ↦ by
          have hjN_lt : j < N := Finset.mem_range.mp hj
          have hrpow : (2 * (N : ℝ)) ^ (-(1 + β)) ≤ ((j + N : ℕ) : ℝ) ^ (-(1 + β)) :=
            Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 1 ≤ j + N))
              (by exact_mod_cast (by omega : j + N ≤ 2 * N)) (by linarith)
          calc c * (2 : ℝ) ^ (-(1 + β)) * (N : ℝ) ^ (-(1 + β))
              = c * (2 * (N : ℝ)) ^ (-(1 + β)) := by
                rw [Real.mul_rpow (by norm_num) hN_pos.le, mul_assoc]
            _ ≤ c * ((j + N : ℕ) : ℝ) ^ (-(1 + β)) := by gcongr
            _ ≤ μX.real { x : X | j + N < R x } := htail (j + N) (by omega)
      _ ≤ (rawMeasure μX R).real E := hraw_real_ge
  rw [measure_def, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    lintegral_roof_toReal_eq hInt, ← div_eq_inv_mul, div_mul_eq_mul_div]
  gcongr

end YoungTower

end Measure

section SubTowerDefs

variable {X : Type*}

namespace YoungTower

/-- Truncated sub-tower `Δ_n = { p : YoungTower R | p.level ≤ n }`. -/
def truncSet (R : X → ℕ) (n : ℕ) : Set (YoungTower R) := { p | p.level ≤ n }

lemma truncSet_def (R : X → ℕ) (n : ℕ) : truncSet R n = { p | p.level ≤ n } := by rfl

@[simp, grind =] lemma mem_truncSet_iff {R : X → ℕ} {n : ℕ} {p : YoungTower R} :
    p ∈ truncSet R n ↔ p.level ≤ n := by rfl

lemma baseSet_subset_truncSet (R : X → ℕ) (n : ℕ) : baseSet R ⊆ truncSet R n :=
  fun _ hp ↦ by simp [mem_baseSet_iff.mp hp]

/-- Explicit first return time `R_n` to the truncated sub-tower `Δ_n`. -/
def truncReturnTime (R : X → ℕ) (n : ℕ) (p : YoungTower R) : ℕ :=
  if p.level = n ∧ n + 1 < R p.baseProj then R p.baseProj - n else 1

lemma truncReturnTime_def (R : X → ℕ) (n : ℕ) (p : YoungTower R) :
    truncReturnTime R n p =
      if p.level = n ∧ n + 1 < R p.baseProj then R p.baseProj - n else 1 := by rfl

lemma one_le_truncReturnTime (R : X → ℕ) (n : ℕ) (p : YoungTower R) :
    1 ≤ truncReturnTime R n p := by rw [truncReturnTime_def]; split_ifs <;> omega

lemma truncReturnTime_le_roof {R : X → ℕ} (hR : ∀ x, 1 ≤ R x) (n : ℕ) (p : YoungTower R) :
    truncReturnTime R n p ≤ R p.baseProj := by
  rw [truncReturnTime_def]; split_ifs <;> [exact Nat.sub_le _ _; exact hR p.baseProj]

/-- Induced return map `F_n = F^{R_n}` on the truncated sub-tower `Δ_n`. -/
def truncMap {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) (n : ℕ) (p : YoungTower R) :
    YoungTower R := (map T hR)^[truncReturnTime R n p] p

lemma truncMap_def {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) (n : ℕ) (p : YoungTower R) :
    truncMap T hR n p = (map T hR)^[truncReturnTime R n p] p := by rfl

lemma truncMap_of_lt {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {n : ℕ} {p : YoungTower R}
    (hp : p.level < n) (hlt : p.level + 1 < R p.baseProj) :
    truncMap T hR n p = ⟨p.baseProj, p.level + 1, hlt⟩ := by
  rw [truncMap_def, (by simp [truncReturnTime_def, hp.ne] : truncReturnTime R n p = 1),
    iterate_one, map_of_lt T hR hlt]

lemma truncMap_of_mem_truncSet_return {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {n : ℕ}
    {p : YoungTower R} (_hp : p ∈ truncSet R n)
    (hret : p.level = n ∨ ¬ p.level + 1 < R p.baseProj) :
    truncMap T hR n p = baseIncl hR (T p.baseProj) := by
  by_cases hcond : p.level = n ∧ n + 1 < R p.baseProj
  · have hk : p.level + (R p.baseProj - n - 1) < R p.baseProj := by omega
    rw [truncMap_def, (by simp [truncReturnTime_def, hcond] :
        truncReturnTime R n p = R p.baseProj - n),
      (by omega : R p.baseProj - n = (R p.baseProj - n - 1) + 1), iterate_succ_apply',
      map_iterate_add_of_lt T hR hk, map_mk_of_not_lt T hR hk (by omega)]
  · have hnot : ¬ p.level + 1 < R p.baseProj := by rcases hret with h1 | h2 <;> [omega; exact h2]
    rw [truncMap_def, (by simp [truncReturnTime_def, hcond] : truncReturnTime R n p = 1),
      iterate_one, map_of_not_lt T hR hnot]

private lemma truncMap_mk_of_lt {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {n k : ℕ} {x : X}
    (hk : k < R x) (hkn : k < n) (hlt : k + 1 < R x) :
    truncMap T hR n ⟨x, k, hk⟩ = ⟨x, k + 1, hlt⟩ :=
  truncMap_of_lt T hR (p := ⟨x, k, hk⟩) hkn hlt

private lemma truncMap_mk_of_return {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x) {n k : ℕ} {x : X}
    (hk : k < R x) (hkn : k ≤ n) (hret : k = n ∨ ¬ k + 1 < R x) :
    truncMap T hR n ⟨x, k, hk⟩ = baseIncl hR (T x) :=
  truncMap_of_mem_truncSet_return T hR (p := ⟨x, k, hk⟩) hkn hret

/-- On `Δ_n`, the explicit return time `truncReturnTime R n p` agrees with
`MeasureTheory.firstReturnTime (YoungTower.map T hR) (truncSet R n) p`. -/
theorem truncReturnTime_eq_firstReturnTime {R : X → ℕ} (T : X → X) (hR : ∀ x, 1 ≤ R x)
    {n : ℕ} {p : YoungTower R} (hp : p ∈ truncSet R n) :
    MeasureTheory.firstReturnTime (map T hR) (truncSet R n) p = (truncReturnTime R n p : ℕ∞) := by
  rw [MeasureTheory.firstReturnTime_eq_nat_iff]
  refine ⟨one_le_truncReturnTime R n p, ?_, fun m hm1 hm ↦ ?_⟩
  · change truncMap T hR n p ∈ truncSet R n
    by_cases hlt : p.level < n ∧ p.level + 1 < R p.baseProj
    · rw [truncMap_of_lt T hR hlt.1 hlt.2]; simp [hlt.1]
    · have hret : p.level = n ∨ ¬ p.level + 1 < R p.baseProj := by
        have hpn : p.level ≤ n := hp
        by_cases hlt1 : p.level + 1 < R p.baseProj <;> [exact Or.inl (by omega); exact Or.inr hlt1]
      rw [truncMap_of_mem_truncSet_return T hR hp hret]
      exact baseSet_subset_truncSet R n (baseIncl_mem_baseSet hR _)
  · have hcond : p.level = n ∧ n + 1 < R p.baseProj := by
      by_contra hnot
      have h1 : truncReturnTime R n p = 1 := by simp [truncReturnTime_def, hnot]
      omega
    have hrt : truncReturnTime R n p = R p.baseProj - n := by simp [truncReturnTime_def, hcond]
    rw [map_iterate_add_of_lt T hR (by omega : p.level + m < R p.baseProj)]
    simp only [mem_truncSet_iff]; omega

end YoungTower

end SubTowerDefs

section SubTowerMeasure

variable {X : Type*} [MeasurableSpace X]

namespace YoungTower

lemma measurableSet_truncSet {R : X → ℕ} (n : ℕ) : MeasurableSet (truncSet R n) :=
  measurable_level measurableSet_Iic

/-- Conditioned probability measure `μ_{Δ_n}` on the truncated sub-tower `Δ_n`. -/
noncomputable def truncMeasure (μX : Measure X) (R : X → ℕ) (n : ℕ) : Measure (YoungTower R) :=
  (measure μX R (truncSet R n))⁻¹ • (measure μX R).restrict (truncSet R n)

lemma truncMeasure_def (μX : Measure X) (R : X → ℕ) (n : ℕ) :
    truncMeasure μX R n =
      (measure μX R (truncSet R n))⁻¹ • (measure μX R).restrict (truncSet R n) := by rfl

@[fun_prop] lemma measurable_truncReturnTime {R : X → ℕ} (hRm : Measurable R) (n : ℕ) :
    Measurable (truncReturnTime R n) :=
  Measurable.ite ((measurable_level (measurableSet_singleton n)).inter
      (measurableSet_lt measurable_const (hRm.comp measurable_baseProj)))
    ((hRm.comp measurable_baseProj).sub measurable_const) measurable_const

@[fun_prop] lemma measurable_truncMap {R : X → ℕ} {T : X → X} (hT : Measurable T)
    (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x) (n : ℕ) : Measurable (truncMap T hR n) := by
  have hF : Measurable (map T hR) := measurable_map hT hRm hR
  have hrt : Measurable (truncReturnTime R n) := measurable_truncReturnTime hRm n
  intro S hS
  have hEq : truncMap T hR n ⁻¹' S =
      ⋃ k : ℕ, (truncReturnTime R n ⁻¹' {k}) ∩ ((map T hR)^[k] ⁻¹' S) := by
    ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ ⟨truncReturnTime R n p, rfl, hp⟩, fun ⟨k, hk, hp⟩ ↦ by rwa [truncMap_def, hk]⟩
  exact hEq ▸ MeasurableSet.iUnion fun k ↦
    (hrt (measurableSet_singleton k)).inter ((hF.iterate k) hS)

/-- `YoungTower.truncMeasure μX R n` is a probability measure whenever `μX` is a probability
measure, `R ≥ 1` is measurable, and `R ∈ L¹(μX)`. -/
theorem isProbabilityMeasure_truncMeasure {μX : Measure X} [IsProbabilityMeasure μX]
    {R : X → ℕ} (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x)
    (hInt : Integrable (fun x ↦ (R x : ℝ)) μX) (n : ℕ) :
    IsProbabilityMeasure (truncMeasure μX R n) := by
  have : IsProbabilityMeasure (measure μX R) := isProbabilityMeasure_measure hRm hR hInt
  have hpos : 0 < measure μX R (truncSet R n) :=
    (by rw [measure_baseSet hRm hR]
        exact ENNReal.inv_pos.mpr (lintegral_roof_eq_ofReal hInt ▸ ENNReal.ofReal_lt_top).ne :
      0 < measure μX R (baseSet R)).trans_le (measure_mono (baseSet_subset_truncSet R n))
  refine ⟨?_⟩
  rw [truncMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top (measure μX R) _)

private lemma slice_trunc_empty {R : X → ℕ} (μX : Measure X) (S : Set (YoungTower R))
    {n k : ℕ} (hk : n < k) :
    μX { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ S ∩ truncSet R n } = 0 :=
  (congrArg μX (Set.ext fun _ ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_truncSet_iff,
      Set.mem_empty_iff_false, iff_false, not_exists, not_and]; intro _ _ hle; omega)).trans
    measure_empty

private lemma slice_trunc_lt {μX : Measure X} {T : X → X} {R : X → ℕ}
    (hT : Measurable T) (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x)
    {S : Set (YoungTower R)} (hS : MeasurableSet S) {n k : ℕ} (hk : k < n) :
    μX { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ truncMap T hR n ⁻¹' S ∩ truncSet R n } =
      μX { x : X | ∃ h : k + 1 < R x, ⟨x, k + 1, h⟩ ∈ S } +
        μX ({ x : X | R x = k + 1 } ∩ T ⁻¹' (baseIncl hR ⁻¹' S)) := by
  let A : Set X := { x : X | ∃ h : k + 1 < R x, ⟨x, k + 1, h⟩ ∈ S }
  let B : Set X := { x : X | R x = k + 1 } ∩ T ⁻¹' (baseIncl hR ⁻¹' S)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x ⟨hlt, _⟩ ⟨heq, _⟩ ↦ by
    change k + 1 < R x at hlt; change R x = k + 1 at heq; omega
  have hEq : { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ truncMap T hR n ⁻¹' S ∩ truncSet R n } =
      A ∪ B := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, mem_truncSet_iff,
      Set.mem_union, A, B]
    refine ⟨fun ⟨hkRx, hmap, _⟩ ↦ ?_, ?_⟩
    · by_cases hk1 : k + 1 < R x
      · exact Or.inl ⟨hk1, by rwa [truncMap_mk_of_lt T hR hkRx hk hk1] at hmap⟩
      · exact Or.inr ⟨by omega, by rwa [truncMap_mk_of_return T hR hkRx hk.le (Or.inr hk1)] at hmap⟩
    · rintro (⟨hk1, _⟩ | ⟨heq, _⟩)
      · exact ⟨by omega, by rwa [truncMap_mk_of_lt T hR (by omega) hk hk1], hk.le⟩
      · exact ⟨by omega, by
          rwa [truncMap_mk_of_return T hR (by omega) hk.le (Or.inr (by omega))], hk.le⟩
  exact (congrArg μX hEq).trans (measure_union hdisj
    ((hRm (measurableSet_singleton (k + 1))).inter (hT ((measurable_baseIncl hR) hS))))

/-- The induced return map `YoungTower.truncMap T hR n` preserves `YoungTower.truncMeasure μX R n`
whenever `T` preserves `μX` and `R` is measurable. -/
theorem measurePreserving_truncMap {μX : Measure X} {T : X → X} {R : X → ℕ}
    (hT : MeasurePreserving T μX μX) (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x) (n : ℕ) :
    MeasurePreserving (truncMap T hR n) (truncMeasure μX R n) (truncMeasure μX R n) := by
  have hmeas : Measurable (truncMap T hR n) := measurable_truncMap hT.measurable hRm hR n
  refine ⟨hmeas, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hmeas hS, truncMeasure_def, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.restrict_apply (hmeas hS), Measure.restrict_apply hS,
    measure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 2
  change rawMeasure μX R (truncMap T hR n ⁻¹' S ∩ truncSet R n) = rawMeasure μX R (S ∩ truncSet R n)
  rw [rawMeasure_apply hRm ((hmeas hS).inter (measurableSet_truncSet n)),
    rawMeasure_apply hRm (hS.inter (measurableSet_truncSet n))]
  have htrunc : ∀ (f : ℕ → ℝ≥0∞), (∀ k, n < k → f k = 0) →
      ∑' k : ℕ, f k = ∑ k ∈ Finset.range (n + 1), f k := fun f hf ↦
    tsum_eq_sum fun k hk ↦ hf k (by simpa [Nat.lt_succ_iff] using hk)
  have hRHS : (∑' k : ℕ, μX { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ S ∩ truncSet R n }) =
      ∑ k ∈ Finset.range (n + 1), μX { x : X | ∃ h : k < R x, ⟨x, k, h⟩ ∈ S } := by
    rw [htrunc _ fun k hk ↦ slice_trunc_empty μX S hk]
    exact Finset.sum_congr rfl fun k hk ↦ congrArg μX (Set.ext fun x ↦ by
      simp [mem_truncSet_iff, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)])
  have hLHS_top :
      μX { x : X | ∃ h : n < R x, ⟨x, n, h⟩ ∈ truncMap T hR n ⁻¹' S ∩ truncSet R n } =
        μX ({ x : X | n < R x } ∩ T ⁻¹' (baseIncl hR ⁻¹' S)) := by
    refine congrArg μX (Set.ext fun x ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, mem_truncSet_iff]
    exact ⟨fun ⟨hn, hm, _⟩ ↦ ⟨hn, by rwa [truncMap_mk_of_return T hR hn le_rfl (Or.inl rfl)] at hm⟩,
      fun ⟨hn, _⟩ ↦ ⟨hn, by rwa [truncMap_mk_of_return T hR hn le_rfl (Or.inl rfl)], le_rfl⟩⟩
  have hB_sum : (∑ k ∈ Finset.range n, μX ({ x : X | R x = k + 1 } ∩ T ⁻¹' (baseIncl hR ⁻¹' S))) +
      μX ({ x : X | n < R x } ∩ T ⁻¹' (baseIncl hR ⁻¹' S)) =
        μX { x : X | ∃ h : 0 < R x, ⟨x, 0, h⟩ ∈ S } := by
    rw [sum_roof_inter_add_tail hRm hR (hT.measurable ((measurable_baseIncl hR) hS)) n,
      hT.measure_preimage ((measurable_baseIncl hR) hS).nullMeasurableSet]
    exact congrArg μX (Set.ext fun y ↦ ⟨fun hy ↦ ⟨hR y, hy⟩, fun ⟨_, hy⟩ ↦ hy⟩)
  rw [htrunc _ fun k hk ↦ slice_trunc_empty μX (truncMap T hR n ⁻¹' S) hk,
    Finset.sum_range_succ, hLHS_top, hRHS, Finset.sum_range_succ',
    Finset.sum_congr rfl fun k hk ↦
      slice_trunc_lt hT.measurable hRm hR hS (Finset.mem_range.mp hk),
    Finset.sum_add_distrib, add_assoc, hB_sum]

private lemma lintegral_truncReturnTime_rawMeasure {μX : Measure X} {R : X → ℕ}
    (hRm : Measurable R) (n : ℕ) :
    ∫⁻ p in truncSet R n, (truncReturnTime R n p : ℝ≥0∞) ∂(rawMeasure μX R) =
      ∫⁻ x, (R x : ℝ≥0∞) ∂μX := by
  let f : YoungTower R → ℝ≥0∞ :=
    (truncSet R n).indicator fun p ↦ (truncReturnTime R n p : ℝ≥0∞)
  have hf : Measurable f := (measurable_from_top.comp
    (measurable_truncReturnTime hRm n)).indicator (measurableSet_truncSet n)
  rw [← lintegral_indicator (measurableSet_truncSet n),
    show ∫⁻ p, (truncSet R n).indicator (fun p ↦ (truncReturnTime R n p : ℝ≥0∞)) p
      ∂(rawMeasure μX R) = ∫⁻ p, f p ∂(rawMeasure μX R) from rfl, lintegral_rawMeasure hRm hf]
  have hterm : ∀ k : ℕ,
      (∫⁻ x in { x : X | k < R x }, (fun x ↦ if h : k < R x then f ⟨x, k, h⟩ else 0) x ∂μX) =
        if k < n then μX { x : X | k < R x }
        else if k = n then ∫⁻ x, ((R x - n : ℕ) : ℝ≥0∞) ∂μX else 0 := fun k ↦ by
    by_cases hkn : k < n
    · rw [setLIntegral_congr_fun (measurableSet_lt measurable_const hRm) (g := fun _ ↦ 1)
        fun x (hx : k < R x) ↦ by simp [f, hx, hkn.le, truncReturnTime_def, hkn.ne]]
      simp [hkn]
    · by_cases hkeq : k = n
      · subst hkeq
        rw [setLIntegral_congr_fun (measurableSet_lt measurable_const hRm)
          (g := fun x ↦ ((R x - k : ℕ) : ℝ≥0∞)) fun x (hx : k < R x) ↦ by
            simp only [f, hx, ↓reduceDIte, Set.indicator_of_mem (show (⟨x, k, hx⟩ :
              YoungTower R) ∈ truncSet R k by simp), truncReturnTime_def, true_and]
            split_ifs <;> [rfl; simp [show R x - k = 1 by omega]],
          ← lintegral_indicator (measurableSet_lt measurable_const hRm)]
        simp only [hkn, ↓reduceIte]; congr 1; ext x
        by_cases hx : k < R x <;> [simp [hx]; simp [hx, Nat.sub_eq_zero_of_le (not_lt.mp hx)]]
      · rw [setLIntegral_congr_fun (measurableSet_lt measurable_const hRm) (g := fun _ ↦ 0)
          fun x (hx : k < R x) ↦ by
            simp [f, hx, show (⟨x, k, hx⟩ : YoungTower R) ∉ truncSet R n by
              simp only [mem_truncSet_iff]; omega]]
        simp [hkn, hkeq]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
        have hk1 : n < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
        simp [not_lt.mpr hk1.le, hk1.ne'], Finset.sum_range_succ,
      show (∑ k ∈ Finset.range n, if k < n then μX { x : X | k < R x } else if k = n then
          ∫⁻ x, ((R x - n : ℕ) : ℝ≥0∞) ∂μX else 0) =
        ∑' k : ℕ, if k < n then μX { x : X | k < R x } else 0 by
        rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by simp [Finset.mem_range.not.mp hk]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk],
      show (if n < n then μX { x : X | n < R x } else if n = n then
          ∫⁻ x, ((R x - n : ℕ) : ℝ≥0∞) ∂μX else 0) = ∫⁻ x, ((R x - n : ℕ) : ℝ≥0∞) ∂μX by simp,
      lintegral_natCast_sub hRm n, ← tsum_add, ← rawMeasure_univ hRm,
      rawMeasure_apply hRm MeasurableSet.univ]
  refine tsum_congr fun k ↦ ?_
  by_cases hkn : k < n <;> [simp [hkn, Nat.not_le_of_gt hkn]; simp [hkn, not_lt.mp hkn]]

/-- Kac's formula for the truncated sub-tower `Δ_n`:
`∫ p, (truncReturnTime R n p : ℝ) ∂(truncMeasure μX R n) =
  ((measure μX R).real (truncSet R n))⁻¹`. -/
theorem integral_truncReturnTime {μX : Measure X} [IsProbabilityMeasure μX]
    {R : X → ℕ} (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x)
    (hInt : Integrable (fun x ↦ (R x : ℝ)) μX) (n : ℕ) :
    ∫ p, (truncReturnTime R n p : ℝ) ∂(truncMeasure μX R n) =
      ((measure μX R).real (truncSet R n))⁻¹ := by
  have : IsProbabilityMeasure (measure μX R) := isProbabilityMeasure_measure hRm hR hInt
  have hItop : ∫⁻ x, (R x : ℝ≥0∞) ∂μX ≠ ⊤ :=
    (lintegral_roof_eq_ofReal hInt ▸ ENNReal.ofReal_lt_top : ∫⁻ x, (R x : ℝ≥0∞) ∂μX < ⊤).ne
  have hlin_trunc : ∫⁻ p, (truncReturnTime R n p : ℝ≥0∞) ∂(truncMeasure μX R n) =
      (measure μX R (truncSet R n))⁻¹ := by
    rw [truncMeasure_def, lintegral_smul_measure, measure_def, Measure.restrict_smul,
      lintegral_smul_measure, lintegral_truncReturnTime_rawMeasure hRm n, smul_eq_mul, smul_eq_mul,
      ENNReal.inv_mul_cancel (lintegral_roof_ne_zero hR) hItop, mul_one]
  have hpos : 0 < measure μX R (truncSet R n) :=
    (by rw [measure_baseSet hRm hR]; exact ENNReal.inv_pos.mpr hItop :
      0 < measure μX R (baseSet R)).trans_le (measure_mono (baseSet_subset_truncSet R n))
  have hInt_rt : Integrable (fun p ↦ (truncReturnTime R n p : ℝ)) (truncMeasure μX R n) :=
    ⟨(measurable_from_top.comp (measurable_truncReturnTime hRm n)).aestronglyMeasurable, by
      simpa [HasFiniteIntegral, hlin_trunc] using ENNReal.inv_lt_top.mpr hpos⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hInt_rt
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
  simp only [ENNReal.ofReal_natCast, hlin_trunc] at hofReal
  have htoReal := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _), ENNReal.toReal_inv]
    at htoReal

/-- Moment inheritance on the truncated sub-tower `Δ_n`: if `R ∈ L^{1+β}(μX)`, then
`truncReturnTime R n ∈ L^{1+β}(truncMeasure μX R n)`. -/
theorem integrable_truncReturnTime_rpow {μX : Measure X}
    {R : X → ℕ} (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x) (n : ℕ) {β : ℝ}
    (hInt : Integrable (fun x ↦ (R x : ℝ) ^ (1 + β)) μX) :
    Integrable (fun p ↦ (truncReturnTime R n p : ℝ) ^ (1 + β)) (truncMeasure μX R n) := by
  by_cases hμ0 : measure μX R (truncSet R n) = 0
  · rw [truncMeasure_def, Measure.restrict_eq_zero.mpr hμ0, smul_zero]
    exact integrable_zero_measure
  refine ⟨((measurable_from_top.comp (measurable_truncReturnTime hRm n)).pow_const
    (1 + β)).aestronglyMeasurable, ?_⟩
  have hI0 : ∫⁻ x, (R x : ℝ≥0∞) ∂μX ≠ 0 := fun h0 ↦ hμ0 <| by
    rw [measure_def, smul_apply, smul_eq_mul, measure_mono_null (Set.subset_univ _)
      (by rw [rawMeasure_univ hRm, h0]), mul_zero]
  have hItop : ∫⁻ x, (R x : ℝ≥0∞) ∂μX ≠ ⊤ := fun ht ↦ hμ0 <| by simp [measure_def, ht]
  rw [HasFiniteIntegral, truncMeasure_def, measure_def, Measure.restrict_smul, smul_smul,
    lintegral_smul_measure]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hμ0))
    (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hI0))) ?_
  have hnorm : ∀ m : ℕ, ‖(m : ℝ) ^ (1 + β)‖ₑ = ENNReal.ofReal ((m : ℝ) ^ (1 + β)) := fun m ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  simp_rw [hnorm]
  by_cases hβ : 0 ≤ 1 + β
  · let g : YoungTower R → ℝ≥0∞ :=
      (truncSet R n).indicator fun p ↦ ENNReal.ofReal ((R p.baseProj : ℝ) ^ (1 + β))
    have hg : Measurable g := (ENNReal.measurable_ofReal.comp ((measurable_from_top.comp
      (hRm.comp measurable_baseProj)).pow_const (1 + β))).indicator (measurableSet_truncSet n)
    have hle : ∫⁻ p in truncSet R n,
          ENNReal.ofReal ((truncReturnTime R n p : ℝ) ^ (1 + β)) ∂(rawMeasure μX R) ≤
        ∫⁻ p, g p ∂(rawMeasure μX R) := by
      rw [lintegral_indicator (measurableSet_truncSet n)]
      exact setLIntegral_mono_ae' (measurableSet_truncSet n) (Eventually.of_forall fun p _ ↦
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast truncReturnTime_le_roof hR n p) hβ))
    refine hle.trans_lt ?_
    rw [lintegral_rawMeasure hRm hg]
    calc _ ≤ ∑' k : ℕ, if k ≤ n then ∫⁻ x, ENNReal.ofReal ((R x : ℝ) ^ (1 + β)) ∂μX else 0 :=
          tsum_le_tsum fun k ↦ by
            by_cases hkn : k ≤ n
            · rw [setLIntegral_congr_fun (measurableSet_lt measurable_const hRm)
                (g := fun x ↦ ENNReal.ofReal ((R x : ℝ) ^ (1 + β)))
                fun x (hx : k < R x) ↦ by simp [g, hx, hkn]]
              simpa [hkn] using setLIntegral_le_lintegral _ _
            · rw [setLIntegral_congr_fun (measurableSet_lt measurable_const hRm)
                (g := fun _ ↦ 0) fun x (hx : k < R x) ↦ by simp [g, hx, hkn]]
              simp [hkn]
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((R x : ℝ) ^ (1 + β)) ∂μX := by
          rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
              simp [show ¬ k ≤ n by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk],
            Finset.sum_congr rfl (g := fun _ ↦ ∫⁻ x, ENNReal.ofReal ((R x : ℝ) ^ (1 + β)) ∂μX)
              fun k hk ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]]
          simp
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n + 1)) (by
          simp_rw [← hnorm]; exact hInt.2)
  · refine (setLIntegral_mono_ae' (measurableSet_truncSet n) (Eventually.of_forall fun p _ ↦
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast one_le_truncReturnTime R n p) (not_le.mp hβ).le))).trans_lt ?_
    simp only [lintegral_const, one_mul, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter]
    exact (measure_mono (Set.subset_univ _)).trans_lt
      (by rw [rawMeasure_univ hRm]; exact lt_top_iff_ne_top.mpr hItop)

end YoungTower

end SubTowerMeasure

section Witnesses

namespace YoungTower

/-- Uniform probability measure on `Fin 2`. -/
noncomputable def finTwoUniformMeasure : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

lemma finTwoUniformMeasure_def : finTwoUniformMeasure = (2 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

instance isProbabilityMeasure_finTwoUniformMeasure : IsProbabilityMeasure finTwoUniformMeasure := by
  refine ⟨?_⟩; rw [finTwoUniformMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ]
  simpa using ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Roof function `i ↦ i.1 + 1` on `Fin 2` (taking values `1` and `2`). -/
def finTwoRoof (i : Fin 2) : ℕ := i.1 + 1

lemma finTwoRoof_ge_one (i : Fin 2) : 1 ≤ finTwoRoof i := by simp [finTwoRoof]

instance nontrivial_finTwoTower : Nontrivial (YoungTower finTwoRoof) :=
  ⟨⟨baseIncl finTwoRoof_ge_one 0, baseIncl finTwoRoof_ge_one 1, fun h ↦
    absurd (congrArg baseProj h) (by decide)⟩⟩

lemma measurePreserving_finTwoSwap :
    MeasurePreserving (Equiv.swap (0 : Fin 2) 1) finTwoUniformMeasure finTwoUniformMeasure := by
  refine (⟨measurable_of_finite _, Measure.ext fun S hS ↦ ?_⟩ :
      MeasurePreserving _ Measure.count Measure.count).smul_measure _
  rw [Measure.map_apply (measurable_of_finite _) hS, Measure.count_apply hS,
    Measure.count_apply ((measurable_of_finite _) hS),
    Set.encard_preimage_of_bijective (Equiv.swap (0 : Fin 2) 1).bijective S]

/-- The concrete two-point Young tower over `Fin 2` carries a canonical probability measure. -/
theorem isProbabilityMeasure_finTwoTower :
    IsProbabilityMeasure (measure finTwoUniformMeasure finTwoRoof) :=
  isProbabilityMeasure_measure (measurable_of_finite _) finTwoRoof_ge_one Integrable.of_finite

/-- The tower map over `Equiv.swap 0 1` on `Fin 2` preserves `YoungTower.measure`. -/
theorem measurePreserving_finTwoTower :
    MeasurePreserving (map (Equiv.swap (0 : Fin 2) 1) finTwoRoof_ge_one)
      (measure finTwoUniformMeasure finTwoRoof) (measure finTwoUniformMeasure finTwoRoof) :=
  measurePreserving_map measurePreserving_finTwoSwap (measurable_of_finite _) finTwoRoof_ge_one

/-- On the `Fin 2` witness with roof values `1, 2`, the base slice has measure `2 / 3`. -/
theorem measure_finTwoTower_baseSet :
    measure finTwoUniformMeasure finTwoRoof (baseSet finTwoRoof) = 2 / 3 := by
  have hlint : ∫⁻ i, (finTwoRoof i : ℝ≥0∞) ∂finTwoUniformMeasure = 3 / 2 := by
    rw [finTwoUniformMeasure_def, lintegral_smul_measure, lintegral_count, smul_eq_mul,
      tsum_fintype, Fin.sum_univ_two]
    simp only [finTwoRoof, Fin.val_zero, zero_add, Nat.cast_one, Fin.val_one, Nat.reduceAdd,
      Nat.cast_ofNat]
    norm_num; rw [div_eq_mul_inv, mul_comm]
  rw [measure_baseSet (measurable_of_finite _) finTwoRoof_ge_one, hlint,
    ENNReal.inv_div (by norm_num) (by norm_num)]

end YoungTower

end Witnesses

end PaperLib.Dynamics

end
