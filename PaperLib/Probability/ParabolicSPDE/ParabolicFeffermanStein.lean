module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic

/-!
# Parabolic Dyadic Fefferman–Stein and `(L², BMO) → Lᵖ` Interpolation

Develops the parabolic dyadic Calderón–Zygmund cubes, parabolic dyadic maximal and sharp maximal
functions, the parabolic dyadic Fefferman–Stein inequality for `L²` functions and all `p > 2` in
every spatial dimension `d : ℕ` (including `d = 0`), and a unified `(2, 2) + (∞, ∞)`
distributional Marcinkiewicz interpolation theorem for both linear and sublinear (reverse-triangle)
parabolic operators.

## Main declarations

* `ProbabilityTheory.parabolicDyadicIndex`, `ProbabilityTheory.parabolicCube`:
  parabolic dyadic cubes `[m₀ 2^{2k}, (m₀+1) 2^{2k}) × ∏ᵢ [mᵢ 2ᵏ, (mᵢ+1) 2ᵏ)` on
  `ℝ × EuclideanSpace ℝ (Fin d)` of volume `2^{(d + 2) k}`.
* `ProbabilityTheory.parabolicCZCubes`, `ProbabilityTheory.parabolicCZUnion`:
  maximal parabolic dyadic cubes with average exceeding `t`.
* `ProbabilityTheory.parabolicDyadicMaximal`, `ProbabilityTheory.parabolicSharpMaximal`:
  the parabolic dyadic maximal and sharp maximal functions.
* `ProbabilityTheory.lintegral_enorm_rpow_le_lintegral_parabolicSharpMaximal_rpow`:
  parabolic dyadic Fefferman–Stein inequality for `MemLp f 2 volume` and `2 < p`.
* `ProbabilityTheory.lintegral_rpow_le_of_sq_mul_meas_ofReal_lt_le`:
  distributional `(2, 2) + (∞, ∞)` Marcinkiewicz interpolation for `2 < p`.
* `ProbabilityTheory.lintegral_enorm_rpow_le_of_parabolic_l2_bmo`:
  packaged `L² + BMO_par ⇒ Lᵖ` (`2 < p`) estimate under an a.e. reverse-triangle splitting.
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem ofReal_sq_eq_rpow_two {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (t ^ 2) = ENNReal.ofReal t ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow ht 2, ENNReal.rpow_two]

section ParabolicCubes

/-- The position of the parabolic dyadic cube of level `k` containing `(t, x)`:
time coordinate `⌊t / 2^{2k}⌋` and spatial coordinates `⌊xᵢ / 2ᵏ⌋`. -/
noncomputable def parabolicDyadicIndex (d : ℕ) (k : ℤ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℤ × (Fin d → ℤ) :=
  (⌊z.1 / 2 ^ (2 * k)⌋, fun i => ⌊z.2 i / 2 ^ k⌋)

/-- The parabolic dyadic cube of level `k` at position `m = (mt, mx)`:
`[mt 2^{2k}, (mt + 1) 2^{2k}) × ∏ᵢ [mxᵢ 2ᵏ, (mxᵢ + 1) 2ᵏ)`. -/
def parabolicCube (d : ℕ) (k : ℤ) (m : ℤ × (Fin d → ℤ)) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {z | parabolicDyadicIndex d k z = m}

variable {d : ℕ} {j k : ℤ} {m m' : ℤ × (Fin d → ℤ)}
  {z w : ℝ × EuclideanSpace ℝ (Fin d)}

@[simp]
theorem mem_parabolicCube : z ∈ parabolicCube d k m ↔ parabolicDyadicIndex d k z = m :=
  Iff.rfl

theorem mem_parabolicCube_parabolicDyadicIndex (d : ℕ) (k : ℤ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    z ∈ parabolicCube d k (parabolicDyadicIndex d k z) :=
  mem_parabolicCube.2 rfl

/-- Explicit Cartesian product characterization of a parabolic dyadic cube. -/
theorem parabolicCube_eq_prod (d : ℕ) (k : ℤ) (m : ℤ × (Fin d → ℤ)) :
    parabolicCube d k m =
      Ico ((m.1 : ℝ) * 2 ^ (2 * k)) (((m.1 : ℝ) + 1) * 2 ^ (2 * k)) ×ˢ
        ((@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
          univ.pi fun i => Ico ((m.2 i : ℝ) * 2 ^ k) (((m.2 i : ℝ) + 1) * 2 ^ k)) := by
  have h2t : (0 : ℝ) < 2 ^ (2 * k) := zpow_pos two_pos (2 * k)
  have h2x : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  ext ⟨t, x⟩
  simp only [mem_parabolicCube, parabolicDyadicIndex, mem_prod, mem_Ico, mem_preimage, mem_univ_pi]
  rw [Prod.ext_iff, funext_iff]
  simp only [Int.floor_eq_iff, le_div_iff₀ h2t, div_lt_iff₀ h2t,
    le_div_iff₀ h2x, div_lt_iff₀ h2x]

theorem measurableSet_parabolicCube (d : ℕ) (k : ℤ) (m : ℤ × (Fin d → ℤ)) :
    MeasurableSet (parabolicCube d k m) := by
  rw [parabolicCube_eq_prod]
  refine measurableSet_Ico.prod ?_
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

/-- The parabolic dyadic index of level `k + 1` is obtained from level `k` by dividing the time
index by `4` and each spatial index by `2`. -/
theorem parabolicDyadicIndex_add_one (d : ℕ) (k : ℤ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    parabolicDyadicIndex d (k + 1) z =
      ((parabolicDyadicIndex d k z).1 / 4, fun i => (parabolicDyadicIndex d k z).2 i / 2) := by
  ext
  · simp only [parabolicDyadicIndex]
    have h4 : (2 : ℝ) ^ (2 * (k + 1)) = 2 ^ (2 * k) * (4 : ℕ) := by
      rw [mul_add, mul_one, zpow_add₀ two_ne_zero]
      norm_num
    rw [h4, ← div_div]
    exact_mod_cast Int.floor_div_natCast (z.1 / 2 ^ (2 * k)) 4
  · simp only [parabolicDyadicIndex]
    rw [zpow_add_one₀ two_ne_zero, ← div_div]
    exact_mod_cast Int.floor_div_natCast (z.2 _ / 2 ^ k) 2

theorem parabolicDyadicIndex_eq_of_le (hjk : j ≤ k)
    (h : parabolicDyadicIndex d j z = parabolicDyadicIndex d j w) :
    parabolicDyadicIndex d k z = parabolicDyadicIndex d k w := by
  induction k, hjk using Int.leInduction with
  | base => exact h
  | succ k _ ih => rw [parabolicDyadicIndex_add_one, parabolicDyadicIndex_add_one, ih]

theorem parabolicCube_subset_parabolicCube (hjk : j ≤ k) (hz : z ∈ parabolicCube d j m) :
    parabolicCube d j m ⊆ parabolicCube d k (parabolicDyadicIndex d k z) :=
  fun _ hw => parabolicDyadicIndex_eq_of_le hjk (hw.trans hz.symm)

theorem parabolicCube_nonempty (d : ℕ) (k : ℤ) (m : ℤ × (Fin d → ℤ)) :
    (parabolicCube d k m).Nonempty := by
  refine ⟨((m.1 : ℝ) * 2 ^ (2 * k), WithLp.toLp 2 fun i => (m.2 i : ℝ) * 2 ^ k), ?_⟩
  ext
  · simp only [parabolicDyadicIndex]
    rw [mul_div_cancel_right₀ _ (zpow_ne_zero (2 * k) two_ne_zero), Int.floor_intCast]
  · simp only [parabolicDyadicIndex]
    rw [mul_div_cancel_right₀ _ (zpow_ne_zero k two_ne_zero), Int.floor_intCast]

@[simp]
theorem disjoint_parabolicCube :
    Disjoint (parabolicCube d k m) (parabolicCube d k m') ↔ m ≠ m' := by
  refine ⟨fun h hm => ?_, fun h => Set.disjoint_left.2 fun _ hz hz' => h (hz.symm.trans hz')⟩
  subst hm
  exact (parabolicCube_nonempty d k m).ne_empty (disjoint_self.1 h)

theorem parabolicCube_subset_or_disjoint (hjk : j ≤ k) (m m' : ℤ × (Fin d → ℤ)) :
    parabolicCube d j m ⊆ parabolicCube d k m' ∨
      Disjoint (parabolicCube d j m) (parabolicCube d k m') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨z, hzj, hzk⟩
  rw [← mem_parabolicCube.1 hzk]
  exact parabolicCube_subset_parabolicCube hjk hzj

/-- Volume of a parabolic dyadic cube of level `k`: `(2ᵏ)^{d + 2}`. -/
theorem volume_parabolicCube (d : ℕ) (k : ℤ) (m : ℤ × (Fin d → ℤ)) :
    volume (parabolicCube d k m) = ENNReal.ofReal ((2 ^ k) ^ (d + 2)) := by
  rw [parabolicCube_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  have hspatial :
      volume ((@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        univ.pi fun i => Ico ((m.2 i : ℝ) * 2 ^ k) (((m.2 i : ℝ) + 1) * 2 ^ k)) =
      ENNReal.ofReal ((2 ^ k) ^ d) := by
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
    simp [Real.volume_pi_Ico, add_one_mul, ENNReal.ofReal_pow (zpow_nonneg zero_le_two k)]
  rw [hspatial, add_one_mul, add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul (zpow_nonneg zero_le_two (2 * k))]
  congr 1
  have h2t : (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 := by
    rw [two_mul, zpow_add₀ two_ne_zero, sq]
  rw [h2t, mul_comm, pow_add]

theorem volume_parabolicCube_pos (d : ℕ) (k : ℤ) (m : ℤ × (Fin d → ℤ)) :
    0 < volume (parabolicCube d k m) := by
  rw [volume_parabolicCube]
  exact ENNReal.ofReal_pos.2 (pow_pos (zpow_pos two_pos k) _)

theorem volume_parabolicCube_ne_top (d : ℕ) (k : ℤ) (m : ℤ × (Fin d → ℤ)) :
    volume (parabolicCube d k m) ≠ ∞ := by
  rw [volume_parabolicCube]
  exact ENNReal.ofReal_ne_top

/-- A parent parabolic dyadic cube has `2^{d + 2}` times the volume of its child. -/
theorem volume_parabolicCube_add_one (d : ℕ) (k : ℤ) (m m' : ℤ × (Fin d → ℤ)) :
    volume (parabolicCube d (k + 1) m') = 2 ^ (d + 2) * volume (parabolicCube d k m) := by
  rw [volume_parabolicCube, volume_parabolicCube, zpow_add_one₀ two_ne_zero, mul_pow, mul_comm,
    ENNReal.ofReal_mul (pow_nonneg zero_le_two _), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]

/-- The volume of parabolic dyadic cubes diverges to `∞` as `k → +∞`, for every `d : ℕ`. -/
theorem tendsto_volume_parabolicCube_atTop (d : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k : ℤ => volume (parabolicCube d k (parabolicDyadicIndex d k z)))
      atTop (𝓝 ∞) := by
  have hrew : (fun k : ℤ => volume (parabolicCube d k (parabolicDyadicIndex d k z))) =
      fun k : ℤ => ENNReal.ofReal ((2 ^ k) ^ (d + 2)) := by
    ext k
    exact volume_parabolicCube d k _
  rw [hrew]
  refine ENNReal.tendsto_ofReal_atTop.comp ?_
  have h1 : Tendsto (fun k : ℤ => (2 : ℝ) ^ k) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt b
    refine ⟨n, fun k hk => ?_⟩
    have hkn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ (n : ℤ) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
    exact hn.le.trans (hkn.trans (by simpa using h2))
  exact (tendsto_pow_atTop (Nat.succ_ne_zero _)).comp h1

/-- Two points in the same parabolic dyadic cube of level `k` are within `2^{2k}` in time and
within `2ᵏ` in every spatial coordinate. -/
theorem abs_sub_lt_of_mem_parabolicCube (hz : z ∈ parabolicCube d k m)
    (hw : w ∈ parabolicCube d k m) :
    |z.1 - w.1| < 2 ^ (2 * k) ∧ ∀ i : Fin d, |z.2 i - w.2 i| < 2 ^ k := by
  rw [parabolicCube_eq_prod] at hz hw
  refine ⟨?_, fun i => ?_⟩
  · have hzt := hz.1
    have hwt := hw.1
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hzt.1, hzt.2, hwt.1, hwt.2]
  · have hzx := hz.2 i (mem_univ i)
    have hwx := hw.2 i (mem_univ i)
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hzx.1, hzx.2, hwx.1, hwx.2]

/-- Two points in the same parabolic dyadic cube of level `k` have product distance bounded by
`max (2^{2k}) (√d · 2ᵏ)`. -/
theorem dist_le_of_mem_parabolicCube (hz : z ∈ parabolicCube d k m)
    (hw : w ∈ parabolicCube d k m) :
    dist z w ≤ max (2 ^ (2 * k)) (Real.sqrt d * 2 ^ k) := by
  obtain ⟨ht, hx⟩ := abs_sub_lt_of_mem_parabolicCube hz hw
  rw [Prod.dist_eq]
  refine max_le_max (by simpa [Real.dist_eq] using ht.le) ?_
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin d, dist (z.2 i) (w.2 i) ^ 2 ≤ (d : ℝ) * (2 ^ k) ^ 2 := by
    calc ∑ i : Fin d, dist (z.2 i) (w.2 i) ^ 2
        ≤ ∑ _i : Fin d, (2 ^ k) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.dist_eq, sq_le_sq₀ (abs_nonneg _) (zpow_nonneg zero_le_two k)]
          exact (hx i).le
      _ = (d : ℝ) * (2 ^ k) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, dist (z.2 i) (w.2 i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (2 ^ k) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * 2 ^ k := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (zpow_nonneg zero_le_two k)]

end ParabolicCubes

section ParabolicMaximalAndCZ

variable {d : ℕ}

/-- The parabolic dyadic maximal function of `g : ℝ × ℝ^d → ℝ≥0∞`. -/
noncomputable def parabolicDyadicMaximal (d : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ k : ℤ, ⨍⁻ w in parabolicCube d k (parabolicDyadicIndex d k z), g w ∂volume

theorem setLAverage_le_parabolicDyadicMaximal (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    {k : ℤ} {m : ℤ × (Fin d → ℤ)} {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ parabolicCube d k m) :
    ⨍⁻ w in parabolicCube d k m, g w ∂volume ≤ parabolicDyadicMaximal d g z := by
  have hm : parabolicDyadicIndex d k z = m := mem_parabolicCube.1 hz
  rw [← hm]
  exact le_iSup
    (fun k => ⨍⁻ w in parabolicCube d k (parabolicDyadicIndex d k z), g w ∂volume) k

theorem lt_parabolicDyadicMaximal_iff {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {t : ℝ≥0∞} :
    t < parabolicDyadicMaximal d g z ↔
      ∃ k : ℤ,
        t < ⨍⁻ w in parabolicCube d k (parabolicDyadicIndex d k z), g w ∂volume := by
  simp only [parabolicDyadicMaximal, lt_iSup_iff]

/-- Every function constant on each parabolic dyadic cube of a fixed level `k` is measurable. -/
private theorem measurable_of_parabolicCube_const (d : ℕ) (k : ℤ)
    (F : ℤ × (Fin d → ℤ) → ℝ≥0∞) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F (parabolicDyadicIndex d k z)) := by
  refine measurable_of_Ioi fun a => ?_
  have hpre :
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F (parabolicDyadicIndex d k z)) ⁻¹' Ioi a =
        ⋃ m ∈ {m : ℤ × (Fin d → ℤ) | a < F m}, parabolicCube d k m := by
    ext z
    simp [mem_parabolicCube]
  rw [hpre]
  exact MeasurableSet.biUnion (to_countable _) fun m _ => measurableSet_parabolicCube d k m

@[fun_prop]
theorem measurable_parabolicDyadicMaximal (d : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    Measurable (parabolicDyadicMaximal d g) :=
  Measurable.iSup fun k =>
    measurable_of_parabolicCube_const d k fun m => ⨍⁻ w in parabolicCube d k m, g w ∂volume

theorem parabolicDyadicMaximal_mono {g₁ g₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (h : ∀ w, g₁ w ≤ g₂ w) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    parabolicDyadicMaximal d g₁ z ≤ parabolicDyadicMaximal d g₂ z :=
  iSup_mono fun _ => setLAverage_mono_ae _ (.of_forall h)

theorem parabolicDyadicMaximal_add_le {g₁ g₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg₂ : AEMeasurable g₂ volume) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    parabolicDyadicMaximal d (fun w => g₁ w + g₂ w) z ≤
      parabolicDyadicMaximal d g₁ z + parabolicDyadicMaximal d g₂ z := by
  refine iSup_le fun k => ?_
  set Q := parabolicCube d k (parabolicDyadicIndex d k z)
  have hzQ : z ∈ Q := mem_parabolicCube_parabolicDyadicIndex d k z
  calc ⨍⁻ w in Q, (g₁ w + g₂ w) ∂volume
      = (∫⁻ w in Q, (g₁ w + g₂ w) ∂volume) / volume Q := setLAverage_eq _ _ _
    _ = ((∫⁻ w in Q, g₁ w ∂volume) + ∫⁻ w in Q, g₂ w ∂volume) / volume Q := by
        rw [lintegral_add_right' _ hg₂.restrict]
    _ = (⨍⁻ w in Q, g₁ w ∂volume) + ⨍⁻ w in Q, g₂ w ∂volume := by
        rw [ENNReal.add_div, setLAverage_eq, setLAverage_eq]
    _ ≤ parabolicDyadicMaximal d g₁ z + parabolicDyadicMaximal d g₂ z :=
        add_le_add (setLAverage_le_parabolicDyadicMaximal g₁ hzQ)
          (setLAverage_le_parabolicDyadicMaximal g₂ hzQ)

/-- The maximal parabolic dyadic cubes on which the average of `g` exceeds `t`. -/
def parabolicCZCubes (d : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (t : ℝ≥0∞) :
    Set (ℤ × (ℤ × (Fin d → ℤ))) :=
  {q | t < ⨍⁻ z in parabolicCube d q.1 q.2, g z ∂volume ∧
    ∀ j m, q.1 < j → parabolicCube d q.1 q.2 ⊆ parabolicCube d j m →
      ⨍⁻ z in parabolicCube d j m, g z ∂volume ≤ t}

/-- The union of the parabolic Calderón–Zygmund cubes of `g` at height `t`. -/
def parabolicCZUnion (d : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (t : ℝ≥0∞) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  ⋃ q ∈ parabolicCZCubes d g t, parabolicCube d q.1 q.2

theorem measurableSet_parabolicCZUnion (d : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (t : ℝ≥0∞) :
    MeasurableSet (parabolicCZUnion d g t) :=
  MeasurableSet.biUnion (to_countable _) fun q _ => measurableSet_parabolicCube d q.1 q.2

theorem mul_volume_lt_setLIntegral_of_mem_parabolicCZCubes
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {t : ℝ≥0∞}
    {q : ℤ × (ℤ × (Fin d → ℤ))} (hq : q ∈ parabolicCZCubes d g t) :
    t * volume (parabolicCube d q.1 q.2) < ∫⁻ z in parabolicCube d q.1 q.2, g z ∂volume := by
  have h := hq.1
  rwa [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (.inl (volume_parabolicCube_pos d _ _).ne')
    (.inl (volume_parabolicCube_ne_top d _ _))] at h

theorem pairwiseDisjoint_parabolicCZCubes (d : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (t : ℝ≥0∞) :
    (parabolicCZCubes d g t).PairwiseDisjoint fun q => parabolicCube d q.1 q.2 := by
  have key : ∀ q ∈ parabolicCZCubes d g t, ∀ q' ∈ parabolicCZCubes d g t, q.1 ≤ q'.1 →
      q ≠ q' → Disjoint (parabolicCube d q.1 q.2) (parabolicCube d q'.1 q'.2) := by
    intro q hq q' hq' hle hne
    refine (parabolicCube_subset_or_disjoint hle q.2 q'.2).resolve_left fun hsub => ?_
    rcases hle.lt_or_eq with hlt | heq
    · exact (hq'.1.trans_le (hq.2 _ _ hlt hsub)).false
    · obtain ⟨z, hz⟩ := parabolicCube_nonempty d q.1 q.2
      have hz' := mem_parabolicCube.1 (hsub hz)
      rw [← heq, mem_parabolicCube.1 hz] at hz'
      exact hne (Prod.ext heq hz')
  intro q hq q' hq' hne
  rcases le_total q.1 q'.1 with h | h
  · exact key q hq q' hq' h hne
  · exact (key q' hq' q hq h hne.symm).symm

theorem parabolicCube_subset_of_mem_parabolicCZCubes_of_le
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {t t' : ℝ≥0∞} (htt' : t ≤ t')
    {p q : ℤ × (ℤ × (Fin d → ℤ))} (hp : p ∈ parabolicCZCubes d g t')
    (hq : q ∈ parabolicCZCubes d g t)
    (hpq : (parabolicCube d p.1 p.2 ∩ parabolicCube d q.1 q.2).Nonempty) :
    parabolicCube d p.1 p.2 ⊆ parabolicCube d q.1 q.2 := by
  rcases le_or_gt p.1 q.1 with h | h
  · exact (parabolicCube_subset_or_disjoint h p.2 q.2).resolve_right
      (not_disjoint_iff_nonempty_inter.2 hpq)
  · rcases parabolicCube_subset_or_disjoint h.le q.2 p.2 with hsub | hdisj
    · exact absurd (hp.1.trans_le (hq.2 p.1 p.2 h hsub)) (not_lt.2 htt')
    · exact absurd hdisj.symm (not_disjoint_iff_nonempty_inter.2 hpq)

/-- Every parabolic dyadic cube on which the average of a square-integrable `g` exceeds `t > 0`
is contained in a maximal parabolic Calderón–Zygmund cube at height `t` (for all `d : ℕ`). -/
theorem exists_mem_parabolicCZCubes_of_lt_setLAverage
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : ∫⁻ z, g z ^ (2 : ℝ) ∂volume ≠ ∞)
    {t : ℝ≥0∞} (ht : t ≠ 0) {k : ℤ} {m : ℤ × (Fin d → ℤ)}
    (h : t < ⨍⁻ z in parabolicCube d k m, g z ∂volume) :
    ∃ q ∈ parabolicCZCubes d g t,
      k ≤ q.1 ∧ parabolicCube d k m ⊆ parabolicCube d q.1 q.2 := by
  obtain ⟨z, hz⟩ := parabolicCube_nonempty d k m
  let A : ℤ → ℝ≥0∞ := fun j =>
    ⨍⁻ w in parabolicCube d j (parabolicDyadicIndex d j z), g w ∂volume
  have ht2 : 0 < t ^ (2 : ℝ) := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 ht) zero_le_two
  have hsmall : ∀ᶠ j in atTop, A j < t := by
    have hlim : Tendsto
        (fun j : ℤ => (∫⁻ w, g w ^ (2 : ℝ) ∂volume) /
          volume (parabolicCube d j (parabolicDyadicIndex d j z))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div (tendsto_volume_parabolicCube_atTop d z) (.inr hg)
    filter_upwards [(tendsto_order.1 hlim).2 (t ^ (2 : ℝ)) ht2] with j hj
    set Qj := parabolicCube d j (parabolicDyadicIndex d j z)
    have hsq : (A j) ^ (2 : ℝ) < t ^ (2 : ℝ) := by
      calc (A j) ^ (2 : ℝ)
          ≤ ⨍⁻ w in Qj, g w ^ (2 : ℝ) ∂volume :=
            TauCeti.rpow_laverage_le_laverage_rpow (by norm_num)
        _ = (∫⁻ w in Qj, g w ^ (2 : ℝ) ∂volume) / volume Qj := setLAverage_eq _ _ _
        _ ≤ (∫⁻ w, g w ^ (2 : ℝ) ∂volume) / volume Qj :=
            ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _
        _ < t ^ (2 : ℝ) := hj
    exact (ENNReal.rpow_lt_rpow_iff zero_lt_two).1 hsq
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  obtain ⟨j₀, ⟨hkj₀, hj₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun j => k ≤ j ∧ t < A j)
    ⟨N, fun j hj => le_of_not_gt fun hNj => (hN j hNj.le).not_gt hj.2⟩
    ⟨k, le_rfl, by simpa [A, mem_parabolicCube.1 hz] using h⟩
  refine ⟨(j₀, parabolicDyadicIndex d j₀ z), ⟨hj₀, fun j m' hj hsub => ?_⟩, hkj₀,
    parabolicCube_subset_parabolicCube hkj₀ hz⟩
  have hm' : parabolicDyadicIndex d j z = m' :=
    mem_parabolicCube.1 (hsub (mem_parabolicCube_parabolicDyadicIndex d j₀ z))
  subst hm'
  exact le_of_not_gt fun hlt => (hmax j ⟨hkj₀.trans hj.le, hlt⟩).not_gt hj

theorem parabolicCZUnion_subset {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : ∫⁻ z, g z ^ (2 : ℝ) ∂volume ≠ ∞)
    {t t' : ℝ≥0∞} (ht : t ≠ 0) (htt' : t ≤ t') :
    parabolicCZUnion d g t' ⊆ parabolicCZUnion d g t := by
  simp only [parabolicCZUnion, iUnion_subset_iff]
  intro p hp z hz
  obtain ⟨q, hq, _, hsub⟩ :=
    exists_mem_parabolicCZCubes_of_lt_setLAverage hg ht (htt'.trans_lt hp.1)
  exact mem_biUnion hq (hsub hz)

/-- `L²` measure estimate on the parabolic Calderón–Zygmund union:
`t² |parabolicCZUnion g t| ≤ ∫⁻ g²`. -/
theorem sq_mul_volume_parabolicCZUnion_le (d : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (t : ℝ≥0∞) :
    t ^ (2 : ℝ) * volume (parabolicCZUnion d g t) ≤ ∫⁻ z, g z ^ (2 : ℝ) ∂volume := by
  have hdisj : Pairwise (Function.onFun Disjoint fun q : parabolicCZCubes d g t =>
      parabolicCube d q.1.1 q.1.2) :=
    fun q q' hne => pairwiseDisjoint_parabolicCZCubes d g t q.2 q'.2 (Subtype.coe_ne_coe.2 hne)
  have hmeas : ∀ q : parabolicCZCubes d g t, MeasurableSet (parabolicCube d q.1.1 q.1.2) :=
    fun q => measurableSet_parabolicCube d q.1.1 q.1.2
  have hunion : parabolicCZUnion d g t =
      ⋃ q : parabolicCZCubes d g t, parabolicCube d q.1.1 q.1.2 := by
    rw [parabolicCZUnion, biUnion_eq_iUnion]
  calc t ^ (2 : ℝ) * volume (parabolicCZUnion d g t)
      = ∑' q : parabolicCZCubes d g t, t ^ (2 : ℝ) * volume (parabolicCube d q.1.1 q.1.2) := by
        rw [hunion, measure_iUnion hdisj hmeas, ENNReal.tsum_mul_left]
    _ ≤ ∑' q : parabolicCZCubes d g t,
          ∫⁻ z in parabolicCube d q.1.1 q.1.2, g z ^ (2 : ℝ) ∂volume := by
        refine tsum_le_tsum fun q => ?_
        have hlt : t ^ (2 : ℝ) ≤
            ⨍⁻ z in parabolicCube d q.1.1 q.1.2, g z ^ (2 : ℝ) ∂volume :=
          (ENNReal.rpow_le_rpow q.2.1.le zero_le_two).trans
            (TauCeti.rpow_laverage_le_laverage_rpow (by norm_num))
        rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (.inl (volume_parabolicCube_pos d _ _).ne')
          (.inl (volume_parabolicCube_ne_top d _ _))] at hlt
        exact hlt
    _ = ∫⁻ z in parabolicCZUnion d g t, g z ^ (2 : ℝ) ∂volume := by
        rw [hunion, lintegral_iUnion hmeas hdisj]
    _ ≤ ∫⁻ z, g z ^ (2 : ℝ) ∂volume := setLIntegral_le_lintegral _ _

/-- **Weak type `(2, 2)` of the parabolic dyadic maximal function**, with constant `1`. -/
theorem sq_mul_volume_lt_parabolicDyadicMaximal_le (d : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (t : ℝ≥0∞) :
    t ^ (2 : ℝ) * volume {z | t < parabolicDyadicMaximal d g z} ≤
      ∫⁻ z, g z ^ (2 : ℝ) ∂volume := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [ENNReal.zero_rpow_of_pos zero_lt_two, zero_mul, zero_le]
  rcases eq_or_ne (∫⁻ z, g z ^ (2 : ℝ) ∂volume) ∞ with htop | hfin
  · rw [htop]; exact le_top
  refine le_trans ?_ (sq_mul_volume_parabolicCZUnion_le d g t)
  gcongr
  intro z hz
  obtain ⟨k, hk⟩ := lt_parabolicDyadicMaximal_iff.1 hz
  obtain ⟨q, hq, _, hsub⟩ := exists_mem_parabolicCZCubes_of_lt_setLAverage hfin ht hk
  exact mem_biUnion hq (hsub (mem_parabolicCube_parabolicDyadicIndex d k z))

/-- A continuous function is pointwise dominated by its parabolic dyadic maximal function. -/
private theorem enorm_le_parabolicDyadicMaximal_of_continuous
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖g z‖ₑ ≤ parabolicDyadicMaximal d (fun w => ‖g w‖ₑ) z := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεr : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hg.continuousAt ε hεr
  have hlim : Tendsto (fun n : ℕ => max ((2 : ℝ) ^ (2 * (-(n : ℤ))))
      (Real.sqrt d * (2 : ℝ) ^ (-(n : ℤ)))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
      have : (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) = fun n : ℕ => ((2 : ℝ)⁻¹) ^ n := by
        ext n; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [this]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (2 * (-(n : ℤ)))) atTop (𝓝 0) := by
      have : (fun n : ℕ => (2 : ℝ) ^ (2 * (-(n : ℤ)))) =
          fun n : ℕ => ((4 : ℝ)⁻¹) ^ n := by
        ext n
        rw [mul_neg, zpow_neg, show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, pow_mul, inv_pow]
        norm_num
      rw [this]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [mul_zero, max_self] using hpow2.max (tendsto_const_nhds.mul hpow)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 δ hδ).exists
  set k : ℤ := -(n : ℤ)
  set Q := parabolicCube d k (parabolicDyadicIndex d k z)
  have hclose : ∀ w ∈ Q, ‖g z‖ₑ ≤ ‖g w‖ₑ + (ε : ℝ≥0∞) := by
    intro w hw
    have hdist : dist w z < δ :=
      (dist_le_of_mem_parabolicCube hw (mem_parabolicCube_parabolicDyadicIndex d k z)).trans_lt hn
    have hdiff : ‖g z - g w‖ₑ ≤ (ε : ℝ≥0∞) := by
      have h1 : ‖g w - g z‖ < ε := by simpa [Real.dist_eq] using hball hdist
      rw [norm_sub_rev] at h1
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal h1.le
    calc ‖g z‖ₑ = ‖(g z - g w) + g w‖ₑ := by congr 1; abel
      _ ≤ ‖g z - g w‖ₑ + ‖g w‖ₑ := eNorm_add_le _ _
      _ ≤ (ε : ℝ≥0∞) + ‖g w‖ₑ := by gcongr
      _ = ‖g w‖ₑ + (ε : ℝ≥0∞) := add_comm _ _
  have hQ0 : volume Q ≠ 0 := (volume_parabolicCube_pos d k _).ne'
  have hQtop : volume Q ≠ ∞ := volume_parabolicCube_ne_top d k _
  calc ‖g z‖ₑ
      = ⨍⁻ _w in Q, ‖g z‖ₑ ∂volume := by
        rw [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right hQ0 hQtop]
    _ ≤ ⨍⁻ w in Q, (‖g w‖ₑ + (ε : ℝ≥0∞)) ∂volume :=
        laverage_mono_ae
          (ae_restrict_of_forall_mem (measurableSet_parabolicCube d k _) hclose)
    _ = (⨍⁻ w in Q, ‖g w‖ₑ ∂volume) + (ε : ℝ≥0∞) := by
        rw [setLAverage_eq, lintegral_add_right _ measurable_const, setLIntegral_const,
          ENNReal.add_div, ENNReal.mul_div_cancel_right hQ0 hQtop, ← setLAverage_eq]
    _ ≤ parabolicDyadicMaximal d (fun w => ‖g w‖ₑ) z + (ε : ℝ≥0∞) := by
        gcongr
        exact setLAverage_le_parabolicDyadicMaximal _ (mem_parabolicCube_parabolicDyadicIndex d k z)

/-- Every `L²` function on `ℝ × ℝ^d` is dominated a.e. by its parabolic dyadic maximal
function. -/
theorem ae_enorm_le_parabolicDyadicMaximal {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) :
    ∀ᵐ z ∂volume, ‖f z‖ₑ ≤ parabolicDyadicMaximal d (fun w => ‖f w‖ₑ) z := by
  set Mf := parabolicDyadicMaximal d (fun w => ‖f w‖ₑ)
  have hnull_eps : ∀ ε : ℝ, 0 < ε →
      volume {z | Mf z + 2 * ENNReal.ofReal ε < ‖f z‖ₑ} = 0 := by
    intro ε hε
    have hε20 : ENNReal.ofReal ε ^ (2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top).ne'
    have hε2top : ENNReal.ofReal ε ^ (2 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
    rw [zero_add]
    have hδr : 0 < (δ : ℝ) := NNReal.coe_pos.2 hδ
    set η : ℝ := Real.sqrt ((δ : ℝ) * ε ^ 2 / 2)
    have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
    obtain ⟨g, _, hfg, hg_cont, hg_mem⟩ :=
      hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 hη).ne'
    have hfg_meas : AEStronglyMeasurable (f - g) volume :=
      hf.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable
    have hsq_diff :
        ∫⁻ w, ‖f w - g w‖ₑ ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal (η ^ 2) := by
      have h1 : eLpNorm (f - g) 2 volume =
          (∫⁻ w, ‖f w - g w‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
        simpa [Pi.sub_apply] using
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top
            hfg_meas
      have h2 : ∫⁻ w, ‖f w - g w‖ₑ ^ (2 : ℝ) ∂volume =
          (eLpNorm (f - g) 2 volume) ^ (2 : ℝ) := by
        rw [h1, ← ENNReal.rpow_mul]; norm_num
      rw [h2, ofReal_sq_eq_rpow_two hη.le]
      exact ENNReal.rpow_le_rpow hfg zero_le_two
    have hsub :
        {z | Mf z + 2 * ENNReal.ofReal ε < ‖f z‖ₑ} ⊆
        {z | ENNReal.ofReal ε < ‖f z - g z‖ₑ} ∪
          {z | ENNReal.ofReal ε < parabolicDyadicMaximal d (fun w => ‖f w - g w‖ₑ) z} := by
      intro z hz
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      have hle_mg : parabolicDyadicMaximal d (fun w => ‖g w‖ₑ) z ≤
          Mf z + parabolicDyadicMaximal d (fun w => ‖f w - g w‖ₑ) z := by
        calc parabolicDyadicMaximal d (fun w => ‖g w‖ₑ) z
            ≤ parabolicDyadicMaximal d (fun w => ‖f w‖ₑ + ‖f w - g w‖ₑ) z := by
              refine parabolicDyadicMaximal_mono (fun w => ?_) z
              calc ‖g w‖ₑ = ‖f w - (f w - g w)‖ₑ := by congr 1; abel
                _ ≤ ‖f w‖ₑ + ‖f w - g w‖ₑ := eNorm_sub_le
          _ ≤ Mf z + parabolicDyadicMaximal d (fun w => ‖f w - g w‖ₑ) z :=
              parabolicDyadicMaximal_add_le hfg_meas.eNorm z
      have hfz : ‖f z‖ₑ ≤ Mf z + 2 * ENNReal.ofReal ε := by
        calc ‖f z‖ₑ = ‖(f z - g z) + g z‖ₑ := by congr 1; abel
          _ ≤ ‖f z - g z‖ₑ + ‖g z‖ₑ := eNorm_add_le _ _
          _ ≤ ENNReal.ofReal ε + parabolicDyadicMaximal d (fun w => ‖g w‖ₑ) z :=
              add_le_add hnot.1 (enorm_le_parabolicDyadicMaximal_of_continuous hg_cont z)
          _ ≤ ENNReal.ofReal ε +
                (Mf z + parabolicDyadicMaximal d (fun w => ‖f w - g w‖ₑ) z) := by
              gcongr
          _ ≤ ENNReal.ofReal ε + (Mf z + ENNReal.ofReal ε) := by gcongr; exact hnot.2
          _ = Mf z + 2 * ENNReal.ofReal ε := by ring
      exact hz.not_ge hfz
    have h1 : volume {z | ENNReal.ofReal ε < ‖f z - g z‖ₑ} ≤
        ENNReal.ofReal (η ^ 2) / ENNReal.ofReal ε ^ (2 : ℝ) := by
      rw [ENNReal.le_div_iff_mul_le (.inl hε20) (.inl hε2top), mul_comm]
      have hcheb : ENNReal.ofReal ε ^ (2 : ℝ) *
          volume {z | ENNReal.ofReal ε < ‖f z - g z‖ₑ} ≤
          ∫⁻ z, ‖f z - g z‖ₑ ^ (2 : ℝ) ∂volume := by
        calc ENNReal.ofReal ε ^ (2 : ℝ) * volume {z | ENNReal.ofReal ε < ‖f z - g z‖ₑ}
            ≤ ENNReal.ofReal ε ^ (2 : ℝ) *
                volume {z | ENNReal.ofReal ε ^ (2 : ℝ) ≤ ‖f z - g z‖ₑ ^ (2 : ℝ)} := by
              refine mul_le_mul_right (measure_mono fun z hz => ?_) _
              exact ENNReal.rpow_le_rpow hz.le zero_le_two
          _ ≤ ∫⁻ z, ‖f z - g z‖ₑ ^ (2 : ℝ) ∂volume :=
              mul_meas_ge_le_lintegral₀ (hfg_meas.eNorm.pow_const _) _
      exact hcheb.trans hsq_diff
    have h2 : volume {z | ENNReal.ofReal ε <
          parabolicDyadicMaximal d (fun w => ‖f w - g w‖ₑ) z} ≤
        ENNReal.ofReal (η ^ 2) / ENNReal.ofReal ε ^ (2 : ℝ) := by
      rw [ENNReal.le_div_iff_mul_le (.inl hε20) (.inl hε2top), mul_comm]
      exact (sq_mul_volume_lt_parabolicDyadicMaximal_le d _ _).trans hsq_diff
    calc volume {z | Mf z + 2 * ENNReal.ofReal ε < ‖f z‖ₑ}
        ≤ volume {z | ENNReal.ofReal ε < ‖f z - g z‖ₑ} +
            volume {z | ENNReal.ofReal ε <
              parabolicDyadicMaximal d (fun w => ‖f w - g w‖ₑ) z} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (η ^ 2) / ENNReal.ofReal ε ^ (2 : ℝ) +
            ENNReal.ofReal (η ^ 2) / ENNReal.ofReal ε ^ (2 : ℝ) := add_le_add h1 h2
      _ = (δ : ℝ≥0∞) := by
          have hη2 : η ^ 2 = (δ : ℝ) * ε ^ 2 / 2 := Real.sq_sqrt (by positivity)
          rw [hη2, ← ofReal_sq_eq_rpow_two hε.le, ← two_mul,
            div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul zero_le_two,
            show (2 : ℝ) * ((δ : ℝ) * ε ^ 2 / 2) = (δ : ℝ) * ε ^ 2 by ring,
            ENNReal.ofReal_mul (NNReal.coe_nonneg δ),
            ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 (sq_pos_of_pos hε)).ne'
              ENNReal.ofReal_ne_top,
            ENNReal.ofReal_coe_nnreal]
  rw [ae_iff]
  have hsub : {z | ¬ ‖f z‖ₑ ≤ Mf z} ⊆
      ⋃ n : ℕ, {z | Mf z + 2 * ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ‖f z‖ₑ} := by
    intro z hz
    simp only [mem_ofPred_eq, not_le] at hz
    have hMfin : Mf z ≠ ∞ := ne_top_of_lt hz
    have hlt_sub : 0 < ‖f z‖ₑ - Mf z := tsub_pos_of_lt hz
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (‖f z‖ₑ - Mf z).toReal)
    rcases eq_or_ne (‖f z‖ₑ) ∞ with htop | hfin
    · refine mem_iUnion.2 ⟨0, ?_⟩
      simp only [mem_ofPred_eq, htop]
      exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hMfin,
        ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
    · refine mem_iUnion.2 ⟨n, ?_⟩
      simp only [mem_ofPred_eq]
      have hdiff_pos : 0 < (‖f z‖ₑ - Mf z).toReal :=
        ENNReal.toReal_pos hlt_sub.ne' (ENNReal.sub_ne_top hfin)
      have h2lt : 2 * ENNReal.ofReal (1 / ((n : ℝ) + 1)) < ‖f z‖ₑ - Mf z := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (ENNReal.sub_ne_top hfin)]
        have hn1 : 2 / (‖f z‖ₑ - Mf z).toReal < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        rw [div_lt_iff₀ hdiff_pos] at hn1
        have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [mul_one_div, div_lt_iff₀ hposn]
        linarith
      exact lt_of_lt_of_eq (ENNReal.add_lt_add_left hMfin h2lt) (add_tsub_cancel_of_le hz.le)
  exact measure_mono_null hsub (measure_iUnion_null fun n => hnull_eps _ (by positivity))

end ParabolicMaximalAndCZ

section ParabolicSharpAndFeffermanStein

variable {d : ℕ}

/-- The parabolic dyadic sharp maximal function of `f : ℝ × ℝ^d → ℝ`: the supremum over all
parabolic dyadic cubes containing `z` of the mean oscillation `⨍⁻_Q ‖f - f_Q‖ₑ`. -/
noncomputable def parabolicSharpMaximal (d : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ k : ℤ, ⨍⁻ w in parabolicCube d k (parabolicDyadicIndex d k z),
    ‖f w - ⨍ u in parabolicCube d k (parabolicDyadicIndex d k z), f u ∂volume‖ₑ ∂volume

theorem setLAverage_enorm_sub_setAverage_le_parabolicSharpMaximal
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) {k : ℤ} {m : ℤ × (Fin d → ℤ)}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ parabolicCube d k m) :
    ⨍⁻ w in parabolicCube d k m,
        ‖f w - ⨍ u in parabolicCube d k m, f u ∂volume‖ₑ ∂volume ≤
      parabolicSharpMaximal d f z := by
  have hm : parabolicDyadicIndex d k z = m := mem_parabolicCube.1 hz
  rw [← hm]
  exact le_iSup (fun k =>
    ⨍⁻ w in parabolicCube d k (parabolicDyadicIndex d k z),
      ‖f w - ⨍ u in parabolicCube d k (parabolicDyadicIndex d k z), f u ∂volume‖ₑ ∂volume) k

theorem parabolicSharpMaximal_le {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} {a : ℝ≥0∞}
    (h : ∀ k : ℤ, ⨍⁻ w in parabolicCube d k (parabolicDyadicIndex d k z),
      ‖f w - ⨍ u in parabolicCube d k (parabolicDyadicIndex d k z),
        f u ∂volume‖ₑ ∂volume ≤ a) :
    parabolicSharpMaximal d f z ≤ a :=
  iSup_le h

@[fun_prop]
theorem measurable_parabolicSharpMaximal (d : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (parabolicSharpMaximal d f) :=
  Measurable.iSup fun k =>
    measurable_of_parabolicCube_const d k fun m =>
      ⨍⁻ w in parabolicCube d k m,
        ‖f w - ⨍ u in parabolicCube d k m, f u ∂volume‖ₑ ∂volume

/-- Reverse-triangle bound for the parabolic sharp maximal function: if `‖f - g‖ₑ ≤ u` a.e.,
then `f^{#,par} ≤ 2 M^{d,par}(u) + 2 g^{#,par}` everywhere. Works for both linear operators and
sublinear Hilbert-norm operators (square functions). -/
theorem parabolicSharpMaximal_le_two_mul_maximal_add
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hdiff : ∀ᵐ w ∂volume, ‖f w - g w‖ₑ ≤ u w)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    parabolicSharpMaximal d f z ≤
      2 * parabolicDyadicMaximal d u z + 2 * parabolicSharpMaximal d g z := by
  refine parabolicSharpMaximal_le fun k => ?_
  set Q := parabolicCube d k (parabolicDyadicIndex d k z)
  have hzQ : z ∈ Q := mem_parabolicCube_parabolicDyadicIndex d k z
  have hQfin : volume Q < ∞ := lt_top_iff_ne_top.2 (volume_parabolicCube_ne_top d k _)
  have hfi : IntegrableOn f Q volume := by
    have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin.ne
    exact (hf.restrict Q).integrable one_le_two
  set c : ℝ := ⨍ y in Q, g y ∂volume
  have hgc_meas : AEMeasurable (fun w => ‖g w - c‖ₑ) (volume.restrict Q) :=
    (hg.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.restrict
  calc ⨍⁻ w in Q, ‖f w - ⨍ y in Q, f y ∂volume‖ₑ ∂volume
      ≤ 2 * ⨍⁻ w in Q, ‖f w - c‖ₑ ∂volume :=
        TauCeti.setLAverage_enorm_sub_setAverage_le hfi c
    _ ≤ 2 * ⨍⁻ w in Q, (u w + ‖g w - c‖ₑ) ∂volume := by
        gcongr
        filter_upwards [hdiff] with w hw
        calc ‖f w - c‖ₑ = ‖(f w - g w) + (g w - c)‖ₑ := by congr 1; abel
          _ ≤ ‖f w - g w‖ₑ + ‖g w - c‖ₑ := eNorm_add_le _ _
          _ ≤ u w + ‖g w - c‖ₑ := by gcongr
    _ = 2 * ((⨍⁻ w in Q, u w ∂volume) + ⨍⁻ w in Q, ‖g w - c‖ₑ ∂volume) := by
        rw [setLAverage_eq, lintegral_add_right' _ hgc_meas, ENNReal.add_div,
          ← setLAverage_eq, ← setLAverage_eq]
    _ = 2 * (⨍⁻ w in Q, u w ∂volume) +
          2 * (⨍⁻ w in Q, ‖g w - c‖ₑ ∂volume) := mul_add _ _ _
    _ ≤ 2 * parabolicDyadicMaximal d u z + 2 * parabolicSharpMaximal d g z := by
        gcongr
        · exact setLAverage_le_parabolicDyadicMaximal u hzQ
        · exact setLAverage_enorm_sub_setAverage_le_parabolicSharpMaximal g hzQ

private theorem lintegral_enorm_sq_ne_top {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) :
    ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂volume ≠ ∞ := by
  have h1 :
      eLpNorm f 2 volume = (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
    simpa using
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable
  have h2 : ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂volume = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
    rw [h1, ← ENNReal.rpow_mul]; norm_num
  rw [h2]
  exact ENNReal.rpow_ne_top_of_nonneg zero_le_two hf.eLpNorm_lt_top.ne

private theorem volume_lt_enorm_le_volume_parabolicCZUnion
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume)
    {t : ℝ≥0∞} (ht : t ≠ 0) :
    volume {z | t < ‖f z‖ₑ} ≤ volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) t) := by
  refine measure_mono_ae ?_
  filter_upwards [ae_enorm_le_parabolicDyadicMaximal hf] with z hz (hzt : t < ‖f z‖ₑ)
  obtain ⟨k, hk⟩ := lt_parabolicDyadicMaximal_iff.1 (hzt.trans_le hz)
  obtain ⟨q, hq, _, hsub⟩ :=
    exists_mem_parabolicCZCubes_of_lt_setLAverage (lintegral_enorm_sq_ne_top hf) ht hk
  exact mem_biUnion hq (hsub (mem_parabolicCube_parabolicDyadicIndex d k z))

private theorem mul_volume_le_setLIntegral_enorm_sub_parabolic
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ≥0∞} (ht' : t ≠ ∞)
    {p : ℤ × (ℤ × (Fin d → ℤ))}
    (hp : p ∈ parabolicCZCubes d (fun z => ‖f z‖ₑ) (2 * t))
    {a : ℝ} (ha : ‖a‖ₑ ≤ t) :
    t * volume (parabolicCube d p.1 p.2) ≤
      ∫⁻ y in parabolicCube d p.1 p.2, ‖f y - a‖ₑ ∂volume := by
  set P := parabolicCube d p.1 p.2
  have hfin : t * volume P ≠ ∞ := ENNReal.mul_ne_top ht' (volume_parabolicCube_ne_top d _ _)
  refine ENNReal.le_of_add_le_add_right hfin ?_
  calc t * volume P + t * volume P = 2 * t * volume P := by ring
    _ ≤ ∫⁻ y in P, ‖f y‖ₑ ∂volume :=
        (mul_volume_lt_setLIntegral_of_mem_parabolicCZCubes hp).le
    _ ≤ ∫⁻ y in P, (‖f y - a‖ₑ + ‖a‖ₑ) ∂volume :=
        lintegral_mono fun y => by simpa using eNorm_add_le (f y - a) a
    _ = (∫⁻ y in P, ‖f y - a‖ₑ ∂volume) + ‖a‖ₑ * volume P := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ (∫⁻ y in P, ‖f y - a‖ₑ ∂volume) + t * volume P := by gcongr

private theorem mul_volume_parabolicCZUnion_two_mul_inter_le
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ≥0∞} (ht' : t ≠ ∞)
    {q : ℤ × (ℤ × (Fin d → ℤ))} (hq : q ∈ parabolicCZCubes d (fun z => ‖f z‖ₑ) t)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ parabolicCube d q.1 q.2) :
    t * volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t) ∩ parabolicCube d q.1 q.2) ≤
      2 ^ (d + 2) * parabolicSharpMaximal d f z * volume (parabolicCube d q.1 q.2) := by
  set Q := parabolicCube d q.1 q.2
  set Q' := parabolicCube d (q.1 + 1) (parabolicDyadicIndex d (q.1 + 1) z)
  have hQQ' : Q ⊆ Q' := parabolicCube_subset_parabolicCube (lt_add_one q.1).le hz
  set a : ℝ := ⨍ w in Q', f w ∂volume
  have ha : ‖a‖ₑ ≤ t := (TauCeti.enorm_setAverage_le_setLAverage _ _ _).trans
    (hq.2 _ _ (lt_add_one q.1) hQQ')
  have key : ∀ p ∈ parabolicCZCubes d (fun w => ‖f w‖ₑ) (2 * t),
      t * volume (parabolicCube d p.1 p.2 ∩ Q) ≤
        ∫⁻ y in parabolicCube d p.1 p.2 ∩ Q, ‖f y - a‖ₑ ∂volume := by
    intro p hp
    rcases (parabolicCube d p.1 p.2 ∩ Q).eq_empty_or_nonempty with hpQ | hpQ
    · simp [hpQ]
    rw [inter_eq_left.2 (parabolicCube_subset_of_mem_parabolicCZCubes_of_le
      (two_mul t ▸ le_self_add) hp hq hpQ)]
    exact mul_volume_le_setLIntegral_enorm_sub_parabolic ht' hp ha
  have hdisj : Pairwise (Function.onFun Disjoint fun p :
      parabolicCZCubes d (fun w => ‖f w‖ₑ) (2 * t) => parabolicCube d p.1.1 p.1.2 ∩ Q) :=
    fun p p' hne => (pairwiseDisjoint_parabolicCZCubes d _ _ p.2 p'.2
      (Subtype.coe_ne_coe.2 hne)).mono inter_subset_left inter_subset_left
  have hmeas : ∀ p : parabolicCZCubes d (fun w => ‖f w‖ₑ) (2 * t),
      MeasurableSet (parabolicCube d p.1.1 p.1.2 ∩ Q) :=
    fun p => (measurableSet_parabolicCube d _ _).inter (measurableSet_parabolicCube d _ _)
  have hunion : parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t) ∩ Q =
      ⋃ p : parabolicCZCubes d (fun w => ‖f w‖ₑ) (2 * t),
        parabolicCube d p.1.1 p.1.2 ∩ Q := by
    rw [parabolicCZUnion, biUnion_eq_iUnion, iUnion_inter]
  calc t * volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t) ∩ Q)
      = ∑' p : parabolicCZCubes d (fun w => ‖f w‖ₑ) (2 * t),
          t * volume (parabolicCube d p.1.1 p.1.2 ∩ Q) := by
        rw [hunion, measure_iUnion hdisj hmeas, ENNReal.tsum_mul_left]
    _ ≤ ∑' p : parabolicCZCubes d (fun w => ‖f w‖ₑ) (2 * t),
          ∫⁻ y in parabolicCube d p.1.1 p.1.2 ∩ Q, ‖f y - a‖ₑ ∂volume :=
        tsum_le_tsum fun p => key p.1 p.2
    _ = ∫⁻ y in ⋃ p : parabolicCZCubes d (fun w => ‖f w‖ₑ) (2 * t),
          parabolicCube d p.1.1 p.1.2 ∩ Q, ‖f y - a‖ₑ ∂volume :=
        (lintegral_iUnion hmeas hdisj _).symm
    _ ≤ ∫⁻ y in Q', ‖f y - a‖ₑ ∂volume :=
        lintegral_mono_set (iUnion_subset fun _ => inter_subset_right.trans hQQ')
    _ = volume Q' * ⨍⁻ y in Q', ‖f y - a‖ₑ ∂volume :=
        (measure_mul_setLAverage _ (volume_parabolicCube_ne_top d _ _)).symm
    _ ≤ volume Q' * parabolicSharpMaximal d f z := by
        gcongr
        exact setLAverage_enorm_sub_setAverage_le_parabolicSharpMaximal f (hQQ' hz)
    _ = 2 ^ (d + 2) * parabolicSharpMaximal d f z * volume Q := by
        rw [volume_parabolicCube_add_one d q.1 q.2]
        ring

private theorem volume_parabolicCZUnion_two_mul_le {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) (γ : ℝ≥0∞) :
    volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t)) ≤
      2 ^ (d + 2) * γ * volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) t) +
        volume {z | γ * t < parabolicSharpMaximal d f z} := by
  set S := {z | γ * t < parabolicSharpMaximal d f z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  set K : ℝ≥0∞ := 2 ^ (d + 2)
  have hcube : ∀ q ∈ parabolicCZCubes d (fun w => ‖f w‖ₑ) t,
      volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t) ∩ parabolicCube d q.1 q.2) ≤
        K * γ * volume (parabolicCube d q.1 q.2) + volume (parabolicCube d q.1 q.2 ∩ S) := by
    intro q hq
    by_cases hQS : parabolicCube d q.1 q.2 ⊆ S
    · rw [inter_eq_left.2 hQS]
      exact (measure_mono inter_subset_right).trans le_add_self
    obtain ⟨z, hzQ, hzS⟩ := not_subset.1 hQS
    have hle : t * volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t) ∩
          parabolicCube d q.1 q.2) ≤
        K * (γ * t) * volume (parabolicCube d q.1 q.2) := by
      refine (mul_volume_parabolicCZUnion_two_mul_inter_le ht' hq hzQ).trans ?_
      gcongr
      exact not_lt.1 hzS
    refine le_add_right ?_
    rw [show K * (γ * t) * volume (parabolicCube d q.1 q.2) =
      t * (K * γ * volume (parabolicCube d q.1 q.2)) by ring] at hle
    exact (ENNReal.mul_le_mul_iff_right ht ht').1 hle
  have hmeas : ∀ q : parabolicCZCubes d (fun w => ‖f w‖ₑ) t,
      MeasurableSet (parabolicCube d q.1.1 q.1.2) :=
    fun q => measurableSet_parabolicCube d _ _
  have hU : parabolicCZUnion d (fun w => ‖f w‖ₑ) t =
      ⋃ q : parabolicCZCubes d (fun w => ‖f w‖ₑ) t, parabolicCube d q.1.1 q.1.2 := by
    rw [parabolicCZUnion, biUnion_eq_iUnion]
  have hdisj : Pairwise (Function.onFun Disjoint fun q :
      parabolicCZCubes d (fun w => ‖f w‖ₑ) t => parabolicCube d q.1.1 q.1.2) :=
    fun q q' hne => pairwiseDisjoint_parabolicCZCubes d _ _ q.2 q'.2 (Subtype.coe_ne_coe.2 hne)
  have hsub : parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t) ⊆
      parabolicCZUnion d (fun w => ‖f w‖ₑ) t :=
    parabolicCZUnion_subset (lintegral_enorm_sq_ne_top hf) ht (two_mul t ▸ le_self_add)
  calc volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t))
      = volume (⋃ q : parabolicCZCubes d (fun w => ‖f w‖ₑ) t,
          parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t) ∩ parabolicCube d q.1.1 q.1.2) := by
        rw [← inter_iUnion, ← hU, inter_eq_left.2 hsub]
    _ = ∑' q : parabolicCZCubes d (fun w => ‖f w‖ₑ) t,
          volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (2 * t) ∩
            parabolicCube d q.1.1 q.1.2) :=
        measure_iUnion (fun q q' hne => (hdisj hne).mono inter_subset_right inter_subset_right)
          fun q => (measurableSet_parabolicCZUnion d _ _).inter (hmeas q)
    _ ≤ ∑' q : parabolicCZCubes d (fun w => ‖f w‖ₑ) t,
          (K * γ * volume (parabolicCube d q.1.1 q.1.2) +
            volume (parabolicCube d q.1.1 q.1.2 ∩ S)) :=
        tsum_le_tsum fun q => hcube q.1 q.2
    _ = K * γ * volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) t) +
          volume (⋃ q : parabolicCZCubes d (fun w => ‖f w‖ₑ) t,
            parabolicCube d q.1.1 q.1.2 ∩ S) := by
        rw [tsum_add, ENNReal.tsum_mul_left, hU, measure_iUnion hdisj hmeas,
          measure_iUnion (fun q q' hne => (hdisj hne).mono inter_subset_left inter_subset_left)
            fun q => (hmeas q).inter hS]
    _ ≤ K * γ * volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) t) + volume S := by
        gcongr
        exact iUnion_subset fun _ => inter_subset_right

private theorem setLIntegral_volume_parabolicCZUnion_mul_rpow_ne_top
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) {p : ℝ} (hp : 2 < p)
    {N : ℝ} (hN : 0 ≤ N) :
    ∫⁻ t in Ioo 0 N, volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (ENNReal.ofReal t)) *
        ENNReal.ofReal (t ^ (p - 1)) ≠ ∞ := by
  have hf2 : ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂volume ≠ ∞ := lintegral_enorm_sq_ne_top hf
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono'
    (g := fun t => (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂volume) * ENNReal.ofReal (t ^ (p - 3)))
    measurableSet_Ioo fun t ht => ?_)
  · rw [lintegral_const_mul' _ _ hf2, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hN]
    exact ENNReal.mul_ne_top hf2 ENNReal.ofReal_ne_top
  have hsplit : ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (t ^ (p - 3)) * ENNReal.ofReal t ^ (2 : ℝ) := by
    rw [← ofReal_sq_eq_rpow_two ht.1.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      ← Real.rpow_two, ← Real.rpow_add ht.1]
    ring_nf
  calc volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (ENNReal.ofReal t)) *
          ENNReal.ofReal (t ^ (p - 1))
      = ENNReal.ofReal (t ^ (p - 3)) *
          (ENNReal.ofReal t ^ (2 : ℝ) *
            volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (ENNReal.ofReal t))) := by
        rw [hsplit]; ring
    _ ≤ ENNReal.ofReal (t ^ (p - 3)) * ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂volume := by
        gcongr
        exact sq_mul_volume_parabolicCZUnion_le d _ _
    _ = (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂volume) * ENNReal.ofReal (t ^ (p - 3)) :=
        mul_comm _ _

private theorem ofReal_two_rpow_mul_two_pow_parabolic (d : ℕ) (p : ℝ) :
    ENNReal.ofReal (2 ^ p) * (2 ^ (d + 2) * ENNReal.ofReal (2 ^ (-(p + d + 3)))) = 2⁻¹ := by
  have h2 : (2 : ℝ) ^ p * (2 ^ (d + 2) * 2 ^ (-(p + d + 3))) = 2⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      ← Real.rpow_neg_one]
    congr 1
    push_cast
    ring
  have hK : (2 : ℝ≥0∞) ^ (d + 2) = ENNReal.ofReal (2 ^ (d + 2)) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [hK, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h2,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- Constant in the parabolic dyadic Fefferman–Stein inequality for dimension `d` and `p`. -/
noncomputable def parabolicFeffermanSteinConst (d : ℕ) (p : ℝ) : ℝ :=
  2 ^ (p + 1) * 2 ^ ((p + d + 3) * p)

theorem parabolicFeffermanSteinConst_pos (d : ℕ) (p : ℝ) :
    0 < parabolicFeffermanSteinConst d p := by
  unfold parabolicFeffermanSteinConst
  positivity

/-- **Parabolic dyadic Fefferman–Stein inequality**: for every `d : ℕ` (including `d = 0`),
`2 < p`, and `f ∈ L²(ℝ × ℝ^d)`,
`∫⁻ ‖f‖ₑ ^ p ≤ parabolicFeffermanSteinConst d p * ∫⁻ (f^{#,par}) ^ p`. -/
theorem lintegral_enorm_rpow_le_lintegral_parabolicSharpMaximal_rpow
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) {p : ℝ} (hp : 2 < p) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (parabolicFeffermanSteinConst d p) *
        ∫⁻ z, parabolicSharpMaximal d f z ^ p ∂volume := by
  have hp0 : 0 < p := by linarith
  set f' := parabolicSharpMaximal d f
  set m : ℝ → ℝ≥0∞ :=
    fun t => volume (parabolicCZUnion d (fun w => ‖f w‖ₑ) (ENNReal.ofReal t))
  set σ : ℝ → ℝ≥0∞ := fun t => volume {z | ENNReal.ofReal t < f' z}
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1))
  set J := ∫⁻ t in Ioi (0 : ℝ), σ t * w t
  set γ : ℝ := 2 ^ (-(p + d + 3))
  have hγ : 0 < γ := by positivity
  set K : ℝ≥0∞ := 2 ^ (d + 2)
  have hσ : Antitone σ := fun s t hst => measure_mono fun z (hz : ENNReal.ofReal t < f' z) =>
    (ENNReal.ofReal_le_ofReal hst).trans_lt hz
  have hlevel : ∀ s : ℝ, 0 < s → m (2 * s) ≤ K * ENNReal.ofReal γ * m s + σ (γ * s) := by
    intro s hs
    have h := volume_parabolicCZUnion_two_mul_le hf (ENNReal.ofReal_pos.2 hs).ne'
      ENNReal.ofReal_ne_top (ENNReal.ofReal γ)
    simp only [m, σ, f', K]
    rwa [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul hγ.le]
  have hJ : ∫⁻ s in Ioi (0 : ℝ), σ (γ * s) * w s = ENNReal.ofReal (γ ^ (-p)) * J := by
    rw [TauCeti.setLIntegral_comp_mul_left_mul_rpow σ hγ measurableSet_Ioi (S := Ioi 0)
      (fun s => (mul_pos_iff_of_pos_left hγ).symm) Ioi_subset_Ici_self, sub_add_cancel]
  have hconst : ENNReal.ofReal (2 ^ p) * (K * ENNReal.ofReal γ) = 2⁻¹ :=
    ofReal_two_rpow_mul_two_pow_parabolic d p
  have htrunc : ∀ N : ℕ, ∫⁻ t in Ioo 0 (N : ℝ), m t * w t ≤
      2 * (ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J)) := by
    intro N
    set IN := ∫⁻ t in Ioo 0 (N : ℝ), m t * w t
    have hstep : IN ≤ 2⁻¹ * IN + ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J) :=
      TauCeti.setLIntegral_Ioo_mul_rpow_le_inv_two_mul_add hγ N.cast_nonneg hσ.measurable
        hlevel hJ hconst
    have hhalf : 2⁻¹ * IN ≠ ∞ :=
      ENNReal.mul_ne_top (by simp)
        (setLIntegral_volume_parabolicCZUnion_mul_rpow_ne_top hf hp N.cast_nonneg)
    have hsum : 2⁻¹ * IN + 2⁻¹ * IN ≤
        2⁻¹ * IN + ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J) := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact hstep
    calc IN = 2 * (2⁻¹ * IN) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.le_of_add_le_add_left hhalf hsum)
  have hIoi : Ioi (0 : ℝ) = ⋃ N : ℕ, Ioo 0 (N : ℝ) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht => (exists_nat_gt t).imp fun N hN => ⟨ht, hN⟩, fun ⟨_, ht, _⟩ => ht⟩
  have hdir : Directed (· ⊆ ·) fun N : ℕ => Ioo (0 : ℝ) N :=
    Monotone.directed_le fun _ _ h => Ioo_subset_Ioo_right (by exact_mod_cast h)
  calc ∫⁻ z, ‖f z‖ₑ ^ p ∂volume
      = ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ), volume {z | ENNReal.ofReal t < ‖f z‖ₑ} * w t :=
        TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume
          hf.aestronglyMeasurable.eNorm hp0
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), m t * w t := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
        gcongr
        exact volume_lt_enorm_le_volume_parabolicCZUnion hf (ENNReal.ofReal_pos.2 ht).ne'
    _ ≤ ENNReal.ofReal p * (2 * (ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J))) := by
        rw [hIoi, setLIntegral_iUnion_of_directed _ hdir]
        gcongr
        exact iSup_le htrunc
    _ = ENNReal.ofReal (parabolicFeffermanSteinConst d p) * ∫⁻ z, f' z ^ p ∂volume := by
        rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume
          (measurable_parabolicSharpMaximal d f).aemeasurable hp0, parabolicFeffermanSteinConst]
        have hγp : γ ^ (-p) = 2 ^ ((p + d + 3) * p) := by
          rw [← Real.rpow_mul zero_le_two]
          ring_nf
        have h2p : (2 : ℝ) ^ (p + 1) = 2 * 2 ^ p := by
          rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
        rw [hγp, h2p, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_ofNat]
        ring

end ParabolicSharpAndFeffermanStein

section Interpolation

/-- **Distributional `(2, 2) + (∞, ∞)` Marcinkiewicz interpolation**:
if for every `t > 0`, `t² ν {u > t} ≤ A * ∫⁻_{f > c t} f² ∂μ`, then for every `p > 2`,
`∫⁻ u^p ∂ν ≤ (p * c^{2 - p} / (p - 2)) * A * ∫⁻ f^p ∂μ`. -/
theorem lintegral_rpow_le_of_sq_mul_meas_ofReal_lt_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → ℝ≥0∞} {u : β → ℝ≥0∞} {p c : ℝ} {A : ℝ≥0∞}
    (hf : AEMeasurable f μ) (hu : AEMeasurable u ν) (hp : 2 < p) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → ENNReal.ofReal (t ^ 2) * ν {y | ENNReal.ofReal t < u y} ≤
      A * ∫⁻ x in {x | ENNReal.ofReal (c * t) < f x}, f x ^ (2 : ℝ) ∂μ) :
    ∫⁻ y, u y ^ p ∂ν ≤
      ENNReal.ofReal (p * c ^ (2 - p) / (p - 2)) * A * ∫⁻ x, f x ^ p ∂μ := by
  have hq : 1 < p / 2 := by linarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hstep := TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le
    (f := fun x => f x ^ (2 : ℝ)) (u := fun y => u y ^ (2 : ℝ))
    (p := p / 2) (c := c ^ 2) (A := A)
    (hf.pow_const 2) (hu.pow_const 2) hq hc2 fun s hs => ?_
  · have hpow_u : (fun y => (u y ^ (2 : ℝ)) ^ (p / 2)) = fun y => u y ^ p := by
      ext y; rw [← ENNReal.rpow_mul]; ring_nf
    have hpow_f : (fun x => (f x ^ (2 : ℝ)) ^ (p / 2)) = fun x => f x ^ p := by
      ext x; rw [← ENNReal.rpow_mul]; ring_nf
    have hconst : p / 2 * (c ^ 2) ^ (1 - p / 2) / (p / 2 - 1) = p * c ^ (2 - p) / (p - 2) := by
      have hc2pow : (c ^ 2) ^ (1 - p / 2) = c ^ (2 - p) := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
        congr 1; push_cast; ring
      rw [hc2pow]
      have hp2 : p - 2 ≠ 0 := by linarith
      have hp2' : p / 2 - 1 ≠ 0 := by linarith
      field_simp
    simpa only [hpow_u, hpow_f, hconst] using hstep
  · set t := Real.sqrt s
    have ht : 0 < t := Real.sqrt_pos.2 hs
    have htsq : t ^ 2 = s := Real.sq_sqrt hs.le
    have hset_u : {y | ENNReal.ofReal s < u y ^ (2 : ℝ)} = {y | ENNReal.ofReal t < u y} := by
      ext y
      simp only [mem_ofPred_eq]
      rw [← htsq, ofReal_sq_eq_rpow_two ht.le]
      exact ENNReal.rpow_lt_rpow_iff zero_lt_two
    have hset_f : {x | ENNReal.ofReal (c ^ 2 * s) < f x ^ (2 : ℝ)} =
        {x | ENNReal.ofReal (c * t) < f x} := by
      ext x
      simp only [mem_ofPred_eq]
      have hct : c ^ 2 * s = (c * t) ^ 2 := by rw [← htsq]; ring
      rw [hct, ofReal_sq_eq_rpow_two (mul_pos hc ht).le]
      exact ENNReal.rpow_lt_rpow_iff zero_lt_two
    rw [hset_u, hset_f, ← htsq]
    exact h t ht

/-- Constant in the `(L², BMO_par) → Lᵖ` Marcinkiewicz step (`p > 2`). -/
noncomputable def parabolicMarcinkiewiczConst (p A B : ℝ) : ℝ :=
  p * (1 / (4 * B + 1)) ^ (2 - p) / (p - 2) * (16 * A ^ 2)

theorem parabolicMarcinkiewiczConst_pos {p A B : ℝ} (hp : 2 < p) (hA : 0 < A) (hB : 0 ≤ B) :
    0 < parabolicMarcinkiewiczConst p A B := by
  unfold parabolicMarcinkiewiczConst
  have h1 : 0 < 4 * B + 1 := by linarith
  have h2 : 0 < p - 2 := by linarith
  positivity

/-- **Unified `L² + BMO_par ⇒ Lᵖ` (`p > 2`) estimate** for both linear and sublinear
(reverse-triangle) parabolic operators on `ℝ × ℝ^d` (all `d : ℕ`). -/
theorem lintegral_enorm_rpow_le_of_parabolic_l2_bmo {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {size : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {p A B : ℝ} (hp : 2 < p) (hB : 0 ≤ B)
    (hf : MemLp f 2 volume) (hsize : AEMeasurable size volume)
    (hsplit : ∀ lam : ℝ, 0 < lam →
      ∃ f₁ f₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        MemLp f₁ 2 volume ∧ MemLp f₂ 2 volume ∧
        (∀ᵐ z ∂volume, ‖f z - f₂ z‖ₑ ≤ ‖f₁ z‖ₑ) ∧
        (∫⁻ z, ‖f₁ z‖ₑ ^ (2 : ℝ) ∂volume ≤
          ENNReal.ofReal (A ^ 2) *
            ∫⁻ z in {z | ENNReal.ofReal lam < size z}, size z ^ (2 : ℝ) ∂volume) ∧
        (∀ z, parabolicSharpMaximal d f₂ z ≤ ENNReal.ofReal (B * lam))) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (parabolicFeffermanSteinConst d p * parabolicMarcinkiewiczConst p A B) *
        ∫⁻ z, size z ^ p ∂volume := by
  set c : ℝ := 1 / (4 * B + 1)
  have hc : 0 < c := by positivity
  have h2Bc : 2 * B * c ≤ 1 / 2 := by
    have hden : 0 < 4 * B + 1 := by linarith
    rw [show 2 * B * c = (2 * B) / (4 * B + 1) by simp [c]; ring, div_le_div_iff₀ hden two_pos]
    linarith
  have hdist : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ 2) * volume {z | ENNReal.ofReal t < parabolicSharpMaximal d f z} ≤
        ENNReal.ofReal (16 * A ^ 2) *
          ∫⁻ z in {z | ENNReal.ofReal (c * t) < size z}, size z ^ (2 : ℝ) ∂volume := by
    intro t ht
    obtain ⟨f₁, f₂, hf₁, hf₂, hdiff, hl2, hbmo⟩ := hsplit (c * t) (mul_pos hc ht)
    have hsub : {z | ENNReal.ofReal t < parabolicSharpMaximal d f z} ⊆
        {z | ENNReal.ofReal (t / 4) < parabolicDyadicMaximal d (fun w => ‖f₁ w‖ₑ) z} := by
      intro z hz
      by_contra hnot
      simp only [mem_ofPred_eq, not_lt] at hnot hz ⊢
      have hle : parabolicSharpMaximal d f z ≤ ENNReal.ofReal t := by
        calc parabolicSharpMaximal d f z
            ≤ 2 * parabolicDyadicMaximal d (fun w => ‖f₁ w‖ₑ) z +
                2 * parabolicSharpMaximal d f₂ z :=
              parabolicSharpMaximal_le_two_mul_maximal_add hf hf₂ hdiff z
          _ ≤ 2 * ENNReal.ofReal (t / 4) + 2 * ENNReal.ofReal (B * (c * t)) :=
              add_le_add (mul_le_mul_right hnot 2) (mul_le_mul_right (hbmo z) 2)
          _ = ENNReal.ofReal (2 * (t / 4) + 2 * (B * (c * t))) := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
          _ ≤ ENNReal.ofReal t := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 : 2 * (B * (c * t)) = (2 * B * c) * t := by ring
              nlinarith
      exact hz.not_ge hle
    have h16 : ENNReal.ofReal (t ^ 2) = 16 * ENNReal.ofReal (t / 4) ^ (2 : ℝ) := by
      rw [← ofReal_sq_eq_rpow_two (by positivity),
        show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    calc ENNReal.ofReal (t ^ 2) * volume {z | ENNReal.ofReal t < parabolicSharpMaximal d f z}
        ≤ 16 * (ENNReal.ofReal (t / 4) ^ (2 : ℝ) *
            volume {z | ENNReal.ofReal (t / 4) <
              parabolicDyadicMaximal d (fun w => ‖f₁ w‖ₑ) z}) := by
          rw [h16, mul_assoc]
          exact mul_le_mul_right (mul_le_mul_right (measure_mono hsub) _) 16
      _ ≤ 16 * ∫⁻ z, ‖f₁ z‖ₑ ^ (2 : ℝ) ∂volume :=
          mul_le_mul_right (sq_mul_volume_lt_parabolicDyadicMaximal_le d _ _) 16
      _ ≤ 16 * (ENNReal.ofReal (A ^ 2) *
            ∫⁻ z in {z | ENNReal.ofReal (c * t) < size z}, size z ^ (2 : ℝ) ∂volume) :=
          mul_le_mul_right hl2 16
      _ = ENNReal.ofReal (16 * A ^ 2) *
            ∫⁻ z in {z | ENNReal.ofReal (c * t) < size z}, size z ^ (2 : ℝ) ∂volume := by
          rw [← mul_assoc, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
  have hsharp := lintegral_rpow_le_of_sq_mul_meas_ofReal_lt_le hsize
    (measurable_parabolicSharpMaximal d f).aemeasurable hp hc hdist
  have hmarc_nn : 0 ≤ parabolicMarcinkiewiczConst p A B := by
    unfold parabolicMarcinkiewiczConst
    have hp2 : 0 < p - 2 := by linarith
    positivity
  calc ∫⁻ z, ‖f z‖ₑ ^ p ∂volume
      ≤ ENNReal.ofReal (parabolicFeffermanSteinConst d p) *
          ∫⁻ z, parabolicSharpMaximal d f z ^ p ∂volume :=
        lintegral_enorm_rpow_le_lintegral_parabolicSharpMaximal_rpow hf hp
    _ ≤ ENNReal.ofReal (parabolicFeffermanSteinConst d p) *
          (ENNReal.ofReal (p * c ^ (2 - p) / (p - 2)) * ENNReal.ofReal (16 * A ^ 2) *
            ∫⁻ z, size z ^ p ∂volume) := by gcongr
    _ = ENNReal.ofReal (parabolicFeffermanSteinConst d p * parabolicMarcinkiewiczConst p A B) *
          ∫⁻ z, size z ^ p ∂volume := by
        have hpos1 : 0 ≤ p * c ^ (2 - p) / (p - 2) := by
          have : 0 < p - 2 := by linarith
          positivity
        have hprod :
            ENNReal.ofReal (parabolicFeffermanSteinConst d p) *
              (ENNReal.ofReal (p * c ^ (2 - p) / (p - 2)) * ENNReal.ofReal (16 * A ^ 2)) =
            ENNReal.ofReal
              (parabolicFeffermanSteinConst d p * parabolicMarcinkiewiczConst p A B) := by
          rw [← ENNReal.ofReal_mul hpos1,
            ← ENNReal.ofReal_mul (parabolicFeffermanSteinConst_pos d p).le,
            parabolicMarcinkiewiczConst]
        rw [← mul_assoc, hprod]

end Interpolation

end ProbabilityTheory
