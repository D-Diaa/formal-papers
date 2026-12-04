module

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Taibleson–Weiss Hardy Molecules and Calderón–Zygmund Decay Bounds

This module develops `(1, 2, ε)`-Hardy molecules on finite-dimensional real inner product spaces
`V` and proves their fundamental `L¹`, `H¹_mol`–`BMO` duality pairing, and Calderón–Zygmund
weighted `L²` decay estimates.

## Main declarations

* `Analysis.CarlesonHardyInterop.IsHardyMoleculeAt`,
  `Analysis.CarlesonHardyInterop.IsHardyMolecule`: Taibleson–Weiss `(1, 2, ε)`-Hardy molecules with
  center `c : V`, scale `r > 0`, decay `ε > 0`, and molecular constant `M : ℝ≥0`.
* `Analysis.CarlesonHardyInterop.isHardyMoleculeAt_of_isBallHardyAtom`: embedding of `(1, 2)`-Hardy
  atoms into `(1, 2, ε)`-Hardy molecules for every `ε > 0`.
* `Analysis.CarlesonHardyInterop.IsHardyMoleculeAt.lintegral_enorm_le`: uniform `L¹` integrability
  bound `∫⁻ x, ‖m x‖ₑ ≤ C(V, ε) * M` for `(1, 2, ε)`-Hardy molecules.
* `Analysis.CarlesonHardyInterop.exists_enorm_integral_mul_le_bmoSeminorm_of_isHardyMolecule`,
  `Analysis.CarlesonHardyInterop.IsHardyMoleculeAt.integrable_mul_of_memBMO`: `H¹_mol`–`BMO`
  duality pairing bound on `EuclideanSpace ℝ ι` via dyadic annular decomposition and
  John–Nirenberg.
* `Analysis.CarlesonHardyInterop.calderonZygmund_atom_pointwise_decay`,
  `Analysis.CarlesonHardyInterop.calderonZygmund_atom_weighted_decay`: off-support pointwise decay
  and Taibleson–Weiss weighted `L²` concentration bounds for Calderón–Zygmund operators applied to
  `(1, 2)`-Hardy atoms.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Analysis.CarlesonHardyInterop

section HardyMolecule

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map `m : V → G` is a `(1, 2, ε)`-**Hardy molecule** centered at `(c, r)` (`c : V`, `r > 0`)
with decay exponent `ε > 0` and molecular bound `M : ℝ≥0` if `m ∈ L¹(V; G)` has zero integral and
satisfies the Taibleson–Weiss weighted `L²` concentration estimate
`∫⁻ x, ‖m x‖ₑ ^ 2 * ENNReal.ofReal ((1 + dist x c / r) ^ (finrank ℝ V + 2 * ε)) ≤`
`M ^ 2 * (volume (ball c r))⁻¹`. -/
@[expose] def IsHardyMoleculeAt (c : V) (r ε : ℝ) (M : ℝ≥0) (m : V → G) : Prop :=
  Integrable m (volume : Measure V) ∧ 0 < r ∧ 0 < ε ∧ ∫ x, m x = 0 ∧
    ∫⁻ x, ‖m x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε)) ≤
      (M : ℝ≥0∞) ^ 2 * ((volume : Measure V) (Metric.ball c r))⁻¹

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.IsHardyMoleculeAt`. -/
theorem isHardyMoleculeAt_def (c : V) (r ε : ℝ) (M : ℝ≥0) (m : V → G) :
    IsHardyMoleculeAt c r ε M m =
      (Integrable m (volume : Measure V) ∧ 0 < r ∧ 0 < ε ∧ ∫ x, m x = 0 ∧
        ∫⁻ x, ‖m x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε)) ≤
          (M : ℝ≥0∞) ^ 2 * ((volume : Measure V) (Metric.ball c r))⁻¹) :=
  rfl

/-- Logical characterization of `Analysis.CarlesonHardyInterop.IsHardyMoleculeAt`. -/
@[simp, grind =]
theorem isHardyMoleculeAt_iff {c : V} {r ε : ℝ} {M : ℝ≥0} {m : V → G} :
    IsHardyMoleculeAt c r ε M m ↔
      Integrable m (volume : Measure V) ∧ 0 < r ∧ 0 < ε ∧ ∫ x, m x = 0 ∧
        ∫⁻ x, ‖m x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε)) ≤
          (M : ℝ≥0∞) ^ 2 * ((volume : Measure V) (Metric.ball c r))⁻¹ :=
  Iff.rfl

/-- A map `m : V → G` is a `(1, 2, ε)`-**Hardy molecule** with bound `M` if `IsHardyMoleculeAt`
holds at `(c, r)` for some center `c : V` and scale `r > 0`. -/
@[expose] def IsHardyMolecule (ε : ℝ) (M : ℝ≥0) (m : V → G) : Prop :=
  ∃ (c : V) (r : ℝ), IsHardyMoleculeAt c r ε M m

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.IsHardyMolecule`. -/
theorem isHardyMolecule_def (ε : ℝ) (M : ℝ≥0) (m : V → G) :
    IsHardyMolecule ε M m = ∃ (c : V) (r : ℝ), IsHardyMoleculeAt c r ε M m :=
  rfl

/-- Logical characterization of `Analysis.CarlesonHardyInterop.IsHardyMolecule`. -/
@[simp, grind =]
theorem isHardyMolecule_iff {ε : ℝ} {M : ℝ≥0} {m : V → G} :
    IsHardyMolecule ε M m ↔ ∃ (c : V) (r : ℝ), IsHardyMoleculeAt c r ε M m :=
  Iff.rfl

/-- Monotonicity of `IsHardyMoleculeAt` in the molecular bound `M₁ ≤ M₂`. -/
theorem IsHardyMoleculeAt.mono {c : V} {r ε : ℝ} {M₁ M₂ : ℝ≥0} {m : V → G}
    (hm : IsHardyMoleculeAt c r ε M₁ m) (hM : M₁ ≤ M₂) :
    IsHardyMoleculeAt c r ε M₂ m :=
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.trans (by gcongr)⟩

/-- Monotonicity of `IsHardyMoleculeAt` under weakening the decay exponent `ε₁ ≤ ε₂` (`0 < ε₁`). -/
theorem IsHardyMoleculeAt.mono_decay {c : V} {r ε₁ ε₂ : ℝ} {M : ℝ≥0} {m : V → G}
    (hm : IsHardyMoleculeAt c r ε₂ M m) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    IsHardyMoleculeAt c r ε₁ M m := by
  refine ⟨hm.1, hm.2.1, hε₁, hm.2.2.2.1, le_trans (lintegral_mono fun x ↦ ?_) hm.2.2.2.2⟩
  gcongr 1
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le ?_ (by linarith))
  have hr : 0 < r := hm.2.1
  have : 0 ≤ dist x c / r := div_nonneg dist_nonneg hr.le
  linarith

/-- Negation preserves Hardy molecules with the same center, scale, decay, and bound. -/
theorem IsHardyMoleculeAt.neg {c : V} {r ε : ℝ} {M : ℝ≥0} {m : V → G}
    (hm : IsHardyMoleculeAt c r ε M m) : IsHardyMoleculeAt c r ε M (-m) :=
  ⟨hm.1.neg, hm.2.1, hm.2.2.1, by simp [integral_neg, hm.2.2.2.1], by simpa using hm.2.2.2.2⟩

/-- Scalar multiplication scales the molecular bound of `IsHardyMoleculeAt` by `‖a‖₊`. -/
theorem IsHardyMoleculeAt.const_smul {c : V} {r ε : ℝ} {M : ℝ≥0} {m : V → G}
    (hm : IsHardyMoleculeAt c r ε M m) (a : ℝ) :
    IsHardyMoleculeAt c r ε (‖a‖₊ * M) (a • m) := by
  refine ⟨hm.1.smul a, hm.2.1, hm.2.2.1, by simp [integral_smul, hm.2.2.2.1], ?_⟩
  have hpt : (fun x ↦ ‖(a • m) x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε))) =
      fun x ↦ (‖a‖ₑ ^ (2 : ℝ)) * (‖m x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε))) := by
    ext x
    simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, mul_assoc]
  rw [hpt, lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg zero_le_two eNorm_ne_top).ne]
  calc ‖a‖ₑ ^ (2 : ℝ) * ∫⁻ x, ‖m x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε))
    _ ≤ ‖a‖ₑ ^ (2 : ℝ) * ((M : ℝ≥0∞) ^ 2 * ((volume : Measure V) (Metric.ball c r))⁻¹) :=
      mul_le_mul_right hm.2.2.2.2 _
    _ = ((‖a‖₊ * M : ℝ≥0) : ℝ≥0∞) ^ 2 * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
      rw [eNorm_eq_nnNorm, ENNReal.coe_mul, mul_pow, mul_assoc,
        show (2 : ℝ) = (2 : ℕ) from rfl, ENNReal.rpow_natCast]

/-- A map satisfying `IsHardyMoleculeAt c r ε M m` is a `(1, 2, ε)`-Hardy molecule. -/
theorem IsHardyMoleculeAt.isHardyMolecule {c : V} {r ε : ℝ} {M : ℝ≥0} {m : V → G}
    (hm : IsHardyMoleculeAt c r ε M m) : IsHardyMolecule ε M m :=
  ⟨c, r, hm⟩

/-- Monotonicity of `IsHardyMolecule` in the molecular bound `M₁ ≤ M₂`. -/
theorem IsHardyMolecule.mono {ε : ℝ} {M₁ M₂ : ℝ≥0} {m : V → G}
    (hm : IsHardyMolecule ε M₁ m) (hM : M₁ ≤ M₂) : IsHardyMolecule ε M₂ m :=
  let ⟨c, r, h⟩ := hm; ⟨c, r, h.mono hM⟩

/-- Monotonicity of `IsHardyMolecule` under weakening the decay exponent `ε₁ ≤ ε₂` (`0 < ε₁`). -/
theorem IsHardyMolecule.mono_decay {ε₁ ε₂ : ℝ} {M : ℝ≥0} {m : V → G}
    (hm : IsHardyMolecule ε₂ M m) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    IsHardyMolecule ε₁ M m :=
  let ⟨c, r, h⟩ := hm; ⟨c, r, h.mono_decay hε₁ hε⟩

/-- Negation preserves Hardy molecules with the same decay and bound. -/
theorem IsHardyMolecule.neg {ε : ℝ} {M : ℝ≥0} {m : V → G}
    (hm : IsHardyMolecule ε M m) : IsHardyMolecule ε M (-m) :=
  let ⟨c, r, h⟩ := hm; ⟨c, r, h.neg⟩

/-- Scalar multiplication scales the molecular bound of `IsHardyMolecule` by `‖a‖₊`. -/
theorem IsHardyMolecule.const_smul {ε : ℝ} {M : ℝ≥0} {m : V → G}
    (hm : IsHardyMolecule ε M m) (a : ℝ) : IsHardyMolecule ε (‖a‖₊ * M) (a • m) :=
  let ⟨c, r, h⟩ := hm; ⟨c, r, h.const_smul a⟩

/-- Every `(1, 2)`-Hardy atom on `(V, volume)` supported in `ball c r` is a `(1, 2, ε)`-Hardy
molecule at `(c, r)` for every `ε > 0`. -/
theorem isHardyMoleculeAt_of_isBallHardyAtom {c : V} {r : ℝ} {a : V → G}
    (ha_int : Integrable a (volume : Measure V)) (hr : 0 < r)
    (hsupp : ∀ x ∉ Metric.ball c r, a x = 0) (hmean : ∫ x, a x = 0)
    (hnorm : eLpNorm a 2 (volume : Measure V) ≤
      ((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    IsHardyMoleculeAt c r ε (Real.sqrt (2 ^ (Module.finrank ℝ V + 2 * ε))).toNNReal a := by
  refine ⟨ha_int, hr, hε, hmean, ?_⟩
  have hwt : ∀ x, ‖a x‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε)) ≤
      ENNReal.ofReal (2 ^ (Module.finrank ℝ V + 2 * ε)) * ‖a x‖ₑ ^ (2 : ℝ) := fun x ↦ by
    by_cases hx : x ∈ Metric.ball c r
    · have hle : 1 + dist x c / r ≤ 2 := by
        have := (div_lt_one hr).2 (Metric.mem_ball.1 hx); linarith
      rw [mul_comm (ENNReal.ofReal (2 ^ (Module.finrank ℝ V + 2 * ε)))]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (by positivity) hle (by positivity))) _
    · simp [hsupp x hx]
  have hL2 : ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) ≤ ((volume : Measure V) (Metric.ball c r))⁻¹ := by
    have heq := MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := (volume : Measure V))
      (p := 2) (by norm_num) (by norm_num) ha_int.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat, one_div] at heq
    have hpow := ENNReal.rpow_le_rpow hnorm zero_le_two
    rw [heq, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
      ← ENNReal.rpow_mul] at hpow
    simpa [ENNReal.rpow_neg_one] using hpow
  calc ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε))
    _ ≤ ENNReal.ofReal (2 ^ (Module.finrank ℝ V + 2 * ε)) * ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) :=
      (lintegral_mono hwt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    _ ≤ ((Real.sqrt (2 ^ (Module.finrank ℝ V + 2 * ε))).toNNReal : ℝ≥0∞) ^ 2 *
        ((volume : Measure V) (Metric.ball c r))⁻¹ := by
      refine (mul_le_mul_right hL2 _).trans_eq ?_
      congr 1
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
        Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

private lemma lintegral_one_add_div_rpow_le (c : V) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∫⁻ x : V, ENNReal.ofReal ((1 + dist x c / r) ^ (-((Module.finrank ℝ V : ℝ) + α))) ≤
      ENNReal.ofReal (1 + 2 ^ Module.finrank ℝ V / (1 - 2 ^ (-α))) *
        (volume : Measure V) (Metric.ball c r) := by
  set n : ℕ := Module.finrank ℝ V
  let A : ℕ → Set V := fun k ↦ Metric.ball c (2 ^ (k + 1) * r) \ Metric.ball c (2 ^ k * r)
  have hcov : (Set.univ : Set V) ⊆ Metric.ball c r ∪ ⋃ k : ℕ, A k := fun x _ ↦ by
    by_cases hx : x ∈ Metric.ball c r
    · exact Or.inl hx
    · right
      have hex : ∃ k : ℕ, dist x c < 2 ^ (k + 1) * r := by
        obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop
          (dist x c / r) |>.exists
        exact ⟨k, (div_lt_iff₀ hr).1 (hk.trans (by
          rw [pow_succ']; linarith [pow_pos (two_pos : (0 : ℝ) < 2) k]))⟩
      classical
      let k := Nat.find hex
      have hk_ge : 2 ^ k * r ≤ dist x c := by
        cases hk_eq : k with
        | zero => simpa using not_lt.1 hx
        | succ k' => exact not_lt.1 (Nat.find_min hex (by omega : k' < Nat.find hex))
      exact Set.mem_iUnion.2 ⟨k, Nat.find_spec hex, fun h ↦ hk_ge.not_gt (Metric.mem_ball.1 h)⟩
  have hball_scale : ∀ k : ℕ,
      (volume : Measure V) (Metric.ball c (2 ^ (k + 1) * r)) =
        ENNReal.ofReal ((2 ^ (k + 1) : ℝ) ^ n) * (volume : Measure V) (Metric.ball c r) :=
    fun k ↦ by
      rw [Measure.addHaar_ball_of_pos (volume : Measure V) c (by positivity),
        Measure.addHaar_ball_of_pos (volume : Measure V) c hr,
        mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hA_bound : ∀ k : ℕ,
      ∫⁻ x in A k, ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + α))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * ((2 : ℝ) ^ (-α)) ^ k) *
          (volume : Measure V) (Metric.ball c r) := fun k ↦ by
    have hpt : ∀ x ∈ A k, ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + α))) ≤
        ENNReal.ofReal ((2 ^ k : ℝ) ^ (-((n : ℝ) + α))) := fun x hx ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by have := (le_div_iff₀ hr).2 (not_lt.1 hx.2); linarith) (by linarith))
    calc ∫⁻ x in A k, ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + α)))
      _ ≤ ∫⁻ _ in A k, ENNReal.ofReal ((2 ^ k : ℝ) ^ (-((n : ℝ) + α))) :=
        setLIntegral_mono_ae' (measurableSet_ball.diff measurableSet_ball) (.of_forall hpt)
      _ = ENNReal.ofReal ((2 ^ k : ℝ) ^ (-((n : ℝ) + α))) * (volume : Measure V) (A k) :=
        setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((2 ^ k : ℝ) ^ (-((n : ℝ) + α))) *
            (volume : Measure V) (Metric.ball c (2 ^ (k + 1) * r)) :=
        mul_le_mul_right (measure_mono Set.sdiff_subset) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * ((2 : ℝ) ^ (-α)) ^ k) *
            (volume : Measure V) (Metric.ball c r) := by
        rw [hball_scale k, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h2k : ((2 ^ k : ℝ) ^ (-((n : ℝ) + α))) = ((2 : ℝ) ^ (-((n : ℝ) + α))) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
        have h2k1 : ((2 ^ (k + 1) : ℝ) ^ n) =
            (2 : ℝ) ^ (n : ℝ) * ((2 : ℝ) ^ (n : ℝ)) ^ k := by
          simp only [Real.rpow_natCast, pow_succ', mul_pow, pow_right_comm (2 : ℝ) k n]
        rw [h2k, h2k1, mul_left_comm, ← mul_pow, ← Real.rpow_natCast (2 : ℝ) n]
        congr 2; rw [← Real.rpow_add two_pos]; congr 1; ring
  have hball_bd :
      ∫⁻ x in Metric.ball c r, ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + α))) ≤
        (volume : Measure V) (Metric.ball c r) := by
    calc ∫⁻ x in Metric.ball c r, ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + α)))
      _ ≤ ∫⁻ _ in Metric.ball c r, 1 :=
        setLIntegral_mono_ae' measurableSet_ball (.of_forall fun x _ ↦
          ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos
            (by have := div_nonneg (dist_nonneg (x := x) (y := c)) hr.le; linarith)
            (by linarith)))
      _ = (volume : Measure V) (Metric.ball c r) := by simp
  have hgeom : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum := (hasSum_geometric_of_lt_one (by positivity) hgeom).mul_left ((2 : ℝ) ^ n)
  have htsum : ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n * ((2 : ℝ) ^ (-α)) ^ k) =
      ENNReal.ofReal ((2 : ℝ) ^ n / (1 - 2 ^ (-α))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable,
      hsum.tsum_eq, div_eq_mul_inv]
  calc ∫⁻ x : V, ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + α)))
    _ ≤ ∫⁻ x in Metric.ball c r ∪ ⋃ k : ℕ, A k,
          ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + α))) := by
      simpa using lintegral_mono_set (μ := (volume : Measure V)) hcov
    _ ≤ (∫⁻ x in Metric.ball c r, _) + ∫⁻ x in ⋃ k : ℕ, A k, _ := lintegral_union_le _ _ _
    _ ≤ (volume : Measure V) (Metric.ball c r) +
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n * ((2 : ℝ) ^ (-α)) ^ k) *
            (volume : Measure V) (Metric.ball c r) :=
      add_le_add hball_bd ((lintegral_iUnion_le A _).trans (tsum_le_tsum hA_bound))
    _ = ENNReal.ofReal (1 + 2 ^ n / (1 - 2 ^ (-α))) * (volume : Measure V) (Metric.ball c r) := by
      rw [ENNReal.tsum_mul_right, htsum,
        ENNReal.ofReal_add zero_le_one (div_nonneg (by positivity) (sub_pos.2 hgeom).le),
        ENNReal.ofReal_one, add_mul, one_mul]

omit [NormedSpace ℝ G] in
private lemma lintegral_enorm_le_of_weighted_L2 {c : V} {r ε : ℝ} {M : ℝ≥0} {m : V → G}
    (hm_meas : AEStronglyMeasurable m (volume : Measure V)) (hr : 0 < r) (hε : 0 < ε)
    (hm_wt : ∫⁻ x, ‖m x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε)) ≤
      (M : ℝ≥0∞) ^ 2 * ((volume : Measure V) (Metric.ball c r))⁻¹) :
    ∫⁻ x, ‖m x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (1 + 2 ^ Module.finrank ℝ V / (1 - 2 ^ (-(2 * ε))))) * M := by
  set n : ℕ := Module.finrank ℝ V
  let w : V → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + dist x c / r) ^ (((n : ℝ) + 2 * ε) / 2))
  let f : V → ℝ≥0∞ := fun x ↦ ‖m x‖ₑ * w x
  let g : V → ℝ≥0∞ := fun x ↦ (w x)⁻¹
  have hw_pos : ∀ x, 0 < w x := fun x ↦ ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
    (by have := div_nonneg (dist_nonneg (x := x) (y := c)) hr.le; linarith) _)
  have hfg : ∀ x, ‖m x‖ₑ = f x * g x := fun x ↦ by
    simp only [f, g, mul_assoc, ENNReal.mul_inv_cancel (hw_pos x).ne' ENNReal.ofReal_ne_top,
      mul_one]
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp ((continuous_const.add
      ((continuous_dist.comp (continuous_id.prodMk continuous_const)).div_const r)).rpow_const
      fun _ ↦ Or.inr (by positivity)).measurable
  have hcs : ∫⁻ x, ‖m x‖ₑ ≤ (∫⁻ x, f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
      (∫⁻ x, g x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    simp only [hfg]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure V) Real.HolderConjugate.two_two
      (hm_meas.eNorm.mul hw_meas.aemeasurable) hw_meas.inv.aemeasurable
  have hf2 : ∀ x, f x ^ (2 : ℝ) = ‖m x‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε)) := fun x ↦ by
    dsimp only [f, w]
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, ← Real.rpow_mul (by positivity)]
    congr 3; ring
  have hg2 : ∀ x, g x ^ (2 : ℝ) =
      ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + 2 * ε))) := fun x ↦ by
    dsimp only [g, w]
    have hbase : 0 < (1 + dist x c / r) ^ (((n : ℝ) + 2 * ε) / 2) :=
      Real.rpow_pos_of_pos (by have := div_nonneg (dist_nonneg (x := x) (y := c)) hr.le; linarith) _
    rw [← ENNReal.ofReal_inv_of_pos hbase,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
      Real.inv_rpow hbase.le, ← Real.rpow_neg hbase.le, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hB_pos : (0 : ℝ≥0∞) < (volume : Measure V) (Metric.ball c r) :=
    isOpen_ball.measure_pos volume ⟨c, mem_ball_self hr⟩
  have hI1 : (∫⁻ x, f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      (M : ℝ≥0∞) * ((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) := by
    simp_rw [hf2]
    refine (ENNReal.rpow_le_rpow hm_wt (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast (M : ℝ≥0∞) 2,
      ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
      ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul]
  have hI2 : (∫⁻ x, g x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt (1 + 2 ^ n / (1 - 2 ^ (-(2 * ε))))) *
        ((volume : Measure V) (Metric.ball c r)) ^ (1 / (2 : ℝ)) := by
    simp_rw [hg2]
    have h2lt : (2 : ℝ) ^ (-(2 * ε)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have htail_nn : 0 ≤ 1 + (2 : ℝ) ^ n / (1 - 2 ^ (-(2 * ε))) := by
      have : 0 < 1 - (2 : ℝ) ^ (-(2 * ε)) := sub_pos.2 h2lt; positivity
    have hrpow := ENNReal.rpow_le_rpow
      (lintegral_one_add_div_rpow_le c hr (by positivity : 0 < 2 * ε))
      (by positivity : 0 ≤ 1 / (2 : ℝ))
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg htail_nn (by positivity), ← Real.sqrt_eq_rpow] at hrpow
  calc ∫⁻ x, ‖m x‖ₑ
    _ ≤ (∫⁻ x, f x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫⁻ x, g x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
    _ ≤ ((M : ℝ≥0∞) * ((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ))) *
          (ENNReal.ofReal (Real.sqrt (1 + 2 ^ n / (1 - 2 ^ (-(2 * ε))))) *
            ((volume : Measure V) (Metric.ball c r)) ^ (1 / (2 : ℝ))) := mul_le_mul' hI1 hI2
    _ = ENNReal.ofReal (Real.sqrt (1 + 2 ^ n / (1 - 2 ^ (-(2 * ε))))) * (M : ℝ≥0∞) *
          (((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) *
            ((volume : Measure V) (Metric.ball c r)) ^ (1 / (2 : ℝ))) := by ring
    _ = ENNReal.ofReal (Real.sqrt (1 + 2 ^ n / (1 - 2 ^ (-(2 * ε))))) * M := by
      rw [← ENNReal.rpow_add _ _ hB_pos.ne' measure_ball_lt_top.ne,
        neg_add_cancel, ENNReal.rpow_zero, mul_one]

/-- Every `(1, 2, ε)`-Hardy molecule satisfies a uniform `L¹` bound `∫⁻ x, ‖m x‖ₑ ≤ C(V, ε) * M`
depending only on `finrank ℝ V` and `ε`. -/
theorem IsHardyMoleculeAt.lintegral_enorm_le {c : V} {r ε : ℝ} {M : ℝ≥0} {m : V → G}
    (hm : IsHardyMoleculeAt c r ε M m) :
    ∫⁻ x, ‖m x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (1 + 2 ^ Module.finrank ℝ V / (1 - 2 ^ (-(2 * ε))))) * M :=
  lintegral_enorm_le_of_weighted_L2 hm.1.aestronglyMeasurable hm.2.1 hm.2.2.1 hm.2.2.2.2

/-- Every `(1, 2, ε)`-Hardy molecule satisfies the uniform `L¹` bound `∫⁻ x, ‖m x‖ₑ ≤ C(V, ε) * M`.
-/
theorem IsHardyMolecule.lintegral_enorm_le {ε : ℝ} {M : ℝ≥0} {m : V → G}
    (hm : IsHardyMolecule ε M m) :
    ∫⁻ x, ‖m x‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (1 + 2 ^ Module.finrank ℝ V / (1 - 2 ^ (-(2 * ε))))) * M :=
  let ⟨_, _, h⟩ := hm; h.lintegral_enorm_le

/-- **Hardy molecule–BMO duality pairing bound**: on `EuclideanSpace ℝ ι`, for any `ε > 0`, there
exists a uniform constant `C > 0` depending only on `ι` and `ε` such that every `b ∈ BMO(volume)`
and every `(1, 2, ε)`-Hardy molecule `m` centered at `(c, r)` with bound `M` satisfy
`Integrable (fun x ↦ b x * m x) volume` and `‖∫ x, b x * m x‖ₑ ≤ C * bmoSeminorm b volume * M`. -/
theorem exists_enorm_integral_mul_le_bmoSeminorm_of_isHardyMolecule (ι : Type*) [Fintype ι]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {b m : EuclideanSpace ℝ ι → ℝ} {c : EuclideanSpace ℝ ι} {r : ℝ}
      {M : ℝ≥0}, TauCeti.MemBMO b (volume : Measure (EuclideanSpace ℝ ι)) →
      IsHardyMoleculeAt c r ε M m →
      Integrable (fun x ↦ b x * m x) (volume : Measure (EuclideanSpace ℝ ι)) ∧
        ‖∫ x, b x * m x‖ₑ ≤ C * TauCeti.bmoSeminorm b volume * M := by
  set n : ℕ := Fintype.card ι
  have hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = n := finrank_euclideanSpace
  obtain ⟨C₂, hC₂⟩ :=
    TauCeti.exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow
      (ι := ι) (p := 2) two_pos
  let q : ℝ := (2 : ℝ) ^ (-ε)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq_pos.le] using hq_lt
  have hsum0 : HasSum (fun j : ℕ ↦ q ^ j) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq_pos.le hq_lt
  have hsum1 : HasSum (fun j : ℕ ↦ (j : ℝ) * q ^ j) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hq_norm
  let S₀ : ℝ := (1 - q)⁻¹
  let S₁ : ℝ := q / (1 - q) ^ 2
  let C_real : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2) * (Real.sqrt C₂ * S₀ + (2 : ℝ) ^ n * (S₁ + 2 * S₀))
  have hC_nn : 0 ≤ C_real := by
    have hS0 : 0 ≤ S₀ := inv_nonneg.2 (sub_pos.2 hq_lt).le
    have hS1 : 0 ≤ S₁ := div_nonneg hq_pos.le (sq_nonneg _)
    dsimp [C_real]; positivity
  let C : ℝ≥0 := C_real.toNNReal + 1
  refine ⟨C, zero_lt_one.trans_le le_add_self, fun {b m c r M} hb hm ↦ ?_⟩
  rcases hm with ⟨hm_int, hr, _, hmean, hm_wt⟩
  rw [hn] at hm_wt
  let B : ℕ → Set (EuclideanSpace ℝ ι) := fun j ↦ Metric.ball c (2 ^ (j + 1) * r)
  let A : ℕ → Set (EuclideanSpace ℝ ι)
    | 0 => B 0
    | j + 1 => B (j + 1) \ B j
  have hA_meas : ∀ j : ℕ, MeasurableSet (A j) := fun j ↦ by
    cases j with
    | zero => exact measurableSet_ball
    | succ k => exact measurableSet_ball.diff measurableSet_ball
  have hA_sub : ∀ j : ℕ, A j ⊆ B j := fun j ↦ by
    cases j with
    | zero => exact Subset.rfl
    | succ k => exact Set.sdiff_subset
  have hcov : (Set.univ : Set (EuclideanSpace ℝ ι)) ⊆ ⋃ j : ℕ, A j := fun x _ ↦ by
    have hex : ∃ k : ℕ, dist x c < 2 ^ (k + 1) * r := by
      obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop
        (dist x c / r) |>.exists
      exact ⟨k, (div_lt_iff₀ hr).1 (hk.trans (by
        rw [pow_succ']; linarith [pow_pos (two_pos : (0 : ℝ) < 2) k]))⟩
    classical
    cases hk_eq : Nat.find hex with
    | zero =>
      refine Set.mem_iUnion.2 ⟨0, ?_⟩
      simpa [A, B, hk_eq] using Nat.find_spec hex
    | succ k =>
      refine Set.mem_iUnion.2 ⟨k + 1, ?_, ?_⟩
      · simpa [B, hk_eq] using Nat.find_spec hex
      · have hge := not_lt.1 (Nat.find_min hex (by omega : k < Nat.find hex))
        simpa [B, Metric.mem_ball] using hge
  have hm_ann : ∀ j : ℕ,
      (∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * (n + 2 * ε) / 2))) * M *
          ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) := fun j ↦ by
    have hpt : ∀ x ∈ A j, ENNReal.ofReal (((2 ^ j : ℝ)) ^ ((n : ℝ) + 2 * ε)) *
        ‖m x‖ₑ ^ (2 : ℝ) ≤
        ‖m x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε)) :=
      fun x hx ↦ by
        have hge : (2 ^ j : ℝ) ≤ 1 + dist x c / r := by
          cases j with
          | zero => simpa using div_nonneg (dist_nonneg (x := x) (y := c)) hr.le
          | succ k =>
            have hx_ge : 2 ^ (k + 1) * r ≤ dist x c := not_lt.1 (by simpa [B] using hx.2)
            have hdiv := (le_div_iff₀ hr).2 hx_ge
            linarith
        rw [mul_comm _ (‖m x‖ₑ ^ (2 : ℝ))]
        gcongr
    have hm_j : ∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * (n + 2 * ε)))) *
          ((M : ℝ≥0∞) ^ 2 * ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r))⁻¹) := by
      have hwpos : (0 : ℝ≥0∞) < ENNReal.ofReal (((2 ^ j : ℝ)) ^ ((n : ℝ) + 2 * ε)) :=
        ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)
      have hmul : ENNReal.ofReal (((2 ^ j : ℝ)) ^ ((n : ℝ) + 2 * ε)) *
          ∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ) ≤
          (M : ℝ≥0∞) ^ 2 * ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r))⁻¹ := by
        calc ENNReal.ofReal (((2 ^ j : ℝ)) ^ ((n : ℝ) + 2 * ε)) *
              ∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)
          _ = ∫⁻ x in A j, ENNReal.ofReal (((2 ^ j : ℝ)) ^ ((n : ℝ) + 2 * ε)) *
                ‖m x‖ₑ ^ (2 : ℝ) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
          _ ≤ ∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε)) :=
            setLIntegral_mono_ae' (hA_meas j) (.of_forall hpt)
          _ ≤ ∫⁻ x, ‖m x‖ₑ ^ (2 : ℝ) *
                ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε)) :=
            setLIntegral_le_lintegral _ _
          _ ≤ (M : ℝ≥0∞) ^ 2 * ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r))⁻¹ :=
            hm_wt
      refine (ENNReal.mul_le_mul_iff_right hwpos.ne' ENNReal.ofReal_ne_top).1 ?_
      calc ENNReal.ofReal (((2 ^ j : ℝ)) ^ ((n : ℝ) + 2 * ε)) *
            ∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)
        _ ≤ (M : ℝ≥0∞) ^ 2 * ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r))⁻¹ := hmul
        _ = ENNReal.ofReal (((2 ^ j : ℝ)) ^ ((n : ℝ) + 2 * ε)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * (n + 2 * ε)))) *
                ((M : ℝ≥0∞) ^ 2 *
                  ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r))⁻¹)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos, add_neg_cancel,
            Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have hrpow := ENNReal.rpow_le_rpow hm_j (by positivity : 0 ≤ 1 / (2 : ℝ))
    refine hrpow.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← ENNReal.rpow_natCast (M : ℝ≥0∞) 2,
      ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
      ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, mul_assoc]
    congr 2; ring_nf
  have hvol_B : ∀ j : ℕ,
      ((volume : Measure (EuclideanSpace ℝ ι)) (B j)) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal ((2 : ℝ) ^ (((j : ℝ) + 1) * n / 2)) *
          ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r)) ^ (1 / (2 : ℝ)) := fun j ↦ by
    have hB : (volume : Measure (EuclideanSpace ℝ ι)) (B j) =
        ENNReal.ofReal ((2 ^ (j + 1) : ℝ) ^ n) *
          (volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r) := by
      rw [show B j = Metric.ball c (2 ^ (j + 1) * r) from rfl,
        Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ ι)) c (by positivity),
        Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ ι)) c hr,
        mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc, hn]
    rw [hB, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_natCast ((2 : ℝ) ^ (j + 1)) n, ← Real.rpow_natCast (2 : ℝ) (j + 1),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity)]
    congr 3; push_cast; ring
  have hprod_B : ∀ j : ℕ,
      ((volume : Measure (EuclideanSpace ℝ ι)) (B j)) ^ (1 / (2 : ℝ)) *
        (∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * q ^ j) * M := fun j ↦ by
    have hB_pos : (0 : ℝ≥0∞) < (volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r) :=
      isOpen_ball.measure_pos volume ⟨c, mem_ball_self hr⟩
    calc ((volume : Measure (EuclideanSpace ℝ ι)) (B j)) ^ (1 / (2 : ℝ)) *
          (∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (((j : ℝ) + 1) * n / 2)) *
            ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r)) ^ (1 / (2 : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * (n + 2 * ε) / 2))) * M *
            ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r)) ^ (-(1 / 2 : ℝ))) := by
        rw [hvol_B j]; gcongr; exact hm_ann j
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (((j : ℝ) + 1) * n / 2)) *
            ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * (n + 2 * ε) / 2)))) * M *
          (((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r)) ^ (1 / (2 : ℝ)) *
            ((volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball c r)) ^ (-(1 / 2 : ℝ))) := by
        ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * q ^ j) * M := by
        rw [← ENNReal.rpow_add _ _ hB_pos.ne' measure_ball_lt_top.ne, add_neg_cancel,
          ENNReal.rpow_zero, mul_one, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos]
        congr 2; dsimp [q]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) j, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_add two_pos]
        congr 1; ring
  let b₀ : ℝ := ⨍ y in B 0, b y ∂volume
  have hterm_j : ∀ j : ℕ,
      ∫⁻ x in A j, ‖b x - b₀‖ₑ * ‖m x‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) *
            (Real.sqrt C₂ * q ^ j + (2 : ℝ) ^ n * (((j : ℝ) + 2) * q ^ j))) *
          TauCeti.bmoSeminorm b volume * M := fun j ↦ by
    let bj : ℝ := ⨍ y in B j, b y ∂volume
    have htri : ∀ x, ‖b x - b₀‖ₑ * ‖m x‖ₑ ≤ ‖b x - bj‖ₑ * ‖m x‖ₑ + ‖bj - b₀‖ₑ * ‖m x‖ₑ :=
      fun x ↦ by
        have h1 : ‖b x - b₀‖ₑ ≤ ‖b x - bj‖ₑ + ‖bj - b₀‖ₑ := by
          simpa only [eDist_eq_eNorm_sub] using edist_triangle (b x) bj b₀
        calc ‖b x - b₀‖ₑ * ‖m x‖ₑ
          _ ≤ (‖b x - bj‖ₑ + ‖bj - b₀‖ₑ) * ‖m x‖ₑ := by gcongr
          _ = ‖b x - bj‖ₑ * ‖m x‖ₑ + ‖bj - b₀‖ₑ * ‖m x‖ₑ := add_mul _ _ _
    have h1_cs : ∫⁻ x in A j, ‖b x - bj‖ₑ * ‖m x‖ₑ ≤
        (∫⁻ x in B j, ‖b x - bj‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      have hbm : AEStronglyMeasurable (fun x ↦ b x - bj)
          ((volume : Measure (EuclideanSpace ℝ ι)).restrict (A j)) :=
        (hb.locallyIntegrable.aestronglyMeasurable.sub
          (aestronglyMeasurable_const (b := bj))).restrict
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
        ((volume : Measure (EuclideanSpace ℝ ι)).restrict (A j))
        Real.HolderConjugate.two_two hbm.eNorm hm_int.aestronglyMeasurable.restrict.eNorm
      refine hcs.trans ?_
      exact mul_le_mul'
        (ENNReal.rpow_le_rpow (lintegral_mono_set (hA_sub j)) (by positivity)) le_rfl
    have hb_l2 : (∫⁻ x in B j, ‖b x - bj‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        ((volume : Measure (EuclideanSpace ℝ ι)) (B j)) ^ (1 / (2 : ℝ)) *
          ENNReal.ofReal (Real.sqrt C₂) * TauCeti.bmoSeminorm b volume := by
      have hBj0 : (volume : Measure (EuclideanSpace ℝ ι)) (B j) ≠ 0 :=
        (isOpen_ball.measure_pos volume ⟨c, mem_ball_self (by positivity)⟩).ne'
      have heq_set : ∫⁻ x in B j, ‖b x - bj‖ₑ ^ (2 : ℝ) =
          (volume : Measure (EuclideanSpace ℝ ι)) (B j) *
            ⨍⁻ x in B j, ‖b x - bj‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [setLAverage_eq, ENNReal.mul_div_cancel hBj0 measure_ball_lt_top.ne]
      have hJN := hC₂ hb.locallyIntegrable c (2 ^ (j + 1) * r)
      have hle : ∫⁻ x in B j, ‖b x - bj‖ₑ ^ (2 : ℝ) ≤
          (volume : Measure (EuclideanSpace ℝ ι)) (B j) *
            ((C₂ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume ^ (2 : ℝ)) := by
        rw [heq_set]; gcongr
      refine (ENNReal.rpow_le_rpow hle (by positivity : 0 ≤ 1 / (2 : ℝ))).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg C₂.coe_nonneg (by positivity), ← Real.sqrt_eq_rpow,
        ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / (2 : ℝ)) = 1 by ring, ENNReal.rpow_one, mul_assoc]
    have hm_l1 : ∫⁻ x in A j, ‖m x‖ₑ ≤
        ((volume : Measure (EuclideanSpace ℝ ι)) (B j)) ^ (1 / (2 : ℝ)) *
          (∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
        ((volume : Measure (EuclideanSpace ℝ ι)).restrict (A j))
        Real.HolderConjugate.two_two
        (aestronglyMeasurable_const (b := (1 : ℝ≥0∞))).aemeasurable
        hm_int.aestronglyMeasurable.restrict.eNorm
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
        Measure.restrict_apply, Set.univ_inter] at hcs
      exact hcs.trans (mul_le_mul' (ENNReal.rpow_le_rpow
        (measure_mono (hA_sub j)) (by positivity)) le_rfl)
    have havg_diff : ‖bj - b₀‖ₑ ≤ ((j : ℝ≥0∞) + 2) * 2 ^ n * TauCeti.bmoSeminorm b volume := by
      have hconc := TauCeti.enorm_setAverage_ball_sub_setAverage_ball_le
        hb.locallyIntegrable.aestronglyMeasurable c hr (j + 1)
      rw [hn] at hconc
      simpa [bj, b₀, B, pow_one, add_assoc, one_add_one_eq_two] using hconc
    have hcast : ((j : ℝ≥0∞) + 2) * 2 ^ n = ENNReal.ofReal ((2 : ℝ) ^ n * ((j : ℝ) + 2)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_add (Nat.cast_nonneg j) zero_le_two,
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_comm]
    calc ∫⁻ x in A j, ‖b x - b₀‖ₑ * ‖m x‖ₑ
      _ ≤ (∫⁻ x in A j, ‖b x - bj‖ₑ * ‖m x‖ₑ) + ∫⁻ x in A j, ‖bj - b₀‖ₑ * ‖m x‖ₑ := by
        refine (lintegral_mono htri).trans_eq ?_
        exact lintegral_add_left' ((hb.locallyIntegrable.aestronglyMeasurable.sub
          (aestronglyMeasurable_const (b := bj))).restrict.eNorm.mul
          hm_int.aestronglyMeasurable.restrict.eNorm) _
      _ ≤ (((volume : Measure (EuclideanSpace ℝ ι)) (B j)) ^ (1 / (2 : ℝ)) *
              ENNReal.ofReal (Real.sqrt C₂) * TauCeti.bmoSeminorm b volume *
              (∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) +
            (((j : ℝ≥0∞) + 2) * 2 ^ n * TauCeti.bmoSeminorm b volume *
              (((volume : Measure (EuclideanSpace ℝ ι)) (B j)) ^ (1 / (2 : ℝ)) *
                (∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))) := by
        refine add_le_add (h1_cs.trans (by gcongr)) ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        exact mul_le_mul' havg_diff hm_l1
      _ ≤ (ENNReal.ofReal (Real.sqrt C₂) * TauCeti.bmoSeminorm b volume *
              (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * q ^ j) * M)) +
            (((j : ℝ≥0∞) + 2) * 2 ^ n * TauCeti.bmoSeminorm b volume *
              (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * q ^ j) * M)) := by
        refine add_le_add ?_ (mul_le_mul' le_rfl (hprod_B j))
        calc ((volume : Measure (EuclideanSpace ℝ ι)) (B j)) ^ (1 / (2 : ℝ)) *
              ENNReal.ofReal (Real.sqrt C₂) * TauCeti.bmoSeminorm b volume *
              (∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          _ = ENNReal.ofReal (Real.sqrt C₂) * TauCeti.bmoSeminorm b volume *
                (((volume : Measure (EuclideanSpace ℝ ι)) (B j)) ^ (1 / (2 : ℝ)) *
                  (∫⁻ x in A j, ‖m x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by ring
          _ ≤ _ := mul_le_mul' le_rfl (hprod_B j)
      _ = (ENNReal.ofReal (Real.sqrt C₂) * ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * q ^ j) +
              ENNReal.ofReal ((2 : ℝ) ^ n * ((j : ℝ) + 2)) *
                ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * q ^ j)) *
            TauCeti.bmoSeminorm b volume * M := by rw [hcast]; ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) *
            (Real.sqrt C₂ * q ^ j + (2 : ℝ) ^ n * (((j : ℝ) + 2) * q ^ j))) *
            TauCeti.bmoSeminorm b volume * M := by
        congr 2
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  have hsum_coef : HasSum (fun j : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2) *
      (Real.sqrt C₂ * q ^ j + (2 : ℝ) ^ n * (((j : ℝ) + 2) * q ^ j))) C_real := by
    have h2 : HasSum (fun j : ℕ ↦ ((j : ℝ) + 2) * q ^ j) (S₁ + 2 * S₀) := by
      simpa only [add_mul] using hsum1.add (hsum0.mul_left 2)
    exact ((hsum0.mul_left (Real.sqrt C₂)).add (h2.mul_left ((2 : ℝ) ^ n))).mul_left
      ((2 : ℝ) ^ ((n : ℝ) / 2))
  have hlint_sub : ∫⁻ x, ‖(b x - b₀) * m x‖ₑ ≤ C * TauCeti.bmoSeminorm b volume * M := by
    calc ∫⁻ x, ‖(b x - b₀) * m x‖ₑ
      _ ≤ ∫⁻ x in ⋃ j : ℕ, A j, ‖b x - b₀‖ₑ * ‖m x‖ₑ := by
        simpa [eNorm_mul] using
          lintegral_mono_set (μ := (volume : Measure (EuclideanSpace ℝ ι))) hcov
      _ ≤ ∑' j : ℕ, ∫⁻ x in A j, ‖b x - b₀‖ₑ * ‖m x‖ₑ := lintegral_iUnion_le A _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) *
            (Real.sqrt C₂ * q ^ j + (2 : ℝ) ^ n * (((j : ℝ) + 2) * q ^ j))) *
            (TauCeti.bmoSeminorm b volume * M) := by
        refine tsum_le_tsum fun j ↦ (hterm_j j).trans_eq (mul_assoc _ _ _)
      _ = ENNReal.ofReal C_real * (TauCeti.bmoSeminorm b volume * M) := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          hsum_coef.summable, hsum_coef.tsum_eq]
      _ ≤ C * TauCeti.bmoSeminorm b volume * M := by
        rw [← mul_assoc]
        gcongr
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
        simp [C, Real.coe_toNNReal C_real hC_nn]
  have hsub_meas : AEStronglyMeasurable (fun x ↦ (b x - b₀) * m x)
      (volume : Measure (EuclideanSpace ℝ ι)) :=
    (hb.locallyIntegrable.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
      hm_int.aestronglyMeasurable
  have hsub_int : Integrable (fun x ↦ (b x - b₀) * m x)
      (volume : Measure (EuclideanSpace ℝ ι)) :=
    ⟨hsub_meas, hlint_sub.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hb.bmoSeminorm_lt_top)
        ENNReal.coe_lt_top)⟩
  have hm_const_int : Integrable (fun x ↦ b₀ * m x)
      (volume : Measure (EuclideanSpace ℝ ι)) := hm_int.const_mul b₀
  have hm_const_zero : ∫ x, b₀ * m x = 0 := by rw [integral_const_mul, hmean, mul_zero]
  have hint : Integrable (fun x ↦ b x * m x) (volume : Measure (EuclideanSpace ℝ ι)) := by
    have hfun : (fun x ↦ b x * m x) = fun x ↦ (b x - b₀) * m x + b₀ * m x := by
      ext x; ring
    exact hfun ▸ hsub_int.add hm_const_int
  refine ⟨hint, ?_⟩
  have hint_eq : ∫ x, b x * m x = ∫ x, (b x - b₀) * m x := by
    have hfun : (fun x ↦ b x * m x) = fun x ↦ (b x - b₀) * m x + b₀ * m x := by
      ext x; ring
    rw [hfun, integral_add hsub_int hm_const_int, hm_const_zero, add_zero]
  rw [hint_eq]
  exact (eNorm_integral_le_lintegral_eNorm _).trans hlint_sub

/-- Integrability of `b * m` for any `b ∈ BMO(volume)` and `(1, 2, ε)`-Hardy molecule `m` on
`EuclideanSpace ℝ ι`. -/
theorem IsHardyMoleculeAt.integrable_mul_of_memBMO {ι : Type*} [Fintype ι]
    {c : EuclideanSpace ℝ ι} {r ε : ℝ} {M : ℝ≥0} {b m : EuclideanSpace ℝ ι → ℝ}
    (hm : IsHardyMoleculeAt c r ε M m) (hb : TauCeti.MemBMO b volume) :
    Integrable (fun x ↦ b x * m x) volume :=
  (exists_enorm_integral_mul_le_bmoSeminorm_of_isHardyMolecule ι hm.2.2.1).choose_spec.2 hb hm |>.1

/-- Off-support pointwise decay of a Calderón–Zygmund operator applied to a `(1, 2)`-Hardy atom:
for a.e. `x ∉ Metric.ball c (2 * r)`, `‖T f_a x‖ ≤ C * r ^ δ * dist x c ^ (-(finrank ℝ V + δ))`.
-/
theorem calderonZygmund_atom_pointwise_decay [CompleteSpace G] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : MeasureTheory.IsStandardCZKernel K C₀ C δ) (hrep : MeasureTheory.HasCZKernelRep T K)
    {c : V} {r : ℝ} {a : V → H} (ha_int : Integrable a (volume : Measure V)) (hr : 0 < r)
    (hsupp : ∀ x ∉ Metric.ball c r, a x = 0) (hmean : ∫ x, a x = 0)
    (hL1 : eLpNorm a 1 (volume : Measure V) ≤ 1)
    (ha_memLp : MemLp a 2 (volume : Measure V)) :
    ∀ᵐ x, x ∉ Metric.ball c (2 * r) →
      ‖T (ha_memLp.toLp a) x‖ ≤ C * r ^ δ * dist x c ^ (-((Module.finrank ℝ V : ℝ) + δ)) := by
  rcases hK with ⟨_, hm, hδ, hsize, hs₂, _⟩
  let f_a : Lp H 2 (volume : Measure V) := ha_memLp.toLp a
  have hfa_ae : (f_a : V → H) =ᵐ[volume] a := ha_memLp.coeFn_toLp
  have hrep_fa := hrep f_a (Metric.closedBall c r) (isCompact_closedBall c r)
    (hfa_ae.mono fun y hy hyB ↦ hy ▸ hsupp y fun hy' ↦ hyB (Metric.ball_subset_closedBall hy'))
  have hL1_int : ∫ y, ‖a y‖ ≤ 1 := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hL1
    rwa [eLpNorm_one_eq_lintegral_eNorm ha_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm ha_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_one] at h1
  filter_upwards [hrep_fa] with x hx hx2r
  have hx_cB : x ∉ Metric.closedBall c r :=
    fun h ↦ hx2r (Metric.closedBall_subset_ball (by linarith) h)
  rw [hx hx_cB, integral_congr_ae (hfa_ae.mono fun y hy ↦ congrArg (K x y) hy)]
  have hx2r_dist : 2 * r ≤ dist x c := not_lt.1 (by simpa [Metric.mem_ball] using hx2r)
  have hK_int_const : Integrable (fun y ↦ K x c (a y)) (volume : Measure V) :=
    (K x c).integrable_comp ha_int
  have hK_const_zero : ∫ y, K x c (a y) = 0 := by
    rw [(K x c).integral_comp_comm ha_int, hmean, map_zero]
  have hK_meas : AEStronglyMeasurable (fun y ↦ K x y (a y)) (volume : Measure V) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hm.comp_measurable
        ((measurable_const (a := x)).prodMk measurable_id)).aestronglyMeasurable.prodMk
        ha_int.aestronglyMeasurable)
  have hK_bound : ∀ y, ‖K x y (a y)‖ ≤ (C₀ * r ^ (-(Module.finrank ℝ V : ℝ))) * ‖a y‖ := fun y ↦ by
    by_cases hy : y ∈ Metric.ball c r
    · have hy_dist : dist y c < r := Metric.mem_ball.1 hy
      have hxy_ge : r ≤ dist x y := by linarith [dist_triangle x y c]
      have hxy_ne : x ≠ y := fun heq ↦ by subst heq; simp at hxy_ge; linarith
      have hrpow := Real.rpow_le_rpow_of_nonpos hr hxy_ge (by simp : -(Module.finrank ℝ V : ℝ) ≤ 0)
      calc ‖K x y (a y)‖
        _ ≤ ‖K x y‖ * ‖a y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((C₀ : ℝ) * dist x y ^ (-(Module.finrank ℝ V : ℝ))) * ‖a y‖ :=
          mul_le_mul_of_nonneg_right (hsize x y hxy_ne) (norm_nonneg _)
        _ ≤ ((C₀ : ℝ) * r ^ (-(Module.finrank ℝ V : ℝ))) * ‖a y‖ := by gcongr
    · simp [hsupp y hy]
  have hK_int : Integrable (fun y ↦ K x y (a y)) (volume : Measure V) :=
    (ha_int.norm.const_mul _).mono' hK_meas (.of_forall hK_bound)
  rw [← sub_zero (∫ y, K x y (a y)), ← hK_const_zero, ← integral_sub hK_int hK_int_const]
  have hdiff_bound : ∀ y, ‖K x y (a y) - K x c (a y)‖ ≤
      ((C : ℝ) * r ^ δ * dist x c ^ (-((Module.finrank ℝ V : ℝ) + δ))) * ‖a y‖ := fun y ↦ by
    by_cases hy : y ∈ Metric.ball c r
    · have h2yc : 2 * dist y c < dist x c := by linarith [Metric.mem_ball.1 hy]
      have hry : dist y c ^ δ ≤ r ^ δ :=
        Real.rpow_le_rpow dist_nonneg (Metric.mem_ball.1 hy).le hδ.le
      calc ‖K x y (a y) - K x c (a y)‖
        _ = ‖(K x y - K x c) (a y)‖ := by simp [sub_apply]
        _ ≤ ‖K x y - K x c‖ * ‖a y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((C : ℝ) * (dist y c ^ δ * dist x c ^ (-((Module.finrank ℝ V : ℝ) + δ)))) * ‖a y‖ :=
          mul_le_mul_of_nonneg_right (hs₂ x y c h2yc) (norm_nonneg _)
        _ ≤ ((C : ℝ) * r ^ δ * dist x c ^ (-((Module.finrank ℝ V : ℝ) + δ))) * ‖a y‖ := by
          rw [mul_assoc (C : ℝ) (r ^ δ)]
          gcongr
    · simp [hsupp y hy]
  calc ‖∫ y, K x y (a y) - K x c (a y)‖
    _ ≤ ∫ y, ‖K x y (a y) - K x c (a y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((C : ℝ) * r ^ δ * dist x c ^ (-((Module.finrank ℝ V : ℝ) + δ))) * ‖a y‖ :=
      integral_mono (hK_int.sub hK_int_const).norm (ha_int.norm.const_mul _) hdiff_bound
    _ = ((C : ℝ) * r ^ δ * dist x c ^ (-((Module.finrank ℝ V : ℝ) + δ))) * ∫ y, ‖a y‖ :=
      integral_const_mul _ _
    _ ≤ (C : ℝ) * r ^ δ * dist x c ^ (-((Module.finrank ℝ V : ℝ) + δ)) :=
      mul_le_of_le_one_right (by positivity) hL1_int

/-- **Calderón–Zygmund atom-to-molecule weighted `L²` decay and integrability**: for any operator
`T` represented by a standard Calderón–Zygmund kernel `K` of smoothness `δ > 0`, and `0 < ε < δ`,
there exists a constant `M : ℝ≥0` depending only on `V`, `‖T‖₊`, `C`, `δ`, and `ε` such that
every `(1, 2)`-atom `a` on `ball c r` yields integrable `T (ha_memLp.toLp a)` satisfying the
Taibleson–Weiss weighted `L²` bound with weight `(1 + dist x c / r) ^ (finrank ℝ V + 2 * ε)`. -/
theorem calderonZygmund_atom_weighted_decay [CompleteSpace G] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    {K : V → V → H →L[ℝ] G} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : MeasureTheory.IsStandardCZKernel K C₀ C δ) (hrep : MeasureTheory.HasCZKernelRep T K)
    {ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    ∃ M : ℝ≥0, ∀ {c : V} {r : ℝ} {a : V → H},
      Integrable a (volume : Measure V) → 0 < r → (∀ x ∉ Metric.ball c r, a x = 0) →
      ∫ x, a x = 0 → eLpNorm a 1 (volume : Measure V) ≤ 1 →
      eLpNorm a 2 (volume : Measure V) ≤ ((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) →
      ∀ (ha_memLp : MemLp a 2 (volume : Measure V)),
      Integrable (T (ha_memLp.toLp a) : V → G) (volume : Measure V) ∧
        ∫⁻ x, ‖T (ha_memLp.toLp a) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal ((1 + dist x c / r) ^ (Module.finrank ℝ V + 2 * ε)) ≤
          (M : ℝ≥0∞) ^ 2 * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
  set n : ℕ := Module.finrank ℝ V
  have hδ : 0 < δ := hK.2.2.1
  let K_in : ℝ := 3 ^ ((n : ℝ) + 2 * ε)
  let V₁ : ℝ := ((volume : Measure V) (Metric.ball (0 : V) 1)).toReal
  let C_geom_tail : ℝ := 1 + 2 ^ n / (1 - 2 ^ (-(2 * (δ - ε))))
  have h2lt : (2 : ℝ) ^ (-(2 * (δ - ε))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hC_geom_pos : 0 < C_geom_tail := by
    have : 0 < 1 - (2 : ℝ) ^ (-(2 * (δ - ε))) := sub_pos.2 h2lt; positivity
  let K_out : ℝ := (C : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (2 * ((n : ℝ) + δ)) * V₁ ^ 2 * C_geom_tail
  let M : ℝ≥0 := (Real.sqrt (K_in * ‖T‖ ^ 2 + K_out)).toNNReal
  refine ⟨M, fun {c} {r} {a} ha_int hr hsupp hmean hL1 hL2 ha_memLp ↦ ?_⟩
  let f_a : Lp H 2 (volume : Measure V) := ha_memLp.toLp a
  have hdec := calderonZygmund_atom_pointwise_decay hK hrep ha_int hr hsupp hmean hL1 ha_memLp
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩).ne' measure_ball_lt_top.ne
  have hK_out_nn : 0 ≤ K_out := by dsimp [K_out]; positivity
  have hB_vol : (volume : Measure V) (Metric.ball c r) = ENNReal.ofReal (r ^ n * V₁) := by
    rw [Measure.addHaar_ball_of_pos (volume : Measure V) c hr,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hL2_Tf : ∫⁻ x, ‖T f_a x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (‖T‖ ^ 2) * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
    have h1 : eLpNorm (T f_a : V → G) 2 (volume : Measure V) ≤
        ENNReal.ofReal ‖T‖ * ((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) := by
      calc eLpNorm (T f_a : V → G) 2 (volume : Measure V)
        _ = ‖T f_a‖ₑ := by rw [← Lp.eNorm_def]
        _ ≤ ‖T‖ₑ * ‖f_a‖ₑ := T.le_opENorm f_a
        _ = ENNReal.ofReal ‖T‖ * eLpNorm a 2 (volume : Measure V) := by
          rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae ha_memLp.coeFn_toLp]
        _ ≤ ENNReal.ofReal ‖T‖ * ((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) := by
          gcongr
    have heq := MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := (volume : Measure V))
      (p := 2) (by norm_num) (by norm_num) (Lp.aestronglyMeasurable (T f_a))
    simp only [ENNReal.toReal_ofNat, one_div] at heq
    have hpow := ENNReal.rpow_le_rpow h1 zero_le_two
    rw [heq, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg T) zero_le_two, ← ENNReal.rpow_mul] at hpow
    simpa [ENNReal.rpow_neg_one, Real.rpow_two] using hpow
  have hin : ∫⁻ x in Metric.ball c (2 * r), ‖T f_a x‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε)) ≤
      ENNReal.ofReal (K_in * ‖T‖ ^ 2) * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
    have hpt : ∀ x ∈ Metric.ball c (2 * r), ‖T f_a x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε)) ≤
        ENNReal.ofReal K_in * ‖T f_a x‖ₑ ^ (2 : ℝ) := fun x hx ↦ by
      have hlt : dist x c / r < 2 := (div_lt_iff₀ hr).2 (Metric.mem_ball.1 hx)
      rw [mul_comm (ENNReal.ofReal K_in)]
      gcongr
      exact Real.rpow_le_rpow
        (by have := div_nonneg (dist_nonneg (x := x) (y := c)) hr.le; linarith)
        (by linarith) (by positivity)
    calc ∫⁻ x in Metric.ball c (2 * r), ‖T f_a x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε))
      _ ≤ ∫⁻ x in Metric.ball c (2 * r), ENNReal.ofReal K_in * ‖T f_a x‖ₑ ^ (2 : ℝ) :=
        setLIntegral_mono_ae' measurableSet_ball (.of_forall hpt)
      _ ≤ ENNReal.ofReal K_in * ∫⁻ x, ‖T f_a x‖ₑ ^ (2 : ℝ) :=
        (setLIntegral_le_lintegral _ _).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (K_in * ‖T‖ ^ 2) * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]; gcongr
  have hout : ∫⁻ x in (Metric.ball c (2 * r))ᶜ, ‖T f_a x‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε)) ≤
      ENNReal.ofReal K_out * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
    let A0 : ℝ := (C : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (2 * ((n : ℝ) + δ)) * r ^ (-(2 * (n : ℝ)))
    have hpt_ae : ∀ᵐ x ∂((volume : Measure V).restrict (Metric.ball c (2 * r))ᶜ),
        ‖T f_a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε)) ≤
          ENNReal.ofReal A0 *
            ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + 2 * (δ - ε)))) := by
      filter_upwards [ae_restrict_mem measurableSet_ball.compl,
        ae_restrict_of_ae hdec] with x hx hdx
      have hx2r : 2 * r ≤ dist x c := not_lt.1 (by simpa [Metric.mem_ball] using hx)
      have hdist_pos : 0 < dist x c := lt_of_lt_of_le (by positivity) hx2r
      have hT_sq : ‖T f_a x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (((C : ℝ) * r ^ δ * dist x c ^ (-((n : ℝ) + δ))) ^ 2) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          ← Real.rpow_two]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hdx hx) zero_le_two)
      have h1add : 1 + dist x c / r ≤ (3 / 2 : ℝ) * (dist x c / r) := by
        have : 2 ≤ dist x c / r := (le_div_iff₀ hr).2 hx2r; linarith
      have hrpow_pos : (1 + dist x c / r) ^ ((n : ℝ) + 2 * ε) ≤
          ((3 / 2 : ℝ) * (dist x c / r)) ^ ((n : ℝ) + 2 * ε) :=
        Real.rpow_le_rpow (by positivity) h1add (by positivity)
      have hle_dist : ((2 / 3 : ℝ) * r) * (1 + dist x c / r) ≤ dist x c := by
        have h23 : (2 / 3 : ℝ) * (1 + dist x c / r) ≤ dist x c / r := by linarith
        calc ((2 / 3 : ℝ) * r) * (1 + dist x c / r)
          _ = r * ((2 / 3 : ℝ) * (1 + dist x c / r)) := by ring
          _ ≤ r * (dist x c / r) := mul_le_mul_of_nonneg_left h23 hr.le
          _ = dist x c := mul_div_cancel₀ _ hr.ne'
      have hstep2 : dist x c ^ (-((n : ℝ) + 2 * (δ - ε))) ≤
          (3 / 2 : ℝ) ^ ((n : ℝ) + 2 * (δ - ε)) * r ^ (-((n : ℝ) + 2 * (δ - ε))) *
            (1 + dist x c / r) ^ (-((n : ℝ) + 2 * (δ - ε))) := by
        have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle_dist
          (by linarith : -((n : ℝ) + 2 * (δ - ε)) ≤ 0)
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hr.le] at hrpow
        refine hrpow.trans_eq ?_
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      have hcomb : ((C : ℝ) * r ^ δ * dist x c ^ (-((n : ℝ) + δ))) ^ 2 *
          ((3 / 2 : ℝ) * (dist x c / r)) ^ ((n : ℝ) + 2 * ε) ≤
          A0 * ((1 + dist x c / r) ^ (-((n : ℝ) + 2 * (δ - ε)))) := by
        have hstep1 : ((C : ℝ) * r ^ δ * dist x c ^ (-((n : ℝ) + δ))) ^ 2 *
            ((3 / 2 : ℝ) * (dist x c / r)) ^ ((n : ℝ) + 2 * ε) =
            (C : ℝ) ^ 2 * (3 / 2 : ℝ) ^ ((n : ℝ) + 2 * ε) *
              r ^ (2 * δ - ((n : ℝ) + 2 * ε)) * dist x c ^ (-((n : ℝ) + 2 * (δ - ε))) := by
          rw [mul_pow, mul_pow, Real.mul_rpow (by positivity) (div_nonneg hdist_pos.le hr.le),
            Real.div_rpow hdist_pos.le hr.le, div_eq_mul_inv (dist x c ^ ((n : ℝ) + 2 * ε)),
            ← Real.rpow_natCast (r ^ δ) 2, ← Real.rpow_mul hr.le,
            ← Real.rpow_natCast (dist x c ^ (-((n : ℝ) + δ))) 2, ← Real.rpow_mul hdist_pos.le,
            ← Real.rpow_neg hr.le]
          calc _ = (C : ℝ) ^ 2 * (3 / 2 : ℝ) ^ ((n : ℝ) + 2 * ε) *
                (r ^ (δ * (2 : ℕ)) * r ^ (-((n : ℝ) + 2 * ε))) *
                (dist x c ^ (-((n : ℝ) + δ) * (2 : ℕ)) * dist x c ^ ((n : ℝ) + 2 * ε)) := by ring
            _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hdist_pos]; simp; ring_nf
        rw [hstep1]
        refine (mul_le_mul_of_nonneg_left hstep2 (by positivity)).trans_eq ?_
        have h32 : (3 / 2 : ℝ) ^ ((n : ℝ) + 2 * ε) * (3 / 2 : ℝ) ^ ((n : ℝ) + 2 * (δ - ε)) =
            (3 / 2 : ℝ) ^ (2 * ((n : ℝ) + δ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        have hr_eq : r ^ (2 * δ - ((n : ℝ) + 2 * ε)) * r ^ (-((n : ℝ) + 2 * (δ - ε))) =
            r ^ (-(2 * (n : ℝ))) := by rw [← Real.rpow_add hr]; congr 1; ring
        calc _ = ((C : ℝ) ^ 2 *
              ((3 / 2 : ℝ) ^ ((n : ℝ) + 2 * ε) * (3 / 2 : ℝ) ^ ((n : ℝ) + 2 * (δ - ε))) *
              (r ^ (2 * δ - ((n : ℝ) + 2 * ε)) * r ^ (-((n : ℝ) + 2 * (δ - ε))))) *
              (1 + dist x c / r) ^ (-((n : ℝ) + 2 * (δ - ε))) := by ring
          _ = A0 * (1 + dist x c / r) ^ (-((n : ℝ) + 2 * (δ - ε))) := by rw [h32, hr_eq]
      calc ‖T f_a x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε))
        _ ≤ ENNReal.ofReal (((C : ℝ) * r ^ δ * dist x c ^ (-((n : ℝ) + δ))) ^ 2 *
              ((3 / 2 : ℝ) * (dist x c / r)) ^ ((n : ℝ) + 2 * ε)) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul' hT_sq (ENNReal.ofReal_le_ofReal hrpow_pos)
        _ ≤ ENNReal.ofReal A0 *
              ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + 2 * (δ - ε)))) := by
          rw [← ENNReal.ofReal_mul (by dsimp [A0]; positivity)]
          exact ENNReal.ofReal_le_ofReal hcomb
    have htail := lintegral_one_add_div_rpow_le c hr (by linarith : 0 < 2 * (δ - ε))
    have hvol_inv : ENNReal.ofReal (r ^ (-(2 * (n : ℝ)))) * (volume : Measure V) (Metric.ball c r) =
        ENNReal.ofReal (V₁ ^ 2) * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
      rw [hB_vol, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [← Real.rpow_natCast r n, mul_inv, ← Real.rpow_neg hr.le,
        show -(2 * (n : ℝ)) = -(n : ℝ) + -(n : ℝ) by ring, Real.rpow_add hr]
      have hrr : r ^ (-(n : ℝ)) * r ^ (n : ℝ) = 1 := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
      calc r ^ (-(n : ℝ)) * r ^ (-(n : ℝ)) * (r ^ (n : ℝ) * V₁)
        _ = (r ^ (-(n : ℝ)) * r ^ (n : ℝ)) * r ^ (-(n : ℝ)) * V₁ := by ring
        _ = r ^ (-(n : ℝ)) * V₁ := by rw [hrr, one_mul]
        _ = V₁ ^ 2 * (r ^ (-(n : ℝ)) * V₁⁻¹) := by field_simp [hV₁_pos.ne']
    calc ∫⁻ x in (Metric.ball c (2 * r))ᶜ, ‖T f_a x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε))
      _ ≤ ∫⁻ x in (Metric.ball c (2 * r))ᶜ,
            ENNReal.ofReal A0 * ENNReal.ofReal ((1 + dist x c / r) ^ (-((n : ℝ) + 2 * (δ - ε)))) :=
        lintegral_mono_ae hpt_ae
      _ ≤ ENNReal.ofReal A0 *
            (ENNReal.ofReal C_geom_tail * (volume : Measure V) (Metric.ball c r)) :=
        (setLIntegral_le_lintegral _ _).trans
          ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le.trans (mul_le_mul_right htail _))
      _ = ENNReal.ofReal ((C : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (2 * ((n : ℝ) + δ)) * C_geom_tail) *
            (ENNReal.ofReal (r ^ (-(2 * (n : ℝ)))) * (volume : Measure V) (Metric.ball c r)) := by
        rw [← mul_assoc _ (ENNReal.ofReal C_geom_tail),
          ← ENNReal.ofReal_mul (by dsimp [A0]; positivity),
          show A0 * C_geom_tail = ((C : ℝ) ^ 2 * (3 / 2 : ℝ) ^ (2 * ((n : ℝ) + δ)) * C_geom_tail) *
            r ^ (-(2 * (n : ℝ))) by dsimp [A0]; ring,
          ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ = ENNReal.ofReal K_out * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
        rw [hvol_inv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp [K_out]; ring
  have hwt_sum : ∫⁻ x, ‖T f_a x‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal ((1 + dist x c / r) ^ ((n : ℝ) + 2 * ε)) ≤
      (M : ℝ≥0∞) ^ 2 * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
    rw [← lintegral_add_compl _ measurableSet_ball]
    calc (∫⁻ x in Metric.ball c (2 * r), _) + (∫⁻ x in (Metric.ball c (2 * r))ᶜ, _)
      _ ≤ ENNReal.ofReal (K_in * ‖T‖ ^ 2 + K_out) *
            ((volume : Measure V) (Metric.ball c r))⁻¹ := by
        rw [ENNReal.ofReal_add (by positivity) hK_out_nn, add_mul]; exact add_le_add hin hout
      _ = (M : ℝ≥0∞) ^ 2 * ((volume : Measure V) (Metric.ball c r))⁻¹ := by
        congr 1
        rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
          Real.coe_toNNReal _ (Real.sqrt_nonneg _),
          Real.sq_sqrt (add_nonneg (by positivity) hK_out_nn)]
  have hL1_bd := lintegral_enorm_le_of_weighted_L2 (Lp.aestronglyMeasurable (T f_a)) hr hε hwt_sum
  exact ⟨⟨Lp.aestronglyMeasurable (T f_a), hL1_bd.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)⟩, hwt_sum⟩

end HardyMolecule

end Analysis.CarlesonHardyInterop
