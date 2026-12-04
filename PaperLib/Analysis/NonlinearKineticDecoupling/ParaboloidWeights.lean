module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidFourier
public import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Polynomial Weights and Local Weighted Decoupling

Polynomially decaying weights `w_{c, R}^{(E)}(x) = (1 + ‖x - c‖ / R)^{-E}` on Euclidean space,
half-open coordinate cubes `euclidCube`, cube-tiling weight summation, local weighted decoupling,
and linear-scale weighted `L²` orthogonality for the Bourgain–Demeter paraboloid decoupling
theorem.

## Main declarations

* `MeasureTheory.euclidCube`, `MeasureTheory.measurableSet_euclidCube`,
  `MeasureTheory.volume_euclidCube`, `MeasureTheory.euclidCube_mono`.
* `MeasureTheory.weightExp`, `MeasureTheory.pbdWeight`, `MeasureTheory.polyMeasure`,
  `MeasureTheory.latticeSumConst`.
* `MeasureTheory.pbdWeight_peetre`, `MeasureTheory.polyWeight_mul_peetre`,
  `MeasureTheory.lintegral_polyWeight_le`, `MeasureTheory.sum_polyWeight_tile_le`.
* `MeasureTheory.localWeightedDecoupling_of_ball`, `MeasureTheory.localWeightedDecoupling`,
  `MeasureTheory.localWeightedOrthogonality`.
-/

@[expose] public section

open Set Function Finset Filter
open scoped BigOperators ENNReal NNReal FourierTransform InnerProductSpace Convolution
open scoped SchwartzMap

namespace MeasureTheory

/-! ### Half-open coordinate cubes in Euclidean space -/

section EuclidCube

/-- Half-open coordinate cube `[c, c + L)ⁿ` in `EuclideanSpace ℝ (Fin n)`. -/
def euclidCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, c i ≤ x i ∧ x i < c i + L}

/-- Membership characterization for the half-open coordinate cube `euclidCube c L`. -/
@[simp] lemma mem_euclidCube_iff {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {L : ℝ} :
    x ∈ euclidCube c L ↔ ∀ i, c i ≤ x i ∧ x i < c i + L := Iff.rfl

/-- Every half-open coordinate cube `euclidCube c L` is measurable. -/
lemma measurableSet_euclidCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    MeasurableSet (euclidCube c L) := by
  have h : euclidCube c L = ⋂ i : Fin n,
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ico (c i) (c i + L) := by
    ext x; simp [euclidCube, Set.Ico]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

/-- The Lebesgue measure of `euclidCube c L` is `ENNReal.ofReal (L ^ n)` for `0 ≤ L`. -/
lemma volume_euclidCube {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 ≤ L) :
    volume (euclidCube c L) = ENNReal.ofReal (L ^ n) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  let S : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Set.Ico (c i) (c i + L)
  have hpre : euclidCube c L = e ⁻¹' S := by ext x; simp [euclidCube, S, e, Set.Ico]
  have hSm : NullMeasurableSet S volume :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet
  rw [hpre, hmp.measure_preimage hSm, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow hL]

/-- Monotonicity of `euclidCube c L` in the side length `L`. -/
lemma euclidCube_mono {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    euclidCube c L₁ ⊆ euclidCube c L₂ := fun _ hx i ↦
  ⟨(hx i).1, lt_of_lt_of_le (hx i).2 (add_le_add le_rfl h)⟩

end EuclidCube

/-! ### Polynomial weights, Peetre's inequality, and lattice summability -/

section PolyWeights

/-- Default decay exponent `4(d + 2)²` for paraboloid polynomial weights on `ℝ^{d + 1}`. -/
def weightExp (d : ℕ) : ℝ := 4 * ((d : ℝ) + 2) ^ 2

/-- The default decay exponent `weightExp d` strictly exceeds the ambient dimension `d + 1`. -/
lemma weightExp_gt_dim (d : ℕ) : ((d + 1 : ℕ) : ℝ) < weightExp d := by
  simp only [weightExp]; push_cast; nlinarith

/-- The default decay exponent `weightExp d` is strictly positive. -/
lemma weightExp_pos (d : ℕ) : 0 < weightExp d := by
  have h1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  exact h1.trans (weightExp_gt_dim d)

/-- Polynomial weight `w_{c, R}^{(E)}(x) = (1 + ‖x - c‖ / R)^{-E}` valued in `ℝ≥0∞`. -/
noncomputable def pbdWeight {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))

/-- Weighted Lebesgue measure `w_{c, R}^{(E)}(x) dx` on `ℝ^n`. -/
noncomputable def polyMeasure {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (pbdWeight E c R)

/-- Definitional unfolding of `pbdWeight`. -/
lemma polyWeight_def {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pbdWeight E c R x = ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E)) := rfl

/-- Definitional unfolding of `polyMeasure`. -/
lemma polyMeasure_def {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    polyMeasure E c R = volume.withDensity (pbdWeight E c R) := rfl

/-- Evaluating `pbdWeight E c R` at its center `c` gives `1`. -/
@[simp] lemma polyWeight_self {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    pbdWeight E c R c = 1 := by
  simp [pbdWeight]

/-- `pbdWeight E c R x` is symmetric in the center `c` and point `x`. -/
lemma polyWeight_comm {n : ℕ} (E : ℝ) (c x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    pbdWeight E c R x = pbdWeight E x R c := by
  simp [pbdWeight, norm_sub_rev]

/-- For `0 ≤ E` and `0 < R`, `pbdWeight E c R x ≤ 1`. -/
lemma polyWeight_le_one {n : ℕ} {E : ℝ} (hE : 0 ≤ E) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    pbdWeight E c R x ≤ 1 := by
  rw [pbdWeight, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbase : 1 ≤ 1 + ‖x - c‖ / R := by
    linarith [div_nonneg (norm_nonneg (x - c)) hR.le]
  exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)

/-- For `0 < R`, `pbdWeight E c R x` is strictly positive. -/
lemma pbdWeight_pos {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    0 < pbdWeight E c R x := by
  rw [pbdWeight, ENNReal.ofReal_pos]
  exact Real.rpow_pos_of_pos (by linarith [div_nonneg (norm_nonneg (x - c)) hR.le]) _

/-- `pbdWeight E c R x` is always finite in `ℝ≥0∞`. -/
lemma polyWeight_ne_top {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : pbdWeight E c R x ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- For `0 < R`, `pbdWeight E c R` is continuous. -/
lemma pbd_cont_wt {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    Continuous (pbdWeight E c R) := by
  change Continuous fun x ↦ pbdWeight E c R x
  simp_rw [polyWeight_def]
  refine ENNReal.continuous_ofReal.comp ?_
  refine Continuous.rpow_const ?_ fun x ↦ Or.inl ?_
  · fun_prop
  · linarith [div_nonneg (norm_nonneg (x - c)) hR.le]

/-- For `0 < R`, `pbdWeight E c R` is measurable. -/
lemma measurable_polyWeight {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    Measurable (pbdWeight E c R) :=
  (pbd_cont_wt E c hR).measurable

/-- `pbdWeight` turns addition of decay exponents into pointwise multiplication. -/
lemma polyWeight_add_exp {n : ℕ} (E₁ E₂ : ℝ) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    pbdWeight (E₁ + E₂) c R x = pbdWeight E₁ c R x * pbdWeight E₂ c R x := by
  have hb : 0 < 1 + ‖x - c‖ / R := by linarith [div_nonneg (norm_nonneg (x - c)) hR.le]
  simp only [pbdWeight, neg_add, Real.rpow_add hb]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]

/-- `pbdWeight` is antitone in the decay exponent `E` for `0 < R`. -/
lemma polyWeight_mono_exp {n : ℕ} {E₁ E₂ : ℝ} (hE : E₁ ≤ E₂) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    pbdWeight E₂ c R x ≤ pbdWeight E₁ c R x := by
  have hb : 1 ≤ 1 + ‖x - c‖ / R := by linarith [div_nonneg (norm_nonneg (x - c)) hR.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hb (by linarith))

/-- For `0 ≤ E`, `pbdWeight` is monotone in the positive radius `R`. -/
lemma polyWeight_mono_radius {n : ℕ} {E : ℝ} (hE : 0 ≤ E) (c : EuclideanSpace ℝ (Fin n))
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) (x : EuclideanSpace ℝ (Fin n)) :
    pbdWeight E c R₁ x ≤ pbdWeight E c R₂ x := by
  have hR₂ : 0 < R₂ := hR₁.trans_le hR
  have h1 : 0 < 1 + ‖x - c‖ / R₂ := by linarith [div_nonneg (norm_nonneg (x - c)) hR₂.le]
  have hle : 1 + ‖x - c‖ / R₂ ≤ 1 + ‖x - c‖ / R₁ := by
    linarith [div_le_div_of_nonneg_left (norm_nonneg (x - c)) hR₁ hR]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos h1 hle (by linarith))

/-- Scaling the radius by `t ≥ 1` increases `pbdWeight` by at most `t^E`. -/
lemma polyWeight_scale_radius {n : ℕ} {E : ℝ} (hE : 0 ≤ E) (c : EuclideanSpace ℝ (Fin n))
    {R t : ℝ} (hR : 0 < R) (ht : 1 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    pbdWeight E c (t * R) x ≤ ENNReal.ofReal (t ^ E) * pbdWeight E c R x := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htR : 0 < t * R := mul_pos ht0 hR
  have hb1 : 0 < 1 + ‖x - c‖ / (t * R) := by linarith [div_nonneg (norm_nonneg (x - c)) htR.le]
  have hb2 : 0 < 1 + ‖x - c‖ / R := by linarith [div_nonneg (norm_nonneg (x - c)) hR.le]
  have hineq : 1 + ‖x - c‖ / R ≤ t * (1 + ‖x - c‖ / (t * R)) := by
    have hdiv : t * (‖x - c‖ / (t * R)) = ‖x - c‖ / R := by field_simp
    nlinarith [div_nonneg (norm_nonneg (x - c)) hR.le]
  rw [pbdWeight, pbdWeight, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le E)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 + ‖x - c‖ / (t * R)) ^ (-E)
      = t ^ E * (t * (1 + ‖x - c‖ / (t * R))) ^ (-E) := by
          rw [Real.mul_rpow ht0.le hb1.le, ← mul_assoc, ← Real.rpow_add ht0, add_neg_cancel,
            Real.rpow_zero, one_mul]
    _ ≤ t ^ E * (1 + ‖x - c‖ / R) ^ (-E) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb2 hineq (by linarith))
            (Real.rpow_nonneg ht0.le E)

/-- **Peetre's inequality** for `pbdWeight`: shifting the evaluation point costs
`(1 + ‖x - y‖ / R)^E`. -/
lemma pbdWeight_peetre {n : ℕ} {E : ℝ} (hE : 0 ≤ E) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (x y : EuclideanSpace ℝ (Fin n)) :
    pbdWeight E c R x ≤ pbdWeight E c R y * ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E) := by
  have hbx : 0 < 1 + ‖x - c‖ / R := by linarith [div_nonneg (norm_nonneg (x - c)) hR.le]
  have hby : 0 < 1 + ‖y - c‖ / R := by linarith [div_nonneg (norm_nonneg (y - c)) hR.le]
  have hbxy : 0 < 1 + ‖x - y‖ / R := by linarith [div_nonneg (norm_nonneg (x - y)) hR.le]
  have htri : 1 + ‖y - c‖ / R ≤ (1 + ‖x - c‖ / R) * (1 + ‖x - y‖ / R) := by
    have hnorm : ‖y - c‖ ≤ ‖x - c‖ + ‖x - y‖ := by
      calc ‖y - c‖ = ‖(x - c) - (x - y)‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖x - y‖ := norm_sub_le _ _
    have hdiv : ‖y - c‖ / R ≤ ‖x - c‖ / R + ‖x - y‖ / R := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hnorm hR.le
    have hprod : 0 ≤ (‖x - c‖ / R) * (‖x - y‖ / R) := by positivity
    nlinarith
  rw [pbdWeight, pbdWeight, ← ENNReal.ofReal_mul (Real.rpow_nonneg hby.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ((1 + ‖x - c‖ / R) * (1 + ‖x - y‖ / R)) ^ (-E) ≤ (1 + ‖y - c‖ / R) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos hby htri (by linarith)
  rw [Real.mul_rpow hbx.le hbxy.le] at h1
  calc (1 + ‖x - c‖ / R) ^ (-E)
      = ((1 + ‖x - c‖ / R) ^ (-E) * (1 + ‖x - y‖ / R) ^ (-E)) * (1 + ‖x - y‖ / R) ^ E := by
          rw [mul_assoc, ← Real.rpow_add hbxy, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (1 + ‖y - c‖ / R) ^ (-E) * (1 + ‖x - y‖ / R) ^ E :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hbxy.le E)

/-- Exact cancellation form of Peetre's inequality:
`w_{y, R}^{(E₁ + E₂)}(x) * w_{c, R}^{(E₁)}(y) ≤ w_{y, R}^{(E₂)}(x) * w_{c, R}^{(E₁)}(x)`. -/
lemma polyWeight_mul_peetre {n : ℕ} {E₁ E₂ : ℝ} (hE₁ : 0 ≤ E₁)
    (c x y : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    pbdWeight (E₁ + E₂) y R x * pbdWeight E₁ c R y ≤
      pbdWeight E₂ y R x * pbdWeight E₁ c R x := by
  have hbxy : 0 < 1 + ‖x - y‖ / R := by linarith [div_nonneg (norm_nonneg (x - y)) hR.le]
  have hp := pbdWeight_peetre hE₁ c hR y x
  rw [norm_sub_rev] at hp
  calc pbdWeight (E₁ + E₂) y R x * pbdWeight E₁ c R y
      = (pbdWeight E₂ y R x * pbdWeight E₁ y R x) * pbdWeight E₁ c R y := by
          rw [polyWeight_add_exp E₁ E₂ y hR x, mul_comm (pbdWeight E₁ y R x)]
    _ ≤ (pbdWeight E₂ y R x * pbdWeight E₁ y R x) *
          (pbdWeight E₁ c R x * ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E₁)) :=
          mul_le_mul_right hp _
    _ = pbdWeight E₂ y R x * pbdWeight E₁ c R x *
          (pbdWeight E₁ y R x * ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E₁)) := by ring
    _ = pbdWeight E₂ y R x * pbdWeight E₁ c R x := by
          have hcan : pbdWeight E₁ y R x * ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E₁) = 1 := by
            rw [pbdWeight, ← ENNReal.ofReal_mul (Real.rpow_nonneg hbxy.le _),
              ← Real.rpow_add hbxy, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
          rw [hcan, mul_one]

/-- Shifting the center of `pbdWeight` by distance `≤ A * R` costs at most `(1 + A)^E`. -/
lemma polyWeight_le_of_dist {n : ℕ} {E A : ℝ} (hE : 0 ≤ E)
    {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hdist : ‖c₁ - c₂‖ ≤ A * R)
    (x : EuclideanSpace ℝ (Fin n)) :
    pbdWeight E c₁ R x ≤ ENNReal.ofReal ((1 + A) ^ E) * pbdWeight E c₂ R x := by
  have h1 := pbdWeight_peetre hE x hR c₁ c₂
  rw [polyWeight_comm E x c₁, polyWeight_comm E x c₂, mul_comm] at h1
  refine h1.trans (mul_le_mul_left ?_ _)
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (by linarith [div_nonneg (norm_nonneg (c₁ - c₂)) hR.le]) ?_ hE)
  have hdiv : ‖c₁ - c₂‖ / R ≤ A := (div_le_iff₀ hR).2 hdist
  linarith

/-- On `euclidCube c R`, `‖x - c‖ ≤ n * R`. -/
lemma norm_sub_le_dim_mul_of_mem_euclidCube {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : 0 ≤ R) (hx : x ∈ euclidCube c R) : ‖x - c‖ ≤ (n : ℝ) * R := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  calc ∑ i : Fin n, ‖(x - c) i‖ ^ 2
      ≤ ∑ _i : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi := hx i
          rw [PiLp.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith [hi.1])]
          exact sq_le_sq' (by linarith [hi.1]) (by linarith [hi.2])
    _ = (n : ℝ) * R ^ 2 := by simp
    _ ≤ (n : ℝ) ^ 2 * R ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hn2 (sq_nonneg R)
    _ = ((n : ℝ) * R) ^ 2 := by ring

/-- Lower bound for `pbdWeight E c R` on `euclidCube c R`. -/
lemma polyWeight_ge_on_euclidCube {n : ℕ} {E : ℝ} (hE : 0 ≤ E)
    {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hx : x ∈ euclidCube c R) :
    ENNReal.ofReal ((1 + (n : ℝ)) ^ (-E)) ≤ pbdWeight E c R x := by
  rw [pbdWeight]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
    (by linarith [div_nonneg (norm_nonneg (x - c)) hR.le]) ?_ (by linarith))
  have hdiv : ‖x - c‖ / R ≤ (n : ℝ) :=
    (div_le_iff₀ hR).2 (norm_sub_le_dim_mul_of_mem_euclidCube hR.le hx)
  linarith

/-- Integer lattice embedding `ℤ^n → ℝ^n`. -/
noncomputable def toEuclidInt {n : ℕ} (m : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (m i : ℝ)

/-- Coordinate evaluation of `toEuclidInt m`. -/
@[simp] lemma toEuclidInt_apply {n : ℕ} (m : Fin n → ℤ) (i : Fin n) :
    toEuclidInt m i = (m i : ℝ) := rfl

/-- Finite grid embedding `(Fin K)^n → ℝ^n`. -/
noncomputable def toEuclidNat {n K : ℕ} (m : Fin n → Fin K) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((m i : ℕ) : ℝ)

/-- Coordinate evaluation of `toEuclidNat m`. -/
@[simp] lemma toEuclidNat_apply {n K : ℕ} (m : Fin n → Fin K) (i : Fin n) :
    toEuclidNat m i = ((m i : ℕ) : ℝ) := rfl

/-- Discrete lattice sum constant `∑_{m ∈ ℤ^n} (1 + ‖m‖)^{-E}` in `ℝ≥0∞`. -/
noncomputable def latticeSumConst (n : ℕ) (E : ℝ) : ℝ≥0∞ :=
  ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E))

/-- The discrete lattice sum `latticeSumConst n E` is at least `1` (from `m = 0`). -/
lemma one_le_latticeSumConst (n : ℕ) (E : ℝ) : 1 ≤ latticeSumConst n E := by
  have h0 : ENNReal.ofReal ((1 + ‖toEuclidInt (0 : Fin n → ℤ)‖) ^ (-E)) = 1 := by
    have hz : toEuclidInt (0 : Fin n → ℤ) = 0 := by ext i; simp [toEuclidInt]
    simp [hz]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal ((1 + ‖toEuclidInt (0 : Fin n → ℤ)‖) ^ (-E)) := h0.symm
    _ ≤ latticeSumConst n E :=
        le_tsum (fun m : Fin n → ℤ ↦ ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E))) 0

private lemma tsum_int_rpow_lt_top {α : ℝ} (hα : 1 < α) :
    (∑' k : ℤ, ENNReal.ofReal ((1 + |(k : ℝ)|) ^ (-α))) < ∞ := by
  have hsum_nat : Summable fun m : ℕ ↦ (1 + (m : ℝ)) ^ (-α) := by
    have hbase : Summable fun m : ℕ ↦ ((m : ℝ) ^ α)⁻¹ := Real.summable_nat_rpow_inv.2 hα
    have hshift : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ α)⁻¹ :=
      (summable_nat_add_iff 1).2 hbase
    refine hshift.congr fun m ↦ ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one, add_comm]
  have hnat_lt : (∑' m : ℕ, ENNReal.ofReal ((1 + (m : ℝ)) ^ (-α))) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ Real.rpow_nonneg (by positivity) _) hsum_nat]
    exact ENNReal.ofReal_lt_top
  let g : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 + |(k : ℝ)|) ^ (-α))
  have hsplit : (∑' k : ℤ, g k) ≤
      (∑' m : ℕ, ENNReal.ofReal ((1 + (m : ℝ)) ^ (-α))) +
        ∑' m : ℕ, ENNReal.ofReal ((1 + (m : ℝ)) ^ (-α)) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ ↦ 0 ≤ k)]
    refine add_le_add ?_ ?_
    · have hpos : ∑ k ∈ s.filter (fun k : ℤ ↦ 0 ≤ k), g k =
          ∑ m ∈ (s.filter (fun k : ℤ ↦ 0 ≤ k)).image Int.toNat,
            ENNReal.ofReal ((1 + (m : ℝ)) ^ (-α)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk0 : 0 ≤ k := (Finset.mem_filter.1 hk).2
          have hkcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hk0
          simp only [g, hkcast, abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk0)]
        · intro a ha b hb hab
          have ha0 : 0 ≤ a := (Finset.mem_filter.1 ha).2
          have hb0 : 0 ≤ b := (Finset.mem_filter.1 hb).2
          omega
      rw [hpos]
      exact sum_le_tsum _
    · let fneg : ℤ → ℕ := fun k ↦ (-k - 1).toNat
      have hneg : ∑ k ∈ s.filter (fun k : ℤ ↦ ¬ (0 ≤ k)), g k ≤
          ∑ m ∈ (s.filter (fun k : ℤ ↦ ¬ (0 ≤ k))).image fneg,
            ENNReal.ofReal ((1 + (m : ℝ)) ^ (-α)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_le_sum fun k hk ↦ ?_
          have hklt : k < 0 := not_le.1 (Finset.mem_filter.1 hk).2
          have hfm : ((fneg k : ℕ) : ℝ) + 1 = |(k : ℝ)| := by
            have hkint : ((fneg k : ℕ) : ℤ) + 1 = -k := by simp only [fneg]; omega
            have hkr : ((fneg k : ℕ) : ℝ) + 1 = -(k : ℝ) := by exact_mod_cast hkint
            rw [hkr, abs_of_neg (show (k : ℝ) < 0 by exact_mod_cast hklt)]
          refine ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
        · intro a ha b hb hab
          have ha0 : a < 0 := not_le.1 (Finset.mem_filter.1 ha).2
          have hb0 : b < 0 := not_le.1 (Finset.mem_filter.1 hb).2
          simp only [fneg] at hab
          omega
      exact hneg.trans (sum_le_tsum _)
  exact hsplit.trans_lt (ENNReal.add_lt_top.2 ⟨hnat_lt, hnat_lt⟩)

private lemma tsum_fin_int_prod_eq {n : ℕ} (g : ℤ → ℝ≥0∞) :
    (∑' m : Fin n → ℤ, ∏ i : Fin n, g (m i)) = (∑' k : ℤ, g k) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, tsum_fintype]
    simp
  | succ n ih =>
    rw [pow_succ']
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun m ↦ (m 0, fun j ↦ m j.succ)
        left_inv := fun ⟨k, m⟩ ↦ by ext <;> simp
        right_inv := fun m ↦ by ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i }
    rw [← Equiv.tsum_eq e]
    calc ∑' p : ℤ × (Fin n → ℤ), ∏ i : Fin (n + 1), g (e p i)
        = ∑' p : ℤ × (Fin n → ℤ), g p.1 * ∏ j : Fin n, g (p.2 j) := by
            refine tsum_congr fun p ↦ ?_
            rw [Fin.prod_univ_succ]
            simp [e]
      _ = ∑' k : ℤ, ∑' m : Fin n → ℤ, g k * ∏ j : Fin n, g (m j) := tsum_prod'
      _ = ∑' k : ℤ, g k * ∑' m : Fin n → ℤ, ∏ j : Fin n, g (m j) :=
            tsum_congr fun k ↦ ENNReal.tsum_mul_left
      _ = (∑' k : ℤ, g k) * ∑' m : Fin n → ℤ, ∏ j : Fin n, g (m j) := ENNReal.tsum_mul_right
      _ = (∑' k : ℤ, g k) * (∑' k : ℤ, g k) ^ n := by rw [ih]

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Finiteness of the `n`-dimensional lattice sum `∑_{m ∈ ℤ^n} (1 + ‖m‖)^{-E}` for `E > n`. -/
lemma latticeSumConst_lt_top {n : ℕ} {E : ℝ} (hE : (n : ℝ) < E) :
    latticeSumConst n E < ∞ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [latticeSumConst, tsum_fintype]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set α : ℝ := E / (n : ℝ)
  have hα : 1 < α := (one_lt_div hnR).2 hE
  have h1d := tsum_int_rpow_lt_top hα
  have hle : latticeSumConst n E ≤ (∑' k : ℤ, ENNReal.ofReal ((1 + |(k : ℝ)|) ^ (-α))) ^ n := by
    rw [← tsum_fin_int_prod_eq]
    refine tsum_le_tsum fun m ↦ ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod_le : ∏ i : Fin n, (1 + |(m i : ℝ)|) ≤ (1 + ‖toEuclidInt m‖) ^ n := by
      calc ∏ i : Fin n, (1 + |(m i : ℝ)|)
          ≤ ∏ _i : Fin n, (1 + ‖toEuclidInt m‖) := by
              gcongr with i _
              have hcoord : |(m i : ℝ)| ≤ ‖toEuclidInt m‖ := by
                simpa [Real.norm_eq_abs, toEuclidInt] using PiLp.norm_apply_le (toEuclidInt m) i
              linarith
        _ = (1 + ‖toEuclidInt m‖) ^ n := by simp
    have hpos_prod : 0 < ∏ i : Fin n, (1 + |(m i : ℝ)|) :=
      Finset.prod_pos fun i _ ↦ by positivity
    calc (1 + ‖toEuclidInt m‖) ^ (-E)
        = ((1 + ‖toEuclidInt m‖) ^ n) ^ (-α) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; simp only [α]; field_simp
      _ ≤ (∏ i : Fin n, (1 + |(m i : ℝ)|)) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hpos_prod hprod_le (by linarith)
      _ = ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ (-α) :=
            finset_prod_rpow_eq Finset.univ _ (fun i _ ↦ by positivity) (-α)
  exact hle.trans_lt (ENNReal.pow_lt_top h1d)

/-- `latticeSumConst n E` is finite whenever `n < E`. -/
lemma latticeSumConst_ne_top {n : ℕ} {E : ℝ} (hE : (n : ℝ) < E) :
    latticeSumConst n E ≠ ∞ := (latticeSumConst_lt_top hE).ne

/-! ### Cube tilings, integral bounds, and Minkowski swap -/

/-- Decompose any `lintegral` on `ℝ^n` over the integer grid of cubes of side `R`. -/
lemma lintegral_tile_int {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' m : Fin n → ℤ, ∫⁻ x in euclidCube (c + R • toEuclidInt m) R, f x := by
  let Q : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ euclidCube (c + R • toEuclidInt m) R
  have hunion : (⋃ m : Fin n → ℤ, Q m) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨fun i ↦ ⌊(x i - c i) / R⌋, fun i ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclidInt_apply]
    have hfl := Int.floor_le ((x i - c i) / R)
    have hlt := Int.lt_floor_add_one ((x i - c i) / R)
    have h1 : (⌊(x i - c i) / R⌋ : ℝ) * R ≤ x i - c i := (le_div_iff₀ hR).1 hfl
    have h2 : x i - c i < ((⌊(x i - c i) / R⌋ : ℝ) + 1) * R := (div_lt_iff₀ hR).1 hlt
    constructor <;> nlinarith
  have hdisj : Pairwise (Disjoint on Q) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
    ext i
    have h1 := hx₁ i
    have h2 := hx₂ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclidInt_apply] at h1 h2
    have hlt1 : (m₁ i : ℝ) < (m₂ i : ℝ) + 1 := by nlinarith
    have hlt2 : (m₂ i : ℝ) < (m₁ i : ℝ) + 1 := by nlinarith
    have hi1 : m₁ i < m₂ i + 1 := by exact_mod_cast hlt1
    have hi2 : m₂ i < m₁ i + 1 := by exact_mod_cast hlt2
    omega
  rw [← setLIntegral_univ, ← hunion,
    lintegral_iUnion (fun m ↦ measurableSet_euclidCube _ _) hdisj]

/-- Uniform lattice sum bound:
`∑_{m ∈ ℤ^n} w_{c + R m, R}^{(E)}(x) ≤ (1 + n)^E * latticeSumConst`. -/
lemma tsum_polyWeight_shift_le {n : ℕ} {E : ℝ} (hE : 0 ≤ E) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' m : Fin n → ℤ, pbdWeight E (c + R • toEuclidInt m) R x) ≤
      ENNReal.ofReal ((1 + (n : ℝ)) ^ E) * latticeSumConst n E := by
  let m₀ : Fin n → ℤ := fun i ↦ ⌊(x i - c i) / R⌋
  have hx_mem : x ∈ euclidCube (c + R • toEuclidInt m₀) R := fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclidInt_apply, m₀]
    have h1 : (⌊(x i - c i) / R⌋ : ℝ) * R ≤ x i - c i :=
      (le_div_iff₀ hR).1 (Int.floor_le ((x i - c i) / R))
    have h2 : x i - c i < ((⌊(x i - c i) / R⌋ : ℝ) + 1) * R :=
      (div_lt_iff₀ hR).1 (Int.lt_floor_add_one ((x i - c i) / R))
    constructor <;> nlinarith
  have hdist : ‖x - (c + R • toEuclidInt m₀)‖ ≤ (n : ℝ) * R :=
    norm_sub_le_dim_mul_of_mem_euclidCube hR.le hx_mem
  have hshift : ∀ m : Fin n → ℤ,
      pbdWeight E (c + R • toEuclidInt m) R x ≤
        ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
          ENNReal.ofReal ((1 + ‖toEuclidInt (m - m₀)‖) ^ (-E)) := fun m ↦ by
    have hp := pbdWeight_peetre hE (c + R • toEuclidInt m) hR x (c + R • toEuclidInt m₀)
    have hnorm_eq : ‖(c + R • toEuclidInt m₀) - (c + R • toEuclidInt m)‖ / R =
        ‖toEuclidInt (m - m₀)‖ := by
      have hsub : (c + R • toEuclidInt m₀) - (c + R • toEuclidInt m) =
          (-R) • toEuclidInt (m - m₀) := by
        ext i; simp [toEuclidInt]; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hR, mul_div_cancel_left₀ _ hR.ne']
    have hw_eq : pbdWeight E (c + R • toEuclidInt m) R (c + R • toEuclidInt m₀) =
        ENNReal.ofReal ((1 + ‖toEuclidInt (m - m₀)‖) ^ (-E)) := by
      rw [pbdWeight, hnorm_eq]
    rw [hw_eq, mul_comm] at hp
    refine hp.trans (mul_le_mul_left ?_ _)
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (by linarith [div_nonneg (norm_nonneg (x - (c + R • toEuclidInt m₀))) hR.le]) ?_ hE)
    have hdiv : ‖x - (c + R • toEuclidInt m₀)‖ / R ≤ (n : ℝ) := (div_le_iff₀ hR).2 hdist
    linarith
  calc ∑' m : Fin n → ℤ, pbdWeight E (c + R • toEuclidInt m) R x
      ≤ ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
          ENNReal.ofReal ((1 + ‖toEuclidInt (m - m₀)‖) ^ (-E)) := tsum_le_tsum hshift
    _ = ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
          ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖toEuclidInt (m - m₀)‖) ^ (-E)) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((1 + (n : ℝ)) ^ E) * latticeSumConst n E := by
        congr 1
        exact Equiv.tsum_eq (Equiv.subRight m₀)
          (fun m : Fin n → ℤ ↦ ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E)))

/-- `L¹` integral bound for `pbdWeight E c R`: scales as `R^n`. -/
lemma lintegral_polyWeight_le {n : ℕ} {E : ℝ} (hE : 0 ≤ E) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ x, pbdWeight E c R x ≤
      ENNReal.ofReal (R ^ n) * ENNReal.ofReal ((1 + (n : ℝ)) ^ E) * latticeSumConst n E := by
  rw [lintegral_tile_int c hR]
  have hterm : ∀ m : Fin n → ℤ,
      ∫⁻ x in euclidCube (c + R • toEuclidInt m) R, pbdWeight E c R x ≤
        ENNReal.ofReal (R ^ n) * ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
          ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E)) := fun m ↦ by
    have hbound : ∀ x ∈ euclidCube (c + R • toEuclidInt m) R,
        pbdWeight E c R x ≤ ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
          ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E)) := fun x hx ↦ by
      have hp := pbdWeight_peetre hE c hR x (c + R • toEuclidInt m)
      have hnorm : ‖(c + R • toEuclidInt m) - c‖ / R = ‖toEuclidInt m‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
          mul_div_cancel_left₀ _ hR.ne']
      have hw_cm : pbdWeight E c R (c + R • toEuclidInt m) =
          ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E)) := by
        rw [pbdWeight, hnorm]
      rw [hw_cm, mul_comm] at hp
      refine hp.trans (mul_le_mul_left ?_ _)
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (by linarith [div_nonneg (norm_nonneg (x - (c + R • toEuclidInt m))) hR.le]) ?_ hE)
      have hdiv : ‖x - (c + R • toEuclidInt m)‖ / R ≤ (n : ℝ) :=
        (div_le_iff₀ hR).2 (norm_sub_le_dim_mul_of_mem_euclidCube hR.le hx)
      linarith
    calc ∫⁻ x in euclidCube (c + R • toEuclidInt m) R, pbdWeight E c R x
        ≤ ∫⁻ _x in euclidCube (c + R • toEuclidInt m) R,
            ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
              ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E)) :=
          setLIntegral_mono' (measurableSet_euclidCube _ _) hbound
      _ = ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
            ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E)) *
            volume (euclidCube (c + R • toEuclidInt m) R) := by rw [setLIntegral_const]
      _ = ENNReal.ofReal (R ^ n) * ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
            ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E)) := by
          rw [volume_euclidCube _ hR.le]; ring
  calc ∑' m : Fin n → ℤ, ∫⁻ x in euclidCube (c + R • toEuclidInt m) R, pbdWeight E c R x
      ≤ ∑' m : Fin n → ℤ, ENNReal.ofReal (R ^ n) * ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
          ENNReal.ofReal ((1 + ‖toEuclidInt m‖) ^ (-E)) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (R ^ n) * ENNReal.ofReal ((1 + (n : ℝ)) ^ E) * latticeSumConst n E :=
        ENNReal.tsum_mul_left

/-- Constant for summing polynomial weights over a finite cube tiling. -/
noncomputable def tileWeightConst (n : ℕ) (E : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + 2 * (n : ℝ)) ^ E) * ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
      latticeSumConst n E +
    ENNReal.ofReal ((4 : ℝ) ^ E)

/-- `tileWeightConst n E` is finite whenever `n < E`. -/
lemma tileWeightConst_ne_top {n : ℕ} {E : ℝ} (hE : (n : ℝ) < E) :
    tileWeightConst n E ≠ ∞ :=
  ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (latticeSumConst_ne_top hE), ENNReal.ofReal_ne_top⟩

/-- **Finite cube-tiling weight sum**: summing `w_{c + r m, r}^{(E)}(x)` over `m ∈ (Fin K)^n`
is bounded by `tileWeightConst n E * w_{c, K * r}^{(E)}(x)` uniformly in `K ≥ 1`, `r > 0`, `x`. -/
lemma sum_polyWeight_tile_le {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) {E : ℝ} (hE : (n : ℝ) ≤ E)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ m : Fin n → Fin K, pbdWeight E (c + r • toEuclidNat m) r x) ≤
      tileWeightConst n E * pbdWeight E c ((K : ℝ) * r) x := by
  have hE0 : 0 ≤ E := (Nat.cast_nonneg n).trans hE
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKr : 0 < (K : ℝ) * r := mul_pos hKpos hr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hnear : ‖x - c‖ ≤ 2 * (n : ℝ) * ((K : ℝ) * r)
  · -- Near regime: `w_{c, K r}^{(E)}(x) ≥ (1 + 2 n)^{-E}` and finite sum ≤ full lattice sum
    have hw_low : 1 ≤ ENNReal.ofReal ((1 + 2 * (n : ℝ)) ^ E) * pbdWeight E c ((K : ℝ) * r) x := by
      have hb : 0 < 1 + ‖x - c‖ / ((K : ℝ) * r) := by
        linarith [div_nonneg (norm_nonneg (x - c)) hKr.le]
      have hdiv : ‖x - c‖ / ((K : ℝ) * r) ≤ 2 * (n : ℝ) := (div_le_iff₀ hKr).2 hnear
      rw [pbdWeight, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) E),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : (1 + 2 * (n : ℝ)) ^ (-E) ≤ (1 + ‖x - c‖ / ((K : ℝ) * r)) ^ (-E) :=
        Real.rpow_le_rpow_of_nonpos hb (by linarith) (by linarith)
      calc (1 : ℝ) = (1 + 2 * (n : ℝ)) ^ E * (1 + 2 * (n : ℝ)) ^ (-E) := by
              rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
        _ ≤ (1 + 2 * (n : ℝ)) ^ E * (1 + ‖x - c‖ / ((K : ℝ) * r)) ^ (-E) :=
              mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by positivity) E)
    let emb : (Fin n → Fin K) → (Fin n → ℤ) := fun m i ↦ ((m i : ℕ) : ℤ)
    have hemb_inj : Function.Injective emb := fun m₁ m₂ h ↦ by
      ext i
      have hi : ((m₁ i : ℕ) : ℤ) = ((m₂ i : ℕ) : ℤ) := congrFun h i
      exact_mod_cast hi
    have hsum_le : (∑ m : Fin n → Fin K, pbdWeight E (c + r • toEuclidNat m) r x) ≤
        ∑' m : Fin n → ℤ, pbdWeight E (c + r • toEuclidInt m) r x := by
      have heq : ∑ m : Fin n → Fin K, pbdWeight E (c + r • toEuclidNat m) r x =
          ∑ m ∈ Finset.univ.image emb, pbdWeight E (c + r • toEuclidInt m) r x := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hpt : toEuclidNat m = toEuclidInt (emb m) := by
          ext i; simp [toEuclidNat, toEuclidInt, emb]
        rw [hpt]
      rw [heq]
      exact sum_le_tsum _
    calc ∑ m : Fin n → Fin K, pbdWeight E (c + r • toEuclidNat m) r x
        ≤ ENNReal.ofReal ((1 + (n : ℝ)) ^ E) * latticeSumConst n E :=
            hsum_le.trans (tsum_polyWeight_shift_le hE0 c hr x)
      _ = ENNReal.ofReal ((1 + (n : ℝ)) ^ E) * latticeSumConst n E * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal ((1 + (n : ℝ)) ^ E) * latticeSumConst n E *
            (ENNReal.ofReal ((1 + 2 * (n : ℝ)) ^ E) * pbdWeight E c ((K : ℝ) * r) x) :=
            mul_le_mul_right hw_low _
      _ = (ENNReal.ofReal ((1 + 2 * (n : ℝ)) ^ E) * ENNReal.ofReal ((1 + (n : ℝ)) ^ E) *
            latticeSumConst n E) * pbdWeight E c ((K : ℝ) * r) x := by ring
      _ ≤ tileWeightConst n E * pbdWeight E c ((K : ℝ) * r) x :=
            mul_le_mul_left le_self_add _
  · -- Far regime: every term is `≤ 4^E K^{-E} w_{c, K r}^{(E)}(x)`, and `K^n * K^{-E} ≤ 1`
    push Not at hnear
    have hterm : ∀ m : Fin n → Fin K,
        pbdWeight E (c + r • toEuclidNat m) r x ≤
          ENNReal.ofReal ((4 : ℝ) ^ E * (K : ℝ) ^ (-E)) * pbdWeight E c ((K : ℝ) * r) x := by
      intro m
      have hm_norm : ‖r • toEuclidNat m‖ ≤ (n : ℝ) * ((K : ℝ) * r) := by
        have hmem : c + r • toEuclidNat m ∈ euclidCube c ((K : ℝ) * r) := fun i ↦ by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclidNat_apply]
          have hlt : ((m i : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (m i).isLt
          exact ⟨by linarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (m i : ℕ))],
            by nlinarith⟩
        simpa [add_sub_cancel_left] using norm_sub_le_dim_mul_of_mem_euclidCube hKr.le hmem
      have hdist_low : ‖x - c‖ / 2 ≤ ‖x - (c + r • toEuclidNat m)‖ := by
        have htri : ‖x - c‖ ≤ ‖x - (c + r • toEuclidNat m)‖ + ‖r • toEuclidNat m‖ := by
          calc ‖x - c‖ = ‖(x - (c + r • toEuclidNat m)) + r • toEuclidNat m‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith
      have hgt1 : 1 < ‖x - c‖ / ((K : ℝ) * r) := by
        rw [one_lt_div hKr]; nlinarith
      have hbase_low : ((K : ℝ) / 4) * (1 + ‖x - c‖ / ((K : ℝ) * r)) ≤
          1 + ‖x - (c + r • toEuclidNat m)‖ / r := by
        have h1 : 1 + ‖x - c‖ / ((K : ℝ) * r) ≤ 2 * (‖x - c‖ / ((K : ℝ) * r)) := by linarith
        have h2 : ((K : ℝ) / 4) * (2 * (‖x - c‖ / ((K : ℝ) * r))) = ‖x - c‖ / (2 * r) := by
          field_simp; ring
        have h3 : ‖x - c‖ / (2 * r) ≤ ‖x - (c + r • toEuclidNat m)‖ / r := by
          rw [div_le_div_iff₀ (by positivity) hr]; nlinarith
        nlinarith [div_nonneg (norm_nonneg (x - (c + r • toEuclidNat m))) hr.le]
      have hb_big : 0 < 1 + ‖x - c‖ / ((K : ℝ) * r) := by linarith
      rw [pbdWeight, pbdWeight, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hK4 : ((K : ℝ) / 4) ^ (-E) = (4 : ℝ) ^ E * (K : ℝ) ^ (-E) := by
        rw [Real.div_rpow hKpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          div_inv_eq_mul, mul_comm]
      calc (1 + ‖x - (c + r • toEuclidNat m)‖ / r) ^ (-E)
          ≤ (((K : ℝ) / 4) * (1 + ‖x - c‖ / ((K : ℝ) * r))) ^ (-E) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hbase_low (by linarith)
        _ = (4 : ℝ) ^ E * (K : ℝ) ^ (-E) * (1 + ‖x - c‖ / ((K : ℝ) * r)) ^ (-E) := by
            rw [Real.mul_rpow (by positivity) hb_big.le, hK4]
    have hKpow : ((K : ℝ) ^ n) * ((4 : ℝ) ^ E * (K : ℝ) ^ (-E)) ≤ (4 : ℝ) ^ E := by
      have hKge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hKe : (K : ℝ) ^ ((n : ℝ) - E) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hKge1 (by linarith)
      calc (K : ℝ) ^ n * ((4 : ℝ) ^ E * (K : ℝ) ^ (-E))
          = (4 : ℝ) ^ E * ((K : ℝ) ^ (n : ℝ) * (K : ℝ) ^ (-E)) := by
              rw [Real.rpow_natCast]; ring
        _ = (4 : ℝ) ^ E * (K : ℝ) ^ ((n : ℝ) - E) := by
              rw [← Real.rpow_add hKpos, sub_eq_add_neg]
        _ ≤ (4 : ℝ) ^ E * 1 := mul_le_mul_of_nonneg_left hKe (by positivity)
        _ = (4 : ℝ) ^ E := mul_one _
    calc ∑ m : Fin n → Fin K, pbdWeight E (c + r • toEuclidNat m) r x
        ≤ ∑ _m : Fin n → Fin K, ENNReal.ofReal ((4 : ℝ) ^ E * (K : ℝ) ^ (-E)) *
            pbdWeight E c ((K : ℝ) * r) x := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = ENNReal.ofReal ((K : ℝ) ^ n * ((4 : ℝ) ^ E * (K : ℝ) ^ (-E))) *
            pbdWeight E c ((K : ℝ) * r) x := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, Nat.cast_pow,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ E) * pbdWeight E c ((K : ℝ) * r) x :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hKpow) _
      _ ≤ tileWeightConst n E * pbdWeight E c ((K : ℝ) * r) x :=
          mul_le_mul_left le_add_self _

/-- Discrete Minkowski swap for `p ≥ 2` exchanging a countable `tsum` and a finite `sum`. -/
lemma tsum_finset_rpow_swap_le {ι κ : Type*} [Countable ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (s : Finset κ) {p : ℝ} (hp : 2 ≤ p) (h : ι → κ → ℝ≥0∞) :
    (∑' m : ι, (∑ k ∈ s, h m k ^ (2 / p)) ^ (p / 2)) ^ (1 / p) ≤
      (∑ k ∈ s, (∑' m : ι, h m k) ^ (2 / p)) ^ (1 / (2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ p / 2 := by linarith
  let e : {x // x ∈ s} ≃ Fin s.card := s.equivFin
  let F : ι → Fin s.card → ℝ≥0∞ := fun m j ↦ h m (e.symm j).1 ^ (2 / p)
  have hmeas : AEMeasurable (uncurry F) (Measure.count.prod Measure.count) :=
    (measurable_of_countable _).aemeasurable
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (Measure.count : Measure ι))
    (ν := (Measure.count : Measure (Fin s.card))) (f := F) hmeas hq
  have hlhs : ∫⁻ m : ι, (∫⁻ j : Fin s.card, F m j ∂Measure.count) ^ (p / 2) ∂Measure.count =
      ∑' m : ι, (∑ k ∈ s, h m k ^ (2 / p)) ^ (p / 2) := by
    rw [lintegral_count]
    refine tsum_congr fun m ↦ ?_
    congr 1
    rw [lintegral_count, tsum_fintype, ← Finset.sum_attach s (fun k ↦ h m k ^ (2 / p))]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hrhs : ∫⁻ j : Fin s.card,
        (∫⁻ m : ι, F m j ^ (p / 2) ∂Measure.count) ^ (1 / (p / 2)) ∂Measure.count =
      ∑ k ∈ s, (∑' m : ι, h m k) ^ (2 / p) := by
    rw [lintegral_count, tsum_fintype, ← Finset.sum_attach s (fun k ↦ (∑' m : ι, h m k) ^ (2 / p))]
    refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    rw [show (1 : ℝ) / (p / 2) = 2 / p by field_simp, lintegral_count]
    congr 1
    refine tsum_congr fun m ↦ ?_
    simp only [F, ← ENNReal.rpow_mul, show (2 / p) * (p / 2) = 1 by field_simp, ENNReal.rpow_one]
  rw [hlhs, hrhs, show (1 : ℝ) / (p / 2) = 2 / p by field_simp] at hmink
  have hpow := ENNReal.rpow_le_rpow hmink (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 / p) * (1 / 2) = 1 / p by field_simp] at hpow
  exact hpow

end PolyWeights

/-! ### Weighted `L^p` norms, frequency envelopes, and local weighted decoupling -/

section LocalWeightedDecoupling

/-- `polyMeasure E c R` is dominated by Lebesgue measure whenever `0 ≤ E` and `0 < R`. -/
lemma polyMeasure_le_volume {n : ℕ} {E : ℝ} (hE : 0 ≤ E) (c : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) : polyMeasure E c R ≤ volume := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [polyMeasure, withDensity_apply _ hs]
  calc ∫⁻ x in s, pbdWeight E c R x
      ≤ ∫⁻ _x in s, (1 : ℝ≥0∞) := setLIntegral_mono' hs fun x _ ↦ polyWeight_le_one hE c hR x
    _ = volume s := by simp

/-- `MemLp` with respect to `volume` implies `MemLp` with respect to `polyMeasure E c R`. -/
lemma memLp_polyMeasure_of_memLp_volume {n : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemLp f p volume) :
    MemLp f p (polyMeasure E c R) :=
  hf.mono_measure (polyMeasure_le_volume hE c hR)

/-- Explicit `lintegral` formula for `eLpNorm f p (polyMeasure E c R)` when `0 < p < ∞`. -/
lemma eLpNorm_polyMeasure {n : ℕ} {E : ℝ} (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f p (polyMeasure E c R) =
      (∫⁻ x, ‖f x‖ₑ ^ p.toReal * pbdWeight E c R x) ^ (1 / p.toReal) := by
  have hmeas : AEStronglyMeasurable f (polyMeasure E c R) :=
    hf.mono_ac (withDensity_absolutelyContinuous volume (pbdWeight E c R))
  rw [eLpNorm_eq_eLpNorm' hp0 hptop hmeas, eLpNorm', polyMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_polyWeight E c hR).aemeasurable
      (hf.eNorm.pow_const p.toReal)]
  congr 1
  exact lintegral_congr fun x ↦ mul_comm _ _

/-- Polynomial decay of any Schwartz function on `ℝ^n` at arbitrary exponent `E'`. -/
lemma schwartz_polyWeight_decay {n : ℕ} (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (E' : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : EuclideanSpace ℝ (Fin n), ‖η z‖ ≤ C * (1 + ‖z‖) ^ (-E') := by
  let k : ℕ := Nat.ceil E'
  have hk : E' ≤ (k : ℝ) := Nat.le_ceil E'
  obtain ⟨C₀, hC₀⟩ := η.decay' 0 0
  obtain ⟨Ck, hCk⟩ := η.decay' k 0
  let C : ℝ := max 1 ((2 : ℝ) ^ k * (max C₀ 0 + max Ck 0))
  refine ⟨C, le_max_left _ _, fun z ↦ ?_⟩
  have h0 : ‖η z‖ ≤ max C₀ 0 := by
    have hz := hC₀ z
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hz
    exact hz.trans (le_max_left _ _)
  have hk_bd : ‖z‖ ^ k * ‖η z‖ ≤ max Ck 0 := by
    have hz := hCk z
    simp only [norm_iteratedFDeriv_zero] at hz
    exact hz.trans (le_max_left _ _)
  have hpow : (1 + ‖z‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) := by
    by_cases hz1 : ‖z‖ ≤ 1
    · calc (1 + ‖z‖) ^ k ≤ (2 : ℝ) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = (2 : ℝ) ^ k * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg z) k]) (by positivity)
    · push Not at hz1
      calc (1 + ‖z‖) ^ k ≤ (2 * ‖z‖) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = (2 : ℝ) ^ k * ‖z‖ ^ k := mul_pow 2 ‖z‖ k
        _ ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hprod : (1 + ‖z‖) ^ k * ‖η z‖ ≤ C := by
    calc (1 + ‖z‖) ^ k * ‖η z‖
        ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) * ‖η z‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖η z‖ + ‖z‖ ^ k * ‖η z‖) := by ring
      _ ≤ (2 : ℝ) ^ k * (max C₀ 0 + max Ck 0) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 hk_bd) (by positivity)
      _ ≤ C := le_max_right _ _
  have hb1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hb0 : 0 < 1 + ‖z‖ := by linarith
  have hE_le : (1 + ‖z‖) ^ E' ≤ (1 + ‖z‖) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb1 hk
  have hE_prod : (1 + ‖z‖) ^ E' * ‖η z‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hE_le (norm_nonneg _)).trans hprod
  calc ‖η z‖ = ((1 + ‖z‖) ^ E' * ‖η z‖) * (1 + ‖z‖) ^ (-E') := by
          rw [mul_right_comm, ← Real.rpow_add hb0, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ C * (1 + ‖z‖) ^ (-E') :=
          mul_le_mul_of_nonneg_right hE_prod (Real.rpow_nonneg hb0.le _)

/-- Frequency-space dilation and modulation whose inverse Fourier transform is
`x ↦ 𝓕⁻ Φ (R⁻¹ • (x - c))`. -/
noncomputable def shiftScaleEnvelope {d : ℕ} (Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (R : ℝ) (c : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
  fun ξ ↦ ((R ^ (d + 1) : ℝ) : ℂ) *
    Complex.exp (↑(-2 * Real.pi * ⟪c, ξ⟫_ℝ) * Complex.I) * Φ (R • ξ)

/-- `shiftScaleEnvelope Φ R c` has compact support for `0 < R` when `Φ` does. -/
lemma shiftScaleEnvelope_hasCompactSupport {d : ℕ} {Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hΦ : HasCompactSupport Φ) {R : ℝ} (hR : 0 < R) (c : EuclideanSpace ℝ (Fin (d + 1))) :
    HasCompactSupport (shiftScaleEnvelope Φ R c) := by
  have h1 : HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ Φ (R • ξ)) :=
    hΦ.comp_homeomorph (Homeomorph.smul (Units.mk0 R hR.ne'))
  exact h1.mul_left

/-- `shiftScaleEnvelope Φ R c` is smooth whenever `Φ` is smooth. -/
lemma shiftScaleEnvelope_contDiff {d : ℕ} {Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (R : ℝ) (c : EuclideanSpace ℝ (Fin (d + 1))) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftScaleEnvelope Φ R c) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ Φ (R • ξ)) :=
    hΦ.comp (contDiff_id.const_smul R)
  have hexp : ContDiff ℝ (⊤ : ℕ∞)
      (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Complex.exp (↑(-2 * Real.pi * ⟪c, ξ⟫_ℝ) * Complex.I)) := by
    have hin : ContDiff ℝ (⊤ : ℕ∞)
        (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ -2 * Real.pi * ⟪c, ξ⟫_ℝ) :=
      contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hin).mul contDiff_const)
  exact (contDiff_const.mul hexp).mul hsm

/-- `shiftScaleEnvelope Φ R c` shrinks `tsupport` from `Metric.ball 0 r` to `ball 0 (r / R)`. -/
lemma shiftScaleEnvelope_tsupport_subset {d : ℕ} {Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    {r R : ℝ} (hR : 0 < R) (hr : tsupport Φ ⊆ Metric.ball 0 r)
    (c : EuclideanSpace ℝ (Fin (d + 1))) :
    tsupport (shiftScaleEnvelope Φ R c) ⊆ Metric.ball 0 (r / R) := by
  have hsub : tsupport (shiftScaleEnvelope Φ R c) ⊆
      (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ R • ξ) ⁻¹' tsupport Φ :=
    closure_minimal (fun ξ hξ ↦ subset_tsupport Φ (right_ne_zero_of_mul hξ))
      ((isClosed_tsupport Φ).preimage (by fun_prop))
  intro ξ hξ
  have hlt : ‖R • ξ‖ < r := by simpa [Metric.mem_ball] using hr (hsub hξ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hlt
  rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hR, mul_comm]
  exact hlt

/-- Inverse Fourier transform of `shiftScaleEnvelope Φ R c` equals `𝓕⁻ Φ (R⁻¹ • (x - c))`. -/
lemma fourierInv_shiftScaleEnvelope {d : ℕ} (Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    {R : ℝ} (hR : 0 < R) (c x : EuclideanSpace ℝ (Fin (d + 1))) :
    𝓕⁻ (shiftScaleEnvelope Φ R c) x = 𝓕⁻ Φ (R⁻¹ • (x - c)) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  let g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun ξ ↦
    Complex.exp (↑(2 * Real.pi * ⟪ξ, x - c⟫_ℝ) * Complex.I) • Φ (R • ξ)
  have hsc := Measure.integral_comp_smul_of_nonneg (μ := volume) g R⁻¹ (hR := inv_nonneg.2 hR.le)
  simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv] at hsc
  have hlhs : ∫ η, g (R⁻¹ • η) =
      ∫ η, Complex.exp (↑(2 * Real.pi * ⟪η, R⁻¹ • (x - c)⟫_ℝ) * Complex.I) • Φ η := by
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    simp only [g, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, real_inner_smul_left,
      real_inner_smul_right]
  rw [hlhs] at hsc
  rw [hsc, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [g, shiftScaleEnvelope, Complex.real_smul, smul_eq_mul]
  have hexp : Complex.exp (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) *
        Complex.exp (↑(-2 * Real.pi * ⟪c, ξ⟫_ℝ) * Complex.I) =
      Complex.exp (↑(2 * Real.pi * ⟪ξ, x - c⟫_ℝ) * Complex.I) := by
    rw [← Complex.exp_add, inner_sub_right, real_inner_comm c ξ]
    congr 1; push_cast; ring
  linear_combination ((R ^ (d + 1) : ℝ) : ℂ) * Φ (R • ξ) * hexp

/-- Chosen polynomial decay constant `C ≥ 1` for the canonical frequency envelope of radius `r`. -/
noncomputable def freqEnvDecayConst (d : ℕ) (r : ℝ) (hr : 0 < r) (E' : ℝ) : ℝ :=
  let hΦ := (bourgainDemeterExistsFreqEnvelope (d + 1) hr).choose_spec
  let η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
    𝓕⁻ (hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff)
  (schwartz_polyWeight_decay η E').choose

/-- The frequency-envelope decay constant satisfies `1 ≤ freqEnvDecayConst d r hr E'`. -/
lemma one_le_freqEnvDecayConst (d : ℕ) (r : ℝ) (hr : 0 < r) (E' : ℝ) :
    1 ≤ freqEnvDecayConst d r hr E' :=
  (schwartz_polyWeight_decay _ E').choose_spec.1

/-- Pointwise polynomial decay of the inverse Fourier transform of the canonical envelope. -/
lemma norm_fourierInv_freqEnv_le (d : ℕ) (r : ℝ) (hr : 0 < r) (E' : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖𝓕⁻ (bourgainDemeterExistsFreqEnvelope (d + 1) hr).choose z‖ ≤
      freqEnvDecayConst d r hr E' * (1 + ‖z‖) ^ (-E') := by
  let hΦ := (bourgainDemeterExistsFreqEnvelope (d + 1) hr).choose_spec
  let η : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
    𝓕⁻ (hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff)
  have hbd : ‖η z‖ ≤ freqEnvDecayConst d r hr E' * (1 + ‖z‖) ^ (-E') :=
    (schwartz_polyWeight_decay η E').choose_spec.2 z
  have hη : η z = 𝓕⁻ (bourgainDemeterExistsFreqEnvelope (d + 1) hr).choose z := by
    simp only [η, SchwartzMap.fourierInv_coe]
    rfl
  rwa [hη] at hbd

/-- Constant for transferring global decoupling on ball-thickened caps `T` to local weighted
decoupling on `S` at weight exponent `E' > d + 1`. -/
noncomputable def localBallConst (d : ℕ) (r : ℝ) (hr : 0 < r) (E' : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E') *
    ENNReal.ofReal (freqEnvDecayConst d r hr E') *
    latticeSumConst (d + 1) E'

/-- `localBallConst d r hr E'` is finite whenever `d + 1 < E'`. -/
lemma localBallConst_ne_top {d : ℕ} {r : ℝ} (hr : 0 < r) {E' : ℝ}
    (hE' : ((d + 1 : ℕ) : ℝ) < E') : localBallConst d r hr E' ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (latticeSumConst_ne_top hE')

/-- **Unified local weighted decoupling**: if global `(ℓ², L^p)` decoupling holds with constant `D`
for caps `T i` containing the `r / R`-ball thickenings of `S i`, then weighted `(ℓ², L^p)`
decoupling holds for `S i` under `polyMeasure E' c R` with constant `localBallConst d r hr E' * D`,
uniformly in `2 ≤ p < ∞`, `R > 0`, `c`, and `D`. -/
theorem localWeightedDecoupling_of_ball {d : ℕ} {ι : Type*} (s : Finset ι)
    {S T : ι → Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {r R E' : ℝ} (hr : 0 < r) (hR : 0 < R) (hE' : ((d + 1 : ℕ) : ℝ) < E')
    (hS_bdd : ∀ i ∈ s, Bornology.IsBounded (S i))
    (hT_bdd : ∀ i ∈ s, Bornology.IsBounded (T i))
    (hshift : ∀ i ∈ s, {ξ | ∃ τ ∈ S i, ξ - τ ∈ Metric.ball 0 (r / R)} ⊆ T i)
    {p D : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ∞)
    (hdecT : HasLpDecoupling s (fun i ↦ fourierSupportedIn (T i)) 2 p D volume)
    (c : EuclideanSpace ℝ (Fin (d + 1))) :
    HasLpDecoupling s (fun i ↦ fourierSupportedIn (S i)) 2 p
      (localBallConst d r hr E' * D) (polyMeasure E' c R) := by
  have hE0 : 0 ≤ E' := (Nat.cast_nonneg (d + 1)).trans hE'.le
  have hp0 : p ≠ 0 := (zero_lt_two.trans_le hp2).ne'
  have hp1 : 1 ≤ p := one_le_two.trans hp2
  have hpR2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp2
  have hpR0 : 0 < p.toReal := by linarith
  have h2div_nn : 0 ≤ 2 / p.toReal := by positivity
  have h1div_nn : 0 ≤ 1 / p.toReal := by positivity
  have h1div_le : 1 / p.toReal ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpR2
  let Φ := (bourgainDemeterExistsFreqEnvelope (d + 1) hr).choose
  have hΦ : BourgainDemeterIsFreqEnvelope (d + 1) r Φ :=
    (bourgainDemeterExistsFreqEnvelope (d + 1) hr).choose_spec
  let Cdec : ℝ := freqEnvDecayConst d r hr E'
  have hCdec1 : 1 ≤ Cdec := one_le_freqEnvDecayConst d r hr E'
  have hCdec0 : 0 ≤ Cdec := zero_le_one.trans hCdec1
  intro f _hfLp hfS
  have hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) volume :=
    fun i hi ↦ (hfS i hi).1.aestronglyMeasurable
  have hsum_meas : AEStronglyMeasurable (∑ i ∈ s, f i) volume :=
    Finset.aestronglyMeasurable_sum s fun i hi ↦ hf_meas i hi
  let cgrid : (Fin (d + 1) → ℤ) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun m ↦ c + R • toEuclidInt m
  let Φm : (Fin (d + 1) → ℤ) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
    fun m ↦ shiftScaleEnvelope Φ R (cgrid m)
  let ηm : (Fin (d + 1) → ℤ) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
    fun m ↦ 𝓕⁻ (Φm m)
  have hη_eq : ∀ m x, ηm m x = 𝓕⁻ Φ (R⁻¹ • (x - cgrid m)) :=
    fun m x ↦ fourierInv_shiftScaleEnvelope Φ hR (cgrid m) x
  have hη_ge1 : ∀ m, ∀ x ∈ euclidCube (cgrid m) R, (1 : ℝ≥0∞) ≤ ‖ηm m x‖ₑ := by
    intro m x hx
    rw [hη_eq, ← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (hΦ.one_le_norm_fourierInv _ fun j ↦ ?_)
    have hj := hx j
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Set.mem_Icc]
    have h1 : 0 ≤ R⁻¹ * (x j - cgrid m j) := mul_nonneg (inv_nonneg.2 hR.le) (by linarith [hj.1])
    have h2 : R⁻¹ * (x j - cgrid m j) ≤ 1 := by
      rw [inv_mul_le_iff₀ hR, mul_one]; linarith [hj.2]
    exact ⟨by linarith, h2⟩
  have hη_dec : ∀ m x,
      ‖ηm m x‖ₑ ^ p.toReal ≤ ENNReal.ofReal Cdec ^ p.toReal *
        pbdWeight (E' + E') (cgrid m) R x := by
    intro m x
    have h1 : ‖ηm m x‖ ≤ Cdec * (1 + ‖x - cgrid m‖ / R) ^ (-E') := by
      rw [hη_eq]
      have hnorm : ‖R⁻¹ • (x - cgrid m)‖ = ‖x - cgrid m‖ / R := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, div_eq_inv_mul]
      simpa [hnorm, Cdec] using norm_fourierInv_freqEnv_le d r hr E' (R⁻¹ • (x - cgrid m))
    have h2 : ‖ηm m x‖ₑ ≤ ENNReal.ofReal Cdec * pbdWeight E' (cgrid m) R x := by
      rw [← ofReal_norm, pbdWeight, ← ENNReal.ofReal_mul hCdec0]
      exact ENNReal.ofReal_le_ofReal h1
    have hb : 0 < 1 + ‖x - cgrid m‖ / R := by
      linarith [div_nonneg (norm_nonneg (x - cgrid m)) hR.le]
    have hpow_w : pbdWeight E' (cgrid m) R x ^ p.toReal =
        pbdWeight (p.toReal * E') (cgrid m) R x := by
      rw [pbdWeight, pbdWeight, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb.le _) hpR0.le,
        ← Real.rpow_mul hb.le]
      congr 2; ring
    calc ‖ηm m x‖ₑ ^ p.toReal
        ≤ (ENNReal.ofReal Cdec * pbdWeight E' (cgrid m) R x) ^ p.toReal :=
          ENNReal.rpow_le_rpow h2 hpR0.le
      _ = ENNReal.ofReal Cdec ^ p.toReal * pbdWeight (p.toReal * E') (cgrid m) R x := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hpR0.le, hpow_w]
      _ ≤ ENNReal.ofReal Cdec ^ p.toReal * pbdWeight (E' + E') (cgrid m) R x :=
          mul_le_mul_right (polyWeight_mono_exp (by nlinarith) (cgrid m) hR x) _
  -- Apply global decoupling `hdecT` to `g m i x := f i x * ηm m x`
  let g : (Fin (d + 1) → ℤ) → ι → EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
    fun m i x ↦ f i x * ηm m x
  have hgT : ∀ m, ∀ i ∈ s, g m i ∈ fourierSupportedIn (T i) := fun m i hi ↦ by
    have hsub := mul_fourierInv_mem_fourierSupportedIn (hS_bdd i hi) (hfS i hi)
      (shiftScaleEnvelope_hasCompactSupport hΦ.hasCompactSupport hR (cgrid m))
      (shiftScaleEnvelope_contDiff hΦ.contDiff R (cgrid m))
      (shiftScaleEnvelope_tsupport_subset hR hΦ.tsupport_subset_ball (cgrid m))
    exact fourierSupportedIn_mono (hshift i hi) hsub
  have hgLp : ∀ m, ∀ i ∈ s, MemLp (g m i) p volume :=
    fun m i hi ↦ memLp_of_fourierSupportedIn_bounded (hT_bdd i hi) (hgT m i hi) hp1
  have hg_meas : ∀ m, ∀ i ∈ s, AEStronglyMeasurable (g m i) volume :=
    fun m i hi ↦ (hgT m i hi).1.aestronglyMeasurable
  let A₁ : ℝ≥0∞ := ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E')
  have hA₁_ge1 : 1 ≤ A₁ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (d + 1)]) hE0)
  let hterm : (Fin (d + 1) → ℤ) → ι → ℝ≥0∞ := fun m i ↦
    pbdWeight E' c R (cgrid m) * ∫⁻ x, ‖g m i x‖ₑ ^ p.toReal
  have hm_step : ∀ m : Fin (d + 1) → ℤ,
      ∫⁻ x in euclidCube (cgrid m) R, ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal * pbdWeight E' c R x ≤
        A₁ * D ^ p.toReal * (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
    intro m
    have hpt : ∀ x ∈ euclidCube (cgrid m) R,
        ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal * pbdWeight E' c R x ≤
          A₁ * pbdWeight E' c R (cgrid m) * ‖(∑ i ∈ s, g m i) x‖ₑ ^ p.toReal := by
      intro x hx
      have hw : pbdWeight E' c R x ≤ A₁ * pbdWeight E' c R (cgrid m) := by
        have hp := pbdWeight_peetre hE0 c hR x (cgrid m)
        rw [mul_comm] at hp
        refine hp.trans (mul_le_mul_left ?_ _)
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (by linarith [div_nonneg (norm_nonneg (x - cgrid m)) hR.le]) ?_ hE0)
        have hdiv : ‖x - cgrid m‖ / R ≤ ((d + 1 : ℕ) : ℝ) :=
          (div_le_iff₀ hR).2 (norm_sub_le_dim_mul_of_mem_euclidCube hR.le hx)
        linarith
      have hsum_eq : (∑ i ∈ s, g m i) x = (∑ i ∈ s, f i) x * ηm m x := by
        simp [g, Finset.sum_apply, Finset.sum_mul]
      have hnorm_le : ‖(∑ i ∈ s, f i) x‖ₑ ≤ ‖(∑ i ∈ s, g m i) x‖ₑ := by
        rw [hsum_eq, eNorm_mul]
        calc ‖(∑ i ∈ s, f i) x‖ₑ = ‖(∑ i ∈ s, f i) x‖ₑ * 1 := (mul_one _).symm
          _ ≤ ‖(∑ i ∈ s, f i) x‖ₑ * ‖ηm m x‖ₑ := mul_le_mul_right (hη_ge1 m x hx) _
      calc ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal * pbdWeight E' c R x
          ≤ ‖(∑ i ∈ s, g m i) x‖ₑ ^ p.toReal * (A₁ * pbdWeight E' c R (cgrid m)) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hnorm_le hpR0.le) hw
        _ = A₁ * pbdWeight E' c R (cgrid m) * ‖(∑ i ∈ s, g m i) x‖ₑ ^ p.toReal := by ring
    have hdec_m := hdecT (g m) (hgLp m) (hgT m)
    have hdec_pow : ∫⁻ x, ‖(∑ i ∈ s, g m i) x‖ₑ ^ p.toReal ≤
        D ^ p.toReal *
          (∑ i ∈ s, (∫⁻ x, ‖g m i x‖ₑ ^ p.toReal) ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
      have hsum_g_meas : AEStronglyMeasurable (∑ i ∈ s, g m i) volume :=
        Finset.aestronglyMeasurable_sum s fun i hi ↦ hg_meas m i hi
      rw [eLpNorm_eq_eLpNorm' hp0 hptop hsum_g_meas, eLpNorm',
        finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top] at hdec_m
      have hpow := ENNReal.rpow_le_rpow hdec_m hpR0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hpR0.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hpR0.le, ← ENNReal.rpow_mul,
        show (2 : ℝ≥0∞).toReal = 2 by simp, one_div_mul_eq_div] at hpow
      refine hpow.trans_eq ?_
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [eLpNorm_eq_eLpNorm' hp0 hptop (hg_meas m i hi), eLpNorm', ← ENNReal.rpow_mul,
        one_div_mul_eq_div]
    have hpush : pbdWeight E' c R (cgrid m) *
          (∑ i ∈ s, (∫⁻ x, ‖g m i x‖ₑ ^ p.toReal) ^ (2 / p.toReal)) ^ (p.toReal / 2) =
        (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
      have hw_eq : pbdWeight E' c R (cgrid m) =
          (pbdWeight E' c R (cgrid m) ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
        rw [← ENNReal.rpow_mul, show (2 / p.toReal) * (p.toReal / 2) = 1 by field_simp,
          ENNReal.rpow_one]
      conv_lhs => rw [hw_eq]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ p.toReal / 2),
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ h2div_nn]
    calc ∫⁻ x in euclidCube (cgrid m) R, ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal * pbdWeight E' c R x
        ≤ ∫⁻ x in euclidCube (cgrid m) R,
            A₁ * pbdWeight E' c R (cgrid m) * ‖(∑ i ∈ s, g m i) x‖ₑ ^ p.toReal :=
          setLIntegral_mono' (measurableSet_euclidCube _ _) hpt
      _ ≤ ∫⁻ x, A₁ * pbdWeight E' c R (cgrid m) * ‖(∑ i ∈ s, g m i) x‖ₑ ^ p.toReal :=
          setLIntegral_le_lintegral _ _
      _ = A₁ * pbdWeight E' c R (cgrid m) * ∫⁻ x, ‖(∑ i ∈ s, g m i) x‖ₑ ^ p.toReal :=
          lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (polyWeight_ne_top _ _ _ _))
      _ ≤ A₁ * pbdWeight E' c R (cgrid m) *
            (D ^ p.toReal *
              (∑ i ∈ s, (∫⁻ x, ‖g m i x‖ₑ ^ p.toReal) ^ (2 / p.toReal)) ^ (p.toReal / 2)) :=
          mul_le_mul_right hdec_pow _
      _ = A₁ * D ^ p.toReal *
            (pbdWeight E' c R (cgrid m) *
              (∑ i ∈ s, (∫⁻ x, ‖g m i x‖ₑ ^ p.toReal) ^ (2 / p.toReal)) ^ (p.toReal / 2)) := by
          ring
      _ = A₁ * D ^ p.toReal * (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
          rw [hpush]
  -- Bound the `m`-sum of `hterm m i` for each `i ∈ s`
  have htsum_term : ∀ i ∈ s,
      (∑' m : Fin (d + 1) → ℤ, hterm m i) ≤
        ENNReal.ofReal Cdec ^ p.toReal * (A₁ * latticeSumConst (d + 1) E') *
          ∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x := by
    intro i hi
    have hstep1 : ∀ m : Fin (d + 1) → ℤ,
        hterm m i ≤ ∫⁻ x, ENNReal.ofReal Cdec ^ p.toReal *
          (‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) * pbdWeight E' (cgrid m) R x := by
      intro m
      simp only [hterm]
      rw [← lintegral_const_mul' _ _ (polyWeight_ne_top _ _ _ _)]
      refine lintegral_mono fun x ↦ ?_
      have hge : ‖g m i x‖ₑ ^ p.toReal = ‖f i x‖ₑ ^ p.toReal * ‖ηm m x‖ₑ ^ p.toReal := by
        simp only [g, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hpR0.le]
      rw [hge]
      calc pbdWeight E' c R (cgrid m) * (‖f i x‖ₑ ^ p.toReal * ‖ηm m x‖ₑ ^ p.toReal)
          ≤ pbdWeight E' c R (cgrid m) *
              (‖f i x‖ₑ ^ p.toReal *
                (ENNReal.ofReal Cdec ^ p.toReal * pbdWeight (E' + E') (cgrid m) R x)) :=
            mul_le_mul_right (mul_le_mul_right (hη_dec m x) _) _
        _ = ENNReal.ofReal Cdec ^ p.toReal * ‖f i x‖ₑ ^ p.toReal *
              (pbdWeight (E' + E') (cgrid m) R x * pbdWeight E' c R (cgrid m)) := by ring
        _ ≤ ENNReal.ofReal Cdec ^ p.toReal * ‖f i x‖ₑ ^ p.toReal *
              (pbdWeight E' (cgrid m) R x * pbdWeight E' c R x) :=
            mul_le_mul_right (polyWeight_mul_peetre hE0 c x (cgrid m) hR) _
        _ = ENNReal.ofReal Cdec ^ p.toReal *
              (‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) * pbdWeight E' (cgrid m) R x := by ring
    have hmeas_int : ∀ m : Fin (d + 1) → ℤ,
        AEMeasurable (fun x ↦ ENNReal.ofReal Cdec ^ p.toReal *
          (‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) * pbdWeight E' (cgrid m) R x) volume :=
      fun m ↦ (((((hf_meas i hi).eNorm.pow_const p.toReal).mul
        (measurable_polyWeight E' c hR).aemeasurable).const_mul _).mul
        (measurable_polyWeight E' (cgrid m) hR).aemeasurable)
    calc ∑' m : Fin (d + 1) → ℤ, hterm m i
        ≤ ∑' m : Fin (d + 1) → ℤ, ∫⁻ x, ENNReal.ofReal Cdec ^ p.toReal *
            (‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) * pbdWeight E' (cgrid m) R x :=
          tsum_le_tsum hstep1
      _ = ∫⁻ x, ∑' m : Fin (d + 1) → ℤ, ENNReal.ofReal Cdec ^ p.toReal *
            (‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) * pbdWeight E' (cgrid m) R x :=
          (lintegral_tsum hmeas_int).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal Cdec ^ p.toReal * (A₁ * latticeSumConst (d + 1) E') *
            (‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) := by
          refine lintegral_mono fun x ↦ ?_
          rw [ENNReal.tsum_mul_left]
          calc ENNReal.ofReal Cdec ^ p.toReal * (‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) *
                ∑' m : Fin (d + 1) → ℤ, pbdWeight E' (cgrid m) R x
              ≤ ENNReal.ofReal Cdec ^ p.toReal * (‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) *
                  (A₁ * latticeSumConst (d + 1) E') :=
                mul_le_mul_right (tsum_polyWeight_shift_le hE0 c hR x) _
            _ = ENNReal.ofReal Cdec ^ p.toReal * (A₁ * latticeSumConst (d + 1) E') *
                  (‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) := by ring
      _ = ENNReal.ofReal Cdec ^ p.toReal * (A₁ * latticeSumConst (d + 1) E') *
            ∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hpR0.le ENNReal.ofReal_ne_top)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (latticeSumConst_ne_top hE')))
  -- Assemble via `tsum_finset_rpow_swap_le`
  rw [eLpNorm_polyMeasure c hR hp0 hptop hsum_meas,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  have hrhs_mix : (∑ i ∈ s, eLpNorm (f i) p (polyMeasure E' c R) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      (∑ i ∈ s, (∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (2 / p.toReal)) ^
        (1 / (2 : ℝ)) := by
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [eLpNorm_polyMeasure c hR hp0 hptop (hf_meas i hi), ← ENNReal.rpow_mul, one_div_mul_eq_div]
  rw [hrhs_mix]
  have hconst_le : A₁ ^ (1 / p.toReal) * D *
      (ENNReal.ofReal Cdec * (A₁ * latticeSumConst (d + 1) E') ^ (1 / p.toReal)) ≤
      localBallConst d r hr E' * D := by
    have hlat1 : 1 ≤ latticeSumConst (d + 1) E' := one_le_latticeSumConst (d + 1) E'
    have hA₁_pow : A₁ ^ (1 / p.toReal) ≤ A₁ ^ (1 / (2 : ℝ)) :=
      ENNReal.rpow_le_rpow_of_exponent_le hA₁_ge1 h1div_le
    have hlat_pow : latticeSumConst (d + 1) E' ^ (1 / p.toReal) ≤ latticeSumConst (d + 1) E' := by
      calc latticeSumConst (d + 1) E' ^ (1 / p.toReal)
          ≤ latticeSumConst (d + 1) E' ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le hlat1 (h1div_le.trans (by norm_num))
        _ = latticeSumConst (d + 1) E' := ENNReal.rpow_one _
    calc A₁ ^ (1 / p.toReal) * D *
          (ENNReal.ofReal Cdec * (A₁ * latticeSumConst (d + 1) E') ^ (1 / p.toReal))
        = (A₁ ^ (1 / p.toReal) * A₁ ^ (1 / p.toReal)) * ENNReal.ofReal Cdec *
            latticeSumConst (d + 1) E' ^ (1 / p.toReal) * D := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1div_nn]; ring
      _ ≤ (A₁ ^ (1 / (2 : ℝ)) * A₁ ^ (1 / (2 : ℝ))) * ENNReal.ofReal Cdec *
            latticeSumConst (d + 1) E' * D := by
          gcongr
      _ = localBallConst d r hr E' * D := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (1 / (2 : ℝ)) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
          rfl
  calc (∫⁻ x, ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (1 / p.toReal)
      = (∑' m : Fin (d + 1) → ℤ, ∫⁻ x in euclidCube (cgrid m) R,
            ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (1 / p.toReal) := by
          rw [lintegral_tile_int c hR]
    _ ≤ (∑' m : Fin (d + 1) → ℤ,
            A₁ * D ^ p.toReal *
              (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2)) ^ (1 / p.toReal) := by
          gcongr with m; exact hm_step m
    _ = A₁ ^ (1 / p.toReal) * D *
          (∑' m : Fin (d + 1) → ℤ,
            (∑ i ∈ s, hterm m i ^ (2 / p.toReal)) ^ (p.toReal / 2)) ^ (1 / p.toReal) := by
          rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ h1div_nn,
            ENNReal.mul_rpow_of_nonneg _ _ h1div_nn, ← ENNReal.rpow_mul,
            mul_one_div_cancel hpR0.ne', ENNReal.rpow_one]
    _ ≤ A₁ ^ (1 / p.toReal) * D *
          (∑ i ∈ s, (∑' m : Fin (d + 1) → ℤ, hterm m i) ^ (2 / p.toReal)) ^ (1 / (2 : ℝ)) :=
          mul_le_mul_right (tsum_finset_rpow_swap_le s hpR2 hterm) _
    _ ≤ A₁ ^ (1 / p.toReal) * D *
          (∑ i ∈ s, (ENNReal.ofReal Cdec ^ p.toReal * (A₁ * latticeSumConst (d + 1) E') *
            ∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (2 / p.toReal)) ^ (1 / (2 : ℝ)) := by
          refine mul_le_mul_right (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i hi ↦ ?_)
            (by norm_num)) _
          exact ENNReal.rpow_le_rpow (htsum_term i hi) h2div_nn
    _ = A₁ ^ (1 / p.toReal) * D *
          (ENNReal.ofReal Cdec * (A₁ * latticeSumConst (d + 1) E') ^ (1 / p.toReal)) *
          (∑ i ∈ s, (∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (2 / p.toReal)) ^
            (1 / (2 : ℝ)) := by
          set B : ℝ≥0∞ := ENNReal.ofReal Cdec ^ p.toReal * (A₁ * latticeSumConst (d + 1) E')
          have hpull : (∑ i ∈ s,
                (B * ∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (2 / p.toReal)) ^
                  (1 / (2 : ℝ)) =
              B ^ (1 / p.toReal) *
                (∑ i ∈ s, (∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (2 / p.toReal)) ^
                  (1 / (2 : ℝ)) := by
            have hsum_eq : ∑ i ∈ s,
                  (B * ∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (2 / p.toReal) =
                B ^ (2 / p.toReal) *
                  ∑ i ∈ s, (∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (2 / p.toReal) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ ENNReal.mul_rpow_of_nonneg _ _ h2div_nn
            rw [hsum_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
              show (2 / p.toReal) * (1 / 2) = 1 / p.toReal by field_simp]
          rw [hpull, ← mul_assoc]
          congr 2
          simp only [B]
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1div_nn, ← ENNReal.rpow_mul,
            mul_one_div_cancel hpR0.ne', ENNReal.rpow_one]
    _ ≤ localBallConst d r hr E' * D *
          (∑ i ∈ s, (∫⁻ x, ‖f i x‖ₑ ^ p.toReal * pbdWeight E' c R x) ^ (2 / p.toReal)) ^
            (1 / (2 : ℝ)) :=
          mul_le_mul_left hconst_le _

/-- Constant for `localWeightedDecoupling`, independent of `p ∈ [2, ∞)`, `N`, `c`, `R`, `D`. -/
noncomputable def localWeightConst (d : ℕ) (E' : ℝ) : ℝ≥0∞ :=
  localBallConst d 1 zero_lt_one E' *
    (((Nat.ceil (2 * (1 : ℝ) + 2) +
      Nat.ceil (Real.sqrt (1 + (2 * (d : ℝ) + 1) * 1 + (d : ℝ) * 1 ^ 2)) + 2 : ℕ) : ℝ≥0∞) ^
        ((d : ℝ) / 2))

/-- `localWeightConst d E'` is finite whenever `d + 1 < E'`. -/
lemma localWeightConst_ne_top {d : ℕ} {E' : ℝ} (hE' : ((d + 1 : ℕ) : ℝ) < E') :
    localWeightConst d E' ≠ ∞ :=
  ENNReal.mul_ne_top (localBallConst_ne_top zero_lt_one hE')
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _))

/-- **Local weighted paraboloid decoupling** at scale `R ≥ N²`: transfers global `(ℓ², L^p)`
paraboloid decoupling with constant `D` to `polyMeasure E' c R` with constant
`localWeightConst d E' * D`. -/
theorem localWeightedDecoupling {d N : ℕ} (hN : 1 ≤ N) {E' R : ℝ}
    (hE' : ((d + 1 : ℕ) : ℝ) < E') (hR : (N : ℝ) ^ 2 ≤ R)
    {p D : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ∞)
    (hdec : HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k)) 2 p D volume)
    (c : EuclideanSpace ℝ (Fin (d + 1))) :
    HasLpDecoupling Finset.univ
      (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
      2 p (localWeightConst d E' * D) (polyMeasure E' c R) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hRpos : 0 < R := (pow_pos hNpos 2).trans_le hR
  let b : ℝ := 1 + (2 * (d : ℝ) + 1) * 1 + (d : ℝ) * 1 ^ 2
  have hb1 : 1 ≤ b := by simp only [b]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hdecT := hasLpDecoupling_paraboloidCapTol hN zero_le_one hb1 (one_le_two.trans hp2) hdec
  have hshift : ∀ k ∈ (Finset.univ : Finset (Fin d → Fin N)),
      {ξ | ∃ τ ∈ paraboloidCap d N k, ξ - τ ∈ Metric.ball 0 (1 / R)} ⊆
        paraboloidCapTol d N 1 b k := by
    intro k _ ξ ⟨τ, hτ, hball⟩
    apply paraboloidCap_add_ball_subset_tol hN zero_le_one k
    refine ⟨τ, hτ, Metric.ball_subset_ball ?_ hball⟩
    rw [one_mul, inv_pow, one_div]
    exact inv_anti₀ (pow_pos hNpos 2) hR
  have hloc := localWeightedDecoupling_of_ball Finset.univ zero_lt_one hRpos hE'
    (fun k _ ↦ isBounded_paraboloidCap hN k)
    (fun k _ ↦ isBounded_paraboloidCapTol hN 1 b k)
    hshift hp2 hptop hdecT c
  simpa only [localWeightConst, mul_assoc] using hloc

/-- Constant for linear-scale local weighted `L²` orthogonality. -/
noncomputable def localOrthConst (d : ℕ) (E' : ℝ) : ℝ≥0∞ :=
  localBallConst d (1 / 4) (by norm_num) E' * ((2 ^ d : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ))

/-- `localOrthConst d E'` is finite whenever `d + 1 < E'`. -/
lemma localOrthConst_ne_top {d : ℕ} {E' : ℝ} (hE' : ((d + 1 : ℕ) : ℝ) < E') :
    localOrthConst d E' ≠ ∞ :=
  ENNReal.mul_ne_top (localBallConst_ne_top (by norm_num) hE')
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _))

/-- **Linear-scale local weighted `L²` orthogonality** at scale `R ≥ M` (not `M²`!): for any
family of bounded frequency caps `S k` whose first `d` coordinates lie in `[k_i/M, (k_i+1)/M)`,
weighted `L²` decoupling holds on `polyMeasure E' c R` with constant `localOrthConst d E'`. -/
theorem localWeightedOrthogonality {d M : ℕ} (hM : 1 ≤ M) {E' R : ℝ}
    (hE' : ((d + 1 : ℕ) : ℝ) < E') (hR : (M : ℝ) ≤ R)
    (s : Finset (Fin d → Fin M))
    {S : (Fin d → Fin M) → Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hS_bdd : ∀ k ∈ s, Bornology.IsBounded (S k))
    (hS_proj : ∀ k ∈ s, ∀ ξ ∈ S k, ∀ i : Fin d,
      ((k i : ℕ) : ℝ) / (M : ℝ) ≤ ξ (Fin.castSucc i) ∧
        ξ (Fin.castSucc i) < (((k i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ))
    (c : EuclideanSpace ℝ (Fin (d + 1))) :
    HasLpDecoupling s (fun k ↦ fourierSupportedIn (S k)) 2 2
      (localOrthConst d E') (polyMeasure E' c R) := by
  classical
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hRpos : 0 < R := hMpos.trans_le hR
  let r₀ : ℝ := 1 / (4 * (M : ℝ))
  let T : (Fin d → Fin M) → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    fun k ↦ {ξ | ∃ τ ∈ S k, ξ - τ ∈ Metric.ball 0 r₀}
  have hT_bdd : ∀ k ∈ s, Bornology.IsBounded (T k) := fun k hk ↦ by
    obtain ⟨B, hB⟩ := (hS_bdd k hk).subset_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1)))
    refine (Metric.isBounded_closedBall (x := 0) (r := B + r₀)).subset ?_
    rintro ξ ⟨τ, hτ, hball⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hτB : ‖τ‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hτ
    have hη : ‖ξ - τ‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hball
    calc ‖ξ‖ = ‖(ξ - τ) + τ‖ := by abel_nf
      _ ≤ ‖ξ - τ‖ + ‖τ‖ := norm_add_le _ _
      _ ≤ B + r₀ := by linarith
  have hshift : ∀ k ∈ s,
      {ξ | ∃ τ ∈ S k, ξ - τ ∈ Metric.ball 0 ((1 / 4 : ℝ) / R)} ⊆ T k := by
    intro k _ ξ ⟨τ, hτ, hball⟩
    refine ⟨τ, hτ, Metric.ball_subset_ball ?_ hball⟩
    simp only [r₀, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  -- Global `L²` decoupling for `T` with constant `2^(d/2)` via `2^d` parity classes
  let parity : (Fin d → Fin M) → (Fin d → Fin 2) :=
    fun k i ↦ ⟨(k i : ℕ) % 2, Nat.mod_lt _ (by omega)⟩
  let P : (Fin d → Fin 2) → Finset (Fin d → Fin M) :=
    fun ε ↦ s.filter (fun k ↦ parity k = ε)
  have hP_disj : ∀ ε : Fin d → Fin 2, Set.Pairwise (P ε : Set (Fin d → Fin M))
      (fun k₁ k₂ ↦ Disjoint (T k₁) (T k₂)) := by
    intro ε k₁ hk₁ k₂ hk₂ hne
    have hk₁s : k₁ ∈ s := (Finset.mem_filter.1 hk₁).1
    have hk₂s : k₂ ∈ s := (Finset.mem_filter.1 hk₂).1
    have hp₁ : parity k₁ = ε := (Finset.mem_filter.1 hk₁).2
    have hp₂ : parity k₂ = ε := (Finset.mem_filter.1 hk₂).2
    refine Set.disjoint_left.2 fun ξ hξ₁ hξ₂ ↦ hne ?_
    ext i
    by_contra hki_ne
    have hmod : (k₁ i : ℕ) % 2 = (k₂ i : ℕ) % 2 := by
      have h1 := congrFun hp₁ i; have h2 := congrFun hp₂ i
      simp only [parity, Fin.ext_iff] at h1 h2; omega
    obtain ⟨τ₁, hτ₁, hb₁⟩ := hξ₁
    obtain ⟨τ₂, hτ₂, hb₂⟩ := hξ₂
    have hη₁ : |ξ (Fin.castSucc i) - τ₁ (Fin.castSucc i)| < r₀ :=
      (PiLp.norm_apply_le (ξ - τ₁) (Fin.castSucc i)).trans_lt
        (by simpa [Metric.mem_ball, dist_zero_right] using hb₁)
    have hη₂ : |ξ (Fin.castSucc i) - τ₂ (Fin.castSucc i)| < r₀ :=
      (PiLp.norm_apply_le (ξ - τ₂) (Fin.castSucc i)).trans_lt
        (by simpa [Metric.mem_ball, dist_zero_right] using hb₂)
    have hp1 := hS_proj k₁ hk₁s τ₁ hτ₁ i
    have hp2 := hS_proj k₂ hk₂s τ₂ hτ₂ i
    rw [abs_lt] at hη₁ hη₂
    have hgap : (k₁ i : ℕ) + 2 ≤ (k₂ i : ℕ) ∨ (k₂ i : ℕ) + 2 ≤ (k₁ i : ℕ) := by omega
    rcases hgap with h12 | h21
    · have h12R : ((k₁ i : ℕ) : ℝ) + 2 ≤ ((k₂ i : ℕ) : ℝ) := by exact_mod_cast h12
      have hhi : ξ (Fin.castSucc i) < (((k₁ i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) + r₀ := by linarith
      have hlo : ((k₂ i : ℕ) : ℝ) / (M : ℝ) - r₀ < ξ (Fin.castSucc i) := by linarith
      have hlt : ((k₂ i : ℕ) : ℝ) / (M : ℝ) -
          (((k₁ i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) < 2 * r₀ := by
        linarith
      have hmul := mul_lt_mul_of_pos_right hlt hMpos
      have hcalc : (((k₂ i : ℕ) : ℝ) / (M : ℝ) -
            (((k₁ i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ)) * (M : ℝ) =
          ((k₂ i : ℕ) : ℝ) - ((k₁ i : ℕ) : ℝ) - 1 := by push_cast; field_simp; ring
      have hrM : 2 * r₀ * (M : ℝ) = 1 / 2 := by simp only [r₀]; field_simp; ring
      linarith
    · have h21R : ((k₂ i : ℕ) : ℝ) + 2 ≤ ((k₁ i : ℕ) : ℝ) := by exact_mod_cast h21
      have hhi : ξ (Fin.castSucc i) < (((k₂ i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) + r₀ := by linarith
      have hlo : ((k₁ i : ℕ) : ℝ) / (M : ℝ) - r₀ < ξ (Fin.castSucc i) := by linarith
      have hlt : ((k₁ i : ℕ) : ℝ) / (M : ℝ) -
          (((k₂ i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ) < 2 * r₀ := by
        linarith
      have hmul := mul_lt_mul_of_pos_right hlt hMpos
      have hcalc : (((k₁ i : ℕ) : ℝ) / (M : ℝ) -
            (((k₂ i : ℕ) + 1 : ℕ) : ℝ) / (M : ℝ)) * (M : ℝ) =
          ((k₁ i : ℕ) : ℝ) - ((k₂ i : ℕ) : ℝ) - 1 := by push_cast; field_simp; ring
      have hrM : 2 * r₀ * (M : ℝ) = 1 / 2 := by simp only [r₀]; field_simp; ring
      linarith
  have hdecT : HasLpDecoupling s (fun k ↦ fourierSupportedIn (T k)) 2 2
      (((2 ^ d : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ))) volume := by
    intro g hgLp hgT
    let G : (Fin d → Fin 2) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun ε ↦ ∑ k ∈ P ε, g k
    have hsum_part : ∑ k ∈ s, g k = ∑ ε : Fin d → Fin 2, G ε := by
      simp only [G]
      rw [← Finset.sum_biUnion]
      · congr 1; ext k; simp [P]
      · intro ε₁ _ ε₂ _ hne
        refine Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ hne ?_
        rw [← (Finset.mem_filter.1 hk₁).2, (Finset.mem_filter.1 hk₂).2]
    have hG_eq : ∀ ε : Fin d → Fin 2,
        eLpNorm (G ε) 2 volume = finsetLpMixedNorm (P ε) 2 2 g volume := fun ε ↦
      eLpNorm_sum_eq_finsetLpMixedNorm_two_of_disjoint_fourierSupport
        (fun k hk ↦ hgLp k (Finset.mem_filter.1 hk).1)
        (fun k hk ↦ hgT k (Finset.mem_filter.1 hk).1) (hP_disj ε)
    have htr := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm
      (s := (Finset.univ : Finset (Fin d → Fin 2))) one_le_two one_le_two
      ENNReal.ofNat_ne_top G volume
    rw [← hsum_part] at htr
    have hcard : ((Finset.univ : Finset (Fin d → Fin 2)).card : ℝ≥0∞) ^
          (1 - 1 / (2 : ℝ≥0∞).toReal) = ((2 ^ d : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        show (2 : ℝ≥0∞).toReal = 2 by simp]
      norm_num
    have hmix_eq :
        finsetLpMixedNorm Finset.univ 2 2 G volume = finsetLpMixedNorm s 2 2 g volume := by
      rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
        finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
      simp only [show (2 : ℝ≥0∞).toReal = 2 by simp]
      congr 1
      calc ∑ ε : Fin d → Fin 2, eLpNorm (G ε) 2 volume ^ (2 : ℝ)
          = ∑ ε : Fin d → Fin 2, ∑ k ∈ P ε, eLpNorm (g k) 2 volume ^ (2 : ℝ) := by
              refine Finset.sum_congr rfl fun ε _ ↦ ?_
              rw [hG_eq ε,
                finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
                show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul,
                one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]
        _ = ∑ k ∈ s, eLpNorm (g k) 2 volume ^ (2 : ℝ) := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext k; simp [P]
              · intro ε₁ _ ε₂ _ hne
                refine Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ hne ?_
                rw [← (Finset.mem_filter.1 hk₁).2, (Finset.mem_filter.1 hk₂).2]
    rwa [hcard, hmix_eq] at htr
  exact localWeightedDecoupling_of_ball s (by norm_num) hRpos hE' hS_bdd hT_bdd hshift
    le_rfl ENNReal.ofNat_ne_top hdecT c

end LocalWeightedDecoupling

end MeasureTheory
