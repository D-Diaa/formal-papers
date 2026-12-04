module

public import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization
public import PaperLib.Analysis.HarmonicAnalysis.FlatDecoupling

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Polynomial Weights, Lattice Shift-Averaging, Local Constancy, and Local $L^2$ Orthogonality

Under standard Lean axioms, spatial-localization infrastructure for the Bourgain–Demeter
ball-inflation iteration on
$\mathbb{R}^n$:
1. Integer lattice vectors `sepIV`, polynomial decay weights `sepPolyWt`, and uniform
   summability of polynomial weights over translated and scaled integer grids.
2. Unified $r$-th power control for weighted lattice sums (`rpow_tsum_polyWeight_le`, covering both
   $0 < r \le 1$ by subadditivity and $r \ge 1$ by Hölder/Jensen) and cube shift-averaging
   (`lintegral_mul_decay_le_tsum_cube`).
3. Dual-box local constancy (`norm_rpow_le_tsum_box_average`): pointwise $q$-th power domination of
   a frequency-localized Schwartz function on an affine dual box by a polynomially weighted lattice
   sum of box averages with exact determinant cancellation.
4. Local $L^2$ orthogonality on spatial cubes (`lintegral_norm_sq_sum_cube_le`): spatial windowing
   via `bourgainDemeterExistsFreqEnvelope`, Schwartz multiplication-convolution duality, and
   `eLpNorm_sum_two_le_of_bounded_overlap`.

## Main declarations

* `MeasureTheory.sepIV`, `MeasureTheory.sepPolyWt`,
  `MeasureTheory.tsum_polyWeight_intLattice_le`, `MeasureTheory.tsum_polyWeight_grid_le`.
* `MeasureTheory.ennreal_rpow_tsum_le_tsum_rpow`, `MeasureTheory.ennreal_rpow_tsum_mul_le`,
  `MeasureTheory.rpow_tsum_polyWeight_le`, `MeasureTheory.lintegral_mul_decay_le_tsum_cube`.
* `MeasureTheory.norm_rpow_le_tsum_box_average`.
* `MeasureTheory.sepSchMul`, `MeasureTheory.fourier_schwartzMul_apply`,
  `MeasureTheory.lintegral_norm_sq_sum_cube_le`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace Convolution

/-! ### Section 1: Lattice Vectors, Polynomial Weights, and Grid Summability -/

section LatticeWeights

/-- Integer lattice vector `m ∈ ℤⁿ` embedded in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def sepIV {n : ℕ} (m : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ (m i : ℝ)

/-- Definitional unfolding of `sepIV m`. -/
lemma sepIV_def {n : ℕ} (m : Fin n → ℤ) :
    sepIV m = WithLp.toLp 2 fun i : Fin n ↦ (m i : ℝ) := rfl

/-- The `i`-th coordinate of `sepIV m` is `(m i : ℝ)`. -/
@[simp]
lemma sepIV_apply {n : ℕ} (m : Fin n → ℤ) (i : Fin n) :
    sepIV m i = (m i : ℝ) := rfl

/-- Embedding the zero integer lattice vector gives `0`. -/
@[simp]
lemma intVec_zero {n : ℕ} : sepIV (0 : Fin n → ℤ) = 0 := by
  ext i; simp

/-- The integer lattice embedding `sepIV` is additive. -/
@[simp]
lemma intVec_add {n : ℕ} (m₁ m₂ : Fin n → ℤ) :
    sepIV (m₁ + m₂) = sepIV m₁ + sepIV m₂ := by
  ext i; simp

/-- The integer lattice embedding `sepIV` respects negation. -/
@[simp]
lemma intVec_neg {n : ℕ} (m : Fin n → ℤ) :
    sepIV (-m) = -sepIV m := by
  ext i; simp

/-- The integer lattice embedding `sepIV` respects subtraction. -/
@[simp]
lemma intVec_sub {n : ℕ} (m₁ m₂ : Fin n → ℤ) :
    sepIV (m₁ - m₂) = sepIV m₁ - sepIV m₂ := by
  ext i; simp

/-- Polynomial decay weight `(1 + ‖x - c‖ / R) ^ (-E)` centered at `c` at scale `R`. -/
noncomputable def sepPolyWt {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖x - c‖ / R) ^ (-E)

/-- Definitional unfolding of `sepPolyWt E c R x`. -/
lemma sepPolyWt_def {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sepPolyWt E c R x = (1 + ‖x - c‖ / R) ^ (-E) := rfl

/-- Evaluation formula for the polynomial decay weight `sepPolyWt E c R x`. -/
@[simp]
lemma sepPolyWt_apply {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sepPolyWt E c R x = (1 + ‖x - c‖ / R) ^ (-E) := rfl

/-- The polynomial weight `sepPolyWt E c R x` is strictly positive for `0 < R`. -/
lemma sepPolyWt_pos {n : ℕ} {E R : ℝ} (hR : 0 < R) (c x : EuclideanSpace ℝ (Fin n)) :
    0 < sepPolyWt E c R x :=
  Real.rpow_pos_of_pos (by positivity) (-E)

/-- The polynomial weight `sepPolyWt E c R x` is nonnegative for `0 < R`. -/
lemma sepPolyWt_nonneg {n : ℕ} {E R : ℝ} (hR : 0 < R) (c x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sepPolyWt E c R x :=
  (sepPolyWt_pos hR c x).le

/-- The polynomial weight `sepPolyWt E c R` is continuous for `0 < R`. -/
lemma cont_sepPolyWt {n : ℕ} {E R : ℝ} (hR : 0 < R) (c : EuclideanSpace ℝ (Fin n)) :
    Continuous (sepPolyWt E c R) := by
  have heq : sepPolyWt E c R = fun x ↦ (1 + ‖x - c‖ / R) ^ (-E) := funext (sepPolyWt_def E c R)
  rw [heq]
  refine (continuous_const.add
    ((continuous_id.sub continuous_const).norm.div_const R)).rpow_const fun x ↦ Or.inl ?_
  have : 0 < 1 + ‖x - c‖ / R := by positivity
  exact this.ne'

/-- The `ℝ≥0∞`-valued polynomial weight `x ↦ ENNReal.ofReal (sepPolyWt E c R x)` is measurable
for `0 < R`. -/
lemma measurable_ofReal_polyWeight {n : ℕ} {E R : ℝ} (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin n)) :
    Measurable fun x ↦ ENNReal.ofReal (sepPolyWt E c R x) :=
  (ENNReal.continuous_ofReal.comp (cont_sepPolyWt hR c)).measurable

/-- The polynomial weight `sepPolyWt E c R x` is bounded above by `1` when `0 ≤ E` and `0 < R`. -/
lemma sepPolyWt_le_one {n : ℕ} {E R : ℝ} (hE : 0 ≤ E) (hR : 0 < R)
    (c x : EuclideanSpace ℝ (Fin n)) :
    sepPolyWt E c R x ≤ 1 := by
  rw [sepPolyWt_apply]
  have h1 : (1 : ℝ) ≤ 1 + ‖x - c‖ / R := le_add_of_nonneg_right (by positivity)
  calc (1 + ‖x - c‖ / R) ^ (-E) ≤ (1 : ℝ) ^ (-E) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (neg_nonpos.mpr hE)
    _ = 1 := Real.one_rpow (-E)

/-- Submultiplicativity `1 + ‖u‖ / R ≤ (1 + ‖u - v‖ / R) * (1 + ‖v‖ / R)` for `0 < R`. -/
lemma one_add_norm_div_le_mul {n : ℕ} {R : ℝ} (hR : 0 < R)
    (u v : EuclideanSpace ℝ (Fin n)) :
    1 + ‖u‖ / R ≤ (1 + ‖u - v‖ / R) * (1 + ‖v‖ / R) := by
  have htri : ‖u‖ / R ≤ ‖u - v‖ / R + ‖v‖ / R := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_le_norm_sub_add u v) hR.le
  have hprod : 0 ≤ (‖u - v‖ / R) * (‖v‖ / R) := by positivity
  nlinarith

/-- Center-shift inequality comparing `sepPolyWt E c₁ R` to `sepPolyWt E c₂ R` for `0 ≤ E` and
`0 < R`. -/
lemma polyWeight_shift_le {n : ℕ} {E R : ℝ} (hE : 0 ≤ E) (hR : 0 < R)
    (c₁ c₂ x : EuclideanSpace ℝ (Fin n)) :
    sepPolyWt E c₁ R x ≤ (1 + ‖c₁ - c₂‖ / R) ^ E * sepPolyWt E c₂ R x := by
  have h1 : 0 < 1 + ‖x - c₁‖ / R := by positivity
  have h2 : 0 < 1 + ‖c₁ - c₂‖ / R := by positivity
  have hle : 1 + ‖x - c₂‖ / R ≤ (1 + ‖c₁ - c₂‖ / R) * (1 + ‖x - c₁‖ / R) := by
    have hsub : (x - c₂) - (x - c₁) = c₁ - c₂ := by abel
    simpa [hsub] using one_add_norm_div_le_mul hR (x - c₂) (x - c₁)
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hE)
  rw [Real.mul_rpow h2.le h1.le] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg h2.le E)
  rw [← mul_assoc, ← Real.rpow_add h2, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul

/-- Any point `x` in `hypersurfaceCube c r` (`0 ≤ r`) satisfies `‖x - c‖ ≤ √n * (r / 2)`. -/
lemma norm_sub_le_sqrt_mul_half_of_mem_cube {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 ≤ r) (hx : x ∈ hypersurfaceCube c r) :
    ‖x - c‖ ≤ Real.sqrt n * (r / 2) := by
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  rw [← sq, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin n, ‖(x - c) i‖ ^ 2 ≤ ∑ _ : Fin n, (r / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = (n : ℝ) * (r / 2) ^ 2 := by simp

private def intSumNatEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | .inl k => Int.ofNat k
    | .inr k => Int.negSucc k
  invFun
    | .ofNat k => .inl k
    | .negSucc k => .inr k
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | .ofNat _ => rfl
    | .negSucc _ => rfl

private lemma real_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) {p : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma ennreal_tsum_fin_prod {n : ℕ} (g : Fin n → ℤ → ℝ≥0∞) :
    ∑' m : Fin n → ℤ, ∏ i : Fin n, g i (m i) = ∏ i : Fin n, ∑' k : ℤ, g i k := by
  induction n with
  | zero =>
    rw [tsum_eq_single (default : Fin 0 → ℤ) (fun m hm ↦ absurd (Subsingleton.elim m default) hm)]
    simp
  | succ n ih =>
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)
    rw [← e.tsum_eq]
    simp_rw [Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod']
    dsimp only
    simp_rw [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

private lemma tsum_one_add_abs_sub_int_le {α : ℝ} (hα : 1 < α) (t : ℝ) :
    ∑' k : ℤ, ENNReal.ofReal ((1 + |t - (k : ℝ)|) ^ (-α)) ≤
      ENNReal.ofReal (2 ^ (α + 1) * ∑' j : ℕ, ((j + 1 : ℝ) ^ α)⁻¹) := by
  let k₀ : ℤ := round t
  have hk₀ : |t - (k₀ : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have hshift : ∑' k : ℤ, ENNReal.ofReal ((1 + |t - (k : ℝ)|) ^ (-α)) =
      ∑' m : ℤ, ENNReal.ofReal ((1 + |t - ((k₀ + m : ℤ) : ℝ)|) ^ (-α)) := by
    exact (Equiv.addLeft k₀).tsum_eq
      (fun k : ℤ ↦ ENNReal.ofReal ((1 + |t - (k : ℝ)|) ^ (-α))) |>.symm
  rw [hshift]
  have hpt : ∀ m : ℤ, ENNReal.ofReal ((1 + |t - ((k₀ + m : ℤ) : ℝ)|) ^ (-α)) ≤
      ENNReal.ofReal (2 ^ α) * ENNReal.ofReal ((1 + |(m : ℝ)|) ^ (-α)) := fun m ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlow : (1 / 2 : ℝ) * (1 + |(m : ℝ)|) ≤ 1 + |t - ((k₀ + m : ℤ) : ℝ)| := by
      have htri : |(m : ℝ)| - |t - (k₀ : ℝ)| ≤ |t - ((k₀ + m : ℤ) : ℝ)| := by
        have hsub : (m : ℝ) = (t - (k₀ : ℝ)) - (t - ((k₀ + m : ℤ) : ℝ)) := by
          push_cast; ring
        have h1 := norm_sub_le (t - (k₀ : ℝ)) (t - ((k₀ + m : ℤ) : ℝ))
        rw [← hsub, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h1
        linarith
      linarith [abs_nonneg (m : ℝ)]
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith : -α ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity),
      show (1 / 2 : ℝ) ^ (-α) = 2 ^ α by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]] at hr
    exact hr
  have hsum_z : ∑' m : ℤ, ENNReal.ofReal ((1 + |(m : ℝ)|) ^ (-α)) ≤
      ENNReal.ofReal (2 * ∑' j : ℕ, ((j + 1 : ℝ) ^ α)⁻¹) := by
    rw [← intSumNatEquiv.tsum_eq,
      CompleteLattice.summable.tsum_sum CompleteLattice.summable (f := fun s : ℕ ⊕ ℕ ↦
        ENNReal.ofReal ((1 + |(intSumNatEquiv s : ℝ)|) ^ (-α)))]
    have h1 : ∀ j : ℕ,
        ENNReal.ofReal ((1 + |(intSumNatEquiv (.inl j) : ℝ)|) ^ (-α)) ≤
          ENNReal.ofReal (((j + 1 : ℝ) ^ α)⁻¹) := fun j ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [intSumNatEquiv, Equiv.coe_fn_mk, Int.ofNat_eq_natCast, Int.cast_natCast,
        Nat.abs_cast, add_comm (1 : ℝ)]
      rw [Real.rpow_neg (by positivity)]
    have h2 : ∀ j : ℕ,
        ENNReal.ofReal ((1 + |(intSumNatEquiv (.inr j) : ℝ)|) ^ (-α)) ≤
          ENNReal.ofReal (((j + 1 : ℝ) ^ α)⁻¹) := fun j ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [intSumNatEquiv, Equiv.coe_fn_mk, Int.cast_negSucc, abs_neg, Nat.cast_add,
        Nat.cast_one]
      have habs : |((j : ℝ) + 1)| = (j : ℝ) + 1 := abs_of_pos (by positivity)
      rw [habs, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ((j : ℝ) + 1))]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
    have hsum_nat : Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ α)⁻¹) := by
      have h0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
    have hle1 : ∑' j : ℕ, ENNReal.ofReal ((1 + |(intSumNatEquiv (.inl j) : ℝ)|) ^ (-α)) ≤
        ∑' j : ℕ, ENNReal.ofReal (((j + 1 : ℝ) ^ α)⁻¹) := tsum_le_tsum h1
    have hle2 : ∑' j : ℕ, ENNReal.ofReal ((1 + |(intSumNatEquiv (.inr j) : ℝ)|) ^ (-α)) ≤
        ∑' j : ℕ, ENNReal.ofReal (((j + 1 : ℝ) ^ α)⁻¹) := tsum_le_tsum h2
    calc _ ≤ (∑' j : ℕ, ENNReal.ofReal (((j + 1 : ℝ) ^ α)⁻¹)) +
              (∑' j : ℕ, ENNReal.ofReal (((j + 1 : ℝ) ^ α)⁻¹)) := add_le_add hle1 hle2
      _ = ENNReal.ofReal (2 * ∑' j : ℕ, ((j + 1 : ℝ) ^ α)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum_nat,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, two_mul]
  have hsum_nn : 0 ≤ ∑' j : ℕ, ((j + 1 : ℝ) ^ α)⁻¹ := tsum_nonneg fun _ ↦ by positivity
  calc ∑' m : ℤ, ENNReal.ofReal ((1 + |t - ((k₀ + m : ℤ) : ℝ)|) ^ (-α))
      ≤ ∑' m : ℤ, ENNReal.ofReal (2 ^ α) * ENNReal.ofReal ((1 + |(m : ℝ)|) ^ (-α)) :=
        tsum_le_tsum hpt
    _ = ENNReal.ofReal (2 ^ α) * ∑' m : ℤ, ENNReal.ofReal ((1 + |(m : ℝ)|) ^ (-α)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (2 ^ α) * ENNReal.ofReal (2 * ∑' j : ℕ, ((j + 1 : ℝ) ^ α)⁻¹) :=
        mul_le_mul_right hsum_z _
    _ = ENNReal.ofReal (2 ^ (α + 1) * ∑' j : ℕ, ((j + 1 : ℝ) ^ α)⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add zero_lt_two, Real.rpow_one,
          mul_assoc]

/-- Uniform summability of `(1 + ‖u - sepIV m‖) ^ (-E)` over `m : Fin n → ℤ` whenever `E > n`. -/
theorem tsum_polyWeight_intLattice_le {n : ℕ} {E : ℝ} (hE : (n : ℝ) < E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n),
      ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖u - sepIV m‖) ^ (-E)) ≤ ENNReal.ofReal C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    rw [tsum_eq_single (default : Fin 0 → ℤ) (fun m hm ↦ absurd (Subsingleton.elim m default) hm)]
    have h0 : u - sepIV (default : Fin 0 → ℤ) = 0 := by ext i; exact Fin.elim0 i
    rw [h0, norm_zero, add_zero, Real.one_rpow]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let α : ℝ := E / (n : ℝ)
    have hα : 1 < α := (one_lt_div hn_pos).mpr hE
    let C₁ : ℝ := 2 ^ (α + 1) * ∑' j : ℕ, ((j + 1 : ℝ) ^ α)⁻¹
    have hC₁_pos : 0 < C₁ := by
      have hsum_nat : Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ α)⁻¹) := by
        have h0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ α)⁻¹) := Real.summable_nat_rpow_inv.mpr hα
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
      have hterm0 : (0 : ℝ) < ((((0 : ℕ) : ℝ) + 1) ^ α)⁻¹ := by positivity
      have hts_pos : 0 < ∑' j : ℕ, ((j + 1 : ℝ) ^ α)⁻¹ :=
        lt_of_lt_of_le hterm0 (hsum_nat.le_tsum 0 fun _ _ ↦ by positivity)
      exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hts_pos
    refine ⟨C₁ ^ n, pow_pos hC₁_pos n, fun u ↦ ?_⟩
    have hpt : ∀ m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖u - sepIV m‖) ^ (-E)) ≤
        ∏ i : Fin n, ENNReal.ofReal ((1 + |u i - (m i : ℝ)|) ^ (-α)) := fun m ↦ by
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod : ∏ i : Fin n, (1 + |u i - (m i : ℝ)|) ≤ (1 + ‖u - sepIV m‖) ^ n := by
        calc ∏ i : Fin n, (1 + |u i - (m i : ℝ)|)
            ≤ ∏ _ : Fin n, (1 + ‖u - sepIV m‖) := by
              gcongr with i
              simpa [WithLp.ofLp_sub, Pi.sub_apply, sepIV_apply, Real.norm_eq_abs] using
                PiLp.norm_apply_le (u - sepIV m) i
          _ = (1 + ‖u - sepIV m‖) ^ n := by simp
      have hr := Real.rpow_le_rpow_of_nonpos
        (Finset.prod_pos fun _ _ ↦ by positivity) hprod (by linarith : (-α) ≤ 0)
      rw [real_finset_prod_rpow Finset.univ _ (fun _ _ ↦ by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (n : ℝ) * (-α) = -E by dsimp [α]; field_simp [hn_pos.ne']] at hr
      exact hr
    calc ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖u - sepIV m‖) ^ (-E))
        ≤ ∑' m : Fin n → ℤ, ∏ i : Fin n, ENNReal.ofReal ((1 + |u i - (m i : ℝ)|) ^ (-α)) :=
          tsum_le_tsum hpt
      _ = ∏ i : Fin n, ∑' k : ℤ, ENNReal.ofReal ((1 + |u i - (k : ℝ)|) ^ (-α)) :=
          ennreal_tsum_fin_prod (fun i k ↦ ENNReal.ofReal ((1 + |u i - (k : ℝ)|) ^ (-α)))
      _ ≤ ∏ _ : Fin n, ENNReal.ofReal C₁ :=
          Finset.prod_le_prod fun i _ ↦ tsum_one_add_abs_sub_int_le hα (u i)
      _ = ENNReal.ofReal (C₁ ^ n) := by simp [ENNReal.ofReal_pow hC₁_pos.le]

/-- Uniform summability of `sepPolyWt E (c₀ + R • sepIV m) R x` over `m : Fin n → ℤ` whenever
`E > n`, with constant independent of `c₀`, `R > 0`, and `x`. -/
theorem tsum_polyWeight_grid_le {n : ℕ} {E : ℝ} (hE : (n : ℝ) < E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c₀ x : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
      ∑' m : Fin n → ℤ, ENNReal.ofReal (sepPolyWt E (c₀ + R • sepIV m) R x) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC, hlat⟩ := tsum_polyWeight_intLattice_le (n := n) hE
  refine ⟨C, hC, fun c₀ x R hR ↦ ?_⟩
  have heq : ∀ m : Fin n → ℤ, sepPolyWt E (c₀ + R • sepIV m) R x =
      (1 + ‖R⁻¹ • (x - c₀) - sepIV m‖) ^ (-E) := fun m ↦ by
    rw [sepPolyWt_apply]
    congr 2
    have hsub : x - (c₀ + R • sepIV m) = R • (R⁻¹ • (x - c₀) - sepIV m) := by
      rw [smul_sub, smul_inv_smul₀ hR.ne']; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_div_cancel_left₀ _ hR.ne']
  simp_rw [heq]
  exact hlat (R⁻¹ • (x - c₀))

end LatticeWeights

/-! ### Section 2: Unified `rpow` of Lattice Sums and Cube Shift-Averaging -/

section ShiftAveraging

/-- Subadditivity `(∑' i, a i) ^ r ≤ ∑' i, a i ^ r` in `ℝ≥0∞` for `0 < r ≤ 1`. -/
theorem ennreal_rpow_tsum_le_tsum_rpow {α : Type*} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (a : α → ℝ≥0∞) :
    (∑' i, a i) ^ r ≤ ∑' i, a i ^ r := by
  have hfin : ∀ s : Finset α, (∑ i ∈ s, a i) ^ r ≤ ∑' i, a i ^ r := fun s ↦ by
    have hs : (∑ i ∈ s, a i) ^ r ≤ ∑ i ∈ s, a i ^ r := by
      classical
      induction s using Finset.induction with
      | empty => simp [ENNReal.zero_rpow_of_pos hr0]
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add le_rfl ih)
    exact hs.trans (sum_le_tsum s)
  have hle : ∑' i, a i ≤ (∑' i, a i ^ r) ^ (1 / r) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    calc ∑ i ∈ s, a i = ((∑ i ∈ s, a i) ^ r) ^ (1 / r) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ (∑' i, a i ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow (hfin s) (by positivity)
  calc (∑' i, a i) ^ r ≤ ((∑' i, a i ^ r) ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow hle hr0.le
    _ = ∑' i, a i ^ r := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]

/-- Jensen/Hölder inequality `(∑' i, w i * a i) ^ r ≤ (∑' i, w i) ^ (r - 1) * ∑' i, w i * a i ^ r`
in `ℝ≥0∞` for `1 ≤ r`. -/
theorem ennreal_rpow_tsum_mul_le {α : Type*} {r : ℝ} (hr : 1 ≤ r) (w a : α → ℝ≥0∞) :
    (∑' i, w i * a i) ^ r ≤ (∑' i, w i) ^ (r - 1) * ∑' i, w i * a i ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simp
  · have hr0 : 0 < r := by linarith
    let q : ℝ := r / (r - 1)
    have hq_pos : 0 < q := div_pos hr0 (sub_pos.mpr hr_gt)
    have hrq : r.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨hr_gt, by dsimp [q]; field_simp [hr0.ne', (sub_pos.mpr hr_gt).ne']; ring⟩
    have hfin : ∀ s : Finset α,
        (∑ i ∈ s, w i * a i) ^ r ≤ (∑' i, w i) ^ (r - 1) * ∑' i, w i * a i ^ r := fun s ↦ by
      have hsplit : ∑ i ∈ s, w i * a i =
          ∑ i ∈ s, (w i ^ (1 / r) * a i) * w i ^ (1 / q) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
            one_div, one_div, hrq.inv_add_inv_eq_one, ENNReal.rpow_one]
      have hhold := ENNReal.inner_le_Lp_mul_Lq s (f := fun i ↦ w i ^ (1 / r) * a i)
        (g := fun i ↦ w i ^ (1 / q)) hrq
      rw [← hsplit] at hhold
      have h1 : ∑ i ∈ s, (w i ^ (1 / r) * a i) ^ r = ∑ i ∈ s, w i * a i ^ r :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      have h2 : ∑ i ∈ s, (w i ^ (1 / q)) ^ q = ∑ i ∈ s, w i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      rw [h1, h2] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold hr0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
        show (1 / q) * r = r - 1 by dsimp [q]; field_simp [hr0.ne', (sub_pos.mpr hr_gt).ne'],
        mul_comm] at hpow
      exact hpow.trans (mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (by linarith))
        (sum_le_tsum s))
    have hle : ∑' i, w i * a i ≤
        ((∑' i, w i) ^ (r - 1) * ∑' i, w i * a i ^ r) ^ (1 / r) := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      calc ∑ i ∈ s, w i * a i = ((∑ i ∈ s, w i * a i) ^ r) ^ (1 / r) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
        _ ≤ _ := ENNReal.rpow_le_rpow (hfin s) (by positivity)
    calc (∑' i, w i * a i) ^ r
        ≤ (((∑' i, w i) ^ (r - 1) * ∑' i, w i * a i ^ r) ^ (1 / r)) ^ r :=
          ENNReal.rpow_le_rpow hle hr0.le
      _ = (∑' i, w i) ^ (r - 1) * ∑' i, w i * a i ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]

/-- Unified $r$-th power bound for polynomially weighted lattice sums for all `r > 0` and
`E * min 1 r > n`. -/
theorem rpow_tsum_polyWeight_le {n : ℕ} {r E : ℝ} (hr : 0 < r)
    (hE : (n : ℝ) < E * min 1 r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : (Fin n → ℤ) → ℝ≥0∞),
      (∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) * a m) ^ r ≤
        ENNReal.ofReal C *
          ∑' m : Fin n → ℤ,
            ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-(E * min 1 r))) * a m ^ r := by
  rcases le_or_gt 1 r with hr1 | hr1
  · rw [min_eq_left hr1, mul_one] at hE ⊢
    obtain ⟨C₀, hC₀, hsum⟩ := tsum_polyWeight_intLattice_le (n := n) hE
    have hsum0 : ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) ≤
        ENNReal.ofReal C₀ := by
      have h0 := hsum 0
      simpa only [zero_sub, norm_neg] using h0
    refine ⟨C₀ ^ (r - 1), Real.rpow_pos_of_pos hC₀ _, fun a ↦ ?_⟩
    calc (∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) * a m) ^ r
        ≤ (∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E))) ^ (r - 1) *
            ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) * a m ^ r :=
          ennreal_rpow_tsum_mul_le hr1 _ a
      _ ≤ ENNReal.ofReal C₀ ^ (r - 1) *
            ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) * a m ^ r :=
          mul_le_mul_left (ENNReal.rpow_le_rpow hsum0 (by linarith)) _
      _ = ENNReal.ofReal (C₀ ^ (r - 1)) *
            ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) * a m ^ r := by
          rw [ENNReal.ofReal_rpow_of_pos hC₀]
  · rw [min_eq_right hr1.le]
    refine ⟨1, zero_lt_one, fun a ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    calc (∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) * a m) ^ r
        ≤ ∑' m : Fin n → ℤ, (ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) * a m) ^ r :=
          ennreal_rpow_tsum_le_tsum_rpow hr hr1.le _
      _ = ∑' m : Fin n → ℤ,
            ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-(E * r))) * a m ^ r := by
          refine tsum_congr fun m ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le,
            ← Real.rpow_mul (by positivity), neg_mul]

/-- Lattice shift-averaging: dominating a global polynomially weighted integral by a weighted
lattice sum of integrals over translates of `hypersurfaceCube c R`. -/
theorem lintegral_mul_decay_le_tsum_cube {n : ℕ} {E R : ℝ} (hE : 0 ≤ E) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x, g x * ENNReal.ofReal (sepPolyWt E c R x) ≤
      ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
        ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
          ∫⁻ x in hypersurfaceCube c R, g (x + R • sepIV m) := by
  have hcov : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ m : Fin n → ℤ, hypersurfaceCube (c + R • sepIV m) R := fun x _ ↦ by
    let m : Fin n → ℤ := fun i ↦ round ((x i - c i) / R)
    refine Set.mem_iUnion.mpr ⟨m, fun i ↦ ?_⟩
    have hr := abs_sub_round ((x i - c i) / R)
    have hdiff : x i - (c + R • sepIV m) i = R * ((x i - c i) / R - (m i : ℝ)) := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sepIV_apply]
      field_simp [hR.ne']
      ring
    rw [hdiff, abs_mul, abs_of_pos hR]
    calc R * |(x i - c i) / R - (m i : ℝ)| ≤ R * (1 / 2) :=
          mul_le_mul_of_nonneg_left hr hR.le
      _ = R / 2 := by ring
  have hstep : ∫⁻ x, g x * ENNReal.ofReal (sepPolyWt E c R x) ≤
      ∑' m : Fin n → ℤ, ∫⁻ x in hypersurfaceCube (c + R • sepIV m) R,
        g x * ENNReal.ofReal (sepPolyWt E c R x) := by
    rw [← setLIntegral_univ]
    exact (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
  have hterm : ∀ m : Fin n → ℤ,
      ∫⁻ x in hypersurfaceCube (c + R • sepIV m) R,
        g x * ENNReal.ofReal (sepPolyWt E c R x) ≤
      ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
        (ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
          ∫⁻ x in hypersurfaceCube c R, g (x + R • sepIV m)) := fun m ↦ by
    have hpt : ∀ x ∈ hypersurfaceCube (c + R • sepIV m) R,
        sepPolyWt E c R x ≤ (1 + Real.sqrt n) ^ E * (1 + ‖sepIV m‖) ^ (-E) := fun x hx ↦ by
      have hdist : ‖x - (c + R • sepIV m)‖ / R ≤ Real.sqrt n := by
        have h1 := norm_sub_le_sqrt_mul_half_of_mem_cube hR.le hx
        calc ‖x - (c + R • sepIV m)‖ / R ≤ (Real.sqrt n * (R / 2)) / R :=
              div_le_div_of_nonneg_right h1 hR.le
          _ = Real.sqrt n / 2 := by field_simp [hR.ne']
          _ ≤ Real.sqrt n := by linarith [Real.sqrt_nonneg n]
      have htri : 1 + ‖sepIV m‖ ≤ (1 + Real.sqrt n) * (1 + ‖x - c‖ / R) := by
        have h1 := one_add_norm_div_le_mul hR ((c + R • sepIV m) - c) (x - c)
        have hnorm : ‖(c + R • sepIV m) - c‖ / R = ‖sepIV m‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
            mul_div_cancel_left₀ _ hR.ne']
        have hsub : (c + R • sepIV m) - c - (x - c) = -(x - (c + R • sepIV m)) := by abel
        rw [hnorm, hsub, norm_neg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (add_le_add_right hdist 1) (by positivity))
      have hr := Real.rpow_le_rpow_of_nonpos (by positivity) htri (neg_nonpos.mpr hE)
      rw [Real.mul_rpow (by positivity) (by positivity)] at hr
      have hpos : (0 : ℝ) < 1 + Real.sqrt n := by positivity
      have hmul := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hpos.le E)
      rw [← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul
    have hmono : ∫⁻ x in hypersurfaceCube (c + R • sepIV m) R,
        g x * ENNReal.ofReal (sepPolyWt E c R x) ≤
        ∫⁻ x in hypersurfaceCube (c + R • sepIV m) R,
          g x * ENNReal.ofReal ((1 + Real.sqrt n) ^ E * (1 + ‖sepIV m‖) ^ (-E)) :=
      setLIntegral_mono' (isClosed_hypersurfaceCube _ _).measurableSet fun x hx ↦
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (hpt x hx)) _
    have hshift : ∫⁻ x in hypersurfaceCube (c + R • sepIV m) R, g x =
        ∫⁻ x in hypersurfaceCube c R, g (x + R • sepIV m) := by
      let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
        MeasurableEquiv.addRight (R • sepIV m)
      have hmp : MeasurePreserving e volume volume := measurePreserving_add_right volume _
      have hpre : e ⁻¹' hypersurfaceCube (c + R • sepIV m) R = hypersurfaceCube c R := by
        ext x
        simp only [Set.mem_preimage, e, MeasurableEquiv.coe_addRight, mem_hypersurfaceCube_iff,
          WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sepIV_apply]
        refine forall_congr' fun i ↦ ?_
        rw [show x i + R * (m i : ℝ) - (c i + R * (m i : ℝ)) = x i - c i by ring]
      have h := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding g
        (hypersurfaceCube (c + R • sepIV m) R)
      rw [hpre] at h
      simpa [e] using h.symm
    calc ∫⁻ x in hypersurfaceCube (c + R • sepIV m) R,
            g x * ENNReal.ofReal (sepPolyWt E c R x)
        ≤ ∫⁻ x in hypersurfaceCube (c + R • sepIV m) R,
            g x * ENNReal.ofReal ((1 + Real.sqrt n) ^ E * (1 + ‖sepIV m‖) ^ (-E)) := hmono
      _ = (∫⁻ x in hypersurfaceCube (c + R • sepIV m) R, g x) *
            ENNReal.ofReal ((1 + Real.sqrt n) ^ E * (1 + ‖sepIV m‖) ^ (-E)) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
            (ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
              ∫⁻ x in hypersurfaceCube c R, g (x + R • sepIV m)) := by
          rw [hshift, ENNReal.ofReal_mul (by positivity)]
          ring
  exact hstep.trans <| (tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left

end ShiftAveraging

/-! ### Section 3: Local Constancy on Dual Affine Boxes -/

section DualBoxLocalConstancy

private lemma det_cle_ne_zero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  intro h0
  have hmul : LinearMap.det L.symm.toLinearMap * LinearMap.det L.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hc : L.symm.toLinearMap ∘ₗ L.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.det_id]
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

private lemma lintegral_comp_affine_adjoint {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ w, G (x₀ + adjointCLE L w) =
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ * ∫⁻ y, G y := by
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (adjointCLE L).toLinearMap
  have hdetA : LinearMap.det A = LinearMap.det L.toLinearMap :=
    det_adjoint_eq L.toContinuousLinearMap
  have hdet_ne : LinearMap.det A ≠ 0 := by
    rw [hdetA]; exact det_cle_ne_zero L
  have hmap : Measure.map A volume =
      ENNReal.ofReal |(LinearMap.det A)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
  have hG' : Measurable (fun z ↦ G (x₀ + z)) := hG.comp (measurable_const.add measurable_id)
  have h1 : ∫⁻ w, G (x₀ + A w) = ∫⁻ z, G (x₀ + z) ∂(Measure.map A volume) :=
    (lintegral_map hG' (adjointCLE L).continuous.measurable).symm
  rw [show (fun w ↦ G (x₀ + adjointCLE L w)) = fun w ↦ G (x₀ + A w) from rfl,
    h1, hmap, lintegral_smul_measure, hdetA, abs_inv,
    lintegral_add_left_eq_self G x₀, smul_eq_mul]

private lemma setLIntegral_comp_affine_adjoint {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsClosed S)
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w in S, h (x₀ + adjointCLE L w) =
      ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
        ∫⁻ y in (fun w ↦ x₀ + adjointCLE L w) '' S, h y := by
  let Φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (adjointCLE L).toHomeomorph.trans (Homeomorph.addLeft x₀)
  have hΦ_fun : (fun w ↦ x₀ + adjointCLE L w) = ⇑Φ := rfl
  have hIm : MeasurableSet (Φ '' S) := (Φ.isClosed_image.mpr hS).measurableSet
  have hind : ∀ w, S.indicator (fun w ↦ h (Φ w)) w = (Φ '' S).indicator h (Φ w) := fun w ↦ by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (Set.mem_image_of_mem Φ hw)]
    · rw [Set.indicator_of_notMem hw,
        Set.indicator_of_notMem (by rwa [Φ.injective.mem_set_image])]
  change ∫⁻ w in S, h (Φ w) =
    ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ * ∫⁻ y in Φ '' S, h y
  rw [← lintegral_indicator hS.measurableSet, ← lintegral_indicator hIm]
  simp_rw [hind]
  exact lintegral_comp_affine_adjoint L x₀ ((Φ '' S).indicator h) (hh.indicator hIm)

private lemma norm_fourierInv_stdCubeCutoff_le_polyWeight (n : ℕ) (E : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : EuclideanSpace ℝ (Fin n),
      ‖(𝓕⁻ (stdCubeCutoff n) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ ≤
        C * (1 + ‖z‖) ^ (-E) := by
  let K₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ (stdCubeCutoff n)
  let k : ℕ := ⌈E⌉₊
  have hk : E ≤ (k : ℝ) := Nat.le_ceil E
  let B : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup
    (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) K₀
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨B + 1, by linarith, fun z ↦ ?_⟩
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
    (k := k) (n := 0) le_rfl le_rfl K₀ z
  rw [norm_iteratedFDeriv_zero] at hsem
  have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have hpow : (1 + ‖z‖) ^ E ≤ (1 + ‖z‖) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 hk
  have hmul : (1 + ‖z‖) ^ E * ‖K₀ z‖ ≤ B + 1 := by
    calc (1 + ‖z‖) ^ E * ‖K₀ z‖ ≤ (1 + ‖z‖) ^ k * ‖K₀ z‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ B := hsem
      _ ≤ B + 1 := by linarith
  have hpos : 0 < (1 + ‖z‖) ^ E := Real.rpow_pos_of_pos (by positivity) E
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hmul

/-- Dual-box local constancy: for a Schwartz function `f` whose Fourier support lies in the affine
preimage `{ξ | L ξ + b ∈ Q(0, 1)}`, any `q ≥ 1`, any decay exponent `E ≥ 0`, and any point `x` in
the dual affine box `x₀ + L^*(Q(0, 1))`, `‖f x‖ₑ ^ q` is bounded by a universal constant `C(n,q,E)`
times a polynomially weighted lattice sum of box averages over `x₀ + L^*(Q(m, 1))`. -/
theorem norm_rpow_le_tsum_box_average {n : ℕ} {q E : ℝ} (hq : 1 ≤ q) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
        (b : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
        tsupport (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
          {ξ | L ξ + b ∈ hypersurfaceCube 0 1} →
        ∀ (x₀ x : EuclideanSpace ℝ (Fin n)),
          x ∈ (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube 0 1 →
          ‖f x‖ₑ ^ q ≤ ENNReal.ofReal C *
            ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
              (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
                ∫⁻ y in (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1,
                  ‖f y‖ₑ ^ q) := by
  obtain ⟨C₀, hC₀, hKdecay⟩ := norm_fourierInv_stdCubeCutoff_le_polyWeight n E
  let K₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ (stdCubeCutoff n)
  let C_L1 : ℝ := cubeCutoffL1Norm n
  have hC_L1_pos : 0 < C_L1 := cubeCutoffL1Norm_pos n
  let C : ℝ := C_L1 ^ (q - 1) * C₀ * (1 + Real.sqrt n) ^ E * (1 + Real.sqrt n) ^ E
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun L b f hsupp x₀ x hx ↦ ?_⟩
  rcases hx with ⟨u, hu, rfl⟩
  let χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := affineCubeCutoff L b
  have hfeq : f = schwartzFreqMult χ f :=
    (schwartzFreqMult_eq_self_of_eq_one_on_tsupport fun ξ hξ ↦
      affineCubeCutoff_eq_one L b ξ (hsupp hξ)).symm
  have hfx : f (x₀ + adjointCLE L u) =
      ∫ y, (𝓕⁻ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((x₀ + adjointCLE L u) - y) * f y := by
    conv_lhs => rw [hfeq]
    exact schwartzFreqMult_apply χ f (x₀ + adjointCLE L u)
  have hdet_pos : 0 < |LinearMap.det L.toLinearMap| := abs_pos.mpr (det_cle_ne_zero L)
  -- Step 1: Bound `‖f (x₀ + L^* u)‖ₑ` by `∫⁻ w, ‖K₀ (u - w)‖ₑ * ‖f (x₀ + L^* w)‖ₑ`
  have hstep1 : ‖f (x₀ + adjointCLE L u)‖ₑ ≤
      ∫⁻ w, ‖K₀ (u - w)‖ₑ * ‖f (x₀ + adjointCLE L w)‖ₑ := by
    have hboch : ‖f (x₀ + adjointCLE L u)‖ₑ ≤
        ∫⁻ y, ‖(𝓕⁻ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((x₀ + adjointCLE L u) - y)‖ₑ *
          ‖f y‖ₑ := by
      rw [hfx]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      exact lintegral_congr fun y ↦ eNorm_mul _ _
    have hGmeas : Measurable (fun y ↦
        ‖(𝓕⁻ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((x₀ + adjointCLE L u) - y)‖ₑ * ‖f y‖ₑ) :=
      (((𝓕⁻ χ).continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable).mul
        f.continuous.eNorm.measurable
    have hcov := lintegral_comp_affine_adjoint L x₀ _ hGmeas
    have hker : ∀ w, ‖(𝓕⁻ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
        ((x₀ + adjointCLE L u) - (x₀ + adjointCLE L w))‖ₑ =
        ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ * ‖K₀ (u - w)‖ₑ := fun w ↦ by
      have hsub : (x₀ + adjointCLE L u) - (x₀ + adjointCLE L w) = adjointCLE L (u - w) := by
        rw [map_sub]; abel
      rw [hsub]
      have hval : (𝓕⁻ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (adjointCLE L (u - w)) =
          𝓕⁻ (fun ξ ↦ (stdCubeCutoff n : _ → ℂ) (L ξ + b)) (adjointCLE L (u - w)) := by
        rw [SchwartzMap.fourierInv_coe]; rfl
      rw [hval, fourierInv_affine_apply L b (stdCubeCutoff n : _ → ℂ) (adjointCLE L (u - w)),
        ContinuousLinearEquiv.symm_apply_apply, ← ofReal_norm,
        norm_smul, Circle.norm_smul, Real.norm_eq_abs, abs_inv, abs_abs,
        ENNReal.ofReal_mul (by positivity), ofReal_norm,
        ← SchwartzMap.fourierInv_coe]
    have hlin : ∫⁻ w, ‖(𝓕⁻ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
          ((x₀ + adjointCLE L u) - (x₀ + adjointCLE L w))‖ₑ * ‖f (x₀ + adjointCLE L w)‖ₑ =
        ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
          ∫⁻ w, ‖K₀ (u - w)‖ₑ * ‖f (x₀ + adjointCLE L w)‖ₑ := by
      simp_rw [hker, mul_assoc]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hlin] at hcov
    have hc_ne0 : ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hdet_pos)).ne'
    have hcancel := (ENNReal.mul_right_inj hc_ne0 ENNReal.ofReal_ne_top).mp hcov
    exact hboch.trans_eq hcancel.symm
  -- Step 2: Apply Hölder with exponent `q ≥ 1`
  have hK1 : ∫⁻ w, ‖K₀ (u - w)‖ₑ = ENNReal.ofReal C_L1 := by
    have h1 : ∫⁻ w, ‖K₀ (u - w)‖ₑ = ∫⁻ w, ‖K₀ w‖ₑ := by
      have hneg := lintegral_neg_eq_self (μ := volume) (fun z ↦ ‖K₀ (u + z)‖ₑ)
      simpa [sub_eq_add_neg] using
        hneg.trans (lintegral_add_left_eq_self (μ := volume) (fun z ↦ ‖K₀ z‖ₑ) u)
    rw [h1]
    have h2 := ofReal_integral_eq_lintegral_ofReal (K₀.integrable (μ := volume)).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    calc ∫⁻ w, ‖K₀ w‖ₑ = ∫⁻ w, ENNReal.ofReal ‖K₀ w‖ :=
          lintegral_congr fun w ↦ (ofReal_norm (K₀ w)).symm
      _ = ENNReal.ofReal (∫ w, ‖K₀ w‖) := h2.symm
      _ = ENNReal.ofReal C_L1 := rfl
  have hstep2 : ‖f (x₀ + adjointCLE L u)‖ₑ ^ q ≤
      ENNReal.ofReal (C_L1 ^ (q - 1)) *
        ∫⁻ w, ‖K₀ (u - w)‖ₑ * ‖f (x₀ + adjointCLE L w)‖ₑ ^ q := by
    rcases eq_or_lt_of_le hq with rfl | hq_gt
    · simpa using hstep1
    · have hq0 : 0 < q := by linarith
      let q' : ℝ := q / (q - 1)
      have hq'_pos : 0 < q' := div_pos hq0 (sub_pos.mpr hq_gt)
      have hqq' : q.HolderConjugate q' := Real.holderConjugate_iff.mpr
        ⟨hq_gt, by dsimp [q']; field_simp [hq0.ne', (sub_pos.mpr hq_gt).ne']; ring⟩
      have hKm : AEMeasurable (fun w ↦ ‖K₀ (u - w)‖ₑ) volume :=
        (K₀.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable.aemeasurable
      have hfm : AEMeasurable (fun w ↦ ‖f (x₀ + adjointCLE L w)‖ₑ) volume :=
        (f.continuous.comp (continuous_const.add (adjointCLE L).continuous)).eNorm.measurable
          |>.aemeasurable
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqq'
        (f := fun w ↦ ‖K₀ (u - w)‖ₑ ^ (1 / q) * ‖f (x₀ + adjointCLE L w)‖ₑ)
        (g := fun w ↦ ‖K₀ (u - w)‖ₑ ^ (1 / q'))
        ((hKm.pow_const _).mul hfm) (hKm.pow_const _)
      have hsplit : ∫⁻ w, ‖K₀ (u - w)‖ₑ * ‖f (x₀ + adjointCLE L w)‖ₑ =
          ∫⁻ w, (‖K₀ (u - w)‖ₑ ^ (1 / q) * ‖f (x₀ + adjointCLE L w)‖ₑ) *
            ‖K₀ (u - w)‖ₑ ^ (1 / q') :=
        lintegral_congr fun w ↦ by
          rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
            one_div, one_div, hqq'.inv_add_inv_eq_one, ENNReal.rpow_one]
      simp only [Pi.mul_apply] at hhold
      rw [← hsplit] at hhold
      have hp1 : (∫⁻ w, (‖K₀ (u - w)‖ₑ ^ (1 / q) * ‖f (x₀ + adjointCLE L w)‖ₑ) ^ q) =
          ∫⁻ w, ‖K₀ (u - w)‖ₑ * ‖f (x₀ + adjointCLE L w)‖ₑ ^ q :=
        lintegral_congr fun w ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      have hp2 : (∫⁻ w, (‖K₀ (u - w)‖ₑ ^ (1 / q')) ^ q') = ENNReal.ofReal C_L1 := by
        rw [← hK1]
        exact lintegral_congr fun w ↦ by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'_pos.ne', ENNReal.rpow_one]
      rw [hp1, hp2] at hhold
      have hpow := ENNReal.rpow_le_rpow (hstep1.trans hhold) hq0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
        show (1 / q') * q = q - 1 by dsimp [q']; field_simp [hq0.ne', (sub_pos.mpr hq_gt).ne'],
        ENNReal.ofReal_rpow_of_pos hC_L1_pos, mul_comm] at hpow
      exact hpow
  -- Step 3: Bound `‖K₀ (u - w)‖ₑ` by `C₀ * (1 + √n) ^ E * sepPolyWt E 0 1 w`
  have hKbound : ∀ w, ‖K₀ (u - w)‖ₑ ≤
      ENNReal.ofReal (C₀ * (1 + Real.sqrt n) ^ E) *
        ENNReal.ofReal (sepPolyWt E 0 1 w) := fun w ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu_norm : ‖u‖ ≤ Real.sqrt n := by
      have h1 := norm_sub_le_sqrt_mul_half_of_mem_cube zero_le_one hu
      simpa only [sub_zero] using h1.trans (by linarith [Real.sqrt_nonneg n])
    have htri : 1 + ‖w‖ ≤ (1 + Real.sqrt n) * (1 + ‖u - w‖) := by
      have h1 := one_add_norm_div_le_mul zero_lt_one w u
      rw [div_one, div_one, div_one, norm_sub_rev] at h1
      calc 1 + ‖w‖ ≤ (1 + ‖u - w‖) * (1 + ‖u‖) := h1
        _ ≤ (1 + ‖u - w‖) * (1 + Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hu_norm 1) (by positivity)
        _ = (1 + Real.sqrt n) * (1 + ‖u - w‖) := mul_comm _ _
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity) htri (neg_nonpos.mpr hE)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hr
    have hpos : (0 : ℝ) < 1 + Real.sqrt n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hpos.le E)
    rw [← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    calc ‖K₀ (u - w)‖ ≤ C₀ * (1 + ‖u - w‖) ^ (-E) := hKdecay (u - w)
      _ ≤ C₀ * ((1 + Real.sqrt n) ^ E * (1 + ‖w‖) ^ (-E)) :=
          mul_le_mul_of_nonneg_left hmul hC₀.le
      _ = C₀ * (1 + Real.sqrt n) ^ E * sepPolyWt E 0 1 w := by
          simp only [sepPolyWt_apply, sub_zero, div_one, mul_assoc]
  -- Step 4: Apply cube shift-averaging and change variables back to `x₀ + L^* (Q(m, 1))`
  have hstep3 : ∫⁻ w, ‖K₀ (u - w)‖ₑ * ‖f (x₀ + adjointCLE L w)‖ₑ ^ q ≤
      ENNReal.ofReal (C₀ * (1 + Real.sqrt n) ^ E) *
        ∫⁻ w, ‖f (x₀ + adjointCLE L w)‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E 0 1 w) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    calc ‖K₀ (u - w)‖ₑ * ‖f (x₀ + adjointCLE L w)‖ₑ ^ q
        ≤ (ENNReal.ofReal (C₀ * (1 + Real.sqrt n) ^ E) *
            ENNReal.ofReal (sepPolyWt E 0 1 w)) * ‖f (x₀ + adjointCLE L w)‖ₑ ^ q :=
          mul_le_mul_left (hKbound w) _
      _ = ENNReal.ofReal (C₀ * (1 + Real.sqrt n) ^ E) *
            (‖f (x₀ + adjointCLE L w)‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E 0 1 w)) := by ring
  have havg := lintegral_mul_decay_le_tsum_cube hE zero_lt_one (0 : EuclideanSpace ℝ (Fin n))
    (fun w ↦ ‖f (x₀ + adjointCLE L w)‖ₑ ^ q)
  have hbox : ∀ m : Fin n → ℤ,
      ∫⁻ w in hypersurfaceCube 0 1, ‖f (x₀ + adjointCLE L (w + sepIV m))‖ₑ ^ q =
        ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
          ∫⁻ y in (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1,
            ‖f y‖ₑ ^ q := fun m ↦ by
    have hshift : ∫⁻ w in hypersurfaceCube 0 1, ‖f (x₀ + adjointCLE L (w + sepIV m))‖ₑ ^ q =
        ∫⁻ w in hypersurfaceCube (sepIV m) 1, ‖f (x₀ + adjointCLE L w)‖ₑ ^ q := by
      let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
        MeasurableEquiv.addRight (sepIV m)
      have hmp : MeasurePreserving e volume volume := measurePreserving_add_right volume _
      have hpre : e ⁻¹' hypersurfaceCube (sepIV m) 1 = hypersurfaceCube 0 1 := by
        ext w
        simp only [Set.mem_preimage, e, MeasurableEquiv.coe_addRight, mem_hypersurfaceCube_iff,
          WithLp.ofLp_add, Pi.add_apply, add_sub_cancel_right, WithLp.ofLp_zero, Pi.zero_apply,
          sub_zero]
      have h := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun w ↦ ‖f (x₀ + adjointCLE L w)‖ₑ ^ q) (hypersurfaceCube (sepIV m) 1)
      rw [hpre] at h
      simpa [e] using h
    rw [hshift]
    exact setLIntegral_comp_affine_adjoint L x₀ (isClosed_hypersurfaceCube (sepIV m) 1)
      (f.continuous.eNorm.measurable.pow_const q)
  simp_rw [one_smul, hbox] at havg
  calc ‖f (x₀ + adjointCLE L u)‖ₑ ^ q
      ≤ ENNReal.ofReal (C_L1 ^ (q - 1)) *
          ∫⁻ w, ‖K₀ (u - w)‖ₑ * ‖f (x₀ + adjointCLE L w)‖ₑ ^ q := hstep2
    _ ≤ ENNReal.ofReal (C_L1 ^ (q - 1)) *
          (ENNReal.ofReal (C₀ * (1 + Real.sqrt n) ^ E) *
            ∫⁻ w, ‖f (x₀ + adjointCLE L w)‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E 0 1 w)) :=
        mul_le_mul_right hstep3 _
    _ ≤ ENNReal.ofReal (C_L1 ^ (q - 1)) *
          (ENNReal.ofReal (C₀ * (1 + Real.sqrt n) ^ E) *
            (ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
              ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
                (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
                  ∫⁻ y in (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1,
                    ‖f y‖ₑ ^ q))) :=
        mul_le_mul_right (mul_le_mul_right havg _) _
    _ = ENNReal.ofReal C *
          ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-E)) *
            (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
              ∫⁻ y in (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1,
                ‖f y‖ₑ ^ q) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [C]; ring_nf

end DualBoxLocalConstancy

/-! ### Section 4: Local $L^2$ Orthogonality on Spatial Cubes -/

section LocalL2Orthogonality

/-- Pointwise multiplication of two complex-valued Schwartz functions on `ℝⁿ`. -/
noncomputable def sepSchMul {n : ℕ}
    (ψ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) ψ f

/-- Definitional unfolding of `sepSchMul ψ f`. -/
lemma sepSchMul_def {n : ℕ} (ψ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    sepSchMul ψ f = SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) ψ f := rfl

/-- Pointwise evaluation of the Schwartz product `sepSchMul ψ f`. -/
@[simp]
lemma sepSchMul_apply {n : ℕ} (ψ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    sepSchMul ψ f x = ψ x * f x := rfl

private lemma fourierInv_eq_fourier_neg {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ g x = 𝓕 g (-x) := by
  rw [Real.fourierInv_eq, Real.fourier_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [inner_neg_right, neg_neg]

/-- Convolution formula for the Fourier transform of a pointwise product of Schwartz functions:
`𝓕 (ψ * f) ξ = ((𝓕 ψ) ⋆ (𝓕 f)) ξ`. -/
lemma fourier_schwartzMul_apply {n : ℕ} (ψ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (𝓕 (sepSchMul ψ f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ =
      (⇑(𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        ⇑(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))) ξ := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  let conv : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.convolution B (𝓕 ψ) (𝓕 f)
  have hinv : (𝓕⁻ conv : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) = sepSchMul ψ f := by
    ext x
    rw [SchwartzMap.fourierInv_coe]
    have hconv_eq : (conv : EuclideanSpace ℝ (Fin n) → ℂ) =
        (⇑(𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ⋆[B]
          ⇑(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))) := by
      ext ζ; exact SchwartzMap.convolution_apply B (𝓕 ψ) (𝓕 f) ζ
    rw [hconv_eq, fourierInv_eq_fourier_neg,
      Real.fourier_mul_convolution_eq (𝓕 ψ).integrable (𝓕 f).integrable,
      ← fourierInv_eq_fourier_neg, ← fourierInv_eq_fourier_neg,
      ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_fourier_eq]
    rfl
  have hF : (𝓕 (sepSchMul ψ f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) = conv := by
    rw [← hinv, FourierTransform.fourier_fourierInv_eq]
  rw [hF]
  exact SchwartzMap.convolution_apply B (𝓕 ψ) (𝓕 f) ξ

/-- If `tsupport (𝓕 ψ) ⊆ B(0, r / 2)`, then `tsupport (𝓕 (ψ * f))` is contained in the open
`r`-thickening of `tsupport (𝓕 f)`. -/
lemma tsupp_four_sepSchMul_sub {n : ℕ} {r : ℝ} (hr : 0 < r)
    (ψ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hψ : tsupport (𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆ Metric.ball 0 (r / 2)) :
    tsupport (𝓕 (sepSchMul ψ f : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
      Metric.thickening r (tsupport (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ))) := by
  intro ξ hξ
  by_contra hnot
  have hfar : ∀ ζ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)), r ≤ ‖ξ - ζ‖ := by
    intro ζ hζ
    by_contra hlt
    push Not at hlt
    exact hnot (Metric.mem_thickening_iff.mpr ⟨ζ, hζ, by simpa [dist_eq_norm] using hlt⟩)
  have hzero : ∀ ξ' ∈ Metric.ball ξ (r / 2),
      𝓕 (sepSchMul ψ f : EuclideanSpace ℝ (Fin n) → ℂ) ξ' = 0 := fun ξ' hξ' ↦ by
    rw [← SchwartzMap.fourier_coe, fourier_schwartzMul_apply,
      convolution_def]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : ξ' - t ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ))
    · have hfar' : r ≤ ‖ξ - (ξ' - t)‖ := hfar (ξ' - t) ht
      have hdist : ‖ξ' - ξ‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hξ'
      have ht_ge : r / 2 ≤ ‖t‖ := by
        have htri : ‖ξ - (ξ' - t)‖ ≤ ‖ξ' - ξ‖ + ‖t‖ := by
          have heq : ξ - (ξ' - t) = t - (ξ' - ξ) := by abel
          rw [heq]; linarith [norm_sub_le t (ξ' - ξ)]
        linarith
      have ht_not : t ∉ tsupport (𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) := fun hmem ↦ by
        have hlt : ‖t‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hψ hmem
        linarith
      have hψ0 : (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) t = 0 := by
        rw [SchwartzMap.fourier_coe]
        exact image_eq_zero_of_notMem_tsupport ht_not
      simp [hψ0]
    · have hf0 : (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ' - t) = 0 := by
        rw [SchwartzMap.fourier_coe]
        exact image_eq_zero_of_notMem_tsupport ht
      simp [hf0]
  have hnot_mem : ξ ∉ tsupport (𝓕 (sepSchMul ψ f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
    notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds ξ (half_pos hr)) hzero)
  exact hnot_mem hξ

/-- Local $L^2$ orthogonality on a spatial cube `hypersurfaceCube c R`: if at every frequency `ξ`,
at most `M` indices `i ∈ S` have `ξ` in the `1 / (2 R)`-thickening of `tsupport (𝓕 (f i))`, then
the cube $L^2$ energy of `∑ i ∈ S, f i` is bounded by `C(n, E) * M` times the polynomially
weighted global $L^2$ sum. -/
theorem lintegral_norm_sq_sum_cube_le {n : ℕ} (E : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} (S : Finset ι) (M : ℕ) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
        ∀ (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
          (∀ (ξ : EuclideanSpace ℝ (Fin n)) (T : Finset ι), T ⊆ S →
            (∀ i ∈ T, ξ ∈ Metric.thickening (1 / (2 * R))
              (tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin n) → ℂ)))) → T.card ≤ M) →
          ∫⁻ x in hypersurfaceCube c R, ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (C * (M : ℝ)) *
              ∑ i ∈ S, ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x) := by
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope n (by positivity : (0 : ℝ) < 1 / 4)
  let ΦS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff
  let ψ₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ ΦS
  let k : ℕ := ⌈E / 2⌉₊
  have hk : E / 2 ≤ (k : ℝ) := Nat.le_ceil (E / 2)
  let B : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup
    (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ₀
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (apply_nonneg _ _)
  let C : ℝ := (B + 1) ^ 2
  have hC_pos : 0 < C := by positivity
  have hψ₀_decay : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖ψ₀ y‖ ^ 2 ≤ C * (1 + ‖y‖) ^ (-E) := fun y ↦ by
    have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
      (k := k) (n := 0) le_rfl le_rfl ψ₀ y
    rw [norm_iteratedFDeriv_zero] at hsem
    have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have hpow : (1 + ‖y‖) ^ (E / 2) ≤ (1 + ‖y‖) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 hk
    have hmul : (1 + ‖y‖) ^ (E / 2) * ‖ψ₀ y‖ ≤ B + 1 := by
      calc (1 + ‖y‖) ^ (E / 2) * ‖ψ₀ y‖ ≤ (1 + ‖y‖) ^ k * ‖ψ₀ y‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ ≤ B := hsem
        _ ≤ B + 1 := by linarith
    have hsq : ((1 + ‖y‖) ^ (E / 2) * ‖ψ₀ y‖) ^ 2 ≤ (B + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, ← Real.rpow_natCast ((1 + ‖y‖) ^ (E / 2)) 2,
      ← Real.rpow_mul (by positivity), show E / 2 * (2 : ℕ) = E by push_cast; ring] at hsq
    have hpos : 0 < (1 + ‖y‖) ^ E := Real.rpow_pos_of_pos (by positivity) E
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hsq
  refine ⟨C, hC_pos, fun {ι} S M c R hR f hov ↦ ?_⟩
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := schwartzAffine L (-(R⁻¹ • c)) ψ₀
  have hψ_apply : ∀ x, ψ x = ψ₀ (R⁻¹ • (x - c)) := fun x ↦ by
    change ψ₀ (L x + -(R⁻¹ • c)) = ψ₀ (R⁻¹ • (x - c))
    congr 1
    simp [L, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, sub_eq_add_neg]
  -- Pointwise lower bound `1 ≤ ‖ψ x‖` on `hypersurfaceCube c R`
  have hψ_ge : ∀ x ∈ hypersurfaceCube c R, 1 ≤ ‖ψ x‖ := fun x hx ↦ by
    rw [hψ_apply]
    have hmem : R⁻¹ • (x - c) ∈ unitFreqCube n := by
      rw [mem_unitFreqCube_iff_abs_le]
      intro i
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply,
        abs_mul, abs_inv, abs_of_pos hR]
      calc R⁻¹ * |x i - c i| ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left (hx i) (by positivity)
        _ = 1 / 2 := by field_simp [hR.ne']
        _ ≤ 1 := by norm_num
    have hΦS_coe : (ΦS : EuclideanSpace ℝ (Fin n) → ℂ) = Φ := rfl
    change 1 ≤ ‖(𝓕⁻ ΦS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (R⁻¹ • (x - c))‖
    rw [SchwartzMap.fourierInv_coe, hΦS_coe]
    exact hΦ.one_le_norm_fourierInv _ hmem
  -- Fourier support of `ψ` lies in `Metric.ball 0 (1 / (4 * R))`
  have hψ_supp : tsupport (𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
      Metric.ball 0 (1 / (4 * R)) := by
    have hF : ∀ ξ, 𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ) ξ =
        |LinearMap.det L.toLinearMap|⁻¹ •
          (𝐞 (⟪-(R⁻¹ • c), (adjointCLE L).symm ξ⟫) •
            Φ ((adjointCLE L).symm ξ)) := fun ξ ↦ by
      have hneg : 𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ) ξ =
          𝓕⁻ (fun y ↦ ψ₀ (L y + -(R⁻¹ • c))) (-ξ) := by
        rw [fourierInv_eq_fourier_neg, neg_neg]; rfl
      rw [hneg, fourierInv_affine_apply L (-(R⁻¹ • c)) (ψ₀ : _ → ℂ) (-ξ)]
      have hsymm_neg : (adjointCLE L).symm (-ξ) = -((adjointCLE L).symm ξ) := map_neg _ _
      rw [hsymm_neg, inner_neg_right, neg_neg]
      have hinv : 𝓕⁻ (ψ₀ : EuclideanSpace ℝ (Fin n) → ℂ) (-((adjointCLE L).symm ξ)) =
          Φ ((adjointCLE L).symm ξ) := by
        rw [fourierInv_eq_fourier_neg, neg_neg, ← SchwartzMap.fourier_coe]
        change (𝓕 (𝓕⁻ ΦS) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((adjointCLE L).symm ξ) = _
        rw [FourierTransform.fourier_fourierInv_eq]
        rfl
      rw [hinv]
    have hLsymm : ∀ ξ, (adjointCLE L).symm ξ = R • ξ := fun ξ ↦ by
      apply (adjointCLE L).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      refine ext_inner_left ℝ fun y ↦ ?_
      rw [adjointCLE_apply, ContinuousLinearMap.adjoint_inner_right]
      simp only [L, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.smulLeft_apply_apply,
        Units.smul_def, Units.val_mk0, real_inner_smul_left, real_inner_smul_right]
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    have hsub : Function.support (𝓕 (ψ : EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
        (fun ξ ↦ R • ξ) ⁻¹' tsupport Φ := fun ξ hξ ↦ by
      rw [Function.mem_support, hF, hLsymm] at hξ
      have hΦne : Φ (R • ξ) ≠ 0 := fun h0 ↦ hξ (by simp [h0])
      exact subset_tsupport Φ hΦne
    have hclosed : IsClosed ((fun ξ : EuclideanSpace ℝ (Fin n) ↦ R • ξ) ⁻¹' tsupport Φ) :=
      (isClosed_tsupport Φ).preimage (show Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ R • ξ)
        by fun_prop)
    refine (closure_minimal hsub hclosed).trans fun ξ hξ ↦ ?_
    have hball : R • ξ ∈ Metric.ball 0 (1 / 4) := hΦ.tsupport_subset_ball hξ
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hball
    rw [Metric.mem_ball, dist_zero_right]
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)]
    linarith
  -- Apply `eLpNorm_sum_two_le_of_bounded_overlap` to `i ↦ sepSchMul ψ (f i)`
  let g : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun i ↦ sepSchMul ψ (f i)
  have hgov : ∀ ξ, (S.filter fun i ↦
      (𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ ≠ 0).card ≤ M := fun ξ ↦ by
    refine hov ξ (S.filter fun i ↦ (𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ ≠ 0)
      (Finset.filter_subset _ S) fun i hi ↦ ?_
    have hne : 𝓕 (g i : EuclideanSpace ℝ (Fin n) → ℂ) ξ ≠ 0 := by
      rw [← SchwartzMap.fourier_coe]
      exact (Finset.mem_filter.mp hi).2
    have hrad : (1 / (2 * R)) / 2 = 1 / (4 * R) := by ring
    exact tsupp_four_sepSchMul_sub (by positivity : (0 : ℝ) < 1 / (2 * R))
      ψ (f i) (by rwa [hrad]) (subset_tsupport _ hne)
  have hl2 := eLpNorm_sum_two_le_of_bounded_overlap S g hgov
  -- Square `hl2` to get the `lintegral` bound
  have hl2_sq : ∫⁻ x, ‖∑ i ∈ S, g i x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (M : ℝ) * ∑ i ∈ S, ∫⁻ x, ‖g i x‖ₑ ^ (2 : ℝ) := by
    rw [hypersurfaceDecouplingBound_iff, ENNReal.ofReal_ofNat] at hl2
    have hsq := ENNReal.rpow_le_rpow hl2 zero_le_two
    have hlhs : eLpNorm (∑ i ∈ S, (g i : EuclideanSpace ℝ (Fin n) → ℂ)) 2 volume ^ (2 : ℝ) =
        ∫⁻ x, ‖∑ i ∈ S, g i x‖ₑ ^ (2 : ℝ) := by
      have hcont : Continuous (∑ i ∈ S, (g i : EuclideanSpace ℝ (Fin n) → ℂ)) := by
        have : (∑ i ∈ S, (g i : EuclideanSpace ℝ (Fin n) → ℂ)) = fun x ↦ ∑ i ∈ S, g i x := by
          ext x; simp
        rw [this]
        fun_prop
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hcont.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      exact lintegral_congr fun x ↦ by simp
    have hrhs_term : ∀ i ∈ S,
        eLpNorm (g i : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume ^ (2 : ℝ) =
          ∫⁻ x, ‖g i x‖ₑ ^ (2 : ℝ) := fun i _ ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (g i).continuous.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    rw [hlhs, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two,
      Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg M)] at hsq
    rwa [Finset.sum_congr rfl hrhs_term] at hsq
  -- Step 1: Dominate the cube integral by the windowed global integral
  have hdom : ∫⁻ x in hypersurfaceCube c R, ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ x, ‖∑ i ∈ S, g i x‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ x in hypersurfaceCube c R, ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in hypersurfaceCube c R, ‖∑ i ∈ S, g i x‖ₑ ^ (2 : ℝ) :=
          setLIntegral_mono' (isClosed_hypersurfaceCube c R).measurableSet fun x hx ↦ by
            have hfac : ∑ i ∈ S, g i x = ψ x * ∑ i ∈ S, f i x := by
              rw [Finset.mul_sum]; rfl
            rw [hfac, eNorm_mul]
            refine ENNReal.rpow_le_rpow ?_ zero_le_two
            calc ‖∑ i ∈ S, f i x‖ₑ = 1 * ‖∑ i ∈ S, f i x‖ₑ := (one_mul _).symm
              _ ≤ ‖ψ x‖ₑ * ‖∑ i ∈ S, f i x‖ₑ := by
                gcongr
                rw [← ofReal_norm]
                exact ENNReal.one_le_ofReal.mpr (hψ_ge x hx)
      _ ≤ ∫⁻ x, ‖∑ i ∈ S, g i x‖ₑ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
  -- Step 2: Pointwise decay bound on each `‖g i x‖ₑ ^ 2`
  have hpiece : ∀ i ∈ S, ∫⁻ x, ‖g i x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal C *
        ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x) := fun i _ ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    have hψ2 : ‖ψ x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal C * ENNReal.ofReal (sepPolyWt E c R x) := by
      rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        ← ENNReal.ofReal_mul hC_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two, hψ_apply]
      have hd := hψ₀_decay (R⁻¹ • (x - c))
      simpa only [sepPolyWt_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
        inv_mul_eq_div] using hd
    calc ‖g i x‖ₑ ^ (2 : ℝ) = ‖ψ x‖ₑ ^ (2 : ℝ) * ‖f i x‖ₑ ^ (2 : ℝ) := by
          rw [show g i x = ψ x * f i x from rfl, eNorm_mul,
            ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
      _ ≤ (ENNReal.ofReal C * ENNReal.ofReal (sepPolyWt E c R x)) *
            ‖f i x‖ₑ ^ (2 : ℝ) := mul_le_mul_left hψ2 _
      _ = ENNReal.ofReal C *
            (‖f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x)) := by ring
  calc ∫⁻ x in hypersurfaceCube c R, ‖∑ i ∈ S, f i x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x, ‖∑ i ∈ S, g i x‖ₑ ^ (2 : ℝ) := hdom
    _ ≤ ENNReal.ofReal (M : ℝ) * ∑ i ∈ S, ∫⁻ x, ‖g i x‖ₑ ^ (2 : ℝ) := hl2_sq
    _ ≤ ENNReal.ofReal (M : ℝ) *
          ∑ i ∈ S, ENNReal.ofReal C *
            ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x) :=
        mul_le_mul_right (Finset.sum_le_sum hpiece) _
    _ = ENNReal.ofReal (C * (M : ℝ)) *
          ∑ i ∈ S, ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (sepPolyWt E c R x) := by
        rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
          mul_comm (M : ℝ)]

end LocalL2Orthogonality

end MeasureTheory
