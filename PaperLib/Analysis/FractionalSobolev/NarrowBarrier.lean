module

public import PaperLib.Analysis.FractionalSobolev.HyperplaneAntisymmetric
public import PaperLib.Analysis.FractionalSobolev.Torsion

import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Chen--Wu Unbounded Narrow-Region Barrier Estimate

For `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`), `0 < s < 1`, and `0 < β < 2 * s`, this module constructs
the Chen--Wu unbounded narrow-region barrier `h = chenWuBarrier s β lam a b` and establishes its
membership in `L_s(ℝ^n)`, smoothness on the open strip `{lam - 2 * a < x 0 < lam}`, monotonicity
under reflection across `{x 0 = lam}`, and uniform fractional Laplacian lower bound:

* `h(x) = ((max (1 - ((x 0 - (lam - a)) / a)^2) 0)^s + 1) * (1 + b^2 * ‖x'‖^2)^(β / 2)`
  satisfies `h ≥ 1`, `h ∈ L_s(ℝ^n)`, `h ∈ C^∞({lam - 2 * a < x 0 < lam})`,
  `h(x^lam) ≤ h(x)` for `x 0 < lam`, and
  `(-Δ)^s h(x) / h(x) ≥ C₁ / a^(2 * s) - C₀ * b^(2 * s)` on `{lam - 2 * a < x 0 < lam}` with
  constants `C₁ > 0` and `C₀ ≥ 0` independent of `lam`, `a`, `b`, and `x`.

## Main declarations

* `MeasureTheory.tangentialNormSq`,
  `MeasureTheory.tangentialNormSq_def`,
  `MeasureTheory.tangentialNormSq_nonneg`,
  `MeasureTheory.tangentialNormSq_le_norm_sq`,
  `MeasureTheory.tangentialNormSq_zero`,
  `MeasureTheory.tangentialNormSq_neg`,
  `MeasureTheory.tangentialNormSq_hyperplaneReflect`:
  squared tangential Euclidean norm and basic API.
* `MeasureTheory.chenWuBarrier`,
  `MeasureTheory.chenWuBarrier_def`,
  `MeasureTheory.one_le_chenWuBarrier`,
  `MeasureTheory.chenWuBarrier_pos`,
  `MeasureTheory.chenWuBarrier_le_two_mul_weight`,
  `MeasureTheory.chenWuBarrier_reflect_le`,
  `MeasureTheory.memWeightedLs_chenWuBarrier`,
  `MeasureTheory.contDiffOn_chenWuBarrier`,
  `MeasureTheory.exists_chenWuBarrier_fracLaplacian_lower`:
  the Chen--Wu narrow-region barrier and its uniform fractional Laplacian lower bound.
-/

public section

namespace MeasureTheory

open Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal InnerProductSpace NNReal Real Topology

section ChenWuBarrier

variable {n : ℕ} [NeZero n]

/-- Squared tangential Euclidean norm `∑_{i ≠ 0} (x i) ^ 2` on `EuclideanSpace ℝ (Fin n)`. -/
def tangentialNormSq (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, if i = 0 then 0 else (x i) ^ 2

/-- Definitional formula for `tangentialNormSq`. -/
theorem tangentialNormSq_def (x : EuclideanSpace ℝ (Fin n)) :
    tangentialNormSq x = ∑ i : Fin n, if i = 0 then 0 else (x i) ^ 2 := by rfl

/-- Nonnegativity of `tangentialNormSq`. -/
theorem tangentialNormSq_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ tangentialNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]

/-- Upper bound `tangentialNormSq x ≤ ‖x‖ ^ 2`. -/
theorem tangentialNormSq_le_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    tangentialNormSq x ≤ ‖x‖ ^ 2 := by
  rw [tangentialNormSq_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]

/-- Evaluation of `tangentialNormSq` at zero. -/
@[simp, grind =]
theorem tangentialNormSq_zero :
    tangentialNormSq (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [tangentialNormSq_def]

/-- Negation invariance of `tangentialNormSq`. -/
@[simp, grind =]
theorem tangentialNormSq_neg (x : EuclideanSpace ℝ (Fin n)) :
    tangentialNormSq (-x) = tangentialNormSq x := by
  rw [tangentialNormSq_def, tangentialNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Reflection invariance of `tangentialNormSq` across `{x 0 = lam}`. -/
@[simp, grind =]
theorem tangentialNormSq_hyperplaneReflect (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tangentialNormSq (hyperplaneReflect lam x) = tangentialNormSq x := by
  rw [tangentialNormSq_def, tangentialNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : i = 0 <;> simp [hi, hyperplaneReflect_apply]

/-- The Chen--Wu unbounded narrow-region barrier
`((max (1 - ((x 0 - (lam - a)) / a)^2) 0)^s + 1) * (1 + b^2 * tangentialNormSq x)^(β / 2)`. -/
noncomputable def chenWuBarrier (s β lam a b : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (oneDimTorsion s ((x 0 - (lam - a)) / a) + 1) *
    (1 + b ^ 2 * tangentialNormSq x) ^ (β / 2)

/-- Definitional formula for `chenWuBarrier`. -/
theorem chenWuBarrier_def (s β lam a b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    chenWuBarrier s β lam a b x =
      (oneDimTorsion s ((x 0 - (lam - a)) / a) + 1) *
        (1 + b ^ 2 * tangentialNormSq x) ^ (β / 2) := by rfl

/-- Pointwise lower bound `1 ≤ chenWuBarrier s β lam a b x` for `0 ≤ β`. -/
theorem one_le_chenWuBarrier {s β lam a b : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ chenWuBarrier s β lam a b x := by
  rw [chenWuBarrier_def]
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (oneDimTorsion_nonneg _ _))
    (Real.one_le_rpow (by nlinarith [sq_nonneg b, tangentialNormSq_nonneg x]) (by linarith))

/-- Strict positivity of `chenWuBarrier s β lam a b x` for `0 ≤ β`. -/
theorem chenWuBarrier_pos {s β lam a b : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin n)) :
    0 < chenWuBarrier s β lam a b x :=
  zero_lt_one.trans_le (one_le_chenWuBarrier hβ x)

/-- Pointwise upper bound by `2 * (1 + b ^ 2 * tangentialNormSq x) ^ (β / 2)` for `0 ≤ s`. -/
theorem chenWuBarrier_le_two_mul_weight {s β lam a b : ℝ} (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin n)) :
    chenWuBarrier s β lam a b x ≤ 2 * (1 + b ^ 2 * tangentialNormSq x) ^ (β / 2) := by
  rw [chenWuBarrier_def]
  exact mul_le_mul_of_nonneg_right
    (by linarith [oneDimTorsion_le_one hs ((x 0 - (lam - a)) / a)])
    (Real.rpow_nonneg (by nlinarith [sq_nonneg b, tangentialNormSq_nonneg x]) _)

/-- Monotonicity under reflection across `{x 0 = lam}`: for `0 < s`, `0 < a`, and `x 0 < lam`,
the barrier at the reflected point `hyperplaneReflect lam x` is at most the barrier at `x`. -/
theorem chenWuBarrier_reflect_le {s β lam a b : ℝ} (hs : 0 < s) (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x 0 < lam) :
    chenWuBarrier s β lam a b (hyperplaneReflect lam x) ≤ chenWuBarrier s β lam a b x := by
  rw [chenWuBarrier_def, chenWuBarrier_def, tangentialNormSq_hyperplaneReflect]
  have hge1 : 1 ≤ |(hyperplaneReflect lam x 0 - (lam - a)) / a| := by
    rw [hyperplaneReflect_apply]; simp only [↓reduceIte]
    exact ((one_lt_div ha).mpr (by linarith)).le.trans (le_abs_self _)
  rw [oneDimTorsion_eq_zero_of_one_le_abs hs hge1, zero_add]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (oneDimTorsion_nonneg _ _))
    (Real.rpow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (sq_nonneg b) (tangentialNormSq_nonneg x))) _)

private lemma contDiff_tangentialNormSq :
    ContDiff ℝ (⊤ : ℕ∞) (tangentialNormSq (n := n)) := by
  have hproj : ∀ i : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ContDiff.sum fun i _ ↦ by
    by_cases hi : i = 0
    · simpa [hi] using contDiff_const
    · simpa [hi] using (hproj i).pow 2

/-- Membership of `chenWuBarrier s β lam a b` in `L_s(ℝ^n)` for `0 < s` and `0 ≤ β < 2 * s`. -/
theorem memWeightedLs_chenWuBarrier {s β lam a b : ℝ} (hs₀ : 0 < s)
    (hβ₀ : 0 ≤ β) (hβs : β < 2 * s) :
    MemWeightedLs s (chenWuBarrier (n := n) s β lam a b) := by
  have hcont : Continuous (chenWuBarrier (n := n) s β lam a b) :=
    (((continuous_oneDimTorsion hs₀.le).comp
        (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).sub continuous_const).div_const a)).add
        continuous_const).mul
      ((continuous_const.add (continuous_const.mul contDiff_tangentialNormSq.continuous)).rpow_const
        fun _ ↦ Or.inr (by linarith))
  rw [memWeightedLs_iff]
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  set α : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < α - β := by
    dsimp only [α]; linarith
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 * (1 + b ^ 2) ^ (β / 2) * 2 ^ (α / 2)) * (1 + ‖x‖ ^ 2) ^ (-(α - β) / 2)) volume :=
    (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n))
      (μ := volume) hfin).const_mul _
  refine hdom.mono' ((hcont.aestronglyMeasurable.mul
      ((continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)).inv₀
        (fun x ↦ (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
          (Real.rpow_nonneg (norm_nonneg x) α))).ne')).aestronglyMeasurable).congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)) (.of_forall fun x ↦ ?_)
  have hden_pos : 0 < 1 + ‖x‖ ^ α :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) α))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (chenWuBarrier_pos hβ₀ x), abs_of_pos hden_pos]
  have hbase : 1 + b ^ 2 * tangentialNormSq x ≤ (1 + b ^ 2) * (1 + ‖x‖ ^ 2) := by
    nlinarith [tangentialNormSq_le_norm_sq x, sq_nonneg b, sq_nonneg ‖x‖,
      tangentialNormSq_nonneg x]
  have hbase_nn : 0 ≤ 1 + b ^ 2 * tangentialNormSq x :=
    add_nonneg zero_le_one (mul_nonneg (sq_nonneg b) (tangentialNormSq_nonneg x))
  have hnum : chenWuBarrier s β lam a b x ≤
      2 * (1 + b ^ 2) ^ (β / 2) * (1 + ‖x‖ ^ 2) ^ (β / 2) := by
    refine (chenWuBarrier_le_two_mul_weight hs₀.le x).trans ?_
    calc 2 * (1 + b ^ 2 * tangentialNormSq x) ^ (β / 2)
        ≤ 2 * ((1 + b ^ 2) * (1 + ‖x‖ ^ 2)) ^ (β / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase_nn hbase (by linarith)) zero_le_two
      _ = 2 * (1 + b ^ 2) ^ (β / 2) * (1 + ‖x‖ ^ 2) ^ (β / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  have hden_ge : (1 + ‖x‖ ^ 2) ^ (α / 2) ≤ 2 ^ (α / 2) * (1 + ‖x‖ ^ α) := by
    have hsq : 1 + ‖x‖ ^ 2 ≤ 2 * max 1 (‖x‖ ^ 2) := by
      rcases le_total 1 (‖x‖ ^ 2) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    calc (1 + ‖x‖ ^ 2) ^ (α / 2)
        ≤ (2 * max 1 (‖x‖ ^ 2)) ^ (α / 2) := Real.rpow_le_rpow (by positivity) hsq (by positivity)
      _ = 2 ^ (α / 2) * (max 1 (‖x‖ ^ 2)) ^ (α / 2) :=
          Real.mul_rpow zero_le_two (zero_le_one.trans (le_max_left _ _))
      _ ≤ 2 ^ (α / 2) * (1 + ‖x‖ ^ α) := mul_le_mul_of_nonneg_left (by
          rcases le_total 1 (‖x‖ ^ 2) with h | h
          · rw [max_eq_right h, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x),
              show (2 : ℝ) * (α / 2) = α by ring]; linarith
          · rw [max_eq_left h, Real.one_rpow]; linarith [Real.rpow_nonneg (norm_nonneg x) α])
          (by positivity)
  have hinv : (1 + ‖x‖ ^ α)⁻¹ ≤ 2 ^ (α / 2) * (1 + ‖x‖ ^ 2) ^ (-(α / 2)) := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hden_pos,
      div_mul_eq_mul_div, one_le_div (by positivity)]
    linarith
  calc chenWuBarrier s β lam a b x / (1 + ‖x‖ ^ α)
      = chenWuBarrier s β lam a b x * (1 + ‖x‖ ^ α)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (2 * (1 + b ^ 2) ^ (β / 2) * (1 + ‖x‖ ^ 2) ^ (β / 2)) *
          (2 ^ (α / 2) * (1 + ‖x‖ ^ 2) ^ (-(α / 2))) :=
        mul_le_mul hnum hinv (inv_nonneg.mpr hden_pos.le) (by positivity)
    _ = (2 * (1 + b ^ 2) ^ (β / 2) * 2 ^ (α / 2)) * (1 + ‖x‖ ^ 2) ^ (-(α - β) / 2) := by
        rw [show (2 * (1 + b ^ 2) ^ (β / 2) * (1 + ‖x‖ ^ 2) ^ (β / 2)) *
            (2 ^ (α / 2) * (1 + ‖x‖ ^ 2) ^ (-(α / 2))) =
          (2 * (1 + b ^ 2) ^ (β / 2) * 2 ^ (α / 2)) *
            ((1 + ‖x‖ ^ 2) ^ (β / 2) * (1 + ‖x‖ ^ 2) ^ (-(α / 2))) by ring,
          ← Real.rpow_add (by positivity)]; congr 2; ring

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `chenWuBarrier` on the open strip
`{x | lam - 2 * a < x 0 ∧ x 0 < lam}` for `0 < a`. -/
theorem contDiffOn_chenWuBarrier {s β lam a b : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chenWuBarrier (n := n) s β lam a b)
      {x : EuclideanSpace ℝ (Fin n) | lam - 2 * a < x 0 ∧ x 0 < lam} := by
  have hproj : ∀ i : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h2_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + b ^ 2 * tangentialNormSq x) ^ (β / 2)) :=
    (contDiff_const.add (contDiff_const.mul contDiff_tangentialNormSq)).rpow_const_of_ne fun x ↦
      (by nlinarith [sq_nonneg b, tangentialNormSq_nonneg x] :
        (0 : ℝ) < 1 + b ^ 2 * tangentialNormSq x).ne'
  have h1_base : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 - ((x 0 - (lam - a)) / a) ^ 2) ^ s + 1)
      {x : EuclideanSpace ℝ (Fin n) | lam - 2 * a < x 0 ∧ x 0 < lam} := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ (x 0 - (lam - a)) / a) :=
      ((hproj 0).sub contDiff_const).div_const a
    refine (ContDiffOn.rpow_const_of_ne (contDiff_const.sub (hlin.pow 2)).contDiffOn
      fun x hx ↦ ?_).add contDiffOn_const
    have hlo : -1 < (x 0 - (lam - a)) / a := by rw [lt_div_iff₀ ha]; linarith [hx.1]
    have hhi : (x 0 - (lam - a)) / a < 1 := by rw [div_lt_iff₀ ha]; linarith [hx.2]
    exact (by nlinarith : (0 : ℝ) < 1 - ((x 0 - (lam - a)) / a) ^ 2).ne'
  refine (h1_base.mul h2_cd.contDiffOn).congr fun x hx ↦ ?_
  rw [chenWuBarrier_def, oneDimTorsion_def]
  have hlo : -1 < (x 0 - (lam - a)) / a := by rw [lt_div_iff₀ ha]; linarith [hx.1]
  have hhi : (x 0 - (lam - a)) / a < 1 := by rw [div_lt_iff₀ ha]; linarith [hx.2]
  rw [max_eq_left (by nlinarith : 0 ≤ 1 - ((x 0 - (lam - a)) / a) ^ 2)]

/-- Canonical linear isometry `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
EuclideanSpace ℝ (Fin (m + 1))` splitting off coordinate `0`. -/
private noncomputable def splitCoordZeroIsometry (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  { toLinearEquiv :=
      { toFun := fun p ↦ WithLp.toLp 2 (@Fin.cons m (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)
        map_add' := fun _ _ ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
        map_smul' := fun _ _ ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
        invFun := fun x ↦ WithLp.toLp 2 (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp))
        left_inv := fun _ ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
        right_inv := fun _ ↦ by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [Fin.tail] }
    norm_map' := fun p ↦ by
      change ‖WithLp.toLp 2 (@Fin.cons m (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)‖ = ‖p‖
      have hsq : ‖WithLp.toLp 2 (@Fin.cons m (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)‖ ^ 2 =
          ‖p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 (@Fin.cons m (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)),
        norm_nonneg p] }

/-- Near-field second-difference estimate for `y ↦ (1 + ‖y‖^2)^(β / 2)` (`0 < β < 2`). -/
private lemma tangential_weight_second_diff_near {m : ℕ} {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (y u : EuclideanSpace ℝ (Fin m)) (hu : ‖u‖ ≤ √(1 + ‖y‖ ^ 2) / 2) :
    |(1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
      2 * (1 + ‖y‖ ^ 2) ^ (β / 2)| ≤
      2 * (β * (1 + |β - 2|) * 4 ^ (1 - β / 2)) * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1) * ‖u‖ ^ 2 := by
  set C₂ : ℝ := β * (1 + |β - 2|) * 4 ^ (1 - β / 2)
  set R : ℝ := √(1 + ‖y‖ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  let q : ℝ → ℝ := fun t ↦ 1 + ‖y + t • u‖ ^ 2
  have hq_ge : ∀ t ∈ Icc (-1 : ℝ) 1, R ^ 2 / 4 ≤ q t := fun t ht ↦ by
    have htu : ‖t • u‖ ≤ R / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (abs_le.mpr ht) hu (norm_nonneg u) zero_le_one).trans_eq (one_mul _)
    by_cases hy : ‖y‖ ≤ R / 2
    · have : ‖y‖ ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
      have : (1 : ℝ) ≤ q t := by dsimp only [q]; linarith [sq_nonneg ‖y + t • u‖]
      nlinarith [hR2]
    · push Not at hy
      have htri : ‖y‖ - R / 2 ≤ ‖y + t • u‖ := by
        have := norm_sub_norm_le y (-(t • u)); rw [norm_neg, sub_neg_eq_add] at this; linarith
      dsimp only [q]
      have := pow_le_pow_left₀ (by linarith) htri 2
      nlinarith [hR2, sq_nonneg (‖y‖ - R)]
  have hq_pos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < q t := fun t ht ↦
    lt_of_lt_of_le (by positivity) (hq_ge t ht)
  let f : ℝ → ℝ := fun t ↦ (q t) ^ (β / 2)
  let f' : ℝ → ℝ := fun t ↦ β * (q t) ^ (β / 2 - 1) * (⟪y, u⟫_ℝ + t * ‖u‖ ^ 2)
  let f'' : ℝ → ℝ := fun t ↦
    β * (β - 2) * (q t) ^ (β / 2 - 2) * (⟪y, u⟫_ℝ + t * ‖u‖ ^ 2) ^ 2 +
      β * (q t) ^ (β / 2 - 1) * ‖u‖ ^ 2
  have hq_d : ∀ t : ℝ, HasDerivAt q (2 * (⟪y, u⟫_ℝ + t * ‖u‖ ^ 2)) t := fun t ↦ by
    have hq_eq : ∀ τ : ℝ, q τ = 1 + ‖y‖ ^ 2 + 2 * τ * ⟪y, u⟫_ℝ + τ ^ 2 * ‖u‖ ^ 2 := fun τ ↦ by
      dsimp only [q]; rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; ring
    have hd := ((((hasDerivAt_id t).const_mul 2).mul_const ⟪y, u⟫_ℝ).const_add (1 + ‖y‖ ^ 2)).add
      ((hasDerivAt_pow 2 t).mul_const (‖u‖ ^ 2))
    exact (hd.congr_of_eventuallyEq (.of_forall hq_eq)).congr_deriv (by ring)
  have hf_d : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦
    ((Real.hasDerivAt_rpow_const (p := β / 2) (x := q t)
      (Or.inl (hq_pos t ht).ne')).comp t (hq_d t)).congr_deriv (by dsimp only [f']; ring)
  have hf'_d : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f' (f'' t) t := fun t ht ↦ by
    have h1 := ((Real.hasDerivAt_rpow_const (p := β / 2 - 1) (x := q t)
      (Or.inl (hq_pos t ht).ne')).comp t (hq_d t)).const_mul β
    have h2 : HasDerivAt (fun τ : ℝ ↦ ⟪y, u⟫_ℝ + τ * ‖u‖ ^ 2) (‖u‖ ^ 2) t := by
      simpa using ((hasDerivAt_id t).mul_const (‖u‖ ^ 2)).const_add ⟪y, u⟫_ℝ
    exact (h1.mul h2).congr_deriv (by
      dsimp only [f'', Function.comp_apply]; rw [show β / 2 - 1 - 1 = β / 2 - 2 by ring]; ring)
  set B₂ : ℝ := C₂ * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1) * ‖u‖ ^ 2
  have hB₂_nn : 0 ≤ B₂ := by positivity
  have hf''_bd : ∀ t ∈ Icc (-1 : ℝ) 1, |f'' t| ≤ B₂ := fun t ht ↦ by
    have hqt := hq_pos t ht
    have hcs : (⟪y, u⟫_ℝ + t * ‖u‖ ^ 2) ^ 2 ≤ q t * ‖u‖ ^ 2 := by
      rw [show ⟪y, u⟫_ℝ + t * ‖u‖ ^ 2 = ⟪y + t • u, u⟫_ℝ by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]]
      have h1 : ⟪y + t • u, u⟫_ℝ ^ 2 ≤ ‖y + t • u‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (y + t • u) u) 2
      dsimp only [q]; nlinarith [sq_nonneg ‖u‖]
    have hpow : (q t) ^ (β / 2 - 1) ≤ 4 ^ (1 - β / 2) * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1) := by
      calc (q t) ^ (β / 2 - 1)
          ≤ (R ^ 2 / 4) ^ (β / 2 - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (hq_ge t ht) (by linarith)
        _ = (1 + ‖y‖ ^ 2) ^ (β / 2 - 1) / (4 : ℝ) ^ (β / 2 - 1) := by
            rw [hR2, Real.div_rpow (by positivity) (by positivity)]
        _ = 4 ^ (1 - β / 2) * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_sub]; ring
    have ht1 : |β * (β - 2) * (q t) ^ (β / 2 - 2) * (⟪y, u⟫_ℝ + t * ‖u‖ ^ 2) ^ 2| ≤
        β * |β - 2| * (q t) ^ (β / 2 - 1) * ‖u‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ₀,
        abs_of_pos (Real.rpow_pos_of_pos hqt _),
        abs_of_nonneg (sq_nonneg (⟪y, u⟫_ℝ + t * ‖u‖ ^ 2))]
      calc β * |β - 2| * (q t) ^ (β / 2 - 2) * (⟪y, u⟫_ℝ + t * ‖u‖ ^ 2) ^ 2
          ≤ β * |β - 2| * (q t) ^ (β / 2 - 2) * (q t * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = β * |β - 2| * ((q t) ^ (β / 2 - 2) * (q t) ^ (1 : ℝ)) * ‖u‖ ^ 2 := by
            rw [Real.rpow_one]; ring
        _ = β * |β - 2| * (q t) ^ (β / 2 - 1) * ‖u‖ ^ 2 := by
            rw [← Real.rpow_add hqt, show β / 2 - 2 + 1 = β / 2 - 1 by ring]
    have ht2 : |β * (q t) ^ (β / 2 - 1) * ‖u‖ ^ 2| = β * (q t) ^ (β / 2 - 1) * ‖u‖ ^ 2 :=
      abs_of_nonneg (by positivity)
    calc |f'' t|
        ≤ |β * (β - 2) * (q t) ^ (β / 2 - 2) * (⟪y, u⟫_ℝ + t * ‖u‖ ^ 2) ^ 2| +
            |β * (q t) ^ (β / 2 - 1) * ‖u‖ ^ 2| := abs_add_le _ _
      _ ≤ β * |β - 2| * (q t) ^ (β / 2 - 1) * ‖u‖ ^ 2 +
            β * (q t) ^ (β / 2 - 1) * ‖u‖ ^ 2 := by rw [ht2]; linarith
      _ = β * (1 + |β - 2|) * (q t) ^ (β / 2 - 1) * ‖u‖ ^ 2 := by ring
      _ ≤ β * (1 + |β - 2|) * (4 ^ (1 - β / 2) * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1)) * ‖u‖ ^ 2 := by
            gcongr
      _ = B₂ := by dsimp only [B₂, C₂]; ring
  let hfun : ℝ → ℝ := fun t ↦ f t + f (-t) - 2 * f 0
  have hh_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt hfun (f' t - f' (-t)) t := fun t ht ↦ by
    have h1 := hf_d t ⟨by linarith [ht.1], ht.2⟩
    have h2 := (hf_d (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t (hasDerivAt_neg t)
    exact ((h1.add h2).sub_const (2 * f 0)).congr_deriv (by ring)
  have hh_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t - f' (-t)‖ ≤ 2 * B₂ := fun t ht ↦ by
    have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hf'_d τ hτ).hasDerivWithinAt)
      (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hf''_bd τ hτ)
      (show -t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (show t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [ht.1], ht.2⟩)
    simp_rw [Real.norm_eq_abs] at hmv
    rw [show t - (-t) = 2 * t by ring,
      abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2 * t)] at hmv
    rw [Real.norm_eq_abs]
    nlinarith [ht.2, hB₂_nn]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hh_d t ht).hasDerivWithinAt) hh_bd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hh0 : hfun 0 = 0 := by simp [hfun]; ring
  have hh1 : hfun 1 = (1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
      2 * (1 + ‖y‖ ^ 2) ^ (β / 2) := by simp [hfun, f, q, sub_eq_add_neg]
  rw [hh1, hh0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt.trans_eq (by dsimp only [B₂]; ring)

/-- Uniform `ℝ^m` second-difference integral bound for the tangential weight
`ψ(y) = (1 + ‖y‖ ^ 2) ^ (β / 2)` (`0 < s < 1`, `0 < β < 2 * s`, `m ≥ 1`). -/
private lemma exists_tangential_weight_second_diff_bound (m : ℕ) [NeZero m] {s β : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hβ₀ : 0 < β) (hβs : β < 2 * s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : EuclideanSpace ℝ (Fin m),
      Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦
        |((1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
          2 * (1 + ‖y‖ ^ 2) ^ (β / 2))| / ‖u‖ ^ ((m : ℝ) + 2 * s)) volume ∧
      ∫ u : EuclideanSpace ℝ (Fin m),
        |((1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
          2 * (1 + ‖y‖ ^ 2) ^ (β / 2))| / ‖u‖ ^ ((m : ℝ) + 2 * s) ≤
        K * (1 + ‖y‖ ^ 2) ^ (β / 2) := by
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hm_pos)
  set α : ℝ := (m : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  set ωm : ℝ := (m : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1)
  have hωm_nn : 0 ≤ ωm := by positivity
  set C₂ : ℝ := β * (1 + |β - 2|) * 4 ^ (1 - β / 2)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hcompl : ∀ {p r : ℝ}, p < -(m : ℝ) → 0 < r →
      IntegrableOn (fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ p) (ball 0 r)ᶜ volume ∧
      ∫ u in (ball (0 : EuclideanSpace ℝ (Fin m)) r)ᶜ, ‖u‖ ^ p =
        ωm * (r ^ ((m : ℝ) + p) / -((m : ℝ) + p)) := fun {p r} hp hr ↦ by
    have hae : ((closedBall (0 : EuclideanSpace ℝ (Fin m)) r)ᶜ : Set _) =ᵐ[volume]
        (ball (0 : EuclideanSpace ℝ (Fin m)) r)ᶜ :=
      (volume.addHaar_closedBall_ae_eq_ball (0 : EuclideanSpace ℝ (Fin m)) r).compl
    have hint_cb : IntegrableOn (fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ p)
        (closedBall 0 r)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hr).mpr
        (by rwa [finrank_euclideanSpace_fin])
    refine ⟨hint_cb.congr_set_ae hae.symm, ?_⟩
    rw [← setIntegral_congr_set hae]
    let f : ℝ → ℝ := (Ioi r).indicator fun t ↦ t ^ p
    have hconv : ∫ u in (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)ᶜ, ‖u‖ ^ p =
        ∫ u : EuclideanSpace ℝ (Fin m), f ‖u‖ := by
      rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
      exact integral_congr_ae (.of_forall fun _ ↦ by
        simp [f, indicator, mem_closedBall, dist_zero_right])
    rw [hconv, integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin m))) f,
      finrank_euclideanSpace_fin]
    have heq : EqOn (fun t : ℝ ↦ t ^ (m - 1) • f t)
        ((Ioi r).indicator fun t ↦ t ^ ((m : ℝ) - 1 + p)) (Ioi 0) := fun t ht ↦ by
      by_cases h : r < t
      · simp only [f, indicator_of_mem (mem_Ioi.mpr h), smul_eq_mul]
        rw [← Real.rpow_natCast t (m - 1), Nat.cast_sub hm_pos, Nat.cast_one, ← Real.rpow_add ht]
      · simp [f, h]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hr.le), integral_Ioi_rpow_of_lt (by linarith) hr]
    simp only [nsmul_eq_mul, smul_eq_mul, show (m : ℝ) - 1 + p + 1 = (m : ℝ) + p by ring]
    dsimp only [ωm]; field_simp [(by linarith : (m : ℝ) + p ≠ 0)]
  set K : ℝ := 2 * C₂ * ωm * ((1 / 2 : ℝ) ^ (2 - 2 * s) / (2 - 2 * s)) +
    (2 * 3 ^ β + 2) * ωm * ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s)) +
    2 * 3 ^ β * ωm * ((1 / 2 : ℝ) ^ (β - 2 * s) / (2 * s - β))
  have hK_nn : 0 ≤ K := by
    have : 0 < 2 - 2 * s := by linarith
    have : 0 < 2 * s - β := by linarith
    positivity
  refine ⟨K, hK_nn, fun y ↦ ?_⟩
  set R : ℝ := √(1 + ‖y‖ ^ 2)
  have hR_ge1 : 1 ≤ R := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖y‖])
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hR2 : R ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hRβ : R ^ β = (1 + ‖y‖ ^ 2) ^ (β / 2) := by
    rw [← hR2, ← Real.rpow_two R, ← Real.rpow_mul hR_pos.le, show (2 : ℝ) * (β / 2) = β by ring]
  have hR_half : 0 < R / 2 := by positivity
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦
    |((1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
      2 * (1 + ‖y‖ ^ 2) ^ (β / 2))| / ‖u‖ ^ α
  have hg_meas : AEStronglyMeasurable g volume :=
    ((by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin m) ↦
        |(1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
          2 * (1 + ‖y‖ ^ 2) ^ (β / 2)|).aestronglyMeasurable.mul
      (measurable_norm.pow_const α).inv.aestronglyMeasurable).congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg u) _)
  have hdom_in : IntegrableOn (fun u : EuclideanSpace ℝ (Fin m) ↦
      (2 * C₂ * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1)) * ‖u‖ ^ (2 - α)) (ball 0 (R / 2)) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (mu := volume) (s := 2 - α)
      (by rw [finrank_euclideanSpace_fin]; dsimp only [α]; linarith)).const_mul _
  have hpt_in : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (R / 2),
      g u ≤ (2 * C₂ * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1)) * ‖u‖ ^ (2 - α) := fun u hu ↦ by
    have hsec :=
      tangential_weight_second_diff_near hβ₀ (by linarith) y u (mem_ball_zero_iff.mp hu).le
    by_cases h0 : u = 0
    · subst h0; simp only [g, norm_zero, Real.zero_rpow hα.ne', div_zero]; positivity
    · dsimp only [g]
      calc |(1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
              2 * (1 + ‖y‖ ^ 2) ^ (β / 2)| / ‖u‖ ^ α
          ≤ (2 * C₂ * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1) * ‖u‖ ^ 2) / ‖u‖ ^ α :=
            div_le_div_of_nonneg_right hsec (Real.rpow_nonneg (norm_nonneg u) _)
        _ = (2 * C₂ * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1)) * (‖u‖ ^ (2 : ℝ) / ‖u‖ ^ α) := by
            rw [mul_div_assoc, Real.rpow_two]
        _ = (2 * C₂ * (1 + ‖y‖ ^ 2) ^ (β / 2 - 1)) * ‖u‖ ^ (2 - α) := by
            rw [← Real.rpow_sub (norm_pos_iff.mpr h0)]
  have hint_in : IntegrableOn g (ball 0 (R / 2)) volume :=
    hdom_in.mono' hg_meas.restrict ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
      (.of_forall fun u hu ↦ by rw [Real.norm_of_nonneg (hg_nn u)]; exact hpt_in u hu))
  have hc1 := hcompl (p := -α) (r := R / 2) (by dsimp only [α]; linarith) hR_half
  have hc2 := hcompl (p := β - α) (r := R / 2) (by dsimp only [α]; linarith) hR_half
  have hdom_out : IntegrableOn (fun u : EuclideanSpace ℝ (Fin m) ↦
      ((2 * 3 ^ β + 2) * R ^ β) * ‖u‖ ^ (-α) + (2 * 3 ^ β) * ‖u‖ ^ (β - α))
      (ball 0 (R / 2))ᶜ volume := (hc1.1.const_mul _).add (hc2.1.const_mul _)
  have hpt_out : ∀ u ∈ (ball (0 : EuclideanSpace ℝ (Fin m)) (R / 2))ᶜ,
      g u ≤ ((2 * 3 ^ β + 2) * R ^ β) * ‖u‖ ^ (-α) + (2 * 3 ^ β) * ‖u‖ ^ (β - α) := fun u hu ↦ by
    have hu_pos : 0 < ‖u‖ := hR_half.trans_le (by simpa [mem_ball, dist_zero_right] using hu)
    have hpm : ∀ σ : ℝ, |σ| = 1 →
        (1 + ‖y + σ • u‖ ^ 2) ^ (β / 2) ≤ 3 ^ β * (R ^ β + ‖u‖ ^ β) := fun σ hσ ↦ by
      have hsq : 1 + ‖y + σ • u‖ ^ 2 ≤ (3 * max R ‖u‖) ^ 2 := by
        have h1 : ‖y + σ • u‖ ≤ ‖y‖ + ‖u‖ :=
          (norm_add_le y (σ • u)).trans_eq (by rw [norm_smul, Real.norm_eq_abs, hσ, one_mul])
        have hyR : ‖y‖ ≤ R := by nlinarith [hR2, norm_nonneg y, hR_pos]
        have h2 : 1 + ‖y + σ • u‖ ^ 2 ≤ (R + ‖u‖) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [hR2, norm_nonneg y, norm_nonneg u]
        exact h2.trans (pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_left R ‖u‖, le_max_right R ‖u‖]) 2)
      calc (1 + ‖y + σ • u‖ ^ 2) ^ (β / 2)
          ≤ ((3 * max R ‖u‖) ^ 2) ^ (β / 2) := Real.rpow_le_rpow (by positivity) hsq (by positivity)
        _ = (3 * max R ‖u‖) ^ β := by
            rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
            congr 1; ring
        _ = 3 ^ β * (max R ‖u‖) ^ β := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ 3 ^ β * (R ^ β + ‖u‖ ^ β) := mul_le_mul_of_nonneg_left (by
            rcases le_total R ‖u‖ with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg hR_pos.le β]
            · rw [max_eq_left h]; linarith [Real.rpow_nonneg hu_pos.le β]) (by positivity)
    have hplus := hpm 1 abs_one; rw [one_smul] at hplus
    have hminus := hpm (-1) (by simp); rw [neg_one_smul, ← sub_eq_add_neg] at hminus
    have hnum : |(1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
        2 * (1 + ‖y‖ ^ 2) ^ (β / 2)| ≤ (2 * 3 ^ β + 2) * R ^ β + 2 * 3 ^ β * ‖u‖ ^ β := by
      have ha1 : 0 ≤ (1 + ‖y + u‖ ^ 2) ^ (β / 2) := Real.rpow_nonneg (by positivity) _
      have ha2 : 0 ≤ (1 + ‖y - u‖ ^ 2) ^ (β / 2) := Real.rpow_nonneg (by positivity) _
      have ha3 : 0 ≤ (1 + ‖y‖ ^ 2) ^ (β / 2) := Real.rpow_nonneg (by positivity) _
      calc |(1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
              2 * (1 + ‖y‖ ^ 2) ^ (β / 2)|
          ≤ (1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) +
              2 * (1 + ‖y‖ ^ 2) ^ (β / 2) := by rw [abs_le]; constructor <;> linarith
        _ ≤ 3 ^ β * (R ^ β + ‖u‖ ^ β) + 3 ^ β * (R ^ β + ‖u‖ ^ β) + 2 * R ^ β := by linarith [hRβ]
        _ = (2 * 3 ^ β + 2) * R ^ β + 2 * 3 ^ β * ‖u‖ ^ β := by ring
    dsimp only [g]
    calc |(1 + ‖y + u‖ ^ 2) ^ (β / 2) + (1 + ‖y - u‖ ^ 2) ^ (β / 2) -
            2 * (1 + ‖y‖ ^ 2) ^ (β / 2)| / ‖u‖ ^ α
        ≤ ((2 * 3 ^ β + 2) * R ^ β + 2 * 3 ^ β * ‖u‖ ^ β) / ‖u‖ ^ α :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hu_pos.le _)
      _ = ((2 * 3 ^ β + 2) * R ^ β) * ‖u‖ ^ (-α) + (2 * 3 ^ β) * ‖u‖ ^ (β - α) := by
          rw [add_div, div_eq_mul_inv, Real.rpow_neg hu_pos.le, mul_div_assoc,
            ← Real.rpow_sub hu_pos]
  have hint_out : IntegrableOn g (ball 0 (R / 2))ᶜ volume :=
    hdom_out.mono' hg_meas.restrict ((ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet).mpr
      (.of_forall fun u hu ↦ by rw [Real.norm_of_nonneg (hg_nn u)]; exact hpt_out u hu))
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin m)) (R / 2))]
    exact hint_in.union hint_out
  refine ⟨hg_int, ?_⟩
  rw [← integral_add_compl (s := ball 0 (R / 2)) isOpen_ball.measurableSet hg_int]
  have h1 : ∫ u in ball (0 : EuclideanSpace ℝ (Fin m)) (R / 2), g u ≤
      2 * C₂ * ωm * ((1 / 2 : ℝ) ^ (2 - 2 * s) / (2 - 2 * s)) * R ^ β := by
    have hm := setIntegral_mono_on hint_in hdom_in isOpen_ball.measurableSet hpt_in
    rw [integral_const_mul, TauCeti.integral_norm_rpow_ball (mu := volume)
        (by rw [finrank_euclideanSpace_fin]; dsimp only [α]; linarith) hR_half.le,
      finrank_euclideanSpace_fin] at hm
    have hcoeff_nn : 0 ≤ 2 * C₂ * ωm * ((1 / 2 : ℝ) ^ (2 - 2 * s) / (2 - 2 * s)) := by
      have : 0 < 2 - 2 * s := by linarith
      positivity
    refine hm.trans ?_
    rw [show (m : ℝ) + (2 - α) = 2 - 2 * s by dsimp only [α]; ring,
      show R / 2 = R * (1 / 2) by ring, Real.mul_rpow hR_pos.le (by positivity),
      ← hR2, ← Real.rpow_two R, ← Real.rpow_mul hR_pos.le]
    calc 2 * C₂ * R ^ (2 * (β / 2 - 1)) *
          (ωm * (R ^ (2 - 2 * s) * (1 / 2) ^ (2 - 2 * s) / (2 - 2 * s)))
        = 2 * C₂ * ωm * ((1 / 2 : ℝ) ^ (2 - 2 * s) / (2 - 2 * s)) *
            (R ^ (2 * (β / 2 - 1)) * R ^ (2 - 2 * s)) := by ring
      _ = 2 * C₂ * ωm * ((1 / 2 : ℝ) ^ (2 - 2 * s) / (2 - 2 * s)) * R ^ (β - 2 * s) := by
          rw [← Real.rpow_add hR_pos]; congr 2; ring
      _ ≤ 2 * C₂ * ωm * ((1 / 2 : ℝ) ^ (2 - 2 * s) / (2 - 2 * s)) * R ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith))
            hcoeff_nn
  have h2 : ∫ u in (ball (0 : EuclideanSpace ℝ (Fin m)) (R / 2))ᶜ, g u ≤
      ((2 * 3 ^ β + 2) * ωm * ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s)) +
        2 * 3 ^ β * ωm * ((1 / 2 : ℝ) ^ (β - 2 * s) / (2 * s - β))) * R ^ β := by
    have hm :=
      setIntegral_mono_on hint_out hdom_out isOpen_ball.isClosed_compl.measurableSet hpt_out
    rw [integral_add (hc1.1.const_mul _) (hc2.1.const_mul _), integral_const_mul,
      integral_const_mul,
      hc1.2, hc2.2, show (m : ℝ) + -α = -2 * s by dsimp only [α]; ring,
      show (m : ℝ) + (β - α) = β - 2 * s by dsimp only [α]; ring,
      show -(-2 * s) = 2 * s by ring, show -(β - 2 * s) = 2 * s - β by ring,
      show (R / 2) ^ (-2 * s) = R ^ (-2 * s) * (1 / 2 : ℝ) ^ (-2 * s) by
        rw [show R / 2 = R * (1 / 2) by ring, Real.mul_rpow hR_pos.le (by positivity)],
      show (R / 2) ^ (β - 2 * s) = R ^ (β - 2 * s) * (1 / 2 : ℝ) ^ (β - 2 * s) by
        rw [show R / 2 = R * (1 / 2) by ring, Real.mul_rpow hR_pos.le (by positivity)]] at hm
    have hR_neg : R ^ (-2 * s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR_ge1 (by linarith)
    have hR_sub : R ^ (β - 2 * s) ≤ R ^ β := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith)
    have ht1 : (2 * 3 ^ β + 2) * R ^ β * (ωm * (R ^ (-2 * s) * (1 / 2) ^ (-2 * s) / (2 * s))) ≤
        (2 * 3 ^ β + 2) * ωm * ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s)) * R ^ β := by
      calc (2 * 3 ^ β + 2) * R ^ β * (ωm * (R ^ (-2 * s) * (1 / 2) ^ (-2 * s) / (2 * s)))
          = (2 * 3 ^ β + 2) * ωm * ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s)) * R ^ β * R ^ (-2 * s) := by
            ring
        _ ≤ (2 * 3 ^ β + 2) * ωm * ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s)) * R ^ β * 1 := by gcongr
        _ = _ := mul_one _
    have ht2 : 2 * 3 ^ β * (ωm * (R ^ (β - 2 * s) * (1 / 2) ^ (β - 2 * s) / (2 * s - β))) ≤
        2 * 3 ^ β * ωm * ((1 / 2 : ℝ) ^ (β - 2 * s) / (2 * s - β)) * R ^ β := by
      have : 0 < 2 * s - β := by linarith
      calc 2 * 3 ^ β * (ωm * (R ^ (β - 2 * s) * (1 / 2) ^ (β - 2 * s) / (2 * s - β)))
          = 2 * 3 ^ β * ωm * ((1 / 2 : ℝ) ^ (β - 2 * s) / (2 * s - β)) * R ^ (β - 2 * s) := by ring
        _ ≤ 2 * 3 ^ β * ωm * ((1 / 2 : ℝ) ^ (β - 2 * s) / (2 * s - β)) * R ^ β := by gcongr
    linarith
  rw [← hRβ]; dsimp only [K]; linarith

/-- **Chen--Wu unbounded narrow-region barrier estimate**: on `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`),
for `0 < s < 1` and `0 < β < 2 * s`, there exist constants `C₁ > 0` and `C₀ ≥ 0` (independent of
`lam`, `a`, `b`, and `x`) such that for all `a > 0`, `b > 0`, `lam : ℝ`, and `x` in the open strip
`{lam - 2 * a < x 0 < lam}`, `(-Δ)^s h(x) / h(x) ≥ C₁ / a ^ (2 * s) - C₀ * b ^ (2 * s)`. -/
theorem exists_chenWuBarrier_fracLaplacian_lower {s β : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hβ₀ : 0 < β) (hβs : β < 2 * s) :
    ∃ C₁ > 0, ∃ C₀ ≥ 0, ∀ (lam a b : ℝ), 0 < a → 0 < b →
      ∀ x : EuclideanSpace ℝ (Fin n), lam - 2 * a < x 0 → x 0 < lam →
        C₁ / a ^ (2 * s) - C₀ * b ^ (2 * s) ≤
          fracLaplacianPointwise s (chenWuBarrier s β lam a b) x /
            chenWuBarrier s β lam a b x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst (m + 1) (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos (m + 1) (by linarith) (by linarith)
  have hsin_pos : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rcases eq_or_ne m 0 with rfl | hm_ne
  · set C₁ : ℝ :=
      MeasureTheory.fractionalKernelConst 1 (2 * s) * (Real.pi / Real.sin (Real.pi * s)) / 2
    refine ⟨C₁, by positivity, 0, le_rfl, fun lam a b ha _ x hx1 hx2 ↦ ?_⟩
    rw [zero_mul, sub_zero]
    have htang0 : ∀ y : EuclideanSpace ℝ (Fin 1), tangentialNormSq y = 0 := fun y ↦ by
      rw [tangentialNormSq_def, Fin.sum_univ_one]; simp
    have heq_f : chenWuBarrier s β lam a b =
        fun y : EuclideanSpace ℝ (Fin 1) ↦ oneDimTorsion s ((y 0 - (lam - a)) / a) + 1 := by
      ext y; rw [chenWuBarrier_def, htang0, mul_zero, add_zero, Real.one_rpow, mul_one]
    have hFL_eq : fracLaplacianPointwise s (chenWuBarrier s β lam a b) x =
        a ^ (-2 * s) *
          (MeasureTheory.fractionalKernelConst 1 (2 * s) * (Real.pi / Real.sin (Real.pi * s))) := by
      let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
        { toLinearEquiv :=
            { toFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
              map_add' := fun _ _ ↦ by ext i; simp
              map_smul' := fun _ _ ↦ by ext i; simp
              invFun := fun y ↦ y 0
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ by ext i; rw [Fin.eq_zero i] }
          norm_map' := fun t ↦ by
            change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ = ‖t‖
            have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ ^ 2 = ‖t‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
            nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)), norm_nonneg t] }
      have he0 : ∀ t : ℝ, (e t) 0 = t := fun _ ↦ rfl
      rw [heq_f, fracLaplacianPointwise_def, finrank_euclideanSpace_fin, Nat.cast_one,
        ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
      have hcongr : ∫ t : ℝ,
          ((oneDimTorsion s (((x + e t) 0 - (lam - a)) / a) + 1) +
            (oneDimTorsion s (((x - e t) 0 - (lam - a)) / a) + 1) -
            2 * (oneDimTorsion s ((x 0 - (lam - a)) / a) + 1)) / ‖e t‖ ^ ((1 : ℝ) + 2 * s) =
          ∫ t : ℝ,
            (oneDimTorsion s ((x 0 + t - (lam - a)) / a) +
              oneDimTorsion s ((x 0 - t - (lam - a)) / a) -
              2 * oneDimTorsion s ((x 0 - (lam - a)) / a)) / ‖t‖ ^ ((1 : ℝ) + 2 * s) :=
        integral_congr_ae (.of_forall fun t ↦ by
          dsimp only; rw [e.norm_map]; simp only [PiLp.add_apply, PiLp.sub_apply, he0]; ring_nf)
      rw [hcongr]
      have h1 := fracLaplacianPointwise_comp_sub_right s
        (fun z : ℝ ↦ oneDimTorsion s (a⁻¹ • z)) (lam - a) (x 0)
      have h2 := fracLaplacianPointwise_comp_inv_smul s ha (oneDimTorsion s) (x 0 - (lam - a))
      have hz : a⁻¹ • (x 0 - (lam - a)) ∈ Ioo (-1 : ℝ) 1 := by
        rw [smul_eq_mul, inv_mul_eq_div]
        exact ⟨(lt_div_iff₀ ha).mpr (by linarith), (div_lt_iff₀ ha).mpr (by linarith)⟩
      rw [fracLaplacianPointwise_oneDimTorsion hs₀ hs₁ hz] at h2
      rw [h2, fracLaplacianPointwise_def, Module.finrank_self, Nat.cast_one] at h1
      rw [← h1]; congr 1
      exact integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; simp only [smul_eq_mul, inv_mul_eq_div])
    have hbx_le : chenWuBarrier s β lam a b x ≤ 2 := by
      simpa [htang0] using chenWuBarrier_le_two_mul_weight hs₀.le x
    rw [hFL_eq, show -2 * s = -(2 * s) by ring, Real.rpow_neg ha.le,
      show C₁ / a ^ (2 * s) = (a ^ (2 * s))⁻¹ *
        (MeasureTheory.fractionalKernelConst 1 (2 * s) * (Real.pi / Real.sin (Real.pi * s))) / 2 by
        dsimp only [C₁]; ring]
    exact div_le_div_of_nonneg_left (by positivity) (chenWuBarrier_pos hβ₀.le x) hbx_le
  -- General case `m ≥ 1` (`n = m + 1 ≥ 2`).
  have : NeZero m := ⟨hm_ne⟩
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
  have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
  set α : ℝ := ((m + 1 : ℕ) : ℝ) + 2 * s
  have hfin_m : (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) < α := by
    rw [finrank_euclideanSpace_fin]; dsimp only [α]; push_cast; linarith
  have hI_int : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ (1 + ‖w‖ ^ 2) ^ (-α / 2))
      volume :=
    (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin m)) (μ := volume) hfin_m).congr
      (.of_forall fun _ ↦ by rw [neg_div])
  set I_slice : ℝ := ∫ w : EuclideanSpace ℝ (Fin m), (1 + ‖w‖ ^ 2) ^ (-α / 2)
  have hI_pos : 0 < I_slice := by
    rw [show I_slice = Real.pi ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) / 2) *
      Real.Gamma ((α - Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) / Real.Gamma (α / 2) from
      TauCeti.integral_rpow_neg_one_add_norm_sq hfin_m]
    have h1 := Real.Gamma_pos_of_pos (show 0 < (α - Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2
      by linarith)
    have h2 := Real.Gamma_pos_of_pos (show 0 < α / 2 by positivity)
    positivity
  have hJ_int : Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (-α / 2)) volume := by
    simpa [neg_div] using TauCeti.integrable_one_add_sq_rpow (s := α / 2)
      (by dsimp only [α]; push_cast; linarith)
  set J_1 : ℝ := ∫ t : ℝ, (1 + t ^ 2) ^ (-α / 2)
  have hJ_nn : 0 ≤ J_1 := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  obtain ⟨K_m, hK_nn, hK_bd⟩ := exists_tangential_weight_second_diff_bound m hs₀ hs₁ hβ₀ hβs
  set c : ℝ := MeasureTheory.fractionalKernelConst (m + 1) (2 * s)
  set C₁ : ℝ := c * I_slice * (Real.pi / Real.sin (Real.pi * s)) / 2
  set C₀ : ℝ := c * J_1 * K_m
  refine ⟨C₁, by positivity, C₀, by positivity, fun lam a b ha hb x hx1 hx2 ↦ ?_⟩
  let S := splitCoordZeroIsometry m
  let Φ : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p ↦ S (WithLp.toLp 2 p)
  have hΦ_mp : MeasurePreserving Φ (volume.prod volume) volume :=
    S.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin m)))
  have hΦ_me : MeasurableEmbedding Φ :=
    S.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin m))).measurableEmbedding
  have hΦ_norm : ∀ p : ℝ × EuclideanSpace ℝ (Fin m), ‖Φ p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := fun p ↦ by
    dsimp only [Φ]; rw [S.norm_map, WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hΦ_tang : ∀ p : ℝ × EuclideanSpace ℝ (Fin m), tangentialNormSq (Φ p) = ‖p.2‖ ^ 2 :=
    fun p ↦ by
      rw [tangentialNormSq_def, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
      simp only [↓reduceIte, Fin.succ_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]; rfl
  set x₀ : ℝ := x 0
  set x' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Fin.tail x.ofLp)
  have hx_eq : x = Φ (x₀, x') := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  have hΦ_add : ∀ p q : ℝ × EuclideanSpace ℝ (Fin m), Φ p + Φ q = Φ (p.1 + q.1, p.2 + q.2) :=
    fun p q ↦ by dsimp only [Φ]; rw [← S.map_add]; rfl
  have hΦ_sub : ∀ p q : ℝ × EuclideanSpace ℝ (Fin m), Φ p - Φ q = Φ (p.1 - q.1, p.2 - q.2) :=
    fun p q ↦ by dsimp only [Φ]; rw [← S.map_sub]; rfl
  let φ : ℝ → ℝ := fun t ↦ oneDimTorsion s ((t - (lam - a)) / a) + 1
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ (1 + b ^ 2 * ‖y‖ ^ 2) ^ (β / 2)
  have hbar_split : ∀ p : ℝ × EuclideanSpace ℝ (Fin m),
      chenWuBarrier s β lam a b (Φ p) = φ p.1 * ψ p.2 := fun p ↦ by
    rw [chenWuBarrier_def, hΦ_tang]; rfl
  have hφ_nn : ∀ t, 0 ≤ φ t := fun t ↦
    by dsimp only [φ]; linarith [oneDimTorsion_nonneg s ((t - (lam - a)) / a)]
  have hφ_le2 : ∀ t, φ t ≤ 2 := fun t ↦
    by dsimp only [φ]; linarith [oneDimTorsion_le_one hs₀.le ((t - (lam - a)) / a)]
  have hψ_pos : ∀ y, 0 < ψ y := fun _ ↦ Real.rpow_pos_of_pos (by positivity) _
  have hcφ : Continuous φ :=
    ((continuous_oneDimTorsion hs₀.le).comp
      ((continuous_id.sub continuous_const).div_const a)).add continuous_const
  have hcψ : Continuous ψ :=
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).rpow_const
      fun _ ↦ Or.inr (by linarith : 0 ≤ β / 2)
  let T1 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
    ((φ (x₀ + p.1) + φ (x₀ - p.1) - 2 * φ x₀) * ψ x') / (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (α / 2)
  let T2 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
    ((1 / 2 : ℝ) * (φ (x₀ + p.1) + φ (x₀ - p.1)) * (ψ (x' + p.2) + ψ (x' - p.2) - 2 * ψ x')) /
      (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (α / 2)
  have hT1_1d_int : Integrable (fun u₀ : ℝ ↦
      (φ (x₀ + u₀) + φ (x₀ - u₀) - 2 * φ x₀) / |u₀| ^ (1 + 2 * s)) volume := by
    have hz : (x₀ - (lam - a)) / a ∈ Ioo (-1 : ℝ) 1 :=
      ⟨(lt_div_iff₀ ha).mpr (by linarith), (div_lt_iff₀ ha).mpr (by linarith)⟩
    have hsc := (integrable_comp_mul_left_iff
      (fun t : ℝ ↦ (oneDimTorsion s ((x₀ - (lam - a)) / a + t) +
        oneDimTorsion s ((x₀ - (lam - a)) / a - t) -
        2 * oneDimTorsion s ((x₀ - (lam - a)) / a)) / |t| ^ (1 + 2 * s))
      (inv_ne_zero ha.ne')).mpr (integrable_second_diff_oneDimTorsion hs₀ hs₁ hz)
    refine (hsc.const_mul (a ^ (-(1 + 2 * s)))).congr (.of_forall fun u₀ ↦ ?_)
    dsimp only [φ]
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha), Real.mul_rpow (inv_pos.mpr ha).le (abs_nonneg u₀),
      Real.inv_rpow ha.le, Real.rpow_neg ha.le,
      show (x₀ - (lam - a)) / a + a⁻¹ * u₀ = (x₀ + u₀ - (lam - a)) / a by field_simp [ha.ne']; ring,
      show (x₀ - (lam - a)) / a - a⁻¹ * u₀ = (x₀ - u₀ - (lam - a)) / a by field_simp [ha.ne']; ring]
    field_simp [(Real.rpow_pos_of_pos ha (1 + 2 * s)).ne']; ring
  have hT1_1d_val : ∫ u₀ : ℝ, (φ (x₀ + u₀) + φ (x₀ - u₀) - 2 * φ x₀) / |u₀| ^ (1 + 2 * s) =
      -(2 * a ^ (-2 * s) * (Real.pi / Real.sin (Real.pi * s))) := by
    have h1 := fracLaplacianPointwise_comp_sub_right s
      (fun z : ℝ ↦ oneDimTorsion s (a⁻¹ • z)) (lam - a) x₀
    have h2 := fracLaplacianPointwise_comp_inv_smul s ha (oneDimTorsion s) (x₀ - (lam - a))
    have hz : a⁻¹ • (x₀ - (lam - a)) ∈ Ioo (-1 : ℝ) 1 := by
      rw [smul_eq_mul, inv_mul_eq_div]
      exact ⟨(lt_div_iff₀ ha).mpr (by linarith), (div_lt_iff₀ ha).mpr (by linarith)⟩
    rw [fracLaplacianPointwise_oneDimTorsion hs₀ hs₁ hz] at h2
    rw [h2, fracLaplacianPointwise_def, Module.finrank_self, Nat.cast_one] at h1
    simp_rw [Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div] at h1
    have hc1_pos : 0 < MeasureTheory.fractionalKernelConst 1 (2 * s) :=
      MeasureTheory.fractionalKernelConst_pos 1 (by linarith) (by linarith)
    have hcongr : ∫ u₀ : ℝ, (φ (x₀ + u₀) + φ (x₀ - u₀) - 2 * φ x₀) / |u₀| ^ (1 + 2 * s) =
        ∫ u₀ : ℝ,
          (oneDimTorsion s ((x₀ + u₀ - (lam - a)) / a) +
            oneDimTorsion s ((x₀ - u₀ - (lam - a)) / a) -
            2 * oneDimTorsion s ((x₀ - (lam - a)) / a)) / |u₀| ^ (1 + 2 * s) :=
      integral_congr_ae (.of_forall fun u₀ ↦ by dsimp only [φ]; ring)
    rw [hcongr]
    have hmul : MeasureTheory.fractionalKernelConst 1 (2 * s) *
        (-(1 / 2 : ℝ) * ∫ u₀ : ℝ, (oneDimTorsion s ((x₀ + u₀ - (lam - a)) / a) +
          oneDimTorsion s ((x₀ - u₀ - (lam - a)) / a) -
          2 * oneDimTorsion s ((x₀ - (lam - a)) / a)) / |u₀| ^ (1 + 2 * s)) =
        MeasureTheory.fractionalKernelConst 1 (2 * s) *
          (a ^ (-2 * s) * (Real.pi / Real.sin (Real.pi * s))) := by linarith
    have := mul_left_cancel₀ hc1_pos.ne' hmul; linarith
  have hT1_slice : ∀ u₀ : ℝ, u₀ ≠ 0 →
      Integrable (fun u' : EuclideanSpace ℝ (Fin m) ↦ (u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2)) volume ∧
      ∫ u' : EuclideanSpace ℝ (Fin m), (u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2) =
        I_slice * |u₀| ^ (-(1 + 2 * s)) := fun u₀ hu₀ ↦ by
    have hu₀_abs : 0 < |u₀| := abs_pos.mpr hu₀
    have hpt : ∀ u' : EuclideanSpace ℝ (Fin m),
        (u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2) = |u₀| ^ (-α) * (1 + ‖|u₀|⁻¹ • u'‖ ^ 2) ^ (-α / 2) :=
      fun u' ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu₀_abs).le, mul_pow, inv_pow, sq_abs,
          show u₀ ^ 2 + ‖u'‖ ^ 2 = |u₀| ^ 2 * (1 + (u₀ ^ 2)⁻¹ * ‖u'‖ ^ 2) by
            rw [sq_abs]; field_simp [pow_ne_zero 2 hu₀],
          Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_two |u₀|,
          ← Real.rpow_mul hu₀_abs.le, show (2 : ℝ) * (-α / 2) = -α by ring]
    refine ⟨((hI_int.comp_smul (inv_ne_zero hu₀_abs.ne')).const_mul _).congr
      (.of_forall fun u' ↦ (hpt u').symm), ?_⟩
    simp_rw [hpt]
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume
        (fun w : EuclideanSpace ℝ (Fin m) ↦ (1 + ‖w‖ ^ 2) ^ (-α / 2)) |u₀|⁻¹
        (hR := (inv_pos.mpr hu₀_abs).le),
      finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, ← mul_assoc,
      ← Real.rpow_natCast |u₀| m, ← Real.rpow_add hu₀_abs, mul_comm]
    congr 2; dsimp only [α]; push_cast; ring
  have hT1_int : Integrable T1 (volume.prod volume) := by
    have hcont_num : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        (φ (x₀ + p.1) + φ (x₀ - p.1) - 2 * φ x₀) * ψ x' :=
      (((hcφ.comp (continuous_const.add continuous_fst)).add
        (hcφ.comp (continuous_const.sub continuous_fst))).sub continuous_const).mul
        continuous_const
    have hm : AEStronglyMeasurable T1 (volume.prod volume) :=
      (hcont_num.aestronglyMeasurable.mul
        ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
          (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (α / 2)).inv.aestronglyMeasurable)).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
    have hdom_u0 : Integrable (fun u₀ : ℝ ↦
        (I_slice * ψ x') * (|φ (x₀ + u₀) + φ (x₀ - u₀) - 2 * φ x₀| / |u₀| ^ (1 + 2 * s))) volume :=
      (hT1_1d_int.norm.const_mul (I_slice * ψ x')).congr (.of_forall fun u₀ ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u₀) _)])
    have hinner : ∀ᵐ u₀ : ℝ ∂volume,
        (∫⁻ u' : EuclideanSpace ℝ (Fin m), ‖T1 (u₀, u')‖ₑ) =
          ENNReal.ofReal ((I_slice * ψ x') *
            (|φ (x₀ + u₀) + φ (x₀ - u₀) - 2 * φ x₀| / |u₀| ^ (1 + 2 * s))) :=
      Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))) fun u₀ hu₀ ↦ by
        have hpull : ∀ u' : EuclideanSpace ℝ (Fin m), ‖T1 (u₀, u')‖ₑ =
            ENNReal.ofReal (|φ (x₀ + u₀) + φ (x₀ - u₀) - 2 * φ x₀| * ψ x') *
              ENNReal.ofReal ((u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2)) := fun u' ↦ by
          dsimp only [T1]
          rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_mul, abs_of_pos (hψ_pos x'),
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity), show -(α / 2) = -α / 2 by ring,
            ENNReal.ofReal_mul (by positivity)]
        rw [lintegral_congr hpull, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (hT1_slice u₀ hu₀).1
            (.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _),
          (hT1_slice u₀ hu₀).2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Real.rpow_neg (abs_nonneg u₀), div_eq_mul_inv]; ring
    rw [lintegral_congr_ae hinner,
      ← ofReal_integral_eq_lintegral_ofReal hdom_u0 (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hT1_val : ∫ p : ℝ × EuclideanSpace ℝ (Fin m), T1 p =
      -(2 * I_slice * ψ x' * a ^ (-2 * s) * (Real.pi / Real.sin (Real.pi * s))) := by
    rw [Measure.volume_eq_prod, integral_prod _ hT1_int]
    have heq : (fun u₀ : ℝ ↦ ∫ u' : EuclideanSpace ℝ (Fin m), T1 (u₀, u')) =ᵐ[volume]
        fun u₀ : ℝ ↦ (I_slice * ψ x') *
          ((φ (x₀ + u₀) + φ (x₀ - u₀) - 2 * φ x₀) / |u₀| ^ (1 + 2 * s)) :=
      Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))) fun u₀ hu₀ ↦ by
        simp_rw [show ∀ u' : EuclideanSpace ℝ (Fin m), T1 (u₀, u') =
            ((φ (x₀ + u₀) + φ (x₀ - u₀) - 2 * φ x₀) * ψ x') * (u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2) from
          fun _ ↦ by dsimp only [T1]; rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity),
            show -(α / 2) = -α / 2 by ring]]
        rw [integral_const_mul, (hT1_slice u₀ hu₀).2, Real.rpow_neg (abs_nonneg u₀), div_eq_mul_inv]
        ring
    rw [integral_congr_ae heq, integral_const_mul, hT1_1d_val]; ring
  have hT2_slice : ∀ u' : EuclideanSpace ℝ (Fin m), u' ≠ 0 →
      Integrable (fun u₀ : ℝ ↦ (u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2)) volume ∧
      ∫ u₀ : ℝ, (u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2) = J_1 * ‖u'‖ ^ (-((m : ℝ) + 2 * s)) :=
    fun u' hu' ↦ by
      have hu'_pos : 0 < ‖u'‖ := norm_pos_iff.mpr hu'
      have hpt : ∀ u₀ : ℝ, (u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2) =
          ‖u'‖ ^ (-α) * (1 + (‖u'‖⁻¹ * u₀) ^ 2) ^ (-α / 2) := fun u₀ ↦ by
        rw [show u₀ ^ 2 + ‖u'‖ ^ 2 = ‖u'‖ ^ 2 * (1 + (‖u'‖⁻¹ * u₀) ^ 2) by
              rw [mul_pow, inv_pow]; field_simp [pow_ne_zero 2 hu'_pos.ne']; ring,
          Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_two ‖u'‖,
          ← Real.rpow_mul hu'_pos.le, show (2 : ℝ) * (-α / 2) = -α by ring]
      refine ⟨(((integrable_comp_mul_left_iff (fun t : ℝ ↦ (1 + t ^ 2) ^ (-α / 2))
        (inv_ne_zero hu'_pos.ne')).mpr hJ_int).const_mul _).congr
        (.of_forall fun u₀ ↦ (hpt u₀).symm), ?_⟩
      simp_rw [hpt]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun t : ℝ ↦ (1 + t ^ 2) ^ (-α / 2))
          ‖u'‖⁻¹, inv_inv, abs_of_pos hu'_pos, smul_eq_mul, ← mul_assoc,
        show ‖u'‖ ^ (-α) * ‖u'‖ = ‖u'‖ ^ (-α) * ‖u'‖ ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hu'_pos, mul_comm]
      congr 2; dsimp only [α]; push_cast; ring
  have hψ_scaled := hK_bd (b • x')
  have hψ_eq : ∀ y : EuclideanSpace ℝ (Fin m), ψ y = (1 + ‖b • y‖ ^ 2) ^ (β / 2) := fun y ↦ by
    dsimp only [ψ]; rw [norm_smul, Real.norm_of_nonneg hb.le, mul_pow]
  have hψ_int : Integrable (fun u' : EuclideanSpace ℝ (Fin m) ↦
      |ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| / ‖u'‖ ^ ((m : ℝ) + 2 * s)) volume ∧
      ∫ u' : EuclideanSpace ℝ (Fin m),
        |ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| / ‖u'‖ ^ ((m : ℝ) + 2 * s) ≤
        K_m * b ^ (2 * s) * ψ x' := by
    have hpt : ∀ u' : EuclideanSpace ℝ (Fin m),
        |ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| / ‖u'‖ ^ ((m : ℝ) + 2 * s) =
        b ^ ((m : ℝ) + 2 * s) *
          (|(1 + ‖b • x' + b • u'‖ ^ 2) ^ (β / 2) + (1 + ‖b • x' - b • u'‖ ^ 2) ^ (β / 2) -
            2 * (1 + ‖b • x'‖ ^ 2) ^ (β / 2)| / ‖b • u'‖ ^ ((m : ℝ) + 2 * s)) := fun u' ↦ by
      rw [hψ_eq (x' + u'), hψ_eq (x' - u'), hψ_eq x', smul_add, smul_sub, norm_smul b u',
        Real.norm_of_nonneg hb.le, Real.mul_rpow hb.le (norm_nonneg u')]
      field_simp [(Real.rpow_pos_of_pos hb ((m : ℝ) + 2 * s)).ne']
    refine ⟨((hψ_scaled.1.comp_smul hb.ne').const_mul _).congr (.of_forall fun u' ↦ (hpt u').symm),
      ?_⟩
    simp_rw [hpt]
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume
        (fun u : EuclideanSpace ℝ (Fin m) ↦
          |(1 + ‖b • x' + u‖ ^ 2) ^ (β / 2) + (1 + ‖b • x' - u‖ ^ 2) ^ (β / 2) -
            2 * (1 + ‖b • x'‖ ^ 2) ^ (β / 2)| / ‖u‖ ^ ((m : ℝ) + 2 * s))
        b (hR := hb.le),
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      ← Real.rpow_natCast b m, ← Real.rpow_neg hb.le, ← Real.rpow_add hb,
      show (m : ℝ) + 2 * s + -(m : ℝ) = 2 * s by ring]
    exact (mul_le_mul_of_nonneg_left hψ_scaled.2 (by positivity)).trans_eq
      (by rw [← hψ_eq]; ring)
  have hT2_int : Integrable T2 (volume.prod volume) := by
    have hcont_num : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * (φ (x₀ + p.1) + φ (x₀ - p.1)) *
          (ψ (x' + p.2) + ψ (x' - p.2) - 2 * ψ x') :=
      (continuous_const.mul ((hcφ.comp (continuous_const.add continuous_fst)).add
        (hcφ.comp (continuous_const.sub continuous_fst)))).mul
        (((hcψ.comp (continuous_const.add continuous_snd)).add
          (hcψ.comp (continuous_const.sub continuous_snd))).sub continuous_const)
    have hm : AEStronglyMeasurable T2 (volume.prod volume) :=
      (hcont_num.aestronglyMeasurable.mul
        ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
          (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (α / 2)).inv.aestronglyMeasurable)).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
    have hinner : ∀ᵐ u' : EuclideanSpace ℝ (Fin m) ∂volume,
        (∫⁻ u₀ : ℝ, ‖T2 (u₀, u')‖ₑ) ≤
          ENNReal.ofReal ((2 * J_1) *
            (|ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| / ‖u'‖ ^ ((m : ℝ) + 2 * s))) :=
      Filter.Eventually.mono
        (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin m)))) fun u' hu' ↦ by
        have hpt_le : ∀ u₀ : ℝ, ‖T2 (u₀, u')‖ₑ ≤
            ENNReal.ofReal (2 * |ψ (x' + u') + ψ (x' - u') - 2 * ψ x'|) *
              ENNReal.ofReal ((u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2)) := fun u₀ ↦ by
          dsimp only [T2]
          rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_nonneg (add_nonneg (hφ_nn _) (hφ_nn _)),
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
            div_eq_mul_inv, ← Real.rpow_neg (by positivity), show -(α / 2) = -α / 2 by ring,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [hφ_le2 (x₀ + u₀), hφ_le2 (x₀ - u₀)])
              (abs_nonneg _)) (by positivity))
        calc (∫⁻ u₀ : ℝ, ‖T2 (u₀, u')‖ₑ)
            ≤ ∫⁻ u₀ : ℝ, ENNReal.ofReal (2 * |ψ (x' + u') + ψ (x' - u') - 2 * ψ x'|) *
                ENNReal.ofReal ((u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2)) := lintegral_mono hpt_le
          _ = ENNReal.ofReal (2 * |ψ (x' + u') + ψ (x' - u') - 2 * ψ x'|) *
                ENNReal.ofReal (J_1 * ‖u'‖ ^ (-((m : ℝ) + 2 * s))) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                ← ofReal_integral_eq_lintegral_ofReal (hT2_slice u' hu').1
                  (.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _), (hT2_slice u' hu').2]
          _ = ENNReal.ofReal ((2 * J_1) *
                (|ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| / ‖u'‖ ^ ((m : ℝ) + 2 * s))) := by
              rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (norm_nonneg u'),
                div_eq_mul_inv]; congr 1; ring
    calc (∫⁻ u' : EuclideanSpace ℝ (Fin m), ∫⁻ u₀ : ℝ, ‖T2 (u₀, u')‖ₑ)
        ≤ ∫⁻ u' : EuclideanSpace ℝ (Fin m), ENNReal.ofReal ((2 * J_1) *
            (|ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| / ‖u'‖ ^ ((m : ℝ) + 2 * s))) :=
          lintegral_mono_ae hinner
      _ = ENNReal.ofReal (∫ u' : EuclideanSpace ℝ (Fin m), (2 * J_1) *
            (|ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| / ‖u'‖ ^ ((m : ℝ) + 2 * s))) :=
          (ofReal_integral_eq_lintegral_ofReal (hψ_int.1.const_mul _)
            (.of_forall fun _ ↦ by positivity)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hT2_bound : |∫ p : ℝ × EuclideanSpace ℝ (Fin m), T2 p| ≤
      2 * J_1 * K_m * b ^ (2 * s) * ψ x' := by
    calc |∫ p : ℝ × EuclideanSpace ℝ (Fin m), T2 p|
        ≤ ∫ p : ℝ × EuclideanSpace ℝ (Fin m), |T2 p| := abs_integral_le_integral_abs
      _ = ∫ u' : EuclideanSpace ℝ (Fin m), ∫ u₀ : ℝ, |T2 (u₀, u')| := by
          rw [Measure.volume_eq_prod]; exact integral_prod_symm _ hT2_int.abs
      _ ≤ ∫ u' : EuclideanSpace ℝ (Fin m),
            (2 * J_1) * (|ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| / ‖u'‖ ^ ((m : ℝ) + 2 * s)) :=
          integral_mono_ae (hT2_int.abs.integral_prod_right) (hψ_int.1.const_mul _)
            (Filter.Eventually.mono
              (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin m))))
              fun u' hu' ↦ by
                calc ∫ u₀ : ℝ, |T2 (u₀, u')|
                    ≤ ∫ u₀ : ℝ, (2 * |ψ (x' + u') + ψ (x' - u') - 2 * ψ x'|) *
                        (u₀ ^ 2 + ‖u'‖ ^ 2) ^ (-α / 2) :=
                      integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
                        ((hT2_slice u' hu').1.const_mul _) (.of_forall fun u₀ ↦ by
                          dsimp only [T2]
                          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                            abs_of_nonneg (add_nonneg (hφ_nn _) (hφ_nn _)),
                            abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
                            div_eq_mul_inv, ← Real.rpow_neg (by positivity),
                            show -(α / 2) = -α / 2 by ring]
                          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                            (by linarith [hφ_le2 (x₀ + u₀), hφ_le2 (x₀ - u₀)]) (abs_nonneg _))
                            (by positivity))
                  _ = (2 * J_1) * (|ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| /
                        ‖u'‖ ^ ((m : ℝ) + 2 * s)) := by
                      rw [integral_const_mul, (hT2_slice u' hu').2, Real.rpow_neg (norm_nonneg u'),
                        div_eq_mul_inv]; ring)
      _ = (2 * J_1) * ∫ u' : EuclideanSpace ℝ (Fin m),
            |ψ (x' + u') + ψ (x' - u') - 2 * ψ x'| / ‖u'‖ ^ ((m : ℝ) + 2 * s) :=
          integral_const_mul _ _
      _ ≤ 2 * J_1 * K_m * b ^ (2 * s) * ψ x' :=
          (mul_le_mul_of_nonneg_left hψ_int.2 (by positivity)).trans_eq (by ring)
  let F : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
    (φ (x₀ + p.1) * ψ (x' + p.2) + φ (x₀ - p.1) * ψ (x' - p.2) - 2 * (φ x₀ * ψ x')) /
      (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (α / 2)
  let σ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m) := fun p ↦ (p.1, -p.2)
  have hσ_mp : MeasurePreserving σ (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hσ_me : MeasurableEmbedding σ :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg _)).measurableEmbedding
  have hF_int : Integrable F (volume.prod volume) := by
    have hstrip_open :
        IsOpen {y : EuclideanSpace ℝ (Fin (m + 1)) | lam - 2 * a < y 0 ∧ y 0 < lam} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0)).inter
        (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0) continuous_const)
    have hint_E := integrable_second_diff_of_isLocC11On hs₀ hs₁
      (IsLocC11On.of_contDiffOn_two hstrip_open
        ((contDiffOn_chenWuBarrier (b := b) ha).of_le (by simp)))
      (memWeightedLs_chenWuBarrier (b := b) hs₀ hβ₀.le hβs) ⟨hx1, hx2⟩
    exact ((hΦ_mp.integrable_comp_emb hΦ_me).mpr hint_E).congr (.of_forall fun p ↦ by
      dsimp only [Function.comp_apply, F]
      rw [finrank_euclideanSpace_fin, hx_eq, hΦ_add, hΦ_sub, hbar_split, hbar_split, hbar_split,
        ← hΦ_norm p, ← Real.rpow_two ‖Φ p‖, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℝ) * (α / 2) = α by ring])
  have hF_eval : ∫ p : ℝ × EuclideanSpace ℝ (Fin m), F p =
      (∫ p : ℝ × EuclideanSpace ℝ (Fin m), T1 p) + ∫ p : ℝ × EuclideanSpace ℝ (Fin m), T2 p := by
    rw [Measure.volume_eq_prod]
    have hsum : ∫ p : ℝ × EuclideanSpace ℝ (Fin m), (1 / 2 : ℝ) * (F p + (F ∘ σ) p)
          ∂(volume.prod volume) =
        ∫ p : ℝ × EuclideanSpace ℝ (Fin m), F p ∂(volume.prod volume) := by
      rw [integral_const_mul, integral_add hF_int ((hσ_mp.integrable_comp_emb hσ_me).mpr hF_int)]
      dsimp only [Function.comp_apply]
      rw [hσ_mp.integral_comp hσ_me F]; ring
    have hsplit : (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * (F p + (F ∘ σ) p)) =
        fun p ↦ T1 p + T2 p := by
      ext p; dsimp only [Function.comp_apply, F, σ, T1, T2]
      rw [norm_neg, show x' + -p.2 = x' - p.2 by abel, show x' - -p.2 = x' + p.2 by abel]
      ring
    rw [← hsum, hsplit, integral_add hT1_int hT2_int]
  have hFL_eq : fracLaplacianPointwise s (chenWuBarrier s β lam a b) x =
      -(c / 2) * ((∫ p : ℝ × EuclideanSpace ℝ (Fin m), T1 p) +
        ∫ p : ℝ × EuclideanSpace ℝ (Fin m), T2 p) := by
    rw [fracLaplacianPointwise_def, finrank_euclideanSpace_fin, ← hF_eval,
      Measure.volume_eq_prod, ← hΦ_mp.integral_comp hΦ_me]
    congr 1; exact integral_congr_ae (.of_forall fun p ↦ by
      dsimp only [F]
      rw [hx_eq, hΦ_add, hΦ_sub, hbar_split, hbar_split, hbar_split, ← hΦ_norm p,
        ← Real.rpow_two ‖Φ p‖, ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (α / 2) = α by ring])
  have hT2_upper : -(c / 2) * (∫ p : ℝ × EuclideanSpace ℝ (Fin m), T2 p) ≥
      -(c * J_1 * K_m * b ^ (2 * s) * ψ x') := by
    have h1 := (le_abs_self _).trans hT2_bound
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c / 2); linarith
  have hFL_lower : c * I_slice * (Real.pi / Real.sin (Real.pi * s)) * a ^ (-2 * s) * ψ x' -
      c * J_1 * K_m * b ^ (2 * s) * ψ x' ≤
      fracLaplacianPointwise s (chenWuBarrier s β lam a b) x := by
    rw [hFL_eq, mul_add, show -(c / 2) * (∫ p : ℝ × EuclideanSpace ℝ (Fin m), T1 p) =
      c * I_slice * (Real.pi / Real.sin (Real.pi * s)) * a ^ (-2 * s) * ψ x' by rw [hT1_val]; ring]
    linarith
  have hφ_ge1 : 1 ≤ φ x₀ := by
    dsimp only [φ]; linarith [oneDimTorsion_nonneg s ((x₀ - (lam - a)) / a)]
  rw [show chenWuBarrier s β lam a b x = φ x₀ * ψ x' by rw [hx_eq, hbar_split],
    le_div_iff₀ (mul_pos (zero_lt_one.trans_le hφ_ge1) (hψ_pos x'))]
  have hpart1 : (C₁ / a ^ (2 * s)) * (φ x₀ * ψ x') ≤
      c * I_slice * (Real.pi / Real.sin (Real.pi * s)) * a ^ (-2 * s) * ψ x' := by
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg ha.le]; dsimp only [C₁]
    have hpf : 0 ≤ c * I_slice * (Real.pi / Real.sin (Real.pi * s)) *
        (a ^ (2 * s))⁻¹ * ψ x' / 2 := by have := hψ_pos x'; positivity
    calc c * I_slice * (Real.pi / Real.sin (Real.pi * s)) / 2 / a ^ (2 * s) * (φ x₀ * ψ x')
        = (c * I_slice * (Real.pi / Real.sin (Real.pi * s)) *
            (a ^ (2 * s))⁻¹ * ψ x' / 2) * φ x₀ := by ring
      _ ≤ (c * I_slice * (Real.pi / Real.sin (Real.pi * s)) *
            (a ^ (2 * s))⁻¹ * ψ x' / 2) * 2 := mul_le_mul_of_nonneg_left (hφ_le2 x₀) hpf
      _ = c * I_slice * (Real.pi / Real.sin (Real.pi * s)) * (a ^ (2 * s))⁻¹ * ψ x' := by ring
  have hpart2 : c * J_1 * K_m * b ^ (2 * s) * ψ x' ≤ (C₀ * b ^ (2 * s)) * (φ x₀ * ψ x') := by
    dsimp only [C₀]
    have hnn : 0 ≤ c * J_1 * K_m * b ^ (2 * s) * ψ x' := by have := hψ_pos x'; positivity
    calc c * J_1 * K_m * b ^ (2 * s) * ψ x'
        = (c * J_1 * K_m * b ^ (2 * s) * ψ x') * 1 := (mul_one _).symm
      _ ≤ (c * J_1 * K_m * b ^ (2 * s) * ψ x') * φ x₀ := mul_le_mul_of_nonneg_left hφ_ge1 hnn
      _ = c * J_1 * K_m * b ^ (2 * s) * (φ x₀ * ψ x') := by ring
  rw [sub_mul]; linarith

end ChenWuBarrier

end MeasureTheory
