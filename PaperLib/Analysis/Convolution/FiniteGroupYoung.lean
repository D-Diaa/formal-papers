module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Analysis.Convolution.Young

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Young's Convolution Inequality on Finite Abelian Groups

This module develops discrete group convolution, reflection, finite $\ell^p$ norm inequalities,
and Young's convolution inequality on a finite additive abelian group $G$:

1. **Discrete group convolution and reflection** (`MeasureTheory.discreteGroupConv`,
   `MeasureTheory.reflectVec`): defines $(x \star y)(k) = \sum_{i \in G} x(i)\,y(k - i)$ and
   $\tilde{x}(i) = x(-i)$, and proves commutativity $x \star y = y \star x$ together with the
   trilinear adjoint inner product identities relating $x \star z$ and $\tilde{x} \star y$.
2. **Finite $\ell^p$ norm lemmas** (`PiLp.norm_toLp_reflectVec`, `PiLp.norm_toLp_le_of_le`,
   `PiLp.card_rpow_mul_norm_toLp_le_of_le`, `PiLp.norm_toLp_const_one`, `PiLp.norm_toLp_single`,
   `PiLp.abs_sum_mul_le_norm_toLp`): proves reflection isometry, counting-measure $\ell^p$
   monotonicity $\|x\|_{\ell^q} \le \|x\|_{\ell^p}$ for $1 \le p \le q$, normalized
   counting-measure monotonicity $|\iota|^{-1/p}\|x\|_{\ell^p} \le |\iota|^{-1/q}\|x\|_{\ell^q}$
   via H\"older's inequality, exact norms of constant and indicator vectors, and discrete
   H\"older's inequality.
3. **Young's convolution inequality on finite abelian groups**
   (`MeasureTheory.norm_toLp_discreteGroupConv_le`,
   `MeasureTheory.normalizedLpNorm_normalizedGroupConv_le`): bridges `MeasureTheory.Measure.count`
   on $G$ to `PiLp` norms and applies `MeasureTheory.eLpNorm_lconvolution_le` to establish
   $\|x \star y\|_{\ell^c} \le \|x\|_{\ell^a}\,\|y\|_{\ell^b}$ whenever $1 \le a, b, c \le \infty$
   satisfy $a^{-1} + b^{-1} = 1 + c^{-1}$, as well as the normalized counting-measure corollary.

## Main declarations

* `MeasureTheory.discreteGroupConv`, `MeasureTheory.reflectVec`,
  `MeasureTheory.discreteGroupConv_comm`, `MeasureTheory.sum_mul_discreteGroupConv`,
  `MeasureTheory.sum_mul_discreteGroupConv_reflectVec`: discrete group convolution, reflection,
  commutativity, and trilinear inner product identities.
* `PiLp.norm_toLp_reflectVec`, `PiLp.norm_toLp_le_of_le`,
  `PiLp.card_rpow_mul_norm_toLp_le_of_le`, `PiLp.norm_toLp_const_one`, `PiLp.norm_toLp_single`,
  `PiLp.abs_sum_mul_le_norm_toLp`: finite $\ell^p$ norm identities, H\"older's inequality, and
  counting / normalized counting monotonicity.
* `MeasureTheory.eLpNorm_count_eq_ofReal_norm_toLp`,
  `MeasureTheory.enorm_discreteGroupConv_le_lconvolution`,
  `MeasureTheory.eLpNorm_discreteGroupConv_count_le`,
  `MeasureTheory.norm_toLp_discreteGroupConv_le`: counting-measure bridge and Young's convolution
  inequality on finite abelian groups.
* `MeasureTheory.normalizedGroupConv`, `MeasureTheory.normalizedLpNorm`,
  `MeasureTheory.normalizedLpNorm_le_of_le`, `MeasureTheory.normalizedLpNorm_const_one`,
  `MeasureTheory.normalizedLpNorm_normalizedGroupConv_le`: normalized group convolution and
  uniform probability measure Young inequality.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

section DiscreteConv

/-- Discrete convolution `(x ⋆ y) k = ∑ i : G, x i * y (k - i)` on a finite additive group `G`. -/
def discreteGroupConv {G : Type*} [AddGroup G] [Fintype G] (x y : G → ℝ) (k : G) : ℝ :=
  ∑ i : G, x i * y (k - i)

lemma discreteGroupConv_def {G : Type*} [AddGroup G] [Fintype G] (x y : G → ℝ) :
    discreteGroupConv x y = fun k ↦ ∑ i : G, x i * y (k - i) :=
  rfl

@[simp]
lemma discreteGroupConv_apply {G : Type*} [AddGroup G] [Fintype G] (x y : G → ℝ) (k : G) :
    discreteGroupConv x y k = ∑ i : G, x i * y (k - i) :=
  rfl

/-- Reflection `(reflectVec x) i = x (-i)` of a vector indexed by a type with negation. -/
def reflectVec {G : Type*} [Neg G] (x : G → ℝ) (i : G) : ℝ :=
  x (-i)

lemma reflectVec_def {G : Type*} [Neg G] (x : G → ℝ) :
    reflectVec x = fun i ↦ x (-i) :=
  rfl

@[simp]
lemma reflectVec_apply {G : Type*} [Neg G] (x : G → ℝ) (i : G) :
    reflectVec x i = x (-i) :=
  rfl

@[simp]
lemma reflectVec_reflectVec {G : Type*} [InvolutiveNeg G] (x : G → ℝ) :
    reflectVec (reflectVec x) = x := by
  ext i
  simp

/-- Commutativity of discrete convolution on a finite additive abelian group. -/
theorem discreteGroupConv_comm {G : Type*} [AddCommGroup G] [Fintype G] (x y : G → ℝ) :
    discreteGroupConv x y = discreteGroupConv y x := by
  ext k
  simp only [discreteGroupConv_apply]
  refine Fintype.sum_equiv (Equiv.subLeft k) _ _ fun i ↦ ?_
  simp [mul_comm]

/-- Adjoint trilinear inner product identity for discrete group convolution. -/
theorem sum_mul_discreteGroupConv {G : Type*} [AddCommGroup G] [Fintype G] (x y z : G → ℝ) :
    ∑ j : G, y j * discreteGroupConv x z j = ∑ i : G, ∑ k : G, x i * y (i + k) * z k := by
  simp only [discreteGroupConv_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
  simp only [Equiv.subRight_apply]
  have hj : i + (j - i) = j := add_sub_cancel i j
  rw [hj]
  ring

/-- Adjoint trilinear inner product identity for convolution with a reflected kernel. -/
theorem sum_mul_discreteGroupConv_reflectVec {G : Type*} [AddCommGroup G] [Fintype G]
    (x y z : G → ℝ) :
    ∑ k : G, z k * discreteGroupConv (reflectVec x) y k =
      ∑ i : G, ∑ k : G, x i * y (i + k) * z k := by
  simp only [discreteGroupConv_apply, reflectVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun i ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Equiv.neg_apply]
  have hk : k - i = -i + k := sub_eq_neg_add k i
  rw [hk]
  ring

end DiscreteConv

end MeasureTheory

namespace PiLp

section FiniteLp

/-- Reflection on a finite additive group preserves the `PiLp` norm for all `p : ℝ≥0∞`. -/
theorem norm_toLp_reflectVec {G : Type*} [AddGroup G] [Fintype G] (p : ℝ≥0∞) (x : G → ℝ) :
    ‖(WithLp.toLp p (MeasureTheory.reflectVec x) : WithLp p (G → ℝ))‖ =
      ‖(WithLp.toLp p x : WithLp p (G → ℝ))‖ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [norm_eq_card, MeasureTheory.reflectVec_apply]
    congr 1
    refine Finset.card_bij (fun i _ ↦ -i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i₁ _ i₂ _ h
      exact neg_injective h
    · intro j hj
      refine ⟨-j, ?_, neg_neg j⟩
      simpa using hj
  rcases eq_or_ne p ∞ with rfl | hpt
  · simp only [norm_eq_ciSup, MeasureTheory.reflectVec_apply]
    exact (Equiv.neg G).iSup_congr fun _ ↦ rfl
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  simp only [norm_eq_sum hp_pos, MeasureTheory.reflectVec_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg G) _ _ fun _ ↦ rfl

/-- For `1 ≤ p`, the `PiLp` norm of the all-ones vector on a nonempty finite index set `ι` equals
`(Fintype.card ι : ℝ) ^ (p⁻¹.toReal)`. -/
theorem norm_toLp_const_one {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ‖(WithLp.toLp p (fun _ : ι ↦ (1 : ℝ)) : WithLp p (ι → ℝ))‖ =
      (Fintype.card ι : ℝ) ^ (p⁻¹.toReal) := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · simp [norm_eq_ciSup]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  simp [norm_eq_sum hp_pos, ENNReal.toReal_inv, one_div]

/-- For `1 ≤ p`, the `PiLp` norm of a standard basis vector `Pi.single i₀ 1` equals `1`. -/
theorem norm_toLp_single {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (i₀ : ι) :
    ‖(WithLp.toLp p (Pi.single i₀ (1 : ℝ)) : WithLp p (ι → ℝ))‖ = 1 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hsingle : (WithLp.toLp p (Pi.single i₀ (1 : ℝ)) : WithLp p (ι → ℝ)) =
      PiLp.single p i₀ (1 : ℝ) := by
    ext i
    simp [PiLp.single_apply, Pi.single_apply]
  rw [hsingle, PiLp.norm_single, Real.norm_eq_abs, abs_one]

/-- Discrete H\"older inequality on a finite index set `ι` for conjugate exponents `p, q : ℝ≥0∞`
satisfying `1 ≤ p`, `1 ≤ q`, and `p⁻¹ + q⁻¹ = 1`. -/
theorem abs_sum_mul_le_norm_toLp {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : p⁻¹ + q⁻¹ = 1) (x y : ι → ℝ) :
    |∑ i : ι, x i * y i| ≤
      ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖ * ‖(WithLp.toLp q y : WithLp q (ι → ℝ))‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hq1 : q = 1 := by
      have : q⁻¹ = 1 := by simpa using hpq
      exact ENNReal.inv_eq_one.mp this
    subst hq1
    have h1 : ‖(WithLp.toLp 1 y : WithLp 1 (ι → ℝ))‖ = ∑ i : ι, |y i| := by
      rw [norm_eq_sum (by simp)]
      simp
    rw [h1, norm_eq_ciSup, Finset.mul_sum]
    simp only [Real.norm_eq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (le_ciSup (Finite.bddAbove_range (fun j : ι ↦ |x j|)) i) (abs_nonneg _)
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hp1 : p = 1 := by
      have : p⁻¹ = 1 := by simpa using hpq
      exact ENNReal.inv_eq_one.mp this
    subst hp1
    have h1 : ‖(WithLp.toLp 1 x : WithLp 1 (ι → ℝ))‖ = ∑ i : ι, |x i| := by
      rw [norm_eq_sum (by simp)]
      simp
    rw [h1, norm_eq_ciSup, Finset.sum_mul]
    simp only [Real.norm_eq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Finite.bddAbove_range (fun j : ι ↦ |y j|)) i) (abs_nonneg _)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hp_ne_one : p ≠ 1 := by
    rintro rfl
    have hq_inv0 : q⁻¹ = 0 := by simpa using hpq
    exact hq_top (ENNReal.inv_eq_zero.mp hq_inv0)
  have hp_gt_one : 1 < p := lt_of_le_of_ne hp (Ne.symm hp_ne_one)
  have hconj : p.toReal.HolderConjugate q.toReal := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · simpa using ENNReal.toReal_strict_mono hp_top hp_gt_one
    · have h := congrArg ENNReal.toReal hpq
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
  rw [norm_eq_sum hp_pos, norm_eq_sum hq_pos]
  simp only [Real.norm_eq_abs]
  simpa [abs_abs] using
    Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ |x i|) (fun i ↦ |y i|) hconj

private lemma norm_toLp_le_top_of_one_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : ι → ℝ) :
    ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖ ≤ ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty ι := hι
    simp [norm_eq_ciSup, norm_nonneg]
  rw [norm_eq_ciSup]
  refine ciSup_le fun i ↦ ?_
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [norm_eq_ciSup]
    exact le_ciSup (Finite.bddAbove_range (fun j : ι ↦ ‖x j‖)) i
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [norm_eq_sum hp_pos]
  have hi_le : ‖x i‖ ^ p.toReal ≤ ∑ j : ι, ‖x j‖ ^ p.toReal :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
  calc ‖x i‖
      = (‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul (norm_nonneg _), one_div, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    _ ≤ (∑ j : ι, ‖x j‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hi_le (by positivity)

/-- Counting-measure monotonicity of finite `PiLp` norms: for `1 ≤ p ≤ q`,
`‖WithLp.toLp q x‖ ≤ ‖WithLp.toLp p x‖`. -/
theorem norm_toLp_le_of_le {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (x : ι → ℝ) :
    ‖(WithLp.toLp q x : WithLp q (ι → ℝ))‖ ≤ ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hp.trans hpq⟩
  rcases eq_or_ne q ∞ with rfl | hq_top
  · exact norm_toLp_le_top_of_one_le hp x
  have hp_top : p ≠ ∞ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq_top)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
  set A := ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖
  have hA_nonneg : 0 ≤ A := norm_nonneg (WithLp.toLp p x : WithLp p (ι → ℝ))
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hsum0 : ∑ i : ι, ‖x i‖ ^ p.toReal = 0 := by
      have h1 : A ^ p.toReal = 0 := by rw [← hA0, Real.zero_rpow hp_pos.ne']
      rw [← h1]
      dsimp [A]
      rw [norm_eq_sum hp_pos,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      rfl
    have hx0 : ∀ i : ι, x i = 0 := fun i ↦ by
      have hi0 : ‖x i‖ ^ p.toReal = 0 :=
        le_antisymm (hsum0 ▸ Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_univ i)) (Real.rpow_nonneg (norm_nonneg _) _)
      exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp hi0)
    have hxq0 : (WithLp.toLp q x : WithLp q (ι → ℝ)) = 0 := by
      ext i
      exact hx0 i
    rw [hxq0, norm_zero, ← hA0]
  have hApow : ∑ i : ι, ‖x i‖ ^ p.toReal = A ^ p.toReal := by
    dsimp [A]
    rw [norm_eq_sum hp_pos,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    rfl
  have hterm : ∀ i : ι, (‖x i‖ / A) ^ q.toReal ≤ (‖x i‖ / A) ^ p.toReal := fun i ↦ by
    rcases eq_or_ne (x i) 0 with hxi | hxi
    · simp [hxi, hp_pos.ne', hq_pos.ne']
    have hpos_i : 0 < ‖x i‖ / A := div_pos (norm_pos_iff.mpr hxi) hA_pos
    have hle1 : ‖x i‖ / A ≤ 1 := by
      rw [div_le_one hA_pos]
      have hi : ‖x i‖ ≤ ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖ := by
        rw [norm_eq_ciSup]
        exact le_ciSup (Finite.bddAbove_range (fun j : ι ↦ ‖x j‖)) i
      exact hi.trans (norm_toLp_le_top_of_one_le hp x)
    exact Real.rpow_le_rpow_of_exponent_ge hpos_i hle1 hpq_real
  have hsum_le : ∑ i : ι, ‖x i‖ ^ q.toReal ≤ A ^ q.toReal := by
    have h1 : ∑ i : ι, (‖x i‖ / A) ^ q.toReal ≤ 1 := by
      calc ∑ i : ι, (‖x i‖ / A) ^ q.toReal
          ≤ ∑ i : ι, (‖x i‖ / A) ^ p.toReal := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : ι, ‖x i‖ ^ p.toReal) / A ^ p.toReal := by
          simp_rw [Real.div_rpow (norm_nonneg _) hA_pos.le, Finset.sum_div]
        _ = 1 := by rw [hApow, div_self (Real.rpow_pos_of_pos hA_pos _).ne']
    have h2 : (∑ i : ι, ‖x i‖ ^ q.toReal) / A ^ q.toReal ≤ 1 := by
      simpa only [Real.div_rpow (norm_nonneg _) hA_pos.le, Finset.sum_div] using h1
    exact (div_le_one (Real.rpow_pos_of_pos hA_pos _)).mp h2
  rw [norm_eq_sum hq_pos]
  calc (∑ i : ι, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal)
      ≤ (A ^ q.toReal) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hsum_le (by positivity)
    _ = A := by
        rw [← Real.rpow_mul hA_pos.le, one_div, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]

/-- Normalized counting-measure monotonicity of finite `PiLp` norms, proved via H\"older's
inequality: for `1 ≤ p ≤ q` on a nonempty finite index set `ι`,
`(Fintype.card ι : ℝ) ^ (-p⁻¹.toReal) * ‖WithLp.toLp p x‖ ≤
(Fintype.card ι : ℝ) ^ (-q⁻¹.toReal) * ‖WithLp.toLp q x‖`. -/
theorem card_rpow_mul_norm_toLp_le_of_le {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (x : ι → ℝ) :
    (Fintype.card ι : ℝ) ^ (-p⁻¹.toReal) * ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖ ≤
      (Fintype.card ι : ℝ) ^ (-q⁻¹.toReal) * ‖(WithLp.toLp q x : WithLp q (ι → ℝ))‖ := by
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · exact le_rfl
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hp_top : p ≠ ∞ := hpq_lt.ne
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, neg_zero, Real.rpow_zero, one_mul]
    have hpt : ∀ i : ι, ‖x i‖ ^ p.toReal ≤ ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖ ^ p.toReal :=
      fun i ↦ by
        have hi : ‖x i‖ ≤ ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖ := by
          rw [norm_eq_ciSup]
          exact le_ciSup (Finite.bddAbove_range (fun j : ι ↦ ‖x j‖)) i
        exact Real.rpow_le_rpow (norm_nonneg _) hi hp_pos.le
    have hp_le : ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖ ≤
        (Fintype.card ι : ℝ) ^ (p⁻¹.toReal) * ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖ := by
      rw [norm_eq_sum hp_pos]
      calc (∑ i : ι, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (∑ _ : ι, ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.sum_le_sum fun i _ ↦ hpt i) (by positivity)
        _ = ((Fintype.card ι : ℝ) * ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖ ^ p.toReal) ^
              (1 / p.toReal) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Fintype.card ι : ℝ) ^ (p⁻¹.toReal) * ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖ := by
            rw [Real.mul_rpow hN_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul (norm_nonneg _), one_div, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
              ENNReal.toReal_inv]
    calc (Fintype.card ι : ℝ) ^ (-p⁻¹.toReal) * ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖
        ≤ (Fintype.card ι : ℝ) ^ (-p⁻¹.toReal) *
            ((Fintype.card ι : ℝ) ^ (p⁻¹.toReal) * ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖) :=
          mul_le_mul_of_nonneg_left hp_le (Real.rpow_nonneg hN_pos.le _)
      _ = ‖(WithLp.toLp ∞ x : WithLp ∞ (ι → ℝ))‖ := by
          rw [← mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hp_top : p ≠ ∞ := (hpq_lt.trans (lt_top_iff_ne_top.mpr hq_top)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (hp.trans hpq)).ne' hq_top
  have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).mpr hpq_lt
  set r₀ : ℝ := q.toReal / p.toReal
  have hr₀ : 1 < r₀ := (one_lt_div hp_pos).mpr hpq_real
  set s₀ : ℝ := r₀ / (r₀ - 1)
  have hrs_conj : r₀.HolderConjugate s₀ := .conjExponent hr₀
  have hs₀_ge_one : 1 ≤ s₀ := by
    dsimp [s₀]
    rw [le_div_iff₀ (by linarith)]
    linarith
  set r : ℝ≥0∞ := ENNReal.ofReal r₀
  set s : ℝ≥0∞ := ENNReal.ofReal s₀
  have hr1 : 1 ≤ r := ENNReal.one_le_ofReal.mpr hr₀.le
  have hs1 : 1 ≤ s := ENNReal.one_le_ofReal.mpr hs₀_ge_one
  have hr_toReal : r.toReal = r₀ := ENNReal.toReal_ofReal hrs_conj.nonneg
  have hs_toReal : s.toReal = s₀ := ENNReal.toReal_ofReal hrs_conj.symm.nonneg
  have hrs_inv : r⁻¹ + s⁻¹ = 1 := by
    rw [← ENNReal.ofReal_inv_of_pos hrs_conj.pos, ← ENNReal.ofReal_inv_of_pos hrs_conj.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hrs_conj.nonneg) (inv_nonneg.mpr hrs_conj.symm.nonneg),
      hrs_conj.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have hholder := abs_sum_mul_le_norm_toLp hr1 hs1 hrs_inv
    (fun i : ι ↦ |x i| ^ p.toReal) (fun _ : ι ↦ (1 : ℝ))
  have hsum_nonneg : 0 ≤ ∑ i : ι, |x i| ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hnorm_r : ‖(WithLp.toLp r (fun i : ι ↦ |x i| ^ p.toReal) : WithLp r (ι → ℝ))‖ =
      (∑ i : ι, |x i| ^ q.toReal) ^ (p.toReal / q.toReal) := by
    rw [norm_eq_sum (hr_toReal ▸ hrs_conj.pos), hr_toReal]
    have hexp : ∀ i : ι, ‖|x i| ^ p.toReal‖ ^ r₀ = |x i| ^ q.toReal := fun i ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), show p.toReal * r₀ = q.toReal by
          dsimp [r₀]; exact mul_div_cancel₀ _ hp_pos.ne']
    simp_rw [hexp, one_div, show r₀⁻¹ = p.toReal / q.toReal by dsimp [r₀]; exact inv_div _ _]
  rw [abs_of_nonneg (by simpa using hsum_nonneg), hnorm_r, norm_toLp_const_one hs1] at hholder
  simp only [mul_one, ENNReal.toReal_inv, hs_toReal] at hholder
  have hs₀_inv : s₀⁻¹ = 1 - p.toReal / q.toReal := by
    have h1 := hrs_conj.inv_add_inv_eq_one
    have h2 : r₀⁻¹ = p.toReal / q.toReal := inv_div _ _
    linarith
  rw [hs₀_inv] at hholder
  have hp_norm_le : ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖ ≤
      ‖(WithLp.toLp q x : WithLp q (ι → ℝ))‖ *
        (Fintype.card ι : ℝ) ^ (p.toReal⁻¹ - q.toReal⁻¹) := by
    rw [norm_eq_sum hp_pos, norm_eq_sum hq_pos]
    simp only [Real.norm_eq_abs]
    calc (∑ i : ι, |x i| ^ p.toReal) ^ (1 / p.toReal)
        ≤ ((∑ i : ι, |x i| ^ q.toReal) ^ (p.toReal / q.toReal) *
            (Fintype.card ι : ℝ) ^ (1 - p.toReal / q.toReal)) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow hsum_nonneg hholder (by positivity)
      _ = (∑ i : ι, |x i| ^ q.toReal) ^ (1 / q.toReal) *
            (Fintype.card ι : ℝ) ^ (p.toReal⁻¹ - q.toReal⁻¹) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (abs_nonneg _) _) _) (Real.rpow_nonneg hN_pos.le _),
            ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul hN_pos.le]
          congr 2
          · field_simp
          · field_simp
  simp only [ENNReal.toReal_inv]
  calc (Fintype.card ι : ℝ) ^ (-p.toReal⁻¹) * ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖
      ≤ (Fintype.card ι : ℝ) ^ (-p.toReal⁻¹) *
          (‖(WithLp.toLp q x : WithLp q (ι → ℝ))‖ *
            (Fintype.card ι : ℝ) ^ (p.toReal⁻¹ - q.toReal⁻¹)) :=
        mul_le_mul_of_nonneg_left hp_norm_le (Real.rpow_nonneg hN_pos.le _)
    _ = ((Fintype.card ι : ℝ) ^ (-p.toReal⁻¹) *
          (Fintype.card ι : ℝ) ^ (p.toReal⁻¹ - q.toReal⁻¹)) *
          ‖(WithLp.toLp q x : WithLp q (ι → ℝ))‖ := by
        ring
    _ = (Fintype.card ι : ℝ) ^ (-q.toReal⁻¹) * ‖(WithLp.toLp q x : WithLp q (ι → ℝ))‖ := by
        rw [← Real.rpow_add hN_pos]
        ring_nf

end FiniteLp

end PiLp

namespace MeasureTheory

section CountingBridge

/-- On a finite discrete measurable space, the `eLpNorm` with respect to counting measure equals
`ENNReal.ofReal` of the `PiLp` norm for every `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_count_eq_ofReal_norm_toLp {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (x : ι → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm x p Measure.count = ENNReal.ofReal ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖ := by
  have hx_meas : AEStronglyMeasurable x Measure.count :=
    Measurable.of_discrete.aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hx_meas, PiLp.norm_eq_ciSup]
    refine le_antisymm ?_ ?_
    · refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun i ↦ ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_ciSup (Finite.bddAbove_range (fun j : ι ↦ ‖x j‖)) i)
    · rcases isEmpty_or_nonempty ι with hι | hι
      · simp
      obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun j : ι ↦ ‖x j‖)
      rw [← hi₀, ofReal_norm, ← eLpNorm_exponent_top hx_meas]
      exact eNorm_le_eLpNorm_count x i₀ ENNReal.top_ne_zero
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hx_meas,
    lintegral_count, tsum_fintype, PiLp.norm_eq_sum hp_pos]
  calc (∑ i : ι, ‖x i‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      = (∑ i : ι, ENNReal.ofReal (‖x i‖ ^ p.toReal)) ^ (1 / p.toReal) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    _ = (ENNReal.ofReal (∑ i : ι, ‖x i‖ ^ p.toReal)) ^ (1 / p.toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    _ = ENNReal.ofReal ((∑ i : ι, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]

/-- Pointwise domination of `‖discreteGroupConv x y k‖ₑ` by the counting-measure Lebesgue
convolution of `‖x ·‖ₑ` and `‖y ·‖ₑ`. -/
theorem enorm_discreteGroupConv_le_lconvolution {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (x y : G → ℝ) (k : G) :
    ‖discreteGroupConv x y k‖ₑ ≤
      ((fun i : G ↦ ‖x i‖ₑ) ⋆ₗ[Measure.count] (fun i : G ↦ ‖y i‖ₑ)) k := by
  rw [lconvolution_def, lintegral_count, tsum_fintype, discreteGroupConv_apply]
  calc ‖∑ i : G, x i * y (k - i)‖ₑ
      ≤ ∑ i : G, ‖x i * y (k - i)‖ₑ := eNorm_sum_le _ _
    _ = ∑ i : G, ‖x i‖ₑ * ‖y (-i + k)‖ₑ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [eNorm_mul, neg_add_eq_sub]

private lemma map_add_left_count_eq_self {G : Type*} [AddGroup G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (g : G) :
    Measure.map (g + ·) (Measure.count : Measure G) = Measure.count := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete hs]
  have hpre : (g + ·) ⁻¹' s = (Equiv.addLeft g).symm '' s :=
    ((Equiv.addLeft g).preimage_eq_iff_eq_image s ((Equiv.addLeft g).symm '' s)).mpr
      (by ext z; simp)
  rw [hpre, Measure.count_injective_image (Equiv.addLeft g).symm.injective s]

private lemma map_neg_count_eq_self {G : Type*} [InvolutiveNeg G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] :
    Measure.map (Neg.neg : G → G) (Measure.count : Measure G) = Measure.count := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete hs]
  have hpre : (Neg.neg : G → G) ⁻¹' s = (Equiv.neg G).symm '' s :=
    ((Equiv.neg G).preimage_eq_iff_eq_image s ((Equiv.neg G).symm '' s)).mpr (by ext z; simp)
  rw [hpre, Measure.count_injective_image (Equiv.neg G).symm.injective s]

/-- Young's convolution inequality for counting measure on a finite discrete measurable additive
abelian group `G`. -/
theorem eLpNorm_discreteGroupConv_count_le {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {a b c : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (habc : a⁻¹ + b⁻¹ = 1 + c⁻¹) (x y : G → ℝ) :
    eLpNorm (discreteGroupConv x y) c Measure.count ≤
      eLpNorm x a Measure.count * eLpNorm y b Measure.count := by
  have : (Measure.count : Measure G).IsAddLeftInvariant :=
    ⟨map_add_left_count_eq_self⟩
  have : (Measure.count : Measure G).IsNegInvariant :=
    ⟨map_neg_count_eq_self⟩
  have hfx : AEMeasurable (fun i : G ↦ ‖x i‖ₑ) Measure.count :=
    Measurable.of_discrete.aemeasurable
  have hfy : AEMeasurable (fun i : G ↦ ‖y i‖ₑ) Measure.count :=
    Measurable.of_discrete.aemeasurable
  calc eLpNorm (discreteGroupConv x y) c Measure.count
      ≤ eLpNorm ((fun i : G ↦ ‖x i‖ₑ) ⋆ₗ[Measure.count] (fun i : G ↦ ‖y i‖ₑ)) c
          Measure.count :=
        eLpNorm_mono_eNorm (Measurable.of_discrete.aestronglyMeasurable)
          (enorm_discreteGroupConv_le_lconvolution x y)
    _ ≤ eLpNorm (fun i : G ↦ ‖x i‖ₑ) a Measure.count *
          eLpNorm (fun i : G ↦ ‖y i‖ₑ) b Measure.count :=
        eLpNorm_lconvolution_le ha hb habc hfx hfy
    _ = eLpNorm x a Measure.count * eLpNorm y b Measure.count := by
        rw [eLpNorm_eNorm x (Measurable.of_discrete.aestronglyMeasurable),
          eLpNorm_eNorm y (Measurable.of_discrete.aestronglyMeasurable)]

/-- **Young's convolution inequality on a finite additive abelian group**: for `1 ≤ a, b, c ≤ ∞`
satisfying `a⁻¹ + b⁻¹ = 1 + c⁻¹`,
`‖WithLp.toLp c (discreteGroupConv x y)‖ ≤ ‖WithLp.toLp a x‖ * ‖WithLp.toLp b y‖`. -/
theorem norm_toLp_discreteGroupConv_le {G : Type*} [AddCommGroup G] [Fintype G]
    {a b c : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (habc : a⁻¹ + b⁻¹ = 1 + c⁻¹)
    (x y : G → ℝ) :
    ‖(WithLp.toLp c (discreteGroupConv x y) : WithLp c (G → ℝ))‖ ≤
      ‖(WithLp.toLp a x : WithLp a (G → ℝ))‖ * ‖(WithLp.toLp b y : WithLp b (G → ℝ))‖ := by
  have : Fact (1 ≤ a) := ⟨ha⟩
  have : Fact (1 ≤ b) := ⟨hb⟩
  let mG : MeasurableSpace G := ⊤
  have hdisc : @DiscreteMeasurableSpace G mG := ⟨fun _ ↦ trivial⟩
  have hmain := @eLpNorm_discreteGroupConv_count_le G _ _ mG hdisc a b c ha hb habc x y
  rw [@eLpNorm_count_eq_ofReal_norm_toLp G _ mG hdisc (discreteGroupConv x y) c hc,
    @eLpNorm_count_eq_ofReal_norm_toLp G _ mG hdisc x a ha,
    @eLpNorm_count_eq_ofReal_norm_toLp G _ mG hdisc y b hb,
    ← ENNReal.ofReal_mul (norm_nonneg (WithLp.toLp a x : WithLp a (G → ℝ)))] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (norm_nonneg (WithLp.toLp a x : WithLp a (G → ℝ)))
      (norm_nonneg (WithLp.toLp b y : WithLp b (G → ℝ))))).mp hmain

end CountingBridge

section Normalized

/-- Normalized discrete convolution `(x ⋆_norm y) k = (Fintype.card G : ℝ)⁻¹ * (x ⋆ y) k` on a
finite additive group `G`. -/
noncomputable def normalizedGroupConv {G : Type*} [AddGroup G] [Fintype G]
    (x y : G → ℝ) (k : G) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * discreteGroupConv x y k

lemma normalizedGroupConv_def {G : Type*} [AddGroup G] [Fintype G] (x y : G → ℝ) :
    normalizedGroupConv x y = fun k ↦ (Fintype.card G : ℝ)⁻¹ * discreteGroupConv x y k :=
  rfl

@[simp]
lemma normalizedGroupConv_apply {G : Type*} [AddGroup G] [Fintype G] (x y : G → ℝ) (k : G) :
    normalizedGroupConv x y k = (Fintype.card G : ℝ)⁻¹ * discreteGroupConv x y k :=
  rfl

/-- Normalized counting-measure `L^p` norm
`(Fintype.card ι : ℝ) ^ (-p⁻¹.toReal) * ‖WithLp.toLp p x‖` on a finite index set `ι`. -/
noncomputable def normalizedLpNorm {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (x : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) ^ (-p⁻¹.toReal) * ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖

lemma normalizedLpNorm_def {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (x : ι → ℝ) :
    normalizedLpNorm p x =
      (Fintype.card ι : ℝ) ^ (-p⁻¹.toReal) * ‖(WithLp.toLp p x : WithLp p (ι → ℝ))‖ :=
  rfl

lemma normalizedLpNorm_nonneg {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ι → ℝ) :
    0 ≤ normalizedLpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (norm_nonneg (WithLp.toLp p x : WithLp p (ι → ℝ)))

/-- Monotonicity of `normalizedLpNorm` in the exponent `1 ≤ p ≤ q` on a nonempty finite set. -/
theorem normalizedLpNorm_le_of_le {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (x : ι → ℝ) :
    normalizedLpNorm p x ≤ normalizedLpNorm q x :=
  PiLp.card_rpow_mul_norm_toLp_le_of_le hp hpq x

/-- For `1 ≤ p`, on a nonempty finite index set `ι`, `normalizedLpNorm p (fun _ ↦ 1) = 1`. -/
theorem normalizedLpNorm_const_one {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    normalizedLpNorm p (fun _ : ι ↦ (1 : ℝ)) = 1 := by
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [normalizedLpNorm_def, PiLp.norm_toLp_const_one hp, ← Real.rpow_add hN_pos, neg_add_cancel,
    Real.rpow_zero]

private lemma neg_toReal_inv_eq_of_inv_add_inv_eq {a b c : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (habc : a⁻¹ + b⁻¹ = 1 + c⁻¹) :
    -c⁻¹.toReal = 1 - a⁻¹.toReal - b⁻¹.toReal := by
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have hb0 : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  have hc0 : c ≠ 0 := by
    rintro rfl
    have ha1 : a⁻¹ ≤ 1 := ENNReal.inv_le_one.2 ha
    have hb1 : b⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hb
    have hsum : a⁻¹ + b⁻¹ ≤ 2 := by simpa [one_add_one_eq_two] using add_le_add ha1 hb1
    simp [habc] at hsum
  have h := congrArg ENNReal.toReal habc
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr ha0) (ENNReal.inv_ne_top.mpr hb0),
    ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr hc0), ENNReal.toReal_one] at h
  linarith

/-- **Normalized Young's convolution inequality on a nonempty finite additive abelian group**:
for `1 ≤ a, b, c ≤ ∞` with `a⁻¹ + b⁻¹ = 1 + c⁻¹`,
`normalizedLpNorm c (normalizedGroupConv x y) ≤ normalizedLpNorm a x * normalizedLpNorm b y`. -/
theorem normalizedLpNorm_normalizedGroupConv_le {G : Type*} [AddCommGroup G] [Fintype G]
    [Nonempty G] {a b c : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (habc : a⁻¹ + b⁻¹ = 1 + c⁻¹) (x y : G → ℝ) :
    normalizedLpNorm c (normalizedGroupConv x y) ≤
      normalizedLpNorm a x * normalizedLpNorm b y := by
  have : Fact (1 ≤ c) := ⟨hc⟩
  have hN_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsmul : (WithLp.toLp c (normalizedGroupConv x y) : WithLp c (G → ℝ)) =
      (Fintype.card G : ℝ)⁻¹ •
        (WithLp.toLp c (discreteGroupConv x y) : WithLp c (G → ℝ)) := by
    ext k
    simp [normalizedGroupConv_apply]
  rw [normalizedLpNorm_def, normalizedLpNorm_def, normalizedLpNorm_def, hsmul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  have hyoung := norm_toLp_discreteGroupConv_le ha hb hc habc x y
  calc (Fintype.card G : ℝ) ^ (-c⁻¹.toReal) *
          ((Fintype.card G : ℝ)⁻¹ *
            ‖(WithLp.toLp c (discreteGroupConv x y) : WithLp c (G → ℝ))‖)
      ≤ (Fintype.card G : ℝ) ^ (-c⁻¹.toReal) *
          ((Fintype.card G : ℝ)⁻¹ *
            (‖(WithLp.toLp a x : WithLp a (G → ℝ))‖ *
              ‖(WithLp.toLp b y : WithLp b (G → ℝ))‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hyoung (inv_nonneg.mpr hN_pos.le))
          (Real.rpow_nonneg hN_pos.le _)
    _ = ((Fintype.card G : ℝ) ^ (-c⁻¹.toReal) * (Fintype.card G : ℝ) ^ (-1 : ℝ)) *
          (‖(WithLp.toLp a x : WithLp a (G → ℝ))‖ *
            ‖(WithLp.toLp b y : WithLp b (G → ℝ))‖) := by
        rw [Real.rpow_neg_one]
        ring
    _ = ((Fintype.card G : ℝ) ^ (-a⁻¹.toReal) *
            ‖(WithLp.toLp a x : WithLp a (G → ℝ))‖) *
          ((Fintype.card G : ℝ) ^ (-b⁻¹.toReal) *
            ‖(WithLp.toLp b y : WithLp b (G → ℝ))‖) := by
        have hexp : -c⁻¹.toReal + (-1 : ℝ) = -a⁻¹.toReal + -b⁻¹.toReal := by
          have := neg_toReal_inv_eq_of_inv_add_inv_eq ha hb habc
          linarith
        rw [← Real.rpow_add hN_pos, hexp, Real.rpow_add hN_pos]
        ring

end Normalized

end MeasureTheory
