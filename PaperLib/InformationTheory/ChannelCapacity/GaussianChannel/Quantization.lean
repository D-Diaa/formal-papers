module

public import PaperLib.InformationTheory.ChannelCapacity.GaussianChannel.Defs

import Mathlib.MeasureTheory.Function.Floor

/-!
# Bounded-Domain Uniform Quantization and Radial Euclidean-Ball Projection

This module develops bounded-domain scalar and vector uniform quantizers on $[-B, B]$ with $N$
reconstruction levels together with radial Euclidean-ball projection on $\mathbb{R}^n$:

1. **Scalar uniform quantization**: `PaperLib.InformationTheory.uniformQuantizeIndex` clamps real
   inputs to $[-B, B]$ and maps them to bin indices in `Fin N`;
   `PaperLib.InformationTheory.uniformQuantizeValue` assigns midpoint levels
   $-B + \frac{(2i + 1)B}{N}$; and `PaperLib.InformationTheory.uniformQuantize` composes encoder
   and decoder. We prove Borel measurability, output bounds $|Q(x)| \le B$, monotonicity and
   injectivity of reconstruction levels, clamping invariance, and the uniform distortion bound
   $|x - Q(x)| \le B / N$ on $[-B, B]$.
2. **Vector uniform quantization**: `PaperLib.InformationTheory.uniformQuantizeVecIndex`,
   `PaperLib.InformationTheory.uniformQuantizeVecValue`, and
   `PaperLib.InformationTheory.uniformQuantizeVec` apply the scalar quantizer coordinatewise on
   `Fin n → ℝ`, satisfying Borel measurability, block-power bounds, and the Euclidean squared-error
   bound $\sum_{t=0}^{n-1} (x_t - Q_n(x)_t)^2 \le n (B / N)^2$ on $[-B, B]^n$.
3. **Radial Euclidean-ball projection**: `PaperLib.InformationTheory.radialBallProject` projects
   vectors in `Fin n → ℝ` onto the closed Euclidean ball of radius $R$, preserving vectors with
   $\|y\|_2 \le R$ and radially rescaling exterior vectors to $(R / \|y\|_2) y$. We prove Borel
   measurability, continuity for $R \ge 0$, norm bounds, `SatisfiesBlockPower` enforcement for
   radius $\sqrt{n P}$, idempotence, nonexpansiveness, and the Pythagorean projection contraction
   inequality.

## Main declarations

* `PaperLib.InformationTheory.uniformQuantizeIndex`,
  `PaperLib.InformationTheory.uniformQuantizeValue`,
  `PaperLib.InformationTheory.uniformQuantize`
* `PaperLib.InformationTheory.uniformQuantizeVecIndex`,
  `PaperLib.InformationTheory.uniformQuantizeVecValue`,
  `PaperLib.InformationTheory.uniformQuantizeVec`
* `PaperLib.InformationTheory.radialBallProject`,
  `PaperLib.InformationTheory.PowerBlockCode.ofRadialBallProject`
* `PaperLib.InformationTheory.measurable_uniformQuantizeIndex`,
  `PaperLib.InformationTheory.measurable_uniformQuantize`,
  `PaperLib.InformationTheory.measurable_uniformQuantizeVecIndex`,
  `PaperLib.InformationTheory.measurable_uniformQuantizeVec`,
  `PaperLib.InformationTheory.measurable_radialBallProject`
* `PaperLib.InformationTheory.abs_uniformQuantizeValue_le`,
  `PaperLib.InformationTheory.abs_sub_uniformQuantize_le`,
  `PaperLib.InformationTheory.sum_sq_sub_uniformQuantizeVec_le`
* `PaperLib.InformationTheory.sum_sq_radialBallProject_le`,
  `PaperLib.InformationTheory.satisfiesBlockPower_radialBallProject`,
  `PaperLib.InformationTheory.sum_sq_sub_radialBallProject_le`
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory Real Set

namespace PaperLib.InformationTheory

/-! ### Scalar uniform quantization on [-B, B] -/

section ScalarUniformQuantization

/-- $N$-level uniform quantizer index encoder on $[-B, B]$ (`[NeZero N]`), clamping `x : ℝ` to
$[-B, B]$ and mapping $u = \frac{\max(-B, \min(B, x)) + B}{2B}$ to
$\min(N - 1, \lfloor u N \rfloor) \in \mathrm{Fin}\, N$. -/
def uniformQuantizeIndex (B : ℝ) (N : ℕ) [NeZero N] (x : ℝ) : Fin N :=
  let u := (max (-B) (min B x) + B) / (2 * B)
  ⟨min (N - 1) ⌊u * (N : ℝ)⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos N) zero_lt_one)⟩

/-- Definitional unfolding of `uniformQuantizeIndex`. -/
theorem uniformQuantizeIndex_def (B : ℝ) (N : ℕ) [NeZero N] (x : ℝ) :
    uniformQuantizeIndex B N x =
      ⟨min (N - 1) ⌊((max (-B) (min B x) + B) / (2 * B)) * (N : ℝ)⌋₊,
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos N) zero_lt_one)⟩ := by
  rfl

/-- Natural-number value of `uniformQuantizeIndex B N x`. -/
theorem uniformQuantizeIndex_val (B : ℝ) (N : ℕ) [NeZero N] (x : ℝ) :
    (uniformQuantizeIndex B N x : ℕ) =
      min (N - 1) ⌊((max (-B) (min B x) + B) / (2 * B)) * (N : ℝ)⌋₊ := by
  rfl

/-- Midpoint reconstruction level $-B + \frac{(2i + 1)B}{N}$ of bin `i : Fin N` for an
$N$-level uniform quantizer on $[-B, B]$. -/
def uniformQuantizeValue (B : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  -B + ((2 * (i : ℝ) + 1) * B) / (N : ℝ)

/-- Definitional unfolding of `uniformQuantizeValue`. -/
theorem uniformQuantizeValue_def (B : ℝ) (N : ℕ) (i : Fin N) :
    uniformQuantizeValue B N i = -B + ((2 * (i : ℝ) + 1) * B) / (N : ℝ) := by
  rfl

/-- Composite $N$-level scalar uniform quantizer on $[-B, B]$. -/
def uniformQuantize (B : ℝ) (N : ℕ) [NeZero N] (x : ℝ) : ℝ :=
  uniformQuantizeValue B N (uniformQuantizeIndex B N x)

/-- Definitional unfolding of `uniformQuantize`. -/
theorem uniformQuantize_def (B : ℝ) (N : ℕ) [NeZero N] (x : ℝ) :
    uniformQuantize B N x = uniformQuantizeValue B N (uniformQuantizeIndex B N x) := by
  rfl

/-- Borel measurability of the scalar uniform quantizer index encoder `uniformQuantizeIndex B N`.
-/
theorem measurable_uniformQuantizeIndex (B : ℝ) (N : ℕ) [NeZero N] :
    Measurable (uniformQuantizeIndex B N) := by
  have hinner : Continuous fun x : ℝ ↦ ((max (-B) (min B x) + B) / (2 * B)) * (N : ℝ) := by
    fun_prop
  exact (measurable_of_countable fun m : ℕ ↦
    (⟨min (N - 1) m,
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos N) zero_lt_one)⟩ :
      Fin N)).comp (Nat.measurable_floor.comp hinner.measurable)

/-- Borel measurability of the composite scalar uniform quantizer `uniformQuantize B N`. -/
theorem measurable_uniformQuantize (B : ℝ) (N : ℕ) [NeZero N] :
    Measurable (uniformQuantize B N) :=
  (measurable_of_countable (uniformQuantizeValue B N)).comp
    (measurable_uniformQuantizeIndex B N)

/-- Every reconstruction level `uniformQuantizeValue B N i` lies in `[-B, B]` when `0 ≤ B`. -/
theorem abs_uniformQuantizeValue_le {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N] (i : Fin N) :
    |uniformQuantizeValue B N i| ≤ B := by
  rw [uniformQuantizeValue_def, abs_le]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hi_le : 2 * (i : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
    linarith
  have h0 : 0 ≤ ((2 * (i : ℝ) + 1) * B) / (N : ℝ) := by positivity
  have h1 : ((2 * (i : ℝ) + 1) * B) / (N : ℝ) ≤ 2 * B :=
    (div_le_iff₀ hN_pos).mpr ((mul_le_mul_of_nonneg_right hi_le hB).trans_eq (by ring))
  constructor <;> linarith

/-- Every output `uniformQuantize B N x` lies in `[-B, B]` when `0 ≤ B`. -/
theorem abs_uniformQuantize_le {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N] (x : ℝ) :
    |uniformQuantize B N x| ≤ B :=
  abs_uniformQuantizeValue_le hB N (uniformQuantizeIndex B N x)

/-- Strict monotonicity of reconstruction levels `uniformQuantizeValue B N` for `0 < B`. -/
theorem uniformQuantizeValue_strictMono {B : ℝ} (hB : 0 < B) (N : ℕ) :
    StrictMono (uniformQuantizeValue B N) := by
  intro i j hij
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rw [uniformQuantizeValue_def, uniformQuantizeValue_def]
  have hnum : (2 * (i : ℝ) + 1) * B < (2 * (j : ℝ) + 1) * B :=
    mul_lt_mul_of_pos_right (by linarith) hB
  linarith [div_lt_div_of_pos_right hnum hN_pos]

/-- Injectivity of reconstruction levels `uniformQuantizeValue B N` for `0 < B`. -/
theorem uniformQuantizeValue_injective {B : ℝ} (hB : 0 < B) (N : ℕ) :
    Function.Injective (uniformQuantizeValue B N) :=
  (uniformQuantizeValue_strictMono hB N).injective

/-- Inputs `x ≤ -B` map to index `0` whenever `0 ≤ B`. -/
theorem uniformQuantizeIndex_of_le_neg {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N] {x : ℝ}
    (hx : x ≤ -B) : uniformQuantizeIndex B N x = 0 := by
  ext
  rw [uniformQuantizeIndex_val, Fin.val_zero]
  have hmin : min B x = x := min_eq_right (hx.trans (by linarith))
  have hmax : max (-B) (min B x) = -B := max_eq_left (by rwa [hmin])
  simp [hmax]

/-- Inputs `B ≤ x` map to the top index `N - 1` whenever `0 < B`. -/
theorem uniformQuantizeIndex_of_le {B : ℝ} (hB : 0 < B) (N : ℕ) [NeZero N] {x : ℝ}
    (hx : B ≤ x) :
    uniformQuantizeIndex B N x = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by
  ext
  rw [uniformQuantizeIndex_val]
  have hmax : max (-B) (min B x) = B := by rw [min_eq_left hx]; exact max_eq_right (by linarith)
  have hu : (max (-B) (min B x) + B) / (2 * B) = 1 := by
    rw [hmax]; field_simp [(by positivity : 2 * B ≠ 0)]; ring
  rw [hu, one_mul, Nat.floor_natCast]
  exact min_eq_left (Nat.sub_le N 1)

private lemma clamp_idempotent {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    max (-B) (min B (max (-B) (min B x))) = max (-B) (min B x) := by
  have hle : -B ≤ B := by linarith
  rcases le_total x (-B) with hx1 | hx1
  · have hm1 : min B x = x := min_eq_right (hx1.trans hle)
    have hM1 : max (-B) (min B x) = -B := max_eq_left (by rwa [hm1])
    rw [hM1, min_eq_right hle, max_self]
  · have hM1 : max (-B) (min B x) = min B x := max_eq_right (le_min hle hx1)
    rw [hM1, ← min_assoc, min_self]
    exact hM1

/-- Clamping `x` to `[-B, B]` leaves `uniformQuantizeIndex B N` unchanged for `0 ≤ B`. -/
theorem uniformQuantizeIndex_clamp {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N] (x : ℝ) :
    uniformQuantizeIndex B N (max (-B) (min B x)) = uniformQuantizeIndex B N x := by
  ext; rw [uniformQuantizeIndex_val, uniformQuantizeIndex_val, clamp_idempotent hB x]

/-- Clamping `x` to `[-B, B]` leaves `uniformQuantize B N` unchanged for `0 ≤ B`. -/
theorem uniformQuantize_clamp {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N] (x : ℝ) :
    uniformQuantize B N (max (-B) (min B x)) = uniformQuantize B N x := by
  rw [uniformQuantize_def, uniformQuantize_def, uniformQuantizeIndex_clamp hB N x]

private lemma nat_cast_uniformQuantizeIndex_le {B : ℝ} (hB : 0 < B) (N : ℕ) [NeZero N]
    {x : ℝ} (hx : |x| ≤ B) :
    ((uniformQuantizeIndex B N x : ℕ) : ℝ) ≤ ((x + B) / (2 * B)) * (N : ℝ) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have hclamp : max (-B) (min B x) = x := by rw [min_eq_right hhi, max_eq_right hlo]
  rw [uniformQuantizeIndex_val, hclamp]
  have ht_nn : 0 ≤ ((x + B) / (2 * B)) * (N : ℝ) :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg N)
  exact le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.floor_le ht_nn)

private lemma le_nat_cast_uniformQuantizeIndex_add_one {B : ℝ} (hB : 0 < B) (N : ℕ) [NeZero N]
    {x : ℝ} (hx : |x| ≤ B) :
    ((x + B) / (2 * B)) * (N : ℝ) ≤ ((uniformQuantizeIndex B N x : ℕ) : ℝ) + 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  have hclamp : max (-B) (min B x) = x := by rw [min_eq_right hhi, max_eq_right hlo]
  rw [uniformQuantizeIndex_val, hclamp]
  set t : ℝ := ((x + B) / (2 * B)) * (N : ℝ)
  rcases le_total ⌊t⌋₊ (N - 1) with hle | hge
  · rw [min_eq_right hle]; exact (Nat.lt_floor_add_one t).le
  · rw [min_eq_left hge, Nat.cast_sub (NeZero.pos N), Nat.cast_one, sub_add_cancel]
    have hu_le : (x + B) / (2 * B) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hu_le (Nat.cast_nonneg N)).trans_eq (one_mul _)

/-- Uniform quantization error bound on `[-B, B]`: if `0 ≤ B` and `|x| ≤ B`, then
`|x - uniformQuantize B N x| ≤ B / N`. -/
theorem abs_sub_uniformQuantize_le {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N] {x : ℝ}
    (hx : |x| ≤ B) : |x - uniformQuantize B N x| ≤ B / (N : ℝ) := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · obtain rfl : x = 0 := abs_nonpos_iff.mp hx
    simp [uniformQuantize_def, uniformQuantizeValue_def]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have h2B_pos : 0 < 2 * B := by positivity
    set k : ℕ := (uniformQuantizeIndex B N x : ℕ)
    have hlo1 := (le_div_iff₀ h2B_pos).mp
      ((div_le_iff₀ hN_pos).mpr (nat_cast_uniformQuantizeIndex_le hB_pos N hx))
    have hhi1 := (div_le_iff₀ h2B_pos).mp
      ((le_div_iff₀ hN_pos).mpr (le_nat_cast_uniformQuantizeIndex_add_one hB_pos N hx))
    have hlo2 : (2 * (k : ℝ) * B) / (N : ℝ) ≤ x + B := by
      linarith [show (k : ℝ) / (N : ℝ) * (2 * B) = (2 * (k : ℝ) * B) / (N : ℝ) by ring]
    have hhi2 : x + B ≤ (2 * ((k : ℝ) + 1) * B) / (N : ℝ) := by
      linarith [show ((k : ℝ) + 1) / (N : ℝ) * (2 * B) =
        (2 * ((k : ℝ) + 1) * B) / (N : ℝ) by ring]
    rw [abs_le, show uniformQuantize B N x = -B + ((2 * (k : ℝ) + 1) * B) / (N : ℝ) from rfl]
    constructor <;> linarith
      [show ((2 * (k : ℝ) + 1) * B) / (N : ℝ) =
        (2 * (k : ℝ) * B) / (N : ℝ) + B / (N : ℝ) by ring,
       show (2 * ((k : ℝ) + 1) * B) / (N : ℝ) - ((2 * (k : ℝ) + 1) * B) / (N : ℝ) =
        B / (N : ℝ) by ring]

/-- Clamped quantization error bound for arbitrary `x : ℝ`: if `0 ≤ B`, then
`|max (-B) (min B x) - uniformQuantize B N x| ≤ B / N`. -/
theorem abs_clamp_sub_uniformQuantize_le {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N] (x : ℝ) :
    |max (-B) (min B x) - uniformQuantize B N x| ≤ B / (N : ℝ) := by
  have hle : -B ≤ B := by linarith
  have habs : |max (-B) (min B x)| ≤ B := abs_le.mpr ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  rw [← uniformQuantize_clamp hB N x]
  exact abs_sub_uniformQuantize_le hB N habs

end ScalarUniformQuantization

/-! ### Vector uniform quantization on [-B, B]^n -/

section VectorUniformQuantization

/-- Coordinatewise $N$-level uniform quantizer index encoder on `Fin n → ℝ`. -/
def uniformQuantizeVecIndex {n : ℕ} (B : ℝ) (N : ℕ) [NeZero N] (x : Fin n → ℝ) :
    Fin n → Fin N :=
  fun t ↦ uniformQuantizeIndex B N (x t)

/-- Definitional unfolding of `uniformQuantizeVecIndex`. -/
theorem uniformQuantizeVecIndex_def {n : ℕ} (B : ℝ) (N : ℕ) [NeZero N] (x : Fin n → ℝ) :
    uniformQuantizeVecIndex B N x = fun t ↦ uniformQuantizeIndex B N (x t) := by
  rfl

/-- Coordinate evaluation of `uniformQuantizeVecIndex`. -/
@[simp, grind =]
theorem uniformQuantizeVecIndex_apply {n : ℕ} (B : ℝ) (N : ℕ) [NeZero N]
    (x : Fin n → ℝ) (t : Fin n) :
    uniformQuantizeVecIndex B N x t = uniformQuantizeIndex B N (x t) := by
  rfl

/-- Coordinatewise reconstruction decoder for vector uniform quantization on `Fin n → Fin N`. -/
def uniformQuantizeVecValue {n : ℕ} (B : ℝ) (N : ℕ) (c : Fin n → Fin N) : Fin n → ℝ :=
  fun t ↦ uniformQuantizeValue B N (c t)

/-- Definitional unfolding of `uniformQuantizeVecValue`. -/
theorem uniformQuantizeVecValue_def {n : ℕ} (B : ℝ) (N : ℕ) (c : Fin n → Fin N) :
    uniformQuantizeVecValue B N c = fun t ↦ uniformQuantizeValue B N (c t) := by
  rfl

/-- Coordinate evaluation of `uniformQuantizeVecValue`. -/
@[simp, grind =]
theorem uniformQuantizeVecValue_apply {n : ℕ} (B : ℝ) (N : ℕ) (c : Fin n → Fin N) (t : Fin n) :
    uniformQuantizeVecValue B N c t = uniformQuantizeValue B N (c t) := by
  rfl

/-- Composite coordinatewise $N$-level uniform quantizer on `Fin n → ℝ`. -/
def uniformQuantizeVec {n : ℕ} (B : ℝ) (N : ℕ) [NeZero N] (x : Fin n → ℝ) : Fin n → ℝ :=
  uniformQuantizeVecValue B N (uniformQuantizeVecIndex B N x)

/-- Definitional unfolding of `uniformQuantizeVec`. -/
theorem uniformQuantizeVec_def {n : ℕ} (B : ℝ) (N : ℕ) [NeZero N] (x : Fin n → ℝ) :
    uniformQuantizeVec B N x = uniformQuantizeVecValue B N (uniformQuantizeVecIndex B N x) := by
  rfl

/-- Coordinate evaluation of `uniformQuantizeVec`. -/
@[simp, grind =]
theorem uniformQuantizeVec_apply {n : ℕ} (B : ℝ) (N : ℕ) [NeZero N] (x : Fin n → ℝ) (t : Fin n) :
    uniformQuantizeVec B N x t = uniformQuantize B N (x t) := by
  rfl

/-- Borel measurability of the vector uniform quantizer index encoder
`uniformQuantizeVecIndex B N`. -/
theorem measurable_uniformQuantizeVecIndex {n : ℕ} (B : ℝ) (N : ℕ) [NeZero N] :
    Measurable (uniformQuantizeVecIndex (n := n) B N) :=
  Measurable.of_eval fun t ↦ (measurable_uniformQuantizeIndex B N).comp (measurable_pi_apply t)

/-- Borel measurability of the composite vector uniform quantizer `uniformQuantizeVec B N`. -/
theorem measurable_uniformQuantizeVec {n : ℕ} (B : ℝ) (N : ℕ) [NeZero N] :
    Measurable (uniformQuantizeVec (n := n) B N) :=
  Measurable.of_eval fun t ↦ (measurable_uniformQuantize B N).comp (measurable_pi_apply t)

/-- Coordinatewise bound `|uniformQuantizeVec B N x t| ≤ B` when `0 ≤ B`. -/
theorem abs_uniformQuantizeVec_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N]
    (x : Fin n → ℝ) (t : Fin n) : |uniformQuantizeVec B N x t| ≤ B :=
  abs_uniformQuantize_le hB N (x t)

/-- Every quantized vector `uniformQuantizeVec B N x` satisfies `SatisfiesBlockPower n (B ^ 2)`
whenever `0 ≤ B`. -/
theorem satisfiesBlockPower_uniformQuantizeVec {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N]
    (x : Fin n → ℝ) : SatisfiesBlockPower n (B ^ 2) (uniformQuantizeVec B N x) := by
  rw [satisfiesBlockPower_def]
  refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [← sq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (uniformQuantizeVec B N x t)])
    (abs_uniformQuantizeVec_le hB N x t)

/-- Euclidean squared-error bound for vector uniform quantization on $[-B, B]^n$:
if `0 ≤ B` and `∀ t, |x t| ≤ B`, then
`∑ t, (x t - uniformQuantizeVec B N x t) ^ 2 ≤ n * (B / N) ^ 2`. -/
theorem sum_sq_sub_uniformQuantizeVec_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (N : ℕ) [NeZero N]
    {x : Fin n → ℝ} (hx : ∀ t, |x t| ≤ B) :
    (∑ t : Fin n, (x t - uniformQuantizeVec B N x t) ^ 2) ≤ (n : ℝ) * (B / (N : ℝ)) ^ 2 := by
  have hBN : 0 ≤ B / (N : ℝ) := div_nonneg hB (Nat.cast_nonneg N)
  refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [← sq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (x t - uniformQuantizeVec B N x t)])
    (abs_sub_uniformQuantize_le hB N (hx t))

end VectorUniformQuantization

/-! ### Radial Euclidean-ball projection and block-power enforcement -/

section RadialBallProjection

/-- Radial projection onto the closed Euclidean ball of radius `R` in `Fin n → ℝ`:
maps `y` to `y` if `‖y‖₂ ≤ R` and to `(R / ‖y‖₂) * y` otherwise. -/
def radialBallProject {n : ℕ} (R : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  let s := Real.sqrt (∑ t : Fin n, (y t) ^ 2)
  if s ≤ R then y else fun t ↦ (R / s) * y t

/-- Definitional unfolding of `radialBallProject`. -/
theorem radialBallProject_def {n : ℕ} (R : ℝ) (y : Fin n → ℝ) :
    radialBallProject R y =
      let s := Real.sqrt (∑ t : Fin n, (y t) ^ 2)
      if s ≤ R then y else fun t ↦ (R / s) * y t := by
  rfl

/-- Evaluation of `radialBallProject R y` when `Real.sqrt (∑ t, (y t) ^ 2) ≤ R`. -/
theorem radialBallProject_of_sqrt_sum_sq_le {n : ℕ} {R : ℝ} {y : Fin n → ℝ}
    (hy : Real.sqrt (∑ t : Fin n, (y t) ^ 2) ≤ R) : radialBallProject R y = y := by
  dsimp only [radialBallProject]; split_ifs; rfl

/-- Evaluation of `radialBallProject R y` when `R < Real.sqrt (∑ t, (y t) ^ 2)`. -/
theorem radialBallProject_of_lt_sqrt_sum_sq {n : ℕ} {R : ℝ} {y : Fin n → ℝ}
    (hy : R < Real.sqrt (∑ t : Fin n, (y t) ^ 2)) :
    radialBallProject R y = fun t ↦ (R / Real.sqrt (∑ t : Fin n, (y t) ^ 2)) * y t := by
  dsimp only [radialBallProject]
  split_ifs with h
  · exact absurd h (not_le.mpr hy)
  · rfl

/-- Evaluation of `radialBallProject R y` when `0 ≤ R` and `∑ t, (y t) ^ 2 ≤ R ^ 2`. -/
theorem radialBallProject_of_sum_sq_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {y : Fin n → ℝ}
    (hy : (∑ t : Fin n, (y t) ^ 2) ≤ R ^ 2) : radialBallProject R y = y :=
  radialBallProject_of_sqrt_sum_sq_le ((Real.sqrt_le_sqrt hy).trans_eq (Real.sqrt_sq hR))

private lemma eq_zero_of_sum_sq_le_zero {n : ℕ} {z : Fin n → ℝ}
    (hz : (∑ t : Fin n, (z t) ^ 2) ≤ 0) (t : Fin n) : z t = 0 := by
  have hsum0 : (∑ i : Fin n, (z i) ^ 2) = 0 :=
    le_antisymm hz (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (z i)).mp hsum0 t (Finset.mem_univ t))

/-- Radial projection onto the ball of radius `0` collapses every vector to `0`. -/
@[simp]
theorem radialBallProject_zero_radius {n : ℕ} (y : Fin n → ℝ) :
    radialBallProject 0 y = 0 := by
  by_cases hy : Real.sqrt (∑ t : Fin n, (y t) ^ 2) ≤ 0
  · rw [radialBallProject_of_sqrt_sum_sq_le hy]
    have hsq : (Real.sqrt (∑ t : Fin n, (y t) ^ 2)) ^ 2 ≤ 0 := by
      have hnn := Real.sqrt_nonneg (∑ t : Fin n, (y t) ^ 2); nlinarith
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    ext t; exact eq_zero_of_sum_sq_le_zero hsq t
  · rw [radialBallProject_of_lt_sqrt_sum_sq (lt_of_not_ge hy)]; ext t; simp

/-- Radial projection fixes the origin `0` whenever `0 ≤ R`. -/
@[simp]
theorem radialBallProject_zero_vec {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    radialBallProject (n := n) R 0 = 0 :=
  radialBallProject_of_sum_sq_le hR (by simp [sq_nonneg R])

/-- Borel measurability of `radialBallProject R` for every radius `R : ℝ`. -/
theorem measurable_radialBallProject {n : ℕ} (R : ℝ) :
    Measurable (radialBallProject (n := n) R) := by
  let s : (Fin n → ℝ) → ℝ := fun y ↦ Real.sqrt (∑ t : Fin n, (y t) ^ 2)
  have hs_meas : Measurable s := (by fun_prop : Continuous s).measurable
  have hscaled : Measurable fun y : Fin n → ℝ ↦ fun t : Fin n ↦ (R / s y) * y t :=
    Measurable.of_eval fun t ↦ (measurable_const.div hs_meas).mul (measurable_pi_apply t)
  exact Measurable.ite (measurableSet_le hs_meas measurable_const) measurable_id hscaled

/-- Continuity of `radialBallProject R` whenever `0 ≤ R`. -/
theorem continuous_radialBallProject {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Continuous (radialBallProject (n := n) R) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [show radialBallProject (n := n) 0 = fun _ ↦ 0 from funext radialBallProject_zero_radius]
    exact continuous_const
  · let s : (Fin n → ℝ) → ℝ := fun y ↦ Real.sqrt (∑ t : Fin n, (y t) ^ 2)
    have hs_cont : Continuous s := by fun_prop
    let F₁ : Set (Fin n → ℝ) := {y | s y ≤ R}
    let F₂ : Set (Fin n → ℝ) := {y | R ≤ s y}
    have hcont₁ : ContinuousOn (radialBallProject (n := n) R) F₁ :=
      continuousOn_id.congr fun y hy ↦ radialBallProject_of_sqrt_sum_sq_le hy
    have hscaled_cont :
        ContinuousOn (fun y : Fin n → ℝ ↦ fun t : Fin n ↦ (R / s y) * y t) F₂ :=
      continuousOn_pi.mpr fun t ↦
        (continuousOn_const.div hs_cont.continuousOn fun y hy ↦
          (lt_of_lt_of_le hR_pos hy).ne').mul (continuous_apply t).continuousOn
    have hcont₂ : ContinuousOn (radialBallProject (n := n) R) F₂ := by
      refine hscaled_cont.congr fun y hy ↦ ?_
      rcases eq_or_lt_of_le (show R ≤ s y from hy) with hEq | hLt
      · rw [radialBallProject_of_sqrt_sum_sq_le hEq.symm.le]
        ext t; simp [show R / s y = 1 by rw [← hEq, div_self hR_pos.ne']]
      · exact radialBallProject_of_lt_sqrt_sum_sq hLt
    rw [← continuousOn_univ, ← show F₁ ∪ F₂ = Set.univ from
      Set.eq_univ_of_forall fun y ↦ le_total (s y) R]
    exact hcont₁.union_of_isClosed hcont₂ (isClosed_le hs_cont continuous_const)
      (isClosed_le continuous_const hs_cont)

/-- Euclidean norm-squared bound `∑ t, (radialBallProject R y t) ^ 2 ≤ R ^ 2` for `0 ≤ R`. -/
theorem sum_sq_radialBallProject_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (y : Fin n → ℝ) :
    (∑ t : Fin n, (radialBallProject R y t) ^ 2) ≤ R ^ 2 := by
  set S : ℝ := ∑ t : Fin n, (y t) ^ 2
  set s : ℝ := Real.sqrt S
  have hs_sq : s ^ 2 = S := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  by_cases hs : s ≤ R
  · rw [radialBallProject_of_sqrt_sum_sq_le hs]
    change S ≤ R ^ 2; rw [← hs_sq]; exact sq_le_sq' (by linarith [Real.sqrt_nonneg S]) hs
  · have hs_gt : R < s := lt_of_not_ge hs
    have hs_ne : s ≠ 0 := (lt_of_le_of_lt hR hs_gt).ne'
    rw [radialBallProject_of_lt_sqrt_sum_sq hs_gt]
    refine le_of_eq (calc
      (∑ t : Fin n, ((R / s) * y t) ^ 2) = (R / s) ^ 2 * S := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (R / s) ^ 2 * s ^ 2 := by rw [hs_sq]
      _ = R ^ 2 := by field_simp [hs_ne])

/-- Idempotence of `radialBallProject R` for `0 ≤ R`. -/
theorem radialBallProject_idempotent {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (y : Fin n → ℝ) :
    radialBallProject R (radialBallProject R y) = radialBallProject R y :=
  radialBallProject_of_sum_sq_le hR (sum_sq_radialBallProject_le hR y)

/-- Projecting any vector `y : Fin n → ℝ` onto the Euclidean ball of radius `Real.sqrt (n * P)`
enforces `SatisfiesBlockPower n P` for every `0 ≤ P`. -/
theorem satisfiesBlockPower_radialBallProject {n : ℕ} {P : ℝ} (hP : 0 ≤ P) (y : Fin n → ℝ) :
    SatisfiesBlockPower n P (radialBallProject (Real.sqrt (n * P)) y) := by
  rw [satisfiesBlockPower_def]
  exact (sum_sq_radialBallProject_le (Real.sqrt_nonneg _) y).trans_eq
    (Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP))

private lemma sum_mul_le_mul_sqrt_sum_sq {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {z y : Fin n → ℝ} (hz : (∑ t : Fin n, (z t) ^ 2) ≤ R ^ 2) :
    (∑ t : Fin n, z t * y t) ≤ R * Real.sqrt (∑ t : Fin n, (y t) ^ 2) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp [eq_zero_of_sum_sq_le_zero (by simpa using hz)]
  · set s : ℝ := Real.sqrt (∑ t : Fin n, (y t) ^ 2)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = ∑ t : Fin n, (y t) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hy0 : ∀ t : Fin n, y t = 0 :=
        eq_zero_of_sum_sq_le_zero (by rw [← hs_sq, ← hs0]; norm_num)
      rw [Finset.sum_eq_zero fun t _ ↦ by rw [hy0 t, mul_zero]]
      exact mul_nonneg hR_pos.le hs_nn
    · have hcs : 0 ≤ ∑ t : Fin n, (s * z t - R * y t) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : (∑ t : Fin n, (s * z t - R * y t) ^ 2) =
          s ^ 2 * (∑ t : Fin n, (z t) ^ 2) - 2 * s * R * (∑ t : Fin n, z t * y t) +
            R ^ 2 * (∑ t : Fin n, (y t) ^ 2) := by
        simp_rw [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) rfl
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      have hsz : s ^ 2 * (∑ t : Fin n, (z t) ^ 2) ≤ s ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hz (sq_nonneg s)
      have hprod : 2 * s * R * (∑ t : Fin n, z t * y t) ≤ 2 * s * R * (R * s) := by
        have h1 : 2 * s * R * (∑ t : Fin n, z t * y t) ≤
            s ^ 2 * (∑ t : Fin n, (z t) ^ 2) + R ^ 2 * (∑ t : Fin n, (y t) ^ 2) := by linarith
        have h2 : s ^ 2 * (∑ t : Fin n, (z t) ^ 2) + R ^ 2 * (∑ t : Fin n, (y t) ^ 2) ≤
            s ^ 2 * R ^ 2 + R ^ 2 * s ^ 2 := by rw [← hs_sq]; exact add_le_add hsz le_rfl
        linarith
      exact le_of_mul_le_mul_left hprod (by positivity)

private lemma sum_sub_mul_radialBallProject_sub_nonneg {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {z y : Fin n → ℝ} (hz : (∑ t : Fin n, (z t) ^ 2) ≤ R ^ 2) :
    0 ≤ ∑ t : Fin n, (z t - radialBallProject R y t) * (radialBallProject R y t - y t) := by
  set s : ℝ := Real.sqrt (∑ t : Fin n, (y t) ^ 2)
  by_cases hs : s ≤ R
  · rw [radialBallProject_of_sqrt_sum_sq_le hs]
    simp only [sub_self, mul_zero, Finset.sum_const_zero, le_refl]
  · have hs_gt : R < s := lt_of_not_ge hs
    have hs_pos : 0 < s := lt_of_le_of_lt hR hs_gt
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hsum_y : (∑ t : Fin n, (y t) ^ 2) = s ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
    have hinner : (∑ t : Fin n, z t * y t) ≤ R * s := sum_mul_le_mul_sqrt_sum_sq hR hz
    rw [show radialBallProject R y = fun t ↦ (R / s) * y t from
      radialBallProject_of_lt_sqrt_sum_sq hs_gt]
    have hterm : ∀ t : Fin n,
        (z t - (R / s) * y t) * ((R / s) * y t - y t) =
          ((s - R) / s) * ((R / s) * (y t) ^ 2 - z t * y t) := fun t ↦ by
      field_simp [hs_ne]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_y]
    rw [show (R / s) * s ^ 2 = R * s by field_simp [hs_ne]]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hs_gt.le) hs_pos.le) (sub_nonneg.mpr hinner)

/-- Pythagorean projection inequality onto the closed Euclidean ball of radius `R`:
for `0 ≤ R` and `∑ t, (x t) ^ 2 ≤ R ^ 2`,
`∑ t, (x t - radialBallProject R y t) ^ 2 + ∑ t, (radialBallProject R y t - y t) ^ 2
  ≤ ∑ t, (x t - y t) ^ 2`. -/
theorem sum_sq_sub_radialBallProject_add_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {x y : Fin n → ℝ} (hx : (∑ t : Fin n, (x t) ^ 2) ≤ R ^ 2) :
    (∑ t : Fin n, (x t - radialBallProject R y t) ^ 2) +
        (∑ t : Fin n, (radialBallProject R y t - y t) ^ 2) ≤
      ∑ t : Fin n, (x t - y t) ^ 2 := by
  set p : Fin n → ℝ := radialBallProject R y
  have hobt : 0 ≤ ∑ t : Fin n, (x t - p t) * (p t - y t) :=
    sum_sub_mul_radialBallProject_sub_nonneg hR hx
  have hexp : (∑ t : Fin n, (x t - y t) ^ 2) =
      (∑ t : Fin n, (x t - p t) ^ 2) + 2 * (∑ t : Fin n, (x t - p t) * (p t - y t)) +
        (∑ t : Fin n, (p t - y t) ^ 2) := by
    simp_rw [show ∀ t : Fin n, (x t - y t) ^ 2 =
        (x t - p t) ^ 2 + 2 * ((x t - p t) * (p t - y t)) + (p t - y t) ^ 2 from
      fun t ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Euclidean projection contraction onto the closed ball of radius `R`:
if `0 ≤ R` and `∑ t, (x t) ^ 2 ≤ R ^ 2`, then
`∑ t, (x t - radialBallProject R y t) ^ 2 ≤ ∑ t, (x t - y t) ^ 2`. -/
theorem sum_sq_sub_radialBallProject_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {x y : Fin n → ℝ} (hx : (∑ t : Fin n, (x t) ^ 2) ≤ R ^ 2) :
    (∑ t : Fin n, (x t - radialBallProject R y t) ^ 2) ≤ ∑ t : Fin n, (x t - y t) ^ 2 :=
  (le_add_of_le_of_nonneg le_rfl
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg (radialBallProject R y _ - y _))).trans
    (sum_sq_sub_radialBallProject_add_le hR hx)

/-- Nonexpansiveness (1-Lipschitz property) of `radialBallProject R` in Euclidean norm squared
whenever `0 ≤ R`. -/
theorem sum_sq_radialBallProject_sub_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x y : Fin n → ℝ) :
    (∑ t : Fin n, (radialBallProject R x t - radialBallProject R y t) ^ 2) ≤
      ∑ t : Fin n, (x t - y t) ^ 2 := by
  set p : Fin n → ℝ := radialBallProject R x
  set q : Fin n → ℝ := radialBallProject R y
  have h1 := sum_sub_mul_radialBallProject_sub_nonneg hR (sum_sq_radialBallProject_le hR y) (y := x)
  have h2 := sum_sub_mul_radialBallProject_sub_nonneg hR (sum_sq_radialBallProject_le hR x) (y := y)
  have hdiff : (∑ t : Fin n, (x t - y t) ^ 2) - (∑ t : Fin n, (p t - q t) ^ 2) =
      (∑ t : Fin n, ((p t - q t) - (x t - y t)) ^ 2) +
        2 * ((∑ t : Fin n, (q t - p t) * (p t - x t)) +
          (∑ t : Fin n, (p t - q t) * (q t - y t))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun t _ ↦ sq_nonneg ((p t - q t) - (x t - y t))]

/-- Constructs a valid `PowerBlockCode n M P` from an arbitrary codeword map `f` and measurable
decoder `g` by radially projecting every codeword onto the closed Euclidean ball of radius
`Real.sqrt (n * P)`. -/
def PowerBlockCode.ofRadialBallProject {n M : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (f : Fin M → (Fin n → ℝ)) (g : (Fin n → ℝ) → Fin M) (hg : Measurable g) :
    PowerBlockCode n M P where
  encode m := radialBallProject (Real.sqrt (n * P)) (f m)
  decode := g
  decode_measurable := hg
  power_le m := satisfiesBlockPower_radialBallProject hP (f m)

end RadialBallProjection

end PaperLib.InformationTheory

end
