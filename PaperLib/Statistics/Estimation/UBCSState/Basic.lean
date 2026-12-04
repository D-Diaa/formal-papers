/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi

/-!
# Dyadic Quantization, Uniform Base Conversion Systems, and Causal Autoregressive Layers

This module defines basic carriers and foundational API for $k$-precision dyadic quantization,
Uniform Base Conversion Systems (UBCS), and causally masked $m$-part discrete autoregressive flow
layers.

## Main definitions

* `PaperLib.Statistics.quantizeInt`, `PaperLib.Statistics.dequantizeInt`,
  `PaperLib.Statistics.quantize`, `PaperLib.Statistics.IsQuantized`,
  `PaperLib.Statistics.roundInt`, `PaperLib.Statistics.QuantizedReal`,
  `PaperLib.Statistics.QuantizedVec`, `PaperLib.Statistics.quantizedEquivInt`: $k$-precision
  dyadic quantization $\bar{x} = \lfloor 2^k x \rfloor / 2^k$, nearest-integer rounding, and the
  canonical bijection between $k$-quantized real numbers and $\mathbb{Z}$.
* `PaperLib.Statistics.QuantizedUnitInterval`, `PaperLib.Statistics.QuantizedUnitCube`,
  `PaperLib.Statistics.quantizedUnitIntervalEquivFin`,
  `PaperLib.Statistics.quantizedUnitCubeEquivFin`: the $k$-quantized unit cube
  $([0, 1) \cap 2^{-k}\mathbb{Z})^d$ and its canonical bijection with
  $(\mathrm{Fin}\, d \to \mathrm{Fin}\, 2^k)$.
* `PaperLib.Statistics.quantBinVolume`, `PaperLib.Statistics.quantProbMass`,
  `PaperLib.Statistics.quantTheoreticalCodelength`: $d$-dimensional quantization bin volume
  $\delta = 2^{-kd}$, approximate discrete probability mass $p(\bar{\mathbf{x}})\delta$, and
  theoretical codelength $-\log_2(p(\bar{\mathbf{x}})\delta)$.
* `PaperLib.Statistics.ubcsRawEncode`, `PaperLib.Statistics.ubcsRawDecodeSymbol`,
  `PaperLib.Statistics.ubcsRawDecodeState`, `PaperLib.Statistics.ubcsRawEquiv`,
  `PaperLib.Statistics.UBCSState`, `PaperLib.Statistics.bsPushBack`,
  `PaperLib.Statistics.bsPopBack`, `PaperLib.Statistics.ubcsBitLength`,
  `PaperLib.Statistics.ubcsInitState`, `PaperLib.Statistics.ubcsEncodeStep`,
  `PaperLib.Statistics.ubcsDecodeStep`, `PaperLib.Statistics.ubcsStepPushes`,
  `PaperLib.Statistics.ubcsCodelength`, `PaperLib.Statistics.ubcsApproxCodelength`: unnormalized
  base-$R$ integer conversion and the normalized Uniform Base Conversion System (UBCS) state,
  single-step encoder/decoder, and codelength functionals.
* `PaperLib.Statistics.AutoregressiveFlowLayer`,
  `PaperLib.Statistics.AutoregressiveUbcsFlowLayer`: causally masked $m$-part discrete
  autoregressive flow layer structures (both explicit-remainder and UBCS-state-coupled forms).

## Main results

* `PaperLib.Statistics.abs_quantize_sub_lt`, `PaperLib.Statistics.quantize_idem`,
  `PaperLib.Statistics.isQuantized_iff_quantize_eq`: quantization error bounds, idempotence, and
  fixed-point characterization of the dyadic grid $2^{-k}\mathbb{Z}$.
* `PaperLib.Statistics.card_quantizedUnitCube`, `PaperLib.Statistics.quantBinVolume_eq_inv_card`,
  `PaperLib.Statistics.quantTheoreticalCodelength_eq`: unit-cube cardinality $2^{kd}$, reciprocal
  bin-volume identity, and codelength decomposition $-\log_2 p + kd$.
* `PaperLib.Statistics.ubcsRawDecodeSymbol_ubcsRawEncode`,
  `PaperLib.Statistics.ubcsRawDecodeState_ubcsRawEncode`,
  `PaperLib.Statistics.ubcsRawEncode_ubcsRawDecode`: Euclidean inversion identities for
  unnormalized base-$R$ conversion.
* `PaperLib.Statistics.ubcsCodelength_initState`,
  `PaperLib.Statistics.ubcsApproxCodelength_initState`: exact and continuous codelength of the
  initial UBCS state.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ (2006), doi:10.1002/047174882x, ISBN 978-0-471-24195-9, Zbl 1140.94001.

## Tags

quantization, uniform base conversion, bits-back coding, autoregressive flow
-/

public section

namespace PaperLib.Statistics

/-! ### 1. $k$-Precision Quantization and Discrete Unit-Cube Carriers -/

/-- Integer lattice coordinate $\hat{x} = \lfloor 2^k \cdot x \rfloor$ under $k$-precision
quantization. -/
noncomputable def quantizeInt (k : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ) ^ k * x⌋

/-- Real value $\bar{x} = \hat{x} / 2^k$ reconstructed from an integer lattice coordinate
$\hat{x}$ at $k$-precision. -/
noncomputable def dequantizeInt (k : ℕ) (xHat : ℤ) : ℝ := (xHat : ℝ) / (2 : ℝ) ^ k

/-- The $k$-precision quantization map $\bar{x} = \lfloor 2^k \cdot x \rfloor / 2^k$. -/
noncomputable def quantize (k : ℕ) (x : ℝ) : ℝ := (⌊(2 : ℝ) ^ k * x⌋ : ℝ) / (2 : ℝ) ^ k

/-- Predicate asserting that $x$ lies on the $k$-precision dyadic grid $2^{-k} \mathbb{Z}$. -/
def IsQuantized (k : ℕ) (x : ℝ) : Prop := ∃ n : ℤ, x = (n : ℝ) / (2 : ℝ) ^ k

/-- Nearest-integer rounding $\mathrm{round}(x) = \lfloor x + 1/2 \rfloor$. -/
noncomputable def roundInt (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

/-- Definitional expansion of `quantizeInt`. -/
theorem quantizeInt_def (k : ℕ) (x : ℝ) : quantizeInt k x = ⌊(2 : ℝ) ^ k * x⌋ := by rfl

/-- Definitional expansion of `dequantizeInt`. -/
theorem dequantizeInt_def (k : ℕ) (xHat : ℤ) :
    dequantizeInt k xHat = (xHat : ℝ) / (2 : ℝ) ^ k := by rfl

/-- Definitional expansion of `quantize`. -/
theorem quantize_def (k : ℕ) (x : ℝ) :
    quantize k x = (⌊(2 : ℝ) ^ k * x⌋ : ℝ) / (2 : ℝ) ^ k := by rfl

/-- Definitional equivalence for `IsQuantized`. -/
theorem isQuantized_iff (k : ℕ) (x : ℝ) :
    IsQuantized k x ↔ ∃ n : ℤ, x = (n : ℝ) / (2 : ℝ) ^ k := by rfl

/-- Definitional expansion of `roundInt`. -/
theorem roundInt_def (x : ℝ) : roundInt x = ⌊x + 1 / 2⌋ := by rfl

/-- Quantization factors as dequantization of the integer lattice coordinate. -/
theorem quantize_eq_dequantizeInt_quantizeInt (k : ℕ) (x : ℝ) :
    quantize k x = dequantizeInt k (quantizeInt k x) := by rfl

private theorem two_pow_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ k := by positivity

private theorem two_pow_ne_zero (k : ℕ) : (2 : ℝ) ^ k ≠ 0 := ne_of_gt (two_pow_pos k)

/-- Quantization at zero is zero. -/
@[simp]
theorem quantize_zero (k : ℕ) : quantize k 0 = 0 := by simp [quantize]

/-- Integer quantization at zero is zero. -/
@[simp]
theorem quantizeInt_zero (k : ℕ) : quantizeInt k 0 = 0 := by simp [quantizeInt]

/-- Dequantization of zero is zero. -/
@[simp]
theorem dequantizeInt_zero (k : ℕ) : dequantizeInt k 0 = 0 := by simp [dequantizeInt]

/-- The $k$-precision quantization of $x$ never exceeds $x$. -/
theorem quantize_le (k : ℕ) (x : ℝ) : quantize k x ≤ x := by
  rw [quantize, div_le_iff₀ (two_pow_pos k)]; simp [mul_comm, Int.floor_le]

/-- Every real number $x$ lies strictly below $\bar{x} + 2^{-k}$. -/
theorem lt_quantize_add_one_div_two_pow (k : ℕ) (x : ℝ) :
    x < quantize k x + 1 / (2 : ℝ) ^ k := by
  rw [quantize, ← add_div, lt_div_iff₀ (two_pow_pos k)]; simp [mul_comm, Int.lt_floor_add_one]

/-- Every real number $x$ lies strictly below $\bar{x} + (2 : \mathbb{R})^{-k}$. -/
theorem lt_quantize_add_inv_two_pow (k : ℕ) (x : ℝ) :
    x < quantize k x + (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← one_div]; exact lt_quantize_add_one_div_two_pow k x

/-- The $k$-precision quantization error satisfies $|\bar{x} - x| < 2^{-k}$. -/
theorem abs_quantize_sub_lt (k : ℕ) (x : ℝ) : |quantize k x - x| < 1 / (2 : ℝ) ^ k := by
  rw [abs_lt]
  exact ⟨by linarith [quantize_le k x, lt_quantize_add_one_div_two_pow k x],
    by linarith [quantize_le k x, lt_quantize_add_one_div_two_pow k x]⟩

/-- Monotonicity of $k$-precision quantization. -/
@[gcongr]
theorem quantize_mono (k : ℕ) {x y : ℝ} (hxy : x ≤ y) : quantize k x ≤ quantize k y := by
  rw [quantize, quantize]
  apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_pos k))
  exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_left hxy (le_of_lt (two_pow_pos k)))

/-- Converting an integer coordinate to a $k$-quantized real and back recovers the integer. -/
@[simp, grind =]
theorem quantizeInt_dequantizeInt (k : ℕ) (n : ℤ) :
    quantizeInt k (dequantizeInt k n) = n := by
  rw [quantizeInt, dequantizeInt, mul_div_cancel₀ _ (two_pow_ne_zero k)]; exact Int.floor_intCast n

/-- Every dequantized integer lies on the $k$-precision dyadic grid. -/
theorem isQuantized_dequantizeInt (k : ℕ) (n : ℤ) : IsQuantized k (dequantizeInt k n) := ⟨n, rfl⟩

/-- The $k$-precision quantization of any real number is $k$-quantized. -/
theorem isQuantized_quantize (k : ℕ) (x : ℝ) : IsQuantized k (quantize k x) :=
  ⟨quantizeInt k x, rfl⟩

/-- Zero lies on every $k$-precision dyadic grid. -/
theorem isQuantized_zero (k : ℕ) : IsQuantized k 0 := ⟨0, by simp⟩

/-- Every integer cast $(m : \mathbb{R})$ lies on the $k$-precision dyadic grid
$2^{-k}\mathbb{Z}$. -/
theorem isQuantized_intCast (k : ℕ) (m : ℤ) : IsQuantized k (m : ℝ) := by
  refine ⟨m * (2 : ℤ) ^ k, ?_⟩
  push_cast
  exact (mul_div_cancel_right₀ (m : ℝ) (two_pow_ne_zero k)).symm

/-- Reconstructing a $k$-quantized real from its integer coordinate is the identity. -/
theorem dequantizeInt_quantizeInt_of_isQuantized {k : ℕ} {x : ℝ} (hx : IsQuantized k x) :
    dequantizeInt k (quantizeInt k x) = x := by
  rcases hx with ⟨n, rfl⟩; exact congrArg (dequantizeInt k) (quantizeInt_dequantizeInt k n)

/-- For a $k$-quantized real $\bar{x}$, its integer coordinate satisfies
$(\hat{x} : \mathbb{R}) = 2^k \cdot \bar{x}$. -/
theorem cast_quantizeInt_of_isQuantized {k : ℕ} {x : ℝ} (hx : IsQuantized k x) :
    (quantizeInt k x : ℝ) = (2 : ℝ) ^ k * x := by
  have h := dequantizeInt_quantizeInt_of_isQuantized hx
  rw [dequantizeInt] at h
  nth_rw 2 [← h]; rw [mul_div_cancel₀ _ (two_pow_ne_zero k)]

/-- Quantization fixes every $k$-quantized real number. -/
theorem quantize_eq_self_of_isQuantized {k : ℕ} {x : ℝ} (hx : IsQuantized k x) :
    quantize k x = x := dequantizeInt_quantizeInt_of_isQuantized hx

/-- Quantization at precision $k$ is idempotent. -/
@[simp, grind =]
theorem quantize_idem (k : ℕ) (x : ℝ) : quantize k (quantize k x) = quantize k x :=
  quantize_eq_self_of_isQuantized (isQuantized_quantize k x)

/-- A real number is $k$-quantized if and only if it is a fixed point of `quantize k`. -/
theorem isQuantized_iff_quantize_eq (k : ℕ) (x : ℝ) : IsQuantized k x ↔ quantize k x = x :=
  ⟨quantize_eq_self_of_isQuantized, fun h ↦ h ▸ isQuantized_quantize k x⟩

/-- Closure of $k$-quantized reals under addition. -/
theorem isQuantized_add {k : ℕ} {x y : ℝ} (hx : IsQuantized k x) (hy : IsQuantized k y) :
    IsQuantized k (x + y) := by
  rcases hx with ⟨m, rfl⟩; rcases hy with ⟨n, rfl⟩; exact ⟨m + n, by push_cast; ring⟩

/-- Closure of $k$-quantized reals under subtraction. -/
theorem isQuantized_sub {k : ℕ} {x y : ℝ} (hx : IsQuantized k x) (hy : IsQuantized k y) :
    IsQuantized k (x - y) := by
  rcases hx with ⟨m, rfl⟩; rcases hy with ⟨n, rfl⟩; exact ⟨m - n, by push_cast; ring⟩

/-- Additivity of `quantizeInt` on $k$-quantized reals. -/
theorem quantizeInt_add_of_isQuantized {k : ℕ} {x y : ℝ}
    (hx : IsQuantized k x) (hy : IsQuantized k y) :
    quantizeInt k (x + y) = quantizeInt k x + quantizeInt k y := by
  rcases hx with ⟨m, rfl⟩; rcases hy with ⟨n, rfl⟩
  have hsum : dequantizeInt k m + dequantizeInt k n = dequantizeInt k (m + n) := by
    simp only [dequantizeInt]; push_cast; ring
  change quantizeInt k (dequantizeInt k m + dequantizeInt k n) =
    quantizeInt k (dequantizeInt k m) + quantizeInt k (dequantizeInt k n)
  rw [hsum, quantizeInt_dequantizeInt, quantizeInt_dequantizeInt, quantizeInt_dequantizeInt]

/-- Subtractivity of `quantizeInt` on $k$-quantized reals. -/
theorem quantizeInt_sub_of_isQuantized {k : ℕ} {x y : ℝ}
    (hx : IsQuantized k x) (hy : IsQuantized k y) :
    quantizeInt k (x - y) = quantizeInt k x - quantizeInt k y := by
  rcases hx with ⟨m, rfl⟩; rcases hy with ⟨n, rfl⟩
  have hsub : dequantizeInt k m - dequantizeInt k n = dequantizeInt k (m - n) := by
    simp only [dequantizeInt]; push_cast; ring
  change quantizeInt k (dequantizeInt k m - dequantizeInt k n) =
    quantizeInt k (dequantizeInt k m) - quantizeInt k (dequantizeInt k n)
  rw [hsub, quantizeInt_dequantizeInt, quantizeInt_dequantizeInt, quantizeInt_dequantizeInt]

/-- Strict order equivalence between $k$-quantized reals and their integer coordinates. -/
theorem quantizeInt_lt_iff_of_isQuantized {k : ℕ} {x y : ℝ}
    (hx : IsQuantized k x) (hy : IsQuantized k y) :
    quantizeInt k x < quantizeInt k y ↔ x < y := by
  rcases hx with ⟨m, rfl⟩; rcases hy with ⟨n, rfl⟩
  change quantizeInt k (dequantizeInt k m) < quantizeInt k (dequantizeInt k n) ↔
    dequantizeInt k m < dequantizeInt k n
  rw [quantizeInt_dequantizeInt, quantizeInt_dequantizeInt, dequantizeInt, dequantizeInt,
    div_lt_div_iff_of_pos_right (two_pow_pos k)]
  exact Int.cast_lt.symm

/-- Non-strict order equivalence between $k$-quantized reals and their integer coordinates. -/
theorem quantizeInt_le_iff_of_isQuantized {k : ℕ} {x y : ℝ}
    (hx : IsQuantized k x) (hy : IsQuantized k y) :
    quantizeInt k x ≤ quantizeInt k y ↔ x ≤ y := by
  rcases hx with ⟨m, rfl⟩; rcases hy with ⟨n, rfl⟩
  change quantizeInt k (dequantizeInt k m) ≤ quantizeInt k (dequantizeInt k n) ↔
    dequantizeInt k m ≤ dequantizeInt k n
  rw [quantizeInt_dequantizeInt, quantizeInt_dequantizeInt, dequantizeInt, dequantizeInt,
    div_le_div_iff_of_pos_right (two_pow_pos k)]
  exact Int.cast_le.symm

/-- Subtype of real numbers lying on the $k$-precision dyadic grid $2^{-k}\mathbb{Z}$. -/
abbrev QuantizedReal (k : ℕ) : Type := {x : ℝ // IsQuantized k x}

/-- Space $(2^{-k}\mathbb{Z})^d$ of $d$-dimensional $k$-quantized real vectors. -/
abbrev QuantizedVec (k d : ℕ) : Type := Fin d → QuantizedReal k

/-- Canonical equivalence between the subtype of $k$-quantized real numbers and $\mathbb{Z}$. -/
noncomputable def quantizedEquivInt (k : ℕ) : QuantizedReal k ≃ ℤ where
  toFun x := quantizeInt k x.1
  invFun n := ⟨dequantizeInt k n, isQuantized_dequantizeInt k n⟩
  left_inv x := Subtype.ext (dequantizeInt_quantizeInt_of_isQuantized x.2)
  right_inv n := quantizeInt_dequantizeInt k n

/-- Forward evaluation of `quantizedEquivInt`. -/
@[simp, grind =]
theorem quantizedEquivInt_apply (k : ℕ) (x : QuantizedReal k) :
    quantizedEquivInt k x = quantizeInt k x.1 := by rfl

/-- Real value of `(quantizedEquivInt k).symm n`. -/
@[simp, grind =]
theorem quantizedEquivInt_symm_coe (k : ℕ) (n : ℤ) :
    ((quantizedEquivInt k).symm n : ℝ) = dequantizeInt k n := by rfl

/-- Subtype $[0, 1) \cap 2^{-k}\mathbb{Z}$ of $k$-quantized unit-interval scalars. -/
abbrev QuantizedUnitInterval (k : ℕ) : Type :=
  {u : ℝ // IsQuantized k u ∧ 0 ≤ u ∧ u < 1}

/-- Space $([0, 1) \cap 2^{-k}\mathbb{Z})^d$ of $d$-dimensional $k$-quantized unit-cube
vectors $\bar{\mathbf{u}} \in [0, 1)^d$. -/
abbrev QuantizedUnitCube (k d : ℕ) : Type := Fin d → QuantizedUnitInterval k

/-- Canonical bijection between $k$-quantized scalars in $[0, 1)$ and $\mathrm{Fin}\, 2^k$. -/
noncomputable def quantizedUnitIntervalEquivFin (k : ℕ) :
    QuantizedUnitInterval k ≃ Fin (2 ^ k) where
  toFun u :=
    ⟨(quantizeInt k u.1).toNat, by
      have h0 : 0 ≤ quantizeInt k u.1 := by
        have := (quantizeInt_le_iff_of_isQuantized (isQuantized_zero k) u.2.1).mpr u.2.2.1
        simpa using this
      have h1 : quantizeInt k u.1 < (2 ^ k : ℤ) := by
        have hlt := (quantizeInt_lt_iff_of_isQuantized u.2.1 (isQuantized_intCast k 1)).mpr
          (by simpa using u.2.2.2)
        have hone : quantizeInt k ((1 : ℤ) : ℝ) = (2 ^ k : ℤ) := by
          rw [quantizeInt]
          have hpow : (2 : ℝ) ^ k * ((1 : ℤ) : ℝ) = (((2 ^ k : ℕ) : ℤ) : ℝ) := by push_cast; ring
          rw [hpow, Int.floor_intCast]; simp
        rwa [hone] at hlt
      exact (Int.toNat_lt h0).mpr h1⟩
  invFun i :=
    ⟨dequantizeInt k (i.val : ℤ), isQuantized_dequantizeInt k (i.val : ℤ), by
      rw [dequantizeInt]; positivity, by
      rw [dequantizeInt, div_lt_one (two_pow_pos k)]
      exact_mod_cast i.isLt⟩
  left_inv u := by
    ext
    have h0 : 0 ≤ quantizeInt k u.1 := by
      have := (quantizeInt_le_iff_of_isQuantized (isQuantized_zero k) u.2.1).mpr u.2.2.1
      simpa using this
    change dequantizeInt k ((quantizeInt k u.1).toNat : ℤ) = u.1
    rw [Int.toNat_of_nonneg h0, dequantizeInt_quantizeInt_of_isQuantized u.2.1]
  right_inv i := by
    ext; dsimp
    rw [quantizeInt_dequantizeInt, Int.toNat_natCast]

/-- Real value of `(quantizedUnitIntervalEquivFin k).symm i`. -/
@[simp, grind =]
theorem quantizedUnitIntervalEquivFin_symm_coe (k : ℕ) (i : Fin (2 ^ k)) :
    ((quantizedUnitIntervalEquivFin k).symm i : ℝ) = dequantizeInt k (i.val : ℤ) := by rfl

/-- Finite enumeration of $k$-quantized scalars in $[0, 1)$ induced by
`quantizedUnitIntervalEquivFin`. -/
noncomputable instance instFintypeQuantizedUnitInterval (k : ℕ) :
    Fintype (QuantizedUnitInterval k) :=
  Fintype.ofEquiv (Fin (2 ^ k)) (quantizedUnitIntervalEquivFin k).symm

/-- Canonical bijection between the $d$-dimensional $k$-quantized unit cube and
$\mathrm{Fin}\, d \to \mathrm{Fin}\, 2^k$. -/
noncomputable def quantizedUnitCubeEquivFin (k d : ℕ) :
    QuantizedUnitCube k d ≃ (Fin d → Fin (2 ^ k)) :=
  Equiv.piCongrRight (fun _ ↦ quantizedUnitIntervalEquivFin k)

/-- Coordinatewise evaluation of `quantizedUnitCubeEquivFin`. -/
@[simp, grind =]
theorem quantizedUnitCubeEquivFin_apply (k d : ℕ) (u : QuantizedUnitCube k d) (i : Fin d) :
    quantizedUnitCubeEquivFin k d u i = quantizedUnitIntervalEquivFin k (u i) := by rfl

/-- The $d$-dimensional $k$-quantized unit cube has cardinality $(2^k)^d = 2^{kd}$. -/
theorem card_quantizedUnitCube (k d : ℕ) :
    Fintype.card (QuantizedUnitCube k d) = 2 ^ (k * d) := by
  rw [Fintype.card_congr (quantizedUnitCubeEquivFin k d), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ← Nat.pow_mul]

/-- Upper bound $\mathrm{round}(x) \le x + 1/2$ for nearest-integer rounding. -/
theorem roundInt_le (x : ℝ) : (roundInt x : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)

/-- Lower bound $x - 1/2 < \mathrm{round}(x)$ for nearest-integer rounding. -/
theorem lt_roundInt (x : ℝ) : x - 1 / 2 < (roundInt x : ℝ) := by
  have h := Int.lt_floor_add_one (x + 1 / 2); rw [roundInt]; linarith

/-- Nearest-integer rounding differs from $x$ by at most $1/2$. -/
theorem abs_roundInt_sub_le (x : ℝ) : |(roundInt x : ℝ) - x| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [lt_roundInt x], by linarith [roundInt_le x]⟩

/-- Nearest-integer rounding distance $|x - \mathrm{round}(x)| \le 1/2$. -/
theorem abs_sub_roundInt_le (x : ℝ) : |x - (roundInt x : ℝ)| ≤ 1 / 2 := by
  rw [abs_sub_comm]; exact abs_roundInt_sub_le x

/-- Volume $\delta = 2^{-kd}$ of a $d$-dimensional $k$-precision quantization bin. -/
noncomputable def quantBinVolume (k d : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k * d)

/-- Approximate discrete probability mass $P(\bar{\mathbf{x}}) = p(\bar{\mathbf{x}}) \delta$. -/
noncomputable def quantProbMass (k d : ℕ) (p : ℝ) : ℝ := p * quantBinVolume k d

/-- Theoretical codelength $-\log_2(p(\bar{\mathbf{x}}) \delta)$ in bits. -/
noncomputable def quantTheoreticalCodelength (k d : ℕ) (p : ℝ) : ℝ :=
  -Real.logb 2 (quantProbMass k d p)

/-- Definitional expansion of `quantBinVolume`. -/
theorem quantBinVolume_def (k d : ℕ) : quantBinVolume k d = 1 / (2 : ℝ) ^ (k * d) := by rfl

/-- Definitional expansion of `quantProbMass`. -/
theorem quantProbMass_def (k d : ℕ) (p : ℝ) :
    quantProbMass k d p = p * quantBinVolume k d := by rfl

/-- Definitional expansion of `quantTheoreticalCodelength`. -/
theorem quantTheoreticalCodelength_def (k d : ℕ) (p : ℝ) :
    quantTheoreticalCodelength k d p = -Real.logb 2 (quantProbMass k d p) := by rfl

/-- Positivity of the quantization bin volume $\delta = 2^{-kd}$. -/
theorem quantBinVolume_pos (k d : ℕ) : 0 < quantBinVolume k d := by rw [quantBinVolume]; positivity

/-- The bin volume $\delta = 2^{-kd}$ equals the reciprocal of the cardinality of
`QuantizedUnitCube k d`. -/
theorem quantBinVolume_eq_inv_card (k d : ℕ) :
    quantBinVolume k d = (Fintype.card (QuantizedUnitCube k d) : ℝ)⁻¹ := by
  rw [card_quantizedUnitCube, quantBinVolume, one_div]; push_cast; rfl

/-- Positivity of the quantized probability mass $p \cdot \delta$ when $p > 0$. -/
theorem quantProbMass_pos (k d : ℕ) {p : ℝ} (hp : 0 < p) : 0 < quantProbMass k d p :=
  mul_pos hp (quantBinVolume_pos k d)

/-- The theoretical codelength decomposes as $-\log_2 p + k d$. -/
theorem quantTheoreticalCodelength_eq (k d : ℕ) {p : ℝ} (hp : 0 < p) :
    quantTheoreticalCodelength k d p = -Real.logb 2 p + (k * d : ℝ) := by
  unfold quantTheoreticalCodelength quantProbMass quantBinVolume
  have hpow := two_pow_pos (k * d)
  rw [mul_one_div, Real.logb_div (ne_of_gt hp) (ne_of_gt hpow),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  push_cast; ring

/-! ### 2. Uniform Base Conversion System (UBCS) Carriers and Single-Step Operations -/

/-- Unnormalized base-$R$ encoding map $E(c, s) = c \cdot R + s$ converting a state
$c \in \mathbb{N}$ and symbol $s \in \{0, \dots, R - 1\}$ into an updated integer state. -/
def ubcsRawEncode (c R s : ℕ) : ℕ := c * R + s

/-- Unnormalized base-$R$ symbol decoding map $s = c' \bmod R$. -/
def ubcsRawDecodeSymbol (c' R : ℕ) : ℕ := c' % R

/-- Unnormalized base-$R$ state decoding map $D(c', R) = \lfloor c' / R \rfloor$. -/
def ubcsRawDecodeState (c' R : ℕ) : ℕ := c' / R

/-- Definitional expansion of `ubcsRawEncode`. -/
theorem ubcsRawEncode_def (c R s : ℕ) : ubcsRawEncode c R s = c * R + s := by rfl

/-- Definitional expansion of `ubcsRawDecodeSymbol`. -/
theorem ubcsRawDecodeSymbol_def (c' R : ℕ) : ubcsRawDecodeSymbol c' R = c' % R := by rfl

/-- Definitional expansion of `ubcsRawDecodeState`. -/
theorem ubcsRawDecodeState_def (c' R : ℕ) : ubcsRawDecodeState c' R = c' / R := by rfl

/-- Decoding the symbol from `ubcsRawEncode c R s` with $s < R$ recovers $s$. -/
@[simp] theorem ubcsRawDecodeSymbol_ubcsRawEncode (c : ℕ) {R s : ℕ} (hs : s < R) :
    ubcsRawDecodeSymbol (ubcsRawEncode c R s) R = s := by
  unfold ubcsRawDecodeSymbol ubcsRawEncode
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

/-- Decoding the state from `ubcsRawEncode c R s` with $s < R$ recovers $c$. -/
@[simp] theorem ubcsRawDecodeState_ubcsRawEncode (c : ℕ) {R s : ℕ} (hs : s < R) :
    ubcsRawDecodeState (ubcsRawEncode c R s) R = c := by
  have hR : 0 < R := Nat.zero_lt_of_lt hs
  unfold ubcsRawDecodeState ubcsRawEncode
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hs, Nat.zero_add]

/-- Re-encoding the decoded state and decoded symbol of any $c' \in \mathbb{N}$ recovers $c'$. -/
@[simp] theorem ubcsRawEncode_ubcsRawDecode (c' R : ℕ) :
    ubcsRawEncode (ubcsRawDecodeState c' R) R (ubcsRawDecodeSymbol c' R) = c' :=
  Nat.div_add_mod' c' R

/-- The unnormalized base-$R$ symbol decoded from $c'$ is strictly less than $R$ for $R > 0$. -/
theorem ubcsRawDecodeSymbol_lt (c' : ℕ) {R : ℕ} (hR : 0 < R) :
    ubcsRawDecodeSymbol c' R < R :=
  Nat.mod_lt c' hR

/-- Equivalence between `(c, s) : ℕ × Fin R` and encoded states `c' : ℕ` given by
base-$R$ digit conversion. -/
def ubcsRawEquiv (R : ℕ) [NeZero R] : ℕ × Fin R ≃ ℕ where
  toFun p := ubcsRawEncode p.1 R p.2.val
  invFun c' := (ubcsRawDecodeState c' R, ⟨ubcsRawDecodeSymbol c' R, Nat.mod_lt c' (NeZero.pos R)⟩)
  left_inv p := by
    ext
    · exact ubcsRawDecodeState_ubcsRawEncode p.1 p.2.isLt
    · exact ubcsRawDecodeSymbol_ubcsRawEncode p.1 p.2.isLt
  right_inv c' := ubcsRawEncode_ubcsRawDecode c' R

/-- Forward evaluation of `ubcsRawEquiv`. -/
@[simp] theorem ubcsRawEquiv_apply (R : ℕ) [NeZero R] (p : ℕ × Fin R) :
    ubcsRawEquiv R p = ubcsRawEncode p.1 R p.2.val := by rfl

/-- First component of `(ubcsRawEquiv R).symm c'`. -/
@[simp] theorem ubcsRawEquiv_symm_fst (R : ℕ) [NeZero R] (c' : ℕ) :
    ((ubcsRawEquiv R).symm c').1 = ubcsRawDecodeState c' R := by rfl

/-- Natural-number value of the second component of `(ubcsRawEquiv R).symm c'`. -/
@[simp] theorem ubcsRawEquiv_symm_snd_coe (R : ℕ) [NeZero R] (c' : ℕ) :
    (((ubcsRawEquiv R).symm c').2 : ℕ) = ubcsRawDecodeSymbol c' R := by rfl

/-- State of a Uniform Base Conversion System (UBCS) coder, consisting of an integer state `c : ℕ`
and a LIFO bitstream `bs : List ℕ` of $K$-bit words (most recently pushed word at the head).

Note that word-width bounds (`∀ w ∈ bs, w < 2 ^ K`) and normalization bounds
(`2 ^ M ≤ c < 2 ^ (M + K)`, in particular `0 < c`) are maintained externally as coder invariants
rather than bundled into the carrier. -/
@[ext]
structure UBCSState where
  /-- Current integer coder state $c$. -/
  c : ℕ
  /-- Bitstream of $K$-bit words stored in LIFO stack order. -/
  bs : List ℕ
  deriving DecidableEq, Repr

/-- Push a $K$-bit word `w` onto the back (LIFO top) of the UBCS bitstream `bs`. -/
def bsPushBack (w : ℕ) (bs : List ℕ) : List ℕ := w :: bs

/-- Pop the most recently pushed $K$-bit word from `bs`. As a total fallback on an empty bitstream
this returns `(0, [])`; callers should ensure `bs ≠ []` to avoid silent underflow. -/
def bsPopBack (bs : List ℕ) : ℕ × List ℕ := (bs.headD 0, bs.tail)

/-- Definitional expansion of `bsPushBack`. -/
theorem bsPushBack_def (w : ℕ) (bs : List ℕ) : bsPushBack w bs = w :: bs := by rfl

/-- Definitional expansion of `bsPopBack`. -/
theorem bsPopBack_def (bs : List ℕ) : bsPopBack bs = (bs.headD 0, bs.tail) := by rfl

/-- Popping immediately after pushing `w` onto `bs` recovers `(w, bs)`. -/
@[simp] theorem bsPopBack_bsPushBack (w : ℕ) (bs : List ℕ) :
    bsPopBack (bsPushBack w bs) = (w, bs) := by rfl

/-- Pushing a word increments the bitstream list length by `1`. -/
@[simp] theorem length_bsPushBack (w : ℕ) (bs : List ℕ) :
    (bsPushBack w bs).length = bs.length + 1 := by rfl

/-- Total number of bits stored in a UBCS bitstream `bs` of $K$-bit words. -/
def ubcsBitLength (K : ℕ) (bs : List ℕ) : ℕ := K * bs.length

/-- Definitional expansion of `ubcsBitLength`. -/
theorem ubcsBitLength_def (K : ℕ) (bs : List ℕ) : ubcsBitLength K bs = K * bs.length := by rfl

/-- The empty bitstream has bit length `0`. -/
@[simp] theorem ubcsBitLength_nil (K : ℕ) : ubcsBitLength K [] = 0 := Nat.mul_zero K

/-- Pushing a $K$-bit word adds `K` to `ubcsBitLength K`. -/
@[simp] theorem ubcsBitLength_bsPushBack (K w : ℕ) (bs : List ℕ) :
    ubcsBitLength K (bsPushBack w bs) = ubcsBitLength K bs + K := by
  simp [ubcsBitLength, bsPushBack, Nat.mul_add]

/-- Initial UBCS state $(c_0, \mathrm{bs}_0) = (2^M, [])$. -/
def ubcsInitState (M : ℕ) : UBCSState := ⟨2 ^ M, []⟩

/-- Definitional expansion of `ubcsInitState`. -/
theorem ubcsInitState_def (M : ℕ) : ubcsInitState M = ⟨2 ^ M, []⟩ := by rfl

/-- Integer state component of `ubcsInitState M`. -/
@[simp] theorem ubcsInitState_c (M : ℕ) : (ubcsInitState M).c = 2 ^ M := by rfl

/-- Bitstream component of `ubcsInitState M`. -/
@[simp] theorem ubcsInitState_bs (M : ℕ) : (ubcsInitState M).bs = [] := by rfl

/-- Single-step UBCS encoding of symbol `s` under uniform radix `R` with normalization parameters
`M` and `K`. Computes $c^\circ = c \cdot R + s$; if $c^\circ \ge 2^{M+K}$, pushes
$c^\circ \bmod 2^K$ to the bitstream and sets the new state to $\lfloor c^\circ / 2^K \rfloor$. -/
def ubcsEncodeStep (M K R s : ℕ) (st : UBCSState) : UBCSState :=
  let c0 := st.c * R + s
  if 2 ^ (M + K) ≤ c0 then ⟨c0 / 2 ^ K, bsPushBack (c0 % 2 ^ K) st.bs⟩ else ⟨c0, st.bs⟩

/-- Single-step UBCS decoding under uniform radix `R` with normalization parameters `M` and `K`.
If $c < 2^M \cdot R$, pops a $K$-bit word $w$ from `bs` (defaulting to `0` on an empty bitstream
via `bsPopBack`) and forms $c^\circ = 2^K \cdot c + w$; then returns
$(c^\circ \bmod R, \langle \lfloor c^\circ / R \rfloor, \mathrm{bs}' \rangle)$. -/
def ubcsDecodeStep (M K R : ℕ) (st : UBCSState) : ℕ × UBCSState :=
  let (c0, bs') :=
    if st.c < 2 ^ M * R then let (w, bs') := bsPopBack st.bs; (2 ^ K * st.c + w, bs')
    else (st.c, st.bs)
  (c0 % R, ⟨c0 / R, bs'⟩)

/-- Definitional expansion of `ubcsEncodeStep`. -/
theorem ubcsEncodeStep_def (M K R s : ℕ) (st : UBCSState) :
    ubcsEncodeStep M K R s st =
      let c0 := st.c * R + s
      if 2 ^ (M + K) ≤ c0 then ⟨c0 / 2 ^ K, bsPushBack (c0 % 2 ^ K) st.bs⟩ else ⟨c0, st.bs⟩ := by
  rfl

/-- Definitional expansion of `ubcsDecodeStep`. -/
theorem ubcsDecodeStep_def (M K R : ℕ) (st : UBCSState) :
    ubcsDecodeStep M K R st =
      let (c0, bs') :=
        if st.c < 2 ^ M * R then let (w, bs') := bsPopBack st.bs; (2 ^ K * st.c + w, bs')
        else (st.c, st.bs)
      (c0 % R, ⟨c0 / R, bs'⟩) := by rfl

/-- Predicate asserting that `ubcsEncodeStep M K R s st` takes the renormalization branch
$c \cdot R + s \ge 2^{M+K}$ and pushes $K$ bits to the bitstream. -/
def ubcsStepPushes (M K R s : ℕ) (st : UBCSState) : Prop :=
  2 ^ (M + K) ≤ st.c * R + s

/-- Characterization of the renormalization-push condition `ubcsStepPushes`. -/
@[simp]
theorem ubcsStepPushes_iff (M K R s : ℕ) (st : UBCSState) :
    ubcsStepPushes M K R s st ↔ 2 ^ (M + K) ≤ st.c * R + s := by rfl

/-- Decidability of `ubcsStepPushes`. -/
instance instDecidableUbcsStepPushes (M K R s : ℕ) (st : UBCSState) :
    Decidable (ubcsStepPushes M K R s st) :=
  decidable_of_iff (2 ^ (M + K) ≤ st.c * R + s) (ubcsStepPushes_iff M K R s st).symm

/-- UBCS codelength $l = \lceil \log_2 c \rceil + \mathrm{len}(\mathrm{bs})$ in bits.
Intended for valid coder states with `0 < st.c`; at the degenerate state `st.c = 0`,
`Real.logb 2 0 = 0` by Mathlib convention so the state-bit contribution evaluates to `0`. -/
noncomputable def ubcsCodelength (K : ℕ) (st : UBCSState) : ℤ :=
  Int.ceil (Real.logb 2 (st.c : ℝ)) + (ubcsBitLength K st.bs : ℤ)

/-- Continuous relaxation $\log_2 c + \mathrm{len}(\mathrm{bs})$ of the UBCS codelength.
Intended for valid coder states with `0 < st.c`; at `st.c = 0`, `Real.logb 2 0 = 0`. -/
noncomputable def ubcsApproxCodelength (K : ℕ) (st : UBCSState) : ℝ :=
  Real.logb 2 (st.c : ℝ) + (ubcsBitLength K st.bs : ℝ)

/-- Definitional expansion of `ubcsCodelength`. -/
theorem ubcsCodelength_def (K : ℕ) (st : UBCSState) :
    ubcsCodelength K st = Int.ceil (Real.logb 2 (st.c : ℝ)) + (ubcsBitLength K st.bs : ℤ) := by
  rfl

/-- Definitional expansion of `ubcsApproxCodelength`. -/
theorem ubcsApproxCodelength_def (K : ℕ) (st : UBCSState) :
    ubcsApproxCodelength K st = Real.logb 2 (st.c : ℝ) + (ubcsBitLength K st.bs : ℝ) := by rfl

/-- Exact codelength of the initial UBCS state `ubcsInitState M`. -/
@[simp] theorem ubcsCodelength_initState (M K : ℕ) :
    ubcsCodelength K (ubcsInitState M) = (M : ℤ) := by
  have hlog : Real.logb 2 ((2 : ℝ) ^ M) = (M : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  simp [ubcsCodelength, hlog]

/-- Continuous approximate codelength of the initial UBCS state `ubcsInitState M`. -/
@[simp] theorem ubcsApproxCodelength_initState (M K : ℕ) :
    ubcsApproxCodelength K (ubcsInitState M) = (M : ℝ) := by
  have hlog : Real.logb 2 ((2 : ℝ) ^ M) = (M : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  simp [ubcsApproxCodelength, hlog]

/-! ### 3. Causally Masked Discrete Autoregressive Flow Layer Structures -/

/-- A causally masked $m$-part discrete autoregressive flow layer pairing forward and reverse
coordinate maps $\bar{f}_i(\bar{x}_i, r_{d,i}; \bar{\mathbf{x}}_{<i})$ and
$\bar{f}_i^{-1}(\bar{z}_i, r_{e,i}; \bar{\mathbf{x}}_{<i})$ that depend on the context vector
$\bar{\mathbf{x}}$ strictly through preceding coordinates $j < i$. Invertibility laws relating
`forwardCoord` and `inverseCoord` are imposed externally. -/
@[ext]
structure AutoregressiveFlowLayer (m : ℕ) where
  /-- Forward coordinate map $\bar{f}_i(\bar{\mathbf{x}}, \bar{x}_i, r_{d,i}) =
  (\bar{z}_i, r_{e,i})$. -/
  forwardCoord : Fin m → (Fin m → ℝ) → ℝ → ℤ → ℝ × ℤ
  /-- Inverse coordinate map $\bar{f}_i^{-1}(\bar{\mathbf{x}}, \bar{z}_i, r_{e,i}) =
  (\bar{x}_i, r_{d,i})$. -/
  inverseCoord : Fin m → (Fin m → ℝ) → ℝ → ℤ → ℝ × ℤ
  /-- Causal autoregressive masking of the forward map: coordinate $i$ depends only on indices
  $j < i$. -/
  forward_masked :
    ∀ (i : Fin m) (x x' : Fin m → ℝ) (u : ℝ) (rd : ℤ),
      (∀ j : Fin m, j < i → x j = x' j) →
      forwardCoord i x u rd = forwardCoord i x' u rd
  /-- Causal autoregressive masking of the inverse map: coordinate $i$ depends only on indices
  $j < i$. -/
  inverse_masked :
    ∀ (i : Fin m) (x x' : Fin m → ℝ) (v : ℝ) (re : ℤ),
      (∀ j : Fin m, j < i → x j = x' j) →
      inverseCoord i x v re = inverseCoord i x' v re

/-- Canonical identity instance for `AutoregressiveFlowLayer m`. -/
instance instInhabitedAutoregressiveFlowLayer (m : ℕ) : Inhabited (AutoregressiveFlowLayer m) :=
  ⟨{ forwardCoord := fun _ _ u rd ↦ (u, rd)
     inverseCoord := fun _ _ v re ↦ (v, re)
     forward_masked := fun _ _ _ _ _ _ ↦ rfl
     inverse_masked := fun _ _ _ _ _ _ ↦ rfl }⟩

/-- A causally masked $m$-part UBCS-coupled autoregressive flow layer pairing forward and reverse
coordinate maps $\bar{f}_i(\bar{\mathbf{x}}, \bar{x}_i, \mathrm{st})$ and
$\bar{f}_i^{-1}(\bar{\mathbf{x}}, \bar{z}_i, \mathrm{st})$ that thread a LIFO `UBCSState` and
depend on $\bar{\mathbf{x}}$ strictly through preceding coordinates $j < i$. Invertibility laws
relating `forwardCoord` and `inverseCoord` are imposed externally. -/
@[ext]
structure AutoregressiveUbcsFlowLayer (m : ℕ) where
  /-- Forward UBCS-coupled coordinate map $\bar{f}_i(\bar{\mathbf{x}}, \bar{x}_i, \mathrm{st}) =
  (\bar{z}_i, \mathrm{st}')$. -/
  forwardCoord : Fin m → (Fin m → ℝ) → ℝ → UBCSState → ℝ × UBCSState
  /-- Inverse UBCS-coupled coordinate map $\bar{f}_i^{-1}(\bar{\mathbf{x}}, \bar{z}_i, \mathrm{st})
  = (\bar{x}_i, \mathrm{st}')$. -/
  inverseCoord : Fin m → (Fin m → ℝ) → ℝ → UBCSState → ℝ × UBCSState
  /-- Causal autoregressive masking of the forward UBCS-coupled coordinate map. -/
  forward_masked :
    ∀ (i : Fin m) (x x' : Fin m → ℝ) (u : ℝ) (st : UBCSState),
      (∀ j : Fin m, j < i → x j = x' j) →
      forwardCoord i x u st = forwardCoord i x' u st
  /-- Causal autoregressive masking of the inverse UBCS-coupled coordinate map. -/
  inverse_masked :
    ∀ (i : Fin m) (x x' : Fin m → ℝ) (v : ℝ) (st : UBCSState),
      (∀ j : Fin m, j < i → x j = x' j) →
      inverseCoord i x v st = inverseCoord i x' v st

/-- Canonical identity instance for `AutoregressiveUbcsFlowLayer m`. -/
instance instInhabitedAutoregressiveUbcsFlowLayer (m : ℕ) :
    Inhabited (AutoregressiveUbcsFlowLayer m) :=
  ⟨{ forwardCoord := fun _ _ u st ↦ (u, st)
     inverseCoord := fun _ _ v st ↦ (v, st)
     forward_masked := fun _ _ _ _ _ _ ↦ rfl
     inverse_masked := fun _ _ _ _ _ _ ↦ rfl }⟩

end PaperLib.Statistics
