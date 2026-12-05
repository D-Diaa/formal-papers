module

public import PaperLib.RingTheory.LaurentSeries.PolarDecomposition
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.RingTheory.LaurentSeries.Derivative

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Coprime.Basic

/-!
# Continued Fractions, Non-Archimedean Valuation, and Lagrange Constants in $K((z^{-1}))$

This module develops the theory of formal Laurent series at infinity $K((z^{-1}))$ over an arbitrary
field $K$ (modeled canonically on `LaurentSeries K = HahnSeries ℤ K`, where `single (-1) 1` plays
the role of $z$ and `single 1 1` plays the role of $z^{-1}$), including:

1. **Embedding at infinity $K[z] \hookrightarrow K(z) \hookrightarrow K((z^{-1}))$**: `polyAtInf`,
   `polyPartAtInf`, and `ratFuncAtInf`.
2. **Derivation $d/dz$ at infinity**: `derivAtInf`, via `TauCeti.laurentSeriesDerivation K`.
3. **Non-Archimedean absolute value and fractional distance**: `infAbs` and `infFracAbs`.
4. **Regular continued fractions $[a_0; a_1, a_2, \dots]$**: `cfStepMat`, `cfMat`, `cfNum`, `cfDen`,
   `cfConv`, `cfLimit`, irrationality, best-approximation bounds, and exact `lagrangeConst` values.
5. **Non-vacuity concrete witness**: over `ZMod 2`, $[0; z, z, \dots]$ satisfies $\xi^2 + z\xi = 1$
   and has Lagrange constant $1/2$ at base $q = 2$.

## Main declarations

- `LaurentSeries.polyAtInf`, `LaurentSeries.polyPartAtInf`, `LaurentSeries.ratFuncAtInf`
- `LaurentSeries.derivAtInf`, `LaurentSeries.derivAtInf_polyAtInf`,
  `LaurentSeries.derivAtInf_sq_of_charTwo`, `LaurentSeries.derivAtInf_inv`,
  `LaurentSeries.derivAtInf_div`
- `LaurentSeries.infAbs`, `LaurentSeries.infFracAbs`, `LaurentSeries.infAbs_add_le_max`,
  `LaurentSeries.infAbs_add_eq_max_of_ne`, `LaurentSeries.infFracAbs_le_infAbs_sub_polyAtInf`
- `LaurentSeries.cfStepMat`, `LaurentSeries.cfMat`, `LaurentSeries.cfNum`, `LaurentSeries.cfDen`,
  `LaurentSeries.cfConv`, `LaurentSeries.cfLimit`, `LaurentSeries.cfLimit_eq_add_inv_shift`,
  `LaurentSeries.cfLimit_not_mem_range_ratFuncAtInf`
- `LaurentSeries.infFracAbs_mul_cfLimit_ge_of_natDegree_lt`,
  `LaurentSeries.infAbs_mul_infFracAbs_cfLimit_ge`, `LaurentSeries.lagrangeConst`,
  `LaurentSeries.lagrangeConst_cfLimit_of_bounded`,
  `LaurentSeries.lagrangeConst_cfLimit_eq_zero_of_unbounded`,
  `LaurentSeries.lagrangeConst_eq_zero_of_tendsto`
- `LaurentSeries.cfLimit_zmodTwo_X_sq_add_mul`, `LaurentSeries.lagrangeConst_zmodTwo_X`
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries Polynomial Matrix

namespace LaurentSeries

section EmbeddingAtInf

variable {K : Type*} [Field K]

/-- Embedding of polynomials $K[z] \hookrightarrow K((z^{-1}))$ sending $z \mapsto X^{-1}$. -/
noncomputable def polyAtInf : Polynomial K →ₐ[K] LaurentSeries K :=
  Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K))

/-- Definitional unfolding of `polyAtInf`. -/
lemma polyAtInf_def :
    (polyAtInf (K := K)) = Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : K)) := rfl

@[simp, grind =]
theorem polyAtInf_X : polyAtInf (Polynomial.X : Polynomial K) = HahnSeries.single (-1 : ℤ) 1 := by
  rw [polyAtInf_def, Polynomial.aeval_X]

@[simp, grind =] theorem polyAtInf_C (c : K) : polyAtInf (Polynomial.C c) = HahnSeries.C c := by
  rw [polyAtInf_def, Polynomial.aeval_C, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

@[simp, grind =] theorem polyAtInf_monomial (n : ℕ) (c : K) :
    polyAtInf (Polynomial.monomial n c) = HahnSeries.single (-(n : ℤ)) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyAtInf_C, polyAtInf_X,
    HahnSeries.single_pow, one_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
    zero_add, mul_one, nsmul_eq_mul, mul_neg_one]

@[simp, grind =] theorem coeff_polyAtInf (P : Polynomial K) (k : ℤ) :
    (polyAtInf P).coeff k = if k ≤ 0 then P.coeff (-k).toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq]
    split_ifs <;> simp only [Polynomial.coeff_add, add_zero]
  | monomial n c =>
    rw [polyAtInf_monomial, coeff_single]
    by_cases hk : k = -(n : ℤ)
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left (by omega), show (-(-(n : ℤ))).toNat = n by omega,
        Polynomial.coeff_monomial_same]
    · rw [ite_eq_right hk]
      split_ifs with hle
      · symm; exact Polynomial.coeff_monomial_of_ne c (by omega)
      · rfl

@[grind =] theorem coeff_polyAtInf_neg (P : Polynomial K) (n : ℕ) :
    (polyAtInf P).coeff (-(n : ℤ)) = P.coeff n := by
  rw [coeff_polyAtInf, ite_eq_left (by omega), show (-(-(n : ℤ))).toNat = n by omega]

theorem coeff_polyAtInf_of_pos (P : Polynomial K) {n : ℤ} (hn : 0 < n) :
    (polyAtInf P).coeff n = 0 := by
  rw [coeff_polyAtInf, ite_eq_right (not_le.mpr hn)]

/-- The polynomial embedding `polyAtInf : K[z] →ₐ[K] K((z⁻¹))` is injective. -/
theorem polyAtInf_injective : Function.Injective (polyAtInf (K := K)) := by
  intro P Q h
  ext n
  simpa only [coeff_polyAtInf_neg] using
    congrArg (fun f : LaurentSeries K ↦ f.coeff (-(n : ℤ))) h

@[simp] theorem polyAtInf_eq_zero_iff {P : Polynomial K} : polyAtInf P = 0 ↔ P = 0 :=
  ⟨fun h ↦ polyAtInf_injective (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩

/-- For any nonzero polynomial $P \in K[z]$, the order of `polyAtInf P` is $-\deg P$. -/
theorem order_polyAtInf {P : Polynomial K} (hP : P ≠ 0) :
    (polyAtInf P).order = -(P.natDegree : ℤ) := by
  have hne : polyAtInf P ≠ 0 := mt polyAtInf_eq_zero_iff.mp hP
  have htop : (polyAtInf P).orderTop = (-(P.natDegree : ℤ) : ℤ) := by
    refine HahnSeries.orderTop_eq_of_le ?_ fun k hk ↦ ?_
    · rw [mem_support, coeff_polyAtInf_neg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP
    · rw [mem_support, coeff_polyAtInf] at hk
      split_ifs at hk with hle
      · have hdeg : (-k).toNat ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hk
        omega
      · exact (hk rfl).elim
  exact WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans htop)

@[simp, grind =] theorem tailCutoffProj_polyAtInf (P : Polynomial K) :
    tailCutoffProj K 1 (polyAtInf P) = 0 := by
  ext n; rw [coeff_tailCutoffProj, coeff_zero]
  split_ifs with hn
  · exact coeff_polyAtInf_of_pos P (by omega)
  · rfl

@[simp, grind =] theorem polarCutoffProj_polyAtInf (P : Polynomial K) :
    polarCutoffProj K 1 (polyAtInf P) = polyAtInf P := by
  have h := polarCutoffProj_add_tailCutoffProj_apply K 1 (polyAtInf P)
  rwa [tailCutoffProj_polyAtInf, add_zero] at h

/-- Polynomial-part extraction map $K((z^{-1})) \to K[z]$ retaining the coefficients at
nonpositive powers of $X$ (nonnegative powers of $z$). -/
noncomputable def polyPartAtInf (f : LaurentSeries K) : Polynomial K :=
  Polynomial.C (f.coeff 0) + Polynomial.X * polarToPolyLinearMap K f

/-- Definitional formula for `polyPartAtInf`. -/
lemma polyPartAtInf_def (f : LaurentSeries K) :
    polyPartAtInf f = Polynomial.C (f.coeff 0) + Polynomial.X * polarToPolyLinearMap K f := rfl

@[simp, grind =] theorem coeff_polyPartAtInf (f : LaurentSeries K) (n : ℕ) :
    (polyPartAtInf f).coeff n = f.coeff (-(n : ℤ)) := by
  rw [polyPartAtInf_def, Polynomial.coeff_add, Polynomial.coeff_C]
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), zero_add, Polynomial.coeff_X_mul,
      coeff_polarToPolyLinearMap]
    congr 1; omega

@[simp, grind =]
theorem polyPartAtInf_zero : polyPartAtInf (0 : LaurentSeries K) = 0 := by ext n; simp

@[simp, grind =] theorem polyPartAtInf_add (f g : LaurentSeries K) :
    polyPartAtInf (f + g) = polyPartAtInf f + polyPartAtInf g := by ext n; simp

@[simp, grind =] theorem polyPartAtInf_neg (f : LaurentSeries K) :
    polyPartAtInf (-f) = -polyPartAtInf f := by ext n; simp

@[simp, grind =] theorem polyPartAtInf_sub (f g : LaurentSeries K) :
    polyPartAtInf (f - g) = polyPartAtInf f - polyPartAtInf g := by ext n; simp

@[simp, grind =] theorem polyPartAtInf_smul (c : K) (f : LaurentSeries K) :
    polyPartAtInf (c • f) = c • polyPartAtInf f := by ext n; simp

@[simp, grind =] theorem polyAtInf_polyPartAtInf (f : LaurentSeries K) :
    polyAtInf (polyPartAtInf f) = polarCutoffProj K 1 f := by
  ext k; rw [coeff_polyAtInf, coeff_polarCutoffProj]
  split_ifs with h1 h2 h2
  · rw [coeff_polyPartAtInf]; congr 1; omega
  · omega
  · omega
  · rfl

@[simp, grind =]
theorem polyPartAtInf_polyAtInf (P : Polynomial K) : polyPartAtInf (polyAtInf P) = P := by
  ext n; simp

@[simp, grind =] theorem polyPartAtInf_tailCutoffProj (f : LaurentSeries K) :
    polyPartAtInf (tailCutoffProj K 1 f) = 0 := by
  ext n; rw [coeff_polyPartAtInf, coeff_tailCutoffProj, ite_eq_right (by omega),
    Polynomial.coeff_zero]

/-- Every nonzero polynomial maps to a non-zero-divisor in $K((z^{-1}))$ under `polyAtInf`. -/
theorem polyAtInf_nonZeroDivisors :
    nonZeroDivisors (Polynomial K) ≤
      (nonZeroDivisors (LaurentSeries K)).comap (polyAtInf (K := K)).toRingHom := by
  intro P hP
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hP
  exact mt polyAtInf_eq_zero_iff.mp hP

/-- Embedding of rational functions $K(z) \hookrightarrow K((z^{-1}))$ extending `polyAtInf`. -/
noncomputable def ratFuncAtInf : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom (polyAtInf (K := K)).toRingHom polyAtInf_nonZeroDivisors

/-- Definitional unfolding of `ratFuncAtInf`. -/
lemma ratFuncAtInf_def :
    (ratFuncAtInf (K := K)) =
      RatFunc.liftRingHom (polyAtInf (K := K)).toRingHom polyAtInf_nonZeroDivisors := rfl

@[simp, grind =] theorem ratFuncAtInf_algebraMap (P : Polynomial K) :
    ratFuncAtInf (algebraMap (Polynomial K) (RatFunc K) P) = polyAtInf P :=
  RatFunc.liftRingHom_algebraMap _ _ P

theorem ratFuncAtInf_div (P Q : Polynomial K) :
    ratFuncAtInf (algebraMap (Polynomial K) (RatFunc K) P /
      algebraMap (Polynomial K) (RatFunc K) Q) = polyAtInf P / polyAtInf Q := by
  rw [map_div₀, ratFuncAtInf_algebraMap, ratFuncAtInf_algebraMap]

/-- The rational-function embedding `ratFuncAtInf : K(z) →+* K((z⁻¹))` is injective. -/
theorem ratFuncAtInf_injective : Function.Injective (ratFuncAtInf (K := K)) :=
  (ratFuncAtInf (K := K)).injective

end EmbeddingAtInf

section DerivationAtInf

variable {K : Type*} [Field K]

/-- The derivation $d/dz$ on $K((z^{-1}))$, equal to $-X^2 \, d/dX$ in the uniformizer
$X = z^{-1}$. -/
noncomputable def derivAtInf : Derivation K (LaurentSeries K) (LaurentSeries K) :=
  (-HahnSeries.single (2 : ℤ) (1 : K)) • TauCeti.laurentSeriesDerivation K

/-- Definitional unfolding of `derivAtInf`. -/
lemma derivAtInf_def :
    (derivAtInf (K := K)) =
      (-HahnSeries.single (2 : ℤ) (1 : K)) • TauCeti.laurentSeriesDerivation K := rfl

theorem derivAtInf_apply (f : LaurentSeries K) :
    derivAtInf f = -(HahnSeries.single (2 : ℤ) (1 : K) * LaurentSeries.derivative K f) := by
  rw [derivAtInf_def, _root_.smul_apply, smul_eq_mul, TauCeti.laurentSeriesDerivation_apply,
    neg_mul]

@[simp, grind =] theorem coeff_derivAtInf (f : LaurentSeries K) (n : ℤ) :
    (derivAtInf f).coeff n = -((n - 1) • f.coeff (n - 1)) := by
  rw [derivAtInf_apply, coeff_neg, coeff_single_mul, one_mul, coeff_derivative]
  rw [show n - 2 + 1 = n - 1 by omega]

/-- On embedded polynomials $K[z] \hookrightarrow K((z^{-1}))$, `derivAtInf` coincides with the
formal polynomial derivative $d/dz$. -/
@[simp, grind =] theorem derivAtInf_polyAtInf (P : Polynomial K) :
    derivAtInf (polyAtInf P) = polyAtInf P.derivative := by
  ext n
  rw [coeff_derivAtInf, coeff_polyAtInf, coeff_polyAtInf]
  by_cases hn : n ≤ 0
  · rw [ite_eq_left hn, ite_eq_left (by omega), Polynomial.coeff_derivative]
    have hm : (-(n - 1)).toNat = (-n).toNat + 1 := by omega
    rw [hm, ← neg_smul, show -(n - 1) = (((-n).toNat + 1 : ℕ) : ℤ) by omega, natCast_zsmul,
      nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one]
  · rw [ite_eq_right hn]
    by_cases hn1 : n - 1 ≤ 0
    · have h1 : n = 1 := by omega
      subst h1; simp
    · rw [ite_eq_right hn1, smul_zero, neg_zero]

/-- In characteristic $2$, the $d/dz$-derivative of every square vanishes. -/
theorem derivAtInf_sq_of_charTwo [CharP K 2] (f : LaurentSeries K) :
    derivAtInf (f ^ 2) = 0 := by
  have h2 : (2 : LaurentSeries K) = 0 := by
    rw [← map_ofNat (algebraMap K (LaurentSeries K)) 2]
    simpa using congrArg (algebraMap K (LaurentSeries K)) (CharP.cast_eq_zero K 2)
  rw [sq, derivAtInf.leibniz f f, smul_eq_mul, ← two_mul, h2, zero_mul]

/-- Inverse rule for $d/dz$: $(f^{-1})' = -(f^{-1})^2 f'$. -/
theorem derivAtInf_inv (f : LaurentSeries K) :
    derivAtInf f⁻¹ = -(f⁻¹ ^ 2 * derivAtInf f) := by
  rw [derivAtInf_apply, derivAtInf_apply, derivative_inv]; ring

/-- Quotient rule for $d/dz$: $(f / g)' = (f' g - f g') / g^2$. -/
theorem derivAtInf_div (f g : LaurentSeries K) :
    derivAtInf (f / g) = (derivAtInf f * g - f * derivAtInf g) / g ^ 2 := by
  rw [derivAtInf_apply, derivAtInf_apply, derivAtInf_apply, derivative_div]; ring

end DerivationAtInf

section InfAbs

variable {K : Type*} [Field K]

/-- Non-Archimedean absolute value $|f|_q = q^{-\mathrm{ord}(f)}$ (and $|0|_q = 0$) on
$K((z^{-1}))$ for a real base $q > 1$. -/
noncomputable def infAbs (q : ℝ) (f : LaurentSeries K) : ℝ := by
  classical exact if f = 0 then 0 else q ^ (-f.order)

/-- Definitional formula for `infAbs`. -/
lemma infAbs_def (q : ℝ) (f : LaurentSeries K) :
    infAbs q f = @ite ℝ (f = 0) (Classical.propDecidable _) 0 (q ^ (-f.order)) := rfl

@[simp, grind =] theorem infAbs_zero (q : ℝ) : infAbs q (0 : LaurentSeries K) = 0 := by
  classical rw [infAbs_def, ite_eq_left rfl]

theorem infAbs_of_ne_zero {q : ℝ} {f : LaurentSeries K} (hf : f ≠ 0) :
    infAbs q f = q ^ (-f.order) := by
  classical rw [infAbs_def, ite_eq_right hf]

theorem infAbs_nonneg {q : ℝ} (hq : 1 < q) (f : LaurentSeries K) : 0 ≤ infAbs q f := by
  by_cases hf : f = 0
  · rw [hf, infAbs_zero]
  · rw [infAbs_of_ne_zero hf]; exact zpow_nonneg (by linarith) _

theorem infAbs_pos_of_ne_zero {q : ℝ} (hq : 1 < q) {f : LaurentSeries K} (hf : f ≠ 0) :
    0 < infAbs q f := by
  rw [infAbs_of_ne_zero hf]; exact zpow_pos (by linarith) _

@[simp] theorem infAbs_eq_zero_iff {q : ℝ} (hq : 1 < q) {f : LaurentSeries K} :
    infAbs q f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by_contra fun hf ↦ (infAbs_pos_of_ne_zero hq hf).ne' h, fun h ↦ h ▸ infAbs_zero q⟩

@[simp] theorem infAbs_pos_iff {q : ℝ} (hq : 1 < q) {f : LaurentSeries K} :
    0 < infAbs q f ↔ f ≠ 0 :=
  ⟨fun h hf ↦ by simp [hf] at h, infAbs_pos_of_ne_zero hq⟩

@[simp, grind =] theorem infAbs_one (q : ℝ) : infAbs q (1 : LaurentSeries K) = 1 := by
  rw [infAbs_of_ne_zero one_ne_zero, HahnSeries.order_one, neg_zero, zpow_zero]

@[simp, grind =] theorem infAbs_neg (q : ℝ) (f : LaurentSeries K) : infAbs q (-f) = infAbs q f := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [infAbs_of_ne_zero (neg_ne_zero.mpr hf), infAbs_of_ne_zero hf, HahnSeries.order_neg]

private theorem order_mul_field {f g : LaurentSeries K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).order = f.order + g.order :=
  HahnSeries.order_mul_of_ne_zero
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hf) (HahnSeries.leadingCoeff_ne_zero.mpr hg))

@[simp, grind =] theorem infAbs_mul {q : ℝ} (hq : 1 < q) (f g : LaurentSeries K) :
    infAbs q (f * g) = infAbs q f * infAbs q g := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  rw [infAbs_of_ne_zero (mul_ne_zero hf hg), infAbs_of_ne_zero hf, infAbs_of_ne_zero hg,
    order_mul_field hf hg, neg_add, zpow_add₀ (by linarith)]

@[simp, grind =] theorem infAbs_pow {q : ℝ} (hq : 1 < q) (f : LaurentSeries K) (n : ℕ) :
    infAbs q (f ^ n) = infAbs q f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, infAbs_mul hq, ih]

@[simp, grind =] theorem infAbs_inv {q : ℝ} (hq : 1 < q) (f : LaurentSeries K) :
    infAbs q f⁻¹ = (infAbs q f)⁻¹ := by
  by_cases hf : f = 0
  · simp [hf]
  exact eq_inv_of_mul_eq_one_right (by rw [← infAbs_mul hq, mul_inv_cancel₀ hf, infAbs_one])

@[simp, grind =] theorem infAbs_div {q : ℝ} (hq : 1 < q) (f g : LaurentSeries K) :
    infAbs q (f / g) = infAbs q f / infAbs q g := by
  rw [div_eq_mul_inv, div_eq_mul_inv, infAbs_mul hq, infAbs_inv hq]

theorem infAbs_single {q : ℝ} {n : ℤ} {c : K} (hc : c ≠ 0) :
    infAbs q (HahnSeries.single n c) = q ^ (-n) := by
  rw [infAbs_of_ne_zero (by simpa), HahnSeries.order_single hc]

theorem infAbs_polyAtInf {q : ℝ} {P : Polynomial K} (hP : P ≠ 0) :
    infAbs q (polyAtInf P) = q ^ (P.natDegree : ℕ) := by
  rw [infAbs_of_ne_zero (mt polyAtInf_eq_zero_iff.mp hP), order_polyAtInf hP, neg_neg, zpow_natCast]

theorem infAbs_le_zpow_iff {q : ℝ} (hq : 1 < q) {f : LaurentSeries K} {m : ℤ} :
    infAbs q f ≤ q ^ m ↔ ∀ k < -m, f.coeff k = 0 := by
  by_cases hf : f = 0
  · subst hf; simp [zpow_nonneg (by linarith : 0 ≤ q)]
  · rw [infAbs_of_ne_zero hf, zpow_le_zpow_iff_right₀ hq]
    refine ⟨fun h k hk ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega), fun h ↦ ?_⟩
    have hle : -m ≤ f.order := by_contra fun hlt ↦
      (HahnSeries.coeff_order_eq_zero.not.mpr hf) (h f.order (not_le.mp hlt))
    omega

theorem infAbs_lt_zpow_iff {q : ℝ} (hq : 1 < q) {f : LaurentSeries K} {m : ℤ} :
    infAbs q f < q ^ m ↔ ∀ k ≤ -m, f.coeff k = 0 := by
  by_cases hf : f = 0
  · subst hf; simp [zpow_pos (by linarith : 0 < q)]
  · rw [infAbs_of_ne_zero hf, zpow_lt_zpow_iff_right₀ hq]
    refine ⟨fun h k hk ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega), fun h ↦ ?_⟩
    have hlt : -m < f.order := by_contra fun hle ↦
      (HahnSeries.coeff_order_eq_zero.not.mpr hf) (h f.order (not_lt.mp hle))
    omega

/-- Ultrametric triangle inequality $|f + g|_q \le \max(|f|_q, |g|_q)$. -/
theorem infAbs_add_le_max {q : ℝ} (hq : 1 < q) (f g : LaurentSeries K) :
    infAbs q (f + g) ≤ max (infAbs q f) (infAbs q g) := by
  by_cases hf : f = 0
  · simp [hf, infAbs_nonneg hq]
  by_cases hg : g = 0
  · simp [hg, infAbs_nonneg hq]
  by_cases hfg : f + g = 0
  · rw [hfg, infAbs_zero]; exact le_trans (infAbs_nonneg hq f) (le_max_left _ _)
  rw [infAbs_of_ne_zero hf, infAbs_of_ne_zero hg, infAbs_of_ne_zero hfg]
  have hord : min f.order g.order ≤ (f + g).order := by
    by_contra hlt
    have hlt' : (f + g).order < min f.order g.order := not_le.mp hlt
    have h1 : f.coeff (f + g).order = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt' (min_le_left _ _))
    have h2 : g.coeff (f + g).order = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt' (min_le_right _ _))
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hfg) (by rw [coeff_add, h1, h2, add_zero])
  rcases le_total f.order g.order with hle | hle
  · rw [min_eq_left hle] at hord
    exact le_trans ((zpow_le_zpow_iff_right₀ hq).mpr (by omega)) (le_max_left _ _)
  · rw [min_eq_right hle] at hord
    exact le_trans ((zpow_le_zpow_iff_right₀ hq).mpr (by omega)) (le_max_right _ _)

theorem infAbs_sub_le_max {q : ℝ} (hq : 1 < q) (f g : LaurentSeries K) :
    infAbs q (f - g) ≤ max (infAbs q f) (infAbs q g) := by
  rw [sub_eq_add_neg, ← infAbs_neg q g]; exact infAbs_add_le_max hq f (-g)

/-- Strict ultrametric equality: if $|f|_q \ne |g|_q$, then $|f + g|_q = \max(|f|_q, |g|_q)$. -/
theorem infAbs_add_eq_max_of_ne {q : ℝ} (hq : 1 < q) {f g : LaurentSeries K}
    (hne : infAbs q f ≠ infAbs q g) :
    infAbs q (f + g) = max (infAbs q f) (infAbs q g) := by
  refine le_antisymm (infAbs_add_le_max hq f g) ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le]
    have h1 : infAbs q g ≤ max (infAbs q (f + g)) (infAbs q f) := by
      have h := infAbs_sub_le_max hq (f + g) f
      rwa [add_sub_cancel_left] at h
    rcases max_cases (infAbs q (f + g)) (infAbs q f) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith
  · rw [max_eq_left hgt.le]
    have h1 : infAbs q f ≤ max (infAbs q (f + g)) (infAbs q g) := by
      have h := infAbs_sub_le_max hq (f + g) g
      rwa [add_sub_cancel_right] at h
    rcases max_cases (infAbs q (f + g)) (infAbs q g) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith

/-- Fractional distance $\|f\|_q = |\pi_{\ge 1}(f)|_q$ from $f \in K((z^{-1}))$ to $K[z]$. -/
noncomputable def infFracAbs (q : ℝ) (f : LaurentSeries K) : ℝ :=
  infAbs q (tailCutoffProj K 1 f)

/-- Definitional formula for `infFracAbs`. -/
lemma infFracAbs_def (q : ℝ) (f : LaurentSeries K) :
    infFracAbs q f = infAbs q (tailCutoffProj K 1 f) := rfl

@[simp, grind =] theorem infFracAbs_zero (q : ℝ) : infFracAbs q (0 : LaurentSeries K) = 0 := by
  rw [infFracAbs_def, map_zero, infAbs_zero]

theorem infFracAbs_nonneg {q : ℝ} (hq : 1 < q) (f : LaurentSeries K) : 0 ≤ infFracAbs q f :=
  infAbs_nonneg hq _

@[simp, grind =]
theorem infFracAbs_neg (q : ℝ) (f : LaurentSeries K) : infFracAbs q (-f) = infFracAbs q f := by
  rw [infFracAbs_def, map_neg, infAbs_neg, infFracAbs_def]

theorem infFracAbs_lt_one {q : ℝ} (hq : 1 < q) (f : LaurentSeries K) : infFracAbs q f < 1 := by
  rw [infFracAbs_def, show (1 : ℝ) = q ^ (0 : ℤ) by rw [zpow_zero], infAbs_lt_zpow_iff hq]
  intro k hk; exact coeff_tailCutoffProj_of_lt (by omega) f

@[simp, grind =]
theorem infFracAbs_polyAtInf (q : ℝ) (P : Polynomial K) : infFracAbs q (polyAtInf P) = 0 := by
  rw [infFracAbs_def, tailCutoffProj_polyAtInf, infAbs_zero]

@[simp, grind =] theorem infFracAbs_add_polyAtInf (q : ℝ) (f : LaurentSeries K) (P : Polynomial K) :
    infFracAbs q (f + polyAtInf P) = infFracAbs q f := by
  rw [infFracAbs_def, map_add, tailCutoffProj_polyAtInf, add_zero, infFracAbs_def]

@[simp, grind =] theorem infFracAbs_sub_polyAtInf (q : ℝ) (f : LaurentSeries K) (P : Polynomial K) :
    infFracAbs q (f - polyAtInf P) = infFracAbs q f := by
  rw [sub_eq_add_neg, ← map_neg, infFracAbs_add_polyAtInf]

theorem infFracAbs_eq_infAbs_sub_polyPartAtInf (q : ℝ) (f : LaurentSeries K) :
    infFracAbs q f = infAbs q (f - polyAtInf (polyPartAtInf f)) := by
  rw [infFracAbs_def, polyAtInf_polyPartAtInf]
  have hsub : f - polarCutoffProj K 1 f = tailCutoffProj K 1 f := by
    have h := polarCutoffProj_add_tailCutoffProj_apply K 1 f
    exact sub_eq_of_eq_add' h.symm
  rw [hsub]

/-- Minimality of the polynomial part: $\|f\|_q \le |f - P|_q$ for every $P \in K[z]$. -/
theorem infFracAbs_le_infAbs_sub_polyAtInf {q : ℝ} (hq : 1 < q) (f : LaurentSeries K)
    (P : Polynomial K) : infFracAbs q f ≤ infAbs q (f - polyAtInf P) := by
  have htail : tailCutoffProj K 1 (f - polyAtInf P) = tailCutoffProj K 1 f := by
    rw [map_sub, tailCutoffProj_polyAtInf, sub_zero]
  rw [infFracAbs_def, ← htail]
  by_cases h0 : tailCutoffProj K 1 (f - polyAtInf P) = 0
  · rw [h0, infAbs_zero]; exact infAbs_nonneg hq _
  by_cases h1 : f - polyAtInf P = 0
  · rw [h1, map_zero] at h0; exact (h0 rfl).elim
  rw [infAbs_of_ne_zero h0, infAbs_of_ne_zero h1, zpow_le_zpow_iff_right₀ hq]
  have hord : (f - polyAtInf P).order ≤ (tailCutoffProj K 1 (f - polyAtInf P)).order := by
    apply HahnSeries.order_le_of_coeff_ne_zero
    have hc := HahnSeries.coeff_order_eq_zero.not.mpr h0
    rw [coeff_tailCutoffProj] at hc
    split_ifs at hc with hle
    · exact hc
    · exact (hc rfl).elim
  omega

theorem infFracAbs_add_le_max {q : ℝ} (hq : 1 < q) (f g : LaurentSeries K) :
    infFracAbs q (f + g) ≤ max (infFracAbs q f) (infFracAbs q g) := by
  rw [infFracAbs_def, map_add]; exact infAbs_add_le_max hq _ _

theorem infFracAbs_eq_infAbs_of_lt_one {q : ℝ} (hq : 1 < q) {f : LaurentSeries K}
    (hf : infAbs q f < 1) : infFracAbs q f = infAbs q f := by
  rw [show (1 : ℝ) = q ^ (0 : ℤ) by rw [zpow_zero], infAbs_lt_zpow_iff hq] at hf
  have htail : tailCutoffProj K 1 f = f := by
    ext k; rw [coeff_tailCutoffProj]
    split_ifs with hk
    · rfl
    · exact (hf k (by omega)).symm
  rw [infFracAbs_def, htail]

end InfAbs

section ContinuedFraction

variable {K : Type*} [Field K]

/-- Step matrix $\begin{pmatrix} p & 1 \\ 1 & 0 \end{pmatrix} \in M_2(K[z])$ for a partial
quotient $p \in K[z]$. -/
noncomputable def cfStepMat (p : Polynomial K) : Matrix (Fin 2) (Fin 2) (Polynomial K) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => p
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

@[simp, grind =] theorem cfStepMat_00 (p : Polynomial K) : cfStepMat p 0 0 = p := rfl

@[simp, grind =] theorem cfStepMat_01 (p : Polynomial K) : cfStepMat p 0 1 = 1 := rfl

@[simp, grind =] theorem cfStepMat_10 (p : Polynomial K) : cfStepMat p 1 0 = 1 := rfl

@[simp, grind =] theorem cfStepMat_11 (p : Polynomial K) : cfStepMat p 1 1 = 0 := rfl

/-- Determinant of the step matrix $\det \begin{pmatrix} p & 1 \\ 1 & 0 \end{pmatrix} = -1$. -/
@[simp, grind =] theorem det_cfStepMat (p : Polynomial K) : (cfStepMat p).det = -1 := by
  rw [Matrix.det_fin_two]; simp

/-- Cumulative convergent matrix
$M_n = \prod_{k=0}^n \begin{pmatrix} a_k & 1 \\ 1 & 0 \end{pmatrix}$ for $a : \mathbb{N} \to K[z]$.
-/
noncomputable def cfMat (a : ℕ → Polynomial K) : ℕ → Matrix (Fin 2) (Fin 2) (Polynomial K)
  | 0 => cfStepMat (a 0)
  | n + 1 => cfMat a n * cfStepMat (a (n + 1))

@[simp, grind =] theorem cfMat_zero (a : ℕ → Polynomial K) : cfMat a 0 = cfStepMat (a 0) := rfl

@[simp, grind =] theorem cfMat_succ (a : ℕ → Polynomial K) (n : ℕ) :
    cfMat a (n + 1) = cfMat a n * cfStepMat (a (n + 1)) := rfl

/-- The $n$-th convergent numerator $p_n = (M_n)_{0, 0} \in K[z]$. -/
noncomputable def cfNum (a : ℕ → Polynomial K) (n : ℕ) : Polynomial K := cfMat a n 0 0

/-- The $n$-th convergent denominator $q_n = (M_n)_{1, 0} \in K[z]$. -/
noncomputable def cfDen (a : ℕ → Polynomial K) (n : ℕ) : Polynomial K := cfMat a n 1 0

/-- Definitional formula for `cfNum`. -/
lemma cfNum_def (a : ℕ → Polynomial K) (n : ℕ) : cfNum a n = cfMat a n 0 0 := rfl

/-- Definitional formula for `cfDen`. -/
lemma cfDen_def (a : ℕ → Polynomial K) (n : ℕ) : cfDen a n = cfMat a n 1 0 := rfl

@[simp, grind =]
theorem cfMat_01 (a : ℕ → Polynomial K) (n : ℕ) : cfMat a (n + 1) 0 1 = cfNum a n := by
  simp [cfMat_succ, Matrix.mul_apply, Fin.sum_univ_two, cfNum_def]

@[simp, grind =]
theorem cfMat_11 (a : ℕ → Polynomial K) (n : ℕ) : cfMat a (n + 1) 1 1 = cfDen a n := by
  simp [cfMat_succ, Matrix.mul_apply, Fin.sum_univ_two, cfDen_def]

@[simp, grind =] theorem cfNum_zero (a : ℕ → Polynomial K) : cfNum a 0 = a 0 := rfl

@[simp, grind =] theorem cfDen_zero (a : ℕ → Polynomial K) : cfDen a 0 = 1 := rfl

@[simp, grind =] theorem cfNum_one (a : ℕ → Polynomial K) : cfNum a 1 = a 0 * a 1 + 1 := by
  simp [cfNum_def, cfMat_succ, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem cfDen_one (a : ℕ → Polynomial K) : cfDen a 1 = a 1 := by
  simp [cfDen_def, cfMat_succ, Matrix.mul_apply, Fin.sum_univ_two]

theorem cfNum_add_two (a : ℕ → Polynomial K) (n : ℕ) :
    cfNum a (n + 2) = a (n + 2) * cfNum a (n + 1) + cfNum a n := by
  simp [cfNum_def, cfMat_succ, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem cfDen_add_two (a : ℕ → Polynomial K) (n : ℕ) :
    cfDen a (n + 2) = a (n + 2) * cfDen a (n + 1) + cfDen a n := by
  simp [cfDen_def, cfMat_succ, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Determinant identity $\det M_n = (-1)^{n+1}$. -/
@[simp, grind =] theorem det_cfMat (a : ℕ → Polynomial K) (n : ℕ) :
    (cfMat a n).det = (-1 : Polynomial K) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [cfMat_succ, Matrix.det_mul, ih, det_cfStepMat, ← pow_succ]

/-- Classical determinant identity $p_{n+1} q_n - p_n q_{n+1} = (-1)^n$. -/
theorem cfNum_succ_mul_cfDen_sub (a : ℕ → Polynomial K) (n : ℕ) :
    cfNum a (n + 1) * cfDen a n - cfNum a n * cfDen a (n + 1) = (-1 : Polynomial K) ^ n := by
  have h := det_cfMat a (n + 1)
  rw [Matrix.det_fin_two, cfMat_01, cfMat_11, ← cfNum_def, ← cfDen_def] at h
  rw [show (-1 : Polynomial K) ^ (n + 1 + 1) = (-1 : Polynomial K) ^ n by
    rw [pow_succ, pow_succ]; ring] at h
  simpa only [mul_comm (cfDen a (n + 1)) (cfNum a n)] using h

/-- Consecutive convergent numerators and denominators are coprime in $K[z]$. -/
theorem isCoprime_cfNum_cfDen (a : ℕ → Polynomial K) (n : ℕ) :
    IsCoprime (cfNum a n) (cfDen a n) := by
  cases n with
  | zero => rw [cfDen_zero]; exact isCoprime_one_right
  | succ m =>
    have h := cfNum_succ_mul_cfDen_sub a m
    refine ⟨(-1 : Polynomial K) ^ m * cfDen a m, -((-1 : Polynomial K) ^ m * cfNum a m), ?_⟩
    calc
      (-1 : Polynomial K) ^ m * cfDen a m * cfNum a (m + 1) +
          -((-1 : Polynomial K) ^ m * cfNum a m) * cfDen a (m + 1)
          = (-1 : Polynomial K) ^ m *
              (cfNum a (m + 1) * cfDen a m - cfNum a m * cfDen a (m + 1)) := by ring
      _ = (-1 : Polynomial K) ^ m * (-1 : Polynomial K) ^ m := by rw [h]
      _ = ((-1 : Polynomial K) * (-1)) ^ m := by rw [← mul_pow]
      _ = 1 := by norm_num

/-- Shift identity relating $M_{n+1}(a)$ to $M_n(\mathrm{shift}(a))$. -/
theorem cfMat_shift (a : ℕ → Polynomial K) (n : ℕ) :
    cfMat a (n + 1) = cfStepMat (a 0) * cfMat (fun k ↦ a (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cfMat_succ, ih, cfMat_succ, Matrix.mul_assoc]

theorem cfNum_shift (a : ℕ → Polynomial K) (n : ℕ) :
    cfNum a (n + 1) = a 0 * cfNum (fun k ↦ a (k + 1)) n + cfDen (fun k ↦ a (k + 1)) n := by
  rw [cfNum_def, cfMat_shift, Matrix.mul_apply, Fin.sum_univ_two]; simp [cfNum_def, cfDen_def]

theorem cfDen_shift (a : ℕ → Polynomial K) (n : ℕ) :
    cfDen a (n + 1) = cfNum (fun k ↦ a (k + 1)) n := by
  rw [cfDen_def, cfMat_shift, Matrix.mul_apply, Fin.sum_univ_two]; simp [cfNum_def]

section DegreeGrowth

variable {a : ℕ → Polynomial K}

private theorem cfDen_ne_zero_and_deg_step (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    cfDen a n ≠ 0 ∧ cfDen a (n + 1) ≠ 0 ∧
      (cfDen a (n + 1)).natDegree = (cfDen a n).natDegree + (a (n + 1)).natDegree := by
  induction n with
  | zero =>
    have ha1 : a 1 ≠ 0 := fun h0 ↦ by
      have := ha 1 le_rfl; rw [h0, Polynomial.natDegree_zero] at this; omega
    exact ⟨by simp, by simpa using ha1, by simp⟩
  | succ m ih =>
    rcases ih with ⟨_, hqm1, hdeg⟩
    have ham2_pos : 1 ≤ (a (m + 2)).natDegree := ha (m + 2) (by omega)
    have ham2_ne : a (m + 2) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at ham2_pos; omega
    have hmul_deg := Polynomial.natDegree_mul ham2_ne hqm1
    have hlt : (cfDen a m).natDegree < (a (m + 2) * cfDen a (m + 1)).natDegree := by
      have := ha (m + 1) (by omega); omega
    have hdeg_sum : (cfDen a (m + 2)).natDegree =
        (cfDen a (m + 1)).natDegree + (a (m + 2)).natDegree := by
      rw [cfDen_add_two, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hmul_deg, add_comm]
    have hne2 : cfDen a (m + 2) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hdeg_sum; omega
    exact ⟨hqm1, hne2, hdeg_sum⟩

/-- Under $\deg a_n \ge 1$ for $n \ge 1$, every convergent denominator $q_n$ is nonzero. -/
theorem cfDen_ne_zero (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) : cfDen a n ≠ 0 :=
  (cfDen_ne_zero_and_deg_step ha n).1

/-- Degree recursion $\deg q_{n+1} = \deg q_n + \deg a_{n+1}$ when $\deg a_k \ge 1$
for $k \ge 1$. -/
theorem natDegree_cfDen_succ (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    (cfDen a (n + 1)).natDegree = (cfDen a n).natDegree + (a (n + 1)).natDegree :=
  (cfDen_ne_zero_and_deg_step ha n).2.2

/-- Cumulative degree formula $\deg q_n = \sum_{k=1}^n \deg a_k$. -/
theorem natDegree_cfDen_eq_sum (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    (cfDen a n).natDegree = ∑ k ∈ Finset.range n, (a (k + 1)).natDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [natDegree_cfDen_succ ha n, ih, Finset.sum_range_succ]

/-- The degrees of the convergent denominators strictly increase with $n$. -/
theorem natDegree_cfDen_strictMono (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) :
    StrictMono (fun n ↦ (cfDen a n).natDegree) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [natDegree_cfDen_succ ha n]; have := ha (n + 1) (by omega); omega

/-- Linear lower bound $n \le \deg q_n$. -/
theorem natDegree_cfDen_ge (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    n ≤ (cfDen a n).natDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [natDegree_cfDen_succ ha n]; have := ha (n + 1) (by omega); omega

end DegreeGrowth

/-- The $n$-th convergent $p_n / q_n \in K((z^{-1}))$ of a continued fraction
$[a_0; a_1, \dots]$. -/
noncomputable def cfConv (a : ℕ → Polynomial K) (n : ℕ) : LaurentSeries K :=
  polyAtInf (cfNum a n) / polyAtInf (cfDen a n)

/-- Definitional formula for `cfConv`. -/
lemma cfConv_def (a : ℕ → Polynomial K) (n : ℕ) :
    cfConv a n = polyAtInf (cfNum a n) / polyAtInf (cfDen a n) := rfl

@[simp, grind =] theorem cfConv_zero (a : ℕ → Polynomial K) : cfConv a 0 = polyAtInf (a 0) := by
  rw [cfConv_def, cfNum_zero, cfDen_zero, map_one, div_one]

/-- Exact consecutive convergent difference:
$p_{n+1}/q_{n+1} - p_n/q_n = (-1)^n / (q_n q_{n+1})$. -/
theorem cfConv_succ_sub_cfConv {a : ℕ → Polynomial K} (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree)
    (n : ℕ) :
    cfConv a (n + 1) - cfConv a n =
      (-1 : LaurentSeries K) ^ n / (polyAtInf (cfDen a n) * polyAtInf (cfDen a (n + 1))) := by
  have hqn : polyAtInf (cfDen a n) ≠ 0 := mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha n)
  have hqn1 : polyAtInf (cfDen a (n + 1)) ≠ 0 :=
    mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha (n + 1))
  rw [cfConv_def, cfConv_def, div_sub_div _ _ hqn1 hqn]
  have hnum : polyAtInf (cfNum a (n + 1)) * polyAtInf (cfDen a n) -
      polyAtInf (cfDen a (n + 1)) * polyAtInf (cfNum a n) = (-1 : LaurentSeries K) ^ n := by
    rw [mul_comm (polyAtInf (cfDen a (n + 1))), ← map_mul, ← map_mul, ← map_sub,
      cfNum_succ_mul_cfDen_sub, map_pow, map_neg, map_one]
  rw [hnum, mul_comm (polyAtInf (cfDen a (n + 1)))]

theorem cfConv_succ_sub_cfConv_ne_zero {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    cfConv a (n + 1) - cfConv a n ≠ 0 := by
  rw [cfConv_succ_sub_cfConv ha n]
  exact div_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero (mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha n))
      (mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha (n + 1))))

/-- Order of consecutive convergent differences:
$\mathrm{ord}(p_{n+1}/q_{n+1} - p_n/q_n) = \deg q_n + \deg q_{n+1}$. -/
theorem order_cfConv_succ_sub_cfConv {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    (cfConv a (n + 1) - cfConv a n).order =
      ((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ) := by
  have hqn : polyAtInf (cfDen a n) ≠ 0 := mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha n)
  have hqn1 : polyAtInf (cfDen a (n + 1)) ≠ 0 :=
    mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha (n + 1))
  have hprod : polyAtInf (cfDen a n) * polyAtInf (cfDen a (n + 1)) ≠ 0 := mul_ne_zero hqn hqn1
  have hmul : (cfConv a (n + 1) - cfConv a n) *
      (polyAtInf (cfDen a n) * polyAtInf (cfDen a (n + 1))) = (-1 : LaurentSeries K) ^ n := by
    rw [cfConv_succ_sub_cfConv ha n, div_mul_cancel₀ _ hprod]
  have hord_rhs : ((-1 : LaurentSeries K) ^ n).order = 0 := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, pow_mul, neg_one_sq, one_pow, HahnSeries.order_one]
    · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, HahnSeries.order_neg,
        HahnSeries.order_one]
  have hord_lhs := order_mul_field (cfConv_succ_sub_cfConv_ne_zero ha n) hprod
  rw [hmul, hord_rhs, order_mul_field hqn hqn1, order_polyAtInf (cfDen_ne_zero ha n),
    order_polyAtInf (cfDen_ne_zero ha (n + 1))] at hord_lhs
  omega

private theorem coeff_cfConv_eq_of_le {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) {n m : ℕ} (hnm : n ≤ m) {k : ℤ}
    (hk : k < ((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ)) :
    (cfConv a m).coeff k = (cfConv a n).coeff k := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hstep : (cfConv a (m + 1) - cfConv a m).coeff k = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [order_cfConv_succ_sub_cfConv ha m]
      have h1 := (natDegree_cfDen_strictMono ha).monotone hnm
      have h2 := (natDegree_cfDen_strictMono ha).monotone (Nat.add_le_add_right hnm 1)
      omega
    rw [coeff_sub, sub_eq_zero] at hstep; exact hstep.trans ih

private theorem isPWO_Ici_int (b : ℤ) : (Set.Ici b).IsPWO := by
  have h : Set.Ici b = (fun n : ℕ ↦ b + (n : ℤ)) '' Set.univ := by
    ext k; simp only [Set.mem_Ici, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun hk ↦ ⟨(k - b).toNat, by omega⟩, fun ⟨n, hn⟩ ↦ by omega⟩
  rw [h]
  exact (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone fun _ _ _ ↦ by omega

/-- The formal Laurent series $[a_0; a_1, a_2, \dots] \in K((z^{-1}))$ obtained as the
coefficientwise stabilized limit of the convergents $p_n / q_n$. -/
noncomputable def cfLimit (a : ℕ → Polynomial K) : LaurentSeries K where
  coeff k := if k < -((a 0).natDegree : ℤ) then 0 else (cfConv a (k.toNat + 1)).coeff k
  isPWO_support' := by
    refine (isPWO_Ici_int (-((a 0).natDegree : ℤ))).mono fun k hk ↦ ?_
    rw [Function.mem_support] at hk; rw [Set.mem_Ici]
    exact by_contra fun hlt ↦ hk (ite_eq_left (not_le.mp hlt))

/-- Definitional coefficient formula for `cfLimit`. -/
lemma coeff_cfLimit_def (a : ℕ → Polynomial K) (k : ℤ) :
    (cfLimit a).coeff k =
      if k < -((a 0).natDegree : ℤ) then 0 else (cfConv a (k.toNat + 1)).coeff k := rfl

/-- Stabilization of coefficients: for $k < \deg q_n + \deg q_{n+1}$, the $X^k$-coefficient of
`cfLimit a` equals that of `cfConv a n`. -/
theorem coeff_cfLimit_eq_coeff_cfConv {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) {k : ℤ}
    (hk : k < ((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ)) :
    (cfLimit a).coeff k = (cfConv a n).coeff k := by
  rw [coeff_cfLimit_def]
  split_ifs with hlt
  · symm
    have h0 : (cfConv a 0).coeff k = 0 := by
      rw [cfConv_zero, coeff_polyAtInf]
      split_ifs with hle <;> [exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega); rfl]
    have hk0 : k < ((cfDen a 0).natDegree : ℤ) + ((cfDen a 1).natDegree : ℤ) := by
      have := ha 1 le_rfl; simp only [cfDen_zero, Polynomial.natDegree_one, cfDen_one]; omega
    rw [coeff_cfConv_eq_of_le ha (Nat.zero_le n) hk0, h0]
  · have h1 := coeff_cfConv_eq_of_le ha (le_max_left n (k.toNat + 1)) hk
    have hk_toNat : k < ((cfDen a (k.toNat + 1)).natDegree : ℤ) +
        ((cfDen a (k.toNat + 2)).natDegree : ℤ) := by
      have := natDegree_cfDen_ge ha (k.toNat + 1); have := natDegree_cfDen_ge ha (k.toNat + 2)
      omega
    exact (coeff_cfConv_eq_of_le ha (le_max_right n (k.toNat + 1)) hk_toNat).symm.trans h1

/-- Exact coefficient of $\xi - p_n/q_n$ at exponent $\deg q_n + \deg q_{n+1}$ coincides with the
leading coefficient of $p_{n+1}/q_{n+1} - p_n/q_n$. -/
theorem coeff_cfLimit_sub_cfConv_order {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    (cfLimit a - cfConv a n).coeff
        (((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ)) =
      (cfConv a (n + 1) - cfConv a n).coeff
        (((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ)) := by
  have hmono : (cfDen a n).natDegree < (cfDen a (n + 1 + 1)).natDegree :=
    natDegree_cfDen_strictMono ha (by omega)
  rw [coeff_sub, coeff_sub, coeff_cfLimit_eq_coeff_cfConv ha (n + 1) (by omega)]

/-- The error $\xi - p_n / q_n$ is nonzero for every $n$. -/
theorem cfLimit_sub_cfConv_ne_zero {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    cfLimit a - cfConv a n ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : LaurentSeries K ↦
    f.coeff (((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ))) h0
  rw [coeff_zero, coeff_cfLimit_sub_cfConv_order ha n, ← order_cfConv_succ_sub_cfConv ha n] at hc
  exact (HahnSeries.coeff_order_eq_zero.not.mpr (cfConv_succ_sub_cfConv_ne_zero ha n)) hc

/-- Exact order of approximation: $\mathrm{ord}(\xi - p_n / q_n) = \deg q_n + \deg q_{n+1}$. -/
theorem order_cfLimit_sub_cfConv {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    (cfLimit a - cfConv a n).order =
      ((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ) := by
  have hne := cfLimit_sub_cfConv_ne_zero ha n
  have htop : (cfLimit a - cfConv a n).orderTop =
      (((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ) : ℤ) := by
    refine HahnSeries.orderTop_eq_of_le ?_ fun k hk ↦ ?_
    · rw [mem_support, coeff_cfLimit_sub_cfConv_order ha n, ← order_cfConv_succ_sub_cfConv ha n]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (cfConv_succ_sub_cfConv_ne_zero ha n)
    · by_contra hlt
      rw [mem_support, coeff_sub, coeff_cfLimit_eq_coeff_cfConv ha n (not_le.mp hlt),
        sub_self] at hk
      exact hk rfl
  exact WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans htop)

/-- Exact non-Archimedean approximation error:
$|\xi - p_n/q_n|_q = (|q_n|_q |q_{n+1}|_q)^{-1}$. -/
theorem infAbs_cfLimit_sub_cfConv {q : ℝ} (hq : 1 < q) {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    infAbs q (cfLimit a - cfConv a n) =
      (infAbs q (polyAtInf (cfDen a n)) * infAbs q (polyAtInf (cfDen a (n + 1))))⁻¹ := by
  rw [infAbs_of_ne_zero (cfLimit_sub_cfConv_ne_zero ha n), order_cfLimit_sub_cfConv ha n,
    infAbs_polyAtInf (cfDen_ne_zero ha n), infAbs_polyAtInf (cfDen_ne_zero ha (n + 1)),
    ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by linarith), ← zpow_neg]

/-- Exact linear-form size: $|q_n \xi - p_n|_q = |q_{n+1}|_q^{-1}$. -/
theorem infAbs_cfDen_mul_cfLimit_sub_cfNum {q : ℝ} (hq : 1 < q) {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    infAbs q (polyAtInf (cfDen a n) * cfLimit a - polyAtInf (cfNum a n)) =
      (infAbs q (polyAtInf (cfDen a (n + 1))))⁻¹ := by
  have hqn : polyAtInf (cfDen a n) ≠ 0 := mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha n)
  have hrew : polyAtInf (cfDen a n) * cfLimit a - polyAtInf (cfNum a n) =
      polyAtInf (cfDen a n) * (cfLimit a - cfConv a n) := by
    rw [mul_sub, cfConv_def, mul_div_cancel₀ _ hqn]
  rw [hrew, infAbs_mul hq, infAbs_cfLimit_sub_cfConv hq ha n, mul_inv,
    mul_inv_cancel_left₀ (infAbs_pos_of_ne_zero hq hqn).ne']

/-- Exact fractional distance at convergent denominators: $\|q_n \xi\|_q = |q_{n+1}|_q^{-1}$. -/
theorem infFracAbs_cfDen_mul_cfLimit {q : ℝ} (hq : 1 < q) {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    infFracAbs q (polyAtInf (cfDen a n) * cfLimit a) =
      (infAbs q (polyAtInf (cfDen a (n + 1))))⁻¹ := by
  rw [← infFracAbs_sub_polyAtInf q _ (cfNum a n)]
  have hlt : infAbs q (polyAtInf (cfDen a n) * cfLimit a - polyAtInf (cfNum a n)) < 1 := by
    rw [infAbs_cfDen_mul_cfLimit_sub_cfNum hq ha n, infAbs_polyAtInf (cfDen_ne_zero ha (n + 1))]
    have hdeg := natDegree_cfDen_ge ha (n + 1)
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega))
  rw [infFracAbs_eq_infAbs_of_lt_one hq hlt, infAbs_cfDen_mul_cfLimit_sub_cfNum hq ha n]

/-- Product identity $|q_n|_q \|q_n \xi\|_q = |a_{n+1}|_q^{-1}$. -/
theorem infAbs_cfDen_mul_infFracAbs_cfLimit {q : ℝ} (hq : 1 < q) {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) :
    infAbs q (polyAtInf (cfDen a n)) * infFracAbs q (polyAtInf (cfDen a n) * cfLimit a) =
      q ^ (-((a (n + 1)).natDegree : ℤ)) := by
  rw [infFracAbs_cfDen_mul_cfLimit hq ha n, infAbs_polyAtInf (cfDen_ne_zero ha n),
    infAbs_polyAtInf (cfDen_ne_zero ha (n + 1)), natDegree_cfDen_succ ha n,
    ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by linarith)]
  congr 1; omega

/-- Uniqueness of the continued-fraction limit: any series agreeing with `cfConv a n` to order
$\ge \deg q_n + \deg q_{n+1}$ for all $n$ equals `cfLimit a`. -/
theorem cfLimit_unique {a : ℕ → Polynomial K} (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree)
    {ξ : LaurentSeries K}
    (hξ : ∀ n, ∀ k < ((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ),
      ξ.coeff k = (cfConv a n).coeff k) :
    ξ = cfLimit a := by
  ext k
  set n := k.toNat + 1
  have hk : k < ((cfDen a n).natDegree : ℤ) + ((cfDen a (n + 1)).natDegree : ℤ) := by
    have h1 := natDegree_cfDen_ge ha n; have h2 := natDegree_cfDen_ge ha (n + 1); omega
  rw [hξ n k hk, coeff_cfLimit_eq_coeff_cfConv ha n hk]

/-- Shift recurrence $[a_0; a_1, a_2, \dots] = a_0 + [a_1; a_2, \dots]^{-1}$. -/
theorem cfLimit_eq_add_inv_shift {a : ℕ → Polynomial K} (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) :
    cfLimit a = polyAtInf (a 0) + (cfLimit (fun n ↦ a (n + 1)))⁻¹ := by
  set b : ℕ → Polynomial K := fun n ↦ a (n + 1)
  have hb : ∀ n ≥ 1, 1 ≤ (b n).natDegree := fun n hn ↦ ha (n + 1) (by omega)
  have hb0_pos : 1 ≤ (b 0).natDegree := ha 1 le_rfl
  have hb0_ne : b 0 ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hb0_pos; omega
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hξb_ord : (cfLimit b).order = -((b 0).natDegree : ℤ) ∧ cfLimit b ≠ 0 := by
    have hdiff := order_cfLimit_sub_cfConv hb 0
    have hdiff_ne : cfLimit b - polyAtInf (b 0) ≠ 0 := by
      simpa only [cfConv_zero] using cfLimit_sub_cfConv_ne_zero hb 0
    rw [cfConv_zero, cfDen_zero, cfDen_one, Polynomial.natDegree_one, Nat.cast_zero, zero_add]
      at hdiff
    have hb0_ord := order_polyAtInf hb0_ne
    have hneq_abs : infAbs (2 : ℝ) (cfLimit b - polyAtInf (b 0)) ≠
        infAbs (2 : ℝ) (polyAtInf (b 0)) := by
      rw [infAbs_of_ne_zero hdiff_ne, infAbs_of_ne_zero (mt polyAtInf_eq_zero_iff.mp hb0_ne),
        hdiff, hb0_ord]
      intro heq
      have := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) heq
      omega
    have habs : infAbs (2 : ℝ) (cfLimit b) = (2 : ℝ) ^ ((b 0).natDegree : ℤ) := by
      have hsum : cfLimit b = (cfLimit b - polyAtInf (b 0)) + polyAtInf (b 0) := by ring
      rw [hsum, infAbs_add_eq_max_of_ne h2 hneq_abs, infAbs_of_ne_zero hdiff_ne,
        infAbs_of_ne_zero (mt polyAtInf_eq_zero_iff.mp hb0_ne), hdiff, hb0_ord, neg_neg,
        max_eq_right ((zpow_le_zpow_iff_right₀ h2).mpr (by omega))]
    have hne : cfLimit b ≠ 0 := fun h0 ↦ by
      rw [h0, infAbs_zero] at habs; exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne habs
    rw [infAbs_of_ne_zero hne] at habs
    have := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) habs
    exact ⟨by omega, hne⟩
  have hstep (n : ℕ) : infAbs (2 : ℝ) ((polyAtInf (a 0) + (cfLimit b)⁻¹) - cfConv a (n + 1)) <
      (2 : ℝ) ^ (-(((cfDen a (n + 1)).natDegree : ℤ) + ((cfDen a (n + 2)).natDegree : ℤ)) + 1) := by
    have hbn_ne : polyAtInf (cfDen b n) ≠ 0 := mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero hb n)
    have hpb_ne : polyAtInf (cfNum b n) ≠ 0 := by
      rw [← cfDen_shift a n]; exact mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha (n + 1))
    have hconv_eq : cfConv a (n + 1) = polyAtInf (a 0) + (cfConv b n)⁻¹ := by
      rw [cfConv_def, cfConv_def, cfNum_shift, cfDen_shift, map_add, map_mul, add_div,
        mul_div_cancel_right₀ _ hpb_ne, inv_div]
    have hconv_ne : cfConv b n ≠ 0 := div_ne_zero hpb_ne hbn_ne
    have hdiff_eq : (polyAtInf (a 0) + (cfLimit b)⁻¹) - cfConv a (n + 1) =
        -(cfLimit b - cfConv b n) / (cfLimit b * cfConv b n) := by
      rw [hconv_eq]; field_simp [hξb_ord.2, hconv_ne]; ring
    have hcb_abs : infAbs (2 : ℝ) (cfConv b n) =
        infAbs (2 : ℝ) (polyAtInf (cfDen a (n + 1))) / infAbs (2 : ℝ) (polyAtInf (cfDen b n)) := by
      rw [cfConv_def, infAbs_div h2, ← cfDen_shift a n]
    have hq_shift : (cfDen a (n + 2)).natDegree =
        (b 0).natDegree + (cfDen b (n + 1)).natDegree := by
      rw [natDegree_cfDen_eq_sum ha (n + 2), natDegree_cfDen_eq_sum hb (n + 1),
        Finset.sum_range_succ']
      simp only [b, add_comm]
    rw [hdiff_eq, infAbs_div h2, infAbs_neg, infAbs_mul h2, infAbs_cfLimit_sub_cfConv h2 hb n,
      hcb_abs, infAbs_of_ne_zero hξb_ord.2, hξb_ord.1, neg_neg,
      infAbs_polyAtInf (cfDen_ne_zero hb n), infAbs_polyAtInf (cfDen_ne_zero hb (n + 1)),
      infAbs_polyAtInf (cfDen_ne_zero ha (n + 1)), hq_shift, ← zpow_natCast, ← zpow_natCast,
      ← zpow_natCast]
    have hne0 : (2 : ℝ) ≠ 0 := by norm_num
    rw [← zpow_add₀ hne0, ← zpow_neg, ← zpow_sub₀ hne0, ← zpow_add₀ hne0, ← zpow_sub₀ hne0,
      zpow_lt_zpow_iff_right₀ h2]
    omega
  ext k
  set n := k.toNat + 1
  have hk : k < ((cfDen a (n + 1)).natDegree : ℤ) + ((cfDen a (n + 2)).natDegree : ℤ) := by
    have h1 := natDegree_cfDen_ge ha (n + 1); have h2' := natDegree_cfDen_ge ha (n + 2); omega
  have hcoeff := (infAbs_lt_zpow_iff h2).mp (hstep n) k (by omega)
  rw [coeff_sub, sub_eq_zero] at hcoeff
  rw [coeff_cfLimit_eq_coeff_cfConv ha (n + 1) hk, hcoeff]

/-- Irrationality of infinite regular continued fractions: `cfLimit a` is not in the range of
`ratFuncAtInf : K(z) →+* K((z⁻¹))`. -/
theorem cfLimit_not_mem_range_ratFuncAtInf {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) :
    cfLimit a ∉ Set.range (ratFuncAtInf (K := K)) := by
  rintro ⟨r, hr⟩
  have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hrat : cfLimit a = polyAtInf r.num / polyAtInf r.denom := by
    rw [← hr, ratFuncAtInf_def, RatFunc.liftRingHom_apply]; rfl
  have h2 : (1 : ℝ) < 2 := by norm_num
  set n := r.denom.natDegree + 1
  have hqn_ne : polyAtInf (cfDen a n) ≠ 0 := mt polyAtInf_eq_zero_iff.mp (cfDen_ne_zero ha n)
  have hrden_ne : polyAtInf r.denom ≠ 0 := mt polyAtInf_eq_zero_iff.mp hden_ne
  have hpoly_ne : r.num * cfDen a n - cfNum a n * r.denom ≠ 0 := by
    intro h0; apply cfLimit_sub_cfConv_ne_zero ha n
    rw [hrat, cfConv_def, div_sub_div _ _ hrden_ne hqn_ne]
    have hmap : polyAtInf r.num * polyAtInf (cfDen a n) -
        polyAtInf r.denom * polyAtInf (cfNum a n) = 0 := by
      rw [mul_comm (polyAtInf r.denom), ← map_mul, ← map_mul, ← map_sub, h0, map_zero]
    rw [hmap, zero_div]
  have hge1 : (1 : ℝ) ≤ infAbs (2 : ℝ) (polyAtInf (r.num * cfDen a n - cfNum a n * r.denom)) := by
    rw [infAbs_polyAtInf hpoly_ne]; exact one_le_pow₀ (by norm_num)
  have hprod : polyAtInf (r.num * cfDen a n - cfNum a n * r.denom) =
      polyAtInf r.denom * (polyAtInf (cfDen a n) * cfLimit a - polyAtInf (cfNum a n)) := by
    rw [map_sub, map_mul, map_mul, hrat]; field_simp [hrden_ne]
  rw [hprod, infAbs_mul h2, infAbs_cfDen_mul_cfLimit_sub_cfNum h2 ha n,
    infAbs_polyAtInf hden_ne, infAbs_polyAtInf (cfDen_ne_zero ha (n + 1))] at hge1
  have hlt_deg : r.denom.natDegree < (cfDen a (n + 1)).natDegree := by
    have := natDegree_cfDen_ge ha (n + 1); omega
  have hlt1 : (2 : ℝ) ^ r.denom.natDegree * ((2 : ℝ) ^ (cfDen a (n + 1)).natDegree)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (pow_pos (by norm_num) _)]
    exact pow_lt_pow_right₀ h2 hlt_deg
  linarith

/-! ### Best-approximation inequalities and Lagrange constants -/

/-- Best-approximation lower bound: for any nonzero polynomial $Q \in K[z]$ with
$\deg Q < \deg q_{n+1}$, we have $\|Q \xi\|_q \ge |q_{n+1}|_q^{-1}$. -/
theorem infFracAbs_mul_cfLimit_ge_of_natDegree_lt {q : ℝ} (hq : 1 < q) {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) {Q : Polynomial K} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree < (cfDen a (n + 1)).natDegree) :
    (infAbs q (polyAtInf (cfDen a (n + 1))))⁻¹ ≤ infFracAbs q (polyAtInf Q * cfLimit a) := by
  set P := polyPartAtInf (polyAtInf Q * cfLimit a)
  rw [infFracAbs_eq_infAbs_sub_polyPartAtInf]
  set s : Polynomial K := (-1 : Polynomial K) ^ n
  set u : Polynomial K := s * (Q * cfNum a (n + 1) - P * cfDen a (n + 1))
  set v : Polynomial K := s * (P * cfDen a n - Q * cfNum a n)
  have hs_sq : s * s = 1 := by dsimp only [s]; rw [← mul_pow]; norm_num
  have hdet := cfNum_succ_mul_cfDen_sub a n
  have hQ_eq : Q = u * cfDen a n + v * cfDen a (n + 1) := by
    dsimp only [u, v]
    rw [show s * (Q * cfNum a (n + 1) - P * cfDen a (n + 1)) * cfDen a n +
        s * (P * cfDen a n - Q * cfNum a n) * cfDen a (n + 1) =
        s * (cfNum a (n + 1) * cfDen a n - cfNum a n * cfDen a (n + 1)) * Q by ring,
      hdet, show s * (-1) ^ n * Q = (s * s) * Q by rfl, hs_sq, one_mul]
  have hP_eq : P = u * cfNum a n + v * cfNum a (n + 1) := by
    dsimp only [u, v]
    rw [show s * (Q * cfNum a (n + 1) - P * cfDen a (n + 1)) * cfNum a n +
        s * (P * cfDen a n - Q * cfNum a n) * cfNum a (n + 1) =
        s * (cfNum a (n + 1) * cfDen a n - cfNum a n * cfDen a (n + 1)) * P by ring,
      hdet, show s * (-1) ^ n * P = (s * s) * P by rfl, hs_sq, one_mul]
  have hu_ne : u ≠ 0 := by
    intro hu0; rw [hu0, zero_mul, zero_add] at hQ_eq
    have hv_ne : v ≠ 0 := fun hv0 ↦ by rw [hv0, zero_mul] at hQ_eq; exact hQ hQ_eq
    have hdegQ : Q.natDegree = v.natDegree + (cfDen a (n + 1)).natDegree := by
      rw [hQ_eq, Polynomial.natDegree_mul hv_ne (cfDen_ne_zero ha (n + 1))]
    omega
  have hlin : polyAtInf Q * cfLimit a - polyAtInf P =
      polyAtInf u * (polyAtInf (cfDen a n) * cfLimit a - polyAtInf (cfNum a n)) +
      polyAtInf v * (polyAtInf (cfDen a (n + 1)) * cfLimit a - polyAtInf (cfNum a (n + 1))) := by
    conv_lhs => rw [hQ_eq, hP_eq]
    simp only [map_add, map_mul]; ring
  have h_u_abs : infAbs q (polyAtInf u *
      (polyAtInf (cfDen a n) * cfLimit a - polyAtInf (cfNum a n))) =
      q ^ (u.natDegree : ℕ) * (infAbs q (polyAtInf (cfDen a (n + 1))))⁻¹ := by
    rw [infAbs_mul hq, infAbs_polyAtInf hu_ne, infAbs_cfDen_mul_cfLimit_sub_cfNum hq ha n]
  have h_u_ge : (infAbs q (polyAtInf (cfDen a (n + 1))))⁻¹ ≤
      infAbs q (polyAtInf u * (polyAtInf (cfDen a n) * cfLimit a - polyAtInf (cfNum a n))) := by
    rw [h_u_abs]
    have h1 : (1 : ℝ) ≤ q ^ (u.natDegree : ℕ) := one_le_pow₀ hq.le
    have hpos := inv_nonneg.mpr (infAbs_nonneg hq (polyAtInf (cfDen a (n + 1))))
    nlinarith
  by_cases hv : v = 0
  · rw [hlin, hv, map_zero, zero_mul, add_zero]; exact h_u_ge
  · have hdeg_v_eq : v.natDegree + (cfDen a (n + 1)).natDegree =
        u.natDegree + (cfDen a n).natDegree := by
      have h1 := Polynomial.natDegree_mul hu_ne (cfDen_ne_zero ha n)
      have h2 := Polynomial.natDegree_mul hv (cfDen_ne_zero ha (n + 1))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdegQ : Q.natDegree = (u * cfDen a n).natDegree := by
          rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
        omega
      · have hdegQ : Q.natDegree = (v * cfDen a (n + 1)).natDegree := by
          rw [hQ_eq, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)]
        omega
    have h_v_lt_u : infAbs q (polyAtInf v *
        (polyAtInf (cfDen a (n + 1)) * cfLimit a - polyAtInf (cfNum a (n + 1)))) <
        infAbs q (polyAtInf u *
          (polyAtInf (cfDen a n) * cfLimit a - polyAtInf (cfNum a n))) := by
      rw [infAbs_mul hq, infAbs_polyAtInf hv, infAbs_cfDen_mul_cfLimit_sub_cfNum hq ha (n + 1),
        infAbs_polyAtInf (cfDen_ne_zero ha (n + 2)), h_u_abs,
        infAbs_polyAtInf (cfDen_ne_zero ha (n + 1)), ← zpow_natCast, ← zpow_natCast,
        ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_add₀ (by linarith),
        ← zpow_add₀ (by linarith), zpow_lt_zpow_iff_right₀ hq]
      have hmono : (cfDen a n).natDegree < (cfDen a (n + 2)).natDegree :=
        natDegree_cfDen_strictMono ha (by omega)
      omega
    rw [hlin, infAbs_add_eq_max_of_ne hq h_v_lt_u.ne', max_eq_left h_v_lt_u.le]
    exact h_u_ge

/-- Interval lower bound for $|Q|_q \|Q \xi\|_q$: whenever $\deg q_n \le \deg Q < \deg q_{n+1}$,
we have $|Q|_q \|Q \xi\|_q \ge |a_{n+1}|_q^{-1} = q^{-\deg a_{n+1}}$. -/
theorem infAbs_mul_infFracAbs_cfLimit_ge {q : ℝ} (hq : 1 < q) {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (n : ℕ) {Q : Polynomial K} (hQ : Q ≠ 0)
    (hlo : (cfDen a n).natDegree ≤ Q.natDegree)
    (hhi : Q.natDegree < (cfDen a (n + 1)).natDegree) :
    q ^ (-((a (n + 1)).natDegree : ℤ)) ≤
      infAbs q (polyAtInf Q) * infFracAbs q (polyAtInf Q * cfLimit a) := by
  have h1 := infFracAbs_mul_cfLimit_ge_of_natDegree_lt hq ha n hQ hhi
  have h2 : infAbs q (polyAtInf (cfDen a n)) ≤ infAbs q (polyAtInf Q) := by
    rw [infAbs_polyAtInf (cfDen_ne_zero ha n), infAbs_polyAtInf hQ]
    exact pow_le_pow_right₀ hq.le hlo
  have hprod := mul_le_mul h2 h1 (inv_nonneg.mpr (infAbs_nonneg hq _)) (infAbs_nonneg hq _)
  have heq : infAbs q (polyAtInf (cfDen a n)) * (infAbs q (polyAtInf (cfDen a (n + 1))))⁻¹ =
      q ^ (-((a (n + 1)).natDegree : ℤ)) := by
    rw [← infFracAbs_cfDen_mul_cfLimit hq ha n, infAbs_cfDen_mul_infFracAbs_cfLimit hq ha n]
  rwa [heq] at hprod

/-- Degree-$N$ tail infimum $\inf_{\deg Q \ge N} |Q|_q \|Q \xi\|_q$ used to define the
Lagrange constant of $\xi \in K((z^{-1}))$ at base $q > 1$. -/
noncomputable def lagrangeTailInf (q : ℝ) (ξ : LaurentSeries K) (N : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ Q : Polynomial K, Q ≠ 0 ∧ N ≤ Q.natDegree ∧
    r = infAbs q (polyAtInf Q) * infFracAbs q (polyAtInf Q * ξ) }

/-- Definitional formula for `lagrangeTailInf`. -/
lemma lagrangeTailInf_def (q : ℝ) (ξ : LaurentSeries K) (N : ℕ) :
    lagrangeTailInf q ξ N =
      sInf { r : ℝ | ∃ Q : Polynomial K, Q ≠ 0 ∧ N ≤ Q.natDegree ∧
        r = infAbs q (polyAtInf Q) * infFracAbs q (polyAtInf Q * ξ) } := rfl

private theorem lagrangeTailSet_nonempty (q : ℝ) (ξ : LaurentSeries K) (N : ℕ) :
    { r : ℝ | ∃ Q : Polynomial K, Q ≠ 0 ∧ N ≤ Q.natDegree ∧
      r = infAbs q (polyAtInf Q) * infFracAbs q (polyAtInf Q * ξ) }.Nonempty :=
  ⟨_, Polynomial.X ^ N, pow_ne_zero N Polynomial.X_ne_zero, by simp, rfl⟩

private theorem lagrangeTailSet_bddBelow {q : ℝ} (hq : 1 < q) (ξ : LaurentSeries K) (N : ℕ) :
    BddBelow { r : ℝ | ∃ Q : Polynomial K, Q ≠ 0 ∧ N ≤ Q.natDegree ∧
      r = infAbs q (polyAtInf Q) * infFracAbs q (polyAtInf Q * ξ) } :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ mul_nonneg (infAbs_nonneg hq _) (infFracAbs_nonneg hq _)⟩

/-- The tail infima `lagrangeTailInf q ξ N` are nonnegative. -/
theorem lagrangeTailInf_nonneg {q : ℝ} (hq : 1 < q) (ξ : LaurentSeries K) (N : ℕ) :
    0 ≤ lagrangeTailInf q ξ N :=
  le_csInf (lagrangeTailSet_nonempty q ξ N) fun _ ⟨_, _, _, hr⟩ ↦
    hr ▸ mul_nonneg (infAbs_nonneg hq _) (infFracAbs_nonneg hq _)

/-- The tail infima `lagrangeTailInf q ξ N` are monotone nondecreasing in $N$. -/
theorem lagrangeTailInf_mono {q : ℝ} (hq : 1 < q) (ξ : LaurentSeries K) :
    Monotone (lagrangeTailInf q ξ) := fun N M hNM ↦
  csInf_le_csInf (lagrangeTailSet_bddBelow hq ξ N) (lagrangeTailSet_nonempty q ξ M)
    fun _ ⟨Q, hQ, hdeg, hr⟩ ↦ ⟨Q, hQ, hNM.trans hdeg, hr⟩

/-- Every nonzero polynomial $Q$ with $\deg Q \ge N$ bounds `lagrangeTailInf q ξ N` from above. -/
theorem lagrangeTailInf_le {q : ℝ} (hq : 1 < q) (ξ : LaurentSeries K) {N : ℕ}
    {Q : Polynomial K} (hQ : Q ≠ 0) (hdeg : N ≤ Q.natDegree) :
    lagrangeTailInf q ξ N ≤ infAbs q (polyAtInf Q) * infFracAbs q (polyAtInf Q * ξ) :=
  csInf_le (lagrangeTailSet_bddBelow hq ξ N) ⟨Q, hQ, hdeg, rfl⟩

/-- The Lagrange constant $L_q(\xi) = \liminf_{|Q|_q \to \infty} |Q|_q \|Q \xi\|_q$ of a formal
Laurent series $\xi \in K((z^{-1}))$ at base $q > 1$, defined as
$\sup_{N \in \mathbb{N}} \inf_{\deg Q \ge N} |Q|_q \|Q \xi\|_q$. -/
noncomputable def lagrangeConst (q : ℝ) (ξ : LaurentSeries K) : ℝ :=
  sSup (Set.range (lagrangeTailInf q ξ))

/-- Definitional formula for `lagrangeConst`. -/
lemma lagrangeConst_def (q : ℝ) (ξ : LaurentSeries K) :
    lagrangeConst q ξ = sSup (Set.range (lagrangeTailInf q ξ)) := rfl

/-- The Lagrange constant is nonnegative whenever the tail infima are bounded above. -/
theorem lagrangeConst_nonneg_of_bddAbove {q : ℝ} (hq : 1 < q) {ξ : LaurentSeries K}
    (hbdd : BddAbove (Set.range (lagrangeTailInf q ξ))) : 0 ≤ lagrangeConst q ξ :=
  le_trans (lagrangeTailInf_nonneg hq ξ 0) (le_csSup hbdd ⟨0, rfl⟩)

/-- If a sequence of nonzero polynomials $Q_n \in K[z]$ has $\deg Q_n \to \infty$ and
$|Q_n|_q \|Q_n \xi\|_q \to 0$, then the Lagrange constant $L_q(\xi) = 0$. -/
theorem lagrangeConst_eq_zero_of_tendsto {q : ℝ} (hq : 1 < q) {ξ : LaurentSeries K}
    {Q : ℕ → Polynomial K} (hQ : ∀ n, Q n ≠ 0)
    (hdeg : Filter.Tendsto (fun n ↦ (Q n).natDegree) Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto
      (fun n ↦ infAbs q (polyAtInf (Q n)) * infFracAbs q (polyAtInf (Q n) * ξ))
      Filter.atTop (nhds 0)) :
    lagrangeConst q ξ = 0 := by
  have htail : ∀ N : ℕ, lagrangeTailInf q ξ N = 0 := by
    intro N
    refine le_antisymm ?_ (lagrangeTailInf_nonneg hq ξ N)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have h1 : ∀ᶠ n in Filter.atTop, N ≤ (Q n).natDegree :=
      hdeg.eventually (Filter.eventually_ge_atTop N)
    have h2 : ∀ᶠ n in Filter.atTop,
        infAbs q (polyAtInf (Q n)) * infFracAbs q (polyAtInf (Q n) * ξ) < ε := by
      have hball := Metric.tendsto_atTop.mp hlim ε hε
      filter_upwards [Filter.eventually_atTop.mpr hball] with n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (infAbs_nonneg hq _) (infFracAbs_nonneg hq _))] at hn
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact (lagrangeTailInf_le hq ξ (hQ n) hn1).trans hn2.le
  rw [lagrangeConst_def]
  have hrange : Set.range (lagrangeTailInf q ξ) = {0} := by ext x; simp [htail, eq_comm]
  rw [hrange, csSup_singleton]

/-- Exact Lagrange constant for bounded partial quotients: if $1 \le \deg a_n \le M$ for all
$n \ge 1$ and $\deg a_n = M$ occurs infinitely often, then $L_q([a_0; a_1, \dots]) = q^{-M}$. -/
theorem lagrangeConst_cfLimit_of_bounded {q : ℝ} (hq : 1 < q) {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) {M : ℕ}
    (hle : ∀ n ≥ 1, (a n).natDegree ≤ M)
    (hfq : ∀ N : ℕ, ∃ n ≥ N, (a n).natDegree = M) :
    lagrangeConst q (cfLimit a) = q ^ (-(M : ℤ)) := by
  have htail_eq : ∀ N : ℕ, lagrangeTailInf q (cfLimit a) N = q ^ (-(M : ℤ)) := by
    intro N
    refine le_antisymm ?_ ?_
    · obtain ⟨m, hmN, hmM⟩ := hfq (N + 1)
      set n := m - 1
      have hsucc : n + 1 = m := by omega
      have hdeg_ge : N ≤ (cfDen a n).natDegree := by
        have := natDegree_cfDen_ge ha n; omega
      have hle_tail := lagrangeTailInf_le hq (cfLimit a) (cfDen_ne_zero ha n) hdeg_ge
      rwa [infAbs_cfDen_mul_infFracAbs_cfLimit hq ha n, hsucc, hmM] at hle_tail
    · refine le_csInf (lagrangeTailSet_nonempty q (cfLimit a) N) ?_
      rintro r ⟨Q, hQ, _, rfl⟩
      have hex : ∃ n : ℕ, Q.natDegree < (cfDen a (n + 1)).natDegree :=
        ⟨Q.natDegree, by have := natDegree_cfDen_ge ha (Q.natDegree + 1); omega⟩
      classical
      let n := Nat.find hex
      have hhi : Q.natDegree < (cfDen a (n + 1)).natDegree := Nat.find_spec hex
      have hlo : (cfDen a n).natDegree ≤ Q.natDegree := by
        cases hn : n with
        | zero => simp
        | succ k =>
          exact not_lt.mp (Nat.find_min hex (by omega))
      have hge := infAbs_mul_infFracAbs_cfLimit_ge hq ha n hQ hlo hhi
      have hM : q ^ (-(M : ℤ)) ≤ q ^ (-((a (n + 1)).natDegree : ℤ)) := by
        rw [zpow_le_zpow_iff_right₀ hq]; have := hle (n + 1) (by omega); omega
      exact hM.trans hge
  rw [lagrangeConst_def]
  have hrange : Set.range (lagrangeTailInf q (cfLimit a)) = {q ^ (-(M : ℤ))} := by
    ext x; simp [htail_eq, eq_comm]
  rw [hrange, csSup_singleton]

/-- Vanishing of the Lagrange constant for unbounded partial quotients: if $\deg a_n$ is
unbounded, then $L_q([a_0; a_1, \dots]) = 0$. -/
theorem lagrangeConst_cfLimit_eq_zero_of_unbounded {q : ℝ} (hq : 1 < q) {a : ℕ → Polynomial K}
    (ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree) (hunb : ∀ M : ℕ, ∃ n ≥ 1, M < (a n).natDegree) :
    lagrangeConst q (cfLimit a) = 0 := by
  have hex (M : ℕ) : ∃ n : ℕ, M ≤ n ∧ M < (a (n + 1)).natDegree := by
    set B := max M ((Finset.range (M + 2)).sup fun k ↦ (a k).natDegree)
    obtain ⟨m, hm1, hmB⟩ := hunb B
    refine ⟨m - 1, ?_, by
      rw [show m - 1 + 1 = m by omega]; exact lt_of_le_of_lt (le_max_left _ _) hmB⟩
    by_contra hlt
    have hle : (a m).natDegree ≤ (Finset.range (M + 2)).sup fun k ↦ (a k).natDegree :=
      Finset.le_sup (f := fun k ↦ (a k).natDegree) (Finset.mem_range.mpr (by omega))
    have hleB : (a m).natDegree ≤ B := le_trans hle (le_max_right _ _)
    omega
  classical
  let idx : ℕ → ℕ := fun M ↦ Classical.choose (hex M)
  have hidx (M : ℕ) : M ≤ idx M ∧ M < (a (idx M + 1)).natDegree := Classical.choose_spec (hex M)
  refine lagrangeConst_eq_zero_of_tendsto hq (Q := fun M ↦ cfDen a (idx M))
    (fun M ↦ cfDen_ne_zero ha (idx M)) ?_ ?_
  · exact Filter.tendsto_atTop_mono (fun M ↦ (hidx M).1.trans (natDegree_cfDen_ge ha (idx M)))
      Filter.tendsto_id
  · refine squeeze_zero (fun _ ↦ mul_nonneg (infAbs_nonneg hq _) (infFracAbs_nonneg hq _))
      (fun M ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
        (inv_lt_one_of_one_lt₀ hq))
    rw [infAbs_cfDen_mul_infFracAbs_cfLimit hq ha (idx M), inv_pow, ← zpow_natCast, ← zpow_neg]
    exact (zpow_le_zpow_iff_right₀ hq).mpr (by have := (hidx M).2; omega)

end ContinuedFraction

section NonVacuityWitness

/-- Partial-quotient sequence $a_0 = 0$, $a_n = z$ ($n \ge 1$) over $\mathbb{F}_2$. -/
noncomputable def cfSeqZModTwoX : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | _ + 1 => Polynomial.X

private theorem cfSeqZModTwoX_deg : ∀ n ≥ 1, 1 ≤ (cfSeqZModTwoX n).natDegree := by
  rintro (_ | _) hn <;> [omega; simp [cfSeqZModTwoX]]

/-- Concrete non-vacuity witness over $\mathbb{F}_2$: the continued fraction
$\xi = [0; z, z, \dots]$ satisfies $\xi^2 + z \xi = 1$ in $\mathbb{F}_2((z^{-1}))$. -/
theorem cfLimit_zmodTwo_X_sq_add_mul :
    (cfLimit cfSeqZModTwoX) ^ 2 + polyAtInf Polynomial.X * cfLimit cfSeqZModTwoX = 1 := by
  set ξ := cfLimit cfSeqZModTwoX
  set b : ℕ → Polynomial (ZMod 2) := fun n ↦ cfSeqZModTwoX (n + 1)
  have hb : ∀ n ≥ 1, 1 ≤ (b n).natDegree := fun n hn ↦ cfSeqZModTwoX_deg (n + 1) (by omega)
  have hξ_eq : ξ = (cfLimit b)⁻¹ := by
    have h := cfLimit_eq_add_inv_shift cfSeqZModTwoX_deg
    change ξ = polyAtInf 0 + (cfLimit b)⁻¹ at h; rwa [map_zero, zero_add] at h
  have hb_eq : cfLimit b = polyAtInf Polynomial.X + (cfLimit b)⁻¹ := by
    have h := cfLimit_eq_add_inv_shift hb
    rwa [show (fun n ↦ b (n + 1)) = b from funext fun _ ↦ rfl] at h
  have hξ_ne : ξ ≠ 0 := by
    simpa only [cfConv_zero, cfSeqZModTwoX, map_zero, sub_zero] using
      cfLimit_sub_cfConv_ne_zero cfSeqZModTwoX_deg 0
  have hrec : ξ⁻¹ = polyAtInf Polynomial.X + ξ := by
    calc
      ξ⁻¹ = cfLimit b := by rw [hξ_eq, inv_inv]
      _ = polyAtInf Polynomial.X + (cfLimit b)⁻¹ := hb_eq
      _ = polyAtInf Polynomial.X + ξ := by rw [← hξ_eq]
  rw [show ξ ^ 2 + polyAtInf Polynomial.X * ξ = (polyAtInf Polynomial.X + ξ) * ξ by ring,
    ← hrec, inv_mul_cancel₀ hξ_ne]

/-- Exact Lagrange constant of the concrete $\mathbb{F}_2((z^{-1}))$ witness
$\xi = [0; z, z, \dots]$ at base $q = 2$: $L_2(\xi) = 1/2$. -/
theorem lagrangeConst_zmodTwo_X :
    lagrangeConst (2 : ℝ) (cfLimit cfSeqZModTwoX) = (2 : ℝ)⁻¹ := by
  simpa using lagrangeConst_cfLimit_of_bounded (q := (2 : ℝ)) (by norm_num) cfSeqZModTwoX_deg
    (M := 1) (by rintro (_ | _) hn <;> [omega; simp [cfSeqZModTwoX]])
    (fun N ↦ ⟨N + 1, by omega, by simp [cfSeqZModTwoX]⟩)

end NonVacuityWitness

end LaurentSeries
