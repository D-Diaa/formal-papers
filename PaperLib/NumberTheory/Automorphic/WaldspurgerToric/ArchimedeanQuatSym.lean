module

public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Quaternion
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Algebra.Quaternion.ComplexSubfield

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Archimedean Definite Quaternionic Symmetric Powers, Toric Periods, and Binomial Norm

Quaternionic half of the Archimedean $(\mathbb{R}, \mathbb{C})$ Jacquet-Langlands pair for
weight-$2k$ ($k \ge 1$) modular forms, accompanying `ArchimedeanWeightDichotomy.lean`:
* **Toric characters and algebraic character separation**: the norm-one characters
  $\chi_m(z) = (z / \bar{z})^m$ (`torusPhase`), the embedded Cartan torus `CartanTorus`, the
  unit-circle projection `unitPhase` with $(z / \|z\|)^{2m} = (z / \bar{z})^m$, and an elementary
  $\bmod\,5$ idempotent proof that the Pythagorean Gaussian unit $z_0 = 3 + 4 i$ satisfies
  $(z_0 / \bar{z}_0)^d = 1 \iff d = 0$;
* **Definite quaternionic representation**: binary homogeneous polynomials `HomogPoly2 d` with
  functorial $\mathrm{M}_2(\mathbb{C})$ substitution action `matAct` and central-character-twisted
  $\mathbb{H}[\mathbb{R}]^\times$-action realizing
  $\mathrm{Sym}^{2k-2}(\mathbb{C}^2) \otimes \mathrm{Nrd}^{-(k-1)}$ of dimension $2k - 1$, trivial
  on $\mathbb{R}^\times$, diagonal on $\mathbb{C}^\times$, and anti-diagonal under $j$;
* **Quaternionic toric Hom-space dichotomy and $\mathrm{SU}(2)$-invariant binomial norm**:
  $\dim_{\mathbb{C}} \mathrm{QuatToricHom}(k, m) = 1$ when $|m| < k$ and $0$ when $|m| \ge k$,
  unitary invariance of `binomInner` and `binomNormSq` under $\mathbb{C}^\times$, $i$, and $j$,
  and central toric norm ratio $\binom{2k-2}{k-1}$ ($1$ in weight $2$).
-/

@[expose] public noncomputable section

open Complex BigOperators
open scoped Matrix Quaternion

namespace Automorphic.ArchimedeanToric

/-! ### 1. Archimedean toric characters and algebraic separation on `ℂˣ` -/

/-- The Archimedean norm-one torus character $\chi_m(z) = (z / \bar{z})^m$ on $\mathbb{C}^\times$,
descending to $\mathbb{C}^\times / \mathbb{R}^\times$. -/
def torusPhase (z : ℂˣ) (m : ℤ) : ℂ :=
  ((z : ℂ) / star (z : ℂ)) ^ m

/-- Definitional unfolding of `torusPhase`. -/
theorem torusPhase_def (z : ℂˣ) (m : ℤ) :
    torusPhase z m = ((z : ℂ) / star (z : ℂ)) ^ m := rfl

private lemma coe_star_ne_zero (z : ℂˣ) : star (z : ℂ) ≠ 0 :=
  star_ne_zero.mpr z.ne_zero

private lemma div_star_ne_zero (z : ℂˣ) : (z : ℂ) / star (z : ℂ) ≠ 0 :=
  div_ne_zero z.ne_zero (coe_star_ne_zero z)

private lemma torusPhase_ne_zero (z : ℂˣ) (m : ℤ) : torusPhase z m ≠ 0 :=
  zpow_ne_zero m (div_star_ne_zero z)

/-- At weight $m = 0$, `torusPhase` is identically $1$. -/
@[simp]
theorem torusPhase_zero (z : ℂˣ) : torusPhase z 0 = 1 := by simp [torusPhase]

/-- At $1 \in \mathbb{C}^\times$, `torusPhase` evaluates to $1$. -/
@[simp]
theorem torusPhase_one_left (m : ℤ) : torusPhase 1 m = 1 := by simp [torusPhase]

/-- Multiplicativity of `torusPhase` in $z \in \mathbb{C}^\times$. -/
theorem torusPhase_mul (z₁ z₂ : ℂˣ) (m : ℤ) :
    torusPhase (z₁ * z₂) m = torusPhase z₁ m * torusPhase z₂ m := by
  simp only [torusPhase, Units.val_mul, star_mul']
  rw [← div_mul_div_comm, mul_zpow]

/-- Inversion law `torusPhase z⁻¹ m = torusPhase z (-m)`. -/
theorem torusPhase_inv (z : ℂˣ) (m : ℤ) :
    torusPhase z⁻¹ m = torusPhase z (-m) := by
  simp only [torusPhase, Units.val_inv_eq_inv_val]
  have h : (z : ℂ)⁻¹ / star ((z : ℂ)⁻¹) = ((z : ℂ) / star (z : ℂ))⁻¹ := by
    rw [star_inv₀, inv_div_inv, inv_div]
  rw [h, inv_zpow, zpow_neg]

/-- Additivity of `torusPhase` in the integer weight $m \in \mathbb{Z}$. -/
theorem torusPhase_add (z : ℂˣ) (m₁ m₂ : ℤ) :
    torusPhase z (m₁ + m₂) = torusPhase z m₁ * torusPhase z m₂ := by
  rw [torusPhase, torusPhase, torusPhase, zpow_add₀ (div_star_ne_zero z)]

/-- Negation law `torusPhase z (-m) = (torusPhase z m)⁻¹`. -/
theorem torusPhase_neg (z : ℂˣ) (m : ℤ) :
    torusPhase z (-m) = (torusPhase z m)⁻¹ := by
  rw [torusPhase, torusPhase, zpow_neg]

/-- Every value `torusPhase z m` has unit modulus. -/
theorem norm_torusPhase (z : ℂˣ) (m : ℤ) : ‖torusPhase z m‖ = 1 := by
  rw [torusPhase, norm_zpow, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr z.ne_zero),
    one_zpow]

/-- Complex conjugation negates the weight of `torusPhase`. -/
theorem star_torusPhase (z : ℂˣ) (m : ℤ) :
    star (torusPhase z m) = torusPhase z (-m) := by
  rw [torusPhase, torusPhase, RCLike.star_def, map_zpow₀, map_div₀, ← RCLike.star_def,
    star_star, ← inv_div, inv_zpow, zpow_neg]

/-- Wrapper type for the real-points Cartan torus $T(\mathbb{R}) = \mathbb{C}^\times$, separating
toric group actions on $\mathbb{C}$-modules from scalar multiplication by $\mathbb{C}^\times$. -/
@[ext]
structure CartanTorus where
  /-- Underlying nonzero complex number in $\mathbb{C}^\times$. -/
  val : ℂˣ

/-- Commutative group structure on `CartanTorus`. -/
instance instCommGroupCartanTorus : CommGroup CartanTorus where
  one := ⟨1⟩
  mul a b := ⟨a.val * b.val⟩
  inv a := ⟨a.val⁻¹⟩
  div a b := ⟨a.val / b.val⟩
  npow n a := ⟨a.val ^ n⟩
  zpow n a := ⟨a.val ^ n⟩
  mul_assoc _ _ _ := CartanTorus.ext (mul_assoc _ _ _)
  one_mul _ := CartanTorus.ext (one_mul _)
  mul_one _ := CartanTorus.ext (mul_one _)
  npow_zero _ := CartanTorus.ext (pow_zero _)
  npow_succ n a := CartanTorus.ext (pow_succ a.val n)
  zpow_zero' _ := CartanTorus.ext (zpow_zero _)
  zpow_succ' n a := CartanTorus.ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := CartanTorus.ext (DivInvMonoid.zpow_neg' n a.val)
  div_eq_mul_inv _ _ := CartanTorus.ext (div_eq_mul_inv _ _)
  inv_mul_cancel _ := CartanTorus.ext (inv_mul_cancel _)
  mul_comm _ _ := CartanTorus.ext (mul_comm _ _)

/-- Underlying unit of `1 : CartanTorus`. -/
@[simp]
theorem cartanTorus_one_val : (1 : CartanTorus).val = 1 := rfl

/-- Underlying unit of `a * b` in `CartanTorus`. -/
@[simp]
theorem cartanTorus_mul_val (a b : CartanTorus) : (a * b).val = a.val * b.val := rfl

/-- Underlying unit of `a⁻¹` in `CartanTorus`. -/
@[simp]
theorem cartanTorus_inv_val (a : CartanTorus) : a⁻¹.val = a.val⁻¹ := rfl

/-- Canonical embedding $\mathbb{R}^\times \hookrightarrow \mathbb{C}^\times$. -/
def realToComplexUnit (r : ℝˣ) : ℂˣ :=
  Units.map Complex.ofRealHom.toMonoidHom r

/-- Under `realToComplexUnit`, $-1 \in \mathbb{R}^\times$ maps to $-1 \in \mathbb{C}^\times$. -/
@[simp]
theorem realToComplexUnit_neg_one : realToComplexUnit (-1 : ℝˣ) = (-1 : ℂˣ) := by
  apply Units.ext
  simp [realToComplexUnit]

/-- Central $\mathbb{R}^\times$-invariance of `torusPhase`. -/
@[simp]
theorem torusPhase_realToComplexUnit (r : ℝˣ) (m : ℤ) :
    torusPhase (realToComplexUnit r) m = 1 := by
  simp [torusPhase, realToComplexUnit]

/-- The Pythagorean Gaussian unit $3 + 4 i \in \mathbb{C}^\times$ with inverse $(3 - 4 i) / 25$. -/
def pythagoreanUnit : ℂˣ where
  val := 3 + 4 * Complex.I
  inv := (3 - 4 * Complex.I) / 25
  val_inv := by linear_combination (-(16 : ℂ) / 25) * Complex.I_sq
  inv_val := by linear_combination (-(16 : ℂ) / 25) * Complex.I_sq

/-- Explicit evaluation `torusPhase pythagoreanUnit 1 = (-7 + 24 i) / 25`. -/
theorem torusPhase_pythagoreanUnit_one :
    torusPhase pythagoreanUnit 1 = (-7 + 24 * Complex.I) / 25 := by
  have hstar : star (pythagoreanUnit : ℂ) = 3 - 4 * Complex.I := by
    simp only [pythagoreanUnit, RCLike.star_def, map_add, map_ofNat, map_mul, conj_I]
    ring
  have hne : (3 - 4 * Complex.I : ℂ) ≠ 0 := by
    intro h0
    have him : (3 - 4 * Complex.I : ℂ).im = 0 := by rw [h0, zero_im]
    norm_num at him
  rw [torusPhase, zpow_one, hstar]
  change (3 + 4 * Complex.I) / (3 - 4 * Complex.I) = (-7 + 24 * Complex.I) / 25
  rw [div_eq_div_iff hne (by norm_num)]
  linear_combination (96 : ℂ) * Complex.I_sq

private def pythagoreanPowPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
      let p := pythagoreanPowPair n
      (-7 * p.1 - 24 * p.2, 24 * p.1 - 7 * p.2)

private lemma pythagoreanPowPair_cast (n : ℕ) :
    (-7 + 24 * Complex.I : ℂ) ^ n =
      (pythagoreanPowPair n).1 + (pythagoreanPowPair n).2 * Complex.I := by
  induction n with
  | zero => simp [pythagoreanPowPair]
  | succ m ih =>
      rw [pow_succ, ih]
      simp only [pythagoreanPowPair, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      linear_combination (24 * ((pythagoreanPowPair m).2 : ℂ)) * Complex.I_sq

private lemma pythagoreanPowPair_mod_five :
    ∀ n : ℕ, 1 ≤ n →
      (pythagoreanPowPair n).1 % 5 = 3 ∧ (pythagoreanPowPair n).2 % 5 = 4
  | 0, h => absurd h (by omega)
  | 1, _ => by decide
  | m + 2, _ => by
      obtain ⟨h1, h2⟩ := pythagoreanPowPair_mod_five (m + 1) (by omega)
      have ha1 : (-7 * (pythagoreanPowPair (m + 1)).1) % 5 = (-7 % 5 * 3) % 5 := by
        rw [Int.mul_emod, h1]
      have hb1 : (24 * (pythagoreanPowPair (m + 1)).2) % 5 = (24 % 5 * 4) % 5 := by
        rw [Int.mul_emod, h2]
      have ha2 : (24 * (pythagoreanPowPair (m + 1)).1) % 5 = (24 % 5 * 3) % 5 := by
        rw [Int.mul_emod, h1]
      have hb2 : (7 * (pythagoreanPowPair (m + 1)).2) % 5 = (7 % 5 * 4) % 5 := by
        rw [Int.mul_emod, h2]
      change (-7 * (pythagoreanPowPair (m + 1)).1 - 24 * (pythagoreanPowPair (m + 1)).2) % 5 = 3 ∧
        (24 * (pythagoreanPowPair (m + 1)).1 - 7 * (pythagoreanPowPair (m + 1)).2) % 5 = 4
      constructor
      · rw [Int.sub_emod, ha1, hb1]
        decide
      · rw [Int.sub_emod, ha2, hb2]
        decide

private lemma torusPhase_pythagoreanUnit_nat_ne_one {n : ℕ} (hn : 1 ≤ n) :
    torusPhase pythagoreanUnit (n : ℤ) ≠ 1 := by
  have hbase : (pythagoreanUnit : ℂ) / star (pythagoreanUnit : ℂ) =
      (-7 + 24 * Complex.I) / 25 := by simpa [torusPhase] using torusPhase_pythagoreanUnit_one
  have h1 : torusPhase pythagoreanUnit (n : ℤ) = ((-7 + 24 * Complex.I) / 25 : ℂ) ^ n := by
    rw [torusPhase, zpow_natCast, hbase]
  intro heq
  rw [h1, div_pow, div_eq_one_iff_eq (pow_ne_zero n (by norm_num)), pythagoreanPowPair_cast] at heq
  have him : (((pythagoreanPowPair n).1 : ℂ) +
      ((pythagoreanPowPair n).2 : ℂ) * Complex.I).im = ((25 : ℂ) ^ n).im :=
    congrArg Complex.im heq
  have hrhs : ((25 : ℂ) ^ n).im = 0 := by exact_mod_cast (Complex.ofReal_im ((25 : ℝ) ^ n))
  simp only [add_im, intCast_im, mul_im, intCast_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, hrhs] at him
  have hb0 : (pythagoreanPowPair n).2 = 0 := Int.cast_eq_zero.mp him
  have hmod := (pythagoreanPowPair_mod_five n hn).2
  omega

/-- Algebraic infinite-order property: `torusPhase pythagoreanUnit d = 1` iff $d = 0$. -/
theorem torusPhase_pythagoreanUnit_eq_one_iff (d : ℤ) :
    torusPhase pythagoreanUnit d = 1 ↔ d = 0 := by
  refine ⟨fun hd => ?_, fun hd => hd ▸ torusPhase_zero pythagoreanUnit⟩
  rcases lt_trichotomy d 0 with hlt | rfl | hgt
  · have hn : 1 ≤ (-d).toNat := by omega
    have hcast : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    have hneg : torusPhase pythagoreanUnit ((-d).toNat : ℤ) = 1 := by
      rw [hcast, torusPhase_neg, hd, inv_one]
    exact absurd hneg (torusPhase_pythagoreanUnit_nat_ne_one hn)
  · rfl
  · have hn : 1 ≤ d.toNat := by omega
    have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
    rw [← hcast] at hd
    exact absurd hd (torusPhase_pythagoreanUnit_nat_ne_one hn)

/-- Distinct integer weights induce distinct characters on `pythagoreanUnit`. -/
theorem torusPhase_pythagoreanUnit_inj :
    Function.Injective (torusPhase pythagoreanUnit) := by
  intro m₁ m₂ h
  have hsub : torusPhase pythagoreanUnit (m₁ - m₂) = 1 := by
    rw [sub_eq_add_neg, torusPhase_add, torusPhase_neg, h,
      mul_inv_cancel₀ (torusPhase_ne_zero pythagoreanUnit m₂)]
  exact sub_eq_zero.mp ((torusPhase_pythagoreanUnit_eq_one_iff (m₁ - m₂)).mp hsub)

/-- Unit-circle projection $z \mapsto z / \|z\|$ on $\mathbb{C}^\times$. -/
def unitPhase (z : ℂˣ) : ℂ :=
  (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ)

/-- Even powers $(z / \|z\|)^{2m}$ coincide with $(z / \bar{z})^m$. -/
theorem unitPhase_zpow_two_mul (z : ℂˣ) (m : ℤ) :
    unitPhase z ^ (2 * m) = torusPhase z m := by
  have hsq : unitPhase z ^ (2 : ℤ) = (z : ℂ) / star (z : ℂ) := by
    have hnorm : (((‖(z : ℂ)‖ : ℝ) : ℂ) ^ 2) = (z : ℂ) * star (z : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj]
    rw [unitPhase, zpow_two, ← sq, div_pow, hnorm, sq,
      mul_div_mul_left (z : ℂ) (star (z : ℂ)) z.ne_zero]
  rw [zpow_mul, hsq, torusPhase]

/-- Every odd power $(z / \|z\|)^{2m + 1}$ evaluates to $-1$ at $-1 \in \mathbb{C}^\times$. -/
theorem unitPhase_neg_one_odd (m : ℤ) :
    unitPhase (-1) ^ (2 * m + 1) = -1 := by
  have hu : unitPhase (-1) = -1 := by simp [unitPhase]
  rw [hu, zpow_add₀ (by norm_num), zpow_one, zpow_mul]
  norm_num

/-! ### 2. Binary homogeneous polynomials and definite quaternionic `ℍ[ℝ]ˣ`-representation -/

/-- Space of binary homogeneous polynomials $\sum_{j=0}^{d} c_j X^j Y^{d - j}$ over $\mathbb{C}$
of degree $d$, represented by coefficients on `Fin (d + 1)`. -/
@[ext]
structure HomogPoly2 (d : ℕ) where
  /-- Coefficient $c_j$ of $X^j Y^{d - j}$ for $0 \le j \le d$. -/
  coeff : Fin (d + 1) → ℂ

/-- Additive group structure on `HomogPoly2 d`. -/
instance instAddCommGroupHomogPoly2 (d) : AddCommGroup (HomogPoly2 d) where
  zero := ⟨0⟩
  add P Q := ⟨P.coeff + Q.coeff⟩
  neg P := ⟨-P.coeff⟩
  sub P Q := ⟨P.coeff - Q.coeff⟩
  nsmul n P := ⟨n • P.coeff⟩
  zsmul n P := ⟨n • P.coeff⟩
  add_assoc _ _ _ := HomogPoly2.ext (add_assoc _ _ _)
  zero_add _ := HomogPoly2.ext (zero_add _)
  add_zero _ := HomogPoly2.ext (add_zero _)
  nsmul_zero _ := HomogPoly2.ext (zero_smul ℕ _)
  nsmul_succ n P := HomogPoly2.ext (succ_nsmul P.coeff n)
  sub_eq_add_neg _ _ := HomogPoly2.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := HomogPoly2.ext (zero_smul ℤ _)
  zsmul_succ' n P := HomogPoly2.ext (SubNegMonoid.zsmul_succ' n P.coeff)
  zsmul_neg' n P := HomogPoly2.ext (SubNegMonoid.zsmul_neg' n P.coeff)
  neg_add_cancel _ := HomogPoly2.ext (neg_add_cancel _)
  add_comm _ _ := HomogPoly2.ext (add_comm _ _)

/-- Complex vector space structure on `HomogPoly2 d`. -/
instance instModuleHomogPoly2 (d) : Module ℂ (HomogPoly2 d) where
  smul c P := ⟨c • P.coeff⟩
  one_smul _ := HomogPoly2.ext (one_smul ℂ _)
  mul_smul _ _ _ := HomogPoly2.ext (mul_smul _ _ _)
  smul_zero _ := HomogPoly2.ext (smul_zero _)
  smul_add _ _ _ := HomogPoly2.ext (smul_add _ _ _)
  add_smul _ _ _ := HomogPoly2.ext (add_smul _ _ _)
  zero_smul _ := HomogPoly2.ext (zero_smul ℂ _)

/-- Coefficient of $0$ in `HomogPoly2 d`. -/
@[simp]
theorem homogPoly2_zero_coeff (d : ℕ) (j : Fin (d + 1)) : (0 : HomogPoly2 d).coeff j = 0 := rfl

/-- Coefficient of `P + Q` in `HomogPoly2 d`. -/
@[simp]
theorem homogPoly2_add_coeff {d : ℕ} (P Q : HomogPoly2 d) (j : Fin (d + 1)) :
    (P + Q).coeff j = P.coeff j + Q.coeff j := rfl

/-- Coefficient of `c • P` in `HomogPoly2 d`. -/
@[simp]
theorem homogPoly2_smul_coeff {d : ℕ} (c : ℂ) (P : HomogPoly2 d) (j : Fin (d + 1)) :
    (c • P).coeff j = c * P.coeff j := rfl

private lemma homogPoly2_sum_coeff {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HomogPoly2 d)
    (j : Fin (d + 1)) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, homogPoly2_add_coeff, ih]

/-- Linear equivalence identifying `HomogPoly2 d` with `Fin (d + 1) → ℂ`. -/
def homogCoeffEquiv (d : ℕ) : HomogPoly2 d ≃ₗ[ℂ] (Fin (d + 1) → ℂ) where
  toFun := HomogPoly2.coeff
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensionality of `HomogPoly2 d` over $\mathbb{C}$. -/
instance instFiniteDimensionalHomogPoly2 (d) : FiniteDimensional ℂ (HomogPoly2 d) :=
  Module.Finite.equiv (homogCoeffEquiv d).symm

/-- Dimension formula $\dim_{\mathbb{C}} \mathrm{HomogPoly2}(d) = d + 1$. -/
theorem finrank_homogPoly2 (d : ℕ) : Module.finrank ℂ (HomogPoly2 d) = d + 1 := by
  rw [LinearEquiv.finrank_eq (homogCoeffEquiv d), Module.finrank_fin_fun]

/-- For $k \ge 1$, $\dim_{\mathbb{C}} \mathrm{HomogPoly2}(2k - 2) = 2k - 1$. -/
theorem finrank_homogPoly2_even {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (HomogPoly2 (2 * k - 2)) = 2 * k - 1 := by
  rw [finrank_homogPoly2]
  omega

/-- Monomial basis vector $e_j = X^j Y^{d - j}$ in `HomogPoly2 d`. -/
def homogBasis (d : ℕ) (j : Fin (d + 1)) : HomogPoly2 d :=
  ⟨fun i => if i = j then 1 else 0⟩

/-- Coordinate formula for `homogBasis d j`. -/
@[simp]
theorem homogBasis_coeff (d : ℕ) (j i : Fin (d + 1)) :
    (homogBasis d j).coeff i = if i = j then 1 else 0 := rfl

/-- Decomposition of any `P : HomogPoly2 d` along `homogBasis d`. -/
theorem eq_sum_homogBasis {d : ℕ} (P : HomogPoly2 d) :
    P = ∑ j : Fin (d + 1), P.coeff j • homogBasis d j := by
  ext i
  rw [homogPoly2_sum_coeff]
  simp [homogBasis_coeff]

/-- Multi-index $(j, d - j) \in \mathrm{Fin}\,2 \to_0 \mathbb{N}$ of $X_0^j X_1^{d - j}$. -/
def binExp (d : ℕ) (j : Fin (d + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j.val + Finsupp.single 1 (d - j.val)

private lemma binExp_inj (d : ℕ) : Function.Injective (binExp d) := by
  intro j₁ j₂ h
  ext
  have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  simpa [binExp] using h0

/-- Canonical embedding of `HomogPoly2 d` into `MvPolynomial (Fin 2) ℂ`. -/
def toMvPoly {d : ℕ} (P : HomogPoly2 d) : MvPolynomial (Fin 2) ℂ :=
  ∑ j : Fin (d + 1),
    MvPolynomial.C (P.coeff j) * MvPolynomial.X 0 ^ j.val * MvPolynomial.X 1 ^ (d - j.val)

/-- Homogeneous degree-$d$ coefficient extraction `MvPolynomial (Fin 2) ℂ → HomogPoly2 d`. -/
def ofMvPoly (d : ℕ) (F : MvPolynomial (Fin 2) ℂ) : HomogPoly2 d :=
  ⟨fun j => F.coeff (binExp d j)⟩

private lemma monomial_binExp (d : ℕ) (j : Fin (d + 1)) (c : ℂ) :
    MvPolynomial.C c * MvPolynomial.X 0 ^ j.val * MvPolynomial.X 1 ^ (d - j.val) =
      MvPolynomial.monomial (binExp d j) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one, MvPolynomial.monomial_mul_monomial, mul_one, binExp]

private lemma ofMvPoly_toMvPoly {d : ℕ} (P : HomogPoly2 d) :
    ofMvPoly d (toMvPoly P) = P := by
  ext j
  simp only [ofMvPoly, toMvPoly, MvPolynomial.coeff_sum, monomial_binExp,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    have hne : binExp d b ≠ binExp d j := fun heq => hbj (binExp_inj d heq)
    simp [hne]
  · exact fun hj => absurd (Finset.mem_univ j) hj

private def IsBinHomog (d : ℕ) (F : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, F.coeff m ≠ 0 → m 0 + m 1 = d

private lemma isBinHomog_add {d : ℕ} {F G : MvPolynomial (Fin 2) ℂ}
    (hF : IsBinHomog d F) (hG : IsBinHomog d G) : IsBinHomog d (F + G) := by
  intro m hm
  have hadd : (F + G).coeff m = F.coeff m + G.coeff m := by simp
  rw [hadd] at hm
  by_cases hFm : F.coeff m = 0
  · rw [hFm, zero_add] at hm
    exact hG m hm
  · exact hF m hFm

private lemma isBinHomog_mul {d₁ d₂ : ℕ} {F G : MvPolynomial (Fin 2) ℂ}
    (hF : IsBinHomog d₁ F) (hG : IsBinHomog d₂ G) : IsBinHomog (d₁ + d₂) (F * G) := by
  intro m hm
  rw [MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hab
  have ha := hF a (left_ne_zero_of_mul hne)
  have hb := hG b (right_ne_zero_of_mul hne)
  rw [← hab]
  simp only [Finsupp.add_apply]
  omega

private lemma isBinHomog_C (c : ℂ) : IsBinHomog 0 (MvPolynomial.C c) := by
  intro m hm
  classical
  rw [MvPolynomial.coeff_C] at hm
  split_ifs at hm with h0
  · rw [← h0]
    simp
  · exact absurd rfl hm

private lemma isBinHomog_linear (a b : ℂ) :
    IsBinHomog 1 (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) := by
  classical
  refine isBinHomog_add (fun m hm => ?_) (fun m hm => ?_)
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hm
    split_ifs at hm with h0
    · rw [← h0]
      simp
    · simp at hm
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hm
    split_ifs at hm with h1
    · rw [← h1]
      simp
    · simp at hm

private lemma isBinHomog_pow_one {F : MvPolynomial (Fin 2) ℂ} (hF : IsBinHomog 1 F) (n : ℕ) :
    IsBinHomog n (F ^ n) := by
  induction n with
  | zero => simpa using isBinHomog_C (1 : ℂ)
  | succ _ ih =>
      rw [pow_succ]
      exact isBinHomog_mul ih hF

private lemma toMvPoly_ofMvPoly {d : ℕ} {F : MvPolynomial (Fin 2) ℂ} (hF : IsBinHomog d F) :
    toMvPoly (ofMvPoly d F) = F := by
  classical
  ext m
  simp only [toMvPoly, ofMvPoly, MvPolynomial.coeff_sum, monomial_binExp,
    MvPolynomial.coeff_monomial]
  by_cases hdeg : m 0 + m 1 = d
  · let j0 : Fin (d + 1) := ⟨m 0, by omega⟩
    have hmj : binExp d j0 = m := by
      ext a
      fin_cases a
      · simp [binExp, j0]
      · change binExp d j0 1 = m 1
        have h1 : binExp d j0 1 = d - m 0 := by simp [binExp, j0]
        rw [h1]
        omega
    rw [Finset.sum_eq_single j0]
    · simp [hmj]
    · intro b _ hb
      have hne : binExp d b ≠ m := fun hbm => hb (binExp_inj d (hbm.trans hmj.symm))
      simp [hne]
    · exact fun hj0 => absurd (Finset.mem_univ j0) hj0
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      exact hdeg (hF m (Ne.symm hne))
    · intro b _
      have hne : binExp d b ≠ m := by
        intro hbm
        apply hdeg
        have h0 : binExp d b 0 = b.val := by simp [binExp]
        have h1 : binExp d b 1 = d - b.val := by simp [binExp]
        rw [← hbm, h0, h1]
        have hlt := b.isLt
        omega
      simp [hne]

/-- Algebra endomorphism of $\mathbb{C}[X_0, X_1]$ induced by $M \in \mathrm{M}_2(\mathbb{C})$ via
$(X_0, X_1) \mapsto (M_{00} X_0 + M_{10} X_1,\; M_{01} X_0 + M_{11} X_1)$. -/
def mvPolySubst (M : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1,
      MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1]

private lemma mvPolySubst_one :
    mvPolySubst (1 : Matrix (Fin 2) (Fin 2) ℂ) = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [mvPolySubst]
  · simp [mvPolySubst]

private lemma mvPolySubst_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    mvPolySubst (M₁ * M₂) = (mvPolySubst M₁).comp (mvPolySubst M₂) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change mvPolySubst (M₁ * M₂) (MvPolynomial.X 0) =
      mvPolySubst M₁ (mvPolySubst M₂ (MvPolynomial.X 0))
    simp only [mvPolySubst, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue]
    ring
  · change mvPolySubst (M₁ * M₂) (MvPolynomial.X 1) =
      mvPolySubst M₁ (mvPolySubst M₂ (MvPolynomial.X 1))
    simp only [mvPolySubst, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue]
    ring

private lemma isBinHomog_mvPolySubst_toMvPoly {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    (P : HomogPoly2 d) :
    IsBinHomog d (mvPolySubst M (toMvPoly P)) := by
  rw [toMvPoly, map_sum]
  induction (Finset.univ : Finset (Fin (d + 1))) using Finset.cons_induction with
  | empty => exact fun m hm => by simp at hm
  | cons j _ _ ih =>
      rw [Finset.sum_cons]
      refine isBinHomog_add ?_ ih
      simp only [map_mul, map_pow, mvPolySubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := isBinHomog_mul (isBinHomog_C (P.coeff j))
        (isBinHomog_pow_one (isBinHomog_linear (M 0 0) (M 1 0)) j.val)
      rw [zero_add] at h0
      have hprod :=
        isBinHomog_mul h0 (isBinHomog_pow_one (isBinHomog_linear (M 0 1) (M 1 1)) (d - j.val))
      have hjle : j.val + (d - j.val) = d := by
        have hlt := j.isLt
        omega
      rwa [hjle] at hprod

/-- Left polynomial-substitution action of $M \in \mathrm{M}_2(\mathbb{C})$ on `HomogPoly2 d`. -/
def matAct {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) (P : HomogPoly2 d) : HomogPoly2 d :=
  ofMvPoly d (mvPolySubst M (toMvPoly P))

/-- Identity matrix acts trivially under `matAct`. -/
@[simp]
theorem matAct_one {d : ℕ} (P : HomogPoly2 d) :
    matAct (1 : Matrix (Fin 2) (Fin 2) ℂ) P = P := by
  rw [matAct, mvPolySubst_one, AlgHom.id_apply, ofMvPoly_toMvPoly]

/-- Functoriality `matAct (M₁ * M₂) P = matAct M₁ (matAct M₂ P)`. -/
theorem matAct_mul {d : ℕ} (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) (P : HomogPoly2 d) :
    matAct (M₁ * M₂) P = matAct M₁ (matAct M₂ P) := by
  rw [matAct, matAct, matAct, toMvPoly_ofMvPoly (isBinHomog_mvPolySubst_toMvPoly M₂ P),
    mvPolySubst_mul, AlgHom.comp_apply]

/-- `matAct M` maps $0$ to $0$. -/
@[simp]
theorem matAct_zero {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matAct M (0 : HomogPoly2 d) = 0 := by
  have h0 : toMvPoly (0 : HomogPoly2 d) = 0 := by simp [toMvPoly]
  ext j
  simp [matAct, ofMvPoly, h0]

/-- Additivity of `matAct M` on `HomogPoly2 d`. -/
theorem matAct_add {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) (P Q : HomogPoly2 d) :
    matAct M (P + Q) = matAct M P + matAct M Q := by
  have hadd : toMvPoly (P + Q) = toMvPoly P + toMvPoly Q := by
    simp only [toMvPoly, homogPoly2_add_coeff, map_add, add_mul, Finset.sum_add_distrib]
  ext j
  simp [matAct, ofMvPoly, hadd]

/-- Complex-linearity of `matAct M` on `HomogPoly2 d`. -/
theorem matAct_smul {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (P : HomogPoly2 d) :
    matAct M (c • P) = c • matAct M P := by
  have hsmul : toMvPoly (c • P) = c • toMvPoly P := by
    simp only [toMvPoly, homogPoly2_smul_coeff, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [MvPolynomial.smul_eq_C_mul, map_mul]
    ring
  ext j
  simp [matAct, ofMvPoly, hsmul]

/-- Diagonal matrix `Matrix.diagonal ![u, v]` acts on `homogBasis d j` by $u^j v^{d - j}$. -/
theorem matAct_diagonal_homogBasis {d : ℕ} (u v : ℂ) (j : Fin (d + 1)) :
    matAct (Matrix.diagonal ![u, v]) (homogBasis d j) =
      (u ^ j.val * v ^ (d - j.val)) • homogBasis d j := by
  have hto : toMvPoly (homogBasis d j) =
      MvPolynomial.X 0 ^ j.val * MvPolynomial.X 1 ^ (d - j.val) := by
    simp [toMvPoly, homogBasis_coeff]
  have hsub : mvPolySubst (Matrix.diagonal ![u, v]) (toMvPoly (homogBasis d j)) =
      toMvPoly ((u ^ j.val * v ^ (d - j.val)) • homogBasis d j) := by
    rw [hto]
    simp only [mvPolySubst, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
      Fin.zero_eq_one_iff, Nat.succ_ne_self, not_false_eq_true, Fin.one_eq_zero_iff, map_zero,
      zero_mul, add_zero, zero_add, mul_pow, toMvPoly, homogPoly2_smul_coeff, homogBasis_coeff,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, map_mul, map_pow]
      ring
    · exact fun b _ hbj => by simp [hbj]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  rw [matAct, hsub, ofMvPoly_toMvPoly]

private lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext a b
  fin_cases a
  · fin_cases b
    · exact h00
    · exact h01
  · fin_cases b
    · exact h10
    · exact h11

/-- Scalar matrix $c \cdot I_2$ acts on `HomogPoly2 d` by $c^d$. -/
theorem matAct_scalar {d : ℕ} (c : ℂ) (P : HomogPoly2 d) :
    matAct (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) P = (c ^ d) • P := by
  have hdiag : c • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![c, c] :=
    matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
  rw [hdiag, eq_sum_homogBasis P]
  have hsum : ∀ s : Finset (Fin (d + 1)),
      matAct (Matrix.diagonal ![c, c]) (∑ j ∈ s, P.coeff j • homogBasis d j) =
        (c ^ d) • ∑ j ∈ s, P.coeff j • homogBasis d j := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j _ _ ih =>
        have hpow : c ^ j.val * c ^ (d - j.val) = c ^ d := by
          rw [← pow_add]
          congr 1
          have hlt := j.isLt
          omega
        rw [Finset.sum_cons, matAct_add, matAct_smul, matAct_diagonal_homogBasis, hpow, ih,
          smul_add, smul_comm]
  exact hsum Finset.univ

/-- The Weyl matrix $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ sends $e_j$ to
$(-1)^j e_{d - j}$. -/
theorem matAct_weylMat_homogBasis {d : ℕ} (j : Fin (d + 1)) :
    matAct (Matrix.of ![![(0 : ℂ), 1], ![-1, 0]]) (homogBasis d j) =
      ((-1 : ℂ) ^ j.val) • homogBasis d ⟨d - j.val, by omega⟩ := by
  let j' : Fin (d + 1) := ⟨d - j.val, by omega⟩
  have hto : toMvPoly (homogBasis d j) =
      MvPolynomial.X 0 ^ j.val * MvPolynomial.X 1 ^ (d - j.val) := by
    simp [toMvPoly, homogBasis_coeff]
  have hsub : mvPolySubst (Matrix.of ![![(0 : ℂ), 1], ![-1, 0]]) (toMvPoly (homogBasis d j)) =
      toMvPoly (((-1 : ℂ) ^ j.val) • homogBasis d j') := by
    have hjj : d - j'.val = j.val := by
      have hlt := j.isLt
      simp only [j']
      omega
    rw [hto]
    simp only [mvPolySubst, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, map_zero, zero_mul, zero_add, map_neg, map_one,
      neg_one_mul, one_mul, add_zero, toMvPoly, homogPoly2_smul_coeff, homogBasis_coeff,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j']
    · simp only [↓reduceIte, hjj]
      have hneg : (-MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ j.val =
          MvPolynomial.C ((-1 : ℂ) ^ j.val) * MvPolynomial.X 1 ^ j.val := by
        have h1 : (-MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) =
            MvPolynomial.C (-1 : ℂ) * MvPolynomial.X 1 := by simp
        rw [h1, mul_pow, ← map_pow]
      rw [hneg]
      ring
    · exact fun b _ hb => by simp [hb]
    · exact fun hj' => absurd (Finset.mem_univ j') hj'
  rw [matAct, hsub, ofMvPoly_toMvPoly]

/-- Embedding of $\mathbb{R}^\times$ into central units of $\mathbb{H}[\mathbb{R}]^\times$. -/
def realQuatUnit (r : ℝˣ) : ℍ[ℝ]ˣ :=
  Units.map (algebraMap ℝ ℍ[ℝ]).toMonoidHom r

/-- Embedding of $\mathbb{C}^\times$ into $\mathbb{H}[\mathbb{R}]^\times$ via
`Quaternion.ofComplex`. -/
def complexQuatUnit (z : ℂˣ) : ℍ[ℝ]ˣ :=
  Units.map Quaternion.ofComplex.toMonoidHom z

/-- Compatibility of `realQuatUnit` and `complexQuatUnit` via `realToComplexUnit`. -/
theorem complexQuatUnit_realToComplexUnit (r : ℝˣ) :
    complexQuatUnit (realToComplexUnit r) = realQuatUnit r :=
  Units.ext (Quaternion.ofComplex.commutes (r : ℝ))

/-- Under `Quaternion.toComplexMatrix`, `Quaternion.ofComplex z` maps to
`Matrix.diagonal ![z, star z]`. -/
theorem toComplexMatrix_ofComplex (z : ℂ) :
    Quaternion.toComplexMatrix (Quaternion.ofComplex z) = Matrix.diagonal ![z, star z] := by
  rw [Quaternion.toComplexMatrix_apply]
  exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp [Complex.ext_iff])

/-- Under `Quaternion.toComplexMatrix`, central scalars $r \in \mathbb{R}$ map to $r \cdot I_2$. -/
theorem toComplexMatrix_algebraMap (r : ℝ) :
    Quaternion.toComplexMatrix (algebraMap ℝ ℍ[ℝ] r) =
      (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [AlgHomClass.commutes Quaternion.toComplexMatrix r]
  exact matrix_fin2_ext
    (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])
    (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])

/-- Central-character-normalized action of $q \in \mathbb{H}[\mathbb{R}]^\times$ on `HomogPoly2 d`,
twisting `matAct` by $(\det)^{-(d / 2)}$ so degree $d = 2k - 2$ twists by $(\det)^{-(k - 1)}$. -/
def quatAct (d : ℕ) (q : ℍ[ℝ]ˣ) (P : HomogPoly2 d) : HomogPoly2 d :=
  ((Quaternion.toComplexMatrix (q : ℍ[ℝ])).det⁻¹ ^ (d / 2)) •
    matAct (Quaternion.toComplexMatrix (q : ℍ[ℝ])) P

/-- Identity unit $1 \in \mathbb{H}[\mathbb{R}]^\times$ acts trivially under `quatAct`. -/
@[simp]
theorem quatAct_one (d : ℕ) (P : HomogPoly2 d) : quatAct d 1 P = P := by
  simp [quatAct]

/-- Multiplicative associativity of `quatAct`. -/
theorem quatAct_mul (d : ℕ) (q₁ q₂ : ℍ[ℝ]ˣ) (P : HomogPoly2 d) :
    quatAct d (q₁ * q₂) P = quatAct d q₁ (quatAct d q₂ P) := by
  simp only [quatAct, Units.val_mul, map_mul, Matrix.det_mul, mul_inv, mul_pow, matAct_mul,
    matAct_smul, smul_smul]

/-- Genuine left multiplicative group action of $\mathbb{H}[\mathbb{R}]^\times$ on
`HomogPoly2 d`. -/
instance instMulActionQuatUnits (d) : MulAction ℍ[ℝ]ˣ (HomogPoly2 d) where
  smul := quatAct d
  one_smul := quatAct_one d
  mul_smul := quatAct_mul d

/-- Definitional bridge `q • P = quatAct d q P` on `HomogPoly2 d`. -/
theorem homogPoly2_quat_smul_def {d : ℕ} (q : ℍ[ℝ]ˣ) (P : HomogPoly2 d) :
    q • P = quatAct d q P := rfl

/-- Distributive group action of $\mathbb{H}[\mathbb{R}]^\times$ on `HomogPoly2 d`. -/
instance instDistribMulActionQuatUnits (d) : DistribMulAction ℍ[ℝ]ˣ (HomogPoly2 d) where
  smul_zero q := by
    change quatAct d q 0 = 0
    rw [quatAct, matAct_zero, smul_zero]
  smul_add q P Q := by
    change quatAct d q (P + Q) = quatAct d q P + quatAct d q Q
    rw [quatAct, quatAct, quatAct, matAct_add, smul_add]

/-- $\mathbb{C}$-linearity of the $\mathbb{H}[\mathbb{R}]^\times$-action on `HomogPoly2 d`. -/
instance instSMulCommClassQuatUnits (d) : SMulCommClass ℍ[ℝ]ˣ ℂ (HomogPoly2 d) where
  smul_comm q c P := by
    change quatAct d q (c • P) = c • quatAct d q P
    rw [quatAct, quatAct, matAct_smul, smul_comm]

/-- Central $\mathbb{R}^\times$-triviality on `HomogPoly2 (2 * k - 2)` ($k \ge 1$). -/
theorem realQuatUnit_smul {k : ℕ} (hk : 1 ≤ k) (r : ℝˣ) (P : HomogPoly2 (2 * k - 2)) :
    realQuatUnit r • P = P := by
  rw [homogPoly2_quat_smul_def]
  have hval : (realQuatUnit r : ℍ[ℝ]) = algebraMap ℝ ℍ[ℝ] (r : ℝ) := rfl
  have hr : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.ne_zero
  have hdiv : (2 * k - 2) / 2 = k - 1 := by omega
  have hdeg : 2 * k - 2 = 2 * (k - 1) := by omega
  have hsc : (((r : ℂ) ^ 2)⁻¹ ^ (k - 1)) * (r : ℂ) ^ (2 * k - 2) = 1 := by
    rw [hdeg, ← inv_pow, ← pow_mul, ← mul_pow, inv_mul_cancel₀ hr, one_pow]
  simp only [quatAct, hval, toComplexMatrix_algebraMap, matAct_scalar, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_one, mul_one, hdiv, smul_smul]
  rw [hsc, one_smul]

/-- Diagonal torus action of $\mathbb{C}^\times \hookrightarrow \mathbb{H}[\mathbb{R}]^\times$ on
`homogBasis (2 * k - 2) j` ($k \ge 1$): scales by $(z / \bar{z})^{j - (k - 1)}$. -/
theorem complexQuatUnit_smul_homogBasis {k : ℕ} (hk : 1 ≤ k) (z : ℂˣ)
    (j : Fin (2 * k - 2 + 1)) :
    complexQuatUnit z • homogBasis (2 * k - 2) j =
      torusPhase z ((j.val : ℤ) - ((k : ℤ) - 1)) • homogBasis (2 * k - 2) j := by
  rw [homogPoly2_quat_smul_def]
  have hval : (complexQuatUnit z : ℍ[ℝ]) = Quaternion.ofComplex (z : ℂ) := rfl
  have hdet : (Matrix.diagonal ![(z : ℂ), star (z : ℂ)]).det = (z : ℂ) * star (z : ℂ) := by
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  have hdiv : (2 * k - 2) / 2 = k - 1 := by omega
  simp only [quatAct, hval, toComplexMatrix_ofComplex, matAct_diagonal_homogBasis, hdet, hdiv,
    smul_smul]
  congr 1
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hsz : star (z : ℂ) ≠ 0 := coe_star_ne_zero z
  have ha : ((z : ℂ)⁻¹ ^ (k - 1)) * (z : ℂ) ^ j.val =
      (z : ℂ) ^ ((j.val : ℤ) - ((k : ℤ) - 1)) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_add₀ hz]
    congr 1
    omega
  have hb : ((star (z : ℂ))⁻¹ ^ (k - 1)) * (star (z : ℂ)) ^ (2 * k - 2 - j.val) =
      (star (z : ℂ)) ^ (-((j.val : ℤ) - ((k : ℤ) - 1))) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_add₀ hsz]
    congr 1
    have hlt := j.isLt
    omega
  calc
    ((z : ℂ) * star (z : ℂ))⁻¹ ^ (k - 1) *
        ((z : ℂ) ^ j.val * star (z : ℂ) ^ (2 * k - 2 - j.val))
      = ((z : ℂ)⁻¹ ^ (k - 1) * (z : ℂ) ^ j.val) *
          ((star (z : ℂ))⁻¹ ^ (k - 1) * star (z : ℂ) ^ (2 * k - 2 - j.val)) := by
        rw [mul_inv, mul_pow]
        ring
    _ = (z : ℂ) ^ ((j.val : ℤ) - ((k : ℤ) - 1)) *
          (star (z : ℂ)) ^ (-((j.val : ℤ) - ((k : ℤ) - 1))) := by rw [ha, hb]
    _ = torusPhase z ((j.val : ℤ) - ((k : ℤ) - 1)) := by
        rw [torusPhase, div_eq_mul_inv, mul_zpow, inv_zpow, zpow_neg]

/-- Action of `TauCeti.Quaternion.jUnit` on `homogBasis d j`: sends $e_j$ to $(-1)^j e_{d - j}$. -/
theorem jUnit_smul_homogBasis (d : ℕ) (j : Fin (d + 1)) :
    TauCeti.Quaternion.jUnit • homogBasis d j =
      ((-1 : ℂ) ^ j.val) • homogBasis d ⟨d - j.val, by omega⟩ := by
  rw [homogPoly2_quat_smul_def]
  have hjmat : Quaternion.toComplexMatrix (TauCeti.Quaternion.jUnit : ℍ[ℝ]) =
      Matrix.of ![![(0 : ℂ), 1], ![-1, 0]] := by
    rw [TauCeti.Quaternion.coe_jUnit, Quaternion.toComplexMatrix_apply]
    exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
  have hdet : (Matrix.of ![![(0 : ℂ), 1], ![-1, 0]]).det = 1 := by simp [Matrix.det_fin_two]
  simp only [quatAct, hjmat, hdet, inv_one, one_pow, one_smul, matAct_weylMat_homogBasis]

/-! ### 3. Toric Hom-space dichotomy on `ℍ[ℝ]ˣ` and `SU(2)`-invariant binomial norm -/

/-- Space $\mathrm{Hom}_{\mathbb{C}^\times}(\pi_\infty^B, \chi_m)$ of $\mathbb{C}$-linear
functionals $\ell : \mathrm{HomogPoly2}(2k - 2) \to \mathbb{C}$ satisfying
$\ell(\iota_{\mathbb{C}}(z) \cdot P) = (z / \bar{z})^m \ell(P)$ for $z \in \mathbb{C}^\times$. -/
def QuatToricHom (k : ℕ) (m : ℤ) : Submodule ℂ (HomogPoly2 (2 * k - 2) →ₗ[ℂ] ℂ) where
  carrier := {ℓ | ∀ (z : ℂˣ) (P : HomogPoly2 (2 * k - 2)),
    ℓ (complexQuatUnit z • P) = torusPhase z m * ℓ P}
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ z P := by simp only [LinearMap.add_apply, h₁ z P, h₂ z P, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} h z P := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h z P]
    ring

/-- Membership criterion for `QuatToricHom k m`. -/
theorem mem_quatToricHom_iff {k : ℕ} {m : ℤ} {ℓ : HomogPoly2 (2 * k - 2) →ₗ[ℂ] ℂ} :
    ℓ ∈ QuatToricHom k m ↔ ∀ (z : ℂˣ) (P : HomogPoly2 (2 * k - 2)),
      ℓ (complexQuatUnit z • P) = torusPhase z m * ℓ P :=
  Iff.rfl

/-- Every $\ell \in \mathrm{QuatToricHom}(k, m)$ vanishes on basis vectors of weight $\neq m$. -/
theorem quatToricHom_apply_homogBasis_eq_zero {k : ℕ} (hk : 1 ≤ k) {m : ℤ}
    {ℓ : HomogPoly2 (2 * k - 2) →ₗ[ℂ] ℂ} (hℓ : ℓ ∈ QuatToricHom k m)
    (j : Fin (2 * k - 2 + 1)) (hj : (j.val : ℤ) - ((k : ℤ) - 1) ≠ m) :
    ℓ (homogBasis (2 * k - 2) j) = 0 := by
  have heq := hℓ pythagoreanUnit (homogBasis (2 * k - 2) j)
  rw [complexQuatUnit_smul_homogBasis hk, LinearMap.map_smul, smul_eq_mul] at heq
  have hsub : (torusPhase pythagoreanUnit ((j.val : ℤ) - ((k : ℤ) - 1)) -
      torusPhase pythagoreanUnit m) * ℓ (homogBasis (2 * k - 2) j) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hsub with hphase | hval
  · exact absurd (torusPhase_pythagoreanUnit_inj (sub_eq_zero.mp hphase)) hj
  · exact hval

/-- Coordinate linear map $P \mapsto P_j$ on `HomogPoly2 d`. -/
def homogCoordLM (d : ℕ) (j : Fin (d + 1)) : HomogPoly2 d →ₗ[ℂ] ℂ where
  toFun P := P.coeff j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical coordinate toric linear form $\ell_{k, m}(P) = P_{m + k - 1}$ in
`QuatToricHom k m` when $|m| < k$. -/
def quatToricFunctional (k : ℕ) (m : ℤ) (hk : 1 ≤ k) (hm : m.natAbs < k) :
    QuatToricHom k m :=
  ⟨homogCoordLM (2 * k - 2) ⟨(m + ((k : ℤ) - 1)).toNat, by omega⟩, by
    let j0 : Fin (2 * k - 2 + 1) := ⟨(m + ((k : ℤ) - 1)).toNat, by omega⟩
    intro z P
    change homogCoordLM (2 * k - 2) j0 (complexQuatUnit z • P) =
      torusPhase z m * homogCoordLM (2 * k - 2) j0 P
    rw [eq_sum_homogBasis P, Finset.smul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_comm, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      complexQuatUnit_smul_homogBasis hk, LinearMap.map_smul, smul_eq_mul]
    by_cases hjj : j = j0
    · subst hjj
      have hidx : (j0.val : ℤ) - ((k : ℤ) - 1) = m := by
        simp only [j0]
        omega
      rw [hidx]
      ring
    · have hzero : homogCoordLM (2 * k - 2) j0 (homogBasis (2 * k - 2) j) = 0 := by
        simp [homogCoordLM, homogBasis_coeff, Ne.symm hjj]
      rw [hzero]
      ring⟩

/-- Evaluation map $\ell \mapsto \ell(e_j)$ on `QuatToricHom k m`. -/
def quatToricEvalLM (k : ℕ) (m : ℤ) (j : Fin (2 * k - 2 + 1)) : QuatToricHom k m →ₗ[ℂ] ℂ where
  toFun ℓ := ℓ.1 (homogBasis (2 * k - 2) j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit linear equivalence `QuatToricHom k m ≃ₗ[ℂ] ℂ` for $1 \le k$ and $|m| < k$. -/
def quatToricHomEquiv (k : ℕ) (m : ℤ) (hk : 1 ≤ k) (hm : m.natAbs < k) :
    QuatToricHom k m ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (quatToricEvalLM k m ⟨(m + ((k : ℤ) - 1)).toNat, by omega⟩)
    ⟨by
      let j0 : Fin (2 * k - 2 + 1) := ⟨(m + ((k : ℤ) - 1)).toNat, by omega⟩
      intro ℓ₁ ℓ₂ h
      change ℓ₁.1 (homogBasis (2 * k - 2) j0) = ℓ₂.1 (homogBasis (2 * k - 2) j0) at h
      ext P
      rw [eq_sum_homogBasis P, map_sum, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [LinearMap.map_smul, LinearMap.map_smul]
      by_cases hjj : j = j0
      · subst hjj
        rw [h]
      · have hjne : (j.val : ℤ) - ((k : ℤ) - 1) ≠ m := by
          intro heq
          apply hjj
          ext
          simp only [j0]
          omega
        rw [quatToricHom_apply_homogBasis_eq_zero hk ℓ₁.2 j hjne,
          quatToricHom_apply_homogBasis_eq_zero hk ℓ₂.2 j hjne],
    by
      let j0 : Fin (2 * k - 2 + 1) := ⟨(m + ((k : ℤ) - 1)).toNat, by omega⟩
      intro c
      refine ⟨c • quatToricFunctional k m hk hm, ?_⟩
      change c * (homogBasis (2 * k - 2) j0).coeff j0 = c
      simp [homogBasis_coeff]⟩

/-- When $1 \le k$ and $|m| < k$, $\dim_{\mathbb{C}} \mathrm{QuatToricHom}(k, m) = 1$. -/
theorem finrank_quatToricHom_of_lt {k : ℕ} {m : ℤ} (hk : 1 ≤ k) (hm : m.natAbs < k) :
    Module.finrank ℂ (QuatToricHom k m) = 1 := by
  rw [LinearEquiv.finrank_eq (quatToricHomEquiv k m hk hm), Module.finrank_self]

/-- When $1 \le k$ and $k \le |m|$, `QuatToricHom k m` is zero (`Subsingleton`). -/
theorem subsingleton_quatToricHom_of_le {k : ℕ} {m : ℤ} (hk : 1 ≤ k) (hm : k ≤ m.natAbs) :
    Subsingleton (QuatToricHom k m) := by
  refine ⟨fun ℓ₁ ℓ₂ => ?_⟩
  ext P
  rw [eq_sum_homogBasis P, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hjne : (j.val : ℤ) - ((k : ℤ) - 1) ≠ m := by
    have hlt := j.isLt
    omega
  rw [LinearMap.map_smul, LinearMap.map_smul,
    quatToricHom_apply_homogBasis_eq_zero hk ℓ₁.2 j hjne,
    quatToricHom_apply_homogBasis_eq_zero hk ℓ₂.2 j hjne]

/-- When $1 \le k$ and $k \le |m|$, $\dim_{\mathbb{C}} \mathrm{QuatToricHom}(k, m) = 0$. -/
theorem finrank_quatToricHom_of_le {k : ℕ} {m : ℤ} (hk : 1 ≤ k) (hm : k ≤ m.natAbs) :
    Module.finrank ℂ (QuatToricHom k m) = 0 := by
  have _ := subsingleton_quatToricHom_of_le hk hm
  exact Module.finrank_zero_of_subsingleton

/-- Binomial Hermitian inner product $\sum_{j=0}^{d} \binom{d}{j}^{-1} \overline{P_j} Q_j$ on
`HomogPoly2 d`. -/
def binomInner {d : ℕ} (P Q : HomogPoly2 d) : ℂ :=
  ∑ j : Fin (d + 1), ((Nat.choose d j.val : ℂ))⁻¹ * star (P.coeff j) * Q.coeff j

/-- Squared $\mathrm{SU}(2)$-invariant binomial Hermitian norm
$\sum_{j=0}^{d} \binom{d}{j}^{-1} |P_j|^2$ on `HomogPoly2 d`. -/
def binomNormSq {d : ℕ} (P : HomogPoly2 d) : ℝ :=
  ∑ j : Fin (d + 1), ((Nat.choose d j.val : ℝ))⁻¹ * Complex.normSq (P.coeff j)

/-- Squared binomial norm of `homogBasis d j` equals $\binom{d}{j}^{-1}$. -/
@[simp]
theorem binomNormSq_homogBasis (d : ℕ) (j : Fin (d + 1)) :
    binomNormSq (homogBasis d j) = ((Nat.choose d j.val : ℝ))⁻¹ := by
  simp [binomNormSq, homogBasis_coeff]

/-- Conjugate symmetry of `binomInner`. -/
theorem binomInner_conj_symm {d : ℕ} (P Q : HomogPoly2 d) :
    star (binomInner P Q) = binomInner Q P := by
  simp only [binomInner, RCLike.star_def, map_sum, map_mul, map_inv₀, map_natCast, conj_conj]
  refine Finset.sum_congr rfl (fun _ _ => by ring)

/-- Self-pairing `binomInner P P` equals `(binomNormSq P : ℂ)`. -/
theorem binomInner_self_eq_binomNormSq {d : ℕ} (P : HomogPoly2 d) :
    binomInner P P = (binomNormSq P : ℂ) := by
  simp only [binomInner, binomNormSq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_assoc, RCLike.star_def, mul_comm ((starRingEnd ℂ) (P.coeff j)) (P.coeff j),
    Complex.mul_conj]

/-- Nonnegativity of `binomNormSq`. -/
theorem binomNormSq_nonneg {d : ℕ} (P : HomogPoly2 d) : 0 ≤ binomNormSq P :=
  Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Complex.normSq_nonneg _))

/-- Torus invariance of `binomInner` on `HomogPoly2 (2 * k - 2)` under $z \in \mathbb{C}^\times$. -/
theorem binomInner_complexQuatUnit_smul {k : ℕ} (hk : 1 ≤ k) (z : ℂˣ)
    (P Q : HomogPoly2 (2 * k - 2)) :
    binomInner (complexQuatUnit z • P) (complexQuatUnit z • Q) = binomInner P Q := by
  have hcoeff : ∀ (R : HomogPoly2 (2 * k - 2)) (j : Fin (2 * k - 2 + 1)),
      (complexQuatUnit z • R).coeff j =
        torusPhase z ((j.val : ℤ) - ((k : ℤ) - 1)) * R.coeff j := by
    intro R j
    conv_lhs => rw [eq_sum_homogBasis R]
    rw [Finset.smul_sum, homogPoly2_sum_coeff, Finset.sum_eq_single j]
    · rw [smul_comm, homogPoly2_smul_coeff, complexQuatUnit_smul_homogBasis hk,
        homogPoly2_smul_coeff, homogBasis_coeff]
      simp [mul_comm]
    · intro b _ hbj
      rw [smul_comm, homogPoly2_smul_coeff, complexQuatUnit_smul_homogBasis hk,
        homogPoly2_smul_coeff, homogBasis_coeff]
      simp [Ne.symm hbj]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  simp only [binomInner, hcoeff, star_mul', star_torusPhase]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  set m := (j.val : ℤ) - ((k : ℤ) - 1)
  have hunit : torusPhase z (-m) * torusPhase z m = 1 := by
    rw [← torusPhase_add, neg_add_cancel, torusPhase_zero]
  calc
    ((Nat.choose (2 * k - 2) j.val : ℂ))⁻¹ * (torusPhase z (-m) * star (P.coeff j)) *
        (torusPhase z m * Q.coeff j)
      = (torusPhase z (-m) * torusPhase z m) *
          (((Nat.choose (2 * k - 2) j.val : ℂ))⁻¹ * star (P.coeff j) * Q.coeff j) := by ring
    _ = ((Nat.choose (2 * k - 2) j.val : ℂ))⁻¹ * star (P.coeff j) * Q.coeff j := by
        rw [hunit, one_mul]

/-- Unitary invariance of `binomInner` under `TauCeti.Quaternion.jUnit`. -/
theorem binomInner_jUnit_smul {d : ℕ} (P Q : HomogPoly2 d) :
    binomInner (TauCeti.Quaternion.jUnit • P) (TauCeti.Quaternion.jUnit • Q) = binomInner P Q := by
  let rev : Fin (d + 1) ≃ Fin (d + 1) :=
    { toFun := fun r => ⟨d - r.val, by omega⟩
      invFun := fun r => ⟨d - r.val, by omega⟩
      left_inv := fun r => Fin.ext (by
        have hlt := r.isLt
        dsimp
        omega)
      right_inv := fun r => Fin.ext (by
        have hlt := r.isLt
        dsimp
        omega) }
  have hcoeff : ∀ (R : HomogPoly2 d) (j : Fin (d + 1)),
      (TauCeti.Quaternion.jUnit • R).coeff j =
        ((-1 : ℂ) ^ (rev j).val) * R.coeff (rev j) := by
    intro R j
    conv_lhs => rw [eq_sum_homogBasis R]
    rw [Finset.smul_sum, homogPoly2_sum_coeff, Finset.sum_eq_single (rev j)]
    · rw [smul_comm, homogPoly2_smul_coeff, jUnit_smul_homogBasis]
      have hrev : (⟨d - (rev j).val, by omega⟩ : Fin (d + 1)) = j := rev.apply_symm_apply j
      rw [hrev, homogPoly2_smul_coeff, homogBasis_coeff]
      simp [mul_comm]
    · intro b _ hbj
      rw [smul_comm, homogPoly2_smul_coeff, jUnit_smul_homogBasis]
      have hne : j ≠ ⟨d - b.val, by omega⟩ := fun heq => by
        apply hbj
        calc b = rev (rev b) := (rev.left_inv b).symm
          _ = rev j := congrArg rev heq.symm
      rw [homogPoly2_smul_coeff, homogBasis_coeff]
      simp [hne]
    · exact fun hj => absurd (Finset.mem_univ _) hj
  simp only [binomInner, hcoeff, star_mul', star_pow, star_neg, star_one]
  rw [← Equiv.sum_comp rev.symm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hrr : rev (rev.symm r) = r := rev.apply_symm_apply r
  have hchoose : Nat.choose d (rev.symm r).val = Nat.choose d r.val :=
    Nat.choose_symm (Nat.le_of_lt_succ r.isLt)
  have hsign : (-1 : ℂ) ^ r.val * (-1 : ℂ) ^ r.val = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hrr, hchoose]
  calc
    ((Nat.choose d r.val : ℂ))⁻¹ * ((-1 : ℂ) ^ r.val * star (P.coeff r)) *
        ((-1 : ℂ) ^ r.val * Q.coeff r)
      = ((-1 : ℂ) ^ r.val * (-1 : ℂ) ^ r.val) *
          (((Nat.choose d r.val : ℂ))⁻¹ * star (P.coeff r) * Q.coeff r) := by ring
    _ = ((Nat.choose d r.val : ℂ))⁻¹ * star (P.coeff r) * Q.coeff r := by rw [hsign, one_mul]

/-- Explicit quaternion unit $i = \iota_{\mathbb{C}}(i) \in \mathbb{H}[\mathbb{R}]^\times$. -/
def iQuatUnit : ℍ[ℝ]ˣ :=
  complexQuatUnit (Units.mk0 Complex.I Complex.I_ne_zero)

/-- Unitary invariance of `binomNormSq` on `HomogPoly2 (2 * k - 2)` under all
$z \in \mathbb{C}^\times$, $i$, and $j$. -/
theorem binomNormSq_unitary_invariance {k : ℕ} (hk : 1 ≤ k) (z : ℂˣ)
    (P : HomogPoly2 (2 * k - 2)) :
    binomNormSq (complexQuatUnit z • P) = binomNormSq P ∧
      binomNormSq (iQuatUnit • P) = binomNormSq P ∧
      binomNormSq (TauCeti.Quaternion.jUnit • P) = binomNormSq P := by
  have hz : binomNormSq (complexQuatUnit z • P) = binomNormSq P :=
    Complex.ofReal_injective (by
      rw [← binomInner_self_eq_binomNormSq, ← binomInner_self_eq_binomNormSq,
        binomInner_complexQuatUnit_smul hk])
  have hi : binomNormSq (iQuatUnit • P) = binomNormSq P :=
    Complex.ofReal_injective (by
      rw [← binomInner_self_eq_binomNormSq, ← binomInner_self_eq_binomNormSq, iQuatUnit,
        binomInner_complexQuatUnit_smul hk])
  have hj : binomNormSq (TauCeti.Quaternion.jUnit • P) = binomNormSq P :=
    Complex.ofReal_injective (by
      rw [← binomInner_self_eq_binomNormSq, ← binomInner_self_eq_binomNormSq,
        binomInner_jUnit_smul])
  exact ⟨hz, hi, hj⟩

/-- Normalized central toric norm ratio $\binom{2k - 2}{k - 1}$ at $m = 0$. -/
def toricNormRatio (k : ℕ) : ℝ :=
  (Nat.choose (2 * k - 2) (k - 1) : ℝ)

/-- In weight $2$ ($k = 1$), `toricNormRatio 1 = 1`. -/
@[simp]
theorem toricNormRatio_one : toricNormRatio 1 = 1 := by norm_num [toricNormRatio]

/-- In weight $4$ ($k = 2$), `toricNormRatio 2 = 2`. -/
@[simp]
theorem toricNormRatio_two : toricNormRatio 2 = 2 := by norm_num [toricNormRatio]

/-- Sharp toric norm identity on the $m = 0$ invariant line $\mathbb{C} \cdot e_{k - 1}$ and
global operator-norm bound $|\ell_{k, 0}(P)|^2 \le \mathrm{toricNormRatio}(k) \cdot \|P\|^2$. -/
theorem normSq_quatToricFunctional_zero (k : ℕ) (hk : 1 ≤ k) :
    let hm : (0 : ℤ).natAbs < k := by omega
    let e0 := homogBasis (2 * k - 2) ⟨k - 1, by omega⟩
    (∀ c : ℂ, Complex.normSq ((quatToricFunctional k 0 hk hm).1 (c • e0)) =
      toricNormRatio k * binomNormSq (c • e0)) ∧
    (∀ P : HomogPoly2 (2 * k - 2), Complex.normSq ((quatToricFunctional k 0 hk hm).1 P) ≤
      toricNormRatio k * binomNormSq P) := by
  intro hm e0
  let j0 : Fin (2 * k - 2 + 1) := ⟨k - 1, by omega⟩
  have hj0 : (⟨((0 : ℤ) + ((k : ℤ) - 1)).toNat, by omega⟩ : Fin (2 * k - 2 + 1)) = j0 :=
    Fin.ext (by
      simp only [j0]
      omega)
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * k - 2) (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  constructor
  · intro c
    have hval : (quatToricFunctional k 0 hk hm).1 (c • e0) = c := by
      change (c • e0).coeff ⟨((0 : ℤ) + ((k : ℤ) - 1)).toNat, by omega⟩ = c
      rw [hj0]
      simp [e0, j0, homogBasis_coeff]
    have hnorm : binomNormSq (c • e0) =
        ((Nat.choose (2 * k - 2) (k - 1) : ℝ))⁻¹ * Complex.normSq c := by
      simp only [binomNormSq, e0, homogPoly2_smul_coeff, homogBasis_coeff, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single j0]
      · simp [j0]
      · intro b _ hbj
        have hne : b ≠ ⟨k - 1, by omega⟩ := hbj
        simp [hne]
      · exact fun hmem => absurd (Finset.mem_univ j0) hmem
    rw [hval, hnorm, toricNormRatio, ← mul_assoc, mul_inv_cancel₀ hchoose_pos.ne', one_mul]
  · intro P
    have hval : (quatToricFunctional k 0 hk hm).1 P = P.coeff j0 := by
      change P.coeff ⟨((0 : ℤ) + ((k : ℤ) - 1)).toNat, by omega⟩ = P.coeff j0
      rw [hj0]
    have hterm : ((Nat.choose (2 * k - 2) j0.val : ℝ))⁻¹ * Complex.normSq (P.coeff j0) ≤
        binomNormSq P := by
      rw [binomNormSq]
      exact Finset.single_le_sum
        (f := fun b : Fin (2 * k - 2 + 1) =>
          ((Nat.choose (2 * k - 2) b.val : ℝ))⁻¹ * Complex.normSq (P.coeff b))
        (fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Complex.normSq_nonneg _))
        (Finset.mem_univ j0)
    have hmul := mul_le_mul_of_nonneg_left hterm hchoose_pos.le
    simpa [hval, toricNormRatio, j0, ← mul_assoc, mul_inv_cancel₀ hchoose_pos.ne'] using hmul

/-- Identity element `1` in the archimedean Cartan torus `CartanTorus`. -/
def cartanTorusOne : CartanTorus := 1

/-- Quarter-turn imaginary unit `i` in the archimedean Cartan torus `CartanTorus`. -/
def cartanTorusImagUnit : CartanTorus := ⟨Units.mk0 Complex.I Complex.I_ne_zero⟩

/-- Constant basis polynomial `1` in the weight-`2` (`d = 0`) space `HomogPoly2 0`. -/
def weightTwoConstPoly : HomogPoly2 0 := homogBasis 0 0

/-- Balanced torus-invariant monomial `X₀ X₁` in the weight-`4` (`d = 2`) space `HomogPoly2 2`. -/
def weightFourBalancedPoly : HomogPoly2 2 := homogBasis 2 1

end Automorphic.ArchimedeanToric
