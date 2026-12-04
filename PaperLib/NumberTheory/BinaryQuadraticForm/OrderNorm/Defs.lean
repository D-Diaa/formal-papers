module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Norm

/-!
# Order Norm Forms, Completing the Square, and Ideal Norms

This module provides the foundational algebraic and quadratic-order norm-form layer for
`PaperLib.NumberTheory.BinaryQuadraticForm.OrderNorm` under standard Lean axioms:

* characteristic-free completing-the-square identities, inverse recovery, homogeneous scaling, and
  automatic primitivity of representations on squarefree targets;
* the rational oriented norm form `basisNormForm α β` on $\mathbb{Q}(\sqrt{D})$, its evaluation
  and unimodular $\mathrm{SL}_2(\mathbb{Z})$ transformation laws, and its agreement with
  $a \cdot f_{\mathbb{Q}}$ on canonical form generators;
* the absolute norm `absNormIntegralIdeal` ($[\mathcal{O}_D : I]$) of integral ideals of
  $\mathcal{O}_D$, its $k^2$-scaling under principal integer multiplication $k I$, and the
  integrality criterion for invertible fractional ideals.

## Main declarations

- `TauCeti.BinaryQuadraticForm.four_mul_a_mul_eval`,
  `TauCeti.BinaryQuadraticForm.four_mul_a_mul_eval_of_discrim_eq_neg`,
  `TauCeti.BinaryQuadraticForm.eval_mul_args`,
  `TauCeti.BinaryQuadraticForm.eval_completed_square_inv`,
  `TauCeti.BinaryQuadraticForm.exists_eval_eq_iff_exists_sq_add_mul_sq`,
  `TauCeti.BinaryQuadraticForm.isCoprime_of_eval_eq_of_squarefree`,
  `TauCeti.BinaryQuadraticForm.exists_eval_eq_iff_exists_isCoprime_of_squarefree`
- `TauCeti.BinaryQuadraticForm.basisNormForm`,
  `TauCeti.BinaryQuadraticForm.basisNormForm_def`,
  `TauCeti.BinaryQuadraticForm.basisNormForm_a`,
  `TauCeti.BinaryQuadraticForm.basisNormForm_b`,
  `TauCeti.BinaryQuadraticForm.basisNormForm_c`,
  `TauCeti.BinaryQuadraticForm.eval_basisNormForm_eq_norm`,
  `TauCeti.BinaryQuadraticForm.norm_smul_add_smul_eq_eval_basisNormForm`,
  `TauCeti.BinaryQuadraticForm.discrim_basisNormForm`,
  `TauCeti.BinaryQuadraticForm.basisNormForm_mul_left`,
  `TauCeti.BinaryQuadraticForm.basisNormForm_zsmul_change`,
  `TauCeti.BinaryQuadraticForm.basisNormForm_idealGenerators`,
  `TauCeti.BinaryQuadraticForm.im_mul_star_idealGenerator`
- `TauCeti.QuadraticOrder.absNormIntegralIdeal`,
  `TauCeti.QuadraticOrder.absNormIntegralIdeal_def`,
  `TauCeti.QuadraticOrder.absNormIntegralIdeal_fractionalIdeal`,
  `TauCeti.QuadraticOrder.absNormIntegralIdeal_spanSingleton_natCast_mul`,
  `TauCeti.BinaryQuadraticForm.exists_nat_pos_invertibleFractionalIdeal_eq_of_le_one`
-/

public section

open FractionalIdeal MulAction QuadraticAlgebra
open scoped MatrixGroups nonZeroDivisors

namespace TauCeti.BinaryQuadraticForm

/-! ### 1. Completing the Square and Homogeneous Scaling on Representations -/

section CompletingSquare

variable {R : Type*} [CommRing R]

/-- **Completing-the-square identity**: over any commutative ring $R$, every binary quadratic form
$f = (a, b, c)$ satisfies $4 a f(x, y) = (2 a x + b y)^2 - \mathrm{disc}(f) y^2$. -/
theorem four_mul_a_mul_eval (f : BinaryQuadraticForm R) (x y : R) :
    4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 - f.discrim * y ^ 2 := by
  simp only [eval_def, discrim_def, _root_.discrim]
  ring

/-- **Completing-the-square identity at discriminant $-D$**: when $\mathrm{disc}(f) = -D$,
$4 a f(x, y) = (2 a x + b y)^2 + D y^2$. -/
theorem four_mul_a_mul_eval_of_discrim_eq_neg (f : BinaryQuadraticForm R) {D : R}
    (hf : f.discrim = -D) (x y : R) :
    4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 + D * y ^ 2 := by
  rw [four_mul_a_mul_eval, hf, neg_mul, sub_neg_eq_add]

/-- **Homogeneous quadratic scaling**: over any commutative ring $R$,
$f(k x, k y) = k^2 f(x, y)$. -/
@[simp, grind =]
theorem eval_mul_args (f : BinaryQuadraticForm R) (k x y : R) :
    f.eval (k * x) (k * y) = k ^ 2 * f.eval x y := by
  simp only [eval_def]
  ring

end CompletingSquare

section IntCompletingSquare

/-- **Explicit inverse of completing the square**: if $X^2 + D Y^2 = 4 a m$ and $2 a \mid X - b Y$
for an integral binary quadratic form $f$ of discriminant $\mathrm{disc}(f) = -D$ with $a \neq 0$,
then setting $x = (X - b Y) / (2 a)$ and $y = Y$ yields $2 a x + b y = X$ and $f(x, y) = m$. -/
theorem eval_completed_square_inv {f : BinaryQuadraticForm ℤ} {D m X Y : ℤ}
    (hf : f.discrim = -D) (ha : f.a ≠ 0)
    (hsq : X ^ 2 + D * Y ^ 2 = 4 * f.a * m) (hdvd : (2 * f.a) ∣ (X - f.b * Y)) :
    2 * f.a * ((X - f.b * Y) / (2 * f.a)) + f.b * Y = X ∧
      f.eval ((X - f.b * Y) / (2 * f.a)) Y = m := by
  have hmul : 2 * f.a * ((X - f.b * Y) / (2 * f.a)) = X - f.b * Y := Int.mul_ediv_cancel' hdvd
  have hlin : 2 * f.a * ((X - f.b * Y) / (2 * f.a)) + f.b * Y = X := by linarith
  refine ⟨hlin, ?_⟩
  have h4a : 4 * f.a ≠ 0 := mul_ne_zero (by decide) ha
  apply mul_left_cancel₀ h4a
  rw [four_mul_a_mul_eval_of_discrim_eq_neg f hf, hlin, hsq]

/-- **Completing-the-square solution equivalence**: for an integral binary quadratic form $f$ with
$\mathrm{disc}(f) = -D$ and $a \neq 0$, an integer $m$ is represented by $f$ if and only if there
exist integers $X, Y$ such that $X^2 + D Y^2 = 4 a m$ and $2 a \mid X - b Y$. -/
theorem exists_eval_eq_iff_exists_sq_add_mul_sq {f : BinaryQuadraticForm ℤ} {D m : ℤ}
    (hf : f.discrim = -D) (ha : f.a ≠ 0) :
    (∃ x y : ℤ, f.eval x y = m) ↔
      ∃ X Y : ℤ, X ^ 2 + D * Y ^ 2 = 4 * f.a * m ∧ (2 * f.a) ∣ (X - f.b * Y) := by
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨2 * f.a * x + f.b * y, y, ?_, ⟨x, by ring⟩⟩
    exact (four_mul_a_mul_eval_of_discrim_eq_neg f hf x y).symm
  · rintro ⟨X, Y, hsq, hdvd⟩
    exact ⟨(X - f.b * Y) / (2 * f.a), Y, (eval_completed_square_inv hf ha hsq hdvd).2⟩

/-- **Automatic primitivity on squarefree targets**: if $m \in \mathbb{N}$ is squarefree and
$f(x, y) = m$, then $x$ and $y$ are coprime. -/
theorem isCoprime_of_eval_eq_of_squarefree {f : BinaryQuadraticForm ℤ} {m : ℕ}
    (hsf : Squarefree m) {x y : ℤ} (heval : f.eval x y = (m : ℤ)) :
    IsCoprime x y := by
  have hm0 : m ≠ 0 := hsf.ne_zero
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h0
    rw [h0.1, h0.2, eval_def] at heval
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at heval
    exact hm0 (Nat.cast_eq_zero.mp heval.symm)
  obtain ⟨u, v, _, _, _, hscale⟩ := exists_isCoprime_eval_eq_gcd_sq_mul f x y hne
  have hdvdZ : ((Int.gcd x y : ℤ) ^ 2) ∣ (m : ℤ) := ⟨f.eval u v, heval.symm.trans hscale⟩
  have hdvdN : Int.gcd x y * Int.gcd x y ∣ m := by
    rw [← sq]
    exact Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow] using hdvdZ)
  have hg1 : Int.gcd x y = 1 := Nat.isUnit_iff.mp (hsf (Int.gcd x y) hdvdN)
  rwa [Int.isCoprime_iff_gcd_eq_one]

/-- On any squarefree target $m \in \mathbb{N}$, representability by $f$ coincides with primitive
representability by $f$. -/
theorem exists_eval_eq_iff_exists_isCoprime_of_squarefree {f : BinaryQuadraticForm ℤ} {m : ℕ}
    (hsf : Squarefree m) :
    (∃ x y : ℤ, f.eval x y = (m : ℤ)) ↔
      ∃ x y : ℤ, IsCoprime x y ∧ f.eval x y = (m : ℤ) :=
  ⟨fun ⟨x, y, h⟩ ↦ ⟨x, y, isCoprime_of_eval_eq_of_squarefree hsf h, h⟩,
    fun ⟨x, y, _, h⟩ ↦ ⟨x, y, h⟩⟩

end IntCompletingSquare

/-! ### 2. Rational Basis Norm Form and Ideal Index Scaling -/

section BasisNormForm

/-- **Oriented norm form of a pair of elements** $\alpha, \beta \in \mathbb{Q}(\sqrt{D})$: the
rational binary quadratic form
$Q_{\alpha, \beta}(x, y) = \mathrm{N}(x \alpha - y \beta) =
\mathrm{N}(\alpha) x^2 - \mathrm{Tr}(\alpha \bar{\beta}) x y + \mathrm{N}(\beta) y^2$,
whose sign convention matches `TauCeti.BinaryQuadraticForm.norm_idealGenerators`. -/
def basisNormForm {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) : BinaryQuadraticForm ℚ :=
  ⟨QuadraticAlgebra.norm α, -QuadraticAlgebra.trace (α * star β), QuadraticAlgebra.norm β⟩

/-- Definitional formula for `basisNormForm`. -/
theorem basisNormForm_def {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    basisNormForm α β =
      ⟨QuadraticAlgebra.norm α, -QuadraticAlgebra.trace (α * star β),
        QuadraticAlgebra.norm β⟩ := by rw [basisNormForm]

@[simp, grind =]
theorem basisNormForm_a {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    (basisNormForm α β).a = QuadraticAlgebra.norm α := by rw [basisNormForm]

@[simp, grind =]
theorem basisNormForm_b {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    (basisNormForm α β).b = -QuadraticAlgebra.trace (α * star β) := by rw [basisNormForm]

@[simp, grind =]
theorem basisNormForm_c {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    (basisNormForm α β).c = QuadraticAlgebra.norm β := by rw [basisNormForm]

/-- Evaluating `basisNormForm α β` at $(x, y) \in \mathbb{Q}^2$ computes
$\mathrm{N}(x \alpha - y \beta)$. -/
@[simp, grind =]
theorem eval_basisNormForm_eq_norm {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) (x y : ℚ) :
    (basisNormForm α β).eval x y = QuadraticAlgebra.norm (x • α - y • β) := by
  simp only [basisNormForm_def, eval_mk, QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def,
    re_sub, im_sub, re_smul, im_smul, re_mul, im_mul, re_star, im_star, smul_eq_mul]
  ring

/-- Evaluating `basisNormForm α β` at $(x, -y)$ computes $\mathrm{N}(x \alpha + y \beta)$. -/
theorem norm_smul_add_smul_eq_eval_basisNormForm {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0)
    (x y : ℚ) :
    QuadraticAlgebra.norm (x • α + y • β) = (basisNormForm α β).eval x (-y) := by
  rw [eval_basisNormForm_eq_norm, neg_smul, sub_neg_eq_add]

/-- The discriminant of `basisNormForm α β` equals $4 D (\mathrm{im}(\alpha \bar{\beta}))^2$. -/
theorem discrim_basisNormForm {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    (basisNormForm α β).discrim = 4 * (D : ℚ) * (α * star β).im ^ 2 := by
  simp only [basisNormForm_def, discrim_def, _root_.discrim, QuadraticAlgebra.norm_def,
    QuadraticAlgebra.trace_def, re_mul, im_mul, re_star, im_star]
  ring

/-- Scaling both basis vectors by $\mu \in \mathbb{Q}(\sqrt{D})$ scales `basisNormForm` by
$\mathrm{N}(\mu)$. -/
theorem basisNormForm_mul_left {D : ℤ} (μ α β : QuadraticAlgebra ℚ (D : ℚ) 0) :
    basisNormForm (μ * α) (μ * β) = QuadraticAlgebra.norm μ • basisNormForm α β := by
  ext
  · simp [basisNormForm_def, map_mul, smul_eq_mul]
  · simp only [basisNormForm_def, smul_b', smul_eq_mul, QuadraticAlgebra.trace_def,
      QuadraticAlgebra.norm_def, re_mul, im_mul, re_star, im_star]
    ring
  · simp [basisNormForm_def, map_mul, smul_eq_mul]

/-- Unimodular basis transformation law for `basisNormForm`: if
$\alpha' = x \alpha + y \beta$ and $\beta' = z \alpha + w \beta$ with $x w - y z = 1$
($x, y, z, w \in \mathbb{Z}$), then `basisNormForm α' β' = γ • basisNormForm α β` for
$\gamma = \begin{psmallmatrix} w & z \\ y & x \end{psmallmatrix} \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem basisNormForm_zsmul_change {D : ℤ} (α β : QuadraticAlgebra ℚ (D : ℚ) 0)
    {x y z w : ℤ} (hdet : x * w - y * z = 1) :
    let γ : SL(2, ℤ) := ⟨Matrix.of ![![w, z], ![y, x]], by
      rw [Matrix.det_fin_two_of]
      linarith⟩
    basisNormForm (x • α + y • β) (z • α + w • β) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ • basisNormForm α β := by
  intro γ
  have hγ00 : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ) 0 0 = (w : ℚ) := rfl
  have hγ01 : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ) 0 1 = (z : ℚ) := rfl
  have hγ10 : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ) 1 0 = (y : ℚ) := rfl
  have hγ11 : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) γ) 1 1 = (x : ℚ) := rfl
  ext
  · simp only [basisNormForm_def, smul_a, hγ10, hγ11,
      QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def, re_add, im_add, zsmul_eq_mul,
      re_mul, im_mul, re_intCast, im_intCast, re_star, im_star]
    ring
  · simp only [basisNormForm_def, smul_b, hγ00, hγ01, hγ10, hγ11,
      QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def, re_add, im_add, zsmul_eq_mul,
      re_mul, im_mul, re_intCast, im_intCast, re_star, im_star]
    ring
  · simp only [basisNormForm_def, smul_c, hγ00, hγ01,
      QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def, re_add, im_add, zsmul_eq_mul,
      re_mul, im_mul, re_intCast, im_intCast, re_star, im_star]
    ring

/-- For an integral binary quadratic form $f$ of discriminant $D$, the rational norm form of its
canonical generators $(a, (-b + \sqrt{D})/2)$ equals $a \cdot f_{\mathbb{Q}}$. -/
theorem basisNormForm_idealGenerators (f : BinaryQuadraticForm ℤ) (D : ℤ) (hf : f.discrim = D) :
    basisNormForm (f.a : QuadraticAlgebra ℚ (D : ℚ) 0) (f.idealGenerator D) =
      (f.a : ℚ) • f.map (Int.castRingHom ℚ) := by
  have hd : (f.b : ℚ) ^ 2 - 4 * (f.a : ℚ) * (f.c : ℚ) = (D : ℚ) := by exact_mod_cast hf
  ext
  · simp [basisNormForm_def, QuadraticAlgebra.norm_def]
  · simp only [basisNormForm_def, QuadraticAlgebra.trace_def, re_mul, im_mul, re_intCast,
      im_intCast, re_star, im_star, idealGenerator_re, idealGenerator_im, smul_b', map_b,
      eq_intCast, smul_eq_mul]
    ring
  · simp only [basisNormForm_def, QuadraticAlgebra.norm_def, idealGenerator_re, idealGenerator_im,
      smul_c', map_c, eq_intCast, smul_eq_mul]
    linarith

/-- On any binary quadratic form $f$, the canonical generator pair $(a, (-b + \sqrt{D})/2)$ has
orientation coordinate $\mathrm{im}(a \cdot \overline{\beta_f}) = -a / 2$. -/
theorem im_mul_star_idealGenerator (f : BinaryQuadraticForm ℤ) (D : ℤ) :
    ((f.a : QuadraticAlgebra ℚ (D : ℚ) 0) * star (f.idealGenerator D)).im = -(f.a : ℚ) / 2 := by
  simp only [im_mul, re_intCast, im_intCast, re_star, im_star, idealGenerator_re,
    idealGenerator_im]
  ring

end BasisNormForm

end TauCeti.BinaryQuadraticForm

namespace TauCeti.QuadraticOrder

open GlobalNumberFields

/-- **Absolute norm of an integral fractional ideal** of the quadratic order $\mathcal{O}_D$: the
additive subgroup index $[\mathcal{O}_D : I]$ inside $\mathbb{Q}(\sqrt{D})$. -/
noncomputable def absNormIntegralIdeal (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (I : FractionalIdeal (nonZeroDivisors (numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0)) : ℕ :=
  ((I : Submodule (numberFieldOrder D hD).toSubalgebra
    (QuadraticAlgebra ℚ (D : ℚ) 0)).restrictScalars ℤ).toAddSubgroup.relIndex
    (numberFieldOrder D hD).toSubalgebra.toSubmodule.toAddSubgroup

/-- Definitional formula for `absNormIntegralIdeal`. -/
theorem absNormIntegralIdeal_def (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (I : FractionalIdeal (nonZeroDivisors (numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    absNormIntegralIdeal D hD I =
      ((I : Submodule (numberFieldOrder D hD).toSubalgebra
        (QuadraticAlgebra ℚ (D : ℚ) 0)).restrictScalars ℤ).toAddSubgroup.relIndex
        (numberFieldOrder D hD).toSubalgebra.toSubmodule.toAddSubgroup := by
  rw [absNormIntegralIdeal]

/-- The absolute norm of the form fractional ideal `f.fractionalIdeal D hf` equals `f.a.natAbs`. -/
@[simp, grind =]
theorem absNormIntegralIdeal_fractionalIdeal (f : BinaryQuadraticForm ℤ) (D : ℤ)
    (hf : f.discrim = D) [Fact (¬ IsSquare D)] :
    absNormIntegralIdeal D (hf ▸ f.discrim_emod_four_eq_zero_or_one) (f.fractionalIdeal D hf) =
      f.a.natAbs := by
  rw [absNormIntegralIdeal_def]
  exact BinaryQuadraticForm.relIndex_fractionalIdeal f D hf

/-- Scaling an integral fractional ideal $I \subseteq \mathcal{O}_D$ by a positive natural number
$k \ge 1$ multiplies its absolute norm $[\mathcal{O}_D : I]$ by $k^2$. -/
theorem absNormIntegralIdeal_spanSingleton_natCast_mul (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] {k : ℕ} (hk : 0 < k)
    {I : FractionalIdeal (nonZeroDivisors (numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0)} (hI_le : I ≤ 1) :
    absNormIntegralIdeal D hD
      (spanSingleton (nonZeroDivisors (numberFieldOrder D hD).toSubalgebra)
        (k : QuadraticAlgebra ℚ (D : ℚ) 0) * I) =
      k ^ 2 * absNormIntegralIdeal D hD I := by
  let O := numberFieldOrder D hD
  let L_O : AddSubgroup (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    O.toSubalgebra.toSubmodule.toAddSubgroup
  let L_I : AddSubgroup (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    ((I : Submodule O.toSubalgebra (QuadraticAlgebra ℚ (D : ℚ) 0)).restrictScalars ℤ).toAddSubgroup
  let L_kO : AddSubgroup (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    (((spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ (D : ℚ) 0) :
        FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) :
      Submodule O.toSubalgebra (QuadraticAlgebra ℚ (D : ℚ) 0)).restrictScalars ℤ).toAddSubgroup
  let L_kI : AddSubgroup (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    (((spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ (D : ℚ) 0) * I :
        FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) :
      Submodule O.toSubalgebra (QuadraticAlgebra ℚ (D : ℚ) 0)).restrictScalars ℤ).toAddSubgroup
  have hk_ne : (k : QuadraticAlgebra ℚ (D : ℚ) 0) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let φ : QuadraticAlgebra ℚ (D : ℚ) 0 →+ QuadraticAlgebra ℚ (D : ℚ) 0 :=
    AddMonoidHom.mk' (fun z ↦ (k : QuadraticAlgebra ℚ (D : ℚ) 0) * z)
      (fun x y ↦ mul_add (k : QuadraticAlgebra ℚ (D : ℚ) 0) x y)
  have hφ_inj : Function.Injective φ := mul_right_injective₀ hk_ne
  have hL_kI_eq : L_kI = L_I.map φ := by
    ext z
    change z ∈ (spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ (D : ℚ) 0) * I :
        FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) ↔
      ∃ y ∈ I, (k : QuadraticAlgebra ℚ (D : ℚ) 0) * y = z
    rw [FractionalIdeal.mem_singleton_mul (R := O.toSubalgebra)]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ eq_comm
  have hL_kO_eq : L_kO = L_O.map φ := by
    ext z
    change z ∈ (spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ (D : ℚ) 0) :
        FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) ↔
      ∃ y ∈ O.toSubalgebra, (k : QuadraticAlgebra ℚ (D : ℚ) 0) * y = z
    rw [FractionalIdeal.mem_spanSingleton (R := O.toSubalgebra)]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, by rw [Algebra.smul_def, Subalgebra.algebraMap_apply, mul_comm]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, by rw [Algebra.smul_def, Subalgebra.algebraMap_apply, mul_comm]⟩
  have hkO_le_O : L_kO ≤ L_O := by
    rw [hL_kO_eq]
    rintro _ ⟨y, hy, rfl⟩
    exact O.toSubalgebra.mul_mem (O.toSubalgebra.natCast_mem k) hy
  have hkI_le_kO : L_kI ≤ L_kO := by
    rw [hL_kI_eq, hL_kO_eq]
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y, ?_, rfl⟩
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp (hI_le hy)
    exact ha ▸ a.2
  have hrel_map : L_kI.relIndex L_kO = L_I.relIndex L_O := by
    rw [hL_kI_eq, hL_kO_eq, AddSubgroup.relIndex_map_map_of_injective _ _ hφ_inj]
  have hrel_kO : L_kO.relIndex L_O = k ^ 2 := by
    have hO_sub : O.toSubalgebra = toSubalgebra D hD := numberFieldOrder_toSubalgebra D hD
    let bO : Module.Basis (Fin 2) ℤ L_O.toIntSubmodule :=
      (basis D hD).map ((Subalgebra.equivOfEq _ _ hO_sub.symm).toLinearEquiv.trans
        O.toSubalgebra.toSubmoduleEquiv.symm)
    let f_lin : L_O.toIntSubmodule →ₗ[ℤ] L_kO.toIntSubmodule :=
      { toFun := fun x ↦ ⟨(k : QuadraticAlgebra ℚ (D : ℚ) 0) * x.1, by
          rw [hL_kO_eq]
          exact ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (mul_add (k : QuadraticAlgebra ℚ (D : ℚ) 0) x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (by
          dsimp only [RingHom.id_apply]
          change (k : QuadraticAlgebra ℚ (D : ℚ) 0) * (r • x.1) =
            r • ((k : QuadraticAlgebra ℚ (D : ℚ) 0) * x.1)
          rw [zsmul_eq_mul, zsmul_eq_mul]
          ring) }
    let e_kO : L_O.toIntSubmodule ≃ₗ[ℤ] L_kO.toIntSubmodule :=
      LinearEquiv.ofBijective f_lin
        ⟨fun x y hxy ↦ Subtype.ext (hφ_inj (congrArg Subtype.val hxy)),
          fun z ↦ by
            have hz : z.1 ∈ L_kO := z.2
            have hz' : z.1 ∈ L_O.map φ := hL_kO_eq ▸ hz
            obtain ⟨y, hy, hyz⟩ := hz'
            exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩⟩
    let bkO : Module.Basis (Fin 2) ℤ L_kO.toIntSubmodule := bO.map e_kO
    rw [AddSubgroup.relIndex_eq_natAbs_det L_kO L_O hkO_le_O bkO bO]
    let v : Fin 2 → L_O.toIntSubmodule := fun i ↦ ⟨(bkO i).1, hkO_le_O (bkO i).2⟩
    change (bO.det v).natAbs = k ^ 2
    have hv (i : Fin 2) : v i = (k : ℤ) • bO i := by
      apply Subtype.ext
      change (k : QuadraticAlgebra ℚ (D : ℚ) 0) * (bO i).1 = ((k : ℤ) • bO i).1
      change (k : QuadraticAlgebra ℚ (D : ℚ) 0) * (bO i).1 = (k : ℤ) • (bO i).1
      rw [zsmul_eq_mul, Int.cast_natCast]
    have hmat : bO.toMatrix v = Matrix.of ![![(k : ℤ), 0], ![0, (k : ℤ)]] := by
      ext i j
      fin_cases j <;> fin_cases i <;> simp [Module.Basis.toMatrix_apply, hv]
    rw [Module.Basis.det_apply, hmat, Matrix.det_fin_two_of]
    have hsub : (k : ℤ) * (k : ℤ) - 0 * 0 = (k : ℤ) ^ 2 := by ring
    rw [hsub, Int.natAbs_pow, Int.natAbs_natCast]
  rw [absNormIntegralIdeal_def, absNormIntegralIdeal_def]
  change L_kI.relIndex L_O = k ^ 2 * L_I.relIndex L_O
  rw [← AddSubgroup.relIndex_mul_relIndex L_kI L_kO L_O hkI_le_kO hkO_le_O, hrel_map, hrel_kO,
    mul_comm]

end TauCeti.QuadraticOrder

namespace TauCeti.BinaryQuadraticForm

open GlobalNumberFields TauCeti.QuadraticOrder

/-- If an invertible fractional ideal $I = r I_g$ ($r \in \mathbb{Q}_{>0}$, $g$ primitive of
nonsquare discriminant $D$) is integral ($I \le 1$), then the scaling factor $r$ is a positive
natural number $k \ge 1$ and $[\mathcal{O}_D : I] = k^2 |a_g|$. -/
theorem exists_nat_pos_invertibleFractionalIdeal_eq_of_le_one (D : ℤ)
    (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (I : (numberFieldOrder D hD).invertibleProperFractionalIdeals)
    (hI_le : (I.val : FractionalIdeal (numberFieldOrder D hD).toSubalgebra⁰
      (QuadraticAlgebra ℚ (D : ℚ) 0)) ≤ 1) :
    ∃ (g : BinaryQuadraticForm ℤ) (hg : g.discrim = D) (hp : g.IsPrimitive)
      (k : ℕ) (u : (QuadraticAlgebra ℚ (D : ℚ) 0)ˣ),
      0 < g.a ∧ 0 < k ∧ (u : QuadraticAlgebra ℚ (D : ℚ) 0) = (k : QuadraticAlgebra ℚ (D : ℚ) 0) ∧
      I = toPrincipalIdeal _ _ u * g.invertibleFractionalIdeal D hg hp ∧
      absNormIntegralIdeal D hD I.val = k ^ 2 * g.a.natAbs := by
  let O := numberFieldOrder D hD
  obtain ⟨g, hg, hp, hga, r, u, hr, hu, hI⟩ :=
    exists_pos_primitive_form_invertibleFractionalIdeal_eq D hD I
  have hgen_mem : (u : QuadraticAlgebra ℚ (D : ℚ) 0) * g.idealGenerator D ∈
      (I.val : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) := by
    rw [hI, Units.val_mul, coe_toPrincipalIdeal, coe_invertibleFractionalIdeal]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      (idealGenerator_mem_fractionalIdeal g D hg)
  have hgen_O : (r : QuadraticAlgebra ℚ (D : ℚ) 0) * g.idealGenerator D ∈
      QuadraticOrder.toSubalgebra D hD := by
    obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp (hI_le hgen_mem)
    have hmemO : (r : QuadraticAlgebra ℚ (D : ℚ) 0) * g.idealGenerator D ∈ O.toSubalgebra := by
      rw [← hu, ← hx]
      exact x.2
    exact (congrArg (fun S ↦ (r : QuadraticAlgebra ℚ (D : ℚ) 0) * g.idealGenerator D ∈ S)
      (numberFieldOrder_toSubalgebra D hD)).mp hmemO
  obtain ⟨m₀, kZ, hmk⟩ := (mem_toSubalgebra_iff D hD _).mp hgen_O
  have hr_eq : r = (kZ : ℚ) := by
    have him := congrArg QuadraticAlgebra.im hmk
    have h1 : ((r : QuadraticAlgebra ℚ (D : ℚ) 0) * g.idealGenerator D).im = r / 2 := by
      simp only [im_mul, re_ratCast, im_ratCast, idealGenerator_re, idealGenerator_im, Rat.cast_id]
      ring
    have h2 : (m₀ • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) + kZ • generator D).im = (kZ : ℚ) / 2 := by
      simp only [im_add, zsmul_eq_mul, im_mul, re_intCast, im_intCast, re_one, im_one,
        generator_re, generator_im]
      ring
    linarith [him, h1, h2]
  have hkZ_pos : 0 < kZ := by
    have : (0 : ℚ) < (kZ : ℚ) := hr_eq ▸ hr
    exact_mod_cast this
  let k : ℕ := kZ.toNat
  have hk_pos : 0 < k := Int.lt_toNat.mpr hkZ_pos
  have hk_cast : (k : ℤ) = kZ := Int.toNat_of_nonneg hkZ_pos.le
  have hu_k : (u : QuadraticAlgebra ℚ (D : ℚ) 0) = (k : QuadraticAlgebra ℚ (D : ℚ) 0) := by
    rw [hu, hr_eq, ← hk_cast]
    simp
  have hval_eq : (I.val : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
      spanSingleton O.toSubalgebra⁰ (k : QuadraticAlgebra ℚ (D : ℚ) 0) *
        g.fractionalIdeal D hg := by
    rw [hI, Units.val_mul, coe_toPrincipalIdeal, coe_invertibleFractionalIdeal, hu_k]
  refine ⟨g, hg, hp, k, u, hga, hk_pos, hu_k, hI, ?_⟩
  rw [hval_eq, absNormIntegralIdeal_spanSingleton_natCast_mul D hD hk_pos
    (fractionalIdeal_le_one g D hg), absNormIntegralIdeal_fractionalIdeal g D hg]

end TauCeti.BinaryQuadraticForm
