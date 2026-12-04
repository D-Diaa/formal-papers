module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Norm-Power Characters on Unit Groups of Normed Division Rings

This module formalizes, under standard Lean axioms, the complex norm homomorphism
`NormedDivisionRing.complexNormUnitsHom` from $\mathbb{C}^\times$ to $\mathbb{R}^\times$, complex
and real norm powers `NormedDivisionRing.normComplexPow` and `NormedDivisionRing.normRealPow` on a
general normed division ring $K$, and the associated multiplicative norm-power characters
`NormedDivisionRing.chiKappa` ($\chi_\kappa : K^\times \to \mathbb{C}^\times$) and
`NormedDivisionRing.chiRealUnits` ($\chi_s : K^\times \to \mathbb{R}^\times$), together with their
multiplicativity, exponential addition and inversion laws, complex conjugation symmetry, norm
compatibility, and concrete non-vacuity witnesses on $\mathbb{R}^\times$.

## Main declarations

- `NormedDivisionRing.complexNormUnitsHom`: the multiplicative norm homomorphism
  $\mathbb{C}^\times \to \mathbb{R}^\times$ sending $z$ to $\|z\|$.
- `NormedDivisionRing.normComplexPow`, `NormedDivisionRing.normRealPow`: complex norm power
  $((\|x\| : \mathbb{R}) : \mathbb{C})^\kappa$ and real norm power $\|x\|^s$ for $x \in K$ over a
  normed division ring $K$.
- `NormedDivisionRing.chiKappa`, `NormedDivisionRing.chiRealUnits`: multiplicative norm-power
  characters $\chi_\kappa : K^\times \to \mathbb{C}^\times$ and
  $\chi_s : K^\times \to \mathbb{R}^\times$ on the unit group of a normed division ring $K$.
- `NormedDivisionRing.chiRealUnits_complex_one_eq_complexNormUnitsHom`: identification of
  `chiRealUnits` on $\mathbb{C}^\times$ at exponent $1$ with `complexNormUnitsHom`.
- `NormedDivisionRing.chiRealUnits_two_ne_one`, `NormedDivisionRing.chiKappa_two_ne_one`:
  concrete non-vacuity witnesses on $\mathbb{R}^\times$ showing that $\chi_1(2) \ne 1$.
-/

@[expose] public section

namespace NormedDivisionRing

section ComplexNormUnitsHom

/-- The multiplicative norm homomorphism $\mathbb{C}^\times \to \mathbb{R}^\times$ sending
$z \in \mathbb{C}^\times$ to $\|z\|$. -/
noncomputable def complexNormUnitsHom : ℂˣ →* ℝˣ where
  toFun z := Units.mk0 ‖(z : ℂ)‖ (norm_ne_zero_iff.mpr z.ne_zero)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Definitional unfolding of `complexNormUnitsHom` as a monoid homomorphism
$\mathbb{C}^\times \to \mathbb{R}^\times$. -/
lemma complexNormUnitsHom_def :
    complexNormUnitsHom =
      { toFun := fun z ↦ Units.mk0 ‖(z : ℂ)‖ (norm_ne_zero_iff.mpr z.ne_zero)
        map_one' := complexNormUnitsHom.map_one'
        map_mul' := complexNormUnitsHom.map_mul' } := rfl

/-- Evaluating `complexNormUnitsHom` at $z \in \mathbb{C}^\times$ and coercing to $\mathbb{R}$
gives $\|z\|$. -/
@[simp, grind =]
lemma coe_complexNormUnitsHom_apply (z : ℂˣ) :
    ((complexNormUnitsHom z : ℝˣ) : ℝ) = ‖(z : ℂ)‖ := rfl

/-- For every complex unit $z \in \mathbb{C}^\times$, `complexNormUnitsHom` $z$ is strictly
positive when coerced to $\mathbb{R}$. -/
lemma complexNormUnitsHom_pos (z : ℂˣ) :
    0 < ((complexNormUnitsHom z : ℝˣ) : ℝ) :=
  norm_pos_iff.mpr z.ne_zero

end ComplexNormUnitsHom

section NormPowerCharacter

open Complex

variable {K : Type*} [NormedDivisionRing K]

/-- Let $K$ be a normed division ring. For $\kappa \in \mathbb{C}$ and $x \in K$,
`normComplexPow` is the complex norm power $((\|x\| : \mathbb{R}) : \mathbb{C})^\kappa$. -/
noncomputable def normComplexPow (κ : ℂ) (x : K) : ℂ := ((‖x‖ : ℝ) : ℂ) ^ κ

/-- Definitional unfolding of `normComplexPow` as $((\|x\| : \mathbb{R}) : \mathbb{C})^\kappa$
over a normed division ring $K$. -/
lemma normComplexPow_def (κ : ℂ) (x : K) : normComplexPow κ x = ((‖x‖ : ℝ) : ℂ) ^ κ := rfl

/-- Let $K$ be a normed division ring. For $s \in \mathbb{R}$ and $x \in K$, `normRealPow` is the
real norm power $\|x\|^s$. -/
noncomputable def normRealPow (s : ℝ) (x : K) : ℝ := ‖x‖ ^ s

/-- Definitional unfolding of `normRealPow` as $\|x\|^s$ over a normed division ring $K$. -/
lemma normRealPow_def (s : ℝ) (x : K) : normRealPow s x = ‖x‖ ^ s := rfl

/-- Let $K$ be a normed division ring. For any $\kappa \in \mathbb{C}$ and nonzero
$x, y \in K \setminus \{0\}$, the complex norm power is multiplicative:
$(\|x y\| : \mathbb{C})^\kappa = (\|x\| : \mathbb{C})^\kappa (\|y\| : \mathbb{C})^\kappa$. -/
lemma normComplexPow_mul (κ : ℂ) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    normComplexPow κ (x * y) = normComplexPow κ x * normComplexPow κ y := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hxy' : 0 < ‖x * y‖ := norm_pos_iff.mpr (mul_ne_zero hx hy)
  rw [normComplexPow_def, normComplexPow_def, normComplexPow_def,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hxy'.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx'.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy'.ne'),
    ← ofReal_log hxy'.le, ← ofReal_log hx'.le, ← ofReal_log hy'.le,
    norm_mul, Real.log_mul hx'.ne' hy'.ne', ofReal_add, add_mul, Complex.exp_add]

/-- Let $K$ be a normed division ring. At $1 \in K$, $(\|1\| : \mathbb{C})^\kappa = 1$ for every
$\kappa \in \mathbb{C}$. -/
@[simp, grind =]
lemma normComplexPow_one (κ : ℂ) : normComplexPow κ (1 : K) = 1 := by
  simp [normComplexPow_def]

/-- Let $K$ be a normed division ring. At exponent $0 \in \mathbb{C}$,
$(\|x\| : \mathbb{C})^0 = 1$ for every $x \in K$. -/
@[simp, grind =]
lemma normComplexPow_zero_exp (x : K) : normComplexPow 0 x = 1 :=
  Complex.cpow_zero _

/-- Let $K$ be a normed division ring. At exponent $1 \in \mathbb{C}$,
$(\|x\| : \mathbb{C})^1 = (\|x\| : \mathbb{C})$ for every $x \in K$. -/
@[simp, grind =]
lemma normComplexPow_one_exp (x : K) : normComplexPow 1 x = ((‖x‖ : ℝ) : ℂ) :=
  Complex.cpow_one _

/-- Let $K$ be a normed division ring. For any unit $x \in K^\times$ and $\kappa \in \mathbb{C}$,
the complex norm power `normComplexPow` at $(x : K)$ is nonzero. -/
lemma normComplexPow_units_ne_zero (κ : ℂ) (x : Kˣ) : normComplexPow κ (x : K) ≠ 0 := by
  rw [normComplexPow_def,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))]
  exact Complex.exp_ne_zero _

/-- Let $K$ be a normed division ring. For any $\kappa_1, \kappa_2 \in \mathbb{C}$ and unit
$x \in K^\times$, $(\|x\| : \mathbb{C})^{\kappa_1 + \kappa_2} =
(\|x\| : \mathbb{C})^{\kappa_1} (\|x\| : \mathbb{C})^{\kappa_2}$. -/
lemma normComplexPow_add_exp (κ₁ κ₂ : ℂ) (x : Kˣ) :
    normComplexPow (κ₁ + κ₂) (x : K) = normComplexPow κ₁ (x : K) * normComplexPow κ₂ (x : K) :=
  Complex.cpow_add κ₁ κ₂ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))

/-- Let $K$ be a normed division ring. For any $s \in \mathbb{R}$ and nonzero
$x, y \in K \setminus \{0\}$, the real norm power is multiplicative:
$\|x y\|^s = \|x\|^s \|y\|^s$. -/
lemma normRealPow_mul (s : ℝ) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    normRealPow s (x * y) = normRealPow s x * normRealPow s y := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [normRealPow_def, normRealPow_def, normRealPow_def, norm_mul,
    Real.rpow_def_of_pos (mul_pos hx' hy'), Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hy',
    Real.log_mul hx'.ne' hy'.ne', add_mul, Real.exp_add]

/-- Let $K$ be a normed division ring. At $1 \in K$, $\|1\|^s = 1$ for every
$s \in \mathbb{R}$. -/
@[simp, grind =]
lemma normRealPow_one (s : ℝ) : normRealPow s (1 : K) = 1 := by
  simp [normRealPow_def]

/-- Let $K$ be a normed division ring. At exponent $0 \in \mathbb{R}$, $\|x\|^0 = 1$ for every
$x \in K$. -/
@[simp, grind =]
lemma normRealPow_zero_exp (x : K) : normRealPow 0 x = 1 :=
  Real.rpow_zero _

/-- Let $K$ be a normed division ring. At exponent $1 \in \mathbb{R}$, $\|x\|^1 = \|x\|$ for
every $x \in K$. -/
@[simp, grind =]
lemma normRealPow_one_exp (x : K) : normRealPow 1 x = ‖x‖ :=
  Real.rpow_one _

/-- Let $K$ be a normed division ring. For every $s \in \mathbb{R}$ and $x \in K$,
$\|x\|^s \ge 0$. -/
lemma normRealPow_nonneg (s : ℝ) (x : K) : 0 ≤ normRealPow s x :=
  Real.rpow_nonneg (norm_nonneg x) s

/-- Let $K$ be a normed division ring. For any unit $x \in K^\times$ and $s \in \mathbb{R}$,
$\|x\|^s > 0$. -/
lemma normRealPow_units_pos (s : ℝ) (x : Kˣ) : 0 < normRealPow s (x : K) :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr x.ne_zero) s

/-- Let $K$ be a normed division ring. For any $s_1, s_2 \in \mathbb{R}$ and unit
$x \in K^\times$, $\|x\|^{s_1 + s_2} = \|x\|^{s_1} \|x\|^{s_2}$. -/
lemma normRealPow_add_exp (s₁ s₂ : ℝ) (x : Kˣ) :
    normRealPow (s₁ + s₂) (x : K) = normRealPow s₁ (x : K) * normRealPow s₂ (x : K) :=
  Real.rpow_add (norm_pos_iff.mpr x.ne_zero) s₁ s₂

variable (K) in
/-- Let $K$ be a normed division ring and $\kappa \in \mathbb{C}$. `chiKappa` is the
multiplicative norm-power character $\chi_\kappa : K^\times \to \mathbb{C}^\times$ sending
$x \in K^\times$ to $(\|x\| : \mathbb{C})^\kappa$. -/
noncomputable def chiKappa (κ : ℂ) : Kˣ →* ℂˣ where
  toFun x := ⟨normComplexPow κ (x : K), normComplexPow κ ((x⁻¹ : Kˣ) : K),
    by rw [← normComplexPow_mul κ x.ne_zero x⁻¹.ne_zero, Units.mul_inv, normComplexPow_one],
    by rw [← normComplexPow_mul κ x⁻¹.ne_zero x.ne_zero, Units.inv_mul, normComplexPow_one]⟩
  map_one' := by ext; exact normComplexPow_one κ
  map_mul' x y := by ext; exact normComplexPow_mul κ x.ne_zero y.ne_zero

/-- Definitional unfolding of `chiKappa` as a monoid homomorphism
$K^\times \to \mathbb{C}^\times$ over a normed division ring $K$. -/
lemma chiKappa_def (κ : ℂ) :
    chiKappa K κ =
      { toFun := fun x ↦ ⟨normComplexPow κ (x : K), normComplexPow κ ((x⁻¹ : Kˣ) : K),
          by
            rw [← normComplexPow_mul κ x.ne_zero x⁻¹.ne_zero, Units.mul_inv,
              normComplexPow_one],
          by
            rw [← normComplexPow_mul κ x⁻¹.ne_zero x.ne_zero, Units.inv_mul,
              normComplexPow_one]⟩
        map_one' := (chiKappa K κ).map_one'
        map_mul' := (chiKappa K κ).map_mul' } := rfl

/-- Evaluating `chiKappa` at $x \in K^\times$ and coercing to $\mathbb{C}$ gives
`normComplexPow` $\kappa$ $x$. -/
@[simp, grind =]
lemma coe_chiKappa_apply (κ : ℂ) (x : Kˣ) :
    ((chiKappa K κ x : ℂˣ) : ℂ) = normComplexPow κ (x : K) := rfl

/-- Let $K$ be a normed division ring. At exponent $0 \in \mathbb{C}$,
$\chi_0 : K^\times \to \mathbb{C}^\times$ is the trivial character $1$. -/
@[simp, grind =]
lemma chiKappa_zero : chiKappa K 0 = 1 := by
  ext x
  simp

/-- Let $K$ be a normed division ring. For $\kappa_1, \kappa_2 \in \mathbb{C}$ and
$x \in K^\times$, $\chi_{\kappa_1 + \kappa_2}(x) = \chi_{\kappa_1}(x) \chi_{\kappa_2}(x)$. -/
lemma chiKappa_add_exp (κ₁ κ₂ : ℂ) (x : Kˣ) :
    chiKappa K (κ₁ + κ₂) x = chiKappa K κ₁ x * chiKappa K κ₂ x := by
  ext
  exact normComplexPow_add_exp κ₁ κ₂ x

/-- Let $K$ be a normed division ring. For $\kappa \in \mathbb{C}$ and $x \in K^\times$,
$\chi_{-\kappa}(x) = \chi_\kappa(x)^{-1}$. -/
@[simp, grind =]
lemma chiKappa_neg_exp (κ : ℂ) (x : Kˣ) :
    chiKappa K (-κ) x = (chiKappa K κ x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← chiKappa_add_exp, neg_add_cancel, chiKappa_zero]; rfl)

/-- Let $K$ be a normed division ring. For $\kappa \in \mathbb{C}$ and $x \in K^\times$, complex
conjugation satisfies $\overline{\chi_\kappa(x)} = \chi_{\bar{\kappa}}(x)$. -/
lemma star_coe_chiKappa_apply (κ : ℂ) (x : Kˣ) :
    star ((chiKappa K κ x : ℂˣ) : ℂ) = ((chiKappa K (star κ) x : ℂˣ) : ℂ) := by
  simp only [coe_chiKappa_apply, normComplexPow_def]
  have hpos : 0 < ‖(x : K)‖ := norm_pos_iff.mpr x.ne_zero
  have harg : ((‖(x : K)‖ : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hpos.le]
    exact Real.pi_ne_zero.symm
  simpa [Complex.conj_ofReal] using
    (Complex.conj_cpow ((‖(x : K)‖ : ℝ) : ℂ) (star κ) harg).symm

/-- Let $K$ be a normed division ring. For $\kappa \in \mathbb{C}$ and $x \in K^\times$,
$\|\chi_\kappa(x)\| = \|x\|^{\mathrm{Re}(\kappa)}$. -/
lemma norm_coe_chiKappa_apply (κ : ℂ) (x : Kˣ) :
    ‖((chiKappa K κ x : ℂˣ) : ℂ)‖ = normRealPow κ.re (x : K) :=
  Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr x.ne_zero) κ

variable (K) in
/-- Let $K$ be a normed division ring and $s \in \mathbb{R}$. `chiRealUnits` is the real-valued
multiplicative character $\chi_s : K^\times \to \mathbb{R}^\times$ sending $x \in K^\times$ to
$\|x\|^s$. -/
noncomputable def chiRealUnits (s : ℝ) : Kˣ →* ℝˣ where
  toFun x := ⟨normRealPow s (x : K), normRealPow s ((x⁻¹ : Kˣ) : K),
    by rw [← normRealPow_mul s x.ne_zero x⁻¹.ne_zero, Units.mul_inv, normRealPow_one],
    by rw [← normRealPow_mul s x⁻¹.ne_zero x.ne_zero, Units.inv_mul, normRealPow_one]⟩
  map_one' := by ext; exact normRealPow_one s
  map_mul' x y := by ext; exact normRealPow_mul s x.ne_zero y.ne_zero

/-- Definitional unfolding of `chiRealUnits` as a monoid homomorphism
$K^\times \to \mathbb{R}^\times$ over a normed division ring $K$. -/
lemma chiRealUnits_def (s : ℝ) :
    chiRealUnits K s =
      { toFun := fun x ↦ ⟨normRealPow s (x : K), normRealPow s ((x⁻¹ : Kˣ) : K),
          by rw [← normRealPow_mul s x.ne_zero x⁻¹.ne_zero, Units.mul_inv, normRealPow_one],
          by rw [← normRealPow_mul s x⁻¹.ne_zero x.ne_zero, Units.inv_mul, normRealPow_one]⟩
        map_one' := (chiRealUnits K s).map_one'
        map_mul' := (chiRealUnits K s).map_mul' } := rfl

/-- Evaluating `chiRealUnits` at $x \in K^\times$ and coercing to $\mathbb{R}$ gives
`normRealPow` $s$ $x$. -/
@[simp, grind =]
lemma coe_chiRealUnits_apply (s : ℝ) (x : Kˣ) :
    ((chiRealUnits K s x : ℝˣ) : ℝ) = normRealPow s (x : K) := rfl

/-- Let $K$ be a normed division ring. At exponent $0 \in \mathbb{R}$,
$\chi_0 : K^\times \to \mathbb{R}^\times$ is the trivial character $1$. -/
@[simp, grind =]
lemma chiRealUnits_zero : chiRealUnits K 0 = 1 := by
  ext x
  simp

/-- Let $K$ be a normed division ring. For every $s \in \mathbb{R}$ and $x \in K^\times$,
$\chi_s(x) > 0$. -/
lemma chiRealUnits_pos (s : ℝ) (x : Kˣ) : 0 < ((chiRealUnits K s x : ℝˣ) : ℝ) :=
  normRealPow_units_pos s x

/-- Let $K$ be a normed division ring. For $s_1, s_2 \in \mathbb{R}$ and $x \in K^\times$,
$\chi_{s_1 + s_2}(x) = \chi_{s_1}(x) \chi_{s_2}(x)$. -/
lemma chiRealUnits_add_exp (s₁ s₂ : ℝ) (x : Kˣ) :
    chiRealUnits K (s₁ + s₂) x = chiRealUnits K s₁ x * chiRealUnits K s₂ x := by
  ext
  exact normRealPow_add_exp s₁ s₂ x

/-- Let $K$ be a normed division ring. For $s \in \mathbb{R}$ and $x \in K^\times$,
$\chi_{-s}(x) = \chi_s(x)^{-1}$. -/
@[simp, grind =]
lemma chiRealUnits_neg_exp (s : ℝ) (x : Kˣ) :
    chiRealUnits K (-s) x = (chiRealUnits K s x)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (by rw [← chiRealUnits_add_exp, neg_add_cancel, chiRealUnits_zero]; rfl)

/-- Let $K$ be a normed division ring. For $s \in \mathbb{R}$ and $x \in K^\times$, the coercion
of $\chi_s(x) \in \mathbb{R}^\times$ to $\mathbb{C}$ agrees with $\chi_{(s : \mathbb{C})}(x)$. -/
lemma coe_chiKappa_ofReal (s : ℝ) (x : Kˣ) :
    ((chiKappa K (s : ℂ) x : ℂˣ) : ℂ) = (((chiRealUnits K s x : ℝˣ) : ℝ) : ℂ) :=
  (Complex.ofReal_cpow (norm_nonneg (x : K)) s).symm

end NormPowerCharacter

section SpecializationsAndWitnesses

/-- On $\mathbb{C}^\times$, the real norm-power character `chiRealUnits` at exponent $1$
coincides with `complexNormUnitsHom`. -/
lemma chiRealUnits_complex_one_eq_complexNormUnitsHom :
    chiRealUnits ℂ 1 = complexNormUnitsHom := by
  ext z
  simp

/-- Evaluating `chiRealUnits` on $\mathbb{R}^\times$ at exponent $1$ and the unit
$2 \in \mathbb{R}^\times$ yields a real unit different from $1$. -/
lemma chiRealUnits_two_ne_one :
    ((chiRealUnits ℝ 1 (Units.mk0 (2 : ℝ) two_ne_zero) : ℝˣ) : ℝ) ≠ 1 := by
  norm_num

/-- Evaluating `chiKappa` on $\mathbb{R}^\times$ at exponent $1$ and the unit
$2 \in \mathbb{R}^\times$ yields a complex unit different from $1$. -/
lemma chiKappa_two_ne_one :
    ((chiKappa ℝ 1 (Units.mk0 (2 : ℝ) two_ne_zero) : ℂˣ) : ℂ) ≠ 1 := by
  norm_num

end SpecializationsAndWitnesses

end NormedDivisionRing
