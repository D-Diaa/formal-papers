module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.DeligneBound
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import TauCeti.NumberTheory.ModularForms.Newforms.Associated

import PaperLib.NumberTheory.ModularForms.SymmetricPowerAutomorphy
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform

/-!
# Deligne's Satake Purity Theorem and Unconditional Ramanujan–Petersson Bounds

This module states Deligne's canonical Satake purity theorem for holomorphic cuspidal newforms of
integer weight $k \ge 2$ (Deligne, *Sém. Bourbaki* Exp. 355, 1968/69; *Publ. Math. IHÉS* 43,
1974, Theorem 1.6 and §8.2; with $k = 2$ due to Eichler 1954 and Shimura 1958) on TauCeti's
`HeckeRing.GL2.Newform N (k : ℤ)`, derives the unconditional prime and divisor-level
Ramanujan–Petersson–Deligne bounds for newforms and normalized cuspidal Hecke eigenforms, and
develops archimedean strictness criteria, rational-coefficient level-one non-coincidence, explicit
base cases for the modular discriminant $\Delta$, and hypothesis-sharpness counterexamples under
standard Lean axioms.

## Main definitions

- `TauCeti.discriminantNewform`: the modular discriminant
  $\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$ bundled as a level-one, weight-`12` newform
  `HeckeRing.GL2.Newform 1 12`.

## Main results

- **Archimedean strictness criteria (`Complex`) (under standard Lean axioms)**:
  `Complex.ne_iff_add_sq_ne_four_mul`,
  `Complex.norm_add_lt_two_mul_iff_ne_of_norm_eq`, `Complex.norm_add_lt_two_mul_iff_sq_ne_four_mul`.
- **Level-one parity and rational non-coincidence (`HeckeRing.GL2.Newform`) (under standard Lean
  axioms)**:
  `HeckeRing.GL2.Newform.even_of_levelOne`,
  `HeckeRing.GL2.Newform.qExpansion_coeff_sq_ne_four_mul_pow_of_levelOne_rat`.
- **Discriminant newform API and `ℓ = 2` base cases (`TauCeti`) (under standard Lean axioms)**:
  `TauCeti.discriminantNewform_def`,
  `TauCeti.discriminantNewform_toCuspForm`, `TauCeti.coe_discriminantNewform`,
  `TauCeti.discriminantNewform_χ`, `TauCeti.discriminantNewform_toEigenform`,
  `TauCeti.qExpansion_discriminantNewform_coeff`,
  `TauCeti.norm_qExpansion_discriminantNewform_coeff_two_lt`,
  `TauCeti.hasPureSatakeParameters_discriminantNewform_two`.
- **Hypothesis-sharpness counterexamples (under standard Lean axioms)**:
  `ModularForm.two_mul_rpow_lt_one_add_pow`,
  `TauCeti.norm_eigenvalue_E_gt_two_mul_rpow`,
  `ModularForm.exists_pure_satake_prime_sq_eq_divisor_bound`,
  `HeckeRing.GL2.Newform.exists_mem_satakeParameters_norm_ne_of_dvd`.
- **Canonical Deligne Satake purity megatheorem (`HeckeRing.GL2.Newform`)**:
  `HeckeRing.GL2.Newform.hasPureSatakeParameters`.
- **Unconditional Ramanujan–Petersson corollaries (`@[megatheorem_corollary]`)**:
  `HeckeRing.GL2.Newform.norm_satakeParameters_eq`,
  `HeckeRing.GL2.Newform.norm_qExpansion_coeff_prime_le`,
  `HeckeRing.GL2.Newform.hasDeligneGoodPrimeBound`, `HeckeRing.GL2.Newform.hasDeligneDivisorBound`,
  `HeckeRing.GL2.Newform.hasDelignePrimeBound`, `HeckeRing.GL2.Newform.norm_qExpansion_coeff_le`,
  `HeckeRing.GL2.EigenformAwayFromLevel.hasPureSatakeParameters_of_not_dvd`,
  `HeckeRing.GL2.Eigenform.hasPureSatakeParameters_of_not_dvd`,
  `HeckeRing.GL2.Eigenform.norm_qExpansion_coeff_prime_le`,
  `HeckeRing.GL2.Eigenform.hasDeligneGoodPrimeBound`,
  `HeckeRing.GL2.Newform.norm_qExpansion_coeff_prime_lt_of_levelOne_rat`,
  `TauCeti.norm_qExpansion_discriminantNewform_coeff_prime_lt`,
  `ModularForm.abs_ramanujanTau_prime_lt`, `ModularForm.abs_ramanujanTau_le`.

## References

- M. Eichler, *Quaternäre quadratische Formen und die Riemannsche Vermutung für die
  Kongruenzzetafunktion*, Arch. Math. **5** (1954), 355–366, DOI `10.1007/BF01898375`.
- G. Shimura, *Correspondances modulaires et les fonctions $\zeta$ de courbes algébriques*,
  J. Math. Soc. Japan **10** (1958), 1–28, DOI `10.2969/jmsj/01010001`.
- P. Deligne, *Formes modulaires et représentations $\ell$-adiques*, Sém. Bourbaki 1968/69,
  Exp. 355, Lecture Notes in Math. **179**, Springer (1971), 139–172,
  DOI `10.1007/BFb0058810`.
- P. Deligne, *La conjecture de Weil. I*, Publ. Math. Inst. Hautes Études Sci. **43** (1974),
  273–307, Theorem 1.6 and §8.2, DOI `10.1007/BF02684373`.
- W.-C. W. Li, *Newforms and functional equations*, Math. Ann. **212** (1975), 285–315,
  DOI `10.1007/BF01344466`.
- T. Miyake, *Modular Forms*, Springer (1989), DOI `10.1007/3-540-29593-3`.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), DOI `10.1007/b138781`.
-/

public section

open UpperHalfPlane
open scoped ArithmeticFunction.sigma MatrixGroups

/-! ### 1. Archimedean Strictness Characterization (under standard Lean axioms)-/

namespace Complex

/-- Two complex numbers `α` and `β` are distinct if and only if the discriminant
`(α + β) ^ 2 - 4 * (α * β) = (α - β) ^ 2` of `(X - α)(X - β)` is nonzero. -/
theorem ne_iff_add_sq_ne_four_mul {α β : ℂ} :
    α ≠ β ↔ (α + β) ^ 2 ≠ 4 * (α * β) := by
  refine not_iff_not.mpr ⟨fun h ↦ by rw [h]; ring, fun h ↦ ?_⟩
  have hsub : (α - β) ^ 2 = 0 := by linear_combination h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)

/-- **Archimedean strictness via the parallelogram identity (standard Lean axioms only)**: for
complex numbers `α, β` on the circle of radius `R > 0`, `‖α + β‖ < 2 * R` holds if and only if
`α ≠ β`. -/
theorem norm_add_lt_two_mul_iff_ne_of_norm_eq {α β : ℂ} {R : ℝ} (hR : 0 < R)
    (hα : ‖α‖ = R) (hβ : ‖β‖ = R) :
    ‖α + β‖ < 2 * R ↔ α ≠ β := by
  have hpara : ‖α + β‖ ^ 2 + ‖α - β‖ ^ 2 = (2 * R) ^ 2 := by
    have hsq : Complex.normSq (α + β) + Complex.normSq (α - β) =
        2 * Complex.normSq α + 2 * Complex.normSq β := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hα, hβ] at hsq
    linarith
  rw [(sq_lt_sq₀ (norm_nonneg _) (mul_pos two_pos hR).le).symm]
  constructor
  · intro hlt hEq
    subst hEq
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hpara
    linarith
  · intro hne
    have hpos : 0 < ‖α - β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    linarith

/-- **Discriminant form of archimedean strictness (standard Lean axioms only)**: for complex numbers
`α, β` of norm `R > 0`, `‖α + β‖ < 2 * R` holds if and only if `(α + β) ^ 2 ≠ 4 * (α * β)`. -/
theorem norm_add_lt_two_mul_iff_sq_ne_four_mul {α β : ℂ} {R : ℝ} (hR : 0 < R)
    (hα : ‖α‖ = R) (hβ : ‖β‖ = R) :
    ‖α + β‖ < 2 * R ↔ (α + β) ^ 2 ≠ 4 * (α * β) :=
  (norm_add_lt_two_mul_iff_ne_of_norm_eq hR hα hβ).trans ne_iff_add_sq_ne_four_mul

end Complex

/-! ### 2. Level-One Weight Parity and Rational Non-Coincidence (under standard Lean axioms)-/

namespace HeckeRing.GL2.Newform

/-- Every level-`1` newform of natural weight `k` has even weight `k`, since `S_k(SL₂(ℤ)) = 0`
for odd `k`. -/
theorem even_of_levelOne {k : ℕ} (f : HeckeRing.GL2.Newform 1 (k : ℤ)) : Even k := by
  rcases Nat.even_or_odd k with hk | hk
  · exact hk
  · exfalso
    have hkZ : Odd (k : ℤ) := by obtain ⟨m, rfl⟩ := hk; exact ⟨m, by push_cast; ring⟩
    have : Subsingleton (CuspForm 𝒮ℒ (k : ℤ)) :=
      TauCeti.subsingleton_cuspForm_levelOne (Or.inl hkZ)
    exact f.ne_zero
      ((TauCeti.cuspFormGamma1OneEquiv (k : ℤ)).injective (Subsingleton.elim _ _))

/-- **Level-one rational-coefficient non-coincidence (standard Lean axioms only)**: for any weight
`k ≥ 2`, any level-`1` newform `f` of weight `k`, and any prime `ℓ` whose `ℓ`-th Fourier coefficient
is rational, the Satake discriminant cannot vanish: `a_ℓ(f) ^ 2 ≠ 4 * χ(ℓ) * ℓ ^ (k - 1)`. -/
theorem qExpansion_coeff_sq_ne_four_mul_pow_of_levelOne_rat {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform 1 (k : ℤ)) {ℓ : ℕ} (hℓ : ℓ.Prime) {q : ℚ}
    (hq : (qExpansion 1 f.toCuspForm).coeff ℓ = q) :
    ((qExpansion 1 f.toCuspForm).coeff ℓ) ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ (Nat.coprime_one_right ℓ)) : ℂ) * (ℓ : ℂ) ^ (k - 1) := by
  intro hEq
  have hunit : ZMod.unitOfCoprime ℓ (Nat.coprime_one_right ℓ) = 1 := Subsingleton.elim _ _
  rw [hq, hunit, map_one, Units.val_one, mul_one] at hEq
  have hrat : q ^ 2 = 4 * (ℓ : ℚ) ^ (k - 1) := by exact_mod_cast hEq
  have hden : (q.num : ℚ) ^ 2 = 4 * (ℓ : ℚ) ^ (k - 1) * (q.den : ℚ) ^ 2 := by
    rw [← Rat.mul_den_eq_num q, mul_pow, hrat]
  have hdenZ : q.num ^ 2 = 4 * (ℓ : ℤ) ^ (k - 1) * (q.den : ℤ) ^ 2 := by exact_mod_cast hden
  rw [← Int.natAbs_sq q.num] at hdenZ
  have hnat : q.num.natAbs ^ 2 = 4 * ℓ ^ (k - 1) * q.den ^ 2 := by exact_mod_cast hdenZ
  have hpow_pos : 0 < ℓ ^ (k - 1) := pow_pos hℓ.pos _
  have hden_pos : 0 < q.den := q.den_pos
  have hfac := congrArg (fun n : ℕ ↦ n.factorization ℓ) hnat
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (mul_ne_zero (by positivity) hpow_pos.ne')
      (pow_ne_zero 2 hden_pos.ne'),
    Nat.factorization_mul (by positivity) hpow_pos.ne',
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hℓ.factorization_self, mul_one] at hfac
  obtain ⟨m, rfl⟩ := f.even_of_levelOne
  omega

end HeckeRing.GL2.Newform

/-! ### 3. Discriminant Newform and Base Case at `ℓ = 2` (under standard Lean axioms)-/

namespace TauCeti

/-- The modular discriminant $\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$, bundled as a
level-one, weight-`12` newform `HeckeRing.GL2.Newform 1 12`. -/
noncomputable def discriminantNewform : HeckeRing.GL2.Newform 1 12 where
  toEigenformAwayFromLevel := discriminantEigenform.toEigenformAwayFromLevel
  isNew := by simp [cuspFormsNew_one]
  isNorm := by simpa using ModularForm.discriminant_qExpansion_coeff_one

/-- Explicit defining formula for `TauCeti.discriminantNewform`. -/
theorem discriminantNewform_def :
    discriminantNewform =
      { toEigenformAwayFromLevel := discriminantEigenform.toEigenformAwayFromLevel
        isNew := by simp [cuspFormsNew_one]
        isNorm := by simpa using ModularForm.discriminant_qExpansion_coeff_one } := by
  rw [discriminantNewform]

/-- The underlying `Γ₁(1)` cusp form of `TauCeti.discriminantNewform` agrees with that of
`TauCeti.discriminantEigenform`. -/
@[simp, grind =]
theorem discriminantNewform_toCuspForm :
    discriminantNewform.toCuspForm = discriminantEigenform.toCuspForm := by
  rw [discriminantNewform, HeckeRing.GL2.Eigenform.toEigenformAwayFromLevel_toCuspForm]

/-- Pointwise evaluation of `TauCeti.discriminantNewform` on `ℍ` agrees with
`ModularForm.discriminant`. -/
@[grind =]
theorem coe_discriminantNewform :
    (discriminantNewform.toCuspForm : ℍ → ℂ) = ModularForm.discriminant := by
  rw [discriminantNewform_toCuspForm, coe_discriminantEigenform]

/-- `TauCeti.discriminantNewform` has trivial nebentypus `1`. -/
@[simp, grind =]
theorem discriminantNewform_χ : discriminantNewform.χ = 1 := by
  rw [discriminantNewform, HeckeRing.GL2.Eigenform.toEigenformAwayFromLevel_χ,
    discriminantEigenform_χ]

/-- Viewing `TauCeti.discriminantNewform` as a full Hecke eigenform recovers
`TauCeti.discriminantEigenform`. -/
@[simp, grind =]
theorem discriminantNewform_toEigenform :
    discriminantNewform.toEigenform = discriminantEigenform :=
  HeckeRing.GL2.Eigenform.ext
    (by rw [HeckeRing.GL2.Newform.toEigenform_toCuspForm, discriminantNewform_toCuspForm])

/-- Every `q`-expansion coefficient of `TauCeti.discriminantNewform` equals Ramanujan's integer
tau function `(ModularForm.ramanujanTau n : ℂ)`. -/
@[grind =]
theorem qExpansion_discriminantNewform_coeff (n : ℕ) :
    (qExpansion 1 discriminantNewform.toCuspForm).coeff n = ModularForm.ramanujanTau n := by
  rw [coe_discriminantNewform, ModularForm.ramanujanTau_spec]

/-- **Unconditional base case at `ℓ = 2` for `Δ` (standard Lean axioms only)**: without invoking
Deligne's megatheorem, `|τ(2)| = |-24| = 24 < 64√2 = 2 * 2 ^ ((12 - 1) / 2)`. -/
theorem norm_qExpansion_discriminantNewform_coeff_two_lt :
    ‖(qExpansion 1 TauCeti.discriminantNewform.toCuspForm).coeff 2‖ <
      2 * (2 : ℝ) ^ (((12 : ℝ) - 1) / 2) := by
  rw [qExpansion_discriminantNewform_coeff, ModularForm.ramanujanTau_two]
  have hnorm : ‖((-24 : ℤ) : ℂ)‖ = 24 := by norm_num
  rw [hnorm]
  have hrhs_pos : 0 < 2 * (2 : ℝ) ^ (((12 : ℝ) - 1) / 2) := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 hrhs_pos.le ?_
  have hsq : (2 * (2 : ℝ) ^ (((12 : ℝ) - 1) / 2)) ^ 2 = 8192 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hsq]
  norm_num

/-- **Unconditional Satake purity at `ℓ = 2` for `Δ` (standard Lean axioms only)**: the quadratic
polynomial `X² + 24 X + 2¹¹` of `TauCeti.discriminantNewform` at `ℓ = 2` factors under standard
Lean axioms into two complex conjugate roots of exact modulus `2 ^ (11 / 2)`. -/
theorem hasPureSatakeParameters_discriminantNewform_two :
    ∃ α β : ℂ,
      α + β = (qExpansion 1 TauCeti.discriminantNewform.toCuspForm).coeff 2 ∧
      α * β = (TauCeti.discriminantNewform.χ
        (ZMod.unitOfCoprime 2
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
            Nat.prime_two.not_dvd_one)) : ℂ) * (2 : ℂ) ^ (12 - 1) ∧
      ‖α‖ = (2 : ℝ) ^ (((12 : ℝ) - 1) / 2) ∧
      ‖β‖ = (2 : ℝ) ^ (((12 : ℝ) - 1) / 2) := by
  set R : ℝ := (2 : ℝ) ^ (((12 : ℝ) - 1) / 2)
  have hR : 0 ≤ R := by positivity
  have hsym : starRingEnd ℂ ((qExpansion 1 discriminantNewform.toCuspForm).coeff 2) =
      (1 : ℂ)⁻¹ * (qExpansion 1 discriminantNewform.toCuspForm).coeff 2 := by
    rw [qExpansion_discriminantNewform_coeff, ModularForm.ramanujanTau_two]
    simpa using map_natCast (starRingEnd ℂ) 24
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ :=
    ModularForm.exists_satake_roots_of_norm_le_two_mul_unit_symm hR norm_one hsym
      norm_qExpansion_discriminantNewform_coeff_two_lt.le
  refine ⟨α, β, hsum, ?_, hα, hβ⟩
  have hR_sq : (R : ℂ) ^ 2 = (2 : ℂ) ^ (12 - 1) := by
    dsimp [R]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hprod, one_mul, discriminantNewform_χ, MonoidHom.one_apply, Units.val_one, one_mul, hR_sq]

end TauCeti

/-! ### 4. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

namespace ModularForm

/-- **Sharpness of cuspidality (standard Lean axioms only)**: for every weight `k ≥ 2` and every
prime `ℓ`, the Eisenstein prime divisor sum `1 + ℓ ^ (k - 1) = σ_{k-1}(ℓ)` strictly exceeds
Deligne's cuspidal bound `2 * ℓ ^ ((k - 1) / 2)`. -/
theorem two_mul_rpow_lt_one_add_pow {k : ℕ} (hk : 2 ≤ k) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    2 * (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) < 1 + (ℓ : ℝ) ^ (k - 1) := by
  set x : ℝ := (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2)
  have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.one_lt
  have hexp : 0 < ((k : ℝ) - 1) / 2 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hx1 : 1 < x := Real.one_lt_rpow hℓ1 hexp
  have hx_sq : x ^ 2 = (ℓ : ℝ) ^ (k - 1) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg ℓ),
      show (((k : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      Real.rpow_natCast]
  have hpos : 0 < (x - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx1)
  linarith

/-- **Sharpness of the divisor factor `d(n)` at `n = p ^ 2` (standard Lean axioms only)**:
coinciding pure Satake parameters `α = β = p ^ ((k - 1) / 2)` satisfy
`‖α‖ = ‖β‖ = p ^ ((k - 1) / 2)` and `α * β = p ^ (k - 1)`, while `(α + β) ^ 2 - α * β` achieves
`3 * p ^ (k - 1) = d(p ^ 2) * (p ^ 2) ^ ((k - 1) / 2) > 2 * (p ^ 2) ^ ((k - 1) / 2)`. -/
theorem exists_pure_satake_prime_sq_eq_divisor_bound {k : ℕ} (hk : 2 ≤ k) {p : ℕ}
    (hp : p.Prime) :
    ∃ α β : ℂ,
      α = β ∧
      ‖α‖ = (p : ℝ) ^ (((k : ℝ) - 1) / 2) ∧
      ‖β‖ = (p : ℝ) ^ (((k : ℝ) - 1) / 2) ∧
      α * β = (p : ℂ) ^ (k - 1) ∧
      ‖(α + β) ^ 2 - α * β‖ = 3 * (p : ℝ) ^ (k - 1) ∧
      3 * (p : ℝ) ^ (k - 1) =
        ((p ^ 2).divisors.card : ℝ) * ((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) ∧
      2 * ((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) < ‖(α + β) ^ 2 - α * β‖ := by
  set R : ℝ := (p : ℝ) ^ (((k : ℝ) - 1) / 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hp_pos _
  have hR_sq_real : R ^ 2 = (p : ℝ) ^ (k - 1) := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      show (((k : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      Real.rpow_natCast]
  have hp2_rpow : ((p ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) = (p : ℝ) ^ (k - 1) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le,
      show ((2 : ℕ) : ℝ) * (((k : ℝ) - 1) / 2) = ((k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      Real.rpow_natCast]
  have hcard : (p ^ 2).divisors.card = 3 := by
    rw [Nat.divisors_prime_pow hp 2, Finset.card_map, Finset.card_range]
  have hnorm_R : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hprod : (R : ℂ) * (R : ℂ) = (p : ℂ) ^ (k - 1) := by
    rw [← sq, ← Complex.ofReal_pow, hR_sq_real, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hnorm_p2 : ‖((R : ℂ) + (R : ℂ)) ^ 2 - (R : ℂ) * (R : ℂ)‖ = 3 * (p : ℝ) ^ (k - 1) := by
    have hcalc : ((R : ℂ) + (R : ℂ)) ^ 2 - (R : ℂ) * (R : ℂ) = ((3 * R ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcalc, Complex.norm_real, Real.norm_of_nonneg (by positivity), hR_sq_real]
  refine ⟨(R : ℂ), (R : ℂ), rfl, hnorm_R, hnorm_R, hprod, hnorm_p2, ?_, ?_⟩
  · rw [hcard, hp2_rpow]; norm_num
  · rw [hnorm_p2, hp2_rpow]
    have hp_pow_pos : 0 < (p : ℝ) ^ (k - 1) := pow_pos hp_pos _
    linarith

end ModularForm

namespace TauCeti

/-- **Non-cuspidal modular eigenform counterexample (standard Lean axioms only)**: for every even
weight `k ≥ 4` and every prime `ℓ`, the normalized level-one Eisenstein series `ModularForm.E hk`
is a genuine holomorphic modular eigenform of `heckeTLevelOne k ℓ` whose eigenvalue `σ_{k-1}(ℓ)`
violates Deligne's prime bound `2 * ℓ ^ ((k - 1) / 2)`. -/
theorem norm_eigenvalue_E_gt_two_mul_rpow {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {ℓ : ℕ}
    (hℓ : ℓ.Prime) :
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    heckeTLevelOne k ℓ (ModularForm.E hk) = (σ (k - 1) ℓ : ℂ) • ModularForm.E hk ∧
      ‖(σ (k - 1) ℓ : ℂ)‖ = 1 + (ℓ : ℝ) ^ (k - 1) ∧
      2 * (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) < ‖(σ (k - 1) ℓ : ℂ)‖ := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hσ : (σ (k - 1) ℓ : ℝ) = 1 + (ℓ : ℝ) ^ (k - 1) := by
    have h1 := ArithmeticFunction.sigma_prime_pow_succ (j := k - 1) hℓ 0
    simp only [zero_add, pow_one, pow_zero, ArithmeticFunction.sigma_one, mul_one] at h1
    rw [show ((σ (k - 1) ℓ : ℕ) : ℝ) = ((ℓ ^ (k - 1) + 1 : ℕ) : ℝ) by exact_mod_cast h1]
    push_cast
    ring
  have hnorm : ‖(σ (k - 1) ℓ : ℂ)‖ = 1 + (ℓ : ℝ) ^ (k - 1) := by
    rw [Complex.norm_natCast, hσ]
  exact ⟨heckeTLevelOne_E hk ℓ, hnorm,
    hnorm.symm ▸ ModularForm.two_mul_rpow_lt_one_add_pow (by have := hk2.two_dvd; omega) hℓ⟩

end TauCeti

namespace HeckeRing.GL2.Newform

/-- **Sharpness of `¬ ℓ ∣ N` in Satake purity (standard Lean axioms only)**: at any bad prime
`ℓ ∣ N`, `0` belongs to `f.satakeParameters ℓ`, so the Satake roots do not both have modulus
`ℓ ^ ((k - 1) / 2)`. -/
theorem exists_mem_satakeParameters_norm_ne_of_dvd {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ℓ ∣ N) :
    ∃ α ∈ f.satakeParameters ℓ, ‖α‖ ≠ (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  have hncop : ¬ ℓ.Coprime N := hℓ.dvd_iff_not_coprime.mp hℓN
  refine ⟨0, ?_, ?_⟩
  · rw [f.satakeParameters_of_not_coprime hncop]; simp
  · rw [norm_zero]; exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hℓ.pos) _).ne

/-! ### 5. Deligne's Satake Purity Theorem (from Symmetric-Power Automorphy) -/

private lemma coeff_succ_X_mul_eq (g : PowerSeries ℂ) (n : ℕ) :
    (PowerSeries.X * g).coeff (n + 1) = g.coeff n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (PowerSeries.X : PowerSeries ℂ).coeff i * g.coeff j),
    Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro i _ hi
    simp [PowerSeries.coeff_X, hi]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma one_sub_C_mul_X_mul_mk_pow (w : ℂ) :
    (1 - PowerSeries.C w * PowerSeries.X) * PowerSeries.mk (fun r ↦ w ^ r) = 1 := by
  ext r
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases r with
  | zero => simp [PowerSeries.coeff_mk]
  | succ n =>
    rw [coeff_succ_X_mul_eq]
    simp [PowerSeries.coeff_mk, pow_succ']

private lemma summable_and_tsum_mul_one_sub_C_X {g : PowerSeries ℂ} {z : ℂ}
    (hg : Summable (fun r : ℕ ↦ g.coeff r * z ^ r)) (w : ℂ) :
    Summable (fun r : ℕ ↦ ((1 - PowerSeries.C w * PowerSeries.X) * g).coeff r * z ^ r) ∧
      ∑' r : ℕ, ((1 - PowerSeries.C w * PowerSeries.X) * g).coeff r * z ^ r =
        (1 - w * z) * ∑' r : ℕ, g.coeff r * z ^ r := by
  let a : ℕ → ℂ := fun r ↦ g.coeff r * z ^ r
  let b : ℕ → ℂ := fun r ↦ match r with | 0 => 0 | n + 1 => (w * z) * a n
  have hterm : ∀ r : ℕ,
      ((1 - PowerSeries.C w * PowerSeries.X) * g).coeff r * z ^ r = a r - b r := by
    intro r
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    cases r with
    | zero => simp [a, b]
    | succ n =>
      rw [coeff_succ_X_mul_eq]
      simp only [a, b, pow_succ']
      ring
  have hb : Summable b := (summable_nat_add_iff 1).mp (by
    simpa [b] using hg.mul_left (w * z))
  have htsum_b : ∑' r : ℕ, b r = (w * z) * ∑' r : ℕ, a r := by
    rw [hb.tsum_eq_zero_add]
    simp only [b, zero_add, tsum_mul_left]
  refine ⟨by simpa [hterm] using hg.sub hb, ?_⟩
  simp_rw [hterm]
  rw [hg.tsum_sub hb, htsum_b]
  ring

private lemma summable_and_tsum_prod_one_sub_C_X {g : PowerSeries ℂ} {z : ℂ}
    (hg : Summable (fun r : ℕ ↦ g.coeff r * z ^ r)) (w : ℕ → ℂ) (K : ℕ) :
    Summable (fun r : ℕ ↦
        ((∏ j ∈ Finset.range K, (1 - PowerSeries.C (w j) * PowerSeries.X)) * g).coeff r *
          z ^ r) ∧
      ∑' r : ℕ,
        ((∏ j ∈ Finset.range K, (1 - PowerSeries.C (w j) * PowerSeries.X)) * g).coeff r * z ^ r =
          (∏ j ∈ Finset.range K, (1 - w j * z)) * ∑' r : ℕ, g.coeff r * z ^ r := by
  induction K with
  | zero => simp [hg]
  | succ K ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_comm _ (1 - PowerSeries.C (w K) * _),
      mul_assoc]
    obtain ⟨hs, ht⟩ := summable_and_tsum_mul_one_sub_C_X ih.1 (w K)
    refine ⟨hs, ?_⟩
    rw [ht, ih.2]
    ring

@[megatheorem_corollary]
private lemma norm_le_one_of_unitarySatakeParameters_eq_pair {N : ℕ} [NeZero N] {k : ℕ}
    (hk : 2 ≤ k) (f : HeckeRing.GL2.Newform N (k : ℤ)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hcop : ℓ.Coprime N) {u v : ℂ} (hpair : f.unitarySatakeParameters ℓ = {u, v}) :
    ‖u‖ ≤ 1 := by
  by_contra hnot
  have hlt : 1 < ‖u‖ := not_le.mp hnot
  have hu0 : u ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hlt)
  have htend : Filter.Tendsto (fun m : ℕ ↦ ‖u‖ ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hlt
  obtain ⟨m, hm1, hmlt⟩ : ∃ m : ℕ, 1 ≤ m ∧ (ℓ : ℝ) ^ 2 < ‖u‖ ^ m := by
    have hev := (Filter.eventually_ge_atTop 1).and (htend.eventually_gt_atTop ((ℓ : ℝ) ^ 2))
    exact hev.exists
  obtain ⟨L, hL_summ, hL_agree, -⟩ :=
    PaperLib.ModularForm.newform_symmPower_automorphy (by exact_mod_cast hk) f hm1
  have hsum2 : Summable (fun n : ℕ ↦ LSeries.term L.coeff 2 n) :=
    hL_summ 2 (by norm_num)
  have hsub : Summable (fun r : ℕ ↦ LSeries.term L.coeff 2 (ℓ ^ r)) :=
    hsum2.comp_injective (Nat.pow_right_injective hℓ.one_lt)
  let c : ℕ → ℂ := fun r ↦ (symmPowerLocalInvSeries m {u, v}).coeff r
  have hsub_eq : ∀ r : ℕ, LSeries.term L.coeff 2 (ℓ ^ r) = c r * ((ℓ : ℂ) ^ (-2 : ℤ)) ^ r := by
    intro r
    have hpow_ne : ℓ ^ r ≠ 0 := pow_ne_zero r hℓ.ne_zero
    rw [LSeries.term_of_ne_zero hpow_ne, hL_agree (ℓ ^ r) (hcop.pow_left r),
      f.symmPowerCoeff_prime_pow m hℓ r, hpair]
    simp only [c, Nat.cast_pow, Complex.cpow_ofNat, div_eq_mul_inv, zpow_neg, zpow_two,
      inv_pow, mul_pow]
    ring
  have hsub_norm : Summable (fun r : ℕ ↦ ‖c r * ((ℓ : ℂ) ^ (-2 : ℤ)) ^ r‖) :=
    (hsub.congr hsub_eq).norm
  let z : ℂ := (u ^ m)⁻¹
  have hz_le : ‖z‖ ≤ ‖(ℓ : ℂ) ^ (-2 : ℤ)‖ := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hℓ.pos) 2
    rw [show ‖z‖ = (‖u‖ ^ m)⁻¹ by simp [z],
      show ‖(ℓ : ℂ) ^ (-2 : ℤ)‖ = ((ℓ : ℝ) ^ 2)⁻¹ by simp]
    exact (inv_le_inv₀ (pow_pos (lt_trans zero_lt_one hlt) m) hℓ_pos).mpr hmlt.le
  have hcz : Summable (fun r : ℕ ↦ c r * z ^ r) := by
    refine .of_norm (hsub_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz_le r) (norm_nonneg _)
  let w : ℕ → ℂ := fun j ↦ u ^ (m - j) * v ^ j
  have hprod_one :
      (∏ j ∈ Finset.range (m + 1), (1 - PowerSeries.C (w j) * PowerSeries.X)) *
        symmPowerLocalInvSeries m {u, v} = 1 := by
    rw [symmPowerLocalInvSeries_pair, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ one_sub_C_mul_X_mul_mk_pow (w j)
  have htsum_eq := (summable_and_tsum_prod_one_sub_C_X hcz w (m + 1)).2
  rw [hprod_one] at htsum_eq
  have hlhs : ∑' r : ℕ, (1 : PowerSeries ℂ).coeff r * z ^ r = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro r hr
      simp [PowerSeries.coeff_one, hr]
  have hzero_fac : ∏ j ∈ Finset.range (m + 1), (1 - w j * z) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ m)) ?_
    simp [w, z, mul_inv_cancel₀ (pow_ne_zero m hu0)]
  rw [hlhs, hzero_fac, zero_mul] at htsum_eq
  exact one_ne_zero htsum_eq

/-- **Deligne's Ramanujan–Petersson Satake purity theorem**: for every cuspidal newform `f` of
level `N ≥ 1` and integer weight `k ≥ 2`, and every prime `ℓ ∤ N`, the Satake polynomial
`X² - a_ℓ(f) X + χ(ℓ) ℓ^{k - 1}` splits over `ℂ` into two roots `α, β` both of exact archimedean
absolute value `ℓ ^ ((k - 1) / 2)`.

Derived here from `PaperLib.ModularForm.newform_symmPower_automorphy` (Newton–Thorne 2021,
Hecke 1920, Jacquet–Shalika 1981) via Langlands's (1970) symmetric-power deduction.

References:
- M. Eichler, *Quaternäre quadratische Formen und die Riemannsche Vermutung für die
  Kongruenzzetafunktion*, Arch. Math. **5** (1954), 355–366 (`k = 2`).
- G. Shimura, *Correspondances modulaires et les fonctions ζ de courbes algébriques*,
  J. Math. Soc. Japan **10** (1958), 1–28 (`k = 2`).
- R. P. Langlands, *Problems in the theory of automorphic forms*, Lecture Notes in Math. **170**,
  Springer (1970), 18–61.
- P. Deligne, *Formes modulaires et représentations $\ell$-adiques*, Sém. Bourbaki 1968/69,
  Exp. 355, Lecture Notes in Math. **179**, Springer (1971), 139–172.
- P. Deligne, *La conjecture de Weil. I*, Publ. Math. Inst. Hautes Études Sci. **43** (1974),
  273–307, Theorem 1.6 and §8.2.
- J. Newton and J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms, I & II*,
  Publ. Math. Inst. Hautes Études Sci. **134** (2021), 1–116 and 117–152. -/
@[megatheorem_corollary]
theorem hasPureSatakeParameters {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    ∃ α β : ℂ,
      α + β = (qExpansion 1 f.toCuspForm).coeff ℓ ∧
      α * β = (f.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) : ℂ) *
        (ℓ : ℂ) ^ (k - 1) ∧
      ‖α‖ = (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) ∧
      ‖β‖ = (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  have hcop : ℓ.Coprime N := hℓ.coprime_iff_not_dvd.mpr hℓN
  obtain ⟨α₀, β₀, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair ℓ
  obtain ⟨hsum₀, hprod₀⟩ := (f.unitarySatakeParameters_eq_pair_iff hℓ.ne_zero).mp hpair
  have hα₀_le : ‖α₀‖ ≤ 1 := norm_le_one_of_unitarySatakeParameters_eq_pair hk f hℓ hcop hpair
  have hβ₀_le : ‖β₀‖ ≤ 1 :=
    norm_le_one_of_unitarySatakeParameters_eq_pair hk f hℓ hcop (v := α₀)
      (by rw [hpair, Multiset.pair_comm])
  have hmul_norm : ‖α₀‖ * ‖β₀‖ = 1 := by
    rw [← norm_mul, hprod₀, ← ZMod.coe_unitOfCoprime ℓ hcop]
    exact DirichletCharacter.unit_norm_eq_one f.dirichletLift (ZMod.unitOfCoprime ℓ hcop)
  have hα₀ : ‖α₀‖ = 1 := le_antisymm hα₀_le (by nlinarith [norm_nonneg α₀, norm_nonneg β₀])
  have hβ₀ : ‖β₀‖ = 1 := le_antisymm hβ₀_le (by nlinarith [norm_nonneg α₀, norm_nonneg β₀])
  set R : ℝ := (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hℓ.pos) _
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hR_sq : (R : ℂ) ^ 2 = (ℓ : ℂ) ^ (k - 1) := by
    dsimp [R]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg ℓ),
      show (((k : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  refine ⟨(R : ℂ) * α₀, (R : ℂ) * β₀, ?_, ?_, ?_, ?_⟩
  · rw [← mul_add, hsum₀, Int.cast_natCast, mul_div_cancel₀ _ hR_ne]
  · rw [show (R : ℂ) * α₀ * ((R : ℂ) * β₀) = (α₀ * β₀) * (R : ℂ) ^ 2 by ring,
      hprod₀, f.dirichletLift_apply_of_coprime hcop, hR_sq]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hα₀, mul_one]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hβ₀, mul_one]

/-! ### 6. Unconditional Ramanujan–Petersson Corollaries -/

/-- Every root in `f.satakeParameters ℓ` at a good prime `ℓ ∤ N` has norm `ℓ ^ ((k - 1) / 2)`. -/
@[megatheorem_corollary]
theorem norm_satakeParameters_eq {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    {z : ℂ} (hz : z ∈ f.satakeParameters ℓ) :
    ‖z‖ = (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := f.hasPureSatakeParameters hk hℓ hℓN
  have hcop : ℓ.Coprime N := hℓ.coprime_iff_not_dvd.mpr hℓN
  have hpair : f.satakeParameters ℓ = {α, β} := by
    rw [f.satakeParameters_eq_pair_iff, f.dirichletLift_apply_of_coprime hcop]
    exact ⟨hsum, by rw [hprod, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]⟩
  rw [hpair] at hz
  rcases (by simpa using hz : z = α ∨ z = β) with rfl | rfl
  · exact hα
  · exact hβ

/-- **Deligne's good-prime Ramanujan–Petersson bound for newforms**: for `k ≥ 2`, a newform `f`
of level `N` and weight `k`, and a prime `ℓ ∤ N`, `‖a_ℓ(f)‖ ≤ 2 * ℓ ^ ((k - 1) / 2)`. -/
@[megatheorem_corollary]
theorem norm_qExpansion_coeff_prime_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    ‖(qExpansion 1 f.toCuspForm).coeff ℓ‖ ≤ 2 * (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  obtain ⟨α, β, hsum, -, hα, hβ⟩ := f.hasPureSatakeParameters hk hℓ hℓN
  rw [← hsum]
  exact (norm_add_le α β).trans (by rw [hα, hβ]; ring_nf; rfl)

/-- Every cuspidal newform of integer weight `k ≥ 2` unconditionally satisfies
`ModularForm.HasDeligneGoodPrimeBound`. -/
@[megatheorem_corollary]
theorem hasDeligneGoodPrimeBound {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) (k : ℤ) := by
  rw [ModularForm.hasDeligneGoodPrimeBound_iff_not_dvd]
  intro ℓ hℓ hℓN
  simpa only [Int.cast_natCast] using f.norm_qExpansion_coeff_prime_le hk hℓ hℓN

/-- **Unconditional Deligne divisor bound for newforms**: combining Deligne's Satake purity at
good primes with Li's bad-prime bounds and Satake recurrence propagation yields
`ModularForm.HasDeligneDivisorBound` for all `n ≥ 1` (including bad primes). -/
@[megatheorem_corollary]
theorem hasDeligneDivisorBound {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ModularForm.HasDeligneDivisorBound
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) (k : ℤ) :=
  f.hasDeligneDivisorBound_iff_hasDeligneGoodPrimeBound.mpr (f.hasDeligneGoodPrimeBound hk)

/-- Every cuspidal newform of integer weight `k ≥ 2` unconditionally satisfies
`ModularForm.HasDelignePrimeBound` at all primes (both good and bad). -/
@[megatheorem_corollary]
theorem hasDelignePrimeBound {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    ModularForm.HasDelignePrimeBound
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) (k : ℤ) :=
  (f.hasDeligneDivisorBound hk).hasDelignePrimeBound

/-- **Explicit Deligne divisor bound for all positive Fourier coefficients of a newform**: for
`k ≥ 2`, `f : Newform N (k : ℤ)`, and every `n ≥ 1` (including indices divisible by bad primes),
`‖a_n(f)‖ ≤ d(n) * n ^ ((k - 1) / 2)`. -/
@[megatheorem_corollary]
theorem norm_qExpansion_coeff_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    ‖(qExpansion 1 f.toCuspForm).coeff n‖ ≤
      (n.divisors.card : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  simpa only [Int.cast_natCast] using
    (ModularForm.hasDeligneDivisorBound_iff _ _).mp (f.hasDeligneDivisorBound hk) n hn

/-- **Strict prime Ramanujan–Petersson bound for level-one newforms with rational coefficients**:
for `k ≥ 2`, any level-`1` newform `f` of weight `k`, and any prime `ℓ` with `a_ℓ(f) ∈ ℚ`,
`‖a_ℓ(f)‖ < 2 * ℓ ^ ((k - 1) / 2)`. -/
@[megatheorem_corollary]
theorem norm_qExpansion_coeff_prime_lt_of_levelOne_rat {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform 1 (k : ℤ)) {ℓ : ℕ} (hℓ : ℓ.Prime) {q : ℚ}
    (hq : (qExpansion 1 f.toCuspForm).coeff ℓ = q) :
    ‖(qExpansion 1 f.toCuspForm).coeff ℓ‖ < 2 * (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  have hℓ1 : ¬ ℓ ∣ 1 := hℓ.not_dvd_one
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := f.hasPureSatakeParameters hk hℓ hℓ1
  have hR : 0 < (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hℓ.pos) _
  rw [← hsum]
  refine (Complex.norm_add_lt_two_mul_iff_sq_ne_four_mul hR hα hβ).mpr ?_
  rw [hsum, hprod, ← mul_assoc]
  exact f.qExpansion_coeff_sq_ne_four_mul_pow_of_levelOne_rat hk hℓ hq

end HeckeRing.GL2.Newform

namespace HeckeRing.GL2

/-- **Satake purity for good Hecke eigenforms (`EigenformAwayFromLevel`)**: via the Atkin–Lehner–Li
newform decomposition `EigenformAwayFromLevel.exists_newform_mem_span_levelRaise`, every good
cuspidal eigenform `f` of level `M` and weight `k ≥ 2` has pure Satake parameters at every prime
`ℓ ∤ M`. -/
@[megatheorem_corollary]
theorem EigenformAwayFromLevel.hasPureSatakeParameters_of_not_dvd {M : ℕ} [NeZero M] {k : ℕ}
    (hk : 2 ≤ k) (f : HeckeRing.GL2.EigenformAwayFromLevel M (k : ℤ)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓM : ¬ ℓ ∣ M) :
    ∃ α β : ℂ,
      α + β = f.eigenvalue ⟨ℓ, hℓ.pos⟩ (hℓ.coprime_iff_not_dvd.mpr hℓM) ∧
      α * β = (f.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM)) : ℂ) *
        (ℓ : ℂ) ^ (k - 1) ∧
      ‖α‖ = (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) ∧
      ‖β‖ = (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  obtain ⟨N, _, hNM, g, hgχ, hgeig, -, -⟩ := f.exists_newform_mem_span_levelRaise
  have hℓN : ¬ ℓ ∣ N := fun hdvd ↦ hℓM (hdvd.trans hNM)
  have hcopM : ℓ.Coprime M := hℓ.coprime_iff_not_dvd.mpr hℓM
  have hcopN : ℓ.Coprime N := hℓ.coprime_iff_not_dvd.mpr hℓN
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := g.hasPureSatakeParameters hk hℓ hℓN
  have hcoeff_g : (qExpansion 1 g.toCuspForm).coeff ℓ = g.eigenvalue ⟨ℓ, hℓ.pos⟩ hcopN := by
    simpa only [PNat.mk_coe] using
      g.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue g.isNorm ⟨ℓ, hℓ.pos⟩ hcopN
  have hunit_map : ZMod.unitsMap hNM (ZMod.unitOfCoprime ℓ hcopM) =
      ZMod.unitOfCoprime ℓ hcopN := by ext; simp [ZMod.coe_unitOfCoprime]
  have hχ_eq : g.χ (ZMod.unitOfCoprime ℓ hcopN) = f.χ (ZMod.unitOfCoprime ℓ hcopM) := by
    rw [← hunit_map, ← MonoidHom.comp_apply, hgχ]
  exact ⟨α, β, by rw [hsum, hcoeff_g, hgeig ℓ hℓ hcopM], by rw [hprod, hχ_eq], hα, hβ⟩

namespace Eigenform

/-- **Satake purity for normalized full Hecke eigenforms**: for any weight `k ≥ 2`, any normalized
cuspidal eigenform `f : Eigenform M (k : ℤ)` (`a_1(f) = 1`), and any prime `ℓ ∤ M`, the Satake
roots of `f` at `ℓ` have exact modulus `ℓ ^ ((k - 1) / 2)`. -/
@[megatheorem_corollary]
theorem hasPureSatakeParameters_of_not_dvd {M : ℕ} [NeZero M] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Eigenform M (k : ℤ))
    (hnorm : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ∃ α β : ℂ,
      α + β = (qExpansion 1 f.toCuspForm).coeff ℓ ∧
      α * β = (f.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓM)) : ℂ) *
        (ℓ : ℂ) ^ (k - 1) ∧
      ‖α‖ = (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) ∧
      ‖β‖ = (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  have hcopM : ℓ.Coprime M := hℓ.coprime_iff_not_dvd.mpr hℓM
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ :=
    f.toEigenformAwayFromLevel.hasPureSatakeParameters_of_not_dvd hk hℓ hℓM
  have hcoeff : (qExpansion 1 f.toCuspForm).coeff ℓ = f.eigenvalue ⟨ℓ, hℓ.pos⟩ := by
    simpa only [PNat.mk_coe] using f.qExpansion_coeff_eq_eigenvalue hnorm ⟨ℓ, hℓ.pos⟩
  have heig : f.toEigenformAwayFromLevel.eigenvalue ⟨ℓ, hℓ.pos⟩ hcopM =
      f.eigenvalue ⟨ℓ, hℓ.pos⟩ :=
    f.toEigenformAwayFromLevel_eigenvalue ⟨ℓ, hℓ.pos⟩ hcopM
  rw [f.toEigenformAwayFromLevel_χ] at hprod
  exact ⟨α, β, by rw [hsum, heig, hcoeff], hprod, hα, hβ⟩

/-- **Good-prime Ramanujan–Petersson bound for normalized cuspidal eigenforms**: for `k ≥ 2`, any
normalized `f : Eigenform M (k : ℤ)`, and any prime `ℓ ∤ M`,
`‖a_ℓ(f)‖ ≤ 2 * ℓ ^ ((k - 1) / 2)`. -/
@[megatheorem_corollary]
theorem norm_qExpansion_coeff_prime_le {M : ℕ} [NeZero M] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Eigenform M (k : ℤ))
    (hnorm : (qExpansion 1 f.toCuspForm).coeff 1 = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M) :
    ‖(qExpansion 1 f.toCuspForm).coeff ℓ‖ ≤ 2 * (ℓ : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  obtain ⟨α, β, hsum, -, hα, hβ⟩ := f.hasPureSatakeParameters_of_not_dvd hk hnorm hℓ hℓM
  rw [← hsum]
  exact (norm_add_le α β).trans (by rw [hα, hβ]; ring_nf; rfl)

/-- Every normalized cuspidal Hecke eigenform of integer weight `k ≥ 2` unconditionally satisfies
`ModularForm.HasDeligneGoodPrimeBound`. -/
@[megatheorem_corollary]
theorem hasDeligneGoodPrimeBound {M : ℕ} [NeZero M] {k : ℕ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Eigenform M (k : ℤ))
    (hnorm : (qExpansion 1 f.toCuspForm).coeff 1 = 1) :
    ModularForm.HasDeligneGoodPrimeBound M
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) (k : ℤ) := by
  rw [ModularForm.hasDeligneGoodPrimeBound_iff_not_dvd]
  intro ℓ hℓ hℓM
  simpa only [Int.cast_natCast] using f.norm_qExpansion_coeff_prime_le hk hnorm hℓ hℓM

end Eigenform

end HeckeRing.GL2

namespace TauCeti

/-- **Strict Ramanujan conjecture for the modular discriminant at all primes**: for every prime
`ℓ`, `‖a_ℓ(Δ)‖ < 2 * ℓ ^ (11 / 2)`. -/
@[megatheorem_corollary]
theorem norm_qExpansion_discriminantNewform_coeff_prime_lt {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ‖(qExpansion 1 TauCeti.discriminantNewform.toCuspForm).coeff ℓ‖ <
      2 * (ℓ : ℝ) ^ (((12 : ℝ) - 1) / 2) :=
  TauCeti.discriminantNewform.norm_qExpansion_coeff_prime_lt_of_levelOne_rat (k := 12)
    (by omega) hℓ (q := (ModularForm.ramanujanTau ℓ : ℚ)) (by simp)

end TauCeti

namespace ModularForm

/-- **Ramanujan's strict prime inequality `|τ(ℓ)| < 2 ℓ^{11/2}`**: proved unconditionally for
every prime `ℓ` by combining Deligne's weight-`12` Satake purity theorem with integrality of
`ramanujanTau`. -/
@[megatheorem_corollary]
theorem abs_ramanujanTau_prime_lt {ℓ : ℕ} (hℓ : ℓ.Prime) :
    |(ModularForm.ramanujanTau ℓ : ℝ)| < 2 * (ℓ : ℝ) ^ ((11 : ℝ) / 2) := by
  have h := TauCeti.norm_qExpansion_discriminantNewform_coeff_prime_lt hℓ
  rw [TauCeti.qExpansion_discriminantNewform_coeff, Complex.norm_intCast] at h
  norm_num at h ⊢
  exact h

/-- **Ramanujan–Deligne divisor bound `|τ(n)| ≤ d(n) n^{11/2}`**: proved unconditionally for every
integer `n ≥ 1`. -/
@[megatheorem_corollary]
theorem abs_ramanujanTau_le {n : ℕ} (hn : 1 ≤ n) :
    |(ModularForm.ramanujanTau n : ℝ)| ≤
      (n.divisors.card : ℝ) * (n : ℝ) ^ ((11 : ℝ) / 2) := by
  have h := TauCeti.discriminantNewform.norm_qExpansion_coeff_le (k := 12) (by omega) hn
  rw [TauCeti.qExpansion_discriminantNewform_coeff, Complex.norm_intCast] at h
  norm_num at h ⊢
  exact h

end ModularForm

end
