module

public import PaperLib.NumberTheory.Diophantine.ThueMahlerSiegel
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Effective Solution-Height Bound for the Cubic Thue Equation `x ^ 3 - 2 * y ^ 3 = 1`

This module instantiates the unconditional rank-one Siegel–Laurent reduction from
`PaperLib.NumberTheory.Diophantine.ThueMahlerSiegel` on the classical binary cubic Thue equation
`x ^ 3 - 2 * y ^ 3 = 1`, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.NumberField.BakerThueMahler.cube2Field`: the concrete splitting field
  `ℚ(2^{1/3}, ω₃)` of `X ^ 3 - 2` inside `ℂ` (`cube2Field_def`).
* `PaperLib.NumberField.BakerThueMahler.cube2Root`,
  `PaperLib.NumberField.BakerThueMahler.cube2Omega`,
  `PaperLib.NumberField.BakerThueMahler.cube2Eta`,
  `PaperLib.NumberField.BakerThueMahler.cube2Eps`,
  `PaperLib.NumberField.BakerThueMahler.cube2Gamma`: the generators (`cube2Root_cube`,
  `cube2Omega_poly`, `cube2Omega_cube`), fundamental units (`cube2Eta_def`, `cube2Eps_def`,
  `cube2Eps_mul_cube2Eta`), and Siegel ratio base (`cube2Gamma_def`) inside `cube2Field`.
* `PaperLib.NumberField.BakerThueMahler.cube2ThueEffectiveBound`: explicit closed-form effective
  height bound on integer solutions of `x ^ 3 - 2 * y ^ 3 = 1`.

## Main results

* `PaperLib.NumberField.BakerThueMahler.cube2_order_unit_eq_pow_eta`: fundamental unit
  classification of norm-1 elements in `ℤ[2^{1/3}]`.
* `PaperLib.NumberField.BakerThueMahler.finrank_cube2Field_le_six`: degree bound
  `[cube2Field : ℚ] ≤ 6`.
* `PaperLib.NumberField.BakerThueMahler.cube2_gamma_not_root_of_unity`: proof that `cube2Gamma`
  is not a root of unity.
* `PaperLib.NumberField.BakerThueMahler.cube2_thue_siegel_identity`: Siegel unit-equation
  instantiation for `x ^ 3 - 2 * y ^ 3 = 1`.
* `PaperLib.NumberField.BakerThueMahler.effective_height_bound_cube2_thue`: unconditional
  effective height bound `max |(x : ℝ)| |(y : ℝ)| ≤ cube2ThueEffectiveBound`.

## References

* A. Baker, *Contributions to the theory of diophantine equations I. On the representation of
  integers by binary forms*, Philos. Trans. Roy. Soc. London Ser. A **263** (1968), 173–191,
  doi:10.1098/rsta.1968.0010.
* M. A. Bennett, *On the representation of unity by binary cubic forms*, Trans. Amer. Math. Soc.
  **353** (2001), 1507–1534, doi:10.1090/s0002-9947-00-02658-1.
* M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arith.
  **133** (2008), 325–348, doi:10.4064/aa133-4-3.
* T. N. Shorey and R. Tijdeman, *Exponential Diophantine Equations*, Cambridge Tracts in
  Mathematics **87**, Cambridge University Press, 1986, doi:10.1017/cbo9780511566042.
* N. P. Smart, *The Algorithmic Resolution of Diophantine Equations*, London Mathematical Society
  Student Texts **41**, Cambridge University Press, 1998, doi:10.1017/cbo9781107359994.
-/

public section

namespace PaperLib.NumberField.BakerThueMahler

section CubeTwoThue

/-- The concrete splitting field `ℚ(2^{1/3}, ω₃)` of `X ^ 3 - 2` inside `ℂ`. -/
noncomputable def cube2Field : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    ({((Real.rpow 2 (1 / 3 : ℝ) : ℝ) : ℂ),
      ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)} : Set ℂ)

/-- Definitional equation for `cube2Field`. -/
theorem cube2Field_def :
    cube2Field = IntermediateField.adjoin ℚ
      ({((Real.rpow 2 (1 / 3 : ℝ) : ℝ) : ℂ),
        ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)} : Set ℂ) := by
  rfl

private noncomputable def θ₂R : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)

private noncomputable def ω₃C : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

private noncomputable def η₂R : ℝ := 1 + θ₂R + θ₂R ^ 2

private lemma θ₂R_pos : 0 < θ₂R := Real.rpow_pos_of_pos (by norm_num) _

private lemma θ₂R_cube : θ₂R ^ 3 = 2 := by
  simp only [θ₂R]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma θ₂R_gt : (5 / 4 : ℝ) < θ₂R :=
  lt_of_pow_lt_pow_left₀ 3 θ₂R_pos.le (by rw [θ₂R_cube]; norm_num)

private lemma θ₂R_lt : θ₂R < 126 / 100 :=
  lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [θ₂R_cube]; norm_num)

private lemma ω₃C_poly : ω₃C ^ 2 + ω₃C + 1 = 0 := by
  simp only [ω₃C]
  have hsqrt : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * hsqrt + (3 / 4 : ℂ) * Complex.I_sq

private lemma ω₃C_cube : ω₃C ^ 3 = 1 := by linear_combination (ω₃C - 1) * ω₃C_poly

private lemma ω₃C_re : ω₃C.re = -1 / 2 := by
  simp only [ω₃C, Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.one_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma ω₃C_im : ω₃C.im = Real.sqrt 3 / 2 := by
  simp only [ω₃C, Complex.div_ofNat_im, Complex.add_im, Complex.neg_im, Complex.one_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma ω₃C_sq_re : (ω₃C ^ 2).re = -1 / 2 := by
  rw [show ω₃C ^ 2 = -1 - ω₃C by linear_combination ω₃C_poly, Complex.sub_re, Complex.neg_re,
    Complex.one_re, ω₃C_re]; ring

private lemma ω₃C_sq_im : (ω₃C ^ 2).im = -Real.sqrt 3 / 2 := by
  rw [show ω₃C ^ 2 = -1 - ω₃C by linear_combination ω₃C_poly, Complex.sub_im, Complex.neg_im,
    Complex.one_im, ω₃C_im]; ring

private lemma ω₃C_norm : ‖ω₃C‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [Complex.sq_norm, Complex.normSq_apply, ω₃C_re, ω₃C_im]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])

private lemma isIntegral_θ₂C : IsIntegral ℚ (θ₂R : ℂ) := by
  refine ⟨Polynomial.X ^ 3 - Polynomial.C 2, Polynomial.monic_X_pow_sub_C 2 (by norm_num), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, map_ofNat]
  rw [← Complex.ofReal_pow, θ₂R_cube]; norm_num

private lemma isIntegral_ω₃C : IsIntegral ℚ ω₃C := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.X + 1, ?_, ?_⟩
  · have h1 : (Polynomial.X ^ 2 : Polynomial ℚ).Monic := Polynomial.monic_X_pow 2
    have h2 : (Polynomial.X + 1 : Polynomial ℚ).degree <
        (Polynomial.X ^ 2 : Polynomial ℚ).degree := by compute_degree!
    simpa only [add_assoc] using h1.add_of_left h2
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one]
    exact ω₃C_poly

/-- `cube2Field` is a finite-dimensional extension of `ℚ`. -/
instance instFiniteDimensionalCube2Field : FiniteDimensional ℚ cube2Field :=
  IntermediateField.finiteDimensional_adjoin fun _ hx ↦ by
    rcases hx with rfl | rfl
    · exact isIntegral_θ₂C
    · exact isIntegral_ω₃C

/-- `cube2Field` is a number field. -/
instance instNumberFieldCube2Field : NumberField cube2Field := ⟨⟩

/-- The real cube root `2^{1/3}` as an element of `cube2Field`. -/
noncomputable def cube2Root : cube2Field :=
  ⟨(θ₂R : ℂ), IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩

/-- The primitive cube root of unity `ω₃ = (-1 + i √3) / 2` as an element of `cube2Field`. -/
noncomputable def cube2Omega : cube2Field :=
  ⟨ω₃C, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)⟩

/-- Fundamental unit `η₂ = 1 + 2^{1/3} + 2^{2/3}` of `ℤ[2^{1/3}]` inside `cube2Field`. -/
noncomputable def cube2Eta : cube2Field := 1 + cube2Root + cube2Root ^ 2

/-- Inverse fundamental unit `ε₂ = 2^{1/3} - 1` of `ℤ[2^{1/3}]` inside `cube2Field`. -/
noncomputable def cube2Eps : cube2Field := cube2Root - 1

/-- The Siegel ratio base `γ₂ = (ω₃ θ₂ - 1) / (ω₃² θ₂ - 1)` in `cube2Field`. -/
noncomputable def cube2Gamma : cube2Field :=
  (cube2Omega * cube2Root - 1) / (cube2Omega ^ 2 * cube2Root - 1)

/-- Coercion of `cube2Root` to `ℂ`. -/
@[simp] theorem cube2Root_coe : (cube2Root : ℂ) = (Real.rpow 2 (1 / 3 : ℝ) : ℂ) := by rfl

/-- Coercion of `cube2Omega` to `ℂ`. -/
@[simp] theorem cube2Omega_coe :
    (cube2Omega : ℂ) = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by rfl

/-- Definitional unfolding of `cube2Eta`. -/
theorem cube2Eta_def : cube2Eta = 1 + cube2Root + cube2Root ^ 2 := by rfl

/-- Definitional unfolding of `cube2Eps`. -/
theorem cube2Eps_def : cube2Eps = cube2Root - 1 := by rfl

/-- Definitional unfolding of `cube2Gamma`. -/
theorem cube2Gamma_def :
    cube2Gamma = (cube2Omega * cube2Root - 1) / (cube2Omega ^ 2 * cube2Root - 1) := by rfl

/-- `cube2Root ^ 3 = 2` in `cube2Field`. -/
theorem cube2Root_cube : cube2Root ^ 3 = 2 := Subtype.ext (by
  change (θ₂R : ℂ) ^ 3 = 2; rw [← Complex.ofReal_pow, θ₂R_cube]; norm_num)

/-- Minimal polynomial relation `cube2Omega ^ 2 + cube2Omega + 1 = 0`. -/
theorem cube2Omega_poly : cube2Omega ^ 2 + cube2Omega + 1 = 0 := Subtype.ext ω₃C_poly

/-- `cube2Omega ^ 3 = 1` in `cube2Field`. -/
theorem cube2Omega_cube : cube2Omega ^ 3 = 1 := Subtype.ext ω₃C_cube

/-- Unit inverse identity `cube2Eps * cube2Eta = 1` in `cube2Field`. -/
theorem cube2Eps_mul_cube2Eta : cube2Eps * cube2Eta = 1 := by
  rw [cube2Eps_def, cube2Eta_def]; linear_combination cube2Root_cube

private lemma η₂R_gt_one : 1 < η₂R := by simp only [η₂R]; nlinarith [θ₂R_pos]

private lemma η₂R_lt : η₂R < 385 / 100 := by simp only [η₂R]; nlinarith [θ₂R_pos, θ₂R_lt]

private lemma val_cube2Root : cube2Field.val cube2Root = (θ₂R : ℂ) := rfl

private lemma val_cube2Omega : cube2Field.val cube2Omega = ω₃C := rfl

private lemma val_cube2Eta : cube2Field.val cube2Eta = (η₂R : ℂ) := by
  rw [cube2Eta_def, map_add, map_add, map_one, map_pow, val_cube2Root]
  simp only [η₂R]; push_cast; ring

private lemma cube2_norm_identity (a b c : ℝ) :
    (a + b * θ₂R + c * θ₂R ^ 2) *
      ‖(a : ℂ) + (b : ℂ) * (ω₃C * (θ₂R : ℂ)) + (c : ℂ) * (ω₃C * (θ₂R : ℂ)) ^ 2‖ ^ 2 =
    a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c := by
  have hmul : (ω₃C * (θ₂R : ℂ)) ^ 2 = ω₃C ^ 2 * ((θ₂R ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.ofReal_pow]
  have hz_re : ((a : ℂ) + (b : ℂ) * (ω₃C * (θ₂R : ℂ)) + (c : ℂ) * (ω₃C * (θ₂R : ℂ)) ^ 2).re =
      a - (b * θ₂R + c * θ₂R ^ 2) / 2 := by
    rw [hmul]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      ω₃C_re, ω₃C_sq_re]; ring
  have hz_im : ((a : ℂ) + (b : ℂ) * (ω₃C * (θ₂R : ℂ)) + (c : ℂ) * (ω₃C * (θ₂R : ℂ)) ^ 2).im =
      (b * θ₂R - c * θ₂R ^ 2) * (Real.sqrt 3 / 2) := by
    rw [hmul]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      ω₃C_im, ω₃C_sq_im]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hz_re, hz_im]
  linear_combination
    (1 / 4) * (a + b * θ₂R + c * θ₂R ^ 2) * (b * θ₂R - c * θ₂R ^ 2) ^ 2 *
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num) +
    (b ^ 3 + c ^ 3 * θ₂R ^ 3 - 3 * a * b * c + 2 * c ^ 3) * θ₂R_cube

private lemma cube2_recovery_re (a b c : ℝ) :
    let uR : ℝ := a + b * θ₂R + c * θ₂R ^ 2
    let uC : ℂ := (a : ℂ) + (b : ℂ) * (ω₃C * (θ₂R : ℂ)) + (c : ℂ) * (ω₃C * (θ₂R : ℂ)) ^ 2
    3 * a = uR + 2 * uC.re ∧ 3 * b * θ₂R = uR + 2 * (ω₃C ^ 2 * uC).re ∧
    3 * c * θ₂R ^ 2 = uR + 2 * (ω₃C * uC).re := by
  intro uR uC
  have hw2 : (ω₃C * (θ₂R : ℂ)) ^ 2 = ω₃C ^ 2 * ((θ₂R ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.ofReal_pow]
  have h1 : ω₃C ^ 2 * uC =
      ((b * θ₂R : ℝ) : ℂ) + ((c * θ₂R ^ 2 : ℝ) : ℂ) * ω₃C + (a : ℂ) * ω₃C ^ 2 := by
    simp only [uC, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination ((b : ℂ) * (θ₂R : ℂ) + (c : ℂ) * ω₃C * (θ₂R : ℂ) ^ 2) * ω₃C_cube
  have h2 : ω₃C * uC =
      ((c * θ₂R ^ 2 : ℝ) : ℂ) + (a : ℂ) * ω₃C + ((b * θ₂R : ℝ) : ℂ) * ω₃C ^ 2 := by
    simp only [uC, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (c : ℂ) * (θ₂R : ℂ) ^ 2 * ω₃C_cube
  refine ⟨?_, ?_, ?_⟩
  · simp only [uR, uC, hw2, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      ω₃C_re, ω₃C_sq_re]; ring
  · rw [h1]; simp only [uR, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      ω₃C_re, ω₃C_sq_re]; ring
  · rw [h2]; simp only [uR, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      ω₃C_re, ω₃C_sq_re]; ring

private lemma cube2_mul_eta_zpow (a b c : ℤ)
    (hN : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1) (k : ℤ) :
    ∃ a' b' c' : ℤ, a' ^ 3 + 2 * b' ^ 3 + 4 * c' ^ 3 - 6 * a' * b' * c' = 1 ∧
      ((a : cube2Field) + (b : cube2Field) * cube2Root + (c : cube2Field) * cube2Root ^ 2) *
          cube2Eta ^ k =
        (a' : cube2Field) + (b' : cube2Field) * cube2Root + (c' : cube2Field) * cube2Root ^ 2 := by
  have hstep : ∀ (s : Bool) (a₁ b₁ c₁ : ℤ),
      a₁ ^ 3 + 2 * b₁ ^ 3 + 4 * c₁ ^ 3 - 6 * a₁ * b₁ * c₁ = 1 →
      ∃ a₂ b₂ c₂ : ℤ, a₂ ^ 3 + 2 * b₂ ^ 3 + 4 * c₂ ^ 3 - 6 * a₂ * b₂ * c₂ = 1 ∧
        ((a₁ : cube2Field) + (b₁ : cube2Field) * cube2Root + (c₁ : cube2Field) * cube2Root ^ 2) *
          (if s then cube2Eta else cube2Eta⁻¹) =
          (a₂ : cube2Field) + (b₂ : cube2Field) * cube2Root +
            (c₂ : cube2Field) * cube2Root ^ 2 := by
    intro s a₁ b₁ c₁ h1; cases s
    · refine ⟨-a₁ + 2 * c₁, a₁ - b₁, b₁ - c₁, by linear_combination h1, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte,
        inv_eq_of_mul_eq_one_left cube2Eps_mul_cube2Eta, cube2Eps_def]
      push_cast; linear_combination (c₁ : cube2Field) * cube2Root_cube
    · refine ⟨a₁ + 2 * b₁ + 2 * c₁, a₁ + b₁ + 2 * c₁, a₁ + b₁ + c₁, by linear_combination h1, ?_⟩
      simp only [↓reduceIte, cube2Eta_def]; push_cast
      linear_combination
        ((b₁ : cube2Field) + (c₁ : cube2Field) + (c₁ : cube2Field) * cube2Root) * cube2Root_cube
  have hnat : ∀ (s : Bool) (n : ℕ), ∃ a' b' c' : ℤ,
      a' ^ 3 + 2 * b' ^ 3 + 4 * c' ^ 3 - 6 * a' * b' * c' = 1 ∧
      ((a : cube2Field) + (b : cube2Field) * cube2Root + (c : cube2Field) * cube2Root ^ 2) *
        (if s then cube2Eta else cube2Eta⁻¹) ^ n =
        (a' : cube2Field) + (b' : cube2Field) * cube2Root + (c' : cube2Field) * cube2Root ^ 2 := by
    intro s n; induction n with
    | zero => exact ⟨a, b, c, hN, by simp only [pow_zero, mul_one]⟩
    | succ n ih =>
        obtain ⟨a₁, b₁, c₁, h1, heq1⟩ := ih
        obtain ⟨a₂, b₂, c₂, h2, heq2⟩ := hstep s a₁ b₁ c₁ h1
        exact ⟨a₂, b₂, c₂, h2, by
          rw [pow_succ (if s then cube2Eta else cube2Eta⁻¹) n, ← mul_assoc, heq1, heq2]⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa only [zpow_natCast, ↓reduceIte] using hnat true n
  · simpa only [zpow_neg, zpow_natCast, ← inv_pow, Bool.false_eq_true, ↓reduceIte] using
      hnat false n

/-- Fundamental unit classification of norm-1 elements in `ℤ[2^{1/3}]`: every triple `(a, b, c)`
with `a³ + 2 b³ + 4 c³ - 6 a b c = 1` satisfies `a + b θ₂ + c θ₂² = η₂ ^ k` for some `k : ℤ`. -/
theorem cube2_order_unit_eq_pow_eta (a b c : ℤ)
    (hN : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1) :
    ∃ k : ℤ,
      (a : cube2Field) + (b : cube2Field) * cube2Root + (c : cube2Field) * cube2Root ^ 2 =
        cube2Eta ^ k := by
  have hN_real : (a : ℝ) ^ 3 + 2 * (b : ℝ) ^ 3 + 4 * (c : ℝ) ^ 3 -
      6 * (a : ℝ) * (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hN
  set uR : ℝ := (a : ℝ) + (b : ℝ) * θ₂R + (c : ℝ) * θ₂R ^ 2
  have huR_pos : 0 < uR := by
    have hmul := cube2_norm_identity (a : ℝ) (b : ℝ) (c : ℝ); rw [hN_real] at hmul
    nlinarith [sq_nonneg ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * (ω₃C * (θ₂R : ℂ)) +
      ((c : ℝ) : ℂ) * (ω₃C * (θ₂R : ℂ)) ^ 2‖]
  have hη_pos : 0 < η₂R := by linarith [η₂R_gt_one]
  have hlogη_pos : 0 < Real.log η₂R := Real.log_pos η₂R_gt_one
  set m : ℤ := ⌊Real.log uR / Real.log η₂R⌋
  have hm_le : (m : ℝ) * Real.log η₂R ≤ Real.log uR := (le_div_iff₀ hlogη_pos).mp (Int.floor_le _)
  have hlt_m : Real.log uR < ((m : ℝ) + 1) * Real.log η₂R :=
    (div_lt_iff₀ hlogη_pos).mp (Int.lt_floor_add_one _)
  obtain ⟨a', b', c', hN', heq'⟩ := cube2_mul_eta_zpow a b c hN (-m)
  set u'R : ℝ := (a' : ℝ) + (b' : ℝ) * θ₂R + (c' : ℝ) * θ₂R ^ 2
  set u'C : ℂ := ((a' : ℝ) : ℂ) + ((b' : ℝ) : ℂ) * (ω₃C * (θ₂R : ℂ)) +
    ((c' : ℝ) : ℂ) * (ω₃C * (θ₂R : ℂ)) ^ 2
  have hu'R_eq : u'R = Real.exp (Real.log uR + Real.log η₂R * (-m : ℤ)) := by
    have hcoe := congrArg cube2Field.val heq'
    simp only [map_mul, map_add, map_pow, map_zpow₀, map_intCast, val_cube2Root,
      val_cube2Eta] at hcoe
    have h1 : u'R = uR * η₂R ^ (-m) :=
      (Complex.ofReal_inj.mp (by simp only [uR, u'R]; push_cast; exact hcoe)).symm
    calc u'R = uR * η₂R ^ (-m) := h1
      _ = Real.exp (Real.log uR) * Real.exp (Real.log η₂R * (-m : ℤ)) := by
          rw [Real.exp_log huR_pos, ← Real.rpow_intCast, Real.rpow_def_of_pos hη_pos]
      _ = Real.exp (Real.log uR + Real.log η₂R * (-m : ℤ)) := (Real.exp_add _ _).symm
  have hu'R_ge : 1 ≤ u'R := by rw [hu'R_eq]; exact Real.one_le_exp (by push_cast; linarith)
  have hu'R_lt : u'R < η₂R := by
    calc u'R = Real.exp (Real.log uR + Real.log η₂R * (-m : ℤ)) := hu'R_eq
      _ < Real.exp (Real.log η₂R) := Real.exp_lt_exp.mpr (by push_cast; linarith)
      _ = η₂R := Real.exp_log hη_pos
  have hnorm_u'C : ‖u'C‖ ≤ 1 := by
    have hN'_real : (a' : ℝ) ^ 3 + 2 * (b' : ℝ) ^ 3 + 4 * (c' : ℝ) ^ 3 -
        6 * (a' : ℝ) * (b' : ℝ) * (c' : ℝ) = 1 := by exact_mod_cast hN'
    have hprod := cube2_norm_identity (a' : ℝ) (b' : ℝ) (c' : ℝ); rw [hN'_real] at hprod
    nlinarith [sq_nonneg ‖u'C‖, norm_nonneg u'C]
  obtain ⟨ha_rec, hb_rec, hc_rec⟩ := cube2_recovery_re (a' : ℝ) (b' : ℝ) (c' : ℝ)
  have hre1 : |u'C.re| ≤ 1 := le_trans (Complex.abs_re_le_norm u'C) hnorm_u'C
  have hre2 : |(ω₃C ^ 2 * u'C).re| ≤ 1 := le_trans (Complex.abs_re_le_norm _) (by
    rw [norm_mul, norm_pow, ω₃C_norm, one_pow, one_mul]; exact hnorm_u'C)
  have hre3 : |(ω₃C * u'C).re| ≤ 1 := le_trans (Complex.abs_re_le_norm _) (by
    rw [norm_mul, ω₃C_norm, one_mul]; exact hnorm_u'C)
  have ha_bounds : 0 ≤ a' ∧ a' ≤ 1 := by
    have ha_lo : (-1 : ℤ) ≤ 3 * a' := by
      exact_mod_cast (by linarith [(abs_le.mp hre1).1] : (-1 : ℝ) ≤ 3 * (a' : ℝ))
    have ha_hi : a' < 2 := by
      exact_mod_cast (by linarith [(abs_le.mp hre1).2, η₂R_lt] : (a' : ℝ) < 2)
    omega
  have hb_bounds : -1 ≤ b' ∧ b' ≤ 1 := by
    have h1 : |3 * (b' : ℝ) * θ₂R| < 585 / 100 := by
      rw [hb_rec, abs_lt]; constructor <;> linarith [(abs_le.mp hre2).1, (abs_le.mp hre2).2, η₂R_lt]
    rw [abs_mul, abs_of_pos θ₂R_pos] at h1
    have h2 : |3 * (b' : ℝ)| < 6 := by nlinarith [θ₂R_gt, abs_nonneg (3 * (b' : ℝ))]
    rw [abs_lt] at h2
    have hlo : (-2 : ℤ) < b' := by exact_mod_cast (by linarith : (-2 : ℝ) < (b' : ℝ))
    have hhi : b' < 2 := by exact_mod_cast (by linarith : (b' : ℝ) < 2)
    omega
  have hc_bounds : -1 ≤ c' ∧ c' ≤ 1 := by
    have h1 : |3 * (c' : ℝ) * θ₂R ^ 2| < 585 / 100 := by
      rw [hc_rec, abs_lt]; constructor <;> linarith [(abs_le.mp hre3).1, (abs_le.mp hre3).2, η₂R_lt]
    rw [abs_mul, abs_of_pos (sq_pos_of_pos θ₂R_pos)] at h1
    have h2 : |3 * (c' : ℝ)| < 6 := by
      have hsq : (25 / 16 : ℝ) < θ₂R ^ 2 := by nlinarith [θ₂R_gt]
      nlinarith [abs_nonneg (3 * (c' : ℝ))]
    rw [abs_lt] at h2
    have hlo : (-2 : ℤ) < c' := by exact_mod_cast (by linarith : (-2 : ℝ) < (c' : ℝ))
    have hhi : c' < 2 := by exact_mod_cast (by linarith : (c' : ℝ) < 2)
    omega
  have hcases : (a' = 1 ∧ b' = 0 ∧ c' = 0) ∨ (a' = 1 ∧ b' = 1 ∧ c' = 1) := by
    rcases ha_bounds with ⟨_, _⟩; rcases hb_bounds with ⟨_, _⟩; rcases hc_bounds with ⟨_, _⟩
    interval_cases a' <;> interval_cases b' <;> interval_cases c' <;> omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨m, ?_⟩
    simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero] at heq'
    have hη_ne : cube2Eta ≠ 0 := by
      intro h0
      have h1 := cube2Eps_mul_cube2Eta; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    calc (a : cube2Field) + (b : cube2Field) * cube2Root + (c : cube2Field) * cube2Root ^ 2
        = ((a : cube2Field) + (b : cube2Field) * cube2Root + (c : cube2Field) * cube2Root ^ 2) *
            cube2Eta ^ (-m) * cube2Eta ^ m := by
          rw [mul_assoc, ← zpow_add₀ hη_ne, neg_add_cancel, zpow_zero, mul_one]
      _ = cube2Eta ^ m := by rw [heq', one_mul]
  · exact absurd (show u'R = η₂R by simp only [u'R, η₂R]; push_cast; ring) (ne_of_lt hu'R_lt)

private noncomputable def K_ω₃ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ω₃C} : Set ℂ)

private noncomputable def L_tower : IntermediateField K_ω₃ ℂ :=
  IntermediateField.adjoin K_ω₃ ({(θ₂R : ℂ)} : Set ℂ)

private lemma cube2Field_le_L_tower : cube2Field ≤ L_tower.restrictScalars ℚ :=
  IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ by
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin K_ω₃ _ rfl
    · exact L_tower.algebraMap_mem ⟨ω₃C, IntermediateField.subset_adjoin ℚ _ rfl⟩

private lemma isIntegral_θ₂C_K_ω₃ : IsIntegral K_ω₃ (θ₂R : ℂ) := by
  refine ⟨Polynomial.X ^ 3 - Polynomial.C (2 : K_ω₃),
    Polynomial.monic_X_pow_sub_C (2 : K_ω₃) (by norm_num : (3 : ℕ) ≠ 0), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, map_ofNat]
  rw [← Complex.ofReal_pow, θ₂R_cube]; norm_num

private lemma mem_K_ω₃_exists_rat (z : K_ω₃) : ∃ p q : ℚ, (z : ℂ) = (p : ℂ) + (q : ℂ) * ω₃C := by
  let S : IntermediateField ℚ ℂ :=
    { carrier := {w : ℂ | ∃ p q : ℚ, w = (p : ℂ) + (q : ℂ) * ω₃C}
      zero_mem' := ⟨0, 0, by simp only [Rat.cast_zero, zero_mul, add_zero]⟩
      one_mem' := ⟨1, 0, by simp only [Rat.cast_one, Rat.cast_zero, zero_mul, add_zero]⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
        exact ⟨p₁ + p₂, q₁ + q₂, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
        exact ⟨p₁ * p₂ - q₁ * q₂, p₁ * q₂ + q₁ * p₂ - q₁ * q₂,
          by push_cast; linear_combination (q₁ : ℂ) * (q₂ : ℂ) * ω₃C_poly⟩
      inv_mem' := by
        rintro _ ⟨p, q, rfl⟩
        by_cases h0 : p = 0 ∧ q = 0
        · rcases h0 with ⟨rfl, rfl⟩
          exact ⟨0, 0, by simp only [Rat.cast_zero, zero_mul, add_zero, inv_zero]⟩
        · set d : ℚ := p ^ 2 - p * q + q ^ 2
          have hd_ne : d ≠ 0 := fun hd0 ↦ by
            have h4 : (2 * p - q) ^ 2 + 3 * q ^ 2 = 0 := by linear_combination 4 * hd0
            have hq0 : q = 0 := by nlinarith [sq_nonneg (2 * p - q), sq_nonneg q]
            exact h0 ⟨by rw [hq0] at h4; nlinarith [sq_nonneg (2 * p)], hq0⟩
          refine ⟨(p - q) / d, -q / d, inv_eq_of_mul_eq_one_right ?_⟩
          have hdC : (d : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hd_ne
          push_cast; field_simp [hdC]; simp only [d]; push_cast
          linear_combination -((q : ℂ) ^ 2) * ω₃C_poly
      algebraMap_mem' := fun r ↦ ⟨r, 0, by simp only [Rat.cast_zero, zero_mul, add_zero]; rfl⟩ }
  have hle : K_ω₃ ≤ S := IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ by
    rcases hx with rfl; exact ⟨0, 1, by simp only [Rat.cast_zero, Rat.cast_one, one_mul, zero_add]⟩
  exact hle z.2

private lemma irreducible_X_cube_sub_two_K_ω₃ :
    Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : K_ω₃)) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by have hdeg : (Polynomial.X ^ 3 - Polynomial.C (2 : K_ω₃)).natDegree = 3 := by compute_degree!
        rw [hdeg]; decide) ?_
  intro r hr
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  obtain ⟨p, q, hpq⟩ := mem_K_ω₃_exists_rat r
  have hrC : (r : ℂ) ^ 3 = 2 := by
    have := congrArg K_ω₃.val hr
    simpa only [map_pow, map_ofNat, IntermediateField.coe_val] using this
  set s : ℚ := p ^ 2 - p * q + q ^ 2
  have hs_eq : (s : ℝ) = ‖(r : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hpq]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ratCast_re, Complex.ratCast_im, ω₃C_re, ω₃C_im, s]
    push_cast; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hs_cube : s ^ 3 = 4 := Rat.cast_injective (α := ℝ) (by
    rw [Rat.cast_pow, hs_eq, ← pow_mul, mul_comm 2 3, pow_mul, ← norm_pow, hrC]; norm_num)
  have hnum_den : s.num.natAbs ^ 3 = 4 * s.den ^ 3 := by
    have hs_eq' : (s.num : ℚ) = s * (s.den : ℚ) := by
      symm
      calc s * (s.den : ℚ) = ((s.num : ℚ) / (s.den : ℚ)) * (s.den : ℚ) := by rw [Rat.num_div_den]
        _ = (s.num : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr s.den_nz)
    have hZ : (s.num : ℤ) ^ 3 = 4 * (s.den : ℤ) ^ 3 := Int.cast_injective (α := ℚ) (by
      push_cast; rw [hs_eq', mul_pow, hs_cube])
    have hAbs := congrArg Int.natAbs hZ
    simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast,
      show Int.natAbs 4 = 4 from rfl] using hAbs
  have hfac := congrArg (fun n : ℕ ↦ n.factorization 2) hnum_den
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (by norm_num) (pow_ne_zero 3 s.den_nz), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same] at hfac
  omega

private lemma exists_cube2_galois_hom (ζ : ℂ) (hζ : ζ ^ 3 = 1) :
    ∃ τ : cube2Field →+* ℂ,
      τ cube2Root = ζ * (cube2Root : ℂ) ∧ τ cube2Omega = (cube2Omega : ℂ) := by
  let inc : cube2Field →+* L_tower :=
    { toFun := fun x ↦ ⟨x.1, cube2Field_le_L_tower x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let pb := IntermediateField.adjoin.powerBasis isIntegral_θ₂C_K_ω₃
  have hgen_eval : Polynomial.aeval pb.gen (Polynomial.X ^ 3 - Polynomial.C (2 : K_ω₃)) = 0 := by
    rw [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_ofNat]
    apply Subtype.ext
    change (θ₂R : ℂ) ^ 3 - (2 : ℂ) = 0
    rw [← Complex.ofReal_pow, θ₂R_cube]; norm_num
  have hmin : minpoly K_ω₃ pb.gen = Polynomial.X ^ 3 - Polynomial.C (2 : K_ω₃) := by
    refine (minpoly.unique K_ω₃ pb.gen
      (Polynomial.monic_X_pow_sub_C (2 : K_ω₃) (by norm_num : (3 : ℕ) ≠ 0)) hgen_eval ?_).symm
    intro q hq hq0
    have hpb_int : IsIntegral K_ω₃ pb.gen :=
      ⟨Polynomial.X ^ 3 - Polynomial.C (2 : K_ω₃),
        Polynomial.monic_X_pow_sub_C (2 : K_ω₃) (by norm_num : (3 : ℕ) ≠ 0), hgen_eval⟩
    rcases irreducible_X_cube_sub_two_K_ω₃.dvd_iff.mp (minpoly.dvd K_ω₃ pb.gen hgen_eval)
      with hu | hassoc
    · exact absurd hu (minpoly.irreducible hpb_int).not_isUnit
    · exact Polynomial.degree_le_of_dvd (hassoc.dvd.trans (minpoly.dvd K_ω₃ pb.gen hq0)) hq.ne_zero
  have hroot : Polynomial.aeval (ζ * (θ₂R : ℂ)) (minpoly K_ω₃ pb.gen) = 0 := by
    rw [hmin]; simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, map_ofNat, mul_pow, hζ,
      one_mul]
    rw [← Complex.ofReal_pow, θ₂R_cube]; norm_num
  let φ : L_tower →ₐ[K_ω₃] ℂ := pb.lift (ζ * (θ₂R : ℂ)) hroot
  exact ⟨φ.toRingHom.comp inc, pb.lift_gen _ hroot,
    φ.commutes ⟨ω₃C, IntermediateField.subset_adjoin ℚ _ rfl⟩⟩

/-- The degree of the splitting field `cube2Field = ℚ(2^{1/3}, ω₃)` over `ℚ` is at most `6`. -/
theorem finrank_cube2Field_le_six : Module.finrank ℚ cube2Field ≤ 6 := by
  have hK_fin : FiniteDimensional ℚ K_ω₃ :=
    IntermediateField.adjoin.finiteDimensional isIntegral_ω₃C
  have hL_fin : FiniteDimensional K_ω₃ L_tower :=
    IntermediateField.adjoin.finiteDimensional isIntegral_θ₂C_K_ω₃
  have hLQ_fin : FiniteDimensional ℚ L_tower := Module.Finite.trans K_ω₃ L_tower
  have hdim_K : Module.finrank ℚ K_ω₃ ≤ 2 := by
    rw [K_ω₃, IntermediateField.adjoin.finrank isIntegral_ω₃C]
    have hpoly : Polynomial.aeval ω₃C (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) = 0 := by
      simp only [Polynomial.aeval_add, Polynomial.aeval_X_pow, Polynomial.aeval_X, map_one]
      exact ω₃C_poly
    have hne : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := fun h ↦ by
      have := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h; norm_num at this
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ ω₃C hpoly) hne
    have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
  have hdim_L : Module.finrank K_ω₃ L_tower ≤ 3 := by
    rw [L_tower, IntermediateField.adjoin.finrank isIntegral_θ₂C_K_ω₃]
    have hpoly : Polynomial.aeval (θ₂R : ℂ) (Polynomial.X ^ 3 - Polynomial.C (2 : K_ω₃)) = 0 := by
      simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, map_ofNat]
      rw [← Complex.ofReal_pow, θ₂R_cube]; norm_num
    have hne : (Polynomial.X ^ 3 - Polynomial.C (2 : K_ω₃)) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (2 : K_ω₃) (by norm_num : (3 : ℕ) ≠ 0)).ne_zero
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd K_ω₃ (θ₂R : ℂ) hpoly) hne
    have hdeg : (Polynomial.X ^ 3 - Polynomial.C (2 : K_ω₃)).natDegree = 3 := by compute_degree!
    omega
  let incl : cube2Field →ₗ[ℚ] L_tower :=
    { toFun := fun x ↦ ⟨x.1, cube2Field_le_L_tower x.2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : L_tower ↦ (z : ℂ)) h)
  calc Module.finrank ℚ cube2Field ≤ Module.finrank ℚ L_tower :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank ℚ K_ω₃ * Module.finrank K_ω₃ L_tower :=
        (Module.finrank_mul_finrank ℚ K_ω₃ L_tower).symm
    _ ≤ 2 * 3 := Nat.mul_le_mul hdim_K hdim_L
    _ = 6 := rfl

/-- `γ₂ = (ω₃ θ₂ - 1) / (ω₃² θ₂ - 1)` is not a root of unity in `cube2Field`. -/
theorem cube2_gamma_not_root_of_unity : ∀ m : ℤ, m ≠ 0 → cube2Gamma ^ m ≠ 1 := by
  obtain ⟨τ, hτθ, hτω⟩ := exists_cube2_galois_hom ω₃C ω₃C_cube
  have hτγ : τ cube2Gamma = (ω₃C ^ 2 * (θ₂R : ℂ) - 1) / ((θ₂R : ℂ) - 1) := by
    rw [cube2Gamma_def, map_div₀, map_sub, map_sub, map_mul, map_mul, map_pow, map_one, hτθ, hτω,
      cube2Root_coe, cube2Omega_coe]
    change (ω₃C * (ω₃C * (θ₂R : ℂ)) - 1) / (ω₃C ^ 2 * (ω₃C * (θ₂R : ℂ)) - 1) = _
    congr 1; · ring
    · linear_combination (θ₂R : ℂ) * ω₃C_cube
  have hnorm_gt : 1 < ‖τ cube2Gamma‖ := by
    rw [hτγ, norm_div]
    have hnum_gt : 1 < ‖ω₃C ^ 2 * (θ₂R : ℂ) - 1‖ := by
      have hsq : ‖ω₃C ^ 2 * (θ₂R : ℂ) - 1‖ ^ 2 = 1 + θ₂R + θ₂R ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
          ω₃C_sq_re, ω₃C_sq_im]
        nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      nlinarith [θ₂R_pos, norm_nonneg (ω₃C ^ 2 * (θ₂R : ℂ) - 1)]
    have hden_eq : ‖(θ₂R : ℂ) - 1‖ = θ₂R - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [θ₂R_gt])]
    rw [hden_eq, one_lt_div (by linarith [θ₂R_gt])]; linarith [θ₂R_lt]
  intro m hm hpow
  have h1 : ‖τ cube2Gamma‖ ^ m = 1 := by
    have := congrArg (fun z : cube2Field ↦ ‖τ z‖) hpow
    rwa [map_zpow₀, norm_zpow, map_one, norm_one] at this
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · have hpow_gt : 1 < ‖τ cube2Gamma‖ ^ (-m).toNat := one_lt_pow₀ hnorm_gt (by omega)
    have hinv : ‖τ cube2Gamma‖ ^ (-m).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, h1, inv_one]
    linarith
  · have hpow_gt : 1 < ‖τ cube2Gamma‖ ^ m.toNat := one_lt_pow₀ hnorm_gt (by omega)
    have hpos' : ‖τ cube2Gamma‖ ^ m.toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), h1]
    linarith

private lemma ω₃C_sq_θ₂R_sub_one_ne_zero : cube2Omega ^ 2 * cube2Root - 1 ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun z : cube2Field ↦ (cube2Field.val z).im) h
  simp only [map_sub, map_mul, map_pow, map_one, map_zero, val_cube2Omega, val_cube2Root,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im,
    Complex.zero_im, ω₃C_sq_im] at h1
  nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num), θ₂R_pos]

private lemma cube2Gamma_ne_zero : cube2Gamma ≠ 0 := by
  rw [cube2Gamma_def]
  refine div_ne_zero (fun h ↦ ?_) ω₃C_sq_θ₂R_sub_one_ne_zero
  have h1 := congrArg (fun z : cube2Field ↦ (cube2Field.val z).im) h
  simp only [map_sub, map_mul, map_one, map_zero, val_cube2Omega, val_cube2Root, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.zero_im,
    ω₃C_im] at h1
  nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num), θ₂R_pos]

/-- Siegel unit-equation instantiation for the binary cubic Thue equation
`x ^ 3 - 2 * y ^ 3 = 1`. -/
theorem cube2_thue_siegel_identity (x y : ℤ) (hxy : x ^ 3 - 2 * y ^ 3 = 1) :
    ∃ k : ℤ,
      (x : cube2Field) - (y : cube2Field) * cube2Root = cube2Eta ^ k ∧
      ((cube2Omega - cube2Omega ^ 2) * cube2Root *
          ((x : cube2Field) - cube2Root * (y : cube2Field))) /
          ((cube2Omega - 1) * cube2Root *
            ((x : cube2Field) - cube2Omega ^ 2 * cube2Root * (y : cube2Field))) +
        (-cube2Omega ^ 2) *
          (((cube2Omega * cube2Root - 1) / (cube2Omega ^ 2 * cube2Root - 1)) ^ (-k)) = 1 := by
  obtain ⟨k, hk⟩ := cube2_order_unit_eq_pow_eta x (-y) 0 (by linear_combination hxy)
  have hlin : (x : cube2Field) - (y : cube2Field) * cube2Root = cube2Eta ^ k := by
    simpa only [Int.cast_neg, Int.cast_zero, zero_mul, add_zero, neg_mul, sub_eq_add_neg] using hk
  have hε_eq : (x : cube2Field) - (y : cube2Field) * cube2Root = cube2Eps ^ (-k) := by
    rw [hlin,
      show cube2Eta = cube2Eps⁻¹ from (inv_eq_of_mul_eq_one_right cube2Eps_mul_cube2Eta).symm,
      inv_zpow, zpow_neg]
  obtain ⟨τ₁, hτ₁θ, _⟩ := exists_cube2_galois_hom ω₃C ω₃C_cube
  obtain ⟨τ₂, hτ₂θ, _⟩ := exists_cube2_galois_hom (ω₃C ^ 2) (by
    rw [← pow_mul, mul_comm 2 3, pow_mul, ω₃C_cube, one_pow])
  have hconj1 : (x : cube2Field) - cube2Omega * cube2Root * (y : cube2Field) =
      (cube2Omega * cube2Root - 1) ^ (-k) := by
    apply cube2Field.val.injective
    have h1 := congrArg τ₁ hε_eq
    simp only [map_sub, map_mul, map_intCast, map_zpow₀, cube2Eps_def, map_one, hτ₁θ,
      cube2Root_coe] at h1
    simp only [map_sub, map_mul, map_intCast, map_zpow₀, map_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, val_cube2Omega, val_cube2Root]
    change (x : ℂ) - ω₃C * (θ₂R : ℂ) * (y : ℂ) = (ω₃C * (θ₂R : ℂ) - 1) ^ (-k)
    rw [show (x : ℂ) - ω₃C * (θ₂R : ℂ) * (y : ℂ) = (x : ℂ) - (y : ℂ) * (ω₃C * (θ₂R : ℂ)) by ring]
    exact h1
  have hconj2 : (x : cube2Field) - cube2Omega ^ 2 * cube2Root * (y : cube2Field) =
      (cube2Omega ^ 2 * cube2Root - 1) ^ (-k) := by
    apply cube2Field.val.injective
    have h2 := congrArg τ₂ hε_eq
    simp only [map_sub, map_mul, map_intCast, map_zpow₀, cube2Eps_def, map_one, hτ₂θ,
      cube2Root_coe] at h2
    simp only [map_sub, map_mul, map_pow, map_intCast, map_zpow₀, map_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, val_cube2Omega, val_cube2Root]
    change (x : ℂ) - ω₃C ^ 2 * (θ₂R : ℂ) * (y : ℂ) = (ω₃C ^ 2 * (θ₂R : ℂ) - 1) ^ (-k)
    rw [show (x : ℂ) - ω₃C ^ 2 * (θ₂R : ℂ) * (y : ℂ) =
      (x : ℂ) - (y : ℂ) * (ω₃C ^ 2 * (θ₂R : ℂ)) by ring]
    exact h2
  have hω_ne : cube2Omega ≠ 1 := fun h ↦ by
    have := congrArg (fun z : cube2Field ↦ (cube2Field.val z).re) h
    rw [val_cube2Omega, map_one, ω₃C_re, Complex.one_re] at this; norm_num at this
  have hθ_ne : cube2Root ≠ 0 := fun h ↦ by
    have := cube2Root_cube; rw [h, zero_pow (by norm_num)] at this; norm_num at this
  have h12 : cube2Omega * cube2Root ≠ cube2Root := fun h ↦
    hω_ne (mul_right_cancel₀ hθ_ne (by simpa only [one_mul] using h))
  have h3 : (x : cube2Field) - cube2Omega ^ 2 * cube2Root * (y : cube2Field) ≠ 0 := by
    rw [hconj2]; exact zpow_ne_zero _ ω₃C_sq_θ₂R_sub_one_ne_zero
  refine ⟨k, hlin, ?_⟩
  have hs := siegel_unit_equation (α₁ := cube2Root) (α₂ := cube2Omega * cube2Root)
    (α₃ := cube2Omega ^ 2 * cube2Root) (x := (x : cube2Field)) (y := (y : cube2Field)) h12 h3
  have ht1 :
      ((cube2Omega * cube2Root - cube2Omega ^ 2 * cube2Root) *
          ((x : cube2Field) - cube2Root * (y : cube2Field))) /
        ((cube2Omega * cube2Root - cube2Root) *
          ((x : cube2Field) - cube2Omega ^ 2 * cube2Root * (y : cube2Field))) =
      ((cube2Omega - cube2Omega ^ 2) * cube2Root *
          ((x : cube2Field) - cube2Root * (y : cube2Field))) /
        ((cube2Omega - 1) * cube2Root *
          ((x : cube2Field) - cube2Omega ^ 2 * cube2Root * (y : cube2Field))) := by
    congr 1 <;> ring
  have ht2 :
      ((cube2Omega ^ 2 * cube2Root - cube2Root) *
          ((x : cube2Field) - cube2Omega * cube2Root * (y : cube2Field))) /
        ((cube2Omega * cube2Root - cube2Root) *
          ((x : cube2Field) - cube2Omega ^ 2 * cube2Root * (y : cube2Field))) =
      (-cube2Omega ^ 2) *
        (((cube2Omega * cube2Root - 1) / (cube2Omega ^ 2 * cube2Root - 1)) ^ (-k)) := by
    rw [hconj1, hconj2, div_zpow, ← div_mul_div_comm]
    have hfac1 :
        (cube2Omega ^ 2 * cube2Root - cube2Root) / (cube2Omega * cube2Root - cube2Root) =
          -cube2Omega ^ 2 := by
      rw [div_eq_iff (sub_ne_zero.mpr h12)]
      linear_combination (cube2Omega - 1) * cube2Root * cube2Omega_poly
    rw [hfac1]
  rw [← ht1, ← ht2]; exact hs

/-- Explicit closed-form effective height bound on all integer solutions of `x ^ 3 - 2 * y ^ 3 = 1`,
built strictly from `rankOneSiegelBound` under standard Lean axioms. -/
noncomputable def cube2ThueEffectiveBound : ℝ :=
  3 * Real.exp ((1 / 2 : ℝ) * Real.log (1 + Real.rpow 2 (1 / 3 : ℝ) + Real.rpow 2 (1 / 3 : ℝ) ^ 2) *
    rankOneSiegelBound cube2Field.val.toRingHom cube2Gamma 6 1
      ((3 / 2 : ℝ) * Real.log (1 + Real.rpow 2 (1 / 3 : ℝ) + Real.rpow 2 (1 / 3 : ℝ) ^ 2)))

/-- Definitional unfolding lemma for `cube2ThueEffectiveBound`. -/
theorem cube2ThueEffectiveBound_def :
    cube2ThueEffectiveBound =
      3 * Real.exp ((1 / 2 : ℝ) * Real.log (1 + Real.rpow 2 (1 / 3 : ℝ) +
          Real.rpow 2 (1 / 3 : ℝ) ^ 2) *
        rankOneSiegelBound cube2Field.val.toRingHom cube2Gamma 6 1
          ((3 / 2 : ℝ) * Real.log (1 + Real.rpow 2 (1 / 3 : ℝ) +
            Real.rpow 2 (1 / 3 : ℝ) ^ 2))) := by rfl

private lemma cube2ThueEffectiveBound_ge_three : 3 ≤ cube2ThueEffectiveBound := by
  rw [cube2ThueEffectiveBound_def]
  have hlog_pos : 0 < Real.log η₂R := Real.log_pos η₂R_gt_one
  have hr_nn :
      0 ≤ rankOneSiegelBound cube2Field.val.toRingHom cube2Gamma 6 1
        ((3 / 2 : ℝ) * Real.log η₂R) := by
    rw [rankOneSiegelBound_def]
    set σ := cube2Field.val.toRingHom
    have hlc : 0 ≤ laurentConst (Module.finrank ℚ cube2Field) := by
      rw [laurentConst_def]; positivity
    have hCL : 0 ≤ laurentConst (Module.finrank ℚ cube2Field) * modifiedLogHeight σ cube2Gamma *
        modifiedLogHeight σ (-1 : cube2Field) :=
      mul_nonneg (mul_nonneg hlc (modifiedLogHeight_nonneg σ cube2Gamma))
        (modifiedLogHeight_nonneg σ (-1 : cube2Field))
    have hlog4 : 0 ≤ Real.log (4 * ((6 : ℕ) : ℝ) * 1) := Real.log_nonneg (by norm_num)
    have h1 : 0 ≤ (Real.log (4 * ((6 : ℕ) : ℝ) * 1) +
        2 * (laurentConst (Module.finrank ℚ cube2Field) *
          modifiedLogHeight σ cube2Gamma * modifiedLogHeight σ (-1 : cube2Field)) *
        (Real.log ((2 + ‖Complex.log (σ cube2Gamma)‖) * ((6 : ℕ) : ℝ)) + 20) ^ 2) /
        ((3 / 2 : ℝ) * Real.log η₂R) :=
      div_nonneg (add_nonneg hlog4 (by positivity)) (by positivity)
    have hb_ge : (129 : ℝ) ≤ max (2 * (laurentConst (Module.finrank ℚ cube2Field) *
        modifiedLogHeight σ cube2Gamma * modifiedLogHeight σ (-1 : cube2Field)) /
        ((3 / 2 : ℝ) * Real.log η₂R)) 129 := le_max_right _ _
    have h2 : 0 ≤ 8 * max (2 * (laurentConst (Module.finrank ℚ cube2Field) *
        modifiedLogHeight σ cube2Gamma * modifiedLogHeight σ (-1 : cube2Field)) /
        ((3 / 2 : ℝ) * Real.log η₂R)) 129 *
        (Real.log (2 * max (2 * (laurentConst (Module.finrank ℚ cube2Field) *
          modifiedLogHeight σ cube2Gamma * modifiedLogHeight σ (-1 : cube2Field)) /
          ((3 / 2 : ℝ) * Real.log η₂R)) 129)) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (le_trans (by norm_num) hb_ge)) (sq_nonneg _)
    linarith
  change 3 ≤ 3 * Real.exp ((1 / 2 : ℝ) * Real.log η₂R *
    rankOneSiegelBound cube2Field.val.toRingHom cube2Gamma 6 1 ((3 / 2 : ℝ) * Real.log η₂R))
  linarith [Real.one_le_exp (show 0 ≤ (1 / 2 : ℝ) * Real.log η₂R *
    rankOneSiegelBound cube2Field.val.toRingHom cube2Gamma 6 1
      ((3 / 2 : ℝ) * Real.log η₂R) by positivity)]

private lemma cube2_thue_conj_norm (x y : ℤ) (hxy : x ^ 3 - 2 * y ^ 3 = 1) (m : ℕ)
    (hlin_pow : (x : ℝ) - (y : ℝ) * θ₂R = (η₂R ^ m)⁻¹) :
    ‖(x : ℂ) - ω₃C ^ 2 * (θ₂R : ℂ) * (y : ℂ)‖ = Real.sqrt (η₂R ^ m) := by
  have hfacR : ((x : ℝ) - (y : ℝ) * θ₂R) *
      ((x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) * θ₂R + (y : ℝ) ^ 2 * θ₂R ^ 2) = 1 := by
    have hxyR : (x : ℝ) ^ 3 - 2 * (y : ℝ) ^ 3 = 1 := by exact_mod_cast hxy
    linear_combination hxyR - (y : ℝ) ^ 3 * θ₂R_cube
  have hnorm_sq : ‖(x : ℂ) - ω₃C ^ 2 * (θ₂R : ℂ) * (y : ℂ)‖ ^ 2 =
      (x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) * θ₂R + (y : ℝ) ^ 2 * θ₂R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      ω₃C_sq_re, ω₃C_sq_im]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hsq : ‖(x : ℂ) - ω₃C ^ 2 * (θ₂R : ℂ) * (y : ℂ)‖ ^ 2 = η₂R ^ m := by
    rw [hnorm_sq]; have hpos_m : 0 < η₂R ^ m := pow_pos (by linarith [η₂R_gt_one]) m
    rw [hlin_pow] at hfacR
    have := congrArg (fun t ↦ η₂R ^ m * t) hfacR
    rwa [← mul_assoc, mul_inv_cancel₀ hpos_m.ne', one_mul, mul_one] at this
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma cube2_thue_xy_le_of_sqrt (x y : ℤ) (m : ℕ)
    (hlin_pos : 0 < (x : ℝ) - (y : ℝ) * θ₂R) (hlin_lt : (x : ℝ) - (y : ℝ) * θ₂R < 1)
    (hnorm_conj : ‖(x : ℂ) - ω₃C ^ 2 * (θ₂R : ℂ) * (y : ℂ)‖ = Real.sqrt (η₂R ^ m)) :
    max |(x : ℝ)| |(y : ℝ)| ≤ 3 * Real.sqrt (η₂R ^ m) := by
  have him : ((x : ℂ) - ω₃C ^ 2 * (θ₂R : ℂ) * (y : ℂ)).im = (Real.sqrt 3 / 2 * θ₂R) * (y : ℝ) := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, ω₃C_sq_re, ω₃C_sq_im]; ring
  have hcoef : 1 < Real.sqrt 3 / 2 * θ₂R := by
    have hnn : 0 ≤ Real.sqrt 3 / 2 * θ₂R := by positivity [θ₂R_pos]
    have hsq : (1 : ℝ) < (Real.sqrt 3 / 2 * θ₂R) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; nlinarith [θ₂R_gt]
    nlinarith
  have hle_norm : |((x : ℂ) - ω₃C ^ 2 * (θ₂R : ℂ) * (y : ℂ)).im| ≤
      ‖(x : ℂ) - ω₃C ^ 2 * (θ₂R : ℂ) * (y : ℂ)‖ := Complex.abs_im_le_norm _
  rw [him, hnorm_conj, abs_mul, abs_of_pos (by linarith)] at hle_norm
  have hy_le : |(y : ℝ)| ≤ Real.sqrt (η₂R ^ m) := by nlinarith [abs_nonneg (y : ℝ)]
  have hsqrt_ge : 1 ≤ Real.sqrt (η₂R ^ m) := by
    rw [Real.one_le_sqrt]; exact one_le_pow₀ η₂R_gt_one.le
  have hx_le : |(x : ℝ)| ≤ 3 * Real.sqrt (η₂R ^ m) := by
    have htri := abs_add_le ((x : ℝ) - (y : ℝ) * θ₂R) ((y : ℝ) * θ₂R)
    rw [sub_add_cancel, abs_mul, abs_of_pos θ₂R_pos, mul_comm |(y : ℝ)|,
      abs_of_pos hlin_pos] at htri
    have hθy : θ₂R * |(y : ℝ)| ≤ 2 * Real.sqrt (η₂R ^ m) := by
      nlinarith [θ₂R_lt, abs_nonneg (y : ℝ)]
    linarith
  exact max_le hx_le (by linarith)

/-- Unconditional effective solution-height bound for the binary cubic Thue equation
`x ^ 3 - 2 * y ^ 3 = 1`: every integer solution satisfies
`max |(x : ℝ)| |(y : ℝ)| ≤ cube2ThueEffectiveBound`. -/
theorem effective_height_bound_cube2_thue (x y : ℤ) (hxy : x ^ 3 - 2 * y ^ 3 = 1) :
    max |(x : ℝ)| |(y : ℝ)| ≤ cube2ThueEffectiveBound := by
  by_cases hy0 : y = 0
  · subst hy0
    have hfac : (x - 1) * (x ^ 2 + x + 1) = 0 := by linarith
    have hx1 : x = 1 := by
      rcases mul_eq_zero.mp hfac with h | h
      · omega
      · nlinarith [sq_nonneg (2 * x + 1)]
    subst hx1
    have h3 := cube2ThueEffectiveBound_ge_three
    simp only [Int.cast_one, abs_one, Int.cast_zero, abs_zero]
    exact max_le (by linarith) (by linarith)
  · obtain ⟨k, hlin, hsiegel⟩ := cube2_thue_siegel_identity x y hxy
    have hlinR : (x : ℝ) - (y : ℝ) * θ₂R = η₂R ^ k := by
      have h1 := congrArg cube2Field.val hlin
      simp only [map_sub, map_mul, map_intCast, map_zpow₀, val_cube2Root, val_cube2Eta] at h1
      exact Complex.ofReal_inj.mp (by push_cast; exact h1)
    have hfacR : ((x : ℝ) - (y : ℝ) * θ₂R) *
        ((x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) * θ₂R + (y : ℝ) ^ 2 * θ₂R ^ 2) = 1 := by
      have hxyR : (x : ℝ) ^ 3 - 2 * (y : ℝ) ^ 3 = 1 := by exact_mod_cast hxy
      linear_combination hxyR - (y : ℝ) ^ 3 * θ₂R_cube
    have hquad_gt : 1 < (x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) * θ₂R + (y : ℝ) ^ 2 * θ₂R ^ 2 := by
      have hy_ge : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy0
      have hy_sq : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith [sq_abs (y : ℝ)]
      have hθ_sq : (25 / 16 : ℝ) < θ₂R ^ 2 := by nlinarith [θ₂R_gt]
      nlinarith [sq_nonneg ((x : ℝ) + (y : ℝ) * θ₂R / 2)]
    have hlin_pos : 0 < (x : ℝ) - (y : ℝ) * θ₂R := by nlinarith
    have hlin_lt : (x : ℝ) - (y : ℝ) * θ₂R < 1 := by nlinarith
    have hk_neg : k < 0 := by
      by_contra hk_nn; push Not at hk_nn
      have hge : (1 : ℝ) ≤ η₂R ^ k := by
        rw [← Int.toNat_of_nonneg hk_nn, zpow_natCast]; exact one_le_pow₀ η₂R_gt_one.le
      linarith
    set m : ℕ := (-k).toNat
    have hm_pos : 1 ≤ m := by omega
    have hm_eq : -k = (m : ℤ) := by omega
    have hlin_pow : (x : ℝ) - (y : ℝ) * θ₂R = (η₂R ^ m)⁻¹ := by
      rw [hlinR, show k = -(m : ℤ) by omega, zpow_neg, zpow_natCast]
    have hnorm_conj := cube2_thue_conj_norm x y hxy m hlin_pow
    have hnorm_ω_eq : ‖ω₃C - ω₃C ^ 2‖ = ‖ω₃C - 1‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          ω₃C_re, ω₃C_im, ω₃C_sq_re, ω₃C_sq_im]
        nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
    have hη_pos : 0 < η₂R := by linarith [η₂R_gt_one]
    have hprox :
        ‖cube2Field.val.toRingHom (-cube2Omega ^ 2) *
            (cube2Field.val.toRingHom cube2Gamma) ^ m - 1‖ ≤
          1 * Real.exp (-((3 / 2 : ℝ) * Real.log η₂R) * (m : ℝ)) := by
      have hs' : (-cube2Omega ^ 2) * cube2Gamma ^ m - 1 =
          -((cube2Omega - cube2Omega ^ 2) * cube2Root *
              ((x : cube2Field) - cube2Root * (y : cube2Field))) /
            ((cube2Omega - 1) * cube2Root *
              ((x : cube2Field) - cube2Omega ^ 2 * cube2Root * (y : cube2Field))) := by
        rw [cube2Gamma_def, ← zpow_natCast _ m, ← hm_eq]; linear_combination hsiegel
      have hcoe := congrArg (fun z : cube2Field ↦ ‖cube2Field.val z‖) hs'
      simp only [map_sub, map_mul, map_div₀, map_neg, map_pow, map_one, map_intCast, val_cube2Root,
        val_cube2Omega, norm_div, norm_neg, norm_mul] at hcoe
      have hL :
          ‖cube2Field.val.toRingHom (-cube2Omega ^ 2) *
              (cube2Field.val.toRingHom cube2Gamma) ^ m - 1‖ =
            ‖-(ω₃C ^ 2) * (cube2Field.val cube2Gamma) ^ m - 1‖ := by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, map_pow, val_cube2Omega]
      rw [hL, hcoe]
      have hω1_ne : ‖ω₃C - 1‖ ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re (sub_eq_zero.mp (norm_eq_zero.mp h0))
        rw [ω₃C_re, Complex.one_re] at this; norm_num at this
      have hθ_ne : ‖(θ₂R : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr θ₂R_pos.ne')
      rw [hnorm_ω_eq, mul_div_mul_left _ _ (mul_ne_zero hω1_ne hθ_ne)]
      have hnum_eq : ‖(x : ℂ) - (θ₂R : ℂ) * (y : ℂ)‖ = (η₂R ^ m)⁻¹ := by
        rw [show (x : ℂ) - (θ₂R : ℂ) * (y : ℂ) = (((x : ℝ) - (y : ℝ) * θ₂R : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlin_pos, hlin_pow]
      rw [hnum_eq, hnorm_conj, one_mul]
      refine le_of_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast η₂R m, ← Real.rpow_mul hη_pos.le,
        Real.rpow_def_of_pos hη_pos, Real.rpow_def_of_pos hη_pos, ← Real.exp_neg, ← Real.exp_sub]
      congr 1; ring
    have hζ_pow : (-cube2Omega ^ 2) ^ 6 = 1 := by
      rw [show (-cube2Omega ^ 2) ^ 6 = (cube2Omega ^ 3) ^ 4 by ring, cube2Omega_cube, one_pow]
    have hm_le := effective_rank_one_siegel_exponent_bound cube2Field.val.toRingHom
      cube2Gamma_ne_zero cube2_gamma_not_root_of_unity (by norm_num : 1 ≤ 6) hζ_pow le_rfl
      (by positivity [Real.log_pos η₂R_gt_one]) hm_pos hprox
    have hsqrt_le : Real.sqrt (η₂R ^ m) ≤ Real.exp ((1 / 2 : ℝ) * Real.log η₂R *
        rankOneSiegelBound cube2Field.val.toRingHom cube2Gamma 6 1
          ((3 / 2 : ℝ) * Real.log η₂R)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hη_pos.le,
        Real.rpow_def_of_pos hη_pos]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos η₂R_gt_one])
    have hxy_le := cube2_thue_xy_le_of_sqrt x y m hlin_pos hlin_lt hnorm_conj
    rw [cube2ThueEffectiveBound_def]
    change max |(x : ℝ)| |(y : ℝ)| ≤ 3 * Real.exp ((1 / 2 : ℝ) * Real.log η₂R *
      rankOneSiegelBound cube2Field.val.toRingHom cube2Gamma 6 1 ((3 / 2 : ℝ) * Real.log η₂R))
    linarith

/- Concrete solution witnesses for `x ^ 3 - 2 * y ^ 3 = 1`: both `(1, 0)` and `(-1, -1)` satisfy
the equation and obey `cube2ThueEffectiveBound`. -/
example :
    ((1 : ℤ) ^ 3 - 2 * (0 : ℤ) ^ 3 = 1 ∧
      max |((1 : ℤ) : ℝ)| |((0 : ℤ) : ℝ)| ≤ cube2ThueEffectiveBound) ∧
    ((-1 : ℤ) ^ 3 - 2 * (-1 : ℤ) ^ 3 = 1 ∧
      max |((-1 : ℤ) : ℝ)| |((-1 : ℤ) : ℝ)| ≤ cube2ThueEffectiveBound) := by
  have h1 : (1 : ℤ) ^ 3 - 2 * (0 : ℤ) ^ 3 = 1 := by norm_num
  have h2 : (-1 : ℤ) ^ 3 - 2 * (-1 : ℤ) ^ 3 = 1 := by norm_num
  exact ⟨⟨h1, effective_height_bound_cube2_thue 1 0 h1⟩,
    ⟨h2, effective_height_bound_cube2_thue (-1) (-1) h2⟩⟩

end CubeTwoThue

end PaperLib.NumberField.BakerThueMahler
