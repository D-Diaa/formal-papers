module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# $\mathrm{GL}_3$ Congruence Subgroups, Plancherel Density, and Admissible Test Functions

Spherical spectral infrastructure on $\mathrm{GL}_3$ under standard Lean axioms: the Hecke subgroup
`PaperLib.AutomorphicForm.Gamma0Three` of prime index $P_N = N^2 + N + 1$
(`PaperLib.AutomorphicForm.indexPN`), Kim--Sarnak exponents `PaperLib.AutomorphicForm.theta2` and
`PaperLib.AutomorphicForm.theta3`, the spectral plane `PaperLib.AutomorphicForm.InSpectralPlane`
and Plancherel density `PaperLib.AutomorphicForm.spectralDensity`,
`PaperLib.AutomorphicForm.IsAdmissibleTestFunction` with
`PaperLib.AutomorphicForm.laplaceWeight`, and `PaperLib.AutomorphicForm.canonicalTestFunction`.

## Main definitions

- `PaperLib.AutomorphicForm.Gamma0Three`, `PaperLib.AutomorphicForm.indexPN`: mirabolic-row
  congruence subgroup $\Gamma_0^{(3)}(N) \le \mathrm{SL}_3(\mathbb{Z})$ and its subgroup index
  $P_N$.
- `PaperLib.AutomorphicForm.theta2`, `PaperLib.AutomorphicForm.theta3`: Kim--Sarnak bounds
  $\theta_2 = 7/64$ and $\theta_3 = 5/14$.
- `PaperLib.AutomorphicForm.InSpectralPlane`, `PaperLib.AutomorphicForm.spectralNormSq`,
  `PaperLib.AutomorphicForm.spectralNorm`, `PaperLib.AutomorphicForm.temperedParam`: the complex
  $\mathrm{SL}_3$ spectral hyperplane, Euclidean spectral norm, and tempered parameterization.
- `PaperLib.AutomorphicForm.spectralDensity`,
  `PaperLib.AutomorphicForm.temperedSpectralMeasureDensity`,
  `PaperLib.AutomorphicForm.spectralIntegral`: spherical Plancherel density and normalized diagonal
  spectral integral.
- `PaperLib.AutomorphicForm.IsAdmissibleTestFunction`,
  `PaperLib.AutomorphicForm.IsAutomorphicSpectrumParam`,
  `PaperLib.AutomorphicForm.IsNonnegOnSpectrum`, `PaperLib.AutomorphicForm.laplaceWeight`,
  `PaperLib.AutomorphicForm.canonicalTestFunction`: admissible Kuznetsov test functions, unitary
  automorphic spectral parameters, Laplace multiplier, and squared Gaussian-product witness.

## Main results

- `PaperLib.AutomorphicForm.indexPN_prime`, `PaperLib.AutomorphicForm.pos_indexPN_prime`,
  `PaperLib.AutomorphicForm.indexPN_sub_sq_prime`, `PaperLib.AutomorphicForm.sq_le_indexPN_prime`,
  `PaperLib.AutomorphicForm.indexPN_le_two_mul_sq_prime`: prime-level index formula
  $P_N = N^2 + N + 1$ and polynomial bounds.
- `PaperLib.AutomorphicForm.spectralDensity_temperedParam`,
  `PaperLib.AutomorphicForm.temperedSpectralMeasureDensity_nonneg`: nonnegativity and
  imaginary-axis identity for the tempered Plancherel density.
- `PaperLib.AutomorphicForm.IsAdmissibleTestFunction.mono_strip`,
  `PaperLib.AutomorphicForm.IsAdmissibleTestFunction.mul_laplaceWeight`,
  `PaperLib.AutomorphicForm.IsNonnegOnSpectrum.mul_laplaceWeight`,
  `PaperLib.AutomorphicForm.laplaceWeight_re_bounds`: strip monotonicity and Laplace multiplier
  stability.
- `PaperLib.AutomorphicForm.isAdmissibleTestFunction_canonicalTestFunction`,
  `PaperLib.AutomorphicForm.isNonnegOnSpectrum_canonicalTestFunction`,
  `PaperLib.AutomorphicForm.spectralIntegral_canonicalTestFunction_pos`,
  `PaperLib.AutomorphicForm.exists_admissible_nonneg_testFunction_pos_integral`: admissibility,
  spectrum nonnegativity, and strict spectral positivity of
  `PaperLib.AutomorphicForm.canonicalTestFunction`.

## References

- V. Blomer, *Applications of the Kuznetsov formula on GL(3)*, Invent. Math. 194 (2013), 673–729,
  doi:10.1007/s00222-013-0454-3.
- D. Goldfeld, *Automorphic Forms and L-Functions for the Group GL(n, R)*, Cambridge Univ. Press
  (2006).
- H. H. Kim, *Functoriality for the exterior square of $\mathrm{GL}_4$ and the symmetric fourth of
  $\mathrm{GL}_2$*, J. Amer. Math. Soc. 16 (2003), 139–183, doi:10.1090/s0894-0347-02-00410-1.
- W. Luo, Z. Rudnick, and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geom. Funct. Anal. 5
  (1995), 387–401, doi:10.1007/bf01895672.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory

namespace PaperLib.AutomorphicForm

section CongruenceSubgroup

/-- Congruence subgroup $\Gamma_0^{(3)}(N) \subseteq \mathrm{SL}_3(\mathbb{Z})$ defined by
$N \mid g_{2,0}$ and $N \mid g_{2,1}$. -/
@[expose] def Gamma0Three (N : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) where
  carrier := {g | (N : ℤ) ∣ (g : Matrix (Fin 3) (Fin 3) ℤ) 2 0 ∧
    (N : ℤ) ∣ (g : Matrix (Fin 3) (Fin 3) ℤ) 2 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩ <;>
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha.1 _) (dvd_mul_of_dvd_left ha.2 _))
        (dvd_mul_of_dvd_right (by first | exact hb.1 | exact hb.2) _)
  one_mem' := by simp
  inv_mem' {g} hg := by
    change (N : ℤ) ∣ ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 0 ∧
      (N : ℤ) ∣ ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 1
    rw [Matrix.SpecialLinearGroup.coe_inv]
    have h20 : Matrix.adjugate (g : Matrix (Fin 3) (Fin 3) ℤ) 2 0 =
        (g : Matrix (Fin 3) (Fin 3) ℤ) 1 0 * (g : Matrix (Fin 3) (Fin 3) ℤ) 2 1 -
        (g : Matrix (Fin 3) (Fin 3) ℤ) 1 1 * (g : Matrix (Fin 3) (Fin 3) ℤ) 2 0 := by
      rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply]
    have h21 : Matrix.adjugate (g : Matrix (Fin 3) (Fin 3) ℤ) 2 1 =
        -((g : Matrix (Fin 3) (Fin 3) ℤ) 0 0 * (g : Matrix (Fin 3) (Fin 3) ℤ) 2 1 -
        (g : Matrix (Fin 3) (Fin 3) ℤ) 0 1 * (g : Matrix (Fin 3) (Fin 3) ℤ) 2 0) := by
      rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply]; ring
    rw [h20, h21]; exact ⟨dvd_sub (dvd_mul_of_dvd_right hg.2 _) (dvd_mul_of_dvd_right hg.1 _),
      dvd_neg.mpr (dvd_sub (dvd_mul_of_dvd_right hg.2 _) (dvd_mul_of_dvd_right hg.1 _))⟩

/-- Membership criterion for `PaperLib.AutomorphicForm.Gamma0Three`. -/
@[simp, grind =] theorem mem_Gamma0Three_iff {N : ℕ} {g : Matrix.SpecialLinearGroup (Fin 3) ℤ} :
    g ∈ Gamma0Three N ↔ (N : ℤ) ∣ (g : Matrix (Fin 3) (Fin 3) ℤ) 2 0 ∧
      (N : ℤ) ∣ (g : Matrix (Fin 3) (Fin 3) ℤ) 2 1 := Iff.rfl

/-- Subgroup index $P_N = [\mathrm{SL}_3(\mathbb{Z}) : \Gamma_0^{(3)}(N)]$. -/
@[expose] noncomputable def indexPN (N : ℕ) : ℕ := (Gamma0Three N).index

/-- Definitional unfolding of `PaperLib.AutomorphicForm.indexPN`. -/
theorem indexPN_def (N : ℕ) : indexPN N = (Gamma0Three N).index := rfl

private abbrev NormProjRow (N : ℕ) : Type := Unit ⊕ ZMod N ⊕ (ZMod N × ZMod N)

private def invBottomRow (N : ℕ) (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Fin 3 → ZMod N :=
  fun j ↦ ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 j

private noncomputable def projRowOf (N : ℕ) [Fact N.Prime]
    (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) : NormProjRow N :=
  let v := invBottomRow N g
  if v 0 ≠ 0 then Sum.inr (Sum.inr (v 1 / v 0, v 2 / v 0))
  else if v 1 ≠ 0 then Sum.inr (Sum.inl (v 2 / v 1)) else Sum.inl ()

private lemma invBottomRow_ne_zero {N : ℕ} [Fact N.Prime]
    (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    invBottomRow N g 0 ≠ 0 ∨ invBottomRow N g 1 ≠ 0 ∨ invBottomRow N g 2 ≠ 0 := by
  by_contra h; push Not at h; rcases h with ⟨h0, h1, h2⟩
  have hdet := congrArg (Int.cast (R := ZMod N)) g⁻¹.prop
  rw [Matrix.det_fin_three, Int.cast_one] at hdet; push_cast at hdet
  change _ * _ * invBottomRow N g 2 - _ * _ * invBottomRow N g 1 - _ * _ * invBottomRow N g 2 +
    _ * _ * invBottomRow N g 0 + _ * _ * invBottomRow N g 1 - _ * _ * invBottomRow N g 0 = 1 at hdet
  rw [h0, h1, h2] at hdet; ring_nf at hdet; exact zero_ne_one hdet

private lemma projRowOf_eq_iff_mem {N : ℕ} [Fact N.Prime]
    (x y : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    projRowOf N x = projRowOf N y ↔ x⁻¹ * y ∈ Gamma0Three N := by
  have hx := invBottomRow_ne_zero (N := N) x; have hy := invBottomRow_ne_zero (N := N) y
  let lead : (Fin 3 → ZMod N) → ZMod N :=
    fun v ↦ if v 0 ≠ 0 then v 0 else if v 1 ≠ 0 then v 1 else v 2
  let emb : NormProjRow N → (Fin 3 → ZMod N) := fun
    | Sum.inl () => ![0, 0, 1] | Sum.inr (Sum.inl c) => ![0, 1, c]
    | Sum.inr (Sum.inr (b, c)) => ![1, b, c]
  have hlx : lead (invBottomRow N x) ≠ 0 := by dsimp only [lead]; split_ifs <;> tauto
  have hly : lead (invBottomRow N y) ≠ 0 := by dsimp only [lead]; split_ifs <;> tauto
  have hemb : ∀ g : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      emb (projRowOf N g) = fun j ↦ invBottomRow N g j / lead (invBottomRow N g) := fun g ↦ by
    have hv := invBottomRow_ne_zero (N := N) g; ext j; simp only [projRowOf, lead]
    by_cases h0 : invBottomRow N g 0 ≠ 0
    · rw [ite_eq_left h0, ite_eq_left h0]; fin_cases j <;> simp [emb, div_self h0]
    · have h0' : invBottomRow N g 0 = 0 := not_not.mp h0; rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : invBottomRow N g 1 ≠ 0
      · rw [ite_eq_left h1, ite_eq_left h1]; fin_cases j <;> simp [emb, h0', div_self h1]
      · have h1' : invBottomRow N g 1 = 0 := not_not.mp h1; have h2 : invBottomRow N g 2 ≠ 0 := by
          tauto
        rw [ite_eq_right h1, ite_eq_right h1]; fin_cases j <;> simp [emb, h0', h1', div_self h2]
  have hinj : Function.Injective emb := by
    rintro (⟨⟩ | c₁ | ⟨b₁, c₁⟩) (⟨⟩ | c₂ | ⟨b₂, c₂⟩) h
    all_goals
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
      simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_ne_one, one_ne_zero] at h0 h1 h2
    · rfl
    · simp [h2]
    · simp [h1, h2]
  have hscale_iff : projRowOf N x = projRowOf N y ↔
      ∃ u : ZMod N, u ≠ 0 ∧ ∀ j : Fin 3, invBottomRow N y j = u * invBottomRow N x j := by
    rw [← hinj.eq_iff, hemb, hemb]; constructor
    · intro h
      refine ⟨lead (invBottomRow N y) / lead (invBottomRow N x), div_ne_zero hly hlx, fun j ↦ ?_⟩
      have hj := congrFun h j; field_simp [hlx, hly] at hj ⊢; linear_combination -hj
    · rintro ⟨u, hu, hscale⟩; ext j
      have hlu : lead (invBottomRow N y) = u * lead (invBottomRow N x) := by
        rw [show invBottomRow N y = fun i ↦ u * invBottomRow N x i from funext hscale]
        simp only [lead, ne_eq, mul_eq_zero, hu, false_or]; split_ifs <;> rfl
      rw [hscale j, hlu, mul_div_mul_left _ _ hu]
  rw [hscale_iff]; constructor
  · rintro ⟨u, _, hscale⟩
    suffices hmem : y⁻¹ * x ∈ Gamma0Three N by simpa using (Gamma0Three N).inv_mem hmem
    rw [mem_Gamma0Three_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmul : ∀ j : Fin 3, j ≠ 2 →
        ((((y⁻¹ * x : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 j : ℤ) :
          ZMod N) = 0 := fun j hj ↦ by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
        Int.cast_add, Int.cast_mul]
      change invBottomRow N y 0 * _ + invBottomRow N y 1 * _ + invBottomRow N y 2 * _ = 0
      rw [hscale 0, hscale 1, hscale 2]
      have hid : (((x⁻¹ * x : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ) 2 j : ZMod N) = 0 := by
        rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne hj.symm,
          Int.cast_zero]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
        Int.cast_add, Int.cast_mul] at hid; dsimp only [invBottomRow]; linear_combination u * hid
    exact ⟨hmul 0 (by decide), hmul 1 (by decide)⟩
  · intro hmem
    have hinv : y⁻¹ * x ∈ Gamma0Three N := by simpa using (Gamma0Three N).inv_mem hmem
    rw [mem_Gamma0Three_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hinv
    let u : ZMod N :=
      (((y⁻¹ * x : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 2 : ZMod N)
    have hrow : ∀ j : Fin 3, invBottomRow N y j = u * invBottomRow N x j := fun j ↦ by
      have hyx : ((y⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
          ((y⁻¹ * x : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *
            ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_assoc, mul_inv_cancel, mul_one]
      dsimp only [invBottomRow]
      rw [hyx, Matrix.mul_apply, Fin.sum_univ_three, Int.cast_add, Int.cast_add, Int.cast_mul,
        Int.cast_mul, Int.cast_mul, hinv.1, hinv.2]; simp [u]
    refine ⟨u, fun hu0 ↦ by rw [hrow 0, hrow 1, hrow 2, hu0] at hy; simp at hy, hrow⟩

/-- For every prime $N$, $[\mathrm{SL}_3(\mathbb{Z}) : \Gamma_0^{(3)}(N)] = N^2 + N + 1$. -/
theorem indexPN_prime {N : ℕ} (hN : N.Prime) : indexPN N = N ^ 2 + N + 1 := by
  have : Fact N.Prime := ⟨hN⟩; rw [indexPN_def, Subgroup.index]
  let f : Matrix.SpecialLinearGroup (Fin 3) ℤ ⧸ Gamma0Three N → NormProjRow N :=
    Quotient.lift (projRowOf N) fun x y hxy ↦
      (projRowOf_eq_iff_mem x y).mpr (QuotientGroup.leftRel_apply.mp hxy)
  have hsurj : Function.Surjective (projRowOf N) := by
    rintro (⟨⟩ | c | ⟨b, c⟩)
    · exact ⟨1, by simp [projRowOf, invBottomRow]⟩
    · let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j : Fin 3 ↦
        match i, j with | 0, 0 => 1 | 1, 2 => -1 | 2, 1 => 1 | 2, 2 => (c.val : ℤ) | _, _ => 0
      let s : Matrix.SpecialLinearGroup (Fin 3) ℤ := ⟨M, by simp [M, Matrix.det_fin_three]⟩
      have hv : ∀ j : Fin 3, invBottomRow N s⁻¹ j = (M 2 j : ZMod N) := fun j ↦ by
        simp only [invBottomRow, inv_inv]; rfl
      exact ⟨s⁻¹, by simp [projRowOf, hv, M]⟩
    · let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 2 => -1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => (b.val : ℤ) | 2, 2 => (c.val : ℤ) | _, _ => 0
      let s : Matrix.SpecialLinearGroup (Fin 3) ℤ := ⟨M, by simp [M, Matrix.det_fin_three]⟩
      have hv : ∀ j : Fin 3, invBottomRow N s⁻¹ j = (M 2 j : ZMod N) := fun j ↦ by
        simp only [invBottomRow, inv_inv]; rfl
      exact ⟨s⁻¹, by simp [projRowOf, hv, M]⟩
  have hbij : Function.Bijective f :=
    ⟨fun a b hab ↦ Quotient.inductionOn₂' a b (fun x y hxy ↦
        Quotient.sound' (QuotientGroup.leftRel_apply.mpr ((projRowOf_eq_iff_mem x y).mp hxy))) hab,
      fun r ↦ let ⟨g, hg⟩ := hsurj r; ⟨QuotientGroup.mk g, hg⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]
  simp only [NormProjRow, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, ZMod.card]; ring

/-- For every prime $N$, $P_N > 0$. -/
theorem pos_indexPN_prime {N : ℕ} (hN : N.Prime) : 0 < indexPN N := by rw [indexPN_prime hN]; omega

/-- For every prime $N$, $P_N - N^2 = N + 1$ in $\mathbb{R}$. -/
theorem indexPN_sub_sq_prime {N : ℕ} (hN : N.Prime) :
    (indexPN N : ℝ) - (N : ℝ) ^ 2 = (N : ℝ) + 1 := by rw [indexPN_prime hN]; push_cast; ring

/-- For every prime $N$, $N^2 \le P_N$. -/
theorem sq_le_indexPN_prime {N : ℕ} (hN : N.Prime) : (N : ℝ) ^ 2 ≤ (indexPN N : ℝ) := by
  rw [indexPN_prime hN]; push_cast; nlinarith

/-- For every prime $N$, $P_N \le 2 N^2$. -/
theorem indexPN_le_two_mul_sq_prime {N : ℕ} (hN : N.Prime) :
    (indexPN N : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
  rw [indexPN_prime hN]; have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN.two_le
  push_cast; nlinarith

end CongruenceSubgroup

section SpectralPlane

/-- Kim--Sarnak exponent $\theta_2 = 7/64$ on $\mathrm{GL}_2$. -/
@[expose] noncomputable def theta2 : ℝ := 7 / 64

/-- Definitional unfolding of `PaperLib.AutomorphicForm.theta2`. -/
theorem theta2_def : theta2 = 7 / 64 := rfl

/-- Kim--Sarnak exponent $\theta_3 = 5/14$ on $\mathrm{GL}_3$. -/
@[expose] noncomputable def theta3 : ℝ := 5 / 14

/-- Definitional unfolding of `PaperLib.AutomorphicForm.theta3`. -/
theorem theta3_def : theta3 = 5 / 14 := rfl

/-- Positivity of `PaperLib.AutomorphicForm.theta2`. -/
theorem theta2_pos : 0 < theta2 := by rw [theta2_def]; norm_num

/-- Positivity of `PaperLib.AutomorphicForm.theta3`. -/
theorem theta3_pos : 0 < theta3 := by rw [theta3_def]; norm_num

/-- Bound $2\theta_2 < 1$ on `PaperLib.AutomorphicForm.theta2`. -/
theorem two_mul_theta2_lt_one : 2 * theta2 < 1 := by rw [theta2_def]; norm_num

/-- Bound $\theta_3 < 1/2$ on `PaperLib.AutomorphicForm.theta3`. -/
theorem theta3_lt_half : theta3 < 1 / 2 := by rw [theta3_def]; norm_num

/-- Bound $2\theta_3 < 1$ on `PaperLib.AutomorphicForm.theta3`. -/
theorem two_mul_theta3_lt_one : 2 * theta3 < 1 := by rw [theta3_def]; norm_num

/-- Comparison $\theta_2 < 2\theta_3$ between the Kim--Sarnak exponents. -/
theorem theta2_lt_two_mul_theta3 : theta2 < 2 * theta3 := by rw [theta2_def, theta3_def]; norm_num

/-- The $\mathrm{SL}_3$ spectral hyperplane
$\mathfrak{a}_{\mathbb{C}}^* = \{\mu \in \mathbb{C}^3 : \mu_0 + \mu_1 + \mu_2 = 0\}$. -/
@[expose] def InSpectralPlane (μ : Fin 3 → ℂ) : Prop := μ 0 + μ 1 + μ 2 = 0

/-- Characterization of `PaperLib.AutomorphicForm.InSpectralPlane`. -/
@[simp, grind =] theorem inSpectralPlane_iff (μ : Fin 3 → ℂ) :
    InSpectralPlane μ ↔ μ 0 + μ 1 + μ 2 = 0 := Iff.rfl

/-- The spectral plane is invariant under permutations in $S_3$. -/
theorem inSpectralPlane_perm {μ : Fin 3 → ℂ} (hμ : InSpectralPlane μ) (σ : Equiv.Perm (Fin 3)) :
    InSpectralPlane (μ ∘ σ) := by
  rw [inSpectralPlane_iff, ← Fin.sum_univ_three] at hμ ⊢; exact (Equiv.sum_comp σ μ).trans hμ

/-- Negation preserves `PaperLib.AutomorphicForm.InSpectralPlane`. -/
theorem inSpectralPlane_neg {μ : Fin 3 → ℂ} (hμ : InSpectralPlane μ) : InSpectralPlane (-μ) := by
  rw [inSpectralPlane_iff] at hμ ⊢; simp only [Pi.neg_apply]; linear_combination -hμ

/-- Squared Euclidean spectral norm $\|\mu\|^2 = \sum_{j=0}^2 |\mu_j|^2$. -/
@[expose] noncomputable def spectralNormSq (μ : Fin 3 → ℂ) : ℝ := ∑ j : Fin 3, ‖μ j‖ ^ 2

/-- Definitional unfolding of `PaperLib.AutomorphicForm.spectralNormSq`. -/
theorem spectralNormSq_def (μ : Fin 3 → ℂ) : spectralNormSq μ = ∑ j : Fin 3, ‖μ j‖ ^ 2 := rfl

/-- Nonnegativity of `PaperLib.AutomorphicForm.spectralNormSq`. -/
theorem spectralNormSq_nonneg (μ : Fin 3 → ℂ) : 0 ≤ spectralNormSq μ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean spectral norm $\|\mu\| = \sqrt{\sum_{j=0}^2 |\mu_j|^2}$. -/
@[expose] noncomputable def spectralNorm (μ : Fin 3 → ℂ) : ℝ := Real.sqrt (spectralNormSq μ)

/-- Definitional unfolding of `PaperLib.AutomorphicForm.spectralNorm`. -/
theorem spectralNorm_def (μ : Fin 3 → ℂ) : spectralNorm μ = Real.sqrt (spectralNormSq μ) := rfl

/-- Nonnegativity of `PaperLib.AutomorphicForm.spectralNorm`. -/
theorem spectralNorm_nonneg (μ : Fin 3 → ℂ) : 0 ≤ spectralNorm μ := Real.sqrt_nonneg _

/-- Squaring `PaperLib.AutomorphicForm.spectralNorm` recovers
`PaperLib.AutomorphicForm.spectralNormSq`. -/
@[simp, grind =] theorem spectralNorm_sq (μ : Fin 3 → ℂ) : spectralNorm μ ^ 2 = spectralNormSq μ :=
  Real.sq_sqrt (spectralNormSq_nonneg μ)

/-- Each coordinate norm $\|\mu_j\|$ is bounded by `PaperLib.AutomorphicForm.spectralNorm μ`. -/
theorem norm_apply_le_spectralNorm (μ : Fin 3 → ℂ) (j : Fin 3) : ‖μ j‖ ≤ spectralNorm μ :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖μ i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))

/-- Coordinate parameterization $(i t_1, i t_2, -i(t_1 + t_2))$ of $\Re(\mu) = 0$. -/
@[expose] def temperedParam (t₁ t₂ : ℝ) : Fin 3 → ℂ :=
  ![(t₁ : ℂ) * Complex.I, (t₂ : ℂ) * Complex.I, (-(t₁ + t₂) : ℂ) * Complex.I]

/-- Definitional unfolding of `PaperLib.AutomorphicForm.temperedParam`. -/
theorem temperedParam_def (t₁ t₂ : ℝ) : temperedParam t₁ t₂ =
    ![(t₁ : ℂ) * Complex.I, (t₂ : ℂ) * Complex.I, (-(t₁ + t₂) : ℂ) * Complex.I] := rfl

/-- Every point `PaperLib.AutomorphicForm.temperedParam t₁ t₂` lies in
`PaperLib.AutomorphicForm.InSpectralPlane`. -/
theorem inSpectralPlane_temperedParam (t₁ t₂ : ℝ) : InSpectralPlane (temperedParam t₁ t₂) := by
  rw [inSpectralPlane_iff, temperedParam_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

/-- Every coordinate of `PaperLib.AutomorphicForm.temperedParam t₁ t₂` has real part zero. -/
@[simp, grind =] theorem re_temperedParam_eq_zero (t₁ t₂ : ℝ) (j : Fin 3) :
    (temperedParam t₁ t₂ j).re = 0 := by fin_cases j <;> simp [temperedParam_def]

/-- Spherical $\mathrm{GL}_3$ Plancherel spectral density. -/
@[expose] noncomputable def spectralDensity (μ : Fin 3 → ℂ) : ℂ :=
  ((μ 0 - μ 1) * Complex.tan ((Real.pi : ℂ) / 2 * (μ 0 - μ 1))) *
    ((μ 0 - μ 2) * Complex.tan ((Real.pi : ℂ) / 2 * (μ 0 - μ 2))) *
    ((μ 1 - μ 2) * Complex.tan ((Real.pi : ℂ) / 2 * (μ 1 - μ 2)))

/-- Definitional unfolding of `PaperLib.AutomorphicForm.spectralDensity`. -/
theorem spectralDensity_def (μ : Fin 3 → ℂ) : spectralDensity μ =
    ((μ 0 - μ 1) * Complex.tan ((Real.pi : ℂ) / 2 * (μ 0 - μ 1))) *
      ((μ 0 - μ 2) * Complex.tan ((Real.pi : ℂ) / 2 * (μ 0 - μ 2))) *
      ((μ 1 - μ 2) * Complex.tan ((Real.pi : ℂ) / 2 * (μ 1 - μ 2))) := rfl

/-- Nonnegative real tempered Plancherel density on $\mathbb{R}^2$. -/
@[expose] noncomputable def temperedSpectralMeasureDensity (t₁ t₂ : ℝ) : ℝ :=
  ((t₁ - t₂) * Real.tanh (Real.pi / 2 * (t₁ - t₂))) *
    ((2 * t₁ + t₂) * Real.tanh (Real.pi / 2 * (2 * t₁ + t₂))) *
    ((t₁ + 2 * t₂) * Real.tanh (Real.pi / 2 * (t₁ + 2 * t₂)))

/-- Definitional unfolding of `PaperLib.AutomorphicForm.temperedSpectralMeasureDensity`. -/
theorem temperedSpectralMeasureDensity_def (t₁ t₂ : ℝ) : temperedSpectralMeasureDensity t₁ t₂ =
    ((t₁ - t₂) * Real.tanh (Real.pi / 2 * (t₁ - t₂))) *
      ((2 * t₁ + t₂) * Real.tanh (Real.pi / 2 * (2 * t₁ + t₂))) *
      ((t₁ + 2 * t₂) * Real.tanh (Real.pi / 2 * (t₁ + 2 * t₂))) := rfl

private lemma mul_tanh_bounds (x : ℝ) :
    0 ≤ x * Real.tanh (Real.pi / 2 * x) ∧ x * Real.tanh (Real.pi / 2 * x) ≤ |x| := by
  rw [Real.tanh_eq_sinh_div_cosh]; have hch := Real.cosh_pos (Real.pi / 2 * x)
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 x with hx | hx
    · have hsh : 0 ≤ Real.sinh (Real.pi / 2 * x) := by
        rw [Real.sinh_eq]
        linarith [Real.exp_le_exp.mpr (show -(Real.pi / 2 * x) ≤ Real.pi / 2 * x by nlinarith)]
      exact mul_nonneg hx (div_nonneg hsh hch.le)
    · have hsh : Real.sinh (Real.pi / 2 * x) ≤ 0 := by
        rw [Real.sinh_eq]
        linarith [Real.exp_le_exp.mpr (show Real.pi / 2 * x ≤ -(Real.pi / 2 * x) by nlinarith)]
      exact mul_nonneg_of_nonpos_of_nonpos hx.le (div_nonpos_of_nonpos_of_nonneg hsh hch.le)
  · have hle1 : |Real.sinh (Real.pi / 2 * x) / Real.cosh (Real.pi / 2 * x)| ≤ 1 := by
      rw [abs_div, abs_of_pos hch, div_le_one hch, Real.sinh_eq, Real.cosh_eq, abs_le]
      constructor <;> linarith [Real.exp_pos (Real.pi / 2 * x), Real.exp_pos (-(Real.pi / 2 * x))]
    exact (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg x])

/-- Nonnegativity of `PaperLib.AutomorphicForm.temperedSpectralMeasureDensity`. -/
theorem temperedSpectralMeasureDensity_nonneg (t₁ t₂ : ℝ) :
    0 ≤ temperedSpectralMeasureDensity t₁ t₂ := by
  rw [temperedSpectralMeasureDensity_def]
  exact mul_nonneg (mul_nonneg (mul_tanh_bounds _).1 (mul_tanh_bounds _).1) (mul_tanh_bounds _).1

/-- Along `PaperLib.AutomorphicForm.temperedParam`, `PaperLib.AutomorphicForm.spectralDensity`
equals `-temperedSpectralMeasureDensity`. -/
theorem spectralDensity_temperedParam (t₁ t₂ : ℝ) :
    spectralDensity (temperedParam t₁ t₂) = -(temperedSpectralMeasureDensity t₁ t₂ : ℂ) := by
  have hpair : ∀ x : ℝ, ((x : ℂ) * Complex.I) *
      Complex.tan ((Real.pi : ℂ) / 2 * ((x : ℂ) * Complex.I)) =
      -((x * Real.tanh (Real.pi / 2 * x) : ℝ) : ℂ) := fun x ↦ by
    rw [show (Real.pi : ℂ) / 2 * ((x : ℂ) * Complex.I) =
        (((Real.pi / 2 * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      show Complex.tan (((Real.pi / 2 * x : ℝ) : ℂ) * Complex.I) =
        (Real.tanh (Real.pi / 2 * x) : ℂ) * Complex.I by
        rw [Complex.tan_eq_sin_div_cos, Complex.sin_mul_I, Complex.cos_mul_I,
          Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, Complex.ofReal_sinh, Complex.ofReal_cosh]
        ring, Complex.ofReal_mul]
    linear_combination (x : ℂ) * (Real.tanh (Real.pi / 2 * x) : ℂ) * Complex.I_mul_I
  rw [spectralDensity_def, temperedSpectralMeasureDensity_def, temperedParam_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [show (t₁ : ℂ) * Complex.I - (t₂ : ℂ) * Complex.I = ((t₁ - t₂ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show (t₁ : ℂ) * Complex.I - (-(t₁ + t₂) : ℂ) * Complex.I =
      ((2 * t₁ + t₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (t₂ : ℂ) * Complex.I - (-(t₁ + t₂) : ℂ) * Complex.I =
      ((t₁ + 2 * t₂ : ℝ) : ℂ) * Complex.I by push_cast; ring, hpair, hpair, hpair]
  simp only [Complex.ofReal_mul]; ring

/-- Normalized diagonal spectral integral $H_h$. -/
@[expose] noncomputable def spectralIntegral (h : (Fin 3 → ℂ) → ℂ) : ℂ :=
  (1 / (192 * (Real.pi : ℂ) ^ 5)) *
    ∫ p : ℝ × ℝ, h (temperedParam p.1 p.2) * (temperedSpectralMeasureDensity p.1 p.2 : ℂ)

/-- Definitional unfolding of `PaperLib.AutomorphicForm.spectralIntegral`. -/
theorem spectralIntegral_def (h : (Fin 3 → ℂ) → ℂ) : spectralIntegral h =
    (1 / (192 * (Real.pi : ℂ) ^ 5)) *
      ∫ p : ℝ × ℝ, h (temperedParam p.1 p.2) * (temperedSpectralMeasureDensity p.1 p.2 : ℂ) := rfl

end SpectralPlane

section AdmissibleTestFunctions

/-- Admissible Kuznetsov spectral test functions $h \in \widetilde{\mathcal{H}}(A_0)$. -/
@[expose] def IsAdmissibleTestFunction (A₀ : ℝ) (h : (Fin 3 → ℂ) → ℂ) : Prop :=
  0 < A₀ ∧
    (∀ σ : Equiv.Perm (Fin 3), ∀ μ : Fin 3 → ℂ, InSpectralPlane μ → h (μ ∘ σ) = h μ) ∧
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ h ![p.1, p.2, -(p.1 + p.2)])
      {p : ℂ × ℂ | |p.1.re| ≤ A₀ ∧ |p.2.re| ≤ A₀ ∧ |(-(p.1 + p.2)).re| ≤ A₀} ∧
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ μ : Fin 3 → ℂ, InSpectralPlane μ →
      (∀ j : Fin 3, |(μ j).re| ≤ A₀) → ‖h μ‖ ≤ C * (1 + spectralNorm μ) ^ (-A)) ∧
    (∀ μ : Fin 3 → ℂ, InSpectralPlane μ → ∀ i j : Fin 3, i < j →
      ∀ n : ℤ, Odd n → |(n : ℝ)| ≤ A₀ → μ i - μ j = (n : ℂ) → h μ = 0)

/-- Definitional unfolding of `PaperLib.AutomorphicForm.IsAdmissibleTestFunction`. -/
theorem isAdmissibleTestFunction_def (A₀ : ℝ) (h : (Fin 3 → ℂ) → ℂ) :
    IsAdmissibleTestFunction A₀ h ↔ 0 < A₀ ∧
      (∀ σ : Equiv.Perm (Fin 3), ∀ μ : Fin 3 → ℂ, InSpectralPlane μ → h (μ ∘ σ) = h μ) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ h ![p.1, p.2, -(p.1 + p.2)])
        {p : ℂ × ℂ | |p.1.re| ≤ A₀ ∧ |p.2.re| ≤ A₀ ∧ |(-(p.1 + p.2)).re| ≤ A₀} ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ μ : Fin 3 → ℂ, InSpectralPlane μ →
        (∀ j : Fin 3, |(μ j).re| ≤ A₀) → ‖h μ‖ ≤ C * (1 + spectralNorm μ) ^ (-A)) ∧
      (∀ μ : Fin 3 → ℂ, InSpectralPlane μ → ∀ i j : Fin 3, i < j →
        ∀ n : ℤ, Odd n → |(n : ℝ)| ≤ A₀ → μ i - μ j = (n : ℂ) → h μ = 0) := Iff.rfl

/-- Characterization of `PaperLib.AutomorphicForm.IsAdmissibleTestFunction`. -/
@[grind =] theorem isAdmissibleTestFunction_iff (A₀ : ℝ) (h : (Fin 3 → ℂ) → ℂ) :
    IsAdmissibleTestFunction A₀ h ↔ 0 < A₀ ∧
      (∀ σ : Equiv.Perm (Fin 3), ∀ μ : Fin 3 → ℂ, InSpectralPlane μ → h (μ ∘ σ) = h μ) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ h ![p.1, p.2, -(p.1 + p.2)])
        {p : ℂ × ℂ | |p.1.re| ≤ A₀ ∧ |p.2.re| ≤ A₀ ∧ |(-(p.1 + p.2)).re| ≤ A₀} ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ μ : Fin 3 → ℂ, InSpectralPlane μ →
        (∀ j : Fin 3, |(μ j).re| ≤ A₀) → ‖h μ‖ ≤ C * (1 + spectralNorm μ) ^ (-A)) ∧
      (∀ μ : Fin 3 → ℂ, InSpectralPlane μ → ∀ i j : Fin 3, i < j →
        ∀ n : ℤ, Odd n → |(n : ℝ)| ≤ A₀ → μ i - μ j = (n : ℂ) → h μ = 0) := Iff.rfl

/-- Shrinking the strip width preserves `PaperLib.AutomorphicForm.IsAdmissibleTestFunction`. -/
theorem IsAdmissibleTestFunction.mono_strip {A₀ A₁ : ℝ} {h : (Fin 3 → ℂ) → ℂ}
    (hh : IsAdmissibleTestFunction A₀ h) (hA₁ : 0 < A₁) (hle : A₁ ≤ A₀) :
    IsAdmissibleTestFunction A₁ h := by
  rcases hh with ⟨_, hweyl, hana, hdec, hvan⟩
  exact ⟨hA₁, hweyl, hana.mono fun p hp ↦ ⟨hp.1.trans hle, hp.2.1.trans hle, hp.2.2.trans hle⟩,
    fun A hA ↦ let ⟨C, hC, hb⟩ := hdec A hA
      ⟨C, hC, fun μ hμ hre ↦ hb μ hμ fun j ↦ (hre j).trans hle⟩,
    fun μ hμ i j hij n hn hna heq ↦ hvan μ hμ i j hij n hn (hna.trans hle) heq⟩

/-- Unitary spherical $\mathrm{GL}_3$ automorphic spectral parameters. -/
@[expose] def IsAutomorphicSpectrumParam (μ : Fin 3 → ℂ) : Prop :=
  InSpectralPlane μ ∧
    ({μ 0, μ 1, μ 2} : Multiset ℂ) = {-star (μ 0), -star (μ 1), -star (μ 2)} ∧
    ∀ j : Fin 3, |(μ j).re| ≤ theta3

/-- Definitional unfolding of `PaperLib.AutomorphicForm.IsAutomorphicSpectrumParam`. -/
theorem isAutomorphicSpectrumParam_def (μ : Fin 3 → ℂ) :
    IsAutomorphicSpectrumParam μ ↔ InSpectralPlane μ ∧
      ({μ 0, μ 1, μ 2} : Multiset ℂ) = {-star (μ 0), -star (μ 1), -star (μ 2)} ∧
      ∀ j : Fin 3, |(μ j).re| ≤ theta3 := Iff.rfl

/-- Characterization of `PaperLib.AutomorphicForm.IsAutomorphicSpectrumParam`. -/
@[grind =] theorem isAutomorphicSpectrumParam_iff (μ : Fin 3 → ℂ) :
    IsAutomorphicSpectrumParam μ ↔ InSpectralPlane μ ∧
      ({μ 0, μ 1, μ 2} : Multiset ℂ) = {-star (μ 0), -star (μ 1), -star (μ 2)} ∧
      ∀ j : Fin 3, |(μ j).re| ≤ theta3 := Iff.rfl

/-- Every tempered point lies in `PaperLib.AutomorphicForm.IsAutomorphicSpectrumParam`. -/
theorem isAutomorphicSpectrumParam_temperedParam (t₁ t₂ : ℝ) :
    IsAutomorphicSpectrumParam (temperedParam t₁ t₂) :=
  ⟨inSpectralPlane_temperedParam t₁ t₂, by simp [temperedParam_def], fun j ↦ by
    rw [re_temperedParam_eq_zero, abs_zero]; exact theta3_pos.le⟩

/-- Nonnegativity (and real-valuedness) of $h$ on the unitary automorphic spectrum. -/
@[expose] def IsNonnegOnSpectrum (h : (Fin 3 → ℂ) → ℂ) : Prop :=
  ∀ μ : Fin 3 → ℂ, IsAutomorphicSpectrumParam μ → (h μ).im = 0 ∧ 0 ≤ (h μ).re

/-- Definitional unfolding of `PaperLib.AutomorphicForm.IsNonnegOnSpectrum`. -/
theorem isNonnegOnSpectrum_def (h : (Fin 3 → ℂ) → ℂ) : IsNonnegOnSpectrum h ↔
    ∀ μ : Fin 3 → ℂ, IsAutomorphicSpectrumParam μ → (h μ).im = 0 ∧ 0 ≤ (h μ).re := Iff.rfl

/-- Characterization of `PaperLib.AutomorphicForm.IsNonnegOnSpectrum`. -/
@[grind =] theorem isNonnegOnSpectrum_iff (h : (Fin 3 → ℂ) → ℂ) : IsNonnegOnSpectrum h ↔
    ∀ μ : Fin 3 → ℂ, IsAutomorphicSpectrumParam μ → (h μ).im = 0 ∧ 0 ≤ (h μ).re := Iff.rfl

/-- If $h$ is nonnegative on the unitary automorphic spectrum, then $H_h$ is real-valued. -/
theorem spectralIntegral_im_eq_zero_of_isNonnegOnSpectrum {h : (Fin 3 → ℂ) → ℂ}
    (hh : IsNonnegOnSpectrum h) : (spectralIntegral h).im = 0 := by
  rw [spectralIntegral_def]
  set f : ℝ × ℝ → ℂ := fun p ↦
    h (temperedParam p.1 p.2) * (temperedSpectralMeasureDensity p.1 p.2 : ℂ)
  have hint_im : (∫ p : ℝ × ℝ, f p).im = 0 := by
    by_cases hint : Integrable f
    · change Complex.imCLM (∫ p : ℝ × ℝ, f p) = 0
      rw [← Complex.imCLM.integral_comp_comm hint]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun p ↦ by
        simp [f, (hh _ (isAutomorphicSpectrumParam_temperedParam p.1 p.2)).1])
    · rw [integral_undef hint, Complex.zero_im]
  have hc_im : (1 / (192 * (Real.pi : ℂ) ^ 5)).im = 0 := by
    rw [show (1 / (192 * (Real.pi : ℂ) ^ 5)) = (((1 / (192 * Real.pi ^ 5) : ℝ)) : ℂ) by
      push_cast; rfl, Complex.ofReal_im]
  rw [Complex.mul_im, hc_im, hint_im]; ring

/-- Spectral Laplace weight $2 - \sum_{j=0}^2 \mu_j^2$. -/
@[expose] def laplaceWeight (μ : Fin 3 → ℂ) : ℂ := 2 - ∑ j : Fin 3, μ j ^ 2

/-- Definitional unfolding of `PaperLib.AutomorphicForm.laplaceWeight`. -/
theorem laplaceWeight_def (μ : Fin 3 → ℂ) : laplaceWeight μ = 2 - ∑ j : Fin 3, μ j ^ 2 := rfl

/-- On any unitary automorphic parameter, `PaperLib.AutomorphicForm.laplaceWeight` is real-valued.
-/
theorem laplaceWeight_im_eq_zero {μ : Fin 3 → ℂ} (hμ : IsAutomorphicSpectrumParam μ) :
    (laplaceWeight μ).im = 0 := by
  have hsq : conj (∑ j : Fin 3, μ j ^ 2) = ∑ j : Fin 3, μ j ^ 2 := by
    have hmap := congrArg (fun m : Multiset ℂ ↦ (m.map fun z : ℂ ↦ z ^ 2).sum) hμ.2.1
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, neg_sq, Complex.star_def] at hmap
    rw [Fin.sum_univ_three, map_add, map_add, map_pow, map_pow, map_pow]
    simpa only [add_assoc] using hmap.symm
  rw [laplaceWeight_def, Complex.sub_im, Complex.im_ofNat, Complex.conj_eq_iff_im.mp hsq, sub_zero]

/-- On any unitary automorphic parameter,
$1 + \|\mu\|^2 \le \Re(2 - \sum_j \mu_j^2) \le 2(1 + \|\mu\|)^2$. -/
theorem laplaceWeight_re_bounds {μ : Fin 3 → ℂ} (hμ : IsAutomorphicSpectrumParam μ) :
    1 + spectralNormSq μ ≤ (laplaceWeight μ).re ∧
      (laplaceWeight μ).re ≤ 2 * (1 + spectralNorm μ) ^ 2 := by
  have hre_sq : ∀ z : ℂ, (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := fun z ↦ by
    rw [sq, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]; ring
  have hre_eq : (laplaceWeight μ).re =
      2 + spectralNormSq μ - 2 * ∑ j : Fin 3, (μ j).re ^ 2 := by
    rw [laplaceWeight_def, Complex.sub_re, Complex.re_ofNat, Complex.re_sum, spectralNormSq_def]
    simp_rw [hre_sq, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hsum_nonneg : 0 ≤ ∑ j : Fin 3, (μ j).re ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_le : ∑ j : Fin 3, (μ j).re ^ 2 ≤ 3 * theta3 ^ 2 := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      show (μ j).re ^ 2 ≤ theta3 ^ 2 by nlinarith [abs_le.mp (hμ.2.2 j), theta3_pos]
  have htheta : 2 * (3 * theta3 ^ 2) ≤ 1 := by rw [theta3_def]; norm_num
  have hsn : 0 ≤ spectralNorm μ := spectralNorm_nonneg μ
  rw [hre_eq]; refine ⟨by linarith, ?_⟩; rw [← spectralNorm_sq μ]; nlinarith

/-- Multiplying an admissible test function by `PaperLib.AutomorphicForm.laplaceWeight` preserves
admissibility. -/
theorem IsAdmissibleTestFunction.mul_laplaceWeight {A₀ : ℝ} {h : (Fin 3 → ℂ) → ℂ}
    (hh : IsAdmissibleTestFunction A₀ h) :
    IsAdmissibleTestFunction A₀ (fun μ ↦ laplaceWeight μ * h μ) := by
  rcases hh with ⟨hA₀, hweyl, hana, hdec, hvan⟩
  refine ⟨hA₀, fun σ μ hμ ↦ by
      simp only [laplaceWeight_def, Function.comp_apply, Equiv.sum_comp σ (fun j ↦ μ j ^ 2),
        hweyl σ μ hμ],
    AnalyticOnNhd.mul (fun p _ ↦ ?_) hana, ?_, fun μ hμ i j hij n hn hna heq ↦ by
      dsimp only; rw [hvan μ hμ i j hij n hn hna heq, mul_zero]⟩
  · rw [show (fun p : ℂ × ℂ ↦ laplaceWeight ![p.1, p.2, -(p.1 + p.2)]) =
        fun p : ℂ × ℂ ↦ 2 - (p.1 ^ 2 + p.2 ^ 2 + (-(p.1 + p.2)) ^ 2) by
      ext q; simp [laplaceWeight_def, Fin.sum_univ_three]]
    exact analyticAt_const.sub (((analyticAt_fst.pow 2).add (analyticAt_snd.pow 2)).add
      (((analyticAt_fst.add analyticAt_snd).neg).pow 2))
  · intro A hA; obtain ⟨C, hC, hbound⟩ := hdec (A + 2) (by linarith)
    refine ⟨2 * C, by positivity, fun μ hμ hre ↦ ?_⟩
    have hpos : 0 < 1 + spectralNorm μ := by linarith [spectralNorm_nonneg μ]
    have hlw : ‖laplaceWeight μ‖ ≤ 2 * (1 + spectralNorm μ) ^ 2 := by
      rw [laplaceWeight_def]
      calc ‖(2 : ℂ) - ∑ j : Fin 3, μ j ^ 2‖
          ≤ 2 + ∑ j : Fin 3, ‖μ j ^ 2‖ :=
            (norm_sub_le _ _).trans (add_le_add (by norm_num) (norm_sum_le _ _))
        _ = 2 + spectralNormSq μ := by simp [spectralNormSq_def, norm_pow]
        _ ≤ 2 * (1 + spectralNorm μ) ^ 2 := by
            have := spectralNorm_nonneg μ; rw [← spectralNorm_sq μ]; nlinarith
    calc ‖laplaceWeight μ * h μ‖ = ‖laplaceWeight μ‖ * ‖h μ‖ := norm_mul _ _
      _ ≤ (2 * (1 + spectralNorm μ) ^ 2) * (C * (1 + spectralNorm μ) ^ (-(A + 2))) :=
          mul_le_mul hlw (hbound μ hμ hre) (norm_nonneg _) (by positivity)
      _ = 2 * C * ((1 + spectralNorm μ) ^ (2 : ℝ) * (1 + spectralNorm μ) ^ (-(A + 2))) := by
          rw [Real.rpow_two]; ring
      _ = 2 * C * (1 + spectralNorm μ) ^ (-A) := by rw [← Real.rpow_add hpos]; congr 2; ring

/-- Multiplying a spectrum-nonnegative test function by `PaperLib.AutomorphicForm.laplaceWeight`
preserves nonnegativity. -/
theorem IsNonnegOnSpectrum.mul_laplaceWeight {h : (Fin 3 → ℂ) → ℂ} (hh : IsNonnegOnSpectrum h) :
    IsNonnegOnSpectrum (fun μ ↦ laplaceWeight μ * h μ) := by
  intro μ hμ; obtain ⟨him, hre⟩ := hh μ hμ; have hlw_im := laplaceWeight_im_eq_zero hμ
  have hlw_re : 0 ≤ (laplaceWeight μ).re := by
    linarith [(laplaceWeight_re_bounds hμ).1, spectralNormSq_nonneg μ]
  refine ⟨by simp [Complex.mul_im, him, hlw_im], ?_⟩
  simp only [Complex.mul_re, him, hlw_im, mul_zero, sub_zero]; exact mul_nonneg hlw_re hre

end AdmissibleTestFunctions

section CanonicalTestFunction

/-- Explicit admissible, spectrum-nonnegative Kuznetsov test function on
$\mathfrak{a}_{\mathbb{C}}^*$. -/
@[expose] noncomputable def canonicalTestFunction (A₀ : ℝ) (μ : Fin 3 → ℂ) : ℂ :=
  Complex.exp (∑ j : Fin 3, μ j ^ 2) * (∏ k ∈ (Finset.Icc 1 (⌊max A₀ 0⌋₊ + 1)).filter Odd,
    ((μ 0 - μ 1) ^ 2 - (k : ℂ) ^ 2) * ((μ 0 - μ 2) ^ 2 - (k : ℂ) ^ 2) *
      ((μ 1 - μ 2) ^ 2 - (k : ℂ) ^ 2)) ^ 2

/-- Definitional unfolding of `PaperLib.AutomorphicForm.canonicalTestFunction`. -/
theorem canonicalTestFunction_def (A₀ : ℝ) (μ : Fin 3 → ℂ) : canonicalTestFunction A₀ μ =
    Complex.exp (∑ j : Fin 3, μ j ^ 2) * (∏ k ∈ (Finset.Icc 1 (⌊max A₀ 0⌋₊ + 1)).filter Odd,
      ((μ 0 - μ 1) ^ 2 - (k : ℂ) ^ 2) * ((μ 0 - μ 2) ^ 2 - (k : ℂ) ^ 2) *
        ((μ 1 - μ 2) ^ 2 - (k : ℂ) ^ 2)) ^ 2 := rfl

private lemma pairSqProd_eq_of_multiset_eq {a b c x y z t : ℂ}
    (hm : ({a, b, c} : Multiset ℂ) = {x, y, z}) :
    ((a - b) ^ 2 - t) * ((a - c) ^ 2 - t) * ((b - c) ^ 2 - t) =
      ((x - y) ^ 2 - t) * ((x - z) ^ 2 - t) * ((y - z) ^ 2 - t) := by
  have h2 : ∀ {u v p q : ℂ}, ({u, v} : Multiset ℂ) = {p, q} →
      (u = p ∧ v = q) ∨ (u = q ∧ v = p) := fun {u v p q} h ↦ by
    have hu : u ∈ ({p, q} : Multiset ℂ) := h ▸ Multiset.mem_cons_self u _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩
    · rw [show ({p, u} : Multiset ℂ) = u ::ₘ p ::ₘ 0 from Multiset.cons_swap _ _ _] at h
      exact Or.inr ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩
  simp only [Multiset.insert_eq_cons] at hm
  have ha : a ∈ (x ::ₘ y ::ₘ {z} : Multiset ℂ) := hm ▸ Multiset.mem_cons_self a _
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl
  · rcases h2 ((Multiset.cons_inj_right _).mp hm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  · rw [Multiset.cons_swap x a] at hm
    rcases h2 ((Multiset.cons_inj_right _).mp hm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  · rw [show y ::ₘ ({a} : Multiset ℂ) = a ::ₘ {y} from Multiset.cons_swap _ _ _,
      Multiset.cons_swap x a] at hm
    rcases h2 ((Multiset.cons_inj_right _).mp hm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

private lemma multiset_fin3_perm (μ : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) :
    ({μ (σ 0), μ (σ 1), μ (σ 2)} : Multiset ℂ) = {μ 0, μ 1, μ 2} := by
  have huniv : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := by decide
  have hmap : (Finset.univ : Finset (Fin 3)).val.map (μ ∘ σ) =
      (Finset.univ : Finset (Fin 3)).val.map μ := by
    rw [← Multiset.map_map]; congr 1
    simpa only [Finset.map_val, Function.Embedding.coeFn_mk] using
      congrArg Finset.val (Finset.map_univ_equiv σ)
  simpa only [huniv, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Function.comp_apply] using hmap

private lemma canonicalTestFunction_weyl (A₀ : ℝ) (σ : Equiv.Perm (Fin 3)) (μ : Fin 3 → ℂ) :
    canonicalTestFunction A₀ (μ ∘ σ) = canonicalTestFunction A₀ μ := by
  rw [canonicalTestFunction_def, canonicalTestFunction_def]
  exact congrArg₂ _ (congrArg _ (Equiv.sum_comp σ (fun j ↦ μ j ^ 2)))
    (congrArg (· ^ 2) (Finset.prod_congr rfl fun _ _ ↦
      pairSqProd_eq_of_multiset_eq (multiset_fin3_perm μ σ)))

private lemma canonicalTestFunction_analytic (A₀ : ℝ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ canonicalTestFunction A₀ ![q.1, q.2, -(q.1 + q.2)]) p := by
  let S := (Finset.Icc 1 (⌊max A₀ 0⌋₊ + 1)).filter Odd
  rw [show (fun q : ℂ × ℂ ↦ canonicalTestFunction A₀ ![q.1, q.2, -(q.1 + q.2)]) =
      fun q : ℂ × ℂ ↦ Complex.exp (q.1 ^ 2 + q.2 ^ 2 + (-(q.1 + q.2)) ^ 2) *
        (∏ k ∈ S, ((q.1 - q.2) ^ 2 - (k : ℂ) ^ 2) * ((q.1 - -(q.1 + q.2)) ^ 2 - (k : ℂ) ^ 2) *
          ((q.2 - -(q.1 + q.2)) ^ 2 - (k : ℂ) ^ 2)) ^ 2 by
    ext q; simp [canonicalTestFunction_def, S, Fin.sum_univ_three]]
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.1) p := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.2) p := analyticAt_snd
  have h3 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ -(q.1 + q.2)) p := (h1.add h2).neg
  exact (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).cexp.mul ((Finset.analyticAt_fun_prod S
    fun _ _ ↦ ((((h1.sub h2).pow 2).sub analyticAt_const).mul
      (((h1.sub h3).pow 2).sub analyticAt_const)).mul
      (((h2.sub h3).pow 2).sub analyticAt_const)).pow 2)

private lemma canonicalTestFunction_decay {A₀ : ℝ} (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Fin 3 → ℂ, (∀ j : Fin 3, |(μ j).re| ≤ A₀) →
      ‖canonicalTestFunction A₀ μ‖ ≤ C * (1 + spectralNorm μ) ^ (-A) := by
  let S := (Finset.Icc 1 (⌊max A₀ 0⌋₊ + 1)).filter Odd
  let M : ℝ := (⌊max A₀ 0⌋₊ + 1 : ℕ); let B : ℝ := 4 + M ^ 2
  let d : ℕ := ⌈(12 * S.card : ℝ) + max A 0⌉₊; have : 0 < B := by positivity
  refine ⟨Real.exp (6 * A₀ ^ 2 + 2) * (B ^ (6 * S.card) * (d.factorial : ℝ)), by positivity,
    fun μ hre ↦ ?_⟩
  have hr := spectralNorm_nonneg μ; have h1r : 1 ≤ 1 + spectralNorm μ := by linarith
  have h1r_pos : 0 < 1 + spectralNorm μ := by linarith
  have hexp : ‖Complex.exp (∑ j : Fin 3, μ j ^ 2)‖ ≤
      Real.exp (6 * A₀ ^ 2 + 2) * Real.exp (-(1 + spectralNorm μ)) := by
    rw [Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hre_sq : ∀ z : ℂ, (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := fun z ↦ by
      rw [sq, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]; ring
    have hexp_re : (∑ j : Fin 3, μ j ^ 2).re ≤ 6 * A₀ ^ 2 - spectralNormSq μ := by
      rw [Complex.re_sum, spectralNormSq_def]
      simp_rw [hre_sq, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum : ∑ j : Fin 3, (μ j).re ^ 2 ≤ 3 * A₀ ^ 2 := by
        simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
          show (μ j).re ^ 2 ≤ A₀ ^ 2 by nlinarith [abs_le.mp (hre j)]
      linarith
    have hsq := (spectralNorm_sq μ).symm; nlinarith [sq_nonneg (spectralNorm μ - 1 / 2)]
  have hpair : ∀ (i j : Fin 3) (k : ℕ), k ∈ S →
      ‖(μ i - μ j) ^ 2 - (k : ℂ) ^ 2‖ ≤ B * (1 + spectralNorm μ) ^ 2 := fun i j k hk ↦ by
    have hk_le : (k : ℝ) ≤ M := by
      dsimp only [M]; exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    have hsub : ‖μ i - μ j‖ ≤ 2 * spectralNorm μ := (norm_sub_le _ _).trans
      (by linarith [norm_apply_le_spectralNorm μ i, norm_apply_le_spectralNorm μ j])
    calc ‖(μ i - μ j) ^ 2 - (k : ℂ) ^ 2‖ ≤ ‖(μ i - μ j) ^ 2‖ + ‖(k : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = ‖μ i - μ j‖ ^ 2 + (k : ℝ) ^ 2 := by rw [norm_pow, norm_pow, Complex.norm_natCast]
      _ ≤ (2 * spectralNorm μ) ^ 2 + M ^ 2 := by nlinarith [norm_nonneg (μ i - μ j)]
      _ ≤ B * (1 + spectralNorm μ) ^ 2 := by dsimp only [B]; nlinarith
  have hpoly : ‖(∏ k ∈ S, ((μ 0 - μ 1) ^ 2 - (k : ℂ) ^ 2) * ((μ 0 - μ 2) ^ 2 - (k : ℂ) ^ 2) *
      ((μ 1 - μ 2) ^ 2 - (k : ℂ) ^ 2)) ^ 2‖ ≤
      B ^ (6 * S.card) * (1 + spectralNorm μ) ^ (12 * S.card) := by
    rw [norm_pow, norm_prod]; set M₁ : ℝ := B * (1 + spectralNorm μ) ^ 2
    have hprod : ∏ k ∈ S, ‖((μ 0 - μ 1) ^ 2 - (k : ℂ) ^ 2) * ((μ 0 - μ 2) ^ 2 - (k : ℂ) ^ 2) *
        ((μ 1 - μ 2) ^ 2 - (k : ℂ) ^ 2)‖ ≤ M₁ ^ (3 * S.card) :=
      (Finset.prod_le_prod₀ (g := fun _ ↦ M₁ ^ 3) (fun _ _ ↦ norm_nonneg _) fun k hk ↦ by
        rw [norm_mul, norm_mul, pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (hpair 0 1 k hk) (hpair 0 2 k hk) (norm_nonneg _)
          (by positivity)) (hpair 1 2 k hk) (norm_nonneg _) (by positivity)).trans_eq
        (by rw [Finset.prod_const, ← pow_mul])
    exact (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hprod 2).trans_eq
      (by dsimp only [M₁]; rw [← pow_mul, mul_pow, ← pow_mul]; ring)
  have hfac : (1 + spectralNorm μ) ^ (12 * S.card) * Real.exp (-(1 + spectralNorm μ)) ≤
      (d.factorial : ℝ) * (1 + spectralNorm μ) ^ (-A) := by
    have hpow : (1 + spectralNorm μ) ^ ((12 * S.card : ℝ) + A) ≤ (1 + spectralNorm μ) ^ d := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1r
        (by linarith [le_max_left A 0, Nat.le_ceil ((12 * S.card : ℝ) + max A 0)])
    have hpow' : (1 + spectralNorm μ) ^ d * Real.exp (-(1 + spectralNorm μ)) ≤
        (d.factorial : ℝ) := by
      have hle := Real.pow_div_factorial_le_exp (1 + spectralNorm μ) h1r_pos.le d
      have hpos_e := Real.exp_pos (1 + spectralNorm μ)
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))] at hle; rw [Real.exp_neg]
      exact (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos_e.le)).trans_eq
        (by field_simp [hpos_e.ne'])
    rw [show (1 + spectralNorm μ) ^ (12 * S.card) =
        (1 + spectralNorm μ) ^ ((12 * S.card : ℝ) + A) * (1 + spectralNorm μ) ^ (-A) by
          rw [← Real.rpow_add h1r_pos, add_neg_cancel_right, ← Real.rpow_natCast, Nat.cast_mul,
            Nat.cast_ofNat], mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans
      hpow') (Real.rpow_nonneg h1r_pos.le _)
  rw [canonicalTestFunction_def, norm_mul]
  exact (mul_le_mul hexp hpoly (norm_nonneg _) (by positivity)).trans <|
    (by ring : _ = Real.exp (6 * A₀ ^ 2 + 2) * B ^ (6 * S.card) *
      ((1 + spectralNorm μ) ^ (12 * S.card) * Real.exp (-(1 + spectralNorm μ)))).le.trans <|
      (mul_le_mul_of_nonneg_left hfac (by positivity)).trans_eq (by ring)

/-- For every $A_0 > 0$, `PaperLib.AutomorphicForm.canonicalTestFunction A₀` belongs to
$\widetilde{\mathcal{H}}(A_0)$. -/
theorem isAdmissibleTestFunction_canonicalTestFunction {A₀ : ℝ} (hA₀ : 0 < A₀) :
    IsAdmissibleTestFunction A₀ (canonicalTestFunction A₀) := by
  rw [isAdmissibleTestFunction_def]
  refine ⟨hA₀, fun σ μ _ ↦ canonicalTestFunction_weyl A₀ σ μ,
    fun p _ ↦ canonicalTestFunction_analytic A₀ p,
    fun A _ ↦ let ⟨C, hC, hb⟩ := canonicalTestFunction_decay (A₀ := A₀) A
      ⟨C, hC, fun μ _ hre ↦ hb μ hre⟩, fun μ _ i j hij n hn hna heq ↦ ?_⟩
  rw [canonicalTestFunction_def]; set k : ℕ := n.natAbs
  have hk_odd : Odd k := Int.odd_iff.mp hn |> fun h ↦ Nat.odd_iff.mpr (by omega)
  have hk_pos : 1 ≤ k := by rcases hk_odd with ⟨m, hm⟩; omega
  have hk_le : k ≤ ⌊max A₀ 0⌋₊ + 1 := by
    have hkr : (k : ℝ) ≤ max A₀ 0 :=
      (by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl : (k : ℝ) = |(n : ℝ)|) ▸
        hna.trans (le_max_left A₀ 0)
    exact le_of_lt (Nat.cast_lt.mp (by push_cast; exact hkr.trans_lt (Nat.lt_floor_add_one _)))
  have hksq : (k : ℂ) ^ 2 = (n : ℂ) ^ 2 := by exact_mod_cast (by simp [k] : (k : ℤ) ^ 2 = n ^ 2)
  have hfac0 : ((μ 0 - μ 1) ^ 2 - (k : ℂ) ^ 2) * ((μ 0 - μ 2) ^ 2 - (k : ℂ) ^ 2) *
      ((μ 1 - μ 2) ^ 2 - (k : ℂ) ^ 2) = 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij heq
    all_goals first | exact absurd hij (by decide) | simp [heq, hksq]
  rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk_odd⟩)
    hfac0, zero_pow (by norm_num), mul_zero]

/-- For every $A_0 \in \mathbb{R}$, `PaperLib.AutomorphicForm.canonicalTestFunction A₀` is real and
nonnegative on the unitary automorphic spectrum. -/
theorem isNonnegOnSpectrum_canonicalTestFunction (A₀ : ℝ) :
    IsNonnegOnSpectrum (canonicalTestFunction A₀) := by
  rw [isNonnegOnSpectrum_def]; intro μ hμ; rw [canonicalTestFunction_def]
  have hsum_im : (∑ j : Fin 3, μ j ^ 2).im = 0 := by
    have hlw := laplaceWeight_im_eq_zero hμ
    rw [laplaceWeight_def, Complex.sub_im, Complex.im_ofNat] at hlw; linarith
  have hexp_im : (Complex.exp (∑ j : Fin 3, μ j ^ 2)).im = 0 := by
    rw [Complex.exp_im, hsum_im, Real.sin_zero, mul_zero]
  have hexp_re : 0 < (Complex.exp (∑ j : Fin 3, μ j ^ 2)).re := by
    rw [Complex.exp_re, hsum_im, Real.cos_zero, mul_one]; exact Real.exp_pos _
  set P : ℂ := ∏ k ∈ (Finset.Icc 1 (⌊max A₀ 0⌋₊ + 1)).filter Odd,
    ((μ 0 - μ 1) ^ 2 - (k : ℂ) ^ 2) * ((μ 0 - μ 2) ^ 2 - (k : ℂ) ^ 2) *
      ((μ 1 - μ 2) ^ 2 - (k : ℂ) ^ 2)
  have hP_im : P.im = 0 := Complex.conj_eq_iff_im.mp <| by
    rw [map_prod]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hstep := pairSqProd_eq_of_multiset_eq (t := (k : ℂ) ^ 2)
      ((isAutomorphicSpectrumParam_def μ).mp hμ).2.1.symm
    simp only [map_mul, map_sub, map_pow, Complex.conj_natCast]
    simpa only [Complex.star_def,
      show (-conj (μ 0) - -conj (μ 1)) ^ 2 = (conj (μ 0) - conj (μ 1)) ^ 2 by ring,
      show (-conj (μ 0) - -conj (μ 2)) ^ 2 = (conj (μ 0) - conj (μ 2)) ^ 2 by ring,
      show (-conj (μ 1) - -conj (μ 2)) ^ 2 = (conj (μ 1) - conj (μ 2)) ^ 2 by ring] using hstep
  have hP2_im : (P ^ 2).im = 0 := by rw [sq, Complex.mul_im, hP_im]; ring
  have hP2_re : 0 ≤ (P ^ 2).re := by rw [sq, Complex.mul_re, hP_im]; nlinarith
  refine ⟨by rw [Complex.mul_im, hexp_im, hP2_im]; ring, ?_⟩
  rw [Complex.mul_re, hexp_im, hP2_im, mul_zero, sub_zero]; exact mul_nonneg hexp_re.le hP2_re

private noncomputable def canonicalTestFunctionReal (A₀ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-(t₁ ^ 2 + t₂ ^ 2 + (t₁ + t₂) ^ 2)) * (∏ k ∈ (Finset.Icc 1 (⌊max A₀ 0⌋₊ + 1)).filter
    Odd, (-((t₁ - t₂) ^ 2 + (k : ℝ) ^ 2)) * (-((2 * t₁ + t₂) ^ 2 + (k : ℝ) ^ 2)) *
      (-((t₁ + 2 * t₂) ^ 2 + (k : ℝ) ^ 2))) ^ 2

private lemma canonicalTestFunction_temperedParam (A₀ t₁ t₂ : ℝ) :
    canonicalTestFunction A₀ (temperedParam t₁ t₂) =
      (canonicalTestFunctionReal A₀ t₁ t₂ : ℂ) := by
  rw [canonicalTestFunction_def, canonicalTestFunctionReal, temperedParam_def]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow,
    Complex.ofReal_prod]; congr 1
  · congr 1; push_cast
    linear_combination ((t₁ : ℂ) ^ 2 + (t₂ : ℂ) ^ 2 + ((t₁ : ℂ) + (t₂ : ℂ)) ^ 2) * Complex.I_sq
  · congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; push_cast
    rw [show ((t₁ : ℂ) * Complex.I - (t₂ : ℂ) * Complex.I) ^ 2 - (k : ℂ) ^ 2 =
        -(((t₁ : ℂ) - (t₂ : ℂ)) ^ 2 + (k : ℂ) ^ 2) by
          linear_combination ((t₁ : ℂ) - (t₂ : ℂ)) ^ 2 * Complex.I_sq,
      show ((t₁ : ℂ) * Complex.I - (-(t₁ + t₂) : ℂ) * Complex.I) ^ 2 - (k : ℂ) ^ 2 =
        -((2 * (t₁ : ℂ) + (t₂ : ℂ)) ^ 2 + (k : ℂ) ^ 2) by
          linear_combination (2 * (t₁ : ℂ) + (t₂ : ℂ)) ^ 2 * Complex.I_sq,
      show ((t₂ : ℂ) * Complex.I - (-(t₁ + t₂) : ℂ) * Complex.I) ^ 2 - (k : ℂ) ^ 2 =
        -(((t₁ : ℂ) + 2 * (t₂ : ℂ)) ^ 2 + (k : ℂ) ^ 2) by
          linear_combination ((t₁ : ℂ) + 2 * (t₂ : ℂ)) ^ 2 * Complex.I_sq]

private lemma canonicalTestFunctionReal_pos (A₀ t₁ t₂ : ℝ) :
    0 < canonicalTestFunctionReal A₀ t₁ t₂ := by
  rw [canonicalTestFunctionReal]
  refine mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  exact mul_ne_zero (mul_ne_zero (by nlinarith) (by nlinarith)) (by nlinarith)

/-- Positivity witness for `PaperLib.AutomorphicForm.temperedSpectralMeasureDensity` at $(1, 0)$. -/
private theorem temperedSpectralMeasureDensity_pos_witness :
    0 < temperedSpectralMeasureDensity 1 0 := by
  rw [temperedSpectralMeasureDensity_def]; have hpi : 0 < Real.pi / 2 := by positivity
  have ht : ∀ y : ℝ, 0 < y → 0 < Real.tanh (Real.pi / 2 * y) := fun y hy ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsh : 0 < Real.sinh (Real.pi / 2 * y) := by
      rw [Real.sinh_eq]
      linarith [Real.exp_lt_exp.mpr (show -(Real.pi / 2 * y) < Real.pi / 2 * y by nlinarith)]
    exact div_pos hsh (Real.cosh_pos _)
  have h1 := ht (1 - 0) (by norm_num); have h2 := ht (2 * 1 + 0) (by norm_num)
  have h3 := ht (1 + 2 * 0) (by norm_num); positivity

/-- For every $A_0 > 0$, the diagonal spectral integral of
`PaperLib.AutomorphicForm.canonicalTestFunction A₀` is real and strictly positive. -/
theorem spectralIntegral_canonicalTestFunction_pos {A₀ : ℝ} (hA₀ : 0 < A₀) :
    (spectralIntegral (canonicalTestFunction A₀)).im = 0 ∧
      0 < (spectralIntegral (canonicalTestFunction A₀)).re := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    canonicalTestFunctionReal A₀ p.1 p.2 * temperedSpectralMeasureDensity p.1 p.2
  have hg_cont : Continuous g := by
    have hc1 : Continuous (fun p : ℝ × ℝ ↦ canonicalTestFunctionReal A₀ p.1 p.2) := by
      dsimp only [canonicalTestFunctionReal]; fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ temperedSpectralMeasureDensity p.1 p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ temperedSpectralMeasureDensity p.1 p.2) = fun p ↦
          ((p.1 - p.2) * Real.tanh (Real.pi / 2 * (p.1 - p.2))) *
            ((2 * p.1 + p.2) * Real.tanh (Real.pi / 2 * (2 * p.1 + p.2))) *
            ((p.1 + 2 * p.2) * Real.tanh (Real.pi / 2 * (p.1 + 2 * p.2))) from
        funext fun p ↦ temperedSpectralMeasureDensity_def p.1 p.2]
      simp_rw [Real.tanh_eq_sinh_div_cosh]; fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')
    exact hc1.mul hc2
  have hg_nonneg : 0 ≤ g := fun p ↦ mul_nonneg (canonicalTestFunctionReal_pos A₀ p.1 p.2).le
    (temperedSpectralMeasureDensity_nonneg p.1 p.2)
  have hg_int : Integrable g (volume : Measure (ℝ × ℝ)) := by
    obtain ⟨C, hC, hdec⟩ := canonicalTestFunction_decay (A₀ := A₀) 7
    refine ((integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul (27 * C)).mono'
      hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nonneg p)]; set r : ℝ := spectralNorm (temperedParam p.1 p.2)
    have hr := spectralNorm_nonneg (temperedParam p.1 p.2)
    have ht1 : |p.1| ≤ r := (by simp [temperedParam_def] : |p.1| = ‖temperedParam p.1 p.2 0‖) ▸
      norm_apply_le_spectralNorm (temperedParam p.1 p.2) 0
    have ht2 : |p.2| ≤ r := (by simp [temperedParam_def] : |p.2| = ‖temperedParam p.1 p.2 1‖) ▸
      norm_apply_le_spectralNorm (temperedParam p.1 p.2) 1
    have hcf : canonicalTestFunctionReal A₀ p.1 p.2 ≤ C * (1 + r) ^ (-(7 : ℝ)) := by
      have hb := hdec (temperedParam p.1 p.2) fun _ ↦ by
        rw [re_temperedParam_eq_zero, abs_zero]; exact hA₀.le
      rwa [canonicalTestFunction_temperedParam, Complex.norm_real,
        Real.norm_of_nonneg (canonicalTestFunctionReal_pos A₀ p.1 p.2).le] at hb
    have hdens : temperedSpectralMeasureDensity p.1 p.2 ≤ 27 * (1 + r) ^ (3 : ℝ) := by
      rw [temperedSpectralMeasureDensity_def]
      have h1 : |p.1 - p.2| ≤ 3 * (1 + r) := by linarith [abs_sub p.1 p.2]
      have h2 : |2 * p.1 + p.2| ≤ 3 * (1 + r) := by
        have h := abs_add_le (2 * p.1) p.2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h; linarith
      have h3 : |p.1 + 2 * p.2| ≤ 3 * (1 + r) := by
        have h := abs_add_le p.1 (2 * p.2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h; linarith
      exact (mul_le_mul (mul_le_mul ((mul_tanh_bounds _).2.trans h1)
        ((mul_tanh_bounds _).2.trans h2) (mul_tanh_bounds _).1 (by positivity))
        ((mul_tanh_bounds _).2.trans h3) (mul_tanh_bounds _).1 (by positivity)).trans_eq
        (by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring)
    have hinv : (1 + r) ^ (-(4 : ℝ)) ≤ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ := by
      have ha : 1 + p.1 ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [sq_abs p.1, abs_nonneg p.1]
      have hb : 1 + p.2 ^ 2 ≤ (1 + r) ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
      rw [Real.rpow_neg (by positivity), ← mul_inv]
      exact inv_anti₀ (by positivity) ((mul_le_mul ha hb (by positivity) (by positivity)).trans_eq
        (by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring))
    calc g p ≤ (C * (1 + r) ^ (-(7 : ℝ))) * (27 * (1 + r) ^ (3 : ℝ)) :=
          mul_le_mul hcf hdens (temperedSpectralMeasureDensity_nonneg p.1 p.2) (by positivity)
      _ = (27 * C) * (1 + r) ^ (-(4 : ℝ)) := by
          rw [show (C * (1 + r) ^ (-(7 : ℝ))) * (27 * (1 + r) ^ (3 : ℝ)) =
            (27 * C) * ((1 + r) ^ (-(7 : ℝ)) * (1 + r) ^ (3 : ℝ)) by ring,
            ← Real.rpow_add (by positivity)]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
  have hg_pos : 0 < ∫ p : ℝ × ℝ, g p := integral_pos_of_integrable_nonneg_ne_zero (x := (1, 0))
    hg_cont hg_int hg_nonneg
    (mul_pos (canonicalTestFunctionReal_pos A₀ 1 0) temperedSpectralMeasureDensity_pos_witness).ne'
  have hcast : spectralIntegral (canonicalTestFunction A₀) =
      (((1 / (192 * Real.pi ^ 5)) * ∫ p : ℝ × ℝ, g p : ℝ) : ℂ) := by
    rw [spectralIntegral_def, show (fun p : ℝ × ℝ ↦ canonicalTestFunction A₀ (temperedParam p.1 p.2)
        * (temperedSpectralMeasureDensity p.1 p.2 : ℂ)) = fun p ↦ RCLike.ofReal (K := ℂ) (g p) by
      ext p; simp [g, canonicalTestFunction_temperedParam], integral_ofReal]; push_cast; rfl
  rw [hcast, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, mul_pos (by positivity) hg_pos⟩

/-- For every $A_0 > 0$, there exists an admissible, spectrum-nonnegative test function in
$\widetilde{\mathcal{H}}(A_0)$ whose diagonal spectral integral $H_h$ is real and positive. -/
theorem exists_admissible_nonneg_testFunction_pos_integral {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∃ h : (Fin 3 → ℂ) → ℂ, IsAdmissibleTestFunction A₀ h ∧ IsNonnegOnSpectrum h ∧
      (spectralIntegral h).im = 0 ∧ 0 < (spectralIntegral h).re :=
  ⟨canonicalTestFunction A₀, isAdmissibleTestFunction_canonicalTestFunction hA₀,
    isNonnegOnSpectrum_canonicalTestFunction A₀, spectralIntegral_canonicalTestFunction_pos hA₀⟩

/-- Concrete prime-index witness: $P_3 = [\mathrm{SL}_3(\mathbb{Z}) : \Gamma_0^{(3)}(3)] = 13$. -/
theorem indexPN_three : indexPN 3 = 13 := by
  rw [indexPN_prime (by decide : Nat.Prime 3)]; norm_num

/-- Non-vacuity witness: the identity matrix lies in $\Gamma_0^{(3)}(N)$ for every $N$. -/
theorem one_mem_Gamma0Three (N : ℕ) :
    (1 : Matrix.SpecialLinearGroup (Fin 3) ℤ) ∈ Gamma0Three N := (Gamma0Three N).one_mem

/-- Separation witness: for every $N \ge 2$, $\Gamma_0^{(3)}(N)$ is a proper subgroup of
$\mathrm{SL}_3(\mathbb{Z})$. -/
theorem exists_not_mem_Gamma0Three {N : ℕ} (hN : 2 ≤ N) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 3) ℤ, g ∉ Gamma0Three N := by
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 2 => -1 | 1, 1 => 1 | 2, 0 => 1 | _, _ => 0
  let g : Matrix.SpecialLinearGroup (Fin 3) ℤ := ⟨M, by simp [M, Matrix.det_fin_three]⟩
  refine ⟨g, fun hmem ↦ ?_⟩; rw [mem_Gamma0Three_iff] at hmem
  have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one (by simpa [g, M] using hmem.1); omega

/-- Tempered witness in `PaperLib.AutomorphicForm.IsAutomorphicSpectrumParam`: $\mu = (0, 0, 0)$. -/
theorem isAutomorphicSpectrumParam_zero : IsAutomorphicSpectrumParam (0 : Fin 3 → ℂ) := by
  refine ⟨by simp [inSpectralPlane_iff], by simp, fun j ↦ ?_⟩; simp [theta3_def]; norm_num

/-- Non-tempered witness in `PaperLib.AutomorphicForm.IsAutomorphicSpectrumParam`:
$\mu = (1/4, -1/4, 0)$. -/
private theorem isAutomorphicSpectrumParam_nonTempered_witness :
    IsAutomorphicSpectrumParam ![(1 / 4 : ℂ), -(1 / 4 : ℂ), 0] := by
  refine ⟨by simp [inSpectralPlane_iff], ?_, fun j ↦ ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.star_def, map_div₀, map_one, map_ofNat, map_neg, map_zero, neg_neg,
      neg_zero]
    exact Multiset.cons_swap _ _ _
  · fin_cases j <;> simp [theta3_def] <;> norm_num

/-- Separation witness outside `PaperLib.AutomorphicForm.IsAutomorphicSpectrumParam`:
$\mu = (1, -1, 0)$. -/
private theorem not_isAutomorphicSpectrumParam_witness :
    ¬ IsAutomorphicSpectrumParam ![(1 : ℂ), -1, 0] := by
  intro h; have h0 := h.2.2 0; simp [theta3_def] at h0; norm_num at h0

end CanonicalTestFunction

end PaperLib.AutomorphicForm
