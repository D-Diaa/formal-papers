module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.FunctionFieldBridge

import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.QExpansion
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Divisor
import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Tower
import TauCeti.Analysis.Complex.Fuchsian.Cusp.WidthRatio
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized

/-!
# Torsion-Freeness, Cusp Regularity, and Base Modular Forms for `Γ ≤ Γ(3)`

For every finite-index subgroup `Γ ≤ CongruenceSubgroup.Gamma 3`, this module establishes:
1. Torsion-freeness of the action of `Γ` on the upper half-plane, `-1 ∉ Γ`, and cusp regularity
   (`g * (-T^m) * g⁻¹ ∉ Γ`), so every interior stabilizer in `Γ.map sl2zToPSL2R` is trivial.
2. Exact identification of cusp widths `cuspWidth Γ C = localMultiplicity (jMapToSphere Γ)
   (ofCusp C)` with normalized cusp data and strict periodicity of translates `f ∣[k] g`.
3. A nonzero weight-1 modular form on `CongruenceSubgroup.Gamma 3` via `normalizedCharE1MF` for an
   odd primitive Dirichlet character modulo `3`, yielding nonzero base modular forms
   `baseForm Γ hΓ hk` in every positive integer weight `k ≥ 1`.
-/

public noncomputable section

open scoped MatrixGroups ModularForm Topology Manifold Real
open Matrix Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup OnePoint UpperHalfPlane
open Filter Set Subgroup Subgroup.CompactifiedQuotient
open TauCeti TauCeti.RiemannSurface TauCeti.Fuchsian TauCeti.Subgroup.CuspDatum

open ModularForm

namespace PaperLib.VectorValuedModular

private instance compactSpace_compactifiedQuotient_gammaThree
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    CompactSpace (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
  Γ.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-! ### 1. Torsion-Freeness and Cusp Regularity of `CongruenceSubgroup.Gamma 3` -/

private lemma sl2z_det_eq_one (γ : SL(2, ℤ)) :
    γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact γ.prop

private lemma trace_sub_two_dvd_nine_of_mem_gamma3 {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 3) :
    (9 : ℤ) ∣ (γ 0 0 + γ 1 1 - 2) := by
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  rcases hγ with ⟨ha, hb, hc, hd⟩
  have h3a : (3 : ℤ) ∣ (γ 0 0 - 1) := by
    have : ((γ 0 0 - 1 : ℤ) : ZMod 3) = 0 := by push_cast; rw [ha, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
  have h3d : (3 : ℤ) ∣ (γ 1 1 - 1) := by
    have : ((γ 1 1 - 1 : ℤ) : ZMod 3) = 0 := by push_cast; rw [hd, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
  have h3b : (3 : ℤ) ∣ γ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hb
  have h3c : (3 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc
  rcases h3a with ⟨a', ha'⟩
  rcases h3d with ⟨d', hd'⟩
  rcases h3b with ⟨b', hb'⟩
  rcases h3c with ⟨c', hc'⟩
  have hdet := sl2z_det_eq_one γ
  have ha0 : γ 0 0 = 1 + 3 * a' := by linarith
  have hd0 : γ 1 1 = 1 + 3 * d' := by linarith
  rw [ha0, hd0, hb', hc'] at hdet
  refine ⟨b' * c' - a' * d', ?_⟩
  rw [ha0, hd0]
  linarith

/-- `-1` does not belong to `CongruenceSubgroup.Gamma 3`. -/
theorem neg_one_notMem_gamma3 : (-1 : SL(2, ℤ)) ∉ CongruenceSubgroup.Gamma 3 := by
  intro h
  have hdvd := trace_sub_two_dvd_nine_of_mem_gamma3 h
  have h00 : ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1 := by decide
  have h11 : ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1 := by decide
  rw [h00, h11] at hdvd
  omega

/-- No conjugate of `-T ^ m` lies in `CongruenceSubgroup.Gamma 3`; hence every cusp of every
subgroup `Γ ≤ Γ(3)` is regular. -/
theorem neg_T_zpow_conj_notMem_gamma3 (g : SL(2, ℤ)) (m : ℤ) :
    g * (-ModularGroup.T ^ m) * g⁻¹ ∉ CongruenceSubgroup.Gamma 3 := by
  intro hmem
  have hdvd := trace_sub_two_dvd_nine_of_mem_gamma3 hmem
  let A : Matrix (Fin 2) (Fin 2) ℤ := g.1
  let B : Matrix (Fin 2) (Fin 2) ℤ := (-ModularGroup.T ^ m : SL(2, ℤ)).1
  let C : Matrix (Fin 2) (Fin 2) ℤ := (g⁻¹ : SL(2, ℤ)).1
  have hCA : C * A = 1 := by
    change g.1.adjugate * g.1 = 1
    rw [Matrix.adjugate_mul, g.prop, one_smul]
  have hABC : (g * (-ModularGroup.T ^ m) * g⁻¹ : SL(2, ℤ)).1 = A * B * C := rfl
  have htr_mat : Matrix.trace (A * B * C) = Matrix.trace B := by
    rw [Matrix.trace_mul_cycle, mul_assoc, ← mul_assoc C A B, hCA, one_mul]
  have hB : B = !![-1, -m; 0, -1] := by
    change -((ModularGroup.T ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have htr : (g * (-ModularGroup.T ^ m) * g⁻¹ : SL(2, ℤ)) 0 0 +
      (g * (-ModularGroup.T ^ m) * g⁻¹ : SL(2, ℤ)) 1 1 = -2 := by
    have h1 := htr_mat
    rw [← hABC, Matrix.trace_fin_two, hB, Matrix.trace_fin_two] at h1
    simpa using h1
  rw [htr] at hdvd
  omega

/-- Every element of `CongruenceSubgroup.Gamma 3` fixing a point of `ℍ` is the identity. -/
theorem gamma3_eq_one_of_smul_eq {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 3)
    {τ : ℍ} (hfix : γ • τ = τ) : γ = 1 := by
  have hcoe := congrArg UpperHalfPlane.coe hfix
  rw [UpperHalfPlane.specialLinearGroup_apply] at hcoe
  have hden : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
  have hquad : (γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ) =
      (τ : ℂ) * ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
    have h1 := (div_eq_iff hden).mp hcoe
    simpa [UpperHalfPlane.num, UpperHalfPlane.denom, mul_comm] using h1
  have him_eq : ((γ 0 0 : ℝ) - (γ 1 1 : ℝ) - 2 * (γ 1 0 : ℝ) * τ.re) * τ.im = 0 := by
    have h := congrArg Complex.im hquad
    simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
    linarith
  have hre_eq : (γ 0 0 : ℝ) * τ.re + (γ 0 1 : ℝ) =
      (γ 1 0 : ℝ) * (τ.re ^ 2 - τ.im ^ 2) + (γ 1 1 : ℝ) * τ.re := by
    have h := congrArg Complex.re hquad
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
    nlinarith
  have hlin_re : (γ 0 0 : ℝ) - (γ 1 1 : ℝ) = 2 * (γ 1 0 : ℝ) * τ.re := by
    have hy : τ.im ≠ 0 := ne_of_gt τ.im_pos
    exact sub_eq_zero.mp ((mul_eq_zero.mp him_eq).resolve_right hy)
  have hc0 : γ 1 0 = 0 := by
    by_contra hc
    have hdet : (γ 0 0 : ℝ) * (γ 1 1 : ℝ) - (γ 0 1 : ℝ) * (γ 1 0 : ℝ) = 1 := by
      exact_mod_cast sl2z_det_eq_one γ
    have h4c : 4 * (γ 1 0 : ℝ) * ((γ 0 0 : ℝ) * τ.re + (γ 0 1 : ℝ)) =
        4 * (γ 1 0 : ℝ) * ((γ 1 0 : ℝ) * (τ.re ^ 2 - τ.im ^ 2) + (γ 1 1 : ℝ) * τ.re) :=
      congrArg (fun x ↦ 4 * (γ 1 0 : ℝ) * x) hre_eq
    have hdisc :
        ((γ 0 0 : ℝ) + (γ 1 1 : ℝ)) ^ 2 - 4 + 4 * ((γ 1 0 : ℝ) * τ.im) ^ 2 = 0 := by
      have hsq : ((γ 0 0 : ℝ) - (γ 1 1 : ℝ)) ^ 2 = (2 * (γ 1 0 : ℝ) * τ.re) ^ 2 :=
        congrArg (· ^ 2) hlin_re
      nlinarith [hsq, h4c, hdet, hlin_re]
    have hpos : 0 < 4 * ((γ 1 0 : ℝ) * τ.im) ^ 2 := by
      have hcR : (γ 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
      positivity
    have hlt_int : (γ 0 0 + γ 1 1) ^ 2 < 4 := by
      exact_mod_cast (by linarith : ((γ 0 0 : ℝ) + (γ 1 1 : ℝ)) ^ 2 < 4)
    have hdvd := trace_sub_two_dvd_nine_of_mem_gamma3 hγ
    have htr_bounds : -2 < γ 0 0 + γ 1 1 ∧ γ 0 0 + γ 1 1 < 2 := by
      constructor <;> nlinarith
    omega
  have hmem := (CongruenceSubgroup.Gamma_mem (N := 3)).mp hγ
  have had : γ 0 0 * γ 1 1 = 1 := by
    have hdet := sl2z_det_eq_one γ
    rw [hc0, mul_zero, sub_zero] at hdet
    exact hdet
  have ha_eq_d : γ 0 0 = γ 1 1 := by
    have hcR : (γ 1 0 : ℝ) = 0 := by exact_mod_cast hc0
    rw [hcR] at hlin_re
    exact_mod_cast (by linarith : (γ 0 0 : ℝ) = (γ 1 1 : ℝ))
  have ha1 : γ 0 0 = 1 := by
    rw [← ha_eq_d] at had
    rcases mul_self_eq_one_iff.mp had with h1 | hneg
    · exact h1
    · exfalso
      have h3a := hmem.1
      rw [hneg] at h3a
      exact (by decide : ((-1 : ℤ) : ZMod 3) ≠ 1) h3a
  have hd1 : γ 1 1 = 1 := ha_eq_d.symm.trans ha1
  have hb0 : γ 0 1 = 0 := by
    have hcR : (γ 1 0 : ℝ) = 0 := by exact_mod_cast hc0
    have haR : (γ 0 0 : ℝ) = 1 := by exact_mod_cast ha1
    have hdR : (γ 1 1 : ℝ) = 1 := by exact_mod_cast hd1
    rw [hcR, haR, hdR] at hre_eq
    exact_mod_cast (by linarith : (γ 0 1 : ℝ) = 0)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, hd1]

/-- For every `Γ ≤ CongruenceSubgroup.Gamma 3`, the projective stabilizer of every `τ ∈ ℍ` in
`Γ.map sl2zToPSL2R` is trivial. -/
theorem stabilizer_map_sl2zToPSL2R_eq_bot {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (τ : ℍ) :
    MulAction.stabilizer (Γ.map sl2zToPSL2R) τ = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  rintro ⟨g, hg⟩ hfix
  rcases hg with ⟨γ, hγ, rfl⟩
  apply Subtype.ext
  have hfix' : γ • τ = τ := by
    have h := MulAction.mem_stabilizer_iff.mp hfix
    simpa only [Subgroup.smul_def, UpperHalfPlane.sl2zToPSL2R_smul] using h
  change sl2zToPSL2R γ = 1
  rw [gamma3_eq_one_of_smul_eq (hΓ hγ) hfix', map_one]

/-- For every `Γ ≤ CongruenceSubgroup.Gamma 3` and `τ ∈ ℍ`, the stabilizer cardinality is `1`. -/
theorem natCard_stabilizer_map_sl2zToPSL2R_eq_one {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (τ : ℍ) :
    Nat.card (MulAction.stabilizer (Γ.map sl2zToPSL2R) τ) = 1 := by
  rw [stabilizer_map_sl2zToPSL2R_eq_bot hΓ τ]
  exact Nat.card_unique

/-! ### 2. Cusp Data, Widths, and Regular Periodicity for `Γ ≤ Γ(3)` -/

/-- The cusp width `w_C` of a cusp `C` of `X(Γ)` as a positive natural number, defined as the
local multiplicity of `jMapToSphere Γ` at `ofCusp C`. -/
def cuspWidth (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) : ℕ :=
  localMultiplicity (jMapToSphere Γ) (ofCusp C)

theorem cuspWidth_eq_localMultiplicity (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    cuspWidth Γ C = localMultiplicity (jMapToSphere Γ) (ofCusp C) := by rfl

theorem cuspWidth_pos (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (C : (Γ.map sl2zToPSL2R).CuspOrbit) :
    0 < cuspWidth Γ C :=
  localMultiplicity_pos (jMapToSphere Γ) (ofCusp C)

/-- The sum of cusp widths over all cusps of `X(Γ)` equals `Γ.withCenter.index`. -/
theorem sum_cuspWidth_eq_index_withCenter (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [Fintype (Γ.map sl2zToPSL2R).CuspOrbit] :
    ∑ C : (Γ.map sl2zToPSL2R).CuspOrbit, cuspWidth Γ C = Γ.withCenter.index := by
  classical
  let β := jMapToSphere Γ
  have hfib : (β.finite_fiber (∞ : OnePoint ℂ)).toFinset =
      Finset.univ.image (ofCusp (Γ := Γ.map sl2zToPSL2R)) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_image, Finset.mem_univ, true_and]
    cases x with
    | ofQuotient p =>
      induction p using Quotient.inductionOn with
      | _ τ =>
        simp only [β, jMapToSphere_ofQuotient, OnePoint.coe_ne_infty, false_iff, not_exists]
        intro C h
        cases h
    | ofCusp C =>
      exact ⟨fun _ ↦ ⟨C, rfl⟩, fun _ ↦ jMapToSphere_ofCusp Γ C⟩
  have hinj : Function.Injective (ofCusp (Γ := Γ.map sl2zToPSL2R)) := fun _ _ h ↦ by cases h; rfl
  have hdeg := RiemannSurface.degree_eq_fiber_sum β (∞ : OnePoint ℂ)
  rw [degree_jMapToSphere Γ, hfib, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] at hdeg
  exact hdeg.symm

/-- For any `g ∈ SL(2, ℤ)`, construct a level-one normalized cusp datum at `sl2zToPSL2R g • ∞`
with scaling `(sl2zToPSL2R g)⁻¹` and width `1`. -/
private def levelOneCuspDatum (g : SL(2, ℤ)) : psl2zToPSL2R.range.CuspDatum := by
  let gP : psl2zToPSL2R.range := ⟨sl2zToPSL2R g, g, psl2zToPSL2R_mk g⟩
  let D₀ := TauCeti.ModularGroup.cuspDatumInfty
  let gen : psl2zToPSL2R.range := gP * D₀.generator * gP⁻¹
  refine ⟨(gP : PSL(2, ℝ)) • (∞ : OnePoint ℝ), (gP : PSL(2, ℝ))⁻¹, gen, 1, zero_lt_one, ?_, ?_⟩
  · ext x
    simp only [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff]
    constructor
    · rintro ⟨n, rfl⟩
      have hgen_zpow : ((gen ^ n : psl2zToPSL2R.range) : PSL(2, ℝ)) =
          (gP : PSL(2, ℝ)) * ((D₀.generator ^ n : psl2zToPSL2R.range) : PSL(2, ℝ)) *
            (gP : PSL(2, ℝ))⁻¹ := by
        have h1 : gen ^ n = gP * D₀.generator ^ n * gP⁻¹ := by simp [gen, conj_zpow]
        rw [h1]; simp
      rw [Subgroup.smul_def, hgen_zpow, mul_smul, mul_smul, inv_smul_smul]
      have hfix : ((D₀.generator ^ n : psl2zToPSL2R.range) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞ := by
        have hmem : D₀.generator ^ n ∈ MulAction.stabilizer psl2zToPSL2R.range D₀.cusp := by
          rw [← D₀.zpowers_generator]
          exact Subgroup.zpow_mem_zpowers D₀.generator n
        simpa [D₀, Subgroup.smul_def] using MulAction.mem_stabilizer_iff.mp hmem
      rw [hfix]
    · intro hx
      have hx' : gP⁻¹ * x * gP ∈ MulAction.stabilizer psl2zToPSL2R.range D₀.cusp := by
        rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff]
        simpa [D₀, Subgroup.smul_def] using hx
      rw [← D₀.zpowers_generator, Subgroup.mem_zpowers_iff] at hx'
      rcases hx' with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 : gen ^ n = gP * D₀.generator ^ n * gP⁻¹ := by simp [gen, conj_zpow]
      rw [h1, hn]; group
  · simp only [gen, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    have hconj : (gP : PSL(2, ℝ))⁻¹ * ((gP : PSL(2, ℝ)) * (D₀.generator : PSL(2, ℝ)) *
        (gP : PSL(2, ℝ))⁻¹) * (gP : PSL(2, ℝ)) = (D₀.generator : PSL(2, ℝ)) := by group
    rw [hconj]
    simpa [D₀] using D₀.scaling_mul_generator_mul_inv

private lemma localMultiplicity_jMapToSphere_eq_compactifiedQuotientMap
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (x : (Γ.map sl2zToPSL2R).CompactifiedQuotient) :
    localMultiplicity (jMapToSphere Γ) x =
      localMultiplicity
        (compactifiedQuotientMap Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R) x := by
  let proj := compactifiedQuotientFiniteHolomorphicMap Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  let jF := TauCeti.ModularGroup.jFiniteHolomorphicMap
  have hcomp := localMultiplicity_comp jF proj x
  have hj_inj : Function.Injective jF := by
    intro a b hab
    apply TauCeti.ModularGroup.jBiholomorph.injective
    simpa [jF, TauCeti.ModularGroup.coe_jBiholomorph] using hab
  have hj_mult : localMultiplicity jF (proj x) = 1 := by
    have hdeg := RiemannSurface.degree_eq_fiber_sum jF (jF (proj x))
    have hfib : (jF.finite_fiber (jF (proj x))).toFinset = {proj x} := by
      ext y
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ hj_inj h, fun h ↦ h ▸ rfl⟩
    rw [hfib, Finset.sum_singleton] at hdeg
    have hj_deg : RiemannSurface.degree jF = 1 := by simp [jF]
    exact hdeg.symm.trans hj_deg
  have hfun : (jMapToSphere Γ : (Γ.map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) =
      (jF.comp proj : (Γ.map sl2zToPSL2R).CompactifiedQuotient → OnePoint ℂ) := by
    funext y
    rw [jMapToSphere_apply]
    simp [jF, proj, TauCeti.ModularGroup.coe_jBiholomorph]
  rw [hfun, hcomp, hj_mult, one_mul, coe_compactifiedQuotientFiniteHolomorphicMap]

/-- For every finite-index `Γ ≤ Γ(3)` and `g ∈ SL(2, ℤ)`, there exists a normalized cusp datum `D`
for `Γ.map sl2zToPSL2R` at `sl2zToPSL2R g • ∞` with scaling `(sl2zToPSL2R g)⁻¹`, width
`cuspWidth Γ (Γ.cuspOrbitOfSL2Z g)`, and such that `g * T ^ w * g⁻¹ ∈ Γ`. -/
theorem exists_cuspDatum_of_sl2z {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) (g : SL(2, ℤ)) :
    ∃ D : (Γ.map sl2zToPSL2R).CuspDatum,
      D.cusp = sl2zToPSL2R g • (∞ : OnePoint ℝ) ∧
      D.scaling = (sl2zToPSL2R g)⁻¹ ∧
      D.cuspOrbit = Γ.cuspOrbitOfSL2Z g ∧
      D.width = (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ) ∧
      g * ModularGroup.T ^ (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g)) * g⁻¹ ∈ Γ := by
  obtain ⟨D, hDcusp, hDscal⟩ := (Γ.isCuspPoint_map_sl2zToPSL2R_smul_infty g).exists_cuspDatum
    (σ := (sl2zToPSL2R g)⁻¹) (by rw [inv_smul_smul])
  have hDorb : D.cuspOrbit = Γ.cuspOrbitOfSL2Z g := Subtype.ext (by simp [hDcusp])
  let E := levelOneCuspDatum g
  have hσ : D.scaling = E.scaling := hDscal
  have hw_idx : widthIndex Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R D E hσ =
      cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) := by
    have h1 := localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex
      Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R D E hσ
    rw [cuspWidth, ← hDorb, localMultiplicity_jMapToSphere_eq_compactifiedQuotientMap, h1]
  have hDwidth : D.width = (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ) := by
    have h2 := width_eq_widthIndex_mul Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R D E hσ
    rw [hw_idx] at h2
    have hEw : E.width = 1 := rfl
    rw [hEw, mul_one] at h2
    exact h2
  rcases D.generator.2 with ⟨γ, hγΓ, hγ_eq⟩
  let w := cuspWidth Γ (Γ.cuspOrbitOfSL2Z g)
  have hconj_act : ∀ z : ℍ, (g⁻¹ * γ * g) • z = (ModularGroup.T ^ w) • z := fun z ↦ by
    have h1 : (sl2zToPSL2R g)⁻¹ * sl2zToPSL2R γ * sl2zToPSL2R g = upperRightHom (w : ℝ) := by
      have hc := D.scaling_mul_generator_mul_inv
      rw [hDscal, inv_inv, hDwidth, ← hγ_eq] at hc
      exact hc
    rw [← UpperHalfPlane.sl2zToPSL2R_smul, map_mul, map_mul, map_inv, h1,
      TauCeti.UpperHalfPlane.upperRightHom_smul]
    apply UpperHalfPlane.ext
    simpa [UpperHalfPlane.coe_vadd, add_comm] using
      (ModularGroup.coe_T_zpow_smul_eq z (n := (w : ℤ))).symm
  have hpm : g⁻¹ * γ * g = ModularGroup.T ^ w ∨ g⁻¹ * γ * g = -ModularGroup.T ^ w := by
    set M : SL(2, ℤ) := (g⁻¹ * γ * g) * (ModularGroup.T ^ w)⁻¹
    have hact : ∀ z : ℍ, M • z = z := fun z ↦ by
      dsimp only [M]
      rw [mul_smul (g⁻¹ * γ * g), hconj_act, ← mul_smul, mul_inv_cancel, one_smul]
    have hM_eq : ∀ z : ℍ, (M 0 0 : ℂ) * z + (M 0 1 : ℂ) =
        (z : ℂ) * ((M 1 0 : ℂ) * z + (M 1 1 : ℂ)) := fun z ↦ by
      have h := congrArg UpperHalfPlane.coe (hact z)
      rw [UpperHalfPlane.specialLinearGroup_apply] at h
      have hden : (M 1 0 : ℂ) * (z : ℂ) + (M 1 1 : ℂ) ≠ 0 := by
        simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero M z
      simpa [UpperHalfPlane.num, UpperHalfPlane.denom, mul_comm] using (div_eq_iff hden).mp h
    have h1 := hM_eq ⟨Complex.I, by simp⟩
    have h2 := hM_eq ⟨2 * Complex.I, by simp⟩
    have h1re := congrArg Complex.re h1
    have h1im := congrArg Complex.im h1
    have h2re := congrArg Complex.re h2
    have h2im := congrArg Complex.im h2
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, one_mul, sub_zero, add_zero, zero_add,
      Complex.re_ofNat, Complex.im_ofNat] at h1re h1im h2re h2im
    have hc0 : M 1 0 = 0 := by exact_mod_cast (by linarith : (M 1 0 : ℝ) = 0)
    have hb0 : M 0 1 = 0 := by exact_mod_cast (by linarith : (M 0 1 : ℝ) = 0)
    have had : M 0 0 = M 1 1 := by exact_mod_cast (by linarith : (M 0 0 : ℝ) = (M 1 1 : ℝ))
    have hdet : M 0 0 * M 1 1 = 1 := by
      have h := sl2z_det_eq_one M; rw [hb0, hc0] at h; linarith
    rw [← had] at hdet
    rcases mul_self_eq_one_iff.mp hdet with ha1 | haneg
    · left
      have hM1 : M = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, had.symm.trans ha1, hb0, hc0]
      exact mul_inv_eq_one.mp hM1
    · right
      have hMneg : M = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [haneg, had.symm.trans haneg, hb0, hc0]
      calc g⁻¹ * γ * g = M * ModularGroup.T ^ w := by simp [M]
        _ = (-1 : SL(2, ℤ)) * ModularGroup.T ^ w := by rw [hMneg]
        _ = -ModularGroup.T ^ w := by simp
  have hpos_eq : g⁻¹ * γ * g = ModularGroup.T ^ w := by
    rcases hpm with h1 | hneg
    · exact h1
    · exfalso
      have hγ_eq' : γ = g * (-ModularGroup.T ^ (w : ℤ)) * g⁻¹ := by
        calc γ = g * (g⁻¹ * γ * g) * g⁻¹ := by group
          _ = g * (-ModularGroup.T ^ (w : ℤ)) * g⁻¹ := by rw [hneg, zpow_natCast]
      rw [hγ_eq'] at hγΓ
      exact neg_T_zpow_conj_notMem_gamma3 g w (hΓ hγΓ)
  refine ⟨D, hDcusp, hDscal, hDorb, hDwidth, ?_⟩
  have : g * ModularGroup.T ^ w * g⁻¹ = γ := by rw [← hpos_eq]; group
  rw [this]
  exact hγΓ

/-- For `Γ ≤ Γ(3)` and `f : ModularForm (Γ.map (mapGL ℝ)) k`, the translate `(f : ℍ → ℂ) ∣[k] g`
is strictly `w`-periodic for `w = cuspWidth Γ (Γ.cuspOrbitOfSL2Z g)`. -/
theorem periodic_slash_cuspWidth {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) (g : SL(2, ℤ)) :
    Function.Periodic (((f : ℍ → ℂ) ∣[k] g) ∘ ofComplex)
      (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ) := by
  obtain ⟨-, -, -, -, -, hTmem⟩ := exists_cuspDatum_of_sl2z hΓ g
  let w := cuspWidth Γ (Γ.cuspOrbitOfSL2Z g)
  have hslash : ((f : ℍ → ℂ) ∣[k] g) ∣[k] (ModularGroup.T ^ w : SL(2, ℤ)) =
      (f : ℍ → ℂ) ∣[k] g := by
    have h1 : ((f : ℍ → ℂ) ∣[k] (g * ModularGroup.T ^ w * g⁻¹ : SL(2, ℤ))) = (f : ℍ → ℂ) := by
      have hmem : mapGL ℝ (g * ModularGroup.T ^ w * g⁻¹) ∈ Γ.map (mapGL ℝ) := ⟨_, hTmem, rfl⟩
      exact f.slash_action_eq' _ hmem
    calc ((f : ℍ → ℂ) ∣[k] g) ∣[k] (ModularGroup.T ^ w : SL(2, ℤ))
        = (f : ℍ → ℂ) ∣[k] (g * ModularGroup.T ^ w) := by rw [← SlashAction.slash_mul]
      _ = ((f : ℍ → ℂ) ∣[k] (g * ModularGroup.T ^ w * g⁻¹)) ∣[k] g := by
          rw [← SlashAction.slash_mul]; congr 1; group
      _ = (f : ℍ → ℂ) ∣[k] g := by rw [h1]
  intro z
  by_cases hz : 0 < z.im
  · have hzw : 0 < (z + (w : ℂ)).im := by simp [hz]
    let zH : ℍ := ⟨z, hz⟩
    let zwH : ℍ := ⟨z + (w : ℂ), hzw⟩
    have hsmul : (ModularGroup.T ^ w : SL(2, ℤ)) • zH = zwH := by
      apply UpperHalfPlane.ext
      have hT := ModularGroup.coe_T_zpow_smul_eq zH (n := (w : ℤ))
      change (((ModularGroup.T ^ w : SL(2, ℤ)) • zH : ℍ) : ℂ) = z + (w : ℂ)
      rw [← zpow_natCast]
      simpa [zH, add_comm] using hT
    have hden : UpperHalfPlane.denom (ModularGroup.T ^ w : SL(2, ℤ)) zH = 1 := by
      have hT := ModularGroup.coe_T_zpow (w : ℤ)
      have h10 : ((ModularGroup.T ^ w : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
        simpa [zpow_natCast] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hT
      have h11 : ((ModularGroup.T ^ w : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
        simpa [zpow_natCast] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hT
      rw [UpperHalfPlane.denom]
      change (((((ModularGroup.T ^ w : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) : ℂ) *
          (zH : ℂ) +
        ((((ModularGroup.T ^ w : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) = 1
      simp [h10, h11]
    have hev := congrFun hslash zH
    rw [ModularForm.SL_slash_apply, hsmul, hden, _root_.one_zpow, mul_one] at hev
    change ((f : ℍ → ℂ) ∣[k] g) (ofComplex (z + (w : ℂ))) = ((f : ℍ → ℂ) ∣[k] g) (ofComplex z)
    rw [ofComplex_apply_of_im_pos hzw, ofComplex_apply_of_im_pos hz]
    exact hev
  · have hzw : ¬ 0 < (z + (w : ℂ)).im := by simpa using hz
    change (((f : ℍ → ℂ) ∣[k] g) (ofComplex (z + (w : ℂ)))) =
      (((f : ℍ → ℂ) ∣[k] g) (ofComplex z))
    rw [ofComplex_apply_of_im_nonpos (le_of_not_gt hzw),
      ofComplex_apply_of_im_nonpos (le_of_not_gt hz)]

/-- For `Γ ≤ Γ(3)` and `f : ModularForm (Γ.map (mapGL ℝ)) k`, `cuspFunction w ((f : ℍ → ℂ) ∣[k] g)`
is analytic at `0`. -/
theorem analyticAt_cuspFunction_slash {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) (g : SL(2, ℤ)) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
      ((f : ℍ → ℂ) ∣[k] g)) 0 := by
  let w : ℝ := (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr (cuspWidth_pos Γ _)
  have hper := periodic_slash_cuspWidth hΓ f g
  have hhol : MDiff ((f : ℍ → ℂ) ∣[k] g) := f.holo'.slash k (mapGL ℝ g)
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty ((f : ℍ → ℂ) ∣[k] g) := by
    have hSL : IsCusp (mapGL ℝ g • (∞ : OnePoint ℝ)) 𝒮ℒ :=
      (isCusp_SL2Z_iff').mpr ⟨g, rfl⟩
    have hcusp : IsCusp (mapGL ℝ g • (∞ : OnePoint ℝ)) (Γ.map (mapGL ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mpr hSL
    have hb := f.bdd_at_cusps' hcusp
    exact (OnePoint.isBoundedAt_iff (g := mapGL ℝ g) rfl).mp hb
  exact UpperHalfPlane.analyticAt_cuspFunction_zero hw hper hhol hbdd

/-- For `Γ ≤ Γ(3)` and nonzero `f : ModularForm (Γ.map (mapGL ℝ)) k`, the analytic order of
`cuspFunction w ((f : ℍ → ℂ) ∣[k] g)` at `0` is finite (not `⊤`). -/
theorem analyticOrderAt_cuspFunction_slash_ne_top {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ}
    {f : ModularForm (Γ.map (mapGL ℝ)) k} (hf : f ≠ 0) (g : SL(2, ℤ)) :
    analyticOrderAt (UpperHalfPlane.cuspFunction (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
      ((f : ℍ → ℂ) ∣[k] g)) 0 ≠ ⊤ := by
  intro htop
  have hev : UpperHalfPlane.cuspFunction (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
      ((f : ℍ → ℂ) ∣[k] g) =ᶠ[𝓝 0] 0 := (analyticOrderAt_eq_top (f := _) (z₀ := 0)).mp htop
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let w : ℝ := (cuspWidth Γ (Γ.cuspOrbitOfSL2Z g) : ℝ)
  have hw : 0 < w := Nat.cast_pos.mpr (cuspWidth_pos Γ _)
  have hf_zero_high : ∀ z : ℍ, Real.exp (-2 * π * z.im / w) < r → ((f : ℍ → ℂ) ∣[k] g) z = 0 := by
    intro z hz
    have hq_norm : ‖Function.Periodic.qParam w (z : ℂ)‖ = Real.exp (-2 * π * z.im / w) := by
      simp only [Function.Periodic.qParam, Complex.norm_exp]
      congr 1
      have hre : (2 * (π : ℂ) * Complex.I * (z : ℂ) / (w : ℂ)).re = -2 * π * z.im / w := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
        simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]
        ring
      exact hre
    have hq_mem : dist (Function.Periodic.qParam w (z : ℂ)) 0 < r := by
      rw [dist_zero_right, hq_norm]; exact hz
    have h0 : UpperHalfPlane.cuspFunction w ((f : ℍ → ℂ) ∣[k] g)
        (Function.Periodic.qParam w (z : ℂ)) = 0 := hball hq_mem
    have hinv := UpperHalfPlane.eq_cuspFunction z hw.ne' (periodic_slash_cuspWidth hΓ f g)
    rw [← hinv]
    exact h0
  let A : ℝ := max 1 (-(w / (2 * π)) * Real.log (r / 2))
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfg_zero : ((f : ℍ → ℂ) ∣[k] g) = 0 := by
    have hdiff : DifferentiableOn ℂ (((f : ℍ → ℂ) ∣[k] g) ∘ ofComplex) upperHalfPlaneSet :=
      UpperHalfPlane.mdifferentiable_iff.mp (f.holo'.slash k (mapGL ℝ g))
    have hanaOn : AnalyticOnNhd ℂ (((f : ℍ → ℂ) ∣[k] g) ∘ ofComplex) upperHalfPlaneSet :=
      hdiff.analyticOnNhd isOpen_upperHalfPlaneSet
    let z₀ : ℂ := ((A + 1 : ℝ) : ℂ) * Complex.I
    have hz₀_mem : z₀ ∈ upperHalfPlaneSet := by
      change 0 < z₀.im
      simp only [z₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      linarith
    have hev_z₀ : (((f : ℍ → ℂ) ∣[k] g) ∘ ofComplex) =ᶠ[𝓝 z₀] 0 := by
      have hopen : IsOpen {z : ℂ | A < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have hz₀_open : z₀ ∈ {z : ℂ | A < z.im} := by
        simp only [Set.mem_ofPred_eq, z₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        linarith
      filter_upwards [hopen.mem_nhds hz₀_open] with z hz
      have hzim : 0 < z.im := hA_pos.trans hz
      simp only [Function.comp_apply, Pi.zero_apply, ofComplex_apply_of_im_pos hzim]
      apply hf_zero_high ⟨z, hzim⟩
      have h1 : -(w / (2 * π)) * Real.log (r / 2) < z.im := (le_max_right _ _).trans_lt hz
      have h2 : -2 * π * z.im / w < Real.log (r / 2) := by
        have hpi : 0 < 2 * π := by positivity
        have hmul : 2 * π * (-(w / (2 * π)) * Real.log (r / 2)) < 2 * π * z.im :=
          mul_lt_mul_of_pos_left h1 hpi
        have hsimpl : 2 * π * (-(w / (2 * π)) * Real.log (r / 2)) = -w * Real.log (r / 2) := by
          field_simp
        rw [hsimpl] at hmul
        rw [div_lt_iff₀ hw]
        linarith
      calc Real.exp (-2 * π * z.im / w) < Real.exp (Real.log (r / 2)) := Real.exp_lt_exp.mpr h2
        _ = r / 2 := Real.exp_log (half_pos hr)
        _ < r := half_lt_self hr
    have hEq := hanaOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (Convex.isPreconnected (convex_halfSpace_im_gt 0)) hz₀_mem hev_z₀
    funext τ
    have := hEq τ.im_pos
    simpa [Function.comp_apply, ofComplex_apply_of_im_pos τ.im_pos] using this
  apply hf
  ext τ
  have h1 : (((f : ℍ → ℂ) ∣[k] g) ∣[k] g⁻¹) = (f : ℍ → ℂ) := by
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  have h2 := congrFun h1 τ
  rw [hfg_zero, SlashAction.zero_slash] at h2
  exact h2.symm

/-! ### 3. Weight-1 Base Modular Form on `Γ(3)` and Higher-Weight Base Forms -/

/-- Restriction of a modular form from a larger subgroup `H` to `Γ ≤ H`. -/
@[expose] def modularFormRestrict {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex]
    (hΓH : Γ ≤ H) {k : ℤ} (f : ModularForm (H.map (mapGL ℝ)) k) :
    ModularForm (Γ.map (mapGL ℝ)) k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (Subgroup.map_mono hΓH hγ)
  holo' := f.holo'
  bdd_at_cusps' {c} hc := by
    have hSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
    exact f.bdd_at_cusps'
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (H.map (mapGL ℝ))).mpr hSL)

@[simp]
theorem modularFormRestrict_apply {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex]
    (hΓH : Γ ≤ H) {k : ℤ} (f : ModularForm (H.map (mapGL ℝ)) k) (τ : ℍ) :
    modularFormRestrict hΓH f τ = f τ := rfl

/-- Natural-number power of a modular form `f : ModularForm Γ k`, of weight `n * k`. -/
@[expose] def modularFormPow {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) (n : ℕ) :
    ModularForm (Γ.map (mapGL ℝ)) ((n : ℤ) * k) where
  toFun τ := (f τ) ^ n
  slash_action_eq' γ hγ := by
    rcases hγ with ⟨g, hg, rfl⟩
    have hf := f.slash_action_eq' (mapGL ℝ g) ⟨g, hg, rfl⟩
    funext τ
    have hτ : f (g • τ) * (UpperHalfPlane.denom g τ) ^ (-k) = f τ := by
      have h0 : ((f : ℍ → ℂ) ∣[k] g) τ = f τ := congrFun hf τ
      rwa [ModularForm.SL_slash_apply] at h0
    have hneg : (UpperHalfPlane.denom g τ) ^ (-((n : ℤ) * k)) =
        ((UpperHalfPlane.denom g τ) ^ (-k)) ^ n := by
      rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
    change (((fun τ : ℍ ↦ (f τ) ^ n) ∣[(n : ℤ) * k] g) τ) = (f τ) ^ n
    rw [ModularForm.SL_slash_apply, hneg, ← mul_pow, hτ]
  holo' := by
    change MDiff (fun τ : ℍ ↦ (f τ) ^ n)
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp f.holo').pow n
  bdd_at_cusps' {c} hc := by
    have hSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hSL]
    intro g hg
    have hfb : UpperHalfPlane.IsBoundedAtImInfty ((f : ℍ → ℂ) ∣[k] g) :=
      (OnePoint.isBoundedAt_iff_forall_SL2Z hSL).mp (f.bdd_at_cusps' hc) g hg
    have hpow_eq : ((fun τ : ℍ ↦ (f τ) ^ n) ∣[(n : ℤ) * k] g) =
        fun τ ↦ (((f : ℍ → ℂ) ∣[k] g) τ) ^ n := by
      funext τ
      simp only [ModularForm.SL_slash_apply]
      have hneg : (UpperHalfPlane.denom g τ) ^ (-((n : ℤ) * k)) =
          ((UpperHalfPlane.denom g τ) ^ (-k)) ^ n := by
        rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      rw [hneg, ← mul_pow]
    rw [hpow_eq, UpperHalfPlane.isBoundedAtImInfty_iff]
    obtain ⟨C, A, hCA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hfb
    refine ⟨C ^ n, A, fun τ hτ ↦ ?_⟩
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCA τ hτ) n

@[simp]
theorem modularFormPow_apply {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) (n : ℕ) (τ : ℍ) :
    modularFormPow f n τ = (f τ) ^ n := rfl

theorem modularFormPow_ne_zero {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {f : ModularForm (Γ.map (mapGL ℝ)) k} (hf : f ≠ 0) (n : ℕ) :
    modularFormPow f n ≠ 0 := by
  intro h0
  apply hf
  ext τ
  have hτ : (f τ) ^ n = 0 := congrFun (congrArg DFunLike.coe h0) τ
  exact eq_zero_of_pow_eq_zero hτ

/-- Nonzero weight-1 modular form on `CongruenceSubgroup.Gamma 3`, constructed from the normalized
weight-1 Eisenstein series attached to the odd primitive Dirichlet character modulo `3`. -/
def weightOneBaseForm : ModularForm ((CongruenceSubgroup.Gamma 3).map (mapGL ℝ)) 1 :=
  let hodd := DirichletCharacter.exists_odd (R := ℂ) (n := 3) (by decide : 2 < 3)
  let χ₃ : DirichletCharacter ℂ 3 := Classical.choose hodd
  let E₁ : ModularForm ((CongruenceSubgroup.Gamma1 3).map (mapGL ℝ)) 1 :=
    TauCeti.EisensteinSeries.normalizedCharE1MF (1 : DirichletCharacter ℂ 1) χ₃
      (by decide : 1 * 3 ∣ 3)
  modularFormRestrict (CongruenceSubgroup.Gamma_le_Gamma1 3) E₁

theorem weightOneBaseForm_ne_zero : weightOneBaseForm ≠ 0 := by
  have hodd := DirichletCharacter.exists_odd (R := ℂ) (n := 3) (by decide : 2 < 3)
  set χ₃ : DirichletCharacter ℂ 3 := Classical.choose hodd
  have hχ_odd : χ₃.Odd := Classical.choose_spec hodd
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) * χ₃ (-1) = -1 := by
    have h1 : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
      have : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [this, map_one]
    rw [h1, one_mul, hχ_odd]
  have hprim : χ₃.IsPrimitive := by
    have hdvd : χ₃.conductor ∣ 3 := χ₃.conductor_dvd_level
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
    · exfalso
      have hfac := χ₃.factorsThrough_conductor
      rw [h1] at hfac
      obtain ⟨hd, ψ, hψ⟩ := hfac
      have hψ1 : ψ = 1 := by
        ext x
        have hx : (x : ZMod 1) = 1 := Subsingleton.elim _ _
        rw [hx, map_one, map_one]
      have hneg : χ₃ (-1) = 1 := by
        rw [hψ, hψ1, map_one]
        simp [MulChar.one_apply isUnit_one.neg]
      rw [hχ_odd] at hneg
      norm_num at hneg
    · exact h3
  have hE1_ne : TauCeti.EisensteinSeries.normalizedCharE1MF (1 : DirichletCharacter ℂ 1) χ₃
      (by decide : 1 * 3 ∣ 3) ≠ 0 :=
    TauCeti.EisensteinSeries.normalizedCharE1MF_ne_zero _ _ (by decide) hpar hprim
  intro h0
  apply hE1_ne
  ext τ
  exact congrFun (congrArg DFunLike.coe h0) τ

/-- A nonzero modular form of any positive integer weight `k ≥ 1` on any finite-index subgroup
`Γ ≤ CongruenceSubgroup.Gamma 3`. -/
def baseForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 1 ≤ k) :
    ModularForm (Γ.map (mapGL ℝ)) k :=
  have hkeq : ((k.toNat : ℤ) * 1) = k := by omega
  hkeq ▸ modularFormPow (modularFormRestrict hΓ weightOneBaseForm) k.toNat

theorem baseForm_ne_zero (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (hΓ : Γ ≤ CongruenceSubgroup.Gamma 3) {k : ℤ} (hk : 1 ≤ k) :
    baseForm Γ hΓ hk ≠ 0 := by
  have hkeq : ((k.toNat : ℤ) * 1) = k := by omega
  have hne : modularFormPow (modularFormRestrict hΓ weightOneBaseForm) k.toNat ≠ 0 := by
    apply modularFormPow_ne_zero
    intro h0
    apply weightOneBaseForm_ne_zero
    ext τ
    exact congrFun (congrArg DFunLike.coe h0) τ
  intro h0
  apply hne
  have : ∀ (k' : ℤ) (h : k' = k) (f : ModularForm (Γ.map (mapGL ℝ)) k'),
      (h ▸ f : ModularForm (Γ.map (mapGL ℝ)) k) = 0 → f = 0 := by
    rintro _ rfl f hf; exact hf
  exact this _ hkeq _ h0

end PaperLib.VectorValuedModular
