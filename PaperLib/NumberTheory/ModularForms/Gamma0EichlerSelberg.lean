module

public import PaperLib.NumberTheory.ModularForms.LevelPeriodMap

import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Trace.Submodule
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Independence
import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.PeriodRelation
import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
import TauCeti.NumberTheory.ModularForms.Petersson.Eigenbasis
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Eichler–Shimura Decompositions and Hurwitz Trace Formulas on `Γ₀(4)` and `Γ₀(8)`

This module establishes the injectivity of the even and odd induced period-polynomial maps on
`S_k(Γ₀(4))` and `S_k(Γ₀(8))`, proves the exact cusp-form dimension formulas
`dim S_k(Γ₀(4)) = w / 2 - 1` and `dim S_k(Γ₀(8)) = w - 1` (`k = w + 2`), separates `r^+(S_k)`
from the boundary `(1 + p^(w + 1))`-eigenspace, and deduces the Hurwitz Eichler–Selberg trace
formulas for `T_p` on `S_k(Γ₀(4))` and `S_k(Γ₀(8))` for every even weight `k ≥ 4` and odd
prime `p`.

## Main declarations

* `ModularForm.evenLevelPeriodPolynomial_injective_four`,
  `ModularForm.evenLevelPeriodPolynomial_injective_eight`: injectivity of `r^+` at levels `4`, `8`.
* `ModularForm.finrank_cuspForm_gamma0_four_eq`,
  `ModularForm.finrank_cuspForm_gamma0_eight_eq`: exact dimensions of `S_k(Γ₀(4))` and `S_k(Γ₀(8))`.
* `ModularForm.oddLevelPeriodPolynomial_injective_four`,
  `ModularForm.oddLevelPeriodPolynomial_injective_eight`: injectivity of `r^-` at levels `4`, `8`.
* `ModularForm.trace_heckeRingHomCuspCharSpace_four`,
  `ModularForm.trace_heckeRingHomCuspCharSpace_eight`: Hurwitz Eichler–Selberg trace formulas for
  `T_p` on trivial-nebentypus cusp forms at levels `4` and `8`.
-/

public noncomputable section

open Complex CongruenceSubgroup Filter HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup
  MeasureTheory ModularGroup Module MonoidAlgebra MulOpposite MvPolynomial OnePoint Polynomial
  Representation Set TauCeti TauCeti.ModularSymbols TauCeti.TraceFormulaMatrixModule Topology
open PaperLib.ModularForm
open _root_.UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Pointwise Real

namespace ModularForm

/-! ### Section 1: Low-Weight Sturm Dimension Bounds and Critical `L`-Value Nonvanishing -/

private lemma divisors_four' : (4 : ℕ).divisors = {1, 2, 4} := by decide

private lemma divisors_eight' : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide

private lemma dvd_four_or_eight_cases {m N : ℕ} (hN : N = 4 ∨ N = 8) (hm : m ∣ N) :
    m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 := by
  rcases hN with rfl | rfl
  · have : m ∈ (4 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hm, by decide⟩
    rw [divisors_four'] at this
    rcases Finset.mem_insert.mp this with rfl | h
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp h)))
  · have : m ∈ (8 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hm, by decide⟩
    rw [divisors_eight'] at this; simpa using this

private lemma subsingleton_cuspForm_gamma0_two_four_six :
    Subsingleton (CuspForm ((Gamma0 2).map (mapGL ℝ)) 4) ∧
      Subsingleton (CuspForm ((Gamma0 2).map (mapGL ℝ)) 6) := by
  have hcompl (k : ℕ) (hk3 : 3 ≤ (k : ℤ)) (hkeven : Even k) :
      2 + finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) (k : ℤ)) ≤
        sturmLength ((Gamma0 2).map (mapGL ℝ)) (k : ℤ) := by
    have hc := isCompl_eisensteinSubspace_range_cuspToModFormCharSpace
      (N := 2) (k := k) (1 : (ZMod 2)ˣ →* ℂˣ) hk3
    have _ : Module.Finite ℂ (modFormCharSpace (N := 2) (k : ℤ) (1 : (ZMod 2)ˣ →* ℂˣ)) :=
      (modFormCharSpaceOneEquiv 2 k).symm.finiteDimensional
    have hsum := Submodule.finrank_add_eq_of_isCompl hc
    have heis : finrank ℂ (eisensteinSubspace (N := 2) (k := k) (1 : (ZMod 2)ˣ →* ℂˣ) hk3) = 2 := by
      rw [finrank_eisensteinSubspace]
      have heqv : {a : EisensteinSeries.CharIndex 2 k // a.nebentypus = 1} ≃
          EisensteinSeries.CharIndex 2 k :=
        { toFun := Subtype.val
          invFun := fun a ↦ ⟨a, by ext x; rw [Subsingleton.elim x 1]; simp⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heqv, EisensteinSeries.CharIndex.card_two]; simp [hkeven]
    have hmod : finrank ℂ (modFormCharSpace (N := 2) (k : ℤ) (1 : (ZMod 2)ˣ →* ℂˣ)) ≤
        sturmLength ((Gamma0 2).map (mapGL ℝ)) (k : ℤ) := by
      rw [(modFormCharSpaceOneEquiv 2 k).finrank_eq]
      have hle := LinearMap.finrank_le_finrank_of_injective
        (sturmCoeffsₗ_injective (𝒢 := (Gamma0 2).map (mapGL ℝ)) (k := (k : ℤ)))
      rwa [Module.finrank_fin_fun] at hle
    have hcusp : finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) (k : ℤ)) =
        finrank ℂ (LinearMap.range (cuspToModFormCharSpace (N := 2) (k : ℤ) 1)) := by
      rw [← (cuspFormCharSpaceOneEquiv 2 k).finrank_eq,
        (LinearEquiv.ofInjective _
          (cuspToModFormCharSpace_injective (N := 2) (k : ℤ) 1)).finrank_eq]
    omega
  have hidx : Nat.card (𝒮ℒ ⧸ ((Gamma0 2).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 3 := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex, MonoidHom.range_eq_map (mapGL ℝ),
      ← Subgroup.relIndex_comap, Subgroup.comap_map_eq_self_of_injective mapGL_injective,
      Subgroup.relIndex_top_right, show Gamma0 2 = Gamma0 (2 ^ 1) by norm_num,
      Gamma0_prime_power_index 2 Nat.prime_two 1 (by omega)]
    norm_num
  have hs4 : sturmLength ((Gamma0 2).map (mapGL ℝ)) ((4 : ℕ) : ℤ) = 2 := by
    rw [sturmLength_def, hidx]; norm_num
  have hs6 : sturmLength ((Gamma0 2).map (mapGL ℝ)) ((6 : ℕ) : ℤ) = 2 := by
    rw [sturmLength_def, hidx]; norm_num
  have h4 := hcompl 4 (by decide) (by decide)
  have h6 := hcompl 6 (by decide) (by decide)
  rw [hs4] at h4; rw [hs6] at h6
  have h4' : finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) 4) = 0 := by
    change 2 + finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) 4) ≤ 2 at h4; omega
  have h6' : finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) 6) = 0 := by
    change 2 + finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) 6) ≤ 2 at h6; omega
  exact ⟨Module.finrank_zero_iff.mp h4', Module.finrank_zero_iff.mp h6'⟩

private lemma finrank_cuspForm_gamma0_two_eight_le_one :
    finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) 8) ≤ 1 := by
  have hc := isCompl_eisensteinSubspace_range_cuspToModFormCharSpace
    (N := 2) (k := 8) (1 : (ZMod 2)ˣ →* ℂˣ) (by decide)
  have _ : Module.Finite ℂ (modFormCharSpace (N := 2) ((8 : ℕ) : ℤ) (1 : (ZMod 2)ˣ →* ℂˣ)) :=
    (modFormCharSpaceOneEquiv 2 ((8 : ℕ) : ℤ)).symm.finiteDimensional
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  have heis : finrank ℂ (eisensteinSubspace (N := 2) (k := 8) (1 : (ZMod 2)ˣ →* ℂˣ) (by decide)) =
      2 := by
    rw [finrank_eisensteinSubspace]
    have heqv : {a : EisensteinSeries.CharIndex 2 8 // a.nebentypus = 1} ≃
        EisensteinSeries.CharIndex 2 8 :=
      { toFun := Subtype.val
        invFun := fun a ↦ ⟨a, by ext x; rw [Subsingleton.elim x 1]; simp⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heqv, EisensteinSeries.CharIndex.card_two]; decide
  have hsturm : sturmLength ((Gamma0 2).map (mapGL ℝ)) ((8 : ℕ) : ℤ) = 3 := by
    rw [sturmLength_def, ← Subgroup.index_eq_card, ← Subgroup.relIndex,
      MonoidHom.range_eq_map (mapGL ℝ), ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective mapGL_injective, Subgroup.relIndex_top_right,
      show Gamma0 2 = Gamma0 (2 ^ 1) by norm_num,
      Gamma0_prime_power_index 2 Nat.prime_two 1 (by omega)]
    norm_num
  have hmod : finrank ℂ (modFormCharSpace (N := 2) ((8 : ℕ) : ℤ) (1 : (ZMod 2)ˣ →* ℂˣ)) ≤ 3 := by
    rw [(modFormCharSpaceOneEquiv 2 ((8 : ℕ) : ℤ)).finrank_eq]
    have hle := LinearMap.finrank_le_finrank_of_injective
      (sturmCoeffsₗ_injective (𝒢 := (Gamma0 2).map (mapGL ℝ)) (k := ((8 : ℕ) : ℤ)))
    rwa [Module.finrank_fin_fun, hsturm] at hle
  have hcusp : finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) 8) =
      finrank ℂ (LinearMap.range (cuspToModFormCharSpace (N := 2) ((8 : ℕ) : ℤ) 1)) := by
    change finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) ((8 : ℕ) : ℤ)) = _
    rw [← (cuspFormCharSpaceOneEquiv 2 ((8 : ℕ) : ℤ)).finrank_eq,
      (LinearEquiv.ofInjective _
        (cuspToModFormCharSpace_injective (N := 2) ((8 : ℕ) : ℤ) 1)).finrank_eq]
  omega

private lemma subsingleton_cuspForm_gamma0_four_weight_four :
    Subsingleton (CuspForm ((Gamma0 4).map (mapGL ℝ)) 4) := by
  have hk4 : (3 : ℤ) ≤ ((4 : ℕ) : ℤ) := by decide
  have hc := isCompl_eisensteinSubspace_range_cuspToModFormCharSpace
    (N := 4) (k := 4) (1 : (ZMod 4)ˣ →* ℂˣ) hk4
  have _ : Module.Finite ℂ (modFormCharSpace (N := 4) ((4 : ℕ) : ℤ) (1 : (ZMod 4)ˣ →* ℂˣ)) :=
    (modFormCharSpaceOneEquiv 4 ((4 : ℕ) : ℤ)).symm.finiteDimensional
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  have heis : finrank ℂ (eisensteinSubspace (N := 4) (k := 4) (1 : (ZMod 4)ˣ →* ℂˣ) hk4) = 3 := by
    rw [finrank_eisensteinSubspace]
    have heqv : {a : EisensteinSeries.CharIndex 4 4 // a.nebentypus = 1} ≃
        EisensteinSeries.CharIndex 4 4 :=
      { toFun := Subtype.val
        invFun := fun a ↦ ⟨a, by
          ext x
          have hx : x = 1 ∨ x = -1 := by revert x; decide
          rcases hx with rfl | rfl
          · simp
          · rw [MonoidHom.one_apply, Units.val_one, EisensteinSeries.CharIndex.nebentypus_def]
            simp only [MulChar.coe_toUnitHom, MulChar.mul_apply]
            have hcop : IsCoprime (-1 : ℤ) (4 : ℕ) := ⟨-1, 0, by norm_num⟩
            have hneg : ((-1 : (ZMod 4)ˣ) : ZMod 4) = ((-1 : ℤ) : ZMod 4) := by simp
            rw [hneg, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ a.u_dvd hcop,
              DirichletCharacter.changeLevel_eq_cast_of_dvd' _ a.v_dvd hcop]
            simpa using a.parity.trans (by norm_num)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heqv, EisensteinSeries.CharIndex.card_four]; decide
  have hsturm : sturmLength ((Gamma0 4).map (mapGL ℝ)) ((4 : ℕ) : ℤ) = 3 := by
    rw [sturmLength_def, ← Subgroup.index_eq_card, ← Subgroup.relIndex,
      MonoidHom.range_eq_map (mapGL ℝ), ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective mapGL_injective, Subgroup.relIndex_top_right,
      show Gamma0 4 = Gamma0 (2 ^ 2) by norm_num,
      Gamma0_prime_power_index 2 Nat.prime_two 2 (by omega)]
    norm_num
  have hmod : finrank ℂ (modFormCharSpace (N := 4) ((4 : ℕ) : ℤ) (1 : (ZMod 4)ˣ →* ℂˣ)) ≤ 3 := by
    rw [(modFormCharSpaceOneEquiv 4 ((4 : ℕ) : ℤ)).finrank_eq]
    have hle := LinearMap.finrank_le_finrank_of_injective
      (sturmCoeffsₗ_injective (𝒢 := (Gamma0 4).map (mapGL ℝ)) (k := ((4 : ℕ) : ℤ)))
    rwa [Module.finrank_fin_fun, hsturm] at hle
  have hcusp : finrank ℂ (CuspForm ((Gamma0 4).map (mapGL ℝ)) 4) =
      finrank ℂ (LinearMap.range (cuspToModFormCharSpace (N := 4) ((4 : ℕ) : ℤ) 1)) := by
    change finrank ℂ (CuspForm ((Gamma0 4).map (mapGL ℝ)) ((4 : ℕ) : ℤ)) = _
    rw [← (cuspFormCharSpaceOneEquiv 4 ((4 : ℕ) : ℤ)).finrank_eq,
      (LinearEquiv.ofInjective _
        (cuspToModFormCharSpace_injective (N := 4) ((4 : ℕ) : ℤ) 1)).finrank_eq]
  have h0 : finrank ℂ (CuspForm ((Gamma0 4).map (mapGL ℝ)) 4) = 0 := by omega
  exact (Module.finrank_zero_iff (R := ℂ)).mp h0

private lemma L_levelRaise_eq {M d : ℕ} [NeZero M] [NeZero d] {N : ℕ} [NeZero N]
    (hdM : d * M ∣ N) {k : ℤ} (hk : 0 < k) (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k)
    (n : ℕ) :
    ModularForm.L hk (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdM) f)
        (n + 1) =
      ((d : ℂ) ^ (-((n : ℂ) + 1))) * ModularForm.L hk f (n + 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hΛ : ModularForm.Λ hk
      (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdM) f) (n + 1) =
      ((d : ℂ) ^ (-((n : ℂ) + 1))) * ModularForm.Λ hk f (n + 1) := by
    rw [CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
    have hcongr : mellin (fun t : ℝ ↦
        (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdM) f) (ofComplex (I * t)))
        ((n : ℂ) + 1) =
        mellin (fun t : ℝ ↦ f (ofComplex (I * (((d : ℝ) * t : ℝ) : ℂ)))) ((n : ℂ) + 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hdt : 0 < (d : ℝ) * t := mul_pos hd_pos ht
      have hsmul : scaleGL d • (ofComplex (I * t)) =
          ofComplex (I * (((d : ℝ) * t : ℝ) : ℂ)) := by
        apply UpperHalfPlane.ext
        rw [TauCeti.coe_scaleGL_smul, ofComplex_apply_of_im_pos (by simpa using ht),
          ofComplex_apply_of_im_pos (by simpa using hdt)]
        push_cast; ring
      simp only [CuspForm.levelRaise_apply, hsmul]
    rw [hcongr,
      mellin_comp_mul_left (fun u : ℝ ↦ f (ofComplex (I * (u : ℂ)))) ((n : ℂ) + 1) hd_pos,
      smul_eq_mul, Complex.ofReal_natCast]
  have hc_ne : ((n.factorial : ℂ) / (2 * Real.pi) ^ (n + 1)) ≠ 0 :=
    div_ne_zero (by exact_mod_cast n.factorial_ne_zero)
      (pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne'))
  rw [ModularForm.Λ_natCast_add_one, ModularForm.Λ_natCast_add_one] at hΛ
  apply mul_left_cancel₀ hc_ne
  linear_combination hΛ

private lemma LSeries_eq_L_of_half_add_one_lt {M : ℕ} [NeZero M] {k : ℤ} (hk : 0 < k)
    (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeries (fun n ↦ (qExpansion 1 f).coeff n) s = ModularForm.L hk f s := by
  obtain ⟨G, hG, hGa⟩ := (CuspForm.hasEntireExtension_qExpansion_coeff f).exists_extension
  have hlt_ereal {w : ℂ} (hw : ((k : ℝ) + 1) / 2 < w.re) :
      LSeries.abscissaOfAbsConv
        (fun n ↦ (qExpansion ((Gamma1 M).map (mapGL ℝ)).strictWidthInfty f).coeff n) <
        (w.re : EReal) :=
    (CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt (EReal.coe_lt_coe_iff.mpr hw)
  have hG_eq := CuspForm.eq_strictWidthInfty_cpow_mul_L f hk hG fun {z} hz ↦
    hGa (hlt_ereal (by linarith))
  have h := (congrFun hG_eq s).symm.trans (hGa (hlt_ereal hs))
  rw [strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  exact h.symm

private lemma newform_L_ne_zero_of_ne_half {M : ℕ} [NeZero M] {k : ℕ} (hk4 : 4 ≤ k)
    (hkeven : Even k) (g : Newform M (k : ℤ)) (hgχ : g.χ = 1) {s : ℕ}
    (hs1 : 1 ≤ s) (hsk : s ≤ k - 1) (hs_ne : s ≠ k / 2) :
    ModularForm.L (by omega : (0 : ℤ) < (k : ℤ)) g.toCuspForm (s : ℂ) ≠ 0 := by
  have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
  obtain ⟨m, rfl⟩ := hkeven
  have hm2 : 2 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf] at hs_ne
  rcases lt_or_gt_of_ne hs_ne with hslt | hsgt
  · set s' : ℕ := m + m - s
    have hs'_gt : m < s' := by omega
    have hs'_pos : 1 ≤ s' := by omega
    have hre' : (((((m + m : ℕ) : ℤ) : ℝ) + 1) / 2) < (s' : ℂ).re := by
      rw [Complex.natCast_re]; push_cast
      have : (m : ℝ) + 1 ≤ (s' : ℝ) := by exact_mod_cast hs'_gt
      linarith
    have hL_s' : ModularForm.L hk_pos g.toCuspForm (s' : ℂ) ≠ 0 := by
      rw [← LSeries_eq_L_of_half_add_one_lt hk_pos g.toCuspForm hre']
      exact g.LSeries_ne_zero_of_lt_re hre'
    obtain ⟨n', hn'⟩ : ∃ n', s' = n' + 1 := ⟨s' - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    have hn'_cast : (s' : ℂ) = (n' : ℂ) + 1 := by rw [hn']; push_cast; rfl
    have hn_cast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
    rw [hn'_cast, Ne, ← ModularForm.Λ_natCast_add_one_eq_zero_iff] at hL_s'
    rw [hn_cast, Ne, ← ModularForm.Λ_natCast_add_one_eq_zero_iff]
    have hfe := CuspForm.frickeCompletedL_functional_equation_gamma1 g.toCuspForm
      ((n' : ℂ) + 1)
    have hsub : (((m + m : ℕ) : ℤ) : ℂ) - ((n' : ℂ) + 1) = (n : ℂ) + 1 := by
      have hn_eq : (m + m : ℕ) = (n + 1) + (n' + 1) := by omega
      push_cast [hn_eq]; ring
    rw [hsub, g.normalizedFrickeOperatorCusp_eq_frickeSign_smul hgχ,
      CuspForm.frickeCompletedL_smul, CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk_pos,
      CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk_pos] at hfe
    have hM_ne : (((M.toPNat (NeZero.pos M) : ℕ) : ℂ)) ≠ 0 := by
      simp [Nat.toPNat, NeZero.ne M]
    have hsign_ne : g.frickeSign hgχ ≠ 0 := by
      rcases g.frickeSign_eq_one_or_neg_one hgχ with h1 | h1 <;> simp [h1]
    intro hΛ0
    rw [hΛ0, mul_zero] at hfe
    rcases mul_eq_zero.mp hfe.symm with hI | hrest
    · exact (zpow_ne_zero _ I_ne_zero) hI
    · rcases mul_eq_zero.mp hrest with hsgn | hrest2
      · exact hsign_ne hsgn
      · rcases mul_eq_zero.mp hrest2 with hpow | hΛ'
        · exact (Complex.cpow_ne_zero_iff.mpr (Or.inl hM_ne)) hpow
        · exact hL_s' hΛ'
  · have hre : (((((m + m : ℕ) : ℤ) : ℝ) + 1) / 2) < (s : ℂ).re := by
      rw [Complex.natCast_re]; push_cast
      have : (m : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hsgt
      linarith
    rw [← LSeries_eq_L_of_half_add_one_lt hk_pos g.toCuspForm hre]
    exact g.LSeries_ne_zero_of_lt_re hre

private def etaCuspForm {r : ℕ → ℤ} {N : ℕ} [NeZero N] {k : ℤ}
    (hN : IsNewmanEtaQuotient r N k) (hsq : IsSquare (etaQuotientDisc r N k))
    (hord : ∀ c ∈ N.divisors, 0 < ligozatCuspOrder r N c) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k where
  toFun := etaQuotient r N
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    have halg : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.ext fun _ ↦ rfl
    rw [Matrix.SpecialLinearGroup.mapGL, MonoidHom.comp_apply, halg, ← ModularForm.SL_slash]
    exact etaQuotient_slash_Gamma0_of_isSquare hN hsq hγ
  holo' := etaQuotient_mdifferentiable r N
  zero_at_cusps' hc :=
    etaQuotient_isZeroAt_cusps hN.sum_eq hord (hc.mono (Subgroup.map_le_range _ _))

@[simp]
private lemma etaCuspForm_coe {r : ℕ → ℤ} {N : ℕ} [NeZero N] {k : ℤ}
    (hN : IsNewmanEtaQuotient r N k) (hsq : IsSquare (etaQuotientDisc r N k))
    (hord : ∀ c ∈ N.divisors, 0 < ligozatCuspOrder r N c) :
    ⇑(etaCuspForm hN hsq hord) = etaQuotient r N := rfl

private lemma etaQuotient_L_central_ne_zero {r : ℕ → ℤ} {N k : ℕ} [NeZero N] (hk : 0 < (k : ℤ))
    (hN : IsNewmanEtaQuotient r N (k : ℤ)) (hsq : IsSquare (etaQuotientDisc r N (k : ℤ)))
    (hord : ∀ c ∈ N.divisors, 0 < ligozatCuspOrder r N c)
    (hv : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * 1) (m : ℕ) :
    ModularForm.L hk (etaCuspForm hN hsq hord) ((m : ℂ) + 1) ≠ 0 := by
  rw [Ne, ← ModularForm.Λ_natCast_add_one_eq_zero_iff]
  set F := etaCuspForm hN hsq hord
  have hreal_pos : ∀ {t : ℝ}, 0 < t →
      0 < (F (ofComplex (I * t))).re ∧ (F (ofComplex (I * t))).im = 0 := by
    intro t ht
    let τ : ℍ := ⟨I * t, by simpa using ht⟩
    have hτ_eq : ofComplex (I * t) = τ := ofComplex_apply_of_im_pos (by simpa using ht)
    rw [hτ_eq]
    change 0 < (etaQuotient r N τ).re ∧ (etaQuotient r N τ).im = 0
    rw [etaQuotient_eq_qParam_zpow_mul_tprod hv τ, zpow_one]
    set qR : ℝ := Real.exp (-2 * Real.pi * t)
    have hqR_pos : 0 < qR := Real.exp_pos _
    have hqR_lt1 : qR < 1 := by
      dsimp [qR]; rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
    have hqC : Function.Periodic.qParam 1 τ = (qR : ℂ) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, τ, qR, Complex.ofReal_exp]
      congr 1; push_cast
      have hII : I * I = -1 := I_mul_I
      linear_combination (2 * (Real.pi : ℂ) * (t : ℂ)) * hII
    have hfac_real (d : ℕ) (hd : d ∈ N.divisors) :
        ∃ pR : ℝ, 0 < pR ∧
          (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1)))) ^ r d = (pR : ℂ) := by
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hqd_norm : ‖qR ^ d‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (pow_pos hqR_pos d)]
        exact pow_lt_one₀ hqR_pos.le hqR_lt1 hd_pos.ne'
      have hmulti : Multipliable (fun n : ℕ ↦ (1 - (qR ^ d) ^ (n + 1) : ℝ)) := by
        simpa using TauCeti.multipliable_one_sub_pow_mul hqd_norm (1 : ℝ)
      set P_d : ℝ := ∏' n : ℕ, (1 - qR ^ (d * (n + 1)))
      have hPd_eq : P_d = ∏' n : ℕ, (1 - (qR ^ d) ^ (n + 1)) :=
        tprod_congr fun n ↦ by rw [pow_mul]
      have hPd_pos : 0 < P_d := by
        rw [hPd_eq]
        have hnn : 0 ≤ ∏' n : ℕ, (1 - (qR ^ d) ^ (n + 1)) :=
          ge_of_tendsto' hmulti.hasProd fun _ ↦ Finset.prod_nonneg fun n _ ↦ by
            have : (qR ^ d) ^ (n + 1) < 1 :=
              pow_lt_one₀ (pow_nonneg hqR_pos.le d)
                (pow_lt_one₀ hqR_pos.le hqR_lt1 hd_pos.ne') (Nat.succ_ne_zero n)
            linarith
        exact lt_of_le_of_ne hnn (TauCeti.tprod_one_sub_pow_ne_zero hqd_norm).symm
      have hPd_C : (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1)))) = (P_d : ℂ) := by
        rw [hPd_eq]
        have hhp : HasProd (fun n : ℕ ↦ ((1 - (qR ^ d) ^ (n + 1) : ℝ) : ℂ))
            ((∏' n : ℕ, (1 - (qR ^ d) ^ (n + 1)) : ℝ) : ℂ) :=
          hmulti.hasProd.map (Complex.ofRealHom : ℝ →+* ℂ) Complex.continuous_ofReal
        refine Eq.trans ?_ hhp.tprod_eq
        exact tprod_congr fun n ↦ by rw [hqC, pow_mul]; push_cast; rfl
      exact ⟨P_d ^ r d, zpow_pos hPd_pos _, by rw [hPd_C, Complex.ofReal_zpow]⟩
    choose pR hpR_pos hpR_eq using hfac_real
    have hprod_C : (∏ d ∈ N.divisors,
        (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (d * (n + 1)))) ^ r d) =
        ((∏ d ∈ N.divisors.attach, pR d.1 d.2 : ℝ) : ℂ) := by
      rw [← Finset.prod_attach N.divisors, Finset.prod_congr rfl fun d _ ↦ hpR_eq d.1 d.2,
        Complex.ofReal_prod]
    rw [hprod_C, hqC, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_pos hqR_pos (Finset.prod_pos fun d _ ↦ hpR_pos d.1 d.2), rfl⟩
  intro hΛ0
  have hre0 : (ModularForm.Λ hk F ((m : ℂ) + 1)).re = 0 := by rw [hΛ0, Complex.zero_re]
  rw [CuspForm.Λ_eq_mellin, mellin] at hre0
  have hint_C : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (((m : ℂ) + 1) - 1) • F (ofComplex (I * t))) (Ioi 0) :=
    ((CuspForm.isStrongFEPair hk F).hasMellin ((m : ℂ) + 1)).1
  have hint_re : IntegrableOn
      (fun t : ℝ ↦ ((t : ℂ) ^ (((m : ℂ) + 1) - 1) • F (ofComplex (I * t))).re) (Ioi 0) :=
    Complex.reCLM.integrableOn_comp hint_C
  have hre_int : (∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (((m : ℂ) + 1) - 1) • F (ofComplex (I * t))).re =
      ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ (((m : ℂ) + 1) - 1) • F (ofComplex (I * t))).re :=
    (Complex.reCLM.integral_comp_comm hint_C).symm
  rw [hre_int] at hre0
  have hfn_eq : ∀ {t : ℝ}, 0 < t →
      ((t : ℂ) ^ (((m : ℂ) + 1) - 1) • F (ofComplex (I * t))).re =
        t ^ m * (F (ofComplex (I * t))).re := fun {t} _ ↦ by
    rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let gR : ℝ → ℝ := fun t ↦ ((t : ℂ) ^ (((m : ℂ) + 1) - 1) • F (ofComplex (I * t))).re
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ gR t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    change 0 ≤ ((t : ℂ) ^ (((m : ℂ) + 1) - 1) • F (ofComplex (I * t))).re
    rw [hfn_eq ht]
    exact mul_nonneg (pow_nonneg ht.le m) (hreal_pos ht).1.le
  have hg1_pos : 0 < gR 1 := by
    change 0 < (((1 : ℝ) : ℂ) ^ (((m : ℂ) + 1) - 1) • F (ofComplex (I * (1 : ℝ)))).re
    rw [hfn_eq one_pos, one_pow, one_mul]; exact (hreal_pos one_pos).1
  have hg_cont : ContinuousAt gR 1 := by
    have hF_cont : ContinuousAt (fun t : ℝ ↦ F (ofComplex (I * t))) 1 := by
      have hd := (UpperHalfPlane.mdifferentiable_iff.mp F.holo').continuousOn
        (I * (1 : ℝ)) (by simp)
      have hmem : upperHalfPlaneSet ∈ 𝓝 (I * (1 : ℝ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)
      exact ContinuousAt.comp (g := fun z : ℂ ↦ F (ofComplex z)) (f := fun t : ℝ ↦ I * (t : ℂ))
        (hd.continuousAt hmem) (continuous_const.mul Complex.continuous_ofReal).continuousAt
    have heq_nhds : (fun t : ℝ ↦ Complex.re ((t : ℂ) ^ m * F (ofComplex (I * t)))) =ᶠ[𝓝 1] gR := by
      filter_upwards [Ioi_mem_nhds one_pos] with t _
      change Complex.re ((t : ℂ) ^ m * F (ofComplex (I * t))) =
        ((t : ℂ) ^ (((m : ℂ) + 1) - 1) • F (ofComplex (I * t))).re
      rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul]
    exact (Complex.continuous_re.continuousAt.comp
      (((Complex.continuous_ofReal.pow m).continuousAt).mul hF_cont)).congr heq_nhds
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hg_cont (gR 1 / 2) (half_pos hg1_pos)
  set r0 := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r0 := lt_min (half_pos hδ_pos) (by norm_num)
  have hsub_Ioi : Icc (1 - r0) (1 + r0) ⊆ Ioi 0 := fun t ht ↦ by
    obtain ⟨ht1, _⟩ := Set.mem_Icc.mp ht
    have : r0 ≤ 1 / 2 := min_le_right _ _
    exact Set.mem_Ioi.mpr (by linarith)
  have hle_on : ∀ t ∈ Icc (1 - r0) (1 + r0), gR 1 / 2 ≤ gR t := fun t ht ↦ by
    obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
    have hr_δ : r0 ≤ δ / 2 := min_le_left _ _
    have hdist : dist t 1 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hb := hδ_ball hdist
    rw [Real.dist_eq, abs_lt] at hb; linarith
  have hmono1 : ∫ t in Icc (1 - r0) (1 + r0), (gR 1 / 2) ≤ ∫ t in Icc (1 - r0) (1 + r0), gR t :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hint_re.mono_set hsub_Ioi)
      measurableSet_Icc hle_on
  have hmono2 : ∫ t in Icc (1 - r0) (1 + r0), gR t ≤ ∫ t in Ioi 0, gR t :=
    setIntegral_mono_set hint_re hnn (Filter.Eventually.of_forall hsub_Ioi)
  rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, Real.volume_Icc,
    show (1 + r0) - (1 - r0) = 2 * r0 by ring,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hmono1
  have hpos_low : 0 < 2 * r0 * (gR 1 / 2) := by positivity
  linarith

/-! ### Section 2: Joint Eigenvectors, Polynomial Root Elimination, and Injectivity -/

private lemma exists_joint_eigenvector_of_invariant {N : ℕ} [NeZero N] {k : ℤ}
    (K_sub : Submodule ℂ (cuspFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ)))
    (hK_ne : K_sub ≠ ⊥)
    (hinv : ∀ (p : ℕ), p.Prime → Nat.Coprime p N →
      ∀ x ∈ K_sub, heckeRingHomCuspCharSpace k 1 (heckeTGeneratorGamma0 N p) x ∈ K_sub) :
    ∃ (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
      (hFχ : F ∈ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)),
      F ≠ 0 ∧ ⟨F, hFχ⟩ ∈ K_sub ∧
      ∃ a : ∀ p : ℕ, p.Prime → Nat.Coprime p N → ℂ,
        ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
          heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) F = a p hp hpN • F := by
  let ι := {p : ℕ // p.Prime ∧ Nat.Coprime p N}
  let Tf : ι → Module.End ℂ (cuspFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ)) :=
    fun i ↦ heckeRingHomCuspCharSpace k 1 (heckeTGeneratorGamma0 N i.1)
  have _ : FiniteDimensional ℂ (cuspFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ)) :=
    (cuspFormCharSpaceOneEquiv N k).symm.finiteDimensional
  obtain ⟨I, b, _, _, _, hb_eig⟩ := exists_peterssonOrthonormalBasis_eigenformAwayFromLevel
    (N := N) k (1 : (ZMod N)ˣ →* ℂˣ)
  cases nonempty_fintype I
  have hss : ∀ i : ι, (Tf i).IsSemisimple := fun i ↦ by
    classical
    let d : I → ℂ := fun j ↦ (hb_eig j).choose.eigenvalue ⟨i.1, i.2.1.pos⟩ i.2.2
    have hd : ∀ j : I, Tf i (b j) = d j • b j := fun j ↦ by
      let fj := (hb_eig j).choose
      have hfj : fj.toCuspForm = (b j : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
        (hb_eig j).choose_spec.2
      apply Subtype.ext; dsimp only [Tf]
      rw [coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k 1 i.2.1 (b j), Submodule.coe_smul,
        ← hfj]
      exact fj.heckeTCuspNat_eq_eigenvalue_smul i.2.1 i.2.2
    let P : ℂ[X] := ∏ c ∈ Finset.univ.image d, (Polynomial.X - Polynomial.C c)
    have hsq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x _ y _ hxy ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 (x - y) (sub_ne_zero.mpr hxy))).isRelPrime)
      (fun c _ ↦ (Polynomial.irreducible_X_sub_C c).squarefree)
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (b.ext fun j ↦ ?_)
    obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun c ↦ Polynomial.X - Polynomial.C c)
      (Finset.mem_image_of_mem d (Finset.mem_univ j))
    have hin : (Polynomial.aeval (Tf i) (Polynomial.X - Polynomial.C (d j))) (b j) = 0 := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply, hd j, sub_self]
    dsimp only [P]
    rw [hQ, mul_comm, map_mul, mul_apply_eq_comp, hin, map_zero, LinearMap.zero_apply]
  have hcomm : Pairwise fun i j : ι ↦
      Commute ((Tf i).restrict (hinv i.1 i.2.1 i.2.2))
        ((Tf j).restrict (hinv j.1 j.2.1 j.2.2)) := fun i j _ ↦ by
    have hc : Commute (Tf i) (Tf j) :=
      Commute.map
        (HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution N)
          (atkinLehnerAntiInvolution_onHeckeCoset_eq_self N) _ _)
        (heckeRingHomCuspCharSpace k 1)
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    exact congrArg (fun L : Module.End ℂ _ ↦ L x.1) hc.eq
  have hsup := iSup_inf_iInf_eigenspace_of_invariant Tf K_sub
    (fun i ↦ hinv i.1 i.2.1 i.2.2) hcomm (fun i ↦ (hss i).restrict _)
  have hex : ∃ χ : ι → ℂ, (K_sub ⊓ ⨅ i : ι, (Tf i).eigenspace (χ i)) ≠ ⊥ := by
    by_contra! hall
    apply hK_ne; rw [← hsup, iSup_eq_bot]; exact hall
  obtain ⟨χ, hχ_ne⟩ := hex
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ_ne
  refine ⟨v.1, v.2, fun h0 ↦ hv_ne (Subtype.ext h0), hv_mem.1, fun p hp hpN ↦ χ ⟨p, hp, hpN⟩,
    fun p hp hpN ↦ ?_⟩
  let q : ι := ⟨p, hp, hpN⟩
  have heig := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv_mem.2 q)
  have hcoe := congrArg Subtype.val heig
  rwa [coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k 1 hp v, Submodule.coe_smul] at hcoe

private lemma span_two_pow_levelRaise_of_eigenvector {N w : ℕ} [NeZero N] (hN : N = 4 ∨ N = 8)
    {k : ℤ} (hk : k = w + 2) {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hFχ : F ∈ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)) (hF0 : F ≠ 0)
    {a : ∀ p : ℕ, p.Prime → Nat.Coprime p N → ℂ}
    (hF : ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) F = a p hp hpN • F) :
    ∃ (M : ℕ) (hM0 : NeZero M) (hMN : M ∣ N) (g : Newform M k) (_ : g.χ = 1)
      (c : Fin 4 → ℂ),
      (∀ i : Fin 4, ¬ ((2 ^ i.1) * M ∣ N) → c i = 0) ∧
      (∃ i : Fin 4, c i ≠ 0) ∧
      (∀ (n : ℕ), n ≤ w →
        ModularForm.L (by omega) F (n + 1) =
          (∑ i : Fin 4, c i * ((2 : ℂ) ^ (-((n : ℂ) + 1))) ^ i.1) *
            ModularForm.L (by omega) g.toCuspForm (n + 1)) := by
  obtain ⟨M, hM0, hMN, g, hg_χ_comp, hg_eig⟩ :=
    Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul
      hFχ hF0 hF
  have hgχ : g.χ = 1 := by
    have hsurj : Function.Surjective (ZMod.unitsMap hMN) := ZMod.unitsMap_surjective hMN
    ext u
    obtain ⟨v, rfl⟩ := hsurj u
    simpa using congrArg (fun φ : (ZMod N)ˣ →* ℂˣ ↦ φ v) hg_χ_comp
  let S₁ : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
    Submodule.span ℂ {G | ∃ (d : ℕ) (_ : NeZero d) (hd : d * M ∣ N),
      CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hd) g.toCuspForm = G}
  let S_other : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
    ⨆ (ψ : (ZMod N)ˣ →* ℂˣ) (_ : ψ ≠ 1), cuspFormCharSpace k ψ
  have hS₁_char : S₁ ≤ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) := by
    rw [Submodule.span_le]
    rintro _ ⟨d, _, hd, rfl⟩
    have hmem := CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hd g.χ g.mem_charSpace
    rwa [hgχ, MonoidHom.one_comp] at hmem
  have hF_sup : F ∈ S₁ ⊔ S_other := by
    refine Submodule.span_le.mpr ?_ (Newform.mem_span_levelRaise_of_forall_heckeTCuspNat_eq_smul hF)
    rintro _ ⟨M', d, _, hd0, hdM', g', hg'_eig, rfl⟩
    have hM'N : M' ∣ N := dvd_of_mul_left_dvd hdM'
    by_cases hψ : g'.χ.comp (ZMod.unitsMap hM'N) = 1
    · obtain ⟨hMM', hcoe_eq⟩ := Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq
        g g' hMN hM'N hg_χ_comp hψ (S := ∅)
        (fun p hp hpN _ ↦ (hg_eig p hp hpN).trans (hg'_eig p hp hpN).symm)
      subst hMM'
      rw [show g'.toCuspForm = g.toCuspForm from DFunLike.coe_injective hcoe_eq.symm]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨d, hd0, hdM', rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem hψ
          (CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hdM' g'.χ g'.mem_charSpace)))
  obtain ⟨f₁, hf₁, f₂, hf₂, hf_sum⟩ := Submodule.mem_sup.mp hF_sup
  have hf₂_0 : f₂ = 0 := by
    have hf₂_char : f₂ ∈ cuspFormCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) := by
      rw [show f₂ = F - f₁ from eq_sub_of_add_eq' hf_sum]
      exact Submodule.sub_mem _ hFχ (hS₁_char hf₁)
    exact (Submodule.disjoint_def.mp (iSupIndep_cuspFormCharSpace k 1)) f₂ hf₂_char hf₂
  rw [hf₂_0, add_zero] at hf_sum
  subst hf_sum
  let vOf (i : Fin 4) : CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
    if hd : (2 ^ i.1) * M ∣ N then
      let _ : NeZero (2 ^ i.1) := ⟨pow_ne_zero i.1 (by decide)⟩
      CuspForm.levelRaise (2 ^ i.1) (Gamma1_map_le_conjAct_scaleGL_of_dvd hd) g.toCuspForm
    else 0
  have hvOf (i : Fin 4) [NeZero (2 ^ i.1)] (hd : (2 ^ i.1) * M ∣ N) :
      vOf i = CuspForm.levelRaise (2 ^ i.1) (Gamma1_map_le_conjAct_scaleGL_of_dvd hd)
        g.toCuspForm := by
    dsimp only [vOf]
    rw [dite_eq_left_of_eq_true (eq_true hd)]
  have hS₁_le : S₁ ≤ Submodule.span ℂ (Set.range vOf) := by
    rw [Submodule.span_le]
    rintro _ ⟨d, hdnz, hd, rfl⟩
    rcases dvd_four_or_eight_cases hN (dvd_of_mul_right_dvd hd) with rfl | rfl | rfl | rfl
    · exact Submodule.subset_span ⟨0, @hvOf 0 hdnz hd⟩
    · exact Submodule.subset_span ⟨1, @hvOf 1 hdnz hd⟩
    · exact Submodule.subset_span ⟨2, @hvOf 2 hdnz hd⟩
    · exact Submodule.subset_span ⟨3, @hvOf 3 hdnz hd⟩
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp (hS₁_le hf₁)
  let c (i : Fin 4) : ℂ := if (2 ^ i.1) * M ∣ N then c₀ i else 0
  have hc_sum : ∑ i : Fin 4, c i • vOf i = f₁ := by
    rw [← hc₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [c, vOf]; split_ifs <;> simp
  refine ⟨M, hM0, hMN, g, hgχ, c, fun i hi ↦ by simp [c, hi], ?_, fun n hn ↦ ?_⟩
  · by_contra! hall
    exact hF0 (by rw [← hc_sum]; simp [hall])
  · -- Linear functional `f ↦ periodMap ℂ (Gamma1 N) hk f (symbol ∞ 0 (X_0^n X_1^(w - n)))`.
    let Pn : homogeneousSubmodule (Fin 2) ℂ w :=
      ⟨MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ (w - n), by
        simpa [Nat.add_sub_cancel' hn] using
          (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) n).mul (isHomogeneous_X_pow 1 (w - n))⟩
    let sym := symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ) Pn
    let φn : CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ℂ :=
      { toFun := fun u ↦ periodMap ℂ (Gamma1 N) hk u sym
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    have hφn (u : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
        φn u = ((n.factorial : ℂ) / (-2 * Real.pi * I) ^ (n + 1)) *
          ModularForm.L (by omega) u (n + 1) := by
      change periodMap ℂ (Gamma1 N) hk u sym = _
      dsimp only [sym]
      rw [periodMap_symbol]
      have hint : periodIntegrand u Pn = fun τ ↦ u τ * (τ : ℂ) ^ n := by
        ext τ; simp [Pn, periodIntegrand_apply]
      rw [hint, cuspIntegral_mul_pow_zero_infty_eq_L (by omega)]
    have hc_const : ((n.factorial : ℂ) / (-2 * Real.pi * I) ^ (n + 1)) ≠ 0 :=
      div_ne_zero (by exact_mod_cast n.factorial_ne_zero)
        (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num)
          (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero))
    have hlin := congrArg φn hc_sum.symm
    rw [map_sum, hφn f₁] at hlin
    have hterm (i : Fin 4) :
        φn (c i • vOf i) = ((n.factorial : ℂ) / (-2 * Real.pi * I) ^ (n + 1)) *
          (c i * ((2 : ℂ) ^ (-((n : ℂ) + 1))) ^ i.1 *
            ModularForm.L (by omega) g.toCuspForm (n + 1)) := by
      rw [_root_.map_smul, smul_eq_mul]
      dsimp [c, vOf]
      split_ifs with hd
      · let _ : NeZero (2 ^ i.1) := ⟨pow_ne_zero i.1 (by decide)⟩
        rw [hφn, L_levelRaise_eq hd (by omega) g.toCuspForm n]
        have hpow : ∀ m : ℕ, (((2 ^ m : ℕ) : ℂ) ^ (-((n : ℂ) + 1))) =
            ((2 : ℂ) ^ (-((n : ℂ) + 1))) ^ m := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ, pow_succ, ← ih, Nat.cast_mul,
              show ((2 ^ m : ℕ) : ℂ) = (((2 ^ m : ℕ) : ℝ) : ℂ) by norm_cast,
              show ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
              Complex.mul_cpow_ofReal_nonneg (by positivity) (by norm_num),
              Complex.ofReal_natCast, Complex.ofReal_ofNat]
        rw [hpow i.1]; ring
      · simp
    simp_rw [hterm, ← Finset.mul_sum] at hlin
    rw [Finset.sum_mul]
    exact mul_left_cancel₀ hc_const hlin

private lemma two_cpow_neg_injective :
    Function.Injective (fun s : ℕ ↦ (2 : ℂ) ^ (-(s : ℂ))) := by
  intro s₁ s₂ h
  have hn := congrArg Norm.norm h
  have hnorm (s : ℕ) : ‖(2 : ℂ) ^ (-(s : ℂ))‖ = (2 : ℝ) ^ (-(s : ℝ)) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  rw [hnorm, hnorm] at hn
  have hlog := congrArg Real.log hn
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  exact Nat.cast_injective (neg_injective (mul_right_cancel₀ hlog2 hlog))

private lemma coeffs_eq_zero_of_roots {r : ℕ} (_hr : r ≤ 3) (c : Fin 4 → ℂ)
    (hc_vanish : ∀ i : Fin 4, r < i.1 → c i = 0)
    (sOf : Fin (r + 1) → ℕ) (hs_inj : Function.Injective sOf)
    (heval : ∀ j : Fin (r + 1),
      ∑ i : Fin 4, c i * ((2 : ℂ) ^ (-(sOf j : ℂ))) ^ i.1 = 0) :
    ∀ i : Fin 4, c i = 0 := by
  let P : ℂ[X] := ∑ i : Fin 4, Polynomial.C (c i) * Polynomial.X ^ i.1
  have hdeg : P.natDegree ≤ r := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    by_cases hi : i.1 ≤ r
    · exact (Polynomial.natDegree_C_mul_X_pow_le (c i) i.1).trans hi
    · rw [hc_vanish i (by omega), map_zero, zero_mul, Polynomial.natDegree_zero]
      exact Nat.zero_le r
  have hp0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (two_cpow_neg_injective.comp hs_inj) (fun j ↦ ?_)
      (by rw [Fintype.card_fin]; omega)
    dsimp [P]
    simp [Polynomial.eval_finsetSum, heval j]
  intro i
  have hci : P.coeff i.1 = c i := by
    dsimp [P]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, ← Fin.ext_iff]
    simp
  rw [← hci, hp0, Polynomial.coeff_zero]

private lemma newform_level_weight_lower_bounds {M k : ℕ} [NeZero M] (hk4 : 4 ≤ k)
    (hkeven : Even k) (g : Newform M (k : ℤ)) (hgχ : g.χ = 1) :
    (M = 1 → 12 ≤ k) ∧ (M = 2 → 8 ≤ k) ∧ (M = 4 → 6 ≤ k) := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_, fun hM ↦ ?_⟩
  · subst hM
    have h12 : (12 : ℤ) ≤ (k : ℤ) := g.twelve_le_weight
    omega
  · subst hM
    by_contra hk_lt
    have hk_cases : k = 4 ∨ k = 6 := by obtain ⟨m, rfl⟩ := hkeven; omega
    have hmem : g.toCuspForm ∈ cuspFormCharSpace (N := 2) (k : ℤ) 1 :=
      hgχ ▸ g.mem_charSpace
    let f0 := cuspFormCharSpaceOneEquiv 2 (k : ℤ) ⟨g.toCuspForm, hmem⟩
    have hf0_ne : f0 ≠ 0 := fun h0 ↦ g.ne_zero <| by
      have := congrArg (fun x ↦ ((cuspFormCharSpaceOneEquiv 2 (k : ℤ)).symm x).1) h0
      simpa [f0] using this
    rcases hk_cases with rfl | rfl
    · have _ := subsingleton_cuspForm_gamma0_two_four_six.1
      exact hf0_ne (Subsingleton.elim _ _)
    · have _ := subsingleton_cuspForm_gamma0_two_four_six.2
      exact hf0_ne (Subsingleton.elim _ _)
  · subst hM
    by_contra hk_lt
    obtain rfl : k = 4 := by obtain ⟨m, rfl⟩ := hkeven; omega
    have hmem : g.toCuspForm ∈ cuspFormCharSpace (N := 4) 4 1 := hgχ ▸ g.mem_charSpace
    let f0 := cuspFormCharSpaceOneEquiv 4 4 ⟨g.toCuspForm, hmem⟩
    have hf0_ne : f0 ≠ 0 := fun h0 ↦ g.ne_zero <| by
      have := congrArg (fun x ↦ ((cuspFormCharSpaceOneEquiv 4 4).symm x).1) h0
      simpa [f0] using this
    have _ := subsingleton_cuspForm_gamma0_four_weight_four
    exact hf0_ne (Subsingleton.elim _ _)

private lemma L_cuspFormCharSpaceOneEquiv_eq {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (x : cuspFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ)) (n : ℕ) :
    ModularForm.L hk (cuspFormCharSpaceOneEquiv N k x) (n + 1) = ModularForm.L hk x.1 (n + 1) := by
  have hΛ : ModularForm.Λ hk (cuspFormCharSpaceOneEquiv N k x) (n + 1) =
      ModularForm.Λ hk x.1 (n + 1) := by
    rw [CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin, coe_cuspFormCharSpaceOneEquiv_apply x]
  have hc_ne : ((n.factorial : ℂ) / (2 * Real.pi) ^ (n + 1)) ≠ 0 :=
    div_ne_zero (by exact_mod_cast n.factorial_ne_zero)
      (pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne'))
  rw [ModularForm.Λ_natCast_add_one, ModularForm.Λ_natCast_add_one] at hΛ
  exact mul_left_cancel₀ hc_ne hΛ

private lemma evenLevelPeriodPolynomial_injective_of_four_or_eight {N w : ℕ} [NeZero N]
    (hN : N = 4 ∨ N = 8) {k : ℤ} (hk : k = w + 2) (hw : Even w) (hw₀ : w ≠ 0) :
    Function.Injective (evenLevelPeriodPolynomial (N := N) hk hw) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hker_ne
  set K_sub := (LinearMap.ker (evenLevelPeriodPolynomial (N := N) hk hw)).comap
    (cuspFormCharSpaceOneEquiv N k).toLinearMap
  have hK_ne : K_sub ≠ ⊥ := by
    intro hbot; apply hker_ne; rw [eq_bot_iff]; intro f hf
    have hmem : (cuspFormCharSpaceOneEquiv N k).symm f ∈ K_sub := by simp [K_sub, hf]
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrArg (cuspFormCharSpaceOneEquiv N k) hmem
  have hK_inv : ∀ (p : ℕ) (hp : p.Prime), Nat.Coprime p N →
      ∀ x ∈ K_sub, heckeRingHomCuspCharSpace k 1 (heckeTGeneratorGamma0 N p) x ∈ K_sub := by
    intro p hp hpN x hx
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearMap.mem_ker] at hx ⊢
    obtain ⟨ξ, hξ⟩ := exists_periodRelation ℂ (p : ℤ)
    apply Subtype.ext
    have heq := levelPeriodAction_evenLevelPeriodPolynomial hk hw hp hpN hξ
      (cuspFormCharSpaceOneEquiv N k x)
    rw [LinearEquiv.symm_apply_apply, heckeTCompositeGamma0_prime N hp] at heq
    rw [← heq, hx, ZeroMemClass.coe_zero, map_zero]
  obtain ⟨F, hFχ, hF0, hF_mem, a, hF_eig⟩ :=
    exists_joint_eigenvector_of_invariant K_sub hK_ne hK_inv
  obtain ⟨M, hM0, hMN, g, hgχ, c, hc_supp, ⟨i₀, hci₀⟩, hL_comb⟩ :=
    span_two_pow_levelRaise_of_eigenvector hN hk hFχ hF0 hF_eig
  have hf_ker : evenLevelPeriodPolynomial (N := N) hk hw
      (cuspFormCharSpaceOneEquiv N k ⟨F, hFχ⟩) = 0 := hF_mem
  have hF_L0 : ∀ n ≤ w, Even (w - n) →
      ModularForm.L (by omega) F (n + 1) = 0 := fun n hn hpar ↦ by
    rw [← L_cuspFormCharSpaceOneEquiv_eq (by omega) ⟨F, hFχ⟩ n]
    exact L_eq_zero_of_evenLevelPeriodPolynomial_eq_zero hk hw hf_ker hn hpar
  obtain ⟨k_nat, rfl⟩ : ∃ k_nat : ℕ, k = (k_nat : ℤ) := ⟨w + 2, by omega⟩
  have hk_nat : k_nat = w + 2 := by omega
  have hk4 : 4 ≤ k_nat := by obtain ⟨mw, hmw⟩ := hw; omega
  have hkeven : Even k_nat := hk_nat ▸ hw.add even_two
  obtain ⟨hM1, hM2, hM4⟩ := newform_level_weight_lower_bounds hk4 hkeven g hgχ
  -- Helper: at any odd `s = n + 1` with `n ≤ w` and `s ≠ k_nat / 2`, the polynomial sum vanishes.
  have hroot_at (n : ℕ) (hn : n ≤ w) (hpar : Even (w - n)) (hne : n + 1 ≠ k_nat / 2) :
      ∑ i : Fin 4, c i * ((2 : ℂ) ^ (-((n + 1 : ℕ) : ℂ))) ^ i.1 = 0 := by
    have h0 := hF_L0 n hn hpar
    rw [hL_comb n hn] at h0
    have hL_ne := newform_L_ne_zero_of_ne_half hk4 hkeven g hgχ (s := n + 1)
      (by omega) (by omega) hne
    have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
    rw [← hcast] at h0
    exact (mul_eq_zero.mp h0).resolve_right hL_ne
  rcases dvd_four_or_eight_cases hN hMN with rfl | rfl | rfl | rfl
  · -- `M = 1`, `k_nat ≥ 12`: `4` odd critical integers `1, 3, w - 1, w + 1` avoid `k_nat / 2`.
    have hw10 : 10 ≤ w := by have := hM1 rfl; omega
    let sOf : Fin 4 → ℕ := ![1, 3, w - 1, w + 1]
    have hall0 := coeffs_eq_zero_of_roots (r := 3) le_rfl c (fun i hi ↦ by omega) sOf
      (by intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [sOf] at hab <;> omega)
      (fun j ↦ by
        fin_cases j
        · exact hroot_at 0 (by omega) (by simpa) (by omega)
        · exact hroot_at 2 (by omega) (by obtain ⟨m, rfl⟩ := hw; exact ⟨m - 1, by omega⟩)
            (by omega)
        · have h := hroot_at (w - 2) (by omega)
            (by rw [show w - (w - 2) = 2 by omega]; exact even_two) (by omega)
          simpa [sOf, show w - 2 + 1 = w - 1 by omega] using h
        · exact hroot_at w le_rfl (by simp) (by omega))
    exact hci₀ (hall0 i₀)
  · -- `M = 2`, `k_nat ≥ 8` (`w ≥ 6`), `2^i * 2 ∣ 8 ⟹ i ≤ 2`: `3` odd points `1, 3, w + 1`.
    have hw6 : 6 ≤ w := by have := hM2 rfl; omega
    let sOf : Fin 3 → ℕ := ![1, 3, w + 1]
    have hall0 := coeffs_eq_zero_of_roots (r := 2) (by omega) c
      (fun i hi ↦ hc_supp i fun hd ↦ by
        have : i.1 = 3 := by omega
        rw [this] at hd
        rcases hN with rfl | rfl <;> omega)
      sOf
      (by intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [sOf] at hab <;> omega)
      (fun j ↦ by
        fin_cases j
        · exact hroot_at 0 (by omega) (by simpa) (by omega)
        · exact hroot_at 2 (by omega) (by obtain ⟨m, rfl⟩ := hw; exact ⟨m - 1, by omega⟩)
            (by omega)
        · exact hroot_at w le_rfl (by simp) (by omega))
    exact hci₀ (hall0 i₀)
  · -- `M = 4`, `k_nat ≥ 6` (`w ≥ 4`), `2^i * 4 ∣ 8 ⟹ i ≤ 1`: `2` odd points `1, w + 1`.
    have hw4 : 4 ≤ w := by have := hM4 rfl; omega
    let sOf : Fin 2 → ℕ := ![1, w + 1]
    have hall0 := coeffs_eq_zero_of_roots (r := 1) (by omega) c
      (fun i hi ↦ hc_supp i fun hd ↦ by
        have : 2 ≤ i.1 := by omega
        have h16 : 16 ∣ (2 ^ i.1) * 4 := by
          obtain ⟨t, ht⟩ : ∃ t, i.1 = 2 + t := ⟨i.1 - 2, by omega⟩
          rw [ht, pow_add]; exact ⟨2 ^ t, by ring⟩
        rcases hN with rfl | rfl <;> exact absurd (h16.trans hd) (by decide))
      sOf
      (by intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [sOf] at hab <;> omega)
      (fun j ↦ by
        fin_cases j
        · exact hroot_at 0 (by omega) (by simpa) (by omega)
        · exact hroot_at w le_rfl (by simp) (by omega))
    exact hci₀ (hall0 i₀)
  · -- `M = 8`, `2^i * 8 ∣ N ⟹ N = 8 ∧ i = 0`: `1` odd point `w + 1`.
    let sOf : Fin 1 → ℕ := ![w + 1]
    have hall0 := coeffs_eq_zero_of_roots (r := 0) (by omega) c
      (fun i hi ↦ hc_supp i fun hd ↦ by
        have h16 : 16 ∣ (2 ^ i.1) * 8 := by
          obtain ⟨t, ht⟩ : ∃ t, i.1 = 1 + t := ⟨i.1 - 1, by omega⟩
          rw [ht, pow_add]; exact ⟨2 ^ t, by ring⟩
        rcases hN with rfl | rfl <;> exact absurd (h16.trans hd) (by decide))
      sOf (fun a b _ ↦ Subsingleton.elim (α := Fin 1) a b)
      (fun j ↦ by fin_cases j; exact hroot_at w le_rfl (by simp) (by omega))
    exact hci₀ (hall0 i₀)

/-- Injectivity of `evenLevelPeriodPolynomial` on `S_k(Γ₀(4))` for positive even `w`. -/
theorem evenLevelPeriodPolynomial_injective_four {w : ℕ} {k : ℤ} (hk : k = w + 2)
    (hw : Even w) (hw₀ : w ≠ 0) :
    Function.Injective (evenLevelPeriodPolynomial (N := 4) hk hw) :=
  evenLevelPeriodPolynomial_injective_of_four_or_eight (Or.inl rfl) hk hw hw₀

/-- Injectivity of `evenLevelPeriodPolynomial` on `S_k(Γ₀(8))` for positive even `w`. -/
theorem evenLevelPeriodPolynomial_injective_eight {w : ℕ} {k : ℤ} (hk : k = w + 2)
    (hw : Even w) (hw₀ : w ≠ 0) :
    Function.Injective (evenLevelPeriodPolynomial (N := 8) hk hw) :=
  evenLevelPeriodPolynomial_injective_of_four_or_eight (Or.inr rfl) hk hw hw₀

private lemma disjoint_range_even_boundary {N m : ℕ} [NeZero N] (hN : N = 4 ∨ N = 8)
    {k : ℤ} {w : ℕ} (hk : k = w + 2) (hw : Even w) (hw₀ : w ≠ 0) (eOf : Fin m → ℕ) :
    Disjoint (LinearMap.range (evenLevelPeriodPolynomial (N := N) hk hw))
      (Submodule.span ℂ (Set.range fun i : Fin m ↦ boundaryPeriodPoly N (eOf i) w hw)) := by
  rw [Submodule.disjoint_def]
  intro v hv_r hv_b
  obtain ⟨f, rfl⟩ := hv_r
  by_cases hf0 : f = 0
  · rw [hf0, map_zero]
  exfalso
  set F₀ := (cuspFormCharSpaceOneEquiv N k).symm f
  have hF0 : (F₀ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ≠ 0 := fun h0 ↦
    hf0 (by simpa [F₀] using congrArg (cuspFormCharSpaceOneEquiv N k) (Subtype.ext h0 : F₀ = 0))
  -- For every odd prime `p` (`Coprime p N`), `T_p F₀ = (1 + p^(w+1)) • F₀`.
  have heig_all : ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) (F₀ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
        (1 + (p : ℂ) ^ (w + 1)) • (F₀ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) := by
    intro p hp hpN
    obtain ⟨ξ, hξ⟩ := exists_periodRelation ℂ (p : ℤ)
    have hnu : IsUnit (((p : ℤ) : ZMod N)) := by
      rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN
    have hb_act : levelPeriodAction hw hnu ξ (evenLevelPeriodPolynomial hk hw f).1 =
        (1 + (p : ℂ) ^ (w + 1)) • (evenLevelPeriodPolynomial hk hw f).1 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hv_b
      have hc_val := congrArg Subtype.val hc.symm
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hc_val
      rw [hc_val, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.map_smul, levelPeriodAction_boundaryPeriodPoly hw hp hpN hξ, smul_comm]
    have hf_act := levelPeriodAction_evenLevelPeriodPolynomial hk hw hp hpN hξ f
    rw [hb_act, ← Submodule.coe_smul, ← _root_.map_smul] at hf_act
    have hinj := evenLevelPeriodPolynomial_injective_of_four_or_eight hN hk hw hw₀
      (Subtype.ext hf_act.symm)
    have hchar := congrArg (cuspFormCharSpaceOneEquiv N k).symm hinj
    rw [LinearEquiv.symm_apply_apply, _root_.map_smul] at hchar
    have hcoe := congrArg Subtype.val hchar
    rwa [heckeTCompositeGamma0_prime N hp,
      coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k 1 hp F₀, Submodule.coe_smul] at hcoe
  obtain ⟨M, hM0, hMN, g, hg_eig⟩ :=
    Newform.exists_newform_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul hF0 heig_all
  -- Contradict `LSeriesSummable` of `g.toCuspForm` at `s = w + 1` on a large odd prime `p`.
  have hw2 : 2 ≤ w := by obtain ⟨t, rfl⟩ := hw; omega
  have hk_real : (k : ℝ) = (w : ℝ) + 2 := by exact_mod_cast hk
  have hsum := CuspForm.LSeriesSummable_qExpansion_coeff g.toCuspForm (s := ((w + 1 : ℕ) : ℂ))
    (by simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re,
          Complex.one_re, hk_real]
        have : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
        linarith)
  rw [strictWidthInfty_Gamma1] at hsum
  have htend : Tendsto
      (fun n : ℕ ↦ (LSeries.term (fun m ↦ (qExpansion 1 g.toCuspForm).coeff m)
        ((w + 1 : ℕ) : ℂ) n).re) atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp hsum.tendsto_atTop_zero
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 1 zero_lt_one)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max B₀ 3)
  have hp3 : 3 ≤ p := (le_max_right B₀ 3).trans hp_ge
  have hp2 : p ≠ 2 := by omega
  have hpN : Nat.Coprime p N := by
    have hunit := isUnit_odd_prime_zmod hN hp_prime hp2
    rwa [Int.cast_natCast, ZMod.isUnit_iff_coprime] at hunit
  have hlt : (LSeries.term (fun m ↦ (qExpansion 1 g.toCuspForm).coeff m)
      ((w + 1 : ℕ) : ℂ) p).re < 1 := hB₀ p ((le_max_left B₀ 3).trans hp_ge)
  have hcoeff_p : (qExpansion 1 g.toCuspForm).coeff p = 1 + (p : ℂ) ^ (w + 1) := by
    have h1 := g.qExpansion_coeff_eq_eigenvalue ⟨p, hp_prime.pos⟩ (hpN.coprime_dvd_right hMN)
    exact h1.trans (hg_eig p hp_prime hpN)
  have hge : 1 ≤ (LSeries.term (fun m ↦ (qExpansion 1 g.toCuspForm).coeff m)
      ((w + 1 : ℕ) : ℂ) p).re := by
    rw [LSeries.term_of_ne_zero hp_prime.ne_zero, hcoeff_p, Complex.cpow_natCast,
      show (1 + (p : ℂ) ^ (w + 1)) / (p : ℂ) ^ (w + 1) =
        ((((1 : ℝ) + (p : ℝ) ^ (w + 1)) / (p : ℝ) ^ (w + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, one_le_div (by positivity)]
    linarith
  linarith

/-- Exact dimension `dim S_k(Γ₀(4)) = w / 2 - 1` for `k = w + 2` with positive even `w`. -/
theorem finrank_cuspForm_gamma0_four_eq {w : ℕ} {k : ℤ} (hk : k = w + 2)
    (hw : Even w) (hw₀ : w ≠ 0) :
    finrank ℂ (CuspForm ((Gamma0 4).map (mapGL ℝ)) k) = w / 2 - 1 := by
  obtain rfl : k = ((w + 2 : ℕ) : ℤ) := by omega
  have hlow := finrank_cuspForm_gamma0_four_ge hw hw₀
  have _ : Module.Finite ℂ (CuspForm ((Gamma0 4).map (mapGL ℝ)) ((w + 2 : ℕ) : ℤ)) :=
    (cuspFormCharSpaceOneEquiv 4 ((w + 2 : ℕ) : ℤ)).finiteDimensional
  set R := LinearMap.range (evenLevelPeriodPolynomial (N := 4) hk hw)
  set B := Submodule.span ℂ (Set.range fun i : Fin 3 ↦ boundaryPeriodPoly 4 (![1, 2, 4] i) w hw)
  have hdisj := disjoint_range_even_boundary (Or.inl rfl) hk hw hw₀ ![1, 2, 4]
  have hR_dim : finrank ℂ R = finrank ℂ (CuspForm ((Gamma0 4).map (mapGL ℝ)) ((w + 2 : ℕ) : ℤ)) :=
    LinearMap.finrank_range_of_inj (evenLevelPeriodPolynomial_injective_four hk hw hw₀)
  have hB_dim : finrank ℂ B = 3 := by
    rw [finrank_span_eq_card (linearIndependent_boundaryPeriodPoly_four hw hw₀), Fintype.card_fin]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq R B
  rw [hdisj.eq_bot, finrank_bot, add_zero, hR_dim, hB_dim] at hsup
  have hle : finrank ℂ ↥(R ⊔ B) ≤ finrank ℂ (EvenLevelPeriodPolynomials 4 ℂ w) :=
    Submodule.finrank_le _
  have hW_dim := (finrank_LevelPeriodPolynomials_four (K := ℂ) hw hw₀).2.1
  omega

/-- Exact dimension `dim S_k(Γ₀(8)) = w - 1` for `k = w + 2` with positive even `w`. -/
theorem finrank_cuspForm_gamma0_eight_eq {w : ℕ} {k : ℤ} (hk : k = w + 2)
    (hw : Even w) (hw₀ : w ≠ 0) :
    finrank ℂ (CuspForm ((Gamma0 8).map (mapGL ℝ)) k) = w - 1 := by
  obtain rfl : k = ((w + 2 : ℕ) : ℤ) := by omega
  have hlow := finrank_cuspForm_gamma0_eight_ge hw hw₀
  have _ : Module.Finite ℂ (CuspForm ((Gamma0 8).map (mapGL ℝ)) ((w + 2 : ℕ) : ℤ)) :=
    (cuspFormCharSpaceOneEquiv 8 ((w + 2 : ℕ) : ℤ)).finiteDimensional
  set R := LinearMap.range (evenLevelPeriodPolynomial (N := 8) hk hw)
  set B := Submodule.span ℂ
    (Set.range fun i : Fin 4 ↦ boundaryPeriodPoly 8 (![1, 2, 4, 8] i) w hw)
  have hdisj := disjoint_range_even_boundary (Or.inr rfl) hk hw hw₀ ![1, 2, 4, 8]
  have hR_dim : finrank ℂ R = finrank ℂ (CuspForm ((Gamma0 8).map (mapGL ℝ)) ((w + 2 : ℕ) : ℤ)) :=
    LinearMap.finrank_range_of_inj (evenLevelPeriodPolynomial_injective_eight hk hw hw₀)
  have hB_dim : finrank ℂ B = 4 := by
    rw [finrank_span_eq_card (linearIndependent_boundaryPeriodPoly_eight hw hw₀), Fintype.card_fin]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq R B
  rw [hdisj.eq_bot, finrank_bot, add_zero, hR_dim, hB_dim] at hsup
  have hle : finrank ℂ ↥(R ⊔ B) ≤ finrank ℂ (EvenLevelPeriodPolynomials 8 ℂ w) :=
    Submodule.finrank_le _
  have hW_dim := (finrank_LevelPeriodPolynomials_eight (K := ℂ) hw hw₀).2.1
  omega

private def rTwoEight : ℕ → ℤ
  | 1 => 8
  | 2 => 8
  | _ => 0

private def rEightFour : ℕ → ℤ
  | 2 => 4
  | 4 => 4
  | _ => 0

private lemma divisors_two' : (2 : ℕ).divisors = {1, 2} := by decide

private lemma newform_two_eight_L_four_ne_zero (g : Newform 2 8) (hgχ : g.χ = 1) :
    ModularForm.L (by decide : (0 : ℤ) < 8) g.toCuspForm 4 ≠ 0 := by
  have hN28 : IsNewmanEtaQuotient rTwoEight 2 (8 : ℤ) := by
    refine ⟨by decide, ?_, ⟨1, ?_⟩, ⟨1, ?_⟩⟩ <;> (rw [divisors_two']; simp [rTwoEight])
  have hsq28 : IsSquare (etaQuotientDisc rTwoEight 2 (8 : ℤ)) := by
    refine ⟨1, ?_⟩; rw [etaQuotientDisc_def, divisors_two']; decide
  have hord28 : ∀ c ∈ (2 : ℕ).divisors, 0 < ligozatCuspOrder rTwoEight 2 c := by
    intro c hc; rw [divisors_two'] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · rw [ligozatCuspOrder_def, divisors_two']; simp [rTwoEight]; norm_num
    · rw [Finset.mem_singleton.mp hc, ligozatCuspOrder_def, divisors_two']
      simp [rTwoEight]; norm_num
  let C28 : CuspForm ((Gamma0 2).map (mapGL ℝ)) 8 := etaCuspForm hN28 hsq28 hord28
  have hv : ∑ d ∈ (2 : ℕ).divisors, (d : ℤ) * rTwoEight d = 24 * (1 : ℕ) := by
    rw [divisors_two']; decide
  have ha1 : (qExpansion 1 C28).coeff 1 = 1 := etaQuotient_qExpansion_coeff_leading hv
  have hC28_ne : C28 ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℝ) ∈ ((Gamma0 2).map (mapGL ℝ)).strictPeriods :=
      (Gamma1_map_le_Gamma0_map 2) (one_mem_strictPeriods_Gamma1_map 2)
    have hq := congrArg (CuspForm.qExpansionCoeffₗ (k := 8) one_pos h1 1) h0
    rw [CuspForm.qExpansionCoeffₗ_apply, ha1, map_zero] at hq
    exact one_ne_zero hq
  have _ : Module.Finite ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) 8) :=
    (cuspFormCharSpaceOneEquiv 2 8).finiteDimensional
  have hspan_top : Submodule.span ℂ ({C28} : Set _) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h1 := finrank_span_singleton (K := ℂ) hC28_ne
    have h2 := finrank_cuspForm_gamma0_two_eight_le_one
    have h3 : finrank ℂ ↥(Submodule.span ℂ ({C28} : Set _)) ≤
        finrank ℂ (CuspForm ((Gamma0 2).map (mapGL ℝ)) 8) := Submodule.finrank_le _
    omega
  let fg := cuspFormCharSpaceOneEquiv 2 8 ⟨g.toCuspForm, hgχ ▸ g.mem_charSpace⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_top.symm ▸ Submodule.mem_top : fg ∈ _)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_smul] at hc
    have h0 := congrArg (fun x ↦ ((cuspFormCharSpaceOneEquiv 2 8).symm x).1) hc.symm
    exact g.ne_zero (by simpa [fg] using h0)
  have hL_C28 := etaQuotient_L_central_ne_zero (k := 8) (by decide) hN28 hsq28 hord28 hv 3
  have hcoe : ⇑g.toCuspForm = ⇑(c • C28) := by
    rw [hc]; exact (coe_cuspFormCharSpaceOneEquiv_apply ⟨g.toCuspForm, _⟩).symm
  have hΛ_eq : ModularForm.Λ (by decide) g.toCuspForm (((3 : ℕ) : ℂ) + 1) =
      c * ModularForm.Λ (by decide) C28 (((3 : ℕ) : ℂ) + 1) := by
    rw [CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
    have hfn : (fun t : ℝ ↦ g.toCuspForm (ofComplex (I * t))) =
        (fun t : ℝ ↦ c • C28 (ofComplex (I * t))) := by
      ext t; rw [hcoe]; rfl
    rw [hfn, mellin_const_smul, smul_eq_mul]
  rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Ne,
    ← ModularForm.Λ_natCast_add_one_eq_zero_iff, hΛ_eq]
  rw [Ne, ← ModularForm.Λ_natCast_add_one_eq_zero_iff] at hL_C28
  exact mul_ne_zero hc_ne hL_C28

private lemma oddLevelPeriodPolynomial_injective_of_four_or_eight {N w : ℕ} [NeZero N]
    (hN : N = 4 ∨ N = 8) {k : ℤ} (hk : k = w + 2) (hw : Even w) (hw₀ : w ≠ 0) :
    Function.Injective (oddLevelPeriodPolynomial (N := N) hk hw) := by
  -- Handle `(N = 8, w = 2)` (`k = 4`, `dim = 1`, spanned by `C_4 = η(2τ)^4 η(4τ)^4`) directly.
  by_cases h84 : N = 8 ∧ w = 2
  · obtain ⟨rfl, rfl⟩ := h84
    obtain rfl : k = 4 := by omega
    have hN84 : IsNewmanEtaQuotient rEightFour 8 (4 : ℤ) := by
      refine ⟨by decide, ?_, ⟨1, ?_⟩, ⟨1, ?_⟩⟩ <;> (rw [divisors_eight']; simp [rEightFour])
    have hsq84 : IsSquare (etaQuotientDisc rEightFour 8 (4 : ℤ)) := by
      refine ⟨1, ?_⟩; rw [etaQuotientDisc_def, divisors_eight']; decide
    have hord84 : ∀ c ∈ (8 : ℕ).divisors, 0 < ligozatCuspOrder rEightFour 8 c := by
      intro c hc; rw [divisors_eight'] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [ligozatCuspOrder_def, divisors_eight']; simp [rEightFour]; norm_num
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · rw [ligozatCuspOrder_def, divisors_eight']; simp [rEightFour]; norm_num
        · rcases Finset.mem_insert.mp hc with rfl | hc
          · rw [ligozatCuspOrder_def, divisors_eight']; simp [rEightFour]; norm_num
          · rw [Finset.mem_singleton.mp hc, ligozatCuspOrder_def, divisors_eight']
            simp [rEightFour]; norm_num
    let C84 : CuspForm ((Gamma0 8).map (mapGL ℝ)) 4 := etaCuspForm hN84 hsq84 hord84
    have hv : ∑ d ∈ (8 : ℕ).divisors, (d : ℤ) * rEightFour d = 24 * (1 : ℕ) := by
      rw [divisors_eight']; decide
    have ha1 : (qExpansion 1 C84).coeff 1 = 1 := etaQuotient_qExpansion_coeff_leading hv
    have hC84_ne : C84 ≠ 0 := fun h0 ↦ by
      have h1 : (1 : ℝ) ∈ ((Gamma0 8).map (mapGL ℝ)).strictPeriods :=
        (Gamma1_map_le_Gamma0_map 8) (one_mem_strictPeriods_Gamma1_map 8)
      have hq := congrArg (CuspForm.qExpansionCoeffₗ (k := 4) one_pos h1 1) h0
      rw [CuspForm.qExpansionCoeffₗ_apply, ha1, map_zero] at hq
      exact one_ne_zero hq
    have _ : Module.Finite ℂ (CuspForm ((Gamma0 8).map (mapGL ℝ)) 4) :=
      (cuspFormCharSpaceOneEquiv 8 4).finiteDimensional
    have hspan_top : Submodule.span ℂ ({C84} : Set _) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton (K := ℂ) hC84_ne, finrank_cuspForm_gamma0_eight_eq hk hw hw₀]
    have hL2 := etaQuotient_L_central_ne_zero (k := 4) (by decide) hN84 hsq84 hord84 hv 1
    have hrC84 : oddLevelPeriodPolynomial (N := 8) hk hw C84 ≠ 0 := fun h0 ↦
      hL2 (L_eq_zero_of_oddLevelPeriodPolynomial_eq_zero hk hw h0 (n := 1) (by omega) odd_one)
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      (hspan_top.symm ▸ Submodule.mem_top : f ∈ _)
    rw [LinearMap.mem_ker, _root_.map_smul, smul_eq_zero] at hf
    rcases hf with rfl | h0
    · simp
    · exact absurd h0 hrC84
  -- Handle `(N = 4, w = 2)` (`k = 4`, `Subsingleton`) directly.
  by_cases h44 : N = 4 ∧ w = 2
  · obtain ⟨rfl, rfl⟩ := h44
    obtain rfl : k = 4 := by omega
    have _ := subsingleton_cuspForm_gamma0_four_weight_four
    exact Function.injective_of_subsingleton _
  -- Now `w ≥ 4` (`k ≥ 6`).
  have hw4 : 4 ≤ w := by
    obtain ⟨m, rfl⟩ := hw
    rcases hN with rfl | rfl <;> omega
  rw [← LinearMap.ker_eq_bot]
  by_contra hker_ne
  set K_sub := (LinearMap.ker (oddLevelPeriodPolynomial (N := N) hk hw)).comap
    (cuspFormCharSpaceOneEquiv N k).toLinearMap
  have hK_ne : K_sub ≠ ⊥ := by
    intro hbot; apply hker_ne; rw [eq_bot_iff]; intro f hf
    have hmem : (cuspFormCharSpaceOneEquiv N k).symm f ∈ K_sub := by simp [K_sub, hf]
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrArg (cuspFormCharSpaceOneEquiv N k) hmem
  have hK_inv : ∀ (p : ℕ) (hp : p.Prime), Nat.Coprime p N →
      ∀ x ∈ K_sub, heckeRingHomCuspCharSpace k 1 (heckeTGeneratorGamma0 N p) x ∈ K_sub := by
    intro p hp hpN x hx
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearMap.mem_ker] at hx ⊢
    obtain ⟨ξ, hξ⟩ := exists_periodRelation ℂ (p : ℤ)
    apply Subtype.ext
    have heq := levelPeriodAction_oddLevelPeriodPolynomial hk hw hp hpN hξ
      (cuspFormCharSpaceOneEquiv N k x)
    rw [LinearEquiv.symm_apply_apply, heckeTCompositeGamma0_prime N hp] at heq
    rw [← heq, hx, ZeroMemClass.coe_zero, map_zero]
  obtain ⟨F, hFχ, hF0, hF_mem, a, hF_eig⟩ :=
    exists_joint_eigenvector_of_invariant K_sub hK_ne hK_inv
  obtain ⟨M, hM0, hMN, g, hgχ, c, hc_supp, ⟨i₀, hci₀⟩, hL_comb⟩ :=
    span_two_pow_levelRaise_of_eigenvector hN hk hFχ hF0 hF_eig
  have hf_ker : oddLevelPeriodPolynomial (N := N) hk hw
      (cuspFormCharSpaceOneEquiv N k ⟨F, hFχ⟩) = 0 := hF_mem
  have hF_L0 : ∀ n ≤ w, Odd (w - n) →
      ModularForm.L (by omega) F (n + 1) = 0 := fun n hn hpar ↦ by
    rw [← L_cuspFormCharSpaceOneEquiv_eq (by omega) ⟨F, hFχ⟩ n]
    exact L_eq_zero_of_oddLevelPeriodPolynomial_eq_zero hk hw hf_ker hn hpar
  obtain ⟨k_nat, rfl⟩ : ∃ k_nat : ℕ, k = (k_nat : ℤ) := ⟨w + 2, by omega⟩
  have hk_nat : k_nat = w + 2 := by omega
  have hk6 : 6 ≤ k_nat := by omega
  have hkeven : Even k_nat := hk_nat ▸ hw.add even_two
  obtain ⟨hM1, hM2, _⟩ := newform_level_weight_lower_bounds (by omega) hkeven g hgχ
  have hroot_at (n : ℕ) (hn : n ≤ w) (hpar : Odd (w - n)) (hne : n + 1 ≠ k_nat / 2) :
      ∑ i : Fin 4, c i * ((2 : ℂ) ^ (-((n + 1 : ℕ) : ℂ))) ^ i.1 = 0 := by
    have h0 := hF_L0 n hn hpar
    rw [hL_comb n hn] at h0
    have hL_ne := newform_L_ne_zero_of_ne_half (by omega) hkeven g hgχ (s := n + 1)
      (by omega) (by omega) hne
    have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
    rw [← hcast] at h0
    exact (mul_eq_zero.mp h0).resolve_right hL_ne
  rcases dvd_four_or_eight_cases hN hMN with rfl | rfl | rfl | rfl
  · -- `M = 1`, `w ≥ 10`: `4` even critical integers `2, 4, w - 2, w` avoid `k_nat / 2`.
    have hw10 : 10 ≤ w := by have := hM1 rfl; omega
    let sOf : Fin 4 → ℕ := ![2, 4, w - 2, w]
    have hall0 := coeffs_eq_zero_of_roots (r := 3) le_rfl c (fun i hi ↦ by omega) sOf
      (by intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [sOf] at hab <;> omega)
      (fun j ↦ by
        fin_cases j
        · exact hroot_at 1 (by omega)
            (by obtain ⟨m, rfl⟩ := hw; exact ⟨m - 1, by omega⟩) (by omega)
        · exact hroot_at 3 (by omega)
            (by obtain ⟨m, rfl⟩ := hw; exact ⟨m - 2, by omega⟩) (by omega)
        · have h := hroot_at (w - 3) (by omega)
            (by rw [show w - (w - 3) = 3 by omega]; decide) (by omega)
          simpa [sOf, show w - 3 + 1 = w - 2 by omega] using h
        · have h := hroot_at (w - 1) (by omega)
            (by rw [show w - (w - 1) = 1 by omega]; exact odd_one) (by omega)
          simpa [sOf, show w - 1 + 1 = w by omega] using h)
    exact hci₀ (hall0 i₀)
  · -- `M = 2`, `w ≥ 6` (`k_nat ≥ 8`), `2^i * 2 ∣ N`.
    have hw6 : 6 ≤ w := by have := hM2 rfl; omega
    by_cases hw8 : 8 ≤ w
    · -- `w ≥ 8` (`k_nat ≥ 10`): `3` even points `2, 4, w` all avoid `k_nat / 2`.
      let sOf : Fin 3 → ℕ := ![2, 4, w]
      have hall0 := coeffs_eq_zero_of_roots (r := 2) (by omega) c
        (fun i hi ↦ hc_supp i fun hd ↦ by
          have : i.1 = 3 := by omega
          rw [this] at hd; rcases hN with rfl | rfl <;> omega)
        sOf
        (by intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [sOf] at hab <;> omega)
        (fun j ↦ by
          fin_cases j
          · exact hroot_at 1 (by omega)
              (by obtain ⟨m, rfl⟩ := hw; exact ⟨m - 1, by omega⟩) (by omega)
          · exact hroot_at 3 (by omega)
              (by obtain ⟨m, rfl⟩ := hw; exact ⟨m - 2, by omega⟩) (by omega)
          · have h := hroot_at (w - 1) (by omega)
              (by rw [show w - (w - 1) = 1 by omega]; exact odd_one) (by omega)
            simpa [sOf, show w - 1 + 1 = w by omega] using h)
      exact hci₀ (hall0 i₀)
    · -- `w = 6` (`k_nat = 8`): points `2, 4, 6`, using `newform_two_eight_L_four_ne_zero` at `4`!
      obtain rfl : w = 6 := by obtain ⟨m, rfl⟩ := hw; omega
      obtain rfl : k_nat = 8 := hk_nat
      let sOf : Fin 3 → ℕ := ![2, 4, 6]
      have hall0 := coeffs_eq_zero_of_roots (r := 2) (by omega) c
        (fun i hi ↦ hc_supp i fun hd ↦ by
          have : i.1 = 3 := by omega
          rw [this] at hd; rcases hN with rfl | rfl <;> omega)
        sOf
        (by intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [sOf] at hab <;> omega)
        (fun j ↦ by
          fin_cases j
          · exact hroot_at 1 (by decide) (by decide) (by decide)
          · have h0 := hF_L0 3 (by decide) (by decide)
            rw [hL_comb 3 (by decide)] at h0
            have hL4 := newform_two_eight_L_four_ne_zero g hgχ
            rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num] at hL4
            have hr := (mul_eq_zero.mp h0).resolve_right hL4
            have hexp : -(((3 : ℕ) : ℂ) + 1) = -((4 : ℕ) : ℂ) := by norm_num
            dsimp [sOf]; rwa [hexp] at hr
          · exact hroot_at 5 (by decide) (by decide) (by decide))
      exact hci₀ (hall0 i₀)
  · -- `M = 4`, `w ≥ 4`: `2` even points `2, w`.
    let sOf : Fin 2 → ℕ := ![2, w]
    have hall0 := coeffs_eq_zero_of_roots (r := 1) (by omega) c
      (fun i hi ↦ hc_supp i fun hd ↦ by
        have h16 : 16 ∣ (2 ^ i.1) * 4 := by
          obtain ⟨t, ht⟩ : ∃ t, i.1 = 2 + t := ⟨i.1 - 2, by omega⟩
          rw [ht, pow_add]; exact ⟨2 ^ t, by ring⟩
        rcases hN with rfl | rfl <;> exact absurd (h16.trans hd) (by decide))
      sOf
      (by intro a b hab; fin_cases a <;> fin_cases b <;> dsimp [sOf] at hab <;> omega)
      (fun j ↦ by
        fin_cases j
        · exact hroot_at 1 (by omega)
            (by obtain ⟨m, rfl⟩ := hw; exact ⟨m - 1, by omega⟩) (by omega)
        · have h := hroot_at (w - 1) (by omega)
            (by rw [show w - (w - 1) = 1 by omega]; exact odd_one) (by omega)
          simpa [sOf, show w - 1 + 1 = w by omega] using h)
    exact hci₀ (hall0 i₀)
  · -- `M = 8`, `w ≥ 4`: `1` even point `w`.
    let sOf : Fin 1 → ℕ := ![w]
    have hall0 := coeffs_eq_zero_of_roots (r := 0) (by omega) c
      (fun i hi ↦ hc_supp i fun hd ↦ by
        have h16 : 16 ∣ (2 ^ i.1) * 8 := by
          obtain ⟨t, ht⟩ : ∃ t, i.1 = 1 + t := ⟨i.1 - 1, by omega⟩
          rw [ht, pow_add]; exact ⟨2 ^ t, by ring⟩
        rcases hN with rfl | rfl <;> exact absurd (h16.trans hd) (by decide))
      sOf (fun a b _ ↦ Subsingleton.elim (α := Fin 1) a b)
      (fun j ↦ by
        fin_cases j
        have h := hroot_at (w - 1) (by omega)
          (by rw [show w - (w - 1) = 1 by omega]; exact odd_one) (by omega)
        simpa [sOf, show w - 1 + 1 = w by omega] using h)
    exact hci₀ (hall0 i₀)

/-- Injectivity of `oddLevelPeriodPolynomial` on `S_k(Γ₀(4))` for positive even `w`. -/
theorem oddLevelPeriodPolynomial_injective_four {w : ℕ} {k : ℤ} (hk : k = w + 2)
    (hw : Even w) (hw₀ : w ≠ 0) :
    Function.Injective (oddLevelPeriodPolynomial (N := 4) hk hw) :=
  oddLevelPeriodPolynomial_injective_of_four_or_eight (Or.inl rfl) hk hw hw₀

/-- Injectivity of `oddLevelPeriodPolynomial` on `S_k(Γ₀(8))` for positive even `w`. -/
theorem oddLevelPeriodPolynomial_injective_eight {w : ℕ} {k : ℤ} (hk : k = w + 2)
    (hw : Even w) (hw₀ : w ≠ 0) :
    Function.Injective (oddLevelPeriodPolynomial (N := 8) hk hw) :=
  oddLevelPeriodPolynomial_injective_of_four_or_eight (Or.inr rfl) hk hw hw₀

/-! ### Section 3: Trace Comparison and Hurwitz Eichler–Selberg Trace Formulas -/

private lemma trace_popaZagierElement_eq_two_mul_hecke_add_boundary {N c : ℕ} [NeZero N]
    (hN : N = 4 ∨ N = 8) {w : ℕ} {k : ℤ} (hk : k = w + 2) (hw : Even w) (hw₀ : w ≠ 0)
    (eOf : Fin c → ℕ)
    (hli_b : LinearIndependent ℂ (fun i : Fin c ↦ boundaryPeriodPoly N (eOf i) w hw))
    (hdim_cusp : finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) =
      finrank ℂ (OddLevelPeriodPolynomials N ℂ w))
    (hdim_even : finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) + c =
      finrank ℂ (EvenLevelPeriodPolynomials N ℂ w))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    LinearMap.trace ℂ (LevelPeriodPolynomials N ℂ w)
        (levelPeriodActionRestrict hw (isUnit_odd_prime_zmod hN hp hp2)
          (exchangeRelations_popaZagierElement ℂ (p : ℤ))) =
      2 * LinearMap.trace ℂ _
          (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) (heckeTCompositeGamma0 N p)) +
        (c : ℂ) * (1 + (p : ℂ) ^ (w + 1)) := by
  have _ : Module.Finite ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
    (cuspFormCharSpaceOneEquiv N k).finiteDimensional
  have hnu := isUnit_odd_prime_zmod hN hp hp2
  have hpN : Nat.Coprime p N := by rwa [Int.cast_natCast, ZMod.isUnit_iff_coprime] at hnu
  have hPZ_rel : PeriodRelation ℂ (p : ℤ) (popaZagierElement ℂ (p : ℤ)) :=
    periodRelation_popaZagierElement (by norm_num) (Int.natCast_pos.mpr hp.pos)
  set Tp : Module.End ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
    (cuspFormCharSpaceOneEquiv N k).conj
      (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) (heckeTCompositeGamma0 N p))
  have hTp_apply (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
      Tp f = cuspFormCharSpaceOneEquiv N k
        (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) (heckeTCompositeGamma0 N p)
          ((cuspFormCharSpaceOneEquiv N k).symm f)) := by
    dsimp only [Tp]; simp [LinearEquiv.conj_apply]
  have htr_Tp : LinearMap.trace ℂ _ Tp =
      LinearMap.trace ℂ _
        (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) (heckeTCompositeGamma0 N p)) :=
    LinearMap.trace_conj' _ _
  set ξW := levelPeriodActionRestrict (N := N) hw hnu
    (exchangeRelations_popaZagierElement ℂ (p : ℤ))
  -- Split `LevelPeriodPolynomials N ℂ w = E_W ⊕ O_W`.
  set E_W := (EvenLevelPeriodPolynomials N ℂ w).comap (LevelPeriodPolynomials N ℂ w).subtype
  set O_W := (OddLevelPeriodPolynomials N ℂ w).comap (LevelPeriodPolynomials N ℂ w).subtype
  have hcompl_EO : IsCompl E_W O_W := isCompl_Even_OddLevelPeriodPolynomials (N := N) (K := ℂ) hw
  let eqvE : E_W ≃ₗ[ℂ] EvenLevelPeriodPolynomials N ℂ w :=
    Submodule.comapSubtypeEquivOfLe inf_le_left
  let eqvO : O_W ≃ₗ[ℂ] OddLevelPeriodPolynomials N ℂ w :=
    Submodule.comapSubtypeEquivOfLe inf_le_left
  have hinj_odd := oddLevelPeriodPolynomial_injective_of_four_or_eight hN hk hw hw₀
  have hsurj_odd : Function.Surjective (oddLevelPeriodPolynomial (N := N) hk hw) := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      ((LinearMap.finrank_range_of_inj hinj_odd).trans hdim_cusp)
  let eqvCuspO : CuspForm ((Gamma0 N).map (mapGL ℝ)) k ≃ₗ[ℂ] OddLevelPeriodPolynomials N ℂ w :=
    LinearEquiv.ofBijective _ ⟨hinj_odd, hsurj_odd⟩
  have hpres_O : ∀ x ∈ O_W, ξW x ∈ O_W := by
    intro x hx
    obtain ⟨f, hf⟩ := hsurj_odd (eqvO ⟨x, hx⟩)
    have hx_val : x.1 = (oddLevelPeriodPolynomial hk hw f).1 := congrArg Subtype.val hf.symm
    rw [Submodule.mem_comap, Submodule.subtype_apply]
    change levelPeriodAction hw hnu (popaZagierElement ℂ (p : ℤ)) x.1 ∈
      OddLevelPeriodPolynomials N ℂ w
    rw [hx_val, levelPeriodAction_oddLevelPeriodPolynomial hk hw hp hpN hPZ_rel f]
    exact (oddLevelPeriodPolynomial hk hw _).2
  have htr_O : LinearMap.trace ℂ O_W (ξW.restrict hpres_O) = LinearMap.trace ℂ _ Tp := by
    let e := eqvCuspO.trans eqvO.symm
    have hconj : ξW.restrict hpres_O = e.conj Tp := by
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨f, rfl⟩ := e.surjective x
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      apply Subtype.ext; apply Subtype.ext
      change levelPeriodAction hw hnu (popaZagierElement ℂ (p : ℤ))
        (oddLevelPeriodPolynomial hk hw f).1 = (oddLevelPeriodPolynomial hk hw (Tp f)).1
      rw [hTp_apply]
      exact levelPeriodAction_oddLevelPeriodPolynomial hk hw hp hpN hPZ_rel f
    rw [hconj, LinearMap.trace_conj']
  set R_E := LinearMap.range (evenLevelPeriodPolynomial (N := N) hk hw)
  set B_E := Submodule.span ℂ (Set.range fun i : Fin c ↦ boundaryPeriodPoly N (eOf i) w hw)
  have hinj_even := evenLevelPeriodPolynomial_injective_of_four_or_eight hN hk hw hw₀
  have hdisj_RB := disjoint_range_even_boundary hN hk hw hw₀ eOf
  have hR_dim : finrank ℂ R_E = finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
    LinearMap.finrank_range_of_inj hinj_even
  have hB_dim : finrank ℂ B_E = c := by rw [finrank_span_eq_card hli_b, Fintype.card_fin]
  have hRB_top : R_E ⊔ B_E = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq R_E B_E
    rw [hdisj_RB.eq_bot, finrank_bot, add_zero, hR_dim, hB_dim] at hsup
    exact hsup.trans hdim_even
  have hcompl_RB : IsCompl R_E B_E := ⟨hdisj_RB, codisjoint_iff.mpr hRB_top⟩
  have hpres_E : ∀ x ∈ E_W, ξW x ∈ E_W := by
    intro x hx
    have hxE : eqvE ⟨x, hx⟩ ∈ R_E ⊔ B_E := hRB_top.symm ▸ Submodule.mem_top
    obtain ⟨r, ⟨f, hr⟩, b, hb, hrb⟩ := Submodule.mem_sup.mp hxE
    have hx_val : x.1 = r.1 + b.1 := congrArg Subtype.val hrb.symm
    rw [Submodule.mem_comap, Submodule.subtype_apply]
    change levelPeriodAction hw hnu (popaZagierElement ℂ (p : ℤ)) x.1 ∈
      EvenLevelPeriodPolynomials N ℂ w
    rw [hx_val, map_add, ← hr, levelPeriodAction_evenLevelPeriodPolynomial hk hw hp hpN hPZ_rel f]
    refine Submodule.add_mem _ (evenLevelPeriodPolynomial hk hw _).2 ?_
    obtain ⟨coeff, hcoeff⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hb
    have hb_val := congrArg Subtype.val hcoeff.symm
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hb_val
    rw [hb_val, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [_root_.map_smul, levelPeriodAction_boundaryPeriodPoly hw hp hpN hPZ_rel]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (boundaryPeriodPoly N (eOf i) w hw).2)
  let ξE : Module.End ℂ (EvenLevelPeriodPolynomials N ℂ w) := eqvE.conj (ξW.restrict hpres_E)
  have hξE_val (u : EvenLevelPeriodPolynomials N ℂ w) :
      (ξE u).1 = levelPeriodAction hw hnu (popaZagierElement ℂ (p : ℤ)) u.1 := by
    dsimp only [ξE]; rw [LinearEquiv.conj_apply]; rfl
  have hpres_RE : ∀ u ∈ R_E, ξE u ∈ R_E := by
    rintro _ ⟨f, rfl⟩
    refine ⟨Tp f, Subtype.ext ?_⟩
    rw [hξE_val, levelPeriodAction_evenLevelPeriodPolynomial hk hw hp hpN hPZ_rel f, hTp_apply]
  have hpres_BE : ∀ u ∈ B_E, ξE u ∈ B_E := by
    intro u hu
    obtain ⟨coeff, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hu
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [_root_.map_smul]
    have hbi : ξE (boundaryPeriodPoly N (eOf i) w hw) =
        (1 + (p : ℂ) ^ (w + 1)) • boundaryPeriodPoly N (eOf i) w hw :=
      Subtype.ext (by rw [hξE_val, levelPeriodAction_boundaryPeriodPoly hw hp hpN hPZ_rel]; rfl)
    rw [hbi]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have htr_RE : LinearMap.trace ℂ R_E (ξE.restrict hpres_RE) = LinearMap.trace ℂ _ Tp := by
    let eqvCuspR : CuspForm ((Gamma0 N).map (mapGL ℝ)) k ≃ₗ[ℂ] R_E :=
      LinearEquiv.ofInjective _ hinj_even
    have hconj : ξE.restrict hpres_RE = eqvCuspR.conj Tp := by
      refine LinearMap.ext fun u ↦ ?_
      obtain ⟨f, rfl⟩ := eqvCuspR.surjective u
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      apply Subtype.ext; apply Subtype.ext
      change (ξE (evenLevelPeriodPolynomial hk hw f)).1 =
        (evenLevelPeriodPolynomial hk hw (Tp f)).1
      rw [hξE_val, levelPeriodAction_evenLevelPeriodPolynomial hk hw hp hpN hPZ_rel f, hTp_apply]
    rw [hconj, LinearMap.trace_conj']
  have htr_BE : LinearMap.trace ℂ B_E (ξE.restrict hpres_BE) =
      (c : ℂ) * (1 + (p : ℂ) ^ (w + 1)) := by
    have hscal : ξE.restrict hpres_BE = (1 + (p : ℂ) ^ (w + 1)) • (1 : Module.End ℂ B_E) := by
      let bB := Module.Basis.span hli_b
      apply bB.ext; intro i; apply Subtype.ext
      change ξE (bB i).1 = (1 + (p : ℂ) ^ (w + 1)) • (bB i).1
      have hbi : (bB i).1 = boundaryPeriodPoly N (eOf i) w hw := by simp [bB]
      rw [hbi]
      exact Subtype.ext <| by
        rw [hξE_val, levelPeriodAction_boundaryPeriodPoly hw hp hpN hPZ_rel]; rfl
    rw [hscal, _root_.map_smul, LinearMap.trace_one, hB_dim, smul_eq_mul, mul_comm]
  have htr_E : LinearMap.trace ℂ E_W (ξW.restrict hpres_E) =
      LinearMap.trace ℂ _ Tp + (c : ℂ) * (1 + (p : ℂ) ^ (w + 1)) := by
    have h1 : LinearMap.trace ℂ E_W (ξW.restrict hpres_E) = LinearMap.trace ℂ _ ξE :=
      (LinearMap.trace_conj' _ eqvE).symm
    rw [h1, LinearMap.trace_eq_trace_restrict_add_trace_restrict hcompl_RB ξE hpres_RE hpres_BE,
      htr_RE, htr_BE]
  rw [LinearMap.trace_eq_trace_restrict_add_trace_restrict hcompl_EO ξW hpres_E hpres_O,
    htr_E, htr_O, htr_Tp]
  ring

/-- **Hurwitz Eichler–Selberg trace formula on `S_k(Γ₀(4))`** for even `k ≥ 4` and odd prime `p`. -/
theorem trace_heckeRingHomCuspCharSpace_four {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk4 : 4 ≤ k) (hkeven : Even k) :
    LinearMap.trace ℂ _
        (heckeRingHomCuspCharSpace (k : ℤ) (1 : (ZMod 4)ˣ →* ℂˣ) (heckeTCompositeGamma0 4 p)) =
      -3 - (2 : ℂ)⁻¹ *
        ∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
          (levelHurwitzClassNumber 4 (4 * (p : ℤ) - t ^ 2).toNat : ℂ) *
            (dickson 2 (p : ℂ) (k - 2)).eval (t : ℂ) := by
  set w : ℕ := k - 2
  have hk_eq : (k : ℤ) = (w : ℤ) + 2 := by omega
  have hw : Even w := by obtain ⟨m, rfl⟩ := hkeven; exact ⟨m - 1, by omega⟩
  have hw₀ : w ≠ 0 := by omega
  have hdim := finrank_LevelPeriodPolynomials_four (K := ℂ) hw hw₀
  have hcusp := finrank_cuspForm_gamma0_four_eq hk_eq hw hw₀
  have h1 := trace_popaZagierElement_eq_two_mul_hecke_add_boundary (N := 4) (c := 3) (Or.inl rfl)
    hk_eq hw hw₀ ![1, 2, 4] (linearIndependent_boundaryPeriodPoly_four hw hw₀)
    (hcusp.trans hdim.2.2.symm)
    (by rw [hcusp, hdim.2.1]; obtain ⟨m, hm⟩ := hw; omega)
    hp hp2
  have h2 := trace_popaZagierElement_LevelPeriodPolynomials_four (K := ℂ) (w := w) hp hp2 hw hw₀
  rw [h2] at h1
  push_cast at h1
  linear_combination -h1 / 2

/-- **Hurwitz Eichler–Selberg trace formula on `S_k(Γ₀(8))`** for even `k ≥ 4` and odd prime `p`. -/
theorem trace_heckeRingHomCuspCharSpace_eight {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk4 : 4 ≤ k) (hkeven : Even k) :
    LinearMap.trace ℂ _
        (heckeRingHomCuspCharSpace (k : ℤ) (1 : (ZMod 8)ˣ →* ℂˣ) (heckeTCompositeGamma0 8 p)) =
      -4 - (2 : ℂ)⁻¹ *
        ∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
          (levelHurwitzClassNumber 8 (4 * (p : ℤ) - t ^ 2).toNat : ℂ) *
            (dickson 2 (p : ℂ) (k - 2)).eval (t : ℂ) := by
  set w : ℕ := k - 2
  have hk_eq : (k : ℤ) = (w : ℤ) + 2 := by omega
  have hw : Even w := by obtain ⟨m, rfl⟩ := hkeven; exact ⟨m - 1, by omega⟩
  have hw₀ : w ≠ 0 := by omega
  have hdim := finrank_LevelPeriodPolynomials_eight (K := ℂ) hw hw₀
  have hcusp := finrank_cuspForm_gamma0_eight_eq hk_eq hw hw₀
  have h1 := trace_popaZagierElement_eq_two_mul_hecke_add_boundary (N := 8) (c := 4) (Or.inr rfl)
    hk_eq hw hw₀ ![1, 2, 4, 8] (linearIndependent_boundaryPeriodPoly_eight hw hw₀)
    (hcusp.trans hdim.2.2.symm)
    (by rw [hcusp, hdim.2.1]; obtain ⟨m, hm⟩ := hw; omega)
    hp hp2
  have h2 := trace_popaZagierElement_LevelPeriodPolynomials_eight (K := ℂ) (w := w) hp hp2 hw hw₀
  rw [h2] at h1
  push_cast at h1
  linear_combination -h1 / 2

end ModularForm
