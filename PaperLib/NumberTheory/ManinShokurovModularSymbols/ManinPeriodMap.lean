/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ManinShokurovModularSymbols.AtkinLehnerSymbols
public import TauCeti.NumberTheory.ModularForms.Conjugate
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Hecke
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma0
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Modular
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.ModularForm
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Injective

/-!
# The Manin Period Map, Compatibility Laws, and the Unconditional Manin–Drinfeld Theorem

This module develops the analytic and arithmetic theory of the Manin period pairing `periodMap`:
1. Compatibility between `CuspForm.conj` and `starInvolution` (`periodPairing_conj_starInvolution`),
   with purely imaginary and real period vanishing on the `±1` star eigenspaces.
2. Elementary injectivity of `T_p - (p + 1) • 1` on `S₂(Γ₁(N))` for every prime `p` and level
   `N ≥ 1` (`heckeTCuspNat_sub_add_one_injective`), yielding the unconditional Manin–Drinfeld
   theorem for `Γ₁(N)` over `ℚ` and `ℤ` together with base-change compatibility
   `periodMap_modularSymbolsCoe`.
3. Subgroup pushforward maps `modularSymbolsPush` and `boundarySymbolsPush` for `Γ₁ ≤ Γ₂`,
   restriction compatibility `periodMap_restrict_eq_periodMap_modularSymbolsPush`, and the
   unconditional Manin–Drinfeld theorems for `Γ₀(N)` over `ℚ` and `ℤ` plus level-`1` vanishing.
4. Compatibility of `periodMap` with `Γ₀(N)` Hecke operators
   (`periodMap_heckeSlashGamma0CuspFormEnd`, `periodMap_heckeTSymbolGamma0`) and Atkin–Lehner
   operators on both `Γ₀(N)` and `Γ₁(N)` (`periodMap_atkinLehnerOperatorCusp`,
   `periodMap_atkinLehnerOperatorGamma1Cusp`).
5. The Manin–Drinfeld kernel splitting `periodLeftKernel`, proving
   `CuspidalModularSymbols ℚ Γ 0 ⊔ periodLeftKernel ℚ Γ rfl = ⊤` for `Γ₁(N)` and `Γ₀(N)` and
   deducing the existence of vanishing-period lifts of arbitrary degree-zero boundary divisors.

All proofs use standard Lean axioms.
-/

public section

open Complex ConjAct Filter MeasureTheory OnePoint Representation Set
open MvPolynomial (aeval homogeneousSubmodule)
open MulOpposite (op)
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup ModularGroup
open DoubleCoset HeckeRing.GL2 HeckeRing.GLn
open _root_.UpperHalfPlane hiding I
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups Modular ModularForm MonoidAlgebra Pointwise TensorProduct Topology

namespace ModularForm.ModularSymbols

private lemma symbol_span_eq {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {Γ : Subgroup SL(2, ℤ)} {w : ℕ} (f g : ModularSymbols R Γ w →ₗ[R] M)
    (h : ∀ α β P, f (symbol Γ α β P) = g (symbol Γ α β P)) : f = g :=
  LinearMap.ext fun x ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      (fun _ _ _ h₁ ↦ by simp [h₁])
      (show x ∈ Submodule.span R (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
          homogeneousSubmodule (Fin 2) R w ↦ symbol Γ p.1 p.2.1 p.2.2) from
        (span_symbol_eq_top (R := R) (Γ := Γ) (w := w)) ▸ Submodule.mem_top)
    rintro _ ⟨⟨α, β, P⟩, rfl⟩
    exact h α β P

section StarConjPeriodCompatibility

/-- If `Γ` is stable under conjugation by `diag(-1, 1)`, then its image in `GL₂(ℝ)` satisfies
`Γ.map (mapGL ℝ) ≤ ConjAct.toConjAct J⁻¹ • Γ.map (mapGL ℝ)`. -/
theorem map_le_conjAct_inv_J_of_conjJ {Γ : Subgroup SL(2, ℤ)}
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) :
    (Γ.map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct J⁻¹ • Γ.map (mapGL ℝ) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_conjAct_inv_J_iff]
  refine ⟨conjJ γ, hΓ γ hγ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.SpecialLinearGroup.coe_conjJ, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

private lemma starMatrix_eq : starMatrix = !![-1, 0; 0, 1] := by
  have hJ : (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) starGL : Matrix (Fin 2) (Fin 2) ℝ) =
      (UpperHalfPlane.J : Matrix (Fin 2) (Fin 2) ℝ) :=
    congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) map_starGL_eq_J
  ext i j
  apply Int.cast_injective (α := ℝ)
  have hij := congrFun (congrFun hJ i) j
  rw [Matrix.GeneralLinearGroup.val_map_apply] at hij
  simp only [Matrix.map_apply, coe_starGL] at hij
  fin_cases i <;> fin_cases j <;> simpa [UpperHalfPlane.J] using hij

private lemma coe_starGL_eq : (starGL : Matrix (Fin 2) (Fin 2) ℚ) = !![-1, 0; 0, 1] := by
  rw [coe_starGL, starMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma starRingEnd_algebraMap_real {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
    [IsScalarTower R ℝ ℂ] (r : R) :
    starRingEnd ℂ (algebraMap R ℂ r) = algebraMap R ℂ r := by
  rw [IsScalarTower.algebraMap_apply R ℝ ℂ]
  exact Complex.conj_ofReal _

private lemma periodIntegrand_conj_basis_slash_starGL {R : Type*} [CommRing R] [Algebra R ℂ]
    {Γ : Subgroup SL(2, ℤ)} (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {k : ℤ} {w : ℕ} (_hk : k = w + 2)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (j : Fin (w + 1)) :
    periodIntegrand (CuspForm.conj (map_le_conjAct_inv_J_of_conjJ hΓ) f)
        (binaryFormRep R w (op starMatrix) (binaryFormMonomialBasis R w j)) ∣[(2 : ℤ)] starGL =
      periodIntegrand f (binaryFormMonomialBasis R w j) := by
  funext τ
  rw [ModularForm.rat_slash, map_starGL_eq_J, TauCeti.UpperHalfPlane.slash_J_apply]
  simp only [periodIntegrand_apply]
  rw [starMatrix_eq, binaryFormRep_parity_binaryFormMonomialBasis, Submodule.coe_smul,
    coe_binaryFormMonomialBasis, CuspForm.conj_apply]
  have hJJ : (J • (J • τ) : UpperHalfPlane) = τ := by
    rw [← mul_smul, ← sq, J_sq, one_smul]
  rw [hJJ, _root_.map_mul]
  have hconj_f : starRingEnd ℂ (starRingEnd ℂ (f τ)) = f τ := Complex.conj_conj (f τ)
  rw [hconj_f, _root_.map_smul, coe_J_smul, Algebra.smul_def]
  simp only [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.conj_conj, one_pow, mul_one]
  rw [← mul_pow, neg_one_mul, neg_neg]

/-- Compatibility of the period pairing with complex conjugation of cusp forms and the star
involution on modular symbols: `⟪conj f, ι_* x⟫ = -conj ⟪f, x⟫`. -/
theorem periodPairing_conj_starInvolution {R : Type*} [CommRing R] [Algebra R ℝ]
    [Algebra R ℂ] [IsScalarTower R ℝ ℂ] {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (x : ModularSymbols R Γ w) :
    periodMap R Γ hk (CuspForm.conj (map_le_conjAct_inv_J_of_conjJ hΓ) f)
        (starInvolution R Γ hΓ w x) =
      -starRingEnd ℂ (periodMap R Γ hk f x) := by
  have hspan : Submodule.span R (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
      Fin (w + 1) ↦ symbol Γ p.1 p.2.1 (binaryFormMonomialBasis R w p.2.2)) = ⊤ := by
    rw [eq_top_iff, ← span_symbol_eq_top (R := R) (Γ := Γ) (w := w), Submodule.span_le]
    rintro _ ⟨⟨α, β, P⟩, rfl⟩
    dsimp only
    have hP : P = ∑ j : Fin (w + 1),
        (binaryFormMonomialBasis R w).repr P j • binaryFormMonomialBasis R w j :=
      ((binaryFormMonomialBasis R w).sum_repr P).symm
    rw [hP, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [_root_.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, β, j), rfl⟩)
  have hx : x ∈ Submodule.span R (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
      Fin (w + 1) ↦ symbol Γ p.1 p.2.1 (binaryFormMonomialBasis R w p.2.2)) := by
    rw [hspan]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨α, β, j⟩, rfl⟩
    dsimp only
    rw [starInvolution_symbol, periodMap_symbol, periodMap_symbol]
    rcases eq_or_ne β α with rfl | hβα
    · simp
    obtain ⟨g, hg1, hg0, hginf⟩ := OnePoint.exists_smul_zero_infty_eq hβα
    have hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det := hg1 ▸ one_pos
    let g' : GL (Fin 2) ℚ := starGL * g * starGL
    have hg' : 0 < (g' : Matrix (Fin 2) (Fin 2) ℚ).det := by
      have hdet_star : (starGL : Matrix (Fin 2) (Fin 2) ℚ).det = -1 := by
        rw [coe_starGL_eq, Matrix.det_fin_two_of]
        norm_num
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hdet_star]
      nlinarith
    have hg'0 : g' • ((0 : ℚ) : OnePoint ℚ) = starGL • β := by
      simp only [g', mul_smul, starGL_smul_coe, neg_zero, hg0]
    have hg'inf : g' • (∞ : OnePoint ℚ) = starGL • α := by
      simp only [g', mul_smul, starGL_smul_infty, hginf]
    rw [← hg'0, ← hg'inf, ← hg0, ← hginf, cuspIntegral_smul_zero_smul_infty _ hg',
      cuspIntegral_smul_zero_smul_infty _ hg, Matrix.GeneralLinearGroup.geodesicIntegral_def,
      Matrix.GeneralLinearGroup.geodesicIntegral_def]
    have hslash : periodIntegrand (CuspForm.conj (map_le_conjAct_inv_J_of_conjJ hΓ) f)
          (binaryFormRep R w (op starMatrix) (binaryFormMonomialBasis R w j)) ∣[(2 : ℤ)] g' =
        (periodIntegrand f (binaryFormMonomialBasis R w j) ∣[(2 : ℤ)] g) ∣[(2 : ℤ)] starGL := by
      calc
        _ = ((periodIntegrand (CuspForm.conj (map_le_conjAct_inv_J_of_conjJ hΓ) f)
              (binaryFormRep R w (op starMatrix)
                (binaryFormMonomialBasis R w j)) ∣[(2 : ℤ)] starGL) ∣[(2 : ℤ)] g) ∣[(2 : ℤ)]
              starGL := by
            simp only [g', mul_assoc, SlashAction.slash_mul]
        _ = _ := by rw [periodIntegrand_conj_basis_slash_starGL hΓ hk f j]
    rw [hslash]
    have hres : resToImagAxis ((periodIntegrand f (binaryFormMonomialBasis R w j) ∣[(2 : ℤ)] g)
        ∣[(2 : ℤ)] starGL) =
        fun t ↦ Complex.conjCLE
          (resToImagAxis (periodIntegrand f (binaryFormMonomialBasis R w j) ∣[(2 : ℤ)] g) t) := by
      funext t
      exact resToImagAxis_slash_of_map_eq_J _ 2 coe_starGL_eq t
    rw [hres]
    have hcomm : (∫ t in Ioi (0 : ℝ), Complex.conjCLE
        (resToImagAxis (periodIntegrand f (binaryFormMonomialBasis R w j) ∣[(2 : ℤ)] g) t)) =
        Complex.conjCLE (∫ t in Ioi (0 : ℝ),
          resToImagAxis (periodIntegrand f (binaryFormMonomialBasis R w j) ∣[(2 : ℤ)] g) t) :=
      Complex.conjCLE.integral_comp_comm _
    change Complex.I * ∫ t in Ioi (0 : ℝ), Complex.conjCLE _ =
      -starRingEnd ℂ (Complex.I * ∫ t in Ioi (0 : ℝ), _)
    rw [hcomm]
    change Complex.I * starRingEnd ℂ (∫ t in Ioi (0 : ℝ), _) =
      -starRingEnd ℂ (Complex.I * ∫ t in Ioi (0 : ℝ), _)
    rw [_root_.map_mul, Complex.conj_I]
    ring
  · simp
  · intro u v _ _ hu hv
    simp only [map_add, hu, hv]
    ring
  · intro r u _ hu
    rw [_root_.map_smul, _root_.map_smul, _root_.map_smul, hu, Algebra.smul_def, Algebra.smul_def,
      _root_.map_mul, starRingEnd_algebraMap_real]
    ring

/-- If `f` is fixed by `CuspForm.conj`, then its periods on `+1`-eigensymbols of `starInvolution`
are purely imaginary (`re = 0`). -/
theorem periodMap_re_eq_zero_of_conj_eq_self_of_mem_plus {R : Type*} [CommRing R] [Algebra R ℝ]
    [Algebra R ℂ] [IsScalarTower R ℝ ℂ] {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ} {k : ℤ} {w : ℕ} (hk : k = w + 2)
    {f : CuspForm (Γ.map (mapGL ℝ)) k}
    (hf : CuspForm.conj (map_le_conjAct_inv_J_of_conjJ hΓ) f = f)
    {x : ModularSymbols R Γ w} (hx : x ∈ modularSymbolsPlus R Γ hΓ w) :
    (periodMap R Γ hk f x).re = 0 := by
  have h := periodPairing_conj_starInvolution hΓ hk f x
  rw [hf, (mem_modularSymbolsPlus_iff hΓ).mp hx] at h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith

/-- If `f` is fixed by `CuspForm.conj`, then its periods on `-1`-eigensymbols of `starInvolution`
are real (`im = 0`). -/
theorem periodMap_im_eq_zero_of_conj_eq_self_of_mem_minus {R : Type*} [CommRing R] [Algebra R ℝ]
    [Algebra R ℂ] [IsScalarTower R ℝ ℂ] {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {hΓ : ∀ γ ∈ Γ, conjJ γ ∈ Γ} {k : ℤ} {w : ℕ} (hk : k = w + 2)
    {f : CuspForm (Γ.map (mapGL ℝ)) k}
    (hf : CuspForm.conj (map_le_conjAct_inv_J_of_conjJ hΓ) f = f)
    {x : ModularSymbols R Γ w} (hx : x ∈ modularSymbolsMinus R Γ hΓ w) :
    (periodMap R Γ hk f x).im = 0 := by
  have h := periodPairing_conj_starInvolution hΓ hk f x
  rw [hf, (mem_modularSymbolsMinus_iff hΓ).mp hx, map_neg, neg_inj] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

end StarConjPeriodCompatibility

section HeckeCuspInjectivity

private noncomputable def weightNorm (F : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) : ℝ :=
  ‖F τ‖ * τ.im

private lemma weightNorm_rat_slash {g : GL (Fin 2) ℚ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) (F : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    weightNorm (F ∣[(2 : ℤ)] g) τ =
      weightNorm F (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g • τ) := by
  let gR : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g
  have hgR : 0 < (gR.det : ℝ) := ModularForm.det_map_ratCast_pos hg
  rw [weightNorm, weightNorm, ModularForm.rat_slash_apply_of_det_pos 2 hg F τ]
  have h21 : ((2 : ℤ) - 1) = (1 : ℤ) := by norm_num
  have him : (gR • τ).im = (gR.det : ℝ) * τ.im / Complex.normSq (denom gR τ) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hgR]
  have hnorm_det : ‖(((|(gR.det : ℝ)| : ℝ) : ℂ) ^ ((2 : ℤ) - 1))‖ = (gR.det : ℝ) := by
    rw [h21, zpow_one, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _), abs_of_pos hgR]
  have hnorm_den : ‖denom gR τ ^ (-(2 : ℤ))‖ = (Complex.normSq (denom gR τ))⁻¹ := by
    rw [norm_zpow, _root_.zpow_neg]
    norm_cast
    rw [Complex.normSq_eq_norm_sq]
  dsimp only [gR] at him hnorm_det hnorm_den
  rw [him, norm_mul, norm_mul, hnorm_det, hnorm_den]
  ring

private lemma weightNorm_mapGL_smul {Γ : Subgroup SL(2, ℤ)} {f : CuspForm (Γ.map (mapGL ℝ)) 2}
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : UpperHalfPlane) :
    weightNorm f (mapGL ℝ γ • τ) = weightNorm f τ := by
  have hg : 0 < ((mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
    exact one_pos
  have h1 := weightNorm_rat_slash hg (f : UpperHalfPlane → ℂ) τ
  rw [Matrix.SpecialLinearGroup.map_mapGL] at h1
  rw [← h1, ModularForm.rat_slash_mapGL,
    SlashInvariantForm.slash_action_eqn f (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)]

private lemma tendsto_weightNorm_slash_atImInfty {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (f : CuspForm (Γ.map (mapGL ℝ)) 2) (q : SL(2, ℤ)) :
    Tendsto (fun w : UpperHalfPlane ↦
        weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ q : GL (Fin 2) ℚ)) w)
      atImInfty (𝓝 0) := by
  obtain ⟨c, hc, hO⟩ := UpperHalfPlane.exists_isBigO_rat_slash_exp f (mapGL ℚ q)
  obtain ⟨C, hC0, hC⟩ := hO.exists_pos
  have hlim : Tendsto (fun t : ℝ ↦ C * (t ^ (1 : ℝ) * Real.exp (-c * t))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).const_mul C
  have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim.comp him) ?_ ?_
  · filter_upwards with w
    exact mul_nonneg (norm_nonneg _) w.im_pos.le
  · filter_upwards [hC.bound] with w hw
    simp only [Function.comp_apply, Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le] at hw ⊢
    calc
      weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ q : GL (Fin 2) ℚ)) w
        ≤ (C * Real.exp (-c * w.im)) * w.im := mul_le_mul_of_nonneg_right hw w.im_pos.le
      _ = C * (w.im * Real.exp (-c * w.im)) := by ring

private lemma exists_max_weightNorm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (f : CuspForm (Γ.map (mapGL ℝ)) 2) (hf : f ≠ 0) :
    ∃ τ₀ : UpperHalfPlane,
      0 < weightNorm f τ₀ ∧ ∀ τ : UpperHalfPlane, weightNorm f τ ≤ weightNorm f τ₀ := by
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : UpperHalfPlane, f τ₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (DFunLike.coe_injective (funext h))
  have hpos₁ : 0 < weightNorm f τ₁ := mul_pos (norm_pos_iff.mpr hτ₁) τ₁.im_pos
  let ε : ℝ := weightNorm f τ₁ / 2
  have hε : 0 < ε := half_pos hpos₁
  have hfin : Finite (RightCosetSpace Γ) :=
    Finite.of_equiv (SL(2, ℤ) ⧸ Γ) (rightCosetEquivQuotient Γ).symm
  have hFintype : Fintype (RightCosetSpace Γ) := Fintype.ofFinite _
  let Q : Finset SL(2, ℤ) :=
    (@Finset.univ _ hFintype).image (Quotient.out : RightCosetSpace Γ → _)
  have hQne : Q.Nonempty :=
    ⟨(Quotient.mk (QuotientGroup.rightRel Γ) 1).out,
      Finset.mem_image_of_mem _ (@Finset.mem_univ _ hFintype _)⟩
  have hcoset : ∀ h : SL(2, ℤ), ∃ γ ∈ Γ, ∃ q ∈ Q, h = γ * q := by
    intro h
    let c : RightCosetSpace Γ := Quotient.mk (QuotientGroup.rightRel Γ) h
    have hrel : h * c.out⁻¹ ∈ Γ := by
      have hex := Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel Γ) h))
      change (QuotientGroup.rightRel Γ) c.out h at hex
      rwa [QuotientGroup.rightRel_apply] at hex
    exact ⟨h * c.out⁻¹, hrel, c.out, Finset.mem_image_of_mem _ (@Finset.mem_univ _ hFintype c),
      by simp [mul_assoc]⟩
  have hbound : ∀ q ∈ Q, ∃ Y : ℝ, ∀ w : UpperHalfPlane, Y ≤ w.im →
      weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ q : GL (Fin 2) ℚ)) w ≤ ε := by
    intro q _
    have hmem := (tendsto_weightNorm_slash_atImInfty f q).eventually (Iic_mem_nhds hε)
    rw [atImInfty, Filter.eventually_comap] at hmem
    obtain ⟨Y, hY⟩ := eventually_atTop.mp hmem
    exact ⟨Y, fun w hw ↦ hY w.im hw w rfl⟩
  choose Yf hYf using hbound
  let Y : ℝ := max 1 (Q.attach.sup' (Finset.attach_nonempty_iff.mpr hQne) fun q ↦ Yf q.1 q.2)
  have hY1 : 1 ≤ Y := le_max_left _ _
  have hYq : ∀ q (hq : q ∈ Q), Yf q hq ≤ Y := fun q hq ↦
    (Finset.le_sup' (fun q : Q ↦ Yf q.1 q.2) (Finset.mem_attach Q ⟨q, hq⟩)).trans
      (le_max_right _ _)
  let Φ : UpperHalfPlane → ℝ := fun z ↦ Q.sup' hQne fun q ↦
    weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ q : GL (Fin 2) ℚ)) z
  have hΦ_cont : Continuous Φ := by
    refine Continuous.finset_sup'_apply hQne fun q _ ↦ ?_
    have hcF : Continuous ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ q : GL (Fin 2) ℚ)) := by
      rw [ModularForm.rat_slash, Matrix.SpecialLinearGroup.map_mapGL]
      exact ModularFormClass.continuous (CuspForm.translate f (mapGL ℝ q))
    exact (hcF.norm).mul continuous_im
  let K : Set UpperHalfPlane := ModularGroup.truncatedFundamentalDomain Y
  have hK_comp : IsCompact K := ModularGroup.isCompact_truncatedFundamentalDomain Y
  have hIK : UpperHalfPlane.I ∈ K := by
    have hcoe : (UpperHalfPlane.I : ℂ) ∈ UpperHalfPlane.coe '' K := by
      rw [ModularGroup.coe_truncatedFundamentalDomain]
      simp [hY1]
    obtain ⟨w, hwK, hw⟩ := hcoe
    rwa [UpperHalfPlane.coe_injective hw] at hwK
  obtain ⟨z₀, hz₀K, hz₀max⟩ := hK_comp.exists_isMaxOn ⟨UpperHalfPlane.I, hIK⟩ hΦ_cont.continuousOn
  obtain ⟨q₀, hq₀, hq₀eq⟩ := Finset.exists_mem_eq_sup' hQne (fun q ↦
    weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ q : GL (Fin 2) ℚ)) z₀)
  have hdecomp : ∀ τ : UpperHalfPlane, ∃ q ∈ Q, ∃ z ∈ 𝒟,
      weightNorm f τ =
        weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ q : GL (Fin 2) ℚ)) z := by
    intro τ
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
    obtain ⟨γ, hγ, q, hq, hg_eq⟩ := hcoset g⁻¹
    refine ⟨q, hq, g • τ, hg, ?_⟩
    have hτ : τ = γ • (q • (g • τ)) := by
      rw [← mul_smul, ← hg_eq, inv_smul_smul]
    conv_lhs => rw [hτ, sl_moeb, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      weightNorm_mapGL_smul hγ]
    have hq_det : 0 < ((mapGL ℚ q : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
      exact one_pos
    rw [weightNorm_rat_slash hq_det, Matrix.SpecialLinearGroup.map_mapGL,
      ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← sl_moeb]
  let τ₀ : UpperHalfPlane := q₀ • z₀
  have hτ₀_val : weightNorm f τ₀ = Φ z₀ := by
    have hq0_det : 0 < ((mapGL ℚ q₀ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
      exact one_pos
    dsimp only [τ₀, Φ]
    rw [hq₀eq, weightNorm_rat_slash hq0_det, Matrix.SpecialLinearGroup.map_mapGL,
      ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← sl_moeb]
  have hle_of_le_Y : ∀ τ : UpperHalfPlane, (∃ q ∈ Q, ∃ z ∈ 𝒟, z.im ≤ Y ∧
      weightNorm f τ =
        weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ q : GL (Fin 2) ℚ)) z) →
      weightNorm f τ ≤ weightNorm f τ₀ := by
    rintro τ ⟨q, hq, z, hzD, hzY, heq⟩
    have hzK : z ∈ K := by
      have hcoe : (z : ℂ) ∈ UpperHalfPlane.coe '' K := by
        rw [ModularGroup.coe_truncatedFundamentalDomain]
        refine ⟨z.im_pos.le, hzY, hzD.2, ?_⟩
        rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, ← Complex.normSq_eq_norm_sq]
        exact hzD.1
      obtain ⟨w, hwK, hw⟩ := hcoe
      rwa [UpperHalfPlane.coe_injective hw] at hwK
    rw [heq, hτ₀_val]
    exact (Finset.le_sup' (fun r ↦
      weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ r : GL (Fin 2) ℚ)) z) hq).trans
      (hz₀max hzK)
  have hτ₁_le : weightNorm f τ₁ ≤ weightNorm f τ₀ := by
    obtain ⟨q₁, hq₁, z₁, hz₁D, heq₁⟩ := hdecomp τ₁
    by_cases hz₁Y : z₁.im ≤ Y
    · exact hle_of_le_Y τ₁ ⟨q₁, hq₁, z₁, hz₁D, hz₁Y, heq₁⟩
    · have hleε : weightNorm f τ₁ ≤ ε := by
        rw [heq₁]
        exact hYf q₁ hq₁ z₁ ((hYq q₁ hq₁).trans (not_le.mp hz₁Y).le)
      dsimp only [ε] at hleε
      linarith
  refine ⟨τ₀, lt_of_lt_of_le hpos₁ hτ₁_le, fun τ ↦ ?_⟩
  obtain ⟨q, hq, z, hzD, heq⟩ := hdecomp τ
  by_cases hzY : z.im ≤ Y
  · exact hle_of_le_Y τ ⟨q, hq, z, hzD, hzY, heq⟩
  · have hleε : weightNorm f τ ≤ ε := by
      rw [heq]
      exact hYf q hq z ((hYq q hq).trans (not_le.mp hzY).le)
    dsimp only [ε] at hleε
    exact hleε.trans (by linarith)

/-- For every level `N ≥ 1` and every prime `p`, the operator `T_p - (p + 1) • 1` is injective on
`CuspForm ((Gamma1 N).map (mapGL ℝ)) 2`. -/
theorem heckeTCuspNat_sub_add_one_injective (N : ℕ) [NeZero N] {p : ℕ} (hp : p.Prime) :
    Function.Injective (heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) -
      ((p + 1 : ℕ) : ℂ) • (1 : Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) 2))) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hTp : heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) f = ((p + 1 : ℕ) : ℂ) • f :=
    sub_eq_zero.mp (by simpa [LinearMap.sub_apply] using hf)
  obtain ⟨τ₀, hMpos, hMmax⟩ := exists_max_weightNorm f hne
  let M : ℝ := weightNorm f τ₀
  have hdet_ut (b : Fin p) : 0 < (upperTriRep p b : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [coe_upperTriRep, Matrix.det_fin_two_of]
    norm_num [hp.pos]
  by_cases hpN : p ∣ N
  · have hsum : ((p + 1 : ℕ) : ℂ) • (f : UpperHalfPlane → ℂ) = heckeSlashUpperTri 2 p f := by
      have hc := congrArg (fun g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2 ↦
        (g : UpperHalfPlane → ℂ)) hTp
      rw [heckeTCuspNat_eq_upperTri (N := N) (k := 2) hpN,
        coe_heckeSlashUpperTriCuspFormEnd] at hc
      exact hc.symm
    have heqτ := congrFun hsum τ₀
    rw [Pi.smul_apply, smul_eq_mul, heckeSlashUpperTri_apply] at heqτ
    have hnorm : ((p : ℝ) + 1) * M ≤ (p : ℝ) * M := by
      have hlhs : ‖((p + 1 : ℕ) : ℂ) * f τ₀‖ * τ₀.im = ((p : ℝ) + 1) * M := by
        rw [norm_mul, Complex.norm_natCast]
        push_cast
        dsimp only [M, weightNorm]
        ring
      have hrhs : ‖∑ b : Fin p, ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ₀‖ *
          τ₀.im ≤ (p : ℝ) * M := by
        calc
          ‖∑ b : Fin p, ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ₀‖ * τ₀.im
            ≤ (∑ b : Fin p, ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ₀‖) *
                τ₀.im :=
                mul_le_mul_of_nonneg_right (norm_sum_le _ _) τ₀.im_pos.le
          _ = ∑ b : Fin p,
                weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ₀ := by
                rw [Finset.sum_mul]; rfl
          _ ≤ ∑ _b : Fin p, M := Finset.sum_le_sum fun b _ ↦ by
                rw [weightNorm_rat_slash (hdet_ut b)]; exact hMmax _
          _ = (p : ℝ) * M := by simp
      rw [heqτ] at hlhs
      linarith
    linarith
  · have hpN_cop : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN
    let σ := gamma0Twist N p hpN_cop
    let g_sc : GL (Fin 2) ℚ := mapGL ℚ σ * scaleRep p
    have hdet_sc : 0 < (g_sc : Matrix (Fin 2) (Fin 2) ℚ).det := by
      have h1 : (mapGL ℚ σ : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
      have h2 : (scaleRep p : Matrix (Fin 2) (Fin 2) ℚ).det = p := by
        rw [coe_scaleRep p hp.pos, Matrix.det_fin_two_of]
        ring
      rw [Units.val_mul, Matrix.det_mul, h1, h2, one_mul]
      exact_mod_cast hp.pos
    have hsum : ((p + 1 : ℕ) : ℂ) • (f : UpperHalfPlane → ℂ) =
        heckeSlashUpperTri 2 p f + ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] g_sc) := by
      have hc := congrArg (fun g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2 ↦
        (g : UpperHalfPlane → ℂ)) hTp
      rw [coe_heckeTCuspNat_prime (N := N) (k := 2) hp f,
        ← slash_mapGL_gamma0Twist_eq_diamondOpCuspNat 2 hpN_cop f,
        ← SlashAction.slash_mul] at hc
      exact hc.symm
    let u0 : GL (Fin 2) ℝ :=
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep p ⟨0, hp.pos⟩)
    have hstep : ∀ τ : UpperHalfPlane, weightNorm f τ = M → weightNorm f (u0 • τ) = M := by
      intro τ hτ
      have heqτ := congrFun hsum τ
      rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, heckeSlashUpperTri_apply] at heqτ
      have htri : ((p : ℝ) + 1) * M ≤
          (∑ b : Fin p, weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ) +
            weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] g_sc) τ := by
        have hlhs : ‖((p + 1 : ℕ) : ℂ) * f τ‖ * τ.im = ((p : ℝ) + 1) * M := by
          rw [norm_mul, Complex.norm_natCast]
          push_cast [weightNorm] at hτ ⊢
          rw [mul_assoc, hτ]
        rw [heqτ] at hlhs
        calc
          ((p : ℝ) + 1) * M
            = ‖(∑ b : Fin p, ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ) +
                ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] g_sc) τ‖ * τ.im := hlhs.symm
          _ ≤ (‖∑ b : Fin p, ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ‖ +
                ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] g_sc) τ‖) * τ.im :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) τ.im_pos.le
          _ ≤ ((∑ b : Fin p, ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ‖) +
                ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] g_sc) τ‖) * τ.im := by
              refine mul_le_mul_of_nonneg_right ?_ τ.im_pos.le
              gcongr
              exact norm_sum_le _ _
          _ = _ := by rw [add_mul, Finset.sum_mul]; rfl
      have hsc_le : weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] g_sc) τ ≤ M := by
        rw [weightNorm_rat_slash hdet_sc]; exact hMmax _
      have hut_le : ∀ b : Fin p,
          weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ ≤ M := fun b ↦ by
        rw [weightNorm_rat_slash (hdet_ut b)]; exact hMmax _
      have h0_ge :
          M ≤ weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p ⟨0, hp.pos⟩) τ := by
        have hrest : ∑ b ∈ Finset.univ.erase (⟨0, hp.pos⟩ : Fin p),
            weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ ≤
              ((p - 1 : ℕ) : ℝ) * M := by
          calc
            _ ≤ ∑ _b ∈ Finset.univ.erase (⟨0, hp.pos⟩ : Fin p), M :=
                Finset.sum_le_sum fun b _ ↦ hut_le b
            _ = ((Finset.univ.erase (⟨0, hp.pos⟩ : Fin p)).card : ℝ) * M := by simp
            _ = ((p - 1 : ℕ) : ℝ) * M := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun b : Fin p ↦ weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] upperTriRep p b) τ)
          (Finset.mem_univ ⟨0, hp.pos⟩)
        have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = p := by
          exact_mod_cast Nat.sub_add_cancel hp.one_le
        have hpm : ((p - 1 : ℕ) : ℝ) * M + M = (p : ℝ) * M := by
          rw [← add_one_mul ((p - 1 : ℕ) : ℝ) M, hp1]
        linarith
      rw [weightNorm_rat_slash (hdet_ut ⟨0, hp.pos⟩)] at h0_ge
      exact le_antisymm (hMmax _) h0_ge
    have hiter : ∀ m : ℕ, weightNorm f ((u0 ^ m) • τ₀) = M := by
      intro m
      induction m with
      | zero => simp [M]
      | succ m hm => rw [pow_succ', mul_smul]; exact hstep _ hm
    have hu0_det : 0 < (u0.det : ℝ) := ModularForm.det_map_ratCast_pos (hdet_ut ⟨0, hp.pos⟩)
    have hu0_smul (z : UpperHalfPlane) : ((u0 • z : UpperHalfPlane) : ℂ) = (z : ℂ) / (p : ℂ) := by
      rw [_root_.UpperHalfPlane.coe_smul_of_det_pos hu0_det]
      simp [u0, num, denom]
    have hpow_coe : ∀ m : ℕ, (((u0 ^ m • τ₀ : UpperHalfPlane) : ℂ)) = (τ₀ : ℂ) / (p : ℂ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m hm =>
        rw [pow_succ', mul_smul, hu0_smul, hm, pow_succ']
        ring
    let w : ℕ → UpperHalfPlane := fun m ↦ (S : SL(2, ℤ))⁻¹ • (u0 ^ m • τ₀)
    have hw_im (m : ℕ) : (w m).im = (p : ℝ) ^ m * (τ₀.im / Complex.normSq (τ₀ : ℂ)) := by
      have hSinv : (w m : ℂ) = (-(u0 ^ m • τ₀ : UpperHalfPlane) : ℂ)⁻¹ := by
        have hdet : 0 < ((mapGL ℝ (S : SL(2, ℤ))⁻¹ : GL (Fin 2) ℝ).det : ℝ) := by
          rw [det_mapGL, Units.val_one]; exact one_pos
        have hS_inv : (S : SL(2, ℤ))⁻¹ = -S := by
          refine inv_eq_of_mul_eq_one_right ?_
          ext i j
          fin_cases i <;> fin_cases j <;> simp [S]
        have hSinv_mat :
            ((mapGL ℝ (S : SL(2, ℤ))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
              !![0, 1; -1, 0] := by
          rw [hS_inv]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [S]
        change ((mapGL ℝ (S : SL(2, ℤ))⁻¹ • (u0 ^ m • τ₀) : UpperHalfPlane) : ℂ) = _
        rw [_root_.UpperHalfPlane.coe_smul_of_det_pos hdet]
        simp only [num, denom, hSinv_mat, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg]
        ring
      have him_inv :
          (w m).im = (u0 ^ m • τ₀).im / Complex.normSq ((u0 ^ m • τ₀ : UpperHalfPlane) : ℂ) := by
        have him_val : (w m).im = ((-(u0 ^ m • τ₀ : UpperHalfPlane) : ℂ)⁻¹).im :=
          congrArg Complex.im hSinv
        rw [him_val, Complex.inv_im, Complex.neg_im, Complex.normSq_neg]
        simp only [_root_.UpperHalfPlane.coe_im]
        ring
      have hcoe_im : (u0 ^ m • τ₀).im = τ₀.im / (p : ℝ) ^ m := by
        have him_val := congrArg Complex.im (hpow_coe m)
        have hdiv : ((p : ℂ) ^ m) = (((p : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
        rw [hdiv, Complex.div_ofReal_im] at him_val
        simpa using him_val
      have hcoe_ns : Complex.normSq ((u0 ^ m • τ₀ : UpperHalfPlane) : ℂ) =
          Complex.normSq (τ₀ : ℂ) / ((p : ℝ) ^ m) ^ 2 := by
        rw [hpow_coe m, map_div₀, map_pow, Complex.normSq_natCast]
        ring
      rw [him_inv, hcoe_im, hcoe_ns]
      have hp0 : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hτ0 : (τ₀ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simpa using τ₀.im_pos.ne')
      have hns0 : Complex.normSq (τ₀ : ℂ) ≠ 0 := (Complex.normSq_pos.mpr hτ0).ne'
      field_simp [hp0, hns0]
    have hwnorm (m : ℕ) :
        weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ S : GL (Fin 2) ℚ)) (w m) = M := by
      have hS_det : 0 < ((mapGL ℚ S : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
        exact one_pos
      rw [weightNorm_rat_slash hS_det, Matrix.SpecialLinearGroup.map_mapGL]
      have hSw : (mapGL ℝ S) • w m = u0 ^ m • τ₀ := by
        rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← sl_moeb]; simp [w]
      rw [hSw]
      exact hiter m
    have hw_atImInfty : Tendsto w atTop atImInfty := by
      rw [_root_.UpperHalfPlane.atImInfty, tendsto_comap_iff]
      simp only [Function.comp_def, hw_im]
      have hτ0 : (τ₀ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simpa using τ₀.im_pos.ne')
      have hc : 0 < τ₀.im / Complex.normSq (τ₀ : ℂ) :=
        div_pos τ₀.im_pos (Complex.normSq_pos.mpr hτ0)
      have hpow : Tendsto (fun m : ℕ ↦ (p : ℝ) ^ m) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt)
      exact hpow.atTop_mul_const hc
    have hlim0 : Tendsto (fun m ↦
        weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ S : GL (Fin 2) ℚ)) (w m))
        atTop (𝓝 0) :=
      (tendsto_weightNorm_slash_atImInfty f S).comp hw_atImInfty
    have hlimM : Tendsto (fun m ↦
        weightNorm ((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] (mapGL ℚ S : GL (Fin 2) ℚ)) (w m))
        atTop (𝓝 M) := by
      simp only [hwnorm]; exact tendsto_const_nhds
    have hM0 : M = 0 := tendsto_nhds_unique hlimM hlim0
    linarith

/-- No nonzero weight-`2` cusp form on `Gamma1 N` is a `T_p`-eigenform with eigenvalue `p + 1`. -/
theorem heckeTCuspNat_eigenvalue_ne_add_one (N : ℕ) [NeZero N] {p : ℕ} (hp : p.Prime)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2} (hf : f ≠ 0) :
    heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) f ≠ ((p + 1 : ℕ) : ℂ) • f := by
  intro h
  have hinj := heckeTCuspNat_sub_add_one_injective N hp
  apply hf
  apply hinj
  simp [LinearMap.sub_apply, h]

end HeckeCuspInjectivity

section ManinDrinfeld

/-- At level `N = 1`, there are no nonzero weight-`2` cusp forms. -/
theorem cuspForm_subsingleton_gamma0_one :
    Subsingleton (CuspForm ((Gamma0 1).map (mapGL ℝ)) 2) := by
  refine ⟨fun f g ↦ ?_⟩
  apply TauCeti.ModularSymbols.periodMap_injective (R := ℚ) (Γ := Gamma0 1) (k := 2) (w := 0) rfl
  apply LinearMap.ext
  intro x
  have hsub := modularSymbols_gamma0_one_subsingleton ℚ
  rw [Subsingleton.elim x 0, map_zero, map_zero]

private lemma exists_poly_factor_not_eval {K : Type*} [Field K] (a : K) :
    ∀ (d : ℕ) (M : Polynomial K), M ≠ 0 → M.natDegree ≤ d →
      ∃ (r : ℕ) (G : Polynomial K), M = (Polynomial.X - Polynomial.C a) ^ r * G ∧ G.eval a ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro M hM hd
    refine ⟨0, M, by simp, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)] at hM ⊢
    simpa using hM
  | succ d ih =>
    intro M hM hd
    by_cases ha : M.eval a = 0
    · obtain ⟨Q, hMQ⟩ := Polynomial.dvd_iff_isRoot.mpr ha
      have hQ0 : Q ≠ 0 := by
        rintro rfl
        simp only [mul_zero] at hMQ
        exact hM hMQ
      have hdeg : Q.natDegree ≤ d := by
        have hsum : M.natDegree = (Polynomial.X - Polynomial.C a).natDegree + Q.natDegree := by
          rw [hMQ]
          exact Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ0
        rw [Polynomial.natDegree_X_sub_C] at hsum
        omega
      obtain ⟨r, G, hQG, hGa⟩ := ih Q hQ0 hdeg
      refine ⟨r + 1, G, ?_, hGa⟩
      rw [hMQ, hQG, pow_succ', mul_assoc]
    · exact ⟨0, M, by simp, ha⟩

private lemma periodMap_aeval_heckeTCuspNat {N : ℕ} [NeZero N] (p : ℕ) [NeZero p]
    (P : Polynomial ℚ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    periodMap ℚ (Gamma1 N) rfl
        (Polynomial.aeval (heckeTCuspNat (N := N) 2 p) (P.map (algebraMap ℚ ℂ)) f) =
      periodMap ℚ (Gamma1 N) rfl f ∘ₗ Polynomial.aeval (heckeTSymbol ℚ 0 N p) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, LinearMap.comp_add, hP, hQ]
  | monomial n q =>
    have hpow : ∀ m : ℕ, ∀ g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2,
        periodMap ℚ (Gamma1 N) rfl ((heckeTCuspNat (N := N) 2 p ^ m) g) =
          periodMap ℚ (Gamma1 N) rfl g ∘ₗ (heckeTSymbol ℚ 0 N p ^ m) := by
      intro m
      induction m with
      | zero => intro g; ext z; simp
      | succ m hm =>
        intro g
        rw [pow_succ', mul_apply_eq_comp]
        have hT := periodMap_heckeTCuspNat (R := ℚ) N p (k := 2) (w := 0) rfl
          ((heckeTCuspNat (N := N) 2 p ^ m) g)
        rw [hT, hm g, pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, _root_.map_smul, hpow n f]
    apply LinearMap.ext
    intro x
    simp [Algebra.smul_def, mul_comm]

private lemma hecke_factor_period_aux {N : ℕ} [NeZero N] (p : ℕ) [NeZero p]
    (a c : ℚ) (hc0 : c ≠ 0) (G H : Polynomial ℚ)
    (hGH : G - Polynomial.C c = (Polynomial.X - Polynomial.C a) * H)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (hG : Polynomial.aeval (heckeTCuspNat (N := N) 2 p) (G.map (algebraMap ℚ ℂ)) f = 0)
    (x : ModularSymbols ℚ (Gamma1 N) 0) :
    periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f x =
      periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f
        ((-c⁻¹) • (heckeTSymbol ℚ 0 N p -
          a • (1 : Module.End ℚ (ModularSymbols ℚ (Gamma1 N) 0)))
          (Polynomial.aeval (heckeTSymbol ℚ 0 N p) H x)) := by
  have halg_sym :
      algebraMap ℚ (Module.End ℚ (ModularSymbols ℚ (Gamma1 N) 0)) a =
        a • (1 : Module.End ℚ (ModularSymbols ℚ (Gamma1 N) 0)) :=
    Algebra.algebraMap_eq_smul_one a
  have hGH_sym :
      (heckeTSymbol ℚ 0 N p - a • (1 : Module.End ℚ (ModularSymbols ℚ (Gamma1 N) 0))) *
        Polynomial.aeval (heckeTSymbol ℚ 0 N p) H =
      Polynomial.aeval (heckeTSymbol ℚ 0 N p) (G - Polynomial.C c) := by
    rw [hGH, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, halg_sym]
  have hy_eq : (-c⁻¹) • (heckeTSymbol ℚ 0 N p -
        a • (1 : Module.End ℚ (ModularSymbols ℚ (Gamma1 N) 0)))
        (Polynomial.aeval (heckeTSymbol ℚ 0 N p) H x) =
      (-c⁻¹) • Polynomial.aeval (heckeTSymbol ℚ 0 N p) (G - Polynomial.C c) x :=
    congrArg ((-c⁻¹) • ·)
      ((mul_apply_eq_comp _ _ x).symm.trans
        (congrArg (fun φ : Module.End ℚ (ModularSymbols ℚ (Gamma1 N) 0) ↦ φ x) hGH_sym))
  have hcomp : periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f
        (Polynomial.aeval (heckeTSymbol ℚ 0 N p) (G - Polynomial.C c) x) =
      periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl
        (Polynomial.aeval (heckeTCuspNat (N := N) 2 p)
          ((G - Polynomial.C c).map (algebraMap ℚ ℂ)) f) x :=
    (LinearMap.congr_fun (periodMap_aeval_heckeTCuspNat p (G - Polynomial.C c) f) x).symm
  have hGC_cusp : Polynomial.aeval (heckeTCuspNat (N := N) 2 p)
        ((G - Polynomial.C c).map (algebraMap ℚ ℂ)) f = -(c : ℂ) • f := by
    rw [Polynomial.map_sub, map_sub, Polynomial.map_C, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, hG]
    simp
  have hper1 : periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f
        ((-c⁻¹) • Polynomial.aeval (heckeTSymbol ℚ 0 N p) (G - Polynomial.C c) x) =
      (algebraMap ℚ ℂ (-c⁻¹)) * periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f
        (Polynomial.aeval (heckeTSymbol ℚ 0 N p) (G - Polynomial.C c) x) := by
    rw [_root_.map_smul, Algebra.smul_def]
  have hper2 : periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl (-(c : ℂ) • f) x =
      -(c : ℂ) * periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f x := by
    rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hy_eq, hper1, hcomp, hGC_cusp, hper2]
  have hcC : (c : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc0
  symm
  calc
    (algebraMap ℚ ℂ (-c⁻¹)) * (-(c : ℂ) * periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f x)
      = (((c⁻¹ : ℚ) : ℂ) * (c : ℂ)) * periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f x := by
          simp only [map_neg, eq_ratCast]; ring
    _ = ((c : ℂ)⁻¹ * (c : ℂ)) * periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f x := by
          rw [Rat.cast_inv]
    _ = periodMap ℚ (Gamma1 N) (k := 2) (w := 0) rfl f x := by simp [hcC]

/-- **Unconditional Manin–Drinfeld Theorem for `Γ₁(N)` (Rational Form)**: for every `N ≥ 1`
and every weight-`2` modular symbol `x ∈ M₂(Γ₁(N); ℚ)`, there exists a cuspidal modular symbol
`y ∈ S₂(Γ₁(N); ℚ)` having the exact same periods as `x` against every weight-`2` cusp form on
`Γ₁(N)`. -/
theorem maninDrinfeld_cuspidal_approximation (N : ℕ) [NeZero N]
    (x : ModularSymbols ℚ (Gamma1 N) 0) :
    ∃ y ∈ CuspidalModularSymbols ℚ (Gamma1 N) 0,
      ∀ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2,
        periodMap ℚ (Gamma1 N) rfl f x = periodMap ℚ (Gamma1 N) rfl f y := by
  obtain ⟨p, _hp1, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 1 (NeZero.ne N) (Nat.coprime_one_left N)
  have : NeZero p := ⟨hp.ne_zero⟩
  let T : Module.End ℚ (ModularSymbols ℚ (Gamma1 N) 0) := heckeTSymbol ℚ 0 N p
  let I_sym : Module.End ℚ (ModularSymbols ℚ (Gamma1 N) 0) := 1
  let T_cusp : Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) := heckeTCuspNat (N := N) 2 p
  let I_cusp : Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) := 1
  let a : ℚ := ((p + 1 : ℕ) : ℚ)
  let M : Polynomial ℚ := minpoly ℚ T
  have hM0 : M ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)
  obtain ⟨r, G, hMG, hGa⟩ := exists_poly_factor_not_eval a M.natDegree M hM0 le_rfl
  let c : ℚ := G.eval a
  have hc0 : c ≠ 0 := hGa
  obtain ⟨H, hGH⟩ := Polynomial.dvd_iff_isRoot.mpr
    (by simp [c] : (G - Polynomial.C c).eval a = 0)
  have halg (z : ℂ) :
      algebraMap ℂ (Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)) z = z • I_cusp :=
    Algebra.algebraMap_eq_smul_one z
  have hG_cusp : ∀ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2,
      Polynomial.aeval T_cusp (G.map (algebraMap ℚ ℂ)) f = 0 := by
    intro f
    have hM_cusp : Polynomial.aeval T_cusp (M.map (algebraMap ℚ ℂ)) f = 0 := by
      apply TauCeti.ModularSymbols.periodMap_injective (R := ℚ) (Γ := Gamma1 N) (k := 2) (w := 0)
        rfl
      rw [periodMap_aeval_heckeTCuspNat]
      have hMT : Polynomial.aeval T M = 0 := minpoly.aeval ℚ T
      simp [M, T, hMT]
    have hfact : Polynomial.aeval T_cusp (M.map (algebraMap ℚ ℂ)) =
        (T_cusp - ((p + 1 : ℕ) : ℂ) • I_cusp) ^ r *
          Polynomial.aeval T_cusp (G.map (algebraMap ℚ ℂ)) := by
      rw [hMG, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        halg ((algebraMap ℚ ℂ) a)]
      simp [a]
    rw [hfact, mul_apply_eq_comp] at hM_cusp
    have hinj (m : ℕ) : Function.Injective ((T_cusp - ((p + 1 : ℕ) : ℂ) • I_cusp) ^ m) := by
      induction m with
      | zero =>
        simp only [pow_zero, FunLike.coe_one_eq_id]
        exact Function.injective_id
      | succ m ih =>
        rw [pow_succ', Module.End.mul_eq_comp]
        exact (heckeTCuspNat_sub_add_one_injective N hp).comp ih
    exact hinj r (by simpa using hM_cusp)
  let y : ModularSymbols ℚ (Gamma1 N) 0 :=
    (-c⁻¹) • (T - a • I_sym) (Polynomial.aeval T H x)
  refine ⟨y, ?_, fun f ↦ ?_⟩
  · rw [mem_cuspidalModularSymbols_iff, _root_.map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, _root_.map_smul, boundaryMap_heckeTSymbol,
      heckeTBoundary_zero_eq_add_one_smul_of_modEq hp hmod]
    simp [a]
  · exact hecke_factor_period_aux p a c hc0 G H hGH f (hG_cusp f) x

/-- **Unconditional Manin–Drinfeld Theorem for Cusp Pairs `{α, β}` on `Γ₁(N)`**: for every
`N ≥ 1` and any two cusps `α, β ∈ ℙ¹(ℚ)`, there exists a rational cuspidal modular symbol `y`
having the same periods as `{α, β}` against every weight-`2` cusp form on `Γ₁(N)`. -/
theorem maninDrinfeld_cusp_symbol_approximation (N : ℕ) [NeZero N] (α β : OnePoint ℚ) :
    ∃ y ∈ CuspidalModularSymbols ℚ (Gamma1 N) 0,
      ∀ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2,
        periodMap ℚ (Gamma1 N) rfl f (symbol (Gamma1 N) α β
          ((homogeneousSubmoduleZeroEquiv ℚ).symm 1)) = periodMap ℚ (Gamma1 N) rfl f y :=
  maninDrinfeld_cuspidal_approximation N _

/-- Compatibility of the period pairing with coefficient base-change `ℤ → R`. -/
theorem periodMap_modularSymbolsCoe (R : Type*) [CommRing R] [Algebra R ℂ]
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {w : ℕ}
    (hk : k = w + 2) (f : CuspForm (Γ.map (mapGL ℝ)) k) (x : ModularSymbols ℤ Γ w) :
    periodMap R Γ hk f (modularSymbolsCoe R Γ w x) = periodMap ℤ Γ hk f x := by
  have hspan : Submodule.span ℤ (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
      Fin (w + 1) ↦ symbol Γ p.1 p.2.1 (binaryFormMonomialBasis ℤ w p.2.2)) = ⊤ := by
    rw [eq_top_iff]
    calc
      (⊤ : Submodule ℤ (ModularSymbols ℤ Γ w))
        = Submodule.span ℤ (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
            homogeneousSubmodule (Fin 2) ℤ w ↦ symbol Γ p.1 p.2.1 p.2.2) :=
          (span_symbol_eq_top (R := ℤ) (Γ := Γ) (w := w)).symm
      _ ≤ _ := by
          rw [Submodule.span_le]
          rintro _ ⟨⟨α, β, P⟩, rfl⟩
          dsimp only
          have hP : P = ∑ j : Fin (w + 1),
              (binaryFormMonomialBasis ℤ w).repr P j • binaryFormMonomialBasis ℤ w j :=
            ((binaryFormMonomialBasis ℤ w).sum_repr P).symm
          rw [hP, map_sum]
          refine Submodule.sum_mem _ fun j _ ↦ ?_
          rw [_root_.map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, β, j), rfl⟩)
  have hx : x ∈ Submodule.span ℤ (Set.range fun p : OnePoint ℚ × OnePoint ℚ ×
      Fin (w + 1) ↦ symbol Γ p.1 p.2.1 (binaryFormMonomialBasis ℤ w p.2.2)) :=
    hspan ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨α, β, j⟩, rfl⟩
    rw [modularSymbolsCoe_symbol, mapHomogeneousSubmodule_binaryFormMonomialBasis,
      periodMap_symbol, periodMap_symbol]
    congr 1
    funext τ
    simp only [periodIntegrand_apply, coe_binaryFormMonomialBasis, map_mul, map_pow,
      MvPolynomial.aeval_X]
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro n u _ hu
    rw [map_zsmul, map_zsmul, map_zsmul, hu]

/-- **Unconditional Manin–Drinfeld Theorem for `Γ₁(N)` (Integral Form)**: for every `N ≥ 1` and
every integral modular symbol `x : ModularSymbols ℤ (Gamma1 N) 0`, there exist `d > 0` and an
integral cuspidal modular symbol `y ∈ CuspidalModularSymbols ℤ (Gamma1 N) 0` such that
`(d : ℂ) * periodMap ℤ (Gamma1 N) rfl f x = periodMap ℤ (Gamma1 N) rfl f y` for all weight-`2`
cusp forms `f` on `Γ₁(N)`. -/
theorem maninDrinfeld_integral_cuspidal (N : ℕ) [NeZero N]
    (x : ModularSymbols ℤ (Gamma1 N) 0) :
    ∃ (d : ℕ) (y : ModularSymbols ℤ (Gamma1 N) 0),
      0 < d ∧ y ∈ CuspidalModularSymbols ℤ (Gamma1 N) 0 ∧
        ∀ f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2,
          (d : ℂ) * periodMap ℤ (Gamma1 N) rfl f x = periodMap ℤ (Gamma1 N) rfl f y := by
  obtain ⟨yQ, hyQ_cusp, hyQ_per⟩ :=
    maninDrinfeld_cuspidal_approximation N (modularSymbolsCoe ℚ (Gamma1 N) 0 x)
  obtain ⟨d, y, hd, hy⟩ := exists_nat_smul_eq_modularSymbolsCoe (Gamma1 N) yQ
  refine ⟨d, y, hd, ?_, fun f ↦ ?_⟩
  · rw [mem_cuspidalModularSymbols_iff]
    apply boundarySymbolsCoe_zero_injective (Gamma1 N)
    rw [map_zero, ← boundaryMap_modularSymbolsCoe, hy, _root_.map_smul,
      mem_cuspidalModularSymbols_iff.mp hyQ_cusp, smul_zero]
  · rw [← periodMap_modularSymbolsCoe ℚ rfl f y, hy, _root_.map_smul,
      ← hyQ_per f, periodMap_modularSymbolsCoe ℚ rfl f x]
    simp [Algebra.smul_def]

end ManinDrinfeld

section PushforwardAndGamma0

private lemma modularSymbolsPush_invariance (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ) (γ : Γ₁) :
    (Representation.Coinvariants.mk ((symbolRep R w).comp Γ₂.subtype) :
        degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
          ModularSymbols R Γ₂ w) ∘ₗ
        ((symbolRep R w).comp Γ₁.subtype) γ =
      Representation.Coinvariants.mk ((symbolRep R w).comp Γ₂.subtype) := by
  refine LinearMap.ext fun x ↦ ?_
  exact Representation.Coinvariants.mk_self_apply ((symbolRep R w).comp Γ₂.subtype)
    (⟨(γ : SL(2, ℤ)), hle γ.2⟩ : Γ₂) x

/-- **Pushforward on modular symbols**: the canonical `R`-linear surjection
`𝕄_w(Γ₁; R) →ₗ[R] 𝕄_w(Γ₂; R)` induced by a subgroup inclusion `Γ₁ ≤ Γ₂`. -/
noncomputable def modularSymbolsPush (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ) :
    ModularSymbols R Γ₁ w →ₗ[R] ModularSymbols R Γ₂ w :=
  Representation.Coinvariants.lift ((symbolRep R w).comp Γ₁.subtype)
    (Representation.Coinvariants.mk ((symbolRep R w).comp Γ₂.subtype))
    (modularSymbolsPush_invariance R hle w)

/-- Pushforward maps modular symbol generators `{α, β} ⊗ P` to `{α, β} ⊗ P`. -/
theorem modularSymbolsPush_symbol (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ)
    (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    modularSymbolsPush R hle w (symbol Γ₁ α β P) = symbol Γ₂ α β P := by
  simp [modularSymbolsPush, symbol_apply, Representation.Coinvariants.lift_mk]

/-- Pushforward maps Manin symbol generators `[g] ⊗ P` to `[g] ⊗ P`. -/
theorem modularSymbolsPush_maninSymbol (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ)
    (g : SL(2, ℤ)) (P : homogeneousSubmodule (Fin 2) R w) :
    modularSymbolsPush R hle w (maninSymbol Γ₁ g P) = maninSymbol Γ₂ g P := by
  rw [maninSymbol_apply, maninSymbol_apply, modularSymbolsPush_symbol]

/-- Surjectivity of modular-symbol pushforward along `Γ₁ ≤ Γ₂`. -/
theorem modularSymbolsPush_surjective (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ) :
    Function.Surjective (modularSymbolsPush R hle w) := by
  intro y
  have hy : y ∈ (⊤ : Submodule R (ModularSymbols R Γ₂ w)) := trivial
  rw [← span_symbol_eq_top] at hy
  refine Submodule.span_induction ?_ ⟨0, map_zero _⟩ ?_ ?_ hy
  · rintro _ ⟨⟨α, β, P⟩, rfl⟩
    exact ⟨symbol Γ₁ α β P, modularSymbolsPush_symbol R hle w α β P⟩
  · rintro a b _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ x y⟩
  · rintro r a _ ⟨x, rfl⟩
    exact ⟨r • x, map_smul _ r x⟩

private lemma boundarySymbolsPush_invariance (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ) (γ : Γ₁) :
    (Representation.Coinvariants.mk
        (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ₂.subtype) :
        R[OnePoint ℚ] ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
          BoundarySymbols R Γ₂ w) ∘ₗ
        (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ₁.subtype) γ =
      Representation.Coinvariants.mk
        (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ₂.subtype) := by
  refine LinearMap.ext fun x ↦ ?_
  exact Representation.Coinvariants.mk_self_apply
    (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ₂.subtype)
    (⟨(γ : SL(2, ℤ)), hle γ.2⟩ : Γ₂) x

/-- **Pushforward on boundary symbols**: the canonical `R`-linear surjection
`𝔹_w(Γ₁; R) →ₗ[R] 𝔹_w(Γ₂; R)` induced by a subgroup inclusion `Γ₁ ≤ Γ₂`. -/
noncomputable def boundarySymbolsPush (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ) :
    BoundarySymbols R Γ₁ w →ₗ[R] BoundarySymbols R Γ₂ w :=
  Representation.Coinvariants.lift
    (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ₁.subtype)
    (Representation.Coinvariants.mk
      (((divisorRep R).tprod (binaryFormSLRep R w)).comp Γ₂.subtype))
    (boundarySymbolsPush_invariance R hle w)

/-- Boundary-symbol pushforward maps cusp generators `[α] ⊗ P` to `[α] ⊗ P`. -/
@[simp]
theorem boundarySymbolsPush_boundaryCusp (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ)
    (α : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    boundarySymbolsPush R hle w (boundaryCusp Γ₁ α P) = boundaryCusp Γ₂ α P := by
  simp [boundarySymbolsPush, boundaryCusp_apply, Representation.Coinvariants.lift_mk]

/-- Surjectivity of boundary-symbol pushforward along `Γ₁ ≤ Γ₂`. -/
theorem boundarySymbolsPush_surjective (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ) :
    Function.Surjective (boundarySymbolsPush R hle w) := by
  intro y
  have hy : y ∈ (⊤ : Submodule R (BoundarySymbols R Γ₂ w)) := trivial
  rw [← span_boundaryCusp_eq_top] at hy
  refine Submodule.span_induction ?_ ⟨0, map_zero _⟩ ?_ ?_ hy
  · rintro _ ⟨⟨α, P⟩, rfl⟩
    exact ⟨boundaryCusp Γ₁ α P, boundarySymbolsPush_boundaryCusp R hle w α P⟩
  · rintro a b _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ x y⟩
  · rintro r a _ ⟨x, rfl⟩
    exact ⟨r • x, map_smul _ r x⟩

/-- Compatibility of the boundary map with subgroup pushforward along `Γ₁ ≤ Γ₂`. -/
theorem boundaryMap_modularSymbolsPush (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ) (x : ModularSymbols R Γ₁ w) :
    boundaryMap R Γ₂ w (modularSymbolsPush R hle w x) =
      boundarySymbolsPush R hle w (boundaryMap R Γ₁ w x) :=
  LinearMap.congr_fun
    (symbol_span_eq (boundaryMap R Γ₂ w ∘ₗ modularSymbolsPush R hle w)
      (boundarySymbolsPush R hle w ∘ₗ boundaryMap R Γ₁ w) fun α β P ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, modularSymbolsPush_symbol,
          boundaryMap_symbol, boundaryMap_symbol, map_sub, boundarySymbolsPush_boundaryCusp,
          boundarySymbolsPush_boundaryCusp])
    x

/-- Subgroup pushforward preserves cuspidal modular symbols. -/
theorem modularSymbolsPush_mem_cuspidalModularSymbols (R : Type*) [CommRing R]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hle : Γ₁ ≤ Γ₂) (w : ℕ)
    {x : ModularSymbols R Γ₁ w} (hx : x ∈ CuspidalModularSymbols R Γ₁ w) :
    modularSymbolsPush R hle w x ∈ CuspidalModularSymbols R Γ₂ w := by
  rw [mem_cuspidalModularSymbols_iff] at hx ⊢
  rw [boundaryMap_modularSymbolsPush, hx, map_zero]

/-- Adjointness of `CuspForm.restrict` and `modularSymbolsPush` under the period pairing. -/
theorem periodMap_restrict_eq_periodMap_modularSymbolsPush
    (R : Type*) [CommRing R] [Algebra R ℂ]
    {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} [Γ₁.FiniteIndex] [Γ₂.FiniteIndex]
    (hle : Γ₁ ≤ Γ₂) {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm (Γ₂.map (mapGL ℝ)) k) (x : ModularSymbols R Γ₁ w) :
    periodMap R Γ₁ hk (CuspForm.restrict (Subgroup.map_mono hle) f) x =
      periodMap R Γ₂ hk f (modularSymbolsPush R hle w x) := by
  refine LinearMap.congr_fun (symbol_span_eq _
    (periodMap R Γ₂ hk f ∘ₗ modularSymbolsPush R hle w) fun α β P ↦ ?_) x
  rw [LinearMap.comp_apply, modularSymbolsPush_symbol, periodMap_symbol, periodMap_symbol]
  have hpi : periodIntegrand (⇑(CuspForm.restrict (Subgroup.map_mono hle) f)) P =
      periodIntegrand (⇑f) P := by
    ext z
    simp [periodIntegrand_apply]
  rw [hpi]

/-- **Manin–Drinfeld theorem (rational period-approximation form) for `Γ₀(N)`**:
every `x ∈ 𝕄₂(Γ₀(N); ℚ)` agrees in all weight-2 period pairings with some cuspidal class
`y ∈ 𝕊₂(Γ₀(N); ℚ)`. -/
theorem maninDrinfeld_gamma0_cuspidal_approximation (N : ℕ) [NeZero N]
    (x : ModularSymbols ℚ (Gamma0 N) 0) :
    ∃ y ∈ CuspidalModularSymbols ℚ (Gamma0 N) 0,
      ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        periodMap ℚ (Gamma0 N) rfl f x = periodMap ℚ (Gamma0 N) rfl f y := by
  obtain ⟨x₁, rfl⟩ := modularSymbolsPush_surjective ℚ (Gamma1_in_Gamma0 N) 0 x
  obtain ⟨y₁, hy₁, hper⟩ := maninDrinfeld_cuspidal_approximation N x₁
  refine ⟨modularSymbolsPush ℚ (Gamma1_in_Gamma0 N) 0 y₁,
    modularSymbolsPush_mem_cuspidalModularSymbols ℚ (Gamma1_in_Gamma0 N) 0 hy₁, fun f ↦ ?_⟩
  rw [← periodMap_restrict_eq_periodMap_modularSymbolsPush,
    ← periodMap_restrict_eq_periodMap_modularSymbolsPush]
  exact hper _

/-- **Manin–Drinfeld theorem for `Γ₀(N)` cusp symbols `{α, β}`**:
the pairing of any rational cusp symbol `{α, β}` against `S₂(Γ₀(N))` is realized by a cuspidal
rational modular symbol. -/
theorem maninDrinfeld_gamma0_cusp_symbol_approximation (N : ℕ) [NeZero N]
    (α β : OnePoint ℚ) :
    ∃ y ∈ CuspidalModularSymbols ℚ (Gamma0 N) 0,
      ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
        periodMap ℚ (Gamma0 N) rfl f
          (symbol (Gamma0 N) α β ((homogeneousSubmoduleZeroEquiv ℚ).symm 1)) =
          periodMap ℚ (Gamma0 N) rfl f y :=
  maninDrinfeld_gamma0_cuspidal_approximation N
    (symbol (Gamma0 N) α β ((homogeneousSubmoduleZeroEquiv ℚ).symm 1))

/-- **Integral Manin–Drinfeld theorem for `Γ₀(N)`**:
for any integral modular symbol `x ∈ 𝕄₂(Γ₀(N); ℤ)`, there exists a positive integer `d` and an
integral cuspidal symbol `y ∈ 𝕊₂(Γ₀(N); ℤ)` such that `(d : ℂ) * ⟨f, x⟩ = ⟨f, y⟩` for every
`f ∈ S₂(Γ₀(N))`. -/
theorem maninDrinfeld_gamma0_integral_cuspidal (N : ℕ) [NeZero N]
    (x : ModularSymbols ℤ (Gamma0 N) 0) :
    ∃ (d : ℕ) (y : ModularSymbols ℤ (Gamma0 N) 0),
      0 < d ∧ y ∈ CuspidalModularSymbols ℤ (Gamma0 N) 0 ∧
        ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
          (d : ℂ) * periodMap ℤ (Gamma0 N) rfl f x = periodMap ℤ (Gamma0 N) rfl f y := by
  obtain ⟨x₁, rfl⟩ := modularSymbolsPush_surjective ℤ (Gamma1_in_Gamma0 N) 0 x
  obtain ⟨d, y₁, hd, hy₁, hper⟩ := maninDrinfeld_integral_cuspidal N x₁
  refine ⟨d, modularSymbolsPush ℤ (Gamma1_in_Gamma0 N) 0 y₁, hd,
    modularSymbolsPush_mem_cuspidalModularSymbols ℤ (Gamma1_in_Gamma0 N) 0 hy₁, fun f ↦ ?_⟩
  rw [← periodMap_restrict_eq_periodMap_modularSymbolsPush,
    ← periodMap_restrict_eq_periodMap_modularSymbolsPush]
  exact hper _

/-- **Level-1 period vanishing witness**: every weight-2 period pairing for `Γ₀(1)` vanishes
identically. -/
theorem witness_periodMap_gamma0_one_eq_zero (R : Type*) [CommRing R] [Algebra R ℂ]
    (f : CuspForm ((Gamma0 1).map (mapGL ℝ)) 2) (x : ModularSymbols R (Gamma0 1) 0) :
    periodMap R (Gamma0 1) rfl f x = 0 := by
  have : Subsingleton (ModularSymbols R (Gamma0 1) 0) :=
    modularSymbols_gamma0_one_subsingleton R
  rw [Subsingleton.elim x 0, map_zero]

end PushforwardAndGamma0

section HeckeAndAtkinLehnerPeriod

/-- Compatibility of the period map with a double-coset Hecke operator on `S_k(Γ₀(N))`. -/
theorem periodMap_heckeSlashGamma0CuspFormEnd {R : Type*} [CommRing R] [Algebra R ℂ]
    {N : ℕ} [NeZero N]
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))
    {k : ℤ} {w : ℕ} (hk : k = w + 2) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    periodMap R (Gamma0 N) hk (heckeSlashGamma0CuspFormEnd k D f) =
      periodMap R (Gamma0 N) hk f ∘ₗ
        heckeSymbol (Gamma0 N) (Gamma0 N) D (Delta0_le_intEntries N D.out.2) := by
  have h : heckeSlashGamma0CuspFormEnd k D f =
      heckeSlashCuspFormEnd k D (out_mem_glpos_of_delta0 N D) f :=
    DFunLike.coe_injective (by rw [coe_heckeSlashGamma0CuspFormEnd, coe_heckeSlashCuspFormEnd])
  rw [h]
  exact periodMap_heckeSlashCuspFormEnd D (out_mem_glpos_of_delta0 N D)
    (Delta0_le_intEntries N D.out.2) hk f

/-- Compatibility of the period map with `T_n` on `Γ₀(N)`: `⟪T_n f, x⟫ = ⟪f, T_n x⟫`. -/
theorem periodMap_heckeTSymbolGamma0 {R : Type*} [CommRing R] [Algebra R ℂ]
    (N n : ℕ) [NeZero N] {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    periodMap R (Gamma0 N) hk
        (heckeSlashGamma0CuspFormEnd k
          (diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N) f) =
      periodMap R (Gamma0 N) hk f ∘ₗ heckeTSymbolGamma0 R w N n := by
  rw [heckeTSymbolGamma0_def]
  exact periodMap_heckeSlashGamma0CuspFormEnd
    (diagCosetGamma0 N ![1, n] fun _ ↦ Nat.coprime_one_left N) hk f

private lemma map_atkinLehnerGLRat_eq {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (h : IsAtkinLehnerMatrix N Q M) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (atkinLehnerGLRat hQ h) =
      atkinLehnerGL hQ h := by
  refine Units.ext ?_
  ext i j
  simp [coe_atkinLehnerGLRat, coe_atkinLehnerGL]

private lemma det_atkinLehnerGLRat_pos {N Q : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : 0 < Q) (h : IsAtkinLehnerMatrix N Q M) :
    0 < (atkinLehnerGLRat hQ h : Matrix (Fin 2) (Fin 2) ℚ).det := by
  rw [coe_atkinLehnerGLRat, ← Int.cast_det, h.det_eq]
  exact_mod_cast hQ

/-- Compatibility of the period map with the Atkin–Lehner operator `W_Q` on `S_k(Γ₀(N))`:
`⟪W_Q f, x⟫ = ⟪f, W_Q x⟫`. -/
theorem periodMap_atkinLehnerOperatorCusp {R : Type*} [CommRing R] [Algebra R ℂ]
    {N Q : ℕ} [NeZero N] (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsAtkinLehnerMatrix N Q M) {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    periodMap R (Gamma0 N) hk (atkinLehnerOperatorCusp hQ hQN h k f) =
      periodMap R (Gamma0 N) hk f ∘ₗ atkinLehnerSymbolGamma0 R w hQ hQN h := by
  refine symbol_span_eq _ _ fun α β P ↦ ?_
  rw [LinearMap.comp_apply, atkinLehnerSymbolGamma0_symbol, periodMap_symbol, periodMap_symbol]
  have hf : (⇑(atkinLehnerOperatorCusp hQ hQN h k f) : ℍ → ℂ) =
      ⇑f ∣[k] atkinLehnerGLRat hQ h := by
    rw [coe_atkinLehnerOperatorCusp, ModularForm.rat_slash, map_atkinLehnerGLRat_eq hQ h]
  have hpi : periodIntegrand (⇑(atkinLehnerOperatorCusp hQ hQN h k f)) P =
      periodIntegrand (⇑f ∣[k] atkinLehnerGLRat hQ h) P := by
    funext τ
    simp [periodIntegrand_apply, hf]
  rw [hpi]
  exact cuspIntegral_periodIntegrand_slash hk (⇑f) P (coe_atkinLehnerGLRat hQ h)
    (det_atkinLehnerGLRat_pos hQ h) α β

/-- Compatibility of the period map with the Atkin–Lehner operator `W_Q` on `S_k(Γ₁(N))`:
`⟪W_Q f, x⟫ = ⟪f, W_Q x⟫`. -/
theorem periodMap_atkinLehnerOperatorGamma1Cusp {R : Type*} [CommRing R] [Algebra R ℂ]
    {N Q : ℕ} [NeZero N] (hQ : 0 < Q) (hQN : Q ∣ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : IsAtkinLehnerMatrix N Q M) {k : ℤ} {w : ℕ} (hk : k = w + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    periodMap R (Gamma1 N) hk (atkinLehnerOperatorGamma1Cusp hQ hQN h k f) =
      periodMap R (Gamma1 N) hk f ∘ₗ atkinLehnerSymbolGamma1 R w hQ hQN h := by
  refine symbol_span_eq _ _ fun α β P ↦ ?_
  rw [LinearMap.comp_apply, atkinLehnerSymbolGamma1_symbol, periodMap_symbol, periodMap_symbol]
  have hf : (⇑(atkinLehnerOperatorGamma1Cusp hQ hQN h k f) : ℍ → ℂ) =
      ⇑f ∣[k] atkinLehnerGLRat hQ h := by
    rw [coe_atkinLehnerOperatorGamma1Cusp, ModularForm.rat_slash, map_atkinLehnerGLRat_eq hQ h]
  have hpi : periodIntegrand (⇑(atkinLehnerOperatorGamma1Cusp hQ hQN h k f)) P =
      periodIntegrand (⇑f ∣[k] atkinLehnerGLRat hQ h) P := by
    funext τ
    simp [periodIntegrand_apply, hf]
  rw [hpi]
  exact cuspIntegral_periodIntegrand_slash hk (⇑f) P (coe_atkinLehnerGLRat hQ h)
    (det_atkinLehnerGLRat_pos hQ h) α β

end HeckeAndAtkinLehnerPeriod

section PeriodLeftKernel

/-- The left kernel of the period pairing on `ModularSymbols R Γ w`: the `R`-submodule of
modular symbols orthogonal to every weight-`k` cusp form (`k = w + 2`). -/
noncomputable def periodLeftKernel (R : Type*) [CommRing R] [Algebra R ℂ]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {k : ℤ} {w : ℕ} (hk : k = w + 2) :
    Submodule R (ModularSymbols R Γ w) :=
  ⨅ f : CuspForm (Γ.map (mapGL ℝ)) k, LinearMap.ker (periodMap R Γ hk f)

@[simp]
theorem mem_periodLeftKernel_iff {R : Type*} [CommRing R] [Algebra R ℂ]
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {w : ℕ} {hk : k = w + 2}
    {x : ModularSymbols R Γ w} :
    x ∈ periodLeftKernel R Γ hk ↔
      ∀ f : CuspForm (Γ.map (mapGL ℝ)) k, periodMap R Γ hk f x = 0 := by
  simp [periodLeftKernel, Submodule.mem_iInf]

/-- **Manin–Drinfeld kernel splitting for `Γ₁(N)`**: weight-`2` rational modular symbols are
spanned by cuspidal modular symbols together with the left kernel of the period pairing. -/
theorem cuspidal_sup_periodLeftKernel_eq_top_gamma1 (N : ℕ) [NeZero N] :
    CuspidalModularSymbols ℚ (Gamma1 N) 0 ⊔ periodLeftKernel ℚ (Gamma1 N) rfl = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hper⟩ := maninDrinfeld_cuspidal_approximation N x
  have hker : x - y ∈ periodLeftKernel ℚ (Gamma1 N) rfl := by
    rw [mem_periodLeftKernel_iff]
    intro f
    rw [map_sub, hper f, sub_self]
  simpa only [add_sub_cancel] using Submodule.add_mem_sup hy hker

/-- **Manin–Drinfeld kernel splitting for `Γ₀(N)`**: weight-`2` rational modular symbols are
spanned by cuspidal modular symbols together with the left kernel of the period pairing. -/
theorem cuspidal_sup_periodLeftKernel_eq_top_gamma0 (N : ℕ) [NeZero N] :
    CuspidalModularSymbols ℚ (Gamma0 N) 0 ⊔ periodLeftKernel ℚ (Gamma0 N) rfl = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hper⟩ := maninDrinfeld_gamma0_cuspidal_approximation N x
  have hker : x - y ∈ periodLeftKernel ℚ (Gamma0 N) rfl := by
    rw [mem_periodLeftKernel_iff]
    intro f
    rw [map_sub, hper f, sub_self]
  simpa only [add_sub_cancel] using Submodule.add_mem_sup hy hker

private lemma exists_vanishing_period_lift_of_mem_ker_boundaryDegree
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (hsup : CuspidalModularSymbols ℚ Γ 0 ⊔ periodLeftKernel ℚ Γ rfl = ⊤)
    {b : BoundarySymbols ℚ Γ 0} (hb : b ∈ LinearMap.ker (boundaryDegree ℚ Γ)) :
    ∃ x ∈ periodLeftKernel ℚ Γ rfl, boundaryMap ℚ Γ 0 x = b := by
  rw [← range_boundaryMap_zero_eq_ker_boundaryDegree] at hb
  obtain ⟨x₀, rfl⟩ := hb
  have hx₀ : x₀ ∈ CuspidalModularSymbols ℚ Γ 0 ⊔ periodLeftKernel ℚ Γ rfl :=
    hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, x, hx, hyx⟩ := Submodule.mem_sup.mp hx₀
  refine ⟨x, hx, ?_⟩
  rw [← hyx, map_add, mem_cuspidalModularSymbols_iff.mp hy, zero_add]

/-- Every degree-zero rational boundary symbol for `Γ₁(N)` lifts to a rational modular symbol
whose periods against all weight-`2` cusp forms vanish. -/
theorem exists_vanishing_period_lift_of_mem_ker_boundaryDegree_gamma1 (N : ℕ) [NeZero N]
    {b : BoundarySymbols ℚ (Gamma1 N) 0}
    (hb : b ∈ LinearMap.ker (boundaryDegree ℚ (Gamma1 N))) :
    ∃ x ∈ periodLeftKernel ℚ (Gamma1 N) rfl, boundaryMap ℚ (Gamma1 N) 0 x = b :=
  exists_vanishing_period_lift_of_mem_ker_boundaryDegree
    (cuspidal_sup_periodLeftKernel_eq_top_gamma1 N) hb

/-- Every degree-zero rational boundary symbol for `Γ₀(N)` lifts to a rational modular symbol
whose periods against all weight-`2` cusp forms vanish. -/
theorem exists_vanishing_period_lift_of_mem_ker_boundaryDegree_gamma0 (N : ℕ) [NeZero N]
    {b : BoundarySymbols ℚ (Gamma0 N) 0}
    (hb : b ∈ LinearMap.ker (boundaryDegree ℚ (Gamma0 N))) :
    ∃ x ∈ periodLeftKernel ℚ (Gamma0 N) rfl, boundaryMap ℚ (Gamma0 N) 0 x = b :=
  exists_vanishing_period_lift_of_mem_ker_boundaryDegree
    (cuspidal_sup_periodLeftKernel_eq_top_gamma0 N) hb

end PeriodLeftKernel

end ModularForm.ModularSymbols
