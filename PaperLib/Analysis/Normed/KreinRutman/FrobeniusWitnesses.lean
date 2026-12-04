/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.Frobenius

/-!
# Concrete 3×3 Block Upper-Triangular Frobenius Witness

This module provides a concrete 3×3 block upper-triangular positive operator on
`Lp ℝ 2 (Measure.count : Measure (Fin 3))` illustrating the Schwartz–Frobenius decomposition:
two irreducible diagonal blocks attaining the spectral radius `2`, an intermediate quasinilpotent
atom, strict upper-triangular coupling making `{1}` non-invariant, and algebraic multiplicity `2`
at the top eigenvalue `2`.

## Main declarations

* `MeasureTheory.Lp.witness_frobenius_upperTriangular_finThree`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.Lp

private lemma finiteDimensional_lp_count_finThree :
    FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 3))) := by
  let eval : Lp ℝ 2 (Measure.count : Measure (Fin 3)) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun f i ↦ f i
      map_add' := fun f g ↦ funext fun i ↦ (Measure.ae_count_iff.mp (Lp.coeFn_add f g)) i
      map_smul' := fun c f ↦ funext fun i ↦ (Measure.ae_count_iff.mp (Lp.coeFn_smul c f)) i }
  exact FiniteDimensional.of_injective eval fun f g hfg ↦
    Lp.ext (Measure.ae_count_iff.mpr fun i ↦ congrFun hfg i)

private def finThreeBasis (i : Fin 3) : Lp ℝ 2 (Measure.count : Measure (Fin 3)) :=
  indicatorConstLp 2 (measurableSet_singleton i) (by simp) (1 : ℝ)

private lemma finThreeBasis_apply (i j : Fin 3) :
    finThreeBasis i j = if j = i then 1 else 0 := by
  have h := Measure.ae_count_iff.mp
    (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (Measure.count : Measure (Fin 3)))
      (hs := measurableSet_singleton i) (hμs := by simp) (c := (1 : ℝ))) j
  simpa [finThreeBasis, Set.indicator_apply] using h

private lemma finThreeBasis_ne_zero (i : Fin 3) : finThreeBasis i ≠ 0 := fun h0 ↦ by
  have hv := congrArg (fun g : Lp ℝ 2 Measure.count ↦ g i) h0
  have hz := Measure.ae_count_iff.mp
    (Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (Measure.count : Measure (Fin 3))) i
  change (finThreeBasis i : Fin 3 → ℝ) i =
    ((0 : Lp ℝ 2 Measure.count) : Fin 3 → ℝ) i at hv
  rw [finThreeBasis_apply, hz] at hv; simp at hv

private def finThreeFrobOp :
    Lp ℝ 2 (Measure.count : Measure (Fin 3)) →L[ℝ]
      Lp ℝ 2 (Measure.count : Measure (Fin 3)) :=
  have : FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 3))) :=
    finiteDimensional_lp_count_finThree
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ (2 * f 0 + f 1) • finThreeBasis 0 + f 2 • finThreeBasis 1 +
        (2 * f 2) • finThreeBasis 2
      map_add' := fun f g ↦ by
        have h := Measure.ae_count_iff.mp (Lp.coeFn_add f g)
        have h0 := h 0; have h1 := h 1; have h2 := h 2
        simp only [Pi.add_apply] at h0 h1 h2; rw [h0, h1, h2]; module
      map_smul' := fun r f ↦ by
        have h := Measure.ae_count_iff.mp (Lp.coeFn_smul r f)
        have h0 := h 0; have h1 := h 1; have h2 := h 2
        simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
        rw [h0, h1, h2]; dsimp only [RingHom.id_apply]; module }

private lemma finThreeFrobOp_apply (f : Lp ℝ 2 (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    finThreeFrobOp f i = if i = 0 then 2 * f 0 + f 1 else if i = 1 then f 2 else 2 * f 2 := by
  have ha := Measure.ae_count_iff.mp (Lp.coeFn_add
    ((2 * f 0 + f 1) • finThreeBasis 0 + f 2 • finThreeBasis 1)
    ((2 * f 2) • finThreeBasis 2)) i
  have hb := Measure.ae_count_iff.mp (Lp.coeFn_add
    ((2 * f 0 + f 1) • finThreeBasis 0) (f 2 • finThreeBasis 1)) i
  have hs0 := Measure.ae_count_iff.mp (Lp.coeFn_smul (2 * f 0 + f 1) (finThreeBasis 0)) i
  have hs1 := Measure.ae_count_iff.mp (Lp.coeFn_smul (f 2) (finThreeBasis 1)) i
  have hs2 := Measure.ae_count_iff.mp (Lp.coeFn_smul (2 * f 2) (finThreeBasis 2)) i
  change (((2 * f 0 + f 1) • finThreeBasis 0 + f 2 • finThreeBasis 1 +
    (2 * f 2) • finThreeBasis 2 : Lp ℝ 2 Measure.count) i) = _
  rw [ha, Pi.add_apply, hb, Pi.add_apply, hs0, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, finThreeBasis_apply, finThreeBasis_apply,
    finThreeBasis_apply]
  fin_cases i <;> simp

private lemma mInd_finThree_apply (B : Set (Fin 3)) (hB : MeasurableSet B)
    (f : Lp ℝ 2 (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    (mInd (μ := (Measure.count : Measure (Fin 3)))
        (p := (2 : ℝ≥0∞)) B hB f : Fin 3 → ℝ) i =
      B.indicator (fun _ ↦ (1 : ℝ)) i * f i :=
  Measure.ae_count_iff.mp (coeFn_mInd hB f) i

private lemma finThreeFrobOp_gelfandRadius : gelfandRadius finThreeFrobOp = 2 := by
  have : FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 3))) :=
    finiteDimensional_lp_count_finThree
  have hT_comp : IsCompactOperator finThreeFrobOp :=
    isCompactOperator_of_locallyCompactSpace_dom finThreeFrobOp
  have he0_eig : finThreeFrobOp (finThreeBasis 0) = (2 : ℝ) • finThreeBasis 0 := Lp.ext <|
    Measure.ae_count_iff.mpr fun i ↦ by
      have hs := Measure.ae_count_iff.mp (Lp.coeFn_smul (2 : ℝ) (finThreeBasis 0)) i
      change finThreeFrobOp (finThreeBasis 0) i =
        ((2 : ℝ) • finThreeBasis 0 : Lp ℝ 2 Measure.count) i
      rw [finThreeFrobOp_apply, hs, Pi.smul_apply, smul_eq_mul]
      simp only [finThreeBasis_apply]; fin_cases i <;> simp
  have hrad_ge : 2 ≤ gelfandRadius finThreeFrobOp := by
    have heigC : finThreeFrobOp.complexify (TauCeti.Complexification.ofReal (finThreeBasis 0)) =
        (2 : ℂ) • TauCeti.Complexification.ofReal (finThreeBasis 0) :=
      TauCeti.Complexification.ext (by simp [he0_eig]) (by simp)
    have hneC : TauCeti.Complexification.ofReal (finThreeBasis 0) ≠ 0 := fun h ↦
      finThreeBasis_ne_zero 0 (by simpa using congrArg TauCeti.Complexification.re h)
    simpa using norm_le_gelfandRadius_of_eigenvalue_complexify hneC heigC
  let idOp : Lp ℝ 2 (Measure.count : Measure (Fin 3)) →L[ℝ]
      Lp ℝ 2 (Measure.count : Measure (Fin 3)) := 1
  let S := finThreeFrobOp - (2 : ℝ) • idOp
  have hsub (g : Lp ℝ 2 Measure.count) (j : Fin 3) :
      (S g : Fin 3 → ℝ) j = finThreeFrobOp g j - 2 * g j := by
    have h1 := Measure.ae_count_iff.mp (Lp.coeFn_sub (finThreeFrobOp g) ((2 : ℝ) • g)) j
    have h2 := Measure.ae_count_iff.mp (Lp.coeFn_smul (2 : ℝ) g) j
    change ((finThreeFrobOp g - (2 : ℝ) • g : Lp ℝ 2 Measure.count) j) = _
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
  have h_ann : ∀ f, S (S (finThreeFrobOp f)) = 0 := fun f ↦ Lp.ext <|
    Measure.ae_count_iff.mpr fun i ↦ by
      have hz := Measure.ae_count_iff.mp
        (Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (Measure.count : Measure (Fin 3))) i
      change (S (S (finThreeFrobOp f)) : Fin 3 → ℝ) i =
        ((0 : Lp ℝ 2 Measure.count) : Fin 3 → ℝ) i
      rw [hz]
      simp only [hsub, finThreeFrobOp_apply]
      fin_cases i <;> simp
  have hrad_le : gelfandRadius finThreeFrobOp ≤ 2 := by
    have : Nontrivial (TauCeti.Complexification (Lp ℝ 2 (Measure.count : Measure (Fin 3)))) :=
      ⟨⟨TauCeti.Complexification.ofReal (finThreeBasis 0), 0, fun h ↦
        finThreeBasis_ne_zero 0 (by simpa using congrArg TauCeti.Complexification.re h)⟩⟩
    obtain ⟨ν, hν_spec, hν_nn⟩ :=
      spectrum.exists_nnNorm_eq_spectralRadius finThreeFrobOp.complexify
    rw [spectralRadius_complexify_eq_gelfandRadius] at hν_nn
    have hν_norm : ‖ν‖ = gelfandRadius finThreeFrobOp := by
      have h := congrArg ENNReal.toReal hν_nn
      simpa [ENNReal.toReal_ofReal (gelfandRadius_nonneg finThreeFrobOp)] using h
    have hν0 : ν ≠ 0 := norm_pos_iff.mp (hν_norm.symm ▸ (by linarith))
    obtain ⟨z, hz⟩ :=
      (hasEigenvalue_complexify_of_mem_spectrum_ne_zero hT_comp hν0 hν_spec).exists_hasEigenvector
    have hz_ne : z ≠ 0 := hz.2
    have hz_eig : finThreeFrobOp.complexify z = ν • z := hz.apply_eq_smul
    have h_annC : ((S ∘L S ∘L finThreeFrobOp).complexify z) = 0 :=
      TauCeti.Complexification.ext (by simpa [comp_apply] using h_ann z.re)
        (by simpa [comp_apply] using h_ann z.im)
    have hz_poly : ((ν - 2) ^ 2 * ν) • z = 0 := by
      have hsub_z : S.complexify z = (ν - 2) • z := by
        have hre := congrArg TauCeti.Complexification.re hz_eig
        have him := congrArg TauCeti.Complexification.im hz_eig
        rw [ContinuousLinearMap.complexify_apply_re] at hre
        rw [ContinuousLinearMap.complexify_apply_im] at him
        rw [sub_smul]
        refine TauCeti.Complexification.ext ?_ ?_
        · rw [ContinuousLinearMap.complexify_apply_re]
          change finThreeFrobOp z.re - (2 : ℝ) • z.re =
            (ν • z - (2 : ℂ) • z).re
          rw [hre, TauCeti.Complexification.sub_re]
          simp [TauCeti.Complexification.smul_re]
        · rw [ContinuousLinearMap.complexify_apply_im]
          change finThreeFrobOp z.im - (2 : ℝ) • z.im =
            (ν • z - (2 : ℂ) • z).im
          rw [him, TauCeti.Complexification.sub_im]
          simp [TauCeti.Complexification.smul_im]
      have hcomp_eq : (S ∘L S ∘L finThreeFrobOp).complexify z =
          S.complexify (S.complexify (finThreeFrobOp.complexify z)) := by
        simp [complexify_comp]
      rw [hcomp_eq, hz_eig, map_smul, hsub_z, map_smul, map_smul, hsub_z] at h_annC
      simpa [sq, smul_smul, mul_comm, mul_left_comm] using h_annC
    have hν2 : ν = 2 := by
      rcases mul_eq_zero.mp ((smul_eq_zero.mp hz_poly).resolve_right hz_ne) with h2 | h0
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
      · exact absurd h0 hν0
    rw [← hν_norm, hν2]; norm_num
  exact le_antisymm hrad_le hrad_ge

private lemma finThreeFrobOp_atom_finrank (k_pt : Fin 3)
    (hB_eq : compressOp finThreeFrobOp {k_pt} (measurableSet_singleton k_pt) =
      (2 : ℝ) • mInd {k_pt} (measurableSet_singleton k_pt)) :
    Module.finrank ℂ (Module.End.maxGenEigenspace
      (compressOp finThreeFrobOp {k_pt} (measurableSet_singleton k_pt)).complexify.toLinearMap
      (2 : ℂ)) = 1 := by
  let P := mInd (μ := (Measure.count : Measure (Fin 3))) (p := (2 : ℝ≥0∞))
    {k_pt} (measurableSet_singleton k_pt)
  let idC : TauCeti.Complexification (Lp ℝ 2 (Measure.count : Measure (Fin 3))) →L[ℂ]
      TauCeti.Complexification (Lp ℝ 2 (Measure.count : Measure (Fin 3))) := 1
  let Q : TauCeti.Complexification (Lp ℝ 2 (Measure.count : Measure (Fin 3))) →L[ℂ]
      TauCeti.Complexification (Lp ℝ 2 (Measure.count : Measure (Fin 3))) := idC - P.complexify
  have hP_idem : P.complexify ∘L P.complexify = P.complexify := by
    rw [← complexify_comp]
    exact congrArg ContinuousLinearMap.complexify
      (isIdempotentElem_mInd (measurableSet_singleton k_pt)).eq
  have hQ_idem : Q ∘L Q = Q := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have hQ_apply (w) : Q w = w - P.complexify w := rfl
    have hPPz : P.complexify (P.complexify z) = P.complexify z := DFunLike.congr_fun hP_idem z
    dsimp only [comp_apply]
    rw [hQ_apply, hQ_apply, map_sub, hPPz]
    abel
  let L : Module.End ℂ
      (TauCeti.Complexification (Lp ℝ 2 (Measure.count : Measure (Fin 3)))) :=
    (compressOp finThreeFrobOp {k_pt} (measurableSet_singleton k_pt)).complexify.toLinearMap
  let oneE : Module.End ℂ
      (TauCeti.Complexification (Lp ℝ 2 (Measure.count : Measure (Fin 3)))) := 1
  have hQ_pow (n : ℕ) (hn : 0 < n)
      (w : TauCeti.Complexification (Lp ℝ 2 (Measure.count : Measure (Fin 3)))) :
      ((L - (2 : ℂ) • oneE) ^ n) w = (-2 : ℂ) ^ n • Q w := by
    have hstep1 (v) : (L - (2 : ℂ) • oneE) v = (-2 : ℂ) • Q v := by
      have hL_v : L v = (2 : ℂ) • P.complexify v := by
        dsimp only [L]
        rw [hB_eq, complexify_smul]
        rfl
      rw [LinearMap.sub_apply, hL_v, LinearMap.smul_apply,
        show oneE v = v from rfl, show Q v = v - P.complexify v from rfl]
      module
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simpa using hstep1 w
      | succ n =>
        rw [pow_succ', show ∀ A B : Module.End ℂ _, (A * B) w = A (B w) from fun _ _ ↦ rfl,
          ih (Nat.succ_pos n), hstep1, map_smul,
          show Q (Q w) = Q w from DFunLike.congr_fun hQ_idem w, smul_smul]
        congr 1; ring
  let uC := TauCeti.Complexification.ofReal (finThreeBasis k_pt)
  have huC_ne : uC ≠ 0 := fun h ↦ finThreeBasis_ne_zero k_pt
    (by simpa [uC] using congrArg TauCeti.Complexification.re h)
  have hrange : Module.End.maxGenEigenspace L (2 : ℂ) = Submodule.span ℂ {uC} := by
    apply le_antisymm
    · intro z hz
      rw [Module.End.mem_maxGenEigenspace] at hz; obtain ⟨m, hm⟩ := hz
      by_cases hm0 : m = 0
      · subst hm0; simp only [pow_zero] at hm; change z = 0 at hm; simp [hm]
      · rw [hQ_pow m (Nat.pos_of_ne_zero hm0)] at hm
        have hQz : Q z = 0 := (smul_eq_zero.mp hm).resolve_left (pow_ne_zero m (by norm_num))
        have hPz : P.complexify z = z := (sub_eq_zero.mp (hQz : idC z - P.complexify z = 0)).symm
        have hPg (g : Lp ℝ 2 Measure.count) : P g = g k_pt • finThreeBasis k_pt := Lp.ext <|
          Measure.ae_count_iff.mpr fun i ↦ by
            have hs := Measure.ae_count_iff.mp (Lp.coeFn_smul (g k_pt) (finThreeBasis k_pt)) i
            change (P g : Fin 3 → ℝ) i =
              (g k_pt • finThreeBasis k_pt : Lp ℝ 2 Measure.count) i
            rw [mInd_finThree_apply, hs, Pi.smul_apply, smul_eq_mul, finThreeBasis_apply]
            by_cases hik : i = k_pt <;> simp [hik]
        have hzeq : z = ((z.re k_pt : ℂ) + Complex.I * (z.im k_pt : ℂ)) • uC := by
          have hre := congrArg TauCeti.Complexification.re hPz
          have him := congrArg TauCeti.Complexification.im hPz
          rw [ContinuousLinearMap.complexify_apply_re] at hre
          rw [ContinuousLinearMap.complexify_apply_im] at him
          refine TauCeti.Complexification.ext ?_ ?_
          · simp only [uC, TauCeti.Complexification.smul_re, Complex.add_re, Complex.ofReal_re,
              Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
              sub_zero, zero_mul, add_zero, TauCeti.Complexification.ofReal_re,
              TauCeti.Complexification.ofReal_im, smul_zero]
            conv_lhs => rw [← hre, hPg z.re]
          · simp only [uC, TauCeti.Complexification.smul_im, Complex.add_im, Complex.ofReal_im,
              Complex.mul_im, Complex.I_re, Complex.ofReal_re, Complex.I_im, mul_zero,
              one_mul, add_zero, zero_add, TauCeti.Complexification.ofReal_re,
              TauCeti.Complexification.ofReal_im, smul_zero]
            conv_lhs => rw [← him, hPg z.im]
        rw [hzeq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton uC))
    · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      rw [SetLike.mem_coe, Module.End.mem_maxGenEigenspace]; refine ⟨1, ?_⟩
      have hu_real : P (finThreeBasis k_pt) = finThreeBasis k_pt := Lp.ext <|
        Measure.ae_count_iff.mpr fun i ↦ by
          rw [mInd_finThree_apply, finThreeBasis_apply]
          by_cases hik : i = k_pt <;> simp [hik]
      have hu_C : L uC = (2 : ℂ) • uC := by
        change (compressOp finThreeFrobOp {k_pt} (measurableSet_singleton k_pt)).complexify uC =
          (2 : ℂ) • uC
        rw [hB_eq, complexify_smul, smul_apply]
        refine TauCeti.Complexification.ext ?_ ?_
        · rw [TauCeti.Complexification.smul_re, ContinuousLinearMap.complexify_apply_re]
          simpa [uC] using congrArg ((2 : ℝ) • ·) hu_real
        · simp [uC]
      rw [pow_one, LinearMap.sub_apply, hu_C,
        show ((2 : ℂ) • (1 : Module.End ℂ _)) uC = (2 : ℂ) • uC from rfl, sub_self]
  rw [hrange, finrank_span_singleton huC_ne]

private lemma sum_finTwo_bool (f : (Fin 2 → Bool) → ℕ) :
    (∑ σ : Fin 2 → Bool, f σ) =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![true, true], ![true, false], ![false, true], ![false, false]} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 <;> by_cases h1 : σ 1 <;>
      simp [funext_iff, Fin.forall_fin_two, h0, h1]
  rw [huniv, Finset.sum_insert (by simp [funext_iff]),
    Finset.sum_insert (by simp [funext_iff]),
    Finset.sum_insert (by simp [funext_iff]),
    Finset.sum_singleton]
  ring

/-- Concrete 3×3 block upper-triangular witness on `Lp ℝ 2 (Measure.count : Measure (Fin 3))`
given by `e₀ ↦ 2 e₀`, `e₁ ↦ e₀`, `e₂ ↦ e₁ + 2 e₂`, verifying compactness,
positivity, `gelfandRadius T = 2`, strict `T`-invariance of `{0}` and `{0, 1}` (with `{1}`
non-invariant), algebraic multiplicity `2` at the top eigenvalue `2`, and the Frobenius
decomposition attaining `gelfandRadius` on exactly `2` atoms. -/
theorem witness_frobenius_upperTriangular_finThree :
    ∃ T : Lp ℝ 2 (Measure.count : Measure (Fin 3)) →L[ℝ]
        Lp ℝ 2 (Measure.count : Measure (Fin 3)),
      IsCompactOperator T ∧ IsPositiveLinearMap T ∧ gelfandRadius T = 2 ∧
      IsTInvariantSet T {0} ∧ IsTInvariantSet T {0, 1} ∧ ¬ IsTInvariantSet T {1} ∧
      Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap (2 : ℂ)) = 2 ∧
      (∃ (I : Type) (_ : Countable I) (A : I → Set (Fin 3))
        (hA : ∀ i, MeasurableSet[invariantSigmaAlgebra T] (A i)),
        (∀ i, IsSigmaAtom T (A i) ∧ 0 < gelfandRadius
          (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA i)))) ∧
        {i : I | gelfandRadius (compressOp T (A i) (invariantSigmaAlgebra_le _ (hA i))) =
          gelfandRadius T}.ncard = 2) := by
  have : FiniteDimensional ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 3))) :=
    finiteDimensional_lp_count_finThree
  let T := finThreeFrobOp
  have hT_comp : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_dom T
  have hT_pos : IsPositiveLinearMap T := fun f hf ↦ by
    rw [← Lp.coeFn_nonneg, Filter.EventuallyLE, Measure.ae_count_iff] at hf ⊢
    intro i; change 0 ≤ finThreeFrobOp f i; rw [finThreeFrobOp_apply]
    have h0 : 0 ≤ f 0 := hf 0; have h1 : 0 ≤ f 1 := hf 1; have h2 : 0 ≤ f 2 := hf 2
    split_ifs <;> linarith
  have hrad : gelfandRadius T = 2 := finThreeFrobOp_gelfandRadius
  have hinv0 : IsTInvariantSet T {0} := ⟨measurableSet_singleton 0,
    ContinuousLinearMap.ext fun f ↦ Lp.ext (Measure.ae_count_iff.mpr fun i ↦ by
      have hz := Measure.ae_count_iff.mp
        (Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (Measure.count : Measure (Fin 3))) i
      change (mInd ({0} : Set (Fin 3))ᶜ _ (T (mInd {0} _ f)) : Fin 3 → ℝ) i =
        ((0 : Lp ℝ 2 Measure.count) : Fin 3 → ℝ) i
      rw [hz]
      simp only [mInd_finThree_apply, show T = finThreeFrobOp from rfl, finThreeFrobOp_apply]
      fin_cases i <;> simp)⟩
  have hinv01 : IsTInvariantSet T {0, 1} := ⟨by measurability,
    ContinuousLinearMap.ext fun f ↦ Lp.ext (Measure.ae_count_iff.mpr fun i ↦ by
      have hz := Measure.ae_count_iff.mp
        (Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (Measure.count : Measure (Fin 3))) i
      change (mInd ({0, 1} : Set (Fin 3))ᶜ _ (T (mInd {0, 1} _ f)) : Fin 3 → ℝ) i =
        ((0 : Lp ℝ 2 Measure.count) : Fin 3 → ℝ) i
      rw [hz]
      simp only [mInd_finThree_apply, show T = finThreeFrobOp from rfl, finThreeFrobOp_apply]
      fin_cases i <;> simp)⟩
  have hninv1 : ¬ IsTInvariantSet T {1} := fun ⟨_, h⟩ ↦ by
    have hv := congrArg (fun g : Lp ℝ 2 Measure.count ↦ g 0)
      (DFunLike.congr_fun h (finThreeBasis 1))
    have hz := Measure.ae_count_iff.mp
      (Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (Measure.count : Measure (Fin 3))) 0
    change
      (mInd ({1} : Set (Fin 3))ᶜ _ (T (mInd {1} _ (finThreeBasis 1))) : Fin 3 → ℝ) 0 =
        ((0 : Lp ℝ 2 Measure.count) : Fin 3 → ℝ) 0 at hv
    simp only [hz, mInd_finThree_apply, show T = finThreeFrobOp from rfl, finThreeFrobOp_apply,
      finThreeBasis_apply] at hv
    simp at hv
  have h_top_dim :
      Module.finrank ℂ (Module.End.maxGenEigenspace T.complexify.toLinearMap (2 : ℂ)) = 2 := by
    let A₂ : Fin 2 → Set (Fin 3) := ![{0}, {0, 1}]
    have hA₂_inv : ∀ j, IsTInvariantSet T (A₂ j) := Fin.forall_fin_two.mpr ⟨hinv0, hinv01⟩
    rw [finrank_maxGenEigenspace_complexify_eq_sum_booleanAtoms hT_comp A₂ hA₂_inv
      (by norm_num : (2 : ℂ) ≠ 0)]
    have hc0 : compressOp T {0} (measurableSet_singleton 0) =
        (2 : ℝ) • mInd {0} (measurableSet_singleton 0) :=
      ContinuousLinearMap.ext fun f ↦ Lp.ext (Measure.ae_count_iff.mpr fun i ↦ by
        have hs := Measure.ae_count_iff.mp
          (Lp.coeFn_smul (2 : ℝ) (mInd (μ := (Measure.count : Measure (Fin 3)))
            (p := (2 : ℝ≥0∞)) {0} (measurableSet_singleton 0) f)) i
        change (mInd {0} _ (T (mInd {0} _ f)) : Fin 3 → ℝ) i =
          (((2 : ℝ) • mInd {0} (measurableSet_singleton 0)) f : Fin 3 → ℝ) i
        rw [smul_apply, hs, Pi.smul_apply, smul_eq_mul]
        simp only [mInd_finThree_apply, show T = finThreeFrobOp from rfl, finThreeFrobOp_apply]
        fin_cases i <;> simp)
    have hc2 : compressOp T {2} (measurableSet_singleton 2) =
        (2 : ℝ) • mInd {2} (measurableSet_singleton 2) :=
      ContinuousLinearMap.ext fun f ↦ Lp.ext (Measure.ae_count_iff.mpr fun i ↦ by
        have hs := Measure.ae_count_iff.mp
          (Lp.coeFn_smul (2 : ℝ) (mInd (μ := (Measure.count : Measure (Fin 3)))
            (p := (2 : ℝ≥0∞)) {2} (measurableSet_singleton 2) f)) i
        change (mInd {2} _ (T (mInd {2} _ f)) : Fin 3 → ℝ) i =
          (((2 : ℝ) • mInd {2} (measurableSet_singleton 2)) f : Fin 3 → ℝ) i
        rw [smul_apply, hs, Pi.smul_apply, smul_eq_mul]
        simp only [mInd_finThree_apply, show T = finThreeFrobOp from rfl, finThreeFrobOp_apply]
        fin_cases i <;> simp)
    have hc1 : compressOp T {1} (measurableSet_singleton 1) = 0 :=
      ContinuousLinearMap.ext fun f ↦ Lp.ext (Measure.ae_count_iff.mpr fun i ↦ by
        have hz := Measure.ae_count_iff.mp
          (Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (Measure.count : Measure (Fin 3))) i
        change (mInd {1} _ (T (mInd {1} _ f)) : Fin 3 → ℝ) i =
          ((0 : Lp ℝ 2 Measure.count) : Fin 3 → ℝ) i
        rw [hz]
        simp only [mInd_finThree_apply, show T = finThreeFrobOp from rfl, finThreeFrobOp_apply]
        fin_cases i <;> simp)
    have ha0 : booleanAtom A₂ ![true, true] = {0} := by
      rw [booleanAtom_def]; ext i; fin_cases i <;> simp [A₂]
    have hae : booleanAtom A₂ ![true, false] = ∅ := by
      rw [booleanAtom_def]; ext i; fin_cases i <;> simp [A₂]
    have ha1 : booleanAtom A₂ ![false, true] = {1} := by
      rw [booleanAtom_def]; ext i; fin_cases i <;> simp [A₂]
    have ha2 : booleanAtom A₂ ![false, false] = {2} := by
      rw [booleanAtom_def]; ext i; fin_cases i <;> simp [A₂]
    rw [sum_finTwo_bool (fun σ ↦ Module.finrank ℂ (Module.End.maxGenEigenspace
      (compressOp T (booleanAtom A₂ σ)
        (measurableSet_booleanAtom (fun j ↦ (hA₂_inv j).1) σ)).complexify.toLinearMap
      (2 : ℂ)))]
    rw [finrank_compressOp_eq_of_eq T _ (measurableSet_singleton 0) ha0 (2 : ℂ),
      finrank_compressOp_eq_of_eq T _ MeasurableSet.empty hae (2 : ℂ),
      finrank_compressOp_eq_of_eq T _ (measurableSet_singleton 1) ha1 (2 : ℂ),
      finrank_compressOp_eq_of_eq T _ (measurableSet_singleton 2) ha2 (2 : ℂ),
      finThreeFrobOp_atom_finrank 0 hc0, finThreeFrobOp_atom_finrank 2 hc2,
      finrank_maxGenEigenspace_zero_of_eq_zero (by simp [compressOp_def])
        (by norm_num : (2 : ℂ) ≠ 0),
      finrank_maxGenEigenspace_zero_of_eq_zero hc1 (by norm_num : (2 : ℂ) ≠ 0)]
  obtain ⟨I, _, A, hA, _, h_atoms, _, _, h_top⟩ :=
    exists_frobeniusDecomposition (by simp) hT_comp hT_pos
  have hr_pos : 0 < gelfandRadius T := by rw [hrad]; norm_num
  obtain ⟨_, hncard⟩ := h_top hr_pos
  refine ⟨T, hT_comp, hT_pos, hrad, hinv0, hinv01, hninv1, h_top_dim,
    I, inferInstance, A, hA, fun i ↦ ⟨(h_atoms i).1, (h_atoms i).2.2⟩,
    hncard.symm.trans (hrad.symm ▸ h_top_dim)⟩

end MeasureTheory.Lp
