module

public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaLyapunov

import PaperLib.Analysis.OperatorAlgebraClassification.TomitaAmplification
import Mathlib.Analysis.Fourier.Inversion

/-!
# Tomita's Conjugation Theorem ($J M J = M'$)

Using the $2 \times 2$ Rieffel–van Daele amplification (`TomitaAmplification`), the bounded modular
unitary group `modUnitary`, the scaling law `modUnitary_scaling`, the weak modular integral
membership `weakModIntegral_conjJ_star_mem`, and Fourier inversion
(`Continuous.fourierInv_fourier_eq`), this module proves **Tomita's conjugation theorem** for any
concrete von Neumann algebra `M : VonNeumannAlgebra H` admitting a cyclic and separating vector
`Ω : H`.

## Main declarations

* `VonNeumannAlgebra.conjJ_commutant_mem`: for every $x' \in M'$, $J x' J \in M$.
* `VonNeumannAlgebra.conjJ_mem_commutant_iff`: for every $T \in B(H)$,
  $T \in M \iff J T J \in M'$.
* `VonNeumannAlgebra.exists_tomita_conjugation`: existence of an antiunitary involution $J$
  mapping $M$ onto $M'$.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace InnerProduct Topology FourierTransform
open Filter Metric MeasureTheory

namespace VonNeumannAlgebra

section TomitaConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma modUnitary_congr {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {R₁ R₂ : K →L[ℂ] K} (h : R₁ = R₂)
    (h0 : 0 ≤ R₁) (h2 : R₁ ≤ 2) (hinj : Function.Injective R₁)
    (h2inj : Function.Injective ((2 : K →L[ℂ] K) - R₁))
    (h0' : 0 ≤ R₂) (h2' : R₂ ≤ 2) (hinj' : Function.Injective R₂)
    (h2inj' : Function.Injective ((2 : K →L[ℂ] K) - R₂)) (t : ℝ) :
    modUnitary R₁ h0 h2 hinj h2inj t = modUnitary R₂ h0' h2' hinj' h2inj' t := by
  subst h; rfl

private def ampDiagOp (R : H →L[ℂ] H) (μ : ℝ) : Fin 2 × Fin 2 → H →L[ℂ] H :=
  fun p ↦
    if p = (0, 0) then R
    else if p = (0, 1) then cfc (scaleFn (μ ^ 2)) R
    else if p = (1, 0) then cfc (scaleFn (μ ^ 2)⁻¹) R
    else R

private def ampConjJ {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω) :
    AmpH H →L⋆[ℂ] AmpH H where
  toFun w := WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ conjJ M Ω hcyc hsep (w (p.2, p.1)))
  map_add' w₁ w₂ := by ext ⟨i, j⟩; simp [map_add]
  map_smul' c w := by ext ⟨i, j⟩; simp [map_smulₛₗ]
  cont :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin 2 ↦ H)).comp
      (continuous_pi fun p ↦
        (conjJ M Ω hcyc hsep).continuous.comp
          (PiLp.continuous_apply 2 (fun _ : Fin 2 × Fin 2 ↦ H) (p.2, p.1)))

private lemma ampConjJ_apply {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω)
    (w : AmpH H) (p : Fin 2 × Fin 2) :
    ampConjJ hcyc hsep w p = conjJ M Ω hcyc hsep (w (p.2, p.1)) := rfl

private lemma amp_modular_eq {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω)
    {μ : ℝ} (hμ : 0 < μ) :
    opR (ampVNA M) (ampVec Ω μ) = diagMatOp (ampDiagOp (opR M Ω) μ) ∧
      conjJ (ampVNA M) (ampVec Ω μ) (isCyclicVector_ampVec hcyc hμ)
        (isSeparatingVector_ampVec hsep hμ) = ampConjJ hcyc hsep := by
  let R := opR M Ω
  let absT := modT M Ω
  let J := conjJ M Ω hcyc hsep
  have hR0 : 0 ≤ R := opR_nonneg M Ω
  have hR2 : R ≤ 2 := opR_le_two M Ω
  have hRinj : Function.Injective R := opR_injective hcyc
  have h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R) := two_sub_opR_injective hcyc hsep
  have hJ_inv (w : H) : J (J w) = w := conjJ_involutive hcyc hsep w
  have hJ_rsmul (r : ℝ) (w : H) : J (r • w) = r • J w := by
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  have hT_rsmul (T : H →L[ℂ] H) (r : ℝ) (w : H) : T (r • w) = r • T w := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hμi2 : 0 < (μ ^ 2)⁻¹ := by positivity
  let R1 := cfc (scaleFn (μ ^ 2)) R
  let R2 := cfc (scaleFn (μ ^ 2)⁻¹) R
  let H1 := ((2 : H →L[ℂ] H) - R) + ((μ ^ 2 : ℝ) : ℂ) • R
  let H2 := ((2 : H →L[ℂ] H) - R) + (((μ ^ 2)⁻¹ : ℝ) : ℂ) • R
  obtain ⟨hR1_0, hR1_2, _, _, hH1_inj, hH1R1, hH1_2R1, hH1_sq1⟩ :=
    scaleOp_props hR0 hR2 hRinj h2Rinj hμ2
  obtain ⟨hR2_0, hR2_2, _, _, hH2_inj, hH2R2, hH2_2R2, hH2_sq2⟩ :=
    scaleOp_props hR0 hR2 hRinj h2Rinj hμi2
  let absT1 := CFC.sqrt (R1 * ((2 : H →L[ℂ] H) - R1))
  let absT2 := CFC.sqrt (R2 * ((2 : H →L[ℂ] H) - R2))
  have hH1_sq1' : H1 * absT1 = ((2 * μ : ℝ) : ℂ) • absT := by
    have habs : absT = CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) := rfl
    rw [habs]; simpa [H1, R1, absT1, Real.sqrt_sq hμ.le] using hH1_sq1
  have hH2_sq2' : H2 * absT2 = ((2 * μ⁻¹ : ℝ) : ℂ) • absT := by
    have hsq : Real.sqrt (μ ^ 2)⁻¹ = μ⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hμ.le]
    have habs : absT = CFC.sqrt (R * ((2 : H →L[ℂ] H) - R)) := rfl
    rw [habs]; simpa [H2, R2, absT2, hsq] using hH2_sq2
  have hJR (w : H) : J (R (J w)) = ((2 : H →L[ℂ] H) - R) w := by
    have h1 := conjJ_opR_apply hcyc hsep (J w)
    rw [conjJ_involutive] at h1
    exact h1
  have hJ2R (w : H) : J (((2 : H →L[ℂ] H) - R) (J w)) = R w := by
    have h1 := congrArg J (conjJ_opR_apply hcyc hsep w)
    rw [conjJ_involutive] at h1
    exact h1.symm
  have hJH2J (w : H) : J (H2 (J w)) = (((μ ^ 2)⁻¹ : ℝ) : ℂ) • H1 w := by
    simp only [H2, H1, add_apply, smul_apply, map_add, map_smulₛₗ, Complex.conj_ofReal, hJ2R, hJR]
    have hμne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    simp only [smul_add, smul_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hμne), one_smul]
    abel
  have hJabsT2J (w : H) : J (absT2 (J w)) = absT1 w := by
    apply hH1_inj
    have hμ2ne : (((μ ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμi2.ne'
    apply smul_right_injective H hμ2ne
    change (((μ ^ 2)⁻¹ : ℝ) : ℂ) • H1 (J (absT2 (J w))) =
      (((μ ^ 2)⁻¹ : ℝ) : ℂ) • H1 (absT1 w)
    rw [← hJH2J, hJ_inv, ← mul_apply_eq_comp, hH2_sq2', smul_apply, map_smulₛₗ,
      Complex.conj_ofReal]
    have hJabs : J (absT (J w)) = absT w := by
      have h1 := conjJ_modT_apply hcyc hsep (J w)
      have h2 := modT_conjJ_apply hcyc hsep (J w)
      rw [conjJ_involutive] at h2
      exact h1.trans h2.symm
    rw [hJabs, ← mul_apply_eq_comp, hH1_sq1', smul_apply, smul_smul]
    congr 1; push_cast
    have hμne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    field_simp [hμne]
  have hJabsT1J (w : H) : J (absT1 (J w)) = absT2 w := by
    have h := congrArg J (hJabsT2J (J w))
    rw [hJ_inv, hJ_inv] at h
    exact h.symm
  let D := ampDiagOp R μ
  let R0 : AmpH H →L[ℂ] AmpH H := diagMatOp D
  let absD : Fin 2 × Fin 2 → H →L[ℂ] H := fun p ↦
    if p = (0, 0) then absT else if p = (0, 1) then absT1 else if p = (1, 0) then absT2 else absT
  let absT0 : AmpH H →L[ℂ] AmpH H := diagMatOp absD
  let J0 : AmpH H →L⋆[ℂ] AmpH H := ampConjJ hcyc hsep
  let J0R : AmpH H →L[ℝ] AmpH H :=
    { toFun := fun w ↦ J0 w
      map_add' := fun w₁ w₂ ↦ map_add J0 w₁ w₂
      map_smul' := fun r w ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal,
          Complex.coe_smul]
      cont := J0.continuous }
  let T0 : Realify (AmpH H) →L[ℝ] Realify (AmpH H) :=
    (realifyEquiv.toLinearIsometry.toContinuousLinearMap).comp <|
      ((absT0.restrictScalars ℝ).comp J0R).comp
        realifyEquiv.symm.toLinearIsometry.toContinuousLinearMap
  have hT0_apply (w : AmpH H) : T0 (toRealify w) = toRealify (absT0 (J0 w)) := rfl
  have hT0_anti : T0 ∘L mulIReal = -(mulIReal ∘L T0) := by
    ext w
    change realifyEquiv (absT0 (J0 (Complex.I • ofRealify w))) =
      -realifyEquiv (Complex.I • absT0 (J0 (ofRealify w)))
    rw [map_smulₛₗ, Complex.conj_I, map_smul, neg_smul, map_neg]
  let P0 : Realify (AmpH H) →L[ℝ] Realify (AmpH H) := (2⁻¹ : ℝ) • (toRealCLM R0 + T0)
  let Q0 : Realify (AmpH H) →L[ℝ] Realify (AmpH H) := (2⁻¹ : ℝ) • (toRealCLM R0 - T0)
  have hP0_mulI (w : Realify (AmpH H)) : P0 (mulIReal w) = mulIReal (Q0 w) := by
    have hRcomm := DFunLike.congr_fun (toRealCLM_comm_mulIReal R0) w
    have hTanti := DFunLike.congr_fun hT0_anti w
    simp only [P0, Q0, smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      neg_apply] at hRcomm hTanti ⊢
    rw [hRcomm, hTanti, map_smul, map_sub, sub_eq_add_neg]
  let M2 := ampVNA M
  let Ω2 := ampVec Ω μ
  have hcyc2 : M2.IsCyclicVector Ω2 := isCyclicVector_ampVec hcyc hμ
  have hsep2 : M2.IsSeparatingVector Ω2 := isSeparatingVector_ampVec hsep hμ
  have hT0_saM (S : AmpH H →L[ℂ] AmpH H) (hSM : S ∈ M2) (hSsa : IsSelfAdjoint S) :
      T0 (toRealify (S Ω2)) = toRealify (((2 : AmpH H →L[ℂ] AmpH H) - R0) (S Ω2)) := by
    obtain ⟨a, ha, rfl⟩ := mem_ampVNA_iff.mp hSM
    have ha_star : ∀ i j, star (a j i) = a i j := fun i j ↦ by
      have hs := leftMatOp_ext ((leftMatOp_star a).symm.trans hSsa.star_eq)
      exact congrFun (congrFun hs i) j
    have hT_mem (i j : Fin 2) : absT (J (a i j Ω)) = ((2 : H →L[ℂ] H) - R) (a j i Ω) := by
      rw [modT_conjJ_apply hcyc hsep, opT_apply_mem (ha i j), ofRealify_toRealify, ha_star j i]
    rw [hT0_apply]
    apply congrArg toRealify
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · change (absT0 (J0 (leftMatOp a Ω2))) (0, 0) =
        (((2 : AmpH H →L[ℂ] AmpH H) - R0) (leftMatOp a Ω2)) (0, 0)
      simpa [absT0, absD, R0, D, ampDiagOp, J0, ampConjJ_apply, J, Ω2, leftMatOp_apply,
        Fin.sum_univ_two] using hT_mem 0 0
    · change (absT0 (J0 (leftMatOp a Ω2))) (0, 1) =
        (((2 : AmpH H →L[ℂ] AmpH H) - R0) (leftMatOp a Ω2)) (0, 1)
      have hLHS : (absT0 (J0 (leftMatOp a Ω2))) (0, 1) = absT1 (J (a 1 0 Ω)) := by
        simp [absT0, absD, J0, ampConjJ_apply, J, Ω2, leftMatOp_apply, Fin.sum_univ_two]
      have hRHS : (((2 : AmpH H →L[ℂ] AmpH H) - R0) (leftMatOp a Ω2)) (0, 1) =
          ((2 : H →L[ℂ] H) - R1) ((μ : ℂ) • a 0 1 Ω) := by
        simp [R0, D, ampDiagOp, R1, Ω2, leftMatOp_apply, Fin.sum_univ_two, sub_apply,
          show (2 : AmpH H →L[ℂ] AmpH H) = 1 + 1 from one_add_one_eq_two.symm,
          show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
      rw [hLHS, hRHS]
      apply hH1_inj
      rw [← mul_apply_eq_comp, hH1_sq1', smul_apply, hT_mem 1 0]
      dsimp only [R1]
      conv_rhs => rw [← mul_apply_eq_comp, hH1_2R1]
      rw [smul_apply, map_smul, smul_smul]
      congr 1; push_cast; ring
    · change (absT0 (J0 (leftMatOp a Ω2))) (1, 0) =
        (((2 : AmpH H →L[ℂ] AmpH H) - R0) (leftMatOp a Ω2)) (1, 0)
      have hLHS : (absT0 (J0 (leftMatOp a Ω2))) (1, 0) =
          (μ : ℂ) • absT2 (J (a 0 1 Ω)) := by
        simp [absT0, absD, J0, ampConjJ_apply, J, Ω2, leftMatOp_apply, Fin.sum_univ_two,
          hJ_rsmul, hT_rsmul]
      have hRHS : (((2 : AmpH H →L[ℂ] AmpH H) - R0) (leftMatOp a Ω2)) (1, 0) =
          ((2 : H →L[ℂ] H) - R2) (a 1 0 Ω) := by
        simp [R0, D, ampDiagOp, R2, Ω2, leftMatOp_apply, Fin.sum_univ_two, sub_apply,
          show (2 : AmpH H →L[ℂ] AmpH H) = 1 + 1 from one_add_one_eq_two.symm,
          show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
      rw [hLHS, hRHS]
      apply hH2_inj
      rw [map_smul, ← mul_apply_eq_comp, hH2_sq2', smul_apply, hT_mem 0 1]
      dsimp only [R2]
      conv_rhs => rw [← mul_apply_eq_comp, hH2_2R2]
      rw [smul_apply, smul_smul]
      congr 1; push_cast
      have hμne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
      field_simp [hμne]
    · change (absT0 (J0 (leftMatOp a Ω2))) (1, 1) =
        (((2 : AmpH H →L[ℂ] AmpH H) - R0) (leftMatOp a Ω2)) (1, 1)
      have hLHS : (absT0 (J0 (leftMatOp a Ω2))) (1, 1) = (μ : ℂ) • absT (J (a 1 1 Ω)) := by
        simp [absT0, absD, J0, ampConjJ_apply, J, Ω2, leftMatOp_apply, Fin.sum_univ_two,
          hJ_rsmul, hT_rsmul]
      have hRHS : (((2 : AmpH H →L[ℂ] AmpH H) - R0) (leftMatOp a Ω2)) (1, 1) =
          (μ : ℂ) • ((2 : H →L[ℂ] H) - R) (a 1 1 Ω) := by
        simp [R0, D, ampDiagOp, Ω2, leftMatOp_apply, Fin.sum_univ_two, sub_apply,
          show (2 : AmpH H →L[ℂ] AmpH H) = 1 + 1 from one_add_one_eq_two.symm,
          show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm, smul_add, smul_sub]
      rw [hLHS, hRHS, hT_mem 1 1]
  have hT0_saM' (S : AmpH H →L[ℂ] AmpH H) (hSM' : S ∈ M2.commutant) (hSsa : IsSelfAdjoint S) :
      T0 (toRealify (S Ω2)) = toRealify (R0 (S Ω2)) := by
    obtain ⟨b, hb, rfl⟩ := mem_ampVNA_commutant_iff.mp hSM'
    have hb_star : ∀ i j, star (b j i) = b i j := fun i j ↦ by
      ext x
      have hs := (rightMatOp_star b).symm.trans hSsa.star_eq
      have h1 := congrArg
        (fun T : AmpH H →L[ℂ] AmpH H ↦ (T (PiLp.single 2 (0, i) x)) (0, j)) hs
      simp only [rightMatOp_apply, PiLp.single_apply, Prod.mk.injEq, true_and] at h1
      fin_cases i <;> simpa using h1
    have hT_mem' (i j : Fin 2) : absT (J (b i j Ω)) = R (b j i Ω) := by
      rw [modT_conjJ_apply hcyc hsep, opT_apply_mem_commutant hcyc (hb i j),
        ofRealify_toRealify, hb_star j i]
    rw [hT0_apply]
    apply congrArg toRealify
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · change (absT0 (J0 (rightMatOp b Ω2))) (0, 0) = (R0 (rightMatOp b Ω2)) (0, 0)
      simpa [absT0, absD, R0, D, ampDiagOp, J0, ampConjJ_apply, J, Ω2, rightMatOp_apply,
        Fin.sum_univ_two] using hT_mem' 0 0
    · change (absT0 (J0 (rightMatOp b Ω2))) (0, 1) = (R0 (rightMatOp b Ω2)) (0, 1)
      have hLHS : (absT0 (J0 (rightMatOp b Ω2))) (0, 1) =
          (μ : ℂ) • absT1 (J (b 1 0 Ω)) := by
        simp [absT0, absD, J0, ampConjJ_apply, J, Ω2, rightMatOp_apply, Fin.sum_univ_two,
          hJ_rsmul, hT_rsmul]
      have hRHS : (R0 (rightMatOp b Ω2)) (0, 1) = R1 (b 0 1 Ω) := by
        simp [R0, D, ampDiagOp, R1, Ω2, rightMatOp_apply, Fin.sum_univ_two]
      rw [hLHS, hRHS]
      apply hH1_inj
      rw [map_smul, ← mul_apply_eq_comp, hH1_sq1', smul_apply, hT_mem' 1 0]
      dsimp only [R1]
      conv_rhs => rw [← mul_apply_eq_comp, hH1R1]
      rw [smul_apply, smul_smul]
      congr 1; push_cast; ring
    · change (absT0 (J0 (rightMatOp b Ω2))) (1, 0) = (R0 (rightMatOp b Ω2)) (1, 0)
      have hLHS : (absT0 (J0 (rightMatOp b Ω2))) (1, 0) = absT2 (J (b 0 1 Ω)) := by
        simp [absT0, absD, J0, ampConjJ_apply, J, Ω2, rightMatOp_apply, Fin.sum_univ_two]
      have hRHS : (R0 (rightMatOp b Ω2)) (1, 0) = (μ : ℂ) • R2 (b 1 0 Ω) := by
        simp [R0, D, ampDiagOp, R2, Ω2, rightMatOp_apply, Fin.sum_univ_two]
      rw [hLHS, hRHS]
      apply hH2_inj
      rw [← mul_apply_eq_comp, hH2_sq2', smul_apply, hT_mem' 0 1]
      dsimp only [R2]
      conv_rhs => rw [map_smul, ← mul_apply_eq_comp, hH2R2]
      rw [smul_apply, smul_smul]
      congr 1; push_cast
      have hμne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
      field_simp [hμne]
    · change (absT0 (J0 (rightMatOp b Ω2))) (1, 1) = (R0 (rightMatOp b Ω2)) (1, 1)
      have hLHS : (absT0 (J0 (rightMatOp b Ω2))) (1, 1) =
          (μ : ℂ) • absT (J (b 1 1 Ω)) := by
        simp [absT0, absD, J0, ampConjJ_apply, J, Ω2, rightMatOp_apply, Fin.sum_univ_two,
          hJ_rsmul, hT_rsmul]
      have hRHS : (R0 (rightMatOp b Ω2)) (1, 1) = (μ : ℂ) • R (b 1 1 Ω) := by
        simp [R0, D, ampDiagOp, Ω2, rightMatOp_apply, Fin.sum_univ_two]
      rw [hLHS, hRHS, hT_mem' 1 1]
  have hP0_eq : P0 = projP M2 Ω2 := by
    have hfix : ∀ w ∈ saSubspace M2 Ω2, P0 w = w := by
      have hcl : IsClosed {w : Realify (AmpH H) | P0 w = w} :=
        isClosed_eq P0.continuous continuous_id
      have hsub : (Submodule.span ℝ {w : Realify (AmpH H) |
          ∃ S ∈ M2, IsSelfAdjoint S ∧ w = toRealify (S Ω2)} : Set (Realify (AmpH H))) ⊆
          {w | P0 w = w} := by
        intro w hw
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ (h1 : P0 _ = _) (h2 : P0 _ = _) ↦ by simp [h1, h2])
          (fun _ _ _ (h1 : P0 _ = _) ↦ by simp [h1]) hw
        rintro _ ⟨S, hSM, hSsa, rfl⟩
        change (2⁻¹ : ℝ) • (toRealify (R0 (S Ω2)) + T0 (toRealify (S Ω2))) = toRealify (S Ω2)
        rw [hT0_saM S hSM hSsa]
        have h2 : toRealify (R0 (S Ω2)) +
            toRealify (((2 : AmpH H →L[ℂ] AmpH H) - R0) (S Ω2)) =
            (2 : ℝ) • toRealify (S Ω2) := by
          change realifyEquiv (R0 (S Ω2)) +
            realifyEquiv (((2 : AmpH H →L[ℂ] AmpH H) - R0) (S Ω2)) =
            (2 : ℝ) • realifyEquiv (S Ω2)
          rw [← map_add, sub_apply, add_sub_cancel,
            show (2 : AmpH H →L[ℂ] AmpH H) = 1 + 1 from one_add_one_eq_two.symm]
          simp [two_smul]
        rw [h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      exact fun w hw ↦ closure_minimal hsub hcl hw
    have hzero : ∀ w ∈ iSaSubspace M2.commutant Ω2, P0 w = 0 := by
      rintro _ ⟨w, hw, rfl⟩
      change P0 (mulIReal w) = 0
      rw [hP0_mulI]
      suffices hQw : Q0 w = 0 by rw [hQw, map_zero]
      have hcl : IsClosed {w : Realify (AmpH H) | Q0 w = 0} :=
        isClosed_eq Q0.continuous continuous_const
      have hsub : (Submodule.span ℝ {w : Realify (AmpH H) |
          ∃ S ∈ M2.commutant, IsSelfAdjoint S ∧ w = toRealify (S Ω2)} :
          Set (Realify (AmpH H))) ⊆
          {w | Q0 w = 0} := by
        intro x hx
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ (h1 : Q0 _ = 0) (h2 : Q0 _ = 0) ↦ by simp [h1, h2])
          (fun _ _ _ (h1 : Q0 _ = 0) ↦ by simp [h1]) hx
        rintro _ ⟨S, hSM', hSsa, rfl⟩
        change (2⁻¹ : ℝ) • (toRealify (R0 (S Ω2)) - T0 (toRealify (S Ω2))) = 0
        rw [hT0_saM' S hSM' hSsa, sub_self, smul_zero]
      exact closure_minimal hsub hcl hw
    ext w
    have hdecomp : w = projP M2 Ω2 w + (w - projP M2 Ω2 w) := by abel
    have hmem1 : projP M2 Ω2 w ∈ saSubspace M2 Ω2 := Submodule.starProjection_apply_mem _ w
    have hmem2 : w - projP M2 Ω2 w ∈ iSaSubspace M2.commutant Ω2 := by
      rw [← orthogonal_saSubspace_eq hcyc2]
      exact Submodule.sub_starProjection_mem_orthogonal w
    conv_lhs => rw [hdecomp]
    rw [map_add, hfix _ hmem1, hzero _ hmem2, add_zero]
  have hQ0_eq : Q0 = projQ M2 Ω2 := by
    ext w
    have h1 := congrArg mulIReal (hP0_mulI w)
    have h2 := DFunLike.congr_fun (projP_comp_mulIReal M2 Ω2) w
    simp only [ContinuousLinearMap.comp_apply] at h2
    have h3 := congrArg mulIReal h2
    have hm2 (x : Realify (AmpH H)) : mulIReal (mulIReal x) = -x := by
      change toRealify (Complex.I • (Complex.I • ofRealify x)) = -x
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]; rfl
    rw [hm2] at h1 h3
    rw [hP0_eq] at h1
    exact neg_injective (h1.symm.trans h3)
  have hR2_eq : opR M2 Ω2 = R0 := by
    have h := toRealCLM_opR M2 Ω2
    rw [← hP0_eq, ← hQ0_eq] at h
    have hsum : P0 + Q0 = toRealCLM R0 := by
      ext w
      simp only [P0, Q0, add_apply, smul_apply, sub_apply]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [hsum] at h
    refine ContinuousLinearMap.ext fun w ↦ ?_
    exact congrArg ofRealify (DFunLike.congr_fun h (toRealify w))
  have hT2_eq : opT M2 Ω2 = T0 := by
    have hdiff : P0 - Q0 = T0 := by
      ext w
      simp only [P0, Q0, sub_apply, smul_apply, add_apply]
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [← hdiff, hP0_eq, hQ0_eq]; rfl
  have hmodT2_eq : modT M2 Ω2 = absT0 := by
    have hsq : absT0 * absT0 = R0 * ((2 : AmpH H →L[ℂ] AmpH H) - R0) := by
      have h2R0 : (2 : AmpH H →L[ℂ] AmpH H) - R0 =
          diagMatOp (fun p ↦ (2 : H →L[ℂ] H) - D p) := by
        ext w p
        simp [R0, sub_apply,
          show (2 : AmpH H →L[ℂ] AmpH H) = 1 + 1 from one_add_one_eq_two.symm,
          show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
      rw [h2R0, diagMatOp_mul, diagMatOp_mul]
      congr 1; funext ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact modT_sq M Ω
      · exact sqrt_mul_two_sub_sq hR1_0 hR1_2
      · exact sqrt_mul_two_sub_sq hR2_0 hR2_2
      · exact modT_sq M Ω
    have habs_nn : 0 ≤ absT0 := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
      intro w
      have hpos (p : Fin 2 × Fin 2) : (absD p).IsPositive := by
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;>
          exact ContinuousLinearMap.nonneg_iff_isPositive.mp
            (by first | exact modT_nonneg M Ω | exact CFC.sqrt_nonneg _)
      rw [PiLp.inner_apply]
      simp only [absT0, diagMatOp_apply]
      constructor
      · rw [map_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ ↦
          ((ContinuousLinearMap.isPositive_iff_complex _).mp (hpos p) (w p)).1
      · rw [map_sum]
        exact Finset.sum_nonneg fun p _ ↦
          ((ContinuousLinearMap.isPositive_iff_complex _).mp (hpos p) (w p)).2
    exact (CFC.sqrt_unique (by rw [← hR2_eq]; exact modT_sq M2 Ω2)
      (modT_nonneg M2 Ω2)).symm.trans (CFC.sqrt_unique hsq habs_nn)
  have hJ2_eq : conjJ M2 Ω2 hcyc2 hsep2 = J0 := by
    have hcomm : ∀ w : AmpH H, absT0 (J0 w) = J0 (absT0 w) := fun w ↦ by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · change absT0 (J0 w) (0, 0) = J0 (absT0 w) (0, 0)
        simpa [absT0, absD, J0, ampConjJ_apply] using
          (modT_conjJ_apply hcyc hsep (w (0, 0))).trans
            (conjJ_modT_apply hcyc hsep (w (0, 0))).symm
      · change absT0 (J0 w) (0, 1) = J0 (absT0 w) (0, 1)
        simpa [absT0, absD, J0, ampConjJ_apply, hJ_inv] using (hJabsT2J (J (w (1, 0)))).symm
      · change absT0 (J0 w) (1, 0) = J0 (absT0 w) (1, 0)
        simpa [absT0, absD, J0, ampConjJ_apply, hJ_inv] using (hJabsT1J (J (w (0, 1)))).symm
      · change absT0 (J0 w) (1, 1) = J0 (absT0 w) (1, 1)
        simpa [absT0, absD, J0, ampConjJ_apply] using
          (modT_conjJ_apply hcyc hsep (w (1, 1))).trans
            (conjJ_modT_apply hcyc hsep (w (1, 1))).symm
    have hagree (w : AmpH H) : conjJ M2 Ω2 hcyc2 hsep2 (modT M2 Ω2 w) = J0 (modT M2 Ω2 w) := by
      rw [conjJ_modT_apply, hT2_eq, hT0_apply, ofRealify_toRealify, hmodT2_eq, hcomm]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hcl : IsClosed {x : AmpH H | conjJ M2 Ω2 hcyc2 hsep2 x = J0 x} :=
      isClosed_eq (conjJ M2 Ω2 hcyc2 hsep2).continuous J0.continuous
    have hsub : Set.range (modT M2 Ω2) ⊆ {x : AmpH H | conjJ M2 Ω2 hcyc2 hsep2 x = J0 x} := by
      rintro _ ⟨x, rfl⟩; exact hagree x
    exact (closure_minimal hsub hcl) (denseRange_modT hcyc2 hsep2 w)
  exact ⟨hR2_eq, hJ2_eq⟩

private lemma fourier_comm_eq_zero {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω)
    {y' z' : H →L[ℂ] H} (hy' : y' ∈ M.commutant) (hz' : z' ∈ M.commutant)
    (u v : H) (s : ℝ) :
    let R := opR M Ω
    let U := modUnitary R (opR_nonneg M Ω) (opR_le_two M Ω)
      (opR_injective hcyc) (two_sub_opR_injective hcyc hsep)
    let J := conjJ M Ω hcyc hsep
    let A : H →L[ℂ] H := J.comp ((star y').comp J)
    ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * (t * s)) * Complex.I) *
      (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
        (⟪u, U t (A (U (-t) (z' v)))⟫_ℂ - ⟪star z' u, U t (A (U (-t) v))⟫_ℂ)) = 0 := by
  intro R U J A
  have hR0 : 0 ≤ R := opR_nonneg M Ω
  have hR2 : R ≤ 2 := opR_le_two M Ω
  have hRinj : Function.Injective R := opR_injective hcyc
  have h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R) := two_sub_opR_injective hcyc hsep
  let μ : ℝ := Real.exp (Real.pi * s)
  have hμ : 0 < μ := Real.exp_pos _
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hμi2 : 0 < (μ ^ 2)⁻¹ := by positivity
  obtain ⟨hR1_0, hR1_2, hR1_inj, h2R1_inj, _, _, _, _⟩ := scaleOp_props hR0 hR2 hRinj h2Rinj hμ2
  obtain ⟨hR2_0, hR2_2, hR2_inj, h2R2_inj, _, _, _, _⟩ := scaleOp_props hR0 hR2 hRinj h2Rinj hμi2
  let M2 := ampVNA M
  let Ω2 := ampVec Ω μ
  have hcyc2 : M2.IsCyclicVector Ω2 := isCyclicVector_ampVec hcyc hμ
  have hsep2 : M2.IsSeparatingVector Ω2 := isSeparatingVector_ampVec hsep hμ
  obtain ⟨hR2_eq, hJ2_eq⟩ := amp_modular_eq hcyc hsep hμ
  let D := ampDiagOp R μ
  have hD0 : ∀ p, 0 ≤ D p := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> assumption
  have hD2 : ∀ p, D p ≤ 2 := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> assumption
  have hDinj : ∀ p, Function.Injective (D p) := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j <;> assumption
  have h2Dinj : ∀ p, Function.Injective ((2 : H →L[ℂ] H) - D p) := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j <;> assumption
  have hU2_diag (t : ℝ) :
      modUnitary (opR M2 Ω2) (opR_nonneg M2 Ω2) (opR_le_two M2 Ω2)
        (opR_injective hcyc2) (two_sub_opR_injective hcyc2 hsep2) t =
      diagMatOp (fun p ↦ modUnitary (D p) (hD0 p) (hD2 p) (hDinj p) (h2Dinj p) t) := by
    have h0 : 0 ≤ diagMatOp D := hR2_eq ▸ opR_nonneg M2 Ω2
    have h2 : diagMatOp D ≤ 2 := hR2_eq ▸ opR_le_two M2 Ω2
    have hinj : Function.Injective (diagMatOp D) := hR2_eq ▸ opR_injective hcyc2
    have h2inj : Function.Injective ((2 : AmpH H →L[ℂ] AmpH H) - diagMatOp D) :=
      hR2_eq ▸ two_sub_opR_injective hcyc2 hsep2
    rw [modUnitary_congr hR2_eq _ _ _ _ h0 h2 hinj h2inj t,
      modUnitary_diagMatOp hD0 hD2 hDinj h2Dinj h0 h2 hinj h2inj t]
  have hU_01 (t : ℝ) :
      modUnitary (cfc (scaleFn (μ ^ 2)) R) hR1_0 hR1_2 hR1_inj h2R1_inj t =
        Complex.exp (↑(-2 * Real.pi * (t * s)) * Complex.I) • U t := by
    have hsc := modUnitary_scaling hR0 hR2 hRinj h2Rinj hμ2 hR1_0 hR1_2 hR1_inj h2R1_inj rfl t
    have hlog : Real.log (μ ^ 2) = 2 * Real.pi * s := by
      rw [show μ ^ 2 = Real.exp (2 * Real.pi * s) by
        dsimp only [μ]; rw [sq, ← Real.exp_add]; ring_nf, Real.log_exp]
    rw [hlog] at hsc
    convert hsc using 2
    congr 1; push_cast; ring
  let y2' : AmpH H →L[ℂ] AmpH H :=
    rightMatOp (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then y' else 0)
  have hy2' : y2' ∈ M2.commutant :=
    mem_ampVNA_commutant_iff.mpr
      ⟨_, fun i j ↦ by split_ifs; exacts [hy', M.commutant.zero_mem], rfl⟩
  let W2 : AmpH H →L[ℂ] AmpH H :=
    weakModIntegral (opR M2 Ω2) (opR_nonneg M2 Ω2) (opR_le_two M2 Ω2)
      (opR_injective hcyc2) (two_sub_opR_injective hcyc2 hsep2)
      ((conjJ M2 Ω2 hcyc2 hsep2).comp ((star y2').comp (conjJ M2 Ω2 hcyc2 hsep2)))
  obtain ⟨aW, haW, hW2_eq⟩ := mem_ampVNA_iff.mp (weakModIntegral_conjJ_star_mem hcyc2 hsep2 hy2')
  have hA2_single (w : H) :
      ((conjJ M2 Ω2 hcyc2 hsep2).comp ((star y2').comp (conjJ M2 Ω2 hcyc2 hsep2)))
        (PiLp.single 2 (1, 1) w) = PiLp.single 2 (0, 1) (A w) := by
    rw [hJ2_eq]
    have hst : star y2' =
        rightMatOp (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then star y' else 0) := by
      rw [show star y2' = rightMatOp (fun i j : Fin 2 ↦
            star (if j = 0 ∧ i = 1 then y' else 0)) from rightMatOp_star _]
      congr 1; funext i j; by_cases h1 : i = 1 <;> by_cases h2 : j = 0 <;> simp [h1, h2]
    ext ⟨i, j⟩
    simp only [ContinuousLinearMap.comp_apply, ampConjJ_apply, hst, rightMatOp_apply,
      Fin.sum_univ_two, PiLp.single_apply, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> simp [A, J]
  have hblock (u' v' : H) :
      ⟪u', aW 0 1 v'⟫_ℂ =
        ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * (t * s)) * Complex.I) *
          (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u', U t (A (U (-t) v'))⟫_ℂ) := by
    have h1 : ⟪PiLp.single 2 (0, 1) u', W2 (PiLp.single 2 (1, 1) v')⟫_ℂ =
        ⟪u', aW 0 1 v'⟫_ℂ := by
      dsimp only [W2]
      rw [hW2_eq, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [leftMatOp_apply, Fin.sum_univ_two]
    rw [← h1, inner_weakModIntegral_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hU2_diag t, hU2_diag (-t)]
    have hright : diagMatOp (fun p ↦ modUnitary (D p) (hD0 p) (hD2 p) (hDinj p) (h2Dinj p) (-t))
        (PiLp.single 2 (1, 1) v') = PiLp.single 2 (1, 1) (U (-t) v') := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [D, ampDiagOp, U]
    rw [hright, hA2_single]
    have hleft : diagMatOp (fun p ↦ modUnitary (D p) (hD0 p) (hD2 p) (hDinj p) (h2Dinj p) t)
        (PiLp.single 2 (0, 1) (A (U (-t) v'))) =
        PiLp.single 2 (0, 1)
          (Complex.exp (↑(-2 * Real.pi * (t * s)) * Complex.I) • U t (A (U (-t) v'))) := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [D, ampDiagOp, hU_01]
    rw [hleft, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.single_apply, Prod.mk.injEq, inner_zero_left, zero_add, add_zero,
      and_true, zero_ne_one, one_ne_zero, and_false, ↓reduceIte, inner_smul_right]
    ring
  have hcomm_aW : ⟪u, aW 0 1 (z' v)⟫_ℂ - ⟪star z' u, aW 0 1 v⟫_ℂ = 0 := by
    have hc := mem_commutant_iff.mp hz' (aW 0 1) (haW 0 1)
    have h1 : ⟪star z' u, aW 0 1 v⟫_ℂ = ⟪u, (z' * aW 0 1) v⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        mul_apply_eq_comp]
    rw [h1, ← hc, mul_apply_eq_comp, sub_self]
  rw [hblock u (z' v), hblock (star z' u) v] at hcomm_aW
  have hint (u' v' : H) : Integrable (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * (t * s)) * Complex.I) *
        (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u', U t (A (U (-t) v'))⟫_ℂ)) := by
    have hinner_cont : Continuous (fun t : ℝ ↦ ⟪u', U t (A (U (-t) v'))⟫_ℂ) := by
      have heq : (fun t : ℝ ↦ ⟪u', U t (A (U (-t) v'))⟫_ℂ) =
          fun t : ℝ ↦ ⟪U (-t) u', A (U (-t) v')⟫_ℂ := by
        ext t
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          star_modUnitary]
      rw [heq]
      exact ((continuous_modUnitary_apply hR0 hR2 hRinj h2Rinj u').comp continuous_neg).inner
        (A.continuous.comp ((continuous_modUnitary_apply hR0 hR2 hRinj h2Rinj v').comp
          continuous_neg))
    have hcont : Continuous (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * (t * s)) * Complex.I) *
          (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u', U t (A (U (-t) v'))⟫_ℂ)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.mul continuous_const))).mul continuous_const)).mul
        (continuous_inv_two_cosh_complex.mul hinner_cont)
    refine (integrable_inv_two_mul_cosh_pi.const_mul (‖u'‖ * ‖A‖ * ‖v'‖)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv_two_cosh_complex,
      mul_comm (‖u'‖ * ‖A‖ * ‖v'‖)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖⟪u', U t (A (U (-t) v'))⟫_ℂ‖
        ≤ ‖u'‖ * ‖U t (A (U (-t) v'))‖ := norm_inner_le_norm _ _
      _ = ‖u'‖ * ‖A (U (-t) v')‖ := by rw [norm_modUnitary_apply]
      _ ≤ ‖u'‖ * (‖A‖ * ‖U (-t) v'‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg u')
      _ = ‖u'‖ * ‖A‖ * ‖v'‖ := by rw [norm_modUnitary_apply]; ring
  rw [← integral_sub (hint u (z' v)) (hint (star z' u) v)] at hcomm_aW
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)).trans hcomm_aW
  ring

/-- **Tomita's conjugation inclusion ($J M' J \subseteq M$):** for a cyclic and separating vector
`Ω : H` of `M`, conjugation by `conjJ M Ω hcyc hsep` maps every element of `M.commutant` into
`M`. -/
theorem conjJ_commutant_mem {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω)
    {x' : H →L[ℂ] H} (hx' : x' ∈ M.commutant) :
    ((conjJ M Ω hcyc hsep).comp (x'.comp (conjJ M Ω hcyc hsep)) : H →L[ℂ] H) ∈ M := by
  let R := opR M Ω
  let J := conjJ M Ω hcyc hsep
  have hR0 : 0 ≤ R := opR_nonneg M Ω
  have hR2 : R ≤ 2 := opR_le_two M Ω
  have hRinj : Function.Injective R := opR_injective hcyc
  have h2Rinj : Function.Injective ((2 : H →L[ℂ] H) - R) := two_sub_opR_injective hcyc hsep
  let U := modUnitary R hR0 hR2 hRinj h2Rinj
  suffices hstar : ∀ y' ∈ M.commutant,
      (J.comp ((star y').comp J) : H →L[ℂ] H) ∈ M by
    simpa [star_star] using hstar (star x') (star_mem hx')
  intro y' hy'
  let A : H →L[ℂ] H := J.comp ((star y').comp J)
  rw [← M.commutant_commutant, mem_commutant_iff]
  intro z' hz'
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  have hinner_cont (u' v' : H) : Continuous (fun t : ℝ ↦ ⟪u', U t (A (U (-t) v'))⟫_ℂ) := by
    have heq : (fun t : ℝ ↦ ⟪u', U t (A (U (-t) v'))⟫_ℂ) =
        fun t : ℝ ↦ ⟪U (-t) u', A (U (-t) v')⟫_ℂ := by
      ext t
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        star_modUnitary]
    rw [heq]
    exact ((continuous_modUnitary_apply hR0 hR2 hRinj h2Rinj u').comp continuous_neg).inner
      (A.continuous.comp ((continuous_modUnitary_apply hR0 hR2 hRinj h2Rinj v').comp
        continuous_neg))
  have hinner_bd (u' v' : H) (t : ℝ) :
      ‖⟪u', U t (A (U (-t) v'))⟫_ℂ‖ ≤ ‖u'‖ * ‖A‖ * ‖v'‖ := by
    calc ‖⟪u', U t (A (U (-t) v'))⟫_ℂ‖
        ≤ ‖u'‖ * ‖U t (A (U (-t) v'))‖ := norm_inner_le_norm _ _
      _ = ‖u'‖ * ‖A (U (-t) v')‖ := by rw [norm_modUnitary_apply]
      _ ≤ ‖u'‖ * (‖A‖ * ‖U (-t) v'‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg u')
      _ = ‖u'‖ * ‖A‖ * ‖v'‖ := by rw [norm_modUnitary_apply]; ring
  let f : ℝ → ℂ := fun t ↦
    ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
      (⟪u, U t (A (U (-t) (z' v)))⟫_ℂ - ⟪star z' u, U t (A (U (-t) v))⟫_ℂ)
  have hf_cont : Continuous f :=
    continuous_inv_two_cosh_complex.mul ((hinner_cont u (z' v)).sub (hinner_cont (star z' u) v))
  have hf_int : Integrable f := by
    let C : ℝ := ‖u‖ * ‖A‖ * ‖z' v‖ + ‖star z' u‖ * ‖A‖ * ‖v‖
    refine (integrable_inv_two_mul_cosh_pi.const_mul C).mono' hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hpos : 0 ≤ (2 * Real.cosh (Real.pi * t))⁻¹ := by positivity
    rw [norm_mul, norm_inv_two_cosh_complex, mul_comm C]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hinner_bd u (z' v) t) (hinner_bd (star z' u) v t)))
      hpos
  have hFf_zero : 𝓕 f = 0 := by
    ext s
    rw [Real.fourier_eq']
    have hEq :
        (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪t, s⟫_ℝ) * Complex.I) • f t) =
        fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (t * s)) * Complex.I) * f t := by
      ext t
      rw [smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm s t]
    rw [hEq]
    exact fourier_comm_eq_zero hcyc hsep hy' hz' u v s
  have hf_zero : f = 0 := by
    have hinv := hf_cont.fourierInv_fourier_eq hf_int
      (by rw [hFf_zero]; exact integrable_zero _ _ _)
    rw [hFf_zero] at hinv
    rw [← hinv]
    ext t
    rw [Real.fourierInv_eq']
    simp
  have hf0 : f 0 = 0 := congrFun hf_zero 0
  simp only [f, mul_zero, Real.cosh_zero, Complex.ofReal_one, mul_one, neg_zero, U, modUnitary_zero,
    one_apply_eq_self, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    sub_eq_zero] at hf0
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at hf0
  simpa [A, mul_apply_eq_comp] using hf0.symm

/-- **Tomita's conjugation theorem ($J M J = M'$):** for a cyclic and separating vector `Ω` of `M`,
$T \in M \iff J T J \in M'$. -/
theorem conjJ_mem_commutant_iff {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω) (T : H →L[ℂ] H) :
    T ∈ M ↔
      ((conjJ M Ω hcyc hsep).comp (T.comp (conjJ M Ω hcyc hsep)) : H →L[ℂ] H) ∈
        M.commutant := by
  have hcyc' : M.commutant.IsCyclicVector Ω :=
    M.isSeparatingVector_iff_isCyclicVector_commutant.mp hsep
  have hsep' : M.commutant.IsSeparatingVector Ω :=
    M.isCyclicVector_iff_isSeparatingVector_commutant.mp hcyc
  constructor
  · intro hT
    have hT' : T ∈ M.commutant.commutant := by rwa [M.commutant_commutant]
    have hmem := conjJ_commutant_mem hcyc' hsep' hT'
    rwa [conjJ_commutant_eq hcyc hsep] at hmem
  · intro hJTJ
    have hmem := conjJ_commutant_mem hcyc hsep hJTJ
    have heq : ((conjJ M Ω hcyc hsep).comp
        (((conjJ M Ω hcyc hsep).comp (T.comp (conjJ M Ω hcyc hsep))).comp
          (conjJ M Ω hcyc hsep)) : H →L[ℂ] H) = T :=
      ContinuousLinearMap.ext fun x ↦ by
        simp [conjJ_involutive]
    rwa [heq] at hmem

/-- **Existence of Tomita's modular conjugation:** if `M` has a cyclic and separating vector, then
there exists an antiunitary involution `J : H →L⋆[ℂ] H` conjugating `M` onto `M.commutant`. -/
theorem exists_tomita_conjugation {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω) :
    ∃ J : H →L⋆[ℂ] H, (∀ x : H, J (J x) = x) ∧
      (∀ x y : H, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) ∧
      (∀ T : H →L[ℂ] H, T ∈ M ↔ (J.comp (T.comp J) : H →L[ℂ] H) ∈ M.commutant) :=
  ⟨conjJ M Ω hcyc hsep, conjJ_involutive hcyc hsep, conjJ_inner hcyc hsep,
    conjJ_mem_commutant_iff hcyc hsep⟩

end TomitaConjugation

end VonNeumannAlgebra

end
