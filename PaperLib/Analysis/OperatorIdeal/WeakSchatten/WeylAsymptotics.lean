module

public import PaperLib.Analysis.OperatorIdeal.WeakSchatten.Perturbation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.DixmierTrace.Measurable

/-!
# Weyl Operator Classes, Spectral Measurability, and Connes' Noncommutative Integral

Theory of absolute and signed Weyl operator classes $|\mathcal{W}|_{p,\infty}$ and
$\mathcal{W}_{p,\infty}$ inside the weak Schatten ideals $\mathcal{S}_{p,\infty}$ ($p > 0$),
Birman--Solomyak and Ky Fan perturbation stability modulo $\mathcal{S}_{p,\infty}^0$, spectral
measurability ($\mathcal{W}_{1,\infty}$), and Connes' noncommutative integral on Dixmier-measurable
weak-trace-class operators.

## Main declarations
- **Signed singular-value sequences**: `ContinuousLinearMap.posEigenvalue`,
  `ContinuousLinearMap.negEigenvalue`, `ContinuousLinearMap.tendsto_rpow_mul_iff_succ`.
- **Absolute Weyl class $|\mathcal{W}|_{p,\infty}$**: `ContinuousLinearMap.MemAbsWeylClass`,
  `ContinuousLinearMap.weylAbsLimit`, `ContinuousLinearMap.memAbsWeylClass_iff_tendsto`,
  `ContinuousLinearMap.MemWeakSchattenZero.memAbsWeylClass`,
  `ContinuousLinearMap.MemAbsWeylClass.add_memWeakSchattenZero`,
  `ContinuousLinearMap.weylAbsLimit_add_of_memWeakSchattenZero`,
  `ContinuousLinearMap.memAbsWeylClass_of_approx`.
- **Signed Weyl class $\mathcal{W}_{p,\infty}$**: `ContinuousLinearMap.MemWeylClass`,
  `ContinuousLinearMap.weylPosLimit`, `ContinuousLinearMap.weylNegLimit`,
  `ContinuousLinearMap.memWeylClass_of_isPositive_iff`,
  `ContinuousLinearMap.MemWeakSchattenZero.memWeylClass`,
  `ContinuousLinearMap.MemWeylClass.add_memWeakSchattenZero_of_isPositive`.
- **Spectral measurability and Connes' integral**: `ContinuousLinearMap.IsSpectrallyMeasurable`,
  `ContinuousLinearMap.IsConnesMeasurable`, `ContinuousLinearMap.connesIntegral`,
  `ContinuousLinearMap.MemAbsWeylClass.tendsto_kyFanLogMean`,
  `ContinuousLinearMap.IsSpectrallyMeasurable.isConnesMeasurable`,
  `ContinuousLinearMap.IsConnesMeasurable.complexDixmierTrace_eq_connesIntegral`,
  `ContinuousLinearMap.IsSpectrallyMeasurable.connesIntegral_eq`,
  `ContinuousLinearMap.MemAbsWeylClass.connesIntegral_modulus_eq`,
  `ContinuousLinearMap.isSpectrallyMeasurable_harmonicDiagonalCLM`,
  `ContinuousLinearMap.connesIntegral_harmonicDiagonalCLM`.
-/

public section

noncomputable section

open Filter Set Topology TauCeti
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexStarModule lp

namespace ContinuousLinearMap

/-! ### Section 1: Index-shift asymptotics and positive/negative singular-value sequences -/

section IndexShift

/-- Equivalence between `j^{1/p} u_j → L` and `(j + 1)^{1/p} u_j → L` as `j → ∞` (`p > 0`). -/
theorem tendsto_rpow_mul_iff_succ {p : ℝ} (hp : 0 < p) {u : ℕ → ℝ} {L : ℝ} :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 / p) * u j) atTop (𝓝 L) ↔
      Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (1 / p) * u j) atTop (𝓝 L) := by
  have hp1 : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
  have hdiv1 : Tendsto (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ^ (1 / p)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun j : ℕ ↦ 1 + (1 : ℝ) / (j : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with j hj
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hj0]
    simpa [Real.one_rpow] using hbase.rpow_const (Or.inr hp1)
  have hdiv2 : Tendsto (fun j : ℕ ↦ ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ (1 / p)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun j : ℕ ↦ (j : ℝ) / ((j + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h0
      refine h0.congr fun j ↦ ?_
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hj1]
      ring
    simpa [Real.one_rpow] using hbase.rpow_const (Or.inr hp1)
  constructor
  · intro h
    have hm := hdiv1.mul h
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    rw [Real.div_rpow (Nat.cast_nonneg _) hj_pos.le, ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hj_pos _).ne']
  · intro h
    have hm := hdiv2.mul h
    rw [one_mul] at hm
    refine hm.congr fun j ↦ ?_
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    rw [Real.div_rpow (Nat.cast_nonneg _) hj1_pos.le, ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hj1_pos _).ne']

end IndexShift

section PosNegEigenvalues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The `j`-th positive singular value `λ_j^+(T) := a_j(T⁺)` of `T : E →L[ℂ] E`. -/
def posEigenvalue (T : E →L[ℂ] E) (j : ℕ) : ℝ := ((T⁺).singularValue j : ℝ)

/-- Definitional unfolding of `posEigenvalue`. -/
theorem posEigenvalue_def (T : E →L[ℂ] E) (j : ℕ) :
    T.posEigenvalue j = ((T⁺).singularValue j : ℝ) := by
  rw [posEigenvalue]

/-- The `j`-th negative singular value `λ_j^-(T) := a_j(T⁻)` of `T : E →L[ℂ] E`. -/
def negEigenvalue (T : E →L[ℂ] E) (j : ℕ) : ℝ := ((T⁻).singularValue j : ℝ)

/-- Definitional unfolding of `negEigenvalue`. -/
theorem negEigenvalue_def (T : E →L[ℂ] E) (j : ℕ) :
    T.negEigenvalue j = ((T⁻).singularValue j : ℝ) := by
  rw [negEigenvalue]

/-- Nonnegativity of `posEigenvalue`. -/
theorem posEigenvalue_nonneg (T : E →L[ℂ] E) (j : ℕ) : 0 ≤ T.posEigenvalue j :=
  ((T⁺).singularValue j).coe_nonneg

/-- Nonnegativity of `negEigenvalue`. -/
theorem negEigenvalue_nonneg (T : E →L[ℂ] E) (j : ℕ) : 0 ≤ T.negEigenvalue j :=
  ((T⁻).singularValue j).coe_nonneg

/-- For a positive operator `T`, `posEigenvalue T j = T.singularValue j`. -/
theorem posEigenvalue_of_isPositive {T : E →L[ℂ] E} (hT : T.IsPositive) (j : ℕ) :
    T.posEigenvalue j = (T.singularValue j : ℝ) := by
  have hnn : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  rw [posEigenvalue_def, (CFC.posPart_eq_self T).mpr hnn]

/-- For a positive operator `T`, `negEigenvalue T j = 0`. -/
theorem negEigenvalue_of_isPositive {T : E →L[ℂ] E} (hT : T.IsPositive) (j : ℕ) :
    T.negEigenvalue j = 0 := by
  have hnn : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  rw [negEigenvalue_def, (CFC.negPart_eq_zero_iff T hT.isSelfAdjoint).mpr hnn,
    zero_singularValue, NNReal.coe_zero]

/-- Negation swaps `posEigenvalue` and `negEigenvalue`. -/
@[simp]
theorem posEigenvalue_neg (T : E →L[ℂ] E) (j : ℕ) :
    (-T).posEigenvalue j = T.negEigenvalue j := by
  rw [posEigenvalue_def, negEigenvalue_def, CFC.posPart_neg]

/-- Negation swaps `negEigenvalue` and `posEigenvalue`. -/
@[simp]
theorem negEigenvalue_neg (T : E →L[ℂ] E) (j : ℕ) :
    (-T).negEigenvalue j = T.posEigenvalue j := by
  rw [negEigenvalue_def, posEigenvalue_def, CFC.negPart_neg]

end PosNegEigenvalues

/-! ### Section 2: Absolute Weyl operator class $|\mathcal{W}|_{p,\infty}$ -/

section AbsWeylClass

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Membership in the **absolute Weyl class** $|\mathcal{W}|_{p,\infty}$: `T ∈ 𝒮_{p,∞}` and the
upper and lower asymptotic weak Schatten functionals of `T` coincide. -/
def MemAbsWeylClass (p : ℝ) (T : E →L[𝕜] F) : Prop :=
  T.MemWeakSchatten p ∧ T.limsupWeakSchatten p = T.liminfWeakSchatten p

/-- Definitional unfolding of `MemAbsWeylClass`. -/
theorem memAbsWeylClass_def (p : ℝ) (T : E →L[𝕜] F) :
    T.MemAbsWeylClass p ↔
      T.MemWeakSchatten p ∧ T.limsupWeakSchatten p = T.liminfWeakSchatten p := by
  rw [MemAbsWeylClass]

@[simp, grind =]
theorem memAbsWeylClass_iff {p : ℝ} {T : E →L[𝕜] F} :
    T.MemAbsWeylClass p ↔ T.MemWeakSchatten p ∧ T.limsupWeakSchatten p = T.liminfWeakSchatten p :=
  memAbsWeylClass_def p T

/-- Asymptotic singular-value limit functional `Λ_p(|T|)` on $|\mathcal{W}|_{p,\infty}$. -/
def weylAbsLimit (p : ℝ) (T : E →L[𝕜] F) : ℝ := T.limsupWeakSchatten p

/-- Definitional unfolding of `weylAbsLimit`. -/
theorem weylAbsLimit_def (p : ℝ) (T : E →L[𝕜] F) :
    T.weylAbsLimit p = T.limsupWeakSchatten p := by
  rw [weylAbsLimit]

theorem weylAbsLimit_nonneg (p : ℝ) (T : E →L[𝕜] F) : 0 ≤ T.weylAbsLimit p :=
  T.limsupWeakSchatten_nonneg p

theorem MemAbsWeylClass.memWeakSchatten {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemAbsWeylClass p) :
    T.MemWeakSchatten p := hT.1

theorem MemAbsWeylClass.pos {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemAbsWeylClass p) : 0 < p :=
  hT.1.pos

theorem MemAbsWeylClass.liminf_eq_weylAbsLimit {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemAbsWeylClass p) : T.liminfWeakSchatten p = T.weylAbsLimit p :=
  hT.2.symm

/-- Sequence-convergence characterization of `MemAbsWeylClass`: `T ∈ |\mathcal{W}|_{p,\infty}` iff
`0 < p` and `(j + 1)^{1/p} a_j(T)` converges to a finite real limit `L` (which equals
`T.weylAbsLimit p`). -/
theorem memAbsWeylClass_iff_tendsto (p : ℝ) (T : E →L[𝕜] F) :
    T.MemAbsWeylClass p ↔
      0 < p ∧ ∃ L : ℝ,
        Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue j : ℝ))
          atTop (𝓝 L) := by
  by_cases hp : 0 < p; swap
  · exact ⟨fun h ↦ absurd h.pos hp, fun h ↦ absurd h.1 hp⟩
  let u : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue j : ℝ)
  have hu_nn (j : ℕ) : 0 ≤ u j :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (T.singularValue j).coe_nonneg
  have hcoe (j : ℕ) : ((j + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue j : ℝ≥0∞) =
      ENNReal.ofReal (u j) := by
    dsimp [u]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hp.le),
      ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  constructor
  · rintro ⟨hT, heq⟩
    refine ⟨hp, T.weylAbsLimit p, ?_⟩
    have hsup_ne : T.limsupWeakSchattenENorm p ≠ ⊤ := hT.limsupWeakSchattenENorm_ne_top
    have hinf_ne : T.liminfWeakSchattenENorm p ≠ ⊤ := hT.liminfWeakSchattenENorm_ne_top
    rw [limsupWeakSchatten_def, liminfWeakSchatten_def] at heq
    have heq_e : T.limsupWeakSchattenENorm p = T.liminfWeakSchattenENorm p :=
      (ENNReal.toReal_eq_toReal_iff' hsup_ne hinf_ne).mp heq
    have hlim_e : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (u j)) atTop
        (𝓝 (T.limsupWeakSchattenENorm p)) := by
      have h1 : Filter.limsup (fun j ↦ ENNReal.ofReal (u j)) atTop =
          T.limsupWeakSchattenENorm p := by
        rw [limsupWeakSchattenENorm_of_pos hp]; simp_rw [hcoe]
      have h2 : Filter.liminf (fun j ↦ ENNReal.ofReal (u j)) atTop =
          T.limsupWeakSchattenENorm p := by
        rw [heq_e, liminfWeakSchattenENorm_of_pos hp]; simp_rw [hcoe]
      exact tendsto_of_liminf_eq_limsup h2 h1
    have htr := (ENNReal.continuousAt_toReal hsup_ne).tendsto.comp hlim_e
    rw [← limsupWeakSchatten_def, ← weylAbsLimit_def] at htr
    exact htr.congr fun j ↦ ENNReal.toReal_ofReal (hu_nn j)
  · rintro ⟨_, L, hL⟩
    have hL_nn : 0 ≤ L := ge_of_tendsto' hL hu_nn
    have hlim_e : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue j : ℝ≥0∞))
        atTop (𝓝 (ENNReal.ofReal L)) := by
      simp_rw [hcoe]
      exact (ENNReal.continuous_ofReal.tendsto L).comp hL
    have hsup_e : T.limsupWeakSchattenENorm p = ENNReal.ofReal L := by
      rw [limsupWeakSchattenENorm_of_pos hp]; exact hlim_e.limsup_eq
    have hinf_e : T.liminfWeakSchattenENorm p = ENNReal.ofReal L := by
      rw [liminfWeakSchattenENorm_of_pos hp]; exact hlim_e.liminf_eq
    have hmem : T.MemWeakSchatten p := by
      rw [memWeakSchatten_iff_limsupWeakSchattenENorm_ne_top, hsup_e]
      exact ENNReal.ofReal_ne_top
    refine ⟨hmem, ?_⟩
    rw [limsupWeakSchatten_def, liminfWeakSchatten_def, hsup_e, hinf_e]

/-- If `(j + 1)^{1/p} a_j(T) → L` with `p > 0`, then `T ∈ |\mathcal{W}|_{p,\infty}` and
`T.weylAbsLimit p = L`. -/
theorem memAbsWeylClass_of_tendsto_succ {p : ℝ} (hp : 0 < p) {T : E →L[𝕜] F} {L : ℝ}
    (hL : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue j : ℝ))
      atTop (𝓝 L)) :
    T.MemAbsWeylClass p ∧ T.weylAbsLimit p = L := by
  have hmem : T.MemAbsWeylClass p := (memAbsWeylClass_iff_tendsto p T).mpr ⟨hp, L, hL⟩
  have hL_nn : 0 ≤ L := ge_of_tendsto' hL fun j ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (T.singularValue j).coe_nonneg
  have hcoe (j : ℕ) : ((j + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue j : ℝ≥0∞) =
      ENNReal.ofReal (((j + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue j : ℝ)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hp.le),
      ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  have hsup : T.limsupWeakSchattenENorm p = ENNReal.ofReal L := by
    rw [limsupWeakSchattenENorm_of_pos hp]
    simp_rw [hcoe]
    exact ((ENNReal.continuous_ofReal.tendsto L).comp hL).limsup_eq
  exact ⟨hmem, by rw [weylAbsLimit_def, limsupWeakSchatten_def, hsup, ENNReal.toReal_ofReal hL_nn]⟩

/-- Unshifted singular-value limit formula for `T ∈ |\mathcal{W}|_{p,\infty}`:
`j^{1/p} a_j(T) → T.weylAbsLimit p` as `j → ∞`. -/
theorem MemAbsWeylClass.tendsto_rpow_mul_singularValue {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemAbsWeylClass p) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 / p) * (T.singularValue j : ℝ))
      atTop (𝓝 (T.weylAbsLimit p)) := by
  obtain ⟨hp, L, hL⟩ := (memAbsWeylClass_iff_tendsto p T).mp hT
  obtain ⟨-, rfl⟩ := memAbsWeylClass_of_tendsto_succ hp hL
  exact (tendsto_rpow_mul_iff_succ hp).mpr hL

/-- Shifted singular-value limit formula `(j + 1)^{1/p} a_j(T) → T.weylAbsLimit p`. -/
theorem MemAbsWeylClass.tendsto_succ_rpow_mul_singularValue {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemAbsWeylClass p) :
    Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue j : ℝ))
      atTop (𝓝 (T.weylAbsLimit p)) :=
  (tendsto_rpow_mul_iff_succ hT.pos).mp hT.tendsto_rpow_mul_singularValue

/-- Every operator in $\mathcal{S}_{p,\infty}^0$ belongs to $|\mathcal{W}|_{p,\infty}$ with
vanishing limit. -/
theorem MemWeakSchattenZero.memAbsWeylClass {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchattenZero p) : T.MemAbsWeylClass p ∧ T.weylAbsLimit p = 0 :=
  memAbsWeylClass_of_tendsto_succ hT.pos ((memWeakSchattenZero_iff_tendsto_zero hT.pos T).mp hT)

/-- Scalar homogeneity of `MemAbsWeylClass` and `weylAbsLimit`. -/
theorem MemAbsWeylClass.smul {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemAbsWeylClass p) (c : 𝕜) :
    (c • T).MemAbsWeylClass p ∧ (c • T).weylAbsLimit p = ‖c‖ * T.weylAbsLimit p := by
  have hlim : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (1 / p) * ((c • T).singularValue j : ℝ))
      atTop (𝓝 (‖c‖ * T.weylAbsLimit p)) :=
    (hT.tendsto_succ_rpow_mul_singularValue.const_mul ‖c‖).congr fun j ↦ by
      rw [singularValue_smul, NNReal.coe_mul, coe_nnNorm]; ring
  exact memAbsWeylClass_of_tendsto_succ hT.pos hlim

/-- **Ky Fan perturbation stability for $|\mathcal{W}|_{p,\infty}$**: adding an operator in
$\mathcal{S}_{p,\infty}^0$ preserves membership in $|\mathcal{W}|_{p,\infty}$. -/
theorem MemAbsWeylClass.add_memWeakSchattenZero {p : ℝ} {T R : E →L[𝕜] F}
    (hT : T.MemAbsWeylClass p) (hR : R.MemWeakSchattenZero p) :
    (T + R).MemAbsWeylClass p := by
  refine ⟨hT.memWeakSchatten.add hR.memWeakSchatten, ?_⟩
  rw [limsupWeakSchatten_add_of_memWeakSchattenZero T hR,
    liminfWeakSchatten_add_of_memWeakSchattenZero T hR, hT.2]

/-- **Ky Fan limit invariance for $|\mathcal{W}|_{p,\infty}$**: adding an operator in
$\mathcal{S}_{p,\infty}^0$ leaves `weylAbsLimit` unchanged. -/
theorem weylAbsLimit_add_of_memWeakSchattenZero {p : ℝ} (T : E →L[𝕜] F) {R : E →L[𝕜] F}
    (hR : R.MemWeakSchattenZero p) :
    (T + R).weylAbsLimit p = T.weylAbsLimit p :=
  limsupWeakSchatten_add_of_memWeakSchattenZero T hR

/-- **Birman--Solomyak closure of $|\mathcal{W}|_{p,\infty}$**: if `A_n ∈ |\mathcal{W}|_{p,\infty}`
approximates `T ∈ 𝒮_{p,∞}` in upper asymptotic functional (`Λ_p(T - A_n) → 0`), then
`T ∈ |\mathcal{W}|_{p,\infty}` and `A_n.weylAbsLimit p → T.weylAbsLimit p`. -/
theorem memAbsWeylClass_of_approx {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℝ}
    {T : E →L[𝕜] F} {A : ι → E →L[𝕜] F} (hT : T.MemWeakSchatten p)
    (hA : ∀ᶠ i in l, (A i).MemAbsWeylClass p)
    (happrox : Tendsto (fun i ↦ (T - A i).limsupWeakSchatten p) l (𝓝 0)) :
    T.MemAbsWeylClass p ∧
      Tendsto (fun i ↦ (A i).weylAbsLimit p) l (𝓝 (T.weylAbsLimit p)) := by
  have hAw : ∀ᶠ i in l, (A i).MemWeakSchatten p := hA.mono fun _ hi ↦ hi.memWeakSchatten
  have hsup := tendsto_limsupWeakSchatten_of_approx hT hAw happrox
  have hinf := (tendsto_liminfWeakSchatten_of_approx hT hAw happrox).congr'
    (hA.mono fun _ hi ↦ hi.2.symm)
  exact ⟨⟨hT, tendsto_nhds_unique hsup hinf⟩, hsup⟩

end AbsWeylClass

/-! ### Section 3: Signed Weyl class $\mathcal{W}_{p,\infty}$ on complex Hilbert spaces -/

section SignedWeylClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem memWeakSchatten_posPart {p : ℝ} {A : E →L[ℂ] E} (hA : A.MemWeakSchatten p) :
    (A⁺).MemWeakSchatten p := by
  by_cases hsa : IsSelfAdjoint A
  · have h2 : (2 : ℂ) • A⁺ = A.modulus + A := by
      rw [two_smul, ← two_nsmul, ← CFC.abs_add_self A hsa, modulus_eq_abs]
    have hsum : (A.modulus + A).MemWeakSchatten p :=
      ((memWeakSchatten_iff_weakSchattenENorm_ne_top p A.modulus).mpr
        (by rw [weakSchattenENorm_modulus]; exact hA.weakSchattenENorm_ne_top)).add hA
    have hsmul := hsum.smul (2 : ℂ)⁻¹
    rwa [← h2, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at hsmul
  · rw [CFC.posPart_eq_zero_of_not_isSelfAdjoint hsa]
    exact memWeakSchatten_zero hA.pos

private theorem memWeakSchatten_negPart {p : ℝ} {A : E →L[ℂ] E} (hA : A.MemWeakSchatten p) :
    (A⁻).MemWeakSchatten p := by
  simpa only [CFC.posPart_neg] using memWeakSchatten_posPart hA.neg

private theorem memWeakSchattenZero_posPart {p : ℝ} {A : E →L[ℂ] E}
    (hA : A.MemWeakSchattenZero p) : (A⁺).MemWeakSchattenZero p := by
  by_cases hsa : IsSelfAdjoint A
  · have h2 : (2 : ℂ) • A⁺ = A.modulus + A := by
      rw [two_smul, ← two_nsmul, ← CFC.abs_add_self A hsa, modulus_eq_abs]
    have hmod : A.modulus.MemWeakSchattenZero p :=
      memWeakSchattenZero_iff.mpr ⟨hA.pos, by
        rw [limsupWeakSchattenENorm_modulus, hA.limsupWeakSchattenENorm_eq_zero]⟩
    have hsmul := (hmod.add hA).smul (2 : ℂ)⁻¹
    rwa [← h2, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at hsmul
  · rw [CFC.posPart_eq_zero_of_not_isSelfAdjoint hsa]
    exact memWeakSchattenZero_zero hA.pos

private theorem memWeakSchattenZero_negPart {p : ℝ} {A : E →L[ℂ] E}
    (hA : A.MemWeakSchattenZero p) : (A⁻).MemWeakSchattenZero p := by
  have hneg : (-A).MemWeakSchattenZero p :=
    memWeakSchattenZero_iff.mpr ⟨hA.pos, by
      rw [limsupWeakSchattenENorm_neg, hA.limsupWeakSchattenENorm_eq_zero]⟩
  simpa only [CFC.posPart_neg] using memWeakSchattenZero_posPart hneg

private theorem memWeakSchattenZero_realPart {p : ℝ} {T : E →L[ℂ] E}
    (hT : T.MemWeakSchattenZero p) : ((ℜ T : E →L[ℂ] E)).MemWeakSchattenZero p := by
  have hstar : (star T).MemWeakSchattenZero p :=
    memWeakSchattenZero_iff.mpr ⟨hT.pos, by
      rw [star_eq_adjoint, limsupWeakSchattenENorm_adjoint, hT.limsupWeakSchattenENorm_eq_zero]⟩
  have hsum := (hT.add hstar).smul (2 : ℂ)⁻¹
  convert hsum using 1
  rw [realPart_apply_coe, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]

private theorem memWeakSchattenZero_imaginaryPart {p : ℝ} {T : E →L[ℂ] E}
    (hT : T.MemWeakSchattenZero p) : ((ℑ T : E →L[ℂ] E)).MemWeakSchattenZero p := by
  simpa using memWeakSchattenZero_realPart (hT.smul (-Complex.I))

/-- Membership in the **signed Weyl class** $\mathcal{W}_{p,\infty}$ on a complex Hilbert space:
`T ∈ 𝒮_{p,∞}` and all four positive Jordan--Cartesian components `(ℜ T)⁺`, `(ℜ T)⁻`, `(ℑ T)⁺`,
`(ℑ T)⁻` belong to $|\mathcal{W}|_{p,\infty}$. -/
def MemWeylClass (p : ℝ) (T : E →L[ℂ] E) : Prop :=
  T.MemWeakSchatten p ∧
    ((ℜ T : E →L[ℂ] E)⁺).MemAbsWeylClass p ∧
    ((ℜ T : E →L[ℂ] E)⁻).MemAbsWeylClass p ∧
    ((ℑ T : E →L[ℂ] E)⁺).MemAbsWeylClass p ∧
    ((ℑ T : E →L[ℂ] E)⁻).MemAbsWeylClass p

/-- Definitional unfolding of `MemWeylClass`. -/
theorem memWeylClass_def (p : ℝ) (T : E →L[ℂ] E) :
    T.MemWeylClass p ↔ T.MemWeakSchatten p ∧
      ((ℜ T : E →L[ℂ] E)⁺).MemAbsWeylClass p ∧
      ((ℜ T : E →L[ℂ] E)⁻).MemAbsWeylClass p ∧
      ((ℑ T : E →L[ℂ] E)⁺).MemAbsWeylClass p ∧
      ((ℑ T : E →L[ℂ] E)⁻).MemAbsWeylClass p := by
  rw [MemWeylClass]

/-- Positive asymptotic functional `Λ_p^+(T) = Λ_p((ℜ T)⁺) + i Λ_p((ℑ T)⁺)`. -/
def weylPosLimit (p : ℝ) (T : E →L[ℂ] E) : ℂ :=
  (((ℜ T : E →L[ℂ] E)⁺).weylAbsLimit p : ℂ) +
    Complex.I * (((ℑ T : E →L[ℂ] E)⁺).weylAbsLimit p : ℂ)

/-- Definitional unfolding of `weylPosLimit`. -/
theorem weylPosLimit_def (p : ℝ) (T : E →L[ℂ] E) :
    T.weylPosLimit p = (((ℜ T : E →L[ℂ] E)⁺).weylAbsLimit p : ℂ) +
      Complex.I * (((ℑ T : E →L[ℂ] E)⁺).weylAbsLimit p : ℂ) := by
  rw [weylPosLimit]

/-- Negative asymptotic functional `Λ_p^-(T) = Λ_p((ℜ T)⁻) + i Λ_p((ℑ T)⁻)`. -/
def weylNegLimit (p : ℝ) (T : E →L[ℂ] E) : ℂ :=
  (((ℜ T : E →L[ℂ] E)⁻).weylAbsLimit p : ℂ) +
    Complex.I * (((ℑ T : E →L[ℂ] E)⁻).weylAbsLimit p : ℂ)

/-- Definitional unfolding of `weylNegLimit`. -/
theorem weylNegLimit_def (p : ℝ) (T : E →L[ℂ] E) :
    T.weylNegLimit p = (((ℜ T : E →L[ℂ] E)⁻).weylAbsLimit p : ℂ) +
      Complex.I * (((ℑ T : E →L[ℂ] E)⁻).weylAbsLimit p : ℂ) := by
  rw [weylNegLimit]

theorem MemWeylClass.memWeakSchatten {p : ℝ} {T : E →L[ℂ] E} (hT : T.MemWeylClass p) :
    T.MemWeakSchatten p := hT.1

theorem MemWeylClass.pos {p : ℝ} {T : E →L[ℂ] E} (hT : T.MemWeylClass p) : 0 < p := hT.1.pos

/-- Every operator in $\mathcal{S}_{p,\infty}^0$ belongs to $\mathcal{W}_{p,\infty}$ with
`weylPosLimit = 0` and `weylNegLimit = 0`. -/
theorem MemWeakSchattenZero.memWeylClass {p : ℝ} {T : E →L[ℂ] E}
    (hT : T.MemWeakSchattenZero p) :
    T.MemWeylClass p ∧ T.weylPosLimit p = 0 ∧ T.weylNegLimit p = 0 := by
  have h1 := (memWeakSchattenZero_posPart (memWeakSchattenZero_realPart hT)).memAbsWeylClass
  have h2 := (memWeakSchattenZero_negPart (memWeakSchattenZero_realPart hT)).memAbsWeylClass
  have h3 := (memWeakSchattenZero_posPart (memWeakSchattenZero_imaginaryPart hT)).memAbsWeylClass
  have h4 := (memWeakSchattenZero_negPart (memWeakSchattenZero_imaginaryPart hT)).memAbsWeylClass
  refine ⟨⟨hT.memWeakSchatten, h1.1, h2.1, h3.1, h4.1⟩, ?_, ?_⟩
  · simp [weylPosLimit_def, h1.2, h3.2]
  · simp [weylNegLimit_def, h2.2, h4.2]

/-- Self-adjoint characterization of `MemWeylClass`: for `IsSelfAdjoint T`, `T ∈ 𝒲_{p,∞}` iff
`T ∈ 𝒮_{p,∞}` and both `T⁺` and `T⁻` belong to `|𝒲|_{p,∞}`. -/
theorem memWeylClass_of_isSelfAdjoint_iff {p : ℝ} {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    T.MemWeylClass p ↔
      T.MemWeakSchatten p ∧ (T⁺).MemAbsWeylClass p ∧ (T⁻).MemAbsWeylClass p := by
  rw [memWeylClass_def, hT.coe_realPart, hT.imaginaryPart]
  refine ⟨fun ⟨hw, hp, hn, _, _⟩ ↦ ⟨hw, hp, hn⟩, fun ⟨hw, hp, hn⟩ ↦ ⟨hw, hp, hn, ?_, ?_⟩⟩
  · simpa using (memWeakSchattenZero_zero hw.pos (E := E) (F := E)).memAbsWeylClass.1
  · simpa using (memWeakSchattenZero_zero hw.pos (E := E) (F := E)).memAbsWeylClass.1

/-- On a self-adjoint Weyl operator, `j^{1/p} λ_j^+(T) → (T.weylPosLimit p).re` and
`j^{1/p} λ_j^-(T) → (T.weylNegLimit p).re`. -/
theorem MemWeylClass.tendsto_posEigenvalue_and_negEigenvalue {p : ℝ} {T : E →L[ℂ] E}
    (hT_sa : IsSelfAdjoint T) (hT : T.MemWeylClass p) :
    T.weylPosLimit p = ((T⁺).weylAbsLimit p : ℂ) ∧
      T.weylNegLimit p = ((T⁻).weylAbsLimit p : ℂ) ∧
      Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 / p) * T.posEigenvalue j)
        atTop (𝓝 ((T⁺).weylAbsLimit p)) ∧
      Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (1 / p) * T.negEigenvalue j)
        atTop (𝓝 ((T⁻).weylAbsLimit p)) := by
  have hp := hT.pos
  have h0 : ((0 : E →L[ℂ] E)).weylAbsLimit p = 0 :=
    (memWeakSchattenZero_zero hp (E := E) (F := E)).memAbsWeylClass.2
  have hpos_eq : T.weylPosLimit p = ((T⁺).weylAbsLimit p : ℂ) := by
    simp [weylPosLimit_def, hT_sa.coe_realPart, hT_sa.imaginaryPart, h0]
  have hneg_eq : T.weylNegLimit p = ((T⁻).weylAbsLimit p : ℂ) := by
    simp [weylNegLimit_def, hT_sa.coe_realPart, hT_sa.imaginaryPart, h0]
  obtain ⟨_, hp_w, hn_w⟩ := (memWeylClass_of_isSelfAdjoint_iff hT_sa).mp hT
  exact ⟨hpos_eq, hneg_eq, hp_w.tendsto_rpow_mul_singularValue,
    hn_w.tendsto_rpow_mul_singularValue⟩

/-- On positive operators, `MemWeylClass` coincides with `MemAbsWeylClass`. -/
theorem memWeylClass_of_isPositive_iff {p : ℝ} {T : E →L[ℂ] E} (hT : T.IsPositive) :
    T.MemWeylClass p ↔ T.MemAbsWeylClass p := by
  have hnn : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  rw [memWeylClass_of_isSelfAdjoint_iff hT.isSelfAdjoint, (CFC.posPart_eq_self T).mpr hnn,
    (CFC.negPart_eq_zero_iff T hT.isSelfAdjoint).mpr hnn]
  refine ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨h.memWeakSchatten, h, ?_⟩⟩
  exact (memWeakSchattenZero_zero h.pos (E := E) (F := E)).memAbsWeylClass.1

/-- On positive operators, `weylPosLimit p T = weylAbsLimit p T` and `weylNegLimit p T = 0`. -/
theorem weylPosLimit_and_weylNegLimit_of_isPositive {p : ℝ} (hp : 0 < p) {T : E →L[ℂ] E}
    (hT : T.IsPositive) :
    T.weylPosLimit p = (T.weylAbsLimit p : ℂ) ∧ T.weylNegLimit p = 0 := by
  have hnn : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  have h0 : ((0 : E →L[ℂ] E)).weylAbsLimit p = 0 :=
    (memWeakSchattenZero_zero hp (E := E) (F := E)).memAbsWeylClass.2
  refine ⟨?_, ?_⟩
  · simp [weylPosLimit_def, hT.isSelfAdjoint.coe_realPart, hT.isSelfAdjoint.imaginaryPart,
      (CFC.posPart_eq_self T).mpr hnn, h0]
  · simp [weylNegLimit_def, hT.isSelfAdjoint.coe_realPart, hT.isSelfAdjoint.imaginaryPart,
      (CFC.negPart_eq_zero_iff T hT.isSelfAdjoint).mpr hnn, h0]

/-- `T ∈ |𝒲|_{p,∞}` iff its modulus `T.modulus` belongs to `𝒲_{p,∞}`. -/
theorem memAbsWeylClass_iff_modulus_memWeylClass (p : ℝ) (T : E →L[ℂ] E) :
    T.MemAbsWeylClass p ↔ T.modulus.MemWeylClass p := by
  rw [memWeylClass_of_isPositive_iff T.isPositive_modulus]
  simp [MemAbsWeylClass, memWeakSchatten_iff, limsupWeakSchatten_def, liminfWeakSchatten_def]

/-- Perturbation stability of positive Weyl operators under positive perturbations in
$\mathcal{S}_{p,\infty}^0$. -/
theorem MemWeylClass.add_memWeakSchattenZero_of_isPositive {p : ℝ} {T R : E →L[ℂ] E}
    (hT_pos : T.IsPositive) (hR_pos : R.IsPositive)
    (hT : T.MemWeylClass p) (hR : R.MemWeakSchattenZero p) :
    (T + R).MemWeylClass p ∧ (T + R).weylPosLimit p = T.weylPosLimit p := by
  have hTR_pos : (T + R).IsPositive := hT_pos.add hR_pos
  have hT_abs := (memWeylClass_of_isPositive_iff hT_pos).mp hT
  have hTR_abs := hT_abs.add_memWeakSchattenZero hR
  refine ⟨(memWeylClass_of_isPositive_iff hTR_pos).mpr hTR_abs, ?_⟩
  rw [(weylPosLimit_and_weylNegLimit_of_isPositive hT.pos hTR_pos).1,
    (weylPosLimit_and_weylNegLimit_of_isPositive hT.pos hT_pos).1,
    weylAbsLimit_add_of_memWeakSchattenZero T hR]

end SignedWeylClass

/-! ### Section 4: Spectral measurability, Dixmier measurability, and Connes' NC integral -/

section ConnesIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An operator `T : E →L[ℂ] E` is **spectrally measurable** if `T ∈ 𝒲_{1,∞}`. -/
def IsSpectrallyMeasurable (T : E →L[ℂ] E) : Prop := T.MemWeylClass 1

/-- Definitional unfolding of `IsSpectrallyMeasurable`. -/
theorem isSpectrallyMeasurable_def (T : E →L[ℂ] E) :
    T.IsSpectrallyMeasurable ↔ T.MemWeylClass 1 := by
  rw [IsSpectrallyMeasurable]

@[simp, grind =]
theorem isSpectrallyMeasurable_iff {T : E →L[ℂ] E} :
    T.IsSpectrallyMeasurable ↔ T.MemWeylClass 1 :=
  isSpectrallyMeasurable_def T

/-- An operator `T : E →L[ℂ] E` is **Connes measurable** if `T ∈ 𝒮_{1,∞}` and `T` is Dixmier
measurable (`Tr_ω(T)` is independent of the dilation-invariant generalized limit `ω`). -/
def IsConnesMeasurable (T : E →L[ℂ] E) : Prop :=
  T.MemWeakSchatten 1 ∧ TauCeti.IsDixmierMeasurable T

/-- Definitional unfolding of `IsConnesMeasurable`. -/
theorem isConnesMeasurable_def (T : E →L[ℂ] E) :
    T.IsConnesMeasurable ↔ T.MemWeakSchatten 1 ∧ TauCeti.IsDixmierMeasurable T := by
  rw [IsConnesMeasurable]

@[simp, grind =]
theorem isConnesMeasurable_iff {T : E →L[ℂ] E} :
    T.IsConnesMeasurable ↔ T.MemWeakSchatten 1 ∧ TauCeti.IsDixmierMeasurable T :=
  isConnesMeasurable_def T

/-- **Connes' noncommutative integral** `⨍ T` on `E →L[ℂ] E`: for any Connes-measurable operator
`T ∈ 𝒮_{1,∞}`, the common value of `complexDixmierTrace ω T` across all dilation-invariant
generalized limits `ω` (`0` outside the Connes-measurable locus). -/
def connesIntegral (T : E →L[ℂ] E) : ℂ :=
  @ite ℂ T.IsConnesMeasurable (Classical.propDecidable _)
    (TauCeti.complexDixmierTrace GeneralizedLimit.exists_isDilationInvariant.choose T) 0

/-- Definitional unfolding of `connesIntegral` via `GeneralizedLimit.exists_isDilationInvariant`. -/
theorem connesIntegral_def (T : E →L[ℂ] E) [Decidable T.IsConnesMeasurable] :
    T.connesIntegral = if T.IsConnesMeasurable then
      TauCeti.complexDixmierTrace GeneralizedLimit.exists_isDilationInvariant.choose T else 0 := by
  classical simp only [connesIntegral]; split_ifs <;> rfl

/-- Every Connes-measurable operator assigns the same value `connesIntegral T` to every
dilation-invariant Dixmier trace `complexDixmierTrace ω`. -/
theorem IsConnesMeasurable.complexDixmierTrace_eq_connesIntegral {T : E →L[ℂ] E}
    (hT : T.IsConnesMeasurable) {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant) :
    TauCeti.complexDixmierTrace ω T = T.connesIntegral := by
  classical
  simp only [connesIntegral, hT, ↓reduceIte]
  exact hT.2.complexDixmierTrace_eq hω GeneralizedLimit.exists_isDilationInvariant.choose_spec

/-- Every weak-trace-class operator `T ∈ 𝒮_{1,∞}` belongs to the logarithmic Dixmier ideal
`L^(1,∞)`. -/
theorem MemWeakSchatten.mem_logarithmic {T : E →L[ℂ] E} (hT : T.MemWeakSchatten 1) :
    T ∈ ((TauCeti.OperatorIdealFamily.logarithmic ℂ).operatorGauge E E).finiteSubmodule := by
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_logarithmic_iff_bddAbove]
  obtain ⟨B, hB⟩ := TauCeti.tendsto_kyFanLogMean_harmonicDiagonalCLM.bddAbove_range
  refine ⟨T.weakSchattenNorm 1 * max B 0, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hsv (j : ℕ) : (T.singularValue j : ℝ) ≤ T.weakSchattenNorm 1 * ((j : ℝ) + 1)⁻¹ := by
    have hle := ENNReal.toReal_mono hT.weakSchattenENorm_ne_top
      (T.mul_singularValue_le_weakSchattenENorm zero_lt_one j)
    rw [div_one, ENNReal.rpow_one, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.coe_toReal, ← weakSchattenNorm_def] at hle
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hdiv := (le_div_iff₀' hj_pos).mpr hle
    simpa [div_eq_mul_inv] using hdiv
  have hlog : 0 < Real.log ((N : ℝ) + 2) := Real.log_natCast_add_pos one_lt_two N
  have hsum : (T.kyFanGauge (N + 1) : ℝ) ≤
      T.weakSchattenNorm 1 * (TauCeti.harmonicDiagonalCLM.kyFanGauge (N + 1) : ℝ) := by
    rw [kyFanGauge_def, TauCeti.kyFanGauge_harmonicDiagonalCLM, NNReal.coe_sum, NNReal.coe_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa using hsv j
  calc T.kyFanLogMean N
      = (T.kyFanGauge (N + 1) : ℝ) / Real.log ((N : ℝ) + 2) := T.kyFanLogMean_def N
    _ ≤ (T.weakSchattenNorm 1 * (TauCeti.harmonicDiagonalCLM.kyFanGauge (N + 1) : ℝ)) /
          Real.log ((N : ℝ) + 2) := div_le_div_of_nonneg_right hsum hlog.le
    _ = T.weakSchattenNorm 1 * TauCeti.harmonicDiagonalCLM.kyFanLogMean N := by
          rw [mul_div_assoc, TauCeti.harmonicDiagonalCLM.kyFanLogMean_def]
    _ ≤ T.weakSchattenNorm 1 * max B 0 :=
          mul_le_mul_of_nonneg_left ((hB ⟨N, rfl⟩).trans (le_max_left B 0))
            (T.weakSchattenNorm_nonneg 1)

omit [CompleteSpace E] in
/-- **Logarithmic Cesàro Abelian theorem for $|\mathcal{W}|_{1,\infty}$**: if `T ∈ |𝒲|_{1,∞}`,
then `T.kyFanLogMean N → T.weylAbsLimit 1` as `N → ∞`. -/
theorem MemAbsWeylClass.tendsto_kyFanLogMean {T : E →L[ℂ] E} (hT : T.MemAbsWeylClass 1) :
    Tendsto T.kyFanLogMean atTop (𝓝 (T.weylAbsLimit 1)) := by
  set L := T.weylAbsLimit 1
  have hlim : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1) * (T.singularValue j : ℝ)) atTop (𝓝 L) := by
    simpa using hT.tendsto_succ_rpow_mul_singularValue
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity)
  set C : ℝ := ∑ j ∈ Finset.range J, |(T.singularValue j : ℝ) - L * ((j : ℝ) + 1)⁻¹|
  have hharm := TauCeti.tendsto_kyFanLogMean_harmonicDiagonalCLM
  have hC_zero : Tendsto (fun N : ℕ ↦ C / Real.log ((N : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (Real.tendsto_log_natCast_add_atTop 2).inv_tendsto_atTop.const_mul C
  have hL_harm : Tendsto (fun N : ℕ ↦ |L| * |TauCeti.harmonicDiagonalCLM.kyFanLogMean N - 1|)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ |TauCeti.harmonicDiagonalCLM.kyFanLogMean N - 1|)
        atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hharm)
    simpa using h0.const_mul |L|
  have hev := ((eventually_ge_atTop J).and
    ((hC_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).and
      ((hharm.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))).and
        (hL_harm.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hJN, hC_lt, hharm_lt, hLh_lt⟩ := hN₀ N hN
  have hlog : 0 < Real.log ((N : ℝ) + 2) := Real.log_natCast_add_pos one_lt_two N
  have hdiff_sum : |(T.kyFanGauge (N + 1) : ℝ) -
      L * (TauCeti.harmonicDiagonalCLM.kyFanGauge (N + 1) : ℝ)| ≤
      C + (ε / 3) * (TauCeti.harmonicDiagonalCLM.kyFanGauge (N + 1) : ℝ) := by
    rw [kyFanGauge_def, TauCeti.kyFanGauge_harmonicDiagonalCLM, NNReal.coe_sum, NNReal.coe_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : Finset.range J ⊆ Finset.range (N + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_sdiff hsub, add_comm]
    refine add_le_add le_rfl ?_
    calc ∑ j ∈ Finset.range (N + 1) \ Finset.range J,
          |(T.singularValue j : ℝ) - L * (((j : ℝ≥0) + 1)⁻¹ : ℝ≥0)|
        ≤ ∑ j ∈ Finset.range (N + 1) \ Finset.range J,
            (ε / 3) * (((j : ℝ≥0) + 1)⁻¹ : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjJ : J ≤ j := by
            simpa [Finset.mem_range] using (Finset.mem_sdiff.mp hj).2
          have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have h1 : |((j : ℝ) + 1) * (T.singularValue j : ℝ) - L| ≤ ε / 3 := by
            simpa only [Real.dist_eq] using (hJ j hjJ).le
          have h2 : |(T.singularValue j : ℝ) - L * ((j : ℝ) + 1)⁻¹| =
              |((j : ℝ) + 1) * (T.singularValue j : ℝ) - L| * ((j : ℝ) + 1)⁻¹ := by
            have hfac : (T.singularValue j : ℝ) - L * ((j : ℝ) + 1)⁻¹ =
                (((j : ℝ) + 1) * (T.singularValue j : ℝ) - L) * ((j : ℝ) + 1)⁻¹ := by
              field_simp [hj_pos.ne']
            rw [hfac, abs_mul, abs_of_pos (inv_pos.mpr hj_pos)]
          have hmul : |(T.singularValue j : ℝ) - L * ((j : ℝ) + 1)⁻¹| ≤
              (ε / 3) * ((j : ℝ) + 1)⁻¹ := by
            rw [h2]
            exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hj_pos.le)
          simpa using hmul
      _ ≤ ∑ j ∈ Finset.range (N + 1), (ε / 3) * (((j : ℝ≥0) + 1)⁻¹ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun _ _ _ ↦ by positivity
      _ = (ε / 3) * ∑ j ∈ Finset.range (N + 1), (((j : ℝ≥0) + 1)⁻¹ : ℝ) :=
          (Finset.mul_sum _ _ _).symm
  have hquot : |T.kyFanLogMean N - L * TauCeti.harmonicDiagonalCLM.kyFanLogMean N| ≤
      C / Real.log ((N : ℝ) + 2) + (ε / 3) * TauCeti.harmonicDiagonalCLM.kyFanLogMean N := by
    calc |T.kyFanLogMean N - L * TauCeti.harmonicDiagonalCLM.kyFanLogMean N|
        = |(T.kyFanGauge (N + 1) : ℝ) -
            L * (TauCeti.harmonicDiagonalCLM.kyFanGauge (N + 1) : ℝ)| /
              Real.log ((N : ℝ) + 2) := by
          rw [T.kyFanLogMean_def, TauCeti.harmonicDiagonalCLM.kyFanLogMean_def,
            ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hlog]
      _ ≤ (C + (ε / 3) * (TauCeti.harmonicDiagonalCLM.kyFanGauge (N + 1) : ℝ)) /
            Real.log ((N : ℝ) + 2) := div_le_div_of_nonneg_right hdiff_sum hlog.le
      _ = C / Real.log ((N : ℝ) + 2) + (ε / 3) * TauCeti.harmonicDiagonalCLM.kyFanLogMean N := by
          rw [add_div, mul_div_assoc, TauCeti.harmonicDiagonalCLM.kyFanLogMean_def]
  rw [Real.dist_eq]
  calc |T.kyFanLogMean N - L|
      = |(T.kyFanLogMean N - L * TauCeti.harmonicDiagonalCLM.kyFanLogMean N) +
          L * (TauCeti.harmonicDiagonalCLM.kyFanLogMean N - 1)| := by ring_nf
    _ ≤ |T.kyFanLogMean N - L * TauCeti.harmonicDiagonalCLM.kyFanLogMean N| +
          |L| * |TauCeti.harmonicDiagonalCLM.kyFanLogMean N - 1| := by
          simpa only [abs_mul] using abs_add_le
            (T.kyFanLogMean N - L * TauCeti.harmonicDiagonalCLM.kyFanLogMean N)
            (L * (TauCeti.harmonicDiagonalCLM.kyFanLogMean N - 1))
    _ ≤ (C / Real.log ((N : ℝ) + 2) + (ε / 3) * TauCeti.harmonicDiagonalCLM.kyFanLogMean N) +
          |L| * |TauCeti.harmonicDiagonalCLM.kyFanLogMean N - 1| := add_le_add hquot le_rfl
    _ < (ε / 6 + (ε / 3) * (3 / 2)) + ε / 6 := by nlinarith
    _ < ε := by linarith

/-- Every operator in $\mathcal{S}_{1,\infty}^0$ is Connes measurable with `connesIntegral = 0`. -/
theorem MemWeakSchattenZero.isConnesMeasurable_and_connesIntegral_eq_zero {T : E →L[ℂ] E}
    (hT : T.MemWeakSchattenZero 1) :
    T.IsConnesMeasurable ∧ T.connesIntegral = 0 := by
  obtain ⟨habs, hlim0⟩ := hT.memAbsWeylClass
  have hlog0 : Tendsto T.kyFanLogMean atTop (𝓝 0) := by
    simpa [hlim0] using habs.tendsto_kyFanLogMean
  have hcm : T.IsConnesMeasurable :=
    ⟨hT.memWeakSchatten, TauCeti.isDixmierMeasurable_of_tendsto_kyFanLogMean_zero hlog0⟩
  refine ⟨hcm, ?_⟩
  rw [← hcm.complexDixmierTrace_eq_connesIntegral
    GeneralizedLimit.exists_isDilationInvariant.choose_spec]
  exact TauCeti.complexDixmierTrace_eq_zero_of_tendsto_kyFanLogMean_zero _ hlog0

/-- **Spectral measurability implies Connes measurability**: every `T ∈ 𝒲_{1,∞}` is Connes
measurable (`IsConnesMeasurable T`). -/
theorem IsSpectrallyMeasurable.isConnesMeasurable {T : E →L[ℂ] E}
    (hT : T.IsSpectrallyMeasurable) : T.IsConnesMeasurable := by
  obtain ⟨hw, h1, h2, h3, h4⟩ := hT
  refine ⟨hw, TauCeti.isDixmierMeasurable_of_parts ?_ ?_ ?_ ?_⟩
  · exact TauCeti.isDixmierMeasurable_of_isPositive_of_tendsto_kyFanLogMean
      (nonneg_iff_isPositive.mp (CFC.posPart_nonneg _)) h1.tendsto_kyFanLogMean
  · exact TauCeti.isDixmierMeasurable_of_isPositive_of_tendsto_kyFanLogMean
      (nonneg_iff_isPositive.mp (CFC.negPart_nonneg _)) h2.tendsto_kyFanLogMean
  · exact TauCeti.isDixmierMeasurable_of_isPositive_of_tendsto_kyFanLogMean
      (nonneg_iff_isPositive.mp (CFC.posPart_nonneg _)) h3.tendsto_kyFanLogMean
  · exact TauCeti.isDixmierMeasurable_of_isPositive_of_tendsto_kyFanLogMean
      (nonneg_iff_isPositive.mp (CFC.negPart_nonneg _)) h4.tendsto_kyFanLogMean

/-- **Connes' integral of a spectrally measurable operator**: for `T ∈ 𝒲_{1,∞}`,
`⨍ T = Λ_1^+(T) - Λ_1^-(T)`. -/
theorem IsSpectrallyMeasurable.connesIntegral_eq {T : E →L[ℂ] E}
    (hT : T.IsSpectrallyMeasurable) :
    T.connesIntegral = T.weylPosLimit 1 - T.weylNegLimit 1 := by
  have hcm := hT.isConnesMeasurable
  obtain ⟨hw, h1, h2, h3, h4⟩ := hT
  set ω := GeneralizedLimit.exists_isDilationInvariant.choose
  have hω := GeneralizedLimit.exists_isDilationInvariant.choose_spec
  rw [← hcm.complexDixmierTrace_eq_connesIntegral hω,
    TauCeti.complexDixmierTrace_of_mem ω hw.mem_logarithmic,
    TauCeti.dixmierTrace_eq_of_tendsto ω h1.tendsto_kyFanLogMean,
    TauCeti.dixmierTrace_eq_of_tendsto ω h2.tendsto_kyFanLogMean,
    TauCeti.dixmierTrace_eq_of_tendsto ω h3.tendsto_kyFanLogMean,
    TauCeti.dixmierTrace_eq_of_tendsto ω h4.tendsto_kyFanLogMean,
    weylPosLimit_def, weylNegLimit_def]
  push_cast
  ring

/-- **Connes' integral of the modulus of `T ∈ |𝒲|_{1,∞}`**: `T.modulus` is spectrally measurable
and `⨍ |T| = T.weylAbsLimit 1 = lim_{j → ∞} j a_j(T)`. -/
theorem MemAbsWeylClass.connesIntegral_modulus_eq {T : E →L[ℂ] E}
    (hT : T.MemAbsWeylClass 1) :
    T.modulus.IsSpectrallyMeasurable ∧ T.modulus.connesIntegral = (T.weylAbsLimit 1 : ℂ) := by
  have hm : T.modulus.IsSpectrallyMeasurable :=
    (memAbsWeylClass_iff_modulus_memWeylClass 1 T).mp hT
  refine ⟨hm, ?_⟩
  rw [hm.connesIntegral_eq]
  obtain ⟨hp, hn⟩ := weylPosLimit_and_weylNegLimit_of_isPositive zero_lt_one T.isPositive_modulus
  rw [hp, hn, sub_zero, weylAbsLimit_def, limsupWeakSchatten_def, limsupWeakSchattenENorm_modulus,
    ← limsupWeakSchatten_def, ← weylAbsLimit_def]

/-- Positive witness on `ℓ²(ℕ, ℂ)`: `TauCeti.harmonicDiagonalCLM` is spectrally measurable. -/
theorem isSpectrallyMeasurable_harmonicDiagonalCLM :
    TauCeti.harmonicDiagonalCLM.IsSpectrallyMeasurable := by
  rw [isSpectrallyMeasurable_iff,
    memWeylClass_of_isPositive_iff TauCeti.isPositive_harmonicDiagonalCLM]
  refine (memAbsWeylClass_of_tendsto_succ zero_lt_one (L := 1) ?_).1
  refine tendsto_const_nhds.congr fun j ↦ ?_
  have hdiff := TauCeti.harmonicDiagonalCLM.kyFanGauge_succ j
  rw [TauCeti.kyFanGauge_harmonicDiagonalCLM, Finset.sum_range_succ,
    ← TauCeti.kyFanGauge_harmonicDiagonalCLM] at hdiff
  have hsv : (TauCeti.harmonicDiagonalCLM.singularValue j : ℝ) = ((j : ℝ) + 1)⁻¹ :=
    congrArg NNReal.toReal (add_left_cancel hdiff.symm)
  rw [div_one, Real.rpow_one, hsv]
  have hj_pos : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  push_cast at hj_pos ⊢
  exact (mul_inv_cancel₀ hj_pos).symm

/-- Connes' noncommutative integral assigns value `1` to `TauCeti.harmonicDiagonalCLM`. -/
@[simp]
theorem connesIntegral_harmonicDiagonalCLM :
    TauCeti.harmonicDiagonalCLM.connesIntegral = 1 := by
  have hcm := isSpectrallyMeasurable_harmonicDiagonalCLM.isConnesMeasurable
  rw [← hcm.complexDixmierTrace_eq_connesIntegral
    GeneralizedLimit.exists_isDilationInvariant.choose_spec,
    TauCeti.complexDixmierTrace_harmonicDiagonalCLM]

end ConnesIntegral

end ContinuousLinearMap
