/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RotationalWaterWaves.SolitaryWaveMaps
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Parameter-Only Contraction Bounds and Denominator Estimates

This module defines the parameter-only contraction constants, ball radii, and smallness threshold
used for the coupled KdV--strip fixed-point operator constructed in `SolitaryWaveMaps.lean`, and
establishes uniform norm and Lipschitz estimates for the amplitudes, gradient fields, and
Neumann-series denominator operators on `solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv`.

## Main declarations

- `WaterWave.GwBounds`: parameter-only uniform contraction constants depending solely on the
  near-critical laminar and eigenpair bounds `(m₀, M₀, Mω, cφ, Cφ, m₁, M₁, k₁, K₁)` (and
  independent of `s`, `λ`, and `φ`), including the ball radii `Rv`, `Cb` and smallness threshold
  `lamFp`.
- `WaterWave.StripBackground.bounds`: extracts the `GwBounds` structure from a `StripBackground`.
- `WaterWave.StripBackground.norm_u_le` and `WaterWave.StripBackground.norm_u_sub_le`: uniform
  norm and Lipschitz bounds on the gradient fields `up0`, `up34`, `uX0`, `uX34`.
- `WaterWave.StripBackground.norm_divDenom_le`, `WaterWave.StripBackground.norm_divDenom_sub_le`,
  `WaterWave.StripBackground.norm_divDenomSq_le`, and
  `WaterWave.StripBackground.norm_divDenomSq_sub_le`: uniform norm and Lipschitz estimates for
  division by the perturbed denominator and its square on `solitaryBall`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology ContinuousLinearMap
open scoped ComplexConjugate Real NNReal
open PaperLib.Analysis.RotationalWaterWaves

namespace WaterWave

/-! ### Universal and Parameter-Only Contraction Constants -/

section ContractionConstants

/-- Universal weighted-Fourier norm bound for `kdvSechSqW` and its derivatives at `σ = 0, 3/4`. -/
noncomputable def gwKdvBaseConst : ℝ :=
  1 + ‖kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 3‖ +
    ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3‖ +
    (2 * Real.pi) * ‖kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4‖ +
    (2 * Real.pi) * ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4‖ +
    (3 / 4) * ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3‖

/-- Universal weight-interpolation norm bound `1 + ‖sech((3/4) X)‖_{W_3}`. -/
noncomputable def gwInterpConst : ℝ :=
  1 + ‖weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 3‖

lemma one_le_gwKdvBaseConst : 1 ≤ gwKdvBaseConst := by
  unfold gwKdvBaseConst
  have h1 := norm_nonneg (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 3)
  have h2 := norm_nonneg (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3)
  have h3 := norm_nonneg (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4)
  have h4 := norm_nonneg (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4)
  have hpi := Real.pi_pos.le
  nlinarith

lemma gwKdvBaseConst_pos : 0 < gwKdvBaseConst :=
  zero_lt_one.trans_le one_le_gwKdvBaseConst

lemma one_le_gwInterpConst : 1 ≤ gwInterpConst := by
  unfold gwInterpConst
  linarith [norm_nonneg (weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 3)]

lemma gwInterpConst_pos : 0 < gwInterpConst :=
  zero_lt_one.trans_le one_le_gwInterpConst

/-- Parameter-only uniform near-critical bounds `(m₀, M₀, Mω, cφ, Cφ, m₁, M₁, k₁, K₁)` from which
all contraction ball radii and smallness thresholds are computed independently of `s, λ, φ`. -/
structure GwBounds where
  /-- Uniform positive lower bound on the laminar derivative profile $a(p) = H'(p; s)$. -/
  m₀ : ℝ
  /-- Uniform upper bound on the laminar derivative profile $a(p) = H'(p; s)$. -/
  M₀ : ℝ
  /-- Uniform $C^1([0, 1])$ bound on the vorticity profile $\omega$. -/
  Mω : ℝ
  /-- Uniform positive lower bound for $\varphi(p)/p$ and $\varphi'(p)$ on $[0, 1]$. -/
  cφ : ℝ
  /-- Uniform $C^2([0, 1])$ upper bound on the principal eigenfunction $\varphi$. -/
  Cφ : ℝ
  /-- Uniform positive lower bound on the kinetic normalization integral $M_1$. -/
  m₁ : ℝ
  /-- Uniform upper bound on the kinetic normalization integral $M_1$. -/
  M₁ : ℝ
  /-- Uniform positive lower bound on the KdV nonlinearity integral $K_1$. -/
  k₁ : ℝ
  /-- Uniform upper bound on the KdV nonlinearity integral $K_1$. -/
  K₁ : ℝ
  hm₀ : 0 < m₀
  hM₀ : m₀ ≤ M₀
  hMω : 0 ≤ Mω
  hcφ : 0 < cφ
  hCφ : cφ ≤ Cφ
  hm₁ : 0 < m₁
  hM₁ : m₁ ≤ M₁
  hk₁ : 0 < k₁
  hK₁ : k₁ ≤ K₁

namespace GwBounds

variable (P : GwBounds)

lemma hM₀_pos : 0 < P.M₀ := P.hm₀.trans_le P.hM₀

lemma hCφ_pos : 0 < P.Cφ := P.hcφ.trans_le P.hCφ

lemma hM₁_pos : 0 < P.M₁ := P.hm₁.trans_le P.hM₁

lemma hK₁_pos : 0 < P.K₁ := P.hk₁.trans_le P.hK₁

/-- Uniform 1D strip resolvent constant. -/
noncomputable def Cres : ℝ := stripResolventConst P.m₀ P.M₀ P.Mω P.cφ P.Cφ P.m₁

/-- Uniform flux resolvent constant. -/
noncomputable def Cflux : ℝ := max (2 * P.M₀ ^ 3 * (P.Cres + 1)) (4 * Real.pi * P.Cres)

lemma hCres_pos : 0 < P.Cres :=
  stripResolventConst_pos P.hm₀ P.hM₀_pos P.hcφ P.hCφ P.hm₁

lemma hCflux_pos : 0 < P.Cflux :=
  lt_of_lt_of_le (mul_pos (mul_pos (by positivity) Real.pi_pos) P.hCres_pos) (le_max_right _ _)

/-- Uniform `W_3` bound on leading KdV profiles `A₀, A₀'`. -/
noncomputable def MA0 : ℝ := (P.M₁ / P.k₁) * gwKdvBaseConst

/-- Uniform `W_3` bound on total KdV amplitudes `A, A'`. -/
noncomputable def Mamp : ℝ := P.MA0 + 10

/-- Uniform `W_3` bound on gradient fields `U_p, U_X` (independent of `Rv, Cb`). -/
noncomputable def MU : ℝ := P.Cφ * P.Mamp + 2 * gwInterpConst

/-- Inner polynomial norm bound for `nlNtilde`. -/
noncomputable def MNInner : ℝ :=
  3 * (P.m₀ ^ 2)⁻¹ * P.MU ^ 2 + 2 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 3 + P.MU ^ 2

/-- Uniform `W_3` bound on `nlNtilde` and `nlN1`. -/
noncomputable def MN : ℝ := 2 * (P.m₀ ^ 2)⁻¹ * P.MNInner

/-- Uniform `W_3` bound on `nlMtilde` and `nlM2`. -/
noncomputable def MM : ℝ := 2 * (P.m₀ ^ 2)⁻¹ * P.MU ^ 2

/-- Invariant ball radius for the strip flux components `(V_p, λ V_X)`. -/
noncomputable def Rv : ℝ := max 1 (P.Cflux * (P.MN + P.MM))

/-- Inner polynomial norm bound for `nlNrem`. -/
noncomputable def MNremInner : ℝ :=
  4 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 3 + 3 * (P.m₀ ^ 4)⁻¹ * P.MU ^ 4 + P.MU ^ 2

/-- Uniform `W_3` bound on `nlNrem`. -/
noncomputable def MNrem : ℝ := 2 * (P.m₀ ^ 2)⁻¹ * P.MNremInner

/-- Uniform `W_3` bound on `nlQuadRem`. -/
noncomputable def MQuad : ℝ := P.Cφ * (P.m₀ ^ 4)⁻¹ * (2 * P.Cφ * P.Mamp * P.Rv + P.Rv ^ 2)

/-- Uniform `W_2` bound on `nlRKdVScaled`. -/
noncomputable def MR : ℝ :=
  (3 / 2) * P.K₁ + P.Cφ * P.MNrem + (3 / 2) * P.MQuad + 10 * P.Cφ * P.MM

/-- Invariant ball radius multiplier for `b` (ball radius `Rb = Cb * λ`). -/
noncomputable def Cb : ℝ := max 1 (2 * kdvGreenConst * P.m₁⁻¹ * P.MR)

/-- Scaled Lipschitz constant for `up, uX` (multiplies `λ * ‖x - y‖`). -/
noncomputable def LU : ℝ := 10 * P.Cφ + 2 * gwInterpConst

/-- Scaled Lipschitz constant for `nlN1` (multiplies `λ * ‖x - y‖`). -/
noncomputable def LN : ℝ :=
  (2 * (P.m₀ ^ 2)⁻¹ * (6 * (P.m₀ ^ 2)⁻¹ * P.MU + 6 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 2 + 2 * P.MU) +
    8 * (P.m₀ ^ 3)⁻¹ * P.MNInner) * P.LU

/-- Scaled Lipschitz constant for `nlMtilde` and `nlM2` (multiplies `λ * ‖x - y‖`). -/
noncomputable def LM : ℝ :=
  (4 * (P.m₀ ^ 2)⁻¹ * P.MU + 4 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 2) * P.LU

/-- Lipschitz constant for `nlNrem`. -/
noncomputable def LNrem : ℝ :=
  (2 * (P.m₀ ^ 2)⁻¹ * (12 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 2 + 12 * (P.m₀ ^ 4)⁻¹ * P.MU ^ 3 + 2 * P.MU) +
    8 * (P.m₀ ^ 3)⁻¹ * P.MNremInner) * P.LU

/-- Lipschitz constant for `nlQuadRem`. -/
noncomputable def LQuad : ℝ :=
  P.Cφ * (P.m₀ ^ 4)⁻¹ * (2 * P.Cφ * (P.Mamp + P.Rv) + 2 * P.Rv)

/-- Lipschitz constant for `nlRKdVScaled`. -/
noncomputable def LR : ℝ :=
  3 * P.K₁ + P.Cφ * P.LNrem + (3 / 2) * P.LQuad + 10 * P.Cφ * P.LM

/-- Combined contraction Lipschitz constant (multiplies `λ * ‖x - y‖`). -/
noncomputable def Ltot : ℝ :=
  max (P.Cflux * (P.LN + P.LM)) (2 * kdvGreenConst * P.m₁⁻¹ * P.LR)

/-- Uniform smallness threshold on `λ` guaranteeing self-mapping and `1/2`-contraction. -/
noncomputable def lamFp : ℝ :=
  min (1 / 2) <| min P.Cb⁻¹ <| min P.Rv⁻¹ <|
    min (1 / (2 * P.m₀⁻¹ * P.MU + 1)) (1 / (2 * P.Ltot + 1))

lemma hMA0_pos : 0 < P.MA0 :=
  mul_pos (div_pos P.hM₁_pos P.hk₁) gwKdvBaseConst_pos

lemma hMamp_pos : 0 < P.Mamp := by unfold Mamp; linarith [P.hMA0_pos]

lemma hMU_pos : 0 < P.MU := by
  unfold MU; nlinarith [P.hCφ_pos, P.hMamp_pos, gwInterpConst_pos]

lemma hMNInner_pos : 0 < P.MNInner := by
  unfold MNInner
  have hm := P.hm₀; have hU := P.hMU_pos
  positivity

lemma hMN_pos : 0 < P.MN := by
  unfold MN; have hm := P.hm₀; have hI := P.hMNInner_pos; positivity

lemma hMM_pos : 0 < P.MM := by
  unfold MM; have hm := P.hm₀; have hU := P.hMU_pos; positivity

lemma one_le_Rv : 1 ≤ P.Rv := le_max_left _ _

lemma hRv_pos : 0 < P.Rv := zero_lt_one.trans_le P.one_le_Rv

lemma hMNremInner_pos : 0 < P.MNremInner := by
  unfold MNremInner; have hm := P.hm₀; have hU := P.hMU_pos; positivity

lemma hMNrem_pos : 0 < P.MNrem := by
  unfold MNrem; have hm := P.hm₀; have hI := P.hMNremInner_pos; positivity

lemma hMQuad_pos : 0 < P.MQuad := by
  unfold MQuad
  have hm := P.hm₀; have hc := P.hCφ_pos; have ha := P.hMamp_pos; have hr := P.hRv_pos
  positivity

lemma hMR_pos : 0 < P.MR := by
  unfold MR
  have hk := P.hK₁_pos; have hc := P.hCφ_pos; have hn := P.hMNrem_pos
  have hq := P.hMQuad_pos; have hm := P.hMM_pos
  positivity

lemma one_le_Cb : 1 ≤ P.Cb := le_max_left _ _

lemma hCb_pos : 0 < P.Cb := zero_lt_one.trans_le P.one_le_Cb

lemma hLU_pos : 0 < P.LU := by
  unfold LU; have hc := P.hCφ_pos; have hi := gwInterpConst_pos; positivity

lemma hLN_pos : 0 < P.LN := by
  unfold LN
  have hm := P.hm₀; have hU := P.hMU_pos; have hI := P.hMNInner_pos; have hL := P.hLU_pos
  positivity

lemma hLM_pos : 0 < P.LM := by
  unfold LM; have hm := P.hm₀; have hU := P.hMU_pos; have hL := P.hLU_pos; positivity

lemma hLNrem_pos : 0 < P.LNrem := by
  unfold LNrem
  have hm := P.hm₀; have hU := P.hMU_pos; have hI := P.hMNremInner_pos; have hL := P.hLU_pos
  positivity

lemma hLQuad_pos : 0 < P.LQuad := by
  unfold LQuad
  have hm := P.hm₀; have hc := P.hCφ_pos; have ha := P.hMamp_pos; have hr := P.hRv_pos
  positivity

lemma hLR_pos : 0 < P.LR := by
  unfold LR
  have hk := P.hK₁_pos; have hc := P.hCφ_pos; have hn := P.hLNrem_pos
  have hq := P.hLQuad_pos; have hm := P.hLM_pos
  positivity

lemma hLtot_pos : 0 < P.Ltot :=
  lt_of_lt_of_le (mul_pos P.hCflux_pos (add_pos P.hLN_pos P.hLM_pos)) (le_max_left _ _)

lemma lamFp_pos : 0 < P.lamFp := by
  unfold lamFp
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  have h2 : 0 < P.Cb⁻¹ := inv_pos.mpr P.hCb_pos
  have h3 : 0 < P.Rv⁻¹ := inv_pos.mpr P.hRv_pos
  have h4 : 0 < 1 / (2 * P.m₀⁻¹ * P.MU + 1) := by
    have hm := P.hm₀; have hU := P.hMU_pos; positivity
  have h5 : 0 < 1 / (2 * P.Ltot + 1) := by
    have hL := P.hLtot_pos; positivity
  exact lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 h5)))

lemma Cres_def : P.Cres = stripResolventConst P.m₀ P.M₀ P.Mω P.cφ P.Cφ P.m₁ := by rfl

lemma Cflux_def : P.Cflux = max (2 * P.M₀ ^ 3 * (P.Cres + 1)) (4 * Real.pi * P.Cres) := by rfl

lemma MA0_def : P.MA0 = (P.M₁ / P.k₁) * gwKdvBaseConst := by rfl

lemma Mamp_def : P.Mamp = P.MA0 + 10 := by rfl

lemma MU_def : P.MU = P.Cφ * P.Mamp + 2 * gwInterpConst := by rfl

lemma MNInner_def : P.MNInner =
    3 * (P.m₀ ^ 2)⁻¹ * P.MU ^ 2 + 2 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 3 + P.MU ^ 2 := by rfl

lemma MN_def : P.MN = 2 * (P.m₀ ^ 2)⁻¹ * P.MNInner := by rfl

lemma MM_def : P.MM = 2 * (P.m₀ ^ 2)⁻¹ * P.MU ^ 2 := by rfl

lemma Rv_def : P.Rv = max 1 (P.Cflux * (P.MN + P.MM)) := by rfl

lemma MNremInner_def : P.MNremInner =
    4 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 3 + 3 * (P.m₀ ^ 4)⁻¹ * P.MU ^ 4 + P.MU ^ 2 := by rfl

lemma MNrem_def : P.MNrem = 2 * (P.m₀ ^ 2)⁻¹ * P.MNremInner := by rfl

lemma MQuad_def : P.MQuad =
    P.Cφ * (P.m₀ ^ 4)⁻¹ * (2 * P.Cφ * P.Mamp * P.Rv + P.Rv ^ 2) := by rfl

lemma MR_def : P.MR =
    (3 / 2) * P.K₁ + P.Cφ * P.MNrem + (3 / 2) * P.MQuad + 10 * P.Cφ * P.MM := by rfl

lemma Cb_def : P.Cb = max 1 (2 * kdvGreenConst * P.m₁⁻¹ * P.MR) := by rfl

lemma LU_def : P.LU = 10 * P.Cφ + 2 * gwInterpConst := by rfl

lemma LN_def : P.LN =
    (2 * (P.m₀ ^ 2)⁻¹ * (6 * (P.m₀ ^ 2)⁻¹ * P.MU + 6 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 2 + 2 * P.MU) +
      8 * (P.m₀ ^ 3)⁻¹ * P.MNInner) * P.LU := by rfl

lemma LM_def : P.LM = (4 * (P.m₀ ^ 2)⁻¹ * P.MU + 4 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 2) * P.LU := by rfl

lemma LNrem_def : P.LNrem =
    (2 * (P.m₀ ^ 2)⁻¹ * (12 * (P.m₀ ^ 3)⁻¹ * P.MU ^ 2 + 12 * (P.m₀ ^ 4)⁻¹ * P.MU ^ 3 + 2 * P.MU) +
      8 * (P.m₀ ^ 3)⁻¹ * P.MNremInner) * P.LU := by rfl

lemma LQuad_def : P.LQuad =
    P.Cφ * (P.m₀ ^ 4)⁻¹ * (2 * P.Cφ * (P.Mamp + P.Rv) + 2 * P.Rv) := by rfl

lemma LR_def : P.LR =
    3 * P.K₁ + P.Cφ * P.LNrem + (3 / 2) * P.LQuad + 10 * P.Cφ * P.LM := by rfl

lemma Ltot_def : P.Ltot =
    max (P.Cflux * (P.LN + P.LM)) (2 * kdvGreenConst * P.m₁⁻¹ * P.LR) := by rfl

lemma lamFp_def : P.lamFp =
    min (1 / 2) (min P.Cb⁻¹ (min P.Rv⁻¹
      (min (1 / (2 * P.m₀⁻¹ * P.MU + 1)) (1 / (2 * P.Ltot + 1))))) := by rfl

end GwBounds

end ContractionConstants

/-! ### Elementary Norm and Difference Helpers -/

section Helpers

private lemma two_pi_add_three_fourths_le_ten : 2 * Real.pi + 3 / 4 ≤ 10 := by
  linarith [Real.pi_lt_d2]

private lemma two_pi_le_ten : 2 * Real.pi ≤ 10 := by
  linarith [Real.pi_lt_d2]

lemma norm_mulLeft_le {m : ℕ} (c : StripSlice) (f : WeightedFourier StripSlice m) :
    ‖wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice c) f‖ ≤ ‖c‖ * ‖f‖ :=
  (norm_wfMapCLM_le _ f).trans
    (mul_le_mul_of_nonneg_right (opNorm_mul_apply_le ℂ StripSlice c) (norm_nonneg f))

lemma norm_wfMul_pair_sub_le {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} {f₁ f₂ g₁ g₂ : WeightedFourier R m} {M D : ℝ}
    (hf₁ : ‖f₁‖ ≤ M) (hg₂ : ‖g₂‖ ≤ M) (hdf : ‖f₁ - f₂‖ ≤ D) (hdg : ‖g₁ - g₂‖ ≤ D) :
    ‖wfMul f₁ g₁ - wfMul f₂ g₂‖ ≤ 2 * M * D := by
  have hM : 0 ≤ M := (norm_nonneg f₁).trans hf₁
  have hD : 0 ≤ D := (norm_nonneg (f₁ - f₂)).trans hdf
  calc ‖wfMul f₁ g₁ - wfMul f₂ g₂‖
      ≤ ‖f₁‖ * ‖g₁ - g₂‖ + ‖f₁ - f₂‖ * ‖g₂‖ := norm_wfMul_sub_le f₁ f₂ g₁ g₂
    _ ≤ M * D + D * M := add_le_add (mul_le_mul hf₁ hdg (norm_nonneg _) hM)
          (mul_le_mul hdf hg₂ (norm_nonneg _) hD)
    _ = 2 * M * D := by ring

lemma norm_wfMul_triple_sub_le {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} {a₁ a₂ b₁ b₂ : WeightedFourier R m} {M D : ℝ}
    (ha₁ : ‖a₁‖ ≤ M) (hb₁ : ‖b₁‖ ≤ M) (hb₂ : ‖b₂‖ ≤ M)
    (hda : ‖a₁ - a₂‖ ≤ D) (hdb : ‖b₁ - b₂‖ ≤ D) :
    ‖wfMul a₁ (wfMul b₁ b₁) - wfMul a₂ (wfMul b₂ b₂)‖ ≤ 3 * M ^ 2 * D := by
  have hM : 0 ≤ M := (norm_nonneg a₁).trans ha₁
  have hD : 0 ≤ D := (norm_nonneg (a₁ - a₂)).trans hda
  have hsq2 : ‖wfMul b₂ b₂‖ ≤ M ^ 2 :=
    (norm_wfMul_le b₂ b₂).trans (by
      simpa only [sq] using mul_le_mul hb₂ hb₂ (norm_nonneg b₂) hM)
  have hdsq : ‖wfMul b₁ b₁ - wfMul b₂ b₂‖ ≤ 2 * M * D :=
    norm_wfMul_pair_sub_le hb₁ hb₂ hdb hdb
  calc ‖wfMul a₁ (wfMul b₁ b₁) - wfMul a₂ (wfMul b₂ b₂)‖
      ≤ ‖a₁‖ * ‖wfMul b₁ b₁ - wfMul b₂ b₂‖ + ‖a₁ - a₂‖ * ‖wfMul b₂ b₂‖ :=
        norm_wfMul_sub_le _ _ _ _
    _ ≤ M * (2 * M * D) + D * M ^ 2 :=
        add_le_add (mul_le_mul ha₁ hdsq (norm_nonneg _) hM)
          (mul_le_mul hda hsq2 (norm_nonneg _) hD)
    _ = 3 * M ^ 2 * D := by ring

lemma norm_wfMul_quart_sub_le {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} {a₁ a₂ b₁ b₂ : WeightedFourier R m} {M D : ℝ}
    (ha₁ : ‖a₁‖ ≤ M) (ha₂ : ‖a₂‖ ≤ M) (hb₁ : ‖b₁‖ ≤ M) (hb₂ : ‖b₂‖ ≤ M)
    (hda : ‖a₁ - a₂‖ ≤ D) (hdb : ‖b₁ - b₂‖ ≤ D) :
    ‖wfMul (wfMul a₁ a₁) (wfMul b₁ b₁) - wfMul (wfMul a₂ a₂) (wfMul b₂ b₂)‖ ≤ 4 * M ^ 3 * D := by
  have hM : 0 ≤ M := (norm_nonneg a₁).trans ha₁
  have hD : 0 ≤ D := (norm_nonneg (a₁ - a₂)).trans hda
  have ha1sq : ‖wfMul a₁ a₁‖ ≤ M ^ 2 :=
    (norm_wfMul_le a₁ a₁).trans (by
      simpa only [sq] using mul_le_mul ha₁ ha₁ (norm_nonneg a₁) hM)
  have hb2sq : ‖wfMul b₂ b₂‖ ≤ M ^ 2 :=
    (norm_wfMul_le b₂ b₂).trans (by
      simpa only [sq] using mul_le_mul hb₂ hb₂ (norm_nonneg b₂) hM)
  have hda2 : ‖wfMul a₁ a₁ - wfMul a₂ a₂‖ ≤ 2 * M * D :=
    norm_wfMul_pair_sub_le ha₁ ha₂ hda hda
  have hdb2 : ‖wfMul b₁ b₁ - wfMul b₂ b₂‖ ≤ 2 * M * D :=
    norm_wfMul_pair_sub_le hb₁ hb₂ hdb hdb
  calc ‖wfMul (wfMul a₁ a₁) (wfMul b₁ b₁) - wfMul (wfMul a₂ a₂) (wfMul b₂ b₂)‖
      ≤ ‖wfMul a₁ a₁‖ * ‖wfMul b₁ b₁ - wfMul b₂ b₂‖ +
          ‖wfMul a₁ a₁ - wfMul a₂ a₂‖ * ‖wfMul b₂ b₂‖ :=
        norm_wfMul_sub_le _ _ _ _
    _ ≤ M ^ 2 * (2 * M * D) + (2 * M * D) * M ^ 2 :=
        add_le_add (mul_le_mul ha1sq hdb2 (norm_nonneg _) (sq_nonneg M))
          (mul_le_mul hda2 hb2sq (norm_nonneg _) (by positivity))
    _ = 4 * M ^ 3 * D := by ring

lemma norm_sub_b0_le (x y : SolitaryState) : ‖x.amp0 - y.amp0‖ ≤ ‖x - y‖ :=
  WeightedCoupledState.norm_amp0_le (x - y)

lemma norm_sub_b34_le (x y : SolitaryState) : ‖x.ampW - y.ampW‖ ≤ ‖x - y‖ :=
  WeightedCoupledState.norm_ampW_le (x - y)

lemma norm_sub_Vp0_le (x y : SolitaryState) : ‖x.fluxP0 - y.fluxP0‖ ≤ ‖x - y‖ :=
  WeightedCoupledState.norm_fluxP0_le (x - y)

lemma norm_sub_Vp32_le (x y : SolitaryState) : ‖x.fluxPW - y.fluxPW‖ ≤ ‖x - y‖ :=
  WeightedCoupledState.norm_fluxPW_le (x - y)

lemma norm_sub_VX0_le (x y : SolitaryState) : ‖x.fluxX0 - y.fluxX0‖ ≤ ‖x - y‖ :=
  WeightedCoupledState.norm_fluxX0_le (x - y)

lemma norm_sub_VX32_le (x y : SolitaryState) : ‖x.fluxXW - y.fluxXW‖ ≤ ‖x - y‖ :=
  WeightedCoupledState.norm_fluxXW_le (x - y)

private lemma norm_wfInterp34_le (f₀ f₁ : WeightedFourier StripSlice 3) :
    ‖wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves f₀ f₁‖ ≤
      ‖weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 3‖ * (‖f₀‖ + ‖f₁‖) := by
  have h := norm_wfWeightInterp_le_of_norm_one_le norm_one_stripSlice_le
    zero_lt_three_fourths three_fourths_lt_three_halves f₀ f₁
  simpa only [show (3 / 4 - (0 + 3 / 2) / 2 : ℝ) = 0 by norm_num,
    show (3 / 2 - 0) / 2 = (3 / 4 : ℝ) by norm_num] using h

end Helpers

/-! ### Uniform Bounds and Lipschitz Estimates on `StripBackground` -/

namespace StripBackground

variable (S : StripBackground)

/-- Extract the parameter-only contraction bounds structure `GwBounds` from `S`. -/
def bounds : GwBounds where
  m₀ := S.m₀
  M₀ := S.M₀
  Mω := S.Mω
  cφ := S.cφ
  Cφ := S.Cφ
  m₁ := S.m₁
  M₁ := S.M₁
  k₁ := S.k₁
  K₁ := S.K₁
  hm₀ := S.hm₀
  hM₀ := (S.ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (S.ha_bdd 0 (left_mem_Icc.mpr zero_le_one)).2
  hMω := S.hMω
  hcφ := S.hcφ
  hCφ := S.hCφ
  hm₁ := S.hm₁
  hM₁ := S.hM₁
  hk₁ := S.hk₁
  hK₁ := S.hK₁

@[simp] lemma bounds_m₀ : S.bounds.m₀ = S.m₀ := rfl

@[simp] lemma bounds_M₀ : S.bounds.M₀ = S.M₀ := rfl

@[simp] lemma bounds_Cφ : S.bounds.Cφ = S.Cφ := rfl

@[simp] lemma bounds_m₁ : S.bounds.m₁ = S.m₁ := rfl

@[simp] lemma bounds_M₁ : S.bounds.M₁ = S.M₁ := rfl

@[simp] lemma bounds_k₁ : S.bounds.k₁ = S.k₁ := rfl

@[simp] lemma bounds_K₁ : S.bounds.K₁ = S.K₁ := rfl

lemma bounds_Cflux : S.bounds.Cflux = S.Cflux := by
  rw [GwBounds.Cflux_def, GwBounds.Cres_def, S.Cflux_eq, S.Cres_eq]; rfl

lemma lam_le_one_of_le_lamFp (hlam : S.lam ≤ S.bounds.lamFp) : S.lam ≤ 1 := by
  have h1 : S.bounds.lamFp ≤ 1 / 2 := min_le_left _ _
  linarith

lemma Cb_mul_lam_le_one (hlam : S.lam ≤ S.bounds.lamFp) :
    S.bounds.Cb * S.lam ≤ 1 := by
  have hle : S.lam ≤ S.bounds.Cb⁻¹ :=
    hlam.trans ((min_le_right _ _).trans (min_le_left _ _))
  calc S.bounds.Cb * S.lam ≤ S.bounds.Cb * S.bounds.Cb⁻¹ :=
        mul_le_mul_of_nonneg_left hle S.bounds.hCb_pos.le
    _ = 1 := mul_inv_cancel₀ S.bounds.hCb_pos.ne'

lemma lam_mul_Rv_le_one (hlam : S.lam ≤ S.bounds.lamFp) :
    S.lam * S.bounds.Rv ≤ 1 := by
  have hle : S.lam ≤ S.bounds.Rv⁻¹ :=
    hlam.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  calc S.lam * S.bounds.Rv ≤ S.bounds.Rv⁻¹ * S.bounds.Rv :=
        mul_le_mul_of_nonneg_right hle S.bounds.hRv_pos.le
    _ = 1 := inv_mul_cancel₀ S.bounds.hRv_pos.ne'

lemma lam_sq_small_half (hlam : S.lam ≤ S.bounds.lamFp) :
    S.lam ^ 2 * S.m₀⁻¹ * S.bounds.MU ≤ 1 / 2 := by
  have hle1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hle : S.lam ≤ 1 / (2 * S.m₀⁻¹ * S.bounds.MU + 1) :=
    hlam.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hden : 0 < 2 * S.m₀⁻¹ * S.bounds.MU + 1 := by
    have hm := S.hm₀; have hU := S.bounds.hMU_pos; positivity
  have hlin : S.lam * (2 * S.m₀⁻¹ * S.bounds.MU + 1) ≤ 1 := by
    calc S.lam * (2 * S.m₀⁻¹ * S.bounds.MU + 1)
        ≤ (1 / (2 * S.m₀⁻¹ * S.bounds.MU + 1)) * (2 * S.m₀⁻¹ * S.bounds.MU + 1) :=
          mul_le_mul_of_nonneg_right hle hden.le
      _ = 1 := one_div_mul_cancel hden.ne'
  have hsq : S.lam ^ 2 ≤ S.lam := by nlinarith [S.hlam_pos]
  have hprod : 0 ≤ S.m₀⁻¹ * S.bounds.MU := mul_nonneg (inv_nonneg.mpr S.hm₀.le) S.bounds.hMU_pos.le
  calc S.lam ^ 2 * S.m₀⁻¹ * S.bounds.MU
      = S.lam ^ 2 * (S.m₀⁻¹ * S.bounds.MU) := by ring
    _ ≤ S.lam * (S.m₀⁻¹ * S.bounds.MU) := mul_le_mul_of_nonneg_right hsq hprod
    _ ≤ 1 / 2 := by nlinarith [S.hlam_pos]

lemma lam_mul_Ltot_le_half (hlam : S.lam ≤ S.bounds.lamFp) :
    S.lam * S.bounds.Ltot ≤ 1 / 2 := by
  have hle : S.lam ≤ 1 / (2 * S.bounds.Ltot + 1) :=
    hlam.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hden : 0 < 2 * S.bounds.Ltot + 1 := by have hL := S.bounds.hLtot_pos; positivity
  have hlin : S.lam * (2 * S.bounds.Ltot + 1) ≤ 1 := by
    calc S.lam * (2 * S.bounds.Ltot + 1)
        ≤ (1 / (2 * S.bounds.Ltot + 1)) * (2 * S.bounds.Ltot + 1) :=
          mul_le_mul_of_nonneg_right hle hden.le
      _ = 1 := one_div_mul_cancel hden.ne'
  nlinarith [S.hlam_pos]

private lemma M1Val_div_K1Val_le : S.M1Val / S.K1Val ≤ S.M₁ / S.k₁ :=
  div_le_div₀ (S.hm₁.le.trans S.hM₁) S.hM1Val_hi S.hk₁ S.hK1Val_lo

private lemma norm_A0_le :
    ‖A0W0 S‖ ≤ S.bounds.MA0 ∧ ‖A0W34 S‖ ≤ S.bounds.MA0 ∧
    ‖A0DerivW0 S‖ ≤ S.bounds.MA0 ∧ ‖A0DerivW34 S‖ ≤ S.bounds.MA0 := by
  have hrat : ‖((S.M1Val / S.K1Val : ℝ) : ℂ)‖ ≤ S.M₁ / S.k₁ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos S.hM1Val_pos S.hK1Val_pos)]
    exact S.M1Val_div_K1Val_le
  have hrat_nn : 0 ≤ S.M₁ / S.k₁ := div_nonneg (S.hm₁.le.trans S.hM₁) S.hk₁.le
  have hbase_ge : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      a ≤ gwKdvBaseConst → b ≤ gwKdvBaseConst → c ≤ gwKdvBaseConst → d ≤ gwKdvBaseConst →
      (S.M₁ / S.k₁) * a ≤ S.bounds.MA0 ∧ (S.M₁ / S.k₁) * b ≤ S.bounds.MA0 ∧
      (S.M₁ / S.k₁) * c ≤ S.bounds.MA0 ∧ (S.M₁ / S.k₁) * d ≤ S.bounds.MA0 :=
    fun _ _ _ _ _ _ _ _ ha hb hc hd ↦
      ⟨mul_le_mul_of_nonneg_left ha hrat_nn, mul_le_mul_of_nonneg_left hb hrat_nn,
       mul_le_mul_of_nonneg_left hc hrat_nn, mul_le_mul_of_nonneg_left hd hrat_nn⟩
  have hn1 := norm_nonneg (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 3)
  have hn2 := norm_nonneg (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3)
  have hn3 := norm_nonneg (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4)
  have hn4 := norm_nonneg (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4)
  have hpi := Real.pi_pos.le
  have hbd := hbase_ge
    ‖kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 3‖
    ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3‖
    ((2 * Real.pi) * ‖kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4‖)
    ((2 * Real.pi) * ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4‖ +
      (3 / 4) * ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3‖)
    hn1 hn2 (by positivity) (by positivity)
    (by unfold gwKdvBaseConst; nlinarith)
    (by unfold gwKdvBaseConst; nlinarith)
    (by unfold gwKdvBaseConst; nlinarith)
    (by unfold gwKdvBaseConst; nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [A0W0_eq, norm_smul]
    exact (mul_le_mul_of_nonneg_right hrat hn1).trans hbd.1
  · rw [A0W34_eq, norm_smul]
    exact (mul_le_mul_of_nonneg_right hrat hn2).trans hbd.2.1
  · rw [A0DerivW0_eq, norm_smul]
    exact (mul_le_mul hrat (norm_wfMulFreq_le _) (norm_nonneg _) hrat_nn).trans hbd.2.2.1
  · rw [A0DerivW34_eq, norm_smul]
    have hd : ‖wfMulFreq 3 (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4) -
        (3 / 4 : ℂ) • kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3‖ ≤
        (2 * Real.pi) * ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4‖ +
          (3 / 4) * ‖kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3‖ := by
      refine (norm_sub_le _ _).trans (add_le_add (norm_wfMulFreq_le _) ?_)
      rw [norm_smul]
      have h34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
      rw [h34]
    exact (mul_le_mul hrat hd (norm_nonneg _) hrat_nn).trans hbd.2.2.2

lemma norm_amp_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖amp0 S x‖ ≤ S.bounds.Mamp ∧ ‖amp34 S x‖ ≤ S.bounds.Mamp ∧
    ‖ampDeriv0 S x‖ ≤ S.bounds.Mamp ∧ ‖ampDeriv34 S x‖ ≤ S.bounds.Mamp := by
  have hRb : S.bounds.Cb * S.lam ≤ 1 := S.Cb_mul_lam_le_one hlam
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlamN : ‖(S.lam : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.hlam_pos]; exact hlam1
  have hb0 : ‖x.amp0‖ ≤ 1 := hx.1.trans hRb
  have hb34 : ‖x.ampW‖ ≤ 1 := hx.2.1.trans hRb
  have hA := S.norm_A0_le
  have h34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [amp0_eq]
    calc ‖A0W0 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.amp0‖
        ≤ ‖A0W0 S‖ + ‖(S.lam : ℂ)‖ * ‖wfEmbed (by omega : 3 ≤ 4) x.amp0‖ := by
          rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ S.bounds.MA0 + 1 * 1 :=
          add_le_add hA.1 (mul_le_mul hlamN ((norm_wfEmbed_le _ _).trans hb0)
            (norm_nonneg _) zero_le_one)
      _ ≤ S.bounds.Mamp := by unfold GwBounds.Mamp; linarith
  · rw [amp34_eq]
    calc ‖A0W34 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW‖
        ≤ ‖A0W34 S‖ + ‖(S.lam : ℂ)‖ * ‖wfEmbed (by omega : 3 ≤ 4) x.ampW‖ := by
          rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ S.bounds.MA0 + 1 * 1 :=
          add_le_add hA.2.1 (mul_le_mul hlamN ((norm_wfEmbed_le _ _).trans hb34)
            (norm_nonneg _) zero_le_one)
      _ ≤ S.bounds.Mamp := by unfold GwBounds.Mamp; linarith
  · rw [ampDeriv0_eq]
    calc ‖A0DerivW0 S + (S.lam : ℂ) • wfMulFreq 3 x.amp0‖
        ≤ ‖A0DerivW0 S‖ + ‖(S.lam : ℂ)‖ * ‖wfMulFreq 3 x.amp0‖ := by
          rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ S.bounds.MA0 + 1 * ((2 * Real.pi) * 1) :=
          add_le_add hA.2.2.1 (mul_le_mul hlamN
            ((norm_wfMulFreq_le x.amp0).trans
              (mul_le_mul_of_nonneg_left hb0 (by positivity)))
            (norm_nonneg _) zero_le_one)
      _ ≤ S.bounds.Mamp := by unfold GwBounds.Mamp; linarith [two_pi_le_ten]
  · rw [ampDeriv34_eq]
    have hd : ‖wfMulFreq 3 x.ampW - (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW‖ ≤
        2 * Real.pi + 3 / 4 := by
      calc ‖wfMulFreq 3 x.ampW - (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW‖
          ≤ ‖wfMulFreq 3 x.ampW‖ + ‖(3 / 4 : ℂ)‖ * ‖wfEmbed (by omega : 3 ≤ 4) x.ampW‖ := by
            rw [← norm_smul]; exact norm_sub_le _ _
        _ ≤ (2 * Real.pi) * 1 + (3 / 4) * 1 :=
            add_le_add ((norm_wfMulFreq_le x.ampW).trans
                (mul_le_mul_of_nonneg_left hb34 (by positivity)))
              (by rw [h34]; exact mul_le_mul_of_nonneg_left
                    ((norm_wfEmbed_le _ _).trans hb34) (by norm_num))
        _ = 2 * Real.pi + 3 / 4 := by ring
    calc ‖A0DerivW34 S + (S.lam : ℂ) •
          (wfMulFreq 3 x.ampW - (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW)‖
        ≤ ‖A0DerivW34 S‖ + ‖(S.lam : ℂ)‖ *
            ‖wfMulFreq 3 x.ampW - (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW‖ := by
          rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ S.bounds.MA0 + 1 * (2 * Real.pi + 3 / 4) :=
          add_le_add hA.2.2.2 (mul_le_mul hlamN hd (norm_nonneg _) zero_le_one)
      _ ≤ S.bounds.Mamp := by unfold GwBounds.Mamp; linarith [two_pi_add_three_fourths_le_ten]

lemma norm_u_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖up0 S x‖ ≤ S.bounds.MU ∧ ‖up34 S x‖ ≤ S.bounds.MU ∧
    ‖uX0 S x‖ ≤ S.bounds.MU ∧ ‖uX34 S x‖ ≤ S.bounds.MU := by
  have hamp := S.norm_amp_le hlam hx
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlamRv : S.lam * S.bounds.Rv ≤ 1 := S.lam_mul_Rv_le_one hlam
  have hlam2Rv : S.lam ^ 2 * S.bounds.Rv ≤ 1 := by nlinarith [S.hlam_pos, S.bounds.hRv_pos]
  have hsech : ‖weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 3‖ ≤ gwInterpConst := by
    unfold gwInterpConst; linarith
  have hi1 : 1 ≤ 2 * gwInterpConst := by linarith [one_le_gwInterpConst]
  have hlamN : ‖(S.lam : ℂ)‖ = S.lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.hlam_pos]
  have hlam2N : ‖((S.lam ^ 2 : ℝ) : ℂ)‖ = S.lam ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos S.hlam_pos 2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [up0_eq]
    calc ‖wfLiftScalar 3 S.phiDerivSlice (amp0 S x) + ((S.lam ^ 2 : ℝ) : ℂ) • x.fluxP0‖
        ≤ ‖S.phiDerivSlice‖ * ‖amp0 S x‖ + S.lam ^ 2 * ‖x.fluxP0‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_smul, hlam2N]; exact add_le_add (norm_wfLiftScalar_le _ _) le_rfl
      _ ≤ S.Cφ * S.bounds.Mamp + S.lam ^ 2 * S.bounds.Rv :=
          add_le_add (mul_le_mul S.norm_phiDerivSlice_le hamp.1 (norm_nonneg _) S.hCφ_pos.le)
            (mul_le_mul_of_nonneg_left hx.2.2.1 (sq_nonneg S.lam))
      _ ≤ S.bounds.MU := by unfold GwBounds.MU; rw [S.bounds_Cφ]; linarith
  · rw [up34_eq]
    have hint : ‖wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
        x.fluxP0 x.fluxPW‖ ≤ 2 * gwInterpConst * S.bounds.Rv :=
      (norm_wfInterp34_le _ _).trans <|
        (mul_le_mul hsech (add_le_add hx.2.2.1 hx.2.2.2.1) (by positivity)
          gwInterpConst_pos.le).trans (by ring_nf; rfl)
    calc ‖wfLiftScalar 3 S.phiDerivSlice (amp34 S x) +
          ((S.lam ^ 2 : ℝ) : ℂ) •
            wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              x.fluxP0 x.fluxPW‖
        ≤ ‖S.phiDerivSlice‖ * ‖amp34 S x‖ + S.lam ^ 2 *
            ‖wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              x.fluxP0 x.fluxPW‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_smul, hlam2N]; exact add_le_add (norm_wfLiftScalar_le _ _) le_rfl
      _ ≤ S.Cφ * S.bounds.Mamp + S.lam ^ 2 * (2 * gwInterpConst * S.bounds.Rv) :=
          add_le_add (mul_le_mul S.norm_phiDerivSlice_le hamp.2.1 (norm_nonneg _) S.hCφ_pos.le)
            (mul_le_mul_of_nonneg_left hint (sq_nonneg S.lam))
      _ ≤ S.Cφ * S.bounds.Mamp + 2 * gwInterpConst := by
          nlinarith [gwInterpConst_pos]
      _ = S.bounds.MU := rfl
  · rw [uX0_eq]
    calc ‖wfLiftScalar 3 S.phiSlice (ampDeriv0 S x) + (S.lam : ℂ) • x.fluxX0‖
        ≤ ‖S.phiSlice‖ * ‖ampDeriv0 S x‖ + S.lam * ‖x.fluxX0‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_smul, hlamN]; exact add_le_add (norm_wfLiftScalar_le _ _) le_rfl
      _ ≤ S.Cφ * S.bounds.Mamp + S.lam * S.bounds.Rv :=
          add_le_add (mul_le_mul S.norm_phiSlice_le hamp.2.2.1 (norm_nonneg _) S.hCφ_pos.le)
            (mul_le_mul_of_nonneg_left hx.2.2.2.2.1 S.hlam_pos.le)
      _ ≤ S.bounds.MU := by unfold GwBounds.MU; rw [S.bounds_Cφ]; linarith
  · rw [uX34_eq]
    have hint : ‖wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
        x.fluxX0 x.fluxXW‖ ≤ 2 * gwInterpConst * S.bounds.Rv :=
      (norm_wfInterp34_le _ _).trans <|
        (mul_le_mul hsech (add_le_add hx.2.2.2.2.1 hx.2.2.2.2.2.1) (by positivity)
          gwInterpConst_pos.le).trans (by ring_nf; rfl)
    calc ‖wfLiftScalar 3 S.phiSlice (ampDeriv34 S x) +
          (S.lam : ℂ) •
            wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              x.fluxX0 x.fluxXW‖
        ≤ ‖S.phiSlice‖ * ‖ampDeriv34 S x‖ + S.lam *
            ‖wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              x.fluxX0 x.fluxXW‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_smul, hlamN]; exact add_le_add (norm_wfLiftScalar_le _ _) le_rfl
      _ ≤ S.Cφ * S.bounds.Mamp + S.lam * (2 * gwInterpConst * S.bounds.Rv) :=
          add_le_add (mul_le_mul S.norm_phiSlice_le hamp.2.2.2 (norm_nonneg _) S.hCφ_pos.le)
            (mul_le_mul_of_nonneg_left hint S.hlam_pos.le)
      _ ≤ S.Cφ * S.bounds.Mamp + 2 * gwInterpConst := by
          nlinarith [gwInterpConst_pos]
      _ = S.bounds.MU := rfl

lemma denom_small_of_mem (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ ≤ 1 / 2 := by
  have hu := (S.norm_u_le hlam hx).1
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos S.hlam_pos 2)]
  calc ‖S.aInvSlice‖ * (S.lam ^ 2 * ‖up0 S x‖)
      ≤ S.m₀⁻¹ * (S.lam ^ 2 * S.bounds.MU) :=
        mul_le_mul S.norm_aInvSlice_le (mul_le_mul_of_nonneg_left hu (sq_nonneg S.lam))
          (by positivity) (inv_nonneg.mpr S.hm₀.le)
    _ = S.lam ^ 2 * S.m₀⁻¹ * S.bounds.MU := by ring
    _ ≤ 1 / 2 := S.lam_sq_small_half hlam

lemma norm_denomPert_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖denomPert S x‖ ≤ S.m₀⁻¹ := by
  have hsm := S.denom_small_of_mem hlam hx
  rw [denomPert_eq]
  have h1 := norm_wfNeumannInv_le hsm (by norm_num : (1 / 2 : ℝ) < 1)
  have hnum : ‖S.aInvSlice‖ ^ 2 * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ ≤ S.m₀⁻¹ * (1 / 2) := by
    calc ‖S.aInvSlice‖ ^ 2 * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖
        = ‖S.aInvSlice‖ * (‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖) := by ring
      _ ≤ S.m₀⁻¹ * (1 / 2) :=
          mul_le_mul S.norm_aInvSlice_le hsm (by positivity) (inv_nonneg.mpr S.hm₀.le)
  calc ‖wfNeumannInv S.aInvSlice (((S.lam ^ 2 : ℝ) : ℂ) • up0 S x)‖
      ≤ ‖S.aInvSlice‖ ^ 2 * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ / (1 - 1 / 2) := h1
    _ ≤ (S.m₀⁻¹ * (1 / 2)) / (1 - 1 / 2) :=
        div_le_div_of_nonneg_right hnum (by norm_num)
    _ = S.m₀⁻¹ := by ring

lemma norm_divDenom_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (f : WeightedFourier StripSlice 3) :
    ‖divDenom S x f‖ ≤ 2 * S.m₀⁻¹ * ‖f‖ := by
  rw [divDenom_eq]
  refine (norm_wfMulAff_le _ _ _).trans ?_
  have hsum : ‖S.aInvSlice‖ + ‖denomPert S x‖ ≤ 2 * S.m₀⁻¹ := by
    linarith [S.norm_aInvSlice_le, S.norm_denomPert_le hlam hx]
  exact mul_le_mul_of_nonneg_right hsum (norm_nonneg f)

lemma norm_divDenomSq_le (hlam : S.lam ≤ S.bounds.lamFp) {x : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (f : WeightedFourier StripSlice 3) :
    ‖divDenomSq S x f‖ ≤ 4 * (S.m₀ ^ 2)⁻¹ * ‖f‖ := by
  rw [divDenomSq_eq]
  calc ‖divDenom S x (divDenom S x f)‖
      ≤ 2 * S.m₀⁻¹ * ‖divDenom S x f‖ := S.norm_divDenom_le hlam hx _
    _ ≤ 2 * S.m₀⁻¹ * (2 * S.m₀⁻¹ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (S.norm_divDenom_le hlam hx f) (by have := S.hm₀; positivity)
    _ = 4 * (S.m₀ ^ 2)⁻¹ * ‖f‖ := by
        have hm := S.hm₀.ne'; field_simp [hm]; ring

lemma norm_u_sub_le (hlam : S.lam ≤ S.bounds.lamFp) (x y : SolitaryState) :
    ‖up0 S x - up0 S y‖ ≤ S.lam * S.bounds.LU * ‖x - y‖ ∧
    ‖up34 S x - up34 S y‖ ≤ S.lam * S.bounds.LU * ‖x - y‖ ∧
    ‖uX0 S x - uX0 S y‖ ≤ S.lam * S.bounds.LU * ‖x - y‖ ∧
    ‖uX34 S x - uX34 S y‖ ≤ S.lam * S.bounds.LU * ‖x - y‖ := by
  set d := ‖x - y‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlamN : ‖(S.lam : ℂ)‖ = S.lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos S.hlam_pos]
  have hlam2N : ‖((S.lam ^ 2 : ℝ) : ℂ)‖ = S.lam ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos S.hlam_pos 2)]
  have hsech : ‖weightedSechW (by norm_num : |(0 : ℝ)| < 3 / 4) 3‖ ≤ gwInterpConst := by
    unfold gwInterpConst; linarith
  have hi1 : 1 ≤ 2 * gwInterpConst := by linarith [one_le_gwInterpConst]
  have hamp0 : ‖amp0 S x - amp0 S y‖ ≤ S.lam * d := by
    rw [amp0_eq, amp0_eq]
    have hs : A0W0 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.amp0 -
        (A0W0 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) y.amp0) =
        (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) (x.amp0 - y.amp0) := by
      rw [map_sub, smul_sub]; abel
    rw [hs, norm_smul, hlamN]
    exact mul_le_mul_of_nonneg_left ((norm_wfEmbed_le _ _).trans (norm_sub_b0_le x y))
      S.hlam_pos.le
  have hamp34 : ‖amp34 S x - amp34 S y‖ ≤ S.lam * d := by
    rw [amp34_eq, amp34_eq]
    have hs : A0W34 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW -
        (A0W34 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) y.ampW) =
        (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) (x.ampW - y.ampW) := by
      rw [map_sub, smul_sub]; abel
    rw [hs, norm_smul, hlamN]
    exact mul_le_mul_of_nonneg_left ((norm_wfEmbed_le _ _).trans (norm_sub_b34_le x y))
      S.hlam_pos.le
  have hampD0 : ‖ampDeriv0 S x - ampDeriv0 S y‖ ≤ 10 * S.lam * d := by
    rw [ampDeriv0_eq, ampDeriv0_eq]
    have hs : A0DerivW0 S + (S.lam : ℂ) • wfMulFreq 3 x.amp0 -
        (A0DerivW0 S + (S.lam : ℂ) • wfMulFreq 3 y.amp0) =
        (S.lam : ℂ) • wfMulFreq 3 (x.amp0 - y.amp0) := by
      rw [map_sub, smul_sub]; abel
    rw [hs, norm_smul, hlamN]
    calc S.lam * ‖wfMulFreq 3 (x.amp0 - y.amp0)‖
        ≤ S.lam * ((2 * Real.pi) * d) :=
          mul_le_mul_of_nonneg_left ((norm_wfMulFreq_le _).trans
            (mul_le_mul_of_nonneg_left (norm_sub_b0_le x y) (by positivity))) S.hlam_pos.le
      _ ≤ S.lam * (10 * d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two_pi_le_ten hd_nn) S.hlam_pos.le
      _ = 10 * S.lam * d := by ring
  have hampD34 : ‖ampDeriv34 S x - ampDeriv34 S y‖ ≤ 10 * S.lam * d := by
    rw [ampDeriv34_eq, ampDeriv34_eq]
    have hs : A0DerivW34 S +
        (S.lam : ℂ) • (wfMulFreq 3 x.ampW - (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW) -
        (A0DerivW34 S +
        (S.lam : ℂ) • (wfMulFreq 3 y.ampW - (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) y.ampW)) =
        (S.lam : ℂ) • (wfMulFreq 3 (x.ampW - y.ampW) -
          (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) (x.ampW - y.ampW)) := by
      simp only [map_sub, smul_sub]; abel
    rw [hs, norm_smul, hlamN]
    have h34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    have hdiff : ‖wfMulFreq 3 (x.ampW - y.ampW) -
        (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) (x.ampW - y.ampW)‖ ≤
        (2 * Real.pi + 3 / 4) * d := by
      calc ‖wfMulFreq 3 (x.ampW - y.ampW) -
            (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) (x.ampW - y.ampW)‖
          ≤ ‖wfMulFreq 3 (x.ampW - y.ampW)‖ +
              ‖(3 / 4 : ℂ)‖ * ‖wfEmbed (by omega : 3 ≤ 4) (x.ampW - y.ampW)‖ := by
            rw [← norm_smul]; exact norm_sub_le _ _
        _ ≤ (2 * Real.pi) * d + (3 / 4) * d :=
            add_le_add ((norm_wfMulFreq_le _).trans
                (mul_le_mul_of_nonneg_left (norm_sub_b34_le x y) (by positivity)))
              (by rw [h34]; exact mul_le_mul_of_nonneg_left
                    ((norm_wfEmbed_le _ _).trans (norm_sub_b34_le x y)) (by norm_num))
        _ = (2 * Real.pi + 3 / 4) * d := by ring
    calc S.lam * ‖wfMulFreq 3 (x.ampW - y.ampW) -
          (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) (x.ampW - y.ampW)‖
        ≤ S.lam * ((2 * Real.pi + 3 / 4) * d) :=
          mul_le_mul_of_nonneg_left hdiff S.hlam_pos.le
      _ ≤ S.lam * (10 * d) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right two_pi_add_three_fourths_le_ten hd_nn) S.hlam_pos.le
      _ = 10 * S.lam * d := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [up0_eq, up0_eq]
    have hs : wfLiftScalar 3 S.phiDerivSlice (amp0 S x) + ((S.lam ^ 2 : ℝ) : ℂ) • x.fluxP0 -
        (wfLiftScalar 3 S.phiDerivSlice (amp0 S y) + ((S.lam ^ 2 : ℝ) : ℂ) • y.fluxP0) =
        wfLiftScalar 3 S.phiDerivSlice (amp0 S x - amp0 S y) +
          ((S.lam ^ 2 : ℝ) : ℂ) • (x.fluxP0 - y.fluxP0) := by
      rw [map_sub, smul_sub]; abel
    rw [hs]
    calc ‖wfLiftScalar 3 S.phiDerivSlice (amp0 S x - amp0 S y) +
          ((S.lam ^ 2 : ℝ) : ℂ) • (x.fluxP0 - y.fluxP0)‖
        ≤ ‖S.phiDerivSlice‖ * ‖amp0 S x - amp0 S y‖ + S.lam ^ 2 * ‖x.fluxP0 - y.fluxP0‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_smul, hlam2N]; exact add_le_add (norm_wfLiftScalar_le _ _) le_rfl
      _ ≤ S.Cφ * (S.lam * d) + S.lam ^ 2 * d :=
          add_le_add (mul_le_mul S.norm_phiDerivSlice_le hamp0 (norm_nonneg _) S.hCφ_pos.le)
            (mul_le_mul_of_nonneg_left (norm_sub_Vp0_le x y) (sq_nonneg S.lam))
      _ = S.lam * (S.Cφ + S.lam) * d := by ring
      _ ≤ S.lam * S.bounds.LU * d := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ S.hlam_pos.le) hd_nn
          unfold GwBounds.LU; rw [S.bounds_Cφ]; linarith [S.hCφ_pos, one_le_gwInterpConst]
  · rw [up34_eq, up34_eq]
    have hs : wfLiftScalar 3 S.phiDerivSlice (amp34 S x) +
        ((S.lam ^ 2 : ℝ) : ℂ) •
          wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves x.fluxP0 x.fluxPW -
        (wfLiftScalar 3 S.phiDerivSlice (amp34 S y) +
          ((S.lam ^ 2 : ℝ) : ℂ) •
            wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              y.fluxP0 y.fluxPW) =
        wfLiftScalar 3 S.phiDerivSlice (amp34 S x - amp34 S y) +
          ((S.lam ^ 2 : ℝ) : ℂ) •
            wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              (x.fluxP0 - y.fluxP0) (x.fluxPW - y.fluxPW) := by
      rw [map_sub, ← wfWeightInterp_sub, smul_sub]; abel
    rw [hs]
    have hint : ‖wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
        (x.fluxP0 - y.fluxP0) (x.fluxPW - y.fluxPW)‖ ≤ 2 * gwInterpConst * d :=
      (norm_wfInterp34_le _ _).trans <|
        (mul_le_mul hsech (add_le_add (norm_sub_Vp0_le x y) (norm_sub_Vp32_le x y))
          (by positivity) gwInterpConst_pos.le).trans (by ring_nf; rfl)
    calc ‖wfLiftScalar 3 S.phiDerivSlice (amp34 S x - amp34 S y) +
          ((S.lam ^ 2 : ℝ) : ℂ) •
            wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              (x.fluxP0 - y.fluxP0) (x.fluxPW - y.fluxPW)‖
        ≤ ‖S.phiDerivSlice‖ * ‖amp34 S x - amp34 S y‖ +
            S.lam ^ 2 * ‖wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              (x.fluxP0 - y.fluxP0) (x.fluxPW - y.fluxPW)‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_smul, hlam2N]; exact add_le_add (norm_wfLiftScalar_le _ _) le_rfl
      _ ≤ S.Cφ * (S.lam * d) + S.lam ^ 2 * (2 * gwInterpConst * d) :=
          add_le_add (mul_le_mul S.norm_phiDerivSlice_le hamp34 (norm_nonneg _) S.hCφ_pos.le)
            (mul_le_mul_of_nonneg_left hint (sq_nonneg S.lam))
      _ = S.lam * (S.Cφ + S.lam * (2 * gwInterpConst)) * d := by ring
      _ ≤ S.lam * S.bounds.LU * d := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ S.hlam_pos.le) hd_nn
          unfold GwBounds.LU; rw [S.bounds_Cφ]
          nlinarith [S.hCφ_pos, gwInterpConst_pos]
  · rw [uX0_eq, uX0_eq]
    have hs : wfLiftScalar 3 S.phiSlice (ampDeriv0 S x) + (S.lam : ℂ) • x.fluxX0 -
        (wfLiftScalar 3 S.phiSlice (ampDeriv0 S y) + (S.lam : ℂ) • y.fluxX0) =
        wfLiftScalar 3 S.phiSlice (ampDeriv0 S x - ampDeriv0 S y) +
          (S.lam : ℂ) • (x.fluxX0 - y.fluxX0) := by
      rw [map_sub, smul_sub]; abel
    rw [hs]
    calc ‖wfLiftScalar 3 S.phiSlice (ampDeriv0 S x - ampDeriv0 S y) +
          (S.lam : ℂ) • (x.fluxX0 - y.fluxX0)‖
        ≤ ‖S.phiSlice‖ * ‖ampDeriv0 S x - ampDeriv0 S y‖ + S.lam * ‖x.fluxX0 - y.fluxX0‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_smul, hlamN]; exact add_le_add (norm_wfLiftScalar_le _ _) le_rfl
      _ ≤ S.Cφ * (10 * S.lam * d) + S.lam * d :=
          add_le_add (mul_le_mul S.norm_phiSlice_le hampD0 (norm_nonneg _) S.hCφ_pos.le)
            (mul_le_mul_of_nonneg_left (norm_sub_VX0_le x y) S.hlam_pos.le)
      _ = S.lam * (10 * S.Cφ + 1) * d := by ring
      _ ≤ S.lam * S.bounds.LU * d := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ S.hlam_pos.le) hd_nn
          unfold GwBounds.LU; rw [S.bounds_Cφ]; linarith [one_le_gwInterpConst]
  · rw [uX34_eq, uX34_eq]
    have hs : wfLiftScalar 3 S.phiSlice (ampDeriv34 S x) +
        (S.lam : ℂ) •
          wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves x.fluxX0 x.fluxXW -
        (wfLiftScalar 3 S.phiSlice (ampDeriv34 S y) +
          (S.lam : ℂ) •
            wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              y.fluxX0 y.fluxXW) =
        wfLiftScalar 3 S.phiSlice (ampDeriv34 S x - ampDeriv34 S y) +
          (S.lam : ℂ) •
            wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              (x.fluxX0 - y.fluxX0) (x.fluxXW - y.fluxXW) := by
      rw [map_sub, ← wfWeightInterp_sub, smul_sub]; abel
    rw [hs]
    have hint : ‖wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
        (x.fluxX0 - y.fluxX0) (x.fluxXW - y.fluxXW)‖ ≤ 2 * gwInterpConst * d :=
      (norm_wfInterp34_le _ _).trans <|
        (mul_le_mul hsech (add_le_add (norm_sub_VX0_le x y) (norm_sub_VX32_le x y))
          (by positivity) gwInterpConst_pos.le).trans (by ring_nf; rfl)
    calc ‖wfLiftScalar 3 S.phiSlice (ampDeriv34 S x - ampDeriv34 S y) +
          (S.lam : ℂ) •
            wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              (x.fluxX0 - y.fluxX0) (x.fluxXW - y.fluxXW)‖
        ≤ ‖S.phiSlice‖ * ‖ampDeriv34 S x - ampDeriv34 S y‖ +
            S.lam * ‖wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
              (x.fluxX0 - y.fluxX0) (x.fluxXW - y.fluxXW)‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_smul, hlamN]; exact add_le_add (norm_wfLiftScalar_le _ _) le_rfl
      _ ≤ S.Cφ * (10 * S.lam * d) + S.lam * (2 * gwInterpConst * d) :=
          add_le_add (mul_le_mul S.norm_phiSlice_le hampD34 (norm_nonneg _) S.hCφ_pos.le)
            (mul_le_mul_of_nonneg_left hint S.hlam_pos.le)
      _ = S.lam * S.bounds.LU * d := by unfold GwBounds.LU; rw [S.bounds_Cφ]; ring

lemma norm_denomPert_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv) :
    ‖denomPert S x - denomPert S y‖ ≤
      4 * (S.m₀ ^ 2)⁻¹ * S.lam ^ 2 * (S.lam * S.bounds.LU * ‖x - y‖) := by
  have hsmx := S.denom_small_of_mem hlam hx
  have hsmy := S.denom_small_of_mem hlam hy
  have hup := (S.norm_u_sub_le hlam x y).1
  rw [denomPert_eq, denomPert_eq]
  have h1 := norm_wfNeumannInv_sub_le S.aSlice_mul_aInvSlice hsmx hsmy
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hcoeff : (‖S.aInvSlice‖ / (1 - 1 / 2 : ℝ)) ^ 2 ≤ 4 * (S.m₀ ^ 2)⁻¹ := by
    have h2 : ‖S.aInvSlice‖ / (1 - 1 / 2 : ℝ) ≤ 2 * S.m₀⁻¹ := by
      rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, div_inv_eq_mul, mul_comm]
      linarith [S.norm_aInvSlice_le]
    calc (‖S.aInvSlice‖ / (1 - 1 / 2 : ℝ)) ^ 2
        ≤ (2 * S.m₀⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 4 * (S.m₀ ^ 2)⁻¹ := by have hm := S.hm₀.ne'; field_simp [hm]; ring
  have hdg : ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x - ((S.lam ^ 2 : ℝ) : ℂ) • up0 S y‖ ≤
      S.lam ^ 2 * (S.lam * S.bounds.LU * ‖x - y‖) := by
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos S.hlam_pos 2)]
    exact mul_le_mul_of_nonneg_left hup (sq_nonneg S.lam)
  calc ‖wfNeumannInv S.aInvSlice (((S.lam ^ 2 : ℝ) : ℂ) • up0 S x) -
        wfNeumannInv S.aInvSlice (((S.lam ^ 2 : ℝ) : ℂ) • up0 S y)‖
      ≤ (‖S.aInvSlice‖ / (1 - 1 / 2 : ℝ)) ^ 2 *
          ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x - ((S.lam ^ 2 : ℝ) : ℂ) • up0 S y‖ := h1
    _ ≤ (4 * (S.m₀ ^ 2)⁻¹) * (S.lam ^ 2 * (S.lam * S.bounds.LU * ‖x - y‖)) :=
        mul_le_mul hcoeff hdg (norm_nonneg _) (by positivity)
    _ = 4 * (S.m₀ ^ 2)⁻¹ * S.lam ^ 2 * (S.lam * S.bounds.LU * ‖x - y‖) := by ring

lemma norm_divDenom_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (f g : WeightedFourier StripSlice 3) :
    ‖divDenom S x f - divDenom S y g‖ ≤
      2 * S.m₀⁻¹ * ‖f - g‖ +
        4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) * ‖g‖ := by
  have hlam1 : S.lam ≤ 1 := S.lam_le_one_of_le_lamFp hlam
  have hlam2 : S.lam ^ 2 ≤ 1 := by nlinarith [S.hlam_pos]
  have hsum : ‖S.aInvSlice‖ + ‖denomPert S x‖ ≤ 2 * S.m₀⁻¹ := by
    linarith [S.norm_aInvSlice_le, S.norm_denomPert_le hlam hx]
  have hdp : ‖denomPert S x - denomPert S y‖ ≤
      4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) := by
    have h1 := S.norm_denomPert_sub_le hlam hx hy
    have hnn : 0 ≤ 4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) := by
      have hm := S.hm₀; have hL := S.bounds.hLU_pos; have hl := S.hlam_pos
      positivity
    calc ‖denomPert S x - denomPert S y‖
        ≤ S.lam ^ 2 * (4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖)) := by linarith
      _ ≤ 1 * (4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_right hlam2 hnn
      _ = 4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) := one_mul _
  rw [divDenom_eq, divDenom_eq]
  calc ‖wfMulAff S.aInvSlice (denomPert S x) f - wfMulAff S.aInvSlice (denomPert S y) g‖
      ≤ (‖S.aInvSlice‖ + ‖denomPert S x‖) * ‖f - g‖ +
          ‖denomPert S x - denomPert S y‖ * ‖g‖ := norm_wfMulAff_sub_le _ _ _ _ _
    _ ≤ 2 * S.m₀⁻¹ * ‖f - g‖ +
          4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) * ‖g‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hdp (norm_nonneg _))

lemma norm_divDenomSq_sub_le (hlam : S.lam ≤ S.bounds.lamFp) {x y : SolitaryState}
    (hx : x ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (hy : y ∈ solitaryBall (S.bounds.Cb * S.lam) S.bounds.Rv)
    (f g : WeightedFourier StripSlice 3) :
    ‖divDenomSq S x f - divDenomSq S y g‖ ≤
      4 * (S.m₀ ^ 2)⁻¹ * ‖f - g‖ +
        16 * (S.m₀ ^ 3)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) * ‖g‖ := by
  rw [divDenomSq_eq, divDenomSq_eq]
  have h1 := S.norm_divDenom_sub_le hlam hx hy (divDenom S x f) (divDenom S y g)
  have h2 := S.norm_divDenom_sub_le hlam hx hy f g
  have h3 := S.norm_divDenom_le hlam hy g
  have hm := S.hm₀
  have hnn : 0 ≤ 4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) := by
    have hL := S.bounds.hLU_pos; have hl := S.hlam_pos; positivity
  calc ‖divDenom S x (divDenom S x f) - divDenom S y (divDenom S y g)‖
      ≤ 2 * S.m₀⁻¹ * ‖divDenom S x f - divDenom S y g‖ +
          4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) * ‖divDenom S y g‖ := h1
    _ ≤ 2 * S.m₀⁻¹ * (2 * S.m₀⁻¹ * ‖f - g‖ +
          4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) * ‖g‖) +
          4 * (S.m₀ ^ 2)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) * (2 * S.m₀⁻¹ * ‖g‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_le_mul_of_nonneg_left h3 hnn)
    _ = 4 * (S.m₀ ^ 2)⁻¹ * ‖f - g‖ +
          16 * (S.m₀ ^ 3)⁻¹ * (S.lam * S.bounds.LU * ‖x - y‖) * ‖g‖ := by
        field_simp [hm.ne']; ring


end StripBackground

end WaterWave
