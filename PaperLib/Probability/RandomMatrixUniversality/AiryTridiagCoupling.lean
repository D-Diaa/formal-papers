module

public import PaperLib.Probability.RandomMatrixUniversality.AiryNoiseLimit
public import PaperLib.Probability.RandomMatrixUniversality.TridiagonalGoe

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.BrownianMotion.NormalizedIncrements
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Quantile.Map

/-!
# Coupled Dumitriu--Edelman Tridiagonal Ensemble and Airy Quadratic Form Decomposition

Couples the `N × N` GOE Dumitriu--Edelman tridiagonal matrix `(d, e)` to the canonical Brownian
motion `airyWienerPath` on the product probability space `AiryCouplingSpace`, proves the exact
joint law `dumitriuEdelmanMeasure N`, decomposes the rescaled quadratic form
`N^(2/3) * (2 ‖u‖² - ⟨u, H_N u⟩)` into deterministic kinetic/potential terms,
exact Brownian increments, centered `χ`-Gaussian coupling residuals, and cross/tail errors, and
required fourth- and eighth-moment and variance bounds.

## Main definitions

* `ProbabilityTheory.AiryCouplingSpace`, `ProbabilityTheory.airyCouplingMeasure`: joint coupling
  probability space carrying `airyWienerPath` and an independent i.i.d. standard Gaussian sequence.
* `ProbabilityTheory.airyMesh`: Airy spatial mesh `h = N^(-1/3)`.
* `ProbabilityTheory.coupledDiag`, `ProbabilityTheory.coupledSubdiag`: coupled Dumitriu--Edelman
  diagonal and subdiagonal entries.
* `ProbabilityTheory.airyTridiagForm`, `ProbabilityTheory.airyDetForm`: Airy-rescaled tridiagonal
  and deterministic positive quadratic forms.

## Main results

* `ProbabilityTheory.hasLaw_coupledTridiag`: `(coupledDiag N, coupledSubdiag N)` has exact law
  `dumitriuEdelmanMeasure N`.
* `ProbabilityTheory.airyTridiagForm_coupled_split`: exact algebraic decomposition of the coupled
  quadratic form at cutoff `M ≤ N - 1`.
* `ProbabilityTheory.variance_coupledCenteredRes_le`, `ProbabilityTheory.integral_pow_four_sum_le`:
  variance and fourth-moment controls for the independent centered coupling residuals.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### Coupling space, mesh, and coupled Dumitriu--Edelman variables -/

/-- Joint probability space carrying the canonical Brownian motion and an auxiliary i.i.d.
standard Gaussian sequence. -/
abbrev AiryCouplingSpace : Type := (ℕ → C(unitInterval, ℝ)) × (ℕ → ℝ)

/-- Canonical product probability measure on `AiryCouplingSpace`. -/
def airyCouplingMeasure : Measure AiryCouplingSpace :=
  stdWienerInfinitePi.prod (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)

/-- Definitional expansion of `ProbabilityTheory.airyCouplingMeasure`. -/
theorem airyCouplingMeasure_def :
    airyCouplingMeasure =
      stdWienerInfinitePi.prod (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

instance isProbabilityMeasure_airyCouplingMeasure :
    IsProbabilityMeasure airyCouplingMeasure := by
  rw [airyCouplingMeasure_def]; infer_instance

/-- Airy spatial mesh size `h = N^(-1/3)`. -/
def airyMesh (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3)

/-- Definitional expansion of `ProbabilityTheory.airyMesh`. -/
theorem airyMesh_def (N : ℕ) : airyMesh N = (N : ℝ) ^ (-(1 : ℝ) / 3) := by rfl

theorem airyMesh_pos {N : ℕ} (hN : 1 ≤ N) : 0 < airyMesh N := by
  rw [airyMesh_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

theorem airyMesh_inv_eq {N : ℕ} (hN : 1 ≤ N) :
    (airyMesh N)⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [airyMesh_def, ← Real.rpow_neg hNpos.le]
  congr 1; ring

theorem airyMesh_inv_sq {N : ℕ} (hN : 1 ≤ N) :
    (airyMesh N)⁻¹ ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [airyMesh_inv_eq hN, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  congr 1; norm_num

theorem airyMesh_cube {N : ℕ} (hN : 1 ≤ N) :
    (airyMesh N) ^ 3 = (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [airyMesh_def, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  rw [show (-(1 : ℝ) / 3) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

theorem airyMesh_inv_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (Real.sqrt (airyMesh N))⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 6) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [airyMesh_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le]
  congr 1; norm_num

theorem rpow_two_thirds_mul_inv_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 6) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
  congr 1; norm_num

theorem airyMesh_mul_rpow_one_sixth {N : ℕ} (hN : 1 ≤ N) :
    airyMesh N * (N : ℝ) ^ ((1 : ℝ) / 6) = (N : ℝ) ^ (-(1 : ℝ) / 6) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [airyMesh_def, ← Real.rpow_add hNpos]
  congr 1; norm_num

theorem airyMesh_inv_mul_rpow_neg_one_sixth {N : ℕ} (hN : 1 ≤ N) :
    (airyMesh N)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 6) = (N : ℝ) ^ ((1 : ℝ) / 6) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [airyMesh_inv_eq hN, ← Real.rpow_add hNpos]
  congr 1; norm_num

theorem tendsto_airyMesh : Tendsto airyMesh atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (𝓝 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
      |>.inv_tendsto_atTop
  refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  rw [← airyMesh_inv_eq hN, inv_inv]

/-- Standardized Brownian increments `W_i = (B((i+1)h) - B(ih)) / √h`. -/
def coupledInc (N : ℕ) (p : AiryCouplingSpace) (i : Fin N) : ℝ :=
  (airyWienerPath p.1 ((((i : ℕ) + 1 : ℕ) : ℝ) * airyMesh N) -
    airyWienerPath p.1 (((i : ℕ) : ℝ) * airyMesh N)) / Real.sqrt (airyMesh N)

/-- Coupled GOE tridiagonal diagonal entry `d_i = -(W_i + ξ_i) ∼ N(0, 2)`. -/
def coupledDiag (N : ℕ) (p : AiryCouplingSpace) (i : Fin N) : ℝ :=
  -(coupledInc N p i + p.2 i.val)

/-- Coupled independent standard Gaussian variable `Z_i = (-W_i + ξ_i) / √2 ∼ N(0, 1)`. -/
def coupledGaussZ (N : ℕ) (p : AiryCouplingSpace) (i : Fin N) : ℝ :=
  (-coupledInc N p i + p.2 i.val) / Real.sqrt 2

/-- Coupled Dumitriu--Edelman subdiagonal entry `e_i = chiQuantile (N - 1 - i) (Φ(Z_i))`. -/
def coupledSubdiag (N : ℕ) (p : AiryCouplingSpace) (i : Fin (N - 1)) : ℝ :=
  chiQuantile (N - 1 - i.val)
    (cdf (gaussianReal 0 1) (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩))

/-- Centered subdiagonal fluctuation `γ_i = e_i - √(N - 1 - i)`. -/
def coupledSubdiagErr (N : ℕ) (p : AiryCouplingSpace) (i : Fin (N - 1)) : ℝ :=
  coupledSubdiag N p i - Real.sqrt ((N - 1 - i.val : ℕ) : ℝ)

/-- Coupling residual `δ_i = 2 (e_i - √(N - 1 - i)) - √2 Z_i`. -/
def coupledResidual (N : ℕ) (p : AiryCouplingSpace) (i : Fin (N - 1)) : ℝ :=
  2 * coupledSubdiagErr N p i -
    Real.sqrt 2 * coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩

/-- Deterministic mean shift `2 * E[χ_m - √m]` of `coupledResidual`. -/
def coupledMeanShift (m : ℕ) : ℝ :=
  2 * ∫ x, (x - Real.sqrt (m : ℝ)) ∂chiMeasure (m : ℝ) 1

/-- Zero-mean coupling residual `δ̃_i = δ_i - E[δ_i]`. -/
def coupledCenteredRes (N : ℕ) (p : AiryCouplingSpace) (i : Fin (N - 1)) : ℝ :=
  coupledResidual N p i - coupledMeanShift (N - 1 - i.val)

/-- Definitional unfolding of `ProbabilityTheory.coupledCenteredRes`. -/
theorem coupledCenteredRes_def (N : ℕ) (p : AiryCouplingSpace) (i : Fin (N - 1)) :
    coupledCenteredRes N p i = coupledResidual N p i - coupledMeanShift (N - 1 - i.val) := by rfl

/-- Exact coupling identity `-d_i - √2 Z_i = 2 W_i`. -/
@[simp]
theorem neg_coupledDiag_sub_sqrt_two_mul_gaussZ (N : ℕ) (p : AiryCouplingSpace) (i : Fin N) :
    -coupledDiag N p i - Real.sqrt 2 * coupledGaussZ N p i = 2 * coupledInc N p i := by
  dsimp only [coupledDiag, coupledGaussZ]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [mul_div_cancel₀ _ h2]
  ring

/-! ### Measurability and exact joint Dumitriu--Edelman law -/

theorem measurable_coupledInc (N : ℕ) : Measurable (coupledInc N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have heq : (fun p : AiryCouplingSpace ↦ coupledInc N p i) =
      fun p ↦ (gluedWienerProcess ((((i : ℕ) + 1 : ℕ) : ℝ) * airyMesh N).toNNReal p.1 -
        gluedWienerProcess (((i : ℕ) : ℝ) * airyMesh N).toNNReal p.1) /
          Real.sqrt (airyMesh N) := by
    funext p; simp only [coupledInc, airyWienerPath_def]
  rw [heq]
  exact (((measurable_gluedWienerProcess _).comp measurable_fst).sub
    ((measurable_gluedWienerProcess _).comp measurable_fst)).div_const _

theorem measurable_coupledDiag (N : ℕ) : Measurable (coupledDiag N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun p : AiryCouplingSpace ↦ -(coupledInc N p i + p.2 i.val)
  exact (((measurable_pi_apply i).comp (measurable_coupledInc N)).add
    ((measurable_pi_apply i.val).comp measurable_snd)).neg

theorem measurable_coupledGaussZ (N : ℕ) : Measurable (coupledGaussZ N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun p : AiryCouplingSpace ↦ (-coupledInc N p i + p.2 i.val) / Real.sqrt 2
  exact ((((measurable_pi_apply i).comp (measurable_coupledInc N)).neg).add
    ((measurable_pi_apply i.val).comp measurable_snd)).div_const _

theorem measurable_coupledSubdiag (N : ℕ) : Measurable (coupledSubdiag N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun p : AiryCouplingSpace ↦
    chiQuantile (N - 1 - i.val)
      (cdf (gaussianReal 0 1) (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩))
  have hZ : Measurable fun p : AiryCouplingSpace ↦
      coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ :=
    (measurable_pi_apply (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)).comp
      (measurable_coupledGaussZ N)
  exact (measurable_chiQuantile _).comp ((cdf (gaussianReal 0 1)).mono.measurable.comp hZ)

theorem measurable_coupledSubdiagErr (N : ℕ) : Measurable (coupledSubdiagErr N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun p : AiryCouplingSpace ↦
    coupledSubdiag N p i - Real.sqrt ((N - 1 - i.val : ℕ) : ℝ)
  exact ((measurable_pi_apply i).comp (measurable_coupledSubdiag N)).sub measurable_const

theorem measurable_coupledResidual (N : ℕ) : Measurable (coupledResidual N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun p : AiryCouplingSpace ↦
    2 * coupledSubdiagErr N p i -
      Real.sqrt 2 * coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  have hZ : Measurable fun p : AiryCouplingSpace ↦
      coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ :=
    (measurable_pi_apply (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)).comp
      (measurable_coupledGaussZ N)
  exact (measurable_const.mul ((measurable_pi_apply i).comp (measurable_coupledSubdiagErr N))).sub
    (measurable_const.mul hZ)

theorem measurable_coupledCenteredRes (N : ℕ) : Measurable (coupledCenteredRes N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun p : AiryCouplingSpace ↦
    coupledResidual N p i - coupledMeanShift (N - 1 - i.val)
  exact ((measurable_pi_apply i).comp (measurable_coupledResidual N)).sub measurable_const

private lemma hasLaw_comp_of_mp {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {X : Ω → α} {f : α → β} (hmp : MeasurePreserving f μ ν) (hX : HasLaw X μ P) :
    HasLaw (fun ω ↦ f (X ω)) ν P :=
  ⟨hmp.measurable.aemeasurable.comp_aemeasurable hX.aemeasurable, by
    change Measure.map (f ∘ X) P = ν
    rw [← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable hX.aemeasurable,
      hX.map_eq, hmp.map_eq]⟩

private lemma measurePreserving_pair_rotation :
    MeasurePreserving (fun q : ℝ × ℝ ↦ (-(q.1 + q.2), (-q.1 + q.2) / Real.sqrt 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 2).prod (gaussianReal 0 1)) := by
  have href := measurePreserving_reflection_gaussianReal (Real.pi / 4)
  have hneg : MeasurePreserving (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simp⟩
  have hmul : MeasurePreserving (fun x : ℝ ↦ Real.sqrt 2 * x)
      (gaussianReal 0 1) (gaussianReal 0 2) := by
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [Real.sq_sqrt zero_le_two]
  have hstep := (hmul.prod (MeasurePreserving.id (gaussianReal 0 1))).comp
    ((hneg.prod hneg).comp href)
  convert hstep using 1
  funext ⟨a, b⟩
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  simp only [Function.comp_apply, Prod.map_apply, id_eq, hcos, hsin]
  ext
  · dsimp only
    ring_nf
    rw [Real.sq_sqrt zero_le_two]
    ring
  · dsimp only
    field_simp [h2ne]
    ring_nf
    rw [Real.sq_sqrt zero_le_two]

private lemma hasLaw_coupledInc_and_snd {N : ℕ} (hN : 1 ≤ N) :
    HasLaw (fun p : AiryCouplingSpace ↦ (coupledInc N p, fun i : Fin N ↦ p.2 i.val))
      ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1))
      airyCouplingMeasure := by
  have hh_pos : 0 < airyMesh N := airyMesh_pos hN
  let t : Fin (N + 1) → ℝ≥0 := fun k ↦ ((k : ℝ) * airyMesh N).toNNReal
  have ht_coe (k : Fin (N + 1)) : (t k : ℝ) = (k : ℝ) * airyMesh N :=
    Real.coe_toNNReal _ (by positivity)
  have ht_strict : StrictMono t := fun a b hab ↦ by
    change (t a : ℝ) < (t b : ℝ)
    rw [ht_coe, ht_coe]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hh_pos
  have hW_law : HasLaw (normalizedBrownianIncrements gluedWienerProcess t)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.hasLaw_normalizedBrownianIncrements ht_strict
  have hW_eq : (fun ω ↦ normalizedBrownianIncrements gluedWienerProcess t ω) =
      fun ω i ↦ coupledInc N (ω, fun _ ↦ 0) i := by
    funext ω i
    rw [normalizedBrownianIncrements_apply]
    have hsub : (t i.succ : ℝ) - (t i.castSucc : ℝ) = airyMesh N := by
      rw [ht_coe, ht_coe, Fin.val_succ, Fin.val_castSucc]
      push_cast; ring
    rw [hsub]
    simp only [coupledInc, airyWienerPath_def, t, Fin.val_succ, Fin.val_castSucc]
  have hW_meas : Measurable (fun ω ↦ fun i : Fin N ↦ coupledInc N (ω, fun _ ↦ 0) i) := by
    rw [← hW_eq]
    exact measurable_normalizedBrownianIncrements fun i ↦ measurable_gluedWienerProcess (t i)
  have hξ_meas : Measurable (fun (ξ : ℕ → ℝ) (i : Fin N) ↦ ξ i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hξ_law : HasLaw (fun ξ : ℕ → ℝ ↦ fun i : Fin N ↦ ξ i.val)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
    have hind := (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)).precomp
      (@Fin.val_injective N)
    refine hind.hasLaw_pi fun i ↦ ?_
    exact ⟨(measurable_pi_apply i.val).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) i.val).map_eq⟩
  refine ⟨((measurable_coupledInc N).prodMk (hξ_meas.comp measurable_snd)).aemeasurable, ?_⟩
  have hmap_eq : (fun p : AiryCouplingSpace ↦ (coupledInc N p, fun i : Fin N ↦ p.2 i.val)) =
      Prod.map (fun ω i ↦ coupledInc N (ω, fun _ ↦ 0) i) (fun ξ i ↦ ξ i.val) := by
    funext ⟨ω, ξ⟩
    rfl
  rw [hmap_eq, airyCouplingMeasure_def, ← Measure.map_prod_map _ _ hW_meas hξ_meas]
  rw [← hW_eq, hW_law.map_eq, hξ_law.map_eq]

/-- The coupled `(d, Z)` pair has exact product law `(N(0, 2)^N) ⊗ (N(0, 1)^N)`. -/
theorem hasLaw_coupledDiag_gaussZ {N : ℕ} (hN : 1 ≤ N) :
    HasLaw (fun p : AiryCouplingSpace ↦ (coupledDiag N p, coupledGaussZ N p))
      ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 2).prod
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1))
      airyCouplingMeasure := by
  have hbase := hasLaw_coupledInc_and_snd hN
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)
  let rot : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-(q.1 + q.2), (-q.1 + q.2) / Real.sqrt 2)
  have hrot_meas : Measurable rot :=
    ((measurable_fst.add measurable_snd).neg).prodMk
      ((measurable_fst.neg.add measurable_snd).div_const _)
  have hmp1 : MeasurePreserving e.symm
      ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1))
      (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)).symm
  have hmp2 : MeasurePreserving (fun x : Fin N → ℝ × ℝ ↦ fun i ↦ rot (x i))
      (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 2).prod (gaussianReal 0 1)) := by
    refine ⟨measurable_pi_iff.mpr fun i ↦ hrot_meas.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.pi_map_pi fun _ ↦ hrot_meas.aemeasurable]
    congr 1; funext _; exact measurePreserving_pair_rotation.map_eq
  have hmp3 : MeasurePreserving e
      (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 2).prod (gaussianReal 0 1))
      ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 2).prod
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)
      (fun _ ↦ gaussianReal 0 2) (fun _ ↦ gaussianReal 0 1)
  have hcomp := hasLaw_comp_of_mp (hmp3.comp (hmp2.comp hmp1)) hbase
  convert hcomp using 1
  funext p
  exact Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)

private lemma hasLaw_chiQuantile_cdf_gaussianReal (m : ℕ) :
    HasLaw (fun z : ℝ ↦ chiQuantile m (cdf (gaussianReal 0 1) z))
      (chiMeasure (m : ℝ) 1) (gaussianReal 0 1) := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_meas : Measurable (cdf (gaussianReal 0 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  refine ⟨((measurable_chiQuantile m).comp hcdf_meas).aemeasurable, ?_⟩
  change Measure.map (chiQuantile m ∘ cdf (gaussianReal 0 1)) (gaussianReal 0 1) = _
  rw [← Measure.map_map (measurable_chiQuantile m) hcdf_meas,
    Measure.cdf_map_eq_volume_restrict]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (hasLaw_chiQuantile m).map_eq

/-- **Exact joint Dumitriu--Edelman law**: under `airyCouplingMeasure`, the coupled pair
`(coupledDiag N, coupledSubdiag N)` has exact law `dumitriuEdelmanMeasure N`. -/
theorem hasLaw_coupledTridiag {N : ℕ} (hN : 1 ≤ N) :
    HasLaw (fun p : AiryCouplingSpace ↦ (coupledDiag N p, coupledSubdiag N p))
      (dumitriuEdelmanMeasure N) airyCouplingMeasure := by
  have hdZ := hasLaw_coupledDiag_gaussZ hN
  let proj : (Fin N → ℝ) → (Fin (N - 1) → ℝ) :=
    fun z i ↦ z ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)
  have hproj_law : Measure.map proj (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) =
      Measure.pi fun _ : Fin (N - 1) ↦ gaussianReal 0 1 := by
    have hinj : Function.Injective (fun i : Fin (N - 1) ↦
        (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)) := fun a b h ↦ by
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    have hind := (iIndepFun_pi (μ := fun _ : Fin N ↦ gaussianReal 0 1)
      (X := fun (_ : Fin N) (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)).precomp hinj
    have hlaw := hind.hasLaw_pi (μ := fun _ : Fin (N - 1) ↦ gaussianReal 0 1) fun i ↦
      ⟨(measurable_pi_apply (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)).aemeasurable,
        (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1)
          (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)).map_eq⟩
    exact hlaw.map_eq
  let trans : (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) :=
    fun z i ↦ chiQuantile (N - 1 - i.val) (cdf (gaussianReal 0 1) (z i))
  have htrans_coord (i : Fin (N - 1)) :
      Measurable (fun x : ℝ ↦ chiQuantile (N - 1 - i.val) (cdf (gaussianReal 0 1) x)) :=
    (measurable_chiQuantile _).comp (cdf (gaussianReal 0 1)).mono.measurable
  have htrans_meas : Measurable trans :=
    measurable_pi_iff.mpr fun i ↦ (htrans_coord i).comp (measurable_pi_apply i)
  have _ : ∀ i : Fin (N - 1),
      IsProbabilityMeasure (chiMeasure ((N - 1 - i.val : ℕ) : ℝ) 1) :=
    fun i ↦ isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
  have htrans_map : Measure.map trans (Measure.pi fun _ : Fin (N - 1) ↦ gaussianReal 0 1) =
      dumitriuEdelmanSubdiagMeasure N := by
    rw [Measure.pi_map_pi fun i ↦ (htrans_coord i).aemeasurable,
      dumitriuEdelmanSubdiagMeasure_def]
    congr 1; funext i
    exact (hasLaw_chiQuantile_cdf_gaussianReal (N - 1 - i.val)).map_eq
  have hmp_sub : MeasurePreserving (trans ∘ proj)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) (dumitriuEdelmanSubdiagMeasure N) :=
    ⟨htrans_meas.comp hproj_meas, by
      rw [← Measure.map_map htrans_meas hproj_meas, hproj_law, htrans_map]⟩
  have hmp_pair := (MeasurePreserving.id (dumitriuEdelmanDiagMeasure N)).prod hmp_sub
  have hcomp := hasLaw_comp_of_mp hmp_pair (by simpa [dumitriuEdelmanDiagMeasure_def] using hdZ)
  rw [dumitriuEdelmanMeasure_def]
  convert hcomp using 1
  funext p
  exact Prod.ext rfl (funext fun _ ↦ rfl)

theorem hasLaw_coupledDiag_coord {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    HasLaw (fun p : AiryCouplingSpace ↦ coupledDiag N p i)
      (gaussianReal 0 2) airyCouplingMeasure := by
  have h1 := hasLaw_comp_of_mp (measurePreserving_fst (μ := Measure.pi fun _ : Fin N ↦
    gaussianReal 0 2) (ν := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1))
    (hasLaw_coupledDiag_gaussZ hN)
  simpa using hasLaw_comp_of_mp (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 2) i) h1

theorem hasLaw_coupledGaussZ_coord {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    HasLaw (fun p : AiryCouplingSpace ↦ coupledGaussZ N p i)
      (gaussianReal 0 1) airyCouplingMeasure := by
  have h1 := hasLaw_comp_of_mp (measurePreserving_snd (μ := Measure.pi fun _ : Fin N ↦
    gaussianReal 0 2) (ν := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1))
    (hasLaw_coupledDiag_gaussZ hN)
  simpa using hasLaw_comp_of_mp (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i) h1

theorem hasLaw_coupledSubdiag_coord {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    HasLaw (fun p : AiryCouplingSpace ↦ coupledSubdiag N p i)
      (chiMeasure ((N - 1 - i.val : ℕ) : ℝ) 1) airyCouplingMeasure := by
  have _ : ∀ j : Fin (N - 1),
      IsProbabilityMeasure (chiMeasure ((N - 1 - j.val : ℕ) : ℝ) 1) :=
    fun j ↦ isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
  have htr := hasLaw_coupledTridiag hN
  rw [dumitriuEdelmanMeasure_def] at htr
  have h1 := hasLaw_comp_of_mp (measurePreserving_snd (μ := dumitriuEdelmanDiagMeasure N)
    (ν := dumitriuEdelmanSubdiagMeasure N)) htr
  rw [dumitriuEdelmanSubdiagMeasure_def] at h1
  simpa using hasLaw_comp_of_mp
    (measurePreserving_eval
      (fun j : Fin (N - 1) ↦ chiMeasure ((N - 1 - j.val : ℕ) : ℝ) 1) i) h1

/-- The coupling residuals `coupledCenteredRes N · i` are mutually independent across
`i : Fin (N - 1)`. -/
theorem iIndepFun_coupledCenteredRes {N : ℕ} (hN : 1 ≤ N) :
    iIndepFun (fun (i : Fin (N - 1)) (p : AiryCouplingSpace) ↦ coupledCenteredRes N p i)
      airyCouplingMeasure := by
  have hZ_law : HasLaw (coupledGaussZ N) (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)
      airyCouplingMeasure := by
    simpa using hasLaw_comp_of_mp
      (measurePreserving_snd (μ := Measure.pi fun _ : Fin N ↦ gaussianReal 0 2)
        (ν := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1))
      (hasLaw_coupledDiag_gaussZ hN)
  have hindZ : iIndepFun (fun (i : Fin N) (p : AiryCouplingSpace) ↦ coupledGaussZ N p i)
      airyCouplingMeasure := by
    change iIndepFun (fun i ↦ (fun f : Fin N → ℝ ↦ f i) ∘ coupledGaussZ N)
      airyCouplingMeasure
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦
      ((measurable_pi_apply i).comp (measurable_coupledGaussZ N)).aemeasurable]
    change Measure.map (coupledGaussZ N) airyCouplingMeasure =
      Measure.pi fun i ↦ Measure.map (fun p ↦ coupledGaussZ N p i) airyCouplingMeasure
    rw [hZ_law.map_eq]
    congr 1; funext i
    exact (hasLaw_coupledGaussZ_coord hN i).map_eq.symm
  have hinj : Function.Injective (fun i : Fin (N - 1) ↦
      (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)) := fun a b h ↦ by
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  have hindSub := hindZ.precomp hinj
  let g (i : Fin (N - 1)) (z : ℝ) : ℝ :=
    2 * (chiQuantile (N - 1 - i.val) (cdf (gaussianReal 0 1) z) -
      Real.sqrt ((N - 1 - i.val : ℕ) : ℝ)) -
      Real.sqrt 2 * z - coupledMeanShift (N - 1 - i.val)
  have hg_meas (i : Fin (N - 1)) : Measurable (g i) := by
    refine (((measurable_const.mul (((measurable_chiQuantile _).comp
      (cdf (gaussianReal 0 1)).mono.measurable).sub measurable_const)).sub
        (measurable_const.mul measurable_id)).sub measurable_const)
  exact hindSub.comp g hg_meas

/-! ### Exact tridiagonal quadratic form decomposition -/

/-- Airy-rescaled tridiagonal quadratic form `N^(2/3) * (2 ‖u‖² - ⟨u, H_N u⟩)`. -/
def airyTridiagForm (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ)
    (u : Fin N → ℝ) : ℝ :=
  (N : ℝ) ^ ((2 : ℝ) / 3) *
    (2 * ∑ i : Fin N, (u i) ^ 2 - dotProduct u ((tridiagMatrixScaled N d e).mulVec u))

/-- Definitional expansion of `ProbabilityTheory.airyTridiagForm`. -/
theorem airyTridiagForm_def (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ)
    (u : Fin N → ℝ) :
    airyTridiagForm N d e u =
      (N : ℝ) ^ ((2 : ℝ) / 3) *
        (2 * ∑ i : Fin N, (u i) ^ 2 - dotProduct u ((tridiagMatrixScaled N d e).mulVec u)) := by
  rfl

private lemma dotProduct_tridiagMatrix_mulVec (N : ℕ) (d : Fin N → ℝ)
    (e : Fin (N - 1) → ℝ) (u : Fin N → ℝ) :
    dotProduct u ((tridiagMatrix N d e).mulVec u) =
      ∑ i : Fin N, d i * (u i) ^ 2 +
        2 * ∑ i : Fin (N - 1),
          e i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by
  simp only [dotProduct, Matrix.mulVec]
  have hrow (i : Fin N) :
      u i * ∑ j : Fin N, tridiagMatrix N d e i j * u j =
        d i * (u i) ^ 2 +
        (if h : i.val + 1 < N then
          e ⟨i.val, Nat.lt_sub_of_add_lt h⟩ * u i * u ⟨i.val + 1, h⟩
          else 0) +
        (if h : 0 < i.val then e ⟨i.val - 1, by omega⟩ * u ⟨i.val - 1, by omega⟩ * u i
          else 0) := by
    rw [Finset.mul_sum]
    have hsplit (j : Fin N) :
        u i * (tridiagMatrix N d e i j * u j) =
          (if j = i then d i * (u i) ^ 2 else 0) +
          (if h : i.val + 1 < N ∧ j.val = i.val + 1 then
            e ⟨i.val, Nat.lt_sub_of_add_lt h.1⟩ * u i * u ⟨i.val + 1, h.1⟩ else 0) +
          (if h : 0 < i.val ∧ j.val + 1 = i.val then
            e ⟨i.val - 1, by omega⟩ * u ⟨i.val - 1, by omega⟩ * u i else 0) := by
      have hiN : i.val < N := i.isLt
      have hjN : j.val < N := j.isLt
      rw [tridiagMatrix_def]
      by_cases hij : i = j
      · subst hij
        have h1 : ¬ (i.val + 1 < N ∧ i.val = i.val + 1) := by omega
        have h2 : ¬ (0 < i.val ∧ i.val + 1 = i.val) := by omega
        simp only [ite_true, dite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          dite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]
        ring
      · have hne_ji : j ≠ i := Ne.symm hij
        by_cases hup : i.val + 1 = j.val
        · have h1 : i.val + 1 < N ∧ j.val = i.val + 1 := ⟨hup ▸ j.isLt, hup.symm⟩
          have h2 : ¬ (0 < i.val ∧ j.val + 1 = i.val) := by omega
          have hjeq : (⟨i.val + 1, h1.1⟩ : Fin N) = j := Fin.ext hup
          simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ji),
            dite_eq_left hup, dite_eq_left h1,
            dite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_add, add_zero, hjeq]
          ring
        · by_cases hdn : j.val + 1 = i.val
          · have h1 : ¬ (i.val + 1 < N ∧ j.val = i.val + 1) := by omega
            have h2 : 0 < i.val ∧ j.val + 1 = i.val := ⟨by omega, hdn⟩
            have hjeq : (⟨i.val - 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp only; omega)
            have heeq : (⟨j.val, by omega⟩ : Fin (N - 1)) = ⟨i.val - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ji),
              dite_eq_right_iff.mpr (fun h ↦ absurd h hup), dite_eq_left hdn,
              dite_eq_right_iff.mpr (fun h ↦ absurd h h1), dite_eq_left h2,
              zero_add, hjeq, heeq]
            ring
          · have h1 : ¬ (i.val + 1 < N ∧ j.val = i.val + 1) := by omega
            have h2 : ¬ (0 < i.val ∧ j.val + 1 = i.val) := by omega
            simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ji),
              dite_eq_right_iff.mpr (fun h ↦ absurd h hup),
              dite_eq_right_iff.mpr (fun h ↦ absurd h hdn),
              dite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              dite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_mul, mul_zero, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp
      · by_cases h : i.val + 1 < N
        · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.val + 1, h⟩]
          · simp [h]
          · intro j _ hj
            have hne : j.val ≠ i.val + 1 := fun heq ↦ hj (Fin.ext heq)
            simp [hne]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · rw [dite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
          exact Finset.sum_eq_zero fun j _ ↦ dite_eq_right_iff.mpr fun hc ↦ absurd hc.1 h
    · by_cases h : 0 < i.val
      · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · simp [h, Nat.sub_add_cancel h]
        · intro j _ hj
          have hne : j.val + 1 ≠ i.val := fun heq ↦ hj (Fin.ext (by dsimp only; omega))
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [dite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
        exact Finset.sum_eq_zero fun j _ ↦ dite_eq_right_iff.mpr fun hc ↦ absurd hc.1 h
  simp_rw [hrow, Finset.sum_add_distrib]
  have hdn_sum :
      ∑ i : Fin N, (if h : 0 < i.val then
        e ⟨i.val - 1, by omega⟩ * u ⟨i.val - 1, by omega⟩ * u i else 0) =
      ∑ i : Fin (N - 1),
        e i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
          u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N ↦ 0 < i.val) Finset.univ)]
    · refine Finset.sum_bij
        (fun i hi ↦ ⟨i.val - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        ext; have hv := congrArg Fin.val hab; dsimp only at hv; omega
      · intro j _
        refine ⟨⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, by ext; simp⟩
      · intro i hi
        have hpos : 0 < i.val := (Finset.mem_filter.mp hi).2
        rw [dite_eq_left hpos]
        have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin N) = i :=
          Fin.ext (Nat.sub_add_cancel hpos)
        rw [hi_eq]
    · intro i _ hi
      have hnot : ¬ (0 < i.val) := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hup_eq :
      ∑ i : Fin N, (if h : i.val + 1 < N then
        e ⟨i.val, Nat.lt_sub_of_add_lt h⟩ * u i * u ⟨i.val + 1, h⟩ else 0) =
      ∑ i : Fin (N - 1),
        e i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
          u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N ↦ i.val + 1 < N) Finset.univ)]
    · refine Finset.sum_bij
        (fun i hi ↦ ⟨i.val, Nat.lt_sub_of_add_lt (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; have hv := congrArg Fin.val hab; exact Fin.ext hv
      · intro j _
        refine ⟨⟨j.val, Nat.lt_of_lt_pred j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.add_lt_of_lt_sub j.isLt⟩, by ext; rfl⟩
      · intro i hi
        rw [dite_eq_left (Finset.mem_filter.mp hi).2]
    · intro i _ hi
      have hnot : ¬ (i.val + 1 < N) :=
        fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rw [hup_eq, hdn_sum]
  ring

theorem airyTridiagForm_eq_sum {N : ℕ} (hN : 1 ≤ N) (d : Fin N → ℝ)
    (e : Fin (N - 1) → ℝ) (u : Fin N → ℝ) :
    airyTridiagForm N d e u =
      (N : ℝ) ^ ((2 : ℝ) / 3) * (2 * ∑ i : Fin N, (u i) ^ 2) -
        (N : ℝ) ^ ((1 : ℝ) / 6) * (∑ i : Fin N, d i * (u i) ^ 2 +
          2 * ∑ i : Fin (N - 1),
            e i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
              u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  rw [airyTridiagForm_def, tridiagMatrixScaled_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_tridiagMatrix_mulVec]
  rw [mul_sub, ← mul_assoc ((N : ℝ) ^ ((2 : ℝ) / 3)) (Real.sqrt (N : ℝ))⁻¹,
    rpow_two_thirds_mul_inv_sqrt hN]

/-- Exact deterministic identity
`2 ∑ u_i² = u_0² + u_{N-1}² + ∑_{i < N - 1} (u_i² + u_{i+1}²)`. -/
theorem two_mul_sum_sq_eq {N : ℕ} (hN : 1 ≤ N) (u : Fin N → ℝ) :
    2 * ∑ i : Fin N, (u i) ^ 2 =
      (u ⟨0, hN⟩) ^ 2 + (u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ^ 2 +
        ∑ i : Fin (N - 1),
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by
  rw [Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin (N - 1), (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
      (u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ^ 2 = ∑ i : Fin N, (u i) ^ 2 := by
    have hsplit : (Finset.univ : Finset (Fin N)) =
        insert ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          (Finset.univ.erase ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) :=
      (Finset.insert_erase (Finset.mem_univ _)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _), add_comm]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ?_ ?_ ?_ ?_
    · intro i _
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    · intro a _ b _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
    · intro j hj
      have hne : j.val ≠ N - 1 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  have hs2 : (u ⟨0, hN⟩) ^ 2 +
      ∑ i : Fin (N - 1), (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 =
      ∑ i : Fin N, (u i) ^ 2 := by
    have hsplit : (Finset.univ : Finset (Fin N)) =
        insert ⟨0, hN⟩ (Finset.univ.erase ⟨0, hN⟩) :=
      (Finset.insert_erase (Finset.mem_univ _)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _)]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ?_ ?_ ?_ ?_
    · intro i _
      refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    · intro a _ b _ h; ext; have hv := congrArg Fin.val h; dsimp only at hv; omega
    · intro j hj
      have hne : j.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
      exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro _ _; rfl
  linarith

/-- Subdiagonal deterministic ratio `r_i = √(N - 1 - i) / √N`. -/
def airySubdiagRatio (N : ℕ) (i : Fin (N - 1)) : ℝ :=
  Real.sqrt ((N - 1 - i.val : ℕ) : ℝ) / Real.sqrt (N : ℝ)

theorem airySubdiagRatio_nonneg (N : ℕ) (i : Fin (N - 1)) : 0 ≤ airySubdiagRatio N i :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem airySubdiagRatio_le_one {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    airySubdiagRatio N i ≤ 1 := by
  rw [airySubdiagRatio, div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))]
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))

theorem one_sub_airySubdiagRatio_eq {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    1 - airySubdiagRatio N i =
      (((i.val + 1 : ℕ) : ℝ) / (N : ℝ)) / (1 + airySubdiagRatio N i) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < 1 + airySubdiagRatio N i := by linarith [airySubdiagRatio_nonneg N i]
  rw [eq_div_iff hden.ne']
  have hsq : (airySubdiagRatio N i) ^ 2 = ((N - 1 - i.val : ℕ) : ℝ) / (N : ℝ) := by
    rw [airySubdiagRatio, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hNpos.le]
  have hsub : 1 - (airySubdiagRatio N i) ^ 2 = ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
    rw [hsq]
    have hnat : ((N - 1 - i.val : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (by omega : N - 1 - i.val + (i.val + 1) = N)
    field_simp [hNpos.ne']
    linarith
  linarith

theorem airyMesh_inv_sq_mul_one_sub_ratio_ge {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    (1 / 2 : ℝ) * (((i.val + 1 : ℕ) : ℝ) * airyMesh N) ≤
      (airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i) := by
  rw [one_sub_airySubdiagRatio_eq hN i, airyMesh_inv_sq hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < 1 + airySubdiagRatio N i := by linarith [airySubdiagRatio_nonneg N i]
  have hden_le : 1 + airySubdiagRatio N i ≤ 2 := by linarith [airySubdiagRatio_le_one hN i]
  have hpow : (N : ℝ) ^ ((2 : ℝ) / 3) / (N : ℝ) = airyMesh N := by
    rw [airyMesh_def]
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_sub hNpos]
    congr 1; norm_num
  have hrew : (N : ℝ) ^ ((2 : ℝ) / 3) * ((((i.val + 1 : ℕ) : ℝ) / (N : ℝ)) /
      (1 + airySubdiagRatio N i)) =
      (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / (1 + airySubdiagRatio N i) := by
    rw [← hpow]; ring
  rw [hrew, le_div_iff₀ hden_pos]
  have hnn : 0 ≤ ((i.val + 1 : ℕ) : ℝ) * airyMesh N :=
    mul_nonneg (Nat.cast_nonneg _) (airyMesh_pos hN).le
  nlinarith

theorem airySubdiagRatio_ge_half {N : ℕ} (hN : 8 ≤ N) {i : Fin (N - 1)} (hi : i.val < N / 2) :
    (1 / 2 : ℝ) ≤ airySubdiagRatio N i := by
  rw [airySubdiagRatio, le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
  have hsq : (1 / 4 : ℝ) * (N : ℝ) ≤ ((N - 1 - i.val : ℕ) : ℝ) := by
    have hnat : N ≤ 4 * (N - 1 - i.val) := by omega
    have hcast : (N : ℝ) ≤ 4 * ((N - 1 - i.val : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), hsq4] at hsqrt
  exact hsqrt

/-- Deterministic positive quadratic form `Q_det(u)` for the Airy tridiagonal operator. -/
def airyDetForm (N : ℕ) (hN : 1 ≤ N) (u : Fin N → ℝ) : ℝ :=
  (airyMesh N)⁻¹ ^ 2 *
    ((u ⟨0, hN⟩) ^ 2 + (u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ^ 2 +
      ∑ i : Fin (N - 1),
        (airySubdiagRatio N i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (1 - airySubdiagRatio N i) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)))

/-- Definitional unfolding of `ProbabilityTheory.airyDetForm`. -/
theorem airyDetForm_def (N : ℕ) (hN : 1 ≤ N) (u : Fin N → ℝ) :
    airyDetForm N hN u = (airyMesh N)⁻¹ ^ 2 *
      ((u ⟨0, hN⟩) ^ 2 + (u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ^ 2 +
        ∑ i : Fin (N - 1),
          (airySubdiagRatio N i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (1 - airySubdiagRatio N i) *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) := by rfl

/-- Exact coupled decomposition of `airyTridiagForm` at cutoff `M ≤ N - 1`. -/
theorem airyTridiagForm_coupled_split {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (hM : M ≤ N - 1)
    (p : AiryCouplingSpace) (u : Fin N → ℝ) :
    airyTridiagForm N (coupledDiag N p) (coupledSubdiag N p) u =
      airyDetForm N hN u +
      (2 * (airyMesh N)⁻¹ * ∑ i : Fin (N - 1) with i.val < M,
        (airyWienerPath p.1 ((((i : ℕ) + 1 : ℕ) : ℝ) * airyMesh N) -
          airyWienerPath p.1 (((i : ℕ) : ℝ) * airyMesh N)) *
          (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
      ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
        coupledResidual N p i * (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
      ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
        coupledResidual N p i * (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) -
      ((N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
        (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
          ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
            (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)) +
      ((N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
        coupledSubdiagErr N p i *
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
      ((N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin N with M ≤ i.val,
        coupledDiag N p i * (u i) ^ 2) -
      (2 * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with M ≤ i.val,
        coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
          u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  have _ := hM
  rw [airyTridiagForm_eq_sum hN, airyDetForm, airyMesh_inv_sq hN]
  have hdet :
      (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((u ⟨0, hN⟩) ^ 2 + (u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ^ 2 +
        ∑ i : Fin (N - 1),
          (airySubdiagRatio N i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (1 - airySubdiagRatio N i) *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) =
      (N : ℝ) ^ ((2 : ℝ) / 3) * (2 * ∑ i : Fin N, (u i) ^ 2) -
        (N : ℝ) ^ ((1 : ℝ) / 6) * (2 * ∑ i : Fin (N - 1),
          Real.sqrt ((N - 1 - i.val : ℕ) : ℝ) *
            u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
    have hterm (i : Fin (N - 1)) :
        airySubdiagRatio N i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (1 - airySubdiagRatio N i) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) =
        ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) -
        2 * airySubdiagRatio N i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
          u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← add_sub_assoc, ← two_mul_sum_sq_eq hN u, mul_sub]
    congr 1
    rw [← rpow_two_thirds_mul_inv_sqrt hN, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [airySubdiagRatio, div_eq_mul_inv]
    ring
  rw [hdet]
  have hdiag_split :
      ∑ i : Fin N, coupledDiag N p i * (u i) ^ 2 =
        ∑ i : Fin (N - 1) with i.val < M,
          coupledDiag N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
        ∑ i : Fin N with M ≤ i.val, coupledDiag N p i * (u i) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.val < M)]
    congr 1
    · refine (Finset.sum_bij (fun i _ ↦ ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ?_ ?_ ?_ ?_).symm
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro a _ b _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
      · intro j hj
        have hlt : j.val < M := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp [not_lt]
  have hsub_split :
      ∑ i : Fin (N - 1),
          coupledSubdiag N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
        ∑ i : Fin (N - 1),
          Real.sqrt ((N - 1 - i.val : ℕ) : ℝ) * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ =
      ∑ i : Fin (N - 1) with i.val < M,
        coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
          u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ +
      ∑ i : Fin (N - 1) with M ≤ i.val,
        coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
          u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by
    rw [← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (N - 1) ↦ i.val < M)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [coupledSubdiagErr]; ring
    · refine Finset.sum_congr (by ext i; simp [not_lt]) fun i _ ↦ ?_
      rw [coupledSubdiagErr]; ring
  have hlow_id :
      2 * (airyMesh N)⁻¹ * ∑ i : Fin (N - 1) with i.val < M,
          (airyWienerPath p.1 ((((i : ℕ) + 1 : ℕ) : ℝ) * airyMesh N) -
            airyWienerPath p.1 (((i : ℕ) : ℝ) * airyMesh N)) *
            (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 -
        (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          coupledResidual N p i * (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 -
        (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          coupledResidual N p i * (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
        (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
            ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
              (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
        (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          coupledSubdiagErr N p i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 =
      -(N : ℝ) ^ ((1 : ℝ) / 6) *
        (∑ i : Fin (N - 1) with i.val < M,
          coupledDiag N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          2 * ∑ i : Fin (N - 1) with i.val < M,
            coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
              u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
    have hW_rewrite :
        2 * (airyMesh N)⁻¹ * ∑ i : Fin (N - 1) with i.val < M,
          (airyWienerPath p.1 ((((i : ℕ) + 1 : ℕ) : ℝ) * airyMesh N) -
            airyWienerPath p.1 (((i : ℕ) : ℝ) * airyMesh N)) *
            (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 =
        (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          (2 * coupledInc N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) *
            (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by
      have hh_pos : 0 < airyMesh N := airyMesh_pos hN
      have hfac : (airyMesh N)⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 6) / Real.sqrt (airyMesh N) := by
        rw [← airyMesh_inv_sqrt hN, div_eq_mul_inv, ← mul_inv, Real.mul_self_sqrt hh_pos.le]
      rw [hfac, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [coupledInc]
      ring
    rw [hW_rewrite]
    have hcomb :
        (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
            (2 * coupledInc N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) *
              (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 -
          (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
            coupledResidual N p i * (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 -
          (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
            coupledResidual N p i * (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
          (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
            (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
              ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
                (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
          (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
            coupledSubdiagErr N p i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 =
        (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          ((2 * coupledInc N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) *
              (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 -
            (1 / 2 : ℝ) * coupledResidual N p i * (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 -
            (1 / 2 : ℝ) * coupledResidual N p i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
            (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
              ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
                (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
            coupledSubdiagErr N p i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcomb]
    have hrhs :
        -(N : ℝ) ^ ((1 : ℝ) / 6) *
          (∑ i : Fin (N - 1) with i.val < M,
            coupledDiag N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
              (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            2 * ∑ i : Fin (N - 1) with i.val < M,
              coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
                u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) =
        (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          (-(coupledDiag N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
              (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            2 * (coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
              u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩))) := by
      rw [neg_mul, ← mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib, Finset.mul_sum]
    rw [hrhs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2W := neg_coupledDiag_sub_sqrt_two_mul_gaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hZhalf : coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2 =
        Real.sqrt 2 * coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / 2 := by
      field_simp [h2ne]; rw [Real.sq_sqrt zero_le_two]
    rw [← h2W, coupledResidual, hZhalf]
    ring
  have hsub_eq :
      ∑ i : Fin (N - 1),
          coupledSubdiag N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ =
        ∑ i : Fin (N - 1),
          Real.sqrt ((N - 1 - i.val : ℕ) : ℝ) * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ +
        ∑ i : Fin (N - 1) with i.val < M,
          coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ +
        ∑ i : Fin (N - 1) with M ≤ i.val,
          coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := by
    linarith [hsub_split]
  rw [hdiag_split, hsub_eq]
  linear_combination -hlow_id

/-! ### Moment bounds and fourth-moment inequality for independent sums -/

/-- The `χ_m` mean shift satisfies `|2 * E[χ_m - √m]| ≤ 2 / √m` for all `m ≥ 1`. -/
theorem abs_coupledMeanShift_le {m : ℕ} (hm : 1 ≤ m) :
    |coupledMeanShift m| ≤ 2 / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsm1_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have _ : IsProbabilityMeasure (chiMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure hm_pos.le zero_lt_one
  have hi1 : Integrable (fun x : ℝ ↦ x) (chiMeasure (m : ℝ) 1) := by
    simpa using integrable_pow_chiMeasure (m : ℝ) 1 1
  have hhi : ∫ x, x ∂chiMeasure (m : ℝ) 1 ≤ Real.sqrt (m : ℝ) := by
    simpa using integral_id_chiMeasure_le (k := (m : ℝ)) zero_le_one
  have hlo : (m : ℝ) / Real.sqrt ((m : ℝ) + 1) ≤ ∫ x, x ∂chiMeasure (m : ℝ) 1 := by
    simpa using mul_div_sqrt_add_one_le_integral_id_chiMeasure hm_pos.le zero_le_one
  have hshift_eq : coupledMeanShift m =
      -(2 * (Real.sqrt (m : ℝ) - ∫ x, x ∂chiMeasure (m : ℝ) 1)) := by
    rw [coupledMeanShift, integral_sub hi1 (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul]; ring
  rw [hshift_eq, abs_neg, abs_mul, abs_of_pos zero_lt_two,
    abs_of_nonneg (by linarith), le_div_iff₀ hsm_pos]
  have ha2 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have hb2 : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
    Real.mul_self_sqrt (by linarith)
  have hgap : (Real.sqrt (m : ℝ) - (m : ℝ) / Real.sqrt ((m : ℝ) + 1)) *
      Real.sqrt (m : ℝ) ≤ 1 := by
    have hmul : (Real.sqrt (m : ℝ) - (m : ℝ) / Real.sqrt ((m : ℝ) + 1)) *
        Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1) =
        (m : ℝ) * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)) := by
      field_simp [hsm1_pos.ne']; nlinarith [ha2]
    have hdiff_id : (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m : ℝ) + 1) + Real.sqrt (m : ℝ)) = 1 := by nlinarith [ha2, hb2]
    have hle_prod : (m : ℝ) * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)) ≤
        Real.sqrt ((m : ℝ) + 1) := by
      have hdiff_nn : 0 ≤ Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      have hm_le : (m : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) *
          (Real.sqrt ((m : ℝ) + 1) + Real.sqrt (m : ℝ)) := by
        nlinarith [hb2, mul_nonneg hsm1_pos.le hsm_pos.le]
      nlinarith [mul_le_mul_of_nonneg_right hm_le hdiff_nn, hdiff_id]
    nlinarith [hmul, hle_prod, hsm1_pos]
  nlinarith [hlo, hgap, hsm_pos]

private lemma pow_four_sub_le (a b : ℝ) : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (a - b)) h1 2
  have h3 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  nlinarith

private lemma integrable_pow_even_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * k)) (gaussianReal 0 v) := by
  rcases k with _ | k
  · simp
  · have h := (memLp_id_gaussianReal (μ := 0) (v := v)
        ((2 * (k + 1) : ℕ) : ℝ≥0)).integrable_norm_rpow (by positivity) ENNReal.coe_ne_top
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    have hk :
        (((2 * (k + 1) : ℕ) : ℝ≥0) : ℝ≥0∞).toReal = ((2 * (k + 1) : ℕ) : ℝ) := by
      rw [ENNReal.coe_toReal]; norm_cast
    dsimp only
    rw [Real.norm_eq_abs, id_eq, hk, Real.rpow_natCast, pow_mul, pow_mul, sq_abs]

theorem integral_pow_four_coupledDiag {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ∫ p, (coupledDiag N p i) ^ 4 ∂airyCouplingMeasure = 12 := by
  have hcomp := (hasLaw_coupledDiag_coord hN i).integral_comp (f := fun x : ℝ ↦ x ^ 4)
    (by fun_prop)
  have hg := integral_sub_pow_four_gaussianReal 0 2
  norm_num at hg
  simpa using hcomp.trans hg

theorem integral_pow_eight_coupledGaussZ {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    ∫ p, (coupledGaussZ N p i) ^ 8 ∂airyCouplingMeasure = 105 := by
  have hcomp := (hasLaw_coupledGaussZ_coord hN i).integral_comp (f := fun x : ℝ ↦ x ^ 8)
    (by fun_prop)
  have hg := integral_sub_pow_two_mul_gaussianReal 0 1 4
  have hdf : Nat.doubleFactorial (2 * 4 - 1) = 105 := by decide
  rw [hdf] at hg
  norm_num at hg
  simpa using hcomp.trans hg

theorem integral_pow_four_coupledSubdiagErr_le {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    ∫ p, (coupledSubdiagErr N p i) ^ 4 ∂airyCouplingMeasure ≤ 60 := by
  let m := N - 1 - i.val
  have hm : 1 ≤ m := by omega
  have hcomp := (hasLaw_coupledSubdiag_coord hN i).integral_comp
    (f := fun x : ℝ ↦ (x - Real.sqrt (m : ℝ)) ^ 4) (by fun_prop)
  dsimp only [Function.comp_apply] at hcomp
  have hcomp2 := (hasLaw_chiQuantile m).integral_comp
    (f := fun x : ℝ ↦ (Real.sqrt 2 * (x - Real.sqrt (m : ℝ))) ^ 4) (by fun_prop)
  dsimp only [Function.comp_apply] at hcomp2
  have h4eq : ∀ x : ℝ, (Real.sqrt 2 * (x - Real.sqrt (m : ℝ))) ^ 4 =
      4 * (x - Real.sqrt (m : ℝ)) ^ 4 := fun x ↦ by
    rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
  have hle : 4 * ∫ x, (x - Real.sqrt (m : ℝ)) ^ 4 ∂chiMeasure (m : ℝ) 1 ≤ 240 := by
    have hq := integral_pow_four_chiQuantile_le hm
    rw [hcomp2] at hq
    simp_rw [h4eq, integral_const_mul] at hq
    exact hq
  change ∫ p, (coupledSubdiag N p i - Real.sqrt (m : ℝ)) ^ 4 ∂airyCouplingMeasure ≤ 60
  rw [hcomp]; linarith

theorem integrable_pow_four_coupledDiag {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    Integrable (fun p ↦ (coupledDiag N p i) ^ 4) airyCouplingMeasure :=
  (hasLaw_coupledDiag_coord hN i).integrable_comp (integrable_pow_even_gaussianReal 2 2)

theorem integrable_pow_eight_coupledGaussZ {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    Integrable (fun p ↦ (coupledGaussZ N p i) ^ 8) airyCouplingMeasure :=
  (hasLaw_coupledGaussZ_coord hN i).integrable_comp (integrable_pow_even_gaussianReal 1 4)

theorem integrable_pow_four_coupledSubdiagErr {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    Integrable (fun p ↦ (coupledSubdiagErr N p i) ^ 4) airyCouplingMeasure := by
  let m := N - 1 - i.val
  have _ : IsProbabilityMeasure (chiMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
  have h1 :
      Integrable (fun x : ℝ ↦ (x - Real.sqrt (m : ℝ)) ^ 4) (chiMeasure (m : ℝ) 1) := by
    have hexp (x : ℝ) : (x - Real.sqrt (m : ℝ)) ^ 4 =
        x ^ 4 - 4 * Real.sqrt (m : ℝ) * x ^ 3 + 6 * (Real.sqrt (m : ℝ)) ^ 2 * x ^ 2 -
          4 * (Real.sqrt (m : ℝ)) ^ 3 * x + (Real.sqrt (m : ℝ)) ^ 4 := by ring
    simp_rw [hexp]
    have ha4 := integrable_pow_chiMeasure (m : ℝ) 1 4
    have ha3 := (integrable_pow_chiMeasure (m : ℝ) 1 3).const_mul (4 * Real.sqrt (m : ℝ))
    have ha2 := (integrable_pow_chiMeasure (m : ℝ) 1 2).const_mul (6 * (Real.sqrt (m : ℝ)) ^ 2)
    have ha1 := (integrable_pow_chiMeasure (m : ℝ) 1 1).const_mul (4 * (Real.sqrt (m : ℝ)) ^ 3)
    have h12 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * Real.sqrt (m : ℝ) * x ^ 3)
        (chiMeasure (m : ℝ) 1) := ha4.sub ha3
    have h123 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * Real.sqrt (m : ℝ) * x ^ 3 +
        6 * (Real.sqrt (m : ℝ)) ^ 2 * x ^ 2) (chiMeasure (m : ℝ) 1) := h12.add ha2
    have h1234 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * Real.sqrt (m : ℝ) * x ^ 3 +
        6 * (Real.sqrt (m : ℝ)) ^ 2 * x ^ 2 - 4 * (Real.sqrt (m : ℝ)) ^ 3 * x)
        (chiMeasure (m : ℝ) 1) := h123.sub (by simpa using ha1)
    exact h1234.add (integrable_const _)
  exact (hasLaw_coupledSubdiag_coord hN i).integrable_comp h1

private lemma coupledCenteredRes_pow_four_le (N : ℕ) (i : Fin (N - 1)) (p : AiryCouplingSpace) :
    (coupledCenteredRes N p i) ^ 4 ≤
      1024 * (coupledSubdiagErr N p i) ^ 4 +
      256 * (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4 +
      8 * (coupledMeanShift (N - 1 - i.val)) ^ 4 := by
  dsimp only [coupledCenteredRes, coupledResidual]
  have hstep1 := pow_four_sub_le (2 * coupledSubdiagErr N p i -
    Real.sqrt 2 * coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
    (coupledMeanShift (N - 1 - i.val))
  have hstep2 := pow_four_sub_le (2 * coupledSubdiagErr N p i)
    (Real.sqrt 2 * coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
  have hsq2 : (Real.sqrt 2) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
  have he1 : (2 * coupledSubdiagErr N p i) ^ 4 = 16 * (coupledSubdiagErr N p i) ^ 4 := by ring
  have he2 : (Real.sqrt 2 * coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4 =
      4 * (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4 := by
    rw [mul_pow, hsq2]
  linarith

theorem memLp_four_coupledCenteredRes {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    MemLp (fun p ↦ coupledCenteredRes N p i) 4 airyCouplingMeasure := by
  have hmeas : Measurable (fun p : AiryCouplingSpace ↦ coupledCenteredRes N p i) :=
    (measurable_pi_apply i).comp (measurable_coupledCenteredRes N)
  have hsub := integrable_pow_four_coupledSubdiagErr hN i
  have hZ4 : Integrable (fun p ↦ (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4)
      airyCouplingMeasure :=
    (hasLaw_coupledGaussZ_coord hN ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩).integrable_comp
      (integrable_pow_even_gaussianReal 1 2)
  have hdom : Integrable (fun p ↦ 1024 * (coupledSubdiagErr N p i) ^ 4 +
      256 * (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4 +
      8 * (coupledMeanShift (N - 1 - i.val)) ^ 4) airyCouplingMeasure :=
    ((hsub.const_mul 1024).add (hZ4.const_mul 256)).add (integrable_const _)
  have hint4 : Integrable (fun p ↦ (coupledCenteredRes N p i) ^ 4) airyCouplingMeasure := by
    refine hdom.mono' (hmeas.pow_const 4).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]
    exact coupledCenteredRes_pow_four_le N i p
  refine (integrable_norm_rpow_iff hmeas.aestronglyMeasurable (by norm_num) (by norm_num)).mp ?_
  refine hint4.congr (Eventually.of_forall fun p ↦ ?_)
  have h4 : ((4 : ℝ≥0∞)).toReal = ((4 : ℕ) : ℝ) := by norm_num
  dsimp only
  rw [h4, Real.rpow_natCast, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl,
    pow_mul, pow_mul, sq_abs]

theorem integral_coupledCenteredRes {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    ∫ p, coupledCenteredRes N p i ∂airyCouplingMeasure = 0 := by
  let m := N - 1 - i.val
  have _ : IsProbabilityMeasure (chiMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) zero_lt_one
  have hsub_int : Integrable (fun p ↦ coupledSubdiagErr N p i) airyCouplingMeasure := by
    have hi1 : Integrable (fun x : ℝ ↦ x) (chiMeasure (m : ℝ) 1) := by
      simpa using integrable_pow_chiMeasure (m : ℝ) 1 1
    have h1 : Integrable (fun x : ℝ ↦ x - Real.sqrt (m : ℝ)) (chiMeasure (m : ℝ) 1) :=
      hi1.sub (integrable_const _)
    exact (hasLaw_coupledSubdiag_coord hN i).integrable_comp h1
  have hZ_int : Integrable (fun p ↦ coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
      airyCouplingMeasure :=
    (hasLaw_coupledGaussZ_coord hN ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩).integrable_comp
      (memLp_id_gaussianReal 1 |>.integrable le_rfl)
  have hZ_zero :
      ∫ p, coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ ∂airyCouplingMeasure =
        0 := by
    simpa [integral_id_gaussianReal] using
      (hasLaw_coupledGaussZ_coord hN ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩).integral_eq
  have hsub_eq : ∫ p, coupledSubdiagErr N p i ∂airyCouplingMeasure =
      ∫ x, (x - Real.sqrt (m : ℝ)) ∂chiMeasure (m : ℝ) 1 :=
    (hasLaw_coupledSubdiag_coord hN i).integral_comp (f := fun x : ℝ ↦ x - Real.sqrt (m : ℝ))
      (by fun_prop)
  have hres_int : Integrable (fun p ↦ 2 * coupledSubdiagErr N p i -
      Real.sqrt 2 * coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) airyCouplingMeasure :=
    (hsub_int.const_mul 2).sub (hZ_int.const_mul (Real.sqrt 2))
  dsimp only [coupledCenteredRes, coupledResidual]
  rw [integral_sub hres_int (integrable_const _),
    integral_sub (hsub_int.const_mul 2) (hZ_int.const_mul (Real.sqrt 2)),
    integral_const_mul, integral_const_mul, integral_const, hZ_zero, hsub_eq]
  simp only [coupledMeanShift, probReal_univ, one_smul, mul_zero, sub_zero]
  dsimp only [m]
  exact sub_self _

theorem integral_pow_four_coupledCenteredRes_le {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    ∫ p, (coupledCenteredRes N p i) ^ 4 ∂airyCouplingMeasure ≤ 65000 := by
  let m := N - 1 - i.val
  have hm : 1 ≤ m := by omega
  have hsub := integrable_pow_four_coupledSubdiagErr hN i
  have hsub_bd := integral_pow_four_coupledSubdiagErr_le hN i
  have hZ4_int :
      Integrable (fun p ↦ (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4)
        airyCouplingMeasure :=
    (hasLaw_coupledGaussZ_coord hN ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩).integrable_comp
      (integrable_pow_even_gaussianReal 1 2)
  have hZ4_eq :
      ∫ p, (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4 ∂airyCouplingMeasure =
        3 := by
    have h := (hasLaw_coupledGaussZ_coord hN ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩).integral_comp
      (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
    simpa using h.trans (by simpa using integral_sub_pow_four_gaussianReal 0 1)
  have hmean_bd : |coupledMeanShift m| ≤ 2 := by
    have h1 := abs_coupledMeanShift_le hm
    have hsq : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have hdiv : 2 / Real.sqrt (m : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hmean4 : (coupledMeanShift m) ^ 4 ≤ 16 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hmean_bd 4
    have hev : |coupledMeanShift m| ^ 4 = (coupledMeanShift m) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    linarith
  have h12_int : Integrable (fun p ↦ 1024 * (coupledSubdiagErr N p i) ^ 4 +
      256 * (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4) airyCouplingMeasure :=
    (hsub.const_mul 1024).add (hZ4_int.const_mul 256)
  have hdom : Integrable (fun p ↦ 1024 * (coupledSubdiagErr N p i) ^ 4 +
      256 * (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4 +
      8 * (coupledMeanShift m) ^ 4) airyCouplingMeasure := h12_int.add (integrable_const _)
  have hint4 : Integrable (fun p ↦ (coupledCenteredRes N p i) ^ 4) airyCouplingMeasure := by
    have h := (memLp_four_coupledCenteredRes hN i).integrable_norm_rpow (by norm_num) (by norm_num)
    refine h.congr (Eventually.of_forall fun p ↦ ?_)
    have h4 : ((4 : ℝ≥0∞)).toReal = ((4 : ℕ) : ℝ) := by norm_num
    dsimp only
    rw [h4, Real.rpow_natCast, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl,
      pow_mul, pow_mul, sq_abs]
  calc ∫ p, (coupledCenteredRes N p i) ^ 4 ∂airyCouplingMeasure
      ≤ ∫ p, (1024 * (coupledSubdiagErr N p i) ^ 4 +
          256 * (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4 +
          8 * (coupledMeanShift m) ^ 4) ∂airyCouplingMeasure :=
        integral_mono hint4 hdom (coupledCenteredRes_pow_four_le N i)
    _ = 1024 * ∫ p, (coupledSubdiagErr N p i) ^ 4 ∂airyCouplingMeasure +
        256 * ∫ p, (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 4
          ∂airyCouplingMeasure +
        8 * (coupledMeanShift m) ^ 4 := by
        rw [integral_add h12_int (integrable_const _),
          integral_add (hsub.const_mul 1024) (hZ4_int.const_mul 256),
          integral_const_mul, integral_const_mul, integral_const]
        simp only [probReal_univ, one_smul]
    _ ≤ 1024 * 60 + 256 * 3 + 8 * 16 := by linarith
    _ ≤ 65000 := by norm_num

/-- Variance bound connecting `coupledCenteredRes` directly to the `L²(0, 1)` quantile error. -/
theorem variance_coupledCenteredRes_le {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    Var[fun p ↦ coupledCenteredRes N p i; airyCouplingMeasure] ≤
      2 * ∫ u in Ioo (0 : ℝ) 1,
        (Real.sqrt 2 * (chiQuantile (N - 1 - i.val) u -
          Real.sqrt ((N - 1 - i.val : ℕ) : ℝ)) - gaussQuantile u) ^ 2 := by
  let m := N - 1 - i.val
  have hmem2 : MemLp (fun p ↦ coupledCenteredRes N p i) 2 airyCouplingMeasure :=
    (memLp_four_coupledCenteredRes hN i).mono_exponent (by norm_num)
  have hvar_eq : Var[fun p ↦ coupledCenteredRes N p i; airyCouplingMeasure] =
      ∫ p, (coupledCenteredRes N p i) ^ 2 ∂airyCouplingMeasure := by
    rw [variance_eq_sub hmem2, integral_coupledCenteredRes hN i]
    simp
  have hres_mem2 : MemLp (fun p ↦ coupledResidual N p i) 2 airyCouplingMeasure := by
    have heq : (fun p ↦ coupledResidual N p i) =
        (fun p ↦ coupledCenteredRes N p i + coupledMeanShift m) := by
      funext p; dsimp only [coupledCenteredRes]; ring
    rw [heq]
    exact hmem2.add (memLp_const _)
  have hres_sq_int : Integrable (fun p ↦ (coupledResidual N p i) ^ 2) airyCouplingMeasure :=
    hres_mem2.integrable_sq
  have hres_int : Integrable (fun p ↦ coupledResidual N p i) airyCouplingMeasure :=
    hres_mem2.integrable one_le_two
  have hvar_le : ∫ p, (coupledCenteredRes N p i) ^ 2 ∂airyCouplingMeasure ≤
      ∫ p, (coupledResidual N p i) ^ 2 ∂airyCouplingMeasure := by
    have hres_mean : ∫ p, coupledResidual N p i ∂airyCouplingMeasure = coupledMeanShift m := by
      have h0 := integral_coupledCenteredRes hN i
      dsimp only [coupledCenteredRes] at h0
      rw [integral_sub hres_int (integrable_const _), integral_const] at h0
      simp only [probReal_univ, one_smul] at h0
      linarith
    have hsub1 : Integrable (fun p ↦ (coupledResidual N p i) ^ 2 -
        2 * coupledMeanShift m * coupledResidual N p i) airyCouplingMeasure :=
      hres_sq_int.sub (hres_int.const_mul _)
    have hexp (p : AiryCouplingSpace) :
        (coupledCenteredRes N p i) ^ 2 =
          (coupledResidual N p i) ^ 2 - 2 * coupledMeanShift m * coupledResidual N p i +
            (coupledMeanShift m) ^ 2 := by
      dsimp only [coupledCenteredRes]; ring
    simp_rw [hexp]
    rw [integral_add hsub1 (integrable_const _), integral_sub hres_sq_int (hres_int.const_mul _),
      integral_const_mul, integral_const, hres_mean]
    simp only [probReal_univ, one_smul]
    nlinarith [sq_nonneg (coupledMeanShift m)]
  rw [hvar_eq]
  refine hvar_le.trans ?_
  let f (z : ℝ) : ℝ :=
    (2 * (chiQuantile m (cdf (gaussianReal 0 1) z) - Real.sqrt (m : ℝ)) - Real.sqrt 2 * z) ^ 2
  have hf_meas : Measurable f :=
    ((measurable_const.mul (((measurable_chiQuantile m).comp
      (cdf (gaussianReal 0 1)).mono.measurable).sub measurable_const)).sub
      (measurable_const.mul measurable_id)).pow_const 2
  have hpush := (hasLaw_coupledGaussZ_coord hN ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩).integral_comp
    hf_meas.aestronglyMeasurable
  have hcomp_eq : ∫ p, (coupledResidual N p i) ^ 2 ∂airyCouplingMeasure =
      ∫ z, f z ∂gaussianReal 0 1 := hpush
  rw [hcomp_eq]
  let g (u : ℝ) : ℝ :=
    2 * (Real.sqrt 2 * (chiQuantile m u - Real.sqrt (m : ℝ)) - gaussQuantile u) ^ 2
  have hg_meas : Measurable g :=
    measurable_const.mul (((measurable_const.mul
      ((measurable_chiQuantile m).sub measurable_const)).sub
        measurable_gaussQuantile).pow_const 2)
  have hae : f =ᵐ[gaussianReal 0 1] fun z ↦ g (cdf (gaussianReal 0 1) z) := by
    filter_upwards [Measure.quantile_cdf_ae (gaussianReal 0 1)] with z hz
    dsimp only [f, g]
    rw [gaussQuantile_def, show (gaussianReal 0 1).quantile (cdf (gaussianReal 0 1) z) = z from hz]
    ring_nf
    rw [Real.sq_sqrt zero_le_two]
    ring
  rw [integral_congr_ae hae]
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_meas : Measurable (cdf (gaussianReal 0 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  have hmap_int : ∫ z, g (cdf (gaussianReal 0 1) z) ∂gaussianReal 0 1 =
      ∫ u, g u ∂(gaussianReal 0 1).map (cdf (gaussianReal 0 1)) :=
    (integral_map hcdf_meas.aemeasurable hg_meas.aestronglyMeasurable).symm
  rw [hmap_int, Measure.cdf_map_eq_volume_restrict, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  dsimp only [g]
  rw [integral_const_mul]

/-- Fourth-moment bound for sums of mutually independent centered `L⁴` variables:
`E[(∑_{j < m} Y_j)^4] ≤ 3 * m² * C`. -/
theorem integral_pow_four_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hmeas : ∀ j, Measurable (Y j)) {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hL4 : ∀ j < m, MemLp (Y j) 4 P)
    (hmean : ∀ j < m, ∫ ω, Y j ω ∂P = 0)
    (hbd : ∀ j < m, ∫ ω, (Y j ω) ^ 4 ∂P ≤ C) :
    ∫ ω, (∑ j ∈ Finset.range m, Y j ω) ^ 4 ∂P ≤ 3 * (m : ℝ) ^ 2 * C := by
  have hsq_le_sqrt (j : ℕ) (hj : j < m) : ∫ ω, (Y j ω) ^ 2 ∂P ≤ Real.sqrt C := by
    have h4 : Integrable (fun ω ↦ (Y j ω) ^ 4) P := by
      have h := (hL4 j hj).integrable_norm_rpow (by norm_num) (by norm_num)
      refine h.congr (Eventually.of_forall fun ω ↦ ?_)
      have h4' : ((4 : ℝ≥0∞)).toReal = ((4 : ℕ) : ℝ) := by norm_num
      dsimp only
      rw [h4', Real.rpow_natCast, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl,
        pow_mul, pow_mul, sq_abs]
    have hcs : (∫ ω, (Y j ω) ^ 2 ∂P) ^ 2 ≤ ∫ ω, ((Y j ω) ^ 2) ^ 2 ∂P := by
      have hsub := variance_nonneg (fun ω ↦ (Y j ω) ^ 2) P
      have hmem2 : MemLp (fun ω ↦ (Y j ω) ^ 2) 2 P := by
        refine (integrable_norm_rpow_iff ((hmeas j).pow_const 2).aestronglyMeasurable
          (by norm_num) (by norm_num)).mp (h4.congr (Eventually.of_forall fun ω ↦ ?_))
        have h2' : ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) := by norm_num
        dsimp only
        rw [h2', Real.rpow_natCast, Real.norm_eq_abs, sq_abs]; ring
      rw [variance_eq_sub hmem2] at hsub
      simp only [Pi.pow_apply] at hsub
      linarith
    have hpow : ∫ ω, ((Y j ω) ^ 2) ^ 2 ∂P ≤ C := by
      simpa [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using hbd j hj
    exact Real.le_sqrt_of_sq_le (hcs.trans hpow)
  suffices hmain : ∀ k ≤ m,
      MemLp (fun ω ↦ ∑ j ∈ Finset.range k, Y j ω) 4 P ∧
      ∫ ω, (∑ j ∈ Finset.range k, Y j ω) ∂P = 0 ∧
      ∫ ω, (∑ j ∈ Finset.range k, Y j ω) ^ 2 ∂P ≤ (k : ℝ) * Real.sqrt C ∧
      ∫ ω, (∑ j ∈ Finset.range k, Y j ω) ^ 4 ∂P ≤ 3 * (k : ℝ) ^ 2 * C from
    (hmain m le_rfl).2.2.2
  intro k hk
  induction k with
  | zero => refine ⟨memLp_const 0, by simp, by simp, by simp⟩
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    have ⟨hS_L4, hS_mean, hS2_le, hS4_le⟩ := ih (Nat.le_of_succ_le hk)
    let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, Y j ω
    have hS_meas : Measurable S := Finset.measurable_sum _ fun j _ ↦ hmeas j
    have hX_L4 : MemLp (Y k) 4 P := hL4 k hk_lt
    have hS_L2 : MemLp S 2 P := hS_L4.mono_exponent (by norm_num)
    have hX_L2 : MemLp (Y k) 2 P := hX_L4.mono_exponent (by norm_num)
    have hS_L1 : Integrable S P := hS_L2.integrable one_le_two
    have hX_L1 : Integrable (Y k) P := hX_L2.integrable one_le_two
    have hindSX : IndepFun S (Y k) P := by
      convert hind.indepFun_sum_range_succ hmeas k using 1; funext ω; simp [S]
    have hS2_int : Integrable (fun ω ↦ (S ω) ^ 2) P := hS_L2.integrable_sq
    have hX2_int : Integrable (fun ω ↦ (Y k ω) ^ 2) P := hX_L2.integrable_sq
    have hS3_int : Integrable (fun ω ↦ (S ω) ^ 3) P := by
      have h := (hS_L4.mono_exponent (show (3 : ℝ≥0∞) ≤ 4 by norm_num)).integrable_norm_rpow
        (by norm_num) (by norm_num)
      refine h.mono' (hS_meas.pow_const 3).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [show ((3 : ℝ≥0∞)).toReal = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_pow]
    have hX3_int : Integrable (fun ω ↦ (Y k ω) ^ 3) P := by
      have h := (hX_L4.mono_exponent (show (3 : ℝ≥0∞) ≤ 4 by norm_num)).integrable_norm_rpow
        (by norm_num) (by norm_num)
      refine h.mono' ((hmeas k).pow_const 3).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [show ((3 : ℝ≥0∞)).toReal = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_pow]
    have hS4_int : Integrable (fun ω ↦ (S ω) ^ 4) P := by
      have h := hS_L4.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h.congr (Eventually.of_forall fun ω ↦ ?_)
      have h4' : ((4 : ℝ≥0∞)).toReal = ((4 : ℕ) : ℝ) := by norm_num
      dsimp only; rw [h4', Real.rpow_natCast, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl,
        pow_mul, pow_mul, sq_abs]
    have hX4_int : Integrable (fun ω ↦ (Y k ω) ^ 4) P := by
      have h := hX_L4.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h.congr (Eventually.of_forall fun ω ↦ ?_)
      have h4' : ((4 : ℝ≥0∞)).toReal = ((4 : ℕ) : ℝ) := by norm_num
      dsimp only; rw [h4', Real.rpow_natCast, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl,
        pow_mul, pow_mul, sq_abs]
    have hSX_int : Integrable (fun ω ↦ S ω * Y k ω) P := hindSX.integrable_mul hS_L1 hX_L1
    have hind31 := hindSX.comp (measurable_id.pow_const 3) measurable_id
    have hind22 := hindSX.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hind13 := hindSX.comp measurable_id (measurable_id.pow_const 3)
    have hS3X_int : Integrable (fun ω ↦ (S ω) ^ 3 * Y k ω) P :=
      hind31.integrable_mul hS3_int hX_L1
    have hS2X2_int : Integrable (fun ω ↦ (S ω) ^ 2 * (Y k ω) ^ 2) P :=
      hind22.integrable_mul hS2_int hX2_int
    have hSX3_int : Integrable (fun ω ↦ S ω * (Y k ω) ^ 3) P :=
      hind13.integrable_mul hS_L1 hX3_int
    have hSX_zero : ∫ ω, S ω * Y k ω ∂P = 0 := by
      rw [hindSX.integral_fun_mul_eq_mul_integral hS_L1.aestronglyMeasurable
        hX_L1.aestronglyMeasurable, hmean k hk_lt, mul_zero]
    have hS3X_zero : ∫ ω, (S ω) ^ 3 * Y k ω ∂P = 0 := by
      have h := hind31.integral_fun_mul_eq_mul_integral hS3_int.aestronglyMeasurable
        hX_L1.aestronglyMeasurable
      dsimp only [Function.comp_apply, id_eq] at h; rw [h, hmean k hk_lt, mul_zero]
    have hSX3_zero : ∫ ω, S ω * (Y k ω) ^ 3 ∂P = 0 := by
      have h := hind13.integral_fun_mul_eq_mul_integral hS_L1.aestronglyMeasurable
        hX3_int.aestronglyMeasurable
      dsimp only [Function.comp_apply, id_eq] at h; rw [h, hS_mean, zero_mul]
    have hS2X2_eq : ∫ ω, (S ω) ^ 2 * (Y k ω) ^ 2 ∂P =
        (∫ ω, (S ω) ^ 2 ∂P) * (∫ ω, (Y k ω) ^ 2 ∂P) := by
      simpa only [Function.comp_apply, id_eq] using
        hind22.integral_fun_mul_eq_mul_integral hS2_int.aestronglyMeasurable
          hX2_int.aestronglyMeasurable
    have hsum_succ (ω : Ω) : ∑ j ∈ Finset.range (k + 1), Y j ω = S ω + Y k ω :=
      Finset.sum_range_succ _ k
    simp_rw [hsum_succ]
    refine ⟨hS_L4.add hX_L4, by rw [integral_add hS_L1 hX_L1, hS_mean, hmean k hk_lt, add_zero],
      ?_, ?_⟩
    · simp_rw [show ∀ ω, (S ω + Y k ω) ^ 2 = (S ω) ^ 2 + 2 * (S ω * Y k ω) + (Y k ω) ^ 2
        from fun _ ↦ by ring]
      have hi_a : Integrable (fun ω ↦ (S ω) ^ 2 + 2 * (S ω * Y k ω)) P :=
        hS2_int.add (hSX_int.const_mul 2)
      rw [integral_add hi_a hX2_int, integral_add hS2_int (hSX_int.const_mul 2),
        integral_const_mul, hSX_zero]
      have hXk2 := hsq_le_sqrt k hk_lt; push_cast; linarith
    · simp_rw [show ∀ ω, (S ω + Y k ω) ^ 4 = (S ω) ^ 4 + 4 * ((S ω) ^ 3 * Y k ω) +
        6 * ((S ω) ^ 2 * (Y k ω) ^ 2) + 4 * (S ω * (Y k ω) ^ 3) + (Y k ω) ^ 4
        from fun _ ↦ by ring]
      have ha1 : Integrable (fun ω ↦ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * Y k ω)) P :=
        hS4_int.add (hS3X_int.const_mul 4)
      have ha2 : Integrable (fun ω ↦ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * Y k ω) +
          6 * ((S ω) ^ 2 * (Y k ω) ^ 2)) P := ha1.add (hS2X2_int.const_mul 6)
      have ha3 : Integrable (fun ω ↦ (S ω) ^ 4 + 4 * ((S ω) ^ 3 * Y k ω) +
          6 * ((S ω) ^ 2 * (Y k ω) ^ 2) + 4 * (S ω * (Y k ω) ^ 3)) P :=
        ha2.add (hSX3_int.const_mul 4)
      rw [integral_add ha3 hX4_int, integral_add ha2 (hSX3_int.const_mul 4),
        integral_add ha1 (hS2X2_int.const_mul 6), integral_add hS4_int (hS3X_int.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hS3X_zero, hSX3_zero, hS2X2_eq]
      have hXk2 := hsq_le_sqrt k hk_lt; have hXk4 := hbd k hk_lt
      have hprod_le : (∫ ω, (S ω) ^ 2 ∂P) * (∫ ω, (Y k ω) ^ 2 ∂P) ≤ (k : ℝ) * C :=
        (mul_le_mul hS2_le hXk2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans
          (le_of_eq (by rw [mul_assoc, Real.mul_self_sqrt hC]))
      push_cast; nlinarith

end ProbabilityTheory
