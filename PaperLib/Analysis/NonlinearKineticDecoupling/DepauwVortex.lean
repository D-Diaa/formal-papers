module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Unit-Square Depauw Quarter-Turn Vortex and Exact Measure-Preserving Flow

Construction (under standard Lean axioms) of the unit-square Depauw cellular vortex on
$[-1/2, 1/2]^2 \subset \mathbb{R}^2$, its exact piecewise-affine measure-preserving flow $\Phi_s$
(which performs an exact $90^\circ$ counterclockwise rotation at $s = 2$ and leaves
$\partial [-1/2, 1/2]^2$ pointwise fixed), and its distributional slab transport identity for
$C^1$ spacetime test functions.

## Main declarations

- `MeasureTheory.depauwUnitVortex`, `MeasureTheory.depauwUnitVortex_def`,
  `MeasureTheory.norm_depauwUnitVortex_le`, `MeasureTheory.measurable_depauwUnitVortex`.
- `MeasureTheory.depauwUnitFlow`, `MeasureTheory.depauwUnitFlow_zero`,
  `MeasureTheory.depauwUnitFlow_add`, `MeasureTheory.depauwUnitFlow_two`,
  `MeasureTheory.depauwUnitFlow_neg_two`, `MeasureTheory.measurable_depauwUnitFlow`.
- `MeasureTheory.depauwUnitOpenSquare`, `MeasureTheory.measurableSet_depauwUnitOpenSquare`,
  `MeasureTheory.depauwUnitFlow_slab_transport_eq`.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: 2D Euclidean Coordinates and Measure-Preserving Identification -/

section Coordinates

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def e2Mk (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma e2Mk_apply_zero (a b : ℝ) : e2Mk a b 0 = a := rfl

private lemma e2Mk_apply_one (a b : ℝ) : e2Mk a b 1 = b := rfl

private lemma e2Mk_smul (r a b : ℝ) : r • e2Mk a b = e2Mk (r * a) (r * b) := by
  ext i; fin_cases i <;> simp [e2Mk]

private lemma e2Mk_zero : e2Mk 0 0 = 0 := by ext i; fin_cases i <;> simp [e2Mk]

private lemma norm_e2Mk_zero_right (a : ℝ) : ‖e2Mk a 0‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e2Mk, Real.sqrt_sq_eq_abs]

private lemma norm_e2Mk_zero_left (b : ℝ) : ‖e2Mk 0 b‖ = |b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e2Mk, Real.sqrt_sq_eq_abs]

private lemma continuous_e2Mk : Continuous (fun p : ℝ × ℝ ↦ e2Mk p.1 p.2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

private lemma hasDerivAt_e2Mk {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ e2Mk (f s) (g s)) (e2Mk f' g') t :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption)

private noncomputable def e2MeasEquiv : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

private lemma e2MeasEquiv_symm_apply (p : ℝ × ℝ) : e2MeasEquiv.symm p = e2Mk p.1 p.2 := by
  ext i; fin_cases i <;> rfl

private lemma volume_preserving_e2MeasEquiv :
    MeasurePreserving e2MeasEquiv (volume : Measure E2) (volume.prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

end Coordinates

/-! ### Section 2: Unit-Square Depauw Vortex and Its Exact Quarter-Turn Flow -/

section UnitVortex

/-- The unit-square Depauw quarter-turn vortex on $[-1/2, 1/2]^2 \subset \mathbb{R}^2$:
$(0, x_0)$ on the horizontal sectors $|x_1| < |x_0| \le 1/2$, $(-x_1, 0)$ on the vertical sectors
$|x_0| \le |x_1| \le 1/2$, and $0$ outside $[-1/2, 1/2]^2$. -/
@[expose] noncomputable def depauwUnitVortex (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if |x 1| < |x 0| ∧ |x 0| ≤ 1 / 2 then WithLp.toLp 2 ![0, x 0]
  else if |x 0| ≤ |x 1| ∧ |x 1| ≤ 1 / 2 then WithLp.toLp 2 ![-x 1, 0]
  else 0

/-- Definitional equality for `depauwUnitVortex`. -/
theorem depauwUnitVortex_def (x : EuclideanSpace ℝ (Fin 2)) :
    depauwUnitVortex x =
      if |x 1| < |x 0| ∧ |x 0| ≤ 1 / 2 then WithLp.toLp 2 ![0, x 0]
      else if |x 0| ≤ |x 1| ∧ |x 1| ≤ 1 / 2 then WithLp.toLp 2 ![-x 1, 0]
      else 0 := rfl

/-- Uniform norm bound $\|w(x)\| \le 1/2$ for the unit-square Depauw vortex. -/
theorem norm_depauwUnitVortex_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖depauwUnitVortex x‖ ≤ 1 / 2 := by
  unfold depauwUnitVortex; split_ifs with h1 h2
  · exact (norm_e2Mk_zero_left (x 0)).trans_le h1.2
  · exact ((norm_e2Mk_zero_right (-x 1)).trans (abs_neg _)).trans_le h2.2
  · norm_num

/-- Measurability of the unit-square Depauw vortex `depauwUnitVortex`. -/
theorem measurable_depauwUnitVortex : Measurable depauwUnitVortex := by
  have h0 : Measurable (fun x : E2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun x : E2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have ha0 := continuous_abs.measurable.comp h0; have ha1 := continuous_abs.measurable.comp h1
  unfold depauwUnitVortex
  exact Measurable.ite ((measurableSet_lt ha1 ha0).inter (measurableSet_le ha0 measurable_const))
    (continuous_e2Mk.measurable.comp (measurable_const.prodMk h0))
    (Measurable.ite ((measurableSet_le ha0 ha1).inter (measurableSet_le ha1 measurable_const))
      (continuous_e2Mk.measurable.comp (h1.neg.prodMk measurable_const)) measurable_const)

private noncomputable def wrap8 (θ : ℝ) : ℝ := θ - 8 * (⌊θ / 8⌋ : ℝ)

private lemma wrap8_nonneg (θ : ℝ) : 0 ≤ wrap8 θ := by
  unfold wrap8; linarith [Int.floor_le (θ / 8)]

private lemma wrap8_lt_eight (θ : ℝ) : wrap8 θ < 8 := by
  unfold wrap8; linarith [Int.lt_floor_add_one (θ / 8)]

private lemma wrap8_add_eight (θ : ℝ) : wrap8 (θ + 8) = wrap8 θ := by
  unfold wrap8; rw [show (θ + 8) / 8 = θ / 8 + 1 by ring, Int.floor_add_one]; push_cast; ring

private lemma wrap8_eq_self {θ : ℝ} (h0 : 0 ≤ θ) (h8 : θ < 8) : wrap8 θ = θ := by
  have hfl : ⌊θ / 8⌋ = 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  simp [wrap8, hfl]

private lemma wrap8_eight : wrap8 8 = 0 := by
  simpa [wrap8_eq_self (le_refl 0) (by norm_num : (0 : ℝ) < 8)] using wrap8_add_eight 0

/-- 8-periodic curve tracing $\partial[-1, 1]^2$ counterclockwise at unit speed. -/
private noncomputable def sqPath (θ : ℝ) : E2 :=
  let τ := wrap8 θ
  if τ < 2 then e2Mk 1 (τ - 1) else if τ < 4 then e2Mk (3 - τ) 1
  else if τ < 6 then e2Mk (-1) (5 - τ) else e2Mk (τ - 7) (-1)

private lemma sqPath_add_eight (θ : ℝ) : sqPath (θ + 8) = sqPath θ := by
  simp [sqPath, wrap8_add_eight]

private noncomputable def rot90CLM : E2 →L[ℝ] E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![-(EuclideanSpace.proj (1 : Fin 2)), EuclideanSpace.proj (0 : Fin 2)])

private lemma rot90CLM_apply (x : E2) : rot90CLM x = e2Mk (-x 1) (x 0) := by
  ext i; fin_cases i <;> rfl

private noncomputable def rot90LIE : E2 ≃ₗᵢ[ℝ] E2 where
  toLinearEquiv :=
    { toLinearMap := rot90CLM.toLinearMap
      invFun := fun x ↦ e2Mk (x 1) (-x 0)
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp [rot90CLM_apply, e2Mk]
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp [rot90CLM_apply, e2Mk] }
  norm_map' x := by
    change ‖rot90CLM x‖ = ‖x‖
    rw [rot90CLM_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [e2Mk, add_comm]

private lemma wrap8_add_two (θ : ℝ) :
    wrap8 (θ + 2) = if wrap8 θ < 6 then wrap8 θ + 2 else wrap8 θ - 6 := by
  have h0 := wrap8_nonneg θ; have h8 := wrap8_lt_eight θ
  have hθ : θ = wrap8 θ + 8 * (⌊θ / 8⌋ : ℝ) := by simp [wrap8]
  split_ifs with h6
  · have hfl : ⌊(θ + 2) / 8⌋ = ⌊θ / 8⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    unfold wrap8; rw [hfl]; linarith
  · have hfl : ⌊(θ + 2) / 8⌋ = ⌊θ / 8⌋ + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold wrap8; rw [hfl]; push_cast; linarith

private lemma sqPath_add_two (θ : ℝ) : sqPath (θ + 2) = rot90CLM (sqPath θ) := by
  rw [rot90CLM_apply]; have h0 := wrap8_nonneg θ; have h8 := wrap8_lt_eight θ
  set τ := wrap8 θ; simp only [sqPath, wrap8_add_two]
  change (if (if τ < 6 then τ + 2 else τ - 6) < 2 then _ else _) = _
  split_ifs <;> ext i <;> fin_cases i <;> simp [e2Mk] <;> linarith

private lemma sqPath_sub_two (θ : ℝ) : sqPath (θ - 2) = rot90LIE.symm (sqPath θ) := by
  apply rot90LIE.injective; simp [rot90LIE, ← sqPath_add_two]

private noncomputable def sqPathDerivR (θ : ℝ) : E2 :=
  let τ := wrap8 θ
  if τ < 2 then e2Mk 0 1 else if τ < 4 then e2Mk (-1) 0
  else if τ < 6 then e2Mk 0 (-1) else e2Mk 1 0

private lemma sqPathDerivR_add_two (θ : ℝ) :
    sqPathDerivR (θ + 2) = rot90CLM (sqPathDerivR θ) := by
  rw [rot90CLM_apply]; have h0 := wrap8_nonneg θ; have h8 := wrap8_lt_eight θ
  set τ := wrap8 θ; simp only [sqPathDerivR, wrap8_add_two]
  change (if (if τ < 6 then τ + 2 else τ - 6) < 2 then _ else _) = _
  split_ifs <;> ext i <;> fin_cases i <;> simp [e2Mk] <;> linarith

private lemma wrap8_shift_of_mem {θ θ' : ℝ} (hlo : 0 ≤ wrap8 θ + (θ' - θ))
    (hhi : wrap8 θ + (θ' - θ) < 8) : wrap8 θ' = wrap8 θ + (θ' - θ) := by
  have hθ : θ = wrap8 θ + 8 * (⌊θ / 8⌋ : ℝ) := by simp [wrap8]
  have hfl : ⌊θ' / 8⌋ = ⌊θ / 8⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  unfold wrap8 at *; rw [hfl]; ring

private lemma hasDerivWithinAt_sqPath_right_step {θ : ℝ}
    (h : HasDerivWithinAt sqPath (sqPathDerivR θ) (Set.Ioi θ) θ) :
    HasDerivWithinAt sqPath (sqPathDerivR (θ + 2)) (Set.Ioi (θ + 2)) (θ + 2) := by
  have hsub : HasDerivWithinAt (fun s : ℝ ↦ s - 2) 1 (Set.Ioi (θ + 2)) (θ + 2) :=
    ((hasDerivAt_id (θ + 2)).sub_const 2).hasDerivWithinAt
  have h' : HasDerivWithinAt (rot90CLM ∘ sqPath) (rot90CLM (sqPathDerivR θ))
      (Set.Ioi (θ + 2 - 2)) (θ + 2 - 2) := by
    simpa only [add_sub_cancel_right] using rot90CLM.hasFDerivAt.comp_hasDerivWithinAt θ h
  have h1 := h'.scomp (θ + 2) hsub fun s hs ↦ show θ + 2 - 2 < s - 2 by linarith [hs.out]
  rw [one_smul] at h1; rw [sqPathDerivR_add_two]
  exact h1.congr (fun s _ ↦ by simpa [Function.comp_def] using sqPath_add_two (s - 2))
    (by simp [sqPath_add_two])

private lemma hasDerivWithinAt_sqPath_right (θ : ℝ) :
    HasDerivWithinAt sqPath (sqPathDerivR θ) (Set.Ioi θ) θ := by
  have hbase : ∀ φ : ℝ, wrap8 φ < 2 →
      HasDerivWithinAt sqPath (sqPathDerivR φ) (Set.Ioi φ) φ := fun φ h2 ↦ by
    have h0 := wrap8_nonneg φ
    have hd : HasDerivAt (fun s : ℝ ↦ e2Mk 1 (wrap8 φ - 1 + (s - φ))) (e2Mk 0 1) φ := by
      simpa using hasDerivAt_e2Mk (hasDerivAt_const φ 1)
        (((hasDerivAt_id φ).sub_const φ).const_add (wrap8 φ - 1))
    simp only [sqPathDerivR, h2, ↓reduceIte]
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [sqPath, h2])
    filter_upwards [Ioo_mem_nhdsGT (by linarith : φ < φ + (2 - wrap8 φ))] with s hs
    have hw := wrap8_shift_of_mem (θ := φ) (θ' := s) (by linarith [hs.1]) (by linarith [hs.2])
    simp only [sqPath, hw, show wrap8 φ + (s - φ) < 2 by linarith [hs.2], ↓reduceIte]; congr 1; ring
  have h0 := wrap8_nonneg θ; have h8 := wrap8_lt_eight θ
  by_cases c2 : wrap8 θ < 2
  · exact hbase θ c2
  · by_cases c4 : wrap8 θ < 4
    · have hw := wrap8_shift_of_mem (θ := θ) (θ' := θ - 2) (by linarith) (by linarith)
      simpa using hasDerivWithinAt_sqPath_right_step (hbase (θ - 2) (by linarith))
    · by_cases c6 : wrap8 θ < 6
      · have hw := wrap8_shift_of_mem (θ := θ) (θ' := θ - 4) (by linarith) (by linarith)
        simpa [show θ - 4 + 2 + 2 = θ by ring] using hasDerivWithinAt_sqPath_right_step
          (hasDerivWithinAt_sqPath_right_step (hbase (θ - 4) (by linarith)))
      · have hw := wrap8_shift_of_mem (θ := θ) (θ' := θ - 6) (by linarith) (by linarith)
        simpa [show θ - 6 + 2 + 2 + 2 = θ by ring] using hasDerivWithinAt_sqPath_right_step
          (hasDerivWithinAt_sqPath_right_step
            (hasDerivWithinAt_sqPath_right_step (hbase (θ - 6) (by linarith))))

private lemma continuous_sqPath : Continuous sqPath := by
  have hstep : ∀ θ : ℝ, ContinuousAt sqPath θ → ContinuousAt sqPath (θ + 2) := fun θ h ↦ by
    have hsub : ContinuousAt (fun s : ℝ ↦ s - 2) (θ + 2) :=
      (continuous_id.sub continuous_const).continuousAt
    have hsq : ContinuousAt (fun s : ℝ ↦ sqPath (s - 2)) (θ + 2) :=
      ContinuousAt.comp (g := sqPath) (f := fun s : ℝ ↦ s - 2) (by simpa using h) hsub
    have h1 : ContinuousAt (fun s : ℝ ↦ rot90CLM (sqPath (s - 2))) (θ + 2) :=
      rot90CLM.continuous.continuousAt.comp hsq
    exact h1.congr (Filter.Eventually.of_forall fun s ↦ by
      simpa using (sqPath_add_two (s - 2)).symm)
  have hbase : ∀ φ : ℝ, wrap8 φ < 2 → ContinuousAt sqPath φ := fun φ h2 ↦ by
    have h0 := wrap8_nonneg φ
    by_cases hz : wrap8 φ = 0
    · refine continuousAt_iff_continuous_left'_right'.mpr
        ⟨?_, (hasDerivWithinAt_sqPath_right φ).continuousWithinAt⟩
      have hL : ContinuousWithinAt (fun s : ℝ ↦ e2Mk (s - φ + 1) (-1)) (Set.Iio φ) φ :=
        (continuous_e2Mk.comp (((continuous_id.sub continuous_const).add continuous_const).prodMk
          continuous_const)).continuousWithinAt
      refine hL.congr_of_eventuallyEq ?_ (by simp [sqPath, hz])
      filter_upwards [Ioo_mem_nhdsLT (by linarith : φ - 2 < φ)] with s hs
      have hφ : φ = 8 * (⌊φ / 8⌋ : ℝ) := by simp [wrap8] at hz; linarith
      have hfl : ⌊s / 8⌋ = ⌊φ / 8⌋ - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩
      have hw : wrap8 s = s - φ + 8 := by unfold wrap8; rw [hfl]; push_cast; linarith
      simp only [sqPath, hw, show ¬ s - φ + 8 < 2 by linarith [hs.1],
        show ¬ s - φ + 8 < 4 by linarith [hs.1], show ¬ s - φ + 8 < 6 by linarith [hs.1],
        ↓reduceIte]; congr 1; ring
    · have hpos : 0 < wrap8 φ := lt_of_le_of_ne h0 (Ne.symm hz)
      have hc : ContinuousAt (fun s : ℝ ↦ e2Mk 1 (wrap8 φ - 1 + (s - φ))) φ :=
        (continuous_e2Mk.comp (continuous_const.prodMk
          (continuous_const.add (continuous_id.sub continuous_const)))).continuousAt
      refine hc.congr ?_
      filter_upwards [Ioo_mem_nhds (by linarith : φ - wrap8 φ < φ)
        (by linarith : φ < φ + (2 - wrap8 φ))] with s hs
      have hw := wrap8_shift_of_mem (θ := φ) (θ' := s) (by linarith [hs.1]) (by linarith [hs.2])
      simp only [sqPath, hw, show wrap8 φ + (s - φ) < 2 by linarith [hs.2], ↓reduceIte]
      congr 1; ring
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  have h0 := wrap8_nonneg θ; have h8 := wrap8_lt_eight θ
  by_cases c2 : wrap8 θ < 2
  · exact hbase θ c2
  · by_cases c4 : wrap8 θ < 4
    · have hw := wrap8_shift_of_mem (θ := θ) (θ' := θ - 2) (by linarith) (by linarith)
      simpa using hstep (θ - 2) (hbase (θ - 2) (by linarith))
    · by_cases c6 : wrap8 θ < 6
      · have hw := wrap8_shift_of_mem (θ := θ) (θ' := θ - 4) (by linarith) (by linarith)
        simpa [show θ - 4 + 2 + 2 = θ by ring] using
          hstep _ (hstep (θ - 4) (hbase _ (by linarith)))
      · have hw := wrap8_shift_of_mem (θ := θ) (θ' := θ - 6) (by linarith) (by linarith)
        simpa [show θ - 6 + 2 + 2 + 2 = θ by ring] using
          hstep _ (hstep _ (hstep (θ - 6) (hbase _ (by linarith))))

private lemma depauwUnitVortex_smul_sqPath {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (h0 : wrap8 θ ≠ 0) (h2 : wrap8 θ ≠ 2) (h4 : wrap8 θ ≠ 4) (h6 : wrap8 θ ≠ 6) :
    depauwUnitVortex (r • sqPath θ) = r • sqPathDerivR θ := by
  set τ := wrap8 θ with hτ_def; have hlo := wrap8_nonneg θ; have hhi := wrap8_lt_eight θ
  have hle : |r| ≤ 1 / 2 := by rwa [abs_of_pos hr0]
  have hlt : ∀ u : ℝ, |u| < 1 → |r * u| < |r| := fun u hu ↦ by
    rw [abs_mul, abs_of_pos hr0]; nlinarith
  unfold depauwUnitVortex sqPath sqPathDerivR; simp only [← hτ_def]
  by_cases c2 : τ < 2
  · have hu := hlt (τ - 1) (abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hlo h0.symm], by linarith⟩)
    simp only [c2, ↓reduceIte, e2Mk_smul, e2Mk_apply_zero, e2Mk_apply_one,
      mul_one, mul_zero, hu, hle, and_self]; rfl
  · have hgt2 : 2 < τ := lt_of_le_of_ne (not_lt.mp c2) h2.symm
    by_cases c4 : τ < 4
    · have hu := hlt (3 - τ) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      simp only [c2, c4, ↓reduceIte, e2Mk_smul, e2Mk_apply_zero, e2Mk_apply_one,
        mul_one, mul_neg_one, mul_zero, not_lt.mpr hu.le, hu.le, hle, and_self, false_and]; rfl
    · have hgt4 : 4 < τ := lt_of_le_of_ne (not_lt.mp c4) h4.symm
      by_cases c6 : τ < 6
      · have hu := hlt (5 - τ) (abs_lt.mpr ⟨by linarith, by linarith⟩)
        simp only [c2, c4, c6, ↓reduceIte, e2Mk_smul, e2Mk_apply_zero, e2Mk_apply_one,
          mul_neg_one, mul_zero, abs_neg, hu, hle, and_self]; rfl
      · have hgt6 : 6 < τ := lt_of_le_of_ne (not_lt.mp c6) h6.symm
        have hu := hlt (τ - 7) (abs_lt.mpr ⟨by linarith, by linarith⟩)
        simp only [c2, c4, c6, ↓reduceIte, e2Mk_smul, e2Mk_apply_zero, e2Mk_apply_one,
          mul_neg_one, mul_one, mul_zero, abs_neg, not_lt.mpr hu.le, hu.le, hle,
          and_self, false_and, neg_neg]; rfl

/-- Inverse angular coordinate on $[-1/2, 1/2]^2 \setminus \{0\}$. -/
private noncomputable def sqAngle (x : E2) : ℝ :=
  if |x 1| < |x 0| then if 0 < x 0 then 1 + x 1 / x 0 else 5 + x 1 / x 0
  else if 0 < x 1 then 3 - x 0 / x 1 else 7 - x 0 / x 1

private lemma sqPath_sqAngle {x : E2} (hx : 0 < max |x 0| |x 1|) :
    max |x 0| |x 1| • sqPath (sqAngle x) = x := by
  unfold sqAngle; by_cases h : |x 1| < |x 0|
  · simp only [h, ↓reduceIte, max_eq_left h.le]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ by simp [h0] at h; linarith [abs_nonneg (x 1)]
    by_cases hp : 0 < x 0
    · simp only [hp, ↓reduceIte, abs_of_pos hp]
      have hd : |x 1 / x 0| < 1 := by
        rw [abs_div, abs_of_pos hp, div_lt_one hp]; rwa [abs_of_pos hp] at h
      have hw := wrap8_eq_self (θ := 1 + x 1 / x 0)
        (by linarith [(abs_lt.mp hd).1]) (by linarith [(abs_lt.mp hd).2])
      simp only [sqPath, hw, show 1 + x 1 / x 0 < 2 by linarith [(abs_lt.mp hd).2],
        ↓reduceIte, e2Mk_smul]; ext i; fin_cases i <;> simp [e2Mk]; field_simp
    · have hn : x 0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hx0
      simp only [hp, ↓reduceIte, abs_of_neg hn]
      have hd : |x 1 / x 0| < 1 := by
        rw [abs_div, abs_of_neg hn, div_lt_one (neg_pos.mpr hn)]; rwa [abs_of_neg hn] at h
      have hw := wrap8_eq_self (θ := 5 + x 1 / x 0)
        (by linarith [(abs_lt.mp hd).1]) (by linarith [(abs_lt.mp hd).2])
      simp only [sqPath, hw, show ¬ (5 + x 1 / x 0 < 2) by linarith [(abs_lt.mp hd).1],
        show ¬ (5 + x 1 / x 0 < 4) by linarith [(abs_lt.mp hd).1],
        show 5 + x 1 / x 0 < 6 by linarith [(abs_lt.mp hd).2], ↓reduceIte, e2Mk_smul]
      ext i; fin_cases i <;> simp [e2Mk]; field_simp
  · simp only [h, ↓reduceIte, max_eq_right (not_lt.mp h)]
    have hx1 : x 1 ≠ 0 := fun h0 ↦ by
      rw [max_eq_right (not_lt.mp h), h0, abs_zero] at hx; exact lt_irrefl 0 hx
    by_cases hp : 0 < x 1
    · simp only [hp, ↓reduceIte, abs_of_pos hp]
      have hd : |x 0 / x 1| ≤ 1 := by
        rw [abs_div, abs_of_pos hp, div_le_one hp]; rwa [not_lt, abs_of_pos hp] at h
      have hw := wrap8_eq_self (θ := 3 - x 0 / x 1)
        (by linarith [(abs_le.mp hd).2]) (by linarith [(abs_le.mp hd).1])
      rcases eq_or_lt_of_le (abs_le.mp hd).1 with heq | hlt
      · have hx0eq : x 0 = -x 1 := by field_simp at heq; linarith
        rw [sqPath, hw, show 3 - x 0 / x 1 = 4 by rw [hx0eq, neg_div, div_self hp.ne']; norm_num]
        simp only [show ¬ ((4 : ℝ) < 2) by norm_num, show ¬ ((4 : ℝ) < 4) by norm_num,
          show (4 : ℝ) < 6 by norm_num, ↓reduceIte, e2Mk_smul]
        ext i; fin_cases i <;> simp [e2Mk, hx0eq]; ring
      · simp only [sqPath, hw, show ¬ (3 - x 0 / x 1 < 2) by linarith [(abs_le.mp hd).2],
          show 3 - x 0 / x 1 < 4 by linarith, ↓reduceIte, e2Mk_smul]
        ext i; fin_cases i <;> simp [e2Mk]; field_simp
    · have hn : x 1 < 0 := lt_of_le_of_ne (not_lt.mp hp) hx1
      simp only [hp, ↓reduceIte, abs_of_neg hn]
      have hd : |x 0 / x 1| ≤ 1 := by
        rw [abs_div, abs_of_neg hn, div_le_one (neg_pos.mpr hn)]; rwa [not_lt, abs_of_neg hn] at h
      rcases eq_or_lt_of_le (abs_le.mp hd).1 with heq | hlt
      · have hx0eq : x 0 = -x 1 := by field_simp at heq; linarith
        have hw : wrap8 (7 - x 0 / x 1) = 0 := by
          rw [show 7 - x 0 / x 1 = 8 by rw [hx0eq, neg_div, div_self hn.ne]; norm_num, wrap8_eight]
        simp only [sqPath, hw, show (0 : ℝ) < 2 by norm_num, ↓reduceIte, e2Mk_smul]
        ext i; fin_cases i <;> simp [e2Mk, hx0eq]
      · have hw := wrap8_eq_self (θ := 7 - x 0 / x 1) (by linarith [(abs_le.mp hd).2]) (by linarith)
        simp only [sqPath, hw, show ¬ (7 - x 0 / x 1 < 2) by linarith [(abs_le.mp hd).2],
          show ¬ (7 - x 0 / x 1 < 4) by linarith [(abs_le.mp hd).2],
          show ¬ (7 - x 0 / x 1 < 6) by linarith [(abs_le.mp hd).2], ↓reduceIte, e2Mk_smul]
        ext i; fin_cases i <;> simp [e2Mk]; field_simp

/-- Exact measure-preserving flow of `depauwUnitVortex` on $[-1/2, 1/2]^2$, acting as the identity
outside $[-1/2, 1/2]^2$ and rotating concentric square shells counterclockwise at speed $r$. -/
noncomputable def depauwUnitFlow (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let r := max |x 0| |x 1|
  if 0 < r ∧ r ≤ 1 / 2 then r • sqPath (sqAngle x + s) else x

private lemma max_abs_sqPath (θ : ℝ) : max |sqPath θ 0| |sqPath θ 1| = 1 := by
  have h0 := wrap8_nonneg θ; have h8 := wrap8_lt_eight θ
  set τ := wrap8 θ with hτ_def; unfold sqPath; simp only [← hτ_def]
  split_ifs <;> simp only [e2Mk_apply_zero, e2Mk_apply_one, abs_neg, abs_one] <;>
    first | exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          | exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma sqAngle_smul_sqPath {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∃ k : ℤ, sqAngle (r • sqPath θ) = θ + 8 * k := by
  set τ := wrap8 θ with hτ_def; have h0 := wrap8_nonneg θ; have h8 := wrap8_lt_eight θ
  have hθ : τ = θ - 8 * (⌊θ / 8⌋ : ℝ) := by simp [hτ_def, wrap8]
  suffices hτ : sqAngle (r • sqPath θ) = τ ∨ (τ = 0 ∧ sqAngle (r • sqPath θ) = 8) by
    rcases hτ with h1 | ⟨h1, h2⟩
    · exact ⟨-⌊θ / 8⌋, by push_cast; linarith⟩
    · exact ⟨1 - ⌊θ / 8⌋, by push_cast; linarith⟩
  unfold sqAngle sqPath; simp only [← hτ_def]
  by_cases c2 : τ < 2
  · simp only [c2, ↓reduceIte, e2Mk_smul, e2Mk_apply_zero, e2Mk_apply_one, mul_one]
    by_cases hz : τ = 0
    · right; refine ⟨hz, ?_⟩
      simp only [hz, zero_sub, mul_neg_one, abs_neg, lt_self_iff_false, ↓reduceIte,
        not_lt.mpr (neg_nonpos.mpr hr.le)]; field_simp; norm_num
    · left
      have hlt : |r * (τ - 1)| < |r| := by
        rw [abs_mul, abs_of_pos hr]
        have : |τ - 1| < 1 := abs_lt.mpr ⟨by linarith [lt_of_le_of_ne h0 (Ne.symm hz)], by linarith⟩
        nlinarith
      simp only [hlt, hr, ↓reduceIte]; field_simp; ring
  · by_cases c4 : τ < 4
    · left
      have hle : ¬ (|r| < |r * (3 - τ)|) := by
        rw [not_lt, abs_mul, abs_of_pos hr]
        have : |3 - τ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩; nlinarith
      simp only [c2, c4, ↓reduceIte, e2Mk_smul, e2Mk_apply_zero, e2Mk_apply_one, mul_one, hle, hr]
      field_simp; ring
    · by_cases c6 : τ < 6
      · left
        simp only [c2, c4, c6, ↓reduceIte, e2Mk_smul, e2Mk_apply_zero, e2Mk_apply_one, mul_neg_one]
        by_cases h4 : τ = 4
        · simp only [h4, show (5 : ℝ) - 4 = 1 by norm_num, mul_one, abs_neg,
            lt_self_iff_false, ↓reduceIte, hr]; field_simp; norm_num
        · have hlt : |r * (5 - τ)| < |-r| := by
            rw [abs_neg, abs_mul, abs_of_pos hr]
            have : |5 - τ| < 1 :=
              abs_lt.mpr ⟨by linarith, by linarith [lt_of_le_of_ne (not_lt.mp c4) (Ne.symm h4)]⟩
            nlinarith
          simp only [hlt, not_lt.mpr (neg_nonpos.mpr hr.le), ↓reduceIte]; field_simp; ring
      · left
        have hle : ¬ (|-r| < |r * (τ - 7)|) := by
          rw [not_lt, abs_neg, abs_mul, abs_of_pos hr]
          have : |τ - 7| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩; nlinarith
        simp only [c2, c4, c6, ↓reduceIte, e2Mk_smul, e2Mk_apply_zero, e2Mk_apply_one, mul_neg_one,
          hle, not_lt.mpr (neg_nonpos.mpr hr.le)]; field_simp; ring

private lemma sqPath_add_eight_mul_int (θ : ℝ) (k : ℤ) : sqPath (θ + 8 * k) = sqPath θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show θ + 8 * ((n : ℤ) + 1 : ℤ) = (θ + 8 * (n : ℤ)) + 8 by push_cast; ring,
      sqPath_add_eight, ih]
  | pred n ih =>
    rw [show θ + 8 * (-(n : ℤ) - 1 : ℤ) = (θ + 8 * (-(n : ℤ) : ℤ)) - 8 by push_cast; ring,
      ← sqPath_add_eight (_ - 8), sub_add_cancel, ih]

private lemma depauwUnitFlow_smul_sqPath {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (s θ : ℝ) :
    depauwUnitFlow s (r • sqPath θ) = r • sqPath (θ + s) := by
  have hmax : max |(r • sqPath θ) 0| |(r • sqPath θ) 1| = r := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr0,
      ← mul_max_of_nonneg _ _ hr0.le, max_abs_sqPath, mul_one]
  unfold depauwUnitFlow; simp only [hmax, hr0, hr1, and_self, ↓reduceIte]
  obtain ⟨k, hk⟩ := sqAngle_smul_sqPath hr0 θ
  rw [hk, show θ + 8 * (k : ℝ) + s = (θ + s) + 8 * (k : ℝ) by ring, sqPath_add_eight_mul_int]

/-- At time $0$, `depauwUnitFlow` is the identity. -/
@[simp]
theorem depauwUnitFlow_zero (x : EuclideanSpace ℝ (Fin 2)) : depauwUnitFlow 0 x = x := by
  unfold depauwUnitFlow; dsimp only; split_ifs with h
  · simpa using sqPath_sqAngle h.1
  · rfl

private lemma eq_zero_of_not_pos_max_abs {x : E2} (h0 : ¬ 0 < max |x 0| |x 1|) : x = 0 := by
  have hm : max |x 0| |x 1| = 0 :=
    le_antisymm (not_lt.mp h0) (le_trans (abs_nonneg _) (le_max_left _ _))
  ext i; fin_cases i
  · exact abs_eq_zero.mp (le_antisymm (hm ▸ le_max_left _ _) (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm (hm ▸ le_max_right _ _) (abs_nonneg _))

/-- Semigroup property of `depauwUnitFlow` on $[-1/2, 1/2]^2$. -/
theorem depauwUnitFlow_add {x : EuclideanSpace ℝ (Fin 2)} (hx : max |x 0| |x 1| ≤ 1 / 2)
    (s₁ s₂ : ℝ) : depauwUnitFlow s₁ (depauwUnitFlow s₂ x) = depauwUnitFlow (s₁ + s₂) x := by
  by_cases h0 : 0 < max |x 0| |x 1|
  · conv_lhs => rw [← sqPath_sqAngle h0]
    conv_rhs => rw [← sqPath_sqAngle h0]
    simp only [depauwUnitFlow_smul_sqPath h0 hx, add_assoc, add_comm s₂ s₁]
  · rw [eq_zero_of_not_pos_max_abs h0]; simp [depauwUnitFlow]

/-- At time $s = 2$, `depauwUnitFlow` rotates $[-1/2, 1/2]^2$ counterclockwise by $90^\circ$. -/
theorem depauwUnitFlow_two {x : EuclideanSpace ℝ (Fin 2)} (hx : max |x 0| |x 1| ≤ 1 / 2) :
    depauwUnitFlow 2 x = WithLp.toLp 2 ![-x 1, x 0] := by
  unfold depauwUnitFlow; dsimp only; by_cases h0 : 0 < max |x 0| |x 1|
  · simp only [h0, hx, and_self, ↓reduceIte, sqPath_add_two]
    rw [← map_smul, sqPath_sqAngle h0, rot90CLM_apply]; rfl
  · rw [eq_zero_of_not_pos_max_abs h0]; simpa [e2Mk] using e2Mk_zero.symm

/-- At time $s = -2$, `depauwUnitFlow` rotates $[-1/2, 1/2]^2$ clockwise by $90^\circ$. -/
theorem depauwUnitFlow_neg_two {x : EuclideanSpace ℝ (Fin 2)} (hx : max |x 0| |x 1| ≤ 1 / 2) :
    depauwUnitFlow (-2) x = WithLp.toLp 2 ![x 1, -x 0] := by
  unfold depauwUnitFlow; dsimp only; by_cases h0 : 0 < max |x 0| |x 1|
  · simp only [h0, hx, and_self, ↓reduceIte, ← sub_eq_add_neg, sqPath_sub_two, ← map_smul,
      sqPath_sqAngle h0]; rfl
  · rw [eq_zero_of_not_pos_max_abs h0]; simpa [e2Mk] using e2Mk_zero.symm

/-- Joint measurability of `depauwUnitFlow` on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem measurable_depauwUnitFlow :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ depauwUnitFlow p.1 p.2) := by
  have h0 : Measurable (fun p : ℝ × E2 ↦ p.2 0) :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).measurable
  have h1 : Measurable (fun p : ℝ × E2 ↦ p.2 1) :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).measurable
  have hr := (continuous_abs.measurable.comp h0).max (continuous_abs.measurable.comp h1)
  have hang : Measurable (fun p : ℝ × E2 ↦ sqAngle p.2) := by
    unfold sqAngle
    exact Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp h1)
      (continuous_abs.measurable.comp h0))
      (Measurable.ite (measurableSet_lt measurable_const h0)
        (measurable_const.add (h1.div h0)) (measurable_const.add (h1.div h0)))
      (Measurable.ite (measurableSet_lt measurable_const h1)
        (measurable_const.sub (h0.div h1)) (measurable_const.sub (h0.div h1)))
  unfold depauwUnitFlow
  exact Measurable.ite
    ((measurableSet_lt measurable_const hr).inter (measurableSet_le hr measurable_const))
    (hr.smul (continuous_sqPath.measurable.comp (hang.add measurable_fst))) measurable_snd

/-! #### Polar Integral Formula and Unit-Square Slab Transport -/

/-- The open unit square $(-1/2, 1/2)^2 \subset \mathbb{R}^2$. -/
@[expose] def depauwUnitOpenSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 1 / 2 ∧ |x 1| < 1 / 2}

/-- Membership characterization for `depauwUnitOpenSquare`. -/
@[simp]
theorem mem_depauwUnitOpenSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ depauwUnitOpenSquare ↔ |x 0| < 1 / 2 ∧ |x 1| < 1 / 2 := Iff.rfl

private abbrev unitOpenSq : Set E2 := depauwUnitOpenSquare

/-- Measurability of `depauwUnitOpenSquare`. -/
theorem measurableSet_depauwUnitOpenSquare : MeasurableSet depauwUnitOpenSquare :=
  (measurableSet_lt (continuous_abs.measurable.comp
      (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable) measurable_const).inter
  (measurableSet_lt (continuous_abs.measurable.comp
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable) measurable_const)

private lemma measurableSet_unitOpenSq : MeasurableSet unitOpenSq :=
  measurableSet_depauwUnitOpenSquare

private lemma smul_sqPath_mem_unitOpenSq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) (θ : ℝ) :
    r • sqPath θ ∈ unitOpenSq := by
  have hmax : max |(r • sqPath θ) 0| |(r • sqPath θ) 1| = r := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr0,
      ← mul_max_of_nonneg _ _ hr0.le, max_abs_sqPath, mul_one]
  exact ⟨lt_of_le_of_lt ((le_max_left _ _).trans_eq hmax) hr1,
    lt_of_le_of_lt ((le_max_right _ _).trans_eq hmax) hr1⟩

private lemma integrableOn_Ioo_of_bound {f : ℝ → ℝ} {a b C : ℝ} (hm : Measurable f)
    (hb : ∀ x ∈ Set.Ioo a b, |f x| ≤ C) : IntegrableOn f (Set.Ioo a b) volume :=
  Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C))
    hm.aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hb x hx)

private lemma integrable_Ioo_prod_of_bound {a b c d C : ℝ} {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo c d, |f (x, y)| ≤ C) :
    Integrable f ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo c d))) := by
  have : IsFiniteMeasure
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo c d))) :=
    ⟨by rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
          Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top⟩
  refine Integrable.mono' (integrable_const C) hm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
  exact ae_of_all _ fun p hp ↦ by simpa [Real.norm_eq_abs] using hb p.1 hp.1 p.2 hp.2

private lemma integrableOn_radial_Ioo_of_bound {a b C : ℝ} (hab : a ≤ b) {F : ℝ × ℝ → ℝ}
    (hm : Measurable F)
    (hb : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ θ ∈ Set.Ioo a b, |F (r, θ)| ≤ C) :
    IntegrableOn (fun r ↦ r * ∫ θ in Set.Ioo a b, F (r, θ)) (Set.Ioo 0 (1 / 2)) volume := by
  refine integrableOn_Ioo_of_bound (C := (1 / 2) * (max C 0 * (b - a)))
    (measurable_id.mul hm.stronglyMeasurable.integral_prod_right'.measurable) fun r hr ↦ ?_
  rw [abs_mul, abs_of_pos hr.1]
  refine mul_le_mul hr.2.le ?_ (abs_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const (hs := measure_Ioo_lt_top) (C := max C 0)
    fun θ hθ ↦ by rw [Real.norm_eq_abs]; exact (hb r hr θ hθ).trans (le_max_left _ _)).trans
    (by rw [Real.volume_real_Ioo_of_le hab, mul_comm])

private lemma integral_Ioo_neg_self_mul_sub {r : ℝ} (hr : 0 < r) (a : ℝ) (g : ℝ → ℝ) :
    ∫ y in Set.Ioo (-r) r, g y = r * ∫ θ in Set.Ioo a (a + 2), g (r * (θ - (a + 1))) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 2)]
  have h := intervalIntegral.integral_comp_mul_sub (f := g) (a := a) (b := a + 2)
    (c := r) (d := r * (a + 1)) hr.ne'
  simp only [show r * a - r * (a + 1) = -r by ring,
    show r * (a + 2) - r * (a + 1) = r by ring, smul_eq_mul] at h
  rw [show (fun θ : ℝ ↦ g (r * (θ - (a + 1)))) = fun θ ↦ g (r * θ - r * (a + 1)) from
    funext fun θ ↦ by congr 1; ring, h, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private lemma integral_Ioo_add_right {a b c : ℝ} (hab : a ≤ b) (h : ℝ → ℝ) :
    ∫ θ in Set.Ioo a b, h (θ + c) = ∫ θ in Set.Ioo (a + c) (b + c), h θ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le (by linarith : a + c ≤ b + c),
    intervalIntegral.integral_comp_add_right]

private lemma integral_Ioo_zero_eight_split {h : ℝ → ℝ}
    (hi : ∀ a b : ℝ, a ≤ b → IntegrableOn h (Set.Ioo a b) volume) :
    (∫ θ in Set.Ioo (0 : ℝ) 2, h θ) + (∫ θ in Set.Ioo (2 : ℝ) 4, h θ) +
      (∫ θ in Set.Ioo (4 : ℝ) 6, h θ) + (∫ θ in Set.Ioo (6 : ℝ) 8, h θ) =
      ∫ θ in Set.Ioo (0 : ℝ) 8, h θ := by
  have hI : ∀ a b : ℝ, a ≤ b → IntervalIntegrable h volume a b := fun a b hab ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr (hi a b hab)
  simp only [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 4),
    ← intervalIntegral.integral_of_le (by norm_num : (4 : ℝ) ≤ 6),
    ← intervalIntegral.integral_of_le (by norm_num : (6 : ℝ) ≤ 8),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 8)]
  rw [intervalIntegral.integral_add_adjacent_intervals
      (hI 0 2 (by norm_num)) (hI 2 4 (by norm_num)),
    intervalIntegral.integral_add_adjacent_intervals
      (hI 0 4 (by norm_num)) (hI 4 6 (by norm_num)),
    intervalIntegral.integral_add_adjacent_intervals
      (hI 0 6 (by norm_num)) (hI 6 8 (by norm_num))]

private lemma integral_unitOpenSq_eq_polar {f : E2 → ℝ} {C : ℝ} (hfm : Measurable f)
    (hfC : ∀ x ∈ unitOpenSq, |f x| ≤ C) :
    ∫ x in unitOpenSq, f x =
      ∫ r in Set.Ioo (0 : ℝ) (1 / 2), r * ∫ θ in Set.Ioo (0 : ℝ) 8, f (r • sqPath θ) := by
  set sec0 : Set E2 := {x | x ∈ unitOpenSq ∧ |x 1| < x 0}
  set sec1 : Set E2 := {x | x ∈ unitOpenSq ∧ |x 0| < x 1}
  set sec2 : Set E2 := {x | x ∈ unitOpenSq ∧ |x 1| < -x 0}
  set sec3 : Set E2 := {x | x ∈ unitOpenSq ∧ |x 0| < -x 1}
  have hp0 : Measurable (fun x : E2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hp1 : Measurable (fun x : E2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hs0 : MeasurableSet sec0 :=
    measurableSet_unitOpenSq.inter (measurableSet_lt (continuous_abs.measurable.comp hp1) hp0)
  have hs1 : MeasurableSet sec1 :=
    measurableSet_unitOpenSq.inter (measurableSet_lt (continuous_abs.measurable.comp hp0) hp1)
  have hs2 : MeasurableSet sec2 :=
    measurableSet_unitOpenSq.inter (measurableSet_lt (continuous_abs.measurable.comp hp1) hp0.neg)
  have hs3 : MeasurableSet sec3 :=
    measurableSet_unitOpenSq.inter (measurableSet_lt (continuous_abs.measurable.comp hp0) hp1.neg)
  have hvol_sq : volume unitOpenSq ≠ ∞ := by
    have hpre : e2MeasEquiv.symm ⁻¹' unitOpenSq =
        Set.Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      ext ⟨a, b⟩; simp [unitOpenSq, depauwUnitOpenSquare, e2MeasEquiv_symm_apply, e2Mk, abs_lt,
        neg_div]
    rw [← volume_preserving_e2MeasEquiv.symm.measure_preimage
        measurableSet_unitOpenSq.nullMeasurableSet, hpre, Measure.prod_prod]
    exact (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne
  have hf_int : IntegrableOn f unitOpenSq volume :=
    Integrable.mono' (integrableOn_const (hs := hvol_sq) (C := C))
      hfm.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_unitOpenSq fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hfC x hx)
  have hdiag : ∀ sgn : ℝ, volume {x : E2 | x 1 = sgn * x 0} = 0 := fun sgn ↦ by
    have hm : MeasurableSet {x : E2 | x 1 = sgn * x 0} :=
      measurableSet_eq_fun hp1 (measurable_const.mul hp0)
    have hpre : e2MeasEquiv.symm ⁻¹' {x : E2 | x 1 = sgn * x 0} =
        {p : ℝ × ℝ | p.2 = sgn * p.1} := by ext ⟨a, b⟩; simp [e2MeasEquiv_symm_apply, e2Mk]
    have hm' : MeasurableSet {p : ℝ × ℝ | p.2 = sgn * p.1} :=
      measurableSet_eq_fun measurable_snd (measurable_const.mul measurable_fst)
    rw [← volume_preserving_e2MeasEquiv.symm.measure_preimage hm.nullMeasurableSet, hpre,
      Measure.prod_apply hm']; simp
  have hae : (unitOpenSq : Set E2) =ᵐ[volume] sec0 ∪ sec1 ∪ sec2 ∪ sec3 := by
    refine Filter.EventuallyEqSet.symm (ae_eq_set.mpr ⟨?_, ?_⟩)
    · rw [measure_mono_null (fun x hx ↦ by
        rcases hx with ⟨((h | h) | h) | h, hnot⟩ <;> exact hnot h.1) measure_empty]
    · refine measure_mono_null
        (t := {x : E2 | x 1 = 1 * x 0} ∪ {x : E2 | x 1 = (-1) * x 0})
        (fun x ⟨hxU, hxnot⟩ ↦ ?_) (measure_union_null (hdiag 1) (hdiag (-1)))
      by_contra hne
      simp only [mem_union, Set.mem_ofPred_eq, not_or, one_mul, neg_one_mul] at hne
      have habs : |x 0| ≠ |x 1| := fun heq ↦ by
        rcases abs_eq_abs.mp heq with h | h; exacts [hne.1 h.symm, hne.2 (by linarith)]
      rcases lt_or_gt_of_ne habs with hlt | hgt
      · rcases lt_or_gt_of_ne (show x 1 ≠ 0 by
            intro h0; simp [h0] at hlt; linarith [abs_nonneg (x 0)]) with hn | hp
        · rw [abs_of_neg hn] at hlt; exact hxnot (Or.inr ⟨hxU, hlt⟩)
        · rw [abs_of_pos hp] at hlt; exact hxnot (Or.inl (Or.inl (Or.inr ⟨hxU, hlt⟩)))
      · rcases lt_or_gt_of_ne (show x 0 ≠ 0 by
            intro h0; simp [h0] at hgt; linarith [abs_nonneg (x 1)]) with hn | hp
        · rw [abs_of_neg hn] at hgt; exact hxnot (Or.inl (Or.inr ⟨hxU, hgt⟩))
        · rw [abs_of_pos hp] at hgt; exact hxnot (Or.inl (Or.inl (Or.inl ⟨hxU, hgt⟩)))
  have hd01 : Disjoint sec0 sec1 := Set.disjoint_left.mpr fun x h0 h1 ↦ by
    linarith [(abs_lt.mp h0.2).2, (abs_lt.mp h1.2).2]
  have hd012 : Disjoint (sec0 ∪ sec1) sec2 := Set.disjoint_left.mpr fun x h01 h2 ↦ by
    rcases h01 with h0 | h1
    · linarith [abs_nonneg (x 1), h0.2, h2.2]
    · linarith [(abs_lt.mp h1.2).1, (abs_lt.mp h2.2).2]
  have hd0123 : Disjoint (sec0 ∪ sec1 ∪ sec2) sec3 := Set.disjoint_left.mpr fun x h012 h3 ↦ by
    rcases h012 with (h0 | h1) | h2
    · linarith [(abs_lt.mp h0.2).1, (abs_lt.mp h3.2).2]
    · linarith [abs_nonneg (x 0), h1.2, h3.2]
    · linarith [(abs_lt.mp h2.2).1, (abs_lt.mp h3.2).1]
  have hi0 := hf_int.mono_set (s := sec0) fun _ h ↦ h.1
  have hi1 := hf_int.mono_set (s := sec1) fun _ h ↦ h.1
  have hi2 := hf_int.mono_set (s := sec2) fun _ h ↦ h.1
  have hi3 := hf_int.mono_set (s := sec3) fun _ h ↦ h.1
  rw [setIntegral_congr_set hae, setIntegral_union hd0123 hs3 ((hi0.union hi1).union hi2) hi3,
    setIntegral_union hd012 hs2 (hi0.union hi1) hi2, setIntegral_union hd01 hs1 hi0 hi1]
  have heval0 : ∀ (g : E2 → ℝ), Measurable g → (∀ x ∈ unitOpenSq, |g x| ≤ C) →
      ∫ x in sec0, g x =
        ∫ r in Set.Ioo (0 : ℝ) (1 / 2), r * ∫ θ in Set.Ioo (0 : ℝ) 2, g (r • sqPath θ) := by
    intro g hgm hgC; set S0 : Set (ℝ × ℝ) := e2MeasEquiv.symm ⁻¹' sec0
    have hS0 : MeasurableSet S0 := e2MeasEquiv.symm.measurable hs0
    have hgi : IntegrableOn (fun p : ℝ × ℝ ↦ g (e2Mk p.1 p.2)) S0 (volume.prod volume) := by
      have hgi0 : IntegrableOn g sec0 volume :=
        Integrable.mono' (integrableOn_const (hs := ne_of_lt (lt_of_le_of_lt
          (measure_mono (fun _ h ↦ h.1)) hvol_sq.lt_top)) (C := C))
          hgm.aestronglyMeasurable.restrict
          (ae_restrict_of_forall_mem hs0 fun x hx ↦ by simpa [Real.norm_eq_abs] using hgC x hx.1)
      simpa [Function.comp_def, e2MeasEquiv_symm_apply] using
        (volume_preserving_e2MeasEquiv.symm.integrableOn_comp_preimage
          e2MeasEquiv.symm.measurableEmbedding (s := sec0)).mpr hgi0
    rw [← volume_preserving_e2MeasEquiv.symm.setIntegral_preimage_emb
        e2MeasEquiv.symm.measurableEmbedding g sec0]
    simp_rw [e2MeasEquiv_symm_apply]
    rw [← integral_indicator hS0, integral_prod _ (hgi.integrable_indicator hS0),
      ← integral_indicator measurableSet_Ioo]
    congr 1; ext r; by_cases hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hr]
      have heq : (fun y : ℝ ↦ S0.indicator (fun p : ℝ × ℝ ↦ g (e2Mk p.1 p.2)) (r, y)) =
          (Set.Ioo (-r) r).indicator (fun y ↦ g (e2Mk r y)) := by
        ext y; by_cases hy : y ∈ Set.Ioo (-r) r
        · have hm : (r, y) ∈ S0 := by
            change e2Mk r y ∈ sec0
            exact ⟨⟨by rw [e2Mk_apply_zero, abs_of_pos hr.1]; exact hr.2,
              by rw [e2Mk_apply_one]; exact (abs_lt.mpr hy).trans hr.2⟩,
              by simpa [e2Mk] using abs_lt.mpr hy⟩
          simp [Set.indicator_of_mem hm, Set.indicator_of_mem hy]
        · have hnot : (r, y) ∉ S0 := fun h ↦ by
            have h' : e2Mk r y ∈ sec0 := h; exact hy (abs_lt.mp (by simpa [e2Mk] using h'.2))
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
      rw [heq, integral_indicator measurableSet_Ioo, integral_Ioo_neg_self_mul_sub hr.1 0, zero_add]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      have hw := wrap8_eq_self (θ := θ) hθ.1.le (by linarith [hθ.2])
      simp only [sqPath, hw, hθ.2, ↓reduceIte, e2Mk_smul, mul_one, zero_add]
    · rw [Set.indicator_of_notMem hr]
      simp [fun y ↦ Set.indicator_of_notMem (fun (h : (r, y) ∈ S0) ↦ by
        have h' : e2Mk r y ∈ sec0 := h
        exact hr ⟨lt_of_le_of_lt (abs_nonneg y) (by simpa [e2Mk] using h'.2),
          by have := h'.1.1; rw [e2Mk_apply_zero] at this; exact (abs_lt.mp this).2⟩)
        (fun p : ℝ × ℝ ↦ g (e2Mk p.1 p.2))]
  have hstep : ∀ {s t : Set E2} {a : ℝ}, rot90LIE ⁻¹' s = t →
      (∀ g : E2 → ℝ, Measurable g → (∀ x ∈ unitOpenSq, |g x| ≤ C) →
        ∫ x in t, g x =
          ∫ r in Set.Ioo (0 : ℝ) (1 / 2), r * ∫ θ in Set.Ioo a (a + 2), g (r • sqPath θ)) →
      ∀ g : E2 → ℝ, Measurable g → (∀ x ∈ unitOpenSq, |g x| ≤ C) →
        ∫ x in s, g x =
          ∫ r in Set.Ioo (0 : ℝ) (1 / 2), r * ∫ θ in Set.Ioo (a + 2) (a + 4), g (r • sqPath θ) := by
    intro s t a hpre ht g hgm hgC
    rw [← rot90LIE.measurePreserving.setIntegral_preimage_emb
        rot90LIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding g s, hpre,
      ht (fun x ↦ g (rot90LIE x)) (hgm.comp rot90LIE.continuous.measurable) fun x hx ↦
        hgC _ ⟨by simpa [rot90LIE, rot90CLM_apply, e2Mk] using hx.2,
          by simpa [rot90LIE, rot90CLM_apply, e2Mk] using hx.1⟩]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    have hrot_sq : ∀ θ : ℝ, rot90LIE (r • sqPath θ) = r • sqPath (θ + 2) := fun θ ↦ by
      change rot90CLM (r • sqPath θ) = r • sqPath (θ + 2); rw [sqPath_add_two, map_smul]
    simp_rw [hrot_sq]
    rw [integral_Ioo_add_right (h := fun θ ↦ g (r • sqPath θ)) (by linarith : a ≤ a + 2),
      show a + 2 + 2 = a + 4 by ring]
  have heval1 := hstep (s := sec1) (t := sec0) (a := 0) (by
    ext x; change rot90CLM x ∈ sec1 ↔ x ∈ sec0
    simp [sec0, sec1, unitOpenSq, depauwUnitOpenSquare, rot90CLM_apply, e2Mk, and_comm])
    (by simpa using heval0)
  have heval2 := hstep (s := sec2) (t := sec1) (a := 2) (by
    ext x; change rot90CLM x ∈ sec2 ↔ x ∈ sec1
    simp [sec1, sec2, unitOpenSq, depauwUnitOpenSquare, rot90CLM_apply, e2Mk, and_comm])
    (by norm_num at heval1 ⊢; exact heval1)
  have heval3 := hstep (s := sec3) (t := sec2) (a := 4) (by
    ext x; change rot90CLM x ∈ sec3 ↔ x ∈ sec2
    simp [sec2, sec3, unitOpenSq, depauwUnitOpenSquare, rot90CLM_apply, e2Mk, and_comm])
    (by norm_num at heval2 ⊢; exact heval2)
  have hrad : ∀ a b : ℝ, a ≤ b →
      IntegrableOn (fun r ↦ r * ∫ θ in Set.Ioo a b, f (r • sqPath θ))
        (Set.Ioo 0 (1 / 2)) volume := fun a b hab ↦
    integrableOn_radial_Ioo_of_bound hab (C := C)
      (hfm.comp (measurable_fst.smul (continuous_sqPath.measurable.comp measurable_snd)))
      fun r hr θ _ ↦ hfC _ (smul_sqPath_mem_unitOpenSq hr.1 hr.2 θ)
  have h01 := hrad 0 2 (by norm_num); have h23 := hrad 2 4 (by norm_num)
  have h45 := hrad 4 6 (by norm_num); have h67 := hrad 6 8 (by norm_num)
  have he1 : ∫ x in sec1, f x =
      ∫ r in Set.Ioo (0 : ℝ) (1 / 2), r * ∫ θ in Set.Ioo (2 : ℝ) 4, f (r • sqPath θ) := by
    simpa using heval1 f hfm hfC
  have he2 : ∫ x in sec2, f x =
      ∫ r in Set.Ioo (0 : ℝ) (1 / 2), r * ∫ θ in Set.Ioo (4 : ℝ) 6, f (r • sqPath θ) := by
    norm_num at heval2; exact heval2 f hfm fun x h0 h1 ↦ hfC x ⟨h0, h1⟩
  have he3 : ∫ x in sec3, f x =
      ∫ r in Set.Ioo (0 : ℝ) (1 / 2), r * ∫ θ in Set.Ioo (6 : ℝ) 8, f (r • sqPath θ) := by
    norm_num at heval3; exact heval3 f hfm fun x h0 h1 ↦ hfC x ⟨h0, h1⟩
  have h0123 : IntegrableOn (fun r ↦ (r * ∫ θ in Set.Ioo (0 : ℝ) 2, f (r • sqPath θ)) +
      r * ∫ θ in Set.Ioo (2 : ℝ) 4, f (r • sqPath θ)) (Set.Ioo 0 (1 / 2)) volume := h01.add h23
  have h012345 : IntegrableOn (fun r ↦ ((r * ∫ θ in Set.Ioo (0 : ℝ) 2, f (r • sqPath θ)) +
      r * ∫ θ in Set.Ioo (2 : ℝ) 4, f (r • sqPath θ)) +
      r * ∫ θ in Set.Ioo (4 : ℝ) 6, f (r • sqPath θ)) (Set.Ioo 0 (1 / 2)) volume := h0123.add h45
  rw [heval0 f hfm hfC, he1, he2, he3, ← integral_add h01 h23, ← integral_add h0123 h45,
    ← integral_add h012345 h67]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [← mul_add, ← mul_add, ← mul_add, integral_Ioo_zero_eight_split]
  exact fun a b _ ↦ integrableOn_Ioo_of_bound (C := C)
    (hfm.comp (continuous_sqPath.measurable.const_smul r))
    fun θ _ ↦ hfC _ (smul_sqPath_mem_unitOpenSq hr.1 hr.2 θ)

private lemma measurable_sqPathDerivR : Measurable sqPathDerivR := by
  have hw : Measurable wrap8 := measurable_id.sub (measurable_const.mul
    (measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const 8))))
  exact Measurable.ite (measurableSet_lt hw measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt hw measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt hw measurable_const) measurable_const measurable_const))

private lemma norm_sqPathDerivR_le (θ : ℝ) : ‖sqPathDerivR θ‖ ≤ 1 := by
  unfold sqPathDerivR; dsimp only
  split_ifs <;> first | (rw [norm_e2Mk_zero_left]; norm_num) | (rw [norm_e2Mk_zero_right]; norm_num)

private lemma isCompact_closure_unitOpenSq : IsCompact (closure unitOpenSq) := by
  have hsub : unitOpenSq ⊆ Metric.closedBall 0 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : ‖x 0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 0), hx.1]
    have h1 : ‖x 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 1), hx.2]
    exact (Real.sqrt_le_sqrt (by linarith : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ 1)).trans (by norm_num)
  exact (isCompact_closedBall (0 : E2) 1).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)

private lemma periodic_integral_Ioo_shift {h : ℝ → ℝ} (hh : Function.Periodic h 8) (c : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) 8, h (θ + c) = ∫ θ in Set.Ioo (0 : ℝ) 8, h θ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 8),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 8),
    intervalIntegral.integral_comp_add_right, show (0 : ℝ) + c = c by ring, add_comm (8 : ℝ) c]
  simpa using Function.Periodic.intervalIntegral_add_eq hh c 0

private lemma contDiff_spacetime_derivs {ψ : ℝ × E2 → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    (∀ t y, deriv (fun s ↦ ψ (s, y)) t = fderiv ℝ ψ (t, y) (1, 0)) ∧
    Continuous (fun p : ℝ × E2 ↦ deriv (fun s ↦ ψ (s, p.2)) p.1) ∧
    (∀ t y, ∇ (fun z ↦ ψ (t, z)) y = (InnerProductSpace.toDual ℝ E2).symm
      ((fderiv ℝ ψ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E2))) ∧
    Continuous (fun p : ℝ × E2 ↦ ∇ (fun z ↦ ψ (p.1, z)) p.2) := by
  have hfd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hdt : ∀ t y, deriv (fun s ↦ ψ (s, y)) t = fderiv ℝ ψ (t, y) (1, 0) := fun t y ↦
    ((hψ.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  have hgr : ∀ t y, ∇ (fun z ↦ ψ (t, z)) y = (InnerProductSpace.toDual ℝ E2).symm
      ((fderiv ℝ ψ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) := fun t y ↦ by
    have hc : HasFDerivAt (fun z : E2 ↦ ψ (t, z))
        ((fderiv ℝ ψ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) y :=
      (hψ.differentiable one_ne_zero (t, y)).hasFDerivAt.comp y
        ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (fun z ↦ ψ (t, z)) y) = _; rw [hc.fderiv]
  refine ⟨hdt, ?_, hgr, ?_⟩
  · simp_rw [hdt]; exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E2))).continuous.comp hfd
  · simp_rw [hgr]
    exact (InnerProductSpace.toDual ℝ E2).symm.continuous.comp
      ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ E2)).continuous.comp hfd)

private lemma unitOpenSq_slab_transport_eq_pos {a b β Cg : ℝ} (hab : a ≤ b) (hβ : 0 < β)
    {g : E2 → ℝ} (hgm : Measurable g) (hgC : ∀ x, |g x| ≤ Cg)
    {ψ : ℝ × E2 → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ t in Set.Ioo a b, ∫ y in unitOpenSq,
      g (depauwUnitFlow (β * (b - t)) y) *
        (deriv (fun s ↦ ψ (s, y)) t + ⟪β • depauwUnitVortex y, ∇ (fun z ↦ ψ (t, z)) y⟫_ℝ) =
      (∫ y in unitOpenSq, g y * ψ (b, y)) -
        ∫ y in unitOpenSq, g (depauwUnitFlow (β * (b - a)) y) * ψ (a, y) := by
  obtain ⟨hdt_eq, hdt_cont, hgrad_eq, hgrad_cont⟩ := contDiff_spacetime_derivs hψ
  have hK : IsCompact (Set.Icc a b ×ˢ closure unitOpenSq) :=
    isCompact_Icc.prod isCompact_closure_unitOpenSq
  obtain ⟨Mdt, hMdt⟩ := hK.exists_bound_of_continuousOn hdt_cont.continuousOn
  obtain ⟨Mgr, hMgr⟩ := hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
  obtain ⟨Mψ, hMψ⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  set L : ℝ := max Cg 0 * (max Mdt 0 + |β| * (1 / 2) * max Mgr 0)
  have hL_bd : ∀ t ∈ Set.Icc a b, ∀ y ∈ unitOpenSq, ∀ w : E2,
      |g w * (deriv (fun s ↦ ψ (s, y)) t + ⟪β • depauwUnitVortex y, ∇ (fun z ↦ ψ (t, z)) y⟫_ℝ)| ≤
        L := fun t ht y hy w ↦ by
    have hpK : (t, y) ∈ Set.Icc a b ×ˢ closure unitOpenSq := ⟨ht, subset_closure hy⟩
    rw [abs_mul]
    refine mul_le_mul ((hgC w).trans (le_max_left _ _))
      ((abs_add_le _ _).trans (add_le_add ((hMdt _ hpK).trans (le_max_left _ _)) ?_))
      (abs_nonneg _) (le_max_right _ _)
    rw [← Real.norm_eq_abs]; refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_depauwUnitVortex_le y) (abs_nonneg _))
      ((hMgr _ hpK).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hgψ_bd : ∀ t ∈ Set.Icc a b, ∀ w z : E2, z ∈ unitOpenSq →
      |g w * ψ (t, z)| ≤ max Cg 0 * max Mψ 0 := fun t ht w z hz ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hgC w).trans (le_max_left _ _))
      ((hMψ (t, z) ⟨ht, subset_closure hz⟩).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  set K3 : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.1 * (g (p.2.1 • sqPath p.2.2) *
    (deriv (fun s ↦ ψ (s, p.2.1 • sqPath (p.2.2 + β * (p.1 - b)))) p.1 +
      ⟪β • depauwUnitVortex (p.2.1 • sqPath (p.2.2 + β * (p.1 - b))),
        ∇ (fun z ↦ ψ (p.1, z)) (p.2.1 • sqPath (p.2.2 + β * (p.1 - b)))⟫_ℝ))
  have hstep1 : ∀ t ∈ Set.Ioo a b,
      ∫ y in unitOpenSq, g (depauwUnitFlow (β * (b - t)) y) *
        (deriv (fun s ↦ ψ (s, y)) t + ⟪β • depauwUnitVortex y, ∇ (fun z ↦ ψ (t, z)) y⟫_ℝ) =
      ∫ r in Set.Ioo (0 : ℝ) (1 / 2), ∫ φ₀ in Set.Ioo (0 : ℝ) 8, K3 (t, r, φ₀) := fun t ht ↦ by
    have hfm : Measurable (fun y : E2 ↦ g (depauwUnitFlow (β * (b - t)) y) *
        (deriv (fun s ↦ ψ (s, y)) t + ⟪β • depauwUnitVortex y, ∇ (fun z ↦ ψ (t, z)) y⟫_ℝ)) :=
      (hgm.comp (measurable_depauwUnitFlow.comp (measurable_const.prodMk measurable_id))).mul
        ((hdt_cont.measurable.comp (measurable_const.prodMk measurable_id)).add
          (continuous_inner.measurable.comp ((measurable_depauwUnitVortex.const_smul β).prodMk
            (hgrad_cont.measurable.comp (measurable_const.prodMk measurable_id)))))
    rw [integral_unitOpenSq_eq_polar hfm fun y hy ↦ hL_bd t ⟨ht.1.le, ht.2.le⟩ y hy _]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    simp only [K3, integral_const_mul]; congr 1
    rw [← periodic_integral_Ioo_shift
      (h := fun θ ↦ g (depauwUnitFlow (β * (b - t)) (r • sqPath θ)) *
        (deriv (fun s ↦ ψ (s, r • sqPath θ)) t +
          ⟪β • depauwUnitVortex (r • sqPath θ), ∇ (fun z ↦ ψ (t, z)) (r • sqPath θ)⟫_ℝ))
      (fun θ ↦ by simp [sqPath_add_eight]) (β * (t - b))]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ₀ _ ↦ ?_
    simp only [depauwUnitFlow_smul_sqPath hr.1 hr.2.le,
      show φ₀ + β * (t - b) + β * (b - t) = φ₀ by ring]
  rw [setIntegral_congr_fun measurableSet_Ioo hstep1]
  have hK3_meas : Measurable K3 := by
    have hpt : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.1 • sqPath (p.2.2 + β * (p.1 - b))) :=
      (measurable_fst.comp measurable_snd).smul
        (continuous_sqPath.measurable.comp ((measurable_snd.comp measurable_snd).add
          (measurable_const.mul (measurable_fst.sub measurable_const))))
    exact (measurable_fst.comp measurable_snd).mul
      ((hgm.comp ((measurable_fst.comp measurable_snd).smul
          (continuous_sqPath.measurable.comp (measurable_snd.comp measurable_snd)))).mul
        ((hdt_cont.measurable.comp (measurable_fst.prodMk hpt)).add
          (continuous_inner.measurable.comp
            ((measurable_depauwUnitVortex.comp hpt |>.const_smul β).prodMk
              (hgrad_cont.measurable.comp (measurable_fst.prodMk hpt))))))
  have hK3_bd : ∀ t ∈ Set.Ioo a b, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ φ₀ : ℝ,
      |K3 (t, r, φ₀)| ≤ (1 / 2) * L := fun t ht r hr φ₀ ↦ by
    simp only [K3, abs_mul, abs_of_pos hr.1]
    exact mul_le_mul hr.2.le (by
      rw [← abs_mul]; exact hL_bd t ⟨ht.1.le, ht.2.le⟩ _ (smul_sqPath_mem_unitOpenSq hr.1 hr.2 _) _)
      (by positivity) (by norm_num)
  have htr_int : Integrable (fun p : ℝ × ℝ ↦ ∫ φ₀ in Set.Ioo (0 : ℝ) 8, K3 (p.1, p.2, φ₀))
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)))) := by
    have hsm : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ K3 (q.1.1, q.1.2, q.2)) :=
      (hK3_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine integrable_Ioo_prod_of_bound (C := 8 * ((1 / 2) * L))
      hsm.integral_prod_right'.measurable fun t ht r hr ↦ ?_
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (hs := measure_Ioo_lt_top) (C := (1 / 2) * L)
      fun φ₀ _ ↦ by rw [Real.norm_eq_abs]; exact hK3_bd t ht r hr φ₀).trans ?_
    rw [Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 8)]; ring_nf; exact le_rfl
  rw [← integral_prod _ htr_int, integral_prod_symm _ htr_int]
  have hr_eval : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∫ t in Set.Ioo a b, ∫ φ₀ in Set.Ioo (0 : ℝ) 8, K3 (t, r, φ₀) =
      r * (∫ φ₀ in Set.Ioo (0 : ℝ) 8, g (r • sqPath φ₀) * ψ (b, r • sqPath φ₀)) -
      r * (∫ θ in Set.Ioo (0 : ℝ) 8,
        g (depauwUnitFlow (β * (b - a)) (r • sqPath θ)) * ψ (a, r • sqPath θ)) := fun r hr ↦ by
    have htφ_int : Integrable (fun q : ℝ × ℝ ↦ K3 (q.1, r, q.2))
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo (0 : ℝ) 8))) :=
      integrable_Ioo_prod_of_bound (C := (1 / 2) * L)
        (hK3_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
        fun t ht φ₀ _ ↦ hK3_bd t ht r hr φ₀
    rw [← integral_prod _ htφ_int, integral_prod_symm _ htφ_int]
    have hftc : ∀ φ₀ ∈ Set.Ioo (0 : ℝ) 8,
        ∫ t in Set.Ioo a b, K3 (t, r, φ₀) =
        r * (g (r • sqPath φ₀) * ψ (b, r • sqPath φ₀)) -
        r * (g (r • sqPath φ₀) * ψ (a, r • sqPath (φ₀ + β * (a - b)))) := fun φ₀ _ ↦ by
      simp only [K3, integral_const_mul]; rw [← mul_sub, ← mul_sub]; congr 2
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
      set γ : ℝ → E2 := fun t ↦ r • sqPath (φ₀ + β * (t - b))
      set Bad : Set ℝ := {t : ℝ | wrap8 (φ₀ + β * (t - b)) ∈ ({0, 2, 4, 6} : Set ℝ)}
      have hbad : Bad.Countable := by
        refine (Set.countable_range (fun z : ℤ ↦ b + (2 * (z : ℝ) - φ₀) / β)).mono fun t ht ↦ ?_
        set θ := φ₀ + β * (t - b)
        have hθ : θ = wrap8 θ + 8 * (⌊θ / 8⌋ : ℝ) := by simp [wrap8]
        have h2z : ∃ z : ℤ, θ = 2 * (z : ℝ) := by
          rcases ht with h0 | h2 | h4 | h6
          · exact ⟨4 * ⌊θ / 8⌋, by push_cast; linarith⟩
          · exact ⟨4 * ⌊θ / 8⌋ + 1, by push_cast; linarith⟩
          · exact ⟨4 * ⌊θ / 8⌋ + 2, by push_cast; linarith⟩
          · exact ⟨4 * ⌊θ / 8⌋ + 3, by have : wrap8 θ = 6 := h6; push_cast; linarith⟩
        obtain ⟨z, hz⟩ := h2z
        exact ⟨z, by change b + (2 * (z : ℝ) - φ₀) / β = t; rw [← hz]; field_simp [hβ.ne']; ring⟩
      have hae : ∀ᵐ t ∂volume.restrict (Set.uIoc a b),
          deriv (fun s ↦ ψ (s, γ t)) t +
            ⟪β • depauwUnitVortex (γ t), ∇ (fun z ↦ ψ (t, z)) (γ t)⟫_ℝ =
          deriv (fun s ↦ ψ (s, γ t)) t +
            ⟪β • (r • sqPathDerivR (φ₀ + β * (t - b))), ∇ (fun z ↦ ψ (t, z)) (γ t)⟫_ℝ := by
        have hcompl : ∀ᵐ t : ℝ, t ∉ Bad := by rw [ae_iff]; simpa using hbad.measure_zero volume
        filter_upwards [ae_restrict_of_ae hcompl] with t ht
        have ht' : wrap8 (φ₀ + β * (t - b)) ∉ ({0, 2, 4, 6} : Set ℝ) := ht
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht'
        rw [depauwUnitVortex_smul_sqPath hr.1 hr.2.le ht'.1 ht'.2.1 ht'.2.2.1 ht'.2.2.2]
      rw [intervalIntegral.integral_congr_ae_restrict hae]
      have hpath_der : ∀ t : ℝ, HasDerivWithinAt γ
          (β • (r • sqPathDerivR (φ₀ + β * (t - b)))) (Set.Ioi t) t := fun t ↦ by
        have hlin : HasDerivAt (fun s ↦ φ₀ + β * (s - b)) β t := by
          simpa using (((hasDerivAt_id t).sub_const b).const_mul β).const_add φ₀
        have hc := (hasDerivWithinAt_sqPath_right (φ₀ + β * (t - b))).scomp t
          (hlin.hasDerivWithinAt (s := Set.Ioi t)) fun s hs ↦ by
            change φ₀ + β * (t - b) < φ₀ + β * (s - b); nlinarith [hs.out]
        have hcs : HasDerivWithinAt γ (r • (β • sqPathDerivR (φ₀ + β * (t - b))))
            (Set.Ioi t) t := hc.const_smul r
        rwa [smul_comm r β] at hcs
      have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivWithinAt (fun s ↦ ψ (s, γ s))
          (deriv (fun s ↦ ψ (s, γ t)) t +
            ⟪β • (r • sqPathDerivR (φ₀ + β * (t - b))), ∇ (fun z ↦ ψ (t, z)) (γ t)⟫_ℝ)
          (Set.Ioi t) t := fun t _ ↦ by
        have h1 := (hψ.differentiable one_ne_zero (t, γ t)).hasFDerivAt.comp_hasDerivWithinAt t
          ((hasDerivAt_id t).hasDerivWithinAt.prodMk (hpath_der t))
        have heq_der : fderiv ℝ ψ (t, γ t) (1, β • (r • sqPathDerivR (φ₀ + β * (t - b)))) =
            deriv (fun s ↦ ψ (s, γ t)) t +
              ⟪β • (r • sqPathDerivR (φ₀ + β * (t - b))), ∇ (fun z ↦ ψ (t, z)) (γ t)⟫_ℝ := by
          rw [show ((1 : ℝ), β • (r • sqPathDerivR (φ₀ + β * (t - b)))) =
              ((1 : ℝ), (0 : E2)) + ((0 : ℝ), β • (r • sqPathDerivR (φ₀ + β * (t - b)))) by simp,
            map_add, hdt_eq, hgrad_eq]
          congr 1; rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
        rwa [heq_der] at h1
      have hlin_c : Continuous (fun t : ℝ ↦ φ₀ + β * (t - b)) :=
        continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
      have hγ_c : Continuous γ := (continuous_sqPath.comp hlin_c).const_smul r
      have hint_der : IntervalIntegrable (fun t ↦ deriv (fun s ↦ ψ (s, γ t)) t +
          ⟪β • (r • sqPathDerivR (φ₀ + β * (t - b))), ∇ (fun z ↦ ψ (t, z)) (γ t)⟫_ℝ)
          volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)
            (C := max Mdt 0 + |β| * r * max Mgr 0))
          ((hdt_cont.measurable.comp (measurable_id.prodMk hγ_c.measurable)).add
            (continuous_inner.measurable.comp
              ((((measurable_sqPathDerivR.comp hlin_c.measurable).const_smul r).const_smul β).prodMk
                (hgrad_cont.measurable.comp
                  (measurable_id.prodMk hγ_c.measurable))))).aestronglyMeasurable.restrict
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
        have hpK : (t, γ t) ∈ Set.Icc a b ×ˢ closure unitOpenSq :=
          ⟨⟨ht.1.le, ht.2⟩, subset_closure (smul_sqPath_mem_unitOpenSq hr.1 hr.2 _)⟩
        refine (norm_add_le _ _).trans (add_le_add ((hMdt _ hpK).trans (le_max_left _ _)) ?_)
        refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_
          ((hMgr _ hpK).trans (le_max_left _ _)) (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) hr.1.le))
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr.1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right hr.1.le (norm_sqPathDerivR_le _)) (abs_nonneg _)
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
        (hψ.continuous.comp (continuous_id.prodMk hγ_c)).continuousOn hderiv hint_der]
      simp only [γ, Function.comp_apply, id_eq, sub_self, mul_zero, add_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hftc]
    have hi_end : ∀ (t₀ c : ℝ), t₀ ∈ Set.Icc a b →
        IntegrableOn (fun φ₀ ↦ r * (g (r • sqPath φ₀) * ψ (t₀, r • sqPath (φ₀ + c))))
          (Set.Ioo 0 8) volume := fun t₀ c ht₀ ↦
      integrableOn_Ioo_of_bound (C := r * (max Cg 0 * max Mψ 0))
        (measurable_const.mul ((hgm.comp (continuous_sqPath.measurable.const_smul r)).mul
          (hψ.continuous.measurable.comp (measurable_const.prodMk
            ((continuous_sqPath.measurable.comp
              (measurable_id.add measurable_const)).const_smul r)))))
        fun φ₀ _ ↦ by
          rw [abs_mul, abs_of_pos hr.1]
          exact mul_le_mul_of_nonneg_left
            (hgψ_bd t₀ ht₀ _ _ (smul_sqPath_mem_unitOpenSq hr.1 hr.2 _)) hr.1.le
    have hiA : IntegrableOn (fun φ₀ ↦ r * (g (r • sqPath φ₀) * ψ (b, r • sqPath φ₀)))
        (Set.Ioo 0 8) volume := by simpa using hi_end b 0 ⟨hab, le_rfl⟩
    rw [integral_sub hiA (hi_end a _ ⟨le_rfl, hab⟩), integral_const_mul, integral_const_mul]
    congr 2
    rw [← periodic_integral_Ioo_shift
      (h := fun φ₀ ↦ g (r • sqPath φ₀) * ψ (a, r • sqPath (φ₀ + β * (a - b))))
      (fun φ₀ ↦ by simp only [sqPath_add_eight,
        show φ₀ + 8 + β * (a - b) = (φ₀ + β * (a - b)) + 8 by ring]) (β * (b - a))]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    simp only [← depauwUnitFlow_smul_sqPath hr.1 hr.2.le (β * (b - a)) θ,
      show θ + β * (b - a) + β * (a - b) = θ by ring]
  rw [setIntegral_congr_fun measurableSet_Ioo hr_eval]
  have hm_sq : Measurable (fun p : ℝ × ℝ ↦ p.1 • sqPath p.2) :=
    measurable_fst.smul (continuous_sqPath.measurable.comp measurable_snd)
  have hradA := integrableOn_radial_Ioo_of_bound (by norm_num : (0 : ℝ) ≤ 8)
    (F := fun p : ℝ × ℝ ↦ g (p.1 • sqPath p.2) * ψ (b, p.1 • sqPath p.2))
    (C := max Cg 0 * max Mψ 0)
    ((hgm.comp hm_sq).mul (hψ.continuous.measurable.comp (measurable_const.prodMk hm_sq)))
    fun r hr θ _ ↦ hgψ_bd b ⟨hab, le_rfl⟩ _ _ (smul_sqPath_mem_unitOpenSq hr.1 hr.2 θ)
  have hradB := integrableOn_radial_Ioo_of_bound (by norm_num : (0 : ℝ) ≤ 8)
    (F := fun p : ℝ × ℝ ↦
      g (depauwUnitFlow (β * (b - a)) (p.1 • sqPath p.2)) * ψ (a, p.1 • sqPath p.2))
    (C := max Cg 0 * max Mψ 0)
    ((hgm.comp (measurable_depauwUnitFlow.comp (measurable_const.prodMk hm_sq))).mul
      (hψ.continuous.measurable.comp (measurable_const.prodMk hm_sq)))
    fun r hr θ _ ↦ hgψ_bd a ⟨le_rfl, hab⟩ _ _ (smul_sqPath_mem_unitOpenSq hr.1 hr.2 θ)
  rw [integral_sub hradA hradB]
  congr 1
  · exact (integral_unitOpenSq_eq_polar (f := fun y ↦ g y * ψ (b, y))
      (hgm.mul (hψ.continuous.measurable.comp (measurable_const.prodMk measurable_id)))
      fun y hy ↦ hgψ_bd b ⟨hab, le_rfl⟩ y y hy).symm
  · exact (integral_unitOpenSq_eq_polar
      (f := fun y ↦ g (depauwUnitFlow (β * (b - a)) y) * ψ (a, y))
      ((hgm.comp (measurable_depauwUnitFlow.comp (measurable_const.prodMk measurable_id))).mul
        (hψ.continuous.measurable.comp (measurable_const.prodMk measurable_id)))
      fun y hy ↦ hgψ_bd a ⟨le_rfl, hab⟩ _ y hy).symm

/-- Slab transport identity for the rescaled unit-square Depauw vortex $\beta w$ and its exact
flow `depauwUnitFlow` on $(a, b) \times (-1/2, 1/2)^2$ for any speed $\beta \in \mathbb{R}$,
bounded measurable terminal datum $g$, and $C^1$ spacetime test function $\psi$. -/
theorem depauwUnitFlow_slab_transport_eq {a b β Cg : ℝ} (hab : a ≤ b)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hgm : Measurable g) (hgC : ∀ x, |g x| ≤ Cg)
    {ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ t in Set.Ioo a b, ∫ y in depauwUnitOpenSquare,
      g (depauwUnitFlow (β * (b - t)) y) *
        (deriv (fun s ↦ ψ (s, y)) t + ⟪β • depauwUnitVortex y, ∇ (fun z ↦ ψ (t, z)) y⟫_ℝ) =
      (∫ y in depauwUnitOpenSquare, g y * ψ (b, y)) -
        ∫ y in depauwUnitOpenSquare, g (depauwUnitFlow (β * (b - a)) y) * ψ (a, y) := by
  rcases lt_trichotomy β 0 with hneg | rfl | hpos
  · have hψ' : ContDiff ℝ 1 (fun p : ℝ × E2 ↦ ψ (a + b - p.1, p.2)) :=
      hψ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
    have h := unitOpenSq_slab_transport_eq_pos hab (neg_pos.mpr hneg)
      (g := fun y ↦ g (depauwUnitFlow (β * (b - a)) y))
      (hgm.comp (measurable_depauwUnitFlow.comp (measurable_const.prodMk measurable_id)))
      (fun y ↦ hgC _) hψ'
    have hdt : ∀ t y, deriv (fun s ↦ ψ (a + b - s, y)) t =
        -deriv (fun s ↦ ψ (s, y)) (a + b - t) := fun t y ↦ by
      have hd1 : HasDerivAt (fun s ↦ ψ (s, y))
          (deriv (fun s ↦ ψ (s, y)) (a + b - t)) (a + b - t) :=
        ((hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero _).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ ψ (a + b - s, y))
          (deriv (fun s ↦ ψ (s, y)) (a + b - t) * (-1)) t := by
        simpa [Function.comp_def] using hd1.comp t ((hasDerivAt_id t).const_sub (a + b))
      simpa using hd2.deriv
    have hL : ∀ t : ℝ, ∫ y in unitOpenSq,
        g (depauwUnitFlow (β * (b - a)) (depauwUnitFlow (-β * (b - t)) y)) *
          (deriv (fun s ↦ ψ (a + b - s, y)) t +
            ⟪(-β) • depauwUnitVortex y, ∇ (fun z ↦ ψ (a + b - t, z)) y⟫_ℝ) =
        -(∫ y in unitOpenSq, g (depauwUnitFlow (β * (b - (a + b - t))) y) *
          (deriv (fun s ↦ ψ (s, y)) (a + b - t) +
            ⟪β • depauwUnitVortex y, ∇ (fun z ↦ ψ (a + b - t, z)) y⟫_ℝ)) := fun t ↦ by
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_unitOpenSq fun y hy ↦ ?_
      have hmy : max |y 0| |y 1| ≤ 1 / 2 := max_le hy.1.le hy.2.le
      rw [depauwUnitFlow_add hmy, show β * (b - a) + -β * (b - t) = β * (b - (a + b - t)) by ring,
        hdt t y, neg_smul, inner_neg_left]; ring
    have hR : ∫ y in unitOpenSq,
        g (depauwUnitFlow (β * (b - a)) (depauwUnitFlow (-β * (b - a)) y)) *
          ψ (a + b - a, y) = ∫ y in unitOpenSq, g y * ψ (b, y) :=
      setIntegral_congr_fun measurableSet_unitOpenSq fun y hy ↦ by
        rw [depauwUnitFlow_add (max_le hy.1.le hy.2.le),
          show β * (b - a) + -β * (b - a) = 0 by ring, depauwUnitFlow_zero, add_sub_cancel_left]
    simp_rw [hL] at h; rw [integral_neg, hR, show a + b - b = a by ring] at h
    set H : ℝ → ℝ := fun s ↦ ∫ y in unitOpenSq, g (depauwUnitFlow (β * (b - s)) y) *
      (deriv (fun u ↦ ψ (u, y)) s + ⟪β • depauwUnitVortex y, ∇ (fun z ↦ ψ (s, z)) y⟫_ℝ)
    have hsub : ∫ t in Set.Ioo a b, H (a + b - t) = ∫ t in Set.Ioo a b, H t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_comp_sub_left (f := H) (a := a) (b := b) (d := a + b),
        show a + b - b = a by ring, show a + b - a = b by ring]
    change -(∫ t in Set.Ioo a b, H (a + b - t)) = _ at h
    rw [hsub] at h; linarith
  · simp only [zero_mul, depauwUnitFlow_zero, zero_smul, inner_zero_left, add_zero]
    obtain ⟨_, hdt_cont, _, _⟩ := contDiff_spacetime_derivs hψ
    have hK : IsCompact (Set.Icc a b ×ˢ closure unitOpenSq) :=
      isCompact_Icc.prod isCompact_closure_unitOpenSq
    obtain ⟨Mdt, hMdt⟩ := hK.exists_bound_of_continuousOn hdt_cont.continuousOn
    obtain ⟨Mψ, hMψ⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
    have hCg0 : 0 ≤ Cg := (abs_nonneg (g 0)).trans (hgC 0)
    have hfinU : volume depauwUnitOpenSquare < ∞ := by
      have hU : depauwUnitOpenSquare =
          {x : E2 | x 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)} := by
        ext x; simp [depauwUnitOpenSquare, abs_lt, neg_div]
      have hpre : e2MeasEquiv.symm ⁻¹' depauwUnitOpenSquare =
          Set.Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
        rw [hU]; ext ⟨x, y⟩; simp [e2MeasEquiv_symm_apply, e2Mk]
      rw [← volume_preserving_e2MeasEquiv.symm.measure_preimage
          measurableSet_depauwUnitOpenSquare.nullMeasurableSet, hpre, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    have hint : Integrable (fun p : ℝ × E2 ↦ g p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1)
        ((volume.restrict (Set.Ioo a b)).prod (volume.restrict depauwUnitOpenSquare)) := by
      have : IsFiniteMeasure
          ((volume.restrict (Set.Ioo a b)).prod (volume.restrict depauwUnitOpenSquare)) :=
        ⟨by rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
              Measure.restrict_apply_univ]
            exact ENNReal.mul_lt_top measure_Ioo_lt_top hfinU⟩
      refine Integrable.mono' (integrable_const (Cg * max Mdt 0))
        ((hgm.comp measurable_snd).mul hdt_cont.measurable).aestronglyMeasurable ?_
      rw [Measure.prod_restrict,
        ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_depauwUnitOpenSquare)]
      refine ae_of_all _ fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ?_
      have hbd : |deriv (fun s ↦ ψ (s, y)) t| ≤ Mdt := by
        simpa [Real.norm_eq_abs] using hMdt (t, y) ⟨Set.Ioo_subset_Icc_self ht, subset_closure hy⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hgC y) (hbd.trans (le_max_left _ _)) (abs_nonneg _) hCg0
    rw [integral_integral_swap hint]
    have hftc : ∀ y ∈ depauwUnitOpenSquare,
        ∫ t in Set.Ioo a b, g y * deriv (fun s ↦ ψ (s, y)) t =
          g y * ψ (b, y) - g y * ψ (a, y) := fun y _ ↦ by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_deriv_eq_sub (f := fun s ↦ ψ (s, y))
          (fun t _ ↦ (hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t)
          (hdt_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable,
        mul_sub]
    rw [setIntegral_congr_fun measurableSet_depauwUnitOpenSquare hftc]
    have hi_end : ∀ t ∈ Set.Icc a b,
        IntegrableOn (fun y ↦ g y * ψ (t, y)) depauwUnitOpenSquare volume := fun t ht ↦
      Integrable.mono' (integrableOn_const (hs := hfinU.ne) (C := Cg * max Mψ 0))
        (hgm.mul (hψ.continuous.measurable.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_depauwUnitOpenSquare fun y hy ↦ by
          have hbd : |ψ (t, y)| ≤ Mψ := by
            simpa [Real.norm_eq_abs] using hMψ (t, y) ⟨ht, subset_closure hy⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hgC y) (hbd.trans (le_max_left _ _)) (abs_nonneg _) hCg0)
    exact integral_sub (hi_end b ⟨hab, le_rfl⟩) (hi_end a ⟨le_rfl, hab⟩)
  · exact unitOpenSq_slab_transport_eq_pos hab hpos hgm hgC hψ

end UnitVortex

end MeasureTheory
