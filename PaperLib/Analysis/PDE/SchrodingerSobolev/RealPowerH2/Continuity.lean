module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Basic
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Derivatives
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Mapping
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Operator

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Strong `H²(E, ℂ)` Continuity and Grönwall-Ready Difference Estimate for `|u|^{p - 1} u`

This module defines the explicit remainder functional `TauCeti.sobolevRealPowerH2Rem` and proves
the Grönwall-ready difference estimate and strong `H²(E, ℂ)` continuity of
`TauCeti.sobolevRealPowerH2` for `Module.finrank ℝ E ≤ 3` and every real exponent `p ≥ 2`:

* `TauCeti.sobolevRealPowerH2Rem`, `TauCeti.sobolevRealPowerH2Rem_def`,
  `TauCeti.sobolevRealPowerH2Rem_nonneg`, `TauCeti.sobolevRealPowerH2Rem_self`: explicit
  nonnegative remainder functional.
* `TauCeti.exists_norm_sobolevRealPowerH2_sub_le_gronwall`: ball-wise Grönwall difference bound
  with uniform remainder bound.
* `TauCeti.tendsto_sobolevRealPowerH2Rem_zero`: remainder vanishes under `H²`-bounded `L²`
  convergence.
* `TauCeti.continuous_sobolevRealPowerH2`: strong `H²(E, ℂ)` continuity.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TemperedDistribution
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace LineDeriv

namespace TauCeti

section RealPowerH2Continuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Explicit nonnegative remainder functional in the `H²` difference decomposition for
`F_p(u) = |u|^{p - 1} u` along the standard orthonormal basis `b := stdOrthonormalBasis ℝ E`:
`(2π)⁻² ∑_i ∑_j (‖D² F_p(u)[∂_j u, ∂_i u] - D² F_p(v)[∂_j v, ∂_i v]‖_{L²}
  + ‖(D F_p(u) - D F_p(v))[∂_i ∂_j v]‖_{L²})`. -/
@[expose]
def sobolevRealPowerH2Rem (p : ℝ) (v u : H^{2}(E, ℂ)) : ℝ :=
  let b := stdOrthonormalBasis ℝ E
  (2 * Real.pi) ^ (-2 : ℤ) * ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    ((eLpNorm (fun x ↦
      complexPowerNonlinD2 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) u) x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) u) x) -
      complexPowerNonlinD2 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) v) x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x))
      2 volume).toReal +
    (eLpNorm (fun x ↦
      complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
        ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x) -
      complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v x)
        ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x))
      2 volume).toReal)

/-- Definitional unfolding of `sobolevRealPowerH2Rem`. -/
theorem sobolevRealPowerH2Rem_def (p : ℝ) (v u : H^{2}(E, ℂ)) :
    sobolevRealPowerH2Rem p v u =
      let b := stdOrthonormalBasis ℝ E
      (2 * Real.pi) ^ (-2 : ℤ) * ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((eLpNorm (fun x ↦
          complexPowerNonlinD2 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) u) x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) u) x) -
          complexPowerNonlinD2 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) v) x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x))
          2 volume).toReal +
        (eLpNorm (fun x ↦
          complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x)
            ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x) -
          complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v x)
            ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x))
          2 volume).toReal) := rfl

/-- `sobolevRealPowerH2Rem` is nonnegative. -/
theorem sobolevRealPowerH2Rem_nonneg (p : ℝ) (v u : H^{2}(E, ℂ)) :
    0 ≤ sobolevRealPowerH2Rem p v u := by
  rw [sobolevRealPowerH2Rem_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- `sobolevRealPowerH2Rem` vanishes on the diagonal `u = v`. -/
@[simp]
theorem sobolevRealPowerH2Rem_self (p : ℝ) (v : H^{2}(E, ℂ)) :
    sobolevRealPowerH2Rem p v v = 0 := by
  rw [sobolevRealPowerH2Rem_def]
  simp

private theorem sqrt_sq_add_sq_add_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ a + b + c := by
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  nlinarith

private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_sq]
      have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
      have hfs : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      have hih := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      nlinarith

/-- **Grönwall-ready `H²` difference estimate**: for `finrank ℝ E ≤ 3`, `p ≥ 2`, and every radius
`R ≥ 0`, there exist constants `L ≥ 0` and `M ≥ 0` (depending only on `E`, `p`, `R`) such that
every `u, v ∈ H²(E, ℂ)` with `‖u‖ ≤ R` and `‖v‖ ≤ R` satisfy
`‖F_p u - F_p v‖ ≤ L * ‖u - v‖ + sobolevRealPowerH2Rem p v u` and
`sobolevRealPowerH2Rem p v u ≤ M`. -/
theorem exists_norm_sobolevRealPowerH2_sub_le_gronwall (hd : Module.finrank ℝ E ≤ 3) {p : ℝ}
    (hp : 2 ≤ p) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L ≥ 0, ∃ M ≥ 0, ∀ u v : H^{2}(E, ℂ), ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖sobolevRealPowerH2 hd hp u - sobolevRealPowerH2 hd hp v‖ ≤
        L * ‖u - v‖ + sobolevRealPowerH2Rem p v u ∧
      sobolevRealPowerH2Rem p v u ≤ M := by
  let b := stdOrthonormalBasis ℝ E
  have hd2 : (Module.finrank ℝ E : ℝ) < 2 * 2 := by
    have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
    linarith
  obtain ⟨Cinf, hCinf, hbd_inf⟩ := exists_eLpNorm_top_sobolevToLp2_le (E := E) hd2
  obtain ⟨C4, hC4, hbd_4⟩ := eLpNorm_four_lineDerivH2_le (E := E) hd
  set M1 : ℝ := ∑ i : Fin (Module.finrank ℝ E), ‖lineDerivH (E := E) ℂ 2 (b i)‖
  set M2 : ℝ := ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    ‖lineDerivH (E := E) ℂ (2 - 1) (b i)‖ * ‖lineDerivH (E := E) ℂ 2 (b j)‖
  have hM1 : 0 ≤ M1 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM2 : 0 ≤ M2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set MR : ℝ := Cinf * R
  have hMR : 0 ≤ MR := mul_nonneg hCinf.le hR
  set L0 : ℝ := 2 * p * MR ^ (p - 1)
  set L1 : ℝ := (p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * Cinf * (M1 * R) +
    p * MR ^ (p - 1) * M1
  set L2 : ℝ := p * MR ^ (p - 1) * M2
  have hL0 : 0 ≤ L0 := mul_nonneg (by linarith) (Real.rpow_nonneg hMR _)
  have hL1 : 0 ≤ L1 := add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (Real.rpow_nonneg hMR _)) hCinf.le) (mul_nonneg hM1 hR))
    (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hMR _)) hM1)
  have hL2 : 0 ≤ L2 := mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hMR _)) hM2
  set L : ℝ := L0 + Real.sqrt 2 * (2 * Real.pi)⁻¹ * (d * L1) +
    (2 * Real.pi) ^ (-2 : ℤ) * (d ^ 2 * L2)
  have hL : 0 ≤ L := by positivity
  set Mterm : ℝ := 2 * ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2) +
    2 * (p * MR ^ (p - 1) * (M2 * R))
  have hMterm : 0 ≤ Mterm := add_nonneg
    (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
      (Real.rpow_nonneg hMR _)) (sq_nonneg _)))
    (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hMR _))
      (mul_nonneg hM2 hR)))
  set M : ℝ := (2 * Real.pi) ^ (-2 : ℤ) * (d ^ 2 * Mterm)
  have hM : 0 ≤ M := by positivity
  refine ⟨L, hL, M, hM, fun u v huR hvR ↦ ?_⟩
  let F : H^{2}(E, ℂ) → H^{2}(E, ℂ) := sobolevRealPowerH2 hd hp
  have hM1_le (i : Fin (Module.finrank ℝ E)) (w : H^{2}(E, ℂ)) :
      ‖lineDerivH ℂ 2 (b i) w‖ ≤ M1 * ‖w‖ :=
    ((lineDerivH ℂ 2 (b i)).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k : Fin (Module.finrank ℝ E) ↦
        ‖lineDerivH (E := E) ℂ 2 (b k)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
      (norm_nonneg w))
  have hM2_le (i j : Fin (Module.finrank ℝ E)) (w : H^{2}(E, ℂ)) :
      ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) w)).toLp‖ ≤ M2 * ‖w‖ := by
    have hij : ‖lineDerivH (E := E) ℂ (2 - 1) (b i)‖ * ‖lineDerivH (E := E) ℂ 2 (b j)‖ ≤ M2 :=
      (Finset.single_le_sum (f := fun k : Fin (Module.finrank ℝ E) ↦
          ‖lineDerivH (E := E) ℂ (2 - 1) (b i)‖ * ‖lineDerivH (E := E) ℂ 2 (b k)‖)
        (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l : Fin (Module.finrank ℝ E) ↦
          ∑ k : Fin (Module.finrank ℝ E),
            ‖lineDerivH (E := E) ℂ (2 - 1) (b l)‖ * ‖lineDerivH (E := E) ℂ 2 (b k)‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i))
    rw [BesselPotentialSpace.norm_toLp_eq]
    calc ‖lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) w)‖
        ≤ ‖lineDerivH (E := E) ℂ (2 - 1) (b i)‖ *
            (‖lineDerivH (E := E) ℂ 2 (b j)‖ * ‖w‖) :=
          ((lineDerivH ℂ (2 - 1) (b i)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((lineDerivH ℂ 2 (b j)).le_opNorm w) (norm_nonneg _))
      _ ≤ M2 * ‖w‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hij (norm_nonneg w)
  have hu_ae : ∀ᵐ x ∂(volume : Measure E),
      ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u x‖ ≤ MR :=
    ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _) hMR
      ((hbd_inf u).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left huR hCinf.le)))
  have hv_ae : ∀ᵐ x ∂(volume : Measure E),
      ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v x‖ ≤ MR :=
    ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _) hMR
      ((hbd_inf v).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvR hCinf.le)))
  have huv_ae : ∀ᵐ x ∂(volume : Measure E),
      ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u - v) x‖ ≤ Cinf * ‖u - v‖ :=
    ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _)
      (mul_nonneg hCinf.le (norm_nonneg _)) (hbd_inf (u - v))
  let u0Lp := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u
  let v0Lp := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v
  let u0 : E → ℂ := u0Lp
  let v0 : E → ℂ := v0Lp
  -- 0th order difference
  have h0 : ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (F u - F v)‖ ≤ L0 * ‖u - v‖ := by
    let c : ℝ≥0 := ⟨L0, hL0⟩
    have hc : ENNReal.ofReal L0 = (c : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hL0
    have he : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (F u - F v)) 2 volume ≤
        ENNReal.ofReal L0 *
          eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u - v)) 2 volume := by
      rw [hc]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := c) (Lp.aestronglyMeasurable _) ?_ 2
      filter_upwards [sobolevToLp2_sobolevRealPowerH2 hd hp u,
        sobolevToLp2_sobolevRealPowerH2 hd hp v,
        Lp.coeFn_sub (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (F u))
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (F v)),
        Lp.coeFn_sub u0Lp v0Lp, hu_ae, hv_ae] with x hfu hfv hsubF hsubu hux hvx
      rw [map_sub, map_sub, hsubF, hsubu, Pi.sub_apply, Pi.sub_apply, hfu, hfv,
        ← ofReal_norm, ← ofReal_norm, ← hc, ← ENNReal.ofReal_mul hL0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hru := Real.rpow_le_rpow (norm_nonneg _) hux (by linarith : 0 ≤ p - 1)
      have hrv := Real.rpow_le_rpow (norm_nonneg _) hvx (by linarith : 0 ≤ p - 1)
      calc ‖complexPowerNonlin p (u0 x) - complexPowerNonlin p (v0 x)‖
          ≤ p * (‖u0 x‖ ^ (p - 1) + ‖v0 x‖ ^ (p - 1)) * ‖u0 x - v0 x‖ :=
            norm_complexPowerNonlin_sub_le (by linarith) _ _
        _ ≤ p * (MR ^ (p - 1) + MR ^ (p - 1)) * ‖u0 x - v0 x‖ := by gcongr
        _ = L0 * ‖u0 x - v0 x‖ := by dsimp [L0]; ring
    rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hL0] at he
    have hnorm := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he
    exact hnorm.trans (mul_le_mul_of_nonneg_left (norm_sobolevToLp2_le _ _) hL0)
  -- 1st order difference
  have h1 (i : Fin (Module.finrank ℝ E)) :
      ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (F u - F v))‖ ≤
        L1 * ‖u - v‖ := by
    let uiLp := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) u)
    let viLp := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v)
    let vi : E → ℂ := viLp
    let P : E → ℂ := fun x ↦
      complexPowerNonlinD1 p (u0 x) (vi x) - complexPowerNonlinD1 p (v0 x) (vi x)
    let Q : E → ℂ := fun x ↦
      complexPowerNonlinD1 p (u0 x)
        (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (u - v)) x)
    have hP_m : AEStronglyMeasurable P volume :=
      (aestronglyMeasurable_complexPowerNonlinD1 p (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _)).sub
        (aestronglyMeasurable_complexPowerNonlinD1 p (Lp.aestronglyMeasurable _)
          (Lp.aestronglyMeasurable _))
    have hQ_m : AEStronglyMeasurable Q volume :=
      aestronglyMeasurable_complexPowerNonlinD1 p (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _)
    have hCP : 0 ≤ (p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (Cinf * ‖u - v‖) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
        (Real.rpow_nonneg hMR _)) (mul_nonneg hCinf.le (norm_nonneg _))
    have hCQ : 0 ≤ p * MR ^ (p - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg hMR _)
    have hP_le : eLpNorm P 2 volume ≤
        ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * Cinf * (M1 * R) * ‖u - v‖) := by
      let cP : ℝ≥0 := ⟨(p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (Cinf * ‖u - v‖), hCP⟩
      have hcP : ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (Cinf * ‖u - v‖)) =
          (cP : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hCP
      have hle : eLpNorm P 2 volume ≤
          ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (Cinf * ‖u - v‖)) *
            eLpNorm vi 2 volume := by
        rw [hcP]
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := cP) hP_m ?_ 2
        filter_upwards [hu_ae, hv_ae, huv_ae, Lp.coeFn_sub u0Lp v0Lp] with x hux hvx huvx hsubu
        rw [← ofReal_norm, ← ofReal_norm, ← hcP, ← ENNReal.ofReal_mul hCP]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmax : max ‖u0 x‖ ‖v0 x‖ ≤ MR := max_le hux hvx
        have hrm := Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg _)) hmax
          (by linarith : 0 ≤ p - 2)
        have hdiff : ‖u0 x - v0 x‖ ≤ Cinf * ‖u - v‖ := by
          rw [map_sub] at huvx
          rwa [hsubu, Pi.sub_apply] at huvx
        have hcp : 0 ≤ (p - 1) * (3 + |p - 3|) := mul_nonneg (by linarith) (by positivity)
        have hcp2 : 0 ≤ (p - 1) * (3 + |p - 3|) * MR ^ (p - 2) :=
          mul_nonneg hcp (Real.rpow_nonneg hMR _)
        exact (norm_complexPowerNonlinD1_sub_le hp _ _ _).trans (by gcongr)
      calc eLpNorm P 2 volume
          ≤ ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (Cinf * ‖u - v‖)) *
              ENNReal.ofReal (M1 * R) := by
              refine hle.trans ?_
              rw [← Lp.eNorm_def, ← ofReal_norm]
              gcongr
              exact (norm_sobolevToLp2_le _ _).trans
                ((hM1_le i v).trans (mul_le_mul_of_nonneg_left hvR hM1))
        _ = ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) *
              Cinf * (M1 * R) * ‖u - v‖) := by
              rw [← ENNReal.ofReal_mul hCP]; congr 1; ring
    have hQ_le : eLpNorm Q 2 volume ≤ ENNReal.ofReal (p * MR ^ (p - 1) * M1 * ‖u - v‖) := by
      let cQ : ℝ≥0 := ⟨p * MR ^ (p - 1), hCQ⟩
      have hcQ : ENNReal.ofReal (p * MR ^ (p - 1)) = (cQ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hCQ
      have hle : eLpNorm Q 2 volume ≤ ENNReal.ofReal (p * MR ^ (p - 1)) *
          eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b i) (u - v))) 2 volume := by
        rw [hcQ]
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := cQ) hQ_m ?_ 2
        filter_upwards [hu_ae] with x hux
        rw [← ofReal_norm, ← ofReal_norm, ← hcQ, ← ENNReal.ofReal_mul hCQ]
        refine ENNReal.ofReal_le_ofReal ?_
        have hru := Real.rpow_le_rpow (norm_nonneg _) hux (by linarith : 0 ≤ p - 1)
        exact (norm_complexPowerNonlinD1_le (by linarith) _ _).trans (by gcongr)
      calc eLpNorm Q 2 volume
          ≤ ENNReal.ofReal (p * MR ^ (p - 1)) * ENNReal.ofReal (M1 * ‖u - v‖) := by
              refine hle.trans ?_
              rw [← Lp.eNorm_def, ← ofReal_norm]
              gcongr
              exact (norm_sobolevToLp2_le _ _).trans (hM1_le i (u - v))
        _ = ENNReal.ofReal (p * MR ^ (p - 1) * M1 * ‖u - v‖) := by
              rw [← ENNReal.ofReal_mul hCQ]; congr 1; ring
    have hae_eq : (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
        (lineDerivH ℂ 2 (b i) (F u - F v)) : E → ℂ) =ᵐ[volume] P + Q := by
      rw [map_sub, map_sub]
      filter_upwards [Lp.coeFn_sub
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (F u)))
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (F v))),
        toLp_lineDerivH_sobolevRealPowerH2 hd hp u (b i),
        toLp_lineDerivH_sobolevRealPowerH2 hd hp v (b i),
        Lp.coeFn_sub uiLp viLp] with x hsubF hfu hfv hsubu
      rw [hsubF, Pi.sub_apply, hfu, hfv, Pi.add_apply]
      dsimp only [P, Q]
      rw [map_sub, map_sub, hsubu, Pi.sub_apply, complexPowerNonlinD1_sub_right]
      ring
    have hnn_P : 0 ≤ (p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * Cinf * (M1 * R) * ‖u - v‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity))
        (Real.rpow_nonneg hMR _)) hCinf.le) (mul_nonneg hM1 hR)) (norm_nonneg _)
    have hnn_Q : 0 ≤ p * MR ^ (p - 1) * M1 * ‖u - v‖ :=
      mul_nonneg (mul_nonneg hCQ hM1) (norm_nonneg _)
    have htot : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
        (lineDerivH ℂ 2 (b i) (F u - F v))) 2 volume ≤ ENNReal.ofReal (L1 * ‖u - v‖) := by
      rw [eLpNorm_congr_ae hae_eq]
      calc eLpNorm (P + Q) 2 volume
          ≤ eLpNorm P 2 volume + eLpNorm Q 2 volume := eLpNorm_add_le one_le_two
        _ ≤ ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * Cinf * (M1 * R) * ‖u - v‖) +
              ENNReal.ofReal (p * MR ^ (p - 1) * M1 * ‖u - v‖) := add_le_add hP_le hQ_le
        _ = ENNReal.ofReal (L1 * ‖u - v‖) := by
              rw [← ENNReal.ofReal_add hnn_P hnn_Q]
              congr 1; dsimp [L1]; ring
    rw [← Lp.eNorm_def, ← ofReal_norm] at htot
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL1 (norm_nonneg _))).1 htot
  -- 2nd order difference + uniform bound on remainder terms
  have h2_and_rem (i j : Fin (Module.finrank ℝ E)) :
      let uj : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) u)
      let ui : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) u)
      let vj : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) v)
      let vi : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v)
      let vij : E → ℂ := (lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp
      let rD2 := eLpNorm (fun x ↦ complexPowerNonlinD2 p (u0 x) (uj x) (ui x) -
        complexPowerNonlinD2 p (v0 x) (vj x) (vi x)) 2 volume
      let rD1 := eLpNorm (fun x ↦ complexPowerNonlinD1 p (u0 x) (vij x) -
        complexPowerNonlinD1 p (v0 x) (vij x)) 2 volume
      ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖ ≤
        L2 * ‖u - v‖ + (rD2.toReal + rD1.toReal) ∧
      rD2.toReal + rD1.toReal ≤ Mterm := by
    intro uj ui vj vi vij rD2 rD1
    let T2 : E → ℂ := fun x ↦
      complexPowerNonlinD2 p (u0 x) (uj x) (ui x) - complexPowerNonlinD2 p (v0 x) (vj x) (vi x)
    let T1 : E → ℂ := fun x ↦
      complexPowerNonlinD1 p (u0 x) (vij x) - complexPowerNonlinD1 p (v0 x) (vij x)
    let T0 : E → ℂ := fun x ↦ complexPowerNonlinD1 p (u0 x)
      ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (u - v))).toLp x)
    have hCQ : 0 ≤ p * MR ^ (p - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg hMR _)
    have hC2 : 0 ≤ (p - 1) * (3 + |p - 3|) * MR ^ (p - 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg hMR _)
    have hT0_le : eLpNorm T0 2 volume ≤ ENNReal.ofReal (L2 * ‖u - v‖) := by
      let cQ : ℝ≥0 := ⟨p * MR ^ (p - 1), hCQ⟩
      have hcQ : ENNReal.ofReal (p * MR ^ (p - 1)) = (cQ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hCQ
      have hle : eLpNorm T0 2 volume ≤ ENNReal.ofReal (p * MR ^ (p - 1)) *
          eLpNorm ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (u - v))).toLp : E → ℂ)
            2 volume := by
        rw [hcQ]
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := cQ)
          (aestronglyMeasurable_complexPowerNonlinD1 p (Lp.aestronglyMeasurable _)
            (Lp.aestronglyMeasurable _)) ?_ 2
        filter_upwards [hu_ae] with x hux
        rw [← ofReal_norm, ← ofReal_norm, ← hcQ, ← ENNReal.ofReal_mul hCQ]
        refine ENNReal.ofReal_le_ofReal ?_
        have hru := Real.rpow_le_rpow (norm_nonneg _) hux (by linarith : 0 ≤ p - 1)
        exact (norm_complexPowerNonlinD1_le (by linarith) _ _).trans (by gcongr)
      calc eLpNorm T0 2 volume
          ≤ ENNReal.ofReal (p * MR ^ (p - 1)) * ENNReal.ofReal (M2 * ‖u - v‖) := by
              refine hle.trans ?_
              rw [← Lp.eNorm_def, ← ofReal_norm]
              gcongr
              exact hM2_le i j (u - v)
        _ = ENNReal.ofReal (L2 * ‖u - v‖) := by
              rw [← ENNReal.ofReal_mul hCQ]; congr 1; dsimp [L2]; ring
    have hrD2_le : rD2 ≤
        ENNReal.ofReal (2 * ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2)) := by
      have hsingle (w : H^{2}(E, ℂ)) (hwR : ‖w‖ ≤ R)
          (hw_ae : ∀ᵐ x ∂(volume : Measure E),
            ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) w x‖ ≤ MR) :
          eLpNorm (fun x ↦ complexPowerNonlinD2 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) w x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) w) x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) w) x)) 2 volume ≤
          ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2) := by
        let w0 : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) w
        let wj : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) w)
        let wi : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) w)
        have h1 := eLpNorm_two_le_mul_of_ae_norm_mul_norm hC2
          (aestronglyMeasurable_complexPowerNonlinD2 p (Lp.aestronglyMeasurable _)
            (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _))
          (Lp.aestronglyMeasurable (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b j) w)))
          (Lp.aestronglyMeasurable (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b i) w)))
          (by
            filter_upwards [hw_ae] with x hwx
            have hr := Real.rpow_le_rpow (norm_nonneg _) hwx (by linarith : 0 ≤ p - 2)
            have hcp : 0 ≤ (p - 1) * (3 + |p - 3|) := mul_nonneg (by linarith) (by positivity)
            calc ‖complexPowerNonlinD2 p (w0 x) (wj x) (wi x)‖
                ≤ (p - 1) * (3 + |p - 3|) * ‖w0 x‖ ^ (p - 2) * ‖wj x‖ * ‖wi x‖ :=
                  norm_complexPowerNonlinD2_le hp _ _ _
              _ = ((p - 1) * (3 + |p - 3|) * ‖w0 x‖ ^ (p - 2)) * (‖wj x‖ * ‖wi x‖) := by ring
              _ ≤ ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2)) * (‖wj x‖ * ‖wi x‖) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hcp) (by positivity))
        have h4 (k : Fin (Module.finrank ℝ E)) :
            eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b k) w))
              4 volume ≤ ENNReal.ofReal (C4 * (M1 * R)) :=
          (hbd_4 (b k) w).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            ((hM1_le k w).trans (mul_le_mul_of_nonneg_left hwR hM1)) hC4.le))
        calc _ ≤ ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2)) *
                  (ENNReal.ofReal (C4 * (M1 * R)) * ENNReal.ofReal (C4 * (M1 * R))) :=
                h1.trans (mul_le_mul_right (mul_le_mul' (h4 j) (h4 i)) _)
          _ = ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC2]
                congr 1; ring
      have hnn_sing :
          0 ≤ (p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2 :=
        mul_nonneg hC2 (sq_nonneg _)
      calc rD2
          ≤ eLpNorm (fun x ↦ complexPowerNonlinD2 p (u0 x) (uj x) (ui x)) 2 volume +
              eLpNorm (fun x ↦ complexPowerNonlinD2 p (v0 x) (vj x) (vi x)) 2 volume :=
              eLpNorm_sub_le one_le_two
        _ ≤ ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2) +
              ENNReal.ofReal ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2) :=
              add_le_add (hsingle u huR hu_ae) (hsingle v hvR hv_ae)
        _ = ENNReal.ofReal
              (2 * ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2)) := by
              rw [← ENNReal.ofReal_add hnn_sing hnn_sing]; congr 1; ring
    have hrD1_le : rD1 ≤ ENNReal.ofReal (2 * (p * MR ^ (p - 1) * (M2 * R))) := by
      have hsingle (w : H^{2}(E, ℂ))
          (hw_ae : ∀ᵐ x ∂(volume : Measure E),
            ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) w x‖ ≤ MR) :
          eLpNorm (fun x ↦ complexPowerNonlinD1 p (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) w x)
            (vij x)) 2 volume ≤ ENNReal.ofReal (p * MR ^ (p - 1) * (M2 * R)) := by
        let cQ : ℝ≥0 := ⟨p * MR ^ (p - 1), hCQ⟩
        have hcQ : ENNReal.ofReal (p * MR ^ (p - 1)) = (cQ : ℝ≥0∞) :=
          ENNReal.ofReal_eq_coe_nnreal hCQ
        have hle : eLpNorm (fun x ↦ complexPowerNonlinD1 p
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) w x) (vij x)) 2 volume ≤
            ENNReal.ofReal (p * MR ^ (p - 1)) * eLpNorm vij 2 volume := by
          rw [hcQ]
          refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := cQ)
            (aestronglyMeasurable_complexPowerNonlinD1 p (Lp.aestronglyMeasurable _)
              (Lp.aestronglyMeasurable _)) ?_ 2
          filter_upwards [hw_ae] with x hwx
          rw [← ofReal_norm, ← ofReal_norm, ← hcQ, ← ENNReal.ofReal_mul hCQ]
          refine ENNReal.ofReal_le_ofReal ?_
          have hrw := Real.rpow_le_rpow (norm_nonneg _) hwx (by linarith : 0 ≤ p - 1)
          exact (norm_complexPowerNonlinD1_le (by linarith) _ _).trans (by gcongr)
        calc _ ≤ ENNReal.ofReal (p * MR ^ (p - 1)) * ENNReal.ofReal (M2 * R) := by
                refine hle.trans ?_
                rw [← Lp.eNorm_def, ← ofReal_norm]
                gcongr
                exact (hM2_le i j v).trans (mul_le_mul_of_nonneg_left hvR hM2)
          _ = ENNReal.ofReal (p * MR ^ (p - 1) * (M2 * R)) := (ENNReal.ofReal_mul hCQ).symm
      have hnn_sing : 0 ≤ p * MR ^ (p - 1) * (M2 * R) :=
        mul_nonneg hCQ (mul_nonneg hM2 hR)
      calc rD1
          ≤ eLpNorm (fun x ↦ complexPowerNonlinD1 p (u0 x) (vij x)) 2 volume +
              eLpNorm (fun x ↦ complexPowerNonlinD1 p (v0 x) (vij x)) 2 volume :=
              eLpNorm_sub_le one_le_two
        _ ≤ ENNReal.ofReal (p * MR ^ (p - 1) * (M2 * R)) +
              ENNReal.ofReal (p * MR ^ (p - 1) * (M2 * R)) :=
              add_le_add (hsingle u hu_ae) (hsingle v hv_ae)
        _ = ENNReal.ofReal (2 * (p * MR ^ (p - 1) * (M2 * R))) := by
              rw [← ENNReal.ofReal_add hnn_sing hnn_sing]; congr 1; ring
    have hrD2_ne : rD2 ≠ ∞ := (hrD2_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hrD1_ne : rD1 ≠ ∞ := (hrD1_le.trans_lt ENNReal.ofReal_lt_top).ne
    constructor
    · let d2Fuv := lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u - F v))
      let d2Fu := lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u))
      let d2Fv := lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F v))
      let d2uv := lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (u - v))
      let d2u := lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) u)
      let d2v := lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)
      have hF_sub : d2Fuv.toLp = d2Fu.toLp - d2Fv.toLp := by
        have hlin : d2Fuv = d2Fu - d2Fv := by simp only [d2Fuv, d2Fu, d2Fv, map_sub]
        rw [hlin, ← BesselPotentialSpace.toLpₗᵢ_apply, ← BesselPotentialSpace.toLpₗᵢ_apply,
          ← BesselPotentialSpace.toLpₗᵢ_apply, map_sub]
      have hu_sub : d2uv.toLp = d2u.toLp - d2v.toLp := by
        have hlin : d2uv = d2u - d2v := by simp only [d2uv, d2u, d2v, map_sub]
        rw [hlin, ← BesselPotentialSpace.toLpₗᵢ_apply, ← BesselPotentialSpace.toLpₗᵢ_apply,
          ← BesselPotentialSpace.toLpₗᵢ_apply, map_sub]
      have hae_eq : (d2Fuv.toLp : E → ℂ) =ᵐ[volume] T0 + (T2 + T1) := by
        rw [hF_sub]
        filter_upwards [Lp.coeFn_sub d2Fu.toLp d2Fv.toLp,
          toLp_lineDerivH_lineDerivH_sobolevRealPowerH2 hd hp u (b j) (b i),
          toLp_lineDerivH_lineDerivH_sobolevRealPowerH2 hd hp v (b j) (b i),
          Lp.coeFn_sub d2u.toLp d2v.toLp] with x hsubF hfu hfv hsubu
        rw [hsubF, Pi.sub_apply, hfu, hfv, Pi.add_apply, Pi.add_apply]
        dsimp only [T0, T2, T1]
        rw [show (lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (u - v))).toLp =
            d2uv.toLp from rfl,
          hu_sub, hsubu, Pi.sub_apply, complexPowerNonlinD1_sub_right]
        ring
      have hnn_L2 : 0 ≤ L2 * ‖u - v‖ := mul_nonneg hL2 (norm_nonneg _)
      have hnn_r : 0 ≤ rD2.toReal + rD1.toReal :=
        add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have hT21 : eLpNorm (T2 + T1) 2 volume ≤ rD2 + rD1 := by
        have hadd := eLpNorm_add_le (f := T2) (g := T1) (μ := volume) one_le_two
        exact hadd
      have htot : eLpNorm (d2Fuv.toLp : E → ℂ) 2 volume ≤
          ENNReal.ofReal (L2 * ‖u - v‖ + (rD2.toReal + rD1.toReal)) := by
        rw [eLpNorm_congr_ae hae_eq]
        calc eLpNorm (T0 + (T2 + T1)) 2 volume
            ≤ eLpNorm T0 2 volume + eLpNorm (T2 + T1) 2 volume :=
              eLpNorm_add_le (f := T0) (g := T2 + T1) (μ := volume) one_le_two
          _ ≤ eLpNorm T0 2 volume + (rD2 + rD1) := add_le_add le_rfl hT21
          _ ≤ ENNReal.ofReal (L2 * ‖u - v‖) +
                (ENNReal.ofReal rD2.toReal + ENNReal.ofReal rD1.toReal) := by
                rw [ENNReal.ofReal_toReal hrD2_ne, ENNReal.ofReal_toReal hrD1_ne]
                exact add_le_add hT0_le le_rfl
          _ = ENNReal.ofReal (L2 * ‖u - v‖ + (rD2.toReal + rD1.toReal)) := by
                rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
                  ← ENNReal.ofReal_add hnn_L2 hnn_r]
      rw [← Lp.eNorm_def, ← ofReal_norm] at htot
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn_L2 hnn_r)).1 htot
    · have h2nn : 0 ≤ 2 * ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2) :=
        mul_nonneg zero_le_two (mul_nonneg hC2 (sq_nonneg _))
      have h1nn : 0 ≤ 2 * (p * MR ^ (p - 1) * (M2 * R)) :=
        mul_nonneg zero_le_two (mul_nonneg hCQ (mul_nonneg hM2 hR))
      have h2r : rD2.toReal ≤
          2 * ((p - 1) * (3 + |p - 3|) * MR ^ (p - 2) * (C4 * (M1 * R)) ^ 2) := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrD2_le
        rw [ENNReal.toReal_ofReal (mul_nonneg zero_le_two (mul_nonneg hC2 (sq_nonneg _)))] at h
        exact h
      have h1r : rD1.toReal ≤ 2 * (p * MR ^ (p - 1) * (M2 * R)) := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrD1_le
        have h1_nn := mul_nonneg zero_le_two (mul_nonneg hCQ (mul_nonneg hM2 hR))
        rw [ENNReal.toReal_ofReal h1_nn] at h
        exact h
      linarith
  -- Combine via `norm_sq_H2_eq` and `sqrt_sq_add_sq_add_sq_le`
  constructor
  · set B1 : ℝ := Real.sqrt 2 * (2 * Real.pi)⁻¹ * (d * L1) * ‖u - v‖
    set B2 : ℝ := (2 * Real.pi) ^ (-2 : ℤ) * (d ^ 2 * L2) * ‖u - v‖ +
      sobolevRealPowerH2Rem p v u
    have hB1 : 0 ≤ B1 := by positivity
    have hB2 : 0 ≤ B2 := add_nonneg (by positivity) (sobolevRealPowerH2Rem_nonneg p v u)
    have hsum1 : 2 * (2 * Real.pi) ^ (-2 : ℤ) *
        ∑ i : Fin (Module.finrank ℝ E),
          ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (F u - F v))‖ ^ 2 ≤
        B1 ^ 2 := by
      have hs : ∑ i : Fin (Module.finrank ℝ E),
          ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (F u - F v))‖ ^ 2 ≤
          (d * L1 * ‖u - v‖) ^ 2 := by
        calc ∑ i : Fin (Module.finrank ℝ E),
              ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
                (lineDerivH ℂ 2 (b i) (F u - F v))‖ ^ 2
            ≤ (∑ i : Fin (Module.finrank ℝ E),
                ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
                  (lineDerivH ℂ 2 (b i) (F u - F v))‖) ^ 2 :=
                sum_sq_le_sq_sum Finset.univ fun _ _ ↦ norm_nonneg _
          _ ≤ (∑ _i : Fin (Module.finrank ℝ E), (L1 * ‖u - v‖)) ^ 2 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                  (Finset.sum_le_sum fun i _ ↦ h1 i) 2
          _ = (d * L1 * ‖u - v‖) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                dsimp [d]; ring
      calc 2 * (2 * Real.pi) ^ (-2 : ℤ) *
            ∑ i, ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
              (lineDerivH ℂ 2 (b i) (F u - F v))‖ ^ 2
          ≤ 2 * (2 * Real.pi) ^ (-2 : ℤ) * (d * L1 * ‖u - v‖) ^ 2 := by gcongr
        _ = B1 ^ 2 := by
              dsimp [B1]
              have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
              have hz2 : (2 * Real.pi) ^ (-2 : ℤ) = ((2 * Real.pi)⁻¹) ^ 2 := by
                rw [zpow_neg, zpow_two, inv_pow, sq]
              rw [hz2]; simp only [mul_pow, hsq2]; ring
    have hsum2 : (2 * Real.pi) ^ (-4 : ℤ) *
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖ ^ 2 ≤
        B2 ^ 2 := by
      have hs : ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖ ^ 2 ≤
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖) ^ 2 := by
        have hprod := sum_sq_le_sq_sum
          (Finset.univ : Finset (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))
          (f := fun ij ↦
            ‖(lineDerivH ℂ (2 - 1) (b ij.1) (lineDerivH ℂ 2 (b ij.2) (F u - F v))).toLp‖)
          (fun _ _ ↦ norm_nonneg _)
        simpa only [Fintype.sum_prod_type] using hprod
      have hlin : (2 * Real.pi) ^ (-2 : ℤ) *
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖ ≤ B2 := by
        let remTerm : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ := fun i j ↦
          (eLpNorm (fun x ↦
            complexPowerNonlinD2 p (u0 x)
              (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) u) x)
              (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) u) x) -
            complexPowerNonlinD2 p (v0 x)
              (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) v) x)
              (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x))
            2 volume).toReal +
          (eLpNorm (fun x ↦
            complexPowerNonlinD1 p (u0 x)
              ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x) -
            complexPowerNonlinD1 p (v0 x)
              ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x))
            2 volume).toReal
        have hsum_le : ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖ ≤
            d ^ 2 * L2 * ‖u - v‖ +
              ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E), remTerm i j := by
          calc _ ≤ ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
                (L2 * ‖u - v‖ + remTerm i j) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (h2_and_rem i j).1
            _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
                dsimp [d]; ring
        have hrem_eq : (2 * Real.pi) ^ (-2 : ℤ) *
            ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E), remTerm i j =
            sobolevRealPowerH2Rem p v u := by
          rw [sobolevRealPowerH2Rem_def]
        calc (2 * Real.pi) ^ (-2 : ℤ) *
              ∑ i, ∑ j, ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖
            ≤ (2 * Real.pi) ^ (-2 : ℤ) *
                (d ^ 2 * L2 * ‖u - v‖ + ∑ i, ∑ j, remTerm i j) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (2 * Real.pi) ^ (-2 : ℤ) * (d ^ 2 * L2) * ‖u - v‖ +
                (2 * Real.pi) ^ (-2 : ℤ) * ∑ i, ∑ j, remTerm i j := by ring
          _ = B2 := by rw [hrem_eq]
      have hz4 : (2 * Real.pi) ^ (-4 : ℤ) = ((2 * Real.pi) ^ (-2 : ℤ)) ^ 2 := by
        rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_two, inv_pow]; ring
      calc (2 * Real.pi) ^ (-4 : ℤ) *
            ∑ i, ∑ j, ‖(lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖ ^ 2
          ≤ (2 * Real.pi) ^ (-4 : ℤ) *
              (∑ i, ∑ j, ‖(lineDerivH ℂ (2 - 1) (b i)
                (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖) ^ 2 := by
              gcongr
        _ = ((2 * Real.pi) ^ (-2 : ℤ) *
              ∑ i, ∑ j, ‖(lineDerivH ℂ (2 - 1) (b i)
                (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖) ^ 2 := by
              rw [hz4, mul_pow]
        _ ≤ B2 ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
    have hnorm_eq : ‖F u - F v‖ = Real.sqrt (‖F u - F v‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hnorm_eq, norm_sq_H2_eq b]
    calc Real.sqrt (‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (F u - F v)‖ ^ 2 +
            2 * (2 * Real.pi) ^ (-2 : ℤ) *
              ∑ i, ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
                (lineDerivH ℂ 2 (b i) (F u - F v))‖ ^ 2 +
            (2 * Real.pi) ^ (-4 : ℤ) *
              ∑ i, ∑ j, ‖(lineDerivH ℂ (2 - 1) (b i)
                (lineDerivH ℂ 2 (b j) (F u - F v))).toLp‖ ^ 2)
        ≤ Real.sqrt ((L0 * ‖u - v‖) ^ 2 + B1 ^ 2 + B2 ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have h0sq := pow_le_pow_left₀ (norm_nonneg _) h0 2
            linarith
      _ ≤ L0 * ‖u - v‖ + B1 + B2 := sqrt_sq_add_sq_add_sq_le (by positivity) hB1 hB2
      _ = L * ‖u - v‖ + sobolevRealPowerH2Rem p v u := by dsimp [L, B1, B2]; ring
  · rw [sobolevRealPowerH2Rem_def]
    calc (2 * Real.pi) ^ (-2 : ℤ) * _
        ≤ (2 * Real.pi) ^ (-2 : ℤ) * ∑ _i : Fin (Module.finrank ℝ E),
            ∑ _j : Fin (Module.finrank ℝ E), Mterm := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (h2_and_rem i j).2
      _ = M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [M, d]; ring

/-- **Remainder vanishing under `H²`-bounded `L²` convergence**: if `(u_n)` is bounded in
`H²(E, ℂ)` and `sobolevToLp2 _ (u_n - v) → 0` in `L²(E, ℂ)`, then
`sobolevRealPowerH2Rem p v (u_n) → 0`. -/
theorem tendsto_sobolevRealPowerH2Rem_zero (hd : Module.finrank ℝ E ≤ 3) {p : ℝ} (hp : 2 ≤ p)
    {R : ℝ} (v : H^{2}(E, ℂ)) (u : ℕ → H^{2}(E, ℂ)) (hu : ∀ n, ‖u n‖ ≤ R)
    (hlim : Tendsto (fun n ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n - v)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ sobolevRealPowerH2Rem p v (u n)) atTop (𝓝 0) := by
  let b := stdOrthonormalBasis ℝ E
  set R' : ℝ := max R ‖v‖
  have hR'0 : 0 ≤ R' := le_trans (norm_nonneg v) (le_max_right _ _)
  have hvR' : ‖v‖ ≤ R' := le_max_right _ _
  have huR' (n : ℕ) : ‖u n‖ ≤ R' := (hu n).trans (le_max_left _ _)
  have huvR' (n : ℕ) : ‖u n - v‖ ≤ 2 * R' :=
    (norm_sub_le (u n) v).trans (by linarith [huR' n, hvR'])
  let u0 : ℕ → E → ℂ := fun n ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n)
  let v0 : E → ℂ := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v
  -- 1. `u n - v → 0` in `L^∞` via `H^{7/4}` Sobolev interpolation + embedding
  have hd74 : (Module.finrank ℝ E : ℝ) < 2 * (7 / 4 : ℝ) := by
    have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
    linarith
  obtain ⟨C74, hC74, hbd74⟩ := exists_eLpNorm_top_sobolevToLp2_le (E := E) hd74
  have hnorm_L2 : Tendsto (fun n ↦ ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n - v)‖)
      atTop (𝓝 0) := by simpa using hlim.norm
  have h74_lim : Tendsto (fun n ↦ ‖BesselPotentialSpace.inclusion (by norm_num : (7 / 4 : ℝ) ≤ 2)
      (u n - v)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (show Tendsto (fun n ↦ ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n - v)‖ ^ (1 / 8 : ℝ) *
          (2 * R') ^ (7 / 8 : ℝ)) atTop (𝓝 0) by
        have h1 : Tendsto (fun n ↦ ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n - v)‖ ^
            (1 / 8 : ℝ)) atTop (𝓝 0) := by
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0)] using
            ((continuous_id.rpow_const fun _ ↦
              Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 8)).tendsto 0).comp hnorm_L2
        simpa using h1.mul_const ((2 * R') ^ (7 / 8 : ℝ)))
    have hint := norm_inclusion_le_sobolevToLp2_rpow_mul_rpow (by norm_num : (0 : ℝ) ≤ 7 / 4)
      (by norm_num : (7 / 4 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 2) (u n - v)
    rw [show 1 - (7 / 4 : ℝ) / 2 = 1 / 8 by norm_num, show (7 / 4 : ℝ) / 2 = 7 / 8 by norm_num]
      at hint
    exact hint.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (huvR' n) (by norm_num))
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hu_inf_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ u0 n x - v0 x) ∞ volume) atTop (𝓝 0) := by
    have hle (n : ℕ) : eLpNorm (fun x ↦ u0 n x - v0 x) ∞ volume ≤
        ENNReal.ofReal (C74 * ‖BesselPotentialSpace.inclusion (by norm_num : (7 / 4 : ℝ) ≤ 2)
          (u n - v)‖) := by
      have heq_lp : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n - v) =
          sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 7 / 4)
            (BesselPotentialSpace.inclusion (by norm_num : (7 / 4 : ℝ) ≤ 2) (u n - v)) := by
        refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
          (μ := (volume : Measure E)) (p := 2)) ?_
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          toDistr_sobolevToLp2, BesselPotentialSpace.toDistr_inclusion]
      have hcongr : (fun x ↦ u0 n x - v0 x) =ᵐ[volume]
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 7 / 4)
            (BesselPotentialSpace.inclusion (by norm_num : (7 / 4 : ℝ) ≤ 2) (u n - v)) :
            E → ℂ) := by
        rw [← heq_lp, map_sub]; exact (Lp.coeFn_sub _ _).symm
      rw [eLpNorm_congr_ae hcongr]
      exact hbd74 _
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal (C74 *
        ‖BesselPotentialSpace.inclusion (by norm_num : (7 / 4 : ℝ) ≤ 2) (u n - v)‖))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ C74 *
          ‖BesselPotentialSpace.inclusion (by norm_num : (7 / 4 : ℝ) ≤ 2) (u n - v)‖)
          atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul h74_lim
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle
  -- 2. `∂_{b i}(u n - v) → 0` in `L⁴` via `H¹` interpolation + multiplicative `H¹ → L⁴` GN
  have h1_lim : Tendsto (fun n ↦ ‖BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)
      (u n - v)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (show Tendsto (fun n ↦ ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n - v)‖ ^ (1 / 2 : ℝ) *
          (2 * R') ^ (1 / 2 : ℝ)) atTop (𝓝 0) by
        have h1 : Tendsto (fun n ↦ ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n - v)‖ ^
            (1 / 2 : ℝ)) atTop (𝓝 0) := by
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
            ((continuous_id.rpow_const fun _ ↦
              Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hnorm_L2
        simpa using h1.mul_const ((2 * R') ^ (1 / 2 : ℝ)))
    have hint := norm_inclusion_le_sobolevToLp2_rpow_mul_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 2) (u n - v)
    rw [show 1 - (1 : ℝ) / 2 = 1 / 2 by norm_num] at hint
    exact hint.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (huvR' n) (by norm_num))
      (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨Cgn, hCgn, hgn⟩ := exists_eLpNorm_four_le_rpow_sobolevToLp2_mul_rpow (E := E) hd
  set θ : ℝ := (Module.finrank ℝ E : ℝ) / 4
  have hθ0 : 0 ≤ θ := by positivity
  have h1θ_pos : 0 < 1 - θ := by
    have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
    dsimp only [θ]; linarith
  have hd_L4_lim (i : Fin (Module.finrank ℝ E)) :
      Tendsto (fun n ↦ eLpNorm (fun x ↦
        sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (u n)) x -
          sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x) 4 volume)
        atTop (𝓝 0) := by
    have hL2_bi : Tendsto (fun n ↦ ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
        (lineDerivH ℂ 2 (b i) (u n - v))‖) atTop (𝓝 0) := by
      have heq (n : ℕ) : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b i) (u n - v)) =
          (lineDerivH ℂ 1 (b i) (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)
            (u n - v))).toLp := by
        refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
          (μ := (volume : Measure E)) (p := 2)) ?_
        have h0 : ((lineDerivH ℂ 1 (b i) (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)
            (u n - v))).toLp : 𝓢'(E, ℂ)) =
            (lineDerivH ℂ 1 (b i) (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)
              (u n - v))).toDistr := by
          have hb := (lineDerivH ℂ 1 (b i)
            (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)
              (u n - v))).bessel_toDistr_eq_toLp
          have h10 : besselPotential E ℂ (1 - 1) = ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) := by
            rw [sub_self, besselPotential_zero]
          rw [h10, ContinuousLinearMap.id_apply] at hb
          exact hb.symm
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, h0,
          toDistr_sobolevToLp2, toDistr_lineDerivH, BesselPotentialSpace.toDistr_inclusion]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (show Tendsto (fun n ↦ ‖lineDerivH (E := E) ℂ 1 (b i)‖ *
            ‖BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) (u n - v)‖) atTop (𝓝 0) by
          simpa using tendsto_const_nhds.mul h1_lim)
      rw [heq n, BesselPotentialSpace.norm_toLp_eq]
      exact (lineDerivH ℂ 1 (b i)).le_opNorm _
    set B : ℝ := ‖lineDerivH (E := E) ℂ 2 (b i)‖ * (2 * R')
    have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (by linarith)
    have hle (n : ℕ) : eLpNorm (fun x ↦
        sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (u n)) x -
          sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x) 4 volume ≤
        ENNReal.ofReal (Cgn * ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b i) (u n - v))‖ ^ (1 - θ) * B ^ θ) := by
      have hcongr : (fun x ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b i) (u n)) x -
          sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x) =ᵐ[volume]
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b i) (u n - v)) : E → ℂ) := by
        rw [map_sub, map_sub]; exact (Lp.coeFn_sub _ _).symm
      rw [eLpNorm_congr_ae hcongr]
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      have hgn_n : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b i) (u n - v))) 4 volume ≤
          ENNReal.ofReal (Cgn * ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b i) (u n - v))‖ ^ (1 - θ) *
            ‖lineDerivH ℂ 2 (b i) (u n - v)‖ ^ θ) := by
        have hcast : ∀ (s : ℝ) (hs : s = 1) (w : H^{s}(E, ℂ)),
            eLpNorm (sobolevToLp2 (hs ▸ zero_le_one) w) 4 volume ≤
              ENNReal.ofReal (Cgn * ‖sobolevToLp2 (hs ▸ zero_le_one) w‖ ^ (1 - θ) * ‖w‖ ^ θ) := by
          intro s hs w; subst hs; exact hgn w
        exact hcast (2 - 1) h21 (lineDerivH ℂ 2 (b i) (u n - v))
      refine hgn_n.trans (ENNReal.ofReal_le_ofReal ?_)
      have hbound : ‖lineDerivH ℂ 2 (b i) (u n - v)‖ ≤ B :=
        ((lineDerivH ℂ 2 (b i)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (huvR' n) (norm_nonneg _))
      gcongr
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal (Cgn *
        ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (u n - v))‖ ^ (1 - θ) *
          B ^ θ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b i) (u n - v))‖ ^ (1 - θ)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow h1θ_pos.ne'] using
          ((continuous_id.rpow_const fun _ ↦ Or.inr h1θ_pos.le).tendsto 0).comp hL2_bi
      have h2 : Tendsto (fun n ↦ Cgn * ‖sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b i) (u n - v))‖ ^ (1 - θ) * B ^ θ) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul h1).mul_const (B ^ θ)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle
  -- 3. Apply `tendsto_eLpNorm_two_complexPowerNonlinD2_sub` & `D1_sub` to every `(i, j)` pair
  have hd2 : (Module.finrank ℝ E : ℝ) < 2 * 2 := by
    have : (Module.finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hd
    linarith
  obtain ⟨Cinf, hCinf, hbd_inf⟩ := exists_eLpNorm_top_sobolevToLp2_le (E := E) hd2
  obtain ⟨C4, hC4, hbd_4⟩ := eLpNorm_four_lineDerivH2_le (E := E) hd
  set M : ℝ := Cinf * R'
  have hM : 0 ≤ M := mul_nonneg hCinf.le hR'0
  have hv_M : ∀ᵐ x ∂(volume : Measure E), ‖v0 x‖ ≤ M :=
    ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _) hM
      ((hbd_inf v).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvR' hCinf.le)))
  have hu_M (n : ℕ) : ∀ᵐ x ∂(volume : Measure E), ‖u0 n x‖ ≤ M :=
    ae_le_of_eLpNorm_top_le (Lp.aestronglyMeasurable _) hM
      ((hbd_inf (u n)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (huR' n) hCinf.le)))
  have hterm (i j : Fin (Module.finrank ℝ E)) :
      Tendsto (fun n ↦
        (eLpNorm (fun x ↦
          complexPowerNonlinD2 p (u0 n x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) (u n)) x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (u n)) x) -
          complexPowerNonlinD2 p (v0 x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) v) x)
            (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x))
          2 volume).toReal +
        (eLpNorm (fun x ↦
          complexPowerNonlinD1 p (u0 n x)
            ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x) -
          complexPowerNonlinD1 p (v0 x)
            ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x))
          2 volume).toReal) atTop (𝓝 0) := by
    let vij : E → ℂ := (lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp
    have hD2 : Tendsto (fun n ↦ eLpNorm (fun x ↦
        complexPowerNonlinD2 p (u0 n x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) (u n)) x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (u n)) x) -
        complexPowerNonlinD2 p (v0 x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) v) x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x))
        2 volume) atTop (𝓝 0) := by
      have hvj4 : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b j) v)) 4 volume ≠ ∞ :=
        ((hbd_4 (b j) v).trans_lt ENNReal.ofReal_lt_top).ne
      have hvi4 : eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
          (lineDerivH ℂ 2 (b i) v)) 4 volume ≠ ∞ :=
        ((hbd_4 (b i) v).trans_lt ENNReal.ofReal_lt_top).ne
      have hui4 : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n,
          eLpNorm (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1)
            (lineDerivH ℂ 2 (b i) (u n))) 4 volume ≤ B := by
        refine ⟨ENNReal.ofReal (C4 * (‖lineDerivH (E := E) ℂ 2 (b i)‖ * R')),
          ENNReal.ofReal_ne_top, fun n ↦ (hbd_4 (b i) (u n)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
        have h1 : ‖lineDerivH ℂ 2 (b i) (u n)‖ ≤ ‖lineDerivH (E := E) ℂ 2 (b i)‖ * R' :=
          ((lineDerivH ℂ 2 (b i)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (huR' n) (norm_nonneg _))
        exact mul_le_mul_of_nonneg_left h1 hC4.le
      exact tendsto_eLpNorm_two_complexPowerNonlinD2_sub hp hM (Lp.aestronglyMeasurable _)
        (fun _ ↦ Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _) (fun _ ↦ Lp.aestronglyMeasurable _)
        (fun _ ↦ Lp.aestronglyMeasurable _) hv_M hu_M hvj4 hvi4 hui4 hu_inf_lim
        (hd_L4_lim j) (hd_L4_lim i) (ae_lineDerivH2_eq_zero_of_sobolevToLp2_eq_zero v (b j))
    have hD1 : Tendsto (fun n ↦ eLpNorm (fun x ↦
        complexPowerNonlinD1 p (u0 n x) (vij x) -
        complexPowerNonlinD1 p (v0 x) (vij x)) 2 volume) atTop (𝓝 0) := by
      have hbd : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ _n : ℕ, eLpNorm vij 2 volume ≤ B :=
        ⟨eLpNorm vij 2 volume, (Lp.memLp _).eLpNorm_ne_top, fun _ ↦ le_rfl⟩
      have hzero : Tendsto (fun _n : ℕ ↦ eLpNorm (fun x ↦ vij x - vij x) 2 volume)
          atTop (𝓝 0) := by simp
      exact tendsto_eLpNorm_two_complexPowerNonlinD1_sub hp hM (Lp.aestronglyMeasurable _)
        (fun _ ↦ Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
        (fun _ ↦ Lp.aestronglyMeasurable _) hv_M hu_M hbd hu_inf_lim hzero
    have hD2r : Tendsto (fun n ↦ (eLpNorm (fun x ↦
        complexPowerNonlinD2 p (u0 n x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) (u n)) x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (u n)) x) -
        complexPowerNonlinD2 p (v0 x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) v) x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x))
        2 volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD2
    have hD1r : Tendsto (fun n ↦ (eLpNorm (fun x ↦
        complexPowerNonlinD1 p (u0 n x) (vij x) -
        complexPowerNonlinD1 p (v0 x) (vij x)) 2 volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD1
    simpa using hD2r.add hD1r
  have hsum : Tendsto (fun n ↦ ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      ((eLpNorm (fun x ↦
        complexPowerNonlinD2 p (u0 n x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) (u n)) x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) (u n)) x) -
        complexPowerNonlinD2 p (v0 x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b j) v) x)
          (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2 - 1) (lineDerivH ℂ 2 (b i) v) x))
        2 volume).toReal +
      (eLpNorm (fun x ↦
        complexPowerNonlinD1 p (u0 n x)
          ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x) -
        complexPowerNonlinD1 p (v0 x)
          ((lineDerivH ℂ (2 - 1) (b i) (lineDerivH ℂ 2 (b j) v)).toLp x))
        2 volume).toReal)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j
  simp_rw [sobolevRealPowerH2Rem_def]
  simpa using tendsto_const_nhds.mul hsum

/-- **Strong `H²(E, ℂ)` continuity of `u ↦ |u|^{p - 1} u`** for all `finrank ℝ E ≤ 3` and all
real exponents `p ≥ 2`. -/
theorem continuous_sobolevRealPowerH2 (hd : Module.finrank ℝ E ≤ 3) {p : ℝ} (hp : 2 ≤ p) :
    Continuous (sobolevRealPowerH2 (E := E) hd hp) := by
  rw [continuous_iff_seqContinuous]
  intro u v huv
  obtain ⟨R0, hR0⟩ := (huv.norm).isBoundedUnder_le
  rw [Filter.eventually_map, Filter.eventually_atTop] at hR0
  obtain ⟨N, hN⟩ := hR0
  let S : Finset ℕ := Finset.range (N + 1)
  set R : ℝ := max (max ‖v‖ R0) (S.sup' ⟨0, by simp [S]⟩ (fun k ↦ ‖u k‖))
  have hR : 0 ≤ R := le_trans (norm_nonneg v) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hvR : ‖v‖ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have huR (n : ℕ) : ‖u n‖ ≤ R := by
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (f := fun k ↦ ‖u k‖)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) (le_max_right _ _)
    · exact le_trans (hN n (by omega)) (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨L, _, _, _, hgron⟩ := exists_norm_sobolevRealPowerH2_sub_le_gronwall (E := E) hd hp hR
  have hL2 : Tendsto (fun n ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n - v)) atTop (𝓝 0) := by
    have h1 := ((sobolevToLp2 (E := E) (by norm_num : (0 : ℝ) ≤ 2)).continuous.tendsto v).comp huv
    have h2 : Tendsto (fun n ↦ sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) (u n) -
        sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        h1.sub (tendsto_const_nhds (x := sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) v))
    simpa only [map_sub] using h2
  have hrem := tendsto_sobolevRealPowerH2Rem_zero hd hp v u huR hL2
  have hnorm : Tendsto (fun n ↦ ‖u n - v‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 huv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hgron (u n) v (huR n) hvR).1) ?_
  simpa using (tendsto_const_nhds.mul hnorm).add hrem

end RealPowerH2Continuity

end TauCeti
