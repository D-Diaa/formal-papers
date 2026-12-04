module

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearCalderonZygmund.Basic
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Vector-Space Calderón–Zygmund Decomposition and Iterated Decay Estimates

`E`-valued Calderón–Zygmund decomposition on finite-dimensional real inner product spaces `E`
(transferred from `Fin (Module.finrank ℝ E) → ℝ` via an orthonormal coordinate equivalence) and
iterated `d`-coordinate shifted tail decay bounds for multilinear Calderón–Zygmund theory.

## Main declarations

* `MeasureTheory.lintegral_ofReal_add_sum_half_norm_sub_le`: shifted `d`-tuple Euclidean tail
  integral estimate for `(R + ∑ k, ‖x - w k‖ / 2) ^ (-(d * n + s))` (`s > 0`, `R > 0`).
* `MeasureTheory.czCubes`, `MeasureTheory.czSet`, `MeasureTheory.czCenter`,
  `MeasureTheory.czRadius`, `MeasureTheory.czGood`, `MeasureTheory.czBadPiece`,
  `MeasureTheory.czBad`: `E`-domain Calderón–Zygmund cubes, good part, and mean-zero bad pieces,
  together with `L¹`/`L^p`/`L_c^∞` bounds and dilated-ball measure control.
* `MeasureTheory.lintegral_prod_czGood_or_czBad_mul_rpow_le`: iterated `d`-coordinate integral
  bound against `(R + ∑ k, ‖x - w k‖ / 2) ^ (-p)` outside the `2`-dilated Calderón–Zygmund balls.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section CZDecomp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma finrank_piLp_fin (d : ℕ) :
    Module.finrank ℝ (PiLp 2 (fun _ : Fin d ↦ E)) = d * Module.finrank ℝ E := by
  rw [Module.finrank_eq_card_basis (Pi.orthonormalBasis fun _ : Fin d ↦
    stdOrthonormalBasis ℝ E).toBasis, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul]

/-- Shifted `d`-tuple Euclidean tail integral bound for `(R + ∑ k, ‖x - w k‖ / 2) ^ (-(d * n + s))`
when `0 < s` and `0 < R`. -/
theorem lintegral_ofReal_add_sum_half_norm_sub_le (d : ℕ) {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) (x : E) :
    ∫⁻ w : Fin d → E, ENNReal.ofReal
        ((R + ∑ k : Fin d, ‖x - w k‖ / 2) ^ (-((d * Module.finrank ℝ E : ℕ) + s : ℝ))) ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d * Module.finrank ℝ E : ℕ) + s : ℝ)) *
        ((volume : Measure (PiLp 2 (fun _ : Fin d ↦ E))) (ball 0 1) +
          (volume : Measure (PiLp 2 (fun _ : Fin d ↦ E))) (ball 0 1) *
            ENNReal.ofReal ((2 : ℝ) ^ (d * Module.finrank ℝ E) / (1 - (2 : ℝ) ^ (-s)))) *
        ENNReal.ofReal (R ^ (-s)) := by
  set N : ℕ := d * Module.finrank ℝ E
  set p : ℝ := (N : ℝ) + s
  have hp_pos : 0 < p := by positivity
  let W := PiLp 2 (fun _ : Fin d ↦ E)
  have hfinW : Module.finrank ℝ W = N := finrank_piLp_fin d
  have hmp_shift : MeasurePreserving (fun w : Fin d → E ↦ fun k ↦ x - w k) volume volume :=
    volume_preserving_pi fun _ ↦ by
      convert (measurePreserving_add_left (volume : Measure E) x).comp
        (Measure.measurePreserving_neg (volume : Measure E)) using 1
      ext y; simp [sub_eq_add_neg]
  have hshift : ∫⁻ w : Fin d → E, ENNReal.ofReal
      ((R + ∑ k : Fin d, ‖x - w k‖ / 2) ^ (-p)) ∂volume =
      ∫⁻ w : Fin d → E, ENNReal.ofReal ((R + ∑ k : Fin d, ‖w k‖ / 2) ^ (-p)) ∂volume := by
    rw [← hmp_shift.lintegral_comp_emb (MeasurableEquiv.piCongrRight
      fun _ : Fin d ↦ (Homeomorph.subLeft x).toMeasurableEquiv).measurableEmbedding]
    exact lintegral_congr fun w ↦ by simp [sub_sub_cancel]
  rw [hshift]
  have hpoint : ∀ w : Fin d → E,
      ENNReal.ofReal ((R + ∑ k : Fin d, ‖w k‖ / 2) ^ (-p)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) *
        ENNReal.ofReal ((R + ‖WithLp.toLp 2 w‖) ^ (-p)) := fun w ↦ by
    have hnorm : ‖WithLp.toLp 2 w‖ ≤ ∑ k : Fin d, ‖w k‖ := by
      have hsq : ‖WithLp.toLp 2 w‖ ^ 2 ≤ (∑ k : Fin d, ‖w k‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k : Fin d ↦ ‖w k‖)
            fun _ _ ↦ norm_nonneg _
      nlinarith [norm_nonneg (WithLp.toLp 2 w),
        Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (w k)]
    have h1 : (R + ‖WithLp.toLp 2 w‖) / 2 ≤ R + ∑ k : Fin d, ‖w k‖ / 2 := by
      rw [← Finset.sum_div]; linarith
    have hpos : 0 < (R + ‖WithLp.toLp 2 w‖) / 2 := by positivity
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (R + ∑ k : Fin d, ‖w k‖ / 2) ^ (-p)
        ≤ ((R + ‖WithLp.toLp 2 w‖) / 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos hpos h1 (by linarith)
      _ = (2 : ℝ) ^ p * (R + ‖WithLp.toLp 2 w‖) ^ (-p) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
  have hmp_W : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → E)) volume
      (volume : Measure W) :=
    (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin d ↦ E)).symm
  have hmeas_int : Measurable (fun u : W ↦ ENNReal.ofReal ((R + ‖u‖) ^ (-p))) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_const.add continuous_norm).measurable).pow_const (-p))
  have hmeas_w : Measurable (fun w : Fin d → E ↦ ENNReal.ofReal ((R + ‖WithLp.toLp 2 w‖) ^ (-p))) :=
    hmeas_int.comp (MeasurableEquiv.toLp 2 (Fin d → E)).measurable
  have hW_eq : ∫⁻ w : Fin d → E, ENNReal.ofReal ((R + ‖WithLp.toLp 2 w‖) ^ (-p)) ∂volume =
      ∫⁻ u : W, ENNReal.ofReal ((R + ‖u‖) ^ (-p)) ∂volume := by
    rw [← hmp_W.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → E)).measurableEmbedding]
    rfl
  calc ∫⁻ w : Fin d → E, ENNReal.ofReal ((R + ∑ k : Fin d, ‖w k‖ / 2) ^ (-p)) ∂volume
      ≤ ∫⁻ w : Fin d → E, ENNReal.ofReal ((2 : ℝ) ^ p) *
          ENNReal.ofReal ((R + ‖WithLp.toLp 2 w‖) ^ (-p)) ∂volume := lintegral_mono hpoint
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          ∫⁻ u : W, ENNReal.ofReal ((R + ‖u‖) ^ (-p)) ∂volume := by
        rw [lintegral_const_mul _ hmeas_w, hW_eq]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
        (((volume : Measure W) (ball 0 1) + (volume : Measure W) (ball 0 1) *
          ENNReal.ofReal ((2 : ℝ) ^ N / (1 - (2 : ℝ) ^ (-s)))) * ENNReal.ofReal (R ^ (-s))) := by
        have hball : ∫⁻ u in closedBall (0 : W) R, ENNReal.ofReal ((R + ‖u‖) ^ (-p)) ∂volume ≤
            (volume : Measure W) (ball 0 1) * ENNReal.ofReal (R ^ (-s)) := by
          calc ∫⁻ u in closedBall (0 : W) R, ENNReal.ofReal ((R + ‖u‖) ^ (-p)) ∂volume
              ≤ ∫⁻ _ in closedBall (0 : W) R, ENNReal.ofReal (R ^ (-p)) ∂volume :=
                setLIntegral_mono measurable_const fun u _ ↦ ENNReal.ofReal_le_ofReal
                  (Real.rpow_le_rpow_of_nonpos hR (by linarith [norm_nonneg u]) (by linarith))
            _ = ENNReal.ofReal (R ^ (-p)) * (volume : Measure W) (closedBall 0 R) := by
                rw [setLIntegral_const]
            _ = (volume : Measure W) (ball 0 1) * ENNReal.ofReal (R ^ (-s)) := by
                rw [Measure.addHaar_closedBall (volume : Measure W) (0 : W) hR.le, hfinW,
                  show ENNReal.ofReal (R ^ (-p)) *
                    (ENNReal.ofReal (R ^ N) * (volume : Measure W) (ball 0 1)) =
                    (volume : Measure W) (ball 0 1) *
                      (ENNReal.ofReal (R ^ (-p)) * ENNReal.ofReal (R ^ N)) by ring,
                  ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast R N,
                  ← Real.rpow_add hR, show -p + (N : ℝ) = -s by simp [p]]
        have htail : ∫⁻ u in (closedBall (0 : W) R)ᶜ, ENNReal.ofReal ((R + ‖u‖) ^ (-p)) ∂volume ≤
            (volume : Measure W) (ball 0 1) *
              ENNReal.ofReal ((2 : ℝ) ^ N / (1 - (2 : ℝ) ^ (-s))) *
              ENNReal.ofReal (R ^ (-s)) := by
          have hcompl : (closedBall (0 : W) R)ᶜ = {u : W | R < ‖u‖} := by
            ext u; simp [mem_closedBall, dist_zero_right]
          rw [hcompl]
          calc ∫⁻ u in {u : W | R < ‖u‖}, ENNReal.ofReal ((R + ‖u‖) ^ (-p)) ∂volume
              ≤ ∫⁻ u in {u : W | R < ‖u‖}, ENNReal.ofReal (‖u‖ ^ (-p)) ∂volume :=
                setLIntegral_mono (ENNReal.measurable_ofReal.comp
                  (continuous_norm.measurable.pow_const (-p))) fun u (hu : R < ‖u‖) ↦
                  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (hR.trans hu)
                    (by linarith) (by linarith))
            _ ≤ (volume : Measure W) (ball 0 1) *
                  ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ W : ℝ) /
                    (1 - (2 : ℝ) ^ ((Module.finrank ℝ W : ℝ) - p)) *
                    R ^ ((Module.finrank ℝ W : ℝ) - p)) :=
                Measure.setLIntegral_ofReal_norm_rpow_neg_le (volume : Measure W)
                  (by rw [hfinW]; linarith) hR
            _ = (volume : Measure W) (ball 0 1) *
                  ENNReal.ofReal ((2 : ℝ) ^ N / (1 - (2 : ℝ) ^ (-s))) *
                  ENNReal.ofReal (R ^ (-s)) := by
                rw [hfinW, Real.rpow_natCast, show (N : ℝ) - p = -s by simp [p],
                  ENNReal.ofReal_mul (div_nonneg (by positivity)
                    (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                      (by linarith)))), ← mul_assoc]
        refine mul_le_mul_right ?_ _
        rw [← lintegral_add_compl (fun u : W ↦ ENNReal.ofReal ((R + ‖u‖) ^ (-p)))
          (s := closedBall (0 : W) R) measurableSet_closedBall]
        exact (add_le_add hball htail).trans_eq (by ring)
    _ = _ := by rw [← mul_assoc]

/-- Orthonormal coordinate equivalence between `E` and `Fin (Module.finrank ℝ E) → ℝ`. -/
noncomputable def czEquiv : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ))

theorem measurePreserving_czEquiv :
    MeasurePreserving (czEquiv (E := E)) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin (Module.finrank ℝ E))).comp
    (stdOrthonormalBasis ℝ E).measurePreserving_repr

theorem measurePreserving_czEquiv_symm :
    MeasurePreserving (czEquiv (E := E)).symm volume volume :=
  (stdOrthonormalBasis ℝ E).measurePreserving_repr_symm.comp
    (PiLp.volume_preserving_toLp (Fin (Module.finrank ℝ E)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_czEquiv_symm_le (u : Fin (Module.finrank ℝ E) → ℝ) :
    ‖(czEquiv (E := E)).symm u‖ ≤ Real.sqrt (Module.finrank ℝ E) * ‖u‖ := by
  have heq : ‖(czEquiv (E := E)).symm u‖ = ‖WithLp.toLp 2 u‖ :=
    (stdOrthonormalBasis ℝ E).repr.symm.norm_map (WithLp.toLp 2 u)
  rw [heq]
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ (Real.sqrt (Module.finrank ℝ E) * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : Fin (Module.finrank ℝ E), ‖(WithLp.toLp 2 u).ofLp i‖ ^ 2
        ≤ ∑ _ : Fin (Module.finrank ℝ E), ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.norm_eq_abs, sq_abs] using
            pow_le_pow_left₀ (norm_nonneg (u i)) (norm_le_pi_norm u i) 2
      _ = (Module.finrank ℝ E : ℝ) * ‖u‖ ^ 2 := by simp
  nlinarith [norm_nonneg (WithLp.toLp 2 u),
    mul_nonneg (Real.sqrt_nonneg (Module.finrank ℝ E)) (norm_nonneg u)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.czEquiv`. -/
theorem czEquiv_def :
    czEquiv (E := E) = (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ)) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Calderón–Zygmund cubes of `f : E → ℂ` at height `α` in orthonormal coordinates. -/
noncomputable def czCubes (f : E → ℂ) (α : ℝ≥0∞) :
    Set (ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :=
  TauCeti.calderonZygmundCubes (fun u ↦ ‖f ((czEquiv (E := E)).symm u)‖ₑ) α

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.czCubes`. -/
theorem czCubes_def (f : E → ℂ) (α : ℝ≥0∞) :
    czCubes f α =
      TauCeti.calderonZygmundCubes (fun u ↦ ‖f ((czEquiv (E := E)).symm u)‖ₑ) α := rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- The `E`-domain dyadic cube associated with `Q`. -/
noncomputable def czSet (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) : Set E :=
  czEquiv ⁻¹' TauCeti.dyadicCube Q.1 Q.2

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.czSet`. -/
theorem czSet_def (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    czSet (E := E) Q = czEquiv ⁻¹' TauCeti.dyadicCube Q.1 Q.2 := rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Membership characterization for `MeasureTheory.czSet`. -/
@[simp, grind =]
theorem mem_czSet_iff {Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)} {x : E} :
    x ∈ czSet (E := E) Q ↔ czEquiv x ∈ TauCeti.dyadicCube Q.1 Q.2 := Iff.rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Geometric center in `E` of the dyadic cube `czSet Q`. -/
noncomputable def czCenter (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) : E :=
  czEquiv.symm (fun i ↦ ((Q.2 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ Q.1)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.czCenter`. -/
theorem czCenter_def (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    czCenter (E := E) Q =
      czEquiv.symm (fun i ↦ ((Q.2 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ Q.1) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Euclidean diameter scale `√n * 2^Q.1` of `czSet Q`. -/
noncomputable def czRadius (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) : ℝ :=
  Real.sqrt (Module.finrank ℝ E) * (2 : ℝ) ^ Q.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.czRadius`. -/
theorem czRadius_def (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    czRadius (E := E) Q = Real.sqrt (Module.finrank ℝ E) * (2 : ℝ) ^ Q.1 := rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem czRadius_pos [Nontrivial E] (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    0 < czRadius (E := E) Q :=
  mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ)))) (zpow_pos two_pos _)

theorem measurableSet_czSet (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    MeasurableSet (czSet (E := E) Q) :=
  (TauCeti.measurableSet_dyadicCube Q.1 Q.2).preimage czEquiv.continuous.measurable

theorem volume_czSet (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    volume (czSet (E := E) Q) = volume (TauCeti.dyadicCube Q.1 Q.2) :=
  measurePreserving_czEquiv.measure_preimage
    (TauCeti.measurableSet_dyadicCube Q.1 Q.2).nullMeasurableSet

omit [MeasurableSpace E] [BorelSpace E] in
theorem czSet_subset_closedBall (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    czSet (E := E) Q ⊆ closedBall (czCenter Q) (czRadius Q / 2) := fun w hw ↦ by
  rw [mem_closedBall, dist_eq_norm]
  have hmem : czEquiv w ∈ TauCeti.dyadicCube Q.1 Q.2 := hw
  rw [TauCeti.dyadicCube_eq_pi] at hmem
  have hcoord : ‖czEquiv w - (fun i ↦ ((Q.2 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ Q.1)‖ ≤
      (2 : ℝ) ^ Q.1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have hi := hmem i (mem_univ i)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hi.1, hi.2]
  have hsymm : w - czCenter Q =
      czEquiv.symm (czEquiv w - (fun i ↦ ((Q.2 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ Q.1)) := by
    simp [czCenter, map_sub]
  rw [hsymm]
  calc ‖czEquiv.symm (czEquiv w - (fun i ↦ ((Q.2 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ Q.1))‖
      ≤ Real.sqrt (Module.finrank ℝ E) *
          ‖czEquiv w - (fun i ↦ ((Q.2 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ Q.1)‖ :=
        norm_czEquiv_symm_le _
    _ ≤ Real.sqrt (Module.finrank ℝ E) * ((2 : ℝ) ^ Q.1 / 2) :=
        mul_le_mul_of_nonneg_left hcoord (Real.sqrt_nonneg _)
    _ = czRadius Q / 2 := by simp [czRadius, mul_div_assoc]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Good part of the `E`-valued Calderón–Zygmund decomposition of `f` at height `α`. -/
noncomputable def czGood (f : E → ℂ) (α : ℝ≥0∞) (x : E) : ℂ :=
  TauCeti.calderonZygmundGood (fun u ↦ f (czEquiv.symm u)) α (czEquiv x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.czGood`. -/
theorem czGood_def (f : E → ℂ) (α : ℝ≥0∞) (x : E) :
    czGood f α x = TauCeti.calderonZygmundGood (fun u ↦ f (czEquiv.symm u)) α (czEquiv x) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Mean-zero bad piece of `f` supported on `czSet Q`. -/
noncomputable def czBadPiece (f : E → ℂ)
    (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) (x : E) : ℂ :=
  TauCeti.calderonZygmundBad (fun u ↦ f (czEquiv.symm u)) Q (czEquiv x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.czBadPiece`. -/
theorem czBadPiece_def (f : E → ℂ) (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) (x : E) :
    czBadPiece f Q x =
      TauCeti.calderonZygmundBad (fun u ↦ f (czEquiv.symm u)) Q (czEquiv x) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =]
theorem czBadPiece_zero (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) (x : E) :
    czBadPiece (0 : E → ℂ) Q x = 0 := by
  rw [czBadPiece_def]
  by_cases hx : czEquiv x ∈ TauCeti.dyadicCube Q.1 Q.2
  · simp [TauCeti.calderonZygmundBad_of_mem hx]
  · exact TauCeti.calderonZygmundBad_of_notMem hx

omit [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =]
theorem czGood_zero (α : ℝ≥0∞) (x : E) : czGood (0 : E → ℂ) α x = 0 := by
  have h := TauCeti.calderonZygmundGood_add_tsum_calderonZygmundBad
    (fun _ : Fin (Module.finrank ℝ E) → ℝ ↦ (0 : ℂ)) α (czEquiv x)
  have htsum : (∑' q : TauCeti.calderonZygmundCubes
      (fun _ : Fin (Module.finrank ℝ E) → ℝ ↦ ‖(0 : ℂ)‖ₑ) α,
      TauCeti.calderonZygmundBad (fun _ : Fin (Module.finrank ℝ E) → ℝ ↦ (0 : ℂ)) q.val
        (czEquiv x)) = 0 :=
    (tsum_congr fun q ↦ czBadPiece_zero (Subtype.val q) x).trans tsum_zero
  rw [htsum, add_zero] at h
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
/-- Total bad part `f - czGood f α` of the Calderón–Zygmund decomposition at height `α`. -/
noncomputable def czBad (f : E → ℂ) (α : ℝ≥0∞) (x : E) : ℂ :=
  f x - czGood f α x

omit [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `MeasureTheory.czBad`. -/
theorem czBad_def (f : E → ℂ) (α : ℝ≥0∞) (x : E) :
    czBad f α x = f x - czGood f α x := rfl

omit [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =]
theorem czBad_zero (α : ℝ≥0∞) (x : E) : czBad (0 : E → ℂ) α x = 0 := by
  simp [czBad]

omit [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =]
theorem czGood_add_czBad (f : E → ℂ) (α : ℝ≥0∞) (x : E) :
    czGood f α x + czBad f α x = f x :=
  add_sub_cancel _ _

omit [MeasurableSpace E] [BorelSpace E] in
theorem czBad_eq_tsum (f : E → ℂ) (α : ℝ≥0∞) (x : E) :
    czBad f α x = ∑' Q : czCubes f α, czBadPiece f Q.1 x := by
  have h := TauCeti.calderonZygmundGood_add_tsum_calderonZygmundBad
    (fun u ↦ f (czEquiv.symm u)) α (czEquiv x)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  simp only [czBad, czGood, czBadPiece, czCubes]
  rw [← h, add_sub_cancel_left]

omit [MeasurableSpace E] [BorelSpace E] in
theorem subsingleton_support_czBadPiece (f : E → ℂ) (α : ℝ≥0∞) (x : E) :
    (Function.support fun Q : czCubes f α ↦ czBadPiece f Q.1 x).Subsingleton :=
  TauCeti.subsingleton_support_calderonZygmundBad _ α (czEquiv x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem czBadPiece_of_notMem (f : E → ℂ)
    (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) {x : E} (hx : x ∉ czSet Q) :
    czBadPiece f Q x = 0 :=
  TauCeti.calderonZygmundBad_of_notMem hx

omit [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_czBadPiece_subset (f : E → ℂ)
    (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    tsupport (czBadPiece f Q) ⊆ closedBall (czCenter Q) (czRadius Q / 2) :=
  closure_minimal (fun _ hx ↦ czSet_subset_closedBall Q
    (by_contra fun hnot ↦ hx (czBadPiece_of_notMem f Q hnot))) isClosed_closedBall

theorem integral_czBadPiece (f : E → ℂ) (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    ∫ x, czBadPiece f Q x ∂volume = 0 := by
  have h := (measurePreserving_czEquiv (E := E)).integral_comp
    czEquiv.toHomeomorph.measurableEmbedding
    (TauCeti.calderonZygmundBad (fun u ↦ f (czEquiv.symm u)) Q)
  simpa [czBadPiece] using h.trans (TauCeti.integral_calderonZygmundBad _ Q)

theorem lintegral_enorm_czBadPiece_le (f : E → ℂ) {α : ℝ≥0∞}
    {Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)} (hQ : Q ∈ czCubes f α) :
    ∫⁻ x, ‖czBadPiece f Q x‖ₑ ∂volume ≤
      2 ^ (Module.finrank ℝ E + 1) * α * volume (czSet (E := E) Q) := by
  have hmp : ∫⁻ x, ‖czBadPiece f Q x‖ₑ ∂volume =
      ∫⁻ u, ‖TauCeti.calderonZygmundBad (fun v ↦ f (czEquiv.symm v)) Q u‖ₑ ∂volume :=
    (measurePreserving_czEquiv (E := E)).lintegral_comp_emb
      czEquiv.toHomeomorph.measurableEmbedding
      (fun u ↦ ‖TauCeti.calderonZygmundBad (fun v ↦ f (czEquiv.symm v)) Q u‖ₑ)
  rw [hmp, volume_czSet]
  have havg := TauCeti.setLAverage_le_of_mem_calderonZygmundCubes hQ
  rw [Fintype.card_fin] at havg
  calc ∫⁻ u, ‖TauCeti.calderonZygmundBad (fun v ↦ f (czEquiv.symm v)) Q u‖ₑ ∂volume
      ≤ 2 * ∫⁻ u in TauCeti.dyadicCube Q.1 Q.2, ‖f (czEquiv.symm u)‖ₑ ∂volume :=
        TauCeti.lintegral_enorm_calderonZygmundBad_le _ Q
    _ = 2 * (volume (TauCeti.dyadicCube Q.1 Q.2) *
          ⨍⁻ u in TauCeti.dyadicCube Q.1 Q.2, ‖f (czEquiv.symm u)‖ₑ ∂volume) := by
        rw [measure_mul_setLAverage _ (TauCeti.volume_dyadicCube_ne_top Q.1 Q.2)]
    _ ≤ 2 * (volume (TauCeti.dyadicCube Q.1 Q.2) * (2 ^ Module.finrank ℝ E * α)) := by gcongr
    _ = 2 ^ (Module.finrank ℝ E + 1) * α * volume (TauCeti.dyadicCube Q.1 Q.2) := by
        rw [pow_succ']; ring

theorem tsum_volume_czSet_le (f : E → ℂ) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ∞) :
    ∑' Q : czCubes f α, volume (czSet (E := E) Q.1) ≤ (∫⁻ x, ‖f x‖ₑ ∂volume) / α := by
  have hdisj : (czCubes f α).PairwiseDisjoint (fun Q ↦ TauCeti.dyadicCube Q.1 Q.2) :=
    TauCeti.pairwiseDisjoint_calderonZygmundCubes
  simp_rw [volume_czSet]
  rw [← measure_biUnion (to_countable _) hdisj fun Q _ ↦ TauCeti.measurableSet_dyadicCube Q.1 Q.2]
  refine ENNReal.le_div_iff_mul_le (.inl hα0) (.inl hαtop) |>.mpr ?_
  rw [mul_comm]
  calc α * volume (⋃ Q ∈ czCubes f α, TauCeti.dyadicCube Q.1 Q.2)
      ≤ ∫⁻ u in ⋃ Q ∈ czCubes f α, TauCeti.dyadicCube Q.1 Q.2,
          ‖f (czEquiv.symm u)‖ₑ ∂volume := TauCeti.mul_volume_biUnion_calderonZygmundCubes_le
    _ ≤ ∫⁻ u, ‖f (czEquiv.symm u)‖ₑ ∂volume := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ‖f x‖ₑ ∂volume :=
        (measurePreserving_czEquiv_symm (E := E)).lintegral_comp_emb
          czEquiv.symm.toHomeomorph.measurableEmbedding (fun x ↦ ‖f x‖ₑ)

theorem volume_biUnion_dilated_czBall_le [Nontrivial E] (f : E → ℂ) {α : ℝ≥0∞}
    (hα0 : α ≠ 0) (hαtop : α ≠ ∞) :
    volume (⋃ Q ∈ czCubes f α, ball (czCenter Q) (2 * czRadius Q)) ≤
      (volume : Measure E) (ball 0 1) *
        ENNReal.ofReal ((2 * Real.sqrt (Module.finrank ℝ E)) ^ Module.finrank ℝ E) *
        ((∫⁻ x, ‖f x‖ₑ ∂volume) / α) := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos (R := ℝ)
  calc volume (⋃ Q ∈ czCubes f α, ball (czCenter Q) (2 * czRadius Q))
      ≤ ∑' Q : czCubes f α, volume (ball (czCenter Q.1) (2 * czRadius Q.1)) :=
        measure_biUnion_le volume (to_countable (czCubes f α)) _
    _ = ∑' Q : czCubes f α,
          ((volume : Measure E) (ball 0 1) *
            ENNReal.ofReal ((2 * Real.sqrt n) ^ n)) * volume (czSet (E := E) Q.1) := by
        refine tsum_congr fun Q ↦ ?_
        have hr : 0 < 2 * czRadius (E := E) Q.1 := mul_pos two_pos (czRadius_pos Q.1)
        rw [Measure.addHaar_ball_of_pos (volume : Measure E) (czCenter Q.1) hr, volume_czSet,
          TauCeti.volume_dyadicCube, Fintype.card_fin]
        simp only [czRadius]
        rw [show 2 * (Real.sqrt n * (2 : ℝ) ^ Q.1.1) = (2 * Real.sqrt n) * (2 : ℝ) ^ Q.1.1 by ring,
          mul_pow, ENNReal.ofReal_mul (by positivity)]
        change ENNReal.ofReal ((2 * Real.sqrt n) ^ n) * ENNReal.ofReal (((2 : ℝ) ^ Q.1.1) ^ n) *
          (volume : Measure E) (ball 0 1) =
          (volume : Measure E) (ball 0 1) * ENNReal.ofReal ((2 * Real.sqrt n) ^ n) *
            ENNReal.ofReal (((2 : ℝ) ^ Q.1.1) ^ n)
        ring
    _ = ((volume : Measure E) (ball 0 1) * ENNReal.ofReal ((2 * Real.sqrt n) ^ n)) *
          ∑' Q : czCubes f α, volume (czSet (E := E) Q.1) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (tsum_volume_czSet_le f hα0 hαtop) _

private lemma integrable_comp_czEquiv_symm {f : E → ℂ}
    (hf : f ∈ boundedCompactSupportSubmodule (volume : Measure E)) :
    Integrable (fun u ↦ f ((czEquiv (E := E)).symm u)) volume :=
  ((measurePreserving_czEquiv_symm (E := E)).integrable_comp_emb
    czEquiv.symm.toHomeomorph.measurableEmbedding).mpr
    ((memLp_one_iff_integrable).mp
      (memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E) hf one_ne_zero))

theorem ae_enorm_czGood_le [Nontrivial E] {f : E → ℂ}
    (hf : f ∈ boundedCompactSupportSubmodule (volume : Measure E)) {α : ℝ≥0∞} (hα0 : α ≠ 0) :
    ∀ᵐ x : E ∂volume, ‖czGood f α x‖ₑ ≤ 2 ^ Module.finrank ℝ E * α := by
  have : Nonempty (Fin (Module.finrank ℝ E)) :=
    Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := ℝ))
  have hae := TauCeti.ae_enorm_calderonZygmundGood_le (integrable_comp_czEquiv_symm hf) hα0
  rw [Fintype.card_fin] at hae
  exact (measurePreserving_czEquiv (E := E)).quasiMeasurePreserving.ae hae

theorem lintegral_enorm_czGood_le (f : E → ℂ) (α : ℝ≥0∞) :
    ∫⁻ x, ‖czGood f α x‖ₑ ∂volume ≤ ∫⁻ x, ‖f x‖ₑ ∂volume := by
  have h1 : ∫⁻ x, ‖czGood f α x‖ₑ ∂volume =
      ∫⁻ u, ‖TauCeti.calderonZygmundGood (fun v ↦ f (czEquiv.symm v)) α u‖ₑ ∂volume :=
    (measurePreserving_czEquiv (E := E)).lintegral_comp_emb
      czEquiv.toHomeomorph.measurableEmbedding
      (fun u ↦ ‖TauCeti.calderonZygmundGood (fun v ↦ f (czEquiv.symm v)) α u‖ₑ)
  have h2 : ∫⁻ u, ‖f (czEquiv.symm u)‖ₑ ∂volume = ∫⁻ x, ‖f x‖ₑ ∂volume :=
    (measurePreserving_czEquiv_symm (E := E)).lintegral_comp_emb
      czEquiv.symm.toHomeomorph.measurableEmbedding (fun x ↦ ‖f x‖ₑ)
  exact h1.le.trans ((TauCeti.lintegral_enorm_calderonZygmundGood_le _ α).trans h2.le)

theorem aestronglyMeasurable_czGood {f : E → ℂ}
    (hf : f ∈ boundedCompactSupportSubmodule (volume : Measure E)) (α : ℝ≥0∞) :
    AEStronglyMeasurable (czGood f α) volume :=
  (TauCeti.aestronglyMeasurable_calderonZygmundGood
    (integrable_comp_czEquiv_symm hf).aestronglyMeasurable α).comp_quasiMeasurePreserving
    (measurePreserving_czEquiv (E := E)).quasiMeasurePreserving

theorem eLpNorm_czGood_le [Nontrivial E] {f : E → ℂ}
    (hf : f ∈ boundedCompactSupportSubmodule (volume : Measure E)) {α : ℝ≥0∞} (hα0 : α ≠ 0)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (czGood f α) (ENNReal.ofReal p) volume ≤
      (2 ^ Module.finrank ℝ E * α) ^ (1 - p⁻¹) * (∫⁻ x, ‖f x‖ₑ ∂volume) ^ p⁻¹ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_pos.mpr hp_pos |>.ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas := aestronglyMeasurable_czGood hf α
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, ENNReal.toReal_ofReal hp_pos.le,
    one_div]
  have hp1_nonneg : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  calc (∫⁻ x, ‖czGood f α x‖ₑ ^ p ∂volume) ^ p⁻¹
      ≤ (∫⁻ x, (2 ^ Module.finrank ℝ E * α) ^ (p - 1) * ‖czGood f α x‖ₑ ∂volume) ^ p⁻¹ := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (inv_nonneg.mpr hp_pos.le)
        filter_upwards [ae_enorm_czGood_le hf hα0] with x hx
        calc ‖czGood f α x‖ₑ ^ p
            = ‖czGood f α x‖ₑ ^ (p - 1) * ‖czGood f α x‖ₑ ^ (1 : ℝ) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ hp1_nonneg zero_le_one, sub_add_cancel]
          _ ≤ (2 ^ Module.finrank ℝ E * α) ^ (p - 1) * ‖czGood f α x‖ₑ := by
              rw [ENNReal.rpow_one]
              exact mul_le_mul_left (ENNReal.rpow_le_rpow hx hp1_nonneg) _
    _ = ((2 ^ Module.finrank ℝ E * α) ^ (p - 1) * ∫⁻ x, ‖czGood f α x‖ₑ ∂volume) ^ p⁻¹ := by
        rw [lintegral_const_mul'' _ hmeas.eNorm]
    _ ≤ ((2 ^ Module.finrank ℝ E * α) ^ (p - 1) * ∫⁻ x, ‖f x‖ₑ ∂volume) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow (mul_le_mul_right (lintegral_enorm_czGood_le f α) _)
          (inv_nonneg.mpr hp_pos.le)
    _ = (2 ^ Module.finrank ℝ E * α) ^ (1 - p⁻¹) * (∫⁻ x, ‖f x‖ₑ ∂volume) ^ p⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le),
          ← ENNReal.rpow_mul, show (p - 1) * p⁻¹ = 1 - p⁻¹ by
            rw [sub_mul, mul_inv_cancel₀ hp_pos.ne', one_mul]]

theorem czBadPiece_mem_bcs {f : E → ℂ}
    (hf : f ∈ boundedCompactSupportSubmodule (volume : Measure E))
    (Q : ℤ × (Fin (Module.finrank ℝ E) → ℤ)) :
    czBadPiece f Q ∈ boundedCompactSupportSubmodule (volume : Measure E) := by
  obtain ⟨hfm, _, Cf, hCf⟩ := (mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp hf
  set a : ℂ := ⨍ y in TauCeti.dyadicCube Q.1 Q.2, f (czEquiv.symm y) ∂volume
  have heq : czBadPiece f Q = (czSet Q).indicator (fun x ↦ f x - a) := by
    ext x
    by_cases hx : x ∈ czSet Q
    · have hxq : czEquiv x ∈ TauCeti.dyadicCube Q.1 Q.2 := hx
      simp [czBadPiece, indicator_of_mem hx, TauCeti.calderonZygmundBad_of_mem hxq, a]
    · simp [czBadPiece, indicator_of_notMem hx, TauCeti.calderonZygmundBad_of_notMem hx]
  rw [heq]
  refine (mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mpr
    ⟨((hfm.sub aestronglyMeasurable_const).indicator (measurableSet_czSet Q)),
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (czCenter Q) (czRadius Q / 2))
      fun x hx ↦ czSet_subset_closedBall Q (mem_of_indicator_ne_zero hx),
    max Cf 0 + ‖a‖, fun x ↦ ?_⟩
  by_cases hx : x ∈ czSet Q
  · rw [indicator_of_mem hx]
    exact (norm_sub_le _ _).trans (add_le_add ((hCf x).trans (le_max_left _ _)) le_rfl)
  · rw [indicator_of_notMem hx, norm_zero]; positivity

theorem czGood_mem_bcs [Nontrivial E] {f : E → ℂ}
    (hf : f ∈ boundedCompactSupportSubmodule (volume : Measure E)) {α : ℝ≥0∞}
    (hα0 : α ≠ 0) (hαtop : α ≠ ∞) :
    czGood f α ∈ boundedCompactSupportSubmodule (volume : Measure E) := by
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos (R := ℝ)
  obtain ⟨_, hfc, Cf, hCf⟩ := (mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp hf
  obtain ⟨R_f, hRf⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)) |>.mp
    hfc.isCompact.isBounded
  set I_f : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ∂volume
  have hIf_top : I_f ≠ ∞ :=
    (hasFiniteIntegral_iff_eNorm.mp
      ((memLp_one_iff_integrable.mp
        (memLp_of_mem_boundedCompactSupportSubmodule (volume : Measure E) hf one_ne_zero)).2)).ne
  set Vmax : ℝ := max (I_f / α).toReal 1
  have hVmax_pos : 0 < Vmax := lt_of_lt_of_le one_pos (le_max_right _ _)
  set S_rad : ℝ := Real.sqrt n * Vmax ^ (1 / (n : ℝ))
  have hsupp : Function.support (czGood f α) ⊆ closedBall (0 : E) (max R_f 0 + S_rad) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hmem : ∃ Q ∈ czCubes f α, czEquiv x ∈ TauCeti.dyadicCube Q.1 Q.2
    · obtain ⟨Q, hQ, hxQ⟩ := hmem
      have hcz : czGood f α x = ⨍ y in TauCeti.dyadicCube Q.1 Q.2, f (czEquiv.symm y) ∂volume :=
        TauCeti.calderonZygmundGood_of_mem hQ hxQ
      have hmeet : ∃ u ∈ TauCeti.dyadicCube Q.1 Q.2, f (czEquiv.symm u) ≠ 0 := by
        by_contra hzero
        push Not at hzero
        apply hx
        rw [hcz, setAverage_eq, smul_eq_zero]
        right
        exact setIntegral_eq_zero_of_forall_eq_zero hzero
      obtain ⟨u₀, hu₀Q, hfu₀⟩ := hmeet
      have hy₀_ball : czEquiv.symm u₀ ∈ closedBall (0 : E) R_f :=
        hRf (subset_tsupport f (Function.mem_support.mpr hfu₀))
      have hvol_le : volume (czSet (E := E) Q) ≤ I_f / α :=
        (le_tsum (f := fun P : czCubes f α ↦ volume (czSet (E := E) P.1)) ⟨Q, hQ⟩).trans
          (tsum_volume_czSet_le f hα0 hαtop)
      have hside_pow : ((2 : ℝ) ^ Q.1) ^ n ≤ Vmax := by
        have hv : ENNReal.ofReal (((2 : ℝ) ^ Q.1) ^ n) ≤ I_f / α := by
          simpa [volume_czSet, TauCeti.volume_dyadicCube, Fintype.card_fin] using hvol_le
        have htop : I_f / α ≠ ∞ := ENNReal.div_ne_top hIf_top hα0
        exact ((ENNReal.ofReal_le_iff_le_toReal htop).mp hv).trans (le_max_left _ _)
      have hside : (2 : ℝ) ^ Q.1 ≤ Vmax ^ (1 / (n : ℝ)) := by
        calc (2 : ℝ) ^ Q.1
            = (((2 : ℝ) ^ Q.1) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity),
                Real.rpow_one]
          _ ≤ Vmax ^ (1 / (n : ℝ)) := by
              rw [Real.rpow_natCast]
              exact Real.rpow_le_rpow (by positivity) hside_pow (by positivity)
      have hdist_xu : ‖x - czEquiv.symm u₀‖ ≤ S_rad := by
        have hx_sub : czEquiv x ∈ TauCeti.dyadicCube Q.1 Q.2 := hxQ
        rw [TauCeti.dyadicCube_eq_pi] at hx_sub hu₀Q
        have hcoord : ‖czEquiv x - u₀‖ ≤ (2 : ℝ) ^ Q.1 := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
          have h1 := hx_sub i (mem_univ i)
          have h2 := hu₀Q i (mem_univ i)
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have hsymm : x - czEquiv.symm u₀ = czEquiv.symm (czEquiv x - u₀) := by simp [map_sub]
        rw [hsymm]
        exact (norm_czEquiv_symm_le _).trans
          ((mul_le_mul_of_nonneg_left hcoord (Real.sqrt_nonneg n)).trans
            (mul_le_mul_of_nonneg_left hside (Real.sqrt_nonneg n)))
      rw [mem_closedBall_zero_iff] at hy₀_ball ⊢
      have htri : ‖x‖ ≤ ‖czEquiv.symm u₀‖ + ‖x - czEquiv.symm u₀‖ := by
        simpa [add_comm] using norm_le_insert' x (czEquiv.symm u₀)
      linarith [le_max_left R_f 0]
    · push Not at hmem
      have hcz : czGood f α x = f x := by
        simpa [czGood] using TauCeti.calderonZygmundGood_of_forall_notMem hmem
      rw [hcz] at hx
      have hx_rf : x ∈ closedBall (0 : E) R_f := hRf (subset_tsupport f hx)
      rw [mem_closedBall_zero_iff] at hx_rf ⊢
      have hS_nn : 0 ≤ S_rad := by positivity
      linarith [le_max_left R_f 0]
  refine (mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mpr
    ⟨aestronglyMeasurable_czGood hf α,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _) hsupp,
    max (max Cf 0) ((2 : ℝ) ^ n * α.toReal), fun x ↦ ?_⟩
  by_cases hmem : ∃ Q ∈ czCubes f α, czEquiv x ∈ TauCeti.dyadicCube Q.1 Q.2
  · obtain ⟨Q, hQ, hxQ⟩ := hmem
    have hcz : czGood f α x = ⨍ y in TauCeti.dyadicCube Q.1 Q.2, f (czEquiv.symm y) ∂volume :=
      TauCeti.calderonZygmundGood_of_mem hQ hxQ
    have henorm : ‖czGood f α x‖ₑ ≤ 2 ^ n * α := by
      rw [hcz]
      exact (TauCeti.enorm_setAverage_le_setLAverage _ _ _).trans
        (by simpa [Fintype.card_fin] using TauCeti.setLAverage_le_of_mem_calderonZygmundCubes hQ)
    have hfin : (2 : ℝ≥0∞) ^ n * α ≠ ∞ := ENNReal.mul_ne_top (by simp) hαtop
    have hreal : ‖czGood f α x‖ ≤ (2 : ℝ) ^ n * α.toReal := by
      have h := ENNReal.toReal_mono hfin henorm
      simpa [ENNReal.toReal_mul] using h
    exact hreal.trans (le_max_right _ _)
  · push Not at hmem
    have hcz : czGood f α x = f x := by
      simpa [czGood] using TauCeti.calderonZygmundGood_of_forall_notMem hmem
    rw [hcz]
    exact ((hCf x).trans (le_max_left Cf 0)).trans (le_max_left _ _)

theorem czBad_mem_bcs [Nontrivial E] {f : E → ℂ}
    (hf : f ∈ boundedCompactSupportSubmodule (volume : Measure E)) {α : ℝ≥0∞}
    (hα0 : α ≠ 0) (hαtop : α ≠ ∞) :
    czBad f α ∈ boundedCompactSupportSubmodule (volume : Measure E) :=
  Submodule.sub_mem _ hf (czGood_mem_bcs hf hα0 hαtop)

private lemma lintegral_czGood_or_czBad_mul_rpow_le [Nontrivial E] {g : E → ℂ}
    (hg : g ∈ boundedCompactSupportSubmodule (volume : Measure E)) {α : ℝ≥0∞} (hα0 : α ≠ 0)
    (b : Bool) {x : E} (hx : x ∉ ⋃ Q ∈ czCubes g α, ball (czCenter Q) (2 * czRadius Q))
    {p R : ℝ} (hp : 0 ≤ p) (hR : 0 < R) :
    ∫⁻ w : E, ‖(if b then czGood g α else czBad g α) w‖ₑ *
        ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume ≤
      (2 ^ (Module.finrank ℝ E + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α) *
        ∫⁻ w : E, ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume := by
  set n := Module.finrank ℝ E
  have hmeas_rpow : Measurable (fun w : E ↦ ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p))) :=
    ENNReal.measurable_ofReal.comp (((continuous_const.add
      (((continuous_const.sub continuous_id).norm).div_const 2)).measurable).pow_const (-p))
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpw : ∀ w : E, ‖czBad g α w‖ₑ ≤ ∑' Q : czCubes g α, ‖czBadPiece g Q.1 w‖ₑ := fun w ↦ by
      rw [czBad_eq_tsum]
      have hsub := subsingleton_support_czBadPiece g α w
      rcases hsub.eq_empty_or_singleton with hemp | ⟨Q₀, hQ₀⟩
      · have h0 : ∀ Q : czCubes g α, czBadPiece g Q.1 w = 0 := fun Q ↦ by
          by_contra hne
          have hmem : Q ∈ Function.support (fun P : czCubes g α ↦ czBadPiece g P.1 w) := hne
          rw [hemp] at hmem; exact hmem
        simp [h0]
      · have h0 : ∀ Q : czCubes g α, Q ≠ Q₀ → czBadPiece g Q.1 w = 0 := fun Q hne ↦ by
          by_contra hnz
          have hmem : Q ∈ Function.support (fun P : czCubes g α ↦ czBadPiece g P.1 w) := hnz
          rw [hQ₀, Set.mem_singleton_iff] at hmem; exact hne hmem
        rw [tsum_eq_single Q₀ h0,
          tsum_eq_single Q₀ fun Q hne ↦ by rw [h0 Q hne, eNorm_zero]]
    have : Countable (czCubes g α) := to_countable _
    have hpiece : ∀ Q : czCubes g α,
        ∫⁻ w : E, ‖czBadPiece g Q.1 w‖ₑ * ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume ≤
          (2 ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α) *
            ∫⁻ w in czSet Q.1, ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume := fun Q ↦ by
      have hxQ : 2 * czRadius (E := E) Q.1 ≤ ‖x - czCenter Q.1‖ := by
        have hnot : x ∉ ball (czCenter Q.1) (2 * czRadius Q.1) := fun hm ↦
          hx (mem_biUnion Q.2 hm)
        simpa [mem_ball, dist_eq_norm] using hnot
      set r_Q := czRadius (E := E) Q.1
      have hrQ_pos : 0 < r_Q := czRadius_pos Q.1
      set A_Q : ℝ := R + (3 / 8 : ℝ) * ‖x - czCenter Q.1‖
      have hAQ_pos : 0 < A_Q := by positivity
      have hw_lo : ∀ w ∈ czSet Q.1, A_Q ≤ R + ‖x - w‖ / 2 := fun w hw ↦ by
        have hwc : ‖w - czCenter Q.1‖ ≤ r_Q / 2 := by
          simpa [mem_closedBall, dist_eq_norm] using czSet_subset_closedBall Q.1 hw
        have htri : ‖x - czCenter Q.1‖ ≤ ‖x - w‖ + ‖w - czCenter Q.1‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - w) (w - czCenter Q.1)
        dsimp [A_Q]; linarith
      have hw_hi : ∀ w ∈ czSet Q.1, R + ‖x - w‖ / 2 ≤ 2 * A_Q := fun w hw ↦ by
        have hwc : ‖w - czCenter Q.1‖ ≤ r_Q / 2 := by
          simpa [mem_closedBall, dist_eq_norm] using czSet_subset_closedBall Q.1 hw
        have htri : ‖x - w‖ ≤ ‖x - czCenter Q.1‖ + ‖czCenter Q.1 - w‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - czCenter Q.1) (czCenter Q.1 - w)
        rw [norm_sub_rev (czCenter Q.1) w] at htri
        dsimp [A_Q]; linarith
      have hmeas_bad : AEStronglyMeasurable (czBadPiece g Q.1) volume :=
        ((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp
          (czBadPiece_mem_bcs hg Q.1)).1
      have hind : ∫⁻ w : E, ‖czBadPiece g Q.1 w‖ₑ *
            ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume =
          ∫⁻ w in czSet Q.1, ‖czBadPiece g Q.1 w‖ₑ *
            ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume := by
        rw [← lintegral_indicator (measurableSet_czSet Q.1)]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : w ∈ czSet Q.1
        · simp [indicator_of_mem hw]
        · simp [indicator_of_notMem hw, czBadPiece_of_notMem g Q.1 hw]
      rw [hind]
      calc ∫⁻ w in czSet Q.1, ‖czBadPiece g Q.1 w‖ₑ *
              ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume
          ≤ ∫⁻ w in czSet Q.1, ‖czBadPiece g Q.1 w‖ₑ *
              ENNReal.ofReal (A_Q ^ (-p)) ∂volume :=
            setLIntegral_mono' (measurableSet_czSet Q.1) fun w hw ↦
              mul_le_mul_right (ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos hAQ_pos (hw_lo w hw) (by linarith))) _
        _ ≤ (∫⁻ w : E, ‖czBadPiece g Q.1 w‖ₑ ∂volume) * ENNReal.ofReal (A_Q ^ (-p)) := by
            rw [lintegral_mul_const'' _ hmeas_bad.restrict.eNorm]
            exact mul_le_mul_left (setLIntegral_le_lintegral _ _) _
        _ ≤ (2 ^ (n + 1) * α * volume (czSet (E := E) Q.1)) *
              (ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal ((2 * A_Q) ^ (-p))) := by
            gcongr
            · exact lintegral_enorm_czBadPiece_le g Q.2
            · rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
              rw [Real.mul_rpow zero_le_two hAQ_pos.le, ← mul_assoc,
                ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
        _ = (2 ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α) *
              ∫⁻ _ in czSet Q.1, ENNReal.ofReal ((2 * A_Q) ^ (-p)) ∂volume := by
            rw [setLIntegral_const]; ring
        _ ≤ (2 ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α) *
              ∫⁻ w in czSet Q.1, ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume := by
            refine mul_le_mul_right (setLIntegral_mono' (measurableSet_czSet Q.1) fun w hw ↦ ?_) _
            have hrw_pos : 0 < R + ‖x - w‖ / 2 :=
              add_pos_of_pos_of_nonneg hR (div_nonneg (norm_nonneg _) zero_le_two)
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos hrw_pos (hw_hi w hw) (neg_nonpos.mpr hp))
    have hdisj_cz : (czCubes g α).PairwiseDisjoint (czSet (E := E)) := fun Q hQ Q' hQ' hne ↦
      (TauCeti.pairwiseDisjoint_calderonZygmundCubes hQ hQ' hne).preimage czEquiv
    calc ∫⁻ w : E, ‖czBad g α w‖ₑ * ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume
        ≤ ∫⁻ w : E, (∑' Q : czCubes g α, ‖czBadPiece g Q.1 w‖ₑ *
            ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p))) ∂volume :=
          lintegral_mono fun w ↦ by rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left (hpw w) _
      _ = ∑' Q : czCubes g α,
            ∫⁻ w : E, ‖czBadPiece g Q.1 w‖ₑ *
              ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume :=
          lintegral_tsum fun Q ↦
            (((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp
              (czBadPiece_mem_bcs hg Q.1)).1).eNorm.mul hmeas_rpow.aemeasurable
      _ ≤ ∑' Q : czCubes g α, (2 ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α) *
            ∫⁻ w in czSet Q.1, ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume :=
          tsum_le_tsum hpiece
      _ = (2 ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α) *
            ∫⁻ w in ⋃ Q ∈ czCubes g α, czSet Q,
              ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume := by
          rw [ENNReal.tsum_mul_left,
            lintegral_biUnion (to_countable _) (fun Q _ ↦ measurableSet_czSet Q) hdisj_cz]
      _ ≤ (2 ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α) *
            ∫⁻ w : E, ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  · simp only [↓reduceIte]
    have h1 : (2 : ℝ≥0∞) ^ n * α ≤ 2 ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α := by
      have h2p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) :=
        ENNReal.one_le_ofReal.mpr (Real.one_le_rpow one_le_two hp)
      have h2n : (2 : ℝ≥0∞) ^ n ≤ 2 ^ (n + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right' one_le_two
      calc (2 : ℝ≥0∞) ^ n * α ≤ 2 ^ (n + 1) * 1 * α := by rw [mul_one]; gcongr
        _ ≤ 2 ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α := by gcongr
    calc ∫⁻ w : E, ‖czGood g α w‖ₑ * ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume
        ≤ ∫⁻ w : E, (2 ^ n * α) * ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_enorm_czGood_le hg hα0] with w hw
          exact mul_le_mul_left hw _
      _ = (2 ^ n * α) * ∫⁻ w : E, ENNReal.ofReal ((R + ‖x - w‖ / 2) ^ (-p)) ∂volume :=
          lintegral_const_mul _ hmeas_rpow
      _ ≤ _ := mul_le_mul_left h1 _

/-- Iterated `d`-coordinate integral bound for products of `czGood` and `czBad` against
`(R + ∑ k, ‖x - w k‖ / 2) ^ (-p)` outside the `2`-dilated Calderón–Zygmund balls. -/
theorem lintegral_prod_czGood_or_czBad_mul_rpow_le [Nontrivial E] :
    ∀ (d : ℕ) {g : Fin d → E → ℂ}
      (_ : ∀ k, g k ∈ boundedCompactSupportSubmodule (volume : Measure E))
      {α : ℝ≥0∞} (_ : α ≠ 0) (_ : α ≠ ∞) (σ : Fin d → Bool) {x : E}
      (_ : ∀ k, x ∉ ⋃ Q ∈ czCubes (g k) α, ball (czCenter Q) (2 * czRadius Q))
      {p R : ℝ} (_ : 0 ≤ p) (_ : 0 < R),
      ∫⁻ w : Fin d → E, (∏ k : Fin d, ‖(if σ k then czGood (g k) α else czBad (g k) α) (w k)‖ₑ) *
          ENNReal.ofReal ((R + ∑ k : Fin d, ‖x - w k‖ / 2) ^ (-p)) ∂volume ≤
        (2 ^ (Module.finrank ℝ E + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α) ^ d *
          ∫⁻ w : Fin d → E,
            ENNReal.ofReal ((R + ∑ k : Fin d, ‖x - w k‖ / 2) ^ (-p)) ∂volume
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero]
      exact le_rfl
  | d + 1, g, hg, α, hα0, hαtop, σ, x, hx, p, R, hp, hR => by
      set C_step : ℝ≥0∞ := 2 ^ (Module.finrank ℝ E + 1) * ENNReal.ofReal ((2 : ℝ) ^ p) * α
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ E) 0
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ (volume : Measure E)) 0
      have hu_meas : ∀ k : Fin (d + 1),
          AEMeasurable (fun y : E ↦ ‖(if σ k then czGood (g k) α else czBad (g k) α) y‖ₑ) volume :=
        fun k ↦ by
          by_cases hk : σ k = true
          · simp only [hk, ↓reduceIte]
            exact (((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp
              (czGood_mem_bcs (hg k) hα0 hαtop)).1).eNorm
          · simp only [Bool.not_eq_true] at hk; simp only [hk, Bool.false_eq_true, ↓reduceIte]
            exact (((mem_boundedCompactSupportSubmodule_iff (volume : Measure E)).mp
              (czBad_mem_bcs (hg k) hα0 hαtop)).1).eNorm
      have hqmp_eval : ∀ k : Fin d,
          QuasiMeasurePreserving (Function.eval k)
            (volume : Measure (Fin d → E)) (volume : Measure E) :=
        fun k ↦ Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure E)) k
      have hmeas_prod : AEMeasurable (fun q : E × (Fin d → E) ↦
          (‖(if σ 0 then czGood (g 0) α else czBad (g 0) α) q.1‖ₑ *
            ∏ k : Fin d, ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α)
              (q.2 k)‖ₑ) *
            ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - q.2 k‖ / 2) + ‖x - q.1‖ / 2) ^ (-p)))
          (volume.prod volume) := by
        refine ((hu_meas 0 |>.comp_fst).mul ?_).mul ?_
        · exact Finset.aemeasurable_fun_prod Finset.univ fun k _ ↦
            (hu_meas k.succ).comp_quasiMeasurePreserving
              ((hqmp_eval k).comp Measure.quasiMeasurePreserving_snd)
        · refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
          refine Measurable.pow_const ?_ (-p)
          refine (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)).add ?_
          · exact (((continuous_const.sub
              ((continuous_apply k).comp continuous_snd)).norm).div_const 2).measurable
          · exact (((continuous_const.sub continuous_fst).norm).div_const 2).measurable
      have hsplit : ∫⁻ w : Fin (d + 1) → E,
            (∏ k : Fin (d + 1), ‖(if σ k then czGood (g k) α else czBad (g k) α) (w k)‖ₑ) *
              ENNReal.ofReal ((R + ∑ k : Fin (d + 1), ‖x - w k‖ / 2) ^ (-p)) ∂volume =
          ∫⁻ w' : Fin d → E, (∏ k : Fin d,
              ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α) (w' k)‖ₑ) *
            ∫⁻ w₀ : E, ‖(if σ 0 then czGood (g 0) α else czBad (g 0) α) w₀‖ₑ *
              ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume
            ∂volume := by
        rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
        have hcongr : ∀ q : E × (Fin d → E),
            ((fun w : Fin (d + 1) → E ↦
              (∏ k : Fin (d + 1), ‖(if σ k then czGood (g k) α else czBad (g k) α) (w k)‖ₑ) *
                ENNReal.ofReal ((R + ∑ k : Fin (d + 1), ‖x - w k‖ / 2) ^ (-p))) (e.symm q)) =
              (‖(if σ 0 then czGood (g 0) α else czBad (g 0) α) q.1‖ₑ *
                ∏ k : Fin d, ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α)
                  (q.2 k)‖ₑ) *
                ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - q.2 k‖ / 2) + ‖x - q.1‖ / 2) ^ (-p)) :=
          fun q ↦ by
            simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
              Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
              Fin.cons_succ]
            congr 3; ring
        rw [lintegral_congr hcongr, lintegral_prod_symm _ hmeas_prod]
        refine lintegral_congr fun w' ↦ ?_
        have hmeas_w0 : AEMeasurable (fun w₀ : E ↦
            ‖(if σ 0 then czGood (g 0) α else czBad (g 0) α) w₀‖ₑ *
              ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p))) volume :=
          (hu_meas 0).mul (ENNReal.measurable_ofReal.comp
            (((continuous_const.add
              (((continuous_const.sub continuous_id).norm).div_const 2)).measurable).pow_const
              (-p))).aemeasurable
        rw [← lintegral_const_mul'' _ hmeas_w0]
        exact lintegral_congr fun w₀ ↦ by ring
      have hsplit_rhs : ∫⁻ w : Fin (d + 1) → E,
            ENNReal.ofReal ((R + ∑ k : Fin (d + 1), ‖x - w k‖ / 2) ^ (-p)) ∂volume =
          ∫⁻ w' : Fin d → E, ∫⁻ w₀ : E,
            ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume
            ∂volume := by
        rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
        have hcongr : ∀ q : E × (Fin d → E),
            ENNReal.ofReal ((R + ∑ k : Fin (d + 1), ‖x - (e.symm q) k‖ / 2) ^ (-p)) =
              ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - q.2 k‖ / 2) + ‖x - q.1‖ / 2) ^ (-p)) :=
          fun q ↦ by
            simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
              Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
            congr 2; ring
        rw [lintegral_congr hcongr]
        refine lintegral_prod_symm' _ ?_
        refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ (-p))
        refine (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)).add ?_
        · exact (((continuous_const.sub ((continuous_apply k).comp continuous_snd)).norm).div_const
            2).measurable
        · exact (((continuous_const.sub continuous_fst).norm).div_const 2).measurable
      rw [hsplit]
      have hinner : ∀ w' : Fin d → E,
          ∫⁻ w₀ : E, ‖(if σ 0 then czGood (g 0) α else czBad (g 0) α) w₀‖ₑ *
              ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume ≤
            C_step * ∫⁻ w₀ : E,
              ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume :=
        fun w' ↦ lintegral_czGood_or_czBad_mul_rpow_le (hg 0) hα0 (σ 0) (hx 0) hp
          (add_pos_of_pos_of_nonneg hR
            (Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) zero_le_two))
      have hmeas_rpow_prod : Measurable (Function.uncurry fun (w₀ : E) (w' : Fin d → E) ↦
          ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p))) := by
        refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ((measurable_const.add ?_).add
          (((continuous_const.sub continuous_fst).norm).div_const 2).measurable) (-p))
        exact Finset.measurable_sum Finset.univ fun k _ ↦
          (((continuous_const.sub ((continuous_apply k).comp continuous_snd)).norm).div_const
            2).measurable
      have hmeas_rpow_swap : Measurable (Function.uncurry fun (w' : Fin d → E) (w₀ : E) ↦
          ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p))) := by
        refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ((measurable_const.add ?_).add
          (((continuous_const.sub continuous_snd).norm).div_const 2).measurable) (-p))
        exact Finset.measurable_sum Finset.univ fun k _ ↦
          (((continuous_const.sub ((continuous_apply k).comp continuous_fst)).norm).div_const
            2).measurable
      have hmeas_prod2 : AEMeasurable (Function.uncurry fun (w' : Fin d → E) (w₀ : E) ↦
          (∏ k : Fin d, ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α)
            (w' k)‖ₑ) *
            ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)))
          (volume.prod volume) :=
        (Finset.aemeasurable_fun_prod Finset.univ fun k _ ↦
          (hu_meas k.succ).comp_quasiMeasurePreserving
            ((hqmp_eval k).comp Measure.quasiMeasurePreserving_fst)).mul
          hmeas_rpow_swap.aemeasurable
      have hmeas_int_w0 : Measurable (fun w' : Fin d → E ↦ ∫⁻ w₀ : E,
          ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume) :=
        hmeas_rpow_swap.lintegral_prod_right'
      have hmeas_int_wp : Measurable (fun w₀ : E ↦ ∫⁻ w' : Fin d → E,
          ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume) :=
        hmeas_rpow_prod.lintegral_prod_right'
      calc ∫⁻ w' : Fin d → E, (∏ k : Fin d,
              ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α) (w' k)‖ₑ) *
            ∫⁻ w₀ : E, ‖(if σ 0 then czGood (g 0) α else czBad (g 0) α) w₀‖ₑ *
              ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume
            ∂volume
          ≤ ∫⁻ w' : Fin d → E, (∏ k : Fin d,
              ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α) (w' k)‖ₑ) *
            (C_step * ∫⁻ w₀ : E,
              ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume)
            ∂volume := lintegral_mono fun w' ↦ mul_le_mul_right (hinner w') _
        _ = C_step * ∫⁻ w' : Fin d → E, (∏ k : Fin d,
              ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α) (w' k)‖ₑ) *
            ∫⁻ w₀ : E,
              ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume
            ∂volume := by
            simp_rw [mul_left_comm _ C_step]
            exact lintegral_const_mul'' C_step ((Finset.aemeasurable_fun_prod Finset.univ fun k _ ↦
              (hu_meas k.succ).comp_quasiMeasurePreserving
                (hqmp_eval k)).mul hmeas_int_w0.aemeasurable)
        _ = C_step * ∫⁻ w₀ : E, ∫⁻ w' : Fin d → E, (∏ k : Fin d,
              ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α) (w' k)‖ₑ) *
              ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p)) ∂volume
            ∂volume := by
            congr 1
            have hpush : ∀ w' : Fin d → E,
                (∏ k : Fin d,
                  ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α) (w' k)‖ₑ) *
                (∫⁻ w₀ : E,
                  ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p))
                  ∂volume) =
                ∫⁻ w₀ : E, (∏ k : Fin d,
                  ‖(if σ k.succ then czGood (g k.succ) α else czBad (g k.succ) α) (w' k)‖ₑ) *
                  ENNReal.ofReal (((R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2) ^ (-p))
                  ∂volume := fun w' ↦
              (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (((continuous_const.add
                  (((continuous_const.sub continuous_id).norm).div_const 2)).measurable).pow_const
                  (-p)))).symm
            simp_rw [hpush]
            exact lintegral_lintegral_swap hmeas_prod2
        _ ≤ C_step * ∫⁻ w₀ : E, C_step ^ d * ∫⁻ w' : Fin d → E,
              ENNReal.ofReal (((R + ‖x - w₀‖ / 2) + ∑ k : Fin d, ‖x - w' k‖ / 2) ^ (-p)) ∂volume
            ∂volume := by
            gcongr with w₀
            have hadd_eq : ∀ w' : Fin d → E,
                (R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2 =
                  (R + ‖x - w₀‖ / 2) + ∑ k : Fin d, ‖x - w' k‖ / 2 := fun _ ↦ by ring
            simp_rw [hadd_eq]
            exact lintegral_prod_czGood_or_czBad_mul_rpow_le d
              (fun k ↦ hg k.succ) hα0 hαtop (fun k ↦ σ k.succ) (fun k ↦ hx k.succ) hp
              (add_pos_of_pos_of_nonneg hR (div_nonneg (norm_nonneg _) zero_le_two))
        _ = C_step ^ (d + 1) * ∫⁻ w : Fin (d + 1) → E,
              ENNReal.ofReal ((R + ∑ k : Fin (d + 1), ‖x - w k‖ / 2) ^ (-p)) ∂volume := by
            have hadd_eq : ∀ w₀ (w' : Fin d → E),
                (R + ‖x - w₀‖ / 2) + ∑ k : Fin d, ‖x - w' k‖ / 2 =
                  (R + ∑ k : Fin d, ‖x - w' k‖ / 2) + ‖x - w₀‖ / 2 := fun _ _ ↦ by ring
            simp_rw [hadd_eq]
            rw [lintegral_const_mul _ hmeas_int_wp,
              lintegral_lintegral_swap hmeas_rpow_prod.aemeasurable, ← hsplit_rhs]
            dsimp only [C_step]
            rw [pow_succ']
            ring

end CZDecomp

end MeasureTheory
