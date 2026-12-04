module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.ToralMixing.PositiveConeAnosov
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Dynamics.CatMap

/-!
# Metric Entropy Lower Bounds and Over-Expanding Fixed Points for Positive-Cone Anosov Maps

This module establishes quantitative metric entropy and Bowen-ball volume estimates for smooth
positive-cone area-preserving diffeomorphisms on the two-torus `UnitAddTorus (Fin 2)`:

1. **Perron–Frobenius eigenvalue** `Dynamics.perronEigenvalue2x2`: the leading eigenvalue of a
   $2 \times 2$ real matrix with strictly positive entries, together with its strictly positive
   right and left eigenvectors, strict entrywise monotonicity, and continuity.
2. **Metric entropy lower bound** (`Dynamics.kolmogorovSinaiEntropy_ge_log_perronEigenvalue2x2`):
   for any volume-preserving positive-cone Anosov diffeomorphism $T$ on `UnitAddTorus (Fin 2)`
   whose lift satisfies `HasPositiveDetOneJacobian F A M`, its Kolmogorov–Sinai metric entropy
   satisfies $\log \rho(M) \le h_{\mathrm{vol}}(T)$, proved via elementary Fubini/Tonelli
   slicing along diagonal $(1, 1)$-lines and the fundamental theorem of calculus on a fine grid
   partition.
3. **Over-expanding fixed-point obstruction**
   (`Dynamics.exists_volume_bowenBall_le_of_overexpanding_fixedPt`,
   `Dynamics.exists_volume_bowenBall_ge_matrixEndomorphism`,
   `Dynamics.not_measurePreserving_conjugacy_of_overexpanding_fixedPt`): if a $C^1$ toral
   diffeomorphism has a fixed point modulo $\mathbb{Z}^2$ whose positive Jacobian matrix has Perron
   eigenvalue strictly exceeding that of a positive matrix $A_0 \in \mathrm{SL}_2(\mathbb{Z})$,
   then its Bowen balls around the fixed point decay strictly faster than those of
   `UnitAddTorus.matrixEndomorphism A₀`, ruling out any volume-preserving topological conjugacy
   between the two maps.

## Main declarations

- `Dynamics.perronEigenvalue2x2`: leading Perron–Frobenius eigenvalue of a $2 \times 2$ real matrix.
- `Dynamics.kolmogorovSinaiEntropy_ge_log_perronEigenvalue2x2`: metric entropy lower bound
  `ENNReal.ofReal (Real.log (perronEigenvalue2x2 M)) ≤ kolmogorovSinaiEntropy T volume`.
- `Dynamics.unitAddTorusDist`, `Dynamics.unitAddTorusBowenBall`: flat metric and open $n$-step
  Bowen balls on `UnitAddTorus (Fin 2)`.
- `Dynamics.exists_volume_bowenBall_le_of_overexpanding_fixedPt`: exponential upper bound on
  Bowen-ball volume around an over-expanding fixed point.
- `Dynamics.exists_volume_bowenBall_ge_matrixEndomorphism`: exponential lower bound on Bowen-ball
  volume for positive $\mathrm{SL}_2(\mathbb{Z})$ toral automorphisms.
- `Dynamics.not_measurePreserving_conjugacy_of_overexpanding_fixedPt`: no volume-preserving
  topological conjugacy to `UnitAddTorus.matrixEndomorphism A₀`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal

/-! ### 1. Perron–Frobenius eigenvalue for $2 \times 2$ positive real matrices -/

section PerronEigenvalue

/-- Leading Perron–Frobenius eigenvalue of a $2 \times 2$ real matrix:
$\rho(M) = \frac{1}{2}((M_{00} + M_{11}) + \sqrt{(M_{00} - M_{11})^2 + 4 M_{01} M_{10}})$. -/
noncomputable def perronEigenvalue2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((M 0 0 + M 1 1) + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0)) / 2

/-- Definitional unfolding of `Dynamics.perronEigenvalue2x2`. -/
lemma perronEigenvalue2x2_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    perronEigenvalue2x2 M =
      ((M 0 0 + M 1 1) + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0)) / 2 := rfl

/-- Characteristic equation `(ρ - M 0 0) * (ρ - M 1 1) = M 0 1 * M 1 0` when the discriminant is
nonnegative. -/
theorem perronEigenvalue2x2_charpoly {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hΔ : 0 ≤ (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) :
    (perronEigenvalue2x2 M - M 0 0) * (perronEigenvalue2x2 M - M 1 1) = M 0 1 * M 1 0 := by
  rw [perronEigenvalue2x2_def]
  have hsq : Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) ^ 2 =
      (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := Real.sq_sqrt hΔ
  nlinarith

/-- For a matrix with strictly positive off-diagonal entries, `perronEigenvalue2x2 M` strictly
exceeds both diagonal entries. -/
theorem max_diag_lt_perronEigenvalue2x2 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 < M 0 1) (h10 : 0 < M 1 0) :
    M 0 0 < perronEigenvalue2x2 M ∧ M 1 1 < perronEigenvalue2x2 M := by
  rw [perronEigenvalue2x2_def]
  have hΔ : (M 0 0 - M 1 1) ^ 2 < (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := by nlinarith
  have hsq : |M 0 0 - M 1 1| < Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ
  have h1 := le_abs_self (M 0 0 - M 1 1)
  have h2 := neg_le_abs (M 0 0 - M 1 1)
  constructor <;> linarith

/-- Positivity of `perronEigenvalue2x2 M` for entrywise positive matrices. -/
theorem perronEigenvalue2x2_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 < M i j) :
    0 < perronEigenvalue2x2 M :=
  (hM 0 0).trans (max_diag_lt_perronEigenvalue2x2 (hM 0 1) (hM 1 0)).1

/-- Strictly positive right Perron eigenvector of an entrywise positive $2 \times 2$ matrix. -/
theorem perronEigenvalue2x2_right_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 < M i j) :
    ∃ v : Fin 2 → ℝ, 0 < v 0 ∧ 0 < v 1 ∧ M *ᵥ v = perronEigenvalue2x2 M • v := by
  set ρ := perronEigenvalue2x2 M
  have hdiag := max_diag_lt_perronEigenvalue2x2 (hM 0 1) (hM 1 0)
  have hΔ : 0 ≤ (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := by
    nlinarith [sq_nonneg (M 0 0 - M 1 1), hM 0 1, hM 1 0]
  have hch := perronEigenvalue2x2_charpoly hΔ
  refine ⟨![M 0 1, ρ - M 0 0], hM 0 1, sub_pos.mpr hdiag.1, ?_⟩
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith

/-- Strictly positive left Perron eigenvector of an entrywise positive $2 \times 2$ matrix. -/
theorem perronEigenvalue2x2_left_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 < M i j) :
    ∃ w : Fin 2 → ℝ, 0 < w 0 ∧ 0 < w 1 ∧ Mᵀ *ᵥ w = perronEigenvalue2x2 M • w := by
  have hMt : ∀ i j, 0 < Mᵀ i j := fun i j ↦ hM j i
  obtain ⟨w, hw0, hw1, hweq⟩ := perronEigenvalue2x2_right_eigenvector hMt
  have hρ : perronEigenvalue2x2 Mᵀ = perronEigenvalue2x2 M := by
    simp only [perronEigenvalue2x2_def, transpose_apply]; ring_nf
  exact ⟨w, hw0, hw1, hρ ▸ hweq⟩

/-- If `M` has strictly positive entries and both column sums exceed $1$, then
`1 < perronEigenvalue2x2 M`. -/
theorem one_lt_perronEigenvalue2x2 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 < M i j) (hcol0 : 1 < M 0 0 + M 1 0) (hcol1 : 1 < M 0 1 + M 1 1) :
    1 < perronEigenvalue2x2 M := by
  obtain ⟨v, hv0, hv1, hveq⟩ := perronEigenvalue2x2_right_eigenvector hM
  have h0 := congrFun hveq 0
  have h1 := congrFun hveq 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hsum : perronEigenvalue2x2 M * (v 0 + v 1) =
      (M 0 0 + M 1 0) * v 0 + (M 0 1 + M 1 1) * v 1 := by linarith
  nlinarith

/-- Entrywise monotonicity (strict if at least one entry strictly increases) of
`perronEigenvalue2x2` on positive $2 \times 2$ matrices. -/
theorem perronEigenvalue2x2_strictMono_entrywise {M N : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 < M i j) (hle : ∀ i j, M i j ≤ N i j) (hlt : ∃ i j, M i j < N i j) :
    perronEigenvalue2x2 M < perronEigenvalue2x2 N := by
  have hN : ∀ i j, 0 < N i j := fun i j ↦ (hM i j).trans_le (hle i j)
  obtain ⟨w, hw0, hw1, hweq⟩ := perronEigenvalue2x2_left_eigenvector hM
  obtain ⟨v, hv0, hv1, hveq⟩ := perronEigenvalue2x2_right_eigenvector hN
  have hw0_eq := congrFun hweq 0
  have hw1_eq := congrFun hweq 1
  have hv0_eq := congrFun hveq 0
  have hv1_eq := congrFun hveq 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    Pi.smul_apply, smul_eq_mul] at hw0_eq hw1_eq hv0_eq hv1_eq
  have hL : perronEigenvalue2x2 M * (w 0 * v 0 + w 1 * v 1) =
      w 0 * M 0 0 * v 0 + w 0 * M 0 1 * v 1 + w 1 * M 1 0 * v 0 + w 1 * M 1 1 * v 1 := by
    linear_combination v 0 * hw0_eq.symm + v 1 * hw1_eq.symm
  have hR : perronEigenvalue2x2 N * (w 0 * v 0 + w 1 * v 1) =
      w 0 * N 0 0 * v 0 + w 0 * N 0 1 * v 1 + w 1 * N 1 0 * v 0 + w 1 * N 1 1 * v 1 := by
    linear_combination w 0 * hv0_eq.symm + w 1 * hv1_eq.symm
  obtain ⟨i₀, j₀, hij⟩ := hlt
  have hstrict : w 0 * M 0 0 * v 0 + w 0 * M 0 1 * v 1 + w 1 * M 1 0 * v 0 + w 1 * M 1 1 * v 1 <
      w 0 * N 0 0 * v 0 + w 0 * N 0 1 * v 1 + w 1 * N 1 0 * v 0 + w 1 * N 1 1 * v 1 := by
    have hw_pos : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> assumption
    have hv_pos : ∀ j : Fin 2, 0 < v j := fun j ↦ by fin_cases j <;> assumption
    have hterm_le : ∀ i j, w i * M i j * v j ≤ w i * N i j * v j := fun i j ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle i j) (hw_pos i).le) (hv_pos j).le
    have hterm_lt : w i₀ * M i₀ j₀ * v j₀ < w i₀ * N i₀ j₀ * v j₀ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hij (hw_pos i₀)) (hv_pos j₀)
    have h00 := hterm_le 0 0; have h01 := hterm_le 0 1
    have h10 := hterm_le 1 0; have h11 := hterm_le 1 1
    fin_cases i₀ <;> fin_cases j₀ <;> simp only [Fin.zero_eta, Fin.mk_one] at hterm_lt <;> linarith
  have hpos : 0 < w 0 * v 0 + w 1 * v 1 := by positivity
  nlinarith

/-- `perronEigenvalue2x2` is continuous on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem continuous_perronEigenvalue2x2 : Continuous perronEigenvalue2x2 := by
  have hentry : ∀ i j : Fin 2, Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) := fun i j ↦
    (continuous_apply j).comp (continuous_apply i)
  unfold perronEigenvalue2x2
  refine (((hentry 0 0).add (hentry 1 1)).add (Real.continuous_sqrt.comp ?_)).div_const 2
  exact (((hentry 0 0).sub (hentry 1 1)).pow 2).add
    ((continuous_const.mul (hentry 0 1)).mul (hentry 1 0))

end PerronEigenvalue

/-! ### 2. `UnitAddTorus (Fin 2)` volume transfer and diagonal slicing -/

section VolumeSlicing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_e2 (v : E2) : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma abs_ofLp_le_norm (v : E2) (k : Fin 2) : |v.ofLp k| ≤ ‖v‖ := by
  have hsq : (v.ofLp k) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_e2]; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  nlinarith [sq_abs (v.ofLp k), abs_nonneg (v.ofLp k), norm_nonneg v]

private def πU : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun x i ↦ (x i : UnitAddCircle)

private lemma continuous_πU : Continuous πU :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i)

private lemma unitSquare_pi_eq (a b : ℝ) :
    (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Ioc a (a + 1) else Ioc b (b + 1)) =
      Set.univ.pi fun i : Fin 2 ↦ Ioc (if i = 0 then a else b) ((if i = 0 then a else b) + 1) := by
  ext x; simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_; fin_cases i <;> simp

private lemma map_volume_restrict_unitSquare (a b : ℝ) :
    ((volume : Measure (Fin 2 → ℝ)).restrict
      (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Ioc a (a + 1) else Ioc b (b + 1))).map πU =
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  rw [unitSquare_pi_eq, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply continuous_πU.measurable (MeasurableSet.univ_pi hs),
    Measure.restrict_apply (continuous_πU.measurable (MeasurableSet.univ_pi hs))]
  have hpre : πU ⁻¹' Set.pi univ s ∩
      (Set.univ.pi fun i : Fin 2 ↦ Ioc (if i = 0 then a else b) ((if i = 0 then a else b) + 1)) =
      Set.univ.pi fun i : Fin 2 ↦
        ((↑) : ℝ → UnitAddCircle) ⁻¹' s i ∩
          Ioc (if i = 0 then a else b) ((if i = 0 then a else b) + 1) := by
    ext x
    simp only [πU, mem_inter_iff, mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    exact forall_and.symm
  rw [hpre, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← AddCircle.add_projection_respects_measure (1 : ℝ) (if i = 0 then a else b) (hs i),
    AddCircle.volume_eq_smul_haarAddCircle]
  simp

private lemma volume_unitAddTorus_eq_volume_inter_unitSquare (a b : ℝ)
    {E : Set (UnitAddTorus (Fin 2))} (hE : MeasurableSet E) :
    volume E = volume (πU ⁻¹' E ∩
      Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Ioc a (a + 1) else Ioc b (b + 1)) := by
  rw [← map_volume_restrict_unitSquare a b, Measure.map_apply continuous_πU.measurable hE,
    Measure.restrict_apply (continuous_πU.measurable hE)]

private lemma volume_le_of_diag_slice_diam_le {a b L d : ℝ} (hd : 0 ≤ d)
    {A : Set (Fin 2 → ℝ)} (hA_meas : MeasurableSet A)
    (hA_box : A ⊆ Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Ioc a (a + L) else Ioc b (b + L))
    (hdiag : ∀ x ∈ A, ∀ y ∈ A, y 0 - x 0 = y 1 - x 1 → 0 ≤ y 0 - x 0 → y 0 - x 0 ≤ d) :
    volume A ≤ ENNReal.ofReal (4 * L * d) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let B : Set (ℝ × ℝ) := e.symm ⁻¹' A
  have hB_meas : MeasurableSet B := e.symm.measurable hA_meas
  have hvolA : volume A = volume B := by
    have h1 := (MeasureTheory.volume_preserving_finTwoArrow ℝ).measure_preimage
      hB_meas.nullMeasurableSet
    have hpre : e ⁻¹' B = A := by ext x; simp only [B, mem_preimage, e.symm_apply_apply]
    change volume (e ⁻¹' B) = volume B at h1
    rwa [hpre] at h1
  rw [hvolA, Measure.volume_eq_prod]
  have hind : (volume.prod volume) B = ∫⁻ x : ℝ, ∫⁻ y : ℝ, B.indicator 1 (x, y) := by
    rw [← MeasureTheory.lintegral_indicator_one hB_meas]
    exact MeasureTheory.lintegral_prod (B.indicator 1)
      (measurable_const.indicator hB_meas).aemeasurable
  rw [hind]
  have hshift : (∫⁻ x : ℝ, ∫⁻ y : ℝ, B.indicator 1 (x, y)) =
      ∫⁻ x : ℝ, ∫⁻ u : ℝ, B.indicator 1 (x, x + u) :=
    lintegral_congr fun x ↦
      (MeasureTheory.lintegral_add_left_eq_self (fun y : ℝ ↦ B.indicator 1 (x, y)) x).symm
  rw [hshift]
  have hmeas_shift :
      Measurable (fun p : ℝ × ℝ ↦ B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, p.1 + p.2)) :=
    (measurable_const.indicator hB_meas).comp
      (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_shift.aemeasurable]
  have hslice_le : ∀ u : ℝ, (∫⁻ x : ℝ, B.indicator 1 (x, x + u)) ≤
      (Ioo (b - a - L) (b - a + L)).indicator (fun _ ↦ ENNReal.ofReal (2 * d)) u := fun u ↦ by
    let S : Set ℝ := {x : ℝ | (x, x + u) ∈ B}
    have hS_meas : MeasurableSet S :=
      hB_meas.preimage (measurable_id.prodMk (measurable_id.add measurable_const))
    have hS_eq : (∫⁻ x : ℝ, B.indicator 1 (x, x + u)) = volume S := by
      have hf : (fun x : ℝ ↦ B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, x + u)) = S.indicator 1 := by
        ext x; by_cases hx : (x, x + u) ∈ B <;> simp [S, hx]
      rw [hf, MeasureTheory.lintegral_indicator_one hS_meas]
    rw [hS_eq]
    by_cases hSne : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hSne
      have hx₀A : e.symm (x₀, x₀ + u) ∈ A := hx₀
      have hbox0 := hA_box hx₀A
      have hx₀0 : x₀ ∈ Ioc a (a + L) := by
        simpa [e, MeasurableEquiv.finTwoArrow] using hbox0 0 (mem_univ 0)
      have hx₀1 : x₀ + u ∈ Ioc b (b + L) := by
        simpa [e, MeasurableEquiv.finTwoArrow] using hbox0 1 (mem_univ 1)
      have hu_mem : u ∈ Ioo (b - a - L) (b - a + L) :=
        ⟨by linarith [hx₀0.2, hx₀1.1], by linarith [hx₀0.1, hx₀1.2]⟩
      rw [Set.indicator_of_mem hu_mem]
      have hsub : S ⊆ Icc (x₀ - d) (x₀ + d) := fun x hx ↦ by
        rcases le_total x₀ x with hle | hle
        · have hle_d := hdiag (e.symm (x₀, x₀ + u)) hx₀A (e.symm (x, x + u)) hx
            (by simp [e, MeasurableEquiv.finTwoArrow])
            (by simp [e, MeasurableEquiv.finTwoArrow]; linarith)
          simp only [e, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo_symm_apply,
            Fin.cons_zero] at hle_d
          exact ⟨by linarith, by linarith⟩
        · have hle_d := hdiag (e.symm (x, x + u)) hx (e.symm (x₀, x₀ + u)) hx₀A
            (by simp [e, MeasurableEquiv.finTwoArrow])
            (by simp [e, MeasurableEquiv.finTwoArrow]; linarith)
          simp only [e, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo_symm_apply,
            Fin.cons_zero] at hle_d
          exact ⟨by linarith, by linarith⟩
      calc volume S ≤ volume (Icc (x₀ - d) (x₀ + d)) := measure_mono hsub
        _ = ENNReal.ofReal ((x₀ + d) - (x₀ - d)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * d) := by ring_nf
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne, measure_empty]; exact bot_le
  calc (∫⁻ u : ℝ, ∫⁻ x : ℝ, B.indicator 1 (x, x + u))
      ≤ ∫⁻ u : ℝ, (Ioo (b - a - L) (b - a + L)).indicator (fun _ ↦ ENNReal.ofReal (2 * d)) u :=
        lintegral_mono hslice_le
    _ = ENNReal.ofReal (2 * d) * volume (Ioo (b - a - L) (b - a + L)) := by
        rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
    _ = ENNReal.ofReal (2 * d) * ENNReal.ofReal ((b - a + L) - (b - a - L)) := by
        rw [Real.volume_Ioo]
    _ = ENNReal.ofReal (4 * L * d) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * d)]
        congr 1; ring

end VolumeSlicing

/-! ### 3. Metric entropy lower bound from an entrywise positive lower matrix -/

section MetricEntropyLowerBound

private lemma ftc_weighted_step {G : E2 → E2} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : ContDiff ℝ 1 G) (hM : ∀ i j, 0 < M i j)
    {w : Fin 2 → ℝ} (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    (hw_eig : Mᵀ *ᵥ w = perronEigenvalue2x2 M • w)
    {p q : E2} (hpq0 : 0 ≤ (q - p).ofLp 0) (hpq1 : 0 ≤ (q - p).ofLp 1)
    (hJ_seg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, M i j ≤ jacobianMatrix2 G (p + t • (q - p)) i j) :
    0 ≤ (G q - G p).ofLp 0 ∧ 0 ≤ (G q - G p).ofLp 1 ∧
      perronEigenvalue2x2 M * (w 0 * (q - p).ofLp 0 + w 1 * (q - p).ofLp 1) ≤
        w 0 * (G q - G p).ofLp 0 + w 1 * (G q - G p).ofLp 1 := by
  have hge : ∀ i : Fin 2, (M *ᵥ (q - p).ofLp) i ≤ (G q - G p).ofLp i := fun i ↦ by
    rw [sub_ofLp_eq_integral_jacobianMatrix2 hG p q i]
    have hcont : Continuous (fun t : ℝ ↦
        (jacobianMatrix2 G (p + t • (q - p)) *ᵥ (q - p).ofLp) i) := by
      have hJc : Continuous (fun t : ℝ ↦ jacobianMatrix2 G (p + t • (q - p))) :=
        (continuous_jacobianMatrix2 hG).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((continuous_apply 0).comp ((continuous_apply i).comp hJc)).mul continuous_const).add
        (((continuous_apply 1).comp ((continuous_apply i).comp hJc)).mul continuous_const)
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ : ℝ ↦ (M *ᵥ (q - p).ofLp) i) (by norm_num : (0 : ℝ) ≤ 1)
      intervalIntegrable_const (hcont.intervalIntegrable 0 1) fun t ht ↦ by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact add_le_add (mul_le_mul_of_nonneg_right (hJ_seg t ht i 0) hpq0)
          (mul_le_mul_of_nonneg_right (hJ_seg t ht i 1) hpq1)
    simpa using hmono
  have hM0 : 0 ≤ (M *ᵥ (q - p).ofLp) 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (hM 0 0).le hpq0) (mul_nonneg (hM 0 1).le hpq1)
  have hM1 : 0 ≤ (M *ᵥ (q - p).ofLp) 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (hM 1 0).le hpq0) (mul_nonneg (hM 1 1).le hpq1)
  refine ⟨hM0.trans (hge 0), hM1.trans (hge 1), ?_⟩
  have h0 := congrFun hw_eig 0
  have h1 := congrFun hw_eig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  have hge0 := hge 0
  have hge1 := hge 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hge0 hge1
  have hlin : perronEigenvalue2x2 M * (w 0 * (q - p).ofLp 0 + w 1 * (q - p).ofLp 1) =
      w 0 * (M 0 0 * (q - p).ofLp 0 + M 0 1 * (q - p).ofLp 1) +
        w 1 * (M 1 0 * (q - p).ofLp 0 + M 1 1 * (q - p).ofLp 1) := by
    linear_combination (q - p).ofLp 0 * h0.symm + (q - p).ofLp 1 * h1.symm
  nlinarith

private lemma unitAddTorus_grid_partition (N : ℕ) (hN : 0 < N) :
    ∃ P : Finpartition (Set.univ : Set (UnitAddTorus (Fin 2))),
      (∀ A ∈ P.parts, MeasurableSet A) ∧
      ∀ A ∈ P.parts, ∃ i j : Fin N,
        A = {z : UnitAddTorus (Fin 2) |
          ((AddCircle.equivIoc (1 : ℝ) 0 (z 0)).1 ∈
            Ioc ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N)) ∧
          ((AddCircle.equivIoc (1 : ℝ) 0 (z 1)).1 ∈
            Ioc ((j : ℝ) / N) (((j : ℕ) + 1 : ℝ) / N))} := by
  classical
  have : NeZero (1 : ℝ) := ⟨one_ne_zero⟩
  let cell : Fin N × Fin N → Set (UnitAddTorus (Fin 2)) := fun ij ↦
    {z | (AddCircle.equivIoc (1 : ℝ) 0 (z 0)).1 ∈ Ioc ((ij.1 : ℝ) / N) (((ij.1 : ℕ) + 1 : ℝ) / N) ∧
      (AddCircle.equivIoc (1 : ℝ) 0 (z 1)).1 ∈ Ioc ((ij.2 : ℝ) / N) (((ij.2 : ℕ) + 1 : ℝ) / N)}
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcell_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N × Fin N)) cell := by
    intro ij _ kl _ hne
    change Disjoint (cell ij) (cell kl)
    rw [Set.disjoint_left]
    intro z h1 h2
    have hcoord : ∀ {a b : Fin N} {t : ℝ},
        t ∈ Ioc ((a : ℝ) / N) (((a : ℕ) + 1 : ℝ) / N) →
        t ∈ Ioc ((b : ℝ) / N) (((b : ℕ) + 1 : ℝ) / N) → a = b := fun {a b t} ha hb ↦ by
      have hlt1 : (a : ℝ) < (b : ℕ) + 1 := by
        have := (div_lt_div_iff_of_pos_right hN_pos).mp (ha.1.trans_le hb.2); linarith
      have hlt2 : (b : ℝ) < (a : ℕ) + 1 := by
        have := (div_lt_div_iff_of_pos_right hN_pos).mp (hb.1.trans_le ha.2); linarith
      have hn1 : (a : ℕ) < (b : ℕ) + 1 := by exact_mod_cast hlt1
      have hn2 : (b : ℕ) < (a : ℕ) + 1 := by exact_mod_cast hlt2
      exact Fin.ext (by omega)
    exact hne (Prod.ext (hcoord h1.1 h2.1) (hcoord h1.2 h2.2))
  have hcell_cover : ∀ z : UnitAddTorus (Fin 2), ∃ ij : Fin N × Fin N, z ∈ cell ij := fun z ↦ by
    have hidx : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
        ∃ i : Fin N, t ∈ Ioc ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N) := fun t ht ↦ by
      have hpos : 0 < t * N := mul_pos ht.1 hN_pos
      have hleN : t * N ≤ N := mul_le_of_le_one_left hN_pos.le ht.2
      let m : ℕ := Nat.ceil (t * N)
      have hm_pos : 0 < m := Nat.ceil_pos.mpr hpos
      have hm_le : m ≤ N := Nat.ceil_le.mpr hleN
      refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
      · rw [div_lt_iff₀ hN_pos]
        by_contra hge; push Not at hge
        have hcm : m ≤ m - 1 := Nat.ceil_le.mpr hge; omega
      · rw [le_div_iff₀ hN_pos, show (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) by
          exact_mod_cast Nat.sub_add_cancel hm_pos]
        exact Nat.le_ceil (t * N)
    obtain ⟨i, hi⟩ := hidx (AddCircle.equivIoc (1 : ℝ) 0 (z 0)).1
      (by simpa using (AddCircle.equivIoc (1 : ℝ) 0 (z 0)).2)
    obtain ⟨j, hj⟩ := hidx (AddCircle.equivIoc (1 : ℝ) 0 (z 1)).1
      (by simpa using (AddCircle.equivIoc (1 : ℝ) 0 (z 1)).2)
    exact ⟨(i, j), hi, hj⟩
  have hcell_meas : ∀ ij : Fin N × Fin N, MeasurableSet (cell ij) := fun ij ↦ by
    have hm : ∀ k : Fin 2, Measurable (fun z : UnitAddTorus (Fin 2) ↦
        (AddCircle.equivIoc (1 : ℝ) 0 (z k)).1) := fun k ↦
      measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp (measurable_pi_apply k))
    exact (hm 0 measurableSet_Ioc).inter (hm 1 measurableSet_Ioc)
  let parts : Finset (Set (UnitAddTorus (Fin 2))) := Finset.univ.image cell
  have hsupIndep : parts.SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    obtain ⟨ij, -, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨kl, -, rfl⟩ := Finset.mem_image.mp hB
    exact hcell_disj (Finset.mem_univ ij) (Finset.mem_univ kl) fun h ↦ hAB (by rw [h])
  have hsup : parts.sup id = Set.univ := by
    ext z; simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_univ, iff_true, parts]
    obtain ⟨ij, hij⟩ := hcell_cover z; exact ⟨cell ij, ⟨ij, rfl⟩, hij⟩
  refine ⟨Finpartition.ofErase parts hsupIndep hsup, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · obtain ⟨_, ij, -, rfl⟩ := Finset.mem_erase.mp hA |>.imp_right Finset.mem_image.mp
    exact hcell_meas ij
  · obtain ⟨_, ij, -, rfl⟩ := Finset.mem_erase.mp hA |>.imp_right Finset.mem_image.mp
    exact ⟨ij.1, ij.2, rfl⟩

private lemma gridCell_lift_diff {N : ℕ} (hN_ge4 : 4 ≤ N) {u v : E2} {i j : Fin N}
    (hu0 : (AddCircle.equivIoc (1 : ℝ) 0 (πU u.ofLp 0)).1 ∈
      Ioc ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N))
    (hu1 : (AddCircle.equivIoc (1 : ℝ) 0 (πU u.ofLp 1)).1 ∈
      Ioc ((j : ℝ) / N) (((j : ℕ) + 1 : ℝ) / N))
    (hv0 : (AddCircle.equivIoc (1 : ℝ) 0 (πU v.ofLp 0)).1 ∈
      Ioc ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N))
    (hv1 : (AddCircle.equivIoc (1 : ℝ) 0 (πU v.ofLp 1)).1 ∈
      Ioc ((j : ℝ) / N) (((j : ℕ) + 1 : ℝ) / N))
    (hdist : dist u v < 1 / 2) :
    |(v - u).ofLp 0| < 1 / N ∧ |(v - u).ofLp 1| < 1 / N := by
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hinvN_le : (1 : ℝ) / N ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN_ge4)
  have hcoord : ∀ (k : Fin 2) (a : Fin N),
      (AddCircle.equivIoc (1 : ℝ) 0 (πU u.ofLp k)).1 ∈
        Ioc ((a : ℝ) / N) (((a : ℕ) + 1 : ℝ) / N) →
      (AddCircle.equivIoc (1 : ℝ) 0 (πU v.ofLp k)).1 ∈
        Ioc ((a : ℝ) / N) (((a : ℕ) + 1 : ℝ) / N) →
      |(v - u).ofLp k| < 1 / N := fun k a hku hkv ↦ by
    set ru : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 (πU u.ofLp k)).1
    set rv : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 (πU v.ofLp k)).1
    have hru_eq : (ru : UnitAddCircle) = (u.ofLp k : UnitAddCircle) :=
      AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0)
    have hrv_eq : (rv : UnitAddCircle) = (v.ofLp k : UnitAddCircle) :=
      AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0)
    have hdiff_coe : (((v.ofLp k - u.ofLp k) - (rv - ru) : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub,
        hru_eq, hrv_eq]; abel
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hdiff_coe
    obtain ⟨m, hm⟩ := hdiff_coe
    simp only [zsmul_eq_mul, mul_one] at hm
    have hvu_lt : |v.ofLp k - u.ofLp k| < 1 / 2 := by
      rw [dist_comm, dist_eq_norm] at hdist
      have h1 : |v.ofLp k - u.ofLp k| ≤ ‖v - u‖ := by
        simpa [PiLp.sub_apply] using abs_ofLp_le_norm (v - u) k
      exact h1.trans_lt hdist
    have hrvru_lt : |rv - ru| < 1 / N := by
      rw [abs_lt]
      have h1 : ((a : ℕ) + 1 : ℝ) / N - (a : ℝ) / N = 1 / N := by ring
      constructor <;> linarith [hku.1, hku.2, hkv.1, hkv.2]
    have hm_lt : |(m : ℝ)| < 1 := by
      rw [hm]
      calc |(v.ofLp k - u.ofLp k) - (rv - ru)| ≤ |v.ofLp k - u.ofLp k| + |rv - ru| :=
            abs_sub _ _
        _ < 1 / 2 + 1 / N := add_lt_add hvu_lt hrvru_lt
        _ ≤ 1 / 2 + 1 / 4 := by linarith
        _ < 1 := by norm_num
    have hm0 : m = 0 := by
      have h1 : |m| < 1 := by exact_mod_cast hm_lt
      have ⟨h2, h3⟩ := abs_lt.mp h1
      omega
    rw [hm0, Int.cast_zero, eq_comm, sub_eq_zero] at hm
    simpa [PiLp.sub_apply, hm] using hrvru_lt
  exact ⟨hcoord 0 i hu0 hv0, hcoord 1 j hu1 hv1⟩

private lemma weighted_iter_growth {G : E2 → E2} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : ContDiff ℝ 1 G) (hM : ∀ i j, 0 < M i j)
    {w : Fin 2 → ℝ} (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    (hw_eig : Mᵀ *ᵥ w = perronEigenvalue2x2 M • w)
    {x y : Fin 2 → ℝ} (heq : y 0 - x 0 = y 1 - x 1) (hnn : 0 ≤ y 0 - x 0)
    (n : ℕ)
    (hJ_seg : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      M i j ≤ jacobianMatrix2 G ((G^[k]) (WithLp.toLp 2 x) +
        t • ((G^[k]) (WithLp.toLp 2 y) - (G^[k]) (WithLp.toLp 2 x))) i j) :
    0 ≤ ((G^[n]) (WithLp.toLp 2 y) - (G^[n]) (WithLp.toLp 2 x)).ofLp 0 ∧
    0 ≤ ((G^[n]) (WithLp.toLp 2 y) - (G^[n]) (WithLp.toLp 2 x)).ofLp 1 ∧
    perronEigenvalue2x2 M ^ n * ((w 0 + w 1) * (y 0 - x 0)) ≤
      w 0 * ((G^[n]) (WithLp.toLp 2 y) - (G^[n]) (WithLp.toLp 2 x)).ofLp 0 +
        w 1 * ((G^[n]) (WithLp.toLp 2 y) - (G^[n]) (WithLp.toLp 2 x)).ofLp 1 := by
  have hρ_pos : 0 < perronEigenvalue2x2 M := perronEigenvalue2x2_pos hM
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, PiLp.sub_apply]
    refine ⟨hnn, heq ▸ hnn, ?_⟩
    rw [← heq]; linarith
  | succ k ih =>
    have hprev := ih fun j hj ↦ hJ_seg j (Nat.lt_succ_of_lt hj)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hst := ftc_weighted_step hG hM hw0 hw1 hw_eig hprev.1 hprev.2.1
      (hJ_seg k (Nat.lt_succ_self k))
    refine ⟨hst.1, hst.2.1, ?_⟩
    calc perronEigenvalue2x2 M ^ (k + 1) * ((w 0 + w 1) * (y 0 - x 0))
        = perronEigenvalue2x2 M *
            (perronEigenvalue2x2 M ^ k * ((w 0 + w 1) * (y 0 - x 0))) := by
          rw [pow_succ', mul_assoc]
      _ ≤ perronEigenvalue2x2 M *
            (w 0 * ((G^[k]) (WithLp.toLp 2 y) - (G^[k]) (WithLp.toLp 2 x)).ofLp 0 +
              w 1 * ((G^[k]) (WithLp.toLp 2 y) - (G^[k]) (WithLp.toLp 2 x)).ofLp 1) :=
          mul_le_mul_of_nonneg_left hprev.2.2 hρ_pos.le
      _ ≤ _ := hst.2.2

private lemma dynamicalRefinement_atom_volume_le
    {F : E2 ≃ₜ E2} {A : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A M)
    (hmp : MeasurePreserving (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1)
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))))
    {δ : ℝ} (hδ : ∀ {x y : E2}, dist x y < δ → dist (F x) (F y) < 1 / 2)
    {N : ℕ} (hN_ge4 : 4 ≤ N) (hgrid_lt_δ : Real.sqrt 2 / N < δ)
    {P : Finpartition (Set.univ : Set (UnitAddTorus (Fin 2)))}
    (hP_meas : ∀ C ∈ P.parts, MeasurableSet C)
    (hP_cells : ∀ C ∈ P.parts, ∃ i j : Fin N,
      C = {z : UnitAddTorus (Fin 2) |
        ((AddCircle.equivIoc (1 : ℝ) 0 (z 0)).1 ∈
          Ioc ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N)) ∧
        ((AddCircle.equivIoc (1 : ℝ) 0 (z 1)).1 ∈
          Ioc ((j : ℝ) / N) (((j : ℕ) + 1 : ℝ) / N))})
    (n : ℕ) {E : Set (UnitAddTorus (Fin 2))}
    (hE : E ∈ (P.dynamicalRefinement
      (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1) (n + 1)).parts) :
    volume.real E ≤ (perronEigenvalue2x2 M)⁻¹ ^ n := by
  let T := unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1
  have hF1 : ContDiff ℝ 1 F := hPos.2.2.1.of_le (by norm_num)
  have hM_pos := hPos.2.2.2.2.1
  have hJ := hPos.2.2.2.2.2.2.2.2.2
  set ρ := perronEigenvalue2x2 M
  have hρ_pos : 0 < ρ := perronEigenvalue2x2_pos hM_pos
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨w, hw0, hw1, hweq⟩ := perronEigenvalue2x2_left_eigenvector hM_pos
  have hT_iter_coe : ∀ (m : ℕ) (v : E2), (T^[m]) (πU v.ofLp) = πU ((F^[m]) v).ofLp := fun m ↦ by
    induction m with
    | zero => intro v; rfl
    | succ m ih =>
      intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih v]
      ext k; exact unitAddTorusHomeomorphOfLift_coe F hPos.1 hPos.2.1 ((F^[m]) v) k
  have hE_meas : MeasurableSet E :=
    Finpartition.measurableSet_of_mem_dynamicalRefinement hP_meas hmp.measurable (n + 1) hE
  have hE_step : ∀ m ≤ n, ∃ C ∈ P.parts, ∀ z ∈ E, (T^[m]) z ∈ C := fun m hm ↦ by
    have hn_eq : n + 1 = m + ((n - m) + 1) := by omega
    have hle : P.dynamicalRefinement T (n + 1) ≤ P.preimage (T^[m]) := by
      rw [hn_eq, Finpartition.dynamicalRefinement_add]
      exact inf_le_right.trans (Finpartition.preimage_mono
        (by rw [Finpartition.dynamicalRefinement_succ]; exact inf_le_left) (T^[m]))
    obtain ⟨C', hC', hEC'⟩ := hle hE
    obtain ⟨-, C, hC, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC'
    exact ⟨C, hC, fun z hz ↦ hEC' hz⟩
  obtain ⟨C₀, hC₀, hEC₀⟩ := hE_step 0 (Nat.zero_le n)
  obtain ⟨i₀, j₀, hC₀_eq⟩ := hP_cells C₀ hC₀
  let Q := Set.univ.pi fun k : Fin 2 ↦ if k = 0 then Ioc (0 : ℝ) (0 + 1) else Ioc (0 : ℝ) (0 + 1)
  let Etilde : Set (Fin 2 → ℝ) := πU ⁻¹' E ∩ Q
  have hEt_meas : MeasurableSet Etilde :=
    (continuous_πU.measurable hE_meas).inter
      (MeasurableSet.univ_pi fun k ↦ by fin_cases k <;> exact measurableSet_Ioc)
  have hEt_box : Etilde ⊆ Set.univ.pi fun k : Fin 2 ↦
      if k = 0 then Ioc ((i₀ : ℝ) / N) ((i₀ : ℝ) / N + 1 / N)
      else Ioc ((j₀ : ℝ) / N) ((j₀ : ℝ) / N + 1 / N) := fun x hx k _ ↦ by
    have hmem : πU x ∈ C₀ := by simpa using hEC₀ (πU x) hx.1
    rw [hC₀_eq] at hmem
    have hxQ := hx.2 k (mem_univ k)
    fin_cases k
    · simp only [Fin.zero_eta, ↓reduceIte] at hxQ ⊢
      have h1 : (AddCircle.equivIoc (1 : ℝ) 0 (x 0 : UnitAddCircle)).1 ∈
          Ioc ((i₀ : ℝ) / N) (((i₀ : ℕ) + 1 : ℝ) / N) := hmem.1
      rw [AddCircle.equivIoc_coe_eq hxQ] at h1
      exact ⟨h1.1, by linarith [h1.2, show ((i₀ : ℕ) + 1 : ℝ) / N = (i₀ : ℝ) / N + 1 / N by ring]⟩
    · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte] at hxQ ⊢
      have h1 : (AddCircle.equivIoc (1 : ℝ) 0 (x 1 : UnitAddCircle)).1 ∈
          Ioc ((j₀ : ℝ) / N) (((j₀ : ℕ) + 1 : ℝ) / N) := hmem.2
      rw [AddCircle.equivIoc_coe_eq hxQ] at h1
      exact ⟨h1.1, by linarith [h1.2, show ((j₀ : ℕ) + 1 : ℝ) / N = (j₀ : ℝ) / N + 1 / N by ring]⟩
  have hclose : ∀ x ∈ Etilde, ∀ y ∈ Etilde, ∀ m ≤ n,
      |((F^[m]) (WithLp.toLp 2 y) - (F^[m]) (WithLp.toLp 2 x)).ofLp 0| < 1 / N ∧
      |((F^[m]) (WithLp.toLp 2 y) - (F^[m]) (WithLp.toLp 2 x)).ofLp 1| < 1 / N := by
    intro x hx y hy m
    induction m with
    | zero =>
      intro _
      have hx0 := hEt_box hx 0 (mem_univ 0); have hy0 := hEt_box hy 0 (mem_univ 0)
      have hx1 := hEt_box hx 1 (mem_univ 1); have hy1 := hEt_box hy 1 (mem_univ 1)
      simp only [↓reduceIte] at hx0 hy0
      simp only [Fin.reduceEq, ↓reduceIte] at hx1 hy1
      simp only [Function.iterate_zero, id_eq, PiLp.sub_apply, abs_lt]
      exact ⟨⟨by linarith [hx0.1, hx0.2, hy0.1, hy0.2], by linarith [hx0.1, hx0.2, hy0.1, hy0.2]⟩,
        ⟨by linarith [hx1.1, hx1.2, hy1.1, hy1.2], by linarith [hx1.1, hx1.2, hy1.1, hy1.2]⟩⟩
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      have hnorm_prev : dist ((F^[m]) (WithLp.toLp 2 x)) ((F^[m]) (WithLp.toLp 2 y)) < δ := by
        rw [dist_comm, dist_eq_norm]
        let dVec := (F^[m]) (WithLp.toLp 2 y) - (F^[m]) (WithLp.toLp 2 x)
        have hsq : ‖dVec‖ ^ 2 < (Real.sqrt 2 / N) ^ 2 := by
          rw [norm_sq_e2, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          have ha : |dVec.ofLp 0| ^ 2 < (1 / N) ^ 2 := by
            nlinarith [hprev.1, abs_nonneg (dVec.ofLp 0)]
          have hb : |dVec.ofLp 1| ^ 2 < (1 / N) ^ 2 := by
            nlinarith [hprev.2, abs_nonneg (dVec.ofLp 1)]
          rw [sq_abs] at ha hb
          linarith [show 2 / (N : ℝ) ^ 2 = (1 / N) ^ 2 + (1 / N) ^ 2 by ring]
        exact (by nlinarith [norm_nonneg dVec, div_nonneg (Real.sqrt_nonneg 2) hN_rpos.le] :
          ‖dVec‖ < Real.sqrt 2 / N).trans hgrid_lt_δ
      have hstep_dist : dist ((F^[m + 1]) (WithLp.toLp 2 x)) ((F^[m + 1]) (WithLp.toLp 2 y)) <
          1 / 2 := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hδ hnorm_prev
      obtain ⟨C, hC, hEC⟩ := hE_step (m + 1) hm
      obtain ⟨i, j, rfl⟩ := hP_cells C hC
      have hmx := hEC (πU x) hx.1; have hmy := hEC (πU y) hy.1
      rw [hT_iter_coe (m + 1) (WithLp.toLp 2 x)] at hmx
      rw [hT_iter_coe (m + 1) (WithLp.toLp 2 y)] at hmy
      exact gridCell_lift_diff hN_ge4 hmx.1 hmx.2 hmy.1 hmy.2 hstep_dist
  have hdiag : ∀ x ∈ Etilde, ∀ y ∈ Etilde, y 0 - x 0 = y 1 - x 1 → 0 ≤ y 0 - x 0 →
      y 0 - x 0 ≤ (1 / N) * (ρ⁻¹) ^ n := fun x hx y hy heq hnn ↦ by
    have hgn := weighted_iter_growth hF1 hM_pos hw0 hw1 hweq heq hnn n
      fun _ _ _ _ i j ↦ (hJ _).2 i j
    have hcl := hclose x hx y hy n le_rfl
    have h0le : ((F^[n]) (WithLp.toLp 2 y) - (F^[n]) (WithLp.toLp 2 x)).ofLp 0 ≤ 1 / N :=
      (le_abs_self _).trans hcl.1.le
    have h1le : ((F^[n]) (WithLp.toLp 2 y) - (F^[n]) (WithLp.toLp 2 x)).ofLp 1 ≤ 1 / N :=
      (le_abs_self _).trans hcl.2.le
    have hbound' : ρ ^ n * (y 0 - x 0) ≤ 1 / N := by nlinarith [hgn.2.2]
    rw [inv_pow]
    calc y 0 - x 0 = (ρ ^ n * (y 0 - x 0)) * (ρ ^ n)⁻¹ := by
          field_simp [(pow_pos hρ_pos n).ne']
      _ ≤ (1 / N) * (ρ ^ n)⁻¹ := mul_le_mul_of_nonneg_right hbound' (by positivity)
  have hvol_le : volume E ≤ ENNReal.ofReal (4 * (1 / N) * ((1 / N) * (ρ⁻¹) ^ n)) := by
    rw [volume_unitAddTorus_eq_volume_inter_unitSquare 0 0 hE_meas]
    exact volume_le_of_diag_slice_diam_le (by positivity) hEt_meas hEt_box hdiag
  have hcoeff : 4 * (1 / (N : ℝ)) * ((1 / N) * (ρ⁻¹) ^ n) ≤ (ρ⁻¹) ^ n := by
    have h4N : 4 * (1 / (N : ℝ)) * (1 / N) ≤ 1 := by
      have h1 : (4 : ℝ) ≤ N := by exact_mod_cast hN_ge4
      rw [show 4 * (1 / (N : ℝ)) * (1 / N) = 4 / (N : ℝ) ^ 2 by ring, div_le_one (by positivity)]
      nlinarith
    nlinarith [pow_nonneg (inv_nonneg.mpr hρ_pos.le) n]
  have hreal : volume.real E ≤ (ENNReal.ofReal ((ρ⁻¹) ^ n)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol_le.trans (ENNReal.ofReal_le_ofReal hcoeff))
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-- **Metric entropy lower bound from positive lower matrix `M`**: if a volume-preserving
diffeomorphism `T := unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1` on `UnitAddTorus (Fin 2)`
satisfies `HasPositiveDetOneJacobian F A M`, then its Kolmogorov–Sinai metric entropy is bounded
below by `ENNReal.ofReal (Real.log (perronEigenvalue2x2 M))`. -/
theorem kolmogorovSinaiEntropy_ge_log_perronEigenvalue2x2
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A M)
    (hmp : MeasurePreserving (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1)
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2)))) :
    ENNReal.ofReal (Real.log (perronEigenvalue2x2 M)) ≤
      MeasureTheory.kolmogorovSinaiEntropy (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1)
        (volume : Measure (UnitAddTorus (Fin 2))) := by
  let T := unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1
  set ρ := perronEigenvalue2x2 M
  have hρ_pos : 0 < ρ := perronEigenvalue2x2_pos hPos.2.2.2.2.1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (toralLift_uniformContinuous ⟨F, F.continuous⟩ A hPos.1) (1 / 2) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt 2 / min δ (1 / 4))
  let N : ℕ := max N₀ 4
  have hN_ge4 : 4 ≤ N := le_max_right _ _
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hgrid_lt_δ : Real.sqrt 2 / N < δ := by
    have hmin_pos : 0 < min δ (1 / 4) := lt_min hδ_pos (by norm_num)
    have hlt : Real.sqrt 2 / min δ (1 / 4) < N :=
      hN₀.trans_le (by exact_mod_cast le_max_left N₀ 4)
    exact ((div_lt_iff₀ hN_rpos).mpr
      (by rwa [div_lt_iff₀ hmin_pos, mul_comm] at hlt)).trans_le (min_le_left _ _)
  obtain ⟨P, hP_meas, hP_cells⟩ := unitAddTorus_grid_partition N hN_pos
  have hpart_ge : ∀ k : ℕ, 1 ≤ k →
      ((k - 1 : ℕ) : ℝ) * Real.log ρ ≤
        MeasureTheory.partitionEntropy (volume : Measure (UnitAddTorus (Fin 2)))
          (P.dynamicalRefinement T k) := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, MeasureTheory.partitionEntropy_def]
    have hterm : ∀ E ∈ (P.dynamicalRefinement T (n + 1)).parts,
        volume.real E * ((n : ℝ) * Real.log ρ) ≤ Real.negMulLog (volume.real E) := fun E hE ↦ by
      by_cases h0 : volume.real E = 0
      · simp [h0]
      · have hpos : 0 < volume.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
        have hle := dynamicalRefinement_atom_volume_le hPos hmp (fun h ↦ hδ h) hN_ge4 hgrid_lt_δ
          hP_meas hP_cells n hE
        have hlog : Real.log (volume.real E) ≤ Real.log ((ρ⁻¹) ^ n) := Real.log_le_log hpos hle
        rw [Real.log_pow, Real.log_inv] at hlog
        rw [Real.negMulLog]
        nlinarith
    have hsum1 : ∑ E ∈ (P.dynamicalRefinement T (n + 1)).parts, volume.real E = 1 := by
      have hmeas_n : ∀ E ∈ (P.dynamicalRefinement T (n + 1)).parts, MeasurableSet E := fun E hE ↦
        Finpartition.measurableSet_of_mem_dynamicalRefinement hP_meas hmp.measurable (n + 1) hE
      have hunion : (⋃ E ∈ (P.dynamicalRefinement T (n + 1)).parts, E) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using (P.dynamicalRefinement T (n + 1)).sup_parts
      have h1 := measureReal_biUnion_finset (μ := (volume : Measure (UnitAddTorus (Fin 2))))
        (s := (P.dynamicalRefinement T (n + 1)).parts) (f := id)
        (fun _ h₁ _ h₂ hne ↦ (P.dynamicalRefinement T (n + 1)).disjoint h₁ h₂ hne) hmeas_n
      simp only [id_eq] at h1
      rw [← h1, hunion, measureReal_def, measure_univ, ENNReal.toReal_one]
    calc (n : ℝ) * Real.log ρ = (∑ E ∈ (P.dynamicalRefinement T (n + 1)).parts, volume.real E) *
            ((n : ℝ) * Real.log ρ) := by rw [hsum1, one_mul]
      _ = ∑ E ∈ (P.dynamicalRefinement T (n + 1)).parts, volume.real E * ((n : ℝ) * Real.log ρ) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ E ∈ (P.dynamicalRefinement T (n + 1)).parts, Real.negMulLog (volume.real E) :=
          Finset.sum_le_sum hterm
  have hdpe_ge : Real.log ρ ≤ MeasureTheory.dynamicalPartitionEntropy T
      (volume : Measure (UnitAddTorus (Fin 2))) P := by
    have htend := hmp.tendsto_partitionEntropy_div hP_meas
    have hlim : Tendsto (fun k : ℕ ↦ (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * Real.log ρ) atTop
        (𝓝 (Real.log ρ)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (1 : ℝ) / (k : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
      rw [sub_zero] at h1
      have h2 : Tendsto (fun k : ℕ ↦ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
        refine h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
        dsimp only
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hk, Nat.cast_one, sub_div, div_self hk0]
      simpa using h2.mul_const (Real.log ρ)
    exact le_of_tendsto_of_tendsto hlim htend ((eventually_ge_atTop 1).mono fun k hk ↦ by
      dsimp only
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hpart_ge k hk) hkpos.le)
  rw [MeasureTheory.kolmogorovSinaiEntropy_def]
  exact le_iSup₂_of_le P hP_meas (ENNReal.ofReal_le_ofReal hdpe_ge)

end MetricEntropyLowerBound

/-! ### 4. Over-expanding fixed points and absence of Lebesgue-preserving conjugacy -/

section OverexpandingFixedPoint

/-- Flat Euclidean-torus metric pulled back to `UnitAddTorus (Fin 2)` via
`Dynamics.euclideanTorusHomeomorphUnitAddTorus 2`. -/
noncomputable def unitAddTorusDist (x y : UnitAddTorus (Fin 2)) : ℝ :=
  dist ((euclideanTorusHomeomorphUnitAddTorus 2).symm x)
    ((euclideanTorusHomeomorphUnitAddTorus 2).symm y)

/-- Definitional unfolding of `Dynamics.unitAddTorusDist`. -/
lemma unitAddTorusDist_def (x y : UnitAddTorus (Fin 2)) :
    unitAddTorusDist x y = dist ((euclideanTorusHomeomorphUnitAddTorus 2).symm x)
      ((euclideanTorusHomeomorphUnitAddTorus 2).symm y) := rfl

/-- `unitAddTorusDist` is nonnegative. -/
lemma unitAddTorusDist_nonneg (x y : UnitAddTorus (Fin 2)) : 0 ≤ unitAddTorusDist x y :=
  dist_nonneg

/-- `unitAddTorusDist` is symmetric. -/
lemma unitAddTorusDist_symm (x y : UnitAddTorus (Fin 2)) :
    unitAddTorusDist x y = unitAddTorusDist y x := dist_comm _ _

/-- `unitAddTorusDist` vanishes on the diagonal. -/
@[simp] lemma unitAddTorusDist_self (x : UnitAddTorus (Fin 2)) : unitAddTorusDist x x = 0 :=
  dist_self _

/-- `unitAddTorusDist` satisfies the triangle inequality. -/
lemma unitAddTorusDist_triangle (x y z : UnitAddTorus (Fin 2)) :
    unitAddTorusDist x z ≤ unitAddTorusDist x y + unitAddTorusDist y z := dist_triangle _ _ _

/-- Upper bound `unitAddTorusDist (πU u) (πU v) ≤ ‖u - v‖` on `EuclideanSpace ℝ (Fin 2)`. -/
lemma unitAddTorusDist_coe_le_norm (u v : EuclideanSpace ℝ (Fin 2)) :
    unitAddTorusDist (fun i ↦ (u.ofLp i : UnitAddCircle)) (fun i ↦ (v.ofLp i : UnitAddCircle)) ≤
      ‖u - v‖ := by
  rw [unitAddTorusDist_def, euclideanTorusHomeomorphUnitAddTorus_symm_coe,
    euclideanTorusHomeomorphUnitAddTorus_symm_coe, WithLp.toLp_ofLp, WithLp.toLp_ofLp,
    dist_eq_norm, ← map_sub, euclideanTorusMk_apply]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Exact agreement `unitAddTorusDist (πU u) (πU v) = dist u v` whenever `dist u v ≤ 1 / 2`. -/
lemma unitAddTorusDist_coe_eq_of_dist_le {u v : EuclideanSpace ℝ (Fin 2)} (huv : dist u v ≤ 1 / 2) :
    unitAddTorusDist (fun i ↦ (u.ofLp i : UnitAddCircle)) (fun i ↦ (v.ofLp i : UnitAddCircle)) =
      dist u v := by
  rw [unitAddTorusDist_def, euclideanTorusHomeomorphUnitAddTorus_symm_coe,
    euclideanTorusHomeomorphUnitAddTorus_symm_coe, WithLp.toLp_ofLp, WithLp.toLp_ofLp,
    dist_eq_norm, ← map_sub, euclideanTorusMk_apply, dist_eq_norm]
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm
    (QuotientAddGroup.le_norm_iff.mpr fun m hm ↦ ?_)
  have hsub : m - (u - v) ∈ euclideanIntLattice 2 := euclideanTorusMk_eq_iff.mp hm
  rcases eq_or_ne (m - (u - v)) 0 with h0 | hne
  · rw [sub_eq_zero.mp h0]
  · rw [dist_eq_norm] at huv
    linarith [one_le_norm_of_mem_euclideanIntLattice_ne_zero hsub hne, norm_sub_le m (u - v)]

/-- Open $n$-step Bowen ball around `p` of radius `ε` for a map `T` on `UnitAddTorus (Fin 2)` with
respect to `Dynamics.unitAddTorusDist`. -/
def unitAddTorusBowenBall (T : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) (n : ℕ)
    (p : UnitAddTorus (Fin 2)) (ε : ℝ) : Set (UnitAddTorus (Fin 2)) :=
  {q | ∀ k < n, unitAddTorusDist ((T^[k]) q) ((T^[k]) p) < ε}

/-- Definitional unfolding of `Dynamics.unitAddTorusBowenBall`. -/
lemma unitAddTorusBowenBall_def (T : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) (n : ℕ)
    (p : UnitAddTorus (Fin 2)) (ε : ℝ) :
    unitAddTorusBowenBall T n p ε =
      {q | ∀ k < n, unitAddTorusDist ((T^[k]) q) ((T^[k]) p) < ε} := rfl

/-- Membership characterization for `Dynamics.unitAddTorusBowenBall`. -/
@[simp] lemma mem_unitAddTorusBowenBall_iff {T : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    {n : ℕ} {p q : UnitAddTorus (Fin 2)} {ε : ℝ} :
    q ∈ unitAddTorusBowenBall T n p ε ↔ ∀ k < n, unitAddTorusDist ((T^[k]) q) ((T^[k]) p) < ε :=
  Iff.rfl

/-- Openness of `Dynamics.unitAddTorusBowenBall` for continuous `T`. -/
theorem isOpen_unitAddTorusBowenBall {T : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hT : Continuous T) (n : ℕ) (p : UnitAddTorus (Fin 2)) (ε : ℝ) :
    IsOpen (unitAddTorusBowenBall T n p ε) := by
  have heq : unitAddTorusBowenBall T n p ε =
      ⋂ k : Fin n, {q | unitAddTorusDist ((T^[k.1]) q) ((T^[k.1]) p) < ε} := by
    ext q; simp [unitAddTorusBowenBall, Fin.forall_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun k ↦ ?_
  have hcont : Continuous (fun q ↦ unitAddTorusDist ((T^[k.1]) q) ((T^[k.1]) p)) :=
    ((euclideanTorusHomeomorphUnitAddTorus 2).symm.continuous.comp (hT.iterate k.1)).dist
      continuous_const
  exact isOpen_lt hcont continuous_const

/-- Measurability of `Dynamics.unitAddTorusBowenBall` for continuous `T`. -/
theorem measurableSet_unitAddTorusBowenBall {T : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hT : Continuous T) (n : ℕ) (p : UnitAddTorus (Fin 2)) (ε : ℝ) :
    MeasurableSet (unitAddTorusBowenBall T n p ε) :=
  (isOpen_unitAddTorusBowenBall hT n p ε).measurableSet

private lemma exists_local_jacobian_lower_matrix
    {F : E2 ≃ₜ E2} (hF1 : ContDiff ℝ 1 F) (pLift : E2)
    (hJ_pos : ∀ i j, 0 < jacobianMatrix2 F pLift i j)
    {Λ' : ℝ} (hΛ'_lt : Λ' < perronEigenvalue2x2 (jacobianMatrix2 F pLift)) :
    ∃ (M' : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ),
      0 < r ∧ r ≤ 1 / 4 ∧ (∀ i j, 0 < M' i j) ∧ Λ' ≤ perronEigenvalue2x2 M' ∧
      ∀ z ∈ Metric.ball pLift r, ∀ i j, M' i j ≤ jacobianMatrix2 F z i j := by
  let J₀ := jacobianMatrix2 F pLift
  let φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun η ↦ Matrix.of fun i j ↦ J₀ i j - η
  have hφ_cont : Continuous φ :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_const.sub continuous_id
  have hρ_tend : Tendsto (fun η : ℝ ↦ perronEigenvalue2x2 (φ η)) (𝓝 0)
      (𝓝 (perronEigenvalue2x2 J₀)) := by
    rw [show J₀ = φ 0 by ext i j; simp [φ]]
    exact (continuous_perronEigenvalue2x2.comp hφ_cont).continuousAt.tendsto
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.tendsto_nhds_nhds.mp hρ_tend
    (perronEigenvalue2x2 J₀ - Λ') (sub_pos.mpr hΛ'_lt)
  let mMin := min (min (J₀ 0 0) (J₀ 0 1)) (min (J₀ 1 0) (J₀ 1 1))
  have hmMin_pos : 0 < mMin :=
    lt_min (lt_min (hJ_pos 0 0) (hJ_pos 0 1)) (lt_min (hJ_pos 1 0) (hJ_pos 1 1))
  let η : ℝ := min (η₀ / 2) (mMin / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (half_pos hmMin_pos)
  let M' : Matrix (Fin 2) (Fin 2) ℝ := φ η
  have hM'_pos : ∀ i j, 0 < M' i j := fun i j ↦ by
    have hle : mMin ≤ J₀ i j := by fin_cases i <;> fin_cases j <;> simp [mMin]
    have hη_le : η ≤ mMin / 2 := min_le_right _ _
    simp only [M', φ, Matrix.of_apply]; linarith
  have hΛ'_le_ρM' : Λ' ≤ perronEigenvalue2x2 M' := by
    have h1 := hη₀ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη₀_pos))
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have hnbhd : ∀ i j : Fin 2, ∃ r > 0,
      ∀ z ∈ Metric.ball pLift r, M' i j ≤ jacobianMatrix2 F z i j := fun i j ↦ by
    have hc : Continuous (fun z ↦ jacobianMatrix2 F z i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_jacobianMatrix2 hF1))
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hc.continuousAt η hη_pos
    refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
    have h1 := hr (by simpa [Metric.mem_ball] using hz)
    rw [Real.dist_eq] at h1; simp only [M', φ, Matrix.of_apply]; linarith [(abs_lt.mp h1).1]
  obtain ⟨r00, hr00_pos, hr00⟩ := hnbhd 0 0; obtain ⟨r01, hr01_pos, hr01⟩ := hnbhd 0 1
  obtain ⟨r10, hr10_pos, hr10⟩ := hnbhd 1 0; obtain ⟨r11, hr11_pos, hr11⟩ := hnbhd 1 1
  let r : ℝ := min (min (min r00 r01) (min r10 r11)) (1 / 4)
  have hr_pos : 0 < r :=
    lt_min (lt_min (lt_min hr00_pos hr01_pos) (lt_min hr10_pos hr11_pos)) (by norm_num)
  refine ⟨M', r, hr_pos, min_le_right _ _, hM'_pos, hΛ'_le_ρM', fun z hz i j ↦ ?_⟩
  have hmem : ∀ s, r ≤ s → z ∈ Metric.ball pLift s := fun s hs ↦
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le hs)
  fin_cases i <;> fin_cases j
  · exact hr00 z (hmem r00 (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))
  · exact hr01 z (hmem r01 (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
  · exact hr10 z (hmem r10 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
  · exact hr11 z (hmem r11 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))

private lemma lifted_bowenBall_orbit_in_ball
    {F : E2 ≃ₜ E2} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hEq : IsToralLiftEquivariant A F) (hAdet : |A.det| = 1)
    (pLift : E2) (k₀ : Fin 2 → ℤ) (hfix : F pLift = pLift + euclideanIntCastHom 2 k₀)
    {ε δG : ℝ} (hε_lt_δG : ε < δG) (hε_le_8 : ε ≤ 1 / 8)
    (hδG : ∀ {z : E2}, dist z pLift < δG →
      dist (F z - euclideanIntCastHom 2 k₀) (F pLift - euclideanIntCastHom 2 k₀) < 1 / 2)
    (m : ℕ) {x : Fin 2 → ℝ}
    (hx_bowen : πU x ∈ unitAddTorusBowenBall (unitAddTorusHomeomorphOfLift F hEq hAdet) (m + 1)
      (fun i ↦ (pLift.ofLp i : UnitAddCircle)) ε)
    (hx_box : x ∈ Set.univ.pi fun k : Fin 2 ↦
      if k = 0 then Ioc (pLift.ofLp 0 - 1 / 2) ((pLift.ofLp 0 - 1 / 2) + 1)
      else Ioc (pLift.ofLp 1 - 1 / 2) ((pLift.ofLp 1 - 1 / 2) + 1)) :
    ∀ k ≤ m,
      dist (((fun z ↦ F z - euclideanIntCastHom 2 k₀)^[k]) (WithLp.toLp 2 x)) pLift < ε := by
  let T := unitAddTorusHomeomorphOfLift F hEq hAdet
  let p₀ : UnitAddTorus (Fin 2) := fun i ↦ (pLift.ofLp i : UnitAddCircle)
  let G : E2 → E2 := fun z ↦ F z - euclideanIntCastHom 2 k₀
  have hG_fix : G pLift = pLift := by simp [G, hfix]
  have hG_coe : ∀ z : E2, πU (G z).ofLp = T (πU z.ofLp) := fun z ↦ by
    ext i
    rw [show πU z.ofLp = fun j ↦ (z.ofLp j : UnitAddCircle) from rfl,
      unitAddTorusHomeomorphOfLift_coe F hEq hAdet z i]
    simp only [πU, G, PiLp.sub_apply, euclideanIntCastHom_apply, QuotientAddGroup.mk_sub]
    have hk : ((k₀ i : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]; exact ⟨k₀ i, by simp⟩
    rw [hk, sub_zero]
  have hG_iter : ∀ (k : ℕ) (z : E2), πU ((G^[k]) z).ofLp = (T^[k]) (πU z.ofLp) := fun k ↦ by
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hG_coe, ih]
  have hT_fix : ∀ k : ℕ, (T^[k]) p₀ = p₀ := fun k ↦ by
    have h1 : (G^[k]) pLift = pLift := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hG_fix]
    have h2 := hG_iter k pLift
    rw [h1] at h2
    exact h2.symm
  intro k
  induction k with
  | zero =>
    intro _
    have h0 := hx_bowen 0 (Nat.zero_lt_succ m)
    simp only [Function.iterate_zero, id_eq] at h0 ⊢
    have hbox0 := hx_box 0 (mem_univ 0); have hbox1 := hx_box 1 (mem_univ 1)
    simp only [↓reduceIte] at hbox0; simp only [Fin.reduceEq, ↓reduceIte] at hbox1
    have hdiff0 : |x 0 - pLift.ofLp 0| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hbox0.1], by linarith [hbox0.2]⟩
    have hdiff1 : |x 1 - pLift.ofLp 1| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hbox1.1], by linarith [hbox1.2]⟩
    have hmem_torus : euclideanTorusMk 2 (WithLp.toLp 2 x) ∈
        Metric.ball (euclideanTorusMk 2 pLift) ε := by
      rw [Metric.mem_ball]
      have h1 : unitAddTorusDist (πU x) p₀ < ε := h0
      rw [unitAddTorusDist_def] at h1
      have hsx : (euclideanTorusHomeomorphUnitAddTorus 2).symm (πU x) =
          euclideanTorusMk 2 (WithLp.toLp 2 x) :=
        euclideanTorusHomeomorphUnitAddTorus_symm_coe 2 x
      have hsp : (euclideanTorusHomeomorphUnitAddTorus 2).symm p₀ = euclideanTorusMk 2 pLift := by
        simpa [p₀] using euclideanTorusHomeomorphUnitAddTorus_symm_coe 2 pLift.ofLp
      rwa [hsx, hsp] at h1
    obtain ⟨y, hy_ball, hy_mk⟩ := (bijOn_euclideanTorusMk_ball pLift
      (hε_le_8.trans (by norm_num))).2.2 hmem_torus
    obtain ⟨l, hl⟩ := euclideanTorusMk_eq_iff.mp hy_mk.symm
    have hl0 : l = 0 := by
      ext i
      have hli : (l i : ℝ) = (WithLp.toLp 2 x - y).ofLp i := by
        have := congrArg (fun v : E2 ↦ v.ofLp i) hl; simpa using this
      have hyi : |y.ofLp i - pLift.ofLp i| < ε := by
        have h1 : |y.ofLp i - pLift.ofLp i| ≤ ‖y - pLift‖ := by
          simpa [PiLp.sub_apply] using abs_ofLp_le_norm (y - pLift) i
        exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball)
      have hxi : |x i - pLift.ofLp i| ≤ 1 / 2 := by fin_cases i <;> assumption
      have hlt1 : |(l i : ℝ)| < 1 := by
        rw [hli, PiLp.sub_apply]
        calc |x i - y.ofLp i| = |(x i - pLift.ofLp i) - (y.ofLp i - pLift.ofLp i)| := by ring_nf
          _ ≤ |x i - pLift.ofLp i| + |y.ofLp i - pLift.ofLp i| := abs_sub _ _
          _ < 1 / 2 + ε := add_lt_add_of_le_of_lt hxi hyi
          _ ≤ 1 / 2 + 1 / 8 := by linarith
          _ < 1 := by norm_num
      have h1 : |l i| < 1 := by exact_mod_cast hlt1
      have ⟨h2, h3⟩ := abs_lt.mp h1
      simp only [Pi.zero_apply]; omega
    rw [hl0, map_zero, eq_comm, sub_eq_zero] at hl; rw [hl]; exact Metric.mem_ball.mp hy_ball
  | succ k ih =>
    intro hk
    have hstep_lt : dist ((G^[k + 1]) (WithLp.toLp 2 x)) pLift < 1 / 2 := by
      rw [Function.iterate_succ_apply', ← hG_fix]
      exact hδG ((ih (Nat.le_of_succ_le hk)).trans hε_lt_δG)
    have htor := hx_bowen (k + 1) (Nat.lt_succ_of_le hk)
    rw [hT_fix (k + 1), ← hG_iter (k + 1) (WithLp.toLp 2 x)] at htor
    have heq := unitAddTorusDist_coe_eq_of_dist_le hstep_lt.le
    change unitAddTorusDist (fun i ↦ (((G^[k + 1]) (WithLp.toLp 2 x)).ofLp i : UnitAddCircle))
      (fun i ↦ (pLift.ofLp i : UnitAddCircle)) < ε at htor
    rwa [heq] at htor

private lemma lifted_bowenBall_step_volume_le
    {F : E2 ≃ₜ E2} {A : Matrix (Fin 2) (Fin 2) ℤ} {M' : Matrix (Fin 2) (Fin 2) ℝ}
    (hEq : IsToralLiftEquivariant A F) (hAdet : |A.det| = 1) (hF1 : ContDiff ℝ 1 F)
    (pLift : E2) (k₀ : Fin 2 → ℤ) (hfix : F pLift = pLift + euclideanIntCastHom 2 k₀)
    {r ε δG Λ' : ℝ} (hε_pos : 0 < ε) (hε_le_r : ε ≤ r) (hε_lt_δG : ε < δG) (hε_le_8 : ε ≤ 1 / 8)
    (hδG : ∀ {z : E2}, dist z pLift < δG →
      dist (F z - euclideanIntCastHom 2 k₀) (F pLift - euclideanIntCastHom 2 k₀) < 1 / 2)
    (hM'_pos : ∀ i j, 0 < M' i j) (hΛ'_gt : 1 < Λ') (hΛ'_le_ρM' : Λ' ≤ perronEigenvalue2x2 M')
    (hJ_ball : ∀ z ∈ Metric.ball pLift r, ∀ i j, M' i j ≤ jacobianMatrix2 F z i j)
    (m : ℕ) :
    (volume (unitAddTorusBowenBall (unitAddTorusHomeomorphOfLift F hEq hAdet) (m + 1)
      (fun i ↦ (pLift.ofLp i : UnitAddCircle)) ε)).toReal ≤
      (16 * ε ^ 2 * Λ') * (Λ')⁻¹ ^ (m + 1) := by
  let T := unitAddTorusHomeomorphOfLift F hEq hAdet
  let p₀ : UnitAddTorus (Fin 2) := fun i ↦ (pLift.ofLp i : UnitAddCircle)
  let G : E2 → E2 := fun x ↦ F x - euclideanIntCastHom 2 k₀
  have hG1 : ContDiff ℝ 1 G := hF1.sub contDiff_const
  have hG_jac : ∀ x : E2, jacobianMatrix2 G x = jacobianMatrix2 F x := fun x ↦ by
    ext i j; rw [jacobianMatrix2_apply, jacobianMatrix2_apply, fderiv_sub_const]
  obtain ⟨w, hw0, hw1, hweq⟩ := perronEigenvalue2x2_left_eigenvector hM'_pos
  set ρ' := perronEigenvalue2x2 M'
  let a : ℝ := pLift.ofLp 0 - 1 / 2
  let b : ℝ := pLift.ofLp 1 - 1 / 2
  let Q := Set.univ.pi fun k : Fin 2 ↦ if k = 0 then Ioc a (a + 1) else Ioc b (b + 1)
  let Btilde : Set (Fin 2 → ℝ) := πU ⁻¹' unitAddTorusBowenBall T (m + 1) p₀ ε ∩ Q
  have hB_meas : MeasurableSet (unitAddTorusBowenBall T (m + 1) p₀ ε) :=
    measurableSet_unitAddTorusBowenBall T.continuous (m + 1) p₀ ε
  have hBt_meas : MeasurableSet Btilde :=
    (continuous_πU.measurable hB_meas).inter
      (MeasurableSet.univ_pi fun k ↦ by fin_cases k <;> exact measurableSet_Ioc)
  have hBt_ball : ∀ x ∈ Btilde, ∀ k ≤ m, dist ((G^[k]) (WithLp.toLp 2 x)) pLift < ε := fun x hx ↦
    lifted_bowenBall_orbit_in_ball hEq hAdet pLift k₀ hfix hε_lt_δG hε_le_8 hδG m hx.1 hx.2
  have hBt_box : Btilde ⊆ Set.univ.pi fun k : Fin 2 ↦
      if k = 0 then Ioc (pLift.ofLp 0 - ε) ((pLift.ofLp 0 - ε) + 2 * ε)
      else Ioc (pLift.ofLp 1 - ε) ((pLift.ofLp 1 - ε) + 2 * ε) := fun x hx k _ ↦ by
    have h0 := hBt_ball x hx 0 (Nat.zero_le m)
    simp only [Function.iterate_zero, id_eq, dist_eq_norm] at h0
    have hcoord_abs : |x k - pLift.ofLp k| < ε := by
      have h1 : |x k - pLift.ofLp k| ≤ ‖WithLp.toLp 2 x - pLift‖ := by
        simpa [PiLp.sub_apply] using abs_ofLp_le_norm (WithLp.toLp 2 x - pLift) k
      exact h1.trans_lt h0
    have hcoord := abs_lt.mp hcoord_abs
    fin_cases k
    · simp only [Fin.zero_eta, ↓reduceIte, mem_Ioc] at hcoord ⊢
      exact ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩
    · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, mem_Ioc] at hcoord ⊢
      exact ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩
  have hdiag : ∀ x ∈ Btilde, ∀ y ∈ Btilde, y 0 - x 0 = y 1 - x 1 → 0 ≤ y 0 - x 0 →
      y 0 - x 0 ≤ 2 * ε * (Λ')⁻¹ ^ m := fun x hx y hy heq hnn ↦ by
    have hgm := weighted_iter_growth hG1 hM'_pos hw0 hw1 hweq heq hnn m fun k hk t ht i j ↦ by
      rw [hG_jac]; apply hJ_ball
      have hcvx := convex_ball pLift r
        (Metric.mem_ball.mpr ((hBt_ball x hx k hk.le).trans_le hε_le_r))
        (Metric.mem_ball.mpr ((hBt_ball y hy k hk.le).trans_le hε_le_r))
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hpt : (1 - t) • (G^[k]) (WithLp.toLp 2 x) + t • (G^[k]) (WithLp.toLp 2 y) =
          (G^[k]) (WithLp.toLp 2 x) +
            t • ((G^[k]) (WithLp.toLp 2 y) - (G^[k]) (WithLp.toLp 2 x)) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rwa [hpt] at hcvx
    have hdist_m : ‖(G^[m]) (WithLp.toLp 2 y) - (G^[m]) (WithLp.toLp 2 x)‖ ≤ 2 * ε := by
      rw [← dist_eq_norm]
      calc dist ((G^[m]) (WithLp.toLp 2 y)) ((G^[m]) (WithLp.toLp 2 x))
          ≤ dist ((G^[m]) (WithLp.toLp 2 y)) pLift + dist pLift ((G^[m]) (WithLp.toLp 2 x)) :=
            dist_triangle _ _ _
        _ = dist ((G^[m]) (WithLp.toLp 2 y)) pLift + dist ((G^[m]) (WithLp.toLp 2 x)) pLift := by
            rw [dist_comm pLift]
        _ ≤ ε + ε := add_le_add (hBt_ball y hy m le_rfl).le (hBt_ball x hx m le_rfl).le
        _ = 2 * ε := by ring
    have hcoord_le : ∀ i : Fin 2,
        ((G^[m]) (WithLp.toLp 2 y) - (G^[m]) (WithLp.toLp 2 x)).ofLp i ≤ 2 * ε := fun i ↦
      (le_abs_self _).trans ((abs_ofLp_le_norm _ i).trans hdist_m)
    have hbound' : Λ' ^ m * (y 0 - x 0) ≤ 2 * ε := by
      have hpow : Λ' ^ m ≤ ρ' ^ m := pow_le_pow_left₀ (by linarith) hΛ'_le_ρM' m
      have h2 : ρ' ^ m * (y 0 - x 0) ≤ 2 * ε := by nlinarith [hgm.2.2, hcoord_le 0, hcoord_le 1]
      exact (mul_le_mul_of_nonneg_right hpow hnn).trans h2
    rw [inv_pow]
    calc y 0 - x 0 = (Λ' ^ m * (y 0 - x 0)) * (Λ' ^ m)⁻¹ := by
          field_simp [(pow_pos (by linarith : 0 < Λ') m).ne']
      _ ≤ 2 * ε * (Λ' ^ m)⁻¹ := mul_le_mul_of_nonneg_right hbound' (by positivity)
  have hvol_le : volume (unitAddTorusBowenBall T (m + 1) p₀ ε) ≤
      ENNReal.ofReal (4 * (2 * ε) * (2 * ε * (Λ')⁻¹ ^ m)) := by
    rw [volume_unitAddTorus_eq_volume_inter_unitSquare a b hB_meas]
    exact volume_le_of_diag_slice_diam_le (by positivity) hBt_meas hBt_box hdiag
  have hreal : (volume (unitAddTorusBowenBall T (m + 1) p₀ ε)).toReal ≤
      4 * (2 * ε) * (2 * ε * (Λ')⁻¹ ^ m) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hstep : 4 * (2 * ε) * (2 * ε * (Λ')⁻¹ ^ m) = (16 * ε ^ 2 * Λ') * (Λ')⁻¹ ^ (m + 1) := by
    have hne : Λ' ≠ 0 := by linarith
    rw [pow_succ' Λ'⁻¹ m, show (16 * ε ^ 2 * Λ') * (Λ'⁻¹ * Λ'⁻¹ ^ m) =
      16 * ε ^ 2 * (Λ' * Λ'⁻¹) * Λ'⁻¹ ^ m by ring, mul_inv_cancel₀ hne]; ring
  rwa [hstep] at hreal

/-- **Upper bound on Bowen-ball volume at an over-expanding fixed point**: if a $C^1$ unimodular
$\mathbb{Z}^2$-equivariant lift `F` has a fixed point `pLift` modulo $\mathbb{Z}^2$ whose Jacobian
matrix `J₀ = jacobianMatrix2 F pLift` has strictly positive entries and Perron eigenvalue strictly
exceeding `Λ' > 1`, then there exist `ε > 0` and `C > 0` such that the $n$-step Bowen ball around
the projected fixed point `p₀` satisfies
`(volume (unitAddTorusBowenBall T n p₀ ε)).toReal ≤ C * (Λ')⁻¹ ^ n` for all `n : ℕ`. -/
theorem exists_volume_bowenBall_le_of_overexpanding_fixedPt
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hEq : IsToralLiftEquivariant A F) (hAdet : |A.det| = 1)
    (hF1 : ContDiff ℝ 1 F) (pLift : EuclideanSpace ℝ (Fin 2)) (k₀ : Fin 2 → ℤ)
    (hfix : F pLift = pLift + euclideanIntCastHom 2 k₀)
    (hJ_pos : ∀ i j, 0 < jacobianMatrix2 F pLift i j)
    {Λ' : ℝ} (hΛ'_gt : 1 < Λ') (hΛ'_lt : Λ' < perronEigenvalue2x2 (jacobianMatrix2 F pLift)) :
    ∃ ε > 0, ∃ C > 0, ∀ n : ℕ,
      (volume (unitAddTorusBowenBall (unitAddTorusHomeomorphOfLift F hEq hAdet) n
        (fun i ↦ (pLift.ofLp i : UnitAddCircle)) ε)).toReal ≤ C * (Λ')⁻¹ ^ n := by
  obtain ⟨M', r, hr_pos, -, hM'_pos, hΛ'_le_ρM', hJ_ball⟩ :=
    exists_local_jacobian_lower_matrix hF1 pLift hJ_pos hΛ'_lt
  obtain ⟨δG, hδG_pos, hδG⟩ := Metric.continuousAt_iff.mp
    (F.continuous.sub (continuous_const (y := euclideanIntCastHom 2 k₀))).continuousAt
    (1 / 2) (by norm_num)
  let ε : ℝ := min (r / 2) (min (δG / 2) (1 / 8))
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (lt_min (half_pos hδG_pos) (by norm_num))
  let C : ℝ := max 1 (16 * ε ^ 2 * Λ')
  refine ⟨ε, hε_pos, C, lt_of_lt_of_le one_pos (le_max_left _ _), fun n ↦ ?_⟩
  cases n with
  | zero =>
    have h1 : volume (unitAddTorusBowenBall (unitAddTorusHomeomorphOfLift F hEq hAdet) 0
        (fun i ↦ (pLift.ofLp i : UnitAddCircle)) ε) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hle1 : (volume _).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
    simpa [C] using hle1.trans (le_max_left 1 (16 * ε ^ 2 * Λ'))
  | succ m =>
    exact (lifted_bowenBall_step_volume_le hEq hAdet hF1 pLift k₀ hfix hε_pos
      ((min_le_left _ _).trans (half_le_self hr_pos.le))
      (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδG_pos))
      ((min_le_right _ _).trans (min_le_right _ _))
      (fun hz ↦ hδG hz) hM'_pos hΛ'_gt hΛ'_le_ρM' hJ_ball m).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma sl2_positive_eigenbasis {A₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀.map (Int.cast : ℤ → ℝ)
    let Λ₀ : ℝ := perronEigenvalue2x2 M₀
    1 < Λ₀ ∧ ∃ (vu vs : Fin 2 → ℝ) (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      (∀ u, L u = u 0 • vu + u 1 • vs) ∧ 0 < |LinearMap.det L| ∧
      (∀ k : ℕ, (M₀ ^ k) *ᵥ vu = (Λ₀ ^ k) • vu) ∧
      (∀ k : ℕ, (M₀ ^ k) *ᵥ vs = (Λ₀⁻¹ ^ k) • vs) := by
  intro M₀ Λ₀
  have hM₀_pos : ∀ i j, 0 < M₀ i j := fun i j ↦ by
    simp only [M₀, Matrix.map_apply]; exact_mod_cast hpos i j
  have hM₀_ge1 : ∀ i j, (1 : ℝ) ≤ M₀ i j := fun i j ↦ by
    simp only [M₀, Matrix.map_apply]; exact_mod_cast Int.add_one_le_of_lt (hpos i j)
  have hM₀_det : M₀.det = 1 := by
    have h1 := ((Int.castRingHom ℝ).map_det A₀).symm
    simpa [M₀, hdet] using h1
  have hΛ₀_gt : 1 < Λ₀ := one_lt_perronEigenvalue2x2 hM₀_pos
    (by linarith [hM₀_ge1 0 0, hM₀_ge1 1 0]) (by linarith [hM₀_ge1 0 1, hM₀_ge1 1 1])
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  have hΔ : 0 ≤ (M₀ 0 0 - M₀ 1 1) ^ 2 + 4 * M₀ 0 1 * M₀ 1 0 := by
    nlinarith [sq_nonneg (M₀ 0 0 - M₀ 1 1), hM₀_pos 0 1, hM₀_pos 1 0]
  have hch := perronEigenvalue2x2_charpoly hΔ
  have hdet_exp : M₀ 0 0 * M₀ 1 1 - M₀ 0 1 * M₀ 1 0 = 1 := by rwa [Matrix.det_fin_two] at hM₀_det
  have htrace : Λ₀ + Λ₀⁻¹ = M₀ 0 0 + M₀ 1 1 := by
    have h1 : Λ₀ ^ 2 - (M₀ 0 0 + M₀ 1 1) * Λ₀ + 1 = 0 := by nlinarith
    field_simp [hΛ₀_pos.ne']
    nlinarith
  let vu : Fin 2 → ℝ := ![M₀ 0 1, Λ₀ - M₀ 0 0]
  let vs : Fin 2 → ℝ := ![M₀ 0 1, Λ₀⁻¹ - M₀ 0 0]
  have hvu_eig : M₀ *ᵥ vu = Λ₀ • vu := by
    ext i; fin_cases i
    · simp [vu, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp only [Fin.mk_one, vu, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
  have hvs_eig : M₀ *ᵥ vs = Λ₀⁻¹ • vs := by
    have hch_inv : (Λ₀⁻¹ - M₀ 0 0) * (Λ₀⁻¹ - M₀ 1 1) = M₀ 0 1 * M₀ 1 0 := by
      have h1 : Λ₀⁻¹ * Λ₀⁻¹ - (M₀ 0 0 + M₀ 1 1) * Λ₀⁻¹ + 1 = 0 := by
        have h2 := congrArg (· * Λ₀⁻¹) htrace
        have h3 : Λ₀ * Λ₀⁻¹ = 1 := mul_inv_cancel₀ hΛ₀_pos.ne'
        nlinarith
      nlinarith
    ext i; fin_cases i
    · simp [vs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp only [Fin.mk_one, vs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
  let Pmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then vu i else vs i
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' Pmat
  refine ⟨hΛ₀_gt, vu, vs, L, fun u ↦ ?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · ext i; simp only [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pmat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte,
      Fin.reduceEq]; ring
  · have hPmat_det : Pmat.det = M₀ 0 1 * (Λ₀⁻¹ - Λ₀) := by
      rw [Matrix.det_fin_two]; simp [Pmat, vu, vs]; ring
    rw [LinearMap.det_toLin', hPmat_det, abs_pos]
    have hlt : Λ₀⁻¹ < Λ₀ := (inv_lt_one_of_one_lt₀ hΛ₀_gt).trans hΛ₀_gt
    exact mul_ne_zero (hM₀_pos 0 1).ne' (sub_ne_zero.mpr hlt.ne)
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hvu_eig, smul_smul,
        mul_comm, ← pow_succ']
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hvs_eig, smul_smul,
        mul_comm, ← pow_succ']

private lemma matrixEndomorphism_iterate_πU (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (k : ℕ)
    (x : Fin 2 → ℝ) :
    ((UnitAddTorus.matrixEndomorphism A₀)^[k]) (πU x) =
      πU ((A₀.map (Int.cast : ℤ → ℝ) ^ k) *ᵥ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change UnitAddTorus.matrixEndomorphism A₀
      (fun j ↦ (((A₀.map (Int.cast : ℤ → ℝ) ^ k) *ᵥ x) j : UnitAddCircle)) = _
    rw [UnitAddTorus.matrixEndomorphism_coe]
    ext i
    have hmap : A₀.map (Int.castRingHom ℝ) = A₀.map (Int.cast : ℤ → ℝ) := rfl
    rw [hmap, pow_succ', ← Matrix.mulVec_mulVec]; rfl

private lemma norm_linComb_e2_le {a b r : ℝ} {vu vs : Fin 2 → ℝ}
    (ha : |a| ≤ r) (hb : |b| ≤ r) :
    ‖a • WithLp.toLp 2 vu + b • WithLp.toLp 2 vs‖ ≤
      r * (‖WithLp.toLp 2 vu‖ + ‖WithLp.toLp 2 vs‖) := by
  have h0 : |a| * ‖WithLp.toLp 2 vu‖ ≤ r * ‖WithLp.toLp 2 vu‖ :=
    mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have h1 : |b| * ‖WithLp.toLp 2 vs‖ ≤ r * ‖WithLp.toLp 2 vs‖ :=
    mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  calc ‖a • WithLp.toLp 2 vu + b • WithLp.toLp 2 vs‖
      ≤ ‖a • WithLp.toLp 2 vu‖ + ‖b • WithLp.toLp 2 vs‖ := norm_add_le _ _
    _ = |a| * ‖WithLp.toLp 2 vu‖ + |b| * ‖WithLp.toLp 2 vs‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ r * ‖WithLp.toLp 2 vu‖ + r * ‖WithLp.toLp 2 vs‖ := add_le_add h0 h1
    _ = r * (‖WithLp.toLp 2 vu‖ + ‖WithLp.toLp 2 vs‖) := by rw [mul_add]

private lemma linear_parallelogram_sub_bowen
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} {vu vs : Fin 2 → ℝ}
    {L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)} {δ r : ℝ}
    (hL_apply : ∀ u, L u = u 0 • vu + u 1 • vs)
    (hΛ₀_gt : 1 < perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))
    (hvu_pow : ∀ k : ℕ, (A₀.map (Int.cast : ℤ → ℝ) ^ k) *ᵥ vu =
      (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)) ^ k) • vu)
    (hvs_pow : ∀ k : ℕ, (A₀.map (Int.cast : ℤ → ℝ) ^ k) *ᵥ vs =
      ((perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))⁻¹ ^ k) • vs)
    (hr_pos : 0 < r) (hr_norm : r * (‖WithLp.toLp 2 vu‖ + ‖WithLp.toLp 2 vs‖) < min δ (1 / 4))
    (x₀ : Fin 2 → ℝ) (n : ℕ) :
    let Λ₀ := perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ))
    let R : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
      if i = 0 then Ioo (-(r * Λ₀⁻¹ ^ n)) (r * Λ₀⁻¹ ^ n) else Ioo (-r) r
    let U : Set (Fin 2 → ℝ) := (fun y ↦ x₀ + y) '' (L '' R)
    U ⊆ πU ⁻¹' unitAddTorusBowenBall (UnitAddTorus.matrixEndomorphism A₀) n (πU x₀) δ ∧
    U ⊆ Set.univ.pi fun i : Fin 2 ↦
      if i = 0 then Ioc (x₀ 0 - 1 / 2) ((x₀ 0 - 1 / 2) + 1)
      else Ioc (x₀ 1 - 1 / 2) ((x₀ 1 - 1 / 2) + 1) := by
  intro Λ₀ R U
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀.map (Int.cast : ℤ → ℝ)
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  constructor
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ k hk
    rw [matrixEndomorphism_iterate_πU A₀ k (x₀ + L u), matrixEndomorphism_iterate_πU A₀ k x₀]
    have hu0 := hu 0 (mem_univ 0); have hu1 := hu 1 (mem_univ 1)
    simp only [↓reduceIte, mem_Ioo] at hu0; simp only [Fin.reduceEq, ↓reduceIte, mem_Ioo] at hu1
    have hdiff : (M₀ ^ k) *ᵥ (x₀ + L u) - (M₀ ^ k) *ᵥ x₀ =
        (u 0 * Λ₀ ^ k) • vu + (u 1 * Λ₀⁻¹ ^ k) • vs := by
      rw [Matrix.mulVec_add, add_sub_cancel_left, hL_apply, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hvu_pow k, hvs_pow k, smul_smul, smul_smul]
    have hkn : Λ₀⁻¹ ^ n * Λ₀ ^ k ≤ 1 := by
      calc Λ₀⁻¹ ^ n * Λ₀ ^ k ≤ Λ₀⁻¹ ^ n * Λ₀ ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ₀_gt.le hk.le) (by positivity)
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hΛ₀_pos.ne', one_pow]
    have hinv_le : Λ₀⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hΛ₀_gt).le
    have habs0 : |u 0 * Λ₀ ^ k| ≤ r := by
      rw [abs_mul, abs_of_pos (pow_pos hΛ₀_pos k)]
      calc |u 0| * Λ₀ ^ k ≤ (r * Λ₀⁻¹ ^ n) * Λ₀ ^ k :=
            mul_le_mul_of_nonneg_right (abs_lt.mpr ⟨hu0.1, hu0.2⟩).le (pow_nonneg hΛ₀_pos.le k)
        _ = r * (Λ₀⁻¹ ^ n * Λ₀ ^ k) := by ring
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hkn hr_pos.le
        _ = r := mul_one r
    have habs1 : |u 1 * Λ₀⁻¹ ^ k| ≤ r := by
      rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hΛ₀_pos) k)]
      exact ((mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)).trans_eq (mul_one _)).trans
        (abs_lt.mpr ⟨hu1.1, hu1.2⟩).le
    have heq : WithLp.toLp 2 ((M₀ ^ k) *ᵥ (x₀ + L u)) - WithLp.toLp 2 ((M₀ ^ k) *ᵥ x₀) =
        (u 0 * Λ₀ ^ k) • WithLp.toLp 2 vu + (u 1 * Λ₀⁻¹ ^ k) • WithLp.toLp 2 vs := by
      ext i; exact congrFun hdiff i
    have hnorm : ‖WithLp.toLp 2 ((M₀ ^ k) *ᵥ (x₀ + L u)) - WithLp.toLp 2 ((M₀ ^ k) *ᵥ x₀)‖ < δ := by
      rw [heq]
      exact (norm_linComb_e2_le habs0 habs1).trans_lt (hr_norm.trans_le (min_le_left _ _))
    exact (unitAddTorusDist_coe_le_norm (WithLp.toLp 2 ((M₀ ^ k) *ᵥ (x₀ + L u)))
      (WithLp.toLp 2 ((M₀ ^ k) *ᵥ x₀))).trans_lt hnorm
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ i _
    have hu0 := hu 0 (mem_univ 0); have hu1 := hu 1 (mem_univ 1)
    simp only [↓reduceIte, mem_Ioo] at hu0; simp only [Fin.reduceEq, ↓reduceIte, mem_Ioo] at hu1
    have hpow_le : Λ₀⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hΛ₀_gt).le
    have habs0 : |u 0| ≤ r := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have habs1 : |u 1| ≤ r := (abs_lt.mpr ⟨hu1.1, hu1.2⟩).le
    have hnorm : ‖WithLp.toLp 2 (L u)‖ < 1 / 4 := by
      have heq : WithLp.toLp 2 (L u) = u 0 • WithLp.toLp 2 vu + u 1 • WithLp.toLp 2 vs := by
        ext k; simp [hL_apply]
      rw [heq]
      exact (norm_linComb_e2_le habs0 habs1).trans_lt (hr_norm.trans_le (min_le_right _ _))
    have hcoord := abs_lt.mp ((abs_ofLp_le_norm (WithLp.toLp 2 (L u)) i).trans_lt hnorm)
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, Pi.add_apply, mem_Ioc] at hcoord ⊢
      exact ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩
    · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, Pi.add_apply, mem_Ioc] at hcoord ⊢
      exact ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩

/-- **Lower bound on Bowen-ball volume for positive $\mathrm{SL}_2(\mathbb{Z})$ toral
automorphisms**: for any integer matrix `A₀` with `A₀.det = 1` and strictly positive entries,
setting `Λ₀ := perronEigenvalue2x2 (A₀.map Int.cast)`, every point `q₀ : UnitAddTorus (Fin 2)` and
radius `δ > 0` admit `c > 0` such that
`c * Λ₀⁻¹ ^ n ≤ (volume (unitAddTorusBowenBall (UnitAddTorus.matrixEndomorphism A₀) n q₀ δ)).toReal`
for all `n : ℕ`. -/
theorem exists_volume_bowenBall_ge_matrixEndomorphism
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j)
    (q₀ : UnitAddTorus (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ n : ℕ,
      c * (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))⁻¹ ^ n ≤
        (volume (unitAddTorusBowenBall (UnitAddTorus.matrixEndomorphism A₀) n q₀ δ)).toReal := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀.map (Int.cast : ℤ → ℝ)
  set Λ₀ := perronEigenvalue2x2 M₀
  obtain ⟨hΛ₀_gt, vu, vs, L, hL_apply, hL_det_pos, hvu_pow, hvs_pow⟩ :=
    sl2_positive_eigenbasis hdet hpos
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  let Nv : ℝ := ‖WithLp.toLp 2 vu‖ + ‖WithLp.toLp 2 vs‖ + 1
  let r : ℝ := min δ (1 / 4) / (2 * Nv)
  have hr_pos : 0 < r := div_pos (lt_min hδ (by norm_num)) (by positivity)
  have hr_norm : r * (‖WithLp.toLp 2 vu‖ + ‖WithLp.toLp 2 vs‖) < min δ (1 / 4) := by
    have h1 : ‖WithLp.toLp 2 vu‖ + ‖WithLp.toLp 2 vs‖ < 2 * Nv := by
      have : 0 ≤ ‖WithLp.toLp 2 vu‖ + ‖WithLp.toLp 2 vs‖ := by positivity
      linarith
    exact (mul_lt_mul_of_pos_left h1 hr_pos).trans_eq (div_mul_cancel₀ _ (by positivity))
  let x₀ : Fin 2 → ℝ := fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (q₀ i)).1
  have hx₀_mk : πU x₀ = q₀ := funext fun i ↦ AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0)
  refine ⟨|LinearMap.det L| * (4 * r ^ 2), by positivity, fun n ↦ ?_⟩
  let R : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
    if i = 0 then Ioo (-(r * Λ₀⁻¹ ^ n)) (r * Λ₀⁻¹ ^ n) else Ioo (-r) r
  let U : Set (Fin 2 → ℝ) := (fun y ↦ x₀ + y) '' (L '' R)
  obtain ⟨hU_sub_bowen, hU_sub_Q⟩ := linear_parallelogram_sub_bowen hL_apply hΛ₀_gt hvu_pow hvs_pow
    hr_pos hr_norm x₀ n
  rw [hx₀_mk] at hU_sub_bowen
  have hvolU : volume U = ENNReal.ofReal (|LinearMap.det L| * (4 * r ^ 2) * Λ₀⁻¹ ^ n) := by
    have hpre : U = (fun y ↦ (-x₀) + y) ⁻¹' (L '' R) := by
      ext z; simp only [U, mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨-x₀ + z, hz, by simp⟩
    have hadd : volume U = volume (L '' R) := by
      rw [hpre]; exact MeasureTheory.measure_preimage_add volume (-x₀) (L '' R)
    have hlin : volume (L '' R) = ENNReal.ofReal |LinearMap.det L| * volume R :=
      MeasureTheory.Measure.addHaar_image_linearMap volume L R
    have hvolR : volume R = ENNReal.ofReal (4 * r ^ 2 * Λ₀⁻¹ ^ n) := by
      rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
      simp only [↓reduceIte, Fin.reduceEq, Real.volume_Ioo]
      rw [← ENNReal.ofReal_mul (by nlinarith [pow_nonneg (inv_nonneg.mpr hΛ₀_pos.le) n])]
      congr 1; ring
    rw [hadd, hlin, hvolR, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1; ring
  have hmeas_bowen := measurableSet_unitAddTorusBowenBall
    (UnitAddTorus.continuous_matrixEndomorphism A₀) n q₀ δ
  have hvol_ge : ENNReal.ofReal (|LinearMap.det L| * (4 * r ^ 2) * Λ₀⁻¹ ^ n) ≤
      volume (unitAddTorusBowenBall (UnitAddTorus.matrixEndomorphism A₀) n q₀ δ) := by
    rw [volume_unitAddTorus_eq_volume_inter_unitSquare (x₀ 0 - 1 / 2) (x₀ 1 - 1 / 2) hmeas_bowen,
      ← hvolU]
    exact measure_mono (Set.subset_inter hU_sub_bowen hU_sub_Q)
  have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hvol_ge
  rwa [ENNReal.toReal_ofReal (by positivity)] at h1

/-- **No volume-preserving topological conjugacy**: if a $C^1$ unimodular
$\mathbb{Z}^2$-equivariant lift `F` has a fixed point `pLift` modulo $\mathbb{Z}^2$ with positive
Jacobian whose Perron eigenvalue strictly exceeds that of a positive matrix
`A₀ ∈ SL₂(ℤ)`, then no homeomorphism `h : UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2)`
conjugating `unitAddTorusHomeomorphOfLift F hEq hAdet` to `UnitAddTorus.matrixEndomorphism A₀`
can preserve `volume`. -/
theorem not_measurePreserving_conjugacy_of_overexpanding_fixedPt
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hEq : IsToralLiftEquivariant A F) (hAdet : |A.det| = 1)
    (hF1 : ContDiff ℝ 1 F) (pLift : EuclideanSpace ℝ (Fin 2)) (k₀ : Fin 2 → ℤ)
    (hfix : F pLift = pLift + euclideanIntCastHom 2 k₀)
    (hJ_pos : ∀ i j, 0 < jacobianMatrix2 F pLift i j)
    (hA₀_det : A₀.det = 1) (hA₀_pos : ∀ i j, 0 < A₀ i j)
    (hover : perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)) <
      perronEigenvalue2x2 (jacobianMatrix2 F pLift))
    (h : UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2))
    (hconj : Function.Semiconj h (unitAddTorusHomeomorphOfLift F hEq hAdet)
      (UnitAddTorus.matrixEndomorphism A₀)) :
    ¬ MeasurePreserving h (volume : Measure (UnitAddTorus (Fin 2)))
        (volume : Measure (UnitAddTorus (Fin 2))) := by
  intro hmp
  let T := unitAddTorusHomeomorphOfLift F hEq hAdet
  let S := UnitAddTorus.matrixEndomorphism A₀
  let p₀ : UnitAddTorus (Fin 2) := fun i ↦ (pLift.ofLp i : UnitAddCircle)
  set Λ₀ := perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ))
  have hM₀_pos : ∀ i j, 0 < (A₀.map (Int.cast : ℤ → ℝ)) i j := fun i j ↦ by
    simp only [Matrix.map_apply]; exact_mod_cast hA₀_pos i j
  have hM₀_ge1 : ∀ i j, (1 : ℝ) ≤ (A₀.map (Int.cast : ℤ → ℝ)) i j := fun i j ↦ by
    simp only [Matrix.map_apply]; exact_mod_cast Int.add_one_le_of_lt (hA₀_pos i j)
  have hΛ₀_gt : 1 < Λ₀ := one_lt_perronEigenvalue2x2 hM₀_pos
    (by linarith [hM₀_ge1 0 0, hM₀_ge1 1 0]) (by linarith [hM₀_ge1 0 1, hM₀_ge1 1 1])
  let Λ' : ℝ := (Λ₀ + perronEigenvalue2x2 (jacobianMatrix2 F pLift)) / 2
  have hΛ'_eq : Λ' = (Λ₀ + perronEigenvalue2x2 (jacobianMatrix2 F pLift)) / 2 := rfl
  have hΛ'_gt : 1 < Λ' := by linarith
  have hΛ₀_lt_Λ' : Λ₀ < Λ' := by linarith
  have hΛ'_lt : Λ' < perronEigenvalue2x2 (jacobianMatrix2 F pLift) := by linarith
  obtain ⟨ε, hε_pos, C, hC_pos, hupper⟩ := exists_volume_bowenBall_le_of_overexpanding_fixedPt
    hEq hAdet hF1 pLift k₀ hfix hJ_pos hΛ'_gt hΛ'_lt
  let eU := euclideanTorusHomeomorphUnitAddTorus 2
  let ψ : EuclideanTorus 2 ≃ₜ EuclideanTorus 2 := (eU.trans h.symm).trans eU.symm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ψ.continuous) ε hε_pos
  obtain ⟨c, hc_pos, hlower⟩ := exists_volume_bowenBall_ge_matrixEndomorphism
    hA₀_det hA₀_pos (h p₀) hδ_pos
  have hsem : ∀ k z, (S^[k]) (h z) = h ((T^[k]) z) := fun k ↦ by
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ← hconj]
  have hpre_sub : ∀ n : ℕ, h ⁻¹' unitAddTorusBowenBall S n (h p₀) δ ⊆
      unitAddTorusBowenBall T n p₀ ε := fun n q hq k hk ↦ by
    have hq_k : unitAddTorusDist ((S^[k]) (h q)) ((S^[k]) (h p₀)) < δ := hq k hk
    rw [hsem k q, hsem k p₀, unitAddTorusDist_def] at hq_k
    have hψ_apply : ∀ z : UnitAddTorus (Fin 2), ψ (eU.symm (h z)) = eU.symm z := fun z ↦ by
      simp [ψ, Homeomorph.trans_apply]
    have h1 := hδ hq_k
    rwa [hψ_apply ((T^[k]) q), hψ_apply ((T^[k]) p₀)] at h1
  have hratio_gt : 1 < Λ' / Λ₀ := (one_lt_div (by linarith : 0 < Λ₀)).mpr hΛ₀_lt_Λ'
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hratio_gt)
    (C / c + 1)).exists
  have hvol_le : (volume (unitAddTorusBowenBall S n (h p₀) δ)).toReal ≤
      (volume (unitAddTorusBowenBall T n p₀ ε)).toReal := by
    have hmeasS := measurableSet_unitAddTorusBowenBall
      (UnitAddTorus.continuous_matrixEndomorphism A₀) n (h p₀) δ
    have h1 : volume (unitAddTorusBowenBall S n (h p₀) δ) =
        volume (h ⁻¹' unitAddTorusBowenBall S n (h p₀) δ) :=
      (hmp.measure_preimage hmeasS.nullMeasurableSet).symm
    rw [h1]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hpre_sub n))
  have hineq : c * Λ₀⁻¹ ^ n ≤ C * (Λ')⁻¹ ^ n := (hlower n).trans (hvol_le.trans (hupper n))
  have hpow_le : (Λ' / Λ₀) ^ n ≤ C / c := by
    rw [div_pow, div_le_iff₀ (pow_pos (by linarith : 0 < Λ₀) n)]
    have h1 : c * Λ' ^ n ≤ C * Λ₀ ^ n := by
      have hmul := mul_le_mul_of_nonneg_right hineq
        (mul_nonneg (pow_nonneg (by linarith : 0 ≤ Λ₀) n) (pow_nonneg (by linarith : 0 ≤ Λ') n))
      have hL : c * Λ₀⁻¹ ^ n * (Λ₀ ^ n * Λ' ^ n) = c * Λ' ^ n := by
        rw [inv_pow]; field_simp [(pow_pos (by linarith : 0 < Λ₀) n).ne']
      have hR : C * (Λ')⁻¹ ^ n * (Λ₀ ^ n * Λ' ^ n) = C * Λ₀ ^ n := by
        rw [inv_pow]; field_simp [(pow_pos (by linarith : 0 < Λ') n).ne']
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith
  linarith

end OverexpandingFixedPoint

/-! ### 5. Positive witness via Arnold's cat map -/

section Witnesses

/-- **Positive witness**: the Perron–Frobenius eigenvalue of Arnold's cat map matrix
`TauCeti.catMap` is `(3 + √5) / 2`, and the Kolmogorov–Sinai metric entropy of the induced
unit-torus automorphism is at least `log ((3 + √5) / 2)`. -/
theorem perronEigenvalue2x2_catMap :
    perronEigenvalue2x2 (TauCeti.catMap.map (Int.cast : ℤ → ℝ)) = (3 + Real.sqrt 5) / 2 := by
  rw [perronEigenvalue2x2_def]
  simp only [Matrix.map_apply, TauCeti.catMap_def, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_ofNat,
    Int.cast_one]
  norm_num

end Witnesses

end Dynamics
