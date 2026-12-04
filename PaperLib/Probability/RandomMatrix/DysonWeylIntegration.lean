module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.DysonHouseholderStep
public import PaperLib.Probability.RandomMatrix.DysonSpectral
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import PaperLib.Probability.RandomMatrix.SuperbosonizationConst
import PaperLib.Probability.RandomMatrix.DysonHouseholderTridiag
import PaperLib.Probability.RandomMatrix.DysonTridiagonalDensity
import PaperLib.Probability.RandomMatrixUniversality.SpectralMomentMap
import PaperLib.Probability.RandomMatrixUniversality.TridiagonalMomentMap
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Unified Dyson--Weyl Integration Formula for All Classical Symmetry Classes

This module establishes the Weyl integration formula on `DysonHermMatrix β d` ($\beta \in
\{1, 2, 4\}$) with canonical Lebesgue volume `dysonHermVolume β d`. All results rely only on
standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.map_dysonHermEigenvalues_dysonHermVolume`: the pushforward of
  `dysonHermVolume β d` along `dysonHermEigenvalues β d` is Lebesgue measure on the strictly
  decreasing Weyl chamber with density $d!\, c_\beta(d) \prod_{n < m} |\lambda_n -
  \lambda_m|^\beta$.
* `PaperLib.ProbabilityTheory.lintegral_dysonHerm_of_conjInvariant`: Weyl `lintegral` reduction for
  measurable conjugation-invariant `ℝ≥0∞`-valued functions on `DysonHermMatrix β d`.
* `PaperLib.ProbabilityTheory.integral_dysonHerm_of_conjInvariant`: Weyl Bochner `integral`
  reduction for integrable conjugation-invariant `ℂ`-valued functions on `DysonHermMatrix β d`.

## References

* H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University
  Press, Princeton, NJ, 1939.
* F. J. Dyson, *Statistical theory of the energy levels of complex systems. I*, J. Math. Phys. 3
  (1962), 140--156.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier/Academic
  Press, Amsterdam, 2004.
* I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830--5847.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology
open scoped BigOperators ENNReal Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Section 1: Pushforward of `dysonHermVolume` along Ordered Eigenvalues -/

private def dysonVdmPow (β : DysonIndex) {d : ℕ} (r : Fin d → ℝ) : ℝ :=
  ∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |r n - r m| ^ ((β : ℕ) : ℝ)

private lemma dysonVdmPow_nonneg (β : DysonIndex) {d : ℕ} (r : Fin d → ℝ) : 0 ≤ dysonVdmPow β r :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

private lemma dysonVdmPow_eq_abs_tmVdmProd_rpow (β : DysonIndex) {d : ℕ} (r : Fin d → ℝ) :
    dysonVdmPow β r = |tmVdmProd r| ^ ((β : ℕ) : ℝ) := by
  simp_rw [dysonVdmPow, Real.rpow_natCast, vandermondeProd_eq_prod_Ioi, Finset.abs_prod,
    Finset.prod_pow]

private lemma continuous_dysonVdmPow (β : DysonIndex) (d : ℕ) :
    Continuous (dysonVdmPow β (d := d)) := by
  rw [show dysonVdmPow β (d := d) = fun r ↦ |tmVdmProd r| ^ ((β : ℕ) : ℝ) from
    funext (dysonVdmPow_eq_abs_tmVdmProd_rpow β)]
  exact (continuous_abs.comp (continuous_tm_vdmProd d)).rpow_const
    fun _ ↦ Or.inr (Nat.cast_nonneg _)

private lemma dysonVdmPow_comp_perm (β : DysonIndex) {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (r : Fin d → ℝ) : dysonVdmPow β (r ∘ σ) = dysonVdmPow β r := by
  rw [dysonVdmPow_eq_abs_tmVdmProd_rpow, dysonVdmPow_eq_abs_tmVdmProd_rpow,
    (sq_eq_sq_iff_abs_eq_abs _ _).mp (vandermondeProd_comp_perm_sq σ r)]

private lemma dysonVdmPow_pos_iff (β : DysonIndex) {d : ℕ} {r : Fin d → ℝ} :
    0 < dysonVdmPow β r ↔ Function.Injective r := by
  rw [dysonVdmPow_eq_abs_tmVdmProd_rpow]
  refine ⟨fun hpos ↦ vandermondeProd_ne_zero_iff.mp fun hz ↦ ?_,
    fun hinj ↦ Real.rpow_pos_of_pos (abs_pos.mpr (vandermondeProd_ne_zero_iff.mpr hinj)) _⟩
  rw [hz, abs_zero, Real.zero_rpow (Nat.cast_ne_zero.mpr β.pos.ne')] at hpos
  exact lt_irrefl 0 hpos

private lemma measurableSet_strictAnti (d : ℕ) :
    MeasurableSet {lam : Fin d → ℝ | StrictAnti lam} := by
  rw [show {lam : Fin d → ℝ | StrictAnti lam} =
      ⋂ i : Fin d, ⋂ j ∈ Finset.Ioi i, {lam : Fin d → ℝ | lam j < lam i} by
    ext lam; simp only [Set.mem_ofPred_eq, mem_iInter, Finset.mem_Ioi]; rfl]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

private lemma map_dysonHermEigenvalues_dysonGaussianMeasure_eq (β : DysonIndex) (m : ℕ) :
    (dysonHermGaussianMeasure β (m + 1)).map (dysonHermEigenvalues β (m + 1)) =
      (volume.restrict {lam : Fin (m + 1) → ℝ | StrictAnti lam}).withDensity
        (fun lam ↦ ENNReal.ofReal (dysonGaussOrderedDensity β (m + 1) lam)) := by
  rw [map_dysonHermEigenvalues_dysonGaussianMeasure β m, ← map_eigenvalues₀_dysonTridiagMeasure β m,
    dysonTridiagMeasure_def]
  congr 1; funext p i
  have hmat : dysonRealSymmTridiag m p.1 p.2 = triMat m (packTri m p) := by
    ext a b; rw [dysonRealSymmTridiag_def, Matrix.of_apply, triMat_apply]
    have h1 : ∀ k : Fin (m + 1), packTri m p ⟨2 * k.1, by omega⟩ = p.1 k := fun k ↦ by
      simpa [Equiv.symm_apply_apply] using (packTri_symm_fst m (packTri m p) k).symm
    have h2 : ∀ k : Fin m, packTri m p ⟨2 * k.1 + 1, by omega⟩ = p.2 k := fun k ↦ by
      simpa [Equiv.symm_apply_apply] using (packTri_symm_snd m (packTri m p) k).symm
    split_ifs <;> first | exact (h1 _).symm | exact (h2 _).symm | rfl
  have hgen : ∀ (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (hA : A.IsHermitian) (hB : B.IsHermitian), A = B → hA.eigenvalues₀ = hB.eigenvalues₀ := by
    rintro A _ hA hB rfl; rfl
  rw [triEigenvalues_apply, hgen _ _ _ _ hmat]

/-- **Weyl eigenvalue pushforward measure for all classical Dyson ensembles**: for every
$\beta \in \{1, 2, 4\}$ and $d \in \mathbb{N}$, pushing canonical Lebesgue measure
`dysonHermVolume β d` forward along the ordered eigenvalue map `dysonHermEigenvalues β d` yields
Lebesgue measure on the strictly decreasing Weyl chamber weighted by
$d!\, \mathrm{dysonFlagUnitRatio}\,\beta\,d \cdot \prod_{n < m} |\lambda_n - \lambda_m|^\beta$. -/
theorem map_dysonHermEigenvalues_dysonHermVolume (β : DysonIndex) (d : ℕ) :
    (dysonHermVolume β d).map (dysonHermEigenvalues β d) =
      (volume.restrict {lam : Fin d → ℝ | StrictAnti lam}).withDensity
        (fun lam ↦ ENNReal.ofReal
          (((d.factorial : ℝ) * dysonFlagUnitRatio β d) *
            ∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |lam n - lam m| ^ ((β : ℕ) : ℝ))) := by
  cases d with
  | zero =>
    refine Measure.ext fun s _ ↦ ?_
    rw [show {lam : Fin 0 → ℝ | StrictAnti lam} = Set.univ from
        Set.eq_univ_of_forall fun _ i ↦ Fin.elim0 i, Measure.restrict_univ,
      show (fun lam : Fin 0 → ℝ ↦ ENNReal.ofReal (((Nat.factorial 0 : ℝ) * dysonFlagUnitRatio β 0) *
          ∏ n : Fin 0, ∏ m ∈ Finset.Ioi n, |lam n - lam m| ^ ((β : ℕ) : ℝ))) = 1 from
        funext fun _ ↦ by simp [dysonFlagUnitRatio_zero], withDensity_one]
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by rwa [Subsingleton.elim y x]
      subst hs_univ
      have hH0 : dysonHermVolume β 0 Set.univ = 1 := by
        have hcube := dysonHermVolume_unitCube β 0
        rwa [show (DysonHermMatrix.coordEquiv β 0) ⁻¹'
            Set.pi Set.univ (fun _ : Fin (β.realDimHerm 0) ↦ Set.Icc (0 : ℝ) 1) = Set.univ by
          ext H; simp only [mem_preimage, mem_univ_pi, mem_univ, iff_true]
          exact fun i ↦ Fin.elim0 (β.realDimHerm_zero ▸ i)] at hcube
      have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
        rw [Measure.pi_univ]; simp
      rw [Measure.map_apply (continuous_dysonHermEigenvalues β 0).measurable MeasurableSet.univ,
        Set.preimage_univ, hH0, hvol]
  | succ m =>
    let eigs := dysonHermEigenvalues β (m + 1)
    let C := dysonGaussNormConst β (m + 1)
    have heigs_meas : Measurable eigs := (continuous_dysonHermEigenvalues β (m + 1)).measurable
    let w : (Fin (m + 1) → ℝ) → ℝ := fun lam ↦
      C * Real.exp ((β.gamma2 : ℝ) * (∑ i : Fin (m + 1), lam i ^ 2) / 2)
    have hw_meas : Measurable w := measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).pow_const 2)).div_const 2))
    have hC : C ≠ 0 := (dysonGaussNormConst_pos β (m + 1)).ne'
    have hcancel_H : ∀ H : DysonHermMatrix β (m + 1),
        dysonGaussianDensityReal β (m + 1) H * w (eigs H) = 1 := fun H ↦ by
      rw [dysonGaussianDensityReal_def]; dsimp only [w, eigs]
      rw [sum_sq_dysonHermEigenvalues β (m + 1) H, ← dysonGaussNormConst_def]
      set T := (Matrix.trace ((H : Matrix (Fin (β.gamma2 * (m + 1))) (Fin (β.gamma2 * (m + 1))) ℂ) *
        (H : Matrix (Fin (β.gamma2 * (m + 1))) (Fin (β.gamma2 * (m + 1))) ℂ))).re
      calc C⁻¹ * Real.exp (-T / 2) * (C * Real.exp (T / 2))
          = (C⁻¹ * C) * (Real.exp (-T / 2) * Real.exp (T / 2)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hC, ← Real.exp_add, neg_div, neg_add_cancel,
            Real.exp_zero, mul_one]
    have hcancel_lam : ∀ lam : Fin (m + 1) → ℝ,
        dysonGaussOrderedDensity β (m + 1) lam * w lam =
          (((m + 1).factorial : ℝ) * dysonFlagUnitRatio β (m + 1)) * dysonVdmPow β lam := by
      intro lam; rw [dysonGaussOrderedDensity_def]; dsimp only [w, dysonVdmPow]
      set S := (β.gamma2 : ℝ) * (∑ i : Fin (m + 1), lam i ^ 2)
      have hexp : Real.exp (-S / 2) * Real.exp (S / 2) = 1 := by
        rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
      set hV := ∏ n : Fin (m + 1), ∏ k ∈ Finset.Ioi n, |lam n - lam k| ^ ((β : ℕ) : ℝ)
      rw [neg_mul]
      calc (((m + 1).factorial : ℝ) * dysonFlagUnitRatio β (m + 1) / C) *
            Real.exp (-S / 2) * hV * (C * Real.exp (S / 2))
          = (((m + 1).factorial : ℝ) * dysonFlagUnitRatio β (m + 1)) * (C⁻¹ * C) *
              (Real.exp (-S / 2) * Real.exp (S / 2)) * hV := by rw [div_eq_mul_inv]; ring
        _ = _ := by rw [inv_mul_cancel₀ hC, hexp]; ring
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply heigs_meas hs, withDensity_apply _ hs, ← lintegral_indicator hs]
    let g : (Fin (m + 1) → ℝ) → ℝ≥0∞ := s.indicator (fun lam ↦ ENNReal.ofReal (w lam))
    have hg_meas : Measurable g := (ENNReal.measurable_ofReal.comp hw_meas).indicator hs
    have hd1 : Measurable fun H ↦ ENNReal.ofReal (dysonGaussianDensityReal β (m + 1) H) :=
      ENNReal.measurable_ofReal.comp (measurable_dysonGaussianDensityReal β (m + 1))
    have hd2 : Measurable fun lam ↦ ENNReal.ofReal (dysonGaussOrderedDensity β (m + 1) lam) :=
      ENNReal.measurable_ofReal.comp (measurable_dysonGaussOrderedDensity β (m + 1))
    have hge_meas : Measurable fun H ↦ g (eigs H) := hg_meas.comp heigs_meas
    have hstep1 : dysonHermVolume β (m + 1) (eigs ⁻¹' s) =
        ∫⁻ H, g (eigs H) ∂(dysonHermGaussianMeasure β (m + 1)) := by
      rw [dysonHermGaussianMeasure_def,
        lintegral_withDensity_eq_lintegral_mul₀ hd1.aemeasurable hge_meas.aemeasurable,
        ← lintegral_indicator_one (hs.preimage heigs_meas)]
      refine lintegral_congr fun H ↦ ?_
      change (eigs ⁻¹' s).indicator 1 H =
        ENNReal.ofReal (dysonGaussianDensityReal β (m + 1) H) * g (eigs H)
      by_cases hH : eigs H ∈ s
      · simp only [g, Set.indicator_of_mem hH, Set.indicator_of_mem (show H ∈ eigs ⁻¹' s from hH),
          Pi.one_apply]
        rw [← ENNReal.ofReal_mul (dysonGaussianDensityReal_pos β (m + 1) H).le,
          hcancel_H H, ENNReal.ofReal_one]
      · simp [g, Set.indicator_of_notMem hH, Set.indicator_of_notMem (show H ∉ eigs ⁻¹' s from hH)]
    rw [hstep1, ← lintegral_map hg_meas heigs_meas,
      map_dysonHermEigenvalues_dysonGaussianMeasure_eq β m,
      lintegral_withDensity_eq_lintegral_mul₀ hd2.aemeasurable hg_meas.aemeasurable]
    refine lintegral_congr fun lam ↦ ?_
    change ENNReal.ofReal (dysonGaussOrderedDensity β (m + 1) lam) * g lam = _
    by_cases hlam : lam ∈ s
    · simp only [g, Set.indicator_of_mem hlam]
      have hnn := dysonGaussOrderedDensity_nonneg β (m + 1) lam
      rw [← ENNReal.ofReal_mul hnn, hcancel_lam lam]; rfl
    · simp [g, Set.indicator_of_notMem hlam]

/-! ### Section 2: Diagonal Embeddings, Lifted Permutations, and `lintegral` Reduction -/

private lemma dysonDiagBlock_mem_dysonHermSubmodule (β : DysonIndex) (d : ℕ) (r : Fin d → ℝ) :
    dysonDiagBlock β (fun i ↦ (r i : ℂ)) ∈ dysonHermSubmodule β d := by
  rw [mem_dysonHermSubmodule_iff]
  refine ⟨?_, ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, dysonDiagBlock_def, Matrix.diagonal_apply]
    by_cases h : j = i <;> simp [h, Ne.symm]
  · rcases β.eq_cases with rfl | rfl | rfl
    · rw [isDysonSelfDual_orthogonal_iff, dysonDiagBlock_def, Matrix.diagonal_transpose]
    · exact isDysonSelfDual_unitary _
    · rw [isDysonSelfDual_symplectic_iff,
        show (dysonDiagBlock DysonIndex.symplectic (fun i ↦ (r i : ℂ)))ᵀ =
          dysonDiagBlock DysonIndex.symplectic (fun i ↦ (r i : ℂ)) by
          rw [dysonDiagBlock_def, Matrix.diagonal_transpose],
        ← dysonDiagBlock_symplectic_comm, Matrix.mul_assoc,
        show dysonSymplecticForm DysonIndex.symplectic d *
          (dysonSymplecticForm DysonIndex.symplectic d)ᵀ = 1 by
          rw [dysonSymplecticForm_transpose, DysonIndex.symplectic_val]
          simp only [↓reduceIte, Matrix.mul_neg, dysonSymplecticForm_sq, DysonIndex.symplectic_val,
            neg_neg], Matrix.mul_one]

private def dysonDiagHerm (β : DysonIndex) (d : ℕ) (r : Fin d → ℝ) : DysonHermMatrix β d :=
  ⟨dysonDiagBlock β (fun i ↦ (r i : ℂ)), dysonDiagBlock_mem_dysonHermSubmodule β d r⟩

private lemma continuous_dysonDiagHerm (β : DysonIndex) (d : ℕ) :
    Continuous (dysonDiagHerm β d) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
  rw [show (fun r : Fin d → ℝ ↦ dysonDiagBlock β (fun k ↦ (r k : ℂ)) i j) =
      fun r : Fin d → ℝ ↦ Matrix.diagonal (fun k : Fin (β.gamma2 * d) ↦
        (r ⟨k.1 % d, Nat.mod_lt k.1 (Nat.pos_of_ne_zero fun hd ↦
          Nat.not_lt_zero k.1 (by simpa [hd] using k.isLt))⟩ : ℂ)) i j from
    funext fun _ ↦ by rw [dysonDiagBlock_def]]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    exact Complex.continuous_ofReal.comp (continuous_apply _)
  · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const

private def dysonLiftPerm (β : DysonIndex) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (β.gamma2 * d)) :=
  finProdFinEquiv.symm.trans (((Equiv.refl (Fin β.gamma2)).prodCongr σ).trans finProdFinEquiv)

private lemma dysonLiftPerm_mod (β : DysonIndex) (d : ℕ) (σ : Equiv.Perm (Fin d))
    (i : Fin (β.gamma2 * d)) :
    have hd : 0 < d := Nat.pos_of_ne_zero fun hd ↦
      Nat.not_lt_zero i.1 (by simpa [hd] using i.isLt)
    (dysonLiftPerm β d σ i).1 % d = (σ ⟨i.1 % d, Nat.mod_lt i.1 hd⟩).1 := by
  intro hd
  rcases finProdFinEquiv.surjective i with ⟨⟨q, k⟩, rfl⟩
  have h1 : (dysonLiftPerm β d σ (finProdFinEquiv (q, k))).1 = (σ k).1 + d * q.1 := by
    simp [dysonLiftPerm]
  have h2 : (finProdFinEquiv (q, k)).1 = k.1 + d * q.1 := by simp
  have hfin : (⟨(finProdFinEquiv (q, k)).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = k := by
    ext; dsimp only; rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  rw [hfin, h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (σ k).isLt]

private def dysonPermMat (β : DysonIndex) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    Matrix (Fin (β.gamma2 * d)) (Fin (β.gamma2 * d)) ℂ :=
  Matrix.of fun i j ↦ if dysonLiftPerm β d σ i = j then (1 : ℂ) else 0

private lemma dysonPermMat_star (β : DysonIndex) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    star (dysonPermMat β d σ) = (dysonPermMat β d σ)ᵀ := by
  ext i j; simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, dysonPermMat, Matrix.of_apply]; split_ifs <;> simp

private lemma dysonPermMat_mul_matrix (β : DysonIndex) (d : ℕ) (σ : Equiv.Perm (Fin d))
    (A : Matrix (Fin (β.gamma2 * d)) (Fin (β.gamma2 * d)) ℂ) :
    dysonPermMat β d σ * A * star (dysonPermMat β d σ) =
      A.submatrix (dysonLiftPerm β d σ) (dysonLiftPerm β d σ) := by
  ext i j; rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, dysonPermMat_star, Matrix.transpose_apply, dysonPermMat,
    Matrix.of_apply]
  have h1 : ∀ k, (∑ l, (if dysonLiftPerm β d σ i = l then (1 : ℂ) else 0) * A l k) =
      A (dysonLiftPerm β d σ i) k := fun _ ↦ by simp
  simp_rw [h1]; simp [Matrix.submatrix_apply]

private lemma dysonPermMat_mem_dysonUnitaryGroup (β : DysonIndex) (d : ℕ)
    (σ : Equiv.Perm (Fin d)) : dysonPermMat β d σ ∈ DysonUnitaryGroup β d := by
  rw [DysonUnitaryGroup.mem_carrier_iff, dysonUnitaryCarrier_def]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']; ext i j; rw [Matrix.mul_apply, dysonPermMat_star]
    simp only [Matrix.transpose_apply, dysonPermMat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ((dysonLiftPerm β d σ).symm i)]
    · simp
    · intro k _ hk; simp [show dysonLiftPerm β d σ k ≠ i from
        fun h ↦ hk ((Equiv.symm_apply_eq _).mpr h.symm).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rcases β.eq_cases with rfl | rfl | rfl
    · simp only [DysonIndex.orthogonal_val, ↓reduceIte]
      ext i j; simp only [Matrix.map_apply, dysonPermMat, Matrix.of_apply]; split_ifs <;> simp
    · simp [DysonIndex.unitary_val]
    · simp only [DysonIndex.symplectic_val, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [← dysonPermMat_star, dysonPermMat_mul_matrix]
      let e : Fin d ⊕ Fin d ≃ Fin (DysonIndex.symplectic.gamma2 * d) :=
        (dysonSplitEquiv d).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))
      have he_inl : ∀ k : Fin d,
          dysonLiftPerm DysonIndex.symplectic d σ (e (Sum.inl k)) = e (Sum.inl (σ k)) := fun k ↦ by
        rw [show e (Sum.inl k) = finProdFinEquiv (m := DysonIndex.symplectic.gamma2) (n := d)
          (⟨0, by decide⟩, k) by ext; simp [e, dysonSplitEquiv_inl_val]]
        ext; simp [e, dysonLiftPerm, dysonSplitEquiv_inl_val]
      have he_inr : ∀ k : Fin d,
          dysonLiftPerm DysonIndex.symplectic d σ (e (Sum.inr k)) = e (Sum.inr (σ k)) := fun k ↦ by
        rw [show e (Sum.inr k) = finProdFinEquiv (m := DysonIndex.symplectic.gamma2) (n := d)
          (⟨1, by decide⟩, k) by ext; simp [e, dysonSplitEquiv_inr_val, add_comm]]
        ext; simp [e, dysonLiftPerm, dysonSplitEquiv_inr_val, add_comm]
      rw [show dysonSymplecticForm DysonIndex.symplectic d = Matrix.reindex e e (Matrix.J (Fin d) ℂ)
        by rw [dysonSymplecticForm_symplectic, dysonSymplecticJ_def]; ext a b
           simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e]; congr 2]
      ext i j; simp only [Matrix.submatrix_apply, Matrix.reindex_apply]
      obtain ⟨x | x, rfl⟩ := e.surjective i <;> obtain ⟨y | y, rfl⟩ := e.surjective j <;>
        simp [he_inl, he_inr, Matrix.J, Matrix.one_apply]

private def dysonPermUnitary (β : DysonIndex) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    DysonUnitaryGroup β d := ⟨dysonPermMat β d σ, dysonPermMat_mem_dysonUnitaryGroup β d σ⟩

private lemma dysonConjLinearEquiv_perm_diag (β : DysonIndex) (d : ℕ)
    (σ : Equiv.Perm (Fin d)) (r : Fin d → ℝ) :
    dysonConjLinearEquiv β d (dysonPermUnitary β d σ) (dysonDiagHerm β d r) =
      dysonDiagHerm β d (r ∘ σ) := by
  apply DysonHermMatrix.ext; intro i j; rw [dysonConjLinearEquiv_coe]
  change (dysonPermMat β d σ * dysonDiagBlock β (fun k ↦ (r k : ℂ)) *
      star (dysonPermMat β d σ)) i j = dysonDiagBlock β (fun k ↦ ((r ∘ σ) k : ℂ)) i j
  rw [dysonPermMat_mul_matrix, Matrix.submatrix_apply, dysonDiagBlock_def, dysonDiagBlock_def]
  simp only [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hmod := dysonLiftPerm_mod β d σ i
    congr 1; simp only [Function.comp_apply]; congr 1; ext; exact hmod
  · simp [hij]

private lemma dysonConjLinearEquiv_mul (β : DysonIndex) (d : ℕ)
    (U V : DysonUnitaryGroup β d) (H : DysonHermMatrix β d) :
    dysonConjLinearEquiv β d U (dysonConjLinearEquiv β d V H) =
      dysonConjLinearEquiv β d (U * V) H :=
  DysonHermMatrix.ext fun _ _ ↦ by
    simp only [dysonConjLinearEquiv_coe, DysonUnitaryGroup.coe_mul, star_mul, Matrix.mul_assoc]

private lemma exists_conj_antitone_diag (β : DysonIndex) (d : ℕ) (H : DysonHermMatrix β d) :
    ∃ (U : DysonUnitaryGroup β d),
      H = dysonConjLinearEquiv β d U (dysonDiagHerm β d (dysonHermEigenvalues β d H)) := by
  obtain ⟨U, r, hH⟩ := exists_dysonUnitaryGroup_conj_dysonDiagBlock β d H
  let σ : Equiv.Perm (Fin d) := Tuple.sortDesc r
  let W : DysonUnitaryGroup β d := U * dysonPermUnitary β d σ⁻¹
  have hHW : H = dysonConjLinearEquiv β d W (dysonDiagHerm β d (r ∘ σ)) := by
    rw [← dysonConjLinearEquiv_mul, dysonConjLinearEquiv_perm_diag,
      show (r ∘ σ) ∘ ⇑σ⁻¹ = r from funext fun _ ↦ by simp]
    exact DysonHermMatrix.ext fun i j ↦ by
      rw [dysonConjLinearEquiv_coe]; exact congrFun (congrFun hH i) j
  have heig : dysonHermEigenvalues β d H = r ∘ σ := by
    rw [hHW, dysonHermEigenvalues_conj]
    exact dysonHermEigenvalues_dysonDiagBlock_antitone β d (Tuple.antitone_sortDesc r) _ rfl
  exact ⟨W, by rwa [heig]⟩

private lemma volume_not_injective_eq_zero (d : ℕ) :
    volume {r : Fin d → ℝ | ¬ Function.Injective r} = 0 := by
  have hsub : {r : Fin d → ℝ | ¬ Function.Injective r} ⊆
      ⋃ (i : Fin d), ⋃ (j : Fin d), ⋃ (_ : i ≠ j), {r : Fin d → ℝ | r i = r j} := by
    intro r hr; simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hr
    obtain ⟨i, j, hij, hne⟩ := hr
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hne, hij⟩⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ ?_)
  let S : Submodule ℝ (Fin d → ℝ) := LinearMap.ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)
  rw [show {r : Fin d → ℝ | r i = r j} = (S : Set (Fin d → ℝ)) by ext r; simp [S, sub_eq_zero]]
  exact Measure.addHaar_submodule volume S fun htop ↦ by
    have hmem : (Pi.single i (1 : ℝ)) ∈ S := by rw [htop]; trivial
    simp [S, hij.symm] at hmem

private lemma strictAnti_perm_disjoint {d : ℕ} {σ τ : Equiv.Perm (Fin d)} (hne : σ ≠ τ) :
    Disjoint {r : Fin d → ℝ | StrictAnti (r ∘ σ)} {r : Fin d → ℝ | StrictAnti (r ∘ τ)} := by
  rw [Set.disjoint_left]; intro r hσ hτ; apply hne
  have hmono : StrictMono (τ⁻¹ * σ) := fun i j hij ↦ by
    by_contra hle
    exact not_lt.mpr (by simpa [Equiv.Perm.mul_apply] using hτ.antitone (not_lt.mp hle)) (hσ hij)
  have hid : (τ⁻¹ * σ : Equiv.Perm (Fin d)) = 1 := Equiv.ext fun i ↦ by
    have h1 : ∀ k : Fin d, k ≤ (τ⁻¹ * σ) k := hmono.id_le
    by_contra hne_i
    have hsum_lt : ∑ k : Fin d, k.1 < ∑ k : Fin d, ((τ⁻¹ * σ) k).1 :=
      Finset.sum_lt_sum (fun k _ ↦ h1 k)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h1 i) (Fin.val_ne_of_ne fun h ↦ hne_i h.symm)⟩
    have hsum_eq : ∑ k : Fin d, ((τ⁻¹ * σ) k).1 = ∑ k : Fin d, k.1 :=
      Equiv.sum_comp (τ⁻¹ * σ) (fun k : Fin d ↦ k.1)
    omega
  exact (eq_of_inv_mul_eq_one hid).symm

private lemma lintegral_symmetrize_perm (d : ℕ) {h : (Fin d → ℝ) → ℝ≥0∞} (hh_meas : Measurable h)
    (hh_perm : ∀ (σ : Equiv.Perm (Fin d)) (r : Fin d → ℝ), h (r ∘ σ) = h r) :
    ∫⁻ r : Fin d → ℝ, h r ∂volume =
      (d.factorial : ℝ≥0∞) * ∫⁻ r in {r : Fin d → ℝ | StrictAnti r}, h r ∂volume := by
  have hunion : (⋃ σ : Equiv.Perm (Fin d), {r : Fin d → ℝ | StrictAnti (r ∘ σ)}) =
      {r : Fin d → ℝ | Function.Injective r} := by
    ext r; simp only [mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨σ, hσ⟩ ↦ (Function.Injective.of_comp_iff' r σ.bijective).mp hσ.injective,
      fun hinj ↦ ⟨Tuple.sortDesc r, (Tuple.antitone_sortDesc r).strictAnti_of_injective
        (hinj.comp (Tuple.sortDesc r).injective)⟩⟩
  have hrestrict : (volume : Measure (Fin d → ℝ)) =
      volume.restrict {r : Fin d → ℝ | Function.Injective r} :=
    (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (volume_not_injective_eq_zero d))).symm
  conv_lhs => rw [hrestrict, ← hunion]
  have hmeas_C : ∀ σ : Equiv.Perm (Fin d), MeasurableSet {r : Fin d → ℝ | StrictAnti (r ∘ σ)} :=
    fun σ ↦ (measurableSet_strictAnti d).preimage
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))
  rw [lintegral_iUnion hmeas_C (fun _ _ hne ↦ strictAnti_perm_disjoint hne)]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      ∫⁻ r in {r : Fin d → ℝ | StrictAnti (r ∘ σ)}, h r ∂volume =
        ∫⁻ r in {r : Fin d → ℝ | StrictAnti r}, h r ∂volume := fun σ ↦ by
    let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ⁻¹
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) σ⁻¹
    have he_apply : ∀ r : Fin d → ℝ, e r = r ∘ σ := fun r ↦ funext fun i ↦ by
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]; rfl
    rw [← lintegral_indicator (hmeas_C σ), ← lintegral_indicator (measurableSet_strictAnti d),
      ← hmp.lintegral_comp (hh_meas.indicator (measurableSet_strictAnti d))]
    refine lintegral_congr fun r ↦ ?_
    rw [he_apply r]
    by_cases hr : StrictAnti (r ∘ σ)
    · rw [Set.indicator_of_mem (show r ∈ {r : Fin d → ℝ | StrictAnti (r ∘ σ)} from hr),
        Set.indicator_of_mem (show r ∘ σ ∈ {r : Fin d → ℝ | StrictAnti r} from hr), hh_perm σ r]
    · rw [Set.indicator_of_notMem (show r ∉ {r : Fin d → ℝ | StrictAnti (r ∘ σ)} from hr),
        Set.indicator_of_notMem (show r ∘ σ ∉ {r : Fin d → ℝ | StrictAnti r} from hr)]
  simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Weyl `lintegral` formula for conjugation-invariant functions**: for any measurable
`DysonUnitaryGroup β d`-conjugation-invariant function $F : \mathrm{DysonHermMatrix}\,\beta\,d \to
\mathbb{R}_{\ge 0}^\infty$ agreeing with $G(r)$ on diagonal matrices
`dysonDiagBlock β (fun i ↦ (r i : ℂ))`,
$$\int_{\mathrm{DysonHermMatrix}\,\beta\,d} F(H)\, d[H] =
  c_\beta(d) \int_{\mathbb{R}^d} G(r) \prod_{n < m} |r_n - r_m|^\beta\, dr.$$ -/
theorem lintegral_dysonHerm_of_conjInvariant (β : DysonIndex) (d : ℕ)
    {F : DysonHermMatrix β d → ℝ≥0∞} {G : (Fin d → ℝ) → ℝ≥0∞}
    (hF : Measurable F)
    (hinv : ∀ (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d),
      F (dysonConjLinearEquiv β d U H) = F H)
    (hdiag : ∀ (r : Fin d → ℝ) (H : DysonHermMatrix β d),
      (H : Matrix (Fin (β.gamma2 * d)) (Fin (β.gamma2 * d)) ℂ) =
        dysonDiagBlock β (fun i ↦ (r i : ℂ)) → F H = G r) :
    ∫⁻ H : DysonHermMatrix β d, F H ∂(dysonHermVolume β d) =
      ENNReal.ofReal (dysonFlagUnitRatio β d) *
        ∫⁻ r : Fin d → ℝ,
          G r * ENNReal.ofReal
            (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |r n - r m| ^ ((β : ℕ) : ℝ)) ∂volume := by
  have hG_eq : ∀ r : Fin d → ℝ, G r = F (dysonDiagHerm β d r) :=
    fun r ↦ (hdiag r (dysonDiagHerm β d r) rfl).symm
  have hG_meas : Measurable G := by
    rw [show G = F ∘ dysonDiagHerm β d from funext hG_eq]
    exact hF.comp (continuous_dysonDiagHerm β d).measurable
  have hG_perm : ∀ (σ : Equiv.Perm (Fin d)) (r : Fin d → ℝ), G (r ∘ σ) = G r := fun σ r ↦ by
    rw [hG_eq, hG_eq, ← dysonConjLinearEquiv_perm_diag β d σ r, hinv]
  have hF_eigs : ∀ H : DysonHermMatrix β d, F H = G (dysonHermEigenvalues β d H) := fun H ↦ by
    obtain ⟨U, hHU⟩ := exists_conj_antitone_diag β d H
    rw [hG_eq]; conv_lhs => rw [hHU]; rw [hinv]
  have hV_meas : Measurable (fun r : Fin d → ℝ ↦ ENNReal.ofReal (dysonVdmPow β r)) :=
    ENNReal.measurable_ofReal.comp (continuous_dysonVdmPow β d).measurable
  have hsym := lintegral_symmetrize_perm d (h := fun r ↦ G r * ENNReal.ofReal (dysonVdmPow β r))
    (hG_meas.mul hV_meas) (fun σ r ↦ by rw [hG_perm σ r, dysonVdmPow_comp_perm β σ r])
  calc ∫⁻ H : DysonHermMatrix β d, F H ∂(dysonHermVolume β d)
      = ∫⁻ H, G (dysonHermEigenvalues β d H) ∂(dysonHermVolume β d) := lintegral_congr hF_eigs
    _ = ∫⁻ lam, G lam ∂((dysonHermVolume β d).map (dysonHermEigenvalues β d)) :=
        (lintegral_map hG_meas (continuous_dysonHermEigenvalues β d).measurable).symm
    _ = ∫⁻ lam in {lam : Fin d → ℝ | StrictAnti lam},
          ENNReal.ofReal (((d.factorial : ℝ) * dysonFlagUnitRatio β d) * dysonVdmPow β lam) *
            G lam ∂volume := by
        rw [map_dysonHermEigenvalues_dysonHermVolume β d]
        exact lintegral_withDensity_eq_lintegral_mul₀
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (continuous_dysonVdmPow β d).measurable) :
            Measurable fun lam ↦ ENNReal.ofReal
              (((d.factorial : ℝ) * dysonFlagUnitRatio β d) * dysonVdmPow β lam)).aemeasurable
          hG_meas.aemeasurable
    _ = ENNReal.ofReal (dysonFlagUnitRatio β d) * ((d.factorial : ℝ≥0∞) *
          ∫⁻ lam in {lam : Fin d → ℝ | StrictAnti lam},
            G lam * ENNReal.ofReal (dysonVdmPow β lam) ∂volume) := by
        rw [← mul_assoc, ← lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))]
        refine lintegral_congr fun lam ↦ ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (dysonFlagUnitRatio_pos β d).le),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          mul_comm (d.factorial : ℝ≥0∞), mul_assoc, mul_comm (ENNReal.ofReal (dysonVdmPow β lam))]
    _ = _ := by rw [← hsym]; rfl

/-! ### Section 3: Haar Averaging and Complex Bochner `integral` Reduction -/

private lemma continuous_dysonConj_uncurry (β : DysonIndex) (d : ℕ) :
    Continuous (fun p : DysonUnitaryGroup β d × DysonHermMatrix β d ↦
      dysonConjLinearEquiv β d p.1 p.2) :=
  Continuous.subtype_mk (Continuous.congr
    (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst).star)
    fun p ↦ (dysonConjLinearEquiv_coe β d p.1 p.2).symm) _

private lemma integral_real_dysonHerm_of_conjInvariant (β : DysonIndex) (d : ℕ)
    (h : DysonHermMatrix β d → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable h (dysonHermVolume β d))
    (hinv : ∀ (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d),
      h (dysonConjLinearEquiv β d U H) = h H) :
    Integrable (fun r : Fin d → ℝ ↦ h (dysonDiagHerm β d r) * dysonVdmPow β r) volume ∧
      ∫ H : DysonHermMatrix β d, h H ∂(dysonHermVolume β d) =
        dysonFlagUnitRatio β d *
          ∫ r : Fin d → ℝ, h (dysonDiagHerm β d r) * dysonVdmPow β r ∂volume := by
  let k : (Fin d → ℝ) → ℝ := fun r ↦ h (dysonDiagHerm β d r)
  have hkV_meas : Measurable fun r : Fin d → ℝ ↦ k r * dysonVdmPow β r :=
    (hh_meas.comp (continuous_dysonDiagHerm β d).measurable).mul
      (continuous_dysonVdmPow β d).measurable
  have hc_pos : 0 < dysonFlagUnitRatio β d := dysonFlagUnitRatio_pos β d
  have hc_ne0 : ENNReal.ofReal (dysonFlagUnitRatio β d) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hpart : ∀ s : ℝ, ∫⁻ H, ENNReal.ofReal (s * h H) ∂(dysonHermVolume β d) =
      ENNReal.ofReal (dysonFlagUnitRatio β d) *
        ∫⁻ r, ENNReal.ofReal (s * (k r * dysonVdmPow β r)) ∂volume := fun s ↦ by
    have h1 := lintegral_dysonHerm_of_conjInvariant β d
      (F := fun H ↦ ENNReal.ofReal (s * h H)) (G := fun r ↦ ENNReal.ofReal (s * k r))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul hh_meas)) (fun U H ↦ by rw [hinv U H])
      (fun r H hH ↦ by
        rw [show H = dysonDiagHerm β d r from
          DysonHermMatrix.ext fun i j ↦ congrFun (congrFun hH i) j])
    rw [h1]; congr 1; refine lintegral_congr fun r ↦ ?_
    rw [← mul_assoc, ENNReal.ofReal_mul' (dysonVdmPow_nonneg β r)]; rfl
  have hpos_eq : ∫⁻ H, ENNReal.ofReal (h H) ∂(dysonHermVolume β d) =
      ENNReal.ofReal (dysonFlagUnitRatio β d) *
        ∫⁻ r, ENNReal.ofReal (k r * dysonVdmPow β r) ∂volume := by simpa using hpart 1
  have hneg_eq : ∫⁻ H, ENNReal.ofReal (-h H) ∂(dysonHermVolume β d) =
      ENNReal.ofReal (dysonFlagUnitRatio β d) *
        ∫⁻ r, ENNReal.ofReal (-(k r * dysonVdmPow β r)) ∂volume := by simpa using hpart (-1)
  have hk_fin : ∀ {x : ℝ≥0∞}, ENNReal.ofReal (dysonFlagUnitRatio β d) * x < ⊤ → x < ⊤ :=
    fun hlt ↦ lt_top_iff_ne_top.mpr fun htop ↦ (ENNReal.mul_top hc_ne0 ▸ htop ▸ hlt).ne rfl
  have hk_pos_fin : ∫⁻ r, ENNReal.ofReal (k r * dysonVdmPow β r) ∂volume < ⊤ :=
    hk_fin (hpos_eq ▸ (lintegral_mono fun H ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
      hh_int.2)
  have hk_neg_fin : ∫⁻ r, ENNReal.ofReal (-(k r * dysonVdmPow β r)) ∂volume < ⊤ :=
    hk_fin (hneg_eq ▸ (lintegral_mono fun H ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans_lt
      hh_int.2)
  have hk_int : Integrable (fun r : Fin d → ℝ ↦ k r * dysonVdmPow β r) volume := by
    refine ⟨hkV_meas.aestronglyMeasurable, ?_⟩
    have hpos_m : Measurable fun r : Fin d → ℝ ↦ ENNReal.ofReal (k r * dysonVdmPow β r) :=
      ENNReal.measurable_ofReal.comp hkV_meas
    refine ((lintegral_mono fun r ↦ ?_).trans_eq (lintegral_add_left hpos_m _)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hk_pos_fin, hk_neg_fin⟩)
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (k r * dysonVdmPow β r) with h0 | h0
    · rw [abs_of_nonneg h0]; exact le_self_add
    · rw [abs_of_nonpos h0]; exact le_add_self
  exact ⟨hk_int, by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh_int,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hk_int, hpos_eq, hneg_eq,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le, mul_sub]⟩

/-- **Weyl Bochner integral formula for conjugation-invariant complex functions**: for any
`Integrable` and `DysonUnitaryGroup β d`-conjugation-invariant function
$f : \mathrm{DysonHermMatrix}\,\beta\,d \to \mathbb{C}$ agreeing with $g(r)$ on diagonal matrices
`dysonDiagBlock β (fun i ↦ (r i : ℂ))`,
$$\int_{\mathrm{DysonHermMatrix}\,\beta\,d} f(H)\, d[H] =
  c_\beta(d) \int_{\mathbb{R}^d} g(r) \prod_{n < m} |r_n - r_m|^\beta\, dr.$$ -/
theorem integral_dysonHerm_of_conjInvariant (β : DysonIndex) (d : ℕ)
    (f : DysonHermMatrix β d → ℂ) (g : (Fin d → ℝ) → ℂ)
    (hf : Integrable f (dysonHermVolume β d))
    (hinv : ∀ (U : DysonUnitaryGroup β d) (H : DysonHermMatrix β d),
      f (dysonConjLinearEquiv β d U H) = f H)
    (hdiag : ∀ (r : Fin d → ℝ) (H : DysonHermMatrix β d),
      (H : Matrix (Fin (β.gamma2 * d)) (Fin (β.gamma2 * d)) ℂ) =
        dysonDiagBlock β (fun i ↦ (r i : ℂ)) → f H = g r) :
    ∫ H : DysonHermMatrix β d, f H ∂(dysonHermVolume β d) =
      (dysonFlagUnitRatio β d : ℂ) *
        ∫ r : Fin d → ℝ,
          g r * ((∏ n : Fin d, ∏ m ∈ Finset.Ioi n,
            |r n - r m| ^ ((β : ℕ) : ℝ) : ℝ) : ℂ) := by
  have : SecondCountableTopology (DysonHermMatrix β d) :=
    (DysonHermMatrix.coordHomeomorph β d).isInducing.secondCountableTopology
  let μH := dysonHermVolume β d
  let μU := dysonUnitaryHaarMeasure β d
  let diag := dysonDiagHerm β d
  let V := dysonVdmPow β (d := d)
  let f₀ : DysonHermMatrix β d → ℂ := hf.aestronglyMeasurable.mk f
  let f₁ : DysonHermMatrix β d → ℂ := fun H ↦ ∫ U, f₀ (dysonConjLinearEquiv β d U H) ∂μU
  have hf₁_sm : StronglyMeasurable f₁ :=
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
    (continuous_dysonConj_uncurry β d).measurable).integral_prod_left'
  have hf₁_inv : ∀ U H, f₁ (dysonConjLinearEquiv β d U H) = f₁ H := fun U H ↦ by
    dsimp only [f₁]; simp_rw [dysonConjLinearEquiv_mul]
    exact integral_mul_right_eq_self (μ := μU) (fun W ↦ f₀ (dysonConjLinearEquiv β d W H)) U
  let N : Set (DysonHermMatrix β d) := toMeasurable μH {H | f H ≠ f₀ H}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μH _
  have hN_zero : μH N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hf.aestronglyMeasurable.ae_eq_mk
  let φ : DysonHermMatrix β d → ℝ≥0∞ :=
    fun H ↦ ∫⁻ U, N.indicator 1 (dysonConjLinearEquiv β d U H) ∂μU
  have hφ_meas : Measurable φ :=
    ((measurable_const.indicator hN_meas).comp
      (continuous_dysonConj_uncurry β d).measurable).lintegral_prod_left'
  have hφ_inv : ∀ U H, φ (dysonConjLinearEquiv β d U H) = φ H := fun U H ↦ by
    dsimp only [φ]; simp_rw [dysonConjLinearEquiv_mul]
    exact lintegral_mul_right_eq_self (μ := μU)
      (fun W ↦ N.indicator 1 (dysonConjLinearEquiv β d W H)) U
  have hφ_int_zero : ∫⁻ H, φ H ∂μH = 0 := by
    have hswap : AEMeasurable (Function.uncurry fun H U ↦
        N.indicator (1 : DysonHermMatrix β d → ℝ≥0∞) (dysonConjLinearEquiv β d U H))
        (μH.prod μU) := ((measurable_const.indicator hN_meas).comp
      ((continuous_dysonConj_uncurry β d).comp continuous_swap).measurable).aemeasurable
    dsimp only [φ]; rw [lintegral_lintegral_swap hswap]
    trans (∫⁻ _ : DysonUnitaryGroup β d, (0 : ℝ≥0∞) ∂μU)
    · refine lintegral_congr fun U ↦ ?_
      rw [(measurePreserving_dysonConj β d U).lintegral_comp
        (f := N.indicator (1 : DysonHermMatrix β d → ℝ≥0∞)) (measurable_const.indicator hN_meas),
        lintegral_indicator_one hN_meas, hN_zero]
    · exact lintegral_zero
  let N' : Set (DysonHermMatrix β d) := {H | φ H ≠ 0}
  have hN'_meas : MeasurableSet N' := hφ_meas (measurableSet_singleton 0).compl
  have hN'_zero : μH N' = 0 := ae_iff.mp ((lintegral_eq_zero_iff hφ_meas).mp hφ_int_zero)
  have hN'_inv : ∀ U H, dysonConjLinearEquiv β d U H ∈ N' ↔ H ∈ N' := fun U H ↦ by
    simp only [N', Set.mem_ofPred_eq, hφ_inv U H]
  have hf_eq_f₁ : ∀ H ∉ N', f H = f₁ H := fun H hH ↦ by
    have hmeas_U : Measurable fun U : DysonUnitaryGroup β d ↦
        N.indicator (1 : DysonHermMatrix β d → ℝ≥0∞) (dysonConjLinearEquiv β d U H) :=
      (measurable_const.indicator hN_meas).comp
        ((continuous_dysonConj_uncurry β d).comp (continuous_id.prodMk continuous_const)).measurable
    have hae_U : ∀ᵐ U ∂μU, dysonConjLinearEquiv β d U H ∉ N := by
      filter_upwards [(lintegral_eq_zero_iff hmeas_U).mp (not_not.mp hH)] with U hU hmem
      simp [Set.indicator_of_mem hmem] at hU
    dsimp only [f₁]
    have hcongr : (fun U ↦ f₀ (dysonConjLinearEquiv β d U H)) =ᵐ[μU] (fun _ ↦ f H) := by
      filter_upwards [hae_U] with U hU
      rw [← (not_not.mp fun hne ↦ hU (subset_toMeasurable μH _ hne)), hinv U H]
    rw [integral_congr_ae hcongr, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hf_ae_f₁ : f =ᵐ[μH] f₁ := by
    have hcompl : μH {H | H ∉ N'}ᶜ = 0 := by convert hN'_zero using 2; ext H; simp
    filter_upwards [mem_ae_iff.mpr hcompl] with H hH; exact hf_eq_f₁ H hH
  have hg_ae_g₁ : g =ᵐ[volume] fun r : Fin d → ℝ ↦ f₁ (diag r) := by
    have hlint := lintegral_dysonHerm_of_conjInvariant β d
      (F := N'.indicator 1) (G := (diag ⁻¹' N').indicator 1) (measurable_const.indicator hN'_meas)
      (fun U H ↦ by
        by_cases hH : H ∈ N'
        · simp [Set.indicator_of_mem hH, Set.indicator_of_mem ((hN'_inv U H).mpr hH)]
        · simp [Set.indicator_of_notMem hH, Set.indicator_of_notMem (mt (hN'_inv U H).mp hH)])
      (fun r H hH ↦ by
        rw [show H = diag r from DysonHermMatrix.ext fun i j ↦ congrFun (congrFun hH i) j]
        by_cases hr : diag r ∈ N'
        · simp [Set.indicator_of_mem hr, Set.indicator_of_mem (show r ∈ diag ⁻¹' N' from hr)]
        · simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem (show r ∉ diag ⁻¹' N' from hr)])
    rw [lintegral_indicator_one hN'_meas, hN'_zero] at hlint
    have hrhs0 : ∫⁻ r : Fin d → ℝ, (diag ⁻¹' N').indicator 1 r * ENNReal.ofReal (V r) ∂volume = 0 :=
      (mul_eq_zero.mp hlint.symm).resolve_left
        (ENNReal.ofReal_pos.mpr (dysonFlagUnitRatio_pos β d)).ne'
    have hpm : Measurable fun r : Fin d → ℝ ↦
        (diag ⁻¹' N').indicator (1 : (Fin d → ℝ) → ℝ≥0∞) r * ENNReal.ofReal (V r) :=
      (measurable_const.indicator (hN'_meas.preimage (continuous_dysonDiagHerm β d).measurable)).mul
        (ENNReal.measurable_ofReal.comp (continuous_dysonVdmPow β d).measurable)
    have hae_inj : ∀ᵐ r : Fin d → ℝ ∂volume, Function.Injective r :=
      mem_ae_iff.mpr (volume_not_injective_eq_zero d)
    filter_upwards [(lintegral_eq_zero_iff hpm).mp hrhs0, hae_inj] with r hr hinj
    have hnotN' : diag r ∉ N' := fun hmem ↦ by
      rw [Set.indicator_of_mem (show r ∈ diag ⁻¹' N' from hmem), Pi.one_apply, one_mul] at hr
      exact (ENNReal.ofReal_pos.mpr ((dysonVdmPow_pos_iff β).mpr hinj)).ne' hr
    rw [← hdiag r (diag r) rfl]; exact hf_eq_f₁ _ hnotN'
  have hf₁_int : Integrable f₁ μH := hf.congr hf_ae_f₁
  have hre := integral_real_dysonHerm_of_conjInvariant β d (fun H ↦ (f₁ H).re)
    (Complex.continuous_re.measurable.comp hf₁_sm.measurable)
    (Complex.reCLM.integrable_comp hf₁_int) (fun U H ↦ by rw [hf₁_inv U H])
  have him := integral_real_dysonHerm_of_conjInvariant β d (fun H ↦ (f₁ H).im)
    (Complex.continuous_im.measurable.comp hf₁_sm.measurable)
    (Complex.imCLM.integrable_comp hf₁_int) (fun U H ↦ by rw [hf₁_inv U H])
  have hg₁_int : Integrable (fun r : Fin d → ℝ ↦ f₁ (diag r) * (V r : ℂ)) volume := by
    rw [show (fun r : Fin d → ℝ ↦ f₁ (diag r) * (V r : ℂ)) =
        (fun r ↦ Complex.ofRealCLM ((f₁ (diag r)).re * V r)) +
          fun r ↦ Complex.ofRealCLM ((f₁ (diag r)).im * V r) * Complex.I from
      funext fun r ↦ by apply Complex.ext <;> simp]
    exact (Complex.ofRealCLM.integrable_comp hre.1).add
      ((Complex.ofRealCLM.integrable_comp him.1).mul_const Complex.I)
  have hg_congr : (fun r : Fin d → ℝ ↦ g r * (V r : ℂ)) =ᵐ[volume]
      fun r ↦ f₁ (diag r) * (V r : ℂ) := by filter_upwards [hg_ae_g₁] with r hr; rw [hr]
  change ∫ H, f H ∂μH = (dysonFlagUnitRatio β d : ℂ) * ∫ r, g r * (V r : ℂ) ∂volume
  rw [integral_congr_ae hf_ae_f₁, integral_congr_ae hg_congr,
    ← integral_re_add_im hf₁_int, ← integral_re_add_im hg₁_int]
  have hre_rhs : (∫ r, RCLike.re (f₁ (diag r) * (V r : ℂ)) ∂volume) =
      ∫ r, (f₁ (diag r)).re * V r ∂volume :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  have him_rhs : (∫ r, RCLike.im (f₁ (diag r) * (V r : ℂ)) ∂volume) =
      ∫ r, (f₁ (diag r)).im * V r ∂volume :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  change ((∫ H, (f₁ H).re ∂μH : ℝ) : ℂ) + (∫ H, (f₁ H).im ∂μH : ℝ) * RCLike.I = _
  rw [hre_rhs, him_rhs, hre.2, him.2]
  simp only [Complex.ofReal_mul, RCLike.I_to_complex, mul_add, mul_assoc]; rfl

end PaperLib.ProbabilityTheory

end
