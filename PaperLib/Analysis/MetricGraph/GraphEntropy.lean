module

public import PaperLib.Analysis.MetricGraph.GraphMap
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.NumberTheory.AlgebraicIntegers.WeakPerron
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

import PaperLib.Analysis.MetricGraph.Gluing
import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import PaperLib.Dynamics.TopologicalEntropy.Metric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Topological Entropy, Perron–Frobenius Growth, and Weak Perron Spectra on Metric Graphs

Topological entropy theory under standard Lean axioms for realizations of combinatorial graph
endomorphisms on finite connected rayless metric multigraphs `MetricGraph V E Empty`:
1. **Weak Perron spectral radii**: `Matrix.isWeakPerron_perronRoot_of_nonneg_int`.
2. **Perron root and total-variation growth**: `GraphMap.perronRoot`,
   `GraphMap.one_le_perronRoot_of_isNonCollapsing`, `GraphMap.tendsto_totalVariation_growth`.
3. **Alsedà–Llibre–Misiurewicz entropy formula**: `GraphMap.coverEntropy_eq_log_perronRoot`,
   `GraphMap.tendsto_totalVariation_coverEntropy`, `GraphMap.realCoverEntropy_eq_lim`.
4. **Uniform expanders & Perron–Frobenius**: `GraphMap.perronRoot_eq_of_isUniformExpander`,
   `GraphMap.coverEntropy_eq_log_of_isUniformExpander`,
   `GraphMap.exists_pos_mulVec_eq_smul_of_isErgodic`,
   `GraphMap.isWeakPerron_exp_entropy_of_isErgodic`.

## Main declarations

* `Matrix.isWeakPerron_perronRoot_of_nonneg_int`
* `GraphMap.perronRoot`, `GraphMap.perronRoot_def`, `GraphMap.perronRoot_nonneg`,
  `GraphMap.perronRoot_id`, `GraphMap.one_le_perronRoot_of_isNonCollapsing`,
  `GraphMap.tendsto_totalVariation_growth`
* `GraphMap.coverEntropy_eq_log_perronRoot`, `GraphMap.coverEntropy_toFun_eq_log_perronRoot`,
  `GraphMap.tendsto_totalVariation_coverEntropy`,
  `GraphMap.tendsto_totalVariation_toReal_coverEntropy`, `GraphMap.realCoverEntropy_eq_lim`
* `GraphMap.perronRoot_eq_of_isUniformExpander`,
  `GraphMap.coverEntropy_eq_log_of_isUniformExpander`,
  `GraphMap.coverEntropy_toFun_eq_log_of_isUniformExpander`
* `GraphMap.norm_le_perronRoot_of_mem_spectrum`, `GraphMap.perronRoot_pos_of_isErgodic`,
  `GraphMap.exists_pos_mulVec_eq_smul_of_isErgodic`, `GraphMap.isWeakPerron_perronRoot_of_one_lt`,
  `GraphMap.isWeakPerron_exp_entropy`, `GraphMap.isWeakPerron_exp_entropy_of_isErgodic`
* `exists_cycleGraph_uniformExpander_entropy_witness`,
  `exists_bouquetGraph_golden_entropy_witness`, `exists_zero_entropy_not_isWeakPerron_witness`

 Alsedà–Llibre–Misiurewicz, *Combinatorial Dynamics and
Entropy in Dimension One* (2nd ed., World Scientific, 2000); Lind–Marcus, *An Introduction to
Symbolic Dynamics and Coding* (2nd ed., Cambridge Univ. Press, 2021), §4.2, §4.5.
-/

@[expose] public section

open Filter
open scoped Matrix NNReal ENNReal Topology

namespace Matrix

private lemma perronRoot_transpose_aux {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    perronRoot Aᵀ = perronRoot A := by
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  rw [perronRoot_def, perronRoot_def, hmap, Matrix.spectralRadius_transpose]

/-- If `A : Matrix E E ℤ` is entrywise nonnegative and its real spectral radius `ρ = perronRoot`
satisfies `1 < ρ`, then `ρ` is a weak Perron number. -/
theorem isWeakPerron_perronRoot_of_nonneg_int {E : Type*} [Fintype E]
    {A : Matrix E E ℤ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : 1 < (A.map (Int.cast : ℤ → ℝ)).perronRoot) :
    ((A.map (Int.cast : ℤ → ℝ)).perronRoot).IsWeakPerron := by
  classical
  let A_R : Matrix E E ℝ := A.map (Int.cast : ℤ → ℝ)
  set ρ : ℝ := A_R.perronRoot
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hne : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    let _ : NormedRing (Matrix E E ℂ) := Matrix.linftyOpNormedRing
    have h0 : ρ = 0 := by
      rw [show ρ = A_R.perronRoot from rfl, perronRoot_eq_gelfandRadius,
        Subsingleton.elim (A_R.map Complex.ofReal) 0, gelfandRadius_zero]
    linarith
  have hA_R_nn : ∀ i j, 0 ≤ A_R i j := fun i j ↦ by
    dsimp [A_R]; exact_mod_cast hA i j
  obtain ⟨r, hr_nn, hspec_r, v, _, hv0, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA_R_nn
  have hr_eq : r = ρ := by
    have h := hspec_r.symm.trans (spectralRadius_map_ofReal_eq_ofReal_perronRoot A_R).symm
    exact (ENNReal.ofReal_eq_ofReal_iff hr_nn hρ_pos.le).mp h
  rw [hr_eq] at hAv
  have hspec_real : ρ ∈ spectrum ℝ A_R :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, hAv⟩
  have hroot_R : A_R.charpoly.IsRoot ρ := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec_real
  have hchar_R : A_R.charpoly = A.charpoly.map (algebraMap ℤ ℝ) := by
    simpa [A_R] using A.charpoly_map (algebraMap ℤ ℝ)
  have haeval_R : Polynomial.aeval ρ A.charpoly = 0 := by
    rwa [hchar_R, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hroot_R
  have hint : IsIntegral ℤ ρ := ⟨A.charpoly, A.charpoly_monic, haeval_R⟩
  have hdvd : minpoly ℤ ρ ∣ A.charpoly := minpoly.isIntegrallyClosed_dvd hint haeval_R
  refine Real.isWeakPerron_iff.mpr ⟨hρ, hint, fun γ hγ _ ↦ ?_⟩
  rw [hint.rootSet_minpoly_rat_eq, (minpoly.monic hint).mem_rootSet] at hγ
  have hγ_char : Polynomial.aeval γ A.charpoly = 0 :=
    Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hγ
  have hchar_C : (A_R.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℤ ℂ) := by
    have hmap : A_R.map Complex.ofReal = A.map (algebraMap ℤ ℂ) := by
      ext i j; simp [A_R]
    rw [hmap, ← Matrix.charpoly_map]
  have hγ_spec : γ ∈ spectrum ℂ (A_R.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar_C, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap]
    exact hγ_char
  have hnorm_le : (‖γ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A_R.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (A_R.map Complex.ofReal)) ↦ (‖z‖₊ : ℝ≥0∞))
      γ hγ_spec
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A_R, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff hρ_pos.le] at hnorm_le
  exact hnorm_le

end Matrix

namespace MetricGraph

namespace GraphMap

section SpectralAndTotalVariation

variable {V E : Type*} {G : MetricGraph V E Empty}

/-- The Perron root (real spectral radius) of the transition matrix of `f : GraphMap G G`. -/
noncomputable def perronRoot [Fintype E] [DecidableEq E] (f : GraphMap G G) : ℝ :=
  Matrix.perronRoot f.transitionMatrixReal

/-- Definitional characterization of `GraphMap.perronRoot`. -/
lemma perronRoot_def [Fintype E] [DecidableEq E] (f : GraphMap G G) :
    f.perronRoot = Matrix.perronRoot f.transitionMatrixReal := rfl

/-- The Perron root of any graph endomorphism is nonnegative. -/
theorem perronRoot_nonneg [Fintype E] [DecidableEq E] (f : GraphMap G G) :
    0 ≤ f.perronRoot :=
  Matrix.perronRoot_nonneg f.transitionMatrixReal

/-- Every non-collapsing graph endomorphism on a nonempty finite-edge graph has Perron root at
least `1`. -/
theorem one_le_perronRoot_of_isNonCollapsing [Fintype E] [DecidableEq E] [Nonempty E]
    {f : GraphMap G G} (hf : f.IsNonCollapsing) : 1 ≤ f.perronRoot := by
  rw [perronRoot_def, ← Matrix.perronRoot_transpose_aux]
  refine Matrix.le_perronRoot_of_le_rowSum (fun i j ↦ f.transitionMatrixReal_nonneg j i)
    zero_le_one fun j ↦ ?_
  calc (1 : ℝ) ≤ ((f.onEdge j).stepLength : ℝ) := by exact_mod_cast hf j
    _ = ∑ i : E, f.transitionMatrixReal.transpose j i := by
        simp only [Matrix.transpose_apply, transitionMatrixReal_apply]
        exact_mod_cast ((f.onEdge j).sum_edgeCount_eq_stepLength).symm

private lemma edgeLen_bounds [Finite E] [Nonempty E] (G : MetricGraph V E Empty) :
    ∃ ℓmin ℓmax : ℝ, 0 < ℓmin ∧ ℓmin ≤ ℓmax ∧ ∀ e : E, ℓmin ≤ G.edgeLen e ∧ G.edgeLen e ≤ ℓmax := by
  cases nonempty_fintype E
  refine ⟨Finset.univ.inf' Finset.univ_nonempty G.edgeLen,
    Finset.univ.sup' Finset.univ_nonempty G.edgeLen, ?_, ?_, fun e ↦ ?_⟩
  · rw [Finset.lt_inf'_iff]; exact fun e _ ↦ G.edgeLen_pos e
  · obtain ⟨e₀⟩ := ‹Nonempty E›
    exact (Finset.inf'_le G.edgeLen (Finset.mem_univ e₀)).trans
      (Finset.le_sup' G.edgeLen (Finset.mem_univ e₀))
  · exact ⟨Finset.inf'_le G.edgeLen (Finset.mem_univ e),
      Finset.le_sup' G.edgeLen (Finset.mem_univ e)⟩

private noncomputable def stepTotalVariation [Fintype E] (f : GraphMap G G) : ℝ :=
  ∑ e : E, ((f.onEdge e).stepLength : ℝ)

private noncomputable def stepTotalVariationNat [Fintype E] (f : GraphMap G G) : ℕ :=
  ∑ e : E, (f.onEdge e).stepLength

private lemma stepTotalVariationNat_def [Fintype E] (f : GraphMap G G) :
    f.stepTotalVariationNat = ∑ e : E, (f.onEdge e).stepLength := rfl

private lemma stepTotalVariationNat_cast [Fintype E] (f : GraphMap G G) :
    (f.stepTotalVariationNat : ℝ) = f.stepTotalVariation := by
  simp [stepTotalVariationNat, stepTotalVariation]

private lemma stepTotalVariation_eq_sum [Fintype E] [DecidableEq E] (f : GraphMap G G) :
    f.stepTotalVariation = ∑ j : E, ∑ i : E, f.transitionMatrixReal i j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [transitionMatrixReal_apply]
  exact_mod_cast ((f.onEdge j).sum_edgeCount_eq_stepLength).symm

private lemma stepTotalVariation_pow_eq_sum [Fintype E] [DecidableEq E] (f : GraphMap G G) (n : ℕ) :
    (f.pow n).stepTotalVariation = ∑ j : E, ∑ i : E, (f.transitionMatrixReal ^ n) i j := by
  rw [stepTotalVariation_eq_sum, transitionMatrixReal_pow]

private lemma totalVariation_between_step [Fintype E] [Nonempty E] (f : GraphMap G G) :
    ∃ ℓmin ℓmax : ℝ, 0 < ℓmin ∧ 0 < ℓmax ∧ ∀ n : ℕ,
      ℓmin * (f.pow n).stepTotalVariation ≤ (f.pow n).totalVariation ∧
      (f.pow n).totalVariation ≤ ℓmax * (f.pow n).stepTotalVariation := by
  classical
  obtain ⟨ℓmin, ℓmax, hmin_pos, hminmax, hbounds⟩ := edgeLen_bounds G
  refine ⟨ℓmin, ℓmax, hmin_pos, hmin_pos.trans_le hminmax, fun n ↦ ?_⟩
  rw [f.totalVariation_pow_eq_sum n, f.stepTotalVariation_pow_eq_sum n, Finset.mul_sum,
    Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩ <;>
    rw [Finset.mul_sum] <;> refine Finset.sum_le_sum fun i _ ↦ ?_
  · rw [mul_comm ((f.transitionMatrixReal ^ n) i j) (G.edgeLen i)]
    exact mul_le_mul_of_nonneg_right (hbounds i).1
      (Matrix.pow_apply_nonneg f.transitionMatrixReal_nonneg n i j)
  · rw [mul_comm ((f.transitionMatrixReal ^ n) i j) (G.edgeLen i)]
    exact mul_le_mul_of_nonneg_right (hbounds i).2
      (Matrix.pow_apply_nonneg f.transitionMatrixReal_nonneg n i j)

private lemma exists_mulVec_transpose_perronRoot [Fintype E] [DecidableEq E] [Nonempty E]
    (f : GraphMap G G) :
    ∃ v : E → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ f.transitionMatrixReal.transpose *ᵥ v = f.perronRoot • v := by
  obtain ⟨r, hr, hspec, v, hv, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg
    (A := f.transitionMatrixReal.transpose) (fun i j ↦ f.transitionMatrixReal_nonneg j i)
  have hreq : r = f.perronRoot := by
    have htr : spectralRadius ℂ (f.transitionMatrixReal.transpose.map Complex.ofReal) =
        ENNReal.ofReal f.perronRoot := by
      rw [perronRoot_def, ← Matrix.perronRoot_transpose_aux,
        Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
    exact (ENNReal.ofReal_eq_ofReal_iff hr (perronRoot_nonneg f)).mp (hspec.symm.trans htr)
  exact ⟨v, hv, hv0, hreq ▸ hAv⟩

private lemma mulVec_transpose_pow_perronRoot [Fintype E] [DecidableEq E]
    {f : GraphMap G G} {v : E → ℝ}
    (hv_eig : f.transitionMatrixReal.transpose *ᵥ v = f.perronRoot • v) (n : ℕ) :
    (f.transitionMatrixReal ^ n).transpose *ᵥ v = (f.perronRoot ^ n) • v := by
  rw [Matrix.transpose_pow]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul,
      _root_.pow_succ]

/-- **Exponential growth of total variation**: for any non-collapsing graph endomorphism `f` on a
nonempty finite-edge graph, `n⁻¹ * log ((f.pow n).totalVariation)` converges to
`Real.log f.perronRoot` as `n → ∞`. -/
theorem tendsto_totalVariation_growth [Fintype E] [DecidableEq E] [Nonempty E]
    {f : GraphMap G G} (hf : f.IsNonCollapsing) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log ((f.pow n).totalVariation))
      atTop (𝓝 (Real.log f.perronRoot)) := by
  have hρ_pos : 0 < f.perronRoot :=
    zero_lt_one.trans_le (f.one_le_perronRoot_of_isNonCollapsing hf)
  obtain ⟨ℓmin, ℓmax, hmin_pos, hmax_pos, htv⟩ := f.totalVariation_between_step
  obtain ⟨v, hv, hv0, hv_eig⟩ := f.exists_mulVec_transpose_perronRoot
  let v_max : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  let V_sum : ℝ := ∑ j : E, v j
  have hV_pos : 0 < V_sum := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    exact Finset.sum_pos' (fun j _ ↦ hv j) ⟨j₀, Finset.mem_univ j₀, (hv j₀).lt_of_ne' hj₀⟩
  have hv_max_pos : 0 < v_max := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    exact ((hv j₀).lt_of_ne' hj₀).trans_le (Finset.le_sup' v (Finset.mem_univ j₀))
  have hstep_ge : ∀ n : ℕ, (V_sum / v_max) * f.perronRoot ^ n ≤ (f.pow n).stepTotalVariation := by
    intro n
    have hmul : V_sum * f.perronRoot ^ n ≤ v_max * (f.pow n).stepTotalVariation := calc
      V_sum * f.perronRoot ^ n = ∑ j : E, f.perronRoot ^ n * v j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = ∑ j : E, ((f.transitionMatrixReal ^ n).transpose *ᵥ v) j := Finset.sum_congr rfl
          fun j _ ↦ by rw [mulVec_transpose_pow_perronRoot hv_eig n, Pi.smul_apply, smul_eq_mul]
      _ = ∑ j : E, ∑ i : E, (f.transitionMatrixReal ^ n) i j * v i :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : E, ∑ i : E, (f.transitionMatrixReal ^ n) i j * v_max :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' v (Finset.mem_univ i))
              (Matrix.pow_apply_nonneg f.transitionMatrixReal_nonneg n i j)
      _ = v_max * (f.pow n).stepTotalVariation := by
          rw [f.stepTotalVariation_pow_eq_sum n, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [div_mul_eq_mul_div, div_le_iff₀ hv_max_pos, mul_comm ((f.pow n).stepTotalVariation) v_max]
    exact hmul
  let c : ℝ := ℓmin * (V_sum / v_max)
  have hc_pos : 0 < c := mul_pos hmin_pos (div_pos hV_pos hv_max_pos)
  have htv_ge : ∀ n : ℕ, c * f.perronRoot ^ n ≤ (f.pow n).totalVariation := fun n ↦
    (show c * f.perronRoot ^ n = ℓmin * ((V_sum / v_max) * f.perronRoot ^ n) by
      dsimp [c]; ring).symm ▸ (mul_le_mul_of_nonneg_left (hstep_ge n) hmin_pos.le).trans (htv n).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC_pos, r, hr, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt
    (lt_mul_of_one_lt_right hρ_pos (Real.one_lt_exp_iff.mpr (half_pos hε)))
  have hlogr_lt : Real.log r < Real.log f.perronRoot + ε / 2 := (Real.log_lt_log hr.1 hr.2).trans_eq
    (by rw [← perronRoot_def, Real.log_mul hρ_pos.ne' (Real.exp_pos _).ne', Real.log_exp])
  let C' : ℝ := ℓmax * ((Fintype.card E : ℝ) ^ 2 * C)
  have hC'_pos : 0 < C' := by positivity
  have htv_le : ∀ n : ℕ, (f.pow n).totalVariation ≤ C' * r ^ n := fun n ↦ by
    have hsum_le : (f.pow n).stepTotalVariation ≤ (Fintype.card E : ℝ) ^ 2 * C * r ^ n := by
      rw [f.stepTotalVariation_pow_eq_sum n]
      calc ∑ j : E, ∑ i : E, (f.transitionMatrixReal ^ n) i j
          ≤ ∑ _j : E, ∑ _i : E, C * r ^ n := Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hbound n i j)
        _ = (Fintype.card E : ℝ) ^ 2 * C * r ^ n := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    exact (htv n).2.trans ((mul_le_mul_of_nonneg_left hsum_le hmax_pos.le).trans_eq (by
      dsimp [C']; ring))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).eventually (Metric.ball_mem_nhds 0 hε))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.log C')).eventually
      (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlo : Real.log c / n + Real.log f.perronRoot ≤
      (1 / (n : ℝ)) * Real.log ((f.pow n).totalVariation) := by
    have h1 := Real.log_le_log (mul_pos hc_pos (pow_pos hρ_pos n)) (htv_ge n)
    rw [Real.log_mul hc_pos.ne' (pow_pos hρ_pos n).ne', Real.log_pow] at h1
    exact (show Real.log c / n + Real.log f.perronRoot =
      1 / (n : ℝ) * (Real.log c + (n : ℝ) * Real.log f.perronRoot) by
        field_simp [hn_pos.ne']).symm ▸ mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hn_pos.le)
  have hhi : (1 / (n : ℝ)) * Real.log ((f.pow n).totalVariation) ≤
      Real.log C' / n + Real.log r := by
    have h1 := Real.log_le_log (totalVariation_pos_of_isNonCollapsing (hf.pow n)) (htv_le n)
    rw [Real.log_mul hC'_pos.ne' (pow_pos hr.1 n).ne', Real.log_pow] at h1
    exact (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hn_pos.le)).trans_eq (by
      field_simp [hn_pos.ne'])
  have hc_bd := Real.dist_eq (Real.log c / n) 0 ▸ Metric.mem_ball.mp
    (hN₁ n (le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hn))
  have hC'_bd := Real.dist_eq (Real.log C' / n) 0 ▸ Metric.mem_ball.mp
    (hN₂ n (le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hn))
  rw [sub_zero, abs_lt] at hc_bd hC'_bd
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end SpectralAndTotalVariation

/-! ### 2. Topological Entropy Upper and Lower Bounds (`thm:entropyOfGraphMaps`) -/

section TopologicalEntropyFormula

private lemma exists_edgeMap_eq_of_isPreconnected {V E : Type*} {G : MetricGraph V E Empty}
    [Finite E] [Fact G.IsPreconnected] [Nonempty E] (x : G.Point) :
    ∃ e : E, ∃ u ∈ Set.Icc 0 (G.edgeLen e), G.edgeMap e u = x := by
  have huniv : (Set.univ : Set G.Point) = G.compactCore :=
    G.univ_eq_compactCore_of_isCompactGraph Fact.out ⟨.inl (Classical.arbitrary E)⟩
      ⟨inferInstance, inferInstance⟩
  exact G.mem_compactCore_iff.mp (huniv ▸ Set.mem_univ x)

private lemma exists_interval_index {K : ℕ} (hK : 0 < K) (a : Fin (K + 1) → ℝ)
    {c₀ c₁ u : ℝ} (ha0 : a 0 = c₀) (ha1 : a ⟨K, Nat.lt_succ_self K⟩ = c₁) (hu0 : c₀ ≤ u)
    (hu1 : u ≤ c₁) : ∃ i : Fin K, a i.castSucc ≤ u ∧ u ≤ a i.succ := by
  classical
  let s : Finset (Fin K) := Finset.univ.filter fun i ↦ u ≤ a i.succ
  have hs_ne : s.Nonempty := ⟨⟨K - 1, Nat.sub_lt hK zero_lt_one⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hsucc : (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K).succ =
          ⟨K, Nat.lt_succ_self K⟩ := Fin.ext (by simp; omega)
      rw [hsucc, ha1]; exact hu1⟩⟩
  let i := s.min' hs_ne
  refine ⟨i, ?_, (Finset.mem_filter.mp (s.min'_mem hs_ne)).2⟩
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [show i.castSucc = 0 from Fin.ext hi0, ha0]; exact hu0
  · let ip : Fin K := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
    have hnot : ip ∉ s := fun hm ↦
      (Fin.mk_lt_mk.mpr (Nat.sub_lt hipos zero_lt_one)).not_ge (s.min'_le ip hm)
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    rw [← show ip.succ = i.castSucc from
      Fin.ext (by change i.1 - 1 + 1 = i.1; exact Nat.sub_add_cancel hipos)]
    exact hnot.le

private lemma exists_isMetricSpanning_bound {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {F : G.Point → G.Point} (hF : IsGraphMapRealization f F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, ∃ s : Finset G.Point,
      Dynamics.IsMetricSpanning F Set.univ n ε s ∧
        s.card ≤ 2 * Fintype.card E + (M + 1) * ∑ k ∈ Finset.range n,
          (f.pow k).stepTotalVariationNat := by
  classical
  obtain ⟨ℓmin, ℓmax, hmin_pos, hminmax, hbounds⟩ := edgeLen_bounds G
  have hmax_pos : 0 < ℓmax := hmin_pos.trans_le hminmax
  let M : ℕ := Nat.ceil (2 * ℓmax / ε) + 1
  have hM_pos : 1 ≤ M := Nat.le_add_left 1 _
  have hM_gt : 2 * ℓmax / ε < (M : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [M]; push_cast; linarith)
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hstep_lt : ∀ d : E, G.edgeLen d / (M : ℝ) < ε / 2 := fun d ↦
    ((div_le_div_of_nonneg_right (hbounds d).2 hM_real.le).trans_lt
      (div_lt_div_of_pos_left hmax_pos (div_pos (mul_pos two_pos hmax_pos) hε) hM_gt)).trans_eq
      (by field_simp [hmax_pos.ne', hε.ne'])
  refine ⟨M, hM_pos, fun n ↦ ?_⟩
  choose t ht_pos ht0 htl htmono hseg using fun (k : Fin n) (e : E) ↦ (hF.iterate k.1).2.2 e
  have hseg' : ∀ (k : Fin n) (e : E) (r : Fin ((f.pow k.1).onEdge e).stepLength), _ :=
    fun k e r ↦ hseg k e r
  choose φ hφc hφm hφ0 hφl hφeq using hseg'
  let grid (d : Dir E) (q : Fin (M + 1)) : ℝ := (q.1 : ℝ) / (M : ℝ) * G.edgeLen d.edge
  have hgrid_mem : ∀ d q, grid d q ∈ Set.Icc 0 (G.edgeLen d.edge) := fun d q ↦ by
    have hq1 : (q.1 : ℝ) / (M : ℝ) ≤ 1 :=
      (div_le_one hM_real).mpr (by exact_mod_cast Nat.le_of_lt_succ q.2)
    exact ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hM_real.le) (G.edgeLen_nonneg d.edge),
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 (G.edgeLen_nonneg d.edge)⟩
  have hex_pull : ∀ k e r q, ∃ w ∈ Set.Icc (t k e r.castSucc) (t k e r.succ),
      φ k e r w = grid (((f.pow k.1).onEdge e).steps.get r) q := fun k e r q ↦ by
    have hle := (htmono k e (Fin.castSucc_lt_succ (i := r))).le
    have himg := intermediate_value_Icc hle (hφc k e r)
    rw [hφ0 k e r, hφl k e r] at himg
    exact himg (hgrid_mem _ q)
  choose pull hpull_mem hpull_eq using hex_pull
  have hpull_zero : ∀ k e r, pull k e r 0 = t k e r.castSucc := fun k e r ↦
    (hφm k e r).injOn (hpull_mem k e r 0)
      (Set.left_mem_Icc.mpr (htmono k e (Fin.castSucc_lt_succ (i := r))).le)
      (by rw [hpull_eq k e r 0, hφ0 k e r]; simp [grid])
  let lapPts (k : Fin n) (e : E) (r : Fin ((f.pow k.1).onEdge e).stepLength) : Finset ℝ :=
    (Finset.univ : Finset (Fin (M + 1))).image (pull k e r)
  let edgePts (e : E) : Finset ℝ :=
    insert 0 (insert (G.edgeLen e)
      ((Finset.univ : Finset (Fin n)).biUnion fun k ↦
        (Finset.univ : Finset (Fin ((f.pow k.1).onEdge e).stepLength)).biUnion fun r ↦
          lapPts k e r))
  let s : Finset G.Point :=
    (Finset.univ : Finset E).biUnion fun e ↦ (edgePts e).image (G.edgeMap e)
  refine ⟨s, fun y _ ↦ ?_, ?_⟩
  · obtain ⟨e, u, hu, rfl⟩ := exists_edgeMap_eq_of_isPreconnected y
    let leSet : Finset ℝ := (edgePts e).filter (· ≤ u)
    have hle_ne : leSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hu.1⟩⟩
    let x₀ : ℝ := leSet.max' hle_ne
    have hx₀_mem := Finset.mem_filter.mp (leSet.max'_mem hle_ne)
    refine ⟨G.edgeMap e x₀, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_univ e, Finset.mem_image_of_mem _ hx₀_mem.1⟩), ?_⟩
    rw [Dynamics.mem_bowenBall_iff]
    intro k hk
    let k' : Fin n := ⟨k, hk⟩
    obtain ⟨r, hr_le_u, hu_le_r⟩ := exists_interval_index (ht_pos k' e) (t k' e)
      (ht0 k' e) (htl k' e) hu.1 hu.2
    have hpull0_mem : t k' e r.castSucc ∈ edgePts e := by
      rw [← hpull_zero k' e r]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨k', Finset.mem_univ k', Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩⟩))
    have htr_le_x₀ : t k' e r.castSucc ≤ x₀ :=
      Finset.le_max' leSet _ (Finset.mem_filter.mpr ⟨hpull0_mem, hr_le_u⟩)
    have hpull_last : pull k' e r ⟨M, Nat.lt_succ_self M⟩ = t k' e r.succ :=
      (hφm k' e r).injOn (hpull_mem k' e r ⟨M, Nat.lt_succ_self M⟩)
        (Set.right_mem_Icc.mpr (htmono k' e (Fin.castSucc_lt_succ (i := r))).le)
        (by rw [hpull_eq k' e r ⟨M, Nat.lt_succ_self M⟩, hφl k' e r]; simp [grid, hM_real.ne'])
    obtain ⟨q, hq_le_u, hu_le_q⟩ := exists_interval_index hM_pos (pull k' e r)
      (hpull_zero k' e r) hpull_last hr_le_u hu_le_r
    have hpull_mem_edgePts : pull k' e r q.castSucc ∈ edgePts e :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨k', Finset.mem_univ k', Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_image_of_mem _ (Finset.mem_univ q.castSucc)⟩⟩))
    have hq_le_x₀ : pull k' e r q.castSucc ≤ x₀ :=
      Finset.le_max' leSet _ (Finset.mem_filter.mpr ⟨hpull_mem_edgePts, hq_le_u⟩)
    have hx₀_Icc : x₀ ∈ Set.Icc (t k' e r.castSucc) (t k' e r.succ) :=
      ⟨htr_le_x₀, hx₀_mem.2.trans hu_le_r⟩
    have hu_Icc : u ∈ Set.Icc (t k' e r.castSucc) (t k' e r.succ) := ⟨hr_le_u, hu_le_r⟩
    let d := ((f.pow k'.1).onEdge e).steps.get r
    have hφ_x₀_ge : grid d q.castSucc ≤ φ k' e r x₀ := by
      rw [← hpull_eq k' e r q.castSucc]
      exact (hφm k' e r).monotoneOn (hpull_mem k' e r q.castSucc) hx₀_Icc hq_le_x₀
    have hφ_x₀_le : φ k' e r x₀ ≤ φ k' e r u :=
      (hφm k' e r).monotoneOn hx₀_Icc hu_Icc hx₀_mem.2
    have hφ_u_le : φ k' e r u ≤ grid d q.succ := by
      rw [← hpull_eq k' e r q.succ]
      exact (hφm k' e r).monotoneOn hu_Icc (hpull_mem k' e r q.succ) hu_le_q
    have hdiff : |φ k' e r x₀ - φ k' e r u| ≤ G.edgeLen d.edge / (M : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hφ_x₀_le)]
      calc φ k' e r u - φ k' e r x₀
          ≤ grid d q.succ - grid d q.castSucc := sub_le_sub hφ_u_le hφ_x₀_ge
        _ = G.edgeLen d.edge / (M : ℝ) := by dsimp [grid]; simp; ring
    calc dist (F^[k] (G.edgeMap e u)) (F^[k] (G.edgeMap e x₀))
        = dist (G.dirEdgeMap d (φ k' e r u)) (G.dirEdgeMap d (φ k' e r x₀)) := by
          rw [hφeq k' e r u hu_Icc, hφeq k' e r x₀ hx₀_Icc]
      _ ≤ |φ k' e r x₀ - φ k' e r u| := G.dist_dirEdgeMap_le d _ _
      _ ≤ G.edgeLen d.edge / (M : ℝ) := hdiff
      _ < ε / 2 := hstep_lt d.edge
      _ < ε := half_lt_self hε
  · calc s.card ≤ ∑ e : E, ((edgePts e).image (G.edgeMap e)).card := Finset.card_biUnion_le
      _ ≤ ∑ e : E, (edgePts e).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ e : E, (2 + ∑ k : Fin n, (M + 1) * ((f.pow k.1).onEdge e).stepLength) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hcard1 : (edgePts e).card ≤ 2 + (Finset.univ.biUnion fun k : Fin n ↦
              Finset.univ.biUnion fun r : Fin ((f.pow k.1).onEdge e).stepLength ↦
                lapPts k e r).card :=
            (Finset.card_insert_le _ _).trans (by
              have h2 := Finset.card_insert_le (G.edgeLen e)
                (Finset.univ.biUnion fun k : Fin n ↦
                  Finset.univ.biUnion fun r : Fin ((f.pow k.1).onEdge e).stepLength ↦
                    lapPts k e r)
              omega)
          refine hcard1.trans (Nat.add_le_add_left (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun k _ ↦ Finset.card_biUnion_le.trans ?_)) 2)
          calc ∑ r : Fin ((f.pow k.1).onEdge e).stepLength, (lapPts k e r).card
              ≤ ∑ _r : Fin ((f.pow k.1).onEdge e).stepLength, (M + 1) :=
                Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans_eq (Finset.card_fin _)
            _ = (M + 1) * ((f.pow k.1).onEdge e).stepLength := by simp [Finset.sum_const, mul_comm]
      _ = 2 * Fintype.card E + (M + 1) * ∑ k ∈ Finset.range n,
            (f.pow k).stepTotalVariationNat := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_comm (Fintype.card E) 2]
          congr 1; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; congr 1
          exact Fin.sum_univ_eq_sum_range (fun k ↦ (f.pow k).stepTotalVariationNat) n

private lemma coverEntropy_le_log_perronRoot {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {F : G.Point → G.Point} (hF : IsGraphMapRealization f F) :
    Dynamics.coverEntropy F Set.univ ≤ (Real.log f.perronRoot : EReal) := by
  have hρ1 : 1 ≤ f.perronRoot := f.one_le_perronRoot_of_isNonCollapsing hF.isNonCollapsing
  have hρ_pos : 0 < f.perronRoot := zero_lt_one.trans_le hρ1
  have hle_gt : ∀ θ : ℝ, f.perronRoot < θ →
      Dynamics.coverEntropy F Set.univ ≤ (Real.log θ : EReal) := by
    intro θ hθ
    obtain ⟨C, hC_pos, r, hr, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hθ
    let r₁ : ℝ := max r ((1 + θ) / 2)
    have hr₁_gt1 : 1 < r₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hr₁_lt : r₁ < θ := max_lt hr.2 (by linarith)
    have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt1
    rw [Dynamics.coverEntropy_eq_sSup_metricSpan, sSup_image]
    refine iSup₂_le fun ε hε ↦ ?_
    obtain ⟨M, _, hspan⟩ := exists_isMetricSpanning_bound hF hε
    let K_step : ℝ := (Fintype.card E : ℝ) ^ 2 * C
    let K : ℝ := 2 * (Fintype.card E : ℝ) + (M + 1 : ℝ) * K_step / (r₁ - 1)
    have hK_pos : 0 < K := by
      have h1 : (0 : ℝ) < 2 * (Fintype.card E : ℝ) := by positivity
      have h2 : 0 ≤ (M + 1 : ℝ) * K_step / (r₁ - 1) :=
        div_nonneg (mul_nonneg (by positivity) (by positivity)) (sub_pos.mpr hr₁_gt1).le
      linarith
    have hev : ∀ n : ℕ, (Dynamics.metricSpanMincard F Set.univ n ε : ℝ≥0∞) ≤
        ENNReal.ofReal K * (ENNReal.ofReal r₁) ^ n := fun n ↦ by
      obtain ⟨s, hs_span, hs_card⟩ := hspan n
      refine (show (Dynamics.metricSpanMincard F Set.univ n ε : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) by
        exact_mod_cast (iInf₂_le s hs_span :
          Dynamics.metricSpanMincard F Set.univ n ε ≤ s.card)).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr₁_pos.le,
        ← ENNReal.ofReal_mul hK_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_le : ∑ k ∈ Finset.range n, (f.pow k).stepTotalVariation ≤
          K_step * (r₁ ^ n / (r₁ - 1)) := by
        have hterm : ∀ k ∈ Finset.range n, (f.pow k).stepTotalVariation ≤ K_step * r₁ ^ k :=
          fun k _ ↦ by
            rw [f.stepTotalVariation_pow_eq_sum k]
            calc ∑ j : E, ∑ i : E, (f.transitionMatrixReal ^ k) i j
                ≤ ∑ _j : E, ∑ _i : E, C * r ^ k := Finset.sum_le_sum fun j _ ↦
                  Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hbound k i j)
              _ = K_step * r ^ k := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K_step]; ring
              _ ≤ K_step * r₁ ^ k := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hr.1.le (le_max_left _ _) k) (by positivity)
        calc ∑ k ∈ Finset.range n, (f.pow k).stepTotalVariation
            ≤ K_step * ∑ k ∈ Finset.range n, r₁ ^ k :=
              (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
          _ = K_step * ((r₁ ^ n - 1) / (r₁ - 1)) := by rw [geom_sum_eq hr₁_gt1.ne']
          _ ≤ K_step * (r₁ ^ n / (r₁ - 1)) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hr₁_gt1).le)
              (by positivity)
      calc (s.card : ℝ)
          ≤ 2 * (Fintype.card E : ℝ) +
              (M + 1 : ℝ) * ∑ k ∈ Finset.range n, (f.pow k).stepTotalVariation := by
            have hcast : (s.card : ℝ) ≤ ((2 * Fintype.card E + (M + 1) * ∑ k ∈ Finset.range n,
                (f.pow k).stepTotalVariationNat : ℕ) : ℝ) := by exact_mod_cast hs_card
            simpa [stepTotalVariationNat_cast] using hcast
        _ ≤ 2 * (Fintype.card E : ℝ) * r₁ ^ n +
              (M + 1 : ℝ) * (K_step * (r₁ ^ n / (r₁ - 1))) :=
            add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr₁_gt1.le))
              (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        _ = K * r₁ ^ n := by dsimp [K]; ring
    refine (ExpGrowth.expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top
      (Eventually.of_forall hev)).trans ?_
    rw [ExpGrowth.expGrowthSup_pow, ENNReal.log_ofReal_of_pos hr₁_pos]
    exact EReal.coe_le_coe_iff.mpr (Real.log_le_log hr₁_pos hr₁_lt.le)
  have htend : Tendsto (fun k : ℕ ↦ (Real.log (f.perronRoot + 1 / (k + 1 : ℝ)) : EReal))
      atTop (𝓝 (Real.log f.perronRoot : EReal)) := by
    refine EReal.tendsto_coe.mpr ((Real.continuousAt_log hρ_pos.ne').tendsto.comp ?_)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := f.perronRoot)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto' htend fun k ↦ hle_gt _ (by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith)

private lemma walk_edgeCount_eq_card_filter_steps {V E : Type*} {G : MetricGraph V E Empty}
    [DecidableEq E] {u v : V} (w : G.Walk u v) (i : E) :
    w.edgeCount i =
      (Finset.univ.filter fun r : Fin w.steps.length ↦ (w.steps.get r).edge = i).card := by
  induction w with
  | nil _ =>
    rw [Walk.edgeCount_nil, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _; exact Fin.elim0 r
  | consFwd e hs ht p ih =>
    rw [Walk.edgeCount_consFwd, ih, Finset.card_filter, Finset.card_filter]
    change (if e = i then 1 else 0) + ∑ r : Fin p.steps.length, _ =
      ∑ r : Fin (p.steps.length + 1), _
    rw [Fin.sum_univ_succ]; simp only [Walk.steps_consFwd]; rfl
  | consBwd e ht hs p ih =>
    rw [Walk.edgeCount_consBwd, ih, Finset.card_filter, Finset.card_filter]
    change (if e = i then 1 else 0) + ∑ r : Fin p.steps.length, _ =
      ∑ r : Fin (p.steps.length + 1), _
    rw [Fin.sum_univ_succ]; simp only [Walk.steps_consBwd]; rfl

private abbrev InteriorLap {V E : Type*} {G : MetricGraph V E Empty} (g : GraphMap G G) :
    Type _ :=
  Σ e : E, {r : Fin (g.onEdge e).stepLength // 1 ≤ r.1 ∧ r.1 + 1 < (g.onEdge e).stepLength}

private lemma exists_interior_lap_system {V E : Type*} {G : MetricGraph V E Empty}
    [Finite E] [Nonempty E] [Fact G.IsPreconnected]
    {g : GraphMap G G} {T : G.Point → G.Point} (hT : IsGraphMapRealization g T) :
    ∃ (lapSet : InteriorLap g → Set G.Point),
      (∀ p, (lapSet p).Nonempty) ∧ (∀ p, IsCompact (lapSet p)) ∧
      Pairwise (fun p₁ p₂ ↦ Disjoint (lapSet p₁) (lapSet p₂)) ∧
      (∀ p₁ p₂ : InteriorLap g,
        ((g.onEdge p₁.1).steps.get p₁.2.1).edge = p₂.1 → lapSet p₂ ⊆ T '' lapSet p₁) := by
  classical
  cases nonempty_fintype E
  choose t ht_pos ht0 htl htmono hseg using fun e : E ↦ hT.2.2 e
  let edgeGap (e : E) : ℝ :=
    min (t e ⟨1, Nat.succ_lt_succ (ht_pos e)⟩)
      (G.edgeLen e - t e ⟨(g.onEdge e).stepLength - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)
  have hedgeGap_pos : ∀ e : E, 0 < edgeGap e := fun e ↦ lt_min
    (by rw [← ht0 e]; exact htmono e (Fin.mk_lt_mk.mpr zero_lt_one))
    (sub_pos.mpr (by
      rw [← htl e]; exact htmono e (Fin.mk_lt_mk.mpr (Nat.sub_lt (ht_pos e) zero_lt_one))))
  let c : ℝ := (1 / 3 : ℝ) * Finset.univ.inf' Finset.univ_nonempty edgeGap
  have hc_pos : 0 < c :=
    mul_pos (by norm_num) ((Finset.lt_inf'_iff _).mpr fun e _ ↦ hedgeGap_pos e)
  have hc_bounds : ∀ e : E, 3 * c ≤ t e ⟨1, Nat.succ_lt_succ (ht_pos e)⟩ ∧
      t e ⟨(g.onEdge e).stepLength - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ ≤ G.edgeLen e - 3 * c ∧
      3 * c ≤ G.edgeLen e := fun e ↦ by
    have hgap : 3 * c ≤ edgeGap e := by
      have hinf := Finset.inf'_le edgeGap (Finset.mem_univ e); dsimp [c]; linarith
    have hmin1 := hgap.trans (min_le_left _ _)
    have hmin2 := hgap.trans (min_le_right _ _)
    have hleL : t e ⟨1, Nat.succ_lt_succ (ht_pos e)⟩ ≤ G.edgeLen e := by
      rw [← htl e]; exact (htmono e).monotone (Fin.mk_le_mk.mpr (ht_pos e))
    exact ⟨hmin1, by linarith, hmin1.trans hleL⟩
  have hseg' : ∀ p : InteriorLap g, _ := fun p ↦ hseg p.1 p.2.1
  choose φ hφc hφm hφ0 hφl hφeq using hseg'
  have hex_ab : ∀ p : InteriorLap g, ∃ a b : ℝ,
      t p.1 p.2.1.castSucc < a ∧ a < b ∧ b < t p.1 p.2.1.succ ∧
      φ p a = c ∧ φ p b = G.edgeLen ((g.onEdge p.1).steps.get p.2.1).edge - c := fun p ↦ by
    let d := (g.onEdge p.1).steps.get p.2.1
    have hle := (htmono p.1 (Fin.castSucc_lt_succ (i := p.2.1))).le
    have h3c := (hc_bounds d.edge).2.2
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc hle (hφc p) (show c ∈ _ by
      rw [hφ0 p, hφl p]; exact ⟨hc_pos.le, by linarith⟩)
    obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hle (hφc p)
      (show G.edgeLen d.edge - c ∈ _ by rw [hφ0 p, hφl p]; exact ⟨by linarith, by linarith⟩)
    have ha_gt : t p.1 p.2.1.castSucc < a := (eq_or_lt_of_le ha_mem.1).elim
      (fun heq ↦ by exfalso; rw [← heq, hφ0 p] at ha_eq; linarith) _root_.id
    have hab : a < b := by
      have hφ_lt : φ p a < φ p b := by rw [ha_eq, hb_eq]; linarith
      by_contra hba; exact hφ_lt.not_ge ((hφm p).monotoneOn hb_mem ha_mem (not_lt.mp hba))
    have hb_lt : b < t p.1 p.2.1.succ := (eq_or_lt_of_le hb_mem.2).elim
      (fun heq ↦ by exfalso; rw [heq, hφl p] at hb_eq; linarith) _root_.id
    exact ⟨a, b, ha_gt, hab, hb_lt, ha_eq, hb_eq⟩
  choose a b ha_gt hab hb_lt ha_eq hb_eq using hex_ab
  let lapSet (p : InteriorLap g) : Set G.Point := G.edgeMap p.1 '' Set.Icc (a p) (b p)
  have hlap_sub_Ioo : ∀ p : InteriorLap g,
      Set.Icc (a p) (b p) ⊆ Set.Ioo (t p.1 p.2.1.castSucc) (t p.1 p.2.1.succ) := fun p u hu ↦
    ⟨(ha_gt p).trans_le hu.1, hu.2.trans_lt (hb_lt p)⟩
  have hlap_sub_open : ∀ p : InteriorLap g,
      Set.Icc (a p) (b p) ⊆ Set.Ioo 0 (G.edgeLen p.1) := fun p u hu ↦
    ⟨(by rw [← ht0 p.1]; exact (htmono p.1).monotone (Fin.zero_le _) :
        0 ≤ t p.1 p.2.1.castSucc).trans_lt (hlap_sub_Ioo p hu).1,
      (hlap_sub_Ioo p hu).2.trans_le (by
        rw [← htl p.1]; exact (htmono p.1).monotone (Fin.le_last _))⟩
  refine ⟨lapSet, fun p ↦ ⟨G.edgeMap p.1 (a p), a p, ⟨le_rfl, (hab p).le⟩, rfl⟩,
    fun p ↦ isCompact_Icc.image (G.continuous_edgeMap p.1), ?_, ?_⟩
  · intro p₁ p₂ hne; rw [Set.disjoint_left]; rintro x ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hx₂⟩
    by_cases he : p₁.1 = p₂.1
    · rcases p₁ with ⟨e₁, ⟨r₁, hr₁⟩⟩; rcases p₂ with ⟨e₂, ⟨r₂, hr₂⟩⟩; dsimp at he; subst he
      have hp_ne : r₁.1 ≠ r₂.1 := fun hval ↦
        hne (congrArg (Sigma.mk e₁) (Subtype.ext (Fin.ext hval)))
      have hu_eq : u₁ = u₂ := by
        rw [G.edgeMap_of_mem_Ioo e₁ (hlap_sub_open ⟨e₁, ⟨r₁, hr₁⟩⟩ hu₁),
          G.edgeMap_of_mem_Ioo e₁ (hlap_sub_open ⟨e₁, ⟨r₂, hr₂⟩⟩ hu₂)] at hx₂
        injection hx₂ with _ hsub; exact Subtype.mk.inj hsub.symm
      rcases lt_or_gt_of_ne hp_ne with hlt | hlt
      · have h1 := (hlap_sub_Ioo ⟨e₁, ⟨r₁, hr₁⟩⟩ hu₁).2
        have h2 : t e₁ r₁.succ ≤ t e₁ r₂.castSucc :=
          (htmono e₁).monotone (show r₁.succ ≤ r₂.castSucc from Nat.succ_le_of_lt hlt)
        have h3 := (hlap_sub_Ioo ⟨e₁, ⟨r₂, hr₂⟩⟩ hu₂).1; linarith
      · have h1 := (hlap_sub_Ioo ⟨e₁, ⟨r₂, hr₂⟩⟩ hu₂).2
        have h2 : t e₁ r₂.succ ≤ t e₁ r₁.castSucc :=
          (htmono e₁).monotone (show r₂.succ ≤ r₁.castSucc from Nat.succ_le_of_lt hlt)
        have h3 := (hlap_sub_Ioo ⟨e₁, ⟨r₁, hr₁⟩⟩ hu₁).1; linarith
    · have hx₁_open : G.edgeMap p₁.1 u₁ ∈ G.openEdgeSet p₁.1 := by
        rw [G.edgeMap_of_mem_Ioo p₁.1 (hlap_sub_open p₁ hu₁)]; exact G.edge_mem_openEdgeSet _ _
      have hx₂_open : G.edgeMap p₂.1 u₂ ∈ G.openEdgeSet p₂.1 := by
        rw [G.edgeMap_of_mem_Ioo p₂.1 (hlap_sub_open p₂ hu₂)]; exact G.edge_mem_openEdgeSet _ _
      rw [← hx₂] at hx₁_open
      exact Set.disjoint_left.mp (G.disjoint_openEdgeSet he) hx₁_open hx₂_open
  · intro p₁ p₂ htarget x hx; obtain ⟨u, hu, rfl⟩ := hx
    have hu_t : u ∈ Set.Icc (t p₂.1 p₂.2.1.castSucc) (t p₂.1 p₂.2.1.succ) :=
      ⟨(ha_gt p₂).le.trans hu.1, hu.2.trans (hb_lt p₂).le⟩
    have hu_ge_c : c ≤ u := by
      have h1 := (hc_bounds p₂.1).1.trans ((htmono p₂.1).monotone
        (show ⟨1, Nat.succ_lt_succ (ht_pos p₂.1)⟩ ≤ p₂.2.1.castSucc from p₂.2.2.1))
      linarith [hu_t.1]
    have hu_le_c : u ≤ G.edgeLen p₂.1 - c := by
      have h1 := ((htmono p₂.1).monotone (show p₂.2.1.succ ≤ ⟨(g.onEdge p₂.1).stepLength - 1,
        Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ from by
          change p₂.2.1.1 + 1 ≤ (g.onEdge p₂.1).stepLength - 1; have := p₂.2.2.2; omega)).trans
        (hc_bounds p₂.1).2.1
      linarith [hu_t.2]
    let d := (g.onEdge p₁.1).steps.get p₁.2.1
    let u' : ℝ := if d.isFwd then u else G.edgeLen p₂.1 - u
    have hu'_mem : u' ∈ Set.Icc (φ p₁ (a p₁)) (φ p₁ (b p₁)) := by
      rw [ha_eq p₁, hb_eq p₁, htarget]; dsimp [u']; split_ifs
      · exact ⟨hu_ge_c, hu_le_c⟩
      · exact ⟨by linarith, by linarith⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (hab p₁).le
      ((hφc p₁).mono fun w hw ↦ ⟨(ha_gt p₁).le.trans hw.1, hw.2.trans (hb_lt p₁).le⟩) hu'_mem
    refine ⟨G.edgeMap p₁.1 w, ⟨w, hw_mem, rfl⟩, ?_⟩
    rw [hφeq p₁ w ⟨(ha_gt p₁).le.trans hw_mem.1, hw_mem.2.trans (hb_lt p₁).le⟩, hw_eq,
      G.dirEdgeMap_def]
    dsimp [u', d]; rw [htarget]
    cases d.isFwd
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; ring
    · simp only [↓reduceIte]

private lemma exists_sep_dist {ι X : Type*} [Finite ι] [MetricSpace X]
    {K : ι → Set X} (hne : ∀ i, (K i).Nonempty) (hcomp : ∀ i, IsCompact (K i))
    (hdisj : Pairwise fun i j ↦ Disjoint (K i) (K j)) (h2 : ∃ i j : ι, i ≠ j) :
    ∃ δ > 0, ∀ i j : ι, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, δ ≤ dist x y := by
  classical
  cases nonempty_fintype ι
  let pairs : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨i, j, hij⟩ := h2; exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have hex_pair : ∀ p : ι × ι, p ∈ pairs → ∃ δ > 0, ∀ x ∈ K p.1, ∀ y ∈ K p.2, δ ≤ dist x y := by
    rintro ⟨i, j⟩ hp
    obtain ⟨⟨x₀, y₀⟩, hx₀y₀, hmin⟩ := ((hcomp i).prod (hcomp j)).exists_isMinOn
      ((hne i).prod (hne j)) continuous_dist.continuousOn
    have hxy_ne : x₀ ≠ y₀ := fun hxy ↦
      Set.disjoint_left.mp (hdisj (Finset.mem_filter.mp hp).2) hx₀y₀.1 (hxy ▸ hx₀y₀.2)
    exact ⟨dist x₀ y₀, dist_pos.mpr hxy_ne, fun x hx y hy ↦ hmin (Set.mk_mem_prod hx hy)⟩
  choose! δ hδ_pos hδ_le using hex_pair
  refine ⟨pairs.inf' hpairs_ne δ, (Finset.lt_inf'_iff _).mpr fun p hp ↦ hδ_pos p hp,
    fun i j hij x hx y hy ↦ ?_⟩
  have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  exact (Finset.inf'_le δ hp).trans (hδ_le (i, j) hp x hx y hy)

private noncomputable def interiorStepSet {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] (g : GraphMap G G) (S_fin : Finset E) (i j : S_fin) :
    Finset (InteriorLap g) :=
  Finset.univ.filter fun p ↦ p.1 = j.1 ∧ ((g.onEdge p.1).steps.get p.2.1).edge = i.1

@[simp]
private lemma mem_interiorStepSet_iff {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] (g : GraphMap G G) (S_fin : Finset E) (i j : S_fin)
    (p : InteriorLap g) :
    p ∈ interiorStepSet g S_fin i j ↔
      p.1 = j.1 ∧ ((g.onEdge p.1).steps.get p.2.1).edge = i.1 := by
  simp [interiorStepSet]

private noncomputable def validWords {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] (g : GraphMap G G) (k : ℕ) : Finset (Fin k → InteriorLap g) :=
  Finset.univ.filter fun ω ↦ ∀ j : Fin (k - 1),
    ((g.onEdge (ω ⟨j.1, by have := j.2; omega⟩).1).steps.get
      (ω ⟨j.1, by have := j.2; omega⟩).2.1).edge = (ω ⟨j.1 + 1, by have := j.2; omega⟩).1

@[simp]
private lemma mem_validWords_iff {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] (g : GraphMap G G) (k : ℕ) (ω : Fin k → InteriorLap g) :
    ω ∈ validWords g k ↔ ∀ j : Fin (k - 1),
      ((g.onEdge (ω ⟨j.1, by have := j.2; omega⟩).1).steps.get
        (ω ⟨j.1, by have := j.2; omega⟩).2.1).edge = (ω ⟨j.1 + 1, by have := j.2; omega⟩).1 := by
  simp [validWords]

private noncomputable def targetedWords {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] (g : GraphMap G G) (S_fin : Finset E) (k : ℕ) (hk : 0 < k)
    (j₀ i₀ : S_fin) : Finset (Fin k → InteriorLap g) :=
  (validWords g k).filter fun ω ↦
    (ω ⟨0, hk⟩).1 = j₀.1 ∧
      ((g.onEdge (ω ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩).1).steps.get
        (ω ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩).2.1).edge = i₀.1

@[simp]
private lemma mem_targetedWords_iff {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] (g : GraphMap G G) (S_fin : Finset E) (k : ℕ) (hk : 0 < k)
    (j₀ i₀ : S_fin) (ω : Fin k → InteriorLap g) :
    ω ∈ targetedWords g S_fin k hk j₀ i₀ ↔
      ω ∈ validWords g k ∧ (ω ⟨0, hk⟩).1 = j₀.1 ∧
        ((g.onEdge (ω ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩).1).steps.get
          (ω ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩).2.1).edge = i₀.1 := by
  simp [targetedWords]

private lemma interiorMatrix_pow_bounds {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] {f : GraphMap G G} {v : E → ℝ} (hv : 0 ≤ v)
    (hv_eig : f.transitionMatrixReal.transpose *ᵥ v = f.perronRoot • v)
    {S_fin : Finset E} (hS_ne : S_fin.Nonempty) (hv_pos : ∀ e ∈ S_fin, 0 < v e)
    (hv_zero : ∀ e ∉ S_fin, v e = 0)
    (m : ℕ) {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ_eq : μ = f.perronRoot ^ m - 2 * S_fin.sup' hS_ne v / S_fin.inf' hS_ne v) :
    ∀ k : ℕ, 0 < k →
      (S_fin.inf' hS_ne v / S_fin.sup' hS_ne v) * μ ^ k ≤
        ((validWords (f.pow m) k).card : ℝ) := by
  let g := f.pow m
  let v_min := S_fin.inf' hS_ne v
  let v_max := S_fin.sup' hS_ne v
  have hv_min_pos : 0 < v_min := (Finset.lt_inf'_iff _).mpr hv_pos
  have hv_max_pos : 0 < v_max :=
    (hv_pos _ hS_ne.choose_spec).trans_le (Finset.le_sup' v hS_ne.choose_spec)
  let B : Matrix S_fin S_fin ℝ := Matrix.of fun i j ↦ ((interiorStepSet g S_fin i j).card : ℝ)
  have hB_nn : ∀ i j : S_fin, 0 ≤ B i j := fun _ _ ↦ Nat.cast_nonneg _
  have hB_row : ∀ j : S_fin, μ * v j.1 ≤ ∑ i : S_fin, v i.1 * B i j := fun j ↦ by
    have hv_pow : ∑ i : E, v i * (f.transitionMatrixReal ^ m) i j.1 =
        f.perronRoot ^ m * v j.1 := by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using
        congrFun (mulVec_transpose_pow_perronRoot hv_eig m) j.1
    have hsum_S : ∑ i : S_fin, v i.1 * (f.transitionMatrixReal ^ m) i.1 j.1 =
        f.perronRoot ^ m * v j.1 := by
      have hS_eq : ∑ i : S_fin, v i.1 * (f.transitionMatrixReal ^ m) i.1 j.1 =
          ∑ i ∈ S_fin, v i * (f.transitionMatrixReal ^ m) i j.1 :=
        Finset.sum_coe_sort S_fin (fun i ↦ v i * (f.transitionMatrixReal ^ m) i j.1)
      rw [hS_eq, ← hv_pow]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [hv_zero i hi, zero_mul]
    let A_all : Finset (Fin (g.onEdge j.1).steps.length) := Finset.univ
    let A_int : Finset (Fin (g.onEdge j.1).steps.length) :=
      A_all.filter fun r ↦ 1 ≤ r.1 ∧ r.1 + 1 < (g.onEdge j.1).stepLength
    have hdiff_card : (A_all \ A_int).card ≤ 2 := by
      have hsub : A_all \ A_int ⊆
          (Finset.univ.filter fun r : Fin (g.onEdge j.1).steps.length ↦ r.1 = 0) ∪
          (Finset.univ.filter fun r : Fin (g.onEdge j.1).steps.length ↦
            r.1 + 1 = (g.onEdge j.1).stepLength) := fun r hr ↦ by
        simp only [Finset.mem_sdiff, A_all, A_int, Finset.mem_filter, Finset.mem_univ,
          true_and, not_and, not_lt, Finset.mem_union] at hr ⊢
        exact (Nat.eq_zero_or_pos r.1).elim Or.inl fun hpos ↦
          Or.inr (le_antisymm (Nat.succ_le_of_lt r.2) (hr hpos))
      have hc1 : (Finset.univ.filter fun r : Fin (g.onEdge j.1).steps.length ↦
          r.1 = 0).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext <| by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact ha.trans hb.symm
      have hc2 : (Finset.univ.filter fun r : Fin (g.onEdge j.1).steps.length ↦
          r.1 + 1 = (g.onEdge j.1).stepLength).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext <| by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hM_eq : ∀ i : S_fin, ((f.transitionMatrixReal ^ m) i.1 j.1 : ℝ) =
        B i j + (((A_all \ A_int).filter fun r ↦
          ((g.onEdge j.1).steps.get r).edge = i.1).card : ℝ) := fun i ↦ by
      have hm_nat := walk_edgeCount_eq_card_filter_steps (g.onEdge j.1) i.1
      have hpart : (Finset.univ.filter fun r : Fin (g.onEdge j.1).steps.length ↦
            ((g.onEdge j.1).steps.get r).edge = i.1).card =
          (A_int.filter fun r ↦ ((g.onEdge j.1).steps.get r).edge = i.1).card +
          ((A_all \ A_int).filter fun r ↦ ((g.onEdge j.1).steps.get r).edge = i.1).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun r h₁ h₂ ↦ by
          simp only [Finset.mem_filter, Finset.mem_sdiff] at h₁ h₂; exact h₂.1.2 h₁.1),
          ← Finset.filter_union, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hB_eq : (interiorStepSet g S_fin i j).card =
          (A_int.filter fun r ↦ ((g.onEdge j.1).steps.get r).edge = i.1).card :=
        Finset.card_bij
          (fun p hp ↦ Fin.cast (congrArg (fun e ↦ (g.onEdge e).steps.length)
            ((mem_interiorStepSet_iff g S_fin i j p).mp hp).1) p.2.1)
          (fun p hp ↦ by
            rw [mem_interiorStepSet_iff] at hp
            rcases p with ⟨e, ⟨r, hr⟩⟩; dsimp at hp ⊢; have he : e = j.1 := hp.1; subst he
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hp.2⟩)
          (fun ⟨e₁, ⟨r₁, hr₁⟩⟩ hp₁ ⟨e₂, ⟨r₂, hr₂⟩⟩ hp₂ heq ↦ by
            rw [mem_interiorStepSet_iff] at hp₁ hp₂
            have he : e₁ = e₂ := hp₁.1.trans hp₂.1.symm; subst he; dsimp only at heq
            have hval := congrArg Fin.val heq
            have hr_eq : r₁ = r₂ := Fin.ext hval; subst hr_eq; rfl)
          (fun r hr ↦ by
            rw [Finset.mem_filter] at hr
            exact ⟨⟨j.1, Fin.cast rfl r, (Finset.mem_filter.mp hr.1).2⟩,
              (mem_interiorStepSet_iff g S_fin i j _).mpr ⟨rfl, hr.2⟩, rfl⟩)
      have hM_real : (f.transitionMatrixReal ^ m) i.1 j.1 = ((g.onEdge j.1).edgeCount i.1 : ℝ) := by
        rw [← transitionMatrixReal_pow]; rfl
      rw [hM_real, hm_nat, hpart, ← hB_eq]; push_cast; rfl
    have hdiff_sum : ∑ i : S_fin, v i.1 * (((A_all \ A_int).filter fun r ↦
        ((g.onEdge j.1).steps.get r).edge = i.1).card : ℝ) ≤ 2 * v_max := by
      have hcard_sum : ∑ i : S_fin, ((A_all \ A_int).filter fun r ↦
          ((g.onEdge j.1).steps.get r).edge = i.1).card ≤ (A_all \ A_int).card := by
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card fun r hr ↦
            (Finset.mem_filter.mp (Finset.mem_biUnion.mp hr).choose_spec.2).1
        · intro i₁ _ i₂ _ hi; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro r hr₁ hr₂
          exact hi (Subtype.ext
            ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2))
      have hle1 : ∑ i : S_fin, v i.1 * (((A_all \ A_int).filter fun r ↦
            ((g.onEdge j.1).steps.get r).edge = i.1).card : ℝ) ≤
          v_max * ∑ i : S_fin, (((A_all \ A_int).filter fun r ↦
            ((g.onEdge j.1).steps.get r).edge = i.1).card : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' v i.2) (Nat.cast_nonneg _)
      exact hle1.trans ((mul_le_mul_of_nonneg_left
        (by exact_mod_cast hcard_sum.trans hdiff_card :
          (∑ i : S_fin, (((A_all \ A_int).filter fun r ↦
            ((g.onEdge j.1).steps.get r).edge = i.1).card : ℝ)) ≤ 2) hv_max_pos.le).trans_eq
        (mul_comm _ _))
    have hsplit : f.perronRoot ^ m * v j.1 = ∑ i : S_fin, v i.1 * B i j +
        ∑ i : S_fin, v i.1 * (((A_all \ A_int).filter fun r ↦
          ((g.onEdge j.1).steps.get r).edge = i.1).card : ℝ) := by
      rw [← hsum_S, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hM_eq i, mul_add]
    have h2_le : 2 * v_max ≤ (2 * v_max / v_min) * v j.1 := by
      calc 2 * v_max = (2 * v_max / v_min) * v_min := by field_simp [hv_min_pos.ne']
        _ ≤ (2 * v_max / v_min) * v j.1 :=
            mul_le_mul_of_nonneg_left (Finset.inf'_le v j.2) (by positivity)
    rw [hμ_eq, sub_mul]; linarith [hsplit, hdiff_sum, h2_le]
  have hB_pow : ∀ (k : ℕ) (j : S_fin), μ ^ k * v j.1 ≤ ∑ i : S_fin, v i.1 * (B ^ k) i j := by
    intro k; induction k with
    | zero =>
      intro j; rw [_root_.pow_zero, one_mul, _root_.pow_zero, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    | succ k ih =>
      intro j; rw [_root_.pow_succ, mul_assoc]
      calc μ ^ k * (μ * v j.1) ≤ μ ^ k * ∑ l : S_fin, v l.1 * B l j :=
            mul_le_mul_of_nonneg_left (hB_row j) (pow_nonneg hμ_pos.le k)
        _ = ∑ l : S_fin, (μ ^ k * v l.1) * B l j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ l : S_fin, (∑ i : S_fin, v i.1 * (B ^ k) i l) * B l j :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (ih l) (hB_nn l j)
        _ = ∑ l : S_fin, ∑ i : S_fin, v i.1 * ((B ^ k) i l * B l j) :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : S_fin, ∑ l : S_fin, v i.1 * ((B ^ k) i l * B l j) := Finset.sum_comm
        _ = ∑ i : S_fin, v i.1 * (B ^ (k + 1)) i j := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.mul_sum, _root_.pow_succ, Matrix.mul_apply]
  have hpow_le_words : ∀ (k : ℕ) (hk : 0 < k) (j₀ i₀ : S_fin),
      (B ^ k) i₀ j₀ ≤ ((targetedWords g S_fin k hk j₀ i₀).card : ℝ) := by
    intro k; induction k with
    | zero => intro hk; exact absurd hk (lt_irrefl 0)
    | succ k ih =>
      intro hk j₀ i₀; cases k with
      | zero =>
        rw [_root_.pow_one]
        have hcard_eq : (targetedWords g S_fin 1 hk j₀ i₀).card =
            (interiorStepSet g S_fin i₀ j₀).card :=
          Finset.card_bij (fun ω _ ↦ ω 0)
            (fun ω hω ↦ by rw [mem_targetedWords_iff] at hω; exact
              (mem_interiorStepSet_iff g S_fin i₀ j₀ (ω 0)).mpr ⟨hω.2.1, hω.2.2⟩)
            (fun _ _ _ _ heq ↦ funext fun t ↦ by fin_cases t; exact heq)
            (fun p hp ↦ by rw [mem_interiorStepSet_iff] at hp; exact ⟨fun _ ↦ p,
              (mem_targetedWords_iff g S_fin 1 hk j₀ i₀ _).mpr
                ⟨(mem_validWords_iff g 1 _).mpr fun j ↦ Fin.elim0 j, hp.1, hp.2⟩, rfl⟩)
        rw [hcard_eq]; rfl
      | succ k' =>
        have hk1 : 0 < k' + 1 := Nat.succ_pos k'
        rw [_root_.pow_succ', Matrix.mul_apply]
        let branch (l : S_fin) : Finset (Fin (k' + 2) → InteriorLap g) :=
          ((targetedWords g S_fin (k' + 1) hk1 j₀ l) ×ˢ (interiorStepSet g S_fin i₀ l)).image
            fun p ↦ Fin.snoc p.1 p.2
        have hsub : (Finset.univ : Finset S_fin).biUnion branch ⊆
            targetedWords g S_fin (k' + 2) hk j₀ i₀ := fun ω hω ↦ by
          obtain ⟨l, _, hωb⟩ := Finset.mem_biUnion.mp hω
          obtain ⟨⟨ω', p⟩, hp, rfl⟩ := Finset.mem_image.mp hωb
          rw [Finset.mem_product, mem_targetedWords_iff, mem_validWords_iff,
            mem_interiorStepSet_iff] at hp
          refine (mem_targetedWords_iff g S_fin (k' + 2) hk j₀ i₀ _).mpr
            ⟨(mem_validWords_iff g (k' + 2) _).mpr fun j ↦ ?_,
              by rw [show (⟨0, hk⟩ : Fin (k' + 2)) = (⟨0, hk1⟩ : Fin (k' + 1)).castSucc from rfl,
                Fin.snoc_castSucc]; exact hp.1.2.1,
              by rw [show (⟨k' + 2 - 1, Nat.sub_lt hk zero_lt_one⟩ : Fin (k' + 2)) =
                Fin.last (k' + 1) from Fin.ext (by simp), Fin.snoc_last]; exact hp.2.2⟩
          by_cases hj : j.1 < k'
          · rw [show (⟨j.1, by have := j.2; omega⟩ : Fin (k' + 2)) =
                (⟨j.1, by omega⟩ : Fin (k' + 1)).castSucc from rfl,
              show (⟨j.1 + 1, by have := j.2; omega⟩ : Fin (k' + 2)) =
                (⟨j.1 + 1, by omega⟩ : Fin (k' + 1)).castSucc from rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hp.1.1 ⟨j.1, by omega⟩
          · have hj_eq : j.1 = k' := by have := j.2; omega
            rw [show (⟨j.1, by have := j.2; omega⟩ : Fin (k' + 2)) =
                (⟨k', by omega⟩ : Fin (k' + 1)).castSucc from Fin.ext hj_eq,
              show (⟨j.1 + 1, by have := j.2; omega⟩ : Fin (k' + 2)) =
                Fin.last (k' + 1) from Fin.ext (by simp [hj_eq]),
              Fin.snoc_castSucc, Fin.snoc_last]; exact hp.1.2.2.trans hp.2.1.symm
        have hdisj_b : ∀ l₁ ∈ (Finset.univ : Finset S_fin),
            ∀ l₂ ∈ (Finset.univ : Finset S_fin), l₁ ≠ l₂ → Disjoint (branch l₁) (branch l₂) := by
          intro l₁ _ l₂ _ hne; rw [Finset.disjoint_left]; intro ω hω₁ hω₂
          obtain ⟨⟨ω₁, p₁⟩, h₁, rfl⟩ := Finset.mem_image.mp hω₁
          obtain ⟨⟨ω₂, p₂⟩, h₂, hsn⟩ := Finset.mem_image.mp hω₂
          have hp1 := ((mem_interiorStepSet_iff _ _ _ _ _).mp (Finset.mem_product.mp h₁).2).1
          have hp2 := ((mem_interiorStepSet_iff _ _ _ _ _).mp (Finset.mem_product.mp h₂).2).1
          have hlast := congrFun hsn (Fin.last (k' + 1))
          rw [Fin.snoc_last, Fin.snoc_last] at hlast
          exact hne (Subtype.ext (hp1.symm.trans ((congrArg Sigma.fst hlast).symm.trans hp2)))
        have hcard_b : ∀ l : S_fin, (branch l).card =
            (interiorStepSet g S_fin i₀ l).card *
              (targetedWords g S_fin (k' + 1) hk1 j₀ l).card := fun l ↦ by
          rw [Finset.card_image_of_injective _ (fun ⟨ω₁, p₁⟩ ⟨ω₂, p₂⟩ heq ↦ by
            have hlast := congrFun heq (Fin.last (k' + 1))
            rw [Fin.snoc_last, Fin.snoc_last] at hlast
            exact Prod.ext (funext fun j ↦ by simpa using congrFun heq j.castSucc) hlast),
            Finset.card_product, mul_comm]
        have hsum_card : ∑ l : S_fin, ((interiorStepSet g S_fin i₀ l).card : ℝ) *
            ((targetedWords g S_fin (k' + 1) hk1 j₀ l).card : ℝ) ≤
            ((targetedWords g S_fin (k' + 2) hk j₀ i₀).card : ℝ) := by
          norm_cast
          calc ∑ l : S_fin, (interiorStepSet g S_fin i₀ l).card *
                (targetedWords g S_fin (k' + 1) hk1 j₀ l).card
              = ∑ l : S_fin, (branch l).card := Finset.sum_congr rfl fun l _ ↦ (hcard_b l).symm
            _ = ((Finset.univ : Finset S_fin).biUnion branch).card :=
                (Finset.card_biUnion hdisj_b).symm
            _ ≤ (targetedWords g S_fin (k' + 2) hk j₀ i₀).card := Finset.card_le_card hsub
        calc ∑ l : S_fin, B i₀ l * (B ^ (k' + 1)) l j₀
            ≤ ∑ l : S_fin, B i₀ l * ((targetedWords g S_fin (k' + 1) hk1 j₀ l).card : ℝ) :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ih hk1 j₀ l) (hB_nn i₀ l)
          _ ≤ ((targetedWords g S_fin (k' + 2) hk j₀ i₀).card : ℝ) := hsum_card
  intro k hk
  have hB_sum : (v_min / v_max) * μ ^ k ≤ ∑ j₀ : S_fin, ∑ i₀ : S_fin, (B ^ k) i₀ j₀ := by
    have h1 : μ ^ k * (∑ j : S_fin, v j.1) ≤
        v_max * ∑ j₀ : S_fin, ∑ i₀ : S_fin, (B ^ k) i₀ j₀ := calc
      μ ^ k * ∑ j : S_fin, v j.1 = ∑ j : S_fin, μ ^ k * v j.1 := Finset.mul_sum _ _ _
      _ ≤ ∑ j : S_fin, ∑ i : S_fin, v i.1 * (B ^ k) i j := Finset.sum_le_sum fun j _ ↦ hB_pow k j
      _ ≤ ∑ j : S_fin, ∑ i : S_fin, v_max * (B ^ k) i j := Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' v i.2)
            (Matrix.pow_apply_nonneg hB_nn k i j)
      _ = v_max * ∑ j : S_fin, ∑ i : S_fin, (B ^ k) i j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    obtain ⟨j₀, hj₀⟩ := hS_ne
    have hv_sum_ge : v_min ≤ ∑ j : S_fin, v j.1 :=
      (Finset.inf'_le v hj₀).trans (Finset.single_le_sum (fun j _ ↦ hv j.1)
        (Finset.mem_univ (⟨j₀, hj₀⟩ : S_fin)))
    have h2 := (mul_le_mul_of_nonneg_left hv_sum_ge (pow_nonneg hμ_pos.le k)).trans h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hv_max_pos]; linarith
  have hcard_sum : ∑ j₀ : S_fin, ∑ i₀ : S_fin,
      (targetedWords g S_fin k hk j₀ i₀).card ≤ (validWords g k).card := by
    rw [← Finset.sum_product', ← Finset.card_biUnion]
    · exact Finset.card_le_card fun ω hω ↦
        ((mem_targetedWords_iff _ _ _ _ _ _ _).mp (Finset.mem_biUnion.mp hω).choose_spec.2).1
    · intro p₁ _ p₂ _ hp; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ω h₁ h₂
      rw [mem_targetedWords_iff] at h₁ h₂
      exact hp (Prod.ext (Subtype.ext (h₁.2.1.symm.trans h₂.2.1))
        (Subtype.ext (h₁.2.2.symm.trans h₂.2.2)))
  exact hB_sum.trans ((Finset.sum_le_sum fun j₀ _ ↦ Finset.sum_le_sum fun i₀ _ ↦
    hpow_le_words k hk j₀ i₀).trans (by exact_mod_cast hcard_sum))

private lemma exists_orbit_in_lapSet {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] {g : GraphMap G G} {T : G.Point → G.Point}
    {lapSet : InteriorLap g → Set G.Point}
    (hlap_ne : ∀ p, (lapSet p).Nonempty)
    (hlap_step : ∀ p₁ p₂ : InteriorLap g,
      ((g.onEdge p₁.1).steps.get p₁.2.1).edge = p₂.1 → lapSet p₂ ⊆ T '' lapSet p₁) :
    ∀ (k : ℕ), 0 < k → ∀ ω ∈ validWords g k,
      ∃ x : G.Point, ∀ j : Fin k, T^[j.1] x ∈ lapSet (ω j) := by
  intro k
  induction k with
  | zero => intro hk; exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    intro _ ω hω
    cases k with
    | zero =>
      obtain ⟨x, hx⟩ := hlap_ne (ω 0)
      exact ⟨x, fun j ↦ by fin_cases j; simpa using hx⟩
    | succ k' =>
      let ω' : Fin (k' + 1) → InteriorLap g := fun j ↦ ω j.succ
      have hω' : ω' ∈ validWords g (k' + 1) := by
        rw [mem_validWords_iff] at hω ⊢
        exact fun j ↦ hω ⟨j.1 + 1, by have := j.2; omega⟩
      obtain ⟨y, hy⟩ := ih (Nat.succ_pos k') ω' hω'
      have hvalid0 : ((g.onEdge (ω 0).1).steps.get (ω 0).2.1).edge = (ω 1).1 := by
        rw [mem_validWords_iff] at hω
        exact hω ⟨0, Nat.succ_pos k'⟩
      obtain ⟨x, hx_lap, hTx⟩ := hlap_step (ω 0) (ω 1) hvalid0 (by simpa [ω'] using hy 0)
      refine ⟨x, fun j ↦ ?_⟩
      cases j using Fin.cases with
      | zero => simpa using hx_lap
      | succ j' =>
        rw [show (j'.succ : ℕ) = j'.1 + 1 from rfl, Function.iterate_succ_apply, hTx]
        exact hy j'

private lemma log_perronRoot_le_coverEntropy {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {F : G.Point → G.Point} (hF : IsGraphMapRealization f F) :
    (Real.log f.perronRoot : EReal) ≤ Dynamics.coverEntropy F Set.univ := by
  have : Nonempty G.Point := ⟨.vertex (G.src (Classical.arbitrary E))⟩
  have hρ1 : 1 ≤ f.perronRoot := f.one_le_perronRoot_of_isNonCollapsing hF.isNonCollapsing
  rcases eq_or_lt_of_le hρ1 with hρ_eq | hρ_gt
  · rw [← hρ_eq, Real.log_one, EReal.coe_zero]
    exact Dynamics.coverEntropy_nonneg F Set.univ_nonempty
  obtain ⟨v, hv, hv0, hv_eig⟩ := f.exists_mulVec_transpose_perronRoot
  let S_fin : Finset E := Finset.univ.filter fun e ↦ 0 < v e
  have hS_ne : S_fin.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv j₀).lt_of_ne' hj₀⟩⟩
  let v_max : ℝ := S_fin.sup' hS_ne v
  let v_min : ℝ := S_fin.inf' hS_ne v
  have hv_pos_S : ∀ e ∈ S_fin, 0 < v e := fun _ he ↦ (Finset.mem_filter.mp he).2
  have hv_min_pos : 0 < v_min := (Finset.lt_inf'_iff _).mpr hv_pos_S
  have hv_max_pos : 0 < v_max :=
    (hv_pos_S _ hS_ne.choose_spec).trans_le (Finset.le_sup' v hS_ne.choose_spec)
  have hv_zero : ∀ e ∉ S_fin, v e = 0 := fun e he ↦ by
    simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at he
    exact le_antisymm he (hv e)
  let C₀ : ℝ := 2 * v_max / v_min
  have hpow_lim : Tendsto (fun m : ℕ ↦ f.perronRoot ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hρ_gt
  have hm_ev : ∀ᶠ m : ℕ in atTop, v_max / v_min + C₀ < f.perronRoot ^ m :=
    hpow_lim.eventually_gt_atTop _
  have : Fact G.IsConnected := ⟨⟨⟨G.src (Classical.arbitrary E)⟩, Fact.out⟩⟩
  have : Fact G.IsCompactGraph := ⟨⟨inferInstance, inferInstance⟩⟩
  let : CompactSpace G.Point := G.compactSpace_of_isCompactGraph
  have : Fact G.HasPosInfEdgeLen := ⟨G.hasPosInfEdgeLen_of_finite⟩
  have hper_m : ∀ᶠ m : ℕ in atTop,
      (Real.log (f.perronRoot ^ m - C₀) / (m : ℝ) : EReal) ≤
        Dynamics.coverEntropy F Set.univ := by
    filter_upwards [hm_ev, eventually_ge_atTop 1] with m hm_gt hm1
    let μ : ℝ := f.perronRoot ^ m - C₀
    have hμ_gt : v_max / v_min < μ := by dsimp [μ]; linarith
    have hμ_pos : 0 < μ := lt_trans (div_pos hv_max_pos hv_min_pos) hμ_gt
    have hwords_ge := interiorMatrix_pow_bounds hv hv_eig hS_ne hv_pos_S hv_zero m hμ_pos rfl
    obtain ⟨lapSet, hlap_ne, hlap_comp, hlap_disj, hlap_step⟩ :=
      exists_interior_lap_system (hF.iterate m)
    have htwo : ∃ p₁ p₂ : InteriorLap (f.pow m), p₁ ≠ p₂ := by
      have hgt1 : (1 : ℝ) < ((validWords (f.pow m) 1).card : ℝ) :=
        (by rw [div_mul_eq_mul_div, one_lt_div hv_max_pos]; rw [div_lt_iff₀ hv_min_pos] at hμ_gt
            linarith : 1 < (v_min / v_max) * μ ^ 1).trans_le (hwords_ge 1 Nat.one_pos)
      obtain ⟨ω₁, _, ω₂, _, hne⟩ := Finset.one_lt_card.mp (by exact_mod_cast hgt1)
      exact ⟨ω₁ 0, ω₂ 0, fun heq ↦ hne (funext fun j ↦ by fin_cases j; exact heq)⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_sep_dist hlap_ne hlap_comp hlap_disj htwo
    have hsep_card : ∀ (k : ℕ) (hk : 0 < k), ENNReal.ofReal ((v_min / v_max) * μ ^ k) ≤
        (Dynamics.metricSepMaxcard (F^[m]) Set.univ k δ : ℝ≥0∞) := by
      intro k hk
      choose orb horb using fun ω (hω : ω ∈ validWords (f.pow m) k) ↦
        exists_orbit_in_lapSet hlap_ne hlap_step k hk ω hω
      have hinj : Function.Injective fun ω : {ω // ω ∈ validWords (f.pow m) k} ↦
          orb ω.1 ω.2 := fun ω₁ ω₂ heq ↦ by
        dsimp only at heq; by_contra hne
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun hv ↦ hne (Subtype.ext hv))
        have h1 := horb ω₁.1 ω₁.2 j; rw [heq] at h1
        exact Set.disjoint_left.mp (hlap_disj hj) h1 (horb ω₂.1 ω₂.2 j)
      let pts := (validWords (f.pow m) k).attach.map ⟨fun ω ↦ orb ω.1 ω.2, hinj⟩
      have hpts_sep : Dynamics.IsMetricSeparated (F^[m]) Set.univ k δ pts := by
        refine ⟨Set.subset_univ _, fun x hx y hy hxy ↦ ?_⟩
        obtain ⟨ω₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
        obtain ⟨ω₂, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun hv ↦ hxy (congrArg
          (fun ω : {ω // ω ∈ validWords (f.pow m) k} ↦ orb ω.1 ω.2) (Subtype.ext hv)))
        exact ⟨j.1, j.2, hδ_le _ _ hj _ (horb ω₁.1 ω₁.2 j) _ (horb ω₂.1 ω₂.2 j)⟩
      have hle_max : ((validWords (f.pow m) k).card : ℕ∞) ≤
          Dynamics.metricSepMaxcard (F^[m]) Set.univ k δ := by
        rw [← Finset.card_attach (s := validWords (f.pow m) k), ← Finset.card_map (f := ⟨_, hinj⟩)]
        exact le_iSup₂ (f := fun (s : Finset G.Point)
          (_ : Dynamics.IsMetricSeparated (F^[m]) Set.univ k δ s) ↦ (s.card : ℕ∞)) pts hpts_sep
      exact (ENNReal.ofReal_natCast _ ▸ ENNReal.ofReal_le_ofReal (hwords_ge k hk)).trans
        (by exact_mod_cast hle_max)
    have hT_ent : (Real.log μ : EReal) ≤ Dynamics.coverEntropy (F^[m]) Set.univ := by
      have hconst : (Real.log μ : EReal) =
          ExpGrowth.expGrowthSup fun k ↦ ENNReal.ofReal (v_min / v_max) * (ENNReal.ofReal μ) ^ k :=
        le_antisymm
          (by rw [← ENNReal.log_ofReal_of_pos hμ_pos, ← ExpGrowth.expGrowthSup_pow]
              exact ExpGrowth.expGrowthSup_of_eventually_ge
                (ENNReal.ofReal_pos.mpr (div_pos hv_min_pos hv_max_pos)).ne'
                (Eventually.of_forall fun _ ↦ le_rfl))
          ((ExpGrowth.expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top
            (Eventually.of_forall fun _ ↦ le_rfl)).trans_eq
            (by rw [ExpGrowth.expGrowthSup_pow, ENNReal.log_ofReal_of_pos hμ_pos]))
      have hexp_ge : (Real.log μ : EReal) ≤ ExpGrowth.expGrowthSup fun k ↦
          (Dynamics.metricSepMaxcard (F^[m]) Set.univ k δ : ℝ≥0∞) := by
        rw [hconst]
        refine ExpGrowth.expGrowthSup_eventually_monotone ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [← ENNReal.ofReal_pow hμ_pos.le, ← ENNReal.ofReal_mul (div_pos hv_min_pos hv_max_pos).le]
        exact hsep_card k hk
      rw [Dynamics.coverEntropy_eq_sSup_metricSep, sSup_image]
      exact hexp_ge.trans (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦
        ExpGrowth.expGrowthSup fun k ↦ (Dynamics.metricSepMaxcard (F^[m]) Set.univ k ε : ℝ≥0∞))
        δ hδ_pos)
    rw [Dynamics.coverEntropy_iterate_of_compactSpace hF.1 Set.univ hm1, ← EReal.coe_natCast]
      at hT_ent
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hmul := mul_le_mul_of_nonneg_left hT_ent (EReal.coe_nonneg.mpr (inv_pos.mpr hm_pos).le)
    have hcancel :
        (((m : ℝ)⁻¹ : ℝ) : EReal) * (((m : ℝ) : EReal) * Dynamics.coverEntropy F Set.univ) =
        Dynamics.coverEntropy F Set.univ := by
      have hnn := Dynamics.coverEntropy_nonneg F Set.univ_nonempty
      induction hEnt : Dynamics.coverEntropy F Set.univ using EReal.rec with
      | bot => rw [hEnt] at hnn; exact absurd hnn (not_le_of_gt EReal.bot_lt_zero)
      | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hm_pos),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hm_pos))]
      | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hm_pos.ne']
    rw [hcancel, ← EReal.coe_mul, inv_mul_eq_div] at hmul; exact hmul
  have htend : Tendsto (fun m : ℕ ↦ (Real.log (f.perronRoot ^ m - C₀) / (m : ℝ) : EReal))
      atTop (𝓝 (Real.log f.perronRoot : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    have hratio : Tendsto (fun m : ℕ ↦ 1 - C₀ / f.perronRoot ^ m) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpow_lim)
    have h1 : Tendsto (fun m : ℕ ↦ Real.log (1 - C₀ / f.perronRoot ^ m))
        atTop (𝓝 (Real.log 1)) := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlog_ratio : Tendsto (fun m : ℕ ↦ Real.log (1 - C₀ / f.perronRoot ^ m) / (m : ℝ))
        atTop (𝓝 0) := by
      simpa only [Real.log_one, zero_mul, div_eq_mul_inv] using h1.mul h2
    have hadd : Tendsto (fun m : ℕ ↦
        Real.log f.perronRoot + Real.log (1 - C₀ / f.perronRoot ^ m) / (m : ℝ))
        atTop (𝓝 (Real.log f.perronRoot)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := Real.log f.perronRoot)).add hlog_ratio
    refine hadd.congr' ?_
    filter_upwards [hm_ev, eventually_ge_atTop 1] with m hm_gt hm1
    have hρm_pos : 0 < f.perronRoot ^ m := pow_pos (zero_lt_one.trans hρ_gt) m
    have hsub_pos : 0 < f.perronRoot ^ m - C₀ := by have := div_pos hv_max_pos hv_min_pos; linarith
    have hfac : f.perronRoot ^ m - C₀ = f.perronRoot ^ m * (1 - C₀ / f.perronRoot ^ m) := by
      field_simp [hρm_pos.ne']
    rw [hfac, Real.log_mul hρm_pos.ne' (pos_of_mul_pos_right (hfac ▸ hsub_pos) hρm_pos.le).ne',
      Real.log_pow]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    field_simp [hm_pos.ne']
  exact le_of_tendsto htend hper_m

/-- **Alsedà–Llibre–Misiurewicz Entropy Formula**: for any topological realization
`F : G.Point → G.Point` of a graph endomorphism `f : GraphMap G G` on a nonempty finite
preconnected metric multigraph,
`Dynamics.coverEntropy F Set.univ = (Real.log f.perronRoot : EReal)`. -/
theorem coverEntropy_eq_log_perronRoot {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {F : G.Point → G.Point} (hF : IsGraphMapRealization f F) :
    Dynamics.coverEntropy F Set.univ = (Real.log f.perronRoot : EReal) :=
  le_antisymm (coverEntropy_le_log_perronRoot hF) (log_perronRoot_le_coverEntropy hF)

/-- Topological entropy of the canonical piecewise-linear realization `f.toFun` of a
non-collapsing graph endomorphism `f`. -/
theorem coverEntropy_toFun_eq_log_perronRoot {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} (hf : f.IsNonCollapsing) :
    Dynamics.coverEntropy f.toFun Set.univ = (Real.log f.perronRoot : EReal) :=
  coverEntropy_eq_log_perronRoot (isGraphMapRealization_toFun hf)

/-- **Alsedà–Llibre–Misiurewicz Total-Variation Limit**: for any topological realization
`F : G.Point → G.Point` of `f : GraphMap G G`, `n⁻¹ * log ((f.pow n).totalVariation)` converges
in `EReal` to `Dynamics.coverEntropy F Set.univ`. -/
theorem tendsto_totalVariation_coverEntropy {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {F : G.Point → G.Point} (hF : IsGraphMapRealization f F) :
    Tendsto (fun n : ℕ ↦ ((1 / (n : ℝ)) * Real.log ((f.pow n).totalVariation) : EReal))
      atTop (𝓝 (Dynamics.coverEntropy F Set.univ)) := by
  classical
  rw [coverEntropy_eq_log_perronRoot hF]
  exact EReal.tendsto_coe.mpr (tendsto_totalVariation_growth hF.isNonCollapsing)

/-- Real-valued convergence of `n⁻¹ * log ((f.pow n).totalVariation)` to
`(Dynamics.coverEntropy F Set.univ).toReal`. -/
theorem tendsto_totalVariation_toReal_coverEntropy {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {F : G.Point → G.Point} (hF : IsGraphMapRealization f F) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log ((f.pow n).totalVariation))
      atTop (𝓝 (Dynamics.coverEntropy F Set.univ).toReal) := by
  classical
  rw [coverEntropy_eq_log_perronRoot hF, EReal.toReal_coe]
  exact tendsto_totalVariation_growth hF.isNonCollapsing

/-- Real-valued Alsedà–Llibre–Misiurewicz entropy identity:
`(Dynamics.coverEntropy F Set.univ).toReal = lim_{n → ∞} n⁻¹ * log ((f.pow n).totalVariation)`. -/
theorem realCoverEntropy_eq_lim {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {F : G.Point → G.Point} (hF : IsGraphMapRealization f F) :
    (Dynamics.coverEntropy F Set.univ).toReal =
      atTop.limUnder (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log ((f.pow n).totalVariation)) :=
  (tendsto_totalVariation_toReal_coverEntropy hF).limUnder_eq.symm

end TopologicalEntropyFormula

/-! ### 3. Uniform `λ`-Expanders (`prop:entropyOfUniformMaps`) -/

section UniformExpanders

/-- For any uniform `lam`-expander (`lam > 0`) on a nonempty finite-edge graph, the Perron root
equals `lam`. -/
theorem perronRoot_eq_of_isUniformExpander {V E : Type*} {G : MetricGraph V E Empty}
    [Fintype E] [DecidableEq E] [Nonempty E] {f : GraphMap G G} {lam : ℝ}
    (hf : f.IsUniformExpander lam) (hlam : 0 < lam) : f.perronRoot = lam := by
  rw [perronRoot_def, ← Matrix.perronRoot_transpose_aux, Matrix.perronRoot_def]
  have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul
    (A := f.transitionMatrixReal.transpose)
    (fun i j ↦ f.transitionMatrixReal_nonneg j i) G.edgeLen_pos hf.mulVec_transpose_edgeLen
  rw [hspec, ENNReal.toReal_ofReal hlam.le]

/-- The Perron root of the identity graph map `GraphMap.id G` on a nonempty finite-edge graph is
`1`. -/
@[simp]
theorem perronRoot_id {V E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (G : MetricGraph V E Empty) : (GraphMap.id G).perronRoot = 1 :=
  perronRoot_eq_of_isUniformExpander (fun _ ↦ by simp) one_pos

/-- **Entropy of uniform `λ`-expanders**: any topological realization `F` of a uniform
`lam`-expander (`0 < lam`) on a nonempty finite graph has
`Dynamics.coverEntropy F Set.univ = (Real.log lam : EReal)`. -/
theorem coverEntropy_eq_log_of_isUniformExpander {V E : Type*} {G : MetricGraph V E Empty}
    [Finite E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {F : G.Point → G.Point} {lam : ℝ}
    (hf : f.IsUniformExpander lam) (hlam : 0 < lam) (hF : IsGraphMapRealization f F) :
    Dynamics.coverEntropy F Set.univ = (Real.log lam : EReal) := by
  cases nonempty_fintype E; classical
  rw [coverEntropy_eq_log_perronRoot hF, perronRoot_eq_of_isUniformExpander hf hlam]

/-- Topological entropy of the canonical piecewise-linear realization `f.toFun` of a uniform
`lam`-expander (`0 < lam`) on a nonempty finite graph. -/
theorem coverEntropy_toFun_eq_log_of_isUniformExpander {V E : Type*} {G : MetricGraph V E Empty}
    [Finite E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {lam : ℝ} (hf : f.IsUniformExpander lam) (hlam : 0 < lam) :
    Dynamics.coverEntropy f.toFun Set.univ = (Real.log lam : EReal) :=
  coverEntropy_eq_log_of_isUniformExpander hf hlam
    (isGraphMapRealization_toFun (hf.isNonCollapsing hlam))

end UniformExpanders

/-! ### 4. Perron–Frobenius for Ergodic Graph Maps and Weak Perron Spectra -/

section ErgodicPerronFrobenius

variable {V E : Type*} {G : MetricGraph V E Empty}

/-- Every complex eigenvalue of `f.transitionMatrixReal` has modulus at most `f.perronRoot`. -/
theorem norm_le_perronRoot_of_mem_spectrum [Fintype E] [DecidableEq E] (f : GraphMap G G)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (f.transitionMatrixReal.map Complex.ofReal)) :
    ‖μ‖ ≤ f.perronRoot := by
  have hnorm : (‖μ‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ (f.transitionMatrixReal.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (f.transitionMatrixReal.map Complex.ofReal)) ↦
      (‖z‖₊ : ℝ≥0∞)) μ hμ
  rw [perronRoot_def]
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg f.transitionMatrixReal)] at hnorm
  exact hnorm

/-- **Perron–Frobenius positivity**: every ergodic graph endomorphism on a nonempty finite-edge
graph has strictly positive Perron root. -/
theorem perronRoot_pos_of_isErgodic [Fintype E] [DecidableEq E] [Nonempty E]
    {f : GraphMap G G} (hf : f.IsErgodic) : 0 < f.perronRoot :=
  Matrix.perronRoot_pos_of_isIrreducible ((f.isErgodic_iff_isIrreducible).mp hf)

/-- **Perron–Frobenius theorem for ergodic graph maps**: if `f : GraphMap G G` is ergodic on a
nonempty finite-edge graph, then `f.perronRoot > 0`, `f.transitionMatrixReal` has a strictly
positive eigenvector `v` for `f.perronRoot`, its `f.perronRoot`-eigenspace is spanned by `v`,
`f.perronRoot` is a simple root of the characteristic polynomial, and every complex eigenvalue has
modulus at most `f.perronRoot`. -/
theorem exists_pos_mulVec_eq_smul_of_isErgodic [Fintype E] [DecidableEq E] [Nonempty E]
    {f : GraphMap G G} (hf : f.IsErgodic) :
    ∃ v : E → ℝ, (∀ i, 0 < v i) ∧ f.transitionMatrixReal *ᵥ v = f.perronRoot • v ∧
      (∀ w : E → ℝ, f.transitionMatrixReal *ᵥ w = f.perronRoot • w → ∃ c : ℝ, w = c • v) ∧
      f.transitionMatrixReal.charpoly.rootMultiplicity f.perronRoot = 1 ∧
      (∀ μ ∈ spectrum ℂ (f.transitionMatrixReal.map Complex.ofReal),
        ‖μ‖ ≤ f.perronRoot) := by
  have hirr : f.transitionMatrixReal.IsIrreducible := (f.isErgodic_iff_isIrreducible).mp hf
  obtain ⟨r, hr, v, hv, hAv⟩ := hirr.exists_mulVec_eq_smul
  have hreq : f.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr.le hv hAv
  rw [← hreq] at hAv
  exact ⟨v, hv, hAv, fun w hw ↦ hirr.exists_eq_smul_of_mulVec_eq_smul hv hAv hw,
    hirr.rootMultiplicity_charpoly_eq_one hv hAv,
    fun μ hμ ↦ f.norm_le_perronRoot_of_mem_spectrum hμ⟩

/-- Whenever `1 < f.perronRoot`, the Perron root of `f` is a weak Perron number. -/
theorem isWeakPerron_perronRoot_of_one_lt [Fintype E] [DecidableEq E]
    {f : GraphMap G G} (hf : 1 < f.perronRoot) : f.perronRoot.IsWeakPerron := by
  have hmat : f.transitionMatrixReal = f.transitionMatrixInt.map (Int.cast : ℤ → ℝ) := by
    ext i j; simp
  have hnn : ∀ i j, 0 ≤ f.transitionMatrixInt i j := fun i j ↦ Nat.cast_nonneg _
  rw [perronRoot_def, hmat] at hf ⊢
  exact Matrix.isWeakPerron_perronRoot_of_nonneg_int hnn hf

/-- For any realization `F` of a graph endomorphism `f` on a nonempty finite graph with positive
topological entropy `h > 0`, `Real.exp h` is a weak Perron number. -/
theorem isWeakPerron_exp_entropy [Finite E] [Nonempty E] [Fact G.IsPreconnected]
    {f : GraphMap G G} {F : G.Point → G.Point} (hF : IsGraphMapRealization f F)
    {h : ℝ} (hh : 0 < h) (hent : Dynamics.coverEntropy F Set.univ = (h : EReal)) :
    (Real.exp h).IsWeakPerron := by
  cases nonempty_fintype E; classical
  have hlog_eq : Real.log f.perronRoot = h :=
    EReal.coe_injective ((coverEntropy_eq_log_perronRoot hF).symm.trans hent)
  have hρ_pos : 0 < f.perronRoot :=
    zero_lt_one.trans_le (f.one_le_perronRoot_of_isNonCollapsing hF.isNonCollapsing)
  have hexp_eq : Real.exp h = f.perronRoot := by rw [← hlog_eq, Real.exp_log hρ_pos]
  rw [hexp_eq]
  exact f.isWeakPerron_perronRoot_of_one_lt (hexp_eq ▸ Real.one_lt_exp_iff.mpr hh)

/-- **Forward direction of Thurston's theorem**: if `f : GraphMap G G` is an ergodic graph map
with topological realization `F` having positive topological entropy `h > 0`, then `Real.exp h` is
a weak Perron number. -/
theorem isWeakPerron_exp_entropy_of_isErgodic [Fintype E] [DecidableEq E] [Nonempty E]
    [Fact G.IsPreconnected] {f : GraphMap G G} (hf_erg : f.IsErgodic)
    {F : G.Point → G.Point} (hF : IsGraphMapRealization f F)
    {h : ℝ} (hh : 0 < h) (hent : Dynamics.coverEntropy F Set.univ = (h : EReal)) :
    (Real.exp h).IsWeakPerron := by
  have hirr : f.transitionMatrixReal.IsIrreducible := (f.isErgodic_iff_isIrreducible).mp hf_erg
  obtain ⟨r, hr, v, hv, hAv⟩ := hirr.exists_mulVec_eq_smul
  have hreq : f.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr.le hv hAv
  have hlog_eq : Real.log r = h := by
    rw [← hreq]; exact EReal.coe_injective ((coverEntropy_eq_log_perronRoot hF).symm.trans hent)
  have hexp_eq : Real.exp h = r := by rw [← hlog_eq, Real.exp_log hr]
  rw [hexp_eq, ← hreq]
  exact f.isWeakPerron_perronRoot_of_one_lt
    (by rw [hreq, ← hexp_eq]; exact Real.one_lt_exp_iff.mpr hh)

end ErgodicPerronFrobenius

end GraphMap

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial uniform `2`-expander witness on `cycleGraph 1`: the angle-doubling map is ergodic,
uniformly `2`-expanding, and realizes topological entropy `Real.log 2`, with `2 = exp (log 2)` weak
Perron. -/
theorem exists_cycleGraph_uniformExpander_entropy_witness :
    ∃ (G : MetricGraph PUnit.{1} (Fin 1) Empty) (_ : Fact G.IsConnected) (_ : Nontrivial G.Point)
      (f : GraphMap G G),
      f.IsErgodic ∧ f.IsUniformExpander 2 ∧
        Dynamics.coverEntropy f.toFun Set.univ = (Real.log 2 : EReal) ∧
        (Real.exp (Real.log 2)).IsWeakPerron := by
  let G := cycleGraph 1 zero_lt_one
  let f : GraphMap G G :=
    ⟨_root_.id, fun _ ↦ .consFwd 0 rfl rfl (.consFwd 0 rfl rfl (.nil ()))⟩
  have hf_erg : f.IsErgodic := ⟨1, Nat.zero_lt_one, fun i j ↦ by
    fin_cases i; fin_cases j; simp [f, Finset.Icc_self]⟩
  have hf_exp : f.IsUniformExpander 2 := fun e ↦ by
    fin_cases e; simp [f, G, cycleGraph_edgeLen]; norm_num
  have hent : Dynamics.coverEntropy f.toFun Set.univ = (Real.log 2 : EReal) :=
    f.coverEntropy_toFun_eq_log_of_isUniformExpander hf_exp two_pos
  have hwp : (Real.exp (Real.log 2)).IsWeakPerron :=
    f.isWeakPerron_exp_entropy_of_isErgodic hf_erg
      (isGraphMapRealization_toFun (hf_exp.isNonCollapsing two_pos))
      (Real.log_pos one_lt_two) hent
  exact ⟨G, inferInstance, inferInstance, f, hf_erg, hf_exp, hent, hwp⟩

/-- Nontrivial irrational-entropy witness on a `2`-petal bouquet `bouquetGraph 2`: an ergodic
Fibonacci graph map whose topological entropy equals `Real.log Real.goldenRatio` and whose growth
factor `Real.goldenRatio = (1 + √5) / 2` is a weak Perron number. -/
theorem exists_bouquetGraph_golden_entropy_witness :
    ∃ (G : MetricGraph PUnit.{1} (Fin 2) Empty) (_ : Fact G.IsConnected) (_ : Nontrivial G.Point)
      (f : GraphMap G G),
      f.IsErgodic ∧
        Dynamics.coverEntropy f.toFun Set.univ = (Real.log Real.goldenRatio : EReal) ∧
        Real.goldenRatio.IsWeakPerron := by
  let G := bouquetGraph 2 (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  let f : GraphMap G G :=
    ⟨_root_.id, fun
      | 0 => .consFwd 0 rfl rfl (.consFwd 1 rfl rfl (.nil ()))
      | 1 => .consFwd 0 rfl rfl (.nil ())⟩
  have hnt : Nontrivial G.Point :=
    ⟨⟨.vertex (), G.edgeMidpoint 0, fun h ↦ by rw [MetricGraph.edgeMidpoint_def] at h; cases h⟩⟩
  have hf_erg : f.IsErgodic := ⟨2, Nat.zero_lt_two, fun i j ↦ by
    have hsq : ∀ a b : Fin 2, 0 < (f.transitionMatrix ^ 2) a b := fun a b ↦ by
      rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases a <;> fin_cases b <;> simp [f]
    exact lt_of_lt_of_le (hsq i j)
      (Finset.single_le_sum (f := fun k ↦ (f.transitionMatrix ^ k) i j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨(by norm_num : 1 ≤ 2), le_rfl⟩))⟩
  have hirr : f.transitionMatrixReal.IsIrreducible := (f.isErgodic_iff_isIrreducible).mp hf_erg
  let v : Fin 2 → ℝ := ![Real.goldenRatio, 1]
  have hv_pos : ∀ i : Fin 2, 0 < v i := fun i ↦ by
    fin_cases i
    · exact zero_lt_one.trans Real.one_lt_goldenRatio
    · exact zero_lt_one
  have hv_eig : f.transitionMatrixReal *ᵥ v = Real.goldenRatio • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, v]
    fin_cases i <;> simp [f]
    linarith [Real.goldenRatio_sq]
  have hρ : f.perronRoot = Real.goldenRatio := by
    rw [GraphMap.perronRoot_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr
      (zero_lt_one.trans Real.one_lt_goldenRatio).le hv_pos hv_eig
  have hf_nc : f.IsNonCollapsing := fun e ↦ by fin_cases e <;> simp [f]
  have hent : Dynamics.coverEntropy f.toFun Set.univ = (Real.log Real.goldenRatio : EReal) := by
    rw [f.coverEntropy_toFun_eq_log_perronRoot hf_nc, hρ]
  have hwp : Real.goldenRatio.IsWeakPerron := by
    rw [← Real.exp_log (zero_lt_one.trans Real.one_lt_goldenRatio)]
    exact f.isWeakPerron_exp_entropy_of_isErgodic hf_erg
      (isGraphMapRealization_toFun hf_nc) (Real.log_pos Real.one_lt_goldenRatio) hent
  exact ⟨G, inferInstance, hnt, f, hf_erg, hent, hwp⟩

/-- Sharpness witness for `0 < h`: on `cycleGraph 1`, `GraphMap.id` is an ergodic uniform
`1`-expander with topological entropy `0 = Real.log 1`, and `Real.exp 0 = 1` is not a weak Perron
number. -/
theorem exists_zero_entropy_not_isWeakPerron_witness :
    ∃ (G : MetricGraph PUnit.{1} (Fin 1) Empty) (_ : Fact G.IsConnected) (_ : Nontrivial G.Point)
      (f : GraphMap G G),
      f.IsErgodic ∧ f.IsUniformExpander 1 ∧
        Dynamics.coverEntropy f.toFun Set.univ = 0 ∧ ¬ (Real.exp 0).IsWeakPerron := by
  let G := cycleGraph 1 zero_lt_one
  have hf_erg : (GraphMap.id G).IsErgodic := ⟨1, Nat.zero_lt_one, fun i j ↦ by
    fin_cases i; fin_cases j; simp [Finset.Icc_self]⟩
  have hf_exp : (GraphMap.id G).IsUniformExpander 1 := fun e ↦ by simp
  have hent : Dynamics.coverEntropy (GraphMap.id G).toFun Set.univ = 0 := by
    rw [(GraphMap.id G).coverEntropy_toFun_eq_log_of_isUniformExpander hf_exp one_pos,
      Real.log_one, EReal.coe_zero]
  have hnot : ¬ (Real.exp 0).IsWeakPerron := by rw [Real.exp_zero]; exact Real.not_isWeakPerron_one
  exact ⟨G, inferInstance, inferInstance, GraphMap.id G, hf_erg, hf_exp, hent, hnot⟩

end Witnesses

end MetricGraph

