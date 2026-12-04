module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletHeatKernel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sub-Markovianity, Contractivity, and Semigroup Identities for the 1D Dirichlet Heat Semigroup

Properties of the 1D Dirichlet heat kernel `dirichletHeatKernel` and componentwise heat
semigroup `rdHeatSemigroup` / `rdHeatSemigroupMap` on $C([0, 1]; \mathbb{R}^r)$, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Sub-Markovian mass bound `∫ η in Ioo 0 1, dirichletHeatKernel t ξ (projIcc η) ≤ 1`.
2. Componentwise and $C([0, 1]; \mathbb{R}^r)$ operator contractivity
   `‖rdHeatSemigroupMap r t‖ ≤ 1`.
3. Chapman–Kolmogorov kernel identity and semigroup composition law
   `rdHeatSemigroupMap r s ∘L rdHeatSemigroupMap r t = rdHeatSemigroupMap r (s + t)`.

## Main results

- `PaperLib.ProbabilityTheory.integral_dirichletHeatKernel_le_one`
- `PaperLib.ProbabilityTheory.abs_rdHeatSemigroup_le_norm`
- `PaperLib.ProbabilityTheory.norm_rdHeatSemigroupMap_apply_le`
- `PaperLib.ProbabilityTheory.norm_rdHeatSemigroupMap_le_one`
- `PaperLib.ProbabilityTheory.integral_dirichletSineMode_mul_heatKernel`
- `PaperLib.ProbabilityTheory.integral_dirichletHeatKernel_mul_add`
- `PaperLib.ProbabilityTheory.rdHeatSemigroup_add`
- `PaperLib.ProbabilityTheory.rdHeatSemigroupMap_add`

## References

- S. Cerrai, *Stochastic Reaction–Diffusion Systems in Infinite Dimensions*, Probability Theory
  and Related Fields, 2003.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology
open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Sub-Markovian Mass Bound -/

section SubMarkovianMass

/-- Sub-Markovian mass bound for the 1D Dirichlet heat kernel on `(0, 1)`. -/
theorem integral_dirichletHeatKernel_le_one {t : ℝ} (ht : 0 < t) (ξ : unitInterval) :
    ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) ≤ 1 := by
  let u : ℕ → unitInterval → ℝ := fun n η ↦
    min 1 (max 0 (2 * ((n : ℝ) + 3) * min (η : ℝ) (1 - (η : ℝ)) - 1))
  have hu_cont : ∀ n : ℕ, Continuous (u n) := fun n ↦
    continuous_const.min (continuous_const.max ((continuous_const.mul
      (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val))).sub
      continuous_const))
  have hu_nn : ∀ n η, 0 ≤ u n η := fun n η ↦ le_min zero_le_one (le_max_left _ _)
  have hu_le1 : ∀ n η, u n η ≤ 1 := fun n η ↦ min_le_left _ _
  have hu_bd : ∀ n : ℕ, ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        u n (Set.projIcc (0 : ℝ) 1 zero_le_one η) ≤ 1 := fun n ↦ by
    let δ : ℝ := 1 / (2 * ((n : ℝ) + 3))
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 / 2 :=
      one_div_lt_one_div_of_lt two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsupp : ∀ η : unitInterval, (η : ℝ) ≤ δ ∨ 1 - δ ≤ (η : ℝ) → u n η = 0 := fun η hη ↦ by
      have hmin : min (η : ℝ) (1 - (η : ℝ)) ≤ δ :=
        hη.elim (fun h ↦ (min_le_left _ _).trans h) (fun h ↦ (min_le_right _ _).trans (by linarith))
      have hmul : 2 * ((n : ℝ) + 3) * δ = 1 := by simp only [δ]; field_simp
      have hle : 2 * ((n : ℝ) + 3) * min (η : ℝ) (1 - (η : ℝ)) - 1 ≤ 0 := by
        linarith [mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 2 * ((n : ℝ) + 3))]
      simp only [u, max_eq_left hle, min_eq_right zero_le_one]
    exact (integral_dirichletHeatKernel_mul_cutoff_bounds (hu_cont n) (hu_nn n) (hu_le1 n)
      hδ0 hδ1 hsupp ht ξ).2
  let C : ℝ := ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun η : ℝ ↦
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        u n (Set.projIcc (0 : ℝ) 1 zero_le_one η)) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n ↦
    (integrableOn_projIcc_continuous (φ := fun y ↦ dirichletHeatKernel t ξ y * u n y)
      (((continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk continuous_id)).mul
        (hu_cont n))).1
  have hdom : ∀ n : ℕ, ∀ᵐ η ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ‖dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        u n (Set.projIcc (0 : ℝ) 1 zero_le_one η)‖ ≤ C := fun n ↦
    Filter.Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nn n _)]
      exact (mul_le_mul (abs_dirichletHeatKernel_le_tsum ht ξ _) (hu_le1 n _) (hu_nn n _)
        (tsum_nonneg fun _ ↦ by positivity)).trans_eq (mul_one C)
  have hlim : ∀ᵐ η ∂(volume.restrict (Ioo (0 : ℝ) 1)), Tendsto (fun n : ℕ ↦
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        u n (Set.projIcc (0 : ℝ) 1 zero_le_one η)) atTop
      (𝓝 (dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η))) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun η hη ↦ ?_)
    have hproj : ((Set.projIcc (0 : ℝ) 1 zero_le_one η : unitInterval) : ℝ) = η := by
      simp [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hη)]
    have hd : 0 < min η (1 - η) := lt_min hη.1 (sub_pos.mpr hη.2)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min η (1 - η))
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ Eq.symm ?_⟩)
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 : 1 < ((n : ℝ) + 3) * min η (1 - η) :=
      (div_lt_iff₀ hd).mp (hN.trans_le (by linarith))
    have hge : 1 ≤ 2 * ((n : ℝ) + 3) * min η (1 - η) - 1 := by linarith
    simp only [u, hproj, max_eq_right (zero_le_one.trans hge), min_eq_left hge, mul_one]
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ ↦ C) hmeas
    (integrable_const C) hdom hlim) (Filter.Eventually.of_forall hu_bd)

end SubMarkovianMass

/-! ### 2. Contractivity of `rdHeatSemigroup` and `rdHeatSemigroupMap` -/

section SemigroupContractivity

/-- Componentwise $L^\infty$ contractivity `|rdHeatSemigroup r t x i ξ| ≤ ‖x.ofLp i‖` for all
`t : ℝ`. -/
theorem abs_rdHeatSemigroup_le_norm (r : ℕ) (t : ℝ) (x : RDStateSpace r) (i : Fin r)
    (ξ : unitInterval) : |rdHeatSemigroup r t x i ξ| ≤ ‖x.ofLp i‖ := by
  by_cases ht : 0 < t
  · rw [rdHeatSemigroup_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), ← Real.norm_eq_abs]
    have hint1 := integrableOn_projIcc_continuous (φ := fun y ↦
        dirichletHeatKernel t ξ y * x.ofLp i y)
      (((continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk continuous_id)).mul
        (x.ofLp i).continuous)
    have hint2 := integrableOn_projIcc_continuous (φ := fun y ↦
        dirichletHeatKernel t ξ y * ‖x.ofLp i‖)
      (((continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk continuous_id)).mul
        continuous_const)
    calc ‖∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)‖
        ≤ ∫ η in Ioo (0 : ℝ) 1,
            ‖dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) * ‖x.ofLp i‖ := by
          refine setIntegral_mono_on hint1.norm hint2 measurableSet_Ioo fun η _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dirichletHeatKernel_nonneg ht ξ _)]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (x.ofLp i) _)
            (dirichletHeatKernel_nonneg ht ξ _)
      _ = (∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) * ‖x.ofLp i‖ :=
          integral_mul_const _ _
      _ ≤ 1 * ‖x.ofLp i‖ :=
          mul_le_mul_of_nonneg_right (integral_dirichletHeatKernel_le_one ht ξ) (norm_nonneg _)
      _ = ‖x.ofLp i‖ := one_mul _
  · rw [rdHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    exact ContinuousMap.norm_coe_le_norm (x.ofLp i) ξ

/-- Contractivity of `rdHeatSemigroupMap r t` on `RDStateSpace r` for all `t : ℝ`. -/
theorem norm_rdHeatSemigroupMap_apply_le (r : ℕ) (t : ℝ) (x : RDStateSpace r) :
    ‖rdHeatSemigroupMap r t x‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : ‖(rdHeatSemigroupMap r t x).ofLp i‖ ≤ ‖x.ofLp i‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ξ ↦
      (rdHeatSemigroupMap_apply r t x i ξ).symm ▸ abs_rdHeatSemigroup_le_norm r t x i ξ
  exact pow_le_pow_left₀ (norm_nonneg _) hi 2

/-- Operator-norm contractivity `‖rdHeatSemigroupMap r t‖ ≤ 1` for all `t : ℝ`. -/
theorem norm_rdHeatSemigroupMap_le_one (r : ℕ) (t : ℝ) :
    ‖rdHeatSemigroupMap r t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    (norm_rdHeatSemigroupMap_apply_le r t x).trans_eq (one_mul _).symm

end SemigroupContractivity

/-! ### 3. Chapman–Kolmogorov Kernel Identity and Semigroup Law -/

section SemigroupLaw

private lemma summable_exp_neg_pi_sq_mul (t : ℝ) (ht : 0 < t) :
    Summable fun k : ℕ ↦ (Real.exp (-(Real.pi ^ 2 * t))) ^ k :=
  summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos Real.pi_pos) ht)))

private lemma dirichlet_eigenvalue_term_exp_le {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Real.exp (-dirichletEigenvalue k * t) ≤ (Real.exp (-(Real.pi ^ 2 * t))) ^ k := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
  have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hge : (k : ℝ) * Real.pi ^ 2 ≤ (((k : ℝ) + 1) * Real.pi) ^ 2 := by
    calc (k : ℝ) * Real.pi ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 :=
        mul_le_mul_of_nonneg_right hk (sq_nonneg Real.pi)
      _ = (((k : ℝ) + 1) * Real.pi) ^ 2 := by ring
  linarith [mul_le_mul_of_nonneg_right hge ht.le]

/-- Eigenfunction action of the 1D Dirichlet heat kernel on `dirichletSineMode j`. -/
theorem integral_dirichletSineMode_mul_heatKernel (j : ℕ) {t : ℝ} (ht : 0 < t)
    (η : unitInterval) :
    ∫ ζ in Ioo (0 : ℝ) 1,
      dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
        dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) η =
      Real.exp (-dirichletEigenvalue j * t) * dirichletSineMode j η := by
  let F : ℕ → ℝ → ℝ := fun k ζ ↦
    (Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k η) *
      (dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ζ))
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hF_bd : ∀ k ζ, ‖F k ζ‖ ≤ 2 * Real.sqrt 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k :=
    fun k ζ ↦ by
      rw [Real.norm_eq_abs]; simp only [F, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hm2 : |dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)| *
          |dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)| ≤ 2 :=
        (mul_le_mul (abs_dirichletSineMode_le j _) (abs_dirichletSineMode_le k _)
          (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
      have h1 := mul_le_mul (dirichlet_eigenvalue_term_exp_le ht k) (abs_dirichletSineMode_le k η)
        (abs_nonneg _) (pow_nonneg (Real.exp_nonneg _) k)
      exact (mul_le_mul h1 hm2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (pow_nonneg (Real.exp_nonneg _) k) (Real.sqrt_nonneg 2))).trans_eq (by ring)
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioo (0 : ℝ) 1)) := fun k ↦
    integrableOn_projIcc_continuous (φ := fun y ↦
      (Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k η) *
        (dirichletSineMode j y * dirichletSineMode k y))
      (continuous_const.mul ((continuous_dirichletSineMode j).mul (continuous_dirichletSineMode k)))
  have hF_sum : Summable fun k : ℕ ↦ ∫ ζ in Ioo (0 : ℝ) 1, ‖F k ζ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
      (integral_mono (hF_int k).norm (integrable_const _) (hF_bd k)).trans_eq
        (by rw [setIntegral_const, Measure.real_def, Real.volume_Ioo]; simp))
      ((summable_exp_neg_pi_sq_mul t ht).mul_left (2 * Real.sqrt 2))
  have hker : ∀ ζ : ℝ, dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
      dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) η = ∑' k : ℕ, F k ζ := fun ζ ↦ by
    rw [dirichletHeatKernel_def, ← (summable_dirichletHeatKernel_series ht _ η).tsum_mul_left]
    exact tsum_congr fun k ↦ by dsimp only [F]; ring
  simp_rw [hker, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ k : ℕ, ∫ ζ in Ioo (0 : ℝ) 1, F k ζ =
      if k = j then Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k η else 0 := by
    intro k; dsimp only [F]; rw [integral_const_mul, integral_dirichletSineMode_mul]
    by_cases hkj : k = j <;> simp [hkj, Ne.symm]
  simp_rw [hterm, tsum_ite_eq]

/-- Chapman–Kolmogorov identity for the 1D Dirichlet heat kernel on `(0, 1)`. -/
theorem integral_dirichletHeatKernel_mul_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ξ η : unitInterval) :
    ∫ ζ in Ioo (0 : ℝ) 1,
      dirichletHeatKernel s ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
        dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) η =
      dirichletHeatKernel (s + t) ξ η := by
  let C_t : ℝ := ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k
  have hCt0 : 0 ≤ C_t := tsum_nonneg fun _ ↦ by positivity
  let F : ℕ → ℝ → ℝ := fun j ζ ↦
    (Real.exp (-dirichletEigenvalue j * s) * dirichletSineMode j ξ) *
      (dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
        dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) η)
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hF_bd : ∀ j ζ, ‖F j ζ‖ ≤ (2 * C_t) * (Real.exp (-(Real.pi ^ 2 * s))) ^ j := fun j ζ ↦ by
    rw [Real.norm_eq_abs]; simp only [F, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmode : |dirichletSineMode j ξ| *
        |dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)| ≤ 2 :=
      (mul_le_mul (abs_dirichletSineMode_le j ξ) (abs_dirichletSineMode_le j _)
        (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
    have h1 := mul_le_mul (dirichlet_eigenvalue_term_exp_le hs j) hmode
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg (Real.exp_nonneg _) j)
    calc Real.exp (-dirichletEigenvalue j * s) * |dirichletSineMode j ξ| *
          (|dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)| *
            |dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) η|)
        = (Real.exp (-dirichletEigenvalue j * s) * (|dirichletSineMode j ξ| *
            |dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)|)) *
            |dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) η| := by ring
      _ ≤ (Real.exp (-(Real.pi ^ 2 * s)) ^ j * 2) * C_t :=
          mul_le_mul h1 (abs_dirichletHeatKernel_le_tsum ht _ _) (abs_nonneg _)
            (mul_nonneg (pow_nonneg (Real.exp_nonneg _) j) zero_le_two)
      _ = (2 * C_t) * (Real.exp (-(Real.pi ^ 2 * s))) ^ j := by simp only [C_t]; ring
  have hF_int : ∀ j : ℕ, Integrable (F j) (volume.restrict (Ioo (0 : ℝ) 1)) := fun j ↦
    integrableOn_projIcc_continuous (φ := fun y ↦
      (Real.exp (-dirichletEigenvalue j * s) * dirichletSineMode j ξ) *
        (dirichletSineMode j y * dirichletHeatKernel t y η))
      (continuous_const.mul ((continuous_dirichletSineMode j).mul
        ((continuous_dirichletHeatKernel_of_pos ht).comp (continuous_id.prodMk continuous_const))))
  have hF_sum : Summable fun j : ℕ ↦ ∫ ζ in Ioo (0 : ℝ) 1, ‖F j ζ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦
      (integral_mono (hF_int j).norm (integrable_const _) (hF_bd j)).trans_eq
        (by rw [setIntegral_const, Measure.real_def, Real.volume_Ioo]; simp))
      ((summable_exp_neg_pi_sq_mul s hs).mul_left (2 * C_t))
  have hker : ∀ ζ : ℝ, dirichletHeatKernel s ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
      dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) η = ∑' j : ℕ, F j ζ := fun ζ ↦ by
    rw [dirichletHeatKernel_def, ← (summable_dirichletHeatKernel_series hs ξ _).tsum_mul_right]
    exact tsum_congr fun j ↦ by dsimp only [F]; ring
  simp_rw [hker, ← integral_tsum_of_summable_integral_norm hF_int hF_sum, dirichletHeatKernel_def]
  refine tsum_congr fun j ↦ ?_; dsimp only [F]
  rw [integral_const_mul, integral_dirichletSineMode_mul_heatKernel j ht η,
    show -dirichletEigenvalue j * (s + t) =
      (-dirichletEigenvalue j * s) + (-dirichletEigenvalue j * t) by ring, Real.exp_add]
  ring

/-- Semigroup identity
`rdHeatSemigroup r s (rdHeatSemigroupMap r t x) = rdHeatSemigroup r (s + t) x`
for `0 ≤ s` and `0 ≤ t`. -/
theorem rdHeatSemigroup_add (r : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : RDStateSpace r) (i : Fin r) (ξ : unitInterval) :
    rdHeatSemigroup r s (rdHeatSemigroupMap r t x) i ξ = rdHeatSemigroup r (s + t) x i ξ := by
  rcases eq_or_lt_of_le hs with rfl | hs0
  · rw [zero_add, rdHeatSemigroup_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)),
      rdHeatSemigroupMap_apply]
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [add_zero, rdHeatSemigroupMap_zero, ContinuousLinearMap.id_apply]
  have hst : 0 < s + t := add_pos hs0 ht0
  rw [rdHeatSemigroup_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs0 h),
    rdHeatSemigroup_def, ite_eq_left_iff.mpr (fun h ↦ absurd hst h)]
  simp_rw [rdHeatSemigroupMap_apply, rdHeatSemigroup_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h)]
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  let G : ℝ → ℝ → ℝ := fun ζ η ↦
    dirichletHeatKernel s ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
      (dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
        (Set.projIcc (0 : ℝ) 1 zero_le_one η) * x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η))
  let C_s : ℝ := ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * s))) ^ k
  let C_t : ℝ := ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k
  have hCs0 : 0 ≤ C_s := tsum_nonneg fun _ ↦ by positivity
  have hCt0 : 0 ≤ C_t := tsum_nonneg fun _ ↦ by positivity
  have hpj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) :=
    continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  have hG_cont : Continuous (Function.uncurry G) :=
    ((continuous_dirichletHeatKernel_of_pos hs0).comp
        (continuous_const.prodMk (hpj.comp continuous_fst))).mul
      (((continuous_dirichletHeatKernel_of_pos ht0).comp
          ((hpj.comp continuous_fst).prodMk (hpj.comp continuous_snd))).mul
        ((x.ofLp i).continuous.comp (hpj.comp continuous_snd)))
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    refine Integrable.mono' (integrable_const (C_s * (C_t * ‖x.ofLp i‖)))
      hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (abs_dirichletHeatKernel_le_tsum hs0 _ _)
      (mul_le_mul (abs_dirichletHeatKernel_le_tsum ht0 _ _)
        (ContinuousMap.norm_coe_le_norm (x.ofLp i) _) (abs_nonneg _) hCt0) (by positivity) hCs0
  have hpush : (∫ ζ in Ioo (0 : ℝ) 1,
      dirichletHeatKernel s ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
        (∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
            (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η))) =
      ∫ ζ in Ioo (0 : ℝ) 1, ∫ η in Ioo (0 : ℝ) 1, G ζ η :=
    integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ (integral_const_mul _ _).symm)
  rw [hpush, integral_integral_swap hG_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  have hrew : (fun ζ : ℝ ↦ G ζ η) = fun ζ : ℝ ↦
      (dirichletHeatKernel s ξ (Set.projIcc (0 : ℝ) 1 zero_le_one ζ) *
        dirichletHeatKernel t (Set.projIcc (0 : ℝ) 1 zero_le_one ζ)
          (Set.projIcc (0 : ℝ) 1 zero_le_one η)) *
        x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η) := by ext ζ; dsimp only [G]; ring
  dsimp only; rw [hrew, integral_mul_const, integral_dirichletHeatKernel_mul_add hs0 ht0]

/-- Semigroup composition law
`rdHeatSemigroupMap r s ∘L rdHeatSemigroupMap r t = rdHeatSemigroupMap r (s + t)`
for `0 ≤ s` and `0 ≤ t`. -/
theorem rdHeatSemigroupMap_add (r : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rdHeatSemigroupMap r s ∘L rdHeatSemigroupMap r t = rdHeatSemigroupMap r (s + t) := by
  ext x i ξ
  rw [ContinuousLinearMap.comp_apply, rdHeatSemigroupMap_apply, rdHeatSemigroupMap_apply]
  exact rdHeatSemigroup_add r hs ht x i ξ

end SemigroupLaw

/-! ### 4. Non-Degenerate Strict Positivity and Contractivity Witness -/

section Witness

private theorem witness_dirichletHeatSemigroup :
    ∃ x : RDStateSpace 2, x ≠ 0 ∧
      0 < dirichletHeatKernel 1 ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ ∧
      ‖rdHeatSemigroupMap 2 1 x‖ ≤ ‖x‖ := by
  let x : RDStateSpace 2 := WithLp.toLp 2 fun _ : Fin 2 ↦ ContinuousMap.const unitInterval (1 : ℝ)
  have hx0 : x ≠ 0 := fun h ↦
    by simpa [x] using congr_arg (fun z : RDStateSpace 2 ↦ (z.ofLp 0) 0) h
  let ξ₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  have hker_pos : 0 < dirichletHeatKernel 1 ξ₀ ξ₀ := by
    rw [dirichletHeatKernel_def]
    have hs := summable_dirichletHeatKernel_series zero_lt_one ξ₀ ξ₀
    have hnn : ∀ k : ℕ, 0 ≤ Real.exp (-dirichletEigenvalue k * 1) *
        dirichletSineMode k ξ₀ * dirichletSineMode k ξ₀ := fun k ↦ by
      rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
    have hsin : dirichletSineMode 0 ξ₀ = Real.sqrt 2 := by
      rw [dirichletSineMode_apply, show ((↑(0 : ℕ) : ℝ) + 1) * Real.pi * (ξ₀ : ℝ) = Real.pi / 2 by
        simp [ξ₀]; ring, Real.sin_pi_div_two, mul_one]
    have hterm0 : 0 < Real.exp (-dirichletEigenvalue 0 * 1) *
        dirichletSineMode 0 ξ₀ * dirichletSineMode 0 ξ₀ := by
      rw [hsin, mul_assoc, Real.mul_self_sqrt zero_le_two]; exact mul_pos (Real.exp_pos _) two_pos
    exact hterm0.trans_le (hs.le_tsum 0 fun k _ ↦ hnn k)
  exact ⟨x, hx0, hker_pos, norm_rdHeatSemigroupMap_apply_le 2 1 x⟩

end Witness

end PaperLib.ProbabilityTheory
