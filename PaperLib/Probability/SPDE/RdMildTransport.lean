module

public import PaperLib.Probability.SPDE.RdL2Transport
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.PSeries
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish

/-!
# Reaction–Diffusion Mild Equation Transport and Lipschitz Path-Law Uniqueness

Transports the 1D Dirichlet heat semigroup and feedback/unperturbed reaction–diffusion mild
equations from `RDStateSpace r` into `RDL2Space r`, proves path-law and relative-entropy
invariance of the shifted `rdEmbedL2 r` embedding on `C(Icc 0 T, RDStateSpace r)`, and reduces
globally Lipschitz Duhamel-remainder path-law uniqueness in `RDStateSpace r` to the
Hilbert-space path-law uniqueness theorem in `RDL2Space r`, under standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.rdEmbedL2_rdHeatSemigroupMap`,
  `PaperLib.ProbabilityTheory.rdEmbedL2_feedback_mild_at`,
  `PaperLib.ProbabilityTheory.isWeakMildSolution_rdEmbedL2`
- `PaperLib.ProbabilityTheory.hasSamePathLaw_duhamel_of_rdEmbedL2`,
  `PaperLib.ProbabilityTheory.klDiv_pathLawOn_duhamel_eq_rdEmbedL2`,
  `PaperLib.ProbabilityTheory.rd_lipschitz_pathLaw_unique_of_hilbert`

## References

- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probab. Theory Relat. Fields* 125(2), 271–304 (2003), DOI
  `10.1007/s00440-002-0230-6`.
- G. Da Prato & J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Thms. 7.2 & 10.14, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology lp

namespace PaperLib.ProbabilityTheory

/-! ### 1. Dirichlet Heat Semigroup and Mild Equation Transport to `RDL2Space r` -/

section MildEquationTransport

private lemma geom_sum_le_inv_aux {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hq1)]
  have hmul : (∑ k ∈ Finset.range N, q ^ k) * (1 - q) = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [hmul]; linarith [pow_nonneg hq0 N]

private lemma dirichletHeatKernel_bound_const {u : ℝ} (hu : 0 < u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ η : unitInterval, |dirichletHeatKernel u ξ η| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_abs.comp (continuous_dirichletHeatKernel_of_pos hu)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun ξ η ↦ ?_⟩
  have h1 := hM (ξ, η) (mem_univ _)
  dsimp only [Function.comp_def] at h1
  rw [Real.norm_eq_abs, abs_abs] at h1
  exact h1.trans (le_max_left M 0)

private lemma integral_dirichletHeatKernel_mul_sine {u : ℝ} (hu : 0 < u) (k₀ : ℕ)
    (η : unitInterval) :
    (∫ ξ in Ioo (0 : ℝ) 1,
      dirichletHeatKernel u (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) η *
        dirichletSineMode k₀ (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) =
      Real.exp (-dirichletEigenvalue k₀ * u) * dirichletSineMode k₀ η := by
  let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hp_cont : Continuous p := continuous_projIcc
  let S : ℕ → ℝ → ℝ := fun N ξ ↦
    (∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * u) *
      dirichletSineMode k (p ξ) * dirichletSineMode k η) * dirichletSineMode k₀ (p ξ)
  have hS_lim : ∀ ξ : ℝ, Tendsto (fun N ↦ S N ξ) atTop
      (𝓝 (dirichletHeatKernel u (p ξ) η * dirichletSineMode k₀ (p ξ))) := fun ξ ↦
    ((tendstoUniformly_dirichletHeatKernel_of_pos hu).tendsto_at (p ξ, η)).mul_const _
  have hS_meas : ∀ N, AEStronglyMeasurable (S N) (volume.restrict (Ioo (0 : ℝ) 1)) := fun N ↦ by
    have hcont : Continuous (S N) :=
      (continuous_finsetSum _ fun k _ ↦
        (continuous_const.mul ((continuous_dirichletSineMode k).comp hp_cont)).mul
          continuous_const).mul ((continuous_dirichletSineMode k₀).comp hp_cont)
    exact hcont.aestronglyMeasurable
  -- Uniform bound on S N ξ using the geometric majorant
  let q : ℝ := Real.exp (-(Real.pi ^ 2 * u))
  have hq_nn : 0 ≤ q := Real.exp_nonneg _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by have := sq_pos_of_pos Real.pi_pos; nlinarith)
  let M : ℝ := (2 / (1 - q)) * Real.sqrt 2
  have hS_bd : ∀ N, ∀ᵐ ξ ∂volume.restrict (Ioo (0 : ℝ) 1), ‖S N ξ‖ ≤ M := fun N ↦
    Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hsum_le : |∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * u) *
          dirichletSineMode k (p ξ) * dirichletSineMode k η| ≤ 2 / (1 - q) := by
        calc |∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * u) *
              dirichletSineMode k (p ξ) * dirichletSineMode k η|
            ≤ ∑ k ∈ Finset.range N, |Real.exp (-dirichletEigenvalue k * u) *
              dirichletSineMode k (p ξ) * dirichletSineMode k η| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N, 2 * q ^ k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hm : |dirichletSineMode k (p ξ)| * |dirichletSineMode k η| ≤ 2 :=
                (mul_le_mul (abs_dirichletSineMode_le k _) (abs_dirichletSineMode_le k _)
                  (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
              have hexp : Real.exp (-dirichletEigenvalue k * u) ≤ q ^ k := by
                rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
                have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
                  nlinarith [Nat.cast_nonneg (α := ℝ) k]
                nlinarith [mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg Real.pi) hu.le)]
              nlinarith [mul_le_mul hexp hm (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                (by positivity)]
          _ = 2 * ∑ k ∈ Finset.range N, q ^ k := (Finset.mul_sum ..).symm
          _ ≤ 2 * (1 - q)⁻¹ := by
              gcongr
              exact geom_sum_le_inv_aux hq_nn hq_lt N
          _ = 2 / (1 - q) := by ring
      exact mul_le_mul hsum_le (abs_dirichletSineMode_le k₀ _) (abs_nonneg _)
        (div_nonneg zero_le_two (by linarith))
  have hint_M : Integrable (fun _ : ℝ ↦ M) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
    exact integrable_const M
  have hlim_int : Tendsto (fun N ↦ ∫ ξ in Ioo (0 : ℝ) 1, S N ξ) atTop
      (𝓝 (∫ ξ in Ioo (0 : ℝ) 1,
        dirichletHeatKernel u (p ξ) η * dirichletSineMode k₀ (p ξ))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M) hS_meas hint_M hS_bd
      (Eventually.of_forall hS_lim)
  have hval : ∀ N : ℕ, k₀ < N →
      (∫ ξ in Ioo (0 : ℝ) 1, S N ξ) =
        Real.exp (-dirichletEigenvalue k₀ * u) * dirichletSineMode k₀ η := fun N hN ↦ by
    have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
    have hsum_eq : S N = fun ξ ↦ ∑ k ∈ Finset.range N,
        (Real.exp (-dirichletEigenvalue k * u) * dirichletSineMode k η) *
          (dirichletSineMode k (p ξ) * dirichletSineMode k₀ (p ξ)) := by
      ext ξ; simp only [S, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq, integral_finsetSum]
    · simp_rw [integral_const_mul, p, integral_dirichletSineMode_mul]
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_range.mpr hN) h)]
      simp
    · intro k _
      have hc : Continuous fun ξ : ℝ ↦
          (Real.exp (-dirichletEigenvalue k * u) * dirichletSineMode k η) *
            (dirichletSineMode k (p ξ) * dirichletSineMode k₀ (p ξ)) :=
        continuous_const.mul (((continuous_dirichletSineMode k).comp hp_cont).mul
          ((continuous_dirichletSineMode k₀).comp hp_cont))
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlim_const : Tendsto (fun N ↦ ∫ ξ in Ioo (0 : ℝ) 1, S N ξ) atTop
      (𝓝 (Real.exp (-dirichletEigenvalue k₀ * u) * dirichletSineMode k₀ η)) :=
    tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ hval N (by omega)
  exact tendsto_nhds_unique hlim_int hlim_const

/-- The 1D Dirichlet heat semigroup in `RDStateSpace r` intertwines with the spectral semigroup
on `RDL2Space r` under `rdEmbedL2 r`. -/
theorem rdEmbedL2_rdHeatSemigroupMap {r : ℕ} (hr : 0 < r) (t : ℝ) (x : RDStateSpace r) :
    rdEmbedL2 r (rdHeatSemigroupMap r t x) =
      (rdDirichletBasis hr).spectralSemigroupOp (rdDirichletEigenvalue hr)
        (rdDirichletEigenvalue_nonneg hr) t (rdEmbedL2 r x) := by
  let b := rdDirichletBasis hr
  let ev := rdDirichletEigenvalue hr
  let hev := rdDirichletEigenvalue_nonneg hr
  by_cases ht : 0 < t
  · refine b.repr.injective ?_
    ext n
    rw [b.repr_apply_apply, b.repr_apply_apply]
    rw [real_inner_comm]
    conv_rhs => rw [real_inner_comm]
    let i₀ : Fin r := (rdIdxEquiv hr n).1
    let k₀ : ℕ := (rdIdxEquiv hr n).2
    have hrhs : ⟪b.spectralSemigroupOp ev hev t (rdEmbedL2 r x), b n⟫_ℝ =
        Real.exp (-dirichletEigenvalue k₀ * t) * ⟪rdEmbedL2 r x, b n⟫_ℝ := by
      rw [real_inner_comm, ← b.repr_apply_apply, b.repr_spectralSemigroupOp ev hev t,
        b.repr_apply_apply, real_inner_comm, max_eq_left ht.le]
      exact congrArg (fun c ↦ Real.exp (-c * t) * ⟪rdEmbedL2 r x, b n⟫_ℝ)
        (rdDirichletEigenvalue_apply hr n)
    rw [hrhs, show b n = rdEmbedL2 r (rdDirichletMode hr n) from rdDirichletBasis_apply hr n,
      inner_rdEmbedL2_rdDirichletMode, inner_rdEmbedL2_rdDirichletMode]
    let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
    have hp_cont : Continuous p := continuous_projIcc
    have hlhs : (∫ ξ in Ioo (0 : ℝ) 1,
        ((rdEmbedL2 r (rdHeatSemigroupMap r t x) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i₀ *
          dirichletSineMode k₀ (p ξ)) =
        ∫ ξ in Ioo (0 : ℝ) 1,
          (∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel t (p ξ) (p η) * x.ofLp i₀ (p η)) *
            dirichletSineMode k₀ (p ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (rdEmbedL2_ae_eq r (rdHeatSemigroupMap r t x))] with ξ hξ
      rw [hξ]; simp [rdHeatSemigroupMap_apply, rdHeatSemigroup_def, ht, p]
    have hx_eq : (∫ η in Ioo (0 : ℝ) 1,
        ((rdEmbedL2 r x : ℝ → EuclideanSpace ℝ (Fin r)) η).ofLp i₀ *
          dirichletSineMode k₀ (p η)) =
        ∫ η in Ioo (0 : ℝ) 1, x.ofLp i₀ (p η) * dirichletSineMode k₀ (p η) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (rdEmbedL2_ae_eq r x)] with η hη
      rw [hη]
    change (∫ ξ in Ioo (0 : ℝ) 1,
        ((rdEmbedL2 r (rdHeatSemigroupMap r t x) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i₀ *
          dirichletSineMode k₀ (p ξ)) =
      Real.exp (-dirichletEigenvalue k₀ * t) *
        ∫ η in Ioo (0 : ℝ) 1,
          ((rdEmbedL2 r x : ℝ → EuclideanSpace ℝ (Fin r)) η).ofLp i₀ *
            dirichletSineMode k₀ (p η)
    rw [hlhs, hx_eq]
    -- Push `dirichletSineMode k₀ (p ξ)` inside the η-integral and apply Fubini
    have hpush : (∫ ξ in Ioo (0 : ℝ) 1,
        (∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel t (p ξ) (p η) * x.ofLp i₀ (p η)) *
          dirichletSineMode k₀ (p ξ)) =
        ∫ ξ in Ioo (0 : ℝ) 1, ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel t (p ξ) (p η) * x.ofLp i₀ (p η) * dirichletSineMode k₀ (p ξ) := by
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ (integral_mul_const _ _).symm)
    rw [hpush]
    have hint_prod : Integrable (fun q : ℝ × ℝ ↦
        dirichletHeatKernel t (p q.1) (p q.2) * x.ofLp i₀ (p q.2) * dirichletSineMode k₀ (p q.1))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      obtain ⟨M, hM_nn, hM⟩ := dirichletHeatKernel_bound_const ht
      have hcont : Continuous fun q : ℝ × ℝ ↦
          dirichletHeatKernel t (p q.1) (p q.2) * x.ofLp i₀ (p q.2) *
            dirichletSineMode k₀ (p q.1) :=
        (((continuous_dirichletHeatKernel_of_pos ht).comp
          ((hp_cont.comp continuous_fst).prodMk (hp_cont.comp continuous_snd))).mul
          (((x.ofLp i₀).continuous.comp hp_cont).comp continuous_snd)).mul
          (((continuous_dirichletSineMode k₀).comp hp_cont).comp continuous_fst)
      refine Integrable.of_bound hcont.aestronglyMeasurable
        (M * ‖x.ofLp i₀‖ * Real.sqrt 2) (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hM _ _) (ContinuousMap.norm_coe_le_norm (x.ofLp i₀) _)
        (abs_nonneg _) hM_nn) (abs_dirichletSineMode_le k₀ _) (abs_nonneg _)
        (mul_nonneg hM_nn (norm_nonneg _))
    rw [integral_integral_swap hint_prod]
    have hinner : ∀ η : ℝ, (∫ ξ in Ioo (0 : ℝ) 1,
        dirichletHeatKernel t (p ξ) (p η) * x.ofLp i₀ (p η) * dirichletSineMode k₀ (p ξ)) =
        Real.exp (-dirichletEigenvalue k₀ * t) *
          (x.ofLp i₀ (p η) * dirichletSineMode k₀ (p η)) := fun η ↦ by
      have hrearr : (fun ξ : ℝ ↦
          dirichletHeatKernel t (p ξ) (p η) * x.ofLp i₀ (p η) * dirichletSineMode k₀ (p ξ)) =
          fun ξ ↦ x.ofLp i₀ (p η) *
            (dirichletHeatKernel t (p ξ) (p η) * dirichletSineMode k₀ (p ξ)) := by
        ext ξ; ring
      rw [hrearr, integral_const_mul, integral_dirichletHeatKernel_mul_sine ht k₀ (p η)]
      ring
    simp_rw [hinner, integral_const_mul]
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [rdHeatSemigroupMap_of_nonpos hle, HilbertBasis.spectralSemigroupOp_of_nonpos _ _ _ hle]
    rfl

private lemma exp_neg_le_rpow_neg_three_fourths {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ x ^ (-(3 / 4 : ℝ)) := by
  rw [Real.exp_neg, Real.rpow_neg hx.le, inv_le_inv₀ (Real.exp_pos x) (Real.rpow_pos_of_pos hx _)]
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx.le hx1 (by norm_num)).trans (by linarith)
  · have hge : 1 ≤ x := le_of_not_ge hx1
    exact (Real.rpow_le_rpow_of_exponent_le hge (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)

private lemma exists_dirichletHeatKernel_L2_bound :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {u : ℝ}, 0 < u → ∀ ξ : unitInterval,
      (∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel u ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) ^ 2) ≤
        C_K * u ^ (-(3 / 4 : ℝ)) := by
  have hsum_p : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine ((summable_nat_add_iff 1).mpr h1).congr fun k ↦ ?_
    rw [← Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
  let S_p : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have hSp_pos : 0 < S_p := by
    have h0 : (0 : ℝ) < ((0 : ℕ) + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
    exact h0.trans_le (hsum_p.le_tsum 0 fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
  let C_K : ℝ := 2 * (2 * Real.pi ^ 2) ^ (-(3 / 4 : ℝ)) * S_p
  refine ⟨C_K, by positivity, fun {u} hu ξ ↦ ?_⟩
  let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hp_cont : Continuous p := continuous_projIcc
  let F : ℕ → ℝ → ℝ := fun N η ↦
    (∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * u) *
      dirichletSineMode k ξ * dirichletSineMode k (p η)) ^ 2
  have hF_lim : ∀ η : ℝ, Tendsto (fun N ↦ F N η) atTop
      (𝓝 (dirichletHeatKernel u ξ (p η) ^ 2)) := fun η ↦
    (((tendstoUniformly_dirichletHeatKernel_of_pos hu).tendsto_at (ξ, p η)).pow 2)
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ioo (0 : ℝ) 1)) := fun N ↦ by
    have hc : Continuous (F N) :=
      (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((continuous_dirichletSineMode k).comp hp_cont)).pow 2
    exact hc.aestronglyMeasurable
  let q : ℝ := Real.exp (-(Real.pi ^ 2 * u))
  have hq_nn : 0 ≤ q := Real.exp_nonneg _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by have := sq_pos_of_pos Real.pi_pos; nlinarith)
  let M : ℝ := (2 / (1 - q)) ^ 2
  have hF_bd : ∀ N, ∀ᵐ η ∂volume.restrict (Ioo (0 : ℝ) 1), ‖F N η‖ ≤ M := fun N ↦
    Eventually.of_forall fun η ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hsum_le : |∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * u) *
          dirichletSineMode k ξ * dirichletSineMode k (p η)| ≤ 2 / (1 - q) := by
        calc _ ≤ ∑ k ∈ Finset.range N, |Real.exp (-dirichletEigenvalue k * u) *
              dirichletSineMode k ξ * dirichletSineMode k (p η)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N, 2 * q ^ k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hm : |dirichletSineMode k ξ| * |dirichletSineMode k (p η)| ≤ 2 :=
                (mul_le_mul (abs_dirichletSineMode_le k _) (abs_dirichletSineMode_le k _)
                  (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
              have hexp : Real.exp (-dirichletEigenvalue k * u) ≤ q ^ k := by
                rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
                have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
                  nlinarith [Nat.cast_nonneg (α := ℝ) k]
                nlinarith [mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg Real.pi) hu.le)]
              nlinarith [mul_le_mul hexp hm (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                (by positivity)]
          _ = 2 * ∑ k ∈ Finset.range N, q ^ k := (Finset.mul_sum ..).symm
          _ ≤ 2 * (1 - q)⁻¹ := by
              gcongr; exact geom_sum_le_inv_aux hq_nn hq_lt N
          _ = 2 / (1 - q) := by ring
      exact pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
  have hint_M : Integrable (fun _ : ℝ ↦ M) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
    exact integrable_const M
  have hlim_int : Tendsto (fun N ↦ ∫ η in Ioo (0 : ℝ) 1, F N η) atTop
      (𝓝 (∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel u ξ (p η) ^ 2)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M) hF_meas hint_M hF_bd
      (Eventually.of_forall hF_lim)
  refine le_of_tendsto hlim_int (Eventually.of_forall fun N ↦ ?_)
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hexpand : F N = fun η ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (Real.exp (-dirichletEigenvalue j * u) * dirichletSineMode j ξ *
        (Real.exp (-dirichletEigenvalue k * u) * dirichletSineMode k ξ)) *
        (dirichletSineMode j (p η) * dirichletSineMode k (p η)) := by
    ext η; dsimp only [F]; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexpand, integral_finsetSum]
  · have hinner : ∀ j ∈ Finset.range N,
        (∫ η in Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range N,
          (Real.exp (-dirichletEigenvalue j * u) * dirichletSineMode j ξ *
            (Real.exp (-dirichletEigenvalue k * u) * dirichletSineMode k ξ)) *
            (dirichletSineMode j (p η) * dirichletSineMode k (p η))) =
          Real.exp (-2 * dirichletEigenvalue j * u) * dirichletSineMode j ξ ^ 2 := fun j hj ↦ by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, p, integral_dirichletSineMode_mul]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (fun h ↦ absurd hj h)]
        simp only [↓reduceIte, mul_one]
        rw [show -2 * dirichletEigenvalue j * u =
            (-dirichletEigenvalue j * u) + (-dirichletEigenvalue j * u) by ring, Real.exp_add]
        ring
      · intro k _
        have hc : Continuous fun η : ℝ ↦
            (Real.exp (-dirichletEigenvalue j * u) * dirichletSineMode j ξ *
              (Real.exp (-dirichletEigenvalue k * u) * dirichletSineMode k ξ)) *
              (dirichletSineMode j (p η) * dirichletSineMode k (p η)) :=
          continuous_const.mul (((continuous_dirichletSineMode j).comp hp_cont).mul
            ((continuous_dirichletSineMode k).comp hp_cont))
        exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [Finset.sum_congr rfl hinner]
    have hterm : ∀ j : ℕ, Real.exp (-2 * dirichletEigenvalue j * u) * dirichletSineMode j ξ ^ 2 ≤
        2 * (2 * Real.pi ^ 2) ^ (-(3 / 4 : ℝ)) * u ^ (-(3 / 4 : ℝ)) *
          ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := fun j ↦ by
      have harg_pos : 0 < 2 * dirichletEigenvalue j * u :=
        mul_pos (mul_pos two_pos (dirichletEigenvalue_pos j)) hu
      have hexp : Real.exp (-2 * dirichletEigenvalue j * u) ≤
          (2 * dirichletEigenvalue j * u) ^ (-(3 / 4 : ℝ)) := by
        simpa [neg_mul] using exp_neg_le_rpow_neg_three_fourths harg_pos
      have hmode : dirichletSineMode j ξ ^ 2 ≤ 2 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_dirichletSineMode_le j ξ) 2).trans_eq
          (Real.sq_sqrt zero_le_two)
      have hpow : (2 * dirichletEigenvalue j * u) ^ (-(3 / 4 : ℝ)) =
          (2 * Real.pi ^ 2) ^ (-(3 / 4 : ℝ)) * u ^ (-(3 / 4 : ℝ)) *
            ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [dirichletEigenvalue_apply, mul_pow,
          show 2 * (((j : ℝ) + 1) ^ 2 * Real.pi ^ 2) * u =
            ((2 * Real.pi ^ 2) * u) * ((j : ℝ) + 1) ^ 2 by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hu.le,
          ← Real.rpow_natCast ((j : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      calc Real.exp (-2 * dirichletEigenvalue j * u) * dirichletSineMode j ξ ^ 2
          ≤ (2 * dirichletEigenvalue j * u) ^ (-(3 / 4 : ℝ)) * 2 :=
            mul_le_mul hexp hmode (sq_nonneg _) (Real.rpow_nonneg harg_pos.le _)
        _ = 2 * (2 * Real.pi ^ 2) ^ (-(3 / 4 : ℝ)) * u ^ (-(3 / 4 : ℝ)) *
              ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by rw [hpow]; ring
    calc ∑ j ∈ Finset.range N,
            Real.exp (-2 * dirichletEigenvalue j * u) * dirichletSineMode j ξ ^ 2
        ≤ ∑ j ∈ Finset.range N,
            (2 * (2 * Real.pi ^ 2) ^ (-(3 / 4 : ℝ)) * u ^ (-(3 / 4 : ℝ))) *
              ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (2 * (2 * Real.pi ^ 2) ^ (-(3 / 4 : ℝ)) * u ^ (-(3 / 4 : ℝ))) *
            ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ (2 * (2 * Real.pi ^ 2) ^ (-(3 / 4 : ℝ)) * u ^ (-(3 / 4 : ℝ))) * S_p := by
          gcongr
          exact hsum_p.sum_le_tsum (Finset.range N) fun _ _ ↦ Real.rpow_nonneg (by positivity) _
      _ = C_K * u ^ (-(3 / 4 : ℝ)) := by dsimp [C_K]; ring
  · intro j _
    have hc : Continuous fun η : ℝ ↦ ∑ k ∈ Finset.range N,
        (Real.exp (-dirichletEigenvalue j * u) * dirichletSineMode j ξ *
          (Real.exp (-dirichletEigenvalue k * u) * dirichletSineMode k ξ)) *
          (dirichletSineMode j (p η) * dirichletSineMode k (p η)) :=
      continuous_finsetSum _ fun k _ ↦ continuous_const.mul
        (((continuous_dirichletSineMode j).comp hp_cont).mul
          ((continuous_dirichletSineMode k).comp hp_cont))
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma abs_integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    |∫ η in Ioo (0 : ℝ) 1, f η * g η| ≤
      Real.sqrt (∫ η in Ioo (0 : ℝ) 1, f η ^ 2) *
        Real.sqrt (∫ η in Ioo (0 : ℝ) 1, g η ^ 2) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have mkLp : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc (0 : ℝ) 1) → MemLp h 2 μ := fun hh ↦
    (memLp_two_iff_integrable_sq_norm (hh.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))).mpr
      ((hh.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hnorm : ∀ {h : ℝ → ℝ} (hh : MemLp h 2 μ),
      ‖hh.toLp h‖ = Real.sqrt (∫ η in Ioo (0 : ℝ) 1, h η ^ 2) := fun hh ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with η h1
    rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hf_lp := mkLp hf; have hg_lp := mkLp hg
  have hinner : ⟪hf_lp.toLp f, hg_lp.toLp g⟫_ℝ = ∫ η in Ioo (0 : ℝ) 1, f η * g η := by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp, hg_lp.coeFn_toLp] with η h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
  rw [← hinner, ← hnorm hf_lp, ← hnorm hg_lp]
  exact abs_real_inner_le_norm _ _

private lemma norm_sq_rdEmbedL2_eq_sum_integral {r : ℕ} (x : RDStateSpace r) :
    ‖rdEmbedL2 r x‖ ^ 2 =
      ∑ i : Fin r, ∫ η in Ioo (0 : ℝ) 1, (x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
    setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  have hcongr : (fun η : ℝ ↦ ⟪(rdEmbedL2 r x : ℝ → EuclideanSpace ℝ (Fin r)) η,
      (rdEmbedL2 r x : ℝ → EuclideanSpace ℝ (Fin r)) η⟫_ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun η ↦ ∑ i : Fin r, (x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq r x)] with η hη
    rw [hη, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hcongr, integral_finsetSum]
  exact fun i _ ↦ (((x.ofLp i).continuous.comp continuous_projIcc).pow 2).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

private lemma integrableOn_sub_rpow_neg_three_fourths {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(3 / 4 : ℝ))) (Ioo (0 : ℝ) t) volume := by
  have h3 : IntegrableOn (fun u : ℝ ↦ u ^ (-(3 / 4 : ℝ))) (Ioo (0 : ℝ) t) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).mono_set Ioo_subset_Ioc_self
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioo (0 : ℝ) t = Ioo (0 : ℝ) t := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;>
      linarith
  have hmp0 := (Measure.measurePreserving_sub_left volume t).restrict_preimage
    (s := Ioo (0 : ℝ) t) measurableSet_Ioo
  rw [hpre] at hmp0; exact hmp0.integrable_comp_of_integrable h3

private lemma dirichletHeatKernel_fubini_mode {t : ℝ} (ht_pos : 0 < t) (k₀ : ℕ)
    {W W_cl : ℝ → ℝ → ℝ}
    (hW_cl_meas : Measurable fun q : ℝ × ℝ ↦ W_cl q.1 q.2)
    (hW_eq : ∀ s ∈ Ioo (0 : ℝ) t, ∀ η : ℝ, W_cl s η = W s η)
    (hcont_W : ∀ s ∈ Ioo (0 : ℝ) t, Continuous (W s))
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioo (0 : ℝ) t) volume)
    (hW_sq : ∀ s ∈ Ioo (0 : ℝ) t, ∫ η in Ioo (0 : ℝ) 1, W s η ^ 2 ≤ g s)
    (hW_sup : ∀ s ∈ Ioo (0 : ℝ) t, ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ η : ℝ, |W s η| ≤ M_W) :
    (∫ ξ in Ioo (0 : ℝ) 1,
        (∫ s in Ioo (0 : ℝ) t,
          ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel (t - s) (projIcc (0 : ℝ) 1 zero_le_one ξ)
              (projIcc (0 : ℝ) 1 zero_le_one η) * W s η) *
        dirichletSineMode k₀ (projIcc (0 : ℝ) 1 zero_le_one ξ)) =
      ∫ s in Ioo (0 : ℝ) t,
        Real.exp (-dirichletEigenvalue k₀ * (t - s)) *
          ∫ η in Ioo (0 : ℝ) 1, W s η * dirichletSineMode k₀ (projIcc (0 : ℝ) 1 zero_le_one η) := by
  let p : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one
  have hp_cont : Continuous p := continuous_projIcc
  let H : ℝ → ℝ → ℝ := fun ξ s ↦
    ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - s) (p ξ) (p η) * W s η
  change (∫ ξ in Ioo (0 : ℝ) 1,
      (∫ s in Ioo (0 : ℝ) t, H ξ s) * dirichletSineMode k₀ (p ξ)) = _
  have hpush : (∫ ξ in Ioo (0 : ℝ) 1,
      (∫ s in Ioo (0 : ℝ) t, H ξ s) * dirichletSineMode k₀ (p ξ)) =
      ∫ ξ in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) t, H ξ s * dirichletSineMode k₀ (p ξ) :=
    integral_congr_ae (Eventually.of_forall fun ξ ↦ (integral_mul_const _ _).symm)
  rw [hpush]
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦ H q.1 q.2 * dirichletSineMode k₀ (p q.1))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) t))) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) := ⟨by simp⟩
    have hK_meas : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        if q.1.2 < t then dirichletHeatKernel (t - q.1.2) (p q.1.1) (p q.2) else 0 := by
      refine measurable_of_tendsto_metrizable (f := fun N (q : (ℝ × ℝ) × ℝ) ↦
          if q.1.2 < t then
            ∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * (t - q.1.2)) *
              dirichletSineMode k (p q.1.1) * dirichletSineMode k (p q.2)
          else 0)
        (fun N ↦ Measurable.ite
          (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_const)
          (Finset.measurable_sum _ fun k _ ↦ by
            have h1 : Continuous fun q : (ℝ × ℝ) × ℝ ↦
                Real.exp (-dirichletEigenvalue k * (t - q.1.2)) *
                  dirichletSineMode k (p q.1.1) * dirichletSineMode k (p q.2) :=
              ((Real.continuous_exp.comp (continuous_const.mul
                (continuous_const.sub (continuous_snd.comp continuous_fst)))).mul
                ((continuous_dirichletSineMode k).comp (hp_cont.comp
                  (continuous_fst.comp continuous_fst)))).mul
                ((continuous_dirichletSineMode k).comp (hp_cont.comp continuous_snd))
            exact h1.measurable)
          measurable_const)
        (tendsto_pi_nhds.mpr fun q ↦ ?_)
      by_cases hq : q.1.2 < t
      · simp only [hq, ↓reduceIte]
        exact (tendstoUniformly_dirichletHeatKernel_of_pos (sub_pos.mpr hq)).tendsto_at
          (p q.1.1, p q.2)
      · simp [hq]
    have hW_meas' : Measurable fun q : (ℝ × ℝ) × ℝ ↦ W_cl q.1.2 q.2 :=
      hW_cl_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hH_cl_meas : StronglyMeasurable fun q : ℝ × ℝ ↦
        ∫ η in Ioo (0 : ℝ) 1,
          (if q.2 < t then dirichletHeatKernel (t - q.2) (p q.1) (p η) else 0) * W_cl q.2 η :=
      (hK_meas.mul hW_meas').stronglyMeasurable.integral_prod_right'
    have hH_aem : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ H q.1 q.2 * dirichletSineMode k₀ (p q.1))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) t))) := by
      refine (hH_cl_meas.mul (((continuous_dirichletSineMode k₀).comp
        (hp_cont.comp continuous_fst)).stronglyMeasurable)).aestronglyMeasurable.congr ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
      dsimp only [H]
      have hs2 : q.2 < t := hq.2.2
      change (∫ η in Ioo (0 : ℝ) 1,
          (if q.2 < t then dirichletHeatKernel (t - q.2) (p q.1) (p η) else 0) * W_cl q.2 η) *
        dirichletSineMode k₀ (p q.1) = _
      simp only [hs2, ↓reduceIte]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only; rw [hW_eq q.2 hq.2 η]
    obtain ⟨C_K, hCK_pos, hCK⟩ := exists_dirichletHeatKernel_L2_bound
    have hH_bd : ∀ ξ : ℝ, ∀ s ∈ Ioo (0 : ℝ) t,
        |H ξ s * dirichletSineMode k₀ (p ξ)| ≤
          Real.sqrt 2 * Real.sqrt C_K * ((t - s) ^ (-(3 / 4 : ℝ)) + g s) := fun ξ s hs ↦ by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hcont_K : ContinuousOn
          (fun η : ℝ ↦ dirichletHeatKernel (t - s) (p ξ) (p η)) (Icc (0 : ℝ) 1) :=
        ((continuous_dirichletHeatKernel_of_pos hts).comp
          (continuous_const.prodMk hp_cont)).continuousOn
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt hcont_K (hcont_W s hs).continuousOn
      have hK_sq : Real.sqrt (∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (t - s) (p ξ) (p η) ^ 2) ≤
          Real.sqrt C_K * Real.sqrt ((t - s) ^ (-(3 / 4 : ℝ))) := by
        rw [← Real.sqrt_mul hCK_pos.le]
        exact Real.sqrt_le_sqrt (hCK hts (p ξ))
      have hab_le : Real.sqrt ((t - s) ^ (-(3 / 4 : ℝ))) *
          Real.sqrt (∫ η in Ioo (0 : ℝ) 1, W s η ^ 2) ≤ (t - s) ^ (-(3 / 4 : ℝ)) + g s := by
        have ha : Real.sqrt ((t - s) ^ (-(3 / 4 : ℝ))) ^ 2 = (t - s) ^ (-(3 / 4 : ℝ)) :=
          Real.sq_sqrt (Real.rpow_nonneg hts.le _)
        have hb : Real.sqrt (∫ η in Ioo (0 : ℝ) 1, W s η ^ 2) ^ 2 =
            ∫ η in Ioo (0 : ℝ) 1, W s η ^ 2 :=
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
        have hws := hW_sq s hs
        nlinarith [sq_nonneg (Real.sqrt ((t - s) ^ (-(3 / 4 : ℝ))) -
          Real.sqrt (∫ η in Ioo (0 : ℝ) 1, W s η ^ 2))]
      rw [abs_mul]
      calc |H ξ s| * |dirichletSineMode k₀ (p ξ)|
          ≤ (Real.sqrt C_K * Real.sqrt ((t - s) ^ (-(3 / 4 : ℝ))) *
              Real.sqrt (∫ η in Ioo (0 : ℝ) 1, W s η ^ 2)) * Real.sqrt 2 :=
            mul_le_mul (hcs.trans (mul_le_mul_of_nonneg_right hK_sq (Real.sqrt_nonneg _)))
              (abs_dirichletSineMode_le k₀ _) (abs_nonneg _) (by positivity)
        _ = Real.sqrt 2 * Real.sqrt C_K * (Real.sqrt ((t - s) ^ (-(3 / 4 : ℝ))) *
              Real.sqrt (∫ η in Ioo (0 : ℝ) 1, W s η ^ 2)) := by ring
        _ ≤ Real.sqrt 2 * Real.sqrt C_K * ((t - s) ^ (-(3 / 4 : ℝ)) + g s) :=
            mul_le_mul_of_nonneg_left hab_le (by positivity)
    let g_dom : ℝ → ℝ := fun s ↦ Real.sqrt 2 * Real.sqrt C_K * ((t - s) ^ (-(3 / 4 : ℝ)) + g s)
    have hg_dom_int : IntegrableOn g_dom (Ioo (0 : ℝ) t) volume :=
      ((integrableOn_sub_rpow_neg_three_fourths ht_pos).add hg_int).const_mul _
    have hprod_dom : Integrable (fun q : ℝ × ℝ ↦ g_dom q.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) t))) :=
      ((integrable_const (1 : ℝ)).mul_prod hg_dom_int).congr
        (Eventually.of_forall fun _ ↦ one_mul _)
    refine hprod_dom.mono' hH_aem ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    rw [Real.norm_eq_abs]; exact hH_bd q.1 q.2 hq.2
  rw [integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hpush2 : (∫ ξ in Ioo (0 : ℝ) 1, H ξ s * dirichletSineMode k₀ (p ξ)) =
      ∫ ξ in Ioo (0 : ℝ) 1, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - s) (p ξ) (p η) * W s η * dirichletSineMode k₀ (p ξ) :=
    integral_congr_ae (Eventually.of_forall fun ξ ↦ (integral_mul_const _ _).symm)
  rw [hpush2]
  have hint_ξη : Integrable (fun q : ℝ × ℝ ↦
      dirichletHeatKernel (t - s) (p q.1) (p q.2) * W s q.2 * dirichletSineMode k₀ (p q.1))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    obtain ⟨M, hM_nn, hM⟩ := dirichletHeatKernel_bound_const hts
    have hcont : Continuous fun q : ℝ × ℝ ↦
        dirichletHeatKernel (t - s) (p q.1) (p q.2) * W s q.2 * dirichletSineMode k₀ (p q.1) :=
      (((continuous_dirichletHeatKernel_of_pos hts).comp
        ((hp_cont.comp continuous_fst).prodMk (hp_cont.comp continuous_snd))).mul
        ((hcont_W s hs).comp continuous_snd)).mul
        (((continuous_dirichletSineMode k₀).comp hp_cont).comp continuous_fst)
    obtain ⟨M_W, hMW_nn, hMW⟩ := hW_sup s hs
    refine Integrable.of_bound hcont.aestronglyMeasurable (M * M_W * Real.sqrt 2)
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hM _ _) (hMW _) (abs_nonneg _) hM_nn)
      (abs_dirichletSineMode_le k₀ _) (abs_nonneg _) (mul_nonneg hM_nn hMW_nn)
  rw [integral_integral_swap hint_ξη]
  have hinner : ∀ η : ℝ, (∫ ξ in Ioo (0 : ℝ) 1,
      dirichletHeatKernel (t - s) (p ξ) (p η) * W s η * dirichletSineMode k₀ (p ξ)) =
      Real.exp (-dirichletEigenvalue k₀ * (t - s)) * (W s η * dirichletSineMode k₀ (p η)) :=
    fun η ↦ by
      have hrearr : (fun ξ : ℝ ↦
          dirichletHeatKernel (t - s) (p ξ) (p η) * W s η * dirichletSineMode k₀ (p ξ)) =
          fun ξ ↦ W s η *
            (dirichletHeatKernel (t - s) (p ξ) (p η) * dirichletSineMode k₀ (p ξ)) := by
        ext ξ; ring
      rw [hrearr, integral_const_mul, integral_dirichletHeatKernel_mul_sine hts k₀ (p η)]
      ring
  simp_rw [hinner, integral_const_mul]
  rfl

private lemma rdEmbedL2_feedback_mild_fubini_step {Ω : Type*} {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    {X fb : ℝ≥0 → Ω → RDStateSpace r} {t : ℝ≥0} {ω : Ω}
    (ht_pos : 0 < (t : ℝ)) (i₀ : Fin r) (k₀ : ℕ)
    (hX_cont_Ioi : ContinuousOn (fun s : ℝ≥0 ↦ X s ω) (Ioi 0))
    {B : ℝ} (hB : ∀ s ≤ t, ‖X s ω‖ ≤ B)
    {fb_cl : ℝ → RDStateSpace r} (hfb_cl_meas : Measurable fb_cl)
    (hfb_eq_Ioo : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), fb_cl s = fb s.toNNReal ω)
    (hfb_int : IntegrableOn (fun s : ℝ ↦ ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2)
      (Ioo (0 : ℝ) (t : ℝ)) volume) :
    (∫ ξ in Ioo (0 : ℝ) 1,
        (∫ s in Ioo (0 : ℝ) (t : ℝ),
          ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel ((t : ℝ) - s) (projIcc (0 : ℝ) 1 zero_le_one ξ)
              (projIcc (0 : ℝ) 1 zero_le_one η) *
              (rdNemytskiiEval f s (X s.toNNReal ω) i₀ (projIcc (0 : ℝ) 1 zero_le_one η) +
                (fb s.toNNReal ω).ofLp i₀ (projIcc (0 : ℝ) 1 zero_le_one η))) *
        dirichletSineMode k₀ (projIcc (0 : ℝ) 1 zero_le_one ξ)) =
      ∫ s in Ioo (0 : ℝ) (t : ℝ),
        Real.exp (-dirichletEigenvalue k₀ * ((t : ℝ) - s)) *
          ∫ η in Ioo (0 : ℝ) 1,
            (rdNemytskiiEval f s (X s.toNNReal ω) i₀ (projIcc (0 : ℝ) 1 zero_le_one η) +
              (fb s.toNNReal ω).ofLp i₀ (projIcc (0 : ℝ) 1 zero_le_one η)) *
              dirichletSineMode k₀ (projIcc (0 : ℝ) 1 zero_le_one η) := by
  have hdisp' := isDissipativePolyRDCoeffs_iff.mp hdisp
  have hB_nn : 0 ≤ B := (norm_nonneg (X 0 ω)).trans (hB 0 bot_le)
  let p : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one
  have hp_cont : Continuous p := continuous_projIcc
  let W : ℝ → ℝ → ℝ := fun s η ↦
    rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η) + (fb s.toNNReal ω).ofLp i₀ (p η)
  have hcont_W_all : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), Continuous fun η : ℝ ↦ W s η := fun s hs ↦ by
    have heq : (fun η : ℝ ↦ rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η)) =
        fun η ↦ h i₀ s (p η) (WithLp.toLp 2 fun j ↦ (X s.toNNReal ω).ofLp j (p η)) +
          k i₀ s (p η) ((X s.toNNReal ω).ofLp i₀ (p η)) := by
      ext η; rw [rdNemytskiiEval_apply]
      exact hdisp'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₀ s (p η) _
    have hvec : Continuous fun η : ℝ ↦
        (WithLp.toLp 2 fun j : Fin r ↦ (X s.toNNReal ω).ofLp j (p η) :
          EuclideanSpace ℝ (Fin r)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        ((X s.toNNReal ω).ofLp j).continuous.comp hp_cont)
    have hcf : Continuous fun η : ℝ ↦ rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η) := by
      rw [heq]
      exact ((hdisp'.2.2.2.2.2.2.2.2.2.1 i₀ s hs.1).comp (hp_cont.prodMk hvec)).add
        ((hdisp'.2.2.2.2.2.2.2.2.2.2.1 i₀ s hs.1).comp
          (hp_cont.prodMk (((X s.toNNReal ω).ofLp i₀).continuous.comp hp_cont)))
    exact hcf.add (((fb s.toNNReal ω).ofLp i₀).continuous.comp hp_cont)
  have hM_f : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), ∀ η : ℝ,
      |rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η)| ≤
        C₃ * (1 + B) + C₄ * (1 + B ^ m) := fun s hs η ↦ by
    have hnorm : ‖WithLp.toLp 2 fun j : Fin r ↦ (X s.toNNReal ω).ofLp j (p η)‖ ≤ B := by
      have h1 : ‖WithLp.toLp 2 fun j : Fin r ↦ (X s.toNNReal ω).ofLp j (p η)‖ ≤
          ‖X s.toNNReal ω‖ := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _)
          (ContinuousMap.norm_coe_le_norm ((X s.toNNReal ω).ofLp j) (p η)) 2
      exact h1.trans (hB _ (Real.toNNReal_le_iff_le_coe.mpr hs.2.le))
    rw [rdNemytskiiEval_apply, hdisp'.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    calc |h i₀ s (p η) _ + k i₀ s (p η) _|
        ≤ |h i₀ s (p η) _| + |k i₀ s (p η) _| := abs_add_le _ _
      _ ≤ C₃ * (1 + ‖WithLp.toLp 2 fun j : Fin r ↦ (X s.toNNReal ω).ofLp j (p η)‖) +
          C₄ * (1 + ‖WithLp.toLp 2 fun j : Fin r ↦ (X s.toNNReal ω).ofLp j (p η)‖ ^ m) :=
        add_le_add (hdisp'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₀ s (p η) _ hs.1)
          (hdisp'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₀ s (p η) _ hs.1)
      _ ≤ C₃ * (1 + B) + C₄ * (1 + B ^ m) := by
        have : 0 < C₃ := hdisp'.2.2.1; have : 0 < C₄ := hdisp'.2.2.2.1
        gcongr
  let B_f : ℝ := C₃ * (1 + B) + C₄ * (1 + B ^ m)
  have hBf_nn : 0 ≤ B_f := by
    have : 0 < C₃ := hdisp'.2.2.1; have : 0 < C₄ := hdisp'.2.2.2.1; positivity
  let W_cl : ℝ → ℝ → ℝ := fun s η ↦
    f i₀ s (p η) (WithLp.toLp 2 fun j : Fin r ↦
      (if 0 < s then X s.toNNReal ω else 0).ofLp j (p η)) + (fb_cl s).ofLp i₀ (p η)
  have hW_cl_meas : Measurable fun q : ℝ × ℝ ↦ W_cl q.1 q.2 := by
    have hX_meas_pos : Measurable fun s : ℝ ↦ if 0 < s then X s.toNNReal ω else 0 := by
      have hcont_on : ContinuousOn (fun s : ℝ ↦ X s.toNNReal ω) (Ioi (0 : ℝ)) :=
        hX_cont_Ioi.comp continuous_real_toNNReal.continuousOn fun s hs ↦ by
          simpa [mem_Ioi, Real.toNNReal_pos] using hs
      refine measurable_of_isOpen fun U hU ↦ ?_
      have hopen : IsOpen (Ioi (0 : ℝ) ∩ (fun s : ℝ ↦ X s.toNNReal ω) ⁻¹' U) :=
        hcont_on.isOpen_inter_preimage isOpen_Ioi hU
      by_cases h0 : (0 : RDStateSpace r) ∈ U
      · have hpre : (fun s : ℝ ↦ if 0 < s then X s.toNNReal ω else 0) ⁻¹' U =
            (Ioi (0 : ℝ) ∩ (fun s : ℝ ↦ X s.toNNReal ω) ⁻¹' U) ∪ Iic (0 : ℝ) := by
          ext s
          by_cases hs : 0 < s
          · simp [hs, not_le.mpr hs]
          · simp [hs, not_lt.mp hs, h0]
        rw [hpre]
        exact hopen.measurableSet.union measurableSet_Iic
      · have hpre : (fun s : ℝ ↦ if 0 < s then X s.toNNReal ω else 0) ⁻¹' U =
            Ioi (0 : ℝ) ∩ (fun s : ℝ ↦ X s.toNNReal ω) ⁻¹' U := by
          ext s
          by_cases hs : 0 < s
          · simp [hs]
          · simp [hs, h0]
        rw [hpre]
        exact hopen.measurableSet
    have heval_cont : Continuous fun q : RDStateSpace r × ℝ ↦
        WithLp.toLp 2 fun j : Fin r ↦ q.1.ofLp j (p q.2) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      have hproj : Continuous fun x : RDStateSpace r ↦ x.ofLp j :=
        (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
      exact continuous_eval.comp ((hproj.comp continuous_fst).prodMk
        (hp_cont.comp continuous_snd))
    have hf_meas : Measurable fun q : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦
        f i₀ q.1 q.2.1 q.2.2 := by
      have heq : (fun q : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i₀ q.1 q.2.1 q.2.2) =
          fun q ↦ h i₀ q.1 q.2.1 q.2.2 + k i₀ q.1 q.2.1 (q.2.2.ofLp i₀) := by
        ext q; exact hdisp'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₀ q.1 q.2.1 q.2.2
      rw [heq]
      have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i₀ :=
        (continuous_apply i₀).comp (PiLp.continuous_ofLp 2 (fun _ : Fin r ↦ ℝ))
      exact (hdisp'.2.2.2.2.2.2.1 i₀).add ((hdisp'.2.2.2.2.2.2.2.1 i₀).comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (hcoord.measurable.comp (measurable_snd.comp measurable_snd)))))
    have h1 : Measurable fun q : ℝ × ℝ ↦
        (q.1, p q.2, WithLp.toLp 2 fun j : Fin r ↦
          (if 0 < q.1 then X q.1.toNNReal ω else 0).ofLp j (p q.2)) :=
      measurable_fst.prodMk ((hp_cont.measurable.comp measurable_snd).prodMk
        (heval_cont.measurable.comp ((hX_meas_pos.comp measurable_fst).prodMk measurable_snd)))
    have h2 : Measurable fun q : ℝ × ℝ ↦ (fb_cl q.1).ofLp i₀ (p q.2) := by
      have hproj : Continuous fun x : RDStateSpace r ↦ x.ofLp i₀ :=
        (continuous_apply i₀).comp (PiLp.continuous_ofLp 2 _)
      exact continuous_eval.measurable.comp
        ((hproj.measurable.comp (hfb_cl_meas.comp measurable_fst)).prodMk
          (hp_cont.measurable.comp measurable_snd))
    exact (hf_meas.comp h1).add h2
  have hW_eq : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), ∀ η : ℝ, W_cl s η = W s η := fun s hs η ↦ by
    dsimp only [W_cl, W]
    simp only [hs.1, ↓reduceIte, hfb_eq_Ioo s hs, rdNemytskiiEval_apply]
  have hg_int : IntegrableOn
      (fun s : ℝ ↦ 2 * B_f ^ 2 + 2 * ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2)
      (Ioo (0 : ℝ) (t : ℝ)) volume :=
    (integrableOn_const (by simp)).add (hfb_int.const_mul 2)
  have hW_sq : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1, W s η ^ 2 ≤
      2 * B_f ^ 2 + 2 * ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2 := fun s hs ↦ by
    have hpt : ∀ η : ℝ, W s η ^ 2 ≤
        2 * B_f ^ 2 + 2 * ((fb s.toNNReal ω).ofLp i₀ (p η)) ^ 2 := fun η ↦ by
      have hf1 := hM_f s hs η
      have hsq1 : (rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η)) ^ 2 ≤ B_f ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf1 2
      have h2ab : (rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η) +
          (fb s.toNNReal ω).ofLp i₀ (p η)) ^ 2 ≤
          2 * (rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η)) ^ 2 +
            2 * ((fb s.toNNReal ω).ofLp i₀ (p η)) ^ 2 := by
        nlinarith [sq_nonneg (rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η) -
          (fb s.toNNReal ω).ofLp i₀ (p η))]
      dsimp only [W]
      linarith
    have hint1 : IntegrableOn (fun η ↦ W s η ^ 2) (Ioo (0 : ℝ) 1) volume :=
      ((hcont_W_all s hs).continuousOn.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_fb2 : IntegrableOn (fun η ↦ 2 * ((fb s.toNNReal ω).ofLp i₀ (p η)) ^ 2)
        (Ioo (0 : ℝ) 1) volume :=
      (((((fb s.toNNReal ω).ofLp i₀).continuous.comp hp_cont).pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).const_mul 2
    have hint2 : IntegrableOn (fun η ↦ 2 * B_f ^ 2 +
        2 * ((fb s.toNNReal ω).ofLp i₀ (p η)) ^ 2) (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_const (by simp)).add hint_fb2
    calc ∫ η in Ioo (0 : ℝ) 1, W s η ^ 2
        ≤ ∫ η in Ioo (0 : ℝ) 1, (2 * B_f ^ 2 + 2 * ((fb s.toNNReal ω).ofLp i₀ (p η)) ^ 2) :=
          integral_mono hint1 hint2 hpt
      _ = 2 * B_f ^ 2 + 2 * ∫ η in Ioo (0 : ℝ) 1, ((fb s.toNNReal ω).ofLp i₀ (p η)) ^ 2 := by
          rw [integral_add (integrableOn_const (by simp)) hint_fb2,
            setIntegral_const, integral_const_mul, Measure.real_def, Real.volume_Ioo]
          simp
      _ ≤ 2 * B_f ^ 2 + 2 * ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2 := by
          gcongr
          rw [norm_sq_rdEmbedL2_eq_sum_integral]
          exact Finset.single_le_sum
            (f := fun j : Fin r ↦ ∫ η in Ioo (0 : ℝ) 1, ((fb s.toNNReal ω).ofLp j (p η)) ^ 2)
            (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have hW_sup : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ η : ℝ, |W s η| ≤ M_W :=
    fun s hs ↦ ⟨B_f + ‖(fb s.toNNReal ω).ofLp i₀‖, by positivity, fun η ↦ by
      calc |W s η|
          ≤ |rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η)| + |(fb s.toNNReal ω).ofLp i₀ (p η)| :=
            abs_add_le _ _
        _ ≤ B_f + ‖(fb s.toNNReal ω).ofLp i₀‖ :=
            add_le_add (hM_f s hs η)
              (ContinuousMap.norm_coe_le_norm ((fb s.toNNReal ω).ofLp i₀) (p η))⟩
  exact dirichletHeatKernel_fubini_mode ht_pos k₀ hW_cl_meas hW_eq hcont_W_all hg_int hW_sq hW_sup

/-- **Pointwise mild equation transport to `RDL2Space r`**: at any `(t, ω)` where the
reaction–diffusion feedback mild equation holds in `RDStateSpace r`, the sample trajectory is
locally bounded and continuous on `(0, ∞)` (and in `L^2` on `[0, ∞)`), and the feedback `fb` is
measurable and `L^2(Ioo 0 t)`-integrable in `RDL2Space r`, the embedded process `rdEmbedL2 r ∘ X`
satisfies the spectral mild equation in `RDL2Space r`. -/
theorem rdEmbedL2_feedback_mild_at {Ω : Type*} {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L)
    {x₀ : RDStateSpace r} {X fb Γ : ℝ≥0 → Ω → RDStateSpace r} {t : ℝ≥0} {ω : Ω}
    (hX_cont_L2 : Continuous fun s : ℝ≥0 ↦ rdEmbedL2 r (X s ω))
    (hX_cont_Ioi : ContinuousOn (fun s : ℝ≥0 ↦ X s ω) (Ioi 0))
    (hX_bd : ∃ B : ℝ, ∀ s ≤ t, ‖X s ω‖ ≤ B)
    (hfb_meas : Measurable fun s : Iic t ↦ fb s.1 ω)
    (hfb_int : IntegrableOn (fun s : ℝ ↦ ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2)
      (Ioo (0 : ℝ) (t : ℝ)) volume)
    (hmild : ∀ (i : Fin r) (ξ : unitInterval),
      (X t ω).ofLp i ξ = rdHeatSemigroup r (t : ℝ) x₀ i ξ +
        (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            (rdNemytskiiEval f s (X s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
              (fb s.toNNReal ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η))) +
        (Γ t ω).ofLp i ξ) :
    rdEmbedL2 r (X t ω) =
      (rdDirichletBasis (isDissipativePolyRDCoeffs_iff.mp hdisp).1).spectralSemigroupOp
        (rdDirichletEigenvalue (isDissipativePolyRDCoeffs_iff.mp hdisp).1)
        (rdDirichletEigenvalue_nonneg (isDissipativePolyRDCoeffs_iff.mp hdisp).1)
        (t : ℝ) (rdEmbedL2 r x₀) +
      (∫ s in Ioo (0 : ℝ) (t : ℝ),
        (rdDirichletBasis (isDissipativePolyRDCoeffs_iff.mp hdisp).1).spectralSemigroupOp
          (rdDirichletEigenvalue (isDissipativePolyRDCoeffs_iff.mp hdisp).1)
          (rdDirichletEigenvalue_nonneg (isDissipativePolyRDCoeffs_iff.mp hdisp).1) ((t : ℝ) - s)
          (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω))) +
      rdEmbedL2 r (Γ t ω) := by
  have hdisp' := isDissipativePolyRDCoeffs_iff.mp hdisp
  have hlip' := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hr : 0 < r := hdisp'.1
  let b := rdDirichletBasis hr
  let ev := rdDirichletEigenvalue hr
  let hev := rdDirichletEigenvalue_nonneg hr
  let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hp_cont : Continuous p := continuous_projIcc
  let mH : MeasurableSpace (RDL2Space r) := borel (RDL2Space r)
  have : BorelSpace (RDL2Space r) := ⟨rfl⟩
  have : SecondCountableTopology (RDL2Space r) := secondCountableTopology_of_hilbertBasis b
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | ht_pos
  · have ht_eq : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    subst ht_eq
    simp only [NNReal.coe_zero, Ioo_self, Measure.restrict_empty, integral_zero_measure, add_zero]
    rw [← rdEmbedL2_rdHeatSemigroupMap hr 0 x₀, ← map_add]
    congr 1; ext i ξ
    have h0 := hmild i ξ
    simp only [NNReal.coe_zero, Ioo_self, Measure.restrict_empty, integral_zero_measure,
      add_zero] at h0
    simpa [rdHeatSemigroupMap_apply, rdHeatSemigroup_def] using h0
  obtain ⟨B, hB⟩ := hX_bd
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hB 0 zero_le)
  -- Measurable clamped feedback `fb_cl` agreeing with `fb s.toNNReal ω` on `Ioo 0 t`
  let idx_cl : ℝ → Iic t := fun s ↦ ⟨min s.toNNReal t, min_le_right _ _⟩
  have hidx_meas : Measurable idx_cl :=
    (continuous_real_toNNReal.min continuous_const).measurable.subtype_mk
  let fb_cl : ℝ → RDStateSpace r := fun s ↦ fb (idx_cl s).1 ω
  have hfb_cl_meas : Measurable fb_cl := hfb_meas.comp hidx_meas
  have hfb_eq_Ioo : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), fb_cl s = fb s.toNNReal ω := fun s hs ↦ by
    have hle : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
    simp [fb_cl, idx_cl, min_eq_left hle]
  -- Bochner integrability of the Hilbert-space integrand on `Ioo 0 t`
  have hdrift_meas : Measurable fun s : ℝ ↦ rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) :=
    (measurable_rdL2Drift hdisp hlip).comp
      (measurable_id.prodMk (hX_cont_L2.comp continuous_real_toNNReal).measurable)
  have hfb_L2_meas : Measurable fun s : ℝ ↦ rdEmbedL2 r (fb_cl s) :=
    (rdEmbedL2 r).continuous.measurable.comp hfb_cl_meas
  have hsum_L2_aem : AEStronglyMeasurable
      (fun s : ℝ ↦ b.spectralSemigroupOp ev hev ((t : ℝ) - s)
        (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)))
      (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := by
    have hsum_cl : Measurable fun s : ℝ ↦
        rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb_cl s) :=
      hdrift_meas.add hfb_L2_meas
    have hsg_meas : Measurable fun s : ℝ ↦
        b.spectralSemigroupOp ev hev ((t : ℝ) - s)
          (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb_cl s)) := by
      have hcoord : ∀ n : ℕ, Measurable fun s : ℝ ↦
          ⟪b.spectralSemigroupOp ev hev ((t : ℝ) - s)
            (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) +
              rdEmbedL2 r (fb_cl s)), b n⟫_ℝ := by
        intro n
        have heq : (fun s : ℝ ↦ ⟪b.spectralSemigroupOp ev hev ((t : ℝ) - s)
            (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb_cl s)), b n⟫_ℝ) =
            fun s ↦ (if 0 < (t : ℝ) - s then Real.exp (-ev n * ((t : ℝ) - s)) else 1) *
              ⟪rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) +
                rdEmbedL2 r (fb_cl s), b n⟫_ℝ := by
          ext s
          by_cases hts : 0 < (t : ℝ) - s
          · simp only [hts, ↓reduceIte]
            rw [real_inner_comm, ← b.repr_apply_apply, b.repr_spectralSemigroupOp ev hev,
              b.repr_apply_apply, real_inner_comm, max_eq_left hts.le]
          · simp only [hts, ↓reduceIte, one_mul,
              b.spectralSemigroupOp_of_nonpos ev hev (not_lt.mp hts),
              ContinuousLinearMap.id_apply]
        rw [heq]
        have h1 : Measurable fun s : ℝ ↦
            if 0 < (t : ℝ) - s then Real.exp (-ev n * ((t : ℝ) - s)) else 1 :=
          Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
            (Real.continuous_exp.comp (continuous_const.mul
              (continuous_const.sub continuous_id))).measurable measurable_const
        have h2 : Measurable fun s : ℝ ↦
            ⟪rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) +
              rdEmbedL2 r (fb_cl s), b n⟫_ℝ := by
          have : (fun s : ℝ ↦
              ⟪rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb_cl s), b n⟫_ℝ) =
              fun s ↦ innerSL ℝ (b n)
                (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb_cl s)) := by
            ext s; simp only [innerSL_apply_apply, real_inner_comm]
          rw [this]
          exact (innerSL ℝ (b n)).continuous.measurable.comp hsum_cl
        exact h1.mul h2
      refine measurable_of_tendsto_metrizable (f := fun N s ↦
          ∑ k ∈ Finset.range N,
            ⟪b.spectralSemigroupOp ev hev ((t : ℝ) - s)
              (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb_cl s)), b k⟫_ℝ •
              b k)
        (fun N ↦ Finset.measurable_sum _ fun k _ ↦ (hcoord k).smul_const _)
        (tendsto_pi_nhds.mpr fun s ↦ by
          have hs := b.hasSum_repr (b.spectralSemigroupOp ev hev ((t : ℝ) - s)
            (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb_cl s)))
          simpa only [b.repr_apply_apply, real_inner_comm] using hs.tendsto_sum_nat)
    refine hsg_meas.stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [hfb_eq_Ioo s hs]
  have hsum_L2_int : IntegrableOn
      (fun s : ℝ ↦ b.spectralSemigroupOp ev hev ((t : ℝ) - s)
        (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)))
      (Ioo (0 : ℝ) (t : ℝ)) volume := by
    have hM := (hasLinearGrowth_iff.mp (hasLinearGrowth_rdBridgeL2Drift hdisp hlip)).2
    let M_d : ℝ := Real.sqrt r * (C₃ + C₄ + L) + 1
    have hMd_pos : 0 < M_d := by
      have : 0 < C₃ := hdisp'.2.2.1; have : 0 < C₄ := hdisp'.2.2.2.1; have : 0 ≤ L := hlip'.1
      positivity
    have hbd_int : IntegrableOn (fun s : ℝ ↦
        M_d * (1 + B) + (1 + ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2)) (Ioo (0 : ℝ) (t : ℝ)) volume :=
      (integrableOn_const (by simp)).add ((integrableOn_const (by simp)).add hfb_int)
    refine hbd_int.mono' hsum_L2_aem ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
    calc ‖b.spectralSemigroupOp ev hev ((t : ℝ) - s)
            (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω))‖
        ≤ 1 * ‖rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) +
            rdEmbedL2 r (fb s.toNNReal ω)‖ :=
          (b.spectralSemigroupOp ev hev ((t : ℝ) - s)).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (b.norm_spectralSemigroupOp_le_one ev hev _)
              (norm_nonneg _))
      _ ≤ ‖rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω))‖ +
            ‖rdEmbedL2 r (fb s.toNNReal ω)‖ := by rw [one_mul]; exact norm_add_le _ _
      _ ≤ M_d * (1 + ‖rdEmbedL2 r (X s.toNNReal ω)‖) +
            (1 + ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2) := by
          gcongr
          · exact hM s hs.1 _
          · nlinarith [sq_nonneg (‖rdEmbedL2 r (fb s.toNNReal ω)‖ - 1)]
      _ ≤ M_d * (1 + B) + (1 + ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2) := by
          gcongr; exact (norm_rdEmbedL2_apply_le _).trans (hB _ hs_le)
  -- Verify equality in RDL2Space r by testing inner product against every basis vector `b n`
  refine b.repr.injective ?_
  ext n; rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm]
  conv_rhs => rw [real_inner_comm]
  let i₀ : Fin r := (rdIdxEquiv hr n).1; let k₀ : ℕ := (rdIdxEquiv hr n).2
  rw [inner_add_left, inner_add_left, ← rdEmbedL2_rdHeatSemigroupMap hr (t : ℝ) x₀]
  have hinner_bochner : ⟪∫ s in Ioo (0 : ℝ) (t : ℝ),
        b.spectralSemigroupOp ev hev ((t : ℝ) - s)
          (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)),
        b n⟫_ℝ =
      ∫ s in Ioo (0 : ℝ) (t : ℝ),
        Real.exp (-dirichletEigenvalue k₀ * ((t : ℝ) - s)) *
          ∫ η in Ioo (0 : ℝ) 1,
            (rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η) + (fb s.toNNReal ω).ofLp i₀ (p η)) *
              dirichletSineMode k₀ (p η) := by
    rw [real_inner_comm]
    change innerSL ℝ (b n) (∫ s in Ioo (0 : ℝ) (t : ℝ), _) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hsum_L2_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
    rw [innerSL_apply_apply, ← b.repr_apply_apply, b.repr_spectralSemigroupOp ev hev,
      b.repr_apply_apply, real_inner_comm, max_eq_left hts.le,
      show ev n = dirichletEigenvalue k₀ from rdDirichletEigenvalue_apply hr n]
    congr 1
    rw [show b n = rdEmbedL2 r (rdDirichletMode hr n) from rdDirichletBasis_apply hr n,
      inner_rdEmbedL2_rdDirichletMode]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (Lp.coeFn_add (rdBridgeL2Drift f s (rdEmbedL2 r (X s.toNNReal ω)))
          (rdEmbedL2 r (fb s.toNNReal ω))),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (rdBridgeL2Drift_ae_eq hdisp hlip hs.1 (rdEmbedL2 r (X s.toNNReal ω))),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (rdEmbedL2_ae_eq r (X s.toNNReal ω)),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (rdEmbedL2_ae_eq r (fb s.toNNReal ω))] with η hadd hdrift hX_ae hfb_ae
    rw [hadd, Pi.add_apply, hdrift, PiLp.add_apply, rdL2DriftFun_apply, hX_ae, hfb_ae]
    simp [rdNemytskiiEval_apply, p, i₀, k₀]
  rw [hinner_bochner]
  -- Expand LHS and RHS inner products via `inner_rdEmbedL2_rdDirichletMode`
  rw [show b n = rdEmbedL2 r (rdDirichletMode hr n) from rdDirichletBasis_apply hr n,
    inner_rdEmbedL2_rdDirichletMode, inner_rdEmbedL2_rdDirichletMode,
    inner_rdEmbedL2_rdDirichletMode]
  -- Define the double-integral term H(ξ, s)
  let W : ℝ → ℝ → ℝ := fun s η ↦
    rdNemytskiiEval f s (X s.toNNReal ω) i₀ (p η) + (fb s.toNNReal ω).ofLp i₀ (p η)
  let H : ℝ → ℝ → ℝ := fun ξ s ↦
    ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel ((t : ℝ) - s) (p ξ) (p η) * W s η
  -- Rewrite LHS using `hmild`
  have hL_eq : (∫ ξ in Ioo (0 : ℝ) 1,
      ((rdEmbedL2 r (X t ω) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i₀ *
        dirichletSineMode k₀ (p ξ)) =
      (∫ ξ in Ioo (0 : ℝ) 1,
        ((rdEmbedL2 r (rdHeatSemigroupMap r (t : ℝ) x₀) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i₀ *
          dirichletSineMode k₀ (p ξ)) +
      (∫ ξ in Ioo (0 : ℝ) 1, (∫ s in Ioo (0 : ℝ) (t : ℝ), H ξ s) * dirichletSineMode k₀ (p ξ)) +
      (∫ ξ in Ioo (0 : ℝ) 1,
        ((rdEmbedL2 r (Γ t ω) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i₀ *
          dirichletSineMode k₀ (p ξ)) := by
    have h1 : IntegrableOn (fun ξ : ℝ ↦
        rdHeatSemigroup r (t : ℝ) x₀ i₀ (p ξ) * dirichletSineMode k₀ (p ξ))
        (Ioo (0 : ℝ) 1) volume :=
      (((continuous_rdHeatSemigroup r (t : ℝ) x₀ i₀).comp hp_cont).mul
        ((continuous_dirichletSineMode k₀).comp hp_cont)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have h3 : IntegrableOn (fun ξ : ℝ ↦
        (Γ t ω).ofLp i₀ (p ξ) * dirichletSineMode k₀ (p ξ)) (Ioo (0 : ℝ) 1) volume :=
      ((((Γ t ω).ofLp i₀).continuous.comp hp_cont).mul
        ((continuous_dirichletSineMode k₀).comp hp_cont)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hX_int : IntegrableOn (fun ξ : ℝ ↦
        (X t ω).ofLp i₀ (p ξ) * dirichletSineMode k₀ (p ξ)) (Ioo (0 : ℝ) 1) volume :=
      ((((X t ω).ofLp i₀).continuous.comp hp_cont).mul
        ((continuous_dirichletSineMode k₀).comp hp_cont)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have h2_eq : (fun ξ : ℝ ↦ (∫ s in Ioo (0 : ℝ) (t : ℝ), H ξ s) * dirichletSineMode k₀ (p ξ)) =
        fun ξ ↦ (X t ω).ofLp i₀ (p ξ) * dirichletSineMode k₀ (p ξ) -
          rdHeatSemigroup r (t : ℝ) x₀ i₀ (p ξ) * dirichletSineMode k₀ (p ξ) -
          (Γ t ω).ofLp i₀ (p ξ) * dirichletSineMode k₀ (p ξ) := by
      ext ξ; have := hmild i₀ (p ξ); dsimp only [H, W, p] at this ⊢; rw [this]; ring
    have h2 : IntegrableOn (fun ξ : ℝ ↦
        (∫ s in Ioo (0 : ℝ) (t : ℝ), H ξ s) * dirichletSineMode k₀ (p ξ))
        (Ioo (0 : ℝ) 1) volume := by
      rw [h2_eq]; exact (hX_int.sub h1).sub h3
    have hae_X := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq r (X t ω))
    have hae_S := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq r (rdHeatSemigroupMap r (t : ℝ) x₀))
    have hae_G := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq r (Γ t ω))
    have h_l : (∫ ξ in Ioo (0 : ℝ) 1,
        ((rdEmbedL2 r (X t ω) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i₀ *
          dirichletSineMode k₀ (p ξ)) =
        ∫ ξ in Ioo (0 : ℝ) 1, (X t ω).ofLp i₀ (p ξ) * dirichletSineMode k₀ (p ξ) :=
      integral_congr_ae (by filter_upwards [hae_X] with ξ hξ; rw [hξ])
    have h_s : (∫ ξ in Ioo (0 : ℝ) 1,
        ((rdEmbedL2 r (rdHeatSemigroupMap r (t : ℝ) x₀) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i₀ *
          dirichletSineMode k₀ (p ξ)) =
        ∫ ξ in Ioo (0 : ℝ) 1,
          rdHeatSemigroup r (t : ℝ) x₀ i₀ (p ξ) * dirichletSineMode k₀ (p ξ) :=
      integral_congr_ae (by
        filter_upwards [hae_S] with ξ hξ; rw [hξ]; simp [rdHeatSemigroupMap_apply, p])
    have h_g : (∫ ξ in Ioo (0 : ℝ) 1,
        ((rdEmbedL2 r (Γ t ω) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i₀ *
          dirichletSineMode k₀ (p ξ)) =
        ∫ ξ in Ioo (0 : ℝ) 1, (Γ t ω).ofLp i₀ (p ξ) * dirichletSineMode k₀ (p ξ) :=
      integral_congr_ae (by filter_upwards [hae_G] with ξ hξ; rw [hξ])
    have h12 : IntegrableOn (fun ξ : ℝ ↦
        rdHeatSemigroup r (t : ℝ) x₀ i₀ (p ξ) * dirichletSineMode k₀ (p ξ) +
          (∫ s in Ioo (0 : ℝ) (t : ℝ), H ξ s) * dirichletSineMode k₀ (p ξ))
        (Ioo (0 : ℝ) 1) volume := h1.add h2
    rw [h_l, h_s, h_g, ← integral_add h1 h2, ← integral_add h12 h3]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have := hmild i₀ (p ξ); dsimp only [H, W, p] at this ⊢; rw [this]; ring
  change (∫ ξ in Ioo (0 : ℝ) 1,
      ((rdEmbedL2 r (X t ω) : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i₀ *
        dirichletSineMode k₀ (p ξ)) = _
  rw [hL_eq]
  congr 1; congr 1
  exact rdEmbedL2_feedback_mild_fubini_step hdisp ht_pos i₀ k₀ hX_cont_Ioi hB
    hfb_cl_meas hfb_eq_Ioo hfb_int

/-- **Full unperturbed mild solution transport to `RDL2Space r`**: any reaction–diffusion mild
solution `X` in `RDStateSpace r` embeds under `rdEmbedL2 r` as an `IsWeakMildSolution` in
`RDL2Space r`. -/
theorem isWeakMildSolution_rdEmbedL2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdisp : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L)
    {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (hX : IsReactionDiffusionMildSolution ℱ P W f g x₀ X) :
    IsWeakMildSolution ℱ P (rdFlatBrownian (isDissipativePolyRDCoeffs_iff.mp hdisp).1 W)
      (rdDirichletBasis (isDissipativePolyRDCoeffs_iff.mp hdisp).1)
      (rdDirichletEigenvalue (isDissipativePolyRDCoeffs_iff.mp hdisp).1)
      (rdDirichletEigenvalue_nonneg (isDissipativePolyRDCoeffs_iff.mp hdisp).1)
      (rdDirichletMode (isDissipativePolyRDCoeffs_iff.mp hdisp).1)
      (rdBridgeL2Drift f) (rdL2Diff g)
      (rdEmbedL2 r x₀) (fun t ω ↦ rdEmbedL2 r (X t ω)) := by
  have hr : 0 < r := (isDissipativePolyRDCoeffs_iff.mp hdisp).1
  rcases (isReactionDiffusionFeedbackSolution_iff.mp (isReactionDiffusionMildSolution_iff.mp hX))
    with ⟨hW, hX_ad, hX_cont_L2, hX_cont_Ioi, _, hX_bd, G_proc, Γ, hG_eq, hΓ, hmild⟩
  rw [isWeakMildSolution_iff]
  refine ⟨isNormalCylindricalBrownian_rdFlatBrownian hr hW,
    fun t ↦ (rdEmbedL2 r).continuous.comp_stronglyMeasurable (hX_ad t),
    hX_cont_L2, fun t ω ↦ rdEmbedL2 r (Γ t ω),
    isMildStochasticConv_rdEmbedL2 hdisp hlip hW hX_ad hX_cont_L2 hG_eq hΓ, fun t ↦ ?_⟩
  filter_upwards [hmild t] with ω hω
  have hfb0_int : IntegrableOn (fun _ : ℝ ↦ ‖rdEmbedL2 r (0 : RDStateSpace r)‖ ^ 2)
      (Ioo (0 : ℝ) (t : ℝ)) volume := by
    simp
  have hmild_L2 := rdEmbedL2_feedback_mild_at (fb := 0) hdisp hlip (hX_cont_L2 ω) (hX_cont_Ioi ω)
    (hX_bd ω t) measurable_const hfb0_int hω
  simpa only [Pi.zero_apply, map_zero, add_zero] using hmild_L2

end MildEquationTransport

/-! ### 2. Shifted Embedding Invariance and Lipschitz Path-Law Uniqueness Reduction -/

section PathLawAndKLInvariance

private def rdShiftEmbed {r : ℕ} (hr : 0 < r) (T : ℝ) (x₀ : RDStateSpace r) :
    C(Icc (0 : ℝ) T, RDStateSpace r) → C(Icc (0 : ℝ) T, RDL2Space r) :=
  fun γ ↦
    ⟨fun s ↦ rdEmbedL2 r (γ s) +
        (rdDirichletBasis hr).spectralSemigroupOp (rdDirichletEigenvalue hr)
          (rdDirichletEigenvalue_nonneg hr) (s : ℝ) (rdEmbedL2 r x₀),
      ((rdEmbedL2 r).continuous.comp γ.continuous).add
        (((rdDirichletBasis hr).continuous_spectralSemigroupOp_real_apply
          (rdDirichletEigenvalue hr) (rdDirichletEigenvalue_nonneg hr) (rdEmbedL2 r x₀)).comp
          continuous_subtype_val)⟩

private lemma continuous_rdShiftEmbed {r : ℕ} (hr : 0 < r) (T : ℝ) (x₀ : RDStateSpace r) :
    Continuous (rdShiftEmbed hr T x₀) := by
  let embC : C(RDStateSpace r, RDL2Space r) := ⟨rdEmbedL2 r, (rdEmbedL2 r).continuous⟩
  let shift : C(Icc (0 : ℝ) T, RDL2Space r) :=
    ⟨fun s ↦ (rdDirichletBasis hr).spectralSemigroupOp (rdDirichletEigenvalue hr)
        (rdDirichletEigenvalue_nonneg hr) (s : ℝ) (rdEmbedL2 r x₀),
      ((rdDirichletBasis hr).continuous_spectralSemigroupOp_real_apply
        (rdDirichletEigenvalue hr) (rdDirichletEigenvalue_nonneg hr) (rdEmbedL2 r x₀)).comp
        continuous_subtype_val⟩
  have heq : rdShiftEmbed hr T x₀ = fun γ ↦ embC.comp γ + shift := by
    ext γ s; rfl
  rw [heq]
  exact (ContinuousMap.continuous_postcomp embC).add continuous_const

private lemma injective_rdShiftEmbed {r : ℕ} (hr : 0 < r) (T : ℝ) (x₀ : RDStateSpace r) :
    Function.Injective (rdShiftEmbed hr T x₀) := by
  intro γ₁ γ₂ h
  refine ContinuousMap.ext fun s ↦ ?_
  have hs := congrArg (fun f : C(Icc (0 : ℝ) T, RDL2Space r) ↦ f s) h
  dsimp only [rdShiftEmbed, ContinuousMap.coe_mk] at hs
  exact injective_rdEmbedL2 (add_right_cancel hs)

private lemma polishSpace_continuousMap_rdStateSpace (r : ℕ) (T : ℝ) :
    PolishSpace C(Icc (0 : ℝ) T, RDStateSpace r) := by
  have : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  have : CompleteSpace (RDStateSpace r) := completeSpace_rdStateSpace r
  infer_instance

private lemma measurableEmbedding_rdShiftEmbed {r : ℕ} (hr : 0 < r) (T : ℝ)
    (x₀ : RDStateSpace r) :
    MeasurableEmbedding (rdShiftEmbed hr T x₀) := by
  have : PolishSpace C(Icc (0 : ℝ) T, RDStateSpace r) :=
    polishSpace_continuousMap_rdStateSpace r T
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdDirichletBasis hr)
  exact (continuous_rdShiftEmbed hr T x₀).measurableEmbedding (injective_rdShiftEmbed hr T x₀)

private lemma exists_measurable_leftInverse_rdShiftEmbed {r : ℕ} (hr : 0 < r) (T : ℝ)
    (x₀ : RDStateSpace r) :
    ∃ g : C(Icc (0 : ℝ) T, RDL2Space r) → C(Icc (0 : ℝ) T, RDStateSpace r),
      Measurable g ∧ Function.LeftInverse g (rdShiftEmbed hr T x₀) := by
  classical
  have he : MeasurableEmbedding (rdShiftEmbed hr T x₀) :=
    measurableEmbedding_rdShiftEmbed hr T x₀
  let g : C(Icc (0 : ℝ) T, RDL2Space r) → C(Icc (0 : ℝ) T, RDStateSpace r) := fun y ↦
    if h : ∃ x, rdShiftEmbed hr T x₀ x = y then Classical.choose h else 0
  have hinv : Function.LeftInverse g (rdShiftEmbed hr T x₀) := fun x ↦ by
    have hex : ∃ x', rdShiftEmbed hr T x₀ x' = rdShiftEmbed hr T x₀ x := ⟨x, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact he.injective (Classical.choose_spec hex)
  refine ⟨g, fun s hs ↦ ?_, hinv⟩
  by_cases h0 : (0 : C(Icc (0 : ℝ) T, RDStateSpace r)) ∈ s
  · have hpre : g ⁻¹' s = rdShiftEmbed hr T x₀ '' s ∪ (Set.range (rdShiftEmbed hr T x₀))ᶜ := by
      ext y
      simp only [mem_preimage, mem_union, mem_image, mem_compl_iff, mem_range]
      constructor
      · intro hy
        by_cases hex : ∃ x, rdShiftEmbed hr T x₀ x = y
        · obtain ⟨x, rfl⟩ := hex
          exact Or.inl ⟨x, by rwa [hinv x] at hy, rfl⟩
        · exact Or.inr hex
      · rintro (⟨x, hx, rfl⟩ | hnot)
        · rwa [hinv x]
        · simpa only [g, hnot, ↓reduceDIte] using h0
    rw [hpre]
    exact (he.measurableSet_image.mpr hs).union he.measurableSet_range.compl
  · have hpre : g ⁻¹' s = rdShiftEmbed hr T x₀ '' s := by
      ext y
      simp only [mem_preimage, mem_image]
      constructor
      · intro hy
        by_cases hex : ∃ x, rdShiftEmbed hr T x₀ x = y
        · obtain ⟨x, rfl⟩ := hex
          exact ⟨x, by rwa [hinv x] at hy, rfl⟩
        · simp only [g, hex, ↓reduceDIte] at hy
          exact absurd hy h0
      · rintro ⟨x, hx, rfl⟩
        rwa [hinv x]
    rw [hpre]
    exact he.measurableSet_image.mpr hs

private lemma pathLawOn_rdEmbedL2_eq_map_rdShiftEmbed {Ω : Type*} [MeasurableSpace Ω]
    {r : ℕ} (hr : 0 < r) (T : ℝ) (P : Measure Ω) (x₀ : RDStateSpace r)
    (X : ℝ≥0 → Ω → RDStateSpace r)
    (hX_ad : ∀ t : ℝ≥0, StronglyMeasurable (X t))
    (hcont_duhamel : ∀ ω, Continuous fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀)
    (hcont_L2 : ∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω)) :
    pathLawOn T P (fun t ω ↦ rdEmbedL2 r (X t ω)) hcont_L2 =
      (pathLawOn T P (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcont_duhamel).map
        (rdShiftEmbed hr T x₀) := by
  have : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdDirichletBasis hr)
  let mH : MeasurableSpace (RDL2Space r) := borel (RDL2Space r)
  have : BorelSpace (RDL2Space r) := ⟨rfl⟩
  have hmeas_duhamel : Measurable (fun ω ↦
      (⟨fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀, hcont_duhamel ω⟩ :
        C(ℝ≥0, RDStateSpace r))) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (hX_ad t).measurable.sub measurable_const
  have hmeas_L2 : Measurable (fun ω ↦
      (⟨fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω), hcont_L2 ω⟩ : C(ℝ≥0, RDL2Space r))) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (rdEmbedL2 r).continuous.measurable.comp (hX_ad t).measurable
  rw [pathLawOn_def, pathLawOn_def, pathLaw_def, pathLaw_def,
    Measure.map_map (continuous_rdShiftEmbed hr T x₀).measurable (measurable_pathRestrict T),
    Measure.map_map ((continuous_rdShiftEmbed hr T x₀).measurable.comp (measurable_pathRestrict T))
      hmeas_duhamel,
    Measure.map_map (measurable_pathRestrict T) hmeas_L2]
  congr 1
  refine funext fun ω ↦ ContinuousMap.ext fun s ↦ ?_
  have hs_coe : ((s : ℝ).toNNReal : ℝ) = (s : ℝ) := Real.coe_toNNReal s.1 s.2.1
  simp only [Function.comp_apply, rdShiftEmbed, pathRestrict_apply, ContinuousMap.coe_mk,
    map_sub, rdEmbedL2_rdHeatSemigroupMap hr, hs_coe, sub_add_cancel]

/-- **Duhamel-remainder path-law uniqueness from $L^2$-embedded path-law equality**: if two
adapted reaction–diffusion processes starting at `x₀` have identical path laws after applying
`rdEmbedL2 r`, then their Duhamel remainders `Xᵢ t ω - rdHeatSemigroupMap r t x₀` have identical
path laws on `C(ℝ≥0, RDStateSpace r)`. -/
theorem hasSamePathLaw_duhamel_of_rdEmbedL2 {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {r : ℕ} (hr : 0 < r)
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    {x₀ : RDStateSpace r}
    {X₁ : ℝ≥0 → Ω₁ → RDStateSpace r} {X₂ : ℝ≥0 → Ω₂ → RDStateSpace r}
    (hX₁_ad : ∀ t : ℝ≥0, StronglyMeasurable (X₁ t))
    (hX₂_ad : ∀ t : ℝ≥0, StronglyMeasurable (X₂ t))
    (hcont₁ : ∀ ω, Continuous fun t : ℝ≥0 ↦ X₁ t ω - rdHeatSemigroupMap r (t : ℝ) x₀)
    (hcont₂ : ∀ ω, Continuous fun t : ℝ≥0 ↦ X₂ t ω - rdHeatSemigroupMap r (t : ℝ) x₀)
    (hcont₁_L2 : ∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (X₁ t ω))
    (hcont₂_L2 : ∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (X₂ t ω))
    (hsame : HasSamePathLaw P₁ (fun t ω ↦ rdEmbedL2 r (X₁ t ω)) hcont₁_L2
      P₂ (fun t ω ↦ rdEmbedL2 r (X₂ t ω)) hcont₂_L2) :
    HasSamePathLaw P₁ (fun t ω ↦ X₁ t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcont₁
      P₂ (fun t ω ↦ X₂ t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcont₂ := by
  have : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  have hmeas₁ : Measurable (fun ω ↦
      (⟨fun t : ℝ≥0 ↦ X₁ t ω - rdHeatSemigroupMap r (t : ℝ) x₀, hcont₁ ω⟩ :
        C(ℝ≥0, RDStateSpace r))) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (hX₁_ad t).measurable.sub measurable_const
  refine hasSamePathLaw_of_forall_pathLawOn_eq hcont₁ hcont₂ hmeas₁ fun T _ ↦ ?_
  have hL2_eq : pathLawOn T P₁ (fun t ω ↦ rdEmbedL2 r (X₁ t ω)) hcont₁_L2 =
      pathLawOn T P₂ (fun t ω ↦ rdEmbedL2 r (X₂ t ω)) hcont₂_L2 := by
    rw [pathLawOn_def, pathLawOn_def, hasSamePathLaw_iff.mp hsame]
  rw [pathLawOn_rdEmbedL2_eq_map_rdShiftEmbed hr T P₁ x₀ X₁ hX₁_ad hcont₁ hcont₁_L2,
    pathLawOn_rdEmbedL2_eq_map_rdShiftEmbed hr T P₂ x₀ X₂ hX₂_ad hcont₂ hcont₂_L2] at hL2_eq
  obtain ⟨g, hg_meas, hg_inv⟩ := exists_measurable_leftInverse_rdShiftEmbed hr T x₀
  have hmap := congrArg (Measure.map g) hL2_eq
  rw [Measure.map_map hg_meas (continuous_rdShiftEmbed hr T x₀).measurable,
    Measure.map_map hg_meas (continuous_rdShiftEmbed hr T x₀).measurable,
    hg_inv.comp_eq_id, Measure.map_id, Measure.map_id] at hmap
  exact hmap

/-- **Relative-entropy invariance under `rdEmbedL2 r`**: on any finite horizon `[0, T]`, the
Kullback–Leibler divergence between Duhamel-remainder path laws in `RDStateSpace r` equals the
Kullback–Leibler divergence between the corresponding `rdEmbedL2 r`-embedded path laws in
`RDL2Space r`. -/
theorem klDiv_pathLawOn_duhamel_eq_rdEmbedL2 {Ω : Type*} [MeasurableSpace Ω]
    {r : ℕ} (hr : 0 < r) (T : ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x₀ : RDStateSpace r)
    {X Y : ℝ≥0 → Ω → RDStateSpace r}
    (hX_ad : ∀ t : ℝ≥0, StronglyMeasurable (X t))
    (hY_ad : ∀ t : ℝ≥0, StronglyMeasurable (Y t))
    (hcontX : ∀ ω, Continuous fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀)
    (hcontY : ∀ ω, Continuous fun t : ℝ≥0 ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) x₀)
    (hcontX_L2 : ∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω))
    (hcontY_L2 : ∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (Y t ω)) :
    InformationTheory.klDiv
        (pathLawOn T P (fun t ω ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcontY)
        (pathLawOn T P (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcontX) =
      InformationTheory.klDiv
        (pathLawOn T P (fun t ω ↦ rdEmbedL2 r (Y t ω)) hcontY_L2)
        (pathLawOn T P (fun t ω ↦ rdEmbedL2 r (X t ω)) hcontX_L2) := by
  have he_meas : Measurable (rdShiftEmbed hr T x₀) := (continuous_rdShiftEmbed hr T x₀).measurable
  obtain ⟨g, hg_meas, hg_inv⟩ := exists_measurable_leftInverse_rdShiftEmbed hr T x₀
  set μ := pathLawOn T P (fun t ω ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcontY
  set ν := pathLawOn T P (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcontX
  have : IsFiniteMeasure μ := by
    rw [show μ = (pathLaw P (fun t ω ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcontY).map
      (pathRestrict T) from pathLawOn_def ..]
    have : IsFiniteMeasure
        (pathLaw P (fun t ω ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcontY) := by
      rw [pathLaw_def]; exact Measure.isFiniteMeasure_map _ _
    exact Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ν := by
    rw [show ν = (pathLaw P (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcontX).map
      (pathRestrict T) from pathLawOn_def ..]
    have : IsFiniteMeasure
        (pathLaw P (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) hcontX) := by
      rw [pathLaw_def]; exact Measure.isFiniteMeasure_map _ _
    exact Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (μ.map (rdShiftEmbed hr T x₀)) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (ν.map (rdShiftEmbed hr T x₀)) := Measure.isFiniteMeasure_map _ _
  rw [pathLawOn_rdEmbedL2_eq_map_rdShiftEmbed hr T P x₀ Y hY_ad hcontY hcontY_L2,
    pathLawOn_rdEmbedL2_eq_map_rdShiftEmbed hr T P x₀ X hX_ad hcontX hcontX_L2]
  have h1 : InformationTheory.klDiv (μ.map (rdShiftEmbed hr T x₀)) (ν.map (rdShiftEmbed hr T x₀)) ≤
      InformationTheory.klDiv μ ν :=
    InformationTheory.klDiv_map_le μ ν he_meas
  have h2 : InformationTheory.klDiv μ ν ≤
      InformationTheory.klDiv (μ.map (rdShiftEmbed hr T x₀)) (ν.map (rdShiftEmbed hr T x₀)) := by
    have hback := InformationTheory.klDiv_map_le
      (μ.map (rdShiftEmbed hr T x₀)) (ν.map (rdShiftEmbed hr T x₀)) hg_meas
    rwa [Measure.map_map hg_meas he_meas, Measure.map_map hg_meas he_meas,
      hg_inv.comp_eq_id, Measure.map_id, Measure.map_id] at hback
  exact le_antisymm h2 h1

/-- **Reduction of globally Lipschitz Duhamel-remainder path-law uniqueness in `RDStateSpace r`
to Hilbert-space path-law uniqueness in `RDL2Space r`** (standard Lean axioms). -/
theorem rd_lipschitz_pathLaw_unique_of_hilbert {r : ℕ}
    [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)]
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ}
    {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    {Ω₁ Ω₂ : Type*} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : Fin r → ℕ → ℝ≥0 → Ω₁ → ℝ} {W₂ : Fin r → ℕ → ℝ≥0 → Ω₂ → ℝ}
    {x₀ : RDStateSpace r} {X₁ : ℝ≥0 → Ω₁ → RDStateSpace r} {X₂ : ℝ≥0 → Ω₂ → RDStateSpace r}
    (h₁ : IsReactionDiffusionMildSolution ℱ₁ P₁ W₁ fn gn x₀ X₁)
    (h₂ : IsReactionDiffusionMildSolution ℱ₂ P₂ W₂ fn gn x₀ X₂)
    (hhilb :
      ∀ {M_g L_h : ℝ}, 0 < M_g → 0 ≤ L_h →
        Measurable (Function.uncurry (rdBridgeL2Drift fn)) →
        (∀ j : ℕ, Measurable (fun q : ℝ × RDL2Space r ↦
          rdL2Diff gn q.1 q.2 (rdDirichletMode (isDissipativePolyRDCoeffs_iff.mp hdiss).1 j))) →
        HasLinearGrowth M_g (rdBridgeL2Drift fn) →
        HasLinearGrowth M_g (rdL2Diff gn) →
        IsGloballyLipschitzInState L_h (rdBridgeL2Drift fn) →
        IsGloballyLipschitzInState L_h (rdL2Diff gn) →
        (∀ t > 0, ∀ x, IsSymmetricOnBasis
          (rdDirichletBasis (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
          (rdDirichletMode (isDissipativePolyRDCoeffs_iff.mp hdiss).1) (rdL2Diff gn t x)) →
        ∀ (hU₁ : IsWeakMildSolution ℱ₁ P₁
            (rdFlatBrownian (isDissipativePolyRDCoeffs_iff.mp hdiss).1 W₁)
            (rdDirichletBasis (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
            (rdDirichletEigenvalue (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
            (rdDirichletEigenvalue_nonneg (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
            (rdDirichletMode (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
            (rdBridgeL2Drift fn) (rdL2Diff gn)
            (rdEmbedL2 r x₀) (fun t ω ↦ rdEmbedL2 r (X₁ t ω)))
          (hU₂ : IsWeakMildSolution ℱ₂ P₂
            (rdFlatBrownian (isDissipativePolyRDCoeffs_iff.mp hdiss).1 W₂)
            (rdDirichletBasis (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
            (rdDirichletEigenvalue (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
            (rdDirichletEigenvalue_nonneg (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
            (rdDirichletMode (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
            (rdBridgeL2Drift fn) (rdL2Diff gn)
            (rdEmbedL2 r x₀) (fun t ω ↦ rdEmbedL2 r (X₂ t ω))),
          HasSamePathLaw P₁ (fun t ω ↦ rdEmbedL2 r (X₁ t ω))
            (isWeakMildSolution_iff.mp hU₁).2.2.1
            P₂ (fun t ω ↦ rdEmbedL2 r (X₂ t ω))
            (isWeakMildSolution_iff.mp hU₂).2.2.1) :
    HasSamePathLaw P₁ (fun t ω ↦ X₁ t ω - rdHeatSemigroupMap r (t : ℝ) x₀)
      (isReactionDiffusionFeedbackSolution_iff.mp
        (isReactionDiffusionMildSolution_iff.mp h₁)).2.2.2.2.1
      P₂ (fun t ω ↦ X₂ t ω - rdHeatSemigroupMap r (t : ℝ) x₀)
      (isReactionDiffusionFeedbackSolution_iff.mp
        (isReactionDiffusionMildSolution_iff.mp h₂)).2.2.2.2.1 := by
  have hdiss' := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hlip' := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have h₁' := isReactionDiffusionFeedbackSolution_iff.mp (isReactionDiffusionMildSolution_iff.mp h₁)
  have h₂' := isReactionDiffusionFeedbackSolution_iff.mp (isReactionDiffusionMildSolution_iff.mp h₂)
  have hr : 0 < r := hdiss'.1
  have : IsProbabilityMeasure P₁ := h₁'.1.isProbabilityMeasure
  let M_g : ℝ := max (Real.sqrt r * (C₃ + C₄ + L) + 1) C₂
  have hMg_pos : 0 < M_g := lt_of_lt_of_le hdiss'.2.1 (le_max_right _ _)
  let L_h : ℝ := max (Real.sqrt r * L) L
  have hLh_nn : 0 ≤ L_h := le_trans hlip'.1 (le_max_right _ _)
  have hU₁ := isWeakMildSolution_rdEmbedL2 hdiss hlip h₁
  have hU₂ := isWeakMildSolution_rdEmbedL2 hdiss hlip h₂
  have hb_g : HasLinearGrowth M_g (rdBridgeL2Drift fn) :=
    hasLinearGrowth_iff.mpr ⟨hMg_pos, fun t ht x ↦
      ((hasLinearGrowth_iff.mp (hasLinearGrowth_rdBridgeL2Drift hdiss hlip)).2 t ht x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hσ_g : HasLinearGrowth M_g (rdL2Diff gn) := hasLinearGrowth_iff.mpr ⟨hMg_pos, fun t ht x ↦
    ((hasLinearGrowth_iff.mp (hasLinearGrowth_rdL2Diff hdiss)).2 t ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hb_L : IsGloballyLipschitzInState L_h (rdBridgeL2Drift fn) :=
    isGloballyLipschitzInState_iff.mpr ⟨hLh_nn, fun t ht x y ↦
      ((isGloballyLipschitzInState_iff.mp (isGloballyLipschitzInState_rdBridgeL2Drift hdiss hlip)).2
        t ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  have hσ_L : IsGloballyLipschitzInState L_h (rdL2Diff gn) :=
    isGloballyLipschitzInState_iff.mpr ⟨hLh_nn, fun t ht x y ↦
      ((isGloballyLipschitzInState_iff.mp (isGloballyLipschitzInState_rdL2Diff hdiss hlip)).2
        t ht x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  have hsame_L2 := hhilb hMg_pos hLh_nn (measurable_rdL2Drift hdiss hlip)
    (fun j ↦ measurable_rdL2Diff_apply hdiss hlip (rdDirichletMode hr j))
    hb_g hσ_g hb_L hσ_L (fun t _ x ↦ isSymmetricOnBasis_rdL2Diff hr gn t x) hU₁ hU₂
  exact hasSamePathLaw_duhamel_of_rdEmbedL2 hr (fun t ↦ (h₁'.2.1 t).mono (ℱ₁.le t))
    (fun t ↦ (h₂'.2.1 t).mono (ℱ₂.le t)) h₁'.2.2.2.2.1 h₂'.2.2.2.2.1 h₁'.2.2.1 h₂'.2.2.1 hsame_L2

end PathLawAndKLInvariance
end PaperLib.ProbabilityTheory
