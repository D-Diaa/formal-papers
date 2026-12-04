module

public import PaperLib.Probability.StochasticApproximation.HarmonicProduct
public import PaperLib.Probability.StochasticApproximation.HarmonicRegimes
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.StableConvergence

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Stochastic Approximation Central Limit Theorems in Diffusive and General Scales

This module develops finite-dimensional stochastic approximation central limit theorems in the
diffusive (`λ_i > 1/2`) regime as well as general-scale mixing convergence results for
harmonic-step stochastic approximation recursions under standard Lean axioms, building on
`PaperLib.Probability.StochasticApproximation.StableConvergence`.

## Main declarations

* `ProbabilityTheory.sa_diffusive_rem_prob`,
  `ProbabilityTheory.tendstoInDistribution_sa_diffusive_of_rem_prob`,
  `ProbabilityTheory.tendstoInDistribution_sa_diffusive`,
  `ProbabilityTheory.tendstoInDistribution_sa_diffusive_of_affine`,
  `ProbabilityTheory.tendstoInDistribution_sa_diffusive_linear`: diffusive-regime convergence in
  distribution to `multivariateGaussian 0 (diffusiveCovMatrix lam Γ)` under remainder-in-measure,
  localized `L²`, affine, and linear conditions.
* `ProbabilityTheory.tendstoMixing_sa_of_condLindeberg`,
  `ProbabilityTheory.tendstoMixing_sa_of_moment`: general-scale mixing stochastic approximation
  central limit theorems under conditional-Lindeberg and `(2 + δ₀)`-moment bounds.
* `ProbabilityTheory.exists_sa_diffusive_witness`: concrete Rademacher-product witness in the
  diffusive (`λ = 1`) regime.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Dimensional Harmonic Stochastic Approximation Fluctuations -/

section StochasticApproximationFluctuations

private lemma sa_coord_linearRec {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {A : E →L[ℝ] E} {lam : Fin d → ℝ}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    {h : E → E} {xStar : E} {θ ξ r : ℕ → Ω → E} {ω : Ω}
    (hrec : ∀ n, θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    {k₀ n : ℕ} (hkn : k₀ ≤ n) (i : Fin d) :
    T (θ n ω - xStar) i = harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
      ∑ k ∈ Finset.Ico k₀ n, harmonicProd (lam i) (k + 1) n *
        ((T (ξ k ω) i + T (r k ω + (h (θ k ω) - A (θ k ω - xStar))) i) / ((k : ℝ) + 1)) := by
  refine harmonicLinearRec_eq (lam := lam i) (z := fun k ↦ T (θ k ω - xStar) i)
    (ζ := fun k ↦ T (ξ k ω) i + T (r k ω + (h (θ k ω) - A (θ k ω - xStar))) i) hkn fun k _ ↦ ?_
  have hdiff : θ (k + 1) ω - xStar = (θ k ω - xStar) + (1 / ((k : ℝ) + 1)) •
      (A (θ k ω - xStar) + ξ k ω + (r k ω + (h (θ k ω) - A (θ k ω - xStar)))) := by
    rw [hrec k]; module
  rw [hdiff, map_add, map_smul, map_add, map_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.add_apply, PiLp.add_apply, hdiag (θ k ω - xStar) i, smul_eq_mul, one_div]; ring

private lemma tendsto_finsetSum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    simpa only [Finset.sum_insert hat, zero_add] using
      (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sa_harmonicProd_pos {k₀ : ℕ} (lam : ℝ) (hk₀ : 2 * |lam| ≤ (k₀ : ℝ) + 1)
    {k : ℕ} (hk : k₀ ≤ k) (n : ℕ) : 0 < harmonicProd lam k n :=
  harmonicProd_pos fun j hj ↦ by
    have : (k₀ : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hk.trans (Finset.mem_Ico.mp hj).1) 1
    linarith [le_abs_self lam]

private lemma sa_weight_bound {d k₀ : ℕ} {lam : Fin d → ℝ}
    (hk₀ : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1) :
    ∃ C > 0, ∀ i : Fin d, ∀ k ≥ k₀, ∀ n > k,
      |harmonicProd (lam i) (k + 1) n / ((k : ℝ) + 1)| ≤
        C * max (((n : ℝ) + 1) ^ (-lam i)) (((n : ℝ) + 1) ^ (-1 : ℝ)) := by
  classical
  have hcoord : ∀ i : Fin d, ∃ C₀ > 0, ∀ k ≥ k₀, ∀ n > k,
      |harmonicProd (lam i) (k + 1) n / ((k : ℝ) + 1)| ≤
        C₀ * max (((n : ℝ) + 1) ^ (-lam i)) (((n : ℝ) + 1) ^ (-1 : ℝ)) := fun i ↦ by
    obtain ⟨C₀, hC₀, hb⟩ := exists_harmonicProd_le_div_rpow (hk₀ i)
    refine ⟨C₀, hC₀, fun k hk n hkn ↦ ?_⟩
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    rw [abs_of_pos (div_pos (sa_harmonicProd_pos (lam i) (hk₀ i) (hk.trans k.le_succ) n) hk1)]
    have h1 : harmonicProd (lam i) (k + 1) n / ((k : ℝ) + 1) ≤
        C₀ * (((k : ℝ) + 1) ^ (lam i - 1) * ((n : ℝ) + 1) ^ (-lam i)) :=
      (div_le_div_of_nonneg_right (hb k hk n hkn.le) hk1.le).trans_eq (by
        rw [Real.div_rpow hk1.le hn1.le, Real.rpow_sub_one hk1.ne', Real.rpow_neg hn1.le]; ring)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    rcases le_or_gt (lam i) 1 with hle | hgt
    · exact ((mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith) (by linarith)) (by positivity)).trans_eq (one_mul _)).trans (le_max_left _ _)
    · refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk1.le
        (add_le_add (Nat.cast_le.mpr hkn.le) le_rfl) (by linarith)) (by positivity)).trans ?_
      rw [← Real.rpow_add hn1, show lam i - 1 + -lam i = -1 by ring]; exact le_max_right _ _
  choose C hC hbd using hcoord
  have hS_nn : 0 ≤ Finset.sum Finset.univ C := Finset.sum_nonneg fun j _ ↦ (hC j).le
  exact ⟨1 + Finset.sum Finset.univ C, by linarith, fun i k hk n hkn ↦ (hbd i k hk n hkn).trans
    (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ ↦ (hC j).le)
      (Finset.mem_univ i)).trans (by linarith)) (by positivity))⟩

private noncomputable def saStepCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (w : Fin d → ℝ) :
    E →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun i ↦ w i • (EuclideanSpace.proj (𝕜 := ℝ) i)).comp
      T.toContinuousLinearMap)

private lemma saStepCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (w : Fin d → ℝ) (x : E) (i : Fin d) :
    saStepCLM T w x i = w i * T x i := by simp [saStepCLM]

private lemma sa_choose_k0 {d : ℕ} (lam : Fin d → ℝ) :
    ∃ k₀ : ℕ, ∀ i : Fin d, 2 * |lam i| ≤ (k₀ : ℝ) + 1 := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (Finset.sum Finset.univ fun i : Fin d ↦ 2 * |lam i|)
  exact ⟨k₀, fun i ↦ (Finset.single_le_sum (f := fun j : Fin d ↦ 2 * |lam j|)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans (hk₀.trans (by linarith))⟩

private lemma sa_harmonicProd_le_rpow {k₀ : ℕ} {lam : ℝ} (hlam : 1 / 2 ≤ lam)
    (hk₀ : 2 * |lam| ≤ (k₀ : ℝ) + 1) {k : ℕ} (hk : k₀ ≤ k) :
    ∃ K > 0, ∀ n ≥ k + 1, harmonicProd lam k n ≤ K * ((n : ℝ) + 1) ^ (-lam) := by
  obtain ⟨C₀, _, hb⟩ := exists_harmonicProd_le_div_rpow hk₀
  have hP_k := sa_harmonicProd_pos lam hk₀ le_rfl k
  refine ⟨C₀ * ((k₀ : ℝ) + 1) ^ lam / harmonicProd lam k₀ k, by positivity, fun n hkn ↦ ?_⟩
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hbd0 : harmonicProd lam k₀ n ≤ C₀ * (((k₀ : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam := by
    rw [← harmonicProd_mul lam k₀.le_succ (by omega : k₀ + 1 ≤ n),
      harmonicProd_succ_right lam le_rfl, harmonicProd_self, one_mul]
    exact (mul_le_of_le_one_left (sa_harmonicProd_pos lam hk₀ k₀.le_succ n).le
      (by have : 0 < lam / ((k₀ : ℝ) + 1) := div_pos (by linarith) (by positivity); linarith)).trans
      (hb k₀ le_rfl n (by omega))
  have h1 : harmonicProd lam k n ≤
      (C₀ * (((k₀ : ℝ) + 1) / ((n : ℝ) + 1)) ^ lam) / harmonicProd lam k₀ k := by
    rw [le_div_iff₀ hP_k, mul_comm, harmonicProd_mul lam hk (by omega)]; exact hbd0
  refine h1.trans_eq ?_; rw [Real.div_rpow (by positivity) hn1.le, Real.rpow_neg hn1.le]; ring

private lemma tendsto_measureReal_norm_toLp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ} {v : Fin d → ℕ → Ω → ℝ}
    (hv : ∀ i : Fin d, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |v i n ω|}) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ ‖WithLp.toLp 2 fun i ↦ v i n ω‖}) atTop (𝓝 0) := by
  intro δ hδ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [show {ω : Ω | δ ≤ ‖WithLp.toLp 2 fun i : Fin 0 ↦ v i n ω‖} = ∅ by
      ext ω; simp [PiLp.norm_eq_of_L2, not_le_of_gt hδ], measureReal_empty]
  · have hsub (n : ℕ) : {ω | δ ≤ ‖WithLp.toLp 2 fun i ↦ v i n ω‖} ⊆
        ⋃ i : Fin d, {ω | δ / (d : ℝ) ≤ |v i n ω|} := fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      have hsq : ‖WithLp.toLp 2 fun i ↦ v i n ω‖ ^ 2 < δ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
        refine (Finset.sum_lt_sum (fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hnot i).le 2)
          ⟨⟨0, hd⟩, Finset.mem_univ _, pow_lt_pow_left₀ (hnot ⟨0, hd⟩) (abs_nonneg _)
            (by omega)⟩).trans_le ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
          ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos (by positivity))]
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith [mul_le_mul_of_nonneg_left hd1 (sq_nonneg δ)]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i ↦ v i n ω),
        show δ ≤ ‖WithLp.toLp 2 fun i ↦ v i n ω‖ from hω]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_mono (hsub n)
      (measure_ne_top P _)).trans (measureReal_iUnion_fintype_le _)) ?_
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum_zero Finset.univ fun i _ ↦ hv i (δ / (d : ℝ)) (by positivity)

private lemma integrable_norm_sq_mul_indicator {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup F] {f : Ω → F} (hf : MemLp f 2 P)
    (ε : ℝ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2 * Set.indicator {ω' | ε < ‖f ω'‖} 1 ω) P := by
  have hs : NullMeasurableSet {ω' | ε < ‖f ω'‖} P :=
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  refine ((hf.integrable_norm_pow (by norm_num)).bdd_mul (c := (1 : ℝ))
    ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ hs).1
    (.of_forall fun ω ↦ ?_)).congr (.of_forall fun ω ↦ mul_comm _ _)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  by_cases hω : ε < ‖f ω‖ <;> simp [hω]

private lemma sa_condLindeberg_of_moment {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → E} (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {δ : ℝ} (hδ : 0 < δ)
    (hξ_mom : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ) | ℱ n] ω ≤ M)
    (hξ_mom_int : ∀ n, Integrable (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ)) P)
    {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ}
    (hk₀ : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1)
    {scale : ℕ → ℝ} (hscale_nn : ∀ n, 0 ≤ scale n)
    (hscale_zero : ∀ i : Fin d, Tendsto
      (fun n ↦ scale n * max (((n : ℝ) + 1) ^ (-lam i)) (((n : ℝ) + 1) ^ (-1 : ℝ))) atTop (𝓝 0))
    {Bw : ℝ} (hBw_pos : 0 < Bw) (hBw_le : ∀ n, ∑ i : Fin d, scale n ^ 2 *
      ∑ j ∈ Finset.Ico k₀ n, (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) ^ 2 ≤ Bw) :
    let Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n j ω ↦ if _ : k₀ ≤ j then
      WithLp.toLp 2 fun i ↦ scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i
      else 0
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ ∑ j ∈ Finset.range n,
      (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j]) ω})
      atTop (𝓝 0) := by
  intro Ξ ε hε η hη; obtain ⟨Cw, hCw_pos, hCw_bd⟩ := sa_weight_bound hk₀
  let α : ℕ → ℝ := fun n ↦ Cw * ∑ i : Fin d,
    scale n * max (((n : ℝ) + 1) ^ (-lam i)) (((n : ℝ) + 1) ^ (-1 : ℝ))
  have hα_nn (n : ℕ) : 0 ≤ α n :=
    mul_nonneg hCw_pos.le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hscale_nn n) (by positivity))
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_finsetSum_zero Finset.univ fun i _ ↦ hscale_zero i).const_mul Cw
  let LT := T.toContinuousLinearMap; let w : ℕ → ℕ → ℝ := fun n j ↦
    ∑ i : Fin d, scale n ^ 2 * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) ^ 2
  have hall (n j : ℕ) (hj : j < n) : ∀ᵐ ω ∂P,
      (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j]) ω ≤
      (if k₀ ≤ j then w n j * (ε ^ (-δ) * (α n * ‖LT‖) ^ δ * ‖LT‖ ^ 2) *
        P[fun ω' ↦ ‖ξ j ω'‖ ^ (2 + δ) | ℱ j] ω else 0) := by
    by_cases hjk : k₀ ≤ j
    · let L := saStepCLM T fun i ↦ scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1))
      have hmem : MemLp (Ξ n j) 2 P :=
        (show Ξ n j = L ∘ ξ j by ext ω' i; simp [Ξ, hjk, L, saStepCLM_apply, mul_assoc]) ▸
          L.comp_memLp' (hξ_L2 j)
      let c : ℝ := w n j * (ε ^ (-δ) * (α n * ‖LT‖) ^ δ * ‖LT‖ ^ 2)
      have hrest_nn : 0 ≤ ε ^ (-δ) * (α n * ‖LT‖) ^ δ * ‖LT‖ ^ 2 :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _)
          (Real.rpow_nonneg (mul_nonneg (hα_nn n) (norm_nonneg _)) _)) (sq_nonneg _)
      have hpt : (fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω') ≤ᵐ[P]
          fun ω' ↦ c * ‖ξ j ω'‖ ^ (2 + δ) := .of_forall fun ω' ↦ by
        by_cases hω' : ε < ‖Ξ n j ω'‖
        · simp only [Set.mem_ofPred_eq, hω', Set.indicator_of_mem, Pi.one_apply, mul_one]
          have h1 : 1 ≤ ε ^ (-δ) * ‖Ξ n j ω'‖ ^ δ := by
            rw [Real.rpow_neg hε.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hε δ)]
            exact Real.rpow_le_rpow hε.le hω'.le hδ.le
          have h2 : ‖Ξ n j ω'‖ ^ 2 ≤ w n j * ‖LT‖ ^ 2 * ‖ξ j ω'‖ ^ 2 := by
            simp only [Ξ, hjk, ↓reduceDIte, PiLp.norm_sq_eq_of_L2]
            calc ∑ i : Fin d, ‖scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) *
                    T (ξ j ω') i‖ ^ 2
                = ∑ i : Fin d, (scale n ^ 2 * (harmonicProd (lam i) (j + 1) n /
                    ((j : ℝ) + 1)) ^ 2) * ‖T (ξ j ω') i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦
                  by simp only [Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
              _ ≤ w n j * ‖LT (ξ j ω')‖ ^ 2 := (Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_left ((EuclideanSpace.norm_sq_eq (LT (ξ j ω'))).symm ▸
                    Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖T (ξ j ω') m‖) (Finset.mem_univ i))
                    (by positivity)).trans_eq (Finset.sum_mul _ _ _).symm
              _ ≤ w n j * ‖LT‖ ^ 2 * ‖ξ j ω'‖ ^ 2 := (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (LT.le_opNorm _) 2)
                  (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans_eq (by rw [mul_pow, mul_assoc])
          have hnorm_le : ‖Ξ n j ω'‖ ≤ α n * ‖LT‖ * ‖ξ j ω'‖ := by
            refine (le_of_sq_le_sq ?_ (mul_nonneg (hα_nn n) (norm_nonneg _))).trans
              ((mul_le_mul_of_nonneg_left (LT.le_opNorm _) (hα_nn n)).trans_eq
                (mul_assoc _ _ _).symm)
            simp only [Ξ, hjk, ↓reduceDIte, PiLp.norm_sq_eq_of_L2]
            rw [mul_pow, EuclideanSpace.norm_sq_eq (LT (ξ j ω')), Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, mul_pow, ← Real.norm_eq_abs (T (ξ j ω') i)]
            have hwt : |scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1))| ≤ α n := by
              rw [abs_mul, abs_of_nonneg (hscale_nn n)]
              exact (mul_le_mul_of_nonneg_left (hCw_bd i j hjk n hj) (hscale_nn n)).trans (by
                rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
                  (f := fun m : Fin d ↦ scale n *
                    max (((n : ℝ) + 1) ^ (-lam m)) (((n : ℝ) + 1) ^ (-1 : ℝ)))
                  (fun _ _ ↦ mul_nonneg (hscale_nn n) (by positivity))
                  (Finset.mem_univ i)) hCw_pos.le)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hwt 2) (sq_nonneg _)
          have h3 : ‖Ξ n j ω'‖ ^ δ ≤ (α n * ‖LT‖) ^ δ * ‖ξ j ω'‖ ^ δ :=
            (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hδ.le).trans_eq
              (Real.mul_rpow (mul_nonneg (hα_nn n) (norm_nonneg _)) (norm_nonneg _))
          have hpow : ‖ξ j ω'‖ ^ 2 * ‖ξ j ω'‖ ^ δ = ‖ξ j ω'‖ ^ (2 + δ) := by
            rw [← Real.rpow_natCast ‖ξ j ω'‖ 2, ← Real.rpow_add' (norm_nonneg _) (by positivity)]
            norm_num
          calc ‖Ξ n j ω'‖ ^ 2 ≤ ‖Ξ n j ω'‖ ^ 2 * (ε ^ (-δ) * ‖Ξ n j ω'‖ ^ δ) :=
                (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
            _ ≤ (w n j * ‖LT‖ ^ 2 * ‖ξ j ω'‖ ^ 2) *
                  (ε ^ (-δ) * ((α n * ‖LT‖) ^ δ * ‖ξ j ω'‖ ^ δ)) :=
                mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hε.le _))
                  (by positivity) (by positivity)
            _ = c * ‖ξ j ω'‖ ^ (2 + δ) := by rw [← hpow]; dsimp [c]; ring
        · simp only [Set.mem_ofPred_eq, hω', not_false_eq_true, Set.indicator_of_notMem, mul_zero]
          exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hrest_nn)
            (Real.rpow_nonneg (norm_nonneg _) _)
      filter_upwards [condExp_mono (integrable_norm_sq_mul_indicator hmem ε)
          ((hξ_mom_int j).const_mul c) hpt,
        condExp_smul c (fun ω' ↦ ‖ξ j ω'‖ ^ (2 + δ)) (ℱ j)] with ω h1 h2
      simpa [c, Pi.smul_apply, smul_eq_mul, hjk] using h1.trans_eq h2
    · rw [show (fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω') = 0 by
        ext ω'; simp [Ξ, hjk]]; exact .of_forall fun ω ↦ by simp [hjk]
  have hsum_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j]) ω)
      atTop (𝓝 0) := by
    have hstep_ae (n : ℕ) : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n,
        (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j]) ω ≤
        ∑ j ∈ Finset.range n, (if k₀ ≤ j then w n j * (ε ^ (-δ) * (α n * ‖LT‖) ^ δ * ‖LT‖ ^ 2) *
          P[fun ω' ↦ ‖ξ j ω'‖ ^ (2 + δ) | ℱ j] ω else 0) := by
      filter_upwards [eventually_all.mpr fun j : Fin n ↦ hall n j.1 j.2] with ω hω
      exact Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    have hnn_term (j : ℕ) : ∀ᵐ ω ∂P, ∀ n, 0 ≤ (P[fun ω'' ↦ ‖Ξ n j ω''‖ ^ 2 *
        Set.indicator {ω''' | ε < ‖Ξ n j ω'''‖} 1 ω'' | ℱ j]) ω :=
      ae_all_iff.mpr fun n ↦ condExp_nonneg (ae_of_all _ fun ω' ↦ mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    filter_upwards [hξ_mom, ae_all_iff.mpr hstep_ae, ae_all_iff.mpr hnn_term] with
      ω ⟨M, hM⟩ hle hnn
    have hub : Tendsto (fun n ↦ (Bw * (ε ^ (-δ) * (α n * ‖LT‖) ^ δ * ‖LT‖ ^ 2)) * max M 0)
        atTop (𝓝 0) := by
      have hαd : Tendsto (fun n ↦ (α n * ‖LT‖) ^ δ) atTop (𝓝 0) := by
        simpa [Real.zero_rpow hδ.ne', Function.comp_def] using
          ((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.comp
            (by simpa only [zero_mul] using hα_zero.mul_const ‖LT‖) :
            Tendsto ((fun x : ℝ ↦ x ^ δ) ∘ fun n ↦ α n * ‖LT‖) atTop (𝓝 ((0 : ℝ) ^ δ)))
      simpa [mul_zero] using
        (((hαd.const_mul (ε ^ (-δ))).mul_const (‖LT‖ ^ 2)).const_mul Bw).mul_const (max M 0)
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun j _ ↦ hnn j n) (fun n ↦ (hle n).trans ?_) hub
    have hrest_nn : 0 ≤ ε ^ (-δ) * (α n * ‖LT‖) ^ δ * ‖LT‖ ^ 2 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _)
        (Real.rpow_nonneg (mul_nonneg (hα_nn n) (norm_nonneg _)) _)) (sq_nonneg _)
    have hsum_term : ∑ j ∈ Finset.range n, (if k₀ ≤ j then w n j *
          (ε ^ (-δ) * (α n * ‖LT‖) ^ δ * ‖LT‖ ^ 2) *
          P[fun ω' ↦ ‖ξ j ω'‖ ^ (2 + δ) | ℱ j] ω else 0) ≤
        ∑ j ∈ Finset.range n, (if k₀ ≤ j then w n j else 0) *
          ((ε ^ (-δ) * (α n * ‖LT‖) ^ δ * ‖LT‖ ^ 2) * max M 0) :=
      Finset.sum_le_sum fun j _ ↦ by
        by_cases hjk : k₀ ≤ j
        · simp only [hjk, ↓reduceIte]; rw [mul_assoc (w n j)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((hM j).trans (le_max_left M 0)) hrest_nn) (Finset.sum_nonneg fun _ _ ↦ by positivity)
        · simp [hjk]
    refine hsum_term.trans ?_; rw [← Finset.sum_mul]
    have hsum_bw : (∑ j ∈ Finset.range n, if k₀ ≤ j then w n j else 0) ≤ Bw := by
      by_cases hkn : k₀ ≤ n
      · rw [← Finset.sum_range_add_sum_Ico _ hkn, Finset.sum_eq_zero (s := Finset.range k₀)
            fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hj)),
          zero_add, Finset.sum_congr rfl fun j hj ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hj).1 h]
        dsimp [w]; rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm).trans_le (hBw_le n)
      · rw [Finset.sum_eq_zero fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (h.trans (Finset.mem_range.mp hj).le) hkn]
        exact hBw_pos.le
    exact (mul_le_mul_of_nonneg_right hsum_bw (mul_nonneg hrest_nn (le_max_right M 0))).trans_eq
      (by ring)
  have hprob := tendstoInMeasure_of_tendsto_ae (fun n ↦
    Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun j _ ↦
      stronglyMeasurable_condExp.aestronglyMeasurable.mono (ℱ.le j)) hsum_ae
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    ((tendstoInMeasure_iff_measureReal_norm.mp hprob) η hη)
  exact (show η ≤ _ from hω).trans (le_abs_self _ |>.trans_eq (by simp [Real.norm_eq_abs]))

private lemma sa_mda_cov_prob {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ}
    {ξ : ℕ → Ω → E} (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ}
    {scale : ℕ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hw_lim : ∀ a b : Fin d, ∃ w : ℕ → Ω → ℝ,
      (∀ n, w n =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.Ico k₀ n,
        (scale n * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1))) *
          (scale n * (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1))) *
            (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |w n ω - S a b|}) atTop (𝓝 0))) :
    let Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n j ω ↦ if _ : k₀ ≤ j then
      WithLp.toLp 2 fun i ↦ scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i
      else 0
    IsMartingaleDiffArray Ξ (fun _ ↦ ℱ) (fun n ↦ n) (fun _ ↦ P) ∧
    (∀ a b : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |∑ j ∈ Finset.range n,
      (P[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ j]) ω - S a b|}) atTop (𝓝 0)) := by
  intro Ξ
  have hmda : IsMartingaleDiffArray Ξ (fun _ ↦ ℱ) (fun n ↦ n) (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      by_cases hjk : k₀ ≤ j
      · let L := saStepCLM T fun i ↦ scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1))
        rw [show Ξ n j = L ∘ ξ j by ext ω i; simp [Ξ, hjk, L, saStepCLM_apply, mul_assoc]]
        exact ⟨L.continuous.comp_stronglyMeasurable (hξ_md.stronglyMeasurable_succ j),
          L.comp_memLp' (hξ_L2 j), L.integrable_comp (hξ_md.integrable j),
          (L.comp_condExp_comm (hξ_md.integrable j) (m := ℱ j)).symm.trans
            ((hξ_md.condExp_ae_eq_zero j).mono fun ω hω ↦ by simp [hω])⟩
      · rw [show Ξ n j = 0 by ext ω; simp [Ξ, hjk]]
        exact ⟨stronglyMeasurable_zero, MemLp.zero, integrable_zero _ _ _, by
          change P[(0 : Ω → EuclideanSpace ℝ (Fin d)) | ℱ j] =ᵐ[P] 0; rw [condExp_zero]⟩
  refine ⟨hmda, fun a b ε hε ↦ ?_⟩; obtain ⟨w, hweq, hwlim⟩ := hw_lim a b
  refine (hwlim ε hε).congr fun n ↦ measureReal_congr ?_
  let f : ℕ → Ω → ℝ := fun j ω' ↦ T (ξ j ω') a * T (ξ j ω') b
  let g : ℕ → ℕ → ℝ := fun n j ↦ (scale n * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1))) *
    (scale n * (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1)))
  have hall (j : Fin n) : ∀ᵐ ω ∂P, (P[fun ω' ↦ Ξ n j.1 ω' a * Ξ n j.1 ω' b | ℱ j.1]) ω =
      if k₀ ≤ j.1 then g n j.1 * (P[f j.1 | ℱ j.1]) ω else 0 := by
    by_cases hjk : k₀ ≤ j.1
    · rw [show (fun ω' ↦ Ξ n j.1 ω' a * Ξ n j.1 ω' b) = g n j.1 • f j.1 by
        ext ω'; simp only [Ξ, hjk, ↓reduceDIte, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul, g, f]
        ring]
      filter_upwards [condExp_smul (g n j.1) (f j.1) (ℱ j.1)] with ω hω; simpa [hjk] using hω
    · rw [show (fun ω' ↦ Ξ n j.1 ω' a * Ξ n j.1 ω' b) = 0 by ext ω'; simp [Ξ, hjk], condExp_zero]
      exact .of_forall fun ω ↦ by simp [hjk]
  filter_upwards [hweq n, eventually_all.mpr hall] with ω hω hterm
  have hsum1 : ∑ j ∈ Finset.range n, (P[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ j]) ω =
      ∑ j ∈ Finset.range n, if k₀ ≤ j then g n j * (P[f j | ℱ j]) ω else 0 :=
    Finset.sum_congr rfl fun j hj ↦ hterm ⟨j, Finset.mem_range.mp hj⟩
  have hsum2 : ∑ j ∈ Finset.Ico k₀ n, g n j * (P[f j | ℱ j]) ω =
      ∑ j ∈ Finset.range n, if k₀ ≤ j then g n j * (P[f j | ℱ j]) ω else 0 := by
    by_cases hkn : k₀ ≤ n
    · rw [← Finset.sum_range_add_sum_Ico _ hkn, Finset.sum_eq_zero (s := Finset.range k₀)
          fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hj)),
        zero_add]
      exact Finset.sum_congr rfl fun j hj ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hj).1 h).symm
    · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hkn), Finset.sum_empty]
      exact (Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (h.trans (Finset.mem_range.mp hj).le) hkn).symm
  rw [hsum1, hω, ← hsum2]

/-- **Diffusive-regime remainder vanishing in probability**: if `θ n → xStar` a.e. and the
effective remainder `r_eff` satisfies `((n + 1) * ∫_{‖θ n - xStar‖ ≤ ε₀} ‖r_eff n‖^2) → 0`,
then the `√n`-scaled harmonic integrating-factor remainder vanishes in `P`-probability. -/
theorem sa_diffusive_rem_prob {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ}
    (hlam : ∀ i, 1 / 2 < lam i) (hk₀ : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1)
    {xStar : E} {θ r_eff : ℕ → Ω → E} (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hθ_conv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ n ω) atTop (𝓝 xStar))
    (hr_meas : ∀ n, AEStronglyMeasurable (r_eff n) P) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hr_L2 : ∀ n, IntegrableOn (fun ω ↦ ‖r_eff n ω‖ ^ 2) {ω | ‖θ n ω - xStar‖ ≤ ε₀} P)
    (hr_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω in {ω | ‖θ n ω - xStar‖ ≤ ε₀},
      ‖r_eff n ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖WithLp.toLp 2 fun i : Fin d ↦ Real.sqrt (n : ℝ) * (harmonicProd (lam i) k₀ n *
        T (θ k₀ ω - xStar) i + ∑ k ∈ Finset.Ico k₀ n,
          harmonicProd (lam i) (k + 1) n * (T (r_eff k ω) i / ((k : ℝ) + 1)))‖})
      atTop (𝓝 0) := by
  let LT := T.toContinuousLinearMap; let B : ℕ → Set Ω := fun k ↦ {ω | ‖θ k ω - xStar‖ ≤ ε₀}
  let e : ℕ → ℝ := fun k ↦ ∫ ω in B k, ‖r_eff k ω‖ ∂P
  have he_nn (k : ℕ) : 0 ≤ e k := integral_nonneg fun _ ↦ norm_nonneg _
  have hθn_meas (n : ℕ) : AEMeasurable (fun ω ↦ ‖θ n ω - xStar‖) P :=
    continuous_norm.measurable.comp_aemeasurable ((hθ_meas n).sub_const xStar)
  have hr_B_L2 (k : ℕ) : MemLp (fun ω ↦ ‖r_eff k ω‖) 2 (P.restrict (B k)) :=
    (memLp_two_iff_integrable_sq (hr_meas k).norm.restrict).mpr
      ((hr_L2 k).congr (.of_forall fun _ ↦ rfl))
  have he_zero : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1) * e k) atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun k : ℕ ↦ (Real.sqrt ((k : ℝ) + 1) * e k) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hr_lim
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hr_B_L2 k) (memLp_const 1)
      simp only [mul_one, one_pow, integral_const, smul_eq_mul] at hcs
      have hB_le : (P.restrict (B k)).real Set.univ ≤ 1 := by
        simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
          ((Measure.restrict_le_self _).trans_eq measure_univ)
      exact mul_le_mul_of_nonneg_left (hcs.trans ((mul_le_mul_of_nonneg_left hB_le
        (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq (mul_one _))) (by positivity)
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (he_nn k))
  have hE_lim : Tendsto (fun N : ℕ ↦ P.real {ω | ∃ k ≥ N, ε₀ < ‖θ k ω - xStar‖}) atTop (𝓝 0) := by
    let S : ℕ → Set Ω := fun N ↦ ⋃ k ≥ N, {ω | ε₀ < ‖θ k ω - xStar‖}
    have hinter : P (⋂ N, S N) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hθ_conv.mono fun ω hω ↦
        tendsto_zero_iff_norm_tendsto_zero.mp (by simpa only [sub_self] using hω.sub_const xStar)))
      intro hconv; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv ε₀ hε₀
      obtain ⟨k, hk, hgt⟩ : ∃ k ≥ N, ε₀ < ‖θ k ω - xStar‖ := by
        simpa only [S, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] using Set.mem_iInter.mp hω N
      exact absurd (by simpa [dist_zero_right] using hN k hk) (not_lt.mpr hgt.le)
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((MeasureTheory.tendsto_measure_iInter_atTop
        (fun N ↦ NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦
          nullMeasurableSet_lt aemeasurable_const (hθn_meas k))
        (fun _ _ hmn ω hω ↦ by
          simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at hω ⊢
          obtain ⟨k, hk, hm⟩ := hω; exact ⟨k, hmn.trans hk, hm⟩)
        ⟨0, measure_ne_top P _⟩).trans_eq (congrArg 𝓝 hinter))).congr fun N ↦
      congrArg ENNReal.toReal (congrArg P (by ext ω; simp))
  have hprod_sc : ∀ {k : ℕ}, k₀ ≤ k → ∀ (i : Fin d),
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * harmonicProd (lam i) k n) atTop (𝓝 0) := by
    intro k hk i; obtain ⟨K, _, hP_le⟩ := sa_harmonicProd_le_rpow (hlam i).le (hk₀ i) hk
    refine squeeze_zero_norm' ((eventually_ge_atTop (k + 1)).mono fun n hkn ↦ ?_)
      (by simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (sub_pos.mpr (hlam i))).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul K)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (sa_harmonicProd_pos (lam i) (hk₀ i) hk n).le)]
    have hsq : Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
      Real.sqrt_eq_rpow _ ▸ Real.sqrt_le_sqrt (by linarith)
    exact (mul_le_mul hsq (hP_le n hkn) (sa_harmonicProd_pos (lam i) (hk₀ i) hk n).le
      (by positivity)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add (by positivity)]; congr 2; ring)
  refine tendsto_measureReal_norm_toLp_zero fun i δ hδ ↦ Metric.tendsto_atTop.mpr fun η hη ↦ ?_
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hE_lim (η / 3) (by positivity)
  let M₀ : ℕ := max M₁ k₀; have hM₀_ge : k₀ ≤ M₀ := le_max_right M₁ k₀
  have hM₀ : P.real {ω | ∃ k ≥ M₀, ε₀ < ‖θ k ω - xStar‖} < η / 3 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using
      hM₁ M₀ (le_max_left M₁ k₀)
  let head : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt (n : ℝ) * (harmonicProd (lam i) k₀ n *
    T (θ k₀ ω - xStar) i + ∑ k ∈ Finset.Ico k₀ M₀,
      harmonicProd (lam i) (k + 1) n * (T (r_eff k ω) i / ((k : ℝ) + 1)))
  have hhead_prob : Tendsto (fun n ↦ P.real {ω | δ / 2 ≤ |head n ω|}) atTop (𝓝 0) := by
    have h0 : ∀ᵐ ω ∂P, Tendsto (fun n ↦ head n ω) atTop (𝓝 0) := .of_forall fun ω ↦ by
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * harmonicProd (lam i) k₀ n *
          T (θ k₀ ω - xStar) i) atTop (𝓝 0) := by
        simpa only [zero_mul] using (hprod_sc le_rfl i).mul_const (T (θ k₀ ω - xStar) i)
      have h2 := tendsto_finsetSum_zero (Finset.Ico k₀ M₀) fun k hk ↦ by
        simpa only [zero_mul] using
          (hprod_sc ((Finset.mem_Ico.mp hk).1.trans k.le_succ) i).mul_const
            (T (r_eff k ω) i / ((k : ℝ) + 1))
      simpa only [head, mul_add, Finset.mul_sum, mul_assoc, zero_add] using h1.add h2
    have hmeas_h (n : ℕ) : AEStronglyMeasurable (head n) P := by
      have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp T.continuous
      have h0m := (hp0.measurable.comp_aemeasurable ((hθ_meas k₀).sub_const xStar))
      exact ((h0m.aestronglyMeasurable.const_mul _).add
        (Finset.aestronglyMeasurable_fun_sum (Finset.Ico k₀ M₀) fun k _ ↦
          (((hp0.comp_aestronglyMeasurable (hr_meas k)).mul_const ((k : ℝ) + 1)⁻¹).const_mul
            (harmonicProd (lam i) (k + 1) n)).congr
              (.of_forall fun ω ↦ by simp [div_eq_mul_inv]))).const_mul _
    exact ((tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae hmeas_h h0)) (δ / 2) (by positivity)).congr fun n ↦ by
      simp [Real.norm_eq_abs]
  let F : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt (n : ℝ) * ∑ k ∈ Finset.Ico M₀ n,
    (harmonicProd (lam i) (k + 1) n / ((k : ℝ) + 1)) * (B k).indicator (fun ω' ↦ ‖r_eff k ω'‖) ω
  have hF_int (n : ℕ) : Integrable (F n) P := (integrable_finsetSum (Finset.Ico M₀ n) fun k _ ↦
    (IntegrableOn.integrable_indicator₀ ((hr_B_L2 k).integrable one_le_two)
      (nullMeasurableSet_le (hθn_meas k) aemeasurable_const)).const_mul _).const_mul _
  have hF_nn (n : ℕ) (ω : Ω) : 0 ≤ F n ω := mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (div_nonneg (sa_harmonicProd_pos (lam i) (hk₀ i)
      ((hM₀_ge.trans (Finset.mem_Ico.mp hk).1).trans k.le_succ) n).le (by positivity))
      (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _))
  have hF_lim : Tendsto (fun n ↦ ‖LT‖ * ∫ ω, F n ω ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ mul_nonneg (norm_nonneg _) (integral_nonneg (hF_nn n)))
      (fun n ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by simpa only [mul_zero] using
        (tendsto_diffusive_harmonicProd_l1_zero (hlam i) (hk₀ i) he_nn he_zero).const_mul ‖LT‖)
    rw [show ∫ ω, F n ω ∂P = Real.sqrt (n : ℝ) * ∑ k ∈ Finset.Ico M₀ n,
        (harmonicProd (lam i) (k + 1) n / ((k : ℝ) + 1)) * e k by
      dsimp only [F]; rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
        (IntegrableOn.integrable_indicator₀ ((hr_B_L2 k).integrable one_le_two)
          (nullMeasurableSet_le (hθn_meas k) aemeasurable_const)).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul, integral_indicator₀ (nullMeasurableSet_le
          (hθn_meas k) aemeasurable_const)]]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_left hM₀_ge) fun k hk _ ↦ mul_nonneg (div_nonneg
        (sa_harmonicProd_pos (lam i) (hk₀ i) ((Finset.mem_Ico.mp hk).1.trans k.le_succ) n).le
        (by positivity)) (he_nn k)) (Real.sqrt_nonneg _)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead_prob (η / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hF_lim (δ / 2 * (η / 3)) (by positivity)
  refine ⟨max M₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  have h1 : P.real {ω | δ / 2 ≤ |head n ω|} < η / 3 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using
      hN₁ n ((le_max_left N₁ _).trans ((le_max_right M₀ _).trans hn))
  have h2 : P.real {ω | δ / 2 ≤ ‖LT‖ * F n ω} < η / 3 := by
    by_cases hLT : ‖LT‖ = 0
    · rw [show {ω : Ω | δ / 2 ≤ ‖LT‖ * F n ω} = ∅ by ext ω; simp [hLT]; linarith,
        measureReal_empty]; positivity
    · have hLT_pos : 0 < ‖LT‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hLT)
      have hF_bound := hN₂ n ((le_max_right N₁ _).trans ((le_max_right M₀ _).trans hn))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hLT_pos.le
        (integral_nonneg (hF_nn n)))] at hF_bound
      have hmark : (δ / 2) * P.real {ω | δ / 2 ≤ ‖LT‖ * F n ω} ≤ ‖LT‖ * ∫ ω, F n ω ∂P := by
        simpa only [integral_const_mul] using mul_meas_ge_le_integral_of_nonneg
          (.of_forall fun ω ↦ mul_nonneg hLT_pos.le (hF_nn n ω))
          ((hF_int n).const_mul ‖LT‖) (δ / 2)
      nlinarith [show 0 < δ / 2 by positivity]
  have hsub : {ω | δ ≤ |Real.sqrt (n : ℝ) * (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
        ∑ k ∈ Finset.Ico k₀ n, harmonicProd (lam i) (k + 1) n *
          (T (r_eff k ω) i / ((k : ℝ) + 1)))|} ⊆ {ω | δ / 2 ≤ |head n ω|} ∪
      ({ω | ∃ k ≥ M₀, ε₀ < ‖θ k ω - xStar‖} ∪ {ω | δ / 2 ≤ ‖LT‖ * F n ω}) := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists] at hnot
    obtain ⟨hA, hC, hD⟩ := hnot
    have hsplit : Real.sqrt (n : ℝ) * (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
          ∑ k ∈ Finset.Ico k₀ n, harmonicProd (lam i) (k + 1) n *
            (T (r_eff k ω) i / ((k : ℝ) + 1))) =
        head n ω + Real.sqrt (n : ℝ) * ∑ k ∈ Finset.Ico M₀ n,
          harmonicProd (lam i) (k + 1) n * (T (r_eff k ω) i / ((k : ℝ) + 1)) := by
      dsimp only [head]
      rw [← Finset.sum_Ico_consecutive _ hM₀_ge ((le_max_left M₀ _).trans hn)]; ring
    have htail_le : |Real.sqrt (n : ℝ) * ∑ k ∈ Finset.Ico M₀ n,
        harmonicProd (lam i) (k + 1) n * (T (r_eff k ω) i / ((k : ℝ) + 1))| ≤ ‖LT‖ * F n ω := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k hk ↦ ?_)) (Real.sqrt_nonneg _)).trans_eq (by
          dsimp only [F]; rw [← mul_assoc, mul_comm ‖LT‖, mul_assoc, Finset.mul_sum,
            Finset.mul_sum, Finset.mul_sum])
      rw [abs_mul, abs_of_pos (sa_harmonicProd_pos (lam i) (hk₀ i)
        ((hM₀_ge.trans (Finset.mem_Ico.mp hk).1).trans k.le_succ) n), abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hB_mem : ω ∈ B k := by
        change ‖θ k ω - xStar‖ ≤ ε₀; by_contra! hgt; exact hC k ⟨(Finset.mem_Ico.mp hk).1, hgt⟩
      have hTi : |T (r_eff k ω) i| ≤ ‖LT‖ * (B k).indicator (fun ω' ↦ ‖r_eff k ω'‖) ω := by
        rw [Set.indicator_of_mem hB_mem]
        exact (PiLp.norm_apply_le (T (r_eff k ω)) i).trans (LT.le_opNorm _)
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTi (by positivity))
        (sa_harmonicProd_pos (lam i) (hk₀ i)
          ((hM₀_ge.trans (Finset.mem_Ico.mp hk).1).trans k.le_succ) n).le).trans_eq (by ring)
    linarith [(hsplit ▸ abs_add_le _ _).trans (add_le_add le_rfl htail_le), show δ ≤ _ from hω]
  have hm1 := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le (μ := P) _ _)
  have hm2 := measureReal_union_le (μ := P)
    {ω | ∃ k ≥ M₀, ε₀ < ‖θ k ω - xStar‖} {ω | δ / 2 ≤ ‖LT‖ * F n ω}
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

private lemma sa_weight_sum_bdd_of_tendsto {d : ℕ} {scale : ℕ → ℝ} {f : Fin d → ℕ → ℝ}
    (hf_nn : ∀ i n, 0 ≤ f i n)
    (hf_lim : ∀ i : Fin d, ∃ L : ℝ, Tendsto (fun n ↦ scale n ^ 2 * f i n) atTop (𝓝 L)) :
    ∃ Bw > 0, ∀ n : ℕ, ∑ i : Fin d, scale n ^ 2 * f i n ≤ Bw := by
  have hcoord : ∀ i : Fin d, ∃ Bi > 0, ∀ n : ℕ, scale n ^ 2 * f i n ≤ Bi := fun i ↦ by
    obtain ⟨L, hL⟩ := hf_lim i
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL 1 one_pos
    let M : ℝ := ∑ n ∈ Finset.range (N + 1), scale n ^ 2 * f i n
    refine ⟨max (L + 1) M + 1, by
      have : 0 ≤ M := Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (hf_nn i n)
      linarith [le_max_right (L + 1) M], fun n ↦ ?_⟩
    rcases le_or_gt n N with hle | hgt
    · exact ((Finset.single_le_sum (fun m _ ↦ mul_nonneg (sq_nonneg _) (hf_nn i m))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (le_max_right (L + 1) M)).trans
        (by linarith)
    · have h1 := (abs_lt.mp (hN n hgt.le)).2
      exact (by linarith : scale n ^ 2 * f i n ≤ L + 1).trans
        ((le_max_left (L + 1) M).trans (by linarith))
  choose B hB_pos hB using hcoord
  have hS : 0 ≤ ∑ i : Fin d, B i := Finset.sum_nonneg fun i _ ↦ (hB_pos i).le
  exact ⟨∑ i : Fin d, B i + 1, by linarith, fun n ↦
    (Finset.sum_le_sum fun i _ ↦ hB i n).trans (by linarith)⟩

private lemma sa_scale_mul_max_rpow_zero {scale : ℕ → ℝ} (hscale_nn : ∀ n, 0 ≤ scale n)
    {c lam : ℝ} (hscale_bd : ∃ C > 0, ∀ᶠ n in atTop, scale n ≤ C * ((n : ℝ) + 1) ^ c)
    (hc_lt_lam : c < lam) (hc_lt_one : c < 1) :
    Tendsto (fun n : ℕ ↦ scale n * max (((n : ℝ) + 1) ^ (-lam)) (((n : ℝ) + 1) ^ (-1 : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := hscale_bd
  have h1 : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (-(lam - c))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hc_lt_lam)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul C
  have h2 : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (-(1 - c))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hc_lt_one)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (hscale_nn _) (by positivity))
    (hbd.mono fun n hn ↦ ?_) (by simpa only [add_zero] using h1.add h2)
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  rw [mul_max_of_nonneg _ _ (hscale_nn n)]
  refine max_le ?_ ?_
  · exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
      ((by rw [mul_assoc, ← Real.rpow_add hn1]; congr 2; ring :
        C * ((n : ℝ) + 1) ^ c * ((n : ℝ) + 1) ^ (-lam) = C * ((n : ℝ) + 1) ^ (-(lam - c))).le.trans
        (le_add_of_nonneg_right (by positivity)))
  · exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
      ((by rw [mul_assoc, ← Real.rpow_add hn1]; congr 2; ring :
        C * ((n : ℝ) + 1) ^ c * ((n : ℝ) + 1) ^ (-1 : ℝ) = C * ((n : ℝ) + 1) ^ (-(1 - c))).le.trans
        (le_add_of_nonneg_left (by positivity)))

private lemma sa_ae_split_linearRec {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {h : E → E} {xStar : E} {θ ξ r : ℕ → Ω → E}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (scale : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, (fun ω ↦ scale n • T (θ n ω - xStar)) =ᵐ[P] fun ω ↦
      (∑ j ∈ Finset.range n, if _ : k₀ ≤ j then WithLp.toLp 2 fun i : Fin d ↦
        scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i else 0) +
      (WithLp.toLp 2 fun i : Fin d ↦ scale n * (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
        ∑ j ∈ Finset.Ico k₀ n, harmonicProd (lam i) (j + 1) n *
          (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i / ((j : ℝ) + 1)))) := by
  refine (eventually_ge_atTop k₀).mono fun n hn ↦ hrec.mono fun ω hω ↦ ?_
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum_mda : (∑ j ∈ Finset.range n, if _ : k₀ ≤ j then WithLp.toLp 2 fun m : Fin d ↦
      scale n * (harmonicProd (lam m) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) m else 0) i =
      ∑ j ∈ Finset.Ico k₀ n,
        scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) _ = _
    rw [map_sum, ← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_eq_zero (s := Finset.range k₀)
      fun j hj ↦ by simp [not_le.mpr (Finset.mem_range.mp hj)], zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).1]
  rw [hsum_mda, sa_coord_linearRec T hdiag hω hn i, mul_add, Finset.mul_sum, PiLp.toLp_apply]
  have hsplit : ∑ j ∈ Finset.Ico k₀ n, scale n * (harmonicProd (lam i) (j + 1) n *
        ((T (ξ j ω) i + T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i) / ((j : ℝ) + 1))) =
      ∑ j ∈ Finset.Ico k₀ n,
        scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i +
      ∑ j ∈ Finset.Ico k₀ n, scale n * (harmonicProd (lam i) (j + 1) n *
        (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i / ((j : ℝ) + 1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, mul_add, Finset.mul_sum]; ring

private lemma sa_diffusive_cov_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {k₀ : ℕ} {lam₁ lam₂ γ : ℝ} (hlam₁ : 1 / 2 < lam₁)
    (hlam₂ : 1 / 2 < lam₂) (hk₁ : 2 * |lam₁| ≤ (k₀ : ℝ) + 1) (hk₂ : 2 * |lam₂| ≤ (k₀ : ℝ) + 1)
    {v : ℕ → Ω → ℝ} (hv_meas : ∀ j, AEStronglyMeasurable (v j) P)
    (hv_bdd : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, |v n ω| ≤ M)
    (hcov : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |v n ω - γ|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(n : ℝ) * ∑ j ∈ Finset.Ico k₀ n,
        (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
          (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω -
        γ / (lam₁ + lam₂ - 1)|}) atTop (𝓝 0) := by
  intro ε hε
  let W : ℕ → ℕ → ℝ := fun n j ↦ (n : ℝ) *
    ((harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
      (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)))
  have hW_nn : ∀ n j, k₀ ≤ j → j < n → 0 ≤ W n j := fun n j hj _ ↦
    mul_nonneg (Nat.cast_nonneg n) (mul_nonneg
      (div_nonneg (sa_harmonicProd_pos lam₁ hk₁ (hj.trans j.le_succ) n).le (by positivity))
      (div_nonneg (sa_harmonicProd_pos lam₂ hk₂ (hj.trans j.le_succ) n).le (by positivity)))
  have hW_const : Tendsto (fun n ↦ (∑ j ∈ Finset.Ico k₀ n, W n j) * γ) atTop
      (𝓝 (γ / (lam₁ + lam₂ - 1))) := by
    have h1 := (by rw [one_div, inv_mul_eq_div] :
        1 / (lam₁ + lam₂ - 1) * γ = γ / (lam₁ + lam₂ - 1)) ▸
      ((tendsto_diffusive_harmonicProd_sum hlam₁ hlam₂ hk₁ hk₂
        (tendsto_const_nhds (x := (1 : ℝ)))).mul_const γ)
    refine h1.congr fun n ↦ ?_
    simp only [W, Finset.mul_sum, mul_one]
  obtain ⟨B, hB_pos, hB⟩ := sa_weight_sum_bdd_of_tendsto (d := 1) (scale := fun _ ↦ 1)
    (f := fun _ n ↦ ∑ j ∈ Finset.Ico k₀ n, W n j)
    (fun _ n ↦ Finset.sum_nonneg fun j hj ↦ hW_nn n j (Finset.mem_Ico.mp hj).1
      (Finset.mem_Ico.mp hj).2)
    (fun _ ↦ ⟨1 / (lam₁ + lam₂ - 1), (tendsto_diffusive_harmonicProd_sum hlam₁ hlam₂ hk₁ hk₂
      (tendsto_const_nhds (x := (1 : ℝ)))).congr fun n ↦ by
      simp only [W, one_pow, one_mul, Finset.mul_sum, mul_one]⟩)
  have hB' : ∀ n, ∑ j ∈ Finset.Ico k₀ n, W n j ≤ B := fun n ↦ by
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_pow,
      one_mul] using hB n
  have hE_lim : Tendsto (fun M : ℕ ↦ P.real {ω | ∃ j, (M : ℝ) < |v j ω|}) atTop (𝓝 0) := by
    let S : ℕ → Set Ω := fun M ↦ ⋃ j : ℕ, {ω | (M : ℝ) < |v j ω|}
    have hinter : P (⋂ M, S M) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hv_bdd)
      rintro ⟨M₀, hM₀⟩; obtain ⟨M, hM⟩ := exists_nat_ge M₀
      obtain ⟨j, hj⟩ : ∃ j, (M : ℝ) < |v j ω| := by
        simpa only [S, Set.mem_iUnion, Set.mem_ofPred_eq] using Set.mem_iInter.mp hω M
      linarith [hM₀ j]
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((MeasureTheory.tendsto_measure_iInter_atTop
        (fun M ↦ NullMeasurableSet.iUnion fun j ↦
          nullMeasurableSet_lt aemeasurable_const (hv_meas j).norm.aemeasurable)
        (fun m n hmn ω hω ↦ by
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
          obtain ⟨j, hj⟩ := hω
          exact ⟨j, (Nat.cast_le.mpr hmn : (m : ℝ) ≤ n).trans_lt hj⟩)
        ⟨0, measure_ne_top P _⟩).trans_eq (congrArg 𝓝 hinter))).congr fun M ↦
      congrArg ENNReal.toReal (congrArg P (by ext ω; simp))
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hE_lim (η / 2) (by positivity)
  have hM_prob : P.real {ω | ∃ j, (M : ℝ) < |v j ω|} < η / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hM M le_rfl
  let δ : ℝ := ε / (4 * B)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let p : ℕ → ℝ := fun j ↦ P.real {ω | δ ≤ |v j ω - γ|}
  have hp_lim : Tendsto (fun n ↦ ∑ j ∈ Finset.Ico k₀ n, W n j * p j) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_diffusive_harmonicProd_sum hlam₁ hlam₂ hk₁ hk₂
      (hcov δ hδ)).congr fun n ↦ by
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [W, p]; ring
  let KM : ℝ := (M : ℝ) + |γ| + 1
  have hKM_pos : 0 < KM := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hW_const (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hp_lim (ε / 4 / KM * (η / 2)) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hconst : |(∑ j ∈ Finset.Ico k₀ n, W n j) * γ - γ / (lam₁ + lam₂ - 1)| < ε / 2 := by
    simpa only [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn)
  let F : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.Ico k₀ n, W n j *
    ({ω' | δ ≤ |v j ω' - γ|}.indicator 1 ω)
  have hF_nn (ω : Ω) : 0 ≤ F ω := Finset.sum_nonneg fun j hj ↦ mul_nonneg
    (hW_nn n j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hs_meas (j : ℕ) : NullMeasurableSet {ω' | δ ≤ |v j ω' - γ|} P :=
    nullMeasurableSet_le aemeasurable_const
      ((hv_meas j).sub aestronglyMeasurable_const).norm.aemeasurable
  have hF_int : Integrable F P := integrable_finsetSum _ fun j _ ↦
    ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ (hs_meas j)).const_mul _
  have hF_eval : ∫ ω, F ω ∂P = ∑ j ∈ Finset.Ico k₀ n, W n j * p j := by
    have hterm_int (j : ℕ) :
        Integrable (fun ω ↦ W n j * {ω' | δ ≤ |v j ω' - γ|}.indicator 1 ω) P :=
      ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ (hs_meas j)).const_mul _
    dsimp only [F]
    rw [integral_finsetSum _ fun j _ ↦ hterm_int j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_indicator₀ (hs_meas j)]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, p]
  have hF_bound : ∫ ω, F ω ∂P < ε / 4 / KM * (η / 2) := by
    rw [hF_eval]
    have h2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j hj ↦ mul_nonneg
      (hW_nn n j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2) measureReal_nonneg)] at h2
  have hmark : P.real {ω | ε / 4 ≤ KM * F ω} < η / 2 := by
    have hm : (ε / 4) * P.real {ω | ε / 4 ≤ KM * F ω} ≤ KM * ∫ ω, F ω ∂P := by
      simpa only [integral_const_mul] using mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun ω ↦ mul_nonneg hKM_pos.le (hF_nn ω)) (hF_int.const_mul KM) (ε / 4)
    nlinarith [show 0 < ε / 4 by positivity,
      show KM * ∫ ω, F ω ∂P < ε / 4 * (η / 2) by
        calc KM * ∫ ω, F ω ∂P < KM * (ε / 4 / KM * (η / 2)) :=
            mul_lt_mul_of_pos_left hF_bound hKM_pos
          _ = ε / 4 * (η / 2) := by field_simp [hKM_pos.ne']]
  have hsub : {ω | ε ≤ |(n : ℝ) * ∑ j ∈ Finset.Ico k₀ n,
        (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
          (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω - γ / (lam₁ + lam₂ - 1)|} ⊆
      {ω | ∃ j, (M : ℝ) < |v j ω|} ∪ {ω | ε / 4 ≤ KM * F ω} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
    obtain ⟨hMle, hFlt⟩ := hnot
    have hsum_eq : (n : ℝ) * ∑ j ∈ Finset.Ico k₀ n,
          (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
            (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω -
          (∑ j ∈ Finset.Ico k₀ n, W n j) * γ =
        ∑ j ∈ Finset.Ico k₀ n, W n j * (v j ω - γ) := by
      simp only [W, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hdiff_le : |∑ j ∈ Finset.Ico k₀ n, W n j * (v j ω - γ)| ≤ B * δ + KM * F ω := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ Finset.Ico k₀ n,
          |W n j * (v j ω - γ)| ≤ W n j * δ + KM * (W n j *
            ({ω' | δ ≤ |v j ω' - γ|}.indicator 1 ω)) := fun j hj ↦ by
        rw [abs_mul, abs_of_nonneg (hW_nn n j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)]
        by_cases hjδ : δ ≤ |v j ω - γ|
        · have hvbd : |v j ω - γ| ≤ KM := by
            have h1 : |v j ω - γ| ≤ |v j ω| + |γ| := abs_sub _ _
            have h2 : |v j ω| ≤ M := not_lt.mp (hMle j)
            dsimp [KM]; linarith
          rw [Set.indicator_of_mem hjδ, Pi.one_apply, mul_one]
          nlinarith [hW_nn n j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2]
        · rw [Set.indicator_of_notMem hjδ, mul_zero, mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_left (not_le.mp hjδ).le
            (hW_nn n j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hB'' : (n : ℝ) * ∑ j ∈ Finset.Ico k₀ n,
          harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1) *
            (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) ≤ B := by
        dsimp only [W] at hB'; simp_rw [← Finset.mul_sum] at hB'; exact hB' n
      exact add_le_add (mul_le_mul_of_nonneg_right hB'' hδ.le)
        (le_of_eq (by dsimp only [F]; rw [Finset.mul_sum]))
    have hBδ : B * δ = ε / 4 := by dsimp [δ]; field_simp [hB_pos.ne']
    have htri := abs_add_le
      ((n : ℝ) * ∑ j ∈ Finset.Ico k₀ n,
        (harmonicProd lam₁ (j + 1) n / ((j : ℝ) + 1)) *
          (harmonicProd lam₂ (j + 1) n / ((j : ℝ) + 1)) * v j ω -
        (∑ j ∈ Finset.Ico k₀ n, W n j) * γ)
      ((∑ j ∈ Finset.Ico k₀ n, W n j) * γ - γ / (lam₁ + lam₂ - 1))
    rw [sub_add_sub_cancel, hsum_eq] at htri
    linarith [show ε ≤ _ from hω]
  have hm := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le (μ := P) _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

/-- **Diffusive-regime diagonalizable stochastic approximation CLT (remainder-in-probability
form)**: for a harmonic-step recursion
`θ (n + 1) = θ n + (n + 1)⁻¹ • (h (θ n) + ξ n + r n)` where `T` diagonalizes `A` with
eigenvalues `-lam i < -1 / 2`, the martingale difference noise `ξ` has bounded conditional
`(2 + δ₀)`-th moments and conditional covariance converging in `P`-probability to `Γ`, and the
scaled integrating-factor remainder vanishes in `P`-probability for some admissible starting
index `k₀`, `√n • T (θ n - xStar)` converges in distribution to
`multivariateGaussian 0 (diffusiveCovMatrix lam Γ)`. -/
theorem tendstoInDistribution_sa_diffusive_of_rem_prob {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {A : E →L[ℝ] E}
    {lam : Fin d → ℝ} (hlam : ∀ i, 1 / 2 < lam i) {h : E → E} {xStar : E}
    {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E} {Γ : Matrix (Fin d) (Fin d) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hξ_mom : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀) | ℱ n] ω ≤ M)
    (hξ_mom_int : ∀ n, Integrable (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀)) P)
    (hΓ : Γ.PosSemidef)
    (hcov : ∀ a b : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤
      |(P[fun ω' ↦ T (ξ n ω') a * T (ξ n ω') b | ℱ n]) ω - Γ a b|}) atTop (𝓝 0))
    (hr_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ r n ω + (h (θ n ω) - A (θ n ω - xStar))) P)
    (hr_prob : ∃ k₀ : ℕ, (∀ i : Fin d, 2 * |lam i| ≤ (k₀ : ℝ) + 1) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
        ‖WithLp.toLp 2 fun i : Fin d ↦ Real.sqrt (n : ℝ) * (harmonicProd (lam i) k₀ n *
          T (θ k₀ ω - xStar) i + ∑ j ∈ Finset.Ico k₀ n, harmonicProd (lam i) (j + 1) n *
            (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i / ((j : ℝ) + 1)))‖})
        atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (diffusiveCovMatrix lam Γ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • T (θ n ω - xStar)) atTop Z
      (fun _ ↦ P) P' := by
  classical
  have _ : FiniteDimensional ℝ E := T.toLinearEquiv.symm.finiteDimensional
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : SecondCountableTopology E := T.toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨k₀, hk₀, hrem⟩ := hr_prob
  let sc : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ)
  have hsc_nn (n : ℕ) : 0 ≤ sc n := Real.sqrt_nonneg _
  have hsc_zero (i : Fin d) :
      Tendsto (fun n ↦ sc n * max (((n : ℝ) + 1) ^ (-lam i)) (((n : ℝ) + 1) ^ (-1 : ℝ)))
        atTop (𝓝 0) :=
    sa_scale_mul_max_rpow_zero hsc_nn ⟨1, one_pos, Eventually.of_forall fun n ↦ by
      rw [one_mul, ← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)⟩
      (hlam i) (by norm_num)
  have hBw_lim (i : Fin d) : ∃ L, Tendsto (fun n : ℕ ↦ sc n ^ 2 *
      ∑ j ∈ Finset.Ico k₀ n, (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) ^ 2)
      atTop (𝓝 L) := by
    refine ⟨1 / (lam i + lam i - 1), ?_⟩
    simpa only [sc, Real.sq_sqrt (Nat.cast_nonneg _)] using
      (tendsto_diffusive_harmonicProd_sum (hlam i) (hlam i) (hk₀ i) (hk₀ i)
        (tendsto_const_nhds (x := (1 : ℝ)))).congr fun n ↦ by
      simp only [Finset.mul_sum, mul_one]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨Bw, hBw_pos, hBw_le⟩ := sa_weight_sum_bdd_of_tendsto (fun i n ↦ Finset.sum_nonneg
    fun j _ ↦ sq_nonneg _) hBw_lim
  let Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n j ω ↦ if _ : k₀ ≤ j then
    WithLp.toLp 2 fun i ↦ sc n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i
    else 0
  have h_v_bdd (a b : Fin d) : ∀ᵐ ω ∂P, ∃ M : ℝ,
      ∀ n, |(P[fun ω' ↦ T (ξ n ω') a * T (ξ n ω') b | ℱ n]) ω| ≤ M := by
    let g : ℕ → Ω → ℝ := fun n ω' ↦
      ‖T.toContinuousLinearMap‖ ^ 2 * (1 + ‖ξ n ω'‖ ^ (2 + δ₀))
    have hpt (n : ℕ) : ∀ ω', |T (ξ n ω') a * T (ξ n ω') b| ≤ g n ω' := fun ω' ↦ by
      have ha := (PiLp.norm_apply_le (T (ξ n ω')) a).trans (T.toContinuousLinearMap.le_opNorm _)
      have hb := (PiLp.norm_apply_le (T (ξ n ω')) b).trans (T.toContinuousLinearMap.le_opNorm _)
      have hsq : |T (ξ n ω') a * T (ξ n ω') b| ≤ ‖T.toContinuousLinearMap‖ ^ 2 * ‖ξ n ω'‖ ^ 2 := by
        rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hle : ‖ξ n ω'‖ ^ 2 ≤ 1 + ‖ξ n ω'‖ ^ (2 + δ₀) := by
        rcases le_or_gt ‖ξ n ω'‖ 1 with h1 | h1
        · exact (pow_le_one₀ (norm_nonneg _) h1).trans (le_add_of_nonneg_right (by positivity))
        · have h2 : ‖ξ n ω'‖ ^ (2 : ℝ) ≤ ‖ξ n ω'‖ ^ (2 + δ₀) :=
            Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
          exact ((by norm_num : ‖ξ n ω'‖ ^ 2 = ‖ξ n ω'‖ ^ (2 : ℝ)).trans_le h2).trans
            (le_add_of_nonneg_left zero_le_one)
      exact hsq.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
    have hce_le (n : ℕ) : ∀ᵐ ω ∂P,
        |(P[fun ω' ↦ T (ξ n ω') a * T (ξ n ω') b | ℱ n]) ω| ≤
          ‖T.toContinuousLinearMap‖ ^ 2 * (1 + P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀) | ℱ n] ω) := by
      have hint1 : Integrable (fun ω' ↦ T (ξ n ω') a * T (ξ n ω') b) P :=
        ((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (T.toContinuousLinearMap.comp_memLp'
          (hξ_L2 n))).integrable_mul
          ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (T.toContinuousLinearMap.comp_memLp'
            (hξ_L2 n)))
      have hint2 : Integrable (g n) P := ((integrable_const 1).add (hξ_mom_int n)).const_mul _
      filter_upwards [condExp_mono hint1 hint2
          (.of_forall fun ω' ↦ (le_abs_self _).trans (hpt n ω')),
        condExp_mono hint2.neg hint1 (.of_forall fun ω' ↦
          neg_le_of_neg_le ((neg_le_abs _).trans (hpt n ω'))),
        condExp_neg (g n) (ℱ n),
        condExp_add (integrable_const (1 : ℝ)) (hξ_mom_int n) (ℱ n),
        condExp_smul (‖T.toContinuousLinearMap‖ ^ 2)
          (fun ω' ↦ 1 + ‖ξ n ω'‖ ^ (2 + δ₀)) (ℱ n)]
        with ω hup hlo hneg hadd hsm
      have hce_g : P[g n | ℱ n] ω =
          ‖T.toContinuousLinearMap‖ ^ 2 * (1 + P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀) | ℱ n] ω) := by
        change P[‖T.toContinuousLinearMap‖ ^ 2 • (fun ω' ↦ 1 + ‖ξ n ω'‖ ^ (2 + δ₀)) | ℱ n] ω = _
        rw [hsm, Pi.smul_apply, smul_eq_mul]; congr 1
        change P[(fun _ ↦ (1 : ℝ)) + (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀)) | ℱ n] ω = _
        rw [hadd, Pi.add_apply, condExp_const (ℱ.le n) 1]
      rw [hneg, Pi.neg_apply] at hlo
      rw [← hce_g]; exact abs_le.mpr ⟨hlo, hup⟩
    filter_upwards [hξ_mom, ae_all_iff.mpr hce_le] with ω ⟨M, hM⟩ hle
    exact ⟨‖T.toContinuousLinearMap‖ ^ 2 * (1 + max M 0), fun n ↦ (hle n).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((hM n).trans (le_max_left M 0)))
        (sq_nonneg _))⟩
  have hw_lim (a b : Fin d) : ∃ w : ℕ → Ω → ℝ, (∀ n, w n =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.Ico k₀ n,
      (sc n * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1))) *
        (sc n * (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1))) *
          (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |w n ω - diffusiveCovMatrix lam Γ a b|})
        atTop (𝓝 0)) := by
    refine ⟨fun n ω ↦ (n : ℝ) * ∑ j ∈ Finset.Ico k₀ n,
        (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1)) *
          (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1)) *
            (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω,
      fun n ↦ .of_forall fun ω ↦ by
        simp only [sc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        calc (n : ℝ) * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1) *
              (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1)) *
              P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j] ω)
            = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * _ := by rw [hsq]
          _ = _ := by ring,
      by
        simpa only [diffusiveCovMatrix_apply] using sa_diffusive_cov_prob
          (v := fun j ω ↦ (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω)
          (hlam a) (hlam b) (hk₀ a) (hk₀ b)
          (fun j ↦ stronglyMeasurable_condExp.aestronglyMeasurable.mono (ℱ.le j))
          (h_v_bdd a b) (hcov a b)⟩
  obtain ⟨hmda, hV⟩ := sa_mda_cov_prob hξ_md hξ_L2 T hw_lim
  have hL := sa_condLindeberg_of_moment hξ_L2 hδ₀ hξ_mom hξ_mom_int T hk₀ hsc_nn hsc_zero
    hBw_pos hBw_le
  have hclt := IsMartingaleDiffArray.tendstoInDistribution_sum_euclidean_of_condLindeberg
    (diffusiveCovMatrix_posSemidef hlam hΓ) hmda hV hL hZ
  have hsplit := sa_ae_split_linearRec (k₀ := k₀) (xStar := xStar) T hdiag hrec sc
  let remFn : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ WithLp.toLp 2 fun i : Fin d ↦
    sc n * (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i + ∑ j ∈ Finset.Ico k₀ n,
      harmonicProd (lam i) (j + 1) n * (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i /
        ((j : ℝ) + 1)))
  have hrem_meas (n : ℕ) : AEMeasurable (remFn n) P := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ ?_)
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp T.continuous
    exact ((hp.measurable.comp_aemeasurable ((hθ_meas k₀).sub_const xStar)).const_mul _ |>.add
      (Finset.aemeasurable_fun_sum (Finset.Ico k₀ n) fun j _ ↦
        (((hp.comp_aestronglyMeasurable (hr_meas j)).aemeasurable).div_const _).const_mul
          _)).const_mul _
  refine (hclt.add_of_tendstoInMeasure_zero hrem_meas hrem).congr'
    (fun n ↦ (T.continuous.measurable.comp_aemeasurable
      ((hθ_meas n).sub_const xStar)).const_smul (Real.sqrt (n : ℝ)))
    (hsplit.mono fun n hn ↦ hn.symm) EventuallyEq.rfl

/-- **Diffusive-regime diagonalizable stochastic approximation CLT**: for a harmonic-step
recursion `θ (n + 1) = θ n + (n + 1)⁻¹ • (h (θ n) + ξ n + r n)` converging `P`-a.e. to `xStar`,
where `T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` diagonalizes `A` with eigenvalues `-lam i < -1 / 2`,
the martingale difference noise `ξ` has bounded conditional `(2 + δ₀)`-th moments and conditional
covariance converging in `P`-probability to `Γ`, and the effective remainder
`r n + (h (θ n) - A (θ n - xStar))` vanishes at `o((n + 1)⁻¹)` in `L²` on `{‖θ n - xStar‖ ≤ ε₀}`,
`√n • T (θ n - xStar)` converges in distribution to
`multivariateGaussian 0 (diffusiveCovMatrix lam Γ)`. -/
theorem tendstoInDistribution_sa_diffusive {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {A : E →L[ℝ] E}
    {lam : Fin d → ℝ} (hlam : ∀ i, 1 / 2 < lam i) {h : E → E} {xStar : E}
    {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E} {Γ : Matrix (Fin d) (Fin d) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hθ_conv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ n ω) atTop (𝓝 xStar))
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hξ_mom : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀) | ℱ n] ω ≤ M)
    (hξ_mom_int : ∀ n, Integrable (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀)) P)
    (hΓ : Γ.PosSemidef)
    (hcov : ∀ a b : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤
      |(P[fun ω' ↦ T (ξ n ω') a * T (ξ n ω') b | ℱ n]) ω - Γ a b|}) atTop (𝓝 0))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hr_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ r n ω + (h (θ n ω) - A (θ n ω - xStar))) P)
    (hr_L2 : ∀ n, IntegrableOn
      (fun ω ↦ ‖r n ω + (h (θ n ω) - A (θ n ω - xStar))‖ ^ 2) {ω | ‖θ n ω - xStar‖ ≤ ε₀} P)
    (hr_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω in {ω | ‖θ n ω - xStar‖ ≤ ε₀},
      ‖r n ω + (h (θ n ω) - A (θ n ω - xStar))‖ ^ 2 ∂P) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (diffusiveCovMatrix lam Γ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • T (θ n ω - xStar)) atTop Z
      (fun _ ↦ P) P' := by
  obtain ⟨k₀, hk₀⟩ := sa_choose_k0 lam
  exact tendstoInDistribution_sa_diffusive_of_rem_prob T hlam hdiag hrec hθ_meas hξ_md hξ_L2 hδ₀
    hξ_mom hξ_mom_int hΓ hcov hr_meas
    ⟨k₀, hk₀, sa_diffusive_rem_prob T hlam hk₀ hθ_meas hθ_conv hr_meas hε₀ hr_L2 hr_lim⟩ hZ

private lemma sa_diffusive_rem_prob_of_l2 {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d k₀ : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ}
    (hlam : ∀ i, 1 / 2 < lam i) (hk₀ : ∀ i, 2 * |lam i| ≤ (k₀ : ℝ) + 1) {xStar : E}
    {θ r : ℕ → Ω → E} (hθ_meas : AEMeasurable (θ k₀) P) (hr_L2 : ∀ n, MemLp (r n) 2 P)
    (hr_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω, ‖r n ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖WithLp.toLp 2 fun i : Fin d ↦ Real.sqrt (n : ℝ) * (harmonicProd (lam i) k₀ n *
        T (θ k₀ ω - xStar) i + ∑ k ∈ Finset.Ico k₀ n,
          harmonicProd (lam i) (k + 1) n * (T (r k ω) i / ((k : ℝ) + 1)))‖})
      atTop (𝓝 0) := by
  let LT := T.toContinuousLinearMap; let e : ℕ → ℝ := fun k ↦ ∫ ω, ‖r k ω‖ ∂P
  have he_nn (k : ℕ) : 0 ≤ e k := integral_nonneg fun _ ↦ norm_nonneg _
  have he_zero : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1) * e k) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ ↦ (Real.sqrt ((k : ℝ) + 1) * e k) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hr_lim
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hr_L2 k).norm
        (memLp_const 1)
      simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (he_nn k))
  have hprod_sc : ∀ i : Fin d,
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * harmonicProd (lam i) k₀ n) atTop (𝓝 0) := by
    intro i; obtain ⟨K, _, hP_le⟩ := sa_harmonicProd_le_rpow (hlam i).le (hk₀ i) le_rfl
    refine squeeze_zero_norm' ((eventually_ge_atTop (k₀ + 1)).mono fun n hkn ↦ ?_)
      (by simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (sub_pos.mpr (hlam i))).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul K)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (sa_harmonicProd_pos (lam i) (hk₀ i) le_rfl n).le)]
    have hsq : Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
      Real.sqrt_eq_rpow _ ▸ Real.sqrt_le_sqrt (by linarith)
    exact (mul_le_mul hsq (hP_le n hkn) (sa_harmonicProd_pos (lam i) (hk₀ i) le_rfl n).le
      (by positivity)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add (by positivity)]; congr 2; ring)
  refine tendsto_measureReal_norm_toLp_zero fun i δ hδ ↦ Metric.tendsto_atTop.mpr fun η hη ↦ ?_
  let head : ℕ → Ω → ℝ := fun n ω ↦
    Real.sqrt (n : ℝ) * harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i
  have hhead_prob : Tendsto (fun n ↦ P.real {ω | δ / 2 ≤ |head n ω|}) atTop (𝓝 0) := by
    have h0 : ∀ᵐ ω ∂P, Tendsto (fun n ↦ head n ω) atTop (𝓝 0) := .of_forall fun ω ↦ by
      simpa only [zero_mul] using (hprod_sc i).mul_const (T (θ k₀ ω - xStar) i)
    have hmeas (n : ℕ) : AEStronglyMeasurable (head n) P :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp T.continuous).measurable.comp_aemeasurable
        (hθ_meas.sub_const xStar)).aestronglyMeasurable.const_mul _
    exact ((tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae hmeas h0)) (δ / 2) (by positivity)).congr fun n ↦ by
      simp [Real.norm_eq_abs]
  let F : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
    (harmonicProd (lam i) (k + 1) n / ((k : ℝ) + 1)) * ‖r k ω‖
  have hF_int (n : ℕ) : Integrable (F n) P := (integrable_finsetSum (Finset.Ico k₀ n) fun k _ ↦
    ((hr_L2 k).norm.integrable one_le_two).const_mul _).const_mul _
  have hF_nn (n : ℕ) (ω : Ω) : 0 ≤ F n ω := mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (div_nonneg (sa_harmonicProd_pos (lam i) (hk₀ i)
      ((Finset.mem_Ico.mp hk).1.trans k.le_succ) n).le (by positivity)) (norm_nonneg _))
  have hF_lim : Tendsto (fun n ↦ ‖LT‖ * ∫ ω, F n ω ∂P) atTop (𝓝 0) := by
    have hev (n : ℕ) : ∫ ω, F n ω ∂P = Real.sqrt (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
        (harmonicProd (lam i) (k + 1) n / ((k : ℝ) + 1)) * e k := by
      dsimp only [F]; rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
        ((hr_L2 k).norm.integrable one_le_two).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    simpa only [hev, mul_zero] using
      (tendsto_diffusive_harmonicProd_l1_zero (hlam i) (hk₀ i) he_nn he_zero).const_mul ‖LT‖
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead_prob (η / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hF_lim (δ / 2 * (η / 2)) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : P.real {ω | δ / 2 ≤ |head n ω|} < η / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using
      hN₁ n ((le_max_left N₁ N₂).trans hn)
  have h2 : P.real {ω | δ / 2 ≤ ‖LT‖ * F n ω} < η / 2 := by
    by_cases hLT : ‖LT‖ = 0
    · rw [show {ω : Ω | δ / 2 ≤ ‖LT‖ * F n ω} = ∅ by ext ω; simp [hLT]; linarith,
        measureReal_empty]; positivity
    · have hLT_pos : 0 < ‖LT‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hLT)
      have hFb := hN₂ n ((le_max_right N₁ N₂).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hLT_pos.le
        (integral_nonneg (hF_nn n)))] at hFb
      have hmark : (δ / 2) * P.real {ω | δ / 2 ≤ ‖LT‖ * F n ω} ≤ ‖LT‖ * ∫ ω, F n ω ∂P := by
        simpa only [integral_const_mul] using mul_meas_ge_le_integral_of_nonneg
          (.of_forall fun ω ↦ mul_nonneg hLT_pos.le (hF_nn n ω)) ((hF_int n).const_mul ‖LT‖)
          (δ / 2)
      nlinarith [show 0 < δ / 2 by positivity]
  have hsub : {ω | δ ≤ |Real.sqrt (n : ℝ) * (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
        ∑ k ∈ Finset.Ico k₀ n, harmonicProd (lam i) (k + 1) n *
          (T (r k ω) i / ((k : ℝ) + 1)))|} ⊆
      {ω | δ / 2 ≤ |head n ω|} ∪ {ω | δ / 2 ≤ ‖LT‖ * F n ω} := fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htail_le : |Real.sqrt (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
        harmonicProd (lam i) (k + 1) n * (T (r k ω) i / ((k : ℝ) + 1))| ≤ ‖LT‖ * F n ω := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k hk ↦ ?_)) (Real.sqrt_nonneg _)).trans_eq (by
          dsimp only [F]; rw [← mul_assoc, mul_comm ‖LT‖, mul_assoc, Finset.mul_sum,
            Finset.mul_sum, Finset.mul_sum])
      rw [abs_mul, abs_of_pos (sa_harmonicProd_pos (lam i) (hk₀ i)
        ((Finset.mem_Ico.mp hk).1.trans k.le_succ) n), abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hTi : |T (r k ω) i| ≤ ‖LT‖ * ‖r k ω‖ :=
        (PiLp.norm_apply_le (T (r k ω)) i).trans (LT.le_opNorm _)
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTi (by positivity))
        (sa_harmonicProd_pos (lam i) (hk₀ i) ((Finset.mem_Ico.mp hk).1.trans k.le_succ)
          n).le).trans_eq (by ring)
    have hsplit : Real.sqrt (n : ℝ) * (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i +
          ∑ k ∈ Finset.Ico k₀ n, harmonicProd (lam i) (k + 1) n *
            (T (r k ω) i / ((k : ℝ) + 1))) =
        head n ω + Real.sqrt (n : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
          harmonicProd (lam i) (k + 1) n * (T (r k ω) i / ((k : ℝ) + 1)) := by
      dsimp only [head]; ring
    linarith [(hsplit ▸ abs_add_le _ _).trans (add_le_add le_rfl htail_le), show δ ≤ _ from hω]
  have hm := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le (μ := P) _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

/-- **Diffusive-regime affine stochastic approximation CLT**: when `h x = A x + b` with
`A xStar + b = 0` and the global remainder satisfies `(n + 1) * ∫ ‖r n‖^2 → 0`,
`√n • T (θ n - xStar)` converges in distribution to
`multivariateGaussian 0 (diffusiveCovMatrix lam Γ)`. -/
theorem tendstoInDistribution_sa_diffusive_of_affine {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {A : E →L[ℝ] E}
    {lam : Fin d → ℝ} (hlam : ∀ i, 1 / 2 < lam i) {h : E → E} {b xStar : E}
    (hh : ∀ x, h x = A x + b) (hxStar : A xStar + b = 0)
    {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E} {Γ : Matrix (Fin d) (Fin d) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hξ_mom : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀) | ℱ n] ω ≤ M)
    (hξ_mom_int : ∀ n, Integrable (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀)) P)
    (hΓ : Γ.PosSemidef)
    (hcov : ∀ a b : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤
      |(P[fun ω' ↦ T (ξ n ω') a * T (ξ n ω') b | ℱ n]) ω - Γ a b|}) atTop (𝓝 0))
    (hr_L2 : ∀ n, MemLp (r n) 2 P)
    (hr_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω, ‖r n ω‖ ^ 2 ∂P) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (diffusiveCovMatrix lam Γ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • T (θ n ω - xStar)) atTop Z
      (fun _ ↦ P) P' := by
  have heff (n : ℕ) (ω : Ω) : r n ω + (h (θ n ω) - A (θ n ω - xStar)) = r n ω := by
    have h0 : h (θ n ω) - A (θ n ω - xStar) = 0 := by
      calc h (θ n ω) - A (θ n ω - xStar) = (A (θ n ω) + b) - (A (θ n ω) - A xStar) := by
            rw [hh, map_sub]
        _ = A xStar + b := by abel
        _ = 0 := hxStar
    rw [h0, add_zero]
  obtain ⟨k₀, hk₀⟩ := sa_choose_k0 lam
  exact tendstoInDistribution_sa_diffusive_of_rem_prob T hlam hdiag hrec hθ_meas hξ_md hξ_L2 hδ₀
    hξ_mom hξ_mom_int hΓ hcov (fun n ↦ by simpa only [heff] using (hr_L2 n).aestronglyMeasurable)
    ⟨k₀, hk₀, fun δ hδ ↦ (sa_diffusive_rem_prob_of_l2 (xStar := xStar) T hlam hk₀ (hθ_meas k₀)
      hr_L2 hr_lim δ hδ).congr fun n ↦ by simp only [heff]⟩ hZ

/-- **Diffusive-regime linear stochastic approximation CLT**: specialization of
`ProbabilityTheory.tendstoInDistribution_sa_diffusive_of_affine` to `h x = A x` and
`xStar = 0`. -/
theorem tendstoInDistribution_sa_diffusive_linear {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {A : E →L[ℝ] E}
    {lam : Fin d → ℝ} (hlam : ∀ i, 1 / 2 < lam i) {h : E → E} (hh : ∀ x, h x = A x)
    {ℱ : Filtration ℕ mΩ} {θ ξ r : ℕ → Ω → E} {Γ : Matrix (Fin d) (Fin d) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hξ_mom : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀) | ℱ n] ω ≤ M)
    (hξ_mom_int : ∀ n, Integrable (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀)) P)
    (hΓ : Γ.PosSemidef)
    (hcov : ∀ a b : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤
      |(P[fun ω' ↦ T (ξ n ω') a * T (ξ n ω') b | ℱ n]) ω - Γ a b|}) atTop (𝓝 0))
    (hr_L2 : ∀ n, MemLp (r n) 2 P)
    (hr_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ ω, ‖r n ω‖ ^ 2 ∂P) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 (diffusiveCovMatrix lam Γ)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • T (θ n ω)) atTop Z
      (fun _ ↦ P) P' := by
  simpa only [sub_zero] using tendstoInDistribution_sa_diffusive_of_affine T hlam
    (b := 0) (xStar := 0) (fun x ↦ by simp [hh x]) (by simp) hdiag hrec hθ_meas hξ_md hξ_L2 hδ₀
    hξ_mom hξ_mom_int hΓ hcov hr_L2 hr_lim hZ

/-- **General-scale mixing stochastic approximation CLT (conditional-Lindeberg form)**: for any
scaling `scale : ℕ → ℝ`, positive semidefinite limiting matrix `S`, sub-σ-algebra `m ≤ ℱ 0`, and
starting index `k₀`, if the `scale`-rescaled martingale difference array satisfies predictable
covariance convergence to `S` and the norm-level conditional Lindeberg condition while the scaled
remainder vanishes in `P`-probability, then `scale n • T (θ n - xStar)` converges mixing with
respect to `m` to `multivariateGaussian 0 S`. -/
theorem tendstoMixing_sa_of_condLindeberg {Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {h : E → E} {xStar : E} {ℱ : Filtration ℕ mΩ}
    (hm : m ≤ ℱ 0) {θ ξ r : ℕ → Ω → E} {k₀ : ℕ} {scale : ℕ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    (hS : S.PosSemidef)
    (hw_lim : ∀ a b : Fin d, ∃ w : ℕ → Ω → ℝ,
      (∀ n, w n =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.Ico k₀ n,
        (scale n * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1))) *
          (scale n * (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1))) *
            (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |w n ω - S a b|}) atTop (𝓝 0)))
    (hL : let Ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n j ω ↦ if _ : k₀ ≤ j then
        WithLp.toLp 2 fun i ↦
          scale n * (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) * T (ξ j ω) i
        else 0
      ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ ∑ j ∈ Finset.range n,
        (P[fun ω' ↦ ‖Ξ n j ω'‖ ^ 2 * Set.indicator {ω'' | ε < ‖Ξ n j ω''‖} 1 ω' | ℱ j]) ω})
        atTop (𝓝 0))
    (hr_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ r n ω + (h (θ n ω) - A (θ n ω - xStar))) P)
    (hr_prob : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖WithLp.toLp 2 fun i : Fin d ↦ scale n * (harmonicProd (lam i) k₀ n *
        T (θ k₀ ω - xStar) i + ∑ j ∈ Finset.Ico k₀ n, harmonicProd (lam i) (j + 1) n *
          (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i / ((j : ℝ) + 1)))‖})
      atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    MeasureTheory.TendstoMixing (fun (n : ℕ) ω ↦ scale n • T (θ n ω - xStar))
      atTop Z m P P' := by
  classical
  have _ : FiniteDimensional ℝ E := T.toLinearEquiv.symm.finiteDimensional
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : SecondCountableTopology E := T.toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨hmda, hV⟩ := sa_mda_cov_prob (scale := scale) hξ_md hξ_L2 T hw_lim
  have hclt := IsMartingaleDiffArray.tendstoMixing_sum_multivariate_of_condLindeberg
    (fun _ ↦ hm) hS hmda hV hL hZ
  have hsplit := sa_ae_split_linearRec (k₀ := k₀) (xStar := xStar) T hdiag hrec scale
  let remFn : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ WithLp.toLp 2 fun i : Fin d ↦
    scale n * (harmonicProd (lam i) k₀ n * T (θ k₀ ω - xStar) i + ∑ j ∈ Finset.Ico k₀ n,
      harmonicProd (lam i) (j + 1) n * (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i /
        ((j : ℝ) + 1)))
  have hrem_meas (n : ℕ) : AEMeasurable (remFn n) P := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ ?_)
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp T.continuous
    exact ((hp.measurable.comp_aemeasurable ((hθ_meas k₀).sub_const xStar)).const_mul _ |>.add
      (Finset.aemeasurable_fun_sum (Finset.Ico k₀ n) fun j _ ↦
        (((hp.comp_aestronglyMeasurable (hr_meas j)).aemeasurable).div_const _).const_mul
          _)).const_mul _
  refine (hclt.add_of_tendstoInMeasure_zero hrem_meas hr_prob).congr_ae
    (hsplit.mono fun n hn ↦ hn.symm) fun n ↦
      (T.continuous.measurable.comp_aemeasurable ((hθ_meas n).sub_const xStar)).const_smul
        (scale n)

/-- **General-scale mixing stochastic approximation CLT (`(2 + δ₀)`-moment form)**: replaces the
conditional Lindeberg hypothesis in `ProbabilityTheory.tendstoMixing_sa_of_condLindeberg` by
bounded conditional `(2 + δ₀)`-th moments, vanishing of the scaled maximal weights, and boundedness
of the coordinatewise summed squared weights. -/
theorem tendstoMixing_sa_of_moment {Ω Ω' E : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {A : E →L[ℝ] E} {lam : Fin d → ℝ} {h : E → E} {xStar : E} {ℱ : Filtration ℕ mΩ}
    (hm : m ≤ ℱ 0) {θ ξ r : ℕ → Ω → E} {k₀ : ℕ}
    (hk₀ : ∀ i : Fin d, 2 * |lam i| ≤ (k₀ : ℝ) + 1) {scale : ℕ → ℝ}
    (hscale_nn : ∀ n, 0 ≤ scale n)
    (hscale_zero : ∀ i : Fin d, Tendsto
      (fun n ↦ scale n * max (((n : ℝ) + 1) ^ (-lam i)) (((n : ℝ) + 1) ^ (-1 : ℝ))) atTop (𝓝 0))
    (hBw_lim : ∀ i : Fin d, ∃ L : ℝ, Tendsto (fun n ↦ scale n ^ 2 *
      ∑ j ∈ Finset.Ico k₀ n, (harmonicProd (lam i) (j + 1) n / ((j : ℝ) + 1)) ^ 2)
      atTop (𝓝 L))
    {S : Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ (x : E) (i : Fin d), T (A x) i = (-lam i) * T x i)
    (hrec : ∀ᵐ ω ∂P, ∀ n,
      θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (h (θ n ω) + ξ n ω + r n ω))
    (hθ_meas : ∀ n, AEMeasurable (θ n) P)
    (hξ_md : IsMartingaleDifference ξ ℱ P) (hξ_L2 : ∀ n, MemLp (ξ n) 2 P)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hξ_mom : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ n, P[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀) | ℱ n] ω ≤ M)
    (hξ_mom_int : ∀ n, Integrable (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + δ₀)) P)
    (hS : S.PosSemidef)
    (hw_lim : ∀ a b : Fin d, ∃ w : ℕ → Ω → ℝ,
      (∀ n, w n =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.Ico k₀ n,
        (scale n * (harmonicProd (lam a) (j + 1) n / ((j : ℝ) + 1))) *
          (scale n * (harmonicProd (lam b) (j + 1) n / ((j : ℝ) + 1))) *
            (P[fun ω' ↦ T (ξ j ω') a * T (ξ j ω') b | ℱ j]) ω) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |w n ω - S a b|}) atTop (𝓝 0)))
    (hr_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ r n ω + (h (θ n ω) - A (θ n ω - xStar))) P)
    (hr_prob : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖WithLp.toLp 2 fun i : Fin d ↦ scale n * (harmonicProd (lam i) k₀ n *
        T (θ k₀ ω - xStar) i + ∑ j ∈ Finset.Ico k₀ n, harmonicProd (lam i) (j + 1) n *
          (T (r j ω + (h (θ j ω) - A (θ j ω - xStar))) i / ((j : ℝ) + 1)))‖})
      atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    MeasureTheory.TendstoMixing (fun (n : ℕ) ω ↦ scale n • T (θ n ω - xStar))
      atTop Z m P P' := by
  obtain ⟨Bw, hBw_pos, hBw_le⟩ := sa_weight_sum_bdd_of_tendsto
    (fun i n ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) hBw_lim
  exact tendstoMixing_sa_of_condLindeberg T hm hdiag hrec hθ_meas hξ_md hξ_L2 hS hw_lim
    (sa_condLindeberg_of_moment hξ_L2 hδ₀ hξ_mom hξ_mom_int T hk₀ hscale_nn hscale_zero
      hBw_pos hBw_le) hr_meas hr_prob hZ

/-- **Concrete one-dimensional diffusive Rademacher witness (`λ = 1`)**: on the infinite
Rademacher product probability space `(ℕ → ℝ, P)`, the harmonic linear recursion
`θ (n + 1) ω = θ n ω + (n + 1)⁻¹ • (-θ n ω + ω n)` starting from `θ 0 ω = 1` satisfies
`√n • T (θ n) ⟶ᵈ N(0, I₁)` in distribution. -/
theorem exists_sa_diffusive_witness :
    ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance)
      (θ ξ : ℕ → (ℕ → ℝ) → ℝ),
      IsMartingaleDifference ξ ℱ (P : Measure (ℕ → ℝ)) ∧
      (∀ n, MemLp (ξ n) 2 (P : Measure (ℕ → ℝ))) ∧
      (∀ ω, θ 0 ω = 1) ∧
      (∀ n ω, θ (n + 1) ω = θ n ω + (1 / ((n : ℝ) + 1)) • (-θ n ω + ξ n ω)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) •
          ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
            (EuclideanSpace.equiv (Fin 1) ℝ).symm) (θ n ω))
        atTop (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (fun _ ↦ (P : Measure (ℕ → ℝ)))
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let P0 : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    { seq := fun n ↦ cylinderEvents (Set.Iio n)
      mono' := fun _ _ hij ↦ cylinderEvents_mono (Set.Iio_subset_Iio hij)
      le' := fun _ ↦ cylinderEvents_le_pi }
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  let θ : ℕ → (ℕ → ℝ) → ℝ := Nat.rec (fun _ ↦ (1 : ℝ))
    fun n prev ω ↦ prev ω + (1 / ((n : ℝ) + 1)) • (-prev ω + ξ n ω)
  have hξ_pm : ∀ n, ∀ᵐ ω ∂P0, ξ n ω = 1 ∨ ξ n ω = -1 := fun n ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) n)
  have hξ_norm : ∀ n, ∀ᵐ ω ∂P0, ‖ξ n ω‖ = 1 := fun n ↦
    (hξ_pm n).mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hξ_L2 : ∀ n, MemLp (ξ n) 2 P0 := fun n ↦
    MemLp.of_bound (measurable_pi_apply n).aestronglyMeasurable 1
      ((hξ_norm n).mono fun ω hω ↦ hω.le)
  have hξ_int0 : ∀ n, ∫ ω, ξ n ω ∂P0 = 0 := fun n ↦ by
    have hmap : Measure.map (ξ n) P0 = TauCeti.Probability.rademacherMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) n
    have hint := integral_map (μ := P0) (φ := ξ n) (measurable_pi_apply n).aemeasurable
      measurable_id.aestronglyMeasurable
    simp only [id_eq, hmap, TauCeti.Probability.integral_id_rademacherMeasure] at hint
    exact hint.symm
  have hξ_md : IsMartingaleDifference ξ ℱ P0 := by
    refine isMartingaleDifference_iff.mpr
      ⟨fun n ↦ (measurable_cylinderEvent_apply (X := fun _ : ℕ ↦ ℝ)
        (Set.mem_Iio.mpr (Nat.lt_succ_self n))).stronglyMeasurable,
      fun n ↦ (hξ_L2 n).integrable one_le_two, fun n ↦ ?_⟩
    have hind_all : iIndep (fun i ↦ (inferInstance : MeasurableSpace ℝ).comap (ξ i)) P0 :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
        fun _ ↦ measurable_id).iIndep
    have hind : Indep ((inferInstance : MeasurableSpace ℝ).comap (ξ n)) (ℱ n) P0 := by
      have hdisj : Disjoint ({n} : Set ℕ) (Set.Iio n) :=
        Set.disjoint_singleton_left.mpr (lt_irrefl n)
      have hsup := indep_iSup_of_disjoint
        (m := fun i ↦ (inferInstance : MeasurableSpace ℝ).comap (ξ i))
        (fun i ↦ (measurable_pi_apply i : Measurable (ξ i)).comap_le) hind_all hdisj
      rwa [_root_.iSup_singleton] at hsup
    have hm1 := (measurable_pi_apply n : Measurable (ξ n)).comap_le
    have hmeas1 : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).comap (ξ n)] (ξ n) :=
      (Measurable.of_comap_le (m₁ := (inferInstance : MeasurableSpace ℝ).comap (ξ n))
        le_rfl).stronglyMeasurable
    filter_upwards [condExp_indep_eq hm1 (ℱ.le n) hmeas1 hind] with ω hω
    simpa [hξ_int0 n] using hω
  have hθ_meas : ∀ n, AEMeasurable (θ n) P0 := fun n ↦ by
    have hm : ∀ k, Measurable (θ k) := fun k ↦ by
      induction k with
      | zero => exact measurable_const
      | succ m ih =>
        exact ih.add ((ih.neg.add (measurable_pi_apply m)).const_smul (1 / ((m : ℝ) + 1)))
    exact (hm n).aemeasurable
  let T : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
  let A : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hcov_mat : diffusiveCovMatrix lam Γ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [diffusiveCovMatrix_apply, lam, Γ, Matrix.one_apply_eq]; norm_num
  have hmom_ae : ∀ n, (fun ω' ↦ ‖ξ n ω'‖ ^ (2 + (1 : ℝ))) =ᵐ[P0] fun _ ↦ (1 : ℝ) := fun n ↦
    (hξ_norm n).mono fun ω hω ↦ by simp [hω]
  have hmom_ce : ∀ᵐ ω ∂P0, ∃ M : ℝ, ∀ n, P0[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + (1 : ℝ)) | ℱ n] ω ≤ M := by
    have hce : ∀ n, P0[fun ω' ↦ ‖ξ n ω'‖ ^ (2 + (1 : ℝ)) | ℱ n] =ᵐ[P0] fun _ ↦ (1 : ℝ) :=
      fun n ↦ (condExp_congr_ae (hmom_ae n)).trans (by rw [condExp_const (ℱ.le n) (1 : ℝ)])
    exact (ae_all_iff.mpr hce).mono fun ω hω ↦ ⟨1, fun n ↦ (hω n).le⟩
  have hcov : ∀ a b : Fin 1, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P0.real {ω | ε ≤
      |(P0[fun ω' ↦ T (ξ n ω') a * T (ξ n ω') b | ℱ n]) ω - Γ a b|}) atTop (𝓝 0) := by
    intro a b ε hε; obtain rfl : a = 0 := Subsingleton.elim a 0
    obtain rfl : b = 0 := Subsingleton.elim b 0
    have hsq1 : ∀ n, (fun ω' ↦ T (ξ n ω') 0 * T (ξ n ω') 0) =ᵐ[P0] fun _ ↦ (1 : ℝ) := fun n ↦
      (hξ_pm n).mono fun ω hω ↦ by
        dsimp only; rw [show T (ξ n ω) 0 = ξ n ω by simp [T]]
        rcases hω with h | h <;> norm_num [h]
    have hce : ∀ n, P0[fun ω' ↦ T (ξ n ω') 0 * T (ξ n ω') 0 | ℱ n] =ᵐ[P0] fun _ ↦ (1 : ℝ) :=
      fun n ↦ (condExp_congr_ae (hsq1 n)).trans (by rw [condExp_const (ℱ.le n) (1 : ℝ)])
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hae : {ω | ε ≤ |(P0[fun ω' ↦ T (ξ n ω') 0 * T (ξ n ω') 0 | ℱ n]) ω - Γ 0 0|} =ᵐ[P0]
        (∅ : Set (ℕ → ℝ)) := (hce n).mono fun ω hω ↦ by simp [Γ, hω, not_le_of_gt hε]
    rw [measureReal_congr hae, measureReal_empty]
  have hlaw_id : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (multivariateGaussian 0 (diffusiveCovMatrix lam Γ))
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hcov_mat]; exact ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨⟨P0, inferInstance⟩, ℱ, θ, ξ, hξ_md, hξ_L2, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  have hΓ_psd : Γ.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    Matrix.isHermitian_one fun x ↦ by
      simpa [Γ, dotProduct, Matrix.mulVec] using mul_self_nonneg (x 0)
  change TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • T (θ n ω)) atTop id
    (fun _ ↦ P0) (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  exact tendstoInDistribution_sa_diffusive_linear T (lam := lam)
    (fun _ ↦ by norm_num : ∀ _ : Fin 1, 1 / 2 < (1 : ℝ)) (h := A) (fun _ ↦ rfl)
    (fun x i ↦ by simp [T, A, lam]) (ae_of_all _ fun ω n ↦ by simp [θ, A, add_zero])
    hθ_meas hξ_md hξ_L2 zero_lt_one hmom_ce
    (fun n ↦ (integrable_const (1 : ℝ)).congr (hmom_ae n).symm)
    hΓ_psd hcov (fun _ ↦ MemLp.zero) (by simp) hlaw_id
end StochasticApproximationFluctuations
end ProbabilityTheory

