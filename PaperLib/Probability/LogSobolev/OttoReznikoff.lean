module

public import PaperLib.Probability.LogSobolev.OttoReznikoffSweep

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Otto–Reznikoff Global Logarithmic Sobolev Criterion

This module completes the pure-formalization under standard Lean axioms of the **Otto–Reznikoff
global logarithmic
Sobolev theorem** (`OR07`) for Gibbs measures on finite products of finite-dimensional real inner
product spaces, building directly on `PaperLib.Probability.LogSobolev.OttoReznikoffCore`,
`OttoReznikoffConditional`, and `OttoReznikoffSweep`:

1. **Global Otto–Reznikoff Fisher-information and LSI theorems**
   (`MeasureTheory.Measure.entropy_le_fisher_of_ottoReznikoff`,
   `MeasureTheory.Measure.logSobolevInequality_tilted_piLp_of_ottoReznikoff`): for any
   `[SigmaFinite (ν i)] [NeZero (ν i)]`, `C²` Hamiltonian `H : (Fin N → E) → ℝ` with
   uniform cross-Hessian bounds `‖D² H(x)(e_i u, e_j v)‖ ≤ κ i j ‖u‖ ‖v‖`
   (`i ≠ j`), uniform single-site conditional LSI constants `(lam i)⁻¹` (`0 < lam i`), and
   spectral lower bound `c • 1 ≤ Matrix.ottoReznikoff |β| lam κ` (`0 < c`), the Gibbs measure
   `((Measure.pi ν).tilted (fun x ↦ -β * H x)).map (WithLp.toLp 2)` satisfies
   `LogSobolevInequality c⁻¹` for every `N : ℕ`.
2. **Mean-field specializations**
   (`MeasureTheory.Measure.logSobolevInequality_meanField_piLp_of_ottoReznikoff`,
   `MeasureTheory.Measure.logSobolevInequality_meanField_highTemp`,
   `MeasureTheory.Measure.logSobolevInequality_meanField_weakInteraction`): explicit
   dimension-free global LSI bounds for mean-field Hamiltonians
   `H x = ∑ k, V (x k) + (1 / (2 * N)) * ∑ k, ∑ l, W (x k, x l)` with symmetric `C²` pair
   interaction `W` in both the high-temperature and weak-interaction regimes (including
   unbounded single-site potentials `V` over arbitrary `[SigmaFinite μ] [NeZero μ]`).

(Base cases `N = 0, 1` and coupled bivariate Gaussian sharpness/boundary witnesses live in
`PaperLib.Probability.LogSobolev.OttoReznikoffWitness`.)

## Main declarations

* `MeasureTheory.Measure.entropy_le_fisher_of_ottoReznikoff`
* `MeasureTheory.Measure.logSobolevInequality_tilted_piLp_of_ottoReznikoff`
* `MeasureTheory.Measure.logSobolevInequality_meanField_piLp_of_ottoReznikoff`
* `MeasureTheory.Measure.logSobolevInequality_meanField_highTemp`
* `MeasureTheory.Measure.logSobolevInequality_meanField_weakInteraction`
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal Topology

namespace MeasureTheory.Measure

/-! ### Part 4a: Global Otto–Reznikoff Fisher-information and LSI theorems -/

section GlobalOttoReznikoff

private def singleCLMGlobal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (i : Fin N) : E →L[ℝ] (Fin N → E) :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ Function.update (0 : Fin N → E) i v
       map_add' := fun x y ↦ by ext k; by_cases hk : k = i <;> simp [hk]
       map_smul' := fun c v ↦ by ext k; by_cases hk : k = i <;> simp [hk] } :
      E →ₗ[ℝ] (Fin N → E))
    1 fun v ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k ↦ by
        by_cases hk : k = i <;> simp [hk]

private lemma singleCLMGlobal_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (i : Fin N) (v : E) :
    singleCLMGlobal (E := E) i v = Pi.single i v := by
  ext k; by_cases hk : k = i <;> simp [singleCLMGlobal, hk]

private lemma norm_singleCLMGlobal_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (i : Fin N) : ‖singleCLMGlobal (N := N) (E := E) i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma fderiv_update_global_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {f : (Fin N → E) → ℝ} (hf : Differentiable ℝ f) (x : Fin N → E) (i : Fin N)
    (y : E) :
    fderiv ℝ (fun z ↦ f (Function.update x i z)) y =
      (fderiv ℝ f (Function.update x i y)).comp (singleCLMGlobal i) := by
  have heq : (fun z ↦ Function.update x i z) =
      fun z ↦ Function.update x i 0 + singleCLMGlobal i z := by
    ext z k; by_cases hk : k = i <;> simp [hk, singleCLMGlobal_apply]
  have hupd : HasFDerivAt (fun z ↦ Function.update x i z) (singleCLMGlobal i) y := by
    rw [heq]; exact (singleCLMGlobal i).hasFDerivAt.const_add (Function.update x i 0)
  exact ((hf (Function.update x i y)).hasFDerivAt.comp y hupd).fderiv

private lemma neZero_measurePi_global {E : Type*} [MeasurableSpace E] {N : ℕ}
    (ν : Fin N → Measure E) [∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)] :
    NeZero (Measure.pi ν) :=
  ⟨fun h ↦ by
    have hu : (Measure.pi ν) univ = 0 := by simp [h]
    rw [Measure.pi_univ] at hu
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hu
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne (ν i)) hi⟩

private lemma norm_fderiv_le_sum_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {g : (Fin N → E) → ℝ} (hg : Differentiable ℝ g) {α : Fin N → ℝ}
    (hα_nn : ∀ k, 0 ≤ α k)
    (hα : ∀ (k : Fin N) (x : Fin N → E),
      ‖fderiv ℝ (fun z ↦ g (Function.update x k z)) (x k)‖ ≤ α k)
    (z : Fin N → E) :
    ‖fderiv ℝ g z‖ ≤ ∑ k, α k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun k _ ↦ hα_nn k) fun v ↦ ?_
  have hv : v = ∑ k, Pi.single k (v k) := by ext m; simp [Finset.sum_apply]
  nth_rw 1 [hv]
  rw [_root_.map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk := hα k z
  rw [fderiv_update_global_eq hg z k (z k), Function.update_eq_self] at hk
  calc ‖(fderiv ℝ g z) (Pi.single k (v k))‖
      = ‖((fderiv ℝ g z).comp (singleCLMGlobal k)) (v k)‖ := by simp [singleCLMGlobal_apply]
    _ ≤ ‖(fderiv ℝ g z).comp (singleCLMGlobal k)‖ * ‖v k‖ :=
        ((fderiv ℝ g z).comp (singleCLMGlobal k)).le_opNorm (v k)
    _ ≤ α k * ‖v‖ := mul_le_mul hk (norm_le_pi_norm v k) (norm_nonneg _) (hα_nn k)

private lemma variance_le_integral_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    variance f μ ≤ ∫ x, (f x - c) ^ 2 ∂μ := by
  have hf_int : Integrable f μ := hf.integrable one_le_two
  set m := ∫ x, f x ∂μ
  have hsub : Integrable (fun x ↦ f x ^ 2 - 2 * c * f x) μ :=
    hf.integrable_sq.sub (hf_int.const_mul (2 * c))
  have heq : ∫ x, (f x - c) ^ 2 ∂μ =
      ∫ x, f x ^ 2 ∂μ - ∫ x, (2 * c) * f x ∂μ + ∫ _, c ^ 2 ∂μ := by
    rw [← integral_sub hf.integrable_sq (hf_int.const_mul (2 * c)),
      ← integral_add hsub (integrable_const _)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  rw [variance_eq_sub hf, heq, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    one_mul]
  change ∫ x, f x ^ 2 ∂μ - m ^ 2 ≤ ∫ x, f x ^ 2 ∂μ - 2 * c * m + c ^ 2
  nlinarith [sq_nonneg (m - c)]

/-- **Global Otto–Reznikoff Fisher-information inequality**: for `0 < N`, any uniformly positive
bounded `C¹` observable `g : (Fin N → E) → ℝ` with bounded Fréchet derivative satisfies
`μN.entropy g ≤ (2 * c)⁻¹ * ∑ k, ∫ x, ‖D_k g(x)‖² / g(x) dμN` under the
Otto–Reznikoff spectral margin `c • 1 ≤ Matrix.ottoReznikoff |β| lam κ`. -/
theorem entropy_le_fisher_of_ottoReznikoff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (hN : 0 < N) (ν : Fin N → Measure E)
    [∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)]
    (β : ℝ) {H : (Fin N → E) → ℝ} (hH : ContDiff ℝ 2 H)
    (hH_int : Integrable (fun x ↦ Real.exp (-β * H x)) (Measure.pi ν))
    (hcond_int : ∀ (i : Fin N) (x : Fin N → E),
      Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) (ν i))
    {κ : Fin N → Fin N → ℝ}
    (hκ_nn : ∀ i j, 0 ≤ κ i j) (hκ_sym : ∀ i j, κ i j = κ j i)
    (hcross : ∀ (x : Fin N → E) (i j : Fin N), i ≠ j → ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖)
    {lam : Fin N → ℝ} (hlam : ∀ k, 0 < lam k)
    (hLSI : ∀ (i : Fin N) (x : Fin N → E),
      (condGibbs ν β H i x).LogSobolevInequality (lam i)⁻¹)
    {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : Matrix (Fin N) (Fin N) ℝ) ≤ Matrix.ottoReznikoff |β| lam κ)
    {g : (Fin N → E) → ℝ} (hg : ContDiff ℝ 1 g) {a M_g B_g : ℝ} (ha : 0 < a)
    (hga : ∀ x, a ≤ g x) (hgM : ∀ x, g x ≤ M_g)
    (hdg_bdd : ∀ x, ‖fderiv ℝ g x‖ ≤ B_g) :
    let μN := (Measure.pi ν).tilted (fun x ↦ -β * H x)
    μN.entropy g ≤
      (2 * c)⁻¹ * ∑ k : Fin N,
        ∫ x, ‖fderiv ℝ (fun z ↦ g (Function.update x k z)) (x k)‖ ^ 2 / g x ∂μN := by
  intro μN
  have : NeZero (Measure.pi ν) := neZero_measurePi_global ν
  have : IsProbabilityMeasure μN := isProbabilityMeasure_tilted hH_int
  have hB_nn : 0 ≤ B_g := (norm_nonneg _).trans (hdg_bdd 0)
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.ottoReznikoff |β| lam κ
  have hA_herm : A.IsHermitian := Matrix.isHermitian_ottoReznikoff |β| lam hκ_sym
  have hA_pd : ∀ z, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z :=
    Matrix.le_dotProduct_mulVec_of_smul_one_le hA
  have hA_diag : ∀ i, 0 < A i i := fun i ↦ by simpa [A] using hlam i
  have hA_off : ∀ i j, i ≠ j → A i j ≤ 0 := fun i j hij ↦ by
    simp only [A, Matrix.ottoReznikoff_apply_ne _ _ _ hij, neg_nonpos]
    exact mul_nonneg (abs_nonneg β) (hκ_nn i j)
  let idx : ℕ → Fin N := fun k ↦ ⟨k % N, Nat.mod_lt k hN⟩
  let G : ℕ → (Fin N → E) → ℝ := Nat.rec g fun k f ↦ condExpectSite ν β H (idx k) f
  let α : ℕ → Fin N → ℝ :=
    Nat.rec (fun _ ↦ B_g) fun k v ↦ Matrix.sweepStepVec A (idx k) v
  have hα_step (k : ℕ) : α (k + 1) = Matrix.sweepStepVec A (idx k) (α k) := rfl
  have hinv : ∀ k : ℕ, ContDiff ℝ 1 (G k) ∧ (∀ x, G k x ∈ Icc a M_g) ∧
      (∀ j, 0 ≤ α k j) ∧
      (∀ j x, ‖fderiv ℝ (fun z ↦ G k (Function.update x j z)) (x j)‖ ≤ α k j) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hg, fun x ↦ ⟨hga x, hgM x⟩, fun _ ↦ hB_nn, fun j x ↦ ?_⟩
      change ‖fderiv ℝ (fun z ↦ g (Function.update x j z)) (x j)‖ ≤ B_g
      rw [fderiv_update_global_eq (hg.differentiable one_ne_zero) x j (x j),
        Function.update_eq_self]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (((mul_le_mul_of_nonneg_left (norm_singleCLMGlobal_le j) (norm_nonneg _)).trans_eq
          (mul_one _)).trans (hdg_bdd x))
    | succ k ih =>
      rcases ih with ⟨hGc1, hGmem, hαnn, hαbd⟩
      have hGabs (x : Fin N → E) : |G k x| ≤ max |a| |M_g| := by
        rw [abs_of_pos (ha.trans_le (hGmem x).1)]
        exact (hGmem x).2.trans ((le_abs_self M_g).trans (le_max_right _ _))
      have hGd_bdd (x : Fin N → E) : ‖fderiv ℝ (G k) x‖ ≤ ∑ j, α k j :=
        norm_fderiv_le_sum_coord (hGc1.differentiable one_ne_zero) hαnn hαbd x
      exact ⟨(condExpectSite_contDiff_one ν β hH hcond_int hκ_nn hκ_sym hcross
          (hlam (idx k)) (hLSI (idx k)) hGc1 hGabs hGd_bdd).1,
        condExpectSite_mem_Icc
          (fun z ↦ isProbabilityMeasure_condGibbs ν β H (idx k) z (hcond_int (idx k) z))
          hGc1.continuous.measurable (fun z ↦ (hGmem z).1) (fun z ↦ (hGmem z).2),
        Matrix.sweepStepVec_nonneg hA_diag hA_off hαnn,
        condExpectSite_lipschitz_sweep ν β hH hcond_int hκ_nn hκ_sym hcross hlam (hLSI (idx k))
          hGc1 hGabs hαnn hαbd⟩
  let u : ℕ → Fin N → ℝ := fun k j ↦
    Real.sqrt
      (∫ x, ‖fderiv ℝ (fun z ↦ G k (Function.update x j z)) (x j)‖ ^ 2 / G k x ∂μN)
  have hu_nn (k : ℕ) (j : Fin N) : 0 ≤ u k j := Real.sqrt_nonneg _
  have hu_step (k : ℕ) (j : Fin N) : u (k + 1) j ≤ Matrix.sweepStepVec A (idx k) (u k) j := by
    rcases hinv k with ⟨hGc1, hGmem, hαnn, hαbd⟩
    exact condExpectSite_grad_sweep_le ν β hH hH_int hcond_int hκ_nn hκ_sym hcross hlam
      (hLSI (idx k)) hGc1 ha (fun x ↦ (hGmem x).1) (fun x ↦ (hGmem x).2)
      (norm_fderiv_le_sum_coord (hGc1.differentiable one_ne_zero) hαnn hαbd) j
  have hu_zero (k : ℕ) : u (k + 1) (idx k) = 0 := by
    have hle := hu_step k (idx k); rw [Matrix.sweepStepVec_apply_self] at hle
    exact le_antisymm hle (hu_nn (k + 1) (idx k))
  have hα_tendsto : ∀ j : Fin N, Tendsto (fun k ↦ α k j) atTop (𝓝 0) :=
    (Matrix.tendsto_zero_of_sweep_bound hN hA_herm hc hA_pd hA_diag hA_off
      (fun k j ↦ (hinv k).2.2.1 j) (fun k ↦ by rw [hα_step, Matrix.sweepStepVec_apply_self])
      (fun k j ↦ by rw [hα_step])).2
  have hu_sum_le : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, u k (idx k) ^ 2 / A (idx k) (idx k) ≤
        u 0 ⬝ᵥ A⁻¹ *ᵥ u 0 :=
    (Matrix.tendsto_zero_of_sweep_bound hN hA_herm hc hA_pd hA_diag hA_off
      hu_nn hu_zero hu_step).1
  have hent_step (k : ℕ) :
      μN.entropy (G k) - μN.entropy (G (k + 1)) ≤
        (1 / 2 : ℝ) * (u k (idx k) ^ 2 / A (idx k) (idx k)) := by
    rcases hinv k with ⟨hGc1, hGmem, _, hαbd⟩
    have hcr := entropy_sub_entropy_condExpectSite_le ν β hH.continuous.measurable hH_int
      hcond_int (hlam (idx k)) (hLSI (idx k)) hGc1 ha
      (fun x ↦ (hGmem x).1) (fun x ↦ (hGmem x).2) (hαbd (idx k))
    have hsq : u k (idx k) ^ 2 =
        ∫ x, ‖fderiv ℝ (fun z ↦ G k (Function.update x (idx k) z)) (x (idx k))‖ ^ 2 /
          G k x ∂μN :=
      Real.sq_sqrt (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (ha.trans_le (hGmem x).1).le)
    refine hcr.trans_eq ?_
    rw [hsq]; simp only [A, Matrix.ottoReznikoff_apply_self]; ring
  have hent_telescope (M : ℕ) :
      μN.entropy g - μN.entropy (G M) ≤
        (2 * c)⁻¹ * ∑ j : Fin N,
          ∫ x, ‖fderiv ℝ (fun z ↦ g (Function.update x j z)) (x j)‖ ^ 2 / g x ∂μN := by
    have hu0_dot : u 0 ⬝ᵥ u 0 = ∑ j : Fin N,
        ∫ x, ‖fderiv ℝ (fun z ↦ g (Function.update x j z)) (x j)‖ ^ 2 / g x ∂μN := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sq]
      exact Real.sq_sqrt
        (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (ha.trans_le (hga x)).le)
    calc μN.entropy g - μN.entropy (G M)
        = ∑ k ∈ Finset.range M, (μN.entropy (G k) - μN.entropy (G (k + 1))) := by
          simpa [G] using (Finset.sum_range_sub' (fun k ↦ μN.entropy (G k)) M).symm
      _ ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range M, u k (idx k) ^ 2 / A (idx k) (idx k) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hent_step k
      _ ≤ (1 / 2 : ℝ) * (c⁻¹ * (u 0 ⬝ᵥ u 0)) := mul_le_mul_of_nonneg_left
          ((hu_sum_le M).trans
            (Matrix.dotProduct_inv_mulVec_le_of_le_dotProduct_mulVec hc hA_pd _))
          (by positivity)
      _ = (2 * c)⁻¹ * ∑ j : Fin N,
            ∫ x, ‖fderiv ℝ (fun z ↦ g (Function.update x j z)) (x j)‖ ^ 2 / g x
              ∂μN := by
          rw [hu0_dot]; ring
  have hsum_α_zero : Tendsto (fun M ↦ ∑ j : Fin N, α M j) atTop (𝓝 0) := by
    suffices ∀ s : Finset (Fin N), Tendsto (fun M ↦ ∑ j ∈ s, α M j) atTop (𝓝 0) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [← add_zero (0 : ℝ)]
      exact (hα_tendsto a).add ih
  have hvar_zero : Tendsto (fun M ↦ ∫ x, (G M x - G M 0) ^ 2 ∂μN) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      (μ := μN) (F := fun M x ↦ (G M x - G M 0) ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun _ : Fin N → E ↦ (M_g - a) ^ 2)
      (fun M ↦ (((hinv M).1.continuous.sub continuous_const).pow 2).aestronglyMeasurable)
      (integrable_const _) (fun M ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hmx := (hinv M).2.1 x; have hm0 := (hinv M).2.1 0
        have habs : |G M x - G M 0| ≤ M_g - a :=
          abs_le.mpr ⟨by linarith [hmx.1, hm0.2], by linarith [hmx.2, hm0.1]⟩
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
      (.of_forall fun x ↦ by
        refine squeeze_zero (fun M ↦ sq_nonneg _) (fun M ↦ ?_)
          (by simpa using (hsum_α_zero.mul_const ‖x‖).pow 2)
        rcases hinv M with ⟨hGc1, _, hαnn, hαbd⟩
        have hmvt : |G M x - G M 0| ≤ (∑ j, α M j) * ‖x‖ := by
          have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ hGc1.differentiable one_ne_zero z)
            (fun z _ ↦ norm_fderiv_le_sum_coord (hGc1.differentiable one_ne_zero) hαnn hαbd z)
            (mem_univ (0 : Fin N → E)) (mem_univ x)
          simpa [Real.norm_eq_abs, sub_zero] using h
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmvt 2)
  have hent_GM_le (M : ℕ) :
      μN.entropy (G M) ≤ (2 * a)⁻¹ * ∫ x, (G M x - G M 0) ^ 2 ∂μN := by
    rcases hinv M with ⟨hGc1, hGmem, _, _⟩
    have hG2 : MemLp (G M) 2 μN :=
      MemLp.of_bound hGc1.continuous.aestronglyMeasurable (max |a| |M_g|) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (ha.trans_le (hGmem x).1)]
        exact (hGmem x).2.trans ((le_abs_self M_g).trans (le_max_right _ _)))
    exact (entropy_le_variance_of_mem_Icc ha hGc1.continuous.measurable
      (fun x ↦ (hGmem x).1) (fun x ↦ (hGmem x).2)).trans
      (mul_le_mul_of_nonneg_left (variance_le_integral_sub_sq hG2 (G M 0)) (by positivity))
  exact ge_of_tendsto
    (by simpa only [mul_zero, zero_add] using
      (hvar_zero.const_mul (2 * a)⁻¹).add tendsto_const_nhds)
    (.of_forall fun M ↦ by linarith [hent_telescope M, hent_GM_le M])

/-- **Otto–Reznikoff Global Logarithmic Sobolev Theorem**: let `E` be a finite-dimensional real
inner product space with its Borel `σ`-algebra, `ν : Fin N → Measure E` sigma-finite nonzero
reference measures, `β : ℝ`, and `H : (Fin N → E) → ℝ` a `C²` Hamiltonian such that
`exp (-β H)` is integrable under `Measure.pi ν` and every single-site slice is
`ν i`-integrable. Suppose:
- the off-diagonal cross-Hessian satisfies
  `‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤ κ i j * ‖u‖ * ‖v‖`
  (`i ≠ j`) for symmetric nonnegative `κ`,
- every single-site conditional Gibbs measure `condGibbs ν β H i x` satisfies
  `LogSobolevInequality (lam i)⁻¹` (`0 < lam i`), and
- `c • 1 ≤ Matrix.ottoReznikoff |β| lam κ` for some `0 < c`.

Then the joint Gibbs measure `((Measure.pi ν).tilted (fun x ↦ -β * H x)).map (WithLp.toLp 2)`
on `PiLp 2 (fun _ : Fin N ↦ E)` satisfies `LogSobolevInequality c⁻¹`. -/
theorem logSobolevInequality_tilted_piLp_of_ottoReznikoff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (ν : Fin N → Measure E) [∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)]
    (β : ℝ) {H : (Fin N → E) → ℝ} (hH : ContDiff ℝ 2 H)
    (hH_int : Integrable (fun x ↦ Real.exp (-β * H x)) (Measure.pi ν))
    (hcond_int : ∀ (i : Fin N) (x : Fin N → E),
      Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) (ν i))
    {κ : Fin N → Fin N → ℝ}
    (hκ_nn : ∀ i j, 0 ≤ κ i j) (hκ_sym : ∀ i j, κ i j = κ j i)
    (hcross : ∀ (x : Fin N → E) (i j : Fin N), i ≠ j → ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖)
    {lam : Fin N → ℝ} (hlam : ∀ k, 0 < lam k)
    (hLSI : ∀ (i : Fin N) (x : Fin N → E),
      (condGibbs ν β H i x).LogSobolevInequality (lam i)⁻¹)
    {c : ℝ} (hc : 0 < c)
    (hA : c • (1 : Matrix (Fin N) (Fin N) ℝ) ≤ Matrix.ottoReznikoff |β| lam κ) :
    (((Measure.pi ν).tilted (fun x ↦ -β * H x)).map (WithLp.toLp 2)).LogSobolevInequality
      c⁻¹ := by
  let μN : Measure (Fin N → E) := (Measure.pi ν).tilted (fun x ↦ -β * H x)
  have : NeZero (Measure.pi ν) := neZero_measurePi_global ν
  have : IsProbabilityMeasure μN := isProbabilityMeasure_tilted hH_int
  let e : (Fin N → E) ≃L[ℝ] PiLp 2 (fun _ : Fin N ↦ E) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ E)).symm
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin N → E) → PiLp 2 (fun _ : Fin N ↦ E)) :=
    e.continuous.measurable
  have : IsProbabilityMeasure (μN.map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff htoLp_meas.aemeasurable).mpr inferInstance
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact logSobolevInequality_of_subsingleton _ c⁻¹
  · refine LogSobolevInequality.of_hasCompactSupport (inv_nonneg.mpr hc.le) fun u hu_s hu_cs ↦ ?_
    obtain ⟨M_u, hMu⟩ := hu_cs.exists_bound_of_continuous hu_s.continuous
    obtain ⟨B_u, hBu⟩ := (hu_cs.fderiv ℝ).exists_bound_of_continuous
      (hu_s.continuous_fderiv (by simp))
    have hMu_nn : 0 ≤ M_u := (norm_nonneg _).trans (hMu 0)
    have hBu_nn : 0 ≤ B_u := (norm_nonneg _).trans (hBu 0)
    let u₀ : (Fin N → E) → ℝ := fun x ↦ u (WithLp.toLp 2 x)
    have hu₀_c1 : ContDiff ℝ 1 u₀ := (hu_s.of_le (by simp)).comp e.contDiff
    let g : ℕ → (Fin N → E) → ℝ := fun n x ↦ u₀ x ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2
    have hg_bound (n : ℕ) :
        μN.entropy (g n) ≤
          2 * c⁻¹ * ∫ y, ‖fderiv ℝ u y‖ ^ 2 ∂(μN.map (WithLp.toLp 2)) := by
      let ε : ℝ := ((n : ℝ) + 1)⁻¹
      have hε_pos : 0 < ε := by positivity
      have hgn_c1 : ContDiff ℝ 1 (g n) := (hu₀_c1.pow 2).add contDiff_const
      have hgn_ge (x : Fin N → E) : ε ^ 2 ≤ g n x := by
        dsimp [g, ε]; linarith [sq_nonneg (u₀ x)]
      have hgn_le (x : Fin N → E) : g n x ≤ M_u ^ 2 + ε ^ 2 := by
        dsimp [g, ε, u₀]
        have h1 : |u (WithLp.toLp 2 x)| ≤ M_u := by
          simpa [Real.norm_eq_abs] using hMu (WithLp.toLp 2 x)
        rw [← sq_abs (u (WithLp.toLp 2 x))]
        linarith [pow_le_pow_left₀ (abs_nonneg _) h1 2]
      have hgn_fderiv (x : Fin N → E) :
          fderiv ℝ (g n) x = (2 * u₀ x) • fderiv ℝ u₀ x := by
        have h1 := ((hu₀_c1.differentiable one_ne_zero x).hasFDerivAt.pow 2).add_const (ε ^ 2)
        simpa [g, pow_one, mul_comm, smul_smul] using h1.fderiv
      have hgn_df_bdd (x : Fin N → E) :
          ‖fderiv ℝ (g n) x‖ ≤ 2 * M_u * (B_u * ‖e.toContinuousLinearMap‖) := by
        rw [hgn_fderiv x, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
        have hu_le : |u₀ x| ≤ M_u := by
          simpa [Real.norm_eq_abs, u₀] using hMu (WithLp.toLp 2 x)
        have hdu₀_le : ‖fderiv ℝ u₀ x‖ ≤ B_u * ‖e.toContinuousLinearMap‖ := by
          have hcomp : fderiv ℝ u₀ x =
              (fderiv ℝ u (WithLp.toLp 2 x)).comp e.toContinuousLinearMap :=
            ((hu_s.differentiable (by simp) (WithLp.toLp 2 x)).hasFDerivAt.comp x
              e.hasFDerivAt).fderiv
          rw [hcomp]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hBu _) (norm_nonneg _))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hu_le zero_le_two) hdu₀_le
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hfish := entropy_le_fisher_of_ottoReznikoff hN ν β hH hH_int hcond_int hκ_nn hκ_sym
        hcross hlam hLSI hc hA hgn_c1 (pow_pos hε_pos 2) hgn_ge hgn_le hgn_df_bdd
      have hdu_int : Integrable (fun x ↦ ‖fderiv ℝ u (WithLp.toLp 2 x)‖ ^ 2) μN :=
        Integrable.of_bound
          ((((hu_s.continuous_fderiv (by simp)).comp e.continuous).norm).pow 2).aestronglyMeasurable
          (B_u ^ 2) (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hBu _) 2)
      let slice : Fin N → (Fin N → E) → ℝ := fun k x ↦
        ‖fderiv ℝ (fun z ↦ g n (Function.update x k z)) (x k)‖ ^ 2 / g n x
      have hslice_int (k : Fin N) : Integrable (slice k) μN := by
        have hcont : Continuous (slice k) := by
          have heq : slice k =
              fun x ↦ ‖(fderiv ℝ (g n) x).comp (singleCLMGlobal k)‖ ^ 2 / g n x := by
            ext x; dsimp only [slice]
            rw [fderiv_update_global_eq (hgn_c1.differentiable one_ne_zero) x k (x k),
              Function.update_eq_self]
          rw [heq]
          exact (((hgn_c1.continuous_fderiv one_ne_zero).clm_comp continuous_const).norm.pow 2).div
            hgn_c1.continuous fun x ↦ ((pow_pos hε_pos 2).trans_le (hgn_ge x)).ne'
        refine Integrable.of_bound hcont.aestronglyMeasurable
          ((2 * M_u * (B_u * ‖e.toContinuousLinearMap‖)) ^ 2 / ε ^ 2) (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg
          (div_nonneg (sq_nonneg _) ((pow_pos hε_pos 2).trans_le (hgn_ge x)).le)]
        have hdn : ‖fderiv ℝ (fun z ↦ g n (Function.update x k z)) (x k)‖ ≤
            2 * M_u * (B_u * ‖e.toContinuousLinearMap‖) := by
          rw [fderiv_update_global_eq (hgn_c1.differentiable one_ne_zero) x k (x k),
            Function.update_eq_self]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (((mul_le_mul_of_nonneg_left (norm_singleCLMGlobal_le k) (norm_nonneg _)).trans_eq
              (mul_one _)).trans (hgn_df_bdd x))
        exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hdn 2)
          (pow_pos hε_pos 2) (hgn_ge x)
      have hpt_sum (x : Fin N → E) :
          ∑ k : Fin N, slice k x ≤ 4 * ‖fderiv ℝ u (WithLp.toLp 2 x)‖ ^ 2 := by
        rw [PiLp.norm_fderiv_sq_eq_sum_update_of_contDiff (hu_s.of_le (by simp)) (WithLp.toLp 2 x),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hfk : fderiv ℝ (fun z ↦ g n (Function.update x k z)) (x k) =
            (2 * u₀ x) • fderiv ℝ (fun z ↦ u₀ (Function.update x k z)) (x k) := by
          rw [fderiv_update_global_eq (hgn_c1.differentiable one_ne_zero) x k (x k),
            Function.update_eq_self, hgn_fderiv x,
            fderiv_update_global_eq (hu₀_c1.differentiable one_ne_zero) x k (x k),
            Function.update_eq_self]
          ext w; simp
        dsimp only [slice]
        rw [hfk, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
        have hratio : 4 * u₀ x ^ 2 / g n x ≤ 4 := by
          rw [div_le_iff₀ ((pow_pos hε_pos 2).trans_le (hgn_ge x))]
          dsimp [g, ε]; nlinarith [sq_nonneg ε]
        rw [show 2 ^ 2 * u₀ x ^ 2 *
                ‖fderiv ℝ (fun z ↦ u₀ (Function.update x k z)) (x k)‖ ^ 2 / g n x =
              (4 * u₀ x ^ 2 / g n x) *
                ‖fderiv ℝ (fun z ↦ u₀ (Function.update x k z)) (x k)‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      have hmap_int : ∫ y, ‖fderiv ℝ u y‖ ^ 2 ∂(μN.map (WithLp.toLp 2)) =
          ∫ x, ‖fderiv ℝ u (WithLp.toLp 2 x)‖ ^ 2 ∂μN :=
        integral_map htoLp_meas.aemeasurable
          (((hu_s.continuous_fderiv (by simp)).norm).pow 2).aestronglyMeasurable
      rw [hmap_int]
      calc μN.entropy (g n)
          ≤ (2 * c)⁻¹ * ∑ k : Fin N, ∫ x, slice k x ∂μN := hfish
        _ = (2 * c)⁻¹ * ∫ x, ∑ k : Fin N, slice k x ∂μN := by
            rw [integral_finsetSum _ fun k _ ↦ hslice_int k]
        _ ≤ (2 * c)⁻¹ * ∫ x, 4 * ‖fderiv ℝ u (WithLp.toLp 2 x)‖ ^ 2 ∂μN :=
            mul_le_mul_of_nonneg_left (integral_mono
              (integrable_finsetSum _ fun k _ ↦ hslice_int k) (hdu_int.const_mul 4) hpt_sum)
              (by positivity)
        _ = 2 * c⁻¹ * ∫ x, ‖fderiv ℝ u (WithLp.toLp 2 x)‖ ^ 2 ∂μN := by
            rw [integral_const_mul]; ring
    obtain ⟨K, hK⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := M_u ^ 2 + 1)).exists_bound_of_continuousOn
        continuous_mul_log.continuousOn
    have hgn_mem (n : ℕ) (x : Fin N → E) : g n x ∈ Icc (0 : ℝ) (M_u ^ 2 + 1) := by
      dsimp [g, u₀]
      have h1 : |u (WithLp.toLp 2 x)| ≤ M_u := by
        simpa [Real.norm_eq_abs] using hMu (WithLp.toLp 2 x)
      have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hinv_le : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by
        nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      rw [← sq_abs (u (WithLp.toLp 2 x))]
      exact ⟨by positivity, by linarith [pow_le_pow_left₀ (abs_nonneg _) h1 2]⟩
    have hgn_lim (x : Fin N → E) : Tendsto (fun n ↦ g n x) atTop (𝓝 (u₀ x ^ 2)) := by
      have hinv1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinv2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa [zero_pow two_ne_zero] using hinv1.pow 2
      simpa [g] using tendsto_const_nhds.add hinv2
    have hent_lim :
        Tendsto (fun n ↦ μN.entropy (g n)) atTop
          (𝓝 (μN.entropy (fun x ↦ u₀ x ^ 2))) := by
      simp_rw [Measure.entropy_def]
      refine (tendsto_integral_of_dominated_convergence (fun _ ↦ K)
        (fun n ↦ (continuous_mul_log.comp
          ((hu₀_c1.continuous.pow 2).add continuous_const)).aestronglyMeasurable)
        (integrable_const K) (fun n ↦ .of_forall fun x ↦ hK _ (hgn_mem n x))
        (.of_forall fun x ↦ continuous_mul_log.continuousAt.tendsto.comp (hgn_lim x))).sub
        (continuous_mul_log.continuousAt.tendsto.comp
          (tendsto_integral_of_dominated_convergence (fun _ ↦ M_u ^ 2 + 1)
            (fun n ↦ ((hu₀_c1.continuous.pow 2).add continuous_const).aestronglyMeasurable)
            (integrable_const _) (fun n ↦ .of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (hgn_mem n x).1]; exact (hgn_mem n x).2)
            (.of_forall hgn_lim)))
    have hent_map : (μN.map (WithLp.toLp 2)).entropy (fun y ↦ u y ^ 2) =
        μN.entropy (fun x ↦ u₀ x ^ 2) :=
      Measure.entropy_map_of_aestronglyMeasurable htoLp_meas.aemeasurable
        (hu_s.continuous.pow 2).aestronglyMeasurable
        (continuous_mul_log.comp (hu_s.continuous.pow 2)).aestronglyMeasurable
    rw [hent_map]
    exact le_of_tendsto hent_lim (.of_forall hg_bound)

end GlobalOttoReznikoff

/-! ### Part 4b: Mean-field specializations -/

section MeanFieldSpecializations

private lemma contDiff_meanFieldHamiltonian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {V : E → ℝ} (hV : ContDiff ℝ 2 V) {W : E × E → ℝ} (hW : ContDiff ℝ 2 W) :
    ContDiff ℝ 2 (fun x : Fin N → E ↦
      ∑ k, V (x k) + (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (x k, x l)) := by
  have h1 : ContDiff ℝ 2 (fun x : Fin N → E ↦ ∑ k, V (x k)) :=
    ContDiff.sum fun k _ ↦ hV.comp (contDiff_apply ℝ (fun _ : Fin N ↦ E) k)
  have h2 : ContDiff ℝ 2 (fun x : Fin N → E ↦ ∑ k, ∑ l, W (x k, x l)) :=
    ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
      hW.comp ((contDiff_apply ℝ (fun _ : Fin N ↦ E) k).prodMk
        (contDiff_apply ℝ (fun _ : Fin N ↦ E) l))
  exact h1.add (contDiff_const.mul h2)

private lemma fderiv2_eval_coord_zero_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {V : E → ℝ} (hV : ContDiff ℝ 2 V) {i j : Fin N} (hij : i ≠ j)
    (k : Fin N) (x : Fin N → E) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun z : Fin N → E ↦ V (z k))) x (Pi.single i u) (Pi.single j v) =
      0 := by
  let proj : (Fin N → E) →L[ℝ] E := ContinuousLinearMap.proj k
  have hfd1 : fderiv ℝ (fun z : Fin N → E ↦ V (z k)) =
      fun z ↦ (fderiv ℝ V (proj z)).comp proj := funext fun z ↦
    ((hV.differentiable (by simp) (proj z)).hasFDerivAt.comp z proj.hasFDerivAt).fderiv
  have hfd2 : fderiv ℝ (fun z ↦ (fderiv ℝ V (proj z)).comp proj) x =
      ((ContinuousLinearMap.compL ℝ (Fin N → E) E ℝ).flip proj).comp
        ((fderiv ℝ (fderiv ℝ V) (proj x)).comp proj) := by
    have hV' : DifferentiableAt ℝ (fderiv ℝ V) (proj x) :=
      ((contDiff_succ_iff_fderiv.mp hV).2.2.differentiable one_ne_zero) (proj x)
    exact ((((ContinuousLinearMap.compL ℝ (Fin N → E) E ℝ).flip proj).hasFDerivAt.comp x
      (hV'.hasFDerivAt.comp x proj.hasFDerivAt))).fderiv
  rw [hfd1, hfd2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, proj, ContinuousLinearMap.proj_apply]
  by_cases hki : k = i
  · subst hki; simp [hij]
  · simp [hki]

private lemma fderiv2_pair_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {W : E × E → ℝ} (hW : ContDiff ℝ 2 W) (k l : Fin N) (x : Fin N → E)
    (w₁ w₂ : Fin N → E) :
    fderiv ℝ (fderiv ℝ (fun z : Fin N → E ↦ W (z k, z l))) x w₁ w₂ =
      fderiv ℝ (fderiv ℝ W) (x k, x l) (w₁ k, w₁ l) (w₂ k, w₂ l) := by
  let P : (Fin N → E) →L[ℝ] E × E :=
    (ContinuousLinearMap.proj k).prod (ContinuousLinearMap.proj l)
  have hfd1 : fderiv ℝ (fun z : Fin N → E ↦ W (z k, z l)) =
      fun z ↦ (fderiv ℝ W (P z)).comp P := funext fun z ↦
    ((hW.differentiable (by simp) (P z)).hasFDerivAt.comp z P.hasFDerivAt).fderiv
  have hfd2 : fderiv ℝ (fun z ↦ (fderiv ℝ W (P z)).comp P) x =
      ((ContinuousLinearMap.compL ℝ (Fin N → E) (E × E) ℝ).flip P).comp
        ((fderiv ℝ (fderiv ℝ W) (P x)).comp P) := by
    have hW' : DifferentiableAt ℝ (fderiv ℝ W) (P x) :=
      ((contDiff_succ_iff_fderiv.mp hW).2.2.differentiable one_ne_zero) (P x)
    exact ((((ContinuousLinearMap.compL ℝ (Fin N → E) (E × E) ℝ).flip P).hasFDerivAt.comp x
      (hW'.hasFDerivAt.comp x P.hasFDerivAt))).fderiv
  rw [hfd1, hfd2]; simp [P]

private lemma fderiv2_meanField_cross_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {V : E → ℝ} (hV : ContDiff ℝ 2 V) {W : E × E → ℝ} (hW : ContDiff ℝ 2 W)
    (hWsym : ∀ a b, W (a, b) = W (b, a)) {K_W : ℝ}
    (hKW_cross : ∀ a b u v : E,
      ‖fderiv ℝ (fderiv ℝ W) (a, b) (u, 0) (0, v)‖ ≤ K_W * ‖u‖ * ‖v‖)
    (x : Fin N → E) {i j : Fin N} (hij : i ≠ j) (u v : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z : Fin N → E ↦
        ∑ k, V (z k) + (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (z k, z l))) x
      (Pi.single i u) (Pi.single j v)‖ ≤ (K_W / (N : ℝ)) * ‖u‖ * ‖v‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  let F₁ : (Fin N → E) → ℝ := fun z ↦ ∑ k, V (z k)
  let F₂ : (Fin N → E) → ℝ := fun z ↦ ∑ k, ∑ l, W (z k, z l)
  have hF₁ : ContDiff ℝ 2 F₁ :=
    ContDiff.sum fun k _ ↦ hV.comp (contDiff_apply ℝ (fun _ ↦ E) k)
  have hF₂ : ContDiff ℝ 2 F₂ := ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
    hW.comp ((contDiff_apply ℝ (fun _ ↦ E) k).prodMk (contDiff_apply ℝ (fun _ ↦ E) l))
  have hfd_add : fderiv ℝ (fun z ↦ F₁ z + (1 / (2 * (N : ℝ))) * F₂ z) =
      fun z ↦ fderiv ℝ F₁ z + (1 / (2 * (N : ℝ))) • fderiv ℝ F₂ z := funext fun z ↦
    ((hF₁.differentiable (by simp) z).hasFDerivAt.add
      (((hF₂.differentiable (by simp) z).hasFDerivAt).const_mul (1 / (2 * (N : ℝ))))).fderiv
  have hfd2_add : fderiv ℝ (fderiv ℝ (fun z ↦ F₁ z + (1 / (2 * (N : ℝ))) * F₂ z)) x =
      fderiv ℝ (fderiv ℝ F₁) x +
        (1 / (2 * (N : ℝ))) • fderiv ℝ (fderiv ℝ F₂) x := by
    rw [hfd_add]
    exact ((((contDiff_succ_iff_fderiv.mp hF₁).2.2.differentiable one_ne_zero) x).hasFDerivAt.add
      ((((contDiff_succ_iff_fderiv.mp hF₂).2.2.differentiable
        one_ne_zero) x).hasFDerivAt.const_smul (1 / (2 * (N : ℝ))))).fderiv
  have hfd2_F₁ : fderiv ℝ (fderiv ℝ F₁) x (Pi.single i u) (Pi.single j v) = 0 := by
    have h1 : fderiv ℝ F₁ = fun z ↦ ∑ k : Fin N, fderiv ℝ (fun w ↦ V (w k)) z :=
      funext fun z ↦ (HasFDerivAt.fun_sum fun k _ ↦
        ((hV.comp (contDiff_apply ℝ (fun _ ↦ E) k)).differentiable
          (by simp) z).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fderiv ℝ F₁) x =
        ∑ k : Fin N, fderiv ℝ (fderiv ℝ (fun w ↦ V (w k))) x := by
      rw [h1]
      exact (HasFDerivAt.fun_sum fun k _ ↦ (((contDiff_succ_iff_fderiv.mp
        (hV.comp (contDiff_apply ℝ (fun _ ↦ E) k))).2.2.differentiable
          one_ne_zero) x).hasFDerivAt).fderiv
    rw [h2]; simp [fderiv2_eval_coord_zero_of_ne hV hij]
  have hfd2_F₂ : fderiv ℝ (fderiv ℝ F₂) x (Pi.single i u) (Pi.single j v) =
      2 * fderiv ℝ (fderiv ℝ W) (x i, x j) (u, 0) (0, v) := by
    have h1 : fderiv ℝ F₂ = fun z ↦
        ∑ k : Fin N, ∑ l : Fin N, fderiv ℝ (fun w ↦ W (w k, w l)) z := funext fun z ↦
      (HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun l _ ↦
        ((hW.comp ((contDiff_apply ℝ (fun _ ↦ E) k).prodMk
          (contDiff_apply ℝ (fun _ ↦ E) l))).differentiable (by simp) z).hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fderiv ℝ F₂) x =
        ∑ k : Fin N, ∑ l : Fin N, fderiv ℝ (fderiv ℝ (fun w ↦ W (w k, w l))) x := by
      rw [h1]
      exact (HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun l _ ↦
        (((contDiff_succ_iff_fderiv.mp (hW.comp ((contDiff_apply ℝ (fun _ ↦ E) k).prodMk
          (contDiff_apply ℝ (fun _ ↦ E) l)))).2.2.differentiable
            one_ne_zero) x).hasFDerivAt).fderiv
    rw [h2]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hterm (k l : Fin N) :
        fderiv ℝ (fderiv ℝ (fun w ↦ W (w k, w l))) x (Pi.single i u) (Pi.single j v) =
          if k = i ∧ l = j then fderiv ℝ (fderiv ℝ W) (x i, x j) (u, 0) (0, v)
          else if k = j ∧ l = i then fderiv ℝ (fderiv ℝ W) (x i, x j) (u, 0) (0, v)
          else 0 := by
      by_cases hkj : k = j
      · by_cases hli : l = i
        · have hswap : (fun z : Fin N → E ↦ W (z k, z l)) = fun z ↦ W (z l, z k) :=
            funext fun z ↦ hWsym _ _
          rw [hswap, fderiv2_pair_apply hW l k x (Pi.single i u) (Pi.single j v), hkj, hli]
          simp [hij, hij.symm]
        · rw [fderiv2_pair_apply hW k l x (Pi.single i u) (Pi.single j v), hkj]
          simp [hij.symm, hli, Prod.mk_zero_zero]
      · rw [fderiv2_pair_apply hW k l x (Pi.single i u) (Pi.single j v)]
        by_cases hki : k = i <;> by_cases hlj : l = j
        · simp [hki, hlj, hij, hij.symm]
        · simp [hki, hlj, hij, Prod.mk_zero_zero]
        · simp [hkj, hki, hlj, hij.symm, Prod.mk_zero_zero]
        · simp [hkj, hki, hlj, Prod.mk_zero_zero]
    simp_rw [hterm]
    rw [Finset.sum_eq_add i j hij (fun k _ hk ↦ by simp [hk.1, hk.2])
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj, hij])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single i (fun l _ hli ↦ by simp [hli, hij.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [hij, hij.symm, two_mul]
  rw [hfd2_add]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, hfd2_F₁, zero_add, hfd2_F₂,
    smul_eq_mul]
  rw [show (1 / (2 * (N : ℝ))) * (2 * fderiv ℝ (fderiv ℝ W) (x i, x j) (u, 0) (0, v)) =
        (N : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ W) (x i, x j) (u, 0) (0, v) by
      field_simp [hN_pos.ne'],
    norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  exact (mul_le_mul_of_nonneg_left (hKW_cross (x i) (x j) u v)
    (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)

/-- **Explicit-margin Otto–Reznikoff global LSI for mean-field Gibbs measures**: given a
sigma-finite nonzero reference measure `μ` on a finite-dimensional real inner product space `E`,
`C²` potentials `V : E → ℝ` and symmetric `W : E × E → ℝ` with cross-Hessian bound
`K_W ≥ 0`, if every single-site conditional Gibbs measure satisfies
`LogSobolevInequality lam₀⁻¹` (`0 < lam₀`) and
`c + |β| * (((N : ℝ) - 1) / N) * K_W ≤ lam₀` (`0 < c`), then the `N`-particle mean-field
Gibbs measure on `PiLp 2 (fun _ : Fin N ↦ E)` satisfies `LogSobolevInequality c⁻¹`. -/
theorem logSobolevInequality_meanField_piLp_of_ottoReznikoff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] [NeZero μ]
    (β : ℝ) {V : E → ℝ} (hV : ContDiff ℝ 2 V) {W : E × E → ℝ} (hW : ContDiff ℝ 2 W)
    (hWsym : ∀ a b, W (a, b) = W (b, a)) {K_W : ℝ} (hKW : 0 ≤ K_W)
    (hKW_cross : ∀ a b u v : E,
      ‖fderiv ℝ (fderiv ℝ W) (a, b) (u, 0) (0, v)‖ ≤ K_W * ‖u‖ * ‖v‖)
    (N : ℕ)
    (hH_int : Integrable (fun x : Fin N → E ↦
      Real.exp (-β * (∑ k, V (x k) + (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (x k, x l))))
      (Measure.pi fun _ : Fin N ↦ μ))
    (hcond_int : ∀ (i : Fin N) (x : Fin N → E),
      Integrable (fun y ↦
        Real.exp (-β * (∑ k, V (Function.update x i y k) +
          (1 / (2 * (N : ℝ))) *
            ∑ k, ∑ l, W (Function.update x i y k, Function.update x i y l)))) μ)
    {lam₀ c : ℝ} (hlam₀ : 0 < lam₀) (hc : 0 < c)
    (hcond_LSI : ∀ (i : Fin N) (x : Fin N → E),
      (condGibbs (fun _ : Fin N ↦ μ) β
        (fun z ↦ ∑ k, V (z k) + (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (z k, z l))
        i x).LogSobolevInequality lam₀⁻¹)
    (hmargin : c + |β| * (((N : ℝ) - 1) / (N : ℝ)) * K_W ≤ lam₀) :
    (((Measure.pi fun _ : Fin N ↦ μ).tilted (fun x ↦
        -β * (∑ k, V (x k) + (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (x k, x l)))).map
      (WithLp.toLp 2)).LogSobolevInequality c⁻¹ := by
  let κ : Fin N → Fin N → ℝ := fun _ _ ↦ K_W / (N : ℝ)
  have hA : c • (1 : Matrix (Fin N) (Fin N) ℝ) ≤
      Matrix.ottoReznikoff |β| (fun _ ↦ lam₀) κ := by
    refine Matrix.smul_one_le_ottoReznikoff_of_rowSum_le (fun _ _ ↦ rfl) fun i ↦ ?_
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
    have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos i)), Nat.cast_one]
    have hsum : ∑ j ∈ Finset.univ.erase i, |(|β|) * κ i j| =
        |β| * (((N : ℝ) - 1) / (N : ℝ)) * K_W := by
      dsimp only [κ]
      rw [Finset.sum_const, nsmul_eq_mul, hcard,
        abs_of_nonneg (mul_nonneg (abs_nonneg β) (div_nonneg hKW hN_pos.le))]
      field_simp [hN_pos.ne']
    rw [hsum]; exact hmargin
  exact logSobolevInequality_tilted_piLp_of_ottoReznikoff (fun _ ↦ μ) β
    (contDiff_meanFieldHamiltonian hV hW) hH_int hcond_int
    (fun _ _ ↦ div_nonneg hKW (Nat.cast_nonneg N)) (fun _ _ ↦ rfl)
    (fun x _ _ hij u v ↦ fderiv2_meanField_cross_le hV hW hWsym hKW_cross x hij u v)
    (fun _ ↦ hlam₀) hcond_LSI hc hA

private lemma continuous_update_coord {E : Type*} [TopologicalSpace E] {N : ℕ}
    (x : Fin N → E) (i : Fin N) : Continuous (fun y : E ↦ Function.update x i y) :=
  continuous_pi fun k ↦ by
    by_cases hk : k = i
    · subst hk; exact continuous_id.congr fun y ↦ (Function.update_self k y x).symm
    · exact continuous_const.congr fun y ↦ (Function.update_of_ne hk y x).symm

private lemma abs_meanField_pair_le {E : Type*} {N : ℕ} {W : E × E → ℝ} {M_W : ℝ}
    (hMW : 0 ≤ M_W) (hW_bdd : ∀ y z, |W (y, z)| ≤ M_W) (x : Fin N → E) :
    |(1 / (2 * (N : ℝ))) * ∑ k : Fin N, ∑ l : Fin N, W (x k, x l)| ≤ (N : ℝ) * M_W := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hWsum : |∑ k : Fin N, ∑ l : Fin N, W (x k, x l)| ≤ (N : ℝ) ^ 2 * M_W := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k : Fin N, |∑ l : Fin N, W (x k, x l)|
          ≤ ∑ k : Fin N, ∑ l : Fin N, |W (x k, x l)| :=
            Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin N, ∑ _l : Fin N, M_W := Finset.sum_le_sum fun k _ ↦
            (Finset.sum_le_sum fun l _ ↦ hW_bdd (x k) (x l) :
              ∑ l : Fin N, |W (x k, x l)| ≤ ∑ _l : Fin N, M_W)
        _ = (N : ℝ) ^ 2 * M_W := by simp [sq]; ring
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)))]
    calc (1 / (2 * (N : ℝ))) * |∑ k : Fin N, ∑ l : Fin N, W (x k, x l)|
        ≤ (1 / (2 * (N : ℝ))) * ((N : ℝ) ^ 2 * M_W) :=
          mul_le_mul_of_nonneg_left hWsum (by positivity)
      _ = ((N : ℝ) / 2) * M_W := by field_simp [hN_pos.ne']
      _ ≤ (N : ℝ) * M_W := by nlinarith

private lemma lsi_tilted_piLp_finZero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ] [NeZero μ]
    (f : (Fin 0 → E) → ℝ)
    (hf_int : Integrable (fun x ↦ Real.exp (f x)) (Measure.pi fun _ : Fin 0 ↦ μ)) (C : ℝ) :
    (((Measure.pi fun _ : Fin 0 ↦ μ).tilted f).map (WithLp.toLp 2)).LogSobolevInequality C := by
  let μ0 : Measure (Fin 0 → E) := (Measure.pi fun _ : Fin 0 ↦ μ).tilted f
  have : NeZero (Measure.pi fun _ : Fin 0 ↦ μ) := neZero_measurePi_global _
  have : IsProbabilityMeasure μ0 := isProbabilityMeasure_tilted hf_int
  have htoLp_ae : AEMeasurable (WithLp.toLp 2 : (Fin 0 → E) → PiLp 2 fun _ ↦ E) μ0 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 0 ↦ E)).symm.continuous.measurable.aemeasurable
  have : IsProbabilityMeasure (μ0.map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff htoLp_ae).mpr inferInstance
  exact logSobolevInequality_of_subsingleton _ C

/-- **Uniform-in-`N` Otto–Reznikoff global LSI for high-temperature mean-field Gibbs measures**:
if a probability measure `μ` satisfies `LogSobolevInequality C₀` (`0 < C₀`), `V` and symmetric
`W` are bounded `C²` potentials with bounded cross-Hessian `K_W`, then there exists `β₀ > 0`
such that for every `β ∈ Ioo 0 β₀` there is a dimension-independent constant `C > 0` for which
every `N`-particle mean-field Gibbs measure satisfies `LogSobolevInequality C`. -/
theorem logSobolevInequality_meanField_highTemp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C₀ : ℝ}
    (hLSI : μ.LogSobolevInequality C₀) (hC₀ : 0 < C₀)
    {V : E → ℝ} (hV : ContDiff ℝ 2 V) {M_V : ℝ} (hMV : 0 ≤ M_V)
    (hV_bdd : ∀ y, |V y| ≤ M_V)
    {W : E × E → ℝ} (hW : ContDiff ℝ 2 W) (hWsym : ∀ a b, W (a, b) = W (b, a))
    {M_W K_W : ℝ} (hMW : 0 ≤ M_W) (hKW : 0 ≤ K_W)
    (hW_bdd : ∀ y z, |W (y, z)| ≤ M_W)
    (hKW_cross : ∀ a b u v : E,
      ‖fderiv ℝ (fderiv ℝ W) (a, b) (u, 0) (0, v)‖ ≤ K_W * ‖u‖ * ‖v‖) :
    ∃ β₀ > 0, ∀ β ∈ Ioo 0 β₀, ∃ C > 0, ∀ N : ℕ,
      (((Measure.pi fun _ : Fin N ↦ μ).tilted (fun x ↦
          -β * (∑ k, V (x k) + (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (x k, x l)))).map
        (WithLp.toLp 2)).LogSobolevInequality C := by
  obtain ⟨β₀, hβ₀, hdom⟩ :=
    uniform_diagonalDominance_highTemp (inv_pos.mpr hC₀) hMV hMW hKW
  refine ⟨β₀, hβ₀, fun β hβ ↦ ?_⟩
  obtain ⟨c, hc, hmargin⟩ := hdom β hβ
  refine ⟨c⁻¹, inv_pos.mpr hc, fun N ↦ ?_⟩
  let H : (Fin N → E) → ℝ := fun x ↦
    ∑ k, V (x k) + (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, W (x k, x l)
  have hH_cont : Continuous H := (contDiff_meanFieldHamiltonian hV hW).continuous
  have hH_bdd (x : Fin N → E) : |H x| ≤ (N : ℝ) * M_V + (N : ℝ) * M_W :=
    (abs_add_le _ _).trans <| add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun k _ ↦ hV_bdd (x k)).trans_eq (by simp))
      (abs_meanField_pair_le hMW hW_bdd x)
  have hH_int : Integrable (fun x : Fin N → E ↦ Real.exp (-β * H x))
      (Measure.pi fun _ : Fin N ↦ μ) :=
    Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul hH_cont)).aestronglyMeasurable
      (Real.exp (β * ((N : ℝ) * M_V + (N : ℝ) * M_W))) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hH_bdd x)).1, hβ.1]))
  have hcond_int (i : Fin N) (x : Fin N → E) :
      Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) μ :=
    Integrable.of_bound (Real.continuous_exp.comp
      (continuous_const.mul (hH_cont.comp (continuous_update_coord x i)))).aestronglyMeasurable
      (Real.exp (β * ((N : ℝ) * M_V + (N : ℝ) * M_W))) (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr
          (by nlinarith [(abs_le.mp (hH_bdd (Function.update x i y))).1, hβ.1]))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact lsi_tilted_piLp_finZero μ (fun x ↦ -β * H x) hH_int c⁻¹
  · let lam₀ : ℝ := Real.exp (-2 * β * (M_V + M_W)) * C₀⁻¹
    have hlam₀ : 0 < lam₀ := by positivity
    have hlam₀_inv : lam₀⁻¹ = Real.exp (2 * β * (M_V + M_W)) * C₀ := by
      dsimp [lam₀]; rw [mul_inv, inv_inv, ← Real.exp_neg]; congr 2; ring
    have hcond_LSI (i : Fin N) (x : Fin N → E) :
        (condGibbs (fun _ : Fin N ↦ μ) β H i x).LogSobolevInequality lam₀⁻¹ := by
      rw [condGibbs_def, hlam₀_inv]
      exact hLSI.tilted_meanField_update hC₀.le hMW hβ.1.le hV.continuous.aestronglyMeasurable
        (fun z ↦
          (hW.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (hW.continuous.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
        hWsym hV_bdd hW_bdd x i
    have hm : c + |β| * (((N : ℝ) - 1) / (N : ℝ)) * K_W ≤ lam₀ := by
      rw [abs_of_pos hβ.1]; linarith [hmargin N hN]
    exact logSobolevInequality_meanField_piLp_of_ottoReznikoff μ β hV hW hWsym hKW hKW_cross N
      hH_int hcond_int hlam₀ hc hcond_LSI hm

/-- **Uniform-in-`N` Otto–Reznikoff global LSI for weak-interaction mean-field Gibbs measures**:
for any sigma-finite nonzero reference measure `μ` on a finite-dimensional real inner product space
`E` (including Lebesgue `volume` or any probability measure), any `C²` single-site potential `V`
whose tilted measure `μ.tilted (-V)` satisfies `LogSobolevInequality C₀` (`0 < C₀`), and any
bounded symmetric `C²` pair interaction `W` with cross-Hessian bound `K_W`, there exists
`ε₀ > 0` such that for every `ε ∈ Ioo 0 ε₀` there is a dimension-independent constant
`C > 0` for which every `N`-particle Gibbs measure of
`H_ε x = ∑ k, V (x k) + (ε / (2 * N)) * ∑ k, ∑ l, W (x k, x l)` satisfies
`LogSobolevInequality C`. -/
theorem logSobolevInequality_meanField_weakInteraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [SigmaFinite μ] [NeZero μ]
    {V : E → ℝ} (hV : ContDiff ℝ 2 V) (hexpV : Integrable (fun y ↦ Real.exp (-V y)) μ)
    {C₀ : ℝ} (hLSI : (μ.tilted (fun y ↦ -V y)).LogSobolevInequality C₀) (hC₀ : 0 < C₀)
    {W : E × E → ℝ} (hW : ContDiff ℝ 2 W) (hWsym : ∀ a b, W (a, b) = W (b, a))
    {M_W K_W : ℝ} (hMW : 0 ≤ M_W) (hKW : 0 ≤ K_W)
    (hW_bdd : ∀ y z, |W (y, z)| ≤ M_W)
    (hKW_cross : ∀ a b u v : E,
      ‖fderiv ℝ (fderiv ℝ W) (a, b) (u, 0) (0, v)‖ ≤ K_W * ‖u‖ * ‖v‖) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ C > 0, ∀ N : ℕ,
      (((Measure.pi fun _ : Fin N ↦ μ).tilted (fun x ↦
          -(∑ k, V (x k) + (ε / (2 * (N : ℝ))) * ∑ k, ∑ l, W (x k, x l)))).map
        (WithLp.toLp 2)).LogSobolevInequality C := by
  obtain ⟨ε₀, hε₀, hdom⟩ :=
    uniform_diagonalDominance_weakInteraction (inv_pos.mpr hC₀) hMW hKW
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨c, hc, hmargin⟩ := hdom ε hε
  refine ⟨c⁻¹, inv_pos.mpr hc, fun N ↦ ?_⟩
  let Wε : E × E → ℝ := fun p ↦ ε * W p
  have hWε : ContDiff ℝ 2 Wε := contDiff_const.mul hW
  have hWε_sym : ∀ a b, Wε (a, b) = Wε (b, a) := fun a b ↦ by simp [Wε, hWsym a b]
  have hWε_bdd (y z : E) : |Wε (y, z)| ≤ ε * M_W := by
    dsimp [Wε]; rw [abs_mul, abs_of_pos hε.1]
    exact mul_le_mul_of_nonneg_left (hW_bdd y z) hε.1.le
  have hWε_cross (a b u v : E) :
      ‖fderiv ℝ (fderiv ℝ Wε) (a, b) (u, 0) (0, v)‖ ≤
        (ε * K_W) * ‖u‖ * ‖v‖ := by
    have hfd1 : fderiv ℝ Wε = fun p ↦ ε • fderiv ℝ W p := funext fun p ↦
      ((hW.differentiable (by simp) p).hasFDerivAt.const_mul ε).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ Wε) (a, b) = ε • fderiv ℝ (fderiv ℝ W) (a, b) := by
      rw [hfd1]
      exact ((((contDiff_succ_iff_fderiv.mp hW).2.2.differentiable one_ne_zero)
        (a, b)).hasFDerivAt.const_smul ε).fderiv
    rw [hfd2]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hε.1.le]
    exact (mul_le_mul_of_nonneg_left (hKW_cross a b u v) hε.1.le).trans_eq (by ring)
  let H : (Fin N → E) → ℝ := fun x ↦
    ∑ k, V (x k) + (1 / (2 * (N : ℝ))) * ∑ k, ∑ l, Wε (x k, x l)
  have hH_eq : (fun x : Fin N → E ↦
      -(∑ k, V (x k) + (ε / (2 * (N : ℝ))) * ∑ k, ∑ l, W (x k, x l))) =
      fun x ↦ -(1 : ℝ) * H x := by
    ext x; dsimp [H, Wε]; simp_rw [← Finset.mul_sum]; ring
  rw [hH_eq]
  have hW_pair_bdd (x : Fin N → E) :
      |(1 / (2 * (N : ℝ))) * ∑ k : Fin N, ∑ l : Fin N, Wε (x k, x l)| ≤
        (N : ℝ) * (ε * M_W) :=
    abs_meanField_pair_le (mul_nonneg hε.1.le hMW) hWε_bdd x
  have hH_cont : Continuous H := (contDiff_meanFieldHamiltonian hV hWε).continuous
  have hH_int : Integrable (fun x : Fin N → E ↦ Real.exp (-(1 : ℝ) * H x))
      (Measure.pi fun _ : Fin N ↦ μ) :=
    ((Integrable.fintype_prod fun _ : Fin N ↦ hexpV).const_mul
      (Real.exp ((N : ℝ) * (ε * M_W)))).mono'
      (Real.continuous_exp.comp (continuous_const.mul hH_cont)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
        exact Real.exp_le_exp.mpr <| by
          have h1 := (abs_le.mp (hW_pair_bdd x)).1
          dsimp [H]; rw [Finset.sum_neg_distrib]; linarith)
  have hcond_int (i : Fin N) (x : Fin N → E) :
      Integrable (fun y ↦ Real.exp (-(1 : ℝ) * H (Function.update x i y))) μ := by
    let C_rem : ℝ := ∑ k ∈ Finset.univ.erase i, (-V (x k))
    refine (hexpV.const_mul (Real.exp (C_rem + (N : ℝ) * (ε * M_W)))).mono'
      (Real.continuous_exp.comp
        (continuous_const.mul (hH_cont.comp (continuous_update_coord x i)))).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := (abs_le.mp (hW_pair_bdd (Function.update x i y))).1
        have hVsum : ∑ k : Fin N, V (Function.update x i y k) =
            V y + ∑ k ∈ Finset.univ.erase i, V (x k) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
          exact congrArg (V y + ·) <| Finset.sum_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        dsimp [H, C_rem]; rw [hVsum, Finset.sum_neg_distrib]; linarith)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact lsi_tilted_piLp_finZero μ (fun x ↦ -(1 : ℝ) * H x) hH_int c⁻¹
  · let lam₀ : ℝ := Real.exp (-2 * ε * M_W) * C₀⁻¹
    have hlam₀ : 0 < lam₀ := by positivity
    have hlam₀_inv : lam₀⁻¹ = Real.exp (2 * ε * M_W) * C₀ := by
      dsimp [lam₀]; rw [mul_inv, inv_inv, ← Real.exp_neg]; congr 2; ring
    have hcond_LSI (i : Fin N) (x : Fin N → E) :
        (condGibbs (fun _ : Fin N ↦ μ) 1 H i x).LogSobolevInequality lam₀⁻¹ := by
      rw [condGibbs_def, hlam₀_inv]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      let U : E → ℝ := fun y ↦
        -ε * ((1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W (y, x j) +
          (1 / (2 * (N : ℝ))) * W (y, y))
      have htilt_eq :
          μ.tilted (fun y ↦ -(1 : ℝ) * H (Function.update x i y)) =
            (μ.tilted (fun y ↦ -V y)).tilted U := by
        have hstep :=
          tilted_meanFieldHamiltonian_update μ V (fun a b ↦ Wε (a, b)) hWε_sym (-1) x i
        have hsum_eq : (fun y ↦ (-1 : ℝ) * (V y + (1 / (N : ℝ)) *
              ∑ j ∈ Finset.univ.erase i, Wε (y, x j) + (1 / (2 * (N : ℝ))) * Wε (y, y))) =
            (fun y ↦ -V y) + U := by
          ext y; simp only [Pi.add_apply, U, Wε, ← Finset.mul_sum]; ring
        change μ.tilted (fun y ↦ (-1 : ℝ) * (∑ k, V (Function.update x i y k) +
            (1 / (2 * (N : ℝ))) *
              ∑ k, ∑ l, Wε (Function.update x i y k, Function.update x i y l))) = _
        rw [hstep, hsum_eq, ← tilted_tilted hexpV U]
      rw [htilt_eq]
      let μV := μ.tilted (fun y ↦ -V y)
      have : IsProbabilityMeasure μV := isProbabilityMeasure_tilted hexpV
      have hUm : AEStronglyMeasurable U μV := by
        have hsum_cont : Continuous (fun y : E ↦ ∑ j ∈ Finset.univ.erase i, W (y, x j)) :=
          continuous_finsetSum _ fun j _ ↦
            hW.continuous.comp (continuous_id.prodMk continuous_const)
        exact (continuous_const.mul ((continuous_const.mul hsum_cont).add
          (continuous_const.mul (hW.continuous.comp
            (continuous_id.prodMk continuous_id))))).aestronglyMeasurable
      have hU_bdd : ∀ᵐ y ∂μV, U y ∈ Icc (-(ε * M_W)) (ε * M_W) := .of_forall fun y ↦
        abs_le.mp <| by
          dsimp [U]; rw [abs_mul, abs_neg, abs_of_pos hε.1]
          refine mul_le_mul_of_nonneg_left ?_ hε.1.le
          have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
              Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos i)), Nat.cast_one]
          have h1 : |(1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, W (y, x j)| ≤
              ((N : ℝ) - 1) / (N : ℝ) * M_W := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
            exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum fun j _ ↦ hW_bdd y (x j)).trans_eq
                (by rw [Finset.sum_const, nsmul_eq_mul, hcard])) (by positivity)).trans_eq (by ring)
          have h2 : |(1 / (2 * (N : ℝ))) * W (y, y)| ≤ (1 / (2 * (N : ℝ))) * M_W := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)))]
            exact mul_le_mul_of_nonneg_left (hW_bdd y y) (by positivity)
          have hsum_le : ((N : ℝ) - 1) / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤ 1 := by
            rw [div_add_div _ _ hN_pos.ne' (by positivity), div_le_one (by positivity)]; nlinarith
          exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (by nlinarith))
      have hres := hLSI.tilted hC₀.le hUm hU_bdd
      rwa [show ε * M_W - -(ε * M_W) = 2 * ε * M_W by ring] at hres
    have hm : c + |(1 : ℝ)| * (((N : ℝ) - 1) / (N : ℝ)) * (ε * K_W) ≤ lam₀ := by
      rw [abs_one, one_mul]; linarith [hmargin N hN]
    exact logSobolevInequality_meanField_piLp_of_ottoReznikoff μ 1 hV hWε hWε_sym
      (mul_nonneg hε.1.le hKW) hWε_cross N hH_int hcond_int hlam₀ hc hcond_LSI hm

end MeanFieldSpecializations

end MeasureTheory.Measure
