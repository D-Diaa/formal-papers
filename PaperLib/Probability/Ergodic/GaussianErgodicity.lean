module

public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Stationarity and Maruyama's Ergodicity Theorem for Gaussian Vector Sequences

Stationarity, Maruyama's ergodicity theorem, 1-indexed Cesàro strong laws, and second/fourth
moment laws of large numbers for discrete-time centered Gaussian vector sequences
`Y : ℕ → Ω → (ι → ℝ)` with lag-covariance matrices `Γ : ℤ → Matrix ι ι ℝ`:

1. **Finite-Dimensional Gaussian Laws and Strict Stationarity**:
   * `ProbabilityTheory.hasLaw_toLp_of_gaussian_cov` identifies the pushforward law of any
     finite tuple `ω ↦ WithLp.toLp 2 (fun p : κ × ι ↦ Y (idx p.1) ω p.2)` as
     `multivariateGaussian 0 S` with `S.PosSemidef`.
   * `ProbabilityTheory.isStationaryProcess_of_gaussian_cov` derives strict stationarity
     (`ProbabilityTheory.IsStationaryProcess`) from joint Gaussianity, zero means, and
     shift-invariant lag covariances.
2. **Maruyama's Ergodicity Theorem and Moment Strong Laws**:
   * `ProbabilityTheory.isErgodicProcess_of_gaussian_cov_tendsto_zero` establishes Maruyama's
     theorem: if `Γ (k : ℤ) i j → 0` as `k → ∞` for all `i, j`, then `Y` is ergodic
     (`ProbabilityTheory.IsErgodicProcess`).
   * `ProbabilityTheory.isErgodicProcess_real_of_gaussian_cov_tendsto_zero`,
     `ProbabilityTheory.IsErgodicProcess.ae_tendsto_inv_mul_sum_Icc_integral`,
     `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_sq_of_gaussian_cov_tendsto_zero`, and
     `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_pow_four_of_gaussian_cov_tendsto_zero` yield
     almost-sure convergence of 1-indexed time averages of squares and fourth powers.
3. **Sharpness Counterexample**:
   * `ProbabilityTheory.exists_nontrivial_not_isErgodicProcess_gaussian_const` exhibits a
     constant-path stationary centered Gaussian sequence on `(ℝ, gaussianReal 0 1)` with unit
     covariance (`Γ k = 1 ⊬ 0`) that fails to be ergodic.

## Main declarations

* `ProbabilityTheory.hasLaw_toLp_of_gaussian_cov`
* `ProbabilityTheory.isStationaryProcess_of_gaussian_cov`
* `ProbabilityTheory.isErgodicProcess_of_gaussian_cov_tendsto_zero`
* `ProbabilityTheory.isErgodicProcess_real_of_gaussian_cov_tendsto_zero`
* `ProbabilityTheory.IsErgodicProcess.ae_tendsto_inv_mul_sum_Icc_integral`
* `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_sq_of_gaussian_cov_tendsto_zero`
* `ProbabilityTheory.ae_tendsto_inv_mul_sum_Icc_pow_four_of_gaussian_cov_tendsto_zero`
* `ProbabilityTheory.exists_nontrivial_not_isErgodicProcess_gaussian_const`
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology symmDiff

namespace ProbabilityTheory

/-! ### 1. Finite-Dimensional Tuple Laws and Strict Stationarity -/

section StationaryGaussianSeq

private def liftFinUnit (k : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin k → (Unit → ℝ)) where
  toFun v t _ := v t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun t ↦ continuous_pi fun _ ↦ continuous_apply t

private lemma isProbabilityMeasure_of_gaussian_seq {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P) :
    IsProbabilityMeasure P :=
  (hG 0 Fin.elim0).isProbabilityMeasure

private lemma aemeasurable_gaussian_seq_coord {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (n : ℕ) : AEMeasurable (Y n) P :=
  (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable (hG 1 (fun _ ↦ n)).aemeasurable

private lemma cov_symm_gaussian_seq {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ}
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (h : ℤ) (i j : ι) : Γ (-h) j i = Γ h i j := by
  by_cases hh : 0 ≤ h
  · let m : ℕ := h.natAbs
    have hm : (m : ℤ) = h := Int.natAbs_of_nonneg hh
    have h1 := hcov 0 m j i
    have h2 := hcov m 0 i j
    simp only [Nat.cast_zero, zero_sub, sub_zero, hm] at h1 h2
    rw [← h1, ← h2]
    congr 1; ext ω; ring
  · let n : ℕ := h.natAbs
    have hn : -(n : ℤ) = h := by omega
    have hneg : -h = (n : ℤ) := by omega
    have h1 := hcov n 0 j i
    have h2 := hcov 0 n i j
    simp only [Nat.cast_zero, sub_zero, zero_sub, hn] at h1 h2
    rw [hneg, ← h1, ← h2]
    congr 1; ext ω; ring

private lemma isGaussian_eq_multivariateGaussian_of_mean_zero {α : Type*} [Fintype α]
    [DecidableEq α] {μ : Measure (EuclideanSpace ℝ α)} [IsGaussian μ]
    (hmean : ∫ x, x ∂μ = 0) :
    μ = multivariateGaussian 0 (TauCeti.covMatrix μ) ∧ (TauCeti.covMatrix μ).PosSemidef := by
  have hS : (TauCeti.covMatrix μ).PosSemidef :=
    TauCeti.posSemidef_covMatrix μ IsGaussian.memLp_two_id
  refine ⟨IsGaussian.ext ?_ ?_, hS⟩
  · change ∫ x, x ∂μ = ∫ x, x ∂multivariateGaussian 0 (TauCeti.covMatrix μ)
    rw [integral_id_multivariateGaussian, hmean]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun α ℝ).toBasis fun p q ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    have hcoord (r : α) :
        (fun z : EuclideanSpace ℝ α ↦ ⟪(EuclideanSpace.basisFun α ℝ).toBasis r, z⟫) =
          fun z ↦ z r := by
      ext z; exact EuclideanSpace.basisFun_inner α ℝ z r
    have hbp : ((EuclideanSpace.basisFun α ℝ).toBasis p).ofLp = Pi.single p 1 := by
      ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]
    have hbq : ((EuclideanSpace.basisFun α ℝ).toBasis q).ofLp = Pi.single q 1 := by
      ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]
    rw [hcoord p, hcoord q, ← TauCeti.covMatrix_apply, hbp, hbq]
    simp [Matrix.mulVec_single]

/-- **Finite-dimensional Euclidean Gaussian law of tuple blocks**: for a centered Gaussian vector
sequence `Y : ℕ → Ω → (ι → ℝ)` with lag covariance `Γ`, any `κ`-indexed tuple
`ω ↦ WithLp.toLp 2 (fun p : κ × ι ↦ Y (idx p.1) ω p.2)` has Gaussian law
`multivariateGaussian 0 S`, where `S p q = Γ (idx p.1 - idx q.1) p.2 q.2` is positive
semidefinite. -/
theorem hasLaw_toLp_of_gaussian_cov {ι Ω κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)}
    {Γ : ℤ → Matrix ι ι ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (idx : κ → ℕ) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun p : κ × ι ↦ Y (idx p.1) ω p.2)) P ∧
      P.map (fun ω ↦ WithLp.toLp 2 (fun p : κ × ι ↦ Y (idx p.1) ω p.2)) =
        multivariateGaussian 0
          (Matrix.of fun (p q : κ × ι) ↦ Γ ((idx p.1 : ℤ) - idx q.1) p.2 q.2) ∧
      (Matrix.of fun (p q : κ × ι) ↦ Γ ((idx p.1 : ℤ) - idx q.1) p.2 q.2).PosSemidef := by
  have := isProbabilityMeasure_of_gaussian_seq hG
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let L : (Fin (Fintype.card κ) → (ι → ℝ)) →L[ℝ] EuclideanSpace ℝ (κ × ι) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun p : κ × ι ↦ v (e p.1) p.2)
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl
      cont := (EuclideanSpace.equiv (κ × ι) ℝ).symm.continuous.comp
        (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply (e p.1))) }
  have hcomp : L ∘ (fun ω (t : Fin (Fintype.card κ)) ↦ Y (idx (e.symm t)) ω) =
      fun ω ↦ WithLp.toLp 2 (fun p : κ × ι ↦ Y (idx p.1) ω p.2) := by
    ext ω p
    change (WithLp.toLp 2 (fun r : κ × ι ↦ Y (idx (e.symm (e r.1))) ω r.2)) p =
      Y (idx p.1) ω p.2
    simp
  have hGauss :
      HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun p : κ × ι ↦ Y (idx p.1) ω p.2)) P := by
    rw [← hcomp]
    exact (hG (Fintype.card κ) (fun t ↦ idx (e.symm t))).map L
  let μ := P.map (fun ω ↦ WithLp.toLp 2 (fun p : κ × ι ↦ Y (idx p.1) ω p.2))
  have hμG : IsGaussian μ := hGauss.isGaussian_map
  have hmean_vec : ∫ x : EuclideanSpace ℝ (κ × ι), x ∂μ = 0 := by
    refine (EuclideanSpace.equiv (κ × ι) ℝ).injective ?_
    ext p
    have hp : (EuclideanSpace.equiv (κ × ι) ℝ (∫ x : EuclideanSpace ℝ (κ × ι), x ∂μ)) p =
        ∫ x, x p ∂μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) p).integral_comp_id_comm (IsGaussian.integrable_id (μ := μ))
        |>.symm
    rw [hp, map_zero, Pi.zero_apply, integral_map hGauss.aemeasurable (by fun_prop)]
    exact hmean (idx p.1) p.2
  have hcov_mat : TauCeti.covMatrix μ =
      Matrix.of (fun (p q : κ × ι) ↦ Γ ((idx p.1 : ℤ) - idx q.1) p.2 q.2) := by
    ext p q
    rw [TauCeti.covMatrix_apply,
      covariance_map_fun (by fun_prop) (by fun_prop) hGauss.aemeasurable]
    have hp_mem : MemLp (fun ω ↦ (WithLp.toLp 2 (fun r : κ × ι ↦ Y (idx r.1) ω r.2)) p) 2 P :=
      hGauss.memLp_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) p)
    have hq_mem : MemLp (fun ω ↦ (WithLp.toLp 2 (fun r : κ × ι ↦ Y (idx r.1) ω r.2)) q) 2 P :=
      hGauss.memLp_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) q)
    rw [covariance_eq_sub hp_mem hq_mem]
    change ∫ ω, Y (idx p.1) ω p.2 * Y (idx q.1) ω q.2 ∂P -
        (∫ ω, Y (idx p.1) ω p.2 ∂P) * (∫ ω, Y (idx q.1) ω q.2 ∂P) = _
    rw [hmean (idx p.1) p.2, hmean (idx q.1) q.2, mul_zero, sub_zero]
    exact hcov (idx p.1) (idx q.1) p.2 q.2
  obtain ⟨hmap_eq, hS⟩ := isGaussian_eq_multivariateGaussian_of_mean_zero hmean_vec
  refine ⟨hGauss, ?_, ?_⟩
  · rwa [hcov_mat] at hmap_eq
  · rwa [hcov_mat] at hS

private lemma blockLaw_shift_eq_prefixLaw_of_gaussian_cov {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    [Finite ι] (n s : ℕ) :
    P.map (fun ω (t : Fin n) ↦ Y (s + t.1) ω) = P.map (fun ω (t : Fin n) ↦ Y t.1 ω) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let ψ : EuclideanSpace ℝ (Fin n × ι) → (Fin n → (ι → ℝ)) := fun x t i ↦ x (t, i)
  have hψ : Measurable ψ := Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (t, i)).continuous.measurable
  have h1 := hasLaw_toLp_of_gaussian_cov hG hmean hcov (fun t : Fin n ↦ s + t.1)
  have h2 := hasLaw_toLp_of_gaussian_cov hG hmean hcov (fun t : Fin n ↦ t.1)
  have hmat :
      (Matrix.of fun (p q : Fin n × ι) ↦
        Γ (((s + p.1.1 : ℕ) : ℤ) - (s + q.1.1 : ℕ)) p.2 q.2) =
        Matrix.of fun (p q : Fin n × ι) ↦ Γ ((p.1.1 : ℤ) - q.1.1) p.2 q.2 := by
    ext p q; simp only [Matrix.of_apply]; congr 1; push_cast; ring
  have hmap_eq : P.map (fun ω ↦ WithLp.toLp 2 (fun p : Fin n × ι ↦ Y (s + p.1.1) ω p.2)) =
      P.map (fun ω ↦ WithLp.toLp 2 (fun p : Fin n × ι ↦ Y p.1.1 ω p.2)) := by
    rw [h1.2.1, h2.2.1, hmat]
  have hcomp1 : ψ ∘ (fun ω ↦ WithLp.toLp 2 (fun p : Fin n × ι ↦ Y (s + p.1.1) ω p.2)) =
      fun ω (t : Fin n) ↦ Y (s + t.1) ω := rfl
  have hcomp2 : ψ ∘ (fun ω ↦ WithLp.toLp 2 (fun p : Fin n × ι ↦ Y p.1.1 ω p.2)) =
      fun ω (t : Fin n) ↦ Y t.1 ω := rfl
  rw [← hcomp1, ← hcomp2,
    ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable h1.1.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable h2.1.aemeasurable, hmap_eq]

/-- **Strict stationarity of a centered Gaussian vector sequence with shift-invariant lag
covariances**: if every finite tuple `(Y (idx t))` is jointly Gaussian under `P`, every coordinate
has mean `0`, and `∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j`, then `Y` is a strictly
stationary process (`ProbabilityTheory.IsStationaryProcess`). -/
theorem isStationaryProcess_of_gaussian_cov {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j) :
    IsStationaryProcess Y P := by
  have := isProbabilityMeasure_of_gaussian_seq hG
  have hae : ∀ n, AEMeasurable (Y n) P := aemeasurable_gaussian_seq_coord hG
  have hpath_ae : AEMeasurable (fun ω n ↦ Y n ω) P := AEMeasurable.of_eval hae
  have : IsFiniteMeasure (TauCeti.Probability.pathLaw P Y) := by
    rw [TauCeti.Probability.pathLaw_def]
    infer_instance
  refine ⟨hae, ⟨TauCeti.Probability.measurable_shift, ?_⟩⟩
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  have hcomp : TauCeti.Probability.prefixProj (ι → ℝ) n ∘ TauCeti.Probability.shift (ι → ℝ) =
      TauCeti.Probability.prefixProj (ι → ℝ) n ∘ (TauCeti.Probability.shift (ι → ℝ))^[1] := rfl
  rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj n)
      TauCeti.Probability.measurable_shift, hcomp,
    ← Measure.map_map (TauCeti.Probability.measurable_prefixProj n)
      (TauCeti.Probability.measurable_shift_iterate 1),
    TauCeti.Probability.map_prefixProj_shift_iterate_pathLaw P hae 1 n,
    TauCeti.Probability.map_prefixProj_pathLaw P hpath_ae n,
    TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def]
  simpa [add_comm] using blockLaw_shift_eq_prefixLaw_of_gaussian_cov hG hmean hcov n 1

end StationaryGaussianSeq

/-! ### 2. Maruyama's Ergodicity Theorem and Moment Strong Laws -/

section MaruyamaErgodicity

private def prefixCylinderSet (α : Type*) [MeasurableSpace α] : Set (Set (ℕ → α)) :=
  {B | ∃ (m : ℕ) (E : Set (Fin m → α)),
    MeasurableSet E ∧ B = TauCeti.Probability.prefixProj α m ⁻¹' E}

private lemma isSetAlgebra_prefixCylinderSet (α : Type*) [MeasurableSpace α] :
    IsSetAlgebra (prefixCylinderSet α) where
  empty_mem := ⟨0, ∅, MeasurableSet.empty, rfl⟩
  compl_mem := by
    rintro B ⟨m, E, hE, rfl⟩
    exact ⟨m, Eᶜ, hE.compl, rfl⟩
  union_mem := by
    rintro B₁ B₂ ⟨m₁, E₁, hE₁, rfl⟩ ⟨m₂, E₂, hE₂, rfl⟩
    let m : ℕ := max m₁ m₂
    let p₁ : (Fin m → α) → (Fin m₁ → α) := fun v i ↦ v (Fin.castLE (le_max_left m₁ m₂) i)
    let p₂ : (Fin m → α) → (Fin m₂ → α) := fun v i ↦ v (Fin.castLE (le_max_right m₁ m₂) i)
    have hp₁ : Measurable p₁ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hp₂ : Measurable p₂ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    refine ⟨m, (p₁ ⁻¹' E₁) ∪ (p₂ ⁻¹' E₂), (hE₁.preimage hp₁).union (hE₂.preimage hp₂), ?_⟩
    ext x; rfl

private lemma measurableSpace_pi_eq_generateFrom_prefixCylinderSet (α : Type*)
    [MeasurableSpace α] :
    (inferInstance : MeasurableSpace (ℕ → α)) =
      MeasurableSpace.generateFrom (prefixCylinderSet α) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun n s hs ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hs
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨n + 1, (fun v : Fin (n + 1) → α ↦ v ⟨n, Nat.lt_succ_self n⟩) ⁻¹' t,
        ht.preimage (measurable_pi_apply _), rfl⟩
  · rintro B ⟨m, E, hE, rfl⟩
    exact hE.preimage (TauCeti.Probability.measurable_prefixProj m)

private lemma exists_bounded_continuous_l1_approx {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] {S : Set E} (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E →ᵇ ℝ, (∀ z, |g z| ≤ 1) ∧ ∫ z, |S.indicator (fun _ ↦ (1 : ℝ)) z - g z| ∂ν ≤ ε := by
  let fS : E → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hfS_int : Integrable fS ν :=
    IntegrableOn.integrable_indicator (integrable_const (1 : ℝ)) hS
  obtain ⟨g₀, hg₀_int, _⟩ := hfS_int.exists_boundedContinuous_integral_sub_le hε
  let clamp : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let g : E →ᵇ ℝ :=
    { toContinuousMap := ⟨fun z ↦ clamp (g₀ z), hclamp_cont.comp g₀.continuous⟩
      map_bounded' := ⟨2, fun x y ↦ by
        rw [Real.dist_eq]
        have h1 := abs_le.mp (abs_le.mpr ⟨le_max_left (-1) (min 1 (g₀ x)),
          max_le (by norm_num) (min_le_left 1 (g₀ x))⟩)
        have h2 := abs_le.mp (abs_le.mpr ⟨le_max_left (-1) (min 1 (g₀ y)),
          max_le (by norm_num) (min_le_left 1 (g₀ y))⟩)
        rw [abs_le]
        constructor <;> dsimp only [ContinuousMap.coe_mk] <;> linarith⟩ }
  refine ⟨g, fun z ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
  have hpt : ∀ z, ‖fS z - g z‖ ≤ ‖fS z - g₀ z‖ := fun z ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hf01 : fS z = 0 ∨ fS z = 1 := by
      dsimp only [fS]
      by_cases hz : z ∈ S <;> simp [Set.indicator, hz]
    dsimp only [g, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk, clamp]
    rcases le_total (g₀ z) (-1) with hle | hge
    · have hc : max (-1) (min 1 (g₀ z)) = -1 := by
        rw [min_eq_right (hle.trans (by norm_num)), max_eq_left hle]
      rw [hc]
      rcases hf01 with h0 | h0 <;> rw [h0] <;>
        [rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)];
         rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]] <;> linarith
    · rcases le_total (g₀ z) 1 with hle1 | hge1
      · have hc : max (-1) (min 1 (g₀ z)) = g₀ z := by
          rw [min_eq_right hle1, max_eq_right hge]
        rw [hc]
      · have hc : max (-1) (min 1 (g₀ z)) = 1 := by
          rw [min_eq_left hge1, max_eq_right (by norm_num)]
        rw [hc]
        rcases hf01 with h0 | h0 <;> rw [h0] <;>
          [rw [abs_of_nonpos (by norm_num), abs_of_nonpos (by linarith)];
           rw [sub_self, abs_zero]] <;> [linarith; exact abs_nonneg _]
  refine (integral_mono ((hfS_int.sub (g.integrable ν)).norm)
    ((hfS_int.sub (g₀.integrable ν)).norm) hpt).trans ?_
  simpa [Real.norm_eq_abs] using hg₀_int

private def pairBlockCov {ι : Type*} (Γ : ℤ → Matrix ι ι ℝ) (m N : ℕ) :
    Matrix ((Fin m × ι) ⊕ (Fin m × ι)) ((Fin m × ι) ⊕ (Fin m × ι)) ℝ :=
  let S₀ : Matrix (Fin m × ι) (Fin m × ι) ℝ := Matrix.of fun p q ↦ Γ ((p.1.1 : ℤ) - q.1.1) p.2 q.2
  Matrix.fromBlocks S₀
    (Matrix.of fun p q ↦ Γ ((p.1.1 : ℤ) - (N + q.1.1 : ℕ)) p.2 q.2)
    (Matrix.of fun p q ↦ Γ (((N + p.1.1 : ℕ) : ℤ) - q.1.1) p.2 q.2)
    S₀

private lemma pairMap_law_of_gaussian_cov {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (hstat : IsStationaryProcess Y P) (m N : ℕ) :
    let eFin : (Fin m → (ι → ℝ)) → EuclideanSpace ℝ (Fin m × ι) :=
      fun v ↦ WithLp.toLp 2 (fun p : Fin m × ι ↦ v p.1 p.2)
    let ξ₀ : (ℕ → (ι → ℝ)) → EuclideanSpace ℝ (Fin m × ι) :=
      fun x ↦ eFin (TauCeti.Probability.prefixProj (ι → ℝ) m x)
    let pairMap : (ℕ → (ι → ℝ)) → EuclideanSpace ℝ ((Fin m × ι) ⊕ (Fin m × ι)) :=
      fun x ↦ WithLp.toLp 2 (Sum.elim (ξ₀ x) (ξ₀ ((TauCeti.Probability.shift (ι → ℝ))^[N] x)))
    (TauCeti.Probability.pathLaw P Y).map pairMap =
        multivariateGaussian 0 (pairBlockCov Γ m N) ∧
      (pairBlockCov Γ m N).PosSemidef := by
  classical
  intro eFin ξ₀ pairMap
  have := isProbabilityMeasure_of_gaussian_seq hG
  have hpath_meas : AEMeasurable (fun ω n ↦ Y n ω) P := hstat.aemeasurable_path
  have heFin_meas : Measurable eFin :=
    (EuclideanSpace.equiv (Fin m × ι) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  have hξ₀_meas : Measurable ξ₀ := heFin_meas.comp (TauCeti.Probability.measurable_prefixProj m)
  have hpair_meas : Measurable pairMap :=
    (EuclideanSpace.equiv ((Fin m × ι) ⊕ (Fin m × ι)) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun s ↦ match s with
        | Sum.inl p => (EuclideanSpace.proj (𝕜 := ℝ) p).continuous.measurable.comp hξ₀_meas
        | Sum.inr q => (EuclideanSpace.proj (𝕜 := ℝ) q).continuous.measurable.comp
            (hξ₀_meas.comp (TauCeti.Probability.measurable_shift_iterate N)))
  let idxN : (Fin m ⊕ Fin m) → ℕ := Sum.elim (fun t ↦ t.1) (fun t ↦ N + t.1)
  let iso : EuclideanSpace ℝ ((Fin m ⊕ Fin m) × ι) →L[ℝ]
      EuclideanSpace ℝ ((Fin m × ι) ⊕ (Fin m × ι)) :=
    { toFun := fun z ↦ WithLp.toLp 2 (Sum.elim (fun p : Fin m × ι ↦ z (Sum.inl p.1, p.2))
        (fun q : Fin m × ι ↦ z (Sum.inr q.1, q.2)))
      map_add' := fun _ _ ↦ by ext s; cases s <;> rfl
      map_smul' := fun _ _ ↦ by ext s; cases s <;> rfl
      cont := (EuclideanSpace.equiv ((Fin m × ι) ⊕ (Fin m × ι)) ℝ).symm.continuous.comp
        (continuous_pi fun s ↦ match s with
          | Sum.inl p => (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl p.1, p.2)).continuous
          | Sum.inr q => (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr q.1, q.2)).continuous) }
  have hcomp_iso :
      iso ∘ (fun ω ↦ WithLp.toLp 2 (fun p : (Fin m ⊕ Fin m) × ι ↦ Y (idxN p.1) ω p.2)) =
        pairMap ∘ (fun ω n ↦ Y n ω) := by
    ext ω s
    cases s with
    | inl p => rfl
    | inr q =>
      change (WithLp.toLp 2 (Sum.elim
        (fun p : Fin m × ι ↦ (WithLp.toLp 2 (fun r : (Fin m ⊕ Fin m) × ι ↦
          Y (idxN r.1) ω r.2)) (Sum.inl p.1, p.2))
        (fun q : Fin m × ι ↦ (WithLp.toLp 2 (fun r : (Fin m ⊕ Fin m) × ι ↦
          Y (idxN r.1) ω r.2)) (Sum.inr q.1, q.2)))) (Sum.inr q) =
        (pairMap (fun n ↦ Y n ω)) (Sum.inr q)
      simp [pairMap, ξ₀, eFin, idxN, add_comm]
  have hlaw_pair := hasLaw_toLp_of_gaussian_cov hG hmean hcov idxN
  have hgauss_iso : HasGaussianLaw
      (iso ∘ (fun ω ↦ WithLp.toLp 2 (fun p : (Fin m ⊕ Fin m) × ι ↦ Y (idxN p.1) ω p.2))) P :=
    hlaw_pair.1.map iso
  have hmap_iso :
      (TauCeti.Probability.pathLaw P Y).map pairMap =
        P.map (iso ∘ (fun ω ↦ WithLp.toLp 2 (fun p : (Fin m ⊕ Fin m) × ι ↦
          Y (idxN p.1) ω p.2))) := by
    rw [TauCeti.Probability.pathLaw_def,
      AEMeasurable.map_map_of_aemeasurable hpair_meas.aemeasurable hpath_meas, ← hcomp_iso]
  set ρ := P.map (iso ∘
      (fun ω ↦ WithLp.toLp 2 (fun p : (Fin m ⊕ Fin m) × ι ↦ Y (idxN p.1) ω p.2)))
  have hρG : IsGaussian ρ := hgauss_iso.isGaussian_map
  have hρ_mean : ∫ z : EuclideanSpace ℝ ((Fin m × ι) ⊕ (Fin m × ι)), z ∂ρ = 0 := by
    refine (EuclideanSpace.equiv ((Fin m × ι) ⊕ (Fin m × ι)) ℝ).injective ?_
    ext s
    have hs : (EuclideanSpace.equiv ((Fin m × ι) ⊕ (Fin m × ι)) ℝ (∫ z, z ∂ρ)) s =
        ∫ z, z s ∂ρ :=
      (EuclideanSpace.proj (𝕜 := ℝ) s).integral_comp_id_comm (IsGaussian.integrable_id (μ := ρ))
        |>.symm
    rw [hs, map_zero, Pi.zero_apply, integral_map hgauss_iso.aemeasurable (by fun_prop)]
    cases s with
    | inl p => exact hmean p.1.1 p.2
    | inr q => exact hmean (N + q.1.1) q.2
  have hρ_cov : TauCeti.covMatrix ρ = pairBlockCov Γ m N := by
    ext s₁ s₂
    rw [TauCeti.covMatrix_apply,
      covariance_map_fun (by fun_prop) (by fun_prop) hgauss_iso.aemeasurable]
    have hs₁_mem : MemLp (fun ω ↦ ((iso ∘ (fun ω ↦ WithLp.toLp 2 (fun p : (Fin m ⊕ Fin m) × ι ↦
        Y (idxN p.1) ω p.2))) ω) s₁) 2 P :=
      hgauss_iso.memLp_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) s₁)
    have hs₂_mem : MemLp (fun ω ↦ ((iso ∘ (fun ω ↦ WithLp.toLp 2 (fun p : (Fin m ⊕ Fin m) × ι ↦
        Y (idxN p.1) ω p.2))) ω) s₂) 2 P :=
      hgauss_iso.memLp_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) s₂)
    rw [covariance_eq_sub hs₁_mem hs₂_mem]
    cases s₁ with
    | inl p =>
      cases s₂ with
      | inl q =>
        change ∫ ω, Y p.1.1 ω p.2 * Y q.1.1 ω q.2 ∂P -
          (∫ ω, Y p.1.1 ω p.2 ∂P) * (∫ ω, Y q.1.1 ω q.2 ∂P) =
          pairBlockCov Γ m N (Sum.inl p) (Sum.inl q)
        rw [hmean p.1.1 p.2, hmean q.1.1 q.2, mul_zero, sub_zero]
        simpa [pairBlockCov] using hcov p.1.1 q.1.1 p.2 q.2
      | inr q =>
        change ∫ ω, Y p.1.1 ω p.2 * Y (N + q.1.1) ω q.2 ∂P -
          (∫ ω, Y p.1.1 ω p.2 ∂P) * (∫ ω, Y (N + q.1.1) ω q.2 ∂P) =
          pairBlockCov Γ m N (Sum.inl p) (Sum.inr q)
        rw [hmean p.1.1 p.2, hmean (N + q.1.1) q.2, mul_zero, sub_zero]
        simpa [pairBlockCov] using hcov p.1.1 (N + q.1.1) p.2 q.2
    | inr p =>
      cases s₂ with
      | inl q =>
        change ∫ ω, Y (N + p.1.1) ω p.2 * Y q.1.1 ω q.2 ∂P -
          (∫ ω, Y (N + p.1.1) ω p.2 ∂P) * (∫ ω, Y q.1.1 ω q.2 ∂P) =
          pairBlockCov Γ m N (Sum.inr p) (Sum.inl q)
        rw [hmean (N + p.1.1) p.2, hmean q.1.1 q.2, mul_zero, sub_zero]
        simpa [pairBlockCov] using hcov (N + p.1.1) q.1.1 p.2 q.2
      | inr q =>
        change ∫ ω, Y (N + p.1.1) ω p.2 * Y (N + q.1.1) ω q.2 ∂P -
          (∫ ω, Y (N + p.1.1) ω p.2 ∂P) * (∫ ω, Y (N + q.1.1) ω q.2 ∂P) =
          pairBlockCov Γ m N (Sum.inr p) (Sum.inr q)
        rw [hmean (N + p.1.1) p.2, hmean (N + q.1.1) q.2, mul_zero, sub_zero]
        simpa [pairBlockCov, Nat.cast_add] using hcov (N + p.1.1) (N + q.1.1) p.2 q.2
  obtain ⟨hρ_eq, hS_pair_psd⟩ := isGaussian_eq_multivariateGaussian_of_mean_zero hρ_mean
  rw [hmap_iso, ← hρ_cov]
  exact ⟨hρ_eq, hS_pair_psd⟩

private lemma tendsto_pairBlockCov_shift {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ}
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (htend : ∀ i j, Tendsto (fun k : ℕ ↦ Γ (k : ℤ) i j) atTop (𝓝 0)) (m : ℕ) :
    let S₀ : Matrix (Fin m × ι) (Fin m × ι) ℝ :=
      Matrix.of fun p q ↦ Γ ((p.1.1 : ℤ) - q.1.1) p.2 q.2
    Tendsto (fun N : ℕ ↦ pairBlockCov Γ m N) atTop (𝓝 (Matrix.fromBlocks S₀ 0 0 S₀)) := by
  intro S₀
  refine tendsto_pi_nhds.mpr fun s₁ ↦ tendsto_pi_nhds.mpr fun s₂ ↦ ?_
  cases s₁ with
  | inl p =>
    cases s₂ with
    | inl q => simp [pairBlockCov, S₀]
    | inr q =>
      simp only [pairBlockCov, S₀, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.of_apply]
      have h_eq : ∀ᶠ N in atTop,
          Γ ((N + q.1.1 - p.1.1 : ℕ) : ℤ) q.2 p.2 =
            Γ ((p.1.1 : ℤ) - (N + q.1.1 : ℕ)) p.2 q.2 := by
        filter_upwards [eventually_ge_atTop p.1.1] with N hN
        have hsub : -((N + q.1.1 - p.1.1 : ℕ) : ℤ) = (p.1.1 : ℤ) - (N + q.1.1 : ℕ) := by omega
        rw [← hsub]
        exact (cov_symm_gaussian_seq hcov ((N + q.1.1 - p.1.1 : ℕ) : ℤ) q.2 p.2).symm
      have h_lim : Tendsto (fun N : ℕ ↦ Γ ((N + q.1.1 - p.1.1 : ℕ) : ℤ) q.2 p.2) atTop (𝓝 0) :=
        (htend q.2 p.2).comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + p.1.1, fun N hN ↦ by omega⟩)
      exact h_lim.congr' h_eq
  | inr p =>
    cases s₂ with
    | inl q =>
      simp only [pairBlockCov, S₀, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.of_apply]
      have h_eq : ∀ᶠ N in atTop,
          Γ ((N + p.1.1 - q.1.1 : ℕ) : ℤ) p.2 q.2 =
            Γ (((N + p.1.1 : ℕ) : ℤ) - q.1.1) p.2 q.2 := by
        filter_upwards [eventually_ge_atTop q.1.1] with N hN
        congr 1; omega
      have h_lim : Tendsto (fun N : ℕ ↦ Γ ((N + p.1.1 - q.1.1 : ℕ) : ℤ) p.2 q.2) atTop (𝓝 0) :=
        (htend p.2 q.2).comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + q.1.1, fun N hN ↦ by omega⟩)
      exact h_lim.congr' h_eq
    | inr q => simp [pairBlockCov, S₀]

private lemma posSemidef_fromBlocks_diag {κ : Type*} [Finite κ] {S₀ : Matrix κ κ ℝ}
    (hS₀ : S₀.PosSemidef) :
    (Matrix.fromBlocks S₀ (0 : Matrix κ κ ℝ) 0 S₀).PosSemidef := by
  classical
  let _ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext a b
    cases a <;> cases b
    · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁, star_trivial]
      exact hS₀.1.apply _ _
    · simp
    · simp
    · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂, star_trivial]
      exact hS₀.1.apply _ _
  · have h1 := hS₀.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 := hS₀.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    have hdot : x ⬝ᵥ (Matrix.fromBlocks S₀ (0 : Matrix κ κ ℝ) 0 S₀).mulVec x =
        (x ∘ Sum.inl) ⬝ᵥ S₀.mulVec (x ∘ Sum.inl) +
          (x ∘ Sum.inr) ⬝ᵥ S₀.mulVec (x ∘ Sum.inr) := by
      simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Function.comp_apply]
    rw [dotProduct, star_trivial] at h1 h2 ⊢
    change 0 ≤ x ⬝ᵥ (Matrix.fromBlocks S₀ (0 : Matrix κ κ ℝ) 0 S₀).mulVec x
    rw [hdot]
    exact add_nonneg h1 h2

private def fstSumProj (κ : Type*) [Fintype κ] :
    EuclideanSpace ℝ (κ ⊕ κ) →L[ℝ] EuclideanSpace ℝ κ where
  toFun z := (EuclideanSpace.sumEquivProd z).1
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  cont := (EuclideanSpace.equiv κ ℝ).symm.continuous.comp
    (continuous_pi fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl p)).continuous)

private def sndSumProj (κ : Type*) [Fintype κ] :
    EuclideanSpace ℝ (κ ⊕ κ) →L[ℝ] EuclideanSpace ℝ κ where
  toFun z := (EuclideanSpace.sumEquivProd z).2
  map_add' _ _ := by ext q; rfl
  map_smul' _ _ := by ext q; rfl
  cont := (EuclideanSpace.equiv κ ℝ).symm.continuous.comp
    (continuous_pi fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr q)).continuous)

private lemma integral_mul_block_diag_gaussian_eq_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S₀ : Matrix κ κ ℝ} (hS₀ : S₀.PosSemidef) (g : EuclideanSpace ℝ κ →ᵇ ℝ) :
    ∫ z, g (fstSumProj κ z) * g (sndSumProj κ z)
        ∂multivariateGaussian 0 (Matrix.fromBlocks S₀ 0 0 S₀) =
      (∫ y, g y ∂multivariateGaussian 0 S₀) ^ 2 := by
  let S_lim : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := Matrix.fromBlocks S₀ 0 0 S₀
  have hS_lim_psd : S_lim.PosSemidef := posSemidef_fromBlocks_diag hS₀
  let μ_lim := multivariateGaussian 0 S_lim
  have hind : IndepFun (fstSumProj κ) (sndSumProj κ) μ_lim :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hS_lim_psd).mpr (by
      ext p q; simp [S_lim])
  have hind_g : IndepFun (fun z ↦ g (fstSumProj κ z)) (fun z ↦ g (sndSumProj κ z)) μ_lim :=
    hind.comp g.continuous.measurable g.continuous.measurable
  have hmul := hind_g.integral_fun_mul_eq_mul_integral
    (g.continuous.comp (fstSumProj κ).continuous).aestronglyMeasurable
    (g.continuous.comp (sndSumProj κ).continuous).aestronglyMeasurable
  have hmap₁ : μ_lim.map (fstSumProj κ) = multivariateGaussian 0 S₀ := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hL : charFun (μ_lim.map (fstSumProj κ)) t =
        charFun μ_lim (WithLp.toLp 2 (Sum.elim t.ofLp (0 : κ → ℝ))) := by
      rw [charFun_apply, charFun_apply,
        integral_map (fstSumProj κ).continuous.measurable.aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have hdot : ⟪fstSumProj κ z, t⟫ = ⟪z, WithLp.toLp 2 (Sum.elim t.ofLp (0 : κ → ℝ))⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rfl
      dsimp only
      rw [hdot]
    rw [hL, charFun_multivariateGaussian hS_lim_psd, charFun_multivariateGaussian hS₀]
    congr 2
    · simp only [inner_zero_right, Complex.ofReal_zero, zero_mul]
    have hq : WithLp.toLp 2 (Sum.elim t.ofLp (0 : κ → ℝ)) ⬝ᵥ
          S_lim.mulVec (WithLp.toLp 2 (Sum.elim t.ofLp (0 : κ → ℝ))) =
        t ⬝ᵥ S₀.mulVec t := by
      simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, S_lim,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    rw [hq]
  have hmap₂ : μ_lim.map (sndSumProj κ) = multivariateGaussian 0 S₀ := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hL : charFun (μ_lim.map (sndSumProj κ)) t =
        charFun μ_lim (WithLp.toLp 2 (Sum.elim (0 : κ → ℝ) t.ofLp)) := by
      rw [charFun_apply, charFun_apply,
        integral_map (sndSumProj κ).continuous.measurable.aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have hdot : ⟪sndSumProj κ z, t⟫ = ⟪z, WithLp.toLp 2 (Sum.elim (0 : κ → ℝ) t.ofLp)⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        rfl
      dsimp only
      rw [hdot]
    rw [hL, charFun_multivariateGaussian hS_lim_psd, charFun_multivariateGaussian hS₀]
    congr 2
    · simp only [inner_zero_right, Complex.ofReal_zero, zero_mul]
    have hq : WithLp.toLp 2 (Sum.elim (0 : κ → ℝ) t.ofLp) ⬝ᵥ
          S_lim.mulVec (WithLp.toLp 2 (Sum.elim (0 : κ → ℝ) t.ofLp)) =
        t ⬝ᵥ S₀.mulVec t := by
      simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, S_lim,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    rw [hq]
  calc ∫ z, g (fstSumProj κ z) * g (sndSumProj κ z) ∂μ_lim
      = (∫ z, g (fstSumProj κ z) ∂μ_lim) * (∫ z, g (sndSumProj κ z) ∂μ_lim) := hmul
    _ = (∫ y, g y ∂(μ_lim.map (fstSumProj κ))) * (∫ y, g y ∂(μ_lim.map (sndSumProj κ))) := by
      rw [integral_map (fstSumProj κ).continuous.measurable.aemeasurable
          g.continuous.aestronglyMeasurable,
        integral_map (sndSumProj κ).continuous.measurable.aemeasurable
          g.continuous.aestronglyMeasurable]
    _ = (∫ y, g y ∂multivariateGaussian 0 S₀) ^ 2 := by rw [hmap₁, hmap₂, sq]

private lemma norm_integral_mul_sub_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {pathP : Measure Ω} [IsProbabilityMeasure pathP] {ν : Measure E}
    {ξ₀ : Ω → E} {s : Ω → Ω} (hξ₀ : Measurable ξ₀) (hs : ∀ N, Measurable (s^[N]))
    (hmap0 : pathP.map ξ₀ = ν) (hmapN : ∀ N, pathP.map (fun x ↦ ξ₀ (s^[N] x)) = ν)
    {f g : E → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bd : ∀ z, |f z| ≤ 1) (hg_bd : ∀ z, |g z| ≤ 1) {η : ℝ}
    (herr : ∫ y, |f y - g y| ∂ν ≤ η) (N : ℕ) :
    |∫ x, f (ξ₀ x) * f (ξ₀ (s^[N] x)) ∂pathP -
        ∫ x, g (ξ₀ x) * g (ξ₀ (s^[N] x)) ∂pathP| ≤ 2 * η := by
  have hif1 : Integrable (fun x ↦ f (ξ₀ x) * f (ξ₀ (s^[N] x))) pathP :=
    Integrable.of_bound
      ((hf_meas.comp hξ₀).mul (hf_meas.comp (hξ₀.comp (hs N)))).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hf_bd _) (hf_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hig1 : Integrable (fun x ↦ g (ξ₀ x) * g (ξ₀ (s^[N] x))) pathP :=
    Integrable.of_bound
      ((hg_meas.comp hξ₀).mul (hg_meas.comp (hξ₀.comp (hs N)))).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hg_bd _) (hg_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have ht1 : Integrable (fun x ↦ |f (ξ₀ x) - g (ξ₀ x)|) pathP := by
    have hm := continuous_abs.measurable.comp ((hf_meas.comp hξ₀).sub (hg_meas.comp hξ₀))
    exact Integrable.of_bound hm.aestronglyMeasurable 2 (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [hf_bd (ξ₀ x), hg_bd (ξ₀ x)]))
  have ht2 : Integrable (fun x ↦ |f (ξ₀ (s^[N] x)) - g (ξ₀ (s^[N] x))|) pathP := by
    have hm := continuous_abs.measurable.comp
      ((hf_meas.comp (hξ₀.comp (hs N))).sub (hg_meas.comp (hξ₀.comp (hs N))))
    exact Integrable.of_bound hm.aestronglyMeasurable 2 (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [hf_bd (ξ₀ (s^[N] x)), hg_bd (ξ₀ (s^[N] x))]))
  have hdiff_meas : Measurable (fun y ↦ |f y - g y|) :=
    continuous_abs.measurable.comp (hf_meas.sub hg_meas)
  rw [← integral_sub hif1 hig1]
  calc |∫ x, (f (ξ₀ x) * f (ξ₀ (s^[N] x)) - g (ξ₀ x) * g (ξ₀ (s^[N] x))) ∂pathP|
      ≤ ∫ x, |f (ξ₀ x) * f (ξ₀ (s^[N] x)) - g (ξ₀ x) * g (ξ₀ (s^[N] x))| ∂pathP :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (|f (ξ₀ x) - g (ξ₀ x)| + |f (ξ₀ (s^[N] x)) - g (ξ₀ (s^[N] x))|) ∂pathP := by
        refine integral_mono (hif1.sub hig1).abs (ht1.add ht2) fun x ↦ ?_
        have hid : f (ξ₀ x) * f (ξ₀ (s^[N] x)) - g (ξ₀ x) * g (ξ₀ (s^[N] x)) =
            (f (ξ₀ x) - g (ξ₀ x)) * f (ξ₀ (s^[N] x)) +
              g (ξ₀ x) * (f (ξ₀ (s^[N] x)) - g (ξ₀ (s^[N] x))) := by ring
        rw [hid]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hf_bd _))
          (mul_le_of_le_one_left (abs_nonneg _) (hg_bd _))
    _ = ∫ x, |f (ξ₀ x) - g (ξ₀ x)| ∂pathP +
          ∫ x, |f (ξ₀ (s^[N] x)) - g (ξ₀ (s^[N] x))| ∂pathP := integral_add ht1 ht2
    _ = ∫ y, |f y - g y| ∂ν + ∫ y, |f y - g y| ∂ν := by
        congr 1
        · calc ∫ x, |f (ξ₀ x) - g (ξ₀ x)| ∂pathP
              = ∫ y, |f y - g y| ∂(pathP.map ξ₀) :=
                (integral_map hξ₀.aemeasurable hdiff_meas.aestronglyMeasurable).symm
            _ = ∫ y, |f y - g y| ∂ν := by rw [hmap0]
        · calc ∫ x, |f (ξ₀ (s^[N] x)) - g (ξ₀ (s^[N] x))| ∂pathP
              = ∫ y, |f y - g y| ∂(pathP.map (fun x ↦ ξ₀ (s^[N] x))) :=
                (integral_map (hξ₀.comp (hs N)).aemeasurable
                  hdiff_meas.aestronglyMeasurable).symm
            _ = ∫ y, |f y - g y| ∂ν := by rw [hmapN N]
    _ ≤ η + η := add_le_add herr herr
    _ = 2 * η := by ring

private def mulSumBCF (κ : Type*) [Fintype κ] (g : EuclideanSpace ℝ κ →ᵇ ℝ)
    (hg_bd : ∀ z, |g z| ≤ 1) : EuclideanSpace ℝ (κ ⊕ κ) →ᵇ ℝ where
  toContinuousMap :=
    ⟨fun z ↦ g (fstSumProj κ z) * g (sndSumProj κ z),
      (g.continuous.comp (fstSumProj κ).continuous).mul
        (g.continuous.comp (sndSumProj κ).continuous)⟩
  map_bounded' := ⟨2, fun x y ↦ by
    rw [Real.dist_eq]
    have hx : |g (fstSumProj κ x) * g (sndSumProj κ x)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hg_bd _) (hg_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hy : |g (fstSumProj κ y) * g (sndSumProj κ y)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hg_bd _) (hg_bd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    rw [abs_le]
    constructor <;> dsimp only [ContinuousMap.coe_mk] <;> linarith⟩

private lemma mulSumBCF_apply (κ : Type*) [Fintype κ] (g : EuclideanSpace ℝ κ →ᵇ ℝ)
    (hg_bd : ∀ z, |g z| ≤ 1) (z : EuclideanSpace ℝ (κ ⊕ κ)) :
    mulSumBCF κ g hg_bd z = g (fstSumProj κ z) * g (sndSumProj κ z) := rfl

private lemma abs_sq_integral_sub_sq_integral_le {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {f g : E → ℝ}
    (hf_int : Integrable f ν) (hg_int : Integrable g ν)
    (hf_bd : ∀ z, |f z| ≤ 1) (hg_bd : ∀ z, |g z| ≤ 1)
    {η : ℝ} (herr : ∫ y, |f y - g y| ∂ν ≤ η) :
    |(∫ y, g y ∂ν) ^ 2 - (∫ y, f y ∂ν) ^ 2| ≤ 2 * η := by
  have hg_int_le : |∫ y, g y ∂ν| ≤ 1 := calc
    |∫ y, g y ∂ν| ≤ ∫ y, |g y| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : E, (1 : ℝ) ∂ν := integral_mono hg_int.abs (integrable_const 1) hg_bd
    _ = 1 := by simp
  have hf_int_le : |∫ y, f y ∂ν| ≤ 1 := calc
    |∫ y, f y ∂ν| ≤ ∫ y, |f y| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : E, (1 : ℝ) ∂ν := integral_mono hf_int.abs (integrable_const 1) hf_bd
    _ = 1 := by simp
  have hdiff : |∫ y, g y ∂ν - ∫ y, f y ∂ν| ≤ η := by
    rw [← integral_sub hg_int hf_int]
    calc |∫ y, (g y - f y) ∂ν| ≤ ∫ y, |g y - f y| ∂ν := abs_integral_le_integral_abs
      _ = ∫ y, |f y - g y| ∂ν := by simp_rw [abs_sub_comm]
      _ ≤ η := herr
  calc |(∫ y, g y ∂ν) ^ 2 - (∫ y, f y ∂ν) ^ 2|
      = |∫ y, g y ∂ν - ∫ y, f y ∂ν| * |∫ y, g y ∂ν + ∫ y, f y ∂ν| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ η * 2 := mul_le_mul hdiff ((abs_add_le _ _).trans (by linarith))
        (abs_nonneg _) (le_trans (abs_nonneg _) hdiff)
    _ = 2 * η := by ring

private lemma tendsto_mulSumBCF_integral {Ω κ : Type*} [MeasurableSpace Ω]
    {pathP : Measure Ω} [Fintype κ] [DecidableEq κ]
    {ν : Measure (EuclideanSpace ℝ κ)} {ξ₀ : Ω → EuclideanSpace ℝ κ} {s : Ω → Ω}
    {S₀ : Matrix κ κ ℝ} (hS₀ : S₀.PosSemidef) (hν_law : ν = multivariateGaussian 0 S₀)
    {S_pair : ℕ → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ}
    {pairMap : ℕ → Ω → EuclideanSpace ℝ (κ ⊕ κ)}
    (hpair_meas : ∀ N, Measurable (pairMap N))
    (hpair_proj₁ : ∀ N x, fstSumProj κ (pairMap N x) = ξ₀ x)
    (hpair_proj₂ : ∀ N x, sndSumProj κ (pairMap N x) = ξ₀ (s^[N] x))
    (hS_pair_law : ∀ N : ℕ, pathP.map (pairMap N) = multivariateGaussian 0 (S_pair N))
    (hS_pair_psd : ∀ N : ℕ, (S_pair N).PosSemidef)
    (hS_tend : Tendsto S_pair atTop (𝓝 (Matrix.fromBlocks S₀ 0 0 S₀)))
    (g : EuclideanSpace ℝ κ →ᵇ ℝ) (hg_bd : ∀ z, |g z| ≤ 1) :
    Tendsto (fun N : ℕ ↦ ∫ x, g (ξ₀ x) * g (ξ₀ (s^[N] x)) ∂pathP)
      atTop (𝓝 ((∫ y, g y ∂ν) ^ 2)) := by
  have hS_lim_psd : (Matrix.fromBlocks S₀ (0 : Matrix κ κ ℝ) 0 S₀).PosSemidef :=
    posSemidef_fromBlocks_diag hS₀
  have hsub_tend : Tendsto (fun N : ℕ ↦ (⟨S_pair N, hS_pair_psd N⟩ :
      {S : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ // S.PosSemidef}))
      atTop (𝓝 ⟨Matrix.fromBlocks S₀ 0 0 S₀, hS_lim_psd⟩) :=
    tendsto_subtype_rng.mpr hS_tend
  have hweak :
      Tendsto (fun N : ℕ ↦ (multivariateGaussian 0 (S_pair N)).toProbabilityMeasure)
        atTop (𝓝 ((multivariateGaussian 0 (Matrix.fromBlocks S₀ 0 0 S₀)).toProbabilityMeasure)) :=
    (TauCeti.Probability.continuous_multivariateGaussian.tendsto
      (0, ⟨Matrix.fromBlocks S₀ 0 0 S₀, hS_lim_psd⟩)).comp
      (tendsto_const_nhds.prodMk_nhds hsub_tend)
  have hlim :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak (mulSumBCF κ g hg_bd)
  simp only [Measure.coe_toProbabilityMeasure, mulSumBCF_apply] at hlim
  have hG_lim_int :
      ∫ z, g (fstSumProj κ z) * g (sndSumProj κ z)
          ∂multivariateGaussian 0 (Matrix.fromBlocks S₀ 0 0 S₀) =
        (∫ y, g y ∂ν) ^ 2 := by
    rw [hν_law]
    exact integral_mul_block_diag_gaussian_eq_sq hS₀ g
  rw [hG_lim_int] at hlim
  refine hlim.congr fun N ↦ ?_
  have hcont_g : Continuous fun z ↦ g (fstSumProj κ z) * g (sndSumProj κ z) :=
    (g.continuous.comp (fstSumProj κ).continuous).mul
      (g.continuous.comp (sndSumProj κ).continuous)
  rw [← hS_pair_law N, integral_map (hpair_meas N).aemeasurable hcont_g.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [hpair_proj₁ N x, hpair_proj₂ N x]

private lemma tendsto_integral_indicator_pair_of_weak {Ω : Type*} [MeasurableSpace Ω]
    {pathP : Measure Ω} [IsProbabilityMeasure pathP] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {E' : Set (EuclideanSpace ℝ κ)} (hE' : MeasurableSet E')
    {ν : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure ν]
    {ξ₀ : Ω → EuclideanSpace ℝ κ} (hξ₀_meas : Measurable ξ₀) (hmap0 : pathP.map ξ₀ = ν)
    {s : Ω → Ω} (hs_meas : ∀ N, Measurable (s^[N]))
    (hshift_law : ∀ N : ℕ, pathP.map (fun x ↦ ξ₀ (s^[N] x)) = ν)
    {S₀ : Matrix κ κ ℝ} (hS₀_psd : S₀.PosSemidef) (hν_law : ν = multivariateGaussian 0 S₀)
    {S_pair : ℕ → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ}
    {pairMap : ℕ → Ω → EuclideanSpace ℝ (κ ⊕ κ)}
    (hpair_meas : ∀ N, Measurable (pairMap N))
    (hpair_proj₁ : ∀ N x, (EuclideanSpace.sumEquivProd (pairMap N x)).1 = ξ₀ x)
    (hpair_proj₂ : ∀ N x, (EuclideanSpace.sumEquivProd (pairMap N x)).2 = ξ₀ (s^[N] x))
    (hS_pair_law : ∀ N : ℕ, pathP.map (pairMap N) = multivariateGaussian 0 (S_pair N))
    (hS_pair_psd : ∀ N : ℕ, (S_pair N).PosSemidef)
    (hS_tend : Tendsto S_pair atTop (𝓝 (Matrix.fromBlocks S₀ 0 0 S₀))) :
    let fE : EuclideanSpace ℝ κ → ℝ := E'.indicator (fun _ ↦ (1 : ℝ))
    Tendsto (fun N : ℕ ↦ ∫ x, fE (ξ₀ x) * fE (ξ₀ (s^[N] x)) ∂pathP)
      atTop (𝓝 ((∫ y, fE y ∂ν) ^ 2)) := by
  intro fE
  have hfE_int : Integrable fE ν :=
    IntegrableOn.integrable_indicator (integrable_const (1 : ℝ)) hE'
  have hfE_meas : Measurable fE := measurable_const.indicator hE'
  have hf_bd : ∀ z, |fE z| ≤ 1 := fun z ↦ by
    dsimp only [fE]; by_cases hz : z ∈ E' <;> simp [Set.indicator, hz]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg_bd, hg_err⟩ := exists_bounded_continuous_l1_approx ν hE' (by positivity : 0 < ε / 5)
  have hG_tend := tendsto_mulSumBCF_integral hS₀_psd hν_law hpair_meas hpair_proj₁ hpair_proj₂
    hS_pair_law hS_pair_psd hS_tend g hg_bd
  have hint_sq_diff := abs_sq_integral_sub_sq_integral_le hfE_int (g.integrable ν) hf_bd hg_bd
    hg_err
  filter_upwards [(Metric.tendsto_nhds.mp hG_tend) (ε / 5) (by positivity)] with N hN
  rw [Real.dist_eq] at hN ⊢
  have h1 := norm_integral_mul_sub_le hξ₀_meas hs_meas hmap0 hshift_law hfE_meas
    g.continuous.measurable hf_bd hg_bd hg_err N
  have t1 := abs_sub_le (∫ x, fE (ξ₀ x) * fE (ξ₀ (s^[N] x)) ∂pathP)
    (∫ x, g (ξ₀ x) * g (ξ₀ (s^[N] x)) ∂pathP) ((∫ y, fE y ∂ν) ^ 2)
  have t2 := abs_sub_le (∫ x, g (ξ₀ x) * g (ξ₀ (s^[N] x)) ∂pathP)
    ((∫ y, g y ∂ν) ^ 2) ((∫ y, fE y ∂ν) ^ 2)
  linarith

private lemma tendsto_measure_inter_shift_of_gaussian_cov_tendsto_zero {ι Ω : Type*}
    [Finite ι] [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)}
    {Γ : ℤ → Matrix ι ι ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (htend : ∀ i j, Tendsto (fun k : ℕ ↦ Γ (k : ℤ) i j) atTop (𝓝 0))
    (hstat : IsStationaryProcess Y P)
    {B : Set (ℕ → (ι → ℝ))} (hB : B ∈ prefixCylinderSet (ι → ℝ)) :
    Tendsto (fun N : ℕ ↦
        (TauCeti.Probability.pathLaw P Y).real
          (B ∩ (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹' B))
      atTop (𝓝 ((TauCeti.Probability.pathLaw P Y).real B ^ 2)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have := isProbabilityMeasure_of_gaussian_seq hG
  let pathP := TauCeti.Probability.pathLaw P Y
  have hpath_meas : AEMeasurable (fun ω n ↦ Y n ω) P := hstat.aemeasurable_path
  have : IsProbabilityMeasure pathP := by
    rw [show pathP = TauCeti.Probability.pathLaw P Y from rfl, TauCeti.Probability.pathLaw_def]
    infer_instance
  obtain ⟨m, E, hE, rfl⟩ := hB
  let eFin : (Fin m → (ι → ℝ)) ≃ EuclideanSpace ℝ (Fin m × ι) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun p : Fin m × ι ↦ v p.1 p.2)
      invFun := fun x t i ↦ x (t, i)
      left_inv := fun _ ↦ by ext t i; rfl
      right_inv := fun _ ↦ by ext p; rfl }
  have heFin_meas : Measurable eFin :=
    (EuclideanSpace.equiv (Fin m × ι) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  have heFin_symm_meas : Measurable eFin.symm :=
    Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (t, i)).continuous.measurable
  let E' : Set (EuclideanSpace ℝ (Fin m × ι)) := eFin.symm ⁻¹' E
  have hE' : MeasurableSet E' := hE.preimage heFin_symm_meas
  let ξ₀ : (ℕ → (ι → ℝ)) → EuclideanSpace ℝ (Fin m × ι) :=
    fun x ↦ eFin (TauCeti.Probability.prefixProj (ι → ℝ) m x)
  have hξ₀_meas : Measurable ξ₀ := heFin_meas.comp (TauCeti.Probability.measurable_prefixProj m)
  let ν : Measure (EuclideanSpace ℝ (Fin m × ι)) := pathP.map ξ₀
  have : IsProbabilityMeasure ν := inferInstance
  let S₀ : Matrix (Fin m × ι) (Fin m × ι) ℝ :=
    Matrix.of fun p q ↦ Γ ((p.1.1 : ℤ) - q.1.1) p.2 q.2
  have hlaw0 := hasLaw_toLp_of_gaussian_cov hG hmean hcov (fun t : Fin m ↦ t.1)
  have hν_law : ν = multivariateGaussian 0 S₀ := by
    have hcomp : ξ₀ ∘ (fun ω n ↦ Y n ω) =
        fun ω ↦ WithLp.toLp 2 (fun p : Fin m × ι ↦ Y p.1.1 ω p.2) := by
      ext ω p; rfl
    change pathP.map ξ₀ = multivariateGaussian 0 S₀
    rw [show pathP = TauCeti.Probability.pathLaw P Y from rfl, TauCeti.Probability.pathLaw_def,
      AEMeasurable.map_map_of_aemeasurable hξ₀_meas.aemeasurable hpath_meas, hcomp]
    exact hlaw0.2.1
  have hS₀_psd : S₀.PosSemidef := hlaw0.2.2
  let fE : EuclideanSpace ℝ (Fin m × ι) → ℝ := E'.indicator (fun _ ↦ (1 : ℝ))
  let pairMap (N : ℕ) (x : ℕ → (ι → ℝ)) : EuclideanSpace ℝ ((Fin m × ι) ⊕ (Fin m × ι)) :=
    WithLp.toLp 2 (Sum.elim (ξ₀ x) (ξ₀ ((TauCeti.Probability.shift (ι → ℝ))^[N] x)))
  have hpair_meas : ∀ N, Measurable (pairMap N) := fun N ↦
    (EuclideanSpace.equiv ((Fin m × ι) ⊕ (Fin m × ι)) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun s ↦ match s with
        | Sum.inl p => (EuclideanSpace.proj (𝕜 := ℝ) p).continuous.measurable.comp hξ₀_meas
        | Sum.inr q => (EuclideanSpace.proj (𝕜 := ℝ) q).continuous.measurable.comp
            (hξ₀_meas.comp (TauCeti.Probability.measurable_shift_iterate N)))
  have hshift_law : ∀ N : ℕ,
      pathP.map (fun x ↦ ξ₀ ((TauCeti.Probability.shift (ι → ℝ))^[N] x)) = ν := fun N ↦ by
    change pathP.map (ξ₀ ∘ (TauCeti.Probability.shift (ι → ℝ))^[N]) = pathP.map ξ₀
    rw [← Measure.map_map hξ₀_meas (TauCeti.Probability.measurable_shift_iterate N),
      (hstat.measurePreserving_shift_iterate N).map_eq]
  have hlim := tendsto_integral_indicator_pair_of_weak hE' hξ₀_meas rfl
    TauCeti.Probability.measurable_shift_iterate hshift_law hS₀_psd hν_law
    hpair_meas (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun N ↦ (pairMap_law_of_gaussian_cov hG hmean hcov hstat m N).1)
    (fun N ↦ (pairMap_law_of_gaussian_cov hG hmean hcov hstat m N).2)
    (tendsto_pairBlockCov_shift hcov htend m)
  have hB_eq : pathP.real (TauCeti.Probability.prefixProj (ι → ℝ) m ⁻¹' E) = ∫ y, fE y ∂ν := by
    have h1 : pathP.real (TauCeti.Probability.prefixProj (ι → ℝ) m ⁻¹' E) = ν.real E' := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply hξ₀_meas hE']
      rfl
    have h2 : ∫ y, fE y ∂ν = ν.real E' := by
      rw [show fE = E'.indicator (1 : EuclideanSpace ℝ (Fin m × ι) → ℝ) from rfl,
        integral_indicator_one hE']
    exact h1.trans h2.symm
  have hBN_eq : ∀ N : ℕ,
      pathP.real ((TauCeti.Probability.prefixProj (ι → ℝ) m ⁻¹' E) ∩
          (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹'
            (TauCeti.Probability.prefixProj (ι → ℝ) m ⁻¹' E)) =
        ∫ x, fE (ξ₀ x) * fE (ξ₀ ((TauCeti.Probability.shift (ι → ℝ))^[N] x)) ∂pathP := by
    intro N
    let S₁ := TauCeti.Probability.prefixProj (ι → ℝ) m ⁻¹' E
    let S₂ := (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹' S₁
    have hS₁ : MeasurableSet S₁ := hE.preimage (TauCeti.Probability.measurable_prefixProj m)
    have hS₂ : MeasurableSet S₂ := hS₁.preimage (TauCeti.Probability.measurable_shift_iterate N)
    have hprod_ind :
        (fun x ↦ fE (ξ₀ x) * fE (ξ₀ ((TauCeti.Probability.shift (ι → ℝ))^[N] x))) =
          (S₁ ∩ S₂).indicator (1 : (ℕ → (ι → ℝ)) → ℝ) := by
      ext x
      have hx₁ : ξ₀ x ∈ E' ↔ x ∈ S₁ := by simp [E', ξ₀, S₁]
      have hx₂ : ξ₀ ((TauCeti.Probability.shift (ι → ℝ))^[N] x) ∈ E' ↔ x ∈ S₂ := by
        simp [E', ξ₀, S₁, S₂]
      by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> simp [fE, Set.indicator, hx₁, hx₂, h1, h2]
    rw [hprod_ind, integral_indicator_one (hS₁.inter hS₂)]
  change Tendsto (fun N : ℕ ↦
      pathP.real ((TauCeti.Probability.prefixProj (ι → ℝ) m ⁻¹' E) ∩
        (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹'
          (TauCeti.Probability.prefixProj (ι → ℝ) m ⁻¹' E)))
    atTop (𝓝 (pathP.real (TauCeti.Probability.prefixProj (ι → ℝ) m ⁻¹' E) ^ 2))
  simpa only [hB_eq, hBN_eq] using hlim

/-- **Maruyama's Ergodicity Theorem for Stationary Centered Gaussian Vector Sequences**:
if `Y : ℕ → Ω → (ι → ℝ)` is a centered Gaussian sequence with shift-invariant lag covariances
`∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j` satisfying `Γ (k : ℤ) i j → 0` as `k → ∞`
for all `i, j`, then `Y` is an ergodic process (`ProbabilityTheory.IsErgodicProcess`). -/
theorem isErgodicProcess_of_gaussian_cov_tendsto_zero {ι Ω : Type*} [Finite ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (htend : ∀ i j, Tendsto (fun k : ℕ ↦ Γ (k : ℤ) i j) atTop (𝓝 0)) :
    IsErgodicProcess Y P := by
  have := isProbabilityMeasure_of_gaussian_seq hG
  have hstat := isStationaryProcess_of_gaussian_cov hG hmean hcov
  refine ⟨hstat.aemeasurable, Ergodic.of_preimage_eq hstat.measurePreserving_shift ?_⟩
  let pathP := TauCeti.Probability.pathLaw P Y
  have : IsProbabilityMeasure pathP := by
    rw [show pathP = TauCeti.Probability.pathLaw P Y from rfl, TauCeti.Probability.pathLaw_def]
    infer_instance
  intro A hA hA_inv
  have hA_iter : ∀ N : ℕ, (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹' A = A := fun N ↦ by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ', Set.preimage_comp, hA_inv, ih]
  have hA_prob_sq : pathP.real A = pathP.real A ^ 2 := by
    have h_abs : ∀ ε > 0, |pathP.real A - pathP.real A ^ 2| ≤ ε := fun ε hε ↦ by
      have hε' : 0 < ENNReal.ofReal (ε / 5) := ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨B, hB_mem, hB_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
        (μ := pathP) (isSetAlgebra_prefixCylinderSet (ι → ℝ)).isSetRing
        ⟨{Set.univ}, countable_singleton _, fun s hs ↦ by
          obtain rfl := Set.mem_singleton_iff.mp hs
          exact ⟨0, Set.univ, MeasurableSet.univ, rfl⟩, by simp⟩
        (measurableSpace_pi_eq_generateFrom_prefixCylinderSet (ι → ℝ)) hA hε'
      have hB_meas : MeasurableSet B := by
        obtain ⟨m, E, hE, rfl⟩ := hB_mem
        exact hE.preimage (TauCeti.Probability.measurable_prefixProj m)
      have hB_lt_real : pathP.real (B ∆ A) < ε / 5 := by
        have h1 : pathP (B ∆ A) < ENNReal.ofReal (ε / 5) := hB_lt
        rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 5)]
        exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h1
      have hAB_diff : |pathP.real A - pathP.real B| ≤ pathP.real (B ∆ A) := by
        have h1 : pathP.real A ≤ pathP.real B + pathP.real (B ∆ A) := by
          refine (measureReal_mono (fun x hx ↦ ?_)).trans (measureReal_union_le B (B ∆ A))
          by_cases hxB : x ∈ B <;> simp [symmDiff, hx, hxB]
        have h2 : pathP.real B ≤ pathP.real A + pathP.real (B ∆ A) := by
          refine (measureReal_mono (fun x hx ↦ ?_)).trans (measureReal_union_le A (B ∆ A))
          by_cases hxA : x ∈ A <;> simp [symmDiff, hx, hxA]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hmix := tendsto_measure_inter_shift_of_gaussian_cov_tendsto_zero hG hmean hcov htend
        hstat hB_mem
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hmix (ε / 5) (by positivity)).exists
      rw [Real.dist_eq] at hN
      have hN_inter : |pathP.real A -
          pathP.real (B ∩ (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹' B)| ≤
            2 * pathP.real (B ∆ A) := by
        let sN := (TauCeti.Probability.shift (ι → ℝ))^[N]
        have hsymm_N : pathP.real ((sN ⁻¹' B) ∆ A) = pathP.real (B ∆ A) := by
          have hpre : ((sN ⁻¹' B) ∆ A) = sN ⁻¹' (B ∆ A) := by
            ext x
            have hxA : sN x ∈ A ↔ x ∈ A := by
              rw [← Set.mem_preimage, hA_iter N]
            simp only [Set.mem_symmDiff, Set.mem_preimage, hxA]
          rw [hpre]
          exact (hstat.measurePreserving_shift_iterate N).measureReal_preimage
            (hB_meas.symmDiff hA).nullMeasurableSet
        have hsymm_inter :
            (A ∆ (B ∩ sN ⁻¹' B)) ⊆ (B ∆ A) ∪ ((sN ⁻¹' B) ∆ A) := by
          intro x hx
          rcases hx with ⟨hxA, hnot⟩ | ⟨⟨hxB, _⟩, hxA⟩
          · by_cases hxB : x ∈ B
            · exact Or.inr (Or.inr ⟨hxA, fun h ↦ hnot ⟨hxB, h⟩⟩)
            · exact Or.inl (Or.inr ⟨hxA, hxB⟩)
          · exact Or.inl (Or.inl ⟨hxB, hxA⟩)
        have h_diff_bound : |pathP.real A - pathP.real (B ∩ sN ⁻¹' B)| ≤
            pathP.real (A ∆ (B ∩ sN ⁻¹' B)) := by
          have h1 : pathP.real A ≤ pathP.real (B ∩ sN ⁻¹' B) + pathP.real (A ∆ (B ∩ sN ⁻¹' B)) := by
            refine (measureReal_mono (fun x hx ↦ ?_)).trans (measureReal_union_le _ _)
            by_cases hxi : x ∈ B ∩ sN ⁻¹' B <;> simp [symmDiff, hx, hxi]
          have h2 :
              pathP.real (B ∩ sN ⁻¹' B) ≤ pathP.real A + pathP.real (A ∆ (B ∩ sN ⁻¹' B)) := by
            refine (measureReal_mono (fun x hx ↦ ?_)).trans (measureReal_union_le _ _)
            by_cases hxA : x ∈ A <;> simp [symmDiff, hx, hxA]
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        calc |pathP.real A - pathP.real (B ∩ sN ⁻¹' B)|
            ≤ pathP.real (A ∆ (B ∩ sN ⁻¹' B)) := h_diff_bound
          _ ≤ pathP.real ((B ∆ A) ∪ ((sN ⁻¹' B) ∆ A)) := measureReal_mono hsymm_inter
          _ ≤ pathP.real (B ∆ A) + pathP.real ((sN ⁻¹' B) ∆ A) := measureReal_union_le _ _
          _ = 2 * pathP.real (B ∆ A) := by rw [hsymm_N]; ring
      have hsq_diff : |pathP.real B ^ 2 - pathP.real A ^ 2| ≤ 2 * pathP.real (B ∆ A) := by
        have hB1 : pathP.real B ≤ 1 := measureReal_le_one
        have hA1 : pathP.real A ≤ 1 := measureReal_le_one
        have hsum_le : |pathP.real B + pathP.real A| ≤ 2 := by
          rw [abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]; linarith
        calc |pathP.real B ^ 2 - pathP.real A ^ 2|
            = |pathP.real A - pathP.real B| * |pathP.real B + pathP.real A| := by
              rw [← abs_mul, abs_sub_comm]; congr 1; ring
          _ ≤ pathP.real (B ∆ A) * 2 :=
              mul_le_mul hAB_diff hsum_le (abs_nonneg _) measureReal_nonneg
          _ = 2 * pathP.real (B ∆ A) := by ring
      have h_strict : |pathP.real A - pathP.real A ^ 2| < ε := calc
        |pathP.real A - pathP.real A ^ 2|
            ≤ |pathP.real A - pathP.real (B ∩ (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹' B)| +
              |pathP.real (B ∩ (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹' B) - pathP.real B ^ 2| +
              |pathP.real B ^ 2 - pathP.real A ^ 2| := by
                have t1 := abs_sub_le (pathP.real A)
                  (pathP.real (B ∩ (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹' B))
                  (pathP.real A ^ 2)
                have t2 := abs_sub_le
                  (pathP.real (B ∩ (TauCeti.Probability.shift (ι → ℝ))^[N] ⁻¹' B))
                  (pathP.real B ^ 2) (pathP.real A ^ 2)
                linarith
        _ < 2 * (ε / 5) + ε / 5 + 2 * (ε / 5) := by linarith
        _ = ε := by ring
      exact h_strict.le
    by_contra hne
    have hpos : 0 < |pathP.real A - pathP.real A ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [h_abs (|pathP.real A - pathP.real A ^ 2| / 2) (by positivity)]
  have h01 : pathP.real A = 0 ∨ pathP.real A = 1 := by
    have hmul : pathP.real A * (pathP.real A - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rw [eventuallyEmptyOrUniv_iff]
  rcases h01 with h0 | h1
  · right
    rw [ae_iff]
    have h0' : pathP A = 0 := by
      rw [Measure.real] at h0
      exact (ENNReal.toReal_eq_zero_iff (pathP A)).mp h0 |>.resolve_right (measure_ne_top pathP A)
    change pathP {x | ¬x ∉ A} = 0
    simpa [not_not] using h0'
  · left
    have h1' : pathP A = 1 := by
      rw [Measure.real] at h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top pathP A), h1, ENNReal.ofReal_one]
    change ∀ᵐ x ∂pathP, x ∈ A
    exact (mem_ae_iff_prob_eq_one hA).mpr h1'

/-- **Maruyama's Ergodicity Theorem (Scalar Gaussian Sequence)**: if `X : ℕ → Ω → ℝ` is a
centered Gaussian sequence with shift-invariant autocovariance
`∫ ω, X m ω * X n ω ∂P = r |m - n|` satisfying `r k → 0` as `k → ∞`, then `X` is an ergodic
process (`ProbabilityTheory.IsErgodicProcess`). -/
theorem isErgodicProcess_real_of_gaussian_cov_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ X (idx t) ω) P)
    (hmean : ∀ n, ∫ ω, X n ω ∂P = 0)
    (hcov : ∀ m n, ∫ ω, X m ω * X n ω ∂P = r (Int.natAbs ((m : ℤ) - n)))
    (htend : Tendsto r atTop (𝓝 0)) :
    IsErgodicProcess X P := by
  let Y : ℕ → Ω → (Unit → ℝ) := fun n ω _ ↦ X n ω
  let Γ : ℤ → Matrix Unit Unit ℝ := fun h _ _ ↦ r h.natAbs
  let e : (Unit → ℝ) ≃ᵐ ℝ :=
    { toFun := fun v ↦ v ()
      invFun := fun x _ ↦ x
      left_inv := fun v ↦ by ext ⟨⟩; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_apply ()
      measurable_invFun := Measurable.of_eval fun _ ↦ measurable_id }
  let Φ : (ℕ → (Unit → ℝ)) ≃ᵐ (ℕ → ℝ) :=
    { toFun := fun x n ↦ e (x n)
      invFun := fun y n ↦ e.symm (y n)
      left_inv := fun x ↦ by ext n ⟨⟩; rfl
      right_inv := fun y ↦ by ext n; rfl
      measurable_toFun := Measurable.of_eval fun n ↦ e.measurable.comp (measurable_pi_apply n)
      measurable_invFun :=
        Measurable.of_eval fun n ↦ e.symm.measurable.comp (measurable_pi_apply n) }
  have hGY :
      ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P :=
    fun k idx ↦ (hG k idx).map (liftFinUnit k)
  have hErgY : IsErgodicProcess Y P :=
    isErgodicProcess_of_gaussian_cov_tendsto_zero (Γ := Γ) hGY (fun n _ ↦ hmean n)
      (fun m n _ _ ↦ hcov m n) (fun _ _ ↦ (htend.comp tendsto_natCast_atTop_atTop).congr
        fun k ↦ by simp [Γ])
  have haeX : ∀ n, AEMeasurable (X n) P := fun n ↦
    (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable (hG 1 (fun _ ↦ n)).aemeasurable
  refine ⟨haeX, ?_⟩
  have hmp_Φ : MeasurePreserving Φ (TauCeti.Probability.pathLaw P Y)
      (TauCeti.Probability.pathLaw P X) := by
    refine ⟨Φ.measurable, ?_⟩
    rw [TauCeti.Probability.pathLaw_def, TauCeti.Probability.pathLaw_def,
      AEMeasurable.map_map_of_aemeasurable Φ.measurable.aemeasurable
        (AEMeasurable.of_eval hErgY.1)]
    rfl
  have hcomm :
      Function.Semiconj Φ (TauCeti.Probability.shift (Unit → ℝ))
        (TauCeti.Probability.shift ℝ) :=
    fun _ ↦ rfl
  exact hmp_Φ.ergodic_of_ergodic_semiconj hErgY.ergodic_shift TauCeti.Probability.measurable_shift
    hcomm

/-- **1-indexed Pointwise Ergodic Theorem**: for any ergodic process `X : ℕ → Ω → α` on a
probability space `(Ω, μ)` and any measurable `f : α → ℝ` with `f ∘ X 0` integrable, the
1-indexed Cesàro averages `N⁻¹ * ∑ k ∈ Finset.Icc 1 N, f (X k ω)` converge `μ`-almost
everywhere to `∫ ω', f (X 0 ω') ∂μ`. -/
theorem IsErgodicProcess.ae_tendsto_inv_mul_sum_Icc_integral {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsErgodicProcess X μ) {f : α → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f (X k ω)) atTop
      (𝓝 (∫ ω', f (X 0 ω') ∂μ)) := by
  filter_upwards [hX.ae_tendsto_cesaro_integral hf hf_int] with ω hω
  have hratio : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have hrew : ∀ᶠ N : ℕ in atTop, ((N + 1 : ℕ) : ℝ) / (N : ℝ) = 1 + (N : ℝ)⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast; field_simp
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hadd
    exact hadd.congr' (by filter_upwards [hrew] with N hN; exact hN.symm)
  have hzero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * f (X 0 ω)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using hinv.mul_const (f (X 0 ω))
  have hlim := ((hratio.mul (hω.comp (tendsto_add_atTop_nat 1))).sub hzero)
  simp only [one_mul, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN10 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : ∑ k ∈ Finset.Icc 1 N, f (X k ω) =
      ∑ k ∈ Finset.range (N + 1), f (X k ω) - f (X 0 ω) := by
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    ring
  simp only [Function.comp_apply]
  rw [hsum]
  field_simp

/-- **Strong law for sample second moments of a Gaussian sequence with decaying covariance**:
under `r k → 0`, `N⁻¹ * ∑ k ∈ Finset.Icc 1 N, (X k ω) ^ 2 → r 0` almost surely. -/
theorem ae_tendsto_inv_mul_sum_Icc_sq_of_gaussian_cov_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ X (idx t) ω) P)
    (hmean : ∀ n, ∫ ω, X n ω ∂P = 0)
    (hcov : ∀ m n, ∫ ω, X m ω * X n ω ∂P = r (Int.natAbs ((m : ℤ) - n)))
    (htend : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (X k ω) ^ 2) atTop
      (𝓝 (r 0)) := by
  have := isProbabilityMeasure_of_gaussian_seq (ι := Unit)
    (Y := fun n ω _ ↦ X n ω) (fun k idx ↦ (hG k idx).map (liftFinUnit k))
  have hErg := isErgodicProcess_real_of_gaussian_cov_tendsto_zero hG hmean hcov htend
  have hX0G : HasGaussianLaw (X 0) P := (hG 1 (fun _ ↦ 0)).eval 0
  have hint : Integrable (fun ω ↦ (X 0 ω) ^ 2) P := hX0G.memLp_two.integrable_sq
  have h0 : ∫ ω', (X 0 ω') ^ 2 ∂P = r 0 := by simpa [sq] using hcov 0 0
  simpa [h0] using hErg.ae_tendsto_inv_mul_sum_Icc_integral (continuous_pow 2).measurable hint

/-- **Strong law for sample fourth moments of a Gaussian sequence with decaying covariance**:
under `r k → 0`, `N⁻¹ * ∑ k ∈ Finset.Icc 1 N, (X k ω) ^ 4 → 3 * (r 0) ^ 2` almost surely. -/
theorem ae_tendsto_inv_mul_sum_Icc_pow_four_of_gaussian_cov_tendsto_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ X (idx t) ω) P)
    (hmean : ∀ n, ∫ ω, X n ω ∂P = 0)
    (hcov : ∀ m n, ∫ ω, X m ω * X n ω ∂P = r (Int.natAbs ((m : ℤ) - n)))
    (htend : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (X k ω) ^ 4) atTop
      (𝓝 (3 * (r 0) ^ 2)) := by
  have := isProbabilityMeasure_of_gaussian_seq (ι := Unit)
    (Y := fun n ω _ ↦ X n ω) (fun k idx ↦ (hG k idx).map (liftFinUnit k))
  have hErg := isErgodicProcess_real_of_gaussian_cov_tendsto_zero hG hmean hcov htend
  have hX0G : HasGaussianLaw (X 0) P := (hG 1 (fun _ ↦ 0)).eval 0
  have hr0_nn : 0 ≤ r 0 := by
    rw [← show ∫ ω', (X 0 ω') ^ 2 ∂P = r 0 by simpa [sq] using hcov 0 0]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hvar0 : Var[X 0; P] = r 0 := by
    rw [variance_of_integral_eq_zero hX0G.aemeasurable (hmean 0)]
    simpa [sq] using hcov 0 0
  have hlaw0 : P.map (X 0) = gaussianReal 0 ⟨r 0, hr0_nn⟩ := by
    rw [hX0G.map_eq_gaussianReal, hmean 0, hvar0]
    congr 1; exact NNReal.coe_injective (Real.coe_toNNReal (r 0) hr0_nn)
  have hint4 : Integrable (fun ω ↦ (X 0 ω) ^ 4) P := by
    have h4 : MemLp (X 0) 4 P := hX0G.memLp (by norm_num)
    have h4' : Integrable (fun ω ↦ ‖X 0 ω‖ ^ (4 : ℝ)) P :=
      h4.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h4'.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hmom4 : ∫ ω', (X 0 ω') ^ 4 ∂P = 3 * (r 0) ^ 2 := by
    rw [← integral_map hX0G.aemeasurable (continuous_pow 4).aestronglyMeasurable, hlaw0]
    have h4 : ∫ x, (x - 0) ^ 4 ∂gaussianReal 0 ⟨r 0, hr0_nn⟩ = 3 * r 0 ^ 2 :=
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 ⟨r 0, hr0_nn⟩
    simpa only [sub_zero] using h4
  simpa [hmom4] using hErg.ae_tendsto_inv_mul_sum_Icc_integral (continuous_pow 4).measurable hint4

end MaruyamaErgodicity

/-! ### 3. Sharpness Witness for Non-Decaying Covariance -/

section SharpnessWitness

/-- **Sharpness of covariance decay for Maruyama's theorem**: the constant-path centered Gaussian
sequence `X n ω = ω` under `gaussianReal 0 1` is strictly stationary with unit autocovariance
`Γ(k) = 1 ⊬ 0`, yet fails to be ergodic. -/
theorem exists_nontrivial_not_isErgodicProcess_gaussian_const :
    ∃ (P : Measure ℝ) (X : ℕ → ℝ → ℝ), Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
      (∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ X (idx t) ω) P) ∧
      (∀ n, ∫ ω, X n ω ∂P = 0) ∧
      (∀ m n, ∫ ω, X m ω * X n ω ∂P = 1) ∧
      IsStationaryProcess X P ∧ ¬ IsErgodicProcess X P := by
  let P : Measure ℝ := gaussianReal 0 1
  let X : ℕ → ℝ → ℝ := fun _ ω ↦ ω
  have hG : ∀ (k : ℕ) (idx : Fin k → ℕ),
      HasGaussianLaw (fun ω (t : Fin k) ↦ X (idx t) ω) P := fun k _ ↦ by
    let L : ℝ →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    have hcomp : L ∘ (fun ω : ℝ ↦ ω) = fun ω (_ : Fin k) ↦ ω := rfl
    rw [← hcomp]
    exact (IsGaussian.hasGaussianLaw_id (μ := P)).map L
  have hmean : ∀ n, ∫ ω, X n ω ∂P = 0 := fun _ ↦ by
    change ∫ ω : ℝ, ω ∂gaussianReal 0 1 = 0
    simp
  have hcov : ∀ m n, ∫ ω, X m ω * X n ω ∂P = 1 := fun _ _ ↦ by
    simpa [X, sq] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hstat : IsStationaryProcess X P :=
    (isStationaryProcess_orbit (MeasurePreserving.id P) measurable_id).congr_ae
      (fun n ↦ .of_forall fun ω ↦ by simp [X])
  refine ⟨P, X, inferInstance, inferInstance, hG, hmean, hcov, hstat, fun hErg ↦ ?_⟩
  have hae := hErg.ae_tendsto_cesaro_integral measurable_id
    (IsGaussian.hasGaussianLaw_id (μ := P)).integrable
  have hae_zero : (id : ℝ → ℝ) =ᵐ[P] 0 := by
    filter_upwards [hae] with ω hω
    have hconst : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, ω = ω := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp [hn0]
    have hω0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 (0 : ℝ)) := by
      simpa [X, hmean 0] using hω
    have hlim : Tendsto (fun _ : ℕ ↦ ω) atTop (𝓝 (0 : ℝ)) := hω0.congr' hconst
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hvar0 : Var[id; P] = 0 := by
    rw [variance_congr hae_zero, variance_zero]
  have hvar1 : Var[id; P] = 1 := by simp [P]
  linarith

end SharpnessWitness

end ProbabilityTheory
