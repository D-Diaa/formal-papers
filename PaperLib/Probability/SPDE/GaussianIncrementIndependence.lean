/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Basic
import PaperLib.Probability.SPDE.GaussianProjectiveProcess
import PaperLib.Probability.SPDE.SkorokhodRiemannL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Variance

/-!
# Independence of Riemann-Integrated Gaussian Increments

Gaussian independence of a time-integrated martingale increment from past evaluations and the
past martingale value, proved by $L^2$ left-Riemann-sum approximation and closure of joint
Gaussian laws under $L^2$ convergence.

## Main declarations

- `PaperLib.ProbabilityTheory.nuclearOU_increment_indep`: independence of the martingale increment
  $\Delta M$ from $(M_s, (Z'(\tau_i, v_i))_i)$ for a continuous Gaussian process $Z'$ satisfying
  an $L^2$ increment bound and orthogonality relations.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section Helpers

private noncomputable abbrev leftGridPtIndep {T : ℝ} {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b)
    (n : ℕ) (k : Fin (n + 1)) : Set.Icc (0 : ℝ) T :=
  ⟨(a : ℝ) + ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ),
    a.2.1.trans (by
      have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
      have hdiv : 0 ≤ ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith),
    (by
      have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
      have hk : ((k : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt.le
      have hdiv : ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith [b.2.2])⟩

private lemma memLp_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_ennreal {κ : Type*} (s : Finset κ) {f : κ → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h := (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [add_zero] using h

private lemma hasGaussianLaw_riemann_approx
    {N Ω : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N}
    (Z' : Set.Icc (0 : ℝ) T → N → Ω → ℝ)
    (hZ'_gauss : ∀ (k : ℕ) (ts : Fin k → Set.Icc (0 : ℝ) T) (xs : Fin k → N),
      HasGaussianLaw (fun ω (j : Fin k) ↦ Z' (ts j) (xs j) ω) P)
    (x : N) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    (m : ℕ) (τ : Fin m → Set.Icc (0 : ℝ) T) (v : Fin m → N) (n : ℕ) :
    HasGaussianLaw (fun (ω : Ω) (j : Fin (m + 2)) ↦
      if h : (j : ℕ) < m then Z' (τ ⟨j, h⟩) (v ⟨j, h⟩) ω
      else if (j : ℕ) = m then
        Z' s x ω - Z' ⟨0, le_rfl, hT.le⟩ x ω -
          (((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            ∑ k : Fin (n + 1),
              Z' (leftGridPtIndep (a := ⟨0, le_rfl, hT.le⟩) (b := s) s.2.1 n k) (A x) ω
      else
        Z' t x ω - Z' s x ω -
          (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            ∑ k : Fin (n + 1), Z' (leftGridPtIndep hst n k) (A x) ω) P := by
  have hs0 : (⟨0, le_rfl, hT.le⟩ : Set.Icc (0 : ℝ) T) ≤ s := s.2.1
  let Ntot : ℕ := m + 3 + (n + 1) + (n + 1)
  let ts : Fin Ntot → Set.Icc (0 : ℝ) T := fun k ↦
    if h1 : (k : ℕ) < m then τ ⟨k, h1⟩
    else if (k : ℕ) = m then ⟨0, le_rfl, hT.le⟩
    else if (k : ℕ) = m + 1 then s
    else if (k : ℕ) = m + 2 then t
    else if h2 : (k : ℕ) < m + 3 + (n + 1) then
      leftGridPtIndep hs0 n ⟨(k : ℕ) - (m + 3), by omega⟩
    else leftGridPtIndep hst n ⟨(k : ℕ) - (m + 3 + (n + 1)), by omega⟩
  let xs : Fin Ntot → N := fun k ↦
    if h1 : (k : ℕ) < m then v ⟨k, h1⟩ else if (k : ℕ) < m + 3 then x else A x
  let proj : Fin Ntot → (Fin Ntot → ℝ) →L[ℝ] ℝ := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Ntot ↦ ℝ) k
  let L : (Fin Ntot → ℝ) →L[ℝ] (Fin (m + 2) → ℝ) := ContinuousLinearMap.pi fun j ↦
    if h : (j : ℕ) < m then proj ⟨j, by omega⟩
    else if (j : ℕ) = m then
      proj ⟨m + 1, by omega⟩ - proj ⟨m, by omega⟩ -
        (((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) •
          ∑ k : Fin (n + 1), proj ⟨m + 3 + k, by omega⟩
    else
      proj ⟨m + 2, by omega⟩ - proj ⟨m + 1, by omega⟩ -
        (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) •
          ∑ k : Fin (n + 1), proj ⟨m + 3 + (n + 1) + k, by omega⟩
  have hts_s : ∀ k : Fin (n + 1), ts ⟨m + 3 + k, by omega⟩ = leftGridPtIndep hs0 n k := fun k ↦ by
    have h1 : ¬(m + 3 + (k : ℕ) < m) := by omega
    have h2 : m + 3 + (k : ℕ) ≠ m := by omega
    have h3 : m + 3 + (k : ℕ) ≠ m + 1 := by omega
    have h4 : m + 3 + (k : ℕ) ≠ m + 2 := by omega
    have h5 : m + 3 + (k : ℕ) < m + 3 + (n + 1) := by omega
    simp [ts, h1, h2, h3, h4, h5]
  have hts_st : ∀ k : Fin (n + 1),
      ts ⟨m + 3 + (n + 1) + k, by omega⟩ = leftGridPtIndep hst n k := fun k ↦ by
    have h1 : ¬(m + 3 + (n + 1) + (k : ℕ) < m) := by omega
    have h2 : m + 3 + (n + 1) + (k : ℕ) ≠ m := by omega
    have h3 : m + 3 + (n + 1) + (k : ℕ) ≠ m + 1 := by omega
    have h4 : m + 3 + (n + 1) + (k : ℕ) ≠ m + 2 := by omega
    have h5 : ¬(m + 3 + (n + 1) + (k : ℕ) < m + 3 + (n + 1)) := by omega
    simp [ts, h1, h2, h3, h4, h5]
  have hxs_s : ∀ k : Fin (n + 1), xs ⟨m + 3 + k, by omega⟩ = A x := fun k ↦ by
    have h1 : ¬(m + 3 + (k : ℕ) < m) := by omega
    have h2 : ¬(m + 3 + (k : ℕ) < m + 3) := by omega
    simp [xs, h1, h2]
  have hxs_st : ∀ k : Fin (n + 1), xs ⟨m + 3 + (n + 1) + k, by omega⟩ = A x := fun k ↦ by
    have h1 : ¬(m + 3 + (n + 1) + (k : ℕ) < m) := by omega
    have h2 : ¬(m + 3 + (n + 1) + (k : ℕ) < m + 3) := by omega
    simp [xs, h1, h2]
  have hcomp : (fun (ω : Ω) (j : Fin (m + 2)) ↦
      if h : (j : ℕ) < m then Z' (τ ⟨j, h⟩) (v ⟨j, h⟩) ω
      else if (j : ℕ) = m then
        Z' s x ω - Z' ⟨0, le_rfl, hT.le⟩ x ω -
          (((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            ∑ k : Fin (n + 1), Z' (leftGridPtIndep hs0 n k) (A x) ω
      else
        Z' t x ω - Z' s x ω -
          (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            ∑ k : Fin (n + 1), Z' (leftGridPtIndep hst n k) (A x) ω) =
      fun ω ↦ L (fun k ↦ Z' (ts k) (xs k) ω) := by
    ext ω j
    dsimp only [L, ContinuousLinearMap.pi_apply]
    split_ifs with h1 h2
    · simp [proj, ts, xs, h1]
    · simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, proj,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hts0 : ts ⟨m, by omega⟩ = ⟨0, le_rfl, hT.le⟩ := by simp [ts]
      have hxs0 : xs ⟨m, by omega⟩ = x := by simp [xs]
      have htss : ts ⟨m + 1, by omega⟩ = s := by simp [ts]
      have hxss : xs ⟨m + 1, by omega⟩ = x := by simp [xs]
      rw [hts0, hxs0, htss, hxss]
      congr 2
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hts_s k, hxs_s k]
    · simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, proj,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have htss : ts ⟨m + 1, by omega⟩ = s := by simp [ts]
      have hxss : xs ⟨m + 1, by omega⟩ = x := by simp [xs]
      have htst : ts ⟨m + 2, by omega⟩ = t := by simp [ts]
      have hxst : xs ⟨m + 2, by omega⟩ = x := by simp [xs]
      rw [htss, hxss, htst, hxst]
      congr 2
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hts_st k, hxs_st k]
  rw [hcomp]
  exact (hZ'_gauss Ntot ts xs).map_fun L

end Helpers

/-- Independence of the martingale increment `ΔM` from `(Ms, (Z' (τ i) (v i))_{i})` for a continuous
Gaussian process `Z'` satisfying an `L²` increment bound and orthogonality relations. -/
theorem nuclearOU_increment_indep
    {N Ω : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N}
    (Z' : Set.Icc (0 : ℝ) T → N → Ω → ℝ)
    (hZ'_cont : ∀ x ω, Continuous (fun t ↦ Z' t x ω))
    (hZ'_joint : ∀ x, Measurable (Function.uncurry fun t ω ↦ Z' t x ω))
    (hZ'_mem : ∀ t x, MemLp (Z' t x) 2 P)
    (hZ'_gauss : ∀ (k : ℕ) (ts : Fin k → Set.Icc (0 : ℝ) T) (xs : Fin k → N),
      HasGaussianLaw (fun ω (j : Fin k) ↦ Z' (ts j) (xs j) ω) P)
    (x : N) {C : ℝ} (hC : 0 ≤ C)
    (hZ'_inc : ∀ s t, ∫ ω, (Z' s (A x) ω - Z' t (A x) ω) ^ 2 ∂P ≤ C * |(s : ℝ) - (t : ℝ)|)
    (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    (m : ℕ) (τ : Fin m → Set.Icc (0 : ℝ) T) (v : Fin m → N)
    (hΔM_mean : ∫ ω, (Z' t x ω - Z' s x ω -
      ∫ r in (s : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r) ∂P = 0)
    (horth_past : ∀ i : Fin m, ∫ ω, Z' (τ i) (v i) ω * (Z' t x ω - Z' s x ω -
      ∫ r in (s : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r) ∂P = 0)
    (horth_Ms : ∫ ω, (Z' s x ω - Z' ⟨0, le_rfl, hT.le⟩ x ω -
      ∫ r in (0 : ℝ)..(s : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r) *
      (Z' t x ω - Z' s x ω -
        ∫ r in (s : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r) ∂P = 0) :
    let Ms : Ω → ℝ := fun ω ↦ Z' s x ω - Z' ⟨0, le_rfl, hT.le⟩ x ω -
      ∫ r in (0 : ℝ)..(s : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r
    let ΔM : Ω → ℝ := fun ω ↦ Z' t x ω - Z' s x ω -
      ∫ r in (s : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r
    let Pvec : Ω → Fin m → ℝ := fun ω i ↦ Z' (τ i) (v i) ω
    IndepFun (fun (ω : Ω) (i : Option (Fin m)) ↦ Option.elim i (Ms ω) (Pvec ω)) ΔM P := by
  intro Ms ΔM Pvec
  have hZ'_meas : ∀ (u : Set.Icc (0 : ℝ) T) (y : N), Measurable (Z' u y) := fun u y ↦
    (hZ'_joint y).comp (measurable_const.prodMk measurable_id)
  have hs0 : (⟨0, le_rfl, hT.le⟩ : Set.Icc (0 : ℝ) T) ≤ s := s.2.1
  have hJs := SkorokhodRiemann.tendsto_L2_leftRiemannSum_continuous hT ⟨0, le_rfl, hT.le⟩ s hs0
    (fun u ↦ Z' u (A x)) (hZ'_cont (A x)) (hZ'_joint (A x)) (fun u ↦ hZ'_mem u (A x)) hC hZ'_inc
  have hJst := SkorokhodRiemann.tendsto_L2_leftRiemannSum_continuous hT s t hst
    (fun u ↦ Z' u (A x)) (hZ'_cont (A x)) (hZ'_joint (A x)) (fun u ↦ hZ'_mem u (A x)) hC hZ'_inc
  dsimp only at hJs hJst
  let Ms_n : ℕ → Ω → ℝ := fun n ω ↦ Z' s x ω - Z' ⟨0, le_rfl, hT.le⟩ x ω -
    (((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
      ∑ k : Fin (n + 1), Z' (leftGridPtIndep hs0 n k) (A x) ω
  let ΔM_n : ℕ → Ω → ℝ := fun n ω ↦ Z' t x ω - Z' s x ω -
    (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
      ∑ k : Fin (n + 1), Z' (leftGridPtIndep hst n k) (A x) ω
  have hMs_meas : Measurable Ms :=
    ((hZ'_meas s x).sub (hZ'_meas ⟨0, le_rfl, hT.le⟩ x)).sub hJs.1
  have hΔM_meas : Measurable ΔM := ((hZ'_meas t x).sub (hZ'_meas s x)).sub hJst.1
  have hMs_mem : MemLp Ms 2 P := ((hZ'_mem s x).sub (hZ'_mem ⟨0, le_rfl, hT.le⟩ x)).sub hJs.2.1
  have hΔM_mem : MemLp ΔM 2 P := ((hZ'_mem t x).sub (hZ'_mem s x)).sub hJst.2.1
  have hMs_n_mem : ∀ n, MemLp (Ms_n n) 2 P := fun n ↦
    ((hZ'_mem s x).sub (hZ'_mem ⟨0, le_rfl, hT.le⟩ x)).sub
      ((memLp_finset_sum_real Finset.univ fun k _ ↦
        hZ'_mem (leftGridPtIndep hs0 n k) (A x)).const_mul _)
  have hΔM_n_mem : ∀ n, MemLp (ΔM_n n) 2 P := fun n ↦
    ((hZ'_mem t x).sub (hZ'_mem s x)).sub
      ((memLp_finset_sum_real Finset.univ fun k _ ↦
        hZ'_mem (leftGridPtIndep hst n k) (A x)).const_mul _)
  have hMs_tend : Tendsto (fun n ↦ eLpNorm (fun ω ↦ Ms_n n ω - Ms ω) 2 P) atTop (𝓝 0) := by
    refine hJs.2.2.congr fun n ↦ ?_
    have hneg : (fun ω ↦ Ms_n n ω - Ms ω) = -(fun ω ↦
        (((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            (∑ k : Fin (n + 1), Z' (leftGridPtIndep hs0 n k) (A x) ω) -
          ∫ r in (0 : ℝ)..(s : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r) := by
      ext ω; dsimp only [Ms_n, Ms, Pi.neg_apply]; ring
    rw [hneg, eLpNorm_neg]
  have hΔM_tend : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ΔM_n n ω - ΔM ω) 2 P) atTop (𝓝 0) := by
    refine hJst.2.2.congr fun n ↦ ?_
    have hneg : (fun ω ↦ ΔM_n n ω - ΔM ω) = -(fun ω ↦
        (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            (∑ k : Fin (n + 1), Z' (leftGridPtIndep hst n k) (A x) ω) -
          ∫ r in (s : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r) := by
      ext ω; dsimp only [ΔM_n, ΔM, Pi.neg_apply]; ring
    rw [hneg, eLpNorm_neg]
  let W : Ω → Fin (m + 2) → ℝ := fun ω j ↦
    if h : (j : ℕ) < m then Pvec ω ⟨j, h⟩ else if (j : ℕ) = m then Ms ω else ΔM ω
  let Wn : ℕ → Ω → Fin (m + 2) → ℝ := fun n ω j ↦
    if h : (j : ℕ) < m then Pvec ω ⟨j, h⟩ else if (j : ℕ) = m then Ms_n n ω else ΔM_n n ω
  have hWn_gauss : ∀ n : ℕ, HasGaussianLaw (Wn n) P :=
    hasGaussianLaw_riemann_approx hT Z' hZ'_gauss x s t hst m τ v
  have hW_meas : AEMeasurable W P := by
    refine (measurable_pi_iff.mpr fun j ↦ ?_).aemeasurable
    dsimp only [W]
    split_ifs with h1 h2
    · exact hZ'_meas (τ ⟨j, h1⟩) (v ⟨j, h1⟩)
    · exact hMs_meas
    · exact hΔM_meas
  have hW_mem : MemLp W 2 P := by
    change eLpNorm W 2 P < ∞
    refine lt_of_le_of_lt (SkorokhodRiemann.eLpNorm_pi_le_sum fun j ↦ ?_)
      (ENNReal.sum_lt_top.mpr fun j _ ↦ ?_)
    · dsimp only [W]; split_ifs with h1 h2
      · exact (hZ'_meas _ _).aestronglyMeasurable
      · exact hMs_mem.aestronglyMeasurable
      · exact hΔM_mem.aestronglyMeasurable
    · dsimp only [W]; split_ifs with h1 h2
      · exact (hZ'_mem _ _).eLpNorm_lt_top
      · exact hMs_mem.eLpNorm_lt_top
      · exact hΔM_mem.eLpNorm_lt_top
  have hW_tend : Tendsto (fun n ↦ eLpNorm (fun ω ↦ Wn n ω - W ω) 2 P) atTop (𝓝 0) := by
    have hcoord : ∀ j : Fin (m + 2),
        Tendsto (fun n ↦ eLpNorm (fun ω ↦ Wn n ω j - W ω j) 2 P) atTop (𝓝 0) := by
      intro j; dsimp only [Wn, W]
      split_ifs with h1 h2
      · simp
      · exact hMs_tend
      · exact hΔM_tend
    have hsum0 : Tendsto (fun n ↦ ∑ j : Fin (m + 2),
        eLpNorm (fun ω ↦ Wn n ω j - W ω j) 2 P) atTop (𝓝 0) :=
      tendsto_finset_sum_ennreal Finset.univ fun j _ ↦ hcoord j
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0 (fun _ ↦ bot_le)
      fun n ↦ SkorokhodRiemann.eLpNorm_pi_le_sum fun j ↦ by
        dsimp only [Wn, W, Pi.sub_apply]; split_ifs with h1 h2
        · exact ((hZ'_mem _ _).sub (hZ'_mem _ _)).aestronglyMeasurable
        · exact ((hMs_n_mem n).sub hMs_mem).aestronglyMeasurable
        · exact ((hΔM_n_mem n).sub hΔM_mem).aestronglyMeasurable
  have hW_gauss : HasGaussianLaw W P :=
    GaussianProjective.hasGaussianLaw_of_tendsto_L2 hWn_gauss hW_meas hW_mem hW_tend
  let Q : (Fin (m + 2) → ℝ) →L[ℝ] ((Option (Fin m) → ℝ) × (Unit → ℝ)) :=
    (ContinuousLinearMap.pi fun i : Option (Fin m) ↦
      match i with
      | none => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) ↦ ℝ) ⟨m, by omega⟩
      | some k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) ↦ ℝ)
          ⟨k, by omega⟩).prod
    (ContinuousLinearMap.pi fun _ : Unit ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) ↦ ℝ) ⟨m + 1, by omega⟩)
  have hQW : (fun ω ↦ Q (W ω)) =
      fun ω ↦ (fun i : Option (Fin m) ↦ Option.elim i (Ms ω) (Pvec ω), fun _ : Unit ↦ ΔM ω) := by
    ext ω i
    · rcases i with _ | k
      · simp [Q, W]
      · simp [Q, W, k.isLt]
    · simp [Q, W]
  have hjoint : HasGaussianLaw
      (fun ω ↦ (fun i : Option (Fin m) ↦ Option.elim i (Ms ω) (Pvec ω), fun _ : Unit ↦ ΔM ω)) P :=
    hQW ▸ hW_gauss.map_fun Q
  have hindep_pair : IndepFun (fun (ω : Ω) (i : Option (Fin m)) ↦ Option.elim i (Ms ω) (Pvec ω))
      (fun (ω : Ω) (_ : Unit) ↦ ΔM ω) P := by
    refine hjoint.indepFun_of_covariance_eval fun i _ ↦ ?_
    rcases i with _ | k
    · simp only [Option.elim_none]
      rw [covariance_eq_sub hMs_mem hΔM_mem, hΔM_mean, mul_zero, sub_zero]
      exact horth_Ms
    · simp only [Option.elim_some, Pvec]
      rw [covariance_eq_sub (hZ'_mem (τ k) (v k)) hΔM_mem, hΔM_mean, mul_zero, sub_zero]
      exact horth_past k
  exact hindep_pair.comp measurable_id (measurable_pi_apply ())

end PaperLib.ProbabilityTheory
