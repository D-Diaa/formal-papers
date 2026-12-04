/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.TrudingerWangCompactness

/-!
# Global $C_c^2(\Omega)$ $k$-Hessian Limit Functional

This module constructs the canonical $C_c^2(\Omega)$ $k$-Hessian limit functional
`TauCeti.PDE.twC2Val` for every $u \in \Phi^k(\Omega)$ as the unique limit of
$\int \varphi\,F_k[u_{\varepsilon_n}]$ along canonical mollifications, and establishes:

1. **Existence and Independence of Precompact Cutoffs** (`TauCeti.PDE.twC2Val_spec`).
2. **Linearity, Positivity, and Local Total-Mass Bounds** (`TauCeti.PDE.twC2Val_add`,
   `TauCeti.PDE.twC2Val_smul`, `TauCeti.PDE.twC2Val_nonneg`,
   `TauCeti.PDE.twC2Val_abs_le_of_compact`).
3. **Classical $C^2$ Consistency** (`TauCeti.PDE.twC2Val_eq_integral_of_contDiffOn`).
4. **Continuity Under Locally Upper-Bounded A.E. Convergence**
   (`TauCeti.PDE.twC2Val_tendsto_of_ae_tendsto`).

## Main declarations

* `TauCeti.PDE.continuousOn_kHessianOp_of_contDiffOn`: continuity of the classical $k$-Hessian
  operator $F_k[w]$ on any subset of an open set where $w$ is $C^2$.
* `TauCeti.PDE.canonEps`, `TauCeti.PDE.canonEps_def`, `TauCeti.PDE.canonEps_zero`,
  `TauCeti.PDE.canonEps_pos`, `TauCeti.PDE.canonEps_tendsto`: canonical mollification radius
  sequence $\varepsilon_n = (n + 1)^{-1}$ and its basic definitional, positivity, and limit API.
* `TauCeti.PDE.tendsto_integral_kHessianOp_mollify`: convergence of the mollified $k$-Hessian
  integrals $\int \varphi\,F_k[u_{\varepsilon_n}]$ for $u \in \Phi^k(\Omega)$ and
  $\varphi \in C_c^2(V)$.
* `TauCeti.PDE.twC2Val`, `TauCeti.PDE.twC2Val_spec`: the canonical $C_c^2(\Omega)$ $k$-Hessian
  functional $\Lambda_u(\varphi)$ and its cutoff-independent limit characterization.
* `TauCeti.PDE.twC2Val_add`, `TauCeti.PDE.twC2Val_smul`, `TauCeti.PDE.twC2Val_nonneg`: linearity
  and positivity of `twC2Val` on $C_c^2(\Omega)$.
* `TauCeti.PDE.twC2Val_abs_le_of_compact`: explicit local total-mass bound for `twC2Val` on
  compact subsets of precompact open sets $V \Subset \Omega$.
* `TauCeti.PDE.twC2Val_eq_integral_of_contDiffOn`: classical $C^2$ consistency of `twC2Val` with
  $\int \varphi\,F_k[w]$.
* `TauCeti.PDE.twC2Val_tendsto_of_ae_tendsto`: continuity of `twC2Val` under locally uniformly
  upper-bounded a.e. convergence in $\Phi^k(\Omega)$.
-/

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace TauCeti.PDE

section TrudingerWangLimit

open PaperLib.Analysis.NonlinearPotentialPDE

variable {N : ℕ}

private lemma finset_sum_prop_aux {α ι : Type*} (P : (α → ℝ) → Prop)
    (h0 : P (fun _ ↦ 0)) (hadd : ∀ {g h}, P g → P h → P (fun x ↦ g x + h x))
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, P (f i)) :
    P (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using h0
  | cons a s' ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ Finset.cons a s' ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s', f i x := funext fun x ↦ Finset.sum_cons ha
    rw [hsum]
    exact hadd (hf a (Finset.mem_cons_self a s'))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    {S : Set X} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S :=
  finset_sum_prop_aux (fun g ↦ ContinuousOn g S) continuousOn_const (fun hg hh ↦ hg.add hh) s hf

private lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  finset_sum_prop_aux Continuous continuous_const (fun hg hh ↦ hg.add hh) s hf

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
  finset_sum_prop_aux (fun g ↦ Integrable g μ) (integrable_zero _ _ _) (fun hg hh ↦ hg.add hh) s hf

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ Finset.cons a s' ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s', f i x := funext fun x ↦ Finset.sum_cons ha
    have hint_s' : Integrable (fun x ↦ ∑ i ∈ s', f i x) μ :=
      integrable_finset_sum_aux s' fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [hsum, integral_add (hf a (Finset.mem_cons_self a s')) hint_s', Finset.sum_cons,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Continuity of the classical $k$-Hessian operator $F_k[w]$ on any subset of an open set
where $w$ is $C^2$. -/
public theorem continuousOn_kHessianOp_of_contDiffOn {k : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hS_sub : S ⊆ Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ 2 w Ω) :
    ContinuousOn (fun x ↦ kHessianOp k w x) S := fun x hx ↦ by
  have hA : ∀ i j, ContinuousOn (fun y ↦ euclidHessian w y i j) S := fun i j y hy ↦ by
    have hcdy := hw.contDiffAt (hΩ_open.mem_nhds (hS_sub hy))
    have hpd : (fun z ↦ euclidHessian w z i j) = pderiv i (pderiv j w) :=
      funext fun z ↦ (pderiv_pderiv_eq_hessianMatrix i j w z).symm
    rw [hpd]
    exact (contDiffAt_pderiv (m := 0) (contDiffAt_pderiv (m := 1) hcdy)).continuousAt
      |>.continuousWithinAt
  have hS_cont : ContinuousOn (fun y ↦ elemSymmMatrix k (euclidHessian w y)) S := by
    have h1 : ∀ m, ContinuousOn (fun y ↦ elemSymmMatrix m (euclidHessian w y)) S ∧
        ∀ i j, ContinuousOn (fun y ↦ newtonMatrix m (euclidHessian w y) i j) S := by
      intro m
      induction m with
      | zero =>
        exact ⟨by simpa [elemSymmMatrix_zero] using continuousOn_const,
          fun _ _ ↦ by simpa [newtonMatrix_zero] using continuousOn_const⟩
      | succ m ih =>
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hSm : ContinuousOn (fun y ↦ elemSymmMatrix (m + 1) (euclidHessian w y)) S := by
          have heqS : (fun y ↦ elemSymmMatrix (m + 1) (euclidHessian w y)) =
              fun y ↦ (((m + 1 : ℕ) : ℝ)⁻¹) * ∑ a : Fin N, ∑ b : Fin N,
                newtonMatrix m (euclidHessian w y) a b * euclidHessian w y b a := by
            ext y
            have htr := trace_newtonMatrix_mul m (euclidHessian w y)
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at htr
            rw [htr, inv_mul_cancel_left₀ hm1]
          rw [heqS]
          exact continuousOn_const.mul (continuousOn_finset_sum_aux Finset.univ fun a _ ↦
            continuousOn_finset_sum_aux Finset.univ fun b _ ↦ (ih.2 a b).mul (hA b a))
        refine ⟨hSm, fun i j ↦ ?_⟩
        have heqN : (fun y ↦ newtonMatrix (m + 1) (euclidHessian w y) i j) =
            fun y ↦ elemSymmMatrix (m + 1) (euclidHessian w y) *
              (1 : Matrix (Fin N) (Fin N) ℝ) i j -
              ∑ l : Fin N, euclidHessian w y i l * newtonMatrix m (euclidHessian w y) l j := by
          ext y
          simp [newtonMatrix_succ, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
            smul_eq_mul]
        rw [heqN]
        exact (hSm.mul continuousOn_const).sub
          (continuousOn_finset_sum_aux Finset.univ fun l _ ↦ (hA i l).mul (ih.2 l j))
    exact (h1 k).1
  simpa [kHessianOp_def] using hS_cont x hx

/-- Uniform $C^2$ Hessian entry bound for any compactly supported $C^2$ function
on $\mathbb{R}^N$. -/
private lemma exists_hessian_bound_of_contDiff2 {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x i j, |euclidHessian φ x i j| ≤ B := by
  have hcont : ∀ i j, Continuous (fun x ↦ |euclidHessian φ x i j|) := fun i j ↦ by
    refine Continuous.abs ?_
    rw [show (fun x ↦ euclidHessian φ x i j) = pderiv i (pderiv j φ) from
      funext fun x ↦ (pderiv_pderiv_eq_hessianMatrix i j φ x).symm]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (contDiffAt_pderiv (m := 0) (contDiffAt_pderiv (m := 1) hφ.contDiffAt)).continuousAt
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    ∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ x i j|
  have hG_cont : Continuous G :=
    continuous_finset_sum_aux Finset.univ fun i _ ↦
      continuous_finset_sum_aux Finset.univ fun j _ ↦ hcont i j
  obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuousOn hG_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x i j ↦ ?_⟩
  by_cases hx : x ∈ tsupport φ
  · have h1 : |euclidHessian φ x i j| ≤ G x := by
      have hinner : |euclidHessian φ x i j| ≤ ∑ b : Fin N, |euclidHessian φ x i b| :=
        Finset.single_le_sum (f := fun b : Fin N ↦ |euclidHessian φ x i b|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      exact hinner.trans (Finset.single_le_sum
        (f := fun a : Fin N ↦ ∑ b : Fin N, |euclidHessian φ x a b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    exact h1.trans (((le_abs_self (G x)).trans (hM x hx)).trans (le_max_left M 0))
  · rw [hessianMatrix_eq_zero_of_notMem_tsupport hx]
    simp [le_max_right M 0]

/-- Canonical mollification radius sequence $\varepsilon_n = (n + 1)^{-1}$. -/
public def canonEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Definitional unfolding of `canonEps`: $\varepsilon_n = 1 / (n + 1)$. -/
public theorem canonEps_def (n : ℕ) : canonEps n = 1 / ((n : ℝ) + 1) := by rfl

/-- The initial canonical mollification radius is $\varepsilon_0 = 1$. -/
@[simp]
public theorem canonEps_zero : canonEps 0 = 1 := by simp [canonEps]

/-- Every term of the canonical mollification radius sequence `canonEps` is strictly positive. -/
public theorem canonEps_pos (n : ℕ) : 0 < canonEps n := by dsimp only [canonEps]; positivity

/-- The canonical mollification radius sequence `canonEps` tends to $0$ as $n \to \infty$. -/
public theorem canonEps_tendsto : Tendsto canonEps atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heq : canonEps = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := funext fun n ↦ one_div _
  rw [heq]
  exact h

/-- Existence of the limit $\lim_{n\to\infty} \int_{\mathrm{tsupport}\,\varphi} \varphi\,
F_k[u_{\varepsilon_n}]$ for every $u \in \Phi^k(\Omega)$, precompact open $V \Subset \Omega$,
and $\varphi \in C_c^2(V)$. -/
public theorem tendsto_integral_kHessianOp_mollify {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω V : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hV_open : IsOpen V) (hV_comp : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_V : tsupport φ ⊆ V) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦
      ∫ x in tsupport φ, φ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) atTop (𝓝 L) := by
  obtain ⟨_, hloc_u⟩ :=
    ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hu
  have hu_ksh : IsKSubharmonicOn k Ω u := ((mem_phiKSubharmonic_iff u).mp hu).1
  obtain ⟨C₀, hC₀⟩ := exists_upper_bound_on_compact_of_isKSubharmonicOn hu_ksh hV_comp hV_sub
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_ub : ∀ x ∈ closure V, u x ≤ (C : EReal) := fun x hx ↦
    (hC₀ x hx).trans (EReal.coe_le_coe_iff.mpr (le_max_left C₀ 0))
  have hf_int : Integrable (V.indicator fun y ↦ (u y).toReal) volume :=
    (integrable_indicator_iff hV_open.measurableSet).mpr
      ((hloc_u.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure)
  obtain ⟨m, c, r, ψ, hcr, hψ_cd, _, hψ_sum⟩ :=
    exists_telescoping_partition_of_unity hV_open hφ_supp hφ_V
  let w : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    mollify (canonEps n) (canonEps_pos n) (V.indicator fun y ↦ (u y).toReal) x - (C + 1)
  have hL1_moll := mollify_tendsto_L1 hf_int canonEps_pos canonEps_tendsto
  set A : ℝ := max (∫ x in V, (C + 1 - (u x).toReal) ∂volume) 0
  have hA_nn : 0 ≤ A := le_max_right _ _
  -- Each summand φ_j := ψ_j * φ produces a Cauchy sequence of integrals
  have hpiece : ∀ j : Fin m, ∃ L : ℝ, Tendsto (fun n : ℕ ↦
      ∫ x in tsupport (fun y ↦ ψ j y * φ y), (ψ j x * φ x) *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) atTop (𝓝 L) := fun j ↦ by
    let φj : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ψ j y * φ y
    have hφj_cd : ContDiff ℝ 2 φj := (hψ_cd j).1.mul hφ
    have hφj_sub_ψ : tsupport φj ⊆ tsupport (ψ j) := tsupport_mul_subset_left
    have hφj_supp : HasCompactSupport φj :=
      (hψ_cd j).2.1.of_isClosed_subset (isClosed_tsupport φj) hφj_sub_ψ
    have hφj_ball : tsupport φj ⊆ Metric.ball (c j) (r j) := hφj_sub_ψ.trans (hψ_cd j).2.2
    obtain ⟨Bj, hBj_nn, hBj⟩ := exists_hessian_bound_of_contDiff2 hφj_cd hφj_supp
    have hcauchy : CauchySeq (fun n : ℕ ↦
        ∫ x in tsupport φj, φj x *
          kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (u y).toReal)) x ∂volume) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      set δ' : ℝ := δ / (2 * (Bj + 1))
      have hδ'_pos : 0 < δ' := by positivity
      obtain ⟨η, hη_pos, hcont⟩ := smooth_kHessian_uniform_L1_continuity hk1 hkN (c j)
        (hcr j).1 (show r j < 2 * r j by linarith [(hcr j).1]) hA_nn hδ'_pos
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp canonEps_tendsto (r j) (hcr j).1
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL1_moll (η / 2) (half_pos hη_pos)
      refine ⟨max N₁ N₂, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
      have hε1 : canonEps n₁ < r j := by
        have h := hN₁ n₁ (le_trans (le_max_left _ _) hn₁)
        rwa [Real.dist_eq, sub_zero, abs_of_pos (canonEps_pos n₁)] at h
      have hε2 : canonEps n₂ < r j := by
        have h := hN₁ n₂ (le_trans (le_max_left _ _) hn₂)
        rwa [Real.dist_eq, sub_zero, abs_of_pos (canonEps_pos n₂)] at h
      have hp1 := shifted_mollify_on_ball_props (R := 2 * r j) hk1 hkN hΩ_open hΩ_conn
        hV_open hV_comp hV_sub hu hC_nn hC_ub (canonEps_pos n₁)
        ((Metric.closedBall_subset_closedBall (by linarith [(hcr j).1])).trans (hcr j).2)
      have hp2 := shifted_mollify_on_ball_props (R := 2 * r j) hk1 hkN hΩ_open hΩ_conn
        hV_open hV_comp hV_sub hu hC_nn hC_ub (canonEps_pos n₂)
        ((Metric.closedBall_subset_closedBall (by linarith [(hcr j).1])).trans (hcr j).2)
      have hL1_diff : ∫ x in Metric.ball (c j) (2 * r j), |w n₁ x - w n₂ x| ∂volume < η := by
        have h1_lt : ∫ x, ‖mollify (canonEps n₁) (canonEps_pos n₁)
            (V.indicator fun y ↦ (u y).toReal) x -
            (V.indicator fun y ↦ (u y).toReal) x‖ ∂volume < η / 2 := by
          have h := hN₂ n₁ (le_trans (le_max_right _ _) hn₁)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
        have h2_lt : ∫ x, ‖mollify (canonEps n₂) (canonEps_pos n₂)
            (V.indicator fun y ↦ (u y).toReal) x -
            (V.indicator fun y ↦ (u y).toReal) x‖ ∂volume < η / 2 := by
          have h := hN₂ n₂ (le_trans (le_max_right _ _) hn₂)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
        have hint1 : Integrable (fun x ↦ ‖mollify (canonEps n₁) (canonEps_pos n₁)
            (V.indicator fun y ↦ (u y).toReal) x -
            (V.indicator fun y ↦ (u y).toReal) x‖) volume :=
          ((integrable_mollify (canonEps_pos n₁) hf_int).sub hf_int).norm
        have hint2 : Integrable (fun x ↦ ‖mollify (canonEps n₂) (canonEps_pos n₂)
            (V.indicator fun y ↦ (u y).toReal) x -
            (V.indicator fun y ↦ (u y).toReal) x‖) volume :=
          ((integrable_mollify (canonEps_pos n₂) hf_int).sub hf_int).norm
        have hdiff_int : Integrable (fun x ↦ |w n₁ x - w n₂ x|) volume := by
          have heq : (fun x ↦ |w n₁ x - w n₂ x|) = fun x ↦
              ‖mollify (canonEps n₁) (canonEps_pos n₁) (V.indicator fun y ↦ (u y).toReal) x -
               mollify (canonEps n₂) (canonEps_pos n₂) (V.indicator fun y ↦ (u y).toReal) x‖ :=
            funext fun x ↦ by dsimp only [w]; rw [Real.norm_eq_abs]; congr 1; ring
          rw [heq]
          exact ((integrable_mollify (canonEps_pos n₁) hf_int).sub
            (integrable_mollify (canonEps_pos n₂) hf_int)).norm
        have hle_all : ∫ x in Metric.ball (c j) (2 * r j), |w n₁ x - w n₂ x| ∂volume ≤
            ∫ x, |w n₁ x - w n₂ x| ∂volume :=
          setIntegral_le_integral hdiff_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
        have htri_int : ∫ x, |w n₁ x - w n₂ x| ∂volume ≤
            (∫ x, ‖mollify (canonEps n₁) (canonEps_pos n₁) (V.indicator fun y ↦ (u y).toReal) x -
              (V.indicator fun y ↦ (u y).toReal) x‖ ∂volume) +
            (∫ x, ‖mollify (canonEps n₂) (canonEps_pos n₂) (V.indicator fun y ↦ (u y).toReal) x -
              (V.indicator fun y ↦ (u y).toReal) x‖ ∂volume) := by
          rw [← integral_add hint1 hint2]
          refine integral_mono hdiff_int (hint1.add hint2) fun x ↦ ?_
          dsimp only [w]
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          have hsub : mollify (canonEps n₁) (canonEps_pos n₁)
              (V.indicator fun y ↦ (u y).toReal) x - (C + 1) -
              (mollify (canonEps n₂) (canonEps_pos n₂)
                (V.indicator fun y ↦ (u y).toReal) x - (C + 1)) =
            (mollify (canonEps n₁) (canonEps_pos n₁) (V.indicator fun y ↦ (u y).toReal) x -
              (V.indicator fun y ↦ (u y).toReal) x) -
            (mollify (canonEps n₂) (canonEps_pos n₂) (V.indicator fun y ↦ (u y).toReal) x -
              (V.indicator fun y ↦ (u y).toReal) x) := by ring
          rw [hsub]
          exact abs_sub _ _
        linarith
      have hst := hcont hp1.1 hp2.1 hp1.2.1 hp2.2.1
        (fun x hx ↦ by linarith [hp1.2.2.1 x hx]) (fun x hx ↦ by linarith [hp2.2.2.1 x hx])
        hp1.2.2.2.1 hp2.2.2.2.1
        (hp1.2.2.2.2.2.trans (le_max_left _ 0)) (hp2.2.2.2.2.2.trans (le_max_left _ 0))
        hL1_diff hφj_cd hφj_supp hφj_ball hBj_nn hBj
      have hcont_m : ∀ n, IntegrableOn (fun x ↦ φj x *
          kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (u y).toReal)) x) (tsupport φj) volume := fun n ↦ by
        have hcd := (contDiff_mollify (canonEps_pos n) hf_int.locallyIntegrable).of_le
          (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
        have hSk : Continuous (fun x ↦ kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (u y).toReal)) x) :=
          continuous_iff_continuousAt.mpr fun x ↦ by
            simpa [kHessianOp_def] using
              (contDiffAt_elemSymmMatrix_hessianMatrix hcd.contDiffAt k).continuousAt
        exact (hφj_cd.continuous.mul hSk).continuousOn.integrableOn_compact hφj_supp
      have hdist_eq :
          (∫ x in tsupport φj, φj x *
            kHessianOp k (mollify (canonEps n₁) (canonEps_pos n₁)
              (V.indicator fun y ↦ (u y).toReal)) x ∂volume) -
          (∫ x in tsupport φj, φj x *
            kHessianOp k (mollify (canonEps n₂) (canonEps_pos n₂)
              (V.indicator fun y ↦ (u y).toReal)) x ∂volume) =
          ∫ x in tsupport φj, φj x * (kHessianOp k (w n₁) x - kHessianOp k (w n₂) x) ∂volume := by
        rw [← integral_sub (hcont_m n₁) (hcont_m n₂)]
        refine setIntegral_congr_fun (isClosed_tsupport φj).measurableSet fun x _ ↦ ?_
        dsimp only [w]
        rw [kHessianOp_sub_const, kHessianOp_sub_const, mul_sub]
      rw [Real.dist_eq, hdist_eq]
      have hle_half : δ' * Bj < δ := by
        dsimp only [δ']
        have hfrac : Bj / (Bj + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have heq : δ / (2 * (Bj + 1)) * Bj = (Bj / (Bj + 1)) * (δ / 2) := by
          field_simp [show Bj + 1 ≠ 0 by linarith]
        rw [heq]; nlinarith
      exact hst.trans_lt hle_half
    exact cauchySeq_tendsto_of_complete hcauchy
  choose Lpiece hLpiece using hpiece
  refine ⟨∑ j : Fin m, Lpiece j, ?_⟩
  have hsum_tend : Tendsto (fun n ↦ ∑ j : Fin m,
      ∫ x in tsupport (fun y ↦ ψ j y * φ y), (ψ j x * φ x) *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) atTop (𝓝 (∑ j : Fin m, Lpiece j)) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ hLpiece j
  refine hsum_tend.congr fun n ↦ ?_
  have hcd_n : ContDiff ℝ 3 (mollify (canonEps n) (canonEps_pos n)
      (V.indicator fun y ↦ (u y).toReal)) :=
    (contDiff_mollify (canonEps_pos n) hf_int.locallyIntegrable).of_le
      (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hSk_cont : Continuous (fun x ↦
      kHessianOp k (mollify (canonEps n) (canonEps_pos n)
        (V.indicator fun y ↦ (u y).toReal)) x) :=
    continuous_iff_continuousAt.mpr fun x ↦ by
      simpa [kHessianOp_def] using
        (contDiffAt_elemSymmMatrix_hessianMatrix hcd_n.contDiffAt k).continuousAt
  have hpiece_eq : ∀ j : Fin m,
      ∫ x in tsupport (fun y ↦ ψ j y * φ y), (ψ j x * φ x) *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume =
      ∫ x in tsupport φ, (ψ j x * φ x) *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume := fun j ↦ by
    have hsub : tsupport (fun y ↦ ψ j y * φ y) ⊆ tsupport φ := tsupport_mul_subset_right
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isClosed_tsupport φ).measurableSet.nullMeasurableSet hsub ?_
    refine Eventually.of_forall fun x ⟨_, hnot⟩ ↦ ?_
    have h0 : ψ j x * φ x = 0 := image_eq_zero_of_notMem_tsupport (f := fun y ↦ ψ j y * φ y) hnot
    simp [h0]
  simp_rw [hpiece_eq]
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin m)), IntegrableOn (fun x ↦
      (ψ j x * φ x) * kHessianOp k (mollify (canonEps n) (canonEps_pos n)
        (V.indicator fun y ↦ (u y).toReal)) x) (tsupport φ) volume := fun j _ ↦
    (((hψ_cd j).1.continuous.mul hφ.continuous).mul hSk_cont).continuousOn.integrableOn_compact
      hφ_supp
  rw [← integral_finset_sum_aux Finset.univ hint_j]
  refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun x hx ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hψ_sum x hx, one_mul]

/-- The mollification integral sequence is eventually independent of the precompact open set $V$. -/
private lemma eventuallyEq_integral_kHessianOp_mollify {k : ℕ}
    {V₁ V₂ : Set (EuclideanSpace ℝ (Fin N))} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (u : EuclideanSpace ℝ (Fin N) → EReal)
    (hloc1 : LocallyIntegrable (V₁.indicator fun y ↦ (u y).toReal) volume)
    (hloc2 : LocallyIntegrable (V₂.indicator fun y ↦ (u y).toReal) volume)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ_supp : HasCompactSupport φ) (hφ1 : tsupport φ ⊆ V₁) (hφ2 : tsupport φ ⊆ V₂) :
    ∀ᶠ n in atTop,
      (∫ x in tsupport φ, φ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V₁.indicator fun y ↦ (u y).toReal)) x ∂volume) =
      (∫ x in tsupport φ, φ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V₂.indicator fun y ↦ (u y).toReal)) x ∂volume) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hφ_supp.exists_thickening_subset_open (hV₁.inter hV₂)
    (Set.subset_inter hφ1 hφ2)
  have hev : ∀ᶠ n in atTop, canonEps n < r₀ / 2 := by
    filter_upwards [canonEps_tendsto (Iio_mem_nhds (half_pos hr₀_pos))] with n hn
    exact hn
  filter_upwards [hev] with n hn
  refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun x hx ↦ ?_
  congr 1
  refine kHessianOp_mollify_eq_of_eqOn (canonEps_pos n) (half_pos hr₀_pos) hloc1 hloc2
    fun y hy ↦ ?_
  have hy_th : y ∈ Metric.thickening r₀ (tsupport φ) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨x, hx, ?_⟩
    rw [Metric.mem_ball] at hy
    linarith
  have ⟨hy1, hy2⟩ := hr₀_sub hy_th
  rw [indicator_of_mem hy1, indicator_of_mem hy2]

/-- The canonical $C_c^2(\Omega)$ $k$-Hessian functional value $\Lambda_u(\varphi)$ for
$u \in \Phi^k(\Omega)$ and $\varphi \in C_c^2(\Omega)$. -/
public noncomputable def twC2Val {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) : ℝ :=
  have hV := exists_precompact_open_between hΩ_open hφ_supp hφ_sub
  (tendsto_integral_kHessianOp_mollify hk1 hkN hΩ_open hΩ_conn
    hV.choose_spec.1 hV.choose_spec.2.2.1 hV.choose_spec.2.2.2 hu hφ hφ_supp
    hV.choose_spec.2.1).choose

/-- Characterization of `twC2Val` via any precompact open set $V$ with
$\mathrm{tsupport}\,\varphi \subseteq V \Subset \Omega$. -/
public theorem twC2Val_spec {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω V : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hV_open : IsOpen V) (hV_comp : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_V : tsupport φ ⊆ V) :
    Tendsto (fun n : ℕ ↦
      ∫ x in tsupport φ, φ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) atTop
      (𝓝 (twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp
        (hφ_V.trans (subset_closure.trans hV_sub)))) := by
  have hφ_Ω : tsupport φ ⊆ Ω := hφ_V.trans (subset_closure.trans hV_sub)
  have hV₀ := exists_precompact_open_between hΩ_open hφ_supp hφ_Ω
  have htend₀ := (tendsto_integral_kHessianOp_mollify hk1 hkN hΩ_open hΩ_conn
    hV₀.choose_spec.1 hV₀.choose_spec.2.2.1 hV₀.choose_spec.2.2.2 hu hφ hφ_supp
    hV₀.choose_spec.2.1).choose_spec
  have hloc₀ := (integrable_indicator_toReal_of_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn
    hV₀.choose_spec.1 hV₀.choose_spec.2.2.1 hV₀.choose_spec.2.2.2 hu).locallyIntegrable
  have hlocV := (integrable_indicator_toReal_of_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn
    hV_open hV_comp hV_sub hu).locallyIntegrable
  have hev := eventuallyEq_integral_kHessianOp_mollify (k := k)
    hV₀.choose_spec.1 hV_open u hloc₀ hlocV hφ_supp hV₀.choose_spec.2.1 hφ_V
  exact htend₀.congr' hev

/-- Additivity of `twC2Val` on $C_c^2(\Omega)$. -/
public theorem twC2Val_add {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hφ_supp : HasCompactSupport φ) (hψ_supp : HasCompactSupport ψ)
    (hφ_sub : tsupport φ ⊆ Ω) (hψ_sub : tsupport ψ ⊆ Ω) :
    twC2Val hk1 hkN hΩ_open hΩ_conn hu (hφ.add hψ) (hφ_supp.add hψ_supp)
      ((tsupport_add (f := φ) (g := ψ)).trans (Set.union_subset hφ_sub hψ_sub)) =
    twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp hφ_sub +
      twC2Val hk1 hkN hΩ_open hΩ_conn hu hψ hψ_supp hψ_sub := by
  set K : Set (EuclideanSpace ℝ (Fin N)) := tsupport φ ∪ tsupport ψ
  obtain ⟨V, hV_open, hKV, hV_comp, hV_sub⟩ :=
    exists_precompact_open_between hΩ_open (hφ_supp.union hψ_supp) (Set.union_subset hφ_sub hψ_sub)
  have hφ_V : tsupport φ ⊆ V := Set.subset_union_left.trans hKV
  have hψ_V : tsupport ψ ⊆ V := Set.subset_union_right.trans hKV
  have hadd_V : tsupport (φ + ψ) ⊆ V := (tsupport_add (f := φ) (g := ψ)).trans hKV
  have h1 := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu hφ hφ_supp hφ_V
  have h2 := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu hψ hψ_supp hψ_V
  have h3 := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu
    (hφ.add hψ) (hφ_supp.add hψ_supp) hadd_V
  have hf_int : Integrable (V.indicator fun y ↦ (u y).toReal) volume :=
    integrable_indicator_toReal_of_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu
  have heq : ∀ n : ℕ,
      (∫ x in tsupport (φ + ψ), (φ + ψ) x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) =
      (∫ x in tsupport φ, φ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) +
      (∫ x in tsupport ψ, ψ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) := fun n ↦ by
    set F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      kHessianOp k (mollify (canonEps n) (canonEps_pos n)
        (V.indicator fun y ↦ (u y).toReal)) x
    have hcd_n : ContDiff ℝ 3 (mollify (canonEps n) (canonEps_pos n)
        (V.indicator fun y ↦ (u y).toReal)) :=
      (contDiff_mollify (canonEps_pos n) hf_int.locallyIntegrable).of_le
        (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ by
      simpa [F, kHessianOp_def] using
        (contDiffAt_elemSymmMatrix_hessianMatrix hcd_n.contDiffAt k).continuousAt
    have hK_comp : IsCompact K := hφ_supp.union hψ_supp
    have htsupp_eq : ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ}, tsupport g ⊆ K →
        ∫ x in tsupport g, g x * F x ∂volume = ∫ x in K, g x * F x ∂volume := fun {g} hg ↦ by
      symm
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hK_comp.measurableSet.nullMeasurableSet
        hg ?_
      refine Eventually.of_forall fun x ⟨_, hnot⟩ ↦ ?_
      simp [image_eq_zero_of_notMem_tsupport hnot]
    have h1eq : ∫ x in tsupport (φ + ψ), (φ + ψ) x * F x ∂volume =
        ∫ x in K, (φ + ψ) x * F x ∂volume := htsupp_eq (tsupport_add (f := φ) (g := ψ))
    change ∫ x in tsupport (φ + ψ), (φ + ψ) x * F x ∂volume =
      (∫ x in tsupport φ, φ x * F x ∂volume) + ∫ x in tsupport ψ, ψ x * F x ∂volume
    rw [h1eq, htsupp_eq Set.subset_union_left, htsupp_eq Set.subset_union_right]
    have hint1 : IntegrableOn (fun x ↦ φ x * F x) K volume :=
      (hφ.continuous.mul hF_cont).continuousOn.integrableOn_compact hK_comp
    have hint2 : IntegrableOn (fun x ↦ ψ x * F x) K volume :=
      (hψ.continuous.mul hF_cont).continuousOn.integrableOn_compact hK_comp
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun hK_comp.measurableSet fun x _ ↦ ?_
    simp [Pi.add_apply, add_mul]
  exact tendsto_nhds_unique h3 ((h1.add h2).congr fun n ↦ (heq n).symm)

/-- Scalar homogeneity of `twC2Val` on $C_c^2(\Omega)$. -/
public theorem twC2Val_smul {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    (c : ℝ) {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    twC2Val hk1 hkN hΩ_open hΩ_conn hu (contDiff_const.mul hφ) (hφ_supp.mul_left)
      ((tsupport_mul_subset_right (f := fun _ ↦ c) (g := φ)).trans hφ_sub) =
    c * twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp hφ_sub := by
  obtain ⟨V, hV_open, hφ_V, hV_comp, hV_sub⟩ :=
    exists_precompact_open_between hΩ_open hφ_supp hφ_sub
  have h1 := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu hφ hφ_supp hφ_V
  have h2 := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu
    (contDiff_const.mul hφ) hφ_supp.mul_left
    ((tsupport_mul_subset_right (f := fun _ ↦ c) (g := φ)).trans hφ_V)
  have heq : ∀ n : ℕ,
      (∫ x in tsupport (fun y ↦ c * φ y), (c * φ x) *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) =
      c * (∫ x in tsupport φ, φ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) := fun n ↦ by
    rw [← integral_const_mul]
    have hsub : tsupport (fun y ↦ c * φ y) ⊆ tsupport φ := tsupport_mul_subset_right
    symm
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isClosed_tsupport φ).measurableSet.nullMeasurableSet
      hsub (Eventually.of_forall fun x ⟨_, hnot⟩ ↦ ?_)).trans ?_
    · have h0 : c * φ x = 0 := image_eq_zero_of_notMem_tsupport (f := fun y ↦ c * φ y) hnot
      rw [← mul_assoc, h0, zero_mul]
    · refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun x _ ↦ by ring
  exact tendsto_nhds_unique h2 ((h1.const_mul c).congr fun n ↦ (heq n).symm)

/-- Positivity of `twC2Val` for nonnegative test functions $\varphi \ge 0$. -/
public theorem twC2Val_nonneg {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω)
    (hφ_nn : ∀ x, 0 ≤ φ x) :
    0 ≤ twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp hφ_sub := by
  obtain ⟨V, hV_open, hφ_V, hV_comp, hV_sub⟩ :=
    exists_precompact_open_between hΩ_open hφ_supp hφ_sub
  have htend := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu hφ hφ_supp hφ_V
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hφ_supp.exists_thickening_subset_open hV_open hφ_V
  have hev : ∀ᶠ n in atTop,
      0 ≤ ∫ x in tsupport φ, φ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume := by
    filter_upwards [canonEps_tendsto (Iio_mem_nhds hr₀_pos)] with n hn
    refine setIntegral_nonneg (isClosed_tsupport φ).measurableSet fun x hx ↦ ?_
    have hball_V : Metric.closedBall x (canonEps n) ⊆ V := fun y hy ↦ by
      refine hr₀_sub ?_
      rw [Metric.mem_thickening_iff]
      exact ⟨x, hx, (Metric.mem_closedBall.mp hy).trans_lt hn⟩
    have hadm := isKAdmissibleMatrix_hessianMatrix_mollify hk1 hkN hΩ_open hΩ_conn
      hV_open hV_comp hV_sub hu (canonEps_pos n) hball_V
    have hSk_nn : 0 ≤ kHessianOp k (mollify (canonEps n) (canonEps_pos n)
        (V.indicator fun y ↦ (u y).toReal)) x := by
      rw [kHessianOp_def]
      exact elemSymmMatrix_nonneg_of_adm le_rfl hadm
    exact mul_nonneg (hφ_nn x) hSk_nn
  exact ge_of_tendsto htend hev

/-- **Explicit Local Total Mass Bound for `twC2Val`**: for any compact $K$ inside a precompact
open $V \Subset \Omega$, there exists a constant $C_K = C_K(N, k, K, V) \ge 0$ independent of
$u$ and $\varphi$ such that
$$
  |\Lambda_u(\varphi)| \le C_K \Bigl(\int_V (C + 1 - u_{\mathbb{R}})\Bigr)^k \|\varphi\|_\infty
$$
for all $u \in \Phi^k(\Omega)$ with $u \le C$ on $\overline{V}$ ($C \ge 0$) and all
$\varphi \in C_c^2(K)$ with $|\varphi| \le M_\varphi$. -/
public theorem twC2Val_abs_le_of_compact {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω V K : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hV_open : IsOpen V) (hV_comp : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    (hK_comp : IsCompact K) (hKV : K ⊆ V) :
    ∃ CK : ℝ, 0 ≤ CK ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω) {C : ℝ},
        0 ≤ C → (∀ x ∈ closure V, u x ≤ (C : EReal)) →
        ∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
          (hφ_supp : HasCompactSupport φ) (hφ_K : tsupport φ ⊆ K) {Mφ : ℝ},
          0 ≤ Mφ → (∀ x, |φ x| ≤ Mφ) →
          |twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp
              (hφ_K.trans (hKV.trans (subset_closure.trans hV_sub)))| ≤
            CK * (∫ x in V, (C + 1 - (u x).toReal) ∂volume) ^ k * Mφ := by
  have hcov : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (3 * r) ⊆ V := fun x hx ↦ by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hV_open x (hKV hx)
    exact ⟨R / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose rad hrad_pos hrad_sub using hcov
  have hopen_cov : K ⊆ ⋃ x : K, Metric.ball x.1 (rad x.1 x.2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos x hx)⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (rad x.1 x.2))
    (fun _ ↦ isOpen_ball) hopen_cov
  have hmass : ∀ x : K, ∃ Cx : ℝ, 0 ≤ Cx ∧
      ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 3 w (Metric.ball x.1 (2 * rad x.1 x.2)) →
        (∀ y ∈ Metric.ball x.1 (2 * rad x.1 x.2), IsKAdmissibleMatrix k (euclidHessian w y)) →
        (∀ y ∈ Metric.ball x.1 (2 * rad x.1 x.2), w y < 0) →
        IntegrableOn (fun y ↦ -w y) (Metric.ball x.1 (2 * rad x.1 x.2)) volume →
        ∫ y in Metric.ball x.1 (rad x.1 x.2), kHessianOp k w y ∂volume ≤
          Cx * (∫ y in Metric.ball x.1 (2 * rad x.1 x.2), (-w y) ∂volume) ^ k := fun x ↦
    local_total_mass_bound hk1 hkN x.1 (hrad_pos x.1 x.2) (by linarith [hrad_pos x.1 x.2])
  choose Cx hCx_nn hCx_le using hmass
  refine ⟨∑ x ∈ s, Cx x, Finset.sum_nonneg fun x _ ↦ hCx_nn x,
    fun {u} hu {C} hC_nn hC_ub {φ} hφ hφ_supp hφ_K {Mφ} hMφ_nn hMφ ↦ ?_⟩
  have htend := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu hφ hφ_supp
    (hφ_K.trans hKV)
  have hf_int : Integrable (V.indicator fun y ↦ (u y).toReal) volume :=
    integrable_indicator_toReal_of_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu
  have hev_r : ∀ᶠ n in atTop, ∀ x ∈ s, canonEps n < rad x.1 x.2 := by
    have hall : ∀ x ∈ s, ∀ᶠ n in atTop, canonEps n < rad x.1 x.2 := fun x _ ↦
      canonEps_tendsto (Iio_mem_nhds (hrad_pos x.1 x.2))
    exact (Filter.eventually_all_finset s).mpr hall
  have hev_le : ∀ᶠ n in atTop,
      |∫ y in tsupport φ, φ y *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun z ↦ (u z).toReal)) y ∂volume| ≤
        (∑ x ∈ s, Cx x) * (∫ y in V, (C + 1 - (u y).toReal) ∂volume) ^ k * Mφ := by
    filter_upwards [hev_r] with n hn
    let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
      mollify (canonEps n) (canonEps_pos n) (V.indicator fun z ↦ (u z).toReal) y - (C + 1)
    have hcd_n : ContDiff ℝ 3 w :=
      ((contDiff_mollify (canonEps_pos n) hf_int.locallyIntegrable).sub contDiff_const).of_le
        (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    have hSk_cont : Continuous (fun y ↦ kHessianOp k w y) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        simpa [kHessianOp_def] using
          (contDiffAt_elemSymmMatrix_hessianMatrix hcd_n.contDiffAt k).continuousAt
    have hball_bound : ∀ x ∈ s,
        (∀ y ∈ Metric.ball x.1 (rad x.1 x.2), 0 ≤ kHessianOp k w y) ∧
        ∫ y in Metric.ball x.1 (rad x.1 x.2), kHessianOp k w y ∂volume ≤
          Cx x * (∫ y in V, (C + 1 - (u y).toReal) ∂volume) ^ k := fun x hx ↦ by
      have hp := shifted_mollify_on_ball_props (R := 2 * rad x.1 x.2) hk1 hkN hΩ_open hΩ_conn
        hV_open hV_comp hV_sub hu hC_nn hC_ub (canonEps_pos n)
        ((Metric.closedBall_subset_closedBall (by linarith [hn x hx])).trans (hrad_sub x.1 x.2))
      have hnn : ∀ y ∈ Metric.ball x.1 (rad x.1 x.2), 0 ≤ kHessianOp k w y := fun y hy ↦ by
        rw [kHessianOp_def]
        exact elemSymmMatrix_nonneg_of_adm le_rfl
          (hp.2.1 y (Metric.ball_subset_ball (by linarith [hrad_pos x.1 x.2]) hy))
      have hm := hCx_le x hp.1 hp.2.1 (fun y hy ↦ by linarith [hp.2.2.1 y hy]) hp.2.2.2.1
      have hI_nn : 0 ≤ ∫ y in Metric.ball x.1 (2 * rad x.1 x.2), (-w y) ∂volume :=
        setIntegral_nonneg measurableSet_ball fun y hy ↦ by linarith [hp.2.2.1 y hy]
      exact ⟨hnn, hm.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hI_nn hp.2.2.2.2.2 k) (hCx_nn x))⟩
    have hSk_eq : ∀ y, kHessianOp k (mollify (canonEps n) (canonEps_pos n)
        (V.indicator fun z ↦ (u z).toReal)) y = kHessianOp k w y := fun y ↦
      (kHessianOp_sub_const k _ (C + 1) y).symm
    simp_rw [hSk_eq]
    have hSk_nn_U : ∀ y ∈ ⋃ x ∈ s, Metric.ball x.1 (rad x.1 x.2), 0 ≤ kHessianOp k w y := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      exact (hball_bound x hx).1 y hyx
    have hSk_int_b : ∀ x ∈ s, IntegrableOn (fun y ↦ kHessianOp k w y)
        (Metric.ball x.1 (rad x.1 x.2)) volume := fun x _ ↦
      (hSk_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall
    have hSk_int_U : IntegrableOn (fun y ↦ kHessianOp k w y)
        (⋃ x ∈ s, Metric.ball x.1 (rad x.1 x.2)) volume :=
      integrableOn_finset_iUnion.mpr hSk_int_b
    have h1 : |∫ y in tsupport φ, φ y * kHessianOp k w y ∂volume| ≤
        ∫ y in tsupport φ, |φ y * kHessianOp k w y| ∂volume := abs_integral_le_integral_abs
    have h2 : ∫ y in tsupport φ, |φ y * kHessianOp k w y| ∂volume ≤
        Mφ * ∫ y in tsupport φ, kHessianOp k w y ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        ((hφ.continuous.mul hSk_cont).abs.continuousOn.integrableOn_compact hφ_supp)
        ((hSk_cont.continuousOn.integrableOn_compact hφ_supp).const_mul Mφ)
        (isClosed_tsupport φ).measurableSet fun y hy ↦ ?_
      have hSk_nn := hSk_nn_U y (hs (hφ_K hy))
      rw [abs_mul, abs_of_nonneg hSk_nn]
      exact mul_le_mul_of_nonneg_right (hMφ y) hSk_nn
    have h3 : ∫ y in tsupport φ, kHessianOp k w y ∂volume ≤
        ∫ y in ⋃ x ∈ s, Metric.ball x.1 (rad x.1 x.2), kHessianOp k w y ∂volume :=
      setIntegral_mono_set hSk_int_U
        ((ae_restrict_mem (Finset.measurableSet_biUnion s fun _ _ ↦ measurableSet_ball)).mono
          fun y hy ↦ hSk_nn_U y hy)
        (Eventually.of_forall (hφ_K.trans hs))
    have h4 : ∫ y in ⋃ x ∈ s, Metric.ball x.1 (rad x.1 x.2), kHessianOp k w y ∂volume ≤
        ∑ x ∈ s, ∫ y in Metric.ball x.1 (rad x.1 x.2), kHessianOp k w y ∂volume := by
      have hpos_int : ∀ y ∈ ⋃ x ∈ s, Metric.ball x.1 (rad x.1 x.2),
          kHessianOp k w y = max (kHessianOp k w y) 0 := fun y hy ↦
        (max_eq_left (hSk_nn_U y hy)).symm
      rw [setIntegral_congr_fun (Finset.measurableSet_biUnion s fun _ _ ↦ measurableSet_ball)
        hpos_int]
      have h5 := setIntegral_finset_biUnion_le_sum s
        (t := fun x ↦ Metric.ball x.1 (rad x.1 x.2)) (f := fun y ↦ max (kHessianOp k w y) 0)
        (fun x hx ↦ ((hSk_int_b x hx).sup (integrableOn_const (hs := measure_ball_lt_top.ne))))
        (fun _ ↦ le_max_right _ 0)
      refine h5.trans_eq (Finset.sum_congr rfl fun x hx ↦ ?_)
      exact setIntegral_congr_fun measurableSet_ball fun y hy ↦
        max_eq_left ((hball_bound x hx).1 y hy)
    have h5 : ∑ x ∈ s, ∫ y in Metric.ball x.1 (rad x.1 x.2), kHessianOp k w y ∂volume ≤
        (∑ x ∈ s, Cx x) * (∫ y in V, (C + 1 - (u y).toReal) ∂volume) ^ k := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x hx ↦ (hball_bound x hx).2
    have h6 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left (h3.trans (h4.trans h5)) hMφ_nn))
    linarith
  exact le_of_tendsto htend.abs hev_le

/-- Classical $C^2$ consistency of `twC2Val`: if $u = w$ on $\Omega$ with $w \in C^2(\Omega)$,
then $\Lambda_u(\varphi) = \int_{\mathrm{tsupport}\,\varphi} \varphi\,F_k[w]$. -/
public theorem twC2Val_eq_integral_of_contDiffOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : u ∈ PhiKSubharmonic k Ω) (hw : ContDiffOn ℝ 2 w Ω)
    (heq : ∀ x ∈ Ω, u x = (w x : EReal))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp hφ_sub =
      ∫ x in tsupport φ, φ x * kHessianOp k w x ∂volume := by
  obtain ⟨V, hV_open, hφ_V, hV_comp, hV_sub⟩ :=
    exists_precompact_open_between hΩ_open hφ_supp hφ_sub
  have htend := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu hφ hφ_supp hφ_V
  have hf_int : Integrable (V.indicator fun y ↦ (u y).toReal) volume :=
    integrable_indicator_toReal_of_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu
  have heq_V : EqOn (V.indicator fun y ↦ (u y).toReal) w V := fun x hx ↦ by
    rw [indicator_of_mem hx, heq x (hV_sub (subset_closure hx)), EReal.toReal_coe]
  have hunif := tendsto_kHessianOp_mollify_of_contDiffOn (k := k) hV_open hφ_supp hφ_V
    hf_int.locallyIntegrable (hw.mono (subset_closure.trans hV_sub)) heq_V canonEps_pos
    canonEps_tendsto
  obtain ⟨Mφ, hMφ⟩ := hφ_supp.exists_bound_of_continuousOn hφ.continuous.continuousOn
  set M : ℝ := max Mφ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hvol_nn : 0 ≤ volume.real (tsupport φ) := measureReal_nonneg
  have hSk_w_cont : ContinuousOn (fun x ↦ kHessianOp k w x) (tsupport φ) :=
    continuousOn_kHessianOp_of_contDiffOn hΩ_open hφ_sub hw
  have htend_w : Tendsto (fun n : ℕ ↦
      ∫ x in tsupport φ, φ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x ∂volume) atTop
      (𝓝 (∫ x in tsupport φ, φ x * kHessianOp k w x ∂volume)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set η : ℝ := δ / (2 * (M + 1) * (volume.real (tsupport φ) + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif η hη_pos)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hcd_n : ContDiff ℝ 3 (mollify (canonEps n) (canonEps_pos n)
        (V.indicator fun y ↦ (u y).toReal)) :=
      (contDiff_mollify (canonEps_pos n) hf_int.locallyIntegrable).of_le
        (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    have hSk_n_cont : Continuous (fun x ↦
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x) :=
      continuous_iff_continuousAt.mpr fun x ↦ by
        simpa [kHessianOp_def] using
          (contDiffAt_elemSymmMatrix_hessianMatrix hcd_n.contDiffAt k).continuousAt
    have hint_n : IntegrableOn (fun x ↦ φ x *
        kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x) (tsupport φ) volume :=
      (hφ.continuous.mul hSk_n_cont).continuousOn.integrableOn_compact hφ_supp
    have hint_w : IntegrableOn (fun x ↦ φ x * kHessianOp k w x) (tsupport φ) volume :=
      (hφ.continuous.continuousOn.mul hSk_w_cont).integrableOn_compact hφ_supp
    rw [Real.dist_eq, ← integral_sub hint_n hint_w]
    have h1 := abs_integral_le_integral_abs
      (f := fun x ↦ φ x * kHessianOp k (mollify (canonEps n) (canonEps_pos n)
        (V.indicator fun y ↦ (u y).toReal)) x - φ x * kHessianOp k w x)
      (μ := volume.restrict (tsupport φ))
    have h2 : ∫ x in tsupport φ,
        |φ x * kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x - φ x * kHessianOp k w x| ∂volume ≤
        ∫ _x in tsupport φ, (M * η) ∂volume := by
      refine setIntegral_mono_on (hint_n.sub hint_w).abs
        (integrableOn_const (hs := (hφ_supp.measure_lt_top (μ := volume)).ne))
        (isClosed_tsupport φ).measurableSet fun x hx ↦ ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul ((hMφ x hx).trans (le_max_left Mφ 0)) (hN₀ n hn x hx).le
        (abs_nonneg _) hM_nn
    rw [setIntegral_const, smul_eq_mul] at h2
    have h3 : volume.real (tsupport φ) * (M * η) < δ := by
      dsimp only [η]
      have hden : 0 < 2 * (M + 1) * (volume.real (tsupport φ) + 1) := by positivity
      have hprod : volume.real (tsupport φ) * M < (M + 1) * (volume.real (tsupport φ) + 1) := by
        nlinarith
      have heq1 : volume.real (tsupport φ) * (M * (δ / (2 * (M + 1) *
          (volume.real (tsupport φ) + 1)))) =
        (volume.real (tsupport φ) * M) / ((M + 1) * (volume.real (tsupport φ) + 1)) * (δ / 2) := by
        field_simp [hden.ne']
      rw [heq1]
      have hfrac : (volume.real (tsupport φ) * M) /
          ((M + 1) * (volume.real (tsupport φ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; exact hprod
      nlinarith
    linarith
  exact tendsto_nhds_unique htend htend_w

/-- **Continuity of `twC2Val` under Locally Upper-Bounded A.e. Convergence**: for every
$\varphi \in C_c^2(\Omega)$, $\Lambda_{u_m}(\varphi) \to \Lambda_u(\varphi)$. -/
public theorem twC2Val_tendsto_of_ae_tendsto {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ m, uSeq m ∈ PhiKSubharmonic k Ω) (hu : u ∈ PhiKSubharmonic k Ω)
    (hupper : ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ m, ∀ x ∈ K, uSeq m x ≤ (C : EReal))
    (hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (u x)))
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    Tendsto (fun m ↦ twC2Val hk1 hkN hΩ_open hΩ_conn (huSeq m) hφ hφ_supp hφ_sub) atTop
      (𝓝 (twC2Val hk1 hkN hΩ_open hΩ_conn hu hφ hφ_supp hφ_sub)) := by
  obtain ⟨V, hV_open, hφ_V, hV_comp, hV_sub⟩ :=
    exists_precompact_open_between hΩ_open hφ_supp hφ_sub
  obtain ⟨C₀, hC₀⟩ := hupper (closure V) hV_comp hV_sub
  have hu_ksh : IsKSubharmonicOn k Ω u := ((mem_phiKSubharmonic_iff u).mp hu).1
  obtain ⟨C₁, hC₁⟩ := exists_upper_bound_on_compact_of_isKSubharmonicOn hu_ksh hV_comp hV_sub
  set C : ℝ := max (max C₀ C₁) 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_seq : ∀ m, ∀ x ∈ closure V, uSeq m x ≤ (C : EReal) := fun m x hx ↦
    (hC₀ m x hx).trans (EReal.coe_le_coe_iff.mpr ((le_max_left C₀ C₁).trans (le_max_left _ 0)))
  have hC_u : ∀ x ∈ closure V, u x ≤ (C : EReal) := fun x hx ↦
    (hC₁ x hx).trans (EReal.coe_le_coe_iff.mpr ((le_max_right C₀ C₁).trans (le_max_left _ 0)))
  obtain ⟨⟨B_L1, hB_L1_nn, hB_L1⟩, hL1_tend⟩ :=
    tendsto_L1_on_compact_of_ae_tendsto hk1 hkN hΩ_open hΩ_conn hV_comp hV_sub
      huSeq hu hupper hae
  obtain ⟨_, hloc_u⟩ :=
    ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hu
  have hu_intV : IntegrableOn (fun y ↦ (u y).toReal) V volume :=
    (hloc_u.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure
  have hV_fin : volume V ≠ ⊤ := ((measure_mono subset_closure).trans_lt hV_comp.measure_lt_top).ne
  set A : ℝ := max (volume.real V * (C + 1) + B_L1)
    (max (∫ x in V, (C + 1 - (u x).toReal) ∂volume) 0)
  have hA_nn : 0 ≤ A := (le_max_right _ 0).trans (le_max_right _ _)
  have hIu_le_A : ∫ x in V, (C + 1 - (u x).toReal) ∂volume ≤ A :=
    (le_max_left _ 0).trans (le_max_right _ _)
  have hIseq_le_A : ∀ m, ∫ x in V, (C + 1 - (uSeq m x).toReal) ∂volume ≤ A := fun m ↦ by
    have hloc_m := (ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic
      hk1 hkN hΩ_open hΩ_conn (huSeq m)).2
    have hm_intV : IntegrableOn (fun y ↦ (uSeq m y).toReal) V volume :=
      (hloc_m.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure
    have h1 : ∫ x in V, (C + 1 - (uSeq m x).toReal) ∂volume =
        volume.real V * (C + 1) - ∫ x in V, (uSeq m x).toReal ∂volume := by
      rw [integral_sub (integrableOn_const (hs := hV_fin)) hm_intV, setIntegral_const, smul_eq_mul]
    have h2 : -(∫ x in V, (uSeq m x).toReal ∂volume) ≤
        ∫ x in V, |(uSeq m x).toReal| ∂volume :=
      (neg_le_abs _).trans abs_integral_le_integral_abs
    have h3 : ∫ x in V, |(uSeq m x).toReal| ∂volume ≤
        ∫ x in closure V, |(uSeq m x).toReal| ∂volume :=
      setIntegral_mono_set ((hloc_m.integrableOn_compact_subset hV_sub hV_comp).abs)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall subset_closure)
    have h4 := hB_L1 m
    exact (by linarith : ∫ x in V, (C + 1 - (uSeq m x).toReal) ∂volume ≤
      volume.real V * (C + 1) + B_L1).trans (le_max_left _ _)
  obtain ⟨p, c, r, ψ, hcr, hψ_cd, _, hψ_sum⟩ :=
    exists_telescoping_partition_of_unity hV_open hφ_supp hφ_V
  -- Decompose φ = ∑ j, ψ_j * φ and prove convergence on each piece
  have hpiece : ∀ j : Fin p,
      let φj : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ψ j y * φ y
      have hφj_cd : ContDiff ℝ 2 φj := (hψ_cd j).1.mul hφ
      have hφj_supp : HasCompactSupport φj :=
        (hψ_cd j).2.1.of_isClosed_subset (isClosed_tsupport φj) tsupport_mul_subset_left
      have hφj_sub : tsupport φj ⊆ Ω :=
        (tsupport_mul_subset_left.trans (hψ_cd j).2.2).trans
          ((Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith [(hcr j).1]))).trans
            ((hcr j).2.trans (subset_closure.trans hV_sub)))
      Tendsto (fun m ↦ twC2Val hk1 hkN hΩ_open hΩ_conn (huSeq m) hφj_cd hφj_supp hφj_sub) atTop
        (𝓝 (twC2Val hk1 hkN hΩ_open hΩ_conn hu hφj_cd hφj_supp hφj_sub)) := by
    intro j φj hφj_cd hφj_supp hφj_sub
    have hφj_ball : tsupport φj ⊆ Metric.ball (c j) (r j) :=
      tsupport_mul_subset_left.trans (hψ_cd j).2.2
    have hφj_V : tsupport φj ⊆ V :=
      hφj_ball.trans ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [(hcr j).1]))).trans (hcr j).2)
    obtain ⟨Bj, hBj_nn, hBj⟩ := exists_hessian_bound_of_contDiff2 hφj_cd hφj_supp
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set δ' : ℝ := δ / (2 * (Bj + 1))
    have hδ'_pos : 0 < δ' := by positivity
    obtain ⟨η, hη_pos, hcont⟩ := smooth_kHessian_uniform_L1_continuity hk1 hkN (c j)
      (hcr j).1 (show r j < 2 * r j by linarith [(hcr j).1]) hA_nn hδ'_pos
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hL1_tend η hη_pos
    refine ⟨M₁, fun m hm ↦ ?_⟩
    have hL1_lt : ∫ x in closure V, |(uSeq m x).toReal - (u x).toReal| ∂volume < η := by
      have h := hM₁ m hm
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (setIntegral_nonneg isClosed_closure.measurableSet fun _ _ ↦ abs_nonneg _)]
        at h
    have ht_m := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub (huSeq m)
      hφj_cd hφj_supp hφj_V
    have ht_u := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu
      hφj_cd hφj_supp hφj_V
    have hloc_m := (ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic
      hk1 hkN hΩ_open hΩ_conn (huSeq m)).2
    have hfm_int : Integrable (V.indicator fun y ↦ (uSeq m y).toReal) volume :=
      (integrable_indicator_iff hV_open.measurableSet).mpr
        ((hloc_m.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure)
    have hfu_int : Integrable (V.indicator fun y ↦ (u y).toReal) volume :=
      (integrable_indicator_iff hV_open.measurableSet).mpr hu_intV
    have hev_bound : ∀ᶠ n in atTop,
        |(∫ x in tsupport φj, φj x *
            kHessianOp k (mollify (canonEps n) (canonEps_pos n)
              (V.indicator fun y ↦ (uSeq m y).toReal)) x ∂volume) -
          (∫ x in tsupport φj, φj x *
            kHessianOp k (mollify (canonEps n) (canonEps_pos n)
              (V.indicator fun y ↦ (u y).toReal)) x ∂volume)| ≤ δ' * Bj := by
      filter_upwards [canonEps_tendsto (Iio_mem_nhds (hcr j).1)] with n hn
      have hp_m := shifted_mollify_on_ball_props (R := 2 * r j) hk1 hkN hΩ_open hΩ_conn
        hV_open hV_comp hV_sub (huSeq m) hC_nn (hC_seq m) (canonEps_pos n)
        ((Metric.closedBall_subset_closedBall
          (by linarith [(hcr j).1, show canonEps n < r j from hn])).trans (hcr j).2)
      have hp_u := shifted_mollify_on_ball_props (R := 2 * r j) hk1 hkN hΩ_open hΩ_conn
        hV_open hV_comp hV_sub hu hC_nn hC_u (canonEps_pos n)
        ((Metric.closedBall_subset_closedBall
          (by linarith [(hcr j).1, show canonEps n < r j from hn])).trans (hcr j).2)
      let wm : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
        mollify (canonEps n) (canonEps_pos n) (V.indicator fun y ↦ (uSeq m y).toReal) x - (C + 1)
      let wu : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
        mollify (canonEps n) (canonEps_pos n) (V.indicator fun y ↦ (u y).toReal) x - (C + 1)
      have hdiff_eq : ∀ x, wm x - wu x =
          mollify (canonEps n) (canonEps_pos n)
            (fun y ↦ (V.indicator fun z ↦ (uSeq m z).toReal) y -
              (V.indicator fun z ↦ (u z).toReal) y) x := fun x ↦ by
        rw [mollify_sub (canonEps_pos n) hfm_int.locallyIntegrable hfu_int.locallyIntegrable x]
        dsimp only [wm, wu]; ring
      have hL1_diff : ∫ x in Metric.ball (c j) (2 * r j), |wm x - wu x| ∂volume < η := by
        have hsub_int : Integrable (fun y ↦ (V.indicator fun z ↦ (uSeq m z).toReal) y -
            (V.indicator fun z ↦ (u z).toReal) y) volume := hfm_int.sub hfu_int
        have h1 : ∫ x in Metric.ball (c j) (2 * r j), |wm x - wu x| ∂volume ≤
            ∫ x, ‖mollify (canonEps n) (canonEps_pos n)
              (fun y ↦ (V.indicator fun z ↦ (uSeq m z).toReal) y -
                (V.indicator fun z ↦ (u z).toReal) y) x‖ ∂volume := by
          have heq1 : (fun x ↦ |wm x - wu x|) = fun x ↦
              ‖mollify (canonEps n) (canonEps_pos n)
                (fun y ↦ (V.indicator fun z ↦ (uSeq m z).toReal) y -
                  (V.indicator fun z ↦ (u z).toReal) y) x‖ :=
            funext fun x ↦ by rw [hdiff_eq x, Real.norm_eq_abs]
          rw [heq1]
          exact setIntegral_le_integral (integrable_mollify (canonEps_pos n) hsub_int).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
        have h2 := integral_norm_mollify_le (canonEps_pos n) hsub_int
        have h3 : ∫ x, ‖(V.indicator fun z ↦ (uSeq m z).toReal) x -
            (V.indicator fun z ↦ (u z).toReal) x‖ ∂volume =
            ∫ x in V, |(uSeq m x).toReal - (u x).toReal| ∂volume := by
          have heq2 : (fun x ↦ ‖(V.indicator fun z ↦ (uSeq m z).toReal) x -
              (V.indicator fun z ↦ (u z).toReal) x‖) =
              V.indicator fun x ↦ |(uSeq m x).toReal - (u x).toReal| := by
            ext x
            by_cases hx : x ∈ V
            · simp [indicator_of_mem hx, Real.norm_eq_abs]
            · simp [indicator_of_notMem hx]
          rw [heq2, integral_indicator hV_open.measurableSet]
        have h4 : ∫ x in V, |(uSeq m x).toReal - (u x).toReal| ∂volume ≤
            ∫ x in closure V, |(uSeq m x).toReal - (u x).toReal| ∂volume :=
          setIntegral_mono_set
            (((hloc_m.integrableOn_compact_subset hV_sub hV_comp).sub
              (hloc_u.integrableOn_compact_subset hV_sub hV_comp)).abs)
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall subset_closure)
        linarith
      have hst := hcont hp_m.1 hp_u.1 hp_m.2.1 hp_u.2.1
        (fun x hx ↦ by linarith [hp_m.2.2.1 x hx]) (fun x hx ↦ by linarith [hp_u.2.2.1 x hx])
        hp_m.2.2.2.1 hp_u.2.2.2.1
        (hp_m.2.2.2.2.2.trans (hIseq_le_A m)) (hp_u.2.2.2.2.2.trans hIu_le_A)
        hL1_diff hφj_cd hφj_supp hφj_ball hBj_nn hBj
      have hcd_m : ContDiff ℝ 3 (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (uSeq m y).toReal)) :=
        (contDiff_mollify (canonEps_pos n) hfm_int.locallyIntegrable).of_le
          (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      have hcd_u : ContDiff ℝ 3 (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) :=
        (contDiff_mollify (canonEps_pos n) hfu_int.locallyIntegrable).of_le
          (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      have hSk_m : Continuous (fun x ↦ kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (uSeq m y).toReal)) x) :=
        continuous_iff_continuousAt.mpr fun x ↦ by
          simpa [kHessianOp_def] using
            (contDiffAt_elemSymmMatrix_hessianMatrix hcd_m.contDiffAt k).continuousAt
      have hSk_u : Continuous (fun x ↦ kHessianOp k (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u y).toReal)) x) :=
        continuous_iff_continuousAt.mpr fun x ↦ by
          simpa [kHessianOp_def] using
            (contDiffAt_elemSymmMatrix_hessianMatrix hcd_u.contDiffAt k).continuousAt
      have hint_m : IntegrableOn (fun x ↦ φj x *
          kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (uSeq m y).toReal)) x) (tsupport φj) volume :=
        (hφj_cd.continuous.mul hSk_m).continuousOn.integrableOn_compact hφj_supp
      have hint_u : IntegrableOn (fun x ↦ φj x *
          kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (u y).toReal)) x) (tsupport φj) volume :=
        (hφj_cd.continuous.mul hSk_u).continuousOn.integrableOn_compact hφj_supp
      have heq_sub :
          (∫ x in tsupport φj, φj x *
            kHessianOp k (mollify (canonEps n) (canonEps_pos n)
              (V.indicator fun y ↦ (uSeq m y).toReal)) x ∂volume) -
          (∫ x in tsupport φj, φj x *
            kHessianOp k (mollify (canonEps n) (canonEps_pos n)
              (V.indicator fun y ↦ (u y).toReal)) x ∂volume) =
          ∫ x in tsupport φj, φj x * (kHessianOp k wm x - kHessianOp k wu x) ∂volume := by
        rw [← integral_sub hint_m hint_u]
        refine setIntegral_congr_fun (isClosed_tsupport φj).measurableSet fun x _ ↦ ?_
        dsimp only [wm, wu]
        rw [kHessianOp_sub_const, kHessianOp_sub_const, mul_sub]
      rwa [heq_sub]
    have hle_lim : |twC2Val hk1 hkN hΩ_open hΩ_conn (huSeq m) hφj_cd hφj_supp hφj_sub -
        twC2Val hk1 hkN hΩ_open hΩ_conn hu hφj_cd hφj_supp hφj_sub| ≤ δ' * Bj :=
      le_of_tendsto (ht_m.sub ht_u).abs hev_bound
    have hlt_δ : δ' * Bj < δ := by
      dsimp only [δ']
      have hfrac : Bj / (Bj + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have heq1 : δ / (2 * (Bj + 1)) * Bj = (Bj / (Bj + 1)) * (δ / 2) := by
        field_simp [show Bj + 1 ≠ 0 by linarith]
      rw [heq1]; nlinarith
    exact hle_lim.trans_lt hlt_δ
  -- Reassemble φ = ∑ j, ψ_j * φ for every u' ∈ Φ^k(Ω)
  have hsum_val : ∀ {u' : EuclideanSpace ℝ (Fin N) → EReal} (hu' : u' ∈ PhiKSubharmonic k Ω),
      twC2Val hk1 hkN hΩ_open hΩ_conn hu' hφ hφ_supp hφ_sub =
        ∑ j : Fin p, twC2Val hk1 hkN hΩ_open hΩ_conn hu' ((hψ_cd j).1.mul hφ)
          ((hψ_cd j).2.1.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
          ((tsupport_mul_subset_left.trans (hψ_cd j).2.2).trans
            ((Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (by linarith [(hcr j).1]))).trans
              ((hcr j).2.trans (subset_closure.trans hV_sub)))) := fun {u'} hu' ↦ by
    have ht_all := twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu' hφ hφ_supp hφ_V
    have ht_j : ∀ j : Fin p, Tendsto (fun n : ℕ ↦
        ∫ x in tsupport (fun y ↦ ψ j y * φ y), (ψ j x * φ x) *
          kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (u' y).toReal)) x ∂volume) atTop
        (𝓝 (twC2Val hk1 hkN hΩ_open hΩ_conn hu' ((hψ_cd j).1.mul hφ)
          ((hψ_cd j).2.1.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
          ((tsupport_mul_subset_left.trans (hψ_cd j).2.2).trans
            ((Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (by linarith [(hcr j).1]))).trans
              ((hcr j).2.trans (subset_closure.trans hV_sub)))))) := fun j ↦
      twC2Val_spec hk1 hkN hΩ_open hΩ_conn hV_open hV_comp hV_sub hu' ((hψ_cd j).1.mul hφ)
        ((hψ_cd j).2.1.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
        ((tsupport_mul_subset_left.trans (hψ_cd j).2.2).trans
          ((Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith [(hcr j).1]))).trans (hcr j).2))
    have hloc' := (ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic
      hk1 hkN hΩ_open hΩ_conn hu').2
    have hf'_int : Integrable (V.indicator fun y ↦ (u' y).toReal) volume :=
      (integrable_indicator_iff hV_open.measurableSet).mpr
        ((hloc'.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure)
    have hsum_t := tendsto_finsetSum Finset.univ fun j _ ↦ ht_j j
    have heq_n : ∀ n : ℕ,
        (∑ j : Fin p, ∫ x in tsupport (fun y ↦ ψ j y * φ y), (ψ j x * φ x) *
          kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (u' y).toReal)) x ∂volume) =
        ∫ x in tsupport φ, φ x *
          kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (u' y).toReal)) x ∂volume := fun n ↦ by
      have hcd_n : ContDiff ℝ 3 (mollify (canonEps n) (canonEps_pos n)
          (V.indicator fun y ↦ (u' y).toReal)) :=
        (contDiff_mollify (canonEps_pos n) hf'_int.locallyIntegrable).of_le
          (show (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
      have hSk_cont : Continuous (fun x ↦
          kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (u' y).toReal)) x) :=
        continuous_iff_continuousAt.mpr fun x ↦ by
          simpa [kHessianOp_def] using
            (contDiffAt_elemSymmMatrix_hessianMatrix hcd_n.contDiffAt k).continuousAt
      have hpiece_eq : ∀ j : Fin p,
          ∫ x in tsupport (fun y ↦ ψ j y * φ y), (ψ j x * φ x) *
            kHessianOp k (mollify (canonEps n) (canonEps_pos n)
              (V.indicator fun y ↦ (u' y).toReal)) x ∂volume =
          ∫ x in tsupport φ, (ψ j x * φ x) *
            kHessianOp k (mollify (canonEps n) (canonEps_pos n)
              (V.indicator fun y ↦ (u' y).toReal)) x ∂volume := fun j ↦ by
        symm
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (isClosed_tsupport φ).measurableSet.nullMeasurableSet
          tsupport_mul_subset_right (Eventually.of_forall fun x ⟨_, hnot⟩ ↦ ?_)
        have h0 : ψ j x * φ x = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y ↦ ψ j y * φ y) hnot
        simp [h0]
      simp_rw [hpiece_eq]
      have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin p)), IntegrableOn (fun x ↦
          (ψ j x * φ x) * kHessianOp k (mollify (canonEps n) (canonEps_pos n)
            (V.indicator fun y ↦ (u' y).toReal)) x) (tsupport φ) volume := fun j _ ↦
        (((hψ_cd j).1.continuous.mul hφ.continuous).mul hSk_cont).continuousOn.integrableOn_compact
          hφ_supp
      rw [← integral_finset_sum_aux Finset.univ hint_j]
      refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun x hx ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, hψ_sum x hx, one_mul]
    exact tendsto_nhds_unique ht_all (hsum_t.congr heq_n)
  rw [hsum_val hu]
  have heq_seq : (fun m ↦ twC2Val hk1 hkN hΩ_open hΩ_conn (huSeq m) hφ hφ_supp hφ_sub) =
      fun m ↦ ∑ j : Fin p, twC2Val hk1 hkN hΩ_open hΩ_conn (huSeq m) ((hψ_cd j).1.mul hφ)
        ((hψ_cd j).2.1.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
        ((tsupport_mul_subset_left.trans (hψ_cd j).2.2).trans
          ((Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith [(hcr j).1]))).trans
            ((hcr j).2.trans (subset_closure.trans hV_sub)))) :=
    funext fun m ↦ hsum_val (huSeq m)
  rw [heq_seq]
  exact tendsto_finsetSum Finset.univ fun j _ ↦ hpiece j

end TrudingerWangLimit

end TauCeti.PDE
