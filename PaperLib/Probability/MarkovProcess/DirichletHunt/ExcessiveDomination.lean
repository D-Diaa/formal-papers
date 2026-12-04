/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt.SemigroupRegularity

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Resolvent Approximations, Excessivity, and 1-Excessive Domination

Develops `ℰ₁`-convergence of dyadic resolvent Riemann sums and scaled resolvents `α G_α u → u`,
establishes `α`-excessivity of resolvents and `1`-excessivity of equilibrium potentials, and proves
the `1`-excessive domination lemma for `ProbabilityTheory.SymmetricDirichletForm` under standard
Lean axioms.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal Topology

open ProbabilityTheory ProbabilityTheory.SymmetricDirichletForm

namespace PaperLib.ProbabilityTheory.SymmetricDirichletForm

variable {E : Type*} [MeasurableSpace E] {m : Measure E}

section Helpers

private abbrev E1 (ℰ : SymmetricDirichletForm m) :=
  Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one

private lemma le_of_sq_le_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma isClosed_ae_le_fn (φ : E → ℝ) : IsClosed {f : Lp ℝ 2 m | (f : E → ℝ) ≤ᵐ[m] φ} := by
  rw [← isSeqClosed_iff_isClosed]; intro u g hu hlim
  obtain ⟨σ, -, hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr fun k ↦ hu (σ k), hσ] with x hx hxlim
  exact le_of_tendsto hxlim (Eventually.of_forall fun k ↦ hx k)

private lemma ae_sub_nonneg_of_le {f g : Lp ℝ 2 m} (h : (f : E → ℝ) ≤ᵐ[m] g) :
    (0 : E → ℝ) ≤ᵐ[m] ((g - f : Lp ℝ 2 m) : E → ℝ) := by
  filter_upwards [h, Lp.coeFn_sub g f] with x hx hs
  change (0 : ℝ) ≤ (g - f) x; rw [hs, Pi.sub_apply]; linarith

private lemma ae_le_of_sub_nonneg {f g : Lp ℝ 2 m}
    (h : (0 : E → ℝ) ≤ᵐ[m] ((g - f : Lp ℝ 2 m) : E → ℝ)) : (f : E → ℝ) ≤ᵐ[m] g := by
  filter_upwards [h, Lp.coeFn_sub g f] with x hx hs
  have h1 : (0 : ℝ) ≤ (g - f) x := hx; rw [hs, Pi.sub_apply] at h1; linarith

private lemma ae_add_smul_le {φ : E → ℝ} (hφ : (0 : E → ℝ) ≤ᵐ[m] φ) {a b : ℝ} {x y : Lp ℝ 2 m}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hx : (x : E → ℝ) ≤ᵐ[m] φ) (hy : (y : E → ℝ) ≤ᵐ[m] φ) :
    ((a • x + b • y : Lp ℝ 2 m) : E → ℝ) ≤ᵐ[m] φ := by
  filter_upwards [hx, hy, hφ, Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x,
    Lp.coeFn_smul b y] with z h1 h2 h0 hadd hs1 hs2
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  nlinarith [show (0 : ℝ) ≤ φ z from h0, show x z ≤ φ z from h1, show y z ≤ φ z from h2]

private lemma resolvent_mono_ae (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α)
    {f g : Lp ℝ 2 m} (hfg : (f : E → ℝ) ≤ᵐ[m] g) :
    (ℰ.resolvent hα f : E → ℝ) ≤ᵐ[m] (ℰ.resolvent hα g : E → ℝ) := by
  rw [ℰ.resolvent_apply, ℰ.resolvent_apply]
  exact (Lp.coeFn_le _ _).mpr
    (Analysis.dirichletResolvent_mono ℰ.isBeurlingDeny hα ((Lp.coeFn_le f g).mp hfg))

private lemma lp_inner_nonneg_of_ae_nonneg {f g : Lp ℝ 2 m}
    (hf : (0 : E → ℝ) ≤ᵐ[m] f) (hg : (0 : E → ℝ) ≤ᵐ[m] g) : 0 ≤ ⟪f, g⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_nonneg_of_ae (hf.mp (hg.mono fun _ hgx hfx ↦ mul_nonneg hgx hfx))

private lemma lp_ae_nonneg_of_forall_inner_nonneg {g : Lp ℝ 2 m}
    (h : ∀ w : Lp ℝ 2 m, (0 : E → ℝ) ≤ᵐ[m] w → 0 ≤ ⟪g, w⟫_ℝ) : (0 : E → ℝ) ≤ᵐ[m] g := by
  let w : Lp ℝ 2 m := (-g) ⊔ 0
  have hw_ae : ∀ᵐ x ∂m, w x = max (-g x) 0 := by
    filter_upwards [Lp.coeFn_sup (-g) (0 : Lp ℝ 2 m), Lp.coeFn_neg g, Lp.coeFn_zero ℝ 2 m]
      with x hsup hneg h0
    change ((-g) ⊔ (0 : Lp ℝ 2 m)) x = _
    rw [hsup, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply]
  have hinner_eq : ⟪g, w⟫_ℝ = -‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae (hw_ae.mono fun x hwx ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, hwx]
    by_cases hgx : 0 ≤ g x
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith)]; ring
  have hw_zero : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by
      have hwnn : (0 : E → ℝ) ≤ᵐ[m] w :=
        hw_ae.mono fun x hx ↦ by change (0 : ℝ) ≤ w x; rw [hx]; exact le_max_right _ _
      linarith [h w hwnn])
    (sq_nonneg _)))
  filter_upwards [hw_ae,
    show (w : E → ℝ) =ᵐ[m] (0 : E → ℝ) by rw [hw_zero]; exact Lp.coeFn_zero ℝ 2 m] with x hwx h0
  have h1 : max (-g x) 0 = 0 := by rw [← hwx]; simpa [Pi.zero_apply] using h0
  change (0 : ℝ) ≤ g x; linarith [le_max_left (-g x) 0]

private lemma exp_smul_apply_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (T : X →L[ℝ] X) (x : X) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹ • (T ^ n) x))
      atTop (𝓝 (NormedSpace.exp T x)) := by
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • T ^ n) (NormedSpace.exp T) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    simpa [NormedSpace.expSeries_apply_eq] using (NormedSpace.expSeries_summable (𝕂 := ℝ) T).hasSum
  simpa [ContinuousLinearMap.apply_apply] using
    (hsum.map (ContinuousLinearMap.apply ℝ X x)
      (ContinuousLinearMap.apply ℝ X x).continuous).tendsto_sum_nat

private lemma exp_neg_smul_exp_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {S : Set X} (hS_closed : IsClosed S) (h0 : (0 : X) ∈ S)
    (hS_comb : ∀ {a b : ℝ} {x y : X}, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → x ∈ S → y ∈ S →
      a • x + b • y ∈ S)
    {K : X →L[ℝ] X} {c : ℝ} (hc : 0 ≤ c) {x : X} (hpow : ∀ n : ℕ, (K ^ n) x ∈ S) :
    (Real.exp (-c) • NormedSpace.exp (c • K)) x ∈ S := by
  have hsubconv : ∀ s : Finset ℕ, ∀ w : ℕ → ℝ, (∀ n ∈ s, 0 ≤ w n) → ∑ n ∈ s, w n ≤ 1 →
      (∀ n ∈ s, (K ^ n) x ∈ S) → ∑ n ∈ s, w n • (K ^ n) x ∈ S := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intros; simpa using h0
    | @insert a s ha ih =>
      intro w hw hsum hmem; rw [Finset.sum_insert ha] at hsum ⊢
      let W : ℝ := ∑ n ∈ s, w n
      rcases (Finset.sum_nonneg fun n hn ↦ hw n (Finset.mem_insert_of_mem hn)).eq_or_lt with
        hWz | hWpos
      · rw [Finset.sum_eq_zero fun n hn ↦ by
          rw [le_antisymm ((Finset.single_le_sum (fun k hk ↦ hw k (Finset.mem_insert_of_mem hk))
            hn).trans hWz.symm.le) (hw n (Finset.mem_insert_of_mem hn)), zero_smul]]
        simpa using hS_comb (hw a (Finset.mem_insert_self a s)) le_rfl (by linarith)
          (hmem a (Finset.mem_insert_self a s)) h0
      · rw [show ∑ n ∈ s, w n • (K ^ n) x = W • ∑ n ∈ s, (w n / W) • (K ^ n) x by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
            rw [smul_smul, mul_div_cancel₀ _ hWpos.ne']]
        exact hS_comb (hw a (Finset.mem_insert_self a s)) hWpos.le hsum
          (hmem a (Finset.mem_insert_self a s)) (ih (fun n ↦ w n / W)
            (fun n hn ↦ div_nonneg (hw n (Finset.mem_insert_of_mem hn)) hWpos.le)
            (by rw [← Finset.sum_div, div_self hWpos.ne'])
            (fun n hn ↦ hmem n (Finset.mem_insert_of_mem hn)))
  refine hS_closed.mem_of_tendsto ((exp_smul_apply_tendsto (c • K) x).const_smul (Real.exp (-c)))
    (Eventually.of_forall fun N ↦ ?_)
  rw [show Real.exp (-c) • ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • ((c • K) ^ n) x =
      ∑ n ∈ Finset.range N, (Real.exp (-c) * (c ^ n / (n.factorial : ℝ))) • (K ^ n) x by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_pow, FunLike.coe_smul, Pi.smul_apply, smul_smul, smul_smul]; congr 1; ring]
  refine hsubconv (Finset.range N) _ (fun _ _ ↦ by positivity) ?_ (fun n _ ↦ hpow n)
  rw [← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hc N) (Real.exp_nonneg (-c))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1

private lemma exists_weak_subseq_of_tendsto_lp (ℰ : SymmetricDirichletForm m)
    {f : Lp ℝ 2 m} {v : ℕ → ℰ.domain} {C : ℝ} (hC : 0 ≤ C)
    (hlim : Tendsto (fun n ↦ (v n : Lp ℝ 2 m)) atTop (𝓝 f))
    (hbdd : ∀ n, ℰ.innerOne (v n) (v n) ≤ C) :
    ∃ (hf : f ∈ ℰ.domain) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (E1 ℰ) ⟨v (σ k)⟩) atTop (𝓝 (toWeakSpace ℝ (E1 ℰ) ⟨⟨f, hf⟩⟩)) ∧
      ℰ.innerOne ⟨f, hf⟩ ⟨f, hf⟩ ≤ C := by
  let R : ℝ := Real.sqrt C
  have hw_ball (n : ℕ) : (⟨v n⟩ : (E1 ℰ)) ∈ Metric.closedBall (0 : (E1 ℰ)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_nonneg (Real.sqrt_nonneg C) ?_
    rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, Real.sq_sqrt hC]; exact hbdd n
  obtain ⟨_, ⟨w₀, hw₀_ball, rfl⟩, σ, hσ, hw_lim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := (E1 ℰ))) 0 R))
      (fun n ↦ Set.mem_image_of_mem _ (hw_ball n))
  have hw₀_eq : (w₀.toSub : Lp ℝ 2 m) = f := by
    have hinner (g : Lp ℝ 2 m) : ⟪g, (w₀.toSub : Lp ℝ 2 m)⟫_ℝ = ⟪g, f⟫_ℝ := by
      let ℓ : StrongDual ℝ (E1 ℰ) := (InnerProductSpace.toDual ℝ (Lp ℝ 2 m) g).comp
        (Analysis.DirichletEnergyVec.toLpCLM ℰ.isBeurlingDeny zero_lt_one)
      have hℓ (x : (E1 ℰ)) : ℓ x = ⟪g, (x.toSub : Lp ℝ 2 m)⟫_ℝ := by
        dsimp only [ℓ, ContinuousLinearMap.comp_apply]
        rw [Analysis.DirichletEnergyVec.toLpCLM_apply]; rfl
      have h1 : Tendsto (fun k ↦ ⟪g, (v (σ k) : Lp ℝ 2 m)⟫_ℝ) atTop
          (𝓝 ⟪g, (w₀.toSub : Lp ℝ 2 m)⟫_ℝ) := by
        simpa only [Function.comp_def, hℓ] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim) ℓ
      have h2 : Tendsto (fun k ↦ ⟪g, (v (σ k) : Lp ℝ 2 m)⟫_ℝ) atTop (𝓝 ⟪g, f⟫_ℝ) :=
        ((InnerProductSpace.toDual ℝ (Lp ℝ 2 m) g).continuous.tendsto f).comp
          (hlim.comp hσ.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    have hzero := hinner ((w₀.toSub : Lp ℝ 2 m) - f)
    rwa [← sub_eq_zero, ← inner_sub_right, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero, sub_eq_zero] at hzero
  have hf_mem : f ∈ ℰ.domain := hw₀_eq ▸ w₀.toSub.2
  have heq : (⟨⟨f, hf_mem⟩⟩ : (E1 ℰ)) = w₀ := by ext1; exact Subtype.ext hw₀_eq.symm
  refine ⟨hf_mem, σ, hσ, heq.symm ▸ hw_lim, ?_⟩
  rw [ℰ.innerOne_self_eq_energyOneVec_norm_sq, heq]
  rw [Metric.mem_closedBall, dist_zero_right] at hw₀_ball
  exact (pow_le_pow_left₀ (norm_nonneg _) hw₀_ball 2).trans_eq (Real.sq_sqrt hC)

private lemma innerOne_add_smul_self (ℰ : SymmetricDirichletForm m) (c : ℝ) (u v : ℰ.domain) :
    ℰ.innerOne (u + c • v) (u + c • v) =
      ℰ.innerOne u u + 2 * c * ℰ.innerOne u v + c ^ 2 * ℰ.innerOne v v := by
  simp only [innerOne_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, Submodule.coe_add, Submodule.coe_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, conj_trivial, ℰ.isBeurlingDeny.symm v u,
    real_inner_comm (v : Lp ℝ 2 m) (u : Lp ℝ 2 m)]; ring

private lemma innerOne_sub_self_eq (ℰ : SymmetricDirichletForm m) (u v : ℰ.domain) :
    ℰ.innerOne (u - v) (u - v) = ℰ.innerOne u u + ℰ.innerOne v v - 2 * ℰ.innerOne v u := by
  simp only [innerOne_apply, map_sub, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left,
    inner_sub_right, ℰ.isBeurlingDeny.symm u v, real_inner_comm (u : Lp ℝ 2 m) (v : Lp ℝ 2 m)]
  ring

private lemma dyadic_sum_intervalIntegral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (N : ℕ) (φ : ℝ → Y) (hφ : Continuous φ) :
    ∑ j ∈ Finset.Icc 1 (N * 2 ^ N),
        ∫ t in (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)..((j : ℝ) / (2 : ℝ) ^ N), φ t =
      ∫ t in (0 : ℝ)..(N : ℝ), φ t := by
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / (2 : ℝ) ^ N
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N * 2 ^ N)
    (f := φ) (μ := volume) fun _ _ ↦ hφ.intervalIntegrable _ _
  rw [show pts 0 = 0 by simp [pts],
    show pts (N * 2 ^ N) = (N : ℝ) by dsimp [pts]; push_cast; field_simp] at hsum
  rw [← hsum]
  exact Finset.sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun _ h1 _ h2 h ↦ by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega), by omega⟩)
    (fun j hj ↦ by have : j - 1 + 1 = j := by have := Finset.mem_Icc.mp hj; omega
                   simp [pts, this])

private lemma exp_yosidaApproximation_eq (A : Lp ℝ 2 m →ₗ.[ℝ] Lp ℝ 2 m) (t lam : ℝ) :
    NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) =
      Real.exp (-(t * lam)) • NormedSpace.exp ((t * lam) • (lam • LinearPMap.resolvent A lam)) := by
  rw [TauCeti.Semigroups.exp_yosidaApproximation, NormedSpace.exp_real_smul_one,
    smul_mul_assoc, one_mul, smul_smul, show (t * lam) * lam = t * lam ^ 2 by ring]

end Helpers

/-! ### Section 4: Resolvent Riemann Sums in `ℰ₁`-Norm -/

section ResolventRiemannSums

/-- Dyadic Riemann sum approximation to the `α`-resolvent `G_α f` in `ℰ.domain`. -/
noncomputable def resolventRiemannSum (ℰ : SymmetricDirichletForm m) (α : ℝ) (N : ℕ)
    (f : ℰ.domain) : ℰ.domain :=
  ∑ j ∈ Finset.Icc 1 (N * 2 ^ N),
    ((2 : ℝ)⁻¹ ^ N * Real.exp (-α * ((j : ℝ) / (2 : ℝ) ^ N))) •
      ⟨(semigroup ℰ) (((j : ℝ≥0) / (2 : ℝ≥0) ^ N)) (f : Lp ℝ 2 m), (semigroup_mem_domain ℰ) _ f⟩

/-- Definitional unfolding of `SymmetricDirichletForm.resolventRiemannSum`. -/
theorem resolventRiemannSum_def (ℰ : SymmetricDirichletForm m) (α : ℝ) (N : ℕ) (f : ℰ.domain) :
    (resolventRiemannSum ℰ) α N f =
      ∑ j ∈ Finset.Icc 1 (N * 2 ^ N),
        ((2 : ℝ)⁻¹ ^ N * Real.exp (-α * ((j : ℝ) / (2 : ℝ) ^ N))) •
          ⟨(semigroup ℰ) (((j : ℝ≥0) / (2 : ℝ≥0) ^ N)) (f : Lp ℝ 2 m),
            (semigroup_mem_domain ℰ) _ f⟩ := by rfl

/-- Evaluation formula for `SymmetricDirichletForm.resolventRiemannSum`. -/
@[simp, grind =]
theorem resolventRiemannSum_apply (ℰ : SymmetricDirichletForm m) (α : ℝ) (N : ℕ) (f : ℰ.domain) :
    (resolventRiemannSum ℰ) α N f =
      ∑ j ∈ Finset.Icc 1 (N * 2 ^ N),
        ((2 : ℝ)⁻¹ ^ N * Real.exp (-α * ((j : ℝ) / (2 : ℝ) ^ N))) •
          ⟨(semigroup ℰ) (((j : ℝ≥0) / (2 : ℝ≥0) ^ N)) (f : Lp ℝ 2 m),
            (semigroup_mem_domain ℰ) _ f⟩ := by rfl

private lemma energyOne_semigroup_sub_le (ℰ : SymmetricDirichletForm m) (f : ℰ.domain)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ‖(⟨⟨(semigroup ℰ) t f.1, (semigroup_mem_domain ℰ) t f⟩⟩ : (E1 ℰ)) -
      ⟨⟨(semigroup ℰ) s f.1, (semigroup_mem_domain ℰ) s f⟩⟩‖ ≤
    ‖(⟨⟨(semigroup ℰ) (t - s) f.1, (semigroup_mem_domain ℰ) (t - s) f⟩⟩ : (E1 ℰ)) - ⟨f⟩‖ := by
  let d : ℰ.domain := ⟨(semigroup ℰ) (t - s) f.1, (semigroup_mem_domain ℰ) (t - s) f⟩ - f
  have heq : (⟨⟨(semigroup ℰ) t f.1, (semigroup_mem_domain ℰ) t f⟩⟩ : (E1 ℰ)) -
      ⟨⟨(semigroup ℰ) s f.1, (semigroup_mem_domain ℰ) s f⟩⟩ =
      ⟨⟨(semigroup ℰ) s d.1, (semigroup_mem_domain ℰ) s d⟩⟩ := by
    ext1; ext1
    change (semigroup ℰ) t f.1 - (semigroup ℰ) s f.1 =
      (semigroup ℰ) s ((semigroup ℰ) (t - s) f.1 - f.1)
    rw [map_sub, ← (semigroup ℰ).toStronglyContinuousSemigroup_apply,
      ← (semigroup ℰ).toStronglyContinuousSemigroup_apply,
      ← (semigroup ℰ).toStronglyContinuousSemigroup_apply, ← ContinuousLinearMap.comp_apply,
      ← (semigroup ℰ).toStronglyContinuousSemigroup.map_add, add_tsub_cancel_of_le hst]
  rw [heq, show (⟨⟨(semigroup ℰ) (t - s) f.1, (semigroup_mem_domain ℰ) (t - s) f⟩⟩ : (E1 ℰ)) -
    ⟨f⟩ = ⟨d⟩ by ext1; rfl]
  refine le_of_sq_le_nonneg (norm_nonneg _) ?_
  rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, ← ℰ.innerOne_self_eq_energyOneVec_norm_sq]
  exact (innerOne_semigroup_le ℰ) s d

private lemma tendsto_energyOne_norm_zero (ℰ : SymmetricDirichletForm m) (f : ℰ.domain) :
    Tendsto (fun s : ℝ≥0 ↦ ‖(⟨⟨(semigroup ℰ) s f.1, (semigroup_mem_domain ℰ) s f⟩⟩ : (E1 ℰ)) - ⟨f⟩‖)
      (𝓝 0) (𝓝 0) := by
  have hsq : Tendsto (fun s : ℝ≥0 ↦
      ‖(⟨⟨(semigroup ℰ) s f.1, (semigroup_mem_domain ℰ) s f⟩⟩ : (E1 ℰ)) - ⟨f⟩‖ ^ 2) (𝓝 0) (𝓝 0) :=
    ((tendsto_semigroup_innerOne ℰ) f).congr fun s ↦ by
      rw [ℰ.innerOne_self_eq_energyOneVec_norm_sq]; congr 1
  have h0 := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq
  rw [Real.sqrt_zero] at h0; exact h0.congr fun s ↦ Real.sqrt_sq (norm_nonneg _)

private lemma continuous_semigroup_energyOne (ℰ : SymmetricDirichletForm m) (f : ℰ.domain) :
    Continuous (fun t : ℝ≥0 ↦
      (⟨⟨(semigroup ℰ) t f.1, (semigroup_mem_domain ℰ) t f⟩⟩ : (E1 ℰ))) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp ((tendsto_energyOne_norm_zero ℰ) f) ε hε
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩; rw [dist_eq_norm]
  rcases le_total t₀ t with hle | hle
  · have hnn : (0 : ℝ) ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)
    exact ((energyOne_semigroup_sub_le ℰ) f hle).trans_lt (by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hball (by
        rw [NNReal.dist_eq, NNReal.coe_sub hle, NNReal.coe_zero, sub_zero, abs_of_nonneg hnn]
        rwa [NNReal.dist_eq, abs_of_nonneg hnn] at ht))
  · have hnn : (0 : ℝ) ≤ (t₀ : ℝ) - (t : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)
    rw [norm_sub_rev]
    exact ((energyOne_semigroup_sub_le ℰ) f hle).trans_lt (by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hball (by
        rw [NNReal.dist_eq, NNReal.coe_sub hle, NNReal.coe_zero, sub_zero, abs_of_nonneg hnn]
        rwa [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg hnn] at ht))

/-- `ℰ₁`-convergence of dyadic Riemann sums to `ℰ.resolvent hα f` for every `f ∈ ℰ.domain` and
`α > 0`. -/
theorem tendsto_resolventRiemannSum_innerOne (ℰ : SymmetricDirichletForm m)
    {α : ℝ} (hα : 0 < α) (f : ℰ.domain) :
    Tendsto (fun N : ℕ ↦
      ℰ.innerOne ((resolventRiemannSum ℰ) α N f - ℰ.resolvent hα (f : Lp ℝ 2 m))
        ((resolventRiemannSum ℰ) α N f - ℰ.resolvent hα (f : Lp ℝ 2 m)))
      atTop (𝓝 0) := by
  let toLp := Analysis.DirichletEnergyVec.toLpCLM ℰ.isBeurlingDeny zero_lt_one
  let F : ℝ≥0 → (E1 ℰ) := fun t ↦ ⟨⟨(semigroup ℰ) t f.1, (semigroup_mem_domain ℰ) t f⟩⟩
  let g : ℝ → (E1 ℰ) := fun t ↦ Real.exp (-α * t) • F t.toNNReal
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (((continuous_semigroup_energyOne ℰ) f).comp continuous_real_toNNReal)
  have hF_norm (s : ℝ≥0) : ‖F s‖ ≤ ‖(⟨f⟩ : (E1 ℰ))‖ := le_of_sq_le_nonneg (norm_nonneg _) (by
    rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, ← ℰ.innerOne_self_eq_energyOneVec_norm_sq]
    exact (innerOne_semigroup_le ℰ) s f)
  have hg_norm (t : ℝ) : ‖g t‖ ≤ Real.exp (-α * t) * ‖(⟨f⟩ : (E1 ℰ))‖ := by
    dsimp [g]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hF_norm _) (Real.exp_nonneg _)
  have hg_int : IntegrableOn g (Set.Ioi 0) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const ‖(⟨f⟩ : (E1 ℰ))‖).mono'
      hg_cont.aestronglyMeasurable (ae_of_all _ hg_norm)
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), g t = ⟨ℰ.resolvent hα f.1⟩ := by
    have hlp : toLp (∫ t in Set.Ioi (0 : ℝ), g t) = toLp ⟨ℰ.resolvent hα f.1⟩ := by
      rw [← toLp.integral_comp_comm hg_int, Analysis.DirichletEnergyVec.toLpCLM_apply,
        ← (semigroup_resolvent_eq ℰ) hα f.1,
        TauCeti.Semigroups.ContractionSemigroup.resolvent_apply]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [g, F]; rw [map_smul, Analysis.DirichletEnergyVec.toLpCLM_apply,
        (semigroup ℰ).toStronglyContinuousSemigroup.realOperator_def, neg_mul]; rfl
    rw [Analysis.DirichletEnergyVec.toLpCLM_apply, Analysis.DirichletEnergyVec.toLpCLM_apply] at hlp
    ext1; exact Subtype.ext hlp
  have hnorm_lim : Tendsto (fun N : ℕ ↦ ‖(⟨(resolventRiemannSum ℰ) α N f⟩ : (E1 ℰ)) -
      ⟨ℰ.resolvent hα f.1⟩‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhds_nhds.mp ((tendsto_energyOne_norm_zero ℰ) f) (α * ε / 3) (by positivity)
    have hpow_lim : Tendsto (fun N : ℕ ↦ ((2 : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hEv2_lim : Tendsto (fun N : ℕ ↦ (‖(⟨f⟩ : (E1 ℰ))‖ + 1) * (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) := by
      simpa [mul_zero] using hpow_lim.const_mul (‖(⟨f⟩ : (E1 ℰ))‖ + 1)
    have hEv3_lim : Tendsto (fun N : ℕ ↦ (‖(⟨f⟩ : (E1 ℰ))‖ / α) * Real.exp (-α * (N : ℝ)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_mul] using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
          tendsto_natCast_atTop_atTop)).const_mul (‖(⟨f⟩ : (E1 ℰ))‖ / α)
    filter_upwards [hpow_lim.eventually (Iio_mem_nhds hδ),
      hEv2_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)),
      hEv3_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))] with N h1 h2 h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← hint_eq]
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), g t =
        (∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t) + ∫ t in Set.Ioi (N : ℝ), g t := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg N))),
        Set.Ioc_union_Ioi_eq_Ioi (Nat.cast_nonneg N)]
    have htail : ‖∫ t in Set.Ioi (N : ℝ), g t‖ < ε / 3 := by
      refine (norm_integral_le_of_norm_le
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) (N : ℝ)).mul_const ‖(⟨f⟩ : (E1 ℰ))‖)
        (ae_of_all _ hg_norm)).trans_lt ?_
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hα) (N : ℝ)]
      convert h3 using 1; field_simp [hα.ne']
    let h : ℝ := (2 : ℝ)⁻¹ ^ N; have hh_pos : 0 < h := by positivity
    let mkH₁ : ℰ.domain →ₗ[ℝ] (E1 ℰ) :=
      { toFun := fun u ↦ ⟨u⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hS_int : (⟨(resolventRiemannSum ℰ) α N f⟩ : (E1 ℰ)) - ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t =
        ∑ j ∈ Finset.Icc 1 (N * 2 ^ N),
          ∫ t in (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)..((j : ℝ) / (2 : ℝ) ^ N),
            (g ((j : ℝ) / (2 : ℝ) ^ N) - g t) := by
      have hS_eq : (⟨(resolventRiemannSum ℰ) α N f⟩ : (E1 ℰ)) =
          ∑ j ∈ Finset.Icc 1 (N * 2 ^ N), h • g ((j : ℝ) / (2 : ℝ) ^ N) := by
        change mkH₁ ((resolventRiemannSum ℰ) α N f) = _
        rw [resolventRiemannSum_apply, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (h * Real.exp (-α * ((j : ℝ) / (2 : ℝ) ^ N))) • F ((j : ℝ≥0) / (2 : ℝ≥0) ^ N) =
          h • (Real.exp (-α * ((j : ℝ) / (2 : ℝ) ^ N)) • F ((j : ℝ) / (2 : ℝ) ^ N).toNNReal)
        rw [show ((j : ℝ) / (2 : ℝ) ^ N).toNNReal = (j : ℝ≥0) / (2 : ℝ≥0) ^ N by
          ext; simp [Real.coe_toNNReal _ (by positivity : 0 ≤ (j : ℝ) / (2 : ℝ) ^ N)], smul_smul]
      rw [hS_eq, ← intervalIntegral.integral_of_le (Nat.cast_nonneg N),
        ← dyadic_sum_intervalIntegral N g hg_cont, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlen : (j : ℝ) / (2 : ℝ) ^ N - ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N = h := by
        dsimp [h]; rw [Nat.cast_sub (Finset.mem_Icc.mp hj).1, Nat.cast_one, sub_div,
          sub_sub_cancel, one_div, inv_pow]
      rw [show h • g ((j : ℝ) / (2 : ℝ) ^ N) =
          ∫ _ in (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)..((j : ℝ) / (2 : ℝ) ^ N),
            g ((j : ℝ) / (2 : ℝ) ^ N) by rw [intervalIntegral.integral_const, hlen],
        ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (hg_cont.intervalIntegrable _ _)]
    have hmain : ‖(⟨(resolventRiemannSum ℰ) α N f⟩ : (E1 ℰ)) -
        ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t‖ < 2 * ε / 3 := by
      have hstep_le (j : ℕ) (hj : j ∈ Finset.Icc 1 (N * 2 ^ N)) :
          ‖∫ t in (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)..((j : ℝ) / (2 : ℝ) ^ N),
              (g ((j : ℝ) / (2 : ℝ) ^ N) - g t)‖ ≤
            ∫ t in (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)..((j : ℝ) / (2 : ℝ) ^ N),
              Real.exp (-α * t) * (α * h * ‖(⟨f⟩ : (E1 ℰ))‖ + α * ε / 3) := by
        let tj : ℝ := (j : ℝ) / (2 : ℝ) ^ N
        refine intervalIntegral.norm_integral_le_of_norm_le
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) (by positivity))
          (ae_of_all _ fun t ht ↦ ?_)
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            continuous_const).intervalIntegrable _ _)
        have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
        have hdt : tj - t ≤ h := by
          have : tj - ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N = h := by
            dsimp [tj, h]; rw [Nat.cast_sub (Finset.mem_Icc.mp hj).1, Nat.cast_one, sub_div,
              sub_sub_cancel, one_div, inv_pow]
          linarith [ht.1]
        have hterm1 : ‖(Real.exp (-α * tj) - Real.exp (-α * t)) • F tj.toNNReal‖ ≤
            Real.exp (-α * t) * (α * h * ‖(⟨f⟩ : (E1 ℰ))‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          have hexp_sub : |Real.exp (-α * tj) - Real.exp (-α * t)| ≤
              Real.exp (-α * t) * (α * h) := by
            rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith [ht.2]))), neg_sub,
              show Real.exp (-α * t) - Real.exp (-α * tj) =
                Real.exp (-α * t) * (1 - Real.exp (-α * (tj - t))) by
                rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
            exact mul_le_mul_of_nonneg_left
              (by nlinarith [Real.add_one_le_exp (-α * (tj - t)), hα, hdt]) (Real.exp_nonneg _)
          exact (mul_le_mul hexp_sub (hF_norm _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hterm2 : ‖Real.exp (-α * t) • (F tj.toNNReal - F t.toNNReal)‖ ≤
            Real.exp (-α * t) * (α * ε / 3) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          have hnn_le : t.toNNReal ≤ tj.toNNReal := Real.toNNReal_le_toNNReal ht.2
          exact ((energyOne_semigroup_sub_le ℰ) f hnn_le).trans (by
            simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using (hball (by
              rw [NNReal.dist_eq, NNReal.coe_sub hnn_le, Real.coe_toNNReal _ (ht0.trans ht.2),
                Real.coe_toNNReal _ ht0, NNReal.coe_zero, sub_zero,
                abs_of_nonneg (sub_nonneg.mpr ht.2)]; exact hdt.trans_lt h1)).le)
        rw [show g tj - g t = (Real.exp (-α * tj) - Real.exp (-α * t)) • F tj.toNNReal +
          Real.exp (-α * t) • (F tj.toNNReal - F t.toNNReal) by
            dsimp [g]; rw [sub_smul, smul_sub]; abel]
        exact (norm_add_le _ _).trans (by linarith)
      rw [hS_int]
      have hsum_bound := (norm_sum_le _ _).trans (Finset.sum_le_sum hstep_le)
      rw [dyadic_sum_intervalIntegral N
        (fun t : ℝ ↦ Real.exp (-α * t) * (α * h * ‖(⟨f⟩ : (E1 ℰ))‖ + α * ε / 3))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const),
        intervalIntegral.integral_mul_const] at hsum_bound
      have hint_exp : ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-α * t) ≤ α⁻¹ := by
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        exact (setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0)
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (Eventually.of_forall Set.Ioc_subset_Ioi_self)).trans_eq
          (by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0]; simp [div_eq_mul_inv])
      have hfinal := mul_le_mul_of_nonneg_right hint_exp
        (by positivity : 0 ≤ α * h * ‖(⟨f⟩ : (E1 ℰ))‖ + α * ε / 3)
      have hsimp : α⁻¹ * (α * h * ‖(⟨f⟩ : (E1 ℰ))‖ + α * ε / 3) = h * ‖(⟨f⟩ : (E1 ℰ))‖ + ε / 3 := by
        field_simp [hα.ne']
      have h2' : (‖(⟨f⟩ : (E1 ℰ))‖ + 1) * h < ε / 3 := h2
      nlinarith [hh_pos]
    rw [show (⟨(resolventRiemannSum ℰ) α N f⟩ : (E1 ℰ)) - ∫ t in Set.Ioi (0 : ℝ), g t =
      ((⟨(resolventRiemannSum ℰ) α N f⟩ : (E1 ℰ)) - ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), g t) -
        ∫ t in Set.Ioi (N : ℝ), g t by rw [hsplit]; abel]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hsq := hnorm_lim.pow 2; rw [zero_pow two_ne_zero] at hsq
  exact hsq.congr fun N ↦ by
    rw [show (⟨(resolventRiemannSum ℰ) α N f⟩ : (E1 ℰ)) - ⟨ℰ.resolvent hα f.1⟩ =
      ⟨(resolventRiemannSum ℰ) α N f - ℰ.resolvent hα f.1⟩ by ext1; rfl,
      ← ℰ.innerOne_self_eq_energyOneVec_norm_sq]


/-- Strong `ℰ₁`-convergence of the scaled resolvent `α G_α u → u` as `α → ∞` on `ℰ.domain`. -/
theorem tendsto_resolvent_innerOne (ℰ : SymmetricDirichletForm m) (u : ℰ.domain) :
    Tendsto (fun α : ℝ ↦
      if hα : 0 < α then
        ℰ.innerOne (α • ℰ.resolvent hα (u : Lp ℝ 2 m) - u)
          (α • ℰ.resolvent hα (u : Lp ℝ 2 m) - u)
      else 0) atTop (𝓝 0) := by
  have hinner_tend : Tendsto (fun α : ℝ ↦
      if hα : 0 < α then ℰ.innerOne (α • ℰ.resolvent hα (u : Lp ℝ 2 m)) u else 0)
      atTop (𝓝 (ℰ.innerOne u u)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let R : ℝ := ‖(⟨u⟩ : (E1 ℰ))‖ + 1
    have hR : 0 < R := by positivity
    obtain ⟨_, hdist, ⟨f, rfl⟩⟩ :=
      Metric.dense_iff.mp (Analysis.dense_range_dirichletResolvent ℰ.isBeurlingDeny)
        (⟨u⟩ : (E1 ℰ)) (ε / (3 * R)) (by positivity)
    let v : ℰ.domain := ℰ.resolvent zero_lt_one f
    have hv_dist : ‖(⟨v⟩ : (E1 ℰ)) - ⟨u⟩‖ < ε / (3 * R) := by
      have hv_eq : (⟨v⟩ : (E1 ℰ)) = Analysis.dirichletResolvent ℰ.isBeurlingDeny zero_lt_one f := by
        ext1; exact ℰ.resolvent_apply zero_lt_one f
      rw [Metric.mem_ball, dist_eq_norm, ← hv_eq] at hdist; exact hdist
    have hv_inner (w : ℰ.domain) : ℰ.innerOne w v = ⟪(w : Lp ℝ 2 m), f⟫_ℝ := by
      rw [ℰ.innerOne_symm, innerOne_apply, ← one_mul ⟪(v : Lp ℝ 2 m), (w : Lp ℝ 2 m)⟫_ℝ]
      simpa only [real_inner_comm] using ℰ.resolvent_inner_eq zero_lt_one f w
    have hf_lim : Tendsto (fun α : ℝ ↦
        ⟪(if hα : 0 < α then α • ((ℰ.resolvent hα (u : Lp ℝ 2 m) : ℰ.domain) : Lp ℝ 2 m) else 0),
          f⟫_ℝ) atTop (𝓝 ⟪(u : Lp ℝ 2 m), f⟫_ℝ) :=
      ((Continuous.inner (𝕜 := ℝ) continuous_id
        (continuous_const (y := f))).continuousAt.tendsto).comp
        (ℰ.resolvent_strongCont (u : Lp ℝ 2 m))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      Metric.tendsto_nhds.mp hf_lim (ε / 3) (by positivity)] with α hα hαf
    simp only [hα, ↓reduceDIte] at hαf ⊢
    let w : ℰ.domain := α • ℰ.resolvent hα (u : Lp ℝ 2 m)
    have hw_norm : ‖(⟨w⟩ : (E1 ℰ))‖ ≤ ‖(⟨u⟩ : (E1 ℰ))‖ := by
      refine le_of_sq_le_nonneg (norm_nonneg _) ?_
      rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, ← ℰ.innerOne_self_eq_energyOneVec_norm_sq]
      exact (innerOne_smul_resolvent_le ℰ) hα u
    have h1 : |ℰ.innerOne w u - ℰ.innerOne w v| ≤ ‖(⟨w⟩ : (E1 ℰ))‖ * ‖(⟨v⟩ : (E1 ℰ)) - ⟨u⟩‖ := by
      rw [ℰ.innerOne_eq_energyOneVec_inner, ℰ.innerOne_eq_energyOneVec_inner, ← inner_sub_right,
        ← neg_sub (⟨v⟩ : (E1 ℰ)) ⟨u⟩, inner_neg_right, abs_neg]
      exact abs_real_inner_le_norm _ _
    have h2 : |ℰ.innerOne u v - ℰ.innerOne u u| ≤ ‖(⟨u⟩ : (E1 ℰ))‖ * ‖(⟨v⟩ : (E1 ℰ)) - ⟨u⟩‖ := by
      rw [ℰ.innerOne_eq_energyOneVec_inner, ℰ.innerOne_eq_energyOneVec_inner, ← inner_sub_right]
      exact abs_real_inner_le_norm _ _
    have h3 : |ℰ.innerOne w v - ℰ.innerOne u v| < ε / 3 := by
      rw [hv_inner w, hv_inner u]
      simpa only [Real.dist_eq, w, Submodule.coe_smul] using hαf
    have h1' : |ℰ.innerOne w u - ℰ.innerOne w v| < ε / 3 := by
      calc |ℰ.innerOne w u - ℰ.innerOne w v|
          ≤ ‖(⟨w⟩ : (E1 ℰ))‖ * ‖(⟨v⟩ : (E1 ℰ)) - ⟨u⟩‖ := h1
        _ ≤ R * ‖(⟨v⟩ : (E1 ℰ)) - ⟨u⟩‖ := by
            exact mul_le_mul_of_nonneg_right (hw_norm.trans (by linarith)) (norm_nonneg _)
        _ < R * (ε / (3 * R)) := mul_lt_mul_of_pos_left hv_dist hR
        _ = ε / 3 := by field_simp [hR.ne']
    have h2' : |ℰ.innerOne u v - ℰ.innerOne u u| < ε / 3 := by
      calc |ℰ.innerOne u v - ℰ.innerOne u u|
          ≤ ‖(⟨u⟩ : (E1 ℰ))‖ * ‖(⟨v⟩ : (E1 ℰ)) - ⟨u⟩‖ := h2
        _ ≤ R * ‖(⟨v⟩ : (E1 ℰ)) - ⟨u⟩‖ := by
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < R * (ε / (3 * R)) := mul_lt_mul_of_pos_left hv_dist hR
        _ = ε / 3 := by field_simp [hR.ne']
    rw [Real.dist_eq]
    calc |ℰ.innerOne w u - ℰ.innerOne u u|
        = |(ℰ.innerOne w u - ℰ.innerOne w v) + (ℰ.innerOne w v - ℰ.innerOne u v) +
            (ℰ.innerOne u v - ℰ.innerOne u u)| := by ring_nf
      _ ≤ |ℰ.innerOne w u - ℰ.innerOne w v| + |ℰ.innerOne w v - ℰ.innerOne u v| +
            |ℰ.innerOne u v - ℰ.innerOne u u| := by
          exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hupper : Tendsto (fun α : ℝ ↦
      2 * (ℰ.innerOne u u -
        if hα : 0 < α then ℰ.innerOne (α • ℰ.resolvent hα (u : Lp ℝ 2 m)) u else 0))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ℰ.innerOne u u)).sub hinner_tend
    simpa using h.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun α ↦ ?_) ?_ hupper
  · split_ifs
    · exact ℰ.innerOne_nonneg _
    · exact le_rfl
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    simp only [hα, ↓reduceDIte]
    rw [(innerOne_sub_self_eq ℰ), ℰ.innerOne_symm u (α • ℰ.resolvent hα (u : Lp ℝ 2 m))]
    linarith [(innerOne_smul_resolvent_le ℰ) hα u]

end ResolventRiemannSums

/-! ### Section 5: Excessivity and `1`-Excessive Domination Lemma -/

section Excessivity

/-- Every `α`-potential `G_α f` of a nonnegative function `f ≥ 0` a.e. is `α`-excessive:
`e^{-α t} T_t (G_α f) ≤ᵐ G_α f`. -/
theorem resolvent_excessive (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) (t : ℝ≥0)
    {f : Lp ℝ 2 m} (hf : (0 : E → ℝ) ≤ᵐ[m] f) :
    ((Real.exp (-α * (t : ℝ)) • (semigroup ℰ) t (ℰ.resolvent hα f : Lp ℝ 2 m) : Lp ℝ 2 m) :
      E → ℝ) ≤ᵐ[m] (ℰ.resolvent hα f : E → ℝ) := by
  let S := (semigroup ℰ)
  have hint := S.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand S.hasGrowthBound α
    (by simpa using hα) f
  have hL_eq : Real.exp (-α * (t : ℝ)) • S t (ℰ.resolvent hα f : Lp ℝ 2 m) =
      ∫ u in Set.Ioi (t : ℝ), Real.exp (-(α * u)) • S.realOperator u f := by
    rw [← (semigroup_resolvent_eq ℰ) hα f, S.resolvent_apply]
    let L : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m := Real.exp (-α * (t : ℝ)) • S t
    change L (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s)) • S.realOperator s f) = _
    rw [← L.integral_comp_comm hint,
      setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ show L _ =
          Real.exp (-(α * ((t : ℝ) + s))) • S.realOperator ((t : ℝ) + s) f by
        dsimp only [L]
        rw [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, ← Real.exp_add,
          ← S.toStronglyContinuousSemigroup_apply,
            ← S.toStronglyContinuousSemigroup.realOperator_coe,
          ← S.toStronglyContinuousSemigroup.realOperator_add_apply (t : ℝ) s t.coe_nonneg
            (le_of_lt hs)]; congr 2; ring),
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_left_eq_self
        (fun u ↦ (Set.Ioi (t : ℝ)).indicator (fun r ↦ Real.exp (-(α * r)) • S.realOperator r f) u)
        (t : ℝ)]
    congr 1; ext s; by_cases hs : (0 : ℝ) < s
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (t : ℝ) < (t : ℝ) + s by linarith)]
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (show ¬((t : ℝ) < (t : ℝ) + s) by linarith)]
  refine ae_le_of_sub_nonneg ?_
  rw [hL_eq, ← (semigroup_resolvent_eq ℰ) hα f, S.resolvent_apply,
    ← Set.Ioc_union_Ioi_eq_Ioi t.coe_nonneg,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi t.coe_nonneg)),
    add_sub_cancel_right]
  refine lp_ae_nonneg_of_forall_inner_nonneg fun w hw ↦ ?_
  rw [real_inner_comm, ← integral_inner (hint.mono_set Set.Ioc_subset_Ioi_self)]
  refine setIntegral_nonneg measurableSet_Ioc fun u _ ↦ ?_
  rw [inner_smul_right, S.toStronglyContinuousSemigroup.realOperator_def]
  exact mul_nonneg (Real.exp_nonneg _)
    (lp_inner_nonneg_of_ae_nonneg hw ((semigroup_nonneg ℰ) u.toNNReal hf))

private lemma equilibriumPotential_innerOne_nonneg (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) {v : ℰ.domain} (hv : (0 : E → ℝ) ≤ᵐ[m] (v : E → ℝ)) :
    0 ≤ ℰ.innerOne (ℰ.equilibriumPotential hU) v := by
  let e := ℰ.equilibriumPotential hU
  have hineq (ε : ℝ) (hε : 0 < ε) : 0 ≤ 2 * ℰ.innerOne e v + ε * ℰ.innerOne v v := by
    have hadm : ∀ᵐ x ∂m, x ∈ U → 1 ≤ ((e + ε • v : ℰ.domain) : E → ℝ) x := by
      filter_upwards [(ℰ.equilibriumPotential_ae_properties hU).2.2, hv,
        Lp.coeFn_add e.1 (ε • v.1), Lp.coeFn_smul ε v.1] with x h1 h2 hadd hsm hxU
      change 1 ≤ (e.1 + ε • v.1) x; have h2' : (0 : ℝ) ≤ (v : E → ℝ) x := h2
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, h1 hxU]; nlinarith
    have hle : ℰ.innerOne e e ≤ ℰ.innerOne (e + ε • v) (e + ε • v) := by
      rw [ℰ.equilibriumPotential_innerOne hU]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ℰ.openCap_le_of_ae hadm)
      rwa [ENNReal.toReal_ofReal (ℰ.innerOne_nonneg _)] at hto
    rw [(innerOne_add_smul_self ℰ)] at hle
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ε * (2 * ℰ.innerOne e v +
      ε * ℰ.innerOne v v)) hε
  by_contra hlt; push Not at hlt
  have h := hineq ((-ℰ.innerOne e v) / (ℰ.innerOne v v + 1))
    (div_pos (neg_pos.mpr hlt) (by linarith [ℰ.innerOne_nonneg v]))
  have : (-ℰ.innerOne e v) / (ℰ.innerOne v v + 1) * ℰ.innerOne v v ≤ -ℰ.innerOne e v := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [ℰ.innerOne_nonneg v])]; nlinarith
  linarith

private lemma equilibriumPotential_resolvent_excessive (ℰ : SymmetricDirichletForm m)
    {U : Set E} (hU : ℰ.openCap U < ⊤) {α : ℝ} (hα : 0 < α) :
    ((α • (ℰ.resolvent (by linarith : 0 < α + 1) (ℰ.equilibriumPotential hU : Lp ℝ 2 m) :
        Lp ℝ 2 m) : Lp ℝ 2 m) : E → ℝ) ≤ᵐ[m] (ℰ.equilibriumPotential hU : E → ℝ) := by
  let e := ℰ.equilibriumPotential hU
  have hα1 : 0 < α + 1 := by linarith
  let w : ℰ.domain := α • ℰ.resolvent hα1 e.1 - e
  let wPos : ℰ.domain := ⟨w.1 ⊔ 0, ℰ.isBeurlingDeny.sup_mem w 0⟩
  let wNeg : ℰ.domain := ⟨(-w.1) ⊔ 0, ℰ.isBeurlingDeny.sup_mem (-w) 0⟩
  have hpn_ae : ∀ᵐ x ∂m, wPos.1 x = max (w.1 x) 0 ∧ wNeg.1 x = max (-w.1 x) 0 ∧
      (|w.1|) x = |w.1 x| := by
    filter_upwards [Lp.coeFn_sup w.1 (0 : Lp ℝ 2 m), Lp.coeFn_sup (-w.1) (0 : Lp ℝ 2 m),
      Lp.coeFn_neg w.1, Lp.coeFn_abs w.1, Lp.coeFn_zero ℝ 2 m] with x hsp hsn hneg habs h0
    refine ⟨?_, ?_, habs⟩
    · change (w.1 ⊔ 0) x = _; rw [hsp, Pi.sup_apply, h0, Pi.zero_apply]
    · change ((-w.1) ⊔ 0) x = _; rw [hsn, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply]
  have hw_decomp : w = wPos - wNeg := by
    ext1; refine Lp.ext ?_
    filter_upwards [hpn_ae, Lp.coeFn_sub wPos.1 wNeg.1] with x ⟨hp, hn, _⟩ hs
    change w.1 x = (wPos.1 - wNeg.1) x; rw [hs, Pi.sub_apply, hp, hn]
    by_cases hx : 0 ≤ w.1 x
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hw_abs : (⟨|w.1|, ℰ.isBeurlingDeny.abs_mem w⟩ : ℰ.domain) = wPos + wNeg := by
    ext1; refine Lp.ext ?_
    filter_upwards [hpn_ae, Lp.coeFn_add wPos.1 wNeg.1] with x ⟨hp, hn, ha⟩ hs
    change (|w.1|) x = (wPos.1 + wNeg.1) x; rw [hs, Pi.add_apply, hp, hn, ha]
    by_cases hx : 0 ≤ w.1 x
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [abs_of_neg (not_le.mp hx), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hform_cross : ℰ.form wPos wNeg ≤ 0 := by
    have habs_le := ℰ.isBeurlingDeny.energy_abs_le w; rw [hw_abs] at habs_le
    conv_rhs at habs_le => rw [hw_decomp]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      ℰ.isBeurlingDeny.symm wNeg wPos] at habs_le; linarith
  have hlp_cross : ⟪wPos.1, wNeg.1⟫_ℝ = 0 := by
    rw [L2.inner_def]; refine integral_eq_zero_of_ae (hpn_ae.mono fun x ⟨hp, hn, _⟩ ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, hp, hn, Pi.zero_apply]
    by_cases hx : 0 ≤ w.1 x
    · rw [max_eq_right (by linarith : -w.1 x ≤ 0)]; ring
    · rw [max_eq_right (by linarith : w.1 x ≤ 0)]; ring
  have hwPos_nonneg : (0 : E → ℝ) ≤ᵐ[m] (wPos : E → ℝ) := by
    refine hpn_ae.mono fun x ⟨hp, _, _⟩ ↦ ?_; change (0 : ℝ) ≤
      wPos.1 x; rw [hp]; exact le_max_right _ _
  have hres_inner : ℰ.innerOne (α • ℰ.resolvent hα1 e.1) wPos ≤ 0 := by
    have h1 : ℰ.innerOne (ℰ.resolvent hα1 e.1) wPos = ⟪-w.1, wPos.1⟫_ℝ := by
      have h := ℰ.resolvent_inner_eq hα1 e.1 wPos
      have h2 : e.1 - α • (ℰ.resolvent hα1 e.1 : Lp ℝ 2 m) = -w.1 := by
        change e.1 - α • (ℰ.resolvent hα1 e.1 : Lp ℝ 2 m) =
          -(α • (ℰ.resolvent hα1 e.1 : Lp ℝ 2 m) - e.1); abel
      rw [← h2, innerOne_apply, inner_sub_left, inner_smul_left, conj_trivial]; linarith
    rw [innerOne_smul_left, h1, inner_neg_left, hw_decomp, Submodule.coe_sub, inner_sub_left,
      real_inner_comm wPos.1 wNeg.1, hlp_cross, sub_zero, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖wPos.1‖]
  have hw_inner_le : ℰ.innerOne w wPos ≤ 0 := by
    have hsub : ℰ.innerOne w wPos =
      ℰ.innerOne (α • ℰ.resolvent hα1 e.1) wPos - ℰ.innerOne e wPos := by
      simp only [w, innerOne_apply, map_sub, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left]
      ring
    linarith [(equilibriumPotential_innerOne_nonneg (ℰ := ℰ)) hU hwPos_nonneg]
  have hw_inner_ge : ℰ.innerOne wPos wPos ≤ ℰ.innerOne w wPos := by
    have hsub : ℰ.innerOne w wPos = ℰ.innerOne wPos wPos - ℰ.innerOne wPos wNeg := by
      conv_lhs => rw [hw_decomp]
      simp only [innerOne_apply, map_sub, LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left,
        ℰ.isBeurlingDeny.symm wNeg wPos, real_inner_comm wNeg.1 wPos.1]; ring
    have hcross : ℰ.innerOne wPos wNeg ≤ 0 := by
      rw [innerOne_apply, hlp_cross, add_zero]; exact hform_cross
    linarith
  have hwPos_zero : wPos.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((ℰ.lp_norm_sq_le_innerOne wPos).trans (hw_inner_ge.trans hw_inner_le)) (sq_nonneg _)))
  filter_upwards [hpn_ae, Lp.coeFn_sub (α • (ℰ.resolvent hα1 e.1 : Lp ℝ 2 m)) e.1,
    show (wPos : E → ℝ) =ᵐ[m] (0 : E → ℝ) by rw [hwPos_zero]; exact Lp.coeFn_zero ℝ 2 m]
    with x ⟨hp, _, _⟩ hsub hw0
  have h1 : max (w.1 x) 0 = 0 := by rw [← hp]; simpa [Pi.zero_apply] using hw0
  have hwx : ((α • (ℰ.resolvent hα1 e.1 : Lp ℝ 2 m)) - e.1) x ≤ 0 := (le_max_left _ 0).trans_eq h1
  rw [hsub, Pi.sub_apply] at hwx; linarith

/-- Every `1`-equilibrium potential `e_U` is `1`-excessive: `e^{-t} T_t e_U ≤ᵐ e_U`. -/
theorem equilibriumPotential_excessive (ℰ : SymmetricDirichletForm m) {U : Set E}
    (hU : ℰ.openCap U < ⊤) (t : ℝ≥0) :
    ((Real.exp (-(t : ℝ)) • (semigroup ℰ) t (ℰ.equilibriumPotential hU : Lp ℝ 2 m) : Lp ℝ 2 m) :
      E → ℝ) ≤ᵐ[m] (ℰ.equilibriumPotential hU : E → ℝ) := by
  let e := ℰ.equilibriumPotential hU
  have he0 : (0 : E → ℝ) ≤ᵐ[m] (e : E → ℝ) := (ℰ.equilibriumPotential_ae_properties hU).1
  have hgb := (semigroup ℰ).hasGrowthBound_of_nonneg_omega zero_le_one
  let S₁ := (semigroup ℰ).toStronglyContinuousSemigroup.expShiftContraction 1 hgb
  let B := S₁.toStronglyContinuousSemigroup.generator
  have hB_mdiss := S₁.isMDissipative_generator
  have hB_dense : Dense (B.domain : Set (Lp ℝ 2 m)) := by
    rw [S₁.toStronglyContinuousSemigroup.generator_domain]
    exact S₁.toStronglyContinuousSemigroup.dense_domain
  have hS₁_apply (s : ℝ≥0) (x : Lp ℝ 2 m) : S₁ s x = Real.exp (-(s : ℝ)) • (semigroup ℰ) s x := by
    have h := congr_arg (fun L : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m ↦ L x)
      ((semigroup ℰ).toStronglyContinuousSemigroup.expShiftContraction_apply 1 hgb s)
    simp only [one_mul, FunLike.coe_smul, Pi.smul_apply] at h; exact h
  have hB_res {α : ℝ} (hα : 0 < α) (x : Lp ℝ 2 m) :
      LinearPMap.resolvent B α x = (ℰ.resolvent (by linarith : 0 < α + 1) x : Lp ℝ 2 m) := by
    rw [S₁.generator_resolvent_eq hα, S₁.resolvent_apply,
      ← (semigroup_resolvent_eq ℰ) (by linarith : 0 < α + 1) x, (semigroup ℰ).resolvent_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [S₁.toStronglyContinuousSemigroup.realOperator_def,
      (semigroup ℰ).toStronglyContinuousSemigroup.realOperator_def,
      S₁.toStronglyContinuousSemigroup_apply, (semigroup ℰ).toStronglyContinuousSemigroup_apply,
      hS₁_apply, Real.coe_toNNReal s (le_of_lt hs), smul_smul, ← Real.exp_add]; congr 2; ring
  have hlim : Tendsto (fun α : ℝ ↦
      NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation B α) e.1)
      atTop (𝓝 (Real.exp (-(t : ℝ)) • (semigroup ℰ) t e.1)) := by
    rw [← hS₁_apply t e.1,
      ← TauCeti.Semigroups.ContractionSemigroup.eq_of_generator_eq
        (TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_generator hB_mdiss hB_dense)]
    exact TauCeti.Semigroups.IsMDissipative.tendsto_yosidaLimitSemigroup hB_mdiss hB_dense t e.1
  refine (isClosed_ae_le_fn (e : E → ℝ)).mem_of_tendsto hlim
    (eventually_atTop.mpr ⟨1, fun α hα ↦ ?_⟩)
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα; have hα1 : 0 < α + 1 := by linarith
  let K : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m := α • LinearPMap.resolvent B α
  have hpow (n : ℕ) : (((K ^ n) e.1 : Lp ℝ 2 m) : E → ℝ) ≤ᵐ[m] (e : E → ℝ) := by
    induction n with
    | zero => exact EventuallyEq.le EventuallyEq.rfl
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hK_step : (K ((K ^ n) e.1) : E → ℝ) ≤ᵐ[m] (K e.1 : E → ℝ) := by
        filter_upwards [(resolvent_mono_ae ℰ) hα1 ih,
          Lp.coeFn_smul α (ℰ.resolvent hα1 ((K ^ n) e.1) : Lp ℝ 2 m),
          Lp.coeFn_smul α (ℰ.resolvent hα1 e.1 : Lp ℝ 2 m)] with x hx hs1 hs2
        simp only [K, FunLike.coe_smul, Pi.smul_apply, hB_res hα0]
        rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hx hα0.le
      exact hK_step.trans (by
        simpa [K, FunLike.coe_smul, hB_res hα0] using
          (equilibriumPotential_resolvent_excessive ℰ) hU hα0)
  rw [exp_yosidaApproximation_eq B (t : ℝ) α]
  exact exp_neg_smul_exp_mem (isClosed_ae_le_fn (e : E → ℝ))
    (he0.mp ((Lp.coeFn_zero ℝ 2 m).mono fun _ hz h0 ↦ by rw [hz]; exact h0))
    (fun ha hb hab hx hy ↦ ae_add_smul_le he0 ha hb hab hx hy)
    (mul_nonneg t.coe_nonneg hα0.le) hpow

/-- **1-Excessive Domination Lemma**: if `u ∈ L²(m)` is dominated by `v ∈ ℰ.domain`
(`u ≤ᵐ v`) and `1`-excessive (`e^{-t} T_t u ≤ᵐ u` for all `t ≥ 0`), then `u ∈ ℰ.domain` and
`ℰ₁(u, u) ≤ ℰ₁(v, v)`. -/
theorem mem_domain_and_innerOne_le_of_oneExcessive (ℰ : SymmetricDirichletForm m)
    {u : Lp ℝ 2 m} {v : ℰ.domain}
    (huv : (u : E → ℝ) ≤ᵐ[m] (v : E → ℝ))
    (hexc : ∀ t : ℝ≥0, ((Real.exp (-(t : ℝ)) • (semigroup ℰ) t u : Lp ℝ 2 m) : E → ℝ) ≤ᵐ[m] u) :
    ∃ hu : u ∈ ℰ.domain, ℰ.innerOne ⟨u, hu⟩ ⟨u, hu⟩ ≤ ℰ.innerOne v v := by
  have hres_le {β : ℝ} (hβ : 0 < β) :
      ((β • (ℰ.resolvent (by linarith : 0 < β + 1) u : Lp ℝ 2 m) : Lp ℝ 2 m) : E → ℝ) ≤ᵐ[m] u := by
    have hβ1 : 0 < β + 1 := by linarith
    have hint := (semigroup ℰ).toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
      (semigroup ℰ).hasGrowthBound (β + 1) (by simpa using hβ1) u
    refine ae_le_of_sub_nonneg (lp_ae_nonneg_of_forall_inner_nonneg fun w hw ↦ ?_)
    rw [inner_sub_left, inner_smul_left, conj_trivial, ← (semigroup_resolvent_eq ℰ) hβ1 u,
      (semigroup ℰ).resolvent_apply, real_inner_comm w (∫ t in Set.Ioi (0 : ℝ), _),
      ← integral_inner hint, ← integral_const_mul]
    have hmono : ∫ t in Set.Ioi (0 : ℝ),
        β * ⟪w, Real.exp (-((β + 1) * t)) • (semigroup ℰ).realOperator t u⟫_ℝ ≤
        ∫ t in Set.Ioi (0 : ℝ), (β * Real.exp (-β * t)) * ⟪w, u⟫_ℝ := by
      refine setIntegral_mono_on
        (IntegrableOn.congr_fun ((hint.inner_const w).const_mul β)
          (fun _ _ ↦ by rw [real_inner_comm]) measurableSet_Ioi)
        (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).const_mul β).mul_const _)
        measurableSet_Ioi fun t ht ↦ ?_
      rw [show β * ⟪w, Real.exp (-((β + 1) * t)) • (semigroup ℰ).realOperator t u⟫_ℝ =
          (β * Real.exp (-β * t)) * ⟪w, Real.exp (-t) • (semigroup ℰ).realOperator t u⟫_ℝ by
        rw [inner_smul_right, inner_smul_right, ← mul_assoc, ← mul_assoc]; congr 1
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hex := hexc t.toNNReal; rw [Real.coe_toNNReal t (le_of_lt ht)] at hex
      have hsub_nn : (0 : E → ℝ) ≤ᵐ[m]
          ((u - Real.exp (-t) • (semigroup ℰ).realOperator t u : Lp ℝ 2 m) : E → ℝ) := by
        rw [(semigroup ℰ).toStronglyContinuousSemigroup.realOperator_def,
          (semigroup ℰ).toStronglyContinuousSemigroup_apply]; exact ae_sub_nonneg_of_le hex
      linarith [lp_inner_nonneg_of_ae_nonneg hw hsub_nn,
        inner_sub_right (𝕜 := ℝ) w u (Real.exp (-t) • (semigroup ℰ).realOperator t u)]
    have hrhs : ∫ t in Set.Ioi (0 : ℝ), (β * Real.exp (-β * t)) * ⟪w, u⟫_ℝ = ⟪u, w⟫_ℝ := by
      rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0,
        real_inner_comm]; field_simp [hβ.ne']; simp
    linarith
  let a : ∀ {β : ℝ}, 0 < β → Lp ℝ 2 m → Lp ℝ 2 m → ℝ := fun {β} _ x y ↦
    β * ⟪x - β • (ℰ.resolvent (by linarith : 0 < β + 1) x : Lp ℝ 2 m), y⟫_ℝ
  have ha_symm {β : ℝ} (hβ : 0 < β) (x y : Lp ℝ 2 m) : a hβ x y = a hβ y x := by
    dsimp [a]; congr 1
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial,
      real_inner_comm x y, ℰ.resolvent_symm (by linarith : 0 < β + 1) x y, real_inner_comm x]
  have ha_self_eq {β : ℝ} (hβ : 0 < β) (x : Lp ℝ 2 m) :
      a hβ x x = β * ‖x - β • (ℰ.resolvent (by linarith : 0 < β + 1) x : Lp ℝ 2 m)‖ ^ 2 +
        ℰ.innerOne (β • ℰ.resolvent (by linarith : 0 < β + 1) x)
          (β • ℰ.resolvent (by linarith : 0 < β + 1) x) := by
    have hβ1 : 0 < β + 1 := by linarith
    let w : ℰ.domain := β • ℰ.resolvent hβ1 x
    have hw_en : ℰ.innerOne w w = β * ⟪x - w.1, w.1⟫_ℝ := by
      have h := ℰ.resolvent_inner_eq hβ1 x w; dsimp only [w] at h ⊢; rw [Submodule.coe_smul] at h
      rw [innerOne_smul_left, innerOne_apply, inner_sub_left, Submodule.coe_smul,
        inner_smul_left, conj_trivial]; nlinarith
    have hsum : ⟪x - w.1, x⟫_ℝ = ‖x - w.1‖ ^ 2 + ⟪x - w.1, w.1⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right]; congr 1; abel
    dsimp only [a]; change β * ⟪x - w.1, x⟫_ℝ = _; rw [hsum, mul_add, hw_en]; rfl
  have ha_v_le {β : ℝ} (hβ : 0 < β) : a hβ v.1 v.1 ≤ ℰ.innerOne v v := by
    have hβ1 : 0 < β + 1 := by linarith
    let w : ℰ.domain := β • ℰ.resolvent hβ1 v.1
    have hw_v : ℰ.innerOne w v = a hβ v.1 v.1 := by
      have h := ℰ.resolvent_inner_eq hβ1 v.1 v
      dsimp only [a, w]; rw [innerOne_smul_left, innerOne_apply, inner_sub_left, inner_smul_left,
        conj_trivial]; nlinarith
    have ha_eq : a hβ v.1 v.1 = β * ‖v.1 - w.1‖ ^ 2 + ℰ.innerOne w w := ha_self_eq hβ v.1
    linarith [ℰ.innerOne_nonneg (v - w), (innerOne_sub_self_eq ℰ) v w,
      mul_nonneg hβ.le (sq_nonneg ‖v.1 - w.1‖)]
  have ha_u_le {β : ℝ} (hβ : 0 < β) : a hβ u u ≤ ℰ.innerOne v v := by
    have hle_uv : a hβ u u ≤ a hβ u v.1 := by
      have hi := lp_inner_nonneg_of_ae_nonneg (ae_sub_nonneg_of_le (hres_le hβ))
        (ae_sub_nonneg_of_le huv)
      rw [inner_sub_right] at hi; exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
    have hdiff_nn : 0 ≤ a hβ (u - v.1) (u - v.1) := by
      rw [ha_self_eq hβ]; exact add_nonneg (mul_nonneg hβ.le (sq_nonneg _)) (ℰ.innerOne_nonneg _)
    have hdiff_eq : a hβ (u - v.1) (u - v.1) = a hβ u u - 2 * a hβ u v.1 + a hβ v.1 v.1 := by
      have hsub : (u - v.1) - β • (ℰ.resolvent (by linarith : 0 < β + 1) (u - v.1) : Lp ℝ 2 m) =
          (u - β • (ℰ.resolvent (by linarith : 0 < β + 1) u : Lp ℝ 2 m)) -
          (v.1 - β • (ℰ.resolvent (by linarith : 0 < β + 1) v.1 : Lp ℝ 2 m)) := by
        rw [map_sub, Submodule.coe_sub, smul_sub]; abel
      dsimp only [a]; rw [hsub, inner_sub_left, inner_sub_right, inner_sub_right,
        mul_left_cancel₀ hβ.ne' (ha_symm hβ u v.1).symm]; ring
    linarith [ha_v_le hβ]
  let seq : ℕ → ℰ.domain := fun n ↦
    ((n : ℝ) + 1) • ℰ.resolvent (by positivity : 0 < ((n : ℝ) + 1) + 1) u
  have hseq_en (n : ℕ) : ℰ.innerOne (seq n) (seq n) ≤ ℰ.innerOne v v := by
    have hβ : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    have heq := ha_self_eq hβ u
    dsimp only [seq]
    linarith [ha_u_le hβ, mul_nonneg hβ.le
      (sq_nonneg ‖u - ((n : ℝ) + 1) • (ℰ.resolvent (by linarith : 0 < ((n : ℝ) + 1) + 1) u :
        Lp ℝ 2 m)‖)]
  have hseq_lim : Tendsto (fun n ↦ (seq n : Lp ℝ 2 m)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun n : ℕ ↦ ℰ.innerOne v v * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ℰ.innerOne v v)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hsq : Tendsto (fun n ↦ ‖(seq n : Lp ℝ 2 m) - u‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hupper
      have hβ : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      rw [norm_sub_rev, ← div_eq_mul_inv, le_div_iff₀ hβ, mul_comm]
      have heq := ha_self_eq hβ u; have h0 := ℰ.innerOne_nonneg (seq n)
      dsimp only [seq] at h0 ⊢; rw [Submodule.coe_smul]; linarith [ha_u_le hβ]
    have h0 := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq
    rw [Real.sqrt_zero] at h0; exact h0.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨hu, -, -, -, hle⟩ :=
    (exists_weak_subseq_of_tendsto_lp (ℰ := ℰ)) (ℰ.innerOne_nonneg v) hseq_lim hseq_en
  exact ⟨hu, hle⟩

end Excessivity

end PaperLib.ProbabilityTheory.SymmetricDirichletForm
