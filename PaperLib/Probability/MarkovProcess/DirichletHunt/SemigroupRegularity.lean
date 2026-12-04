/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generation.LimitSemigroup
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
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
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Semigroup Regularity and Bounded Algebra Property for Dirichlet Forms

Constructs the infinitesimal generator and associated `L²` symmetric sub-Markovian contraction
semigroup of a `ProbabilityTheory.SymmetricDirichletForm`, and develops its `ℰ₁`-regularity,
smoothing bounds, strong `ℰ₁`-continuity, and bounded algebra property under standard Lean axioms.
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

private lemma isClosed_ae_ge_fn (φ : E → ℝ) : IsClosed {f : Lp ℝ 2 m | φ ≤ᵐ[m] (f : E → ℝ)} := by
  rw [← isSeqClosed_iff_isClosed]; intro u g hu hlim
  obtain ⟨σ, -, hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr fun k ↦ hu (σ k), hσ] with x hx hxlim
  exact ge_of_tendsto hxlim (Eventually.of_forall fun k ↦ hx k)

private lemma ae_sub_nonneg_of_le {f g : Lp ℝ 2 m} (h : (f : E → ℝ) ≤ᵐ[m] g) :
    (0 : E → ℝ) ≤ᵐ[m] ((g - f : Lp ℝ 2 m) : E → ℝ) := by
  filter_upwards [h, Lp.coeFn_sub g f] with x hx hs
  change (0 : ℝ) ≤ (g - f) x; rw [hs, Pi.sub_apply]; linarith

private lemma ae_le_of_sub_nonneg {f g : Lp ℝ 2 m}
    (h : (0 : E → ℝ) ≤ᵐ[m] ((g - f : Lp ℝ 2 m) : E → ℝ)) : (f : E → ℝ) ≤ᵐ[m] g := by
  filter_upwards [h, Lp.coeFn_sub g f] with x hx hs
  have h1 : (0 : ℝ) ≤ (g - f) x := hx; rw [hs, Pi.sub_apply] at h1; linarith

private lemma ae_add_smul_nonneg {a b : ℝ} {x y : Lp ℝ 2 m} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : (0 : E → ℝ) ≤ᵐ[m] x) (hy : (0 : E → ℝ) ≤ᵐ[m] y) :
    (0 : E → ℝ) ≤ᵐ[m] ((a • x + b • y : Lp ℝ 2 m) : E → ℝ) := by
  filter_upwards [hx, hy, Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x,
    Lp.coeFn_smul b y] with z h1 h2 hadd hs1 hs2
  change (0 : ℝ) ≤ _; rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]; exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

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

private lemma continuous_energyOne_form (ℰ : SymmetricDirichletForm m) :
    Continuous (fun w : (E1 ℰ) ↦ ℰ.form w.toSub w.toSub) := by
  let toLp := Analysis.DirichletEnergyVec.toLpCLM ℰ.isBeurlingDeny zero_lt_one
  rw [show (fun w : (E1 ℰ) ↦ ℰ.form w.toSub w.toSub) = fun w ↦ ‖w‖ ^ 2 - ‖toLp w‖ ^ 2 by
    ext w; rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, innerOne_apply,
      real_inner_self_eq_norm_sq, Analysis.DirichletEnergyVec.toLpCLM_apply]; ring]
  exact (continuous_norm.pow 2).sub ((continuous_norm.comp toLp.continuous).pow 2)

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

end Helpers

/-! ### Section 1: Generator and `L²` Contraction Semigroup -/

section GeneratorAndSemigroup

private noncomputable def resolventOneMap (ℰ : SymmetricDirichletForm m) :
    Lp ℝ 2 m →ₗ[ℝ] Lp ℝ 2 m :=
  (Submodule.subtype ℰ.domain).comp (ℰ.resolvent zero_lt_one).toLinearMap

private lemma resolventOneMap_injective (ℰ : SymmetricDirichletForm m) :
    Function.Injective (resolventOneMap ℰ) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  have hinner (v : ℰ.domain) : ⟪f, (v : Lp ℝ 2 m)⟫_ℝ = 0 := by
    have h := ℰ.resolvent_inner_eq zero_lt_one f v
    rw [show ℰ.resolvent zero_lt_one f = 0 from Subtype.ext hf, map_zero, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, inner_zero_left, mul_zero, add_zero] at h; exact h.symm
  by_contra hne
  obtain ⟨v, hd, hm⟩ := Metric.dense_iff.mp ℰ.isBeurlingDeny.dense f (‖f‖ / 2)
    (half_pos (norm_pos_iff.mpr hne))
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hd
  have hsq : ‖f‖ ^ 2 = ⟪f, f - v⟫_ℝ := by
    rw [inner_sub_right, hinner ⟨v, hm⟩, sub_zero, real_inner_self_eq_norm_sq]
  nlinarith [hsq.le.trans (real_inner_le_norm f (f - v)), norm_pos_iff.mpr hne]

/-- The infinitesimal generator `A : Lp ℝ 2 m →ₗ.[ℝ] Lp ℝ 2 m` of a symmetric Dirichlet form `ℰ`,
defined on `range(G₁)` by `A (G₁ f) = G₁ f - f`. -/
noncomputable def generator (ℰ : SymmetricDirichletForm m) : Lp ℝ 2 m →ₗ.[ℝ] Lp ℝ 2 m where
  domain := LinearMap.range (resolventOneMap ℰ)
  toFun := Submodule.subtype (LinearMap.range (resolventOneMap ℰ)) -
    (LinearEquiv.ofInjective (resolventOneMap ℰ) (resolventOneMap_injective ℰ)).symm.toLinearMap

/-- Definitional characterization of the domain of `(generator ℰ)`. -/
theorem generator_domain_def (ℰ : SymmetricDirichletForm m) :
    (generator ℰ).domain =
      LinearMap.range ((Submodule.subtype ℰ.domain).comp (ℰ.resolvent zero_lt_one).toLinearMap) :=
  by rfl

/-- Membership of `G₁ f` in the generator domain `(generator ℰ).domain`. -/
theorem resolvent_one_mem_generator_domain (ℰ : SymmetricDirichletForm m) (f : Lp ℝ 2 m) :
    (ℰ.resolvent zero_lt_one f : Lp ℝ 2 m) ∈ (generator ℰ).domain := by
  rw [(generator_domain_def ℰ)]; exact ⟨f, rfl⟩

/-- Evaluation formula for `(generator ℰ)` on `G₁ f`. -/
@[grind =]
theorem generator_apply_resolvent (ℰ : SymmetricDirichletForm m) (f : Lp ℝ 2 m) :
    (generator ℰ) ⟨(ℰ.resolvent zero_lt_one f : Lp ℝ 2 m),
        (resolvent_one_mem_generator_domain ℰ) f⟩ = (ℰ.resolvent zero_lt_one f : Lp ℝ 2 m) - f := by
  change (ℰ.resolvent zero_lt_one f : Lp ℝ 2 m) -
    (LinearEquiv.ofInjective (resolventOneMap ℰ) (resolventOneMap_injective ℰ)).symm
      ((LinearEquiv.ofInjective (resolventOneMap ℰ) (resolventOneMap_injective ℰ)) f) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Evaluation formula for `(generator ℰ)` on an element `u = G₁ f`. -/
theorem generator_apply (ℰ : SymmetricDirichletForm m) (u : (generator ℰ).domain) (f : Lp ℝ 2 m)
    (hf : (ℰ.resolvent zero_lt_one f : Lp ℝ 2 m) = u.1) : (generator ℰ) u = u.1 - f := by
  rw [show u = ⟨(ℰ.resolvent zero_lt_one f : Lp ℝ 2 m), (resolvent_one_mem_generator_domain ℰ) f⟩
    from Subtype.ext hf.symm, generator_apply_resolvent]

/-- The domain of the generator `(generator ℰ)` is contained in the form domain `ℰ.domain`. -/
theorem generator_domain_le (ℰ : SymmetricDirichletForm m) : (generator ℰ).domain ≤ ℰ.domain := by
  rw [(generator_domain_def ℰ)]; rintro _ ⟨f, rfl⟩; exact (ℰ.resolvent zero_lt_one f).2

private lemma resolvent_one_shift_eq (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 m) :
    (ℰ.resolvent zero_lt_one (f + (1 - α) • (ℰ.resolvent hα f : Lp ℝ 2 m)) : Lp ℝ 2 m) =
      (ℰ.resolvent hα f : Lp ℝ 2 m) := by
  have hid := congr_arg Subtype.val (ℰ.resolvent_identity zero_lt_one hα f)
  simp only [Submodule.coe_sub, Submodule.coe_smul] at hid
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
    show (1 - α) • (ℰ.resolvent zero_lt_one (ℰ.resolvent hα f : Lp ℝ 2 m) : Lp ℝ 2 m) =
      -((α - 1) • (ℰ.resolvent zero_lt_one (ℰ.resolvent hα f : Lp ℝ 2 m) : Lp ℝ 2 m)) by
      rw [← neg_smul]; congr 1; ring, ← hid]; abel

private lemma resolvent_mem_generator_domain (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 m) : (ℰ.resolvent hα f : Lp ℝ 2 m) ∈ (generator ℰ).domain := by
  rw [(generator_domain_def ℰ)]
  exact ⟨f + (1 - α) • (ℰ.resolvent hα f : Lp ℝ 2 m), (resolvent_one_shift_eq ℰ) hα f⟩

/-- The generator domain `(generator ℰ).domain` is dense in `Lp ℝ 2 m`. -/
theorem dense_generator_domain (ℰ : SymmetricDirichletForm m) :
    Dense ((generator ℰ).domain : Set (Lp ℝ 2 m)) := by
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp (ℰ.resolvent_strongCont f) ε hε
  let α : ℝ := max B 1; have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hdist := hB α (le_max_left B 1); rw [dite_eq_left hα0] at hdist
  exact ⟨α • (ℰ.resolvent hα0 f : Lp ℝ 2 m), hdist,
    (generator ℰ).domain.smul_mem α ((resolvent_mem_generator_domain ℰ) hα0 f)⟩

/-- Integration-by-parts identity: `ℰ(u, v) = -⟪A u, v⟫_{L²}` for `u ∈ D(A)` and `v ∈ ℰ.domain`. -/
theorem form_eq_neg_inner_generator (ℰ : SymmetricDirichletForm m)
    (u : (generator ℰ).domain) (v : ℰ.domain) :
    ℰ.form ⟨u.1, (generator_domain_le ℰ) u.2⟩ v = -⟪(generator ℰ) u, (v : Lp ℝ 2 m)⟫_ℝ := by
  have ⟨f, hf⟩ : ∃ f : Lp ℝ 2 m, (ℰ.resolvent zero_lt_one f : Lp ℝ 2 m) = u.1 := by
    simpa [(generator_domain_def ℰ)] using u.2
  rw [show (⟨u.1, (generator_domain_le ℰ) u.2⟩ : ℰ.domain) = ℰ.resolvent zero_lt_one f from
      Subtype.ext hf.symm, (generator_apply ℰ) u f hf, ← hf, inner_sub_left, neg_sub]
  linarith [ℰ.resolvent_inner_eq zero_lt_one f v]

/-- The generator `(generator ℰ)` is m-dissipative on `Lp ℝ 2 m`. -/
theorem isMDissipative_generator (ℰ : SymmetricDirichletForm m) :
    TauCeti.Semigroups.IsMDissipative (generator ℰ) := by
  have hdiss : TauCeti.Semigroups.IsDissipative (generator ℰ) := by
    rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]; intro u
    linarith [(form_eq_neg_inner_generator ℰ) u ⟨u.1, (generator_domain_le ℰ) u.2⟩,
      ℰ.isBeurlingDeny.nonneg ⟨u.1, (generator_domain_le ℰ) u.2⟩]
  refine hdiss.isMDissipative zero_lt_one fun f ↦
    ⟨⟨(ℰ.resolvent zero_lt_one f : Lp ℝ 2 m), (resolvent_one_mem_generator_domain ℰ) f⟩, ?_⟩
  simp only [one_smul, generator_apply_resolvent, sub_sub_cancel]

private lemma isResolventAt_generator (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α) :
    LinearPMap.IsResolventAt (generator ℰ) α ((Submodule.subtypeL ℰ.domain).comp (ℰ.resolvent hα))
  where
  mem_domain f := (resolvent_mem_generator_domain ℰ) hα f
  smul_sub_apply f := by
    have hgen := (generator_apply ℰ)
      ⟨(ℰ.resolvent hα f : Lp ℝ 2 m), (resolvent_mem_generator_domain ℰ) hα f⟩
      (f + (1 - α) • (ℰ.resolvent hα f : Lp ℝ 2 m)) ((resolvent_one_shift_eq ℰ) hα f)
    change α • (ℰ.resolvent hα f : Lp ℝ 2 m) -
      (generator ℰ) ⟨(ℰ.resolvent hα f : Lp ℝ 2 m), (resolvent_mem_generator_domain ℰ) hα f⟩ = f
    rw [hgen, sub_smul, one_smul]; abel
  apply_smul_sub x := by
    have heq : Analysis.dirichletResolvent ℰ.isBeurlingDeny hα
        (α • (x : Lp ℝ 2 m) - (generator ℰ) x) = ⟨⟨x.1, (generator_domain_le ℰ) x.2⟩⟩ :=
      (Analysis.eq_dirichletResolvent_of_inner_eq ℰ.isBeurlingDeny hα fun v ↦ by
        rw [(form_eq_neg_inner_generator ℰ) x v, inner_sub_left, inner_smul_left, conj_trivial]
        ring).symm
    have h := congr_arg (fun w : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny hα ↦
      (w.toSub : Lp ℝ 2 m)) heq
    change (ℰ.resolvent hα (α • (x : Lp ℝ 2 m) - (generator ℰ) x) : Lp ℝ 2 m) = x.1
    rw [ℰ.resolvent_apply]; exact h

private lemma linearPMap_resolvent_generator_apply (ℰ : SymmetricDirichletForm m)
    {α : ℝ} (hα : 0 < α) (f : Lp ℝ 2 m) :
    LinearPMap.resolvent (generator ℰ) α f = (ℰ.resolvent hα f : Lp ℝ 2 m) := by
  rw [LinearPMap.resolvent_eq_of_isResolventAt ((isResolventAt_generator ℰ) hα)]; rfl

/-- The `L²` contraction semigroup associated with `ℰ`, constructed via the Hille–Yosida /
Lumer–Phillips Yosida limit semigroup of `(generator ℰ)`. -/
noncomputable def semigroup (ℰ : SymmetricDirichletForm m) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 m) :=
  TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup
    (isMDissipative_generator ℰ) (dense_generator_domain ℰ)

/-- Definitional unfolding of `SymmetricDirichletForm.semigroup`. -/
theorem semigroup_def (ℰ : SymmetricDirichletForm m) :
    (semigroup ℰ) = TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup
      (isMDissipative_generator ℰ) (dense_generator_domain ℰ) := by rfl

/-- Pointwise evaluation formula for `SymmetricDirichletForm.semigroup`. -/
theorem semigroup_apply (ℰ : SymmetricDirichletForm m) (t : ℝ≥0) (f : Lp ℝ 2 m) :
    (semigroup ℰ) t f = TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup
      (isMDissipative_generator ℰ) (dense_generator_domain ℰ) t f := by rfl

/-- The infinitesimal generator of `(semigroup ℰ)` equals `(generator ℰ)`. -/
theorem semigroup_generator (ℰ : SymmetricDirichletForm m) :
    (semigroup ℰ).toStronglyContinuousSemigroup.generator = (generator ℰ) :=
  TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_generator
    (isMDissipative_generator ℰ) (dense_generator_domain ℰ)

/-- The Laplace-transform resolvent of `(semigroup ℰ)` coincides with `ℰ.resolvent`. -/
theorem semigroup_resolvent_eq (ℰ : SymmetricDirichletForm m) {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 m) : (semigroup ℰ).resolvent α hα f = (ℰ.resolvent hα f : Lp ℝ 2 m) := by
  rw [← (semigroup ℰ).generator_resolvent_eq hα, (semigroup_generator ℰ),
    (linearPMap_resolvent_generator_apply ℰ) hα f]

private lemma tendsto_yosida (ℰ : SymmetricDirichletForm m) (t : ℝ≥0) (f : Lp ℝ 2 m) :
    Tendsto (fun lam : ℝ ↦
        NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation (generator ℰ) lam) f)
      atTop (𝓝 ((semigroup ℰ) t f)) :=
  TauCeti.Semigroups.IsMDissipative.tendsto_yosidaLimitSemigroup
    (isMDissipative_generator ℰ) (dense_generator_domain ℰ) t f

private lemma exp_yosidaApproximation_eq (A : Lp ℝ 2 m →ₗ.[ℝ] Lp ℝ 2 m) (t lam : ℝ) :
    NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) =
      Real.exp (-(t * lam)) • NormedSpace.exp ((t * lam) • (lam • LinearPMap.resolvent A lam)) := by
  rw [TauCeti.Semigroups.exp_yosidaApproximation, NormedSpace.exp_real_smul_one,
    smul_mul_assoc, one_mul, smul_smul, show (t * lam) * lam = t * lam ^ 2 by ring]

/-- Symmetry of the associated `L²` semigroup: `⟪T_t f, g⟫ = ⟪f, T_t g⟫`. -/
theorem semigroup_symm (ℰ : SymmetricDirichletForm m) (t : ℝ≥0) (f g : Lp ℝ 2 m) :
    ⟪(semigroup ℰ) t f, g⟫_ℝ = ⟪f, (semigroup ℰ) t g⟫_ℝ := by
  have h1 : Tendsto (fun lam : ℝ ↦
      ⟪NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation (generator ℰ) lam) f, g⟫_ℝ)
      atTop (𝓝 ⟪(semigroup ℰ) t f, g⟫_ℝ) :=
    (Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := g))).continuousAt.tendsto.comp
      ((tendsto_yosida ℰ) t f)
  have h2 : Tendsto (fun lam : ℝ ↦
      ⟪f, NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation (generator ℰ) lam) g⟫_ℝ)
      atTop (𝓝 ⟪f, (semigroup ℰ) t g⟫_ℝ) :=
    (Continuous.inner (𝕜 := ℝ) (continuous_const (y := f)) continuous_id).continuousAt.tendsto.comp
      ((tendsto_yosida ℰ) t g)
  refine tendsto_nhds_unique h1 (h2.congr' (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩))
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  let T : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m :=
    ((t : ℝ) * lam) • (lam • LinearPMap.resolvent (generator ℰ) lam)
  have hT_symm (x y : Lp ℝ 2 m) : ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
    simp only [T, FunLike.coe_smul, Pi.smul_apply, (linearPMap_resolvent_generator_apply ℰ) hlam0,
      inner_smul_left, inner_smul_right, conj_trivial, ℰ.resolvent_symm hlam0 x y]
  have hpow_symm (n : ℕ) (x y : Lp ℝ 2 m) : ⟪(T ^ n) x, y⟫_ℝ = ⟪x, (T ^ n) y⟫_ℝ := by
    induction n generalizing x y with
    | zero => simp
    | succ n ih =>
      conv_lhs => rw [pow_succ']
      conv_rhs => rw [pow_succ]
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hT_symm, ih]
  have hexp_symm : ⟪NormedSpace.exp T f, g⟫_ℝ = ⟪f, NormedSpace.exp T g⟫_ℝ :=
    tendsto_nhds_unique
      ((Continuous.inner (𝕜 := ℝ) continuous_id
        (continuous_const (y := g))).continuousAt.tendsto.comp (exp_smul_apply_tendsto T f))
      (((Continuous.inner (𝕜 := ℝ) (continuous_const (y := f))
        continuous_id).continuousAt.tendsto.comp (exp_smul_apply_tendsto T g)).congr fun N ↦ by
        simp only [Function.comp_def, id_eq, sum_inner, inner_sum, inner_smul_left,
          inner_smul_right, conj_trivial, hpow_symm])
  dsimp only; rw [exp_yosidaApproximation_eq (generator ℰ) (t : ℝ) lam]
  simp only [FunLike.coe_smul, Pi.smul_apply, inner_smul_left, inner_smul_right, conj_trivial]
  exact congr_arg (Real.exp (-((t : ℝ) * lam)) * ·) hexp_symm.symm

/-- Sub-Markovianity of the semigroup: `0 ≤ᵐ f ≤ᵐ M` implies `0 ≤ᵐ T_t f ≤ᵐ M` for `M ≥ 0`. -/
theorem semigroup_subMarkov (ℰ : SymmetricDirichletForm m) (t : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    {f : Lp ℝ 2 m} (hf0 : (0 : E → ℝ) ≤ᵐ[m] f) (hfM : (f : E → ℝ) ≤ᵐ[m] fun _ ↦ M) :
    (0 : E → ℝ) ≤ᵐ[m] ((semigroup ℰ) t f : E → ℝ) ∧
      ((semigroup ℰ) t f : E → ℝ) ≤ᵐ[m] fun _ ↦ M := by
  rcases hM.eq_or_lt with rfl | hMpos
  · have hf_zero : f = 0 := Lp.ext (by
      filter_upwards [hf0, hfM,
        Lp.coeFn_zero ℝ 2 m] with x h0 h1 hz; rw [hz]; exact le_antisymm h1 h0)
    rw [hf_zero, map_zero]
    exact ⟨(Lp.coeFn_zero ℝ 2 m).mono fun _ h ↦ by change (0 : ℝ) ≤ _; rw [h]; rfl,
      (Lp.coeFn_zero ℝ 2 m).mono fun _ h ↦ by change _ ≤ (0 : ℝ); rw [h]; rfl⟩
  · let g : Lp ℝ 2 m := M⁻¹ • f
    have hg0 : (0 : E → ℝ) ≤ᵐ[m] g := by
      filter_upwards [hf0, Lp.coeFn_smul M⁻¹ f] with x hx hsm
      change (0 : ℝ) ≤ (M⁻¹ • f) x; rw [hsm, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hMpos.le) hx
    have hg1 : (g : E → ℝ) ≤ᵐ[m] (1 : E → ℝ) := by
      filter_upwards [hfM, Lp.coeFn_smul M⁻¹ f] with x hx hsm
      change (M⁻¹ • f) x ≤ 1; rw [hsm, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
      exact (div_le_one hMpos).mpr hx
    have hTg : (0 : E → ℝ) ≤ᵐ[m] ((semigroup ℰ) t g : E → ℝ) ∧
        ((semigroup ℰ) t g : E → ℝ) ≤ᵐ[m] (1 : E → ℝ) := by
      refine ((isClosed_ae_ge_fn (0 : E → ℝ)).inter (isClosed_ae_le_fn (1 : E → ℝ))).mem_of_tendsto
        ((tendsto_yosida ℰ) t g) (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩)
      have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
      let K : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m := lam • LinearPMap.resolvent (generator ℰ) lam
      have hpow (n : ℕ) : (0 : E → ℝ) ≤ᵐ[m] (((K ^ n) g : Lp ℝ 2 m) : E → ℝ) ∧
          (((K ^ n) g : Lp ℝ 2 m) : E → ℝ) ≤ᵐ[m] (1 : E → ℝ) := by
        induction n with
        | zero => simpa using And.intro hg0 hg1
        | succ n ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          simpa [K, FunLike.coe_smul, (linearPMap_resolvent_generator_apply ℰ) hlam0] using
            ℰ.resolvent_isMarkovian hlam0 ih.1 ih.2
      rw [exp_yosidaApproximation_eq (generator ℰ) (t : ℝ) lam]
      exact exp_neg_smul_exp_mem
        ((isClosed_ae_ge_fn (0 : E → ℝ)).inter (isClosed_ae_le_fn (1 : E → ℝ)))
        ⟨(Lp.coeFn_zero ℝ 2 m).mono fun _ h ↦ by change (0 : ℝ) ≤ _; rw [h]; rfl,
          (Lp.coeFn_zero ℝ 2 m).mono fun _ h ↦ by change _ ≤ (1 : ℝ); rw [h]; norm_num⟩
        (fun ha hb hab hx hy ↦ ⟨ae_add_smul_nonneg ha hb hx.1 hy.1,
          ae_add_smul_le (ae_of_all _ fun _ ↦ zero_le_one) ha hb hab hx.2 hy.2⟩)
        (mul_nonneg t.coe_nonneg hlam0.le) hpow
    rw [show (semigroup ℰ) t f = M • (semigroup ℰ) t g by
      rw [← map_smul, smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]]
    exact ⟨by filter_upwards [hTg.1, Lp.coeFn_smul M ((semigroup ℰ) t g)] with x hx hsm
              change (0 : ℝ) ≤ (M • (semigroup ℰ) t g) x; rw [hsm, Pi.smul_apply, smul_eq_mul]
              exact mul_nonneg hMpos.le hx,
      by filter_upwards [hTg.2, Lp.coeFn_smul M ((semigroup ℰ) t g)] with x hx hsm
         rw [hsm, Pi.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_right hMpos.le hx⟩

/-- Positivity preservation of the semigroup: `0 ≤ᵐ f` implies `0 ≤ᵐ T_t f`. -/
theorem semigroup_nonneg (ℰ : SymmetricDirichletForm m) (t : ℝ≥0) {f : Lp ℝ 2 m}
    (hf0 : (0 : E → ℝ) ≤ᵐ[m] f) : (0 : E → ℝ) ≤ᵐ[m] ((semigroup ℰ) t f : E → ℝ) := by
  refine (isClosed_ae_ge_fn (0 : E → ℝ)).mem_of_tendsto ((tendsto_yosida ℰ) t f)
    (eventually_atTop.mpr ⟨1, fun lam hlam ↦ ?_⟩)
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  let K : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m := lam • LinearPMap.resolvent (generator ℰ) lam
  have hpow (n : ℕ) : (0 : E → ℝ) ≤ᵐ[m] (((K ^ n) f : Lp ℝ 2 m) : E → ℝ) := by
    induction n with
    | zero => simpa using hf0
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have h0le : ((0 : Lp ℝ 2 m) : E → ℝ) ≤ᵐ[m] ((K ^ n) f : Lp ℝ 2 m) :=
        (Lp.coeFn_zero ℝ 2 m).trans_le ih
      have hres := (resolvent_mono_ae ℰ) hlam0 h0le
      rw [map_zero, ZeroMemClass.coe_zero] at hres
      filter_upwards [hres, Lp.coeFn_zero ℝ 2 m,
        Lp.coeFn_smul lam (ℰ.resolvent hlam0 ((K ^ n) f) : Lp ℝ 2 m)] with x hx hz hsm
      change (0 : ℝ) ≤ (K ((K ^ n) f) : Lp ℝ 2 m) x
      simp only [K, FunLike.coe_smul, Pi.smul_apply, (linearPMap_resolvent_generator_apply ℰ) hlam0]
      rw [hsm, Pi.smul_apply, smul_eq_mul]
      have hx' : (0 : ℝ) ≤ (ℰ.resolvent hlam0 ((K ^ n) f) : E → ℝ) x := by rwa [hz] at hx
      exact mul_nonneg hlam0.le hx'
  rw [exp_yosidaApproximation_eq (generator ℰ) (t : ℝ) lam]
  exact exp_neg_smul_exp_mem (isClosed_ae_ge_fn (0 : E → ℝ))
    ((Lp.coeFn_zero ℝ 2 m).mono fun _ h ↦ by change (0 : ℝ) ≤ _; rw [h]; rfl)
    (fun ha hb _ hx hy ↦ ae_add_smul_nonneg ha hb hx hy) (mul_nonneg t.coe_nonneg hlam0.le) hpow

/-- Monotonicity of the semigroup: `f ≤ᵐ g` implies `T_t f ≤ᵐ T_t g`. -/
theorem semigroup_mono (ℰ : SymmetricDirichletForm m) (t : ℝ≥0) {f g : Lp ℝ 2 m}
    (hfg : (f : E → ℝ) ≤ᵐ[m] g) :
    ((semigroup ℰ) t f : E → ℝ) ≤ᵐ[m] ((semigroup ℰ) t g : E → ℝ) := by
  have hT := (semigroup_nonneg ℰ) t (ae_sub_nonneg_of_le hfg); rw [map_sub] at hT
  exact ae_le_of_sub_nonneg hT

end GeneratorAndSemigroup

/-! ### Section 2: Smoothing and `ℰ₁`-Regularity -/

section SmoothingAndRegularity

/-- Energy contraction of the scaled resolvent `λ G_λ` on `ℰ.domain`. -/
theorem form_smul_resolvent_le (ℰ : SymmetricDirichletForm m) {lam : ℝ} (hlam : 0 < lam)
    (u : ℰ.domain) :
    ℰ.form (lam • ℰ.resolvent hlam (u : Lp ℝ 2 m)) (lam • ℰ.resolvent hlam (u : Lp ℝ 2 m)) ≤
      ℰ.form u u := by
  have h1 := Analysis.dirichletApproxForm_self_eq ℰ.isBeurlingDeny hlam (u : Lp ℝ 2 m)
  have h2 := Analysis.dirichletApproxForm_le_energy ℰ.isBeurlingDeny hlam u
  rw [ℰ.resolvent_apply]; nlinarith [sq_nonneg ‖(u : Lp ℝ 2 m) -
    lam • ((Analysis.dirichletResolvent ℰ.isBeurlingDeny hlam (u : Lp ℝ 2 m)).toSub : Lp ℝ 2 m)‖]

/-- `ℰ₁`-contraction of the scaled resolvent `λ G_λ` on `ℰ.domain`. -/
theorem innerOne_smul_resolvent_le (ℰ : SymmetricDirichletForm m) {lam : ℝ} (hlam : 0 < lam)
    (u : ℰ.domain) :
    ℰ.innerOne (lam • ℰ.resolvent hlam (u : Lp ℝ 2 m)) (lam • ℰ.resolvent hlam (u : Lp ℝ 2 m)) ≤
      ℰ.innerOne u u := by
  have hlp : ‖((lam • ℰ.resolvent hlam (u : Lp ℝ 2 m) : ℰ.domain) : Lp ℝ 2 m)‖ ≤
      ‖(u : Lp ℝ 2 m)‖ := by
    rw [Submodule.coe_smul, norm_smul, Real.norm_of_nonneg hlam.le]
    exact ℰ.norm_resolvent_le hlam (u : Lp ℝ 2 m)
  rw [innerOne_apply, innerOne_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact add_le_add ((form_smul_resolvent_le ℰ) hlam u) (pow_le_pow_left₀ (norm_nonneg _) hlp 2)

private noncomputable def energyResolventOp (ℰ : SymmetricDirichletForm m) {lam : ℝ}
    (hlam : 0 < lam) : (E1 ℰ) →L[ℝ] (E1 ℰ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨lam • ℰ.resolvent hlam (w.toSub : Lp ℝ 2 m)⟩
      map_add' := fun x y ↦ by
        ext1; change lam • ℰ.resolvent hlam ((x.toSub : Lp ℝ 2 m) + (y.toSub : Lp ℝ 2 m)) = _
        rw [map_add, smul_add]; rfl
      map_smul' := fun c x ↦ by
        ext1; change lam • ℰ.resolvent hlam (c • (x.toSub : Lp ℝ 2 m)) = _
        rw [map_smul, smul_comm]; rfl }
    1 fun w ↦ by
      rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine le_of_sq_le_nonneg (norm_nonneg w) ?_
      rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, ← ℰ.innerOne_self_eq_energyOneVec_norm_sq]
      exact (innerOne_smul_resolvent_le ℰ) hlam w.toSub

private lemma semigroup_mem_domain_and_form_le (ℰ : SymmetricDirichletForm m) (t : ℝ≥0)
    (u : ℰ.domain) :
    ∃ hmem : (semigroup ℰ) t (u : Lp ℝ 2 m) ∈ ℰ.domain,
      ℰ.form ⟨(semigroup ℰ) t (u : Lp ℝ 2 m), hmem⟩ ⟨(semigroup ℰ) t (u : Lp ℝ 2 m), hmem⟩ ≤
        ℰ.form u u := by
  let toLp := Analysis.DirichletEnergyVec.toLpCLM ℰ.isBeurlingDeny zero_lt_one
  let seq : ℕ → (E1 ℰ) := fun n ↦
    let c : ℝ := (t : ℝ) * ((n : ℝ) + 1)
    let K₁ : Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one →L[ℝ]
        Analysis.DirichletEnergyVec ℰ.isBeurlingDeny zero_lt_one :=
      (energyResolventOp ℰ) (Nat.cast_add_one_pos n)
    (Real.exp (-c) • NormedSpace.exp (c • K₁)) ⟨u⟩
  have hseq_lp (n : ℕ) : ((seq n).toSub : Lp ℝ 2 m) =
      NormedSpace.exp
        ((t : ℝ) • LinearPMap.yosidaApproximation (generator ℰ) ((n : ℝ) + 1)) u.1 := by
    let lam : ℝ := (n : ℝ) + 1; have hlam : 0 < lam := Nat.cast_add_one_pos n
    let c : ℝ := (t : ℝ) * lam; let K₁ := (energyResolventOp ℰ) hlam
    let K : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m := lam • LinearPMap.resolvent (generator ℰ) lam
    have hpow (k : ℕ) (w : (E1 ℰ)) : toLp (((c • K₁) ^ k) w) = ((c • K) ^ k) (toLp w) := by
      induction k generalizing w with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
          FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, map_smul, ← ih]
        congr 1; rw [Analysis.DirichletEnergyVec.toLpCLM_apply,
          Analysis.DirichletEnergyVec.toLpCLM_apply]
        change ((lam • ℰ.resolvent hlam _ : ℰ.domain) : Lp ℝ 2 m) = _
        rw [Submodule.coe_smul]; simp [K, (linearPMap_resolvent_generator_apply ℰ) hlam]
    have h1 : Tendsto (fun N : ℕ ↦
        Real.exp (-c) • ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • ((c • K) ^ k) u.1) atTop
        (𝓝 (toLp (seq n))) :=
      ((toLp.continuous.tendsto (seq n)).comp
        ((exp_smul_apply_tendsto (c • K₁) (⟨u⟩ : (E1 ℰ))).const_smul (Real.exp (-c)))).congr
        fun N ↦ by
          simp only [Function.comp_def, map_smul, map_sum, hpow, toLp,
            Analysis.DirichletEnergyVec.toLpCLM_apply]
    have h2 : Tendsto (fun N : ℕ ↦
        Real.exp (-c) • ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • ((c • K) ^ k) u.1) atTop
        (𝓝 (NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation (generator ℰ) lam) u.1)) := by
      rw [exp_yosidaApproximation_eq (generator ℰ) (t : ℝ) lam]
      exact (exp_smul_apply_tendsto (c • K) u.1).const_smul (Real.exp (-c))
    simpa [toLp, Analysis.DirichletEnergyVec.toLpCLM_apply] using tendsto_nhds_unique h1 h2
  have hseq_form (n : ℕ) : ℰ.form (seq n).toSub (seq n).toSub ≤ ℰ.form u u := by
    let lam : ℝ := (n : ℝ) + 1; have hlam : 0 < lam := Nat.cast_add_one_pos n
    let K₁ := (energyResolventOp ℰ) hlam
    have hpow_form (k : ℕ) : ℰ.form ((K₁ ^ k) ⟨u⟩).toSub ((K₁ ^ k) ⟨u⟩).toSub ≤ ℰ.form u u := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        exact ((form_smul_resolvent_le ℰ) hlam ((K₁ ^ k) ⟨u⟩).toSub).trans ih
    refine exp_neg_smul_exp_mem (isClosed_le (continuous_energyOne_form ℰ) continuous_const)
      (by simp [ℰ.isBeurlingDeny.nonneg u])
      (fun {a b x y} ha hb hab hx hy ↦ ?_) (mul_nonneg t.coe_nonneg hlam.le) hpow_form
    change ℰ.form (a • x.toSub + b • y.toSub) (a • x.toSub + b • y.toSub) ≤ ℰ.form u u
    have h0 := ℰ.isBeurlingDeny.nonneg (x.toSub - y.toSub)
    simp only [map_sub, LinearMap.sub_apply, ℰ.isBeurlingDeny.symm y.toSub x.toSub] at h0
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ℰ.isBeurlingDeny.symm y.toSub x.toSub]
    have hx' : ℰ.form x.toSub x.toSub ≤ ℰ.form u u := hx
    have hy' : ℰ.form y.toSub y.toSub ≤ ℰ.form u u := hy
    have hxy : ℰ.form x.toSub y.toSub ≤ ℰ.form u u := by linarith
    nlinarith [ℰ.isBeurlingDeny.nonneg u,
      mul_le_mul_of_nonneg_left hx' (sq_nonneg a),
      mul_le_mul_of_nonneg_left hy' (sq_nonneg b),
      mul_le_mul_of_nonneg_left hxy (mul_nonneg (mul_nonneg zero_le_two ha) hb),
      show (a + b) ^ 2 ≤ 1 by nlinarith]
  have hseq_en (n : ℕ) : ℰ.innerOne (seq n).toSub (seq n).toSub ≤ ℰ.innerOne u u := by
    simp only [innerOne_apply, real_inner_self_eq_norm_sq]
    have hlam : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    have hlp : ‖((seq n).toSub : Lp ℝ 2 m)‖ ≤ ‖u.1‖ := by
      rw [hseq_lp n]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (TauCeti.Semigroups.norm_exp_smul_yosidaApproximation_le_one
          ((isMDissipative_generator ℰ).mul_norm_resolvent_le_one hlam) hlam t.coe_nonneg))
    exact add_le_add (hseq_form n) (pow_le_pow_left₀ (norm_nonneg _) hlp 2)
  have hlim_lp : Tendsto (fun n : ℕ ↦ ((seq n).toSub : Lp ℝ 2 m)) atTop (𝓝 ((semigroup ℰ) t u.1))
    := by
    simp_rw [hseq_lp]
    exact ((tendsto_yosida ℰ) t u.1).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨hmem, σ, hσ, hw_lim, _⟩ :=
    (exists_weak_subseq_of_tendsto_lp (ℰ := ℰ)) (ℰ.innerOne_nonneg u) hlim_lp hseq_en
  refine ⟨hmem, ?_⟩
  let w₀ : (E1 ℰ) := ⟨⟨(semigroup ℰ) t u.1, hmem⟩⟩
  have hw_in : Tendsto (fun k ↦ ⟪w₀, seq (σ k)⟫_ℝ) atTop (𝓝 (‖w₀‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim)
      (InnerProductSpace.toDual ℝ (E1 ℰ) w₀)
  have hlim1 : Tendsto (fun k ↦ 2 * ⟪w₀, seq (σ k)⟫_ℝ - ‖w₀‖ ^ 2) atTop (𝓝 (‖w₀‖ ^ 2)) := by
    have h := (hw_in.const_mul 2).sub_const (‖w₀‖ ^ 2)
    rwa [show 2 * ‖w₀‖ ^ 2 - ‖w₀‖ ^ 2 = ‖w₀‖ ^ 2 by ring] at h
  have hlim2 : Tendsto (fun k ↦ ℰ.form u u + ‖((seq (σ k)).toSub : Lp ℝ 2 m)‖ ^ 2) atTop
      (𝓝 (ℰ.form u u + ‖(semigroup ℰ) t u.1‖ ^ 2)) :=
    tendsto_const_nhds.add
      ((continuous_norm.pow 2).continuousAt.tendsto.comp (hlim_lp.comp hσ.tendsto_atTop))
  have hle : ‖w₀‖ ^ 2 ≤ ℰ.form u u + ‖(semigroup ℰ) t u.1‖ ^ 2 :=
    le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun k ↦ by
      have h0 : 0 ≤ ‖w₀ - seq (σ k)‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real] at h0
      have hwk : ‖seq (σ k)‖ ^ 2 ≤ ℰ.form u u + ‖((seq (σ k)).toSub : Lp ℝ 2 m)‖ ^ 2 := by
        rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, innerOne_apply, real_inner_self_eq_norm_sq]
        exact add_le_add (hseq_form (σ k)) le_rfl
      linarith)
  rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, innerOne_apply, real_inner_self_eq_norm_sq] at hle
  linarith

/-- Invariance of `ℰ.domain` under the semigroup: `u ∈ ℰ.domain → T_t u ∈ ℰ.domain`. -/
theorem semigroup_mem_domain (ℰ : SymmetricDirichletForm m) (t : ℝ≥0) (u : ℰ.domain) :
    (semigroup ℰ) t (u : Lp ℝ 2 m) ∈ ℰ.domain := ((semigroup_mem_domain_and_form_le ℰ) t u).1

/-- Semigroup contraction in Dirichlet energy: `ℰ(T_t u, T_t u) ≤ ℰ(u, u)`. -/
theorem form_semigroup_le (ℰ : SymmetricDirichletForm m) (t : ℝ≥0) (u : ℰ.domain) :
    ℰ.form ⟨(semigroup ℰ) t u, (semigroup_mem_domain ℰ) t u⟩
      ⟨(semigroup ℰ) t u, (semigroup_mem_domain ℰ) t u⟩ ≤ ℰ.form u u :=
  ((semigroup_mem_domain_and_form_le ℰ) t u).2

/-- Semigroup contraction in `1`-energy: `ℰ₁(T_t u, T_t u) ≤ ℰ₁(u, u)`. -/
theorem innerOne_semigroup_le (ℰ : SymmetricDirichletForm m) (t : ℝ≥0) (u : ℰ.domain) :
    ℰ.innerOne ⟨(semigroup ℰ) t u, (semigroup_mem_domain ℰ) t u⟩
      ⟨(semigroup ℰ) t u, (semigroup_mem_domain ℰ) t u⟩ ≤ ℰ.innerOne u u := by
  simp only [innerOne_apply, real_inner_self_eq_norm_sq]
  have hlp : ‖(semigroup ℰ) t u.1‖ ≤ ‖u.1‖ :=
    (((semigroup ℰ) t).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((semigroup ℰ).contracting t))
  exact add_le_add ((form_semigroup_le ℰ) t u) (pow_le_pow_left₀ (norm_nonneg _) hlp 2)

private lemma mem_semigroup_domain_iff (ℰ : SymmetricDirichletForm m) (x : Lp ℝ 2 m) :
    x ∈ (semigroup ℰ).toStronglyContinuousSemigroup.domain ↔ x ∈ (generator ℰ).domain := by
  rw [← (semigroup ℰ).toStronglyContinuousSemigroup.generator_domain, (semigroup_generator ℰ)]

private lemma semigroup_generator_apply (ℰ : SymmetricDirichletForm m)
    (x : Lp ℝ 2 m) (hxS : x ∈ (semigroup ℰ).toStronglyContinuousSemigroup.generator.domain)
    (hxG : x ∈ (generator ℰ).domain) :
    (semigroup ℰ).toStronglyContinuousSemigroup.generator ⟨x, hxS⟩ = (generator ℰ) ⟨x, hxG⟩ := by
  have h := (semigroup_generator ℰ)
  generalize (semigroup ℰ).toStronglyContinuousSemigroup.generator = A at h hxS ⊢; subst h; rfl

private lemma form_semigroup_le_div_of_mem_generator_domain (ℰ : SymmetricDirichletForm m)
    {t : ℝ≥0} (ht : 0 < t) (f : (generator ℰ).domain) :
    ℰ.form ⟨(semigroup ℰ) t f.1, (semigroup_mem_domain ℰ) t ⟨f.1, (generator_domain_le ℰ) f.2⟩⟩
      ⟨(semigroup ℰ) t f.1, (semigroup_mem_domain ℰ) t ⟨f.1, (generator_domain_le ℰ) f.2⟩⟩ ≤
      ‖f.1‖ ^ 2 / (2 * (t : ℝ)) := by
  let S := (semigroup ℰ).toStronglyContinuousSemigroup
  have hfS : f.1 ∈ S.domain := ((mem_semigroup_domain_iff ℰ) f.1).mpr f.2
  let u_s : ℝ → ℰ.domain := fun s ↦ ⟨S.realOperator s f.1,
    (generator_domain_le ℰ) (((mem_semigroup_domain_iff ℰ) _).mp (S.realOperator_mem_domain hfS))⟩
  let c : ℝ :=
    ℰ.form ⟨(semigroup ℰ) t f.1, (semigroup_mem_domain ℰ) t ⟨f.1, (generator_domain_le ℰ) f.2⟩⟩
      ⟨(semigroup ℰ) t f.1, (semigroup_mem_domain ℰ) t ⟨f.1, (generator_domain_le ℰ) f.2⟩⟩
  let g : ℝ → ℝ := fun s ↦ ‖S.realOperator s f.1‖ ^ 2 + 2 * c * s
  have hderiv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (t : ℝ)) :
      HasDerivWithinAt g (-2 * ℰ.form (u_s s) (u_s s) + 2 * c) (Set.Ici 0) s := by
    have hsfS := S.realOperator_mem_domain (s := s) hfS
    have hsf := ((mem_semigroup_domain_iff ℰ) _).mp hsfS
    have horb := S.realOperator_hasDerivWithinAt_Ici ⟨f.1, hfS⟩ hs.1
    have hval : ⟪S.generator ⟨S.realOperator s f.1, by rw [S.generator_domain]; exact hsfS⟩,
        S.realOperator s f.1⟫_ℝ = -ℰ.form (u_s s) (u_s s) := by
      rw [(semigroup_generator_apply ℰ) _ _ hsf]
      linarith [(form_eq_neg_inner_generator ℰ) ⟨S.realOperator s f.1, hsf⟩ (u_s s)]
    have hns : HasDerivWithinAt (fun r : ℝ ↦ ‖S.realOperator r f.1‖ ^ 2)
        (-2 * ℰ.form (u_s s) (u_s s)) (Set.Ici 0) s := by
      convert horb.inner ℝ horb using 1
      · ext r; exact (real_inner_self_eq_norm_sq _).symm
      · rw [real_inner_comm (S.generator _) (S.realOperator s _), hval]; ring
    exact hns.add (by simpa using (hasDerivWithinAt_id s (Set.Ici 0)).const_mul (2 * c))
  have hanti : AntitoneOn g (Set.Icc 0 (t : ℝ)) := antitoneOn_of_deriv_nonpos (convex_Icc 0 (t : ℝ))
    (((continuous_norm.comp (S.continuous_realOperator_apply f.1)).pow 2).continuousOn.add
      (continuous_const.mul continuous_id).continuousOn)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact ((hderiv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
        (Ici_mem_nhds hs.1)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [((hderiv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Ici_mem_nhds hs.1)).deriv]
      have hts : (0 : ℝ) ≤ (t : ℝ) - s := by linarith [hs.2]
      let ts : ℝ≥0 := ⟨(t : ℝ) - s, hts⟩
      have hcomp : (semigroup ℰ) ts (u_s s : Lp ℝ 2 m) = (semigroup ℰ) t f.1 := by
        rw [← (semigroup ℰ).toStronglyContinuousSemigroup_apply,
          ← (semigroup ℰ).toStronglyContinuousSemigroup_apply, ← S.realOperator_coe,
          ← S.realOperator_coe]
        change S.realOperator ((t : ℝ) - s) (S.realOperator s f.1) = S.realOperator (t : ℝ) f.1
        rw [← S.realOperator_add_apply ((t : ℝ) - s) s hts hs.1.le, sub_add_cancel]
      have hceq : c = ℰ.form ⟨(semigroup ℰ) ts (u_s s), (semigroup_mem_domain ℰ) ts (u_s s)⟩
          ⟨(semigroup ℰ) ts (u_s s), (semigroup_mem_domain ℰ) ts (u_s s)⟩ := by
        dsimp [c]; rw [show (⟨(semigroup ℰ) t f.1,
          (semigroup_mem_domain ℰ) t ⟨f.1, (generator_domain_le ℰ) f.2⟩⟩ : ℰ.domain) =
          ⟨(semigroup ℰ) ts (u_s s), (semigroup_mem_domain ℰ) ts (u_s s)⟩ from
            Subtype.ext hcomp.symm]
      rw [hceq]; linarith [(form_semigroup_le ℰ) ts (u_s s)])
  have hgt_le := hanti ⟨le_rfl, t.coe_nonneg⟩ ⟨t.coe_nonneg, le_rfl⟩ t.coe_nonneg
  dsimp only [g] at hgt_le; rw [S.realOperator_zero_apply, mul_zero, add_zero] at hgt_le
  have ht_pos : (0 : ℝ) < (t : ℝ) := ht
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg ‖S.realOperator (t : ℝ) f.1‖]

private lemma semigroup_smoothing_aux (ℰ : SymmetricDirichletForm m) {t : ℝ≥0} (ht : 0 < t)
    (f : Lp ℝ 2 m) :
    ∃ hmem : (semigroup ℰ) t f ∈ ℰ.domain,
      ℰ.form ⟨(semigroup ℰ) t f, hmem⟩ ⟨(semigroup ℰ) t f, hmem⟩ ≤ ‖f‖ ^ 2 / (2 * (t : ℝ)) := by
  have hpick (n : ℕ) : ∃ g : (generator ℰ).domain, ‖g.1 - f‖ < ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨g, hd, hm⟩ := Metric.dense_iff.mp (dense_generator_domain ℰ) f
      ((n : ℝ) + 1)⁻¹ (inv_pos.mpr (Nat.cast_add_one_pos n))
    rw [Metric.mem_ball, dist_eq_norm] at hd; exact ⟨⟨g, hm⟩, hd⟩
  choose g hg using hpick
  have hg_lim : Tendsto (fun n ↦ (g n : Lp ℝ 2 m)) atTop (𝓝 f) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hg n).le) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let w : ℕ → (E1 ℰ) := fun n ↦
    ⟨⟨(semigroup ℰ) t (g n).1,
      (semigroup_mem_domain ℰ) t ⟨(g n).1, (generator_domain_le ℰ) (g n).2⟩⟩⟩
  have hw_cauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hht : (0 : ℝ) < (t : ℝ) := ht
    let C : ℝ := Real.sqrt (1 + 1 / (2 * (t : ℝ)))
    have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hg_lim.cauchySeq (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun k hk l hl ↦ ?_⟩; rw [dist_eq_norm]
    have hsub_eq : (w k - w l).toSub =
        ⟨(semigroup ℰ) t (g k - g l : (generator ℰ).domain).1,
          (semigroup_mem_domain ℰ) t ⟨(g k - g l).1, (generator_domain_le ℰ) (g k - g l).2⟩⟩ := by
      ext1; exact (map_sub ((semigroup ℰ) t) (g k).1 (g l).1).symm
    have hlp_diff : ‖((w k - w l).toSub : Lp ℝ 2 m)‖ ≤ ‖(g k).1 - (g l).1‖ := by
      rw [hsub_eq]; exact (((semigroup ℰ) t).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((semigroup ℰ).contracting t))
    have hsq : ‖w k - w l‖ ^ 2 ≤ C ^ 2 * ‖(g k).1 - (g l).1‖ ^ 2 := by
      rw [← ℰ.innerOne_self_eq_energyOneVec_norm_sq, innerOne_apply, real_inner_self_eq_norm_sq,
        Real.sq_sqrt (by positivity), hsub_eq]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hlp_diff 2; rw [hsub_eq] at h2
      have hf1 : ℰ.form ⟨(semigroup ℰ) t (g k - g l : (generator ℰ).domain).1,
          (semigroup_mem_domain ℰ) t ⟨(g k - g l).1, (generator_domain_le ℰ) (g k - g l).2⟩⟩
          ⟨(semigroup ℰ) t (g k - g l : (generator ℰ).domain).1,
            (semigroup_mem_domain ℰ) t ⟨(g k - g l).1, (generator_domain_le ℰ) (g k - g l).2⟩⟩ ≤
          ‖(g k).1 - (g l).1‖ ^ 2 / (2 * (t : ℝ)) :=
        (form_semigroup_le_div_of_mem_generator_domain ℰ) ht (g k - g l)
      have hcalc : ‖(g k).1 - (g l).1‖ ^ 2 / (2 * (t : ℝ)) + ‖(g k).1 - (g l).1‖ ^ 2 =
          (1 + 1 / (2 * (t : ℝ))) * ‖(g k).1 - (g l).1‖ ^ 2 := by ring
      linarith
    have hgl := hN k hk l hl; rw [dist_eq_norm, lt_div_iff₀' hC_pos] at hgl
    nlinarith [norm_nonneg (w k - w l), mul_nonneg hC_pos.le (norm_nonneg ((g k).1 - (g l).1))]
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hw₀_eq : (w₀.toSub : Lp ℝ 2 m) = (semigroup ℰ) t f :=
    tendsto_nhds_unique
      (by simpa only [Function.comp_def, Analysis.DirichletEnergyVec.toLpCLM_apply] using
        ((Analysis.DirichletEnergyVec.toLpCLM ℰ.isBeurlingDeny zero_lt_one).continuous.tendsto
          w₀).comp hw₀)
      ((((semigroup ℰ) t).continuous.tendsto f).comp hg_lim)
  have hmem : (semigroup ℰ) t f ∈ ℰ.domain := hw₀_eq ▸ w₀.toSub.2
  refine ⟨hmem, ?_⟩
  rw [show (⟨(semigroup ℰ) t f, hmem⟩ : ℰ.domain) = w₀.toSub from Subtype.ext hw₀_eq.symm]
  exact le_of_tendsto_of_tendsto ((continuous_energyOne_form ℰ).continuousAt.tendsto.comp hw₀)
    (((continuous_norm.pow 2).continuousAt.tendsto.comp hg_lim).div_const _)
    (Eventually.of_forall fun n ↦ (form_semigroup_le_div_of_mem_generator_domain ℰ) ht (g n))

/-- Instantaneous smoothing into `ℰ.domain`: for `t > 0` and any `f ∈ L²(m)`, `T_t f ∈ ℰ.domain`. -/
theorem semigroup_mem_domain_of_pos (ℰ : SymmetricDirichletForm m) {t : ℝ≥0} (ht : 0 < t)
    (f : Lp ℝ 2 m) : (semigroup ℰ) t f ∈ ℰ.domain := ((semigroup_smoothing_aux ℰ) ht f).1

/-- Quantitative smoothing estimate: `ℰ(T_t f, T_t f) ≤ ‖f‖² / (2t)` for `t > 0`. -/
theorem form_semigroup_le_div (ℰ : SymmetricDirichletForm m) {t : ℝ≥0} (ht : 0 < t)
    (f : Lp ℝ 2 m) :
    ℰ.form ⟨(semigroup ℰ) t f, (semigroup_mem_domain_of_pos ℰ) ht f⟩
      ⟨(semigroup ℰ) t f, (semigroup_mem_domain_of_pos ℰ) ht f⟩ ≤ ‖f‖ ^ 2 / (2 * (t : ℝ)) :=
  ((semigroup_smoothing_aux ℰ) ht f).2

private lemma tendsto_semigroup_innerOne_of_mem_generator (ℰ : SymmetricDirichletForm m)
    (u : (generator ℰ).domain) :
    Tendsto (fun t : ℝ≥0 ↦
      ℰ.innerOne
        (⟨(semigroup ℰ) t u.1, (semigroup_mem_domain ℰ) t ⟨u.1, (generator_domain_le ℰ) u.2⟩⟩ -
          ⟨u.1, (generator_domain_le ℰ) u.2⟩)
        (⟨(semigroup ℰ) t u.1, (semigroup_mem_domain ℰ) t ⟨u.1, (generator_domain_le ℰ) u.2⟩⟩ -
          ⟨u.1, (generator_domain_le ℰ) u.2⟩)) (𝓝 0) (𝓝 0) := by
  let S := (semigroup ℰ).toStronglyContinuousSemigroup
  let uD : ℰ.domain := ⟨u.1, (generator_domain_le ℰ) u.2⟩
  have huS : u.1 ∈ S.domain := ((mem_semigroup_domain_iff ℰ) u.1).mpr u.2
  have hTu_mem (t : ℝ≥0) : (semigroup ℰ) t u.1 ∈ (generator ℰ).domain :=
    ((mem_semigroup_domain_iff ℰ) _).mp (S.map_mem_domain t huS)
  have hgen_map (t : ℝ≥0) :
      (generator ℰ) ⟨(semigroup ℰ) t u.1, hTu_mem t⟩ = (semigroup ℰ) t ((generator ℰ) u) := by
    have h1 := S.generator_map t ⟨u.1, huS⟩
    dsimp only [S] at h1; simp only [(semigroup ℰ).toStronglyContinuousSemigroup_apply] at h1
    rwa [(semigroup_generator_apply ℰ) _ _ (hTu_mem t), (semigroup_generator_apply ℰ) _ _ u.2] at h1
  have hform_lim : Tendsto (fun t : ℝ≥0 ↦
      ℰ.form ⟨(semigroup ℰ) t u.1, (semigroup_mem_domain ℰ) t uD⟩ uD) (𝓝 0) (𝓝 (ℰ.form uD uD)) := by
    simp_rw [show ∀ t : ℝ≥0, ℰ.form ⟨(semigroup ℰ) t u.1, (semigroup_mem_domain ℰ) t uD⟩ uD =
        -⟪(semigroup ℰ) t ((generator ℰ) u), u.1⟫_ℝ from fun t ↦ by
      rw [← hgen_map t]; exact (form_eq_neg_inner_generator ℰ) ⟨(semigroup ℰ) t u.1, hTu_mem t⟩ uD]
    have hlim : Tendsto (fun t : ℝ≥0 ↦ -⟪S t ((generator ℰ) u), u.1⟫_ℝ) (𝓝 0)
        (𝓝 (-⟪(generator ℰ) u, u.1⟫_ℝ)) :=
      ((Continuous.inner (𝕜 := ℝ) continuous_id
        (continuous_const (y := u.1))).neg.continuousAt.tendsto).comp
        (S.continuousAt_zero_tendsto ((generator ℰ) u))
    dsimp only [S] at hlim; rw [(form_eq_neg_inner_generator ℰ) u uD]
    simpa only [(semigroup ℰ).toStronglyContinuousSemigroup_apply] using hlim
  have hlp_lim : Tendsto (fun t : ℝ≥0 ↦ ⟪(semigroup ℰ) t u.1, u.1⟫_ℝ) (𝓝 0) (𝓝 ⟪u.1, u.1⟫_ℝ) := by
    have hlim : Tendsto (fun t : ℝ≥0 ↦ ⟪S t u.1, u.1⟫_ℝ) (𝓝 0) (𝓝 ⟪u.1, u.1⟫_ℝ) :=
      ((Continuous.inner (𝕜 := ℝ) continuous_id
        (continuous_const (y := u.1))).continuousAt.tendsto).comp (S.continuousAt_zero_tendsto u.1)
    dsimp only [S] at hlim
    simpa only [(semigroup ℰ).toStronglyContinuousSemigroup_apply] using hlim
  have hcross : Tendsto (fun t : ℝ≥0 ↦
      ℰ.innerOne ⟨(semigroup ℰ) t u.1, (semigroup_mem_domain ℰ) t uD⟩ uD)
      (𝓝 0) (𝓝 (ℰ.innerOne uD uD)) := by simpa only [innerOne_apply] using hform_lim.add hlp_lim
  have hupper : Tendsto (fun t : ℝ≥0 ↦ 2 * ℰ.innerOne uD uD -
      2 * ℰ.innerOne ⟨(semigroup ℰ) t u.1, (semigroup_mem_domain ℰ) t uD⟩ uD) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * ℰ.innerOne uD uD)).sub (hcross.const_mul 2)
    rwa [sub_self] at h
  refine squeeze_zero (fun t ↦ ℰ.innerOne_nonneg _) (fun t ↦ ?_) hupper
  change ℰ.innerOne (⟨(semigroup ℰ) t u.1, (semigroup_mem_domain ℰ) t uD⟩ - uD)
    (⟨(semigroup ℰ) t u.1, (semigroup_mem_domain ℰ) t uD⟩ - uD) ≤ _
  rw [(innerOne_sub_self_eq ℰ),
    ℰ.innerOne_symm uD ⟨(semigroup ℰ) t u.1, (semigroup_mem_domain ℰ) t uD⟩]
  linarith [(innerOne_semigroup_le ℰ) t uD]

/-- Strong `ℰ₁`-continuity of the semigroup at `t = 0` on `ℰ.domain`. -/
theorem tendsto_semigroup_innerOne (ℰ : SymmetricDirichletForm m) (u : ℰ.domain) :
    Tendsto (fun t : ℝ≥0 ↦
      ℰ.innerOne (⟨(semigroup ℰ) t u, (semigroup_mem_domain ℰ) t u⟩ - u)
        (⟨(semigroup ℰ) t u, (semigroup_mem_domain ℰ) t u⟩ - u)) (𝓝 0) (𝓝 0) := by
  let T₁ (t : ℝ≥0) (x : ℰ.domain) : (E1 ℰ) := ⟨⟨(semigroup ℰ) t x, (semigroup_mem_domain ℰ) t x⟩⟩
  have hsub_vec (a b : ℰ.domain) : (⟨a⟩ : (E1 ℰ)) - ⟨b⟩ = ⟨a - b⟩ := by ext1; rfl
  have hnorm_lim : Tendsto (fun t : ℝ≥0 ↦ ‖T₁ t u - ⟨u⟩‖) (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨_, hdist, ⟨f, rfl⟩⟩ :=
      Metric.dense_iff.mp (Analysis.dense_range_dirichletResolvent ℰ.isBeurlingDeny)
        (⟨u⟩ : (E1 ℰ)) (ε / 3) (by positivity)
    let v : (generator ℰ).domain :=
      ⟨(ℰ.resolvent zero_lt_one f : Lp ℝ 2 m), (resolvent_one_mem_generator_domain ℰ) f⟩
    let vD : ℰ.domain := ⟨v.1, (generator_domain_le ℰ) v.2⟩
    have hv_dist : ‖(⟨vD⟩ : (E1 ℰ)) - ⟨u⟩‖ < ε / 3 := by
      have hv_eq :
          (⟨vD⟩ : (E1 ℰ)) = Analysis.dirichletResolvent ℰ.isBeurlingDeny zero_lt_one f := by
        ext1; exact ℰ.resolvent_apply zero_lt_one f
      rw [Metric.mem_ball, dist_eq_norm, ← hv_eq] at hdist; exact hdist
    filter_upwards [Metric.tendsto_nhds.mp ((tendsto_semigroup_innerOne_of_mem_generator ℰ) v)
      ((ε / 3) ^ 2) (sq_pos_of_pos (by positivity))] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ℰ.innerOne_nonneg _)] at ht
    have hv_norm : ‖T₁ t vD - ⟨vD⟩‖ < ε / 3 := by
      rw [show T₁ t vD - ⟨vD⟩ = ⟨⟨(semigroup ℰ) t vD, (semigroup_mem_domain ℰ) t vD⟩ - vD⟩ from
        hsub_vec _ _]
      have h1 : ‖(⟨⟨(semigroup ℰ) t vD, (semigroup_mem_domain ℰ) t vD⟩ - vD⟩ : (E1 ℰ))‖ ^ 2 <
          (ε / 3) ^ 2 := by rwa [← ℰ.innerOne_self_eq_energyOneVec_norm_sq]
      nlinarith [norm_nonneg (⟨⟨(semigroup ℰ) t vD, (semigroup_mem_domain ℰ) t vD⟩ - vD⟩ : (E1 ℰ))]
    have hdiff_contr : ‖T₁ t u - T₁ t vD‖ ≤ ‖(⟨u⟩ : (E1 ℰ)) - ⟨vD⟩‖ := by
      refine le_of_sq_le_nonneg (norm_nonneg _) ?_
      rw [hsub_vec, hsub_vec, ← ℰ.innerOne_self_eq_energyOneVec_norm_sq,
        ← ℰ.innerOne_self_eq_energyOneVec_norm_sq,
        show (⟨(semigroup ℰ) t u, (semigroup_mem_domain ℰ) t u⟩ : ℰ.domain) -
          ⟨(semigroup ℰ) t vD, (semigroup_mem_domain ℰ) t vD⟩ =
          ⟨(semigroup ℰ) t ((u - vD : ℰ.domain) : Lp ℝ 2 m), (semigroup_mem_domain ℰ) t (u - vD)⟩ by
          ext1; exact (map_sub ((semigroup ℰ) t) (u : Lp ℝ 2 m) (vD : Lp ℝ 2 m)).symm]
      exact (innerOne_semigroup_le ℰ) t (u - vD)
    rw [norm_sub_rev (⟨u⟩ : (E1 ℰ)) ⟨vD⟩] at hdiff_contr
    linarith [norm_sub_le_norm_sub_add_norm_sub (T₁ t u) (T₁ t vD) ⟨u⟩,
      norm_sub_le_norm_sub_add_norm_sub (T₁ t vD) ⟨vD⟩ ⟨u⟩]
  have hsq_lim := hnorm_lim.pow 2; rw [zero_pow two_ne_zero] at hsq_lim
  exact hsq_lim.congr fun t ↦ by rw [hsub_vec, ← ℰ.innerOne_self_eq_energyOneVec_norm_sq]

end SmoothingAndRegularity

/-! ### Section 3: Bounded Algebra Property -/

section AlgebraProperty

private lemma isNormalContraction_truncSq {M : ℝ} (hM : 0 < M) :
    IsNormalContraction (fun t : ℝ ↦ (min (max t (-M)) M) ^ 2 / (2 * M)) := by
  refine ⟨by simp [max_eq_left (neg_nonpos.mpr hM.le), min_eq_left hM.le],
    LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  let ψ : ℝ → ℝ := fun r ↦ min (max r (-M)) M
  have hψ_bdd (r : ℝ) : |ψ r| ≤ M := abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith),
    min_le_right _ _⟩
  have hψ_lip : |ψ s - ψ t| ≤ |s - t| := by
    have h2 : |ψ s - ψ t| ≤ |max s (-M) - max t (-M)| := by
      simpa [ψ, sub_self] using abs_min_sub_min_le_max (max s (-M)) M (max t (-M)) M
    exact h2.trans (abs_max_sub_max_le_abs s t (-M))
  change |ψ s ^ 2 / (2 * M) - ψ t ^ 2 / (2 * M)| ≤ |s - t|
  rw [show ψ s ^ 2 / (2 * M) - ψ t ^ 2 / (2 * M) = ((ψ s + ψ t) / (2 * M)) * (ψ s - ψ t) by ring,
    abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * M)]
  have hsum_le : |ψ s + ψ t| / (2 * M) ≤ 1 :=
    (div_le_one (by positivity)).mpr ((abs_add_le _ _).trans (by linarith [hψ_bdd s, hψ_bdd t]))
  exact (mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)).trans (by rw [one_mul]; exact hψ_lip)

/-- Bounded squares stay in `ℰ.domain`: if `u ∈ ℰ.domain` with `|u| ≤ M` a.e., then
`u² ∈ ℰ.domain`. -/
theorem sq_mem_domain_of_bdd (ℰ : SymmetricDirichletForm m) {u : ℰ.domain} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂m, |(u : E → ℝ) x| ≤ M) {u2 : Lp ℝ 2 m}
    (hu2 : (u2 : E → ℝ) =ᵐ[m] fun x ↦ ((u : E → ℝ) x) ^ 2) : u2 ∈ ℰ.domain := by
  rcases hM.eq_or_lt with rfl | hMpos
  · rw [show u2 = 0 from Lp.ext (by
      filter_upwards [hu, hu2, Lp.coeFn_zero ℝ 2 m] with x hux hu2x hz
      rw [hu2x, hz, abs_nonpos_iff.mp hux]; simp)]; exact ℰ.domain.zero_mem
  · obtain ⟨v, hv_ae, -⟩ := ℰ.normalContraction_le (isNormalContraction_truncSq hMpos) u
    rw [show u2 = (2 * M) • (v : Lp ℝ 2 m) from Lp.ext (by
      filter_upwards [hu, hu2, hv_ae, Lp.coeFn_smul (2 * M) (v : Lp ℝ 2 m)] with x hux hu2x hvx hsm
      rw [hu2x, hsm, Pi.smul_apply, smul_eq_mul, hvx, max_eq_left (abs_le.mp hux).1,
        min_eq_left (abs_le.mp hux).2]; field_simp [hMpos.ne'])]
    exact ℰ.domain.smul_mem (2 * M) v.2

/-- Bounded algebra property of `ℰ.domain`: if `u, v ∈ ℰ.domain` are bounded by `M` a.e., then
their pointwise product `u * v` belongs to `ℰ.domain`. -/
theorem mul_mem_domain_of_bdd (ℰ : SymmetricDirichletForm m) {u v : ℰ.domain} {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ᵐ x ∂m, |(u : E → ℝ) x| ≤ M) (hv : ∀ᵐ x ∂m, |(v : E → ℝ) x| ≤ M)
    {uv : Lp ℝ 2 m} (huv : (uv : E → ℝ) =ᵐ[m] fun x ↦ (u : E → ℝ) x * (v : E → ℝ) x) :
    uv ∈ ℰ.domain := by
  rcases hM.eq_or_lt with rfl | hMpos
  · rw [show uv = 0 from Lp.ext (by
      filter_upwards [hu, huv, Lp.coeFn_zero ℝ 2 m] with x hux huvx hz
      rw [huvx, hz, abs_nonpos_iff.mp hux]; simp)]; exact ℰ.domain.zero_mem
  · have h2M : 0 < 2 * M := by positivity
    obtain ⟨w₁, hw₁_ae, -⟩ := ℰ.normalContraction_le (isNormalContraction_truncSq h2M) (u + v)
    obtain ⟨w₂, hw₂_ae, -⟩ := ℰ.normalContraction_le (isNormalContraction_truncSq h2M) (u - v)
    rw [show uv = M • ((w₁ : Lp ℝ 2 m) - (w₂ : Lp ℝ 2 m)) from Lp.ext (by
      filter_upwards [hu, hv, huv, hw₁_ae, hw₂_ae, Lp.coeFn_add u.1 v.1, Lp.coeFn_sub u.1 v.1,
        Lp.coeFn_smul M (w₁.1 - w₂.1), Lp.coeFn_sub w₁.1 w₂.1]
        with x hux hvx huvx h1 h2 hadd hsub hsm hsubw
      rw [huvx, hsm, Pi.smul_apply, smul_eq_mul, hsubw, Pi.sub_apply, h1, h2,
        show ((u + v : ℰ.domain) : E → ℝ) x = (u : E → ℝ) x + (v : E → ℝ) x by
          change (u.1 + v.1) x = _; rw [hadd, Pi.add_apply],
        show ((u - v : ℰ.domain) : E → ℝ) x = (u : E → ℝ) x - (v : E → ℝ) x by
          change (u.1 - v.1) x = _; rw [hsub, Pi.sub_apply]]
      have hb1 : |(u : E → ℝ) x + (v : E → ℝ) x| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
      have hb2 : |(u : E → ℝ) x - (v : E → ℝ) x| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
      rw [max_eq_left (abs_le.mp hb1).1, min_eq_left (abs_le.mp hb1).2,
        max_eq_left (abs_le.mp hb2).1, min_eq_left (abs_le.mp hb2).2]
      field_simp [hMpos.ne']; ring)]
    exact ℰ.domain.smul_mem M (ℰ.domain.sub_mem w₁.2 w₂.2)

end AlgebraProperty

end PaperLib.ProbabilityTheory.SymmetricDirichletForm
