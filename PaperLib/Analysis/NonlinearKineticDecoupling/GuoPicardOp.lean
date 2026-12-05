/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPicardEst

/-!
# Picard Operator Bounds in Weighted Phase-Space Norms

Establishes Duhamel weighted $H^m$ bounds and `guoLinearK` weighted $\nu^{-1} L^2$ bounds with
small parameter $\varepsilon$ via velocity-derivative scaling $w$.

## Main results

* `MeasureTheory.exists_duhamel_wPhase_est`: weighted $H^m$ phase-space bound for the Duhamel
  operator.
* `MeasureTheory.exists_guoLinearK_wPhaseNuInv_est`: weighted $\nu^{-1} L^2$ phase-space bound for
  `guoLinearK` with small parameter $\varepsilon$ via velocity-derivative scaling $w$.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section PicardDuhamelBounds

variable {d : ℕ}

private lemma abs_list_sum_le (L : List ℝ) : |L.sum| ≤ (L.map abs).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_sum_sq_le (L : List ℝ) :
    L.sum ^ 2 ≤ (L.length : ℝ) * (L.map fun y ↦ y ^ 2).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    rcases Nat.eq_zero_or_pos as.length with h0 | hpos
    · have has : as = [] := List.eq_nil_of_length_eq_zero h0
      subst has; simp
    · have hk : (0 : ℝ) < (as.length : ℝ) := Nat.cast_pos.mpr hpos
      have hmul : (as.length : ℝ) * (a + as.sum) ^ 2 ≤
          (as.length : ℝ) * (((as.length : ℝ) + 1) *
            (a ^ 2 + (as.map fun y ↦ y ^ 2).sum)) := by
        nlinarith [sq_nonneg ((as.length : ℝ) * a - as.sum)]
      exact le_of_mul_le_mul_left hmul hk

private lemma sq_add_list_sum_le (a : ℝ) (L : List ℝ) :
    (a + L.sum) ^ 2 ≤ (1 + (L.length : ℝ)) * (a ^ 2 + (L.map fun y ↦ y ^ 2).sum) := by
  have h := list_sum_sq_le (a :: L)
  simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one] at h
  linarith

private lemma integrable_list_map_sum_op {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (L : List ι) (f : ι → α → ℝ) (hf : ∀ q ∈ L, Integrable (f q) μ) :
    Integrable (fun x ↦ (L.map fun q ↦ f q x).sum) μ := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a (List.mem_cons_self ..)).add (ih fun q hq ↦ hf q (List.mem_cons_of_mem _ hq))

private lemma integral_list_map_sum_op {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (L : List ι) (f : ι → α → ℝ) (hf : ∀ q ∈ L, Integrable (f q) μ) :
    (∫ x, (L.map fun q ↦ f q x).sum ∂μ) = (L.map fun q ↦ ∫ x, f q x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hf a (List.mem_cons_self ..))
      (integrable_list_map_sum_op as f fun q hq ↦ hf q (List.mem_cons_of_mem _ hq)),
      ih fun q hq ↦ hf q (List.mem_cons_of_mem _ hq)]

private lemma intervalIntegrable_list_map_sum_op {a b : ℝ} {ι : Type*}
    (L : List ι) (f : ι → ℝ → ℝ) (hf : ∀ q ∈ L, IntervalIntegrable (f q) volume a b) :
    IntervalIntegrable (fun t ↦ (L.map fun q ↦ f q t).sum) volume a b := by
  induction L with
  | nil => simp [intervalIntegrable_const]
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf q (List.mem_cons_self ..)).add
      (ih fun r hr ↦ hf r (List.mem_cons_of_mem _ hr))

private lemma list_map_sum_le_op {ι : Type*} (L : List ι) (f g : ι → ℝ)
    (hfg : ∀ q ∈ L, f q ≤ g q) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg q (List.mem_cons_self ..))
      (ih fun r hr ↦ hfg r (List.mem_cons_of_mem _ hr))

private lemma intervalIntegral_list_map_sum_op {a b : ℝ} {ι : Type*}
    (L : List ι) (f : ι → ℝ → ℝ) (hf : ∀ q ∈ L, IntervalIntegrable (f q) volume a b) :
    (∫ t in a..b, (L.map fun q ↦ f q t).sum) = (L.map fun q ↦ ∫ t in a..b, f q t).sum := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hqs := intervalIntegrable_list_map_sum_op qs f fun r hr ↦
      hf r (List.mem_cons_of_mem _ hr)
    rw [intervalIntegral.integral_add (hf q (List.mem_cons_self ..)) hqs,
      ih fun r hr ↦ hf r (List.mem_cons_of_mem _ hr)]

private lemma intervalIntegral_finset_sum_op {a b : ℝ} {ι : Type*}
    (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ q ∈ s, IntervalIntegrable (f q) volume a b) :
    (∫ t in a..b, ∑ q ∈ s, f q t) = ∑ q ∈ s, ∫ t in a..b, f q t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hfun : (fun t ↦ ∑ q ∈ insert x s, f q t) = fun t ↦ f x t + ∑ q ∈ s, f q t := by
      ext t; exact Finset.sum_insert hx
    have hs : IntervalIntegrable (fun t ↦ ∑ q ∈ s, f q t) volume a b := by
      rw [show (fun t ↦ ∑ q ∈ s, f q t) = ∑ q ∈ s, f q from by ext t; simp]
      exact IntervalIntegrable.sum s fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    rw [hfun, intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hs,
      ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq), Finset.sum_insert hx]

private lemma ae_forall_list_op {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (L : List ι) (P : ι → α → Prop) (hP : ∀ q ∈ L, ∀ᵐ x ∂μ, P q x) :
    ∀ᵐ x ∂μ, ∀ q ∈ L, P q x := by
  induction L with
  | nil => exact .of_forall fun _ _ hq ↦ absurd hq List.not_mem_nil
  | cons a as ih =>
    filter_upwards [hP a (by simp), ih fun q hq ↦ hP q (by simp [hq])] with x ha has q hq
    rcases List.mem_cons.mp hq with rfl | hqs <;> [exact ha; exact has q hqs]

private lemma guoCollisionFreq_pos_op (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) : 0 < guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
    Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
  exact lt_of_lt_of_le (by nlinarith) (hbd v).1

private lemma single_deriv_duhamel_pt_sq_le
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (b : ℝ → ℝ)
    (p : (Fin d → ℕ) × (Fin d → ℕ))
    (LT : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ))
    (hLT_eq : ∀ s : ℝ, ∀ {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d ∞ f → ∀ x v,
        phasePartialDeriv p.1 p.2 (guoS d γ b s f) x v =
          Real.exp (-s * guoCollisionFreq d γ b v) *
            phaseShiftFlow s (phasePartialDeriv p.1 p.2 f) x v +
          (LT.map fun q ↦ q.2.2.2.2 * s ^ q.2.1 *
            velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-s * guoCollisionFreq d γ b w)) v *
            phaseShiftFlow s (phasePartialDeriv q.2.2.1 q.2.2.2.1 f) x v).sum)
    (Cq : (Fin d → ℕ) → ℝ)
    (hCq_bd : ∀ q {τ : ℝ}, 0 ≤ τ → ∀ v,
      |velOnlyMultiDeriv q (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
        Cq q * Real.exp (-(τ * guoCollisionFreq d γ b v) / 2))
    {T : ℝ} (hT₁ : T ≤ 1)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F)
    (hcont_deriv : ∀ α' β' : Fin d → ℕ, ContinuousOn
      (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α' β' (F r.1) r.2.1 r.2.2) (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) x v) ^ 2 ≤
      (1 + (LT.length : ℝ)) *
        ((guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t x v) ^ 2 +
        List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
          (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v) ^ 2)) := by
  let ν := guoCollisionFreq d γ b
  rw [phasePartialDeriv_guoDuhamel_eq hγ₀ hγ₁ b hF ht p.1 p.2 x v]
  have hsh_cont : ∀ α' β' : Fin d → ℕ, ContinuousOn
      (fun s : ℝ ↦ phaseShiftFlow (t - s) (phasePartialDeriv α' β' (F s)) x v)
      (Set.Icc 0 t) := fun α' β' ↦ by
    have hmap : Continuous (fun s : Set.Icc (0 : ℝ) t ↦
        (s.1, (x - toUnitAddTorus ((t - s.1) • v), v))) :=
      continuous_subtype_val.prodMk
        ((continuous_const.sub (continuous_toUnitAddTorus.comp
          ((continuous_const.sub continuous_subtype_val).smul continuous_const))).prodMk
          continuous_const)
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((hcont_deriv α' β').comp_continuous hmap
        fun s ↦ ⟨⟨s.2.1, s.2.2.trans ht.2⟩, trivial⟩)
  let main : ℝ → ℝ := fun s ↦ Real.exp (-(t - s) * ν v) *
    phaseShiftFlow (t - s) (phasePartialDeriv p.1 p.2 (F s)) x v
  let term :
      ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ) → ℝ → ℝ :=
    fun q s ↦
      q.2.2.2.2 * (t - s) ^ q.2.1 *
        velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-(t - s) * ν w)) v *
        phaseShiftFlow (t - s)
          (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s)) x v
  let ker : ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ) → ℝ → ℝ :=
    fun q s ↦
      (|q.2.2.2.2| * Cq q.1) * (Real.exp (-(1 / 2 : ℝ) * (t - s) * ν v) *
        phaseShiftFlow (t - s)
          (fun y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) x v)
  have hmain_ii : IntervalIntegrable main volume 0 t :=
    ((Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.mul
      continuous_const)).continuousOn.mul (hsh_cont p.1 p.2)).intervalIntegrable_of_Icc ht.1
  have hterm_ii : ∀ q, IntervalIntegrable (term q) volume 0 t := fun q ↦ by
    have hc1 : ContinuousOn (fun s : ℝ ↦ q.2.2.2.2 * (t - s) ^ q.2.1) (Set.Icc 0 t) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).continuousOn
    have hc2 : ContinuousOn
        (fun s : ℝ ↦ velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-(t - s) * ν w)) v)
        (Set.Icc 0 t) :=
      ((continuous_velOnlyMultiDeriv_exp_neg_mul_nu hγ₀ hγ₁ b q.1).comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)).continuousOn
    exact ((hc1.mul hc2).mul (hsh_cont q.2.2.1 q.2.2.2.1)).intervalIntegrable_of_Icc ht.1
  have hsum_ii : IntervalIntegrable (fun s ↦ (LT.map fun q ↦ term q s).sum) volume 0 t :=
    intervalIntegrable_list_map_sum_op LT _ fun q _ ↦ hterm_ii q
  have heq_int : (∫ s in (0 : ℝ)..t,
        phasePartialDeriv p.1 p.2 (guoS d γ b (t - s) (F s)) x v) =
      (∫ s in (0 : ℝ)..t, main s) +
        (LT.map fun q ↦ ∫ s in (0 : ℝ)..t, term q s).sum := by
    rw [← intervalIntegral_list_map_sum_op LT _ fun q _ ↦ hterm_ii q,
      ← intervalIntegral.integral_add hmain_ii hsum_ii]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact hLT_eq (t - s) (hF.smooth s ⟨hs.1, hs.2.trans ht.2⟩) x v
  have hterm_bd : ∀ q ∈ LT, |∫ s in (0 : ℝ)..t, term q s| ≤
      (|q.2.2.2.2| * Cq q.1) * guoDuhamelKernel d γ b (1 / 2)
        (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v := fun q _ ↦ by
    have hker_ii : IntervalIntegrable (ker q) volume 0 t := by
      have hexp : ContinuousOn (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (t - s) * ν v))
          (Set.Icc 0 t) :=
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_const.sub continuous_id)).mul
            continuous_const)).continuousOn
      have hker_cont : ContinuousOn (ker q) (Set.Icc 0 t) :=
        continuousOn_const.mul (hexp.mul (hsh_cont q.2.2.1 q.2.2.2.1).abs)
      exact hker_cont.intervalIntegrable_of_Icc ht.1
    have hpt_q : ∀ s ∈ Set.Icc 0 t, |term q s| ≤ ker q s := fun s hs ↦ by
      have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hpow1 : (t - s) ^ q.2.1 ≤ 1 := pow_le_one₀ hts0 (by linarith [hs.1, ht.2])
      have hvd := hCq_bd q.1 hts0 v
      have hexp_eq : Real.exp (-((t - s) * ν v) / 2) =
          Real.exp (-(1 / 2 : ℝ) * (t - s) * ν v) := by congr 1; ring
      rw [hexp_eq] at hvd
      dsimp only [term, ker]
      rw [phaseShiftFlow_apply, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hts0 _)]
      calc |q.2.2.2.2| * (t - s) ^ q.2.1 *
            |velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-(t - s) * ν w)) v| *
            |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) (x - toUnitAddTorus ((t - s) • v)) v|
          ≤ |q.2.2.2.2| * 1 * (Cq q.1 * Real.exp (-(1 / 2 : ℝ) * (t - s) * ν v)) *
            |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) (x - toUnitAddTorus ((t - s) • v)) v| :=
            by gcongr
        _ = (|q.2.2.2.2| * Cq q.1) * (Real.exp (-(1 / 2 : ℝ) * (t - s) * ν v) *
            |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) (x - toUnitAddTorus ((t - s) • v)) v|) :=
            by ring
    calc |∫ s in (0 : ℝ)..t, term q s|
        ≤ ∫ s in (0 : ℝ)..t, |term q s| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, ker q s :=
          intervalIntegral.integral_mono_on ht.1 (hterm_ii q).abs hker_ii hpt_q
      _ = (|q.2.2.2.2| * Cq q.1) * guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v :=
          intervalIntegral.integral_const_mul _ _
  have habs_le : |∫ s in (0 : ℝ)..t,
        phasePartialDeriv p.1 p.2 (guoS d γ b (t - s) (F s)) x v| ≤
      |guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t x v| +
        (LT.map fun q ↦ (|q.2.2.2.2| * Cq q.1) * guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v).sum := by
    rw [heq_int]
    have hlist_le : (LT.map fun q ↦ |∫ s in (0 : ℝ)..t, term q s|).sum ≤
        (LT.map fun q ↦ (|q.2.2.2.2| * Cq q.1) * guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v).sum :=
      list_map_sum_le_op LT _ _ hterm_bd
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    have hmap : (LT.map fun q ↦ ∫ s in (0 : ℝ)..t, term q s).map abs =
        LT.map fun q ↦ |∫ s in (0 : ℝ)..t, term q s| := by
      simp [List.map_map, Function.comp_def]
    exact (abs_list_sum_le _).trans (by rw [hmap]; exact hlist_le)
  have hsq_le : (∫ s in (0 : ℝ)..t,
        phasePartialDeriv p.1 p.2 (guoS d γ b (t - s) (F s)) x v) ^ 2 ≤
      (|guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t x v| +
        (LT.map fun q ↦ (|q.2.2.2.2| * Cq q.1) * guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v).sum) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hmap_sq : ((LT.map fun q ↦ (|q.2.2.2.2| * Cq q.1) * guoDuhamelKernel d γ b (1 / 2)
        (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v).map
        fun y ↦ y ^ 2) =
      LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * (guoDuhamelKernel d γ b (1 / 2)
        (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v) ^ 2 := by
    rw [List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    dsimp only [Function.comp_def]; rw [mul_pow, mul_pow, sq_abs]; ring
  refine hsq_le.trans ((sq_add_list_sum_le _ _).trans ?_)
  rw [List.length_map, hmap_sq, sq_abs]

private lemma single_deriv_duhamel_l2_part (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ)
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ phaseMultiIndices d m)
    (LT : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ))
    (hLT_prop : ∀ q ∈ LT, (∑ i, q.2.2.2.1 i) ≤ (∑ i, p.2 i) ∧
      (∑ i, q.2.2.1 i) + (∑ i, q.2.2.2.1 i) ≤ (∑ i, p.1 i) + (∑ i, p.2 i))
    (Cq : (Fin d → ℕ) → ℝ)
    {w T : ℝ} (hw₀ : 0 < w) (hT₀ : 0 ≤ T)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F)
    (hpt_bd : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → ∀ x v,
      (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) x v) ^ 2 ≤
        (1 + (LT.length : ℝ)) *
          ((guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t x v) ^ 2 +
          List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v) ^ 2)))
    (hmain_l2 : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2)
        (volume.prod volume) ∧
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2 ≤
        ∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv p.1 p.2 (F s) z.1 z.2) ^ 2)
    (hlt_l2 : ∀ q ∈ LT, ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
        (volume.prod volume) ∧
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2 ≤
        2 * ∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2)
    (hw_nuInv_le : ∀ q ∈ phaseMultiIndices d m, ∑ i, q.2 i ≤ ∑ i, p.2 i →
      w ^ (∑ i, p.2 i) * ∫ s in (0 : ℝ)..T,
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2 ≤
        ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2)
      (volume.prod volume) ∧
    w ^ (∑ i, p.2 i) * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2 ≤
      max 1 ((1 + (LT.length : ℝ)) *
        (1 + 4 * (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2).sum)) *
        ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) := by
  let ν := guoCollisionFreq d γ b
  let sumC : ℝ := (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2).sum
  let Cp : ℝ := max 1 ((1 + (LT.length : ℝ)) * (1 + 4 * sumC))
  have hord := mem_phaseMultiIndices.mp hp
  have hsm_t := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
    ((isPhaseSmooth_guoDuhamel hγ₀ hγ₁ b hF ht).of_infty)).continuous
  have hL_l2 : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + (LT.length : ℝ)) *
        ((guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2 +
        List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
          (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)))
      (volume.prod volume) :=
    ((hmain_l2 ht).1.add (integrable_list_map_sum_op LT _ fun q hq ↦
      (hlt_l2 q hq ht).1.const_mul _)).const_mul _
  have hInt : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2)
      (volume.prod volume) :=
    hL_l2.mono' (hsm_t.pow 2).aestronglyMeasurable
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_bd ht z.1 z.2)
  refine ⟨hInt, ?_⟩
  have hmono := integral_mono hInt hL_l2 fun z ↦ hpt_bd ht z.1 z.2
  rw [← Measure.volume_eq_prod] at hmono hL_l2
  have hm_i : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2) volume := by
    simpa only [Measure.volume_eq_prod] using (hmain_l2 ht).1
  have hsum_i : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
        (guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2))
      volume := by
    simpa only [Measure.volume_eq_prod] using integrable_list_map_sum_op LT _ fun q hq ↦
      (hlt_l2 q hq ht).1.const_mul _
  rw [integral_const_mul, integral_add hm_i hsum_i, integral_list_map_sum_op LT _ fun q hq ↦ by
    simpa only [Measure.volume_eq_prod] using (hlt_l2 q hq ht).1.const_mul _] at hmono
  let IW : ℝ := ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s)
  have hIW_nn : 0 ≤ IW := intervalIntegral.integral_nonneg hT₀ fun s _ ↦
    wPhaseNuInvNormSq_nonneg hd hγ₀ hγ₁ hb hw₀.le m (F s)
  have hmain_w : w ^ (∑ i, p.2 i) * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2 ≤ IW :=
    (mul_le_mul_of_nonneg_left (hmain_l2 ht).2 (pow_nonneg hw₀.le _)).trans
      (hw_nuInv_le p hp le_rfl)
  have hsum_w : w ^ (∑ i, p.2 i) * List.sum (LT.map fun q ↦
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (q.2.2.2.2 * Cq q.1) ^ 2 *
          (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2) ≤
      4 * sumC * IW := by
    rw [← List.sum_map_mul_left]
    have hterm : ∀ q ∈ LT, w ^ (∑ i, p.2 i) *
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (q.2.2.2.2 * Cq q.1) ^ 2 *
            (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2 ≤
        4 * (q.2.2.2.2 * Cq q.1) ^ 2 * IW := fun q hq ↦ by
      rw [integral_const_mul]
      have hmem : (q.2.2.1, q.2.2.2.1) ∈ phaseMultiIndices d m :=
        mem_phaseMultiIndices.mpr ((hLT_prop q hq).2.trans hord)
      have h2 := hw_nuInv_le (q.2.2.1, q.2.2.2.1) hmem (hLT_prop q hq).1
      have hkl := (hlt_l2 q hq ht).2
      have hlhs_eq : w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (guoDuhamelKernel d γ b (1 / 2)
                (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2) =
          (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) *
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (guoDuhamelKernel d γ b (1 / 2)
                (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2) :=
        by ring
      rw [hlhs_eq]
      calc (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) *
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (guoDuhamelKernel d γ b (1 / 2)
                (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
          ≤ (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) * (2 * ∫ s in (0 : ℝ)..T,
              ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (ν z.2)⁻¹ *
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2)) := by
            gcongr
        _ = 2 * (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) * ∫ s in (0 : ℝ)..T,
              ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (ν z.2)⁻¹ *
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2) := by ring
        _ ≤ 2 * (q.2.2.2.2 * Cq q.1) ^ 2 * IW := by gcongr
        _ ≤ 4 * (q.2.2.2.2 * Cq q.1) ^ 2 * IW := by gcongr; norm_num
    calc (LT.map fun q ↦ w ^ (∑ i, p.2 i) *
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (q.2.2.2.2 * Cq q.1) ^ 2 *
              (guoDuhamelKernel d γ b (1 / 2)
                (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2).sum
        ≤ (LT.map fun q ↦ 4 * (q.2.2.2.2 * Cq q.1) ^ 2 * IW).sum :=
          list_map_sum_le_op LT _ _ hterm
      _ = 4 * sumC * IW := by
          dsimp only [sumC]
          rw [show (LT.map fun q ↦ 4 * (q.2.2.2.2 * Cq q.1) ^ 2 * IW) =
              LT.map fun q ↦ (4 * IW) * (q.2.2.2.2 * Cq q.1) ^ 2 by
              refine List.map_congr_left fun q _ ↦ by ring]
          rw [List.sum_map_mul_left]; ring
  let M_l2 : ℝ := ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2
  let S_l2 : ℝ := (LT.map fun q ↦ ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    (q.2.2.2.2 * Cq q.1) ^ 2 *
      (guoDuhamelKernel d γ b (1 / 2)
        (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2).sum
  calc w ^ (∑ i, p.2 i) * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2
      ≤ w ^ (∑ i, p.2 i) * ((1 + (LT.length : ℝ)) * (M_l2 + S_l2)) :=
        mul_le_mul_of_nonneg_left hmono (pow_nonneg hw₀.le _)
    _ = (1 + (LT.length : ℝ)) *
          (w ^ (∑ i, p.2 i) * M_l2 + w ^ (∑ i, p.2 i) * S_l2) := by ring
    _ ≤ (1 + (LT.length : ℝ)) * (IW + 4 * sumC * IW) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain_w hsum_w) (by positivity)
    _ = ((1 + (LT.length : ℝ)) * (1 + 4 * sumC)) * IW := by ring
    _ ≤ Cp * IW := mul_le_mul_of_nonneg_right (le_max_right _ _) hIW_nn

private lemma single_deriv_duhamel_nu_part (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ)
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ phaseMultiIndices d m)
    (LT : List ((Fin d → ℕ) × ℕ × (Fin d → ℕ) × (Fin d → ℕ) × ℝ))
    (hLT_prop : ∀ q ∈ LT, (∑ i, q.2.2.2.1 i) ≤ (∑ i, p.2 i) ∧
      (∑ i, q.2.2.1 i) + (∑ i, q.2.2.2.1 i) ≤ (∑ i, p.1 i) + (∑ i, p.2 i))
    (Cq : (Fin d → ℕ) → ℝ)
    {w T : ℝ} (hw₀ : 0 < w) (hT₀ : 0 ≤ T)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F)
    (hpt_bd : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → ∀ x v,
      (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) x v) ^ 2 ≤
        (1 + (LT.length : ℝ)) *
          ((guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t x v) ^ 2 +
          List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v) ^ 2)))
    (hmain_nu : (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b z.2 *
          (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2)
        (volume.prod volume)) ∧
      IntervalIntegrable (fun t ↦
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b z.2 *
            (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2)
        volume 0 T ∧
      ∫ t in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b z.2 *
          (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2 ≤
      ∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv p.1 p.2 (F s) z.1 z.2) ^ 2)
    (hlt_nu : ∀ q ∈ LT, (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b z.2 *
          (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
        (volume.prod volume)) ∧
      IntervalIntegrable (fun t ↦
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b z.2 *
            (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
        volume 0 T ∧
      ∫ t in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b z.2 *
          (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2 ≤
      4 * ∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b z.2)⁻¹ *
          (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2)
    (hw_nuInv_le : ∀ q ∈ phaseMultiIndices d m, ∑ i, q.2 i ≤ ∑ i, p.2 i →
      w ^ (∑ i, p.2 i) * ∫ s in (0 : ℝ)..T,
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2 ≤
        ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s)) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b z.2 *
          (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2)
        (volume.prod volume)) ∧
    IntervalIntegrable (fun t ↦
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b z.2 *
          (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2) volume 0 T ∧
    w ^ (∑ i, p.2 i) * ∫ t in (0 : ℝ)..T,
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b z.2 *
          (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2 ≤
      max 1 ((1 + (LT.length : ℝ)) *
        (1 + 4 * (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2).sum)) *
        ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) := by
  let ν := guoCollisionFreq d γ b
  let sumC : ℝ := (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2).sum
  let Cp : ℝ := max 1 ((1 + (LT.length : ℝ)) * (1 + 4 * sumC))
  have hord := mem_phaseMultiIndices.mp hp
  have hν_pos : ∀ v, 0 < ν v := guoCollisionFreq_pos_op hd hγ₀ hγ₁ hb
  have hν_cont : Continuous ν := (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  let f_lhs : ℝ → ℝ := fun t ↦ ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
    ν z.2 * (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2
  let g_rhs : ℝ → ℝ := fun t ↦ (1 + (LT.length : ℝ)) *
    ((∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν z.2 * (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2) +
      (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2).sum)
  have hDF_D := isDuhamelForcing_guoDuhamel (d := d) hγ₀ hγ₁ b hT₀ hF
  have hcont_D := hDF_D.cont_deriv p.1 p.2
  have hae_lt_all : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      t ∈ Set.Ioc 0 T ∧
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν z.2 * (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2)
        (volume.prod volume) ∧
      ∀ q ∈ LT, Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
        (volume.prod volume) := by
    have hlt_all : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        ∀ q ∈ LT, Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
          (volume.prod volume) :=
      ae_forall_list_op LT _ fun q hq ↦ (hlt_nu q hq).1
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hmain_nu.1, hlt_all] with t ht hm hlt
    exact ⟨ht, hm, hlt⟩
  have hae_int_f : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν z.2 * (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2)
        (volume.prod volume) ∧ f_lhs t ≤ g_rhs t := by
    filter_upwards [hae_lt_all] with t ⟨ht, hm_int, hlt_int⟩
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hsm_t := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
      ((isPhaseSmooth_guoDuhamel hγ₀ hγ₁ b hF htIcc).of_infty)).continuous
    have hDom : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + (LT.length : ℝ)) *
          (ν z.2 * (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2 +
          List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * (ν z.2 *
            (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2))))
        (volume.prod volume) :=
      (hm_int.add (integrable_list_map_sum_op LT _ fun q hq ↦
        (hlt_int q hq).const_mul _)).const_mul _
    have hpt_nu : ∀ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν z.2 * (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2 ≤
        (1 + (LT.length : ℝ)) *
          (ν z.2 * (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2 +
          List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * (ν z.2 *
            (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2))) :=
      fun z ↦ by
        have h1 := mul_le_mul_of_nonneg_left (hpt_bd htIcc z.1 z.2) (hν_pos z.2).le
        refine h1.trans_eq ?_
        rw [mul_left_comm (ν z.2) (1 + (LT.length : ℝ)), mul_add]
        congr 2; rw [← List.sum_map_mul_left]; congr 1
        refine List.map_congr_left fun q _ ↦ by ring
    have hf_int : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ν z.2 * (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2)
        (volume.prod volume) :=
      hDom.mono' (((hν_cont.comp continuous_snd).mul (hsm_t.pow 2)).aestronglyMeasurable)
        (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hν_pos z.2).le (sq_nonneg _))]
          exact hpt_nu z)
    refine ⟨hf_int, ?_⟩
    have hmono := integral_mono hf_int hDom hpt_nu
    refine hmono.trans_eq ?_
    rw [← Measure.volume_eq_prod] at hDom hm_int hlt_int ⊢
    have hsum_d : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * (ν z.2 *
          (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)))
        volume :=
      integrable_list_map_sum_op LT _ fun q hq ↦ (hlt_int q hq).const_mul _
    rw [integral_const_mul, integral_add hm_int hsum_d,
      integral_list_map_sum_op LT _ fun q hq ↦ (hlt_int q hq).const_mul _]
    congr 2; congr 1; refine List.map_congr_left fun q _ ↦ integral_const_mul _ _
  have hf_meas : Measurable (fun t ↦
      ∫⁻ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (ν z.2 * (phasePartialDeriv p.1 p.2
          (guoDuhamel d γ b F (Set.projIcc 0 T hT₀ t).1) z.1 z.2) ^ 2)
        ∂(volume.prod volume)) := by
    have hmap : Continuous (fun q : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (Set.projIcc 0 T hT₀ q.1, q.2)) :=
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
    have hc : Continuous (fun q : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ν q.2.2 * (phasePartialDeriv p.1 p.2
          (guoDuhamel d γ b F (Set.projIcc 0 T hT₀ q.1).1) q.2.1 q.2.2) ^ 2) :=
      (hν_cont.comp continuous_snd.snd).mul ((hcont_D.comp hmap).pow 2)
    exact (ENNReal.continuous_ofReal.measurable.comp hc.measurable).lintegral_prod_right'
  have hf_aem : AEStronglyMeasurable f_lhs (volume.restrict (Set.Ioc 0 T)) := by
    refine hf_meas.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_int_f] with t ht hft
    rw [Set.projIcc_of_mem hT₀ ⟨ht.1.le, ht.2⟩]
    have hof := ofReal_integral_eq_lintegral_ofReal hft.1 (.of_forall fun z ↦
      mul_nonneg (hν_pos z.2).le (sq_nonneg _))
    rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun z :
        UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mul_nonneg (hν_pos z.2).le (sq_nonneg _))]
    rfl
  have hsum_ii : IntervalIntegrable (fun t ↦ (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2).sum)
      volume 0 T :=
    intervalIntegrable_list_map_sum_op LT _ fun q hq ↦ (hlt_nu q hq).2.1.const_mul _
  have hg_ii : IntervalIntegrable g_rhs volume 0 T :=
    (hmain_nu.2.1.add hsum_ii).const_mul _
  have hf_ii : IntervalIntegrable f_lhs volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mp hg_ii).mono' hf_aem ?_
    filter_upwards [hae_int_f] with t hft
    have hf_nn : 0 ≤ f_lhs t := integral_nonneg fun z ↦
      mul_nonneg (hν_pos z.2).le (sq_nonneg _)
    rw [Real.norm_of_nonneg hf_nn]
    exact hft.2
  refine ⟨hae_int_f.mono fun _ h ↦ h.1, hf_ii, ?_⟩
  have hmono_t : (∫ t in (0 : ℝ)..T, f_lhs t) ≤ ∫ t in (0 : ℝ)..T, g_rhs t := by
    rw [intervalIntegral.integral_of_le hT₀, intervalIntegral.integral_of_le hT₀]
    exact setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mp hf_ii)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mp hg_ii)
      (hae_int_f.mono fun _ h ↦ h.2)
  have hg_eq : (∫ t in (0 : ℝ)..T, g_rhs t) = (1 + (LT.length : ℝ)) *
      ((∫ t in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ν z.2 *
          (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2) +
        (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * ∫ t in (0 : ℝ)..T,
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|)
              t z.1 z.2) ^ 2).sum) := by
    dsimp only [g_rhs]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hmain_nu.2.1 hsum_ii,
      intervalIntegral_list_map_sum_op LT _ fun q hq ↦ (hlt_nu q hq).2.1.const_mul _]
    congr 2; congr 1
    refine List.map_congr_left fun q _ ↦ intervalIntegral.integral_const_mul _ _
  let IW : ℝ := ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s)
  have hIW_nn : 0 ≤ IW := intervalIntegral.integral_nonneg hT₀ fun s _ ↦
    wPhaseNuInvNormSq_nonneg hd hγ₀ hγ₁ hb hw₀.le m (F s)
  have hmain_w : w ^ (∑ i, p.2 i) * ∫ t in (0 : ℝ)..T,
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ν z.2 *
        (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2 ≤ IW :=
    (mul_le_mul_of_nonneg_left hmain_nu.2.2 (pow_nonneg hw₀.le _)).trans
      (hw_nuInv_le p hp le_rfl)
  have hsum_w : w ^ (∑ i, p.2 i) * (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
      ∫ t in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2).sum ≤
      4 * sumC * IW := by
    rw [← List.sum_map_mul_left]
    have hterm : ∀ q ∈ LT, w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
        ∫ t in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2) ≤
        4 * (q.2.2.2.2 * Cq q.1) ^ 2 * IW := fun q hq ↦ by
      have hmem : (q.2.2.1, q.2.2.2.1) ∈ phaseMultiIndices d m :=
        mem_phaseMultiIndices.mpr ((hLT_prop q hq).2.trans hord)
      have h2 := hw_nuInv_le (q.2.2.1, q.2.2.2.1) hmem (hLT_prop q hq).1
      have hkn := (hlt_nu q hq).2.2
      have heq : w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
          ∫ t in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2) =
          (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) *
            ∫ t in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
                (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2) :=
        by ring
      rw [heq]
      calc (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) * ∫ t in (0 : ℝ)..T,
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ν z.2 *
              (guoDuhamelKernel d γ b (1 / 2)
                (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
          ≤ (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) * (4 * ∫ s in (0 : ℝ)..T,
              ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (ν z.2)⁻¹ *
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2)) := by
            gcongr
        _ = 4 * (q.2.2.2.2 * Cq q.1) ^ 2 * (w ^ (∑ i, p.2 i) * ∫ s in (0 : ℝ)..T,
              ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (ν z.2)⁻¹ *
                (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2) := by ring
        _ ≤ 4 * (q.2.2.2.2 * Cq q.1) ^ 2 * IW := by gcongr
    calc (LT.map fun q ↦ w ^ (∑ i, p.2 i) * ((q.2.2.2.2 * Cq q.1) ^ 2 *
          ∫ t in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)).sum
        ≤ (LT.map fun q ↦ 4 * (q.2.2.2.2 * Cq q.1) ^ 2 * IW).sum :=
          list_map_sum_le_op LT _ _ hterm
      _ = 4 * sumC * IW := by
          dsimp only [sumC]
          rw [show (LT.map fun q ↦ 4 * (q.2.2.2.2 * Cq q.1) ^ 2 * IW) =
              LT.map fun q ↦ (4 * IW) * (q.2.2.2.2 * Cq q.1) ^ 2 by
              refine List.map_congr_left fun q _ ↦ by ring]
          rw [List.sum_map_mul_left]; ring
  let M_nu : ℝ := ∫ t in (0 : ℝ)..T,
    ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), ν z.2 *
      (guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t z.1 z.2) ^ 2
  let S_nu : ℝ := (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 * ∫ t in (0 : ℝ)..T,
    ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      ν z.2 * (guoDuhamelKernel d γ b (1 / 2)
        (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2).sum
  calc w ^ (∑ i, p.2 i) * ∫ t in (0 : ℝ)..T, f_lhs t
      ≤ w ^ (∑ i, p.2 i) * ∫ t in (0 : ℝ)..T, g_rhs t :=
        mul_le_mul_of_nonneg_left hmono_t (pow_nonneg hw₀.le _)
    _ = (1 + (LT.length : ℝ)) *
          (w ^ (∑ i, p.2 i) * M_nu + w ^ (∑ i, p.2 i) * S_nu) := by
        rw [hg_eq]; ring
    _ ≤ (1 + (LT.length : ℝ)) * (IW + 4 * sumC * IW) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain_w hsum_w) (by positivity)
    _ = ((1 + (LT.length : ℝ)) * (1 + 4 * sumC)) * IW := by ring
    _ ≤ Cp * IW := mul_le_mul_of_nonneg_right (le_max_right _ _) hIW_nn

private lemma single_deriv_duhamel_wPhase_est (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ)
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ phaseMultiIndices d m) :
    ∃ Cp : ℝ, 1 ≤ Cp ∧
      ∀ {w T : ℝ}, 0 < w → w ≤ 1 → 0 ≤ T → T ≤ 1 →
      ∀ {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsDuhamelForcing d T F →
        (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ∀ q ∈ phaseMultiIndices d m,
          Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2) (volume.prod volume)) →
        (∀ q ∈ phaseMultiIndices d m, IntervalIntegrable (fun s ↦
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2) volume 0 T) →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2)
            (volume.prod volume) ∧
          w ^ (∑ i, p.2 i) * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2 ≤
            Cp * ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s)) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
          Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b z.2 *
              (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2)
            (volume.prod volume)) ∧
        IntervalIntegrable (fun t ↦
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b z.2 *
              (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2) volume 0 T ∧
        w ^ (∑ i, p.2 i) * ∫ t in (0 : ℝ)..T,
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b z.2 *
              (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2 ≤
          Cp * ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) := by
  obtain ⟨LT, hLT_prop, hLT_eq⟩ := phasePartialDeriv_guoS_split (d := d) hγ₀ hγ₁ b p.1 p.2
  have hC_q : ∀ q : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {τ : ℝ}, 0 ≤ τ → ∀ v,
        |velOnlyMultiDeriv q (fun w ↦ Real.exp (-τ * guoCollisionFreq d γ b w)) v| ≤
          C * Real.exp (-(τ * guoCollisionFreq d γ b v) / 2) := fun q ↦
    exists_velOnlyMultiDeriv_exp_neg_mul_nu_exp_half hd hγ₀ hγ₁ hb q
  choose Cq _ hCq_bd using hC_q
  refine ⟨max 1 ((1 + (LT.length : ℝ)) *
    (1 + 4 * (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2).sum)), le_max_left _ _, ?_⟩
  intro w T hw₀ hw₁ hT₀ hT₁ F hF hF_ae hF_ii
  have hord := mem_phaseMultiIndices.mp hp
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoCollisionFreq_pos_op hd hγ₀ hγ₁ hb
  have hcont_deriv : ∀ α' β' : Fin d → ℕ, ContinuousOn
      (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phasePartialDeriv α' β' (F r.1) r.2.1 r.2.2) (Set.Icc (0 : ℝ) T ×ˢ Set.univ) := by
    intro α' β'
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hmap : Continuous (fun q : ↥(Set.Icc (0 : ℝ) T ×ˢ (Set.univ :
          Set (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) ↦
        ((⟨q.1.1, q.2.1⟩ : Set.Icc (0 : ℝ) T), q.1.2)) :=
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact (hF.cont_deriv α' β').comp hmap
  have hcont_abs : ∀ α' β' : Fin d → ℕ, ContinuousOn
      (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        |phasePartialDeriv α' β' (F r.1) r.2.1 r.2.2|) (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
    fun α' β' ↦ (hcont_deriv α' β').abs
  have hF_ae_q := fun q (hq : q ∈ phaseMultiIndices d m) ↦ hF_ae.mono fun _ hs ↦ hs q hq
  have hF_ae_abs : ∀ q ∈ phaseMultiIndices d m,
      ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
        Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (|phasePartialDeriv q.1 q.2 (F s) z.1 z.2|) ^ 2) (volume.prod volume) :=
    fun q hq ↦ by simpa only [sq_abs] using hF_ae_q q hq
  have hF_ii_abs : ∀ q ∈ phaseMultiIndices d m,
      IntervalIntegrable (fun s ↦
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (|phasePartialDeriv q.1 q.2 (F s) z.1 z.2|) ^ 2) volume 0 T :=
    fun q hq ↦ by simpa only [sq_abs] using hF_ii q hq
  have hmain_l2 := fun {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) ↦
    duhamel_l2_est_ae hd hγ₀ hγ₁ hb hT₀ (hcont_deriv p.1 p.2) (hF_ae_q p hp) (hF_ii p hp) ht
  have hmain_nu := duhamel_nuInv_est_ae hd hγ₀ hγ₁ hb hT₀ (hcont_deriv p.1 p.2)
    (hF_ae_q p hp) (hF_ii p hp)
  have hlt_l2 : ∀ q ∈ LT, ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
        (volume.prod volume) ∧
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoDuhamelKernel d γ b (1 / 2)
          (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2 ≤
        2 * ∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ *
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2 :=
    fun q hq t ht ↦ by
      have hmem : (q.2.2.1, q.2.2.2.1) ∈ phaseMultiIndices d m :=
        mem_phaseMultiIndices.mpr ((hLT_prop q hq).2.trans hord)
      let Gq : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|
      have hG_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
          Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (guoCollisionFreq d γ b z.2)⁻¹ * (Gq s z.1 z.2) ^ 2) (volume.prod volume) :=
        hF_ae_abs (q.2.2.1, q.2.2.2.1) hmem
      have hG_ii : IntervalIntegrable (fun s ↦
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ * (Gq s z.1 z.2) ^ 2) volume 0 T :=
        hF_ii_abs (q.2.2.1, q.2.2.2.1) hmem
      have hker := duhamelKernel_l2_est_ae (G := Gq) hd hγ₀ hγ₁ hb hT₀
        (by norm_num : (0 : ℝ) < 1 / 2) (hcont_abs q.2.2.1 q.2.2.2.1) hG_ae hG_ii ht
      have hc1 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      have hker2 := hker.2
      rw [hc1] at hker2
      have hsq_eq :
          (∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ * (Gq s z.1 z.2) ^ 2) =
          ∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2 := by
        simp only [Gq, sq_abs]
      rw [hsq_eq] at hker2
      exact ⟨hker.1, hker2⟩
  have hlt_nu : ∀ q ∈ LT, (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoCollisionFreq d γ b z.2 *
          (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
        (volume.prod volume)) ∧
      IntervalIntegrable (fun t ↦
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b z.2 *
            (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2)
        volume 0 T ∧
      ∫ t in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b z.2 *
          (guoDuhamelKernel d γ b (1 / 2)
            (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t z.1 z.2) ^ 2 ≤
      4 * ∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b z.2)⁻¹ *
          (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2 :=
    fun q hq ↦ by
      have hmem : (q.2.2.1, q.2.2.2.1) ∈ phaseMultiIndices d m :=
        mem_phaseMultiIndices.mpr ((hLT_prop q hq).2.trans hord)
      let Gq : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|
      have hG_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
          Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (guoCollisionFreq d γ b z.2)⁻¹ * (Gq s z.1 z.2) ^ 2) (volume.prod volume) :=
        hF_ae_abs (q.2.2.1, q.2.2.2.1) hmem
      have hG_ii : IntervalIntegrable (fun s ↦
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ * (Gq s z.1 z.2) ^ 2) volume 0 T :=
        hF_ii_abs (q.2.2.1, q.2.2.2.1) hmem
      have hker := duhamelKernel_est_ae (G := Gq) hd hγ₀ hγ₁ hb hT₀
        (by norm_num : (0 : ℝ) < 1 / 2) (hcont_abs q.2.2.1 q.2.2.2.1) hG_ae hG_ii
      have hc2 : (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 := by norm_num
      have hker2 := hker.2.2
      rw [hc2] at hker2
      have hsq_eq :
          (∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ * (Gq s z.1 z.2) ^ 2) =
          ∫ s in (0 : ℝ)..T, ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) z.1 z.2) ^ 2 := by
        simp only [Gq, sq_abs]
      rw [hsq_eq] at hker2
      exact ⟨hker.1, hker.2.1, hker2⟩
  have hpt_bd : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → ∀ x v,
      (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) x v) ^ 2 ≤
        (1 + (LT.length : ℝ)) *
          ((guoDuhamel d γ b (fun s ↦ phasePartialDeriv p.1 p.2 (F s)) t x v) ^ 2 +
          List.sum (LT.map fun q ↦ (q.2.2.2.2 * Cq q.1) ^ 2 *
            (guoDuhamelKernel d γ b (1 / 2)
              (fun s y w ↦ |phasePartialDeriv q.2.2.1 q.2.2.2.1 (F s) y w|) t x v) ^ 2)) :=
    fun ht x v ↦ single_deriv_duhamel_pt_sq_le hγ₀ hγ₁ b p LT hLT_eq Cq hCq_bd hT₁ hF
      hcont_deriv ht x v
  have hw_ii : IntervalIntegrable (fun s ↦ wPhaseNuInvNormSq d γ b w m (F s)) volume 0 T := by
    simp_rw [wPhaseNuInvNormSq_def]
    have hfun : (fun s ↦ ∑ p ∈ phaseMultiIndices d m, (w ^ ∑ i, p.2 i) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 (F s) q.1 q.2) ^ 2) =
        ∑ p ∈ phaseMultiIndices d m, fun s ↦ (w ^ ∑ i, p.2 i) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv p.1 p.2 (F s) q.1 q.2) ^ 2 := by
      ext s; simp
    rw [hfun]; exact IntervalIntegrable.sum _ fun q hq ↦ (hF_ii q hq).const_mul _
  have hw_nuInv_le : ∀ q ∈ phaseMultiIndices d m, ∑ i, q.2 i ≤ ∑ i, p.2 i →
      w ^ (∑ i, p.2 i) * ∫ s in (0 : ℝ)..T,
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2 ≤
        ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) := fun q hq hq_le ↦ by
    have hpow := pow_le_pow_of_le_one hw₀.le hw₁ hq_le
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T,
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2 :=
      intervalIntegral.integral_nonneg hT₀ fun s _ ↦ integral_nonneg fun z ↦
        mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _)
    calc w ^ (∑ i, p.2 i) * ∫ s in (0 : ℝ)..T,
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2
        ≤ w ^ (∑ i, q.2 i) * ∫ s in (0 : ℝ)..T,
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow hint_nn
      _ = ∫ s in (0 : ℝ)..T, w ^ (∑ i, q.2 i) *
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2 :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) := by
          refine intervalIntegral.integral_mono_on hT₀ ((hF_ii q hq).const_mul _) hw_ii
            fun s _ ↦ ?_
          rw [wPhaseNuInvNormSq_def]
          exact Finset.single_le_sum
            (f := fun r : (Fin d → ℕ) × (Fin d → ℕ) ↦ w ^ (∑ i, r.2 i) *
              ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (guoCollisionFreq d γ b q.2)⁻¹ * (phasePartialDeriv r.1 r.2 (F s) q.1 q.2) ^ 2)
            (fun r _ ↦ mul_nonneg (pow_nonneg hw₀.le _)
              (integral_nonneg fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _)))
            hq
  have hLT_le := fun q hq ↦ And.intro (hLT_prop q hq).1.le (hLT_prop q hq).2
  exact ⟨fun t ht ↦ single_deriv_duhamel_l2_part hd hγ₀ hγ₁ hb m p hp LT hLT_le Cq
      hw₀ hT₀ hF hpt_bd hmain_l2 hlt_l2 hw_nuInv_le ht,
    single_deriv_duhamel_nu_part hd hγ₀ hγ₁ hb m p hp LT hLT_le Cq
      hw₀ hT₀ hF hpt_bd hmain_nu hlt_nu hw_nuInv_le⟩

lemma exists_duhamel_wPhase_est (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ) :
    ∃ CD : ℝ, 1 ≤ CD ∧
      ∀ {w T : ℝ}, 0 < w → w ≤ 1 → 0 ≤ T → T ≤ 1 →
      ∀ {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsDuhamelForcing d T F →
        (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), ∀ q ∈ phaseMultiIndices d m,
          Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2) (volume.prod volume)) →
        (∀ q ∈ phaseMultiIndices d m, IntervalIntegrable (fun s ↦
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv q.1 q.2 (F s) z.1 z.2) ^ 2) volume 0 T) →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          (∀ p ∈ phaseMultiIndices d m,
            Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2)
              (volume.prod volume)) ∧
          wPhaseNormSq d w m (guoDuhamel d γ b F t) ≤
            CD * ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s)) ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
          HasPhaseNuNorm d γ b m (guoDuhamel d γ b F t)) ∧
        IntervalIntegrable (fun t ↦ wPhaseNuNormSq d γ b w m (guoDuhamel d γ b F t))
          volume 0 T ∧
        (∫ t in (0 : ℝ)..T, wPhaseNuNormSq d γ b w m (guoDuhamel d γ b F t)) ≤
          CD * ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) := by
  have hsingle : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d m },
      ∃ Cp : ℝ, 1 ≤ Cp ∧ _ :=
    fun p ↦ single_deriv_duhamel_wPhase_est hd hγ₀ hγ₁ hb m p.1 p.2
  classical
  choose Cp hCp1 hCp using hsingle
  let CD : ℝ := max 1 (∑ p : { q // q ∈ phaseMultiIndices d m }, Cp p)
  refine ⟨CD, le_max_left _ _, fun {w T} hw₀ hw₁ hT₀ hT₁ {F} hF hF_ae hF_ii ↦ ?_⟩
  have hIW_nn : 0 ≤ ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) :=
    intervalIntegral.integral_nonneg hT₀ fun s _ ↦
      wPhaseNuInvNormSq_nonneg hd hγ₀ hγ₁ hb hw₀.le m (F s)
  refine ⟨fun t ht ↦ ⟨fun p hp ↦
      ((hCp ⟨p, hp⟩ hw₀ hw₁ hT₀ hT₁ hF hF_ae hF_ii).1 t ht).1, ?_⟩, ?_, ?_, ?_⟩
  · rw [wPhaseNormSq_def, ← Finset.sum_coe_sort (phaseMultiIndices d m)]
    calc ∑ p : { q // q ∈ phaseMultiIndices d m }, w ^ (∑ i, p.1.2 i) *
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (phasePartialDeriv p.1.1 p.1.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2
        ≤ ∑ p : { q // q ∈ phaseMultiIndices d m },
            Cp p * ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) :=
          Finset.sum_le_sum fun p _ ↦
            ((hCp p hw₀ hw₁ hT₀ hT₁ hF hF_ae hF_ii).1 t ht).2
      _ = (∑ p : { q // q ∈ phaseMultiIndices d m }, Cp p) *
            ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) := by
          rw [← Finset.sum_mul]
      _ ≤ CD * ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hIW_nn
  · have hae_p : ∀ p : { q // q ∈ phaseMultiIndices d m },
        ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
          Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b z.2 *
              (phasePartialDeriv p.1.1 p.1.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2)
            (volume.prod volume) :=
      fun p ↦ (hCp p hw₀ hw₁ hT₀ hT₁ hF hF_ae hF_ii).2.1
    rw [← Filter.eventually_all] at hae_p
    filter_upwards [hae_p] with t ht p hp
    exact ht ⟨p, hp⟩
  · simp_rw [wPhaseNuNormSq_def]
    have hfun : (fun t ↦ ∑ p ∈ phaseMultiIndices d m, (w ^ ∑ i, p.2 i) *
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), guoCollisionFreq d γ b z.2 *
            (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2) =
        ∑ p ∈ phaseMultiIndices d m, fun t ↦ (w ^ ∑ i, p.2 i) *
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), guoCollisionFreq d γ b z.2 *
            (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2 := by
      ext t; simp
    rw [hfun]
    exact IntervalIntegrable.sum _ fun p hp ↦
      ((hCp ⟨p, hp⟩ hw₀ hw₁ hT₀ hT₁ hF hF_ae hF_ii).2.2.1).const_mul _
  · have hii_p : ∀ p ∈ phaseMultiIndices d m, IntervalIntegrable (fun t ↦
        w ^ (∑ i, p.2 i) * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b z.2 *
            (phasePartialDeriv p.1 p.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2) volume 0 T :=
      fun p hp ↦ ((hCp ⟨p, hp⟩ hw₀ hw₁ hT₀ hT₁ hF hF_ae hF_ii).2.2.1).const_mul _
    simp_rw [wPhaseNuNormSq_def]
    rw [intervalIntegral_finset_sum_op (phaseMultiIndices d m) _ hii_p,
      ← Finset.sum_coe_sort (phaseMultiIndices d m)]
    calc ∑ p : { q // q ∈ phaseMultiIndices d m }, ∫ t in (0 : ℝ)..T,
          w ^ (∑ i, p.1.2 i) * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            guoCollisionFreq d γ b z.2 *
              (phasePartialDeriv p.1.1 p.1.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2
        = ∑ p : { q // q ∈ phaseMultiIndices d m },
            w ^ (∑ i, p.1.2 i) * ∫ t in (0 : ℝ)..T,
              ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b z.2 *
                  (phasePartialDeriv p.1.1 p.1.2 (guoDuhamel d γ b F t) z.1 z.2) ^ 2 :=
          Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_const_mul _ _
      _ ≤ ∑ p : { q // q ∈ phaseMultiIndices d m },
            Cp p * ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) :=
          Finset.sum_le_sum fun p _ ↦
            (hCp p hw₀ hw₁ hT₀ hT₁ hF hF_ae hF_ii).2.2.2
      _ = (∑ p : { q // q ∈ phaseMultiIndices d m }, Cp p) *
            ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) := by
          rw [← Finset.sum_mul]
      _ ≤ CD * ∫ s in (0 : ℝ)..T, wPhaseNuInvNormSq d γ b w m (F s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hIW_nn

end PicardDuhamelBounds

section PicardLinearKBounds

variable {d : ℕ}

lemma exists_guoLinearK_wPhaseNuInv_est (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ C_K : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ 0 ≤ C_K ∧
      ∀ {w : ℝ}, 0 < w → w ≤ w₀ →
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ H → (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
        HasPhaseNuNorm d γ b m H →
        (∀ p ∈ phaseMultiIndices d m,
          Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (guoCollisionFreq d γ b z.2)⁻¹ *
              (phasePartialDeriv p.1 p.2 (fun y u ↦ guoLinearK d γ b (H y) u) z.1 z.2) ^ 2)
            (volume.prod volume)) ∧
        wPhaseNuInvNormSq d γ b w m (fun y u ↦ guoLinearK d γ b (H y) u) ≤
          ε * wPhaseNuNormSq d γ b w m H + C_K * wPhaseNormSq d w m H := by
  let ε₁ : ℝ := Real.sqrt (ε / 8)
  have hε₁_pos : 0 < ε₁ := Real.sqrt_pos.mpr (by linarith)
  have hε₁_sq : 4 * ε₁ ^ 2 = ε / 2 := by
    rw [Real.sq_sqrt (by linarith)]; ring
  obtain ⟨Km, C_Km, hCKm_nn, hKm⟩ :=
    exists_phase_guoLinearK_finrank_split hd hγ₀ hγ₁ hb hε₁_pos
  have hcomm_p : ∀ p : { q : (Fin d → ℕ) × (Fin d → ℕ) // q ∈ phaseMultiIndices d m },
      ∃ (L_K : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ))) (C_comm : ℝ),
        (∀ t ∈ L_K, ∑ i, t.2.2 i < ∑ i, p.1.2 i) ∧ 0 ≤ C_comm ∧ _ := fun p ↦
    exists_phasePartialDeriv_guoLinearK_comm_bound hd hγ₀ hγ₁ hb p.1.2
  classical
  choose L_K C_comm hLK_lt hCcomm_nn hcomm using hcomm_p
  let C_tot : ℝ := 2 * ∑ p : { q // q ∈ phaseMultiIndices d m },
    C_comm p * ((L_K p).toFinset.card : ℝ)
  have hCtot_nn : 0 ≤ C_tot := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hCcomm_nn p) (Nat.cast_nonneg _))
  let w₀ : ℝ := min 1 ((ε / 2) / (C_tot + 1))
  have hw₀_pos : 0 < w₀ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hw₀_le1 : w₀ ≤ 1 := min_le_left _ _
  refine ⟨w₀, 4 * C_Km, hw₀_pos, hw₀_le1, by positivity,
    fun {w} hw_pos hw_le {H} hH_sm hH_fin hH_nu ↦ ?_⟩
  have hw_le1 : w ≤ 1 := hw_le.trans hw₀_le1
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoCollisionFreq_pos_op hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hKH_sm : IsPhaseSmooth d ∞ (fun y u ↦ guoLinearK d γ b (H y) u) :=
    isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hH_sm hH_fin
  have hp_est : ∀ p : { q // q ∈ phaseMultiIndices d m },
      Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b z.2)⁻¹ *
          (phasePartialDeriv p.1.1 p.1.2 (fun y u ↦ guoLinearK d γ b (H y) u) z.1 z.2) ^ 2)
        (volume.prod volume) ∧
      w ^ (∑ i, p.1.2 i) * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (guoCollisionFreq d γ b z.2)⁻¹ *
          (phasePartialDeriv p.1.1 p.1.2 (fun y u ↦ guoLinearK d γ b (H y) u) z.1 z.2) ^ 2 ≤
        (ε / 2) * (w ^ (∑ i, p.1.2 i) *
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              guoCollisionFreq d γ b z.2 * (phasePartialDeriv p.1.1 p.1.2 H z.1 z.2) ^ 2) +
          4 * C_Km * (w ^ (∑ i, p.1.2 i) *
            ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              (phasePartialDeriv p.1.1 p.1.2 H z.1 z.2) ^ 2) +
          2 * C_comm p * ((L_K p).toFinset.card : ℝ) *
            (w * wPhaseNuNormSq d γ b w m H) := fun p ↦ by
    have hord := mem_phaseMultiIndices.mp p.2
    let W := phasePartialDeriv p.1.1 p.1.2 H
    have hW_bd : HasPhaseBoundedDerivs d 0 W :=
      (hasPhaseBoundedDerivs_of_infty hH_sm hH_fin _).phasePartialDeriv_bdd p.1.1 p.1.2
    have hW_nu : HasPhaseNuNorm d γ b 0 W := fun q hq ↦ by
      have hq0 := mem_phaseMultiIndices.mp hq
      have hqa : q.1 = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, q.1 i = 0)) i (Finset.mem_univ i)
      have hqb : q.2 = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, q.2 i = 0)) i (Finset.mem_univ i)
      have heq : (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b z.2 * (phasePartialDeriv q.1 q.2 W z.1 z.2) ^ 2) =
          fun z ↦ guoCollisionFreq d γ b z.2 *
            (phasePartialDeriv p.1.1 p.1.2 H z.1 z.2) ^ 2 := by
        ext z; rw [hqa, hqb, phasePartialDeriv_zero_zero]
      rw [heq]
      exact hH_nu p.1 p.2
    have hW_sq : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (W z.1 z.2) ^ 2) (volume.prod volume) :=
      integrable_sq_phasePartialDeriv_of_enorm (hH_sm.of_infty) (hH_fin m) hord
    obtain ⟨_, hKm_int, hKm_bd, hdiff_int, hdiff_bd⟩ := hKm hW_bd hW_nu hW_sq
    have hH_nu_p : HasPhaseNuNorm d γ b (∑ i, p.1.1 i + ∑ i, p.1.2 i) H := fun q hq ↦
      hH_nu q (mem_phaseMultiIndices.mpr ((mem_phaseMultiIndices.mp hq).trans hord))
    obtain ⟨hrem_eq, hrem_int, hrem_bd⟩ := hcomm p p.1.1 hH_sm hH_fin hH_nu_p
    let rem : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦
      ((L_K p).map fun t ↦ guoKSplit d γ b
        (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
        (phasePartialDeriv p.1.1 t.2.2 H x) v).sum
    let ν := guoCollisionFreq d γ b
    have hMaj : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        4 * ((ν z.2)⁻¹ * (guoLinearK d γ b (W z.1) z.2 - Km (W z.1) z.2) ^ 2 +
          (ν z.2)⁻¹ * (Km (W z.1) z.2) ^ 2) +
          2 * ((ν z.2)⁻¹ * (rem z.1 z.2) ^ 2)) (volume.prod volume) :=
      ((hdiff_int.add hKm_int).const_mul 4).add (hrem_int.const_mul 2)
    have hle_pt : ∀ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (ν z.2)⁻¹ * (phasePartialDeriv p.1.1 p.1.2
          (fun y u ↦ guoLinearK d γ b (H y) u) z.1 z.2) ^ 2 ≤
        4 * ((ν z.2)⁻¹ * (guoLinearK d γ b (W z.1) z.2 - Km (W z.1) z.2) ^ 2 +
          (ν z.2)⁻¹ * (Km (W z.1) z.2) ^ 2) +
          2 * ((ν z.2)⁻¹ * (rem z.1 z.2) ^ 2) := fun z ↦ by
      rw [hrem_eq z.1 z.2]
      have hinv : 0 ≤ (ν z.2)⁻¹ := inv_nonneg.mpr (hν_pos z.2).le
      have hsp : guoLinearK d γ b (W z.1) z.2 + rem z.1 z.2 =
          ((guoLinearK d γ b (W z.1) z.2 - Km (W z.1) z.2) + Km (W z.1) z.2) + rem z.1 z.2 := by
        ring
      rw [hsp]
      have hsq : (((guoLinearK d γ b (W z.1) z.2 - Km (W z.1) z.2) + Km (W z.1) z.2) +
            rem z.1 z.2) ^ 2 ≤
          4 * ((guoLinearK d γ b (W z.1) z.2 - Km (W z.1) z.2) ^ 2 + (Km (W z.1) z.2) ^ 2) +
            2 * (rem z.1 z.2) ^ 2 := by
        nlinarith [sq_nonneg ((guoLinearK d γ b (W z.1) z.2 - Km (W z.1) z.2) +
            Km (W z.1) z.2 - rem z.1 z.2),
          sq_nonneg ((guoLinearK d γ b (W z.1) z.2 - Km (W z.1) z.2) - Km (W z.1) z.2)]
      nlinarith
    have hAem : AEStronglyMeasurable
        (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (ν z.2)⁻¹ * (phasePartialDeriv p.1.1 p.1.2
            (fun y u ↦ guoLinearK d γ b (H y) u) z.1 z.2) ^ 2) (volume.prod volume) := by
      have hc1 : Continuous (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (ν z.2)⁻¹) :=
        (hν_cont.comp continuous_snd).inv₀ fun z ↦ (hν_pos z.2).ne'
      have hc2 := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1.1 p.1.2
        hKH_sm.of_infty).continuous
      exact (hc1.mul (hc2.pow 2)).aestronglyMeasurable
    have hInt : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (ν z.2)⁻¹ * (phasePartialDeriv p.1.1 p.1.2
          (fun y u ↦ guoLinearK d γ b (H y) u) z.1 z.2) ^ 2) (volume.prod volume) :=
      hMaj.mono' hAem (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos z.2).le) (sq_nonneg _))]
        exact hle_pt z)
    refine ⟨hInt, ?_⟩
    have hmono := integral_mono hInt hMaj hle_pt
    rw [← Measure.volume_eq_prod] at hdiff_int hKm_int hrem_int hMaj hInt hmono
    have h12 : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        4 * ((ν z.2)⁻¹ * (guoLinearK d γ b (W z.1) z.2 - Km (W z.1) z.2) ^ 2 +
          (ν z.2)⁻¹ * (Km (W z.1) z.2) ^ 2)) volume := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (hdiff_int.add hKm_int).const_mul 4
    have h3 : Integrable (fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * ((ν z.2)⁻¹ * (rem z.1 z.2) ^ 2)) volume := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hrem_int.const_mul 2
    rw [integral_add h12 h3, integral_const_mul, integral_add hdiff_int hKm_int,
      integral_const_mul] at hmono
    have hsum_t : w ^ (∑ i, p.1.2 i) * ∑ t ∈ (L_K p).toFinset,
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ν z.2 * (phasePartialDeriv p.1.1 t.2.2 H z.1 z.2) ^ 2 ≤
        ((L_K p).toFinset.card : ℝ) * (w * wPhaseNuNormSq d γ b w m H) := by
      rw [Finset.mul_sum]
      have hle_t : ∀ t ∈ (L_K p).toFinset,
          w ^ (∑ i, p.1.2 i) * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ν z.2 * (phasePartialDeriv p.1.1 t.2.2 H z.1 z.2) ^ 2 ≤
          w * wPhaseNuNormSq d γ b w m H := fun t ht ↦ by
        have hlt := hLK_lt p t (List.mem_toFinset.mp ht)
        have hpow : w ^ (∑ i, p.1.2 i) ≤ w ^ (∑ i, t.2.2 i + 1) :=
          pow_le_pow_of_le_one hw_pos.le hw_le1 hlt
        have hmem_t : (p.1.1, t.2.2) ∈ phaseMultiIndices d m := by
          rw [mem_phaseMultiIndices]; dsimp only at hord hlt ⊢; omega
        have hsingle : w ^ (∑ i, t.2.2 i) *
              ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                ν z.2 * (phasePartialDeriv p.1.1 t.2.2 H z.1 z.2) ^ 2 ≤
            wPhaseNuNormSq d γ b w m H := by
          rw [wPhaseNuNormSq_def]
          exact Finset.single_le_sum
            (f := fun r : (Fin d → ℕ) × (Fin d → ℕ) ↦ w ^ (∑ i, r.2 i) *
              ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                ν z.2 * (phasePartialDeriv r.1 r.2 H z.1 z.2) ^ 2)
            (fun r _ ↦ mul_nonneg (pow_nonneg hw_pos.le _)
              (integral_nonneg fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                mul_nonneg (hν_pos z.2).le (sq_nonneg _))) hmem_t
        have hint_nn : 0 ≤ ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ν z.2 * (phasePartialDeriv p.1.1 t.2.2 H z.1 z.2) ^ 2 :=
          integral_nonneg fun z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            mul_nonneg (hν_pos z.2).le (sq_nonneg _)
        calc w ^ (∑ i, p.1.2 i) * ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              ν z.2 * (phasePartialDeriv p.1.1 t.2.2 H z.1 z.2) ^ 2
            ≤ w ^ (∑ i, t.2.2 i + 1) *
                ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  ν z.2 * (phasePartialDeriv p.1.1 t.2.2 H z.1 z.2) ^ 2 :=
              mul_le_mul_of_nonneg_right hpow hint_nn
          _ = w * (w ^ (∑ i, t.2.2 i) *
                ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                  ν z.2 * (phasePartialDeriv p.1.1 t.2.2 H z.1 z.2) ^ 2) := by
              rw [pow_succ]; ring
          _ ≤ w * wPhaseNuNormSq d γ b w m H := mul_le_mul_of_nonneg_left hsingle hw_pos.le
      exact (Finset.sum_le_sum hle_t).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hw_nn : 0 ≤ w ^ (∑ i, p.1.2 i) := pow_nonneg hw_pos.le _
    dsimp only [ν] at hmono hsum_t
    let A : ℝ := ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b z.2 * (W z.1 z.2) ^ 2
    let B : ℝ := ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (W z.1 z.2) ^ 2
    let C : ℝ := ∑ t ∈ (L_K p).toFinset,
      ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b z.2 * (phasePartialDeriv p.1.1 t.2.2 H z.1 z.2) ^ 2
    have hmono2 : ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv p.1.1 p.1.2
            (fun y u ↦ guoLinearK d γ b (H y) u) z.1 z.2) ^ 2 ≤
        4 * (ε₁ ^ 2 * A + C_Km * B) + 2 * (C_comm p * C) :=
      hmono.trans (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add hdiff_bd hKm_bd) (by norm_num))
        (mul_le_mul_of_nonneg_left hrem_bd zero_le_two))
    calc w ^ (∑ i, p.1.2 i) *
          ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv p.1.1 p.1.2
              (fun y u ↦ guoLinearK d γ b (H y) u) z.1 z.2) ^ 2
        ≤ w ^ (∑ i, p.1.2 i) * (4 * (ε₁ ^ 2 * A + C_Km * B) + 2 * (C_comm p * C)) :=
          mul_le_mul_of_nonneg_left hmono2 hw_nn
      _ = (4 * ε₁ ^ 2) * (w ^ (∑ i, p.1.2 i) * A) +
          4 * C_Km * (w ^ (∑ i, p.1.2 i) * B) +
          2 * C_comm p * (w ^ (∑ i, p.1.2 i) * C) := by ring
      _ ≤ (ε / 2) * (w ^ (∑ i, p.1.2 i) * A) +
          4 * C_Km * (w ^ (∑ i, p.1.2 i) * B) +
          2 * C_comm p * ((L_K p).toFinset.card : ℝ) *
            (w * wPhaseNuNormSq d γ b w m H) := by
          rw [hε₁_sq, mul_assoc (2 * C_comm p)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_t
            (mul_nonneg zero_le_two (hCcomm_nn p)))
  refine ⟨fun p hp ↦ (hp_est ⟨p, hp⟩).1, ?_⟩
  rw [wPhaseNuInvNormSq_def, ← Finset.sum_coe_sort (phaseMultiIndices d m)]
  calc ∑ p : { q // q ∈ phaseMultiIndices d m }, w ^ (∑ i, p.1.2 i) *
        ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (guoCollisionFreq d γ b z.2)⁻¹ * (phasePartialDeriv p.1.1 p.1.2
            (fun y u ↦ guoLinearK d γ b (H y) u) z.1 z.2) ^ 2
      ≤ ∑ p : { q // q ∈ phaseMultiIndices d m },
          ((ε / 2) * (w ^ (∑ i, p.1.2 i) *
              ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                guoCollisionFreq d γ b z.2 * (phasePartialDeriv p.1.1 p.1.2 H z.1 z.2) ^ 2) +
            4 * C_Km * (w ^ (∑ i, p.1.2 i) *
              ∫ z : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                (phasePartialDeriv p.1.1 p.1.2 H z.1 z.2) ^ 2) +
            2 * C_comm p * ((L_K p).toFinset.card : ℝ) * (w * wPhaseNuNormSq d γ b w m H)) :=
        Finset.sum_le_sum fun p _ ↦ (hp_est p).2
    _ = (ε / 2) * wPhaseNuNormSq d γ b w m H + (4 * C_Km) * wPhaseNormSq d w m H +
          (w * C_tot) * wPhaseNuNormSq d γ b w m H := by
        have hC_sum : (∑ p : { q // q ∈ phaseMultiIndices d m },
            2 * C_comm p * ((L_K p).toFinset.card : ℝ)) = C_tot := by
          dsimp only [C_tot]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hC_sum]
        rw [wPhaseNuNormSq_def, wPhaseNormSq_def, ← Finset.sum_coe_sort (phaseMultiIndices d m),
          ← Finset.sum_coe_sort (phaseMultiIndices d m)]
        ring
    _ ≤ (ε / 2) * wPhaseNuNormSq d γ b w m H + (4 * C_Km) * wPhaseNormSq d w m H +
          (ε / 2) * wPhaseNuNormSq d γ b w m H := by
        have hwc : w * C_tot ≤ ε / 2 := by
          have hw_div : w ≤ (ε / 2) / (C_tot + 1) := hw_le.trans (min_le_right _ _)
          have hC1 : 0 < C_tot + 1 := by linarith
          calc w * C_tot ≤ ((ε / 2) / (C_tot + 1)) * C_tot :=
                mul_le_mul_of_nonneg_right hw_div hCtot_nn
            _ = (ε / 2) * (C_tot / (C_tot + 1)) := by ring
            _ ≤ (ε / 2) * 1 := by gcongr; rw [div_le_one hC1]; linarith
            _ = ε / 2 := mul_one _
        gcongr; exact wPhaseNuNormSq_nonneg hd hγ₀ hγ₁ hb hw_pos.le m H
    _ = ε * wPhaseNuNormSq d γ b w m H + (4 * C_Km) * wPhaseNormSq d w m H := by ring

end PicardLinearKBounds

end MeasureTheory
