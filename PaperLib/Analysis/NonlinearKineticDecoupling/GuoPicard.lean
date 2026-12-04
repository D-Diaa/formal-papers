/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoPicardSub

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# $H^\infty$ Picard Iteration Bounds and $C^\infty$ Limit Passage

1. Contractive recurrence decay (`tendsto_zero_of_rec_contraction_add`) and dense
   good-node partition construction (`exists_good_point_Ioo`, `exists_good_partition_Icc`).
2. Uniform $C^\infty$ limit passage on $\mathbb{T}^d \times \mathbb{R}^d$
   (`isPhaseSmooth_infty_of_unif_cauchy`).
3. Duhamel–Picard iteration sequence (`picardSeq`, `picardSeq_succ`) and uniform
   higher-order $H^{N + k}$ bounds and Cauchy convergence (`exists_picardSeq_bounds`).
-/

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace PaperLib.Analysis.NonlinearKineticDecoupling

section PicardLocalHelpers

/-- If a nonnegative sequence `D` satisfies the contractive recurrence inequality
`D (r + 1) ≤ q * D r + E r` with `q ∈ [0, 1)` and `E r → 0`, then `D r → 0`. -/
public lemma tendsto_zero_of_rec_contraction_add {D E : ℕ → ℝ} {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hD_nn : ∀ r, 0 ≤ D r)
    (hE_lim : Tendsto E atTop (nhds 0))
    (hrec : ∀ r, D (r + 1) ≤ q * D r + E r) :
    Tendsto D atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  obtain ⟨N₀, hN₀⟩ :=
    (Metric.tendsto_atTop.mp hE_lim) ((1 - q) * ε / 2) (by positivity)
  have hE_bd : ∀ r ≥ N₀, E r ≤ (1 - q) * ε / 2 := fun r hr ↦ by
    have h := hN₀ r hr
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self (E r)).trans h.le
  have htail : ∀ m : ℕ, D (N₀ + m) ≤ q ^ m * D N₀ + ε / 2 := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ m ih =>
      rw [← add_assoc]
      have hEm := hE_bd (N₀ + m) (Nat.le_add_right N₀ m)
      calc D (N₀ + m + 1)
          ≤ q * D (N₀ + m) + E (N₀ + m) := hrec (N₀ + m)
        _ ≤ q * (q ^ m * D N₀ + ε / 2) + (1 - q) * ε / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih hq₀) hEm
        _ = q ^ (m + 1) * D N₀ + ε / 2 := by rw [pow_succ']; ring
  have hgeom : Tendsto (fun m : ℕ ↦ q ^ m * D N₀) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const (D N₀)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hgeom) (ε / 2) (by linarith)
  refine ⟨N₀ + M, fun r hr ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N₀ M) hr)
  have hm_ge : M ≤ m := by omega
  have hgm := hM m hm_ge
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg hq₀ m) (hD_nn N₀))] at hgm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD_nn (N₀ + m))]
  linarith [htail m]

/-- An almost-everywhere property on `(0, T]` holds at some point of every nondegenerate
open subinterval `(a, b) ⊆ [0, T]`. -/
public lemma exists_good_point_Ioo {T : ℝ} {good : ℝ → Prop}
    (hgood : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), good t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∃ t ∈ Set.Ioo a b, good t := by
  have hsub : Set.Ioo a b ⊆ Set.Ioc 0 T := fun x hx ↦ ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
  have hpos : 0 < volume.restrict (Set.Ioc 0 T) (Set.Ioo a b) := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  by_contra hnone
  push Not at hnone
  have hnull : volume.restrict (Set.Ioc 0 T) (Set.Ioo a b) = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hgood)
    exact fun hg ↦ hnone t ht hg
  exact hpos.ne' hnull

private lemma exists_good_partition_aux {T δ : ℝ} (hδ : 0 < δ)
    {good : ℝ → Prop}
    (hgood_dens : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → ∃ t ∈ Set.Ioo a b, good t) :
    ∀ m : ℕ, ∀ a : ℝ, 0 ≤ a → a ≤ T → T - a ≤ (m : ℝ) * (δ / 2) →
      ∃ K : ℕ, ∃ t : Fin (K + 1) → ℝ,
        t 0 = a ∧ t ⟨K, Nat.lt_succ_self K⟩ = T ∧
        (∀ i : Fin K, t i.castSucc < t i.succ) ∧
        (∀ i : Fin K, t i.succ - t i.castSucc ≤ δ) ∧
        (∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → good (t i)) := by
  intro m
  induction m with
  | zero =>
    intro a _ haT hle
    have ha_eq : a = T := by linarith
    refine ⟨0, fun _ ↦ T, ha_eq.symm, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    intro i hi0 hiK
    omega
  | succ m ih =>
    intro a ha0 haT hle
    by_cases ha_eq : a = T
    · refine ⟨0, fun _ ↦ T, ha_eq.symm, rfl,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      intro i hi0 _
      omega
    · have ha_lt : a < T := lt_of_le_of_ne haT ha_eq
      by_cases hstep : T - a ≤ δ
      · refine ⟨1, ![a, T], rfl, rfl, fun i ↦ ?_, fun i ↦ ?_, fun i hi0 hi1 ↦ ?_⟩
        · fin_cases i; exact ha_lt
        · fin_cases i; exact hstep
        · omega
      · have hδ_lt : δ < T - a := lt_of_not_ge hstep
        obtain ⟨t₁, ht₁_mem, ht₁_good⟩ :=
          hgood_dens (a + δ / 2) (a + δ) (by linarith) (by linarith) (by linarith)
        have ht₁_gt : a < t₁ := by linarith [ht₁_mem.1]
        have ht₁_leT : t₁ ≤ T := by linarith [ht₁_mem.2]
        have ht₁_step : t₁ - a ≤ δ := by linarith [ht₁_mem.2]
        have ht₁_rem : T - t₁ ≤ (m : ℝ) * (δ / 2) := by
          have hm1 : ((m + 1 : ℕ) : ℝ) * (δ / 2) = (m : ℝ) * (δ / 2) + δ / 2 := by
            push_cast; ring
          linarith [ht₁_mem.1]
        obtain ⟨K', t', ht'0, ht'K, ht'inc, ht'step, ht'good⟩ :=
          ih t₁ (by linarith) ht₁_leT ht₁_rem
        refine ⟨K' + 1, Fin.cons a t', rfl, ?_, ?_, ?_, ?_⟩
        · simpa [Fin.cons] using ht'K
        · intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one]
            rw [ht'0]
            exact ht₁_gt
          · simpa only [Fin.castSucc_succ, Fin.cons_succ] using ht'inc j
        · intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one]
            rw [ht'0]
            exact ht₁_step
          · simpa only [Fin.castSucc_succ, Fin.cons_succ] using ht'step j
        · intro i hi0 hiK
          refine Fin.cases (fun h ↦ by simp at h) (fun j hj0 hjK ↦ ?_) i hi0 hiK
          simp only [Fin.cons_succ]
          by_cases hjz : j.1 = 0
          · have hj0' : j = 0 := Fin.ext hjz
            subst hj0'
            rw [ht'0]
            exact ht₁_good
          · exact ht'good j (Nat.pos_of_ne_zero hjz) (by simpa using hjK)

/-- Given an almost-everywhere property on `(0, T]` and mesh size `δ > 0`, constructs a
strictly increasing partition `0 = t₀ < t₁ < ⋯ < t_K = T` with step size at most `δ`
whose strictly interior nodes all satisfy `good`. -/
public lemma exists_good_partition_Icc {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {good : ℝ → Prop}
    (hgood : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), good t) :
    ∃ K : ℕ, 0 < K ∧ ∃ t : Fin (K + 1) → ℝ,
      t 0 = 0 ∧ t ⟨K, Nat.lt_succ_self K⟩ = T ∧
      (∀ i : Fin K, t i.castSucc < t i.succ) ∧
      (∀ i : Fin K, t i.succ - t i.castSucc ≤ δ) ∧
      (∀ i : Fin (K + 1), 0 < i.1 → i.1 < K → good (t i)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (T / (δ / 2))
  have hm_bd : T - 0 ≤ (m : ℝ) * (δ / 2) := by
    have hδ2 : 0 < δ / 2 := by positivity
    have h1 := (div_lt_iff₀ hδ2).mp hm
    linarith
  obtain ⟨K, t, ht0, htK, hinc, hstep, hgd⟩ :=
    exists_good_partition_aux hδ
      (fun a b ha hab hb ↦ exists_good_point_Ioo hgood ha hab hb) m 0 le_rfl hT.le hm_bd
  have hK_pos : 0 < K := by
    by_contra hK0
    have hK_eq : K = 0 := by omega
    subst hK_eq
    have : t 0 = T := htK
    linarith
  exact ⟨K, hK_pos, t, ht0, htK, hinc, hstep, hgd⟩

end PicardLocalHelpers

section UnifSmoothLimit

private noncomputable def phaseCoordCLM (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap

private lemma phaseCoordCLM_apply (d : ℕ) (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    phaseCoordCLM d i v = v i := rfl

private noncomputable def liftTorusProj (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (phaseCoordCLM d i).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

private noncomputable def liftVelProj (d : ℕ) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (phaseCoordCLM d j).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

private lemma liftTorusProj_apply (d : ℕ) (i : Fin d)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    liftTorusProj d i q = q.1 i := rfl

private lemma liftVelProj_apply (d : ℕ) (j : Fin d)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    liftVelProj d j q = q.2 j := rfl

private lemma norm_liftTorusProj_le (d : ℕ) (i : Fin d) : ‖liftTorusProj d i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul, liftTorusProj_apply, Real.norm_eq_abs]
  exact (PiLp.norm_apply_le q.1 i).trans (norm_fst_le q)

private lemma norm_liftVelProj_le (d : ℕ) (j : Fin d) : ‖liftVelProj d j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul, liftVelProj_apply, Real.norm_eq_abs]
  exact (PiLp.norm_apply_le q.2 j).trans (norm_snd_le q)

private lemma fderiv_lift_eq_sum {d : ℕ}
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (x₀ : UnitAddTorus (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f (x₀ + toUnitAddTorus p.1) p.2) q =
      (∑ i : Fin d, torusDeriv i f (x₀ + toUnitAddTorus q.1) q.2 • liftTorusProj d i) +
      (∑ j : Fin d, velDeriv j f (x₀ + toUnitAddTorus q.1) q.2 • liftVelProj d j) := by
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  have hdecomp : (du, dv) =
      (∑ i : Fin d,
        du i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) +
      (∑ j : Fin d,
        dv j • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ))) := by
    ext k
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        zero_add]
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
  let L := fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    f (x₀ + toUnitAddTorus p.1) p.2) q
  have hL : L (du, dv) =
      ∑ i : Fin d, du i * torusDeriv i f (x₀ + toUnitAddTorus q.1) q.2 +
      ∑ j : Fin d, dv j * velDeriv j f (x₀ + toUnitAddTorus q.1) q.2 := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, torusDeriv_eq_fderiv hf i x₀ q.1 q.2]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, velDeriv_eq_fderiv hf j x₀ q.1 q.2]
  rw [show fderiv ℝ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f (x₀ + toUnitAddTorus p.1) p.2) q (du, dv) = L (du, dv) from rfl, hL]
  simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    liftTorusProj_apply, liftVelProj_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- If a sequence of phase-space $C^\infty$ functions on $\mathbb{T}^d \times \mathbb{R}^d$ has
uniformly Cauchy partial derivatives of every order, then it converges uniformly with all
derivatives to a phase-space $C^\infty$ limit function. -/
public lemma isPhaseSmooth_infty_of_unif_cauchy {d : ℕ}
    {u : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_sm : ∀ n, IsPhaseSmooth d ∞ (u n))
    (h_cauchy : ∀ α β : Fin d → ℕ, ∀ ε > 0, ∃ N₀ : ℕ,
      ∀ n ≥ N₀, ∀ m ≥ N₀, ∀ x v,
        |phasePartialDeriv α β (u n) x v - phasePartialDeriv α β (u m) x v| ≤ ε) :
    ∃ u_lim : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
      IsPhaseSmooth d ∞ u_lim ∧
      ∀ α β : Fin d → ℕ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x v,
        |phasePartialDeriv α β (u n) x v - phasePartialDeriv α β u_lim x v| ≤ ε := by
  let g : (Fin d → ℕ) → (Fin d → ℕ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun α β x v ↦
    limUnder atTop (fun n ↦ phasePartialDeriv α β (u n) x v)
  have hg_tend : ∀ α β x v,
      Tendsto (fun n ↦ phasePartialDeriv α β (u n) x v) atTop (nhds (g α β x v)) :=
    fun α β x v ↦ by
      have hc : CauchySeq (fun n ↦ phasePartialDeriv α β (u n) x v) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := h_cauchy α β (ε / 2) (by linarith)
        refine ⟨N₀, fun m hm n hn ↦ ?_⟩
        rw [Real.dist_eq]
        exact (hN₀ m hm n hn x v).trans_lt (by linarith)
      exact hc.tendsto_limUnder
  have hg_unif : ∀ α β : Fin d → ℕ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x v,
      |phasePartialDeriv α β (u n) x v - g α β x v| ≤ ε := fun α β ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := h_cauchy α β ε hε
    refine ⟨N₀, fun n hn x v ↦ ?_⟩
    have ht : Tendsto (fun m ↦ |phasePartialDeriv α β (u n) x v -
        phasePartialDeriv α β (u m) x v|) atTop
        (nhds |phasePartialDeriv α β (u n) x v - g α β x v|) :=
      (tendsto_const_nhds.sub (hg_tend α β x v)).abs
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨N₀, fun m hm ↦ hN₀ n hn m hm x v⟩)
  have hg_lift_unif : ∀ α β : Fin d → ℕ, ∀ x₀ : UnitAddTorus (Fin d),
      TendstoUniformly
        (fun n (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          phasePartialDeriv α β (u n) (x₀ + toUnitAddTorus q.1) q.2)
        (fun q ↦ g α β (x₀ + toUnitAddTorus q.1) q.2) atTop := fun α β x₀ ↦ by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hg_unif α β (ε / 2) (by linarith)
    refine eventually_atTop.mpr ⟨N₀, fun n hn q ↦ ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact (hN₀ n hn _ _).trans_lt (by linarith)
  have hg_cont : ∀ α β : Fin d → ℕ, ∀ x₀ : UnitAddTorus (Fin d),
      Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g α β (x₀ + toUnitAddTorus q.1) q.2) := fun α β x₀ ↦ by
    refine (hg_lift_unif α β x₀).continuous
      (Eventually.frequently (Eventually.of_forall fun n ↦ ?_))
    have hsm := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α β
      ((hu_sm n).of_infty)
    exact (hsm x₀).continuous
  let L : (Fin d → ℕ) → (Fin d → ℕ) → UnitAddTorus (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun α β x₀ q ↦
      (∑ i : Fin d, g (α + Pi.single i 1) β (x₀ + toUnitAddTorus q.1) q.2 •
        liftTorusProj d i) +
      (∑ j : Fin d, g α (β + Pi.single j 1) (x₀ + toUnitAddTorus q.1) q.2 •
        liftVelProj d j)
  have hg_fderiv : ∀ α β : Fin d → ℕ, ∀ x₀ : UnitAddTorus (Fin d),
      ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            g α β (x₀ + toUnitAddTorus p.1) p.2)
          (L α β x₀ q) q := fun α β x₀ q ↦ by
    let F : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n p ↦ phasePartialDeriv α β (u n) (x₀ + toUnitAddTorus p.1) p.2
    let F' : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      fun n p ↦
        (∑ i : Fin d, phasePartialDeriv (α + Pi.single i 1) β (u n)
            (x₀ + toUnitAddTorus p.1) p.2 • liftTorusProj d i) +
        (∑ j : Fin d, phasePartialDeriv α (β + Pi.single j 1) (u n)
            (x₀ + toUnitAddTorus p.1) p.2 • liftVelProj d j)
    have hF'_unif : TendstoUniformly F' (L α β x₀) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      let δ : ℝ := ε / (2 * (2 * d + 1))
      have hδ : 0 < δ := by positivity
      have hi : ∀ i : Fin d, ∃ Ni : ℕ, ∀ n ≥ Ni, ∀ x v,
          |phasePartialDeriv (α + Pi.single i 1) β (u n) x v -
            g (α + Pi.single i 1) β x v| ≤ δ :=
        fun i ↦ hg_unif _ _ δ hδ
      have hj : ∀ j : Fin d, ∃ Nj : ℕ, ∀ n ≥ Nj, ∀ x v,
          |phasePartialDeriv α (β + Pi.single j 1) (u n) x v -
            g α (β + Pi.single j 1) x v| ≤ δ :=
        fun j ↦ hg_unif _ _ δ hδ
      choose Ni hNi using hi
      choose Nj hNj using hj
      let N₀ : ℕ := (Finset.univ.sup Ni) ⊔ (Finset.univ.sup Nj)
      refine eventually_atTop.mpr ⟨N₀, fun n hn p ↦ ?_⟩
      rw [dist_comm, dist_eq_norm]
      have hdiff : F' n p - L α β x₀ p =
          (∑ i : Fin d, (phasePartialDeriv (α + Pi.single i 1) β (u n)
              (x₀ + toUnitAddTorus p.1) p.2 -
            g (α + Pi.single i 1) β (x₀ + toUnitAddTorus p.1) p.2) • liftTorusProj d i) +
          (∑ j : Fin d, (phasePartialDeriv α (β + Pi.single j 1) (u n)
              (x₀ + toUnitAddTorus p.1) p.2 -
            g α (β + Pi.single j 1) (x₀ + toUnitAddTorus p.1) p.2) • liftVelProj d j) := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [F', L, sub_apply, add_apply,
          FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hdiff]
      have h1 : ‖∑ i : Fin d, (phasePartialDeriv (α + Pi.single i 1) β (u n)
            (x₀ + toUnitAddTorus p.1) p.2 -
          g (α + Pi.single i 1) β (x₀ + toUnitAddTorus p.1) p.2) • liftTorusProj d i‖ ≤
          (d : ℝ) * δ := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin d, ‖(phasePartialDeriv (α + Pi.single i 1) β (u n)
                (x₀ + toUnitAddTorus p.1) p.2 -
              g (α + Pi.single i 1) β (x₀ + toUnitAddTorus p.1) p.2) • liftTorusProj d i‖
            ≤ ∑ i : Fin d, δ * 1 := Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (hNi i n (le_trans (le_trans (Finset.le_sup (Finset.mem_univ i))
                  (le_max_left _ _)) hn) _ _) (norm_liftTorusProj_le d i)
                  (norm_nonneg _) hδ.le
          _ = (d : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ‖∑ j : Fin d, (phasePartialDeriv α (β + Pi.single j 1) (u n)
            (x₀ + toUnitAddTorus p.1) p.2 -
          g α (β + Pi.single j 1) (x₀ + toUnitAddTorus p.1) p.2) • liftVelProj d j‖ ≤
          (d : ℝ) * δ := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin d, ‖(phasePartialDeriv α (β + Pi.single j 1) (u n)
                (x₀ + toUnitAddTorus p.1) p.2 -
              g α (β + Pi.single j 1) (x₀ + toUnitAddTorus p.1) p.2) • liftVelProj d j‖
            ≤ ∑ j : Fin d, δ * 1 := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (hNj j n (le_trans (le_trans (Finset.le_sup (Finset.mem_univ j))
                  (le_max_right _ _)) hn) _ _) (norm_liftVelProj_le d j)
                  (norm_nonneg _) hδ.le
          _ = (d : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      have h3 : (2 * (d : ℝ)) * δ < ε := by
        dsimp only [δ]
        have hpos : (0 : ℝ) < 2 * (2 * d + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hF_deriv : ∀ n p, HasFDerivAt (F n) (F' n p) p := fun n p ↦ by
      have hsm_n : IsPhaseSmooth d 1 (phasePartialDeriv α β (u n)) :=
        IsPhaseSmooth.phasePartialDeriv_smooth (k := 1) α β ((hu_sm n).of_infty)
      have hsm_big : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 2 : ℕ) (u n) :=
        (hu_sm n).of_infty
      have hfd : HasFDerivAt (F n) (fderiv ℝ (F n) p) p :=
        ((hsm_n x₀).differentiable one_ne_zero p).hasFDerivAt
      have heq_fderiv : fderiv ℝ (F n) p = F' n p := by
        rw [fderiv_lift_eq_sum hsm_n x₀ p]
        dsimp only [F']
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← phasePartialDeriv_add_single_left α β i hsm_big]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← phasePartialDeriv_add_single_right α β j hsm_big]
      rwa [← heq_fderiv]
    exact hasFDerivAt_of_tendstoUniformly hF'_unif hF_deriv
      (fun p ↦ hg_tend α β (x₀ + toUnitAddTorus p.1) p.2) q
  have hg_cd : ∀ k : ℕ, ∀ α β : Fin d → ℕ,
      IsPhaseSmooth d (k : ℕ) (g α β) := fun k ↦ by
    induction k with
    | zero =>
      intro α β x₀
      rw [Nat.cast_zero, contDiff_zero]
      exact hg_cont α β x₀
    | succ k ih =>
      intro α β x₀
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
        contDiff_succ_iff_fderiv_apply]
      refine ⟨fun q ↦ (hg_fderiv α β x₀ q).differentiableAt,
        fun h ↦ by simp at h, fun y ↦ ?_⟩
      have heq_y : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (fun p ↦ g α β (x₀ + toUnitAddTorus p.1) p.2) q y) =
          fun q ↦ (∑ i : Fin d,
              y.1 i * g (α + Pi.single i 1) β (x₀ + toUnitAddTorus q.1) q.2) +
            (∑ j : Fin d,
              y.2 j * g α (β + Pi.single j 1) (x₀ + toUnitAddTorus q.1) q.2) := by
        ext q
        rw [(hg_fderiv α β x₀ q).fderiv]
        simp only [L, add_apply, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          liftTorusProj_apply, liftVelProj_apply]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [heq_y]
      refine (ContDiff.sum fun i _ ↦ contDiff_const.mul (ih (α + Pi.single i 1) β x₀)).add
        (ContDiff.sum fun j _ ↦ contDiff_const.mul (ih α (β + Pi.single j 1) x₀))
  have hg_infty : ∀ α β : Fin d → ℕ, IsPhaseSmooth d ∞ (g α β) := fun α β x₀ ↦
    contDiff_infty.mpr fun k ↦ hg_cd k α β x₀
  have htor_g : ∀ α β i x v, torusDeriv i (g α β) x v = g (α + Pi.single i 1) β x v :=
    fun α β i x v ↦ by
      have hd_g : HasDerivAt
          (fun s : ℝ ↦ g α β (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v)
          (L α β x (0, v) (EuclideanSpace.single i 1, 0)) 0 := by
        have hline : HasDerivAt
            (fun s : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), v) +
              s • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
            (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) 0 := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single i (1 : ℝ),
                (0 : EuclideanSpace ℝ (Fin d)))).const_add (0, v)
        have hpt : ((0 : EuclideanSpace ℝ (Fin d)), v) +
            (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ),
              (0 : EuclideanSpace ℝ (Fin d))) = (0, v) := by simp
        have hg0' : HasFDerivAt
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              g α β (x + toUnitAddTorus p.1) p.2)
            (L α β x (((0 : EuclideanSpace ℝ (Fin d)), v) +
              (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ),
                (0 : EuclideanSpace ℝ (Fin d)))))
            (((0 : EuclideanSpace ℝ (Fin d)), v) +
              (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ),
                (0 : EuclideanSpace ℝ (Fin d)))) := by
          rw [hpt]; exact hg_fderiv α β x (0, v)
        have hder := (hg0'.comp_hasDerivAt 0 hline).congr_deriv (by rw [hpt])
        refine hder.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
        simp
      rw [torusDeriv_def, hd_g.deriv]
      simp only [L, add_apply, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        liftTorusProj_apply, liftVelProj_apply, toUnitAddTorus_zero, add_zero]
      simp [EuclideanSpace.single, Finset.sum_ite_eq', Finset.mem_univ]
  have hvel_g : ∀ α β j x v, velDeriv j (g α β) x v = g α (β + Pi.single j 1) x v :=
    fun α β j x v ↦ by
      have hd_g : HasDerivAt (fun s : ℝ ↦ g α β x (v + s • EuclideanSpace.single j 1))
          (L α β x (0, v) (0, EuclideanSpace.single j 1)) 0 := by
        have hline : HasDerivAt
            (fun s : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), v) +
              s • ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ)))
            ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ)) 0 := by
          simpa only [id_eq, one_smul] using
            ((hasDerivAt_id (0 : ℝ)).smul_const
              ((0 : EuclideanSpace ℝ (Fin d)),
                EuclideanSpace.single j (1 : ℝ))).const_add (0, v)
        have hpt : ((0 : EuclideanSpace ℝ (Fin d)), v) +
            (0 : ℝ) • ((0 : EuclideanSpace ℝ (Fin d)),
              EuclideanSpace.single j (1 : ℝ)) = (0, v) := by simp
        have hg0' : HasFDerivAt
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              g α β (x + toUnitAddTorus p.1) p.2)
            (L α β x (((0 : EuclideanSpace ℝ (Fin d)), v) +
              (0 : ℝ) • ((0 : EuclideanSpace ℝ (Fin d)),
                EuclideanSpace.single j (1 : ℝ))))
            (((0 : EuclideanSpace ℝ (Fin d)), v) +
              (0 : ℝ) • ((0 : EuclideanSpace ℝ (Fin d)),
                EuclideanSpace.single j (1 : ℝ))) := by
          rw [hpt]; exact hg_fderiv α β x (0, v)
        have hder := (hg0'.comp_hasDerivAt 0 hline).congr_deriv (by rw [hpt])
        refine hder.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
        simp
      rw [velDeriv_def, hd_g.deriv]
      simp only [L, add_apply, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        liftTorusProj_apply, liftVelProj_apply, toUnitAddTorus_zero, add_zero]
      simp [EuclideanSpace.single, Finset.sum_ite_eq', Finset.mem_univ]
  have hpd_eq : ∀ m : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i = m →
      phasePartialDeriv α β (g 0 0) = g α β := fun m ↦ by
    induction m with
    | zero =>
      intro α β hm
      have hα : α = 0 := funext fun i ↦ by
        have h1 : α i ≤ ∑ k, α k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]; omega
      have hβ : β = 0 := funext fun i ↦ by
        have h1 : β i ≤ ∑ k, β k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]; omega
      subst hα hβ
      exact phasePartialDeriv_zero_zero (g 0 0)
    | succ m ih =>
      intro α β hm
      by_cases hα0 : ∑ i, α i = 0
      · have hβ_pos : 0 < ∑ i, β i := by omega
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ_pos.ne'
        let β' : Fin d → ℕ := fun k ↦ if k = j then β k - 1 else β k
        have hβ_eq : β = β' + Pi.single j 1 := funext fun k ↦ by
          by_cases hk : k = j
          · subst hk; simp [β']; omega
          · simp [β', hk]
        have hm' : ∑ i, α i + ∑ i, β' i = m := by
          have hs : ∑ i, β i = ∑ i, β' i + ∑ i, (Pi.single j 1 : Fin d → ℕ) i := by
            rw [hβ_eq]; simp [Finset.sum_add_distrib]
          simp at hs; omega
        rw [hβ_eq, phasePartialDeriv_add_single_right α β' j
            ((hg_infty 0 0).of_infty), ih α β' hm']
        ext x v
        exact hvel_g α β' j x v
      · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα0
        let α' : Fin d → ℕ := fun k ↦ if k = i then α k - 1 else α k
        have hα_eq : α = α' + Pi.single i 1 := funext fun k ↦ by
          by_cases hk : k = i
          · subst hk; simp [α']; omega
          · simp [α', hk]
        have hm' : ∑ k, α' k + ∑ k, β k = m := by
          have hs : ∑ k, α k = ∑ k, α' k + ∑ k, (Pi.single i 1 : Fin d → ℕ) k := by
            rw [hα_eq]; simp [Finset.sum_add_distrib]
          simp at hs; omega
        rw [hα_eq, phasePartialDeriv_add_single_left α' β i
            ((hg_infty 0 0).of_infty), ih α' β hm']
        ext x v
        exact htor_g α' β i x v
  refine ⟨g 0 0, hg_infty 0 0, fun α β ε hε ↦ ?_⟩
  rw [hpd_eq (∑ i, α i + ∑ i, β i) α β rfl]
  exact hg_unif α β ε hε

end UnifSmoothLimit

section PicardSequence

private lemma phasePartialDeriv_const_zero {d : ℕ} (α β : Fin d → ℕ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    phasePartialDeriv α β (fun _ _ ↦ (0 : ℝ)) x v = 0 := by
  have hpt := congrFun (congrFun (phasePartialDeriv_neg α β
    (fun (_ : UnitAddTorus (Fin d)) (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : ℝ))) x) v
  change phasePartialDeriv α β (fun _ _ ↦ -(0 : ℝ)) x v =
    -phasePartialDeriv α β (fun _ _ ↦ (0 : ℝ)) x v at hpt
  rw [neg_zero] at hpt
  linarith

private lemma wPhaseNormSq_zero_fun (d : ℕ) (w : ℝ) (m : ℕ) :
    wPhaseNormSq d w m (fun _ _ ↦ (0 : ℝ)) = 0 := by
  simp [wPhaseNormSq_def, phasePartialDeriv_const_zero]

private lemma wPhaseNuNormSq_zero_fun (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (w : ℝ) (m : ℕ) :
    wPhaseNuNormSq d γ b w m (fun _ _ ↦ (0 : ℝ)) = 0 := by
  simp [wPhaseNuNormSq_def, phasePartialDeriv_const_zero]

private lemma isPicardState_zero {d : ℕ} {γ : ℝ} {b : ℝ → ℝ} {T : ℝ} :
    IsPicardState d γ b T (fun _ _ _ ↦ (0 : ℝ)) where
  duhamel := {
    smooth := fun _ _ ↦ IsPhaseSmooth.const 0
    cont_deriv := fun α β ↦ by
      have heq : (fun p : Set.Icc (0 : ℝ) T ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          phasePartialDeriv α β (fun _ _ ↦ (0 : ℝ)) p.2.1 p.2.2) = fun _ ↦ 0 := by
        ext p; exact phasePartialDeriv_const_zero α β p.2.1 p.2.2
      rw [heq]; exact continuous_const
  }
  fin := fun _ _ k ↦ by
    refine phaseSobolevENorm_lt_top_of_l2 (IsPhaseSmooth.const 0).of_infty fun p _ ↦ ?_
    simp [phasePartialDeriv_const_zero]
  nu_ae := fun m ↦ .of_forall fun _ p _ ↦ by
    simp [phasePartialDeriv_const_zero]
  l2_bdd := fun m ↦ ⟨0, fun _ _ ↦ by
    simp [phaseNormSq_def, phasePartialDeriv_const_zero]⟩
  nu_int := fun m ↦ by
    have heq : (fun _ : ℝ ↦ phaseNuNormSq d γ b m (fun _ _ ↦ (0 : ℝ))) = fun _ ↦ 0 := by
      ext _; simp [phaseNuNormSq_def, phasePartialDeriv_const_zero]
    rw [heq]; exact intervalIntegrable_const

private lemma geom_sum_range_le_inv {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ (1 - r)⁻¹ := by
  have h1 : (1 - r) * ∑ j ∈ Finset.range k, r ^ j = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h2 : (1 - r) * ∑ j ∈ Finset.range k, r ^ j ≤ 1 := by
    rw [h1]; linarith [pow_nonneg hr₀ k]
  have hpos : 0 < 1 - r := sub_pos.mpr hr₁
  simpa only [mul_one] using (le_inv_mul_iff₀ hpos).mpr h2

private lemma phasePartialDeriv_sum_sq_integral_le {d : ℕ} (m k : ℕ)
    {f : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_sm : ∀ j < k, IsPhaseSmooth d ∞ (f j))
    (hf_l2 : ∀ j < k, ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 (f j) q.1 q.2) ^ 2) (volume.prod volume))
    {p : (Fin d → ℕ) × (Fin d → ℕ)} (hp : p ∈ phaseMultiIndices d m) :
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 (fun x v ↦ ∑ j ∈ Finset.range k, f j x v) q.1 q.2) ^ 2 ≤
    (16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j *
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 (f j) q.1 q.2) ^ 2 := by
  have hcs_geom : ∑ j ∈ Finset.range k, ((3 / 4 : ℝ) ^ j) ^ 2 ≤ (16 / 7 : ℝ) := by
    have heq : (fun j : ℕ ↦ ((3 / 4 : ℝ) ^ j) ^ 2) = fun j ↦ (9 / 16 : ℝ) ^ j := by
      ext j; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [heq]
    have hle := geom_sum_range_le_inv (r := (9 / 16 : ℝ)) (by norm_num) (by norm_num) k
    exact hle.trans (by norm_num)
  let g : ℕ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j q ↦ phasePartialDeriv p.1 p.2 (f j) q.1 q.2
  let G : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ phasePartialDeriv p.1 p.2 (fun x v ↦ ∑ j ∈ Finset.range k, f j x v) q.1 q.2
  have hpd_sum : ∀ q, G q = ∑ j ∈ Finset.range k, g j q := fun q ↦ by
    have h := phasePartialDeriv_sum (Finset.range k) p.1 p.2 f fun j hj ↦
      (hf_sm j (Finset.mem_range.mp hj)).of_infty
    exact congrFun (congrFun h q.1) q.2
  have hpt_le : ∀ q,
      (G q) ^ 2 ≤ (16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * (g j q) ^ 2 :=
    fun q ↦ by
      rw [hpd_sum q]
      have hsq : (∑ j ∈ Finset.range k, g j q) =
          ∑ j ∈ Finset.range k, ((3 / 4 : ℝ) ^ j) * ((4 / 3 : ℝ) ^ j * g j q) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h34 : (3 / 4 : ℝ) ^ j * (4 / 3 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
        rw [← mul_assoc, h34, one_mul]
      rw [hsq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
        (fun j ↦ (3 / 4 : ℝ) ^ j) (fun j ↦ (4 / 3 : ℝ) ^ j * g j q)
      have hsum_eq : (∑ j ∈ Finset.range k, ((4 / 3 : ℝ) ^ j * g j q) ^ 2) =
          ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * (g j q) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
      rw [hsum_eq] at hcs
      have hnn : 0 ≤ ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * (g j q) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)
      exact hcs.trans (mul_le_mul_of_nonneg_right hcs_geom hnn)
  have hsm_sum : IsPhaseSmooth d ∞ (fun x v ↦ ∑ j ∈ Finset.range k, f j x v) :=
    fun x₀ ↦ contDiff_infty.mpr fun n ↦ ContDiff.sum fun j hj ↦
      (hf_sm j (Finset.mem_range.mp hj)).of_infty (k := n) x₀
  have hg_int : ∀ j ∈ Finset.range k,
      Integrable (fun q ↦ (16 / 9 : ℝ) ^ j * (g j q) ^ 2) volume := fun j hj ↦
    (hf_l2 j (Finset.mem_range.mp hj) p hp).const_mul _
  have hint_sum : Integrable (fun q ↦ ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * (g j q) ^ 2)
      volume := integrable_finset_sum_macro _ hg_int
  have hint_rhs : Integrable (fun q ↦
      (16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * (g j q) ^ 2) volume :=
    hint_sum.const_mul _
  have hint_lhs : Integrable (fun q ↦ (G q) ^ 2) volume := by
    have hsm_p : IsPhaseSmooth d 0
        (phasePartialDeriv p.1 p.2 (fun x v ↦ ∑ j ∈ Finset.range k, f j x v)) :=
      IsPhaseSmooth.phasePartialDeriv_smooth p.1 p.2 hsm_sum.of_infty
    refine hint_rhs.mono' (hsm_p.continuous.pow 2).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_le q
  have hmono : (∫ q, (G q) ^ 2) ≤
      ∫ q, (16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * (g j q) ^ 2 :=
    integral_mono hint_lhs hint_rhs hpt_le
  have hrhs_eq :
      (∫ q, (16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * (g j q) ^ 2) =
      (16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * ∫ q, (g j q) ^ 2 := by
    rw [integral_const_mul, integral_finset_sum_macro _ hg_int]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  exact hmono.trans_eq hrhs_eq

private lemma wPhaseNormSq_sum_range_le {d : ℕ} {w : ℝ} (hw : 0 ≤ w) (m k : ℕ)
    {f : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_sm : ∀ j < k, IsPhaseSmooth d ∞ (f j))
    (hf_fin : ∀ j < k, ∀ l : ℕ, phaseSobolevENorm l (f j) < ⊤)
    {B : ℝ} (hB : 0 ≤ B)
    (hf_bd : ∀ j < k, wPhaseNormSq d w m (f j) ≤ (1 / 4 : ℝ) ^ j * B) :
    wPhaseNormSq d w m (fun x v ↦ ∑ j ∈ Finset.range k, f j x v) ≤ 5 * B := by
  have hf_l2 : ∀ j < k, ∀ p ∈ phaseMultiIndices d m,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 (f j) q.1 q.2) ^ 2) (volume.prod volume) :=
    fun j hj p hp ↦ integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
      ((hf_sm j hj).of_infty) (hf_fin j hj m) (mem_phaseMultiIndices.mp hp)
  have hrem_geom : ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * ((1 / 4 : ℝ) ^ j * B) ≤
      (9 / 5 : ℝ) * B := by
    have heq : ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * ((1 / 4 : ℝ) ^ j * B) =
        B * ∑ j ∈ Finset.range k, (4 / 9 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (16 / 9 : ℝ) ^ j * (1 / 4 : ℝ) ^ j = (4 / 9 : ℝ) ^ j := by
        rw [← mul_pow]; norm_num
      rw [← mul_assoc, h1, mul_comm]
    rw [heq]
    have hle := geom_sum_range_le_inv (r := (4 / 9 : ℝ)) (by norm_num) (by norm_num) k
    have hinv : ((1 - (4 / 9 : ℝ))⁻¹ : ℝ) = 9 / 5 := by norm_num
    rw [hinv] at hle
    exact (mul_le_mul_of_nonneg_left hle hB).trans_eq (mul_comm _ _)
  let F : ((Fin d → ℕ) × (Fin d → ℕ)) → ℕ → ℝ := fun p j ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv p.1 p.2 (f j) q.1 q.2) ^ 2
  let S := phaseMultiIndices d m
  have h1 : wPhaseNormSq d w m (fun x v ↦ ∑ j ∈ Finset.range k, f j x v) ≤
      ∑ p ∈ S, w ^ (∑ i, p.2 i) *
        ((16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * F p j) := by
    rw [wPhaseNormSq_def]
    exact Finset.sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_left (phasePartialDeriv_sum_sq_integral_le m k hf_sm hf_l2 hp)
        (pow_nonneg hw _)
  have hswap : (∑ p ∈ S, w ^ (∑ i, p.2 i) *
        ((16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * F p j)) =
      (16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * wPhaseNormSq d w m (f j) := by
    have hterm : ∀ p ∈ S, w ^ (∑ i, p.2 i) *
        ((16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * F p j) =
        ∑ j ∈ Finset.range k,
          (16 / 7 : ℝ) * ((16 / 9 : ℝ) ^ j * (w ^ (∑ i, p.2 i) * F p j)) := by
      intro p _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [wPhaseNormSq_def, Finset.mul_sum, Finset.mul_sum]
  have h2 :
      (16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * wPhaseNormSq d w m (f j) ≤
      (16 / 7 : ℝ) * ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * ((1 / 4 : ℝ) ^ j * B) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left
      (hf_bd j (Finset.mem_range.mp hj)) (pow_nonneg (by norm_num) _)
  have h3 : (16 / 7 : ℝ) *
      ∑ j ∈ Finset.range k, (16 / 9 : ℝ) ^ j * ((1 / 4 : ℝ) ^ j * B) ≤ 5 * B := by
    have h4 := mul_le_mul_of_nonneg_left hrem_geom (by norm_num : (0 : ℝ) ≤ 16 / 7)
    have h5 : (16 / 7 : ℝ) * ((9 / 5 : ℝ) * B) ≤ 5 * B := by linarith
    exact h4.trans h5
  exact h1.trans ((hswap ▸ h2).trans h3)

/-- Picard iteration sequence starting from `0` for the regularized Guo Boltzmann problem. -/
@[expose] public noncomputable def picardSeq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (R : ℝ)
    (φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0 => fun _ _ _ ↦ 0
  | n + 1 => picardStep d γ b R φ₀ (picardSeq d γ b R φ₀ n)

/-- Step recurrence for the Duhamel–Picard iteration sequence `picardSeq`. -/
@[simp] public lemma picardSeq_succ (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (R : ℝ)
    (φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    picardSeq d γ b R φ₀ (n + 1) =
      picardStep d γ b R φ₀ (picardSeq d γ b R φ₀ n) := rfl

/-- Uniform higher-order Sobolev (`H^{N + k}`) bounds, time-integrated `H^{N + k}_ν` bounds,
and Cauchy convergence rates for the Duhamel–Picard sequence `picardSeq` on a local time
interval `[0, Δt]` determined by `(d, N, γ, b, R, M₀)`. -/
public lemma exists_picardSeq_bounds {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ Δt : ℝ, 0 < Δt ∧ Δt ≤ 1 ∧
      ∀ {φ₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ∞ φ₀ → (∀ k : ℕ, phaseSobolevENorm k φ₀ < ⊤) →
        (∀ m : ℕ, HasPhaseNuNorm d γ b m φ₀) →
        phaseNormSq d N φ₀ ≤ M₀ →
        (∀ n : ℕ, IsPicardState d γ b Δt (picardSeq d γ b R φ₀ n)) ∧
        (∀ k : ℕ, ∃ B_k : ℝ, 0 ≤ B_k ∧ ∃ D_k : ℕ → ℝ,
          (∀ r : ℕ, 0 ≤ D_k r) ∧ Tendsto D_k atTop (nhds 0) ∧
          (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) Δt,
            phaseNormSq d (N + k) (picardSeq d γ b R φ₀ n t) ≤ B_k) ∧
          (∀ n : ℕ, (∫ t in (0 : ℝ)..Δt,
            phaseNuNormSq d γ b (N + k) (picardSeq d γ b R φ₀ n t)) ≤ B_k) ∧
          (∀ r n : ℕ, r ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) Δt,
            phaseNormSq d (N + k) (fun x v ↦
              picardSeq d γ b R φ₀ n t x v - picardSeq d γ b R φ₀ r t x v) ≤ D_k r)) := by
  obtain ⟨wN, Δt, B_N, hwN_pos, hwN_le1, hΔt_pos, hΔt_le1, hBN_ge1, hHN⟩ :=
    exists_picard_HN_step hd hN hγ₀ hγ₁ hb hR hM₀
  have hBN_nn : 0 ≤ B_N := le_trans zero_le_one hBN_ge1
  refine ⟨Δt, hΔt_pos, hΔt_le1, fun {φ₀} hφ_sm hφ_fin hφ_nu hφ_M₀ ↦ ?_⟩
  let u := picardSeq d γ b R φ₀
  obtain ⟨hstep_bd, hstep_sub⟩ := hHN hφ_sm hφ_fin hφ_nu hφ_M₀
  have hu_st : ∀ n : ℕ, IsPicardState d γ b Δt (u n) := fun n ↦ by
    induction n with
    | zero => exact isPicardState_zero
    | succ n ih =>
      exact isPicardState_picardStep hd hN hγ₀ hγ₁ hb hR hΔt_pos.le hΔt_le1
        hφ_sm hφ_fin hφ_nu ih
  have hu_HN : ∀ n : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) Δt, wPhaseNormSq d wN N (u n t) ≤ B_N) ∧
      (∫ t in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b wN N (u n t)) ≤ B_N := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨fun t _ ↦ ?_, ?_⟩
      · change wPhaseNormSq d wN N (fun _ _ ↦ (0 : ℝ)) ≤ B_N
        rw [wPhaseNormSq_zero_fun]; exact hBN_nn
      · simp only [u, picardSeq, wPhaseNuNormSq_zero_fun, intervalIntegral.integral_zero]
        exact hBN_nn
    | succ n ih => exact hstep_bd (hu_st n) ih.1 ih.2
  have hu_diff_HN : ∀ n : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) Δt,
        wPhaseNormSq d wN N (fun y w' ↦ u (n + 1) t y w' - u n t y w') ≤
          (1 / 4 : ℝ) ^ n * B_N) ∧
      (∫ t in (0 : ℝ)..Δt,
        wPhaseNuNormSq d γ b wN N (fun y w' ↦ u (n + 1) t y w' - u n t y w')) ≤
        (1 / 4 : ℝ) ^ n * B_N := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · simpa only [u, picardSeq, sub_zero] using (hu_HN 1).1 t ht
      · simpa only [u, picardSeq, sub_zero] using (hu_HN 1).2
    | succ n ih =>
      have h1 := hstep_sub (hu_st (n + 1)) (hu_st n) (hu_HN (n + 1)).1 (hu_HN n).1
        (mul_nonneg (pow_nonneg (by norm_num) n) hBN_nn) ih.1 ih.2
      have hpow : (1 / 4 : ℝ) ^ (n + 1) * B_N = (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * B_N) := by
        rw [pow_succ']; ring
      rw [hpow]
      exact h1
  have hu_base : ∃ B_0 : ℝ, 0 ≤ B_0 ∧ ∃ D_0 : ℕ → ℝ,
      (∀ r : ℕ, 0 ≤ D_0 r) ∧ Tendsto D_0 atTop (nhds 0) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) Δt, phaseNormSq d N (u n t) ≤ B_0) ∧
      (∀ n : ℕ, (∫ t in (0 : ℝ)..Δt, phaseNuNormSq d γ b N (u n t)) ≤ B_0) ∧
      (∀ r n : ℕ, r ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) Δt,
        phaseNormSq d N (fun x v ↦ u n t x v - u r t x v) ≤ D_0 r) := by
    let invWN : ℝ := (wN ^ N)⁻¹
    have hinv_nn : 0 ≤ invWN := inv_nonneg.mpr (pow_nonneg hwN_pos.le _)
    let B_0 : ℝ := invWN * B_N
    let D_0 : ℕ → ℝ := fun r ↦ invWN * (5 * ((1 / 4 : ℝ) ^ r * B_N))
    refine ⟨B_0, mul_nonneg hinv_nn hBN_nn, D_0,
      fun r ↦ mul_nonneg hinv_nn (mul_nonneg (by norm_num)
        (mul_nonneg (pow_nonneg (by norm_num) _) hBN_nn)),
      ?_, fun n t ht ↦ ?_, fun n ↦ ?_, fun r n hrn t ht ↦ ?_⟩
    · have hpow : Tendsto (fun r : ℕ ↦ (1 / 4 : ℝ) ^ r) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [D_0, zero_mul, mul_zero] using
        ((hpow.mul_const B_N).const_mul (5 : ℝ)).const_mul invWN
    · have h1 := pow_mul_phaseNormSq_le_wPhaseNormSq hwN_pos.le hwN_le1 N (u n t)
      exact (le_inv_mul_iff₀ (pow_pos hwN_pos N)).mpr (h1.trans ((hu_HN n).1 t ht))
    · have hii_w := (hu_st n).intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hΔt_pos.le
        hwN_pos.le hwN_le1 N
      have hii_nu := ((hu_st n).nu_int N).const_mul (wN ^ N)
      have hint_le :
          wN ^ N * (∫ t in (0 : ℝ)..Δt, phaseNuNormSq d γ b N (u n t)) ≤ B_N := by
        rw [← intervalIntegral.integral_const_mul]
        calc (∫ t in (0 : ℝ)..Δt, wN ^ N * phaseNuNormSq d γ b N (u n t))
            ≤ ∫ t in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b wN N (u n t) :=
              intervalIntegral.integral_mono hΔt_pos.le hii_nu hii_w fun s ↦
                pow_mul_phaseNuNormSq_le_wPhaseNuNormSq hd hγ₀ hγ₁ hb
                  hwN_pos.le hwN_le1 N (u n s)
          _ ≤ B_N := (hu_HN n).2
      exact (le_inv_mul_iff₀ (pow_pos hwN_pos N)).mpr hint_le
    · have hsub_eq : (fun x v ↦ u n t x v - u r t x v) =
          fun x v ↦ ∑ j ∈ Finset.range (n - r), (u (r + j + 1) t x v - u (r + j) t x v) := by
        ext x v
        have htel := Finset.sum_range_sub (fun j ↦ u (r + j) t x v) (n - r)
        simp only [Nat.add_sub_of_le hrn, add_zero] at htel
        rw [← htel]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.add_assoc]
      rw [hsub_eq]
      have hws := wPhaseNormSq_sum_range_le hwN_pos.le N (n - r)
        (f := fun j x v ↦ u (r + j + 1) t x v - u (r + j) t x v)
        (fun j _ ↦ ((hu_st (r + j + 1)).duhamel.smooth t ht).sub
          ((hu_st (r + j)).duhamel.smooth t ht))
        (fun j _ l ↦ ((hu_st (r + j + 1)).sub hγ₀ hγ₁ hb hd hΔt_pos.le
          (hu_st (r + j))).fin t ht l)
        (B := (1 / 4 : ℝ) ^ r * B_N)
        (mul_nonneg (pow_nonneg (by norm_num) r) hBN_nn)
        (fun j _ ↦ by
          have hpow : (1 / 4 : ℝ) ^ (r + j) * B_N =
              (1 / 4 : ℝ) ^ j * ((1 / 4 : ℝ) ^ r * B_N) := by
            rw [pow_add]; ring
          rw [← hpow]
          exact (hu_diff_HN (r + j)).1 t ht)
      have h1 := pow_mul_phaseNormSq_le_wPhaseNormSq hwN_pos.le hwN_le1 N
        (fun x v ↦ ∑ j ∈ Finset.range (n - r), (u (r + j + 1) t x v - u (r + j) t x v))
      exact (le_inv_mul_iff₀ (pow_pos hwN_pos N)).mpr (h1.trans hws)
  refine ⟨hu_st, fun k ↦ ?_⟩
  induction k with
  | zero => simpa only [Nat.add_zero] using hu_base
  | succ k ih =>
    obtain ⟨B_N0, hBN0_nn, D_N0, hDN0_nn, hDN0_lim, hBN0_bd, _, hDN0_diff⟩ := hu_base
    obtain ⟨B_m1, hBm1_nn, D_m1, hDm1_nn, hDm1_lim, hBm1_bd, _, hDm1_diff⟩ := ih
    let m : ℕ := N + k + 1
    have hm_ge : N + 1 ≤ m := by omega
    obtain ⟨w_m, δ_m, CS_m, CD_m, K_G, hwm_pos, hwm_le1, hδm_pos, _, hCS1, _, hKG_nn, hsub⟩ :=
      exists_picard_Hm_substep hd hN hm_ge hγ₀ hγ₁ hb hR hBN0_nn
    have hgood : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 Δt)),
        ∀ n : ℕ, HasPhaseNuNorm d γ b m (u n s) :=
      ae_all_iff.mpr fun n ↦ (hu_st n).nu_ae m
    obtain ⟨K, hK_pos, t, ht0, htK, hinc, hstep, hgd⟩ :=
      exists_good_partition_Icc hΔt_pos hδm_pos hgood
    have hK_bdd : ∀ j : ℕ, ∀ hjK : j ≤ K, ∃ B_j : ℝ, 0 ≤ B_j ∧
        (∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) (t ⟨j, Nat.lt_succ_of_le hjK⟩),
          wPhaseNormSq d w_m m (u n s) ≤ B_j) ∧
        (∀ n : ℕ,
          (∫ s in (0 : ℝ)..(t ⟨j, Nat.lt_succ_of_le hjK⟩),
            wPhaseNuNormSq d γ b w_m m (u n s)) ≤ B_j) := by
      intro j hjK
      induction j with
      | zero =>
        refine ⟨wPhaseNormSq d w_m m φ₀, wPhaseNormSq_nonneg hwm_pos.le m φ₀, ?_, ?_⟩
        · intro n s hs
          have ht_zero : t ⟨0, Nat.lt_succ_of_le hjK⟩ = 0 := ht0
          have hs0 : s = 0 := by linarith [hs.1, hs.2, ht_zero]
          subst hs0
          cases n with
          | zero =>
            rw [show u 0 0 = fun _ _ ↦ 0 from rfl, wPhaseNormSq_zero_fun]
            exact wPhaseNormSq_nonneg hwm_pos.le m φ₀
          | succ n =>
            have hu0 : u (n + 1) 0 = φ₀ := by
              ext x v
              simp [u, picardStep_apply, guoDuhamel_zero]
            rw [hu0]
        · intro n
          have ht_zero : t ⟨0, Nat.lt_succ_of_le hjK⟩ = 0 := ht0
          rw [ht_zero, intervalIntegral.integral_same]
          exact wPhaseNormSq_nonneg hwm_pos.le m φ₀
      | succ j ih_j =>
        obtain ⟨B_j, hBj_nn, hBj_pt, hBj_int⟩ := ih_j (Nat.le_of_succ_le hjK)
        let i : Fin K := ⟨j, hjK⟩
        let t₀ : ℝ := t i.castSucc
        let δ : ℝ := t i.succ - t₀
        have ht₀_nn : 0 ≤ t₀ := by
          clear hBj_pt hBj_int
          have hmono : ∀ a b : ℕ, a ≤ b → ∀ ha : a < K + 1, ∀ hb : b < K + 1,
              t ⟨a, ha⟩ ≤ t ⟨b, hb⟩ := by
            intro a b hab
            induction hab with
            | refl => intro ha hb; rfl
            | @step b' hab' ih_m =>
              intro ha hb
              exact (ih_m ha (Nat.lt_of_succ_lt hb)).trans
                (hinc ⟨b', Nat.lt_of_succ_lt_succ hb⟩).le
          calc (0 : ℝ) = t ⟨0, Nat.lt_succ_of_le (Nat.zero_le K)⟩ := ht0.symm
            _ ≤ t₀ := hmono 0 j (Nat.zero_le j) _ _
        have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (hinc i).le
        have hδ_le : δ ≤ δ_m := hstep i
        have ht_le_Δt : ∀ a : Fin (K + 1), t a ≤ Δt := fun a ↦ by
          have hmono : ∀ p q : ℕ, p ≤ q → ∀ hp : p < K + 1, ∀ hq : q < K + 1,
              t ⟨p, hp⟩ ≤ t ⟨q, hq⟩ := by
            intro p q hpq
            induction hpq with
            | refl => intro hp hq; rfl
            | @step q' hpq' ih_m =>
              intro hp hq
              exact (ih_m hp (Nat.lt_of_succ_lt hq)).trans
                (hinc ⟨q', Nat.lt_of_succ_lt_succ hq⟩).le
          calc t a = t ⟨a.1, a.2⟩ := rfl
            _ ≤ t ⟨K, Nat.lt_succ_self K⟩ := hmono a.1 K (Nat.lt_succ_iff.mp a.2) a.2 _
            _ = Δt := htK
        have ht₀δ : t₀ + δ ≤ Δt := by
          have : t₀ + δ = t i.succ := by dsimp only [δ]; ring
          rw [this]; exact ht_le_Δt i.succ
        have hgood_t0 :
            ∀ n : ℕ, HasPhaseNuNorm d γ b m (picardStep d γ b R φ₀ (u n) t₀) := by
          intro n
          by_cases hj0 : j = 0
          · subst hj0
            have ht0_eq : t₀ = 0 := ht0
            rw [ht0_eq]
            have heq : picardStep d γ b R φ₀ (u n) 0 = φ₀ := by
              ext x v; simp [picardStep_apply, guoDuhamel_zero]
            rw [heq]; exact hφ_nu m
          · exact hgd i.castSucc (Nat.pos_of_ne_zero hj0) hjK (n + 1)
        let C_step : ℝ := 2 * CS_m * B_j + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2
        have hCstep_nn : 0 ≤ C_step := by positivity
        let B_sub : ℝ := (4 / 3 : ℝ) * C_step
        have hBsub_nn : 0 ≤ B_sub := by positivity
        have hsub_u : ∀ n : ℕ,
            (∀ s ∈ Set.Icc (0 : ℝ) δ,
              wPhaseNormSq d w_m m (u n (t₀ + s)) ≤ B_sub) ∧
            (∫ s in (0 : ℝ)..δ,
              wPhaseNuNormSq d γ b w_m m (u n (t₀ + s))) ≤ B_sub := fun n ↦ by
          induction n with
          | zero =>
            refine ⟨fun _ _ ↦ by rw [show u 0 _ = fun _ _ ↦ 0 from rfl,
              wPhaseNormSq_zero_fun]; exact hBsub_nn, ?_⟩
            simp only [u, picardSeq, wPhaseNuNormSq_zero_fun, intervalIntegral.integral_zero]
            exact hBsub_nn
          | succ n ih_n =>
            have hstep_n := (hsub hΔt_pos.le hΔt_le1 ht₀_nn hδ_nn hδ_le ht₀δ
              hφ_sm hφ_fin hφ_nu).1 (hu_st n) (hgood_t0 n) hBm1_nn hBsub_nn
              (fun s hs ↦ hBN0_bd n (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              (fun s hs ↦ hBm1_bd n (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              ih_n.1 ih_n.2
            have ht0_pt : wPhaseNormSq d w_m m (picardStep d γ b R φ₀ (u n) t₀) ≤ B_j :=
              hBj_pt (n + 1) t₀ ⟨ht₀_nn, le_rfl⟩
            have hcomb : 2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ (u n) t₀) +
                (1 / 4 : ℝ) * B_sub + 4 * CD_m * K_G * R ^ (2 * γ) * B_m1 ^ 2 ≤ B_sub := by
              have hle1 : 2 * CS_m * wPhaseNormSq d w_m m (picardStep d γ b R φ₀ (u n) t₀) ≤
                  2 * CS_m * B_j :=
                mul_le_mul_of_nonneg_left ht0_pt (by linarith)
              dsimp only [B_sub, C_step] at *
              linarith
            exact ⟨fun s hs ↦ (hstep_n.1 s hs).trans hcomb, hstep_n.2.trans hcomb⟩
        refine ⟨B_j + B_sub, add_nonneg hBj_nn hBsub_nn, fun n s hs ↦ ?_, fun n ↦ ?_⟩
        · by_cases hs_le : s ≤ t₀
          · exact (hBj_pt n s ⟨hs.1, hs_le⟩).trans (le_add_of_nonneg_right hBsub_nn)
          · have ht_succ : t ⟨j + 1, Nat.lt_succ_of_le hjK⟩ = t₀ + δ := by
              have hfin : (⟨j + 1, Nat.lt_succ_of_le hjK⟩ : Fin (K + 1)) = i.succ :=
                Fin.ext (by simp [i])
              rw [hfin]; dsimp only [t₀, δ]; ring
            have hs_eq : s = t₀ + (s - t₀) := by ring
            have hsm : s - t₀ ∈ Set.Icc (0 : ℝ) δ :=
              ⟨by linarith, by linarith [hs.2, ht_succ]⟩
            rw [hs_eq]
            exact ((hsub_u n).1 (s - t₀) hsm).trans (le_add_of_nonneg_left hBj_nn)
        · have hii_full :=
            (hu_st n).intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hΔt_pos.le
              hwm_pos.le hwm_le1 m
          have h0_mem : (0 : ℝ) ∈ Set.uIcc 0 Δt := Set.left_mem_uIcc
          have ht0_mem : t₀ ∈ Set.uIcc 0 Δt :=
            Set.mem_uIcc.mpr (Or.inl ⟨ht₀_nn, by linarith⟩)
          have htd_mem : t₀ + δ ∈ Set.uIcc 0 Δt :=
            Set.mem_uIcc.mpr (Or.inl ⟨by linarith, ht₀δ⟩)
          have hii1 : IntervalIntegrable (fun s ↦ wPhaseNuNormSq d γ b w_m m (u n s))
              volume 0 t₀ := hii_full.mono_set (Set.uIcc_subset_uIcc h0_mem ht0_mem)
          have hii2 : IntervalIntegrable (fun s ↦ wPhaseNuNormSq d γ b w_m m (u n s))
              volume t₀ (t₀ + δ) := hii_full.mono_set (Set.uIcc_subset_uIcc ht0_mem htd_mem)
          have hsplit : (∫ s in (0 : ℝ)..(t ⟨j + 1, Nat.lt_succ_of_le hjK⟩),
                wPhaseNuNormSq d γ b w_m m (u n s)) =
              (∫ s in (0 : ℝ)..t₀, wPhaseNuNormSq d γ b w_m m (u n s)) +
                ∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m (u n (t₀ + s)) := by
            have heq_t : t ⟨j + 1, Nat.lt_succ_of_le hjK⟩ = t₀ + δ := by
              have hfin : (⟨j + 1, Nat.lt_succ_of_le hjK⟩ : Fin (K + 1)) = i.succ :=
                Fin.ext (by simp [i])
              rw [hfin]; dsimp only [t₀, δ]; ring
            rw [heq_t, ← intervalIntegral.integral_add_adjacent_intervals hii1 hii2]
            congr 1
            simpa only [zero_add, add_comm t₀] using
              (intervalIntegral.integral_comp_add_right
                (fun s ↦ wPhaseNuNormSq d γ b w_m m (u n s)) t₀ (a := 0) (b := δ)).symm
          rw [hsplit]
          exact add_le_add (hBj_int n) (hsub_u n).2
    obtain ⟨B_wt, hBwt_nn, hBwt_pt, hBwt_int⟩ := hK_bdd K le_rfl
    have htK' : t ⟨K, Nat.lt_succ_of_le le_rfl⟩ = Δt := htK
    rw [htK'] at hBwt_pt hBwt_int
    let invWm : ℝ := (w_m ^ m)⁻¹
    have hinvWm_nn : 0 ≤ invWm := inv_nonneg.mpr (pow_nonneg hwm_pos.le _)
    let B_m : ℝ := max (invWm * B_wt) B_m1
    have hBm_nn : 0 ≤ B_m := le_max_of_le_left (mul_nonneg hinvWm_nn hBwt_nn)
    have hBm_pt : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) Δt,
        phaseNormSq d m (u n s) ≤ B_m := by
      intro n s hs
      have h1 := pow_mul_phaseNormSq_le_wPhaseNormSq hwm_pos.le hwm_le1 m (u n s)
      exact ((le_inv_mul_iff₀ (pow_pos hwm_pos m)).mpr
        (h1.trans (hBwt_pt n s hs))).trans (le_max_left _ _)
    have hBm_int : ∀ n : ℕ,
        (∫ s in (0 : ℝ)..Δt, phaseNuNormSq d γ b m (u n s)) ≤ B_m := by
      intro n
      have hii_w := (hu_st n).intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd
        hΔt_pos.le hwm_pos.le hwm_le1 m
      have hii_nu := ((hu_st n).nu_int m).const_mul (w_m ^ m)
      have hint_le :
          w_m ^ m * (∫ s in (0 : ℝ)..Δt, phaseNuNormSq d γ b m (u n s)) ≤ B_wt := by
        rw [← intervalIntegral.integral_const_mul]
        calc (∫ s in (0 : ℝ)..Δt, w_m ^ m * phaseNuNormSq d γ b m (u n s))
            ≤ ∫ s in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b w_m m (u n s) :=
              intervalIntegral.integral_mono hΔt_pos.le hii_nu hii_w fun s ↦
                pow_mul_phaseNuNormSq_le_wPhaseNuNormSq hd hγ₀ hγ₁ hb
                  hwm_pos.le hwm_le1 m (u n s)
          _ ≤ B_wt := hBwt_int n
      exact ((le_inv_mul_iff₀ (pow_pos hwm_pos m)).mpr hint_le).trans (le_max_left _ _)
    have hK_diff : ∀ j : ℕ, ∀ hjK : j ≤ K, ∃ D_j : ℕ → ℝ,
        (∀ r : ℕ, 0 ≤ D_j r) ∧ Tendsto D_j atTop (nhds 0) ∧
        (∀ r n : ℕ, r ≤ n →
          ∀ s ∈ Set.Icc (0 : ℝ) (t ⟨j, Nat.lt_succ_of_le hjK⟩),
          wPhaseNormSq d w_m m (fun x v ↦ u n s x v - u r s x v) ≤ D_j r) ∧
        (∀ r n : ℕ, r ≤ n →
          (∫ s in (0 : ℝ)..(t ⟨j, Nat.lt_succ_of_le hjK⟩),
            wPhaseNuNormSq d γ b w_m m (fun x v ↦ u n s x v - u r s x v)) ≤ D_j r) := by
      intro j hjK
      induction j with
      | zero =>
        let D_0 : ℕ → ℝ := fun r ↦ if r = 0 then wPhaseNormSq d w_m m φ₀ else 0
        refine ⟨D_0, fun r ↦ by dsimp only [D_0]; split_ifs <;>
          [exact wPhaseNormSq_nonneg hwm_pos.le m φ₀; exact le_rfl],
          ?_, fun r n hrn s hs ↦ ?_, fun r n _ ↦ ?_⟩
        · refine tendsto_nhds_of_eventually_eq ?_
          exact eventually_atTop.mpr ⟨1, fun r hr ↦ by
            dsimp only [D_0]; simp [Nat.ne_of_gt hr]⟩
        · have ht_zero : t ⟨0, Nat.lt_succ_of_le hjK⟩ = 0 := ht0
          have hs0 : s = 0 := by linarith [hs.1, hs.2, ht_zero]
          subst hs0
          rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
          · dsimp only [D_0]; simp only [ite_true]
            cases n with
            | zero =>
              simp only [sub_self]
              rw [show (fun x v ↦ (0 : ℝ)) = fun _ _ ↦ 0 from rfl, wPhaseNormSq_zero_fun]
              exact wPhaseNormSq_nonneg hwm_pos.le m φ₀
            | succ n =>
              have hu0 : (fun x v ↦ u (n + 1) 0 x v - u 0 0 x v) = φ₀ := by
                ext x v; simp [u, picardSeq, picardStep_apply, guoDuhamel_zero]
              rw [hu0]
          · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
            obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (lt_of_lt_of_le hr_pos hrn).ne'
            have h0 : (fun x v ↦ u (n' + 1) 0 x v - u (r' + 1) 0 x v) = fun _ _ ↦ 0 := by
              ext x v; simp [u, picardStep_apply, guoDuhamel_zero]
            rw [h0, wPhaseNormSq_zero_fun]
            dsimp only [D_0]; simp
        · have ht_zero : t ⟨0, Nat.lt_succ_of_le hjK⟩ = 0 := ht0
          rw [ht_zero, intervalIntegral.integral_same]
          dsimp only [D_0]; split_ifs
          · exact wPhaseNormSq_nonneg hwm_pos.le m φ₀
          · exact le_rfl
      | succ j ih_j =>
        obtain ⟨D_j, hDj_nn, hDj_lim, hDj_pt, hDj_int⟩ := ih_j (Nat.le_of_succ_le hjK)
        let i : Fin K := ⟨j, hjK⟩
        let t₀ : ℝ := t i.castSucc
        let δ : ℝ := t i.succ - t₀
        have ht₀_nn : 0 ≤ t₀ := by
          have hmono : ∀ a b : ℕ, a ≤ b → ∀ ha : a < K + 1, ∀ hb : b < K + 1,
              t ⟨a, ha⟩ ≤ t ⟨b, hb⟩ := by
            intro a b hab
            induction hab with
            | refl => intro ha hb; rfl
            | @step b' hab' ih_m =>
              intro ha hb
              exact (ih_m ha (Nat.lt_of_succ_lt hb)).trans
                (hinc ⟨b', Nat.lt_of_succ_lt_succ hb⟩).le
          calc (0 : ℝ) = t ⟨0, Nat.lt_succ_of_le (Nat.zero_le K)⟩ := ht0.symm
            _ ≤ t₀ := hmono 0 j (Nat.zero_le j) _ _
        have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (hinc i).le
        have hδ_le : δ ≤ δ_m := hstep i
        have ht_le_Δt : ∀ a : Fin (K + 1), t a ≤ Δt := fun a ↦ by
          have hmono : ∀ p q : ℕ, p ≤ q → ∀ hp : p < K + 1, ∀ hq : q < K + 1,
              t ⟨p, hp⟩ ≤ t ⟨q, hq⟩ := by
            intro p q hpq
            induction hpq with
            | refl => intro hp hq; rfl
            | @step q' hpq' ih_m =>
              intro hp hq
              exact (ih_m hp (Nat.lt_of_succ_lt hq)).trans
                (hinc ⟨q', Nat.lt_of_succ_lt_succ hq⟩).le
          calc t a = t ⟨a.1, a.2⟩ := rfl
            _ ≤ t ⟨K, Nat.lt_succ_self K⟩ := hmono a.1 K (Nat.lt_succ_iff.mp a.2) a.2 _
            _ = Δt := htK
        have ht₀δ : t₀ + δ ≤ Δt := by
          have : t₀ + δ = t i.succ := by dsimp only [δ]; ring
          rw [this]; exact ht_le_Δt i.succ
        have hgood_t0 :
            ∀ n : ℕ, HasPhaseNuNorm d γ b m (picardStep d γ b R φ₀ (u n) t₀) := by
          intro n
          by_cases hj0 : j = 0
          · subst hj0
            have ht0_eq : t₀ = 0 := ht0
            rw [ht0_eq]
            have heq : picardStep d γ b R φ₀ (u n) 0 = φ₀ := by
              ext x v; simp [picardStep_apply, guoDuhamel_zero]
            rw [heq]; exact hφ_nu m
          · exact hgd i.castSucc (Nat.pos_of_ne_zero hj0) hjK (n + 1)
        let E : ℕ → ℝ := fun r ↦ 2 * CS_m * D_j (r + 1) +
          32 * CD_m * K_G * R ^ (2 * γ) * (D_N0 r * B_m + D_m1 r * B_m1)
        have hE_nn : ∀ r : ℕ, 0 ≤ E r := fun r ↦ by
          have h1 := hDj_nn (r + 1)
          have h2 := hDN0_nn r
          have h3 := hDm1_nn r
          positivity
        have hE_lim : Tendsto E atTop (nhds 0) := by
          have hDj1 : Tendsto (fun r ↦ D_j (r + 1)) atTop (nhds 0) :=
            hDj_lim.comp (tendsto_add_atTop_nat 1)
          have h1 : Tendsto (fun r ↦ 2 * CS_m * D_j (r + 1)) atTop (nhds 0) := by
            simpa only [mul_zero] using hDj1.const_mul (2 * CS_m)
          have h2 : Tendsto (fun r ↦ D_N0 r * B_m + D_m1 r * B_m1) atTop (nhds 0) := by
            simpa only [zero_mul, add_zero] using
              (hDN0_lim.mul_const B_m).add (hDm1_lim.mul_const B_m1)
          have h3 : Tendsto (fun r ↦
              32 * CD_m * K_G * R ^ (2 * γ) * (D_N0 r * B_m + D_m1 r * B_m1)) atTop (nhds 0) := by
            simpa only [mul_zero] using h2.const_mul (32 * CD_m * K_G * R ^ (2 * γ))
          simpa only [add_zero] using h1.add h3
        let D_sub : ℕ → ℝ := Nat.rec (4 * B_wt) (fun r prev ↦ (1 / 4 : ℝ) * prev + E r)
        have hDsub0_nn : 0 ≤ D_sub 0 := by
          change 0 ≤ 4 * B_wt; linarith [hBwt_nn]
        have hDsub_nn : ∀ r : ℕ, 0 ≤ D_sub r := fun r ↦ by
          induction r with
          | zero => exact hDsub0_nn
          | succ r ih_r =>
            change 0 ≤ (1 / 4 : ℝ) * D_sub r + E r
            linarith [hE_nn r]
        have hDsub_lim : Tendsto D_sub atTop (nhds 0) :=
          tendsto_zero_of_rec_contraction_add (q := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
            hDsub_nn hE_lim fun _ ↦ le_rfl
        have hDsub_bd : ∀ r n : ℕ, r ≤ n →
            (∀ s ∈ Set.Icc (0 : ℝ) δ,
              wPhaseNormSq d w_m m (fun x v ↦ u n (t₀ + s) x v - u r (t₀ + s) x v) ≤
                D_sub r) ∧
            (∫ s in (0 : ℝ)..δ,
              wPhaseNuNormSq d γ b w_m m (fun x v ↦ u n (t₀ + s) x v - u r (t₀ + s) x v)) ≤
              D_sub r := fun r ↦ by
          induction r with
          | zero =>
            intro n _
            refine ⟨fun s hs ↦ ?_, ?_⟩
            · have hs_full : t₀ + s ∈ Set.Icc (0 : ℝ) Δt :=
                ⟨by linarith [hs.1], by linarith [hs.2]⟩
              have hsub_le := wPhaseNormSq_sub_le hwm_pos.le m
                ((hu_st n).duhamel.smooth (t₀ + s) hs_full).of_infty
                ((hu_st 0).duhamel.smooth (t₀ + s) hs_full).of_infty
                (fun p hp ↦ integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
                  ((hu_st n).duhamel.smooth (t₀ + s) hs_full).of_infty
                  ((hu_st n).fin (t₀ + s) hs_full m) (mem_phaseMultiIndices.mp hp))
                (fun p hp ↦ integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top
                  ((hu_st 0).duhamel.smooth (t₀ + s) hs_full).of_infty
                  ((hu_st 0).fin (t₀ + s) hs_full m) (mem_phaseMultiIndices.mp hp))
              calc wPhaseNormSq d w_m m (fun x v ↦ u n (t₀ + s) x v - u 0 (t₀ + s) x v)
                  ≤ 2 * wPhaseNormSq d w_m m (u n (t₀ + s)) +
                    2 * wPhaseNormSq d w_m m (u 0 (t₀ + s)) := hsub_le
                _ ≤ 2 * B_wt + 2 * B_wt :=
                    add_le_add (mul_le_mul_of_nonneg_left (hBwt_pt n _ hs_full) zero_le_two)
                      (mul_le_mul_of_nonneg_left (hBwt_pt 0 _ hs_full) zero_le_two)
                _ = D_sub 0 := by
                    rw [show D_sub 0 = 4 * B_wt from rfl]; ring
            · have hii_n :=
                ((hu_st n).shift ht₀_nn hδ_nn ht₀δ).intervalIntegrable_wPhaseNuNormSq
                  hγ₀ hγ₁ hb hd hδ_nn hwm_pos.le hwm_le1 m
              have hii_0 :=
                ((hu_st 0).shift ht₀_nn hδ_nn ht₀δ).intervalIntegrable_wPhaseNuNormSq
                  hγ₀ hγ₁ hb hd hδ_nn hwm_pos.le hwm_le1 m
              have hii_sub := (((hu_st n).sub hγ₀ hγ₁ hb hd hΔt_pos.le (hu_st 0)).shift
                ht₀_nn hδ_nn ht₀δ).intervalIntegrable_wPhaseNuNormSq
                hγ₀ hγ₁ hb hd hδ_nn hwm_pos.le hwm_le1 m
              have hmono : (∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m
                    (fun x v ↦ u n (t₀ + s) x v - u 0 (t₀ + s) x v)) ≤
                  ∫ s in (0 : ℝ)..δ, (2 * wPhaseNuNormSq d γ b w_m m (u n (t₀ + s)) +
                    2 * wPhaseNuNormSq d γ b w_m m (u 0 (t₀ + s))) := by
                rw [intervalIntegral.integral_of_le hδ_nn, intervalIntegral.integral_of_le hδ_nn]
                refine setIntegral_mono_ae_restrict
                  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_nn).mp hii_sub)
                  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_nn).mp
                    ((hii_n.const_mul 2).add (hii_0.const_mul 2))) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc,
                  ((hu_st n).shift ht₀_nn hδ_nn ht₀δ).nu_ae m,
                  ((hu_st 0).shift ht₀_nn hδ_nn ht₀δ).nu_ae m] with s hs hnu_n hnu_0
                have hs_full : t₀ + s ∈ Set.Icc (0 : ℝ) Δt :=
                  ⟨by linarith [hs.1], by linarith [hs.2]⟩
                exact wPhaseNuNormSq_sub_le hd hγ₀ hγ₁ hb hwm_pos.le m
                  ((hu_st n).duhamel.smooth _ hs_full).of_infty
                  ((hu_st 0).duhamel.smooth _ hs_full).of_infty hnu_n hnu_0
              rw [intervalIntegral.integral_add (hii_n.const_mul 2) (hii_0.const_mul 2),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
              have hI_le : ∀ k' : ℕ, (∫ s in (0 : ℝ)..δ,
                  wPhaseNuNormSq d γ b w_m m (u k' (t₀ + s))) ≤ B_wt := by
                intro k'
                have hii_k := (hu_st k').intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd
                  hΔt_pos.le hwm_pos.le hwm_le1 m
                have hsh : (∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m (u k' (t₀ + s))) =
                    ∫ s in t₀..(t₀ + δ), wPhaseNuNormSq d γ b w_m m (u k' s) := by
                  simpa only [zero_add, add_comm t₀] using
                    intervalIntegral.integral_comp_add_right
                      (fun s ↦ wPhaseNuNormSq d γ b w_m m (u k' s)) t₀ (a := 0) (b := δ)
                rw [hsh]
                calc (∫ s in t₀..(t₀ + δ), wPhaseNuNormSq d γ b w_m m (u k' s))
                    ≤ ∫ s in (0 : ℝ)..Δt, wPhaseNuNormSq d γ b w_m m (u k' s) :=
                      intervalIntegral.integral_mono_interval ht₀_nn (by linarith) ht₀δ
                        (.of_forall fun _ ↦
                          wPhaseNuNormSq_nonneg hd hγ₀ hγ₁ hb hwm_pos.le m _)
                        hii_k
                  _ ≤ B_wt := hBwt_int k'
              calc (∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m
                      (fun x v ↦ u n (t₀ + s) x v - u 0 (t₀ + s) x v))
                  ≤ 2 * (∫ s in (0 : ℝ)..δ,
                        wPhaseNuNormSq d γ b w_m m (u n (t₀ + s))) +
                      2 * (∫ s in (0 : ℝ)..δ,
                        wPhaseNuNormSq d γ b w_m m (u 0 (t₀ + s))) := hmono
                _ ≤ 2 * B_wt + 2 * B_wt :=
                    add_le_add (mul_le_mul_of_nonneg_left (hI_le n) zero_le_two)
                      (mul_le_mul_of_nonneg_left (hI_le 0) zero_le_two)
                _ = D_sub 0 := by
                    rw [show D_sub 0 = 4 * B_wt from rfl]; ring
          | succ r ih_r =>
            intro n hrn
            obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            have hrn' : r ≤ n' := Nat.succ_le_succ_iff.mp hrn
            have ih_rn := ih_r n' hrn'
            have hstep_nr := (hsub hΔt_pos.le hΔt_le1 ht₀_nn hδ_nn hδ_le ht₀δ
              hφ_sm hφ_fin hφ_nu).2 (hu_st n') (hu_st r) (hgood_t0 n') (hgood_t0 r)
              hBm_nn hBm1_nn (hDN0_nn r) (hDm1_nn r) (hDsub_nn r)
              (fun s hs ↦ hBN0_bd n' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              (fun s hs ↦ hBN0_bd r _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              (fun s hs ↦ hBm_pt n' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              (fun s hs ↦ hBm_pt r _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              (fun s hs ↦ hBm1_bd n' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              (fun s hs ↦ hBm1_bd r _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              (fun s hs ↦ hDN0_diff r n' hrn' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              (fun s hs ↦ hDm1_diff r n' hrn' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
              ih_rn.1 ih_rn.2
            have ht0_pt := hDj_pt (r + 1) (n' + 1) hrn t₀ ⟨ht₀_nn, le_rfl⟩
            have hle_rhs : 2 * CS_m * wPhaseNormSq d w_m m (fun y w' ↦
                  picardStep d γ b R φ₀ (u n') t₀ y w' -
                    picardStep d γ b R φ₀ (u r) t₀ y w') +
                (1 / 4 : ℝ) * D_sub r +
                32 * CD_m * K_G * R ^ (2 * γ) * (D_N0 r * B_m + D_m1 r * B_m1) ≤
                D_sub (r + 1) := by
              change _ ≤ (1 / 4 : ℝ) * D_sub r + E r
              have hmul : 2 * CS_m * wPhaseNormSq d w_m m (fun y w' ↦
                    picardStep d γ b R φ₀ (u n') t₀ y w' -
                      picardStep d γ b R φ₀ (u r) t₀ y w') ≤ 2 * CS_m * D_j (r + 1) :=
                mul_le_mul_of_nonneg_left ht0_pt (by linarith)
              dsimp only [E]
              linarith
            exact ⟨fun s hs ↦ (hstep_nr.1 s hs).trans hle_rhs, hstep_nr.2.trans hle_rhs⟩
        refine ⟨fun r ↦ D_j r + D_sub r,
          fun r ↦ add_nonneg (hDj_nn r) (hDsub_nn r),
          by simpa only [add_zero] using hDj_lim.add hDsub_lim,
          fun r n hrn s hs ↦ ?_, fun r n hrn ↦ ?_⟩
        · by_cases hs_le : s ≤ t₀
          · exact (hDj_pt r n hrn s ⟨hs.1, hs_le⟩).trans (le_add_of_nonneg_right (hDsub_nn r))
          · have ht_succ : t ⟨j + 1, Nat.lt_succ_of_le hjK⟩ = t₀ + δ := by
              have hfin : (⟨j + 1, Nat.lt_succ_of_le hjK⟩ : Fin (K + 1)) = i.succ :=
                Fin.ext (by simp [i])
              rw [hfin]; dsimp only [t₀, δ]; ring
            have hs_eq : s = t₀ + (s - t₀) := by ring
            have hsm : s - t₀ ∈ Set.Icc (0 : ℝ) δ :=
              ⟨by linarith, by linarith [hs.2, ht_succ]⟩
            rw [hs_eq]
            exact ((hDsub_bd r n hrn).1 (s - t₀) hsm).trans (le_add_of_nonneg_left (hDj_nn r))
        · have hii_full := ((hu_st n).sub hγ₀ hγ₁ hb hd hΔt_pos.le
            (hu_st r)).intervalIntegrable_wPhaseNuNormSq hγ₀ hγ₁ hb hd hΔt_pos.le
            hwm_pos.le hwm_le1 m
          have h0_mem : (0 : ℝ) ∈ Set.uIcc 0 Δt := Set.left_mem_uIcc
          have ht0_mem : t₀ ∈ Set.uIcc 0 Δt :=
            Set.mem_uIcc.mpr (Or.inl ⟨ht₀_nn, by linarith⟩)
          have htd_mem : t₀ + δ ∈ Set.uIcc 0 Δt :=
            Set.mem_uIcc.mpr (Or.inl ⟨by linarith, ht₀δ⟩)
          have hii1 : IntervalIntegrable (fun s ↦ wPhaseNuNormSq d γ b w_m m
              (fun x v ↦ u n s x v - u r s x v)) volume 0 t₀ :=
            hii_full.mono_set (Set.uIcc_subset_uIcc h0_mem ht0_mem)
          have hii2 : IntervalIntegrable (fun s ↦ wPhaseNuNormSq d γ b w_m m
              (fun x v ↦ u n s x v - u r s x v)) volume t₀ (t₀ + δ) :=
            hii_full.mono_set (Set.uIcc_subset_uIcc ht0_mem htd_mem)
          have hsplit : (∫ s in (0 : ℝ)..(t ⟨j + 1, Nat.lt_succ_of_le hjK⟩),
                wPhaseNuNormSq d γ b w_m m (fun x v ↦ u n s x v - u r s x v)) =
              (∫ s in (0 : ℝ)..t₀, wPhaseNuNormSq d γ b w_m m
                (fun x v ↦ u n s x v - u r s x v)) +
              ∫ s in (0 : ℝ)..δ, wPhaseNuNormSq d γ b w_m m
                (fun x v ↦ u n (t₀ + s) x v - u r (t₀ + s) x v) := by
            have heq_t : t ⟨j + 1, Nat.lt_succ_of_le hjK⟩ = t₀ + δ := by
              have hfin : (⟨j + 1, Nat.lt_succ_of_le hjK⟩ : Fin (K + 1)) = i.succ :=
                Fin.ext (by simp [i])
              rw [hfin]; dsimp only [t₀, δ]; ring
            rw [heq_t, ← intervalIntegral.integral_add_adjacent_intervals hii1 hii2]
            congr 1
            simpa only [zero_add, add_comm t₀] using
              (intervalIntegral.integral_comp_add_right
                (fun s ↦ wPhaseNuNormSq d γ b w_m m
                  (fun x v ↦ u n s x v - u r s x v)) t₀ (a := 0) (b := δ)).symm
          rw [hsplit]
          exact add_le_add (hDj_int r n hrn) (hDsub_bd r n hrn).2
    obtain ⟨D_wt, hDwt_nn, hDwt_lim, hDwt_pt, _⟩ := hK_diff K le_rfl
    rw [htK'] at hDwt_pt
    let D_m : ℕ → ℝ := fun r ↦ invWm * D_wt r
    refine ⟨B_m, hBm_nn, D_m,
      fun r ↦ mul_nonneg hinvWm_nn (hDwt_nn r),
      by simpa only [mul_zero] using hDwt_lim.const_mul invWm,
      hBm_pt, hBm_int, fun r n hrn s hs ↦ ?_⟩
    have h1 := pow_mul_phaseNormSq_le_wPhaseNormSq hwm_pos.le hwm_le1 m
      (fun x v ↦ u n s x v - u r s x v)
    exact (le_inv_mul_iff₀ (pow_pos hwm_pos m)).mpr (h1.trans (hDwt_pt r n hrn s hs))

end PicardSequence

end PaperLib.Analysis.NonlinearKineticDecoupling
