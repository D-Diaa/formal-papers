/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicInterpolation.NilpotentDerivation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# `ε`-Analytic Actions and Sharpness for Nilpotent Derivations

This module proves the sharp fixed-ball and radius-shrinking `ε`-analytic extension theorem for
the nilpotent upper-triangular derivation `∇_θ = θ + X_1 ∂_{X_0}` on the restricted power series
polyballs `PolyBall p m S`, together with unique locally analytic assembly on the filtered colimit
`PolyBallColimit`, and the sharpness counterexample on `PolyBall p m ℚ_[p]` showing that `∇_0`
fails to extend to an `ε`-analytic action on any fixed ball for `0 < ε < 1 / p`.

## Main declarations

* `Padic.norm_mahlerPoly_nilpDeriv_le`, `Padic.hasEpsAnalyticAction_nilpDeriv_of_norm_le_one`,
  `Padic.hasEpsAnalyticAction_nilpDeriv_of_hasContinuousAction`: sharp fixed-ball Mahler norm
  bounds and `ε`-analytic extensions for `nilpDeriv p m θ`.
* `Padic.norm_polyBallRestrict_comp_mahlerPoly_nilpDeriv_le`,
  `Padic.existsUnique_stageAction_nilpDeriv`,
  `Padic.existsUnique_colimit_locallyAnalyticAction_nilpDeriv`: arbitrary-`ε` radius-shrinking
  stagewise extensions and unique locally analytic action on `PolyBallColimit`.
* `Padic.unbounded_weighted_norm_mahlerPoly_nilpDeriv_zero`,
  `Padic.not_hasEpsAnalyticAction_nilpDeriv_zero`,
  `Padic.not_hasLocallyAnalyticAction_nilpDeriv_zero`: sharpness counterexample on
  `PolyBall p m ℚ_[p]`.
* `Padic.nontrivial_polyBall_padic`, `Padic.hasEpsAnalyticAction_nilpDeriv_zero_padic`,
  `Padic.not_hasEpsAnalyticAction_nilpDeriv_zero_half_inv_p`: nontrivial positive and negative
  witnesses on `PolyBall p m ℚ_[p]`.

## Source correspondence

* `\label{thm:nilp-deriv-eps-ext}`: `Padic.norm_mahlerPoly_nilpDeriv_le`,
  `Padic.hasEpsAnalyticAction_nilpDeriv_of_norm_le_one`,
  `Padic.hasEpsAnalyticAction_nilpDeriv_of_hasContinuousAction`,
  `Padic.norm_polyBallRestrict_comp_mahlerPoly_nilpDeriv_le`,
  `Padic.existsUnique_stageAction_nilpDeriv`,
  `Padic.existsUnique_colimit_locallyAnalyticAction_nilpDeriv`
* `\label{prop:nilp-deriv-counterexample}`:
  `Padic.unbounded_weighted_norm_mahlerPoly_nilpDeriv_zero`,
  `Padic.not_hasEpsAnalyticAction_nilpDeriv_zero`,
  `Padic.not_hasLocallyAnalyticAction_nilpDeriv_zero`
-/

@[expose] public section

open Filter Topology Finset
open scoped TauCeti.RingOpNorm

namespace Padic

/-! ### Section 1: Fixed-ball and radius-shrinking `ε`-analytic extensions -/

section Extensions

variable {p : ℕ} [hp : Fact p.Prime]

private def padicTruncVal (p H n : ℕ) : ℕ :=
  ∑ s ∈ Finset.Ico 1 (H + 1), n / p ^ s

private lemma mul_multiplicity_factorial_le (m : ℕ) :
    (p - 1) * multiplicity p m.factorial ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hrec : multiplicity p m.factorial = m / p + multiplicity p (m / p).factorial := by
        rw [add_comm, ← multiplicity_factorial_mul (p := p) (m / p),
          multiplicity_mul_div_factorial (p := p) m]
      have hih := ih (m / p) (Nat.div_lt_self hm hp.out.one_lt)
      calc (p - 1) * multiplicity p m.factorial
          = (p - 1) * (m / p) + (p - 1) * multiplicity p (m / p).factorial := by rw [hrec, mul_add]
        _ ≤ (p - 1) * (m / p) + m / p := Nat.add_le_add_left hih _
        _ = p * (m / p) := by zify [hp.out.one_le]; ring
        _ ≤ m := Nat.mul_div_le m p

private lemma multiplicity_factorial_eq_padicTruncVal_add (H n : ℕ) :
    multiplicity p n.factorial = padicTruncVal p H n + multiplicity p (n / p ^ H).factorial := by
  induction H with
  | zero => simp [padicTruncVal]
  | succ H ih =>
    rw [padicTruncVal, Finset.sum_Ico_succ_top (by omega : 1 ≤ H + 1)]
    change multiplicity p n.factorial = (padicTruncVal p H n + n / p ^ (H + 1)) +
      multiplicity p (n / p ^ (H + 1)).factorial
    rw [ih, add_assoc]; congr 1
    rw [show n / p ^ (H + 1) = (n / p ^ H) / p by rw [pow_succ, Nat.div_div_eq_div_mul],
      add_comm, ← multiplicity_factorial_mul (p := p) ((n / p ^ H) / p),
      multiplicity_mul_div_factorial (p := p) (n / p ^ H)]

private lemma padicTruncVal_add_listSum_le (H r : ℕ) (L : List ℕ) :
    padicTruncVal p H (r + L.sum) ≤
      padicTruncVal p H r + (L.map (padicTruncVal p H)).sum + H * L.length := by
  have hadd (a c : ℕ) :
      padicTruncVal p H (a + c) ≤ padicTruncVal p H a + padicTruncVal p H c + H := by
    rw [padicTruncVal, padicTruncVal, padicTruncVal, ← Finset.sum_add_distrib]
    have hle : ∑ s ∈ Finset.Ico 1 (H + 1), (a + c) / p ^ s ≤
        ∑ s ∈ Finset.Ico 1 (H + 1), (a / p ^ s + c / p ^ s + 1) :=
      Finset.sum_le_sum fun s _ ↦ by
        have hq : 0 < p ^ s := pow_pos hp.out.pos s
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul
          (by linarith [Nat.lt_mul_div_succ a hq, Nat.lt_mul_div_succ c hq]))
    simpa [Finset.sum_add_distrib] using hle
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    calc padicTruncVal p H (r + (a + L.sum)) = padicTruncVal p H ((r + L.sum) + a) := by
          congr 1; omega
      _ ≤ padicTruncVal p H (r + L.sum) + padicTruncVal p H a + H := hadd _ a
      _ ≤ (padicTruncVal p H r + (L.map (padicTruncVal p H)).sum + H * L.length) +
            padicTruncVal p H a + H := by gcongr
      _ = padicTruncVal p H r + (padicTruncVal p H a + (L.map (padicTruncVal p H)).sum) +
            H * (L.length + 1) := by ring

private lemma norm_multinomial_inv_le (H k r : ℕ) (L : List ℕ) (hsum : r + L.sum = k) :
    ‖(((r.factorial * (L.map Nat.factorial).prod : ℕ) : ℚ_[p]) / (k.factorial : ℚ_[p]))‖ ≤
      (p : ℝ) ^ ((H * L.length : ℝ) + (k : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1))) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hprod_ne : ∀ M : List ℕ, (M.map Nat.factorial).prod ≠ 0 := fun M ↦
    List.prod_ne_zero fun h0 ↦ by
      obtain ⟨m, _, hm⟩ := List.mem_map.mp h0; exact m.factorial_ne_zero hm
  have hnum_ne : ((r.factorial * (L.map Nat.factorial).prod : ℕ) : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero r.factorial_ne_zero (hprod_ne L))
  have hden_ne : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hmul_mult : multiplicity p (r.factorial * (L.map Nat.factorial).prod) =
      multiplicity p r.factorial + (L.map fun m ↦ multiplicity p m.factorial).sum := by
    have hL : ∀ M : List ℕ, multiplicity p (M.map Nat.factorial).prod =
        (M.map fun m ↦ multiplicity p m.factorial).sum := fun M ↦ by
      induction M with
      | nil => simp
      | cons a M ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [Nat.multiplicity_mul a.factorial_ne_zero (hprod_ne M), ih]
    rw [Nat.multiplicity_mul r.factorial_ne_zero (hprod_ne L), hL]
  have htr_le : padicTruncVal p H r + (L.map (padicTruncVal p H)).sum ≤
      multiplicity p r.factorial + (L.map fun m ↦ multiplicity p m.factorial).sum := by
    refine Nat.add_le_add
      (by rw [multiplicity_factorial_eq_padicTruncVal_add (p := p) H r]; omega) ?_
    have hL : ∀ M : List ℕ, (M.map (padicTruncVal p H)).sum ≤
        (M.map fun m ↦ multiplicity p m.factorial).sum := fun M ↦ by
      induction M with
      | nil => simp
      | cons a M ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add
          (by rw [multiplicity_factorial_eq_padicTruncVal_add (p := p) H a]; omega) ih
    exact hL L
  have htail : (multiplicity p (k / p ^ H).factorial : ℝ) ≤
      (k : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1)) := by
    have h1 : ((p : ℝ) - 1) * (multiplicity p (k / p ^ H).factorial : ℝ) ≤
        ((k / p ^ H : ℕ) : ℝ) := by
      have h' : ((p - 1 : ℕ) : ℝ) * (multiplicity p (k / p ^ H).factorial : ℝ) ≤
          ((k / p ^ H : ℕ) : ℝ) := by
        exact_mod_cast mul_multiplicity_factorial_le (p := p) (k / p ^ H)
      rwa [Nat.cast_sub hp.out.one_le, Nat.cast_one] at h'
    have h2 : ((k / p ^ H : ℕ) : ℝ) * (p : ℝ) ^ H ≤ (k : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self k (p ^ H)
    rw [le_div_iff₀ (mul_pos (pow_pos hp0 H) (sub_pos.mpr hp1))]
    calc _ = (((p : ℝ) - 1) * (multiplicity p (k / p ^ H).factorial : ℝ)) * (p : ℝ) ^ H := by ring
      _ ≤ ((k / p ^ H : ℕ) : ℝ) * (p : ℝ) ^ H := mul_le_mul_of_nonneg_right h1 (pow_pos hp0 H).le
      _ ≤ (k : ℝ) := h2
  rw [norm_div, Padic.norm_eq_zpow_neg_valuation hnum_ne, Padic.norm_eq_zpow_neg_valuation hden_ne,
    Padic.valuation_natCast, Padic.valuation_natCast, ← zpow_sub₀ hp0.ne', ← Real.rpow_intCast]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  rw [Int.cast_sub, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, hmul_mult,
    multiplicity_factorial_eq_padicTruncVal_add (p := p) H k, Nat.cast_add, Nat.cast_add]
  have hsum_tr := padicTruncVal_add_listSum_le (p := p) H r L
  rw [hsum] at hsum_tr
  have hsum_tr' : (padicTruncVal p H k : ℝ) ≤
      (padicTruncVal p H r : ℝ) + ((L.map (padicTruncVal p H)).sum : ℝ) +
        (H : ℝ) * (L.length : ℝ) := by exact_mod_cast hsum_tr
  have htr_le' : (padicTruncVal p H r : ℝ) + ((L.map (padicTruncVal p H)).sum : ℝ) ≤
      (multiplicity p r.factorial : ℝ) + ((L.map fun m ↦ multiplicity p m.factorial).sum : ℝ) := by
    exact_mod_cast htr_le
  linarith

private lemma norm_le_of_monomial {R S W : Type*} [NormedCommRing R]
    [NormedCommRing S] [IsUltrametricDist S] [Algebra R S]
    [NormedAddCommGroup W] [Module R W] [IsUltrametricDist W]
    {m : ℕ} (L : PolyBall p m S →L[R] W) {B : ℝ} (hB : 0 ≤ B)
    (hmono : ∀ (a b c : ℕ) (s : S),
      ‖L (polyBallMonomial p m a b c s)‖ ≤ B * ‖polyBallMonomial p m a b c s‖) :
    ‖L‖ ≤ B := by
  classical
  refine ContinuousLinearMap.ringOpNorm_le_bound L hB fun f ↦
    le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.mp L.continuous.continuousAt δ hδ
  have hfin : {t : Fin 3 →₀ ℕ | η / 2 ≤ ‖MvPowerSeries.coeff t (f : MvPowerSeries (Fin 3) S)‖ *
      t.prod (polyBallRadius p m · ^ ·)}.Finite := by
    simpa [eventually_cofinite, not_lt] using f.2.eventually (gt_mem_nhds (half_pos hηpos))
  set g : PolyBall p m S := ∑ t ∈ hfin.toFinset,
    polyBallMonomial p m (t 0) (t 1) (t 2) (MvPowerSeries.coeff t (f : MvPowerSeries (Fin 3) S))
  have hdist_fg : dist g f < η := by
    rw [dist_eq_norm]
    refine (MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_).trans_lt
      (half_lt_self hηpos)
    have hcoeff_g : MvPowerSeries.coeff t (g : MvPowerSeries (Fin 3) S) =
        if t ∈ hfin.toFinset then MvPowerSeries.coeff t (f : MvPowerSeries (Fin 3) S) else 0 := by
      have hcoe : (g : MvPowerSeries (Fin 3) S) = ∑ u ∈ hfin.toFinset,
          MvPowerSeries.monomial u (MvPowerSeries.coeff u (f : MvPowerSeries (Fin 3) S)) := by
        simp [g, ← eq_monomialExp]
      rw [hcoe, map_sum]; simp [MvPowerSeries.coeff_monomial]
    rw [AddSubgroupClass.coe_sub, map_sub, hcoeff_g]
    split_ifs with ht
    · simp only [sub_self, norm_zero, zero_mul]; exact (half_pos hηpos).le
    · simp only [zero_sub, norm_neg]
      exact (not_le.mp fun h ↦ ht (hfin.mem_toFinset.mpr h)).le
  have hLg : ‖L g‖ ≤ B * ‖f‖ := by
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB (norm_nonneg f))
      fun t _ ↦ (hmono (t 0) (t 1) (t 2) _).trans <| mul_le_mul_of_nonneg_left ?_ hB
    rw [norm_polyBallMonomial, ← prod_polyBallRadius]
    exact MvPowerSeries.norm_coeff_mul_prod_le f t
  calc ‖L f‖ = ‖L g + (L f - L g)‖ := by rw [add_sub_cancel]
    _ ≤ ‖L g‖ + ‖L f - L g‖ := norm_add_le _ _
    _ ≤ B * ‖f‖ + δ := add_le_add hLg (by simpa [dist_eq_norm, norm_sub_rev] using (hη hdist_fg).le)

variable {R S : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [NormedAlgebra ℚ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R] [TauCeti.NormedRing.IsTate R]
  [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S] [IsBoundedSMul R S]

omit [IsBoundedSMul ℤ_[p] R] [IsUltrametricDist R] [CompleteSpace R] [CompleteSpace S] in
private lemma norm_nilpBlockOp_le {θ : S →L[R] S} {C : ℝ} (hC : 1 ≤ C)
    (hθ : ∀ n : ℕ, ‖ContinuousLinearMap.mahlerPoly p θ n‖ ≤ C) (I : Finset ℕ) :
    ‖nilpBlockOp p θ I‖ ≤ C ^ (maximalBlocks I).length := by
  have hshift (a n : ℕ) :
      ‖ContinuousLinearMap.mahlerPoly p (θ - (a : R) • ContinuousLinearMap.id R S) n‖ ≤ C := by
    simpa using ContinuousLinearMap.norm_mahlerPoly_sub_intCast_le (p := p) (ε := 0) (C := C)
      (k := n) le_rfl (zero_le_one.trans hC) (fun i _ ↦ by simpa using hθ i) (a : ℤ)
  rw [nilpBlockOp_def]
  have hprod_le (L : List (ℕ × ℕ)) :
      ‖(L.map fun b ↦ ContinuousLinearMap.mahlerPoly p
          (θ - (b.1 : R) • ContinuousLinearMap.id R S) b.2).prod‖ ≤ C ^ L.length := by
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
      exact ContinuousLinearMap.ringOpNorm_le_bound _ zero_le_one fun x ↦ by
        simp [ContinuousLinearMap.one_def]
    | cons b bs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (hshift b.1 b.2) ih (norm_nonneg _)
        (zero_le_one.trans hC))
  exact hprod_le (maximalBlocks I)

omit [IsBoundedSMul ℤ_[p] R] [IsUltrametricDist R] [CompleteSpace R] [CompleteSpace S] in
/-- **Fixed-ball Mahler norm bound (`\label{thm:nilp-deriv-eps-ext}`(a))**: if
`‖mahlerPoly p θ n‖ ≤ C` for all `n` (`1 ≤ C`), then
`‖mahlerPoly p (nilpDeriv p m θ) k‖ ≤ C ^ ((k + 1) / 2) * p ^ (k / (p - 1))`. -/
theorem norm_mahlerPoly_nilpDeriv_le (m : ℕ) {θ : S →L[R] S} {C : ℝ} (hC : 1 ≤ C)
    (hθ : ∀ n : ℕ, ‖ContinuousLinearMap.mahlerPoly p θ n‖ ≤ C) (k : ℕ) :
    ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k‖ ≤
      C ^ ((k + 1) / 2) * (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine norm_le_of_monomial _ (by positivity) fun a b c s ↦ ?_
  rw [mahlerPoly_nilpDeriv_monomial_blocks]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun r hr ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I hI ↦ ?_
  have hra : r ≤ a := by have := Finset.mem_range.mp hr; omega
  have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
  have hIsub : I ⊆ Finset.range k := (Finset.mem_powersetCard.mp hI).1
  have hIcard : I.card = k - r := (Finset.mem_powersetCard.mp hI).2
  have hlen_le : (maximalBlocks I).length ≤ (k + 1) / 2 := by
    have := maximalBlocks_length_le_card I; have := maximalBlocks_length_le_gap hIsub; omega
  have hmult := norm_multinomial_inv_le (p := p) 0 k r ((maximalBlocks I).map Prod.snd)
    (by rw [maximalBlocks_sum_snd, hIcard]; omega)
  simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, List.map_map] at hmult
  have hchoose : ‖(a.choose r : ℚ_[p])‖ ≤ 1 := by
    simpa [PadicInt.norm_def] using PadicInt.norm_le_one (a.choose r : ℤ_[p])
  have hcoeff_norm : ‖algebraMap ℚ_[p] R
      ((((r.factorial * ((maximalBlocks I).map fun x ↦ x.2.factorial).prod : ℕ) : ℚ_[p]) /
        (k.factorial : ℚ_[p])) * (a.choose r : ℚ_[p]))‖ ≤
      (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) := by
    rw [norm_algebraMap', norm_mul]
    exact (mul_le_mul hmult hchoose (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [norm_polyBallMonomial, norm_polyBallMonomial, show a - r + (b + r) + c = a + b + c by omega]
  calc ‖algebraMap ℚ_[p] R _ • nilpBlockOp p θ I s‖ * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c)
      ≤ (‖algebraMap ℚ_[p] R _‖ * ‖nilpBlockOp p θ I s‖) * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c) :=
        mul_le_mul_of_nonneg_right (norm_smul_le _ _) (by positivity)
    _ ≤ ((p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) * (C ^ ((k + 1) / 2) * ‖s‖)) *
          (((p : ℝ) ^ m)⁻¹) ^ (a + b + c) := by
        gcongr
        exact (ContinuousLinearMap.le_ringOpNorm _ s).trans <| mul_le_mul_of_nonneg_right
          ((norm_nilpBlockOp_le hC hθ I).trans (pow_le_pow_right₀ hC hlen_le)) (norm_nonneg s)
    _ = C ^ ((k + 1) / 2) * (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) *
          (‖s‖ * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c)) := by ring

/-- **Fixed-ball `ε`-analytic extension for norm-contractive `θ`
(`\label{thm:nilp-deriv-eps-ext}`(a))**: when `∀ n, ‖mahlerPoly p θ n‖ ≤ 1`, `nilpDeriv p m θ`
extends to an `ε`-analytic action on `PolyBall p m S` for every `ε ≥ 1 / (p - 1)`. -/
theorem hasEpsAnalyticAction_nilpDeriv_of_norm_le_one (m : ℕ) {θ : S →L[R] S}
    (hθ : ∀ n : ℕ, ‖ContinuousLinearMap.mahlerPoly p θ n‖ ≤ 1)
    {ε : ℝ} (hε : 1 / ((p : ℝ) - 1) ≤ ε) :
    PaperLib.ContinuousLinearMap.HasEpsAnalyticAction p ε (nilpDeriv p m θ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  rw [PaperLib.ContinuousLinearMap.hasEpsAnalyticAction_iff
    ((div_nonneg zero_le_one (sub_nonneg.mpr hp1.le)).trans hε)]
  refine ⟨1, fun k ↦ ?_⟩
  have h1 := norm_mahlerPoly_nilpDeriv_le m le_rfl hθ k
  rw [one_pow, one_mul] at h1
  calc (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k‖
      ≤ (p : ℝ) ^ (-(k : ℝ) * ε) * (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hp0 _).le
    _ = (p : ℝ) ^ ((k : ℝ) * (1 / ((p : ℝ) - 1) - ε)) := by
        rw [← Real.rpow_add hp0]; congr 1; ring
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (sub_nonpos.mpr hε))

/-- **Fixed-ball `ε`-analytic extension for any continuous action `θ`
(`\label{thm:nilp-deriv-eps-ext}`(a))**: if `HasContinuousAction p θ`, then for every
`ε ≥ 1 / (p - 1) + (1 / 2) * log_p C` (where `C = max 1 (sup_n ‖mahlerPoly p θ n‖)`),
`nilpDeriv p m θ` extends to an `ε`-analytic action on `PolyBall p m S`. -/
theorem hasEpsAnalyticAction_nilpDeriv_of_hasContinuousAction (m : ℕ) {θ : S →L[R] S}
    (hθ : PaperLib.ContinuousLinearMap.HasContinuousAction p θ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ,
      1 / ((p : ℝ) - 1) + Real.log C / (2 * Real.log (p : ℝ)) ≤ ε →
      PaperLib.ContinuousLinearMap.HasEpsAnalyticAction p ε (nilpDeriv p m θ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  obtain ⟨C₀, hC₀⟩ := (PaperLib.ContinuousLinearMap.hasContinuousAction_iff θ).mp hθ
  set C : ℝ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨C, hC1, fun ε hε ↦ ?_⟩
  have hlogC0 : 0 ≤ Real.log C := Real.log_nonneg hC1
  rw [PaperLib.ContinuousLinearMap.hasEpsAnalyticAction_iff
    ((add_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hp1.le)) (by positivity)).trans hε)]
  refine ⟨C, fun k ↦ ?_⟩
  have h1 := norm_mahlerPoly_nilpDeriv_le m hC1 (fun n ↦ (hC₀ n).trans (le_max_left _ _)) k
  have hCpow :
      C ^ ((k + 1) / 2) ≤ C * (p : ℝ) ^ ((k : ℝ) * (Real.log C / (2 * Real.log (p : ℝ)))) := by
    have h2' : (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.mul_div_le (k + 1) 2
    have hCp : (p : ℝ) ^ ((k : ℝ) * (Real.log C / (2 * Real.log (p : ℝ)))) = C ^ ((k : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hCpos]; congr 1; field_simp
    rw [hCp, ← Real.rpow_natCast, ← Real.rpow_one_add' hCpos.le (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hC1 (by linarith)
  calc (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k‖
      ≤ (p : ℝ) ^ (-(k : ℝ) * ε) *
          ((C * (p : ℝ) ^ ((k : ℝ) * (Real.log C / (2 * Real.log (p : ℝ))))) *
            (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1))) := by
        gcongr; exact h1.trans (mul_le_mul_of_nonneg_right hCpow (Real.rpow_pos_of_pos hp0 _).le)
    _ = C * (p : ℝ) ^ ((k : ℝ) *
          (1 / ((p : ℝ) - 1) + Real.log C / (2 * Real.log (p : ℝ)) - ε)) := by
        rw [mul_left_comm, mul_assoc, ← Real.rpow_add hp0, ← Real.rpow_add hp0]; congr 2; ring
    _ ≤ C * 1 := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos hp1.le
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (sub_nonpos.mpr hε))
    _ = C := mul_one C

omit [IsBoundedSMul ℤ_[p] R] [IsUltrametricDist R] [CompleteSpace R] [CompleteSpace S] in
/-- **Radius-shrinking Mahler operator bound (`\label{thm:nilp-deriv-eps-ext}`(b))**: for `ε > 0`,
`H : ℕ` with `1 / (p ^ H * (p - 1)) ≤ ε`, and `m' ≥ m + H + ⌈log_p C⌉₊`,
`p ^ (-k * ε) * ‖polyBallRestrict hmm' ∘ mahlerPoly p (nilpDeriv p m θ) k‖ ≤ p ^ H * C`. -/
theorem norm_polyBallRestrict_comp_mahlerPoly_nilpDeriv_le
    {m m' : ℕ} (hmm' : m ≤ m') {θ : S →L[R] S} {C : ℝ} (hC : 1 ≤ C)
    (hθ : ∀ n : ℕ, ‖ContinuousLinearMap.mahlerPoly p θ n‖ ≤ C)
    {ε : ℝ} {H : ℕ} (hH : 1 / ((p : ℝ) ^ H * ((p : ℝ) - 1)) ≤ ε)
    (hm' : m + H + ⌈Real.log C / Real.log (p : ℝ)⌉₊ ≤ m') (k : ℕ) :
    (p : ℝ) ^ (-(k : ℝ) * ε) *
      ‖(polyBallRestrict R hmm').comp
        (ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k)‖ ≤
      (p : ℝ) ^ H * C := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hwk : 0 < (p : ℝ) ^ (-(k : ℝ) * ε) := Real.rpow_pos_of_pos hp0 _
  have hα : (p : ℝ) ^ H * C * (((p : ℝ) ^ (m' - m))⁻¹) ≤ 1 := by
    have hC_le : C ≤ (p : ℝ) ^ (⌈Real.log C / Real.log (p : ℝ)⌉₊) := by
      have hceil := (div_le_iff₀ hlogp).mp (Nat.le_ceil (Real.log C / Real.log (p : ℝ)))
      conv_lhs => rw [← Real.exp_log hCpos]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp0]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (mul_inv_le_iff₀ (pow_pos hp0 _)).mpr <| by
      simpa using (mul_le_mul_of_nonneg_left hC_le (pow_pos hp0 H).le).trans <|
        (pow_add (p : ℝ) H _).symm.trans_le (pow_le_pow_right₀ hp1.le (by omega))
  rw [← le_div_iff₀' hwk]
  refine norm_le_of_monomial _ (by positivity) fun a b c s ↦ ?_
  rw [ContinuousLinearMap.comp_apply, mahlerPoly_nilpDeriv_monomial_blocks, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun r hr ↦ ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I hI ↦ ?_
  have hra : r ≤ a := by have := Finset.mem_range.mp hr; omega
  have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
  have hIsub : I ⊆ Finset.range k := (Finset.mem_powersetCard.mp hI).1
  have hIcard : I.card = k - r := (Finset.mem_powersetCard.mp hI).2
  have hlen_le : (maximalBlocks I).length ≤ r + 1 := by
    have := maximalBlocks_length_le_gap hIsub; omega
  have hmult := norm_multinomial_inv_le (p := p) H k r ((maximalBlocks I).map Prod.snd)
    (by rw [maximalBlocks_sum_snd, hIcard]; omega)
  simp only [List.map_map, List.length_map] at hmult
  have hchoose : ‖(a.choose r : ℚ_[p])‖ ≤ 1 := by
    simpa [PadicInt.norm_def] using PadicInt.norm_le_one (a.choose r : ℤ_[p])
  have hcoeff_norm : ‖algebraMap ℚ_[p] R
      ((((r.factorial * ((maximalBlocks I).map fun x ↦ x.2.factorial).prod : ℕ) : ℚ_[p]) /
        (k.factorial : ℚ_[p])) * (a.choose r : ℚ_[p]))‖ ≤
      ((p : ℝ) ^ H) ^ (r + 1) * (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1))) := by
    rw [norm_algebraMap', norm_mul]
    refine (mul_le_mul hmult hchoose (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_one, ← pow_mul, ← Real.rpow_natCast (p : ℝ) (H * (r + 1)), ← Real.rpow_add hp0]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
    have hHlen : (H : ℝ) * ((maximalBlocks I).length : ℝ) ≤ (H * (r + 1) : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_left H hlen_le
    linarith
  rw [polyBallRestrict_monomial, norm_polyBallMonomial, norm_polyBallMonomial,
    show a - r + (b + r) + c = a + b + c by omega]
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hwk, mul_comm]
  have hrad_split : (((p : ℝ) ^ m')⁻¹) ^ (a + b + c) ≤
      (((p : ℝ) ^ (m' - m))⁻¹) ^ r * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c) := by
    have h1 : (((p : ℝ) ^ m')⁻¹) ^ (a + b + c) =
        (((p : ℝ) ^ (m' - m))⁻¹) ^ (a + b + c) * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c) := by
      rw [← mul_pow, ← mul_inv, ← pow_add, show m' - m + m = m' by omega]
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)) (by omega))
      (by positivity)
  have hblock_le : ‖nilpBlockOp p θ I s‖ ≤ C ^ (r + 1) * ‖s‖ :=
    (ContinuousLinearMap.le_ringOpNorm _ s).trans <| mul_le_mul_of_nonneg_right
      ((norm_nilpBlockOp_le hC hθ I).trans (pow_le_pow_right₀ hC hlen_le)) (norm_nonneg s)
  have hpow_r : ((p : ℝ) ^ H * C * ((p : ℝ) ^ (m' - m))⁻¹) ^ r ≤ 1 := pow_le_one₀ (by positivity) hα
  have hpow_k : (p : ℝ) ^ (-(k : ℝ) * ε) *
      (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1))) ≤ 1 := by
    rw [← Real.rpow_add hp0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1.le <| by
      rw [show -(k : ℝ) * ε + (k : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1)) =
        (k : ℝ) * (1 / ((p : ℝ) ^ H * ((p : ℝ) - 1)) - ε) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (sub_nonpos.mpr hH)
  calc (p : ℝ) ^ (-(k : ℝ) * ε) *
        (‖algebraMap ℚ_[p] R _ • nilpBlockOp p θ I s‖ * (((p : ℝ) ^ m')⁻¹) ^ (a + b + c))
      ≤ (p : ℝ) ^ (-(k : ℝ) * ε) *
        ((‖algebraMap ℚ_[p] R _‖ * ‖nilpBlockOp p θ I s‖) *
          ((((p : ℝ) ^ (m' - m))⁻¹) ^ r * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c))) := by
        gcongr; exact norm_smul_le _ _
    _ ≤ (p : ℝ) ^ (-(k : ℝ) * ε) *
        ((((p : ℝ) ^ H) ^ (r + 1) * (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1)))) *
          (C ^ (r + 1) * ‖s‖) *
          ((((p : ℝ) ^ (m' - m))⁻¹) ^ r * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c))) := by gcongr
    _ = ((p : ℝ) ^ H * C) *
        (((p : ℝ) ^ H * C * ((p : ℝ) ^ (m' - m))⁻¹) ^ r) *
        ((p : ℝ) ^ (-(k : ℝ) * ε) * (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1)))) *
        (‖s‖ * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c)) := by
        rw [pow_succ, pow_succ, mul_pow, mul_pow]; ring
    _ ≤ ((p : ℝ) ^ H * C) * 1 * 1 * (‖s‖ * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c)) := by gcongr
    _ = (p : ℝ) ^ H * C * (‖s‖ * (((p : ℝ) ^ m)⁻¹) ^ (a + b + c)) := by ring

omit [IsScalarTower ℤ_[p] ℚ_[p] R] in
private lemma stage_mahler_extension {V W : Type*}
    [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V]
    [NormedAddCommGroup W] [Module R W] [IsBoundedSMul R W]
    [IsUltrametricDist W] [CompleteSpace W]
    {ε B : ℝ} (ι : V →L[R] W) (T : V →L[R] V)
    (hB : ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (ContinuousLinearMap.mahlerPoly p T k)‖ ≤ B) :
    ∃! Φ : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] W),
      (∀ P : Polynomial R,
        Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R P) = ι.comp (Polynomial.aeval T P)) ∧
      (∀ g : PadicInt.EpsAnalytic p ε R,
        Φ g = ∑' k : ℕ, g.mahlerCoeff k • ι.comp (ContinuousLinearMap.mahlerPoly p T k)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (by simpa using hB 0)
  have hterm (g : PadicInt.EpsAnalytic p ε R) (k : ℕ) :
      ‖g.mahlerCoeff k • ι.comp (ContinuousLinearMap.mahlerPoly p T k)‖ ≤
        ((p : ℝ) ^ ((k : ℝ) * ε) * ‖g.mahlerCoeff k‖) * B := by
    have hc : (p : ℝ) ^ ((k : ℝ) * ε) * (p : ℝ) ^ (-(k : ℝ) * ε) = 1 := by
      rw [← Real.rpow_add hp0, show (k : ℝ) * ε + -(k : ℝ) * ε = 0 by ring, Real.rpow_zero]
    calc ‖g.mahlerCoeff k • ι.comp (ContinuousLinearMap.mahlerPoly p T k)‖
        ≤ ‖g.mahlerCoeff k‖ * ‖ι.comp (ContinuousLinearMap.mahlerPoly p T k)‖ :=
          ContinuousLinearMap.ringOpNorm_smul_le _ _
      _ = ((p : ℝ) ^ ((k : ℝ) * ε) * ‖g.mahlerCoeff k‖) *
          ((p : ℝ) ^ (-(k : ℝ) * ε) * ‖ι.comp (ContinuousLinearMap.mahlerPoly p T k)‖) := by
          calc _ = ((p : ℝ) ^ ((k : ℝ) * ε) * (p : ℝ) ^ (-(k : ℝ) * ε)) *
                (‖g.mahlerCoeff k‖ * ‖ι.comp (ContinuousLinearMap.mahlerPoly p T k)‖) := by
                rw [hc, one_mul]
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB k) (by positivity)
  have hsumm (g : PadicInt.EpsAnalytic p ε R) :
      Summable fun k : ℕ ↦ g.mahlerCoeff k • ι.comp (ContinuousLinearMap.mahlerPoly p T k) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero; rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (hterm g) ?_
    simpa [PadicInt.EpsAnalytic.mahlerCoeff_def] using g.isEpsAnalytic.mul_const B
  let Φ : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] W) :=
    LinearMap.mkContinuous
      { toFun g := ∑' k : ℕ, g.mahlerCoeff k • ι.comp (ContinuousLinearMap.mahlerPoly p T k)
        map_add' g₁ g₂ := by
          simp only [PadicInt.EpsAnalytic.mahlerCoeff_add, add_smul]
          exact (hsumm g₁).tsum_add (hsumm g₂)
        map_smul' r g := by
          simp only [PadicInt.EpsAnalytic.mahlerCoeff_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
          exact (hsumm g).tsum_const_smul r }
      B fun g ↦ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
        (mul_nonneg hB0 (norm_nonneg g)) fun k ↦ (hterm g k).trans <| by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left
            (PadicInt.EpsAnalytic.weight_mul_norm_mahlerCoeff_le g k) hB0
  have hbasis (k : ℕ) : Φ (PadicInt.EpsAnalytic.mahlerBasis p ε R k) =
      ι.comp (ContinuousLinearMap.mahlerPoly p T k) := by
    change ∑' n : ℕ, (PadicInt.EpsAnalytic.mahlerBasis p ε R k).mahlerCoeff n •
      ι.comp (ContinuousLinearMap.mahlerPoly p T n) = _
    rw [tsum_eq_single k fun n hn ↦ by simp [hn]]; simp
  have hpoly (P : Polynomial R) :
      Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R P) = ι.comp (Polynomial.aeval T P) := by
    have hmon (n : ℕ) : (descPochhammer R n).Monic := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [descPochhammer_succ_right, show Polynomial.X - (n : Polynomial R) =
          Polynomial.X - Polynomial.C (n : R) by simp]
        exact ih.mul (Polynomial.monic_X_sub_C (n : R))
    have hdesc (k : ℕ) :
        Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R (descPochhammer R k)) =
          ι.comp (Polynomial.aeval T (descPochhammer R k)) := by
      rw [← PadicInt.EpsAnalytic.factorial_smul_mahlerBasis, map_nsmul, hbasis,
        ← ContinuousLinearMap.factorial_smul_mahlerPoly (p := p)]
      ext v; simp
    have hspan : ∀ n : ℕ, ∀ Q : Polynomial R, Q.natDegree ≤ n →
        Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R Q) = ι.comp (Polynomial.aeval T Q) := by
      intro n; induction n with
      | zero =>
        intro Q hQ
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ),
          PadicInt.EpsAnalytic.ofPolynomial_C, Algebra.algebraMap_eq_smul_one, map_smul,
          ← PadicInt.EpsAnalytic.mahlerBasis_zero, hbasis, ContinuousLinearMap.mahlerPoly_zero,
          Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def,
          ContinuousLinearMap.comp_smul]
      | succ n ih =>
        intro Q hQ
        by_cases hdeg : Q.natDegree ≤ n
        · exact ih Q hdeg
        · have hdeq : Q.natDegree = n + 1 := by omega
          have hRnt : Nontrivial R := ⟨⟨Q.leadingCoeff, 0,
            Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeq)⟩⟩
          have hnd : ∀ k : ℕ, (descPochhammer R k).natDegree = k := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [descPochhammer_succ_right, show Polynomial.X - (k : Polynomial R) =
                Polynomial.X - Polynomial.C (k : R) by simp,
                (hmon k).natDegree_mul (Polynomial.monic_X_sub_C (k : R)), ihk,
                @Polynomial.natDegree_X_sub_C _ _ hRnt]
          set Q' : Polynomial R := Q - Polynomial.C Q.leadingCoeff * descPochhammer R (n + 1)
          have hQ'_deg : Q'.natDegree ≤ n :=
            Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              by_cases hj1 : j = n + 1
              · subst hj1
                have hmc : (descPochhammer R (n + 1)).coeff (n + 1) = 1 := by
                  simpa [hnd (n + 1)] using (hmon (n + 1)).coeff_natDegree
                have hqc : Q.coeff (n + 1) = Q.leadingCoeff := by
                  simpa [hdeq] using Q.coeff_natDegree
                rw [hmc, mul_one, hqc, sub_self]
              · have hgt : n + 1 < j := by omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeq.trans_lt hgt),
                  Polynomial.coeff_eq_zero_of_natDegree_lt ((hnd (n + 1)).trans_lt hgt),
                  mul_zero, sub_zero]
          rw [show Q = Q' + Polynomial.C Q.leadingCoeff * descPochhammer R (n + 1) by ring,
            map_add, map_add, map_add, ContinuousLinearMap.comp_add, ih Q' hQ'_deg, map_mul,
            PadicInt.EpsAnalytic.ofPolynomial_C, ← Algebra.smul_def, map_smul, hdesc, map_mul,
            Polynomial.aeval_C, ← Algebra.smul_def, ContinuousLinearMap.comp_smul]
    exact hspan P.natDegree P le_rfl
  exact ⟨Φ, ⟨hpoly, fun _ ↦ rfl⟩, fun Ψ ⟨hΨ, _⟩ ↦
    ContinuousLinearMap.ext <| congrFun <|
      PadicInt.EpsAnalytic.denseRange_ofPolynomial.equalizer Ψ.continuous Φ.continuous <|
        funext fun P ↦ (hΨ P).trans (hpoly P).symm⟩

/-- **Radius-shrinking `ε`-analytic stage extension (`\label{thm:nilp-deriv-eps-ext}`(b))**:
assuming `HasContinuousAction p θ`, for every `ε > 0` there exists `d : ℕ` such that for all
`m, m' : ℕ` with `m + d ≤ m'`, there is a unique continuous `R`-linear map
`PadicInt.EpsAnalytic p ε R →L[R] (PolyBall p m S →L[R] PolyBall p m' S)` extending polynomial
evaluation `P ↦ polyBallRestrict hmm' ∘ P(nilpDeriv p m θ)`, given explicitly by the Mahler
series. -/
theorem existsUnique_stageAction_nilpDeriv {θ : S →L[R] S}
    (hθ : PaperLib.ContinuousLinearMap.HasContinuousAction p θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∀ (m m' : ℕ) (hmd : m + d ≤ m'),
      ∃! Φ : PadicInt.EpsAnalytic p ε R →L[R] (PolyBall p m S →L[R] PolyBall p m' S),
        (∀ P : Polynomial R,
          Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R P) =
            (polyBallRestrict R (by omega : m ≤ m')).comp (Polynomial.aeval (nilpDeriv p m θ) P)) ∧
        (∀ g : PadicInt.EpsAnalytic p ε R,
          Φ g = ∑' k : ℕ, g.mahlerCoeff k •
            (polyBallRestrict R (by omega : m ≤ m')).comp
              (ContinuousLinearMap.mahlerPoly p (nilpDeriv p m θ) k)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  obtain ⟨C₀, hC₀⟩ := (PaperLib.ContinuousLinearMap.hasContinuousAction_iff θ).mp hθ
  set C : ℝ := max C₀ 1
  obtain ⟨H, hH⟩ := exists_pow_lt_of_lt_one (mul_pos hε (sub_pos.mpr hp1))
    (inv_lt_one_of_one_lt₀ hp1)
  have hH_le : 1 / ((p : ℝ) ^ H * ((p : ℝ) - 1)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos (pow_pos hp0 H) (sub_pos.mpr hp1))]
    rw [inv_pow] at hH; linarith [(inv_lt_iff_one_lt_mul₀ (pow_pos hp0 H)).mp hH]
  refine ⟨H + ⌈Real.log C / Real.log (p : ℝ)⌉₊, fun m m' hmd ↦ ?_⟩
  exact stage_mahler_extension (polyBallRestrict R (by omega : m ≤ m')) (nilpDeriv p m θ)
    fun k ↦ norm_polyBallRestrict_comp_mahlerPoly_nilpDeriv_le (by omega) (le_max_right _ _)
      (fun n ↦ (hC₀ n).trans (le_max_left _ _)) hH_le ((Nat.add_assoc m H _).symm ▸ hmd) k

omit [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [NormedAlgebra ℚ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R] [CompleteSpace S] in
private lemma polyBallRestrict_comp_aeval {m m' : ℕ} (hmm' : m ≤ m') (θ : S →L[R] S)
    (P : Polynomial R) :
    (polyBallRestrict R hmm').comp (Polynomial.aeval (nilpDeriv p m θ) P) =
      (Polynomial.aeval (nilpDeriv p m' θ) P).comp (polyBallRestrict R hmm') := by
  have hpow (n : ℕ) : (polyBallRestrict R hmm').comp (nilpDeriv p m θ ^ n) =
      (nilpDeriv p m' θ ^ n).comp (polyBallRestrict R hmm') := by
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.comp_assoc, polyBallRestrict_comp_nilpDeriv hmm' θ,
        ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hpow n]

private lemma exists_colimit_epsAnalyticAction_nilpDeriv {θ : S →L[R] S}
    (hθ : PaperLib.ContinuousLinearMap.HasContinuousAction p θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : PadicInt.EpsAnalytic p ε R →ₐ[R] Module.End R (PolyBallColimit p R S),
      Φ (PadicInt.EpsAnalytic.idFun p ε R) = nilpDerivColimit θ ∧
      ∀ v : PolyBallColimit p R S, ∃ (m : ℕ) (φ : PadicInt.EpsAnalytic p ε R → PolyBall p m S),
        Continuous φ ∧ ∀ g, Φ g v =
          Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S)
            (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap) m (φ g) := by
  let f : ∀ m m', m ≤ m' → PolyBall p m S →ₗ[R] PolyBall p m' S :=
    fun _ _ h ↦ (polyBallRestrict R h).toLinearMap
  obtain ⟨d, hd⟩ := existsUnique_stageAction_nilpDeriv hθ hε
  choose φ hφpoly _ using fun m : ℕ ↦ (hd m (m + d) le_rfl).exists
  have hcompat (m₁ m₂ : ℕ) (h₁₂ : m₁ ≤ m₂) (g : PadicInt.EpsAnalytic p ε R)
      (x : PolyBall p m₁ S) :
      Module.DirectLimit.of R ℕ (fun m ↦ PolyBall p m S) f (m₂ + d)
          (φ m₂ g (polyBallRestrict R h₁₂ x)) =
        Module.DirectLimit.of R ℕ (fun m ↦ PolyBall p m S) f (m₁ + d) (φ m₁ g x) := by
    have h₁ : m₁ + d ≤ m₂ + d := Nat.add_le_add_right h₁₂ d
    suffices heq : (φ m₂ g).comp (polyBallRestrict R h₁₂) =
        (polyBallRestrict R h₁).comp (φ m₁ g) by
      rw [← ContinuousLinearMap.comp_apply, heq, ContinuousLinearMap.comp_apply]
      exact Module.DirectLimit.of_f (G := fun m ↦ PolyBall p m S) (f := f) (i := m₁ + d)
        (j := m₂ + d) (hij := h₁)
    refine congrFun (PadicInt.EpsAnalytic.denseRange_ofPolynomial.equalizer
      ((ContinuousLinearMap.lipschitzWith_comp_comp (ContinuousLinearMap.id R _)
        (polyBallRestrict R h₁₂)).continuous.comp (φ m₂).continuous)
      ((ContinuousLinearMap.lipschitzWith_comp_comp (polyBallRestrict R h₁)
        (ContinuousLinearMap.id R _)).continuous.comp (φ m₁).continuous)
      (funext fun P ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
        rw [hφpoly m₂ P, hφpoly m₁ P, ContinuousLinearMap.comp_assoc,
          ← polyBallRestrict_comp_aeval h₁₂ θ P, ← ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc, polyBallRestrict_comp, polyBallRestrict_comp])) g
  have hmul_stage (m : ℕ) (g₁ g₂ : PadicInt.EpsAnalytic p ε R) :
      (φ (m + d) g₁).comp (φ m g₂) =
        (polyBallRestrict R (Nat.le_add_right (m + d) d)).comp (φ m (g₁ * g₂)) := by
    have hmul_poly (P₁ P₂ : Polynomial R) :
        (φ (m + d) (PadicInt.EpsAnalytic.ofPolynomial p ε R P₁)).comp
          (φ m (PadicInt.EpsAnalytic.ofPolynomial p ε R P₂)) =
        (polyBallRestrict R (Nat.le_add_right (m + d) d)).comp
          (φ m (PadicInt.EpsAnalytic.ofPolynomial p ε R P₁ *
            PadicInt.EpsAnalytic.ofPolynomial p ε R P₂)) := by
      rw [← map_mul, hφpoly (m + d) P₁, hφpoly m P₂, hφpoly m (P₁ * P₂), map_mul,
        ContinuousLinearMap.mul_def]
      calc ((polyBallRestrict R (Nat.le_add_right (m + d) d)).comp
              (Polynomial.aeval (nilpDeriv p (m + d) θ) P₁)).comp
              ((polyBallRestrict R (Nat.le_add_right m d)).comp
                (Polynomial.aeval (nilpDeriv p m θ) P₂))
          = (polyBallRestrict R (Nat.le_add_right (m + d) d)).comp
              (((Polynomial.aeval (nilpDeriv p (m + d) θ) P₁).comp
                (polyBallRestrict R (Nat.le_add_right m d))).comp
                (Polynomial.aeval (nilpDeriv p m θ) P₂)) := by ext y; rfl
        _ = (polyBallRestrict R (Nat.le_add_right (m + d) d)).comp
              (((polyBallRestrict R (Nat.le_add_right m d)).comp
                (Polynomial.aeval (nilpDeriv p m θ) P₁)).comp
                (Polynomial.aeval (nilpDeriv p m θ) P₂)) := by
            rw [← polyBallRestrict_comp_aeval (Nat.le_add_right m d) θ P₁]
        _ = _ := by ext y; rfl
    have hmul_left (P₂ : Polynomial R) (g₁ : PadicInt.EpsAnalytic p ε R) :
        (φ (m + d) g₁).comp (φ m (PadicInt.EpsAnalytic.ofPolynomial p ε R P₂)) =
        (polyBallRestrict R (Nat.le_add_right (m + d) d)).comp
          (φ m (g₁ * PadicInt.EpsAnalytic.ofPolynomial p ε R P₂)) :=
      congrFun (PadicInt.EpsAnalytic.denseRange_ofPolynomial.equalizer
        ((ContinuousLinearMap.lipschitzWith_comp_comp (ContinuousLinearMap.id R _)
          (φ m (PadicInt.EpsAnalytic.ofPolynomial p ε R P₂))).continuous.comp
          (φ (m + d)).continuous)
        (((ContinuousLinearMap.lipschitzWith_comp_comp
          (polyBallRestrict R (Nat.le_add_right (m + d) d))
          (ContinuousLinearMap.id R _)).continuous.comp (φ m).continuous).comp <|
          AddMonoidHomClass.continuous_of_bound
            ({ toFun := (· * PadicInt.EpsAnalytic.ofPolynomial p ε R P₂)
               map_zero' := zero_mul _, map_add' := fun _ _ ↦ add_mul _ _ _ } :
              PadicInt.EpsAnalytic p ε R →+ PadicInt.EpsAnalytic p ε R)
            ‖PadicInt.EpsAnalytic.ofPolynomial p ε R P₂‖ fun g ↦ by
              rw [mul_comm]; exact PadicInt.EpsAnalytic.norm_mul_le' hε.le g _)
        (funext fun P₁ ↦ by
          simp only [Function.comp_apply, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          exact hmul_poly P₁ P₂)) g₁
    exact congrFun (PadicInt.EpsAnalytic.denseRange_ofPolynomial.equalizer
      ((ContinuousLinearMap.lipschitzWith_comp_comp (φ (m + d) g₁)
        (ContinuousLinearMap.id R _)).continuous.comp (φ m).continuous)
      (((ContinuousLinearMap.lipschitzWith_comp_comp
        (polyBallRestrict R (Nat.le_add_right (m + d) d))
        (ContinuousLinearMap.id R _)).continuous.comp (φ m).continuous).comp <|
        AddMonoidHomClass.continuous_of_bound
          ({ toFun := (g₁ * ·), map_zero' := mul_zero _, map_add' := fun _ _ ↦ mul_add _ _ _ } :
            PadicInt.EpsAnalytic p ε R →+ PadicInt.EpsAnalytic p ε R)
          ‖g₁‖ fun g ↦ PadicInt.EpsAnalytic.norm_mul_le' hε.le g₁ g)
      (funext fun P₂ ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.comp_id,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        exact hmul_left P₂ g₁)) g₂
  let Φfun (g : PadicInt.EpsAnalytic p ε R) : Module.End R (PolyBallColimit p R S) :=
    Module.DirectLimit.lift R ℕ (fun m ↦ PolyBall p m S) f
      (fun m ↦ (Module.DirectLimit.of R ℕ (fun m ↦ PolyBall p m S) f (m + d)).comp
        (φ m g).toLinearMap)
      fun m₁ m₂ h₁₂ x ↦ hcompat m₁ m₂ h₁₂ g x
  have hΦ_of (g : PadicInt.EpsAnalytic p ε R) (m : ℕ) (x : PolyBall p m S) :
      Φfun g (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x) =
        Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f (m + d) (φ m g x) :=
    Module.DirectLimit.lift_of _ _ _
  let Φalg : PadicInt.EpsAnalytic p ε R →ₐ[R] Module.End R (PolyBallColimit p R S) :=
    { toFun := Φfun
      map_one' := LinearMap.ext fun v ↦ by
        obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of v
        have h1 := hφpoly m 1
        rw [show PadicInt.EpsAnalytic.ofPolynomial p ε R 1 = 1 from map_one _,
          Polynomial.aeval_one, ContinuousLinearMap.one_def,
          ContinuousLinearMap.comp_id] at h1
        change Φfun 1 (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x) = _
        rw [hΦ_of, h1]
        exact Module.DirectLimit.of_f (G := fun k ↦ PolyBall p k S) (f := f) (i := m)
          (j := m + d) (hij := Nat.le_add_right m d)
      map_mul' g₁ g₂ := LinearMap.ext fun v ↦ by
        obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of v
        rw [mul_apply_eq_comp]
        change Φfun (g₁ * g₂) (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x) =
          Φfun g₁ (Φfun g₂ (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x))
        rw [hΦ_of, hΦ_of, hΦ_of, ← Module.DirectLimit.of_f (G := fun k ↦ PolyBall p k S)
          (f := f) (hij := Nat.le_add_right (m + d) d)]
        exact congrArg _ (DFunLike.congr_fun (hmul_stage m g₁ g₂).symm x)
      map_zero' := LinearMap.ext fun v ↦ by
        obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of v
        change Φfun 0 (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x) = 0
        rw [hΦ_of, map_zero, zero_apply, map_zero]
      map_add' g₁ g₂ := LinearMap.ext fun v ↦ by
        obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of v
        change Φfun (g₁ + g₂) (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x) =
          Φfun g₁ (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x) +
            Φfun g₂ (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x)
        rw [hΦ_of, hΦ_of, hΦ_of, map_add, add_apply, map_add]
      commutes' c := LinearMap.ext fun v ↦ by
        obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of v
        have hc := hφpoly m (Polynomial.C c)
        rw [PadicInt.EpsAnalytic.ofPolynomial_C, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one (A := PolyBall p m S →L[R] PolyBall p m S),
          ContinuousLinearMap.one_def, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.comp_id] at hc
        change Φfun (algebraMap R _ c)
            (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x) =
          c • Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x
        rw [hΦ_of, hc, FunLike.coe_smul, Pi.smul_apply, map_smul]
        exact congrArg (c • ·) (Module.DirectLimit.of_f (G := fun k ↦ PolyBall p k S)
          (f := f) (i := m) (j := m + d) (hij := Nat.le_add_right m d)) }
  refine ⟨Φalg, ?_, ?_⟩
  · refine LinearMap.ext fun v ↦ ?_
    obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of v
    have hx := hφpoly m Polynomial.X
    rw [PadicInt.EpsAnalytic.ofPolynomial_X, Polynomial.aeval_X] at hx
    change Φfun (PadicInt.EpsAnalytic.idFun p ε R)
        (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x) =
      nilpDerivColimit θ (Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S) f m x)
    rw [hΦ_of, hx, nilpDerivColimit_of]
    exact Module.DirectLimit.of_f (G := fun k ↦ PolyBall p k S) (f := f) (i := m)
      (j := m + d) (hij := Nat.le_add_right m d)
  · intro v
    obtain ⟨m, x, hx⟩ := Module.DirectLimit.exists_of v
    have hcont : Continuous (fun g ↦ φ m g x) :=
      (LipschitzWith.of_dist_le_mul (K := ‖φ m‖₊ * ‖x‖₊) fun g₁ g₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← sub_apply, ← map_sub]
        exact (ContinuousLinearMap.le_ringOpNorm _ x).trans <|
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_ringOpNorm _ _)
            (norm_nonneg x)).trans_eq (mul_right_comm _ _ _)).continuous
    refine ⟨m + d, fun g ↦ φ m g x, hcont, fun g ↦ ?_⟩
    rw [← hx]
    exact hΦ_of g m x

/-- **Unique colimit locally analytic action (`\label{thm:nilp-deriv-eps-ext}`(b))**: assuming
`HasContinuousAction p θ`, `nilpDerivColimit θ` admits a unique compatible family of `R`-algebra
homomorphisms `PadicInt.EpsAnalytic p ε R →ₐ[R] Module.End R (PolyBallColimit p R S)` (`ε > 0`)
sending `idFun` to `nilpDerivColimit θ` and factoring continuously through a finite stage on every
element. -/
theorem existsUnique_colimit_locallyAnalyticAction_nilpDeriv {θ : S →L[R] S}
    (hθ : PaperLib.ContinuousLinearMap.HasContinuousAction p θ) :
    ∃! Φ : ∀ (ε : ℝ) (_ : 0 < ε),
        PadicInt.EpsAnalytic p ε R →ₐ[R] Module.End R (PolyBallColimit p R S),
      (∀ ε (hε : 0 < ε), Φ ε hε (PadicInt.EpsAnalytic.idFun p ε R) = nilpDerivColimit θ) ∧
      (∀ ε (hε : 0 < ε) (v : PolyBallColimit p R S),
        ∃ (m : ℕ) (φ : PadicInt.EpsAnalytic p ε R → PolyBall p m S), Continuous φ ∧
          ∀ g, Φ ε hε g v = Module.DirectLimit.of R ℕ (fun k ↦ PolyBall p k S)
            (fun _ _ h ↦ (polyBallRestrict R h).toLinearMap) m (φ g)) ∧
      (∀ ε₁ ε₂ (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) (g : PadicInt.EpsAnalytic p ε₂ R),
        Φ ε₁ hε₁ (PadicInt.EpsAnalytic.mono hle g) = Φ ε₂ (hε₁.trans_le hle) g) := by
  let f : ∀ m m', m ≤ m' → PolyBall p m S →ₗ[R] PolyBall p m' S :=
    fun _ _ h ↦ (polyBallRestrict R h).toLinearMap
  choose Φ hΦid hΦfac using fun ε (hε : 0 < ε) ↦ exists_colimit_epsAnalyticAction_nilpDeriv hθ hε
  refine ⟨Φ, ⟨hΦid, hΦfac, fun ε₁ ε₂ hε₁ hle g ↦ ?_⟩, fun Ψ ⟨hΨid, hΨfac, _⟩ ↦ ?_⟩
  · have hcomp :
        (Φ ε₁ hε₁).comp (PadicInt.EpsAnalytic.mono hle).toAlgHom = Φ ε₂ (hε₁.trans_le hle) :=
      PaperLib.PadicInt.directLimit_epsAnalyticAction_unique (f := f)
        (fun _ _ h ↦ polyBallRestrict_injective R h) (fun _ _ h ↦ (polyBallRestrict R h).continuous)
        (Φ := (Φ ε₁ hε₁).comp (PadicInt.EpsAnalytic.mono hle).toAlgHom)
        (Ψ := Φ ε₂ (hε₁.trans_le hle))
        (fun v ↦ by
          obtain ⟨m, φ, hφc, hφ⟩ := hΦfac ε₁ hε₁ v
          exact ⟨m, φ ∘ PadicInt.EpsAnalytic.mono hle,
            hφc.comp (PadicInt.EpsAnalytic.mono hle).continuous, fun g ↦ hφ _⟩)
        (hΦfac ε₂ (hε₁.trans_le hle)) (by simp [hΦid])
    exact DFunLike.congr_fun hcomp g
  · funext ε hε
    exact PaperLib.PadicInt.directLimit_locallyAnalyticAction_unique (f := f)
      (fun _ _ h ↦ polyBallRestrict_injective R h) (fun _ _ h ↦ (polyBallRestrict R h).continuous)
      hΨfac hΦfac (fun ε' hε' ↦ (hΨid ε' hε').trans (hΦid ε' hε').symm) ε hε

end Extensions

/-! ### Section 2: Sharpness counterexample and nontrivial witnesses on `ℚ_[p]` -/

section Counterexample

variable {p : ℕ} [hp : Fact p.Prime]

private lemma coeff_pow_log_eq_factorial_mul_coeff_mahler (k r : ℕ) :
    PowerSeries.coeff k ((PowerSeries.log ℚ_[p]) ^ r) =
      (r.factorial : ℚ_[p]) * ((k.factorial : ℚ_[p])⁻¹ * (descPochhammer ℚ_[p] k).coeff r) := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, PowerSeries.constantCoeff_log,
        zero_pow (Nat.succ_ne_zero r), descPochhammer_zero, Polynomial.coeff_one,
        Nat.succ_ne_zero, ↓reduceIte, mul_zero]
  | succ k ih =>
    cases r with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, Nat.factorial_zero,
        Nat.cast_one, one_mul]
      have hc0 : ∀ n : ℕ, (descPochhammer ℚ_[p] (n + 1)).coeff 0 = 0 := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn => rw [descPochhammer_succ_right, Polynomial.mul_coeff_zero, ihn, zero_mul]
      rw [hc0 k, mul_zero]
    | succ r =>
      have hk1 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      apply mul_left_cancel₀ hk1
      have hderiv_pow :
          (1 + PowerSeries.X : PowerSeries ℚ_[p]) *
            PowerSeries.derivative ((PowerSeries.log ℚ_[p]) ^ (r + 1)) =
          ((r + 1 : ℕ) : ℚ_[p]) • (PowerSeries.log ℚ_[p]) ^ r := by
        rw [PowerSeries.derivative_pow, Algebra.smul_def, ← PowerSeries.C_eq_algebraMap]
        calc (1 + PowerSeries.X) *
              (((r + 1 : ℕ) : PowerSeries ℚ_[p]) * PowerSeries.log ℚ_[p] ^ r *
                PowerSeries.derivative (PowerSeries.log ℚ_[p]))
            = ((r + 1 : ℕ) : PowerSeries ℚ_[p]) * PowerSeries.log ℚ_[p] ^ r *
                (PowerSeries.derivative (PowerSeries.log ℚ_[p]) * (1 + PowerSeries.X)) := by ring
          _ = PowerSeries.C ((r + 1 : ℕ) : ℚ_[p]) * PowerSeries.log ℚ_[p] ^ r := by
              rw [PowerSeries.derivative_log_mul_one_add_X, mul_one, map_natCast]
      have hcoeff_eq := congrArg (PowerSeries.coeff k) hderiv_pow
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_smul,
        smul_eq_mul] at hcoeff_eq
      have hXterm :
          PowerSeries.coeff k
              (PowerSeries.X * PowerSeries.derivative ((PowerSeries.log ℚ_[p]) ^ (r + 1))) =
            (k : ℚ_[p]) * PowerSeries.coeff k ((PowerSeries.log ℚ_[p]) ^ (r + 1)) := by
        cases k with
        | zero => simp
        | succ k' =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
      rw [hXterm] at hcoeff_eq
      have hdesc_coeff :
          (descPochhammer ℚ_[p] (k + 1)).coeff (r + 1) =
            (descPochhammer ℚ_[p] k).coeff r -
              (k : ℚ_[p]) * (descPochhammer ℚ_[p] k).coeff (r + 1) := by
        rw [descPochhammer_succ_right, show Polynomial.X - (k : Polynomial ℚ_[p]) =
          Polynomial.X - Polynomial.C (k : ℚ_[p]) by simp, mul_sub, Polynomial.coeff_sub,
          Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, mul_comm]
      have h1 :
          ((k + 1 : ℕ) : ℚ_[p]) * PowerSeries.coeff (k + 1) ((PowerSeries.log ℚ_[p]) ^ (r + 1)) =
            ((r + 1 : ℕ) : ℚ_[p]) * PowerSeries.coeff k ((PowerSeries.log ℚ_[p]) ^ r) -
              (k : ℚ_[p]) * PowerSeries.coeff k ((PowerSeries.log ℚ_[p]) ^ (r + 1)) := by
        push_cast at hcoeff_eq ⊢; linear_combination hcoeff_eq
      rw [h1, ih r, ih (r + 1), hdesc_coeff, Nat.factorial_succ r, Nat.factorial_succ k]
      push_cast; field_simp [hk1, Nat.cast_ne_zero.mpr k.factorial_ne_zero]

private lemma nilpDeriv_zero_pow_monomial (n r : ℕ) :
    (nilpDeriv p 0 (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]) ^ n) (polyBallMonomial p 0 r 0 0 1) =
      if n ≤ r then polyBallMonomial p 0 (r - n) n 0 (r.descFactorial n : ℚ_[p]) else 0 := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    by_cases hnr : n ≤ r
    · simp only [hnr, ↓reduceIte, nilpDeriv_monomial, zero_apply,
        polyBallMonomial_zero_coeff, zero_add]
      by_cases hnr1 : n + 1 ≤ r
      · simp only [show r - n ≠ 0 by omega, hnr1, ↓reduceIte,
          show r - n - 1 = r - (n + 1) by omega, Nat.descFactorial_succ, nsmul_eq_mul, Nat.cast_mul]
      · simp [show r - n = 0 by omega, hnr1]
    · simp [hnr, show ¬ n + 1 ≤ r by omega]

private lemma coeff_Y_mahlerPoly_nilpDeriv_zero (k r : ℕ) :
    MvPowerSeries.coeff (monomialExp 0 r 0)
        (ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) k
          (polyBallMonomial p 0 r 0 0 1) : MvPowerSeries (Fin 3) ℚ_[p]) =
      (r.factorial : ℚ_[p]) * ((k.factorial : ℚ_[p])⁻¹ * (descPochhammer ℚ_[p] k).coeff r) := by
  have haeval (P : Polynomial ℚ_[p]) :
      MvPowerSeries.coeff (monomialExp 0 r 0)
          (Polynomial.aeval (nilpDeriv p 0 (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) P
            (polyBallMonomial p 0 r 0 0 1) : MvPowerSeries (Fin 3) ℚ_[p]) =
        (r.factorial : ℚ_[p]) * P.coeff r := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [map_add, FunLike.coe_add, Pi.add_apply, Subring.coe_add, hP, hQ,
        Polynomial.coeff_add, mul_add]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, FunLike.coe_smul, Pi.smul_apply,
        TauCeti.MvPowerSeries.coe_smul_isRestrictedSubring, MvPowerSeries.coeff_smul,
        nilpDeriv_zero_pow_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hnr : n = r
      · subst hnr; simp [Nat.descFactorial_self, mul_comm]
      · simp only [hnr, ↓reduceIte, mul_zero]
        split_ifs with hle
        · rw [coe_polyBallMonomial, MvPowerSeries.coeff_monomial,
            ite_eq_right (fun heq ↦ by rw [monomialExp_eq_iff] at heq; omega), mul_zero]
        · simp
  rw [ContinuousLinearMap.mahlerPoly_def, Algebra.algebraMap_self, RingHom.id_apply,
    FunLike.coe_smul, Pi.smul_apply, TauCeti.MvPowerSeries.coe_smul_isRestrictedSubring,
    MvPowerSeries.coeff_smul, haeval]
  ring

private lemma isRestricted_log_padic {ε : ℝ} (hε : 0 < ε) :
    PowerSeries.IsRestricted ((p : ℝ) ^ (-ε)) (PowerSeries.log ℚ_[p]) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  rw [PowerSeries.isRestricted_iff']
  have hlt1 : (p : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hε)
  refine squeeze_zero (fun _ ↦ by positivity) (fun j ↦ ?_)
    (tendsto_self_mul_const_pow_of_lt_one (Real.rpow_pos_of_pos hp0 _).le hlt1)
  rw [PowerSeries.coeff_log]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp only [hj, ↓reduceIte, map_div₀, map_pow, map_neg, map_one, map_natCast, norm_div,
      norm_pow, norm_neg, norm_one, one_pow, one_div]
    have hnorm_inv : ‖(j : ℚ_[p])‖⁻¹ ≤ (j : ℝ) := by
      rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hj), Padic.valuation_natCast,
        zpow_neg, inv_inv, zpow_natCast]
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) (pow_multiplicity_dvd p j)
    exact mul_le_mul_of_nonneg_right hnorm_inv (by positivity)

/-- **Unbounded weighted Mahler norms for `nilpDeriv p m 0`
(`\label{prop:nilp-deriv-counterexample}`)**: for every `m : ℕ` and every `0 < ε < 1 / p`,
`p ^ (-k * ε) * ‖mahlerPoly p (nilpDeriv p m 0) k‖` is unbounded in `k`. -/
theorem unbounded_weighted_norm_mahlerPoly_nilpDeriv_zero (m : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / (p : ℝ)) (B : ℝ) :
    ∃ k : ℕ, B < (p : ℝ) ^ (-(k : ℝ) * ε) *
      ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p m (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) k‖ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  set ρ : ℝ := (p : ℝ) ^ (-ε)
  have : Fact (0 < ρ) := ⟨Real.rpow_pos_of_pos hp0 _⟩
  let L : PowerSeries.IsRestricted.subring (R := ℚ_[p]) ρ :=
    ⟨PowerSeries.log ℚ_[p], isRestricted_log_padic hε0⟩
  have hL_ge : (p : ℝ) ^ (1 - (p : ℝ) * ε) ≤ ‖L‖ := by
    have h := TauCeti.PowerSeries.norm_coeff_mul_pow_le L p
    have hcoeff_p : ‖(L : PowerSeries ℚ_[p]).coeff p‖ = (p : ℝ) := by
      change ‖PowerSeries.coeff p (PowerSeries.log ℚ_[p])‖ = (p : ℝ)
      rw [PowerSeries.coeff_log, ite_eq_right hp.out.ne_zero, map_div₀, map_pow, map_neg, map_one,
        map_natCast, norm_div, norm_pow, norm_neg, norm_one, one_pow, Padic.norm_p, one_div,
        inv_inv]
    have hρp : ρ ^ p = (p : ℝ) ^ (-(p : ℝ) * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; ring
    rw [hcoeff_p, hρp] at h
    conv_lhs at h => arg 1; rw [← Real.rpow_one (p : ℝ)]
    rw [← Real.rpow_add hp0, show (1 : ℝ) + -(p : ℝ) * ε = 1 - (p : ℝ) * ε by ring] at h
    exact h
  have hgt1 : 1 < ‖L‖ :=
    (Real.one_lt_rpow hp1 (by linarith [(lt_div_iff₀ hp0).mp hε])).trans_le hL_ge
  obtain ⟨r, hr⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt1).eventually_gt_atTop B |>.exists
  have hex_k : ∃ k : ℕ, B < ‖((L ^ r : PowerSeries.IsRestricted.subring (R := ℚ_[p]) ρ) :
      PowerSeries ℚ_[p]).coeff k‖ * ρ ^ k := by
    by_contra hnot; push Not at hnot
    have hle : ‖L ^ r‖ ≤ B := TauCeti.PowerSeries.norm_le_iff.mpr hnot
    rw [norm_pow] at hle; linarith
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨k, hk.trans_le ?_⟩
  rw [norm_mahlerPoly_nilpDeriv_eq m (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]) k]
  have hρk : ρ ^ k = (p : ℝ) ^ (-(k : ℝ) * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; ring
  have hcoeff_eq :
      ((L ^ r : PowerSeries.IsRestricted.subring (R := ℚ_[p]) ρ) : PowerSeries ℚ_[p]).coeff k =
        MvPowerSeries.coeff (monomialExp 0 r 0)
          (ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) k
            (polyBallMonomial p 0 r 0 0 1) : MvPowerSeries (Fin 3) ℚ_[p]) := by
    rw [SubmonoidClass.coe_pow, coeff_Y_mahlerPoly_nilpDeriv_zero]
    exact coeff_pow_log_eq_factorial_mul_coeff_mahler k r
  have hnorm_le :
      ‖MvPowerSeries.coeff (monomialExp 0 r 0)
          (ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) k
            (polyBallMonomial p 0 r 0 0 1) : MvPowerSeries (Fin 3) ℚ_[p])‖ ≤
        ‖ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) k‖ := by
    have h1 := MvPowerSeries.norm_coeff_mul_prod_le
      (ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) k
        (polyBallMonomial p 0 r 0 0 1)) (monomialExp 0 r 0)
    rw [prod_polyBallRadius, pow_zero, inv_one, one_pow, mul_one] at h1
    have h2 := ContinuousLinearMap.le_ringOpNorm
      (ContinuousLinearMap.mahlerPoly p (nilpDeriv p 0 (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) k)
      (polyBallMonomial p 0 r 0 0 1)
    rw [norm_polyBallMonomial, norm_one, pow_zero, inv_one, one_pow, mul_one, mul_one] at h2
    exact h1.trans h2
  rw [hρk, hcoeff_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_pos_of_pos hp0 _).le

/-- **Failure of fixed-radius `ε`-analytic extension (`\label{prop:nilp-deriv-counterexample}`)**:
for every `m : ℕ` and every `0 < ε < 1 / p`, `nilpDeriv p m 0` on `PolyBall p m ℚ_[p]` does not
extend to an `ε`-analytic action. -/
theorem not_hasEpsAnalyticAction_nilpDeriv_zero (m : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / (p : ℝ)) :
    ¬ PaperLib.ContinuousLinearMap.HasEpsAnalyticAction p ε
        (nilpDeriv p m (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) := by
  rw [PaperLib.ContinuousLinearMap.hasEpsAnalyticAction_iff hε0.le]
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := unbounded_weighted_norm_mahlerPoly_nilpDeriv_zero (p := p) m hε0 hε B
  exact hk.not_ge (hB k)

/-- **Failure of fixed-radius locally analytic extension
(`\label{prop:nilp-deriv-counterexample}`)**: for every `m : ℕ`, `nilpDeriv p m 0` on
`PolyBall p m ℚ_[p]` does not extend to a locally analytic action on the fixed ball. -/
theorem not_hasLocallyAnalyticAction_nilpDeriv_zero (m : ℕ) :
    ¬ PaperLib.ContinuousLinearMap.HasLocallyAnalyticAction p
        (nilpDeriv p m (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) := fun h ↦ by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  exact not_hasEpsAnalyticAction_nilpDeriv_zero m (by positivity : (0 : ℝ) < 1 / (2 * (p : ℝ)))
    (by rw [div_lt_div_iff₀ (by positivity) hp0]; linarith)
    (h.hasEpsAnalyticAction (by positivity))

/-! #### Nontrivial witnesses on `PolyBall p m ℚ_[p]` -/

variable (p) in
/-- `PolyBall p m ℚ_[p]` is nontrivial. -/
theorem nontrivial_polyBall_padic (m : ℕ) : Nontrivial (PolyBall p m ℚ_[p]) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := MvPowerSeries (Fin 3) ℚ_[p])
    (by simpa using congrArg Subtype.val h)⟩⟩

variable (p) in
/-- Positive witness: `nilpDeriv p m 0` extends to a `1 / (p - 1)`-analytic action on
`PolyBall p m ℚ_[p]`. -/
theorem hasEpsAnalyticAction_nilpDeriv_zero_padic (m : ℕ) :
    PaperLib.ContinuousLinearMap.HasEpsAnalyticAction p (1 / ((p : ℝ) - 1))
      (nilpDeriv p m (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) := by
  refine hasEpsAnalyticAction_nilpDeriv_of_norm_le_one m (fun n ↦ ?_) le_rfl
  cases n with
  | zero =>
    rw [ContinuousLinearMap.mahlerPoly_zero]
    exact ContinuousLinearMap.ringOpNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ n =>
    have h0 : Polynomial.aeval (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p]) (descPochhammer ℚ_[p] (n + 1)) = 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [descPochhammer_succ_right, map_mul, ih, zero_mul]
    rw [ContinuousLinearMap.mahlerPoly_def, h0, smul_zero, norm_zero]
    exact zero_le_one

variable (p) in
/-- Negative witness: `nilpDeriv p m 0` does not extend to a `1 / (2 * p)`-analytic action on
`PolyBall p m ℚ_[p]`. -/
theorem not_hasEpsAnalyticAction_nilpDeriv_zero_half_inv_p (m : ℕ) :
    ¬ PaperLib.ContinuousLinearMap.HasEpsAnalyticAction p (1 / (2 * (p : ℝ)))
        (nilpDeriv p m (0 : ℚ_[p] →L[ℚ_[p]] ℚ_[p])) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  exact not_hasEpsAnalyticAction_nilpDeriv_zero m (by positivity)
    (by rw [div_lt_div_iff₀ (by positivity) hp0]; linarith)

end Counterexample

end Padic
