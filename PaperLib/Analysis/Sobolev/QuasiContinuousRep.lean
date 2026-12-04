/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RelativeCapacity
public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Borel Relatively Quasi-Continuous Representatives and `W^{1,2}_0` Boundary Characterization

Canonical Borel measurable, relatively quasi-continuous (r.q.c.) representatives `rqcRep Ω u`
for functions in `h1Tilde Ω`, r.q.e. comparison and subsequence convergence, compact polar
cutoff approximation, the capacity characterization of `W^{1,2}_0(Ω)` inside `h1Tilde Ω`, and
non-vacuity on the planar unit disk.

## Main declarations

* `Analysis.rqcApproxSeq`, `Analysis.rqcApproxSeq_dist`, `Analysis.rqcRep`,
  `Analysis.rqcRep_def`, `Analysis.measurable_rqcRep`, `Analysis.isRelQuasiContinuous_rqcRep`,
  `Analysis.rqcRep_ae_eq`, `Analysis.rqcRep_eq_contCompactRep`: Borel r.q.c. representatives.
* `Analysis.rqc_le_rqe_of_ae_le`, `Analysis.rqc_eq_rqe_of_ae_eq`,
  `Analysis.exists_subseq_tendsto_rqe`: r.q.e. uniqueness and norm-to-r.q.e. subsequences.
* `Analysis.exists_contCompact_unit_on_compact_of_isRelPolar`,
  `Analysis.mem_w1p0Submodule_iff_relQuasiEverywhere_zero`,
  `Analysis.ball_fin_two_const_one_mem_h1Tilde`,
  `Analysis.ball_fin_two_const_one_not_mem_w1p0Submodule`,
  `Analysis.not_isRelPolar_frontier_ball_fin_two`: compact polar cutoff, `W^{1,2}_0(Ω)`
  characterization, and unit-ball non-vacuity in `ℝ²`.
-/

public section

noncomputable section

namespace Analysis

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  Topology

private lemma extend_val_apply {E α : Type*} [Zero α] {s : Set E} (f : s → α) {x : E}
    (hx : x ∈ s) : Function.extend Subtype.val f 0 x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩

private lemma extend_val_apply_notMem {E α : Type*} [Zero α] {s : Set E} (f : s → α) {x : E}
    (hx : x ∉ s) : Function.extend Subtype.val f (0 : E → α) x = 0 :=
  Function.extend_apply' f (0 : E → α) x fun ⟨y, hy⟩ ↦ by subst hy; exact hx y.2

private lemma measurable_extend_closure {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {Ω : Opens E} (g : C_c(closure (Ω : Set E), ℝ)) :
    Measurable (Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0) := by
  classical
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' isClosed_closure.isClosedEmbedding_subtypeVal
    g.toContinuousMap
  have hEq : Function.extend Subtype.val (g : closure (Ω : Set E) → ℝ) 0 =
      (closure (Ω : Set E)).indicator G := funext fun x ↦
    if hx : x ∈ closure (Ω : Set E) then by
      rw [extend_val_apply _ hx, indicator_of_mem hx]; exact (congrFun hG ⟨x, hx⟩).symm
    else by rw [extend_val_apply_notMem _ hx, indicator_of_notMem hx]
  exact hEq ▸ G.continuous.measurable.indicator isClosed_closure.measurableSet

private lemma w1p_value_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (Ω : Opens E) :
    W1p.value (0 : W1p volume Ω 2) = 0 := by
  rw [← TauCeti.W1p.valueL_apply, map_zero]

section RQCRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Canonical fast-converging approximating sequence in `h1ContCompact Ω` for `u ∈ h1Tilde Ω`. -/
def rqcApproxSeq (Ω : Opens E) (u : h1Tilde Ω) (n : ℕ) : h1ContCompact Ω :=
  (show ∃ v : h1ContCompact Ω,
      dist ((v : h1ContCompact Ω) : W1p volume Ω 2) (u : W1p volume Ω 2) <
        (4⁻¹ : ℝ) ^ (n + 2) from by
    obtain ⟨w, hw_ball, hw_mem⟩ := mem_closure_iff_nhds.mp (mem_h1Tilde_iff.mp u.2) _
      (Metric.ball_mem_nhds (u : W1p volume Ω 2) (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) (n + 2)))
    exact ⟨⟨w, hw_mem⟩, by simpa [Metric.mem_ball] using hw_ball⟩).choose

/-- Distance bound for `Analysis.rqcApproxSeq`. -/
theorem rqcApproxSeq_dist (Ω : Opens E) (u : h1Tilde Ω) (n : ℕ) :
    dist ((rqcApproxSeq Ω u n : h1ContCompact Ω) : W1p volume Ω 2) (u : W1p volume Ω 2) <
      (4⁻¹ : ℝ) ^ (n + 2) :=
  (show ∃ v : h1ContCompact Ω,
      dist ((v : h1ContCompact Ω) : W1p volume Ω 2) (u : W1p volume Ω 2) <
        (4⁻¹ : ℝ) ^ (n + 2) from by
    obtain ⟨w, hw_ball, hw_mem⟩ := mem_closure_iff_nhds.mp (mem_h1Tilde_iff.mp u.2) _
      (Metric.ball_mem_nhds (u : W1p volume Ω 2) (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) (n + 2)))
    exact ⟨⟨w, hw_mem⟩, by simpa [Metric.mem_ball] using hw_ball⟩).choose_spec

private lemma rqcApproxSeq_step (Ω : Opens E) (u : h1Tilde Ω) (n : ℕ) :
    ‖((rqcApproxSeq Ω u (n + 1) : h1ContCompact Ω) : W1p volume Ω 2) -
      ((rqcApproxSeq Ω u n : h1ContCompact Ω) : W1p volume Ω 2)‖ ≤ (4⁻¹ : ℝ) ^ (n + 1) := by
  have hd1 := dist_triangle_right ((rqcApproxSeq Ω u (n + 1) : h1ContCompact Ω) : W1p volume Ω 2)
    ((rqcApproxSeq Ω u n : h1ContCompact Ω) : W1p volume Ω 2) (u : W1p volume Ω 2)
  have hpow : (4⁻¹ : ℝ) ^ (n + 3) + (4⁻¹ : ℝ) ^ (n + 2) ≤ (4⁻¹ : ℝ) ^ (n + 1) := by
    calc (4⁻¹ : ℝ) ^ (n + 3) + (4⁻¹ : ℝ) ^ (n + 2)
        = (4⁻¹ : ℝ) ^ (n + 1) * ((4⁻¹ : ℝ) ^ 2 + 4⁻¹) := by ring
      _ ≤ (4⁻¹ : ℝ) ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (4⁻¹ : ℝ) ^ (n + 1) := mul_one _
  rw [dist_eq_norm] at hd1
  exact hd1.trans ((add_lt_add (rqcApproxSeq_dist Ω u (n + 1)) (rqcApproxSeq_dist Ω u n)).le.trans
    hpow)

private lemma rqcApproxSeq_tendsto (Ω : Opens E) (u : h1Tilde Ω) :
    Tendsto (fun n ↦ ((rqcApproxSeq Ω u n : h1ContCompact Ω) : W1p volume Ω 2)) atTop
      (𝓝 (u : W1p volume Ω 2)) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (4⁻¹ : ℝ) < 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (rqcApproxSeq_dist Ω u n).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hN)

/-- Canonical Borel measurable, relatively quasi-continuous representative of `u ∈ h1Tilde Ω`,
extended by `0` outside `closure Ω`. -/
def rqcRep (Ω : Opens E) (u : h1Tilde Ω) (x : E) : ℝ :=
  (Filter.liminf (fun n ↦
    ((Function.extend Subtype.val
      (contCompactRep Ω (rqcApproxSeq Ω u n) : closure (Ω : Set E) → ℝ) 0 x : ℝ) : EReal))
    atTop).toReal

/-- Definitional formula for `Analysis.rqcRep`. -/
theorem rqcRep_def (Ω : Opens E) (u : h1Tilde Ω) (x : E) :
    rqcRep Ω u x = (Filter.liminf (fun n ↦
      ((Function.extend Subtype.val
        (contCompactRep Ω (rqcApproxSeq Ω u n) : closure (Ω : Set E) → ℝ) 0 x : ℝ) : EReal))
      atTop).toReal := by rfl

private lemma rqcRep_eq_of_tendsto {Ω : Opens E} (u : h1Tilde Ω) {x : E} {y : ℝ}
    (ht : Tendsto (fun n ↦ Function.extend Subtype.val
      (contCompactRep Ω (rqcApproxSeq Ω u n) : closure (Ω : Set E) → ℝ) 0 x) atTop (𝓝 y)) :
    rqcRep Ω u x = y := by
  have h1 : Tendsto (fun n ↦ ((Function.extend Subtype.val
      (contCompactRep Ω (rqcApproxSeq Ω u n) : closure (Ω : Set E) → ℝ) 0 x : ℝ) : EReal))
      atTop (𝓝 (y : EReal)) := (continuous_coe_real_ereal.tendsto y).comp ht
  rw [rqcRep_def, h1.liminf_eq, EReal.toReal_coe]

/-- `rqcRep Ω u` is Borel measurable on `E`. -/
theorem measurable_rqcRep (Ω : Opens E) (u : h1Tilde Ω) : Measurable (rqcRep Ω u) := by
  have hEq : rqcRep Ω u = fun x ↦ (Filter.liminf (fun n ↦
      ((Function.extend Subtype.val
        (contCompactRep Ω (rqcApproxSeq Ω u n) : closure (Ω : Set E) → ℝ) 0 x : ℝ) : EReal))
      atTop).toReal := funext fun x ↦ rqcRep_def Ω u x
  rw [hEq]
  exact (Measurable.liminf fun n ↦ measurable_coe_real_ereal.comp
    (measurable_extend_closure (contCompactRep Ω (rqcApproxSeq Ω u n)))).ereal_toReal

private lemma tsum_ofReal_two_inv_pow (N : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (N + k + 1)) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ N) := by
  have hgeo : HasSum (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (N + k + 1)) ((2⁻¹ : ℝ) ^ N) :=
    (hasSum_geometric_two' ((2⁻¹ : ℝ) ^ N)).congr_fun fun k ↦ by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, pow_add, pow_add, pow_one]; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (by norm_num) _) hgeo.summable,
    hgeo.tsum_eq]

private lemma tendsto_ofReal_two_inv_pow :
    Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((2⁻¹ : ℝ) ^ N)) atTop (𝓝 0) := by
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))

private lemma cauchy_bound_of_step_le {f : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ k, |f (N + k + 1) - f (N + k)| ≤ (2⁻¹ : ℝ) ^ (N + k + 1))
    {M m n : ℕ} (hn : N + M ≤ n) (hm : n ≤ m) : |f m - f n| ≤ (2⁻¹ : ℝ) ^ M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  have htel : ∀ d : ℕ, |f (n + d) - f n| ≤
      ∑ i ∈ Finset.range d, (2⁻¹ : ℝ) ^ (N + (M + r + i) + 1) := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      have htri := abs_sub_le (f (n + d + 1)) (f (n + d)) (f n)
      have hs : |f (n + d + 1) - f (n + d)| ≤ (2⁻¹ : ℝ) ^ (N + (M + r + d) + 1) := by
        have hidx : n + d = N + (M + r + d) := by omega
        rw [hidx]; exact hstep (M + r + d)
      linarith
  have hgeo := hasSum_geometric_two' ((2⁻¹ : ℝ) ^ M)
  have hfin := hgeo.summable.sum_le_tsum (Finset.range d)
    (fun (i : ℕ) _ ↦ div_nonneg (div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) M)
      (by norm_num : (0 : ℝ) ≤ 2)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i))
  refine (htel d).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans (hfin.trans_eq hgeo.tsum_eq))
  have hrhs : (2⁻¹ : ℝ) ^ M / 2 / 2 ^ i = (2⁻¹ : ℝ) ^ (M + i + 1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, pow_add, pow_add, pow_one]; ring
  rw [hrhs]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma rqcApprox_good_open {Ω : Opens E} (u : h1Tilde Ω) (N : ℕ) :
    ∃ G : Set E, IsOpen G ∧
      relCap Ω (G ∩ closure (Ω : Set E)) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ N) ∧
      volume ((Ω : Set E) ∩ G) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ N) ∧
      ContinuousOn (rqcRep Ω u) (closure (Ω : Set E) \ G) ∧
      ∀ x ∈ closure (Ω : Set E) \ G,
        Tendsto (fun n ↦ Function.extend Subtype.val
          (contCompactRep Ω (rqcApproxSeq Ω u n) : closure (Ω : Set E) → ℝ) 0 x)
          atTop (𝓝 (rqcRep Ω u x)) := by
  let s := rqcApproxSeq Ω u
  let g : ℕ → C_c(closure (Ω : Set E), ℝ) := fun n ↦ contCompactRep Ω (s n)
  let fn (n : ℕ) (x : E) : ℝ := Function.extend Subtype.val (g n : closure (Ω : Set E) → ℝ) 0 x
  choose U hU hUeq using fun n ↦ isOpen_induced_iff.mp
    (isOpen_lt (f := fun _ : closure (Ω : Set E) ↦ (2⁻¹ : ℝ) ^ (n + 1)) continuous_const
      ((g (n + 1)).continuous.sub (g n).continuous).abs)
  let d (n : ℕ) : h1Tilde Ω := ⟨((s (n + 1) : h1ContCompact Ω) : W1p volume Ω 2) -
      ((s n : h1ContCompact Ω) : W1p volume Ω 2),
    (h1Tilde Ω).sub_mem (h1ContCompact_le_h1Tilde Ω (s (n + 1)).2)
      (h1ContCompact_le_h1Tilde Ω (s n).2)⟩
  have hgt_d (n : ℕ) : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ U n),
      (2⁻¹ : ℝ) ^ (n + 1) ≤ |W1p.value (d n : W1p volume Ω 2) x| := by
    have hmono := ae_mono (Measure.restrict_mono (s := (Ω : Set E) ∩ U n) (s' := (Ω : Set E))
      inter_subset_left (le_rfl : (volume : Measure E) ≤ volume))
    filter_upwards [(TauCeti.W1p.value_sub_ae ((s (n + 1) : h1ContCompact Ω) : W1p volume Ω 2)
        ((s n : h1ContCompact Ω) : W1p volume Ω 2)).filter_mono hmono,
      (contCompactRep_ae Ω (s (n + 1))).filter_mono hmono,
      (contCompactRep_ae Ω (s n)).filter_mono hmono,
      ae_restrict_mem (Ω.isOpen.inter (hU n)).measurableSet] with x hsub h1 h2 hxOU
    have hmem : (⟨x, subset_closure hxOU.1⟩ : closure (Ω : Set E)) ∈ Subtype.val ⁻¹' U n := hxOU.2
    rw [hUeq n] at hmem
    change (2⁻¹ : ℝ) ^ (n + 1) ≤ |W1p.value (((s (n + 1) : h1ContCompact Ω) : W1p volume Ω 2) -
      ((s n : h1ContCompact Ω) : W1p volume Ω 2)) x|
    rw [hsub, Pi.sub_apply, h1, h2, extend_val_apply _ (subset_closure hxOU.1),
      extend_val_apply _ (subset_closure hxOU.1)]
    exact hmem.le
  have hcapU (n : ℕ) : relCap Ω (U n ∩ closure (Ω : Set E)) ≤
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 1)) := by
    let w : h1Tilde Ω := ⟨(2 : ℝ) ^ (n + 1) • TauCeti.W1p.abs (by norm_num) (d n : W1p volume Ω 2),
      (h1Tilde Ω).smul_mem _ (abs_mem_h1Tilde (d n).2)⟩
    have hge : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ U n), 1 ≤ W1p.value (w : W1p volume Ω 2) x := by
      have hmono := ae_mono (Measure.restrict_mono (s := (Ω : Set E) ∩ U n) (s' := (Ω : Set E))
        inter_subset_left (le_rfl : (volume : Measure E) ≤ volume))
      filter_upwards [(TauCeti.W1p.value_smul_ae ((2 : ℝ) ^ (n + 1))
          (TauCeti.W1p.abs (by norm_num) (d n : W1p volume Ω 2))).filter_mono hmono,
        (TauCeti.W1p.value_abs_ae (by norm_num) (d n : W1p volume Ω 2)).filter_mono hmono,
        hgt_d n] with _ hsmul habs hgt
      change 1 ≤ W1p.value ((2 : ℝ) ^ (n + 1) •
        TauCeti.W1p.abs (by norm_num) (d n : W1p volume Ω 2)) _
      rw [hsmul, Pi.smul_apply, habs, smul_eq_mul]
      have hpow : (2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1)]
    have hwnorm : ‖(w : W1p volume Ω 2)‖ ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
      calc ‖(w : W1p volume Ω 2)‖ = (2 : ℝ) ^ (n + 1) * ‖(d n : W1p volume Ω 2)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) _),
                TauCeti.W1p.norm_abs (by norm_num) _]
        _ ≤ (2 : ℝ) ^ (n + 1) * (4⁻¹ : ℝ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (rqcApproxSeq_step Ω u n) (pow_nonneg (by norm_num) _)
        _ = (2⁻¹ : ℝ) ^ (n + 1) := by rw [← mul_pow]; norm_num
    rw [relCap_def]
    exact (iInf₂_le w ⟨U n, hU n, inter_subset_left, hge⟩).trans (ENNReal.ofReal_le_ofReal hwnorm)
  have hvolU (n : ℕ) : volume ((Ω : Set E) ∩ U n) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (n + 1)) := by
    let c : ℝ := (2⁻¹ : ℝ) ^ (n + 1); have hc : 0 < c := pow_pos (by norm_num) _
    have hmul : ENNReal.ofReal (c ^ 2) * volume ((Ω : Set E) ∩ U n) ≤
        ENNReal.ofReal (((4⁻¹ : ℝ) ^ (n + 1)) ^ 2) := by
      calc ENNReal.ofReal (c ^ 2) * volume ((Ω : Set E) ∩ U n)
          = ∫⁻ _ in (Ω : Set E) ∩ U n, ENNReal.ofReal (c ^ 2) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ x in (Ω : Set E) ∩ U n, ‖W1p.value (d n : W1p volume Ω 2) x‖ₑ ^ (2 : ℝ) := by
              refine lintegral_mono_ae ((hgt_d n).mono fun x hx ↦ ?_)
              have h1 : ENNReal.ofReal c ≤ ‖W1p.value (d n : W1p volume Ω 2) x‖ₑ := by
                rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx
              calc ENNReal.ofReal (c ^ 2) = ENNReal.ofReal c ^ (2 : ℕ) := ENNReal.ofReal_pow hc.le 2
                _ = ENNReal.ofReal c ^ (2 : ℝ) := (ENNReal.rpow_two _).symm
                _ ≤ _ := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
        _ ≤ ∫⁻ x in (Ω : Set E), ‖W1p.value (d n : W1p volume Ω 2) x‖ₑ ^ (2 : ℝ) :=
              lintegral_mono_set inter_subset_left
        _ = ENNReal.ofReal (‖W1p.value (d n : W1p volume Ω 2)‖ ^ 2) := by
              rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq (d n : W1p volume Ω 2),
                ofReal_integral_eq_lintegral_ofReal
                  ((Lp.memLp (W1p.value (d n : W1p volume Ω 2))).integrable_sq)
                  (Eventually.of_forall fun _ ↦ sq_nonneg _)]
              refine lintegral_congr fun x ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
                ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        _ ≤ ENNReal.ofReal (((4⁻¹ : ℝ) ^ (n + 1)) ^ 2) := ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (norm_nonneg _)
                ((TauCeti.W1p.norm_value_le _).trans (rqcApproxSeq_step Ω u n)) 2)
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hc))
      ENNReal.ofReal_lt_top.ne).mp (hmul.trans ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : c ^ 2 * ((2⁻¹ : ℝ) ^ (n + 1)) = ((4⁻¹ : ℝ) ^ (n + 1)) ^ 2 * (2 : ℝ) ^ (n + 1) := by
      dsimp [c]
      rw [← pow_mul, ← pow_add, show (n + 1) * 2 + (n + 1) = 3 * (n + 1) by ring,
        show (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul,
        show 2 * ((n + 1) * 2) = 3 * (n + 1) + (n + 1) by ring, pow_add, mul_assoc, ← mul_pow,
        show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg ((4⁻¹ : ℝ) ^ (n + 1))]
  let G : Set E := ⋃ k, U (N + k)
  have hdiff_le (x : E) (hx : x ∈ closure (Ω : Set E) \ G) (k : ℕ) :
      |fn (N + k + 1) x - fn (N + k) x| ≤ (2⁻¹ : ℝ) ^ (N + k + 1) := by
    have hxnU : (⟨x, hx.1⟩ : closure (Ω : Set E)) ∉ Subtype.val ⁻¹' U (N + k) :=
      fun hmem ↦ hx.2 (mem_iUnion.mpr ⟨k, hmem⟩)
    rw [hUeq (N + k)] at hxnU; dsimp [fn]; rw [extend_val_apply _ hx.1, extend_val_apply _ hx.1]
    exact not_lt.mp hxnU
  have hpt : ∀ x ∈ closure (Ω : Set E) \ G, Tendsto (fun m ↦ fn m x) atTop (𝓝 (rqcRep Ω u x)) := by
    intro x hx
    have hcauchy : CauchySeq (fun m ↦ fn m x) := Metric.cauchySeq_iff.mpr fun η hη ↦ by
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (2⁻¹ : ℝ) < 1)
      refine ⟨N + K, fun p hp q hq ↦ ?_⟩; rw [Real.dist_eq]
      have hp' := cauchy_bound_of_step_le (f := fun m ↦ fn m x) (hdiff_le x hx) le_rfl hp
      have hq' := cauchy_bound_of_step_le (f := fun m ↦ fn m x) (hdiff_le x hx) le_rfl hq
      have htri := abs_sub_le (fn p x) (fn (N + K) x) (fn q x)
      rw [abs_sub_comm (fn (N + K) x)] at htri; linarith
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    rwa [rqcRep_eq_of_tendsto u hy]
  have hunif : TendstoUniformlyOn fn (rqcRep Ω u) atTop (closure (Ω : Set E) \ G) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (2⁻¹ : ℝ) < 1)
    filter_upwards [eventually_ge_atTop (N + M)] with n hn x hx
    have hle : |rqcRep Ω u x - fn n x| ≤ (2⁻¹ : ℝ) ^ M :=
      le_of_tendsto (((hpt x hx).sub tendsto_const_nhds).abs)
        (eventually_ge_atTop n |>.mono fun m hm ↦
          cauchy_bound_of_step_le (f := fun r ↦ fn r x) (hdiff_le x hx) hn hm)
    rw [Real.dist_eq]; linarith
  refine ⟨G, isOpen_iUnion fun k ↦ hU (N + k), ?_, ?_, ?_, hpt⟩
  · have hsub : G ∩ closure (Ω : Set E) ⊆ ⋃ k, (U (N + k) ∩ closure (Ω : Set E)) := by
      rintro x ⟨hxG, hcl⟩; obtain ⟨k, hk⟩ := mem_iUnion.mp hxG; exact mem_iUnion.mpr ⟨k, hk, hcl⟩
    exact (relCap_mono Ω hsub).trans ((relCap_iUnion_le Ω _).trans
      ((tsum_le_tsum fun k ↦ hcapU (N + k)).trans_eq (tsum_ofReal_two_inv_pow N)))
  · rw [inter_iUnion]
    exact (measure_iUnion_le _).trans
      ((tsum_le_tsum fun k ↦ hvolU (N + k)).trans_eq (tsum_ofReal_two_inv_pow N))
  · refine hunif.continuousOn (Eventually.of_forall fun n ↦ ?_).frequently
    have hc : Continuous fun x : ↥(closure (Ω : Set E) \ G) ↦ g n ⟨x.1, x.2.1⟩ :=
      (g n).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hc.congr fun x ↦ (extend_val_apply (g n : closure (Ω : Set E) → ℝ) x.2.1).symm)

/-- `rqcRep Ω u` is relatively quasi-continuous on `closure Ω`. -/
theorem isRelQuasiContinuous_rqcRep (Ω : Opens E) (u : h1Tilde Ω) :
    IsRelQuasiContinuous Ω (rqcRep Ω u) := isRelQuasiContinuous_iff.mpr fun ε hε ↦ by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  obtain ⟨G, hG, hcap, _, hcont, _⟩ := rqcApprox_good_open u N
  exact ⟨G, hG, hcap.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hN), hcont⟩

/-- `rqcRep Ω u` agrees a.e. on `Ω` with `W1p.value u`. -/
theorem rqcRep_ae_eq (Ω : Opens E) (u : h1Tilde Ω) :
    rqcRep Ω u =ᵐ[volume.restrict (Ω : Set E)] ⇑(W1p.value (u : W1p volume Ω 2)) := by
  let s := rqcApproxSeq Ω u
  have hval_tend : Tendsto (fun n ↦ W1p.value ((s n : h1ContCompact Ω) : W1p volume Ω 2))
      atTop (𝓝 (W1p.value (u : W1p volume Ω 2))) :=
    (TauCeti.W1p.tendsto_iff_value_gradient.mp (rqcApproxSeq_tendsto Ω u)).1
  obtain ⟨φ, hφ_strict, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_sub_nhds_zero_iff.mpr hval_tend)).exists_seq_tendsto_ae
  choose G _ _ hvolG _ hptG using fun N ↦ rqcApprox_good_open u N
  have hnull : volume ((Ω : Set E) ∩ ⋂ N, G N) = 0 :=
    le_antisymm (ge_of_tendsto tendsto_ofReal_two_inv_pow
      (Eventually.of_forall fun N ↦
        (measure_mono (inter_subset_inter_right _ (iInter_subset _ N))).trans (hvolG N))) zero_le
  have hae_avoid : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∃ N, x ∉ G N := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_exists, Classical.not_not] at hx
    exact ⟨hx.1, mem_iInter.mpr hx.2⟩
  filter_upwards [hae_avoid, hφ_ae, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)),
    ae_restrict_mem Ω.isOpen.measurableSet,
    ae_all_iff.mpr fun k ↦ Lp.coeFn_sub
      (W1p.value ((s (φ k) : h1ContCompact Ω) : W1p volume Ω 2)) (W1p.value (u : W1p volume Ω 2)),
    ae_all_iff.mpr fun n ↦ contCompactRep_ae Ω (s n)] with x ⟨N, hxN⟩ hx hz hxΩ hsub hrep
  rw [hz, Pi.zero_apply] at hx
  exact tendsto_nhds_unique ((hptG N x ⟨subset_closure hxΩ, hxN⟩).comp hφ_strict.tendsto_atTop)
    (tendsto_sub_nhds_zero_iff.mp (hx.congr fun k ↦ by
      dsimp only [s, Function.comp_apply]; rw [hsub k, Pi.sub_apply, hrep (φ k)]))

/-- Comparison of relatively quasi-continuous representatives from a.e. inequality on `Ω`. -/
theorem rqc_le_rqe_of_ae_le {Ω : Opens E} {u v : W1p volume Ω 2}
    (hu : u ∈ h1Tilde Ω) (hv : v ∈ h1Tilde Ω) {u_tilde v_tilde : E → ℝ}
    (hu_rqc : IsRelQuasiContinuous Ω u_tilde) (hv_rqc : IsRelQuasiContinuous Ω v_tilde)
    (hu_ae : ⇑(W1p.value u) =ᵐ[volume.restrict (Ω : Set E)] u_tilde)
    (hv_ae : ⇑(W1p.value v) =ᵐ[volume.restrict (Ω : Set E)] v_tilde)
    (hle : W1p.value u ≤ᵐ[volume.restrict (Ω : Set E)] W1p.value v) :
    RelQuasiEverywhere Ω (fun x ↦ u_tilde x ≤ v_tilde x) := by
  let w : W1p volume Ω 2 := TauCeti.W1p.posPart (by norm_num) (u - v)
  have hw_mem : w ∈ h1Tilde Ω := posPart_mem_h1Tilde ((h1Tilde Ω).sub_mem hu hv)
  have hw_zero : w = 0 := TauCeti.W1p.ext_value (Lp.ext (by
    rw [w1p_value_zero]
    filter_upwards [TauCeti.W1p.value_posPart (by norm_num) (u - v) ▸
      Lp.coeFn_posPart (W1p.value (u - v)), TauCeti.W1p.value_sub_ae u v, hle,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with _ hp hsub hle_x hz
    rw [hp, hsub, Pi.sub_apply, max_eq_right (sub_nonpos.mpr hle_x), hz, Pi.zero_apply]))
  let w_tilde : E → ℝ := fun x ↦ 2⁻¹ * ((u_tilde x - v_tilde x) + |u_tilde x - v_tilde x|)
  have hw_rqc : IsRelQuasiContinuous Ω w_tilde :=
    ((hu_rqc.sub hv_rqc).add (hu_rqc.sub hv_rqc).abs).smul 2⁻¹
  have hw_ae : ⇑(W1p.value w) =ᵐ[volume.restrict (Ω : Set E)] w_tilde := by
    filter_upwards [TauCeti.W1p.value_posPart (by norm_num) (u - v) ▸
      Lp.coeFn_posPart (W1p.value (u - v)), TauCeti.W1p.value_sub_ae u v, hu_ae, hv_ae]
      with x hp hsub hua hva
    rw [hp, hsub, Pi.sub_apply, hua, hva]; dsimp [w_tilde]
    rcases le_or_gt (u_tilde x - v_tilde x) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h.le, abs_of_pos h]; ring
  rw [relQuasiEverywhere_iff]
  have hcov : {x ∈ closure (Ω : Set E) | ¬ u_tilde x ≤ v_tilde x} ⊆
      ⋃ n : ℕ, {x ∈ closure (Ω : Set E) | ((n + 1 : ℝ)⁻¹) < |w_tilde x|} := by
    rintro x ⟨hxcl, hnot⟩
    have hpos : 0 < u_tilde x - v_tilde x := sub_pos.mpr (lt_of_not_ge hnot)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine mem_iUnion.mpr ⟨n, hxcl, ?_⟩
    have hw_eq : |w_tilde x| = u_tilde x - v_tilde x := by
      dsimp [w_tilde]; rw [abs_of_pos hpos, abs_of_nonneg (by linarith)]; ring
    rw [hw_eq]; simpa only [one_div] using hn
  refine le_antisymm ((relCap_mono Ω hcov).trans ((relCap_iUnion_le Ω _).trans_eq ?_)) zero_le
  rw [tsum_eq_zero_iff]; intro n
  have hcheb := relCap_abs_gt_le_of_isRelQuasiContinuous hw_mem hw_rqc hw_ae
    (inv_pos.mpr (Nat.cast_add_one_pos n))
  rw [hw_zero, norm_zero, zero_div, ENNReal.ofReal_zero] at hcheb
  exact le_antisymm hcheb zero_le

/-- Uniqueness r.q.e. of relatively quasi-continuous representatives from a.e. equality on `Ω`. -/
theorem rqc_eq_rqe_of_ae_eq {Ω : Opens E} {u v : W1p volume Ω 2}
    (hu : u ∈ h1Tilde Ω) (hv : v ∈ h1Tilde Ω) {u_tilde v_tilde : E → ℝ}
    (hu_rqc : IsRelQuasiContinuous Ω u_tilde) (hv_rqc : IsRelQuasiContinuous Ω v_tilde)
    (hu_ae : ⇑(W1p.value u) =ᵐ[volume.restrict (Ω : Set E)] u_tilde)
    (hv_ae : ⇑(W1p.value v) =ᵐ[volume.restrict (Ω : Set E)] v_tilde)
    (heq : W1p.value u =ᵐ[volume.restrict (Ω : Set E)] W1p.value v) :
    RelQuasiEverywhere Ω (fun x ↦ u_tilde x = v_tilde x) :=
  relQuasiEverywhere_mono (fun _ _ h ↦ le_antisymm h.1 h.2)
    (relQuasiEverywhere_and (rqc_le_rqe_of_ae_le hu hv hu_rqc hv_rqc hu_ae hv_ae heq.le)
      (rqc_le_rqe_of_ae_le hv hu hv_rqc hu_rqc hv_ae hu_ae heq.symm.le))

/-- On `h1ContCompact Ω`, `rqcRep` agrees r.q.e. on `closure Ω` with `contCompactRep`. -/
theorem rqcRep_eq_contCompactRep {Ω : Opens E} (u : h1ContCompact Ω) :
    RelQuasiEverywhere Ω (fun x ↦ ∃ hx : x ∈ closure (Ω : Set E),
      rqcRep Ω ⟨u, h1ContCompact_le_h1Tilde Ω u.2⟩ x = contCompactRep Ω u ⟨x, hx⟩) := by
  let g_ext : E → ℝ := Function.extend Subtype.val (contCompactRep Ω u : closure (Ω : Set E) → ℝ) 0
  have hg_rqc : IsRelQuasiContinuous Ω g_ext := isRelQuasiContinuous_iff.mpr fun ε hε ↦ by
    refine ⟨∅, isOpen_empty, by simpa using ENNReal.ofReal_pos.mpr hε, ?_⟩
    rw [sdiff_empty]
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((contCompactRep Ω u).continuous.congr fun x ↦ (extend_val_apply _ x.2).symm)
  have huniq := rqc_eq_rqe_of_ae_eq (h1ContCompact_le_h1Tilde Ω u.2)
    (h1ContCompact_le_h1Tilde Ω u.2)
    (isRelQuasiContinuous_rqcRep Ω ⟨u, h1ContCompact_le_h1Tilde Ω u.2⟩) hg_rqc
    (rqcRep_ae_eq Ω ⟨u, h1ContCompact_le_h1Tilde Ω u.2⟩).symm (contCompactRep_ae Ω u)
    EventuallyEq.rfl
  refine relQuasiEverywhere_mono (fun x hx hxy ↦ ⟨hx, ?_⟩) huniq
  dsimp only [g_ext] at hxy
  rwa [extend_val_apply (contCompactRep Ω u : closure (Ω : Set E) → ℝ) hx] at hxy

/-- Norm convergence in `h1Tilde Ω` yields a subsequence of `rqcRep` converging r.q.e. -/
theorem exists_subseq_tendsto_rqe {Ω : Opens E} {u : ℕ → h1Tilde Ω} {u₀ : h1Tilde Ω}
    (hu : Tendsto u atTop (𝓝 u₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      RelQuasiEverywhere Ω (fun x ↦
        Tendsto (fun k ↦ rqcRep Ω (u (φ k)) x) atTop (𝓝 (rqcRep Ω u₀ x))) := by
  have hex (k prev : ℕ) : ∃ m : ℕ, prev < m ∧
      ‖((u m : h1Tilde Ω) : W1p volume Ω 2) - (u₀ : W1p volume Ω 2)‖ ≤
        (4⁻¹ : ℝ) ^ (k + 1) := by
    have hnorm : Tendsto (fun m ↦ ‖((u m : h1Tilde Ω) : W1p volume Ω 2) - (u₀ : W1p volume Ω 2)‖)
        atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_subtype_val.tendsto u₀).comp hu)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hnorm) ((4⁻¹ : ℝ) ^ (k + 1)) (pow_pos (by norm_num) _))
    refine ⟨max N (prev + 1), Nat.lt_of_succ_le (le_max_right _ _), ?_⟩
    have hlt := hN (max N (prev + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt; exact hlt.le
  let φ : ℕ → ℕ := Nat.rec (hex 0 0).choose fun k prev ↦ (hex (k + 1) prev).choose
  have hφ_norm (k : ℕ) :
      ‖((u (φ k) : h1Tilde Ω) : W1p volume Ω 2) - (u₀ : W1p volume Ω 2)‖ ≤
        (4⁻¹ : ℝ) ^ (k + 1) := by cases k <;> exact (hex _ _).choose_spec.2
  let B (k : ℕ) : Set E := {x ∈ closure (Ω : Set E) |
    (2⁻¹ : ℝ) ^ (k + 1) < |rqcRep Ω (u (φ k)) x - rqcRep Ω u₀ x|}
  have hcapB (k : ℕ) : relCap Ω (B k) ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) := by
    have hdiff_ae : ⇑(W1p.value (((u (φ k) : h1Tilde Ω) : W1p volume Ω 2) -
        (u₀ : W1p volume Ω 2))) =ᵐ[volume.restrict (Ω : Set E)]
        fun x ↦ rqcRep Ω (u (φ k)) x - rqcRep Ω u₀ x := by
      filter_upwards [TauCeti.W1p.value_sub_ae ((u (φ k) : h1Tilde Ω) : W1p volume Ω 2)
        (u₀ : W1p volume Ω 2), rqcRep_ae_eq Ω (u (φ k)), rqcRep_ae_eq Ω u₀] with _ hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    refine (relCap_abs_gt_le_of_isRelQuasiContinuous ((h1Tilde Ω).sub_mem (u (φ k)).2 u₀.2)
      ((isRelQuasiContinuous_rqcRep Ω (u (φ k))).sub (isRelQuasiContinuous_rqcRep Ω u₀))
      hdiff_ae (pow_pos (by norm_num) (k + 1))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (pow_pos (by norm_num) (k + 1))]
    exact (hφ_norm k).trans_eq (by rw [← mul_pow]; norm_num)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (hex (k + 1) (φ k)).choose_spec.1, ?_⟩
  rw [relQuasiEverywhere_iff]
  let F : Set E := ⋂ N : ℕ, ⋃ k : ℕ, B (N + k)
  have hsubF : {x ∈ closure (Ω : Set E) | ¬ Tendsto (fun k ↦ rqcRep Ω (u (φ k)) x)
      atTop (𝓝 (rqcRep Ω u₀ x))} ⊆ F := by
    intro x ⟨hxcl, hnot⟩
    refine mem_iInter.mpr fun N ↦ by_contra fun hxn ↦ hnot (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    filter_upwards [eventually_ge_atTop (N + M)] with k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hnotB : x ∉ B (N + (M + d)) := fun hB ↦ hxn (mem_iUnion.mpr ⟨M + d, hB⟩)
    have hle : |rqcRep Ω (u (φ (N + M + d))) x - rqcRep Ω u₀ x| ≤
        (2⁻¹ : ℝ) ^ (N + (M + d) + 1) := by
      have hidx : N + M + d = N + (M + d) := by omega
      rw [hidx]; exact not_lt.mp fun hlt ↦ hnotB ⟨hxcl, hlt⟩
    rw [Real.dist_eq]
    exact hle.trans_lt ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hM)
  have hcapF : relCap Ω F = 0 :=
    le_antisymm (ge_of_tendsto tendsto_ofReal_two_inv_pow
      (Eventually.of_forall fun N ↦ (relCap_mono Ω (iInter_subset _ N)).trans
        ((relCap_iUnion_le Ω _).trans
          ((tsum_le_tsum fun k ↦ hcapB (N + k)).trans_eq (tsum_ofReal_two_inv_pow N))))) zero_le
  exact le_antisymm ((relCap_mono Ω hsubF).trans_eq hcapF) zero_le

end RQCRep

section DirichletCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Compact relatively polar subsets of `closure Ω` admit `[0, 1]`-valued approximants in
`h1ContCompact Ω` equal to `1` on `K` and tending to `0` in `W^{1,2}(Ω)`. -/
theorem exists_contCompact_unit_on_compact_of_isRelPolar {Ω : Opens E}
    (_hΩ : IsBounded (Ω : Set E)) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ closure (Ω : Set E)) (hKpolar : IsRelPolar Ω K) :
    ∃ u : ℕ → h1ContCompact Ω,
      (∀ n x, contCompactRep Ω (u n) x ∈ Set.Icc 0 1) ∧
      (∀ n, ∀ x ∈ K, ∃ hx : x ∈ closure (Ω : Set E), contCompactRep Ω (u n) ⟨x, hx⟩ = 1) ∧
      Tendsto (fun n ↦ ‖((u n : h1ContCompact Ω) : W1p volume Ω 2)‖) atTop (𝓝 0) := by
  have hex (n : ℕ) : ∃ u : h1ContCompact Ω,
      (∀ x, contCompactRep Ω u x ∈ Set.Icc 0 1) ∧
      (∀ x ∈ K, ∃ hx : x ∈ closure (Ω : Set E), contCompactRep Ω u ⟨x, hx⟩ = 1) ∧
      ‖((u : h1ContCompact Ω) : W1p volume Ω 2)‖ < (2⁻¹ : ℝ) ^ (n + 1) := by
    let ε : ℝ := (2⁻¹ : ℝ) ^ (n + 1); have hε : 0 < ε := pow_pos (by norm_num) _
    obtain ⟨v, O, hO, hKO, hae, hvnorm⟩ := exists_admissible_of_relCap_lt
      ((isRelPolar_iff.mp hKpolar).trans_lt (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4)))
    obtain ⟨ψ, _, hψ, hψ_range, hψ_one, hψ_cpt, hψ_ts, _, _, _⟩ :=
      hK.exists_contDiff_cutoff_with_bounds hO hKO
    let φ_top : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ, hψ, hψ_cpt, subset_univ _⟩
    let φ_Ω : W1p volume Ω 2 :=
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 φ_top)
    have hφ_ae : ⇑(W1p.value φ_Ω) =ᵐ[volume.restrict (Ω : Set E)] ψ := by
      filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume (⊤ : Opens E) 2 φ_top),
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := (⊤ : Opens E)) (p := 2)
          φ_top).filter_mono (ae_mono (Measure.restrict_mono (subset_univ (Ω : Set E)) le_rfl))]
        with _ hx1 hx2; exact hx1.trans hx2
    have hφ_mem : φ_Ω ∈ h1ContCompact Ω := testFunction_mem_h1ContCompact φ_top hφ_ae
    have hφ_rep (x : closure (Ω : Set E)) : contCompactRep Ω ⟨φ_Ω, hφ_mem⟩ x = ψ x := by
      have hcpt : HasCompactSupport (fun y : closure (Ω : Set E) ↦ ψ y) :=
        hψ_cpt.comp_isClosedEmbedding isClosed_closure.isClosedEmbedding_subtypeVal
      rw [contCompactRep_eq_of_ae ⟨φ_Ω, hφ_mem⟩
        (g := ⟨⟨fun y ↦ ψ y, hψ.continuous.comp continuous_subtype_val⟩, hcpt⟩) (by
          filter_upwards [hφ_ae, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
          rw [hy, extend_val_apply _ (subset_closure hyΩ)]; rfl)]; rfl
    let z : W1p volume Ω 2 := TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
      ((2 : ℝ) • (v : W1p volume Ω 2))
    have hsup_eq : TauCeti.W1p.sup (by norm_num) z φ_Ω = z := by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      have hO_all : ∀ᵐ x ∂volume.restrict (Ω : Set E),
          x ∈ (Ω : Set E) ∩ O → 1 ≤ W1p.value (v : W1p volume Ω 2) x :=
        ae_restrict_of_ae ((ae_restrict_iff' (Ω.isOpen.inter hO).measurableSet).mp hae)
      filter_upwards [TauCeti.W1p.value_sup_ae (by norm_num) z φ_Ω,
        TauCeti.W1p.value_clamp_ae (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
          ((2 : ℝ) • (v : W1p volume Ω 2)),
        TauCeti.W1p.value_smul_ae (2 : ℝ) (v : W1p volume Ω 2), hφ_ae,
        hO_all, ae_restrict_mem Ω.isOpen.measurableSet] with x hsup hcl hsmul hφx hO1 hxΩ
      rw [hsup, hcl, hsmul, Pi.smul_apply, hφx, smul_eq_mul]
      by_cases hxO : x ∈ O
      · have hv1 : 1 ≤ W1p.value (v : W1p volume Ω 2) x := hO1 ⟨hxΩ, hxO⟩
        have h1 : min (max (2 * W1p.value (v : W1p volume Ω 2) x) 0) 1 = 1 := by
          rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        rw [h1, max_eq_left (hψ_range (mem_range_self x)).2]
      · rw [image_eq_zero_of_notMem_tsupport fun hts ↦ hxO (hψ_ts hts),
          max_eq_left (le_min (le_max_right _ _) zero_le_one)]
    let F : W1p volume Ω 2 → W1p volume Ω 2 := fun w ↦ TauCeti.W1p.sup (by norm_num)
      (TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one ((2 : ℝ) • w)) φ_Ω
    have hcont_op : Continuous F :=
      continuous_const.add ((TauCeti.W1p.continuous_posPart (by norm_num)).comp
        (((TauCeti.W1p.continuous_clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one).comp
          (continuous_const_smul (2 : ℝ))).sub continuous_const))
    obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp
      (hcont_op.continuousAt (x := (v : W1p volume Ω 2))) (ε / 2) (half_pos hε)
    obtain ⟨w, hw_mem, hw_dist0⟩ := Metric.mem_closure_iff.mp (mem_h1Tilde_iff.mp v.2) δ hδ
    have hw_dist : dist (F w) (F (v : W1p volume Ω 2)) < ε / 2 :=
      hFδ (by simpa [dist_comm] using hw_dist0)
    let w_cl : W1p volume Ω 2 :=
      TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one ((2 : ℝ) • w)
    let u : h1ContCompact Ω := ⟨TauCeti.W1p.sup (by norm_num) w_cl φ_Ω,
      sup_mem_h1ContCompact (clamp_mem_h1ContCompact (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
        ((h1ContCompact Ω).smul_mem (2 : ℝ) hw_mem)) hφ_mem⟩
    have hrep_u (x : closure (Ω : Set E)) : contCompactRep Ω u x =
        max (min (max (2 * contCompactRep Ω ⟨w, hw_mem⟩ x) 0) 1) (ψ x) := by
      have hwcl_mem := clamp_mem_h1ContCompact (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
        ((h1ContCompact Ω).smul_mem (2 : ℝ) hw_mem)
      have hsup_ae : ⇑(W1p.value (u : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)]
          Function.extend Subtype.val
            (((contCompactRep Ω ⟨w_cl, hwcl_mem⟩ ⊔ contCompactRep Ω ⟨φ_Ω, hφ_mem⟩) :
              C_c(closure (Ω : Set E), ℝ)) : closure (Ω : Set E) → ℝ) 0 := by
        filter_upwards [TauCeti.W1p.value_sup_ae (by norm_num) w_cl φ_Ω,
          contCompactRep_ae Ω ⟨w_cl, hwcl_mem⟩, contCompactRep_ae Ω ⟨φ_Ω, hφ_mem⟩,
          ae_restrict_mem Ω.isOpen.measurableSet] with y hs h1 h2 hyΩ
        have hy := subset_closure hyΩ
        change W1p.value (TauCeti.W1p.sup (by norm_num) w_cl φ_Ω) y = _
        rw [hs, h1, h2, extend_val_apply _ hy, extend_val_apply _ hy, extend_val_apply _ hy,
          CompactlySupportedContinuousMap.sup_apply]
      rw [contCompactRep_eq_of_ae u hsup_ae, CompactlySupportedContinuousMap.sup_apply]
      have hcl_x : contCompactRep Ω ⟨w_cl, hwcl_mem⟩ x =
          min (max (2 * contCompactRep Ω ⟨w, hw_mem⟩ x) 0) 1 := by
        have h1 := contCompactRep_clamp (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
          ((2 : ℝ) • (⟨w, hw_mem⟩ : h1ContCompact Ω)) x
        rw [contCompactRep_smul] at h1; exact h1
      rw [hcl_x, hφ_rep]
    refine ⟨u, fun x ↦ ?_, fun x hxK ↦ ⟨hKsub hxK, ?_⟩, ?_⟩
    · rw [hrep_u x]; have hψm := hψ_range (mem_range_self (x : E))
      exact ⟨le_max_of_le_right hψm.1, max_le (min_le_right _ _) hψm.2⟩
    · rw [hrep_u ⟨x, hKsub hxK⟩, (interior_subset (hψ_one hxK) : ψ x = 1)]
      exact max_eq_right (min_le_right _ _)
    · have hv1 : ‖(v : W1p volume Ω 2)‖ ≤ ε / 4 := by
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hvnorm.le
        rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (by positivity)] at h2
      have hznorm : ‖z‖ ≤ ε / 2 := by
        calc ‖z‖ ≤ ‖(2 : ℝ) • (v : W1p volume Ω 2)‖ :=
              TauCeti.W1p.norm_clamp_le (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one _
          _ = 2 * ‖(v : W1p volume Ω 2)‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ ε / 2 := by linarith
      have hdist_u : ‖((u : h1ContCompact Ω) : W1p volume Ω 2) - z‖ < ε / 2 := by
        have huF : ((u : h1ContCompact Ω) : W1p volume Ω 2) = F w := rfl
        have hzF : z = F (v : W1p volume Ω 2) := hsup_eq.symm
        rw [huF, hzF, ← dist_eq_norm]; exact hw_dist
      calc ‖((u : h1ContCompact Ω) : W1p volume Ω 2)‖
          ≤ ‖((u : h1ContCompact Ω) : W1p volume Ω 2) - z‖ + ‖z‖ := norm_le_norm_sub_add _ z
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hdist_u hznorm
        _ = ε := add_halves ε
  choose u hu_range hu_one hu_norm using hex
  exact ⟨u, hu_range, hu_one, squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_norm n).le)
    (by simpa only [Function.comp_def] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2⁻¹ : ℝ) < 1)).comp (tendsto_add_atTop_nat 1))⟩

private lemma tendsto_clamp_inv_zero {Ω : Opens E} (v : W1p volume Ω 2) :
    Tendsto (fun k : ℕ ↦ TauCeti.W1p.clamp (by norm_num)
      (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le))
      (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le) v) atTop (𝓝 0) := by
  let c_eps (k : ℕ) : W1p volume Ω 2 := TauCeti.W1p.clamp (by norm_num)
    (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le))
    (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le) v
  refine tendsto_subtype_rng.mpr <| TauCeti.W1p.tendsto_jet_Lp_of_dominated (by norm_num)
    (f := fun _ ↦ (v : Sobolev1JetLp volume Ω 2)) tendsto_const_nhds (fun k ↦ ?_) ?_
  · filter_upwards [TauCeti.W1p.jet_norm_le_of_value_gradient_le (c_eps k) v zero_le_one
      ((TauCeti.W1p.value_clamp_ae (by norm_num)
        (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le))
        (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le) v).mono fun x hx ↦ by
        rw [one_mul, hx, Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_le.mpr ⟨le_min ((neg_abs_le _).trans (le_max_left _ _))
          ((neg_nonpos.mpr (abs_nonneg _)).trans
            (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le)),
          min_le_of_left_le (max_le (le_abs_self _)
            ((neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le)).trans
              (abs_nonneg _)))⟩)
      ((TauCeti.W1p.gradient_clamp_ae (by norm_num)
        (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le))
        (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le) v).mono fun _ hx ↦ by
        rw [one_mul, hx]; exact norm_indicator_le_norm_self _ _)] with _ hx
    simpa only [one_mul] using hx
  · filter_upwards [Lp.coeFn_zero (Sobolev1Jet E) 2 (volume.restrict (Ω : Set E)),
      TauCeti.W1p.gradient_ae_eq_zero_on_level_set (by norm_num) v 0,
      ae_all_iff.mpr fun k ↦ TauCeti.W1p.coe_ae_eq_toLp_value_gradient (c_eps k),
      ae_all_iff.mpr fun k ↦ TauCeti.W1p.value_clamp_ae (by norm_num)
        (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le))
        (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le) v,
      ae_all_iff.mpr fun k ↦ TauCeti.W1p.gradient_clamp_ae (by norm_num)
        (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le))
        (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le) v] with x hz hg0 hjk hvk hgk
    change Tendsto (fun k ↦ ((c_eps k : W1p volume Ω 2) : Sobolev1JetLp volume Ω 2) x)
      atTop (𝓝 ((0 : Sobolev1JetLp volume Ω 2) x))
    rw [hz, Pi.zero_apply]
    by_cases hv0 : W1p.value v x = 0
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      have hvk0 : W1p.value (c_eps k) x = 0 := by
        rw [hvk k, hv0,
          max_eq_left (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le)),
          min_eq_left (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le)]
      have hgk0 : W1p.gradient (c_eps k) x = 0 := by rw [hgk k]; simp [Set.indicator_apply, hg0 hv0]
      rw [hjk k, hvk0, hgk0]; rfl
    · rw [Metric.tendsto_nhds]; intro η hη
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        ((Metric.tendsto_nhds.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (min |W1p.value v x| (η / 2)) (lt_min (abs_pos.mpr hv0) (half_pos hη)))
      filter_upwards [eventually_ge_atTop K] with k hk
      have hck := hK k hk
      rw [Real.dist_eq, sub_zero, one_div,
        abs_of_pos (inv_pos.mpr (Nat.cast_add_one_pos (α := ℝ) k)), lt_min_iff] at hck
      have hvk_le : |W1p.value (c_eps k) x| ≤ ((k + 1 : ℝ)⁻¹) := by
        rw [hvk k]; exact abs_le.mpr ⟨le_min (le_max_right _ _)
          (by linarith [inv_pos.mpr (Nat.cast_add_one_pos (α := ℝ) k)]), min_le_right _ _⟩
      have hgk0 : W1p.gradient (c_eps k) x = 0 := by
        rw [hgk k]; exact indicator_of_notMem (fun hmem ↦ by
          have habs : |W1p.value v x| < ((k + 1 : ℝ)⁻¹) := abs_lt.mpr hmem; linarith) _
      rw [dist_zero_right, hjk k, hgk0]
      have hsq : ‖(WithLp.toLp 2 (W1p.value (c_eps k) x, (0 : E)) : Sobolev1Jet E)‖ =
          |W1p.value (c_eps k) x| := by
        have hs : ‖(WithLp.toLp 2 (W1p.value (c_eps k) x, (0 : E)) : Sobolev1Jet E)‖ ^ 2 =
            W1p.value (c_eps k) x ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 (W1p.value (c_eps k) x, (0 : E)) : Sobolev1Jet E),
          abs_nonneg (W1p.value (c_eps k) x), sq_abs (W1p.value (c_eps k) x)]
      rw [hsq]; linarith

private lemma theta_eq_one_on_W {Ω : Opens E} (ψ : h1ContCompact Ω) {W : Set E}
    (hWeq : Subtype.val ⁻¹' W =
      {x : closure (Ω : Set E) | (2⁻¹ : ℝ) < contCompactRep Ω ψ x})
    (v_cut γ θ : W1p volume Ω 2)
    (hvcut : v_cut = TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
      ((2 : ℝ) • ((ψ : h1ContCompact Ω) : W1p volume Ω 2)))
    (hθ : θ = TauCeti.W1p.sup (by norm_num) v_cut γ)
    (hγ_le : ∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.value γ x ≤ 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), x ∈ W → W1p.value θ x = 1 := by
  subst hθ hvcut
  filter_upwards [TauCeti.W1p.value_sup_ae (by norm_num) _ γ,
    TauCeti.W1p.value_clamp_ae (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
      ((2 : ℝ) • ((ψ : h1ContCompact Ω) : W1p volume Ω 2)),
    TauCeti.W1p.value_smul_ae (2 : ℝ) ((ψ : h1ContCompact Ω) : W1p volume Ω 2),
    contCompactRep_ae Ω ψ, hγ_le, ae_restrict_mem Ω.isOpen.measurableSet]
    with x hθs hvcl hsm hψrep hγ1 hxΩ hxW
  have hmem : (⟨x, subset_closure hxΩ⟩ : closure (Ω : Set E)) ∈ Subtype.val ⁻¹' W := hxW
  rw [hWeq, Set.mem_ofPred_eq] at hmem
  have h1 : W1p.value (TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
      ((2 : ℝ) • ((ψ : h1ContCompact Ω) : W1p volume Ω 2))) x = 1 := by
    rw [hvcl, hsm, Pi.smul_apply, hψrep, extend_val_apply _ (subset_closure hxΩ), smul_eq_mul,
      max_eq_left (by linarith), min_eq_right (by linarith)]
  rw [hθs, h1]; exact max_eq_left hγ1

private lemma theta_eq_one_on_G {Ω : Opens E} {g_G : h1Tilde Ω} {G O_G : Set E}
    (hO_G : IsOpen O_G) (hGO_G : G ∩ closure (Ω : Set E) ⊆ O_G)
    (haeG : ∀ᵐ x ∂volume.restrict ((Ω : Set E) ∩ O_G),
      1 ≤ W1p.value (g_G : W1p volume Ω 2) x)
    (v_cut γ θ : W1p volume Ω 2)
    (hγ : γ = TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
      (TauCeti.W1p.posPart (by norm_num) (g_G : W1p volume Ω 2)))
    (hθ : θ = TauCeti.W1p.sup (by norm_num) v_cut γ)
    (hv_le : ∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.value v_cut x ≤ 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), x ∈ G → W1p.value θ x = 1 := by
  subst hθ hγ
  have hG_all : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      x ∈ (Ω : Set E) ∩ O_G → 1 ≤ W1p.value (g_G : W1p volume Ω 2) x :=
    ae_restrict_of_ae ((ae_restrict_iff' (Ω.isOpen.inter hO_G).measurableSet).mp haeG)
  filter_upwards [TauCeti.W1p.value_sup_ae (by norm_num) v_cut _,
    TauCeti.W1p.value_clamp_ae (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
      (TauCeti.W1p.posPart (by norm_num) (g_G : W1p volume Ω 2)),
    TauCeti.W1p.value_posPart (by norm_num) (g_G : W1p volume Ω 2) ▸
      Lp.coeFn_posPart (W1p.value (g_G : W1p volume Ω 2)),
    hG_all, hv_le, ae_restrict_mem Ω.isOpen.measurableSet] with x hθs hγcl hγp hG1 hv1 hxΩ hxG
  have h1 := hG1 ⟨hxΩ, hGO_G ⟨hxG, subset_closure hxΩ⟩⟩
  have hγ1 : W1p.value (TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
      (TauCeti.W1p.posPart (by norm_num) (g_G : W1p volume Ω 2))) x = 1 := by
    rw [hγcl, hγp, max_eq_left (le_max_right _ _), max_eq_left (by linarith),
      min_eq_right (by linarith)]
  rw [hθs, hγ1]; exact max_eq_right hv1

private lemma v_eps_eq_zero_of_lt {Ω : Opens E} {v : W1p volume Ω 2} (hv : v ∈ h1Tilde Ω)
    {ε : ℝ} (hε : 0 < ε) :
    let c_eps := TauCeti.W1p.clamp (by norm_num) (neg_nonpos.mpr hε.le) hε.le v
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      |rqcRep Ω ⟨v, hv⟩ x| < ε → W1p.value (v - c_eps) x = 0 := by
  intro c_eps
  filter_upwards [rqcRep_ae_eq Ω ⟨v, hv⟩, TauCeti.W1p.value_sub_ae v c_eps,
    TauCeti.W1p.value_clamp_ae (by norm_num) (neg_nonpos.mpr hε.le) hε.le v]
    with x hvrqc hvs hcl hlt
  rw [hvrqc] at hlt
  rw [hvs, Pi.sub_apply, hcl, max_eq_left (abs_le.mp hlt.le).1,
    min_eq_left (abs_le.mp hlt.le).2, sub_self]

private lemma norm_sup_w12_le {Ω : Opens E} (a b : W1p volume Ω 2) :
    ‖TauCeti.W1p.sup (by norm_num) a b‖ ≤ ‖b‖ + (‖a‖ + ‖b‖) := by
  rw [TauCeti.W1p.sup_def]
  set d : W1p volume Ω 2 := TauCeti.W1p.posPart (by norm_num) (a - b)
  have h1 : ‖b + d‖ ≤ ‖b‖ + ‖d‖ := norm_add_le b d
  have h2 : ‖d‖ ≤ ‖a - b‖ := norm_posPart_w12_le (a - b)
  have h3 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  linarith

private lemma exists_rqc_cutoff_theta {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {v : W1p volume Ω 2} (hv : v ∈ h1Tilde Ω)
    (hvrqe : RelQuasiEverywhere Ω (fun x ↦ x ∈ frontier (Ω : Set E) → rqcRep Ω ⟨v, hv⟩ x = 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (F_cpt : Set E) (θ : W1p volume Ω 2),
      IsCompact F_cpt ∧ F_cpt ⊆ (Ω : Set E) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value θ x| ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E),
        x ∉ F_cpt → W1p.value θ x = 1 ∨ |rqcRep Ω ⟨v, hv⟩ x| < ε) ∧
      ‖θ‖ < 3 * δ := by
  obtain ⟨G, hG, hcapG, hcontG⟩ := isRelQuasiContinuous_iff.mp
    (isRelQuasiContinuous_rqcRep Ω ⟨v, hv⟩) δ hδ
  let K_δ : Set E := {x ∈ closure (Ω : Set E) \ G | ε ≤ |rqcRep Ω ⟨v, hv⟩ x|}
  have hK_closed : IsClosed K_δ := by
    obtain ⟨F, hF, hFeq⟩ := isClosed_induced_iff.mp
      (isClosed_le (f := fun _ : ↥(closure (Ω : Set E) \ G) ↦ ε) continuous_const
        hcontG.abs.domRestrict)
    have heq : K_δ = (closure (Ω : Set E) \ G) ∩ F := by
      ext x; refine ⟨fun ⟨hx, hge⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxF⟩ ↦ ⟨hx, ?_⟩⟩
      · have hmem : (⟨x, hx⟩ : ↥(closure (Ω : Set E) \ G)) ∈ Subtype.val ⁻¹' F := by
          rw [hFeq]; exact hge
        exact hmem
      · have hmem : (⟨x, hx⟩ : ↥(closure (Ω : Set E) \ G)) ∈ Subtype.val ⁻¹' F := hxF
        rw [hFeq] at hmem; exact hmem
    rw [heq]; exact (isClosed_closure.sdiff hG).inter hF
  have hK_cpt : IsCompact K_δ :=
    hΩ.isCompact_closure.of_isClosed_subset hK_closed (fun _ hx ↦ hx.1.1)
  have hKF_polar : IsRelPolar Ω (K_δ ∩ frontier (Ω : Set E)) := by
    rw [relQuasiEverywhere_def] at hvrqe
    refine isRelPolar_mono (B := {x ∈ closure (Ω : Set E) |
      ¬ (x ∈ frontier (Ω : Set E) → rqcRep Ω ⟨v, hv⟩ x = 0)}) ?_ hvrqe
    rintro x ⟨⟨hx, hge⟩, hxfr⟩
    exact ⟨hx.1, fun h0 ↦ by rw [h0 hxfr, abs_zero] at hge; linarith⟩
  obtain ⟨ψ_seq, _, hψ_one, hψ_norm⟩ :=
    exists_contCompact_unit_on_compact_of_isRelPolar hΩ (hK_cpt.inter_right isClosed_frontier)
      (inter_subset_left.trans fun _ hx ↦ hx.1.1) hKF_polar
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hψ_norm) (δ / 2) (half_pos hδ))
  let ψ : h1ContCompact Ω := ψ_seq N₀
  have hψ_n : ‖((ψ : h1ContCompact Ω) : W1p volume Ω 2)‖ < δ / 2 := by
    simpa [Real.dist_eq] using hN₀ N₀ le_rfl
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp
    (isOpen_lt (f := fun _ : closure (Ω : Set E) ↦ (2⁻¹ : ℝ)) continuous_const
      (contCompactRep Ω ψ).continuous)
  have hF_sub : K_δ \ W ⊆ (Ω : Set E) := by
    rintro x ⟨hxK, hxnW⟩
    have hcl : x ∈ (Ω : Set E) ∪ frontier (Ω : Set E) := by
      rw [← closure_eq_self_union_frontier]; exact hxK.1.1
    refine hcl.resolve_right fun hxfr ↦ hxnW ?_
    obtain ⟨hxcl, h1⟩ := hψ_one N₀ x ⟨hxK, hxfr⟩
    have hmem : (⟨x, hxcl⟩ : closure (Ω : Set E)) ∈ Subtype.val ⁻¹' W := by
      rw [hWeq]; change (2⁻¹ : ℝ) < contCompactRep Ω ψ ⟨x, hxcl⟩; rw [h1]; norm_num
    exact hmem
  obtain ⟨g_G, O_G, hO_G, hGO_G, haeG, hgnorm⟩ := exists_admissible_of_relCap_lt hcapG
  set v_cut : W1p volume Ω 2 := TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0)
    zero_le_one ((2 : ℝ) • ((ψ : h1ContCompact Ω) : W1p volume Ω 2)) with hvcut_def
  set γ : W1p volume Ω 2 := TauCeti.W1p.clamp (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
    (TauCeti.W1p.posPart (by norm_num) (g_G : W1p volume Ω 2)) with hγ_def
  set θ : W1p volume Ω 2 := TauCeti.W1p.sup (by norm_num) v_cut γ with hθ_def
  have hvcut_Icc : ∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.value v_cut x ∈ Set.Icc (0 : ℝ) 1 :=
    (TauCeti.W1p.value_clamp_ae (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one _).mono
      fun _ hx ↦ hx.symm ▸ ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hγ_Icc : ∀ᵐ x ∂volume.restrict (Ω : Set E), W1p.value γ x ∈ Set.Icc (0 : ℝ) 1 :=
    (TauCeti.W1p.value_clamp_ae (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one _).mono
      fun _ hx ↦ hx.symm ▸ ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hθ_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value θ x| ≤ 1 := by
    filter_upwards [TauCeti.W1p.value_sup_ae (by norm_num) v_cut γ, hvcut_Icc, hγ_Icc]
      with _ hs h1 h2
    rw [hs, abs_of_nonneg (le_max_of_le_left h1.1)]; exact max_le h1.2 h2.2
  have hθ_norm : ‖θ‖ < 3 * δ := by
    have hvcut_n : ‖v_cut‖ < δ := by
      calc ‖v_cut‖ ≤ ‖(2 : ℝ) • ((ψ : h1ContCompact Ω) : W1p volume Ω 2)‖ :=
            TauCeti.W1p.norm_clamp_le (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one _
        _ = 2 * ‖((ψ : h1ContCompact Ω) : W1p volume Ω 2)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ < 2 * (δ / 2) := mul_lt_mul_of_pos_left hψ_n (by norm_num)
        _ = δ := mul_div_cancel₀ _ (by norm_num)
    have hγ_n : ‖γ‖ < δ := by
      have hg1 : ‖(g_G : W1p volume Ω 2)‖ < δ := by
        have h2 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_lt_top.ne
          ENNReal.ofReal_lt_top.ne).mpr hgnorm
        rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hδ.le] at h2
      exact ((TauCeti.W1p.norm_clamp_le (by norm_num) (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
        _).trans (norm_posPart_w12_le _)).trans_lt hg1
    have hsup_n : ‖θ‖ ≤ ‖γ‖ + (‖v_cut‖ + ‖γ‖) := hθ_def ▸ norm_sup_w12_le v_cut γ
    linarith
  have hθ_W := theta_eq_one_on_W ψ hWeq v_cut γ θ hvcut_def hθ_def (hγ_Icc.mono fun _ h ↦ h.2)
  have hθ_G := theta_eq_one_on_G hO_G hGO_G haeG v_cut γ θ hγ_def hθ_def
    (hvcut_Icc.mono fun _ h ↦ h.2)
  refine ⟨K_δ \ W, θ, hK_cpt.diff hW, hF_sub, hθ_bdd, ?_, hθ_norm⟩
  filter_upwards [hθ_W, hθ_G, ae_restrict_mem Ω.isOpen.measurableSet] with x hW1 hG1 hxΩ hxnF
  by_cases hxW : x ∈ W
  · exact Or.inl (hW1 hxW)
  · by_cases hxG : x ∈ G
    · exact Or.inl (hG1 hxG)
    · exact Or.inr (lt_of_not_ge fun hge ↦ hxnF ⟨⟨⟨subset_closure hxΩ, hxG⟩, hge⟩, hxW⟩)

private lemma exists_rqc_cutoff_mul {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {v : W1p volume Ω 2} (hv : v ∈ h1Tilde Ω) {M : ℝ}
    (hvrqe : RelQuasiEverywhere Ω (fun x ↦ x ∈ frontier (Ω : Set E) → rqcRep Ω ⟨v, hv⟩ x = 0))
    {ε : ℝ} (hε : 0 < ε) (v_eps : W1p volume Ω 2)
    (hveps_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value v_eps x| ≤ M)
    (hveps_zero : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      |rqcRep Ω ⟨v, hv⟩ x| < ε → W1p.value v_eps x = 0)
    (m : ℕ) :
    ∃ (p θ : W1p volume Ω 2),
      v_eps - p ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value θ x| ≤ 1) ∧
      W1p.value p =ᵐ[volume.restrict (Ω : Set E)]
        (fun x ↦ W1p.value θ x * W1p.value v_eps x) ∧
      W1p.gradient p =ᵐ[volume.restrict (Ω : Set E)]
        (fun x ↦ W1p.value θ x • W1p.gradient v_eps x +
          W1p.value v_eps x • W1p.gradient θ x) ∧
      ‖θ‖ < 3 * (2⁻¹ : ℝ) ^ (m + 1) := by
  obtain ⟨F_cpt, θ, hF_cpt, hF_sub, hθ_bdd, hθ_alt, hθ_norm⟩ :=
    exists_rqc_cutoff_theta (δ := (2⁻¹ : ℝ) ^ (m + 1)) hΩ hv hvrqe hε
      (pow_pos (by norm_num) (m + 1))
  obtain ⟨p, hp_val, hp_grad⟩ := exists_w12_mul_of_bounded θ v_eps ⟨max 1 M,
    hθ_bdd.mono fun _ hx ↦ hx.trans (le_max_left _ _),
    hveps_bdd.mono fun _ hx ↦ hx.trans (le_max_right _ _)⟩
  have hw_zero_off : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      x ∉ F_cpt → W1p.value (v_eps - p) x = 0 := by
    filter_upwards [TauCeti.W1p.value_sub_ae v_eps p, hp_val, hθ_alt, hveps_zero]
      with x hw_sub hpv halt hv0 hxnF
    rw [hw_sub, Pi.sub_apply, hpv]
    rcases halt hxnF with h1 | hlt
    · rw [h1, one_mul, sub_self]
    · rw [hv0 hlt, mul_zero, sub_zero]
  exact ⟨p, θ, TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by norm_num)
    hF_cpt hF_sub hw_zero_off, hθ_bdd, hp_val, hp_grad, hθ_norm⟩

private lemma mem_w1p0Submodule_of_bounded_rqe_zero {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {v : W1p volume Ω 2} (hv : v ∈ h1Tilde Ω) {M : ℝ} (hM : 0 ≤ M)
    (hv_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value v x| ≤ M)
    (hvrqe : RelQuasiEverywhere Ω (fun x ↦ x ∈ frontier (Ω : Set E) → rqcRep Ω ⟨v, hv⟩ x = 0)) :
    v ∈ TauCeti.w1p0Submodule volume Ω 2 := by
  let c_eps (k : ℕ) : W1p volume Ω 2 := TauCeti.W1p.clamp (by norm_num)
    (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le))
    (inv_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) k).le) v
  let v_eps (k : ℕ) : W1p volume Ω 2 := v - c_eps k
  suffices hveps_mem : ∀ k : ℕ, v_eps k ∈ TauCeti.w1p0Submodule volume Ω 2 by
    exact (TauCeti.w1p0Submodule volume Ω 2).isClosed.mem_of_tendsto
      (by simpa [v_eps] using tendsto_const_nhds.sub (tendsto_clamp_inv_zero v))
      (Eventually.of_forall hveps_mem)
  intro k
  let ε : ℝ := (k + 1 : ℝ)⁻¹; have hε : 0 < ε := inv_pos.mpr (Nat.cast_add_one_pos (α := ℝ) k)
  have hveps_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value (v_eps k) x| ≤ M := by
    filter_upwards [TauCeti.W1p.value_sub_ae v (c_eps k),
      TauCeti.W1p.value_clamp_ae (by norm_num) (neg_nonpos.mpr hε.le) hε.le v, hv_bdd]
      with x hvs hcl hM_x
    rw [hvs, Pi.sub_apply, hcl]
    rcases le_total (W1p.value v x) 0 with hle0 | hge0
    · rw [min_eq_left ((max_le hle0 (neg_nonpos.mpr hε.le)).trans hε.le)]
      rcases le_total (W1p.value v x) (-ε) with hle_e | hge_e
      · rw [max_eq_right hle_e]
        exact abs_le.mpr ⟨by linarith [neg_le_of_abs_le hM_x], by linarith⟩
      · rw [max_eq_left hge_e, sub_self, abs_zero]; exact hM
    · rw [max_eq_left ((neg_nonpos.mpr hε.le).trans hge0)]
      rcases le_total (W1p.value v x) ε with hle_e | hge_e
      · rw [min_eq_left hle_e, sub_self, abs_zero]; exact hM
      · rw [min_eq_right hge_e]; exact abs_le.mpr ⟨by linarith, by linarith [le_of_abs_le hM_x]⟩
  choose p θ hw_mem hθ_bdd hp_val hp_grad hθ_norm using
    exists_rqc_cutoff_mul hΩ hv hvrqe hε (v_eps k) hveps_bdd (v_eps_eq_zero_of_lt hv hε)
  have hθ_tend : Tendsto θ atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (hθ_norm m).le) (by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (2⁻¹ : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).const_mul 3))
  have hw_zero_grad : W1p.gradient (0 : W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have hp_tend : Tendsto p atTop (𝓝 0) :=
    tendsto_mul_w12_of_bounded (le_max_of_le_left zero_le_one) hθ_tend tendsto_const_nhds
      (fun m ↦ (hθ_bdd m).mono fun _ hx ↦ hx.trans (le_max_left _ _))
      (fun _ ↦ hveps_bdd.mono fun _ hx ↦ hx.trans (le_max_right _ _))
      (by filter_upwards [w1p_value_zero Ω ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))]
            with _ hz; rw [hz, Pi.zero_apply, abs_zero]; exact le_max_of_le_left zero_le_one)
      (hveps_bdd.mono fun _ hx ↦ hx.trans (le_max_right _ _)) hp_val hp_grad
      (by filter_upwards [w1p_value_zero Ω ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))]
            with _ hz; rw [hz, Pi.zero_apply, zero_mul])
      (by filter_upwards [w1p_value_zero Ω ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)),
            hw_zero_grad ▸ Lp.coeFn_zero E 2 (volume.restrict (Ω : Set E))]
            with _ hzv hzg
          rw [hzv, hzg, Pi.zero_apply, Pi.zero_apply, zero_smul, smul_zero, add_zero])
  exact (TauCeti.w1p0Submodule volume Ω 2).isClosed.mem_of_tendsto
    (by simpa using tendsto_const_nhds.sub hp_tend :
      Tendsto (fun m ↦ v_eps k - p m) atTop (𝓝 (v_eps k)))
    (Eventually.of_forall hw_mem)

/-- Characterization of `W^{1,2}_0(Ω)` inside `h1Tilde Ω` by vanishing r.q.e. on `frontier Ω`. -/
theorem mem_w1p0Submodule_iff_relQuasiEverywhere_zero {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (u : W1p volume Ω 2) :
    u ∈ TauCeti.w1p0Submodule volume Ω 2 ↔
      ∃ hu : u ∈ h1Tilde Ω,
        RelQuasiEverywhere Ω (fun x ↦ x ∈ frontier (Ω : Set E) → rqcRep Ω ⟨u, hu⟩ x = 0) := by
  constructor
  · intro hu₀
    have hu : u ∈ h1Tilde Ω := w1p0Submodule_le_h1Tilde Ω hu₀
    refine ⟨hu, ?_⟩
    have hu_cl : u ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
      rw [← TauCeti.coe_w1p0Submodule]; exact hu₀
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hu_cl
    choose φ hφ using hseq_mem
    let s : ℕ → h1Tilde Ω := fun n ↦ ⟨W1p.ofTestFunctionₗ volume Ω 2 (φ n),
      h1ContCompact_le_h1Tilde Ω (testFunction_mem_h1ContCompact (φ n)
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (φ n)))⟩
    obtain ⟨ψ, _, hrqe⟩ := exists_subseq_tendsto_rqe (u := s) (u₀ := ⟨u, hu⟩)
      (Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr (hseq_tend.congr fun n ↦ (hφ n).symm))
    have hrep_eq (k : ℕ) : RelQuasiEverywhere Ω (fun x ↦ ∃ hx : x ∈ closure (Ω : Set E),
        rqcRep Ω (s (ψ k)) x = (φ (ψ k) : E → ℝ) x) := by
      refine relQuasiEverywhere_mono (fun x _ ⟨hx', heq⟩ ↦ ⟨hx', ?_⟩)
        (rqcRep_eq_contCompactRep ⟨W1p.ofTestFunctionₗ volume Ω 2 (φ (ψ k)),
          testFunction_mem_h1ContCompact (φ (ψ k))
            (TauCeti.W1p.value_ofTestFunctionₗ_ae (φ (ψ k)))⟩)
      have hcpt : HasCompactSupport (fun y : closure (Ω : Set E) ↦ (φ (ψ k) : E → ℝ) y) :=
        (φ (ψ k)).hasCompactSupport.comp_isClosedEmbedding
          isClosed_closure.isClosedEmbedding_subtypeVal
      have h := contCompactRep_eq_of_ae ⟨W1p.ofTestFunctionₗ volume Ω 2 (φ (ψ k)),
        testFunction_mem_h1ContCompact (φ (ψ k))
          (TauCeti.W1p.value_ofTestFunctionₗ_ae (φ (ψ k)))⟩
        (g := ⟨⟨fun y ↦ (φ (ψ k) : E → ℝ) y,
          (φ (ψ k)).contDiff.continuous.comp continuous_subtype_val⟩, hcpt⟩) (by
          filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) (φ (ψ k)),
            ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
          rw [hy, extend_val_apply _ (subset_closure hyΩ)]; rfl)
      rwa [h] at heq
    refine relQuasiEverywhere_mono (fun x _ ⟨ht, hall⟩ hxfr ↦ ?_)
      (relQuasiEverywhere_and hrqe (relQuasiEverywhere_forall_nat hrep_eq))
    have h0 (k : ℕ) : rqcRep Ω (s (ψ k)) x = 0 := by
      obtain ⟨_, heq⟩ := hall k; rw [heq]
      refine image_eq_zero_of_notMem_tsupport fun hts ↦ ?_
      rw [Ω.isOpen.frontier_eq] at hxfr; exact hxfr.2 ((φ (ψ k)).tsupport_subset hts)
    simp_rw [h0] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
  · rintro ⟨hu, hrqe⟩
    let u_N (N : ℕ) : W1p volume Ω 2 :=
      TauCeti.W1p.clamp (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg N)) (Nat.cast_nonneg N) u
    refine (TauCeti.w1p0Submodule volume Ω 2).isClosed.mem_of_tendsto
      (TauCeti.W1p.tendsto_clamp_nat_atTop (by norm_num) u) (Eventually.of_forall fun N ↦ ?_)
    have huN_mem : u_N N ∈ h1Tilde Ω := clamp_mem_h1Tilde _ _ hu
    have huN_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value (u_N N) x| ≤ (N : ℝ) :=
      (TauCeti.W1p.value_clamp_ae (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg N))
        (Nat.cast_nonneg N) u).mono fun x hx ↦ by
          rw [hx]; exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
    have hcl_ae : ⇑(W1p.value (u_N N)) =ᵐ[volume.restrict (Ω : Set E)]
        fun x ↦ min (max (rqcRep Ω ⟨u, hu⟩ x) (-(N : ℝ))) (N : ℝ) := by
      filter_upwards [TauCeti.W1p.value_clamp_ae (by norm_num)
        (neg_nonpos.mpr (Nat.cast_nonneg N)) (Nat.cast_nonneg N) u,
        (rqcRep_ae_eq Ω ⟨u, hu⟩).symm] with _ h1 h2; rw [h1, h2]
    have heq := rqc_eq_rqe_of_ae_eq huN_mem huN_mem
      (isRelQuasiContinuous_rqcRep Ω ⟨u_N N, huN_mem⟩)
      ((isRelQuasiContinuous_rqcRep Ω ⟨u, hu⟩).clamp (-(N : ℝ)) (N : ℝ))
      (rqcRep_ae_eq Ω ⟨u_N N, huN_mem⟩).symm hcl_ae EventuallyEq.rfl
    exact mem_w1p0Submodule_of_bounded_rqe_zero hΩ huN_mem (Nat.cast_nonneg N) huN_bdd
      (relQuasiEverywhere_mono (fun _ _ h hxfr ↦ by
        rw [h.1, h.2 hxfr, max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg N)),
          min_eq_left (Nat.cast_nonneg N)]) (relQuasiEverywhere_and heq hrqe))

/-- The open unit ball in `ℝ²` is bounded, and constant `1` lies in `h1Tilde`. -/
theorem ball_fin_two_const_one_mem_h1Tilde :
    let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
    IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      TauCeti.W1p.const (mu := volume)
        (Omega := (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))))
        (p := 2) 1 ∈
        h1Tilde (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) :=
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  ⟨Metric.isBounded_ball, h1ContCompact_le_h1Tilde _
    (const_mem_h1ContCompact Metric.isBounded_ball 1)⟩

/-- Constant `1` on the open unit ball in `ℝ²` does not lie in `W^{1,2}_0(Ω)`. -/
theorem ball_fin_two_const_one_not_mem_w1p0Submodule :
    let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
    TauCeti.W1p.const (mu := volume)
      (Omega := (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))))
      (p := 2) 1 ∉
      TauCeti.w1p0Submodule volume
        (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))) 2 := by
  intro _ hmem
  let Ω₂ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hΩ : IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
  have hne : (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let c1 : W1p volume Ω₂ 2 := TauCeti.W1p.const 1
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := innerSL ℝ w
  have hf : ContDiff ℝ ∞ f := (innerSL ℝ w).contDiff
  have hgradf (x : EuclideanSpace ℝ (Fin 2)) : ∇ f x = w := by
    rw [_root_.gradient, (innerSL ℝ w).fderiv]
    have hid : innerSL ℝ w = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) w := by
      ext y; rw [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
    rw [hid, LinearIsometryEquiv.symm_apply_apply]
  have hfM : ∀ x ∈ Ω₂, |f x| ≤ 1 := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := by simpa [Ω₂] using hx
    have hw1 : ‖w‖ = 1 := by simp [w]
    exact (abs_real_inner_le_norm w x).trans (by nlinarith)
  have hgM : ∀ x ∈ Ω₂, ‖∇ f x‖ ≤ 1 := fun x _ ↦ by simp [hgradf, w]
  let g : W1p volume Ω₂ 2 := TauCeti.W1p.contDiffSMul f hf zero_le_one hfM hgM c1
  have hg_mem : g ∈ TauCeti.w1p0Submodule volume Ω₂ 2 :=
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule hf zero_le_one hfM hgM hmem
  have hg_grad : ∀ᵐ x ∂volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪W1p.gradient g x, w⟫_ℝ = 1 := by
    have hvc : W1p.value c1 =
        Lp.const 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))) 1 :=
      TauCeti.W1p.value_const 1
    have hgc : W1p.gradient c1 = 0 := TauCeti.W1p.gradient_const 1
    filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae hf zero_le_one hfM hgM c1,
      hvc ▸ Lp.coeFn_const 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ),
      hgc ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 2))))] with x hg hv1 hg0
    rw [hg, hv1, hg0, hgradf, Pi.zero_apply, Function.const_apply, smul_zero, zero_add, one_smul]
    simp [w]
  exact TauCeti.W1p0.not_exists_value_ae_eq_const_of_inner_gradient_eq_one
    (Omega := Ω₂) hΩ hne (u := 0) (g := g) hg_grad
    ((TauCeti.w1p0Submodule volume Ω₂ 2).sub_mem
      (TauCeti.w1p0Submodule volume Ω₂ 2).zero_mem hg_mem)
    ⟨0, w1p_value_zero Ω₂ ▸ Lp.coeFn_zero ℝ 2 _⟩

/-- The boundary circle of the unit ball in `ℝ²` is not relatively polar. -/
theorem not_isRelPolar_frontier_ball_fin_two :
    ¬ IsRelPolar
      (⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2)))
      (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  intro hpolar
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  obtain ⟨hΩ, h1mem⟩ := ball_fin_two_const_one_mem_h1Tilde
  let Ω₂ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let c1 : W1p volume Ω₂ 2 := TauCeti.W1p.const 1
  have hrqe : RelQuasiEverywhere Ω₂
      (fun x ↦ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        rqcRep Ω₂ ⟨c1, h1mem⟩ x = 0) := by
    rw [relQuasiEverywhere_def]
    exact isRelPolar_mono (fun _ ⟨_, hnot⟩ ↦ by
      by_contra hxn; exact hnot fun hfr ↦ absurd hfr hxn) hpolar
  exact ball_fin_two_const_one_not_mem_w1p0Submodule
    ((mem_w1p0Submodule_iff_relQuasiEverywhere_zero hΩ c1).mpr ⟨h1mem, hrqe⟩)

end DirichletCharacterization

end Analysis

end
