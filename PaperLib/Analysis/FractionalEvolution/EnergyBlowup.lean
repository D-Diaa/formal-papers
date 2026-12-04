/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FractionalEvolution.GraphDomainSemilinear
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.FractionalEvolution.SemilinearWellPosedness
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Density

/-!
# Levine Energy-Virial, Kaplan Blow-Up, and Ferreira–de Pablo Monotonicity for `L²` PDEs

Derives Levine's concavity finite-time blow-up bound (`levine_pde_blowup`, `levine_pde_no_global`),
Kaplan's principal-eigenfunction blow-up bound (`kaplan_selfAdjoint_pde_blowup`,
`kaplan_selfAdjoint_pde_no_global`, `kaplan_selfAdjoint_of_isClassicalSemilinearSolution`), and
Ferreira–de Pablo time-monotonicity (`ferreira_de_pablo_lp_pde_monotone`) directly from `Lp ℝ 2 μ`
PDE trajectories satisfying `u'(t) = -B u(t) + u(t)^p` or `u'(t) = -A^α u(t) + u(t)^p`, together
with concrete non-vacuity witnesses.

## Main declarations

* `FractionalEvolution.levine_pde_blowup`, `levine_pde_no_global`: `Lp` Levine PDE blow-up.
* `FractionalEvolution.kaplan_selfAdjoint_pde_blowup`, `kaplan_selfAdjoint_pde_no_global`,
  `FractionalEvolution.kaplan_selfAdjoint_of_isClassicalSemilinearSolution`:
  `Lp` Kaplan fractional eigenfunction blow-up.
* `FractionalEvolution.ferreira_de_pablo_lp_pde_monotone`: Ferreira–de Pablo time-monotonicity for
  nonnegative `Lp ℝ 2 μ` semilinear PDE solutions.
* `FractionalEvolution.exists_semilinearStrong_wellposedness_witness`,
  `FractionalEvolution.exists_intermediate_space_wellposedness_witness`,
  `FractionalEvolution.exists_semilinearStrong_blowup_witness`: concrete non-vacuity witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace LinearPMap NNReal Topology

namespace FractionalEvolution

/-! ### 4. Levine and Kaplan `L²` PDE blow-up derivations -/

section LpBlowUp

private lemma pow_taylor_rem_le (p : ℕ) {M a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |b ^ (p + 1) - a ^ (p + 1) - ((p : ℝ) + 1) * a ^ p * (b - a)| ≤
      ((p : ℝ) * ((p : ℝ) + 1)) * (max M 1) ^ (p - 1) * |b - a| ^ 2 := by
  let M₀ : ℝ := max M 1; have hM₀_nn : 0 ≤ M₀ := zero_le_one.trans (le_max_right _ _)
  have ha₀ : |a| ≤ M₀ := ha.trans (le_max_left _ _)
  have hb₀ : |b| ≤ M₀ := hb.trans (le_max_left _ _)
  have hdecomp : b ^ (p + 1) - a ^ (p + 1) - ((p : ℝ) + 1) * a ^ p * (b - a) =
      (b - a) * ∑ j ∈ Finset.range (p + 1), (b ^ j - a ^ j) * a ^ (p - j) := by
    rw [show b ^ (p + 1) - a ^ (p + 1) = (b - a) * ∑ j ∈ Finset.range (p + 1), b ^ j * a ^ (p - j)
        by rw [mul_comm, ← geom_sum₂_mul b a (p + 1)]; congr 2,
      show ((p : ℝ) + 1) * a ^ p = ∑ j ∈ Finset.range (p + 1), a ^ j * a ^ (p - j) by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
          (geom_sum₂_self a (p + 1)).symm,
      mul_comm _ (b - a), ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm)
  have hterm : ∀ j ∈ Finset.range (p + 1),
      |(b ^ j - a ^ j) * a ^ (p - j)| ≤ |b - a| * (p : ℝ) * M₀ ^ (p - 1) := fun j hj ↦ by
    have hj_le : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_mul, show b ^ j - a ^ j = (∑ i ∈ Finset.range j, b ^ i * a ^ (j - 1 - i)) * (b - a)
      from (geom_sum₂_mul b a j).symm, abs_mul, abs_pow, mul_right_comm, mul_comm _ |b - a|]
    have htri : |∑ i ∈ Finset.range j, b ^ i * a ^ (j - 1 - i)| ≤
        ∑ i ∈ Finset.range j, M₀ ^ i * M₀ ^ (j - 1 - i) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
        rw [abs_mul, abs_pow, abs_pow]; exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb₀ _)
          (pow_le_pow_left₀ (abs_nonneg _) ha₀ _) (by positivity) (by positivity))
    have hpow : (∑ i ∈ Finset.range j, M₀ ^ i * M₀ ^ (j - 1 - i)) * M₀ ^ (p - j) =
        (j : ℝ) * M₀ ^ (p - 1) := by
      rw [Finset.sum_mul, Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi; rw [← pow_add, ← pow_add,
          show i + (j - 1 - i) + (p - j) = p - 1 by omega]]; simp
    have hsum_j : |∑ i ∈ Finset.range j, b ^ i * a ^ (j - 1 - i)| * |a| ^ (p - j) ≤
        (p : ℝ) * M₀ ^ (p - 1) :=
      (mul_le_mul htri (pow_le_pow_left₀ (abs_nonneg _) ha₀ _) (by positivity)
        (by positivity)).trans (hpow ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le)
          (pow_nonneg hM₀_nn _))
    exact (mul_le_mul_of_nonneg_left hsum_j (abs_nonneg _)).trans_eq (by ring)
  rw [hdecomp, abs_mul]
  have hsum : |∑ j ∈ Finset.range (p + 1), (b ^ j - a ^ j) * a ^ (p - j)| ≤
      ((p : ℝ) + 1) * (|b - a| * (p : ℝ) * M₀ ^ (p - 1)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]))
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)

private lemma hasDerivAt_linearExt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {f f' : ℝ → E}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ if s < 0 then f 0 + s • f' 0
      else if s ≤ T then f s else f T + (s - T) • f' T) (f' t) t := by
  let g : ℝ → E := fun s ↦ if s < 0 then f 0 + s • f' 0
    else if s ≤ T then f s else f T + (s - T) • f' T
  have hg_cc : EqOn g f (Icc 0 T) := fun s hs ↦ by
    dsimp only [g]; split_ifs with h1 h2 <;> [linarith [hs.1]; rfl; exact absurd hs.2 h2]
  have hg_le : EqOn g (fun s ↦ f 0 + s • f' 0) (Iic 0) := fun s (hs : s ≤ 0) ↦ by
    rcases hs.eq_or_lt with rfl | hlt
    · simp [g, hT.le]
    · dsimp only [g]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hlt h
  have hg_ge : EqOn g (fun s ↦ f T + (s - T) • f' T) (Ici T) := fun s (hs : T ≤ s) ↦ by
    rcases hs.eq_or_lt with h_eq | hlt
    · rw [← h_eq]; simp [g, hT.le]
    · dsimp only [g]; split_ifs with h1 h2
      · exact absurd (hT.le.trans hs) h1.not_ge
      · exact absurd h2 hlt.not_ge
      · rfl
  intro t ht; rcases ht.1.eq_or_lt with rfl | ht0
  · have h1 : HasDerivWithinAt g (f' 0) (Iic 0) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (f 0)).add ((hasDerivAt_id (0 : ℝ)).smul_const
        (f' 0))).congr_deriv (by simp)).hasDerivWithinAt (s := Iic 0)).congr hg_le (hg_le le_rfl)
    have hun : Iic 0 ∪ Icc 0 T = Iic T := by
      ext s; exact ⟨(·.elim (·.trans hT.le) (·.2)),
        fun hs ↦ (le_or_gt s 0).elim Or.inl fun h0 ↦ Or.inr ⟨h0.le, hs⟩⟩
    exact (h1.union ((hf 0 ht).congr hg_cc (hg_cc ht))).hasDerivAt (hun ▸ Iic_mem_nhds hT)
  · rcases ht.2.eq_or_lt with h_eq | htT
    · have h2 : HasDerivWithinAt g (f' T) (Ici T) T :=
        ((((hasDerivAt_const T (f T)).add (((hasDerivAt_id T).sub_const T).smul_const
          (f' T))).congr_deriv (by simp)).hasDerivWithinAt (s := Ici T)).congr hg_ge (hg_ge le_rfl)
      have hun : Icc 0 T ∪ Ici T = Ici 0 := by
        ext s; exact ⟨(·.elim (·.1) (hT.le.trans ·)),
          fun hs ↦ (le_or_gt s T).elim (fun h' ↦ Or.inl ⟨hs, h'⟩) fun h' ↦ Or.inr h'.le⟩
      rw [h_eq]; exact (((hf T ⟨hT.le, le_rfl⟩).congr hg_cc (hg_cc ⟨hT.le, le_rfl⟩)).union
        h2).hasDerivAt (hun ▸ Ici_mem_nhds hT)
    · exact ((hf t ht).congr hg_cc (hg_cc ht)).hasDerivAt (Icc_mem_nhds ht0 htT)

private lemma hasDerivWithinAt_inner_rem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s : Set ℝ} {t : ℝ} {F err : ℝ → ℝ} {u u' g : ℝ → H}
    (hu : HasDerivWithinAt u (u' t) s t)
    (hrem : ∀ r ∈ s, |F r - F t - ⟪g t, u r - u t⟫_ℝ| ≤ err r * ‖u r - u t‖)
    (herr : Tendsto err (𝓝[s] t) (𝓝 0)) : HasDerivWithinAt F (⟪g t, u' t⟫_ℝ) s t := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have h1 : (fun r ↦ ⟪g t, u r - u t - (r - t) • u' t⟫_ℝ) =o[𝓝[s] t] (· - t) :=
    (hasDerivWithinAt_iff_isLittleO.mp
      ((innerSL ℝ (g t)).hasFDerivAt.comp_hasDerivWithinAt t hu)).congr'
      (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, inner_sub_right, real_inner_smul_right])
      (Eventually.of_forall fun _ ↦ rfl)
  have hbig : (fun r ↦ F r - F t - ⟪g t, u r - u t⟫_ℝ) =O[𝓝[s] t] fun r ↦ err r * ‖u r - u t‖ :=
    Asymptotics.IsBigO.of_bound 1 (eventually_nhdsWithin_of_forall fun r hr ↦ by
      rw [one_mul, Real.norm_eq_abs]; exact (hrem r hr).trans (le_abs_self _))
  have h2 := hbig.trans_isLittleO (by
    simpa only [one_mul] using ((Asymptotics.isLittleO_one_iff ℝ).mpr herr).mul_isBigO
      hu.differentiableWithinAt.isBigO_sub.norm_left)
  refine (h1.add h2).congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [smul_eq_mul, inner_sub_right, inner_sub_right, real_inner_smul_right]; ring

/-- **Levine energy-virial finite-time blow-up for `Lp ℝ 2 μ` PDE solutions**. -/
theorem levine_pde_blowup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : Lp ℝ 2 μ)⟫_ℝ)
    {p : ℕ} (hp : 2 ≤ p) {T : ℝ} (hT : 0 < T) {u uPow : ℝ → Lp ℝ 2 μ}
    (hu_dom : ∀ t ∈ Icc 0 T, u t ∈ B.domain)
    {Bu : ℝ → Lp ℝ 2 μ} (hBu_cont : ContinuousOn Bu (Icc 0 T))
    (hBu_eq : ∀ (t : ℝ) (ht : t ∈ Icc 0 T), Bu t = B ⟨u t, hu_dom t ht⟩)
    (hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-Bu t + uPow t) (Icc 0 T) t)
    (huPow_eq : ∀ t ∈ Icc 0 T, (uPow t : Ω → ℝ) =ᵐ[μ] fun x ↦ (u t x) ^ p)
    (hu_bdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂μ, |(u t : Ω → ℝ) x| ≤ M)
    (hE0 : (1 / 2 : ℝ) * ⟪B ⟨u 0, hu_dom 0 (left_mem_Icc.mpr hT.le)⟩, u 0⟫_ℝ -
        ((p : ℝ) + 1)⁻¹ * ∫ x, (u 0 x) ^ (p + 1) ∂μ < 0) :
    T < 4 * (p : ℝ) * ‖u 0‖ ^ 2 /
      (((p : ℝ) - 1) ^ 2 * ((p : ℝ) + 1) *
        (-((1 / 2 : ℝ) * ⟪B ⟨u 0, hu_dom 0 (left_mem_Icc.mpr hT.le)⟩, u 0⟫_ℝ -
          ((p : ℝ) + 1)⁻¹ * ∫ x, (u 0 x) ^ (p + 1) ∂μ))) := by
  obtain ⟨M, hu_bdd⟩ := hu_bdd
  let M₀ : ℝ := max M 1; have hM₀_nn : 0 ≤ M₀ := zero_le_one.trans (le_max_right M 1)
  have hu_bdd₀ : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂μ, |(u t : Ω → ℝ) x| ≤ M₀ := fun t ht ↦
    (hu_bdd t ht).mono fun _ hx ↦ hx.trans (le_max_left _ _)
  have hu_cont : ContinuousOn u (Icc 0 T) := fun t ht ↦ (hu_deriv t ht).continuousWithinAt
  have huPow_cont : ContinuousOn uPow (Icc 0 T) := fun t ht ↦ by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_) (by
        have hlim := Tendsto.const_mul ((p : ℝ) * M₀ ^ (p - 1))
          (tendsto_iff_norm_sub_tendsto_zero.mp (hu_cont t ht).tendsto)
        simpa only [mul_zero] using hlim)
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (norm_nonneg _)) ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← real_inner_self_eq_norm_sq,
      L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul _) ?_
    filter_upwards [huPow_eq s hs, huPow_eq t ht, hu_bdd₀ s hs, hu_bdd₀ t ht,
      Lp.coeFn_sub (uPow s) (uPow t), Lp.coeFn_sub (u s) (u t)] with x hps hpt hxs hxt hc1 hc2
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hc1, hc2, Pi.sub_apply,
      hps, hpt]
    have hsum : ∑ i ∈ Finset.range p, |(u s x) ^ i * (u t x) ^ (p - 1 - i)| ≤
        (p : ℝ) * M₀ ^ (p - 1) := by
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have := Finset.mem_range.mp hi
      rw [abs_mul, abs_pow, abs_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxs _)
        (pow_le_pow_left₀ (abs_nonneg _) hxt _) (by positivity) (by positivity)).trans_eq
          (by rw [← pow_add, show i + (p - 1 - i) = p - 1 by omega])
    have hd : |(u s x) ^ p - (u t x) ^ p| ≤ (p : ℝ) * M₀ ^ (p - 1) * |u s x - u t x| := by
      rw [← geom_sum₂_mul (u s x) (u t x) p, abs_mul]
      exact mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hsum) (abs_nonneg _)
    exact ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hd 2)).trans_eq
      (by rw [mul_pow, sq_abs])
  let u' : ℝ → Lp ℝ 2 μ := fun t ↦ -Bu t + uPow t
  have hu'_cont : ContinuousOn u' (Icc 0 T) := hBu_cont.neg.add huPow_cont
  let Q : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ⟪Bu t, u t⟫_ℝ
  let G : ℝ → ℝ := fun t ↦ ((p : ℝ) + 1)⁻¹ * ∫ x, (u t x) ^ (p + 1) ∂μ
  let E : ℝ → ℝ := fun t ↦ Q t - G t
  have hQ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q (⟪Bu t, u' t⟫_ℝ) (Icc 0 T) t := fun t ht ↦ by
    refine hasDerivWithinAt_inner_rem (hu_deriv t ht) (fun s hs ↦ ?_) (by simpa only [mul_zero]
      using (tendsto_iff_norm_sub_tendsto_zero.mp (hBu_cont t ht).tendsto).const_mul (1 / 2 : ℝ))
    have hsym : ⟪Bu s, u t⟫_ℝ = ⟪Bu t, u s⟫_ℝ := by
      rw [hBu_eq s hs, hBu_eq t ht, hB.isFormalAdjoint ⟨u s, hu_dom s hs⟩ ⟨u t, hu_dom t ht⟩,
        real_inner_comm]
    have hdiff : Q s - Q t - ⟪Bu t, u s - u t⟫_ℝ = (1 / 2 : ℝ) * ⟪Bu s - Bu t, u s - u t⟫_ℝ := by
      dsimp only [Q]
      have : ⟪Bu s, u s⟫_ℝ - ⟪Bu t, u t⟫_ℝ = ⟪Bu s + Bu t, u s - u t⟫_ℝ := by
        rw [inner_add_left, inner_sub_right, inner_sub_right, hsym]; ring
      rw [← mul_sub, this, inner_add_left, inner_sub_left]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
  have hint_pow : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ (u t x) ^ (p + 1)) μ ∧
      ∫ x, (u t x) ^ (p + 1) ∂μ = ⟪uPow t, u t⟫_ℝ := fun t ht ↦ by
    have hae : (fun x ↦ ⟪(uPow t : Ω → ℝ) x, (u t : Ω → ℝ) x⟫_ℝ) =ᵐ[μ]
        fun x ↦ (u t x) ^ (p + 1) := (huPow_eq t ht).mono fun x hx ↦ by
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      dsimp only at hx; rw [hx, mul_comm, ← pow_succ]
    exact ⟨(L2.integrable_inner _ _).congr hae, by rw [L2.inner_def, integral_congr_ae hae]⟩
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  let C_rem : ℝ := (p : ℝ) * ((p : ℝ) + 1) * M₀ ^ (p - 1)
  have hG_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (⟪uPow t, u' t⟫_ℝ) (Icc 0 T) t := fun t ht ↦ by
    refine hasDerivWithinAt_inner_rem (hu_deriv t ht) (fun s hs ↦ ?_) (by
      have hlim := Tendsto.const_mul ((p : ℝ) * M₀ ^ (p - 1))
        (tendsto_iff_norm_sub_tendsto_zero.mp (hu_cont t ht).tendsto)
      simpa only [mul_zero] using hlim)
    have hae_pt : (fun x ↦ ⟪(uPow t : Ω → ℝ) x, ((u s - u t : Lp ℝ 2 μ) : Ω → ℝ) x⟫_ℝ) =ᵐ[μ]
        fun x ↦ (u t x) ^ p * (u s x - u t x) := by
      filter_upwards [huPow_eq t ht, Lp.coeFn_sub (u s) (u t)] with x hpx hsub
      rw [RCLike.inner_apply, RCLike.conj_to_real, hpx, hsub, Pi.sub_apply, mul_comm]
    have hint_pt := (L2.integrable_inner (uPow t) (u s - u t)).congr hae_pt
    have hsub1 : Integrable (fun x ↦ (u s x) ^ (p + 1) - (u t x) ^ (p + 1)) μ :=
      (hint_pow s hs).1.sub (hint_pow t ht).1
    have hcomb : G s - G t - ⟪uPow t, u s - u t⟫_ℝ = ((p : ℝ) + 1)⁻¹ *
        ∫ x, ((u s x) ^ (p + 1) - (u t x) ^ (p + 1) -
          ((p : ℝ) + 1) * (u t x) ^ p * (u s x - u t x)) ∂μ := by
      have hin : ⟪uPow t, u s - u t⟫_ℝ =
          ((p : ℝ) + 1)⁻¹ * ∫ x, ((p : ℝ) + 1) * ((u t x) ^ p * (u s x - u t x)) ∂μ := by
        rw [L2.inner_def, integral_congr_ae hae_pt, integral_const_mul,
          inv_mul_cancel_left₀ hp1_pos.ne']
      dsimp only [G]; rw [hin, ← mul_sub, ← mul_sub,
        ← integral_sub (hint_pow s hs).1 (hint_pow t ht).1,
        ← integral_sub hsub1 (hint_pt.const_mul ((p : ℝ) + 1))]
      exact congrArg _ (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
    have hrem_int : Integrable (fun x ↦ (u s x) ^ (p + 1) - (u t x) ^ (p + 1) -
        ((p : ℝ) + 1) * (u t x) ^ p * (u s x - u t x)) μ :=
      (hsub1.sub (hint_pt.const_mul ((p : ℝ) + 1))).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
    have hint_le : ∫ x, |(u s x) ^ (p + 1) - (u t x) ^ (p + 1) -
          ((p : ℝ) + 1) * (u t x) ^ p * (u s x - u t x)| ∂μ ≤
        C_rem * ‖u s - u t‖ * ‖u s - u t‖ := by
      refine (integral_mono_ae hrem_int.abs ((L2.integrable_inner (u s - u t)
        (u s - u t)).const_mul C_rem) ?_).trans_eq (by
          rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq, sq]; ring)
      filter_upwards [hu_bdd₀ s hs, hu_bdd₀ t ht, Lp.coeFn_sub (u s) (u t)] with x hxs hxt hc
      rw [hc, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hbd := pow_taylor_rem_le p hxt hxs; rw [max_eq_left (le_max_right M 1)] at hbd
      dsimp only [C_rem]; simpa only [sq_abs, mul_assoc] using hbd
    rw [hcomb, abs_mul, abs_of_pos (inv_pos.mpr hp1_pos), ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ((integral_congr_ae
      (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)).symm ▸ hint_le))
      (by positivity)).trans_eq ?_; dsimp only [C_rem]; field_simp [hp1_pos.ne']
  have hE_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (-‖u' t‖ ^ 2) (Icc 0 T) t := fun t ht ↦ by
    refine ((hQ_deriv t ht).sub (hG_deriv t ht)).congr_deriv ?_
    rw [← real_inner_self_eq_norm_sq (u' t)]
    dsimp only [u']; rw [inner_add_left, inner_neg_left]; ring
  have hvirial : ∀ t ∈ Icc 0 T, -((p : ℝ) + 1) * E t ≤ ⟪u t, u' t⟫_ℝ := fun t ht ↦ by
    have hQ_nn : 0 ≤ Q t := mul_nonneg (by positivity) (by rw [hBu_eq t ht]; exact hB_nn _)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hid_pow : ∫ x, (u t x) ^ (p + 1) ∂μ = ⟪u t, uPow t⟫_ℝ :=
      (hint_pow t ht).2.trans (real_inner_comm _ _)
    have h_id : ⟪u t, u' t⟫_ℝ = -((p : ℝ) + 1) * E t + ((p : ℝ) - 1) * Q t := by
      dsimp only [E, Q, G, u']
      rw [inner_add_right, inner_neg_right, real_inner_comm (u t) (Bu t), ← hid_pow]
      field_simp [hp1_pos.ne']; ring
    nlinarith
  let u_ext : ℝ → Lp ℝ 2 μ := fun s ↦ if s < 0 then u 0 + s • u' 0
    else if s ≤ T then u s else u T + (s - T) • u' T
  let E_ext : ℝ → ℝ := fun s ↦ if s < 0 then E 0 + s • (-‖u' 0‖ ^ 2)
    else if s ≤ T then E s else E T + (s - T) • (-‖u' T‖ ^ 2)
  have hu_ext0 : u_ext 0 = u 0 := by simp [u_ext, hT.le]
  have hE_ext0 : E_ext 0 = E 0 := by simp [E_ext, hT.le]
  have hres := levine_hilbert_blowup (p := (p : ℝ)) (u := u_ext) (u' := u') (E := E_ext)
    (by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hp) hT hu'_cont
    (hasDerivAt_linearExt hT hu_deriv) (hasDerivAt_linearExt hT hE_deriv)
    (by rw [hE_ext0]; dsimp only [E, Q, G]; rwa [hBu_eq 0 (left_mem_Icc.mpr hT.le)])
    fun t ht ↦ by
      have hu_t : u_ext t = u t := by simp [u_ext, not_lt.mpr ht.1, ht.2]
      have hE_t : E_ext t = E t := by simp [E_ext, not_lt.mpr ht.1, ht.2]
      change -((p : ℝ) + 1) * E_ext t ≤ ⟪u_ext t, u' t⟫_ℝ; rw [hu_t, hE_t]; exact hvirial t ht
  rw [hu_ext0, hE_ext0] at hres
  simpa only [E, Q, G, hBu_eq 0 (left_mem_Icc.mpr hT.le)] using hres

/-- **Nonexistence of global `Lp ℝ 2 μ` solutions under Levine's negative-energy condition**. -/
theorem levine_pde_no_global {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : Lp ℝ 2 μ)⟫_ℝ)
    {p : ℕ} (hp : 2 ≤ p) {u uPow Bu : ℝ → Lp ℝ 2 μ}
    (hu_dom : ∀ t : ℝ, 0 ≤ t → u t ∈ B.domain) (hBu_cont : ContinuousOn Bu (Ici 0))
    (hBu_eq : ∀ t : ℝ, (ht : 0 ≤ t) → Bu t = B ⟨u t, hu_dom t ht⟩)
    (hu_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (-Bu t + uPow t) (Ici 0) t)
    (huPow_eq : ∀ t : ℝ, 0 ≤ t → (uPow t : Ω → ℝ) =ᵐ[μ] fun x ↦ (u t x) ^ p)
    (hu_bdd : ∀ T : ℝ, 0 < T → ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂μ, |(u t : Ω → ℝ) x| ≤ M)
    (hE0 : (1 / 2 : ℝ) * ⟪B ⟨u 0, hu_dom 0 le_rfl⟩, u 0⟫_ℝ -
        ((p : ℝ) + 1)⁻¹ * ∫ x, (u 0 x) ^ (p + 1) ∂μ < 0) : False := by
  let T : ℝ := 4 * (p : ℝ) * ‖u 0‖ ^ 2 / (((p : ℝ) - 1) ^ 2 * ((p : ℝ) + 1) *
    (-((1 / 2 : ℝ) * ⟪B ⟨u 0, hu_dom 0 le_rfl⟩, u 0⟫_ℝ -
      ((p : ℝ) + 1)⁻¹ * ∫ x, (u 0 x) ^ (p + 1) ∂μ))) + 1
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hp
  have hT : 0 < T := by positivity [sub_pos.mpr hp1, neg_pos.mpr hE0]
  have hlt := levine_pde_blowup B hB hB_nn hp hT (fun t ht ↦ hu_dom t ht.1)
    (hBu_cont.mono Icc_subset_Ici_self) (fun t ht ↦ hBu_eq t ht.1)
    (fun t ht ↦ (hu_deriv t ht.1).mono Icc_subset_Ici_self) (fun t ht ↦ huPow_eq t ht.1)
    (hu_bdd T hT) hE0
  dsimp only [T] at hlt; linarith

/-- **Kaplan fractional eigenfunction finite-time blow-up for self-adjoint `Lp ℝ 2 μ` PDEs**. -/
theorem kaplan_selfAdjoint_pde_blowup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : Lp ℝ 2 μ)⟫_ℝ)
    {α : ℝ} (hα : α ∈ Ioc 0 1) {φ₀ : Lp ℝ 2 μ} (hφ₀_dom : φ₀ ∈ A.domain)
    {κ₀ : ℝ} (hκ₀_nn : 0 ≤ κ₀) (hκ₀ : A ⟨φ₀, hφ₀_dom⟩ = κ₀ • φ₀)
    (hφ₀_nn : 0 ≤ᵐ[μ] (φ₀ : Ω → ℝ)) (hφ₀_one : ∫ x, (φ₀ : Ω → ℝ) x ∂μ = 1)
    {p : ℝ} (hp : 1 < p) {T : ℝ} (hT : 0 < T) {u uPow : ℝ → Lp ℝ 2 μ}
    (hu_nn : ∀ t ∈ Ico 0 T, 0 ≤ᵐ[μ] (u t : Ω → ℝ))
    (hu_deriv : ∀ t ∈ Ico 0 T, ∃ hut : u t ∈ (realFracPower A hA hA_nn hα).domain,
      HasDerivWithinAt u (-(realFracPower A hA hA_nn hα) ⟨u t, hut⟩ + uPow t) (Ico 0 T) t)
    (huPow_eq : ∀ t ∈ Ico 0 T, (uPow t : Ω → ℝ) =ᵐ[μ] fun x ↦ (u t x) ^ p)
    (hy₀ : 0 < ⟪u 0, φ₀⟫_ℝ) (hcrit : κ₀ ^ α < (⟪u 0, φ₀⟫_ℝ) ^ (p - 1)) :
    T ≤ (⟪u 0, φ₀⟫_ℝ) ^ (1 - p) /
      ((p - 1) * (1 - κ₀ ^ α * (⟪u 0, φ₀⟫_ℝ) ^ (1 - p))) := by
  let ν : Measure Ω := μ.withDensity (fun x ↦ ENNReal.ofReal ((φ₀ : Ω → ℝ) x))
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact TauCeti.MeasureTheory.lintegral_ofReal_eq_one hφ₀_nn hφ₀_one⟩
  have hφ₀_meas : AEMeasurable (φ₀ : Ω → ℝ) μ := (Lp.aestronglyMeasurable φ₀).aemeasurable
  have hl1 : ∀ g : Lp ℝ 2 μ,
      Integrable (g : Ω → ℝ) ν ∧ ∫ x, (g : Ω → ℝ) x ∂ν = ⟪g, φ₀⟫_ℝ := fun g ↦ by
    have hint_μ : Integrable (fun x ↦ (φ₀ : Ω → ℝ) x • (g : Ω → ℝ) x) μ :=
      (L2.integrable_inner g φ₀).congr (Eventually.of_forall fun _ ↦ by
        simp [RCLike.inner_apply, smul_eq_mul])
    refine ⟨(TauCeti.Probability.integrable_withDensity_ofReal_iff hφ₀_meas hφ₀_nn).mpr hint_μ, ?_⟩
    rw [TauCeti.Probability.integral_withDensity_ofReal hφ₀_meas hφ₀_nn (g : Ω → ℝ), L2.inner_def]
    simp only [smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
  have hpow_int : ∀ t ∈ Ico 0 T, Integrable (fun x ↦ (u t x) ^ p) ν ∧
      ∫ x, (u t x) ^ p ∂ν = ⟪uPow t, φ₀⟫_ℝ := fun t ht ↦ by
    have hae : (fun x ↦ (u t x) ^ p) =ᵐ[ν] (uPow t : Ω → ℝ) :=
      ((withDensity_absolutelyContinuous _ _).ae_eq (huPow_eq t ht)).symm
    exact ⟨(hl1 (uPow t)).1.congr hae.symm, (integral_congr_ae hae).trans (hl1 (uPow t)).2⟩
  let Aα := realFracPower A hA hA_nn hα
  have hφ₀_α : Aα ⟨φ₀, mem_realFracPower_domain A hA hA_nn hα hφ₀_dom⟩ = (κ₀ ^ α) • φ₀ :=
    realFracPower_eigen A hA hA_nn hα hφ₀_dom hκ₀_nn hκ₀
  let y' : ℝ → ℝ := fun t ↦ ⟪uPow t, φ₀⟫_ℝ - κ₀ ^ α * ⟪u t, φ₀⟫_ℝ
  have hy_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s ↦ ∫ x, (u s : Ω → ℝ) x ∂ν) (y' t) (Ico 0 T) t := by
    intro t ht; obtain ⟨hut, hd⟩ := hu_deriv t ht
    rw [show (fun s ↦ ∫ x, (u s : Ω → ℝ) x ∂ν) = fun s ↦ ⟪φ₀, u s⟫_ℝ from
      funext fun s ↦ (hl1 (u s)).2.trans (real_inner_comm _ _)]
    refine ((innerSL ℝ φ₀).hasFDerivAt.comp_hasDerivWithinAt t hd).congr_deriv ?_
    simp only [innerSL_apply_apply, inner_add_right, inner_neg_right]
    rw [real_inner_comm (uPow t) φ₀,
      real_inner_comm ((realFracPower A hA hA_nn hα) ⟨u t, hut⟩) φ₀,
      (isSelfAdjoint_realFracPower A hA hA_nn hα).isFormalAdjoint ⟨u t, hut⟩
        ⟨φ₀, mem_realFracPower_domain A hA hA_nn hα hφ₀_dom⟩,
      hφ₀_α, real_inner_smul_right]
    dsimp only [y']; ring
  simpa only [(hl1 (u 0)).2] using kaplan_eigenfunction_blowup (μ := ν) hp zero_le_one
    (Real.rpow_nonneg hκ₀_nn α) hT (u := fun t x ↦ (u t : Ω → ℝ) x) (y' := y')
    (fun t ht ↦ (withDensity_absolutelyContinuous _ _).ae_le (hu_nn t ht))
    (fun t _ ↦ (hl1 (u t)).1) (fun t ht ↦ (hpow_int t ht).1)
    (by rwa [(hl1 (u 0)).2]) (by rwa [(hl1 (u 0)).2, one_mul]) hy_deriv
    fun t ht ↦ by rw [one_mul, (hpow_int t ht).2, (hl1 (u t)).2]

/-- **Nonexistence of global nonnegative `Lp ℝ 2 μ` fractional solutions under Kaplan's
criterion**. -/
theorem kaplan_selfAdjoint_pde_no_global {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : Lp ℝ 2 μ)⟫_ℝ)
    {α : ℝ} (hα : α ∈ Ioc 0 1) {φ₀ : Lp ℝ 2 μ} (hφ₀_dom : φ₀ ∈ A.domain)
    {κ₀ : ℝ} (hκ₀_nn : 0 ≤ κ₀) (hκ₀ : A ⟨φ₀, hφ₀_dom⟩ = κ₀ • φ₀)
    (hφ₀_nn : 0 ≤ᵐ[μ] (φ₀ : Ω → ℝ)) (hφ₀_one : ∫ x, (φ₀ : Ω → ℝ) x ∂μ = 1)
    {p : ℝ} (hp : 1 < p) {u uPow : ℝ → Lp ℝ 2 μ}
    (hu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ᵐ[μ] (u t : Ω → ℝ))
    (hu_deriv : ∀ t : ℝ, 0 ≤ t → ∃ hut : u t ∈ (realFracPower A hA hA_nn hα).domain,
      HasDerivWithinAt u (-(realFracPower A hA hA_nn hα) ⟨u t, hut⟩ + uPow t) (Ici 0) t)
    (huPow_eq : ∀ t : ℝ, 0 ≤ t → (uPow t : Ω → ℝ) =ᵐ[μ] fun x ↦ (u t x) ^ p)
    (hy₀ : 0 < ⟪u 0, φ₀⟫_ℝ) (hcrit : κ₀ ^ α < (⟪u 0, φ₀⟫_ℝ) ^ (p - 1)) : False := by
  have hγ_pos : 0 < 1 - κ₀ ^ α * (⟪u 0, φ₀⟫_ℝ) ^ (1 - p) := by
    have hmul : (1 - κ₀ ^ α * (⟪u 0, φ₀⟫_ℝ) ^ (1 - p)) * (⟪u 0, φ₀⟫_ℝ) ^ (p - 1) =
        (⟪u 0, φ₀⟫_ℝ) ^ (p - 1) - κ₀ ^ α := by
      rw [sub_mul, one_mul, mul_assoc, ← Real.rpow_add hy₀,
        show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero, mul_one]
    exact pos_of_mul_pos_left (hmul.symm ▸ sub_pos.mpr hcrit) (Real.rpow_pos_of_pos hy₀ _).le
  let T : ℝ := (⟪u 0, φ₀⟫_ℝ) ^ (1 - p) /
    ((p - 1) * (1 - κ₀ ^ α * (⟪u 0, φ₀⟫_ℝ) ^ (1 - p))) + 1
  have hT : 0 < T := by positivity [Real.rpow_pos_of_pos hy₀ (1 - p), sub_pos.mpr hp, hγ_pos]
  have hle := kaplan_selfAdjoint_pde_blowup A hA hA_nn hα hφ₀_dom hκ₀_nn hκ₀ hφ₀_nn hφ₀_one hp hT
    (fun t ht ↦ hu_nn t ht.1)
    (fun t ht ↦ let ⟨hut, hd⟩ := hu_deriv t ht.1; ⟨hut, hd.mono Ico_subset_Ici_self⟩)
    (fun t ht ↦ huPow_eq t ht.1) hy₀ hcrit
  dsimp only [T] at hle; linarith

/-- **Kaplan blow-up directly for `IsClassicalSemilinearSolution`**: any nonnegative classical
semilinear solution of `∂_t u = -A^α u + F(u)` on `[0, T]` with `F(u t) = (u t) ^ p` a.e.
satisfies Kaplan's finite-time blow-up bound directly from `IsClassicalSemilinearSolution`. -/
theorem kaplan_selfAdjoint_of_isClassicalSemilinearSolution {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (A : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) (hA : IsSelfAdjoint A)
    (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : Lp ℝ 2 μ)⟫_ℝ)
    {α : ℝ} (hα : α ∈ Ioc 0 1) {φ₀ : Lp ℝ 2 μ} (hφ₀_dom : φ₀ ∈ A.domain)
    {κ₀ : ℝ} (hκ₀_nn : 0 ≤ κ₀) (hκ₀ : A ⟨φ₀, hφ₀_dom⟩ = κ₀ • φ₀)
    (hφ₀_nn : 0 ≤ᵐ[μ] (φ₀ : Ω → ℝ)) (hφ₀_one : ∫ x, (φ₀ : Ω → ℝ) x ∂μ = 1)
    {p : ℝ} (hp : 1 < p) {F : Lp ℝ 2 μ → Lp ℝ 2 μ} {u₀ : Lp ℝ 2 μ} {T : ℝ} {u : ℝ → Lp ℝ 2 μ}
    (hu : IsClassicalSemilinearSolution (realFracPower A hA hA_nn hα) F u₀ T u)
    (hu_nn : ∀ t ∈ Ico 0 T, 0 ≤ᵐ[μ] (u t : Ω → ℝ))
    (huPow_eq : ∀ t ∈ Ico 0 T, (F (u t) : Ω → ℝ) =ᵐ[μ] fun x ↦ (u t x) ^ p)
    (hy₀ : 0 < ⟪u 0, φ₀⟫_ℝ) (hcrit : κ₀ ^ α < (⟪u 0, φ₀⟫_ℝ) ^ (p - 1)) :
    T ≤ (⟪u 0, φ₀⟫_ℝ) ^ (1 - p) /
      ((p - 1) * (1 - κ₀ ^ α * (⟪u 0, φ₀⟫_ℝ) ^ (1 - p))) :=
  kaplan_selfAdjoint_pde_blowup A hA hA_nn hα hφ₀_dom hκ₀_nn hκ₀ hφ₀_nn hφ₀_one hp
    (isClassicalSemilinearSolution_iff.mp hu).1
    hu_nn (fun _ ht ↦ ⟨hu.mem_domain (Ico_subset_Icc_self ht),
      (hu.hasDerivWithinAt (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩)
    huPow_eq hy₀ hcrit

end LpBlowUp

/-! ### 4b. Ferreira–de Pablo `L²` PDE time-monotonicity -/

section FerreiraDePabloLp

private def clampPow (M p x : ℝ) : ℝ := (min (max x 0) M) ^ p

private lemma clampPow_eq_rpow {M p x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    clampPow M p x = x ^ p := by
  simp only [clampPow, max_eq_left hx0, min_eq_left hxM]

private lemma clampPow_mono {M p : ℝ} (hp : 0 ≤ p) {x y : ℝ} (hxy : x ≤ y) :
    clampPow M p x ≤ clampPow M p y := by
  dsimp only [clampPow]
  by_cases hM : 0 ≤ M
  · exact Real.rpow_le_rpow (le_min (le_max_right _ _) hM)
      (min_le_min (max_le_max hxy le_rfl) le_rfl) hp
  · have hm : min (max x 0) M = M := min_eq_right (le_trans (not_le.mp hM).le (le_max_right _ _))
    have hn : min (max y 0) M = M := min_eq_right (le_trans (not_le.mp hM).le (le_max_right _ _))
    rw [hm, hn]

private lemma abs_rpow_sub_rpow_le {p M a b : ℝ} (hp : 1 ≤ p)
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    |a ^ p - b ^ p| ≤ p * (max M 0) ^ (p - 1) * |a - b| := by
  let M' : ℝ := max M 0
  have haM' : a ≤ M' := haM.trans (le_max_left _ _)
  have hbM' : b ≤ M' := hbM.trans (le_max_left _ _)
  have hM' : 0 ≤ M' := le_max_right _ _
  suffices hlt : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ M' →
      v ^ p - u ^ p ≤ p * M' ^ (p - 1) * (v - u) by
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [abs_sub_comm (a ^ p) (b ^ p), abs_sub_comm a b,
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha0 hab.le (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hab.le)]
      exact hlt a b ha0 hab hbM'
    · simp
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb0 hba.le (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hba.le)]
      exact hlt b a hb0 hba haM'
  intro u v hu0 huv hvM
  obtain ⟨c, ⟨huc, hcv⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
    (fun x ↦ p * x ^ (p - 1)) huv (Real.continuous_rpow_const (by linarith)).continuousOn
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hu0.trans_lt hx.1).ne')
  have hc0 : 0 ≤ c := hu0.trans huc.le
  have hcp : p * c ^ (p - 1) ≤ p * M' ^ (p - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc0 (hcv.le.trans hvM) (by linarith))
      (by linarith)
  have hslope : v ^ p - u ^ p = (p * c ^ (p - 1)) * (v - u) := by
    rw [eq_div_iff (sub_ne_zero.mpr huv.ne')] at hc
    exact hc.symm
  rw [hslope]
  exact mul_le_mul_of_nonneg_right hcp (sub_nonneg.mpr huv.le)

private lemma abs_max_sub_max_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith), neg_sub]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb]

private lemma abs_min_sub_min_le (a b M : ℝ) : |min a M - min b M| ≤ |a - b| := by
  rcases le_total a M with ha | ha <;> rcases le_total b M with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (sub_nonpos.mpr ha), neg_sub,
      abs_of_nonpos (by linarith), neg_sub]; linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma clampPow_lipschitz {M p : ℝ} (hM : 0 ≤ M) (hp : 1 ≤ p) (x y : ℝ) :
    |clampPow M p x - clampPow M p y| ≤ p * M ^ (p - 1) * |x - y| := by
  have h1 := abs_rpow_sub_rpow_le hp
    (le_min (le_max_right x 0) hM) (min_le_right _ _)
    (le_min (le_max_right y 0) hM) (min_le_right _ _)
  rw [max_eq_left hM] at h1
  have h2 : |min (max x 0) M - min (max y 0) M| ≤ |x - y| :=
    (abs_min_sub_min_le (max x 0) (max y 0) M).trans (abs_max_sub_max_le x y)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) (Real.rpow_nonneg hM _)))

private lemma clampPow_zero {M p : ℝ} (hM : 0 ≤ M) (hp : 1 ≤ p) : clampPow M p 0 = 0 := by
  dsimp only [clampPow]
  rw [max_self, min_eq_left hM, Real.zero_rpow (by linarith)]

private lemma continuous_clampPow {M p : ℝ} (hp : 1 ≤ p) : Continuous (clampPow M p) :=
  (Real.continuous_rpow_const (by linarith)).comp
    ((continuous_id.max continuous_const).min continuous_const)

private def clampPowLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M p : ℝ) (hM : 0 ≤ M) (hp : 1 ≤ p) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  MemLp.toLp (fun x ↦ clampPow M p (u x))
    (((Lp.memLp u).norm.const_mul (p * M ^ (p - 1))).mono'
      ((continuous_clampPow hp).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (Eventually.of_forall fun x ↦ by
        have h0 := clampPow_lipschitz hM hp (u x) 0
        rw [clampPow_zero hM hp, sub_zero, sub_zero] at h0
        simpa only [Real.norm_eq_abs] using h0))

private lemma clampPowLp_coeFn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M p : ℝ) (hM : 0 ≤ M) (hp : 1 ≤ p) (u : Lp ℝ 2 μ) :
    (clampPowLp M p hM hp u : Ω → ℝ) =ᵐ[μ] fun x ↦ clampPow M p (u x) :=
  MemLp.coeFn_toLp _

private lemma clampPowLp_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M p : ℝ) (hM : 0 ≤ M) (hp : 1 ≤ p) {u v : Lp ℝ 2 μ}
    (huv : (u : Ω → ℝ) ≤ᵐ[μ] v) :
    (clampPowLp M p hM hp u : Ω → ℝ) ≤ᵐ[μ] clampPowLp M p hM hp v := by
  filter_upwards [clampPowLp_coeFn M p hM hp u, clampPowLp_coeFn M p hM hp v, huv]
    with x hu hv hle
  rw [hu, hv]
  exact clampPow_mono (by linarith) hle

private lemma clampPowLp_lipschitz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M p : ℝ) (hM : 0 ≤ M) (hp : 1 ≤ p) (u v : Lp ℝ 2 μ) :
    ‖clampPowLp M p hM hp u - clampPowLp M p hM hp v‖ ≤ (p * M ^ (p - 1)) * ‖u - v‖ := by
  let L : ℝ := p * M ^ (p - 1)
  have hL : 0 ≤ L := mul_nonneg (by linarith) (Real.rpow_nonneg hM _)
  have hL_norm : ‖L • (u - v)‖ = L * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
  change ‖clampPowLp M p hM hp u - clampPowLp M p hM hp v‖ ≤ L * ‖u - v‖
  rw [← hL_norm, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [Lp.coeFn_sub (clampPowLp M p hM hp u) (clampPowLp M p hM hp v),
    Lp.coeFn_smul L (u - v), Lp.coeFn_sub u v,
    clampPowLp_coeFn M p hM hp u, clampPowLp_coeFn M p hM hp v] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h4, h5, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL]
  exact clampPow_lipschitz hM hp (u x) (v x)

private lemma clampPowLp_eq_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M p : ℝ} (hM : 0 ≤ M) (hp : 1 ≤ p) {u Fu : Lp ℝ 2 μ}
    (hu0 : 0 ≤ᵐ[μ] (u : Ω → ℝ)) (huM : ∀ᵐ x ∂μ, (u : Ω → ℝ) x ≤ M)
    (hFu : (Fu : Ω → ℝ) =ᵐ[μ] fun x ↦ (u x) ^ p) :
    clampPowLp M p hM hp u = Fu := by
  refine Lp.ext ?_
  filter_upwards [clampPowLp_coeFn M p hM hp u, hu0, huM, hFu] with x h1 h2 h3 h4
  change (clampPowLp M p hM hp u : Ω → ℝ) x = (Fu : Ω → ℝ) x
  rw [h1, clampPow_eq_rpow h2 h3, h4]

private def nnConeLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ConvexCone ℝ (Lp ℝ 2 μ) where
  carrier := {f : Lp ℝ 2 μ | 0 ≤ᵐ[μ] f}
  smul_mem' c hc f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f] with x hfx hsmul
    change 0 ≤ (c • f) x; rw [hsmul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc.le hfx
  add_mem' f hf g hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hfx hgx hadd
    change 0 ≤ (f + g) x; rw [hadd, Pi.add_apply]; exact add_nonneg hfx hgx

private lemma nnConeLp_isClosed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    IsClosed (nnConeLp μ : Set (Lp ℝ 2 μ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f u hf hu
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, 0 ≤ f (ns k) x := ae_all_iff.mpr fun k ↦ hf (ns k)
  filter_upwards [hns, hall] with x hx hnn
  exact ge_of_tendsto' hx hnn

private lemma setIntegral_Ioc_mem_nnConeLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : ℝ → Lp ℝ 2 μ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hfK : ∀ s ∈ Icc a b, 0 ≤ᵐ[μ] (f s : Ω → ℝ)) :
    0 ≤ᵐ[μ] ((∫ s in Ioc a b, f s : Lp ℝ 2 μ) : Ω → ℝ) := by
  change (∫ s in Ioc a b, f s) ∈ nnConeLp μ
  by_contra hnot
  obtain ⟨φ, u, hφK, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (nnConeLp μ).convex (nnConeLp_isClosed μ) hnot
  have h0_mem : (0 : Lp ℝ 2 μ) ∈ (nnConeLp μ : Set (Lp ℝ 2 μ)) := by
    change 0 ≤ᵐ[μ] ((0 : Lp ℝ 2 μ) : Ω → ℝ)
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ h ↦ h.ge
  have hu_pos : 0 < u := by
    simpa only [map_zero] using hφK 0
      (ConvexCone.Pointed.of_nonempty_of_isClosed ⟨0, h0_mem⟩ (nnConeLp_isClosed μ))
  have hφ_nonpos : ∀ z ∈ nnConeLp μ, φ z ≤ 0 := fun z hz ↦ by
    by_contra hpos; push Not at hpos
    have hcz := hφK (((|u| + 1) / φ z) • z)
      ((nnConeLp μ).smul_mem (div_pos (by positivity) hpos) hz)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hcz; linarith [le_abs_self u]
  have hf_int : IntegrableOn f (Ioc a b) volume :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hae : ∀ᵐ s ∂volume.restrict (Ioc a b), φ (f s) ≤ (0 : ℝ → ℝ) s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      hφ_nonpos (f s) (hfK s (Ioc_subset_Icc_self hs))
  have hint_le : (∫ s in Ioc a b, φ (f s)) ≤ 0 :=
    (integral_mono_ae (φ.integrable_comp hf_int.integrable) (integrable_zero ℝ ℝ _) hae).trans_eq
      (by simp only [Pi.zero_apply, integral_zero])
  have hcomm : φ (∫ s in Ioc a b, f s) = ∫ s in Ioc a b, φ (f s) :=
    (φ.integral_comp_comm hf_int.integrable).symm
  linarith

private lemma ae_le_of_add_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Lp ℝ 2 μ} (h : 0 ≤ᵐ[μ] ((g - f : Lp ℝ 2 μ) : Ω → ℝ)) :
    (f : Ω → ℝ) ≤ᵐ[μ] g := by
  filter_upwards [h, Lp.coeFn_sub g f] with x hx hsub
  change 0 ≤ (g - f) x at hx
  rw [hsub, Pi.sub_apply, sub_nonneg] at hx
  exact hx

private lemma sub_mem_nnConeLp_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Lp ℝ 2 μ} (h : (f : Ω → ℝ) ≤ᵐ[μ] g) :
    0 ≤ᵐ[μ] ((g - f : Lp ℝ 2 μ) : Ω → ℝ) := by
  filter_upwards [h, Lp.coeFn_sub g f] with x hx hsub
  change 0 ≤ (g - f) x
  rw [hsub, Pi.sub_apply, sub_nonneg]
  exact hx

private lemma lp_subsolution_le_mild_of_clampPow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : Lp ℝ 2 μ)⟫_ℝ)
    (hS_cone : ∀ τ : ℝ, 0 ≤ τ → ∀ f : Lp ℝ 2 μ, 0 ≤ᵐ[μ] f →
      0 ≤ᵐ[μ] (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator
        τ f)
    {M p τ : ℝ} (hM : 0 ≤ M) (hp : 1 ≤ p) (hτ : 0 ≤ τ)
    {w₁ w₂ : ℝ → Lp ℝ 2 μ}
    (hw₁_cont : ContinuousOn w₁ (Icc 0 τ)) (hw₂_cont : ContinuousOn w₂ (Icc 0 τ))
    (hw₀ : (w₁ 0 : Ω → ℝ) ≤ᵐ[μ] w₂ 0)
    (hw₁_sub : ∀ s ∈ Icc 0 τ, (w₁ s : Ω → ℝ) ≤ᵐ[μ]
      (((realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator s (w₁ 0) +
        ∫ r in (0 : ℝ)..s,
          (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator (s - r)
            (clampPowLp M p hM hp (w₁ r)) : Lp ℝ 2 μ) : Ω → ℝ))
    (hw₂_eq : ∀ s ∈ Icc 0 τ,
      w₂ s = (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator s
        (w₂ 0) +
        ∫ r in (0 : ℝ)..s,
          (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator (s - r)
            (clampPowLp M p hM hp (w₂ r))) :
    ∀ s ∈ Icc 0 τ, (w₁ s : Ω → ℝ) ≤ᵐ[μ] w₂ s := by
  let S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  let L : ℝ := p * M ^ (p - 1)
  have hL : 0 ≤ L := mul_nonneg (by linarith) (Real.rpow_nonneg hM _)
  have hS_norm : ∀ r : ℝ, 0 ≤ r → ‖S.realOperator r‖ ≤ 1 := fun r _ ↦ by
    rw [S.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    exact (realSelfAdjointSemigroup B hB hB_nn).contracting _
  have hS_mono : ∀ r : ℝ, 0 ≤ r → ∀ f g : Lp ℝ 2 μ, (f : Ω → ℝ) ≤ᵐ[μ] g →
      (S.realOperator r f : Ω → ℝ) ≤ᵐ[μ] S.realOperator r g := fun r hr f g hfg ↦ by
    apply ae_le_of_add_nonneg
    rw [← map_sub]
    exact hS_cone r hr (g - f) (sub_mem_nnConeLp_of_ae_le hfg)
  have hF_lip : LipschitzWith ⟨L, hL⟩ (clampPowLp M p hM hp (μ := μ)) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact clampPowLp_lipschitz M p hM hp u v
  let clamp : ℝ → ℝ := fun s ↦ min (max s 0) τ
  have hclamp_cont : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 τ := fun s ↦
    ⟨le_min (le_max_right s 0) hτ, min_le_right _ _⟩
  have hclamp_eq : ∀ s ∈ Icc 0 τ, clamp s = s := fun s hs ↦ by
    simp only [clamp, max_eq_left hs.1, min_eq_left hs.2]
  let step : (ℝ → Lp ℝ 2 μ) → (ℝ → Lp ℝ 2 μ) := fun g ↦
    S.duhamel (fun r ↦ clampPowLp M p hM hp (g (clamp r))) (w₂ 0)
  let g : ℕ → ℝ → Lp ℝ 2 μ := fun n ↦ step^[n] (fun s ↦ w₁ (clamp s))
  have hg_cont : ∀ n : ℕ, ContinuousOn (g n) (Icc 0 τ) := fun n ↦ by
    induction n with
    | zero => exact hw₁_cont.comp hclamp_cont.continuousOn fun s _ ↦ hclamp_mem s
    | succ n ih =>
      have hc : ContinuousOn (fun r ↦ clampPowLp M p hM hp (g n (clamp r))) (Ici 0) :=
        hF_lip.continuous.comp_continuousOn
          (ih.comp hclamp_cont.continuousOn fun r _ ↦ hclamp_mem r)
      rw [show g (n + 1) = step (g n) from Function.iterate_succ_apply' step n _]
      exact (S.continuousOn_duhamel hc (w₂ 0)).mono Icc_subset_Ici_self
  have hg_ge : ∀ n : ℕ, ∀ s ∈ Icc 0 τ, (w₁ s : Ω → ℝ) ≤ᵐ[μ] g n s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      change (w₁ s : Ω → ℝ) ≤ᵐ[μ] w₁ (clamp s)
      rw [hclamp_eq s hs]
    | succ n ih =>
      intro s hs
      rw [show g (n + 1) = step (g n) from Function.iterate_succ_apply' step n _]
      dsimp only [step]
      rw [S.duhamel_apply]
      have hhom : (S.realOperator s (w₁ 0) : Ω → ℝ) ≤ᵐ[μ] S.realOperator s (w₂ 0) :=
        hS_mono s hs.1 _ _ hw₀
      have hc1 : ContinuousOn (fun r ↦
          S.realOperator (s - r) (clampPowLp M p hM hp (w₁ r))) (Icc 0 s) :=
        S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (hF_lip.continuous.comp_continuousOn (hw₁_cont.mono (Icc_subset_Icc_right hs.2)))
      have hc2 : ContinuousOn (fun r ↦
          S.realOperator (s - r) (clampPowLp M p hM hp (g n (clamp r)))) (Icc 0 s) :=
        S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (hF_lip.continuous.comp_continuousOn
            ((hg_cont n).comp hclamp_cont.continuousOn fun r _ ↦ hclamp_mem r))
      have hint1 : IntegrableOn (fun r ↦
          S.realOperator (s - r) (clampPowLp M p hM hp (w₁ r))) (Ioc 0 s) volume :=
        (hc1.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint2 : IntegrableOn (fun r ↦
          S.realOperator (s - r) (clampPowLp M p hM hp (g n (clamp r)))) (Ioc 0 s) volume :=
        (hc2.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint_diff : 0 ≤ᵐ[μ] ((∫ r in Ioc 0 s,
          (S.realOperator (s - r) (clampPowLp M p hM hp (g n (clamp r))) -
            S.realOperator (s - r) (clampPowLp M p hM hp (w₁ r))) : Lp ℝ 2 μ) : Ω → ℝ) :=
        setIntegral_Ioc_mem_nnConeLp μ (hc2.sub hc1) fun r hr ↦ by
          have hrT : r ∈ Icc 0 τ := ⟨hr.1, hr.2.trans hs.2⟩
          rw [← map_sub, hclamp_eq r hrT]
          exact hS_cone (s - r) (sub_nonneg.mpr hr.2) _
            (sub_mem_nnConeLp_of_ae_le (clampPowLp_mono M p hM hp (ih r hrT)))
      rw [integral_sub hint2 hint1] at hint_diff
      have hconv_le : ((∫ r in (0 : ℝ)..s,
          S.realOperator (s - r) (clampPowLp M p hM hp (w₁ r)) : Lp ℝ 2 μ) : Ω → ℝ) ≤ᵐ[μ]
          ((∫ r in Ioc 0 s,
            S.realOperator (s - r) (clampPowLp M p hM hp (g n (clamp r))) :
              Lp ℝ 2 μ) : Ω → ℝ) := by
        rw [intervalIntegral.integral_of_le hs.1]
        exact ae_le_of_add_nonneg hint_diff
      have hsum_le : ((S.realOperator s (w₁ 0) + ∫ r in (0 : ℝ)..s,
          S.realOperator (s - r) (clampPowLp M p hM hp (w₁ r)) : Lp ℝ 2 μ) : Ω → ℝ) ≤ᵐ[μ]
          ((S.realOperator s (w₂ 0) + ∫ r in Ioc 0 s,
            S.realOperator (s - r) (clampPowLp M p hM hp (g n (clamp r))) :
              Lp ℝ 2 μ) : Ω → ℝ) := by
        filter_upwards [hhom, hconv_le,
          Lp.coeFn_add (S.realOperator s (w₁ 0))
            (∫ r in (0 : ℝ)..s, S.realOperator (s - r) (clampPowLp M p hM hp (w₁ r))),
          Lp.coeFn_add (S.realOperator s (w₂ 0))
            (∫ r in Ioc 0 s, S.realOperator (s - r) (clampPowLp M p hM hp (g n (clamp r))))]
          with x hx1 hx2 hadd1 hadd2
        rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply]
        exact add_le_add hx1 hx2
      exact (hw₁_sub s hs).trans hsum_le
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw₂_cont.sub (hg_cont 0))
  let D : ℝ := max D₀ 0
  have hbound : ∀ n : ℕ, ∀ s ∈ Icc 0 τ,
      ‖w₂ s - g n s‖ ≤ D * (L * s) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (hD₀ s hs).trans (le_max_left _ _)
    | succ n ih =>
      intro s hs
      have hgn1 : g (n + 1) s =
          S.realOperator s (w₂ 0) +
            ∫ r in Ioc 0 s, S.realOperator (s - r) (clampPowLp M p hM hp (g n r)) := by
        rw [show g (n + 1) = step (g n) from Function.iterate_succ_apply' step n _]
        dsimp only [step]; rw [S.duhamel_apply]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          rw [hclamp_eq r ⟨hr.1.le, hr.2.trans hs.2⟩]
      have hcw : ContinuousOn (fun r ↦ clampPowLp M p hM hp (w₂ r)) (Icc 0 τ) :=
        hF_lip.continuous.comp_continuousOn hw₂_cont
      have hcg : ContinuousOn (fun r ↦ clampPowLp M p hM hp (g n r)) (Icc 0 τ) :=
        hF_lip.continuous.comp_continuousOn (hg_cont n)
      have hint_w : IntegrableOn (fun r ↦
          S.realOperator (s - r) (clampPowLp M p hM hp (w₂ r))) (Ioc 0 s) volume :=
        ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (hcw.mono (Icc_subset_Icc_right hs.2))).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint_g : IntegrableOn (fun r ↦
          S.realOperator (s - r) (clampPowLp M p hM hp (g n r))) (Ioc 0 s) volume :=
        ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (hcg.mono (Icc_subset_Icc_right hs.2))).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hdiff : w₂ s - g (n + 1) s = ∫ r in Ioc 0 s,
          S.realOperator (s - r) (clampPowLp M p hM hp (w₂ r) - clampPowLp M p hM hp (g n r)) := by
        rw [hw₂_eq s hs, hgn1, intervalIntegral.integral_of_le hs.1, add_sub_add_left_eq_sub,
          ← integral_sub hint_w hint_g]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ (map_sub _ _ _).symm
      rw [hdiff]
      have hint_l : IntegrableOn (fun r ↦ ‖S.realOperator (s - r)
          (clampPowLp M p hM hp (w₂ r) - clampPowLp M p hM hp (g n r))‖) (Ioc 0 s) volume :=
        (hint_w.sub hint_g).congr_fun (fun _ _ ↦ (map_sub _ _ _).symm) measurableSet_Ioc |>.norm
      have hint_r : IntegrableOn (fun r ↦ (L * D * L ^ n / (n.factorial : ℝ)) * r ^ n)
          (Ioc 0 s) volume :=
        ((continuousOn_const.mul (continuousOn_id.pow n)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hmono : ∫ r in Ioc 0 s, ‖S.realOperator (s - r)
            (clampPowLp M p hM hp (w₂ r) - clampPowLp M p hM hp (g n r))‖ ≤
          ∫ r in Ioc 0 s, (L * D * L ^ n / (n.factorial : ℝ)) * r ^ n := by
        refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun r hr ↦ ?_
        have hrT : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.trans hs.2⟩
        calc ‖S.realOperator (s - r)
              (clampPowLp M p hM hp (w₂ r) - clampPowLp M p hM hp (g n r))‖
            ≤ ‖S.realOperator (s - r)‖ *
                ‖clampPowLp M p hM hp (w₂ r) - clampPowLp M p hM hp (g n r)‖ :=
              (S.realOperator _).le_opNorm _
          _ ≤ 1 * (L * ‖w₂ r - g n r‖) :=
              mul_le_mul (hS_norm (s - r) (sub_nonneg.mpr hr.2))
                (clampPowLp_lipschitz M p hM hp (w₂ r) (g n r)) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (L * (D * (L * r) ^ n / (n.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih r hrT) hL) zero_le_one
          _ = (L * D * L ^ n / (n.factorial : ℝ)) * r ^ n := by rw [one_mul, mul_pow]; ring
      have hpow_int : ∫ r in Ioc 0 s, (L * D * L ^ n / (n.factorial : ℝ)) * r ^ n =
          D * (L * s) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hs.1, integral_pow,
          zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, mul_pow]
        have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hfac_ne, hn1_ne]; ring
      exact (norm_integral_le_integral_norm _).trans (hmono.trans_eq hpow_int)
  intro s hs
  apply ae_le_of_add_nonneg
  have htend : Tendsto (fun n : ℕ ↦ g n s - w₁ s) atTop (𝓝 (w₂ s - w₁ s)) := by
    refine Tendsto.sub ?_ tendsto_const_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0_lim : Tendsto (fun n : ℕ ↦ D * (L * s) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_div_assoc, mul_zero] using
        ((Real.summable_pow_div_factorial (L * s)).tendsto_atTop_zero).const_mul D
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [norm_sub_rev]; exact hbound n s hs) h0_lim
  exact (nnConeLp_isClosed μ).mem_of_tendsto htend
    (Eventually.of_forall fun n ↦ sub_mem_nnConeLp_of_ae_le (hg_ge n s hs))

private lemma isStrongSemilinearSolution_shift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (B : H →ₗ.[ℝ] H) {F : H → H} {u₀ : H} {T a : ℝ} {u : ℝ → H}
    (hu : IsClassicalSemilinearSolution B F u₀ T u) (ha : a ∈ Ico 0 T) :
    IsStrongSemilinearSolution B F (u a) (T - a) (fun s ↦ u (a + s)) := by
  obtain ⟨hT, _, hu_cont, Bu, hBu_cont, hBu⟩ := isClassicalSemilinearSolution_iff.mp hu
  have hTa : 0 < T - a := sub_pos.mpr ha.2
  have hmaps : MapsTo (a + ·) (Icc 0 (T - a)) (Icc 0 T) := fun s hs ↦
    ⟨by linarith [ha.1, hs.1], by linarith [hs.2]⟩
  refine isStrongSemilinearSolution_iff.mpr ⟨hTa, by rw [add_zero],
    hu_cont.comp (continuous_const.add continuous_id).continuousOn hmaps,
    fun s ↦ Bu (a + s),
    (hBu_cont.comp (continuous_const.add continuous_id).continuousOn hmaps).mono
      Ioc_subset_Icc_self, fun s hs ↦ ?_⟩
  have hs' : a + s ∈ Icc 0 T := hmaps (Ioc_subset_Icc_self hs)
  obtain ⟨hdom, hBeq, hd⟩ := hBu (a + s) hs'
  refine ⟨hdom, hBeq, ?_⟩
  have hd_comp := hd.scomp s ((hasDerivWithinAt_id s (Ioc 0 (T - a))).const_add a)
    (fun r hr ↦ hmaps (Ioc_subset_Icc_self hr))
  simpa only [Function.comp_def, one_smul] using hd_comp

private lemma constant_is_subsolution {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : Lp ℝ 2 μ)⟫_ℝ)
    (hS_cone : ∀ τ : ℝ, 0 ≤ τ → ∀ f : Lp ℝ 2 μ, 0 ≤ᵐ[μ] f →
      0 ≤ᵐ[μ] (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator
        τ f)
    {M p : ℝ} (hM : 0 ≤ M) (hp : 1 ≤ p) {z₀ Fz₀ : Lp ℝ 2 μ} (hz₀ : z₀ ∈ B.domain)
    (hFz₀ : Fz₀ = clampPowLp M p hM hp z₀)
    (hinit : 0 ≤ᵐ[μ] ((-B ⟨z₀, hz₀⟩ + Fz₀ : Lp ℝ 2 μ) : Ω → ℝ))
    {s : ℝ} (hs : 0 ≤ s) :
    (z₀ : Ω → ℝ) ≤ᵐ[μ]
      (((realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator s z₀ +
        ∫ r in (0 : ℝ)..s,
          (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator (s - r)
            (clampPowLp M p hM hp z₀) : Lp ℝ 2 μ) : Ω → ℝ) := by
  let S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  rcases hs.eq_or_lt with rfl | hs_pos
  · change (z₀ : Ω → ℝ) ≤ᵐ[μ] ((S.realOperator 0 z₀ + ∫ r in (0 : ℝ)..0,
        S.realOperator (0 - r) (clampPowLp M p hM hp z₀) : Lp ℝ 2 μ) : Ω → ℝ)
    rw [S.realOperator_zero_apply, intervalIntegral.integral_same, add_zero]
  have hgen : S.generator = -B := generator_realSelfAdjointSemigroup B hB hB_nn
  have hdom_z₀ : z₀ ∈ S.domain := by
    rw [← S.generator_domain, hgen, LinearPMap.neg_domain]; exact hz₀
  let φ : ℝ → Lp ℝ 2 μ := fun r ↦ S.realOperator (s - r) z₀
  have hφ_c : ContinuousOn φ (Icc 0 s) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      continuousOn_const
  have hφ_d : ∀ r ∈ Ioo 0 s, HasDerivAt φ (S.realOperator (s - r) (B ⟨z₀, hz₀⟩)) r := by
    intro r hr
    have hd := ((S.realOperator_hasDerivWithinAt_Ici ⟨z₀, hdom_z₀⟩
      (sub_pos.mpr hr.2).le).hasDerivAt (Ici_mem_nhds (sub_pos.mpr hr.2))).comp_const_sub s r
    have hge : S.generator ⟨z₀, S.generator_domain.symm ▸ hdom_z₀⟩ = -B ⟨z₀, hz₀⟩ := by
      have hcongr : ∀ {G₁ G₂ : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ} (h : G₁ = G₂) {x : Lp ℝ 2 μ}
          (hx₁ : x ∈ G₁.domain) (hx₂ : x ∈ G₂.domain), G₁ ⟨x, hx₁⟩ = G₂ ⟨x, hx₂⟩ :=
        fun h _ _ _ ↦ by subst h; rfl
      rw [hcongr hgen (S.generator_domain.symm ▸ hdom_z₀) hz₀, LinearPMap.neg_apply]
    rwa [S.realOperator_generator_map (s := s - r) ⟨z₀, hdom_z₀⟩, hge, map_neg, neg_neg] at hd
  have hcB : ContinuousOn (fun r ↦ S.realOperator (s - r) (B ⟨z₀, hz₀⟩)) (Icc 0 s) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      continuousOn_const
  have hftc :
      ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (B ⟨z₀, hz₀⟩) = z₀ - S.realOperator s z₀ := by
    simpa only [φ, sub_self, sub_zero, S.realOperator_zero_apply] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_pos.le hφ_c hφ_d
        ((uIcc_of_le hs_pos.le ▸ hcB).intervalIntegrable)
  let g₀ : Lp ℝ 2 μ := -B ⟨z₀, hz₀⟩ + Fz₀
  have hBg : B ⟨z₀, hz₀⟩ = Fz₀ - g₀ := by dsimp only [g₀]; abel
  have hcg : ContinuousOn (fun r ↦ S.realOperator (s - r) g₀) (Icc 0 s) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      continuousOn_const
  have hcF : ContinuousOn (fun r ↦ S.realOperator (s - r) Fz₀) (Icc 0 s) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      continuousOn_const
  have hint_g : IntegrableOn (fun r ↦ S.realOperator (s - r) g₀) (Ioc 0 s) volume :=
    (hcg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_F : IntegrableOn (fun r ↦ S.realOperator (s - r) Fz₀) (Ioc 0 s) volume :=
    (hcF.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hdiff_eq : (S.realOperator s z₀ +
      ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (clampPowLp M p hM hp z₀)) - z₀ =
      ∫ r in Ioc 0 s, S.realOperator (s - r) g₀ := by
    rw [← hFz₀, intervalIntegral.integral_of_le hs_pos.le]
    have hsplit : ∫ r in Ioc 0 s, S.realOperator (s - r) (B ⟨z₀, hz₀⟩) =
        (∫ r in Ioc 0 s, S.realOperator (s - r) Fz₀) -
          ∫ r in Ioc 0 s, S.realOperator (s - r) g₀ := by
      rw [← integral_sub hint_F hint_g]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [hBg, map_sub]
    rw [← intervalIntegral.integral_of_le hs_pos.le, hftc] at hsplit
    calc (S.realOperator s z₀ + ∫ r in Ioc 0 s, S.realOperator (s - r) Fz₀) - z₀
        = (∫ r in Ioc 0 s, S.realOperator (s - r) Fz₀) - (z₀ - S.realOperator s z₀) := by abel
      _ = ∫ r in Ioc 0 s, S.realOperator (s - r) g₀ := by rw [hsplit]; abel
  apply ae_le_of_add_nonneg
  rw [hdiff_eq]
  exact setIntegral_Ioc_mem_nnConeLp μ hcg fun r hr ↦
    hS_cone (s - r) (sub_nonneg.mpr hr.2) g₀ hinit

/-- **Ferreira–de Pablo time-monotonicity for nonnegative `Lp ℝ 2 μ` semilinear PDE
solutions**: if `u` is a nonnegative `L∞`-bounded classical solution of `u'(t) = -B u(t) + F(u(t))`
with `F(u(t)) = u(t)^p` a.e. (`1 ≤ p`), `S(τ) = e^{-τ B}` preserves `0 ≤ᵐ[μ] ·`, and
`-B u(t₀) + F(u(t₀)) ≥ 0` a.e. at `t₀ ∈ [0, T]`, then `u(t₁) ≤ u(t₂)` a.e. for all
`t₀ ≤ t₁ ≤ t₂ ≤ T`. -/
theorem ferreira_de_pablo_lp_pde_monotone {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : Lp ℝ 2 μ)⟫_ℝ)
    (hS_cone : ∀ τ : ℝ, 0 ≤ τ → ∀ f : Lp ℝ 2 μ, 0 ≤ᵐ[μ] f →
      0 ≤ᵐ[μ] (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator
        τ f)
    {p : ℝ} (hp : 1 ≤ p) {F : Lp ℝ 2 μ → Lp ℝ 2 μ} {u₀ : Lp ℝ 2 μ} {T : ℝ}
    {u : ℝ → Lp ℝ 2 μ} (hu : IsClassicalSemilinearSolution B F u₀ T u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    (hu_nn : ∀ t ∈ Icc t₀ T, 0 ≤ᵐ[μ] (u t : Ω → ℝ))
    (hu_bdd : ∃ M : ℝ, ∀ t ∈ Icc t₀ T, ∀ᵐ x ∂μ, (u t : Ω → ℝ) x ≤ M)
    (huPow_eq : ∀ t ∈ Icc t₀ T, (F (u t) : Ω → ℝ) =ᵐ[μ] fun x ↦ (u t x) ^ p)
    (hinit : 0 ≤ᵐ[μ] ((-B ⟨u t₀, hu.mem_domain ht₀⟩ + F (u t₀) : Lp ℝ 2 μ) : Ω → ℝ)) :
    ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Icc t₀ T → t₂ ∈ Icc t₀ T → t₁ ≤ t₂ →
      0 ≤ᵐ[μ] ((u t₂ - u t₁ : Lp ℝ 2 μ) : Ω → ℝ) := by
  obtain ⟨M₀, hM₀⟩ := hu_bdd
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hu_le_M : ∀ t ∈ Icc t₀ T, ∀ᵐ x ∂μ, (u t : Ω → ℝ) x ≤ M := fun t ht ↦
    (hM₀ t ht).mono fun _ hx ↦ hx.trans (le_max_left _ _)
  have hclamp_eq : ∀ t ∈ Icc t₀ T, clampPowLp M p hM hp (u t) = F (u t) := fun t ht ↦
    clampPowLp_eq_of_nonneg_le hM hp (hu_nn t ht) (hu_le_M t ht) (huPow_eq t ht)
  have hF_lip : LipschitzWith ⟨p * M ^ (p - 1), mul_nonneg (by linarith) (Real.rpow_nonneg hM _)⟩
      (clampPowLp M p hM hp (μ := μ)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact clampPowLp_lipschitz M p hM hp x y
  have hshift_mild : ∀ {a : ℝ}, a ∈ Ico t₀ T → ∀ s ∈ Icc 0 (T - a),
      u (a + s) =
        (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator s (u a) +
          ∫ r in (0 : ℝ)..s,
            (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator (s - r)
              (clampPowLp M p hM hp (u (a + r))) := by
    intro a ha s hs
    have hu_sh := isStrongSemilinearSolution_shift B hu ⟨ht₀.1.trans ha.1, ha.2⟩
    have hmaps : MapsTo (a + ·) (Icc 0 (T - a)) (Icc t₀ T) := fun r hr ↦
      ⟨by linarith [ha.1, hr.1], by linarith [hr.2]⟩
    have hFu_c : ContinuousOn (fun r ↦ F (u (a + r))) (Icc 0 (T - a)) :=
      (hF_lip.continuous.comp_continuousOn hu_sh.continuousOn).congr fun r hr ↦
        (hclamp_eq (a + r) (hmaps hr)).symm
    have hm := (hu_sh.isSemilinearMildSolutionOn hB hB_nn hFu_c).eq_integral hs
    refine hm.trans (congrArg _ (intervalIntegral.integral_congr fun r hr ↦ ?_))
    rw [uIcc_of_le hs.1] at hr
    rw [hclamp_eq (a + r) (hmaps ⟨hr.1, hr.2.trans hs.2⟩)]
  have hge_t₀ : ∀ t ∈ Icc t₀ T, (u t₀ : Ω → ℝ) ≤ᵐ[μ] u t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_gt
    · exact Eventually.of_forall fun _ ↦ le_rfl
    have ht₀_Ico : t₀ ∈ Ico t₀ T := ⟨le_rfl, ht_gt.trans_le ht.2⟩
    have hT0 : 0 ≤ T - t₀ := sub_nonneg.mpr ht₀.2
    have hw2_c : ContinuousOn (fun s ↦ u (t₀ + s)) (Icc 0 (T - t₀)) :=
      hu.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ ⟨ht₀.1.trans (by linarith [hs.1]), by linarith [hs.2]⟩
    have hcmp := lp_subsolution_le_mild_of_clampPow (w₁ := fun _ ↦ u t₀)
      (w₂ := fun s ↦ u (t₀ + s)) B hB hB_nn hS_cone hM hp hT0
      continuousOn_const hw2_c (by rw [add_zero])
      (fun s hs ↦ constant_is_subsolution B hB hB_nn hS_cone hM hp (hu.mem_domain ht₀)
        (hclamp_eq t₀ ⟨le_rfl, ht₀.2⟩).symm hinit hs.1)
      (fun s hs ↦ by simpa only [add_zero] using hshift_mild ht₀_Ico s hs)
      (t - t₀) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
    simpa only [add_sub_cancel] using hcmp
  intro t₁ t₂ ht₁ ht₂ h12
  apply sub_mem_nnConeLp_of_ae_le
  rcases h12.eq_or_lt with rfl | h12_lt
  · exact Eventually.of_forall fun _ ↦ le_rfl
  rcases ht₁.1.eq_or_lt with rfl | ht₁_gt
  · exact hge_t₀ t₂ ht₂
  let h : ℝ := t₂ - t₁
  have hh_pos : 0 < h := sub_pos.mpr h12_lt
  have h_top : t₀ + h < T := by dsimp only [h]; linarith [ht₁_gt, ht₂.2]
  have hTh : 0 ≤ T - (t₀ + h) := sub_nonneg.mpr h_top.le
  have ht₀_Ico : t₀ ∈ Ico t₀ T := ⟨le_rfl, by linarith [ht₁_gt, h12_lt, ht₂.2]⟩
  have hmaps1 : MapsTo (t₀ + ·) (Icc 0 (T - (t₀ + h))) (Icc 0 T) := fun s hs ↦
    ⟨ht₀.1.trans (by linarith [hs.1]), by linarith [hs.2]⟩
  have hmaps2 : MapsTo ((t₀ + h) + ·) (Icc 0 (T - (t₀ + h))) (Icc 0 T) := fun s hs ↦
    ⟨ht₀.1.trans (by linarith [hs.1]), by linarith [hs.2]⟩
  have hcmp := lp_subsolution_le_mild_of_clampPow (w₁ := fun s ↦ u (t₀ + s))
    (w₂ := fun s ↦ u ((t₀ + h) + s)) B hB hB_nn hS_cone hM hp hTh
    (hu.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmaps1)
    (hu.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmaps2)
    (by simpa only [add_zero] using hge_t₀ (t₀ + h) ⟨by linarith, h_top.le⟩)
    (fun s hs ↦ by rw [hshift_mild ht₀_Ico s ⟨hs.1, by linarith [hs.2]⟩, add_zero])
    (fun s hs ↦ by simpa only [add_zero] using hshift_mild ⟨by linarith, h_top⟩ s hs)
    (t₁ - t₀) ⟨sub_nonneg.mpr ht₁.1, by dsimp only [h]; linarith [ht₂.2]⟩
  simpa only [h, show t₀ + (t₁ - t₀) = t₁ by ring,
    show t₀ + (t₂ - t₁) + (t₁ - t₀) = t₂ by ring] using hcmp

end FerreiraDePabloLp

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

private def rankOnePMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : H) :
    H →ₗ.[ℝ] H :=
  ((ContinuousLinearMap.smulRight (innerSL ℝ e) ((2 : ℝ) • e) : H →L[ℝ] H) :
    H →ₗ[ℝ] H).toPMap ⊤

private lemma rankOnePMap_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (e : H) : IsSelfAdjoint (rankOnePMap e) := by
  refine LinearPMap.isSelfAdjoint_toPMap_top
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_)
  simp [real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x e, real_inner_comm y e]; ring

private lemma rankOnePMap_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : H) (u : (rankOnePMap e).domain) : 0 ≤ ⟪rankOnePMap e u, (u : H)⟫_ℝ := by
  change 0 ≤ ⟪ContinuousLinearMap.smulRight (innerSL ℝ e) ((2 : ℝ) • e) (u : H), (u : H)⟫_ℝ
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left]
  nlinarith [sq_nonneg ⟪e, (u : H)⟫_ℝ]

/-- Concrete non-vacuity witness for graph-Lipschitz classical well-posedness and Pazy's
Hölder inhomogeneous classical theorem on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_semilinearStrong_wellposedness_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2))
      (hB : IsSelfAdjoint B)
      (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f : ℝ → EuclideanSpace ℝ (Fin 2))
      (u₀ : EuclideanSpace ℝ (Fin 2)) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)),
      u₀ ≠ 0 ∧ F u₀ ≠ 0 ∧ f 1 ≠ 0 ∧ (∃ hu₀ : u₀ ∈ B.domain, B ⟨u₀, hu₀⟩ ≠ 0) ∧
        IsClassicalSemilinearSolution B F u₀ T u ∧ IsStrongSemilinearSolution B F u₀ T u ∧
        IsInhomogeneousClassicalSolutionOn B f u₀ 1
          ((realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.duhamel
            f u₀) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := EuclideanSpace.single 0 1; let e₁ : E2 := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; norm_num)
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; norm_num)
  let T_op : E2 →L[ℝ] E2 := ContinuousLinearMap.smulRight (innerSL ℝ e₁) ((2 : ℝ) • e₁)
  let B : E2 →ₗ.[ℝ] E2 := rankOnePMap e₁
  have hdom : ∀ x : E2, x ∈ B.domain := fun _ ↦ trivial
  have hB : IsSelfAdjoint B := rankOnePMap_isSelfAdjoint e₁
  have hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : E2)⟫_ℝ := rankOnePMap_nonneg e₁
  have hT_bd : ∀ x : E2, ‖T_op x‖ ≤ 2 * ‖x‖ := fun x ↦ by
    rw [show T_op x = (2 * ⟪e₁, x⟫_ℝ) • e₁ by simp [T_op, smul_smul, mul_comm], norm_smul, he₁,
      mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm e₁ x).trans_eq (by rw [he₁, one_mul])) zero_le_two
  let F : E2 → E2 := fun x ↦ ‖x‖ ^ 2 • x
  let F_G : GraphDom B → GraphDom B := fun u ↦ GraphDom.mk (F (u : E2)) (hdom _)
  have hF_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : GraphDom B, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F_G x - F_G y‖ ≤ L * ‖x - y‖ := by
    intro r hr; refine ⟨9 * r ^ 2, by positivity, fun x y hx hy ↦ ?_⟩
    have hcoe : ∀ z : GraphDom B, ‖(z : E2)‖ ≤ ‖z‖ := fun z ↦ le_of_pow_le_pow_left₀ two_ne_zero
      (norm_nonneg _) (by rw [GraphDom.norm_sq_eq]; exact le_add_of_nonneg_right (sq_nonneg _))
    have hx_E := (hcoe x).trans hx; have hy_E := (hcoe y).trans hy
    have hmk : ∀ w : E2, ‖GraphDom.mk w (hdom w)‖ ≤ 3 * ‖w‖ := fun w ↦
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
        rw [GraphDom.norm_sq_eq, ← GraphDom.apply_eq, GraphDom.apply_mk, GraphDom.mk_coe]
        change ‖w‖ ^ 2 + ‖T_op w‖ ^ 2 ≤ (3 * ‖w‖) ^ 2
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hT_bd w) 2, sq_nonneg ‖w‖])
    have hsq : |‖(x : E2)‖ ^ 2 - ‖(y : E2)‖ ^ 2| ≤ 2 * r * ‖(x : E2) - (y : E2)‖ := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)
    have hFE : ‖F (x : E2) - F (y : E2)‖ ≤ 3 * r ^ 2 * ‖(x : E2) - (y : E2)‖ := by
      rw [show F (x : E2) - F (y : E2) = (‖(x : E2)‖ ^ 2 - ‖(y : E2)‖ ^ 2) • (x : E2) +
          ‖(y : E2)‖ ^ 2 • ((x : E2) - (y : E2)) by dsimp only [F]; rw [sub_smul, smul_sub]; abel]
      have hA : ‖(‖(x : E2)‖ ^ 2 - ‖(y : E2)‖ ^ 2) • (x : E2)‖ ≤
          2 * r ^ 2 * ‖(x : E2) - (y : E2)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hsq hx_E (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hB' : ‖‖(y : E2)‖ ^ 2 • ((x : E2) - (y : E2))‖ ≤
          r ^ 2 * ‖(x : E2) - (y : E2)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_sq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy_E 2) (norm_nonneg _)
      exact (norm_add_le _ _).trans ((add_le_add hA hB').trans_eq (by ring))
    calc ‖F_G x - F_G y‖ = ‖GraphDom.mk (F (x : E2) - F (y : E2)) (hdom _)‖ :=
          congrArg norm (GraphDom.ext (by
            dsimp only [F_G]; rw [GraphDom.coe_sub, GraphDom.mk_coe, GraphDom.mk_coe,
              GraphDom.mk_coe]))
      _ ≤ 3 * ‖F (x : E2) - F (y : E2)‖ := hmk _
      _ ≤ 3 * (3 * r ^ 2 * ‖(x : E2) - (y : E2)‖) := by gcongr
      _ ≤ (9 * r ^ 2) * ‖x - y‖ := by
          rw [← mul_assoc, ← GraphDom.coe_sub x y]
          exact (mul_le_mul_of_nonneg_left (hcoe (x - y)) (by positivity)).trans_eq (by ring)
  obtain ⟨T, _, u, hu_cl⟩ := exists_classical_semilinear_of_graphDom_lipschitz B hB hB_nn
    (F_G := F_G) (fun _ ↦ GraphDom.mk_coe _ _) hF_lip (u₀ := e₁) (hdom e₁)
  let f : ℝ → E2 := fun t ↦ Real.sqrt t • e₀
  have hpazy := duhamel_isClassical_of_holder B hB hB_nn (u₀ := e₁) (hdom e₁) (T := 1) (ν := 1 / 2)
    (C_f := 1) zero_lt_one ⟨by norm_num, by norm_num⟩ zero_le_one fun s _ t _ ↦ by
      rw [one_mul, ← Real.sqrt_eq_rpow]
      change ‖Real.sqrt t • e₀ - Real.sqrt s • e₀‖ ≤ Real.sqrt |t - s|
      rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
      exact Real.abs_sqrt_sub_sqrt_le t s
  have hBe₁ : B ⟨e₁, hdom e₁⟩ ≠ 0 := by
    have h1 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    change T_op e₁ ≠ 0
    simp only [T_op, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h1, one_smul]
    exact smul_ne_zero two_ne_zero he₁_ne
  exact ⟨B, hB, hB_nn, F, f, e₁, T, u, he₁_ne, by simp [F, he₁, he₁_ne],
    by simp [f, he₀_ne], ⟨trivial, hBe₁⟩, hu_cl, hu_cl.isStrong, hpazy⟩

private def equivConjSemigroup {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : H ≃L[ℝ] V)
    (S : StronglyContinuousSemigroup H) : StronglyContinuousSemigroup V where
  toFun t := e.toContinuousLinearMap.comp ((S t).comp e.symm.toContinuousLinearMap)
  map_zero' := ContinuousLinearMap.ext fun v ↦ by
    change e (S 0 (e.symm v)) = v
    rw [S.map_zero_apply, e.apply_symm_apply]
  map_add' s t := ContinuousLinearMap.ext fun v ↦ by
    change e (S (s + t) (e.symm v)) = e (S s (e.symm (e (S t (e.symm v)))))
    rw [e.symm_apply_apply, S.map_add_apply]
  continuousAt_zero' v := by
    rw [ContinuousAt]
    have h0 : (e.toContinuousLinearMap.comp ((S 0).comp e.symm.toContinuousLinearMap)) v = v := by
      change e (S 0 (e.symm v)) = v
      rw [S.map_zero_apply, e.apply_symm_apply]
    rw [h0]
    change Tendsto (fun t : ℝ≥0 ↦ e (S t (e.symm v))) (𝓝 0) (𝓝 v)
    simpa only [Function.comp_def, S.map_zero_apply, ContinuousLinearEquiv.apply_symm_apply] using
      e.continuous.continuousAt.tendsto.comp (S.continuousAt_zero (e.symm v))

/-- Concrete non-vacuity witness instantiating `exists_strong_semilinear_of_intermediate_space`
and `unique_strong_semilinear_of_intermediate_space` with distinct intermediate normed space
`V = Fin 2 → ℝ` embedded into `H = EuclideanSpace ℝ (Fin 2)` and non-zero `B`, `F_H`, `u₀`. -/
theorem exists_intermediate_space_wellposedness_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2))
      (ι : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (F_H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u₀ : Fin 2 → ℝ) (T : ℝ) (u : ℝ → Fin 2 → ℝ),
      IsSelfAdjoint B ∧ (∀ w : B.domain, 0 ≤ ⟪B w, (w : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ∧
        Function.Injective ι ∧ u₀ ≠ 0 ∧ F_H (ι u₀) ≠ 0 ∧
        (∃ hιu₀ : ι u₀ ∈ B.domain, B ⟨ι u₀, hιu₀⟩ ≠ 0) ∧
        0 < T ∧ ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧
        IsStrongSemilinearSolution B F_H (ι u₀) T (fun t ↦ ι (u t)) ∧
        (∀ v : ℝ → Fin 2 → ℝ, ContinuousOn v (Icc 0 T) →
          IsStrongSemilinearSolution B F_H (ι u₀) T (fun t ↦ ι (v t)) →
            EqOn u v (Icc 0 T)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let ι : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := e.symm.toContinuousLinearMap
  have hι : Function.Injective ι := e.symm.injective
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁ : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; norm_num)
  let T_op : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (innerSL ℝ e₁) ((2 : ℝ) • e₁)
  let B : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2) := rankOnePMap e₁
  have hdom : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ B.domain := fun _ ↦ trivial
  have hB : IsSelfAdjoint B := rankOnePMap_isSelfAdjoint e₁
  have hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ :=
    rankOnePMap_nonneg e₁
  have hT_bd : ∀ x : EuclideanSpace ℝ (Fin 2), ‖T_op x‖ ≤ 2 * ‖x‖ := fun x ↦ by
    rw [show T_op x = (2 * ⟪e₁, x⟫_ℝ) • e₁ by simp [T_op, smul_smul, mul_comm], norm_smul, he₁,
      mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm e₁ x).trans_eq (by rw [he₁, one_mul])) zero_le_two
  let S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  let S_V : StronglyContinuousSemigroup (Fin 2 → ℝ) := equivConjSemigroup e S
  have hSV_inter : ∀ (t : ℝ≥0) (v : Fin 2 → ℝ),
      ι (S_V t v) = realSelfAdjointSemigroup B hB hB_nn t (ι v) := fun t v ↦ by
    change e.symm (e (S t (e.symm v))) = realSelfAdjointSemigroup B hB hB_nn t (e.symm v)
    rw [e.symm_apply_apply]
    exact congrArg (· (e.symm v)) (ContractionSemigroup.toStronglyContinuousSemigroup_apply _ _)
  have hS_real : ∀ (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      S.realOperator r y = realSelfAdjointSemigroup B hB hB_nn r.toNNReal y := fun r y ↦ by
    rw [S.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  let liftS : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    fun t ↦ e.toContinuousLinearMap.comp (S.realOperator t)
  have hliftS_inter : ∀ {t : ℝ}, 0 < t → ∀ y : EuclideanSpace ℝ (Fin 2),
      ι (liftS t y) = S.realOperator t y := fun _ y ↦ by
    change e.symm (e (S.realOperator _ y)) = S.realOperator _ y
    rw [e.symm_apply_apply]
  let C_S : ℝ := 2 * (‖e.toContinuousLinearMap‖ + 1)
  have hCS : 0 ≤ C_S := by positivity
  have hS_bd : ∀ (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      ‖realSelfAdjointSemigroup B hB hB_nn r.toNNReal y‖ ≤ ‖y‖ := fun r y ↦
    ((realSelfAdjointSemigroup B hB hB_nn r.toNNReal).le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((realSelfAdjointSemigroup B hB hB_nn).contracting _))
  have hliftS_norm : ∀ {t : ℝ}, 0 < t → ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖liftS t y‖ ≤ C_S * (1 + t ^ (-(1 / 4 : ℝ))) * ‖y‖ := fun {t} ht y ↦ by
    have h1 : ‖liftS t y‖ ≤ ‖e.toContinuousLinearMap‖ * ‖y‖ := by
      change ‖e.toContinuousLinearMap (S.realOperator t y)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖y‖
      refine (e.toContinuousLinearMap.le_opNorm (S.realOperator t y)).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [hS_real]
      exact hS_bd t y
    have h2 : ‖e.toContinuousLinearMap‖ ≤ C_S * (1 + t ^ (-(1 / 4 : ℝ))) := by
      have hpow : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ht.le _
      have he_le : ‖e.toContinuousLinearMap‖ ≤ C_S := by
        dsimp only [C_S]; linarith [norm_nonneg e.toContinuousLinearMap]
      exact he_le.trans (le_mul_of_one_le_right hCS (by linarith))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hliftS_diff : ∀ {t h : ℝ}, 0 < t → 0 ≤ h → ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖liftS (t + h) y - liftS t y‖ ≤ C_S * (1 + t ^ (-(1 / 4 : ℝ) - (1 / 2 : ℝ))) *
        h ^ (1 / 2 : ℝ) * ‖y‖ := fun {t h} ht hh y ↦ by
    have hS_diff : ‖realSelfAdjointSemigroup B hB hB_nn (t + h).toNNReal y -
        realSelfAdjointSemigroup B hB hB_nn t.toNNReal y‖ ≤ 2 * h ^ (1 / 2 : ℝ) * ‖y‖ := by
      rcases le_or_gt h 1 with hh1 | hh1
      · have hlin : ‖realSelfAdjointSemigroup B hB hB_nn (t + h).toNNReal y -
            realSelfAdjointSemigroup B hB hB_nn t.toNNReal y‖ ≤ 2 * h * ‖y‖ := by
          rcases hh.eq_or_lt with rfl | hh_pos
          · simp
          have hd : ∀ r ∈ Icc t (t + h),
              HasDerivWithinAt (fun s ↦ realSelfAdjointSemigroup B hB hB_nn s.toNNReal y)
                (-(applyRealSelfAdjointSemigroup B hB hB_nn r y)) (Icc t (t + h)) r :=
            fun r hr ↦ (hasDerivAt_realSelfAdjointSemigroup_pos B hB hB_nn (ht.trans_le hr.1)
              y).hasDerivWithinAt
          have hbd : ∀ r ∈ Icc t (t + h),
              ‖-(applyRealSelfAdjointSemigroup B hB hB_nn r y)‖ ≤ 2 * ‖y‖ := fun r hr ↦ by
            have hr_pos : 0 < r := ht.trans_le hr.1
            rw [norm_neg, applyRealSelfAdjointSemigroup_of_pos B hB hB_nn hr_pos y]
            change ‖T_op (realSelfAdjointSemigroup B hB hB_nn r.toNNReal y)‖ ≤ 2 * ‖y‖
            exact (hT_bd _).trans (mul_le_mul_of_nonneg_left (hS_bd r y) zero_le_two)
          have hmv := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
            (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
          rw [Real.norm_eq_abs, show (t + h) - t = h by ring, abs_of_nonneg hh] at hmv
          exact hmv.trans_eq (by ring)
        have hh_le_sqrt : h ≤ h ^ (1 / 2 : ℝ) := by
          calc h = h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add_of_nonneg hh (by norm_num) (by norm_num),
                  show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
            _ ≤ 1 * h ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_one hh hh1 (by norm_num))
                  (Real.rpow_nonneg hh _)
            _ = h ^ (1 / 2 : ℝ) := one_mul _
        calc ‖realSelfAdjointSemigroup B hB hB_nn (t + h).toNNReal y -
              realSelfAdjointSemigroup B hB hB_nn t.toNNReal y‖
            ≤ 2 * h * ‖y‖ := hlin
          _ ≤ 2 * h ^ (1 / 2 : ℝ) * ‖y‖ := by gcongr
      · have hbd2 : ‖realSelfAdjointSemigroup B hB hB_nn (t + h).toNNReal y -
            realSelfAdjointSemigroup B hB hB_nn t.toNNReal y‖ ≤ 2 * ‖y‖ :=
          (norm_sub_le _ _).trans ((add_le_add (hS_bd (t + h) y) (hS_bd t y)).trans_eq (by ring))
        have h1_le_sqrt : 1 ≤ h ^ (1 / 2 : ℝ) := Real.one_le_rpow hh1.le (by norm_num)
        exact hbd2.trans (by
          calc 2 * ‖y‖ = 2 * 1 * ‖y‖ := by ring
            _ ≤ 2 * h ^ (1 / 2 : ℝ) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_sqrt zero_le_two)
                  (norm_nonneg _))
    calc ‖liftS (t + h) y - liftS t y‖
        = ‖e.toContinuousLinearMap (S.realOperator (t + h) y - S.realOperator t y)‖ := by
          simp only [liftS, ContinuousLinearMap.comp_apply, map_sub]
      _ = ‖e.toContinuousLinearMap
            (realSelfAdjointSemigroup B hB hB_nn (t + h).toNNReal y -
              realSelfAdjointSemigroup B hB hB_nn t.toNNReal y)‖ := by
          rw [hS_real, hS_real]
      _ ≤ ‖e.toContinuousLinearMap‖ *
            ‖realSelfAdjointSemigroup B hB hB_nn (t + h).toNNReal y -
              realSelfAdjointSemigroup B hB hB_nn t.toNNReal y‖ :=
          e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * (2 * h ^ (1 / 2 : ℝ) * ‖y‖) :=
          mul_le_mul_of_nonneg_left hS_diff (norm_nonneg _)
      _ ≤ C_S * (1 + t ^ (-(1 / 4 : ℝ) - (1 / 2 : ℝ))) * h ^ (1 / 2 : ℝ) * ‖y‖ := by
          have hpow : 0 ≤ t ^ (-(1 / 4 : ℝ) - (1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
          have h2e : 2 * ‖e.toContinuousLinearMap‖ ≤
              C_S * (1 + t ^ (-(1 / 4 : ℝ) - (1 / 2 : ℝ))) :=
            (show 2 * ‖e.toContinuousLinearMap‖ ≤ C_S by
              dsimp only [C_S]; linarith).trans (le_mul_of_one_le_right hCS (by linarith))
          calc ‖e.toContinuousLinearMap‖ * (2 * h ^ (1 / 2 : ℝ) * ‖y‖)
              = (2 * ‖e.toContinuousLinearMap‖) * h ^ (1 / 2 : ℝ) * ‖y‖ := by ring
            _ ≤ C_S * (1 + t ^ (-(1 / 4 : ℝ) - (1 / 2 : ℝ))) * h ^ (1 / 2 : ℝ) * ‖y‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2e (Real.rpow_nonneg hh _)) (norm_nonneg _)
  let F_H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ ‖x‖ ^ 2 • x
  let F_V : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun v ↦ F_H (ι v)
  have hF_lip : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : Fin 2 → ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F_V x - F_V y‖ ≤ L * ‖x - y‖ := fun r hr ↦ by
    let R : ℝ := ‖ι‖ * r
    refine ⟨3 * R ^ 2 * ‖ι‖, by positivity, fun x y hx hy ↦ ?_⟩
    have hx_E : ‖ι x‖ ≤ R := (ι.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    have hy_E : ‖ι y‖ ≤ R := (ι.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    have hsq : |‖ι x‖ ^ 2 - ‖ι y‖ ^ 2| ≤ 2 * R * ‖ι x - ι y‖ := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _)
        (mul_nonneg zero_le_two (mul_nonneg (norm_nonneg ι) hr))
    have hFE : ‖F_H (ι x) - F_H (ι y)‖ ≤ 3 * R ^ 2 * ‖ι x - ι y‖ := by
      rw [show F_H (ι x) - F_H (ι y) = (‖ι x‖ ^ 2 - ‖ι y‖ ^ 2) • ι x +
          ‖ι y‖ ^ 2 • (ι x - ι y) by dsimp only [F_H]; rw [sub_smul, smul_sub]; abel]
      have hA : ‖(‖ι x‖ ^ 2 - ‖ι y‖ ^ 2) • ι x‖ ≤ 2 * R ^ 2 * ‖ι x - ι y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hsq hx_E (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hB' : ‖‖ι y‖ ^ 2 • (ι x - ι y)‖ ≤ R ^ 2 * ‖ι x - ι y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_sq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy_E 2) (norm_nonneg _)
      exact (norm_add_le _ _).trans ((add_le_add hA hB').trans_eq (by ring))
    calc ‖F_V x - F_V y‖ ≤ 3 * R ^ 2 * ‖ι (x - y)‖ := by simpa only [F_V, map_sub] using hFE
      _ ≤ 3 * R ^ 2 * (‖ι‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (ι.le_opNorm _) (by positivity)
      _ = 3 * R ^ 2 * ‖ι‖ * ‖x - y‖ := by ring
  let u₀ : Fin 2 → ℝ := e e₁
  have hιu₀ : ι u₀ = e₁ := e.symm_apply_apply e₁
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ he₁_ne (by rw [← hιu₀, h, map_zero])
  have hFu₀_ne : F_H (ι u₀) ≠ 0 := by simp [F_H, hιu₀, he₁, he₁_ne]
  have hBe₁ : B ⟨ι u₀, hdom _⟩ ≠ 0 := by
    have h1 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    change T_op (ι u₀) ≠ 0
    simp only [hιu₀, T_op, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h1, one_smul]
    exact smul_ne_zero two_ne_zero he₁_ne
  obtain ⟨T, hT_pos, u, hu_cont, hu0, hu_sol⟩ :=
    exists_strong_semilinear_of_intermediate_space B hB hB_nn ι hι S_V hSV_inter liftS hliftS_inter
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 4 : ℝ) + 1 / 2 < 1) hCS hliftS_norm hliftS_diff (F_H := F_H)
      (F_V := F_V) (fun _ ↦ rfl) hF_lip u₀
  have huniq : ∀ v : ℝ → Fin 2 → ℝ, ContinuousOn v (Icc 0 T) →
      IsStrongSemilinearSolution B F_H (ι u₀) T (fun t ↦ ι (v t)) → EqOn u v (Icc 0 T) :=
    fun v hv_c hv_sol ↦
      unique_strong_semilinear_of_intermediate_space B hB hB_nn ι hι S_V hSV_inter liftS
        hliftS_inter (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) hCS
        hliftS_norm (F_H := F_H) (F_V := F_V) (fun _ ↦ rfl) hF_lip hT_pos hu_cont hv_c hu_sol
        hv_sol
  refine ⟨B, ι, F_H, u₀, T, u, hB, hB_nn, hι, hu₀_ne, hFu₀_ne, ⟨trivial, hBe₁⟩,
    hT_pos, hu_cont, hu0, hu_sol, huniq⟩

/-- Concrete simultaneous non-vacuity witness on `Lp ℝ 2 (Measure.count : Measure (Fin 2))`
satisfying all hypotheses of `levine_pde_blowup` and `kaplan_selfAdjoint_pde_blowup`. -/
theorem exists_semilinearStrong_blowup_witness :
    ∃ (A : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →ₗ.[ℝ]
        Lp ℝ 2 (Measure.count : Measure (Fin 2)))
      (hA : IsSelfAdjoint A)
      (hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : Lp ℝ 2 (Measure.count : Measure (Fin 2)))⟫_ℝ)
      (φ₀ : Lp ℝ 2 (Measure.count : Measure (Fin 2)))
      (u uPow : ℝ → Lp ℝ 2 (Measure.count : Measure (Fin 2))),
      (∃ hφ₀ : φ₀ ∈ A.domain, A ⟨φ₀, hφ₀⟩ = (0 : ℝ) • φ₀) ∧
      (0 ≤ᵐ[(Measure.count : Measure (Fin 2))] (φ₀ : Fin 2 → ℝ)) ∧
      (∫ x, (φ₀ : Fin 2 → ℝ) x ∂(Measure.count : Measure (Fin 2)) = 1) ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 4), 0 ≤ᵐ[(Measure.count : Measure (Fin 2))] (u t : Fin 2 → ℝ)) ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 4),
        ∃ hut : u t ∈ (realFracPower A hA hA_nn (α := 1 / 2) ⟨by norm_num, by norm_num⟩).domain,
          HasDerivWithinAt u
            (-(realFracPower A hA hA_nn (α := 1 / 2) ⟨by norm_num, by norm_num⟩) ⟨u t, hut⟩ +
              uPow t) (Ico 0 (1 / 4)) t) ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 4),
        (uPow t : Fin 2 → ℝ) =ᵐ[(Measure.count : Measure (Fin 2))] fun x ↦ (u t x) ^ (2 : ℝ)) ∧
      (∃ (hu_dom : ∀ t ∈ Icc (0 : ℝ) (1 / 4), u t ∈ A.domain),
        (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 4)),
          (0 : Lp ℝ 2 (Measure.count : Measure (Fin 2))) = A ⟨u t, hu_dom t ht⟩) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 4), HasDerivWithinAt u (-0 + uPow t) (Icc 0 (1 / 4)) t) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 4),
          (uPow t : Fin 2 → ℝ) =ᵐ[(Measure.count : Measure (Fin 2))] fun x ↦ (u t x) ^ (2 : ℕ)) ∧
        (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) (1 / 4),
          ∀ᵐ x ∂(Measure.count : Measure (Fin 2)), |(u t : Fin 2 → ℝ) x| ≤ M) ∧
        (1 / 2 : ℝ) * ⟪A ⟨u 0, hu_dom 0 (by norm_num)⟩, u 0⟫_ℝ -
          ((2 : ℝ) + 1)⁻¹ *
            ∫ x, (u 0 x) ^ (2 + 1 : ℕ) ∂(Measure.count : Measure (Fin 2)) = -(8 / 3 : ℝ) ∧
        (1 / 2 : ℝ) * ⟪A ⟨u 0, hu_dom 0 (by norm_num)⟩, u 0⟫_ℝ -
          ((2 : ℝ) + 1)⁻¹ *
            ∫ x, (u 0 x) ^ (2 + 1 : ℕ) ∂(Measure.count : Measure (Fin 2)) < 0) ∧
      0 < ⟪u 0, φ₀⟫_ℝ ∧
        (0 : ℝ) ^ (1 / 2 : ℝ) < (⟪u 0, φ₀⟫_ℝ) ^ ((2 : ℝ) - 1) ∧
        (1 / 4 : ℝ) ≤ (⟪u 0, φ₀⟫_ℝ) ^ (1 - (2 : ℝ)) /
          (((2 : ℝ) - 1) * (1 - (0 : ℝ) ^ (1 / 2 : ℝ) * (⟪u 0, φ₀⟫_ℝ) ^ (1 - (2 : ℝ)))) := by
  let μ : Measure (Fin 2) := Measure.count; let H := Lp ℝ 2 μ
  let φ₀ : H := indicatorConstLp 2 (MeasurableSet.singleton (0 : Fin 2)) (by simp) 1
  let e₁ : H := indicatorConstLp 2 (MeasurableSet.singleton (1 : Fin 2)) (by simp) 1
  have he₁φ₀ : ⟪e₁, φ₀⟫_ℝ = 0 := by
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (MeasurableSet.singleton 1)
      (MeasurableSet.singleton 0),
      show ({1} ∩ {0} : Set (Fin 2)) = ∅ by ext i; fin_cases i <;> simp]
    simp
  have hφ₀_norm : ⟪φ₀, φ₀⟫_ℝ = 1 := by
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (MeasurableSet.singleton 0)
      (MeasurableSet.singleton 0), inter_self]; simp [μ, Measure.real_def]
  let A : H →ₗ.[ℝ] H := rankOnePMap e₁
  have hA : IsSelfAdjoint A := rankOnePMap_isSelfAdjoint e₁
  have hA_nn : ∀ u : A.domain, 0 ≤ ⟪A u, (u : H)⟫_ℝ := rankOnePMap_nonneg e₁
  have hAφ : ContinuousLinearMap.smulRight (innerSL ℝ e₁) ((2 : ℝ) • e₁) φ₀ = 0 := by
    simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he₁φ₀]
  have hAφ₀ : A ⟨φ₀, trivial⟩ = (0 : ℝ) • φ₀ := (zero_smul ℝ φ₀).symm ▸ hAφ
  let u : ℝ → H := fun t ↦ (1 / 2 - t)⁻¹ • φ₀
  let uPow : ℝ → H := fun t ↦ ((1 / 2 - t)⁻¹ ^ 2) • φ₀
  have hAut : ∀ t : ℝ, A ⟨u t, trivial⟩ = (0 : ℝ) • u t := fun t ↦ by
    rw [zero_smul]; change ContinuousLinearMap.smulRight (innerSL ℝ e₁) ((2 : ℝ) • e₁) (u t) = 0
    rw [map_smul, hAφ, smul_zero]
  have hφ₀_ae : (φ₀ : Fin 2 → ℝ) =ᵐ[μ] ({0} : Set (Fin 2)).indicator 1 := indicatorConstLp_coeFn
  have hu_ae : ∀ c : ℝ, ((c • φ₀ : H) : Fin 2 → ℝ) =ᵐ[μ]
      fun x ↦ c * ({0} : Set (Fin 2)).indicator 1 x := fun c ↦ by
    filter_upwards [Lp.coeFn_smul c φ₀, hφ₀_ae] with x hx hφ
    rw [hx, Pi.smul_apply, smul_eq_mul, hφ]
  have hφ₀_nn : 0 ≤ᵐ[μ] (φ₀ : Fin 2 → ℝ) :=
    hφ₀_ae.mono fun x hx ↦ by rw [hx]; by_cases h : x = 0 <;> simp [h]
  have hφ₀_one : ∫ x, (φ₀ : Fin 2 → ℝ) x ∂μ = 1 := by
    rw [integral_congr_ae hφ₀_ae, integral_indicator_one (MeasurableSet.singleton 0)]
    simp [μ, Measure.real_def]
  have hu_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 4), HasDerivAt u (uPow t) t := fun t ht ↦ by
    have hne : (1 / 2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    exact ((((hasDerivAt_id t).const_sub (1 / 2 : ℝ)).inv hne).congr_deriv
      (by simp only [id_eq]; field_simp [hne])).smul_const φ₀
  have hu_in : ⟪u 0, φ₀⟫_ℝ = 2 := by
    dsimp only [u]; rw [sub_zero, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, real_inner_smul_left,
      hφ₀_norm, mul_one]
  have hE0 : (1 / 2 : ℝ) * ⟪A ⟨u 0, trivial⟩, u 0⟫_ℝ -
      ((2 : ℝ) + 1)⁻¹ * ∫ x, (u 0 x) ^ (2 + 1 : ℕ) ∂μ = -(8 / 3 : ℝ) := by
    have hA0 : A ⟨u 0, trivial⟩ = 0 := by rw [hAut 0, zero_smul]
    have hae3 : (fun x ↦ (u 0 x) ^ (2 + 1 : ℕ)) =ᵐ[μ]
        fun x ↦ (8 : ℝ) * ({0} : Set (Fin 2)).indicator 1 x :=
      (hu_ae ((1 / 2 - (0 : ℝ))⁻¹)).mono fun x hx ↦ by
        dsimp only [u]; rw [hx]; by_cases h : x = 0 <;> simp [h]; norm_num
    rw [hA0, inner_zero_left, mul_zero, zero_sub, integral_congr_ae hae3, integral_const_mul,
      integral_indicator_one (MeasurableSet.singleton 0)]; simp [μ, Measure.real_def]; norm_num
  have hα : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨A, hA, hA_nn, φ₀, u, uPow, ⟨trivial, hAφ₀⟩, hφ₀_nn, hφ₀_one,
    fun t ht ↦ (hu_ae ((1 / 2 - t)⁻¹)).mono fun x hx ↦ by
      dsimp only [u]; rw [hx]; exact mul_nonneg (inv_nonneg.mpr (by linarith [ht.2]))
        (by by_cases h : x = 0 <;> simp [h]),
    fun t ht ↦ ⟨mem_realFracPower_domain A hA hA_nn hα trivial, by
      rw [realFracPower_eigen A hA hA_nn hα trivial le_rfl (hAut t),
        Real.zero_rpow (by norm_num), zero_smul, neg_zero, zero_add]
      exact (hu_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt⟩,
    fun t _ ↦ ((hu_ae ((1 / 2 - t)⁻¹ ^ 2)).and (hu_ae ((1 / 2 - t)⁻¹))).mono fun x ⟨hp, hu⟩ ↦ by
      dsimp only [u, uPow]; rw [hp, hu]; by_cases h : x = 0 <;> simp [h],
    ⟨fun _ _ ↦ trivial, fun t _ ↦ (hAut t).trans (zero_smul ℝ _) |>.symm,
      fun t ht ↦ by rw [neg_zero, zero_add]; exact (hu_deriv t ht).hasDerivWithinAt,
      fun t _ ↦ ((hu_ae ((1 / 2 - t)⁻¹ ^ 2)).and (hu_ae ((1 / 2 - t)⁻¹))).mono
        fun x ⟨hp, hu⟩ ↦ by dsimp only [u, uPow]; rw [hp, hu]; by_cases h : x = 0 <;> simp [h],
      ⟨4, fun t ht ↦ (hu_ae ((1 / 2 - t)⁻¹)).mono fun x hx ↦ by
        dsimp only [u]; rw [hx, abs_mul, abs_of_pos (inv_pos.mpr (by linarith [ht.2]))]
        have hinv : (1 / 2 - t)⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ (by linarith [ht.2]) (by norm_num)]; linarith [ht.2]
        exact (mul_le_mul hinv (by by_cases h : x = 0 <;> simp [h] :
          |({0} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) x| ≤ 1) (abs_nonneg _)
          (by norm_num)).trans_eq (mul_one 4)⟩, hE0, by rw [hE0]; norm_num⟩,
    by rw [hu_in]; norm_num, by rw [hu_in]; norm_num, by rw [hu_in]; norm_num⟩

end Witnesses

end FractionalEvolution
end
end
