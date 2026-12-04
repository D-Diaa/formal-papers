/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Flatness
public import PaperLib.Analysis.Calculus.MalgrangeDivision.FourierCutoffs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Calculus.MalgrangeDivision.BorelFlat
import PaperLib.Analysis.Calculus.MalgrangeDivision.FlatShell
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Flat Weierstrass–Malgrange Division

This module proves the flat Weierstrass–Malgrange division theorem for smooth germs
`f : ℝ × E → ℝ` flat at `(0, 0)` (`ContDiff.IsFlatAt f (0, 0)`), where `E` is a finite-dimensional
real normed space (without requiring an inner-product structure on `E`).

Using a dyadic shell partition of unity on `ℝ × E` (`exists_dyadic_bump_partition`) and
quantitative single-shell flat Weierstrass division (`exists_flat_shell_division`) with rising
derivative regularity `m = levelOf n → ∞` and rapidly shrinking dyadic scales `ρ n`, the
shell quotients `Q_n` and remainders `R_{n,l}` converge in every `C^d` norm (`d : ℕ`). Because each
finite prefix vanishes on a neighborhood of the origin, the sums `Q = ∑' n, Q_n` and
`R_rem l = ∑' n, R_{n,l}` are smooth and flat at the origin and satisfy the exact Weierstrass
division identity on a neighborhood of `(0, 0)` for all `‖a‖ ≤ 1`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MalgrangeDivision.exists_flat_weierstrass_division`: flat Weierstrass division for
  `ContDiff.IsFlatAt f (0, 0)`.
* `MalgrangeDivision.flat_weierstrass_division_witness`: concrete degree-`2` flat division
  witness constructed from `expNegInvGlue` with explicit positive remainder values off the origin.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Real

namespace MalgrangeDivision

/-! ### 1. Flatness Closure Helpers -/

private lemma isFlatAt_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} (hf : ContDiff.IsFlatAt f 0)
    (L : E →L[ℝ] F) : ContDiff.IsFlatAt (fun x ↦ f (L x)) 0 := by
  have hf_cd : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt
  have hcomp_cd : ContDiffAt ℝ ∞ (fun x ↦ f (L x)) 0 := by
    have hf0 : ContDiffAt ℝ ∞ f (L 0) := by simpa only [map_zero] using hf_cd
    exact hf0.comp 0 L.contDiff.contDiffAt
  have htf := (ContDiff.isFlatAt_iff_isTaylorFlatAt hf_cd).mp hf
  refine (ContDiff.isFlatAt_iff_isTaylorFlatAt hcomp_cd).mpr
    ((ContDiff.isTaylorFlatAt_iff (fun x ↦ f (L x)) 0).mpr fun k ↦ ?_)
  have htfk : (fun x ↦ f (L x)) =o[𝓝 0] fun x ↦ ‖L x‖ ^ k := by
    simpa only [Function.comp_def, sub_zero] using
      ((ContDiff.isTaylorFlatAt_iff f 0).mp htf k).comp_tendsto
        (L.continuous.tendsto' 0 0 (map_zero L))
  have hpow : (fun x : E ↦ ‖L x‖ ^ k) =O[𝓝 0] fun x : E ↦ ‖x‖ ^ k := by
    refine Asymptotics.IsBigO.of_bound (‖L‖ ^ k) (Eventually.of_forall fun x ↦ ?_)
    have hnorm : 0 ≤ ‖L x‖ ^ k := pow_nonneg (norm_nonneg _) k
    rw [Real.norm_of_nonneg hnorm, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) k
  simpa only [sub_zero] using htfk.trans_isBigO hpow

private lemma isFlatAt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x₀ : E} (hf : ContDiff.IsFlatAt f x₀) (hg : ContDiff.IsFlatAt g x₀) :
    ContDiff.IsFlatAt (fun x ↦ f x + g x) x₀ := by
  have hcd : ContDiffAt ℝ ∞ (fun x ↦ f x + g x) x₀ := hf.contDiffAt.add hg.contDiffAt
  have htf := (ContDiff.isFlatAt_iff_isTaylorFlatAt hf.contDiffAt).mp hf
  have htg := (ContDiff.isFlatAt_iff_isTaylorFlatAt hg.contDiffAt).mp hg
  refine (ContDiff.isFlatAt_iff_isTaylorFlatAt hcd).mpr
    ((ContDiff.isTaylorFlatAt_iff (fun x ↦ f x + g x) x₀).mpr fun k ↦ ?_)
  exact ((ContDiff.isTaylorFlatAt_iff f x₀).mp htf k).add
    ((ContDiff.isTaylorFlatAt_iff g x₀).mp htg k)

/-! ### 2. Flat Weierstrass–Malgrange Division -/

/-- **Flat Weierstrass–Malgrange division theorem.** Let `E` be a finite-dimensional real normed
space, `k : ℕ`, and `f : ℝ × E → ℝ` a smooth germ flat at `(0, 0)` (`ContDiff.IsFlatAt f (0, 0)`).
Then there exist quotient and remainder germs `Q : ℝ × E × (Fin k → ℝ) → ℝ` and
`R_rem : Fin k → E × (Fin k → ℝ) → ℝ` that are smooth and flat at the origin and satisfy
`f (t, x) = weierstrassPolyReal k t a * Q (t, x, a) + ∑ l : Fin k, R_rem l (x, a) * t ^ (l : ℕ)`
for all `|t| ≤ r`, `‖x‖ ≤ r`, and `‖a‖ ≤ 1` for some `r > 0`. -/
theorem exists_flat_weierstrass_division {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) {f : ℝ × E → ℝ} (hf : ContDiff.IsFlatAt f (0, 0)) :
    ∃ (Q : ℝ × E × (Fin k → ℝ) → ℝ) (R_rem : Fin k → E × (Fin k → ℝ) → ℝ),
      ContDiff.IsFlatAt Q (0, 0, 0) ∧
      (∀ l : Fin k, ContDiff.IsFlatAt (R_rem l) (0, 0)) ∧
      ∃ r > (0 : ℝ), ∀ (t : ℝ) (x : E) (a : Fin k → ℝ),
        |t| ≤ r → ‖x‖ ≤ r → ‖a‖ ≤ 1 →
          f (t, x) = weierstrassPolyReal k t a * Q (t, x, a) +
            ∑ l : Fin k, R_rem l (x, a) * t ^ (l : ℕ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let L : ℝ × E × (Fin 0 → ℝ) →L[ℝ] ℝ × E :=
      ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ (E × (Fin 0 → ℝ)))
        ((ContinuousLinearMap.fst ℝ E (Fin 0 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (E × (Fin 0 → ℝ))))
    refine ⟨fun y ↦ f (L y), Fin.elim0, isFlatAt_comp_clm hf L, fun l ↦ Fin.elim0 l,
      1, zero_lt_one, fun t x a _ _ _ ↦ ?_⟩
    simp [weierstrassPolyReal_apply, L]
  have hf_cd : ContDiffAt ℝ ∞ f (0, 0) := hf.contDiffAt
  have hf_jet : ∀ d : ℕ, iteratedFDeriv ℝ d f (0, 0) = 0 := fun d ↦ hf.iteratedFDeriv_eq_zero d
  have hShell_ex : ∀ m : ℕ, ∃ M N : ℕ, m ≤ M ∧ M < N ∧
      ∀ {C_χ : ℝ}, 0 ≤ C_χ →
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ {ρ_hi : ℝ}, 0 < ρ_hi → ρ_hi ≤ 1 / 4 →
        ∀ (χ : ℝ × E → ℝ), ContDiff ℝ ∞ χ →
          (∀ q : ℝ × E, χ q ≠ 0 → ρ_hi / 8 ≤ ‖q‖ ∧ ‖q‖ ≤ ρ_hi) →
          (∀ d ≤ M, ∀ q : ℝ × E, q ≠ 0 → ‖iteratedFDeriv ℝ d χ q‖ ≤ C_χ * ‖q‖⁻¹ ^ d) →
        ∀ (f_cut : ℝ × E → ℝ) (A_f : ℝ), ContDiff ℝ (N : ℕ∞ω) f_cut →
          (∀ i < N, iteratedFDeriv ℝ i f_cut 0 = 0) →
          (∀ q ∈ Metric.ball (0 : ℝ × E) 1, ‖iteratedFDeriv ℝ N f_cut q‖ ≤ A_f) →
          0 ≤ A_f →
          ∃ (Q : ℝ × E × (Fin k → ℝ) → ℝ) (R_rem : Fin k → E × (Fin k → ℝ) → ℝ),
            ContDiff ℝ (m : ℕ∞ω) Q ∧ (∀ l : Fin k, ContDiff ℝ (m : ℕ∞ω) (R_rem l)) ∧
            (∀ d ≤ m, ∀ y : ℝ × E × (Fin k → ℝ), ‖iteratedFDeriv ℝ d Q y‖ ≤ K * A_f * ρ_hi) ∧
            (∀ l : Fin k, ∀ d ≤ m, ∀ z : E × (Fin k → ℝ),
              ‖iteratedFDeriv ℝ d (R_rem l) z‖ ≤ K * A_f * ρ_hi) ∧
            (∀ (t : ℝ) (x : E) (a : Fin k → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ 1 →
              χ (t, x) * f_cut (t, x) = weierstrassPolyReal k t a * Q (t, x, a) +
                ∑ l : Fin k, R_rem l (x, a) * t ^ (l : ℕ)) ∧
            (∃ ε > 0, (∀ y ∈ Metric.ball (0 : ℝ × E × (Fin k → ℝ)) ε, Q y = 0) ∧
              (∀ l : Fin k, ∀ z ∈ Metric.ball (0 : E × (Fin k → ℝ)) ε, R_rem l z = 0)) :=
    fun m ↦ exists_flat_shell_division (E := E) (k := k) (m := m) hk
  choose M_of N_of hm_le _hMN hShell₀ using hShell_ex
  have hr_ex : ∀ m : ℕ, ∃ r : ℝ,
      0 < r ∧ r ≤ 1 / 4 ∧ ContDiffOn ℝ (N_of m : ℕ∞ω) f (Metric.ball (0 : ℝ × E) r) := by
    intro m
    obtain ⟨u, hu_nhds, hu_cd⟩ :=
      (hf_cd.of_le (by simp : (N_of m : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
    refine ⟨min (1 / 4 : ℝ) (δ / 2), lt_min (by norm_num) (half_pos hδ_pos), min_le_left _ _, ?_⟩
    exact hu_cd.mono ((Metric.ball_subset_ball (by
      exact (min_le_right _ _).trans (half_lt_self hδ_pos).le)).trans hδ_sub)
  choose r_f hr_f0 hr_f14 hf_on using hr_ex
  let r₀ : ℝ := r_f 0 / 2
  have hr₀_pos : 0 < r₀ := half_pos (hr_f0 0)
  have hr₀_le : r₀ ≤ 1 / 4 := by dsimp [r₀]; linarith [hr_f14 0]
  let ρ : ℕ → ℝ := fun n ↦ r₀ * (4⁻¹ : ℝ) ^ n
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ by positivity
  have hρ_dec : ∀ n, ρ (n + 1) ≤ ρ n / 4 := fun n ↦ by
    dsimp [ρ]; rw [pow_succ]; ring_nf; exact le_rfl
  have hρ_le14 : ∀ n, ρ n ≤ 1 / 4 := fun n ↦
    calc r₀ * (4⁻¹ : ℝ) ^ n ≤ r₀ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hr₀_pos.le
      _ ≤ 1 / 4 := by linarith
  have hρ_anti : Antitone ρ := antitone_nat_of_succ_le fun n ↦ by linarith [hρ_dec n, hρ_pos n]
  obtain ⟨χ, hχ_cd, _hχ_cs, _hχ_rg, hχ_supp, hχ_pou, hχ_bd₀⟩ :=
    exists_dyadic_bump_partition (E := ℝ × E) ρ hρ_pos hρ_dec
  have hχ_shell_supp : ∀ n, ∀ q : ℝ × E, χ n q ≠ 0 → ρ n / 8 ≤ ‖q‖ ∧ ‖q‖ ≤ ρ n := fun n q hq ↦ by
    have hs := hχ_supp n q hq
    have hlo : ρ n / 8 = ρ (n + 1) / 2 := by dsimp [ρ]; rw [pow_succ]; ring
    exact ⟨hlo ▸ hs.1, hs.2⟩
  choose C_dy hC_dy0 hC_dy using hχ_bd₀
  let C_χ : ℕ → ℝ := fun m ↦ ∑ d ∈ Finset.range (M_of m + 1), C_dy d
  have hC_χ0 : ∀ m, 0 ≤ C_χ m := fun m ↦ Finset.sum_nonneg fun d _ ↦ hC_dy0 d
  have hC_χ_bd : ∀ m n, ∀ d ≤ M_of m, ∀ q : ℝ × E, q ≠ 0 →
      ‖iteratedFDeriv ℝ d (χ n) q‖ ≤ C_χ m * ‖q‖⁻¹ ^ d := by
    intro m n d hd q hq
    refine (hC_dy d n q hq).trans ?_
    have hle : C_dy d ≤ C_χ m := Finset.single_le_sum (fun i _ ↦ hC_dy0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hη_ex : ∀ m : ℕ, ∃ η : ℝ × E → ℝ,
      ContDiff ℝ ∞ η ∧ range η ⊆ Icc 0 1 ∧
      closedBall (0 : ℝ × E) (r_f m / 2) ⊆ interior (η ⁻¹' {1}) ∧
      HasCompactSupport η ∧ tsupport η ⊆ ball (0 : ℝ × E) (r_f m) := fun m ↦
    IsCompact.exists_contDiff_cutoff (isCompact_closedBall (0 : ℝ × E) (r_f m / 2))
      Metric.isOpen_ball (Metric.closedBall_subset_ball (half_lt_self (hr_f0 m)))
  choose η hη_cd _hη_rg hη_one hη_supp hη_tsupp using hη_ex
  let f_cut : ℕ → ℝ × E → ℝ := fun m q ↦ η m q * f q
  have hf_cut_cd : ∀ m, ContDiff ℝ (N_of m : ℕ∞ω) (f_cut m) := fun m ↦ by
    simpa only [f_cut, smul_eq_mul] using ContDiffOn.contDiff_smul_of_tsupport_subset
      (hf_on m) Metric.isOpen_ball ((hη_cd m).of_le (by simp)).contDiffOn (hη_tsupp m)
  have hf_cut_cs : ∀ m, HasCompactSupport (f_cut m) := fun m ↦ (hη_supp m).mul_right
  have hf_cut_jet : ∀ m, ∀ i < N_of m, iteratedFDeriv ℝ i (f_cut m) 0 = 0 := fun m i _ ↦ by
    have h0_int : (0 : ℝ × E) ∈ interior (η m ⁻¹' {1}) :=
      hη_one m (Metric.mem_closedBall_self (half_pos (hr_f0 m)).le)
    have hev : f_cut m =ᶠ[𝓝 (0 : ℝ × E)] f := by
      filter_upwards [isOpen_interior.mem_nhds h0_int] with q hq
      have hηq : η m q = 1 := interior_subset hq
      simp [f_cut, hηq]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hf_jet i
  have hA_ex : ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ i ≤ N_of m, ∀ q : ℝ × E, ‖iteratedFDeriv ℝ i (f_cut m) q‖ ≤ A := fun m ↦
    (hf_cut_cs m).exists_bound_iteratedFDeriv_of_contDiff (hf_cut_cd m)
  choose A_f hA_f0 hA_f using hA_ex
  choose K hK0 hShell using fun m ↦ hShell₀ m (hC_χ0 m)
  have hnext_ex : ∀ m n₀ : ℕ, ∃ N : ℕ, n₀ < N ∧ ρ N ≤ r_f m / 2 ∧
      (K m * A_f m * r₀) * (2⁻¹ : ℝ) ^ N ≤ 1 := by
    intro m n₀
    have ht4 : Tendsto (fun N : ℕ ↦ r₀ * (4⁻¹ : ℝ) ^ N) atTop (𝓝 (r₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [mul_zero] at ht4
    have ht2 : Tendsto (fun N : ℕ ↦ (K m * A_f m * r₀) * (2⁻¹ : ℝ) ^ N) atTop
        (𝓝 ((K m * A_f m * r₀) * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [mul_zero] at ht2
    have hev : ∀ᶠ N in atTop, n₀ < N ∧ ρ N ≤ r_f m / 2 ∧
        (K m * A_f m * r₀) * (2⁻¹ : ℝ) ^ N ≤ 1 :=
      (eventually_gt_atTop n₀).and
        ((ht4.eventually (ge_mem_nhds (half_pos (hr_f0 m)))).and
          (ht2.eventually (ge_mem_nhds zero_lt_one)))
    exact hev.exists
  choose nextStart hnext_spec using hnext_ex
  let n_start : ℕ → ℕ := Nat.rec 0 (fun m prev ↦ nextStart (m + 1) prev)
  have hn_start_zero : n_start 0 = 0 := rfl
  have hn_start_succ : ∀ m, n_start m < n_start (m + 1) := fun m ↦
    (hnext_spec (m + 1) (n_start m)).1
  have hn_start_strict : StrictMono n_start := strictMono_nat_of_lt_succ hn_start_succ
  have hn_start_ge : ∀ m, m ≤ n_start m := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hn_start_succ m))
  have hn_start_rho : ∀ m, ρ (n_start m) ≤ r_f m / 2 := fun m ↦ by
    cases m with
    | zero => simp [ρ, n_start, r₀]
    | succ m => exact (hnext_spec (m + 1) (n_start m)).2.1
  have hn_start_bd : ∀ m, 1 ≤ m → (K m * A_f m * r₀) * (2⁻¹ : ℝ) ^ (n_start m) ≤ 1 := by
    intro m hm
    cases m with
    | zero => omega
    | succ m => exact (hnext_spec (m + 1) (n_start m)).2.2
  classical
  let S_lvl : ℕ → Finset ℕ := fun n ↦
    @Finset.filter ℕ (fun m ↦ n_start m ≤ n) (fun m ↦ Nat.decLe (n_start m) n)
      (Finset.range (n + 1))
  have hmem_S : ∀ n m, m ∈ S_lvl n ↔ m ∈ Finset.range (n + 1) ∧ n_start m ≤ n := fun n m ↦
    @Finset.mem_filter ℕ (fun m ↦ n_start m ≤ n) (fun m ↦ Nat.decLe (n_start m) n)
      (Finset.range (n + 1)) m
  have hS_lvl_ne : ∀ n, (S_lvl n).Nonempty := fun n ↦
    ⟨0, (hmem_S n 0).mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), Nat.zero_le n⟩⟩
  let levelOf : ℕ → ℕ := fun n ↦ (S_lvl n).max' (hS_lvl_ne n)
  have hlevel_start_le : ∀ n, n_start (levelOf n) ≤ n := fun n ↦
    ((hmem_S n (levelOf n)).mp (Finset.max'_mem (S_lvl n) (hS_lvl_ne n))).2
  have hle_level : ∀ m n, n_start m ≤ n → m ≤ levelOf n := fun m n hmn ↦
    Finset.le_max' (S_lvl n) m ((hmem_S n m).mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hn_start_ge m).trans hmn)), hmn⟩)
  have hShell_n_ex : ∀ n : ℕ, ∃ (Q_n : ℝ × E × (Fin k → ℝ) → ℝ)
      (R_n : Fin k → E × (Fin k → ℝ) → ℝ),
      ContDiff ℝ (levelOf n : ℕ∞ω) Q_n ∧
      (∀ l : Fin k, ContDiff ℝ (levelOf n : ℕ∞ω) (R_n l)) ∧
      (∀ d ≤ levelOf n, ∀ y : ℝ × E × (Fin k → ℝ),
        ‖iteratedFDeriv ℝ d Q_n y‖ ≤ K (levelOf n) * A_f (levelOf n) * ρ n) ∧
      (∀ l : Fin k, ∀ d ≤ levelOf n, ∀ z : E × (Fin k → ℝ),
        ‖iteratedFDeriv ℝ d (R_n l) z‖ ≤ K (levelOf n) * A_f (levelOf n) * ρ n) ∧
      (∀ (t : ℝ) (x : E) (a : Fin k → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ 1 →
        χ n (t, x) * f_cut (levelOf n) (t, x) =
          weierstrassPolyReal k t a * Q_n (t, x, a) +
            ∑ l : Fin k, R_n l (x, a) * t ^ (l : ℕ)) ∧
      (∃ ε > 0, (∀ y ∈ Metric.ball (0 : ℝ × E × (Fin k → ℝ)) ε, Q_n y = 0) ∧
        (∀ l : Fin k, ∀ z ∈ Metric.ball (0 : E × (Fin k → ℝ)) ε, R_n l z = 0)) := fun n ↦
    hShell (levelOf n) (hρ_pos n) (hρ_le14 n) (χ n) (hχ_cd n) (hχ_shell_supp n)
      (fun d hd q hq ↦ hC_χ_bd (levelOf n) n d hd q hq)
      (f_cut (levelOf n)) (A_f (levelOf n)) (hf_cut_cd (levelOf n)) (hf_cut_jet (levelOf n))
      (fun q _ ↦ hA_f (levelOf n) (N_of (levelOf n)) le_rfl q) (hA_f0 (levelOf n))
  choose Q_n R_n hQ_cd hR_cd hQ_bd hR_bd hdiv_n hzero_n using hShell_n_ex
  choose ε_n hε_pos hQ_zero hR_zero using hzero_n
  have hK_tail_bd : ∀ {n : ℕ}, n_start 1 ≤ n → K (levelOf n) * A_f (levelOf n) * ρ n ≤
      (2⁻¹ : ℝ) ^ n := by
    intro n hn
    have hm1 : 1 ≤ levelOf n := hle_level 1 n hn
    have h2_le : (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ (n_start (levelOf n)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hlevel_start_le n)
    have hcoeff_le : K (levelOf n) * A_f (levelOf n) * r₀ * (2⁻¹ : ℝ) ^ n ≤ 1 :=
      (mul_le_mul_of_nonneg_left h2_le
        (mul_nonneg (mul_nonneg (hK0 _) (hA_f0 _)) hr₀_pos.le)).trans
          (hn_start_bd (levelOf n) hm1)
    have hρ_split : ρ n = r₀ * (2⁻¹ : ℝ) ^ n * (2⁻¹ : ℝ) ^ n := by
      have h4 : (4⁻¹ : ℝ) = (2⁻¹ : ℝ) * 2⁻¹ := by norm_num
      dsimp [ρ]
      rw [h4, mul_pow, ← mul_assoc]
    calc K (levelOf n) * A_f (levelOf n) * ρ n
        = (K (levelOf n) * A_f (levelOf n) * r₀ * (2⁻¹ : ℝ) ^ n) * (2⁻¹ : ℝ) ^ n := by
          rw [hρ_split]; ring
      _ ≤ 1 * (2⁻¹ : ℝ) ^ n := mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
      _ = (2⁻¹ : ℝ) ^ n := one_mul _
  have hQ_sum : ∀ y : ℝ × E × (Fin k → ℝ), Summable (fun n ↦ Q_n n y) := fun y ↦ by
    rw [← summable_nat_add_iff (n_start 1)]
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num :
      (2⁻¹ : ℝ) < 1)) fun j ↦ ?_
    have hn1 : n_start 1 ≤ j + n_start 1 := Nat.le_add_left _ _
    calc ‖Q_n (j + n_start 1) y‖ = ‖iteratedFDeriv ℝ 0 (Q_n (j + n_start 1)) y‖ := by
          rw [norm_iteratedFDeriv_zero]
      _ ≤ K (levelOf (j + n_start 1)) * A_f (levelOf (j + n_start 1)) * ρ (j + n_start 1) :=
          hQ_bd (j + n_start 1) 0 (Nat.zero_le _) y
      _ ≤ (2⁻¹ : ℝ) ^ (j + n_start 1) := hK_tail_bd hn1
      _ ≤ (2⁻¹ : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
  have hR_sum : ∀ (l : Fin k) (z : E × (Fin k → ℝ)), Summable (fun n ↦ R_n n l z) := fun l z ↦ by
    rw [← summable_nat_add_iff (n_start 1)]
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num :
      (2⁻¹ : ℝ) < 1)) fun j ↦ ?_
    have hn1 : n_start 1 ≤ j + n_start 1 := Nat.le_add_left _ _
    calc ‖R_n (j + n_start 1) l z‖ = ‖iteratedFDeriv ℝ 0 (R_n (j + n_start 1) l) z‖ := by
          rw [norm_iteratedFDeriv_zero]
      _ ≤ K (levelOf (j + n_start 1)) * A_f (levelOf (j + n_start 1)) * ρ (j + n_start 1) :=
          hR_bd (j + n_start 1) l 0 (Nat.zero_le _) z
      _ ≤ (2⁻¹ : ℝ) ^ (j + n_start 1) := hK_tail_bd hn1
      _ ≤ (2⁻¹ : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
  let Q : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ ∑' n : ℕ, Q_n n y
  let R_rem : Fin k → E × (Fin k → ℝ) → ℝ := fun l z ↦ ∑' n : ℕ, R_n n l z
  have hv_sum : ∀ d N : ℕ, ∀ d' : ℕ, (d' : ℕ∞) ≤ d →
      Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ j) := fun _ _ _ _ ↦
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hQ_d : ∀ d : ℕ, ContDiffAt ℝ (d : ℕ∞ω) Q 0 ∧ iteratedFDeriv ℝ d Q 0 = 0 := by
    intro d
    let N := n_start (d + 1)
    let Q_tail : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ ∑' j : ℕ, Q_n (j + N) y
    have htail_cd : ∀ j : ℕ, ContDiff ℝ (d : ℕ∞ω) (Q_n (j + N)) := fun j ↦ by
      have hdl : d ≤ levelOf (j + N) :=
        Nat.le_of_succ_le (hle_level (d + 1) (j + N) (Nat.le_add_left _ _))
      exact (hQ_cd (j + N)).of_le (by exact_mod_cast hdl)
    have htail_bd : ∀ (i j : ℕ) (y : ℝ × E × (Fin k → ℝ)), (i : ℕ∞) ≤ d →
        ‖iteratedFDeriv ℝ i (Q_n (j + N)) y‖ ≤ (2⁻¹ : ℝ) ^ j := fun i j y hi ↦ by
      have hi' : i ≤ d := by exact_mod_cast hi
      have hdl : d ≤ levelOf (j + N) :=
        Nat.le_of_succ_le (hle_level (d + 1) (j + N) (Nat.le_add_left _ _))
      have hn1 : n_start 1 ≤ j + N :=
        (hn_start_strict.monotone (by omega : 1 ≤ d + 1)).trans (Nat.le_add_left _ _)
      calc ‖iteratedFDeriv ℝ i (Q_n (j + N)) y‖
          ≤ K (levelOf (j + N)) * A_f (levelOf (j + N)) * ρ (j + N) :=
            hQ_bd (j + N) i (hi'.trans hdl) y
        _ ≤ (2⁻¹ : ℝ) ^ (j + N) := hK_tail_bd hn1
        _ ≤ (2⁻¹ : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
    have hQ_tail_cd : ContDiff ℝ (d : ℕ∞ω) Q_tail :=
      contDiff_tsum htail_cd (hv_sum d N) htail_bd
    have hQ_tail_jet : iteratedFDeriv ℝ d Q_tail 0 = 0 := by
      rw [iteratedFDeriv_tsum_apply htail_cd (hv_sum d N) htail_bd le_rfl 0]
      have h0 : ∀ j : ℕ, iteratedFDeriv ℝ d (Q_n (j + N)) 0 = 0 := fun j ↦ by
        have hev : Q_n (j + N) =ᶠ[𝓝 (0 : ℝ × E × (Fin k → ℝ))] 0 := by
          filter_upwards [Metric.ball_mem_nhds 0 (hε_pos (j + N))] with y hy
          exact hQ_zero (j + N) y hy
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
      simp [h0]
    have hε_pos_all : ∃ ε > (0 : ℝ), ∀ n < N,
        ∀ y ∈ Metric.ball (0 : ℝ × E × (Fin k → ℝ)) ε, Q_n n y = 0 := by
      have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _)
        (hn_start_strict (by omega : 0 < d + 1))
      let s := (Finset.range N).attach
      have hs : s.Nonempty := ⟨⟨0, Finset.mem_range.mpr hN_pos⟩, Finset.mem_attach _ _⟩
      let ε := s.inf' hs (fun i ↦ ε_n i.1)
      have hε : 0 < ε := (Finset.lt_inf'_iff hs).mpr fun i _ ↦ hε_pos i.1
      refine ⟨ε, hε, fun n hn y hy ↦ hQ_zero n y (Metric.ball_subset_ball ?_ hy)⟩
      exact Finset.inf'_le (fun i : {x // x ∈ Finset.range N} ↦ ε_n i.1)
        (Finset.mem_attach _ ⟨n, Finset.mem_range.mpr hn⟩)
    obtain ⟨ε, hε, hε_zero⟩ := hε_pos_all
    have hev_Q : Q =ᶠ[𝓝 (0 : ℝ × E × (Fin k → ℝ))] Q_tail := by
      filter_upwards [Metric.ball_mem_nhds 0 hε] with y hy
      dsimp [Q, Q_tail]
      rw [← (hQ_sum y).sum_add_tsum_nat_add N]
      have hzero_sum : ∑ n ∈ Finset.range N, Q_n n y = 0 :=
        Finset.sum_eq_zero fun n hn ↦ hε_zero n (Finset.mem_range.mp hn) y hy
      rw [hzero_sum, zero_add]
    exact ⟨hQ_tail_cd.contDiffAt.congr_of_eventuallyEq hev_Q,
      (hev_Q.iteratedFDeriv ℝ d).eq_of_nhds.trans hQ_tail_jet⟩
  have hQ_flat : ContDiff.IsFlatAt Q (0, 0, 0) :=
    (ContDiff.isFlatAt_iff Q (0, 0, 0)).mpr
      ⟨contDiffAt_infty.mpr fun d ↦ (hQ_d d).1, fun d ↦ (hQ_d d).2⟩
  have hR_flat : ∀ l : Fin k, ContDiff.IsFlatAt (R_rem l) (0, 0) := by
    intro l
    have hR_d : ∀ d : ℕ, ContDiffAt ℝ (d : ℕ∞ω) (R_rem l) 0 ∧
        iteratedFDeriv ℝ d (R_rem l) 0 = 0 := by
      intro d
      let N := n_start (d + 1)
      let R_tail : E × (Fin k → ℝ) → ℝ := fun z ↦ ∑' j : ℕ, R_n (j + N) l z
      have htail_cd : ∀ j : ℕ, ContDiff ℝ (d : ℕ∞ω) (R_n (j + N) l) := fun j ↦ by
        have hdl : d ≤ levelOf (j + N) :=
          Nat.le_of_succ_le (hle_level (d + 1) (j + N) (Nat.le_add_left _ _))
        exact (hR_cd (j + N) l).of_le (by exact_mod_cast hdl)
      have htail_bd : ∀ (i j : ℕ) (z : E × (Fin k → ℝ)), (i : ℕ∞) ≤ d →
          ‖iteratedFDeriv ℝ i (R_n (j + N) l) z‖ ≤ (2⁻¹ : ℝ) ^ j := fun i j z hi ↦ by
        have hi' : i ≤ d := by exact_mod_cast hi
        have hdl : d ≤ levelOf (j + N) :=
          Nat.le_of_succ_le (hle_level (d + 1) (j + N) (Nat.le_add_left _ _))
        have hn1 : n_start 1 ≤ j + N :=
          (hn_start_strict.monotone (by omega : 1 ≤ d + 1)).trans (Nat.le_add_left _ _)
        calc ‖iteratedFDeriv ℝ i (R_n (j + N) l) z‖
            ≤ K (levelOf (j + N)) * A_f (levelOf (j + N)) * ρ (j + N) :=
              hR_bd (j + N) l i (hi'.trans hdl) z
          _ ≤ (2⁻¹ : ℝ) ^ (j + N) := hK_tail_bd hn1
          _ ≤ (2⁻¹ : ℝ) ^ j :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
      have hR_tail_cd : ContDiff ℝ (d : ℕ∞ω) R_tail :=
        contDiff_tsum htail_cd (hv_sum d N) htail_bd
      have hR_tail_jet : iteratedFDeriv ℝ d R_tail 0 = 0 := by
        rw [iteratedFDeriv_tsum_apply htail_cd (hv_sum d N) htail_bd le_rfl 0]
        have h0 : ∀ j : ℕ, iteratedFDeriv ℝ d (R_n (j + N) l) 0 = 0 := fun j ↦ by
          have hev : R_n (j + N) l =ᶠ[𝓝 (0 : E × (Fin k → ℝ))] 0 := by
            filter_upwards [Metric.ball_mem_nhds 0 (hε_pos (j + N))] with z hz
            exact hR_zero (j + N) l z hz
          rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
        simp [h0]
      have hε_pos_all : ∃ ε > (0 : ℝ), ∀ n < N,
          ∀ z ∈ Metric.ball (0 : E × (Fin k → ℝ)) ε, R_n n l z = 0 := by
        have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _)
          (hn_start_strict (by omega : 0 < d + 1))
        let s := (Finset.range N).attach
        have hs : s.Nonempty := ⟨⟨0, Finset.mem_range.mpr hN_pos⟩, Finset.mem_attach _ _⟩
        let ε := s.inf' hs (fun i ↦ ε_n i.1)
        have hε : 0 < ε := (Finset.lt_inf'_iff hs).mpr fun i _ ↦ hε_pos i.1
        refine ⟨ε, hε, fun n hn z hz ↦ hR_zero n l z (Metric.ball_subset_ball ?_ hz)⟩
        exact Finset.inf'_le (fun i : {x // x ∈ Finset.range N} ↦ ε_n i.1)
          (Finset.mem_attach _ ⟨n, Finset.mem_range.mpr hn⟩)
      obtain ⟨ε, hε, hε_zero⟩ := hε_pos_all
      have hev_R : R_rem l =ᶠ[𝓝 (0 : E × (Fin k → ℝ))] R_tail := by
        filter_upwards [Metric.ball_mem_nhds 0 hε] with z hz
        dsimp [R_rem, R_tail]
        rw [← (hR_sum l z).sum_add_tsum_nat_add N]
        have hzero_sum : ∑ n ∈ Finset.range N, R_n n l z = 0 :=
          Finset.sum_eq_zero fun n hn ↦ hε_zero n (Finset.mem_range.mp hn) z hz
        rw [hzero_sum, zero_add]
      exact ⟨hR_tail_cd.contDiffAt.congr_of_eventuallyEq hev_R,
        (hev_R.iteratedFDeriv ℝ d).eq_of_nhds.trans hR_tail_jet⟩
    exact (ContDiff.isFlatAt_iff (R_rem l) (0, 0)).mpr
      ⟨contDiffAt_infty.mpr fun d ↦ (hR_d d).1, fun d ↦ (hR_d d).2⟩
  refine ⟨Q, R_rem, hQ_flat, hR_flat, r₀ / 2, half_pos hr₀_pos, fun t x a ht hx ha ↦ ?_⟩
  have htx_le : ‖(t, x)‖ ≤ ρ 0 / 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    dsimp [ρ]
    rw [pow_zero, mul_one]
    exact max_le ht hx
  have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := by
    have ht_le1 : |t| ≤ 1 := ht.trans (by linarith)
    exact abs_le.mp ht_le1
  have hshell_eq : ∀ n : ℕ, χ n (t, x) * f (t, x) =
      weierstrassPolyReal k t a * Q_n n (t, x, a) +
        ∑ l : Fin k, R_n n l (x, a) * t ^ (l : ℕ) := by
    intro n
    have hρ_n_le : ρ n ≤ r_f (levelOf n) / 2 :=
      (hρ_anti (hlevel_start_le n)).trans (hn_start_rho (levelOf n))
    have hcut_eq : χ n (t, x) * f_cut (levelOf n) (t, x) = χ n (t, x) * f (t, x) := by
      by_cases hχ0 : χ n (t, x) = 0
      · simp [hχ0]
      · have hnorm_le : ‖(t, x)‖ ≤ r_f (levelOf n) / 2 := (hχ_supp n (t, x) hχ0).2.trans hρ_n_le
        have hη1 : η (levelOf n) (t, x) = 1 := interior_subset (hη_one (levelOf n)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le))
        simp [f_cut, hη1]
    rw [← hcut_eq]
    exact hdiv_n n t x a ht_Icc ha
  have hRHS_eq : weierstrassPolyReal k t a * Q (t, x, a) +
      ∑ l : Fin k, R_rem l (x, a) * t ^ (l : ℕ) =
      ∑' n : ℕ, (χ n (t, x) * f (t, x)) := by
    have hsQ : Summable fun n ↦ weierstrassPolyReal k t a * Q_n n (t, x, a) :=
      (hQ_sum (t, x, a)).mul_left _
    have hsRl : ∀ l : Fin k, Summable fun n ↦ R_n n l (x, a) * t ^ (l : ℕ) := fun l ↦
      (hR_sum l (x, a)).mul_right _
    have hsR : Summable fun n ↦ ∑ l : Fin k, R_n n l (x, a) * t ^ (l : ℕ) :=
      summable_sum fun l _ ↦ hsRl l
    dsimp [Q, R_rem]
    rw [← (hQ_sum (t, x, a)).tsum_mul_left (weierstrassPolyReal k t a)]
    have hR_swap : ∑ l : Fin k, (∑' n : ℕ, R_n n l (x, a)) * t ^ (l : ℕ) =
        ∑' n : ℕ, ∑ l : Fin k, R_n n l (x, a) * t ^ (l : ℕ) := by
      simp_rw [← tsum_mul_right]
      exact (Summable.tsum_finsetSum (fun l _ ↦ hsRl l)).symm
    rw [hR_swap, ← hsQ.tsum_add hsR]
    exact tsum_congr fun n ↦ (hshell_eq n).symm
  rw [hRHS_eq]
  rcases eq_or_ne (t, x) 0 with htx0 | htx_ne
  · have htx' : t = 0 ∧ x = 0 := Prod.mk.inj htx0
    have hf0 : f (0, 0) = 0 := hf.apply_eq_zero
    rw [htx'.1, htx'.2, hf0]
    simp
  · have hpos_tx : 0 < ‖(t, x)‖ := norm_pos_iff.mpr htx_ne
    obtain ⟨_hfin, hsum1⟩ := hχ_pou (t, x) hpos_tx htx_le
    rw [tsum_mul_right, hsum1, one_mul]

/-! ### 3. Non-Vacuity Degree-2 Flat Division Witness -/

/-- **Non-vacuity degree-`2` witness** for `exists_flat_weierstrass_division`: dividing the
smooth flat-at-origin germ `f (t, x) = expNegInvGlue t + expNegInvGlue x` by
`P(t, a) = t ^ 2 + a 1 * t + a 0` yields flat quotient and remainder germs with strictly positive
explicit remainder values off `0`. -/
theorem flat_weierstrass_division_witness :
    ∃ (f : ℝ × ℝ → ℝ) (Q : ℝ × ℝ × (Fin 2 → ℝ) → ℝ) (R_rem : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ)
      (r : ℝ), 0 < r ∧ r ≤ 1 / 2 ∧
      ContDiff.IsFlatAt f (0, 0) ∧ ContDiff.IsFlatAt Q (0, 0, 0) ∧
      (∀ l : Fin 2, ContDiff.IsFlatAt (R_rem l) (0, 0)) ∧
      (∀ (t x : ℝ) (a : Fin 2 → ℝ), |t| ≤ r → |x| ≤ r → ‖a‖ ≤ 1 →
        f (t, x) = weierstrassPolyReal 2 t a * Q (t, x, a) +
          ∑ l : Fin 2, R_rem l (x, a) * t ^ (l : ℕ)) ∧
      0 < R_rem 0 (r / 2, ![0, 0]) ∧
      0 < R_rem 1 (0, ![-(r / 2) ^ 2, 0]) := by
  let f : ℝ × ℝ → ℝ := fun q ↦ expNegInvGlue q.1 + expNegInvGlue q.2
  have hf_flat : ContDiff.IsFlatAt f (0, 0) :=
    isFlatAt_add
      (isFlatAt_comp_clm ContDiff.isFlatAt_expNegInvGlue (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (isFlatAt_comp_clm ContDiff.isFlatAt_expNegInvGlue (ContinuousLinearMap.snd ℝ ℝ ℝ))
  obtain ⟨Q, R_rem, hQ_flat, hR_flat, r₀, hr₀, hdiv⟩ :=
    exists_flat_weierstrass_division (E := ℝ) 2 hf_flat
  let r : ℝ := min r₀ (1 / 2)
  have hr_pos : 0 < r := lt_min hr₀ (by norm_num)
  have hr_le : r ≤ 1 / 2 := min_le_right _ _
  have hdiv_r : ∀ (t x : ℝ) (a : Fin 2 → ℝ), |t| ≤ r → |x| ≤ r → ‖a‖ ≤ 1 →
      f (t, x) = weierstrassPolyReal 2 t a * Q (t, x, a) +
        ∑ l : Fin 2, R_rem l (x, a) * t ^ (l : ℕ) := fun t x a ht hx ha ↦
    hdiv t x a (ht.trans (min_le_left _ _))
      ((Real.norm_eq_abs x).symm ▸ hx.trans (min_le_left _ _)) ha
  refine ⟨f, Q, R_rem, r, hr_pos, hr_le, hf_flat, hQ_flat, hR_flat, hdiv_r, ?_, ?_⟩
  · have h0_norm : ‖(![0, 0] : Fin 2 → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp
    have hid := hdiv_r 0 (r / 2) ![0, 0] (by simpa using hr_pos.le)
      (by rw [abs_of_pos (half_pos hr_pos)]; linarith) h0_norm
    have hP0 : weierstrassPolyReal 2 0 ![0, 0] = 0 := by simp [weierstrassPolyReal_apply]
    have hf0 : f (0, r / 2) = expNegInvGlue (r / 2) := by
      simp [f, expNegInvGlue.zero_of_nonpos le_rfl]
    rw [hP0, zero_mul, zero_add, hf0] at hid
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one, mul_zero,
      add_zero] at hid
    rw [← hid]
    exact expNegInvGlue.pos_of_pos (half_pos hr_pos)
  · let a : Fin 2 → ℝ := ![-(r / 2) ^ 2, 0]
    have ha_norm : ‖a‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i
      · change ‖a 0‖ ≤ 1
        simp only [a, Fin.isValue, Matrix.cons_val_zero, norm_neg, norm_pow, Real.norm_eq_abs]
        have h1 : |r / 2| ≤ 1 / 4 := by rw [abs_of_pos (half_pos hr_pos)]; linarith
        nlinarith [abs_nonneg (r / 2)]
      · change ‖a 1‖ ≤ 1; simp [a]
    have hp := hdiv_r (r / 2) 0 a (by rw [abs_of_pos (half_pos hr_pos)]; linarith)
      (by simpa using hr_pos.le) ha_norm
    have hm := hdiv_r (-(r / 2)) 0 a (by rw [abs_neg, abs_of_pos (half_pos hr_pos)]; linarith)
      (by simpa using hr_pos.le) ha_norm
    have hPp : weierstrassPolyReal 2 (r / 2) a = 0 := by
      simp [a, weierstrassPolyReal_apply]
    have hPm : weierstrassPolyReal 2 (-(r / 2)) a = 0 := by
      simp [a, weierstrassPolyReal_apply]
    have hfp : f (r / 2, 0) = expNegInvGlue (r / 2) := by
      simp [f, expNegInvGlue.zero_of_nonpos le_rfl]
    have hfm : f (-(r / 2), 0) = 0 := by
      simp [f, expNegInvGlue.zero_of_nonpos le_rfl,
        expNegInvGlue.zero_of_nonpos (by linarith : -(r / 2) ≤ 0)]
    rw [hPp, zero_mul, zero_add, hfp] at hp
    rw [hPm, zero_mul, zero_add, hfm] at hm
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one] at hp hm
    have hdiff : R_rem 1 (0, a) * r = expNegInvGlue (r / 2) := by linarith
    have hpos : 0 < expNegInvGlue (r / 2) := expNegInvGlue.pos_of_pos (half_pos hr_pos)
    nlinarith

end MalgrangeDivision
