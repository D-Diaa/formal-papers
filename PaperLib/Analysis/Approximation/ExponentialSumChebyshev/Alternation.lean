/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.ExponentialSumChebyshev.HaarTangent

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Chebyshev Alternation Theorem for Real Exponential Sums

This module completes the necessity direction of the Braess–Rice–Kammler Chebyshev alternation
theorem for the exponential-sum family `ExponentialSumSpace n` on `[0, b]`, provides canonical
`NormedSpace.metricProjSet` singleton characterizations in `C(Set.Icc 0 b, ℝ)`, and gives a
concrete example and a sharpness counterexample.

## Main declarations

* `ExponentialSumApprox.uniqueBestUniformApprox_exponentialSumSpace_iff`: necessity and sufficiency
  of `(n + k + 1)`-point equioscillation of `F - Y` on `[0, b]` for a nondegenerate `k`-term
  exponential sum `Y` (`1 ≤ k ≤ n`) to be the unique best uniform approximation to `F` in
  `ExponentialSumSpace n`.
* `ExponentialSumApprox.metricProjSet_exponentialSumSubspaceOn_eq_singleton_iff`,
  `ExponentialSumApprox.metricProjSet_exponentialSumSubspaceOn_eq_singleton_iff'`: canonical
  metric-projection singleton formulations in `C(Set.Icc 0 b, ℝ)`.
* `ExponentialSumApprox.isUniqueBestUniformApprox_const_one_cos`: concrete example showing `Y = 1`
  is the unique best uniform approximation in `ExponentialSumSpace 1` to `F(t) = 1 + cos(2π t)` on
  `[0, 1]`.
* `ExponentialSumApprox.not_uniqueBestUniformApprox_one_alternation`: sharpness counterexample
  showing `2`-point (`1`-alternation) oscillation of `F(t) = 1 + cos(π t)` around `Y = 1` does
  not suffice for `Y` to be the unique best uniform approximation in `ExponentialSumSpace 1` on
  `[0, 1]`.
-/

public section

open Set
open scoped ContDiff

namespace ExponentialSumApprox

private lemma strictMono_snoc' {n : ℕ} {f : Fin n → ℝ} {x : ℝ} (hf : StrictMono f)
    (hx : ∀ i : Fin n, f i < x) : StrictMono (Fin.snoc f x) := by
  intro i j hij; revert hij
  refine Fin.lastCases (Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim)
    (fun i₀ _ ↦ by simp [hx i₀]) i)
    (fun j₀ ↦ Fin.lastCases (fun h ↦ (not_lt_of_ge (Fin.le_last _) h).elim)
      (fun i₀ h ↦ by simpa [Fin.snoc_castSucc] using hf (Fin.castSucc_lt_castSucc_iff.mp h)) i) j

private lemma exists_chebyshev_partition {b E : ℝ} (hb : 0 < b) (hE : 0 < E)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 b)) (hEnorm : uniformIntervalNorm g 0 b = E)
    {M : ℕ} (hnot : ¬ AlternatesAtLeast M g 0 b) :
    ∃ (r : ℕ) (σ : ℝ) (p : Fin (r + 2) → ℝ),
      r ≤ M - 1 ∧ (σ = 1 ∨ σ = -1) ∧ StrictMono p ∧ p 0 = 0 ∧ p (Fin.last (r + 1)) = b ∧
        ∀ (m : Fin (r + 1)) (t : ℝ), t ∈ Set.Icc (p m.castSucc) (p m.succ) →
          σ * ((-1 : ℝ) ^ (m : ℕ)) * g t < E := by
  have hunif : UniformContinuousOn g (Set.Icc 0 b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rcases Metric.uniformContinuousOn_iff.mp hunif E hE with ⟨δ, hδ, hδ_unif⟩
  rcases exists_nat_gt (b / δ) with ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hstep_lt : b / (N : ℝ) < δ := by
    have hN_gt : b / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left N₀ 1))
    rw [div_lt_iff₀ hNR_pos] at *; rw [div_lt_iff₀ hδ] at hN_gt; linarith
  let grid : ℕ → ℝ := fun q ↦ (q : ℝ) / (N : ℝ) * b
  have hgrid_zero : grid 0 = 0 := by simp [grid]
  have hgrid_N : grid N = b := by simp only [grid]; field_simp [hNR_pos.ne']
  have hgrid_mono : StrictMono grid := fun i j hij ↦ by simp only [grid]; gcongr
  have hgrid_mem : ∀ {q : ℕ}, q ≤ N → grid q ∈ Set.Icc 0 b := fun hq ↦
    ⟨hgrid_zero ▸ hgrid_mono.monotone (Nat.zero_le _), hgrid_N ▸ hgrid_mono.monotone hq⟩
  have hblock_opp : ∀ {q : ℕ}, q < N → ∀ {s : ℝ}, (s = 1 ∨ s = -1) →
      (∃ u ∈ Set.Icc (grid q) (grid (q + 1)), s * g u = E) →
      ∀ v ∈ Set.Icc (grid q) (grid (q + 1)), (-s) * g v < E := by
    intro q hq s hs ⟨u, hu, hsu⟩ v hv
    have hu_mem : u ∈ Set.Icc 0 b :=
      ⟨(hgrid_mem hq.le).1.trans hu.1, hu.2.trans (hgrid_mem hq).2⟩
    have hv_mem : v ∈ Set.Icc 0 b :=
      ⟨(hgrid_mem hq.le).1.trans hv.1, hv.2.trans (hgrid_mem hq).2⟩
    have hdist : dist u v < δ := by
      rw [Real.dist_eq, abs_lt]
      have hlen : grid (q + 1) - grid q = b / (N : ℝ) := by
        simp only [grid, Nat.cast_add, Nat.cast_one]; ring
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    have hgdist : |g u - g v| < E := by simpa [Real.dist_eq] using hδ_unif u hu_mem v hv_mem hdist
    have hle : s * (g u - g v) ≤ |g u - g v| := by
      calc s * (g u - g v) ≤ |s * (g u - g v)| := le_abs_self _
        _ = |s| * |g u - g v| := abs_mul _ _
        _ = |g u - g v| := by rcases hs with rfl | rfl <;> simp
    have hlin : s * g u + (-s) * g v = s * (g u - g v) := by ring
    linarith
  have hg_bound : ∀ t ∈ Set.Icc 0 b, |g t| ≤ E := fun t ht ↦
    hEnorm ▸ abs_le_uniformIntervalNorm hg ht
  let Inv : ℕ → Prop := fun q ↦
    (∀ t ∈ Set.Icc 0 (grid q), |g t| < E) ∨
      ∃ (r : ℕ) (σ : ℝ) (p : Fin (r + 2) → ℝ) (w : Fin (r + 1) → ℝ),
        (σ = 1 ∨ σ = -1) ∧ StrictMono p ∧ p 0 = 0 ∧ p (Fin.last (r + 1)) = grid q ∧
          StrictMono w ∧ (∀ j : Fin (r + 1), w j ∈ Set.Icc 0 (grid q)) ∧
          (∀ j : Fin (r + 1), σ * ((-1 : ℝ) ^ (j : ℕ)) * g (w j) = E) ∧
          (∀ (m : Fin (r + 1)) (t : ℝ), t ∈ Set.Icc (p m.castSucc) (p m.succ) →
            (-σ) * ((-1 : ℝ) ^ (m : ℕ)) * g t < E)
  have hstart : ∀ {q : ℕ}, q < N → ∀ {t₀ : ℝ}, t₀ ∈ Set.Icc (grid q) (grid (q + 1)) →
      |g t₀| = E → (∀ t : ℝ, 0 ≤ t → t < grid q → |g t| < E) → Inv (q + 1) := by
    intro q hq t₀ ht₀ habsE hinact
    let σ : ℝ := if g t₀ = E then 1 else -1
    have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
    have hσg : σ * g t₀ = E := by
      rcases (abs_eq hE.le).mp habsE with hpos | hneg
      · simp [σ, hpos]
      · have hne : g t₀ ≠ E := by linarith
        rw [show σ = -1 from ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hneg]; ring
    refine Or.inr ⟨0, σ, ![0, grid (q + 1)], ![t₀], hσ,
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        simpa [hgrid_zero] using hgrid_mono (Nat.zero_lt_succ q),
      rfl, rfl, fun i j hij ↦ by fin_cases i; fin_cases j; exact (lt_irrefl 0 hij).elim,
      fun j ↦ by fin_cases j; exact ⟨(hgrid_mem hq.le).1.trans ht₀.1, ht₀.2⟩,
      fun j ↦ by fin_cases j; simpa using hσg, fun m t ht ↦ ?_⟩
    fin_cases m; simp only [pow_zero, mul_one] at ht ⊢
    rcases lt_or_ge t (grid q) with hlt | hge
    · have habs1 : |(-σ) * g t| = |g t| := by
        rw [abs_mul, abs_neg]; rcases hσ with h | h <;> simp [h]
      linarith [hinact t ht.1 hlt, le_abs_self ((-σ) * g t)]
    · exact hblock_opp hq hσ ⟨t₀, ht₀, hσg⟩ t ⟨hge, ht.2⟩
  have hInv : ∀ q : ℕ, 1 ≤ q → q ≤ N → Inv q := by
    intro q hq1 hqN
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases hq0 : q = 0
      · subst hq0
        by_cases hall : ∀ t ∈ Set.Icc 0 (grid 1), |g t| < E
        · exact Or.inl hall
        · push Not at hall; rcases hall with ⟨t₀, ht₀, hge⟩
          exact hstart hqN (by simpa [hgrid_zero] using ht₀)
            (le_antisymm (hg_bound t₀ ⟨ht₀.1, ht₀.2.trans (hgrid_mem hqN).2⟩) hge)
            fun t _ hlt ↦ by rw [hgrid_zero] at hlt; linarith
      · have hq_lt : q < N := Nat.lt_of_succ_le hqN
        rcases ih (Nat.one_le_iff_ne_zero.mpr hq0) hq_lt.le with
            hinact | ⟨r, σ, p, w, hσ, hp, hp0, hpL, hw, hw_mem, hwg, hpart⟩
        · by_cases hall : ∀ t ∈ Set.Icc (grid q) (grid (q + 1)), |g t| < E
          · exact Or.inl fun t ht ↦ (le_or_gt t (grid q)).elim
              (fun h ↦ hinact t ⟨ht.1, h⟩) (fun h ↦ hall t ⟨h.le, ht.2⟩)
          · push Not at hall; rcases hall with ⟨t₀, ht₀, hge⟩
            exact hstart hq_lt ht₀ (le_antisymm (hg_bound t₀
              ⟨(hgrid_mem hq_lt.le).1.trans ht₀.1, ht₀.2.trans (hgrid_mem hqN).2⟩) hge)
              fun t ht0 hlt ↦ hinact t ⟨ht0, hlt.le⟩
        · let s : ℝ := (-σ) * ((-1 : ℝ) ^ r)
          have hs : s = 1 ∨ s = -1 := by
            rcases neg_one_pow_eq_or ℝ r with h | h <;> rcases hσ with rfl | rfl <;> simp [s, h]
          by_cases hblock_all : ∀ t ∈ Set.Icc (grid q) (grid (q + 1)), s * g t < E
          · let p' : Fin (r + 2) → ℝ := fun m ↦ if m = Fin.last (r + 1) then grid (q + 1) else p m
            have hp'_mono : StrictMono p' := fun i j hij ↦ by
              dsimp only [p']; split_ifs with hi hj hj
              · exact (lt_irrefl _ (hi ▸ hj ▸ hij)).elim
              · exact (not_lt_of_ge (hi ▸ Fin.le_last j) hij).elim
              · calc p i < p (Fin.last (r + 1)) := hp (lt_of_le_of_ne (Fin.le_last i) hi)
                  _ = grid q := hpL
                  _ < grid (q + 1) := hgrid_mono (Nat.lt_succ_self q)
              · exact hp hij
            have h0_ne : (0 : Fin (r + 2)) ≠ Fin.last (r + 1) := by simp [Fin.ext_iff]
            refine Or.inr ⟨r, σ, p', w, hσ, hp'_mono, by simp [p', h0_ne, hp0], by simp [p'], hw,
              fun j ↦ ⟨(hw_mem j).1, (hw_mem j).2.trans (hgrid_mono.monotone (Nat.le_succ q))⟩,
              hwg, fun m t ht ↦ ?_⟩
            by_cases hm : m = Fin.last r
            · subst hm
              have hne : (Fin.last r).castSucc ≠ Fin.last (r + 1) := by simp [Fin.ext_iff]
              have hp_c : p' (Fin.last r).castSucc = p (Fin.last r).castSucc :=
                by dsimp only [p']; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
              have hp_s : p' (Fin.last r).succ = grid (q + 1) := by
                dsimp only [p']; simp [Fin.succ_last]
              rw [hp_c, hp_s] at ht
              exact (le_or_gt t (grid q)).elim
                (fun h ↦ hpart (Fin.last r) t ⟨ht.1, hpL ▸ h⟩)
                (fun h ↦ hblock_all t ⟨h.le, ht.2⟩)
            · have hm_lt : (m : ℕ) < r :=
                lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) (fun h ↦ hm (Fin.ext h))
              have hne1 : m.castSucc ≠ Fin.last (r + 1) := by
                rw [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; omega
              have hne2 : m.succ ≠ Fin.last (r + 1) := by
                rw [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_last]; omega
              have ht1 : p m.castSucc ≤ t := by
                have h := ht.1; dsimp only [p'] at h
                rwa [ite_eq_right_iff.mpr fun h' ↦ (hne1 h').elim] at h
              have ht2 : t ≤ p m.succ := by
                have h := ht.2; dsimp only [p'] at h
                rwa [ite_eq_right_iff.mpr fun h' ↦ (hne2 h').elim] at h
              exact hpart m t ⟨ht1, ht2⟩
          · push Not at hblock_all; rcases hblock_all with ⟨t_star, ht_star, hge_star⟩
            have hsg_eq : s * g t_star = E := by
              have habs_s : |s * g t_star| = |g t_star| := by
                rw [abs_mul]; rcases hs with h | h <;> simp [h]
              linarith [(le_abs_self _).trans (habs_s.le.trans (hg_bound t_star
                ⟨(hgrid_mem hq_lt.le).1.trans ht_star.1, ht_star.2.trans (hgrid_mem hqN).2⟩))]
            have hw_lt_tstar : w (Fin.last r) < t_star := by
              refine lt_of_le_of_ne ((hw_mem (Fin.last r)).2.trans ht_star.1) fun heq ↦ ?_
              have hprev := hwg (Fin.last r); rw [heq] at hprev; simp only [Fin.val_last] at hprev
              have hopp : s * g t_star = -(σ * ((-1 : ℝ) ^ r) * g t_star) := by
                simp only [s]; ring
              linarith
            let p' : Fin (r + 3) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) p (grid (q + 1))
            let w' : Fin (r + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) w t_star
            refine Or.inr ⟨r + 1, σ, p', w', hσ,
              strictMono_snoc' hp (fun i ↦
                lt_of_le_of_lt ((hp.monotone (Fin.le_last i)).trans hpL.le)
                  (hgrid_mono (Nat.lt_succ_self q))),
              (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (grid (q + 1)) p 0).trans hp0,
              Fin.snoc_last _ _,
              strictMono_snoc' hw (fun i ↦
                lt_of_le_of_lt (hw.monotone (Fin.le_last i)) hw_lt_tstar),
              Fin.lastCases
                (by simpa [w'] using ⟨(hgrid_mem hq_lt.le).1.trans ht_star.1, ht_star.2⟩)
                (fun j₀ ↦ by simpa [w'] using ⟨(hw_mem j₀).1,
                  (hw_mem j₀).2.trans (hgrid_mono.monotone (Nat.le_succ q))⟩),
              Fin.lastCases (by
                simp only [w', Fin.snoc_last, Fin.val_last]
                rw [show σ * ((-1 : ℝ) ^ (r + 1)) * g t_star = s * g t_star by
                  simp only [s, pow_succ]; ring, hsg_eq])
                (fun j₀ ↦ by simpa [w'] using hwg j₀),
              Fin.lastCases (fun t ht ↦ by
                have hp_c : p' (Fin.last (r + 1)).castSucc = grid q :=
                  (Fin.snoc_castSucc (α := fun _ ↦ ℝ) (grid (q + 1)) p
                    (Fin.last (r + 1))).trans hpL
                have hp_s : p' (Fin.last (r + 1)).succ = grid (q + 1) := by
                  rw [Fin.succ_last]; exact Fin.snoc_last (α := fun _ ↦ ℝ) (grid (q + 1)) p
                rw [hp_c, hp_s] at ht
                rw [show (-σ) * ((-1 : ℝ) ^ ((Fin.last (r + 1) : Fin (r + 2)) : ℕ)) * g t =
                  (-s) * g t from by simp only [Fin.val_last, s, pow_succ]; ring]
                exact hblock_opp hq_lt hs ⟨t_star, ht_star, hsg_eq⟩ t ht)
                (fun m₀ t ht ↦ by
                  have ht1 : p m₀.castSucc ≤ t := by
                    have h := ht.1; dsimp only [p'] at h
                    rwa [Fin.snoc_castSucc (α := fun _ ↦ ℝ) (grid (q + 1)) p m₀.castSucc] at h
                  have ht2 : t ≤ p m₀.succ := by
                    have h := ht.2; dsimp only [p'] at h
                    rwa [show m₀.castSucc.succ = m₀.succ.castSucc from rfl,
                      Fin.snoc_castSucc (α := fun _ ↦ ℝ) (grid (q + 1)) p m₀.succ] at h
                  exact hpart m₀ t ⟨ht1, ht2⟩)⟩
  rcases hInv N hN_pos le_rfl with hinact | ⟨r, σ, p, w, hσ, hp, hp0, hpL, hw, hw_mem, hwg, hpart⟩
  · exfalso; rcases exists_abs_eq_uniformIntervalNorm hb.le hg with ⟨t_max, ht_max, habs_max⟩
    linarith [hinact t_max (by simpa [hgrid_N] using ht_max), hEnorm ▸ habs_max]
  · have hr_lt : r < M := by
      by_contra hge; push Not at hge; apply hnot
      refine ⟨fun j ↦ w ⟨j, Nat.lt_of_lt_of_le j.2 (Nat.add_le_add_right hge 1)⟩, σ, hσ,
        fun i j hij ↦ hw (Fin.mk_lt_mk.mpr hij),
        fun j ↦ by simpa [hgrid_N] using hw_mem ⟨j, _⟩, fun j ↦ hEnorm ▸ hwg ⟨j, _⟩⟩
    exact ⟨r, -σ, p, Nat.le_sub_one_of_lt hr_lt, by rcases hσ with rfl | rfl <;> simp, hp, hp0,
      by simpa [hgrid_N] using hpL, hpart⟩

private lemma abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have hbound : ∀ x ∈ segment ℝ (0 : ℝ) u, ‖Real.exp x‖ ≤ Real.exp |u| := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), Real.exp_le_exp]
    rw [segment_eq_Icc'] at hx
    rcases le_total 0 u with hu | hu
    · rw [min_eq_left hu, max_eq_right hu] at hx; rw [abs_of_nonneg hu]; exact hx.2
    · rw [min_eq_right hu, max_eq_left hu] at hx; exact hx.2.trans (abs_nonneg u)
  simpa [Real.norm_eq_abs, mul_comm] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := segment ℝ (0 : ℝ) u) (x := 0) (y := u)
    (C := Real.exp |u|) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) hbound
    (convex_segment 0 u) (left_mem_segment ℝ 0 u) (right_mem_segment ℝ 0 u)

private lemma abs_exp_sub_one_sub_le (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have hbound : ∀ x ∈ segment ℝ (0 : ℝ) u, ‖Real.exp x - 1‖ ≤ |u| * Real.exp |u| := fun x hx ↦ by
    rw [Real.norm_eq_abs]
    have hx_le : |x| ≤ |u| := by
      rw [segment_eq_Icc'] at hx
      rcases le_total 0 u with hu | hu
      · rw [min_eq_left hu, max_eq_right hu] at hx
        rw [abs_of_nonneg hx.1, abs_of_nonneg hu]; exact hx.2
      · rw [min_eq_right hu, max_eq_left hu] at hx
        rw [abs_of_nonpos hx.2, abs_of_nonpos hu]; linarith [hx.1]
    exact (abs_exp_sub_one_le x).trans
      (mul_le_mul hx_le (Real.exp_le_exp.mpr hx_le) (Real.exp_pos _).le (abs_nonneg u))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)).hasDerivWithinAt)
    hbound (convex_segment 0 u) (left_mem_segment ℝ 0 u) (right_mem_segment ℝ 0 u)
  simp only [Pi.sub_apply, Real.exp_zero, sub_self, sub_zero, Real.norm_eq_abs] at hmvt
  calc |Real.exp u - 1 - u| ≤ |u| * Real.exp |u| * |u| := hmvt
    _ = u ^ 2 * Real.exp |u| := by rw [← sq_abs u, sq]; ring

private lemma exists_strictly_better_exp_sum {b : ℝ} (hb : 0 < b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 b))
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0)
    {r : ℕ} (hr : r ≤ n + k - 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p : Fin (r + 2) → ℝ} (hp : StrictMono p) (hp0 : p 0 = 0) (hpL : p (Fin.last (r + 1)) = b)
    (hpart : ∀ (m : Fin (r + 1)) (t : ℝ), t ∈ Set.Icc (p m.castSucc) (p m.succ) →
      σ * ((-1 : ℝ) ^ (m : ℕ)) * (F t - ∑ i, a i * Real.exp (lam i * t)) <
        uniformIntervalNorm (fun t ↦ F t - ∑ i, a i * Real.exp (lam i * t)) 0 b) :
    ∃ Z ∈ ExponentialSumSpace n,
      uniformIntervalNorm (fun t ↦ F t - Z t) 0 b <
        uniformIntervalNorm (fun t ↦ F t - ∑ i, a i * Real.exp (lam i * t)) 0 b := by
  let Y : ℝ → ℝ := fun t ↦ ∑ i, a i * Real.exp (lam i * t)
  let g : ℝ → ℝ := fun t ↦ F t - Y t
  let E : ℝ := uniformIntervalNorm g 0 b
  have hY_cont : Continuous Y :=
    (ContDiff.sum (𝕜 := ℝ) (n := ∞) fun i _ ↦
      contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).continuous
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := hF.sub hY_cont.continuousOn
  have hmargin_each : ∀ m : Fin (r + 1), ∃ ηm > 0, ∀ t ∈ Set.Icc (p m.castSucc) (p m.succ),
      σ * ((-1 : ℝ) ^ (m : ℕ)) * g t ≤ E - ηm := fun m ↦ by
    let fm : ℝ → ℝ := fun t ↦ σ * ((-1 : ℝ) ^ (m : ℕ)) * g t
    have hfm_cont : ContinuousOn fm (Set.Icc (p m.castSucc) (p m.succ)) :=
      continuousOn_const.mul (hg_cont.mono fun t ht ↦
        ⟨hp0 ▸ (hp.monotone (Fin.zero_le _)).trans ht.1,
         hpL ▸ ht.2.trans (hp.monotone (Fin.le_last _))⟩)
    rcases isCompact_Icc.exists_isMinOn
      ⟨p m.castSucc, left_mem_Icc.mpr (hp.monotone (Fin.castSucc_le_succ m))⟩
      (continuous_neg.comp_continuousOn hfm_cont) with ⟨tm, htm_mem, htm_min⟩
    exact ⟨E - fm tm, sub_pos.mpr (hpart m tm htm_mem), fun t ht ↦ by
      have hle : -fm tm ≤ -fm t := htm_min ht; dsimp only [fm] at hle ⊢; linarith⟩
  choose η_vec hη_pos hη_le using hmargin_each
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty η_vec
  have hη : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hη_pos m
  have hsub_margin : ∀ (m : Fin (r + 1)) (t : ℝ), t ∈ Set.Icc (p m.castSucc) (p m.succ) →
      σ * ((-1 : ℝ) ^ (m : ℕ)) * g t ≤ E - η := fun m t ht ↦
    (hη_le m t ht).trans (sub_le_sub_left (Finset.inf'_le η_vec (Finset.mem_univ m)) E)
  have hσ_neg : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  rcases exists_haar_perturbation hk hkn hlam ha hr hσ_neg hp hpL with ⟨c, d, e, μ, _, hw_pos⟩
  let w : ℝ → ℝ := fun t ↦
    (∑ i : Fin k, c i * Real.exp (lam i * t)) +
      (∑ i : Fin k, d i * a i * t * Real.exp (lam i * t)) +
      (∑ j : Fin (n - k), e j * Real.exp (μ j * t))
  have hw_cont : Continuous w :=
    ((ContDiff.sum (𝕜 := ℝ) (n := ∞) fun i _ ↦
        contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).add
      (ContDiff.sum (𝕜 := ℝ) (n := ∞) fun i _ ↦
        (contDiff_const.mul contDiff_id).mul ((contDiff_const.mul contDiff_id).exp))).add
      (ContDiff.sum (𝕜 := ℝ) (n := ∞) fun j _ ↦
        contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)) |>.continuous
  let W : ℝ := uniformIntervalNorm w 0 b
  have hW_nn : 0 ≤ W := uniformIntervalNorm_nonneg w 0 b
  let Z_eps : ℝ → ℝ → ℝ := fun ε t ↦
    (∑ i : Fin k, (a i + ε * c i) * Real.exp ((lam i + ε * d i) * t)) +
      (∑ j : Fin (n - k), (ε * e j) * Real.exp (μ j * t))
  have hZ_mem : ∀ ε : ℝ, Z_eps ε ∈ ExponentialSumSpace n := fun ε ↦ by
    let A_tot : Fin (k + (n - k)) → ℝ := Fin.addCases (fun i ↦ a i + ε * c i) (fun j ↦ ε * e j)
    let Λ_tot : Fin (k + (n - k)) → ℝ := Fin.addCases (fun i ↦ lam i + ε * d i) (fun j ↦ μ j)
    have hsum_eq :
        Z_eps ε = fun t ↦ ∑ u : Fin (k + (n - k)), A_tot u * Real.exp (Λ_tot u * t) := by
      ext t; dsimp only [Z_eps]; rw [Fin.sum_univ_add]; simp [A_tot, Λ_tot]
    rw [hsum_eq]; exact mem_exponentialSumSpace_of_sum_exp (by omega) A_tot Λ_tot
  have hZ_cont : ∀ ε : ℝ, Continuous (Z_eps ε) := fun ε ↦
    ((ContDiff.sum (𝕜 := ℝ) (n := ∞) fun i _ ↦
        contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).add
      (ContDiff.sum (𝕜 := ℝ) (n := ∞) fun j _ ↦
        contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))).continuous
  let C : ℝ := ∑ i : Fin k,
    (|a i| * Real.exp (|lam i| * b) * (d i * b) ^ 2 * Real.exp (|d i| * b) +
      |c i| * Real.exp (|lam i| * b) * (|d i| * b) * Real.exp (|d i| * b))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by positivity
  have hTaylor : ∀ {ε t : ℝ}, |ε| ≤ 1 → t ∈ Set.Icc 0 b →
      |Z_eps ε t - (Y t + ε * w t)| ≤ C * ε ^ 2 := by
    intro ε t hε1 ht; have ht0 : 0 ≤ t := ht.1; have htb : t ≤ b := ht.2
    have hdiff_eq : Z_eps ε t - (Y t + ε * w t) = ∑ i : Fin k,
        (a i * Real.exp (lam i * t) * (Real.exp (ε * d i * t) - 1 - ε * d i * t) +
          ε * c i * Real.exp (lam i * t) * (Real.exp (ε * d i * t) - 1)) := by
      dsimp only [Z_eps, Y, w]; simp only [mul_add, Finset.mul_sum]
      have hmu : ∑ j : Fin (n - k), ε * e j * Real.exp (μ j * t) =
          ∑ j : Fin (n - k), ε * (e j * Real.exp (μ j * t)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmu, ← add_assoc, ← add_assoc, add_sub_add_right_eq_sub, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Real.exp ((lam i + ε * d i) * t) = Real.exp (lam i * t) * Real.exp (ε * d i * t)
        from by rw [← Real.exp_add]; congr 1; ring]; ring
    rw [hdiff_eq, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hlam_exp : Real.exp (lam i * t) ≤ Real.exp (|lam i| * b) := Real.exp_le_exp.mpr
      ((le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg ht0]; gcongr))
    have hexp_u : Real.exp |ε * d i * t| ≤ Real.exp (|d i| * b) := Real.exp_le_exp.mpr (by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0]
      calc |ε| * |d i| * t ≤ 1 * |d i| * b := by gcongr
        _ = |d i| * b := by ring)
    have hdt : (d i * t) ^ 2 ≤ (d i * b) ^ 2 := by
      rw [← sq_abs (d i * t), ← sq_abs (d i * b)]
      have habs_dt : |d i * t| ≤ |d i * b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hb.le]; gcongr
      gcongr
    have hrem2 : |Real.exp (ε * d i * t) - 1 - ε * d i * t| ≤
        (d i * b) ^ 2 * Real.exp (|d i| * b) * ε ^ 2 := by
      calc |Real.exp (ε * d i * t) - 1 - ε * d i * t| ≤
            (ε * d i * t) ^ 2 * Real.exp |ε * d i * t| := abs_exp_sub_one_sub_le _
        _ = (d i * t) ^ 2 * Real.exp |ε * d i * t| * ε ^ 2 := by ring
        _ ≤ (d i * b) ^ 2 * Real.exp (|d i| * b) * ε ^ 2 := by gcongr
    have hrem1 : |ε| * |Real.exp (ε * d i * t) - 1| ≤
        (|d i| * b) * Real.exp (|d i| * b) * ε ^ 2 := by
      calc |ε| * |Real.exp (ε * d i * t) - 1| ≤
            |ε| * (|ε * d i * t| * Real.exp |ε * d i * t|) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_one_le _) (abs_nonneg ε)
        _ = |d i| * t * Real.exp |ε * d i * t| * ε ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht0, ← sq_abs ε, sq]; ring
        _ ≤ |d i| * b * Real.exp (|d i| * b) * ε ^ 2 := by gcongr
    calc |a i * Real.exp (lam i * t) * (Real.exp (ε * d i * t) - 1 - ε * d i * t) +
          ε * c i * Real.exp (lam i * t) * (Real.exp (ε * d i * t) - 1)| ≤
          |a i| * Real.exp (lam i * t) * |Real.exp (ε * d i * t) - 1 - ε * d i * t| +
            |c i| * Real.exp (lam i * t) * (|ε| * |Real.exp (ε * d i * t) - 1|) := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _)]; ring
      _ ≤ |a i| * Real.exp (|lam i| * b) * ((d i * b) ^ 2 * Real.exp (|d i| * b) * ε ^ 2) +
            |c i| * Real.exp (|lam i| * b) * ((|d i| * b) * Real.exp (|d i| * b) * ε ^ 2) := by
          gcongr
      _ = (|a i| * Real.exp (|lam i| * b) * (d i * b) ^ 2 * Real.exp (|d i| * b) + |c i| *
            Real.exp (|lam i| * b) * (|d i| * b) * Real.exp (|d i| * b)) * ε ^ 2 := by ring
  have hcut_margin : ∀ q : Fin r, ∃ δq > 0,
      ∀ t ∈ Set.Icc (p q.succ.castSucc - δq) (p q.succ.castSucc + δq),
        t ∈ Set.Icc 0 b → |g t| ≤ E - η / 2 := fun q ↦ by
    let xq := p q.succ.castSucc
    have hxq_mem : xq ∈ Set.Icc 0 b :=
      ⟨hp0 ▸ (hp.monotone (Fin.zero_le _)).trans le_rfl,
       hpL ▸ le_rfl.trans (hp.monotone (Fin.le_last _))⟩
    have hgxq_abs : |g xq| ≤ E - η := by
      have hleft := hsub_margin q.castSucc xq
        (right_mem_Icc.mpr (hp.monotone (Fin.castSucc_le_succ _)))
      have hright := hsub_margin q.succ xq
        (left_mem_Icc.mpr (hp.monotone (Fin.castSucc_le_succ _)))
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ] at hleft hright
      have hneg_right : -(σ * ((-1 : ℝ) ^ (q : ℕ)) * g xq) ≤ E - η := by linarith
      rcases neg_one_pow_eq_or ℝ (q : ℕ) with h | h <;> rcases hσ with rfl | rfl <;>
        simp only [h, one_mul, neg_mul, mul_one, mul_neg] at hleft hneg_right <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases Metric.continuousOn_iff.mp hg_cont xq hxq_mem (η / 2) (half_pos hη) with
      ⟨δq, hδq, hball⟩
    refine ⟨δq / 2, half_pos hδq, fun t ht ht0b ↦ ?_⟩
    have hgt : |g t - g xq| < η / 2 := by
      simpa [Real.dist_eq] using hball t ht0b
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    linarith [abs_sub_abs_le_abs_sub (g t) (g xq)]
  choose δ_cut hδ_cut_pos hδ_cut_bound using hcut_margin
  let step_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun m : Fin (r + 1) ↦ (p m.succ - p m.castSucc) / 3
  have hstep_min_pos : 0 < step_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦
      div_pos (sub_pos.mpr (hp (Fin.castSucc_lt_succ))) (by norm_num)
  let δ : ℝ := if hr0 : r = 0 then step_min else min step_min
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hr0⟩⟩) δ_cut)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hr0
    · exact hstep_min_pos
    · exact lt_min hstep_min_pos ((Finset.lt_inf'_iff _).mpr fun q _ ↦ hδ_cut_pos q)
  let J_left : Fin (r + 1) → ℝ := fun m ↦ if (m : ℕ) = 0 then 0 else p m.castSucc + δ
  let J_right : Fin (r + 1) → ℝ := fun m ↦ if (m : ℕ) = r then b else p m.succ - δ
  have hJ_le : ∀ m : Fin (r + 1), J_left m ≤ J_right m := fun m ↦ by
    have hδ_le_step : δ ≤ step_min := by
      dsimp only [δ]; split_ifs; · exact le_rfl
      · exact min_le_left _ _
    have hδ_step : δ ≤ (p m.succ - p m.castSucc) / 3 :=
      hδ_le_step.trans (Finset.inf'_le _ (Finset.mem_univ m))
    dsimp only [J_left, J_right]; split_ifs with hm0 hmr hmr
    · exact hb.le
    · have hp0' : p m.castSucc = 0 := by rw [show m.castSucc = 0 from Fin.ext hm0, hp0]
      linarith [hp.monotone (Fin.castSucc_le_succ m)]
    · have hpb' : p m.succ = b := by
        rw [show m.succ = Fin.last (r + 1) from by ext; simp [hmr], hpL]
      linarith [hp.monotone (Fin.castSucc_le_succ m)]
    · linarith
  have hJ_sub : ∀ m : Fin (r + 1),
      Set.Icc (J_left m) (J_right m) ⊆ Set.Icc (p m.castSucc) (p m.succ) := fun m t ht ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [J_left] at ht; split_ifs at ht with hm0
      · rw [show m.castSucc = 0 from Fin.ext hm0, hp0]; exact ht.1
      · linarith [ht.1]
    · dsimp only [J_right] at ht; split_ifs at ht with hmr
      · rw [show m.succ = Fin.last (r + 1) from by ext; simp [hmr], hpL]; exact ht.2
      · linarith [ht.2]
  have hκ_each : ∀ m : Fin (r + 1), ∃ κm > 0,
      ∀ t ∈ Set.Icc (J_left m) (J_right m), κm ≤ (-σ) * ((-1 : ℝ) ^ (m : ℕ)) * w t := fun m ↦ by
    let hm_fn : ℝ → ℝ := fun t ↦ (-σ) * ((-1 : ℝ) ^ (m : ℕ)) * w t
    rcases isCompact_Icc.exists_isMinOn ⟨J_left m, left_mem_Icc.mpr (hJ_le m)⟩
      (continuousOn_const.mul hw_cont.continuousOn) with ⟨tm, htm_mem, htm_min⟩
    have htm_pos : 0 < hm_fn tm := by
      refine hw_pos m tm (hJ_sub m htm_mem) fun q heq ↦ ?_
      have h1 := htm_mem.1; have h2 := htm_mem.2; have hm2 := m.2; have hq2 := q.2
      dsimp only [J_left, J_right] at h1 h2
      by_cases hmq1 : (m : ℕ) = q.succ
      · simp only [Fin.val_succ] at hmq1; have hm_ne0 : (m : ℕ) ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hm_ne0 h).elim)] at h1
        rw [show m.castSucc = q.succ.castSucc from by ext; simp [hmq1]] at h1; linarith
      · by_cases hmq2 : (m : ℕ) = (q : ℕ)
        · have hm_ner : (m : ℕ) ≠ r := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hm_ner h).elim)] at h2
          rw [show m.succ = q.succ.castSucc from by ext; simp [hmq2]] at h2; linarith
        · simp only [Fin.val_succ] at hmq1
          have hsub := hJ_sub m htm_mem; rw [heq] at hsub
          rcases (by omega : (q : ℕ) + 1 < (m : ℕ) ∨ (m : ℕ) + 1 < (q : ℕ) + 1) with hlt | hgt
          · have hlt_p : p q.succ.castSucc < p m.castSucc := hp (Fin.mk_lt_mk.mpr hlt)
            linarith [hsub.1]
          · have hgt_p : p m.succ < p q.succ.castSucc := hp (Fin.mk_lt_mk.mpr hgt)
            linarith [hsub.2]
    exact ⟨hm_fn tm, htm_pos, fun t ht ↦ htm_min ht⟩
  choose κ_vec hκ_pos hκ_le using hκ_each
  let κ : ℝ := Finset.univ.inf' Finset.univ_nonempty κ_vec
  have hκ : 0 < κ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hκ_pos m
  let ε : ℝ := min 1 (min (η / (4 * (W + C + 1))) (κ / (2 * (C + 1))))
  have hε_pos : 0 < ε :=
    lt_min zero_lt_one (lt_min (div_pos hη (by positivity)) (div_pos hκ (by positivity)))
  have hε_abs1 : |ε| ≤ 1 := by rw [abs_of_pos hε_pos]; exact min_le_left _ _
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_WC : ε * W + C * ε ^ 2 ≤ η / 4 := by
    have hε1 : ε ≤ η / (4 * (W + C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have hmul : ε * (4 * (W + C + 1)) ≤ η := (le_div_iff₀ (by positivity)).mp hε1
    nlinarith
  have hε_Cκ : C * ε ≤ κ / 2 := by
    have hε2 : ε ≤ κ / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : ε * (2 * (C + 1)) ≤ κ := (le_div_iff₀ (by positivity)).mp hε2
    nlinarith
  refine ⟨Z_eps ε, hZ_mem ε, ?_⟩
  rcases exists_abs_eq_uniformIntervalNorm hb.le (hF.sub (hZ_cont ε).continuousOn) with
    ⟨t, ht, hsup_eq⟩
  change |F t - Z_eps ε t| = uniformIntervalNorm (fun t ↦ F t - Z_eps ε t) 0 b at hsup_eq
  rw [← hsup_eq]
  have hrem : |Z_eps ε t - (Y t + ε * w t)| ≤ C * ε ^ 2 := hTaylor hε_abs1 ht
  have hw_abs : |w t| ≤ W := abs_le_uniformIntervalNorm hw_cont.continuousOn ht
  by_cases hnear : ∃ q : Fin r, t ∈ Set.Icc (p q.succ.castSucc - δ) (p q.succ.castSucc + δ)
  · rcases hnear with ⟨q, htq⟩
    have hr0 : r ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt q.2)
    have hδ_le_q : δ ≤ δ_cut q := by
      simp only [δ, hr0, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ q))
    have hg_near : |g t| ≤ E - η / 2 :=
      hδ_cut_bound q t ⟨by linarith [htq.1], by linarith [htq.2]⟩ ht
    have hdecomp : F t - Z_eps ε t = g t - ε * w t - (Z_eps ε t - (Y t + ε * w t)) := by
      dsimp only [g]; ring
    calc |F t - Z_eps ε t| ≤ |g t - ε * w t| + |Z_eps ε t - (Y t + ε * w t)| := by
          rw [hdecomp]; exact abs_sub _ _
      _ ≤ (|g t| + |ε * w t|) + C * ε ^ 2 := add_le_add (abs_sub _ _) hrem
      _ = |g t| + (ε * |w t| + C * ε ^ 2) := by rw [abs_mul, abs_of_pos hε_pos]; ring
      _ ≤ (E - η / 2) + (ε * W + C * ε ^ 2) := by gcongr
      _ < E := by linarith
  · push Not at hnear
    have hex_m : ∃ m : Fin (r + 1), t ∈ Set.Icc (J_left m) (J_right m) := by
      have hfind : ∀ (s : ℕ) (hs : s ≤ r),
          t ≤ p ⟨s + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hs)⟩ →
          ∃ m : Fin (r + 1), t ∈ Set.Icc (J_left m) (J_right m) := by
        intro s hs hts; induction s with
        | zero =>
          refine ⟨0, by simp [J_left, ht.1], ?_⟩
          dsimp only [J_right]; split_ifs with hr0
          · exact ht.2
          · have hq0 := hnear ⟨0, Nat.pos_of_ne_zero fun h ↦ hr0 h.symm⟩
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq0
            change t < p ⟨1, _⟩ - δ ∨ p ⟨1, _⟩ + δ < t at hq0
            rcases hq0 with hlt1 | hgt2; · exact hlt1.le
            · linarith
        | succ s ihs =>
          by_cases hprev :
              t ≤ p ⟨s + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_of_succ_le hs))⟩
          · exact ihs (Nat.le_of_succ_le hs) hprev
          · push Not at hprev
            have hq_s := hnear ⟨s, hs⟩
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq_s
            have hleft_s : p ⟨s + 1, by omega⟩ + δ ≤ t := by
              rcases hq_s with hlt1 | hgt2
              · have hlt1' : t < p ⟨s + 1, by omega⟩ - δ := hlt1; linarith
              · exact le_of_lt hgt2
            refine ⟨⟨s + 1, Nat.succ_lt_succ hs⟩, ?_, ?_⟩
            · dsimp only [J_left]
              rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h)]; exact hleft_s
            · dsimp only [J_right]; split_ifs with hsr
              · exact ht.2
              · have hq_s1 := hnear ⟨s + 1, by have hne : s + 1 ≠ r := fun h ↦ hsr h; omega⟩
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq_s1
                change t < p ⟨s + 2, _⟩ - δ ∨ p ⟨s + 2, _⟩ + δ < t at hq_s1
                rcases hq_s1 with hlt1 | hgt2; · exact hlt1.le
                · linarith
      refine hfind r le_rfl ?_
      have hlast_eq : (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) = Fin.last (r + 1) := rfl
      rw [hlast_eq, hpL]; exact ht.2
    rcases hex_m with ⟨m, htm⟩
    let sm : ℝ := σ * ((-1 : ℝ) ^ (m : ℕ))
    have hsm_sign : sm = 1 ∨ sm = -1 := by
      rcases neg_one_pow_eq_or ℝ (m : ℕ) with h | h <;> rcases hσ with rfl | rfl <;> simp [sm, h]
    have hsm_abs : |sm| = 1 := by rcases hsm_sign with h | h <;> simp [h]
    have hsm_w_neg : κ ≤ -(sm * w t) := by
      have h1 := (Finset.inf'_le κ_vec (Finset.mem_univ m)).trans (hκ_le m t htm)
      have h2 : (-σ) * ((-1 : ℝ) ^ (m : ℕ)) * w t = -(sm * w t) := by dsimp only [sm]; ring
      linarith
    have hsm_g_margin : sm * g t ≤ E - η := hsub_margin m t (hJ_sub m htm)
    have hsm_g_low : -(sm * g t) ≤ E := by
      calc -(sm * g t) ≤ |-(sm * g t)| := le_abs_self _
        _ = |g t| := by rw [abs_neg, abs_mul, hsm_abs, one_mul]
        _ ≤ E := abs_le_uniformIntervalNorm hg_cont ht
    have hrem_sm : |sm * (Z_eps ε t - (Y t + ε * w t))| ≤ C * ε ^ 2 := by
      rw [abs_mul, hsm_abs, one_mul]; exact hrem
    have hrem_bounds := abs_le.mp hrem_sm
    have hdecomp : sm * (F t - Z_eps ε t) =
        sm * g t - ε * (sm * w t) - sm * (Z_eps ε t - (Y t + ε * w t)) := by
      dsimp only [g]; ring
    have h1a : -(sm * w t) ≤ W :=
      (le_abs_self _).trans ((abs_neg _).trans_le ((abs_mul _ _).trans_le
        (by rw [hsm_abs, one_mul]; exact hw_abs)))
    have h1u : -(ε * (sm * w t)) ≤ ε * W := by linarith [mul_le_mul_of_nonneg_left h1a hε_pos.le]
    have hupper : sm * (F t - Z_eps ε t) < E := by linarith [hdecomp, hrem_bounds.1]
    have h1l : ε * κ ≤ ε * (-(sm * w t)) := mul_le_mul_of_nonneg_left hsm_w_neg hε_pos.le
    have h2l : C * ε ^ 2 ≤ ε * (κ / 2) := by linarith [mul_le_mul_of_nonneg_right hε_Cκ hε_pos.le]
    have hlower : -(sm * (F t - Z_eps ε t)) < E := by
      linarith [hdecomp, hrem_bounds.2, mul_pos hε_pos hκ]
    rw [show |F t - Z_eps ε t| = |sm * (F t - Z_eps ε t)| from by rw [abs_mul, hsm_abs, one_mul]]
    exact abs_lt.mpr ⟨by linarith, hupper⟩

/-- **Braess–Rice–Kammler Chebyshev Alternation Theorem for Real Exponential Sums**:
Let `0 < b`, `F : ℝ → ℝ` be continuous on `[0, b]`, `1 ≤ k ≤ n`, and
`Y(t) = ∑_{i=1}^k a_i e^{λ_i t}` with `λ_1 < ⋯ < λ_k` and `a_i ≠ 0` for all `i`.
Then `Y` is the unique best uniform approximation to `F` from `ExponentialSumSpace n` on `[0, b]`
if and only if `F - Y` equioscillates at `n + k + 1` strictly increasing nodes in `[0, b]`. -/
theorem uniqueBestUniformApprox_exponentialSumSpace_iff {b : ℝ} (hb : 0 < b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 b))
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0) :
    IsUniqueBestUniformApprox (ExponentialSumSpace n) F
        (fun t ↦ ∑ i, a i * Real.exp (lam i * t)) 0 b ↔
      AlternatesAtLeast (n + k) (fun t ↦ F t - ∑ i, a i * Real.exp (lam i * t)) 0 b := by
  refine ⟨?_, uniqueBestUniformApprox_of_alternatesAtLeast hF hkn a lam⟩
  intro huniq; by_contra hnot
  let Y : ℝ → ℝ := fun t ↦ ∑ i, a i * Real.exp (lam i * t)
  let g : ℝ → ℝ := fun t ↦ F t - Y t
  let E : ℝ := uniformIntervalNorm g 0 b
  have hY_cont : Continuous Y :=
    (ContDiff.sum (𝕜 := ℝ) (n := ∞) fun i _ ↦
      contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).continuous
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := hF.sub hY_cont.continuousOn
  have hE_ne_zero : E ≠ 0 := by
    intro hE0
    have hg0 : ∀ t ∈ Set.Icc 0 b, g t = 0 := (uniformIntervalNorm_eq_zero_iff hg_cont).mp hE0
    apply hnot
    let t_grid : Fin (n + k + 1) → ℝ := fun j ↦ (j : ℝ) / ((n + k : ℕ) : ℝ) * b
    have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_mem : ∀ j : Fin (n + k + 1), t_grid j ∈ Set.Icc 0 b := by
      intro j; dsimp only [t_grid]
      refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hnk_pos.le) hb.le, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hnk_pos]
      have hj_le : ((j : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)
      nlinarith
    refine ⟨t_grid, 1, Or.inl rfl, fun i j hij ↦ mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hnk_pos) hb, ht_mem, fun j ↦ ?_⟩
    change 1 * ((-1 : ℝ) ^ (j : ℕ)) * g (t_grid j) = E
    rw [hg0 (t_grid j) (ht_mem j), hE0]; ring
  have hE_pos : 0 < E := lt_of_le_of_ne (uniformIntervalNorm_nonneg g 0 b) (Ne.symm hE_ne_zero)
  rcases exists_chebyshev_partition hb hE_pos hg_cont rfl hnot with
    ⟨r, σ, p, hr, hσ, hp, hp0, hpL, hpart⟩
  rcases exists_strictly_better_exp_sum hb hF hk hkn hlam ha hr hσ hp hp0 hpL hpart with
    ⟨Z, hZ_mem, hZ_lt⟩
  exact absurd (huniq.1.2 Z hZ_mem) hZ_lt.not_ge

/-- Canonical `NormedSpace.metricProjSet` formulation of the Braess–Rice–Kammler Chebyshev
alternation theorem on `C(Set.Icc 0 b, ℝ)`. -/
theorem metricProjSet_exponentialSumSubspaceOn_eq_singleton_iff {b : ℝ} (hb : 0 < b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 b))
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0) :
    let Y : ℝ → ℝ := fun t ↦ ∑ i, a i * Real.exp (lam i * t)
    NormedSpace.metricProjSet (exponentialSumSubspaceOn n 0 b)
        ⟨(Set.Icc 0 b).domRestrict F, hF.domRestrict⟩ =
      {⟨(Set.Icc 0 b).domRestrict Y, (Continuous.continuousOn (by continuity)).domRestrict⟩} ↔
      AlternatesAtLeast (n + k) (fun t ↦ F t - Y t) 0 b := by
  intro Y
  have hY_cont : ContinuousOn Y (Set.Icc 0 b) := Continuous.continuousOn (by continuity)
  have hY_mem : Y ∈ ExponentialSumSpace n := mem_exponentialSumSpace_of_sum_exp hkn a lam
  rw [← isUniqueBestUniformApprox_iff_metricProjSet_eq_singleton hb.le hF hY_cont hY_mem]
  exact uniqueBestUniformApprox_exponentialSumSpace_iff hb hF hk hkn hlam ha

/-- Canonical `NormedSpace.metricProjSet` formulation of the Braess–Rice–Kammler Chebyshev
alternation theorem directly for `f : C(Set.Icc 0 b, ℝ)`. -/
theorem metricProjSet_exponentialSumSubspaceOn_eq_singleton_iff' {b : ℝ} (hb : 0 < b)
    (f : C(Set.Icc 0 b, ℝ)) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0) :
    let Y : ℝ → ℝ := fun t ↦ ∑ i, a i * Real.exp (lam i * t)
    NormedSpace.metricProjSet (exponentialSumSubspaceOn n 0 b) f =
      {⟨(Set.Icc 0 b).domRestrict Y, (Continuous.continuousOn (by continuity)).domRestrict⟩} ↔
      AlternatesAtLeast (n + k)
        (fun t ↦ Function.extend Subtype.val f 0 t - Y t) 0 b := by
  intro Y
  let F : ℝ → ℝ := Function.extend Subtype.val f 0
  have hrestr : (Set.Icc 0 b).domRestrict F = f := by
    funext t; exact Subtype.val_injective.extend_apply f 0 t
  have hF : ContinuousOn F (Set.Icc 0 b) :=
    continuousOn_iff_continuous_domRestrict.mpr (by rw [hrestr]; exact f.continuous)
  have hf_eq : (⟨(Set.Icc 0 b).domRestrict F, hF.domRestrict⟩ : C(Set.Icc 0 b, ℝ)) = f :=
    ContinuousMap.ext fun t ↦ Subtype.val_injective.extend_apply f 0 t
  simpa [hf_eq] using
    metricProjSet_exponentialSumSubspaceOn_eq_singleton_iff hb hF hk hkn hlam ha

/-- Concrete example: the constant `1 = ∑ i : Fin 1, 1 * exp(0 * t)` is the unique best uniform
approximation in `ExponentialSumSpace 1` to `F(t) = 1 + cos(2π t)` on `[0, 1]`. -/
theorem isUniqueBestUniformApprox_const_one_cos :
    IsUniqueBestUniformApprox (ExponentialSumSpace 1)
      (fun t ↦ 1 + Real.cos (2 * Real.pi * t)) (fun _ ↦ 1) 0 1 := by
  have hF : ContinuousOn (fun t ↦ 1 + Real.cos (2 * Real.pi * t)) (Set.Icc 0 1) :=
    (continuous_const.add
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have heq : (fun _ : ℝ ↦ (1 : ℝ)) = fun t ↦ ∑ _ : Fin 1, (1 : ℝ) * Real.exp ((0 : ℝ) * t) := by
    ext t; simp
  rw [heq, uniqueBestUniformApprox_exponentialSumSpace_iff zero_lt_one hF le_rfl le_rfl
    (fun i j hij ↦ absurd hij (by fin_cases i; fin_cases j; exact lt_irrefl _))
    (fun _ ↦ one_ne_zero)]
  have hnorm : uniformIntervalNorm
      (fun t ↦ (1 + Real.cos (2 * Real.pi * t)) -
        ∑ _ : Fin 1, (1 : ℝ) * Real.exp ((0 : ℝ) * t)) 0 1 = 1 := by
    refine le_antisymm (uniformIntervalNorm_le zero_le_one fun t _ ↦ ?_) ?_
    · simpa using Real.abs_cos_le_one (2 * Real.pi * t)
    · have h0 := abs_le_uniformIntervalNorm
        (F := fun t ↦ (1 + Real.cos (2 * Real.pi * t)) -
          ∑ _ : Fin 1, (1 : ℝ) * Real.exp ((0 : ℝ) * t)) (a := 0) (b := 1)
        (hF.sub (Continuous.continuousOn (by fun_prop))) ⟨le_rfl, zero_le_one⟩
      simpa using h0
  refine ⟨![0, 1 / 2, 1], 1, Or.inl rfl, fun i j hij ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num
  · fin_cases j <;> simp
    norm_num
  · rw [hnorm]; fin_cases j <;>
      simp [Real.cos_two_pi, show (2 : ℝ) * Real.pi * 2⁻¹ = Real.pi by ring]

/-- Sharpness counterexample: `2`-point (`1`-alternation) oscillation of `F(t) = 1 + cos(π t)`
around `Y = 1` on `[0, 1]` does not suffice for `Y` to be the unique best uniform approximation in
`ExponentialSumSpace 1`. -/
theorem not_uniqueBestUniformApprox_one_alternation :
    ¬ IsUniqueBestUniformApprox (ExponentialSumSpace 1)
      (fun t ↦ 1 + Real.cos (Real.pi * t)) (fun _ ↦ 1) 0 1 := by
  have hF : ContinuousOn (fun t ↦ 1 + Real.cos (Real.pi * t)) (Set.Icc 0 1) :=
    (continuous_const.add
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have heq : (fun _ : ℝ ↦ (1 : ℝ)) = fun t ↦ ∑ _ : Fin 1, (1 : ℝ) * Real.exp ((0 : ℝ) * t) := by
    ext t; simp
  rw [heq, uniqueBestUniformApprox_exponentialSumSpace_iff zero_lt_one hF le_rfl le_rfl
    (fun i j hij ↦ absurd hij (by fin_cases i; fin_cases j; exact lt_irrefl _))
    (fun _ ↦ one_ne_zero)]
  rintro ⟨t, σ, hσ, ht, ht_mem, ht_eq⟩
  have hnorm : uniformIntervalNorm
      (fun t ↦ (1 + Real.cos (Real.pi * t)) -
        ∑ _ : Fin 1, (1 : ℝ) * Real.exp ((0 : ℝ) * t)) 0 1 = 1 := by
    refine le_antisymm (uniformIntervalNorm_le zero_le_one fun t _ ↦ ?_) ?_
    · simpa using Real.abs_cos_le_one (Real.pi * t)
    · have h0 := abs_le_uniformIntervalNorm
        (F := fun t ↦ (1 + Real.cos (Real.pi * t)) -
          ∑ _ : Fin 1, (1 : ℝ) * Real.exp ((0 : ℝ) * t)) (a := 0) (b := 1)
        (hF.sub (Continuous.continuousOn (by fun_prop))) ⟨le_rfl, zero_le_one⟩
      simpa using h0
  have hval : ∀ j : Fin 3, Real.cos (Real.pi * t j) = σ * ((-1 : ℝ) ^ (j : ℕ)) := fun j ↦ by
    have hj := ht_eq j
    have hnorm' := hnorm
    simp only [Fin.sum_univ_one, zero_mul, Real.exp_zero, mul_one, add_sub_cancel_left]
      at hnorm' hj
    rw [hnorm'] at hj
    have hsq : (σ * (-1 : ℝ) ^ (j : ℕ)) * (σ * (-1 : ℝ) ^ (j : ℕ)) = 1 := by
      rcases hσ with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ (j : ℕ) with h | h <;> simp [h]
    calc Real.cos (Real.pi * t j)
        = (σ * (-1 : ℝ) ^ (j : ℕ)) * ((σ * (-1 : ℝ) ^ (j : ℕ)) * Real.cos (Real.pi * t j)) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = σ * (-1 : ℝ) ^ (j : ℕ) := by rw [hj, mul_one]
  have ht1_pos : 0 < t 1 := lt_of_le_of_lt (ht_mem 0).1 (ht (by decide : (0 : Fin 3) < 1))
  have ht1_lt : t 1 < 1 := lt_of_lt_of_le (ht (by decide : (1 : Fin 3) < 2)) (ht_mem 2).2
  have hcos_strict : |Real.cos (Real.pi * t 1)| < 1 := by
    have h1 : 0 < Real.pi * t 1 := mul_pos Real.pi_pos ht1_pos
    have h2 : Real.pi * t 1 < Real.pi := by nlinarith [Real.pi_pos]
    have hlt1 : Real.cos (Real.pi * t 1) < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2.le⟩ h1
    have hgt1 : -1 < Real.cos (Real.pi * t 1) := by
      simpa [Real.cos_pi] using
        Real.strictAntiOn_cos ⟨h1.le, h2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ h2
    exact abs_lt.mpr ⟨hgt1, hlt1⟩
  have h1 := hval 1
  rcases hσ with rfl | rfl <;> simp only [Fin.val_one, pow_one, mul_neg, mul_one,
    neg_neg] at h1 <;> rw [h1] at hcos_strict <;> norm_num at hcos_strict

end ExponentialSumApprox
