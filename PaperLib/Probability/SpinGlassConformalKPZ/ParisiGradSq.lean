module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiFirstVar

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euler-Lagrange Optimality and Abel-Sum Limit at Parisi Minimizers

Extracts subsequential Lipschitz monotone limits `u` of `parisiPullbackGradSq` via rational
compactness, passes the first-variation expansion to the limit for any minimizer `ζ₀` of
`parisiFunctional β h`, proves `u q = q` `ζ₀`-a.e. on `(0, 1]` via pushforward tests, and
deduces convergence of `parisiDyadicDt` at `t = (β p)^2`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section GradSqSubseq

/-- Piecewise-constant extension of `parisiPullbackGradSq β ζ n k h` to `ℝ`. -/
noncomputable def gradSqGrid (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (h q : ℝ) : ℝ :=
  parisiPullbackGradSq β ζ n (min ⌊max q 0 * (2 : ℝ) ^ n⌋₊ (2 ^ n)) h

lemma gradSqGrid_def (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (h q : ℝ) :
    gradSqGrid β ζ n h q =
      parisiPullbackGradSq β ζ n (min ⌊max q 0 * (2 : ℝ) ^ n⌋₊ (2 ^ n)) h := rfl

lemma gradSqGrid_grid_eq (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (h : ℝ)
    {k : ℕ} (hk : k ≤ 2 ^ n) :
    gradSqGrid β ζ n h ((k : ℝ) / (2 : ℝ) ^ n) = parisiPullbackGradSq β ζ n k h := by
  have hnn : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
  have hmul : max ((k : ℝ) / (2 : ℝ) ^ n) 0 * (2 : ℝ) ^ n = (k : ℝ) := by
    rw [max_eq_left hnn, div_mul_cancel₀ _ (by positivity)]
  rw [gradSqGrid_def, hmul, Nat.floor_natCast, min_eq_left hk]

lemma gradSqGrid_nonneg (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (h q : ℝ) :
    0 ≤ gradSqGrid β ζ n h q :=
  parisiPullbackGradSq_nonneg β ζ n _ h

lemma gradSqGrid_le_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (h q : ℝ) :
    gradSqGrid β ζ n h q ≤ 1 :=
  parisiPullbackGradSq_le_one hβ ζ n _ h

lemma monotoneOn_gradSqGrid {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (h : ℝ) :
    MonotoneOn (gradSqGrid β ζ n h) (Set.Icc 0 1) := by
  intro q₁ _ q₂ _ hq12
  have hfloor : min ⌊max q₁ 0 * (2 : ℝ) ^ n⌋₊ (2 ^ n) ≤
      min ⌊max q₂ 0 * (2 : ℝ) ^ n⌋₊ (2 ^ n) :=
    min_le_min_right (2 ^ n) (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (max_le_max_right 0 hq12) (by positivity)))
  have hs := (parisiPullbackGradSq_sub_le hβ ζ n hfloor (min_le_right _ _) h).1
  dsimp only [gradSqGrid]; linarith

lemma abs_gradSqGrid_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (h : ℝ) {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) :
    |gradSqGrid β ζ n h q₁ - gradSqGrid β ζ n h q₂| ≤
      parisiCovBound (pSpinCovDeriv β 1) * pSpinCovSecondDeriv β 1 * |q₁ - q₂| +
        parisiCovBound (pSpinCovDeriv β 1) * pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n := by
  let V := pSpinCovDeriv β 1
  let L := parisiCovBound V * pSpinCovSecondDeriv β 1
  have hL0 : 0 ≤ L :=
    mul_nonneg (parisiCovBound_nonneg V) (pSpinCovSecondDeriv_nonneg zero_le_one)
  have hle_case : ∀ {a b : ℝ},
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      gradSqGrid β ζ n h b - gradSqGrid β ζ n h a ≤ L * (b - a) + L / (2 : ℝ) ^ n := by
    intro a b ha hb hab
    let ka := min ⌊max a 0 * (2 : ℝ) ^ n⌋₊ (2 ^ n)
    let kb := min ⌊max b 0 * (2 : ℝ) ^ n⌋₊ (2 ^ n)
    have hka_kb : ka ≤ kb :=
      min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_right
        (max_le_max_right 0 hab) (by positivity)))
    have hkb_le : kb ≤ 2 ^ n := min_le_right _ _
    have hka_le : ka ≤ 2 ^ n := hka_kb.trans hkb_le
    have hs := (parisiPullbackGradSq_sub_le hβ ζ n hka_kb hkb_le h).2
    let qa : ℝ := (ka : ℝ) / (2 : ℝ) ^ n
    let qb : ℝ := (kb : ℝ) / (2 : ℝ) ^ n
    have hqa0 : 0 ≤ qa := by positivity
    have hqab : qa ≤ qb := by dsimp only [qa, qb]; gcongr
    have hqb1 : qb ≤ 1 := by
      dsimp only [qb]; rw [div_le_one (by positivity)]; exact_mod_cast hkb_le
    have hd := pSpinCovDeriv_sub_le_secondDeriv_mul hβ hqa0 hqab hqb1
    have hqb_le_b : qb ≤ b := by
      dsimp only [qb, kb]
      rw [div_le_iff₀ (by positivity)]
      exact ((Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (mul_nonneg (le_max_right b (0 : ℝ))
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)))).trans_eq
        (by rw [max_eq_left hb.1])
    have hfloor_a : ⌊max a 0 * (2 : ℝ) ^ n⌋₊ ≤ 2 ^ n := by
      rw [max_eq_left ha.1]
      exact Nat.floor_le_of_le (show a * (2 : ℝ) ^ n ≤ (2 ^ n : ℕ) by
        push_cast; nlinarith [ha.2, show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity])
    have hka_eq : ka = ⌊a * (2 : ℝ) ^ n⌋₊ := by
      dsimp only [ka]; rw [max_eq_left ha.1, min_eq_left]; rwa [← max_eq_left ha.1]
    have ha_lt_qa : a - 1 / (2 : ℝ) ^ n < qa := by
      have hlt : a * (2 : ℝ) ^ n < (ka : ℝ) + 1 := by
        rw [hka_eq]; exact Nat.lt_floor_add_one _
      dsimp only [qa]
      have hsum : (ka : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n =
          ((ka : ℝ) + 1) / (2 : ℝ) ^ n := by ring
      rw [sub_lt_iff_lt_add, hsum, lt_div_iff₀ (by positivity)]
      exact hlt
    have hqdiff : qb - qa ≤ (b - a) + 1 / (2 : ℝ) ^ n := by linarith
    calc gradSqGrid β ζ n h b - gradSqGrid β ζ n h a
        ≤ parisiCovBound V * (pSpinCovDeriv β qb - pSpinCovDeriv β qa) := hs
      _ ≤ parisiCovBound V * (pSpinCovSecondDeriv β 1 * (qb - qa)) :=
          mul_le_mul_of_nonneg_left hd (parisiCovBound_nonneg V)
      _ = L * (qb - qa) := by dsimp only [L]; ring
      _ ≤ L * ((b - a) + 1 / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hqdiff hL0
      _ = L * (b - a) + L / (2 : ℝ) ^ n := by ring
  rcases le_total q₁ q₂ with hle | hle
  · have hnn := sub_nonneg.mpr (monotoneOn_gradSqGrid hβ ζ n h hq₁ hq₂ hle)
    rw [abs_sub_comm (gradSqGrid β ζ n h q₁), abs_of_nonneg hnn,
      abs_sub_comm q₁ q₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hle_case hq₁ hq₂ hle
  · have hnn := sub_nonneg.mpr (monotoneOn_gradSqGrid hβ ζ n h hq₂ hq₁ hle)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hle_case hq₂ hq₁ hle

private lemma abs_clamp01_sub_le (a b : ℝ) :
    |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  have h1 : ∀ x y : ℝ, min 1 (max 0 x) - min 1 (max 0 y) ≤ |x - y| := fun x y ↦ by
    have hmax : max 0 x ≤ max 0 y + |x - y| :=
      max_le (le_add_of_le_of_nonneg (le_max_left 0 y) (abs_nonneg _))
        (by linarith [le_max_right 0 y, le_abs_self (x - y)])
    have hmin : min 1 (max 0 x) ≤ min 1 (max 0 y) + |x - y| := by
      rcases le_total 1 (max 0 y) with hy | hy
      · rw [min_eq_left hy]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
      · rw [min_eq_right hy]
        exact (min_le_right _ _).trans hmax
    linarith
  exact abs_le.mpr ⟨by linarith [h1 b a, abs_sub_comm a b], h1 a b⟩

lemma exists_subseq_tendsto_gradSqGrid {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (h : ℝ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℝ → ℝ,
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      MonotoneOn u (Set.Icc 0 1) ∧
      (∀ x y, |u x - u y| ≤
        parisiCovBound (pSpinCovDeriv β 1) * pSpinCovSecondDeriv β 1 * |x - y|) ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |gradSqGrid β ζ (ψ (φ k)) h x - u x| < ε) := by
  let Q01 := {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1}
  let L := parisiCovBound (pSpinCovDeriv β 1) * pSpinCovSecondDeriv β 1
  have hL0 : 0 ≤ L :=
    mul_nonneg (parisiCovBound_nonneg _) (pSpinCovSecondDeriv_nonneg zero_le_one)
  let seq : ℕ → (Q01 → Set.Icc (0 : ℝ) 1) := fun k q ↦
    ⟨gradSqGrid β ζ (ψ k) h (q.1 : ℝ),
      gradSqGrid_nonneg β ζ (ψ k) h _, gradSqGrid_le_one hβ ζ (ψ k) h _⟩
  obtain ⟨u₀, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (seq k))
  have hpt_lim : ∀ q : Q01,
      Tendsto (fun k ↦ gradSqGrid β ζ (ψ (φ k)) h (q.1 : ℝ)) atTop
        (𝓝 (u₀ q : ℝ)) := by
    intro q
    exact continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) q)
  have hu₀_lip : ∀ q₁ q₂ : Q01,
      |(u₀ q₁ : ℝ) - (u₀ q₂ : ℝ)| ≤ L * |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
    intro q₁ q₂
    have ht_lhs : Tendsto (fun k ↦ |gradSqGrid β ζ (ψ (φ k)) h (q₁.1 : ℝ) -
        gradSqGrid β ζ (ψ (φ k)) h (q₂.1 : ℝ)|) atTop
        (𝓝 |(u₀ q₁ : ℝ) - (u₀ q₂ : ℝ)|) :=
      ((hpt_lim q₁).sub (hpt_lim q₂)).abs
    have ht_pow : Tendsto
        (fun k ↦ L * |(q₁.1 : ℝ) - (q₂.1 : ℝ)| + L / (2 : ℝ) ^ (ψ (φ k)))
        atTop (𝓝 (L * |(q₁.1 : ℝ) - (q₂.1 : ℝ)|)) := by
      have hp : Tendsto (fun k ↦ (1 / 2 : ℝ) ^ (ψ (φ k))) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (hψ.comp hφ_mono).tendsto_atTop
      simpa [div_eq_mul_inv, one_div] using tendsto_const_nhds.add (hp.const_mul L)
    exact le_of_tendsto_of_tendsto ht_lhs ht_pow (Eventually.of_forall fun k ↦
      abs_gradSqGrid_sub_le hβ ζ (ψ (φ k)) h q₁.2 q₂.2)
  let g : ℝ → ℝ := fun x ↦ ⨅ q : Q01, ((u₀ q : ℝ) + L * |x - (q.1 : ℝ)|)
  let u : ℝ → ℝ := fun x ↦ min 1 (max 0 (g x))
  have hQ_ne : Nonempty Q01 := ⟨⟨0, by simp⟩⟩
  have hg_bdd : ∀ x,
      BddBelow (Set.range fun q : Q01 ↦ (u₀ q : ℝ) + L * |x - (q.1 : ℝ)|) := fun x ↦
    ⟨0, by rintro _ ⟨q, rfl⟩; exact add_nonneg (u₀ q).2.1 (mul_nonneg hL0 (abs_nonneg _))⟩
  have hu_q : ∀ q : Q01, u (q.1 : ℝ) = (u₀ q : ℝ) := by
    intro q
    have hg_eq : g (q.1 : ℝ) = (u₀ q : ℝ) := by
      apply le_antisymm
      · refine (ciInf_le (hg_bdd _) q).trans_eq ?_; simp
      · refine le_ciInf fun r ↦ ?_
        have hl := (abs_le.mp (hu₀_lip q r)).2
        linarith
    dsimp only [u]; rw [hg_eq, max_eq_right (u₀ q).2.1, min_eq_right (u₀ q).2.2]
  have hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y| := by
    intro x y
    have h1 : ∀ a b, g a - g b ≤ L * |a - b| := fun a b ↦ by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      refine le_ciInf fun r ↦ ?_
      have hci := ciInf_le (hg_bdd a) r
      have htri : |a - (r.1 : ℝ)| ≤ |b - (r.1 : ℝ)| + |a - b| :=
        (abs_sub_le a b (r.1 : ℝ)).trans_eq (add_comm _ _)
      have hmul := mul_le_mul_of_nonneg_left htri hL0
      linarith
    have h2 := h1 y x
    rw [abs_sub_comm y x] at h2
    exact abs_le.mpr ⟨by linarith, h1 x y⟩
  have hu_lip : ∀ x y, |u x - u y| ≤ L * |x - y| := fun x y ↦
    (abs_clamp01_sub_le (g x) (g y)).trans (hg_lip x y)
  have hu_bd : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hunif : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |gradSqGrid β ζ (ψ (φ k)) h x - u x| < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (6 * (L + 1) / ε)
    have hM_pos : 0 < M := by
      by_contra h0
      have hMeq : M = 0 := Nat.eq_zero_of_not_pos h0
      subst hMeq; simp only [Nat.cast_zero] at hM
      linarith [show 0 < 6 * (L + 1) / ε by positivity]
    have hm0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    let grid : Finset Q01 := Finset.univ.image fun j : Fin (M + 1) ↦
      ⟨(j.1 : ℚ) / (M : ℚ), by
        refine ⟨by positivity, ?_⟩
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_one hm0]
        exact_mod_cast Nat.lt_succ_iff.mp j.2⟩
    have hgrid_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ∃ q ∈ grid, |x - (q.1 : ℝ)| ≤ 1 / (M : ℝ) := by
      intro x hx
      let j := min ⌊x * (M : ℝ)⌋₊ M
      have hj_le : j ≤ M := min_le_right _ _
      let jFin : Fin (M + 1) := ⟨j, Nat.lt_succ_of_le hj_le⟩
      refine ⟨⟨(jFin.1 : ℚ) / (M : ℚ), ⟨by positivity, by
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_one hm0]
        exact_mod_cast Nat.lt_succ_iff.mp jFin.2⟩⟩,
        Finset.mem_image.mpr ⟨jFin, Finset.mem_univ jFin, rfl⟩, ?_⟩
      have hj_eq : j = ⌊x * (M : ℝ)⌋₊ := min_eq_left (Nat.floor_le_of_le
        (show x * (M : ℝ) ≤ (M : ℕ) by nlinarith [hx.2, hm0.le]))
      have h1 : (j : ℝ) / (M : ℝ) ≤ x := by
        rw [div_le_iff₀ hm0]
        exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hx.1 hm0.le))
      have h2 : x < ((j : ℝ) + 1) / (M : ℝ) := by
        rw [lt_div_iff₀ hm0, hj_eq]; exact Nat.lt_floor_add_one _
      change |x - (((j : ℚ) / (M : ℚ) : ℚ) : ℝ)| ≤ 1 / (M : ℝ)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, abs_of_nonneg (sub_nonneg.mpr h1)]
      have h2' : x - (j : ℝ) / (M : ℝ) < 1 / (M : ℝ) := by
        have hsum : ((j : ℝ) + 1) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
        linarith
      exact h2'.le
    have h_ev_grid : ∃ K₁ : ℕ, ∀ k ≥ K₁, ∀ q ∈ grid,
        |gradSqGrid β ζ (ψ (φ k)) h (q.1 : ℝ) - u (q.1 : ℝ)| < ε / 3 := by
      have hall : ∀ q ∈ grid, ∃ Kq : ℕ, ∀ k ≥ Kq,
          |gradSqGrid β ζ (ψ (φ k)) h (q.1 : ℝ) - u (q.1 : ℝ)| < ε / 3 := fun q _ ↦ by
        rw [hu_q q]
        exact (Metric.tendsto_atTop.mp (hpt_lim q)) (ε / 3) (by positivity)
      choose Kq hKq using hall
      refine ⟨grid.sup fun q ↦ if hq : q ∈ grid then Kq q hq else 0, fun k hk q hq ↦ ?_⟩
      have hle : Kq q hq ≤ grid.sup fun r ↦ if hr : r ∈ grid then Kq r hr else 0 := by
        have h1 := Finset.le_sup (f := fun r ↦ if hr : r ∈ grid then Kq r hr else 0) hq
        simpa [hq] using h1
      exact hKq q hq k (hle.trans hk)
    have ht_pow : Tendsto (fun k ↦ L / (2 : ℝ) ^ (ψ (φ k))) atTop (𝓝 0) := by
      have hp : Tendsto (fun k ↦ (1 / 2 : ℝ) ^ (ψ (φ k))) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (hψ.comp hφ_mono).tendsto_atTop
      simpa [div_eq_mul_inv, one_div] using hp.const_mul L
    obtain ⟨K₁, hK₁⟩ := h_ev_grid
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp ht_pow (ε / 3) (by positivity)
    refine ⟨max K₁ K₂, fun k hk x hx ↦ ?_⟩
    obtain ⟨q, hq_mem, hxq⟩ := hgrid_bd x hx
    have htri := abs_sub_le (gradSqGrid β ζ (ψ (φ k)) h x)
      (gradSqGrid β ζ (ψ (φ k)) h (q.1 : ℝ)) (u x)
    have htri2 := abs_sub_le (gradSqGrid β ζ (ψ (φ k)) h (q.1 : ℝ)) (u (q.1 : ℝ)) (u x)
    have h1 := abs_gradSqGrid_sub_le hβ ζ (ψ (φ k)) h hx q.2
    have h2 := hK₁ k ((le_max_left _ _).trans hk) q hq_mem
    have h3 := hu_lip (q.1 : ℝ) x
    rw [abs_sub_comm (q.1 : ℝ) x] at h3
    have hL2 : L / (2 : ℝ) ^ (ψ (φ k)) < ε / 3 := by
      have hk2 := hK₂ k ((le_max_right _ _).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
      exact hk2
    have hLM : L / (M : ℝ) < ε / 6 := by
      rw [div_lt_iff₀ hm0]
      have hM1 : 6 * (L + 1) / ε < (M : ℝ) := hM
      have h1' : 6 * L < ε * (M : ℝ) := by
        calc 6 * L < 6 * (L + 1) := by linarith
          _ = ε * (6 * (L + 1) / ε) := by field_simp
          _ < ε * (M : ℝ) := mul_lt_mul_of_pos_left hM1 hε
      linarith
    have hLxq : L * |x - (q.1 : ℝ)| < ε / 6 := by
      calc L * |x - (q.1 : ℝ)| ≤ L * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hxq hL0
        _ = L / (M : ℝ) := by ring
        _ < ε / 6 := hLM
    linarith
  have hu_mono : MonotoneOn u (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have hpt : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun k ↦ gradSqGrid β ζ (ψ (φ k)) h z) atTop (𝓝 (u z)) := fun z hz ↦
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨K, hK⟩ := hunif ε hε
        exact ⟨K, fun k hk ↦ by rw [Real.dist_eq]; exact hK k hk z hz⟩
    exact le_of_tendsto_of_tendsto (hpt x hx) (hpt y hy)
      (Eventually.of_forall fun k ↦ monotoneOn_gradSqGrid hβ ζ (ψ (φ k)) h hx hy hxy)
  exact ⟨φ, hφ_mono, u, hu_bd, hu_mono, hu_lip, hunif⟩

end GradSqSubseq

section EulerLagrange

private lemma integrableOn_pSpinCovSecondDeriv_Icc {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) :
    IntegrableOn (pSpinCovSecondDeriv β) (Set.Icc (0 : ℝ) 1) :=
  ((continuousOn_pSpinCovSecondDeriv hβ).mono
    (Set.Icc_subset_Icc (by norm_num) le_rfl)).integrableOn_Icc

private lemma integrableOn_parisiCDF_Icc (ζ : ParisiMeasure) :
    IntegrableOn (parisiCDF ζ) (Set.Icc (0 : ℝ) 1) := by
  refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_ 1 ?_
  · exact ((parisiCDF_monoGen ζ).measurable.aestronglyMeasurable).restrict
  · filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_nonneg (parisiCDF_nonnegGen ζ q)]
    exact parisiCDF_le_oneGen ζ q

private lemma integral_Ioc_dyadic_sum {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (n : ℕ) :
    (∫ q in Set.Icc (0 : ℝ) 1, f q) = ∑ r ∈ Finset.range (2 ^ n),
      ∫ q in Set.Ioc ((r : ℝ) / (2 : ℝ) ^ n) (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
        f q := by
  rw [integral_Icc_eq_integral_Ioc]
  have hsub (r : ℕ) (hr : r ∈ Finset.range (2 ^ n)) :
      Set.Ioc ((r : ℝ) / (2 : ℝ) ^ n) (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ⊆
        Set.Ioc (0 : ℝ) 1 := by
    intro q hq
    refine ⟨lt_of_le_of_lt (by positivity) hq.1, hq.2.trans ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast (Finset.mem_range.mp hr)
  have hdisj : Set.Pairwise (↑(Finset.range (2 ^ n)) : Set ℕ)
      (Function.onFun Disjoint fun r : ℕ ↦
        Set.Ioc ((r : ℝ) / (2 : ℝ) ^ n) (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro q h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (((r₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ (r₂ : ℝ) / (2 : ℝ) ^ n := by
        gcongr; exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · have hle : (((r₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ (r₁ : ℝ) / (2 : ℝ) ^ n := by
        gcongr; exact_mod_cast hlt
      linarith [h1.1, h2.2]
  have hunion : (⋃ r ∈ Finset.range (2 ^ n),
      Set.Ioc ((r : ℝ) / (2 : ℝ) ^ n) (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) =
      Set.Ioc (0 : ℝ) 1 := by
    ext q; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ioc]
    constructor
    · rintro ⟨r, hr, hq1, hq2⟩
      refine ⟨lt_of_le_of_lt (by positivity) hq1, hq2.trans ?_⟩
      rw [div_le_one (by positivity)]; exact_mod_cast hr
    · rintro ⟨hq0, hq1⟩
      let r := min (Nat.ceil (q * (2 : ℝ) ^ n) - 1) (2 ^ n - 1)
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hceil_pos : 0 < Nat.ceil (q * (2 : ℝ) ^ n) := Nat.ceil_pos.mpr (mul_pos hq0 hpos2)
      have hceil_le : Nat.ceil (q * (2 : ℝ) ^ n) ≤ 2 ^ n :=
        Nat.ceil_le.mpr (show q * (2 : ℝ) ^ n ≤ (2 ^ n : ℕ) by
          push_cast; nlinarith [hq1, hpos2.le])
      have hr_eq : r = Nat.ceil (q * (2 : ℝ) ^ n) - 1 :=
        min_eq_left (Nat.sub_le_sub_right hceil_le 1)
      have hr_lt : r < 2 ^ n := by
        have h1 : 1 ≤ (2 ^ n : ℕ) := Nat.one_le_pow n 2 (by norm_num)
        exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h1 zero_lt_one)
      refine ⟨r, hr_lt, ?_, ?_⟩
      · rw [div_lt_iff₀ hpos2, hr_eq]
        have hm1 : Nat.ceil (q * (2 : ℝ) ^ n) - 1 < Nat.ceil (q * (2 : ℝ) ^ n) :=
          Nat.sub_lt hceil_pos zero_lt_one
        have : ((Nat.ceil (q * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) < q * (2 : ℝ) ^ n := by
          by_contra hnot; push Not at hnot
          have hle_c : Nat.ceil (q * (2 : ℝ) ^ n) ≤ Nat.ceil (q * (2 : ℝ) ^ n) - 1 :=
            Nat.ceil_le.mpr hnot
          omega
        exact this
      · rw [le_div_iff₀ hpos2, hr_eq, Nat.sub_add_cancel hceil_pos]
        exact Nat.le_ceil _
  rw [← hunion, integral_biUnion_finset (Finset.range (2 ^ n))
    (fun _ _ ↦ measurableSet_Ioc) hdisj]
  intro r hr
  exact (hf.mono_set Set.Ioc_subset_Icc_self).mono_set (hsub r hr)

private lemma integral_Ioc_pSpinCovSecondDeriv {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ q in Set.Ioc a b, pSpinCovSecondDeriv β q) =
      pSpinCovDeriv β b - pSpinCovDeriv β a := by
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · intro q hq
    rw [Set.uIcc_of_le hab] at hq
    exact hasDerivAt_pSpinCovDeriv hβ (abs_le.mpr ⟨by linarith [ha, hq.1], hq.2.trans hb⟩)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (integrableOn_pSpinCovSecondDeriv_Icc hβ).mono_set (Set.Icc_subset_Icc ha hb)

lemma tendsto_firstVar_sum_of_unif {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₀ ζ₁ : ParisiMeasure) (h : ℝ) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {u : ℝ → ℝ} (hu_bd : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_lip : ∀ x y, |u x - u y| ≤
      parisiCovBound (pSpinCovDeriv β 1) * pSpinCovSecondDeriv β 1 * |x - y|)
    (hunif : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |gradSqGrid β ζ₀ (s k) h x - u x| < ε) :
    Tendsto (fun k ↦ ∑ r ∈ Finset.range (2 ^ (s k)),
      (parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ (s k)) -
        parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ (s k))) *
      (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s k)) -
        pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ (s k))) *
      parisiPullbackGradSq β ζ₀ (s k) (r + 1) h) atTop
      (𝓝 (∫ q in Set.Icc (0 : ℝ) 1,
        pSpinCovSecondDeriv β q * u q * (parisiCDF ζ₁ q - parisiCDF ζ₀ q))) := by
  let V := pSpinCovDeriv β 1
  have hV_nn : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
  let L := parisiCovBound V * pSpinCovSecondDeriv β 1
  have hL0 : 0 ≤ L :=
    mul_nonneg (parisiCovBound_nonneg V) (pSpinCovSecondDeriv_nonneg zero_le_one)
  have hu_cont : Continuous u := Metric.continuous_iff.mpr fun a ε hε ↦ by
    refine ⟨ε / (L + 1), by positivity, fun b hb ↦ (hu_lip b a).trans_lt ?_⟩
    rw [Real.dist_eq] at hb
    calc L * |b - a| ≤ L * (ε / (L + 1)) := by gcongr
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by field_simp
  let F : ℝ → ℝ :=
    fun q ↦ pSpinCovSecondDeriv β q * u q * (parisiCDF ζ₁ q - parisiCDF ζ₀ q)
  have hF_int : IntegrableOn F (Set.Icc (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun q ↦ pSpinCovSecondDeriv β q * u q) (Set.Icc (0 : ℝ) 1) :=
      (((continuousOn_pSpinCovSecondDeriv hβ).mono
        (Set.Icc_subset_Icc (by norm_num) le_rfl)).mul
        hu_cont.continuousOn).integrableOn_Icc
    refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_
      (pSpinCovSecondDeriv β 1) ?_
    · exact h1.aestronglyMeasurable.mul
        (((parisiCDF_monoGen ζ₁).measurable.sub
          (parisiCDF_monoGen ζ₀).measurable).aestronglyMeasurable.restrict)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      have h2nn := pSpinCovSecondDeriv_nonneg hq.1 (β := β)
      have h2le : pSpinCovSecondDeriv β q ≤ pSpinCovSecondDeriv β 1 := by
        rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
        exact (hβ.summable_covSecondDeriv
          (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)).tsum_le_tsum
          (fun m ↦ mul_le_mul_of_nonneg_left
            ((pow_le_one₀ hq.1 hq.2).trans_eq (one_pow m).symm) (by positivity))
          (hβ.summable_covSecondDeriv (by norm_num))
      have hu1 : |u q| ≤ 1 := by rw [abs_of_nonneg (hu_bd q).1]; exact (hu_bd q).2
      have hd1 : |parisiCDF ζ₁ q - parisiCDF ζ₀ q| ≤ 1 := abs_le.mpr
        ⟨by linarith [parisiCDF_nonnegGen ζ₁ q, parisiCDF_le_oneGen ζ₀ q],
         by linarith [parisiCDF_le_oneGen ζ₁ q, parisiCDF_nonnegGen ζ₀ q]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h2nn]
      have hm1 : pSpinCovSecondDeriv β q * |u q| ≤ pSpinCovSecondDeriv β 1 * 1 :=
        mul_le_mul h2le hu1 (abs_nonneg _) (pSpinCovSecondDeriv_nonneg zero_le_one)
      have hm2 : pSpinCovSecondDeriv β q * |u q| * |parisiCDF ζ₁ q - parisiCDF ζ₀ q| ≤
          (pSpinCovSecondDeriv β 1 * 1) * 1 :=
        mul_le_mul hm1 hd1 (abs_nonneg _)
          (mul_nonneg (pSpinCovSecondDeriv_nonneg (β := β) zero_le_one) zero_le_one)
      linarith
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let η := ε / (3 * (V + 1))
  obtain ⟨K₁, hK₁⟩ := hunif η (by positivity)
  have ht_pow : Tendsto (fun k ↦ (1 / 2 : ℝ) ^ (s k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hs
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp ht_pow
    (ε / (3 * (L * V + 2 * pSpinCovSecondDeriv β 1 + 1)))
    (by have := pSpinCovSecondDeriv_nonneg (β := β) zero_le_one; positivity)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  let n := s k
  have hsup : ∀ x ∈ Set.Icc (0 : ℝ) 1, |gradSqGrid β ζ₀ n h x - u x| < η :=
    hK₁ k ((le_max_left _ _).trans hk)
  have hp_bd : (1 / 2 : ℝ) ^ n < ε / (3 * (L * V + 2 * pSpinCovSecondDeriv β 1 + 1)) := by
    have hk2 := hK₂ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
    exact hk2
  rw [Real.dist_eq, integral_Ioc_dyadic_sum hF_int n, ← Finset.sum_sub_distrib]
  have hcell : ∀ r ∈ Finset.range (2 ^ n),
      |(parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
          (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) *
          parisiPullbackGradSq β ζ₀ n (r + 1) h -
        ∫ q in Set.Ioc ((r : ℝ) / (2 : ℝ) ^ n)
          (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n), F q| ≤
      (η + L * (1 / 2 : ℝ) ^ n) *
          (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) +
        pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n *
          ((parisiCDF ζ₁ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n)) +
            (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n))) := by
    intro r hr
    have hr_lt := Finset.mem_range.mp hr
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let g_val := parisiPullbackGradSq β ζ₀ n (r + 1) h
    let dF := parisiCDF ζ₁ qR - parisiCDF ζ₀ qR
    have hqR0 : 0 ≤ qR := by positivity
    have hqLe : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast hr_lt
    have hftc := integral_Ioc_pSpinCovSecondDeriv hβ hqR0 hqLe hqNext1
    have hconst_int : dF * (pSpinCovDeriv β qNext - pSpinCovDeriv β qR) * g_val =
        ∫ q in Set.Ioc qR qNext, pSpinCovSecondDeriv β q * (g_val * dF) := by
      rw [integral_mul_const, hftc]; ring
    have hF_cell_int : IntegrableOn F (Set.Ioc qR qNext) :=
      (hF_int.mono_set Set.Ioc_subset_Icc_self).mono_set
        (Set.Ioc_subset_Ioc hqR0 hqNext1)
    have hC_int : IntegrableOn (fun q ↦ pSpinCovSecondDeriv β q * (g_val * dF))
        (Set.Ioc qR qNext) :=
      ((integrableOn_pSpinCovSecondDeriv_Icc hβ).mono_set
        (Set.Icc_subset_Icc hqR0 hqNext1)).mono_set Set.Ioc_subset_Icc_self |>.mul_const _
    rw [hconst_int, ← integral_sub hC_int hF_cell_int]
    have hbound_int : IntegrableOn (fun q ↦
        pSpinCovSecondDeriv β q * (η + L * (1 / 2 : ℝ) ^ n) +
          pSpinCovSecondDeriv β 1 * ((parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) +
            (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR))) (Set.Ioc qR qNext) :=
      ((((integrableOn_pSpinCovSecondDeriv_Icc hβ).mono_set
        (Set.Icc_subset_Icc hqR0 hqNext1)).mono_set Set.Ioc_subset_Icc_self).mul_const _).add
        (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
    refine abs_integral_le_integral_abs.trans
      ((setIntegral_mono_on (hC_int.sub hF_cell_int).abs hbound_int
        measurableSet_Ioc ?_).trans_eq ?_)
    · intro q hq
      have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hqR0.trans hq.1.le, hq.2.trans hqNext1⟩
      have h2nn := pSpinCovSecondDeriv_nonneg hq_mem.1 (β := β)
      have h2le : pSpinCovSecondDeriv β q ≤ pSpinCovSecondDeriv β 1 := by
        rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
        exact (hβ.summable_covSecondDeriv
          (abs_le.mpr ⟨by linarith [hq_mem.1], hq_mem.2⟩)).tsum_le_tsum
          (fun m ↦ mul_le_mul_of_nonneg_left
            ((pow_le_one₀ hq_mem.1 hq_mem.2).trans_eq (one_pow m).symm) (by positivity))
          (hβ.summable_covSecondDeriv (by norm_num))
      have hg_eq : g_val = gradSqGrid β ζ₀ n h qNext :=
        (gradSqGrid_grid_eq β ζ₀ n h hr_lt).symm
      have hgu : |g_val - u q| ≤ η + L * (1 / 2 : ℝ) ^ n := by
        rw [hg_eq]
        have h1 := hsup qNext ⟨hqR0.trans hqLe, hqNext1⟩
        have h2 := hu_lip qNext q
        have hqdiff : |qNext - q| ≤ (1 / 2 : ℝ) ^ n := by
          rw [abs_of_nonneg (sub_nonneg.mpr hq.2)]
          have : qNext - qR = (1 / 2 : ℝ) ^ n := by
            rw [one_div, inv_pow, ← one_div]; dsimp only [qR, qNext]; push_cast; ring
          linarith [hq.1]
        calc |gradSqGrid β ζ₀ n h qNext - u q|
            ≤ |gradSqGrid β ζ₀ n h qNext - u qNext| + |u qNext - u q| := abs_sub_le _ _ _
          _ ≤ η + L * |qNext - q| := add_le_add h1.le h2
          _ ≤ η + L * (1 / 2 : ℝ) ^ n := by gcongr
      have hdF1 : |dF| ≤ 1 := abs_le.mpr
        ⟨by linarith [parisiCDF_nonnegGen ζ₁ qR, parisiCDF_le_oneGen ζ₀ qR],
         by linarith [parisiCDF_le_oneGen ζ₁ qR, parisiCDF_nonnegGen ζ₀ qR]⟩
      have hu1 : |u q| ≤ 1 := by rw [abs_of_nonneg (hu_bd q).1]; exact (hu_bd q).2
      have hcdf_step (ζ : ParisiMeasure) : |parisiCDF ζ qR - parisiCDF ζ q| ≤
          parisiCDF ζ qNext - parisiCDF ζ qR := by
        have h1 : parisiCDF ζ qR ≤ parisiCDF ζ q := parisiCDF_monoGen ζ hq.1.le
        have h2 : parisiCDF ζ q ≤ parisiCDF ζ qNext := parisiCDF_monoGen ζ hq.2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
      have hsplit : pSpinCovSecondDeriv β q * (g_val * dF) - F q =
          pSpinCovSecondDeriv β q *
            ((g_val - u q) * dF + u q * ((parisiCDF ζ₁ qR - parisiCDF ζ₁ q) -
              (parisiCDF ζ₀ qR - parisiCDF ζ₀ q))) := by
        dsimp only [F, dF]; ring
      change |pSpinCovSecondDeriv β q * (g_val * dF) - F q| ≤ _
      rw [hsplit, abs_mul, abs_of_nonneg h2nn]
      have hbr : |(g_val - u q) * dF + u q * ((parisiCDF ζ₁ qR - parisiCDF ζ₁ q) -
            (parisiCDF ζ₀ qR - parisiCDF ζ₀ q))| ≤
          (η + L * (1 / 2 : ℝ) ^ n) +
            ((parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) +
              (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR)) := by
        have ht1 : |(g_val - u q) * dF| ≤ η + L * (1 / 2 : ℝ) ^ n := by
          rw [abs_mul]
          calc |g_val - u q| * |dF| ≤ (η + L * (1 / 2 : ℝ) ^ n) * 1 :=
                mul_le_mul hgu hdF1 (abs_nonneg _) (by positivity)
            _ = η + L * (1 / 2 : ℝ) ^ n := mul_one _
        have ht2 : |u q * ((parisiCDF ζ₁ qR - parisiCDF ζ₁ q) -
              (parisiCDF ζ₀ qR - parisiCDF ζ₀ q))| ≤
            (parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) +
              (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) := by
          rw [abs_mul]
          have hsub :
              |(parisiCDF ζ₁ qR - parisiCDF ζ₁ q) -
                  (parisiCDF ζ₀ qR - parisiCDF ζ₀ q)| ≤
              (parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) +
                (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) :=
            (abs_sub _ _).trans (add_le_add (hcdf_step ζ₁) (hcdf_step ζ₀))
          calc |u q| * |_ - _| ≤ 1 * ((parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) +
                  (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR)) :=
                mul_le_mul hu1 hsub (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
      calc pSpinCovSecondDeriv β q * |(g_val - u q) * dF + _|
          ≤ pSpinCovSecondDeriv β q * ((η + L * (1 / 2 : ℝ) ^ n) +
              ((parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) +
                (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR))) :=
            mul_le_mul_of_nonneg_left hbr h2nn
        _ = pSpinCovSecondDeriv β q * (η + L * (1 / 2 : ℝ) ^ n) +
              pSpinCovSecondDeriv β q * ((parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) +
                (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR)) := by ring
        _ ≤ pSpinCovSecondDeriv β q * (η + L * (1 / 2 : ℝ) ^ n) +
              pSpinCovSecondDeriv β 1 * ((parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) +
                (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR)) := by
            gcongr
            exact add_nonneg (sub_nonneg.mpr (parisiCDF_monoGen ζ₁ hqLe))
              (sub_nonneg.mpr (parisiCDF_monoGen ζ₀ hqLe))
    · have hint1 := (((integrableOn_pSpinCovSecondDeriv_Icc hβ).mono_set
          (Set.Icc_subset_Icc hqR0 hqNext1)).mono_set Set.Ioc_subset_Icc_self).mul_const
          (η + L * (1 / 2 : ℝ) ^ n)
      have hint2 : IntegrableOn (fun _ ↦ pSpinCovSecondDeriv β 1 *
          ((parisiCDF ζ₁ qNext - parisiCDF ζ₁ qR) +
            (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR))) (Set.Ioc qR qNext) :=
        integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      rw [integral_add hint1 hint2, integral_mul_const, hftc, setIntegral_const,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hqLe), smul_eq_mul]
      have hwidth : qNext - qR = (1 / 2 : ℝ) ^ n := by
        rw [one_div, inv_pow, ← one_div]; dsimp only [qR, qNext]; push_cast; ring
      rw [hwidth]; ring
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have htelV : (∑ r ∈ Finset.range (2 ^ n),
      (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n))) = V := by
    simpa [pSpinCovDeriv_zero_right] using
      Finset.sum_range_sub (fun r : ℕ ↦ pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) (2 ^ n)
  have htelF (ζ : ParisiMeasure) : (∑ r ∈ Finset.range (2 ^ n),
      (parisiCDF ζ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n))) ≤ 1 := by
    have h1 := Finset.sum_range_sub
      (fun r : ℕ ↦ parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)) (2 ^ n)
    simp only [Nat.cast_zero, zero_div, show ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 by simp,
      parisiCDF_one] at h1
    linarith [parisiCDF_nonnegGen ζ 0]
  have hsumF : (∑ r ∈ Finset.range (2 ^ n),
      ((parisiCDF ζ₁ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n)) +
        (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)))) ≤ 2 := by
    rw [Finset.sum_add_distrib]; linarith [htelF ζ₁, htelF ζ₀]
  rw [htelV]
  have h2_nn : 0 ≤ pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n :=
    mul_nonneg (pSpinCovSecondDeriv_nonneg zero_le_one) (by positivity)
  have hb1 : η * V < ε / 3 := by
    dsimp only [η]
    calc (ε / (3 * (V + 1))) * V < (ε / (3 * (V + 1))) * (V + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 3 := by field_simp
  have hb2 : (L * V + 2 * pSpinCovSecondDeriv β 1) * (1 / 2 : ℝ) ^ n < ε / 3 := by
    have h1 : 0 ≤ L * V + 2 * pSpinCovSecondDeriv β 1 :=
      add_nonneg (mul_nonneg hL0 hV_nn)
        (mul_nonneg zero_le_two (pSpinCovSecondDeriv_nonneg zero_le_one))
    calc (L * V + 2 * pSpinCovSecondDeriv β 1) * (1 / 2 : ℝ) ^ n
        ≤ (L * V + 2 * pSpinCovSecondDeriv β 1 + 1) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (L * V + 2 * pSpinCovSecondDeriv β 1 + 1) *
            (ε / (3 * (L * V + 2 * pSpinCovSecondDeriv β 1 + 1))) :=
          mul_lt_mul_of_pos_left hp_bd (by positivity)
      _ = ε / 3 := by field_simp
  calc (η + L * (1 / 2 : ℝ) ^ n) * V + pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n *
          ∑ r ∈ Finset.range (2 ^ n),
            ((parisiCDF ζ₁ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n)) +
              (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)))
      ≤ (η + L * (1 / 2 : ℝ) ^ n) * V + pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n * 2 := by
        gcongr
    _ = η * V + (L * V + 2 * pSpinCovSecondDeriv β 1) * (1 / 2 : ℝ) ^ n := by ring
    _ < ε / 3 + ε / 3 := add_lt_add hb1 hb2
    _ < ε := by linarith

lemma euler_lagrange_ineq_of_isMin {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {ζ₀ : ParisiMeasure} {h : ℝ}
    (hmin : ∀ ζ : ParisiMeasure, parisiFunctional β h ζ₀ ≤ parisiFunctional β h ζ)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {u : ℝ → ℝ}
    (hu_bd : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hu_lip : ∀ x y, |u x - u y| ≤
      parisiCovBound (pSpinCovDeriv β 1) * pSpinCovSecondDeriv β 1 * |x - y|)
    (hunif : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |gradSqGrid β ζ₀ (s k) h x - u x| < ε) (ζ₁ : ParisiMeasure) :
    0 ≤ ∫ q in Set.Icc (0 : ℝ) 1,
      pSpinCovSecondDeriv β q * (u q - q) * (parisiCDF ζ₁ q - parisiCDF ζ₀ q) := by
  let V := pSpinCovDeriv β 1
  let C₁ := (parisiCovBound V * (Real.exp (parisiCovBound V * (1 + stabB1 V) * V) - 1) ^ 2 +
    parisiCovBound V * (Real.exp (parisiCovBound V * (1 + stabB1 V) * V) - 1)) * V
  let M_max := 3 * Real.exp (3 * parisiCovBound V * V) - 1
  let C₂ := ((1 / 2 : ℝ) * parisiCovBound V * (M_max + 7) * Real.sqrt V +
    2 * parisiMomConst V 1) * Real.sqrt (pSpinCovSecondDeriv β 1) * V
  let I_u := ∫ q in Set.Icc (0 : ℝ) 1,
    pSpinCovSecondDeriv β q * u q * (parisiCDF ζ₁ q - parisiCDF ζ₀ q)
  let I_q := ∫ q in Set.Icc (0 : ℝ) 1,
    q * pSpinCovSecondDeriv β q * (parisiCDF ζ₁ q - parisiCDF ζ₀ q)
  have hI_diff : I_u - I_q = ∫ q in Set.Icc (0 : ℝ) 1,
      pSpinCovSecondDeriv β q * (u q - q) * (parisiCDF ζ₁ q - parisiCDF ζ₀ q) := by
    have hL0 : 0 ≤ parisiCovBound V * pSpinCovSecondDeriv β 1 :=
      mul_nonneg (parisiCovBound_nonneg V) (pSpinCovSecondDeriv_nonneg zero_le_one)
    have hu_cont : Continuous u := Metric.continuous_iff.mpr fun a ε hε ↦ by
      refine ⟨ε / (parisiCovBound V * pSpinCovSecondDeriv β 1 + 1),
        by positivity, fun b hb ↦ ?_⟩
      rw [Real.dist_eq] at hb
      refine (hu_lip b a).trans_lt ?_
      calc parisiCovBound V * pSpinCovSecondDeriv β 1 * |b - a|
          ≤ _ := mul_le_mul_of_nonneg_left hb.le hL0
        _ < (parisiCovBound V * pSpinCovSecondDeriv β 1 + 1) *
              (ε / (parisiCovBound V * pSpinCovSecondDeriv β 1 + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := by field_simp
    have hm_cd : AEStronglyMeasurable (fun q ↦ parisiCDF ζ₁ q - parisiCDF ζ₀ q)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ((parisiCDF_monoGen ζ₁).measurable.sub
        (parisiCDF_monoGen ζ₀).measurable).aestronglyMeasurable.restrict
    have hbd_cd : ∀ q ∈ Set.Icc (0 : ℝ) 1, |parisiCDF ζ₁ q - parisiCDF ζ₀ q| ≤ 1 :=
      fun q _ ↦ abs_le.mpr
        ⟨by linarith [parisiCDF_nonnegGen ζ₁ q, parisiCDF_le_oneGen ζ₀ q],
         by linarith [parisiCDF_le_oneGen ζ₁ q, parisiCDF_nonnegGen ζ₀ q]⟩
    have hInt (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) (M : ℝ)
        (hMg : ∀ q ∈ Set.Icc (0 : ℝ) 1, |g q| ≤ M) :
        IntegrableOn (fun q ↦ g q * (parisiCDF ζ₁ q - parisiCDF ζ₀ q))
          (Set.Icc (0 : ℝ) 1) := by
      refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        ((hg.aestronglyMeasurable measurableSet_Icc).mul hm_cd) (max M 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hMg q hq) (hbd_cd q hq) (abs_nonneg _)
        ((abs_nonneg (g q)).trans (hMg q hq))).trans (mul_one _ |>.trans_le (le_max_left _ _))
    have hInt_u : IntegrableOn (fun q ↦ pSpinCovSecondDeriv β q * u q *
        (parisiCDF ζ₁ q - parisiCDF ζ₀ q)) (Set.Icc (0 : ℝ) 1) :=
      hInt _ (((continuousOn_pSpinCovSecondDeriv hβ).mono
        (Set.Icc_subset_Icc (by norm_num) le_rfl)).mul hu_cont.continuousOn)
        (pSpinCovSecondDeriv β 1) fun q hq ↦ by
          have h2le : pSpinCovSecondDeriv β q ≤ pSpinCovSecondDeriv β 1 := by
            rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
            exact (hβ.summable_covSecondDeriv
              (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)).tsum_le_tsum
              (fun m ↦ mul_le_mul_of_nonneg_left
                ((pow_le_one₀ hq.1 hq.2).trans_eq (one_pow m).symm) (by positivity))
              (hβ.summable_covSecondDeriv (by norm_num))
          rw [abs_mul, abs_of_nonneg (pSpinCovSecondDeriv_nonneg hq.1),
            abs_of_nonneg (hu_bd q).1]
          exact (mul_le_mul h2le (hu_bd q).2 (hu_bd q).1
            (pSpinCovSecondDeriv_nonneg zero_le_one)).trans_eq (mul_one _)
    have hInt_q : IntegrableOn (fun q ↦ q * pSpinCovSecondDeriv β q *
        (parisiCDF ζ₁ q - parisiCDF ζ₀ q)) (Set.Icc (0 : ℝ) 1) :=
      hInt _ (continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hβ).mono
        (Set.Icc_subset_Icc (by norm_num) le_rfl))) (pSpinCovSecondDeriv β 1) fun q hq ↦ by
          have h2le : pSpinCovSecondDeriv β q ≤ pSpinCovSecondDeriv β 1 := by
            rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
            exact (hβ.summable_covSecondDeriv
              (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)).tsum_le_tsum
              (fun m ↦ mul_le_mul_of_nonneg_left
                ((pow_le_one₀ hq.1 hq.2).trans_eq (one_pow m).symm) (by positivity))
              (hβ.summable_covSecondDeriv (by norm_num))
          rw [abs_mul, abs_of_nonneg hq.1, abs_of_nonneg (pSpinCovSecondDeriv_nonneg hq.1)]
          exact (mul_le_mul hq.2 h2le (pSpinCovSecondDeriv_nonneg hq.1) zero_le_one).trans_eq
            (one_mul _)
    rw [← integral_sub hInt_u hInt_q]
    refine integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; ring)
  rw [← hI_diff]
  have heps : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ (1 / 2 : ℝ) * (I_u - I_q) + C₁ * ε := by
    intro ε hε
    have hab : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
      rw [← ENNReal.ofReal_add (by linarith [hε.2]) hε.1.le, sub_add_cancel, ENNReal.ofReal_one]
    let ζε := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
    have hfunc_diff : parisiFunctional β h ζε - parisiFunctional β h ζ₀ =
        (parisiInit β ζε h - parisiInit β ζ₀ h) - ε * (1 / 2 : ℝ) * I_q := by
      rw [parisiFunctional_def, parisiFunctional_def]
      have hpen : (∫ q in Set.Icc (0 : ℝ) 1, q * pSpinCovSecondDeriv β q * parisiCDF ζε q) -
            (∫ q in Set.Icc (0 : ℝ) 1, q * pSpinCovSecondDeriv β q * parisiCDF ζ₀ q) =
          ε * I_q := by
        have hInt_p (ζ : ParisiMeasure) : IntegrableOn (fun q ↦
            q * pSpinCovSecondDeriv β q * parisiCDF ζ q) (Set.Icc (0 : ℝ) 1) := by
          refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
            ((continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hβ).mono
              (Set.Icc_subset_Icc (by norm_num) le_rfl))).aestronglyMeasurable
              measurableSet_Icc |>.mul
              (parisiCDF_monoGen ζ).measurable.aestronglyMeasurable.restrict)
            (pSpinCovSecondDeriv β 1) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
          have h2le : pSpinCovSecondDeriv β q ≤ pSpinCovSecondDeriv β 1 := by
            rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
            exact (hβ.summable_covSecondDeriv
              (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)).tsum_le_tsum
              (fun m ↦ mul_le_mul_of_nonneg_left
                ((pow_le_one₀ hq.1 hq.2).trans_eq (one_pow m).symm) (by positivity))
              (hβ.summable_covSecondDeriv (by norm_num))
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hq.1,
            abs_of_nonneg (pSpinCovSecondDeriv_nonneg hq.1),
            abs_of_nonneg (parisiCDF_nonnegGen ζ q)]
          have hm1 : q * pSpinCovSecondDeriv β q ≤ 1 * pSpinCovSecondDeriv β 1 :=
            mul_le_mul hq.2 h2le (pSpinCovSecondDeriv_nonneg hq.1) zero_le_one
          have hm2 : q * pSpinCovSecondDeriv β q * parisiCDF ζ q ≤
              (1 * pSpinCovSecondDeriv β 1) * 1 :=
            mul_le_mul hm1 (parisiCDF_le_oneGen ζ q) (parisiCDF_nonnegGen ζ q)
              (mul_nonneg zero_le_one (pSpinCovSecondDeriv_nonneg (β := β) zero_le_one))
          linarith
        rw [← integral_sub (hInt_p ζε) (hInt_p ζ₀), ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        have hcdf : parisiCDF ζε q = (1 - ε) * parisiCDF ζ₀ q + ε * parisiCDF ζ₁ q := by
          dsimp only [ζε]
          rw [parisiCDF_convexCombGen hab, ENNReal.toReal_ofReal (by linarith [hε.2]),
            ENNReal.toReal_ofReal hε.1.le]
        dsimp only
        rw [hcdf]; ring
      linarith
    have hinit_bd : parisiInit β ζε h - parisiInit β ζ₀ h ≤
        ε * (1 / 2 : ℝ) * I_u + C₁ * ε ^ 2 := by
      have hlim_init : Tendsto (fun k ↦ parisiDyadicInit β ζε (s k) h -
          parisiDyadicInit β ζ₀ (s k) h) atTop
          (𝓝 (parisiInit β ζε h - parisiInit β ζ₀ h)) :=
        ((tendsto_parisiDyadicInitGen hβ ζε h).comp hs).sub
          ((tendsto_parisiDyadicInitGen hβ ζ₀ h).comp hs)
      have hlim_sum := tendsto_firstVar_sum_of_unif hβ ζ₀ ζ₁ h hs hu_bd hu_lip hunif
      have hlim_lhs : Tendsto (fun k ↦ (parisiDyadicInit β ζε (s k) h -
            parisiDyadicInit β ζ₀ (s k) h) -
          ε * (1 / 2 : ℝ) * ∑ r ∈ Finset.range (2 ^ (s k)),
            (parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ (s k)) -
              parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ (s k))) *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s k)) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ (s k))) *
            parisiPullbackGradSq β ζ₀ (s k) (r + 1) h) atTop
          (𝓝 ((parisiInit β ζε h - parisiInit β ζ₀ h) - ε * (1 / 2 : ℝ) * I_u)) :=
        hlim_init.sub (hlim_sum.const_mul _)
      have hlim_rhs : Tendsto
          (fun k ↦ C₁ * ε ^ 2 + C₂ * ε * Real.sqrt (1 / (2 : ℝ) ^ (s k)))
          atTop (𝓝 (C₁ * ε ^ 2)) := by
        have hp : Tendsto (fun k ↦ Real.sqrt (1 / (2 : ℝ) ^ (s k))) atTop (𝓝 0) := by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (by norm_num : (1 / 2 : ℝ) < 1)).comp hs).sqrt
        simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hp.const_mul (C₂ * ε))
      have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun k ↦
        (le_abs_self _).trans
          (abs_parisiDyadicInit_convexComb_firstVar hβ ζ₀ ζ₁ hε.1.le hε.2 hab (s k) h))
      linarith
    have h0_le : 0 ≤ ε * ((1 / 2 : ℝ) * (I_u - I_q) + C₁ * ε) := by
      have hm := sub_nonneg.mpr (hmin ζε)
      linarith
    exact (mul_nonneg_iff_of_pos_left hε.1).mp h0_le
  have hlim_e0 : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * (I_u - I_q) + C₁ * ε) (𝓝 0)
      (𝓝 ((1 / 2 : ℝ) * (I_u - I_q))) := by
    simpa [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ) * (I_u - I_q))).add
        ((tendsto_id (x := (𝓝 (0 : ℝ)))).const_mul C₁)
  have hlim_e : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * (I_u - I_q) + C₁ * ε) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * (I_u - I_q))) := hlim_e0.mono_left nhdsWithin_le_nhds
  have hev_e : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (1 / 2 : ℝ) * (I_u - I_q) + C₁ * ε :=
    eventually_nhdsWithin_iff.mpr
      ((gt_mem_nhds one_pos).mono fun ε (hε : ε < 1) (h0 : 0 < ε) ↦
        heps ε ⟨h0, hε.le⟩)
  have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_e hev_e
  linarith

end EulerLagrange

end ProbabilityTheory
