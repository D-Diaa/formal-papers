module

public import PaperLib.Probability.Decision.PossibilityMeasure.Choquet
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Continuous

/-!
# Directional Convexity of Contours and Convexity of Choquet Level Functions

This module formalizes Ryan Martin's **directional convexity** condition for scalar possibility
contours and the resulting convexity and midpoint bounds for Choquet level functions:

1. **Directional convexity (`PaperLib.ProbabilityTheory.IsDirectionallyConvexOn`)**: a real contour
   $\pi : \mathbb{R} \to [0, 1]$ is directionally convex on modal interval $[m_L, m_R]$ ($m_L \le
   m_R$) if $\pi \equiv 1$ on $[m_L, m_R]$, $\pi$ is nondecreasing and convex on $(-\infty, m_L]$,
   and $\pi$ is nonincreasing and convex on $[m_R, \infty)$.
2. **Convexity of Choquet level functions
   (`PaperLib.ProbabilityTheory.convexOn_Ioo_possibilityChoquetLevel`)**:
   when $\pi$ is directionally convex on $[m_L, m_R]$, the loss $\ell : \mathbb{R} \to \mathbb{R}$
   is convex on $\mathbb{R}$, and $\ell$ is bounded above on every cut $C_\alpha(\pi)$ ($\alpha \in
   (0, 1)$), the level function $h(\alpha) = \sup\{\ell(\vartheta) \mid \pi(\vartheta) > \alpha\}$
   is convex on the open unit interval $(0, 1)$—even when $\pi$ has jump discontinuities at the
   mode endpoints $m_L$ or $m_R$.
3. **Half-contour Choquet midpoint bound
   (`PaperLib.ProbabilityTheory.mul_half_le_intervalIntegral_of_convexOn_Ioo`,
   `PaperLib.ProbabilityTheory.mul_possibilityChoquetLevel_half_le_possibilityChoquet`)**: for
   nonnegative convex $\ell$ and integrable $h$, Jensen's midpoint inequality on $(0, p)$ yields
   $\pi(\theta) h(\pi(\theta)/2) \le \overline{\Pi}(\ell)$ for every $\theta \in \mathbb{R}$,
   together with an explicit tent-contour counterexample showing that convexity of $h$ on closed
   $[0, 1]$ fails at $\alpha = 1$ under the real supremum convention $\sup \emptyset = 0$
   (`PaperLib.ProbabilityTheory.exists_not_convexOn_Icc_possibilityChoquetLevel`), whereas the
   continuous extension to $[0, 1]$ is convex.

## Main declarations

- `PaperLib.ProbabilityTheory.IsDirectionallyConvexOn`: directional convexity predicate on a
  modal interval `[mL, mR]`.
- `PaperLib.ProbabilityTheory.IsDirectionallyConvexOn.neg`: reflection symmetry $x \mapsto \pi(-x)$.
- `PaperLib.ProbabilityTheory.convexOn_Ioo_possibilityChoquetLevel`: convexity of
  `possibilityChoquetLevel π ℓ` on `Ioo (0 : ℝ) 1`.
- `PaperLib.ProbabilityTheory.mul_half_le_intervalIntegral_of_convexOn_Ioo`,
  `PaperLib.ProbabilityTheory.mul_possibilityChoquetLevel_half_le_possibilityChoquet`:
  midpoint Jensen integral bound and half-contour Choquet lower bound.
- `PaperLib.ProbabilityTheory.exists_not_convexOn_Icc_possibilityChoquetLevel`: tent-contour
  counterexample showing closed-interval convexity on `[0, 1]` fails at `α = 1` via `sSup ∅ = 0`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Directional convexity predicate and symmetry -/

section Predicate

/-- A real possibility contour $\pi : \mathbb{R} \to \mathbb{R}$ is **directionally convex** on
modal interval $[m_L, m_R]$ ($m_L \le m_R$) if it maps into $[0, 1]$, equals $1$ on $[m_L, m_R]$,
is nondecreasing and convex on $(-\infty, m_L]$, and is nonincreasing and convex on $[m_R, \infty)$.
-/
def IsDirectionallyConvexOn (mL mR : ℝ) (π : ℝ → ℝ) : Prop :=
  mL ≤ mR ∧
    (∀ x, π x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Icc mL mR, π x = 1) ∧
    MonotoneOn π (Iic mL) ∧
    ConvexOn ℝ (Iic mL) π ∧
    AntitoneOn π (Ici mR) ∧
    ConvexOn ℝ (Ici mR) π

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsDirectionallyConvexOn`. -/
lemma isDirectionallyConvexOn_def (mL mR : ℝ) (π : ℝ → ℝ) :
    IsDirectionallyConvexOn mL mR π =
      (mL ≤ mR ∧
        (∀ x, π x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc mL mR, π x = 1) ∧
        MonotoneOn π (Iic mL) ∧
        ConvexOn ℝ (Iic mL) π ∧
        AntitoneOn π (Ici mR) ∧
        ConvexOn ℝ (Ici mR) π) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsDirectionallyConvexOn`. -/
lemma isDirectionallyConvexOn_iff (mL mR : ℝ) (π : ℝ → ℝ) :
    IsDirectionallyConvexOn mL mR π ↔
      mL ≤ mR ∧
        (∀ x, π x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc mL mR, π x = 1) ∧
        MonotoneOn π (Iic mL) ∧
        ConvexOn ℝ (Iic mL) π ∧
        AntitoneOn π (Ici mR) ∧
        ConvexOn ℝ (Ici mR) π := by rfl

/-- Reflection symmetry: if `π` is directionally convex on `[mL, mR]`, then `fun x ↦ π (-x)` is
directionally convex on `[-mR, -mL]`. -/
theorem IsDirectionallyConvexOn.neg {mL mR : ℝ} {π : ℝ → ℝ}
    (h : IsDirectionallyConvexOn mL mR π) :
    IsDirectionallyConvexOn (-mR) (-mL) (fun x ↦ π (-x)) := by
  rcases h with ⟨hm, hIcc, hmode, hmonoL, hcvxL, hantiR, hcvxR⟩
  refine ⟨neg_le_neg hm, fun x ↦ hIcc (-x), fun x hx ↦ hmode (-x) ⟨by linarith [hx.2],
    by linarith [hx.1]⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hantiR (show mR ≤ -y by linarith [mem_Iic.mp hy])
      (show mR ≤ -x by linarith [mem_Iic.mp hx]) (neg_le_neg hxy)
  · refine ⟨convex_Iic (-mR), fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsmul : -(a • x + b • y) = a • (-x) + b • (-y) := by
      simp only [smul_eq_mul]; ring
    dsimp only
    rw [hsmul]
    exact hcvxR.2 (show mR ≤ -x by linarith [mem_Iic.mp hx])
      (show mR ≤ -y by linarith [mem_Iic.mp hy]) ha hb hab
  · intro x hx y hy hxy
    exact hmonoL (show -y ≤ mL by linarith [mem_Ici.mp hy])
      (show -x ≤ mL by linarith [mem_Ici.mp hx]) (neg_le_neg hxy)
  · refine ⟨convex_Ici (-mL), fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsmul : -(a • x + b • y) = a • (-x) + b • (-y) := by
      simp only [smul_eq_mul]; ring
    dsimp only
    rw [hsmul]
    exact hcvxL.2 (show -x ≤ mL by linarith [mem_Ici.mp hx])
      (show -y ≤ mL by linarith [mem_Ici.mp hy]) ha hb hab

end Predicate

/-! ### 2. Convexity of the Choquet level function on `(0, 1)` -/

section Convexity

private lemma convexOn_le_at_right {ℓ : ℝ → ℝ} (hℓ : ConvexOn ℝ univ ℓ) {m : ℝ}
    (hbdd : BddAbove (ℓ '' Iic m)) {x : ℝ} (hx : x ≤ m) : ℓ x ≤ ℓ m := by
  by_contra hlt
  push Not at hlt
  have hxm : x < m := lt_of_le_of_ne hx (fun heq ↦ lt_irrefl (ℓ m) (heq ▸ hlt))
  obtain ⟨M, hM⟩ := hbdd
  have hdiff : 0 < ℓ x - ℓ m := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - ℓ m) / (ℓ x - ℓ m))
  let k : ℕ := max n 1
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1))
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast le_max_right n 1
  have hkn : (n : ℝ) ≤ k := by exact_mod_cast le_max_left n 1
  let t : ℝ := 1 / (k : ℝ)
  let y : ℝ := m - (k : ℝ) * (m - x)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := div_le_one_of_le₀ hk_ge1 hkpos.le
  have hy_le : y ≤ m := by
    have hmx : 0 ≤ (k : ℝ) * (m - x) := mul_nonneg hkpos.le (sub_nonneg.mpr hx)
    linarith
  have hy_M : ℓ y ≤ M := hM (mem_image_of_mem ℓ hy_le)
  have hx_comb : (1 - t) • m + t • y = x := by
    simp only [smul_eq_mul, t, y]
    field_simp [hkpos.ne']
    ring
  have ht_sum : (1 - t) + t = 1 := by ring
  have hcvx := hℓ.2 (mem_univ m) (mem_univ y) (sub_nonneg.mpr ht1) ht0 ht_sum
  rw [hx_comb, smul_eq_mul, smul_eq_mul] at hcvx
  have hbound : ℓ x - ℓ m ≤ t * (M - ℓ m) := by linarith [mul_le_mul_of_nonneg_left hy_M ht0]
  have hmul : (k : ℝ) * (ℓ x - ℓ m) ≤ M - ℓ m := by
    have hle := mul_le_mul_of_nonneg_left hbound hkpos.le
    have hkt : (k : ℝ) * t = 1 := by simp only [t]; field_simp [hkpos.ne']
    rw [← mul_assoc, hkt, one_mul] at hle
    exact hle
  have hstrict : M - ℓ m < (k : ℝ) * (ℓ x - ℓ m) := by
    have hlt_k : (M - ℓ m) / (ℓ x - ℓ m) < k := hn.trans_le hkn
    exact (div_lt_iff₀ hdiff).mp hlt_k
  linarith

private lemma convexOn_Iic_left_extension {mL : ℝ} {π : ℝ → ℝ}
    (hmono : MonotoneOn π (Iic mL)) (hcvx : ConvexOn ℝ (Iic mL) π)
    (hIcc : ∀ x, π x ∈ Icc (0 : ℝ) 1) :
    let p := sSup (π '' Iio mL)
    let π' := fun x ↦ if x < mL then π x else p
    MonotoneOn π' (Iic mL) ∧ ConvexOn ℝ (Iic mL) π' := by
  intro p π'
  have hne : (Iio mL).Nonempty := ⟨mL - 1, sub_lt_self mL zero_lt_one⟩
  have hbdd : BddAbove (π '' Iio mL) := ⟨1, by rintro _ ⟨z, _, rfl⟩; exact (hIcc z).2⟩
  have hle_p : ∀ z < mL, π z ≤ p := fun z hz ↦ le_csSup hbdd (mem_image_of_mem π hz)
  have hmono' : MonotoneOn π' (Iic mL) := by
    intro x hx y hy hxy
    rcases lt_or_eq_of_le (mem_Iic.mp hx) with hxlt | hxm <;>
      rcases lt_or_eq_of_le (mem_Iic.mp hy) with hylt | hym
    · simp only [π', hxlt, hylt, ↓reduceIte]
      exact hmono (mem_Iic.mpr hxlt.le) (mem_Iic.mpr hylt.le) hxy
    · simp only [π', hxlt, hym, lt_irrefl, ↓reduceIte]
      exact hle_p x hxlt
    · exact absurd (hxm.symm ▸ hxy) (not_le_of_gt hylt)
    · simp only [π', hxm, hym, lt_irrefl, ↓reduceIte, le_rfl]
  have hcont : ContinuousOn π (Iio mL) := by
    have hc := hcvx.continuousOn_interior
    simp only [interior_Iic', nonempty_Ioi] at hc
    exact hc
  refine ⟨hmono', ⟨convex_Iic mL, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  have hz_le : a • x + b • y ≤ mL :=
    mem_Iic.mp ((convex_Iic mL) hx hy ha hb hab)
  simp only [smul_eq_mul] at hz_le ⊢
  rcases eq_or_lt_of_le hz_le with hzm | hz_lt
  · simp only [π', hzm, lt_irrefl, ↓reduceIte]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      have hym : y = mL := by linarith
      simp [hym]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        have hxm : x = mL := by linarith
        simp [hxm]
      · have hax0 : a * (mL - x) = 0 := by
          have h1 : 0 ≤ a * (mL - x) := mul_nonneg ha (sub_nonneg.mpr (mem_Iic.mp hx))
          have h2 : 0 ≤ b * (mL - y) := mul_nonneg hb (sub_nonneg.mpr (mem_Iic.mp hy))
          have h3 : a * (mL - x) + b * (mL - y) = 0 := by linear_combination mL * hab - hzm
          linarith
        have hby0 : b * (mL - y) = 0 := by
          have h1 : 0 ≤ a * (mL - x) := mul_nonneg ha (sub_nonneg.mpr (mem_Iic.mp hx))
          have h2 : 0 ≤ b * (mL - y) := mul_nonneg hb (sub_nonneg.mpr (mem_Iic.mp hy))
          have h3 : a * (mL - x) + b * (mL - y) = 0 := by linear_combination mL * hab - hzm
          linarith
        have hxm : x = mL := by
          have := (mul_eq_zero.mp hax0).resolve_left ha_pos.ne'
          linarith
        have hym : y = mL := by
          have := (mul_eq_zero.mp hby0).resolve_left hb_pos.ne'
          linarith
        simp only [hxm, hym, lt_irrefl mL, ↓reduceIte]
        rw [show a * p + b * p = (a + b) * p by ring, hab, one_mul]
  · simp only [π', hz_lt, ↓reduceIte]
    rcases lt_or_eq_of_le (mem_Iic.mp hx) with hxlt | hxm <;>
      rcases lt_or_eq_of_le (mem_Iic.mp hy) with hylt | hym
    · simp only [hxlt, hylt, ↓reduceIte]
      exact hcvx.2 hx hy ha hb hab
    · simp only [hxlt, hym, lt_irrefl, ↓reduceIte]
      let ySeq : ℕ → ℝ := fun n ↦ mL - (mL - x) / ((n : ℝ) + 2)
      let zSeq : ℕ → ℝ := fun n ↦ a * x + b * ySeq n
      have hmx : 0 < mL - x := sub_pos.mpr hxlt
      have hy_lt : ∀ n, ySeq n < mL := fun n ↦ sub_lt_self mL (by positivity)
      have hseq_le : ∀ n : ℕ, π (zSeq n) ≤ a * π x + b * p := fun n ↦ by
        have hstep := hcvx.2 hx (mem_Iic.mpr (hy_lt n).le) ha hb hab
        simp only [smul_eq_mul] at hstep
        have hyn_le : π (ySeq n) ≤ p := hle_p (ySeq n) (hy_lt n)
        exact hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hyn_le hb))
      have htend_y : Tendsto ySeq atTop (𝓝 mL) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (mL - x) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hcomp : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have h := hbase.comp (tendsto_add_atTop_nat 1)
            simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
              one_add_one_eq_two] using h
          simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hcomp
        simpa [ySeq] using tendsto_const_nhds.sub hdiv
      have htend_z : Tendsto zSeq atTop (𝓝 (a * x + b * mL)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul htend_y)
      have hz_target_lt : a * x + b * mL < mL := calc
        a * x + b * mL = a * x + b * y := by rw [hym]
        _ < mL := hz_lt
      have hcont_z : ContinuousAt π (a * x + b * mL) :=
        (hcont (a * x + b * mL) hz_target_lt).continuousAt (isOpen_Iio.mem_nhds hz_target_lt)
      have hgoal := le_of_tendsto (hcont_z.tendsto.comp htend_z) (Eventually.of_forall hseq_le)
      simpa [hym] using hgoal
    · simp only [hxm, hylt, lt_irrefl, ↓reduceIte]
      let xSeq : ℕ → ℝ := fun n ↦ mL - (mL - y) / ((n : ℝ) + 2)
      let zSeq : ℕ → ℝ := fun n ↦ a * xSeq n + b * y
      have hmy : 0 < mL - y := sub_pos.mpr hylt
      have hx_lt_s : ∀ n, xSeq n < mL := fun n ↦ sub_lt_self mL (by positivity)
      have hseq_le : ∀ n : ℕ, π (zSeq n) ≤ a * p + b * π y := fun n ↦ by
        have hstep := hcvx.2 (mem_Iic.mpr (hx_lt_s n).le) hy ha hb hab
        simp only [smul_eq_mul] at hstep
        have hxn_le : π (xSeq n) ≤ p := hle_p (xSeq n) (hx_lt_s n)
        exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hxn_le ha) le_rfl)
      have htend_x : Tendsto xSeq atTop (𝓝 mL) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (mL - y) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have hbase : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hcomp : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have h := hbase.comp (tendsto_add_atTop_nat 1)
            simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
              one_add_one_eq_two] using h
          simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hcomp
        simpa [xSeq] using tendsto_const_nhds.sub hdiv
      have htend_z : Tendsto zSeq atTop (𝓝 (a * mL + b * y)) :=
        (tendsto_const_nhds.mul htend_x).add tendsto_const_nhds
      have hz_target_lt : a * mL + b * y < mL := calc
        a * mL + b * y = a * x + b * y := by rw [hxm]
        _ < mL := hz_lt
      have hcont_z : ContinuousAt π (a * mL + b * y) :=
        (hcont (a * mL + b * y) hz_target_lt).continuousAt (isOpen_Iio.mem_nhds hz_target_lt)
      have hgoal := le_of_tendsto (hcont_z.tendsto.comp htend_z) (Eventually.of_forall hseq_le)
      simpa [hxm] using hgoal
    · exfalso
      have heq : a * x + b * y = mL := by
        rw [hxm, hym]
        linear_combination mL * hab
      linarith

private lemma point_le_convex_comb_of_left_branch {mL mR : ℝ} {π ℓ : ℝ → ℝ}
    (hdir : IsDirectionallyConvexOn mL mR π) (hℓ : ConvexOn ℝ univ ℓ)
    (hbdd : ∀ α ∈ Ioo (0 : ℝ) 1, BddAbove (ℓ '' plausibilityCut π α))
    {α₁ α₂ w₁ w₂ ϑ : ℝ} (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Ioo (0 : ℝ) 1)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1)
    (hϑ_lt : ϑ < mL) (hϑ_cut : w₁ * α₁ + w₂ * α₂ < π ϑ) :
    ℓ ϑ ≤ w₁ * possibilityChoquetLevel π ℓ α₁ + w₂ * possibilityChoquetLevel π ℓ α₂ := by
  rcases hdir with ⟨hm, hIcc, hmode, hmonoL, hcvxL, _, _⟩
  let h := possibilityChoquetLevel π ℓ
  let p := sSup (π '' Iio mL)
  let π' := fun x ↦ if x < mL then π x else p
  obtain ⟨hmono', hcvx'⟩ := convexOn_Iic_left_extension hmonoL hcvxL hIcc
  have hcont_π : ContinuousOn π (Iio mL) := by
    have hc := hcvxL.continuousOn_interior
    simp only [interior_Iic', nonempty_Ioi] at hc
    exact hc
  have hmL_mode : π mL = 1 := hmode mL ⟨le_rfl, hm⟩
  have hmL_cut1 : mL ∈ plausibilityCut π α₁ := by
    rw [mem_plausibilityCut_iff, hmL_mode]; exact hα₁.2
  have hmL_cut2 : mL ∈ plausibilityCut π α₂ := by
    rw [mem_plausibilityCut_iff, hmL_mode]; exact hα₂.2
  have hℓm_le1 : ℓ mL ≤ h α₁ := by
    rw [show h α₁ = sSup (ℓ '' plausibilityCut π α₁) from possibilityChoquetLevel_apply π ℓ α₁]
    exact le_csSup (hbdd α₁ hα₁) (mem_image_of_mem ℓ hmL_cut1)
  have hℓm_le2 : ℓ mL ≤ h α₂ := by
    rw [show h α₂ = sSup (ℓ '' plausibilityCut π α₂) from possibilityChoquetLevel_apply π ℓ α₂]
    exact le_csSup (hbdd α₂ hα₂) (mem_image_of_mem ℓ hmL_cut2)
  have hℓm_comb : ℓ mL ≤ w₁ * h α₁ + w₂ * h α₂ := calc
    ℓ mL = w₁ * ℓ mL + w₂ * ℓ mL := by rw [← add_mul, hw, one_mul]
    _ ≤ w₁ * h α₁ + w₂ * h α₂ := add_le_add
        (mul_le_mul_of_nonneg_left hℓm_le1 hw₁.le) (mul_le_mul_of_nonneg_left hℓm_le2 hw₂.le)
  let L₁ : Set ℝ := {x : ℝ | x ≤ mL ∧ π' x ≤ α₁}
  let L₂ : Set ℝ := {x : ℝ | x ≤ mL ∧ π' x ≤ α₂}
  by_cases hEmp1 : L₁ = ∅
  · have hsub1 : Iic mL ⊆ plausibilityCut π α₁ := by
      intro x hx
      rcases lt_or_eq_of_le (mem_Iic.mp hx) with hxlt | rfl
      · have hnot : x ∉ L₁ := hEmp1 ▸ notMem_empty x
        have hgt : α₁ < π' x := not_le.mp fun hle ↦ hnot ⟨mem_Iic.mp hx, hle⟩
        simpa [π', hxlt, mem_plausibilityCut_iff] using hgt
      · exact hmL_cut1
    have hbdd_Iic : BddAbove (ℓ '' Iic mL) := (hbdd α₁ hα₁).mono (image_mono hsub1)
    have hϑ_le1 : ℓ ϑ ≤ h α₁ := by
      rw [show h α₁ = sSup (ℓ '' plausibilityCut π α₁) from possibilityChoquetLevel_apply π ℓ α₁]
      exact le_csSup (hbdd α₁ hα₁) (mem_image_of_mem ℓ (hsub1 hϑ_lt.le))
    have hϑ_le_m : ℓ ϑ ≤ ℓ mL := convexOn_le_at_right hℓ hbdd_Iic hϑ_lt.le
    have hϑ_le2 : ℓ ϑ ≤ h α₂ := hϑ_le_m.trans hℓm_le2
    nlinarith
  · by_cases hEmp2 : L₂ = ∅
    · have hsub2 : Iic mL ⊆ plausibilityCut π α₂ := by
        intro x hx
        rcases lt_or_eq_of_le (mem_Iic.mp hx) with hxlt | rfl
        · have hnot : x ∉ L₂ := hEmp2 ▸ notMem_empty x
          have hgt : α₂ < π' x := not_le.mp fun hle ↦ hnot ⟨mem_Iic.mp hx, hle⟩
          simpa [π', hxlt, mem_plausibilityCut_iff] using hgt
        · exact hmL_cut2
      have hbdd_Iic : BddAbove (ℓ '' Iic mL) := (hbdd α₂ hα₂).mono (image_mono hsub2)
      have hϑ_le2 : ℓ ϑ ≤ h α₂ := by
        rw [show h α₂ = sSup (ℓ '' plausibilityCut π α₂) from possibilityChoquetLevel_apply π ℓ α₂]
        exact le_csSup (hbdd α₂ hα₂) (mem_image_of_mem ℓ (hsub2 hϑ_lt.le))
      have hϑ_le_m : ℓ ϑ ≤ ℓ mL := convexOn_le_at_right hℓ hbdd_Iic hϑ_lt.le
      have hϑ_le1 : ℓ ϑ ≤ h α₁ := hϑ_le_m.trans hℓm_le1
      nlinarith
    · have hne1 : L₁.Nonempty := nonempty_iff_ne_empty.mpr hEmp1
      have hne2 : L₂.Nonempty := nonempty_iff_ne_empty.mpr hEmp2
      have hbdd1 : BddAbove L₁ := ⟨mL, fun _ hx ↦ hx.1⟩
      have hbdd2 : BddAbove L₂ := ⟨mL, fun _ hx ↦ hx.1⟩
      let s₁ : ℝ := sSup L₁
      let s₂ : ℝ := sSup L₂
      have hs1_le : s₁ ≤ mL := csSup_le hne1 fun _ hx ↦ hx.1
      have hs2_le : s₂ ≤ mL := csSup_le hne2 fun _ hx ↦ hx.1
      have hsup_val : ∀ (L : Set ℝ) (a : ℝ), L.Nonempty → BddAbove L →
          L = {x : ℝ | x ≤ mL ∧ π' x ≤ a} → sSup L ≤ mL → π' (sSup L) ≤ a := by
        intro L a hL_ne hL_bdd hL_eq hsL
        rcases eq_or_lt_of_le hsL with hsm | hslt
        · rw [hsm]
          simp only [π', lt_irrefl mL, ↓reduceIte]
          have hne_Iio : (Iio mL).Nonempty := ⟨mL - 1, sub_lt_self mL zero_lt_one⟩
          refine csSup_le (hne_Iio.image π) ?_
          rintro _ ⟨z, hz, rfl⟩
          have hz_lt_s : z < sSup L := hsm.symm ▸ hz
          obtain ⟨x, hxL, hzx⟩ := (lt_csSup_iff hL_bdd hL_ne).mp hz_lt_s
          rw [hL_eq] at hxL
          have hmon := hmono' (mem_Iic.mpr hz.le) (mem_Iic.mpr hxL.1) hzx.le
          have hπz : π' z = π z := by simp [π', show z < mL from hz]
          exact hπz ▸ hmon.trans hxL.2
        · have hπs : π' (sSup L) = π (sSup L) := by simp [π', hslt]
          rw [hπs]
          refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          have hcont_at : ContinuousAt π (sSup L) :=
            (hcont_π (sSup L) hslt).continuousAt (isOpen_Iio.mem_nhds hslt)
          obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
          obtain ⟨x, hxL, hxgt⟩ := (lt_csSup_iff hL_bdd hL_ne).mp (sub_lt_self (sSup L) hδpos)
          have hxle : x ≤ sSup L := le_csSup hL_bdd hxL
          have hxlt_m : x < mL := hxle.trans_lt hslt
          have hdist : dist x (sSup L) < δ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxle)]
            linarith
          have hπ_dist := hδball hdist
          rw [Real.dist_eq] at hπ_dist
          rw [hL_eq] at hxL
          have hπx : π x = π' x := by simp [π', hxlt_m]
          linarith [(abs_lt.mp hπ_dist).1, hπx ▸ hxL.2]
      have hπ's1 : π' s₁ ≤ α₁ := hsup_val L₁ α₁ hne1 hbdd1 rfl hs1_le
      have hπ's2 : π' s₂ ≤ α₂ := hsup_val L₂ α₂ hne2 hbdd2 rfl hs2_le
      let xbar : ℝ := w₁ * s₁ + w₂ * s₂
      have hxbar_le : xbar ≤ mL := calc
        xbar = w₁ * s₁ + w₂ * s₂ := rfl
        _ ≤ w₁ * mL + w₂ * mL := add_le_add
            (mul_le_mul_of_nonneg_left hs1_le hw₁.le) (mul_le_mul_of_nonneg_left hs2_le hw₂.le)
        _ = mL := by rw [← add_mul, hw, one_mul]
      have hπ'xbar : π' xbar ≤ w₁ * α₁ + w₂ * α₂ := by
        have hstep := hcvx'.2 (mem_Iic.mpr hs1_le) (mem_Iic.mpr hs2_le) hw₁.le hw₂.le hw
        simp only [smul_eq_mul] at hstep
        exact hstep.trans (by nlinarith)
      have hπ'ϑ : π' ϑ = π ϑ := by simp [π', hϑ_lt]
      have hxbar_lt_ϑ : xbar < ϑ := by
        by_contra hle
        push Not at hle
        have hmon := hmono' (mem_Iic.mpr hϑ_lt.le) (mem_Iic.mpr hxbar_le) hle
        linarith
      let δ : ℝ := (ϑ - xbar) / 2
      have hδpos : 0 < δ := half_pos (sub_pos.mpr hxbar_lt_ϑ)
      let t₁ : ℝ := min mL (s₁ + δ)
      let t₂ : ℝ := min mL (s₂ + δ)
      have ht_cut : ∀ (s α : ℝ) (L : Set ℝ), L = {x : ℝ | x ≤ mL ∧ π' x ≤ α} → s = sSup L →
          α < 1 → s ≤ mL → min mL (s + δ) ∈ plausibilityCut π α := by
        intro s α L hL_eq hs hα1 hs_le
        rcases lt_or_eq_of_le hs_le with hslt | hsm
        · have ht_lt : min mL (s + δ) ≤ mL := min_le_left _ _
          have hs_lt_t : s < min mL (s + δ) := lt_min hslt (lt_add_of_pos_right s hδpos)
          have hnot_mem : min mL (s + δ) ∉ L := fun hmem ↦ by
            have hle_s : min mL (s + δ) ≤ sSup L :=
              le_csSup ⟨mL, fun _ hx ↦ (hL_eq ▸ hx).1⟩ hmem
            rw [← hs] at hle_s
            exact not_le_of_gt hs_lt_t hle_s
          rw [hL_eq] at hnot_mem
          have hgt_π' : α < π' (min mL (s + δ)) :=
            not_le.mp fun hle ↦ hnot_mem ⟨ht_lt, hle⟩
          rcases lt_or_eq_of_le ht_lt with htm | hteq
          · simpa [π', htm, mem_plausibilityCut_iff] using hgt_π'
          · rw [mem_plausibilityCut_iff, hteq, hmL_mode]
            exact hα1
        · rw [hsm, min_eq_left (by linarith), mem_plausibilityCut_iff, hmL_mode]
          exact hα1
      have ht1_cut : t₁ ∈ plausibilityCut π α₁ := ht_cut s₁ α₁ L₁ rfl rfl hα₁.2 hs1_le
      have ht2_cut : t₂ ∈ plausibilityCut π α₂ := ht_cut s₂ α₂ L₂ rfl rfl hα₂.2 hs2_le
      have hℓt1 : ℓ t₁ ≤ h α₁ := by
        rw [show h α₁ = sSup (ℓ '' plausibilityCut π α₁) from possibilityChoquetLevel_apply π ℓ α₁]
        exact le_csSup (hbdd α₁ hα₁) (mem_image_of_mem ℓ ht1_cut)
      have hℓt2 : ℓ t₂ ≤ h α₂ := by
        rw [show h α₂ = sSup (ℓ '' plausibilityCut π α₂) from possibilityChoquetLevel_apply π ℓ α₂]
        exact le_csSup (hbdd α₂ hα₂) (mem_image_of_mem ℓ ht2_cut)
      let tbar : ℝ := w₁ * t₁ + w₂ * t₂
      have htbar_lt_ϑ : tbar < ϑ := by
        have ht1_le : t₁ ≤ s₁ + δ := min_le_right _ _
        have ht2_le : t₂ ≤ s₂ + δ := min_le_right _ _
        have h1 : tbar ≤ w₁ * (s₁ + δ) + w₂ * (s₂ + δ) := by nlinarith
        have h2 : w₁ * (s₁ + δ) + w₂ * (s₂ + δ) = xbar + δ := by
          calc w₁ * (s₁ + δ) + w₂ * (s₂ + δ) = (w₁ * s₁ + w₂ * s₂) + (w₁ + w₂) * δ := by ring
            _ = xbar + δ := by rw [hw, one_mul]
        have h3 : xbar + δ < ϑ := by dsimp [δ]; linarith
        linarith
      have hℓ_tbar : ℓ tbar ≤ w₁ * h α₁ + w₂ * h α₂ := by
        have hstep := hℓ.2 (mem_univ t₁) (mem_univ t₂) hw₁.le hw₂.le hw
        simp only [smul_eq_mul] at hstep
        exact hstep.trans (by nlinarith)
      let a : ℝ := (mL - ϑ) / (mL - tbar)
      have hm_sub : 0 < mL - tbar := sub_pos.mpr (htbar_lt_ϑ.trans hϑ_lt)
      have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hϑ_lt.le) hm_sub.le
      have ha1 : a ≤ 1 := (div_le_one hm_sub).mpr (by linarith)
      have hcomb : a • tbar + (1 - a) • mL = ϑ := by
        simp only [smul_eq_mul, a]
        field_simp [hm_sub.ne']
        ring
      have ha_sum : a + (1 - a) = 1 := by ring
      have hfinal := hℓ.2 (mem_univ tbar) (mem_univ mL) ha0 (sub_nonneg.mpr ha1) ha_sum
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hfinal
      have hR1 : a * ℓ tbar ≤ a * (w₁ * h α₁ + w₂ * h α₂) :=
        mul_le_mul_of_nonneg_left hℓ_tbar ha0
      have hR2 : (1 - a) * ℓ mL ≤ (1 - a) * (w₁ * h α₁ + w₂ * h α₂) :=
        mul_le_mul_of_nonneg_left hℓm_comb (sub_nonneg.mpr ha1)
      linarith

/-- **Convexity of the Choquet level function on `(0, 1)`**: if `π : ℝ → ℝ` is directionally convex
on `[mL, mR]`, `ℓ : ℝ → ℝ` is globally convex, and `ℓ` is bounded above on every cut
`plausibilityCut π α` (`α ∈ (0, 1)`), then `possibilityChoquetLevel π ℓ` is convex on
`Ioo (0 : ℝ) 1`. -/
theorem convexOn_Ioo_possibilityChoquetLevel {mL mR : ℝ} {π ℓ : ℝ → ℝ}
    (hdir : IsDirectionallyConvexOn mL mR π) (hℓ : ConvexOn ℝ univ ℓ)
    (hbdd : ∀ α ∈ Ioo (0 : ℝ) 1, BddAbove (ℓ '' plausibilityCut π α)) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (possibilityChoquetLevel π ℓ) := by
  refine ⟨convex_Ioo 0 1, fun α₁ hα₁ α₂ hα₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  let h := possibilityChoquetLevel π ℓ
  let α : ℝ := w₁ • α₁ + w₂ • α₂
  have hα_mem : α ∈ Ioo (0 : ℝ) 1 := (convex_Ioo (0 : ℝ) 1) hα₁ hα₂ hw₁ hw₂ hw
  have hmodeL : mL ∈ plausibilityCut π α := by
    have hmL : π mL = 1 := hdir.2.2.1 mL ⟨le_rfl, hdir.1⟩
    rw [mem_plausibilityCut_iff, hmL]
    exact hα_mem.2
  have hne : (plausibilityCut π α).Nonempty := ⟨mL, hmodeL⟩
  simp only [smul_eq_mul] at hα_mem hne ⊢
  change h (w₁ * α₁ + w₂ * α₂) ≤ w₁ * h α₁ + w₂ * h α₂
  dsimp only [h]
  rw [possibilityChoquetLevel_apply]
  refine csSup_le (hne.image ℓ) ?_
  rintro _ ⟨ϑ, hϑ, rfl⟩
  rw [mem_plausibilityCut_iff] at hϑ
  rcases eq_or_lt_of_le hw₁ with rfl | hw1_pos
  · have hw2_1 : w₂ = 1 := by linarith
    subst hw2_1
    simp only [zero_mul, zero_add, one_mul] at hϑ ⊢
    rw [possibilityChoquetLevel_apply]
    exact le_csSup (hbdd α₂ hα₂) (mem_image_of_mem ℓ (mem_plausibilityCut_iff.mpr hϑ))
  · rcases eq_or_lt_of_le hw₂ with rfl | hw2_pos
    · have hw1_1 : w₁ = 1 := by linarith
      subst hw1_1
      simp only [zero_mul, add_zero, one_mul] at hϑ ⊢
      rw [possibilityChoquetLevel_apply]
      exact le_csSup (hbdd α₁ hα₁) (mem_image_of_mem ℓ (mem_plausibilityCut_iff.mpr hϑ))
    · by_cases hL : ϑ < mL
      · exact point_le_convex_comb_of_left_branch hdir hℓ hbdd hα₁ hα₂ hw1_pos hw2_pos hw hL hϑ
      · push Not at hL
        by_cases hR : ϑ ≤ mR
        · have hmode : π ϑ = 1 := hdir.2.2.1 ϑ ⟨hL, hR⟩
          have hϑ1 : ϑ ∈ plausibilityCut π α₁ := by
            rw [mem_plausibilityCut_iff, hmode]; exact hα₁.2
          have hϑ2 : ϑ ∈ plausibilityCut π α₂ := by
            rw [mem_plausibilityCut_iff, hmode]; exact hα₂.2
          have hle1 : ℓ ϑ ≤ h α₁ := by
            rw [show h α₁ = sSup (ℓ '' plausibilityCut π α₁) from
              possibilityChoquetLevel_apply π ℓ α₁]
            exact le_csSup (hbdd α₁ hα₁) (mem_image_of_mem ℓ hϑ1)
          have hle2 : ℓ ϑ ≤ h α₂ := by
            rw [show h α₂ = sSup (ℓ '' plausibilityCut π α₂) from
              possibilityChoquetLevel_apply π ℓ α₂]
            exact le_csSup (hbdd α₂ hα₂) (mem_image_of_mem ℓ hϑ2)
          calc ℓ ϑ = w₁ * ℓ ϑ + w₂ * ℓ ϑ := by rw [← add_mul, hw, one_mul]
            _ ≤ w₁ * h α₁ + w₂ * h α₂ := add_le_add
                (mul_le_mul_of_nonneg_left hle1 hw1_pos.le)
                (mul_le_mul_of_nonneg_left hle2 hw2_pos.le)
        · push Not at hR
          let π' : ℝ → ℝ := fun x ↦ π (-x)
          let ℓ' : ℝ → ℝ := fun x ↦ ℓ (-x)
          have hdir' : IsDirectionallyConvexOn (-mR) (-mL) π' := hdir.neg
          have hℓ' : ConvexOn ℝ univ ℓ' := by
            refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
            have hsmul : -(a • x + b • y) = a • (-x) + b • (-y) := by
              simp only [smul_eq_mul]; ring
            dsimp only [ℓ']
            rw [hsmul]
            exact hℓ.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
          have hImg_eq : ∀ γ : ℝ, ℓ' '' plausibilityCut π' γ = ℓ '' plausibilityCut π γ := by
            intro γ
            ext y
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact ⟨-x, by simpa [π', mem_plausibilityCut_iff] using hx, rfl⟩
            · rintro ⟨x, hx, rfl⟩
              exact ⟨-x, by simpa [π', mem_plausibilityCut_iff] using hx, by simp [ℓ']⟩
          have hbdd' : ∀ γ ∈ Ioo (0 : ℝ) 1, BddAbove (ℓ' '' plausibilityCut π' γ) := by
            intro γ hγ; rw [hImg_eq]; exact hbdd γ hγ
          have hlevel_eq : ∀ γ : ℝ, possibilityChoquetLevel π' ℓ' γ = h γ := by
            intro γ; simp only [h, possibilityChoquetLevel_apply, hImg_eq]
          have hneg := point_le_convex_comb_of_left_branch hdir' hℓ' hbdd' hα₁ hα₂
            hw1_pos hw2_pos hw (neg_lt_neg hR) (by simpa [π'] using hϑ)
          calc ℓ ϑ = ℓ' (-ϑ) := by simp [ℓ']
            _ ≤ w₁ * possibilityChoquetLevel π' ℓ' α₁ +
                  w₂ * possibilityChoquetLevel π' ℓ' α₂ := hneg
            _ = w₁ * h α₁ + w₂ * h α₂ := by rw [hlevel_eq α₁, hlevel_eq α₂]

end Convexity

/-! ### 3. Half-contour Choquet midpoint lower bound and closed-interval counterexample -/

section MidpointAndCounterexample

/-- Midpoint Jensen lower bound for any convex function `h : ℝ → ℝ` on `(0, 1)` that is
interval-integrable on `0..p` for `p ∈ (0, 1]`: `p * h (p / 2) ≤ ∫ α in (0 : ℝ)..p, h α`. -/
theorem mul_half_le_intervalIntegral_of_convexOn_Ioo {h : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Ioo (0 : ℝ) 1) h) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1)
    (hint : IntervalIntegrable h volume 0 p) :
    p * h (p / 2) ≤ ∫ α in (0 : ℝ)..p, h α := by
  have hIoo : IntegrableOn h (Ioo (0 : ℝ) p) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp.1.le).mp hint).congr_set_ae Ioo_ae_eq_Ioc
  have hint_sub : IntervalIntegrable (fun α ↦ h (p - α)) volume 0 p := by
    have hcomp := hint.comp_sub_left p
    rw [sub_zero, sub_self] at hcomp
    exact hcomp.symm
  have hIoo_sub : IntegrableOn (fun α ↦ h (p - α)) (Ioo (0 : ℝ) p) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp.1.le).mp hint_sub).congr_set_ae
      Ioo_ae_eq_Ioc
  have havg_int : IntegrableOn (fun α ↦ (1 / 2 : ℝ) * h α + (1 / 2 : ℝ) * h (p - α))
      (Ioo (0 : ℝ) p) volume :=
    (hIoo.const_mul (1 / 2)).add (hIoo_sub.const_mul (1 / 2))
  have hmono :
      (∫ _ in Ioo (0 : ℝ) p, h (p / 2)) ≤
        ∫ α in Ioo (0 : ℝ) p, (1 / 2 : ℝ) * h α + (1 / 2 : ℝ) * h (p - α) := by
    refine setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioo]))
      havg_int measurableSet_Ioo fun α hα ↦ ?_
    have hα_01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans_le hp.2⟩
    have hsub_01 : p - α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, by linarith [hα.1, hp.2]⟩
    have hcomb : (1 / 2 : ℝ) * α + (1 / 2 : ℝ) * (p - α) = p / 2 := by ring
    have hstep := hcvx.2 hα_01 hsub_01
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hstep
    rw [hcomb] at hstep
    exact hstep
  have hconst_eq : (∫ _ in Ioo (0 : ℝ) p, h (p / 2)) = p * h (p / 2) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hp.1.le, smul_eq_mul]
  have hsub_eq : (∫ α in Ioo (0 : ℝ) p, h (p - α)) = ∫ α in Ioo (0 : ℝ) p, h α := by
    calc ∫ α in Ioo (0 : ℝ) p, h (p - α)
        = ∫ α in Ioc (0 : ℝ) p, h (p - α) := setIntegral_congr_set Ioo_ae_eq_Ioc
      _ = ∫ α in (0 : ℝ)..p, h (p - α) :=
          (intervalIntegral.integral_of_le hp.1.le).symm
      _ = ∫ α in (0 : ℝ)..p, h α := by
          rw [intervalIntegral.integral_comp_sub_left h p, sub_self, sub_zero]
      _ = ∫ α in Ioc (0 : ℝ) p, h α := intervalIntegral.integral_of_le hp.1.le
      _ = ∫ α in Ioo (0 : ℝ) p, h α := setIntegral_congr_set Ioo_ae_eq_Ioc.symm
  have hrhs_eq :
      (∫ α in Ioo (0 : ℝ) p, (1 / 2 : ℝ) * h α + (1 / 2 : ℝ) * h (p - α)) =
        ∫ α in (0 : ℝ)..p, h α := by
    rw [integral_add (hIoo.const_mul (1 / 2)) (hIoo_sub.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, hsub_eq]
    have hsum : (1 / 2 : ℝ) * (∫ α in Ioo (0 : ℝ) p, h α) +
        (1 / 2 : ℝ) * (∫ α in Ioo (0 : ℝ) p, h α) = ∫ α in Ioo (0 : ℝ) p, h α := by ring
    rw [hsum, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp.1.le]
  linarith

/-- Backwards-compatible alias of `mul_half_le_intervalIntegral_of_convexOn_Ioo`. -/
theorem mul_possibilityChoquetLevel_half_le_intervalIntegral {h : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Ioo (0 : ℝ) 1) h) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1)
    (hint : IntervalIntegrable h volume 0 p) :
    p * h (p / 2) ≤ ∫ α in (0 : ℝ)..p, h α :=
  mul_half_le_intervalIntegral_of_convexOn_Ioo hcvx hp hint

/-- **Half-contour Choquet lower bound**: when `π : ℝ → ℝ` is directionally convex on `[mL, mR]`,
`ℓ : ℝ → ℝ` is nonnegative and convex on `ℝ`, cut-bounded on `(0, 1)`, and
`possibilityChoquetLevel π ℓ` is interval-integrable on `0..1`,
`π θ * possibilityChoquetLevel π ℓ (π θ / 2) ≤ possibilityChoquet π ℓ` for every `θ : ℝ`. -/
theorem mul_possibilityChoquetLevel_half_le_possibilityChoquet {mL mR : ℝ} {π ℓ : ℝ → ℝ}
    (hdir : IsDirectionallyConvexOn mL mR π) (hℓ : ConvexOn ℝ univ ℓ)
    (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hbdd : ∀ α ∈ Ioo (0 : ℝ) 1, BddAbove (ℓ '' plausibilityCut π α))
    (hint : IntervalIntegrable (possibilityChoquetLevel π ℓ) volume 0 1) (θ : ℝ) :
    π θ * possibilityChoquetLevel π ℓ (π θ / 2) ≤ possibilityChoquet π ℓ := by
  have hπ_0 : 0 ≤ π θ := (hdir.2.1 θ).1
  have hπ_1 : π θ ≤ 1 := (hdir.2.1 θ).2
  by_cases hpos : 0 < π θ
  · have hcvx : ConvexOn ℝ (Ioo (0 : ℝ) 1) (possibilityChoquetLevel π ℓ) :=
      convexOn_Ioo_possibilityChoquetLevel hdir hℓ hbdd
    have hint0p : IntervalIntegrable (possibilityChoquetLevel π ℓ) volume 0 (π θ) :=
      hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ⟨hπ_0, hπ_1⟩)))
    have hintp1 : IntervalIntegrable (possibilityChoquetLevel π ℓ) volume (π θ) 1 :=
      hint.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ⟨hπ_0, hπ_1⟩)) right_mem_uIcc)
    have hmid := mul_half_le_intervalIntegral_of_convexOn_Ioo hcvx ⟨hpos, hπ_1⟩ hint0p
    have htail_nonneg : 0 ≤ ∫ α in π θ..1, possibilityChoquetLevel π ℓ α :=
      intervalIntegral.integral_nonneg hπ_1 fun α _ ↦ possibilityChoquetLevel_nonneg hℓ_nonneg α
    have hsplit : possibilityChoquet π ℓ =
        (∫ α in (0 : ℝ)..π θ, possibilityChoquetLevel π ℓ α) +
          ∫ α in π θ..1, possibilityChoquetLevel π ℓ α := by
      rw [possibilityChoquet_def]
      exact (intervalIntegral.integral_add_adjacent_intervals hint0p hintp1).symm
    linarith
  · have heq0 : π θ = 0 := le_antisymm (not_lt.mp hpos) hπ_0
    rw [heq0, zero_mul]
    exact possibilityChoquet_nonneg hℓ_nonneg

/-- Counterexample showing that `possibilityChoquetLevel π ℓ` need not be convex on the closed
interval `[0, 1]`, even for the standard symmetric tent contour `π x = max 0 (1 - |x|)`
(directionally convex on `[0, 0]`) and convex quadratic loss `ℓ x = (x - 2) ^ 2`: at `α = 0`
the strict cut `{x | 0 < π x} = (-1, 1)` gives `h(0) = 9`, while at `α = 1` the strict cut
`plausibilityCut π 1` is empty so Lean's real-supremum convention `sSup ∅ = 0` forces `h(1) = 0`,
and at `α = 1/2` the cut `(-1/2, 1/2)` gives `h(1/2) = 25/4 > 9/2`. (By contrast, the continuous
extension of `h` from `(0, 1)` to `[0, 1]` is convex for this tent contour.) -/
theorem exists_not_convexOn_Icc_possibilityChoquetLevel :
    ∃ (π ℓ : ℝ → ℝ),
      IsDirectionallyConvexOn 0 0 π ∧
        ConvexOn ℝ univ ℓ ∧
        (∀ x, 0 ≤ ℓ x) ∧
        (∀ α ∈ Ioo (0 : ℝ) 1, BddAbove (ℓ '' plausibilityCut π α)) ∧
        ¬ ConvexOn ℝ (Icc (0 : ℝ) 1) (possibilityChoquetLevel π ℓ) := by
  let π : ℝ → ℝ := fun x ↦ max 0 (1 - |x|)
  let ℓ : ℝ → ℝ := fun x ↦ (x - 2) ^ 2
  refine ⟨π, ℓ, ?_, ?_, fun x ↦ sq_nonneg (x - 2), ?_, ?_⟩
  · refine ⟨le_rfl, fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg x])⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hx0 : x = 0 := le_antisymm hx.2 hx.1
      simp [π, hx0]
    · intro x hx y hy hxy
      have hx' : π x = max 0 (1 + x) := by simp [π, abs_of_nonpos (mem_Iic.mp hx)]
      have hy' : π y = max 0 (1 + y) := by simp [π, abs_of_nonpos (mem_Iic.mp hy)]
      rw [hx', hy']
      exact max_le_max le_rfl (by linarith)
    · have hlin : ConvexOn ℝ (Iic (0 : ℝ)) (fun x ↦ (1 : ℝ) + x) :=
        ((convexOn_id (convex_Iic 0)).add_const 1).congr fun x _ ↦ by simp [add_comm]
      exact ((convexOn_const 0 (convex_Iic 0)).sup hlin).congr fun x hx ↦ by
        simp [π, abs_of_nonpos (mem_Iic.mp hx)]
    · intro x hx y hy hxy
      have hx' : π x = max 0 (1 - x) := by simp [π, abs_of_nonneg (mem_Ici.mp hx)]
      have hy' : π y = max 0 (1 - y) := by simp [π, abs_of_nonneg (mem_Ici.mp hy)]
      rw [hx', hy']
      exact max_le_max le_rfl (by linarith)
    · have hlin : ConvexOn ℝ (Ici (0 : ℝ)) (fun x ↦ (1 : ℝ) - x) := by
        refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
        simp only [smul_eq_mul]
        linarith
      exact ((convexOn_const 0 (convex_Ici 0)).sup hlin).congr fun x hx ↦ by
        simp [π, abs_of_nonneg (mem_Ici.mp hx)]
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hquad :
        a * (x - 2) ^ 2 + b * (y - 2) ^ 2 - (a * x + b * y - 2) ^ 2 =
          a * b * (x - y) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    simp only [smul_eq_mul, ℓ]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  · intro α hα
    refine ⟨9, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_plausibilityCut_iff] at hx
    have hlt : α < 1 - |x| := (lt_max_iff.mp hx).resolve_left (not_lt_of_ge hα.1.le)
    have hx_abs : |x| < 1 := by linarith [hα.1]
    have hx1 : -1 < x ∧ x < 1 := abs_lt.mp hx_abs
    have hx2 : |x - 2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_sq : (x - 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [← sq_abs (x - 2)]
      exact sq_le_sq' (by linarith [abs_nonneg (x - 2)]) hx2
    exact hx_sq.trans_eq (by norm_num)
  · intro hcvx
    have h0 : possibilityChoquetLevel π ℓ 0 = 9 := by
      rw [possibilityChoquetLevel_apply]
      refine le_antisymm (csSup_le ?_ ?_) ?_
      · exact ⟨ℓ 0, mem_image_of_mem ℓ (by simp [π])⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [mem_plausibilityCut_iff] at hx
        have hlt : 0 < 1 - |x| := lt_max_iff.mp hx |>.resolve_left (lt_irrefl 0)
        have hx1 : -1 < x ∧ x < 1 := abs_lt.mp (by linarith)
        have hx2 : |x - 2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hx_sq : (x - 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [← sq_abs (x - 2)]
          exact sq_le_sq' (by linarith [abs_nonneg (x - 2)]) hx2
        exact hx_sq.trans_eq (by norm_num)
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        let δ := min (1 / 2 : ℝ) (ε / 12)
        have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
        have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
        let x := -1 + δ
        have hcut : x ∈ plausibilityCut π 0 := by
          rw [mem_plausibilityCut_iff]
          have hax : |x| = 1 - δ := by
            rw [abs_of_nonpos (by linarith)]; ring
          simp [π, hax, hδ0]
        have hbdd0 : BddAbove (ℓ '' plausibilityCut π 0) := by
          refine ⟨9, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          rw [mem_plausibilityCut_iff] at hy
          have hlt : 0 < 1 - |y| := lt_max_iff.mp hy |>.resolve_left (lt_irrefl 0)
          have hy1 : -1 < y ∧ y < 1 := abs_lt.mp (by linarith)
          have hy2 : |y - 2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hy_sq : (y - 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
            rw [← sq_abs (y - 2)]
            exact sq_le_sq' (by linarith [abs_nonneg (y - 2)]) hy2
          exact hy_sq.trans_eq (by norm_num)
        have hle := le_csSup hbdd0 (mem_image_of_mem ℓ hcut)
        have hδ_le : δ ≤ ε / 12 := min_le_right _ _
        have hcalc : 9 < ℓ x + ε := by
          dsimp only [ℓ, x]
          have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
          linarith
        linarith
    have h1 : possibilityChoquetLevel π ℓ 1 = 0 := by
      have hemp : plausibilityCut π 1 = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        rw [mem_plausibilityCut_iff] at hx
        have : π x ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg x])
        linarith
      simp [hemp]
    have hhalf : (25 / 4 : ℝ) ≤ possibilityChoquetLevel π ℓ (1 / 2) := by
      rw [possibilityChoquetLevel_apply]
      have hbdd_h : BddAbove (ℓ '' plausibilityCut π (1 / 2)) := by
        refine ⟨9, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [mem_plausibilityCut_iff] at hy
        have hlt : (1 / 2 : ℝ) < 1 - |y| := lt_max_iff.mp hy |>.resolve_left (by norm_num)
        have hy1 : -1 < y ∧ y < 1 := abs_lt.mp (by linarith)
        have hy2 : |y - 2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hy_sq : (y - 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [← sq_abs (y - 2)]
          exact sq_le_sq' (by linarith [abs_nonneg (y - 2)]) hy2
        exact hy_sq.trans_eq (by norm_num)
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let δ := min (1 / 4 : ℝ) (ε / 10)
      have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
      have hcut' : (-1 / 2 + δ : ℝ) ∈ plausibilityCut π (1 / 2) := by
        rw [mem_plausibilityCut_iff]
        have hax : |(-1 / 2 + δ : ℝ)| = 1 / 2 - δ := by
          have : (-1 / 2 + δ : ℝ) ≤ 0 := by linarith [min_le_left (1 / 4 : ℝ) (ε / 10)]
          rw [abs_of_nonpos this]; ring
        dsimp only [π]
        rw [hax]
        exact lt_max_of_lt_right (by linarith)
      have hle' := le_csSup hbdd_h (mem_image_of_mem ℓ hcut')
      have hδ_le : δ ≤ ε / 10 := min_le_right _ _
      have hcalc : (25 / 4 : ℝ) < ℓ (-1 / 2 + δ) + ε := by
        dsimp only [ℓ]
        have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
        linarith
      linarith
    have hineq := hcvx.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hcomb : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by
      simp only [smul_eq_mul]; norm_num
    rw [hcomb] at hineq
    simp only [smul_eq_mul, h0, h1] at hineq
    linarith

end MidpointAndCounterexample

end PaperLib.ProbabilityTheory
