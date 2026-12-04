/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyperbolicLinear

/-!
# Bohr Almost Periodic Functions, Uniform Families, and Sequences

Supplements for `ODE.IsBohrAlmostPeriodic` (from `PaperLib.Analysis.ODE.HyperbolicLinear`),
uniform-in-parameter Bohr almost periodicity `ODE.IsBohrAlmostPeriodicUniformOn`, almost periodic
sequences `ODE.IsAlmostPeriodicSeq`, Bochner finite-net common almost-period theorems over `ℝ` and
`ℤ`, and concrete positive and negative witnesses.

## Main declarations

* `ODE.IsBohrAlmostPeriodic`: `ODE.isBohrAlmostPeriodic_iff_lt`,
  `ODE.IsBohrAlmostPeriodic.uniformContinuous`,
  `ODE.IsBohrAlmostPeriodic.exists_finset_approx_translate`, algebraic/composition closure
  (`.neg`, `.add`, `.sub`, `.smul`, `.mul`, `.abs`, `.norm`, `.prod`, `.pi`, `.comp_add_right`,
  `.comp_mul_left`, `.comp_uniformContinuousOn`, `.comp_continuous_of_isCompact`,
  `.of_tendstoUniformly`), `ODE.isBohrAlmostPeriodic_of_periodic`,
  `ODE.IsBohrAlmostPeriodic.restrict_int`.
* `ODE.IsBohrAlmostPeriodicUniformOn` (`_def`, `_iff`, `_iff_lt`, `_const`, `.mono`,
  `.comp_mul_left`, `ODE.isBohrAlmostPeriodicUniformOn_of_lipschitzOn`, `.uniformContinuousOn`,
  `.exists_finset_approx_translate`, `.comp_isBohrAlmostPeriodic`).
* `ODE.IsAlmostPeriodicSeq` (`_def`, `_iff`, `_iff_lt`, `_const`, `.isBounded_range`,
  `.exists_finset_approx_translate`, `.prod`, `.pi`, `.neg`, `.add`, `.sub`, `.smul`, `.mul`,
  `.norm`, `.abs`, `.of_tendstoUniformly`).
* `ODE.exists_common_almostPeriod_bohr_real`, `ODE.exists_common_almostPeriod_bohr_seq`.
* `ODE.isBohrAlmostPeriodic_sin`, `ODE.isBohrAlmostPeriodic_cos`,
  `ODE.isBohrAlmostPeriodic_sin_mul`, `ODE.not_isBohrAlmostPeriodic_id`,
  `ODE.not_isBohrAlmostPeriodic_inv_one_add_sq`, `ODE.isAlmostPeriodicSeq_sin_mul`,
  `ODE.not_isAlmostPeriodicSeq_id`.
-/

@[expose] public section

open Filter Set Topology

namespace ODE

/-! ### Private Helpers -/

private lemma norm_sub_le_three {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    (add_le_add (norm_sub_le_norm_sub_add_norm_sub a b c) le_rfl)

private lemma norm_mul_sub_mul_le {A : Type*} [NormedRing A] {a₁ a₂ b₁ b₂ : A} {M₁ M₂ η : ℝ}
    (ha : ‖a₁ - a₂‖ ≤ η) (hb : ‖b₁ - b₂‖ ≤ η) (haM : ‖a₂‖ ≤ M₁) (hbM : ‖b₁‖ ≤ M₂)
    (hη : 0 ≤ η) (hM₁ : 0 ≤ M₁) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤ (M₁ + M₂ + 1) * η := by
  have heq : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
    rw [sub_mul, mul_sub]; abel
  calc ‖a₁ * b₁ - a₂ * b₂‖
      ≤ ‖a₁ - a₂‖ * ‖b₁‖ + ‖a₂‖ * ‖b₁ - b₂‖ := by
        rw [heq]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ η * M₂ + M₁ * η :=
        add_le_add (mul_le_mul ha hbM (norm_nonneg _) hη) (mul_le_mul haM hb (norm_nonneg _) hM₁)
    _ ≤ (M₁ + M₂ + 1) * η := by nlinarith

private lemma norm_shift_sub_le {α E : Type*} [AddCommGroup α] [NormedAddCommGroup E]
    (f : α → E) {h h₀ s : α} {δ : ℝ} (h1 : ∀ t : α, ‖f (t + h) - f (t + s)‖ ≤ δ)
    (h2 : ∀ t : α, ‖f (t + h₀) - f (t + s)‖ ≤ δ) (t : α) :
    ‖f (t + (h - h₀)) - f t‖ ≤ 2 * δ := by
  have ht := h1 (t - h₀); have ht₀ := h2 (t - h₀)
  rw [show t - h₀ + h = t + (h - h₀) by abel] at ht
  rw [show t - h₀ + h₀ = t by abel] at ht₀
  calc ‖f (t + (h - h₀)) - f t‖
      ≤ ‖f (t + (h - h₀)) - f (t - h₀ + s)‖ + ‖f (t - h₀ + s) - f t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + δ := by rw [norm_sub_rev (f (t - h₀ + s)) (f t)]; exact add_le_add ht ht₀
    _ = 2 * δ := (two_mul δ).symm

private lemma exists_mul_period_Icc {P : ℝ → Prop}
    (h : ∃ L > 0, ∀ a : ℝ, ∃ σ ∈ Icc a (a + L), P σ) {c : ℝ} (hc0 : c ≠ 0) :
    ∃ L' > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L'), P (c * τ) := by
  obtain ⟨L, hL, hrel⟩ := h
  refine ⟨L / |c|, div_pos hL (abs_pos.2 hc0), fun a ↦ ?_⟩
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · obtain ⟨σ, hσ, hP⟩ := hrel (c * a - L)
    have hca : (a + L / |c|) * c = c * a - L := by rw [abs_of_neg hc_neg]; field_simp; ring
    exact ⟨σ / c, ⟨(le_div_iff_of_neg hc_neg).2 (by linarith [hσ.2]),
      (div_le_iff_of_neg hc_neg).2 (by linarith [hσ.1])⟩, by rwa [mul_div_cancel₀ _ hc0]⟩
  · obtain ⟨σ, hσ, hP⟩ := hrel (c * a)
    have hca : (a + L / |c|) * c = c * a + L := by rw [abs_of_pos hc_pos]; field_simp
    exact ⟨σ / c, ⟨(le_div_iff₀ hc_pos).2 (by linarith [hσ.1]),
      (div_le_iff₀ hc_pos).2 (by linarith [hσ.2])⟩, by rwa [mul_div_cancel₀ _ hc0]⟩

private lemma exists_finset_Icc_approx_grid (L η : ℝ) (hη : 0 < η) :
    ∃ S : Finset ℝ, ∀ y ∈ Icc (0 : ℝ) L, ∃ s ∈ S, |y - s| < η := by
  let r : ℝ := η / 2; have hr : 0 < r := half_pos hη
  have hr_eq : 2 * r = η := by dsimp only [r]; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (max L 0 / r)
  have hMr : max L 0 < (M : ℝ) * r := (div_lt_iff₀ hr).1 hM
  refine ⟨(Finset.range M).image (fun k : ℕ ↦ (k : ℝ) * r), fun y hy ↦ ?_⟩
  let k : ℕ := Nat.floor (y / r)
  have hk_le : (k : ℝ) * r ≤ y := (le_div_iff₀ hr).1 (Nat.floor_le (div_nonneg hy.1 hr.le))
  have hk_lt : y < ((k : ℝ) + 1) * r := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one (y / r))
  have hk_mem : k < M := by
    by_contra hkM
    have hge : (M : ℝ) * r ≤ (k : ℝ) * r :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_not_lt hkM)) hr.le
    linarith [hy.2, le_max_left L 0]
  refine ⟨(k : ℝ) * r, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk_mem, rfl⟩, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.2 hk_le)]; linarith

private lemma finite_net_pigeonhole_real {α : Type*} (U : Finset α) (P : ℝ → α → Prop)
    (Q : ℝ → Prop) (hcov : ∀ h : ℝ, ∃ u ∈ U, P h u)
    (hcompat : ∀ h h₀ : ℝ, ∀ u ∈ U, P h u → P h₀ u → Q (h - h₀)) :
    ∃ L > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L), Q τ := by
  classical
  let U₀ : Finset α := U.filter (fun u ↦ ∃ h : ℝ, P h u)
  obtain ⟨u₀, hu₀U, hPu₀⟩ := hcov 0
  have hU₀ : U₀.Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨hu₀U, 0, hPu₀⟩⟩
  have hex : ∀ u : α, ∃ h : ℝ, (∃ h' : ℝ, P h' u) → P h u := fun u ↦ by
    by_cases h : ∃ h' : ℝ, P h' u
    · exact let ⟨h', hh'⟩ := h; ⟨h', fun _ ↦ hh'⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose h₀ hh₀ using hex
  let K : ℝ := max 1 (U₀.sup' hU₀ (fun u ↦ |h₀ u|))
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨2 * K, by positivity, fun a ↦ ?_⟩
  obtain ⟨u, huU, hPu⟩ := hcov (a + K)
  have huU₀ : u ∈ U₀ := Finset.mem_filter.2 ⟨huU, a + K, hPu⟩
  have hbounds := abs_le.1 ((Finset.le_sup' (fun u ↦ |h₀ u|) huU₀).trans (le_max_right (1 : ℝ) _))
  refine ⟨(a + K) - h₀ u, ⟨by linarith, by linarith⟩,
    hcompat (a + K) (h₀ u) u huU hPu (hh₀ u ⟨a + K, hPu⟩)⟩

private lemma finite_net_pigeonhole_int {α : Type*} (U : Finset α) (P : ℤ → α → Prop)
    (Q : ℤ → Prop) (hcov : ∀ q : ℤ, ∃ u ∈ U, P q u)
    (hcompat : ∀ q q₀ : ℤ, ∀ u ∈ U, P q u → P q₀ u → Q (q - q₀)) :
    ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ p ∈ Icc a (a + N), Q p := by
  classical
  let U₀ : Finset α := U.filter (fun u ↦ ∃ q : ℤ, P q u)
  have hex : ∀ u : α, ∃ q : ℤ, (∃ q' : ℤ, P q' u) → P q u := fun u ↦ by
    by_cases h : ∃ q' : ℤ, P q' u
    · exact let ⟨q', hq'⟩ := h; ⟨q', fun _ ↦ hq'⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose q₀ hq₀ using hex
  let K : ℕ := U₀.sup (fun u ↦ (q₀ u).natAbs)
  refine ⟨2 * K + 1, Nat.succ_pos _, fun a ↦ ?_⟩
  obtain ⟨u, huU, hPu⟩ := hcov (a + K)
  have hle : (q₀ u).natAbs ≤ K :=
    Finset.le_sup (f := fun u ↦ (q₀ u).natAbs) (Finset.mem_filter.2 ⟨huU, a + K, hPu⟩)
  refine ⟨(a + K) - q₀ u, ⟨by omega, by omega⟩,
    hcompat (a + K) (q₀ u) u huU hPu (hq₀ u ⟨a + K, hPu⟩)⟩

private lemma uniformContinuousOn_of_relDense {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → ℝ → E} {s : Set ℝ} (hs : IsCompact s)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.univ ×ˢ s))
    (hrel : ∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L),
      ∀ t : ℝ, ∀ x ∈ s, ‖f (t + τ) x - f t x‖ ≤ ε) :
    UniformContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.univ ×ˢ s) := by
  refine Metric.uniformContinuousOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨L, _, hL⟩ := hrel (ε / 3) (by positivity)
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) (L + 1) ×ˢ s
  have hK : IsCompact K := isCompact_Icc.prod hs
  obtain ⟨δ₀, hδ₀, hδf⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hcont.mono (Set.prod_mono_left (subset_univ _))))
    (ε / 3) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun ⟨t₁, x₁⟩ ⟨_, hx₁⟩ ⟨t₂, x₂⟩ ⟨_, hx₂⟩ hdist ↦ ?_⟩
  obtain ⟨τ, hτ, hper⟩ := hL (-t₁)
  have ht₁ : dist t₁ t₂ < min δ₀ 1 := (le_max_left _ _).trans_lt hdist
  have ht₁₂ : |t₂ - t₁| < 1 := by
    rw [← Real.dist_eq, dist_comm]; exact ht₁.trans_le (min_le_right _ _)
  have hp₁ : (t₁ + τ, x₁) ∈ K := ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hx₁⟩
  have hp₂ : (t₂ + τ, x₂) ∈ K := by
    have h1 := abs_lt.1 ht₁₂; exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hx₂⟩
  have hshift : dist (t₁ + τ, x₁) (t₂ + τ, x₂) < δ₀ := max_lt
    (by simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using ht₁.trans_le (min_le_left _ _))
    (((le_max_right (dist t₁ t₂) (dist x₁ x₂)).trans_lt hdist).trans_le (min_le_left _ _))
  have hmid : ‖f (t₁ + τ) x₁ - f (t₂ + τ) x₂‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hδf (t₁ + τ, x₁) hp₁ (t₂ + τ, x₂) hp₂ hshift
  have h1 : ‖f t₁ x₁ - f (t₁ + τ) x₁‖ ≤ ε / 3 := by simpa only [norm_sub_rev] using hper t₁ x₁ hx₁
  have h2 : ‖f (t₂ + τ) x₂ - f t₂ x₂‖ ≤ ε / 3 := hper t₂ x₂ hx₂
  rw [dist_eq_norm]
  exact (norm_sub_le_three (f t₁ x₁) (f (t₁ + τ) x₁) (f (t₂ + τ) x₂) (f t₂ x₂)).trans_lt
    (by linarith)

private lemma exists_finset_approx_translate_of_relDense {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → ℝ → E} {s : Set ℝ}
    (huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.univ ×ˢ s))
    (hrel : ∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L),
      ∀ t : ℝ, ∀ x ∈ s, ‖f (t + τ) x - f t x‖ ≤ ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset ℝ, ∀ h : ℝ, ∃ r ∈ S, ∀ t : ℝ, ∀ x ∈ s, ‖f (t + h) x - f (t + r) x‖ ≤ δ := by
  obtain ⟨η, hη, huc'⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / 2) (half_pos hδ)
  obtain ⟨L, _, hL⟩ := hrel (δ / 2) (half_pos hδ)
  obtain ⟨S, hS⟩ := exists_finset_Icc_approx_grid L η hη
  refine ⟨S, fun h ↦ ?_⟩
  obtain ⟨τ, hτ, hper⟩ := hL (-h)
  obtain ⟨r, hrS, hyr⟩ := hS (h + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨r, hrS, fun t x hx ↦ ?_⟩
  have h1 : ‖f (t + h) x - f (t + (h + τ)) x‖ ≤ δ / 2 := by
    rw [norm_sub_rev, show t + (h + τ) = (t + h) + τ by ring]; exact hper (t + h) x hx
  have h2 : ‖f (t + (h + τ)) x - f (t + r) x‖ ≤ δ / 2 := by
    rw [← dist_eq_norm]
    refine (huc' (t + (h + τ), x) ⟨trivial, hx⟩ (t + r, x) ⟨trivial, hx⟩
      (max_lt ?_ (by simpa only [dist_self] using hη))).le
    simpa only [Real.dist_eq, add_sub_add_left_eq_sub] using hyr
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)

/-! ### Supplements for `ODE.IsBohrAlmostPeriodic` -/

section BohrSupplements

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Strict-inequality characterization of `ODE.IsBohrAlmostPeriodic`. -/
theorem isBohrAlmostPeriodic_iff_lt {f : ℝ → E} :
    IsBohrAlmostPeriodic f ↔ Continuous f ∧ ∀ ε > 0, ∃ L > 0, ∀ a : ℝ,
      ∃ τ ∈ Icc a (a + L), ∀ t : ℝ, ‖f (t + τ) - f t‖ < ε := by
  rw [isBohrAlmostPeriodic_iff]
  refine ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun ε hε ↦ ?_⟩, fun ⟨hc, h⟩ ↦ ⟨hc, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨L, hL, hrel⟩ := h (ε / 2) (half_pos hε)
    exact ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := hrel a
      ⟨τ, hτ, fun t ↦ (hd t).trans_lt (half_lt_self hε)⟩⟩
  · obtain ⟨L, hL, hrel⟩ := h ε hε
    exact ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := hrel a; ⟨τ, hτ, fun t ↦ (hd t).le⟩⟩

/-- Every Bohr almost-periodic function into a normed group is uniformly continuous on `ℝ`. -/
theorem IsBohrAlmostPeriodic.uniformContinuous {f : ℝ → E} (hf : IsBohrAlmostPeriodic f) :
    UniformContinuous f := by
  obtain ⟨hf_cont, hf_rel⟩ := isBohrAlmostPeriodic_iff.1 hf
  have huc := Metric.uniformContinuousOn_iff.1 (uniformContinuousOn_of_relDense
    (isCompact_singleton (x := (0 : ℝ))) (f := fun t _ ↦ f t)
    (hf_cont.comp continuous_fst).continuousOn
    (fun ε hε ↦ let ⟨L, hL, hrel⟩ := hf_rel ε hε
      ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := hrel a; ⟨τ, hτ, fun t _ _ ↦ hd t⟩⟩))
  refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδf⟩ := huc ε hε
  refine ⟨δ, hδ, fun {x y} hxy ↦ hδf (x, 0) ⟨trivial, rfl⟩ (y, 0) ⟨trivial, rfl⟩ ?_⟩
  simpa only [Prod.dist_eq, dist_self] using max_lt hxy hδ

/-- **Bochner finite-net translation property** for Bohr almost-periodic functions: for any `δ > 0`,
all translates `t ↦ f (t + h)` lie within uniform distance `δ` of a finite collection of translates
`t ↦ f (t + s)` (`s ∈ S`). -/
theorem IsBohrAlmostPeriodic.exists_finset_approx_translate {f : ℝ → E}
    (hf : IsBohrAlmostPeriodic f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset ℝ, ∀ h : ℝ, ∃ s ∈ S, ∀ t : ℝ, ‖f (t + h) - f (t + s)‖ ≤ δ := by
  obtain ⟨S, hS⟩ := exists_finset_approx_translate_of_relDense
    (f := fun t _ ↦ f t) (s := ({0} : Set ℝ))
    (hf.uniformContinuous.comp uniformContinuous_fst).uniformContinuousOn
    (fun ε hε ↦ let ⟨L, hL, hrel⟩ := (isBohrAlmostPeriodic_iff.1 hf).2 ε hε
      ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := hrel a; ⟨τ, hτ, fun t _ _ ↦ hd t⟩⟩) δ hδ
  exact ⟨S, fun h ↦ let ⟨s, hs, hd⟩ := hS h; ⟨s, hs, fun t ↦ hd t 0 rfl⟩⟩

/-- The pair `(f, g)` of two Bohr almost-periodic functions is Bohr almost-periodic. -/
theorem IsBohrAlmostPeriodic.prod {f : ℝ → E} {g : ℝ → F}
    (hf : IsBohrAlmostPeriodic f) (hg : IsBohrAlmostPeriodic g) :
    IsBohrAlmostPeriodic (fun t ↦ (f t, g t)) := by
  refine isBohrAlmostPeriodic_iff.2 ⟨(isBohrAlmostPeriodic_iff.1 hf).1.prodMk
    (isBohrAlmostPeriodic_iff.1 hg).1, fun ε hε ↦ ?_⟩
  obtain ⟨Sf, hSf⟩ := hf.exists_finset_approx_translate (ε / 3) (by positivity)
  obtain ⟨Sg, hSg⟩ := hg.exists_finset_approx_translate (ε / 3) (by positivity)
  refine finite_net_pigeonhole_real (Sf ×ˢ Sg)
    (fun h u ↦ (∀ t, ‖f (t + h) - f (t + u.1)‖ ≤ ε / 3) ∧
      (∀ t, ‖g (t + h) - g (t + u.2)‖ ≤ ε / 3))
    (fun τ ↦ ∀ t, ‖(f (t + τ), g (t + τ)) - (f t, g t)‖ ≤ ε)
    (fun h ↦ let ⟨sf, hsf, hfs⟩ := hSf h; let ⟨sg, hsg, hgs⟩ := hSg h
      ⟨(sf, sg), Finset.mem_product.2 ⟨hsf, hsg⟩, hfs, hgs⟩)
    (fun _ _ _ _ hPh hPh₀ t ↦ by
      rw [Prod.norm_def]
      exact max_le ((norm_shift_sub_le f hPh.1 hPh₀.1 t).trans (by linarith))
        ((norm_shift_sub_le g hPh.2 hPh₀.2 t).trans (by linarith)))

/-- A finite tuple of Bohr almost-periodic functions is Bohr almost-periodic in the product
norm. -/
theorem IsBohrAlmostPeriodic.pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] {f : ∀ i, ℝ → G i}
    (hf : ∀ i, IsBohrAlmostPeriodic (f i)) :
    IsBohrAlmostPeriodic (fun t i ↦ f i t) := by
  classical
  refine isBohrAlmostPeriodic_iff.2
    ⟨continuous_pi fun i ↦ (isBohrAlmostPeriodic_iff.1 (hf i)).1, fun ε hε ↦ ?_⟩
  have hnet : ∀ i : ι, ∃ S : Finset ℝ, ∀ h : ℝ, ∃ s ∈ S,
      ∀ t : ℝ, ‖f i (t + h) - f i (t + s)‖ ≤ ε / 3 :=
    fun i ↦ (hf i).exists_finset_approx_translate (ε / 3) (by positivity)
  choose S hS using hnet
  refine finite_net_pigeonhole_real (Fintype.piFinset S)
    (fun h u ↦ ∀ i t, ‖f i (t + h) - f i (t + u i)‖ ≤ ε / 3)
    (fun τ ↦ ∀ t, ‖(fun i ↦ f i (t + τ)) - (fun i ↦ f i t)‖ ≤ ε)
    (fun h ↦ by choose u hu hPu using fun i ↦ hS i h; exact ⟨u, Fintype.mem_piFinset.2 hu, hPu⟩)
    (fun _ _ _ _ hPh hPh₀ t ↦ (pi_norm_le_iff_of_nonneg hε.le).2 fun i ↦
      (norm_shift_sub_le (f i) (hPh i) (hPh₀ i) t).trans (by linarith))

/-- Negation preserves Bohr almost-periodicity. -/
theorem IsBohrAlmostPeriodic.neg {f : ℝ → E} (hf : IsBohrAlmostPeriodic f) :
    IsBohrAlmostPeriodic (-f) := by
  obtain ⟨hc, h⟩ := isBohrAlmostPeriodic_iff.1 hf
  refine isBohrAlmostPeriodic_iff.2 ⟨hc.neg, fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, hrel⟩ := h ε hε
  exact ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := hrel a; ⟨τ, hτ, fun t ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hd t⟩⟩

/-- The sum of two Bohr almost-periodic functions is Bohr almost-periodic. -/
theorem IsBohrAlmostPeriodic.add {f g : ℝ → E}
    (hf : IsBohrAlmostPeriodic f) (hg : IsBohrAlmostPeriodic g) :
    IsBohrAlmostPeriodic (f + g) := by
  obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodic_iff.1 (hf.prod hg)
  refine isBohrAlmostPeriodic_iff.2 ⟨hc.fst.add hc.snd, fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, h⟩ := hrel (ε / 2) (half_pos hε)
  refine ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := h a; ⟨τ, hτ, fun t ↦ ?_⟩⟩
  have heq : (f + g) (t + τ) - (f + g) t = (f (t + τ) - f t) + (g (t + τ) - g t) := by
    simp only [Pi.add_apply]; abel
  rw [heq]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_fst_le _).trans (hd t)) ((norm_snd_le _).trans (hd t))).trans_eq
      (add_halves ε))

/-- The difference of two Bohr almost-periodic functions is Bohr almost-periodic. -/
theorem IsBohrAlmostPeriodic.sub {f g : ℝ → E}
    (hf : IsBohrAlmostPeriodic f) (hg : IsBohrAlmostPeriodic g) :
    IsBohrAlmostPeriodic (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves Bohr almost-periodicity. -/
theorem IsBohrAlmostPeriodic.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : ℝ → E} (hf : IsBohrAlmostPeriodic f) (c : 𝕜) :
    IsBohrAlmostPeriodic (c • f) := by
  obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodic_iff.1 hf
  refine isBohrAlmostPeriodic_iff.2 ⟨hc.const_smul c, fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, h⟩ := hrel (ε / (‖c‖ + 1)) (div_pos hε (by positivity))
  refine ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := h a; ⟨τ, hτ, fun t ↦ ?_⟩⟩
  calc ‖(c • f) (t + τ) - (c • f) t‖ = ‖c • (f (t + τ) - f t)‖ := by
        simp only [Pi.smul_apply, smul_sub]
    _ ≤ ‖c‖ * ‖f (t + τ) - f t‖ := norm_smul_le c _
    _ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1)) :=
        mul_le_mul (by linarith) (hd t) (norm_nonneg _) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- The pointwise product of two Bohr almost-periodic functions into a normed ring is Bohr
almost-periodic. -/
theorem IsBohrAlmostPeriodic.mul {A : Type*} [NormedRing A] {f g : ℝ → A}
    (hf : IsBohrAlmostPeriodic f) (hg : IsBohrAlmostPeriodic g) :
    IsBohrAlmostPeriodic (f * g) := by
  obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.1 hf.isBounded_range
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.1 hg.isBounded_range
  have hMf_nn : 0 ≤ Mf := (norm_nonneg (f 0)).trans (hMf _ ⟨0, rfl⟩)
  obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodic_iff.1 (hf.prod hg)
  refine isBohrAlmostPeriodic_iff.2 ⟨hc.fst.mul hc.snd, fun ε hε ↦ ?_⟩
  have hden : 0 < Mf + Mg + 1 := by linarith [hMf_nn, (norm_nonneg (g 0)).trans (hMg _ ⟨0, rfl⟩)]
  obtain ⟨L, hL, h⟩ := hrel (ε / (Mf + Mg + 1)) (div_pos hε hden)
  refine ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := h a; ⟨τ, hτ, fun t ↦ ?_⟩⟩
  exact (norm_mul_sub_mul_le ((norm_fst_le _).trans (hd t)) ((norm_snd_le _).trans (hd t))
    (hMf _ ⟨t, rfl⟩) (hMg _ ⟨t + τ, rfl⟩) (div_nonneg hε.le hden.le) hMf_nn).trans_eq
    (mul_div_cancel₀ _ hden.ne')

/-- Pointwise norm preserves Bohr almost-periodicity. -/
theorem IsBohrAlmostPeriodic.norm {f : ℝ → E} (hf : IsBohrAlmostPeriodic f) :
    IsBohrAlmostPeriodic (fun t ↦ ‖f t‖) := by
  obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodic_iff.1 hf
  refine isBohrAlmostPeriodic_iff.2 ⟨hc.norm, fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, h⟩ := hrel ε hε
  exact ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := h a; ⟨τ, hτ, fun t ↦
    (abs_norm_sub_norm_le _ _).trans (hd t)⟩⟩

/-- Pointwise absolute value preserves Bohr almost-periodicity of real-valued functions. -/
theorem IsBohrAlmostPeriodic.abs {f : ℝ → ℝ} (hf : IsBohrAlmostPeriodic f) :
    IsBohrAlmostPeriodic (fun t ↦ |f t|) := by
  simpa only [Real.norm_eq_abs] using hf.norm

/-- Time translation preserves Bohr almost-periodicity. -/
theorem IsBohrAlmostPeriodic.comp_add_right {f : ℝ → E} (hf : IsBohrAlmostPeriodic f) (c : ℝ) :
    IsBohrAlmostPeriodic (fun t ↦ f (t + c)) := by
  obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodic_iff.1 hf
  refine isBohrAlmostPeriodic_iff.2 ⟨hc.comp (continuous_id.add continuous_const), fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, h⟩ := hrel ε hε
  exact ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := h a; ⟨τ, hτ, fun t ↦ by
    simpa only [add_right_comm] using hd (t + c)⟩⟩

/-- Linear time scaling preserves Bohr almost-periodicity. -/
theorem IsBohrAlmostPeriodic.comp_mul_left {f : ℝ → E} (hf : IsBohrAlmostPeriodic f) (c : ℝ) :
    IsBohrAlmostPeriodic (fun t ↦ f (c * t)) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa only [zero_mul] using isBohrAlmostPeriodic_const (f 0)
  · obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodic_iff.1 hf
    refine isBohrAlmostPeriodic_iff.2 ⟨hc.comp (continuous_const.mul continuous_id), fun ε hε ↦ ?_⟩
    obtain ⟨L', hL', hrel'⟩ := exists_mul_period_Icc (hrel ε hε) hc0
    exact ⟨L', hL', fun a ↦ let ⟨τ, hτ, hP⟩ := hrel' a; ⟨τ, hτ, fun t ↦ by
      simpa only [mul_add] using hP (c * t)⟩⟩

/-- Composition of a Bohr almost-periodic function with a map uniformly continuous on a set
containing its range is Bohr almost-periodic. -/
theorem IsBohrAlmostPeriodic.comp_uniformContinuousOn {f : ℝ → E} {g : E → F} {s : Set E}
    (hf : IsBohrAlmostPeriodic f) (hg : UniformContinuousOn g s) (hfs : ∀ t : ℝ, f t ∈ s) :
    IsBohrAlmostPeriodic (g ∘ f) := by
  obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodic_iff_lt.1 hf
  refine isBohrAlmostPeriodic_iff.2 ⟨hg.continuousOn.comp_continuous hc hfs, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 hg ε hε
  obtain ⟨L, hL, h⟩ := hrel δ hδ
  refine ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := h a; ⟨τ, hτ, fun t ↦ ?_⟩⟩
  rw [Function.comp_apply, Function.comp_apply, ← dist_eq_norm]
  exact (huc (f (t + τ)) (hfs (t + τ)) (f t) (hfs t) (by rw [dist_eq_norm]; exact hd t)).le

/-- Composition of a Bohr almost-periodic function with a map continuous on a compact set
containing its range is Bohr almost-periodic. -/
theorem IsBohrAlmostPeriodic.comp_continuous_of_isCompact {f : ℝ → E} {g : E → F} {K : Set E}
    (hf : IsBohrAlmostPeriodic f) (hK : IsCompact K) (hg : ContinuousOn g K)
    (hfK : ∀ t : ℝ, f t ∈ K) :
    IsBohrAlmostPeriodic (g ∘ f) :=
  hf.comp_uniformContinuousOn (hK.uniformContinuousOn_of_continuous hg) hfK

/-- A uniform limit of Bohr almost-periodic functions is Bohr almost-periodic. -/
theorem IsBohrAlmostPeriodic.of_tendstoUniformly {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → E} {f : ℝ → E} (hunif : TendstoUniformly F f l)
    (hF : ∀ᶠ n in l, IsBohrAlmostPeriodic (F n)) :
    IsBohrAlmostPeriodic f := by
  have hcont : Continuous f :=
    hunif.continuous (hF.mono fun _ hn ↦ (isBohrAlmostPeriodic_iff.1 hn).1).frequently
  refine isBohrAlmostPeriodic_iff.2 ⟨hcont, fun ε hε ↦ ?_⟩
  obtain ⟨n, hFn, hFap⟩ :=
    ((Metric.tendstoUniformly_iff.1 hunif (ε / 3) (by positivity)).and hF).exists
  obtain ⟨L, hL, hrel⟩ := (isBohrAlmostPeriodic_iff.1 hFap).2 (ε / 3) (by positivity)
  refine ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := hrel a; ⟨τ, hτ, fun t ↦ ?_⟩⟩
  have h1 : ‖f (t + τ) - F n (t + τ)‖ < ε / 3 := by rw [← dist_eq_norm]; exact hFn (t + τ)
  have h2 : ‖F n t - f t‖ < ε / 3 := by rw [← dist_eq_norm, dist_comm]; exact hFn t
  exact (norm_sub_le_three (f (t + τ)) (F n (t + τ)) (F n t) (f t)).trans (by linarith [hd t])

/-- Every continuous periodic function with positive period is Bohr almost-periodic. -/
theorem isBohrAlmostPeriodic_of_periodic {f : ℝ → E} (hf_cont : Continuous f) {T : ℝ}
    (hT : 0 < T) (hf_per : Function.Periodic f T) :
    IsBohrAlmostPeriodic f := by
  refine isBohrAlmostPeriodic_iff.2 ⟨hf_cont, fun ε hε ↦ ⟨T, hT, fun a ↦ ?_⟩⟩
  let n : ℤ := ⌈a / T⌉
  refine ⟨(n : ℝ) * T, ⟨(div_le_iff₀ hT).1 (Int.le_ceil _), ?_⟩, fun t ↦ ?_⟩
  · have hlt : (n : ℝ) < a / T + 1 := Int.ceil_lt_add_one (a / T)
    calc (n : ℝ) * T ≤ (a / T + 1) * T := mul_le_mul_of_nonneg_right hlt.le hT.le
      _ = a + T := by field_simp
  · rw [(hf_per.int_mul n) t, sub_self, norm_zero]; exact hε.le

end BohrSupplements

/-! ### Uniform-in-`x` Bohr Almost Periodicity -/

section BohrUniformOn

variable {E : Type*} [NormedAddCommGroup E]

/-- A family `f : ℝ → ℝ → E` is **Bohr almost-periodic in `t` uniformly for `x ∈ s`** if
`(t, x) ↦ f t x` is jointly continuous on `ℝ ×ˢ s` and admits relatively dense sets of uniform
`ε`-almost-periods over `x ∈ s` for every `ε > 0`. -/
def IsBohrAlmostPeriodicUniformOn (f : ℝ → ℝ → E) (s : Set ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.univ ×ˢ s) ∧
    ∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L),
      ∀ t : ℝ, ∀ x ∈ s, ‖f (t + τ) x - f t x‖ ≤ ε

/-- Definitional unfolding of `ODE.IsBohrAlmostPeriodicUniformOn`. -/
theorem isBohrAlmostPeriodicUniformOn_def (f : ℝ → ℝ → E) (s : Set ℝ) :
    IsBohrAlmostPeriodicUniformOn f s =
      (ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.univ ×ˢ s) ∧
        ∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L),
          ∀ t : ℝ, ∀ x ∈ s, ‖f (t + τ) x - f t x‖ ≤ ε) := by rfl

/-- Characterization of `ODE.IsBohrAlmostPeriodicUniformOn`. -/
@[grind =] theorem isBohrAlmostPeriodicUniformOn_iff {f : ℝ → ℝ → E} {s : Set ℝ} :
    IsBohrAlmostPeriodicUniformOn f s ↔
      ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.univ ×ˢ s) ∧
        ∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L),
          ∀ t : ℝ, ∀ x ∈ s, ‖f (t + τ) x - f t x‖ ≤ ε := by rfl

/-- Strict-inequality characterization of `ODE.IsBohrAlmostPeriodicUniformOn`. -/
theorem isBohrAlmostPeriodicUniformOn_iff_lt {f : ℝ → ℝ → E} {s : Set ℝ} :
    IsBohrAlmostPeriodicUniformOn f s ↔
      ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.univ ×ˢ s) ∧
        ∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L),
          ∀ t : ℝ, ∀ x ∈ s, ‖f (t + τ) x - f t x‖ < ε := by
  rw [isBohrAlmostPeriodicUniformOn_iff]
  refine ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun ε hε ↦ ?_⟩, fun ⟨hc, h⟩ ↦ ⟨hc, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨L, hL, hrel⟩ := h (ε / 2) (half_pos hε)
    exact ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := hrel a; ⟨τ, hτ, fun t x hx ↦
      (hd t x hx).trans_lt (half_lt_self hε)⟩⟩
  · obtain ⟨L, hL, hrel⟩ := h ε hε
    exact ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := hrel a; ⟨τ, hτ, fun t x hx ↦ (hd t x hx).le⟩⟩

/-- Constant families are uniformly Bohr almost-periodic on every set. -/
@[simp] theorem isBohrAlmostPeriodicUniformOn_const (c : E) (s : Set ℝ) :
    IsBohrAlmostPeriodicUniformOn (fun _ _ ↦ c) s :=
  ⟨continuousOn_const, fun _ hε ↦
    ⟨1, one_pos, fun a ↦ ⟨a, ⟨le_rfl, by linarith⟩, fun _ _ _ ↦ by simpa using hε.le⟩⟩⟩

/-- Restriction to a subset preserves uniform Bohr almost-periodicity. -/
theorem IsBohrAlmostPeriodicUniformOn.mono {f : ℝ → ℝ → E} {s t : Set ℝ} (hts : t ⊆ s)
    (hf : IsBohrAlmostPeriodicUniformOn f s) :
    IsBohrAlmostPeriodicUniformOn f t := by
  obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodicUniformOn_iff.1 hf
  refine isBohrAlmostPeriodicUniformOn_iff.2 ⟨hc.mono (Set.prod_mono_right hts), fun ε hε ↦ ?_⟩
  obtain ⟨L, hL, h⟩ := hrel ε hε
  exact ⟨L, hL, fun a ↦ let ⟨τ, hτ, hd⟩ := h a; ⟨τ, hτ, fun r x hx ↦ hd r x (hts hx)⟩⟩

/-- Linear time scaling preserves uniform-in-`x` Bohr almost-periodicity. -/
theorem IsBohrAlmostPeriodicUniformOn.comp_mul_left {f : ℝ → ℝ → E} {s : Set ℝ}
    (hf : IsBohrAlmostPeriodicUniformOn f s) (c : ℝ) :
    IsBohrAlmostPeriodicUniformOn (fun t x ↦ f (c * t) x) s := by
  obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodicUniformOn_iff.1 hf
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ f (c * p.1) p.2) (Set.univ ×ˢ s) :=
    hc.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp ↦ ⟨trivial, hp.2⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · refine isBohrAlmostPeriodicUniformOn_iff.2 ⟨hcont, fun ε hε ↦ ⟨1, one_pos, fun a ↦ ?_⟩⟩
    exact ⟨a, ⟨le_rfl, by linarith⟩, fun _ _ _ ↦ by simpa only [zero_mul, sub_self, norm_zero]
      using hε.le⟩
  · refine isBohrAlmostPeriodicUniformOn_iff.2 ⟨hcont, fun ε hε ↦ ?_⟩
    obtain ⟨L', hL', hrel'⟩ := exists_mul_period_Icc (hrel ε hε) hc0
    exact ⟨L', hL', fun a ↦ let ⟨τ, hτ, hP⟩ := hrel' a; ⟨τ, hτ, fun t x hx ↦ by
      simpa only [mul_add] using hP (c * t) x hx⟩⟩

/-- Bridge from continuity in `t`, uniform Lipschitzness in `x ∈ s`, and uniform-in-`x` Bohr
almost-periodicity to `ODE.IsBohrAlmostPeriodicUniformOn`. -/
theorem isBohrAlmostPeriodicUniformOn_of_lipschitzOn {f : ℝ → ℝ → E} {s : Set ℝ}
    (hcont : ∀ x ∈ s, Continuous (fun t ↦ f t x))
    (hlip : ∃ L₀ ≥ 0, ∀ t : ℝ, ∀ x ∈ s, ∀ y ∈ s, ‖f t x - f t y‖ ≤ L₀ * |x - y|)
    (hap : ∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ τ ∈ Icc a (a + L),
      ∀ t : ℝ, ∀ x ∈ s, ‖f (t + τ) x - f t x‖ ≤ ε) :
    IsBohrAlmostPeriodicUniformOn f s := by
  obtain ⟨L₀, hL₀, hL₀_bound⟩ := hlip
  refine isBohrAlmostPeriodicUniformOn_iff.2 ⟨?_, hap⟩
  refine Metric.continuousOn_iff.2 fun ⟨t₀, x₀⟩ ⟨_, hx₀⟩ ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hct⟩ := Metric.continuous_iff.1 (hcont x₀ hx₀) t₀ (ε / 2) (half_pos hε)
  let δ₂ : ℝ := ε / (2 * (L₀ + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (div_pos hε (by positivity)), fun ⟨t, x⟩ ⟨_, hx⟩ hdist ↦ ?_⟩
  have ht : dist t t₀ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hx_dist : |x - x₀| < δ₂ := by
    rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 : ‖f t x - f t x₀‖ < ε / 2 := by
    calc ‖f t x - f t x₀‖ ≤ L₀ * |x - x₀| := hL₀_bound t x hx x₀ hx₀
      _ ≤ (L₀ + 1) * |x - x₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L₀ + 1) * δ₂ := mul_lt_mul_of_pos_left hx_dist (by positivity)
      _ = ε / 2 := by dsimp only [δ₂]; field_simp
  have h2 : ‖f t x₀ - f t₀ x₀‖ < ε / 2 := by rw [← dist_eq_norm]; exact hct t ht
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

/-- On a compact set `M : Set ℝ`, a uniformly Bohr almost-periodic family is jointly uniformly
continuous on `ℝ ×ˢ M`. -/
theorem IsBohrAlmostPeriodicUniformOn.uniformContinuousOn {f : ℝ → ℝ → E} {M : Set ℝ}
    (hf : IsBohrAlmostPeriodicUniformOn f M) (hM : IsCompact M) :
    UniformContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.univ ×ˢ M) :=
  let ⟨hc, hrel⟩ := isBohrAlmostPeriodicUniformOn_iff.1 hf
  uniformContinuousOn_of_relDense hM hc hrel

/-- **Uniform-in-`x` Bochner finite-net translation property** on any compact set `M : Set ℝ`. -/
theorem IsBohrAlmostPeriodicUniformOn.exists_finset_approx_translate {f : ℝ → ℝ → E}
    {M : Set ℝ} (hf : IsBohrAlmostPeriodicUniformOn f M) (hM : IsCompact M)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset ℝ, ∀ h : ℝ, ∃ s ∈ S, ∀ t : ℝ, ∀ x ∈ M, ‖f (t + h) x - f (t + s) x‖ ≤ δ :=
  exists_finset_approx_translate_of_relDense (hf.uniformContinuousOn hM)
    (isBohrAlmostPeriodicUniformOn_iff.1 hf).2 δ hδ

/-- Substitution of a Bohr almost-periodic scalar function `g : ℝ → ℝ` taking values in a compact
set `M` into a uniformly-in-`x` Bohr almost-periodic family `f` yields a Bohr almost-periodic
function `t ↦ f t (g t)`. -/
theorem IsBohrAlmostPeriodicUniformOn.comp_isBohrAlmostPeriodic {f : ℝ → ℝ → E} {M : Set ℝ}
    {g : ℝ → ℝ} (hf : IsBohrAlmostPeriodicUniformOn f M) (hM : IsCompact M)
    (hg : IsBohrAlmostPeriodic g) (hgM : ∀ t : ℝ, g t ∈ M) :
    IsBohrAlmostPeriodic (fun t ↦ f t (g t)) := by
  obtain ⟨hf_cont, _⟩ := isBohrAlmostPeriodicUniformOn_iff.1 hf
  obtain ⟨hg_cont, _⟩ := isBohrAlmostPeriodic_iff.1 hg
  refine isBohrAlmostPeriodic_iff.2
    ⟨hf_cont.comp_continuous (continuous_id.prodMk hg_cont) fun t ↦ ⟨trivial, hgM t⟩,
      fun ε hε ↦ ?_⟩
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1 (hf.uniformContinuousOn hM)
    (ε / 2) (half_pos hε)
  obtain ⟨Sf, hSf⟩ := hf.exists_finset_approx_translate hM (ε / 6) (by positivity)
  obtain ⟨Sg, hSg⟩ := hg.exists_finset_approx_translate (η / 3) (by positivity)
  refine finite_net_pigeonhole_real (Sf ×ˢ Sg)
    (fun h u ↦ (∀ t, ∀ x ∈ M, ‖f (t + h) x - f (t + u.1) x‖ ≤ ε / 6) ∧
      (∀ t, |g (t + h) - g (t + u.2)| ≤ η / 3))
    (fun τ ↦ ∀ t, ‖f (t + τ) (g (t + τ)) - f t (g t)‖ ≤ ε)
    (fun h ↦ let ⟨sf, hsf, hfs⟩ := hSf h; let ⟨sg, hsg, hgs⟩ := hSg h
      ⟨(sf, sg), Finset.mem_product.2 ⟨hsf, hsg⟩, hfs, hgs⟩)
    (fun h h₀ u _ hPh hPh₀ t ↦ ?_)
  have hg_close : |g (t + (h - h₀)) - g t| < η := by
    have hg_le := norm_shift_sub_le g hPh.2 hPh₀.2 t; rw [Real.norm_eq_abs] at hg_le; linarith
  have hf_shift : ‖f (t + (h - h₀)) (g t) - f t (g t)‖ ≤ ε / 2 :=
    (norm_shift_sub_le (fun u ↦ f u (g t)) (fun r ↦ hPh.1 r (g t) (hgM t))
      (fun r ↦ hPh₀.1 r (g t) (hgM t)) t).trans (by linarith)
  have harg_close : ‖f (t + (h - h₀)) (g (t + (h - h₀))) - f (t + (h - h₀)) (g t)‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    exact (huc (t + (h - h₀), g (t + (h - h₀))) ⟨trivial, hgM _⟩ (t + (h - h₀), g t)
      ⟨trivial, hgM t⟩ (max_lt (by simpa only [dist_self] using hη)
        (by simpa only [Real.dist_eq] using hg_close))).le
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)

end BohrUniformOn

/-! ### Almost Periodic Sequences on `ℤ` -/

section AlmostPeriodicSeq

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A sequence `z : ℤ → E` is **almost-periodic** if its `ε`-almost-periods are relatively dense
in `ℤ` for every `ε > 0`. -/
def IsAlmostPeriodicSeq (z : ℤ → E) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ p ∈ Icc a (a + N), ∀ k : ℤ, ‖z (k + p) - z k‖ ≤ ε

/-- Definitional unfolding of `ODE.IsAlmostPeriodicSeq`. -/
theorem isAlmostPeriodicSeq_def (z : ℤ → E) :
    IsAlmostPeriodicSeq z =
      (∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ p ∈ Icc a (a + N),
        ∀ k : ℤ, ‖z (k + p) - z k‖ ≤ ε) := by rfl

/-- Characterization of `ODE.IsAlmostPeriodicSeq`. -/
@[grind =] theorem isAlmostPeriodicSeq_iff {z : ℤ → E} :
    IsAlmostPeriodicSeq z ↔
      ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ p ∈ Icc a (a + N),
        ∀ k : ℤ, ‖z (k + p) - z k‖ ≤ ε := by rfl

/-- Strict-inequality characterization of `ODE.IsAlmostPeriodicSeq`. -/
theorem isAlmostPeriodicSeq_iff_lt {z : ℤ → E} :
    IsAlmostPeriodicSeq z ↔
      ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ p ∈ Icc a (a + N),
        ∀ k : ℤ, ‖z (k + p) - z k‖ < ε := by
  rw [isAlmostPeriodicSeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN, hrel⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, hN, fun a ↦ let ⟨p, hp, hd⟩ := hrel a
      ⟨p, hp, fun k ↦ (hd k).trans_lt (half_lt_self hε)⟩⟩
  · obtain ⟨N, hN, hrel⟩ := h ε hε
    exact ⟨N, hN, fun a ↦ let ⟨p, hp, hd⟩ := hrel a; ⟨p, hp, fun k ↦ (hd k).le⟩⟩

/-- Constant sequences are almost-periodic. -/
@[simp] theorem isAlmostPeriodicSeq_const (c : E) :
    IsAlmostPeriodicSeq (fun _ : ℤ ↦ c) :=
  fun _ hε ↦ ⟨1, one_pos, fun a ↦ ⟨a, ⟨le_rfl, by omega⟩, by simpa using hε.le⟩⟩

/-- Every almost-periodic sequence has bounded range. -/
theorem IsAlmostPeriodicSeq.isBounded_range {z : ℤ → E} (hz : IsAlmostPeriodicSeq z) :
    Bornology.IsBounded (range z) := by
  obtain ⟨N, _, hrel⟩ := (isAlmostPeriodicSeq_iff.1 hz) 1 one_pos
  let T : Finset ℤ := Finset.Icc (0 : ℤ) N
  let M : ℝ := T.sup' ⟨0, Finset.mem_Icc.2 ⟨le_rfl, Int.natCast_nonneg N⟩⟩ (fun n ↦ ‖z n‖)
  refine isBounded_iff_forall_norm_le.2 ⟨M + 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨p, ⟨hp1, hp2⟩, hdist⟩ := hrel (-k)
  have hzm : ‖z (k + p)‖ ≤ M :=
    Finset.le_sup' (fun n ↦ ‖z n‖) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  calc ‖z k‖ ≤ ‖z (k + p)‖ + ‖z (k + p) - z k‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (z (k + p)) (z (k + p) - z k)
    _ ≤ M + 1 := add_le_add hzm (hdist k)

/-- **Discrete Bochner finite-net translation property**: for any `δ > 0`, all translates
`k ↦ z (k + m)` lie within uniform distance `δ` of a finite collection of translates
`k ↦ z (k + s)` (`s ∈ T`). -/
theorem IsAlmostPeriodicSeq.exists_finset_approx_translate {z : ℤ → E}
    (hz : IsAlmostPeriodicSeq z) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : Finset ℤ, ∀ m : ℤ, ∃ s ∈ T, ∀ k : ℤ, ‖z (k + m) - z (k + s)‖ ≤ δ := by
  obtain ⟨N, _, hrel⟩ := (isAlmostPeriodicSeq_iff.1 hz) δ hδ
  refine ⟨Finset.Icc (0 : ℤ) N, fun m ↦ ?_⟩
  obtain ⟨p, ⟨hp1, hp2⟩, hdist⟩ := hrel (-m)
  refine ⟨m + p, Finset.mem_Icc.2 ⟨by omega, by omega⟩, fun k ↦ ?_⟩
  rw [norm_sub_rev, show k + (m + p) = (k + m) + p by ring]; exact hdist (k + m)

/-- The pair `(z₁, z₂)` of two almost-periodic sequences is almost-periodic. -/
theorem IsAlmostPeriodicSeq.prod {z₁ : ℤ → E} {z₂ : ℤ → F}
    (hz₁ : IsAlmostPeriodicSeq z₁) (hz₂ : IsAlmostPeriodicSeq z₂) :
    IsAlmostPeriodicSeq (fun k ↦ (z₁ k, z₂ k)) := by
  refine isAlmostPeriodicSeq_iff.2 fun ε hε ↦ ?_
  obtain ⟨T₁, hT₁⟩ := hz₁.exists_finset_approx_translate (ε / 3) (by positivity)
  obtain ⟨T₂, hT₂⟩ := hz₂.exists_finset_approx_translate (ε / 3) (by positivity)
  refine finite_net_pigeonhole_int (T₁ ×ˢ T₂)
    (fun q u ↦ (∀ k, ‖z₁ (k + q) - z₁ (k + u.1)‖ ≤ ε / 3) ∧
      (∀ k, ‖z₂ (k + q) - z₂ (k + u.2)‖ ≤ ε / 3))
    (fun p ↦ ∀ k, ‖(z₁ (k + p), z₂ (k + p)) - (z₁ k, z₂ k)‖ ≤ ε)
    (fun q ↦ let ⟨s₁, hs₁, hzs₁⟩ := hT₁ q; let ⟨s₂, hs₂, hzs₂⟩ := hT₂ q
      ⟨(s₁, s₂), Finset.mem_product.2 ⟨hs₁, hs₂⟩, hzs₁, hzs₂⟩)
    (fun _ _ _ _ hPq hPq₀ k ↦ by
      rw [Prod.norm_def]
      exact max_le ((norm_shift_sub_le z₁ hPq.1 hPq₀.1 k).trans (by linarith))
        ((norm_shift_sub_le z₂ hPq.2 hPq₀.2 k).trans (by linarith)))

/-- A finite tuple of almost-periodic sequences is almost-periodic in the product norm. -/
theorem IsAlmostPeriodicSeq.pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] {z : ∀ i, ℤ → G i}
    (hz : ∀ i, IsAlmostPeriodicSeq (z i)) :
    IsAlmostPeriodicSeq (fun k i ↦ z i k) := by
  classical
  refine isAlmostPeriodicSeq_iff.2 fun ε hε ↦ ?_
  have hnet : ∀ i : ι, ∃ T : Finset ℤ, ∀ m : ℤ, ∃ s ∈ T,
      ∀ k : ℤ, ‖z i (k + m) - z i (k + s)‖ ≤ ε / 3 :=
    fun i ↦ (hz i).exists_finset_approx_translate (ε / 3) (by positivity)
  choose T hT using hnet
  refine finite_net_pigeonhole_int (Fintype.piFinset T)
    (fun q u ↦ ∀ i k, ‖z i (k + q) - z i (k + u i)‖ ≤ ε / 3)
    (fun p ↦ ∀ k, ‖(fun i ↦ z i (k + p)) - (fun i ↦ z i k)‖ ≤ ε)
    (fun q ↦ by choose u hu hPu using fun i ↦ hT i q; exact ⟨u, Fintype.mem_piFinset.2 hu, hPu⟩)
    (fun _ _ _ _ hPq hPq₀ k ↦ (pi_norm_le_iff_of_nonneg hε.le).2 fun i ↦
      (norm_shift_sub_le (z i) (hPq i) (hPq₀ i) k).trans (by linarith))

/-- Negation preserves almost-periodicity of sequences. -/
theorem IsAlmostPeriodicSeq.neg {z : ℤ → E} (hz : IsAlmostPeriodicSeq z) :
    IsAlmostPeriodicSeq (-z) := fun ε hε ↦ by
  obtain ⟨N, hN, hrel⟩ := (isAlmostPeriodicSeq_iff.1 hz) ε hε
  exact ⟨N, hN, fun a ↦ let ⟨p, hp, hd⟩ := hrel a; ⟨p, hp, fun k ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hd k⟩⟩

/-- The sum of two almost-periodic sequences is almost-periodic. -/
theorem IsAlmostPeriodicSeq.add {z₁ z₂ : ℤ → E}
    (hz₁ : IsAlmostPeriodicSeq z₁) (hz₂ : IsAlmostPeriodicSeq z₂) :
    IsAlmostPeriodicSeq (z₁ + z₂) := fun ε hε ↦ by
  obtain ⟨N, hN, hrel⟩ := (isAlmostPeriodicSeq_iff.1 (hz₁.prod hz₂)) (ε / 2) (half_pos hε)
  refine ⟨N, hN, fun a ↦ let ⟨p, hp, hd⟩ := hrel a; ⟨p, hp, fun k ↦ ?_⟩⟩
  have heq : (z₁ + z₂) (k + p) - (z₁ + z₂) k = (z₁ (k + p) - z₁ k) + (z₂ (k + p) - z₂ k) := by
    simp only [Pi.add_apply]; abel
  rw [heq]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_fst_le _).trans (hd k)) ((norm_snd_le _).trans (hd k))).trans_eq
      (add_halves ε))

/-- The difference of two almost-periodic sequences is almost-periodic. -/
theorem IsAlmostPeriodicSeq.sub {z₁ z₂ : ℤ → E}
    (hz₁ : IsAlmostPeriodicSeq z₁) (hz₂ : IsAlmostPeriodicSeq z₂) :
    IsAlmostPeriodicSeq (z₁ - z₂) := by
  simpa only [sub_eq_add_neg] using hz₁.add hz₂.neg

/-- Scalar multiplication preserves almost-periodicity of sequences. -/
theorem IsAlmostPeriodicSeq.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {z : ℤ → E} (hz : IsAlmostPeriodicSeq z) (c : 𝕜) :
    IsAlmostPeriodicSeq (c • z) := fun ε hε ↦ by
  obtain ⟨N, hN, hrel⟩ :=
    (isAlmostPeriodicSeq_iff.1 hz) (ε / (‖c‖ + 1)) (div_pos hε (by positivity))
  refine ⟨N, hN, fun a ↦ let ⟨p, hp, hd⟩ := hrel a; ⟨p, hp, fun k ↦ ?_⟩⟩
  calc ‖(c • z) (k + p) - (c • z) k‖ = ‖c • (z (k + p) - z k)‖ := by
        simp only [Pi.smul_apply, smul_sub]
    _ ≤ ‖c‖ * ‖z (k + p) - z k‖ := norm_smul_le c _
    _ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1)) :=
        mul_le_mul (by linarith) (hd k) (norm_nonneg _) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- The pointwise product of two almost-periodic sequences into a normed ring is
almost-periodic. -/
theorem IsAlmostPeriodicSeq.mul {A : Type*} [NormedRing A] {z₁ z₂ : ℤ → A}
    (hz₁ : IsAlmostPeriodicSeq z₁) (hz₂ : IsAlmostPeriodicSeq z₂) :
    IsAlmostPeriodicSeq (z₁ * z₂) := fun ε hε ↦ by
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 hz₁.isBounded_range
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 hz₂.isBounded_range
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (z₁ 0)).trans (hM₁ _ ⟨0, rfl⟩)
  have hden : 0 < M₁ + M₂ + 1 := by linarith [hM₁_nn, (norm_nonneg (z₂ 0)).trans (hM₂ _ ⟨0, rfl⟩)]
  obtain ⟨N, hN, hrel⟩ :=
    (isAlmostPeriodicSeq_iff.1 (hz₁.prod hz₂)) (ε / (M₁ + M₂ + 1)) (div_pos hε hden)
  refine ⟨N, hN, fun a ↦ let ⟨p, hp, hd⟩ := hrel a; ⟨p, hp, fun k ↦ ?_⟩⟩
  exact (norm_mul_sub_mul_le ((norm_fst_le _).trans (hd k)) ((norm_snd_le _).trans (hd k))
    (hM₁ _ ⟨k, rfl⟩) (hM₂ _ ⟨k + p, rfl⟩) (div_nonneg hε.le hden.le) hM₁_nn).trans_eq
    (mul_div_cancel₀ _ hden.ne')

/-- Pointwise norm preserves almost-periodicity of sequences. -/
theorem IsAlmostPeriodicSeq.norm {z : ℤ → E} (hz : IsAlmostPeriodicSeq z) :
    IsAlmostPeriodicSeq (fun k ↦ ‖z k‖) := fun ε hε ↦ by
  obtain ⟨N, hN, hrel⟩ := (isAlmostPeriodicSeq_iff.1 hz) ε hε
  exact ⟨N, hN, fun a ↦ let ⟨p, hp, hd⟩ := hrel a; ⟨p, hp, fun k ↦
    (abs_norm_sub_norm_le _ _).trans (hd k)⟩⟩

/-- Pointwise absolute value preserves almost-periodicity of real-valued sequences. -/
theorem IsAlmostPeriodicSeq.abs {z : ℤ → ℝ} (hz : IsAlmostPeriodicSeq z) :
    IsAlmostPeriodicSeq (fun k ↦ |z k|) := by
  simpa only [Real.norm_eq_abs] using hz.norm

/-- A uniform limit of almost-periodic sequences is almost-periodic. -/
theorem IsAlmostPeriodicSeq.of_tendstoUniformly {ι : Type*} {l : Filter ι} [l.NeBot]
    {Z : ι → ℤ → E} {z : ℤ → E} (hunif : TendstoUniformly Z z l)
    (hZ : ∀ᶠ n in l, IsAlmostPeriodicSeq (Z n)) :
    IsAlmostPeriodicSeq z := fun ε hε ↦ by
  obtain ⟨n, hZn, hZap⟩ :=
    ((Metric.tendstoUniformly_iff.1 hunif (ε / 3) (by positivity)).and hZ).exists
  obtain ⟨N, hN, hrel⟩ := (isAlmostPeriodicSeq_iff.1 hZap) (ε / 3) (by positivity)
  refine ⟨N, hN, fun a ↦ let ⟨p, hp, hd⟩ := hrel a; ⟨p, hp, fun k ↦ ?_⟩⟩
  have h1 : ‖z (k + p) - Z n (k + p)‖ < ε / 3 := by rw [← dist_eq_norm]; exact hZn (k + p)
  have h2 : ‖Z n k - z k‖ < ε / 3 := by rw [← dist_eq_norm, dist_comm]; exact hZn k
  exact (norm_sub_le_three (z (k + p)) (Z n (k + p)) (Z n k) (z k)).trans (by linarith [hd k])

/-- The restriction of any Bohr almost-periodic function `f : ℝ → E` to `ℤ` is an almost-periodic
sequence. -/
theorem IsBohrAlmostPeriodic.restrict_int {f : ℝ → E} (hf : IsBohrAlmostPeriodic f) :
    IsAlmostPeriodicSeq (fun k : ℤ ↦ f k) := fun ε hε ↦ by
  obtain ⟨S, hS⟩ := hf.exists_finset_approx_translate (ε / 3) (by positivity)
  refine finite_net_pigeonhole_int S
    (fun q s ↦ ∀ k : ℤ, ‖f (k + q) - f (k + s)‖ ≤ ε / 3)
    (fun p ↦ ∀ k : ℤ, ‖f (k + p : ℤ) - f (k : ℤ)‖ ≤ ε)
    (fun q ↦ let ⟨s, hsS, hfs⟩ := hS (q : ℝ); ⟨s, hsS, fun k ↦ hfs (k : ℝ)⟩)
    (fun q q₀ s _ hPq hPq₀ k ↦ ?_)
  have hk := hPq (k - q₀); have hk₀ := hPq₀ (k - q₀)
  rw [show (((k - q₀ : ℤ) : ℝ) + (q : ℝ)) = ((k + (q - q₀) : ℤ) : ℝ) by push_cast; ring] at hk
  rw [show (((k - q₀ : ℤ) : ℝ) + (q₀ : ℝ)) = (k : ℝ) by push_cast; ring] at hk₀
  rw [norm_sub_rev] at hk₀
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f ((k - q₀ : ℤ) + s)) _).trans (by linarith)

end AlmostPeriodicSeq

/-! ### Common Almost-Period Theorems -/

section CommonAlmostPeriod

private lemma exists_finset_approx_translate_pi {m : ℕ} {f : Fin m → ℝ → ℝ → ℝ} {M : Set ℝ}
    (hf : ∀ i : Fin m, IsBohrAlmostPeriodicUniformOn (f i) M) (hM : IsCompact M)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ U : Finset (Fin m → ℝ), ∀ h : ℝ, ∃ u ∈ U,
      ∀ i : Fin m, ∀ t : ℝ, ∀ x ∈ M, |f i (t + h) x - f i (t + u i) x| ≤ δ := by
  classical
  have hf_net : ∀ i : Fin m, ∃ S : Finset ℝ, ∀ h : ℝ, ∃ s ∈ S,
      ∀ t : ℝ, ∀ x ∈ M, |f i (t + h) x - f i (t + s) x| ≤ δ := fun i ↦ by
    simpa only [Real.norm_eq_abs] using (hf i).exists_finset_approx_translate hM δ hδ
  choose S hS using hf_net
  refine ⟨Fintype.piFinset S, fun h ↦ ?_⟩
  choose u hu hfu using fun i ↦ hS i h
  exact ⟨u, Fintype.mem_piFinset.2 hu, hfu⟩

/-- **Common almost-period theorem on `ℝ`.** Given a Bohr almost-periodic function `G : ℝ → E` and
finitely many uniformly-in-`x` Bohr almost-periodic functions `f : Fin m → ℝ → ℝ → ℝ` on a compact
set `M : Set ℝ`, for every `ε > 0`, there is a relatively dense set of common `ε`-almost-periods
`ω : ℝ`. -/
theorem exists_common_almostPeriod_bohr_real {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {G : ℝ → E} {f : Fin m → ℝ → ℝ → ℝ} {M : Set ℝ}
    (hG : IsBohrAlmostPeriodic G)
    (hf : ∀ i : Fin m, IsBohrAlmostPeriodicUniformOn (f i) M)
    (hM : IsCompact M) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∀ a : ℝ, ∃ ω ∈ Icc a (a + L),
      (∀ t : ℝ, ‖G (t + ω) - G t‖ < ε) ∧
      (∀ i : Fin m, ∀ t : ℝ, ∀ x ∈ M, |f i (t + ω) x - f i t x| < ε) := by
  classical
  obtain ⟨S_G, hS_G⟩ := hG.exists_finset_approx_translate (ε / 3) (by positivity)
  obtain ⟨U_f, hU_f⟩ := exists_finset_approx_translate_pi hf hM (ε / 3) (by positivity)
  refine finite_net_pigeonhole_real (S_G ×ˢ U_f)
    (fun h u ↦ (∀ t, ‖G (t + h) - G (t + u.1)‖ ≤ ε / 3) ∧
      (∀ i t, ∀ x ∈ M, |f i (t + h) x - f i (t + u.2 i) x| ≤ ε / 3))
    (fun ω ↦ (∀ t, ‖G (t + ω) - G t‖ < ε) ∧
      (∀ i t, ∀ x ∈ M, |f i (t + ω) x - f i t x| < ε))
    (fun h ↦ let ⟨sG, hsG, hGs⟩ := hS_G h; let ⟨sf, hsf, hfs⟩ := hU_f h
      ⟨(sG, sf), Finset.mem_product.2 ⟨hsG, hsf⟩, hGs, hfs⟩)
    (fun _ _ _ _ hPh hPh₀ ↦ ⟨fun t ↦ (norm_shift_sub_le G hPh.1 hPh₀.1 t).trans_lt (by linarith),
      fun i t x hx ↦ by
        have hle := norm_shift_sub_le (fun r ↦ f i r x)
          (fun r ↦ by rw [Real.norm_eq_abs]; exact hPh.2 i r x hx)
          (fun r ↦ by rw [Real.norm_eq_abs]; exact hPh₀.2 i r x hx) t
        rw [Real.norm_eq_abs] at hle; linarith⟩)

private lemma exists_common_almostPeriod_bohr_seq_one {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {m : ℕ} {G : ℝ → E} {f : Fin m → ℝ → ℝ → ℝ} {M : Set ℝ} {Z : ℤ → F}
    (hG : IsBohrAlmostPeriodic G) (hf : ∀ i : Fin m, IsBohrAlmostPeriodicUniformOn (f i) M)
    (hM : IsCompact M) (hZ : IsAlmostPeriodicSeq Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ p ∈ Icc a (a + N),
      (∀ t : ℝ, ‖G (t + p) - G t‖ < ε) ∧
      (∀ i : Fin m, ∀ t : ℝ, ∀ x ∈ M, |f i (t + p) x - f i t x| < ε) ∧
      (∀ k : ℤ, ‖Z (k + p) - Z k‖ < ε) := by
  classical
  obtain ⟨S_G, hS_G⟩ := hG.exists_finset_approx_translate (ε / 3) (by positivity)
  obtain ⟨U_f, hU_f⟩ := exists_finset_approx_translate_pi hf hM (ε / 3) (by positivity)
  obtain ⟨T_Z, hT_Z⟩ := hZ.exists_finset_approx_translate (ε / 3) (by positivity)
  refine finite_net_pigeonhole_int (S_G ×ˢ (U_f ×ˢ T_Z))
    (fun q u ↦ (∀ t, ‖G (t + q) - G (t + u.1)‖ ≤ ε / 3) ∧
      (∀ i t, ∀ x ∈ M, |f i (t + q) x - f i (t + u.2.1 i) x| ≤ ε / 3) ∧
      (∀ k, ‖Z (k + q) - Z (k + u.2.2)‖ ≤ ε / 3))
    (fun p ↦ (∀ t, ‖G (t + p) - G t‖ < ε) ∧
      (∀ i t, ∀ x ∈ M, |f i (t + p) x - f i t x| < ε) ∧ (∀ k, ‖Z (k + p) - Z k‖ < ε))
    (fun q ↦ let ⟨sG, hsG, hGs⟩ := hS_G q; let ⟨sf, hsf, hfs⟩ := hU_f q
      let ⟨sZ, hsZ, hZs⟩ := hT_Z q
      ⟨(sG, sf, sZ), Finset.mem_product.2 ⟨hsG, Finset.mem_product.2 ⟨hsf, hsZ⟩⟩, hGs, hfs, hZs⟩)
    (fun q q₀ _ _ hPq hPq₀ ↦ ⟨fun t ↦ by
        have hle := norm_shift_sub_le G hPq.1 hPq₀.1 t
        rw [show (q : ℝ) - (q₀ : ℝ) = ((q - q₀ : ℤ) : ℝ) by push_cast; ring] at hle
        exact hle.trans_lt (by linarith),
      fun i t x hx ↦ by
        have hle := norm_shift_sub_le (fun r ↦ f i r x)
          (fun r ↦ by rw [Real.norm_eq_abs]; exact hPq.2.1 i r x hx)
          (fun r ↦ by rw [Real.norm_eq_abs]; exact hPq₀.2.1 i r x hx) t
        rw [Real.norm_eq_abs,
          show (q : ℝ) - (q₀ : ℝ) = ((q - q₀ : ℤ) : ℝ) by push_cast; ring] at hle
        linarith,
      fun k ↦ (norm_shift_sub_le Z hPq.2.2 hPq₀.2.2 k).trans_lt (by linarith)⟩)

/-- **Common almost-period theorem coupling continuous-time and discrete-time data.** Given a
positive step scale `c : ℝ`, a Bohr almost-periodic function `G : ℝ → E`, finitely many
uniformly-in-`x` Bohr almost-periodic functions `f : Fin m → ℝ → ℝ → ℝ` on a compact set
`M : Set ℝ`, and an almost-periodic sequence `Z : ℤ → F`, for every `ε > 0`, there exists `N : ℕ`
with `0 < N` such that every integer interval `[a, a + N]` contains an integer `p` that is
simultaneously a `c`-scaled `ε`-almost-period for `G` and every `f i` (uniformly on `M`) and an
`ε`-almost-period for `Z`. -/
theorem exists_common_almostPeriod_bohr_seq {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {m : ℕ} {c : ℝ} (hc : 0 < c) {G : ℝ → E}
    {f : Fin m → ℝ → ℝ → ℝ} {M : Set ℝ} {Z : ℤ → F}
    (hG : IsBohrAlmostPeriodic G)
    (hf : ∀ i : Fin m, IsBohrAlmostPeriodicUniformOn (f i) M)
    (hM : IsCompact M) (hZ : IsAlmostPeriodicSeq Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ a : ℤ, ∃ p ∈ Icc a (a + N),
      (∀ t : ℝ, ‖G (t + c * p) - G t‖ < ε) ∧
      (∀ i : Fin m, ∀ t : ℝ, ∀ x ∈ M, |f i (t + c * p) x - f i t x| < ε) ∧
      (∀ k : ℤ, ‖Z (k + p) - Z k‖ < ε) := by
  obtain ⟨N, hN, hrel⟩ := exists_common_almostPeriod_bohr_seq_one (hG.comp_mul_left c)
    (fun i ↦ (hf i).comp_mul_left c) hM hZ hε
  refine ⟨N, hN, fun a ↦ ?_⟩
  obtain ⟨p, hp, hpG, hpf, hpZ⟩ := hrel a
  refine ⟨p, hp, fun t ↦ ?_, fun i t x hx ↦ ?_, hpZ⟩
  · simpa only [mul_add, mul_div_cancel₀ _ hc.ne'] using hpG (t / c)
  · simpa only [mul_add, mul_div_cancel₀ _ hc.ne'] using hpf i (t / c) x hx

end CommonAlmostPeriod

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- `Real.sin` is Bohr almost-periodic. -/
theorem isBohrAlmostPeriodic_sin : IsBohrAlmostPeriodic Real.sin :=
  isBohrAlmostPeriodic_of_periodic Real.continuous_sin Real.two_pi_pos Real.sin_periodic

/-- `Real.cos` is Bohr almost-periodic. -/
theorem isBohrAlmostPeriodic_cos : IsBohrAlmostPeriodic Real.cos :=
  isBohrAlmostPeriodic_of_periodic Real.continuous_cos Real.two_pi_pos Real.cos_periodic

/-- Every rescaled sine wave `t ↦ Real.sin (α * t)` is Bohr almost-periodic. -/
theorem isBohrAlmostPeriodic_sin_mul (α : ℝ) :
    IsBohrAlmostPeriodic (fun t : ℝ ↦ Real.sin (α * t)) :=
  isBohrAlmostPeriodic_sin.comp_mul_left α

/-- The identity `id : ℝ → ℝ` is not Bohr almost-periodic (unbounded range). -/
theorem not_isBohrAlmostPeriodic_id : ¬ IsBohrAlmostPeriodic (id : ℝ → ℝ) := fun hf ↦ by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf.isBounded_range
  let t : ℝ := max M 0 + 1
  have ht := hM t ⟨t, rfl⟩
  simp only [Real.norm_eq_abs] at ht
  linarith [le_max_left M 0, le_max_right M 0, le_abs_self t]

/-- The decaying continuous function `t ↦ (1 + t ^ 2)⁻¹` is not Bohr almost-periodic, separating
Bohr almost-periodicity from bounded uniform continuity. -/
theorem not_isBohrAlmostPeriodic_inv_one_add_sq :
    ¬ IsBohrAlmostPeriodic (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) := fun hf ↦ by
  obtain ⟨_, _, hrel⟩ := (isBohrAlmostPeriodic_iff.1 hf).2 (1 / 2) (by norm_num)
  obtain ⟨τ, hτ, hdist⟩ := hrel 2
  have h5 : (5 : ℝ) ≤ 1 + τ ^ 2 := by nlinarith [hτ.1]
  have hinv_le : (1 + τ ^ 2)⁻¹ ≤ 1 / 5 := by
    simpa only [one_div] using inv_anti₀ (by norm_num) h5
  have h0 := hdist 0
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    inv_one, Real.norm_eq_abs] at h0
  linarith [neg_le_abs ((1 + τ ^ 2)⁻¹ - 1)]

/-- Every sampled sine sequence `k ↦ Real.sin (α * k)` is almost-periodic on `ℤ`. -/
theorem isAlmostPeriodicSeq_sin_mul (α : ℝ) :
    IsAlmostPeriodicSeq (fun k : ℤ ↦ Real.sin (α * k)) :=
  (isBohrAlmostPeriodic_sin_mul α).restrict_int

/-- The identity sequence `id : ℤ → ℤ` is not almost-periodic (unbounded range). -/
theorem not_isAlmostPeriodicSeq_id : ¬ IsAlmostPeriodicSeq (id : ℤ → ℤ) := fun hz ↦ by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hz.isBounded_range
  let n : ℤ := ⌈max M 0⌉ + 1
  have hn := hM n ⟨n, rfl⟩
  simp only [Int.norm_eq_abs] at hn
  have hceil : max M 0 ≤ (⌈max M 0⌉ : ℝ) := Int.le_ceil _
  have hcast : (n : ℝ) = (⌈max M 0⌉ : ℝ) + 1 := by simp only [n, Int.cast_add, Int.cast_one]
  linarith [le_max_left M 0, le_max_right M 0, le_abs_self (n : ℝ)]

end Witnesses

end ODE
