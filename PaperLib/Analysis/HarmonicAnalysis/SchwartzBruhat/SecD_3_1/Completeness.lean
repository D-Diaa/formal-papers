/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.Space
public import PaperLib.Analysis.LocallyConvex.Completion

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Completeness, Fréchet Space Structure, and Uniform Schwartz Characterization

This module establishes the uniform Schwartz characterization of holomorphic functions on vertical
strips, constructs a countable generating seminorm family indexed by rational compact subintervals
for any open base set `S ⊆ ℝ`, characterizes convergence in `Complex.SchwartzBergmanSpace S`, and
proves that `Complex.SchwartzBergmanSpace S` is a complete, completely metrizable `ℂ`- and
`ℝ`-Fréchet space.

## Main declarations

* `Complex.SchwartzBergmanSpace.IsUniformlySchwartzOnStrip`,
  `Complex.SchwartzBergmanSpace.isUniformlySchwartzOnStrip_def`: uniform rapid decay of all
  complex derivatives on compact substrips of `verticalStripSet S`.
* `Complex.SchwartzBergmanSpace.isUniformlySchwartzOnStrip_iff_decay`,
  `Complex.SchwartzBergmanSpace.isUniformlySchwartzOnStrip_iff_verticalSlice_bounds`,
  `Complex.SchwartzBergmanSpace.isUniformlySchwartzOnStrip`: equivalence of uniform Schwartz decay
  on strips with zero-derivative polynomial decay and with uniform vertical-slice Schwartz bounds.
* `Complex.RationalCompactSubinterval`, `Complex.RationalCompactSubinterval.toCompactSubinterval`,
  `Complex.SchwartzBergmanSpace.ratStripSupSeminorm`,
  `Complex.SchwartzBergmanSpace.withSeminorms_ratStripSupSeminorm`,
  `Complex.SchwartzBergmanSpace.firstCountableTopology`: countable rational-endpoint generating
  seminorm family and first-countability for any open `S ⊆ ℝ`.
* `Complex.SchwartzBergmanSpace.tendsto_iff_stripSupSeminorm`,
  `Complex.SchwartzBergmanSpace.tendstoUniformlyOn_pow_mul_of_tendsto`,
  `Complex.SchwartzBergmanSpace.tendstoLocallyUniformlyOn_of_tendsto`: convergence characterizations
  via strip-supremum seminorms, weighted uniform convergence on closed substrips, and locally
  uniform convergence on `verticalStripSet S`.
* `Complex.SchwartzBergmanSpace.completeSpace`, `Complex.SchwartzBergmanSpace.isFrechetSpace`,
  `Complex.SchwartzBergmanSpace.isFrechetSpace_real`,
  `Complex.SchwartzBergmanSpace.isCompletelyMetrizableSpace`: completeness, `ℂ`- and `ℝ`-Fréchet
  space structures, and complete metrizability of `SchwartzBergmanSpace S` for open `S ⊆ ℝ`.

All declarations in this module are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Complex

namespace SchwartzBergmanSpace

/-! ### Uniform Schwartz characterization on vertical strips -/

/-- A function `ϕ : ℂ → ℂ` is **uniformly Schwartz on the vertical strip** `verticalStripSet S` if
it is holomorphic on `verticalStripSet S` and `s ↦ s ^ N * iteratedDeriv k ϕ s` is bounded on every
compact substrip `verticalStripSet (Icc c d)` with `Icc c d ⊆ S`. -/
def IsUniformlySchwartzOnStrip (S : Set ℝ) (ϕ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ϕ (verticalStripSet S) ∧
    ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N k : ℕ,
      ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * iteratedDeriv k ϕ s‖ ≤ M

/-- Definitional unfolding of `Complex.SchwartzBergmanSpace.IsUniformlySchwartzOnStrip`. -/
theorem isUniformlySchwartzOnStrip_def (S : Set ℝ) (ϕ : ℂ → ℂ) :
    IsUniformlySchwartzOnStrip S ϕ =
      (DifferentiableOn ℂ ϕ (verticalStripSet S) ∧
        ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N k : ℕ,
          ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * iteratedDeriv k ϕ s‖ ≤ M) :=
  rfl

/-- For open `S ⊆ ℝ`, a holomorphic function on `verticalStripSet S` is uniformly Schwartz on the
strip if and only if `s ↦ s ^ N * ϕ s` is bounded on every compact substrip. -/
theorem isUniformlySchwartzOnStrip_iff_decay {S : Set ℝ} (hS : IsOpen S) {ϕ : ℂ → ℂ} :
    IsUniformlySchwartzOnStrip S ϕ ↔
      DifferentiableOn ℂ ϕ (verticalStripSet S) ∧
        ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N : ℕ,
          ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * ϕ s‖ ≤ M := by
  constructor
  · rintro ⟨hdiff, hbdd⟩
    refine ⟨hdiff, fun c d hcd hsub N ↦ ?_⟩
    simpa only [iteratedDeriv_zero] using hbdd hcd hsub N 0
  · rintro ⟨hdiff, hbdd⟩
    refine ⟨hdiff, fun c d _ hsub N k ↦ ?_⟩
    exact bdd_pow_mul_iteratedDeriv_of_bdd_pow_mul hS N hdiff
      (fun a b hsub' ↦ by
        by_cases hab : a ≤ b
        · exact hbdd hab hsub' N
        · exact ⟨0, fun s hs ↦ absurd (hs.1.trans hs.2) hab⟩)
      k hsub

/-- For open `S ⊆ ℝ`, uniform Schwartz decay on `verticalStripSet S` is equivalent to holomorphicity
together with uniform real Schwartz bounds along all vertical lines `t ↦ ϕ (σ + i t)` for `σ` in
compact subintervals of `S`. -/
theorem isUniformlySchwartzOnStrip_iff_verticalSlice_bounds {S : Set ℝ} (hS : IsOpen S)
    {ϕ : ℂ → ℂ} :
    IsUniformlySchwartzOnStrip S ϕ ↔
      DifferentiableOn ℂ ϕ (verticalStripSet S) ∧
        ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N k : ℕ,
          ∃ M : ℝ, ∀ σ ∈ Icc c d, ∀ t : ℝ,
            ‖t‖ ^ N *
              ‖iteratedFDeriv ℝ k (fun u : ℝ ↦ ϕ ((σ : ℂ) + (u : ℂ) * Complex.I)) t‖ ≤ M := by
  constructor
  · rintro ⟨hdiff, hbdd⟩
    refine ⟨hdiff, fun c d hcd hsub N k ↦ ?_⟩
    obtain ⟨M, hM⟩ := hbdd hcd hsub N k
    refine ⟨M, fun σ hσ t ↦ ?_⟩
    rw [norm_iteratedFDeriv_verticalSlice hS hdiff (hsub hσ) k t]
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hs : s ∈ verticalStripSet (Icc c d) := by simpa [s] using hσ
    have ht_le : ‖t‖ ≤ ‖s‖ := by
      have him : s.im = t := by simp [s]
      rw [Real.norm_eq_abs, ← him]
      exact Complex.abs_im_le_norm s
    calc ‖t‖ ^ N * ‖iteratedDeriv k ϕ s‖
        ≤ ‖s‖ ^ N * ‖iteratedDeriv k ϕ s‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg t) ht_le N) (norm_nonneg _)
      _ = ‖s ^ N * iteratedDeriv k ϕ s‖ := by rw [norm_mul, norm_pow]
      _ ≤ M := hM s hs
  · rintro ⟨hdiff, hslice⟩
    refine ⟨hdiff, fun c d hcd hsub N k ↦ ?_⟩
    choose M hM using fun j : ℕ ↦ hslice hcd hsub j k
    set A : ℝ := max |c| |d|
    have hA_nn : 0 ≤ A := le_trans (abs_nonneg c) (le_max_left |c| |d|)
    refine ⟨∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * A ^ (N - j) * M j, fun s hs ↦ ?_⟩
    set σ : ℝ := s.re
    set t : ℝ := s.im
    have hσ_mem : σ ∈ Icc c d := hs
    have hs_eq : (σ : ℂ) + (t : ℂ) * Complex.I = s := Complex.re_add_im s
    have hσ_abs : |σ| ≤ A :=
      abs_le.mpr
        ⟨by linarith [neg_abs_le c, le_max_left |c| |d|, hσ_mem.1],
         by linarith [le_abs_self d, le_max_right |c| |d|, hσ_mem.2]⟩
    have hnorm_s : ‖s‖ ≤ ‖t‖ + A := by
      calc ‖s‖ = ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by rw [hs_eq]
        _ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |σ| + ‖t‖ := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs]
        _ ≤ ‖t‖ + A := by linarith
    have hpow : ‖s‖ ^ N ≤
        ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * A ^ (N - j) * ‖t‖ ^ j := by
      calc ‖s‖ ^ N ≤ (‖t‖ + A) ^ N := pow_le_pow_left₀ (norm_nonneg s) hnorm_s N
        _ = ∑ j ∈ Finset.range (N + 1), ‖t‖ ^ j * A ^ (N - j) * (N.choose j : ℝ) :=
            add_pow ‖t‖ A N
        _ = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * A ^ (N - j) * ‖t‖ ^ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hderiv_eq : ‖iteratedDeriv k ϕ s‖ =
        ‖iteratedFDeriv ℝ k (fun u : ℝ ↦ ϕ ((σ : ℂ) + (u : ℂ) * Complex.I)) t‖ := by
      rw [norm_iteratedFDeriv_verticalSlice hS hdiff (hsub hσ_mem) k t, hs_eq]
    calc ‖s ^ N * iteratedDeriv k ϕ s‖
        = ‖s‖ ^ N * ‖iteratedDeriv k ϕ s‖ := by rw [norm_mul, norm_pow]
      _ ≤ (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * A ^ (N - j) * ‖t‖ ^ j) *
            ‖iteratedDeriv k ϕ s‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = ∑ j ∈ Finset.range (N + 1),
            (N.choose j : ℝ) * A ^ (N - j) * (‖t‖ ^ j * ‖iteratedDeriv k ϕ s‖) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * A ^ (N - j) * M j := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hderiv_eq]
          exact hM j σ hσ_mem t

/-- Every element of `SchwartzBergmanSpace S` (for open `S ⊆ ℝ`) is uniformly Schwartz on
`verticalStripSet S`. -/
theorem isUniformlySchwartzOnStrip {S : Set ℝ} (hS : IsOpen S)
    (ϕ : SchwartzBergmanSpace S) : IsUniformlySchwartzOnStrip S ϕ :=
  (isUniformlySchwartzOnStrip_iff_decay hS).mpr
    ⟨ϕ.differentiableOn, fun _ _ hcd hsub N ↦ ϕ.decay hcd hsub N⟩

end SchwartzBergmanSpace

/-! ### Countable rational-interval generating family and first-countability -/

/-- A nonempty compact subinterval `[lower, upper] ⊆ S` with rational endpoints `lower ≤ upper`. -/
@[ext]
structure RationalCompactSubinterval (S : Set ℝ) where
  /-- Left rational endpoint of the subinterval. -/
  lower : ℚ
  /-- Right rational endpoint of the subinterval. -/
  upper : ℚ
  /-- Nonemptiness condition `lower ≤ upper`. -/
  le : lower ≤ upper
  /-- Containment `[(lower : ℝ), (upper : ℝ)] ⊆ S`. -/
  subset : Icc (lower : ℝ) (upper : ℝ) ⊆ S

namespace RationalCompactSubinterval

/-- `RationalCompactSubinterval S` is countable by embedding into `ℚ × ℚ`. -/
instance instCountable (S : Set ℝ) : Countable (RationalCompactSubinterval S) :=
  Function.Injective.countable (f := fun J : RationalCompactSubinterval S ↦ (J.lower, J.upper))
    fun _ _ h ↦ RationalCompactSubinterval.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Forget rationality of the endpoints to obtain a `CompactSubinterval S`. -/
def toCompactSubinterval {S : Set ℝ} (J : RationalCompactSubinterval S) : CompactSubinterval S where
  lower := (J.lower : ℝ)
  upper := (J.upper : ℝ)
  le := Rat.cast_le.mpr J.le
  subset := J.subset

@[simp, grind =]
theorem toCompactSubinterval_lower {S : Set ℝ} (J : RationalCompactSubinterval S) :
    J.toCompactSubinterval.lower = (J.lower : ℝ) := rfl

@[simp, grind =]
theorem toCompactSubinterval_upper {S : Set ℝ} (J : RationalCompactSubinterval S) :
    J.toCompactSubinterval.upper = (J.upper : ℝ) := rfl

end RationalCompactSubinterval

namespace SchwartzBergmanSpace

/-- The countable sub-family of strip-supremum seminorms indexed by rational compact subintervals
of `S` and polynomial degrees `N : ℕ`. -/
def ratStripSupSeminorm (S : Set ℝ) :
    SeminormFamily ℂ (SchwartzBergmanSpace S) (RationalCompactSubinterval S × ℕ) :=
  fun i ↦ stripSupSeminorm S (i.1.toCompactSubinterval, i.2)

@[simp, grind =]
theorem ratStripSupSeminorm_apply (S : Set ℝ) (i : RationalCompactSubinterval S × ℕ) :
    ratStripSupSeminorm S i = stripSupSeminorm S (i.1.toCompactSubinterval, i.2) := rfl

private lemma exists_rationalCompactSubinterval_superset {S : Set ℝ} (hS : IsOpen S)
    (J : CompactSubinterval S) :
    ∃ Jr : RationalCompactSubinterval S,
      Icc J.lower J.upper ⊆ Icc Jr.toCompactSubinterval.lower Jr.toCompactSubinterval.upper := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := isCompact_Icc.exists_thickening_subset_open hS J.subset
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show J.lower - δ / 2 < J.lower by linarith)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show J.upper < J.upper + δ / 2 by linarith)
  have hq_le : q₁ ≤ q₂ := (Rat.cast_le (K := ℝ)).mp (by linarith [J.le])
  have hq_sub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ S := by
    intro x hx
    apply hδ_sub
    rw [Metric.mem_thickening_iff]
    by_cases hx1 : x < J.lower
    · refine ⟨J.lower, left_mem_Icc.mpr J.le, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1)]
      linarith [hx.1]
    · by_cases hx2 : J.upper < x
      · refine ⟨J.upper, right_mem_Icc.mpr J.le, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx2)]
        linarith [hx.2]
      · exact ⟨x, ⟨not_lt.mp hx1, not_lt.mp hx2⟩, by simp [hδ_pos]⟩
  refine ⟨⟨q₁, q₂, hq_le, hq_sub⟩, fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact le_trans hq₁_hi.le hx.1
  · exact le_trans hx.2 hq₂_lo.le

/-- For any open `S ⊆ ℝ`, the countable rational-endpoint strip-supremum seminorm family
`ratStripSupSeminorm S` generates the canonical topology on `SchwartzBergmanSpace S`. -/
theorem withSeminorms_ratStripSupSeminorm {S : Set ℝ} (hS : IsOpen S) :
    WithSeminorms (ratStripSupSeminorm S) := by
  refine (withSeminorms_stripSupSeminorm S).congr ?_ ?_
  · rintro ⟨Jr, N⟩
    refine ⟨{(Jr.toCompactSubinterval, N)}, 1, ?_⟩
    simp
  · rintro ⟨J, N⟩
    obtain ⟨Jr, hJr⟩ := exists_rationalCompactSubinterval_superset hS J
    refine ⟨{(Jr, N)}, 1, fun ϕ ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_apply, one_smul, Finset.sup_singleton,
      ratStripSupSeminorm_apply]
    exact stripSupSeminorm_le ϕ J N fun s hs ↦
      norm_pow_mul_le_stripSupSeminorm ϕ Jr.toCompactSubinterval N (verticalStripSet_mono hJr hs)

/-- For any open `S ⊆ ℝ`, `SchwartzBergmanSpace S` is first-countable. -/
theorem firstCountableTopology {S : Set ℝ} (hS : IsOpen S) :
    FirstCountableTopology (SchwartzBergmanSpace S) :=
  (withSeminorms_ratStripSupSeminorm hS).firstCountableTopology

/-! ### Convergence characterizations, completeness, and Fréchet space structure -/

/-- A filter in `SchwartzBergmanSpace S` converges to `ψ` if and only if every strip-supremum
seminorm of `f i - ψ` tends to `0`. -/
theorem tendsto_iff_stripSupSeminorm {S : Set ℝ} {ι : Type*} {l : Filter ι}
    {f : ι → SchwartzBergmanSpace S} {ψ : SchwartzBergmanSpace S} :
    Tendsto f l (𝓝 ψ) ↔
      ∀ (J : CompactSubinterval S) (N : ℕ),
        Tendsto (fun i ↦ stripSupSeminorm S (J, N) (f i - ψ)) l (𝓝 0) := by
  rw [(withSeminorms_stripSupSeminorm S).tendsto_nhds f ψ, Prod.forall]
  refine forall₂_congr fun J N ↦ ?_
  simp_rw [Metric.tendsto_nhds, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]

/-- Convergence in `SchwartzBergmanSpace S` implies uniform convergence of `s ↦ s ^ N * f i s`
on every compact substrip `verticalStripSet (Icc J.lower J.upper)`. -/
theorem tendstoUniformlyOn_pow_mul_of_tendsto {S : Set ℝ} {ι : Type*} {l : Filter ι}
    {f : ι → SchwartzBergmanSpace S} {ψ : SchwartzBergmanSpace S}
    (hf : Tendsto f l (𝓝 ψ)) (J : CompactSubinterval S) (N : ℕ) :
    TendstoUniformlyOn (fun i (s : ℂ) ↦ s ^ N * f i s) (fun s : ℂ ↦ s ^ N * ψ s) l
      (verticalStripSet (Icc J.lower J.upper)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [((withSeminorms_stripSupSeminorm S).tendsto_nhds f ψ).mp hf (J, N) ε hε]
    with i hi s hs
  rw [dist_comm, Complex.dist_eq, ← mul_sub]
  exact (norm_pow_mul_le_stripSupSeminorm (f i - ψ) J N hs).trans_lt hi

private lemma exists_compactSubinterval_nhds {S : Set ℝ} (hS : IsOpen S) {z : ℂ}
    (hz : z ∈ verticalStripSet S) :
    ∃ J : CompactSubinterval S,
      verticalStripSet (Icc J.lower J.upper) ∈ 𝓝[verticalStripSet S] z := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hS z.re hz
  set r : ℝ := δ / 2 with hr_eq
  have hr_pos : 0 < r := half_pos hδ_pos
  have hsub : Icc (z.re - r) (z.re + r) ⊆ S := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1, hr_eq], by linarith [hx.2, hr_eq]⟩
  refine ⟨⟨z.re - r, z.re + r, by linarith, hsub⟩, nhdsWithin_le_nhds ?_⟩
  exact Filter.mem_of_superset
    ((isOpen_verticalStripSet isOpen_Ioo).mem_nhds ⟨by linarith, by linarith⟩)
    (verticalStripSet_mono Ioo_subset_Icc_self)

/-- For open `S ⊆ ℝ`, convergence in `SchwartzBergmanSpace S` implies locally uniform convergence
on `verticalStripSet S`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {S : Set ℝ} (hS : IsOpen S) {ι : Type*} {l : Filter ι}
    {f : ι → SchwartzBergmanSpace S} {ψ : SchwartzBergmanSpace S} (hf : Tendsto f l (𝓝 ψ)) :
    TendstoLocallyUniformlyOn (fun i (s : ℂ) ↦ f i s) (fun s : ℂ ↦ ψ s) l (verticalStripSet S) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨J, hJ_nhds⟩ := exists_compactSubinterval_nhds hS hz
  refine ⟨verticalStripSet (Icc J.lower J.upper), hJ_nhds, ?_⟩
  have hu := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_pow_mul_of_tendsto hf J 0) ε hε
  simpa only [pow_zero, one_mul] using hu

/-- For any open `S ⊆ ℝ`, `SchwartzBergmanSpace S` is complete with respect to its canonical
locally convex uniformity. -/
theorem completeSpace {S : Set ℝ} (hS : IsOpen S) : CompleteSpace (SchwartzBergmanSpace S) := by
  classical
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  have hne : ℱ.NeBot := hℱ.1
  have hlim : ∀ z : ℂ, z ∈ verticalStripSet S →
      ∃ w : ℂ, Tendsto (fun ϕ : SchwartzBergmanSpace S ↦ ϕ z) ℱ (𝓝 w) := fun z hz ↦
    CompleteSpace.complete (hℱ.map (evalCLM S hz).uniformContinuous)
  let g : ℂ → ℂ := fun z ↦ if hz : z ∈ verticalStripSet S then (hlim z hz).choose else 0
  have hg_tendsto : ∀ {z : ℂ} (hz : z ∈ verticalStripSet S),
      Tendsto (fun ϕ : SchwartzBergmanSpace S ↦ ϕ z) ℱ (𝓝 (g z)) := fun hz ↦ by
    simpa only [g, hz, ↓reduceDIte] using (hlim _ hz).choose_spec
  have hunif : ∀ (J : CompactSubinterval S) (N : ℕ) {ε : ℝ}, 0 < ε →
      ∀ᶠ ϕ : SchwartzBergmanSpace S in ℱ,
        ∀ s ∈ verticalStripSet (Icc J.lower J.upper), ‖s ^ N * (ϕ s - g s)‖ ≤ ε := by
    intro J N ε hε
    have hcauchy : Tendsto (fun p : SchwartzBergmanSpace S × SchwartzBergmanSpace S ↦ p.1 - p.2)
        (ℱ ×ˢ ℱ) (𝓝 0) :=
      ((IsUniformAddGroup.cauchy_iff_tendsto ℱ).mp hℱ).2
    have hev : ∀ᶠ p : SchwartzBergmanSpace S × SchwartzBergmanSpace S in ℱ ×ˢ ℱ,
        stripSupSeminorm S (J, N) (p.1 - p.2) < ε := by
      simpa only [sub_zero] using
        ((withSeminorms_stripSupSeminorm S).tendsto_nhds _ 0).mp hcauchy (J, N) ε hε
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp hev
    filter_upwards [hP] with ϕ hϕ s hs
    have hsS : s ∈ verticalStripSet S := verticalStripSet_mono J.subset hs
    have htend : Tendsto (fun ψ : SchwartzBergmanSpace S ↦ ‖s ^ N * (ϕ s - ψ s)‖)
        ℱ (𝓝 ‖s ^ N * (ϕ s - g s)‖) :=
      ((tendsto_const_nhds.sub (hg_tendsto hsS)).const_mul (s ^ N)).norm
    refine le_of_tendsto htend ?_
    filter_upwards [hQ] with ψ hψ
    exact (norm_pow_mul_le_stripSupSeminorm (ϕ - ψ) J N hs).trans (hPQ hϕ hψ).le
  have hg_decay : ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∀ N : ℕ,
      ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * g s‖ ≤ M := by
    intro c d hcd hsub N
    let J : CompactSubinterval S := ⟨c, d, hcd, hsub⟩
    obtain ⟨ϕ₀, hϕ₀⟩ := (hunif J N zero_lt_one).exists
    obtain ⟨M, hM⟩ := ϕ₀.decay hcd hsub N
    refine ⟨M + 1, fun s hs ↦ ?_⟩
    have heq : s ^ N * g s = s ^ N * ϕ₀ s - s ^ N * (ϕ₀ s - g s) := by ring
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (hM s hs) (hϕ₀ s hs))
  have htlu : TendstoLocallyUniformlyOn (fun ϕ : SchwartzBergmanSpace S ↦ (ϕ : ℂ → ℂ)) g ℱ
      (verticalStripSet S) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨J, hJ_nhds⟩ := exists_compactSubinterval_nhds hS hz
    refine ⟨verticalStripSet (Icc J.lower J.upper), hJ_nhds, ?_⟩
    filter_upwards [hunif J 0 (half_pos hε)] with ϕ hϕ s hs
    have hle : ‖ϕ s - g s‖ ≤ ε / 2 := by simpa only [pow_zero, one_mul] using hϕ s hs
    rw [dist_comm, Complex.dist_eq]
    linarith
  have hg_diff : DifferentiableOn ℂ g (verticalStripSet S) :=
    htlu.differentiableOn (Filter.Eventually.of_forall fun ϕ ↦ ϕ.differentiableOn)
      (isOpen_verticalStripSet hS)
  let ψ : SchwartzBergmanSpace S := mkOfDifferentiableOn g hg_diff hg_decay
  refine ⟨ψ, ?_⟩
  change Tendsto id ℱ (𝓝 ψ)
  rw [(withSeminorms_stripSupSeminorm S).tendsto_nhds id ψ]
  rintro ⟨J, N⟩ ε hε
  filter_upwards [hunif J N (half_pos hε)] with ϕ hϕ
  have hle : stripSupSeminorm S (J, N) (ϕ - ψ) ≤ ε / 2 := by
    refine stripSupSeminorm_le (ϕ - ψ) J N fun s hs ↦ ?_
    have hsS : s ∈ verticalStripSet S := verticalStripSet_mono J.subset hs
    rw [sub_apply, mkOfDifferentiableOn_apply_of_mem hg_diff hg_decay hsS]
    exact hϕ s hs
  exact hle.trans_lt (half_lt_self hε)

/-- For any open `S ⊆ ℝ`, `SchwartzBergmanSpace S` is a `ℂ`-Fréchet space. -/
theorem isFrechetSpace {S : Set ℝ} (hS : IsOpen S) :
    IsFrechetSpace ℂ (SchwartzBergmanSpace S) := by
  have := completeSpace hS
  exact IsFrechetSpace.of_withSeminorms (withSeminorms_ratStripSupSeminorm hS)

/-- For any open `S ⊆ ℝ`, `SchwartzBergmanSpace S` is an `ℝ`-Fréchet space. -/
theorem isFrechetSpace_real {S : Set ℝ} (hS : IsOpen S) :
    IsFrechetSpace ℝ (SchwartzBergmanSpace S) where
  polynormableSpace := (withSeminorms_stripSupSeminorm_real S).toPolynormableSpace
  isUniformAddGroup := inferInstance
  firstCountableTopology := firstCountableTopology hS
  t2Space := inferInstance
  completeSpace := completeSpace hS

/-- For any open `S ⊆ ℝ`, `SchwartzBergmanSpace S` is completely metrizable. -/
theorem isCompletelyMetrizableSpace {S : Set ℝ} (hS : IsOpen S) :
    TopologicalSpace.IsCompletelyMetrizableSpace (SchwartzBergmanSpace S) := by
  have := isFrechetSpace hS
  exact IsFrechetSpace.isCompletelyMetrizableSpace (𝕜 := ℂ)

end SchwartzBergmanSpace

end Complex
