module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Consequences

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Radial Dilation and Montel Reduction for Wick's Real Stabilization Theorem

This module reduces `Complex.wick_realStabilization_ball` to pairs $(f_1, f_2)$ of functions that
are holomorphic and Schwarz-symmetric on an open disc $B(0, R)$ with $R > 1$, non-vanishing on the
unit circle $\partial B(0, 1)$, bounded by $1$ on $\overline{B}(0, 1)$, uniformly corona-separated
by $|f_1| + |f_2| \ge \delta$ on $\overline{B}(0, 1)$, and strictly positive on the
$\varepsilon$-approximate real zeros of $f_2$ in $[-1, 1]$.
-/

@[expose] public section

open Set Metric Filter Topology BoundedContinuousFunction MeasureTheory
open scoped ComplexConjugate

namespace Complex

namespace WickMontel

/-- Bundling a bounded holomorphic Schwarz-symmetric function on $B(0, 1)$ into
`Complex.HInftyRealSubalg` with norm bound `C`. -/
noncomputable def mkHInftyReal {f : ℂ → ℂ} {C : ℝ}
    (hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, conj (f (conj z)) = f z) :
    HInftyRealSubalg :=
  ⟨⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : ball (0 : ℂ) 1 ↦ f z.1)
      (hdiff.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2)
      C
      (fun z ↦ hbound z.1 z.2),
    by
      rw [mem_HInftyBanachAlg_iff]
      exact hdiff.congr fun z hz ↦ by simp [bcfZeroExtend_of_mem _ hz]⟩,
   by
    rw [mem_HInftyRealSubalg_iff, isSchwarzSymmetric_iff]
    apply Subtype.ext
    ext z
    change conj (f (conj z.1)) = f z.1
    exact hsymm z.1 z.2⟩

@[simp]
lemma coe_mkHInftyReal_apply {f : ℂ → ℂ} {C : ℝ}
    (hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, conj (f (conj z)) = f z)
    (z : ball (0 : ℂ) 1) :
    (mkHInftyReal hdiff hbound hsymm).1.1 z = f z.1 := rfl

lemma norm_mkHInftyReal_le {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, conj (f (conj z)) = f z) :
    ‖mkHInftyReal hdiff hbound hsymm‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr fun z ↦ hbound z.1 z.2

/-- Monotonicity of `HasBoundedUnitBezoutSolution` in `C`. -/
lemma hasBoundedUnitBezoutSolution_mono {A : Type*} [NormedCommRing A] {C C' : ℝ} {f₁ f₂ : A}
    (h : Ring.HasBoundedUnitBezoutSolution C f₁ f₂) (hCC' : C ≤ C') :
    Ring.HasBoundedUnitBezoutSolution C' f₁ f₂ := by
  rcases h with ⟨g₁, g₂, hg₁, hg₁_inv, hg₂, hbez⟩
  exact ⟨g₁, g₂, hg₁.trans hCC', hg₁_inv.trans hCC', hg₂.trans hCC', hbez⟩

/-- Negating the first coordinate preserves `HasBoundedUnitBezoutSolution C`. -/
lemma hasBoundedUnitBezoutSolution_neg_left {A : Type*} [NormedCommRing A] {C : ℝ} {f₁ f₂ : A}
    (h : Ring.HasBoundedUnitBezoutSolution C (-f₁) f₂) :
    Ring.HasBoundedUnitBezoutSolution C f₁ f₂ := by
  rcases h with ⟨g₁, g₂, hg₁, hg₁_inv, hg₂, hbez⟩
  refine ⟨-g₁, g₂, ?_, ?_, hg₂, ?_⟩
  · simpa only [Units.val_neg, norm_neg] using hg₁
  · simpa only [inv_neg, Units.val_neg, norm_neg] using hg₁_inv
  · simpa only [Units.val_neg, mul_neg, neg_mul] using hbez

/-- Degenerate case `f₁ = 0`: `|f₂| ≥ δ` makes `f₂` a unit with `‖f₂⁻¹‖ ≤ δ⁻¹`. -/
lemma hasBoundedUnitBezoutSolution_of_left_eq_zero {δ : ℝ} (hδ : 0 < δ)
    {f₁ f₂ : HInftyRealSubalg} (hf₁ : f₁ = 0)
    (hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1.1 z‖ + ‖f₂.1.1 z‖) :
    Ring.HasBoundedUnitBezoutSolution (max 1 δ⁻¹) f₁ f₂ := by
  have hf₂_low : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₂.1.1 z‖ := fun z ↦ by
    have hz := hlow z
    rw [hf₁] at hz
    simpa using hz
  have hf₂_ne : ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend f₂.1.1 z ≠ 0 := fun z hz ↦ by
    rw [bcfZeroExtend_of_mem _ hz]
    exact norm_pos_iff.mp (hδ.trans_le (hf₂_low ⟨z, hz⟩))
  let g₂ : HInftyRealSubalg :=
    mkHInftyReal (f₂.1.2.inv hf₂_ne)
      (fun z hz ↦ by
        simp only [Pi.inv_apply, norm_inv, bcfZeroExtend_of_mem _ hz]
        exact inv_anti₀ hδ (hf₂_low ⟨z, hz⟩))
      (fun z hz ↦ by
        simp only [Pi.inv_apply, map_inv₀, bcfZeroExtend_of_mem _ (conj_mem_ball_zero_one hz),
          bcfZeroExtend_of_mem _ hz]
        have hsym := congrArg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 ⟨z, hz⟩) f₂.2
        simpa [coe_schwarzSymmHInfty_apply] using congrArg Inv.inv hsym)
  refine ⟨1, g₂, ?_, ?_, ?_, ?_⟩
  · calc ‖((1 : HInftyRealSubalgˣ) : HInftyRealSubalg)‖
        = ‖(1 : HInftyBanachAlg (ball (0 : ℂ) 1))‖ := rfl
      _ = 1 := norm_one_hInftyBanachAlg_ball
      _ ≤ max 1 δ⁻¹ := le_max_left _ _
  · calc ‖(((1 : HInftyRealSubalgˣ)⁻¹ : HInftyRealSubalgˣ) : HInftyRealSubalg)‖
        = ‖(1 : HInftyBanachAlg (ball (0 : ℂ) 1))‖ := by simp
      _ = 1 := norm_one_hInftyBanachAlg_ball
      _ ≤ max 1 δ⁻¹ := le_max_left _ _
  · exact (norm_mkHInftyReal_le (inv_nonneg.mpr hδ.le) _ _ _).trans (le_max_right _ _)
  · apply Subtype.ext; apply Subtype.ext; ext z
    rw [hf₁]
    change (0 : ℂ) * 1 + f₂.1.1 z * (bcfZeroExtend f₂.1.1 z.1)⁻¹ = 1
    rw [zero_mul, zero_add, bcfZeroExtend_of_mem _ z.2]
    exact mul_inv_cancel₀ (norm_pos_iff.mp (hδ.trans_le (hf₂_low z)))

/-- Degenerate case `f₂ = 0`: `|f₁| ≥ δ` makes `f₁` a unit with `‖f₁⁻¹‖ ≤ δ⁻¹`. -/
lemma hasBoundedUnitBezoutSolution_of_right_eq_zero {δ : ℝ} (hδ : 0 < δ)
    {f₁ f₂ : HInftyRealSubalg} (hf₁_norm : ‖f₁‖ ≤ 1) (hf₂ : f₂ = 0)
    (hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1.1 z‖ + ‖f₂.1.1 z‖) :
    Ring.HasBoundedUnitBezoutSolution (max 1 δ⁻¹) f₁ f₂ := by
  have hf₁_low : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1.1 z‖ := fun z ↦ by
    have hz := hlow z
    rw [hf₂] at hz
    simpa using hz
  have hf₁_ne : ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend f₁.1.1 z ≠ 0 := fun z hz ↦ by
    rw [bcfZeroExtend_of_mem _ hz]
    exact norm_pos_iff.mp (hδ.trans_le (hf₁_low ⟨z, hz⟩))
  let g₁val : HInftyRealSubalg :=
    mkHInftyReal (f₁.1.2.inv hf₁_ne)
      (fun z hz ↦ by
        simp only [Pi.inv_apply, norm_inv, bcfZeroExtend_of_mem _ hz]
        exact inv_anti₀ hδ (hf₁_low ⟨z, hz⟩))
      (fun z hz ↦ by
        simp only [Pi.inv_apply, map_inv₀, bcfZeroExtend_of_mem _ (conj_mem_ball_zero_one hz),
          bcfZeroExtend_of_mem _ hz]
        have hsym := congrArg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 ⟨z, hz⟩) f₁.2
        simpa [coe_schwarzSymmHInfty_apply] using congrArg Inv.inv hsym)
  have hmul : f₁ * g₁val = 1 := by
    apply Subtype.ext; apply Subtype.ext; ext z
    change f₁.1.1 z * (bcfZeroExtend f₁.1.1 z.1)⁻¹ = 1
    rw [bcfZeroExtend_of_mem _ z.2]
    exact mul_inv_cancel₀ (norm_pos_iff.mp (hδ.trans_le (hf₁_low z)))
  let g₁ : HInftyRealSubalgˣ :=
    { val := g₁val
      inv := f₁
      val_inv := by rw [mul_comm]; exact hmul
      inv_val := hmul }
  refine ⟨g₁, 0, ?_, ?_, ?_, ?_⟩
  · change ‖g₁val‖ ≤ max 1 δ⁻¹
    exact (norm_mkHInftyReal_le (inv_nonneg.mpr hδ.le) _ _ _).trans (le_max_right _ _)
  · exact hf₁_norm.trans (le_max_left _ _)
  · rw [norm_zero]; exact zero_le_one.trans (le_max_left _ _)
  · rw [hf₂, mul_zero, add_zero]; exact hmul

/-- A nonzero holomorphic function on $B(0, 1)$ has only finitely many zeros in every closed disc
$\overline{B}(0, s)$ with $s < 1$. -/
lemma finite_zeros_in_closedBall {f : ℂ → ℂ} (hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, f z₀ ≠ 0) {s : ℝ} (hs : s < 1) :
    ({z ∈ closedBall (0 : ℂ) s | f z = 0}).Finite := by
  by_contra hinf
  have hsub : {z ∈ closedBall (0 : ℂ) s | f z = 0} ⊆ closedBall (0 : ℂ) s := fun _ hz ↦ hz.1
  obtain ⟨w, hw_mem, hw_acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall (0 : ℂ) s) hsub
  have hw_ball : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hw_mem
    rw [mem_ball_zero_iff]
    exact hw_mem.trans_lt hs
  have hana : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
    hdiff.analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] w, f z = 0 := by
    rw [frequently_nhdsWithin_iff]
    rw [accPt_iff_frequently] at hw_acc
    exact hw_acc.mono fun z ⟨hne_w, hz_mem⟩ ↦ ⟨hz_mem.2, hne_w⟩
  have heq : EqOn f 0 (ball (0 : ℂ) 1) :=
    hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hw_ball hfreq
  rcases hne with ⟨z₀, hz₀, hfz₀⟩
  exact hfz₀ (heq hz₀)

/-- The set of radii $r \in (0, 1)$ where a nonzero holomorphic function on $B(0, 1)$ vanishes
somewhere on the circle $|z| = r$ is countable. -/
lemma countable_zero_radii {f : ℂ → ℂ} (hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) 1, f z₀ ≠ 0) :
    ({r : ℝ | r < 1 ∧ ∃ z : ℂ, ‖z‖ = r ∧ f z = 0}).Countable := by
  have hsub :
      {r : ℝ | r < 1 ∧ ∃ z : ℂ, ‖z‖ = r ∧ f z = 0} ⊆
        ⋃ n : ℕ, (fun z : ℂ ↦ ‖z‖) '' {z ∈ closedBall (0 : ℂ) (1 - ((n : ℝ) + 2)⁻¹) | f z = 0} := by
    intro r ⟨hr1, z, hzr, hfz⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 - r)⁻¹
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hn2 : (1 - r)⁻¹ < (n : ℝ) + 2 := hn.trans (by linarith)
    have hinv : ((n : ℝ) + 2)⁻¹ < 1 - r := by
      rw [inv_lt_comm₀ (by positivity) h1r]
      exact hn2
    refine mem_iUnion.mpr ⟨n, z, ⟨?_, hfz⟩, hzr⟩
    rw [mem_closedBall_zero_iff, hzr]
    linarith
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n ↦ ?_)
  have hs : 1 - ((n : ℝ) + 2)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (by positivity))
  exact ((finite_zeros_in_closedBall hdiff hne hs).image _).countable

/-- Existence of a sequence $r_n \to 1^-$ in $(0, 1)$ avoiding the zero circles of two nonzero
holomorphic functions on $B(0, 1)$. -/
lemma exists_radii_tendsto_one_avoiding_zeros {f₁ f₂ : ℂ → ℂ}
    (hdiff₁ : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1))
    (hdiff₂ : DifferentiableOn ℂ f₂ (ball (0 : ℂ) 1))
    (hne₁ : ∃ z₀ ∈ ball (0 : ℂ) 1, f₁ z₀ ≠ 0)
    (hne₂ : ∃ z₀ ∈ ball (0 : ℂ) 1, f₂ z₀ ≠ 0) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n < 1) ∧ Tendsto r atTop (𝓝 1) ∧
      ∀ n z, ‖z‖ = r n → f₁ z ≠ 0 ∧ f₂ z ≠ 0 := by
  let S : Set ℝ :=
    {r : ℝ | r < 1 ∧ ∃ z : ℂ, ‖z‖ = r ∧ f₁ z = 0} ∪
      {r : ℝ | r < 1 ∧ ∃ z : ℂ, ‖z‖ = r ∧ f₂ z = 0}
  have hS : S.Countable :=
    (countable_zero_radii hdiff₁ hne₁).union (countable_zero_radii hdiff₂ hne₂)
  have hex : ∀ n : ℕ, ∃ x ∈ Ioo (1 - ((n : ℝ) + 2)⁻¹) 1, x ∉ S := fun n ↦ by
    have hlt : 1 - ((n : ℝ) + 2)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (by positivity))
    have hunc : ¬ (Ioo (1 - ((n : ℝ) + 2)⁻¹) 1).Countable := by
      intro hc
      have h0 : volume (Ioo (1 - ((n : ℝ) + 2)⁻¹) 1) = 0 := hc.measure_zero volume
      rw [Real.volume_Ioo] at h0
      have hpos : (0 : ℝ) < 1 - (1 - ((n : ℝ) + 2)⁻¹) := sub_pos.mpr hlt
      exact (ENNReal.ofReal_pos.mpr hpos).ne' h0
    by_contra hall
    push Not at hall
    exact hunc (hS.mono hall)
  choose r hr_mem hr_notMem using hex
  refine ⟨r, fun n ↦ ?_, ?_, fun n z hz ↦ ?_⟩
  · have hpos : (0 : ℝ) < 1 - ((n : ℝ) + 2)⁻¹ := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hinv : ((n : ℝ) + 2)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two h2
      linarith
    exact ⟨hpos.trans (hr_mem n).1, (hr_mem n).2⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds
      (fun n ↦ (hr_mem n).1.le) (fun n ↦ (hr_mem n).2.le)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  · constructor
    · intro h0
      exact hr_notMem n (Or.inl ⟨(hr_mem n).2, z, hz, h0⟩)
    · intro h0
      exact hr_notMem n (Or.inr ⟨(hr_mem n).2, z, hz, h0⟩)

/-- Smooth-on-disc hypothesis for Wick's stabilization theorem: functions holomorphic and
Schwarz-symmetric on $B(0, R)$ with $R > 1$, non-vanishing on $\partial B(0, 1)$, bounded by $1$
and $\delta$-corona-separated on $\overline{B}(0, 1)$, with $\mathrm{Re}\, f_1(x) > 0$ on
$\{x \in [-1, 1] : \|f_2(x)\| < \varepsilon\}$. -/
def SmoothWickData (δ ε : ℝ) (f₁ f₂ : ℂ → ℂ) : Prop :=
  ∃ R : ℝ, 1 < R ∧
    DifferentiableOn ℂ f₁ (ball (0 : ℂ) R) ∧
    DifferentiableOn ℂ f₂ (ball (0 : ℂ) R) ∧
    (∀ z ∈ ball (0 : ℂ) R, conj (f₁ (conj z)) = f₁ z) ∧
    (∀ z ∈ ball (0 : ℂ) R, conj (f₂ (conj z)) = f₂ z) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, ‖f₁ z‖ ≤ 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, ‖f₂ z‖ ≤ 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, δ ≤ ‖f₁ z‖ + ‖f₂ z‖) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, f₁ z ≠ 0 ∧ f₂ z ≠ 0) ∧
    (∀ x : ℝ, x ∈ Icc (-1 : ℝ) 1 → ‖f₂ (x : ℂ)‖ < ε → 0 < (f₁ (x : ℂ)).re)

/-- Restriction of the first `SmoothWickData` function to `HInftyRealSubalg`. -/
noncomputable def SmoothWickData.toLeft {δ ε : ℝ} {f₁ f₂ : ℂ → ℂ} (h : SmoothWickData δ ε f₁ f₂) :
    HInftyRealSubalg := by
  choose R hR hdiff₁ _ hsym₁ _ hbd₁ _ _ _ _ using h
  have hsub : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := ball_subset_ball hR.le
  exact mkHInftyReal (hdiff₁.mono hsub)
    (fun z hz ↦ hbd₁ z (ball_subset_closedBall hz))
    (fun z hz ↦ hsym₁ z (hsub hz))

/-- Restriction of the second `SmoothWickData` function to `HInftyRealSubalg`. -/
noncomputable def SmoothWickData.toRight {δ ε : ℝ} {f₁ f₂ : ℂ → ℂ} (h : SmoothWickData δ ε f₁ f₂) :
    HInftyRealSubalg := by
  choose R hR _ hdiff₂ _ hsym₂ _ hbd₂ _ _ _ using h
  have hsub : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := ball_subset_ball hR.le
  exact mkHInftyReal (hdiff₂.mono hsub)
    (fun z hz ↦ hbd₂ z (ball_subset_closedBall hz))
    (fun z hz ↦ hsym₂ z (hsub hz))

/-- **Montel reduction for Wick's Real Stabilization Theorem**: uniform `C`-bounded unit-Bézout
solutions for all `SmoothWickData δ ε` pairs imply the full `wick_realStabilization_ball` with
bound `max C (max 1 δ⁻¹)`. -/
theorem wick_of_smoothWickData {δ ε C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hsmooth : ∀ f₁ f₂ : ℂ → ℂ, (h : SmoothWickData δ ε f₁ f₂) →
      Ring.HasBoundedUnitBezoutSolution C h.toLeft h.toRight) :
    ∀ f₁ f₂ : HInftyRealSubalg,
      ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁.1 f₂.1 = δ →
      HasConstantSignOnApproxRealZeros ε f₁.1 f₂.1 →
      Ring.HasBoundedUnitBezoutSolution (max C (max 1 δ⁻¹)) f₁ f₂ := by
  suffices hpos : ∀ f₁ f₂ : HInftyRealSubalg,
      ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 →
      (∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1.1 z‖ + ‖f₂.1.1 z‖) →
      (∀ x : ℝ, (hx : x ∈ Ioo (-1 : ℝ) 1) →
        ‖f₂.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩‖ < ε →
        0 < (f₁.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩).re) →
      Ring.HasBoundedUnitBezoutSolution (max C (max 1 δ⁻¹)) f₁ f₂ by
    intro f₁ f₂ hf₁ hf₂ hinf hsign
    have hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1.1 z‖ + ‖f₂.1.1 z‖ :=
      le_coronaPairInf_iff.mp hinf.ge
    rcases hsign with hsign_pos | hsign_neg
    · exact hpos f₁ f₂ hf₁ hf₂ hlow hsign_pos
    · apply hasBoundedUnitBezoutSolution_neg_left
      refine hpos (-f₁) f₂ (by simpa using hf₁) hf₂ ?_ ?_
      · intro z
        change δ ≤ ‖-f₁.1.1 z‖ + ‖f₂.1.1 z‖
        rw [norm_neg]; exact hlow z
      · intro x hx hlt
        change 0 < (-(f₁.1.1 ⟨(x : ℂ), ofReal_mem_ball_of_mem_Ioo hx⟩)).re
        rw [Complex.neg_re, neg_pos]
        exact hsign_neg x hx hlt
  intro f₁ f₂ hf₁ hf₂ hlow hsign
  by_cases hf₁0 : f₁ = 0
  · exact hasBoundedUnitBezoutSolution_mono
      (hasBoundedUnitBezoutSolution_of_left_eq_zero hδ hf₁0 hlow) (le_max_right _ _)
  by_cases hf₂0 : f₂ = 0
  · exact hasBoundedUnitBezoutSolution_mono
      (hasBoundedUnitBezoutSolution_of_right_eq_zero hδ hf₁ hf₂0 hlow) (le_max_right _ _)
  have hne₁ : ∃ z₀ ∈ ball (0 : ℂ) 1, bcfZeroExtend f₁.1.1 z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf₁0; apply Subtype.ext; apply Subtype.ext; ext z
    simpa [bcfZeroExtend_of_mem _ z.2] using hall z.1 z.2
  have hne₂ : ∃ z₀ ∈ ball (0 : ℂ) 1, bcfZeroExtend f₂.1.1 z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf₂0; apply Subtype.ext; apply Subtype.ext; ext z
    simpa [bcfZeroExtend_of_mem _ z.2] using hall z.1 z.2
  obtain ⟨r, hr_mem, hr_lim, hr_nz⟩ :=
    exists_radii_tendsto_one_avoiding_zeros f₁.1.2 f₂.1.2 hne₁ hne₂
  have hdata : ∀ n : ℕ, SmoothWickData δ ε
      (fun z ↦ bcfZeroExtend f₁.1.1 ((r n : ℂ) * z))
      (fun z ↦ bcfZeroExtend f₂.1.1 ((r n : ℂ) * z)) := fun n ↦ by
    have hr0 : 0 < r n := (hr_mem n).1
    have hr1 : r n < 1 := (hr_mem n).2
    refine ⟨(r n)⁻¹, one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmap : MapsTo (fun z : ℂ ↦ (r n : ℂ) * z) (ball (0 : ℂ) (r n)⁻¹) (ball (0 : ℂ) 1) := by
        intro z hz
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left hz hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
      exact f₁.1.2.comp ((differentiableOn_const _).mul differentiableOn_id) hmap
    · have hmap : MapsTo (fun z : ℂ ↦ (r n : ℂ) * z) (ball (0 : ℂ) (r n)⁻¹) (ball (0 : ℂ) 1) := by
        intro z hz
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left hz hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
      exact f₂.1.2.comp ((differentiableOn_const _).mul differentiableOn_id) hmap
    · intro z hz
      rw [mem_ball_zero_iff] at hz
      have hrz : (r n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left hz hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
      have hcrz : (r n : ℂ) * conj z = conj ((r n : ℂ) * z) := by simp
      dsimp only
      rw [hcrz, bcfZeroExtend_of_mem _ (conj_mem_ball_zero_one hrz), bcfZeroExtend_of_mem _ hrz]
      have hsym := congrArg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 ⟨_, hrz⟩) f₁.2
      simpa [coe_schwarzSymmHInfty_apply] using hsym
    · intro z hz
      rw [mem_ball_zero_iff] at hz
      have hrz : (r n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left hz hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
      have hcrz : (r n : ℂ) * conj z = conj ((r n : ℂ) * z) := by simp
      dsimp only
      rw [hcrz, bcfZeroExtend_of_mem _ (conj_mem_ball_zero_one hrz), bcfZeroExtend_of_mem _ hrz]
      have hsym := congrArg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 ⟨_, hrz⟩) f₂.2
      simpa [coe_schwarzSymmHInfty_apply] using hsym
    · intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hrz : (r n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_right hr0.le hz).trans_lt hr1
      dsimp only
      rw [bcfZeroExtend_of_mem _ hrz]
      exact (BoundedContinuousFunction.norm_coe_le_norm f₁.1.1 ⟨_, hrz⟩).trans hf₁
    · intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hrz : (r n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_right hr0.le hz).trans_lt hr1
      dsimp only
      rw [bcfZeroExtend_of_mem _ hrz]
      exact (BoundedContinuousFunction.norm_coe_le_norm f₂.1.1 ⟨_, hrz⟩).trans hf₂
    · intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hrz : (r n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_right hr0.le hz).trans_lt hr1
      dsimp only
      rw [bcfZeroExtend_of_mem _ hrz, bcfZeroExtend_of_mem _ hrz]
      exact hlow ⟨_, hrz⟩
    · intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      apply hr_nz n ((r n : ℂ) * z)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hz, mul_one]
    · intro x hx hlt
      have hrx_mem : r n * x ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_Icc] at hx
        rw [mem_Ioo]
        constructor <;> nlinarith
      have hrx_eq : (r n : ℂ) * (x : ℂ) = ((r n * x : ℝ) : ℂ) := by push_cast; rfl
      dsimp only at hlt ⊢
      rw [hrx_eq, bcfZeroExtend_of_mem _ (ofReal_mem_ball_of_mem_Ioo hrx_mem)] at hlt ⊢
      exact hsign (r n * x) hrx_mem hlt
  have hsol_n : ∀ n : ℕ, ∃ (g₁ : HInftyRealSubalgˣ) (g₂ : HInftyRealSubalg),
      ‖(g₁ : HInftyRealSubalg)‖ ≤ C ∧
      ‖((g₁⁻¹ : HInftyRealSubalgˣ) : HInftyRealSubalg)‖ ≤ C ∧
      ‖g₂‖ ≤ C ∧
      (hdata n).toLeft * (g₁ : HInftyRealSubalg) + (hdata n).toRight * g₂ = 1 :=
    fun n ↦ hsmooth _ _ (hdata n)
  choose G₁ G₂ hG₁ hG₁inv hG₂ hbez_n using hsol_n
  let F₁ : ℕ → ℂ → ℂ := fun n ↦ bcfZeroExtend ((G₁ n : HInftyRealSubalg).1.1)
  let H₁ : ℕ → ℂ → ℂ :=
    fun n ↦ bcfZeroExtend ((((G₁ n)⁻¹ : HInftyRealSubalgˣ) : HInftyRealSubalg).1.1)
  let F₂ : ℕ → ℂ → ℂ := fun n ↦ bcfZeroExtend (G₂ n).1.1
  have hbd_of : ∀ (F : ℕ → ℂ → ℂ), (∀ n z, z ∈ ball (0 : ℂ) 1 → ‖F n z‖ ≤ C) →
      TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) := fun _ hF ↦
    TauCeti.isLocallyBoundedOn_of_forall_norm_le hF
  obtain ⟨φ₁, g₁lim, hφ₁_mono, hg₁_diff, hg₁_lim⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ (G₁ n : HInftyRealSubalg).1.2)
      (hbd_of F₁ fun n z hz ↦ by
        dsimp only [F₁]
        rw [bcfZeroExtend_of_mem _ hz]
        exact (BoundedContinuousFunction.norm_coe_le_norm _ ⟨z, hz⟩).trans (hG₁ n))
  obtain ⟨φ₂, h₁lim, hφ₂_mono, hh₁_diff, hh₁_lim⟩ :=
    TauCeti.montel isOpen_ball
      (fun n ↦ ((((G₁ (φ₁ n))⁻¹ : HInftyRealSubalgˣ) : HInftyRealSubalg)).1.2)
      (hbd_of (fun n ↦ H₁ (φ₁ n)) fun n z hz ↦ by
        dsimp only [H₁]
        rw [bcfZeroExtend_of_mem _ hz]
        exact (BoundedContinuousFunction.norm_coe_le_norm _ ⟨z, hz⟩).trans (hG₁inv (φ₁ n)))
  obtain ⟨φ₃, g₂lim, hφ₃_mono, hg₂_diff, hg₂_lim⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ (G₂ (φ₁ (φ₂ n))).1.2)
      (hbd_of (fun n ↦ F₂ (φ₁ (φ₂ n))) fun n z hz ↦ by
        dsimp only [F₂]
        rw [bcfZeroExtend_of_mem _ hz]
        exact (BoundedContinuousFunction.norm_coe_le_norm _ ⟨z, hz⟩).trans (hG₂ (φ₁ (φ₂ n))))
  let ψ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ (φ₃ n))
  have hψ_tendsto : Tendsto ψ atTop atTop :=
    hφ₁_mono.tendsto_atTop.comp (hφ₂_mono.tendsto_atTop.comp hφ₃_mono.tendsto_atTop)
  have hpt₁ : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F₁ (ψ n) z) atTop (𝓝 (g₁lim z)) := fun z hz ↦
    (hg₁_lim.tendsto_at hz).comp (hφ₂_mono.tendsto_atTop.comp hφ₃_mono.tendsto_atTop)
  have hpt_inv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ H₁ (ψ n) z) atTop (𝓝 (h₁lim z)) :=
    fun z hz ↦ (hh₁_lim.tendsto_at hz).comp hφ₃_mono.tendsto_atTop
  have hpt₂ : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F₂ (ψ n) z) atTop (𝓝 (g₂lim z)) := fun z hz ↦
    hg₂_lim.tendsto_at hz
  have hg₁_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖g₁lim z‖ ≤ C := fun z hz ↦
    le_of_tendsto (hpt₁ z hz).norm (Eventually.of_forall fun n ↦ by
      dsimp only [F₁]
      rw [bcfZeroExtend_of_mem _ hz]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ ⟨z, hz⟩).trans (hG₁ (ψ n)))
  have hh₁_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖h₁lim z‖ ≤ C := fun z hz ↦
    le_of_tendsto (hpt_inv z hz).norm (Eventually.of_forall fun n ↦ by
      dsimp only [H₁]
      rw [bcfZeroExtend_of_mem _ hz]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ ⟨z, hz⟩).trans (hG₁inv (ψ n)))
  have hg₂_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖g₂lim z‖ ≤ C := fun z hz ↦
    le_of_tendsto (hpt₂ z hz).norm (Eventually.of_forall fun n ↦ by
      dsimp only [F₂]
      rw [bcfZeroExtend_of_mem _ hz]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ ⟨z, hz⟩).trans (hG₂ (ψ n)))
  have hsym_of : ∀ (S : ℕ → HInftyRealSubalg) (g : ℂ → ℂ),
      (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ bcfZeroExtend (S n).1.1 z) atTop (𝓝 (g z))) →
      ∀ z ∈ ball (0 : ℂ) 1, conj (g (conj z)) = g z := fun S g hlim z hz ↦ by
    have hcz := conj_mem_ball_zero_one hz
    have h1 : Tendsto (fun n ↦ conj (bcfZeroExtend (S n).1.1 (conj z))) atTop
        (𝓝 (conj (g (conj z)))) :=
      Complex.continuous_conj.continuousAt.tendsto.comp (hlim (conj z) hcz)
    have heq : (fun n ↦ conj (bcfZeroExtend (S n).1.1 (conj z))) =
        (fun n ↦ bcfZeroExtend (S n).1.1 z) := by
      ext n
      rw [bcfZeroExtend_of_mem _ hcz, bcfZeroExtend_of_mem _ hz]
      have hsym := congrArg (fun u : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ u.1 ⟨z, hz⟩) (S n).2
      simpa [coe_schwarzSymmHInfty_apply] using hsym
    rw [heq] at h1
    exact tendsto_nhds_unique h1 (hlim z hz)
  let g₁_el : HInftyRealSubalg :=
    mkHInftyReal hg₁_diff hg₁_bd (hsym_of (fun n ↦ (G₁ (ψ n) : HInftyRealSubalg)) g₁lim hpt₁)
  let h₁_el : HInftyRealSubalg :=
    mkHInftyReal hh₁_diff hh₁_bd
      (hsym_of (fun n ↦ (((G₁ (ψ n))⁻¹ : HInftyRealSubalgˣ) : HInftyRealSubalg)) h₁lim hpt_inv)
  let g₂_el : HInftyRealSubalg :=
    mkHInftyReal hg₂_diff hg₂_bd (hsym_of (fun n ↦ G₂ (ψ n)) g₂lim hpt₂)
  have hmul_lim : g₁_el * h₁_el = 1 := by
    apply Subtype.ext; apply Subtype.ext; ext z
    change g₁lim z.1 * h₁lim z.1 = 1
    have hprod : Tendsto (fun n ↦ F₁ (ψ n) z.1 * H₁ (ψ n) z.1) atTop (𝓝 (g₁lim z.1 * h₁lim z.1)) :=
      (hpt₁ z.1 z.2).mul (hpt_inv z.1 z.2)
    have hconst : (fun n ↦ F₁ (ψ n) z.1 * H₁ (ψ n) z.1) = fun _ ↦ (1 : ℂ) := by
      ext n
      dsimp only [F₁, H₁]
      rw [bcfZeroExtend_of_mem _ z.2, bcfZeroExtend_of_mem _ z.2]
      exact congrArg (fun u : HInftyRealSubalg ↦ u.1.1 z) (G₁ (ψ n)).val_inv
    rw [hconst] at hprod
    exact tendsto_nhds_unique hprod tendsto_const_nhds
  let g₁_unit : HInftyRealSubalgˣ :=
    { val := g₁_el
      inv := h₁_el
      val_inv := hmul_lim
      inv_val := by rw [mul_comm]; exact hmul_lim }
  refine ⟨g₁_unit, g₂_el, ?_, ?_, ?_, ?_⟩
  · change ‖g₁_el‖ ≤ max C (max 1 δ⁻¹)
    exact (norm_mkHInftyReal_le hC _ _ _).trans (le_max_left _ _)
  · change ‖h₁_el‖ ≤ max C (max 1 δ⁻¹)
    exact (norm_mkHInftyReal_le hC _ _ _).trans (le_max_left _ _)
  · exact (norm_mkHInftyReal_le hC _ _ _).trans (le_max_left _ _)
  · apply Subtype.ext; apply Subtype.ext; ext z
    change f₁.1.1 z * g₁lim z.1 + f₂.1.1 z * g₂lim z.1 = 1
    have hr_sub : Tendsto (fun n ↦ (r (ψ n) : ℂ) * z.1) atTop (𝓝 z.1) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hr_lim.comp hψ_tendsto)).mul_const z.1
    have hf₁_lim : Tendsto (fun n ↦ bcfZeroExtend f₁.1.1 ((r (ψ n) : ℂ) * z.1)) atTop
        (𝓝 (f₁.1.1 z)) := by
      have hc : ContinuousAt (bcfZeroExtend f₁.1.1) z.1 :=
        (f₁.1.2.differentiableAt (isOpen_ball.mem_nhds z.2)).continuousAt
      simpa [Function.comp_def, bcfZeroExtend_of_mem _ z.2] using hc.tendsto.comp hr_sub
    have hf₂_lim : Tendsto (fun n ↦ bcfZeroExtend f₂.1.1 ((r (ψ n) : ℂ) * z.1)) atTop
        (𝓝 (f₂.1.1 z)) := by
      have hc : ContinuousAt (bcfZeroExtend f₂.1.1) z.1 :=
        (f₂.1.2.differentiableAt (isOpen_ball.mem_nhds z.2)).continuousAt
      simpa [Function.comp_def, bcfZeroExtend_of_mem _ z.2] using hc.tendsto.comp hr_sub
    have hsum_lim := (hf₁_lim.mul (hpt₁ z.1 z.2)).add (hf₂_lim.mul (hpt₂ z.1 z.2))
    have hsum_const :
        (fun n ↦ bcfZeroExtend f₁.1.1 ((r (ψ n) : ℂ) * z.1) * F₁ (ψ n) z.1 +
          bcfZeroExtend f₂.1.1 ((r (ψ n) : ℂ) * z.1) * F₂ (ψ n) z.1) = fun _ ↦ (1 : ℂ) := by
      ext n
      have hb := congrArg (fun u : HInftyRealSubalg ↦ u.1.1 z) (hbez_n (ψ n))
      simpa [F₁, F₂, SmoothWickData.toLeft, SmoothWickData.toRight, bcfZeroExtend_of_mem _ z.2]
        using hb
    rw [hsum_const] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds

end WickMontel

end Complex
