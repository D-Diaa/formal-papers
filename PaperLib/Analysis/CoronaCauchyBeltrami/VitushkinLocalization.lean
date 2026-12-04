module

public import PaperLib.Analysis.Complex.CoronaLocalization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Vitushkin Localization and Gamelin's Corona Localization Theorem

This module provides the pure-proof under standard Lean axioms of Gamelin's corona localization
theorem (Gamelin 1970,
*Pacific J. Math.* 34, 73–81) via Gelfand theory on $H^\infty_b(K^c)$, difference-quotient fiber
projection, and Vitushkin's $\bar{\partial}$ localization operator $T_\psi$ built from the planar
Cauchy transform and Weyl's lemma.

## Main declarations

- `Complex.gamelin_corona_localization_proof`: pure-proof under standard Lean axioms of Gamelin's
  corona localization
  theorem for compact subsets $K \subseteq \mathbb{C}$ that are locally corona solvable at every
  point $\zeta \in K$.
-/

open MeasureTheory Set Filter Metric BoundedContinuousFunction WeakDual Ideal TopologicalSpace
open scoped Topology ENNReal NNReal Real

namespace Complex

open PaperLib.Complex

/-! ### 1. Restriction, Difference Quotients, and Fiber Projection on $H^\infty_b(K^c)$ -/

section FiberProjection

/-- Pointwise extensionality for `HInftyBanachAlg Ω` on an open set `Ω` off at most two points. -/
private theorem hInftyBanachAlg_ext_of_ne₂ {Ω : Set ℂ} (hΩ : IsOpen Ω) (w₁ w₂ : ℂ)
    {a b : HInftyBanachAlg Ω} (h : ∀ z : Ω, z.1 ≠ w₁ → z.1 ≠ w₂ → a.1 z = b.1 z) :
    a = b := by
  ext z
  by_cases h12 : z.1 ≠ w₁ ∧ z.1 ≠ w₂
  · exact h z h12.1 h12.2
  · obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hΩ z.1 z.2
    let d₁ : ℝ := if z.1 = w₁ then r else dist z.1 w₁
    let d₂ : ℝ := if z.1 = w₂ then r else dist z.1 w₂
    have hd₁ : 0 < d₁ := by
      dsimp only [d₁]; split_ifs with h1
      · exact hr_pos
      · exact dist_pos.mpr h1
    have hd₂ : 0 < d₂ := by
      dsimp only [d₂]; split_ifs with h2
      · exact hr_pos
      · exact dist_pos.mpr h2
    let δ : ℝ := min r (min d₁ d₂)
    have hδ : 0 < δ := lt_min hr_pos (lt_min hd₁ hd₂)
    let seq : ℕ → ℂ := fun n ↦ z.1 + ((δ / (2 * (n + 1 : ℝ)) : ℝ) : ℂ)
    have hstep_pos : ∀ n : ℕ, 0 < δ / (2 * (n + 1 : ℝ)) := fun n ↦ by positivity
    have hstep_lt : ∀ n : ℕ, δ / (2 * (n + 1 : ℝ)) < δ := fun n ↦
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hdist_seq : ∀ n : ℕ, dist (seq n) z.1 = δ / (2 * (n + 1 : ℝ)) := fun n ↦ by
      simp only [seq, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg (hstep_pos n).le]
    have hmem : ∀ n : ℕ, seq n ∈ Ω := fun n ↦
      hball (Metric.mem_ball.mpr ((hdist_seq n).trans_lt ((hstep_lt n).trans_le (min_le_left _ _))))
    have hne : ∀ (w : ℂ) (d : ℝ), d = (if z.1 = w then r else dist z.1 w) → δ ≤ d →
        ∀ n : ℕ, seq n ≠ w := by
      intro w d hd hδd n heq
      by_cases hzw : z.1 = w
      · have h0 : dist (seq n) z.1 = 0 := by rw [heq, hzw, dist_self]
        linarith [hdist_seq n, hstep_pos n]
      · have hd_eq : d = dist z.1 w := by simp [hd, hzw]
        have hlt : dist (seq n) z.1 < dist z.1 w :=
          (hdist_seq n).trans_lt ((hstep_lt n).trans_le (hδd.trans_eq hd_eq))
        rw [heq, dist_comm] at hlt
        exact lt_irrefl _ hlt
    have hne₁ : ∀ n : ℕ, seq n ≠ w₁ :=
      hne w₁ d₁ rfl ((min_le_right _ _).trans (min_le_left _ _))
    have hne₂ : ∀ n : ℕ, seq n ≠ w₂ :=
      hne w₂ d₂ rfl ((min_le_right _ _).trans (min_le_right _ _))
    have hlim_step : Tendsto (fun n : ℕ ↦ δ / (2 * (n + 1 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop zero_lt_two h1
      have h3 := (tendsto_const_nhds (x := δ)).mul (tendsto_inv_atTop_zero.comp h2)
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using h3
    have hlim_seq : Tendsto (fun n : ℕ ↦ (⟨seq n, hmem n⟩ : Ω)) atTop (𝓝 z) := by
      rw [tendsto_subtype_rng]
      have hadd : Tendsto seq atTop (𝓝 (z.1 + ((0 : ℝ) : ℂ))) :=
        tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_step)
      simpa only [Complex.ofReal_zero, add_zero] using hadd
    have ha := a.1.continuous.continuousAt.tendsto.comp hlim_seq
    have hb := b.1.continuous.continuousAt.tendsto.comp hlim_seq
    exact tendsto_nhds_unique (ha.congr fun n ↦ h ⟨seq n, hmem n⟩ (hne₁ n) (hne₂ n)) hb

/-- Restriction $\mathbb{C}$-algebra homomorphism `HInftyBanachAlg Ω₂ →ₐ[ℂ] HInftyBanachAlg Ω₁`
for `Ω₁ ⊆ Ω₂`. -/
private noncomputable def restrictHInfty {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂) :
    HInftyBanachAlg Ω₂ →ₐ[ℂ] HInftyBanachAlg Ω₁ where
  toFun F :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : Ω₁ ↦ F.1 ⟨z.1, hsub z.2⟩)
      (F.1.continuous.comp (continuous_subtype_val.subtype_mk fun z ↦ hsub z.2))
      ‖F.1‖
      (fun z ↦ BoundedContinuousFunction.norm_coe_le_norm F.1 ⟨z.1, hsub z.2⟩),
      by
        refine (F.2.mono hsub).congr fun z hz ↦ ?_
        rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ (hsub hz)]
        rfl⟩
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl
  map_zero' := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  commutes' _ := by ext z; rfl

private lemma restrictHInfty_apply {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂)
    (F : HInftyBanachAlg Ω₂) (z : Ω₁) :
    (restrictHInfty hsub F).1 z = F.1 ⟨z.1, hsub z.2⟩ := rfl

private lemma norm_restrictHInfty_le {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂)
    (F : HInftyBanachAlg Ω₂) :
    ‖restrictHInfty hsub F‖ ≤ ‖F‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun z ↦
    BoundedContinuousFunction.norm_coe_le_norm F.1 ⟨z.1, hsub z.2⟩

private noncomputable def restrictHInftyCLM {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂) :
    HInftyBanachAlg Ω₂ →L[ℂ] HInftyBanachAlg Ω₁ :=
  (restrictHInfty hsub).toLinearMap.mkContinuous 1 fun F ↦ by
    change ‖restrictHInfty hsub F‖ ≤ 1 * ‖F‖
    rw [one_mul]
    exact norm_restrictHInfty_le hsub F

/-- Pullback of a Gelfand character on `HInftyBanachAlg Ω₁` along restriction from `Ω₂ ⊇ Ω₁`. -/
private noncomputable def pullCharacter {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂)
    (φ : characterSpace ℂ (HInftyBanachAlg Ω₁)) :
    characterSpace ℂ (HInftyBanachAlg Ω₂) where
  val := (WeakDual.CharacterSpace.toCLM φ).comp (restrictHInftyCLM hsub)
  property := by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    refine ⟨?_, fun x y ↦ ?_⟩
    · change φ (restrictHInfty hsub 1) = 1
      rw [map_one, map_one]
    · change φ (restrictHInfty hsub (x * y)) =
        φ (restrictHInfty hsub x) * φ (restrictHInfty hsub y)
      rw [map_mul, map_mul]

private lemma pullCharacter_apply {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂)
    (φ : characterSpace ℂ (HInftyBanachAlg Ω₁)) (F : HInftyBanachAlg Ω₂) :
    pullCharacter hsub φ F = φ (restrictHInfty hsub F) := rfl

/-- Bounded holomorphy of the difference quotient `dslope (bcfZeroExtend g.1) w` on an open set `Ω`
for `w ∈ Ω`. -/
private lemma isBoundedHolomorphicOn_dslope_bcfZeroExtend {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {w : ℂ} (hw : w ∈ Ω) (g : HInftyBanachAlg Ω) :
    IsBoundedHolomorphicOn Ω (dslope (bcfZeroExtend g.1) w) := by
  have hdiff : DifferentiableOn ℂ (dslope (bcfZeroExtend g.1) w) Ω :=
    (Complex.differentiableOn_dslope (hΩ.mem_nhds hw)).mpr g.2
  obtain ⟨r', hr'_pos, hball⟩ := Metric.isOpen_iff.mp hΩ w hw
  let r : ℝ := r' / 2
  have hr_pos : 0 < r := half_pos hr'_pos
  have hcb_sub : closedBall w r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr'_pos)).trans hball
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall w r).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono hcb_sub)
  let M : ℝ := max (max M₁ 0) (2 * ‖g‖ / r)
  have hM_nonneg : 0 ≤ M := le_trans (le_max_right M₁ 0) (le_max_left _ _)
  refine isBoundedHolomorphicOn_iff.mpr ⟨hdiff, M, hM_nonneg, fun z hz ↦ ?_⟩
  by_cases hzb : z ∈ closedBall w r
  · exact (hM₁ z hzb).trans ((le_max_left M₁ 0).trans (le_max_left _ _))
  · have hr_lt : r < ‖z - w‖ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hzb
    have hne : z ≠ w := fun h ↦ by rw [h, sub_self, norm_zero] at hr_lt; linarith
    rw [dslope_of_ne _ hne, slope_def_field, norm_div]
    have hnum : ‖bcfZeroExtend g.1 z - bcfZeroExtend g.1 w‖ ≤ 2 * ‖g‖ := by
      calc ‖bcfZeroExtend g.1 z - bcfZeroExtend g.1 w‖
          ≤ ‖bcfZeroExtend g.1 z‖ + ‖bcfZeroExtend g.1 w‖ := norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ :=
            add_le_add (norm_bcfZeroExtend_le_norm g z) (norm_bcfZeroExtend_le_norm g w)
        _ = 2 * ‖g‖ := by ring
    exact (div_le_div₀ (by positivity) hnum hr_pos hr_lt.le).trans (le_max_right _ _)

/-- The difference-quotient operator $Q_w g(z) = (g(z) - g(w))/(z - w)$ on $H^\infty_b(\Omega)$. -/
private noncomputable def diffQuotHInfty {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ} (hw : w ∈ Ω)
    (g : HInftyBanachAlg Ω) : HInftyBanachAlg Ω :=
  toHInftyBanachAlg (isBoundedHolomorphicOn_dslope_bcfZeroExtend hΩ hw g)

private lemma diffQuotHInfty_apply_ne {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ} (hw : w ∈ Ω)
    (g : HInftyBanachAlg Ω) {z : Ω} (hne : z.1 ≠ w) :
    (diffQuotHInfty hΩ hw g).1 z = (z.1 - w)⁻¹ * (g.1 z - g.1 ⟨w, hw⟩) := by
  change dslope (bcfZeroExtend g.1) w z.1 = _
  rw [dslope_of_ne _ hne, slope_def_field, bcfZeroExtend_of_mem g.1 z.2,
    bcfZeroExtend_of_mem g.1 hw, div_eq_inv_mul]

private lemma diffQuotHInfty_apply_self {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ} (hw : w ∈ Ω)
    (g : HInftyBanachAlg Ω) :
    (diffQuotHInfty hΩ hw g).1 ⟨w, hw⟩ = deriv (bcfZeroExtend g.1) w := by
  change dslope (bcfZeroExtend g.1) w w = _
  rw [dslope_same]

/-- Product rule for `diffQuotHInfty`: $Q_w(gh) = (Q_w g) h + g(w) Q_w h$. -/
private lemma diffQuotHInfty_mul {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ} (hw : w ∈ Ω)
    (g h : HInftyBanachAlg Ω) :
    diffQuotHInfty hΩ hw (g * h) =
      diffQuotHInfty hΩ hw g * h + g.1 ⟨w, hw⟩ • diffQuotHInfty hΩ hw h := by
  refine hInftyBanachAlg_ext_of_ne₂ hΩ w w fun z hne _ ↦ ?_
  change (diffQuotHInfty hΩ hw (g * h)).1 z =
    (diffQuotHInfty hΩ hw g).1 z * h.1 z + g.1 ⟨w, hw⟩ * (diffQuotHInfty hΩ hw h).1 z
  rw [diffQuotHInfty_apply_ne hΩ hw (g * h) hne, diffQuotHInfty_apply_ne hΩ hw g hne,
    diffQuotHInfty_apply_ne hΩ hw h hne]
  change (z.1 - w)⁻¹ * (g.1 z * h.1 z - g.1 ⟨w, hw⟩ * h.1 ⟨w, hw⟩) = _
  ring

/-- Divided-difference identity: $Q_u g - Q_w g = (u - w) Q_w(Q_u g)$. -/
private lemma diffQuotHInfty_sub {Ω : Set ℂ} (hΩ : IsOpen Ω) {u w : ℂ} (hu : u ∈ Ω) (hw : w ∈ Ω)
    (g : HInftyBanachAlg Ω) :
    diffQuotHInfty hΩ hu g - diffQuotHInfty hΩ hw g =
      (u - w) • diffQuotHInfty hΩ hw (diffQuotHInfty hΩ hu g) := by
  by_cases huw : u = w
  · subst huw; simp
  · refine hInftyBanachAlg_ext_of_ne₂ hΩ u w fun z hzu hzw ↦ ?_
    change (diffQuotHInfty hΩ hu g).1 z - (diffQuotHInfty hΩ hw g).1 z =
      (u - w) * (diffQuotHInfty hΩ hw (diffQuotHInfty hΩ hu g)).1 z
    rw [diffQuotHInfty_apply_ne hΩ hu g hzu, diffQuotHInfty_apply_ne hΩ hw g hzw,
      diffQuotHInfty_apply_ne hΩ hw (diffQuotHInfty hΩ hu g) hzw,
      diffQuotHInfty_apply_ne hΩ hu g hzu,
      diffQuotHInfty_apply_ne hΩ hu g (Ne.symm huw)]
    have h1 : z.1 - u ≠ 0 := sub_ne_zero.mpr hzu
    have h2 : z.1 - w ≠ 0 := sub_ne_zero.mpr hzw
    have h3 : w - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huw)
    field_simp
    ring

/-- Compatibility of `diffQuotHInfty` with restriction to an open subset. -/
private lemma restrictHInfty_diffQuotHInfty {Ω₁ Ω₂ : Set ℂ} (hsub : Ω₁ ⊆ Ω₂)
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) {w : ℂ} (hw : w ∈ Ω₁) (g : HInftyBanachAlg Ω₂) :
    restrictHInfty hsub (diffQuotHInfty hΩ₂ (hsub hw) g) =
      diffQuotHInfty hΩ₁ hw (restrictHInfty hsub g) := by
  refine hInftyBanachAlg_ext_of_ne₂ hΩ₁ w w fun z hne _ ↦ ?_
  rw [restrictHInfty_apply, diffQuotHInfty_apply_ne hΩ₂ (hsub hw) g hne,
    diffQuotHInfty_apply_ne hΩ₁ hw (restrictHInfty hsub g) hne,
    restrictHInfty_apply, restrictHInfty_apply]

/-- Totalized difference quotient $w \mapsto Q_w g$ extended by $0$ outside $\Omega$. -/
private noncomputable def diffQuotHInftyAt {Ω : Set ℂ} (hΩ : IsOpen Ω) (w : ℂ)
    (g : HInftyBanachAlg Ω) : HInftyBanachAlg Ω :=
  by classical exact if hw : w ∈ Ω then diffQuotHInfty hΩ hw g else 0

private lemma diffQuotHInftyAt_of_mem {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ} (hw : w ∈ Ω)
    (g : HInftyBanachAlg Ω) :
    diffQuotHInftyAt hΩ w g = diffQuotHInfty hΩ hw g := by
  classical simp [diffQuotHInftyAt, hw]

/-- Norm continuity of $w \mapsto Q_w g : \Omega \to H^\infty_b(\Omega)$. -/
private lemma continuousOn_diffQuotHInftyAt {Ω : Set ℂ} (hΩ : IsOpen Ω) (g : HInftyBanachAlg Ω) :
    ContinuousOn (fun w ↦ diffQuotHInftyAt hΩ w g) Ω := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨r', hr'_pos, hball⟩ := Metric.isOpen_iff.mp hΩ w hw
  let r : ℝ := r' / 3
  have hr_pos : 0 < r := by positivity
  let B : Set ℂ := closedBall w (3 / 2 * r)
  have hB_sub : B ⊆ Ω := fun x hx ↦
    hball (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hx).trans_lt (by dsimp only [r]; linarith)))
  let k : HInftyBanachAlg Ω := diffQuotHInfty hΩ hw g
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall w (3 / 2 * r)).exists_bound_of_continuousOn
    ((k.2.deriv hΩ).continuousOn.mono hB_sub)
  let C : ℝ := max (max M₁ 0) (4 * ‖k‖ / r)
  have hC_nonneg : 0 ≤ C := le_trans (le_max_right M₁ 0) (le_max_left _ _)
  have hbound : ∀ u ∈ ball w r,
      ‖diffQuotHInftyAt hΩ u g - diffQuotHInftyAt hΩ w g‖ ≤ C * ‖u - w‖ := by
    intro u hu
    have huB : u ∈ B :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hu).le.trans (by linarith))
    have hu_mem : u ∈ Ω := hB_sub huB
    rw [diffQuotHInftyAt_of_mem hΩ hu_mem, diffQuotHInftyAt_of_mem hΩ hw]
    have hsub_eq : diffQuotHInfty hΩ hu_mem g - diffQuotHInfty hΩ hw g =
        (u - w) • diffQuotHInfty hΩ hu_mem k := by
      have hneg := congrArg Neg.neg (diffQuotHInfty_sub hΩ hw hu_mem g)
      simpa only [neg_sub, ← neg_smul, neg_sub] using hneg
    rw [hsub_eq, norm_smul, mul_comm ‖u - w‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (BoundedContinuousFunction.norm_le hC_nonneg).mpr fun z ↦ ?_
    change ‖(diffQuotHInfty hΩ hu_mem k).1 z‖ ≤ C
    by_cases hzB : z.1 ∈ B
    · by_cases hzu : z.1 = u
      · have hz_eq : z = ⟨u, hu_mem⟩ := Subtype.ext hzu
        rw [hz_eq, diffQuotHInfty_apply_self]
        exact (hM₁ u huB).trans ((le_max_left M₁ 0).trans (le_max_left _ _))
      · rw [diffQuotHInfty_apply_ne hΩ hu_mem k hzu, norm_mul, norm_inv]
        have hdiff_B : ∀ x ∈ B, DifferentiableAt ℂ (bcfZeroExtend k.1) x := fun x hx ↦
          k.2.differentiableAt (hΩ.mem_nhds (hB_sub hx))
        have hmvt := (convex_closedBall w (3 / 2 * r)).norm_image_sub_le_of_norm_deriv_le
          hdiff_B hM₁ huB hzB
        rw [bcfZeroExtend_of_mem k.1 z.2, bcfZeroExtend_of_mem k.1 hu_mem] at hmvt
        have hpos : 0 < ‖z.1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzu)
        have hle : ‖z.1 - u‖⁻¹ * ‖k.1 z - k.1 ⟨u, hu_mem⟩‖ ≤ M₁ := by
          rw [inv_mul_le_iff₀ hpos, mul_comm]; exact hmvt
        exact hle.trans ((le_max_left M₁ 0).trans (le_max_left _ _))
    · have hzw : 3 / 2 * r < dist z.1 w := by
        simpa only [B, Metric.mem_closedBall, not_le] using hzB
      have huw : dist u w < r := Metric.mem_ball.mp hu
      have hzu_dist : r / 2 < ‖z.1 - u‖ := by
        rw [← dist_eq_norm]
        linarith [dist_triangle z.1 u w]
      have hzu : z.1 ≠ u := fun h ↦ by rw [h, sub_self, norm_zero] at hzu_dist; linarith
      rw [diffQuotHInfty_apply_ne hΩ hu_mem k hzu, norm_mul, norm_inv, ← div_eq_inv_mul]
      have hnum : ‖k.1 z - k.1 ⟨u, hu_mem⟩‖ ≤ 2 * ‖k‖ := by
        calc ‖k.1 z - k.1 ⟨u, hu_mem⟩‖
            ≤ ‖k.1 z‖ + ‖k.1 ⟨u, hu_mem⟩‖ := norm_sub_le _ _
          _ ≤ ‖k‖ + ‖k‖ := add_le_add (BoundedContinuousFunction.norm_coe_le_norm k.1 z)
              (BoundedContinuousFunction.norm_coe_le_norm k.1 ⟨u, hu_mem⟩)
          _ = 2 * ‖k‖ := by ring
      calc ‖k.1 z - k.1 ⟨u, hu_mem⟩‖ / ‖z.1 - u‖
          ≤ (2 * ‖k‖) / (r / 2) :=
            div_le_div₀ (by positivity) hnum (half_pos hr_pos) hzu_dist.le
        _ = 4 * ‖k‖ / r := by ring
        _ ≤ C := le_max_right _ _
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (C + 1)), lt_min hr_pos (div_pos hε (by linarith)), fun u hu ↦ ?_⟩
  have hu_ball : u ∈ ball w r := Metric.mem_ball.mpr (hu.trans_le (min_le_left _ _))
  have hu_eps : ‖u - w‖ < ε / (C + 1) := by
    rw [← dist_eq_norm]; exact hu.trans_le (min_le_right _ _)
  rw [dist_eq_norm]
  calc ‖diffQuotHInftyAt hΩ u g - diffQuotHInftyAt hΩ w g‖
      ≤ C * ‖u - w‖ := hbound u hu_ball
    _ ≤ (C + 1) * ‖u - w‖ := by nlinarith [norm_nonneg (u - w)]
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hu_eps (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Scalar Cauchy integral outside a compact set $K \subseteq B(0, R_0)$ over the circle
$C(0, R_1)$ ($R_0 < R_1$): $(2\pi i)^{-1} \oint_{C(0, R_1)} \frac{g(w)}{w - z}\, dw$ equals
$g(\infty)$ for $\|z\| < R_1$ and $g(\infty) - g(z)$ for $\|z\| > R_1$. -/
private lemma circleIntegral_div_sub_compl {K : Set ℂ} (hK : IsCompact K)
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₀₁ : R₀ < R₁) (hK_ball : K ⊆ ball (0 : ℂ) R₀)
    (g : HInftyBanachAlg Kᶜ) {z : ℂ} (hz : ‖z‖ ≠ R₁) :
    (∮ w in C((0 : ℂ), R₁), bcfZeroExtend g.1 w / (w - z)) =
      (2 * Real.pi * Complex.I : ℂ) *
        (if ‖z‖ < R₁ then limitAtInfty (bcfZeroExtend g.1)
         else limitAtInfty (bcfZeroExtend g.1) - bcfZeroExtend g.1 z) := by
  have hR₁ : 0 < R₁ := hR₀.trans hR₀₁
  let g₀ : ℂ → ℂ := bcfZeroExtend g.1
  let g_inf : ℂ := limitAtInfty g₀
  let G : ℂ → ℂ := Function.update (fun u : ℂ ↦ g₀ u⁻¹) 0 g_inf
  have hinv_mem : ∀ u ∈ ball (0 : ℂ) R₀⁻¹ \ {0}, u⁻¹ ∈ Kᶜ := by
    rintro u ⟨hu_ball, hu0⟩ huK
    have hu_lt : ‖u‖ < R₀⁻¹ := mem_ball_zero_iff.mp hu_ball
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hinv_gt : R₀ < ‖u⁻¹‖ := by
      rw [norm_inv]
      have h := inv_strictAnti₀ hu_pos hu_lt
      rwa [inv_inv] at h
    have hinv_lt : ‖u⁻¹‖ < R₀ := mem_ball_zero_iff.mp (hK_ball huK)
    linarith
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) R₀⁻¹) := by
    have hlim_g0 : Tendsto g₀ (cocompact ℂ) (𝓝 g_inf) :=
      tendsto_cocompact_limitAtInfty hK (isBoundedHolomorphicOn_bcfZeroExtend g)
    have hlim_inv : Tendsto (fun u : ℂ ↦ u⁻¹) (𝓝[≠] (0 : ℂ)) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_nhdsNE_zero
    have hlim_eq : limUnder (𝓝[≠] (0 : ℂ)) (fun u : ℂ ↦ g₀ u⁻¹) = g_inf :=
      (hlim_g0.comp hlim_inv).limUnder_eq
    dsimp only [G]
    rw [← hlim_eq]
    refine Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds 0 (inv_pos.mpr hR₀)) ?_ ?_
    · intro u hu
      exact ((g.2.differentiableAt (hK.isClosed.isOpen_compl.mem_nhds (hinv_mem u hu))).comp u
        (differentiableAt_inv hu.2)).differentiableWithinAt
    · refine ⟨‖g‖, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      exact norm_bcfZeroExtend_le_norm g u⁻¹
  have hG_cb : DifferentiableOn ℂ G (closedBall (0 : ℂ) R₁⁻¹) :=
    hG_diff.mono (Metric.closedBall_subset_ball (inv_strictAnti₀ hR₀ hR₀₁))
  have hchange : (∮ w in C((0 : ℂ), R₁), g₀ w / (w - z)) =
      ∮ u in C((0 : ℂ), R₁⁻¹), G u / (u * (1 - z * u)) := by
    simp only [circleIntegral, smul_eq_mul]
    have hsub_int := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ ↦ deriv (circleMap 0 R₁) θ * (g₀ (circleMap 0 R₁ θ) / (circleMap 0 R₁ θ - z)))
      (2 * Real.pi)
    simp only [sub_self, sub_zero] at hsub_int
    rw [← hsub_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    let u : ℂ := circleMap 0 R₁⁻¹ t
    have hu_ne : u ≠ 0 := by dsimp only [u, circleMap]; simp [hR₁.ne', Complex.exp_ne_zero]
    have hu_norm : ‖u‖ = R₁⁻¹ := by simp [u, abs_of_pos (inv_pos.mpr hR₁)]
    have hmap_eq : circleMap 0 R₁ (2 * Real.pi - t) = u⁻¹ := by
      dsimp only [u, circleMap]
      rw [zero_add, zero_add, mul_inv, Complex.ofReal_inv, inv_inv, ← Complex.exp_neg]
      congr 1
      have h2pi : Complex.exp ((2 * Real.pi : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm] using Complex.exp_two_pi_mul_I
      calc Complex.exp (((2 * Real.pi - t : ℝ) : ℂ) * Complex.I)
          = Complex.exp ((2 * Real.pi : ℂ) * Complex.I + -(t * Complex.I)) := by
            congr 1; push_cast; ring
        _ = Complex.exp ((2 * Real.pi : ℂ) * Complex.I) * Complex.exp (-(t * Complex.I)) :=
            Complex.exp_add _ _
        _ = Complex.exp (-(t * Complex.I)) := by rw [h2pi, one_mul]
    have hG_u : G u = g₀ u⁻¹ := Function.update_of_ne hu_ne g_inf (fun v ↦ g₀ v⁻¹)
    have h1zu_ne : 1 - z * u ≠ 0 := fun h0 ↦ by
      have hn : ‖z * u‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, hu_norm, ← div_eq_mul_inv, div_eq_iff hR₁.ne', one_mul] at hn
      exact hz hn
    have huinv_ne : u⁻¹ - z ≠ 0 := fun h0 ↦ by
      apply h1zu_ne
      rw [← sub_eq_zero.mp h0, inv_mul_cancel₀ hu_ne, sub_self]
    rw [deriv_circleMap, deriv_circleMap, hmap_eq, hG_u]
    change (u⁻¹ * Complex.I) * (g₀ u⁻¹ / (u⁻¹ - z)) =
      (u * Complex.I) * (g₀ u⁻¹ / (u * (1 - z * u)))
    field_simp
  rw [hchange]
  split_ifs with hlt
  · have hdenom_ne : ∀ u ∈ closedBall (0 : ℂ) R₁⁻¹, 1 - z * u ≠ 0 := fun u hu h0 ↦ by
      have hn : ‖z * u‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      have hu_le : ‖u‖ ≤ R₁⁻¹ := mem_closedBall_zero_iff.mp hu
      have hlt1 : ‖z‖ * ‖u‖ < 1 :=
        (mul_le_mul_of_nonneg_left hu_le (norm_nonneg z)).trans_lt
          ((mul_lt_mul_of_pos_right hlt (inv_pos.mpr hR₁)).trans_eq (mul_inv_cancel₀ hR₁.ne'))
      rw [norm_mul] at hn; linarith
    have hF_diff : DifferentiableOn ℂ (fun u ↦ G u / (1 - z * u)) (closedBall (0 : ℂ) R₁⁻¹) :=
      hG_cb.div
        ((differentiableOn_const 1).sub ((differentiableOn_const z).mul differentiableOn_id))
        hdenom_ne
    have hcif := hF_diff.circleIntegral_sub_inv_smul (Metric.mem_ball_self (inv_pos.mpr hR₁))
    have hcongr : (∮ u in C((0 : ℂ), R₁⁻¹), G u / (u * (1 - z * u))) =
        ∮ u in C((0 : ℂ), R₁⁻¹), (u - 0)⁻¹ • (G u / (1 - z * u)) := by
      refine circleIntegral.integral_congr (inv_pos.mpr hR₁).le fun u _ ↦ ?_
      rw [sub_zero, smul_eq_mul, div_eq_inv_mul, div_eq_inv_mul, mul_inv, mul_assoc]
    rw [hcongr, hcif, smul_eq_mul]
    simp only [G, g_inf, g₀, Function.update_self, mul_zero, sub_zero, div_one]
  · have hgt : R₁ < ‖z‖ := lt_of_le_of_ne (not_lt.mp hlt) hz.symm
    have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hgt; linarith
    have hzinv_mem : z⁻¹ ∈ ball (0 : ℂ) R₁⁻¹ := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ hR₁ hgt
    have hcif0 := hG_cb.circleIntegral_sub_inv_smul (Metric.mem_ball_self (inv_pos.mpr hR₁))
    have hcifz := hG_cb.circleIntegral_sub_inv_smul hzinv_mem
    have hci0 : CircleIntegrable (fun u ↦ (u - 0)⁻¹ • G u) 0 R₁⁻¹ := by
      refine ContinuousOn.circleIntegrable (inv_pos.mpr hR₁).le
        (ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
          fun u hu h0 ↦ ?_) (hG_cb.continuousOn.mono Metric.sphere_subset_closedBall))
      rw [mem_sphere_zero_iff_norm] at hu
      simp only [Pi.sub_apply, id_eq, sub_zero] at h0
      rw [h0, norm_zero] at hu
      exact (inv_pos.mpr hR₁).ne hu
    have hciz : CircleIntegrable (fun u ↦ (u - z⁻¹)⁻¹ • G u) 0 R₁⁻¹ := by
      refine ContinuousOn.circleIntegrable (inv_pos.mpr hR₁).le
        (ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
          fun u hu h0 ↦ ?_) (hG_cb.continuousOn.mono Metric.sphere_subset_closedBall))
      rw [mem_sphere_zero_iff_norm] at hu
      simp only [Pi.sub_apply, id_eq] at h0
      rw [sub_eq_zero.mp h0, norm_inv] at hu
      exact (inv_strictAnti₀ hR₁ hgt).ne hu
    have hcongr : (∮ u in C((0 : ℂ), R₁⁻¹), G u / (u * (1 - z * u))) =
        ∮ u in C((0 : ℂ), R₁⁻¹), ((u - 0)⁻¹ • G u - (u - z⁻¹)⁻¹ • G u) := by
      refine circleIntegral.integral_congr (inv_pos.mpr hR₁).le fun u hu ↦ ?_
      rw [mem_sphere_zero_iff_norm] at hu
      have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; exact (inv_pos.mpr hR₁).ne hu
      have huz_ne : u - z⁻¹ ≠ 0 := fun h ↦ by
        rw [sub_eq_zero.mp h, norm_inv] at hu; exact (inv_strictAnti₀ hR₁ hgt).ne hu
      have h1zu_ne : 1 - z * u ≠ 0 := fun h ↦ by
        have h2 : ‖z‖ * ‖u‖ = 1 := by rw [← norm_mul, (sub_eq_zero.mp h).symm, norm_one]
        rw [hu, ← div_eq_mul_inv, div_eq_iff hR₁.ne', one_mul] at h2; exact hz h2
      have h1uz_ne : 1 - u * z ≠ 0 := by rwa [mul_comm]
      have h4 : u - z⁻¹ = -(z⁻¹ * (1 - u * z)) := by field_simp [hz_ne]; ring
      simp only [sub_zero, smul_eq_mul]
      rw [h4, inv_neg, mul_inv, inv_inv, mul_comm z u]
      field_simp [hu_ne, h1uz_ne]
      ring
    rw [hcongr, circleIntegral.integral_sub hci0 hciz, hcif0, hcifz, smul_eq_mul, smul_eq_mul,
      ← mul_sub]
    have hGz : G z⁻¹ = g₀ z := by
      dsimp only [G]
      rw [Function.update_of_ne (inv_ne_zero hz_ne), inv_inv]
    simp only [hGz, G, g_inf, g₀, Function.update_self]

/-- Exact Banach-valued circle-integral identity in $H^\infty_b(K^c)$:
$g(\infty) \cdot 1 - g = (2\pi i)^{-1} \oint_{C(0, R_1)} Q_w g \, dw$. -/
private lemma circleIntegral_diffQuotHInfty {K : Set ℂ} (hK : IsCompact K)
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₀₁ : R₀ < R₁) (hK_ball : K ⊆ ball (0 : ℂ) R₀)
    (g : HInftyBanachAlg Kᶜ) :
    limitAtInfty (bcfZeroExtend g.1) • (1 : HInftyBanachAlg Kᶜ) - g =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ w in C((0 : ℂ), R₁), diffQuotHInftyAt hK.isClosed.isOpen_compl w g := by
  have hΩ : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have : CompleteSpace (HInftyBanachAlg Kᶜ) := (isClosed_HInftyBanachAlg hΩ).completeSpace_coe
  have hR₁ : 0 < R₁ := hR₀.trans hR₀₁
  have hsphere_sub : sphere (0 : ℂ) R₁ ⊆ Kᶜ := fun w hw hwK ↦ by
    have h1 : ‖w‖ = R₁ := mem_sphere_zero_iff_norm.mp hw
    have h2 : ‖w‖ < R₀ := mem_ball_zero_iff.mp (hK_ball hwK)
    linarith
  have hci : CircleIntegrable (fun w ↦ diffQuotHInftyAt hΩ w g) 0 R₁ :=
    ((continuousOn_diffQuotHInftyAt hΩ g).mono hsphere_sub).circleIntegrable hR₁.le
  let lhs : HInftyBanachAlg Kᶜ := limitAtInfty (bcfZeroExtend g.1) • 1 - g
  let rhs : HInftyBanachAlg Kᶜ :=
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C((0 : ℂ), R₁), diffQuotHInftyAt hΩ w g
  have hne_sphere : ∀ z : ↥(Kᶜ), ‖z.1‖ ≠ R₁ → lhs.1 z = rhs.1 z := by
    intro z hz_norm
    let ev : HInftyBanachAlg Kᶜ →L[ℂ] ℂ := WeakDual.CharacterSpace.toCLM (evalCharacter z)
    have hev_rhs : rhs.1 z =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ w in C((0 : ℂ), R₁), (diffQuotHInftyAt hΩ w g).1 z := by
      change ev rhs = _
      dsimp only [rhs]
      rw [map_smul, smul_eq_mul, ← ev.circleIntegral_comp_comm hci]
      rfl
    rw [hev_rhs]
    have hsplit : (∮ w in C((0 : ℂ), R₁), (diffQuotHInftyAt hΩ w g).1 z) =
        ∮ w in C((0 : ℂ), R₁),
          (bcfZeroExtend g.1 w / (w - z.1) - g.1 z * (w - z.1)⁻¹) := by
      refine circleIntegral.integral_congr hR₁.le fun w hw ↦ ?_
      have hwΩ : w ∈ Kᶜ := hsphere_sub hw
      have hzw : z.1 ≠ w := fun h ↦ hz_norm (h ▸ mem_sphere_zero_iff_norm.mp hw)
      rw [diffQuotHInftyAt_of_mem hΩ hwΩ, diffQuotHInfty_apply_ne hΩ hwΩ g hzw,
        bcfZeroExtend_of_mem g.1 hwΩ]
      have h1 : z.1 - w ≠ 0 := sub_ne_zero.mpr hzw
      have h2 : w - z.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hzw)
      field_simp
      ring
    have hci_first : CircleIntegrable (fun w ↦ bcfZeroExtend g.1 w / (w - z.1)) 0 R₁ := by
      refine ContinuousOn.circleIntegrable hR₁.le
        ((g.2.continuousOn.mono hsphere_sub).div (continuousOn_id.sub continuousOn_const)
          fun w hw h0 ↦ ?_)
      rw [mem_sphere_zero_iff_norm, sub_eq_zero.mp h0] at hw
      exact hz_norm hw
    have hci_second : CircleIntegrable (fun w ↦ g.1 z * (w - z.1)⁻¹) 0 R₁ := by
      refine ContinuousOn.circleIntegrable hR₁.le
        (continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
          fun w hw h0 ↦ ?_))
      rw [mem_sphere_zero_iff_norm, sub_eq_zero.mp h0] at hw
      exact hz_norm hw
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hsplit, circleIntegral.integral_sub hci_first hci_second,
      circleIntegral_div_sub_compl hK hR₀ hR₀₁ hK_ball g hz_norm]
    have hsecond_eval : (∮ w in C((0 : ℂ), R₁), g.1 z * (w - z.1)⁻¹) =
        if ‖z.1‖ < R₁ then (2 * Real.pi * Complex.I : ℂ) * g.1 z else 0 := by
      rw [circleIntegral.integral_const_mul]
      split_ifs with hlt
      · rw [circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr hlt), mul_comm]
      · have hgt : R₁ < ‖z.1‖ := lt_of_le_of_ne (not_lt.mp hlt) hz_norm.symm
        have hdiff_inv : DiffContOnCl ℂ (fun w ↦ (w - z.1)⁻¹) (ball (0 : ℂ) R₁) := by
          refine DifferentiableOn.diffContOnCl
            ((differentiableOn_id.sub (differentiableOn_const z.1)).inv fun w hw h0 ↦ ?_)
          have hw_le : ‖w‖ ≤ R₁ := mem_closedBall_zero_iff.mp
            (Metric.closure_ball_subset_closedBall hw)
          simp only [Pi.sub_apply, id_eq] at h0
          rw [sub_eq_zero.mp h0] at hw_le; linarith
        rw [hdiff_inv.circleIntegral_eq_zero hR₁.le, mul_zero]
    rw [hsecond_eval]
    change limitAtInfty (bcfZeroExtend g.1) * 1 - g.1 z = _
    rw [mul_one]
    split_ifs with hlt
    · rw [← mul_sub, inv_mul_cancel_left₀ h2pi_ne]
    · rw [sub_zero, inv_mul_cancel_left₀ h2pi_ne, bcfZeroExtend_of_mem g.1 z.2]
  ext z
  by_cases hz : ‖z.1‖ ≠ R₁
  · exact hne_sphere z hz
  · push Not at hz
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hΩ z.1 z.2
    let seq : ℕ → ℂ := fun n ↦ (1 + (min (r / (2 * R₁)) (1 / (n + 1 : ℝ)) : ℝ) : ℂ) * z.1
    have hscale_pos : ∀ n : ℕ, 0 < min (r / (2 * R₁)) (1 / (n + 1 : ℝ)) := fun n ↦
      lt_min (by positivity) (by positivity)
    have hmem : ∀ n : ℕ, seq n ∈ Kᶜ := fun n ↦ by
      refine hball (Metric.mem_ball.mpr ?_)
      rw [dist_eq_norm]
      have hsub : seq n - z.1 = ((min (r / (2 * R₁)) (1 / (n + 1 : ℝ)) : ℝ) : ℂ) * z.1 := by
        dsimp only [seq]; ring
      rw [hsub, norm_mul, Complex.norm_of_nonneg (hscale_pos n).le, hz]
      calc min (r / (2 * R₁)) (1 / (n + 1 : ℝ)) * R₁
          ≤ (r / (2 * R₁)) * R₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) hR₁.le
        _ = r / 2 := by field_simp [hR₁.ne']
        _ < r := half_lt_self hr_pos
    have hnorm_ne : ∀ n : ℕ, ‖seq n‖ ≠ R₁ := fun n ↦ by
      dsimp only [seq]
      have h1 : 0 ≤ 1 + min (r / (2 * R₁)) (1 / (n + 1 : ℝ)) := by linarith [hscale_pos n]
      have hcast : (1 + (min (r / (2 * R₁)) (1 / (n + 1 : ℝ)) : ℝ) : ℂ) =
          ((1 + min (r / (2 * R₁)) (1 / (n + 1 : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, norm_mul, Complex.norm_of_nonneg h1, hz]
      exact ne_of_gt (by nlinarith [hscale_pos n, hR₁])
    have hlim_min : Tendsto (fun n : ℕ ↦ min (r / (2 * R₁)) (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ (hscale_pos n).le) (fun n ↦ min_le_right _ _) ?_
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
    have hlim_seq : Tendsto (fun n : ℕ ↦ (⟨seq n, hmem n⟩ : ↥(Kᶜ))) atTop (𝓝 z) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ ((1 : ℂ) + (min (r / (2 * R₁)) (1 / (n + 1 : ℝ)) : ℝ)) * z.1)
          atTop (𝓝 ((1 + ((0 : ℝ) : ℂ)) * z.1)) :=
        (tendsto_const_nhds.add
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_min)).mul tendsto_const_nhds
      simpa only [Complex.ofReal_zero, add_zero, one_mul] using h1
    have hlhs := lhs.1.continuous.continuousAt.tendsto.comp hlim_seq
    have hrhs := rhs.1.continuous.continuousAt.tendsto.comp hlim_seq
    exact tendsto_nhds_unique (hlhs.congr fun n ↦ hne_sphere ⟨seq n, hmem n⟩ (hnorm_ne n)) hrhs

/-- Fiber-projection theorem: any Gelfand character `φ` on $H^\infty_b(K^c)$ annihilating a
$\delta$-corona tuple $F_1, \dots, F_n$ has a unique fiber point $\zeta \in K \cap \overline{K^c}$
such that $\varphi(g) - g(w) = (\zeta - w) \varphi(Q_w g)$ for all $g \in H^\infty_b(K^c)$ and
$w \in K^c$. -/
private theorem exists_fiber_point_of_corona_character {K : Set ℂ} (hK : IsCompact K)
    {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {F : Fin n → HInftyBanachAlg Kᶜ}
    (hlow : ∀ z : ↥(Kᶜ), ∃ j : Fin n, δ ≤ ‖(F j).1 z‖)
    (φ : characterSpace ℂ (HInftyBanachAlg Kᶜ)) (hφ0 : ∀ j : Fin n, φ (F j) = 0) :
    ∃ ζ : ℂ, ζ ∈ K ∧ ζ ∈ closure Kᶜ ∧
      ∀ (g : HInftyBanachAlg Kᶜ) (w : ℂ) (hw : w ∈ Kᶜ),
        φ g - g.1 ⟨w, hw⟩ = (ζ - w) * φ (diffQuotHInfty hK.isClosed.isOpen_compl hw g) := by
  have hΩ : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have : CompleteSpace (HInftyBanachAlg Kᶜ) := (isClosed_HInftyBanachAlg hΩ).completeSpace_coe
  -- Step A: Some F j has nonzero limit at ∞, so φ ≠ ev_∞.
  have hex_inf : ∃ j : Fin n, limitAtInfty (bcfZeroExtend (F j).1) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hev_all : ∀ᶠ z in cocompact ℂ, ∀ j : Fin n, ‖bcfZeroExtend (F j).1 z‖ < δ := by
      refine Filter.eventually_all.mpr fun j ↦ ?_
      have hlim :=
        (tendsto_cocompact_limitAtInfty hK (isBoundedHolomorphicOn_bcfZeroExtend (F j))).norm
      rw [hall j, norm_zero] at hlim
      exact hlim.eventually (gt_mem_nhds hδ)
    have hboth := hev_all.and hK.compl_mem_cocompact
    obtain ⟨z, hz_lt, hzK⟩ := hboth.exists
    obtain ⟨j, hj⟩ := hlow ⟨z, hzK⟩
    have hj_lt := hz_lt j
    rw [bcfZeroExtend_of_mem _ hzK] at hj_lt
    exact hj_lt.not_ge hj
  obtain ⟨j₀, hj₀_inf⟩ := hex_inf
  -- Step B: Find w₀ ∈ Kᶜ with φ (Q_{w₀} (F j₀)) ≠ 0 via circleIntegral_diffQuotHInfty.
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hK_ball : K ⊆ ball (0 : ℂ) R₀ := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let R₁ : ℝ := R₀ + 1
  have hR₀₁ : R₀ < R₁ := lt_add_one R₀
  have hR₁ : 0 < R₁ := hR₀.trans hR₀₁
  have hsphere_sub : sphere (0 : ℂ) R₁ ⊆ Kᶜ := fun w hw hwK ↦ by
    have h1 : ‖w‖ = R₁ := mem_sphere_zero_iff_norm.mp hw
    have h2 : ‖w‖ < R₀ := mem_ball_zero_iff.mp (hK_ball hwK)
    linarith
  have hci : CircleIntegrable (fun w ↦ diffQuotHInftyAt hΩ w (F j₀)) 0 R₁ :=
    ((continuousOn_diffQuotHInftyAt hΩ (F j₀)).mono hsphere_sub).circleIntegrable hR₁.le
  have hφ_int : limitAtInfty (bcfZeroExtend (F j₀).1) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C((0 : ℂ), R₁), φ (diffQuotHInftyAt hΩ w (F j₀)) := by
    have hid := congrArg (WeakDual.CharacterSpace.toCLM φ)
      (circleIntegral_diffQuotHInfty hK hR₀ hR₀₁ hK_ball (F j₀))
    simp only [WeakDual.CharacterSpace.coe_toCLM, map_sub, map_smul, map_one, smul_eq_mul,
      mul_one, hφ0 j₀, sub_zero] at hid
    have hcomm := (WeakDual.CharacterSpace.toCLM φ).circleIntegral_comp_comm hci
    simp only [WeakDual.CharacterSpace.coe_toCLM] at hcomm
    rw [hid, ← hcomm]
  have hex_w0 : ∃ w₀ : ℂ, ∃ hw₀ : w₀ ∈ Kᶜ, φ (diffQuotHInfty hΩ hw₀ (F j₀)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero_int : (∮ w in C((0 : ℂ), R₁), φ (diffQuotHInftyAt hΩ w (F j₀))) = 0 := by
      calc (∮ w in C((0 : ℂ), R₁), φ (diffQuotHInftyAt hΩ w (F j₀)))
          = ∮ _w in C((0 : ℂ), R₁), (0 : ℂ) := by
            refine circleIntegral.integral_congr hR₁.le fun w hw ↦ ?_
            rw [diffQuotHInftyAt_of_mem hΩ (hsphere_sub hw)]
            exact hall w (hsphere_sub hw)
        _ = 0 := by simp [circleIntegral]
    rw [hzero_int, mul_zero] at hφ_int
    exact hj₀_inf hφ_int
  obtain ⟨w₀, hw₀, hq0_ne⟩ := hex_w0
  -- Step C: Define ζ and prove φ g - g(w) = (ζ - w) * φ (Q_w g) for all g and w ∈ Kᶜ.
  let ζ : ℂ := w₀ + (φ (F j₀) - (F j₀).1 ⟨w₀, hw₀⟩) / φ (diffQuotHInfty hΩ hw₀ (F j₀))
  have hcross : ∀ (w : ℂ) (hw : w ∈ Kᶜ) (g h : HInftyBanachAlg Kᶜ),
      φ (diffQuotHInfty hΩ hw g) * (φ h - h.1 ⟨w, hw⟩) =
        φ (diffQuotHInfty hΩ hw h) * (φ g - g.1 ⟨w, hw⟩) := by
    intro w hw g h
    have h1 := congrArg φ (diffQuotHInfty_mul hΩ hw g h)
    have h2 := congrArg φ (diffQuotHInfty_mul hΩ hw h g)
    rw [mul_comm h g] at h2
    simp only [map_add, map_mul, map_smul, smul_eq_mul] at h1 h2
    linear_combination h2 - h1
  have hbase : ∀ h : HInftyBanachAlg Kᶜ,
      φ h - h.1 ⟨w₀, hw₀⟩ = (ζ - w₀) * φ (diffQuotHInfty hΩ hw₀ h) := by
    intro h
    have hc := hcross w₀ hw₀ (F j₀) h
    have hζ_sub :
        ζ - w₀ = (φ (F j₀) - (F j₀).1 ⟨w₀, hw₀⟩) / φ (diffQuotHInfty hΩ hw₀ (F j₀)) := by
      dsimp only [ζ]; ring
    rw [hζ_sub]
    field_simp [hq0_ne]
    linear_combination hc
  have hmain : ∀ (g : HInftyBanachAlg Kᶜ) (w : ℂ) (hw : w ∈ Kᶜ),
      φ g - g.1 ⟨w, hw⟩ = (ζ - w) * φ (diffQuotHInfty hΩ hw g) := by
    intro g w hw
    by_cases hww0 : w = w₀
    · subst hww0; exact hbase g
    · have hdiv := congrArg φ (diffQuotHInfty_sub hΩ hw hw₀ g)
      simp only [map_sub, map_smul, smul_eq_mul] at hdiv
      have h1 := hbase g
      have h2 := hbase (diffQuotHInfty hΩ hw g)
      have hq_eval : (w - w₀) * (diffQuotHInfty hΩ hw g).1 ⟨w₀, hw₀⟩ =
          g.1 ⟨w, hw⟩ - g.1 ⟨w₀, hw₀⟩ := by
        rw [diffQuotHInfty_apply_ne hΩ hw g (Ne.symm hww0)]
        have hne : w₀ - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hww0)
        field_simp
        ring
      linear_combination h1 - (ζ - w₀) * hdiv + (w - w₀) * h2 + hq_eval
  -- Step D: ζ ∈ K (otherwise φ = ev_ζ contradicts φ(F j) = 0 and hlow).
  have hζK : ζ ∈ K := by
    by_contra hζ_compl
    obtain ⟨j, hj⟩ := hlow ⟨ζ, hζ_compl⟩
    have heq := hmain (F j) ζ hζ_compl
    rw [hφ0 j, sub_self, zero_mul, zero_sub, neg_eq_zero] at heq
    rw [heq, norm_zero] at hj
    linarith
  -- Step E: ζ ∈ closure Kᶜ (otherwise (z - ζ)⁻¹ ∈ H^∞(Kᶜ) yields a contradiction).
  have hζ_cl : ζ ∈ closure Kᶜ := by
    by_contra hnot
    obtain ⟨ρ, hρ_pos, hball_disj⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl ζ hnot
    have hne_ζ : ∀ z ∈ Kᶜ, ρ ≤ ‖z - ζ‖ := fun z hz ↦ by
      by_contra hlt
      push Not at hlt
      exact hball_disj (Metric.mem_ball.mpr (by rwa [dist_eq_norm])) (subset_closure hz)
    have hinv_hol : IsBoundedHolomorphicOn Kᶜ (fun z : ℂ ↦ (z - ζ)⁻¹) := by
      refine isBoundedHolomorphicOn_iff.mpr ⟨?_, ρ⁻¹, inv_nonneg.mpr hρ_pos.le, fun z hz ↦ ?_⟩
      · refine (differentiableOn_id.sub (differentiableOn_const ζ)).inv fun z hz h0 ↦ ?_
        simp only [Pi.sub_apply, id_eq] at h0
        have hle := hne_ζ z hz
        rw [h0, norm_zero] at hle
        linarith
      · rw [norm_inv]
        exact inv_anti₀ hρ_pos (hne_ζ z hz)
    let H : HInftyBanachAlg Kᶜ := toHInftyBanachAlg hinv_hol
    have hne_compl : Kᶜ.Nonempty :=
      ⟨(R₁ : ℂ), hsphere_sub (by rw [mem_sphere_zero_iff_norm, Complex.norm_of_nonneg hR₁.le])⟩
    obtain ⟨w, hw⟩ := hne_compl
    have hw_ne_ζ : w - ζ ≠ 0 := fun h ↦ hw (sub_eq_zero.mp h ▸ hζK)
    have hζ_ne_w : ζ - w ≠ 0 := fun h ↦ hw ((sub_eq_zero.mp h).symm ▸ hζK)
    have hQH : diffQuotHInfty hΩ hw H = (ζ - w)⁻¹ • H := by
      refine hInftyBanachAlg_ext_of_ne₂ hΩ w w fun z hzw _ ↦ ?_
      rw [diffQuotHInfty_apply_ne hΩ hw H hzw]
      change (z.1 - w)⁻¹ * ((z.1 - ζ)⁻¹ - (w - ζ)⁻¹) = (ζ - w)⁻¹ * (z.1 - ζ)⁻¹
      have h1 : z.1 - w ≠ 0 := sub_ne_zero.mpr hzw
      have h2 : z.1 - ζ ≠ 0 := fun h ↦ z.2 (sub_eq_zero.mp h ▸ hζK)
      field_simp
      ring
    have heq := hmain H w hw
    rw [hQH, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hζ_ne_w, one_mul] at heq
    have hH0 : H.1 ⟨w, hw⟩ = 0 := by linear_combination -heq
    change (w - ζ)⁻¹ = 0 at hH0
    exact inv_ne_zero hw_ne_ζ hH0
  exact ⟨ζ, hζK, hζ_cl, hmain⟩

/-- Evaluation on functions extending holomorphically across an open neighborhood of the fiber
point $\zeta \in K$. -/
private lemma character_eq_of_holomorphic_extension {K : Set ℂ} (hK : IsCompact K)
    {φ : characterSpace ℂ (HInftyBanachAlg Kᶜ)} {ζ : ℂ} (hζK : ζ ∈ K)
    (hmain : ∀ (g : HInftyBanachAlg Kᶜ) (w : ℂ) (hw : w ∈ Kᶜ),
      φ g - g.1 ⟨w, hw⟩ = (ζ - w) * φ (diffQuotHInfty hK.isClosed.isOpen_compl hw g))
    {U : Set ℂ} (hU : IsOpen U) (hζU : ζ ∈ U)
    {h : HInftyBanachAlg Kᶜ} {hExt : ℂ → ℂ}
    (hhExt_diff : DifferentiableOn ℂ hExt (U ∪ Kᶜ))
    (hhExt_eq : ∀ z ∈ Kᶜ, hExt z = bcfZeroExtend h.1 z) :
    φ h = hExt ζ := by
  have hΩ : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hq_diff : DifferentiableOn ℂ (dslope hExt ζ) (U ∪ Kᶜ) :=
    (Complex.differentiableOn_dslope ((hU.union hΩ).mem_nhds (Or.inl hζU))).mpr hhExt_diff
  obtain ⟨r', hr'_pos, hball⟩ := Metric.isOpen_iff.mp hU ζ hζU
  let r : ℝ := r' / 2
  have hr_pos : 0 < r := half_pos hr'_pos
  have hcb_sub : closedBall ζ r ⊆ U ∪ Kᶜ :=
    ((Metric.closedBall_subset_ball (half_lt_self hr'_pos)).trans hball).trans subset_union_left
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall ζ r).exists_bound_of_continuousOn
    (hq_diff.continuousOn.mono hcb_sub)
  let M : ℝ := max (max M₁ 0) ((‖h‖ + ‖hExt ζ‖) / r)
  have hM_nonneg : 0 ≤ M := le_trans (le_max_right M₁ 0) (le_max_left _ _)
  have hq_hol : IsBoundedHolomorphicOn Kᶜ (dslope hExt ζ) := by
    refine isBoundedHolomorphicOn_iff.mpr ⟨hq_diff.mono subset_union_right, M, hM_nonneg,
      fun z hz ↦ ?_⟩
    by_cases hzb : z ∈ closedBall ζ r
    · exact (hM₁ z hzb).trans ((le_max_left M₁ 0).trans (le_max_left _ _))
    · have hr_lt : r < ‖z - ζ‖ := by
        simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hzb
      have hne : z ≠ ζ := fun heq ↦ hz (heq.symm ▸ hζK)
      rw [dslope_of_ne _ hne, slope_def_field, hhExt_eq z hz, norm_div]
      have hnum : ‖bcfZeroExtend h.1 z - hExt ζ‖ ≤ ‖h‖ + ‖hExt ζ‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_bcfZeroExtend_le_norm h z) le_rfl)
      exact (div_le_div₀ (by positivity) hnum hr_pos hr_lt.le).trans (le_max_right _ _)
  let Q : HInftyBanachAlg Kᶜ := toHInftyBanachAlg hq_hol
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let w : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hw : w ∈ Kᶜ := fun hwK ↦ by
    have hlt : ‖w‖ < R := mem_ball_zero_iff.mp (hR hwK)
    have hpos : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
    rw [Complex.norm_of_nonneg hpos] at hlt
    linarith [le_max_left R 0]
  have hw_ne : w ≠ ζ := fun heq ↦ hw (heq.symm ▸ hζK)
  have hid : diffQuotHInfty hΩ hw h - Q = (w - ζ) • diffQuotHInfty hΩ hw Q := by
    refine hInftyBanachAlg_ext_of_ne₂ hΩ w w fun z hzw _ ↦ ?_
    have hz_ne : z.1 ≠ ζ := fun heq ↦ z.2 (heq.symm ▸ hζK)
    change (diffQuotHInfty hΩ hw h).1 z - Q.1 z = (w - ζ) * (diffQuotHInfty hΩ hw Q).1 z
    rw [diffQuotHInfty_apply_ne hΩ hw h hzw, diffQuotHInfty_apply_ne hΩ hw Q hzw]
    change (z.1 - w)⁻¹ * (h.1 z - h.1 ⟨w, hw⟩) - dslope hExt ζ z.1 =
      (w - ζ) * ((z.1 - w)⁻¹ * (dslope hExt ζ z.1 - dslope hExt ζ w))
    rw [dslope_of_ne _ hz_ne, dslope_of_ne _ hw_ne, slope_def_field, slope_def_field,
      hhExt_eq z.1 z.2, hhExt_eq w hw, bcfZeroExtend_of_mem h.1 z.2, bcfZeroExtend_of_mem h.1 hw]
    have h1 : z.1 - w ≠ 0 := sub_ne_zero.mpr hzw
    have h2 : z.1 - ζ ≠ 0 := sub_ne_zero.mpr hz_ne
    have h3 : w - ζ ≠ 0 := sub_ne_zero.mpr hw_ne
    field_simp
    ring
  have hφ_id := congrArg φ hid
  simp only [map_sub, map_smul, smul_eq_mul] at hφ_id
  have h1 := hmain h w hw
  have h2 := hmain Q w hw
  have hQw : (w - ζ) * Q.1 ⟨w, hw⟩ = h.1 ⟨w, hw⟩ - hExt ζ := by
    change (w - ζ) * dslope hExt ζ w = _
    rw [dslope_of_ne _ hw_ne, slope_def_field, hhExt_eq w hw, bcfZeroExtend_of_mem h.1 hw,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hw_ne)]
  linear_combination h1 + (ζ - w) * hφ_id + (ζ - w) * h2 - hQw

end FiberProjection

/-! ### 2. Vitushkin Localization Operator via the Planar Cauchy Transform and Weyl's Lemma -/

section VitushkinOperator

/-- Continuity and global boundedness of `TauCeti.cauchyTransform s` for bounded measurable data
supported inside a closed disc `closedBall c R`. -/
private lemma cauchyTransform_continuous_and_bounded {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {s : ℂ → ℂ} (hs_meas : AEStronglyMeasurable s volume)
    (hs_supp : Function.support s ⊆ closedBall c R) (hs_bound : ∀ z, ‖s z‖ ≤ M) :
    Integrable s volume ∧ Continuous (TauCeti.cauchyTransform s) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖TauCeti.cauchyTransform s w‖ ≤ C := by
  have hs_ind : (closedBall c R).indicator s = s := Set.indicator_eq_self.mpr hs_supp
  have hs_intOn : IntegrableOn s (closedBall c R) volume :=
    IntegrableOn.of_bound measure_closedBall_lt_top hs_meas.restrict M
      (Eventually.of_forall fun z ↦ hs_bound z)
  have hs_int : Integrable s volume := by
    rw [← hs_ind]
    exact (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr hs_intOn
  have hker_int : ∀ w : ℂ, Integrable (fun z : ℂ ↦ (w - z)⁻¹ • s z) volume := by
    intro w
    have hsupp_w : Function.support (fun z : ℂ ↦ (w - z)⁻¹ • s z) ⊆ closedBall c R := fun z hz ↦
      hs_supp fun h0 ↦ hz (by simp [h0])
    rw [← Set.indicator_eq_self.mpr hsupp_w,
      integrable_indicator_iff isClosed_closedBall.measurableSet]
    have hloc : IntegrableOn (fun z : ℂ ↦ (w - z)⁻¹) (closedBall c R) volume :=
      (Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact (isCompact_closedBall c R)
    refine (hloc.norm.const_mul M).mono'
      (((measurable_const.sub measurable_id).inv.aestronglyMeasurable.restrict).smul
        hs_meas.restrict) ?_
    filter_upwards with z
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hs_bound z) (norm_nonneg _)
  have hcont : Continuous (TauCeti.cauchyTransform s) := by
    rw [continuous_iff_continuousAt]
    intro w₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim_ker := TauCeti.tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall
      (l := 𝓝 w₀) (wn := fun w : ℂ ↦ w) tendsto_id c R
    have hlim_scaled : Tendsto
        (fun w : ℂ ↦ Real.pi⁻¹ * M * ∫ z in closedBall c R, ‖(z - w)⁻¹ - (z - w₀)⁻¹‖)
        (𝓝 w₀) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Real.pi⁻¹ * M)).mul hlim_ker
    refine squeeze_zero (fun w ↦ norm_nonneg _) (fun w ↦ ?_) hlim_scaled
    rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply, ← smul_sub,
      ← integral_sub (hker_int w) (hker_int w₀), norm_smul, norm_inv,
      Complex.norm_of_nonneg Real.pi_pos.le]
    have hset : (∫ z, ((w - z)⁻¹ • s z - (w₀ - z)⁻¹ • s z)) =
        ∫ z in closedBall c R, ((w - z)⁻¹ - (w₀ - z)⁻¹) • s z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun z _ ↦
          (sub_smul _ _ _).symm
      · intro z hz
        have hsz : s z = 0 := by by_contra hne; exact hz (hs_supp hne)
        simp [hsz]
    rw [hset]
    have hle_int : ‖∫ z in closedBall c R, ((w - z)⁻¹ - (w₀ - z)⁻¹) • s z‖ ≤
        ∫ z in closedBall c R, M * ‖(z - w)⁻¹ - (z - w₀)⁻¹‖ := by
      have hdom : IntegrableOn (fun z : ℂ ↦ M * ‖(z - w)⁻¹ - (z - w₀)⁻¹‖)
          (closedBall c R) volume := by
        have hinv_int : ∀ u : ℂ, IntegrableOn (fun z : ℂ ↦ (z - u)⁻¹) (closedBall c R) volume :=
          fun u ↦ ((Complex.locallyIntegrable_sub_inv u).integrableOn_isCompact
            (isCompact_closedBall c R)).neg.congr_fun
              (fun z _ ↦ by rw [Pi.neg_apply, ← inv_neg, neg_sub]) isClosed_closedBall.measurableSet
        exact ((hinv_int w).sub (hinv_int w₀)).norm.const_mul M
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom (Eventually.of_forall fun z ↦ ?_))
      dsimp only
      rw [norm_smul, mul_comm]
      have hneg_eq : ‖(w - z)⁻¹ - (w₀ - z)⁻¹‖ = ‖(z - w)⁻¹ - (z - w₀)⁻¹‖ := by
        have h : (w - z)⁻¹ - (w₀ - z)⁻¹ = -((z - w)⁻¹ - (z - w₀)⁻¹) := by
          rw [← neg_sub z w, ← neg_sub z w₀, inv_neg, inv_neg]; ring
        rw [h, norm_neg]
      rw [hneg_eq]
      exact mul_le_mul_of_nonneg_right (hs_bound z) (norm_nonneg _)
    calc Real.pi⁻¹ * ‖∫ z in closedBall c R, ((w - z)⁻¹ - (w₀ - z)⁻¹) • s z‖
        ≤ Real.pi⁻¹ * ∫ z in closedBall c R, M * ‖(z - w)⁻¹ - (z - w₀)⁻¹‖ :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr Real.pi_pos.le)
      _ = Real.pi⁻¹ * M * ∫ z in closedBall c R, ‖(z - w)⁻¹ - (z - w₀)⁻¹‖ := by
          rw [integral_const_mul, mul_assoc]
  let C : ℝ := max (6 * M * R) (Real.pi⁻¹ * (R⁻¹ * M) * volume.real (closedBall c R))
  have hC_nonneg : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨hs_int, hcont, C, hC_nonneg, fun w ↦ ?_⟩
  rw [TauCeti.cauchyTransform_apply, norm_smul, norm_inv, Complex.norm_of_nonneg Real.pi_pos.le]
  have hset_w : (∫ z, (w - z)⁻¹ • s z) = ∫ z in closedBall c R, (w - z)⁻¹ • s z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have hsz : s z = 0 := by by_contra hne; exact hz (hs_supp hne)
      simp [hsz]).symm
  rw [hset_w]
  by_cases hw : w ∈ closedBall c (2 * R)
  · have hle_int : ‖∫ z in closedBall c R, (w - z)⁻¹ • s z‖ ≤
        M * ∫ z in closedBall c R, ‖z - w‖⁻¹ := by
      have hi : IntegrableOn (fun z : ℂ ↦ ‖z - w‖⁻¹) (closedBall c R) volume := by
        simpa only [IntegrableOn, norm_inv, norm_sub_rev] using
          ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
            (isCompact_closedBall c R)).norm
      calc ‖∫ z in closedBall c R, (w - z)⁻¹ • s z‖
          ≤ ∫ z in closedBall c R, ‖(w - z)⁻¹ • s z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z in closedBall c R, M * ‖z - w‖⁻¹ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hi.const_mul M) (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            rw [norm_smul, norm_inv, norm_sub_rev, mul_comm]
            exact mul_le_mul_of_nonneg_right (hs_bound z) (inv_nonneg.mpr (norm_nonneg _))
        _ = M * ∫ z in closedBall c R, ‖z - w‖⁻¹ := integral_const_mul _ _
    have hball_le := TauCeti.integral_norm_sub_inv_closedBall_le_add hR.le hw
    calc Real.pi⁻¹ * ‖∫ z in closedBall c R, (w - z)⁻¹ • s z‖
        ≤ Real.pi⁻¹ * (M * ∫ z in closedBall c R, ‖z - w‖⁻¹) :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr Real.pi_pos.le)
      _ ≤ Real.pi⁻¹ * (M * (2 * Real.pi * (R + 2 * R))) := by gcongr
      _ = 6 * M * R := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ C := le_max_left _ _
  · have hw_gt : 2 * R < dist w c := by simpa only [Metric.mem_closedBall, not_le] using hw
    have hle_int : ‖∫ z in closedBall c R, (w - z)⁻¹ • s z‖ ≤
        (R⁻¹ * M) * volume.real (closedBall c R) := by
      have hconst_int : IntegrableOn (fun _ : ℂ ↦ R⁻¹ * M) (closedBall c R) volume :=
        integrableOn_const (hs := measure_closedBall_lt_top.ne)
      calc ‖∫ z in closedBall c R, (w - z)⁻¹ • s z‖
          ≤ ∫ z in closedBall c R, ‖(w - z)⁻¹ • s z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _z in closedBall c R, (R⁻¹ * M) := by
            refine setIntegral_mono_on ((hker_int w).integrableOn).norm hconst_int
              isClosed_closedBall.measurableSet fun z hz ↦ ?_
            have hz_le : dist z c ≤ R := Metric.mem_closedBall.mp hz
            have hwz : R ≤ ‖w - z‖ := by
              rw [← dist_eq_norm]
              linarith [dist_triangle w z c]
            rw [norm_smul, norm_inv]
            exact mul_le_mul (inv_anti₀ hR hwz) (hs_bound z) (norm_nonneg _)
              (inv_nonneg.mpr hR.le)
        _ = (R⁻¹ * M) * volume.real (closedBall c R) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc Real.pi⁻¹ * ‖∫ z in closedBall c R, (w - z)⁻¹ • s z‖
        ≤ Real.pi⁻¹ * ((R⁻¹ * M) * volume.real (closedBall c R)) :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr Real.pi_pos.le)
      _ = Real.pi⁻¹ * (R⁻¹ * M) * volume.real (closedBall c R) := by ring
      _ ≤ C := le_max_right _ _

/-- **Vitushkin localization**: given compact $K \subseteq \mathbb{C}$, a character $\varphi$ on
$H^\infty_b(K^c)$ with fiber point $\zeta \in K$, a radius $r > 0$, and $g \in H^\infty_b(K^c)$,
there exist `GTilde` in $H^\infty_b((\overline{B}(\zeta, r) \cap K)^c)$ and a residual
$h_g : \mathbb{C} \to \mathbb{C}$ continuous at $\zeta$ such that
$\varphi(\mathrm{GTilde}|_{K^c}) = \varphi(g)$ and $\mathrm{GTilde}(z) - g(z) = h_g(\zeta) - h_g(z)$
for all $z \in B(\zeta, r / 2) \cap K^c$. -/
private theorem vitushkin_localize {K : Set ℂ} (hK : IsCompact K)
    {φ : characterSpace ℂ (HInftyBanachAlg Kᶜ)} {ζ : ℂ} (hζK : ζ ∈ K)
    (hmain : ∀ (g : HInftyBanachAlg Kᶜ) (w : ℂ) (hw : w ∈ Kᶜ),
      φ g - g.1 ⟨w, hw⟩ = (ζ - w) * φ (diffQuotHInfty hK.isClosed.isOpen_compl hw g))
    {r : ℝ} (hr : 0 < r) (g : HInftyBanachAlg Kᶜ) :
    ∃ (GTilde : HInftyBanachAlg (closedBall ζ r ∩ K)ᶜ) (h_g : ℂ → ℂ),
      ContinuousAt h_g ζ ∧
      φ (restrictHInfty (Set.compl_subset_compl.mpr Set.inter_subset_right) GTilde) = φ g ∧
      ∀ (z : ℂ) (hzV : z ∈ (closedBall ζ r ∩ K)ᶜ) (hzK : z ∈ Kᶜ),
        z ∈ ball ζ (r / 2) → GTilde.1 ⟨z, hzV⟩ - g.1 ⟨z, hzK⟩ = h_g ζ - h_g z := by
  let V : Set ℂ := (closedBall ζ r ∩ K)ᶜ
  have hsub : Kᶜ ⊆ V := Set.compl_subset_compl.mpr Set.inter_subset_right
  let φb : ContDiffBump ζ := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let ψ : ℂ → ℂ := fun z ↦ (φb z : ℂ)
  have hψ_c1 : ContDiff ℝ 1 ψ := Complex.ofRealCLM.contDiff.comp (φb.contDiff (n := 1))
  let dbarψ : ℂ → ℂ := fun z ↦ TauCeti.conjWirtingerDeriv ψ z 1
  have hdbarψ_cont : Continuous dbarψ := by
    simp only [dbarψ, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
    have hd := hψ_c1.continuous_fderiv one_ne_zero
    fun_prop
  have hdbarψ_zero_in : ∀ z ∈ ball ζ (r / 2), dbarψ z = 0 := fun z hz ↦ by
    have hev : ψ =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
      simp only [ψ, φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), Complex.ofReal_one]
    dsimp only [dbarψ]
    rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero]
    rfl
  have hdbarψ_zero_out : ∀ z ∉ closedBall ζ (3 * r / 4), dbarψ z = 0 := fun z hz ↦ by
    have hev : ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with x hx
      have hx' : x ∉ closedBall ζ (3 * r / 4) := hx
      have hgt : 3 * r / 4 < dist x ζ := by simpa only [Metric.mem_closedBall, not_le] using hx'
      simp only [ψ, φb.zero_of_le_dist hgt.le, Complex.ofReal_zero]
    dsimp only [dbarψ]
    rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero]
    rfl
  obtain ⟨M_d, hM_d⟩ := (isCompact_closedBall ζ (3 * r / 4)).exists_bound_of_continuousOn
    hdbarψ_cont.continuousOn
  have hM_d_all : ∀ z : ℂ, ‖dbarψ z‖ ≤ max M_d 0 := fun z ↦ by
    by_cases hz : z ∈ closedBall ζ (3 * r / 4)
    · exact (hM_d z hz).trans (le_max_left _ _)
    · rw [hdbarψ_zero_out z hz, norm_zero]; exact le_max_right _ _
  let g₀ : ℂ → ℂ := bcfZeroExtend g.1
  let s : ℂ → ℂ := fun z ↦ g₀ z * dbarψ z
  have hg₀_meas : AEStronglyMeasurable g₀ volume := by
    have hΩ : IsOpen Kᶜ := hK.isClosed.isOpen_compl
    have hind : (Kᶜ).indicator g₀ = g₀ := Set.indicator_eq_self.mpr fun z hz ↦ by
      by_contra hnot; exact hz (bcfZeroExtend_of_notMem g.1 hnot)
    rw [← hind]
    exact (aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr
      (g.2.continuousOn.aestronglyMeasurable hΩ.measurableSet)
  have hs_meas : AEStronglyMeasurable s volume := hg₀_meas.mul hdbarψ_cont.aestronglyMeasurable
  have hs_supp : Function.support s ⊆ closedBall ζ (3 * r / 4) := fun z hz ↦ by
    by_contra hnot; exact hz (by simp [s, hdbarψ_zero_out z hnot])
  have hs_bound : ∀ z : ℂ, ‖s z‖ ≤ ‖g‖ * max M_d 0 := fun z ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_bcfZeroExtend_le_norm g z) (hM_d_all z) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨hs_int, hCT_cont, C_T, hC_T_nonneg, hCT_bound⟩ :=
    cauchyTransform_continuous_and_bounded (c := ζ) (R := 3 * r / 4) (M := ‖g‖ * max M_d 0)
      (by positivity) (by positivity) hs_meas hs_supp hs_bound
  let T_g : ℂ → ℂ := fun w ↦ ψ w * g₀ w - TauCeti.cauchyTransform s w
  let h_g : ℂ → ℂ := fun w ↦ (1 - ψ w) * g₀ w + TauCeti.cauchyTransform s w
  let g_tilde : ℂ → ℂ := fun w ↦ T_g w + TauCeti.cauchyTransform s ζ
  -- Step 1: T_g is holomorphic on U₁ = (closedBall ζ (3r/4))ᶜ.
  let U₁ : Opens ℂ := ⟨(closedBall ζ (3 * r / 4))ᶜ, isClosed_closedBall.isOpen_compl⟩
  have hTg_eq_U1 : ∀ w ∈ (U₁ : Set ℂ), T_g w = -TauCeti.cauchyTransform s w := fun w hw ↦ by
    have hw' : w ∉ closedBall ζ (3 * r / 4) := hw
    have hgt : 3 * r / 4 < dist w ζ := by simpa only [Metric.mem_closedBall, not_le] using hw'
    simp only [T_g, ψ, φb.zero_of_le_dist hgt.le, Complex.ofReal_zero, zero_mul, zero_sub]
  have hTg_diff_U1 : DifferentiableOn ℂ T_g U₁ := by
    have hweak := (TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform hs_int U₁).neg
    have hae_u : (-TauCeti.cauchyTransform s) =ᵐ[volume.restrict U₁] T_g := by
      rw [Filter.EventuallyEq, ae_restrict_iff' U₁.isOpen.measurableSet]
      exact Eventually.of_forall fun w hw ↦ (hTg_eq_U1 w hw).symm
    have hae_d : (-s) =ᵐ[volume.restrict U₁] (0 : ℂ → ℂ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' U₁.isOpen.measurableSet]
      exact Eventually.of_forall fun w hw ↦ by simp [s, hdbarψ_zero_out w hw]
    exact ((hweak.congr_ae hae_u).congr_ae_deriv hae_d).differentiableOn
      (hCT_cont.neg.continuousOn.congr fun w hw ↦ hTg_eq_U1 w hw)
  -- Step 2: T_g is holomorphic on U₂ = Kᶜ.
  let U₂ : Opens ℂ := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  have hTg_diff_U2 : DifferentiableOn ℂ T_g U₂ := by
    have hprod_c1 : ContDiffOn ℝ 1 (fun z ↦ ψ z * g₀ z) U₂ :=
      hψ_c1.contDiffOn.mul ((g.2.contDiffOn U₂.isOpen).restrict_scalars ℝ)
    have hweak_prod := TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume) hprod_c1
    have hae_d : (fun z ↦ TauCeti.conjWirtingerDeriv (fun y ↦ ψ y * g₀ y) z 1)
        =ᵐ[volume.restrict U₂] s := by
      rw [Filter.EventuallyEq, ae_restrict_iff' U₂.isOpen.measurableSet]
      refine Eventually.of_forall fun z hz ↦ ?_
      have hg_diff_z : DifferentiableAt ℂ g₀ z := g.2.differentiableAt (U₂.isOpen.mem_nhds hz)
      have hψ_diff_z : DifferentiableAt ℝ ψ z := hψ_c1.differentiable one_ne_zero z
      rw [TauCeti.conjWirtingerDeriv_fun_mul hψ_diff_z (hg_diff_z.restrictScalars ℝ)]
      simp only [hg_diff_z.conjWirtingerDeriv_eq_zero, smul_zero, zero_add, smul_apply,
        smul_eq_mul, s, dbarψ]
    have hweak0 := (hweak_prod.congr_ae_deriv hae_d).sub
      (TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform hs_int U₂)
    rw [sub_self] at hweak0
    exact hweak0.differentiableOn
      ((hψ_c1.continuous.continuousOn.mul g.2.continuousOn).sub hCT_cont.continuousOn)
  -- Step 3: g_tilde ∈ H^∞(V).
  have hgtilde_diff : DifferentiableOn ℂ g_tilde V := by
    refine DifferentiableOn.add (fun w hw ↦ ?_) (differentiableOn_const _)
    by_cases hwK : w ∈ Kᶜ
    · exact (hTg_diff_U2.differentiableAt (U₂.isOpen.mem_nhds hwK)).differentiableWithinAt
    · have hw_out : w ∉ closedBall ζ r := fun hcb ↦ hw ⟨hcb, Set.notMem_compl_iff.mp hwK⟩
      have hw_U1 : w ∈ (U₁ : Set ℂ) := fun hcb34 ↦
        hw_out (Metric.closedBall_subset_closedBall (by linarith) hcb34)
      exact (hTg_diff_U1.differentiableAt (U₁.isOpen.mem_nhds hw_U1)).differentiableWithinAt
  have hgtilde_hol : IsBoundedHolomorphicOn V g_tilde := by
    obtain ⟨M_ψ, hM_ψ⟩ := (isCompact_closedBall ζ (3 * r / 4)).exists_bound_of_continuousOn
      hψ_c1.continuous.continuousOn
    have hψ_le : ∀ w : ℂ, ‖ψ w‖ ≤ max M_ψ 0 := fun w ↦ by
      by_cases hw : w ∈ closedBall ζ (3 * r / 4)
      · exact (hM_ψ w hw).trans (le_max_left _ _)
      · have hgt : 3 * r / 4 < dist w ζ := by simpa only [Metric.mem_closedBall, not_le] using hw
        simp only [ψ, φb.zero_of_le_dist hgt.le, Complex.ofReal_zero, norm_zero]
        exact le_max_right _ _
    let B_g : ℝ := max M_ψ 0 * ‖g‖ + C_T + C_T
    refine isBoundedHolomorphicOn_iff.mpr ⟨hgtilde_diff, B_g, by positivity, fun w _ ↦ ?_⟩
    calc ‖g_tilde w‖
        ≤ ‖T_g w‖ + ‖TauCeti.cauchyTransform s ζ‖ := norm_add_le _ _
      _ ≤ (‖ψ w * g₀ w‖ + ‖TauCeti.cauchyTransform s w‖) + ‖TauCeti.cauchyTransform s ζ‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖ψ w‖ * ‖g₀ w‖ + ‖TauCeti.cauchyTransform s w‖ + ‖TauCeti.cauchyTransform s ζ‖ := by
          rw [norm_mul]
      _ ≤ max M_ψ 0 * ‖g‖ + C_T + C_T :=
          add_le_add (add_le_add
            (mul_le_mul (hψ_le w) (norm_bcfZeroExtend_le_norm g w) (norm_nonneg _)
              (le_max_right _ _)) (hCT_bound w)) (hCT_bound ζ)
  let GTilde : HInftyBanachAlg V := toHInftyBanachAlg hgtilde_hol
  -- Step 4: h_g is holomorphic on U₃ = ball ζ (r/2) and on Kᶜ.
  let U₃ : Opens ℂ := ⟨ball ζ (r / 2), isOpen_ball⟩
  have hhg_eq_U3 : ∀ w ∈ (U₃ : Set ℂ), h_g w = TauCeti.cauchyTransform s w := fun w hw ↦ by
    simp only [h_g, ψ, φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hw),
      Complex.ofReal_one, sub_self, zero_mul, zero_add]
  have hhg_diff_U3 : DifferentiableOn ℂ h_g U₃ := by
    have hweak := TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform hs_int U₃
    have hae_u : TauCeti.cauchyTransform s =ᵐ[volume.restrict U₃] h_g := by
      rw [Filter.EventuallyEq, ae_restrict_iff' U₃.isOpen.measurableSet]
      exact Eventually.of_forall fun w hw ↦ (hhg_eq_U3 w hw).symm
    have hae_d : s =ᵐ[volume.restrict U₃] (0 : ℂ → ℂ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' U₃.isOpen.measurableSet]
      exact Eventually.of_forall fun w hw ↦ by simp [s, hdbarψ_zero_in w hw]
    exact ((hweak.congr_ae hae_u).congr_ae_deriv hae_d).differentiableOn
      (hCT_cont.continuousOn.congr fun w hw ↦ hhg_eq_U3 w hw)
  have hhg_diff_union : DifferentiableOn ℂ h_g (ball ζ (r / 2) ∪ Kᶜ) := fun w hw ↦ by
    rcases hw with hw3 | hw2
    · exact (hhg_diff_U3.differentiableAt (isOpen_ball.mem_nhds hw3)).differentiableWithinAt
    · have heq_hg : h_g = fun x ↦ g₀ x - T_g x := funext fun x ↦ by dsimp only [h_g, T_g]; ring
      rw [heq_hg]
      exact ((g.2.sub hTg_diff_U2).differentiableAt (U₂.isOpen.mem_nhds hw2)).differentiableWithinAt
  have hhg_ζ : h_g ζ = TauCeti.cauchyTransform s ζ :=
    hhg_eq_U3 ζ (Metric.mem_ball_self (half_pos hr))
  have hφ_eq : φ (restrictHInfty hsub GTilde) = φ g := by
    have hdiff_ext : DifferentiableOn ℂ (fun w ↦ h_g w - h_g ζ) (ball ζ (r / 2) ∪ Kᶜ) :=
      hhg_diff_union.sub (differentiableOn_const _)
    have heq_ext : ∀ z ∈ Kᶜ, h_g z - h_g ζ = bcfZeroExtend (g - restrictHInfty hsub GTilde).1 z :=
      fun z hz ↦ by
        rw [bcfZeroExtend_of_mem _ hz]
        change h_g z - h_g ζ = g.1 ⟨z, hz⟩ - g_tilde z
        rw [hhg_ζ, ← bcfZeroExtend_of_mem g.1 hz]
        dsimp only [h_g, g_tilde, T_g, g₀]; ring
    have hφ_sub := character_eq_of_holomorphic_extension hK hζK hmain isOpen_ball
      (Metric.mem_ball_self (half_pos hr)) (h := g - restrictHInfty hsub GTilde) hdiff_ext heq_ext
    rw [map_sub, sub_self, sub_eq_zero] at hφ_sub
    exact hφ_sub.symm
  refine ⟨GTilde, h_g, (hhg_diff_U3.differentiableAt
    (isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr)))).continuousAt, hφ_eq, ?_⟩
  intro z hzV hzK _
  change g_tilde z - g.1 ⟨z, hzK⟩ = h_g ζ - h_g z
  rw [hhg_ζ, ← bcfZeroExtend_of_mem g.1 hzK]
  dsimp only [g_tilde, T_g, h_g, g₀]
  ring

end VitushkinOperator

/-! ### 3. Proof of Gamelin's Corona Localization Theorem -/

public section

/-- Pure-proof under standard Lean axioms of **Gamelin's corona localization theorem** (Gamelin
1970, *Pacific J. Math.*
34, 73–81): if $K \subseteq \mathbb{C}$ is compact and locally corona solvable at every point
$\zeta \in K$, then every $\delta$-corona $n$-tuple on $K^c$ admits a global corona Bézout
solution. -/
theorem gamelin_corona_localization_proof {K : Set ℂ} (hK : IsCompact K)
    (hloc : ∀ ζ ∈ K, IsLocallyCoronaSolvableAt K ζ) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ} (hf : IsCoronaTupleOn Kᶜ δ f) :
    ∃ C : ℝ, HasCoronaBezoutSolutionOn Kᶜ C f := by
  have hΩ : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have : CompleteSpace (HInftyBanachAlg Kᶜ) := (isClosed_HInftyBanachAlg hΩ).completeSpace_coe
  rcases isCoronaTupleOn_iff.mp hf with ⟨_, _, hf_hol, _, hf_low⟩
  let F : Fin n → HInftyBanachAlg Kᶜ := fun j ↦ toHInftyBanachAlg (hf_hol j)
  -- Step 1: If Ideal.span (Set.range F) = ⊤, extract a bounded Bézout solution directly.
  by_cases htop : Ideal.span (Set.range F) = ⊤
  · rw [Ideal.eq_top_iff_one, Finsupp.mem_span_range_iff_exists_finsupp] at htop
    rcases htop with ⟨c, hc⟩
    let C : ℝ := ∑ j : Fin n, ‖c j‖
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    refine ⟨C, hasCoronaBezoutSolutionOn_iff.mpr
      ⟨hC_nonneg, fun j ↦ bcfZeroExtend (c j).1,
        fun j ↦ isBoundedHolomorphicOn_bcfZeroExtend (c j),
        fun j z _ ↦ (norm_bcfZeroExtend_le_norm (c j) z).trans
          (Finset.single_le_sum (fun k _ ↦ norm_nonneg (c k)) (Finset.mem_univ j)),
        fun z hz ↦ ?_⟩⟩
    have hsum : ∑ j : Fin n, F j * c j = 1 := by
      rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hev := congrArg (evalCharacter ⟨z, hz⟩) hsum
    simp only [map_sum, map_mul, map_one, evalCharacter_apply, F,
      coe_toHInftyBanachAlg_apply] at hev
    simpa only [bcfZeroExtend_of_mem _ hz] using hev
  -- Step 2: Otherwise obtain a Gelfand character φ annihilating F, and its fiber point ζ.
  · exfalso
    obtain ⟨M_id, hM_max, hsub_id⟩ := (Ideal.span (Set.range F)).exists_le_maximal htop
    let φ : characterSpace ℂ (HInftyBanachAlg Kᶜ) := M_id.toCharacterSpace
    have hφ0 : ∀ j : Fin n, φ (F j) = 0 := fun j ↦
      M_id.toCharacterSpace_apply_eq_zero_of_mem (hsub_id (Ideal.subset_span ⟨j, rfl⟩))
    have hlow_F : ∀ z : ↥(Kᶜ), ∃ j : Fin n, δ ≤ ‖(F j).1 z‖ := fun z ↦ hf_low z.1 z.2
    obtain ⟨ζ, hζK, hζ_cl, hmain⟩ :=
      exists_fiber_point_of_corona_character hK hδ hlow_F φ hφ0
    -- Step 3: Localize F onto V := (closedBall ζ r ∩ K)ᶜ via Vitushkin's operator.
    obtain ⟨r, hr_pos, hsol_V⟩ := isLocallyCoronaSolvableAt_iff.mp (hloc ζ hζK)
    let V : Set ℂ := (closedBall ζ r ∩ K)ᶜ
    have hK0 : IsCompact (closedBall ζ r ∩ K) :=
      (isCompact_closedBall ζ r).inter_right hK.isClosed
    have hV_open : IsOpen V := hK0.isClosed.isOpen_compl
    have : CompleteSpace (HInftyBanachAlg V) := (isClosed_HInftyBanachAlg hV_open).completeSpace_coe
    have hsub : Kᶜ ⊆ V := Set.compl_subset_compl.mpr Set.inter_subset_right
    have hdense : DenseRange (evalCharacter (Ω := V)) := by
      rw [denseRange_eval_iff_corona_bezout]
      intro m hm g_alg ε hε hlow_V
      obtain ⟨g_fn, hg_hol, hg_sum⟩ := exists_bezout_of_forall_isCoronaTupleOn hm hε
        (fun j ↦ isBoundedHolomorphicOn_bcfZeroExtend (g_alg j))
        (fun z hz ↦ by
          obtain ⟨j, hj⟩ := hlow_V ⟨z, hz⟩
          exact ⟨j, by rwa [bcfZeroExtend_of_mem _ hz]⟩)
        (hsol_V m hm)
      refine ⟨fun j ↦ toHInftyBanachAlg (hg_hol j), ?_⟩
      ext z
      change evalCharacter z (∑ j : Fin m, g_alg j * toHInftyBanachAlg (hg_hol j)) =
        evalCharacter z 1
      simp only [map_sum, map_mul, map_one, evalCharacter_apply, coe_toHInftyBanachAlg_apply]
      simpa only [bcfZeroExtend_of_mem _ z.2] using hg_sum z.1 z.2
    choose FTilde h_res h_cont hφ_FTilde hdiff_FTilde using
      fun j : Fin n ↦ vitushkin_localize hK hζK hmain hr_pos (F j)
    let Φ : characterSpace ℂ (HInftyBanachAlg V) := pullCharacter hsub φ
    have hΦ0 : ∀ j : Fin n, Φ (FTilde j) = 0 := fun j ↦ by
      rw [pullCharacter_apply, hφ_FTilde j, hφ0 j]
    -- Step 4: Find ρ ∈ (0, r/2) on which max_j ‖FTilde j‖ ≥ δ/2 on ball ζ ρ ∩ V.
    have hρ_each : ∀ j : Fin n, ∃ ρj : ℝ, 0 < ρj ∧
        ∀ z ∈ ball ζ ρj, ‖h_res j ζ - h_res j z‖ < δ / 2 := fun j ↦ by
      obtain ⟨ρj, hρj_pos, hρj⟩ := Metric.continuousAt_iff.mp (h_cont j) (δ / 2) (half_pos hδ)
      refine ⟨ρj, hρj_pos, fun z hz ↦ ?_⟩
      have h1 := hρj (Metric.mem_ball.mp hz)
      rwa [dist_eq_norm, norm_sub_rev] at h1
    choose ρj hρj_pos hρj_bd using hρ_each
    let j_wit : Fin n := ⟨0, hn⟩
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ ρj ⟨j_wit, Finset.mem_univ _⟩
    let ρ : ℝ := min (r / 2) (ρj j_min)
    have hρ_pos : 0 < ρ := lt_min (half_pos hr_pos) (hρj_pos j_min)
    have hlow_ball : ∀ z : V, z.1 ∈ ball ζ ρ → ∃ j : Fin n, δ / 2 ≤ ‖(FTilde j).1 z‖ := by
      intro z hz_ball
      have hz_r2 : z.1 ∈ ball ζ (r / 2) := Metric.ball_subset_ball (min_le_left _ _) hz_ball
      have hzK : z.1 ∈ Kᶜ := fun hzK_in ↦
        z.2 ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz_r2), hzK_in⟩
      obtain ⟨j, hj⟩ := hlow_F ⟨z.1, hzK⟩
      refine ⟨j, ?_⟩
      have hsub_eq := hdiff_FTilde j z.1 z.2 hzK hz_r2
      have hball_j : z.1 ∈ ball ζ (ρj j) :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (hj_min j (Finset.mem_univ j))) hz_ball
      have hlt := hρj_bd j z.1 hball_j
      have htri :
          ‖(F j).1 ⟨z.1, hzK⟩‖ ≤ ‖(FTilde j).1 z‖ + ‖(FTilde j).1 z - (F j).1 ⟨z.1, hzK⟩‖ := by
        simpa only [norm_sub_rev] using
          norm_le_norm_add_norm_sub' ((F j).1 ⟨z.1, hzK⟩) ((FTilde j).1 z)
      rw [hsub_eq] at htri
      linarith
    -- Step 5: Pick one point w ∈ ball ζ η ∩ Kᶜ, form q_V = Q_w^V (FTilde j₀), contradict density.
    let M_norm : ℝ := 1 + ∑ j : Fin n, ‖FTilde j‖
    have hM_pos : 0 < M_norm :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
    let η : ℝ := min (ρ / 4) (δ * ρ / (16 * M_norm))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨w, hwK, hw_ball⟩ := Metric.mem_closure_iff.mp hζ_cl η hη_pos
    have hw_dist : ‖w - ζ‖ < η := by rwa [dist_comm, dist_eq_norm] at hw_ball
    have hw_ne_ζ : w ≠ ζ := fun heq ↦ hwK (heq.symm ▸ hζK)
    have hw_pos : 0 < ‖ζ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw_ne_ζ))
    have hw_rho : w ∈ ball ζ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hw_dist.trans_le ((min_le_left _ _).trans (by linarith))
    obtain ⟨j₀, hj₀_ge⟩ := hlow_ball ⟨w, hsub hwK⟩ hw_rho
    let q_V : HInftyBanachAlg V := diffQuotHInfty hV_open (hsub hwK) (FTilde j₀)
    have hΦ_qV : -((FTilde j₀).1 ⟨w, hsub hwK⟩) = (ζ - w) * Φ q_V := by
      have hm := hmain (restrictHInfty hsub (FTilde j₀)) w hwK
      rw [← pullCharacter_apply, hΦ0 j₀, zero_sub, restrictHInfty_apply,
        ← restrictHInfty_diffQuotHInfty hsub hΩ hV_open hwK (FTilde j₀),
        ← pullCharacter_apply] at hm
      exact hm
    let L : ℝ := 4 * ‖FTilde j₀‖ / ρ
    have hL_lt : L < ‖Φ q_V‖ := by
      have hnorm_eq : ‖(FTilde j₀).1 ⟨w, hsub hwK⟩‖ = ‖ζ - w‖ * ‖Φ q_V‖ := by
        have h := congrArg norm hΦ_qV
        rwa [norm_neg, norm_mul] at h
      have hFTilde_le : ‖FTilde j₀‖ < M_norm := by
        have hle : ‖FTilde j₀‖ ≤ ∑ j : Fin n, ‖FTilde j‖ :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (FTilde j)) (Finset.mem_univ j₀)
        dsimp only [M_norm]; linarith
      have hζw_lt : ‖ζ - w‖ < δ * ρ / (16 * M_norm) := by
        rw [norm_sub_rev]; exact hw_dist.trans_le (min_le_right _ _)
      have h1 : 8 * M_norm / ρ < ‖Φ q_V‖ := by
        rw [div_lt_iff₀ hρ_pos]
        have h2 : (8 * M_norm / ρ) * ‖ζ - w‖ < δ / 2 := by
          calc (8 * M_norm / ρ) * ‖ζ - w‖
              < (8 * M_norm / ρ) * (δ * ρ / (16 * M_norm)) :=
                mul_lt_mul_of_pos_left hζw_lt (by positivity)
            _ = δ / 2 := by field_simp [hρ_pos.ne', hM_pos.ne']; ring
        have h3 : 8 * M_norm * ‖ζ - w‖ < (‖ζ - w‖ * ‖Φ q_V‖) * ρ := by
          have h4 : (8 * M_norm / ρ) * ‖ζ - w‖ < ‖ζ - w‖ * ‖Φ q_V‖ := by linarith
          rw [div_mul_eq_mul_div, div_lt_iff₀ hρ_pos] at h4
          exact h4
        nlinarith
      exact (div_lt_div_of_pos_right (by linarith) hρ_pos).trans h1
    let U_open : Set (characterSpace ℂ (HInftyBanachAlg V)) :=
      {ψ : characterSpace ℂ (HInftyBanachAlg V) |
        (∀ j : Fin n, ‖ψ (FTilde j)‖ < δ / 2) ∧ L < ‖ψ q_V‖}
    have hU_open : IsOpen U_open := by
      have hsub_val : Continuous (Subtype.val : characterSpace ℂ (HInftyBanachAlg V) →
          WeakDual ℂ (HInftyBanachAlg V)) := continuous_subtype_val
      have h1 : IsOpen {ψ : characterSpace ℂ (HInftyBanachAlg V) |
          ∀ j : Fin n, ‖ψ (FTilde j)‖ < δ / 2} := by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun j ↦
          isOpen_lt (continuous_norm.comp ((WeakDual.eval_continuous (FTilde j)).comp hsub_val))
            continuous_const
      have h2 : IsOpen {ψ : characterSpace ℂ (HInftyBanachAlg V) | L < ‖ψ q_V‖} :=
        isOpen_lt continuous_const
          (continuous_norm.comp ((WeakDual.eval_continuous q_V).comp hsub_val))
      exact h1.inter h2
    have hΦ_mem : Φ ∈ U_open :=
      ⟨fun j ↦ by rw [hΦ0 j, norm_zero]; exact half_pos hδ, hL_lt⟩
    obtain ⟨z, hz_mem⟩ := hdense.mem_nhds (hU_open.mem_nhds hΦ_mem)
    have hz_not_ball : z.1 ∉ ball ζ ρ := fun hz_in ↦ by
      obtain ⟨j, hj⟩ := hlow_ball z hz_in
      exact (hz_mem.1 j).not_ge hj
    have hz_ge : ρ ≤ ‖z.1 - ζ‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hz_not_ball
    have hw_lt_rho4 : ‖w - ζ‖ < ρ / 4 := hw_dist.trans_le (min_le_left _ _)
    have hzw_gt : ρ / 2 < ‖z.1 - w‖ := by
      have htri : ‖z.1 - ζ‖ ≤ ‖z.1 - w‖ + ‖w - ζ‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z.1 - w) (w - ζ)
      linarith
    have hzw_ne : z.1 ≠ w := fun heq ↦ by rw [heq, sub_self, norm_zero] at hzw_gt; linarith
    have hqV_le : ‖q_V.1 z‖ ≤ L := by
      change ‖(diffQuotHInfty hV_open (hsub hwK) (FTilde j₀)).1 z‖ ≤ L
      rw [diffQuotHInfty_apply_ne hV_open (hsub hwK) (FTilde j₀) hzw_ne, norm_mul, norm_inv,
        ← div_eq_inv_mul]
      have hnum : ‖(FTilde j₀).1 z - (FTilde j₀).1 ⟨w, hsub hwK⟩‖ ≤ 2 * ‖FTilde j₀‖ := by
        calc ‖(FTilde j₀).1 z - (FTilde j₀).1 ⟨w, hsub hwK⟩‖
            ≤ ‖(FTilde j₀).1 z‖ + ‖(FTilde j₀).1 ⟨w, hsub hwK⟩‖ := norm_sub_le _ _
          _ ≤ ‖FTilde j₀‖ + ‖FTilde j₀‖ := add_le_add
              (BoundedContinuousFunction.norm_coe_le_norm (FTilde j₀).1 z)
              (BoundedContinuousFunction.norm_coe_le_norm (FTilde j₀).1 ⟨w, hsub hwK⟩)
          _ = 2 * ‖FTilde j₀‖ := by ring
      calc ‖(FTilde j₀).1 z - (FTilde j₀).1 ⟨w, hsub hwK⟩‖ / ‖z.1 - w‖
          ≤ (2 * ‖FTilde j₀‖) / (ρ / 2) :=
            div_le_div₀ (by positivity) hnum (half_pos hρ_pos) hzw_gt.le
        _ = L := by dsimp only [L]; ring
    exact hz_mem.2.not_ge hqV_le

end

end Complex
