module

public import PaperLib.Analysis.RotationalWaterWaves.SolitaryProfile
import PaperLib.Analysis.RotationalWaterWaves.PositiveElevation
import PaperLib.Analysis.RotationalWaterWaves.SerrinCorner
import PaperLib.Analysis.RotationalWaterWaves.StripElliptic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Infinite-Strip Moving-Plane Symmetry and Crest Monotonicity

This module completes the pure-proof under standard Lean axioms of **Hur's infinite-strip
moving-plane symmetry and
positive-elevation theorem** (`WaterWave.hur_moving_plane_symmetry_proof`; V. M. Hur,
*Math. Res. Lett.* 15 (2008), 491–509, extending W. Craig and P. Sternberg, *Comm. Partial
Differential Equations* 13 (1988), 603–633) for classical supercritical Dubreil–Jacotin height
solutions $h \in C^{2,\gamma}(\overline{S})$ approaching a supercritical laminar profile
$H(\cdot; s)$ uniformly in $C^1(\overline{S})$ as $|q| \to \infty$.

## Proof architecture

1. `strict_pos_and_derivs_of_reflected_nonneg`: combines the half-strip strong minimum principle,
   Hopf boundary-point lemmas along $p = 1$, $p = 0$, and $q = \lambda$, the oblique Bernoulli
   difference identity, and Serrin's top- and bottom-corner lemmas to upgrade any non-identically
   zero nonnegative reflected difference $v^\lambda(q, p) = h(2\lambda - q, p) - h(q, p)$ on
   $[\lambda, \infty) \times [0, 1]$ to strict positivity on $(\lambda, \infty) \times (0, 1]$,
   strict bottom normal derivative on $(\lambda, \infty) \times \{0\}$, strict negativity of
   $h_q(\lambda, p)$ on $(0, 1]$, and strict negativity of $h_{qp}(\lambda, 0)$.
2. `exists_wall_slide_delta` and `exists_middle_slide_delta`: quantitative compactness and
   mean-value-theorem continuation lemmas showing that if $v^{\lambda_0} \not\equiv 0$ at the
   infimal admissible reflection plane $\lambda_0 = \inf E$, then $v^\lambda \ge 0$ persists on a
   wall neighborhood $[\lambda, \lambda_0 + \delta_1] \times [0, 1]$ and a compact middle block
   $[\lambda_0 + \delta_1, Q_1] \times [0, 1]$ for all
   $\lambda \in [\lambda_0 - \delta_2, \lambda_0]$.
3. `hur_moving_plane_symmetry_proof`: combines strict positive elevation, the uniform tail
   comparison principle `exists_tail_comparison_threshold`, and the continuation lemmas to prove
   reflection symmetry $h(2\lambda_0 - q, p) = h(q, p)$ across $\lambda_0 = \inf E$, and rules out
   any second symmetry plane $\lambda > \lambda_0$ by periodicity against the asymptotic limit at
   infinity to establish strict crest monotonicity $h_q(q, p) < 0$ for all $q > \lambda_0$ and
   $p \in (0, 1]$.

## Main declarations

- `WaterWave.hur_moving_plane_symmetry_proof`: complete proof under standard Lean axioms of
  `WaterWave.hur_moving_plane_symmetry`.
-/

@[expose] public section

namespace WaterWave

open Filter Set
open scoped Topology

section MovingPlane

/-- Upgrading a nonnegative, non-identically zero reflected difference
$v^\lambda(q, p) = h(2\lambda - q, p) - h(q, p)$ on $[\lambda, \infty) \times [0, 1]$ via the
strong minimum principle, Hopf lemmas, and Serrin corner lemmas. -/
private lemma strict_pos_and_derivs_of_reflected_nonneg {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (lam : ℝ)
    (hle : ∀ q ≥ lam, ∀ p ∈ Icc (0 : ℝ) 1, h q p ≤ h (2 * lam - q) p)
    (hstrict : ∃ q > lam, ∃ p ∈ Icc (0 : ℝ) 1, h q p < h (2 * lam - q) p) :
    (∀ q > lam, ∀ p ∈ Ioc (0 : ℝ) 1, h q p < h (2 * lam - q) p) ∧
      (∀ q > lam, stripDerivP h q 0 < stripDerivP h (2 * lam - q) 0) ∧
      (∀ p ∈ Ioc (0 : ℝ) 1, stripDerivQ h lam p < 0) ∧
      stripDerivQP h lam 0 < 0 := by
  let u₁ : ℝ → ℝ → ℝ := horizShift (-2 * lam) (horizReflect h)
  have hu₁ : IsDubreilJacotinHeightSolution γ ω r u₁ :=
    (hh.horizReflect).horizShift (-2 * lam)
  have hu₁_eq : ∀ q p, u₁ q p = h (2 * lam - q) p := fun q p ↦ by
    simp [u₁, horizShift_apply, horizReflect_apply]; ring_nf
  have hu₁_dQ : ∀ q p, stripDerivQ u₁ q p = -stripDerivQ h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivQ_horizShift, stripDerivQ_horizReflect]; ring_nf
  have hu₁_dP : ∀ q p, stripDerivP u₁ q p = stripDerivP h (2 * lam - q) p := fun q p ↦ by
    simp only [u₁, stripDerivP_horizShift, stripDerivP_horizReflect]; ring_nf
  -- Step 1: strict positivity in the open right half-strip `(lam, ∞) × (0, 1)`.
  have hpos_open : ∀ q > lam, ∀ p ∈ Ioo (0 : ℝ) 1, h q p < h (2 * lam - q) p := by
    intro q hq p hp
    refine lt_of_le_of_ne (hle q hq.le p (Ioo_subset_Icc_self hp)) fun heq ↦ ?_
    have hall := djDiff_strong_min_halfStrip hω hu₁ hh lam
      (fun q' hq' p' hp' ↦ by rw [hu₁_eq]; exact hle q' hq'.le p' (Ioo_subset_Icc_self hp'))
      hq hp (by rw [hu₁_eq, heq])
    obtain ⟨qs, hqs, ps, hps, hlt_s⟩ := hstrict
    have := hall qs hqs.le ps hps
    rw [hu₁_eq] at this
    linarith
  -- Step 2: strict positivity on the top boundary `(lam, ∞) × {1}`.
  have hpos_Ioc : ∀ q > lam, ∀ p ∈ Ioc (0 : ℝ) 1, h q p < h (2 * lam - q) p := by
    intro q hq p hp
    rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
    · have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      refine lt_of_le_of_ne (hle q hq.le 1 hp1) fun heq ↦ ?_
      have heq_u : u₁ q 1 = h q 1 := by rw [hu₁_eq, heq]
      -- Minimum of `q' ↦ u₁ q' 1 - h q' 1` at `q` forces vanishing `q`-derivative.
      have hloc : IsLocalMin (fun q' ↦ u₁ q' 1 - h q' 1) q := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds hq) fun q' hq' ↦ ?_
        have hq'le : h q' 1 ≤ u₁ q' 1 := by rw [hu₁_eq]; exact hle q' hq'.le 1 hp1
        change u₁ q 1 - h q 1 ≤ u₁ q' 1 - h q' 1
        linarith
      have hw_c1 : ContDiffOn ℝ 1 (Function.uncurry fun q' p' ↦ u₁ q' p' - h q' p')
          closedUnitStrip :=
        (hu₁.memStripC2Holder.contDiffOn.sub hh.memStripC2Holder.contDiffOn).of_le one_le_two
      have hdq := hasDerivAt_stripDerivQ_of_contDiffOn_one hw_c1 (q := q) hp1
      rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hw_c1 hp1,
        (stripDeriv_sub hu₁.memStripC2Holder.contDiffOn
          hh.memStripC2Holder.contDiffOn hp1).1] at hdq
      have hq_zero : stripDerivQ u₁ q 1 - stripDerivQ h q 1 = 0 := hloc.hasDerivAt_eq_zero hdq
      -- The top Bernoulli difference identity then forces `u₁_p(q, 1) = h_p(q, 1)`.
      have hbern := top_bernoulli_sub_eq hu₁ hh q
      rw [heq_u, sub_self, zero_add, hq_zero, mul_zero, zero_sub, neg_eq_zero] at hbern
      have hcoef_pos : 0 < (1 + (stripDerivQ h q 1) ^ 2) *
          (stripDerivP u₁ q 1 + stripDerivP h q 1) /
          (2 * (stripDerivP u₁ q 1) ^ 2 * (stripDerivP h q 1) ^ 2) := by
        have h1 := hu₁.stripDerivP_pos (q := q) hp1
        have h2 := hh.stripDerivP_pos (q := q) hp1
        positivity
      have hp_zero : stripDerivP u₁ q 1 - stripDerivP h q 1 = 0 :=
        (mul_eq_zero.mp hbern).resolve_left hcoef_pos.ne'
      -- Contradiction with Hopf's lemma at `(q, 1)`.
      have hhopf := djDiff_hopf_top hω hu₁ hh hq (lt_add_one q)
        (fun q' hq' p' hp' ↦ by rw [hu₁_eq]; exact hpos_open q' hq'.1 p' hp') heq_u
      linarith
    · exact hpos_open q hq p ⟨hp.1, hp_lt⟩
  -- Step 3: strict bottom normal derivative by Hopf's lemma at `p = 0`.
  have hbot : ∀ q > lam, stripDerivP h q 0 < stripDerivP h (2 * lam - q) 0 := by
    intro q hq
    have hhopf := djDiff_hopf_bot hω hu₁ hh hq (lt_add_one q)
      (fun q' hq' p' hp' ↦ by rw [hu₁_eq]; exact hpos_open q' hq'.1 p' hp')
      (by rw [hu₁_eq, hh.bot_zero, hh.bot_zero])
    rwa [hu₁_dP] at hhopf
  -- Step 4: strict wall slope on `(0, 1)` by Hopf's lemma at `q = lam`.
  have hwall_open : ∀ p ∈ Ioo (0 : ℝ) 1, stripDerivQ h lam p < 0 := by
    intro p hp
    have hhopf := djDiff_hopf_left hω hu₁ hh hp
      (fun q' hq' p' hp' ↦ by rw [hu₁_eq]; exact hpos_open q' hq' p' hp')
      (by rw [hu₁_eq, show 2 * lam - lam = lam by ring])
    rw [hu₁_dQ, show 2 * lam - lam = lam by ring] at hhopf
    linarith
  -- Step 5: top and bottom corners by Serrin's corner lemmas.
  have hwall_top : stripDerivQ h lam 1 < 0 :=
    djDiff_serrin_top_corner hω hh lam
      (fun q hq p hp ↦ sub_pos.mpr (hpos_Ioc q hq p hp)) hwall_open
  have hwall_Ioc : ∀ p ∈ Ioc (0 : ℝ) 1, stripDerivQ h lam p < 0 := fun p hp ↦ by
    rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
    · exact hwall_top
    · exact hwall_open p ⟨hp.1, hp_lt⟩
  have hcor : stripDerivQP h lam 0 < 0 :=
    djDiff_serrin_bot_corner hω hh lam
      (fun q hq p hp ↦ sub_pos.mpr (hpos_open q hq p hp)) hbot hwall_open
  exact ⟨hpos_Ioc, hbot, hwall_Ioc, hcor⟩

/-- Wall-neighborhood continuation (Region 1): if $h_q(\lambda_0, p) < 0$ for all $p \in (0, 1]$
and $h_{qp}(\lambda_0, 0) < 0$, then there is $\delta_1 \in (0, 1/2]$ such that
$h(q, p) \le h(2\lambda - q, p)$ whenever $\lambda \in [\lambda_0 - \delta_1, \lambda_0]$,
$q \in [\lambda, \lambda_0 + \delta_1]$, and $p \in [0, 1]$. -/
private lemma exists_wall_slide_delta {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (lam₀ : ℝ)
    (hwall : ∀ p ∈ Ioc (0 : ℝ) 1, stripDerivQ h lam₀ p < 0)
    (hcor : stripDerivQP h lam₀ 0 < 0) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧
      ∀ lam ∈ Icc (lam₀ - δ₁) lam₀, ∀ q ∈ Icc lam (lam₀ + δ₁), ∀ p ∈ Icc (0 : ℝ) 1,
        h q p ≤ h (2 * lam - q) p := by
  have hcd := hh.memStripC2Holder.contDiffOn
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hcd
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hcd
  have hQ_cont : ContinuousOn (Function.uncurry (stripDerivQ h)) closedUnitStrip :=
    continuousOn_stripDerivQ_of_contDiffOn_one (hcd.of_le one_le_two)
  have hQP_cont : ContinuousOn (Function.uncurry (stripDerivQP h)) closedUnitStrip :=
    continuousOn_stripDerivQ_of_contDiffOn_one hP1
  -- Step 1: `h_{qp} < 0` in a neighborhood of `(lam₀, 0)`.
  have hQP_at := hQP_cont (lam₀, 0) ⟨mem_univ lam₀, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨r₁', hr₁', hQP_near⟩ :=
    Metric.continuousWithinAt_iff.mp hQP_at (-stripDerivQP h lam₀ 0 / 2) (by linarith)
  set r₁ : ℝ := min (r₁' / 2) (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₁') (by norm_num)
  have hr₁_lt : r₁ < r₁' := (min_le_left _ _).trans_lt (half_lt_self hr₁')
  have hr₁_le1 : r₁ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hQP_neg : ∀ q ∈ Icc (lam₀ - r₁) (lam₀ + r₁), ∀ p ∈ Icc (0 : ℝ) r₁,
      stripDerivQP h q p < 0 := by
    intro q hq p hp
    have hmem : (q, p) ∈ closedUnitStrip := ⟨mem_univ q, hp.1, hp.2.trans hr₁_le1⟩
    have hdist : dist (q, p) (lam₀, 0) < r₁' := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      exact ⟨(abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩).trans_lt hr₁_lt,
        (abs_le.mpr ⟨by linarith [hp.1], hp.2⟩).trans_lt hr₁_lt⟩
    have hd := hQP_near hmem hdist
    rw [Real.dist_eq, abs_lt] at hd
    have hd2 : stripDerivQP h q p - stripDerivQP h lam₀ 0 < -stripDerivQP h lam₀ 0 / 2 := hd.2
    linarith
  -- Step 2: integrate `h_{qp} < 0` in `p` from `p = 0` (where `h_q(q, 0) = 0`) via MVT.
  have hQ_neg_low : ∀ q ∈ Icc (lam₀ - r₁) (lam₀ + r₁), ∀ p ∈ Ioc (0 : ℝ) r₁,
      stripDerivQ h q p < 0 := by
    intro q hq p hp
    have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (hp.2.trans hr₁_le1)
    have hcont : ContinuousOn (fun p' ↦ stripDerivQ h q p') (Icc 0 p) :=
      (hQ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hp' ↦ ⟨mem_univ q, hp'⟩)).mono hsub
    have hdiff : ∀ y ∈ Ioo (0 : ℝ) p, HasDerivAt (fun p' ↦ stripDerivQ h q p')
        (stripDerivQP h q y) y := fun y hy ↦ by
      have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le (hp.2.trans hr₁_le1)⟩
      have hyI : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy1
      have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hQ1 (q := q) hyI
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hQ1 hyI, stripDerivP_apply,
        derivWithin_stripDerivQ_eq_stripDerivQP hcd hyI] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hy1.1 hy1.2)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun p' ↦ stripDerivQ h q p')
      (fun p' ↦ stripDerivQP h q p') hp.1 hcont hdiff
    rw [hh.stripDerivQ_zero q, sub_zero, sub_zero, eq_div_iff hp.1.ne'] at hmv
    have hc_neg := hQP_neg q hq c ⟨hc.1.le, hc.2.le.trans hp.2⟩
    nlinarith [hp.1]
  -- Step 3: `h_q < 0` on `[lam₀ - r₂, lam₀ + r₂] × [r₁, 1]` by compactness and uniform continuity.
  have hQ_wall_cont : ContinuousOn (fun p ↦ stripDerivQ h lam₀ p) (Icc r₁ 1) :=
    (hQ_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hp ↦ ⟨mem_univ lam₀, hp⟩)).mono (Icc_subset_Icc_left hr₁_pos.le)
  obtain ⟨pm, hpm, hpm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr₁_le1) hQ_wall_cont
  set mw : ℝ := -stripDerivQ h lam₀ pm
  have hmw : 0 < mw := by
    dsimp only [mw]
    linarith [hwall pm ⟨hr₁_pos.trans_le hpm.1, hpm.2⟩]
  have hK_sub : Icc (lam₀ - r₁) (lam₀ + r₁) ×ˢ Icc r₁ 1 ⊆ closedUnitStrip :=
    fun _ hz ↦ ⟨mem_univ _, hr₁_pos.le.trans hz.2.1, hz.2.2⟩
  obtain ⟨r₂', hr₂', hUC⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hQ_cont.mono hK_sub))
    (mw / 2) (half_pos hmw)
  set r₂ : ℝ := min r₁ (r₂' / 2)
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos (half_pos hr₂')
  have hr₂_le : r₂ ≤ r₁ := min_le_left _ _
  have hr₂_lt : r₂ < r₂' := (min_le_right _ _).trans_lt (half_lt_self hr₂')
  have hQ_neg : ∀ q ∈ Icc (lam₀ - r₂) (lam₀ + r₂), ∀ p ∈ Ioc (0 : ℝ) 1,
      stripDerivQ h q p < 0 := by
    intro q hq p hp
    rcases le_or_gt p r₁ with hp_lo | hp_hi
    · exact hQ_neg_low q ⟨by linarith [hq.1], by linarith [hq.2]⟩ p ⟨hp.1, hp_lo⟩
    · have hz1 : (q, p) ∈ Icc (lam₀ - r₁) (lam₀ + r₁) ×ˢ Icc r₁ 1 :=
        ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, hp_hi.le, hp.2⟩
      have hz2 : (lam₀, p) ∈ Icc (lam₀ - r₁) (lam₀ + r₁) ×ˢ Icc r₁ 1 :=
        ⟨⟨by linarith, by linarith⟩, hp_hi.le, hp.2⟩
      have hdist : dist (q, p) (lam₀, p) < r₂' := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff]
        exact ⟨(abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩).trans_lt hr₂_lt, hr₂'⟩
      have hdiff := hUC (q, p) hz1 (lam₀, p) hz2 hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      have hmax_p : stripDerivQ h lam₀ p ≤ stripDerivQ h lam₀ pm := @hpm_max p ⟨hp_hi.le, hp.2⟩
      have hdiff2 : stripDerivQ h q p - stripDerivQ h lam₀ p < mw / 2 := hdiff.2
      dsimp only [mw] at hdiff2 hmw ⊢
      linarith
  -- Step 4: choose `δ₁ := min (r₂ / 3) (1 / 2)` and apply MVT in `q` across `[2λ - q, q]`.
  set δ₁ : ℝ := min (r₂ / 3) (1 / 2)
  refine ⟨δ₁, lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun lam hlam q hq p hp ↦ ?_⟩
  have h3δ₁ : 3 * δ₁ ≤ r₂ := by linarith [min_le_left (r₂ / 3) (1 / 2)]
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · simp [hh.bot_zero]
  · rcases eq_or_lt_of_le hq.1 with rfl | hq_gt
    · simp [show 2 * lam - lam = lam by ring]
    · have hlt_q : 2 * lam - q < q := by linarith
      have hcont : ContinuousOn (fun q' ↦ h q' p) (Icc (2 * lam - q) q) :=
        hcd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          (fun _ _ ↦ ⟨mem_univ _, hp⟩)
      have hdiff : ∀ x ∈ Ioo (2 * lam - q) q,
          HasDerivAt (fun q' ↦ h q' p) (stripDerivQ h x p) x := fun x _ ↦ by
        have hd := hasDerivAt_stripDerivQ_of_contDiffOn_one (hcd.of_le one_le_two) (q := x) hp
        rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one (hcd.of_le one_le_two) hp] at hd
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun q' ↦ h q' p)
        (fun q' ↦ stripDerivQ h q' p) hlt_q hcont hdiff
      rw [eq_div_iff (sub_pos.mpr hlt_q).ne'] at hmv
      have hc_mem : c ∈ Icc (lam₀ - r₂) (lam₀ + r₂) :=
        ⟨by linarith [hc.1, hlam.1, hq.2, h3δ₁], by linarith [hc.2, hq.2, h3δ₁]⟩
      have hc_neg := hQ_neg c hc_mem p ⟨hp_pos, hp.2⟩
      nlinarith [sub_pos.mpr hlt_q]

/-- Compact-middle continuation (Region 2): if $v^{\lambda_0} > 0$ on
$(\lambda_0, \infty) \times (0, 1]$ and $v^{\lambda_0}_p(\cdot, 0) > 0$ on $(\lambda_0, \infty)$,
then for any $\delta_1 > 0$ and $Q_1 \ge \lambda_0 + \delta_1$, there exists
$\delta_2 \in (0, \delta_1]$ such that $h(q, p) \le h(2\lambda - q, p)$ for all
$\lambda \in [\lambda_0 - \delta_2, \lambda_0]$, $q \in [\lambda_0 + \delta_1, Q_1]$, and
$p \in [0, 1]$. -/
private lemma exists_middle_slide_delta {γ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) (lam₀ δ₁ Q₁ : ℝ)
    (hδ₁ : 0 < δ₁) (hQ₁ : lam₀ + δ₁ ≤ Q₁)
    (hpos : ∀ q > lam₀, ∀ p ∈ Ioc (0 : ℝ) 1, h q p < h (2 * lam₀ - q) p)
    (hbot : ∀ q > lam₀, stripDerivP h q 0 < stripDerivP h (2 * lam₀ - q) 0) :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧
      ∀ lam ∈ Icc (lam₀ - δ₂) lam₀, ∀ q ∈ Icc (lam₀ + δ₁) Q₁, ∀ p ∈ Icc (0 : ℝ) 1,
        h q p ≤ h (2 * lam - q) p := by
  have hcd := hh.memStripC2Holder.contDiffOn
  have hP_cont : ContinuousOn (Function.uncurry (stripDerivP h)) closedUnitStrip :=
    continuousOn_stripDerivP_of_contDiffOn_one (hcd.of_le one_le_two)
  -- Step 1: uniform lower bound on `v^{lam₀}_p(q, 0)` over compact `[lam₀ + δ₁, Q₁]`.
  have hbot_cont : ContinuousOn (fun q ↦ stripDerivP h (2 * lam₀ - q) 0 - stripDerivP h q 0)
      (Icc (lam₀ + δ₁) Q₁) := by
    have h1 : ContinuousOn (fun q ↦ stripDerivP h (2 * lam₀ - q) 0) (Icc (lam₀ + δ₁) Q₁) :=
      hP_cont.comp ((continuousOn_const.sub continuousOn_id).prodMk continuousOn_const)
        (fun _ _ ↦ ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩)
    have h2 : ContinuousOn (fun q ↦ stripDerivP h q 0) (Icc (lam₀ + δ₁) Q₁) :=
      hP_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ _ ↦ ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩)
    exact h1.sub h2
  obtain ⟨qb, hqb, hqb_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hQ₁) hbot_cont
  set mb : ℝ := stripDerivP h (2 * lam₀ - qb) 0 - stripDerivP h qb 0
  have hmb : 0 < mb := sub_pos.mpr (hbot qb (by linarith [hqb.1]))
  -- Step 2: uniform continuity of `(lam, q, p) ↦ h_p(2λ - q, p) - h_p(q, p)` gives a strip
  -- `[0, r_cut]` near `p = 0` where `v^λ_p > 0`.
  let K₁ : Set ((ℝ × ℝ) × ℝ) := (Icc (lam₀ - δ₁) lam₀ ×ˢ Icc (lam₀ + δ₁) Q₁) ×ˢ Icc (0 : ℝ) 1
  let FP : (ℝ × ℝ) × ℝ → ℝ :=
    fun z ↦ stripDerivP h (2 * z.1.1 - z.1.2) z.2 - stripDerivP h z.1.2 z.2
  have hFP_cont : ContinuousOn FP K₁ := by
    have hmap1 : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ (2 * z.1.1 - z.1.2, z.2)) :=
      ((continuous_const.mul (continuous_fst.comp continuous_fst)).sub
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    have hmap2 : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.2, z.2)) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    exact (hP_cont.comp (hmap1.continuousOn (s := K₁)) fun _ hz ↦ ⟨mem_univ _, hz.2⟩).sub
      (hP_cont.comp (hmap2.continuousOn (s := K₁)) fun _ hz ↦ ⟨mem_univ _, hz.2⟩)
  obtain ⟨ρ₁, hρ₁, hUC₁⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hFP_cont) (mb / 2) (half_pos hmb)
  set r_cut : ℝ := min (ρ₁ / 2) 1
  set δ₂' : ℝ := min δ₁ (ρ₁ / 2)
  have hr_pos : 0 < r_cut := lt_min (half_pos hρ₁) zero_lt_one
  have hr_le1 : r_cut ≤ 1 := min_le_right _ _
  have hr_lt : r_cut < ρ₁ := (min_le_left _ _).trans_lt (half_lt_self hρ₁)
  have hδ₂'_pos : 0 < δ₂' := lt_min hδ₁ (half_pos hρ₁)
  have hδ₂'_le : δ₂' ≤ δ₁ := min_le_left _ _
  have hδ₂'_lt : δ₂' < ρ₁ := (min_le_right _ _).trans_lt (half_lt_self hρ₁)
  have hlow : ∀ lam ∈ Icc (lam₀ - δ₂') lam₀, ∀ q ∈ Icc (lam₀ + δ₁) Q₁, ∀ p ∈ Icc (0 : ℝ) r_cut,
      h q p ≤ h (2 * lam - q) p := by
    intro lam hlam q hq p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · simp [hh.bot_zero]
    · have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (hp.2.trans hr_le1)
      have hcont : ContinuousOn (fun p' ↦ h (2 * lam - q) p' - h q p') (Icc 0 p) :=
        (((hcd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ hp' ↦ ⟨mem_univ _, hp'⟩)).sub
          (hcd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            (fun _ hp' ↦ ⟨mem_univ _, hp'⟩))).mono hsub)
      have hdiff : ∀ y ∈ Ioo (0 : ℝ) p, HasDerivAt (fun p' ↦ h (2 * lam - q) p' - h q p')
          (stripDerivP h (2 * lam - q) y - stripDerivP h q y) y := fun y hy ↦ by
        have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le (hp.2.trans hr_le1)⟩
        have hyI : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy1
        have hd1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hcd.of_le one_le_two)
          (q := 2 * lam - q) hyI
        rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hcd.of_le one_le_two) hyI] at hd1
        have hd2 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hcd.of_le one_le_two)
          (q := q) hyI
        rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hcd.of_le one_le_two) hyI] at hd2
        exact (hd1.sub hd2).hasDerivAt (Icc_mem_nhds hy1.1 hy1.2)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun p' ↦ h (2 * lam - q) p' - h q p')
        (fun p' ↦ stripDerivP h (2 * lam - q) p' - stripDerivP h q p') hp_pos hcont hdiff
      rw [hh.bot_zero, hh.bot_zero, sub_self, sub_zero, sub_zero, eq_div_iff hp_pos.ne'] at hmv
      have hz1 : ((lam, q), c) ∈ K₁ :=
        ⟨⟨⟨by linarith [hlam.1], hlam.2⟩, hq⟩, hc.1.le, hc.2.le.trans (hp.2.trans hr_le1)⟩
      have hz2 : ((lam₀, q), 0) ∈ K₁ :=
        ⟨⟨⟨by linarith, le_rfl⟩, hq⟩, left_mem_Icc.mpr zero_le_one⟩
      have hdist : dist ((lam, q), c) ((lam₀, q), 0) < ρ₁ := by
        simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero, max_lt_iff]
        exact ⟨⟨(abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩).trans_lt hδ₂'_lt, hρ₁⟩,
          (abs_le.mpr ⟨by linarith [hc.1], hc.2.le.trans hp.2⟩).trans_lt hr_lt⟩
      have hdiff_c := hUC₁ ((lam, q), c) hz1 ((lam₀, q), 0) hz2 hdist
      rw [Real.dist_eq, abs_lt] at hdiff_c
      have hmin_q : mb ≤ FP ((lam₀, q), 0) := @hqb_min q hq
      have hpos_c : 0 < FP ((lam, q), c) := by linarith [hdiff_c.1]
      change 0 < stripDerivP h (2 * lam - q) c - stripDerivP h q c at hpos_c
      nlinarith [hp_pos]
  -- Step 3: uniform lower bound on `v^{lam₀}` over compact `[lam₀ + δ₁, Q₁] × [r_cut, 1]`.
  have hmid_cont : ContinuousOn (fun z : ℝ × ℝ ↦ h (2 * lam₀ - z.1) z.2 - h z.1 z.2)
      (Icc (lam₀ + δ₁) Q₁ ×ˢ Icc r_cut 1) := by
    have hmap : Continuous (fun z : ℝ × ℝ ↦ (2 * lam₀ - z.1, z.2)) :=
      (continuous_const.sub continuous_fst).prodMk continuous_snd
    exact (hcd.continuousOn.comp (hmap.continuousOn (s := Icc (lam₀ + δ₁) Q₁ ×ˢ Icc r_cut 1))
      fun _ hz ↦ ⟨mem_univ _, hr_pos.le.trans hz.2.1, hz.2.2⟩).sub
      (hcd.continuousOn.mono (t := Icc (lam₀ + δ₁) Q₁ ×ˢ Icc r_cut 1)
        fun _ hz ↦ ⟨mem_univ _, hr_pos.le.trans hz.2.1, hz.2.2⟩)
  obtain ⟨⟨qu, pu⟩, hqu, hqu_min⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ((nonempty_Icc.mpr hQ₁).prod (nonempty_Icc.mpr hr_le1)) hmid_cont
  set mu : ℝ := h (2 * lam₀ - qu) pu - h qu pu
  have hmu : 0 < mu := sub_pos.mpr
    (hpos qu (by linarith [hqu.1.1]) pu ⟨hr_pos.trans_le hqu.2.1, hqu.2.2⟩)
  let K₂ : Set ((ℝ × ℝ) × ℝ) :=
    (Icc (lam₀ - δ₂') lam₀ ×ˢ Icc (lam₀ + δ₁) Q₁) ×ˢ Icc r_cut 1
  let Fh : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ h (2 * z.1.1 - z.1.2) z.2 - h z.1.2 z.2
  have hFh_cont : ContinuousOn Fh K₂ := by
    have hmap1 : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ (2 * z.1.1 - z.1.2, z.2)) :=
      ((continuous_const.mul (continuous_fst.comp continuous_fst)).sub
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    have hmap2 : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ (z.1.2, z.2)) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    exact (hcd.continuousOn.comp (hmap1.continuousOn (s := K₂))
      fun _ hz ↦ ⟨mem_univ _, hr_pos.le.trans hz.2.1, hz.2.2⟩).sub
      (hcd.continuousOn.comp (hmap2.continuousOn (s := K₂))
        fun _ hz ↦ ⟨mem_univ _, hr_pos.le.trans hz.2.1, hz.2.2⟩)
  obtain ⟨ρ₂, hρ₂, hUC₂⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hFh_cont) (mu / 2) (half_pos hmu)
  set δ₂ : ℝ := min δ₂' (ρ₂ / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₂'_pos (half_pos hρ₂)
  have hδ₂_le' : δ₂ ≤ δ₂' := min_le_left _ _
  have hδ₂_lt : δ₂ < ρ₂ := (min_le_right _ _).trans_lt (half_lt_self hρ₂)
  refine ⟨δ₂, hδ₂_pos, hδ₂_le'.trans hδ₂'_le, fun lam hlam q hq p hp ↦ ?_⟩
  rcases le_or_gt p r_cut with hp_lo | hp_hi
  · exact hlow lam ⟨by linarith [hlam.1], hlam.2⟩ q hq p ⟨hp.1, hp_lo⟩
  · have hz1 : ((lam, q), p) ∈ K₂ := ⟨⟨⟨by linarith [hlam.1], hlam.2⟩, hq⟩, hp_hi.le, hp.2⟩
    have hz2 : ((lam₀, q), p) ∈ K₂ := ⟨⟨⟨by linarith, le_rfl⟩, hq⟩, hp_hi.le, hp.2⟩
    have hdist : dist ((lam, q), p) ((lam₀, q), p) < ρ₂ := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff]
      exact ⟨⟨(abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩).trans_lt hδ₂_lt, hρ₂⟩, hρ₂⟩
    have hdiff := hUC₂ ((lam, q), p) hz1 ((lam₀, q), p) hz2 hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    have hmin_qp : mu ≤ Fh ((lam₀, q), p) := @hqu_min (q, p) ⟨hq, hp_hi.le, hp.2⟩
    have hdiff1 : -(mu / 2) < h (2 * lam - q) p - h q p - Fh ((lam₀, q), p) := hdiff.1
    linarith

/-- **Hur infinite-strip moving-plane symmetry and positive-elevation theorem** (pure-proof in Lean
with standard axioms):
every non-laminar classical $C^{2,\gamma}(\overline{S})$ Dubreil–Jacotin solution for a
$\gamma$-Hölder vorticity $\omega$ and supercritical speed $s$ ($I(s) < 1$, $R(s) = r$)
converging uniformly in $C^1(\overline{S})$ to $H(\cdot; s)$ as $|q| \to \infty$ is a symmetric
monotone solitary wave of positive elevation centered at some crest coordinate $q_0 \in \mathbb{R}$.
-/
theorem hur_moving_plane_symmetry_proof {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hnonlam : ∃ q : ℝ, ∃ p ∈ Icc (0 : ℝ) 1,
      h q p ≠ laminarHeightProfile (vorticityPrimitive ω) s p)
    (htend : TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h) :
    ∃ q₀ : ℝ, IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive ω) s h q₀ := by
  set Ω := vorticityPrimitive ω
  have hω_cont := hω.continuousOn
  -- Step 1: strict positive elevation and uniform tail comparison threshold.
  obtain ⟨helev, hbot_elev⟩ :=
    strict_positive_elevation_of_tendstoLaminar hω hs hdisp hbern hh hnonlam htend
  obtain ⟨Q₀, hQ₀_nn, htail⟩ :=
    exists_tail_comparison_threshold hω hs hdisp hh helev hbot_elev htend
  -- Step 2: define the admissible moving-plane set `E`.
  let E : Set ℝ :=
    {lam : ℝ | ∀ μ ≥ lam, ∀ q ≥ μ, ∀ p ∈ Icc (0 : ℝ) 1, h q p ≤ h (2 * μ - q) p}
  have hE_ne : E.Nonempty := by
    refine ⟨Q₀, fun μ hμ q hq p hp ↦ ?_⟩
    exact htail μ μ le_rfl hμ (fun p' _ ↦ by simp [show 2 * μ - μ = μ by ring]) q hq p hp
  have hE_bdd : BddBelow E := by
    have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    set ε₀ : ℝ := (h 0 1 - laminarHeightProfile Ω s 1) / 2
    have hε₀ : 0 < ε₀ := by
      dsimp only [ε₀]; linarith [helev 0 1 ⟨zero_lt_one, le_rfl⟩]
    obtain ⟨R₀, hR₀⟩ := htend ε₀ hε₀
    refine ⟨-max R₀ 1, fun lam hlam ↦ ?_⟩
    by_contra hlt; push Not at hlt
    set L : ℝ := -max R₀ 1
    have hL_le0 : L ≤ 0 := by
      dsimp only [L]; linarith [le_max_right R₀ 1]
    have hcmp : h 0 1 ≤ h (2 * L) 1 := by
      have := hlam L hlt.le 0 hL_le0 1 hp1
      rwa [sub_zero] at this
    have h2L_abs : R₀ ≤ |2 * L| := by
      have hneg : 2 * L < 0 := by dsimp only [L]; linarith [le_max_right R₀ 1]
      rw [abs_of_neg hneg]; dsimp only [L]; linarith [le_max_left R₀ 1, le_max_right R₀ 1]
    have hclose := (abs_lt.mp (hR₀ (2 * L) h2L_abs 1 hp1).1).2
    dsimp only [ε₀] at hclose
    linarith [helev 0 1 ⟨zero_lt_one, le_rfl⟩]
  -- Step 3: the infimal plane `lam₀ := sInf E` belongs to `E`.
  set lam₀ : ℝ := sInf E
  have hE_gt : ∀ μ > lam₀, ∀ q ≥ μ, ∀ p ∈ Icc (0 : ℝ) 1, h q p ≤ h (2 * μ - q) p := by
    intro μ hμ q hq p hp
    obtain ⟨lam', hlam', hlam'_lt⟩ := exists_lt_of_csInf_lt hE_ne hμ
    exact hlam' μ hlam'_lt.le q hq p hp
  have hlam₀_mem : lam₀ ∈ E := by
    intro μ hμ q hq p hp
    rcases eq_or_lt_of_le hμ with rfl | hμ_gt
    · have hcont_q : Continuous (fun x : ℝ ↦ h x p) :=
        continuousOn_univ.mp <| hh.memStripC2Holder.contDiffOn.continuousOn.comp
          (continuousOn_id.prodMk continuousOn_const) (fun _ _ ↦ ⟨mem_univ _, hp⟩)
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlhs : Tendsto (fun n : ℕ ↦ h (q + 1 / ((n : ℝ) + 1)) p) atTop (𝓝 (h q p)) := by
        have harg : Tendsto (fun n : ℕ ↦ q + 1 / ((n : ℝ) + 1)) atTop (𝓝 q) := by
          simpa using (tendsto_const_nhds (x := q)).add h0
        exact (hcont_q.tendsto q).comp harg
      have hrhs : Tendsto (fun n : ℕ ↦ h (2 * lam₀ - q + 1 / ((n : ℝ) + 1)) p)
          atTop (𝓝 (h (2 * lam₀ - q) p)) := by
        have harg : Tendsto (fun n : ℕ ↦ 2 * lam₀ - q + 1 / ((n : ℝ) + 1)) atTop
            (𝓝 (2 * lam₀ - q)) := by
          simpa using (tendsto_const_nhds (x := 2 * lam₀ - q)).add h0
        exact (hcont_q.tendsto (2 * lam₀ - q)).comp harg
      refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ ?_)
      have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hcmp := hE_gt (lam₀ + 1 / ((n : ℝ) + 1)) (by linarith) (q + 1 / ((n : ℝ) + 1))
        (by linarith) p hp
      rwa [show 2 * (lam₀ + 1 / ((n : ℝ) + 1)) - (q + 1 / ((n : ℝ) + 1)) =
        2 * lam₀ - q + 1 / ((n : ℝ) + 1) by ring] at hcmp
    · exact hE_gt μ hμ_gt q hq p hp
  -- Step 4: prove `h(2λ₀ - q, p) = h(q, p)` for all `q ≥ lam₀` by sliding past `lam₀`.
  have hsym_right : ∀ q ≥ lam₀, ∀ p ∈ Icc (0 : ℝ) 1, h (2 * lam₀ - q) p = h q p := by
    by_contra hnot
    push Not at hnot
    obtain ⟨qs, hqs, ps, hps, hne⟩ := hnot
    have hle_s := hlam₀_mem lam₀ le_rfl qs hqs ps hps
    have hlt_s : h qs ps < h (2 * lam₀ - qs) ps := lt_of_le_of_ne hle_s hne.symm
    have hqs_gt : lam₀ < qs := lt_of_le_of_ne hqs fun heq ↦ by
      rw [← heq, show 2 * lam₀ - lam₀ = lam₀ by ring] at hlt_s
      exact lt_irrefl _ hlt_s
    obtain ⟨hpos₀, hbot₀, hwall₀, hcor₀⟩ := strict_pos_and_derivs_of_reflected_nonneg hω_cont hh
      lam₀ (hlam₀_mem lam₀ le_rfl) ⟨qs, hqs_gt, ps, hps, hlt_s⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hreg1⟩ := exists_wall_slide_delta hh lam₀ hwall₀ hcor₀
    set Q₁ : ℝ := max (lam₀ + 1) (Q₀ + 1)
    have hQ₁_ge_mid : lam₀ + δ₁ ≤ Q₁ := by
      dsimp only [Q₁]; linarith [le_max_left (lam₀ + 1) (Q₀ + 1)]
    have hQ₀_le_Q₁ : Q₀ ≤ Q₁ := by
      dsimp only [Q₁]; linarith [le_max_right (lam₀ + 1) (Q₀ + 1)]
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hreg2⟩ :=
      exists_middle_slide_delta hh lam₀ δ₁ Q₁ hδ₁_pos hQ₁_ge_mid hpos₀ hbot₀
    have hslide_mem : lam₀ - δ₂ ∈ E := by
      intro μ hμ q hq p hp
      rcases le_or_gt lam₀ μ with hμ_ge | hμ_lt
      · exact hlam₀_mem μ hμ_ge q hq p hp
      · have hμ_Icc : μ ∈ Icc (lam₀ - δ₂) lam₀ := ⟨hμ, hμ_lt.le⟩
        rcases le_or_gt q (lam₀ + δ₁) with hq1 | hq1
        · exact hreg1 μ ⟨by linarith [hμ_Icc.1], hμ_Icc.2⟩ q ⟨hq, hq1⟩ p hp
        · rcases le_or_gt q Q₁ with hq2 | hq2
          · exact hreg2 μ hμ_Icc q ⟨hq1.le, hq2⟩ p hp
          · have hbdry_Q₁ : ∀ p' ∈ Icc (0 : ℝ) 1, h Q₁ p' ≤ h (2 * μ - Q₁) p' :=
              fun p' hp' ↦ hreg2 μ hμ_Icc Q₁ ⟨hQ₁_ge_mid, le_rfl⟩ p' hp'
            exact htail μ Q₁ (by linarith [hμ_Icc.2, hQ₁_ge_mid]) hQ₀_le_Q₁ hbdry_Q₁ q hq2.le p hp
    have hle_inf : lam₀ ≤ lam₀ - δ₂ := csInf_le hE_bdd hslide_mem
    linarith
  -- Step 5: full reflection symmetry across `lam₀`.
  have hsym : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, h (2 * lam₀ - q) p = h q p := by
    intro q p hp
    rcases le_or_gt lam₀ q with hge | hlt
    · exact hsym_right q hge p hp
    · have h := hsym_right (2 * lam₀ - q) (by linarith) p hp
      rw [show 2 * lam₀ - (2 * lam₀ - q) = q by ring] at h
      exact h.symm
  -- Step 6: strict monotonicity `h_q(q, p) < 0` for all `q > lam₀` and `p ∈ (0, 1]`.
  have hmono : ∀ lam > lam₀, ∀ p ∈ Ioc (0 : ℝ) 1, stripDerivQ h lam p < 0 := by
    intro lam hlam
    have hle_lam := hlam₀_mem lam hlam.le
    have hstrict_lam : ∃ q > lam, ∃ p ∈ Icc (0 : ℝ) 1, h q p < h (2 * lam - q) p := by
      by_contra hnot
      push Not at hnot
      have heq_lam : ∀ q > lam, ∀ p ∈ Icc (0 : ℝ) 1, h (2 * lam - q) p = h q p :=
        fun q hq p hp ↦ le_antisymm (hnot q hq p hp) (hle_lam q hq.le p hp)
      -- Two symmetry planes `lam₀ < lam` force periodicity with period `T = 2(lam - lam₀)`.
      have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      set T : ℝ := 2 * (lam - lam₀)
      have hT : 0 < T := by dsimp only [T]; linarith
      have hper : ∀ n : ℕ, h (lam₀ + (n : ℝ) * T) 1 = h lam₀ 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hq_gt : lam < lam₀ + ((n : ℝ) + 1) * T := by
            have hnT : 0 ≤ (n : ℝ) * T := by positivity
            dsimp only [T] at hnT ⊢; linarith
          have h1 := heq_lam (lam₀ + ((n : ℝ) + 1) * T) hq_gt 1 hp1
          have h2 := hsym (lam₀ + (n : ℝ) * T) 1 hp1
          have harg : 2 * lam - (lam₀ + ((n : ℝ) + 1) * T) = 2 * lam₀ - (lam₀ + (n : ℝ) * T) := by
            dsimp only [T]; ring
          push_cast
          rw [← h1, harg, h2, ih]
      set ε : ℝ := (h lam₀ 1 - laminarHeightProfile Ω s 1) / 2
      have hε : 0 < ε := by
        dsimp only [ε]; linarith [helev lam₀ 1 ⟨zero_lt_one, le_rfl⟩]
      obtain ⟨R, hR⟩ := htend ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt ((|R| + |lam₀|) / T)
      have hnT : |R| + |lam₀| < (n : ℝ) * T := (div_lt_iff₀ hT).mp hn
      have harg_abs : R ≤ |lam₀ + (n : ℝ) * T| := by
        have hpos_arg : 0 ≤ lam₀ + (n : ℝ) * T := by
          linarith [neg_abs_le lam₀, abs_nonneg R]
        rw [abs_of_nonneg hpos_arg]
        linarith [le_abs_self R, neg_abs_le lam₀]
      have hclose := (abs_lt.mp (hR (lam₀ + (n : ℝ) * T) harg_abs 1 hp1).1).2
      rw [hper n] at hclose
      dsimp only [ε] at hclose
      linarith [helev lam₀ 1 ⟨zero_lt_one, le_rfl⟩]
    exact (strict_pos_and_derivs_of_reflected_nonneg hω_cont hh lam hle_lam hstrict_lam).2.2.1
  exact ⟨lam₀, hsym, helev, hmono⟩

end MovingPlane

end WaterWave
