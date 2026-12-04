module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StolzFrostmanBounds

import PaperLib.Analysis.CoronaCauchyBeltrami.StolzBlaschkeDivisor
import Mathlib.Analysis.Complex.Harmonic.Poisson
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Absence of Singular Inner Factors for Stolz-Angle Frostman Shifts

This helper module proves that every Frostman shift $B_w$ ($w \in B(0, 1) \setminus \{0\}$) of a
finite Blaschke product is a finite Blaschke product (hence in $\mathcal{F}$), and that every
Frostman shift $B_w$ of an infinite Blaschke product whose zeros lie in a finite union of Stolz
angles has no singular inner factor (i.e., is itself a Blaschke element), via Poisson integrals
and horocycle vanishing.
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace Complex

open PaperLib.Complex

section FiniteBlaschkeFrostman

private lemma norm_blaschkeProduct_le_one_of_mem_closedBall (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖blaschkeProduct u A z‖ ≤ 1 := by
  have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  induction A using Multiset.induction_on with
  | empty => simp [blaschkeProduct_zero]
  | cons a s ih =>
    rw [blaschkeProduct_cons, norm_mul]
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a s)
    have hbf : ‖blaschkeFactor a z‖ ≤ 1 := by
      have hden_pos :=
        TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz_le ha
      rw [blaschkeFactor_def, norm_div, div_le_one hden_pos,
        ← sq_le_sq₀ (norm_nonneg _) hden_pos.le]
      nlinarith [TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a,
        mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := 2) (norm_nonneg z) hz_le))
          (sub_nonneg.mpr (pow_le_one₀ (n := 2) (norm_nonneg a) ha.le))]
    have ih' := ih fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    exact (mul_le_mul hbf ih' (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Every Frostman shift of a finite Blaschke product in $H^\infty_b(B(0, 1))$ is again a finite
Blaschke product, hence belongs to the Carleson–Newman Blaschke class $\mathcal{F}$. -/
theorem isCarlesonNewmanBlaschke_frostmanShift_finite (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) (w : ball (0 : ℂ) 1) :
    IsCarlesonNewmanBlaschke
      (frostmanShift w (finiteBlaschkeHInfty u hA)
        (isInnerElement_finiteBlaschkeHInfty u hA).norm_le_one) := by
  let B := finiteBlaschkeHInfty u hA
  have hB_norm : ‖B‖ ≤ 1 := (isInnerElement_finiteBlaschkeHInfty u hA).norm_le_one
  let Bw := frostmanShift w B hB_norm
  have hw_lt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
  -- Continuous extension of B and Bw to closedBall 0 1 with norm 1 on sphere 0 1
  let Bmap : ℂ → ℂ := blaschkeProduct u A
  let Bwmap : ℂ → ℂ := fun z ↦ (Bmap z - w.1) / (1 - starRingEnd ℂ w.1 * Bmap z)
  have hBmap_cts : ContinuousOn Bmap (closedBall (0 : ℂ) 1) :=
    continuousOn_blaschkeProduct u hA
  have hBmap_le1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Bmap z‖ ≤ 1 := fun z hz ↦
    norm_blaschkeProduct_le_one_of_mem_closedBall u hA hz
  have hBmap_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖Bmap ζ‖ = 1 := fun ζ hζ ↦
    norm_blaschkeProduct_eq_one_of_mem_sphere u hA hζ
  have hBwmap_cts : ContinuousOn Bwmap (closedBall (0 : ℂ) 1) :=
    (hBmap_cts.sub continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul hBmap_cts)) fun z hz ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hBmap_le1 z hz) hw_lt
  have hBwmap_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖Bwmap ζ‖ = 1 := fun ζ hζ ↦ by
    have h1 := hBmap_sph ζ hζ
    have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one h1.le hw_lt
    have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (Bmap ζ) w.1
    rw [h1, one_pow, sub_self, zero_mul, sub_eq_zero] at hid
    dsimp [Bwmap]
    rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid.symm, div_self hden_pos.ne']
  have hBw_eq : EqOn (bcfZeroExtend Bw.1) Bwmap (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [bcfZeroExtend_of_mem _ hz]
    change (frostmanShift w B hB_norm).1 ⟨z, hz⟩ = _
    rw [coe_frostmanShift_apply]
    rfl
  -- By uniform continuity on closedBall 0 1, ‖Bwmap z‖ ≥ 1/2 near sphere 0 1
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hBwmap_cts
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (1 / 2) (by norm_num)
  set r₀ : ℝ := max (1 / 2) (1 - η / 2)
  have hr₀_lt1 : r₀ < 1 := max_lt (by norm_num) (by linarith)
  have hBw_ge_half : ∀ z ∈ closedBall (0 : ℂ) 1, r₀ ≤ ‖z‖ → (1 / 2 : ℝ) < ‖Bwmap z‖ := by
    intro z hz hzn
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith [le_max_left (1 / 2 : ℝ) (1 - η / 2)]) hzn
    let ζ : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp [ζ]; rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hdist : dist z ζ < η := by
      rw [dist_eq_norm]
      have : z - ζ = -(((1 - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [ζ]; push_cast; field_simp [hz_pos.ne']; ring
      rw [this, norm_mul, norm_neg,
        Complex.norm_of_nonneg (div_nonneg (by linarith [mem_closedBall_zero_iff.mp hz]) hz_pos.le),
        div_mul_cancel₀ _ hz_pos.ne']
      linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2)]
    have hnear := hη z hz ζ (mem_closedBall_zero_iff.mpr hζ_norm.le) hdist
    rw [dist_eq_norm] at hnear
    have htri := norm_sub_norm_le (Bwmap ζ) (Bwmap z)
    rw [hBwmap_sph ζ (mem_sphere_zero_iff_norm.mpr hζ_norm), norm_sub_rev] at htri
    linarith
  -- In particular Bw is nonzero at (r₀ + 1)/2
  have hBw_ne : ∃ z₀ : ball (0 : ℂ) 1, Bw.1 z₀ ≠ 0 := by
    let x : ℝ := (r₀ + 1) / 2
    have hr₀_ge : (1 / 2 : ℝ) ≤ r₀ := le_max_left _ _
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hx_lt1 : x < 1 := by dsimp [x]; linarith
    have hx_ge : r₀ ≤ x := by dsimp [x]; linarith
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hx_pos.le]; exact hx_lt1
    refine ⟨⟨(x : ℂ), hx_ball⟩, fun h0 ↦ ?_⟩
    have h1 : Bwmap (x : ℂ) = 0 := by
      rw [← hBw_eq hx_ball, bcfZeroExtend_of_mem _ hx_ball]; exact h0
    have h2 := hBw_ge_half (x : ℂ) (ball_subset_closedBall hx_ball)
      (by rwa [Complex.norm_of_nonneg hx_pos.le])
    rw [h1, norm_zero] at h2; linarith
  -- All zeros of Bw lie inside closedBall 0 r₀, so Bw has finitely many zeros (with multiplicity)
  rcases exists_blaschke_divisor_eq (norm_frostmanShift_le_one w B hB_norm) hBw_ne with
    ⟨A', hA', hdiv⟩ | ⟨z, hz, hdiv⟩
  · -- Finite Blaschke divisor A'
    have hBw_an : AnalyticOnNhd ℂ (bcfZeroExtend Bw.1) (ball (0 : ℂ) 1) :=
      Bw.2.analyticOnNhd isOpen_ball
    have hC_an : AnalyticOnNhd ℂ (blaschkeProduct 1 A') (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_blaschkeProduct 1 hA').1.analyticOnNhd isOpen_ball
    obtain ⟨z₀, hz₀⟩ := hBw_ne
    obtain ⟨w₀, hw₀⟩ := IsBlaschkeElement.exists_apply_ne_zero
      (B := finiteBlaschkeHInfty 1 hA') (Or.inl ⟨1, A', hA', rfl⟩)
    obtain ⟨L, hL, hfac⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
      ((convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self zero_lt_one⟩) isOpen_ball
      hBw_an hC_an ⟨z₀.1, z₀.2, by rwa [bcfZeroExtend_of_mem _ z₀.2]⟩ ⟨w₀.1, w₀.2, hw₀⟩ hdiv
    have hre_le : ∀ y ∈ ball (0 : ℂ) 1, (L y).re ≤ 0 :=
      re_le_zero_of_eqOn_blaschkeProduct_mul_exp (norm_frostmanShift_le_one w B hB_norm) hA' hL hfac
    -- Also (L y).re → 0 as ‖y‖ → 1⁻ since ‖Bwmap y‖ → 1 and ‖C y‖ ≤ 1, so Re L = 0
    have hre_eq0 : ∀ y ∈ ball (0 : ℂ) 1, (L y).re = 0 := fun y hy ↦ by
      refine le_antisymm (hre_le y hy) ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ : ℝ := 1 - Real.exp (-ε)
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)]
      obtain ⟨η', hη'_pos, hη'⟩ := (Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hBwmap_cts)) δ hδ_pos
      set r : ℝ := max ((1 + ‖y‖) / 2) (1 - η' / 2)
      have hr_lt1 : r < 1 := max_lt (by linarith [mem_ball_zero_iff.mp hy]) (by linarith)
      have hr_gt_y : ‖y‖ < r :=
        lt_of_lt_of_le (by linarith [mem_ball_zero_iff.mp hy]) (le_max_left _ _)
      have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg y) hr_gt_y
      have hharm : InnerProductSpace.HarmonicOnNhd (fun x ↦ (L x).re) (closedBall (0 : ℂ) r) :=
        fun x hx ↦
          ((hL.analyticOnNhd isOpen_ball) x (closedBall_subset_ball hr_lt1 hx)).harmonicAt_re
      have hpois := hharm.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hr_gt_y)
      have hci : CircleIntegrable (poissonKernel 0 y • fun x ↦ (L x).re) 0 r :=
        ((TauCeti.continuousOn_poissonKernel (c := 0) (w := y) (s := sphere (0 : ℂ) |r|) fun h ↦
          hr_gt_y.ne ((mem_sphere_zero_iff_norm.mp h).trans (abs_of_pos hr_pos))).smul
          (Complex.continuous_re.comp_continuousOn
            ((hL.mono (sphere_subset_closedBall.trans
              (closedBall_subset_ball hr_lt1))).continuousOn.mono
              (by rw [abs_of_pos hr_pos])))).circleIntegrable'
      have hci_low : CircleIntegrable (poissonKernel 0 y • fun _ : ℂ ↦ (-ε : ℝ)) 0 r :=
        ((TauCeti.continuousOn_poissonKernel (c := 0) (w := y) (s := sphere (0 : ℂ) |r|) fun h ↦
          hr_gt_y.ne ((mem_sphere_zero_iff_norm.mp h).trans (abs_of_pos hr_pos))).smul
          continuousOn_const).circleIntegrable'
      have hlow : ∀ x ∈ sphere (0 : ℂ) |r|,
          (poissonKernel 0 y • fun _ : ℂ ↦ (-ε : ℝ)) x ≤
            (poissonKernel 0 y • fun x ↦ (L x).re) x := fun x hx ↦ by
        have hx_norm : ‖x‖ = r := by
          rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hx; exact hx
        have hx_ball : x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hx_norm ▸ hr_lt1)
        let ζ : ℂ := ((r⁻¹ : ℝ) : ℂ) * x
        have hζ_norm : ‖ζ‖ = 1 := by
          dsimp [ζ]; rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hx_norm,
            inv_mul_cancel₀ hr_pos.ne']
        have hdist : dist x ζ < η' := by
          rw [dist_eq_norm]
          have : x - ζ = -(((1 - r) / r : ℝ) : ℂ) * x := by
            dsimp [ζ]; push_cast; field_simp [hr_pos.ne']; ring
          rw [this, norm_mul, norm_neg, Complex.norm_of_nonneg (div_nonneg (by linarith) hr_pos.le),
            hx_norm, div_mul_cancel₀ _ hr_pos.ne']
          have hr_ge_right : 1 - η' / 2 ≤ r := le_max_right _ _
          linarith
        have hnear := hη' x (ball_subset_closedBall hx_ball)
          ζ (mem_closedBall_zero_iff.mpr hζ_norm.le) hdist
        rw [dist_eq_norm] at hnear
        have htri := norm_sub_norm_le (Bwmap ζ) (Bwmap x)
        rw [hBwmap_sph ζ (mem_sphere_zero_iff_norm.mpr hζ_norm), norm_sub_rev] at htri
        have hBw_gt : Real.exp (-ε) < ‖Bwmap x‖ := by dsimp [δ] at hnear; linarith
        have hC_le1 : ‖blaschkeProduct 1 A' x‖ ≤ 1 :=
          (BoundedContinuousFunction.norm_coe_le_norm
            (finiteBlaschkeHInfty 1 hA').1 ⟨x, hx_ball⟩).trans
            (isInnerElement_finiteBlaschkeHInfty 1 hA').norm_le_one
        have hexp_ge : Real.exp (-ε) ≤ Real.exp (L x).re := by
          have hfx : ‖Bwmap x‖ = ‖blaschkeProduct 1 A' x‖ * Real.exp (L x).re := by
            rw [← hBw_eq hx_ball, hfac hx_ball, norm_mul, Complex.norm_exp]
          nlinarith [Real.exp_pos (L x).re]
        have hre_ge : -ε ≤ (L x).re := Real.exp_le_exp.mp hexp_ge
        simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hre_ge
          (TauCeti.poissonKernel_nonneg (by simp [hx_norm, hr_gt_y.le]))
      have hmono := Real.circleAverage_mono hci_low hci hlow
      have hconst_avg :
          Real.circleAverage (poissonKernel 0 y • fun _ : ℂ ↦ (-ε : ℝ)) 0 r = -ε := by
        simpa [TauCeti.planarPoissonIntegral_def] using
          TauCeti.planarPoissonIntegral_const (c := (0 : ℂ)) (R := r) (w := y)
            (by rw [mem_ball_zero_iff, abs_of_pos hr_pos]; exact hr_gt_y) (-ε)
      linarith
    obtain ⟨u₀, hu₀⟩ := exists_circle_eqOn_exp_of_re_eq_zero hL hre_eq0
    have hBw_eq_fin : Bw = finiteBlaschkeHInfty u₀ hA' := by
      apply Subtype.ext; ext y
      have h1 := hfac y.2
      dsimp only at h1
      rw [bcfZeroExtend_of_mem _ y.2, hu₀ y.1 y.2] at h1
      rw [h1, coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def, blaschkeProduct_def,
        Circle.coe_one, one_mul, mul_comm]
    rw [show frostmanShift w (finiteBlaschkeHInfty u hA)
        (isInnerElement_finiteBlaschkeHInfty u hA).norm_le_one = Bw from rfl, hBw_eq_fin]
    exact isCarlesonNewmanBlaschke_finiteBlaschkeHInfty u₀ hA'
  · -- Infinite sequence z: impossible because all zeros lie inside closedBall 0 r₀!
    exfalso
    have hzk_lt : ∀ k : ℕ, ‖z k‖ < r₀ := fun k ↦ by
      by_contra hge
      push Not at hge
      have h0 : blaschkeSeqMap 1 z (z k) = 0 :=
        (coe_blaschkeSeqHInfty_eq_zero_iff 1 hz ⟨z k, hz.1 k⟩).mpr ⟨k, rfl⟩
      have hC_an : AnalyticOnNhd ℂ (blaschkeSeqMap 1 z) (ball (0 : ℂ) 1) :=
        (isBoundedHolomorphicOn_blaschkeSeqMap 1 hz).1.analyticOnNhd isOpen_ball
      have hBw_an : AnalyticOnNhd ℂ (bcfZeroExtend Bw.1) (ball (0 : ℂ) 1) :=
        Bw.2.analyticOnNhd isOpen_ball
      have hdiv_at := congrArg (fun d ↦ d (z k)) hdiv
      rw [hBw_an.meromorphicOn.divisor_eq_analyticOrderNatAt (hBw_an (z k) (hz.1 k)) (hz.1 k),
        hC_an.meromorphicOn.divisor_eq_analyticOrderNatAt
          (hC_an (z k) (hz.1 k)) (hz.1 k)] at hdiv_at
      have hBw_zk_ne : bcfZeroExtend Bw.1 (z k) ≠ 0 := by
        rw [hBw_eq (hz.1 k)]
        have hgt := hBw_ge_half (z k) (ball_subset_closedBall (hz.1 k)) hge
        exact norm_ne_zero_iff.mp (by linarith)
      have hord_Bw0 : analyticOrderNatAt (bcfZeroExtend Bw.1) (z k) = 0 := by
        rw [analyticOrderNatAt, (hBw_an (z k) (hz.1 k)).analyticOrderAt_eq_zero.mpr hBw_zk_ne]; simp
      have hord_C0 : analyticOrderNatAt (blaschkeSeqMap 1 z) (z k) = 0 :=
        (Int.ofNat.inj hdiv_at).symm.trans hord_Bw0
      obtain ⟨w₀, hw₀⟩ := IsBlaschkeElement.exists_apply_ne_zero
        (B := blaschkeSeqHInfty 1 hz) (Or.inr ⟨1, z, hz, rfl⟩)
      have hne_top : analyticOrderAt (blaschkeSeqMap 1 z) (z k) ≠ ⊤ := by
        intro htop
        apply hC_an.meromorphicOrderAt_ne_top_of_exists_ne_zero
          ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
          ⟨w₀.1, w₀.2, hw₀⟩ (hz.1 k)
        rw [(hC_an (z k) (hz.1 k)).meromorphicOrderAt_eq, htop]; rfl
      have hord_pos : 0 < analyticOrderNatAt (blaschkeSeqMap 1 z) (z k) := by
        rw [analyticOrderNatAt]
        cases h : analyticOrderAt (blaschkeSeqMap 1 z) (z k) with
        | top => exact absurd h hne_top
        | coe n =>
          simp only [ENat.toNat_natCast, Nat.pos_iff_ne_zero]
          intro hn0
          have h0' : analyticOrderAt (blaschkeSeqMap 1 z) (z k) = 0 := by rw [h, hn0]; rfl
          exact ((hC_an (z k) (hz.1 k)).analyticOrderAt_eq_zero.mp h0') h0
      omega
    have htend := hz.2.tendsto_atTop_zero
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hr₀_lt1))).exists
    linarith [hzk_lt k]

end FiniteBlaschkeFrostman

section PoissonHorocycleVanishing

/-- Vanishing of a nonnegative harmonic function $u$ on $B(0, 1)$ that tends to $0$ uniformly away
from finitely many boundary points $\zeta_1, \dots, \zeta_m$ and becomes arbitrarily small on
points of the unit horocycle $1 - \|z\|^2 = \|\zeta_i - z\|^2$ at each $\zeta_i$. -/
private lemma harmonic_eq_zero_of_away_and_horocycle {u : ℂ → ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hu_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ u z)
    {m : ℕ} {ζ : Fin m → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    (haway : ∀ δ > 0, ∀ ε > 0, ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      r₀ ≤ ‖z‖ → (∀ i : Fin m, δ ≤ ‖ζ i - z‖) → u z ≤ ε)
    (hhoro : ∀ i : Fin m, ∀ ε > 0, ∃ z ∈ ball (0 : ℂ) 1,
      1 - ‖z‖ ^ 2 = ‖ζ i - z‖ ^ 2 ∧ u z < ε) :
    ∀ z ∈ ball (0 : ℂ) 1, u z = 0 := by
  have hu_cts : ContinuousOn u (ball (0 : ℂ) 1) := hu_harm.continuousOn
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Helper: Poisson integral formula written as set integral over Ioc 0 (2π)
  have hpois_eq : ∀ {r : ℝ} (_hr0 : 0 < r) (_hr1 : r < 1) {z : ℂ} (_hz : ‖z‖ < r),
      u z = (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ) := by
    intro r hr0 hr1 z hz
    have h1 := (hu_harm.mono (closedBall_subset_ball hr1)).circleAverage_poissonKernel_smul
      (mem_ball_zero_iff.mpr hz)
    rw [← h1, Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le h2pi_pos.le]
    rfl
  -- Step 1: For each i and η > 0, the mass of u near ζ i vanishes as δ → 0 and r → 1⁻
  have hmass_small : ∀ (i : Fin m) {η : ℝ}, 0 < η →
      ∃ δ > 0, ∃ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₁ 1,
        (2 * Real.pi)⁻¹ * ∫ θ in {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | ‖circleMap 0 1 θ - ζ i‖ < δ},
          u (circleMap 0 r θ) ≤ η := by
    intro i η hη
    by_contra hnot
    push Not at hnot
    -- Deduce u z ≥ (η / 8) * (1 - ‖z‖^2) / ‖ζ i - z‖^2 for EVERY z ∈ ball 0 1
    have hlow_all : ∀ z ∈ ball (0 : ℂ) 1,
        (η / 8) * ((1 - ‖z‖ ^ 2) / ‖ζ i - z‖ ^ 2) ≤ u z := by
      intro z hz
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hζz_pos : 0 < ‖ζ i - z‖ := norm_sub_pos_iff.mpr fun h ↦ by
        rw [← h, hζ i] at hz_lt; exact lt_irrefl 1 hz_lt
      have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      set δ : ℝ := min (‖ζ i - z‖ / 4) ((1 - ‖z‖ ^ 2) / 8)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      set r₁ : ℝ := max (max (1 / 2) ‖z‖) (1 - δ)
      have hr₁_mem : r₁ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)),
          max_lt (max_lt (by norm_num) hz_lt) (by linarith)⟩
      obtain ⟨r, hr_mem, hmass_gt⟩ := hnot δ hδ_pos r₁ hr₁_mem
      have hr0 : 0 < r := hr₁_mem.1.trans hr_mem.1
      have hr_gt_z : ‖z‖ < r := (le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hr_mem.1
      have hr_gt_1δ : 1 - δ < r := (le_max_right _ _).trans_lt hr_mem.1
      let E : Set ℝ := {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | ‖circleMap 0 1 θ - ζ i‖ < δ}
      have hE_meas : MeasurableSet E :=
        measurableSet_Ioc.inter (isOpen_lt ((continuous_circleMap 0 1).sub continuous_const).norm
          continuous_const).measurableSet
      have hE_sub : E ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun _ h ↦ h.1
      have hcont_u : Continuous (fun θ : ℝ ↦ u (circleMap 0 r θ)) :=
        hu_cts.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr_mem.2
      have hcont_K : Continuous (fun θ : ℝ ↦ poissonKernel 0 z (circleMap 0 r θ)) :=
        (TauCeti.continuousOn_poissonKernel (c := 0) (w := z) (s := sphere (0 : ℂ) r) fun h ↦
          hr_gt_z.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous (continuous_circleMap 0 r)
          fun θ ↦ by rw [mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_of_pos hr0]
      have hint_all :
          IntegrableOn (fun θ ↦ poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ))
            (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
        (hcont_K.mul hcont_u).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_uE : IntegrableOn (fun θ ↦ u (circleMap 0 r θ)) E volume :=
        (hcont_u.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set hE_sub
      have hK_low : ∀ θ ∈ E, (1 - ‖z‖ ^ 2) / (8 * ‖ζ i - z‖ ^ 2) ≤
          poissonKernel 0 z (circleMap 0 r θ) := fun θ hθ ↦ by
        have hdist_r : ‖circleMap 0 r θ - z‖ ≤ 2 * ‖ζ i - z‖ := by
          have h1 : ‖circleMap 0 r θ - circleMap 0 1 θ‖ = 1 - r := by
            simp only [circleMap, zero_add, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
              mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_neg (by linarith [hr_mem.2] : r - 1 < 0)]
            ring
          have htri1 := norm_sub_le_norm_sub_add_norm_sub (circleMap 0 r θ) (circleMap 0 1 θ) (ζ i)
          have htri2 := norm_sub_le_norm_sub_add_norm_sub (circleMap 0 r θ) (ζ i) z
          have hδ1 : δ ≤ ‖ζ i - z‖ / 4 := min_le_left _ _
          linarith [hθ.2]
        have hnum_ge : (1 - ‖z‖ ^ 2) / 2 ≤ r ^ 2 - ‖z‖ ^ 2 := by
          have hδ2 : δ ≤ (1 - ‖z‖ ^ 2) / 8 := min_le_right _ _
          have h1r2 : 1 - r ^ 2 ≤ 2 * δ := by nlinarith [hr_mem.2]
          linarith
        have hden_pos : 0 < ‖circleMap 0 r θ - z‖ := by
          have htri := norm_sub_norm_le (circleMap 0 r θ) z
          rw [norm_circleMap_zero, abs_of_pos hr0] at htri; linarith
        rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos hr0]
        have hden_sq : ‖circleMap 0 r θ - z‖ ^ 2 ≤ 4 * ‖ζ i - z‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hdist_r 2; nlinarith
        calc (1 - ‖z‖ ^ 2) / (8 * ‖ζ i - z‖ ^ 2)
            = ((1 - ‖z‖ ^ 2) / 2) / (4 * ‖ζ i - z‖ ^ 2) := by ring
          _ ≤ (r ^ 2 - ‖z‖ ^ 2) / ‖circleMap 0 r θ - z‖ ^ 2 :=
              div_le_div₀ (by linarith) hnum_ge (pow_pos hden_pos 2) hden_sq
      have hge1 : ∫ θ in E, ((1 - ‖z‖ ^ 2) / (8 * ‖ζ i - z‖ ^ 2)) * u (circleMap 0 r θ) ≤
          ∫ θ in E, poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ) := by
        refine setIntegral_mono_on (hint_uE.const_mul _) (hint_all.mono_set hE_sub) hE_meas
          fun θ hθ ↦ mul_le_mul_of_nonneg_right (hK_low θ hθ)
            (hu_nn _ (by
              rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr_mem.2))
      have hge2 : ∫ θ in E, poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ) ≤
          ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ) := by
        refine setIntegral_mono_set hint_all (Eventually.of_forall fun θ ↦ ?_)
          (Eventually.of_forall hE_sub)
        refine mul_nonneg (TauCeti.poissonKernel_nonneg ?_)
          (hu_nn _ (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr_mem.2))
        simp [norm_circleMap_zero, abs_of_pos hr0, hr_gt_z.le]
      rw [integral_const_mul] at hge1
      rw [hpois_eq hr0 hr_mem.2 hr_gt_z]
      have hcomb : (2 * Real.pi)⁻¹ * (((1 - ‖z‖ ^ 2) / (8 * ‖ζ i - z‖ ^ 2)) *
          ∫ θ in E, u (circleMap 0 r θ)) ≤
          (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ) :=
        mul_le_mul_of_nonneg_left (hge1.trans hge2) (inv_nonneg.mpr h2pi_pos.le)
      calc (η / 8) * ((1 - ‖z‖ ^ 2) / ‖ζ i - z‖ ^ 2)
          = ((1 - ‖z‖ ^ 2) / (8 * ‖ζ i - z‖ ^ 2)) * η := by ring
        _ ≤ ((1 - ‖z‖ ^ 2) / (8 * ‖ζ i - z‖ ^ 2)) *
            ((2 * Real.pi)⁻¹ * ∫ θ in E, u (circleMap 0 r θ)) :=
            mul_le_mul_of_nonneg_left hmass_gt.le (by positivity)
        _ = (2 * Real.pi)⁻¹ * (((1 - ‖z‖ ^ 2) / (8 * ‖ζ i - z‖ ^ 2)) *
            ∫ θ in E, u (circleMap 0 r θ)) := by ring
        _ ≤ _ := hcomb
    -- Contradict hhoro i (η / 8)
    obtain ⟨z, hz_ball, hz_horo, huz_lt⟩ := hhoro i (η / 8) (by positivity)
    have hlow_z := hlow_all z hz_ball
    have hζz_ne : ‖ζ i - z‖ ≠ 0 := norm_sub_pos_iff.mpr (fun h ↦ by
      have := mem_ball_zero_iff.mp hz_ball; rw [← h, hζ i] at this; exact lt_irrefl 1 this) |>.ne'
    rw [hz_horo, div_self (pow_ne_zero 2 hζz_ne), mul_one] at hlow_z
    linarith
  -- Step 2: Conclude u z ≤ ε for every z ∈ ball 0 1 and ε > 0
  intro z hz
  refine le_antisymm ?_ (hu_nn z hz)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set Mz : ℝ := 4 / (1 - ‖z‖) ^ 2
  have hMz_pos : 0 < Mz := by positivity
  set η : ℝ := ε / (2 * ((m : ℝ) + 1) * Mz)
  have hη_pos : 0 < η := by positivity
  have hchoice : ∀ i : Fin m, ∃ δ > 0, ∃ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₁ 1,
      (2 * Real.pi)⁻¹ * ∫ θ in {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | ‖circleMap 0 1 θ - ζ i‖ < δ},
        u (circleMap 0 r θ) ≤ η := fun i ↦ hmass_small i hη_pos
  choose δ_f hδ_pos r_f hr_mem hmass_f using hchoice
  obtain ⟨δ, hδ_p, hδ_le⟩ : ∃ δ > 0, ∀ i : Fin m, δ ≤ δ_f i := by
    by_cases hm : 0 < m
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hmin⟩ := Finset.univ.exists_min_image δ_f hne
      exact ⟨δ_f i₀, hδ_pos i₀, fun i ↦ hmin i (Finset.mem_univ i)⟩
    · exact ⟨1, zero_lt_one, fun i ↦ False.elim (hm (Fin.pos i))⟩
  obtain ⟨r_max, hr_max_lt1, hr_max_ge⟩ : ∃ r_max < (1 : ℝ), ∀ i : Fin m, r_f i ≤ r_max := by
    by_cases hm : 0 < m
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hmax⟩ := Finset.univ.exists_max_image r_f hne
      exact ⟨r_f i₀, (hr_mem i₀).2, fun i ↦ hmax i (Finset.mem_univ i)⟩
    · exact ⟨0, zero_lt_one, fun i ↦ False.elim (hm (Fin.pos i))⟩
  obtain ⟨r_away, hr_away_mem, haway_bound⟩ := haway (δ / 2) (by positivity) (ε / 2) (by positivity)
  set r_lo : ℝ := max (max ((1 + ‖z‖) / 2) (1 - δ / 2)) (max r_max r_away)
  have hr_lo_lt1 : r_lo < 1 :=
    max_lt (max_lt (by linarith) (by linarith)) (max_lt hr_max_lt1 hr_away_mem.2)
  set r : ℝ := (r_lo + 1) / 2
  have hr_gt_lo : r_lo < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hr_ge_mid : (1 + ‖z‖) / 2 ≤ r :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hr_gt_lo.le
  have hr_gt_z : ‖z‖ < r := by linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hr_gt_z
  have hr_ge_1δ : 1 - δ / 2 ≤ r :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hr_gt_lo.le
  have hr_gt_rf : ∀ i : Fin m, r ∈ Ioo (r_f i) 1 := fun i ↦
    ⟨((hr_max_ge i).trans (le_trans (le_max_left _ _) (le_max_right _ _))).trans_lt hr_gt_lo,
      hr_lt1⟩
  have hr_ge_away : r_away ≤ r :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hr_gt_lo.le
  -- Bound the Poisson kernel by Mz on sphere 0 r
  have hK_le : ∀ θ : ℝ, poissonKernel 0 z (circleMap 0 r θ) ≤ Mz := fun θ ↦ by
    rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos hr_pos]
    have hden_ge : (1 - ‖z‖) / 2 ≤ ‖circleMap 0 r θ - z‖ := by
      have htri := norm_sub_norm_le (circleMap 0 r θ) z
      rw [norm_circleMap_zero, abs_of_pos hr_pos] at htri; linarith
    have hden_sq : ((1 - ‖z‖) / 2) ^ 2 ≤ ‖circleMap 0 r θ - z‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hden_ge 2
    have hnum_le : r ^ 2 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    calc (r ^ 2 - ‖z‖ ^ 2) / ‖circleMap 0 r θ - z‖ ^ 2
        ≤ 1 / ((1 - ‖z‖) / 2) ^ 2 :=
          div_le_div₀ zero_le_one hnum_le (by positivity) hden_sq
      _ = Mz := by dsimp [Mz]; field_simp [sub_ne_zero.mpr hz_lt.ne']; ring
  let E : Fin m → Set ℝ := fun i ↦ {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | ‖circleMap 0 1 θ - ζ i‖ < δ}
  have hE_meas : ∀ i : Fin m, MeasurableSet (E i) := fun i ↦
    measurableSet_Ioc.inter (isOpen_lt ((continuous_circleMap 0 1).sub continuous_const).norm
      continuous_const).measurableSet
  have hcont_u : Continuous (fun θ : ℝ ↦ u (circleMap 0 r θ)) :=
    hu_cts.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr_pos]; exact hr_lt1
  have hcont_K : Continuous (fun θ : ℝ ↦ poissonKernel 0 z (circleMap 0 r θ)) :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (w := z) (s := sphere (0 : ℂ) r) fun h ↦
      hr_gt_z.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous (continuous_circleMap 0 r)
      fun θ ↦ by rw [mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_of_pos hr_pos]
  have hint_lhs : IntegrableOn (fun θ ↦ poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ))
      (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (hcont_K.mul hcont_u).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_K : IntegrableOn (fun θ ↦ (ε / 2) * poissonKernel 0 z (circleMap 0 r θ))
      (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    (continuous_const.mul hcont_K).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_ind : ∀ i : Fin m, IntegrableOn
      ((E i).indicator (fun θ ↦ Mz * u (circleMap 0 r θ))) (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    fun i ↦ ((continuous_const.mul hcont_u).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).indicator (hE_meas i)
  have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ) ≤
        (ε / 2) * poissonKernel 0 z (circleMap 0 r θ) +
          ∑ i : Fin m, (E i).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ := fun θ hθ ↦ by
    have hu_ge0 : 0 ≤ u (circleMap 0 r θ) :=
      hu_nn _ (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr_pos]; exact hr_lt1)
    have hK_ge0 : 0 ≤ poissonKernel 0 z (circleMap 0 r θ) :=
      TauCeti.poissonKernel_nonneg (by simp [norm_circleMap_zero, abs_of_pos hr_pos, hr_gt_z.le])
    have hsum_ge0 : ∀ i : Fin m, 0 ≤ (E i).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ :=
      fun i ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hMz_pos.le hu_ge0) θ
    by_cases hex : ∃ i : Fin m, θ ∈ E i
    · obtain ⟨i₀, hi₀⟩ := hex
      have h1 : poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ) ≤
          (E i₀).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ := by
        rw [Set.indicator_of_mem hi₀]
        exact mul_le_mul_of_nonneg_right (hK_le θ) hu_ge0
      have h2 : (E i₀).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ ≤
          ∑ i : Fin m, (E i).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ :=
        Finset.single_le_sum (fun i _ ↦ hsum_ge0 i) (Finset.mem_univ i₀)
      linarith [mul_nonneg (show (0 : ℝ) ≤ ε / 2 by positivity) hK_ge0]
    · push Not at hex
      have hu_small : u (circleMap 0 r θ) ≤ ε / 2 := by
        refine haway_bound (circleMap 0 r θ)
          (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr_pos]; exact hr_lt1)
          (by rw [norm_circleMap_zero, abs_of_pos hr_pos]; exact hr_ge_away) fun i ↦ ?_
        have hnot_i : δ ≤ ‖circleMap 0 1 θ - ζ i‖ := by
          by_contra hlt; push Not at hlt; exact hex i ⟨hθ, hlt⟩
        have h1 : ‖circleMap 0 1 θ - circleMap 0 r θ‖ = 1 - r := by
          simp only [circleMap, zero_add, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
            mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
        have htri := norm_sub_le_norm_sub_add_norm_sub (circleMap 0 1 θ) (circleMap 0 r θ) (ζ i)
        rw [norm_sub_rev (circleMap 0 r θ) (ζ i)] at htri
        linarith
      have h1 : poissonKernel 0 z (circleMap 0 r θ) * u (circleMap 0 r θ) ≤
          (ε / 2) * poissonKernel 0 z (circleMap 0 r θ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu_small hK_ge0
      have h2 : 0 ≤ ∑ i : Fin m, (E i).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ :=
        Finset.sum_nonneg fun i _ ↦ hsum_ge0 i
      linarith
  have hint_sum : IntegrableOn
      (fun θ ↦ ∑ i : Fin m, (E i).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ)
      (Ioc (0 : ℝ) (2 * Real.pi)) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_ind i
  have hint_le := setIntegral_mono_on hint_lhs (hint_K.add hint_sum) measurableSet_Ioc hpt
  rw [integral_add' hint_K hint_sum,
    integral_finsetSum Finset.univ (fun i _ ↦ hint_ind i),
    integral_const_mul] at hint_le
  -- Compute the Poisson kernel integral = 2π
  have hK_int : (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      poissonKernel 0 z (circleMap 0 r θ) = 1 := by
    have h1 := TauCeti.circleAverage_poissonKernel (c := (0 : ℂ)) (R := r) (w := z)
      (by rw [mem_ball_zero_iff, abs_of_pos hr_pos]; exact hr_gt_z)
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2pi_pos.le] at h1
    exact h1
  -- Bound each indicator integral by Mz * (2π * η)
  have hind_le : ∀ i : Fin m,
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        (E i).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ ≤ Mz * η := fun i ↦ by
    rw [setIntegral_indicator (hE_meas i),
      show Ioc (0 : ℝ) (2 * Real.pi) ∩ E i = E i from Set.inter_eq_right.mpr fun _ h ↦ h.1,
      integral_const_mul]
    have hE_sub_f : E i ⊆ {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | ‖circleMap 0 1 θ - ζ i‖ < δ_f i} :=
      fun θ hθ ↦ ⟨hθ.1, hθ.2.trans_le (hδ_le i)⟩
    have hint_uf : IntegrableOn (fun θ ↦ u (circleMap 0 r θ))
        {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | ‖circleMap 0 1 θ - ζ i‖ < δ_f i} volume :=
      (hcont_u.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set fun _ h ↦ h.1
    have hmono_E : ∫ θ in E i, u (circleMap 0 r θ) ≤
        ∫ θ in {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | ‖circleMap 0 1 θ - ζ i‖ < δ_f i},
          u (circleMap 0 r θ) :=
      setIntegral_mono_set hint_uf (Eventually.of_forall fun θ ↦
        hu_nn _ (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr_pos]; exact hr_lt1))
        (Eventually.of_forall hE_sub_f)
    have hm_i := hmass_f i r (hr_gt_rf i)
    calc (2 * Real.pi)⁻¹ * (Mz * ∫ θ in E i, u (circleMap 0 r θ))
        = Mz * ((2 * Real.pi)⁻¹ * ∫ θ in E i, u (circleMap 0 r θ)) := by ring
      _ ≤ Mz * ((2 * Real.pi)⁻¹ * ∫ θ in {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) |
            ‖circleMap 0 1 θ - ζ i‖ < δ_f i}, u (circleMap 0 r θ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmono_E (inv_nonneg.mpr h2pi_pos.le)) hMz_pos.le
      _ ≤ Mz * η := mul_le_mul_of_nonneg_left hm_i hMz_pos.le
  rw [hpois_eq hr_pos hr_lt1 hr_gt_z]
  have hscaled := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi_pos.le)
  rw [mul_add, ← mul_assoc, mul_comm ((2 * Real.pi)⁻¹) (ε / 2), mul_assoc, hK_int, mul_one,
    Finset.mul_sum] at hscaled
  have hsum_bound : ∑ i : Fin m, (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      (E i).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ ≤ ε / 2 := by
    calc ∑ i : Fin m, (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (E i).indicator (fun θ ↦ Mz * u (circleMap 0 r θ)) θ
        ≤ ∑ _i : Fin m, (Mz * η) := Finset.sum_le_sum fun i _ ↦ hind_le i
      _ = (m : ℝ) * (Mz * η) := by simp
      _ ≤ ((m : ℝ) + 1) * (Mz * η) := by nlinarith [mul_pos hMz_pos hη_pos]
      _ = ε / 2 := by dsimp [η]; field_simp [hMz_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]
  linarith

/-- **No singular inner factor for Stolz-angle Frostman shifts**: for an infinite Blaschke product
$B = B_{u, a}$ whose zeros lie in a finite union of Stolz angles with distinct vertices
$\zeta_1, \dots, \zeta_m \in \partial B(0, 1)$ and aperture $A \ge 1$, and any
$w \in B(0, 1) \setminus \{0\}$, the Frostman shift $B_w$ is itself a Blaschke element (either a
finite Blaschke product or a bundled $\mathbb{N}$-indexed Blaschke product). -/
theorem frostmanShift_isBlaschkeElement_of_stolz (u : Circle) {a : ℕ → ℂ} (ha : IsBlaschkeSeq a)
    {m : ℕ} {ζ : Fin m → ℂ} {A : ℝ} (hζ_inj : Function.Injective ζ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hA : 1 ≤ A) (hcov : ∀ k : ℕ, ∃ i : Fin m, a k ∈ stolzAngle (ζ i) A)
    (w : ball (0 : ℂ) 1) (hw : w.1 ≠ 0) :
    IsBlaschkeElement
      (frostmanShift w (blaschkeSeqHInfty u ha) (norm_blaschkeSeqHInfty_le_one u ha)) := by
  let B := blaschkeSeqHInfty u ha
  have hB_norm : ‖B‖ ≤ 1 := norm_blaschkeSeqHInfty_le_one u ha
  let Bw := frostmanShift w B hB_norm
  have hBw_norm : ‖Bw‖ ≤ 1 := norm_frostmanShift_le_one w B hB_norm
  have hBw_ne : ∃ z₀ : ball (0 : ℂ) 1, Bw.1 z₀ ≠ 0 := by
    refine ⟨⟨a 0, ha.1 0⟩, ?_⟩
    change (frostmanShift w B hB_norm).1 ⟨a 0, ha.1 0⟩ ≠ 0
    rw [coe_frostmanShift_apply]
    have hBa0 : B.1 ⟨a 0, ha.1 0⟩ = 0 :=
      (coe_blaschkeSeqHInfty_eq_zero_iff u ha ⟨a 0, ha.1 0⟩).mpr ⟨0, rfl⟩
    rw [hBa0]; simpa using hw
  have hBw_an : AnalyticOnNhd ℂ (bcfZeroExtend Bw.1) (ball (0 : ℂ) 1) :=
    Bw.2.analyticOnNhd isOpen_ball
  obtain ⟨z₀, hz₀⟩ := hBw_ne
  -- Helper proving Re L = 0 whenever F = C * exp L with ‖C‖ ≤ 1 and Re L ≤ 0
  have hre_vanish : ∀ {C_map : ℂ → ℂ} {L : ℂ → ℂ},
      DifferentiableOn ℂ L (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖C_map z‖ ≤ 1) →
      EqOn (bcfZeroExtend Bw.1) (fun z ↦ C_map z * Complex.exp (L z)) (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, (L z).re ≤ 0) →
      ∀ z ∈ ball (0 : ℂ) 1, (L z).re = 0 := by
    intro C_map L hL hC_le1 hfac hre_le
    let u_harm : ℂ → ℝ := fun z ↦ -(L z).re
    have hu_harm : InnerProductSpace.HarmonicOnNhd u_harm (ball (0 : ℂ) 1) :=
      fun z hz ↦ ((hL.analyticOnNhd isOpen_ball) z hz).harmonicAt_re.neg
    have hu_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ u_harm z := fun z hz ↦ neg_nonneg.mpr (hre_le z hz)
    have hu_le_neg_log : ∀ z : ball (0 : ℂ) 1, 0 < ‖Bw.1 z‖ → u_harm z.1 ≤ -Real.log ‖Bw.1 z‖ := by
      intro z hpos
      have h1 : ‖Bw.1 z‖ = ‖C_map z.1‖ * Real.exp (L z.1).re := by
        rw [← bcfZeroExtend_of_mem _ z.2, hfac z.2, norm_mul, Complex.norm_exp]
      have h2 : ‖Bw.1 z‖ ≤ Real.exp (L z.1).re := by
        rw [h1]; exact mul_le_of_le_one_left (Real.exp_pos _).le (hC_le1 z.1 z.2)
      have h3 := Real.log_le_log hpos h2
      rw [Real.log_exp] at h3
      dsimp [u_harm]; linarith
    have haway : ∀ δ > 0, ∀ ε > 0, ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1,
        r₀ ≤ ‖z‖ → (∀ i : Fin m, δ ≤ ‖ζ i - z‖) → u_harm z ≤ ε := fun δ hδ ε hε ↦ by
      set ε' : ℝ := 1 - Real.exp (-ε)
      have hε'_pos : 0 < ε' := by
        dsimp [ε']; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)]
      obtain ⟨r₀, hr₀, hgt⟩ :=
        exists_norm_frostmanShift_gt_away_from_vertices ha hζ hA hcov w hδ hε'_pos
      refine ⟨r₀, hr₀, fun z hz hzn hdist ↦ ?_⟩
      have hBw_gt := hgt ⟨z, hz⟩ hzn hdist
      have hpos : 0 < ‖Bw.1 ⟨z, hz⟩‖ :=
        lt_trans (by dsimp [ε']; linarith [Real.exp_pos (-ε)]) hBw_gt
      have hlog := Real.log_le_log (Real.exp_pos (-ε))
        (by dsimp [ε'] at hBw_gt; linarith : Real.exp (-ε) ≤ ‖Bw.1 ⟨z, hz⟩‖)
      rw [Real.log_exp] at hlog
      linarith [hu_le_neg_log ⟨z, hz⟩ hpos]
    have hhoro : ∀ i : Fin m, ∀ ε > 0, ∃ z ∈ ball (0 : ℂ) 1,
        1 - ‖z‖ ^ 2 = ‖ζ i - z‖ ^ 2 ∧ u_harm z < ε := fun i ε hε ↦ by
      set ε' : ℝ := 1 - Real.exp (-ε)
      have hε'_pos : 0 < ε' := by
        dsimp [ε']; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)]
      obtain ⟨z, hz_horo, hgt⟩ :=
        exists_horocycle_norm_frostmanShift_gt ha hζ_inj hζ hA hcov w i hε'_pos
      have hpos : 0 < ‖Bw.1 z‖ := lt_trans (by dsimp [ε']; linarith [Real.exp_pos (-ε)]) hgt
      have hlog := Real.log_lt_log (Real.exp_pos (-ε))
        (by dsimp [ε'] at hgt; linarith : Real.exp (-ε) < ‖Bw.1 z‖)
      rw [Real.log_exp] at hlog
      exact ⟨z.1, z.2, hz_horo, by linarith [hu_le_neg_log z hpos]⟩
    have hu0 := harmonic_eq_zero_of_away_and_horocycle hu_harm hu_nn hζ haway hhoro
    intro z hz; linarith [hu0 z hz]
  -- Apply exists_blaschke_divisor_eq to Bw
  rcases exists_blaschke_divisor_eq hBw_norm ⟨z₀, hz₀⟩ with
    ⟨A', hA', hdiv⟩ | ⟨z, hz, hdiv⟩
  · have hC_an : AnalyticOnNhd ℂ (blaschkeProduct 1 A') (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_blaschkeProduct 1 hA').1.analyticOnNhd isOpen_ball
    obtain ⟨w₀, hw₀⟩ := IsBlaschkeElement.exists_apply_ne_zero
      (B := finiteBlaschkeHInfty 1 hA') (Or.inl ⟨1, A', hA', rfl⟩)
    obtain ⟨L, hL, hfac⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
      ((convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self zero_lt_one⟩) isOpen_ball
      hBw_an hC_an ⟨z₀.1, z₀.2, by rwa [bcfZeroExtend_of_mem _ z₀.2]⟩ ⟨w₀.1, w₀.2, hw₀⟩ hdiv
    have hre_le := re_le_zero_of_eqOn_blaschkeProduct_mul_exp hBw_norm hA' hL hfac
    have hre_0 := hre_vanish hL (fun y hy ↦
      (BoundedContinuousFunction.norm_coe_le_norm (finiteBlaschkeHInfty 1 hA').1 ⟨y, hy⟩).trans
        (isInnerElement_finiteBlaschkeHInfty 1 hA').norm_le_one) hfac hre_le
    obtain ⟨u₀, hu₀⟩ := exists_circle_eqOn_exp_of_re_eq_zero hL hre_0
    refine Or.inl ⟨u₀, A', hA', Subtype.ext ?_⟩
    ext y
    have h1 := hfac y.2
    dsimp only at h1
    rw [bcfZeroExtend_of_mem _ y.2, hu₀ y.1 y.2] at h1
    change Bw.1 y = blaschkeProduct u₀ A' y.1
    rw [h1, blaschkeProduct_def, blaschkeProduct_def, Circle.coe_one, one_mul, mul_comm]
  · have hC_an : AnalyticOnNhd ℂ (blaschkeSeqMap 1 z) (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_blaschkeSeqMap 1 hz).1.analyticOnNhd isOpen_ball
    obtain ⟨w₀, hw₀⟩ := IsBlaschkeElement.exists_apply_ne_zero
      (B := blaschkeSeqHInfty 1 hz) (Or.inr ⟨1, z, hz, rfl⟩)
    obtain ⟨L, hL, hfac⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
      ((convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self zero_lt_one⟩) isOpen_ball
      hBw_an hC_an ⟨z₀.1, z₀.2, by rwa [bcfZeroExtend_of_mem _ z₀.2]⟩ ⟨w₀.1, w₀.2, hw₀⟩ hdiv
    have hre_le := re_le_zero_of_eqOn_blaschkeSeqMap_mul_exp hBw_norm hz hL hfac
    have hre_0 := hre_vanish hL (fun y hy ↦
      (BoundedContinuousFunction.norm_coe_le_norm (blaschkeSeqHInfty 1 hz).1 ⟨y, hy⟩).trans
        (norm_blaschkeSeqHInfty_le_one 1 hz)) hfac hre_le
    obtain ⟨u₀, hu₀⟩ := exists_circle_eqOn_exp_of_re_eq_zero hL hre_0
    refine Or.inr ⟨u₀, z, hz, Subtype.ext ?_⟩
    ext y
    have h1 := hfac y.2
    dsimp only at h1
    rw [bcfZeroExtend_of_mem _ y.2, hu₀ y.1 y.2] at h1
    change Bw.1 y = blaschkeSeqMap u₀ z y.1
    rw [h1, blaschkeSeqMap_def, blaschkeSeqMap_def, Circle.coe_one, one_mul, mul_comm]

end PoissonHorocycleVanishing

end Complex

end
