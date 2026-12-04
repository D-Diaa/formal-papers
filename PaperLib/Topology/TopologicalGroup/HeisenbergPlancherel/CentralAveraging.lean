module

public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import PaperLib.Topology.TopologicalGroup.HeisenbergPlancherel.GaussianTwisted
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conjugation Averaging and Central Fourier Vanishing on the Heisenberg Group

This module establishes a uniform second-order integration-by-parts decay bound for the
Gaussian-regularized conjugation-averaged kernels on `HeisenbergGroupN 1`, and proves that if
`z * gaussianTwistedOp π φ = 0` for every frequency profile `φ` compactly supported away from zero,
then the central one-parameter subgroup action `τ ↦ z (π (0, 0, τ) v)` annihilates the inverse
Fourier transform of every such profile.

## Main declarations

- `PaperLib.HeisenbergGroupN.central_fourier_vanishing_of_gaussianTwistedOp_zero`: vanishing of
  central Fourier integrals against `τ ↦ z (π ⟨0, 0, τ⟩ v)` whenever
  `z * gaussianTwistedOp π φ = 0` for all `IsCompactAwayFromZero φ`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

namespace PaperLib.HeisenbergGroupN

open _root_.HeisenbergGroupN

section CentralAveraging

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_rep_apply_avg {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (η : HeisenbergGroupN 1) (v : H) : ‖π η v‖ = ‖v‖ := by
  rw [← hπ.coe_toLinearIsometryEquiv η]
  exact (hπ.toLinearIsometryEquiv η).norm_map v

private lemma hasCompactSupport_of_deriv_avg {f f' : ℝ → ℂ} (hf : HasCompactSupport f)
    (hd : ∀ x, HasDerivAt f (f' x) x) : HasCompactSupport f' := by
  refine hf.of_isClosed_subset (isClosed_tsupport f') (closure_minimal ?_ (isClosed_tsupport f))
  intro x hx
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hd0 : HasDerivAt f 0 x := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hzero
  exact hx ((hd x).unique hd0)

private lemma conj_by_horizontal (a b x y τ : ℝ) :
    let p : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 a, EuclideanSpace.single 0 b, 0⟩
    let η : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 x, EuclideanSpace.single 0 y, τ⟩
    p * η * p⁻¹ =
      ⟨EuclideanSpace.single 0 x, EuclideanSpace.single 0 y, τ + 4 * (a * y - b * x)⟩ := by
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin 1), inner ℝ u v = u 0 * v 0 := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [mul_comm]
  ext i
  · fin_cases i; simp
  · fin_cases i; simp
  · simp only [mul_τ, mul_x, mul_y, inv_x, inv_y, inv_τ, hinner, PiLp.add_apply, PiLp.neg_apply,
      PiLp.single_apply, ↓reduceIte]
    ring

private theorem uniform_bound_avgKernel {φ : ℝ → ℂ} (hφ : IsCompactAwayFromZero φ) :
    ∃ (C a : ℝ), 0 ≤ C ∧ 0 < a ∧ ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ (u w τ : ℝ),
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ lam : ℝ, φ lam * (((2 * |lam| : ℝ) : ℂ)) *
            ((Real.exp (-(ε * |lam| + 4 * lam ^ 2) * (u ^ 2 + w ^ 2)) : ℝ) : ℂ) *
            Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (1 + τ ^ 2)⁻¹ * (1 + u ^ 2 + w ^ 2) ^ 2 *
          Real.exp (-4 * a ^ 2 * (u ^ 2 + w ^ 2)) := by
  obtain ⟨_, hφ_supp, _⟩ := (isCompactAwayFromZero_iff φ).mp hφ
  obtain ⟨a, b, ha_pos, _, hab⟩ := hφ.exists_annulus
  let g : ℝ → ℂ := fun lam ↦ φ lam * (((2 * |lam| : ℝ) : ℂ))
  have hg : IsCompactAwayFromZero g := by
    have : g = fun lam ↦ (2 : ℂ) * (φ lam * ((|lam| : ℝ) : ℂ)) := by
      ext lam; dsimp [g]; push_cast; ring
    rw [this]; exact hφ.mul_abs.smul 2
  obtain ⟨hg_cd, hg_supp, hg_zero⟩ := (isCompactAwayFromZero_iff g).mp hg
  have hts_g : tsupport g ⊆ tsupport φ := tsupport_mul_subset_left
  let g' : ℝ → ℂ := deriv g
  let g'' : ℝ → ℂ := deriv g'
  have hg1_cd : ContDiff ℝ ∞ g' := (contDiff_infty_iff_deriv.mp hg_cd).2
  have hg2_cd : ContDiff ℝ ∞ g'' := (contDiff_infty_iff_deriv.mp hg1_cd).2
  have hts_g' : tsupport g' ⊆ tsupport g := tsupport_deriv_subset
  have hts_g'' : tsupport g'' ⊆ tsupport g' := tsupport_deriv_subset
  have hsupp_g' : HasCompactSupport g' :=
    hasCompactSupport_of_deriv_avg hg_supp
      fun x ↦ ((contDiff_infty_iff_deriv.mp hg_cd).1 x).hasDerivAt
  have hsupp_g'' : HasCompactSupport g'' :=
    hasCompactSupport_of_deriv_avg hsupp_g'
      fun x ↦ ((contDiff_infty_iff_deriv.mp hg1_cd).1 x).hasDerivAt
  have hint_g : Integrable (fun lam ↦ ‖g lam‖) :=
    hg_cd.continuous.norm.integrable_of_hasCompactSupport (hg_supp.comp_left norm_zero)
  have hint_g' : Integrable (fun lam ↦ ‖g' lam‖) :=
    hg1_cd.continuous.norm.integrable_of_hasCompactSupport (hsupp_g'.comp_left norm_zero)
  have hint_g'' : Integrable (fun lam ↦ ‖g'' lam‖) :=
    hg2_cd.continuous.norm.integrable_of_hasCompactSupport (hsupp_g''.comp_left norm_zero)
  let B : ℝ := 1 + 8 * b
  have hB_nonneg : 0 ≤ B := by
    have hb_nonneg : 0 ≤ b := by
      by_cases hne : (tsupport φ).Nonempty
      · obtain ⟨lam, hlam⟩ := hne
        exact (abs_nonneg lam).trans (hab lam hlam).2
      · linarith [abs_nonneg b, ha_pos]
    dsimp [B]; linarith
  let M : ℝ := ((1 + B ^ 2 + 8) * ∫ lam, ‖g lam‖) +
    (2 * B * ∫ lam, ‖g' lam‖) + (∫ lam, ‖g'' lam‖)
  have h0g : 0 ≤ ∫ lam, ‖g lam‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h0g' : 0 ≤ ∫ lam, ‖g' lam‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h0g'' : 0 ≤ ∫ lam, ‖g'' lam‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨(2 * Real.pi)⁻¹ * M, a, by positivity, ha_pos, fun ε hε0 hε1 u w τ ↦ ?_⟩
  let r : ℝ := u ^ 2 + w ^ 2
  have hr : 0 ≤ r := by positivity
  let sgn : ℝ → ℂ := fun lam ↦ if 0 < lam then (1 : ℂ) else (-1 : ℂ)
  let e_r : ℝ → ℂ := fun lam ↦ ((Real.exp (-(ε * |lam| + 4 * lam ^ 2) * r) : ℝ) : ℂ)
  let α' : ℝ → ℂ := fun lam ↦ (((ε : ℂ) * sgn lam + 8 * (lam : ℂ)) * (r : ℂ))
  let h : ℝ → ℂ := fun lam ↦ g lam * e_r lam
  let h' : ℝ → ℂ := fun lam ↦ (g' lam - α' lam * g lam) * e_r lam
  let h'' : ℝ → ℂ := fun lam ↦
    (g'' lam - 2 * α' lam * g' lam + (α' lam ^ 2 - (8 * (r : ℂ))) * g lam) * e_r lam
  have hzero_g : g =ᶠ[𝓝 (0 : ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp hg_zero
  have hzero_g' : g' =ᶠ[𝓝 (0 : ℝ)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hg_zero (hts_g' hm)
  have hzero_g'' : g'' =ᶠ[𝓝 (0 : ℝ)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hg_zero (hts_g' (hts_g'' hm))
  have hde_r : ∀ {lam : ℝ}, lam ≠ 0 → HasDerivAt e_r (-α' lam * e_r lam) lam := by
    intro lam hlam
    have habs : HasDerivAt (fun t : ℝ ↦ |t|) (if 0 < lam then 1 else -1) lam := by
      rcases lt_or_gt_of_ne hlam with hlt | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h.le)]
        exact (hasDerivAt_id lam).neg.congr_of_eventuallyEq
          ((isOpen_Iio.eventually_mem hlt).mono fun t ht ↦ abs_of_neg ht)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
        exact (hasDerivAt_id lam).congr_of_eventuallyEq
          ((isOpen_Ioi.eventually_mem hgt).mono fun t ht ↦ abs_of_pos ht)
    have hsq : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * lam) lam := by
      convert ((hasDerivAt_pow 2 lam).const_mul (4 : ℝ)) using 1; ring
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ -(ε * |t| + 4 * t ^ 2) * r)
        (-((ε * (if 0 < lam then (1 : ℝ) else -1) + 8 * lam) * r)) lam := by
      have h1 := (((habs.const_mul ε).add hsq).neg.mul_const r)
      convert h1 using 1
      ring
    have hc := hexp_arg.exp.ofReal_comp
    convert hc using 1
    dsimp [e_r, α', sgn]; split_ifs <;> push_cast <;> ring
  have hd1 : ∀ lam : ℝ, HasDerivAt h (h' lam) lam := by
    intro lam
    by_cases hlam : lam = 0
    · subst hlam
      have hh'0 : h' 0 = 0 := by
        have h0 : g 0 = 0 := hzero_g.eq_of_nhds
        have h0' : g' 0 = 0 := hzero_g'.eq_of_nhds
        simp [h', h0, h0']
      rw [hh'0]
      exact (hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq
        (hzero_g.mono fun t ht ↦ by have ht' : g t = 0 := ht; simp [h, ht'])
    · have hdg : HasDerivAt g (g' lam) lam := ((contDiff_infty_iff_deriv.mp hg_cd).1 lam).hasDerivAt
      convert hdg.mul (hde_r hlam) using 1; dsimp [h']; ring
  have hd2 : ∀ lam : ℝ, HasDerivAt h' (h'' lam) lam := by
    intro lam
    by_cases hlam : lam = 0
    · subst hlam
      have hh''0 : h'' 0 = 0 := by
        have h0 : g 0 = 0 := hzero_g.eq_of_nhds
        have h0' : g' 0 = 0 := hzero_g'.eq_of_nhds
        have h0'' : g'' 0 = 0 := hzero_g''.eq_of_nhds
        simp [h'', h0, h0', h0'']
      rw [hh''0]
      exact (hasDerivAt_const 0 (0 : ℂ)).congr_of_eventuallyEq
        ((hzero_g.and hzero_g').mono fun t ⟨h1, h2⟩ ↦ by
          have h1' : g t = 0 := h1; have h2' : g' t = 0 := h2; simp [h', h1', h2'])
    · have hdg : HasDerivAt g (g' lam) lam := ((contDiff_infty_iff_deriv.mp hg_cd).1 lam).hasDerivAt
      have hdg' : HasDerivAt g' (g'' lam) lam :=
        ((contDiff_infty_iff_deriv.mp hg1_cd).1 lam).hasDerivAt
      have hsgn_const : sgn =ᶠ[𝓝 lam] fun _ ↦ sgn lam := by
        rcases lt_or_gt_of_ne hlam with hlt | hgt
        · exact (isOpen_Iio.eventually_mem hlt).mono fun t ht ↦ by
            have ht' : t < 0 := ht; simp [sgn, not_lt.mpr ht'.le, not_lt.mpr hlt.le]
        · exact (isOpen_Ioi.eventually_mem hgt).mono fun t ht ↦ by
            have ht' : 0 < t := ht; simp only [sgn, ht', hgt, ↓reduceIte]
      have hdsgn : HasDerivAt sgn 0 lam :=
        (hasDerivAt_const lam (sgn lam)).congr_of_eventuallyEq hsgn_const
      have hdα' : HasDerivAt α' (8 * (r : ℂ)) lam := by
        have h1 := ((hasDerivAt_const lam (ε : ℂ)).mul hdsgn).add
          (((hasDerivAt_id lam).ofReal_comp).const_mul (8 : ℂ))
        convert h1.mul_const (r : ℂ) using 1
        · ext y; simp [α']
        · simp
      have hleft : HasDerivAt (fun t ↦ g' t - α' t * g t)
          (g'' lam - (8 * (r : ℂ) * g lam + α' lam * g' lam)) lam :=
        hdg'.sub (hdα'.mul hdg)
      convert hleft.mul (hde_r hlam) using 1
      dsimp [h'']; ring
  have hh_supp : HasCompactSupport h := hg_supp.mul_right
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun lam ↦ (hd1 lam).continuousAt
  have hh'_cont : Continuous h' := continuous_iff_continuousAt.mpr fun lam ↦ (hd2 lam).continuousAt
  have hh''_cont : Continuous h'' := by
    refine continuous_iff_continuousAt.mpr fun lam ↦ ?_
    by_cases hlam : lam = 0
    · subst hlam
      have hzh'' : h'' =ᶠ[𝓝 (0 : ℝ)] 0 :=
        (hzero_g.and (hzero_g'.and hzero_g'')).mono fun t ⟨h1, h2, h3⟩ ↦ by
          have h1' : g t = 0 := h1; have h2' : g' t = 0 := h2; have h3' : g'' t = 0 := h3
          simp [h'', h1', h2', h3']
      exact (continuousAt_const (y := (0 : ℂ))).congr hzh''.symm
    · have hsgn_c : ContinuousAt sgn lam := by
        rcases lt_or_gt_of_ne hlam with hlt | hgt
        · exact (continuousAt_const (y := (-1 : ℂ))).congr
            ((isOpen_Iio.eventually_mem hlt).mono fun t ht ↦ by
              have ht' : t < 0 := ht; simp [sgn, not_lt.mpr ht'.le])
        · exact (continuousAt_const (y := (1 : ℂ))).congr
            ((isOpen_Ioi.eventually_mem hgt).mono fun t ht ↦ by
              have ht' : 0 < t := ht; simp [sgn, ht'])
      have hα'_c : ContinuousAt α' lam :=
        ((continuousAt_const.mul hsgn_c).add
          (continuousAt_const.mul Complex.ofRealCLM.continuous.continuousAt)).mul continuousAt_const
      have he_c : Continuous e_r := by fun_prop
      have hterm1 : ContinuousAt (fun t ↦ 2 * α' t * g' t) lam :=
        (continuousAt_const.mul hα'_c).mul hg1_cd.continuous.continuousAt
      have hterm2 : ContinuousAt (fun t ↦ (α' t ^ 2 - 8 * (r : ℂ)) * g t) lam :=
        ((hα'_c.pow 2).sub continuousAt_const).mul hg_cd.continuous.continuousAt
      exact ((hg2_cd.continuous.continuousAt.sub hterm1).add hterm2).mul he_c.continuousAt
  have hibp := norm_integral_mul_cexp_le_ibp hh_supp hd1 hd2 hh_cont hh'_cont hh''_cont τ
  have hexp_bound : ∀ lam : ℝ, lam ∈ tsupport φ → ‖e_r lam‖ ≤ Real.exp (-4 * a ^ 2 * r) := by
    intro lam hlam
    have hne : ‖e_r lam‖ = Real.exp (-(ε * |lam| + 4 * lam ^ 2) * r) := by
      dsimp [e_r]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [hne]
    have hsq : a ^ 2 ≤ lam ^ 2 := by
      rw [← sq_abs lam]
      exact sq_le_sq' (by linarith [abs_nonneg lam]) (hab lam hlam).1
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hε0 (abs_nonneg lam), hr, hsq])
  have hα'_bound : ∀ lam : ℝ, lam ∈ tsupport φ → ‖α' lam‖ ≤ B * r := by
    intro lam hlam
    have hle : |lam| ≤ b := (hab lam hlam).2
    have hsgn_n : ‖sgn lam‖ = 1 := by dsimp [sgn]; split_ifs <;> simp
    dsimp [α']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    refine mul_le_mul_of_nonneg_right ?_ hr
    calc ‖(ε : ℂ) * sgn lam + 8 * (lam : ℂ)‖
        ≤ ‖(ε : ℂ) * sgn lam‖ + ‖8 * (lam : ℂ)‖ := norm_add_le _ _
      _ = ε + 8 * |lam| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hε0, hsgn_n, mul_one, show ‖(8 : ℂ)‖ = 8 by norm_num,
            Real.norm_eq_abs]
      _ ≤ B := by dsimp [B]; linarith
  have hnorm_h : ∀ lam : ℝ, ‖h lam‖ ≤ ‖g lam‖ * Real.exp (-4 * a ^ 2 * r) := fun lam ↦ by
    by_cases hg0 : g lam = 0
    · simp [h, hg0]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hexp_bound lam (hts_g (subset_tsupport _ hg0)))
        (norm_nonneg _)
  have hnorm_h'' : ∀ lam : ℝ, ‖h'' lam‖ ≤
      (‖g'' lam‖ + 2 * B * r * ‖g' lam‖ + ((B * r) ^ 2 + 8 * r) * ‖g lam‖) *
        Real.exp (-4 * a ^ 2 * r) := fun lam ↦ by
    by_cases hall : g lam = 0 ∧ g' lam = 0 ∧ g'' lam = 0
    · rcases hall with ⟨h1, h2, h3⟩; simp [h'', h1, h2, h3]
    · have hmem : lam ∈ tsupport φ := by
        by_contra hnot
        exact hall ⟨by by_contra h0; exact hnot (hts_g (subset_tsupport _ h0)),
          by by_contra h0; exact hnot (hts_g (hts_g' (subset_tsupport _ h0))),
          by by_contra h0; exact hnot (hts_g (hts_g' (hts_g'' (subset_tsupport _ h0))))⟩
      have hαb := hα'_bound lam hmem
      rw [norm_mul]
      have htri : ‖g'' lam - 2 * α' lam * g' lam + (α' lam ^ 2 - 8 * (r : ℂ)) * g lam‖ ≤
          ‖g'' lam‖ + 2 * B * r * ‖g' lam‖ + ((B * r) ^ 2 + 8 * r) * ‖g lam‖ := by
        have h1 : ‖2 * α' lam * g' lam‖ ≤ 2 * B * r * ‖g' lam‖ := by
          rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          nlinarith [norm_nonneg (g' lam)]
        have h2 : ‖(α' lam ^ 2 - 8 * (r : ℂ)) * g lam‖ ≤ ((B * r) ^ 2 + 8 * r) * ‖g lam‖ := by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖α' lam ^ 2 - 8 * (r : ℂ)‖
              ≤ ‖α' lam ^ 2‖ + ‖8 * (r : ℂ)‖ := norm_sub_le _ _
            _ = ‖α' lam‖ ^ 2 + 8 * r := by
                rw [norm_pow, norm_mul (8 : ℂ), Complex.norm_real, Real.norm_of_nonneg hr,
                  show ‖(8 : ℂ)‖ = 8 by norm_num]
            _ ≤ (B * r) ^ 2 + 8 * r := by gcongr
        calc ‖g'' lam - 2 * α' lam * g' lam + (α' lam ^ 2 - 8 * (r : ℂ)) * g lam‖
            ≤ ‖g'' lam - 2 * α' lam * g' lam‖ + ‖(α' lam ^ 2 - 8 * (r : ℂ)) * g lam‖ :=
              norm_add_le _ _
          _ ≤ (‖g'' lam‖ + ‖2 * α' lam * g' lam‖) + ‖(α' lam ^ 2 - 8 * (r : ℂ)) * g lam‖ := by
              gcongr; exact norm_sub_le _ _
          _ ≤ ‖g'' lam‖ + 2 * B * r * ‖g' lam‖ + ((B * r) ^ 2 + 8 * r) * ‖g lam‖ := by linarith
      exact mul_le_mul htri (hexp_bound lam hmem) (norm_nonneg _) (by positivity)
  have hsupp_h'' : HasCompactSupport h'' := by
    refine hφ_supp.of_isClosed_subset (isClosed_tsupport h'')
      (closure_minimal ?_ (isClosed_tsupport φ))
    intro lam hne; by_contra hnot
    have h1 : g lam = 0 := by by_contra h0; exact hnot (hts_g (subset_tsupport _ h0))
    have h2 : g' lam = 0 := by by_contra h0; exact hnot (hts_g (hts_g' (subset_tsupport _ h0)))
    have h3 : g'' lam = 0 := by
      by_contra h0; exact hnot (hts_g (hts_g' (hts_g'' (subset_tsupport _ h0))))
    exact hne (by simp [h'', h1, h2, h3])
  have hint_h_n : Integrable (fun lam ↦ ‖h lam‖) :=
    hh_cont.norm.integrable_of_hasCompactSupport (hh_supp.comp_left norm_zero)
  have hint_h''_n : Integrable (fun lam ↦ ‖h'' lam‖) :=
    hh''_cont.norm.integrable_of_hasCompactSupport (hsupp_h''.comp_left norm_zero)
  have hI0 : ∫ lam, ‖h lam‖ ≤ (∫ lam, ‖g lam‖) * Real.exp (-4 * a ^ 2 * r) := by
    rw [← integral_mul_const]; exact integral_mono hint_h_n (hint_g.mul_const _) hnorm_h
  have hI2 : ∫ lam, ‖h'' lam‖ ≤
      ((∫ lam, ‖g'' lam‖) + 2 * B * r * (∫ lam, ‖g' lam‖) +
        ((B * r) ^ 2 + 8 * r) * (∫ lam, ‖g lam‖)) * Real.exp (-4 * a ^ 2 * r) := by
    have hsum1 : Integrable (fun lam ↦ ‖g'' lam‖ + 2 * B * r * ‖g' lam‖) :=
      hint_g''.add (hint_g'.const_mul _)
    have hsum2 : Integrable (fun lam ↦
        (‖g'' lam‖ + 2 * B * r * ‖g' lam‖) + ((B * r) ^ 2 + 8 * r) * ‖g lam‖) :=
      hsum1.add (hint_g.const_mul _)
    calc ∫ lam, ‖h'' lam‖
        ≤ ∫ lam, ((‖g'' lam‖ + 2 * B * r * ‖g' lam‖) + ((B * r) ^ 2 + 8 * r) * ‖g lam‖) *
            Real.exp (-4 * a ^ 2 * r) := integral_mono hint_h''_n (hsum2.mul_const _) hnorm_h''
      _ = (∫ lam, ((‖g'' lam‖ + 2 * B * r * ‖g' lam‖) + ((B * r) ^ 2 + 8 * r) * ‖g lam‖)) *
            Real.exp (-4 * a ^ 2 * r) := integral_mul_const _ _
      _ = ((∫ lam, ‖g'' lam‖) + 2 * B * r * (∫ lam, ‖g' lam‖) +
            ((B * r) ^ 2 + 8 * r) * (∫ lam, ‖g lam‖)) * Real.exp (-4 * a ^ 2 * r) := by
          rw [integral_add hsum1 (hint_g.const_mul _),
            integral_add hint_g'' (hint_g'.const_mul _), integral_const_mul, integral_const_mul]
  have hpoly : (∫ lam, ‖g lam‖) + ((∫ lam, ‖g'' lam‖) + 2 * B * r * (∫ lam, ‖g' lam‖) +
      ((B * r) ^ 2 + 8 * r) * (∫ lam, ‖g lam‖)) ≤ M * (1 + r) ^ 2 := by
    have hr1 : 1 ≤ (1 + r) ^ 2 := by nlinarith
    have hrr : r ≤ (1 + r) ^ 2 := by nlinarith
    have hrr2 : r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
    have hc1 : 1 + (B * r) ^ 2 + 8 * r ≤ (1 + B ^ 2 + 8) * (1 + r) ^ 2 := by
      have : (B * r) ^ 2 ≤ B ^ 2 * (1 + r) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hrr2 (sq_nonneg B)
      linarith
    have hc2 : 2 * B * r ≤ 2 * B * (1 + r) ^ 2 :=
      mul_le_mul_of_nonneg_left hrr (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hc1 h0g
    have h2 := mul_le_mul_of_nonneg_right hc2 h0g'
    have h3 := mul_le_mul_of_nonneg_left hr1 h0g''
    dsimp [M]; linarith
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_le : (∫ lam, ‖h lam‖) + (∫ lam, ‖h'' lam‖) ≤
      M * (1 + r) ^ 2 * Real.exp (-4 * a ^ 2 * r) := by
    calc (∫ lam, ‖h lam‖) + ∫ lam, ‖h'' lam‖
        ≤ ((∫ lam, ‖g lam‖) + ((∫ lam, ‖g'' lam‖) + 2 * B * r * (∫ lam, ‖g' lam‖) +
            ((B * r) ^ 2 + 8 * r) * (∫ lam, ‖g lam‖))) * Real.exp (-4 * a ^ 2 * r) := by
          linarith [hI0, hI2]
      _ ≤ M * (1 + r) ^ 2 * Real.exp (-4 * a ^ 2 * r) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
  have hstep := hibp.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have hfinal := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  calc (2 * Real.pi)⁻¹ * ‖∫ lam, φ lam * ((2 * |lam| : ℝ) : ℂ) * e_r lam *
          Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * ((1 + τ ^ 2)⁻¹ * (M * (1 + r) ^ 2 * Real.exp (-4 * a ^ 2 * r))) := by
        simpa [h, g, e_r, mul_assoc] using hfinal
    _ = (2 * Real.pi)⁻¹ * M * (1 + τ ^ 2)⁻¹ * (1 + u ^ 2 + w ^ 2) ^ 2 *
          Real.exp (-4 * a ^ 2 * (u ^ 2 + w ^ 2)) := by dsimp [r]; ring

private theorem integrable_dom_triple {C c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦
      C * (1 + p.2.2 ^ 2)⁻¹ * (1 + p.1 ^ 2 + p.2.1 ^ 2) ^ 2 *
        Real.exp (-c * (p.1 ^ 2 + p.2.1 ^ 2))) volume := by
  have hpow : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ (2 * m) * Real.exp (-c * x ^ 2)) := fun m ↦ by
    have hm : (-1 : ℝ) < ((2 * m : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)]
    have h := integrable_rpow_mul_exp_neg_mul_sq hc hm
    refine h.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_pow, Real.norm_eq_abs,
      Real.rpow_natCast, pow_mul, pow_mul, sq_abs]
  have hterm : ∀ i j : ℕ, Integrable (fun p : ℝ × ℝ × ℝ ↦
      (p.1 ^ (2 * i) * Real.exp (-c * p.1 ^ 2)) *
        ((p.2.1 ^ (2 * j) * Real.exp (-c * p.2.1 ^ 2)) * (1 + p.2.2 ^ 2)⁻¹)) volume := fun i j ↦
    (hpow i).mul_prod ((hpow j).mul_prod integrable_inv_one_add_sq)
  have hsum := ((((((hterm 0 0).add ((hterm 1 0).const_mul 2)).add
    ((hterm 0 1).const_mul 2)).add (hterm 2 0)).add ((hterm 1 1).const_mul 2)).add
    (hterm 0 2)).const_mul C
  refine hsum.congr (Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply]
  have hexp : Real.exp (-c * (p.1 ^ 2 + p.2.1 ^ 2)) =
      Real.exp (-c * p.1 ^ 2) * Real.exp (-c * p.2.1 ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- If a central projection `z` in `π(HeisenbergGroupN 1)''` annihilates every frequency-localized
Gaussian twisted operator `gaussianTwistedOp π φ` (`IsCompactAwayFromZero φ`), then the central
action `τ ↦ z (π ⟨0, 0, τ⟩ v)` annihilates the inverse Fourier transform of every
`IsCompactAwayFromZero ψ`. -/
theorem central_fourier_vanishing_of_gaussianTwistedOp_zero
    {π : ContRepresentation ℂ (HeisenbergGroupN 1) H}
    (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {z : VonNeumannAlgebra.adjoin (Set.range fun g : HeisenbergGroupN 1 ↦ (π g : H →L[ℂ] H))}
    (hzc : VonNeumannAlgebra.IsCentralProjection z)
    (hvan : ∀ φ : ℝ → ℂ, IsCompactAwayFromZero φ → z.1 * gaussianTwistedOp π φ = 0)
    {ψ : ℝ → ℂ} (hψ : IsCompactAwayFromZero ψ) (v : H) :
    ∫ τ : ℝ, (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ lam : ℝ, ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) •
        z.1 (π ⟨0, 0, τ⟩ v) = 0 := by
  let φ : ℝ → ℂ := fun lam ↦ (((2 * |lam| / Real.pi : ℝ) : ℂ)) * ψ lam
  have hφ : IsCompactAwayFromZero φ := by
    have : φ = fun lam ↦ ((2 / Real.pi : ℝ) : ℂ) * (ψ lam * ((|lam| : ℝ) : ℂ)) := by
      ext lam; dsimp [φ]; push_cast; ring
    rw [this]; exact hψ.mul_abs.smul _
  obtain ⟨_, _, hψ_zero⟩ := (isCompactAwayFromZero_iff ψ).mp hψ
  obtain ⟨hφ_cd, hφ_supp, _⟩ := (isCompactAwayFromZero_iff φ).mp hφ
  have hz_rep : ∀ g : HeisenbergGroupN 1, z.1 * (π g : H →L[ℂ] H) = (π g : H →L[ℂ] H) * z.1 :=
    fun g ↦ congrArg Subtype.val
      (hzc.2 ⟨π g, VonNeumannAlgebra.subset_adjoin _ ⟨g, rfl⟩⟩)
  let G : ℝ → ℝ → ℝ → ℝ → ℂ := fun ε u w τ ↦
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ lam : ℝ, φ lam * (((2 * |lam| : ℝ) : ℂ)) *
        ((Real.exp (-(ε * |lam| + 4 * lam ^ 2) * (u ^ 2 + w ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)
  have hsingle : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
    have h : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
        fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext r i; fin_cases i; simp
    rw [h]; exact continuous_id.smul continuous_const
  have hstep_eps : ∀ ε : ℝ, 0 < ε →
      ∫ p : ℝ × ℝ × ℝ, G ε p.1 p.2.1 p.2.2 •
        z.1 (π ⟨EuclideanSpace.single 0 (Real.sqrt ε * p.1),
          EuclideanSpace.single 0 (Real.sqrt ε * p.2.1), p.2.2⟩ v) = 0 := by
    intro ε hε
    have hconj_zero : ∀ ab : ℝ × ℝ,
        ∫ p : ℝ × ℝ × ℝ,
          gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
            p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)⟩ •
            z.1 (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ v) = 0 := by
      intro ab
      let q : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 ab.1, EuclideanSpace.single 0 ab.2, 0⟩
      have h0 : (π q : H →L[ℂ] H) (z.1 (gaussianTwistedOp π φ (π q⁻¹ v))) = 0 := by
        have hv0 := congrArg (fun T : H →L[ℂ] H ↦ T (π q⁻¹ v)) (hvan φ hφ)
        change z.1 (gaussianTwistedOp π φ (π q⁻¹ v)) = 0 at hv0
        rw [hv0, map_zero]
      have hcomm : (π q : H →L[ℂ] H) (z.1 (gaussianTwistedOp π φ (π q⁻¹ v))) =
          z.1 ((π q : H →L[ℂ] H) (gaussianTwistedOp π φ (π q⁻¹ v))) :=
        (congrArg (fun T : H →L[ℂ] H ↦ T (gaussianTwistedOp π φ (π q⁻¹ v))) (hz_rep q)).symm
      rw [hcomm, gaussianTwistedOp_apply hπ hcont hφ] at h0
      have hint_η : Integrable (fun η : HeisenbergGroupN 1 ↦
          gaussianTwistedKernel φ η • π η (π q⁻¹ v)) volume := by
        have hmeas : AEStronglyMeasurable (fun η : HeisenbergGroupN 1 ↦
            gaussianTwistedKernel φ η • π η (π q⁻¹ v)) volume :=
          (continuous_gaussianTwistedKernel hφ).aestronglyMeasurable.smul
            (hcont (π q⁻¹ v)).aestronglyMeasurable
        refine ((integrable_gaussianTwistedKernel hφ).norm.mul_const ‖π q⁻¹ v‖).mono' hmeas
          (Eventually.of_forall fun η ↦ ?_)
        rw [norm_smul, norm_rep_apply_avg hπ]
      change (z.1 * (π q : H →L[ℂ] H))
        (∫ η : HeisenbergGroupN 1, gaussianTwistedKernel φ η • π η (π q⁻¹ v)) = 0 at h0
      rw [← (z.1 * (π q : H →L[ℂ] H)).integral_comp_comm hint_η] at h0
      rw [integral_heisenbergOne_eq_prod] at h0
      have hrewrite : (∫ p : ℝ × ℝ × ℝ,
          (z.1 * (π q : H →L[ℂ] H))
            (gaussianTwistedKernel φ
              ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ •
              π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ (π q⁻¹ v))) =
          ∫ p : ℝ × ℝ × ℝ,
            gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
              p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)⟩ •
              z.1 (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ v) := by
        have hmp : MeasurePreserving
            (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)))
            volume volume := by
          have hskew : MeasurePreserving
              (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.2 - 4 * (ab.1 * q.1.2 - ab.2 * q.1.1)))
              volume volume := by
            rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
            exact MeasurePreserving.skew_product
              (g := fun (r : ℝ × ℝ) (t : ℝ) ↦ t - 4 * (ab.1 * r.2 - ab.2 * r.1))
              (MeasurePreserving.id volume) (by fun_prop)
              (Eventually.of_forall fun r ↦
                (measurePreserving_sub_right volume (4 * (ab.1 * r.2 - ab.2 * r.1))).map_eq)
          exact volume_preserving_prodAssoc.comp (hskew.comp volume_preserving_prodAssoc.symm)
        let hme : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
          { toFun := fun p ↦ (p.1, p.2.1, p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1))
            invFun := fun p ↦ (p.1, p.2.1, p.2.2 + 4 * (ab.1 * p.2.1 - ab.2 * p.1))
            left_inv := fun p ↦ Prod.ext rfl (Prod.ext rfl (by ring))
            right_inv := fun p ↦ Prod.ext rfl (Prod.ext rfl (by ring))
            measurable_toFun := by dsimp; fun_prop
            measurable_invFun := by dsimp; fun_prop }
        have hmp' : MeasurePreserving hme volume volume := hmp
        rw [← hmp'.integral_comp']
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp [hme]
        rw [map_smul]
        congr 1
        change z.1 (π q (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
          p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)⟩ (π q⁻¹ v))) = _
        have hmul : π q (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
            p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)⟩ (π q⁻¹ v)) =
            π (q * ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
              p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)⟩ * q⁻¹) v := by
          rw [map_mul, map_mul]; rfl
        rw [hmul, conj_by_horizontal]
        have hτ : p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1) + 4 * (ab.1 * p.2.1 - ab.2 * p.1) =
            p.2.2 := by ring
        rw [hτ]
      rw [← hrewrite]; exact h0
    have havg0 : ∫ ab : ℝ × ℝ, Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) •
        ∫ p : ℝ × ℝ × ℝ,
          gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
            p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)⟩ •
            z.1 (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ v) = 0 := by
      simp_rw [hconj_zero, smul_zero, integral_zero]
    have hjoint_abp : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        (Real.exp (-ε * (q.1.1 ^ 2 + q.1.2 ^ 2)) •
          gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 q.2.1, EuclideanSpace.single 0 q.2.2.1,
            q.2.2.2 - 4 * (q.1.1 * q.2.2.1 - q.1.2 * q.2.1)⟩) •
          z.1 (π ⟨EuclideanSpace.single 0 q.2.1, EuclideanSpace.single 0 q.2.2.1, q.2.2.2⟩ v))
        volume := by
      have hcont_map : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          (Real.exp (-ε * (q.1.1 ^ 2 + q.1.2 ^ 2)) •
            gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 q.2.1, EuclideanSpace.single 0 q.2.2.1,
              q.2.2.2 - 4 * (q.1.1 * q.2.2.1 - q.1.2 * q.2.1)⟩) •
            z.1 (π ⟨EuclideanSpace.single 0 q.2.1, EuclideanSpace.single 0 q.2.2.1,
              q.2.2.2⟩ v)) := by
        have hK_c : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
            gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 q.2.1, EuclideanSpace.single 0 q.2.2.1,
              q.2.2.2 - 4 * (q.1.1 * q.2.2.1 - q.1.2 * q.2.1)⟩) :=
          (continuous_gaussianTwistedKernel hφ).comp (homeomorphProd.symm.continuous.comp
            ((hsingle.comp (continuous_fst.comp continuous_snd)).prodMk
              ((hsingle.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
                (by fun_prop))))
        have hrep_c : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
            z.1 (π ⟨EuclideanSpace.single 0 q.2.1, EuclideanSpace.single 0 q.2.2.1, q.2.2.2⟩ v)) :=
          z.1.continuous.comp ((hcont v).comp (homeomorphProd.symm.continuous.comp
            ((hsingle.comp (continuous_fst.comp continuous_snd)).prodMk
              ((hsingle.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
                (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
        exact (((by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
            Real.exp (-ε * (q.1.1 ^ 2 + q.1.2 ^ 2))).smul hK_c)).smul hrep_c
      have hdom : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          (Real.exp (-ε * (q.1.1 ^ 2 + q.1.2 ^ 2)) *
            ‖gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 q.2.1,
              EuclideanSpace.single 0 q.2.2.1,
              q.2.2.2 - 4 * (q.1.1 * q.2.2.1 - q.1.2 * q.2.1)⟩‖) * (‖z.1‖ * ‖v‖)) volume := by
        have hgauss_ab : Integrable (fun ab : ℝ × ℝ ↦ Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)))
            volume := by
          have h1 := integrable_exp_neg_mul_sq hε
          refine (h1.mul_prod h1).congr (Eventually.of_forall fun ab ↦ ?_)
          dsimp only; rw [← Real.exp_add]; congr 1; ring
        have hK_p : Integrable (fun p : ℝ × ℝ × ℝ ↦
            ‖gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
              p.2.2⟩‖) volume := by
          have h := measurePreserving_measurableEquivRealTriple.symm.integrable_comp_of_integrable
            (integrable_gaussianTwistedKernel hφ).norm
          exact h.congr (Eventually.of_forall fun p ↦ by
            simp only [Function.comp_apply, measurableEquivRealTriple_symm_apply])
        have hshear : MeasurePreserving
            (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
              (q.1, (q.2.1, q.2.2.1, q.2.2.2 - 4 * (q.1.1 * q.2.2.1 - q.1.2 * q.2.1))))
            volume volume := by
          rw [Measure.volume_eq_prod]
          refine MeasurePreserving.skew_product
            (g := fun (ab : ℝ × ℝ) (p : ℝ × ℝ × ℝ) ↦
              (p.1, p.2.1, p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)))
            (MeasurePreserving.id volume) (by fun_prop) (Eventually.of_forall fun ab ↦ ?_)
          have hskew : MeasurePreserving
              (fun r : (ℝ × ℝ) × ℝ ↦ (r.1, r.2 - 4 * (ab.1 * r.1.2 - ab.2 * r.1.1)))
              volume volume := by
            rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
            exact MeasurePreserving.skew_product
              (g := fun (xy : ℝ × ℝ) (t : ℝ) ↦ t - 4 * (ab.1 * xy.2 - ab.2 * xy.1))
              (MeasurePreserving.id volume) (by fun_prop)
              (Eventually.of_forall fun xy ↦
                (measurePreserving_sub_right volume (4 * (ab.1 * xy.2 - ab.2 * xy.1))).map_eq)
          exact (volume_preserving_prodAssoc.comp
            (hskew.comp volume_preserving_prodAssoc.symm)).map_eq
        exact (hshear.integrable_comp_of_integrable (hgauss_ab.mul_prod hK_p)).mul_const _
      refine hdom.mono' hcont_map.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hzv : ‖z.1 (π ⟨EuclideanSpace.single 0 q.2.1, EuclideanSpace.single 0 q.2.2.1,
          q.2.2.2⟩ v)‖ ≤ ‖z.1‖ * ‖v‖ := by
        calc ‖z.1 (π _ v)‖ ≤ ‖z.1‖ * ‖π _ v‖ := z.1.le_opNorm _
          _ = ‖z.1‖ * ‖v‖ := by rw [norm_rep_apply_avg hπ]
      exact mul_le_mul_of_nonneg_left hzv (by positivity)
    have hswap : ∫ p : ℝ × ℝ × ℝ,
        (∫ ab : ℝ × ℝ, Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) •
          gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
            p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)⟩) •
          z.1 (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ v) = 0 := by
      have h1 : (∫ ab : ℝ × ℝ, Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) •
          ∫ p : ℝ × ℝ × ℝ,
            gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
              p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)⟩ •
              z.1 (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ v)) =
          ∫ ab : ℝ × ℝ, ∫ p : ℝ × ℝ × ℝ,
            (Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) •
              gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1,
                p.2.2 - 4 * (ab.1 * p.2.1 - ab.2 * p.1)⟩) •
              z.1 (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ v) := by
        refine integral_congr_ae (Eventually.of_forall fun ab ↦ ?_)
        dsimp only; rw [← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp only; rw [smul_assoc])
      rw [h1, integral_integral_swap hjoint_abp] at havg0
      simpa [integral_smul_const] using havg0
    have hinner_ab : ∀ x y τ : ℝ,
        (∫ ab : ℝ × ℝ, Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) •
          gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 x, EuclideanSpace.single 0 y,
            τ - 4 * (ab.1 * y - ab.2 * x)⟩) =
        ((ε⁻¹ : ℝ) : ℂ) * G ε (x / Real.sqrt ε) (y / Real.sqrt ε) τ := by
      intro x y τ
      have hjoint_ab_lam : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
          ((Real.exp (-ε * (q.1.1 ^ 2 + q.1.2 ^ 2)) : ℝ) : ℂ) *
            (φ q.2 *
              ((((2 * |q.2| / Real.pi) * Real.exp (-|q.2| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)) *
              Complex.exp (-((q.2 * (τ - 4 * (q.1.1 * y - q.1.2 * x)) : ℝ) : ℂ) * Complex.I)))
          volume := by
        have hgauss : Integrable (fun ab : ℝ × ℝ ↦ Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)))
            volume := by
          have h1 := integrable_exp_neg_mul_sq hε
          refine (h1.mul_prod h1).congr (Eventually.of_forall fun ab ↦ ?_)
          dsimp only; rw [← Real.exp_add]; congr 1; ring
        have hprof : Integrable (fun lam : ℝ ↦ ‖φ lam‖ * (2 * |lam| / Real.pi)) volume :=
          (hφ_cd.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport
            (hφ_supp.comp_left norm_zero).mul_right
        have hφc : Continuous φ := hφ_cd.continuous
        refine (hgauss.mul_prod hprof).mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have he1 : ‖Complex.exp (-((q.2 * (τ - 4 * (q.1.1 * y - q.1.2 * x)) : ℝ) : ℂ) *
            Complex.I)‖ = 1 := by
          simpa [mul_comm] using
            Complex.norm_exp_ofReal_mul_I (-(q.2 * (τ - 4 * (q.1.1 * y - q.1.2 * x))))
        rw [he1, mul_one]
        have hexp : Real.exp (-|q.2| * (x ^ 2 + y ^ 2)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [abs_nonneg q.2, sq_nonneg x, sq_nonneg y]
        have h2 : 0 ≤ 2 * |q.2| / Real.pi := by positivity
        have hge : 0 ≤ Real.exp (-ε * (q.1.1 ^ 2 + q.1.2 ^ 2)) := Real.exp_nonneg _
        calc Real.exp (-ε * (q.1.1 ^ 2 + q.1.2 ^ 2)) *
              (‖φ q.2‖ * ((2 * |q.2| / Real.pi) * Real.exp (-|q.2| * (x ^ 2 + y ^ 2))))
            ≤ Real.exp (-ε * (q.1.1 ^ 2 + q.1.2 ^ 2)) *
              (‖φ q.2‖ * ((2 * |q.2| / Real.pi) * 1)) := by gcongr
          _ = Real.exp (-ε * (q.1.1 ^ 2 + q.1.2 ^ 2)) * (‖φ q.2‖ * (2 * |q.2| / Real.pi)) := by
              ring
      have h1 : (∫ ab : ℝ × ℝ, Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) •
          gaussianTwistedKernel φ ⟨EuclideanSpace.single 0 x, EuclideanSpace.single 0 y,
            τ - 4 * (ab.1 * y - ab.2 * x)⟩) =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ ab : ℝ × ℝ, ∫ lam : ℝ,
              ((Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) : ℝ) : ℂ) *
                (φ lam *
                  ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)) *
                  Complex.exp (-((lam * (τ - 4 * (ab.1 * y -
                    ab.2 * x)) : ℝ) : ℂ) * Complex.I)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ab ↦ ?_)
        dsimp only
        rw [gaussianTwistedKernel_def, Complex.real_smul]
        simp only [PiLp.single_apply, ↓reduceIte]
        rw [← mul_assoc, mul_comm ((Real.exp _ : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
      rw [h1, integral_integral_swap hjoint_ab_lam]
      dsimp [G]
      rw [mul_left_comm ((ε⁻¹ : ℝ) : ℂ) ((2 * Real.pi : ℝ) : ℂ)⁻¹]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
      dsimp only
      have hgauss_1d : ∀ k : ℝ,
          ∫ t : ℝ, Complex.exp ((-(ε : ℝ) : ℂ) * (t : ℂ) ^ 2 +
            ((k : ℝ) : ℂ) * Complex.I * (t : ℂ) + 0) =
          ((Real.pi / ε : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
            ((Real.exp (-(k ^ 2 / (4 * ε))) : ℝ) : ℂ) := fun k ↦ by
        have hb : ((-(ε : ℝ) : ℂ)).re < 0 := by simp; linarith
        rw [integral_cexp_quadratic hb (((k : ℝ) : ℂ) * Complex.I) 0]
        have hbase : (Real.pi : ℂ) / -(-(ε : ℝ) : ℂ) = ((Real.pi / ε : ℝ) : ℂ) := by
          rw [neg_neg]; push_cast; rfl
        rw [hbase, Complex.ofReal_exp]
        congr 1; congr 1
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        have h1 : (((k : ℝ) : ℂ) * Complex.I) ^ 2 = -(k : ℂ) ^ 2 := by
          linear_combination (k : ℂ) ^ 2 * Complex.I_sq
        rw [zero_sub, h1]; push_cast; field_simp [hεc]
      have hprod_eval : (∫ ab : ℝ × ℝ,
          ((Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) : ℝ) : ℂ) *
            (φ lam *
              ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)) *
              Complex.exp (-((lam * (τ - 4 * (ab.1 * y - ab.2 * x)) : ℝ) : ℂ) * Complex.I))) =
          (φ lam *
            ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)) *
            Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) *
          ((∫ a : ℝ, Complex.exp ((-(ε : ℝ) : ℂ) * (a : ℂ) ^ 2 +
              ((4 * lam * y : ℝ) : ℂ) * Complex.I * (a : ℂ) + 0)) *
            (∫ b : ℝ, Complex.exp ((-(ε : ℝ) : ℂ) * (b : ℂ) ^ 2 +
              ((-4 * lam * x : ℝ) : ℂ) * Complex.I * (b : ℂ) + 0))) := by
        rw [← integral_prod_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ab ↦ ?_)
        dsimp only
        have hexp_eq : ((Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) : ℝ) : ℂ) *
            Complex.exp (-((lam * (τ - 4 * (ab.1 * y - ab.2 * x)) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) *
              (Complex.exp ((-(ε : ℝ) : ℂ) * (ab.1 : ℂ) ^ 2 +
                ((4 * lam * y : ℝ) : ℂ) * Complex.I * (ab.1 : ℂ) + 0) *
              Complex.exp ((-(ε : ℝ) : ℂ) * (ab.2 : ℂ) ^ 2 +
                ((-4 * lam * x : ℝ) : ℂ) * Complex.I * (ab.2 : ℂ) + 0)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc ((Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) : ℝ) : ℂ) *
              (φ lam *
                ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)) *
                Complex.exp (-((lam * (τ - 4 * (ab.1 * y - ab.2 * x)) : ℝ) : ℂ) * Complex.I))
            = (φ lam *
                ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ))) *
              (((Real.exp (-ε * (ab.1 ^ 2 + ab.2 ^ 2)) : ℝ) : ℂ) *
                Complex.exp (-((lam * (τ - 4 * (ab.1 * y - ab.2 * x)) : ℝ) : ℂ) * Complex.I)) := by
              ring
          _ = _ := by rw [hexp_eq]; ring
      rw [hprod_eval, hgauss_1d (4 * lam * y), hgauss_1d (-4 * lam * x)]
      have hsqrt : ((Real.pi / ε : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
          ((Real.pi / ε : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((Real.pi / ε : ℝ) : ℂ) := by
        have hne : ((Real.pi / ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        rw [← Complex.cpow_add _ _ hne]; norm_num
      have hcoef : ((2 * |lam| / Real.pi : ℝ) : ℂ) * ((Real.pi / ε : ℝ) : ℂ) =
          ((ε⁻¹ : ℝ) : ℂ) * ((2 * |lam| : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hε.ne', hpi]
      have hexps : ((Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) *
          (((Real.exp (-((4 * lam * y) ^ 2 / (4 * ε))) : ℝ) : ℂ) *
            ((Real.exp (-((-4 * lam * x) ^ 2 / (4 * ε))) : ℝ) : ℂ)) =
          ((Real.exp (-(ε * |lam| + 4 * lam ^ 2) *
            ((x / Real.sqrt ε) ^ 2 + (y / Real.sqrt ε) ^ 2)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; congr 1
        have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
        rw [div_pow, div_pow, hsqε]; field_simp [hε.ne']; ring
      calc (φ lam * ((((2 * |lam| / Real.pi) * Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)) *
              Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) *
            (((Real.pi / ε : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
              ((Real.exp (-((4 * lam * y) ^ 2 / (4 * ε))) : ℝ) : ℂ) *
              (((Real.pi / ε : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
                ((Real.exp (-((-4 * lam * x) ^ 2 / (4 * ε))) : ℝ) : ℂ)))
          = φ lam * (((2 * |lam| / Real.pi : ℝ) : ℂ) *
              (((Real.pi / ε : ℝ) : ℂ) ^ ((1 : ℂ) / 2) *
                ((Real.pi / ε : ℝ) : ℂ) ^ ((1 : ℂ) / 2))) *
            (((Real.exp (-|lam| * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) *
              (((Real.exp (-((4 * lam * y) ^ 2 / (4 * ε))) : ℝ) : ℂ) *
                ((Real.exp (-((-4 * lam * x) ^ 2 / (4 * ε))) : ℝ) : ℂ))) *
            Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        _ = ((ε⁻¹ : ℝ) : ℂ) * (φ lam * ((2 * |lam| : ℝ) : ℂ) *
              ((Real.exp (-(ε * |lam| + 4 * lam ^ 2) *
                ((x / Real.sqrt ε) ^ 2 + (y / Real.sqrt ε) ^ 2)) : ℝ) : ℂ) *
              Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) := by
            rw [hsqrt, hcoef, hexps]; ring
    simp_rw [hinner_ab] at hswap
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hscale_eq : (∫ p : ℝ × ℝ × ℝ,
        (((ε⁻¹ : ℝ) : ℂ) * G ε (p.1 / Real.sqrt ε) (p.2.1 / Real.sqrt ε) p.2.2) •
          z.1 (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ v)) =
        ∫ p : ℝ × ℝ × ℝ, G ε p.1 p.2.1 p.2.2 •
          z.1 (π ⟨EuclideanSpace.single 0 (Real.sqrt ε * p.1),
            EuclideanSpace.single 0 (Real.sqrt ε * p.2.1), p.2.2⟩ v) := by
      let f : ℝ × ℝ × ℝ → H := fun p ↦ G ε (p.1 / Real.sqrt ε) (p.2.1 / Real.sqrt ε) p.2.2 •
        z.1 (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ v)
      have hf_smul : (∫ p : ℝ × ℝ × ℝ,
          (((ε⁻¹ : ℝ) : ℂ) * G ε (p.1 / Real.sqrt ε) (p.2.1 / Real.sqrt ε) p.2.2) •
            z.1 (π ⟨EuclideanSpace.single 0 p.1, EuclideanSpace.single 0 p.2.1, p.2.2⟩ v)) =
          ε⁻¹ • ∫ p : ℝ × ℝ × ℝ, f p := by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp [f]; rw [mul_smul, Complex.coe_smul]
      rw [hf_smul]
      have hscale : MeasurePreserving (fun p : ℝ × ℝ × ℝ ↦ (Real.sqrt ε * p.1,
          Real.sqrt ε * p.2.1, p.2.2)) volume
          ((ENNReal.ofReal ε⁻¹) • (volume : Measure (ℝ × ℝ × ℝ))) := by
        have h1 : Measure.map (fun x : ℝ ↦ Real.sqrt ε * x) volume =
            ENNReal.ofReal (Real.sqrt ε)⁻¹ • volume := by
          rw [Real.map_volume_mul_left hsq_pos.ne', abs_of_pos (inv_pos.mpr hsq_pos)]
        refine ⟨by fun_prop, ?_⟩
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
        change Measure.map (Prod.map (fun x : ℝ ↦ Real.sqrt ε * x)
            (Prod.map (fun y : ℝ ↦ Real.sqrt ε * y) id))
          (volume.prod (volume.prod volume)) = _
        rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          h1, Measure.map_id, Measure.prod_smul_left, Measure.prod_smul_left,
          Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (by positivity),
          ← mul_inv, Real.mul_self_sqrt hε.le]
      let hme : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
        { toFun := fun p ↦ (Real.sqrt ε * p.1, Real.sqrt ε * p.2.1, p.2.2)
          invFun := fun p ↦ (p.1 / Real.sqrt ε, p.2.1 / Real.sqrt ε, p.2.2)
          left_inv := fun p ↦ Prod.ext (mul_div_cancel_left₀ _ hsq_pos.ne')
            (Prod.ext (mul_div_cancel_left₀ _ hsq_pos.ne') rfl)
          right_inv := fun p ↦ Prod.ext (mul_div_cancel₀ _ hsq_pos.ne')
            (Prod.ext (mul_div_cancel₀ _ hsq_pos.ne') rfl)
          measurable_toFun := by dsimp; fun_prop
          measurable_invFun := by dsimp; fun_prop }
      have hcomp := (show MeasurePreserving hme volume
        ((ENNReal.ofReal ε⁻¹) • volume) from hscale).integral_comp' f
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at hcomp
      rw [← hcomp]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp [f, hme]
      rw [mul_div_cancel_left₀ _ hsq_pos.ne', mul_div_cancel_left₀ _ hsq_pos.ne']
    rw [← hscale_eq]; exact hswap
  obtain ⟨C, a, _, _, hG_bound⟩ := uniform_bound_avgKernel hφ
  have hG_cont : ∀ ε : ℝ, 0 ≤ ε → Continuous (fun p : ℝ × ℝ × ℝ ↦ G ε p.1 p.2.1 p.2.2) := by
    intro ε hε
    dsimp [G]
    refine continuous_const.mul (continuous_of_dominated
      (bound := fun lam ↦ ‖φ lam‖ * (2 * |lam|)) ?_ ?_ ?_ ?_)
    · intro p; have hφc : Continuous φ := hφ_cd.continuous
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · intro p; refine Eventually.of_forall fun lam ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_nonneg _)]
      have he1 : ‖Complex.exp (-((lam * p.2.2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(lam * p.2.2))
      rw [he1, mul_one]
      have hexp : Real.exp (-(ε * |lam| + 4 * lam ^ 2) * (p.1 ^ 2 + p.2.1 ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_nonneg hε (abs_nonneg lam), sq_nonneg lam, sq_nonneg p.1, sq_nonneg p.2.1]
      have h2 : 0 ≤ 2 * |lam| := by positivity
      calc ‖φ lam‖ * (2 * |lam|) *
            Real.exp (-(ε * |lam| + 4 * lam ^ 2) * (p.1 ^ 2 + p.2.1 ^ 2))
          ≤ ‖φ lam‖ * (2 * |lam|) * 1 := by gcongr
        _ = ‖φ lam‖ * (2 * |lam|) := mul_one _
    · exact (hφ_cd.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport
        (hφ_supp.comp_left norm_zero).mul_right
    · exact Eventually.of_forall fun lam ↦ by fun_prop
  have hlim0 : ∫ p : ℝ × ℝ × ℝ, G 0 p.1 p.2.1 p.2.2 • z.1 (π ⟨0, 0, p.2.2⟩ v) = 0 := by
    let F : ℝ → ℝ × ℝ × ℝ → H := fun ε p ↦ G ε p.1 p.2.1 p.2.2 •
      z.1 (π ⟨EuclideanSpace.single 0 (Real.sqrt ε * p.1),
        EuclideanSpace.single 0 (Real.sqrt ε * p.2.1), p.2.2⟩ v)
    let bound : ℝ × ℝ × ℝ → ℝ := fun p ↦
      (C * (1 + p.2.2 ^ 2)⁻¹ * (1 + p.1 ^ 2 + p.2.1 ^ 2) ^ 2 *
        Real.exp (-4 * a ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2))) * (‖z.1‖ * ‖v‖)
    have hbound_int : Integrable bound volume := by
      simpa only [bound, neg_mul] using
        (integrable_dom_triple (C := C) (c := 4 * a ^ 2) (by positivity)).mul_const (‖z.1‖ * ‖v‖)
    have htend : Tendsto (fun ε : ℝ ↦ ∫ p : ℝ × ℝ × ℝ, F ε p) (𝓝[>] 0)
        (𝓝 (∫ p : ℝ × ℝ × ℝ, G 0 p.1 p.2.1 p.2.2 • z.1 (π ⟨0, 0, p.2.2⟩ v))) := by
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hrep_c : Continuous (fun p : ℝ × ℝ × ℝ ↦
            z.1 (π ⟨EuclideanSpace.single 0 (Real.sqrt ε * p.1),
              EuclideanSpace.single 0 (Real.sqrt ε * p.2.1), p.2.2⟩ v)) :=
          z.1.continuous.comp ((hcont v).comp (homeomorphProd.symm.continuous.comp
            ((hsingle.comp (continuous_const.mul continuous_fst)).prodMk
              ((hsingle.comp (continuous_const.mul (continuous_fst.comp continuous_snd))).prodMk
                (continuous_snd.comp continuous_snd)))))
        exact ((hG_cont ε hε.le).smul hrep_c).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε ⟨hε0, hε1⟩
        refine Eventually.of_forall fun p ↦ ?_
        dsimp [F, bound]; rw [norm_smul]
        have hzv : ‖z.1 (π ⟨EuclideanSpace.single 0 (Real.sqrt ε * p.1),
            EuclideanSpace.single 0 (Real.sqrt ε * p.2.1), p.2.2⟩ v)‖ ≤ ‖z.1‖ * ‖v‖ := by
          calc ‖z.1 (π _ v)‖ ≤ ‖z.1‖ * ‖π _ v‖ := z.1.le_opNorm _
            _ = ‖z.1‖ * ‖v‖ := by rw [norm_rep_apply_avg hπ]
        exact mul_le_mul (hG_bound ε hε0.le hε1.le p.1 p.2.1 p.2.2) hzv (norm_nonneg _)
          (by positivity)
      · refine Eventually.of_forall fun p ↦ ?_
        have hG_lim : Tendsto (fun ε : ℝ ↦ G ε p.1 p.2.1 p.2.2) (𝓝[>] 0)
            (𝓝 (G 0 p.1 p.2.1 p.2.2)) := by
          dsimp [G]
          refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence
            (fun lam ↦ ‖φ lam‖ * (2 * |lam|)) ?_ ?_ ?_ ?_)
          · filter_upwards [self_mem_nhdsWithin] with ε _
            have hφc : Continuous φ := hφ_cd.continuous
            exact (by fun_prop : Continuous _).aestronglyMeasurable
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            refine Eventually.of_forall fun lam ↦ ?_
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_nonneg _)]
            have he1 : ‖Complex.exp (-((lam * p.2.2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
              simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(lam * p.2.2))
            rw [he1, mul_one]
            have hexp : Real.exp (-(ε * |lam| + 4 * lam ^ 2) * (p.1 ^ 2 + p.2.1 ^ 2)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith [mul_nonneg hε.le (abs_nonneg lam), sq_nonneg lam, sq_nonneg p.1,
                sq_nonneg p.2.1]
            have h2 : 0 ≤ 2 * |lam| := by positivity
            calc ‖φ lam‖ * (2 * |lam|) *
                  Real.exp (-(ε * |lam| + 4 * lam ^ 2) * (p.1 ^ 2 + p.2.1 ^ 2))
                ≤ ‖φ lam‖ * (2 * |lam|) * 1 := by gcongr
              _ = ‖φ lam‖ * (2 * |lam|) := mul_one _
          · exact (hφ_cd.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport
              (hφ_supp.comp_left norm_zero).mul_right
          · refine Eventually.of_forall fun lam ↦ ?_
            exact ((by fun_prop : Continuous fun ε : ℝ ↦
              φ lam * ((2 * |lam| : ℝ) : ℂ) *
                ((Real.exp (-(ε * |lam| + 4 * lam ^ 2) * (p.1 ^ 2 + p.2.1 ^ 2)) : ℝ) : ℂ) *
                Complex.exp (-((lam * p.2.2 : ℝ) : ℂ) * Complex.I)).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
        have hvec_lim : Tendsto (fun ε : ℝ ↦
            z.1 (π ⟨EuclideanSpace.single 0 (Real.sqrt ε * p.1),
              EuclideanSpace.single 0 (Real.sqrt ε * p.2.1), p.2.2⟩ v)) (𝓝[>] 0)
            (𝓝 (z.1 (π ⟨0, 0, p.2.2⟩ v))) := by
          have hc : Continuous (fun ε : ℝ ↦
              z.1 (π ⟨EuclideanSpace.single 0 (Real.sqrt ε * p.1),
                EuclideanSpace.single 0 (Real.sqrt ε * p.2.1), p.2.2⟩ v)) :=
            z.1.continuous.comp ((hcont v).comp (homeomorphProd.symm.continuous.comp
              ((hsingle.comp (Real.continuous_sqrt.mul continuous_const)).prodMk
                ((hsingle.comp (Real.continuous_sqrt.mul continuous_const)).prodMk
                  continuous_const))))
          have h0_eq : z.1 (π ⟨EuclideanSpace.single 0 (Real.sqrt 0 * p.1),
              EuclideanSpace.single 0 (Real.sqrt 0 * p.2.1), p.2.2⟩ v) =
              z.1 (π ⟨0, 0, p.2.2⟩ v) := by
            have hs0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
              ext i; simp
            simp [Real.sqrt_zero, hs0]
          rw [← h0_eq]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact hG_lim.smul hvec_lim
    have hzero_ev : (fun ε : ℝ ↦ ∫ p : ℝ × ℝ × ℝ, F ε p) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : H) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hstep_eps ε hε
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hzero_ev.symm)
  have hG0_int : Integrable (fun p : ℝ × ℝ × ℝ ↦
      G 0 p.1 p.2.1 p.2.2 • z.1 (π ⟨0, 0, p.2.2⟩ v)) volume := by
    have hdom : Integrable (fun p : ℝ × ℝ × ℝ ↦
        (C * (1 + p.2.2 ^ 2)⁻¹ * (1 + p.1 ^ 2 + p.2.1 ^ 2) ^ 2 *
          Real.exp (-4 * a ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2))) * (‖z.1‖ * ‖v‖)) volume := by
      simpa only [neg_mul] using
        (integrable_dom_triple (C := C) (c := 4 * a ^ 2) (by positivity)).mul_const (‖z.1‖ * ‖v‖)
    have hrep0_c : Continuous (fun p : ℝ × ℝ × ℝ ↦ z.1 (π ⟨0, 0, p.2.2⟩ v)) :=
      z.1.continuous.comp ((hcont v).comp (homeomorphProd.symm.continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd)))))
    refine hdom.mono' ((hG_cont 0 le_rfl).smul hrep0_c).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul]
    have hzv : ‖z.1 (π ⟨0, 0, p.2.2⟩ v)‖ ≤ ‖z.1‖ * ‖v‖ := by
      calc ‖z.1 (π _ v)‖ ≤ ‖z.1‖ * ‖π _ v‖ := z.1.le_opNorm _
        _ = ‖z.1‖ * ‖v‖ := by rw [norm_rep_apply_avg hπ]
    exact mul_le_mul (hG_bound 0 le_rfl (by norm_num) p.1 p.2.1 p.2.2) hzv (norm_nonneg _)
      (by positivity)
  have hreassoc : ∫ p : ℝ × ℝ × ℝ, G 0 p.1 p.2.1 p.2.2 • z.1 (π ⟨0, 0, p.2.2⟩ v) =
      ∫ τ : ℝ, (∫ uw : ℝ × ℝ, G 0 uw.1 uw.2 τ) • z.1 (π ⟨0, 0, τ⟩ v) := by
    have h1 : ∫ p : ℝ × ℝ × ℝ, G 0 p.1 p.2.1 p.2.2 • z.1 (π ⟨0, 0, p.2.2⟩ v) =
        ∫ q : (ℝ × ℝ) × ℝ, G 0 q.1.1 q.1.2 q.2 • z.1 (π ⟨0, 0, q.2⟩ v) :=
      volume_preserving_prodAssoc.symm.integral_comp'
        (fun q : (ℝ × ℝ) × ℝ ↦ G 0 q.1.1 q.1.2 q.2 • z.1 (π ⟨0, 0, q.2⟩ v))
    have hint2 : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
        G 0 q.1.1 q.1.2 q.2 • z.1 (π ⟨0, 0, q.2⟩ v)) (volume.prod volume) :=
      volume_preserving_prodAssoc.integrable_comp_of_integrable hG0_int
    rw [h1, Measure.volume_eq_prod, integral_prod_symm _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    dsimp only; rw [integral_smul_const]
  rw [hreassoc] at hlim0
  have heval_G0 : ∀ τ : ℝ, ∫ uw : ℝ × ℝ, G 0 uw.1 uw.2 τ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ lam : ℝ, ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) := by
    intro τ
    obtain ⟨a₀, _, ha₀_pos, _, hab₀⟩ := hψ.exists_annulus
    have hjoint_uw : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
        φ q.2 * (((2 * |q.2| : ℝ) : ℂ)) *
          ((Real.exp (-(4 * q.2 ^ 2) * (q.1.1 ^ 2 + q.1.2 ^ 2)) : ℝ) : ℂ) *
          Complex.exp (-((q.2 * τ : ℝ) : ℂ) * Complex.I)) (volume.prod volume) := by
      have hgauss : Integrable (fun uw : ℝ × ℝ ↦ Real.exp (-4 * a₀ ^ 2 * (uw.1 ^ 2 + uw.2 ^ 2)))
          volume := by
        have h1 := integrable_exp_neg_mul_sq (show 0 < 4 * a₀ ^ 2 by positivity)
        refine (h1.mul_prod h1).congr (Eventually.of_forall fun uw ↦ ?_)
        dsimp only; rw [← Real.exp_add]; congr 1; ring
      have hprof : Integrable (fun lam : ℝ ↦ ‖φ lam‖ * (2 * |lam|)) volume :=
        (hφ_cd.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport
          (hφ_supp.comp_left norm_zero).mul_right
      have hφc : Continuous φ := hφ_cd.continuous
      refine (hgauss.mul_prod hprof).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      by_cases hψ0 : ψ q.2 = 0
      · simp [φ, hψ0]
      · have hsq : a₀ ^ 2 ≤ q.2 ^ 2 := by
          rw [← sq_abs q.2]
          exact sq_le_sq' (by linarith [abs_nonneg q.2]) (hab₀ q.2 (subset_tsupport _ hψ0)).1
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_nonneg _)]
        have he1 : ‖Complex.exp (-((q.2 * τ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
          simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(q.2 * τ))
        rw [he1, mul_one]
        have hexp : Real.exp (-(4 * q.2 ^ 2) * (q.1.1 ^ 2 + q.1.2 ^ 2)) ≤
            Real.exp (-4 * a₀ ^ 2 * (q.1.1 ^ 2 + q.1.2 ^ 2)) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg q.1.1, sq_nonneg q.1.2])
        rw [mul_comm (Real.exp (-4 * a₀ ^ 2 * _))]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    dsimp [G]
    simp_rw [zero_mul, zero_add]
    rw [integral_const_mul, integral_integral_swap hjoint_uw]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    by_cases hlam : lam = 0
    · subst hlam
      have hψ0 : ψ 0 = 0 := by by_contra h0; exact hψ_zero (subset_tsupport _ h0)
      simp [φ, hψ0]
    · have h1d : ∫ t : ℝ, ((Real.exp (-4 * lam ^ 2 * t ^ 2) : ℝ) : ℂ) =
          ((Real.sqrt (Real.pi / (4 * lam ^ 2)) : ℝ) : ℂ) := by
        have hint_g : Integrable (fun t : ℝ ↦ Real.exp (-4 * lam ^ 2 * t ^ 2)) volume := by
          simpa only [neg_mul] using integrable_exp_neg_mul_sq (show 0 < 4 * lam ^ 2 by positivity)
        have hcomm := Complex.ofRealCLM.integral_comp_comm hint_g
        have hgauss : ∫ t : ℝ, Real.exp (-4 * lam ^ 2 * t ^ 2) =
            Real.sqrt (Real.pi / (4 * lam ^ 2)) := by
          simpa [neg_mul] using integral_gaussian (4 * lam ^ 2)
        simpa only [Complex.ofRealCLM_apply, neg_mul] using
          hcomm.trans (congrArg Complex.ofReal hgauss)
      have h2d : ∫ uw : ℝ × ℝ,
          ((Real.exp (-4 * lam ^ 2 * (uw.1 ^ 2 + uw.2 ^ 2)) : ℝ) : ℂ) =
          ((Real.pi / (4 * lam ^ 2) : ℝ) : ℂ) := by
        have hsplit : (fun uw : ℝ × ℝ ↦
            ((Real.exp (-4 * lam ^ 2 * (uw.1 ^ 2 + uw.2 ^ 2)) : ℝ) : ℂ)) =
            fun uw : ℝ × ℝ ↦ ((Real.exp (-4 * lam ^ 2 * uw.1 ^ 2) : ℝ) : ℂ) *
              ((Real.exp (-4 * lam ^ 2 * uw.2 ^ 2) : ℝ) : ℂ) := by
          ext uw; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
        rw [hsplit, Measure.volume_eq_prod,
          integral_prod_mul (f := fun t : ℝ ↦ ((Real.exp (-4 * lam ^ 2 * t ^ 2) : ℝ) : ℂ))
            (g := fun t : ℝ ↦ ((Real.exp (-4 * lam ^ 2 * t ^ 2) : ℝ) : ℂ)),
          h1d, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      have hpull : (∫ uw : ℝ × ℝ, φ lam * ((2 * |lam| : ℝ) : ℂ) *
            ((Real.exp (-4 * lam ^ 2 * (uw.1 ^ 2 + uw.2 ^ 2)) : ℝ) : ℂ) *
            Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) =
          (φ lam * ((2 * |lam| : ℝ) : ℂ) * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) *
            ∫ uw : ℝ × ℝ, ((Real.exp (-4 * lam ^ 2 * (uw.1 ^ 2 + uw.2 ^ 2)) : ℝ) : ℂ) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun uw ↦ by dsimp only; ring)
      simp_rw [← neg_mul]
      rw [hpull, h2d]
      dsimp [φ]
      have hcancel : (((2 * |lam| / Real.pi : ℝ) : ℂ) * ((2 * |lam| : ℝ) : ℂ)) *
          ((Real.pi / (4 * lam ^ 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have habs_sq : |lam| ^ 2 = lam ^ 2 := sq_abs lam
        norm_cast; field_simp [hpi, hlam]; nlinarith [habs_sq]
      calc (((2 * |lam| / Real.pi : ℝ) : ℂ) * ψ lam * ((2 * |lam| : ℝ) : ℂ) *
              Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) *
            ((Real.pi / (4 * lam ^ 2) : ℝ) : ℂ)
          = ((((2 * |lam| / Real.pi : ℝ) : ℂ) * ((2 * |lam| : ℝ) : ℂ)) *
              ((Real.pi / (4 * lam ^ 2) : ℝ) : ℂ)) *
            (ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = ψ lam * Complex.exp (-((lam * τ : ℝ) : ℂ) * Complex.I) := by rw [hcancel, one_mul]
  simpa [heval_G0] using hlim0

end CentralAveraging

end PaperLib.HeisenbergGroupN
