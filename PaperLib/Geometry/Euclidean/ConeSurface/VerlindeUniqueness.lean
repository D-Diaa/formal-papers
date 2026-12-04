module

public import PaperLib.Geometry.Complex.MarkedSurface
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Uniqueness of Verlinde's Potential on Conical Riemann Surfaces

This module proves unconditionally under standard Lean axioms that on any closed connected Riemann
surface `X` equipped with a smooth-conical conformal metric `g`, Verlinde's potential
`M.verlindePhi g x y` is uniquely determined off `g.coneSet` and the diagonal independently of the
choice of marking `M : PaperLib.RiemannSurface.MarkedRiemannSurface X`, via a general removable
singularity and Liouville constancy theorem for bounded harmonic functions outside a finite set.

## Main results

- `PaperLib.ConicalSurface.harmonicOnNhd_of_planarLaplacian_re_eq_zero`: `C²` real-valued functions
  on an open subset of `ℂ` with vanishing planar Laplacian are harmonic (`HarmonicOnNhd`).
- `PaperLib.ConicalSurface.planarLaplacian_sub_re`: additivity/subtraction law for the real part of
  `planarLaplacian` on `C²` real-valued functions.
- `PaperLib.ConicalSurface.exists_const_of_harmonicOnNhd_compl_finite_bdd`: any real-valued
  function on a closed connected Riemann surface that is harmonic in charts outside a finite set
  `S` and bounded on punctured neighborhoods of each `p ∈ S` is constant off `S`.
- `PaperLib.ConicalSurface.verlindePhi_unique`: any two
  `PaperLib.RiemannSurface.MarkedRiemannSurface X` structures produce identical
  `verlindePhi g x y` at all distinct regular points `x, y ∉ g.coneSet`.

## References

- J. D. Fay, *Theta Functions on Riemann Surfaces*, Lecture Notes in Mathematics, Vol. 352,
  Springer (1973), Chs. I--II.
- J. D. Fay, *Kernel Functions, Analytic Torsion, and Moduli Spaces*, Memoirs of the American
  Mathematical Society, Vol. 96, No. 464 (1992), pp. 15--25.
- E. Verlinde and H. Verlinde, *Chiral bosonization, determinants and the string partition
  function*, Nuclear Physics B **288** (1987), 357--396, §5.
- A. Kokotov, *On the asymptotics of determinant of Laplacian at the principal boundary of the
  principal stratum of the moduli space of Abelian differentials*, Trans. Amer. Math. Soc. **364**
  (2012), 5645--5671. DOI: `10.1090/S0002-9947-2012-05695-9`.
-/

public noncomputable section

open Complex PaperLib.ConicalSurface PaperLib.RiemannSurface Filter Function MeasureTheory Metric
  Set Topology
open scoped ENNReal InnerProductSpace Interval Manifold

namespace PaperLib.ConicalSurface

private lemma harmonicAt_log_div_norm {c : ℝ} {z : ℂ} (hz : z ≠ 0) :
    InnerProductSpace.HarmonicAt (fun w : ℂ ↦ c * Real.log (2 / ‖w‖)) z := by
  have hlog : InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ Real.log ‖w - 0‖) ({0}ᶜ : Set ℂ) :=
    TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex (0 : ℂ)
  have hfn : (fun w : ℂ ↦ c * Real.log (2 / ‖w‖)) =ᶠ[𝓝 z]
      fun w ↦ (-c) • Real.log ‖w - 0‖ + c * Real.log 2 := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [sub_zero, Real.log_div two_ne_zero (norm_ne_zero_iff.mpr hw), smul_eq_mul]; ring
  exact (InnerProductSpace.harmonicAt_congr_nhds hfn).2
    (((hlog z hz).const_smul (c := -c)).add (InnerProductSpace.harmonicAt_const _))

private lemma eq_zero_of_harmonicOnNhd_punctured_unitBall_bdd {h : ℂ → ℝ}
    (hcont : ContinuousOn h (closedBall (0 : ℂ) 1 \ {0}))
    (hharm : InnerProductSpace.HarmonicOnNhd h (ball (0 : ℂ) 1 \ {0}))
    (hbdry : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0)
    (hbdd : ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, |h z| ≤ M) :
    ∀ z ∈ ball (0 : ℂ) 1 \ {0}, h z = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  intro z hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_
  let δ' := δ / (Real.log (2 / ‖z‖) + 1)
  have hlog_pos : 0 < Real.log (2 / ‖z‖) :=
    Real.log_pos ((one_lt_div hzn).mpr (by linarith [mem_ball_zero_iff.mp hz.1]))
  have hδ' : 0 < δ' := by positivity
  let ε := min (‖z‖ / 2) (2 * Real.exp (-(max M 0 + 1) / δ'))
  have hεpos : 0 < ε := lt_min (half_pos hzn) (mul_pos two_pos (Real.exp_pos _))
  let A : Set ℂ := closedBall (0 : ℂ) 1 \ ball (0 : ℂ) ε
  have hA_cpt : IsCompact A := (isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
  have hA_ne : ∀ w ∈ A, w ≠ 0 := fun w hw hw0 ↦ hw.2 (hw0 ▸ mem_ball_self hεpos)
  have hA_sub : A ⊆ closedBall (0 : ℂ) 1 \ {0} := fun w hw ↦ ⟨hw.1, hA_ne w hw⟩
  have hzA : z ∈ A := ⟨ball_subset_closedBall hz.1, fun hzb ↦
    ((min_le_left _ _).trans_lt (half_lt_self hzn)).not_gt (mem_ball_zero_iff.mp hzb)⟩
  have hA_int : ∀ w ∈ interior A, w ∈ ball (0 : ℂ) 1 \ {0} := fun w hw ↦ by
    have hwb := interior_mono sdiff_subset hw
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at hwb
    exact ⟨hwb, hA_ne w (interior_subset hw)⟩
  have hA_fr : frontier A ⊆ sphere (0 : ℂ) 1 ∪ sphere (0 : ℂ) ε := fun w hw ↦ by
    have hwA := hA_cpt.isClosed.frontier_subset hw
    by_cases h1 : ‖w‖ = 1
    · exact Or.inl (mem_sphere_zero_iff_norm.mpr h1)
    · by_cases h2 : ‖w‖ = ε
      · exact Or.inr (mem_sphere_zero_iff_norm.mpr h2)
      · exfalso
        have hsub : ball (0 : ℂ) 1 \ closedBall (0 : ℂ) ε ⊆ A :=
          fun y hy ↦ ⟨ball_subset_closedBall hy.1, fun hyb ↦ hy.2 (ball_subset_closedBall hyb)⟩
        exact hw.2 ((isOpen_ball.sdiff isClosed_closedBall).subset_interior_iff.mpr hsub
          ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hwA.1) h1),
            fun hb ↦ (lt_of_le_of_ne (not_lt.mp (by simpa [mem_ball_zero_iff] using hwA.2))
              (Ne.symm h2)).not_ge (mem_closedBall_zero_iff.mp hb)⟩)
  let Φ : ℂ → ℝ := fun w ↦ δ' * Real.log (2 / ‖w‖)
  have hΦ_cont : ContinuousOn Φ A := continuousOn_const.mul ((continuousOn_const.div
    continuous_norm.continuousOn fun w hw ↦ norm_ne_zero_iff.mpr (hA_ne w hw)).log fun w hw ↦
      div_ne_zero two_ne_zero (norm_ne_zero_iff.mpr (hA_ne w hw)))
  have hΦ_harm : ∀ w ∈ interior A, InnerProductSpace.HarmonicAt Φ w :=
    fun w hw ↦ harmonicAt_log_div_norm (hA_ne w (interior_subset hw))
  have hΦ_bdry : ∀ w ∈ frontier A, |h w| ≤ Φ w := fun w hw ↦ by
    rcases hA_fr hw with hw1 | hwε
    · rw [hbdry w hw1, abs_zero]
      simpa [Φ, mem_sphere_zero_iff_norm.mp hw1] using
        mul_nonneg hδ'.le (Real.log_nonneg (by norm_num))
    · have hhw : |h w| ≤ max M 0 :=
        (hM w (hA_sub (hA_cpt.isClosed.frontier_subset hw))).trans (le_max_left M 0)
      have hdiv : Real.exp ((max M 0 + 1) / δ') ≤ (2 : ℝ) / ε := by
        rw [le_div_iff₀ hεpos]
        calc Real.exp ((max M 0 + 1) / δ') * ε
            ≤ Real.exp ((max M 0 + 1) / δ') * (2 * Real.exp (-(max M 0 + 1) / δ')) := by
              gcongr; exact min_le_right _ _
          _ = 2 := by
              rw [mul_left_comm, ← Real.exp_add,
                show (max M 0 + 1) / δ' + -(max M 0 + 1) / δ' = 0 by ring, Real.exp_zero, mul_one]
      have hlg : (max M 0 + 1) / δ' ≤ Real.log (2 / ‖w‖) := by
        rw [mem_sphere_zero_iff_norm.mp hwε, ← Real.log_exp ((max M 0 + 1) / δ')]
        exact Real.log_le_log (Real.exp_pos _) hdiv
      calc |h w| ≤ max M 0 + 1 := by linarith
        _ = δ' * ((max M 0 + 1) / δ') := by field_simp [hδ'.ne']
        _ ≤ δ' * Real.log (2 / ‖w‖) := mul_le_mul_of_nonneg_left hlg hδ'.le
  have h_up := TauCeti.le_of_laplacian_nonneg_le_frontier hA_cpt ((hcont.mono hA_sub).sub hΦ_cont)
    (fun w hw ↦ (hharm w (hA_int w hw)).1.sub (hΦ_harm w hw).1)
    (fun w hw ↦ by
      rw [(hharm w (hA_int w hw)).1.laplacian_sub (hΦ_harm w hw).1]
      simp [(hharm w (hA_int w hw)).2.self_of_nhds, (hΦ_harm w hw).2.self_of_nhds])
    (fun w hw ↦ by change h w - Φ w ≤ 0; linarith [(abs_le.mp (hΦ_bdry w hw)).2]) (x := z) hzA
  have h_lo := TauCeti.ge_of_laplacian_nonpos_ge_frontier hA_cpt ((hcont.mono hA_sub).add hΦ_cont)
    (fun w hw ↦ (hharm w (hA_int w hw)).1.add (hΦ_harm w hw).1)
    (fun w hw ↦ by
      rw [(hharm w (hA_int w hw)).1.laplacian_add (hΦ_harm w hw).1]
      simp [(hharm w (hA_int w hw)).2.self_of_nhds, (hΦ_harm w hw).2.self_of_nhds])
    (fun w hw ↦ by change (0 : ℝ) ≤ h w + Φ w; linarith [(abs_le.mp (hΦ_bdry w hw)).1]) (x := z) hzA
  simp only [Pi.sub_apply, Pi.add_apply] at h_up h_lo
  have hΦz : Φ z ≤ δ := by
    dsimp only [Φ, δ']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  rw [Real.dist_eq, sub_zero, abs_le]; constructor <;> linarith

/-- Any `C²` real-valued function on an open subset `U ⊆ ℂ` whose complexified `planarLaplacian`
has vanishing real part on `U` is harmonic on `U`. -/
theorem harmonicOnNhd_of_planarLaplacian_re_eq_zero {f : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hf_cd : ∀ w ∈ U, ContDiffAt ℝ 2 f w)
    (hf_lap : ∀ w ∈ U, (planarLaplacian (fun z : ℂ ↦ (f z : ℂ)) w).re = 0) :
    InnerProductSpace.HarmonicOnNhd f U := fun w hw ↦ by
  refine ⟨hf_cd w hw, Filter.eventually_of_mem (hU.mem_nhds hw) fun w' hw' ↦ ?_⟩
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) w' :=
    ((hf_cd w' hw').fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdiff_fd]
  have hdir : ∀ v : ℂ, (fderiv ℝ (fun z ↦ fderiv ℝ (fun ζ : ℂ ↦ (f ζ : ℂ)) z v) w' v).re =
      fderiv ℝ (fun z ↦ fderiv ℝ f z v) w' v := fun v ↦ by
    let g : ℂ → ℝ := fun z ↦ fderiv ℝ f z v
    have hev : (fun z ↦ fderiv ℝ (fun ζ : ℂ ↦ (f ζ : ℂ)) z v) =ᶠ[𝓝 w'] fun z ↦ (g z : ℂ) := by
      filter_upwards [hU.mem_nhds hw'] with z hz
      rw [show (fun ζ : ℂ ↦ (f ζ : ℂ)) = Complex.ofRealCLM ∘ f from rfl,
        (Complex.ofRealCLM.hasFDerivAt.comp z
          ((hf_cd z hz).differentiableAt two_ne_zero).hasFDerivAt).fderiv]; rfl
    have hg : DifferentiableAt ℝ g w' :=
      (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp w' hdiff_fd
    rw [hev.fderiv_eq, show (fun z ↦ (g z : ℂ)) = Complex.ofRealCLM ∘ g from rfl,
      (Complex.ofRealCLM.hasFDerivAt.comp w' hg.hasFDerivAt).fderiv]; rfl
  have hlap_re := hf_lap w' hw'
  rw [planarLaplacian_def, Complex.neg_re, Complex.add_re, hdir 1, hdir Complex.I, neg_eq_zero]
    at hlap_re
  exact hlap_re

private lemma planarLaplacian_re_eq_zero_of_harmonicAt {f : ℂ → ℝ} {w : ℂ}
    (hf : InnerProductSpace.HarmonicAt f w) :
    (planarLaplacian (fun z : ℂ ↦ (f z : ℂ)) w).re = 0 := by
  have hcd : ContDiffAt ℝ 2 f w := hf.1
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hlap : Laplacian.laplacian f w = 0 := hf.2.self_of_nhds
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdiff_fd] at hlap
  have hdir : ∀ v : ℂ, (fderiv ℝ (fun z ↦ fderiv ℝ (fun ζ : ℂ ↦ (f ζ : ℂ)) z v) w v).re =
      fderiv ℝ (fun z ↦ fderiv ℝ f z v) w v := fun v ↦ by
    let g : ℂ → ℝ := fun z ↦ fderiv ℝ f z v
    have hcd_ev : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ 2 f z := hcd.eventually (by decide)
    have hev : (fun z ↦ fderiv ℝ (fun ζ : ℂ ↦ (f ζ : ℂ)) z v) =ᶠ[𝓝 w] fun z ↦ (g z : ℂ) := by
      filter_upwards [hcd_ev] with z hz
      rw [show (fun ζ : ℂ ↦ (f ζ : ℂ)) = Complex.ofRealCLM ∘ f from rfl,
        (Complex.ofRealCLM.hasFDerivAt.comp z
          (hz.differentiableAt two_ne_zero).hasFDerivAt).fderiv]; rfl
    have hg : DifferentiableAt ℝ g w :=
      (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp w hdiff_fd
    rw [hev.fderiv_eq, show (fun z ↦ (g z : ℂ)) = Complex.ofRealCLM ∘ g from rfl,
      (Complex.ofRealCLM.hasFDerivAt.comp w hg.hasFDerivAt).fderiv]; rfl
  rw [planarLaplacian_def, Complex.neg_re, Complex.add_re, hdir 1, hdir Complex.I, hlap, neg_zero]

private lemma harmonicOnNhd_comp_add_left {u : ℂ → ℝ} {c : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hu : InnerProductSpace.HarmonicOnNhd u U) :
    InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ u (c + w)) ((c + ·) ⁻¹' U) := by
  have hpre_open : IsOpen ((c + ·) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  refine harmonicOnNhd_of_planarLaplacian_re_eq_zero hpre_open
    (fun w hw ↦ (hu (c + w) hw).1.comp w (contDiffAt_const.add contDiffAt_id)) fun w hw ↦ ?_
  have hshift_fd : ∀ (f : ℂ → ℂ) (z v : ℂ),
      fderiv ℝ (fun ζ : ℂ ↦ f (c + ζ)) z v = fderiv ℝ f (c + z) v := fun f z v ↦ by
    simp [fderiv_comp_add_left]
  have hlap_shift : planarLaplacian (fun ζ : ℂ ↦ (u (c + ζ) : ℂ)) w =
      planarLaplacian (fun ζ : ℂ ↦ (u ζ : ℂ)) (c + w) := by
    rw [planarLaplacian_def, planarLaplacian_def]
    have h1 : (fun z : ℂ ↦ fderiv ℝ (fun ζ : ℂ ↦ (u (c + ζ) : ℂ)) z 1) =
        fun z ↦ fderiv ℝ (fun ζ : ℂ ↦ (u ζ : ℂ)) (c + z) 1 :=
      funext fun z ↦ hshift_fd (fun ζ ↦ (u ζ : ℂ)) z 1
    have hI : (fun z : ℂ ↦ fderiv ℝ (fun ζ : ℂ ↦ (u (c + ζ) : ℂ)) z Complex.I) =
        fun z ↦ fderiv ℝ (fun ζ : ℂ ↦ (u ζ : ℂ)) (c + z) Complex.I :=
      funext fun z ↦ hshift_fd (fun ζ ↦ (u ζ : ℂ)) z Complex.I
    rw [h1, hI,
      hshift_fd (fun ζ ↦ fderiv ℝ (fun η ↦ (u η : ℂ)) ζ 1) w 1,
      hshift_fd (fun ζ ↦ fderiv ℝ (fun η ↦ (u η : ℂ)) ζ Complex.I) w Complex.I]
  rw [hlap_shift]
  exact planarLaplacian_re_eq_zero_of_harmonicAt (hu (c + w) hw)

private lemma exists_harmonicOnNhd_ball_of_isBounded {u : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : InnerProductSpace.HarmonicOnNhd u (ball c r \ {c}))
    (hbdd : ∃ M : ℝ, ∀ z ∈ ball c r \ {c}, |u z| ≤ M) :
    ∃ H : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd H (ball c (r / 2)) ∧
      Set.EqOn u H (ball c (r / 2) \ {c}) := by
  obtain ⟨M, hM⟩ := hbdd
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let v : ℂ → ℝ := fun z ↦ u (c + ρ • z)
  have hshift : InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ u (c + w)) (ball (0 : ℂ) r \ {0}) := by
    have hpre : (c + ·) ⁻¹' (ball c r \ {c}) = ball (0 : ℂ) r \ {0} := by
      ext w; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre]
    exact harmonicOnNhd_comp_add_left (isOpen_ball.sdiff isClosed_singleton) hu
  have hv_harm2 : InnerProductSpace.HarmonicOnNhd v (ball (0 : ℂ) 2 \ {0}) := by
    have hpre : (fun z : ℂ ↦ ρ • z) ⁻¹' (ball (0 : ℂ) r \ {0}) = ball (0 : ℂ) 2 \ {0} := by
      ext z; simp only [Set.mem_preimage, Set.mem_sdiff, mem_ball_zero_iff, Set.mem_singleton_iff,
        norm_smul, Real.norm_of_nonneg hρ.le, smul_eq_zero, hρ.ne', false_or]
      exact ⟨fun h ↦ ⟨(mul_lt_mul_iff_right₀ hρ).mp (by simpa [ρ] using h.1), h.2⟩,
        fun h ↦ ⟨by simpa [ρ] using (mul_lt_mul_iff_right₀ hρ).mpr h.1, h.2⟩⟩
    rw [← hpre]; exact (TauCeti.harmonicOnNhd_comp_smul_right_iff ρ hρ.ne').mpr hshift
  have hcb_sub : closedBall (0 : ℂ) 1 \ {0} ⊆ ball (0 : ℂ) 2 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans_lt one_lt_two), hz.2⟩
  have hsph_sub : sphere (0 : ℂ) 1 ⊆ ball (0 : ℂ) 2 \ {0} := fun z hz ↦
    hcb_sub ⟨sphere_subset_closedBall hz, fun h0 ↦ by simp_all⟩
  obtain ⟨H₀, hH₀_harm, hH₀_cont, hH₀_sph⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hv_harm2.continuousOn.mono hsph_sub)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hH₀_cont
  have hv_harm1 : InnerProductSpace.HarmonicOnNhd v (ball (0 : ℂ) 1 \ {0}) :=
    hv_harm2.mono fun z hz ↦ hcb_sub ⟨ball_subset_closedBall hz.1, hz.2⟩
  have h_eq := eq_zero_of_harmonicOnNhd_punctured_unitBall_bdd
    ((hv_harm2.continuousOn.mono hcb_sub).sub (hH₀_cont.mono sdiff_subset))
    (hv_harm1.sub (hH₀_harm.mono sdiff_subset))
    (fun z hz ↦ sub_eq_zero.mpr (hH₀_sph hz).symm)
    ⟨max M 0 + M₀, fun z hz ↦ by
      have hv_mem : c + ρ • z ∈ ball c r \ {c} := ⟨by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hρ.le]
        nlinarith [mem_closedBall_zero_iff.mp hz.1, show ρ = r / 2 from rfl],
        fun h0 ↦ smul_ne_zero hρ.ne' hz.2 (by simpa using congrArg (· - c) h0)⟩
      exact (abs_sub _ _).trans (add_le_add ((hM _ hv_mem).trans (le_max_left M 0))
        (by simpa [Real.norm_eq_abs] using hM₀ z hz.1))⟩
  refine ⟨fun w ↦ H₀ (ρ⁻¹ • (w - c)), ?_, fun w hw ↦ ?_⟩
  · have hpre : (fun w : ℂ ↦ ρ⁻¹ • w) ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) ρ := by
      ext w; simp only [Set.mem_preimage, mem_ball_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_lt_iff₀ hρ, mul_one]
    have hH1 : InnerProductSpace.HarmonicOnNhd (fun w : ℂ ↦ H₀ (ρ⁻¹ • w)) (ball (0 : ℂ) ρ) := by
      rw [← hpre]
      exact (TauCeti.harmonicOnNhd_comp_smul_right_iff ρ⁻¹ (inv_ne_zero hρ.ne')).mpr hH₀_harm
    have hpre2 : ((-c) + ·) ⁻¹' ball (0 : ℂ) ρ = ball c ρ := by
      ext w; simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_comm]
    have hH2 := harmonicOnNhd_comp_add_left (c := -c) isOpen_ball hH1
    rw [hpre2] at hH2
    have hfun : (fun w ↦ H₀ (ρ⁻¹ • (-c + w))) = (fun w ↦ H₀ (ρ⁻¹ • (w - c))) := by
      funext w; congr 2; ring
    rwa [hfun] at hH2
  · have hw1 : ρ⁻¹ • (w - c) ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_lt_iff₀ hρ, mul_one]
      simpa [Metric.mem_ball, dist_eq_norm] using hw.1),
      smul_ne_zero (inv_ne_zero hρ.ne') (sub_ne_zero.mpr hw.2)⟩
    have hsub0 := h_eq (ρ⁻¹ • (w - c)) hw1
    change u (c + ρ • (ρ⁻¹ • (w - c))) - H₀ (ρ⁻¹ • (w - c)) = 0 at hsub0
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel] at hsub0
    exact sub_eq_zero.mp hsub0

/-- Subtraction linearity of the real part of `planarLaplacian` on `C²` real-valued functions on an
open subset `U ⊆ ℂ`. -/
theorem planarLaplacian_sub_re {f₁ f₂ : ℂ → ℝ} {U : Set ℂ} {w : ℂ} (hU : IsOpen U)
    (hw : w ∈ U) (h1 : ∀ z ∈ U, ContDiffAt ℝ 2 f₁ z) (h2 : ∀ z ∈ U, ContDiffAt ℝ 2 f₂ z) :
    (planarLaplacian (fun z : ℂ ↦ ((f₁ z - f₂ z : ℝ) : ℂ)) w).re =
      (planarLaplacian (fun z : ℂ ↦ (f₁ z : ℂ)) w).re -
        (planarLaplacian (fun z : ℂ ↦ (f₂ z : ℂ)) w).re := by
  let F₁ : ℂ → ℂ := fun z ↦ (f₁ z : ℂ)
  let F₂ : ℂ → ℂ := fun z ↦ (f₂ z : ℂ)
  have hF1 : ∀ z ∈ U, ContDiffAt ℝ 2 F₁ z := fun z hz ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (h1 z hz)
  have hF2 : ∀ z ∈ U, ContDiffAt ℝ 2 F₂ z := fun z hz ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (h2 z hz)
  have heq : (fun z : ℂ ↦ ((f₁ z - f₂ z : ℝ) : ℂ)) = fun z ↦ F₁ z - F₂ z := by
    funext z; simp [F₁, F₂]
  rw [heq]
  have hfd_sub : ∀ v : ℂ, (fun z ↦ fderiv ℝ (fun ζ ↦ F₁ ζ - F₂ ζ) z v) =ᶠ[𝓝 w]
      fun z ↦ fderiv ℝ F₁ z v - fderiv ℝ F₂ z v := fun v ↦ by
    filter_upwards [hU.mem_nhds hw] with z hz
    change (fderiv ℝ (F₁ - F₂) z) v = _
    rw [((hF1 z hz).differentiableAt two_ne_zero |>.hasFDerivAt.sub
      ((hF2 z hz).differentiableAt two_ne_zero).hasFDerivAt).fderiv]; rfl
  have hd1 : ∀ v, DifferentiableAt ℝ (fun z ↦ fderiv ℝ F₁ z v) w := fun v ↦
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp w
      (((hF1 w hw).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        one_ne_zero)
  have hd2 : ∀ v, DifferentiableAt ℝ (fun z ↦ fderiv ℝ F₂ z v) w := fun v ↦
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp w
      (((hF2 w hw).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        one_ne_zero)
  rw [planarLaplacian_def, planarLaplacian_def, planarLaplacian_def,
    (hfd_sub 1).fderiv_eq, (hfd_sub Complex.I).fderiv_eq]
  change (-((fderiv ℝ ((fun z ↦ fderiv ℝ F₁ z 1) - (fun z ↦ fderiv ℝ F₂ z 1)) w) 1 +
    (fderiv ℝ ((fun z ↦ fderiv ℝ F₁ z Complex.I) - (fun z ↦ fderiv ℝ F₂ z Complex.I)) w)
      Complex.I)).re = _
  rw [((hd1 1).hasFDerivAt.sub (hd2 1).hasFDerivAt).fderiv,
    ((hd1 Complex.I).hasFDerivAt.sub (hd2 Complex.I).hasFDerivAt).fderiv]
  simp only [sub_apply, Complex.neg_re, Complex.add_re, Complex.sub_re]
  ring

private lemma tendsto_chart_symm_punct {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p : X) :
    Tendsto (chartAt ℂ p).symm (𝓝[≠] (chartAt ℂ p p)) (𝓝[≠] p) := by
  let e := chartAt ℂ p
  have hp_src := mem_chart_source ℂ p
  exact tendsto_nhdsWithin_iff.mpr ⟨by
    have hc := ((e.continuousOn_symm (e p) (e.map_source hp_src)).continuousAt
      (e.open_target.mem_nhds (e.map_source hp_src))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {e p}ᶜ))
    simpa only [e.left_inv hp_src] using hc, by
    filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hp_src)),
      self_mem_nhdsWithin] with z hzt hzne heqp
    exact hzne (Set.mem_singleton_iff.mpr
      (by rw [← e.right_inv hzt, Set.mem_singleton_iff.mp heqp]))⟩

/-- **Removable-singularity Liouville theorem on compact connected Riemann surfaces**: any
real-valued function `u : X → ℝ` on a compact connected Hausdorff nonempty Riemann surface that is
harmonic in every holomorphic chart outside a finite set `S` and bounded on punctured neighborhoods
of every `p ∈ S` is constant off `S` and tends to that constant at every `p ∈ S`. -/
theorem exists_const_of_harmonicOnNhd_compl_finite_bdd {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {S : Set X} (hS_fin : S.Finite) {u : X → ℝ}
    (hu_harm_chart : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
      InnerProductSpace.HarmonicOnNhd (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' Sᶜ))
    (hbdd_S : ∀ p ∈ S, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, |u z| ≤ C) :
    ∃ c : ℝ, (∀ z ∉ S, u z = c) ∧ (∀ p ∈ S, Tendsto u (𝓝[≠] p) (𝓝 c)) := by
  classical
  let uExt : X → ℝ := fun p ↦ if p ∈ S then limUnder (𝓝[≠] p) u else u p
  have huExt_loc : ∀ p : X, ∃ (r : ℝ) (e : OpenPartialHomeomorph X ℂ) (H : ℂ → ℝ),
      0 < r ∧ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X ∧ p ∈ e.source ∧
      Metric.ball (e p) r ⊆ e.target ∧
      InnerProductSpace.HarmonicOnNhd H (Metric.ball (e p) r) ∧
      (∀ z ∈ Metric.ball (e p) r, uExt (e.symm z) = H z) ∧
      (p ∈ S → Tendsto u (𝓝[≠] p) (𝓝 (uExt p))) := fun p ↦ by
    let e := chartAt ℂ p
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) p
    have hp_src := mem_chart_source ℂ p
    have hS_diff_closed : IsClosed (S \ {p}) := (hS_fin.sdiff).isClosed
    let V : Set ℂ := e.target ∩ e.symm ⁻¹' (S \ {p})ᶜ
    have hV_open : IsOpen V :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hS_diff_closed.isOpen_compl
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hV_open (e p)
      ⟨e.map_source hp_src, by simp [Set.mem_preimage, e.left_inv hp_src]⟩
    have he_symm_tend : Tendsto e.symm (𝓝[≠] (e p)) (𝓝[≠] p) := tendsto_chart_symm_punct p
    have hneBot_p : (𝓝[≠] p).NeBot := he_symm_tend.neBot
    by_cases hpS : p ∈ S
    · obtain ⟨C, hC⟩ := hbdd_S p hpS
      have hC_z := he_symm_tend.eventually hC
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC_z
      obtain ⟨δ, hδ, hδ_bdd⟩ := hC_z
      let r : ℝ := min r₁ δ
      have hr : 0 < r := lt_min hr₁ hδ
      have h_punct : ball (e p) r \ {e p} ⊆ e.target ∩ e.symm ⁻¹' Sᶜ := fun z ⟨hzb, hzne⟩ ↦ by
        have hzV := hball₁ (ball_subset_ball (min_le_left _ _) hzb)
        refine ⟨hzV.1, fun hm ↦ hzV.2 ⟨hm, fun heqp ↦ ?_⟩⟩
        exact hzne (Set.mem_singleton_iff.mpr
          (by rw [← e.right_inv hzV.1, Set.mem_singleton_iff.mp heqp]))
      obtain ⟨H, hH_harm, hH_eq⟩ := exists_harmonicOnNhd_ball_of_isBounded hr
        ((hu_harm_chart e he).mono h_punct) ⟨C, fun z ⟨hzb, hzne⟩ ↦
          hδ_bdd ((mem_ball.mp hzb).trans_le (min_le_right _ _)) hzne⟩
      have he_tend : Tendsto e (𝓝[≠] p) (𝓝[≠] (e p)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(e.continuousAt hp_src).tendsto.mono_left nhdsWithin_le_nhds,
          by
          filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hp_src),
            self_mem_nhdsWithin] with z hzs hzne heq
          exact hzne (e.injOn hzs hp_src heq)⟩
      have hH_lim_p : Tendsto u (𝓝[≠] p) (𝓝 (H (e p))) := by
        have h1 : Tendsto (H ∘ e) (𝓝[≠] p) (𝓝 (H (e p))) :=
          ((hH_harm.continuousOn.continuousAt
            (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := {e p}ᶜ))).comp he_tend
        refine h1.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hp_src),
          nhdsWithin_le_nhds ((e.continuousAt hp_src).preimage_mem_nhds
            (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))),
          self_mem_nhdsWithin] with z hzs hzb hzne
        have hEqz := hH_eq ⟨hzb, fun heq ↦ hzne (e.injOn hzs hp_src heq)⟩
        dsimp only [Function.comp_apply] at hEqz ⊢
        rw [e.left_inv hzs] at hEqz; exact hEqz.symm
      have huExt_p : uExt p = H (e p) := by
        simp only [uExt, hpS, ↓reduceIte]
        exact @Filter.Tendsto.limUnder_eq _ _ _ _ _ _ hneBot_p _ hH_lim_p
      refine ⟨r / 2, e, H, half_pos hr, he, hp_src,
        fun z hz ↦
          (hball₁ (ball_subset_ball ((half_lt_self hr).le.trans (min_le_left _ _)) hz)).1,
        hH_harm, fun z hz ↦ ?_, fun _ ↦ huExt_p ▸ hH_lim_p⟩
      by_cases hze : z = e p
      · subst hze; rw [e.left_inv hp_src, huExt_p]
      · have hz_notS : e.symm z ∉ S :=
          (h_punct ⟨ball_subset_ball (half_lt_self hr).le hz, hze⟩).2
        change (if e.symm z ∈ S then _ else u (e.symm z)) = H z
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hz_notS]
        exact hH_eq ⟨hz, hze⟩
    · have hball_sub : ball (e p) r₁ ⊆ e.target ∩ e.symm ⁻¹' Sᶜ := fun z hz ↦ by
        have hzV := hball₁ hz
        refine ⟨hzV.1, fun hm ↦ ?_⟩
        by_cases hzp : e.symm z = p
        · exact hpS (hzp ▸ hm)
        · exact hzV.2 ⟨hm, hzp⟩
      refine ⟨r₁, e, u ∘ e.symm, hr₁, he, hp_src, hball₁.trans Set.inter_subset_left,
        (hu_harm_chart e he).mono hball_sub, fun z hz ↦ ?_, fun hm ↦ absurd hm hpS⟩
      dsimp only [uExt, Function.comp_apply]
      exact ite_eq_right_iff.mpr fun hm ↦ absurd hm (hball_sub hz).2
  have huExt_cont : Continuous uExt := continuous_iff_continuousAt.mpr fun p ↦ by
    obtain ⟨r, e, H, hr, _, hp_src, _, hH_harm, hEq, -⟩ := huExt_loc p
    have hev : uExt =ᶠ[𝓝 p] H ∘ e := by
      filter_upwards [e.open_source.mem_nhds hp_src,
        (e.continuousAt hp_src).tendsto (Metric.isOpen_ball.mem_nhds (mem_ball_self hr))]
        with z hzs hzb
      simpa only [Function.comp_apply, e.left_inv hzs] using hEq (e z) hzb
    exact ((hH_harm.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).comp
      (e.continuousAt hp_src)).congr hev.symm
  obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    huExt_cont.continuousOn
  let Mmax : ℝ := uExt x₀
  let Tset : Set X := {z : X | uExt z = Mmax}
  have hT_open : IsOpen Tset := isOpen_iff_mem_nhds.mpr fun p hp ↦ by
    obtain ⟨r, e, H, hr, _, hp_src, _, hH_harm, hEq, -⟩ := huExt_loc p
    let w : ℂ → ℝ := fun z ↦ Mmax - H z
    have hw_nn : ∀ z ∈ ball (e p) r, 0 ≤ w z := fun z hz ↦
      sub_nonneg.mpr (hEq z hz ▸ hx₀_max (Set.mem_univ _))
    have hw_zero : w (e p) = 0 := by
      have hp_eq := hEq (e p) (mem_ball_self hr); rw [e.left_inv hp_src, hp] at hp_eq
      dsimp only [w]; linarith
    obtain ⟨C, -, hHarnack⟩ := (isCompact_closedBall (e p) (r / 2)).harnack_inequality
      isOpen_ball (convex_ball (e p) r).isPreconnected (closedBall_subset_ball (half_lt_self hr))
    filter_upwards [Filter.inter_mem (e.open_source.mem_nhds hp_src)
      ((e.continuousAt hp_src).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))))] with z ⟨hzs, hzb⟩
    have hle := hHarnack w ((InnerProductSpace.harmonicOnNhd_const Mmax).sub hH_harm) hw_nn (e z)
      (ball_subset_closedBall hzb) (e p) (mem_closedBall_self (half_pos hr).le)
    rw [hw_zero, mul_zero] at hle
    have hw0 := le_antisymm hle (hw_nn (e z) (ball_subset_ball (half_lt_self hr).le hzb))
    have hzeq := hEq (e z) (ball_subset_ball (half_lt_self hr).le hzb)
    rw [e.left_inv hzs] at hzeq
    change uExt z = Mmax; dsimp only [w] at hw0; linarith
  have hT_univ : Tset = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_singleton.preimage huExt_cont, hT_open⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨x₀, rfl⟩)
  refine ⟨Mmax, fun z hz ↦ ?_, fun p hp ↦ ?_⟩
  · have hEq := Set.eq_univ_iff_forall.mp hT_univ z
    change uExt z = Mmax at hEq
    simpa only [uExt, hz, ↓reduceIte] using hEq
  · obtain ⟨-, -, -, -, -, -, -, -, -, hlim⟩ := huExt_loc p
    have hEq : uExt p = Mmax := Set.eq_univ_iff_forall.mp hT_univ p
    exact hEq ▸ hlim hp

/-- **Unconditional uniqueness of Verlinde's potential across arbitrary markings** (standard Lean
axioms): on any closed connected Riemann surface `X` with a smooth-conical metric `g`, any two
`MarkedRiemannSurface X` structures `M₁, M₂` have identical `verlindePhi g x y` at all distinct
regular points `x, y ∉ g.coneSet`. In particular, no meromorphic or harmonic perturbation can shift
`verlindePhi`. -/
theorem verlindePhi_unique {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (M₁ M₂ : MarkedRiemannSurface X)
    (g : ConicalConformalMetric X) (hg : g.IsSmoothConicalMetric)
    {x y : X} (hx : x ∉ g.coneSet) (hy : y ∉ g.coneSet) (hne : x ≠ y) :
    M₁.verlindePhi g x y = M₂.verlindePhi g x y := by
  classical
  have _ : Nonempty X := ⟨x⟩
  let h : X → X → ℝ := fun a b ↦ M₁.verlindePhi g a b - M₂.verlindePhi g a b
  let u : X → ℝ := fun z ↦ h z x - h z y
  let S : Set X := (g.coneSet : Set X) ∪ {x, y}
  have hS_closed : IsClosed S :=
    g.isClosed_coneSet.union (isClosed_singleton.union isClosed_singleton)
  have hS_fin : S.Finite :=
    g.coneSet.finite_toSet.union ((Set.finite_singleton x).union (Set.finite_singleton y))
  have hu_harm_chart : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
      InnerProductSpace.HarmonicOnNhd (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' Sᶜ) := fun e he ↦ by
    let U : Set ℂ := e.target ∩ e.symm ⁻¹' Sᶜ
    have hU_open : IsOpen U := e.continuousOn_symm.isOpen_inter_preimage e.open_target
      hS_closed.isOpen_compl
    let f₁₁ : ℂ → ℝ := fun w ↦ M₁.verlindePhi g (e.symm w) x
    let f₁₂ : ℂ → ℝ := fun w ↦ M₁.verlindePhi g (e.symm w) y
    let f₂₁ : ℂ → ℝ := fun w ↦ M₂.verlindePhi g (e.symm w) x
    let f₂₂ : ℂ → ℝ := fun w ↦ M₂.verlindePhi g (e.symm w) y
    have hpde : ∀ (M : MarkedRiemannSurface X) (z₀ : X) (hz₀C : z₀ ∉ g.coneSet)
        (w : ℂ) (hw : w ∈ U) (hne₀ : e.symm w ≠ z₀),
        ContDiffAt ℝ 2 (fun ζ : ℂ ↦ M.verlindePhi g (e.symm ζ) z₀) w ∧
        g.chartRho e w ^ 2 *
          (planarLaplacian (fun ζ : ℂ ↦ (M.verlindePhi g (e.symm ζ) z₀ : ℂ)) w).re =
          -M.bergmanDensity g (e.symm w) - g.gaussianCurvature (e.symm w) / (4 * Real.pi) := by
      intro M z₀ hz₀C w hw hne₀
      have hw_notC : e.symm w ∉ g.coneSet := fun hm ↦ hw.2 (Or.inl hm)
      have hcd := M.verlindePhi_contDiffAt g hg e he (e.symm w) (e.map_target hw.1) z₀
        hw_notC hz₀C hne₀
      have hlap := M.verlinde_laplacian_pde g hg e he (e.symm w) (e.map_target hw.1) z₀
        hw_notC hz₀C hne₀
      rw [e.right_inv hw.1] at hcd hlap
      exact ⟨hcd, hlap⟩
    have hcd11 : ∀ w ∈ U, ContDiffAt ℝ 2 f₁₁ w := fun w hw ↦
      (hpde M₁ x hx w hw (fun heq ↦ hw.2 (Or.inr (Or.inl heq)))).1
    have hcd12 : ∀ w ∈ U, ContDiffAt ℝ 2 f₁₂ w := fun w hw ↦
      (hpde M₁ y hy w hw (fun heq ↦ hw.2 (Or.inr (Or.inr heq)))).1
    have hcd21 : ∀ w ∈ U, ContDiffAt ℝ 2 f₂₁ w := fun w hw ↦
      (hpde M₂ x hx w hw (fun heq ↦ hw.2 (Or.inr (Or.inl heq)))).1
    have hcd22 : ∀ w ∈ U, ContDiffAt ℝ 2 f₂₂ w := fun w hw ↦
      (hpde M₂ y hy w hw (fun heq ↦ hw.2 (Or.inr (Or.inr heq)))).1
    have hcd_diff1 : ∀ w ∈ U, ContDiffAt ℝ 2 (fun w ↦ f₁₁ w - f₁₂ w) w :=
      fun w hw ↦ (hcd11 w hw).sub (hcd12 w hw)
    have hcd_diff2 : ∀ w ∈ U, ContDiffAt ℝ 2 (fun w ↦ f₂₁ w - f₂₂ w) w :=
      fun w hw ↦ (hcd21 w hw).sub (hcd22 w hw)
    have hu_eq : (u ∘ e.symm) = fun w ↦ (f₁₁ w - f₁₂ w) - (f₂₁ w - f₂₂ w) := by
      funext w; simp only [Function.comp_apply, u, h, f₁₁, f₁₂, f₂₁, f₂₂]; ring
    rw [hu_eq]
    refine harmonicOnNhd_of_planarLaplacian_re_eq_zero hU_open
      (fun w hw ↦ (hcd_diff1 w hw).sub (hcd_diff2 w hw)) fun w hw ↦ ?_
    rw [planarLaplacian_sub_re hU_open hw hcd_diff1 hcd_diff2,
      planarLaplacian_sub_re hU_open hw hcd11 hcd12,
      planarLaplacian_sub_re hU_open hw hcd21 hcd22]
    have hw_notC : e.symm w ∉ g.coneSet := fun hm ↦ hw.2 (Or.inl hm)
    have hpos : g.chartRho e w ^ 2 ≠ 0 := pow_ne_zero 2 (by
      have h0 := g.chartRho_pos e he (e.symm w) (e.map_target hw.1) hw_notC
      rw [e.right_inv hw.1] at h0; exact h0.ne')
    have he11 := (hpde M₁ x hx w hw (fun heq ↦ hw.2 (Or.inr (Or.inl heq)))).2
    have he12 := (hpde M₁ y hy w hw (fun heq ↦ hw.2 (Or.inr (Or.inr heq)))).2
    have he21 := (hpde M₂ x hx w hw (fun heq ↦ hw.2 (Or.inr (Or.inl heq)))).2
    have he22 := (hpde M₂ y hy w hw (fun heq ↦ hw.2 (Or.inr (Or.inr heq)))).2
    have h1 := mul_left_cancel₀ hpos (he11.trans he12.symm)
    have h2 := mul_left_cancel₀ hpos (he21.trans he22.symm)
    linarith
  have hlim_x : Tendsto u (𝓝[≠] x) (𝓝 (-h x y)) := by
    have h1 : Tendsto (fun z ↦ h z x) (𝓝[≠] x) (𝓝 0) := by
      have ht1 := M₁.tendsto_verlindePhi_add_log_dist g hg hx
      have ht2 := M₂.tendsto_verlindePhi_add_log_dist g hg hx
      simpa [h] using ht1.sub ht2
    have h2 : Tendsto (fun z ↦ h z y) (𝓝[≠] x) (𝓝 (h x y)) := by
      have hmem : x ∈ ((g.coneSet : Set X) ∪ {y})ᶜ := fun hm ↦
        Or.elim hm hx fun h2 ↦ hne (Set.mem_singleton_iff.mp h2)
      have hopen : IsOpen ((g.coneSet : Set X) ∪ {y})ᶜ :=
        (g.isClosed_coneSet.union isClosed_singleton).isOpen_compl
      exact ((M₁.verlindePhi_continuousOn g hg y hy).continuousAt (hopen.mem_nhds hmem) |>.sub
        ((M₂.verlindePhi_continuousOn g hg y hy).continuousAt
          (hopen.mem_nhds hmem))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [u] using h1.sub h2
  have hlim_y : Tendsto u (𝓝[≠] y) (𝓝 (h y x)) := by
    have h1 : Tendsto (fun z ↦ h z x) (𝓝[≠] y) (𝓝 (h y x)) := by
      have hmem : y ∈ ((g.coneSet : Set X) ∪ {x})ᶜ := fun hm ↦
        Or.elim hm hy fun h1 ↦ hne.symm (Set.mem_singleton_iff.mp h1)
      have hopen : IsOpen ((g.coneSet : Set X) ∪ {x})ᶜ :=
        (g.isClosed_coneSet.union isClosed_singleton).isOpen_compl
      exact ((M₁.verlindePhi_continuousOn g hg x hx).continuousAt (hopen.mem_nhds hmem) |>.sub
        ((M₂.verlindePhi_continuousOn g hg x hx).continuousAt
          (hopen.mem_nhds hmem))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z ↦ h z y) (𝓝[≠] y) (𝓝 0) := by
      have ht1 := M₁.tendsto_verlindePhi_add_log_dist g hg hy
      have ht2 := M₂.tendsto_verlindePhi_add_log_dist g hg hy
      simpa [h] using ht1.sub ht2
    simpa [u] using h1.sub h2
  have hcone_lim : ∀ p ∈ g.coneSet, ∀ z₀ ∉ g.coneSet,
      ∃ L : ℝ, Tendsto (fun z : X ↦ h z z₀) (𝓝[≠] p) (𝓝 L) := by
    intro p hpC z₀ hz₀C
    obtain ⟨_, e, _, _, _, he, hp_src, hep, -, -, -⟩ := g.hasConicalAsymptotic p
    obtain ⟨L₁, hL₁⟩ := M₁.verlindePhi_cone_asymp g hg p hpC e he hp_src hep z₀ hz₀C
    obtain ⟨L₂, hL₂⟩ := M₂.verlindePhi_cone_asymp g hg p hpC e he hp_src hep z₀ hz₀C
    have hsub : Tendsto (fun w : ℂ ↦ h (e.symm w) z₀) (𝓝[≠] (0 : ℂ)) (𝓝 (L₁ - L₂)) := by
      refine (hL₁.sub hL₂).congr fun w ↦ ?_
      exact add_sub_add_right_eq_sub _ _ _
    have he_tend : Tendsto e (𝓝[≠] p) (𝓝[≠] (0 : ℂ)) := by
      rw [← hep]
      refine tendsto_nhdsWithin_iff.mpr
        ⟨(e.continuousAt hp_src).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hp_src),
        self_mem_nhdsWithin] with z hzs hzne heq
      exact hzne (e.injOn hzs hp_src heq)
    refine ⟨L₁ - L₂, (hsub.comp he_tend).congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hp_src)] with z hzs
    simp only [Function.comp_apply, e.left_inv hzs]
  have hbdd_S : ∀ p ∈ S, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, |u z| ≤ C := by
    intro p hp
    rcases hp with hpC | hp12
    · obtain ⟨Lx, hLx⟩ := hcone_lim p hpC x hx
      obtain ⟨Ly, hLy⟩ := hcone_lim p hpC y hy
      have hlu : Tendsto u (𝓝[≠] p) (𝓝 (Lx - Ly)) := by simpa [u] using hLx.sub hLy
      refine ⟨|Lx - Ly| + 1, ?_⟩
      filter_upwards [hlu.eventually (Metric.ball_mem_nhds (Lx - Ly) one_pos)] with z hz
      rw [Real.dist_eq] at hz
      have htri := abs_add_le (u z - (Lx - Ly)) (Lx - Ly)
      simp only [sub_add_cancel] at htri; linarith
    · rcases hp12 with hpx | hpy
      · have hpeq : p = x := Set.mem_singleton_iff.mp hpx
        rw [hpeq]
        refine ⟨|-h x y| + 1, ?_⟩
        filter_upwards [hlim_x.eventually (Metric.ball_mem_nhds (-h x y) one_pos)] with z hz
        rw [Real.dist_eq] at hz
        have htri := abs_add_le (u z - (-h x y)) (-h x y)
        simp only [sub_add_cancel] at htri; linarith
      · have hpeq : p = y := Set.mem_singleton_iff.mp hpy
        rw [hpeq]
        refine ⟨|h y x| + 1, ?_⟩
        filter_upwards [hlim_y.eventually (Metric.ball_mem_nhds (h y x) one_pos)] with z hz
        rw [Real.dist_eq] at hz
        have htri := abs_add_le (u z - h y x) (h y x)
        simp only [sub_add_cancel] at htri; linarith
  obtain ⟨c, -, hlim_S⟩ :=
    exists_const_of_harmonicOnNhd_compl_finite_bdd hS_fin hu_harm_chart hbdd_S
  have _ := (tendsto_chart_symm_punct x).neBot
  have _ := (tendsto_chart_symm_punct y).neBot
  have hc1 : -h x y = c := tendsto_nhds_unique hlim_x (hlim_S x (Or.inr (Or.inl rfl)))
  have hc2 : h y x = c := tendsto_nhds_unique hlim_y (hlim_S y (Or.inr (Or.inr rfl)))
  have hsymm : h y x = h x y := by simp only [h, M₁.verlindePhi_symm, M₂.verlindePhi_symm]
  exact sub_eq_zero.mp (by linarith)

end PaperLib.ConicalSurface
