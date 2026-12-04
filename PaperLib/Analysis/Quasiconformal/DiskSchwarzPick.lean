module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

import PaperLib.Analysis.Quasiconformal.DiskSchwarzPick.HerschPfluger
import PaperLib.Analysis.Quasiconformal.PlanarAnalytic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Hersch–Pfluger Quasiregular Hyperbolic Schwarz–Pick Distortion on the Unit Disk

This module proves the sharp **Hersch–Pfluger–Vuorinen hyperbolic Schwarz–Pick distortion theorem**
on $B(0, 1) \subseteq \mathbb{C}$
(`PaperLib.Complex.tanh_half_hyperbolicDist_apply_le_of_isKQuasiregularOn`) for analytic Sobolev
($W^{1,2}_{\mathrm{loc}}$ / ACL) $K$-quasiregular self-mappings (`Complex.IsKQuasiregularOn`),
together with its specializations and base-case and sharpness theorems, all under standard Lean
axioms.

## Main results

- `PaperLib.Complex.tanh_half_hyperbolicDist_apply_le_of_isKQuasiregularOn`:
  Hersch–Pfluger–Vuorinen hyperbolic Schwarz–Pick distortion theorem for $K$-quasiregular
  self-mappings $f : B(0, 1) \to B(0, 1)$ under `TauCeti.hyperbolicDist` (normalized to
  $|dz| / (1 - |z|^2)$, half the constant-curvature $-1$ metric):
  \[
    \tanh\!\left(\frac{\rho_{\mathrm{hyp}}(f(a), f(b))}{2}\right)
    \le 2^{1 - 1 / K} \tanh\!\left(\frac{\rho_{\mathrm{hyp}}(a, b)}{2}\right)^{1 / K}.
  \]
- `PaperLib.Complex.tanh_half_hyperbolicDist_apply_le_of_surjOn`,
  `PaperLib.Complex.tanh_half_hyperbolicDist_apply_le_of_isQuasiconformalHomeomorphOn`,
  `PaperLib.Complex.tanh_half_hyperbolicDist_zero_apply_le_of_isKQuasiregularOn`:
  surjective, quasiconformal-homeomorphism, and origin-preserving specializations.
- `PaperLib.Complex.tanh_half_hyperbolicDist_apply_le_of_differentiableOn`:
  unconditional $K = 1$ holomorphic base case via `TauCeti.hyperbolicDist_map_le`.
- `PaperLib.Complex.exists_isKQuasiregularOn_not_tanh_half_hyperbolicDist_le_without_mapsTo`,
  `PaperLib.Complex.exists_isACLOn_not_tanh_half_hyperbolicDist_le_without_continuousOn`,
  `PaperLib.Complex.exists_ae_zero_fderiv_not_tanh_half_hyperbolicDist_le_without_isACLOn`:
  hypothesis-sharpness counterexamples under standard Lean axioms for self-mapping (`Set.MapsTo`),
  continuity (`ContinuousOn`), and absolute continuity on lines (`Complex.IsACLOn`).

## References

- J. Hersch and A. Pfluger, *C. R. Acad. Sci. Paris* **234** (1952), 43–45.
- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973,
  Ch. II §6 & Ch. VI, `doi:10.1007/978-3-642-65513-5`.
- M. Vuorinen, *Conformal Geometry and Quasiregular Mappings*, Lecture Notes in Mathematics
  **1319**, Springer, 1988, Ch. III, `doi:10.1007/bfb0077904`.
- K. Astala, T. Iwaniec, and G. Martin, *Elliptic Partial Differential Equations and Quasiconformal
  Mappings in the Plane*, Princeton Mathematical Series **48**, Princeton University Press, 2009,
  Ch. 5, `ISBN 978-0-691-13777-3`.
- R. Klén, H. Lindén, M. Vuorinen, and G. Wang, *J. Math. Anal. Appl.* **413** (2014), 248–260,
  Thm. 1.1.
- P. Hariri, R. Klén, and M. Vuorinen, *Conformally Invariant Metrics and Quasiconformal
  Mappings*, Springer, 2020, Ch. 16, Thm. 16.2, `doi:10.1007/978-3-030-32068-3`.

## Tags

quasiconformal, quasiregular, schwarz-pick, hersch-pfluger, hyperbolic metric
-/

public section

namespace PaperLib.Complex

open Filter MeasureTheory Metric Set
open _root_.Complex

private lemma strictMono_tanh_aux : StrictMono Real.tanh := by
  intro x y hxy
  have hdiff : Real.tanh y - Real.tanh x = Real.sinh (y - x) / (Real.cosh y * Real.cosh x) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_sub_div _ _ (Real.cosh_pos y).ne' (Real.cosh_pos x).ne', Real.sinh_sub]
  linarith [div_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr hxy))
    (mul_pos (Real.cosh_pos y) (Real.cosh_pos x))]

section HerschPflugerAndCorollaries

/-- **Hersch–Pfluger–Vuorinen quasiregular hyperbolic Schwarz–Pick theorem**
(J. Hersch and A. Pfluger, *C. R. Acad. Sci. Paris* **234** (1952), 43–45; O. Lehto and
K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973, Ch. II §6 &
Ch. VI, `doi:10.1007/978-3-642-65513-5`; M. Vuorinen, *Conformal Geometry and Quasiregular
Mappings*, LNM 1319, Springer, 1988, Ch. III, `doi:10.1007/bfb0077904`; K. Astala, T. Iwaniec,
and G. Martin, *Elliptic Partial Differential Equations and Quasiconformal Mappings in the Plane*,
Princeton Univ. Press, 2009, Ch. 5, `ISBN 978-0-691-13777-3`; R. Klén, H. Lindén, M. Vuorinen,
and G. Wang, *J. Math. Anal. Appl.* **413** (2014), 248–260, Thm. 1.1; P. Hariri, R. Klén, and
M. Vuorinen, *Conformally Invariant Metrics and Quasiconformal Mappings*, Springer, 2020,
Thm. 16.2, `doi:10.1007/978-3-030-32068-3`): if $f : \mathbb{C} \to \mathbb{C}$ is an analytic
$K$-quasiregular mapping on the open unit disk $B(0, 1)$ mapping $B(0, 1)$ into $B(0, 1)$, then
for all $a, b \in B(0, 1)$,
\[
  \tanh\!\left(\frac{\rho_{\mathrm{hyp}}(f(a), f(b))}{2}\right)
  \le 2^{1 - 1 / K} \tanh\!\left(\frac{\rho_{\mathrm{hyp}}(a, b)}{2}\right)^{1 / K}.
\] -/
theorem tanh_half_hyperbolicDist_apply_le_of_isKQuasiregularOn
    {K : ℝ} {f : ℂ → ℂ} (hf : IsKQuasiregularOn K f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    Real.tanh (TauCeti.hyperbolicDist (f a) (f b) / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ (1 / K) :=
  tanh_half_hyperbolicDist_apply_le_of_isKQuasiregularOn_proof hf hmaps ha hb

/-- Surjective self-map specialization of Hersch–Pfluger hyperbolic distortion: if
`f '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1` and `IsKQuasiregularOn K f (ball (0 : ℂ) 1)`, then the
sharp $2^{1 - 1 / K}$ hyperbolic half-distance distortion bound holds on $B(0, 1)$. -/
theorem tanh_half_hyperbolicDist_apply_le_of_surjOn
    {K : ℝ} {f : ℂ → ℂ} (hf : IsKQuasiregularOn K f (ball (0 : ℂ) 1))
    (hsurj : f '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1)
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    Real.tanh (TauCeti.hyperbolicDist (f a) (f b) / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ (1 / K) :=
  tanh_half_hyperbolicDist_apply_le_of_isKQuasiregularOn hf
    (fun _ hz ↦ hsurj ▸ mem_image_of_mem f hz) ha hb

/-- Specialization of Hersch–Pfluger hyperbolic distortion to analytic $K$-quasiconformal
homeomorphisms from $B(0, 1)$ onto an open target $\Omega' \subseteq B(0, 1)$. -/
theorem tanh_half_hyperbolicDist_apply_le_of_isQuasiconformalHomeomorphOn
    {K : ℝ} {f : ℂ → ℂ} {Ω' : Set ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f (ball (0 : ℂ) 1) Ω')
    (hsub : Ω' ⊆ ball (0 : ℂ) 1)
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    Real.tanh (TauCeti.hyperbolicDist (f a) (f b) / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ (1 / K) := by
  obtain ⟨e, he⟩ := hf.exists_homeomorph
  have hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hmem : (e ⟨z, hz⟩ : ℂ) ∈ Ω' := (e ⟨z, hz⟩).2
    rw [he ⟨z, hz⟩] at hmem
    exact hsub hmem
  exact tanh_half_hyperbolicDist_apply_le_of_isKQuasiregularOn hf.isKQuasiregularOn hmaps ha hb

/-- Origin-preserving radial Hersch–Pfluger bound: if `IsKQuasiregularOn K f (ball (0 : ℂ) 1)`,
`MapsTo f (ball 0 1) (ball 0 1)`, and `f 0 = 0`, then
`tanh (hyperbolicDist (f z) 0 / 2) ≤ 2 ^ (1 - 1 / K) * tanh (hyperbolicDist z 0 / 2) ^ (1 / K)`. -/
theorem tanh_half_hyperbolicDist_zero_apply_le_of_isKQuasiregularOn
    {K : ℝ} {f : ℂ → ℂ} (hf : IsKQuasiregularOn K f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Real.tanh (TauCeti.hyperbolicDist (f z) 0 / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (TauCeti.hyperbolicDist z 0 / 2) ^ (1 / K) := by
  simpa [hf0] using tanh_half_hyperbolicDist_apply_le_of_isKQuasiregularOn hf hmaps hz
    (mem_ball_self zero_lt_one)

end HerschPflugerAndCorollaries

section BaseAndSharpness

/-- **Unconditional $K = 1$ base case (under standard Lean axioms)** of Hersch–Pfluger distortion:
every holomorphic self-map $f : B(0, 1) \to B(0, 1)$ satisfies the $K = 1$ bound
$\tanh(\rho_{\mathrm{hyp}}(f(a), f(b)) / 2) \le
2^{1 - 1 / 1} \tanh(\rho_{\mathrm{hyp}}(a, b) / 2)^{1 / 1}$. -/
theorem tanh_half_hyperbolicDist_apply_le_of_differentiableOn
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    Real.tanh (TauCeti.hyperbolicDist (f a) (f b) / 2) ≤
      (2 : ℝ) ^ (1 - (1 : ℝ) / 1) * Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ ((1 : ℝ) / 1) := by
  have hle : TauCeti.hyperbolicDist (f a) (f b) ≤ TauCeti.hyperbolicDist a b :=
    TauCeti.hyperbolicDist_map_le hf hmaps ha hb
  have htanh : Real.tanh (TauCeti.hyperbolicDist (f a) (f b) / 2) ≤
      Real.tanh (TauCeti.hyperbolicDist a b / 2) :=
    strictMono_tanh_aux.monotone (by linarith)
  simpa using htanh

/-- **Sharpness of `MapsTo f (ball 0 1) (ball 0 1)` (under standard Lean axioms)**: the holomorphic
map $f(z) = 2z$ is $1$-quasiregular on $B(0, 1)$ and sends $a = 0, b = 1/3 \in B(0, 1)$ into
$B(0, 1)$, yet violates the Hersch–Pfluger bound because $f$ does not map all of $B(0, 1)$ into
$B(0, 1)$. -/
theorem exists_isKQuasiregularOn_not_tanh_half_hyperbolicDist_le_without_mapsTo :
    ∃ (f : ℂ → ℂ) (a b : ℂ),
      IsKQuasiregularOn 1 f (ball (0 : ℂ) 1) ∧
      a ∈ ball (0 : ℂ) 1 ∧ b ∈ ball (0 : ℂ) 1 ∧
      f a ∈ ball (0 : ℂ) 1 ∧ f b ∈ ball (0 : ℂ) 1 ∧
      ¬ (Real.tanh (TauCeti.hyperbolicDist (f a) (f b) / 2) ≤
        (2 : ℝ) ^ (1 - (1 : ℝ) / 1) *
          Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ ((1 : ℝ) / 1)) := by
  refine ⟨fun z : ℂ ↦ 2 * z, 0, (1 / 3 : ℂ), ?_, mem_ball_self zero_lt_one, ?_, ?_, ?_, ?_⟩
  · exact isKQuasiregularOn_one_of_differentiableOn
      ((differentiable_const (2 : ℂ)).mul differentiable_id).differentiableOn isOpen_ball
  · simp; norm_num
  · simp
  · simp; norm_num
  · intro hle
    simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, mul_zero] at hle
    have hlt_in : ‖((1 / 3 : ℂ))‖ < 1 := by simp; norm_num
    have hlt_out : ‖(2 : ℂ) * (1 / 3 : ℂ)‖ < 1 := by simp; norm_num
    have hd_in : TauCeti.hyperbolicDist 0 (1 / 3 : ℂ) = Real.artanh (1 / 3) := by
      rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]
      congr 1; simp
    have hd_out : TauCeti.hyperbolicDist 0 ((2 : ℂ) * (1 / 3 : ℂ)) = Real.artanh (2 / 3) := by
      rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]
      congr 1; simp; norm_num
    rw [hd_in, hd_out] at hle
    have hdiv_le : Real.artanh (2 / 3) / 2 ≤ Real.artanh (1 / 3) / 2 :=
      strictMono_tanh_aux.le_iff_le.mp hle
    have hartanh_lt : Real.artanh (1 / 3) < Real.artanh (2 / 3) := by
      have h1 : (1 / 3 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
      have h2 : (2 / 3 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
      exact lt_of_le_of_ne
        (Real.artanh_le_artanh (by norm_num) (by norm_num) (by norm_num))
        (fun heq ↦ by linarith [Real.artanh_injOn h1 h2 heq])
    linarith

private lemma not_tanh_half_hyperbolicDist_le_zero_quarter :
    ¬ (Real.tanh (TauCeti.hyperbolicDist 0 (1 / 2 : ℂ) / 2) ≤
      (2 : ℝ) ^ (1 - (1 : ℝ) / 1) *
        Real.tanh (TauCeti.hyperbolicDist 0 (1 / 4 : ℂ) / 2) ^ ((1 : ℝ) / 1)) := by
  intro hle
  simp only [div_one, sub_self, Real.rpow_zero, Real.rpow_one, one_mul] at hle
  have hd_in : TauCeti.hyperbolicDist 0 (1 / 4 : ℂ) = Real.artanh (1 / 4) := by
    rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]
    congr 1; simp
  have hd_out : TauCeti.hyperbolicDist 0 (1 / 2 : ℂ) = Real.artanh (1 / 2) := by
    rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]
    congr 1; simp
  rw [hd_in, hd_out] at hle
  have hdiv_le : Real.artanh (1 / 2) / 2 ≤ Real.artanh (1 / 4) / 2 :=
    strictMono_tanh_aux.le_iff_le.mp hle
  have hartanh_lt : Real.artanh (1 / 4) < Real.artanh (1 / 2) := by
    have h1 : (1 / 4 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
    have h2 : (1 / 2 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
    exact lt_of_le_of_ne
      (Real.artanh_le_artanh (by norm_num) (by norm_num) (by norm_num))
      (fun heq ↦ by linarith [Real.artanh_injOn h1 h2 heq])
  linarith

/-- **Sharpness of `ContinuousOn` even under `IsACLOn` (under standard Lean axioms)**: the
punctured-disk jump map $f(z) = 0$ if $z = 0$ else $1/2$ maps $B(0, 1)$ into $B(0, 1)$, satisfies
`IsACLOn (ball 0 1) f`, has locally integrable squared derivative, and is
$\mathbb{R}$-differentiable a.e. on $B(0, 1)$ with $Df = 0$ a.e. (so the $K = 1$ dilatation bound
holds a.e.), yet fails `ContinuousOn` and violates Hersch–Pfluger distortion at $a = 0, b = 1/4$. -/
theorem exists_isACLOn_not_tanh_half_hyperbolicDist_le_without_continuousOn :
    ∃ (f : ℂ → ℂ) (a b : ℂ),
      MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      IsACLOn (ball (0 : ℂ) 1) f ∧
      ¬ ContinuousOn f (ball (0 : ℂ) 1) ∧
      LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) (ball (0 : ℂ) 1) volume ∧
      (∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1),
        DifferentiableAt ℝ f z ∧ fderiv ℝ f z = 0) ∧
      a ∈ ball (0 : ℂ) 1 ∧ b ∈ ball (0 : ℂ) 1 ∧
      ¬ (Real.tanh (TauCeti.hyperbolicDist (f a) (f b) / 2) ≤
        (2 : ℝ) ^ (1 - (1 : ℝ) / 1) *
          Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ ((1 : ℝ) / 1)) := by
  classical
  let f : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (1 / 2 : ℂ)
  have hc1 : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1 \ {0}) :=
    (contDiffOn_const (c := (1 / 2 : ℂ))).congr fun z hz ↦ by
      simp [f, show z ≠ 0 from hz.2]
  have hacl : IsACLOn (ball (0 : ℂ) 1) f :=
    isACLOn_of_contDiffOn_sdiff_singleton 0 hc1
  have hnot_cont : ¬ ContinuousOn f (ball (0 : ℂ) 1) := by
    intro hcont
    have hcat : ContinuousAt f 0 :=
      hcont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcat (1 / 4) (by norm_num)
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
    have hdist_r : dist (r : ℂ) 0 < δ := by
      rw [dist_zero_right, norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hfr : f (r : ℂ) = (1 / 2 : ℂ) := by
      simp [f, ofReal_eq_zero.not.mpr hr_pos.ne']
    have hf0 : f 0 = 0 := by simp [f]
    have hlt := hclose hdist_r
    rw [hfr, hf0, dist_zero_right] at hlt
    norm_num at hlt
  have hae_ne : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1), z ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by
      simp only [ne_eq, Classical.not_not, ofPred_eq_eq_singleton]
      exact measure_singleton (0 : ℂ)))
  have hae_deriv : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1),
      DifferentiableAt ℝ f z ∧ fderiv ℝ f z = 0 := by
    filter_upwards [hae_ne] with z hz
    have heq : f =ᶠ[nhds z] fun _ : ℂ ↦ (1 / 2 : ℂ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      simp [f, show w ≠ 0 from hw]
    have hd : HasFDerivAt f (0 : ℂ →L[ℝ] ℂ) z :=
      (hasFDerivAt_const (1 / 2 : ℂ) z).congr_of_eventuallyEq heq
    exact ⟨hd.differentiableAt, hd.fderiv⟩
  have hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) (ball (0 : ℂ) 1) volume := by
    refine (locallyIntegrableOn_const (0 : ℝ)).congr ?_
    filter_upwards [hae_deriv] with z hz
    simp [hz.2]
  refine ⟨f, 0, (1 / 4 : ℂ), ?_, hacl, hnot_cont, hloc, hae_deriv, mem_ball_self zero_lt_one,
    ?_, ?_⟩
  · intro z _
    by_cases hz : z = 0
    · simp [f, hz]
    · simp [f, hz]; norm_num
  · simp; norm_num
  · have hf0 : f 0 = 0 := by simp [f]
    have hf14 : f (1 / 4 : ℂ) = (1 / 2 : ℂ) := by simp [f]
    rw [hf0, hf14]
    exact not_tanh_half_hyperbolicDist_le_zero_quarter

/-- **Sharpness of `IsACLOn` (under standard Lean axioms)**: the half-disk step map $g(z) = 0$
if $\mathrm{Re}(z) \le 0$ else $1/2$ maps $B(0, 1)$ into $B(0, 1)$, has locally integrable squared
derivative, and is $\mathbb{R}$-differentiable a.e. on $B(0, 1)$ with $Dg = 0$ a.e. (so the
$K = 1$ dilatation bound holds a.e.), yet fails `IsACLOn (ball 0 1) g` and violates Hersch–Pfluger
distortion at $a = 0, b = 1/4$. -/
theorem exists_ae_zero_fderiv_not_tanh_half_hyperbolicDist_le_without_isACLOn :
    ∃ (g : ℂ → ℂ) (a b : ℂ),
      MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      ¬ IsACLOn (ball (0 : ℂ) 1) g ∧
      LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ g z‖ ^ 2) (ball (0 : ℂ) 1) volume ∧
      (∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1),
        DifferentiableAt ℝ g z ∧ fderiv ℝ g z = 0) ∧
      a ∈ ball (0 : ℂ) 1 ∧ b ∈ ball (0 : ℂ) 1 ∧
      ¬ (Real.tanh (TauCeti.hyperbolicDist (g a) (g b) / 2) ≤
        (2 : ℝ) ^ (1 - (1 : ℝ) / 1) *
          Real.tanh (TauCeti.hyperbolicDist a b / 2) ^ ((1 : ℝ) / 1)) := by
  classical
  let g : ℂ → ℂ := fun z ↦ if z.re ≤ 0 then 0 else (1 / 2 : ℂ)
  have hnot_acl : ¬ IsACLOn (ball (0 : ℂ) 1) g := by
    intro hacl
    have hrect : closedComplexRect (-1 / 2) (1 / 2) 0 (1 / 2) ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := mem_closedComplexRect_iff.mp hz
      rw [mem_ball_zero_iff]
      have hsq : ‖z‖ ^ 2 < 1 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        nlinarith
      nlinarith [norm_nonneg z]
    obtain ⟨hx, _⟩ := hacl (-1 / 2) (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) hrect
    have hfalse : ∀ᵐ _ : ℝ ∂volume.restrict (Icc (0 : ℝ) (1 / 2)), False := by
      filter_upwards [hx] with y hy
      have hc : ContinuousOn (fun x : ℝ ↦ if x ≤ 0 then (0 : ℂ) else (1 / 2 : ℂ))
          (Icc (-1 / 2) (1 / 2)) := by
        have hcont := hy.continuousOn
        rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hcont
        simpa [g] using hcont
      have hpre := isPreconnected_Icc.image
        (fun x : ℝ ↦ (if x ≤ 0 then (0 : ℂ) else (1 / 2 : ℂ)).re)
        (continuous_re.comp_continuousOn hc)
      have h0 : (0 : ℝ) ∈ (fun x : ℝ ↦ (if x ≤ 0 then (0 : ℂ) else (1 / 2 : ℂ)).re) ''
          Icc (-1 / 2) (1 / 2) :=
        ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
      have hhalf : (1 / 2 : ℝ) ∈ (fun x : ℝ ↦ (if x ≤ 0 then (0 : ℂ) else (1 / 2 : ℂ)).re) ''
          Icc (-1 / 2) (1 / 2) :=
        ⟨1 / 2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
      have hquarter : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
      rcases hpre.Icc_subset h0 hhalf hquarter with ⟨x, _, hx_eq⟩
      by_cases hle : x ≤ 0 <;>
        simp only [hle, ↓reduceIte, zero_re, div_ofNat_re, one_re] at hx_eq <;>
        norm_num at hx_eq
    have hvol : volume.restrict (Icc (0 : ℝ) (1 / 2)) Set.univ = 0 :=
      measure_mono_null (subset_univ _) (by simpa using ae_iff.mp hfalse)
    rw [Measure.restrict_apply_univ, Real.volume_Icc] at hvol
    norm_num at hvol
  have hre_null : volume {z : ℂ | z.re = 0} = 0 := by
    have hne : LinearMap.ker reLm ≠ ⊤ := by
      intro h
      have h1 : (1 : ℂ) ∈ LinearMap.ker reLm := h.symm ▸ Submodule.mem_top
      simp at h1
    have hker : ({z : ℂ | z.re = 0} : Set ℂ) = (LinearMap.ker reLm : Set ℂ) := by
      ext z; simp
    rw [hker]
    exact Measure.addHaar_submodule volume (LinearMap.ker reLm) hne
  have hae_re_ne : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1), z.re ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa using hre_null))
  have hae_deriv : ∀ᵐ z : ℂ ∂volume.restrict (ball (0 : ℂ) 1),
      DifferentiableAt ℝ g z ∧ fderiv ℝ g z = 0 := by
    filter_upwards [hae_re_ne] with z hz
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt continuous_re continuous_const
      have heq : g =ᶠ[nhds z] fun _ : ℂ ↦ (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hneg] with w hw
        simp [g, le_of_lt hw]
      have hd : HasFDerivAt g (0 : ℂ →L[ℝ] ℂ) z :=
        (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq heq
      exact ⟨hd.differentiableAt, hd.fderiv⟩
    · have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
      have heq : g =ᶠ[nhds z] fun _ : ℂ ↦ (1 / 2 : ℂ) := by
        filter_upwards [hopen.mem_nhds hpos] with w hw
        simp [g, not_le.mpr hw]
      have hd : HasFDerivAt g (0 : ℂ →L[ℝ] ℂ) z :=
        (hasFDerivAt_const (1 / 2 : ℂ) z).congr_of_eventuallyEq heq
      exact ⟨hd.differentiableAt, hd.fderiv⟩
  have hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ g z‖ ^ 2) (ball (0 : ℂ) 1) volume := by
    refine (locallyIntegrableOn_const (0 : ℝ)).congr ?_
    filter_upwards [hae_deriv] with z hz
    simp [hz.2]
  refine ⟨g, 0, (1 / 4 : ℂ), ?_, hnot_acl, hloc, hae_deriv, mem_ball_self zero_lt_one, ?_, ?_⟩
  · intro z _
    by_cases hz : z.re ≤ 0
    · simp [g, hz]
    · simp [g, hz]; norm_num
  · simp; norm_num
  · have hg0 : g 0 = 0 := by simp [g]
    have hg14 : g (1 / 4 : ℂ) = (1 / 2 : ℂ) := by simp [g]
    rw [hg0, hg14]
    exact not_tanh_half_hyperbolicDist_le_zero_quarter

example :
    ∃ (K : ℝ) (f : ℂ → ℂ),
      1 < K ∧
      IsKQuasiregularOn K f (ball (0 : ℂ) 1) ∧
      MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      f 0 ≠ f (1 / 2 : ℂ) := by
  let c : ℂ := (1 / 2 : ℂ)
  have hc : ‖c‖ < 1 := by simp [c]; norm_num
  have hc_norm : ‖c‖ = 1 / 2 := by simp [c]
  have hK : 1 < maximalDilatation ‖c‖ := by
    rw [maximalDilatation_def, hc_norm]
    norm_num
  refine ⟨maximalDilatation ‖c‖, affineBeltramiMap c, hK,
    (isQuasiconformalHomeomorphOn_affineBeltramiMap hc).isKQuasiregularOn.mono_set
      (subset_univ _),
    fun z hz ↦ ?_, ?_⟩
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [affineBeltramiMap_apply, norm_div]
    have h1c : ‖1 + c‖ = 3 / 2 := by
      have : (1 : ℂ) + c = ((3 / 2 : ℝ) : ℂ) := by simp [c]; norm_num
      rw [this, norm_real]
      norm_num
    have hnum : ‖z + c * starRingEnd ℂ z‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
      calc ‖z + c * starRingEnd ℂ z‖
          ≤ ‖z‖ + ‖c * starRingEnd ℂ z‖ := norm_add_le _ _
        _ = ‖z‖ + ‖c‖ * ‖z‖ := by rw [norm_mul, norm_conj]
        _ = (3 / 2 : ℝ) * ‖z‖ := by rw [hc_norm]; ring
    rw [h1c, div_lt_one (by norm_num)]
    exact hnum.trans_lt (by linarith)
  · intro h0
    rw [affineBeltramiMap_zero, affineBeltramiMap_apply] at h0
    have hstar : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, conj_ofReal]
    have hne : (1 / 2 : ℂ) + c * starRingEnd ℂ (1 / 2 : ℂ) ≠ 0 := by
      rw [hstar]
      norm_num [c]
    have h1c : (1 : ℂ) + c ≠ 0 := by norm_num [c]
    exact hne (div_eq_zero_iff.mp h0.symm |>.resolve_right h1c)

end BaseAndSharpness

end PaperLib.Complex
