/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SectorialCalculus.Basic
public import PaperLib.Analysis.SectorialCalculus.Generation
public import PaperLib.Analysis.UnboundedOperator.Complexification

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Normed.Operator.Resolvent.Perturbation
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Real Sectorial Unbounded Operators and Spectral Shift Stability

Defines real sectorial unbounded operators $A : D(A) \subseteq X \to X$ on real normed spaces $X$
(Henry [1981, Chapter 1, §1.3]) and establishes their basic structural properties:

1. **Shifted and unshifted real sectorial operators** (`LinearPMap.IsShiftedRealSectorial`,
   `LinearPMap.IsRealSectorial`): $A_{\mathbb{C}} + a I = \mathrm{subScalar}(A_{\mathbb{C}}, -a)$
   is sectorial of angle $\omega \in [0, \pi / 2)$ with $0 \in \rho(A_{\mathbb{C}} + a I)$.
2. **Closedness and dense domain** (`LinearPMap.IsRealSectorial.isClosed`,
   `LinearPMap.IsRealSectorial.dense_domain`).
3. **Resolvent conjugation symmetry and spectral shift robustness**:
   `LinearPMap.resolvent_subScalar_conj` and
   `LinearPMap.isSectorialOfAngle_subScalar_pos_of_zero_mem_resolventSet`, showing that if $B$ is
   sectorial of angle $< \pi / 2$ with $0 \in \rho(B)$, then $B - \delta I$ remains sectorial of
   angle $< \pi / 2$ for sufficiently small $\delta > 0$.

## Source correspondence

* D. Henry, *Geometric Theory of Semilinear Parabolic Equations*, LNM 840, Springer, 1981, §1.3.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval NNReal Real

namespace LinearPMap

open TauCeti TauCeti.Complexification TauCeti.Semigroups

section SectorGeometryHelpers

private lemma abs_arg_ge_pi_div_two_of_re_nonpos {u : ℂ} (hu : u ≠ 0) (hre : u.re ≤ 0) :
    Real.pi / 2 ≤ |u.arg| :=
  not_lt.mp fun hlt ↦ (Complex.abs_arg_lt_pi_div_two_iff.mp hlt).elim (fun h ↦ by linarith) hu

private lemma tan_abs_arg_of_re_pos {u : ℂ} (hu : 0 < u.re) : Real.tan |u.arg| = |u.im| / u.re := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg u.arg) (Complex.abs_arg_le_pi u)
  have hsin : |Real.sin u.arg| = Real.sin |u.arg| := by
    rcases le_or_gt 0 u.arg with h | h
    · rw [abs_of_nonneg h] at hsn ⊢; exact abs_of_nonneg hsn
    · rw [abs_of_neg h, Real.sin_neg] at hsn ⊢; exact abs_of_nonpos (by linarith)
  rw [← Complex.norm_mul_sin_arg u, ← Complex.norm_mul_cos_arg u, abs_mul, abs_norm,
    mul_div_mul_left _ _ (norm_pos_iff.mpr hu0).ne', hsin, Real.tan_eq_sin_div_cos, Real.cos_abs]

private lemma abs_im_le_tan_mul_re_of_mem_closedSector {θ : ℝ} (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi / 2) {w : ℂ} (hw0 : w ≠ 0) (hw : w ∈ Complex.closedSector θ) :
    ‖w‖ ≤ (1 + Real.tan θ) * w.re := by
  rcases (Complex.mem_closedSector_iff.mp hw).resolve_left hw0 with harg
  have hre : 0 < w.re :=
    by_contra fun hle ↦ by push Not at hle; linarith [abs_arg_ge_pi_div_two_of_re_nonpos hw0 hle]
  have him : |w.im| ≤ Real.tan θ * w.re := by
    rw [← div_le_iff₀ hre, ← tan_abs_arg_of_re_pos hre]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg w.arg, Real.pi_pos],
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩ ⟨by linarith [Real.pi_pos], hθπ⟩ harg
  have htri := Complex.norm_le_abs_re_add_abs_im w; rw [abs_of_pos hre] at htri; linarith

private lemma neg_smul_one_vadd_eq_subScalar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B : Y →ₗ.[ℂ] Y) (w : ℂ) : ((-w) • (1 : Y →L[ℂ] Y)).toLinearMap +ᵥ B = B.subScalar w := by
  refine LinearPMap.ext (by simp [subScalar_domain]) fun x hx1 hx2 ↦ ?_
  rw [LinearPMap.vadd_apply, LinearPMap.subScalar_apply,
    show (⟨x, hx1⟩ : B.domain) = ⟨x, by simpa [subScalar_domain] using hx2⟩ from Subtype.ext rfl]
  simp [neg_smul]; module

/-- Conjugation symmetry of the resolvent of a real-shifted complexified operator
$A_{\mathbb{C}} + a I$. -/
lemma resolvent_subScalar_conj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X →ₗ.[ℝ] X} {a : ℝ} {z : ℂ}
    (hz : z ∈ (A.complexify.subScalar (-(a : ℂ))).resolventSet) (w : Complexification X) :
    (A.complexify.subScalar (-(a : ℂ))).resolvent (star z) w =
      conj X ((A.complexify.subScalar (-(a : ℂ))).resolvent z (conj X w)) := by
  have hz' := TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mp hz
  have hstar : star z + (-(a : ℂ)) = star (z + (-(a : ℂ))) := by simp
  have hzstar' := hstar ▸ conj_mem_resolventSet_complexify_iff.mpr hz'
  rw [TauCeti.LinearPMap.resolvent_subScalar hzstar',
    TauCeti.LinearPMap.resolvent_subScalar hz', hstar, resolvent_complexify_conj hz']

/-- Shifting a complex point outside the closed sector $\overline{\Sigma}_\theta$ ($0 < \theta <
\pi / 2$) leftward by $r > 0$ keeps it outside $\overline{\Sigma}_\theta$. -/
lemma notMem_closedSector_sub_ofReal {θ r : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2)
    (hr : 0 < r) {z : ℂ} (hz : z ∉ Complex.closedSector θ) :
    z - (r : ℂ) ∉ Complex.closedSector θ := by
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz ⊢
  rcases le_or_gt z.re 0 with hz_le | hz_pos
  · have hlt : (z - (r : ℂ)).re < 0 := by simp; linarith
    have hne : z - (r : ℂ) ≠ 0 := fun h ↦ by simp [h] at hlt
    exact ⟨hne, hθπ.trans_le (abs_arg_ge_pi_div_two_of_re_nonpos hne hlt.le)⟩
  · have htan_lt : Real.tan θ < |z.im| / z.re := by
      rw [← tan_abs_arg_of_re_pos hz_pos]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hθπ⟩
        ⟨by linarith [abs_nonneg z.arg, Real.pi_pos],
          Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)⟩ hz.2
    have him_pos : 0 < |z.im| := lt_trans (mul_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθπ)
      hz_pos) ((lt_div_iff₀ hz_pos).mp htan_lt)
    have hne : z - (r : ℂ) ≠ 0 := fun h ↦ by
      have h0 := congrArg Complex.im h; simp at h0; simp [h0] at him_pos
    refine ⟨hne, ?_⟩
    rcases le_or_gt (z - (r : ℂ)).re 0 with hsub_le | hsub_pos
    · exact hθπ.trans_le (abs_arg_ge_pi_div_two_of_re_nonpos hne hsub_le)
    · have htan_s : Real.tan θ < Real.tan |(z - (r : ℂ)).arg| := by
        rw [tan_abs_arg_of_re_pos hsub_pos, lt_div_iff₀ hsub_pos]
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re, Complex.ofReal_re]
        nlinarith [Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθπ, (lt_div_iff₀ hz_pos).mp htan_lt]
      exact (Real.strictMonoOn_tan.lt_iff_lt ⟨by linarith [Real.pi_pos], hθπ⟩
        ⟨by linarith [abs_nonneg (z - (r : ℂ)).arg, Real.pi_pos],
          Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hsub_pos)⟩).mp htan_s

/-- Distance from a point $z \notin \overline{\Sigma}_\theta$ ($0 < \theta < \pi / 2$) to a
positive real shift $r > 0$ is at least $r \sin\theta$. -/
lemma norm_sub_ofReal_ge_sin_mul {θ r : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2)
    (hr : 0 < r) {z : ℂ} (hz : z ∉ Complex.closedSector θ) :
    r * Real.sin θ ≤ ‖z - (r : ℂ)‖ := by
  have hsin_nn : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).le
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθπ⟩
  rcases le_or_gt z.re 0 with hz_le | hz_pos
  · have hre : r ≤ ‖z - (r : ℂ)‖ := by
      have h1 : |r - z.re| ≤ ‖z - (r : ℂ)‖ := by
        simpa [Complex.sub_re, Complex.ofReal_re, abs_sub_comm] using Complex.abs_re_le_norm (z - r)
      exact (le_abs_self (r - z.re)).trans' (by linarith) |>.trans h1
    exact (mul_le_of_le_one_right hr.le (Real.sin_le_one θ)).trans hre
  · rw [Complex.mem_closedSector_iff, not_or, not_le] at hz
    have htan_lt : Real.tan θ < |z.im| / z.re := by
      rw [← tan_abs_arg_of_re_pos hz_pos]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hθπ⟩
        ⟨by linarith [abs_nonneg z.arg, Real.pi_pos],
          Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)⟩ hz.2
    have hsc : z.re * Real.sin θ < |z.im| * Real.cos θ := by
      have h1 := (lt_div_iff₀ hz_pos).mp htan_lt
      rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_lt_iff₀ hcos_pos] at h1
      linarith
    have hproj : r * Real.sin θ ≤ (r - z.re) * Real.sin θ + |z.im| * Real.cos θ := by linarith
    have hsq_le : ((r - z.re) * Real.sin θ + |z.im| * Real.cos θ) ^ 2 ≤ ‖z - (r : ℂ)‖ ^ 2 := by
      have hnorm : ‖z - (r : ℂ)‖ ^ 2 = (r - z.re) ^ 2 + |z.im| ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, sq_abs]; ring
      have hcs : ((r - z.re) * Real.sin θ + |z.im| * Real.cos θ) ^ 2 +
          ((r - z.re) * Real.cos θ - |z.im| * Real.sin θ) ^ 2 =
          ((r - z.re) ^ 2 + |z.im| ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      rw [Real.sin_sq_add_cos_sq, mul_one, ← hnorm] at hcs
      linarith [sq_nonneg ((r - z.re) * Real.cos θ - |z.im| * Real.sin θ)]
    nlinarith [mul_nonneg hr.le hsin_nn, norm_nonneg (z - (r : ℂ))]

/-- Neumann-series resolvent bound for a bounded perturbation `T` with `‖T‖ * R ≤ 1 / 2`. -/
lemma resolvent_vadd_half_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {B : Y →ₗ.[ℂ] Y} (T : Y →L[ℂ] Y) {z : ℂ} {R : ℝ} (hz : z ∈ B.resolventSet)
    (hBR : ‖B.resolvent z‖ ≤ R) (hTR : ‖T‖ * R ≤ 1 / 2) :
    z ∈ (T.toLinearMap +ᵥ B).resolventSet ∧ ‖(T.toLinearMap +ᵥ B).resolvent z‖ ≤ 2 * R := by
  have hlt : ‖T‖ * R < 1 := hTR.trans_lt (by norm_num)
  exact ⟨T.mem_resolventSet_vadd hz hBR hlt, (T.norm_resolvent_vadd_le hz hBR hlt).trans <|
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans hBR) (by norm_num)
      (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖T‖ * R)).trans_eq (by ring)⟩

/-- Resolvent membership and bound for the positively shifted operator $B + r I$ outside
$\overline{\Sigma}_\theta$. -/
lemma resolvent_subScalar_ofReal_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {B : Y →ₗ.[ℂ] Y} {θ K r : ℝ} {w : ℂ} (hB : B.IsSectorialOfAngle θ)
    (_hθπ : θ < Real.pi) (hbound : ∀ u ∉ Complex.closedSector θ, ‖u • B.resolvent u‖ ≤ K)
    (hw : w - (r : ℂ) ∉ Complex.closedSector θ) (hne : w - (r : ℂ) ≠ 0) :
    w ∈ (B.subScalar (-(r : ℂ))).resolventSet ∧
      ‖(B.subScalar (-(r : ℂ))).resolvent w‖ ≤ K / ‖w - (r : ℂ)‖ := by
  have hres' : w + -(r : ℂ) ∈ B.resolventSet := by
    simpa [sub_eq_add_neg] using hB.mem_resolventSet hw
  refine ⟨TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr hres', ?_⟩
  rw [TauCeti.LinearPMap.resolvent_subScalar hres', ← sub_eq_add_neg]
  have hsm := hbound (w - (r : ℂ)) hw; rw [norm_smul] at hsm
  exact (le_div_iff₀' (norm_pos_iff.mpr hne)).mpr hsm

/-- Spectral shift stability for sectorial operators (Henry [1981, §1.3]): if $B$ is sectorial of
angle $\omega < \pi / 2$ and $0 \in \rho(B)$, then there exists $\delta > 0$ such that
$B - \delta I$ remains sectorial of some angle $\omega' < \pi / 2$. -/
theorem isSectorialOfAngle_subScalar_pos_of_zero_mem_resolventSet
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {B : Y →ₗ.[ℂ] Y} {ω : ℝ} (hB : B.IsSectorialOfAngle ω) (hω : ω < Real.pi / 2)
    (h0 : (0 : ℂ) ∈ B.resolventSet) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ω' : ℝ, ω' < Real.pi / 2 ∧
      (B.subScalar (δ : ℂ)).IsSectorialOfAngle ω' := by
  let θ : ℝ := (ω + Real.pi / 2) / 2
  have hωθ : ω < θ := by dsimp only [θ]; linarith
  have hθπ : θ < Real.pi / 2 := by dsimp only [θ]; linarith
  have hθ0 : 0 < θ := lt_of_le_of_lt hB.nonneg hωθ
  obtain ⟨K, _, hbound⟩ := hB.exists_resolvent_bound hωθ (by linarith [Real.pi_pos])
  let R₀ : ℝ := ‖B.resolvent 0‖ + 1; have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  let r₁ : ℝ := 1 / (2 * R₀); have hr₁ : 0 < r₁ := by dsimp only [r₁]; positivity
  have htanθ_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθπ
  let δ : ℝ := r₁ / (3 * (1 + Real.tan θ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ r₁ / 3 := div_le_div_of_nonneg_left hr₁.le (by positivity) (by linarith)
  have hball_res : ∀ w : ℂ, ‖w‖ ≤ r₁ → w ∈ B.resolventSet ∧ ‖B.resolvent w‖ ≤ 2 * R₀ :=
    fun w hw ↦ by
      let T : Y →L[ℂ] Y := (-w) • (1 : Y →L[ℂ] Y)
      have hT_norm : ‖T‖ ≤ r₁ := by
        rw [norm_smul, norm_neg]
        exact (mul_le_of_le_one_right (norm_nonneg w) ContinuousLinearMap.norm_id_le).trans hw
      obtain ⟨h0_sub, hnv⟩ := resolvent_vadd_half_bound T h0 (by dsimp only [R₀]; linarith) <|
        (mul_le_mul_of_nonneg_right hT_norm hR₀.le).trans_eq
          (by dsimp only [r₁]; field_simp [hR₀.ne'])
      rw [neg_smul_one_vadd_eq_subScalar] at h0_sub hnv
      have hw_res : w ∈ B.resolventSet := by
        simpa only [zero_add] using TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mp h0_sub
      rw [TauCeti.LinearPMap.resolvent_subScalar (by simpa only [zero_add] using hw_res),
        zero_add] at hnv
      exact ⟨hw_res, hnv⟩
  set G : Y →ₗ.[ℂ] Y := -(B.subScalar (δ : ℂ))
  have hG_res_iff : ∀ z : ℂ, z ∈ G.resolventSet ↔ -z + (δ : ℂ) ∈ B.resolventSet := fun z ↦ by
    dsimp only [G]; rw [show z = -(-z) from (neg_neg z).symm, LinearPMap.mem_resolventSet_neg_iff,
      TauCeti.LinearPMap.mem_resolventSet_subScalar_iff, neg_neg]
  have hG_res_eq : ∀ {z : ℂ}, -z + (δ : ℂ) ∈ B.resolventSet →
      G.resolvent z = -B.resolvent (-z + (δ : ℂ)) := fun {z} hz ↦ by
    dsimp only [G]; rw [show z = -(-z) from (neg_neg z).symm,
      LinearPMap.resolvent_neg (TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr hz),
      TauCeti.LinearPMap.resolvent_subScalar hz, neg_neg]
  let M : ℝ := max 1 (2 * K)
  have hstrip : ∀ z : ℂ, -(δ / 2) < z.re → z ∈ G.resolventSet ∧ ‖z • G.resolvent z‖ ≤ M :=
    fun z hz ↦ by
      let w : ℂ := -z + (δ : ℂ)
      have hzn : ‖z‖ ≤ δ + ‖w‖ := by
        rw [show z = (δ : ℂ) - w by dsimp only [w]; ring]
        exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le])
      by_cases hws : ‖w‖ ≤ r₁ / 2
      · obtain ⟨hw_res, hw_rb⟩ := hball_res w (hws.trans (by linarith))
        refine ⟨(hG_res_iff z).mpr hw_res, ?_⟩
        rw [hG_res_eq hw_res, smul_neg, norm_neg, norm_smul]
        calc ‖z‖ * ‖B.resolvent w‖ ≤ r₁ * (2 * R₀) :=
              mul_le_mul (by linarith) hw_rb (norm_nonneg _) hr₁.le
          _ = 1 := by dsimp only [r₁]; field_simp [hR₀.ne']
          _ ≤ M := le_max_left _ _
      · push Not at hws
        have hw_not : w ∉ Complex.closedSector θ := fun hw_mem ↦ by
          have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hws; linarith
          have h1 := abs_im_le_tan_mul_re_of_mem_closedSector hθ0 hθπ hw0 hw_mem
          have hw_re : w.re < 3 * δ / 2 := by simp [w]; linarith
          have h2 : (1 + Real.tan θ) * w.re ≤ r₁ / 2 :=
            (mul_le_mul_of_nonneg_left hw_re.le (by positivity)).trans_eq
              (by dsimp only [δ]; field_simp [(by positivity : 0 < 1 + Real.tan θ).ne'])
          linarith
        have hw_res : w ∈ B.resolventSet :=
          (hB.mono hωθ.le (by linarith [Real.pi_pos])).mem_resolventSet hw_not
        refine ⟨(hG_res_iff z).mpr hw_res, ?_⟩
        rw [hG_res_eq hw_res, smul_neg, norm_neg, norm_smul]
        calc ‖z‖ * ‖B.resolvent w‖ ≤ (2 * ‖w‖) * ‖B.resolvent w‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ = 2 * ‖w • B.resolvent w‖ := by rw [norm_smul]; ring
          _ ≤ 2 * K := mul_le_mul_of_nonneg_left (hbound w hw_not) (by norm_num)
          _ ≤ M := le_max_right _ _
  have hdense : Dense (G.domain : Set Y) := by
    simpa only [G, LinearPMap.neg_domain, subScalar_domain] using hB.dense_domain
  have hsec := LinearPMap.isSectorialOfAngle_neg_subScalar_of_re_gt (G := G)
    (r₀ := -(δ / 2)) (r' := 0) (M := M) hdense (by linarith) le_rfl (by positivity)
    (fun z hz ↦ (hstrip z hz).1) (fun z hz ↦ (hstrip z hz).2)
  have hG_eq : -LinearPMap.subScalar G ((0 : ℝ) : ℂ) = B.subScalar (δ : ℂ) := by
    dsimp only [G]; rw [Complex.ofReal_zero, LinearPMap.subScalar_zero, neg_neg]
  rw [hG_eq] at hsec
  exact ⟨δ, hδ_pos, Real.pi / 2 - Real.arctan (1 / (2 * M)),
    by linarith [Real.arctan_pos.mpr (by positivity : 0 < 1 / (2 * M))], hsec⟩

end SectorGeometryHelpers

/-! ### Shifted and unshifted real sectorial operators -/

section RealSectorialDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real unbounded operator $A : D(A) \subseteq X \to X$ is *shifted real sectorial* with shift
$a \in \mathbb{R}$ and angle $\omega \in [0, \pi / 2)$ if $0 \in \rho(A_{\mathbb{C}} + a I)$ and
$A_{\mathbb{C}} + a I = \mathrm{subScalar}(A_{\mathbb{C}}, -a)$ is sectorial of angle $\omega$. -/
def IsShiftedRealSectorial (A : X →ₗ.[ℝ] X) (a ω : ℝ) : Prop :=
  ω < Real.pi / 2 ∧
    (0 : ℂ) ∈ (A.complexify.subScalar (-(a : ℂ))).resolventSet ∧
    (A.complexify.subScalar (-(a : ℂ))).IsSectorialOfAngle ω

lemma isShiftedRealSectorial_def (A : X →ₗ.[ℝ] X) (a ω : ℝ) :
    A.IsShiftedRealSectorial a ω ↔
      ω < Real.pi / 2 ∧ (0 : ℂ) ∈ (A.complexify.subScalar (-(a : ℂ))).resolventSet ∧
        (A.complexify.subScalar (-(a : ℂ))).IsSectorialOfAngle ω := Iff.rfl

@[simp, grind =]
lemma isShiftedRealSectorial_iff (A : X →ₗ.[ℝ] X) (a ω : ℝ) :
    A.IsShiftedRealSectorial a ω ↔
      ω < Real.pi / 2 ∧ (0 : ℂ) ∈ (A.complexify.subScalar (-(a : ℂ))).resolventSet ∧
        (A.complexify.subScalar (-(a : ℂ))).IsSectorialOfAngle ω := Iff.rfl

/-- An unbounded operator $A : D(A) \subseteq X \to X$ on a real normed space is *real sectorial*
if there exist a shift $a \in \mathbb{R}$ and an angle $\omega \in [0, \pi / 2)$ witnessing
`A.IsShiftedRealSectorial a ω`. -/
def IsRealSectorial (A : X →ₗ.[ℝ] X) : Prop := ∃ a ω : ℝ, A.IsShiftedRealSectorial a ω

lemma isRealSectorial_def (A : X →ₗ.[ℝ] X) :
    A.IsRealSectorial ↔ ∃ a ω : ℝ, A.IsShiftedRealSectorial a ω := Iff.rfl

@[simp, grind =]
lemma isRealSectorial_iff (A : X →ₗ.[ℝ] X) :
    A.IsRealSectorial ↔ ∃ a ω : ℝ, A.IsShiftedRealSectorial a ω := Iff.rfl

namespace IsShiftedRealSectorial

variable {A : X →ₗ.[ℝ] X} {a ω : ℝ}

lemma nonneg (hA : A.IsShiftedRealSectorial a ω) : 0 ≤ ω := hA.2.2.nonneg

lemma lt_pi_div_two (hA : A.IsShiftedRealSectorial a ω) : ω < Real.pi / 2 := hA.1

lemma zero_mem_resolventSet (hA : A.IsShiftedRealSectorial a ω) :
    (0 : ℂ) ∈ (A.complexify.subScalar (-(a : ℂ))).resolventSet := hA.2.1

lemma isSectorialOfAngle (hA : A.IsShiftedRealSectorial a ω) :
    (A.complexify.subScalar (-(a : ℂ))).IsSectorialOfAngle ω := hA.2.2

/-- The point $-a$ belongs to the real resolvent set of $A$. -/
lemma neg_shift_mem_resolventSet (hA : A.IsShiftedRealSectorial a ω) : -a ∈ A.resolventSet := by
  have h0 : (0 : ℂ) + (-(a : ℂ)) ∈ A.complexify.resolventSet :=
    TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mp hA.zero_mem_resolventSet
  rw [zero_add, ← Complex.ofReal_neg] at h0; exact ofReal_mem_resolventSet_complexify_iff.mp h0

/-- The shifted operator $A + a I = \mathrm{subScalar}(A, -a)$ has $0$ in its real resolvent set. -/
lemma zero_mem_subScalar_resolventSet (hA : A.IsShiftedRealSectorial a ω) :
    (0 : ℝ) ∈ (A.subScalar (-a)).resolventSet :=
  TauCeti.LinearPMap.mem_resolventSet_subScalar_iff.mpr
    (by simpa only [zero_add] using hA.neg_shift_mem_resolventSet)

/-- Every shifted real sectorial operator is closed. -/
theorem isClosed (hA : A.IsShiftedRealSectorial a ω) : A.IsClosed :=
  isClosed_of_mem_resolventSet hA.neg_shift_mem_resolventSet

/-- Every shifted real sectorial operator has dense domain in $X$. -/
theorem dense_domain (hA : A.IsShiftedRealSectorial a ω) : Dense (A.domain : Set X) := by
  intro x
  have hcl : ofReal x ∈
      _root_.closure ((A.complexify.subScalar (-(a : ℂ))).domain : Set (Complexification X)) :=
    hA.isSectorialOfAngle.dense_domain (ofReal x)
  rw [subScalar_domain, complexify_domain] at hcl
  have him : reCLM X (ofReal x) ∈
      _root_.closure (reCLM X '' (A.domain.complexify : Set (Complexification X))) :=
    image_closure_subset_closure_image (reCLM X).continuous ⟨ofReal x, hcl, rfl⟩
  rw [reCLM_apply, ofReal_re] at him; refine closure_mono ?_ him
  rintro _ ⟨z, hz, rfl⟩; rw [reCLM_apply]; exact ((A.domain.mem_complexify_iff z).mp hz).1

lemma mono (hA : A.IsShiftedRealSectorial a ω) {ω' : ℝ} (hω : ω ≤ ω') (hω' : ω' < Real.pi / 2) :
    A.IsShiftedRealSectorial a ω' :=
  ⟨hω', hA.zero_mem_resolventSet, hA.isSectorialOfAngle.mono hω (by linarith [Real.pi_pos])⟩

lemma isRealSectorial (hA : A.IsShiftedRealSectorial a ω) : A.IsRealSectorial := ⟨a, ω, hA⟩

end IsShiftedRealSectorial

/-- Every real sectorial operator is closed. -/
theorem IsRealSectorial.isClosed {A : X →ₗ.[ℝ] X} (hA : A.IsRealSectorial) : A.IsClosed :=
  let ⟨_, _, h⟩ := hA; h.isClosed

/-- Every real sectorial operator has dense domain in $X$. -/
theorem IsRealSectorial.dense_domain {A : X →ₗ.[ℝ] X} (hA : A.IsRealSectorial) :
    Dense (A.domain : Set X) :=
  let ⟨_, _, h⟩ := hA; h.dense_domain

end RealSectorialDefs

end LinearPMap

end
