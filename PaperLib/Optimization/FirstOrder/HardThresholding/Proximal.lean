/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.SparseSphere.Basic

/-!
# Hard Thresholding, Proximal $\ell_0$ Optimality, and Symmetric-Difference Perturbation Bounds

This module develops the scalar and coordinatewise Euclidean hard-thresholding operators, their
exact proximal variational optimality for weighted and uniform $\ell_0$ penalties, their positive
diagonal rescaling equivariance and residual norm bounds, and their sharp symmetric-difference
quasi-nonexpansiveness inequality together with two-dimensional discontinuity and tightness
benchmarks.

## Main declarations

- `PaperLib.Real.closedHardThreshold`, `PaperLib.Real.l0ProxObj`,
  `PaperLib.Real.l0ProxObj_closedHardThreshold_eq_min`,
  `PaperLib.Real.l0ProxObj_closedHardThreshold_le`,
  `PaperLib.Real.eq_closedHardThreshold_of_forall_l0ProxObj_le`,
  `PaperLib.Real.forall_l0ProxObj_le_iff_of_abs_eq`: scalar closed hard thresholding, scalar
  $\ell_0$ proximal objective, global minimization, off-threshold uniqueness, and boundary
  minimizer pair $\{0, z\}$.
- `PaperLib.EuclideanSpace.vecSupport`, `PaperLib.EuclideanSpace.weightedL0Penalty`,
  `PaperLib.EuclideanSpace.closedHardThreshold`, `PaperLib.EuclideanSpace.uniformHardThreshold`:
  finite coordinate support bridged to `EuclideanSpace.l0Norm`, weighted $\ell_0$ penalty, and
  non-uniform and uniform coordinatewise closed hard-thresholding operators with diagonal positive
  rescaling equivariance.
- `PaperLib.EuclideanSpace.weightedL0ProxObj`, `PaperLib.EuclideanSpace.uniformL0ProxObj`,
  `PaperLib.EuclideanSpace.weightedL0ProxObj_closedHardThreshold_le`,
  `PaperLib.EuclideanSpace.uniformL0ProxObj_uniformHardThreshold_le`,
  `PaperLib.EuclideanSpace.eq_uniformHardThreshold_of_forall_uniformL0ProxObj_le`,
  `PaperLib.EuclideanSpace.norm_uniformHardThreshold_sub_self_le_sqrt_sub`,
  `PaperLib.EuclideanSpace.norm_uniformHardThreshold_sub_self_le`: multivariate proximal $\ell_0$
  global minimization, generic uniqueness, and sharp deadzone residual bounds.
- `PaperLib.EuclideanSpace.norm_closedHardThreshold_sub_le`,
  `PaperLib.EuclideanSpace.norm_uniformHardThreshold_sub_le`,
  `PaperLib.EuclideanSpace.not_continuous_uniformHardThreshold_one_fin_two`,
  `PaperLib.EuclideanSpace.exists_fin_two_uniformHardThreshold_symmDiff_sharp`:
  symmetric-difference quasi-nonexpansiveness for non-uniform and uniform closed hard thresholding,
  discontinuity on `EuclideanSpace ℝ (Fin 2)`, and asymptotic tightness of the
  $\lambda \sqrt{|S_x \triangle S_y|}$ jump term.
-/

public section

/-! ### 1. Scalar hard thresholding and scalar $\ell_0$ proximal objective -/

namespace PaperLib.Real

/-- Scalar closed hard-thresholding operator: $H_\lambda(x) = x$ if $\lambda \le |x|$ and $0$
otherwise. -/
@[expose] noncomputable def closedHardThreshold (lam x : ℝ) : ℝ := if lam ≤ |x| then x else 0

/-- Definitional equality for `PaperLib.Real.closedHardThreshold`. -/
lemma closedHardThreshold_def (lam x : ℝ) :
    closedHardThreshold lam x = if lam ≤ |x| then x else 0 := rfl

/-- Active branch of `PaperLib.Real.closedHardThreshold`: when $\lambda \le |x|$,
$H_\lambda(x) = x$. -/
@[simp, grind =] lemma closedHardThreshold_of_le {lam x : ℝ} (h : lam ≤ |x|) :
    closedHardThreshold lam x = x := by rw [closedHardThreshold_def, ite_eq_left h]

/-- Inactive branch of `PaperLib.Real.closedHardThreshold`: when $|x| < \lambda$,
$H_\lambda(x) = 0$. -/
@[simp, grind =] lemma closedHardThreshold_of_lt {lam x : ℝ} (h : |x| < lam) :
    closedHardThreshold lam x = 0 := by
  rw [closedHardThreshold_def, ite_eq_right (not_le_of_gt h)]

/-- At threshold $\lambda = 0$, scalar closed hard thresholding is the identity on $\mathbb{R}$. -/
@[grind =] lemma closedHardThreshold_zero_left (x : ℝ) : closedHardThreshold 0 x = x :=
  closedHardThreshold_of_le (abs_nonneg x)

/-- For strictly positive threshold $0 < \lambda$, scalar closed hard thresholding maps $0$ to
$0$. -/
@[grind =] lemma closedHardThreshold_zero_right_of_pos {lam : ℝ} (hlam : 0 < lam) :
    closedHardThreshold lam 0 = 0 :=
  closedHardThreshold_of_lt (by simpa only [abs_zero] using hlam)

/-- Scalar closed hard thresholding is odd in its input $x$ for every $\lambda \in \mathbb{R}$. -/
@[simp, grind =] lemma closedHardThreshold_neg (lam x : ℝ) :
    closedHardThreshold lam (-x) = -closedHardThreshold lam x := by
  rcases le_or_gt lam |x| with h | h
  · rw [closedHardThreshold_of_le (by simpa only [abs_neg] using h), closedHardThreshold_of_le h]
  · rw [closedHardThreshold_of_lt (by simpa only [abs_neg] using h), closedHardThreshold_of_lt h,
      neg_zero]

/-- Positive scale equivariance of scalar closed hard thresholding: for $0 < c$,
$H_{c \lambda}(c x) = c H_\lambda(x)$. -/
theorem closedHardThreshold_mul_pos {c : ℝ} (hc : 0 < c) (lam x : ℝ) :
    closedHardThreshold (c * lam) (c * x) = c * closedHardThreshold lam x := by
  have habs : |c * x| = c * |x| := by rw [abs_mul, abs_of_pos hc]
  rcases le_or_gt lam |x| with h | h
  · rw [closedHardThreshold_of_le (by rw [habs]; exact mul_le_mul_of_nonneg_left h hc.le),
      closedHardThreshold_of_le h]
  · rw [closedHardThreshold_of_lt (by rw [habs]; exact mul_lt_mul_of_pos_left h hc),
      closedHardThreshold_of_lt h, mul_zero]

/-- Magnitude contraction: $|H_\lambda(x)| \le |x|$ for all $\lambda, x \in \mathbb{R}$. -/
theorem abs_closedHardThreshold_le_abs (lam x : ℝ) : |closedHardThreshold lam x| ≤ |x| := by
  rw [closedHardThreshold_def]; split_ifs
  · exact le_rfl
  · simp only [abs_zero, abs_nonneg]

/-- Active-support criterion: for $0 < \lambda$, $H_\lambda(x) \ne 0$ iff $\lambda \le |x|$. -/
theorem closedHardThreshold_ne_zero_iff {lam x : ℝ} (hlam : 0 < lam) :
    closedHardThreshold lam x ≠ 0 ↔ lam ≤ |x| := by
  refine ⟨fun hne ↦ ?_, fun hle h0 ↦ ?_⟩
  · by_contra hlt; exact hne (closedHardThreshold_of_lt (lt_of_not_ge hlt))
  · rw [closedHardThreshold_of_le hle] at h0; rw [h0, abs_zero] at hle; linarith

/-- Deadzone criterion: for $0 < \lambda$, $H_\lambda(x) = 0$ iff $|x| < \lambda$. -/
theorem closedHardThreshold_eq_zero_iff {lam x : ℝ} (hlam : 0 < lam) :
    closedHardThreshold lam x = 0 ↔ |x| < lam := by
  rw [← not_iff_not, ← ne_eq, closedHardThreshold_ne_zero_iff hlam, not_lt]

/-- Strict deadzone residual bound: if $0 < \lambda$ and $H_\lambda(x) = 0$, then
$|H_\lambda(x) - x| < \lambda$. -/
theorem abs_closedHardThreshold_sub_self_lt {lam x : ℝ} (hlam : 0 < lam)
    (h0 : closedHardThreshold lam x = 0) : |closedHardThreshold lam x - x| < lam := by
  simpa only [h0, zero_sub, abs_neg] using (closedHardThreshold_eq_zero_iff hlam).mp h0

/-- Global scalar residual bound: for $0 \le \lambda$, $|H_\lambda(x) - x| \le \lambda$. -/
theorem abs_closedHardThreshold_sub_self_le {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    |closedHardThreshold lam x - x| ≤ lam := by
  rcases le_or_gt lam |x| with h | h
  · simpa only [closedHardThreshold_of_le h, sub_self, abs_zero] using hlam
  · rw [closedHardThreshold_of_lt h, zero_sub, abs_neg]; exact h.le

/-- Scalar $\ell_0$ proximal objective
$\psi_{\lambda, z}(w) = \frac{1}{2}(w - z)^2 + \frac{1}{2}\lambda^2 \mathbf{1}_{w \ne 0}$. -/
@[expose] noncomputable def l0ProxObj (lam z w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (w - z) ^ 2 + (1 / 2 : ℝ) * lam ^ 2 * (if w = 0 then 0 else 1)

/-- Definitional equality for `PaperLib.Real.l0ProxObj`. -/
lemma l0ProxObj_def (lam z w : ℝ) : l0ProxObj lam z w =
    (1 / 2 : ℝ) * (w - z) ^ 2 + (1 / 2 : ℝ) * lam ^ 2 * (if w = 0 then 0 else 1) := rfl

/-- Evaluation of `PaperLib.Real.l0ProxObj` at $w = 0$. -/
@[simp, grind =] lemma l0ProxObj_zero_right (lam z : ℝ) :
    l0ProxObj lam z 0 = (1 / 2 : ℝ) * z ^ 2 := by rw [l0ProxObj_def, ite_eq_left rfl]; ring

/-- Evaluation of `PaperLib.Real.l0ProxObj` at a nonzero point $w \ne 0$. -/
lemma l0ProxObj_of_ne_zero (lam z : ℝ) {w : ℝ} (hw : w ≠ 0) :
    l0ProxObj lam z w = (1 / 2 : ℝ) * (w - z) ^ 2 + (1 / 2 : ℝ) * lam ^ 2 := by
  rw [l0ProxObj_def, ite_eq_right hw, mul_one]

/-- Optimal scalar $\ell_0$ proximal value: for $0 \le \lambda$,
$\psi_{\lambda, z}(H_\lambda(z)) = \min(\frac{1}{2} z^2, \frac{1}{2} \lambda^2)$. -/
theorem l0ProxObj_closedHardThreshold_eq_min {lam : ℝ} (hlam : 0 ≤ lam) (z : ℝ) :
    l0ProxObj lam z (closedHardThreshold lam z) =
      min ((1 / 2 : ℝ) * z ^ 2) ((1 / 2 : ℝ) * lam ^ 2) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [closedHardThreshold_zero_left, l0ProxObj_def, sub_self]
    have hz : 0 ≤ (1 / 2 : ℝ) * z ^ 2 := by positivity
    have h0 : (1 / 2 : ℝ) * 0 ^ 2 + (1 / 2 : ℝ) * 0 ^ 2 * (if z = 0 then 0 else 1) = 0 := by ring
    rw [h0, show (1 / 2 : ℝ) * 0 ^ 2 = 0 by ring, min_eq_right hz]
  · rcases le_or_gt lam |z| with h | h
    · have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at h; linarith
      have hsq : lam ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ hpos.le h 2
      rw [closedHardThreshold_of_le h, l0ProxObj_of_ne_zero lam z hz0, sub_self,
        min_eq_right (by linarith)]; ring
    · have hsq : z ^ 2 ≤ lam ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) h.le 2
      rw [closedHardThreshold_of_lt h, l0ProxObj_zero_right, min_eq_left (by linarith)]

/-- Global optimality of scalar closed hard thresholding for the scalar $\ell_0$ proximal objective
when $0 \le \lambda$. -/
theorem l0ProxObj_closedHardThreshold_le {lam : ℝ} (hlam : 0 ≤ lam) (z w : ℝ) :
    l0ProxObj lam z (closedHardThreshold lam z) ≤ l0ProxObj lam z w := by
  rw [l0ProxObj_closedHardThreshold_eq_min hlam z]
  rcases eq_or_ne w 0 with rfl | hw
  · rw [l0ProxObj_zero_right]; exact min_le_left _ _
  · rw [l0ProxObj_of_ne_zero lam z hw]
    have hnn : 0 ≤ (1 / 2 : ℝ) * (w - z) ^ 2 := by positivity
    linarith [min_le_right ((1 / 2 : ℝ) * z ^ 2) ((1 / 2 : ℝ) * lam ^ 2)]

/-- Every global minimizer $u$ of $\psi_{\lambda, z}$ ($0 < \lambda$) satisfies $u = 0$ or
$u = z$. -/
theorem eq_zero_or_eq_self_of_forall_l0ProxObj_le {lam z u : ℝ} (hlam : 0 < lam)
    (hmin : ∀ w : ℝ, l0ProxObj lam z u ≤ l0ProxObj lam z w) : u = 0 ∨ u = z := by
  rcases eq_or_ne u 0 with rfl | hu
  · exact Or.inl rfl
  · refine Or.inr ?_
    rcases eq_or_ne z 0 with rfl | hz
    · have h0 := hmin 0
      rw [l0ProxObj_of_ne_zero lam 0 hu, l0ProxObj_zero_right] at h0
      nlinarith [sq_nonneg u, sq_pos_of_pos hlam]
    · have hz' := hmin z
      rw [l0ProxObj_of_ne_zero lam z hu, l0ProxObj_of_ne_zero lam z hz, sub_self] at hz'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Sub-threshold uniqueness: if $0 < \lambda$, $|z| < \lambda$, and $u$ minimizes
$\psi_{\lambda, z}$, then $u = 0$. -/
theorem eq_zero_of_forall_l0ProxObj_le_of_lt {lam z u : ℝ} (hlam : 0 < lam) (hz : |z| < lam)
    (hmin : ∀ w : ℝ, l0ProxObj lam z u ≤ l0ProxObj lam z w) : u = 0 := by
  rcases eq_zero_or_eq_self_of_forall_l0ProxObj_le hlam hmin with rfl | rfl
  · rfl
  · rcases eq_or_ne u 0 with rfl | hu
    · rfl
    · have h0 := hmin 0
      rw [l0ProxObj_of_ne_zero lam u hu, l0ProxObj_zero_right, sub_self] at h0
      have hsq : u ^ 2 < lam ^ 2 := by
        rw [← sq_abs u]; exact pow_lt_pow_left₀ hz (abs_nonneg u) two_ne_zero
      linarith

/-- Super-threshold uniqueness: if $0 < \lambda$, $\lambda < |z|$, and $u$ minimizes
$\psi_{\lambda, z}$, then $u = z$. -/
theorem eq_self_of_forall_l0ProxObj_le_of_gt {lam z u : ℝ} (hlam : 0 < lam) (hz : lam < |z|)
    (hmin : ∀ w : ℝ, l0ProxObj lam z u ≤ l0ProxObj lam z w) : u = z := by
  rcases eq_zero_or_eq_self_of_forall_l0ProxObj_le hlam hmin with rfl | rfl
  · have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hz; linarith
    have h1 := hmin z
    rw [l0ProxObj_zero_right, l0ProxObj_of_ne_zero lam z hz0, sub_self] at h1
    have hsq : lam ^ 2 < z ^ 2 := by rw [← sq_abs z]; exact pow_lt_pow_left₀ hz hlam.le two_ne_zero
    linarith
  · rfl

/-- Generic scalar uniqueness: if $0 < \lambda$ and $|z| \ne \lambda$, then $H_\lambda(z)$ is the
unique global minimizer of $\psi_{\lambda, z}$. -/
theorem eq_closedHardThreshold_of_forall_l0ProxObj_le {lam z u : ℝ} (hlam : 0 < lam)
    (hne : |z| ≠ lam) (hmin : ∀ w : ℝ, l0ProxObj lam z u ≤ l0ProxObj lam z w) :
    u = closedHardThreshold lam z := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [closedHardThreshold_of_lt hlt]; exact eq_zero_of_forall_l0ProxObj_le_of_lt hlam hlt hmin
  · rw [closedHardThreshold_of_le hgt.le]; exact eq_self_of_forall_l0ProxObj_le_of_gt hlam hgt hmin

/-- Boundary characterization of scalar $\ell_0$ proximal minimizers: when $0 < \lambda$ and
$|z| = \lambda$, $u$ minimizes $\psi_{\lambda, z}$ over $\mathbb{R}$ iff $u = 0$ or $u = z$. -/
theorem forall_l0ProxObj_le_iff_of_abs_eq {lam z u : ℝ} (hlam : 0 < lam) (heq : |z| = lam) :
    (∀ w : ℝ, l0ProxObj lam z u ≤ l0ProxObj lam z w) ↔ u = 0 ∨ u = z := by
  refine ⟨eq_zero_or_eq_self_of_forall_l0ProxObj_le hlam, ?_⟩
  have hz2 : z ^ 2 = lam ^ 2 := by rw [← sq_abs z, heq]
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at heq; linarith
  rintro (rfl | rfl) w
  · have hval : l0ProxObj lam z 0 = l0ProxObj lam z (closedHardThreshold lam z) := by
      rw [l0ProxObj_closedHardThreshold_eq_min hlam.le z, l0ProxObj_zero_right, hz2, min_self]
    rw [hval]; exact l0ProxObj_closedHardThreshold_le hlam.le z w
  · have hval : l0ProxObj lam u u = l0ProxObj lam u (closedHardThreshold lam u) := by
      rw [l0ProxObj_closedHardThreshold_eq_min hlam.le u, l0ProxObj_of_ne_zero lam u hz0,
        sub_self, hz2, min_self]; ring
    rw [hval]; exact l0ProxObj_closedHardThreshold_le hlam.le u w

end PaperLib.Real

/-! ### 2. Coordinate support, weighted $\ell_0$ penalty, and Euclidean hard thresholding -/

section EuclideanSpaceAPI

open EuclideanSpace

namespace PaperLib.EuclideanSpace

section Pointwise

variable {ι : Type*}

/-- Coordinatewise non-uniform closed hard-thresholding operator $\mathcal{H}_\Lambda(x)$ on
`EuclideanSpace ℝ ι`, defined by $(\mathcal{H}_\Lambda(x))_i = H_{\Lambda_i}(x_i)$. -/
@[expose] noncomputable def closedHardThreshold (lam x : _root_.EuclideanSpace ℝ ι) :
    _root_.EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ PaperLib.Real.closedHardThreshold (lam i) (x i)

/-- Definitional equality for `PaperLib.EuclideanSpace.closedHardThreshold`. -/
lemma closedHardThreshold_def (lam x : _root_.EuclideanSpace ℝ ι) :
    closedHardThreshold lam x =
      WithLp.toLp 2 fun i ↦ PaperLib.Real.closedHardThreshold (lam i) (x i) := rfl

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.closedHardThreshold`. -/
@[simp, grind =] lemma closedHardThreshold_apply (lam x : _root_.EuclideanSpace ℝ ι) (i : ι) :
    (closedHardThreshold lam x) i = PaperLib.Real.closedHardThreshold (lam i) (x i) := rfl

/-- Coordinatewise uniform closed hard-thresholding operator $\mathcal{H}_\lambda(x)$ on
`EuclideanSpace ℝ ι`, defined by $(\mathcal{H}_\lambda(x))_i = H_\lambda(x_i)$. -/
@[expose] noncomputable def uniformHardThreshold (lam : ℝ) (x : _root_.EuclideanSpace ℝ ι) :
    _root_.EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ PaperLib.Real.closedHardThreshold lam (x i)

/-- Definitional equality for `PaperLib.EuclideanSpace.uniformHardThreshold`. -/
lemma uniformHardThreshold_def (lam : ℝ) (x : _root_.EuclideanSpace ℝ ι) :
    uniformHardThreshold lam x =
      WithLp.toLp 2 fun i ↦ PaperLib.Real.closedHardThreshold lam (x i) := rfl

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.uniformHardThreshold`. -/
@[simp, grind =] lemma uniformHardThreshold_apply (lam : ℝ) (x : _root_.EuclideanSpace ℝ ι)
    (i : ι) : (uniformHardThreshold lam x) i = PaperLib.Real.closedHardThreshold lam (x i) := rfl

/-- Uniform hard thresholding equals non-uniform closed hard thresholding with constant weight
vector. -/
theorem uniformHardThreshold_eq_closedHardThreshold_const (lam : ℝ)
    (x : _root_.EuclideanSpace ℝ ι) :
    uniformHardThreshold lam x = closedHardThreshold (WithLp.toLp 2 fun _ : ι ↦ lam) x := rfl

/-- At $\lambda = 0$, uniform hard thresholding is the identity on `EuclideanSpace ℝ ι`. -/
@[simp, grind =] lemma uniformHardThreshold_zero_left (x : _root_.EuclideanSpace ℝ ι) :
    uniformHardThreshold 0 x = x := by
  ext i; exact PaperLib.Real.closedHardThreshold_zero_left (x i)

/-- Positive diagonal rescaling equivariance of `PaperLib.EuclideanSpace.closedHardThreshold`: if
$0 < m_i$ for every $i \in \iota$, scaling thresholds and coordinates by $m_i$ scales the output by
$m_i$. -/
theorem closedHardThreshold_diag_mul {m : ι → ℝ} (hm : ∀ i : ι, 0 < m i)
    (lam x : _root_.EuclideanSpace ℝ ι) :
    closedHardThreshold (WithLp.toLp 2 fun i ↦ m i * lam i)
        (WithLp.toLp 2 fun i ↦ m i * x i) =
      WithLp.toLp 2 fun i ↦ m i * (closedHardThreshold lam x) i := by
  ext i; exact PaperLib.Real.closedHardThreshold_mul_pos (hm i) (lam i) (x i)

/-- Positive scalar rescaling equivariance of `PaperLib.EuclideanSpace.uniformHardThreshold`: for
$0 < c$, $\mathcal{H}_{c \lambda}(c x) = c \mathcal{H}_\lambda(x)$. -/
theorem uniformHardThreshold_smul_pos {c : ℝ} (hc : 0 < c) (lam : ℝ)
    (x : _root_.EuclideanSpace ℝ ι) :
    uniformHardThreshold (c * lam) (c • x) = c • uniformHardThreshold lam x := by
  ext i; exact PaperLib.Real.closedHardThreshold_mul_pos hc lam (x i)

end Pointwise

section SupportAndProximal

variable {ι : Type*} [Fintype ι]

/-- Finite coordinate support $\{i \in \iota : x_i \ne 0\}$ of $x \in \mathbb{R}^\iota$. -/
@[expose] noncomputable def vecSupport (x : _root_.EuclideanSpace ℝ ι) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ x i ≠ 0

/-- Definitional equality for `PaperLib.EuclideanSpace.vecSupport`. -/
lemma vecSupport_def (x : _root_.EuclideanSpace ℝ ι) :
    vecSupport x = by classical exact Finset.univ.filter fun i ↦ x i ≠ 0 := rfl

/-- Coordinate membership in `PaperLib.EuclideanSpace.vecSupport`. -/
@[simp, grind =] lemma mem_vecSupport_iff {x : _root_.EuclideanSpace ℝ ι} {i : ι} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by classical simp [vecSupport_def]

/-- The cardinality of `PaperLib.EuclideanSpace.vecSupport x` equals
`EuclideanSpace.l0Norm x`. -/
@[simp, grind =] lemma card_vecSupport_eq_l0Norm (x : _root_.EuclideanSpace ℝ ι) :
    (vecSupport x).card = l0Norm x := by classical rw [vecSupport_def, l0Norm_def]

/-- The coordinate support of $0$ is empty. -/
@[simp, grind =] lemma vecSupport_zero : vecSupport (0 : _root_.EuclideanSpace ℝ ι) = ∅ := by
  ext i; simp

/-- Negation preserves `PaperLib.EuclideanSpace.vecSupport`. -/
@[simp, grind =] lemma vecSupport_neg (x : _root_.EuclideanSpace ℝ ι) :
    vecSupport (-x) = vecSupport x := by ext i; simp

/-- Exact characterization of empty coordinate support: `vecSupport x = ∅` iff $x = 0$. -/
theorem vecSupport_eq_empty_iff (x : _root_.EuclideanSpace ℝ ι) : vecSupport x = ∅ ↔ x = 0 := by
  rw [← Finset.card_eq_zero, card_vecSupport_eq_l0Norm, l0Norm_eq_zero_iff]

/-- Nonzero scalar multiplication preserves `PaperLib.EuclideanSpace.vecSupport`. -/
theorem vecSupport_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x : _root_.EuclideanSpace ℝ ι) :
    vecSupport (c • x) = vecSupport x := by ext i; simp [hc]

/-- Weighted $\ell_0$ penalty $\mathcal{P}_\Lambda(x) = \sum_{i \in \mathrm{supp}(x)} \Lambda_i^2$
on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def weightedL0Penalty (lam x : _root_.EuclideanSpace ℝ ι) : ℝ :=
  ∑ i ∈ vecSupport x, (lam i) ^ 2

/-- Definitional equality for `PaperLib.EuclideanSpace.weightedL0Penalty`. -/
lemma weightedL0Penalty_def (lam x : _root_.EuclideanSpace ℝ ι) :
    weightedL0Penalty lam x = ∑ i ∈ vecSupport x, (lam i) ^ 2 := rfl

/-- Ambient-sum indicator representation of `PaperLib.EuclideanSpace.weightedL0Penalty`. -/
theorem weightedL0Penalty_eq_sum_ite (lam x : _root_.EuclideanSpace ℝ ι) :
    weightedL0Penalty lam x = ∑ i : ι, (lam i) ^ 2 * (if x i = 0 then 0 else 1) := by
  classical
  rw [weightedL0Penalty_def, vecSupport_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = 0 <;> simp [hi]

/-- At $x = 0$, the weighted $\ell_0$ penalty vanishes. -/
@[simp, grind =] lemma weightedL0Penalty_zero_right (lam : _root_.EuclideanSpace ℝ ι) :
    weightedL0Penalty lam 0 = 0 := by simp [weightedL0Penalty_def]

/-- With zero weight vector, the weighted $\ell_0$ penalty vanishes. -/
@[simp, grind =] lemma weightedL0Penalty_zero_left (x : _root_.EuclideanSpace ℝ ι) :
    weightedL0Penalty 0 x = 0 := by simp [weightedL0Penalty_def]

/-- Negating $x$ preserves `PaperLib.EuclideanSpace.weightedL0Penalty`. -/
@[simp, grind =] lemma weightedL0Penalty_neg (lam x : _root_.EuclideanSpace ℝ ι) :
    weightedL0Penalty lam (-x) = weightedL0Penalty lam x := by simp [weightedL0Penalty_def]

/-- Nonnegativity of `PaperLib.EuclideanSpace.weightedL0Penalty`. -/
theorem weightedL0Penalty_nonneg (lam x : _root_.EuclideanSpace ℝ ι) :
    0 ≤ weightedL0Penalty lam x :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (lam i)

/-- Constant-weight reduction: $\mathcal{P}_{c \mathbf{1}}(x) = c^2 \|x\|_0$. -/
theorem weightedL0Penalty_const (c : ℝ) (x : _root_.EuclideanSpace ℝ ι) :
    weightedL0Penalty (WithLp.toLp 2 fun _ : ι ↦ c) x = c ^ 2 * (l0Norm x : ℝ) := by
  rw [weightedL0Penalty_def]; simp [card_vecSupport_eq_l0Norm, mul_comm]

/-- Support membership criterion for `PaperLib.EuclideanSpace.closedHardThreshold` when
$0 < \Lambda_i$. -/
theorem mem_vecSupport_closedHardThreshold_iff {lam x : _root_.EuclideanSpace ℝ ι} {i : ι}
    (hlam : 0 < lam i) : i ∈ vecSupport (closedHardThreshold lam x) ↔ lam i ≤ |x i| := by
  rw [mem_vecSupport_iff, closedHardThreshold_apply,
    PaperLib.Real.closedHardThreshold_ne_zero_iff hlam]

/-- Support membership criterion for `PaperLib.EuclideanSpace.uniformHardThreshold` when
$0 < \lambda$. -/
theorem mem_vecSupport_uniformHardThreshold_iff {lam : ℝ} (hlam : 0 < lam)
    {x : _root_.EuclideanSpace ℝ ι} {i : ι} :
    i ∈ vecSupport (uniformHardThreshold lam x) ↔ lam ≤ |x i| := by
  rw [mem_vecSupport_iff, uniformHardThreshold_apply,
    PaperLib.Real.closedHardThreshold_ne_zero_iff hlam]

/-- `PaperLib.EuclideanSpace.closedHardThreshold` never enlarges the coordinate support. -/
theorem vecSupport_closedHardThreshold_subset (lam x : _root_.EuclideanSpace ℝ ι) :
    vecSupport (closedHardThreshold lam x) ⊆ vecSupport x := by
  intro i hi
  rw [mem_vecSupport_iff, closedHardThreshold_apply] at hi
  rw [mem_vecSupport_iff]
  intro hx0; apply hi; rw [hx0, PaperLib.Real.closedHardThreshold_def]; split_ifs <;> rfl

/-- `PaperLib.EuclideanSpace.uniformHardThreshold` never enlarges the coordinate support. -/
theorem vecSupport_uniformHardThreshold_subset (lam : ℝ) (x : _root_.EuclideanSpace ℝ ι) :
    vecSupport (uniformHardThreshold lam x) ⊆ vecSupport x := by
  rw [uniformHardThreshold_eq_closedHardThreshold_const]
  exact vecSupport_closedHardThreshold_subset _ x

/-- Active coordinate magnitude lower bound for `PaperLib.EuclideanSpace.closedHardThreshold`. -/
theorem le_abs_closedHardThreshold_of_mem_vecSupport {lam x : _root_.EuclideanSpace ℝ ι} {i : ι}
    (hlam : 0 < lam i) (hi : i ∈ vecSupport (closedHardThreshold lam x)) :
    lam i ≤ |(closedHardThreshold lam x) i| := by
  have hle : lam i ≤ |x i| := (mem_vecSupport_closedHardThreshold_iff hlam).mp hi
  rwa [closedHardThreshold_apply, PaperLib.Real.closedHardThreshold_of_le hle]

/-- Active coordinate magnitude lower bound for `PaperLib.EuclideanSpace.uniformHardThreshold`. -/
theorem le_abs_uniformHardThreshold_of_mem_vecSupport {lam : ℝ} (hlam : 0 < lam)
    {x : _root_.EuclideanSpace ℝ ι} {i : ι} (hi : i ∈ vecSupport (uniformHardThreshold lam x)) :
    lam ≤ |(uniformHardThreshold lam x) i| := by
  have hle : lam ≤ |x i| := (mem_vecSupport_uniformHardThreshold_iff hlam).mp hi
  rwa [uniformHardThreshold_apply, PaperLib.Real.closedHardThreshold_of_le hle]

/-- Weighted Euclidean $\ell_0$ proximal objective
$\Psi_{\Lambda, z}(w) = \frac{1}{2}\|w - z\|_2^2 + \frac{1}{2}\mathcal{P}_\Lambda(w)$. -/
@[expose] noncomputable def weightedL0ProxObj (lam z w : _root_.EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖w - z‖ ^ 2 + (1 / 2 : ℝ) * weightedL0Penalty lam w

/-- Definitional equality for `PaperLib.EuclideanSpace.weightedL0ProxObj`. -/
lemma weightedL0ProxObj_def (lam z w : _root_.EuclideanSpace ℝ ι) : weightedL0ProxObj lam z w =
    (1 / 2 : ℝ) * ‖w - z‖ ^ 2 + (1 / 2 : ℝ) * weightedL0Penalty lam w := rfl

/-- Uniform Euclidean $\ell_0$ proximal objective
$\Psi_{\lambda, z}(w) = \frac{1}{2}\|w - z\|_2^2 + \frac{1}{2}\lambda^2 \|w\|_0$. -/
@[expose] noncomputable def uniformL0ProxObj (lam : ℝ) (z w : _root_.EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖w - z‖ ^ 2 + (1 / 2 : ℝ) * lam ^ 2 * (l0Norm w : ℝ)

/-- Definitional equality for `PaperLib.EuclideanSpace.uniformL0ProxObj`. -/
lemma uniformL0ProxObj_def (lam : ℝ) (z w : _root_.EuclideanSpace ℝ ι) :
    uniformL0ProxObj lam z w =
      (1 / 2 : ℝ) * ‖w - z‖ ^ 2 + (1 / 2 : ℝ) * lam ^ 2 * (l0Norm w : ℝ) := rfl

/-- Coordinatewise separable sum decomposition of `PaperLib.EuclideanSpace.weightedL0ProxObj`. -/
theorem weightedL0ProxObj_eq_sum_l0ProxObj (lam z w : _root_.EuclideanSpace ℝ ι) :
    weightedL0ProxObj lam z w = ∑ i : ι, PaperLib.Real.l0ProxObj (lam i) (z i) (w i) := by
  rw [weightedL0ProxObj_def, _root_.EuclideanSpace.real_norm_sq_eq, weightedL0Penalty_eq_sum_ite,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PaperLib.Real.l0ProxObj_def, PiLp.sub_apply]; ring

/-- Uniform proximal objective as a constant-weight specialization of `weightedL0ProxObj`. -/
theorem uniformL0ProxObj_eq_weightedL0ProxObj_const (lam : ℝ) (z w : _root_.EuclideanSpace ℝ ι) :
    uniformL0ProxObj lam z w = weightedL0ProxObj (WithLp.toLp 2 fun _ : ι ↦ lam) z w := by
  rw [uniformL0ProxObj_def, weightedL0ProxObj_def, weightedL0Penalty_const]; ring

/-- Coordinatewise separable sum decomposition of `PaperLib.EuclideanSpace.uniformL0ProxObj`. -/
theorem uniformL0ProxObj_eq_sum_l0ProxObj (lam : ℝ) (z w : _root_.EuclideanSpace ℝ ι) :
    uniformL0ProxObj lam z w = ∑ i : ι, PaperLib.Real.l0ProxObj lam (z i) (w i) := by
  rw [uniformL0ProxObj_eq_weightedL0ProxObj_const, weightedL0ProxObj_eq_sum_l0ProxObj]

/-- Global minimization of `PaperLib.EuclideanSpace.weightedL0ProxObj` by `closedHardThreshold`
when $0 \le \Lambda_i$ for all $i \in \iota$. -/
theorem weightedL0ProxObj_closedHardThreshold_le {lam : _root_.EuclideanSpace ℝ ι}
    (hlam : ∀ i : ι, 0 ≤ lam i) (z w : _root_.EuclideanSpace ℝ ι) :
    weightedL0ProxObj lam z (closedHardThreshold lam z) ≤ weightedL0ProxObj lam z w := by
  rw [weightedL0ProxObj_eq_sum_l0ProxObj, weightedL0ProxObj_eq_sum_l0ProxObj]
  exact Finset.sum_le_sum fun i _ ↦
    PaperLib.Real.l0ProxObj_closedHardThreshold_le (hlam i) (z i) (w i)

/-- Global minimization of `PaperLib.EuclideanSpace.uniformL0ProxObj` by `uniformHardThreshold`
when $0 \le \lambda$. -/
theorem uniformL0ProxObj_uniformHardThreshold_le {lam : ℝ} (hlam : 0 ≤ lam)
    (z w : _root_.EuclideanSpace ℝ ι) :
    uniformL0ProxObj lam z (uniformHardThreshold lam z) ≤ uniformL0ProxObj lam z w := by
  rw [uniformL0ProxObj_eq_weightedL0ProxObj_const, uniformL0ProxObj_eq_weightedL0ProxObj_const,
    uniformHardThreshold_eq_closedHardThreshold_const]
  exact weightedL0ProxObj_closedHardThreshold_le (fun _ ↦ hlam) z w

/-- Generic uniqueness of the global minimizer of `PaperLib.EuclideanSpace.weightedL0ProxObj`: if
$0 < \Lambda_i$ and $|z_i| \ne \Lambda_i$ for all $i \in \iota$, then $\mathcal{H}_\Lambda(z)$ is
the unique global minimizer. -/
theorem eq_closedHardThreshold_of_forall_weightedL0ProxObj_le
    {lam z u : _root_.EuclideanSpace ℝ ι} (hlam : ∀ i : ι, 0 < lam i) (hne : ∀ i : ι, |z i| ≠ lam i)
    (hmin : ∀ w : _root_.EuclideanSpace ℝ ι,
      weightedL0ProxObj lam z u ≤ weightedL0ProxObj lam z w) :
    u = closedHardThreshold lam z := by
  have hle_sum : ∑ i : ι, PaperLib.Real.l0ProxObj (lam i) (z i) (u i) ≤
      ∑ i : ι, PaperLib.Real.l0ProxObj (lam i) (z i) ((closedHardThreshold lam z) i) := by
    simpa only [weightedL0ProxObj_eq_sum_l0ProxObj] using hmin (closedHardThreshold lam z)
  have hterm_le : ∀ i ∈ (Finset.univ : Finset ι),
      PaperLib.Real.l0ProxObj (lam i) (z i) ((closedHardThreshold lam z) i) ≤
        PaperLib.Real.l0ProxObj (lam i) (z i) (u i) :=
    fun i _ ↦ PaperLib.Real.l0ProxObj_closedHardThreshold_le (hlam i).le (z i) (u i)
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp
    (le_antisymm (Finset.sum_le_sum hterm_le) hle_sum)
  ext i
  refine PaperLib.Real.eq_closedHardThreshold_of_forall_l0ProxObj_le (hlam i) (hne i) fun w_i ↦ ?_
  rw [← hterm_eq i (Finset.mem_univ i), closedHardThreshold_apply]
  exact PaperLib.Real.l0ProxObj_closedHardThreshold_le (hlam i).le (z i) w_i

/-- Generic uniqueness of the global minimizer of `PaperLib.EuclideanSpace.uniformL0ProxObj`: if
$0 < \lambda$ and $|z_i| \ne \lambda$ for all $i \in \iota$, then $\mathcal{H}_\lambda(z)$ is the
unique global minimizer. -/
theorem eq_uniformHardThreshold_of_forall_uniformL0ProxObj_le {lam : ℝ} (hlam : 0 < lam)
    {z u : _root_.EuclideanSpace ℝ ι} (hne : ∀ i : ι, |z i| ≠ lam)
    (hmin : ∀ w : _root_.EuclideanSpace ℝ ι,
      uniformL0ProxObj lam z u ≤ uniformL0ProxObj lam z w) :
    u = uniformHardThreshold lam z := by
  rw [uniformHardThreshold_eq_closedHardThreshold_const]
  refine eq_closedHardThreshold_of_forall_weightedL0ProxObj_le (fun _ ↦ hlam) hne fun w ↦ ?_
  simpa only [← uniformL0ProxObj_eq_weightedL0ProxObj_const] using hmin w

/-- Sharp deadzone-cardinality residual bound: for $0 \le \lambda$,
$\|\mathcal{H}_\lambda(z) - z\|_2 \le
\lambda \sqrt{|\iota| - |\mathrm{supp}(\mathcal{H}_\lambda(z))|}$. -/
theorem norm_uniformHardThreshold_sub_self_le_sqrt_sub {lam : ℝ} (hlam : 0 ≤ lam)
    (z : _root_.EuclideanSpace ℝ ι) :
    ‖uniformHardThreshold lam z - z‖ ≤
      lam * _root_.Real.sqrt
        ((Fintype.card ι - (vecSupport (uniformHardThreshold lam z)).card : ℕ) : ℝ) := by
  classical
  rcases hlam.eq_or_lt with rfl | hpos
  · simp
  · set S := vecSupport (uniformHardThreshold lam z)
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam (_root_.Real.sqrt_nonneg _)),
      _root_.EuclideanSpace.real_norm_sq_eq, mul_pow, _root_.Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsplit := (Finset.sum_add_sum_compl S
      (fun i : ι ↦ ((uniformHardThreshold lam z - z) i) ^ 2)).symm
    have hS0 : ∑ i ∈ S, ((uniformHardThreshold lam z - z) i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle : lam ≤ |z i| := (mem_vecSupport_uniformHardThreshold_iff hpos).mp hi
      rw [PiLp.sub_apply, uniformHardThreshold_apply, PaperLib.Real.closedHardThreshold_of_le hle,
        sub_self, zero_pow two_ne_zero]
    rw [hsplit, hS0, zero_add]
    calc ∑ i ∈ Sᶜ, ((uniformHardThreshold lam z - z) i) ^ 2
        ≤ ∑ _i ∈ Sᶜ, lam ^ 2 := Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_compl, mem_vecSupport_uniformHardThreshold_iff hpos, not_le] at hi
          rw [PiLp.sub_apply, uniformHardThreshold_apply,
            PaperLib.Real.closedHardThreshold_of_lt hi, zero_sub, neg_sq, ← sq_abs (z i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hi.le 2
      _ = lam ^ 2 * ((Fintype.card ι - S.card : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_compl, nsmul_eq_mul, mul_comm]

/-- Ambient-dimension residual bound for `PaperLib.EuclideanSpace.uniformHardThreshold`: for
$0 \le \lambda$, $\|\mathcal{H}_\lambda(z) - z\|_2 \le \lambda \sqrt{|\iota|}$. -/
theorem norm_uniformHardThreshold_sub_self_le {lam : ℝ} (hlam : 0 ≤ lam)
    (z : _root_.EuclideanSpace ℝ ι) :
    ‖uniformHardThreshold lam z - z‖ ≤ lam * _root_.Real.sqrt (Fintype.card ι) :=
  (norm_uniformHardThreshold_sub_self_le_sqrt_sub hlam z).trans <|
    mul_le_mul_of_nonneg_left (_root_.Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le _ _)) hlam

private lemma abs_le_of_notMem_vecSupport_closedHardThreshold {lam x : _root_.EuclideanSpace ℝ ι}
    {i : ι} (hlam : 0 ≤ lam i) (hi : i ∉ vecSupport (closedHardThreshold lam x)) :
    |x i| ≤ lam i := by
  rw [mem_vecSupport_iff, not_not, closedHardThreshold_apply] at hi
  rcases le_or_gt (lam i) |x i| with hle | hlt
  · rw [PaperLib.Real.closedHardThreshold_of_le hle] at hi; simpa only [hi, abs_zero] using hlam
  · exact hlt.le

private lemma apply_eq_of_mem_vecSupport_closedHardThreshold {lam x : _root_.EuclideanSpace ℝ ι}
    {i : ι} (hi : i ∈ vecSupport (closedHardThreshold lam x)) :
    PaperLib.Real.closedHardThreshold (lam i) (x i) = x i := by
  rw [mem_vecSupport_iff, closedHardThreshold_apply] at hi
  rcases le_or_gt (lam i) |x i| with hle | hlt
  · exact PaperLib.Real.closedHardThreshold_of_le hle
  · exact False.elim (hi (PaperLib.Real.closedHardThreshold_of_lt hlt))

end SupportAndProximal

/-! ### 3. Symmetric-difference quasi-nonexpansiveness and two-dimensional sharpness -/

section SymmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Non-uniform symmetric-difference quasi-nonexpansiveness: if $0 \le \Lambda_i$ for all
$i \in \iota$, then $\|\mathcal{H}_\Lambda(x) - \mathcal{H}_\Lambda(y)\|_2 \le \|x - y\|_2 +
\sqrt{\sum_{i \in S_x \triangle S_y} \Lambda_i^2}$, where
$S_x = \mathrm{supp}(\mathcal{H}_\Lambda(x))$ and
$S_y = \mathrm{supp}(\mathcal{H}_\Lambda(y))$. -/
theorem norm_closedHardThreshold_sub_le {lam : _root_.EuclideanSpace ℝ ι}
    (hlam : ∀ i : ι, 0 ≤ lam i) (x y : _root_.EuclideanSpace ℝ ι) :
    ‖closedHardThreshold lam x - closedHardThreshold lam y‖ ≤
      ‖x - y‖ + _root_.Real.sqrt
        (∑ i ∈ symmDiff (vecSupport (closedHardThreshold lam x))
          (vecSupport (closedHardThreshold lam y)), (lam i) ^ 2) := by
  set Sx := vecSupport (closedHardThreshold lam x)
  set Sy := vecSupport (closedHardThreshold lam y)
  let u : _root_.EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if i ∈ Sx ∪ Sy then x i - y i else 0
  let v : _root_.EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
    if i ∈ Sx \ Sy then y i else if i ∈ Sy \ Sx then -x i else 0
  have hdecomp : closedHardThreshold lam x - closedHardThreshold lam y = u + v := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, closedHardThreshold_apply, u, v]
    by_cases hx : i ∈ Sx <;> by_cases hy : i ∈ Sy
    · rw [apply_eq_of_mem_vecSupport_closedHardThreshold hx,
        apply_eq_of_mem_vecSupport_closedHardThreshold hy]; simp [hx, hy]
    · have h2 : PaperLib.Real.closedHardThreshold (lam i) (y i) = 0 := by simpa [Sy] using hy
      rw [apply_eq_of_mem_vecSupport_closedHardThreshold hx, h2]; simp [hx, hy]
    · have h1 : PaperLib.Real.closedHardThreshold (lam i) (x i) = 0 := by simpa [Sx] using hx
      rw [h1, apply_eq_of_mem_vecSupport_closedHardThreshold hy]
      have hunion : i ∈ Sx ∪ Sy := Finset.mem_union_right Sx hy
      have hnot1 : i ∉ Sx \ Sy := fun h ↦ hx (Finset.mem_sdiff.mp h).1
      have hsdiff2 : i ∈ Sy \ Sx := Finset.mem_sdiff.mpr ⟨hy, hx⟩
      rw [ite_eq_left hunion, ite_eq_right hnot1, ite_eq_left hsdiff2]; ring
    · have h1 : PaperLib.Real.closedHardThreshold (lam i) (x i) = 0 := by simpa [Sx] using hx
      have h2 : PaperLib.Real.closedHardThreshold (lam i) (y i) = 0 := by simpa [Sy] using hy
      rw [h1, h2]; simp [hx, hy]
  have hu_le : ‖u‖ ≤ ‖x - y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), _root_.EuclideanSpace.real_norm_sq_eq,
      _root_.EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [u, PiLp.sub_apply]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  have hv_le : ‖v‖ ≤ _root_.Real.sqrt (∑ i ∈ symmDiff Sx Sy, (lam i) ^ 2) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (_root_.Real.sqrt_nonneg _),
      _root_.EuclideanSpace.real_norm_sq_eq,
      _root_.Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (lam i))]
    have hsub : ∑ i : ι, (v i) ^ 2 = ∑ i ∈ symmDiff Sx Sy, (v i) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hnot1 : i ∉ Sx \ Sy :=
        fun h ↦ hi (Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp h)))
      have hnot2 : i ∉ Sy \ Sx :=
        fun h ↦ hi (Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp h)))
      simp [v, hnot1, hnot2]
    rw [hsub]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_symmDiff] at hi
    rcases hi with hxy | hyx
    · have hxy_sdiff : i ∈ Sx \ Sy := Finset.mem_sdiff.mpr hxy
      have hvi : v i = y i := by dsimp [v]; rw [ite_eq_left hxy_sdiff]
      rw [hvi, ← sq_abs (y i)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le_of_notMem_vecSupport_closedHardThreshold (hlam i) hxy.2) 2
    · have hyx_sdiff : i ∈ Sy \ Sx := Finset.mem_sdiff.mpr hyx
      have hnot : i ∉ Sx \ Sy := fun h ↦ hyx.2 (Finset.mem_sdiff.mp h).1
      have hvi : v i = -x i := by dsimp [v]; rw [ite_eq_right hnot, ite_eq_left hyx_sdiff]
      rw [hvi, neg_sq, ← sq_abs (x i)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le_of_notMem_vecSupport_closedHardThreshold (hlam i) hyx.2) 2
  rw [hdecomp]
  exact (norm_add_le u v).trans (add_le_add hu_le hv_le)

/-- Uniform symmetric-difference quasi-nonexpansiveness: for $0 \le \lambda$,
$\|\mathcal{H}_\lambda(x) - \mathcal{H}_\lambda(y)\|_2 \le \|x - y\|_2 +
\lambda \sqrt{|S_x \triangle S_y|}$. -/
theorem norm_uniformHardThreshold_sub_le {lam : ℝ} (hlam : 0 ≤ lam)
    (x y : _root_.EuclideanSpace ℝ ι) :
    ‖uniformHardThreshold lam x - uniformHardThreshold lam y‖ ≤
      ‖x - y‖ + lam * _root_.Real.sqrt
        ((symmDiff (vecSupport (uniformHardThreshold lam x))
          (vecSupport (uniformHardThreshold lam y))).card : ℝ) := by
  rw [uniformHardThreshold_eq_closedHardThreshold_const lam x,
    uniformHardThreshold_eq_closedHardThreshold_const lam y]
  refine (norm_closedHardThreshold_sub_le (fun _ ↦ hlam) x y).trans ?_
  have hsum :
      (∑ i ∈ symmDiff
        (vecSupport (closedHardThreshold (WithLp.toLp 2 fun _ : ι ↦ lam) x))
        (vecSupport (closedHardThreshold (WithLp.toLp 2 fun _ : ι ↦ lam) y)),
          ((WithLp.toLp 2 fun _ : ι ↦ lam) i) ^ 2) =
      lam ^ 2 * ((symmDiff
        (vecSupport (closedHardThreshold (WithLp.toLp 2 fun _ : ι ↦ lam) x))
        (vecSupport (closedHardThreshold (WithLp.toLp 2 fun _ : ι ↦ lam) y))).card : ℝ) := by
    simp [mul_comm]
  rw [hsum, _root_.Real.sqrt_mul (sq_nonneg lam), _root_.Real.sqrt_sq hlam]

end SymmDiff

section FinTwoSharpness

/-- Uniform hard thresholding at $\lambda = 1$ is discontinuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_continuous_uniformHardThreshold_one_fin_two :
    ¬ Continuous
      (uniformHardThreshold 1 :
        _root_.EuclideanSpace ℝ (Fin 2) → _root_.EuclideanSpace ℝ (Fin 2)) := by
  intro hcont
  let φ : ℝ → ℝ :=
    fun t ↦ (uniformHardThreshold 1 (t • _root_.EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0
  have hφ_cont : Continuous φ :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
      (hcont.comp (continuous_id.smul continuous_const))
  have hφ1 : φ 1 = 1 := by simp [φ]
  have hopen : IsOpen {t : ℝ | (0 : ℝ) < φ t} := isOpen_lt continuous_const hφ_cont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 1 (by simp [hφ1])
  set η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hmem : 1 - η ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, _root_.Real.dist_eq, show 1 - η - 1 = -η by ring, abs_neg,
      abs_of_pos hη_pos]
    linarith [min_le_left (δ / 2) (1 / 2)]
  have hpos_val : 0 < φ (1 - η) := hball hmem
  have hlt1 : |1 - η| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hzero_val : φ (1 - η) = 0 := by simp [φ, PaperLib.Real.closedHardThreshold_of_lt hlt1]
  linarith

/-- Asymptotic jump tightness on `EuclideanSpace ℝ (Fin 2)`: for every $0 < \lambda$ and
$0 < \varepsilon$, there exist $x, y \in \mathbb{R}^2$ with $|S_x \triangle S_y| = 2$,
$\|x - y\|_2 < \varepsilon$, and $\|\mathcal{H}_\lambda(x) - \mathcal{H}_\lambda(y)\|_2 =
\lambda \sqrt{|S_x \triangle S_y|} > \|x - y\|_2 + \lambda \sqrt{|S_x \triangle S_y|} -
\varepsilon$. -/
theorem exists_fin_two_uniformHardThreshold_symmDiff_sharp {lam ε : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ x y : _root_.EuclideanSpace ℝ (Fin 2),
      (symmDiff (vecSupport (uniformHardThreshold lam x))
        (vecSupport (uniformHardThreshold lam y))).card = 2 ∧
      ‖x - y‖ < ε ∧
      ‖uniformHardThreshold lam x - uniformHardThreshold lam y‖ =
        lam * _root_.Real.sqrt ((symmDiff (vecSupport (uniformHardThreshold lam x))
          (vecSupport (uniformHardThreshold lam y))).card : ℝ) ∧
      ‖x - y‖ + lam * _root_.Real.sqrt ((symmDiff (vecSupport (uniformHardThreshold lam x))
        (vecSupport (uniformHardThreshold lam y))).card : ℝ) - ε <
        ‖uniformHardThreshold lam x - uniformHardThreshold lam y‖ := by
  set m : ℝ := min lam ε
  have hm_pos : 0 < m := lt_min hlam hε
  set δ : ℝ := (1 / 3 : ℝ) * m
  have hδ_pos : 0 < δ := by positivity
  have hδ_eq : 3 * δ = m := by dsimp [δ]; ring
  have hδ_lt_lam : δ < lam := by linarith [min_le_left lam ε]
  have hδ_le_ε : 3 * δ ≤ ε := by linarith [min_le_right lam ε]
  let x : _root_.EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![lam, lam - δ]
  let y : _root_.EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![lam - δ, lam]
  have habs_lam : lam ≤ |lam| := by rw [abs_of_pos hlam]
  have habs_sub : |lam - δ| < lam := by rw [abs_of_pos (by linarith)]; linarith
  have hHx0 : PaperLib.Real.closedHardThreshold lam (x 0) = lam := by
    simp [x, PaperLib.Real.closedHardThreshold_of_le habs_lam]
  have hHx1 : PaperLib.Real.closedHardThreshold lam (x 1) = 0 := by
    simp [x, PaperLib.Real.closedHardThreshold_of_lt habs_sub]
  have hHy0 : PaperLib.Real.closedHardThreshold lam (y 0) = 0 := by
    simp [y, PaperLib.Real.closedHardThreshold_of_lt habs_sub]
  have hHy1 : PaperLib.Real.closedHardThreshold lam (y 1) = lam := by
    simp [y, PaperLib.Real.closedHardThreshold_of_le habs_lam]
  have hSx : vecSupport (uniformHardThreshold lam x) = {0} := by
    ext i; fin_cases i <;> [simp [hHx0, hlam.ne']; simp [hHx1]]
  have hSy : vecSupport (uniformHardThreshold lam y) = {1} := by
    ext i; fin_cases i <;> [simp [hHy0]; simp [hHy1, hlam.ne']]
  have hcard : (symmDiff (vecSupport (uniformHardThreshold lam x))
      (vecSupport (uniformHardThreshold lam y))).card = 2 := by rw [hSx, hSy]; decide
  have hxy_lt : ‖x - y‖ < ε := by
    have hsq : ‖x - y‖ ^ 2 < ε ^ 2 := by
      rw [_root_.EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [x, y, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hH_norm : ‖uniformHardThreshold lam x - uniformHardThreshold lam y‖ =
      lam * _root_.Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hlam.le (_root_.Real.sqrt_nonneg 2)),
      _root_.EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
      _root_.Real.sq_sqrt (by norm_num)]
    simp only [PiLp.sub_apply, uniformHardThreshold_apply, hHx0, hHx1, hHy0, hHy1]; ring
  refine ⟨x, y, hcard, hxy_lt, ?_, ?_⟩ <;> rw [hcard, Nat.cast_ofNat, hH_norm]
  linarith

end FinTwoSharpness

end PaperLib.EuclideanSpace

end EuclideanSpaceAPI
