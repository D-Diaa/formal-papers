module

public import PaperLib.NumberTheory.ExponentialSum.PlanarWeyl
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.NumberTheory.ExponentialSum.PlanarNonstationary
import PaperLib.NumberTheory.ExponentialSum.PlanarSecondDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Analytic Helpers for Binary Quadratic Form 2D Weyl Bounds

This module provides the foundational analytic estimates underlying 2D Fejér-weighted Weyl
differencing for positive-definite binary quadratic forms $\lVert m \omega_1 + n \omega_2 + z_0
\rVert^2$, following Titchmarsh (1934), Min (1949), and Graham–Kolesnik (1991), Ch. 6.

## Main results

* `PaperLib.ExponentialSum.det_ne_zero_of_linearIndependent`: nonvanishing of the determinant
  $\omega_1.\mathrm{re}\,\omega_2.\mathrm{im} - \omega_1.\mathrm{im}\,\omega_2.\mathrm{re}$
  for `ℝ`-linearly independent `ω₁, ω₂ : ℂ`.
* `PaperLib.ExponentialSum.exists_lower_bound_binaryQuadForm_linear`: coercivity lower bound
  $\kappa(x^2 + y^2) \le \lVert x\omega_1 + y\omega_2\rVert^2$.
* `PaperLib.ExponentialSum.annulus_of_active_box`: dyadic annulus containment for expanded active
  boxes.
* `PaperLib.ExponentialSum.norm_binaryQuadForm_smooth_shift_le`: single-shift second-derivative
  bound for differenced logarithmic phases over smoothed boxes.

## References

* E. C. Titchmarsh, *On Epstein's Zeta-Function (I)*, Proc. London Math. Soc. (2) **36** (1934),
  485–500.
* S.-H. Min, *On the order of $\zeta(1/2 + it)$*, Trans. Amer. Math. Soc. **65** (1949), 448–472.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, LMS Lecture Note
  Series **126**, Cambridge Univ. Press (1991), Ch. 6.
-/

public section
noncomputable section

open scoped BigOperators Real ComplexConjugate Topology
open Complex MeasureTheory Set

namespace PaperLib.ExponentialSum

/-- Nonvanishing of the real determinant of two `ℝ`-linearly independent complex numbers. -/
lemma det_ne_zero_of_linearIndependent {ω₁ ω₂ : ℂ}
    (hlin : LinearIndependent ℝ ![ω₁, ω₂]) :
    ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0 := by
  intro hdet
  have hdep := Fintype.linearIndependent_iff.mp hlin
  by_cases him : ω₁.im = 0 ∧ ω₂.im = 0
  · have hre : ω₁.re ≠ 0 ∨ ω₂.re ≠ 0 := by
      by_contra h; push Not at h; exact hlin.ne_zero 0 (Complex.ext h.1 him.1)
    have hcz := hdep ![ω₂.re, -ω₁.re] (by
      rw [Fin.sum_univ_two]; apply Complex.ext
      · simp [Complex.add_re]; ring
      · simp [Complex.add_im, him.1, him.2])
    rcases hre with h1 | h2
    · exact h1 (neg_eq_zero.mp (hcz 1))
    · exact h2 (hcz 0)
  · have hcz := hdep ![ω₂.im, -ω₁.im] (by
      rw [Fin.sum_univ_two]; apply Complex.ext
      · simp [Complex.add_re]; linarith
      · simp [Complex.add_im]; ring)
    rcases not_and_or.mp him with h1 | h2
    · exact h1 (neg_eq_zero.mp (hcz 1))
    · exact h2 (hcz 0)

/-- Coercivity lower bound `κ * (x ^ 2 + y ^ 2) ≤ ‖x • ω₁ + y • ω₂‖ ^ 2` for `ℝ`-linearly
independent `ω₁, ω₂ : ℂ`. -/
lemma exists_lower_bound_binaryQuadForm_linear {ω₁ ω₂ : ℂ}
    (hlin : LinearIndependent ℝ ![ω₁, ω₂]) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x y : ℝ, κ * (x ^ 2 + y ^ 2) ≤ ‖x • ω₁ + y • ω₂‖ ^ 2 := by
  let Δ := ω₁.re * ω₂.im - ω₁.im * ω₂.re
  have hΔ : Δ ≠ 0 := det_ne_zero_of_linearIndependent hlin
  let M := ‖ω₁‖ ^ 2 + ‖ω₂‖ ^ 2 + 1
  refine ⟨Δ ^ 2 / M, by positivity, fun x y ↦ ?_⟩
  let u₁ := x * ω₁.re + y * ω₂.re; let u₂ := x * ω₁.im + y * ω₂.im
  have hnorm : ‖x • ω₁ + y • ω₂‖ ^ 2 = u₁ ^ 2 + u₂ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u₁, u₂, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  have hn1 : ‖ω₁‖ ^ 2 = ω₁.re ^ 2 + ω₁.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hn2 : ‖ω₂‖ ^ 2 = ω₂.re ^ 2 + ω₂.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcs1 : (Δ * x) ^ 2 ≤ ‖ω₂‖ ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := by
    rw [show Δ * x = ω₂.im * u₁ - ω₂.re * u₂ by dsimp [Δ, u₁, u₂]; ring, hn2]
    nlinarith [sq_nonneg (ω₂.im * u₂ + ω₂.re * u₁)]
  have hcs2 : (Δ * y) ^ 2 ≤ ‖ω₁‖ ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := by
    rw [show Δ * y = -ω₁.im * u₁ + ω₁.re * u₂ by dsimp [Δ, u₁, u₂]; ring, hn1]
    nlinarith [sq_nonneg (ω₁.im * u₂ + ω₁.re * u₁)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < M), hnorm]
  nlinarith [show Δ ^ 2 * (x ^ 2 + y ^ 2) = (Δ * x) ^ 2 + (Δ * y) ^ 2 by ring,
    sq_nonneg u₁, sq_nonneg u₂]

private lemma iteratedFDeriv_comp_const_smul_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a : ℝ} :
    ∀ (j : ℕ) (x : E), ContDiffAt ℝ j f (a • x) →
      iteratedFDeriv ℝ j (fun z ↦ f (a • z)) x = a ^ j • iteratedFDeriv ℝ j f (a • x) := by
  intro j; induction j with
  | zero => intro x _; ext m; simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro x hf
    have hev : (fun z ↦ iteratedFDeriv ℝ k (fun w ↦ f (a • w)) z) =ᶠ[𝓝 x]
        fun z ↦ a ^ k • iteratedFDeriv ℝ k f (a • z) :=
      ((continuous_const_smul a).continuousAt.eventually
        ((hf.of_le (by exact_mod_cast Nat.le_succ k)).eventually (by norm_num))).mono
        fun z hz ↦ ih z hz
    have hfd := hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    have hsmul : HasFDerivAt (fun z : E ↦ a • z) (a • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul a
    have hcomp := (hfd.hasFDerivAt.comp x hsmul).const_smul (a ^ k)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, Filter.EventuallyEq.fderiv_eq hev]
    have hcomp_eq : fderiv ℝ (fun z ↦ a ^ k • iteratedFDeriv ℝ k f (a • z)) x =
        a ^ k • (fderiv ℝ (iteratedFDeriv ℝ k f) (a • x)).comp
          (a • ContinuousLinearMap.id ℝ E) := hcomp.fderiv
    rw [hcomp_eq]
    ext m
    simp [pow_succ', ← mul_smul, mul_comm (a ^ k) a]

private lemma iteratedFDeriv_comp_sub_smul_of_contDiffAt {f : ℝ × ℝ → ℝ} {a : ℝ} {p₀ : ℝ × ℝ}
    (j : ℕ) (p : ℝ × ℝ) (hf : ContDiffAt ℝ j f (a • (p - p₀))) :
    iteratedFDeriv ℝ j (fun q ↦ f (a • (q - p₀))) p =
      a ^ j • iteratedFDeriv ℝ j f (a • (p - p₀)) := by
  rw [show (fun q ↦ f (a • (q - p₀))) = fun q ↦ (fun z ↦ f (a • z)) (q + (-p₀)) by
    ext q; simp [sub_eq_add_neg], iteratedFDeriv_comp_add_right (f := fun z ↦ f (a • z)) j (-p₀) p]
  simpa [sub_eq_add_neg] using iteratedFDeriv_comp_const_smul_of_contDiffAt j (p + -p₀)
    (by simpa [sub_eq_add_neg] using hf)

private lemma iteratedFDeriv_sub_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {U : Set E}
    (hU : IsOpen U) :
    ∀ (j : ℕ), ContDiffOn ℝ j f U → ContDiffOn ℝ j g U → ∀ p ∈ U,
      iteratedFDeriv ℝ j (fun q ↦ f q - g q) p =
        iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j g p := by
  intro j; induction j with
  | zero => intro _ _ p _; ext m; simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro hf hg p hp
    have hev : iteratedFDeriv ℝ k (fun q ↦ f q - g q) =ᶠ[𝓝 p]
        fun q ↦ iteratedFDeriv ℝ k f q - iteratedFDeriv ℝ k g q :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦
        ih (hf.of_le (by exact_mod_cast Nat.le_succ k))
          (hg.of_le (by exact_mod_cast Nat.le_succ k)) q hq
    have hfd1 := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k)
    have hfd2 := (hg.contDiffAt (hU.mem_nhds hp)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k)
    have hsub : fderiv ℝ (fun q ↦ iteratedFDeriv ℝ k f q - iteratedFDeriv ℝ k g q) p =
        fderiv ℝ (iteratedFDeriv ℝ k f) p - fderiv ℝ (iteratedFDeriv ℝ k g) p :=
      (hfd1.hasFDerivAt.sub hfd2.hasFDerivAt).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
      iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, Filter.EventuallyEq.fderiv_eq hev, hsub]
    ext m
    simp [continuousMultilinearCurryLeftEquiv_symm_apply]

private lemma norm_iteratedFDeriv_sub_le_of_convex {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {j : ℕ} (hf : ContDiffOn ℝ (j + 1) f U)
    {M : ℝ} (hbd : ∀ q ∈ U, ‖iteratedFDeriv ℝ (j + 1) f q‖ ≤ M)
    {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U) :
    ‖iteratedFDeriv ℝ j f q - iteratedFDeriv ℝ j f p‖ ≤ M * ‖q - p‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self j)) (fun x hx ↦ ?_) hUc hp hq
  rw [show ‖fderiv ℝ (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (j + 1) f x‖ by
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ ℝ × ℝ) ℝ).symm.norm_map
      _).symm]
  exact hbd x hx

/-- Cardinality bound for the lattice shell `max |p₁| |p₂| = m` (`m ≥ 1`). -/
lemma card_max_abs_eq_le (m : ℕ) (hm : 1 ≤ m) :
    (((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
      fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs = m).card : ℝ) ≤ 12 * (m : ℝ) := by
  set I := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hsub : (I ×ˢ I).filter (fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs = m) ⊆
      ({(m : ℤ), -(m : ℤ)} : Finset ℤ) ×ˢ I ∪ I ×ˢ ({(m : ℤ), -(m : ℤ)} : Finset ℤ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hp
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, I,
      Finset.mem_Icc]
    rcases max_cases p.1.natAbs p.2.natAbs with h | h
    · left; exact ⟨by omega, hp.1.2⟩
    · right; exact ⟨hp.1.1, by omega⟩
  have hI : I.card ≤ 3 * m := by
    rw [show I = Finset.Icc (-(m : ℤ)) (m : ℤ) from rfl, Int.card_Icc]; omega
  have hle : ((I ×ˢ I).filter fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs = m).card ≤ 12 * m := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    simp only [Finset.card_product]
    have h2 : ({(m : ℤ), -(m : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    nlinarith
  exact_mod_cast hle

/-- Leibniz-rule bound for the `j`-th iterated derivative of a product `f₁ * f₂`. -/
lemma abs_iteratedDeriv_mul_le {f₁ f₂ : ℝ → ℝ} {B₁ B₂ r x : ℝ}
    (hB₁ : 0 ≤ B₁) (hr : 0 < r) {j : ℕ}
    (hf₁ : ContDiffAt ℝ j f₁ x) (hf₂ : ContDiffAt ℝ j f₂ x)
    (h1 : ∀ i ≤ j, |iteratedDeriv i f₁ x| ≤ B₁ / r ^ i)
    (h2 : ∀ i ≤ j, |iteratedDeriv i f₂ x| ≤ B₂ / r ^ i) :
    |iteratedDeriv j (fun t ↦ f₁ t * f₂ t) x| ≤ (2 : ℝ) ^ j * (B₁ * B₂) / r ^ j := by
  rw [show (fun t ↦ f₁ t * f₂ t) = f₁ * f₂ from rfl, iteratedDeriv_mul hf₁ hf₂]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      |↑(j.choose i) * iteratedDeriv i f₁ x * iteratedDeriv (j - i) f₂ x| ≤
        ↑(j.choose i) * (B₁ * B₂ / r ^ j) := fun i hi ↦ by
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc ↑(j.choose i) * |iteratedDeriv i f₁ x| * |iteratedDeriv (j - i) f₂ x|
        ≤ ↑(j.choose i) * (B₁ / r ^ i) * (B₂ / r ^ (j - i)) := by
          have ha := h1 i hij; have hb := h2 (j - i) (by omega); gcongr
      _ = ↑(j.choose i) * (B₁ * B₂ / r ^ j) := by
          have hpow : r ^ i * r ^ (j - i) = r ^ j := by rw [← pow_add, Nat.add_sub_of_le hij]
          field_simp [hr.ne']; rw [← hpow]; ring
  calc |∑ i ∈ Finset.range (j + 1),
          ↑(j.choose i) * iteratedDeriv i f₁ x * iteratedDeriv (j - i) f₂ x|
      ≤ ∑ i ∈ Finset.range (j + 1),
          |↑(j.choose i) * iteratedDeriv i f₁ x * iteratedDeriv (j - i) f₂ x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), ↑(j.choose i) * (B₁ * B₂ / r ^ j) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (B₁ * B₂ / r ^ j) := by rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ j * (B₁ * B₂) / r ^ j := by
        rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j by
          exact_mod_cast Nat.sum_range_choose j]; ring

private lemma abs_iteratedDeriv_comp_quadratic_le {φ : ℝ → ℝ} {M_φ α β γ D₁ D₂ : ℝ}
    (hM : 0 ≤ M_φ) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hφ : ContDiff ℝ 4 φ) (hφ_bd : ∀ j ≤ 4, ∀ u : ℝ, |iteratedDeriv j φ u| ≤ M_φ)
    {t : ℝ} (hq1 : |2 * α * t + β| ≤ D₁) (hq2 : |2 * α| ≤ D₂) {j : ℕ} (hj : j ≤ 3) :
    |iteratedDeriv j (fun s ↦ φ (α * s ^ 2 + β * s + γ)) t| ≤
      (1 + D₁ + D₁ ^ 2 + D₂ + D₁ ^ 3 + 3 * D₁ * D₂) * M_φ := by
  let q : ℝ → ℝ := fun s ↦ α * s ^ 2 + β * s + γ
  let q1 : ℝ → ℝ := fun s ↦ 2 * α * s + β
  have hq_d : ∀ s, HasDerivAt q (q1 s) s := fun s ↦ by
    have h := (((hasDerivAt_pow 2 s).const_mul α).add ((hasDerivAt_id s).const_mul β)).add_const γ
    convert h using 1
    · ext z; rfl
    · dsimp [q1]; ring
  have hq1_d : ∀ s, HasDerivAt q1 (2 * α) s := fun s ↦ by
    simpa [q1] using ((hasDerivAt_id s).const_mul (2 * α)).add_const β
  have hd_φ : ∀ k ≤ 3, ∀ u, HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ u) u :=
    fun k hk u ↦ by
      simpa [iteratedDeriv_succ] using
        ((hφ.differentiable_iteratedDeriv k
          (by exact_mod_cast (by omega : k < 4))).differentiableAt).hasDerivAt
  have hd1 : ∀ s, HasDerivAt (fun z ↦ φ (q z)) (iteratedDeriv 1 φ (q s) * q1 s) s := fun s ↦ by
    have h := (hd_φ 0 (by omega) (q s)).comp s (hq_d s)
    convert h using 1; ext z; simp [iteratedDeriv_zero]
  have hd2 : ∀ s, HasDerivAt (fun z ↦ iteratedDeriv 1 φ (q z) * q1 z)
      (iteratedDeriv 2 φ (q s) * q1 s ^ 2 + iteratedDeriv 1 φ (q s) * (2 * α)) s := fun s ↦ by
    have h1 := ((hd_φ 1 (by omega) (q s)).comp s (hq_d s)).mul (hq1_d s)
    convert h1 using 1
    · ext z; rfl
    · simp only [Function.comp_apply]; ring
  have hd3 : ∀ s, HasDerivAt
      (fun z ↦ iteratedDeriv 2 φ (q z) * q1 z ^ 2 + iteratedDeriv 1 φ (q z) * (2 * α))
      (iteratedDeriv 3 φ (q s) * q1 s ^ 3 + 3 * iteratedDeriv 2 φ (q s) * q1 s * (2 * α)) s :=
    fun s ↦ by
      have h1 := ((hd_φ 2 (by omega) (q s)).comp s (hq_d s)).mul ((hq1_d s).pow 2)
      have h2 := ((hd_φ 1 (by omega) (q s)).comp s (hq_d s)).mul_const (2 * α)
      convert h1.add h2 using 1
      · ext z; rfl
      · simp only [Function.comp_apply, Pi.pow_apply]; ring
  have h1_eq : deriv (fun z ↦ φ (q z)) = fun z ↦ iteratedDeriv 1 φ (q z) * q1 z :=
    funext fun s ↦ (hd1 s).deriv
  have h2_eq : iteratedDeriv 2 (fun z ↦ φ (q z)) =
      fun z ↦ iteratedDeriv 2 φ (q z) * q1 z ^ 2 + iteratedDeriv 1 φ (q z) * (2 * α) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1_eq]; exact funext fun s ↦ (hd2 s).deriv
  have h3_eq : iteratedDeriv 3 (fun z ↦ φ (q z)) t =
      iteratedDeriv 3 φ (q t) * q1 t ^ 3 + 3 * iteratedDeriv 2 φ (q t) * q1 t * (2 * α) := by
    rw [iteratedDeriv_succ, h2_eq]; exact (hd3 t).deriv
  let C_D : ℝ := 1 + D₁ + D₁ ^ 2 + D₂ + D₁ ^ 3 + 3 * D₁ * D₂
  have hM0 := hφ_bd 0 (by omega) (q t); have hM1 := hφ_bd 1 (by omega) (q t)
  have hM2 := hφ_bd 2 (by omega) (q t); have hM3 := hφ_bd 3 (by omega) (q t)
  interval_cases j
  · have hc : 1 ≤ C_D := by
      dsimp [C_D]; linarith [show 0 ≤ D₁ + D₁ ^ 2 + D₂ + D₁ ^ 3 + 3 * D₁ * D₂ by positivity]
    calc |iteratedDeriv 0 (fun s ↦ φ (q s)) t| = |φ (q t)| := by rw [iteratedDeriv_zero]
      _ ≤ 1 * M_φ := by simpa [iteratedDeriv_zero] using hM0
      _ ≤ C_D * M_φ := by gcongr
  · have hc : D₁ ≤ C_D := by
      dsimp [C_D]; linarith [show 0 ≤ 1 + D₁ ^ 2 + D₂ + D₁ ^ 3 + 3 * D₁ * D₂ by positivity]
    calc |iteratedDeriv 1 (fun s ↦ φ (q s)) t| = |iteratedDeriv 1 φ (q t)| * |q1 t| := by
          rw [iteratedDeriv_one, h1_eq, abs_mul]
      _ ≤ D₁ * M_φ := by rw [mul_comm]; exact mul_le_mul hq1 hM1 (abs_nonneg _) hD₁
      _ ≤ C_D * M_φ := by gcongr
  · rw [h2_eq]
    have h1 : |iteratedDeriv 2 φ (q t) * q1 t ^ 2| ≤ D₁ ^ 2 * M_φ := by
      rw [abs_mul, abs_pow, mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq1 2) hM2 (abs_nonneg _) (by positivity)
    have h2 : |iteratedDeriv 1 φ (q t) * (2 * α)| ≤ D₂ * M_φ := by
      rw [abs_mul, mul_comm]; exact mul_le_mul hq2 hM1 (abs_nonneg _) hD₂
    have hc : D₁ ^ 2 + D₂ ≤ C_D := by
      dsimp [C_D]; linarith [show 0 ≤ 1 + D₁ + D₁ ^ 3 + 3 * D₁ * D₂ by positivity]
    calc _ ≤ |iteratedDeriv 2 φ (q t) * q1 t ^ 2| + |iteratedDeriv 1 φ (q t) * (2 * α)| :=
      abs_add_le _ _
      _ ≤ (D₁ ^ 2 + D₂) * M_φ := by linarith
      _ ≤ C_D * M_φ := by gcongr
  · rw [h3_eq]
    have h1 : |iteratedDeriv 3 φ (q t) * q1 t ^ 3| ≤ D₁ ^ 3 * M_φ := by
      rw [abs_mul, abs_pow, mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq1 3) hM3 (abs_nonneg _) (by positivity)
    have h2 : |3 * iteratedDeriv 2 φ (q t) * q1 t * (2 * α)| ≤ 3 * D₁ * D₂ * M_φ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |iteratedDeriv 2 φ (q t)| * |q1 t| * |2 * α| ≤ 3 * M_φ * D₁ * D₂ := by gcongr
        _ = 3 * D₁ * D₂ * M_φ := by ring
    have hc : D₁ ^ 3 + 3 * D₁ * D₂ ≤ C_D := by
      dsimp [C_D]; linarith [show 0 ≤ 1 + D₁ + D₁ ^ 2 + D₂ by positivity]
    calc _ ≤ |iteratedDeriv 3 φ (q t) * q1 t ^ 3| +
          |3 * iteratedDeriv 2 φ (q t) * q1 t * (2 * α)| := abs_add_le _ _
      _ ≤ (D₁ ^ 3 + 3 * D₁ * D₂) * M_φ := by linarith
      _ ≤ C_D * M_φ := by gcongr

/-- Derivative bound along one coordinate for a `C⁴` compactly supported function composed with a
coercive binary quadratic form. -/
lemma abs_iteratedDeriv_phi_quad_one {A B C_q κ : ℝ} (hκ : 0 < κ)
    (hQ_lb : ∀ x y : ℝ, κ * (x ^ 2 + y ^ 2) ≤ A * x ^ 2 + 2 * B * x * y + C_q * y ^ 2)
    {φ : ℝ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ) (hφ : ContDiff ℝ 4 φ)
    (hsupp : ∀ u : ℝ, u ≤ 1 / 2 ∨ 2 ≤ u → φ u = 0)
    (hφ_bd : ∀ j ≤ 4, ∀ u : ℝ, |iteratedDeriv j φ u| ≤ M_φ)
    {j : ℕ} (hj : j ≤ 3) (x y : ℝ) :
    let D₁ : ℝ := 2 * (|A| + |B| + |C_q|) * Real.sqrt (2 / κ)
    let D₂ : ℝ := 2 * (|A| + |C_q|)
    |iteratedDeriv j (fun t ↦ φ (A * t ^ 2 + 2 * B * t * y + C_q * y ^ 2)) x| ≤
      (1 + D₁ + D₁ ^ 2 + D₂ + D₁ ^ 3 + 3 * D₁ * D₂) * M_φ := by
  intro D₁ D₂
  by_cases hQ : 2 < A * x ^ 2 + 2 * B * x * y + C_q * y ^ 2
  · have hopen : IsOpen {t : ℝ | 2 < A * t ^ 2 + 2 * B * t * y + C_q * y ^ 2} :=
      isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ ↦
        A * t ^ 2 + 2 * B * t * y + C_q * y ^ 2)
    have hev : (fun t ↦ φ (A * t ^ 2 + 2 * B * t * y + C_q * y ^ 2)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hQ) fun t ht ↦ hsupp _ (Or.inr ht.le)
    rw [(Filter.EventuallyEq.iteratedDeriv hev j).eq_of_nhds]
    simp only [iteratedDeriv_fun_const_zero, abs_zero]
    positivity
  · have hxy : x ^ 2 + y ^ 2 ≤ 2 / κ :=
      (le_div_iff₀ hκ).mpr (by linarith [hQ_lb x y, not_lt.mp hQ])
    have hx : |x| ≤ Real.sqrt (2 / κ) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
    have hy : |y| ≤ Real.sqrt (2 / κ) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    have hq1 : |2 * A * x + 2 * B * y| ≤ D₁ := by
      calc |2 * A * x + 2 * B * y| ≤ |2 * A * x| + |2 * B * y| := abs_add_le _ _
        _ = 2 * |A| * |x| + 2 * |B| * |y| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |A| * Real.sqrt (2 / κ) + 2 * |B| * Real.sqrt (2 / κ) := by gcongr
        _ ≤ D₁ := by dsimp [D₁]; nlinarith [abs_nonneg C_q, Real.sqrt_nonneg (2 / κ)]
    have hq2 : |2 * A| ≤ D₂ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp [D₂]; linarith [abs_nonneg C_q]
    rw [show (fun t ↦ φ (A * t ^ 2 + 2 * B * t * y + C_q * y ^ 2)) =
      fun t ↦ φ (A * t ^ 2 + (2 * B * y) * t + C_q * y ^ 2) by ext t; ring_nf]
    exact abs_iteratedDeriv_comp_quadratic_le hM (by positivity) (by positivity) hφ hφ_bd hq1 hq2 hj

/-- Derivative bound for the product of a `C^j` function (`j ≤ 3`) with a rescaled `smoothBump`. -/
lemma abs_iteratedDeriv_mul_smoothBump_le {f : ℝ → ℝ} {M_sh r₀ u₀ x : ℝ}
    (hM_sh : 0 ≤ M_sh) (hr₀ : 0 < r₀) {j : ℕ} (hj : j ≤ 3) (hf : ContDiff ℝ j f)
    (hf_bd : ∀ k ≤ j, |iteratedDeriv k f x| ≤ M_sh / (2 * r₀) ^ k) :
    |iteratedDeriv j (fun t ↦ f t * smoothBump (t / r₀ - u₀)) x| ≤
      8 * M_sh * 241920 / (2 * r₀) ^ j := by
  have hr2 : 0 < 2 * r₀ := by positivity
  have h2j : (2 : ℝ) ^ j ≤ 8 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
  have hsb_cd : ContDiff ℝ j (fun t ↦ smoothBump (t / r₀ - u₀)) :=
    (contDiff_smoothBump.of_le (by exact_mod_cast (by omega : j ≤ 4))).comp
      ((contDiff_id.div_const r₀).sub contDiff_const)
  have hbump_bd : ∀ k ≤ j, |iteratedDeriv k (fun t ↦ smoothBump (t / r₀ - u₀)) x| ≤
      241920 / (2 * r₀) ^ k := fun k hk ↦ by
    have hg : ContDiff ℝ k (fun w : ℝ ↦ smoothBump (w + (-u₀))) :=
      (contDiff_smoothBump.of_le (by exact_mod_cast (by omega : k ≤ 4))).comp
        (contDiff_id.add contDiff_const)
    rw [show (fun t ↦ smoothBump (t / r₀ - u₀)) = fun t ↦ (fun w ↦ smoothBump (w + (-u₀)))
      (r₀⁻¹ * t) by ext t; simp [div_eq_mul_inv, mul_comm, sub_eq_add_neg],
      iteratedDeriv_comp_const_mul hg r₀⁻¹]
    dsimp only
    rw [congr_fun (iteratedDeriv_comp_add_const k smoothBump (-u₀)) (r₀⁻¹ * x),
      abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hr₀)]
    have hsb := abs_iteratedDeriv_smoothBump_le k (by omega) (r₀⁻¹ * x - u₀)
    have h2k : (2 : ℝ) ^ k ≤ 8 :=
      (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 3)).trans (by norm_num)
    calc (r₀⁻¹) ^ k * |iteratedDeriv k smoothBump (r₀⁻¹ * x - u₀)|
        ≤ (r₀⁻¹) ^ k * 30240 := by gcongr
      _ = 30240 * (2 : ℝ) ^ k / (2 * r₀) ^ k := by rw [mul_pow, inv_pow]; field_simp [hr₀.ne']
      _ ≤ 30240 * 8 / (2 * r₀) ^ k := by gcongr
      _ = 241920 / (2 * r₀) ^ k := by norm_num
  have hm := abs_iteratedDeriv_mul_le hM_sh hr2 hf.contDiffAt hsb_cd.contDiffAt hf_bd hbump_bd
  calc _ ≤ 8 * (M_sh * 241920) / (2 * r₀) ^ j := hm.trans (by gcongr)
    _ = 8 * M_sh * 241920 / (2 * r₀) ^ j := by ring

/-- Uniform bound on `iteratedFDeriv ℝ j (fun v ↦ Real.log (Q₀ v))` (`3 ≤ j ≤ 6`) over the compact
annulus `1 / 8 ≤ Q₀ u ≤ 8` for a coercive binary quadratic form `Q₀`. -/
lemma norm_iteratedFDeriv_log_quad_le_six {A B C_q κ : ℝ} (hκ : 0 < κ)
    (hQ_lb : ∀ u : ℝ × ℝ,
      κ * (u.1 ^ 2 + u.2 ^ 2) ≤ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2) :
    ∃ M_log : ℝ, 0 < M_log ∧ ∀ j, 3 ≤ j → j ≤ 6 → ∀ u : ℝ × ℝ,
      1 / 8 ≤ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 →
      A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 ≤ 8 →
      ‖iteratedFDeriv ℝ j (fun v ↦ Real.log (A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C_q * v.2 ^ 2))
        u‖ ≤ M_log := by
  let Q₀ : ℝ × ℝ → ℝ := fun v ↦ A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C_q * v.2 ^ 2
  let h : ℝ × ℝ → ℝ := fun v ↦ Real.log (Q₀ v)
  have hQ₀_cd : ContDiff ℝ 6 Q₀ := by unfold Q₀; fun_prop
  let K_ann : Set (ℝ × ℝ) := {u : ℝ × ℝ | 1 / 8 ≤ Q₀ u ∧ Q₀ u ≤ 8}
  have hK_closed : IsClosed K_ann := (isClosed_le continuous_const hQ₀_cd.continuous).inter
    (isClosed_le hQ₀_cd.continuous continuous_const)
  have hK_sub : K_ann ⊆ Metric.closedBall 0 (Real.sqrt (8 / κ)) := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_cases |u.1| |u.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs]
      · linarith [sq_nonneg u.2]
      · linarith [sq_nonneg u.1]
    have h1 : κ * ‖u‖ ^ 2 ≤ 8 :=
      (mul_le_mul_of_nonneg_left hnorm hκ.le).trans ((hQ_lb u).trans hu.2)
    rw [← Real.sqrt_sq (norm_nonneg u)]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hκ).mpr (by linarith))
  have hK_comp : IsCompact K_ann :=
    (isCompact_closedBall 0 (Real.sqrt (8 / κ))).of_isClosed_subset hK_closed hK_sub
  have hU_open : IsOpen {u : ℝ × ℝ | 0 < Q₀ u} := isOpen_lt continuous_const hQ₀_cd.continuous
  have hcd : ContDiffOn ℝ 6 h {u : ℝ × ℝ | 0 < Q₀ u} := fun u hu ↦
    ((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hu.ne')).comp u
      hQ₀_cd.contDiffAt).contDiffWithinAt
  have hbd : ∀ j, 3 ≤ j → j ≤ 6 → ∃ Mj : ℝ, ∀ u ∈ K_ann, ‖iteratedFDeriv ℝ j h u‖ ≤ Mj :=
    fun j _ hj6 ↦ hK_comp.exists_bound_of_continuousOn fun u hu ↦
      ((hcd.contDiffAt (hU_open.mem_nhds
        (by linarith [hu.1] : 0 < Q₀ u))).continuousAt_iteratedFDeriv
        (by exact_mod_cast hj6)).continuousWithinAt
  obtain ⟨M3, hM3⟩ := hbd 3 (by omega) (by omega)
  obtain ⟨M4, hM4⟩ := hbd 4 (by omega) (by omega)
  obtain ⟨M5, hM5⟩ := hbd 5 (by omega) (by omega)
  obtain ⟨M6, hM6⟩ := hbd 6 (by omega) (by omega)
  refine ⟨max 1 (max M3 (max M4 (max M5 M6))), by positivity, fun j hj3 hj6 u hu1 hu2 ↦ ?_⟩
  have hu : u ∈ K_ann := ⟨hu1, hu2⟩
  interval_cases j
  · exact (hM3 u hu).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hM4 u hu).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hM5 u hu).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (hM6 u hu).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

private lemma logNormSq_hessian_partials {X Y : ℝ} (hpos : 0 < X ^ 2 + Y ^ 2) :
    iteratedDeriv 2 (fun t ↦ Real.log (t ^ 2 + Y ^ 2)) X =
      2 * (Y ^ 2 - X ^ 2) / (X ^ 2 + Y ^ 2) ^ 2 ∧
    iteratedDeriv 2 (fun s ↦ Real.log (X ^ 2 + s ^ 2)) Y =
      2 * (X ^ 2 - Y ^ 2) / (X ^ 2 + Y ^ 2) ^ 2 ∧
    deriv (fun s ↦ deriv (fun t ↦ Real.log (t ^ 2 + s ^ 2)) X) Y =
      -4 * X * Y / (X ^ 2 + Y ^ 2) ^ 2 := by
  have hd1 : ∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 →
      HasDerivAt (fun t ↦ Real.log (t ^ 2 + y ^ 2)) (2 * x / (x ^ 2 + y ^ 2)) x := fun x y h ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    refine ((Real.hasDerivAt_log h.ne').comp x hq).congr_deriv ?_; ring
  have hd2 : ∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 →
      HasDerivAt (fun s ↦ Real.log (x ^ 2 + s ^ 2)) (2 * y / (x ^ 2 + y ^ 2)) y := fun x y h ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ x ^ 2 + s ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    refine ((Real.hasDerivAt_log h.ne').comp y hq).congr_deriv ?_; ring
  have h1 : ∀ᶠ t in 𝓝 X, 0 < t ^ 2 + Y ^ 2 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 + Y ^ 2)).mem_nhds hpos
  have h2 : ∀ᶠ s in 𝓝 Y, 0 < X ^ 2 + s ^ 2 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun s : ℝ ↦ X ^ 2 + s ^ 2)).mem_nhds hpos
  have hden1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + Y ^ 2) (2 * X) X := by
    simpa using (hasDerivAt_pow 2 X).add_const (Y ^ 2)
  have hden2 : HasDerivAt (fun s : ℝ ↦ X ^ 2 + s ^ 2) (2 * Y) Y := by
    simpa using (hasDerivAt_pow 2 Y).const_add (X ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · have hev : deriv (fun t ↦ Real.log (t ^ 2 + Y ^ 2)) =ᶠ[𝓝 X] fun t ↦ 2 * t / (t ^ 2 + Y ^ 2) :=
      Filter.eventually_of_mem h1 fun t ht ↦ (hd1 t Y ht).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hev]
    have hd_num : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 X := by
      simpa using (hasDerivAt_id X).const_mul (2 : ℝ)
    change deriv ((fun t ↦ 2 * t) / (fun t ↦ t ^ 2 + Y ^ 2)) X = _
    rw [(hd_num.div hden1 hpos.ne').deriv]; ring
  · have hev : deriv (fun s ↦ Real.log (X ^ 2 + s ^ 2)) =ᶠ[𝓝 Y] fun s ↦ 2 * s / (X ^ 2 + s ^ 2) :=
      Filter.eventually_of_mem h2 fun s hs ↦ (hd2 X s hs).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hev]
    have hd_num : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 Y := by
      simpa using (hasDerivAt_id Y).const_mul (2 : ℝ)
    change deriv ((fun s ↦ 2 * s) / (fun s ↦ X ^ 2 + s ^ 2)) Y = _
    rw [(hd_num.div hden2 hpos.ne').deriv]; ring
  · have hev : (fun s ↦ deriv (fun t ↦ Real.log (t ^ 2 + s ^ 2)) X) =ᶠ[𝓝 Y]
        fun s ↦ 2 * X / (X ^ 2 + s ^ 2) :=
      Filter.eventually_of_mem h2 fun s hs ↦ (hd1 X s hs).deriv
    rw [Filter.EventuallyEq.deriv_eq hev]
    change deriv ((fun _ : ℝ ↦ 2 * X) / (fun s ↦ X ^ 2 + s ^ 2)) Y = _
    rw [((hasDerivAt_const Y (2 * X)).div hden2 hpos.ne').deriv]; ring

private lemma logNormSq_diff_hessian_partials {Z w : ℝ × ℝ}
    (hZ : 0 < Z.1 ^ 2 + Z.2 ^ 2) (hZ1 : 0 < (Z.1 + w.1) ^ 2 + (Z.2 + w.2) ^ 2) :
    let F_w : ℝ × ℝ → ℝ := fun p ↦
      Real.log ((p.1 + w.1) ^ 2 + (p.2 + w.2) ^ 2) - Real.log (p.1 ^ 2 + p.2 ^ 2)
    iteratedDeriv 2 (fun t ↦ F_w (t, Z.2)) Z.1 =
      iteratedDeriv 2 (fun t ↦ Real.log (t ^ 2 + (Z.2 + w.2) ^ 2)) (Z.1 + w.1) -
        iteratedDeriv 2 (fun t ↦ Real.log (t ^ 2 + Z.2 ^ 2)) Z.1 ∧
    iteratedDeriv 2 (fun s ↦ F_w (Z.1, s)) Z.2 =
      iteratedDeriv 2 (fun s ↦ Real.log ((Z.1 + w.1) ^ 2 + s ^ 2)) (Z.2 + w.2) -
        iteratedDeriv 2 (fun s ↦ Real.log (Z.1 ^ 2 + s ^ 2)) Z.2 ∧
    deriv (fun s ↦ deriv (fun t ↦ F_w (t, s)) Z.1) Z.2 =
      deriv (fun s ↦ deriv (fun t ↦ Real.log (t ^ 2 + s ^ 2)) (Z.1 + w.1)) (Z.2 + w.2) -
        deriv (fun s ↦ deriv (fun t ↦ Real.log (t ^ 2 + s ^ 2)) Z.1) Z.2 := by
  intro F_w
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.log (p.1 ^ 2 + p.2 ^ 2)
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
  have hF_cd : ContDiffOn ℝ 2 F U := fun p hp ↦
    ((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hp.ne')).comp p
      (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p)).contDiffWithinAt
  let V : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < (p.1 + w.1) ^ 2 + (p.2 + w.2) ^ 2 ∧ 0 < p.1 ^ 2 + p.2 ^ 2}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (p.1 + w.1) ^ 2 + (p.2 + w.2) ^ 2)).inter hU_open
  have hZ_V : Z ∈ V := ⟨hZ1, hZ⟩
  have hFs_cd : ContDiffOn ℝ 2 (fun p ↦ F (p + w)) V :=
    hF_cd.comp (contDiff_id.add contDiff_const).contDiffOn fun p hp ↦ hp.1
  have hF_cdV : ContDiffOn ℝ 2 F V := hF_cd.mono fun p hp ↦ hp.2
  have hFw_cd : ContDiffOn ℝ 2 F_w V := hFs_cd.sub hF_cdV
  have hifd : iteratedFDeriv ℝ 2 F_w Z =
      iteratedFDeriv ℝ 2 F (Z + w) - iteratedFDeriv ℝ 2 F Z := by
    rw [show F_w = fun p ↦ F (p + w) - F p from rfl,
      iteratedFDeriv_sub_of_contDiffOn hV_open 2 hFs_cd hF_cdV Z hZ_V,
      iteratedFDeriv_comp_add_right 2 w Z]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := congrArg (fun M ↦ M (fun _ : Fin 2 ↦ ((1 : ℝ), (0 : ℝ)))) hifd
    simp only [sub_apply] at h1
    rw [iteratedDeriv_slice_fst_eq hV_open hFw_cd (j := 2) le_rfl hZ_V,
      iteratedDeriv_slice_fst_eq hU_open hF_cd (j := 2) le_rfl (x := Z.1 + w.1) (y :=
        Z.2 + w.2) hZ1,
      iteratedDeriv_slice_fst_eq hU_open hF_cd (j := 2) le_rfl hZ]
    exact h1
  · have h1 := congrArg (fun M ↦ M (fun _ : Fin 2 ↦ ((0 : ℝ), (1 : ℝ)))) hifd
    simp only [sub_apply] at h1
    rw [iteratedDeriv_slice_snd_eq hV_open hFw_cd (j := 2) le_rfl hZ_V,
      iteratedDeriv_slice_snd_eq hU_open hF_cd (j := 2) le_rfl (x := Z.1 + w.1) (y :=
        Z.2 + w.2) hZ1,
      iteratedDeriv_slice_snd_eq hU_open hF_cd (j := 2) le_rfl hZ]
    exact h1
  · have h1 := congrArg (fun M ↦ M ![((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))]) hifd
    simp only [sub_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    rw [hessian_mixed_eq hV_open hFw_cd hZ_V,
      hessian_mixed_eq hU_open hF_cd (p := (Z.1 + w.1, Z.2 + w.2)) hZ1,
      hessian_mixed_eq hU_open hF_cd hZ]
    exact h1

private lemma logNormSq_diff_hessian_det_ge {Z w : ℝ × ℝ}
    (hZ_lo : 1 / 8 ≤ Z.1 ^ 2 + Z.2 ^ 2) (hZ_hi : Z.1 ^ 2 + Z.2 ^ 2 ≤ 8)
    (hw_small : w.1 ^ 2 + w.2 ^ 2 ≤ (Z.1 ^ 2 + Z.2 ^ 2) / 4) :
    let F_w : ℝ × ℝ → ℝ := fun p ↦
      Real.log ((p.1 + w.1) ^ 2 + (p.2 + w.2) ^ 2) - Real.log (p.1 ^ 2 + p.2 ^ 2)
    (1 / 288 : ℝ) * (w.1 ^ 2 + w.2 ^ 2) ≤
      |iteratedDeriv 2 (fun t ↦ F_w (t, Z.2)) Z.1 *
        iteratedDeriv 2 (fun s ↦ F_w (Z.1, s)) Z.2 -
        (deriv (fun s ↦ deriv (fun t ↦ F_w (t, s)) Z.1) Z.2) ^ 2| := by
  intro F_w
  let z : ℂ := ⟨Z.1, Z.2⟩; let ζ : ℂ := ⟨w.1, w.2⟩; let z₁ : ℂ := z + ζ
  have hz_sq : ‖z‖ ^ 2 = Z.1 ^ 2 + Z.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring
  have hζ_sq : ‖ζ‖ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [ζ]; ring
  have hz₁_sq : ‖z₁‖ ^ 2 = (Z.1 + w.1) ^ 2 + (Z.2 + w.2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z₁, z, ζ]; ring
  have hz_pos : 0 < ‖z‖ := by
    have : 0 < ‖z‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg z) fun h ↦ by rw [← h] at this; norm_num at this
  have hζ_le : ‖ζ‖ ≤ ‖z‖ / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg ζ), ← Real.sqrt_sq (by positivity : 0 ≤ ‖z‖ / 2)]
    exact Real.sqrt_le_sqrt (by rw [div_pow, hz_sq, hζ_sq]; linarith)
  have hz₁_lo : ‖z‖ / 2 ≤ ‖z₁‖ := by
    have htri := norm_sub_norm_le z (-ζ); simp only [sub_neg_eq_add, norm_neg] at htri; linarith
  have hz₁_pos : 0 < ‖z₁‖ := by linarith
  have hz₁_hi : ‖z₁‖ ≤ 3 / 2 * ‖z‖ := by linarith [norm_add_le z ζ]
  have h2z_lo : 3 / 2 * ‖z‖ ≤ ‖2 * z + ζ‖ := by
    have htri := norm_sub_norm_le (2 * z) (-ζ)
    simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_ofNat] at htri; linarith
  have hZ_pos : 0 < Z.1 ^ 2 + Z.2 ^ 2 := by linarith
  have hZ1_pos : 0 < (Z.1 + w.1) ^ 2 + (Z.2 + w.2) ^ 2 := by rw [← hz₁_sq]; positivity
  obtain ⟨hFw_xx, hFw_yy, hFw_xy⟩ := logNormSq_diff_hessian_partials hZ_pos hZ1_pos
  obtain ⟨hF1_xx, hF1_yy, hF1_xy⟩ := logNormSq_hessian_partials hZ1_pos
  obtain ⟨hF0_xx, hF0_yy, hF0_xy⟩ := logNormSq_hessian_partials hZ_pos
  have hre_im : ∀ (x y : ℝ) (u : ℂ), u = ⟨x, y⟩ →
      ((-2 : ℂ) / u ^ 2).re = 2 * (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 ∧
      ((-2 : ℂ) / u ^ 2).im = 4 * x * y / (x ^ 2 + y ^ 2) ^ 2 := fun x y u hu ↦ by
    subst hu
    have hsq : (⟨x, y⟩ : ℂ) ^ 2 = ⟨x ^ 2 - y ^ 2, 2 * x * y⟩ := by
      apply Complex.ext <;> simp [sq]; ring
    have hns : Complex.normSq (⟨x ^ 2 - y ^ 2, 2 * x * y⟩ : ℂ) = (x ^ 2 + y ^ 2) ^ 2 := by
      rw [Complex.normSq_apply]; dsimp; ring
    rw [hsq]
    exact ⟨by rw [Complex.div_re, hns]; simp; ring, by rw [Complex.div_im, hns]; simp; ring⟩
  obtain ⟨hre0, him0⟩ := hre_im Z.1 Z.2 z rfl
  obtain ⟨hre1, him1⟩ :=
    hre_im (Z.1 + w.1) (Z.2 + w.2) z₁ (by apply Complex.ext <;> simp [z₁, z, ζ])
  have hdet_eq :
      |iteratedDeriv 2 (fun t ↦ F_w (t, Z.2)) Z.1 *
        iteratedDeriv 2 (fun s ↦ F_w (Z.1, s)) Z.2 -
        (deriv (fun s ↦ deriv (fun t ↦ F_w (t, s)) Z.1) Z.2) ^ 2| =
        ‖(-2 : ℂ) / z₁ ^ 2 - (-2 : ℂ) / z ^ 2‖ ^ 2 := by
    rw [hFw_xx, hFw_yy, hFw_xy, hF1_xx, hF1_yy, hF1_xy, hF0_xx, hF0_yy, hF0_xy,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hre1, hre0, him1, him0]
    set a := 2 * ((Z.2 + w.2) ^ 2 - (Z.1 + w.1) ^ 2) / ((Z.1 + w.1) ^ 2 + (Z.2 + w.2) ^ 2) ^ 2 -
      2 * (Z.2 ^ 2 - Z.1 ^ 2) / (Z.1 ^ 2 + Z.2 ^ 2) ^ 2
    set b := -4 * (Z.1 + w.1) * (Z.2 + w.2) / ((Z.1 + w.1) ^ 2 + (Z.2 + w.2) ^ 2) ^ 2 -
      -4 * Z.1 * Z.2 / (Z.1 ^ 2 + Z.2 ^ 2) ^ 2
    have hyy : 2 * ((Z.1 + w.1) ^ 2 - (Z.2 + w.2) ^ 2) / ((Z.1 + w.1) ^ 2 + (Z.2 + w.2) ^ 2) ^ 2 -
        2 * (Z.1 ^ 2 - Z.2 ^ 2) / (Z.1 ^ 2 + Z.2 ^ 2) ^ 2 = -a := by dsimp [a]; ring
    have him' : 4 * (Z.1 + w.1) * (Z.2 + w.2) / ((Z.1 + w.1) ^ 2 + (Z.2 + w.2) ^ 2) ^ 2 -
        4 * Z.1 * Z.2 / (Z.1 ^ 2 + Z.2 ^ 2) ^ 2 = -b := by dsimp [b]; ring
    rw [hyy, him', show a * -a - b ^ 2 = -(a ^ 2 + b ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]; ring
  rw [hdet_eq]
  have hcid : (-2 : ℂ) / z₁ ^ 2 - (-2 : ℂ) / z ^ 2 = 2 * ζ * (2 * z + ζ) / (z ^ 2 * z₁ ^ 2) := by
    have : z₁ = z + ζ := rfl
    field_simp [norm_pos_iff.mp hz_pos, norm_pos_iff.mp hz₁_pos]; rw [this]; ring
  rw [hcid, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow,
    div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hnum : 4 * ‖ζ‖ ^ 2 * (9 / 4 * ‖z‖ ^ 2) ≤ (2 : ℝ) ^ 2 * ‖ζ‖ ^ 2 * ‖2 * z + ζ‖ ^ 2 := by
    have : 9 / 4 * ‖z‖ ^ 2 ≤ ‖2 * z + ζ‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2z_lo 2; nlinarith
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; gcongr
  have hden : ‖z‖ ^ 4 * ‖z₁‖ ^ 4 ≤ 81 / 16 * ‖z‖ ^ 8 := by
    have h2 : ‖z₁‖ ^ 4 ≤ 81 / 16 * ‖z‖ ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hz₁_hi 4
      linarith [show (3 / 2 * ‖z‖) ^ 4 = 81 / 16 * ‖z‖ ^ 4 by ring]
    calc _ ≤ ‖z‖ ^ 4 * (81 / 16 * ‖z‖ ^ 4) := by gcongr
      _ = 81 / 16 * ‖z‖ ^ 8 := by ring
  have hz6 : ‖z‖ ^ 6 ≤ 512 := by
    have := pow_le_pow_left₀ (by positivity) (show ‖z‖ ^ 2 ≤ 8 by linarith) 3
    linarith [show (‖z‖ ^ 2) ^ 3 = ‖z‖ ^ 6 by ring, show (8 : ℝ) ^ 3 = 512 by norm_num]
  calc (1 / 288 : ℝ) * (w.1 ^ 2 + w.2 ^ 2) = (16 / 9 : ℝ) * ‖ζ‖ ^ 2 / 512 := by rw [hζ_sq]; ring
    _ ≤ (16 / 9 : ℝ) * ‖ζ‖ ^ 2 / ‖z‖ ^ 6 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hz6
    _ = 4 * ‖ζ‖ ^ 2 * (9 / 4 * ‖z‖ ^ 2) / (81 / 16 * ‖z‖ ^ 8) := by
        field_simp [hz_pos.ne']; ring
    _ ≤ ((2 : ℝ) ^ 2 * ‖ζ‖ ^ 2 * ‖2 * z + ζ‖ ^ 2) / (‖z‖ ^ (2 * 2) * ‖z₁‖ ^ (2 * 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) (by simpa using hden)

private lemma hessian_det_comp_linear {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U) {a₁ a₂ b₁ b₂ : ℝ} {p : ℝ × ℝ}
    (hp : (a₁ * p.1 + a₂ * p.2, b₁ * p.1 + b₂ * p.2) ∈ U) :
    let H : ℝ × ℝ → ℝ := fun q ↦ G (a₁ * q.1 + a₂ * q.2, b₁ * q.1 + b₂ * q.2)
    let Lp : ℝ × ℝ := (a₁ * p.1 + a₂ * p.2, b₁ * p.1 + b₂ * p.2)
    iteratedDeriv 2 (fun t ↦ H (t, p.2)) p.1 * iteratedDeriv 2 (fun s ↦ H (p.1, s)) p.2 -
      (deriv (fun s ↦ deriv (fun t ↦ H (t, s)) p.1) p.2) ^ 2 =
      (a₁ * b₂ - b₁ * a₂) ^ 2 *
        (iteratedDeriv 2 (fun t ↦ G (t, Lp.2)) Lp.1 * iteratedDeriv 2 (fun s ↦ G (Lp.1, s)) Lp.2 -
          (deriv (fun s ↦ deriv (fun t ↦ G (t, s)) Lp.1) Lp.2) ^ 2) := by
  intro H Lp
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_apply : ∀ q : ℝ × ℝ, L q = (a₁ * q.1 + a₂ * q.2, b₁ * q.1 + b₂ * q.2) := fun q ↦ by
    simp [L]
  let V : Set (ℝ × ℝ) := L ⁻¹' U
  have hV_open : IsOpen V := hU.preimage L.continuous
  have hpV : p ∈ V := by simpa [V, hL_apply] using hp
  have hH_eq : H = fun q ↦ G (L q) := by ext q; simp [H, hL_apply]
  have hH_cd : ContDiffOn ℝ 2 H V := by
    rw [hH_eq]; exact hG.comp L.contDiff.contDiffOn fun _ hq ↦ hq
  have h2_eq : ∀ u v : ℝ × ℝ,
      fderiv ℝ (fderiv ℝ H) p u v = fderiv ℝ (fderiv ℝ G) (L p) (L u) (L v) := fun u v ↦ by
    have hev : (fun q ↦ fderiv ℝ H q v) =ᶠ[𝓝 p] fun q ↦ fderiv ℝ G (L q) (L v) :=
      Filter.eventually_of_mem (hV_open.mem_nhds hpV) fun q hq ↦ by
        have hHq : HasFDerivAt H ((fderiv ℝ G (L q)).comp L) q := by
          rw [hH_eq]
          exact (((hG.contDiffAt (hU.mem_nhds hq)).differentiableAt
            (by norm_num)).hasFDerivAt).comp q L.hasFDerivAt
        dsimp only; rw [hHq.fderiv]; rfl
    have hdH := (((hH_cd.contDiffAt (hV_open.mem_nhds hpV)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hdG := (((hG.contDiffAt (hU.mem_nhds hpV)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    let ev1 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    let ev2 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (L v)
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev
    change fderiv ℝ (ev1 ∘ fderiv ℝ H) p = fderiv ℝ (ev2 ∘ fderiv ℝ G ∘ L) p at hfd
    rw [(ev1.hasFDerivAt.comp p hdH).fderiv,
      (ev2.hasFDerivAt.comp p (hdG.comp p L.hasFDerivAt)).fderiv] at hfd
    simpa [ev1, ev2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
      congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ ↦ T u) hfd
  let e₁ : ℝ × ℝ := (1, 0); let e₂ : ℝ × ℝ := (0, 1)
  have hLe₁ : L e₁ = a₁ • e₁ + b₁ • e₂ := by rw [hL_apply]; ext <;> simp [e₁, e₂]
  have hLe₂ : L e₂ = a₂ • e₁ + b₂ • e₂ := by rw [hL_apply]; ext <;> simp [e₁, e₂]
  have hsymm : fderiv ℝ (fderiv ℝ G) (L p) e₁ e₂ = fderiv ℝ (fderiv ℝ G) (L p) e₂ e₁ :=
    (hG.contDiffAt (hU.mem_nhds hpV)).isSymmSndFDerivAt (by norm_num) e₁ e₂
  have hH_xx : iteratedDeriv 2 (fun t ↦ H (t, p.2)) p.1 = fderiv ℝ (fderiv ℝ H) p e₁ e₁ := by
    rw [iteratedDeriv_slice_fst_eq hV_open hH_cd (j := 2) le_rfl hpV]
    simp [iteratedFDeriv_two_apply, e₁]
  have hH_yy : iteratedDeriv 2 (fun s ↦ H (p.1, s)) p.2 = fderiv ℝ (fderiv ℝ H) p e₂ e₂ := by
    rw [iteratedDeriv_slice_snd_eq hV_open hH_cd (j := 2) le_rfl hpV]
    simp [iteratedFDeriv_two_apply, e₂]
  have hH_xy : deriv (fun s ↦ deriv (fun t ↦ H (t, s)) p.1) p.2 =
      fderiv ℝ (fderiv ℝ H) p e₂ e₁ := hessian_mixed_eq hV_open hH_cd hpV
  have hG_xx : iteratedDeriv 2 (fun t ↦ G (t, Lp.2)) Lp.1 = fderiv ℝ (fderiv ℝ G) (L p) e₁ e₁ := by
    rw [hL_apply p, iteratedDeriv_slice_fst_eq hU hG (j := 2) le_rfl hp]
    simp [iteratedFDeriv_two_apply, e₁]
  have hG_yy : iteratedDeriv 2 (fun s ↦ G (Lp.1, s)) Lp.2 = fderiv ℝ (fderiv ℝ G) (L p) e₂ e₂ := by
    rw [hL_apply p, iteratedDeriv_slice_snd_eq hU hG (j := 2) le_rfl hp]
    simp [iteratedFDeriv_two_apply, e₂]
  have hG_xy : deriv (fun s ↦ deriv (fun t ↦ G (t, s)) Lp.1) Lp.2 =
      fderiv ℝ (fderiv ℝ G) (L p) e₂ e₁ := by rw [hL_apply p]; exact hessian_mixed_eq hU hG hp
  rw [hH_xx, hH_yy, hH_xy, hG_xx, hG_yy, hG_xy, h2_eq e₁ e₁, h2_eq e₂ e₂, h2_eq e₂ e₁, hLe₁, hLe₂]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]; ring

private lemma log_quad_diff_hessian_det_ge {ω₁ ω₂ : ℂ} {κ : ℝ} (hκ : 0 < κ)
    (hlb : ∀ x y : ℝ, κ * (x ^ 2 + y ^ 2) ≤ ‖x • ω₁ + y • ω₂‖ ^ 2)
    {u v : ℝ × ℝ} (hu_lo : 1 / 8 ≤ ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2)
    (hu_hi : ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2 ≤ 8)
    (hv_small : ‖v.1 • ω₁ + v.2 • ω₂‖ ^ 2 ≤ 1 / 32) :
    let Δ : ℝ := ω₁.re * ω₂.im - ω₁.im * ω₂.re
    let H_v : ℝ × ℝ → ℝ := fun z ↦
      Real.log (‖(z.1 + v.1) • ω₁ + (z.2 + v.2) • ω₂‖ ^ 2) -
        Real.log (‖z.1 • ω₁ + z.2 • ω₂‖ ^ 2)
    (Δ ^ 2 * κ / 288) * ‖v‖ ^ 2 ≤
      |iteratedDeriv 2 (fun t ↦ H_v (t, u.2)) u.1 *
        iteratedDeriv 2 (fun s ↦ H_v (u.1, s)) u.2 -
        (deriv (fun s ↦ deriv (fun t ↦ H_v (t, s)) u.1) u.2) ^ 2| := by
  intro Δ H_v
  let L_fn : ℝ × ℝ → ℝ × ℝ := fun p ↦ (ω₁.re * p.1 + ω₂.re * p.2, ω₁.im * p.1 + ω₂.im * p.2)
  have hnorm_L : ∀ p : ℝ × ℝ, ‖p.1 • ω₁ + p.2 • ω₂‖ ^ 2 = (L_fn p).1 ^ 2 + (L_fn p).2 ^ 2 := by
    intro p; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [L_fn, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  let Z := L_fn u; let w := L_fn v
  let F_w : ℝ × ℝ → ℝ := fun p ↦
    Real.log ((p.1 + w.1) ^ 2 + (p.2 + w.2) ^ 2) - Real.log (p.1 ^ 2 + p.2 ^ 2)
  have hH_eq : H_v = fun z ↦ F_w (L_fn z) := by
    ext z
    have hadd : L_fn (z + v) = L_fn z + w := by ext <;> simp [L_fn, w] <;> ring
    have h1 : ‖(z.1 + v.1) • ω₁ + (z.2 + v.2) • ω₂‖ ^ 2 =
        ((L_fn z).1 + w.1) ^ 2 + ((L_fn z).2 + w.2) ^ 2 := by simpa [hadd] using hnorm_L (z + v)
    change Real.log (‖(z.1 + v.1) • ω₁ + (z.2 + v.2) • ω₂‖ ^ 2) -
      Real.log (‖z.1 • ω₁ + z.2 • ω₂‖ ^ 2) = _
    rw [h1, hnorm_L z]
  have hZ_lo : 1 / 8 ≤ Z.1 ^ 2 + Z.2 ^ 2 := by rwa [← hnorm_L u]
  have hZ_hi : Z.1 ^ 2 + Z.2 ^ 2 ≤ 8 := by rwa [← hnorm_L u]
  have hw_small : w.1 ^ 2 + w.2 ^ 2 ≤ (Z.1 ^ 2 + Z.2 ^ 2) / 4 := by rw [← hnorm_L v]; linarith
  have hZ1_pos : 0 < (Z.1 + w.1) ^ 2 + (Z.2 + w.2) ^ 2 := by
    nlinarith [sq_nonneg (Z.1 + 2 * w.1), sq_nonneg (Z.2 + 2 * w.2)]
  let U_fw : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < (p.1 + w.1) ^ 2 + (p.2 + w.2) ^ 2 ∧ 0 < p.1 ^ 2 + p.2 ^ 2}
  have hU_open : IsOpen U_fw :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (p.1 + w.1) ^ 2 + (p.2 + w.2) ^ 2)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2))
  have hFw_cd : ContDiffOn ℝ 2 F_w U_fw := fun p hp ↦
    (((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hp.1.ne')).comp p
      (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 + w.1) ^ 2 + (q.2 + w.2) ^ 2) p)).sub
      ((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hp.2.ne')).comp p
        (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p))).contDiffWithinAt
  have hcomp := hessian_det_comp_linear hU_open hFw_cd (a₁ := ω₁.re) (a₂ := ω₂.re)
    (b₁ := ω₁.im) (b₂ := ω₂.im) (p := u) ⟨hZ1_pos, by linarith⟩
  have hdet_Fw := logNormSq_diff_hessian_det_ge hZ_lo hZ_hi hw_small
  rw [hH_eq]
  change (Δ ^ 2 * κ / 288) * ‖v‖ ^ 2 ≤
    |iteratedDeriv 2 (fun t ↦ F_w (L_fn (t, u.2))) u.1 *
      iteratedDeriv 2 (fun s ↦ F_w (L_fn (u.1, s))) u.2 -
      (deriv (fun s ↦ deriv (fun t ↦ F_w (L_fn (t, s))) u.1) u.2) ^ 2|
  rw [hcomp, abs_mul, abs_pow, sq_abs]
  have hv_le : κ * ‖v‖ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
    rw [← hnorm_L v]
    have hnorm : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_cases |v.1| |v.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs]
      · linarith [sq_nonneg v.2]
      · linarith [sq_nonneg v.1]
    exact (mul_le_mul_of_nonneg_left hnorm hκ.le).trans (hlb v.1 v.2)
  calc (Δ ^ 2 * κ / 288) * ‖v‖ ^ 2 = Δ ^ 2 * ((1 / 288 : ℝ) * (κ * ‖v‖ ^ 2)) := by ring
    _ ≤ Δ ^ 2 * ((1 / 288 : ℝ) * (w.1 ^ 2 + w.2 ^ 2)) := by gcongr
    _ ≤ Δ ^ 2 * |iteratedDeriv 2 (fun t ↦ F_w (t, Z.2)) Z.1 *
          iteratedDeriv 2 (fun s ↦ F_w (Z.1, s)) Z.2 -
          (deriv (fun s ↦ deriv (fun t ↦ F_w (t, s)) Z.1) Z.2) ^ 2| := by gcongr

/-- Any box `[a, a + r] × [c_y, c_y + r]` of side `r = 2 δ_box √R` containing an active point
`p_star` with `R / 2 < Q p_star < 2 R` has expanded neighborhood contained in the dyadic annulus
`R / 8 ≤ Q q ≤ 8 R`. -/
lemma annulus_of_active_box {ω₁ ω₂ z₀ : ℂ} {δ_box R a c_y : ℝ}
    (hR_pos : 0 < R) (hδ_norm : δ_box ≤ 1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1))) {p_star : ℝ × ℝ}
    (hp_box : p_star ∈ Icc a (a + 2 * (δ_box * Real.sqrt R)) ×ˢ
      Icc c_y (c_y + 2 * (δ_box * Real.sqrt R)))
    (hp_lo : R / 2 < ‖p_star.1 • ω₁ + p_star.2 • ω₂ + z₀‖ ^ 2)
    (hp_hi : ‖p_star.1 • ω₁ + p_star.2 • ω₂ + z₀‖ ^ 2 < 2 * R) :
    let r : ℝ := 2 * (δ_box * Real.sqrt R)
    ∀ q ∈ Ioo (a - 2 * r) (a + 3 * r) ×ˢ Ioo (c_y - 2 * r) (c_y + 3 * r),
      R / 8 ≤ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ∧ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ≤ 8 * R := by
  intro r q hq
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have h1 : |q.1 - p_star.1| ≤ 3 * r :=
    abs_le.mpr ⟨by linarith [hq.1.1, hp_box.1.2], by linarith [hq.1.2, hp_box.1.1]⟩
  have h2 : |q.2 - p_star.2| ≤ 3 * r :=
    abs_le.mpr ⟨by linarith [hq.2.1, hp_box.2.2], by linarith [hq.2.2, hp_box.2.1]⟩
  have hL_diff : ‖(q.1 - p_star.1) • ω₁ + (q.2 - p_star.2) • ω₂‖ ≤ (3 / 16) * Real.sqrt R := by
    have hle : 6 * (1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1))) * (‖ω₁‖ + ‖ω₂‖) ≤ 3 / 16 := by
      have hd : 128 * (‖ω₁‖ + ‖ω₂‖ + 1) ≠ 0 := by positivity
      have heq : 6 * (1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1))) * (‖ω₁‖ + ‖ω₂‖) =
          (6 * (‖ω₁‖ + ‖ω₂‖)) / (128 * (‖ω₁‖ + ‖ω₂‖ + 1)) := by field_simp [hd]
      rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [norm_nonneg ω₁, norm_nonneg ω₂]
    calc _ ≤ ‖(q.1 - p_star.1) • ω₁‖ + ‖(q.2 - p_star.2) • ω₂‖ := norm_add_le _ _
      _ = |q.1 - p_star.1| * ‖ω₁‖ + |q.2 - p_star.2| * ‖ω₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 3 * r * ‖ω₁‖ + 3 * r * ‖ω₂‖ := by gcongr
      _ = 6 * δ_box * (‖ω₁‖ + ‖ω₂‖) * Real.sqrt R := by dsimp [r]; ring
      _ ≤ 6 * (1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1))) * (‖ω₁‖ + ‖ω₂‖) * Real.sqrt R := by gcongr
      _ ≤ (3 / 16) * Real.sqrt R := mul_le_mul_of_nonneg_right hle hsqrtR_pos.le
  let Lq := q.1 • ω₁ + q.2 • ω₂ + z₀; let Lp := p_star.1 • ω₁ + p_star.2 • ω₂ + z₀
  have hL_eq : Lq - Lp = (q.1 - p_star.1) • ω₁ + (q.2 - p_star.2) • ω₂ := by
    simp only [Lq, Lp, sub_smul]; abel
  have hLp_lo : Real.sqrt (R / 2) ≤ ‖Lp‖ := by
    rw [← Real.sqrt_sq (norm_nonneg Lp)]; exact Real.sqrt_le_sqrt hp_lo.le
  have hLp_hi : ‖Lp‖ ≤ Real.sqrt (2 * R) := by
    rw [← Real.sqrt_sq (norm_nonneg Lp)]; exact Real.sqrt_le_sqrt hp_hi.le
  have hLq_lo : Real.sqrt R / 2 ≤ ‖Lq‖ := by
    have htri : ‖Lp‖ - ‖Lq - Lp‖ ≤ ‖Lq‖ := by
      have := norm_sub_norm_le Lp Lq; rw [norm_sub_rev] at this; linarith
    have h1 : Real.sqrt (R / 2) = Real.sqrt (1 / 2 : ℝ) * Real.sqrt R := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div, mul_comm, ← div_eq_mul_inv]
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) - 3 / 16 := by
      have : (11 / 16 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 16)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    rw [hL_eq] at htri
    calc Real.sqrt R / 2 = (1 / 2 : ℝ) * Real.sqrt R := by ring
      _ ≤ (Real.sqrt (1 / 2 : ℝ) - 3 / 16) * Real.sqrt R := by gcongr
      _ = Real.sqrt (R / 2) - (3 / 16) * Real.sqrt R := by rw [h1]; ring
      _ ≤ ‖Lp‖ - ‖(q.1 - p_star.1) • ω₁ + (q.2 - p_star.2) • ω₂‖ := sub_le_sub hLp_lo hL_diff
      _ ≤ ‖Lq‖ := htri
  have hLq_hi : ‖Lq‖ ≤ 2 * Real.sqrt R := by
    have htri : ‖Lq‖ ≤ ‖Lp‖ + ‖Lq - Lp‖ := by
      calc ‖Lq‖ = ‖Lp + (Lq - Lp)‖ := by simp
        _ ≤ ‖Lp‖ + ‖Lq - Lp‖ := norm_add_le _ _
    rw [hL_eq] at htri
    have hsqrt2 : Real.sqrt 2 + 3 / 16 ≤ 2 := by
      have : Real.sqrt 2 ≤ 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    calc _ ≤ Real.sqrt (2 * R) + (3 / 16) * Real.sqrt R := htri.trans (add_le_add hLp_hi hL_diff)
      _ = (Real.sqrt 2 + 3 / 16) * Real.sqrt R := by rw [Real.sqrt_mul zero_le_two R]; ring
      _ ≤ 2 * Real.sqrt R := by gcongr
  exact ⟨by have h := pow_le_pow_left₀ (by positivity) hLq_lo 2
            rw [div_pow, Real.sq_sqrt hR_pos.le] at h; linarith,
    by have h := pow_le_pow_left₀ (norm_nonneg _) hLq_hi 2
       rw [mul_pow, Real.sq_sqrt hR_pos.le] at h; linarith⟩

/-- Single-shift second-derivative bound for differenced logarithmic phases over a smoothed box. -/
lemma norm_binaryQuadForm_smooth_shift_le {ω₁ ω₂ z₀ : ℂ}
    {A B C_q Δ κ M_log : ℝ} {p_c : ℝ × ℝ}
    (hκ : 0 < κ) (hΔ_ne : Δ ≠ 0) (hM_log : 0 < M_log)
    (hQ₀_eq : ∀ u : ℝ × ℝ, ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2 =
      A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2)
    (hlb : ∀ x y : ℝ, κ * (x ^ 2 + y ^ 2) ≤ ‖x • ω₁ + y • ω₂‖ ^ 2)
    (hQ_trans : ∀ p : ℝ × ℝ, ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2 =
      A * (p - p_c).1 ^ 2 + 2 * B * (p - p_c).1 * (p - p_c).2 + C_q * (p - p_c).2 ^ 2)
    (hΔ_def : Δ = ω₁.re * ω₂.im - ω₁.im * ω₂.re)
    (hlog_bd : ∀ j, 3 ≤ j → j ≤ 6 → ∀ u : ℝ × ℝ,
      1 / 8 ≤ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 →
      A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 ≤ 8 →
      ‖iteratedFDeriv ℝ j (fun v ↦ Real.log (A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C_q * v.2 ^ 2))
        u‖ ≤ M_log) :
    ∃ C_bd : ℝ, 0 < C_bd ∧ ∀ {t R a c_y r B_w : ℝ},
      0 < |t| → 0 < R → 1 ≤ r → 0 ≤ B_w →
      r ≤ min (1 / 2) ((Δ ^ 2 * κ / (1152 * π ^ 2)) / (2 * (M_log / (2 * π))) /
        (24 * (M_log / (2 * π)))) * Real.sqrt R →
      ∀ {w : ℝ × ℝ → ℝ}, ContDiff ℝ 3 w →
      (∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c_y (c_y + r)) → w (x, y) = 0) →
      (∀ j ≤ 3, ∀ x y, |iteratedDeriv j (fun s ↦ w (s, y)) x| ≤ B_w / r ^ j ∧
        |iteratedDeriv j (fun s ↦ w (x, s)) y| ≤ B_w / r ^ j) →
      (∀ q ∈ Ioo (a - 2 * r) (a + 3 * r) ×ˢ Ioo (c_y - 2 * r) (c_y + 3 * r),
        R / 8 ≤ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ∧ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ≤ 8 * R) →
      ∀ {A₁ B₁ A₂ B₂ : ℤ}, (A₁ : ℝ) ≤ a → a + r ≤ (B₁ : ℝ) →
      (A₂ : ℝ) ≤ c_y → c_y + r ≤ (B₂ : ℝ) →
      ∀ {h : ℤ × ℤ}, h ≠ (0, 0) → ‖((h.1 : ℝ), (h.2 : ℝ))‖ ≤ r →
      |t| * ‖((h.1 : ℝ), (h.2 : ℝ))‖ / (R * Real.sqrt R) ≤ 1 →
      ‖((h.1 : ℝ) / Real.sqrt R) • ω₁ + ((h.2 : ℝ) / Real.sqrt R) • ω₂‖ ^ 2 ≤ 1 / 32 →
      let g : ℝ × ℝ → ℝ := fun p ↦ -(t / (2 * π)) * Real.log (‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2)
      let F : ℤ × ℤ → ℂ := fun p ↦ (w (p.1, p.2) : ℂ) * cexp (2 * π * I * (g (p.1, p.2) : ℂ))
      let lam_h : ℝ := |t| * ‖((h.1 : ℝ), (h.2 : ℝ))‖ / (R * Real.sqrt R)
      ‖∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, F (p + h) * star (F p)‖ ≤
        C_bd * (8 * B_w ^ 2) * (r ^ 2 * lam_h + r + 1 / lam_h) := by
  obtain ⟨C_bd, hCbd_pos, hvdC⟩ := norm_sum_exp_le_twoDim_secondDeriv
    (by positivity : 0 < Δ ^ 2 * κ / (1152 * π ^ 2))
    (by positivity : 0 < M_log / (2 * π)) (by positivity : 0 < M_log / (2 * π))
  refine ⟨C_bd, hCbd_pos, fun {t R a c_y r B_w} ht_pos hR_pos hr_ge1 hBw hr_cbox
    {w} hw_cd hw_supp hw_bd hU_big_ann {A₁ B₁ A₂ B₂} hA₁ hB₁ hA₂ hB₂
    {h} hh_ne hh_le_r hh_lam hh_vsmall ↦ ?_⟩
  intro g F lam_h
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hr_pos : 0 < r := by linarith
  let h_r : ℝ × ℝ := ((h.1 : ℝ), (h.2 : ℝ))
  have hh_norm_pos : 0 < ‖h_r‖ := norm_pos_iff.mpr fun h0 ↦ hh_ne
    (Prod.ext (Int.cast_eq_zero.mp (congrArg Prod.fst h0))
      (Int.cast_eq_zero.mp (congrArg Prod.snd h0)))
  let U : Set (ℝ × ℝ) := Ioo (a - r) (a + 2 * r) ×ˢ Ioo (c_y - r) (c_y + 2 * r)
  let U_big : Set (ℝ × ℝ) := Ioo (a - 2 * r) (a + 3 * r) ×ˢ Ioo (c_y - 2 * r) (c_y + 3 * r)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUbig_open : IsOpen U_big := isOpen_Ioo.prod isOpen_Ioo
  have hU_sub : U ⊆ U_big := fun q hq ↦
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hU_shift_sub : ∀ q ∈ U, q + h_r ∈ U_big := fun q hq ↦ by
    have hnorm_h : ‖h_r‖ = max |(h.1 : ℝ)| |(h.2 : ℝ)| := by
      simp [h_r, Prod.norm_def, Real.norm_eq_abs]
    have h1_le : |(h.1 : ℝ)| ≤ r := (le_max_left _ _).trans (hnorm_h ▸ hh_le_r)
    have h2_le : |(h.2 : ℝ)| ≤ r := (le_max_right _ _).trans (hnorm_h ▸ hh_le_r)
    rcases abs_le.mp h1_le with ⟨h1a, h1b⟩
    rcases abs_le.mp h2_le with ⟨h2a, h2b⟩
    simp only [U_big, Set.mem_prod, Set.mem_Ioo, Prod.fst_add, Prod.snd_add]
    exact ⟨⟨by linarith [hq.1.1, h1a], by linarith [hq.1.2, h1b]⟩,
      ⟨by linarith [hq.2.1, h2a], by linarith [hq.2.2, h2b]⟩⟩
  let Q : ℝ × ℝ → ℝ := fun p ↦ ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2
  let Q₀ : ℝ × ℝ → ℝ := fun u ↦ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2
  let h_unit : ℝ × ℝ → ℝ := fun u ↦ Real.log (Q₀ u)
  have hQ_scale : ∀ p : ℝ × ℝ, Q p / R = Q₀ ((Real.sqrt R)⁻¹ • (p - p_c)) := fun p ↦ by
    rw [show Q p = Q₀ (p - p_c) from hQ_trans p]
    simp only [Q₀, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hsq : ((Real.sqrt R)⁻¹) ^ 2 = R⁻¹ := by rw [inv_pow, Real.sq_sqrt hR_pos.le]
    calc _ = R⁻¹ * (A * (p - p_c).1 ^ 2 + 2 * B * (p - p_c).1 * (p - p_c).2 +
            C_q * (p - p_c).2 ^ 2) := by ring
      _ = _ := by rw [← hsq]; ring
  have hQ₀_cd6 : ContDiff ℝ 6 Q₀ := by unfold Q₀; fun_prop
  have h_unit_cd : ∀ q ∈ U_big, ContDiffAt ℝ 6 h_unit ((Real.sqrt R)⁻¹ • (q - p_c)) := fun q hq ↦ by
    have hQu : 1 / 8 ≤ Q₀ ((Real.sqrt R)⁻¹ • (q - p_c)) := by
      rw [← hQ_scale q]
      exact (div_le_div_iff₀ (by norm_num) hR_pos).mpr (by linarith [(hU_big_ann q hq).1])
    exact (Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds (by linarith : Q₀ _ ≠ 0))).comp _
      hQ₀_cd6.contDiffAt
  have hg_eq : ∀ q ∈ U_big, g q = -(t / (2 * π)) * Real.log R +
      (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (q - p_c))) := fun q hq ↦ by
    have hQu : 0 < Q₀ ((Real.sqrt R)⁻¹ • (q - p_c)) := by
      rw [← hQ_scale q]; exact div_pos (by linarith [(hU_big_ann q hq).1]) hR_pos
    have hlog : Real.log (Q q) = Real.log R + h_unit ((Real.sqrt R)⁻¹ • (q - p_c)) := by
      have hq_eq : Q q = R * Q₀ ((Real.sqrt R)⁻¹ • (q - p_c)) := by
        rw [← hQ_scale q]; field_simp [hR_pos.ne']
      rw [hq_eq, Real.log_mul hR_pos.ne' hQu.ne']
    change -(t / (2 * π)) * Real.log (Q q) = _; rw [hlog]; ring
  have hg_cd6 : ContDiffOn ℝ 6 g U_big := fun q hq ↦ by
    have hev : g =ᶠ[𝓝 q] fun p ↦ -(t / (2 * π)) * Real.log R +
        (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) :=
      Filter.eventually_of_mem (hUbig_open.mem_nhds hq) fun p hp ↦ hg_eq p hp
    have haff : ContDiffAt ℝ 6 (fun p : ℝ × ℝ ↦ (Real.sqrt R)⁻¹ • (p - p_c)) q := by fun_prop
    exact ((contDiffAt_const.add (contDiffAt_const.mul
      ((h_unit_cd q hq).comp q haff))).congr_of_eventuallyEq hev).contDiffWithinAt
  have hg_iter_bd : ∀ k, 3 ≤ k → k ≤ 6 → ∀ q ∈ U_big,
      ‖iteratedFDeriv ℝ k g q‖ ≤ (M_log / (2 * π)) * (|t| / (R * Real.sqrt R)) /
        (Real.sqrt R) ^ (k - 3) := by
    intro k hk3 hk6 q hq
    have hev : g =ᶠ[𝓝 q] fun p ↦ -(t / (2 * π)) * Real.log R +
        (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) :=
      Filter.eventually_of_mem (hUbig_open.mem_nhds hq) fun p hp ↦ hg_eq p hp
    have hq_cd : ContDiffAt ℝ k h_unit ((Real.sqrt R)⁻¹ • (q - p_c)) :=
      (h_unit_cd q hq).of_le (by exact_mod_cast hk6)
    have haff_k : ContDiffAt ℝ k (fun p : ℝ × ℝ ↦ (Real.sqrt R)⁻¹ • (p - p_c)) q := by fun_prop
    have hcomp_k : ContDiffAt ℝ k (fun p ↦ h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) q :=
      show ContDiffAt ℝ k (h_unit ∘ fun p ↦ (Real.sqrt R)⁻¹ • (p - p_c)) q from
        hq_cd.comp q haff_k
    have h_ifd : iteratedFDeriv ℝ k g q =
        (-(t / (2 * π)) * ((Real.sqrt R)⁻¹) ^ k) •
          iteratedFDeriv ℝ k h_unit ((Real.sqrt R)⁻¹ • (q - p_c)) := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds,
        show (fun p ↦ -(t / (2 * π)) * Real.log R +
          (-(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c)))) =
          (fun _ ↦ -(t / (2 * π)) * Real.log R) +
            (fun p ↦ -(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) from rfl,
        iteratedFDeriv_add_apply contDiffAt_const (contDiffAt_const.mul hcomp_k),
        iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, zero_add,
        show (fun p ↦ -(t / (2 * π)) * h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) =
          (-(t / (2 * π))) • (fun p ↦ h_unit ((Real.sqrt R)⁻¹ • (p - p_c))) from rfl,
        iteratedFDeriv_const_smul_apply hcomp_k,
        iteratedFDeriv_comp_sub_smul_of_contDiffAt k q hq_cd, smul_smul]
    rw [h_ifd, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
      abs_of_pos (by positivity : 0 < 2 * π), abs_pow, abs_of_pos (inv_pos.mpr hsqrtR_pos)]
    have hQu_lo : 1 / 8 ≤ Q₀ ((Real.sqrt R)⁻¹ • (q - p_c)) := by
      rw [← hQ_scale q]
      exact (div_le_div_iff₀ (by norm_num) hR_pos).mpr (by linarith [(hU_big_ann q hq).1])
    have hQu_hi : Q₀ ((Real.sqrt R)⁻¹ • (q - p_c)) ≤ 8 := by
      rw [← hQ_scale q]; exact (div_le_iff₀ hR_pos).mpr (by linarith [(hU_big_ann q hq).2])
    have hpow_split : ((Real.sqrt R)⁻¹) ^ k =
      (R * Real.sqrt R)⁻¹ * ((Real.sqrt R)⁻¹) ^ (k - 3) := by
      calc ((Real.sqrt R)⁻¹) ^ k = ((Real.sqrt R)⁻¹) ^ (3 + (k - 3)) := by congr 1; omega
        _ = ((Real.sqrt R)⁻¹) ^ 3 * ((Real.sqrt R)⁻¹) ^ (k - 3) := pow_add _ 3 (k - 3)
        _ = (R * Real.sqrt R)⁻¹ * ((Real.sqrt R)⁻¹) ^ (k - 3) := by
            rw [inv_pow, show (Real.sqrt R) ^ 3 = R * Real.sqrt R by
              rw [pow_succ, Real.sq_sqrt hR_pos.le]]
    calc _ ≤ (|t| / (2 * π) * ((R * Real.sqrt R)⁻¹ * ((Real.sqrt R)⁻¹) ^ (k - 3))) * M_log := by
          rw [hpow_split]; exact mul_le_mul_of_nonneg_left (hlog_bd k hk3 hk6 _ hQu_lo hQu_hi)
            (by positivity)
      _ = (M_log / (2 * π)) * (|t| / (R * Real.sqrt R)) / (Real.sqrt R) ^ (k - 3) := by
          rw [inv_pow]; ring
  let w_h : ℝ × ℝ → ℝ := fun p ↦ w (p + h_r) * w p
  let g_h : ℝ × ℝ → ℝ := fun p ↦ g (p + h_r) - g p
  have hw_h_cd : ContDiff ℝ 3 w_h := (hw_cd.comp (contDiff_id.add contDiff_const)).mul hw_cd
  have hw_h_bd : ∀ j ≤ 3, ∀ x y,
      |iteratedDeriv j (fun s ↦ w_h (s, y)) x| ≤ 8 * B_w ^ 2 / r ^ j ∧
      |iteratedDeriv j (fun s ↦ w_h (x, s)) y| ≤ 8 * B_w ^ 2 / r ^ j := fun j hj x y ↦ by
    have h2j : (2 : ℝ) ^ j ≤ 8 := (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
    refine ⟨?_, ?_⟩
    · have hm := abs_iteratedDeriv_mul_le (f₁ := fun s ↦ w (s + h_r.1, y + h_r.2))
        (f₂ := fun s ↦ w (s, y)) hBw hr_pos
        (((hw_cd.of_le (by exact_mod_cast hj)).comp
          ((contDiff_id.add contDiff_const).prodMk contDiff_const)).contDiffAt)
        (((hw_cd.of_le (by exact_mod_cast hj)).comp (contDiff_id.prodMk contDiff_const)).contDiffAt)
        (fun i hi ↦ by
          rw [congr_fun (iteratedDeriv_comp_add_const i (fun s ↦ w (s, y + h_r.2)) h_r.1) x]
          exact (hw_bd i (by omega) (x + h_r.1) (y + h_r.2)).1)
        (fun i hi ↦ (hw_bd i (by omega) x y).1)
      calc _ ≤ 8 * (B_w * B_w) / r ^ j := hm.trans (by gcongr)
        _ = 8 * B_w ^ 2 / r ^ j := by ring
    · have hm := abs_iteratedDeriv_mul_le (f₁ := fun s ↦ w (x + h_r.1, s + h_r.2))
        (f₂ := fun s ↦ w (x, s)) hBw hr_pos
        (((hw_cd.of_le (by exact_mod_cast hj)).comp
          (contDiff_const.prodMk (contDiff_id.add contDiff_const))).contDiffAt)
        (((hw_cd.of_le (by exact_mod_cast hj)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
        (fun i hi ↦ by
          rw [congr_fun (iteratedDeriv_comp_add_const i (fun s ↦ w (x + h_r.1, s)) h_r.2) y]
          exact (hw_bd i (by omega) (x + h_r.1) (y + h_r.2)).2)
        (fun i hi ↦ (hw_bd i (by omega) x y).2)
      calc _ ≤ 8 * (B_w * B_w) / r ^ j := hm.trans (by gcongr)
        _ = 8 * B_w ^ 2 / r ^ j := by ring
  have hg_shift_cd : ContDiffOn ℝ 5 (fun p ↦ g (p + h_r)) U :=
    (hg_cd6.of_le (by norm_num)).comp (contDiff_id.add contDiff_const).contDiffOn hU_shift_sub
  have hg_h_cd : ContDiffOn ℝ 5 g_h U := hg_shift_cd.sub ((hg_cd6.of_le (by norm_num)).mono hU_sub)
  have hg_h_bd : ∀ k, 2 ≤ k → k ≤ 5 → ∀ q ∈ U,
      ‖iteratedFDeriv ℝ k g_h q‖ ≤ (M_log / (2 * π)) * lam_h / (Real.sqrt R) ^ (k - 2) := by
    intro k hk2 hk5 q hq
    rw [show g_h = fun p ↦ g (p + h_r) - g p from rfl,
      iteratedFDeriv_sub_of_contDiffOn hU_open k (hg_shift_cd.of_le (by exact_mod_cast hk5))
        ((hg_cd6.of_le (by exact_mod_cast (by omega : k ≤ 6))).mono hU_sub) q hq,
      iteratedFDeriv_comp_add_right k h_r q]
    have hmvt := norm_iteratedFDeriv_sub_le_of_convex hUbig_open
      ((convex_Ioo _ _).prod (convex_Ioo _ _))
      (j := k) (hg_cd6.of_le (by exact_mod_cast (by omega : k + 1 ≤ 6)))
      (fun p hp ↦ hg_iter_bd (k + 1) (by omega) (by omega) p hp) (hU_sub hq) (hU_shift_sub q hq)
    rw [add_sub_cancel_left] at hmvt
    refine hmvt.trans ?_; rw [show k + 1 - 3 = k - 2 by omega]; dsimp [lam_h]; ring_nf; exact le_rfl
  have hg_h_det : ∀ q ∈ U, (Δ ^ 2 * κ / (1152 * π ^ 2)) * lam_h ^ 2 ≤
      |iteratedDeriv 2 (fun s ↦ g_h (s, q.2)) q.1 * iteratedDeriv 2 (fun s ↦ g_h (q.1, s)) q.2 -
        (deriv (fun s ↦ deriv (fun z ↦ g_h (z, s)) q.1) q.2) ^ 2| := by
    intro q hq
    let u : ℝ × ℝ := (Real.sqrt R)⁻¹ • (q - p_c); let v : ℝ × ℝ := (Real.sqrt R)⁻¹ • h_r
    let H_v : ℝ × ℝ → ℝ := fun z ↦
      Real.log (‖(z.1 + v.1) • ω₁ + (z.2 + v.2) • ω₂‖ ^ 2) - Real.log (‖z.1 • ω₁ + z.2 • ω₂‖ ^ 2)
    have hQu_lo : 1 / 8 ≤ ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2 := by
      rw [hQ₀_eq u, show A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 = Q₀ u from rfl,
        ← hQ_scale q]
      exact (div_le_div_iff₀ (by norm_num) hR_pos).mpr (by linarith [(hU_big_ann q (hU_sub hq)).1])
    have hQu_hi : ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2 ≤ 8 := by
      rw [hQ₀_eq u, show A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 = Q₀ u from rfl,
        ← hQ_scale q]
      exact (div_le_iff₀ hR_pos).mpr (by linarith [(hU_big_ann q (hU_sub hq)).2])
    have hv_small : ‖v.1 • ω₁ + v.2 • ω₂‖ ^ 2 ≤ 1 / 32 := by
      have hv1 : v.1 = (h.1 : ℝ) / Real.sqrt R := by dsimp [v, h_r]; rw [div_eq_inv_mul]
      have hv2 : v.2 = (h.2 : ℝ) / Real.sqrt R := by dsimp [v, h_r]; rw [div_eq_inv_mul]
      rw [hv1, hv2]; exact hh_vsmall
    have hdet_u := log_quad_diff_hessian_det_ge hκ hlb hQu_lo hQu_hi hv_small
    have hHv_eq : ∀ z : ℝ × ℝ, H_v z = h_unit (z + v) - h_unit z := fun z ↦ by
      change Real.log (‖(z + v).1 • ω₁ + (z + v).2 • ω₂‖ ^ 2) - Real.log (‖z.1 • ω₁ +
        z.2 • ω₂‖ ^ 2) = _
      rw [hQ₀_eq (z + v), hQ₀_eq z]
    have hg_h_eq : ∀ p ∈ U, g_h p = -(t / (2 * π)) * H_v ((Real.sqrt R)⁻¹ • (p - p_c)) :=
      fun p hp ↦ by
        have harg : (Real.sqrt R)⁻¹ • (p + h_r - p_c) = (Real.sqrt R)⁻¹ • (p - p_c) + v := by
          ext <;> simp [v] <;> ring
        rw [show g_h p = g (p + h_r) - g p from rfl, hg_eq (p + h_r) (hU_shift_sub p hp),
          hg_eq p (hU_sub hp), harg, hHv_eq]; ring
    let U_Hv : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < Q₀ (z + v) ∧ 0 < Q₀ z}
    have hQ₀_cont : Continuous Q₀ := hQ₀_cd6.continuous
    have hU_Hv : IsOpen U_Hv :=
      (isOpen_lt continuous_const (hQ₀_cont.comp (continuous_id.add continuous_const))).inter
        (isOpen_lt continuous_const hQ₀_cont)
    have hu_mem : u ∈ U_Hv := by
      have harg : (Real.sqrt R)⁻¹ • (q + h_r - p_c) = u + v := by ext <;> simp [u, v] <;> ring
      exact ⟨by rw [← harg, ← hQ_scale (q + h_r)]
                exact div_pos (by linarith [(hU_big_ann (q + h_r) (hU_shift_sub q hq)).1]) hR_pos,
        by rw [show Q₀ u = ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2 from (hQ₀_eq u).symm]; linarith⟩
    have hHv_cd : ContDiffOn ℝ 2 H_v U_Hv := fun z hz ↦ by
      rw [show H_v = fun w ↦ h_unit (w + v) - h_unit w from funext hHv_eq]
      have hQ₀_cd2 : ContDiff ℝ 2 Q₀ := hQ₀_cd6.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 6)
      exact ((((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hz.1.ne')).comp (z + v)
        hQ₀_cd2.contDiffAt).comp z (contDiffAt_id.add contDiffAt_const)).sub
        ((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hz.2.ne')).comp z
          hQ₀_cd2.contDiffAt)).contDiffWithinAt
    have hev_gh : g_h =ᶠ[𝓝 q] fun p ↦ -(t / (2 * π)) * H_v ((Real.sqrt R)⁻¹ • (p - p_c)) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hq) hg_h_eq
    have haff_2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Real.sqrt R)⁻¹ • (p - p_c)) q := by fun_prop
    have hcomp_Hv : ContDiffAt ℝ 2 (fun p ↦ H_v ((Real.sqrt R)⁻¹ • (p - p_c))) q :=
      show ContDiffAt ℝ 2 (H_v ∘ fun p ↦ (Real.sqrt R)⁻¹ • (p - p_c)) q from
        (hHv_cd.contDiffAt (hU_Hv.mem_nhds hu_mem)).comp q haff_2
    have h_ifd_gh : iteratedFDeriv ℝ 2 g_h q =
        (-(t / (2 * π)) * R⁻¹) • iteratedFDeriv ℝ 2 H_v u := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev_gh 2).eq_of_nhds,
        show (fun p ↦ -(t / (2 * π)) * H_v ((Real.sqrt R)⁻¹ • (p - p_c))) =
          (-(t / (2 * π))) • (fun p ↦ H_v ((Real.sqrt R)⁻¹ • (p - p_c))) from rfl,
        iteratedFDeriv_const_smul_apply hcomp_Hv,
        iteratedFDeriv_comp_sub_smul_of_contDiffAt 2 q (hHv_cd.contDiffAt (hU_Hv.mem_nhds hu_mem)),
        smul_smul, inv_pow, Real.sq_sqrt hR_pos.le]
    have hg_h_cd2 : ContDiffOn ℝ 2 g_h U := hg_h_cd.of_le (by norm_num)
    have hxx : iteratedDeriv 2 (fun s ↦ g_h (s, q.2)) q.1 =
        (-(t / (2 * π)) * R⁻¹) * iteratedDeriv 2 (fun s ↦ H_v (s, u.2)) u.1 := by
      have h1 := congrArg (fun M ↦ M (fun _ : Fin 2 ↦ ((1 : ℝ), (0 : ℝ)))) h_ifd_gh
      simp only [smul_apply, smul_eq_mul] at h1
      rw [iteratedDeriv_slice_fst_eq hU_open hg_h_cd2 (j := 2) le_rfl hq,
        iteratedDeriv_slice_fst_eq hU_Hv hHv_cd (j := 2) le_rfl (x := u.1) (y := u.2) hu_mem]
      exact h1
    have hyy : iteratedDeriv 2 (fun s ↦ g_h (q.1, s)) q.2 =
        (-(t / (2 * π)) * R⁻¹) * iteratedDeriv 2 (fun s ↦ H_v (u.1, s)) u.2 := by
      have h1 := congrArg (fun M ↦ M (fun _ : Fin 2 ↦ ((0 : ℝ), (1 : ℝ)))) h_ifd_gh
      simp only [smul_apply, smul_eq_mul] at h1
      rw [iteratedDeriv_slice_snd_eq hU_open hg_h_cd2 (j := 2) le_rfl hq,
        iteratedDeriv_slice_snd_eq hU_Hv hHv_cd (j := 2) le_rfl (x := u.1) (y := u.2) hu_mem]
      exact h1
    have hxy : deriv (fun s ↦ deriv (fun z ↦ g_h (z, s)) q.1) q.2 =
        (-(t / (2 * π)) * R⁻¹) * deriv (fun s ↦ deriv (fun z ↦ H_v (z, s)) u.1) u.2 := by
      have h1 := congrArg (fun M ↦ M ![((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))]) h_ifd_gh
      simp only [iteratedFDeriv_two_apply, smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      rw [hessian_mixed_eq hU_open hg_h_cd2 hq, hessian_mixed_eq hU_Hv hHv_cd hu_mem, h1]
    rw [hxx, hyy, hxy,
      show ((-(t / (2 * π)) * R⁻¹) * iteratedDeriv 2 (fun s ↦ H_v (s, u.2)) u.1) *
            ((-(t / (2 * π)) * R⁻¹) * iteratedDeriv 2 (fun s ↦ H_v (u.1, s)) u.2) -
          ((-(t / (2 * π)) * R⁻¹) * deriv (fun s ↦ deriv (fun z ↦ H_v (z, s)) u.1) u.2) ^ 2 =
        (-(t / (2 * π)) * R⁻¹) ^ 2 * (iteratedDeriv 2 (fun s ↦ H_v (s, u.2)) u.1 *
          iteratedDeriv 2 (fun s ↦ H_v (u.1, s)) u.2 -
          (deriv (fun s ↦ deriv (fun z ↦ H_v (z, s)) u.1) u.2) ^ 2) by ring,
      abs_mul, abs_pow, sq_abs]
    have hv_norm : ‖v‖ ^ 2 = ‖h_r‖ ^ 2 / R := by
      rw [show v = (Real.sqrt R)⁻¹ • h_r from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqrtR_pos), mul_pow, inv_pow, Real.sq_sqrt hR_pos.le]; ring
    have hh_norm_eq : ‖h_r‖ = max |(h.1 : ℝ)| |(h.2 : ℝ)| := by
      simp [h_r, Prod.norm_def, Real.norm_eq_abs]
    have hscale_eq : (-(t / (2 * π)) * R⁻¹) ^ 2 * ((Δ ^ 2 * κ / 288) * ‖v‖ ^ 2) =
        (Δ ^ 2 * κ / (1152 * π ^ 2)) * lam_h ^ 2 := by
      rw [hv_norm]; dsimp [lam_h]
      rw [mul_pow, neg_sq, div_pow, div_pow, mul_pow, mul_pow, inv_pow, sq_abs,
        mul_pow R (Real.sqrt R) 2, Real.sq_sqrt hR_pos.le, ← hh_norm_eq]
      field_simp [hR_pos.ne', Real.pi_ne_zero]; ring
    rw [← hscale_eq]
    exact mul_le_mul_of_nonneg_left (hΔ_def ▸ hdet_u) (by positivity)
  have hsum_eq :
      ∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, F (p + h) * star (F p) =
        ∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
          (w_h (m, n) : ℂ) * cexp (2 * π * I * (g_h (m, n) : ℂ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [F, w_h, g_h, h_r, Prod.fst_add, Prod.snd_add, Int.cast_add]
    have hstar : star ((w (m, n) : ℂ) * cexp (2 * π * I * (g (m, n) : ℂ))) =
        (w (m, n) : ℂ) * cexp (-(2 * π * I * (g (m, n) : ℂ))) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 1; simp [map_ofNat, mul_comm]
    rw [hstar, show ((w ((m : ℝ) + h.1, (n : ℝ) + h.2) : ℂ) *
          cexp (2 * π * I * (g ((m : ℝ) + h.1, (n : ℝ) + h.2) : ℂ))) *
        ((w (m, n) : ℂ) * cexp (-(2 * π * I * (g (m, n) : ℂ)))) =
        ((w ((m : ℝ) + h.1, (n : ℝ) + h.2) * w (m, n) : ℝ) : ℂ) *
          (cexp (2 * π * I * (g ((m : ℝ) + h.1, (n : ℝ) + h.2) : ℂ)) *
            cexp (-(2 * π * I * (g (m, n) : ℂ)))) by push_cast; ring, ← Complex.exp_add]
    simp only [Prod.mk_add_mk]
    congr 1; congr 1; push_cast; ring
  rw [hsum_eq]
  exact hvdC a c_y r (Real.sqrt R) lam_h (8 * B_w ^ 2) hr_ge1 hr_cbox (by positivity) hh_lam
    (by positivity) w_h g_h U hU_open ((convex_Ioo _ _).prod (convex_Ioo _ _))
    (fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩)
    hw_h_cd (fun x y hxy ↦ by simp [w_h, hw_supp x y hxy]) hw_h_bd hg_h_cd
    (fun p hp ↦ by simpa using hg_h_bd 2 le_rfl (by omega) p hp)
    hg_h_det (fun k hk3 hk5 p hp ↦ hg_h_bd k (by omega) hk5 p hp)
    A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂

end PaperLib.ExponentialSum
