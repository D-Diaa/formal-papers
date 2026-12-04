module

public import PaperLib.Analysis.PainleveI.Defs
public import PaperLib.Analysis.PainleveI.FormalTruncation

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex Formal Asymptotic Truncations and Boutroux Coordinates for Painlevé I

This module develops the complex-analytic counterpart of `FormalTruncation`
on `Complex.slitPlane` and on the conjugation-symmetric shifted wedge domain
$D_R = \{t \in \mathbb{C} : \mathrm{Re}\, t + |\mathrm{Im}\, t| / 3 \ge R\}$:

1. **Holomorphic Painlevé I predicate (`IsComplexPainleveIOn`)** and restriction of real-valued
   holomorphic solutions to `ODE.IsPainleveIOn`.
2. **Complex formal asymptotic truncations (`complexBranchTerm`, `complexFormalSum`,
   `complexFormalResidual`)**: exact residual cancellation on `Complex.slitPlane` by analytic
   continuation from `ODE.painleveIFormalResidual_eq`, together with uniform inverse-norm bounds.
3. **Complex Boutroux coordinate map (`boutrouxDomain`, `boutrouxOpenDomain`, `complexBoutrouxVar`,
   `complexBoutrouxInv`)**: shifted-ray invariance on $D_R$, uniform coefficient bounds, and exact
   holomorphic pullback from $w''(s) + w(s) = G_M(s, w(s))$ to $y''(z) = 6 y(z)^2 - z$.

## References

* P. Boutroux, *Recherches sur les transcendantes de M. Painlevé et l'étude asymptotique des
  équations différentielles du second ordre*, *Ann. Sci. Éc. Norm. Supér.* (3) **30** (1913),
  255–375, DOI: 10.24033/asens.661.
* N. Joshi and A. V. Kitaev, *On Boutroux's tritronquée solutions of the first Painlevé equation*,
  *Stud. Appl. Math.* **107** (2001), no. 3, 253–291, DOI: 10.1111/1467-9590.00187 (MR1854431).
-/

public section

namespace PaperLib.Analysis.PainleveI

open Complex Filter Set
open scoped Topology

/-! ### 1. Basic Complex Power Helpers and Holomorphic Painlevé I Predicate -/

lemma norm_cpow_ofReal {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
  rw [Complex.norm_cpow_of_ne_zero hz]
  simp

lemma cpow_ofReal_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) (r : ℝ) :
    (starRingEnd ℂ z) ^ (r : ℂ) = starRingEnd ℂ (z ^ (r : ℂ)) := by
  have h := Complex.cpow_conj z (r : ℂ) (Complex.slitPlane_arg_ne_pi hz)
  have h' := congrArg (starRingEnd ℂ) h
  simpa [Complex.conj_ofReal] using h'.symm

lemma arg_cpow_ofReal {z : ℂ} (hz : z ≠ 0) {r : ℝ}
    (hlo : -Real.pi < r * z.arg) (hhi : r * z.arg ≤ Real.pi) :
    (z ^ (r : ℂ)).arg = r * z.arg := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.arg_exp]
  have him : (Complex.log z * (r : ℂ)).im = r * z.arg := by
    simp [Complex.log_im, mul_comm]
  rw [him]
  exact toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨hlo, by linarith⟩

lemma conj_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    starRingEnd ℂ z ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union] at hz ⊢
  rcases hz with hre | him
  · left; simpa using hre
  · right; simpa using him

lemma pos_mul_mem_slitPlane {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (c : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union] at hz ⊢
  rcases hz with hre | him
  · left; change 0 < ((c : ℂ) * z).re; rw [Complex.re_ofReal_mul]; exact mul_pos hc hre
  · right; change ((c : ℂ) * z).im ≠ 0; rw [Complex.im_ofReal_mul]; exact mul_ne_zero hc.ne' him

/-- Holomorphic Painlevé I ODE predicate on a subset $U \subseteq \mathbb{C}$ (intended for open
$U$): $y$ is complex-differentiable on $U$ and satisfies $y''(z) = 6 y(z)^2 - z$ for all
$z \in U$. Openness of $U$ is not bundled here and is passed separately where needed. -/
def IsComplexPainleveIOn (y : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ y U ∧ ∀ z ∈ U, deriv (deriv y) z = 6 * y z ^ 2 - z

lemma isComplexPainleveIOn_iff {y : ℂ → ℂ} {U : Set ℂ} :
    IsComplexPainleveIOn y U ↔
      DifferentiableOn ℂ y U ∧ ∀ z ∈ U, deriv (deriv y) z = 6 * y z ^ 2 - z := by
  rfl

lemma IsComplexPainleveIOn.differentiableOn {y : ℂ → ℂ} {U : Set ℂ}
    (hy : IsComplexPainleveIOn y U) : DifferentiableOn ℂ y U :=
  hy.1

lemma IsComplexPainleveIOn.deriv_deriv_eq {y : ℂ → ℂ} {U : Set ℂ}
    (hy : IsComplexPainleveIOn y U) {z : ℂ} (hz : z ∈ U) :
    deriv (deriv y) z = 6 * y z ^ 2 - z :=
  hy.2 z hz

lemma isComplexPainleveIOn_mono {y : ℂ → ℂ} {U V : Set ℂ} (hy : IsComplexPainleveIOn y U)
    (hVU : V ⊆ U) : IsComplexPainleveIOn y V :=
  ⟨hy.1.mono hVU, fun z hz ↦ hy.2 z (hVU hz)⟩

@[simp] lemma isComplexPainleveIOn_empty (y : ℂ → ℂ) : IsComplexPainleveIOn y ∅ :=
  ⟨differentiableOn_empty, fun _ h ↦ h.elim⟩

/-- Restriction of a holomorphic Painlevé I solution taking real values on $(x_0, \infty)$ to a
classical real Painlevé I solution (`ODE.IsPainleveIOn`). -/
theorem isPainleveIOn_re_of_isComplexPainleveIOn {y : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hy : IsComplexPainleveIOn y U) {x₀ : ℝ}
    (hsub : ∀ x : ℝ, x₀ < x → (x : ℂ) ∈ U)
    (hreal : ∀ x : ℝ, x₀ < x → (y (x : ℂ)).im = 0) :
    ODE.IsPainleveIOn (fun x : ℝ ↦ (y (x : ℂ)).re) (Set.Ioi x₀) := by
  have hdiff1 : DifferentiableOn ℂ (deriv y) U := hy.1.deriv hU
  have hre_eq : ∀ x : ℝ, x₀ < x → y (x : ℂ) = ((y (x : ℂ)).re : ℂ) := fun x hx ↦
    Complex.ext rfl (by simp [hreal x hx])
  have hhas1 : ∀ x : ℝ, x₀ < x →
      HasDerivAt (fun t : ℝ ↦ (y (t : ℂ)).re) (deriv y (x : ℂ)).re x := by
    intro x hx
    have hcd : HasDerivAt y (deriv y (x : ℂ)) (x : ℂ) :=
      (hy.1.differentiableAt (hU.mem_nhds (hsub x hx))).hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcd.comp_ofReal
  have hhas2 : ∀ x : ℝ, x₀ < x →
      HasDerivAt (deriv (fun t : ℝ ↦ (y (t : ℂ)).re)) (deriv (deriv y) (x : ℂ)).re x := by
    intro x hx
    have hev : deriv (fun t : ℝ ↦ (y (t : ℂ)).re) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (deriv y (t : ℂ)).re := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact (hhas1 t ht).deriv
    have hcd2 : HasDerivAt (deriv y) (deriv (deriv y) (x : ℂ)) (x : ℂ) :=
      (hdiff1.differentiableAt (hU.mem_nhds (hsub x hx))).hasDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcd2.comp_ofReal).congr_of_eventuallyEq hev
  have hcont2 : ContinuousOn (fun x : ℝ ↦ (deriv (deriv y) (x : ℂ)).re) (Set.Ioi x₀) := by
    have hcont_y : ContinuousOn (fun x : ℝ ↦ y (x : ℂ)) (Set.Ioi x₀) :=
      hy.1.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx ↦ hsub x hx)
    have hre_cont : ContinuousOn (fun x : ℝ ↦ (y (x : ℂ)).re) (Set.Ioi x₀) :=
      Complex.continuous_re.comp_continuousOn hcont_y
    refine (((continuousOn_const (c := (6 : ℝ))).mul (hre_cont.pow 2)).sub
      continuousOn_id).congr ?_
    intro x hx
    dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    rw [hy.2 (x : ℂ) (hsub x hx), hre_eq x hx]
    simp [pow_two]
  have hcd_re : ContDiffOn ℝ 2 (fun x : ℝ ↦ (y (x : ℂ)).re) (Set.Ioi x₀) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (hhas1 x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (hhas2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hcont2.congr fun x hx ↦ (hhas2 x hx).deriv
  rw [ODE.isPainleveIOn_iff]
  refine ⟨isOpen_Ioi, hcd_re, fun x hx ↦ ?_⟩
  rw [(hhas2 x hx).deriv, hy.2 (x : ℂ) (hsub x hx), hre_eq x hx]
  simp [pow_two]

/-! ### 2. Complex Formal Asymptotic Truncations on `Complex.slitPlane` -/

section ComplexFormal

/-- Real-to-complex branch coefficient $c_k^\sigma$. -/
noncomputable def complexBranchCoeff (σ : ℝ) (k : ℕ) : ℂ :=
  (-(2 / Real.sqrt 6) *
    (σ ^ (k + 1) * (ODE.painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k) : ℝ)

/-- Complex $k$-th formal Painlevé I asymptotic term on `Complex.slitPlane`. -/
noncomputable def complexBranchTerm (σ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  complexBranchCoeff σ k * z ^ ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ)

/-- Complex order-$N$ formal Painlevé I asymptotic partial sum $Y_N^\sigma(z)$. -/
noncomputable def complexFormalSum (σ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), complexBranchTerm σ k z

lemma complexBranchCoeff_def (σ : ℝ) (k : ℕ) :
    complexBranchCoeff σ k =
      ((-(2 / Real.sqrt 6) *
        (σ ^ (k + 1) * (ODE.painleveIAlpha k : ℝ) * (25 / (8 * Real.sqrt 6)) ^ k) : ℝ) : ℂ) := by
  rfl

lemma complexBranchTerm_def (σ : ℝ) (k : ℕ) (z : ℂ) :
    complexBranchTerm σ k z =
      complexBranchCoeff σ k * z ^ ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  rfl

lemma complexFormalSum_def (σ : ℝ) (N : ℕ) (z : ℂ) :
    complexFormalSum σ N z = ∑ k ∈ Finset.range (N + 1), complexBranchTerm σ k z := by
  rfl

/-- Complex formal Painlevé I residual $R_N^\sigma(z) = (Y_N^\sigma)''(z) -
(6 (Y_N^\sigma(z))^2 - z)$. -/
noncomputable def complexFormalResidual (σ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  deriv (deriv (complexFormalSum σ N)) z - (6 * complexFormalSum σ N z ^ 2 - z)

lemma complexBranchTerm_ofReal (σ : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    complexBranchTerm σ k (x : ℂ) = (ODE.painleveIBranchTerm σ k x : ℂ) := by
  simp only [complexBranchTerm, complexBranchCoeff, ODE.painleveIBranchTerm_def]
  rw [← Complex.ofReal_cpow hx.le]
  push_cast
  ring

lemma complexFormalSum_ofReal (σ : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    complexFormalSum σ N (x : ℂ) = (ODE.painleveIFormalSum σ N x : ℂ) := by
  simp only [complexFormalSum, ODE.painleveIFormalSum_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ ↦ complexBranchTerm_ofReal σ k hx

lemma complexBranchTerm_conj (σ : ℝ) (k : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    complexBranchTerm σ k (starRingEnd ℂ z) = starRingEnd ℂ (complexBranchTerm σ k z) := by
  simp only [complexBranchTerm, complexBranchCoeff, map_mul, Complex.conj_ofReal,
    cpow_ofReal_conj hz]

lemma complexFormalSum_conj (σ : ℝ) (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    complexFormalSum σ N (starRingEnd ℂ z) = starRingEnd ℂ (complexFormalSum σ N z) := by
  simp only [complexFormalSum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ complexBranchTerm_conj σ k hz

lemma complexBranchTerm_zero (σ : ℝ) {z : ℂ} :
    complexBranchTerm σ 0 z = (σ / Real.sqrt 6 : ℝ) * z ^ ((1 / 2 : ℝ) : ℂ) := by
  simp only [complexBranchTerm, complexBranchCoeff, ODE.painleveIAlpha_zero, Nat.cast_zero,
    mul_zero, zero_sub, neg_div, neg_neg, zero_add, pow_one, pow_zero, mul_one]
  push_cast
  ring

lemma hasDerivAt_complexBranchTerm (σ : ℝ) (k : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (complexBranchTerm σ k)
      (complexBranchCoeff σ k * ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ) *
        z ^ ((-((5 * (k : ℝ) + 1) / 2) : ℝ) : ℂ)) z := by
  have hd := ((Complex.hasStrictDerivAt_cpow_const (c := ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ))
    hz).hasDerivAt).const_mul (complexBranchCoeff σ k)
  refine hd.congr_deriv ?_
  have hexp : (((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ) - 1) =
      ((-((5 * (k : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp]; ring

lemma differentiableOn_complexBranchTerm (σ : ℝ) (k : ℕ) :
    DifferentiableOn ℂ (complexBranchTerm σ k) Complex.slitPlane :=
  fun _ hz ↦ (hasDerivAt_complexBranchTerm σ k hz).differentiableAt.differentiableWithinAt

lemma hasDerivAt_deriv_complexBranchTerm (σ : ℝ) (k : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (deriv (complexBranchTerm σ k))
      (complexBranchCoeff σ k * (((25 * (k : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
        z ^ ((-((5 * (k : ℝ) + 3) / 2) : ℝ) : ℂ)) z := by
  have hev : deriv (complexBranchTerm σ k) =ᶠ[𝓝 z] fun w ↦
      complexBranchCoeff σ k * ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ) *
        w ^ ((-((5 * (k : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_complexBranchTerm σ k hw).deriv
  have hd := (((Complex.hasStrictDerivAt_cpow_const (c := ((-((5 * (k : ℝ) + 1) / 2) : ℝ) : ℂ))
    hz).hasDerivAt).const_mul
      (complexBranchCoeff σ k * ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ))).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  have hexp : (((-((5 * (k : ℝ) + 1) / 2) : ℝ) : ℂ) - 1) =
      ((-((5 * (k : ℝ) + 3) / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp]
  push_cast; ring

lemma differentiableOn_complexFormalSum (σ : ℝ) (N : ℕ) :
    DifferentiableOn ℂ (complexFormalSum σ N) Complex.slitPlane := fun _ hz ↦
  (DifferentiableAt.fun_sum fun k _ ↦
    (hasDerivAt_complexBranchTerm σ k hz).differentiableAt).differentiableWithinAt

lemma deriv_complexFormalSum (σ : ℝ) (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (complexFormalSum σ N) z =
      ∑ k ∈ Finset.range (N + 1),
        complexBranchCoeff σ k * ((-((5 * (k : ℝ) - 1) / 2) : ℝ) : ℂ) *
          z ^ ((-((5 * (k : ℝ) + 1) / 2) : ℝ) : ℂ) :=
  (HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_complexBranchTerm σ k hz).deriv

lemma deriv_deriv_complexFormalSum (σ : ℝ) (N : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (deriv (complexFormalSum σ N)) z =
      ∑ k ∈ Finset.range (N + 1),
        complexBranchCoeff σ k * (((25 * (k : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
          z ^ ((-((5 * (k : ℝ) + 3) / 2) : ℝ) : ℂ) := by
  have hev : deriv (complexFormalSum σ N) =ᶠ[𝓝 z] fun w ↦
      ∑ k ∈ Finset.range (N + 1), deriv (complexBranchTerm σ k) w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    rw [deriv_complexFormalSum σ N hw]
    exact Finset.sum_congr rfl fun k _ ↦ (hasDerivAt_complexBranchTerm σ k hw).deriv.symm
  have h : HasDerivAt (fun w ↦ ∑ k ∈ Finset.range (N + 1), deriv (complexBranchTerm σ k) w)
      (∑ k ∈ Finset.range (N + 1),
        complexBranchCoeff σ k * (((25 * (k : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
          z ^ ((-((5 * (k : ℝ) + 3) / 2) : ℝ) : ℂ)) z :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_deriv_complexBranchTerm σ k hz
  exact (h.congr_of_eventuallyEq hev).deriv

lemma differentiableOn_complexFormalResidual (σ : ℝ) (N : ℕ) :
    DifferentiableOn ℂ (complexFormalResidual σ N) Complex.slitPlane := by
  have h1 : DifferentiableOn ℂ (deriv (deriv (complexFormalSum σ N))) Complex.slitPlane :=
    ((differentiableOn_complexFormalSum σ N).deriv Complex.isOpen_slitPlane).deriv
      Complex.isOpen_slitPlane
  exact h1.sub (((differentiableOn_const (6 : ℂ)).mul
    ((differentiableOn_complexFormalSum σ N).pow 2)).sub differentiableOn_id)

private lemma deriv_ofReal_comp_eq {f : ℂ → ℂ} {g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℂ f (x : ℂ)) (hg : DifferentiableAt ℝ g x)
    (hev : (fun t : ℝ ↦ f (t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ ↦ (g t : ℂ)) :
    deriv f (x : ℂ) = ((deriv g x : ℝ) : ℂ) :=
  (hf.hasDerivAt.comp_ofReal.congr_of_eventuallyEq hev.symm).unique hg.hasDerivAt.ofReal_comp

private lemma complexFormalResidual_ofReal (σ : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    complexFormalResidual σ N (x : ℂ) = (ODE.painleveIFormalResidual σ N x : ℂ) := by
  have hxs : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hdiff_real : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (ODE.painleveIFormalSum σ N) t :=
    fun t ht ↦ ((ODE.contDiffOn_painleveIFormalSum σ N).differentiableOn
      (by simp) t ht).differentiableAt (Ioi_mem_nhds ht)
  have hev1 : ∀ t : ℝ, 0 < t →
      deriv (complexFormalSum σ N) (t : ℂ) =
        ((deriv (ODE.painleveIFormalSum σ N) t : ℝ) : ℂ) := by
    intro t ht
    have hts : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht)
    refine deriv_ofReal_comp_eq
      ((differentiableOn_complexFormalSum σ N).differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hts))
      (hdiff_real t ht) ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact complexFormalSum_ofReal σ N hs
  have hc1 : ContDiffOn ℝ 1 (deriv (ODE.painleveIFormalSum σ N)) (Set.Ioi 0) :=
    ((ODE.contDiffOn_painleveIFormalSum σ N).of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hre_deriv2 : deriv (deriv (complexFormalSum σ N)) (x : ℂ) =
      ((deriv (deriv (ODE.painleveIFormalSum σ N)) x : ℝ) : ℂ) := by
    refine deriv_ofReal_comp_eq
      (((differentiableOn_complexFormalSum σ N).deriv Complex.isOpen_slitPlane).differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hxs))
      ((hc1.differentiableOn (by simp) x hx).differentiableAt (Ioi_mem_nhds hx)) ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact hev1 t ht
  rw [complexFormalResidual, hre_deriv2, complexFormalSum_ofReal σ N hx,
    ODE.painleveIFormalResidual_def]
  push_cast; rfl

/-- Exact complex formal Painlevé I residual identity on `Complex.slitPlane` for $N \ge 1$,
deduced from `ODE.painleveIFormalResidual_eq` by analytic continuation along $(0, \infty)$. -/
theorem complexFormalResidual_eq {σ : ℝ} (hσ : σ ^ 2 = 1) {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    complexFormalResidual σ N z =
      complexBranchCoeff σ N * (((25 * (N : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
        z ^ ((-((5 * (N : ℝ) + 3) / 2) : ℝ) : ℂ) -
      6 * ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p ↦ N + 1 ≤ p.1 + p.2),
          complexBranchTerm σ p.1 z * complexBranchTerm σ p.2 z := by
  let rhs : ℂ → ℂ := fun w ↦
    complexBranchCoeff σ N * (((25 * (N : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
      w ^ ((-((5 * (N : ℝ) + 3) / 2) : ℝ) : ℂ) -
    6 * ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p ↦ N + 1 ≤ p.1 + p.2),
        complexBranchTerm σ p.1 w * complexBranchTerm σ p.2 w
  have hrhs_diff : DifferentiableOn ℂ rhs Complex.slitPlane := by
    intro w hw
    have h1 : DifferentiableAt ℂ
        (fun u ↦ complexBranchCoeff σ N * (((25 * (N : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
          u ^ ((-((5 * (N : ℝ) + 3) / 2) : ℝ) : ℂ)) w :=
      ((Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.differentiableAt).const_mul _
    have h2 : DifferentiableAt ℂ
        (fun u ↦ 6 * ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p ↦ N + 1 ≤ p.1 + p.2),
            complexBranchTerm σ p.1 u * complexBranchTerm σ p.2 u) w :=
      (DifferentiableAt.fun_sum fun p _ ↦
        ((hasDerivAt_complexBranchTerm σ p.1 hw).differentiableAt).mul
          ((hasDerivAt_complexBranchTerm σ p.2 hw).differentiableAt)).const_mul _
    exact (h1.sub h2).differentiableWithinAt
  have hana1 : AnalyticOnNhd ℂ (complexFormalResidual σ N) Complex.slitPlane :=
    (differentiableOn_complexFormalResidual σ N).analyticOnNhd Complex.isOpen_slitPlane
  have hana2 : AnalyticOnNhd ℂ rhs Complex.slitPlane :=
    hrhs_diff.analyticOnNhd Complex.isOpen_slitPlane
  have hpre : IsPreconnected Complex.slitPlane :=
    (Complex.starConvex_one_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), complexFormalResidual σ N w = rhs w := by
    let seq : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
    have htend : Tendsto (fun n : ℕ ↦ (seq n : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto seq atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
      · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_one, seq]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine htend.frequently (Frequently.of_forall fun n ↦ ?_)
    have hx : 0 < seq n := by dsimp [seq]; positivity
    have hxs : (seq n : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
    rw [complexFormalResidual_ofReal σ N hx, ODE.painleveIFormalResidual_eq hσ hN hx]
    have hd2_real : ((deriv (deriv (ODE.painleveIBranchTerm σ N)) (seq n) : ℝ) : ℂ) =
        complexBranchCoeff σ N * (((25 * (N : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
          (seq n : ℂ) ^ ((-((5 * (N : ℝ) + 3) / 2) : ℝ) : ℂ) := by
      have hterm_eq : ODE.painleveIBranchTerm σ N = fun t : ℝ ↦
          (-(2 / Real.sqrt 6) * (σ ^ (N + 1) * (ODE.painleveIAlpha N : ℝ) *
            (25 / (8 * Real.sqrt 6)) ^ N)) * t ^ (-((5 * (N : ℝ) - 1) / 2)) := by
        ext t; rw [ODE.painleveIBranchTerm_def]; ring
      have hd1_all : ∀ t : ℝ, 0 < t →
          deriv (complexBranchTerm σ N) (t : ℂ) =
            ((deriv (ODE.painleveIBranchTerm σ N) t : ℝ) : ℂ) := by
        intro t ht
        have hts : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht)
        refine deriv_ofReal_comp_eq (hasDerivAt_complexBranchTerm σ N hts).differentiableAt ?_ ?_
        · rw [hterm_eq]
          exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).differentiableAt.const_mul _
        · filter_upwards [Ioi_mem_nhds ht] with s hs
          exact complexBranchTerm_ofReal σ N hs
      have hfd : deriv (ODE.painleveIBranchTerm σ N) =ᶠ[𝓝 (seq n)] fun t : ℝ ↦
          (-(2 / Real.sqrt 6) * (σ ^ (N + 1) * (ODE.painleveIAlpha N : ℝ) *
            (25 / (8 * Real.sqrt 6)) ^ N)) * (-((5 * (N : ℝ) - 1) / 2)) *
            t ^ (-((5 * (N : ℝ) + 1) / 2)) := by
        filter_upwards [Ioi_mem_nhds hx] with t ht
        rw [hterm_eq]
        have hd := ((Real.hasDerivAt_rpow_const (p := -((5 * (N : ℝ) - 1) / 2))
          (Or.inl ht.ne')).const_mul (-(2 / Real.sqrt 6) * (σ ^ (N + 1) *
            (ODE.painleveIAlpha N : ℝ) * (25 / (8 * Real.sqrt 6)) ^ N))).deriv
        rw [hd, show -((5 * (N : ℝ) - 1) / 2) - 1 = -((5 * (N : ℝ) + 1) / 2) by ring]; ring
      have hdiff2 : DifferentiableAt ℝ (deriv (ODE.painleveIBranchTerm σ N)) (seq n) :=
        ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt.const_mul
          _).congr_of_eventuallyEq hfd
      have h2 := deriv_ofReal_comp_eq (hasDerivAt_deriv_complexBranchTerm σ N hxs).differentiableAt
        hdiff2 (by filter_upwards [Ioi_mem_nhds hx] with t ht; exact hd1_all t ht)
      rw [(hasDerivAt_deriv_complexBranchTerm σ N hxs).deriv] at h2
      exact h2.symm
    dsimp only [rhs]
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, hd2_real]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.ofReal_mul, complexBranchTerm_ofReal σ p.1 hx, complexBranchTerm_ofReal σ p.2 hx]
  exact hana1.eqOn_of_preconnected_of_frequently_eq hana2 hpre Complex.one_mem_slitPlane hfreq hz

/-- Uniform residual bound on $\{z \in \text{slitPlane} : 1 \le \|z\|\}$ for $N \ge 1$. -/
theorem exists_norm_complexFormalResidual_le {σ : ℝ} (hσ : σ ^ 2 = 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Complex.slitPlane, 1 ≤ ‖z‖ →
      ‖complexFormalResidual σ N z‖ ≤ C * ‖z‖ ^ (-((5 * (N : ℝ) + 3) / 2)) := by
  let P := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ N + 1 ≤ p.1 + p.2)
  let C : ℝ :=
    ‖complexBranchCoeff σ N‖ * |((25 * (N : ℝ) ^ 2 - 1) / 4)| +
      6 * ∑ p ∈ P, ‖complexBranchCoeff σ p.1‖ * ‖complexBranchCoeff σ p.2‖ + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    have : 0 ≤ ∑ p ∈ P, ‖complexBranchCoeff σ p.1‖ * ‖complexBranchCoeff σ p.2‖ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  refine ⟨C, hC_pos, fun z hz hz1 ↦ ?_⟩
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  rw [complexFormalResidual_eq hσ hN hz]
  have h1 : ‖complexBranchCoeff σ N * (((25 * (N : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
      z ^ ((-((5 * (N : ℝ) + 3) / 2) : ℝ) : ℂ)‖ =
      ‖complexBranchCoeff σ N‖ * |((25 * (N : ℝ) ^ 2 - 1) / 4)| *
        ‖z‖ ^ (-((5 * (N : ℝ) + 3) / 2)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_ofReal hz_ne]
  have h2 : ‖6 * ∑ p ∈ P, complexBranchTerm σ p.1 z * complexBranchTerm σ p.2 z‖ ≤
      (6 * ∑ p ∈ P, ‖complexBranchCoeff σ p.1‖ * ‖complexBranchCoeff σ p.2‖) *
        ‖z‖ ^ (-((5 * (N : ℝ) + 3) / 2)) := by
    rw [norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_))
      (by norm_num)
    have hpN : N + 1 ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
    rw [norm_mul, complexBranchTerm, complexBranchTerm, norm_mul, norm_mul,
      norm_cpow_ofReal hz_ne, norm_cpow_ofReal hz_ne]
    have hmul : ‖z‖ ^ (-((5 * (p.1 : ℝ) - 1) / 2)) * ‖z‖ ^ (-((5 * (p.2 : ℝ) - 1) / 2)) =
        ‖z‖ ^ (-((5 * ((p.1 + p.2 : ℕ) : ℝ) - 2) / 2)) := by
      rw [← Real.rpow_add hz_pos]; congr 1; push_cast; ring
    have hexp : -((5 * ((p.1 + p.2 : ℕ) : ℝ) - 2) / 2) ≤ -((5 * (N : ℝ) + 3) / 2) := by
      have : (N : ℝ) + 1 ≤ ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast hpN
      linarith
    calc ‖complexBranchCoeff σ p.1‖ * ‖z‖ ^ (-((5 * (p.1 : ℝ) - 1) / 2)) *
          (‖complexBranchCoeff σ p.2‖ * ‖z‖ ^ (-((5 * (p.2 : ℝ) - 1) / 2)))
      _ = ‖complexBranchCoeff σ p.1‖ * ‖complexBranchCoeff σ p.2‖ *
            ‖z‖ ^ (-((5 * ((p.1 + p.2 : ℕ) : ℝ) - 2) / 2)) := by rw [← hmul]; ring
      _ ≤ ‖complexBranchCoeff σ p.1‖ * ‖complexBranchCoeff σ p.2‖ *
            ‖z‖ ^ (-((5 * (N : ℝ) + 3) / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz1 hexp) (by positivity)
  have h3 : ‖complexBranchCoeff σ N * (((25 * (N : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
        z ^ ((-((5 * (N : ℝ) + 3) / 2) : ℝ) : ℂ) -
        6 * ∑ p ∈ P, complexBranchTerm σ p.1 z * complexBranchTerm σ p.2 z‖ ≤
      (‖complexBranchCoeff σ N‖ * |((25 * (N : ℝ) ^ 2 - 1) / 4)| +
        6 * ∑ p ∈ P, ‖complexBranchCoeff σ p.1‖ * ‖complexBranchCoeff σ p.2‖) *
        ‖z‖ ^ (-((5 * (N : ℝ) + 3) / 2)) := by
    calc _ ≤ ‖complexBranchCoeff σ N * (((25 * (N : ℝ) ^ 2 - 1) / 4 : ℝ) : ℂ) *
            z ^ ((-((5 * (N : ℝ) + 3) / 2) : ℝ) : ℂ)‖ +
            ‖6 * ∑ p ∈ P, complexBranchTerm σ p.1 z * complexBranchTerm σ p.2 z‖ :=
          norm_sub_le _ _
      _ ≤ _ := by rw [h1]; linarith
  have hrp_nonneg : 0 ≤ ‖z‖ ^ (-((5 * (N : ℝ) + 3) / 2)) := Real.rpow_nonneg hz_pos.le _
  dsimp [C]; linarith

/-- Uniform tail bound on `complexFormalSum σ M z - complexBranchTerm σ 0 z` for `1 ≤ ‖z‖`. -/
theorem exists_norm_complexFormalTail_le (σ : ℝ) (M : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ Complex.slitPlane, 1 ≤ ‖z‖ →
      ‖complexFormalSum σ M z - complexBranchTerm σ 0 z‖ ≤ D * ‖z‖ ^ (-2 : ℝ) := by
  let D : ℝ := ∑ k ∈ Finset.Icc 1 M, ‖complexBranchCoeff σ k‖
  refine ⟨D, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z hz hz1 ↦ ?_⟩
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hdiff : complexFormalSum σ M z - complexBranchTerm σ 0 z =
      ∑ k ∈ Finset.Icc 1 M, complexBranchTerm σ k z := by
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [complexFormalSum, hsplit, Finset.sum_insert (by simp)]
    ring
  rw [hdiff, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  rw [complexBranchTerm, norm_mul, norm_cpow_ofReal hz_ne]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith))
    (norm_nonneg _)

end ComplexFormal

/-! ### 3. Conjugation-Symmetric Complex Boutroux Domain and Coordinate Map -/

section ComplexBoutroux

/-- Closed conjugation-symmetric shifted wedge domain
$D_R = \{t \in \mathbb{C} : \mathrm{Re}\, t + |\mathrm{Im}\, t| / 3 \ge R\}$ (with slope $1/3$
matching the shifted-ray invariance `add_ray_mem_boutrouxDomain`). -/
def boutrouxDomain (R : ℝ) : Set ℂ :=
  {t : ℂ | R ≤ t.re + |t.im| / 3}

/-- Open interior $D_R^\circ = \{t \in \mathbb{C} : \mathrm{Re}\, t +
|\mathrm{Im}\, t| / 3 > R\}$ of `boutrouxDomain R`. -/
def boutrouxOpenDomain (R : ℝ) : Set ℂ :=
  {t : ℂ | R < t.re + |t.im| / 3}

lemma mem_boutrouxDomain_iff {R : ℝ} {t : ℂ} :
    t ∈ boutrouxDomain R ↔ R ≤ t.re + |t.im| / 3 := Iff.rfl

lemma mem_boutrouxOpenDomain_iff {R : ℝ} {t : ℂ} :
    t ∈ boutrouxOpenDomain R ↔ R < t.re + |t.im| / 3 := Iff.rfl

lemma boutrouxDomain_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    boutrouxDomain R₂ ⊆ boutrouxDomain R₁ := fun _ ht ↦ le_trans h ht

lemma boutrouxOpenDomain_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    boutrouxOpenDomain R₂ ⊆ boutrouxOpenDomain R₁ := fun _ ht ↦ lt_of_le_of_lt h ht

lemma isOpen_boutrouxOpenDomain (R : ℝ) : IsOpen (boutrouxOpenDomain R) :=
  isOpen_lt continuous_const
    (Complex.continuous_re.add ((continuous_abs.comp Complex.continuous_im).div_const 3))

lemma isClosed_boutrouxDomain (R : ℝ) : IsClosed (boutrouxDomain R) :=
  isClosed_le continuous_const
    (Complex.continuous_re.add ((continuous_abs.comp Complex.continuous_im).div_const 3))

lemma boutrouxOpenDomain_subset_boutrouxDomain (R : ℝ) :
    boutrouxOpenDomain R ⊆ boutrouxDomain R := fun _ ht ↦ le_of_lt (show R < _ from ht)

lemma boutrouxDomain_subset_slitPlane {R : ℝ} (hR : 0 < R) :
    boutrouxDomain R ⊆ Complex.slitPlane := by
  intro t ht
  rw [Complex.slitPlane_eq_union]
  by_cases him : t.im = 0
  · left
    have : R ≤ t.re + |t.im| / 3 := ht
    rw [him, abs_zero, zero_div, add_zero] at this
    exact lt_of_lt_of_le hR this
  · right; exact him

lemma half_le_norm_of_mem_boutrouxDomain {R : ℝ} {t : ℂ} (ht : t ∈ boutrouxDomain R) :
    R / 2 ≤ ‖t‖ := by
  have hre : t.re ≤ ‖t‖ := (le_abs_self t.re).trans (Complex.abs_re_le_norm t)
  have him : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
  have : R ≤ t.re + |t.im| / 3 := ht
  have hnn : 0 ≤ ‖t‖ := norm_nonneg t
  linarith

lemma conj_mem_boutrouxDomain {R : ℝ} {t : ℂ} (ht : t ∈ boutrouxDomain R) :
    starRingEnd ℂ t ∈ boutrouxDomain R := by
  change R ≤ (starRingEnd ℂ t).re + |(starRingEnd ℂ t).im| / 3
  have hre : (starRingEnd ℂ t).re = t.re := rfl
  have him : |(starRingEnd ℂ t).im| = |t.im| := by simp
  rw [hre, him]; exact ht

lemma conj_mem_boutrouxOpenDomain {R : ℝ} {t : ℂ} (ht : t ∈ boutrouxOpenDomain R) :
    starRingEnd ℂ t ∈ boutrouxOpenDomain R := by
  change R < (starRingEnd ℂ t).re + |(starRingEnd ℂ t).im| / 3
  have hre : (starRingEnd ℂ t).re = t.re := rfl
  have him : |(starRingEnd ℂ t).im| = |t.im| := by simp
  rw [hre, him]; exact ht

lemma isPreconnected_boutrouxOpenDomain (R : ℝ) : IsPreconnected (boutrouxOpenDomain R) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hsub hdisj
  by_contra hne
  rw [not_or] at hne
  obtain ⟨a, ha_dom, ha_nu⟩ := Set.not_subset.mp hne.1
  obtain ⟨b, hb_dom, hb_nv⟩ := Set.not_subset.mp hne.2
  have ha_v : a ∈ v := (hsub ha_dom).resolve_left ha_nu
  have hb_u : b ∈ u := (hsub hb_dom).resolve_right hb_nv
  have hseg_h : ∀ (w : ℂ) (M : ℝ), w ∈ boutrouxOpenDomain R → w.re ≤ M →
      ∀ s ∈ Icc (0 : ℝ) 1, (w + ((s * (M - w.re) : ℝ) : ℂ)) ∈ boutrouxOpenDomain R := by
    intro w M hw hle s hs
    change R < (w + ((s * (M - w.re) : ℝ) : ℂ)).re + |(w + ((s * (M - w.re) : ℝ) : ℂ)).im| / 3
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    have : 0 ≤ s * (M - w.re) := mul_nonneg hs.1 (sub_nonneg.mpr hle)
    have : R < w.re + |w.im| / 3 := hw
    linarith
  let M : ℝ := max (max a.re b.re) (R + 1)
  have hMR : R < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have haM : a.re ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hbM : b.re ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hpath1 : IsConnected ((fun s : ℝ ↦ b + ((s * (M - b.re) : ℝ) : ℂ)) '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).image _ (by fun_prop)
  have hpath2 : IsConnected ((fun s : ℝ ↦ (M : ℂ) + (((1 - s) * b.im + s * a.im : ℝ) : ℂ) * I) ''
      Icc 0 1) :=
    (isConnected_Icc zero_le_one).image _ (by fun_prop)
  have hpath3 : IsConnected ((fun s : ℝ ↦ a + ((s * (M - a.re) : ℝ) : ℂ)) '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).image _ (by fun_prop)
  have hp1_sub :
      (fun s : ℝ ↦ b + ((s * (M - b.re) : ℝ) : ℂ)) '' Icc 0 1 ⊆ boutrouxOpenDomain R := by
    rintro _ ⟨s, hs, rfl⟩; exact hseg_h b M hb_dom hbM s hs
  have hp2_sub : (fun s : ℝ ↦ (M : ℂ) + (((1 - s) * b.im + s * a.im : ℝ) : ℂ) * I) '' Icc 0 1 ⊆
      boutrouxOpenDomain R := by
    rintro _ ⟨s, _, rfl⟩
    change R < _
    have hre : ((M : ℂ) + (((1 - s) * b.im + s * a.im : ℝ) : ℂ) * I).re = M := by simp
    rw [hre]
    linarith [abs_nonneg ((M : ℂ) + (((1 - s) * b.im + s * a.im : ℝ) : ℂ) * I).im]
  have hp3_sub :
      (fun s : ℝ ↦ a + ((s * (M - a.re) : ℝ) : ℂ)) '' Icc 0 1 ⊆ boutrouxOpenDomain R := by
    rintro _ ⟨s, hs, rfl⟩; exact hseg_h a M ha_dom haM s hs
  have hdisj_pt : ∀ z ∈ boutrouxOpenDomain R, z ∈ u → z ∈ v → False := fun z hz hzu hzv ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hz, hzu, hzv⟩
  have hdisj' : ∀ S, S ⊆ boutrouxOpenDomain R → IsConnected S → S ⊆ u ∨ S ⊆ v := fun S hS hconn ↦
    isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected u v hu hv
      (hS.trans hsub)
      (Set.subset_empty_iff.mp ((Set.inter_subset_inter_left _ hS).trans hdisj.subset))
  have h1u : (fun s : ℝ ↦ b + ((s * (M - b.re) : ℝ) : ℂ)) '' Icc 0 1 ⊆ u := by
    rcases hdisj' _ hp1_sub hpath1 with h | h
    · exact h
    · exfalso
      exact hb_nv (h ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩)
  have hMb_u : (M : ℂ) + (b.im : ℂ) * I ∈ u := by
    apply h1u
    refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
    apply Complex.ext <;> simp
  have h2u : (fun s : ℝ ↦ (M : ℂ) + (((1 - s) * b.im + s * a.im : ℝ) : ℂ) * I) '' Icc 0 1 ⊆ u := by
    rcases hdisj' _ hp2_sub hpath2 with h | h
    · exact h
    · exfalso
      have hMb_in : (M : ℂ) + (b.im : ℂ) * I ∈
          (fun s : ℝ ↦ (M : ℂ) + (((1 - s) * b.im + s * a.im : ℝ) : ℂ) * I) '' Icc 0 1 :=
        ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
      exact hdisj_pt _ (hp2_sub hMb_in) hMb_u (h hMb_in)
  have hMa_u : (M : ℂ) + (a.im : ℂ) * I ∈ u := by
    apply h2u
    refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
    simp
  have h3u : (fun s : ℝ ↦ a + ((s * (M - a.re) : ℝ) : ℂ)) '' Icc 0 1 ⊆ u := by
    rcases hdisj' _ hp3_sub hpath3 with h | h
    · exact h
    · exfalso
      have hMa_in : (M : ℂ) + (a.im : ℂ) * I ∈
          (fun s : ℝ ↦ a + ((s * (M - a.re) : ℝ) : ℂ)) '' Icc 0 1 :=
        ⟨1, right_mem_Icc.mpr zero_le_one, by apply Complex.ext <;> simp⟩
      exact hdisj_pt _ (hp3_sub hMa_in) hMa_u (h hMa_in)
  exact ha_nu (h3u ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩)

/-- Shifted-ray invariance: for $t \in D_R$, $\tau \ge 0$, and $|s| \le 1$,
$t + (3 + s i)\tau \in D_R$. -/
lemma add_ray_mem_boutrouxDomain {R : ℝ} {t : ℂ} (ht : t ∈ boutrouxDomain R)
    {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) (hs : |s| ≤ 1) :
    t + ((3 : ℂ) + (s : ℂ) * I) * (τ : ℂ) ∈ boutrouxDomain R := by
  change R ≤ _
  have hre : (t + ((3 : ℂ) + (s : ℂ) * I) * (τ : ℂ)).re = t.re + 3 * τ := by simp
  have him : (t + ((3 : ℂ) + (s : ℂ) * I) * (τ : ℂ)).im = t.im + s * τ := by simp
  rw [hre, him]
  have habs : |t.im| - τ ≤ |t.im + s * τ| := by
    have h1 := abs_sub_abs_le_abs_sub t.im (-(s * τ))
    rw [abs_neg, sub_neg_eq_add] at h1
    have h2 : |s * τ| ≤ τ := by
      rw [abs_mul, abs_of_nonneg hτ]; nlinarith
    linarith
  have : R ≤ t.re + |t.im| / 3 := ht
  linarith

lemma norm_ge_quarter_of_mem_boutrouxDomain {R : ℝ} (hR : 0 < R) {t : ℂ}
    (ht : t ∈ boutrouxDomain R) {τ : ℝ} (hτ : 0 ≤ τ) {s : ℝ} (hs : |s| ≤ 1) :
    ‖t‖ / 4 ≤ ‖t + ((3 : ℂ) + (s : ℂ) * I) * (τ : ℂ)‖ := by
  set w := t + ((3 : ℂ) + (s : ℂ) * I) * (τ : ℂ)
  have hw_re : w.re = t.re + 3 * τ := by dsimp [w]; simp
  have hw_im : w.im = t.im + s * τ := by dsimp [w]; simp
  have hht : 0 ≤ t.re + |t.im| / 3 := le_trans hR.le ht
  have hw_sq : ‖w‖ ^ 2 = (t.re + 3 * τ) ^ 2 + (t.im + s * τ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]; ring
  have ht_sq : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h16 : ‖t‖ ^ 2 ≤ 16 * ‖w‖ ^ 2 := by
    rw [hw_sq, ht_sq]
    have hcross : -2 * |t.im| * τ ≤ 2 * t.im * (s * τ) := by
      have h1 : |t.im * (s * τ)| ≤ |t.im| * τ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hτ]
        exact mul_le_mul_of_nonneg_left (by nlinarith [abs_le.mp hs]) (abs_nonneg _)
      linarith [(abs_le.mp h1).1]
    have hre_bound : -(|t.im| / 3) ≤ t.re := by linarith
    have hre_tau : -(2 * |t.im| * τ) ≤ 6 * t.re * τ := by nlinarith
    have hs_tau : 0 ≤ s ^ 2 * τ ^ 2 := by positivity
    have hdisc : 0 ≤ 15 * |t.im| ^ 2 - 64 * |t.im| * τ + 144 * τ ^ 2 := by
      nlinarith [sq_nonneg (3 * |t.im| - 11 * τ), sq_nonneg |t.im|, sq_nonneg τ]
    have htsq_abs : t.im ^ 2 = |t.im| ^ 2 := (sq_abs t.im).symm
    nlinarith [sq_nonneg t.re]
  have h16' : (‖t‖ / 4) ^ 2 ≤ ‖w‖ ^ 2 := by linarith
  nlinarith [norm_nonneg t, norm_nonneg w]

/-- Complex Boutroux coordinate $s(z) = \frac{4}{5} \cdot 24^{1/4} z^{5/4}$ on `slitPlane`. -/
noncomputable def complexBoutrouxVar (z : ℂ) : ℂ :=
  ((4 / 5 * ODE.boutrouxScale : ℝ) : ℂ) * z ^ ((5 / 4 : ℝ) : ℂ)

/-- Inverse complex Boutroux coordinate $z(s) = \left(\frac{5}{4 \cdot 24^{1/4}} s\right)^{4/5}$. -/
noncomputable def complexBoutrouxInv (s : ℂ) : ℂ :=
  (((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s) ^ ((4 / 5 : ℝ) : ℂ)

lemma complexBoutrouxVar_def (z : ℂ) :
    complexBoutrouxVar z = ((4 / 5 * ODE.boutrouxScale : ℝ) : ℂ) * z ^ ((5 / 4 : ℝ) : ℂ) := by
  rfl

lemma complexBoutrouxInv_def (s : ℂ) :
    complexBoutrouxInv s = (((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s) ^ ((4 / 5 : ℝ) : ℂ) := by
  rfl

lemma complexBoutrouxVar_ofReal {x : ℝ} (hx : 0 < x) :
    complexBoutrouxVar (x : ℂ) = (ODE.boutrouxVar x : ℂ) := by
  simp only [complexBoutrouxVar, ODE.boutrouxVar_def]
  rw [← Complex.ofReal_cpow hx.le]; push_cast; rfl

lemma complexBoutrouxInv_ofReal {s : ℝ} (hs : 0 < s) :
    complexBoutrouxInv (s : ℂ) = (ODE.boutrouxInv s : ℂ) := by
  have hpos : 0 ≤ 5 / (4 * ODE.boutrouxScale) * s := by
    have := ODE.boutrouxScale_pos; positivity
  simp only [complexBoutrouxInv, ODE.boutrouxInv_def]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cpow hpos]

lemma complexBoutrouxInv_conj {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    complexBoutrouxInv (starRingEnd ℂ s) = starRingEnd ℂ (complexBoutrouxInv s) := by
  have hc_pos : (0 : ℝ) < 5 / (4 * ODE.boutrouxScale) := by
    have := ODE.boutrouxScale_pos; positivity
  have hms := pos_mul_mem_slitPlane hc_pos hs
  rw [complexBoutrouxInv, complexBoutrouxInv]
  have hmul : ((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * starRingEnd ℂ s =
      starRingEnd ℂ (((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s) := by
    rw [map_mul, Complex.conj_ofReal]
  rw [hmul]
  exact cpow_ofReal_conj hms (4 / 5)

lemma complexBoutrouxInv_mem_slitPlane {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    complexBoutrouxInv s ∈ Complex.slitPlane := by
  have hc_pos : (0 : ℝ) < 5 / (4 * ODE.boutrouxScale) := by
    have := ODE.boutrouxScale_pos; positivity
  set w := ((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s
  have hws : w ∈ Complex.slitPlane := pos_mul_mem_slitPlane hc_pos hs
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hws
  have harg_lt : |w.arg| < Real.pi :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.slitPlane_arg_ne_pi hws)⟩
  have harg_pow : (complexBoutrouxInv s).arg = (4 / 5 : ℝ) * w.arg := by
    rw [complexBoutrouxInv]
    exact arg_cpow_ofReal hw_ne (by linarith [(abs_lt.mp harg_lt).1, Real.pi_pos])
      (by linarith [(abs_lt.mp harg_lt).2, Real.pi_pos])
  have hne : complexBoutrouxInv s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hw_ne)
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  have hpi : (complexBoutrouxInv s).arg = Real.pi := by
    rw [Complex.arg_eq_pi_iff]
    exact ⟨lt_of_le_of_ne hnot.1 (fun hre ↦ hne (Complex.ext hre hnot.2)), hnot.2⟩
  rw [harg_pow] at hpi
  linarith [(abs_lt.mp harg_lt).2, Real.pi_pos]

lemma complexBoutrouxInv_cpow_mul {s : ℂ} (hs : s ∈ Complex.slitPlane) (p : ℝ) :
    (complexBoutrouxInv s) ^ (p : ℂ) =
      (((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s) ^ (((4 / 5 : ℝ) * p : ℝ) : ℂ) := by
  have hc_pos : (0 : ℝ) < 5 / (4 * ODE.boutrouxScale) := by
    have := ODE.boutrouxScale_pos; positivity
  set w := ((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s
  have hws : w ∈ Complex.slitPlane := pos_mul_mem_slitPlane hc_pos hs
  have harg_lt : |w.arg| < Real.pi :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.slitPlane_arg_ne_pi hws)⟩
  have him : (Complex.log w * ((4 / 5 : ℝ) : ℂ)).im = (4 / 5 : ℝ) * w.arg := by
    simp [Complex.log_im, mul_comm]
  have hmul := Complex.cpow_mul (x := w) (y := ((4 / 5 : ℝ) : ℂ)) (z := (p : ℂ))
    (by rw [him]; linarith [(abs_lt.mp harg_lt).1, Real.pi_pos])
    (by rw [him]; linarith [(abs_lt.mp harg_lt).2, Real.pi_pos])
  rw [complexBoutrouxInv, ← hmul]; push_cast; rfl

lemma complexBoutrouxVar_complexBoutrouxInv {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    complexBoutrouxVar (complexBoutrouxInv s) = s := by
  rw [complexBoutrouxVar, complexBoutrouxInv_cpow_mul hs (5 / 4)]
  have h1 : ((4 / 5 : ℝ) * (5 / 4) : ℝ) = 1 := by norm_num
  rw [h1, Complex.ofReal_one, Complex.cpow_one]
  have hne : (ODE.boutrouxScale : ℂ) ≠ 0 := by exact_mod_cast ODE.boutrouxScale_pos.ne'
  push_cast; field_simp

lemma complexBoutrouxInv_complexBoutrouxVar {z : ℂ} (_hz : z ≠ 0)
    (harg : |z.arg| < 4 * Real.pi / 5) :
    complexBoutrouxInv (complexBoutrouxVar z) = z := by
  have hne : (ODE.boutrouxScale : ℂ) ≠ 0 := by exact_mod_cast ODE.boutrouxScale_pos.ne'
  have hcancel : (((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * complexBoutrouxVar z) =
      z ^ ((5 / 4 : ℝ) : ℂ) := by
    rw [complexBoutrouxVar]; push_cast; field_simp
  rw [complexBoutrouxInv, hcancel]
  have him : (Complex.log z * ((5 / 4 : ℝ) : ℂ)).im = (5 / 4 : ℝ) * z.arg := by
    simp [Complex.log_im, mul_comm]
  have hmul := Complex.cpow_mul (x := z) (y := ((5 / 4 : ℝ) : ℂ)) (z := ((4 / 5 : ℝ) : ℂ))
    (by rw [him]; linarith [(abs_lt.mp harg).1])
    (by rw [him]; linarith [(abs_lt.mp harg).2])
  rw [← hmul]
  have h1 : (((5 / 4 : ℝ) : ℂ) * ((4 / 5 : ℝ) : ℂ)) = 1 := by norm_num
  rw [h1, Complex.cpow_one]

lemma hasDerivAt_complexBoutrouxVar {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt complexBoutrouxVar
      ((ODE.boutrouxScale : ℂ) * z ^ ((1 / 4 : ℝ) : ℂ)) z := by
  have h := ((Complex.hasStrictDerivAt_cpow_const (c := ((5 / 4 : ℝ) : ℂ)) hz).hasDerivAt).const_mul
    ((4 / 5 * ODE.boutrouxScale : ℝ) : ℂ)
  refine h.congr_deriv ?_
  have hexp : (((5 / 4 : ℝ) : ℂ) - 1) = ((1 / 4 : ℝ) : ℂ) := by push_cast; norm_num
  rw [hexp]; push_cast; ring

lemma hasDerivAt_complexBoutrouxInv {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    HasDerivAt complexBoutrouxInv
      (1 / ((ODE.boutrouxScale : ℂ) * (complexBoutrouxInv s) ^ ((1 / 4 : ℝ) : ℂ))) s := by
  have hc_pos : (0 : ℝ) < 5 / (4 * ODE.boutrouxScale) := by
    have := ODE.boutrouxScale_pos; positivity
  set c : ℂ := ((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ)
  have hcs : c * s ∈ Complex.slitPlane := pos_mul_mem_slitPlane hc_pos hs
  have h1 : HasDerivAt (fun t ↦ c * t) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  have h2 := (Complex.hasStrictDerivAt_cpow_const (c := ((4 / 5 : ℝ) : ℂ)) hcs).hasDerivAt.comp s h1
  refine h2.congr_deriv ?_
  rw [complexBoutrouxInv_cpow_mul hs (1 / 4)]
  have hexp1 : (((4 / 5 : ℝ) : ℂ) - 1) = ((-1 / 5 : ℝ) : ℂ) := by push_cast; norm_num
  have hexp2 : (((4 / 5 : ℝ) * (1 / 4 : ℝ) : ℝ) : ℂ) = ((1 / 5 : ℝ) : ℂ) := by
    push_cast; norm_num
  rw [hexp1, hexp2]
  have hne_cs : c * s ≠ 0 := Complex.slitPlane_ne_zero hcs
  have hne_p : (c * s) ^ ((1 / 5 : ℝ) : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne_cs)
  have hmul : (c * s) ^ ((-1 / 5 : ℝ) : ℂ) * (c * s) ^ ((1 / 5 : ℝ) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hne_cs]
    have : (((-1 / 5 : ℝ) : ℂ) + ((1 / 5 : ℝ) : ℂ)) = 0 := by push_cast; norm_num
    rw [this, Complex.cpow_zero]
  have hsc_ne : (ODE.boutrouxScale : ℂ) ≠ 0 := by exact_mod_cast ODE.boutrouxScale_pos.ne'
  dsimp [c] at hmul hne_p ⊢
  rw [eq_div_iff (mul_ne_zero hsc_ne hne_p)]
  calc ((4 / 5 : ℝ) : ℂ) * (((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s) ^ ((-1 / 5 : ℝ) : ℂ) *
        ((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) *
        ((ODE.boutrouxScale : ℂ) *
          (((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s) ^ ((1 / 5 : ℝ) : ℂ))
    _ = (((4 / 5 : ℝ) : ℂ) * ((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) *
          (ODE.boutrouxScale : ℂ)) *
        ((((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s) ^ ((-1 / 5 : ℝ) : ℂ) *
          (((5 / (4 * ODE.boutrouxScale) : ℝ) : ℂ) * s) ^ ((1 / 5 : ℝ) : ℂ)) := by ring
    _ = 1 := by rw [hmul, mul_one]; push_cast; field_simp

/-! ### 4. Complex Boutroux Normal-Form Nonlinearity and Pullback -/

/-- Complex Boutroux linear perturbation coefficient $q_M(s)$ (negative branch $\sigma = -1$). -/
noncomputable def complexBoutrouxLinCoeff (M : ℕ) (s : ℂ) : ℂ :=
  let z := complexBoutrouxInv s
  1 / ((ODE.boutrouxScale : ℂ) ^ 2) *
    (-(9 / 64 : ℂ) * z ^ ((-(5 / 2 : ℝ) : ℝ) : ℂ) +
      12 * (complexFormalSum (-1) M z - complexBranchTerm (-1) 0 z) *
        z ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ))

/-- Complex Boutroux quadratic coefficient $\beta(s)$. -/
noncomputable def complexBoutrouxQuadCoeff (s : ℂ) : ℂ :=
  6 / ((ODE.boutrouxScale : ℂ) ^ 2) * (complexBoutrouxInv s) ^ ((-(5 / 8 : ℝ) : ℝ) : ℂ)

/-- Complex Boutroux inhomogeneous forcing term $f_M(s)$ (for $\sigma = -1$). -/
noncomputable def complexBoutrouxForcing (M : ℕ) (s : ℂ) : ℂ :=
  -(1 / ((ODE.boutrouxScale : ℂ) ^ 2 * (complexBoutrouxInv s) ^ ((3 / 8 : ℝ) : ℂ))) *
    complexFormalResidual (-1) M (complexBoutrouxInv s)

/-- Complex Boutroux nonlinear RHS $G_M(s, w_0) = q_M(s) w_0 + \beta(s) w_0^2 + f_M(s)$. -/
noncomputable def complexBoutrouxRHS (M : ℕ) (s w₀ : ℂ) : ℂ :=
  complexBoutrouxLinCoeff M s * w₀ + complexBoutrouxQuadCoeff s * w₀ ^ 2 +
    complexBoutrouxForcing M s

lemma complexBoutrouxRHS_def (M : ℕ) (s w₀ : ℂ) :
    complexBoutrouxRHS M s w₀ =
      complexBoutrouxLinCoeff M s * w₀ + complexBoutrouxQuadCoeff s * w₀ ^ 2 +
        complexBoutrouxForcing M s := by
  rfl

lemma differentiableOn_complexBoutrouxCoeffs (M : ℕ) :
    DifferentiableOn ℂ (complexBoutrouxLinCoeff M) Complex.slitPlane ∧
    DifferentiableOn ℂ complexBoutrouxQuadCoeff Complex.slitPlane ∧
    DifferentiableOn ℂ (complexBoutrouxForcing M) Complex.slitPlane := by
  have hinv : DifferentiableOn ℂ complexBoutrouxInv Complex.slitPlane :=
    fun _ hs ↦ (hasDerivAt_complexBoutrouxInv hs).differentiableAt.differentiableWithinAt
  have hmaps : MapsTo complexBoutrouxInv Complex.slitPlane Complex.slitPlane :=
    fun _ hs ↦ complexBoutrouxInv_mem_slitPlane hs
  have hpow : ∀ p : ℝ, DifferentiableOn ℂ (fun s ↦ (complexBoutrouxInv s) ^ (p : ℂ))
      Complex.slitPlane := fun p s hs ↦
    ((Complex.hasStrictDerivAt_cpow_const (complexBoutrouxInv_mem_slitPlane hs)).hasDerivAt.comp
      s (hasDerivAt_complexBoutrouxInv hs)).differentiableAt.differentiableWithinAt
  refine ⟨?_, ?_, ?_⟩
  · refine (differentiableOn_const _).mul (((differentiableOn_const _).mul (hpow _)).add
      (((differentiableOn_const _).mul
        (((differentiableOn_complexFormalSum (-1) M).comp hinv hmaps).sub
          ((differentiableOn_complexBranchTerm (-1) 0).comp hinv hmaps))).mul (hpow _)))
  · exact (differentiableOn_const _).mul (hpow _)
  · refine (DifferentiableOn.neg ((differentiableOn_const _).div
      ((differentiableOn_const _).mul (hpow _)) fun s hs ↦ ?_)).mul
      ((differentiableOn_complexFormalResidual (-1) M).comp hinv hmaps)
    exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast ODE.boutrouxScale_pos.ne'))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero
        (complexBoutrouxInv_mem_slitPlane hs))))

lemma complexBoutrouxRHS_conj (M : ℕ) {s w₀ : ℂ} (hs : s ∈ Complex.slitPlane) :
    complexBoutrouxRHS M (starRingEnd ℂ s) (starRingEnd ℂ w₀) =
      starRingEnd ℂ (complexBoutrouxRHS M s w₀) := by
  have hinv_s := complexBoutrouxInv_mem_slitPlane hs
  have hres_conj : complexFormalResidual (-1) M (starRingEnd ℂ (complexBoutrouxInv s)) =
      starRingEnd ℂ (complexFormalResidual (-1) M (complexBoutrouxInv s)) := by
    have hsc := conj_mem_slitPlane hinv_s
    rw [complexFormalResidual, complexFormalResidual,
      deriv_deriv_complexFormalSum (-1) M hsc, deriv_deriv_complexFormalSum (-1) M hinv_s,
      complexFormalSum_conj (-1) M hinv_s]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_sum, complexBranchCoeff,
      Complex.conj_ofReal, cpow_ofReal_conj hinv_s]
  simp only [complexBoutrouxRHS, complexBoutrouxLinCoeff, complexBoutrouxQuadCoeff,
    complexBoutrouxForcing, map_add, map_mul, map_sub, map_neg, map_div₀, map_one, map_pow,
    map_ofNat, Complex.conj_ofReal, complexBoutrouxInv_conj hs, cpow_ofReal_conj hinv_s,
    complexFormalSum_conj (-1) M hinv_s, complexBranchTerm_conj (-1) 0 hinv_s, hres_conj]

/-- Uniform inverse-power bounds on the complex Boutroux coefficients on `boutrouxDomain S₀`. -/
theorem exists_complexBoutrouxCoeff_bounds {M : ℕ} (hM : 1 ≤ M) :
    ∃ (S₀ C_q C_β C_f : ℝ), 1 ≤ S₀ ∧ 0 < C_q ∧ 0 < C_β ∧ 0 < C_f ∧
      ∀ s ∈ boutrouxDomain S₀,
        ‖complexBoutrouxLinCoeff M s‖ ≤ C_q * ‖s‖ ^ (-2 : ℝ) ∧
        ‖complexBoutrouxQuadCoeff s‖ ≤ C_β * ‖s‖ ^ (-(1 / 2 : ℝ)) ∧
        ‖complexBoutrouxForcing M s‖ ≤ C_f * ‖s‖ ^ (-(2 * (M : ℝ) + 3 / 2)) := by
  obtain ⟨C_res, hCres_pos, hCres⟩ :=
    exists_norm_complexFormalResidual_le (σ := -1) (by norm_num) hM
  obtain ⟨D_tail, hDtail_nonneg, hDtail⟩ := exists_norm_complexFormalTail_le (-1) M
  let κ : ℝ := 5 / (4 * ODE.boutrouxScale)
  have hκ_pos : 0 < κ := by dsimp [κ]; have := ODE.boutrouxScale_pos; positivity
  let S₀ : ℝ := max 2 (2 / κ)
  have hS₀_1 : 1 ≤ S₀ := le_trans (by norm_num) (le_max_left _ _)
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le zero_lt_one hS₀_1
  let hb2 : ℝ := ODE.boutrouxScale ^ 2
  have hb2_pos : 0 < hb2 := sq_pos_of_pos ODE.boutrouxScale_pos
  let C_q : ℝ := (1 / hb2) * (9 / 64 * κ ^ (-2 : ℝ) + 12 * D_tail * κ ^ (-2 : ℝ)) + 1
  let C_β : ℝ := (6 / hb2) * κ ^ (-(1 / 2 : ℝ)) + 1
  let C_f : ℝ := (1 / hb2) * C_res * κ ^ (-(2 * (M : ℝ) + 3 / 2)) + 1
  have hCq_pos : 0 < C_q := by
    dsimp [C_q]
    have : 0 ≤ κ ^ (-2 : ℝ) := Real.rpow_nonneg hκ_pos.le _
    have : 0 ≤ 9 / 64 * κ ^ (-2 : ℝ) + 12 * D_tail * κ ^ (-2 : ℝ) := by positivity
    positivity
  refine ⟨S₀, C_q, C_β, C_f, hS₀_1, hCq_pos, by dsimp [C_β]; positivity,
    by dsimp [C_f]; positivity, fun s hs ↦ ?_⟩
  have hs_slit : s ∈ Complex.slitPlane := boutrouxDomain_subset_slitPlane hS₀_pos hs
  have hs_norm : S₀ / 2 ≤ ‖s‖ := half_le_norm_of_mem_boutrouxDomain hs
  have hs_pos : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) hs_norm
  have hz_slit : complexBoutrouxInv s ∈ Complex.slitPlane :=
    complexBoutrouxInv_mem_slitPlane hs_slit
  have hz_ne : complexBoutrouxInv s ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hz_norm : ‖complexBoutrouxInv s‖ = (κ * ‖s‖) ^ (4 / 5 : ℝ) := by
    rw [complexBoutrouxInv, norm_cpow_ofReal
      (mul_ne_zero (by exact_mod_cast hκ_pos.ne') (Complex.slitPlane_ne_zero hs_slit))]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ_pos]
  have hκs_ge1 : 1 ≤ κ * ‖s‖ := by
    have h2 : 2 / κ ≤ S₀ := le_max_right _ _
    have h3 : 1 / κ ≤ ‖s‖ := by
      have : (2 / κ) / 2 = 1 / κ := by ring
      linarith
    calc (1 : ℝ) = κ * (1 / κ) := by field_simp [hκ_pos.ne']
      _ ≤ κ * ‖s‖ := mul_le_mul_of_nonneg_left h3 hκ_pos.le
  have hz_ge1 : 1 ≤ ‖complexBoutrouxInv s‖ := by
    rw [hz_norm]; exact Real.one_le_rpow hκs_ge1 (by norm_num)
  have hz_pos : 0 < ‖complexBoutrouxInv s‖ := lt_of_lt_of_le zero_lt_one hz_ge1
  have hrp : ∀ p : ℝ, ‖(complexBoutrouxInv s) ^ (p : ℂ)‖ =
      κ ^ (4 / 5 * p) * ‖s‖ ^ (4 / 5 * p) := fun p ↦ by
    rw [norm_cpow_ofReal hz_ne, hz_norm, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hκ_pos.le hs_pos.le]
  have hnorm_hb2 : ‖(ODE.boutrouxScale : ℂ) ^ 2‖ = hb2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ODE.boutrouxScale_pos]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [complexBoutrouxLinCoeff]
    rw [norm_mul, norm_div, norm_one, hnorm_hb2]
    have h1 : ‖-(9 / 64 : ℂ) * (complexBoutrouxInv s) ^ ((-(5 / 2 : ℝ) : ℝ) : ℂ) +
        12 * (complexFormalSum (-1) M (complexBoutrouxInv s) -
          complexBranchTerm (-1) 0 (complexBoutrouxInv s)) *
          (complexBoutrouxInv s) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        (9 / 64 + 12 * D_tail) * (κ ^ (-2 : ℝ) * ‖s‖ ^ (-2 : ℝ)) := by
      have htail := hDtail (complexBoutrouxInv s) hz_slit hz_ge1
      have hpa := hrp (-(5 / 2 : ℝ))
      have hmul_z : ‖complexBoutrouxInv s‖ ^ (-2 : ℝ) * ‖(complexBoutrouxInv s) ^
          ((-(1 / 2 : ℝ) : ℝ) : ℂ)‖ = κ ^ (-2 : ℝ) * ‖s‖ ^ (-2 : ℝ) := by
        rw [norm_cpow_ofReal hz_ne, ← Real.rpow_add hz_pos,
          show (-2 : ℝ) + -(1 / 2) = -(5 / 2) by norm_num, hz_norm,
          ← Real.rpow_mul (by positivity), Real.mul_rpow hκ_pos.le hs_pos.le]
        norm_num
      calc _ ≤ ‖-(9 / 64 : ℂ) * (complexBoutrouxInv s) ^ ((-(5 / 2 : ℝ) : ℝ) : ℂ)‖ +
            ‖12 * (complexFormalSum (-1) M (complexBoutrouxInv s) -
              complexBranchTerm (-1) 0 (complexBoutrouxInv s)) *
              (complexBoutrouxInv s) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ 9 / 64 * (κ ^ (-2 : ℝ) * ‖s‖ ^ (-2 : ℝ)) +
            12 * (D_tail * ‖complexBoutrouxInv s‖ ^ (-2 : ℝ)) *
              ‖(complexBoutrouxInv s) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)‖ := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, norm_neg, show ‖(9 / 64 : ℂ)‖ = 9 / 64 by norm_num, hpa]
            norm_num
          · rw [norm_mul, norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htail (by norm_num)) (norm_nonneg _)
        _ = (9 / 64 + 12 * D_tail) * (κ ^ (-2 : ℝ) * ‖s‖ ^ (-2 : ℝ)) := by
          linear_combination 12 * D_tail * hmul_z
    have h2 : 1 / hb2 * ((9 / 64 + 12 * D_tail) * (κ ^ (-2 : ℝ) * ‖s‖ ^ (-2 : ℝ))) ≤
        C_q * ‖s‖ ^ (-2 : ℝ) := by
      dsimp [C_q]
      have : 0 ≤ ‖s‖ ^ (-2 : ℝ) := Real.rpow_nonneg hs_pos.le _
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  · dsimp only [complexBoutrouxQuadCoeff]
    rw [norm_mul, norm_div, show ‖(6 : ℂ)‖ = 6 by norm_num, hnorm_hb2, hrp (-(5 / 8 : ℝ))]
    have hexp : (4 / 5 : ℝ) * -(5 / 8 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp]
    dsimp [C_β]
    have : 0 ≤ ‖s‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs_pos.le _
    nlinarith
  · dsimp only [complexBoutrouxForcing]
    rw [norm_mul, norm_neg, norm_div, norm_one, norm_mul, hnorm_hb2]
    have hres := hCres (complexBoutrouxInv s) hz_slit hz_ge1
    have hpow_comb : ‖complexBoutrouxInv s‖ ^ (-((5 * (M : ℝ) + 3) / 2)) /
        ‖(complexBoutrouxInv s) ^ ((3 / 8 : ℝ) : ℂ)‖ =
        κ ^ (-(2 * (M : ℝ) + 3 / 2)) * ‖s‖ ^ (-(2 * (M : ℝ) + 3 / 2)) := by
      rw [norm_cpow_ofReal hz_ne, ← Real.rpow_sub hz_pos, hz_norm,
        ← Real.rpow_mul (by positivity), Real.mul_rpow hκ_pos.le hs_pos.le]
      congr 2 <;> ring
    have hstep : 1 / (hb2 * ‖(complexBoutrouxInv s) ^ ((3 / 8 : ℝ) : ℂ)‖) *
        ‖complexFormalResidual (-1) M (complexBoutrouxInv s)‖ ≤
        1 / hb2 * C_res * κ ^ (-(2 * (M : ℝ) + 3 / 2)) * ‖s‖ ^ (-(2 * (M : ℝ) + 3 / 2)) := by
      have hden_pos : 0 < ‖(complexBoutrouxInv s) ^ ((3 / 8 : ℝ) : ℂ)‖ := by
        rw [norm_cpow_ofReal hz_ne]; positivity
      calc 1 / (hb2 * ‖(complexBoutrouxInv s) ^ ((3 / 8 : ℝ) : ℂ)‖) *
            ‖complexFormalResidual (-1) M (complexBoutrouxInv s)‖
        _ ≤ 1 / (hb2 * ‖(complexBoutrouxInv s) ^ ((3 / 8 : ℝ) : ℂ)‖) *
            (C_res * ‖complexBoutrouxInv s‖ ^ (-((5 * (M : ℝ) + 3) / 2))) :=
          mul_le_mul_of_nonneg_left hres (by positivity)
        _ = 1 / hb2 * C_res *
            (‖complexBoutrouxInv s‖ ^ (-((5 * (M : ℝ) + 3) / 2)) /
              ‖(complexBoutrouxInv s) ^ ((3 / 8 : ℝ) : ℂ)‖) := by field_simp
        _ = 1 / hb2 * C_res * κ ^ (-(2 * (M : ℝ) + 3 / 2)) * ‖s‖ ^ (-(2 * (M : ℝ) + 3 / 2)) := by
          rw [hpow_comb]; ring
    dsimp [C_f]
    have : 0 ≤ ‖s‖ ^ (-(2 * (M : ℝ) + 3 / 2)) := Real.rpow_nonneg hs_pos.le _
    nlinarith

/-- Pullback of a holomorphic solution $w$ of $w''(s) + w(s) = G_M(s, w(s))$ on an open set
$U \subseteq \text{slitPlane}$ to a holomorphic Painlevé I solution
$y(z) = Y_M^{-1}(z) + z^{-1/8} w(s(z))$. -/
theorem isComplexPainleveIOn_of_boutrouxEq {M : ℕ} {U V : Set ℂ} (hU : IsOpen U)
    (hV : IsOpen V) (hV_slit : V ⊆ Complex.slitPlane)
    (hV_arg : ∀ z ∈ V, |z.arg| < 4 * Real.pi / 5)
    (hV_maps : MapsTo complexBoutrouxVar V U)
    {w : ℂ → ℂ} (hw_diff : DifferentiableOn ℂ w U)
    (hw_ode : ∀ s ∈ U, deriv (deriv w) s + w s = complexBoutrouxRHS M s (w s)) :
    IsComplexPainleveIOn
      (fun z ↦ complexFormalSum (-1) M z + z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) * w (complexBoutrouxVar z))
      V := by
  let g : ℂ → ℂ := fun z ↦ z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) * w (complexBoutrouxVar z)
  let y : ℂ → ℂ := fun z ↦ complexFormalSum (-1) M z + g z
  have hg_diff : DifferentiableOn ℂ g V := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ)) z :=
      (Complex.hasStrictDerivAt_cpow_const (hV_slit hz)).hasDerivAt.differentiableAt
    have h2 : DifferentiableAt ℂ (fun u ↦ w (complexBoutrouxVar u)) z :=
      (hw_diff.differentiableAt (hU.mem_nhds (hV_maps hz))).comp z
        (hasDerivAt_complexBoutrouxVar (hV_slit hz)).differentiableAt
    exact (h1.mul h2).differentiableWithinAt
  have hy_diff : DifferentiableOn ℂ y V :=
    ((differentiableOn_complexFormalSum (-1) M).mono hV_slit).add hg_diff
  refine ⟨hy_diff, fun z hz ↦ ?_⟩
  have hzs : z ∈ Complex.slitPlane := hV_slit hz
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hzs
  set s := complexBoutrouxVar z
  have hsU : s ∈ U := hV_maps hz
  have hinv_eq : complexBoutrouxInv s = z :=
    complexBoutrouxInv_complexBoutrouxVar hz_ne (hV_arg z hz)
  have hw1 : HasDerivAt w (deriv w s) s := (hw_diff.differentiableAt (hU.mem_nhds hsU)).hasDerivAt
  have hw2 : HasDerivAt (deriv w) (deriv (deriv w) s) s :=
    ((hw_diff.deriv hU).differentiableAt (hU.mem_nhds hsU)).hasDerivAt
  have hs' : HasDerivAt complexBoutrouxVar ((ODE.boutrouxScale : ℂ) * z ^ ((1 / 4 : ℝ) : ℂ)) z :=
    hasDerivAt_complexBoutrouxVar hzs
  have hcpow_add : ∀ a b : ℝ, z ^ (a : ℂ) * z ^ (b : ℂ) = z ^ ((a + b : ℝ) : ℂ) := fun a b ↦ by
    rw [← Complex.cpow_add _ _ hz_ne]; push_cast; rfl
  have hg1_at : ∀ u ∈ V, HasDerivAt g
      ((-(1 / 8 : ℝ) : ℂ) * u ^ ((-(9 / 8 : ℝ) : ℝ) : ℂ) * w (complexBoutrouxVar u) +
        (ODE.boutrouxScale : ℂ) * u ^ ((1 / 8 : ℝ) : ℂ) * deriv w (complexBoutrouxVar u)) u := by
    intro u hu
    have hus := hV_slit hu
    have hu_ne := Complex.slitPlane_ne_zero hus
    have hpow := (Complex.hasStrictDerivAt_cpow_const
      (c := ((-(1 / 8 : ℝ) : ℝ) : ℂ)) hus).hasDerivAt
    have hwc := ((hw_diff.differentiableAt (hU.mem_nhds (hV_maps hu))).hasDerivAt).comp u
      (hasDerivAt_complexBoutrouxVar hus)
    refine (hpow.mul hwc).congr_deriv ?_
    have hexp1 : (((-(1 / 8 : ℝ) : ℝ) : ℂ) - 1) = ((-(9 / 8 : ℝ) : ℝ) : ℂ) := by
      push_cast; norm_num
    have hexp2 : u ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) * u ^ ((1 / 4 : ℝ) : ℂ) =
        u ^ ((1 / 8 : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ hu_ne]; push_cast; norm_num
    rw [hexp1]
    calc ((-(1 / 8 : ℝ) : ℝ) : ℂ) * u ^ ((-(9 / 8 : ℝ) : ℝ) : ℂ) * w (complexBoutrouxVar u) +
          u ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) *
            (deriv w (complexBoutrouxVar u) * ((ODE.boutrouxScale : ℂ) * u ^ ((1 / 4 : ℝ) : ℂ)))
      _ = (-(1 / 8 : ℝ) : ℂ) * u ^ ((-(9 / 8 : ℝ) : ℝ) : ℂ) * w (complexBoutrouxVar u) +
            (ODE.boutrouxScale : ℂ) * (u ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) * u ^ ((1 / 4 : ℝ) : ℂ)) *
              deriv w (complexBoutrouxVar u) := by
        have hneg : (((-(1 / 8 : ℝ) : ℝ) : ℂ)) = -((1 / 8 : ℝ) : ℂ) := by push_cast; ring
        rw [hneg]; ring
      _ = _ := by rw [hexp2]
  have hev_g1 : deriv g =ᶠ[𝓝 z] fun u ↦
      ((-(1 / 8 : ℝ) : ℂ) * u ^ ((-(9 / 8 : ℝ) : ℝ) : ℂ) * w (complexBoutrouxVar u) +
        (ODE.boutrouxScale : ℂ) * u ^ ((1 / 8 : ℝ) : ℂ) * deriv w (complexBoutrouxVar u)) := by
    filter_upwards [hV.mem_nhds hz] with u hu
    exact (hg1_at u hu).deriv
  have hg2 : HasDerivAt (deriv g)
      ((9 / 64 : ℂ) * z ^ ((-(17 / 8 : ℝ) : ℝ) : ℂ) * w s +
        (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) * deriv (deriv w) s) z := by
    have ha1 := ((Complex.hasStrictDerivAt_cpow_const
      (c := ((-(9 / 8 : ℝ) : ℝ) : ℂ)) hzs).hasDerivAt).const_mul (-(1 / 8 : ℝ) : ℂ)
    have ha2 := hw1.comp z hs'
    have hb1 := ((Complex.hasStrictDerivAt_cpow_const
      (c := ((1 / 8 : ℝ) : ℂ)) hzs).hasDerivAt).const_mul (ODE.boutrouxScale : ℂ)
    have hb2 := hw2.comp z hs'
    refine ((ha1.mul ha2).add (hb1.mul hb2)).congr_of_eventuallyEq hev_g1 |>.congr_deriv ?_
    have hex1 : (((-(9 / 8 : ℝ) : ℝ) : ℂ) - 1) = ((-(17 / 8 : ℝ) : ℝ) : ℂ) := by
      push_cast; norm_num
    have hex2 : (((1 / 8 : ℝ) : ℂ) - 1) = ((-(7 / 8 : ℝ) : ℝ) : ℂ) := by push_cast; norm_num
    have hm1 : z ^ ((-(9 / 8 : ℝ) : ℝ) : ℂ) * z ^ ((1 / 4 : ℝ) : ℂ) =
        z ^ ((-(7 / 8 : ℝ) : ℝ) : ℂ) := by rw [hcpow_add]; norm_num
    have hm2 : z ^ ((1 / 8 : ℝ) : ℂ) * z ^ ((1 / 4 : ℝ) : ℂ) =
        z ^ ((3 / 8 : ℝ) : ℂ) := by rw [hcpow_add]; norm_num
    rw [hex1, hex2]
    dsimp only [s]
    calc (-(1 / 8 : ℝ) : ℂ) * (((-(9 / 8 : ℝ) : ℝ) : ℂ) * z ^ ((-(17 / 8 : ℝ) : ℝ) : ℂ)) *
            w (complexBoutrouxVar z) +
          (-(1 / 8 : ℝ) : ℂ) * z ^ ((-(9 / 8 : ℝ) : ℝ) : ℂ) *
            (deriv w (complexBoutrouxVar z) * ((ODE.boutrouxScale : ℂ) * z ^ ((1 / 4 : ℝ) : ℂ))) +
          ((ODE.boutrouxScale : ℂ) * (((1 / 8 : ℝ) : ℂ) * z ^ ((-(7 / 8 : ℝ) : ℝ) : ℂ)) *
              deriv w (complexBoutrouxVar z) +
            (ODE.boutrouxScale : ℂ) * z ^ ((1 / 8 : ℝ) : ℂ) *
              (deriv (deriv w) (complexBoutrouxVar z) *
                ((ODE.boutrouxScale : ℂ) * z ^ ((1 / 4 : ℝ) : ℂ))))
      _ = (9 / 64 : ℂ) * z ^ ((-(17 / 8 : ℝ) : ℝ) : ℂ) * w (complexBoutrouxVar z) +
            (-(1 / 8 : ℝ) : ℂ) * (ODE.boutrouxScale : ℂ) *
              (z ^ ((-(9 / 8 : ℝ) : ℝ) : ℂ) * z ^ ((1 / 4 : ℝ) : ℂ)) *
              deriv w (complexBoutrouxVar z) +
            (1 / 8 : ℝ) * (ODE.boutrouxScale : ℂ) * z ^ ((-(7 / 8 : ℝ) : ℝ) : ℂ) *
              deriv w (complexBoutrouxVar z) +
            (ODE.boutrouxScale : ℂ) ^ 2 *
              (z ^ ((1 / 8 : ℝ) : ℂ) * z ^ ((1 / 4 : ℝ) : ℂ)) *
              deriv (deriv w) (complexBoutrouxVar z) := by push_cast; ring
      _ = _ := by rw [hm1, hm2]; ring
  have hy2 : deriv (deriv y) z =
      deriv (deriv (complexFormalSum (-1) M)) z +
        ((9 / 64 : ℂ) * z ^ ((-(17 / 8 : ℝ) : ℝ) : ℂ) * w s +
          (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) * deriv (deriv w) s) := by
    have hev_y1 : deriv y =ᶠ[𝓝 z] fun u ↦ deriv (complexFormalSum (-1) M) u + deriv g u := by
      filter_upwards [hV.mem_nhds hz] with u hu
      exact deriv_add
        ((differentiableOn_complexFormalSum (-1) M).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds (hV_slit hu)))
        (hg_diff.differentiableAt (hV.mem_nhds hu))
    have hf2 : HasDerivAt (deriv (complexFormalSum (-1) M))
        (deriv (deriv (complexFormalSum (-1) M)) z) z :=
      (((differentiableOn_complexFormalSum (-1) M).deriv Complex.isOpen_slitPlane).differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hzs)).hasDerivAt
    exact ((hf2.add hg2).congr_of_eventuallyEq hev_y1).deriv
  have hw'' : deriv (deriv w) s = -w s + complexBoutrouxRHS M s (w s) := by
    linear_combination hw_ode s hsU
  have hsc_ne : (ODE.boutrouxScale : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast ODE.boutrouxScale_pos.ne')
  have hz38_ne : z ^ ((3 / 8 : ℝ) : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz_ne)
  have hsc2 : (ODE.boutrouxScale : ℂ) ^ 2 = ((2 * Real.sqrt 6 : ℝ) : ℂ) := by
    exact_mod_cast ODE.boutrouxScale_sq
  have hlead : (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) =
      -12 * complexBranchTerm (-1) 0 z * z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) := by
    rw [hsc2, complexBranchTerm_zero]
    have h6 : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    have h6_ne : (Real.sqrt 6 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpow : z ^ ((1 / 2 : ℝ) : ℂ) * z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) = z ^ ((3 / 8 : ℝ) : ℂ) := by
      rw [hcpow_add]; norm_num
    have hcoef : ((2 * Real.sqrt 6 : ℝ) : ℂ) = -12 * (((-1 : ℝ) / Real.sqrt 6 : ℝ) : ℂ) := by
      push_cast; field_simp [h6_ne]; linear_combination 2 * h6
    rw [hcoef, ← hpow]; ring
  have hp1 : z ^ ((3 / 8 : ℝ) : ℂ) * z ^ ((-(5 / 2 : ℝ) : ℝ) : ℂ) =
      z ^ ((-(17 / 8 : ℝ) : ℝ) : ℂ) := by rw [hcpow_add]; norm_num
  have hp2 : z ^ ((3 / 8 : ℝ) : ℂ) * z ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) =
      z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) := by rw [hcpow_add]; norm_num
  have hp3 : z ^ ((3 / 8 : ℝ) : ℂ) * z ^ ((-(5 / 8 : ℝ) : ℝ) : ℂ) =
      (z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ)) ^ 2 := by
    rw [hcpow_add, sq, hcpow_add]; norm_num
  have hterm1 : (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) *
      (complexBoutrouxLinCoeff M s * w s) =
      (-(9 / 64 : ℂ) * z ^ ((-(17 / 8 : ℝ) : ℝ) : ℂ) +
        12 * (complexFormalSum (-1) M z - complexBranchTerm (-1) 0 z) *
          z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ)) * w s := by
    rw [complexBoutrouxLinCoeff, hinv_eq]
    calc (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) *
          (1 / (ODE.boutrouxScale : ℂ) ^ 2 *
            (-(9 / 64 : ℂ) * z ^ ((-(5 / 2 : ℝ) : ℝ) : ℂ) +
              12 * (complexFormalSum (-1) M z - complexBranchTerm (-1) 0 z) *
                z ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)) * w s)
      _ = (-(9 / 64 : ℂ) * (z ^ ((3 / 8 : ℝ) : ℂ) * z ^ ((-(5 / 2 : ℝ) : ℝ) : ℂ)) +
            12 * (complexFormalSum (-1) M z - complexBranchTerm (-1) 0 z) *
              (z ^ ((3 / 8 : ℝ) : ℂ) * z ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ))) * w s := by
        have : (ODE.boutrouxScale : ℂ) ^ 2 * (1 / (ODE.boutrouxScale : ℂ) ^ 2) = 1 :=
          mul_one_div_cancel hsc_ne
        linear_combination (-(9 / 64 : ℂ) * z ^ ((3 / 8 : ℝ) : ℂ) *
          z ^ ((-(5 / 2 : ℝ) : ℝ) : ℂ) + 12 * (complexFormalSum (-1) M z -
            complexBranchTerm (-1) 0 z) * z ^ ((3 / 8 : ℝ) : ℂ) *
            z ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)) * w s * this
      _ = _ := by rw [hp1, hp2]
  have hterm2 : (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) *
      (complexBoutrouxQuadCoeff s * w s ^ 2) =
      6 * (z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) * w s) ^ 2 := by
    rw [complexBoutrouxQuadCoeff, hinv_eq]
    have hc : (ODE.boutrouxScale : ℂ) ^ 2 * (6 / (ODE.boutrouxScale : ℂ) ^ 2) = 6 :=
      mul_div_cancel₀ 6 hsc_ne
    calc (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) *
          (6 / (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((-(5 / 8 : ℝ) : ℝ) : ℂ) * w s ^ 2)
      _ = ((ODE.boutrouxScale : ℂ) ^ 2 * (6 / (ODE.boutrouxScale : ℂ) ^ 2)) *
          (z ^ ((3 / 8 : ℝ) : ℂ) * z ^ ((-(5 / 8 : ℝ) : ℝ) : ℂ)) * w s ^ 2 := by ring
      _ = 6 * (z ^ ((-(1 / 8 : ℝ) : ℝ) : ℂ) * w s) ^ 2 := by rw [hc, hp3]; ring
  have hterm3 : (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) *
      complexBoutrouxForcing M s = -complexFormalResidual (-1) M z := by
    rw [complexBoutrouxForcing, hinv_eq]
    have hc : (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) *
        (1 / ((ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ))) = 1 :=
      mul_one_div_cancel (mul_ne_zero hsc_ne hz38_ne)
    linear_combination -complexFormalResidual (-1) M z * hc
  rw [hy2, hw'', complexBoutrouxRHS]
  have hexpand : (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) *
      (-w s + (complexBoutrouxLinCoeff M s * w s + complexBoutrouxQuadCoeff s * w s ^ 2 +
        complexBoutrouxForcing M s)) =
      -((ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ)) * w s +
        (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) *
          (complexBoutrouxLinCoeff M s * w s) +
        (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) *
          (complexBoutrouxQuadCoeff s * w s ^ 2) +
        (ODE.boutrouxScale : ℂ) ^ 2 * z ^ ((3 / 8 : ℝ) : ℂ) * complexBoutrouxForcing M s := by ring
  rw [hexpand, hterm1, hterm2, hterm3, hlead, complexFormalResidual]
  dsimp only [y, g, s]
  ring

end ComplexBoutroux

end PaperLib.Analysis.PainleveI

end
