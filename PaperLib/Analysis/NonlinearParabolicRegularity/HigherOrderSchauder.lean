module

public import PaperLib.Analysis.NonlinearParabolicRegularity.BoundarySchauder
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicComposition

import PaperLib.Analysis.NonlinearParabolicRegularity.InteriorSchauder
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import PaperLib.Analysis.NonlinearParabolicRegularity.RescaledCutoff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# General-Radii Linear Parabolic Schauder Wrappers

Provides general-radii (`0 < r_in < r_out`) interior and half-space linear parabolic Schauder
estimates via parabolic rescaling and recentering, together with bridge lemmas to `HolderBoundOn`
for all `qbPDeriv L u` of parabolic weight `≤ 2` and gradient time-Hölder regularity:
* `parCyl`, `halfParCyl`: interior and half-space backward parabolic cylinders.
* `linear_schauder_interior_radii`: interior `C^{2,α}` Schauder estimate on `parCyl r_in`.
* `linear_schauder_halfSpace_radii`: half-space `C^{2,α}` Schauder estimate on `halfParCyl r_in`.
* `holderBoundOn_weight_le_two_of_schauder`: packages `C^{2,α}` output as `HolderBoundOn`.
* `grad_time_holder_on_parCyl`, `grad_time_holder_on_halfParCyl`: time
  `((1+α)/2)`-Hölder for `∇u`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal

variable {n : ℕ}

/-- Interior backward parabolic cylinder `B(0, r) × [-r^2, 0]`. -/
@[expose] def parCyl (r : ℝ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  closedBall (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Icc (-r ^ 2) 0

/-- Half-space backward parabolic cylinder `(B(0, r) ∩ {x_{n-1} ≥ 0}) × [-r^2, 0]`. -/
@[expose] def halfParCyl (hn : 0 < n) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
    {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-r ^ 2) 0

@[simp] lemma mem_parCyl {r : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ parCyl r ↔ ‖z.1‖ ≤ r ∧ -r ^ 2 ≤ z.2 ∧ z.2 ≤ 0 := by
  simp [parCyl]

@[simp] lemma mem_halfParCyl {hn : 0 < n} {r : ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ halfParCyl hn r ↔
      (‖z.1‖ ≤ r ∧ 0 ≤ z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
        -r ^ 2 ≤ z.2 ∧ z.2 ≤ 0 := by
  simp [halfParCyl]

/-! ### Parabolic rescaling helpers -/

section ParabolicRescaling

private lemma rpow_le_max_one_cube {ρ e : ℝ} (hρ : 0 < ρ) (he0 : 0 ≤ e) (he3 : e ≤ 3) :
    ρ ^ e ≤ (max 1 ρ) ^ 3 := by
  have hm1 : 1 ≤ max 1 ρ := le_max_left _ _
  have hρm : ρ ≤ max 1 ρ := le_max_right _ _
  calc ρ ^ e ≤ (max 1 ρ) ^ e := Real.rpow_le_rpow hρ.le hρm he0
    _ ≤ (max 1 ρ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 he3
    _ = (max 1 ρ) ^ 3 := by norm_cast

private lemma parabolicDist_rescale {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ ρ : ℝ}
    (hρ : 0 < ρ) (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist (x₀ + ρ • z₁.1, t₀ + ρ ^ 2 * z₁.2)
      (x₀ + ρ • z₂.1, t₀ + ρ ^ 2 * z₂.2) = ρ * parabolicDist z₁ z₂ := by
  rw [parabolicDist_def, parabolicDist_def]
  have hx : ‖(x₀ + ρ • z₁.1) - (x₀ + ρ • z₂.1)‖ = ρ * ‖z₁.1 - z₂.1‖ := by
    have heq : (x₀ + ρ • z₁.1) - (x₀ + ρ • z₂.1) = ρ • (z₁.1 - z₂.1) := by
      rw [smul_sub]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg hρ.le]
  have ht : Real.sqrt |(t₀ + ρ ^ 2 * z₁.2) - (t₀ + ρ ^ 2 * z₂.2)| =
      ρ * Real.sqrt |z₁.2 - z₂.2| := by
    have heq : (t₀ + ρ ^ 2 * z₁.2) - (t₀ + ρ ^ 2 * z₂.2) =
        ρ ^ 2 * (z₁.2 - z₂.2) := by ring
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg ρ), Real.sqrt_mul (sq_nonneg ρ),
      Real.sqrt_sq hρ.le]
  rw [hx, ht, mul_add]

private lemma contDiffAt_rescale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} {t₀ s ρ : ℝ} {k : WithTop ℕ∞}
    (hu : ContDiffAt ℝ k (uncurry u) (x₀ + ρ • y, t₀ + ρ ^ 2 * s)) :
    ContDiffAt ℝ k (uncurry fun w τ ↦ u (x₀ + ρ • w) (t₀ + ρ ^ 2 * τ)) (y, s) := by
  have h1 : ContDiffAt ℝ k
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ x₀ + ρ • z.1) (y, s) :=
    contDiffAt_const.add (contDiffAt_fst.const_smul ρ)
  have h2 : ContDiffAt ℝ k
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ t₀ + ρ ^ 2 * z.2) (y, s) :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)
  exact hu.comp (y, s) (h1.prodMk h2)

private lemma hasFDerivAt_affine_space (x₀ y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ x₀ + ρ • w)
      (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
  ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul ρ).const_add x₀

private lemma fderiv_rescale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} {t₀ s ρ : ℝ}
    (hu : DifferentiableAt ℝ (fun w ↦ u w (t₀ + ρ ^ 2 * s)) (x₀ + ρ • y)) :
    fderiv ℝ (fun w ↦ u (x₀ + ρ • w) (t₀ + ρ ^ 2 * s)) y =
      ρ • fderiv ℝ (fun w ↦ u w (t₀ + ρ ^ 2 * s)) (x₀ + ρ • y) := by
  have hcomp := hu.hasFDerivAt.comp y (hasFDerivAt_affine_space x₀ y ρ)
  change fderiv ℝ ((fun w ↦ u w (t₀ + ρ ^ 2 * s)) ∘ fun w ↦ x₀ + ρ • w) y = _
  rw [hcomp.fderiv]
  ext v
  simp

private lemma fderiv_fderiv_rescale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} {t₀ s ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun w ↦ u w (t₀ + ρ ^ 2 * s)) (x₀ + ρ • y)) :
    fderiv ℝ (fderiv ℝ (fun w ↦ u (x₀ + ρ • w) (t₀ + ρ ^ 2 * s))) y =
      (ρ ^ 2) • fderiv ℝ
        (fderiv ℝ (fun w ↦ u w (t₀ + ρ ^ 2 * s))) (x₀ + ρ • y) := by
  have hev_u : ∀ᶠ w in 𝓝 (x₀ + ρ • y),
      DifferentiableAt ℝ (fun z ↦ u z (t₀ + ρ ^ 2 * s)) w :=
    (hu.eventually (by decide)).mono fun w hw ↦ hw.differentiableAt (by decide)
  have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) ↦ x₀ + ρ • w) y :=
    (hasFDerivAt_affine_space x₀ y ρ).continuousAt
  have heq : fderiv ℝ (fun w ↦ u (x₀ + ρ • w) (t₀ + ρ ^ 2 * s)) =ᶠ[𝓝 y]
      fun w ↦ ρ • fderiv ℝ (fun z ↦ u z (t₀ + ρ ^ 2 * s)) (x₀ + ρ • w) :=
    (hcont.eventually hev_u).mono fun w hw ↦ fderiv_rescale hw
  rw [heq.fderiv_eq]
  have hfd : DifferentiableAt ℝ
      (fderiv ℝ (fun z ↦ u z (t₀ + ρ ^ 2 * s))) (x₀ + ρ • y) :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hcomp := (hfd.hasFDerivAt.comp y (hasFDerivAt_affine_space x₀ y ρ)).const_smul ρ
  change fderiv ℝ
    (ρ • ((fderiv ℝ fun z ↦ u z (t₀ + ρ ^ 2 * s)) ∘ fun w ↦ x₀ + ρ • w)) y = _
  rw [hcomp.fderiv]
  ext v₁ v₂
  simp [sq, mul_assoc]

private lemma deriv_rescale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} {t₀ s ρ : ℝ}
    (hu : DifferentiableAt ℝ (u (x₀ + ρ • y)) (t₀ + ρ ^ 2 * s)) :
    deriv (fun τ ↦ u (x₀ + ρ • y) (t₀ + ρ ^ 2 * τ)) s =
      ρ ^ 2 * deriv (u (x₀ + ρ • y)) (t₀ + ρ ^ 2 * s) := by
  have hline : HasDerivAt (fun τ : ℝ ↦ t₀ + ρ ^ 2 * τ) (ρ ^ 2) s := by
    simpa using ((hasDerivAt_id s).const_mul (ρ ^ 2)).const_add t₀
  have hcomp := hu.hasDerivAt.comp s hline
  change deriv (u (x₀ + ρ • y) ∘ fun τ ↦ t₀ + ρ ^ 2 * τ) s = _
  rw [hcomp.deriv]; ring

/-- Common rescaling of linear parabolic coefficients, RHS, and PDE from `S_out` to `Q_dom`. -/
private lemma rescale_schauder_hyps {α : ℝ≥0} {ρ lam Lam M_c M_c' M₀ M_f H_f : ℝ}
    (hρ : 0 < ρ) (hα₁ : (α : ℝ) ≤ 1) (hMc : 0 ≤ M_c) (hM₀ : 0 ≤ M₀)
    (hMf : 0 ≤ M_f) (hHf : 0 ≤ H_f) (hMc'_le : (max 1 ρ) ^ 3 * M_c ≤ M_c')
    {Q_dom S_out : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hsub : ∀ z ∈ Q_dom, (x₀ + ρ • z.1, t₀ + ρ ^ 2 * z.2) ∈ S_out)
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ S_out, ContDiffAt ℝ 3 (uncurry u) z)
    (hellip : ∀ z ∈ S_out, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ∧
        ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2)
    (ha_h : ∀ i j, HolderBoundOn (α : ℝ) S_out M_c (a i j))
    (hb_h : ∀ i, HolderBoundOn (α : ℝ) S_out M_c (b i))
    (hc_h : HolderBoundOn (α : ℝ) S_out M_c c)
    (hpde : ∀ z ∈ S_out,
      deriv (u z.1) z.2 -
        ((∑ i, ∑ j, a i j z.1 z.2 * fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
         (∑ i, b i z.1 z.2 * fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1)) +
         c z.1 z.2 * u z.1 z.2) = f z.1 z.2)
    (hu_bd : ∀ z ∈ S_out, |u z.1 z.2| ≤ M₀)
    (hf_bd : ∀ z ∈ S_out, |f z.1 z.2| ≤ M_f)
    (hf_h : ∀ z₁ ∈ S_out, ∀ z₂ ∈ S_out,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ)) :
    let K := (max 1 ρ) ^ 3
    let a' : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun i j y s ↦ a i j (x₀ + ρ • y) (t₀ + ρ ^ 2 * s)
    let b' : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun i y s ↦ ρ * b i (x₀ + ρ • y) (t₀ + ρ ^ 2 * s)
    let c' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun y s ↦ ρ ^ 2 * c (x₀ + ρ • y) (t₀ + ρ ^ 2 * s)
    let f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun y s ↦ ρ ^ 2 * f (x₀ + ρ • y) (t₀ + ρ ^ 2 * s)
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun y s ↦ u (x₀ + ρ • y) (t₀ + ρ ^ 2 * s)
    (∀ z ∈ Q_dom, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a' i j z.1 z.2 * ξ i * ξ j ∧
        ∑ i, ∑ j, a' i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) ∧
    (∀ i j, ∀ z ∈ Q_dom, |a' i j z.1 z.2| ≤ M_c') ∧
    (∀ i j, ∀ z₁ ∈ Q_dom, ∀ z₂ ∈ Q_dom,
      |a' i j z₁.1 z₁.2 - a' i j z₂.1 z₂.2| ≤
        M_c' * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ i, ∀ z ∈ Q_dom, |b' i z.1 z.2| ≤ M_c') ∧
    (∀ i, ∀ z₁ ∈ Q_dom, ∀ z₂ ∈ Q_dom,
      |b' i z₁.1 z₁.2 - b' i z₂.1 z₂.2| ≤
        M_c' * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z ∈ Q_dom, |c' z.1 z.2| ≤ M_c') ∧
    (∀ z₁ ∈ Q_dom, ∀ z₂ ∈ Q_dom,
      |c' z₁.1 z₁.2 - c' z₂.1 z₂.2| ≤
        M_c' * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z ∈ Q_dom,
      deriv (v z.1) z.2 -
        ((∑ i, ∑ j, a' i j z.1 z.2 * fderiv ℝ (fderiv ℝ (fun y ↦ v y z.2)) z.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
         (∑ i, b' i z.1 z.2 * fderiv ℝ (fun y ↦ v y z.2) z.1 (EuclideanSpace.single i 1)) +
         c' z.1 z.2 * v z.1 z.2) = f' z.1 z.2) ∧
    (∀ z ∈ Q_dom, |v z.1 z.2| ≤ K * M₀) ∧
    (∀ z ∈ Q_dom, |f' z.1 z.2| ≤ K * M_f) ∧
    (∀ z₁ ∈ Q_dom, ∀ z₂ ∈ Q_dom,
      |f' z₁.1 z₁.2 - f' z₂.1 z₂.2| ≤
        K * H_f * parabolicDist z₁ z₂ ^ (α : ℝ)) := by
  let K : ℝ := (max 1 ρ) ^ 3
  have hK1 : 1 ≤ K := one_le_pow₀ (le_max_left 1 ρ)
  have hρ_pow : ∀ e : ℝ, 0 ≤ e → e ≤ 3 → ρ ^ e ≤ K := fun e h0 h3 ↦
    rpow_le_max_one_cube hρ h0 h3
  have hα0 : (0 : ℝ) ≤ (α : ℝ) := α.coe_nonneg
  have hρ1 : ρ ≤ K := by simpa using hρ_pow 1 zero_le_one (by norm_num)
  have hρ2 : ρ ^ 2 ≤ K := by simpa using hρ_pow 2 (by norm_num) (by norm_num)
  have hρα : ρ ^ (α : ℝ) ≤ K := hρ_pow (α : ℝ) hα0 (by linarith)
  have hρ1α : ρ ^ (1 + (α : ℝ)) ≤ K := hρ_pow _ (by linarith) (by linarith)
  have hρ2α : ρ ^ (2 + (α : ℝ)) ≤ K := hρ_pow _ (by linarith) (by linarith)
  refine ⟨fun z hz ξ ↦ hellip _ (hsub z hz) ξ,
    fun i j z hz ↦ ((ha_h i j).2.1 _ (hsub z hz)).trans
      ((le_mul_of_one_le_left hMc hK1).trans hMc'_le),
    fun i j z₁ h1' z₂ h2' ↦ ?_,
    fun i z hz ↦ ?_,
    fun i z₁ h1' z₂ h2' ↦ ?_,
    fun z hz ↦ ?_,
    fun z₁ h1' z₂ h2' ↦ ?_,
    fun z hz ↦ ?_,
    fun z hz ↦ (hu_bd _ (hsub z hz)).trans (le_mul_of_one_le_left hM₀ hK1),
    fun z hz ↦ ?_,
    fun z₁ h1' z₂ h2' ↦ ?_⟩
  · have h := (ha_h i j).2.2 _ (hsub z₁ h1') _ (hsub z₂ h2')
    rw [parabolicDist_rescale hρ, Real.mul_rpow hρ.le (parabolicDist_nonneg _ _)] at h
    have h' : M_c * ρ ^ (α : ℝ) ≤ M_c' :=
      (mul_comm M_c _ ▸ mul_le_mul_of_nonneg_right hρα hMc).trans hMc'_le
    exact h.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  · change |ρ * b i _ _| ≤ M_c'
    rw [abs_mul, abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left ((hb_h i).2.1 _ (hsub z hz)) hρ.le).trans
      ((mul_le_mul_of_nonneg_right hρ1 hMc).trans hMc'_le)
  · change |ρ * b i _ _ - ρ * b i _ _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hρ]
    have h := (hb_h i).2.2 _ (hsub z₁ h1') _ (hsub z₂ h2')
    rw [parabolicDist_rescale hρ, Real.mul_rpow hρ.le (parabolicDist_nonneg _ _)] at h
    calc ρ * |b i _ _ - b i _ _|
        ≤ ρ * (M_c * (ρ ^ (α : ℝ) * parabolicDist z₁ z₂ ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left h hρ.le
      _ = (ρ ^ (1 + (α : ℝ)) * M_c) * parabolicDist z₁ z₂ ^ (α : ℝ) := by
          rw [Real.rpow_add hρ, Real.rpow_one]; ring
      _ ≤ M_c' * parabolicDist z₁ z₂ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hρ1α hMc).trans hMc'_le)
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  · change |ρ ^ 2 * c _ _| ≤ M_c'
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    exact (mul_le_mul_of_nonneg_left (hc_h.2.1 _ (hsub z hz)) (sq_nonneg ρ)).trans
      ((mul_le_mul_of_nonneg_right hρ2 hMc).trans hMc'_le)
  · change |ρ ^ 2 * c _ _ - ρ ^ 2 * c _ _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    have h := hc_h.2.2 _ (hsub z₁ h1') _ (hsub z₂ h2')
    rw [parabolicDist_rescale hρ, Real.mul_rpow hρ.le (parabolicDist_nonneg _ _)] at h
    calc ρ ^ 2 * |c _ _ - c _ _|
        ≤ ρ ^ 2 * (M_c * (ρ ^ (α : ℝ) * parabolicDist z₁ z₂ ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg ρ)
      _ = (ρ ^ (2 + (α : ℝ)) * M_c) * parabolicDist z₁ z₂ ^ (α : ℝ) := by
          rw [Real.rpow_add hρ, Real.rpow_two]; ring
      _ ≤ M_c' * parabolicDist z₁ z₂ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hρ2α hMc).trans hMc'_le)
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  · have hmem := hsub z hz
    have hcd := hu_cd _ hmem
    have hcd_x : ContDiffAt ℝ 2 (fun y ↦ u y (t₀ + ρ ^ 2 * z.2)) (x₀ + ρ • z.1) :=
      (contDiffAt_space_of_uncurry hcd).of_le (by decide)
    have hdiff_t : DifferentiableAt ℝ (u (x₀ + ρ • z.1)) (t₀ + ρ ^ 2 * z.2) :=
      (contDiffAt_time_of_uncurry hcd).differentiableAt (by decide)
    have hdt := deriv_rescale (u := u) (x₀ := x₀) (y := z.1) (t₀ := t₀) (s := z.2)
      (ρ := ρ) hdiff_t
    have hdx := fderiv_rescale (u := u) (x₀ := x₀) (y := z.1) (t₀ := t₀) (s := z.2)
      (ρ := ρ) (hcd_x.differentiableAt (by decide))
    have hdxx := fderiv_fderiv_rescale (u := u) (x₀ := x₀) (y := z.1) (t₀ := t₀) (s := z.2)
      (ρ := ρ) hcd_x
    have hp := hpde _ hmem
    dsimp only
    rw [hdt, hdx, hdxx]
    have hsum1 : (∑ i, ∑ j, a i j (x₀ + ρ • z.1) (t₀ + ρ ^ 2 * z.2) *
          ((ρ ^ 2 • fderiv ℝ (fderiv ℝ (fun y ↦ u y (t₀ + ρ ^ 2 * z.2)))
              (x₀ + ρ • z.1))
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
        ρ ^ 2 * ∑ i, ∑ j, a i j (x₀ + ρ • z.1) (t₀ + ρ ^ 2 * z.2) *
          fderiv ℝ (fderiv ℝ (fun y ↦ u y (t₀ + ρ ^ 2 * z.2))) (x₀ + ρ • z.1)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [smul_apply, smul_eq_mul]; ring
    have hsum2 : (∑ i, (ρ * b i (x₀ + ρ • z.1) (t₀ + ρ ^ 2 * z.2)) *
          ((ρ • fderiv ℝ (fun y ↦ u y (t₀ + ρ ^ 2 * z.2)) (x₀ + ρ • z.1))
            (EuclideanSpace.single i 1))) =
        ρ ^ 2 * ∑ i, b i (x₀ + ρ • z.1) (t₀ + ρ ^ 2 * z.2) *
          fderiv ℝ (fun y ↦ u y (t₀ + ρ ^ 2 * z.2)) (x₀ + ρ • z.1)
            (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_apply, smul_eq_mul]; ring
    rw [hsum1, hsum2, ← hp]; ring
  · change |ρ ^ 2 * f _ _| ≤ K * M_f
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    exact (mul_le_mul_of_nonneg_left (hf_bd _ (hsub z hz)) (sq_nonneg ρ)).trans
      (mul_le_mul_of_nonneg_right hρ2 hMf)
  · change |ρ ^ 2 * f _ _ - ρ ^ 2 * f _ _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    have h := hf_h _ (hsub z₁ h1') _ (hsub z₂ h2')
    rw [parabolicDist_rescale hρ, Real.mul_rpow hρ.le (parabolicDist_nonneg _ _)] at h
    calc ρ ^ 2 * |f _ _ - f _ _|
        ≤ ρ ^ 2 * (H_f * (ρ ^ (α : ℝ) * parabolicDist z₁ z₂ ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg ρ)
      _ = (ρ ^ (2 + (α : ℝ)) * H_f) * parabolicDist z₁ z₂ ^ (α : ℝ) := by
          rw [Real.rpow_add hρ, Real.rpow_two]; ring
      _ ≤ (K * H_f) * parabolicDist z₁ z₂ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ2α hHf)
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)

private def C2AlphaBound (α B : ℝ) (S : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ z ∈ S, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B) ∧
  (∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B) ∧
  (∀ z ∈ S, |deriv (u z.1) z.2| ≤ B) ∧
  (∀ z₁ ∈ S, ∀ z₂ ∈ S,
    ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
      B * parabolicDist z₁ z₂ ^ α) ∧
  (∀ z₁ ∈ S, ∀ z₂ ∈ S,
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
      fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
      B * parabolicDist z₁ z₂ ^ α) ∧
  (∀ z₁ ∈ S, ∀ z₂ ∈ S,
    |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ B * parabolicDist z₁ z₂ ^ α)

private lemma c2AlphaBound_mono_const {α B B' : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h : C2AlphaBound α B S u) (hle : B ≤ B') : C2AlphaBound α B' S u :=
  ⟨fun z hz ↦ (h.1 z hz).trans hle,
   fun z hz ↦ (h.2.1 z hz).trans hle,
   fun z hz ↦ (h.2.2.1 z hz).trans hle,
   fun z₁ h1 z₂ h2 ↦ (h.2.2.2.1 z₁ h1 z₂ h2).trans
     (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)),
   fun z₁ h1 z₂ h2 ↦ (h.2.2.2.2.1 z₁ h1 z₂ h2).trans
     (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)),
   fun z₁ h1 z₂ h2 ↦ (h.2.2.2.2.2 z₁ h1 z₂ h2).trans
     (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))⟩

private lemma unscale_c2_pointwise {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {x₀ y : EuclideanSpace ℝ (Fin n)} {t₀ s ρ α B K_inv : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hKinv : (max 1 ρ⁻¹) ^ 3 ≤ K_inv)
    (hz : (x₀ + ρ • y, t₀ + ρ ^ 2 * s) = z)
    (hu : ContDiffAt ℝ 3 (uncurry u) z)
    (hy : (y, s) ∈ S)
    (hres : C2AlphaBound α B S (fun w τ ↦ u (x₀ + ρ • w) (t₀ + ρ ^ 2 * τ))) :
    ‖fderiv ℝ (fun w ↦ u w z.2) z.1‖ ≤ K_inv * B ∧
    ‖fderiv ℝ (fderiv ℝ (fun w ↦ u w z.2)) z.1‖ ≤ K_inv * B ∧
    |deriv (u z.1) z.2| ≤ K_inv * B := by
  subst hz
  have h1 := hres.1 (y, s) hy
  have h2 := hres.2.1 (y, s) hy
  have h3 := hres.2.2.1 (y, s) hy
  have hcd_x : ContDiffAt ℝ 2 (fun w ↦ u w (t₀ + ρ ^ 2 * s)) (x₀ + ρ • y) :=
    (contDiffAt_space_of_uncurry hu).of_le (by decide)
  have hdiff_t : DifferentiableAt ℝ (u (x₀ + ρ • y)) (t₀ + ρ ^ 2 * s) :=
    (contDiffAt_time_of_uncurry hu).differentiableAt (by decide)
  have hinv1 : ρ⁻¹ ≤ K_inv := by
    have h := rpow_le_max_one_cube (inv_pos.mpr hρ) zero_le_one (by norm_num)
    rw [Real.rpow_one] at h; exact h.trans hKinv
  have hinv2 : (ρ ^ 2)⁻¹ ≤ K_inv := by
    rw [← inv_pow]
    have h := rpow_le_max_one_cube (inv_pos.mpr hρ) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
    rw [Real.rpow_two] at h; exact h.trans hKinv
  refine ⟨?_, ?_, ?_⟩
  · rw [fderiv_rescale (hcd_x.differentiableAt (by decide)), norm_smul,
      Real.norm_of_nonneg hρ.le] at h1
    have hle := (le_inv_mul_iff₀ hρ).mpr h1
    exact hle.trans (mul_le_mul_of_nonneg_right hinv1 hB)
  · rw [fderiv_fderiv_rescale hcd_x, norm_smul, Real.norm_of_nonneg (sq_nonneg ρ)] at h2
    have hle := (le_inv_mul_iff₀ (sq_pos_of_pos hρ)).mpr h2
    exact hle.trans (mul_le_mul_of_nonneg_right hinv2 hB)
  · rw [deriv_rescale hdiff_t, abs_mul, abs_of_nonneg (sq_nonneg ρ)] at h3
    have hle := (le_inv_mul_iff₀ (sq_pos_of_pos hρ)).mpr h3
    exact hle.trans (mul_le_mul_of_nonneg_right hinv2 hB)

private lemma unscale_c2_holder {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {x₀ y₁ y₂ : EuclideanSpace ℝ (Fin n)} {t₀ s₁ s₂ ρ α B K_inv : ℝ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ}
    (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hB : 0 ≤ B)
    (hKinv : (max 1 ρ⁻¹) ^ 3 ≤ K_inv)
    (hz₁ : (x₀ + ρ • y₁, t₀ + ρ ^ 2 * s₁) = z₁)
    (hz₂ : (x₀ + ρ • y₂, t₀ + ρ ^ 2 * s₂) = z₂)
    (hu₁ : ContDiffAt ℝ 3 (uncurry u) z₁) (hu₂ : ContDiffAt ℝ 3 (uncurry u) z₂)
    (hy₁ : (y₁, s₁) ∈ S) (hy₂ : (y₂, s₂) ∈ S)
    (hres : C2AlphaBound α B S (fun w τ ↦ u (x₀ + ρ • w) (t₀ + ρ ^ 2 * τ))) :
    ‖fderiv ℝ (fun w ↦ u w z₁.2) z₁.1 - fderiv ℝ (fun w ↦ u w z₂.2) z₂.1‖ ≤
      K_inv * B * parabolicDist z₁ z₂ ^ α ∧
    ‖fderiv ℝ (fderiv ℝ (fun w ↦ u w z₁.2)) z₁.1 -
      fderiv ℝ (fderiv ℝ (fun w ↦ u w z₂.2)) z₂.1‖ ≤
      K_inv * B * parabolicDist z₁ z₂ ^ α ∧
    |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
      K_inv * B * parabolicDist z₁ z₂ ^ α := by
  subst hz₁; subst hz₂
  have h1 := hres.2.2.2.1 (y₁, s₁) hy₁ (y₂, s₂) hy₂
  have h2 := hres.2.2.2.2.1 (y₁, s₁) hy₁ (y₂, s₂) hy₂
  have h3 := hres.2.2.2.2.2 (y₁, s₁) hy₁ (y₂, s₂) hy₂
  have hcd₁ : ContDiffAt ℝ 2 (fun w ↦ u w (t₀ + ρ ^ 2 * s₁)) (x₀ + ρ • y₁) :=
    (contDiffAt_space_of_uncurry hu₁).of_le (by decide)
  have hcd₂ : ContDiffAt ℝ 2 (fun w ↦ u w (t₀ + ρ ^ 2 * s₂)) (x₀ + ρ • y₂) :=
    (contDiffAt_space_of_uncurry hu₂).of_le (by decide)
  have hdt₁ : DifferentiableAt ℝ (u (x₀ + ρ • y₁)) (t₀ + ρ ^ 2 * s₁) :=
    (contDiffAt_time_of_uncurry hu₁).differentiableAt (by decide)
  have hdt₂ : DifferentiableAt ℝ (u (x₀ + ρ • y₂)) (t₀ + ρ ^ 2 * s₂) :=
    (contDiffAt_time_of_uncurry hu₂).differentiableAt (by decide)
  have hpd : parabolicDist (y₁, s₁) (y₂, s₂) ^ α =
      ρ⁻¹ ^ α * parabolicDist (x₀ + ρ • y₁, t₀ + ρ ^ 2 * s₁)
        (x₀ + ρ • y₂, t₀ + ρ ^ 2 * s₂) ^ α := by
    have heq : parabolicDist (y₁, s₁) (y₂, s₂) =
        ρ⁻¹ * parabolicDist (x₀ + ρ • y₁, t₀ + ρ ^ 2 * s₁)
          (x₀ + ρ • y₂, t₀ + ρ ^ 2 * s₂) := by
      have hsc := parabolicDist_rescale (x₀ := x₀) (t₀ := t₀) hρ (y₁, s₁) (y₂, s₂)
      dsimp only at hsc
      rw [hsc, inv_mul_cancel_left₀ hρ.ne']
    rw [heq, Real.mul_rpow (inv_nonneg.mpr hρ.le) (parabolicDist_nonneg _ _)]
  have hinv1α : ρ⁻¹ * ρ⁻¹ ^ α ≤ K_inv := by
    have heq : ρ⁻¹ * ρ⁻¹ ^ α = (ρ⁻¹) ^ (1 + α) := by
      rw [Real.rpow_add (inv_pos.mpr hρ), Real.rpow_one]
    rw [heq]
    exact (rpow_le_max_one_cube (inv_pos.mpr hρ) (by linarith) (by linarith)).trans hKinv
  have hinv2α : (ρ ^ 2)⁻¹ * ρ⁻¹ ^ α ≤ K_inv := by
    have heq : (ρ ^ 2)⁻¹ * ρ⁻¹ ^ α = (ρ⁻¹) ^ (2 + α) := by
      rw [Real.rpow_add (inv_pos.mpr hρ), Real.rpow_two, inv_pow]
    rw [heq]
    exact (rpow_le_max_one_cube (inv_pos.mpr hρ) (by linarith) (by linarith)).trans hKinv
  have hdα_nn : 0 ≤ parabolicDist (x₀ + ρ • y₁, t₀ + ρ ^ 2 * s₁)
      (x₀ + ρ • y₂, t₀ + ρ ^ 2 * s₂) ^ α :=
    Real.rpow_nonneg (parabolicDist_nonneg _ _) _
  refine ⟨?_, ?_, ?_⟩
  · rw [fderiv_rescale (hcd₁.differentiableAt (by decide)),
      fderiv_rescale (hcd₂.differentiableAt (by decide)), ← smul_sub, norm_smul,
      Real.norm_of_nonneg hρ.le, hpd] at h1
    have hle := (le_inv_mul_iff₀ hρ).mpr h1
    calc _ ≤ (ρ⁻¹ * ρ⁻¹ ^ α) * B * parabolicDist _ _ ^ α := by linarith
      _ ≤ K_inv * B * parabolicDist _ _ ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv1α hB) hdα_nn
  · rw [fderiv_fderiv_rescale hcd₁, fderiv_fderiv_rescale hcd₂, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (sq_nonneg ρ), hpd] at h2
    have hle := (le_inv_mul_iff₀ (sq_pos_of_pos hρ)).mpr h2
    calc _ ≤ ((ρ ^ 2)⁻¹ * ρ⁻¹ ^ α) * B * parabolicDist _ _ ^ α := by linarith
      _ ≤ K_inv * B * parabolicDist _ _ ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv2α hB) hdα_nn
  · rw [deriv_rescale hdt₁, deriv_rescale hdt₂, ← mul_sub, abs_mul,
      abs_of_nonneg (sq_nonneg ρ), hpd] at h3
    have hle := (le_inv_mul_iff₀ (sq_pos_of_pos hρ)).mpr h3
    calc _ ≤ ((ρ ^ 2)⁻¹ * ρ⁻¹ ^ α) * B * parabolicDist _ _ ^ α := by linarith
      _ ≤ K_inv * B * parabolicDist _ _ ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv2α hB) hdα_nn

private lemma far_pair_holder {α δ B d v : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hfar : δ ≤ d) (hv : v ≤ 2 * B) :
    v ≤ (2 / δ ^ α) * B * d ^ α := by
  have hδp : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have hpow : δ ^ α ≤ d ^ α := Real.rpow_le_rpow hδ.le hfar hα
  calc v ≤ 2 * B := hv
    _ = (2 / δ ^ α) * B * δ ^ α := by field_simp [hδp.ne']
    _ ≤ (2 / δ ^ α) * B * d ^ α := mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma assemble_interior_c2_holder {r_in r_out ρ α B₀ K_inv M_far : ℝ}
    (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hB₀ : 0 ≤ B₀)
    (hKinv : (max 1 ρ⁻¹) ^ 3 ≤ K_inv) (hMfar1 : 1 ≤ M_far)
    (hMfar2 : 2 / (ρ / 16) ^ α ≤ M_far)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ parCyl r_out, ContDiffAt ℝ 3 (uncurry u) z)
    (hsub : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}, (x₀, t₀) ∈ parCyl r_in →
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
        (x₀ + ρ • z.1, t₀ + ρ ^ 2 * z.2) ∈ parCyl r_out)
    (hres : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}, (x₀, t₀) ∈ parCyl r_in →
      C2AlphaBound α B₀ (closedBall 0 (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0)
        (fun y s ↦ u (x₀ + ρ • y) (t₀ + ρ ^ 2 * s))) :
    C2AlphaBound α (M_far * (K_inv * B₀)) (parCyl r_in) u := by
  have hKinv_nn : 0 ≤ K_inv :=
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) 3).trans hKinv
  have hkb_nn : 0 ≤ K_inv * B₀ := mul_nonneg hKinv_nn hB₀
  have hKB_le : K_inv * B₀ ≤ M_far * (K_inv * B₀) := le_mul_of_one_le_left hkb_nn hMfar1
  let δ : ℝ := ρ / 16
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hpt : ∀ z ∈ parCyl r_in,
      ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ K_inv * B₀ ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ K_inv * B₀ ∧
      |deriv (u z.1) z.2| ≤ K_inv * B₀ := fun z hz ↦ by
    have h0 : ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0 :=
      ⟨mem_closedBall_zero_iff.mpr (by norm_num), by norm_num, le_rfl⟩
    have hz_eq : (z.1 + ρ • (0 : EuclideanSpace ℝ (Fin n)), z.2 + ρ ^ 2 * 0) = z := by
      ext <;> simp
    have hmem : z ∈ parCyl r_out := by
      have := hsub hz (0, 0) ⟨mem_ball_zero_iff.mpr (by norm_num), by norm_num, le_rfl⟩
      simpa using this
    exact unscale_c2_pointwise hρ hB₀ hKinv hz_eq (hu_cd z hmem) h0 (hres hz)
  have hpair : ∀ z₁ ∈ parCyl r_in, ∀ z₂ ∈ parCyl r_in,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        M_far * (K_inv * B₀) * parabolicDist z₁ z₂ ^ α ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        M_far * (K_inv * B₀) * parabolicDist z₁ z₂ ^ α ∧
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
        M_far * (K_inv * B₀) * parabolicDist z₁ z₂ ^ α := fun z₁ h1 z₂ h2 ↦ by
    have hdα_nn : 0 ≤ parabolicDist z₁ z₂ ^ α :=
      Real.rpow_nonneg (parabolicDist_nonneg _ _) _
    by_cases hfar : δ ≤ parabolicDist z₁ z₂
    · have hcoeff : (2 / δ ^ α) * (K_inv * B₀) ≤ M_far * (K_inv * B₀) :=
        mul_le_mul_of_nonneg_right hMfar2 hkb_nn
      refine ⟨?_, ?_, ?_⟩
      · exact (far_pair_holder hδ hα0 hkb_nn hfar ((norm_sub_le _ _).trans
          (by linarith [(hpt z₁ h1).1, (hpt z₂ h2).1]))).trans
            (mul_le_mul_of_nonneg_right hcoeff hdα_nn)
      · exact (far_pair_holder hδ hα0 hkb_nn hfar ((norm_sub_le _ _).trans
          (by linarith [(hpt z₁ h1).2.1, (hpt z₂ h2).2.1]))).trans
            (mul_le_mul_of_nonneg_right hcoeff hdα_nn)
      · exact (far_pair_holder hδ hα0 hkb_nn hfar ((abs_sub _ _).trans
          (by linarith [(hpt z₁ h1).2.2, (hpt z₂ h2).2.2]))).trans
            (mul_le_mul_of_nonneg_right hcoeff hdα_nn)
    · push Not at hfar
      let t₀ : ℝ := max z₁.2 z₂.2
      have ht₀_mem : (z₁.1, t₀) ∈ parCyl r_in :=
        ⟨h1.1, ⟨le_trans h1.2.1 (le_max_left _ _), max_le h1.2.2 h2.2.2⟩⟩
      let y₁ : EuclideanSpace ℝ (Fin n) := 0
      let y₂ : EuclideanSpace ℝ (Fin n) := ρ⁻¹ • (z₂.1 - z₁.1)
      let s₁ : ℝ := (z₁.2 - t₀) / ρ ^ 2
      let s₂ : ℝ := (z₂.2 - t₀) / ρ ^ 2
      have hdist_x : ‖z₂.1 - z₁.1‖ < δ := by
        have hle : ‖z₂.1 - z₁.1‖ ≤ parabolicDist z₁ z₂ := by
          rw [parabolicDist_def, norm_sub_rev]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
        exact hle.trans_lt hfar
      have hdist_t : |z₁.2 - z₂.2| ≤ δ ^ 2 := by
        have hle : Real.sqrt |z₁.2 - z₂.2| ≤ δ := by
          have : Real.sqrt |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ := by
            rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
          exact this.trans hfar.le
        calc |z₁.2 - z₂.2| = (Real.sqrt |z₁.2 - z₂.2|) ^ 2 :=
              (Real.sq_sqrt (abs_nonneg _)).symm
          _ ≤ δ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]) hle
      have hdiv : -(1 / 2 : ℝ) ^ 2 ≤ (-δ ^ 2) / ρ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hρ)]; dsimp only [δ]; nlinarith
      have hy₁_mem : (y₁, s₁) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ
          Icc (-(1 / 2 : ℝ) ^ 2) 0 := by
        refine ⟨mem_closedBall_zero_iff.mpr (by simp [y₁]), ⟨?_, ?_⟩⟩
        · have hs_lo : -δ ^ 2 ≤ z₁.2 - t₀ := by
            dsimp only [t₀]; cases le_total z₁.2 z₂.2 with
            | inl h => rw [max_eq_right h]; linarith [(abs_le.mp hdist_t).1]
            | inr h => rw [max_eq_left h]; linarith [sq_nonneg δ]
          exact hdiv.trans (div_le_div_of_nonneg_right hs_lo (sq_nonneg ρ))
        · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left _ _)) (sq_nonneg ρ)
      have hy₂_mem : (y₂, s₂) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ
          Icc (-(1 / 2 : ℝ) ^ 2) 0 := by
        refine ⟨mem_closedBall_zero_iff.mpr ?_, ⟨?_, ?_⟩⟩
        · dsimp only [y₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
          rw [inv_mul_le_iff₀ hρ]; dsimp only [δ] at hdist_x; linarith
        · have hs_lo : -δ ^ 2 ≤ z₂.2 - t₀ := by
            dsimp only [t₀]; cases le_total z₁.2 z₂.2 with
            | inl h => rw [max_eq_right h]; linarith [sq_nonneg δ]
            | inr h => rw [max_eq_left h]; linarith [(abs_le.mp hdist_t).2]
          exact hdiv.trans (div_le_div_of_nonneg_right hs_lo (sq_nonneg ρ))
        · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_right _ _)) (sq_nonneg ρ)
      have hz₁_eq : (z₁.1 + ρ • y₁, t₀ + ρ ^ 2 * s₁) = z₁ := by
        apply Prod.ext
        · simp [y₁]
        · dsimp only [s₁]; field_simp [hρ.ne']; ring
      have hz₂_eq : (z₁.1 + ρ • y₂, t₀ + ρ ^ 2 * s₂) = z₂ := by
        apply Prod.ext
        · dsimp only [y₂]; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel
        · dsimp only [s₂]; field_simp [hρ.ne']; ring
      have hcd₁ : ContDiffAt ℝ 3 (uncurry u) z₁ :=
        hu_cd z₁ (hz₁_eq ▸ hsub ht₀_mem (y₁, s₁)
          ⟨mem_ball_zero_iff.mpr
            ((mem_closedBall_zero_iff.mp hy₁_mem.1).trans_lt (by norm_num)),
            ⟨by linarith [hy₁_mem.2.1], hy₁_mem.2.2⟩⟩)
      have hcd₂ : ContDiffAt ℝ 3 (uncurry u) z₂ :=
        hu_cd z₂ (hz₂_eq ▸ hsub ht₀_mem (y₂, s₂)
          ⟨mem_ball_zero_iff.mpr
            ((mem_closedBall_zero_iff.mp hy₂_mem.1).trans_lt (by norm_num)),
            ⟨by linarith [hy₂_mem.2.1], hy₂_mem.2.2⟩⟩)
      have hun := unscale_c2_holder hρ hα0 hα1 hB₀ hKinv hz₁_eq hz₂_eq hcd₁ hcd₂
        hy₁_mem hy₂_mem (hres ht₀_mem)
      exact ⟨hun.1.trans (mul_le_mul_of_nonneg_right hKB_le hdα_nn),
        hun.2.1.trans (mul_le_mul_of_nonneg_right hKB_le hdα_nn),
        hun.2.2.trans (mul_le_mul_of_nonneg_right hKB_le hdα_nn)⟩
  exact ⟨fun z hz ↦ (hpt z hz).1.trans hKB_le,
    fun z hz ↦ (hpt z hz).2.1.trans hKB_le,
    fun z hz ↦ (hpt z hz).2.2.trans hKB_le,
    fun z₁ h1 z₂ h2 ↦ (hpair z₁ h1 z₂ h2).1,
    fun z₁ h1 z₂ h2 ↦ (hpair z₁ h1 z₂ h2).2.1,
    fun z₁ h1 z₂ h2 ↦ (hpair z₁ h1 z₂ h2).2.2⟩

private lemma assemble_halfSpace_c2_pt (hn : 0 < n)
    {r_in r_out ρ α B₀ K_inv : ℝ}
    (hρ : 0 < ρ) (hB₀ : 0 ≤ B₀) (hKinv : (max 1 (ρ / 4)⁻¹) ^ 3 ≤ K_inv)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ 3 (uncurry u) z)
    (hsub_int : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in →
      ρ / 4 ≤ x₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
        (x₀ + (ρ / 4) • z.1, t₀ + (ρ / 4) ^ 2 * z.2) ∈ halfParCyl hn r_out)
    (hsub_hs : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in →
      x₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 →
      ∀ z ∈ ((closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
          {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0),
        (x₀ + ρ • z.1, t₀ + ρ ^ 2 * z.2) ∈ halfParCyl hn r_out)
    (hres_int : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in →
      ρ / 4 ≤ x₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
      C2AlphaBound α B₀ (closedBall 0 (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0)
        (fun y s ↦ u (x₀ + (ρ / 4) • y) (t₀ + (ρ / 4) ^ 2 * s)))
    (hres_hs : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in →
      x₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 →
      C2AlphaBound α B₀
        ((closedBall 0 (1 / 2) ∩ {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ
          Icc (-(1 / 2 : ℝ) ^ 2) 0)
        (fun y s ↦ u (x₀ + ρ • y) (t₀ + ρ ^ 2 * s))) :
    ∀ z ∈ halfParCyl hn r_in,
      ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ K_inv * B₀ ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ K_inv * B₀ ∧
      |deriv (u z.1) z.2| ≤ K_inv * B₀ := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hilast_eq : lastIdx hn = i_last := Fin.ext (lastIdx_val hn)
  have hρ' : 0 < ρ / 4 := by positivity
  have hKinv_ρ : (max 1 ρ⁻¹) ^ 3 ≤ K_inv := by
    have hinv : ρ⁻¹ ≤ (ρ / 4)⁻¹ := (inv_le_inv₀ hρ hρ').mpr (by linarith)
    exact (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
      (max_le_max_left 1 hinv) 3).trans hKinv
  intro z hz
  by_cases hdist : ρ / 4 ≤ z.1 i_last
  · have h0 : ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0 :=
      ⟨mem_closedBall_zero_iff.mpr (by norm_num), by norm_num, le_rfl⟩
    have hz_eq : (z.1 + (ρ / 4) • (0 : EuclideanSpace ℝ (Fin n)),
        z.2 + (ρ / 4) ^ 2 * 0) = z := by ext <;> simp
    have hmem : z ∈ halfParCyl hn r_out := by
      have := hsub_int hz hdist (0, 0)
        ⟨mem_ball_zero_iff.mpr (by norm_num), by norm_num, le_rfl⟩
      simpa using this
    exact unscale_c2_pointwise hρ' hB₀ hKinv hz_eq (hu_cd z hmem) h0 (hres_int hz hdist)
  · push Not at hdist
    let x_b : EuclideanSpace ℝ (Fin n) := projTang hn z.1
    have hxb_last : x_b i_last = 0 := by
      dsimp only [x_b]; rw [← hilast_eq]; exact projTang_last hn z.1
    have hxb_mem : (x_b, z.2) ∈ halfParCyl hn r_in :=
      ⟨⟨mem_closedBall_zero_iff.mpr ((norm_projTang_le hn z.1).trans
          (mem_closedBall_zero_iff.mp hz.1.1)),
        by change 0 ≤ x_b i_last; rw [hxb_last]⟩, hz.2⟩
    let y : EuclideanSpace ℝ (Fin n) := ρ⁻¹ • (z.1 - x_b)
    have hy_norm : ‖y‖ ≤ 1 / 2 := by
      dsimp only [y, x_b]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), norm_sub_projTang hn z.1,
        abs_of_nonneg hz.1.2, inv_mul_le_iff₀ hρ]
      linarith
    have hy_last : 0 ≤ y i_last := by
      change 0 ≤ ρ⁻¹ * (z.1 i_last - x_b i_last)
      rw [hxb_last, sub_zero]; exact mul_nonneg (inv_nonneg.mpr hρ.le) hz.1.2
    have hy_mem : (y, (0 : ℝ)) ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩
        {x | 0 ≤ x i_last}) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0 :=
      ⟨⟨mem_closedBall_zero_iff.mpr hy_norm, hy_last⟩, by norm_num, le_rfl⟩
    have hzeq : (x_b + ρ • y, z.2 + ρ ^ 2 * 0) = z := by
      apply Prod.ext
      · dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel
      · ring
    have hcd : ContDiffAt ℝ 3 (uncurry u) z :=
      hu_cd z (hzeq ▸ hsub_hs hxb_mem hxb_last (y, 0)
        ⟨⟨mem_closedBall_zero_iff.mpr (hy_norm.trans (by norm_num)), hy_last⟩,
          by norm_num, le_rfl⟩)
    exact unscale_c2_pointwise hρ hB₀ hKinv_ρ hzeq hcd hy_mem (hres_hs hxb_mem hxb_last)

private lemma assemble_halfSpace_c2_holder (hn : 0 < n)
    {r_in r_out ρ α B₀ K_inv M_far : ℝ}
    (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hB₀ : 0 ≤ B₀)
    (hKinv : (max 1 (ρ / 4)⁻¹) ^ 3 ≤ K_inv) (hMfar1 : 1 ≤ M_far)
    (hMfar2 : 2 / (ρ / 16) ^ α ≤ M_far)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ 3 (uncurry u) z)
    (hsub_int : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in →
      ρ / 4 ≤ x₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
        (x₀ + (ρ / 4) • z.1, t₀ + (ρ / 4) ^ 2 * z.2) ∈ halfParCyl hn r_out)
    (hsub_hs : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in →
      x₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 →
      ∀ z ∈ ((closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
          {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0),
        (x₀ + ρ • z.1, t₀ + ρ ^ 2 * z.2) ∈ halfParCyl hn r_out)
    (hres_int : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in →
      ρ / 4 ≤ x₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
      C2AlphaBound α B₀ (closedBall 0 (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0)
        (fun y s ↦ u (x₀ + (ρ / 4) • y) (t₀ + (ρ / 4) ^ 2 * s)))
    (hres_hs : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in →
      x₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 →
      C2AlphaBound α B₀
        ((closedBall 0 (1 / 2) ∩ {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ
          Icc (-(1 / 2 : ℝ) ^ 2) 0)
        (fun y s ↦ u (x₀ + ρ • y) (t₀ + ρ ^ 2 * s))) :
    C2AlphaBound α (M_far * (K_inv * B₀)) (halfParCyl hn r_in) u := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hilast_eq : lastIdx hn = i_last := Fin.ext (lastIdx_val hn)
  have hρ' : 0 < ρ / 4 := by positivity
  have hKinv_nn : 0 ≤ K_inv :=
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) 3).trans hKinv
  have hKinv_ρ : (max 1 ρ⁻¹) ^ 3 ≤ K_inv := by
    have hinv : ρ⁻¹ ≤ (ρ / 4)⁻¹ := (inv_le_inv₀ hρ hρ').mpr (by linarith)
    exact (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
      (max_le_max_left 1 hinv) 3).trans hKinv
  have hkb_nn : 0 ≤ K_inv * B₀ := mul_nonneg hKinv_nn hB₀
  have hKB_le : K_inv * B₀ ≤ M_far * (K_inv * B₀) := le_mul_of_one_le_left hkb_nn hMfar1
  let δ : ℝ := ρ / 16
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hpt := assemble_halfSpace_c2_pt hn hρ hB₀ hKinv hu_cd hsub_int hsub_hs hres_int hres_hs
  have hpair : ∀ z₁ ∈ halfParCyl hn r_in, ∀ z₂ ∈ halfParCyl hn r_in,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        M_far * (K_inv * B₀) * parabolicDist z₁ z₂ ^ α ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        M_far * (K_inv * B₀) * parabolicDist z₁ z₂ ^ α ∧
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
        M_far * (K_inv * B₀) * parabolicDist z₁ z₂ ^ α := fun z₁ h1 z₂ h2 ↦ by
    have hdα_nn : 0 ≤ parabolicDist z₁ z₂ ^ α :=
      Real.rpow_nonneg (parabolicDist_nonneg _ _) _
    by_cases hfar : δ ≤ parabolicDist z₁ z₂
    · have hcoeff : (2 / δ ^ α) * (K_inv * B₀) ≤ M_far * (K_inv * B₀) :=
        mul_le_mul_of_nonneg_right hMfar2 hkb_nn
      refine ⟨?_, ?_, ?_⟩
      · exact (far_pair_holder hδ hα0 hkb_nn hfar ((norm_sub_le _ _).trans
          (by linarith [(hpt z₁ h1).1, (hpt z₂ h2).1]))).trans
            (mul_le_mul_of_nonneg_right hcoeff hdα_nn)
      · exact (far_pair_holder hδ hα0 hkb_nn hfar ((norm_sub_le _ _).trans
          (by linarith [(hpt z₁ h1).2.1, (hpt z₂ h2).2.1]))).trans
            (mul_le_mul_of_nonneg_right hcoeff hdα_nn)
      · exact (far_pair_holder hδ hα0 hkb_nn hfar ((abs_sub _ _).trans
          (by linarith [(hpt z₁ h1).2.2, (hpt z₂ h2).2.2]))).trans
            (mul_le_mul_of_nonneg_right hcoeff hdα_nn)
    · push Not at hfar
      let t₀ : ℝ := max z₁.2 z₂.2
      have hdist_x : ‖z₂.1 - z₁.1‖ < δ := by
        have hle : ‖z₂.1 - z₁.1‖ ≤ parabolicDist z₁ z₂ := by
          rw [parabolicDist_def, norm_sub_rev]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
        exact hle.trans_lt hfar
      have hdist_t : |z₁.2 - z₂.2| ≤ δ ^ 2 := by
        have hle : Real.sqrt |z₁.2 - z₂.2| ≤ δ := by
          have : Real.sqrt |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ := by
            rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
          exact this.trans hfar.le
        calc |z₁.2 - z₂.2| = (Real.sqrt |z₁.2 - z₂.2|) ^ 2 :=
              (Real.sq_sqrt (abs_nonneg _)).symm
          _ ≤ δ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]) hle
      have hs1_lo : -δ ^ 2 ≤ z₁.2 - t₀ := by
        dsimp only [t₀]; cases le_total z₁.2 z₂.2 with
        | inl h => rw [max_eq_right h]; linarith [(abs_le.mp hdist_t).1]
        | inr h => rw [max_eq_left h]; linarith [sq_nonneg δ]
      have hs2_lo : -δ ^ 2 ≤ z₂.2 - t₀ := by
        dsimp only [t₀]; cases le_total z₁.2 z₂.2 with
        | inl h => rw [max_eq_right h]; linarith [sq_nonneg δ]
        | inr h => rw [max_eq_left h]; linarith [(abs_le.mp hdist_t).2]
      by_cases hdist : ρ / 4 ≤ z₁.1 i_last
      · have ht₀_mem : (z₁.1, t₀) ∈ halfParCyl hn r_in :=
          ⟨h1.1, ⟨le_trans h1.2.1 (le_max_left _ _), max_le h1.2.2 h2.2.2⟩⟩
        let y₁ : EuclideanSpace ℝ (Fin n) := 0
        let y₂ : EuclideanSpace ℝ (Fin n) := (ρ / 4)⁻¹ • (z₂.1 - z₁.1)
        let s₁ : ℝ := (z₁.2 - t₀) / (ρ / 4) ^ 2
        let s₂ : ℝ := (z₂.2 - t₀) / (ρ / 4) ^ 2
        have hdiv : -(1 / 2 : ℝ) ^ 2 ≤ (-δ ^ 2) / (ρ / 4) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hρ')]; dsimp only [δ]; nlinarith
        have hy₁_mem : (y₁, s₁) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ
            Icc (-(1 / 2 : ℝ) ^ 2) 0 :=
          ⟨mem_closedBall_zero_iff.mpr (by simp [y₁]),
            hdiv.trans (div_le_div_of_nonneg_right hs1_lo (sq_nonneg _)),
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left _ _)) (sq_nonneg _)⟩
        have hy₂_mem : (y₂, s₂) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ
            Icc (-(1 / 2 : ℝ) ^ 2) 0 := by
          refine ⟨mem_closedBall_zero_iff.mpr ?_,
            hdiv.trans (div_le_div_of_nonneg_right hs2_lo (sq_nonneg _)),
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_right _ _)) (sq_nonneg _)⟩
          dsimp only [y₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ'.le),
            inv_mul_le_iff₀ hρ']; dsimp only [δ] at hdist_x; linarith
        have hz₁_eq : (z₁.1 + (ρ / 4) • y₁, t₀ + (ρ / 4) ^ 2 * s₁) = z₁ := by
          apply Prod.ext
          · simp [y₁]
          · dsimp only [s₁]; field_simp [hρ'.ne']; ring
        have hz₂_eq : (z₁.1 + (ρ / 4) • y₂, t₀ + (ρ / 4) ^ 2 * s₂) = z₂ := by
          apply Prod.ext
          · dsimp only [y₂]; rw [smul_smul, mul_inv_cancel₀ hρ'.ne', one_smul]; abel
          · dsimp only [s₂]; field_simp [hρ'.ne']; ring
        have hcd₁ : ContDiffAt ℝ 3 (uncurry u) z₁ :=
          hu_cd z₁ (hz₁_eq ▸ hsub_int ht₀_mem hdist (y₁, s₁)
            ⟨mem_ball_zero_iff.mpr
              ((mem_closedBall_zero_iff.mp hy₁_mem.1).trans_lt (by norm_num)),
              ⟨by linarith [hy₁_mem.2.1], hy₁_mem.2.2⟩⟩)
        have hcd₂ : ContDiffAt ℝ 3 (uncurry u) z₂ :=
          hu_cd z₂ (hz₂_eq ▸ hsub_int ht₀_mem hdist (y₂, s₂)
            ⟨mem_ball_zero_iff.mpr
              ((mem_closedBall_zero_iff.mp hy₂_mem.1).trans_lt (by norm_num)),
              ⟨by linarith [hy₂_mem.2.1], hy₂_mem.2.2⟩⟩)
        have hun := unscale_c2_holder hρ' hα0 hα1 hB₀ hKinv hz₁_eq hz₂_eq hcd₁ hcd₂
          hy₁_mem hy₂_mem (hres_int ht₀_mem hdist)
        exact ⟨hun.1.trans (mul_le_mul_of_nonneg_right hKB_le hdα_nn),
          hun.2.1.trans (mul_le_mul_of_nonneg_right hKB_le hdα_nn),
          hun.2.2.trans (mul_le_mul_of_nonneg_right hKB_le hdα_nn)⟩
      · push Not at hdist
        let x_b : EuclideanSpace ℝ (Fin n) := projTang hn z₁.1
        have hxb_last : x_b i_last = 0 := by
          dsimp only [x_b]; rw [← hilast_eq]; exact projTang_last hn z₁.1
        have hxb_mem : (x_b, t₀) ∈ halfParCyl hn r_in :=
          ⟨⟨mem_closedBall_zero_iff.mpr ((norm_projTang_le hn z₁.1).trans
              (mem_closedBall_zero_iff.mp h1.1.1)),
            by change 0 ≤ x_b i_last; rw [hxb_last]⟩,
            ⟨le_trans h1.2.1 (le_max_left _ _), max_le h1.2.2 h2.2.2⟩⟩
        let y₁ : EuclideanSpace ℝ (Fin n) := ρ⁻¹ • (z₁.1 - x_b)
        let y₂ : EuclideanSpace ℝ (Fin n) := ρ⁻¹ • (z₂.1 - x_b)
        let s₁ : ℝ := (z₁.2 - t₀) / ρ ^ 2
        let s₂ : ℝ := (z₂.2 - t₀) / ρ ^ 2
        have hdiv : -(1 / 2 : ℝ) ^ 2 ≤ (-δ ^ 2) / ρ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hρ)]; dsimp only [δ]; nlinarith
        have hy₁_norm : ‖y₁‖ ≤ 1 / 2 := by
          dsimp only [y₁, x_b]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), norm_sub_projTang hn z₁.1,
            abs_of_nonneg h1.1.2, inv_mul_le_iff₀ hρ]
          linarith
        have hy₂_norm : ‖y₂‖ ≤ 1 / 2 := by
          dsimp only [y₂]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ]
          have htri : ‖z₂.1 - x_b‖ ≤ ‖z₂.1 - z₁.1‖ + ‖z₁.1 - x_b‖ := by
            have heq : z₂.1 - x_b = (z₂.1 - z₁.1) + (z₁.1 - x_b) := by abel
            rw [heq]; exact norm_add_le _ _
          have h1x : ‖z₁.1 - x_b‖ < ρ / 4 := by
            dsimp only [x_b]; rw [norm_sub_projTang hn z₁.1, abs_of_nonneg h1.1.2]; exact hdist
          dsimp only [δ] at hdist_x; linarith
        have hy₁_last : 0 ≤ y₁ i_last := by
          change 0 ≤ ρ⁻¹ * (z₁.1 i_last - x_b i_last)
          rw [hxb_last, sub_zero]; exact mul_nonneg (inv_nonneg.mpr hρ.le) h1.1.2
        have hy₂_last : 0 ≤ y₂ i_last := by
          change 0 ≤ ρ⁻¹ * (z₂.1 i_last - x_b i_last)
          rw [hxb_last, sub_zero]; exact mul_nonneg (inv_nonneg.mpr hρ.le) h2.1.2
        have hy₁_mem : (y₁, s₁) ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩
            {x | 0 ≤ x i_last}) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0 :=
          ⟨⟨mem_closedBall_zero_iff.mpr hy₁_norm, hy₁_last⟩,
            hdiv.trans (div_le_div_of_nonneg_right hs1_lo (sq_nonneg ρ)),
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_left _ _)) (sq_nonneg ρ)⟩
        have hy₂_mem : (y₂, s₂) ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∩
            {x | 0 ≤ x i_last}) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0 :=
          ⟨⟨mem_closedBall_zero_iff.mpr hy₂_norm, hy₂_last⟩,
            hdiv.trans (div_le_div_of_nonneg_right hs2_lo (sq_nonneg ρ)),
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_right _ _)) (sq_nonneg ρ)⟩
        have hz₁_eq : (x_b + ρ • y₁, t₀ + ρ ^ 2 * s₁) = z₁ := by
          apply Prod.ext
          · dsimp only [y₁]; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel
          · dsimp only [s₁]; field_simp [hρ.ne']; ring
        have hz₂_eq : (x_b + ρ • y₂, t₀ + ρ ^ 2 * s₂) = z₂ := by
          apply Prod.ext
          · dsimp only [y₂]; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel
          · dsimp only [s₂]; field_simp [hρ.ne']; ring
        have hcd₁ : ContDiffAt ℝ 3 (uncurry u) z₁ :=
          hu_cd z₁ (hz₁_eq ▸ hsub_hs hxb_mem hxb_last (y₁, s₁)
            ⟨⟨mem_closedBall_zero_iff.mpr (hy₁_norm.trans (by norm_num)), hy₁_last⟩,
              ⟨by linarith [hy₁_mem.2.1], hy₁_mem.2.2⟩⟩)
        have hcd₂ : ContDiffAt ℝ 3 (uncurry u) z₂ :=
          hu_cd z₂ (hz₂_eq ▸ hsub_hs hxb_mem hxb_last (y₂, s₂)
            ⟨⟨mem_closedBall_zero_iff.mpr (hy₂_norm.trans (by norm_num)), hy₂_last⟩,
              ⟨by linarith [hy₂_mem.2.1], hy₂_mem.2.2⟩⟩)
        have hun := unscale_c2_holder hρ hα0 hα1 hB₀ hKinv_ρ hz₁_eq hz₂_eq hcd₁ hcd₂
          hy₁_mem hy₂_mem (hres_hs hxb_mem hxb_last)
        exact ⟨hun.1.trans (mul_le_mul_of_nonneg_right hKB_le hdα_nn),
          hun.2.1.trans (mul_le_mul_of_nonneg_right hKB_le hdα_nn),
          hun.2.2.trans (mul_le_mul_of_nonneg_right hKB_le hdα_nn)⟩
  exact ⟨fun z hz ↦ (hpt z hz).1.trans hKB_le,
    fun z hz ↦ (hpt z hz).2.1.trans hKB_le,
    fun z hz ↦ (hpt z hz).2.2.trans hKB_le,
    fun z₁ h1 z₂ h2 ↦ (hpair z₁ h1 z₂ h2).1,
    fun z₁ h1 z₂ h2 ↦ (hpair z₁ h1 z₂ h2).2.1,
    fun z₁ h1 z₂ h2 ↦ (hpair z₁ h1 z₂ h2).2.2⟩

end ParabolicRescaling

/-! ### General-radii linear parabolic Schauder estimates -/

section GeneralRadiiSchauder

/-- **General-radii interior linear parabolic Schauder estimate** on `parCyl r_in ⊂ parCyl r_out`
for arbitrary `0 < r_in < r_out`. -/
theorem linear_schauder_interior_radii {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {r_in r_out lam Lam M_c : ℝ} (hr_in : 0 < r_in) (hr_lt : r_in < r_out)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM_c : 0 ≤ M_c) :
    ∃ C_S > 0,
      ∀ {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M₀ M_f H_f : ℝ},
        0 ≤ M₀ → 0 ≤ M_f → 0 ≤ H_f →
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ z ∈ parCyl r_out, ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ∧
            ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, HolderBoundOn (α : ℝ) (parCyl r_out) M_c (a i j)) →
        (∀ i, HolderBoundOn (α : ℝ) (parCyl r_out) M_c (b i)) →
        HolderBoundOn (α : ℝ) (parCyl r_out) M_c c →
        (∀ z ∈ parCyl r_out,
          deriv (u z.1) z.2 -
            ((∑ i, ∑ j, a i j z.1 z.2 * fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
             (∑ i, b i z.1 z.2 * fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1)) +
             c z.1 z.2 * u z.1 z.2) = f z.1 z.2) →
        (∀ z ∈ parCyl r_out, |u z.1 z.2| ≤ M₀) →
        (∀ z ∈ parCyl r_out, |f z.1 z.2| ≤ M_f) →
        (∀ z₁ ∈ parCyl r_out, ∀ z₂ ∈ parCyl r_out,
          |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        let B := C_S * (M₀ + M_f + H_f)
        (∀ z ∈ parCyl r_in, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B) ∧
        (∀ z ∈ parCyl r_in, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B) ∧
        (∀ z ∈ parCyl r_in, |deriv (u z.1) z.2| ≤ B) ∧
        (∀ z₁ ∈ parCyl r_in, ∀ z₂ ∈ parCyl r_in,
          ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 -
            fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ parCyl r_in, ∀ z₂ ∈ parCyl r_in,
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
            fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ parCyl r_in, ∀ z₂ ∈ parCyl r_in,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) := by
  let ρ : ℝ := (r_out - r_in) / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hα0 : (0 : ℝ) ≤ (α : ℝ) := α.coe_nonneg
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  let K : ℝ := (max 1 ρ) ^ 3
  let K_inv : ℝ := (max 1 ρ⁻¹) ^ 3
  have hK_pos : 0 < K := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) 3
  have hKinv_pos : 0 < K_inv := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) 3
  obtain ⟨C_int, hCint_pos, hint⟩ :=
    linear_parabolic_schauder_interior (n := n) hα hα1 hlam hLam
      (M_c := K * M_c) (mul_nonneg hK_pos.le hM_c)
  let M_far : ℝ := max 1 (2 / (ρ / 16) ^ (α : ℝ))
  let C_S : ℝ := M_far * (K_inv * C_int * K)
  refine ⟨C_S, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (mul_pos (mul_pos hKinv_pos hCint_pos) hK_pos),
    fun {a b c f u M₀ M_f H_f} hM₀ hMf hHf hu_cd hellip ha_h hb_h hc_h hpde hu_bd hf_bd
      hf_h ↦ ?_⟩
  let B₀ : ℝ := C_int * (K * (M₀ + M_f + H_f))
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg hCint_pos.le (mul_nonneg hK_pos.le (by linarith))
  have hsub_cyl : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ parCyl r_in →
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
        (x₀ + ρ • z.1, t₀ + ρ ^ 2 * z.2) ∈ parCyl r_out :=
    fun {x₀ t₀} h₀ z hz ↦ by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ⟨?_, ?_⟩⟩
    · have h1 : ‖x₀‖ ≤ r_in := mem_closedBall_zero_iff.mp h₀.1
      have h2 : ‖z.1‖ < 1 := mem_ball_zero_iff.mp hz.1
      calc ‖x₀ + ρ • z.1‖ ≤ ‖x₀‖ + ‖ρ • z.1‖ := norm_add_le _ _
        _ = ‖x₀‖ + ρ * ‖z.1‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
        _ ≤ r_in + ρ * 1 := add_le_add h1 (mul_le_mul_of_nonneg_left h2.le hρ.le)
        _ ≤ r_out := by dsimp only [ρ]; linarith
    · have ht1 : -r_in ^ 2 ≤ t₀ := h₀.2.1
      have hsq : ρ ^ 2 ≤ r_out ^ 2 - r_in ^ 2 := by dsimp only [ρ]; nlinarith
      nlinarith [hz.2.1, sq_nonneg ρ]
    · nlinarith [h₀.2.2, hz.2.2, sq_nonneg ρ]
  have hres_at : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ parCyl r_in →
      C2AlphaBound (α : ℝ) B₀ (closedBall 0 (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0)
        (fun y s ↦ u (x₀ + ρ • y) (t₀ + ρ ^ 2 * s)) := fun {x₀ t₀} h₀ ↦ by
    have hQ34 : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ×ˢ
        Icc (-(3 / 4 : ℝ) ^ 2) 0), (x₀ + ρ • z.1, t₀ + ρ ^ 2 * z.2) ∈ parCyl r_out :=
      fun z hz ↦ hsub_cyl h₀ z
        ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans_lt (by norm_num)),
          ⟨by linarith [hz.2.1], hz.2.2⟩⟩
    have hhyps := rescale_schauder_hyps hρ hα1' hM_c hM₀ hMf hHf le_rfl hQ34
      hu_cd hellip ha_h hb_h hc_h hpde hu_bd hf_bd hf_h
    have hres := hint (M₀ := K * M₀) (M_f := K * M_f) (H_f := K * H_f)
      (mul_nonneg hK_pos.le hM₀) (mul_nonneg hK_pos.le hMf) (mul_nonneg hK_pos.le hHf)
      (fun z hz ↦ contDiffAt_rescale (hu_cd _ (hsub_cyl h₀ z hz)))
      hhyps.1 hhyps.2.1 hhyps.2.2.1 hhyps.2.2.2.1 hhyps.2.2.2.2.1
      hhyps.2.2.2.2.2.1 hhyps.2.2.2.2.2.2.1
      (fun x hx t ht ↦ hhyps.2.2.2.2.2.2.2.1 (x, t) ⟨hx, ht⟩)
      hhyps.2.2.2.2.2.2.2.2.1 hhyps.2.2.2.2.2.2.2.2.2.1 hhyps.2.2.2.2.2.2.2.2.2.2
    have hBeq : C_int * (K * M₀ + K * M_f + K * H_f) = B₀ := by dsimp only [B₀]; ring
    exact c2AlphaBound_mono_const hres hBeq.le
  have hass := assemble_interior_c2_holder hρ hα0 hα1' hB₀_nn le_rfl
    (le_max_left _ _) (le_max_right _ _) hu_cd hsub_cyl hres_at
  have hBeq : M_far * (K_inv * B₀) = C_S * (M₀ + M_f + H_f) := by
    dsimp only [C_S, B₀]; ring
  exact c2AlphaBound_mono_const hass hBeq.le

/-- **General-radii half-space linear parabolic Schauder estimate** on
`halfParCyl hn r_in ⊂ halfParCyl hn r_out` for arbitrary `0 < r_in < r_out` and `u = 0` on
`{x_{n-1} = 0}`. -/
theorem linear_schauder_halfSpace_radii (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {r_in r_out lam Lam M_c : ℝ} (hr_in : 0 < r_in) (hr_lt : r_in < r_out)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM_c : 0 ≤ M_c) :
    ∃ C_S > 0,
      ∀ {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {M₀ M_f H_f : ℝ},
        0 ≤ M₀ → 0 ≤ M_f → 0 ≤ H_f →
        (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ z ∈ halfParCyl hn r_out,
          z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → u z.1 z.2 = 0) →
        (∀ z ∈ halfParCyl hn r_out, ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ∧
            ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, HolderBoundOn (α : ℝ) (halfParCyl hn r_out) M_c (a i j)) →
        (∀ i, HolderBoundOn (α : ℝ) (halfParCyl hn r_out) M_c (b i)) →
        HolderBoundOn (α : ℝ) (halfParCyl hn r_out) M_c c →
        (∀ z ∈ halfParCyl hn r_out,
          deriv (u z.1) z.2 -
            ((∑ i, ∑ j, a i j z.1 z.2 * fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
             (∑ i, b i z.1 z.2 * fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1)) +
             c z.1 z.2 * u z.1 z.2) = f z.1 z.2) →
        (∀ z ∈ halfParCyl hn r_out, |u z.1 z.2| ≤ M₀) →
        (∀ z ∈ halfParCyl hn r_out, |f z.1 z.2| ≤ M_f) →
        (∀ z₁ ∈ halfParCyl hn r_out, ∀ z₂ ∈ halfParCyl hn r_out,
          |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        let B := C_S * (M₀ + M_f + H_f)
        (∀ z ∈ halfParCyl hn r_in, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B) ∧
        (∀ z ∈ halfParCyl hn r_in,
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B) ∧
        (∀ z ∈ halfParCyl hn r_in, |deriv (u z.1) z.2| ≤ B) ∧
        (∀ z₁ ∈ halfParCyl hn r_in, ∀ z₂ ∈ halfParCyl hn r_in,
          ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 -
            fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ halfParCyl hn r_in, ∀ z₂ ∈ halfParCyl hn r_in,
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
            fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ halfParCyl hn r_in, ∀ z₂ ∈ halfParCyl hn r_in,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let ρ : ℝ := (r_out - r_in) / 2
  let ρ' : ℝ := ρ / 4
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ' : 0 < ρ' := by dsimp only [ρ']; positivity
  have hα0 : (0 : ℝ) ≤ (α : ℝ) := α.coe_nonneg
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  let K : ℝ := (max 1 ρ) ^ 3
  let K_inv : ℝ := (max 1 ρ'⁻¹) ^ 3
  have hK_pos : 0 < K := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) 3
  have hKinv_pos : 0 < K_inv := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) 3
  have hK'_le : (max 1 ρ') ^ 3 ≤ K :=
    pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
      (max_le_max_left 1 (by dsimp only [ρ']; linarith)) 3
  obtain ⟨C_int, hCint_pos, hint⟩ :=
    linear_parabolic_schauder_interior (n := n) hα hα1 hlam hLam
      (M_c := K * M_c) (mul_nonneg hK_pos.le hM_c)
  obtain ⟨C_hs, hChs_pos, hhs⟩ :=
    linear_parabolic_schauder_halfSpace (n := n) hn hα hα1 hlam hLam
      (M_c := K * M_c) (mul_nonneg hK_pos.le hM_c)
  let C_loc : ℝ := max C_int C_hs
  have hCloc_pos : 0 < C_loc := lt_of_lt_of_le hCint_pos (le_max_left _ _)
  let M_far : ℝ := max 1 (2 / (ρ / 16) ^ (α : ℝ))
  let C_S : ℝ := M_far * (K_inv * C_loc * K)
  refine ⟨C_S, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (mul_pos (mul_pos hKinv_pos hCloc_pos) hK_pos),
    fun {a b c f u M₀ M_f H_f} hM₀ hMf hHf hu_cd hu_zero hellip ha_h hb_h hc_h hpde hu_bd hf_bd
      hf_h ↦ ?_⟩
  let B₀ : ℝ := C_loc * (K * (M₀ + M_f + H_f))
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg hCloc_pos.le (mul_nonneg hK_pos.le (by linarith))
  have hsub_int : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in → ρ' ≤ x₀ i_last →
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
        (x₀ + ρ' • z.1, t₀ + ρ' ^ 2 * z.2) ∈ halfParCyl hn r_out :=
      fun {x₀ t₀} h₀ hx₀ z hz ↦ by
    refine ⟨⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have h1 : ‖x₀‖ ≤ r_in := mem_closedBall_zero_iff.mp h₀.1.1
      have h2 : ‖z.1‖ < 1 := mem_ball_zero_iff.mp hz.1
      calc ‖x₀ + ρ' • z.1‖ ≤ ‖x₀‖ + ‖ρ' • z.1‖ := norm_add_le _ _
        _ = ‖x₀‖ + ρ' * ‖z.1‖ := by rw [norm_smul, Real.norm_of_nonneg hρ'.le]
        _ ≤ r_in + ρ' * 1 := add_le_add h1 (mul_le_mul_of_nonneg_left h2.le hρ'.le)
        _ ≤ r_out := by dsimp only [ρ', ρ]; linarith
    · change 0 ≤ x₀ i_last + ρ' * z.1 i_last
      have hzi : |z.1 i_last| ≤ ‖z.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 i_last
      have hzl : -1 ≤ z.1 i_last := by
        linarith [(abs_le.mp (hzi.trans (mem_ball_zero_iff.mp hz.1).le)).1]
      nlinarith
    · have ht1 : -r_in ^ 2 ≤ t₀ := h₀.2.1
      have hsq : ρ' ^ 2 ≤ r_out ^ 2 - r_in ^ 2 := by dsimp only [ρ', ρ]; nlinarith
      nlinarith [hz.2.1, sq_nonneg ρ']
    · nlinarith [h₀.2.2, hz.2.2, sq_nonneg ρ']
  have hsub_hs : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in → x₀ i_last = 0 →
      ∀ z ∈ ((closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
          {x | 0 ≤ x i_last}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0),
        (x₀ + ρ • z.1, t₀ + ρ ^ 2 * z.2) ∈ halfParCyl hn r_out :=
      fun {x₀ t₀} h₀ hx₀ z hz ↦ by
    refine ⟨⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have h1 : ‖x₀‖ ≤ r_in := mem_closedBall_zero_iff.mp h₀.1.1
      have h2 : ‖z.1‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp hz.1.1
      calc ‖x₀ + ρ • z.1‖ ≤ ‖x₀‖ + ‖ρ • z.1‖ := norm_add_le _ _
        _ = ‖x₀‖ + ρ * ‖z.1‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
        _ ≤ r_in + ρ * (3 / 4) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hρ.le)
        _ ≤ r_out := by dsimp only [ρ]; linarith
    · change 0 ≤ x₀ i_last + ρ * z.1 i_last
      rw [hx₀, zero_add]; exact mul_nonneg hρ.le hz.1.2
    · have ht1 : -r_in ^ 2 ≤ t₀ := h₀.2.1
      have hsq : ρ ^ 2 ≤ r_out ^ 2 - r_in ^ 2 := by dsimp only [ρ]; nlinarith
      nlinarith [hz.2.1, sq_nonneg ρ]
    · nlinarith [h₀.2.2, hz.2.2, sq_nonneg ρ]
  have hres_int : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in → ρ' ≤ x₀ i_last →
      C2AlphaBound (α : ℝ) B₀ (closedBall 0 (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0)
        (fun y s ↦ u (x₀ + ρ' • y) (t₀ + ρ' ^ 2 * s)) := fun {x₀ t₀} h₀ hx₀ ↦ by
    let K' := (max 1 ρ') ^ 3
    have hK'_nn : 0 ≤ K' := pow_nonneg (zero_le_one.trans (le_max_left _ _)) 3
    have hQ34 : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ×ˢ
        Icc (-(3 / 4 : ℝ) ^ 2) 0),
        (x₀ + ρ' • z.1, t₀ + ρ' ^ 2 * z.2) ∈ halfParCyl hn r_out :=
      fun z hz ↦ hsub_int h₀ hx₀ z
        ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans_lt (by norm_num)),
          ⟨by linarith [hz.2.1], hz.2.2⟩⟩
    have hhyps := rescale_schauder_hyps hρ' hα1' hM_c hM₀ hMf hHf
      (mul_le_mul_of_nonneg_right hK'_le hM_c) hQ34
      hu_cd hellip ha_h hb_h hc_h hpde hu_bd hf_bd hf_h
    have hres := hint (M₀ := K' * M₀) (M_f := K' * M_f) (H_f := K' * H_f)
      (mul_nonneg hK'_nn hM₀) (mul_nonneg hK'_nn hMf) (mul_nonneg hK'_nn hHf)
      (fun z hz ↦ contDiffAt_rescale (hu_cd _ (hsub_int h₀ hx₀ z hz)))
      hhyps.1 hhyps.2.1 hhyps.2.2.1 hhyps.2.2.2.1 hhyps.2.2.2.2.1
      hhyps.2.2.2.2.2.1 hhyps.2.2.2.2.2.2.1
      (fun x hx t ht ↦ hhyps.2.2.2.2.2.2.2.1 (x, t) ⟨hx, ht⟩)
      hhyps.2.2.2.2.2.2.2.2.1 hhyps.2.2.2.2.2.2.2.2.2.1 hhyps.2.2.2.2.2.2.2.2.2.2
    have hle : C_int * (K' * M₀ + K' * M_f + K' * H_f) ≤ B₀ := by
      have heq : C_int * (K' * M₀ + K' * M_f + K' * H_f) =
          C_int * (K' * (M₀ + M_f + H_f)) := by ring
      rw [heq]; dsimp only [B₀]
      exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right hK'_le (by linarith))
        (mul_nonneg hK'_nn (by linarith)) hCloc_pos.le
    exact c2AlphaBound_mono_const hres hle
  have hres_hs : ∀ {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ},
      (x₀, t₀) ∈ halfParCyl hn r_in → x₀ i_last = 0 →
      C2AlphaBound (α : ℝ) B₀
        ((closedBall 0 (1 / 2) ∩ {x | 0 ≤ x i_last}) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0)
        (fun y s ↦ u (x₀ + ρ • y) (t₀ + ρ ^ 2 * s)) := fun {x₀ t₀} h₀ hx₀ ↦ by
    have hhyps := rescale_schauder_hyps hρ hα1' hM_c hM₀ hMf hHf le_rfl (hsub_hs h₀ hx₀)
      hu_cd hellip ha_h hb_h hc_h hpde hu_bd hf_bd hf_h
    have hres := hhs (M₀ := K * M₀) (M_f := K * M_f) (H_f := K * H_f)
      (mul_nonneg hK_pos.le hM₀) (mul_nonneg hK_pos.le hMf) (mul_nonneg hK_pos.le hHf)
      (fun z hz ↦ contDiffAt_rescale (hu_cd _ (hsub_hs h₀ hx₀ z hz)))
      (fun x hx hx0 t ht ↦ hu_zero _ (hsub_hs h₀ hx₀ (x, t) ⟨hx, ht⟩) (by
        change x₀ i_last + ρ * x i_last = 0; rw [hx₀, hx0]; ring))
      hhyps.1 hhyps.2.1 hhyps.2.2.1 hhyps.2.2.2.1 hhyps.2.2.2.2.1
      hhyps.2.2.2.2.2.1 hhyps.2.2.2.2.2.2.1
      (fun x hx t ht ↦ hhyps.2.2.2.2.2.2.2.1 (x, t) ⟨hx, ht⟩)
      hhyps.2.2.2.2.2.2.2.2.1 hhyps.2.2.2.2.2.2.2.2.2.1 hhyps.2.2.2.2.2.2.2.2.2.2
    have hle : C_hs * (K * M₀ + K * M_f + K * H_f) ≤ B₀ := by
      have heq : C_hs * (K * M₀ + K * M_f + K * H_f) =
          C_hs * (K * (M₀ + M_f + H_f)) := by ring
      rw [heq]; dsimp only [B₀]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hK_pos.le (by linarith))
    exact c2AlphaBound_mono_const hres hle
  have hass := assemble_halfSpace_c2_holder hn hρ hα0 hα1' hB₀_nn le_rfl
    (le_max_left _ _) (le_max_right _ _) hu_cd hsub_int hsub_hs hres_int hres_hs
  have hBeq : M_far * (K_inv * B₀) = C_S * (M₀ + M_f + H_f) := by
    dsimp only [C_S, B₀]; ring
  exact c2AlphaBound_mono_const hass hBeq.le

end GeneralRadiiSchauder

/-! ### Bridges to `HolderBoundOn` and gradient time-Hölder bounds -/

section SchauderBridges

/-- Converts `C^{2,α}` Schauder bounds on a convex cylinder `X × [-r^2, 0]` into uniform
`HolderBoundOn` estimates for every `qbPDeriv L u` of parabolic weight `≤ 2`. -/
theorem holderBoundOn_weight_le_two_of_schauder
    {X : Set (EuclideanSpace ℝ (Fin n))} {r α B : ℝ}
    (hr : 0 < r) (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hB : 0 ≤ B)
    (hX_sub : X ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r) (hX_conv : Convex ℝ X)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, ContDiffAt ℝ 2 (uncurry u) z)
    (hu_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, |u z.1 z.2| ≤ B)
    (hDu_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B)
    (hD2_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B)
    (hdt_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, |deriv (u z.1) z.2| ≤ B)
    (hDu_h : ∀ z₁ ∈ X ×ˢ Icc (-r ^ 2) 0, ∀ z₂ ∈ X ×ˢ Icc (-r ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        B * parabolicDist z₁ z₂ ^ α)
    (hD2_h : ∀ z₁ ∈ X ×ˢ Icc (-r ^ 2) 0, ∀ z₂ ∈ X ×ˢ Icc (-r ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        B * parabolicDist z₁ z₂ ^ α)
    (hdt_h : ∀ z₁ ∈ X ×ˢ Icc (-r ^ 2) 0, ∀ z₂ ∈ X ×ˢ Icc (-r ^ 2) 0,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ B * parabolicDist z₁ z₂ ^ α) :
    ∀ L : List (Option (Fin n)), qbPWeight L ≤ 2 →
      HolderBoundOn α (X ×ˢ Icc (-r ^ 2) 0)
        (B * (1 + (3 * r) ^ (1 - α) + (3 * r) ^ (2 - α))) (qbPDeriv L u) := by
  let S := X ×ˢ Icc (-r ^ 2) 0
  let C_u : ℝ := B * (1 + (3 * r) ^ (1 - α) + (3 * r) ^ (2 - α))
  have h1_le : 1 ≤ 1 + (3 * r) ^ (1 - α) + (3 * r) ^ (2 - α) := by
    have h1 : 0 ≤ (3 * r) ^ (1 - α) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r) ^ (2 - α) := Real.rpow_nonneg (by positivity) _
    linarith
  have hB_le : B ≤ C_u := le_mul_of_one_le_right hB h1_le
  have hCu_nn : 0 ≤ C_u := hB.trans hB_le
  have h_u : HolderBoundOn α S C_u u := by
    refine ⟨hCu_nn, fun z hz ↦ (hu_bd z hz).trans hB_le, fun z₁ h1 z₂ h2 ↦ ?_⟩
    have hsp : |u z₁.1 z₁.2 - u z₂.1 z₁.2| ≤ B * ‖z₁.1 - z₂.1‖ := by
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (contDiffAt_space_of_uncurry
          (hu_cd (y, z₁.2) ⟨hy, h1.2⟩)).differentiableAt (by decide))
        (fun y hy ↦ hDu_bd (y, z₁.2) ⟨hy, h1.2⟩) hX_conv h2.1 h1.1
      simpa only [Real.norm_eq_abs] using h
    have htm : |u z₂.1 z₁.2 - u z₂.1 z₂.2| ≤ B * |z₁.2 - z₂.2| := by
      have h := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t ht ↦ (contDiffAt_time_of_uncurry
          (hu_cd (z₂.1, t) ⟨h2.1, ht⟩)).differentiableAt (by decide))
        (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hdt_bd (z₂.1, t) ⟨h2.1, ht⟩)
        (convex_Icc _ _) h2.2 h1.2
      simpa only [Real.norm_eq_abs] using h
    have hpd_le : parabolicDist z₁ z₂ ≤ 3 * r := by
      rw [parabolicDist_def]
      have hx1 : ‖z₁.1‖ ≤ r := mem_closedBall_zero_iff.mp (hX_sub h1.1)
      have hx2 : ‖z₂.1‖ ≤ r := mem_closedBall_zero_iff.mp (hX_sub h2.1)
      have hx : ‖z₁.1 - z₂.1‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
      have ht_abs : |z₁.2 - z₂.2| ≤ r ^ 2 := abs_le.mpr
        ⟨by linarith [h1.2.1, h2.2.2], by linarith [h1.2.2, h2.2.1]⟩
      have hrt : Real.sqrt |z₁.2 - z₂.2| ≤ r :=
        (Real.sqrt_le_sqrt ht_abs).trans_eq (Real.sqrt_sq hr.le)
      linarith
    have hx_le : ‖z₁.1 - z₂.1‖ ≤ parabolicDist z₁ z₂ := by
      rw [parabolicDist_def]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have ht_le : |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ ^ 2 := by
      have hrt : Real.sqrt |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ := by
        rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
      calc |z₁.2 - z₂.2| = (Real.sqrt |z₁.2 - z₂.2|) ^ 2 :=
            (Real.sq_sqrt (abs_nonneg _)).symm
        _ ≤ parabolicDist z₁ z₂ ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]) hrt
    have htri : |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤
        B * (parabolicDist z₁ z₂ + parabolicDist z₁ z₂ ^ 2) := by
      have heq : u z₁.1 z₁.2 - u z₂.1 z₂.2 = (u z₁.1 z₁.2 - u z₂.1 z₁.2) +
          (u z₂.1 z₁.2 - u z₂.1 z₂.2) := by ring
      rw [heq]
      calc _ ≤ |u z₁.1 z₁.2 - u z₂.1 z₁.2| + |u z₂.1 z₁.2 - u z₂.1 z₂.2| :=
            abs_add_le _ _
        _ ≤ B * ‖z₁.1 - z₂.1‖ + B * |z₁.2 - z₂.2| := add_le_add hsp htm
        _ ≤ B * parabolicDist z₁ z₂ + B * parabolicDist z₁ z₂ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hx_le hB) (mul_le_mul_of_nonneg_left ht_le hB)
        _ = B * (parabolicDist z₁ z₂ + parabolicDist z₁ z₂ ^ 2) := by ring
    by_cases hd0 : parabolicDist z₁ z₂ = 0
    · rw [hd0] at htri
      have h0 : |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤ 0 := by simpa using htri
      exact h0.trans (mul_nonneg hCu_nn (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    · have hdp : 0 < parabolicDist z₁ z₂ :=
        lt_of_le_of_ne (parabolicDist_nonneg _ _) (Ne.symm hd0)
      have hd1 : parabolicDist z₁ z₂ ≤ (3 * r) ^ (1 - α) * parabolicDist z₁ z₂ ^ α := by
        calc parabolicDist z₁ z₂
            = parabolicDist z₁ z₂ ^ (1 - α) * parabolicDist z₁ z₂ ^ α := by
                rw [← Real.rpow_add hdp]; simp
          _ ≤ (3 * r) ^ (1 - α) * parabolicDist z₁ z₂ ^ α :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hdp.le hpd_le (by linarith)) (Real.rpow_nonneg hdp.le _)
      have hd2 : parabolicDist z₁ z₂ ^ 2 ≤
          (3 * r) ^ (2 - α) * parabolicDist z₁ z₂ ^ α := by
        calc parabolicDist z₁ z₂ ^ 2
            = parabolicDist z₁ z₂ ^ (2 - α) * parabolicDist z₁ z₂ ^ α := by
                rw [← Real.rpow_add hdp, show 2 - α + α = (2 : ℝ) by ring, Real.rpow_two]
          _ ≤ (3 * r) ^ (2 - α) * parabolicDist z₁ z₂ ^ α :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hdp.le hpd_le (by linarith)) (Real.rpow_nonneg hdp.le _)
      calc |u z₁.1 z₁.2 - u z₂.1 z₂.2|
          ≤ B * ((3 * r) ^ (1 - α) * parabolicDist z₁ z₂ ^ α +
              (3 * r) ^ (2 - α) * parabolicDist z₁ z₂ ^ α) :=
            htri.trans (mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hB)
        _ ≤ C_u * parabolicDist z₁ z₂ ^ α := by
            have hle : B * ((3 * r) ^ (1 - α) + (3 * r) ^ (2 - α)) ≤ C_u :=
              mul_le_mul_of_nonneg_left (by linarith) hB
            calc B * ((3 * r) ^ (1 - α) * parabolicDist z₁ z₂ ^ α +
                    (3 * r) ^ (2 - α) * parabolicDist z₁ z₂ ^ α)
                = B * ((3 * r) ^ (1 - α) + (3 * r) ^ (2 - α)) *
                    parabolicDist z₁ z₂ ^ α := by ring
              _ ≤ C_u * parabolicDist z₁ z₂ ^ α :=
                  mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hdp.le _)
  intro L hwt
  cases L with
  | nil => exact h_u
  | cons d₁ L₁ =>
    cases d₁ with
    | none =>
      cases L₁ with
      | nil =>
        refine (HolderBoundOn.mono (M := B) ?_ Subset.rfl hB_le)
        refine ⟨hB, fun z hz ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
        · rw [parDeriv_cons, qbPDeriv_nil,
            parDeriv1_none_eq_deriv ((hu_cd z hz).differentiableAt (by decide))]
          exact hdt_bd z hz
        · rw [parDeriv_cons, qbPDeriv_nil,
            parDeriv1_none_eq_deriv ((hu_cd z₁ h1).differentiableAt (by decide)),
            parDeriv1_none_eq_deriv ((hu_cd z₂ h2).differentiableAt (by decide))]
          exact hdt_h z₁ h1 z₂ h2
      | cons d₂ L₂ =>
        exfalso; cases d₂ <;> simp at hwt
    | some i =>
      cases L₁ with
      | nil =>
        refine (HolderBoundOn.mono (M := B) ?_ Subset.rfl hB_le)
        refine ⟨hB, fun z hz ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
        · rw [parDeriv_cons, qbPDeriv_nil,
            parDeriv1_some_eq_fderiv ((hu_cd z hz).differentiableAt (by decide)) i]
          calc |fderiv ℝ (fun y ↦ u y z.2) z.1 (EuclideanSpace.single i 1)|
              ≤ ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ *
                  ‖EuclideanSpace.single i (1 : ℝ)‖ := by
                simpa only [Real.norm_eq_abs] using
                  ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y ↦ u y z.2) z.1)
                    (EuclideanSpace.single i 1)
            _ = ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ := by rw [norm_euclideanSingle, mul_one]
            _ ≤ B := hDu_bd z hz
        · rw [parDeriv_cons, qbPDeriv_nil,
            parDeriv1_some_eq_fderiv ((hu_cd z₁ h1).differentiableAt (by decide)) i,
            parDeriv1_some_eq_fderiv ((hu_cd z₂ h2).differentiableAt (by decide)) i]
          let D := fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 -
            fderiv ℝ (fun y ↦ u y z₂.2) z₂.1
          have hsub : fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 (EuclideanSpace.single i 1) -
              fderiv ℝ (fun y ↦ u y z₂.2) z₂.1 (EuclideanSpace.single i 1) =
              D (EuclideanSpace.single i 1) := rfl
          rw [hsub]
          calc |D (EuclideanSpace.single i 1)|
              ≤ ‖D‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := by
                simpa only [Real.norm_eq_abs] using
                  ContinuousLinearMap.le_opNorm D (EuclideanSpace.single i 1)
            _ = ‖D‖ := by rw [norm_euclideanSingle, mul_one]
            _ ≤ B * parabolicDist z₁ z₂ ^ α := hDu_h z₁ h1 z₂ h2
      | cons d₂ L₂ =>
        cases d₂ with
        | none => exfalso; simp at hwt; omega
        | some j =>
          cases L₂ with
          | nil =>
            refine (HolderBoundOn.mono (M := B) ?_ Subset.rfl hB_le)
            refine ⟨hB, fun z hz ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
            · rw [parDeriv_some_some_eq_hessian (hu_cd z hz) i j, hessianMatrix_apply]
              have h1 := ContinuousLinearMap.le_opNorm
                (fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1 (EuclideanSpace.single i 1))
                (EuclideanSpace.single j 1)
              have h2 := ContinuousLinearMap.le_opNorm
                (fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1) (EuclideanSpace.single i 1)
              rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1
              rw [norm_euclideanSingle, mul_one] at h2
              exact (h1.trans h2).trans (hD2_bd z hz)
            · rw [parDeriv_some_some_eq_hessian (hu_cd z₁ h1) i j,
                parDeriv_some_some_eq_hessian (hu_cd z₂ h2) i j,
                hessianMatrix_apply, hessianMatrix_apply]
              let D := fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
                fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1
              have hsub : fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
                  fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
                  D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
              rw [hsub]
              have h1' := ContinuousLinearMap.le_opNorm (D (EuclideanSpace.single i 1))
                (EuclideanSpace.single j 1)
              have h2' := ContinuousLinearMap.le_opNorm D (EuclideanSpace.single i 1)
              rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1'
              rw [norm_euclideanSingle, mul_one] at h2'
              exact (h1'.trans h2').trans (hD2_h z₁ h1 z₂ h2)
          | cons d₃ L₃ =>
            exfalso; cases d₃ <;> simp at hwt <;> omega

/-- Time `((1+α)/2)`-Hölder bound on spatial gradients in an interior cylinder `parCyl r_in` from
`C^{2,α}` bounds on a slightly larger cylinder `parCyl r_mid` (`r_in < r_mid`). -/
theorem grad_time_holder_on_parCyl {r_in r_mid α B : ℝ}
    (hr_lt : r_in < r_mid) (hα₀ : 0 ≤ α) (hB : 0 ≤ B)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ parCyl r_mid, ContDiffAt ℝ 3 (uncurry u) z)
    (hDu_bd : ∀ z ∈ parCyl r_mid, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B)
    (hD2_h : ∀ z₁ ∈ parCyl r_mid, ∀ z₂ ∈ parCyl r_mid,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        B * parabolicDist z₁ z₂ ^ α)
    (hdt_h : ∀ z₁ ∈ parCyl r_mid, ∀ z₂ ∈ parCyl r_mid,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ B * parabolicDist z₁ z₂ ^ α) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in,
      ∀ t₁ ∈ Icc (-r_in ^ 2) 0, ∀ t₂ ∈ Icc (-r_in ^ 2) 0,
        ‖fderiv ℝ (fun y ↦ u y t₁) x - fderiv ℝ (fun y ↦ u y t₂) x‖ ≤
          (2 + 2 / (r_mid - r_in) ^ (1 + α)) * B * |t₁ - t₂| ^ ((1 + α) / 2) := by
  intro x hx t₁ ht₁ t₂ ht₂
  have hsq : -r_mid ^ 2 ≤ -r_in ^ 2 := by
    have hr_nn : 0 ≤ r_in := le_trans (norm_nonneg x) (mem_closedBall_zero_iff.mp hx)
    nlinarith
  have ht₁' : t₁ ∈ Icc (-r_mid ^ 2) 0 := ⟨hsq.trans ht₁.1, ht₁.2⟩
  have ht₂' : t₂ ∈ Icc (-r_mid ^ 2) 0 := ⟨hsq.trans ht₂.1, ht₂.2⟩
  have hx' : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_mid :=
    mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans hr_lt.le)
  exact grad_time_holder_of_c2alpha (K := Set.univ) (S := closedBall 0 r_mid)
    (fun _ ↦ Or.inl trivial) (sub_pos.mpr hr_lt) hα₀ hB ht₁' ht₂'
    (fun v _ hv s hs ↦ mem_closedBall_zero_iff.mpr (by
      calc ‖x + s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_add_le _ _
        _ = ‖x‖ + s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ r_in + (r_mid - r_in) * 1 :=
            add_le_add (mem_closedBall_zero_iff.mp hx)
              (mul_le_mul hs.2 hv (norm_nonneg v) (sub_pos.mpr hr_lt).le)
        _ = r_mid := by ring))
    (fun y hy t ht ↦ hu_cd (y, t) ⟨hy, ht⟩) (hDu_bd (x, t₁) ⟨hx', ht₁'⟩)
    (hDu_bd (x, t₂) ⟨hx', ht₂'⟩)
    (fun y hy ↦ hD2_h (y, t₁) ⟨hy, ht₁'⟩ (y, t₂) ⟨hy, ht₂'⟩)
    (fun y hy t ht ↦ hdt_h (y, t) ⟨hy, ht⟩ (x, t) ⟨hx', ht⟩)

/-- Time `((1+α)/2)`-Hölder bound on spatial gradients in a half-space cylinder
`halfParCyl hn r_in` from `C^{2,α}` bounds on `halfParCyl hn r_mid` (`r_in < r_mid`). -/
theorem grad_time_holder_on_halfParCyl (hn : 0 < n) {r_in r_mid α B : ℝ}
    (hr_lt : r_in < r_mid) (hα₀ : 0 ≤ α) (hB : 0 ≤ B)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ halfParCyl hn r_mid, ContDiffAt ℝ 3 (uncurry u) z)
    (hDu_bd : ∀ z ∈ halfParCyl hn r_mid, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B)
    (hD2_h : ∀ z₁ ∈ halfParCyl hn r_mid, ∀ z₂ ∈ halfParCyl hn r_mid,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        B * parabolicDist z₁ z₂ ^ α)
    (hdt_h : ∀ z₁ ∈ halfParCyl hn r_mid, ∀ z₂ ∈ halfParCyl hn r_mid,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ B * parabolicDist z₁ z₂ ^ α) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩},
      ∀ t₁ ∈ Icc (-r_in ^ 2) 0, ∀ t₂ ∈ Icc (-r_in ^ 2) 0,
        ‖fderiv ℝ (fun y ↦ u y t₁) x - fderiv ℝ (fun y ↦ u y t₂) x‖ ≤
          (2 + 2 / (r_mid - r_in) ^ (1 + α)) * B * |t₁ - t₂| ^ ((1 + α) / 2) := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  intro x hx t₁ ht₁ t₂ ht₂
  have hsq : -r_mid ^ 2 ≤ -r_in ^ 2 := by
    have hr_nn : 0 ≤ r_in := le_trans (norm_nonneg x) (mem_closedBall_zero_iff.mp hx.1)
    nlinarith
  have ht₁' : t₁ ∈ Icc (-r_mid ^ 2) 0 := ⟨hsq.trans ht₁.1, ht₁.2⟩
  have ht₂' : t₂ ∈ Icc (-r_mid ^ 2) 0 := ⟨hsq.trans ht₂.1, ht₂.2⟩
  have hx' : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_mid ∩ {y | 0 ≤ y i_last} :=
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx.1).trans hr_lt.le), hx.2⟩
  exact grad_time_holder_of_c2alpha (K := {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v i_last})
    (S := closedBall 0 r_mid ∩ {y | 0 ≤ y i_last})
    (fun v ↦ by
      rcases le_total 0 (v i_last) with h | h
      · exact Or.inl h
      · exact Or.inr (by change 0 ≤ -(v i_last); linarith))
    (sub_pos.mpr hr_lt) hα₀ hB ht₁' ht₂'
    (fun v hvK hv s hs ↦ ⟨mem_closedBall_zero_iff.mpr (by
      calc ‖x + s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_add_le _ _
        _ = ‖x‖ + s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ r_in + (r_mid - r_in) * 1 :=
            add_le_add (mem_closedBall_zero_iff.mp hx.1)
              (mul_le_mul hs.2 hv (norm_nonneg v) (sub_pos.mpr hr_lt).le)
        _ = r_mid := by ring),
      by change 0 ≤ x i_last + s * v i_last; exact add_nonneg hx.2 (mul_nonneg hs.1 hvK)⟩)
    (fun y hy t ht ↦ hu_cd (y, t) ⟨hy, ht⟩) (hDu_bd (x, t₁) ⟨hx', ht₁'⟩)
    (hDu_bd (x, t₂) ⟨hx', ht₂'⟩)
    (fun y hy ↦ hD2_h (y, t₁) ⟨hy, ht₁'⟩ (y, t₂) ⟨hy, ht₂'⟩)
    (fun y hy t ht ↦ hdt_h (y, t) ⟨hy, ht⟩ (x, t) ⟨hx', ht⟩)

end SchauderBridges

end TauCeti.PDE

end
