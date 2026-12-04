module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicDerivatives

import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parabolic Hölder Algebra and Higher-Order Nonlinear Composition Bounds

Develops the parabolic `C^{0,α}` Hölder algebra (`HolderBoundOn`) and uniform higher-order
nonlinear composition estimates for `Φ(x, u(x, t), ∇_x u(x, t))`:
* `HolderBoundOn`: closure under arithmetic, sums, and reciprocals of positive functions.
* `parJet`, `coeffDerivX`, `coeffDerivZ`, `coeffDerivP`: 1-jet and partial derivatives.
* `holder_parDeriv_comp`: uniform `C^{0,α}` bound on `qbPDeriv L (Φ ∘ parJet u)`.
* `parDeriv_timePow_comp_split`: pure time-derivative splitting for `∂_t^m (Φ ∘ parJet u)`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal

variable {n : ℕ}

section ParabolicHolderAlgebra

/-- Uniform sup and parabolic `α`-Hölder bound `M` for a scalar function `f` on `S`. -/
@[expose] def HolderBoundOn (α : ℝ) (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (M : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  0 ≤ M ∧ (∀ z ∈ S, |f z.1 z.2| ≤ M) ∧
    ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ M * parabolicDist z₁ z₂ ^ α

lemma HolderBoundOn.mono {α M M' : ℝ} {S S' : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : HolderBoundOn α S M f) (hS : S' ⊆ S) (hM : M ≤ M') :
    HolderBoundOn α S' M' f :=
  ⟨hf.1.trans hM, fun z hz ↦ (hf.2.1 z (hS hz)).trans hM,
    fun z₁ h1 z₂ h2 ↦ (hf.2.2 z₁ (hS h1) z₂ (hS h2)).trans
      (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))⟩

lemma HolderBoundOn.congr {α M : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : HolderBoundOn α S M f) (heq : ∀ z ∈ S, f z.1 z.2 = g z.1 z.2) :
    HolderBoundOn α S M g :=
  ⟨hf.1, fun z hz ↦ by rw [← heq z hz]; exact hf.2.1 z hz,
    fun z₁ h1 z₂ h2 ↦ by
      rw [← heq z₁ h1, ← heq z₂ h2]; exact hf.2.2 z₁ h1 z₂ h2⟩

lemma HolderBoundOn.const (α : ℝ) (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (c : ℝ) :
    HolderBoundOn α S |c| (fun _ _ ↦ c) :=
  ⟨abs_nonneg c, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ by
    rw [sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg c) (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)⟩

lemma HolderBoundOn.zero (α : ℝ) (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :
    HolderBoundOn α S 0 (fun _ _ ↦ 0) := by
  simpa using HolderBoundOn.const α S 0

lemma HolderBoundOn.add {α M₁ M₂ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : HolderBoundOn α S M₁ f) (hg : HolderBoundOn α S M₂ g) :
    HolderBoundOn α S (M₁ + M₂) (fun x t ↦ f x t + g x t) := by
  refine ⟨add_nonneg hf.1 hg.1, fun z hz ↦ (abs_add_le _ _).trans (add_le_add (hf.2.1 z hz)
    (hg.2.1 z hz)), fun z₁ h1 z₂ h2 ↦ ?_⟩
  have heq : (f z₁.1 z₁.2 + g z₁.1 z₁.2) - (f z₂.1 z₂.2 + g z₂.1 z₂.2) =
      (f z₁.1 z₁.2 - f z₂.1 z₂.2) + (g z₁.1 z₁.2 - g z₂.1 z₂.2) := by ring
  rw [heq, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.2.2 z₁ h1 z₂ h2) (hg.2.2 z₁ h1 z₂ h2))

lemma HolderBoundOn.neg {α M : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : HolderBoundOn α S M f) :
    HolderBoundOn α S M (fun x t ↦ -f x t) := by
  refine ⟨hf.1, fun z hz ↦ by simpa using hf.2.1 z hz, fun z₁ h1 z₂ h2 ↦ ?_⟩
  have heq : -f z₁.1 z₁.2 - -f z₂.1 z₂.2 = -(f z₁.1 z₁.2 - f z₂.1 z₂.2) := by ring
  rw [heq, abs_neg]; exact hf.2.2 z₁ h1 z₂ h2

lemma HolderBoundOn.sub {α M₁ M₂ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : HolderBoundOn α S M₁ f) (hg : HolderBoundOn α S M₂ g) :
    HolderBoundOn α S (M₁ + M₂) (fun x t ↦ f x t - g x t) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma HolderBoundOn.mul {α M₁ M₂ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : HolderBoundOn α S M₁ f) (hg : HolderBoundOn α S M₂ g) :
    HolderBoundOn α S (2 * M₁ * M₂) (fun x t ↦ f x t * g x t) := by
  have hM : 0 ≤ M₁ * M₂ := mul_nonneg hf.1 hg.1
  refine ⟨by linarith, fun z hz ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (hf.2.1 z hz) (hg.2.1 z hz) (abs_nonneg _) hf.1).trans (by linarith)
  · have heq : f z₁.1 z₁.2 * g z₁.1 z₁.2 - f z₂.1 z₂.2 * g z₂.1 z₂.2 =
        (f z₁.1 z₁.2 - f z₂.1 z₂.2) * g z₁.1 z₁.2 +
        f z₂.1 z₂.2 * (g z₁.1 z₁.2 - g z₂.1 z₂.2) := by ring
    rw [heq]
    have htri : |(f z₁.1 z₁.2 - f z₂.1 z₂.2) * g z₁.1 z₁.2 +
        f z₂.1 z₂.2 * (g z₁.1 z₁.2 - g z₂.1 z₂.2)| ≤
        |f z₁.1 z₁.2 - f z₂.1 z₂.2| * |g z₁.1 z₁.2| +
        |f z₂.1 z₂.2| * |g z₁.1 z₁.2 - g z₂.1 z₂.2| := by
      have h := abs_add_le ((f z₁.1 z₁.2 - f z₂.1 z₂.2) * g z₁.1 z₁.2)
        (f z₂.1 z₂.2 * (g z₁.1 z₁.2 - g z₂.1 z₂.2))
      simpa only [abs_mul] using h
    have h1' := mul_le_mul (hf.2.2 z₁ h1 z₂ h2) (hg.2.1 z₁ h1) (abs_nonneg _)
      (mul_nonneg hf.1 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have h2' := mul_le_mul (hf.2.1 z₂ h2) (hg.2.2 z₁ h1 z₂ h2) (abs_nonneg _) hf.1
    exact (htri.trans (add_le_add h1' h2')).trans_eq (by ring)

lemma HolderBoundOn.list_sum {ι : Type*} {α : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (l : List ι) (B : ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hf : ∀ a ∈ l, HolderBoundOn α S (B a) (f a)) :
    HolderBoundOn α S (l.map B).sum (fun x t ↦ (l.map (fun a ↦ f a x t)).sum) := by
  induction l with
  | nil => simpa using HolderBoundOn.zero α S
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

lemma HolderBoundOn.finset_sum {ι : Type*} {α : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (s : Finset ι) (B : ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hf : ∀ i ∈ s, HolderBoundOn α S (B i) (f i)) :
    HolderBoundOn α S (∑ i ∈ s, B i) (fun x t ↦ ∑ i ∈ s, f i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HolderBoundOn.zero α S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun z _ ↦
      (Finset.sum_insert (f := fun i ↦ f i z.1 z.2) ha).symm

lemma HolderBoundOn.inv_of_pos {α M c₀ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hc₀ : 0 < c₀) (hf : HolderBoundOn α S M f) (hpos : ∀ z ∈ S, c₀ ≤ f z.1 z.2) :
    HolderBoundOn α S (1 / c₀ + M / c₀ ^ 2) (fun x t ↦ (f x t)⁻¹) := by
  have h1_nn : 0 ≤ 1 / c₀ := by positivity
  have h2_nn : 0 ≤ M / c₀ ^ 2 := div_nonneg hf.1 (sq_nonneg c₀)
  refine ⟨add_nonneg h1_nn h2_nn, fun z hz ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
  · have hfz : 0 < f z.1 z.2 := hc₀.trans_le (hpos z hz)
    rw [abs_inv, abs_of_pos hfz, inv_eq_one_div]
    exact ((one_div_le_one_div hfz hc₀).mpr (hpos z hz)).trans (by linarith)
  · have hf1 : 0 < f z₁.1 z₁.2 := hc₀.trans_le (hpos z₁ h1)
    have hf2 : 0 < f z₂.1 z₂.2 := hc₀.trans_le (hpos z₂ h2)
    have hdiff : (f z₁.1 z₁.2)⁻¹ - (f z₂.1 z₂.2)⁻¹ =
        (f z₂.1 z₂.2 - f z₁.1 z₁.2) / (f z₁.1 z₁.2 * f z₂.1 z₂.2) := by
      field_simp [hf1.ne', hf2.ne']
    rw [hdiff, abs_div, abs_mul, abs_of_pos hf1, abs_of_pos hf2, abs_sub_comm]
    have hden : c₀ ^ 2 ≤ f z₁.1 z₁.2 * f z₂.1 z₂.2 := by
      rw [sq]; exact mul_le_mul (hpos z₁ h1) (hpos z₂ h2) hc₀.le hf1.le
    calc |f z₁.1 z₁.2 - f z₂.1 z₂.2| / (f z₁.1 z₁.2 * f z₂.1 z₂.2)
        ≤ (M * parabolicDist z₁ z₂ ^ α) / c₀ ^ 2 :=
          div_le_div₀ (mul_nonneg hf.1 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
            (hf.2.2 z₁ h1 z₂ h2) (sq_pos_of_pos hc₀) hden
      _ = (M / c₀ ^ 2) * parabolicDist z₁ z₂ ^ α := by ring
      _ ≤ (1 / c₀ + M / c₀ ^ 2) * parabolicDist z₁ z₂ ^ α :=
          mul_le_mul_of_nonneg_right (by linarith)
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)

/-- Space-time 1-jet map `(x, t) ↦ (x, u(x, t), ∇_x u(x, t))`. -/
@[expose] def parJet (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) :=
  (z.1, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1)

/-- Partial derivative of `Φ : E × ℝ × E → ℝ` with respect to `x_i`. -/
@[expose] def coeffDerivX
    (Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
  fun q ↦ fderiv ℝ Φ q (EuclideanSpace.single i 1, 0, 0)

/-- Partial derivative of `Φ : E × ℝ × E → ℝ` with respect to `z`. -/
@[expose] def coeffDerivZ
    (Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
  fun q ↦ fderiv ℝ Φ q (0, 1, 0)

/-- Partial derivative of `Φ : E × ℝ × E → ℝ` with respect to `p_k`. -/
@[expose] def coeffDerivP
    (Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin n) : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
  fun q ↦ fderiv ℝ Φ q (0, 0, EuclideanSpace.single k 1)

@[simp] lemma parJet_apply (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    parJet u z = (z.1, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1) := rfl

@[simp] lemma coeffDerivX_apply
    (Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) :
    coeffDerivX Φ i q = fderiv ℝ Φ q (EuclideanSpace.single i 1, 0, 0) := rfl

@[simp] lemma coeffDerivZ_apply
    (Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) :
    coeffDerivZ Φ q = fderiv ℝ Φ q (0, 1, 0) := rfl

@[simp] lemma coeffDerivP_apply
    (Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin n) (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) :
    coeffDerivP Φ k q = fderiv ℝ Φ q (0, 0, EuclideanSpace.single k 1) := rfl

lemma contDiff_coeffDerivX
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (i : Fin n) : ContDiff ℝ ∞ (coeffDerivX Φ i) :=
  ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ),
    (0 : EuclideanSpace ℝ (Fin n)))).contDiff).comp (hΦ.fderiv_right le_rfl)

lemma contDiff_coeffDerivZ
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (coeffDerivZ Φ) :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ),
    (0 : EuclideanSpace ℝ (Fin n)))).contDiff).comp (hΦ.fderiv_right le_rfl)

lemma contDiff_coeffDerivP
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (k : Fin n) : ContDiff ℝ ∞ (coeffDerivP Φ k) :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ),
    EuclideanSpace.single k (1 : ℝ))).contDiff).comp (hΦ.fderiv_right le_rfl)

lemma gradient_eq_sum_parDeriv1 {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : DifferentiableAt ℝ (uncurry u) z) :
    gradient (fun y ↦ u y z.2) z.1 =
      ∑ k : Fin n, parDeriv1 (some k) u z.1 z.2 • EuclideanSpace.single k 1 := by
  ext j
  rw [qb_grad_apply_eq_fderiv, ← parDeriv1_some_eq_fderiv hu j]
  simp [EuclideanSpace.single, Pi.single_apply]

lemma contDiffAt_parJet_nat {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : ContDiffAt ℝ (k + 1 : ℕ) (uncurry u) z) :
    ContDiffAt ℝ k (parJet u) z := by
  have hu1 : ContDiffAt ℝ (1 : ℕ) (uncurry u) z :=
    hu.of_le (by exact_mod_cast Nat.succ_pos k)
  have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (uncurry u) w :=
    (hu1.eventually (by decide)).mono fun w hw ↦ hw.differentiableAt one_ne_zero
  have hgrad_eq :
      (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u y w.2) w.1) =ᶠ[𝓝 z]
      fun w ↦ ∑ k : Fin n, parDeriv1 (some k) u w.1 w.2 • EuclideanSpace.single k 1 :=
    hev.mono fun w hw ↦ gradient_eq_sum_parDeriv1 hw
  have hadd : ((k : WithTop ℕ∞) + 1) = ((k + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
  have hgrad_cd : ContDiffAt ℝ k (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
      gradient (fun y ↦ u y w.2) w.1) z := by
    refine (ContDiffAt.sum fun j _ ↦ ?_).congr_of_eventuallyEq hgrad_eq
    exact (contDiffAt_parDeriv1 (hadd.symm ▸ hu) (some j)).smul contDiffAt_const
  exact contDiffAt_fst.prodMk ((hu.of_le (by exact_mod_cast Nat.le_succ k)).prodMk hgrad_cd)

lemma contDiffAt_comp_parJet_nat {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hu : ContDiffAt ℝ (k + 1 : ℕ) (uncurry u) z) :
    ContDiffAt ℝ k (uncurry (fun x t ↦ Φ (parJet u (x, t)))) z :=
  (contDiffAt_top_of_nat hΦ.contDiffAt k).comp z (contDiffAt_parJet_nat hu)

private lemma clm_triple_decomp
    (L : (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    L (v, s, w) =
      (∑ i : Fin n, v i * L (EuclideanSpace.single i 1, 0, 0)) +
      s * L (0, 1, 0) +
      (∑ k : Fin n, w k * L (0, 0, EuclideanSpace.single k 1)) := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  have hw : w = ∑ k : Fin n, w k • EuclideanSpace.single k (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  have htriple : (v, s, w) =
      (∑ i : Fin n, v i • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ),
        (0 : EuclideanSpace ℝ (Fin n)))) +
      s • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
      (∑ k : Fin n, w k • ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ),
        EuclideanSpace.single k (1 : ℝ))) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
      exact hv
    · apply Prod.ext
      · simp [Prod.fst_sum, Prod.snd_sum]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
          zero_add]
        exact hw
  conv_lhs => rw [htriple]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

private lemma hasFDerivAt_grad_parJet {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hu : ContDiffAt ℝ 2 (uncurry u) z) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u y w.2) w.1)
      (∑ k : Fin n, (fderiv ℝ (uncurry (parDeriv1 (some k) u)) z).smulRight
        (EuclideanSpace.single k (1 : ℝ))) z := by
  have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (uncurry u) w :=
    (hu.eventually (by decide)).mono fun w hw ↦ hw.differentiableAt (by decide)
  have hgrad_eq :
      (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u y w.2) w.1) =ᶠ[𝓝 z]
      fun w ↦ ∑ k : Fin n, parDeriv1 (some k) u w.1 w.2 • EuclideanSpace.single k 1 :=
    hev.mono fun w hw ↦ gradient_eq_sum_parDeriv1 hw
  have hu11 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 1) (uncurry u) z :=
    (by decide : ((1 : WithTop ℕ∞) + 1) = 2).symm ▸ hu
  refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).congr_of_eventuallyEq hgrad_eq
  exact ((contDiffAt_parDeriv1 hu11 (some k)).differentiableAt
    one_ne_zero).hasFDerivAt.smul_const (EuclideanSpace.single k (1 : ℝ))

lemma parDeriv1_comp_parJet_none {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hu : ContDiffAt ℝ 2 (uncurry u) z) :
    parDeriv1 none (fun x t ↦ Φ (parJet u (x, t))) z.1 z.2 =
      coeffDerivZ Φ (parJet u z) * parDeriv1 none u z.1 z.2 +
      ∑ k : Fin n, coeffDerivP Φ k (parJet u z) * qbPDeriv [none, some k] u z.1 z.2 := by
  have hjet : ContDiffAt ℝ (1 : ℕ) (parJet u) z := contDiffAt_parJet_nat (k := 1) hu
  have hcomp := (hΦ.contDiffAt.differentiableAt (by decide)).hasFDerivAt.comp z
    (hjet.differentiableAt one_ne_zero).hasFDerivAt
  have hjet_fd : fderiv ℝ (parJet u) z (dirVec none) =
      (0, parDeriv1 none u z.1 z.2, ∑ k : Fin n,
        qbPDeriv [none, some k] u z.1 z.2 • EuclideanSpace.single k (1 : ℝ)) := by
    have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
      ((hu.differentiableAt (by decide)).hasFDerivAt.prodMk (hasFDerivAt_grad_parJet hu))
    have hpar : parJet u = fun x ↦ (x.1, uncurry u x, gradient (fun y ↦ u y x.2) x.1) := rfl
    rw [hpar, hprod.fderiv]
    simp [parDeriv1_def]
  change fderiv ℝ (Φ ∘ parJet u) z (dirVec none) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hjet_fd, clm_triple_decomp]
  simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  congr 1
  · simp [coeffDerivZ, mul_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : (∑ j : Fin n, qbPDeriv [none, some j] u z.1 z.2 •
        EuclideanSpace.single j (1 : ℝ)) k = qbPDeriv [none, some k] u z.1 z.2 := by
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hcoord, mul_comm]; rfl

lemma parDeriv1_comp_parJet_some {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hu : ContDiffAt ℝ 2 (uncurry u) z) (i : Fin n) :
    parDeriv1 (some i) (fun x t ↦ Φ (parJet u (x, t))) z.1 z.2 =
      coeffDerivX Φ i (parJet u z) +
      coeffDerivZ Φ (parJet u z) * parDeriv1 (some i) u z.1 z.2 +
      ∑ k : Fin n, coeffDerivP Φ k (parJet u z) * qbPDeriv [some i, some k] u z.1 z.2 := by
  have hjet : ContDiffAt ℝ (1 : ℕ) (parJet u) z := contDiffAt_parJet_nat (k := 1) hu
  have hcomp := (hΦ.contDiffAt.differentiableAt (by decide)).hasFDerivAt.comp z
    (hjet.differentiableAt one_ne_zero).hasFDerivAt
  have hjet_fd : fderiv ℝ (parJet u) z (dirVec (some i)) =
      (EuclideanSpace.single i (1 : ℝ), parDeriv1 (some i) u z.1 z.2, ∑ k : Fin n,
        qbPDeriv [some i, some k] u z.1 z.2 • EuclideanSpace.single k (1 : ℝ)) := by
    have hprod := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
      ((hu.differentiableAt (by decide)).hasFDerivAt.prodMk (hasFDerivAt_grad_parJet hu))
    have hpar : parJet u = fun x ↦ (x.1, uncurry u x, gradient (fun y ↦ u y x.2) x.1) := rfl
    rw [hpar, hprod.fderiv]
    simp [parDeriv1_def]
  change fderiv ℝ (Φ ∘ parJet u) z (dirVec (some i)) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hjet_fd, clm_triple_decomp]
  congr 1
  · congr 1
    · simp [coeffDerivX, EuclideanSpace.single]
    · simp [coeffDerivZ, mul_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : (∑ j : Fin n, qbPDeriv [some i, some j] u z.1 z.2 •
        EuclideanSpace.single j (1 : ℝ)) k = qbPDeriv [some i, some k] u z.1 z.2 := by
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hcoord, mul_comm]; rfl

/-- Uniform `C^{0,α}` bound on `Φ(x, u(x,t), ∇u(x,t))` for smooth `Φ` whenever `u` and its
spatial derivatives have uniform `HolderBoundOn` bounds on `S ⊆ Q_R`. -/
lemma holder_comp_parJet {R α B_u : ℝ} (hR : 0 < R) (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (_hBu : 0 ≤ B_u)
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ C ≥ 0, ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ S, DifferentiableAt ℝ (uncurry u) z) →
        HolderBoundOn α S B_u u →
        (∀ k : Fin n, HolderBoundOn α S B_u (parDeriv1 (some k) u)) →
        HolderBoundOn α S C (fun x t ↦ Φ (parJet u (x, t))) := by
  let M_p : ℝ := (n : ℝ) * B_u
  let K_box : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) :=
    closedBall 0 R ×ˢ Icc (-B_u) B_u ×ˢ closedBall 0 M_p
  have hK_cp : IsCompact K_box :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hK_cv : Convex ℝ K_box :=
    (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))
  obtain ⟨C₀, hC₀⟩ := hK_cp.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hK_cp.exists_bound_of_continuousOn
    (hΦ.continuous_fderiv (by decide)).continuousOn
  let CΦ : ℝ := max (max C₀ C₁) 0
  have hCΦ_nn : 0 ≤ CΦ := le_max_right _ _
  have hC₀_le : C₀ ≤ CΦ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁_le : C₁ ≤ CΦ := (le_max_right _ _).trans (le_max_left _ _)
  let C_q : ℝ := max ((3 * R) ^ (1 - α)) (max B_u ((n : ℝ) * B_u))
  refine ⟨max CΦ (CΦ * C_q), le_trans hCΦ_nn (le_max_left _ _),
    fun S hS u hu_d hu_h hDu_h ↦ ?_⟩
  have hmem_box : ∀ z ∈ S, parJet u z ∈ K_box := fun z hz ↦ by
    refine ⟨(hS hz).1, abs_le.mp (hu_h.2.1 z hz), mem_closedBall_zero_iff.mpr ?_⟩
    change ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M_p
    rw [gradient_eq_sum_parDeriv1 (hu_d z hz)]
    calc ‖∑ k : Fin n, parDeriv1 (some k) u z.1 z.2 • EuclideanSpace.single k (1 : ℝ)‖
        ≤ ∑ k : Fin n,
            ‖parDeriv1 (some k) u z.1 z.2 • EuclideanSpace.single k (1 : ℝ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, B_u := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, norm_euclideanSingle, mul_one]
          exact (hDu_h k).2.1 z hz
      _ = M_p := by simp [M_p]
  refine ⟨le_trans hCΦ_nn (le_max_left _ _), fun z hz ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
  · have h := (hC₀ (parJet u z) (hmem_box z hz)).trans hC₀_le
    simpa only [Real.norm_eq_abs] using h.trans (le_max_left _ _)
  · have hlip : |Φ (parJet u z₁) - Φ (parJet u z₂)| ≤
        CΦ * ‖parJet u z₁ - parJet u z₂‖ := by
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun q _ ↦ hΦ.differentiable (by decide) q)
        (fun q hq ↦ (hC₁ q hq).trans hC₁_le) hK_cv (hmem_box z₂ h2) (hmem_box z₁ h1)
      simpa only [Real.norm_eq_abs] using h
    have hpd_le : parabolicDist z₁ z₂ ≤ 3 * R := by
      rw [parabolicDist_def]
      have hx1 : ‖z₁.1‖ ≤ R := mem_closedBall_zero_iff.mp (hS h1).1
      have hx2 : ‖z₂.1‖ ≤ R := mem_closedBall_zero_iff.mp (hS h2).1
      have hx : ‖z₁.1 - z₂.1‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
      have ht1 := (hS h1).2; have ht2 := (hS h2).2
      have ht_abs : |z₁.2 - z₂.2| ≤ R ^ 2 := abs_le.mpr ⟨by linarith [ht1.1, ht2.2],
        by linarith [ht1.2, ht2.1]⟩
      have hrt : Real.sqrt |z₁.2 - z₂.2| ≤ R := by
        calc Real.sqrt |z₁.2 - z₂.2| ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt ht_abs
          _ = R := Real.sqrt_sq hR.le
      linarith
    have hfst : ‖z₁.1 - z₂.1‖ ≤ (3 * R) ^ (1 - α) * parabolicDist z₁ z₂ ^ α := by
      have hx_le : ‖z₁.1 - z₂.1‖ ≤ parabolicDist z₁ z₂ := by
        rw [parabolicDist_def]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      by_cases hd0 : parabolicDist z₁ z₂ = 0
      · have : ‖z₁.1 - z₂.1‖ = 0 := le_antisymm (hx_le.trans_eq hd0) (norm_nonneg _)
        rw [this]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
      · have hdp : 0 < parabolicDist z₁ z₂ :=
          lt_of_le_of_ne (parabolicDist_nonneg _ _) (Ne.symm hd0)
        calc ‖z₁.1 - z₂.1‖ ≤ parabolicDist z₁ z₂ := hx_le
          _ = parabolicDist z₁ z₂ ^ (1 - α) * parabolicDist z₁ z₂ ^ α := by
              rw [← Real.rpow_add hdp]; simp
          _ ≤ (3 * R) ^ (1 - α) * parabolicDist z₁ z₂ ^ α :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hdp.le hpd_le (by linarith))
                (Real.rpow_nonneg hdp.le _)
    have hgrad_sub :
        ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
        ((n : ℝ) * B_u) * parabolicDist z₁ z₂ ^ α := by
      rw [gradient_eq_sum_parDeriv1 (hu_d z₁ h1), gradient_eq_sum_parDeriv1 (hu_d z₂ h2),
        ← Finset.sum_sub_distrib]
      have hsub_eq : (∑ k : Fin n,
          (parDeriv1 (some k) u z₁.1 z₁.2 • EuclideanSpace.single k (1 : ℝ) -
            parDeriv1 (some k) u z₂.1 z₂.2 • EuclideanSpace.single k (1 : ℝ))) =
          ∑ k : Fin n,
            (parDeriv1 (some k) u z₁.1 z₁.2 - parDeriv1 (some k) u z₂.1 z₂.2) •
              EuclideanSpace.single k (1 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
      rw [hsub_eq]
      calc ‖∑ k : Fin n,
              (parDeriv1 (some k) u z₁.1 z₁.2 - parDeriv1 (some k) u z₂.1 z₂.2) •
                EuclideanSpace.single k (1 : ℝ)‖
          ≤ ∑ k : Fin n,
              ‖(parDeriv1 (some k) u z₁.1 z₁.2 - parDeriv1 (some k) u z₂.1 z₂.2) •
                EuclideanSpace.single k (1 : ℝ)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin n, B_u * parabolicDist z₁ z₂ ^ α := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, norm_euclideanSingle, mul_one]
            exact (hDu_h k).2.2 z₁ h1 z₂ h2
        _ = ((n : ℝ) * B_u) * parabolicDist z₁ z₂ ^ α := by simp [mul_assoc]
    have hq_norm : ‖parJet u z₁ - parJet u z₂‖ ≤ C_q * parabolicDist z₁ z₂ ^ α := by
      rw [Prod.norm_def, Prod.norm_def]
      refine max_le ?_ (max_le ?_ ?_)
      · exact hfst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
      · exact (hu_h.2.2 z₁ h1 z₂ h2).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
      · exact hgrad_sub.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    calc |Φ (parJet u z₁) - Φ (parJet u z₂)|
        ≤ CΦ * ‖parJet u z₁ - parJet u z₂‖ := hlip
      _ ≤ CΦ * (C_q * parabolicDist z₁ z₂ ^ α) := mul_le_mul_of_nonneg_left hq_norm hCΦ_nn
      _ = (CΦ * C_q) * parabolicDist z₁ z₂ ^ α := by ring
      _ ≤ max CΦ (CΦ * C_q) * parabolicDist z₁ z₂ ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)

/-- **Higher-order nonlinear composition Hölder bound**: for any smooth `Φ(x, z, p)` and any
direction list `L`, `qbPDeriv L (Φ ∘ parJet u)` satisfies a uniform `HolderBoundOn α S C` bound
(with `C` independent of `u` and `S ⊆ Q_R`) from `ContDiffAt ℝ (L.length + 1)` and
`HolderBoundOn α S B_u` on all `qbPDeriv M u` with `qbPWeight M ≤ qbPWeight L + 1`. -/
theorem holder_parDeriv_comp {R α B_u : ℝ} (hR : 0 < R) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hBu : 0 ≤ B_u) :
    ∀ k : ℕ, ∀ L : List (Option (Fin n)), L.length = k →
      ∀ Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ Φ →
      ∃ C ≥ 0, ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
        S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          (∀ z ∈ S, ContDiffAt ℝ (L.length + 1 : ℕ) (uncurry u) z) →
          (∀ M : List (Option (Fin n)), qbPWeight M ≤ qbPWeight L + 1 →
            HolderBoundOn α S B_u (qbPDeriv M u)) →
          HolderBoundOn α S C (qbPDeriv L (fun x t ↦ Φ (parJet u (x, t)))) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro L hlen Φ hΦ
    cases L with
    | nil =>
      obtain ⟨C, hC, hbd⟩ := holder_comp_parJet hR hα₀ hα₁ hBu hΦ
      refine ⟨C, hC, fun S hS u hu_cd hu_h ↦ hbd S hS u
        (fun z hz ↦ (hu_cd z hz).differentiableAt (by simp))
        (hu_h [] (by simp))
        (fun j ↦ hu_h [some j] (by simp))⟩
    | cons d L' =>
      have hperm_end : (d :: L').Perm (L' ++ [d]) :=
        (List.perm_append_singleton d L').symm
      have hlen' : L'.length < k := by simp [← hlen]
      have h_splits :
          ∀ (Ψ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
          ContDiff ℝ ∞ Ψ →
          ∃ B : (List (Option (Fin n)) × List (Option (Fin n))) → ℝ,
            (∀ p ∈ leibnizSplits L', 0 ≤ B p) ∧
            ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
              S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
              ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
                (∀ z ∈ S, ContDiffAt ℝ ((d :: L').length + 1 : ℕ) (uncurry u) z) →
                (∀ M, qbPWeight M ≤ qbPWeight (d :: L') + 1 →
                  HolderBoundOn α S B_u (qbPDeriv M u)) →
                ∀ p ∈ leibnizSplits L',
                  HolderBoundOn α S (B p) (qbPDeriv p.1 (fun x t ↦ Ψ (parJet u (x, t)))) := by
        intro Ψ hΨ
        have hex : ∀ p : List (Option (Fin n)) × List (Option (Fin n)),
            ∃ c ≥ 0, p ∈ leibnizSplits L' →
              ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
                S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
                ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
                  (∀ z ∈ S, ContDiffAt ℝ ((d :: L').length + 1 : ℕ) (uncurry u) z) →
                  (∀ M, qbPWeight M ≤ qbPWeight (d :: L') + 1 →
                    HolderBoundOn α S B_u (qbPDeriv M u)) →
                  HolderBoundOn α S c (qbPDeriv p.1 (fun x t ↦ Ψ (parJet u (x, t)))) := by
          intro p
          by_cases hp : p ∈ leibnizSplits L'
          · have hprops := leibnizSplits_mem_props hp
            have hlt : p.1.length < k := by omega
            obtain ⟨c, hc, hbd⟩ := ih p.1.length hlt p.1 rfl Ψ hΨ
            refine ⟨c, hc, fun _ S hS u hu_cd hu_h ↦ hbd S hS u
              (fun z hz ↦ (hu_cd z hz).of_le
                (by exact_mod_cast (show p.1.length + 1 ≤ (d :: L').length + 1 by simp; omega)))
              fun M hM ↦ hu_h M ?_⟩
            have hwd : qbPWeight L' ≤ qbPWeight (d :: L') := by
              cases d <;> simp
            omega
          · exact ⟨0, le_rfl, fun h ↦ (hp h).elim⟩
        choose B hB_nn hB_bd using hex
        exact ⟨B, fun p _ ↦ hB_nn p, fun S hS u hu_cd hu_h p hp ↦
          hB_bd p hp S hS u hu_cd hu_h⟩
      obtain ⟨Bz, hBz_nn, hBz⟩ := h_splits (coeffDerivZ Φ) (contDiff_coeffDerivZ hΦ)
      have hBp_ex : ∀ j : Fin n,
          ∃ B : (List (Option (Fin n)) × List (Option (Fin n))) → ℝ,
            (∀ p ∈ leibnizSplits L', 0 ≤ B p) ∧
            ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
              S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
              ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
                (∀ z ∈ S, ContDiffAt ℝ ((d :: L').length + 1 : ℕ) (uncurry u) z) →
                (∀ M, qbPWeight M ≤ qbPWeight (d :: L') + 1 →
                  HolderBoundOn α S B_u (qbPDeriv M u)) →
                ∀ p ∈ leibnizSplits L',
                  HolderBoundOn α S (B p)
                    (qbPDeriv p.1 (fun x t ↦ coeffDerivP Φ j (parJet u (x, t)))) :=
        fun j ↦ h_splits (coeffDerivP Φ j) (contDiff_coeffDerivP hΦ j)
      choose Bp hBp_nn hBp using hBp_ex
      cases d with
      | none =>
        let C_z : ℝ := ((leibnizSplits L').map (fun p ↦ 2 * Bz p * B_u)).sum
        let C_p : Fin n → ℝ := fun j ↦
          ((leibnizSplits L').map (fun p ↦ 2 * Bp j p * B_u)).sum
        let C_tot : ℝ := C_z + ∑ j : Fin n, C_p j
        have hCz_nn : 0 ≤ C_z := List.sum_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
          exact mul_nonneg (mul_nonneg (by norm_num) (hBz_nn p hp)) hBu
        have hCp_nn : ∀ j, 0 ≤ C_p j := fun j ↦ List.sum_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
          exact mul_nonneg (mul_nonneg (by norm_num) (hBp_nn j p hp)) hBu
        refine ⟨C_tot, add_nonneg hCz_nn (Finset.sum_nonneg fun j _ ↦ hCp_nn j),
          fun S hS u hu_cd hu_h ↦ ?_⟩
        have h1 : HolderBoundOn α S C_z (fun x t ↦
            ((leibnizSplits L').map (fun p ↦
              qbPDeriv p.1 (fun y s ↦ coeffDerivZ Φ (parJet u (y, s))) x t *
              qbPDeriv (p.2 ++ [none]) u x t)).sum) :=
          HolderBoundOn.list_sum (leibnizSplits L') (fun p ↦ 2 * Bz p * B_u) _ fun p hp ↦ by
            have hw := (leibnizSplits_mem_props hp).2.1
            have hM : qbPWeight (p.2 ++ [none]) ≤ qbPWeight (none :: L') + 1 := by
              rw [parWeight_append]; simp; omega
            exact (hBz S hS u hu_cd hu_h p hp).mul (hu_h _ hM)
        have h2 : HolderBoundOn α S (∑ j : Fin n, C_p j) (fun x t ↦
            ∑ j : Fin n, ((leibnizSplits L').map (fun p ↦
              qbPDeriv p.1 (fun y s ↦ coeffDerivP Φ j (parJet u (y, s))) x t *
              qbPDeriv (p.2 ++ [none, some j]) u x t)).sum) :=
          HolderBoundOn.finset_sum Finset.univ C_p _ fun j _ ↦
            HolderBoundOn.list_sum (leibnizSplits L') (fun p ↦ 2 * Bp j p * B_u) _ fun p hp ↦ by
              have hw := (leibnizSplits_mem_props hp).2.1
              have hM : qbPWeight (p.2 ++ [none, some j]) ≤ qbPWeight (none :: L') + 1 := by
                rw [parWeight_append]; simp; omega
              exact (hBp j S hS u hu_cd hu_h p hp).mul (hu_h _ hM)
        refine (h1.add h2).congr fun z hz ↦ ?_
        have hcd_z : ContDiffAt ℝ ((none :: L').length + 1 : ℕ) (uncurry u) z := hu_cd z hz
        have hcd_len2 : ContDiffAt ℝ (L'.length + 2 : ℕ) (uncurry u) z :=
          hcd_z.of_le (by exact_mod_cast (show L'.length + 2 ≤ (none :: L').length + 1 by simp))
        have hcd_len1 : ContDiffAt ℝ (L'.length + 1 : ℕ) (uncurry u) z :=
          hcd_len2.of_le (by exact_mod_cast Nat.le_succ _)
        have hcd_2 : ContDiffAt ℝ 2 (uncurry u) z :=
          hcd_len2.of_le (by exact_mod_cast (show 2 ≤ L'.length + 2 by omega))
        have hcomp_cd : ContDiffAt ℝ ((none :: L').length : ℕ)
            (uncurry (fun x t ↦ Φ (parJet u (x, t)))) z :=
          contDiffAt_comp_parJet_nat hΦ hcd_z
        have hpe := qbPDeriv_perm hperm_end hcomp_cd
        rw [hpe, parDeriv_append]
        have hev_eq : uncurry (qbPDeriv [none] (fun x t ↦ Φ (parJet u (x, t)))) =ᶠ[𝓝 z]
            uncurry (fun x t ↦ coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [none] u x t +
              ∑ j : Fin n, coeffDerivP Φ j (parJet u (x, t)) *
                qbPDeriv [none, some j] u x t) :=
          (hcd_2.eventually (by decide)).mono fun w hw ↦
            parDeriv1_comp_parJet_none hΦ hw
        have hcongr := (parDeriv_congr_eventually hev_eq L').self_of_nhds
        change _ = uncurry (qbPDeriv L' (qbPDeriv [none] (fun x t ↦ Φ (parJet u (x, t))))) z
        rw [hcongr]
        have hcd_z_cf : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivZ Φ (parJet u (x, t)))) z :=
          contDiffAt_comp_parJet_nat (contDiff_coeffDerivZ hΦ) hcd_len1
        have hcd_z_u : ContDiffAt ℝ (L'.length : ℕ) (uncurry (qbPDeriv [none] u)) z :=
          contDiffAt_parDeriv_nat [none] hcd_len1
        have hcd_p_cf : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivP Φ j (parJet u (x, t)))) z := fun j ↦
          contDiffAt_comp_parJet_nat (contDiff_coeffDerivP hΦ j) hcd_len1
        have hcd_p_u : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (qbPDeriv [none, some j] u)) z := fun j ↦
          contDiffAt_parDeriv_nat [none, some j] hcd_len2
        have hcd_zu : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [none] u x t)) z :=
          hcd_z_cf.mul hcd_z_u
        have hcd_pu_term : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivP Φ j (parJet u (x, t)) *
              qbPDeriv [none, some j] u x t)) z := fun j ↦ (hcd_p_cf j).mul (hcd_p_u j)
        have hcd_pu_sum : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ ∑ j : Fin n, coeffDerivP Φ j (parJet u (x, t)) *
              qbPDeriv [none, some j] u x t)) z :=
          ContDiffAt.sum fun j _ ↦ hcd_pu_term j
        change _ = qbPDeriv L' (fun x t ↦
          coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [none] u x t +
          ∑ j : Fin n, coeffDerivP Φ j (parJet u (x, t)) *
            qbPDeriv [none, some j] u x t) z.1 z.2
        rw [parDeriv_add L' hcd_zu hcd_pu_sum,
          parDeriv_finset_sum Finset.univ L' (fun j _ ↦ hcd_pu_term j),
          parDeriv_mul_eq L' hcd_z_cf hcd_z_u]
        congr 1
        · simp only [parDeriv_append]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [parDeriv_mul_eq L' (hcd_p_cf j) (hcd_p_u j)]
          simp only [parDeriv_append]
      | some i =>
        obtain ⟨Cx, hCx_nn, hCx⟩ := ih L'.length hlen' L' rfl
          (coeffDerivX Φ i) (contDiff_coeffDerivX hΦ i)
        let C_z : ℝ := ((leibnizSplits L').map (fun p ↦ 2 * Bz p * B_u)).sum
        let C_p : Fin n → ℝ := fun j ↦
          ((leibnizSplits L').map (fun p ↦ 2 * Bp j p * B_u)).sum
        let C_tot : ℝ := Cx + C_z + ∑ j : Fin n, C_p j
        have hCz_nn : 0 ≤ C_z := List.sum_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
          exact mul_nonneg (mul_nonneg (by norm_num) (hBz_nn p hp)) hBu
        have hCp_nn : ∀ j, 0 ≤ C_p j := fun j ↦ List.sum_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
          exact mul_nonneg (mul_nonneg (by norm_num) (hBp_nn j p hp)) hBu
        refine ⟨C_tot, add_nonneg (add_nonneg hCx_nn hCz_nn)
          (Finset.sum_nonneg fun j _ ↦ hCp_nn j), fun S hS u hu_cd hu_h ↦ ?_⟩
        have h0 : HolderBoundOn α S Cx
            (qbPDeriv L' (fun x t ↦ coeffDerivX Φ i (parJet u (x, t)))) :=
          hCx S hS u
            (fun z hz ↦ (hu_cd z hz).of_le
              (by exact_mod_cast (show L'.length + 1 ≤ (some i :: L').length + 1 by simp)))
            fun M hM ↦ hu_h M (by simp; omega)
        have h1 : HolderBoundOn α S C_z (fun x t ↦
            ((leibnizSplits L').map (fun p ↦
              qbPDeriv p.1 (fun y s ↦ coeffDerivZ Φ (parJet u (y, s))) x t *
              qbPDeriv (p.2 ++ [some i]) u x t)).sum) :=
          HolderBoundOn.list_sum (leibnizSplits L') (fun p ↦ 2 * Bz p * B_u) _ fun p hp ↦ by
            have hw := (leibnizSplits_mem_props hp).2.1
            have hM : qbPWeight (p.2 ++ [some i]) ≤ qbPWeight (some i :: L') + 1 := by
              rw [parWeight_append]; simp; omega
            exact (hBz S hS u hu_cd hu_h p hp).mul (hu_h _ hM)
        have h2 : HolderBoundOn α S (∑ j : Fin n, C_p j) (fun x t ↦
            ∑ j : Fin n, ((leibnizSplits L').map (fun p ↦
              qbPDeriv p.1 (fun y s ↦ coeffDerivP Φ j (parJet u (y, s))) x t *
              qbPDeriv (p.2 ++ [some i, some j]) u x t)).sum) :=
          HolderBoundOn.finset_sum Finset.univ C_p _ fun j _ ↦
            HolderBoundOn.list_sum (leibnizSplits L') (fun p ↦ 2 * Bp j p * B_u) _ fun p hp ↦ by
              have hw := (leibnizSplits_mem_props hp).2.1
              have hM : qbPWeight (p.2 ++ [some i, some j]) ≤ qbPWeight (some i :: L') + 1 := by
                rw [parWeight_append]; simp; omega
              exact (hBp j S hS u hu_cd hu_h p hp).mul (hu_h _ hM)
        refine ((h0.add h1).add h2).congr fun z hz ↦ ?_
        have hcd_z : ContDiffAt ℝ ((some i :: L').length + 1 : ℕ) (uncurry u) z := hu_cd z hz
        have hcd_len2 : ContDiffAt ℝ (L'.length + 2 : ℕ) (uncurry u) z :=
          hcd_z.of_le (by exact_mod_cast (show L'.length + 2 ≤ (some i :: L').length + 1 by simp))
        have hcd_len1 : ContDiffAt ℝ (L'.length + 1 : ℕ) (uncurry u) z :=
          hcd_len2.of_le (by exact_mod_cast Nat.le_succ _)
        have hcd_2 : ContDiffAt ℝ 2 (uncurry u) z :=
          hcd_len2.of_le (by exact_mod_cast (show 2 ≤ L'.length + 2 by omega))
        have hcomp_cd : ContDiffAt ℝ ((some i :: L').length : ℕ)
            (uncurry (fun x t ↦ Φ (parJet u (x, t)))) z :=
          contDiffAt_comp_parJet_nat hΦ hcd_z
        have hpe := qbPDeriv_perm hperm_end hcomp_cd
        rw [hpe, parDeriv_append]
        have hev_eq : uncurry (qbPDeriv [some i] (fun x t ↦ Φ (parJet u (x, t)))) =ᶠ[𝓝 z]
            uncurry (fun x t ↦ coeffDerivX Φ i (parJet u (x, t)) +
              coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [some i] u x t +
              ∑ j : Fin n, coeffDerivP Φ j (parJet u (x, t)) *
                qbPDeriv [some i, some j] u x t) :=
          (hcd_2.eventually (by decide)).mono fun w hw ↦
            parDeriv1_comp_parJet_some hΦ hw i
        have hcongr := (parDeriv_congr_eventually hev_eq L').self_of_nhds
        change _ = uncurry (qbPDeriv L' (qbPDeriv [some i] (fun x t ↦ Φ (parJet u (x, t))))) z
        rw [hcongr]
        have hcd_x_cf : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivX Φ i (parJet u (x, t)))) z :=
          contDiffAt_comp_parJet_nat (contDiff_coeffDerivX hΦ i) hcd_len1
        have hcd_z_cf : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivZ Φ (parJet u (x, t)))) z :=
          contDiffAt_comp_parJet_nat (contDiff_coeffDerivZ hΦ) hcd_len1
        have hcd_z_u : ContDiffAt ℝ (L'.length : ℕ) (uncurry (qbPDeriv [some i] u)) z :=
          contDiffAt_parDeriv_nat [some i] hcd_len1
        have hcd_p_cf : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivP Φ j (parJet u (x, t)))) z := fun j ↦
          contDiffAt_comp_parJet_nat (contDiff_coeffDerivP hΦ j) hcd_len1
        have hcd_p_u : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (qbPDeriv [some i, some j] u)) z := fun j ↦
          contDiffAt_parDeriv_nat [some i, some j] hcd_len2
        have hcd_zu : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [some i] u x t)) z :=
          hcd_z_cf.mul hcd_z_u
        have hcd_xzu : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivX Φ i (parJet u (x, t)) +
              coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [some i] u x t)) z :=
          hcd_x_cf.add hcd_zu
        have hcd_pu_term : ∀ j : Fin n, ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ coeffDerivP Φ j (parJet u (x, t)) *
              qbPDeriv [some i, some j] u x t)) z := fun j ↦ (hcd_p_cf j).mul (hcd_p_u j)
        have hcd_pu_sum : ContDiffAt ℝ (L'.length : ℕ)
            (uncurry (fun x t ↦ ∑ j : Fin n, coeffDerivP Φ j (parJet u (x, t)) *
              qbPDeriv [some i, some j] u x t)) z :=
          ContDiffAt.sum fun j _ ↦ hcd_pu_term j
        change _ = qbPDeriv L' (fun x t ↦
          coeffDerivX Φ i (parJet u (x, t)) +
          coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [some i] u x t +
          ∑ j : Fin n, coeffDerivP Φ j (parJet u (x, t)) *
            qbPDeriv [some i, some j] u x t) z.1 z.2
        rw [parDeriv_add L' hcd_xzu hcd_pu_sum,
          parDeriv_add L' hcd_x_cf hcd_zu,
          parDeriv_finset_sum Finset.univ L' (fun j _ ↦ hcd_pu_term j),
          parDeriv_mul_eq L' hcd_z_cf hcd_z_u]
        congr 1
        · congr 1; simp only [parDeriv_append]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [parDeriv_mul_eq L' (hcd_p_cf j) (hcd_p_u j)]
          simp only [parDeriv_append]

/-- **Pure time-derivative nonlinear composition splitting**: for `m ≥ 1`,
`∂_t^m (Φ ∘ parJet u)` splits as
`Φ_z(parJet u) ∂_t^m u + ∑_k Φ_{p_k}(parJet u) ∂_k ∂_t^m u + R`,
where the remainder `R` satisfies a uniform `HolderBoundOn α S C` bound depending only on
`ContDiffAt ℝ (m + 1)` and derivatives of `u` of parabolic weight `≤ 2 * m - 1`. -/
theorem parDeriv_timePow_comp_split {R α B_u : ℝ} (hR : 0 < R) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hBu : 0 ≤ B_u) {m : ℕ} (hm : 1 ≤ m)
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ C ≥ 0, ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ S, ContDiffAt ℝ (m + 1 : ℕ) (uncurry u) z) →
        (∀ M : List (Option (Fin n)), qbPWeight M ≤ 2 * m - 1 →
          HolderBoundOn α S B_u (qbPDeriv M u)) →
        HolderBoundOn α S C (fun x t ↦
          qbPDeriv (List.replicate m none) (fun y s ↦ Φ (parJet u (y, s))) x t -
          (coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv (List.replicate m none) u x t +
            ∑ k : Fin n, coeffDerivP Φ k (parJet u (x, t)) *
              qbPDeriv (some k :: List.replicate m none) u x t)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  let L' : List (Option (Fin n)) := List.replicate m' none
  have hL'_none : ∀ d ∈ L', d = none := fun d hd ↦ (List.mem_replicate.mp hd).2
  have hL'_wt : qbPWeight L' = 2 * m' := parWeight_replicate_none m'
  have h_rem_bound :
      ∀ (Ψ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ Ψ →
      ∃ B : (List (Option (Fin n)) × List (Option (Fin n))) → ℝ,
        (∀ p ∈ leibnizRem L', 0 ≤ B p) ∧
        ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
          S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
            (∀ z ∈ S, ContDiffAt ℝ (m' + 1 + 1 : ℕ) (uncurry u) z) →
            (∀ M, qbPWeight M ≤ 2 * (m' + 1) - 1 →
              HolderBoundOn α S B_u (qbPDeriv M u)) →
            ∀ p ∈ leibnizRem L',
              HolderBoundOn α S (B p) (qbPDeriv p.1 (fun x t ↦ Ψ (parJet u (x, t)))) := by
    intro Ψ hΨ
    have hex : ∀ p : List (Option (Fin n)) × List (Option (Fin n)),
        ∃ c ≥ 0, p ∈ leibnizRem L' →
          ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
            S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
            ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
              (∀ z ∈ S, ContDiffAt ℝ (m' + 1 + 1 : ℕ) (uncurry u) z) →
              (∀ M, qbPWeight M ≤ 2 * (m' + 1) - 1 →
                HolderBoundOn α S B_u (qbPDeriv M u)) →
              HolderBoundOn α S c (qbPDeriv p.1 (fun x t ↦ Ψ (parJet u (x, t)))) := by
      intro p
      by_cases hp : p ∈ leibnizRem L'
      · have hprops := leibnizRem_mem_props hp
        obtain ⟨c, hc, hbd⟩ :=
          holder_parDeriv_comp hR hα₀ hα₁ hBu p.1.length p.1 rfl Ψ hΨ
        refine ⟨c, hc, fun _ S hS u hu_cd hu_h ↦ hbd S hS u
          (fun z hz ↦ (hu_cd z hz).of_le
            (by exact_mod_cast (show p.1.length + 1 ≤ m' + 1 + 1 by
              have : L'.length = m' := List.length_replicate; omega)))
          fun M hM ↦ hu_h M ?_⟩
        omega
      · exact ⟨0, le_rfl, fun h ↦ (hp h).elim⟩
    choose B hB_nn hB_bd using hex
    exact ⟨B, fun p _ ↦ hB_nn p, fun S hS u hu_cd hu_h p hp ↦
      hB_bd p hp S hS u hu_cd hu_h⟩
  obtain ⟨Bz, hBz_nn, hBz⟩ := h_rem_bound (coeffDerivZ Φ) (contDiff_coeffDerivZ hΦ)
  have hBp_ex : ∀ k : Fin n,
      ∃ B : (List (Option (Fin n)) × List (Option (Fin n))) → ℝ,
        (∀ p ∈ leibnizRem L', 0 ≤ B p) ∧
        ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
          S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
            (∀ z ∈ S, ContDiffAt ℝ (m' + 1 + 1 : ℕ) (uncurry u) z) →
            (∀ M, qbPWeight M ≤ 2 * (m' + 1) - 1 →
              HolderBoundOn α S B_u (qbPDeriv M u)) →
            ∀ p ∈ leibnizRem L',
              HolderBoundOn α S (B p)
                (qbPDeriv p.1 (fun x t ↦ coeffDerivP Φ k (parJet u (x, t)))) :=
    fun k ↦ h_rem_bound (coeffDerivP Φ k) (contDiff_coeffDerivP hΦ k)
  choose Bp hBp_nn hBp using hBp_ex
  let C_z : ℝ := ((leibnizRem L').map (fun p ↦ 2 * Bz p * B_u)).sum
  let C_p : Fin n → ℝ := fun k ↦ ((leibnizRem L').map (fun p ↦ 2 * Bp k p * B_u)).sum
  have hCz_nn : 0 ≤ C_z := List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    exact mul_nonneg (mul_nonneg (by norm_num) (hBz_nn p hp)) hBu
  have hCp_nn : ∀ k, 0 ≤ C_p k := fun k ↦ List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    exact mul_nonneg (mul_nonneg (by norm_num) (hBp_nn k p hp)) hBu
  refine ⟨C_z + ∑ k : Fin n, C_p k,
    add_nonneg hCz_nn (Finset.sum_nonneg fun k _ ↦ hCp_nn k), fun S hS u hu_cd hu_h ↦ ?_⟩
  have hp1_wt_ge2 : ∀ p ∈ leibnizRem L', 2 ≤ qbPWeight p.1 := fun p hp ↦ by
    have ⟨hne, _, _, _, hall⟩ := leibnizRem_mem_props hp
    have h1 := (hall hL'_none).1
    cases hL1 : p.1 with
    | nil => exact (hne hL1).elim
    | cons d rest =>
      have hd : d = none := h1 d (by simp [hL1])
      subst hd; simp
  have h1 : HolderBoundOn α S C_z (fun x t ↦
      ((leibnizRem L').map (fun p ↦
        qbPDeriv p.1 (fun y s ↦ coeffDerivZ Φ (parJet u (y, s))) x t *
        qbPDeriv (p.2 ++ [none]) u x t)).sum) :=
    HolderBoundOn.list_sum (leibnizRem L') (fun p ↦ 2 * Bz p * B_u) _ fun p hp ↦ by
      have hw := (leibnizRem_mem_props hp).2.2.1
      have h2 := hp1_wt_ge2 p hp
      have hM : qbPWeight (p.2 ++ [none]) ≤ 2 * (m' + 1) - 1 := by
        rw [parWeight_append]; simp; omega
      exact (hBz S hS u hu_cd hu_h p hp).mul (hu_h _ hM)
  have h2 : HolderBoundOn α S (∑ k : Fin n, C_p k) (fun x t ↦
      ∑ k : Fin n, ((leibnizRem L').map (fun p ↦
        qbPDeriv p.1 (fun y s ↦ coeffDerivP Φ k (parJet u (y, s))) x t *
        qbPDeriv (p.2 ++ [none, some k]) u x t)).sum) :=
    HolderBoundOn.finset_sum Finset.univ C_p _ fun k _ ↦
      HolderBoundOn.list_sum (leibnizRem L') (fun p ↦ 2 * Bp k p * B_u) _ fun p hp ↦ by
        have hw := (leibnizRem_mem_props hp).2.2.1
        have h2' := hp1_wt_ge2 p hp
        have hM : qbPWeight (p.2 ++ [none, some k]) ≤ 2 * (m' + 1) - 1 := by
          rw [parWeight_append]; simp; omega
        exact (hBp k S hS u hu_cd hu_h p hp).mul (hu_h _ hM)
  refine (h1.add h2).congr fun z hz ↦ ?_
  have hcd_z : ContDiffAt ℝ (m' + 1 + 1 : ℕ) (uncurry u) z := hu_cd z hz
  have hL'_len : L'.length = m' := List.length_replicate
  have hcd_len2 : ContDiffAt ℝ (L'.length + 2 : ℕ) (uncurry u) z :=
    hcd_z.of_le (by exact_mod_cast (show L'.length + 2 ≤ m' + 1 + 1 by omega))
  have hcd_len1 : ContDiffAt ℝ (L'.length + 1 : ℕ) (uncurry u) z :=
    hcd_len2.of_le (by exact_mod_cast Nat.le_succ _)
  have hcd_2 : ContDiffAt ℝ 2 (uncurry u) z :=
    hcd_len2.of_le (by exact_mod_cast (show 2 ≤ L'.length + 2 by omega))
  have hrep_eq : List.replicate (m' + 1) (none : Option (Fin n)) = L' ++ [none] := by
    dsimp only [L']; rw [List.replicate_succ']
  rw [hrep_eq, parDeriv_append]
  have hev_eq : uncurry (qbPDeriv [none] (fun x t ↦ Φ (parJet u (x, t)))) =ᶠ[𝓝 z]
      uncurry (fun x t ↦ coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [none] u x t +
        ∑ k : Fin n, coeffDerivP Φ k (parJet u (x, t)) *
          qbPDeriv [none, some k] u x t) :=
    (hcd_2.eventually (by decide)).mono fun w hw ↦
      parDeriv1_comp_parJet_none hΦ hw
  have hcongr := (parDeriv_congr_eventually hev_eq L').self_of_nhds
  have hcd_z_cf : ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (fun x t ↦ coeffDerivZ Φ (parJet u (x, t)))) z :=
    contDiffAt_comp_parJet_nat (contDiff_coeffDerivZ hΦ) hcd_len1
  have hcd_z_u : ContDiffAt ℝ (L'.length : ℕ) (uncurry (qbPDeriv [none] u)) z :=
    contDiffAt_parDeriv_nat [none] hcd_len1
  have hcd_p_cf : ∀ k : Fin n, ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (fun x t ↦ coeffDerivP Φ k (parJet u (x, t)))) z := fun k ↦
    contDiffAt_comp_parJet_nat (contDiff_coeffDerivP hΦ k) hcd_len1
  have hcd_p_u : ∀ k : Fin n, ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (qbPDeriv [none, some k] u)) z := fun k ↦
    contDiffAt_parDeriv_nat [none, some k] hcd_len2
  have hcd_zu : ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (fun x t ↦ coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [none] u x t)) z :=
    hcd_z_cf.mul hcd_z_u
  have hcd_pu_term : ∀ k : Fin n, ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (fun x t ↦ coeffDerivP Φ k (parJet u (x, t)) *
        qbPDeriv [none, some k] u x t)) z := fun k ↦ (hcd_p_cf k).mul (hcd_p_u k)
  have hcd_pu_sum : ContDiffAt ℝ (L'.length : ℕ)
      (uncurry (fun x t ↦ ∑ k : Fin n, coeffDerivP Φ k (parJet u (x, t)) *
        qbPDeriv [none, some k] u x t)) z :=
    ContDiffAt.sum fun k _ ↦ hcd_pu_term k
  have hexpand : qbPDeriv L' (qbPDeriv [none] (fun y s ↦ Φ (parJet u (y, s)))) z.1 z.2 =
      coeffDerivZ Φ (parJet u z) * qbPDeriv (L' ++ [none]) u z.1 z.2 +
      ((leibnizRem L').map (fun p ↦
        qbPDeriv p.1 (fun y s ↦ coeffDerivZ Φ (parJet u (y, s))) z.1 z.2 *
        qbPDeriv (p.2 ++ [none]) u z.1 z.2)).sum +
      ((∑ k : Fin n, coeffDerivP Φ k (parJet u z) *
          qbPDeriv (some k :: (L' ++ [none])) u z.1 z.2) +
       ∑ k : Fin n, ((leibnizRem L').map (fun p ↦
          qbPDeriv p.1 (fun y s ↦ coeffDerivP Φ k (parJet u (y, s))) z.1 z.2 *
          qbPDeriv (p.2 ++ [none, some k]) u z.1 z.2)).sum) := by
    change uncurry (qbPDeriv L' (qbPDeriv [none] (fun y s ↦ Φ (parJet u (y, s))))) z = _
    rw [hcongr]
    change qbPDeriv L' (fun x t ↦
      coeffDerivZ Φ (parJet u (x, t)) * qbPDeriv [none] u x t +
      ∑ k : Fin n, coeffDerivP Φ k (parJet u (x, t)) *
        qbPDeriv [none, some k] u x t) z.1 z.2 = _
    rw [parDeriv_add L' hcd_zu hcd_pu_sum,
      parDeriv_finset_sum Finset.univ L' (fun k _ ↦ hcd_pu_term k),
      parDeriv_mul_rem L' hcd_z_cf hcd_z_u]
    congr 1
    · simp only [parDeriv_append]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [parDeriv_mul_rem L' (hcd_p_cf k) (hcd_p_u k)]
      congr 1
      · rw [← parDeriv_append]
        have hperm : (L' ++ [none, some k]).Perm (some k :: (L' ++ [none])) := by
          have h1 : L' ++ [none, some k] = (L' ++ [none]) ++ [some k] := by simp
          rw [h1]; exact List.perm_append_singleton (some k) (L' ++ [none])
        have hcd_perm : ContDiffAt ℝ ((L' ++ [none, some k]).length : ℕ) (uncurry u) z :=
          hcd_len2.of_le (by exact_mod_cast (show (L' ++ [none, some k]).length ≤ L'.length + 2
            by simp))
        rw [qbPDeriv_perm hperm hcd_perm]
      · simp only [parDeriv_append]
  rw [hexpand]
  ring

end ParabolicHolderAlgebra

end TauCeti.PDE

end
