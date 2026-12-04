/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticResolvent
public import TauCeti.Analysis.Pseudodifferential.Kernel
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Parameter-Dependent Elliptic Parametrix Symbols

Foundations for the parameter-dependent left parametrix symbol expansion of powers
`(Δ₁ + μ^{2d} · id)^N` of the elliptic Laplacian `Δ₁ = D^* D` in each chart of a `BallAtlas`.

## Main declarations

- `PaperLib.Geometry.IndexTheory.IsParamHomog`: smoothness and integer `(ξ, μ)`-homogeneity on
  the elliptic cone `U × {(ξ, μ) | 0 ≤ μ ∧ (ξ ≠ 0 ∨ 0 < μ)}` over a spatial domain
  `U : Set (CoordinateSpace n)`, together with uniform compactness bounds, cutoff packaging into
  `TauCeti.Symbol`, and iterated frequency Laplacian estimates.
- `PaperLib.Geometry.IndexTheory.laplacianPosPow`, `PaperLib.Geometry.IndexTheory.paramPrincipal`:
  powers of `Δ₁` and the parameter-dependent principal symbol `(i^{2d} σ_{Δ₁}(y, ξ) + μ^{2d} I)^N`.
- `PaperLib.Geometry.IndexTheory.symDiffWord`, `PaperLib.Geometry.IndexTheory.symDiffWordSym`,
  `PaperLib.Geometry.IndexTheory.symDiffWord_eq_revzip_sum`,
  `PaperLib.Geometry.IndexTheory.coordinateDeriv_quantizeSchwartzValue_word`: symbolic
  differentiation under quantization.
-/

open scoped Manifold ContDiff RealInnerProductSpace FourierTransform SchwartzMap LineDeriv
open MeasureTheory Filter Topology Real Bundle
open PaperLib.Analysis.Calculus

noncomputable section

namespace PaperLib.Geometry.IndexTheory

open TauCeti

open PaperLib

/-! ### Parameter-homogeneous symbols on the elliptic cone -/

section ParamHomog

variable {n : ℕ}

/-- Smoothness and integer homogeneity of degree `δ` in `(ξ, μ)` on the elliptic cone
`{(y, ξ, μ) | y ∈ U ∧ 0 ≤ μ ∧ (ξ ≠ 0 ∨ 0 < μ)}`. -/
@[expose] public def IsParamHomog {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (U : Set (CoordinateSpace n)) (δ : ℤ)
    (f : CoordinateSpace n × CoordinateSpace n × ℝ → A) : Prop :=
  (∀ y ∈ U, ∀ (ξ : CoordinateSpace n) (μ : ℝ),
    0 ≤ μ → (ξ ≠ 0 ∨ 0 < μ) → ContDiffAt ℝ ∞ f (y, ξ, μ)) ∧
  (∀ y ∈ U, ∀ (ξ : CoordinateSpace n) (μ t : ℝ),
    0 ≤ μ → (ξ ≠ 0 ∨ 0 < μ) → 0 < t →
      f (y, t • ξ, t * μ) = (t ^ δ : ℝ) • f (y, ξ, μ))

/-- The zero function is parameter-homogeneous of every integer degree `δ` on any domain `U`. -/
public theorem IsParamHomog.zero {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (U : Set (CoordinateSpace n)) (δ : ℤ) :
    IsParamHomog U δ (0 : CoordinateSpace n × CoordinateSpace n × ℝ → A) :=
  ⟨fun _ _ _ _ _ _ ↦ contDiffAt_const, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Closure of `IsParamHomog U δ` under pointwise addition. -/
public theorem IsParamHomog.add {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set (CoordinateSpace n)} {δ : ℤ}
    {f g : CoordinateSpace n × CoordinateSpace n × ℝ → A}
    (hf : IsParamHomog U δ f) (hg : IsParamHomog U δ g) :
    IsParamHomog U δ (fun q ↦ f q + g q) :=
  ⟨fun y hy ξ μ hμ hne ↦ (hf.1 y hy ξ μ hμ hne).add (hg.1 y hy ξ μ hμ hne),
    fun y hy ξ μ t hμ hne ht ↦ by
      dsimp only
      rw [hf.2 y hy ξ μ t hμ hne ht, hg.2 y hy ξ μ t hμ hne ht, smul_add]⟩

/-- Closure of `IsParamHomog U δ` under pointwise negation. -/
public theorem IsParamHomog.neg {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set (CoordinateSpace n)} {δ : ℤ}
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → A} (hf : IsParamHomog U δ f) :
    IsParamHomog U δ (fun q ↦ -f q) :=
  ⟨fun y hy ξ μ hμ hne ↦ (hf.1 y hy ξ μ hμ hne).neg,
    fun y hy ξ μ t hμ hne ht ↦ by dsimp only; rw [hf.2 y hy ξ μ t hμ hne ht, smul_neg]⟩

/-- Closure of `IsParamHomog U δ` under constant scalar multiplication. -/
public theorem IsParamHomog.const_smul {𝕜 A : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace 𝕜 A] [IsScalarTower ℝ 𝕜 A]
    {U : Set (CoordinateSpace n)} {δ : ℤ}
    (c : 𝕜) {f : CoordinateSpace n × CoordinateSpace n × ℝ → A} (hf : IsParamHomog U δ f) :
    IsParamHomog U δ (fun q ↦ c • f q) :=
  ⟨fun y hy ξ μ hμ hne ↦ (hf.1 y hy ξ μ hμ hne).const_smul c,
    fun y hy ξ μ t hμ hne ht ↦ by
      dsimp only
      rw [hf.2 y hy ξ μ t hμ hne ht, smul_comm]⟩

/-- Closure of `IsParamHomog U δ` under finite `Finset` sums. -/
public theorem IsParamHomog.sum {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set (CoordinateSpace n)} {δ : ℤ}
    (s : Finset ι) (f : ι → CoordinateSpace n × CoordinateSpace n × ℝ → A)
    (hf : ∀ a ∈ s, IsParamHomog U δ (f a)) :
    IsParamHomog U δ (fun q ↦ ∑ a ∈ s, f a q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun q ↦ ∑ a ∈ (∅ : Finset ι), f a q) =
        (0 : CoordinateSpace n × CoordinateSpace n × ℝ → A) := by funext q; simp
    rw [h0]
    exact IsParamHomog.zero U δ
  | insert a s ha ih =>
    have h1 : (fun q ↦ ∑ b ∈ insert a s, f b q) = fun q ↦ f a q + ∑ b ∈ s, f b q := by
      funext q; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Closure of `IsParamHomog U δ` under finite `List` sums. -/
public theorem IsParamHomog.list_sum {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set (CoordinateSpace n)} {δ : ℤ}
    (L : List (CoordinateSpace n × CoordinateSpace n × ℝ → A))
    (hL : ∀ f ∈ L, IsParamHomog U δ f) :
    IsParamHomog U δ (fun q ↦ (L.map (fun f ↦ f q)).sum) := by
  induction L with
  | nil =>
    have h0 : (fun q ↦ (List.map (fun f ↦ f q)
        ([] : List (CoordinateSpace n × CoordinateSpace n × ℝ → A))).sum) =
        (0 : CoordinateSpace n × CoordinateSpace n × ℝ → A) := by funext q; simp
    rw [h0]
    exact IsParamHomog.zero U δ
  | cons f fs ih =>
    have h1 : (fun q ↦ ((f :: fs).map (fun g ↦ g q)).sum) =
        fun q ↦ f q + (fs.map (fun g ↦ g q)).sum := by
      funext q; simp
    rw [h1]
    exact (hL f (List.mem_cons_self ..)).add (ih fun g hg ↦ hL g (List.mem_cons_of_mem f hg))

/-- A smooth purely spatial function `y ↦ g y` is parameter-homogeneous of degree `0`. -/
public theorem IsParamHomog.ofSpatial {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (U : Set (CoordinateSpace n)) {g : CoordinateSpace n → A} (hg : ContDiff ℝ ∞ g) :
    IsParamHomog U (0 : ℤ) (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦ g q.1) :=
  ⟨fun _ _ _ _ _ _ ↦ (hg.comp contDiff_fst).contDiffAt,
    fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Pointwise complex scalar multiplication adds degrees of parameter-homogeneous symbols. -/
public theorem IsParamHomog.smul_complex {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] {U : Set (CoordinateSpace n)} {δ₁ δ₂ : ℤ}
    {c : CoordinateSpace n × CoordinateSpace n × ℝ → ℂ}
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → A}
    (hc : IsParamHomog U δ₁ c) (hf : IsParamHomog U δ₂ f) :
    IsParamHomog U (δ₁ + δ₂) (fun q ↦ c q • f q) :=
  ⟨fun y hy ξ μ hμ hne ↦ (hc.1 y hy ξ μ hμ hne).smul (hf.1 y hy ξ μ hμ hne),
    fun y hy ξ μ t hμ hne ht ↦ by
      dsimp only
      rw [hc.2 y hy ξ μ t hμ hne ht, hf.2 y hy ξ μ t hμ hne ht, smul_assoc,
        smul_comm (t ^ δ₁ : ℝ), smul_smul, ← zpow_add₀ ht.ne', add_comm, smul_comm]⟩

/-- Pointwise composition of continuous linear maps adds degrees of parameter-homogeneous
symbols. -/
public theorem IsParamHomog.comp {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {U : Set (CoordinateSpace n)} {δ₁ δ₂ : ℤ}
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → W →L[ℂ] X}
    {g : CoordinateSpace n × CoordinateSpace n × ℝ → V →L[ℂ] W}
    (hf : IsParamHomog U δ₁ f) (hg : IsParamHomog U δ₂ g) :
    IsParamHomog U (δ₁ + δ₂) (fun q ↦ (f q).comp (g q)) := by
  refine ⟨fun y hy ξ μ hμ hne ↦
      ((ContinuousLinearMap.compL ℂ V W X).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff
        |>.contDiffAt.comp _ ((hf.1 y hy ξ μ hμ hne).prodMk (hg.1 y hy ξ μ hμ hne)),
    fun y hy ξ μ t hμ hne ht ↦ ?_⟩
  dsimp only
  rw [hf.2 y hy ξ μ t hμ hne ht, hg.2 y hy ξ μ t hμ hne ht]
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply]
  have hsmul : ∀ (r : ℝ) (w : W), f (y, ξ, μ) (r • w) = r • f (y, ξ, μ) w := fun r w ↦ by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  rw [hsmul, smul_smul, ← zpow_add₀ ht.ne']

/-- Pointwise inversion of an everywhere-invertible parameter-homogeneous symbol of degree `δ`
on `U` has degree `-δ`. -/
public theorem IsParamHomog.clm_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {U : Set (CoordinateSpace n)} {δ : ℤ}
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → V →L[ℂ] V}
    (hf : IsParamHomog U δ f)
    (hinv : ∀ y ∈ U, ∀ (ξ : CoordinateSpace n) (μ : ℝ),
      0 ≤ μ → (ξ ≠ 0 ∨ 0 < μ) → (f (y, ξ, μ)).IsInvertible) :
    IsParamHomog U (-δ) (fun q ↦ (f q).inverse) := by
  refine ⟨fun y hy ξ μ hμ hne ↦ (hf.1 y hy ξ μ hμ hne).clm_inverse (hinv y hy ξ μ hμ hne),
    fun y hy ξ μ t hμ hne ht ↦ ?_⟩
  have h1 := hinv y hy ξ μ hμ hne
  have h2 := hinv y hy (t • ξ) (t * μ) (mul_nonneg ht.le hμ)
    (hne.imp (fun hξ ↦ smul_ne_zero ht.ne' hξ) (fun hμp ↦ mul_pos ht hμp))
  have hscale : f (y, t • ξ, t * μ) = (t ^ δ : ℝ) • f (y, ξ, μ) :=
    hf.2 y hy ξ μ t hμ hne ht
  have hcomp : ((t ^ (-δ) : ℝ) • (f (y, ξ, μ)).inverse).comp (f (y, t • ξ, t * μ)) =
      ContinuousLinearMap.id ℂ V := by
    rw [hscale]
    ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply]
    have hsmul : ∀ (r : ℝ) (w : V),
        (f (y, ξ, μ)).inverse (r • w) = r • (f (y, ξ, μ)).inverse w := fun r w ↦ by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    rw [hsmul, smul_smul, ← zpow_add₀ ht.ne', neg_add_cancel, zpow_zero, one_smul]
    exact congrArg (fun L : V →L[ℂ] V ↦ L v) h1.inverse_comp_self
  have huniq := congrArg (fun L : V →L[ℂ] V ↦ L.comp (f (y, t • ξ, t * μ)).inverse) hcomp
  rw [ContinuousLinearMap.comp_assoc, h2.self_comp_inverse, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp] at huniq
  exact huniq.symm

/-- A single spatial coordinate derivative preserves parameter-homogeneity degree `δ` on an
open set `U`. -/
public theorem IsParamHomog.coordinateDeriv_fst_single {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {U : Set (CoordinateSpace n)} {δ : ℤ}
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → A} (hf : IsParamHomog U δ f)
    (hU : IsOpen U) (j : Fin n) :
    IsParamHomog U δ (fun q ↦ coordinateDeriv [j] (fun z ↦ f (z, q.2.1, q.2.2)) q.1) := by
  constructor
  · intro y hy ξ μ hμ hne
    have hcd : ContDiffAt ℝ ∞
        (Function.uncurry (fun (q : CoordinateSpace n × CoordinateSpace n × ℝ)
          (z : CoordinateSpace n) ↦ f (z, q.2.1, q.2.2))) ((y, ξ, μ), y) :=
      (hf.1 y hy ξ μ hμ hne).comp ((y, ξ, μ), y)
        (contDiff_snd.prodMk
          ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
            (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).contDiffAt
    have hfd : ContDiffAt ℝ ∞
        (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
          fderiv ℝ (fun z ↦ f (z, q.2.1, q.2.2)) q.1) (y, ξ, μ) :=
      ContDiffAt.fderiv hcd contDiffAt_fst (by simp)
    have heq : (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        coordinateDeriv [j] (fun z ↦ f (z, q.2.1, q.2.2)) q.1) =
        fun q ↦ fderiv ℝ (fun z ↦ f (z, q.2.1, q.2.2)) q.1 (EuclideanSpace.single j (1 : ℝ)) := by
      funext q; simp [coordinateDeriv_cons]
    rw [heq]
    exact hfd.clm_apply contDiffAt_const
  · intro y hy ξ μ t hμ hne ht
    dsimp only
    have hev : (fun z ↦ f (z, t • ξ, t * μ)) =ᶠ[𝓝 y]
        ((t ^ δ : ℝ) • fun z ↦ f (z, ξ, μ)) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hf.2 z hz ξ μ t hμ hne ht
    have hdiff : DifferentiableAt ℝ (fun z ↦ f (z, ξ, μ)) y :=
      ((hf.1 y hy ξ μ hμ hne).comp y (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by simp)
    rw [coordinateDeriv_cons, coordinateDeriv_nil, hev.fderiv_eq,
      fderiv_const_smul hdiff (t ^ δ), FunLike.coe_smul, Pi.smul_apply,
      coordinateDeriv_cons, coordinateDeriv_nil]

/-- Iterated spatial coordinate differentiation preserves parameter-homogeneity degree `δ` on an
open set `U`. -/
public theorem IsParamHomog.coordinateDeriv_fst {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {U : Set (CoordinateSpace n)} {δ : ℤ}
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → A}
    (hf : IsParamHomog U δ f) (hU : IsOpen U) (α : List (Fin n)) :
    IsParamHomog U δ (fun q ↦ coordinateDeriv α (fun z ↦ f (z, q.2.1, q.2.2)) q.1) := by
  induction α with
  | nil => simpa [coordinateDeriv_nil] using hf
  | cons j js ih =>
    have heq : (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        coordinateDeriv (j :: js) (fun z ↦ f (z, q.2.1, q.2.2)) q.1) =
        fun q ↦ coordinateDeriv [j] (fun z ↦
          coordinateDeriv js (fun w ↦ f (w, q.2.1, q.2.2)) z) q.1 := by
      funext q; rw [← List.singleton_append, coordinateDeriv_append]
    rw [heq]
    exact ih.coordinateDeriv_fst_single hU j

/-- A single frequency coordinate derivative lowers parameter-homogeneity degree by `1`. -/
public theorem IsParamHomog.coordinateDeriv_snd_single {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {U : Set (CoordinateSpace n)} {δ : ℤ}
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → A} (hf : IsParamHomog U δ f) (j : Fin n) :
    IsParamHomog U (δ - 1) (fun q ↦ coordinateDeriv [j] (fun η ↦ f (q.1, η, q.2.2)) q.2.1) := by
  constructor
  · intro y hy ξ μ hμ hne
    have hcd : ContDiffAt ℝ ∞
        (Function.uncurry (fun (q : CoordinateSpace n × CoordinateSpace n × ℝ)
          (η : CoordinateSpace n) ↦ f (q.1, η, q.2.2))) ((y, ξ, μ), ξ) :=
      (hf.1 y hy ξ μ hμ hne).comp ((y, ξ, μ), ξ)
        ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).contDiffAt
    have hfd : ContDiffAt ℝ ∞
        (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
          fderiv ℝ (fun η ↦ f (q.1, η, q.2.2)) q.2.1) (y, ξ, μ) :=
      ContDiffAt.fderiv hcd (contDiff_fst.comp contDiff_snd).contDiffAt (by simp)
    have heq : (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        coordinateDeriv [j] (fun η ↦ f (q.1, η, q.2.2)) q.2.1) =
        fun q ↦ fderiv ℝ (fun η ↦ f (q.1, η, q.2.2)) q.2.1 (EuclideanSpace.single j (1 : ℝ)) := by
      funext q; simp [coordinateDeriv_cons]
    rw [heq]
    exact hfd.clm_apply contDiffAt_const
  · intro y hy ξ μ t hμ hne ht
    dsimp only
    have hopen : IsOpen {η : CoordinateSpace n | η ≠ 0 ∨ 0 < μ} := by
      by_cases hμp : 0 < μ
      · convert isOpen_univ; simp [hμp]
      · convert isOpen_ne (x := (0 : CoordinateSpace n)); simp [hμp]
    have hev : (fun η ↦ f (y, t • η, t * μ)) =ᶠ[𝓝 ξ]
        ((t ^ δ : ℝ) • fun η ↦ f (y, η, μ)) := by
      filter_upwards [hopen.mem_nhds hne] with η hη
      exact hf.2 y hy η μ t hμ hη ht
    have hdiff_r : DifferentiableAt ℝ (fun η ↦ f (y, η, μ)) ξ :=
      ((hf.1 y hy ξ μ hμ hne).comp ξ
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt
        (by simp)
    have hdiff_l : DifferentiableAt ℝ (fun η ↦ f (y, η, t * μ)) (t • ξ) :=
      ((hf.1 y hy (t • ξ) (t * μ) (mul_nonneg ht.le hμ)
        (hne.imp (fun hξ ↦ smul_ne_zero ht.ne' hξ) (fun hμp ↦ mul_pos ht hμp))).comp (t • ξ)
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt
        (by simp)
    have hcomp : HasFDerivAt (fun η ↦ f (y, t • η, t * μ))
        ((fderiv ℝ (fun η ↦ f (y, η, t * μ)) (t • ξ)).comp
          (t • ContinuousLinearMap.id ℝ (CoordinateSpace n))) ξ :=
      hdiff_l.hasFDerivAt.comp ξ
        ((hasFDerivAt_id (𝕜 := ℝ) (E := CoordinateSpace n) ξ).const_smul t)
    have hfd_eq := hcomp.fderiv.symm.trans (hev.fderiv_eq.trans (fderiv_const_smul hdiff_r (t ^ δ)))
    have happ := congrArg (fun L : CoordinateSpace n →L[ℝ] A ↦
      L (EuclideanSpace.single j (1 : ℝ))) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, map_smul] at happ
    have hinv := congrArg (fun v : A ↦ t⁻¹ • v) happ
    simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hinv
    rw [coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil,
      hinv, zpow_sub_one₀ ht.ne', mul_comm]

/-- Iterated frequency coordinate differentiation along `β` lowers degree by `β.length`. -/
public theorem IsParamHomog.coordinateDeriv_snd {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {U : Set (CoordinateSpace n)} {δ : ℤ}
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → A}
    (hf : IsParamHomog U δ f) (β : List (Fin n)) :
    IsParamHomog U (δ - (β.length : ℤ))
      (fun q ↦ coordinateDeriv β (fun η ↦ f (q.1, η, q.2.2)) q.2.1) := by
  induction β with
  | nil => simpa [coordinateDeriv_nil] using hf
  | cons j js ih =>
    have heq : (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        coordinateDeriv (j :: js) (fun η ↦ f (q.1, η, q.2.2)) q.2.1) =
        fun q ↦ coordinateDeriv [j] (fun η ↦
          coordinateDeriv js (fun ζ ↦ f (q.1, ζ, q.2.2)) η) q.2.1 := by
      funext q; rw [← List.singleton_append, coordinateDeriv_append]
    rw [heq]
    have hdeg : δ - ((j :: js).length : ℤ) = (δ - (js.length : ℤ)) - 1 := by
      simp only [List.length_cons, Nat.cast_succ]; omega
    rw [hdeg]
    exact ih.coordinateDeriv_snd_single j

/-- Mixed spatial-frequency differentiation `mixedDeriv α β` lowers degree by `β.length` on an
open set `U`. -/
public theorem IsParamHomog.mixedDeriv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set (CoordinateSpace n)} {δ : ℤ} {f : CoordinateSpace n × CoordinateSpace n × ℝ → A}
    (hf : IsParamHomog U δ f) (hU : IsOpen U) (α β : List (Fin n)) :
    IsParamHomog U (δ - (β.length : ℤ))
      (fun q ↦ mixedDeriv α β (fun p ↦ f (p.1, p.2, q.2.2)) q.1 q.2.1) := by
  simpa only [mixedDeriv_def] using (hf.coordinateDeriv_snd β).coordinateDeriv_fst hU α

/-- Uniform parameter-homogeneous bound on any compact subset `K ⊆ U`. -/
public theorem IsParamHomog.exists_bound_on_compact {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {U : Set (CoordinateSpace n)} {δ : ℤ}
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → A}
    (hf : IsParamHomog U δ f) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hKsub : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ (ξ : CoordinateSpace n) (μ : ℝ),
      0 ≤ μ → (ξ ≠ 0 ∨ 0 < μ) →
        ‖f (y, ξ, μ)‖ ≤ C * (‖ξ‖ + μ) ^ δ := by
  set S : Set (CoordinateSpace n × ℝ) := {p | 0 ≤ p.2 ∧ ‖p.1‖ + p.2 = 1}
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_eq (continuous_fst.norm.add continuous_snd) continuous_const)
  have hS_sub : S ⊆ Metric.closedBall (0 : CoordinateSpace n) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    refine ⟨?_, hp.1, by linarith [norm_nonneg p.1, hp.2]⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hp.1, hp.2]
  have hS_compact : IsCompact S :=
    ((isCompact_closedBall (0 : CoordinateSpace n) 1).prod isCompact_Icc).of_isClosed_subset
      hS_closed hS_sub
  have hcont : ContinuousOn (fun q ↦ ‖f q‖) (K ×ˢ S) := by
    intro q hq
    have hne : q.2.1 ≠ 0 ∨ 0 < q.2.2 := by
      by_contra h
      push Not at h
      have h0 : ‖q.2.1‖ + q.2.2 ≤ 0 := by rw [h.1, norm_zero, zero_add]; exact h.2
      linarith [hq.2.2]
    exact (hf.1 q.1 (hKsub hq.1) q.2.1 q.2.2 hq.2.1 hne).continuousAt.norm.continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := (hK.prod hS_compact).exists_bound_of_continuousOn hcont
  refine ⟨max C₀ 0, le_max_right _ _, fun y hy ξ μ hμ hne ↦ ?_⟩
  set r : ℝ := ‖ξ‖ + μ
  have hr_pos : 0 < r := by
    rcases hne with hξ | hμp
    · linarith [norm_pos_iff.2 hξ]
    · linarith [norm_nonneg ξ]
  set ξ' : CoordinateSpace n := r⁻¹ • ξ
  set μ' : ℝ := r⁻¹ * μ
  have hpS : (ξ', μ') ∈ S := by
    refine ⟨mul_nonneg (inv_nonneg.2 hr_pos.le) hμ, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), ← mul_add,
      inv_mul_cancel₀ hr_pos.ne']
  have hne' : ξ' ≠ 0 ∨ 0 < μ' :=
    hne.imp (fun hξ ↦ smul_ne_zero (inv_ne_zero hr_pos.ne') hξ)
      (fun hμp ↦ mul_pos (inv_pos.2 hr_pos) hμp)
  have hscale : f (y, ξ, μ) = (r ^ δ : ℝ) • f (y, ξ', μ') := by
    have h1 := hf.2 y (hKsub hy) ξ' μ' r hpS.1 hne' hr_pos
    simpa [ξ', μ', smul_smul, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne'] using h1
  rw [hscale, norm_smul, Real.norm_of_nonneg (zpow_nonneg hr_pos.le δ), mul_comm]
  have hbdd : ‖f (y, ξ', μ')‖ ≤ max C₀ 0 := by
    have h := hC₀ (y, (ξ', μ')) ⟨hy, hpS⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right hbdd (zpow_nonneg hr_pos.le δ)

private theorem zpow_add_le_rpow_weight {k : ℤ} (hk : k ≤ 0) (ξ : CoordinateSpace n)
    {μ : ℝ} (hμ : 1 ≤ μ) :
    (‖ξ‖ + μ) ^ k ≤ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
  have h1 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have h2 : 1 + ‖ξ‖ ^ 2 ≤ (‖ξ‖ + μ) ^ 2 := by
    have : 1 ≤ μ ^ 2 := by nlinarith
    nlinarith [norm_nonneg ξ]
  have hpos : 0 < ‖ξ‖ + μ := by linarith [norm_nonneg ξ]
  have hrpow : (‖ξ‖ + μ) ^ k = ((‖ξ‖ + μ) ^ 2) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_intCast, ← Real.rpow_natCast (‖ξ‖ + μ) 2,
      ← Real.rpow_mul hpos.le]
    congr 1; push_cast; ring
  rw [hrpow]
  exact Real.rpow_le_rpow_of_nonpos h1 h2 (by exact_mod_cast (show (k : ℝ) / 2 ≤ 0 by
    have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith))

private theorem norm_list_sum_le {A : Type*} [SeminormedAddCommGroup A] (L : List A) :
    ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le a as.sum).trans (add_le_add le_rfl ih)

private theorem list_map_sum_le {ι : Type*} (L : List ι) (f g : ι → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- Uniform-in-`μ ≥ 1` mixed-derivative estimate for `φ(y) • f(y, ξ, μ)` when `φ` is smooth and
compactly supported in an open set `U` and `f` satisfies `IsParamHomog U δ f`. -/
public theorem exists_uniform_bound_cutoff_paramHomog {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {U : Set (CoordinateSpace n)} (hU : IsOpen U) {δ : ℤ}
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ U)
    {f : CoordinateSpace n × CoordinateSpace n × ℝ → A} (hf : IsParamHomog U δ f)
    (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ}, 1 ≤ μ → ∀ y ξ : CoordinateSpace n,
      ‖mixedDeriv α β (fun p ↦ φ p.1 • f (p.1, p.2, μ)) y ξ‖ ≤
        C * (‖ξ‖ + μ) ^ (δ - (β.length : ℤ)) := by
  set K : Set (CoordinateSpace n) := tsupport φ
  have hK : IsCompact K := hφ_cs
  have hder_bdd : ∀ s : List (Fin n), ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K,
      ‖coordinateDeriv s φ y‖ ≤ M := fun s ↦ by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((hφ.coordinateDeriv s).continuous.norm.continuousOn)
    refine ⟨max M 0, le_max_right _ _, fun y hy ↦ ?_⟩
    have h := hM y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  choose M hM0 hM using hder_bdd
  choose Cf hCf0 hCf using fun s : List (Fin n) ↦
    (hf.mixedDeriv hU s β).exists_bound_on_compact hK hφ_supp
  set C : ℝ := (α.sublists'.revzip.map fun p ↦ M p.1 * Cf p.2).sum
  have hC0 : 0 ≤ C := List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.1 hx with ⟨p, _, rfl⟩
    exact mul_nonneg (hM0 p.1) (hCf0 p.2)
  refine ⟨C, hC0, fun {μ} hμ y ξ ↦ ?_⟩
  have hμ_pos : 0 < μ := by linarith
  by_cases hyK : y ∈ K
  · have hbeta_eq : (fun z ↦ coordinateDeriv β (fun η ↦ φ z • f (z, η, μ)) ξ) =
        fun z ↦ φ z • coordinateDeriv β (fun η ↦ f (z, η, μ)) ξ := by
      funext z
      exact congrFun (coordinateDeriv_const_smul β (fun η ↦ f (z, η, μ)) (φ z)) ξ
    have hmix_eq : mixedDeriv α β (fun p ↦ φ p.1 • f (p.1, p.2, μ)) y ξ =
        coordinateDeriv α (fun z ↦ φ z • coordinateDeriv β (fun η ↦ f (z, η, μ)) ξ) y := by
      rw [mixedDeriv_def, hbeta_eq]
    rw [hmix_eq]
    -- Apply Leibniz rule locally by replacing `coordinateDeriv β` with a globally smooth bump copy.
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hU y (hφ_supp hyK)
    set b_loc : ContDiffBump y :=
      ⟨r / 4, r / 2, by positivity, by linarith⟩
    let g_loc : CoordinateSpace n → A :=
      fun z ↦ b_loc z • coordinateDeriv β (fun η ↦ f (z, η, μ)) ξ
    have hg_loc_cd : ContDiff ℝ ∞ g_loc := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ Metric.ball y (r * 3 / 4)
      · have hzb : z ∈ U := hr_sub (Metric.ball_subset_ball (by linarith) hz)
        exact b_loc.contDiff.contDiffAt.smul
          (((hf.coordinateDeriv_snd β).1 z hzb ξ μ hμ_pos.le (Or.inr hμ_pos)).comp z
            (contDiffAt_id.prodMk contDiffAt_const))
      · refine contDiffAt_const (c := (0 : A)).congr_of_eventuallyEq ?_
        have hnot : z ∉ Metric.closedBall y (r / 2) := fun h ↦ hz (Metric.closedBall_subset_ball
          (by linarith) h)
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        have hb0 : b_loc w = 0 := by
          apply b_loc.zero_of_le_dist
          rw [Set.mem_compl_iff, Metric.mem_closedBall] at hw
          exact le_of_not_ge hw
        simp [g_loc, hb0]
    have hloc_ev : (fun z ↦ φ z • coordinateDeriv β (fun η ↦ f (z, η, μ)) ξ) =ᶠ[𝓝 y]
        fun z ↦ ContinuousLinearMap.lsmul ℝ ℝ (φ z) (g_loc z) := by
      filter_upwards [b_loc.eventuallyEq_one] with z hz
      simp [g_loc, hz]
    have hloc_der : ∀ s : List (Fin n),
        coordinateDeriv s g_loc y = mixedDeriv s β (fun p ↦ f (p.1, p.2, μ)) y ξ := fun s ↦ by
      have hev_g : g_loc =ᶠ[𝓝 y] fun z ↦ coordinateDeriv β (fun η ↦ f (z, η, μ)) ξ := by
        filter_upwards [b_loc.eventuallyEq_one] with z hz; simp [g_loc, hz]
      rw [(hev_g.coordinateDeriv s).eq_of_nhds, mixedDeriv_def]
    rw [(hloc_ev.coordinateDeriv α).eq_of_nhds,
      (ContinuousLinearMap.lsmul ℝ ℝ).coordinateDeriv_of_bilinear
        (hφ.of_le (by simp)) (hg_loc_cd.of_le (by simp)) y]
    refine (norm_list_sum_le _).trans ?_
    have hmap_le : ((α.sublists'.revzip.map fun p ↦
          ContinuousLinearMap.lsmul ℝ ℝ (coordinateDeriv p.1 φ y) (coordinateDeriv p.2 g_loc y)).map
            norm).sum ≤
        ((α.sublists'.revzip.map fun p ↦ M p.1 * Cf p.2).map
          (fun c ↦ c * (‖ξ‖ + μ) ^ (δ - (β.length : ℤ)))).sum := by
      rw [List.map_map, List.map_map]
      refine list_map_sum_le _ _ _ fun p _ ↦ ?_
      simp only [Function.comp_def, ContinuousLinearMap.lsmul_apply, norm_smul, hloc_der p.2]
      calc ‖coordinateDeriv p.1 φ y‖ * ‖mixedDeriv p.2 β (fun p ↦ f (p.1, p.2, μ)) y ξ‖
          ≤ M p.1 * (Cf p.2 * (‖ξ‖ + μ) ^ (δ - (β.length : ℤ))) :=
            mul_le_mul (hM p.1 y hyK)
              (hCf p.2 y hyK ξ μ hμ_pos.le (Or.inr hμ_pos))
              (norm_nonneg _) (hM0 p.1)
        _ = M p.1 * Cf p.2 * (‖ξ‖ + μ) ^ (δ - (β.length : ℤ)) := by ring
    exact hmap_le.trans_eq (by rw [List.sum_map_mul_right, List.map_id'])
  · have hzero : ∀ᶠ z in 𝓝 y, ∀ η, φ z • f (z, η, μ) = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyK] with z hz η
      simp [image_eq_zero_of_notMem_tsupport hz]
    rw [mixedDeriv_eq_zero_of_eventually hzero α β ξ, norm_zero]
    exact mul_nonneg hC0 (zpow_nonneg (by linarith [norm_nonneg ξ]) _)

/-- Package `φ(y) • f(y, ξ, μ)` into a `TauCeti.Symbol` of nonpositive integer order `δ ≤ 0` for
every `μ ≥ 1` when `φ` has compact support in an open set `U`. -/
public def paramSymbolOfCutoff {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {δ : ℤ} (hδ : δ ≤ 0)
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ U)
    (f : CoordinateSpace n × CoordinateSpace n × ℝ → V →L[ℂ] W) (hf : IsParamHomog U δ f)
    {μ : ℝ} (hμ : 1 ≤ μ) : Symbol n V W (δ : ℝ) where
  coefficient := fun p ↦ φ p.1 • f (p.1, p.2, μ)
  contDiff_coefficient := by
    have hμ_pos : 0 < μ := by linarith
    rw [contDiff_iff_contDiffAt]
    rintro ⟨y, ξ⟩
    by_cases hy : y ∈ U
    · exact (hφ.contDiffAt.comp (y, ξ) contDiffAt_fst).smul
        ((hf.1 y hy ξ μ hμ_pos.le (Or.inr hμ_pos)).comp (y, ξ)
          (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))
    · have hnot : y ∉ tsupport φ := fun h ↦ hy (hφ_supp h)
      refine contDiffAt_const (c := (0 : V →L[ℂ] W)).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hnot)] with p hp
      simp [image_eq_zero_of_notMem_tsupport hp]
  exists_bound := fun _ _ α β ↦ by
    obtain ⟨C, hC0, hC⟩ := exists_uniform_bound_cutoff_paramHomog hU φ hφ hφ_cs hφ_supp hf α β
    refine ⟨C, hC0, fun x _ ξ ↦ (hC hμ x ξ).trans ?_⟩
    have hle : δ - (β.length : ℤ) ≤ 0 := by omega
    have hcast : ((δ - (β.length : ℤ) : ℤ) : ℝ) / 2 = ((δ : ℝ) - β.length) / 2 := by push_cast; rfl
    exact mul_le_mul_of_nonneg_left
      (by simpa only [hcast] using zpow_add_le_rpow_weight hle ξ hμ) hC0

@[simp]
public theorem coefficient_paramSymbolOfCutoff {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {U : Set (CoordinateSpace n)}
    (hU : IsOpen U) {δ : ℤ} (hδ : δ ≤ 0)
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ U)
    (f : CoordinateSpace n × CoordinateSpace n × ℝ → V →L[ℂ] W) (hf : IsParamHomog U δ f)
    {μ : ℝ} (hμ : 1 ≤ μ) (p : CoordinateSpace n × CoordinateSpace n) :
    (paramSymbolOfCutoff hU hδ φ hφ hφ_cs hφ_supp f hf hμ).coefficient p =
      φ p.1 • f (p.1, p.2, μ) := by rfl

/-- Bounding the iterated frequency Laplacian of a symbol in terms of uniform bounds on its
`2M`-th frequency mixed derivatives. -/
public theorem norm_mixedDeriv_frequencyLaplacianPow_le {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}
    (M : ℕ) (a : Symbol n V W m) (α β : List (Fin n)) (x ξ : CoordinateSpace n) {B : ℝ}
    (hB : ∀ γ : List (Fin n), γ.length = 2 * M → ‖mixedDeriv α (β ++ γ) a.coefficient x ξ‖ ≤ B) :
    ‖mixedDeriv α β (Symbol.frequencyLaplacianPow M a).coefficient x ξ‖ ≤ (n : ℝ) ^ M * B := by
  induction M generalizing β with
  | zero =>
    simpa [Symbol.coefficient_frequencyLaplacianPow_zero] using hB [] rfl
  | succ M ih =>
    rw [Symbol.coefficient_frequencyLaplacianPow_succ', Symbol.frequencyLaplacian_eq_sum]
    have hsum_coeff : (∑ j : Fin n, Symbol.inclusion (by linarith : m - 2 * ↑M - 1 - 1 ≤
          m - 2 * ↑M - 2)
        (Symbol.frequencyDeriv j (Symbol.frequencyDeriv j
          (Symbol.frequencyLaplacianPow M a)))).coefficient =
        ∑ j : Fin n, (Symbol.inclusion (by linarith : m - 2 * ↑M - 1 - 1 ≤ m - 2 * ↑M - 2)
          (Symbol.frequencyDeriv j (Symbol.frequencyDeriv j
            (Symbol.frequencyLaplacianPow M a)))).coefficient := by
      funext p; simp [Symbol.coefficient_sum]
    rw [hsum_coeff, mixedDeriv_sum (fun j _ ↦ (Symbol.contDiff_coefficient _))]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin n, ‖mixedDeriv α β (Symbol.inclusion _ (Symbol.frequencyDeriv j
            (Symbol.frequencyDeriv j (Symbol.frequencyLaplacianPow M a)))).coefficient x ξ‖
        ≤ ∑ _j : Fin n, (n : ℝ) ^ M * B := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Symbol.coefficient_inclusion, Symbol.mixedDeriv_frequencyDeriv,
            Symbol.mixedDeriv_frequencyDeriv]
          exact ih ((β ++ [j]) ++ [j]) fun γ hγ ↦ by
            have hassoc : ((β ++ [j]) ++ [j]) ++ γ = β ++ ([j, j] ++ γ) := by
              simp [List.append_assoc]
            rw [hassoc]
            exact hB ([j, j] ++ γ) (by simp [hγ]; omega)
      _ = (n : ℝ) ^ (M + 1) * B := by
          simp [pow_succ', mul_assoc]

end ParamHomog

/-! ### Powers of the positive Laplacian and parameter-dependent principal symbol -/

section LaplacianPowers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {rV : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  {rW : ℕ}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]

/-- The `s`-th power `Δ₁^s` as a differential operator of order `(d + d) * s`. -/
public def laplacianPosPow (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    (s : ℕ) → differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ ((d + d) * s)
  | 0 => ⟨LinearMap.id, id_mem_differentialOperators 0⟩
  | s + 1 => ⟨(laplacianPosPow FrmV FrmW D s).1 ∘ₗ (laplacianPos FrmV FrmW D).1,
      comp_mem_differentialOperators (laplacianPosPow FrmV FrmW D s).2
        (laplacianPos FrmV FrmW D).2⟩

@[simp]
public theorem laplacianPosPow_zero_apply (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (u : Cₛ^∞⟮I; F, V⟯) :
    (laplacianPosPow FrmV FrmW D 0).1 u = u := by rfl

@[simp]
public theorem laplacianPosPow_succ_apply (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s : ℕ) (u : Cₛ^∞⟮I; F, V⟯) :
    (laplacianPosPow FrmV FrmW D (s + 1)).1 u =
      (laplacianPosPow FrmV FrmW D s).1 ((laplacianPos FrmV FrmW D).1 u) := by rfl

/-- The underlying linear map of `laplacianPosPow D s` is the `s`-th power of
`(laplacianPos D).1`. -/
public theorem laplacianPosPow_eq_pow (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) (s : ℕ) :
    (laplacianPosPow FrmV FrmW D s).1 = (laplacianPos FrmV FrmW D).1 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    ext u x
    simp [laplacianPosPow_succ_apply, ih, pow_succ]

/-- Binomial expansion of `(Δ₁ + λ · id)^N` on complexified smooth sections. -/
public theorem complexifyLinearMap_laplacianPosAdd_pow_apply (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (lam : ℝ) (N : ℕ) (u : ComplexSection I F V) :
    ((complexifyLinearMap (laplacianPosAdd FrmV FrmW D lam).1) ^ N) u =
      ∑ s ∈ Finset.range (N + 1),
        (((N.choose s : ℝ) * lam ^ (N - s) : ℝ) : ℂ) •
          complexifyLinearMap (laplacianPosPow FrmV FrmW D s).1 u := by
  set P : ComplexSection I F V →ₗ[ℂ] ComplexSection I F V :=
    complexifyLinearMap (laplacianPos FrmV FrmW D).1
  set S : ComplexSection I F V →ₗ[ℂ] ComplexSection I F V :=
    (lam : ℂ) • LinearMap.id
  have hadd : complexifyLinearMap (laplacianPosAdd FrmV FrmW D lam).1 = P + S := by
    apply LinearMap.ext; intro v
    exact complexifyLinearMap_laplacianPosAdd_apply FrmV FrmW D lam v
  have hcomm : Commute P S := by
    change P * S = S * P
    apply LinearMap.ext; intro v
    simp only [S, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  rw [hadd, hcomm.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hPpow : ∀ m (v : ComplexSection I F V),
      (P ^ m) v = complexifyLinearMap (laplacianPosPow FrmV FrmW D m).1 v := by
    intro m
    induction m with
    | zero =>
      intro v
      apply Complexification.ext <;> simp [laplacianPosPow_zero_apply]
    | succ k ih =>
      intro v
      rw [pow_succ, mul_apply_eq_comp, ih]
      apply Complexification.ext <;> simp [P, laplacianPosPow_succ_apply]
  have hSpow : ∀ m (v : ComplexSection I F V), (S ^ m) v = ((lam ^ m : ℝ) : ℂ) • v := fun m v ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      simp only [S, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, pow_succ,
        Complex.ofReal_mul, mul_comm]
  have hnat : ∀ (k : ℕ) (v : ComplexSection I F V),
      ((k : Module.End ℂ (ComplexSection I F V)) v) = (k : ℂ) • v := fun k v ↦ by
    induction k with
    | zero => simp
    | succ k ih => simp [add_smul, ih]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hnat, hSpow, hPpow, map_smul, map_smul,
    smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  congr 1; push_cast; ring

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem complexSection_eq_at_of_localComplex_eq
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : M → Type*} [TopologicalSpace (TotalSpace K U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle K U] [VectorBundle ℝ K U]
    {rU : ℕ} (FrmU : BundleFraming A K U rU) (j : Fin A.card)
    {s₁ s₂ : ComplexSection I K U} {x : M} (hx : x ∈ (A.chart j).source)
    (heq : FrmU.localComplex s₁ j (A.chart j x) = FrmU.localComplex s₂ j (A.chart j x)) :
    s₁.re x = s₂.re x ∧ s₁.im x = s₂.im x := by
  let _ := FrmU.isLinear j
  have hbase := FrmU.source_subset_baseSet j hx
  have hre : FrmU.localFun s₁.re j (A.chart j x) = FrmU.localFun s₂.re j (A.chart j x) := by
    have := congrArg (reEucl rU) heq
    simpa only [FrmU.localComplex_eq, reEucl_mkComplexEucl] using this
  have him : FrmU.localFun s₁.im j (A.chart j x) = FrmU.localFun s₂.im j (A.chart j x) := by
    have := congrArg (imEucl rU) heq
    simpa only [FrmU.localComplex_eq, imEucl_mkComplexEucl] using this
  rw [FrmU.localFun_comp_chart s₁.re j hx, FrmU.localFun_comp_chart s₂.re j hx] at hre
  rw [FrmU.localFun_comp_chart s₁.im j hx, FrmU.localFun_comp_chart s₂.im j hx] at him
  exact ⟨((FrmU.triv j).linearEquivAt ℝ x hbase).injective (FrmU.fiberEquiv.injective hre),
    ((FrmU.triv j).linearEquivAt ℝ x hbase).injective (FrmU.fiberEquiv.injective him)⟩

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem complexSection_zero_at_of_localComplex_zero
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : M → Type*} [TopologicalSpace (TotalSpace K U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle K U] [VectorBundle ℝ K U]
    {rU : ℕ} (FrmU : BundleFraming A K U rU) (j : Fin A.card)
    {s : ComplexSection I K U} {x : M} (hx : x ∈ (A.chart j).source)
    (h0 : FrmU.localComplex s j (A.chart j x) = 0) :
    s.re x = 0 ∧ s.im x = 0 := by
  have hzero : FrmU.localComplex (0 : ComplexSection I K U) j (A.chart j x) = 0 := by
    let _ := FrmU.isLinear j
    have hbase := FrmU.source_subset_baseSet j hx
    rw [FrmU.localComplex_eq, FrmU.localFun_comp_chart _ j hx, FrmU.localFun_comp_chart _ j hx]
    have hz : FrmU.fiberEquiv ((FrmU.triv j ⟨x, (0 : U x)⟩).2) = 0 := by
      change FrmU.fiberEquiv ((FrmU.triv j).linearEquivAt ℝ x hbase 0) = 0
      rw [map_zero, map_zero]
    simp [hz, mkComplexEucl_zero]
  exact complexSection_eq_at_of_localComplex_eq FrmU j hx (h0.trans hzero.symm)

/-- Complexified version of `diffOp_sectionOfLocal_eq`. -/
public theorem complexify_diffOp_complexSectionOfLocal_eq
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Metric.ball 0 (42 / 10)) :
    ∃ (hcd : ContDiff ℝ ∞ (localDiffApplyC FrmV FrmW D i u))
      (hcs' : HasCompactSupport (localDiffApplyC FrmV FrmW D i u))
      (hsupp' : tsupport (localDiffApplyC FrmV FrmW D i u) ⊆ Metric.ball 0 5),
      complexifyLinearMap D.1 (FrmV.complexSectionOfLocal i u hu hcs
        (hsupp.trans (Metric.ball_subset_ball (by norm_num)))) =
      FrmW.complexSectionOfLocal i (localDiffApplyC FrmV FrmW D i u) hcd hcs' hsupp' := by
  have hcd : ContDiff ℝ ∞ (localDiffApplyC FrmV FrmW D i u) := by
    have heq : localDiffApplyC FrmV FrmW D i u = fun y ↦
        ∑ k ∈ Finset.range (d + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
          localMatC FrmV FrmW D i α y (coordinateDeriv (multiIndexWord α) u y) :=
      funext fun y ↦ localDiffApplyC_eq FrmV FrmW D i u y
    rw [heq]
    have heval : ContDiff ℝ ∞ (fun p : (EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW)) ×
        EuclideanSpace ℂ (Fin rV) ↦ p.1 p.2) :=
      ((ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW)))
        |>.bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff
    exact ContDiff.sum fun k _ ↦ ContDiff.sum fun α _ ↦
      heval.comp ((contDiff_localMatC FrmV FrmW D i α).prodMk (hu.coordinateDeriv _))
  have hts : tsupport (localDiffApplyC FrmV FrmW D i u) ⊆ tsupport u := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closure
    by_contra hnot
    apply hy
    rw [localDiffApplyC_eq]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    have h0 : coordinateDeriv (multiIndexWord α) u y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hnot (tsupport_coordinateDeriv_subset (multiIndexWord α) u h)
    simp [h0]
  have hcs' : HasCompactSupport (localDiffApplyC FrmV FrmW D i u) :=
    hcs.of_isClosed_subset isClosed_closure hts
  have hsupp' : tsupport (localDiffApplyC FrmV FrmW D i u) ⊆ Metric.ball 0 5 :=
    hts.trans (hsupp.trans (Metric.ball_subset_ball (by norm_num)))
  refine ⟨hcd, hcs', hsupp', ?_⟩
  set s := FrmV.complexSectionOfLocal i u hu hcs
    (hsupp.trans (Metric.ball_subset_ball (by norm_num)))
  set sOut := FrmW.complexSectionOfLocal i (localDiffApplyC FrmV FrmW D i u) hcd hcs' hsupp'
  have hpt : ∀ x : M, (complexifyLinearMap D.1 s).re x = sOut.re x ∧
      (complexifyLinearMap D.1 s).im x = sOut.im x := by
    intro x
    by_cases hx : x ∈ (A.chart i).source
    · set y := A.chart i x
      refine complexSection_eq_at_of_localComplex_eq FrmW i hx ?_
      rw [FrmW.localComplex_complexSectionOfLocal_self]
      by_cases hy42 : y ∈ Metric.ball (0 : CoordinateSpace n) (42 / 10)
      · have heq : u =ᶠ[𝓝 y] FrmV.localComplex s i := Eventually.of_forall fun z ↦
          (FrmV.localComplex_complexSectionOfLocal_self i u hu hcs _ z).symm
        exact localComplex_diffOp_apply_eq FrmV FrmW D i s hu hy42 heq
      · have hnot : y ∉ tsupport u := fun h ↦ hy42 (hsupp h)
        have hR0 : localDiffApplyC FrmV FrmW D i u y = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hts h)
        have hEv_re : ∀ᶠ x' in 𝓝 x, s.re x' = 0 := by
          filter_upwards [(A.chart i).open_source.mem_nhds hx,
            ((A.chart i).continuousAt hx).eventually
              (isClosed_closure.isOpen_compl.mem_nhds hnot)] with x' hx' hnot'
          refine (complexSection_zero_at_of_localComplex_zero FrmV i hx' ?_).1
          rw [FrmV.localComplex_complexSectionOfLocal_self]
          exact image_eq_zero_of_notMem_tsupport hnot'
        have hEv_im : ∀ᶠ x' in 𝓝 x, s.im x' = 0 := by
          filter_upwards [(A.chart i).open_source.mem_nhds hx,
            ((A.chart i).continuousAt hx).eventually
              (isClosed_closure.isOpen_compl.mem_nhds hnot)] with x' hx' hnot'
          refine (complexSection_zero_at_of_localComplex_zero FrmV i hx' ?_).2
          rw [FrmV.localComplex_complexSectionOfLocal_self]
          exact image_eq_zero_of_notMem_tsupport hnot'
        have hDs_re : D.1 s.re x = 0 := diffOp_apply_eq_zero_of_eventuallyEq_zero D hEv_re
        have hDs_im : D.1 s.im x = 0 := diffOp_apply_eq_zero_of_eventuallyEq_zero D hEv_im
        let _ := FrmW.isLinear i
        have hbase := FrmW.source_subset_baseSet i hx
        have hz : FrmW.fiberEquiv ((FrmW.triv i ⟨x, (0 : W x)⟩).2) = 0 := by
          change FrmW.fiberEquiv ((FrmW.triv i).linearEquivAt ℝ x hbase 0) = 0
          rw [map_zero, map_zero]
        rw [hR0, FrmW.localComplex_eq, complexifyLinearMap_re, complexifyLinearMap_im,
          FrmW.localFun_comp_chart _ i hx, FrmW.localFun_comp_chart _ i hx, hDs_re, hDs_im, hz,
          mkComplexEucl_zero]
    · obtain ⟨j, hxj, _⟩ := A.cover_ball_one x
      have hyj : A.chart j x ∈ Metric.ball (0 : CoordinateSpace n) 5 := by
        rw [← A.target_eq]; exact (A.chart j).map_source hxj
      have hsymm : (A.chart j).symm (A.chart j x) = x := (A.chart j).left_inv hxj
      have hOut0 : sOut.re x = 0 ∧ sOut.im x = 0 :=
        complexSection_zero_at_of_localComplex_zero FrmW j hxj
          (FrmW.localComplex_complexSectionOfLocal_eq_zero_of_notMem j i _ hcd hcs' hsupp' hyj
            (by rwa [hsymm]))
      set K : Set M := (A.chart i).symm '' tsupport u
      have hK_compact : IsCompact K :=
        hcs.image_of_continuousOn ((A.chart i).continuousOn_invFun.mono
          (by rw [A.target_eq]; exact hsupp.trans (Metric.ball_subset_ball (by norm_num))))
      have hK_sub : K ⊆ (A.chart i).source := by
        rintro _ ⟨z, hz, rfl⟩
        exact (A.chart i).map_target (by
          rw [A.target_eq]; exact Metric.ball_subset_ball (by norm_num) (hsupp hz))
      have hxK : x ∉ K := fun h ↦ hx (hK_sub h)
      have hvanish : ∀ x' ∉ K, s.re x' = 0 ∧ s.im x' = 0 := fun x' hx' ↦ by
        by_cases hx'i : x' ∈ (A.chart i).source
        · refine complexSection_zero_at_of_localComplex_zero FrmV i hx'i ?_
          rw [FrmV.localComplex_complexSectionOfLocal_self]
          exact image_eq_zero_of_notMem_tsupport fun h ↦
            hx' ⟨A.chart i x', h, (A.chart i).left_inv hx'i⟩
        · obtain ⟨j', hx'j', _⟩ := A.cover_ball_one x'
          have hy' : A.chart j' x' ∈ Metric.ball (0 : CoordinateSpace n) 5 := by
            rw [← A.target_eq]; exact (A.chart j').map_source hx'j'
          exact complexSection_zero_at_of_localComplex_zero FrmV j' hx'j'
            (FrmV.localComplex_complexSectionOfLocal_eq_zero_of_notMem j' i u hu hcs _ hy'
              (by rwa [(A.chart j').left_inv hx'j']))
      have hEv_re : ∀ᶠ x' in 𝓝 x, s.re x' = 0 := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hxK] with x' hx'
        exact (hvanish x' hx').1
      have hEv_im : ∀ᶠ x' in 𝓝 x, s.im x' = 0 := by
        filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hxK] with x' hx'
        exact (hvanish x' hx').2
      rw [complexifyLinearMap_re, complexifyLinearMap_im, hOut0.1, hOut0.2]
      exact ⟨diffOp_apply_eq_zero_of_eventuallyEq_zero D hEv_re,
        diffOp_apply_eq_zero_of_eventuallyEq_zero D hEv_im⟩
  exact Complexification.ext (by ext x; exact (hpt x).1) (by ext x; exact (hpt x).2)

private theorem localPrincipalC_id
    (FrmV : BundleFraming A F V rV) (i : Fin A.card) {y : CoordinateSpace n}
    (hy : y ∈ Metric.ball 0 (42 / 10)) (ξ : CoordinateSpace n) :
    localPrincipalC FrmV FrmV
        (⟨LinearMap.id, id_mem_differentialOperators 0⟩ :
          differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 0) i y ξ =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV)) := by
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin n)) 0 = {0} := by
    ext α
    simp only [Finset.mem_piAntidiag, Finset.mem_singleton, Finset.sum_eq_zero_iff,
      Finset.mem_univ, forall_const]
    exact ⟨fun h ↦ funext h.1, fun h ↦ ⟨fun a ↦ by simp [h], fun _ _ ↦ trivial⟩⟩
  rw [localPrincipalC_eq_sum, hpi, Finset.sum_singleton]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_smul]
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.id_apply]
  let u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV) := fun z ↦ bumpFour n z • v
  have hu_cd : ContDiff ℝ ∞ u := (bumpFour n).contDiff.smul contDiff_const
  have hu_cs : HasCompactSupport u := (bumpFour n).hasCompactSupport.smul_right
  have hu_supp : tsupport u ⊆ Metric.ball 0 5 :=
    (tsupport_smul_subset_left (f := bumpFour n) (g := fun _ ↦ v)).trans (by
      rw [(bumpFour n).tsupport_eq, bumpFour_rOut]
      exact Metric.closedBall_subset_ball (by norm_num))
  set s := FrmV.complexSectionOfLocal i u hu_cd hu_cs hu_supp
  have heq : u =ᶠ[𝓝 y] FrmV.localComplex s i := Eventually.of_forall fun z ↦
    (FrmV.localComplex_complexSectionOfLocal_self i u hu_cd hu_cs hu_supp z).symm
  have hloc := localComplex_diffOp_apply_eq FrmV FrmV
    (⟨LinearMap.id, id_mem_differentialOperators 0⟩ :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 0) i s hu_cd hy heq
  have hId_s : complexifyLinearMap (LinearMap.id : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) s = s :=
    Complexification.ext (by simp) (by simp)
  have huy : u y = v := by
    simp [u, (bumpFour n).one_of_mem_closedBall
      (by rw [bumpFour_rIn]; exact Metric.ball_subset_closedBall hy)]
  have hs_y : FrmV.localComplex s i y = v := by
    rw [FrmV.localComplex_complexSectionOfLocal_self, huy]
  have hword0 : multiIndexWord (0 : Fin n → ℕ) = [] := by
    rw [← List.length_eq_zero_iff, length_multiIndexWord]
    simp
  rw [hId_s, hs_y, localDiffApplyC_eq, Finset.range_one, Finset.sum_singleton, hpi,
    Finset.sum_singleton, hword0, coordinateDeriv_nil, huy] at hloc
  exact hloc.symm

/-- Multiplicativity of the Fourier principal symbol for powers `laplacianPosPow D s`. -/
public theorem fourierPrincipal_laplacianPosPow_eq [FiniteDimensional ℝ F]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (ξ : CoordinateSpace n) (s : ℕ) :
    Complex.I ^ ((d + d) * s) •
        localPrincipalC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i y ξ =
      (Complex.I ^ (d + d) • localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) i y ξ) ^ s := by
  induction s with
  | zero =>
    have hI0 : Complex.I ^ ((d + d) * 0) = 1 := by simp
    rw [hI0, one_smul, pow_zero]
    exact localPrincipalC_id FrmV i hy ξ
  | succ s ih =>
    have hIpow : Complex.I ^ ((d + d) * (s + 1)) =
        Complex.I ^ ((d + d) * s) * Complex.I ^ (d + d) := by
      rw [mul_add, mul_one, pow_add]
    rw [hIpow, pow_succ, ← ih, mul_smul]
    have hcomp := localPrincipalReal_comp FrmV FrmV FrmV
      (laplacianPosPow FrmV FrmW D s) (laplacianPos FrmV FrmW D) i hy ξ
    have hC : localPrincipalC FrmV FrmV (laplacianPosPow FrmV FrmW D (s + 1)) i y ξ =
        (localPrincipalC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i y ξ).comp
          (localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) i y ξ) := by
      rw [localPrincipalC_eq, localPrincipalC_eq, localPrincipalC_eq, ← complexifyCLM_comp]
      exact congrArg complexifyCLM hcomp
    rw [hC]
    apply ContinuousLinearMap.ext; intro w
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_smul, mul_comm]

/-- First-power parameter-dependent principal symbol `i^{2d} σ_{Δ₁}(y, ξ) + μ^{2d} I`. -/
public def paramPrincipalBase (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
  Complex.I ^ (d + d) • localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) i q.1 q.2.1 +
    ((q.2.2 ^ (d + d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV))

@[simp]
public theorem paramPrincipalBase_apply (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    paramPrincipalBase FrmV FrmW D i q =
      Complex.I ^ (d + d) • localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) i q.1 q.2.1 +
        ((q.2.2 ^ (d + d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV)) := by
  rfl

/-- `N`-th power parameter-dependent principal symbol `(i^{2d} σ_{Δ₁}(y, ξ) + μ^{2d} I)^N`. -/
public def paramPrincipal (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ) (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV) :=
  (paramPrincipalBase FrmV FrmW D i q) ^ N

@[simp]
public theorem paramPrincipal_apply (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ) (q : CoordinateSpace n × CoordinateSpace n × ℝ) :
    paramPrincipal FrmV FrmW D i N q = (paramPrincipalBase FrmV FrmW D i q) ^ N := by rfl

/-- Smoothness of `paramPrincipalBase` in `(y, ξ, μ)`. -/
public theorem contDiff_paramPrincipalBase (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    ContDiff ℝ ∞ (paramPrincipalBase FrmV FrmW D i) := by
  have h1 : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
      localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) i q.1 q.2.1) := by
    have hsum : (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) i q.1 q.2.1) =
        fun q ↦ ∑ α ∈ Finset.piAntidiag Finset.univ (d + d),
          (∏ a : Fin n, (q.2.1 a : ℂ) ^ (α a)) •
            localMatC FrmV FrmV (laplacianPos FrmV FrmW D) i α q.1 :=
      funext fun q ↦ localPrincipalC_eq_sum FrmV FrmV (laplacianPos FrmV FrmW D) i q.1 q.2.1
    rw [hsum]
    refine ContDiff.sum fun α _ ↦ ?_
    have hpoly : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
        ∏ a : Fin n, (q.2.1 a : ℂ) ^ (α a)) :=
      contDiff_prod fun a _ ↦
        (Complex.ofRealCLM.contDiff.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp
            (contDiff_fst.comp contDiff_snd))).pow (α a)
    exact hpoly.smul
      ((contDiff_localMatC FrmV FrmV (laplacianPos FrmV FrmW D) i α).comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n × ℝ ↦
      ((q.2.2 ^ (d + d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV))) :=
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_snd.comp contDiff_snd).pow (d + d))).smul contDiff_const
  exact (h1.const_smul (Complex.I ^ (d + d))).add h2

/-- `paramPrincipal ... N` is parameter-homogeneous of degree `2dN` on any spatial domain `U`. -/
public theorem isParamHomog_paramPrincipal (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ) (U : Set (CoordinateSpace n)) :
    IsParamHomog U (((d + d) * N : ℕ) : ℤ) (paramPrincipal FrmV FrmW D i N) := by
  have hbase : IsParamHomog U ((d + d : ℕ) : ℤ) (paramPrincipalBase FrmV FrmW D i) := by
    refine ⟨fun _ _ _ _ _ _ ↦ (contDiff_paramPrincipalBase FrmV FrmW D i).contDiffAt,
      fun y _ ξ μ t _ _ _ ↦ ?_⟩
    simp only [paramPrincipalBase, localPrincipalC_eq_sum, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [zpow_natCast, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Finset.mem_piAntidiag] at hα
      rw [hα.1, smul_smul, smul_smul, ← Complex.coe_smul, smul_smul]
      congr 1; push_cast; ring
    · rw [← Complex.coe_smul, smul_smul, Complex.ofReal_pow]
  induction N with
  | zero =>
    have h0 : paramPrincipal FrmV FrmW D i 0 =
        fun _ ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV)) :=
      funext fun _ ↦ pow_zero _
    rw [h0]
    simpa using IsParamHomog.ofSpatial (n := n) U
      (g := fun _ : CoordinateSpace n ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV)))
      contDiff_const
  | succ N ih =>
    have heq : paramPrincipal FrmV FrmW D i (N + 1) =
        fun q ↦ (paramPrincipal FrmV FrmW D i N q).comp (paramPrincipalBase FrmV FrmW D i q) := by
      funext q; simp [paramPrincipal, pow_succ, ContinuousLinearMap.mul_def]
    rw [heq]
    have hdeg : (((d + d) * (N + 1) : ℕ) : ℤ) = (((d + d) * N : ℕ) : ℤ) + ((d + d : ℕ) : ℤ) := by
      push_cast; ring
    rw [hdeg]
    exact ih.comp hbase

/-- Invertibility of `paramPrincipal` on the elliptic cone `μ ≥ 0 ∧ (ξ ≠ 0 ∨ μ > 0)`. -/
public theorem paramPrincipal_isInvertible [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) (N : ℕ)
    {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10)) (ξ : CoordinateSpace n)
    {μ : ℝ} (hμ : 0 ≤ μ) (hne : ξ ≠ 0 ∨ 0 < μ) :
    (paramPrincipal FrmV FrmW D i N (y, ξ, μ)).IsInvertible := by
  have h1 : (paramPrincipalBase FrmV FrmW D i (y, ξ, μ)).IsInvertible :=
    fourierPrincipal_laplacianPos_add_isInvertible FrmV FrmW hD i hy hμ hne
  induction N with
  | zero =>
    exact ⟨ContinuousLinearEquiv.refl ℂ _, by rw [paramPrincipal_apply, pow_zero]; rfl⟩
  | succ N ih =>
    obtain ⟨eN, heN⟩ := ih
    obtain ⟨e1, he1⟩ := h1
    refine ⟨e1.trans eN, ?_⟩
    rw [paramPrincipal_apply, pow_succ, ContinuousLinearMap.mul_def, ← paramPrincipal_apply,
      ← heN, ← he1]
    rfl

/-- Even frequency parity `paramPrincipal ... (y, -ξ, μ) = paramPrincipal ... (y, ξ, μ)`. -/
public theorem paramPrincipal_neg (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ) (y ξ : CoordinateSpace n) (μ : ℝ) :
    paramPrincipal FrmV FrmW D i N (y, -ξ, μ) = paramPrincipal FrmV FrmW D i N (y, ξ, μ) := by
  rw [paramPrincipal_apply, paramPrincipal_apply]
  congr 1
  simp only [paramPrincipalBase, localPrincipalC_eq_sum]
  congr 2
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mem_piAntidiag] at hα
  congr 1
  calc ∏ a : Fin n, (((-ξ) a : ℝ) : ℂ) ^ (α a)
      = ∏ a : Fin n, ((-1 : ℂ) ^ (α a) * (ξ a : ℂ) ^ (α a)) := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [PiLp.neg_apply, Complex.ofReal_neg, neg_eq_neg_one_mul, mul_pow]
    _ = (-1 : ℂ) ^ (∑ a : Fin n, α a) * ∏ a : Fin n, (ξ a : ℂ) ^ (α a) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ = ∏ a : Fin n, (ξ a : ℂ) ^ (α a) := by
        rw [hα.1, ← two_mul, pow_mul]; norm_num

/-- Binomial expansion of `paramPrincipal` in powers of `μ^{2d}` and the Fourier principal
symbols of `laplacianPosPow`. -/
public theorem paramPrincipal_eq_binomial [FiniteDimensional ℝ F] [BoundarylessManifold I M]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (N : ℕ) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (ξ : CoordinateSpace n) (μ : ℝ) :
    paramPrincipal FrmV FrmW D i N (y, ξ, μ) =
      ∑ s ∈ Finset.range (N + 1),
        (((N.choose s : ℝ) * μ ^ ((d + d) * (N - s)) : ℝ) : ℂ) •
          (Complex.I ^ ((d + d) * s) •
            localPrincipalC FrmV FrmV (laplacianPosPow FrmV FrmW D s) i y ξ) := by
  set P := Complex.I ^ (d + d) • localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) i y ξ
  set S := ((μ ^ (d + d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV))
  have hcomm : Commute P S := by
    change P * S = S * P
    apply ContinuousLinearMap.ext; intro w
    simp [S, ContinuousLinearMap.mul_def]
  rw [paramPrincipal, paramPrincipalBase]
  change (P + S) ^ N = _
  rw [hcomm.add_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hSpow : ∀ m, S ^ m =
      ((μ ^ ((d + d) * m) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV)) := by
    intro m
    induction m with
    | zero => apply ContinuousLinearMap.ext; intro w; simp
    | succ m ih =>
      rw [pow_succ, ih]
      apply ContinuousLinearMap.ext; intro w
      simp only [S, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← Complex.ofReal_mul, ← pow_add]
      rfl
  have hnat : ∀ (k : ℕ) (w : EuclideanSpace ℂ (Fin rV)),
      ((k : EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rV)) w) = (k : ℂ) • w := by
    intro k w
    induction k with
    | zero => simp
    | succ k ih => simp [add_smul, ih]
  rw [hSpow (N - s), fourierPrincipal_laplacianPosPow_eq FrmV FrmW D i hy ξ s]
  apply ContinuousLinearMap.ext; intro w
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, hnat, map_smul, smul_smul]
  congr 1; push_cast; ring

end LaplacianPowers

/-! ### Symbolic differentiation, homogeneity-drop decomposition, and parametrix recursion -/

section ParametrixRecursion

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Single coordinate differentiation operator `b ↦ (i ξ_j) b + ∂_{y_j} b` on symbols. -/
public def symDiffStep {n : ℕ} (j : Fin n)
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) :
    CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W :=
  fun p ↦ (Complex.I * (p.2 j : ℂ)) • a p + coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1

@[simp]
public theorem symDiffStep_apply {n : ℕ} (j : Fin n)
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (p : CoordinateSpace n × CoordinateSpace n) :
    symDiffStep j a p =
      (Complex.I * (p.2 j : ℂ)) • a p + coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1 := by rfl

/-- Iterated symbolic differentiation along a word `w : List (Fin n)`. -/
public def symDiffWord {n : ℕ} : List (Fin n) →
    (CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) →
    CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W
  | [], a => a
  | j :: js, a => symDiffStep j (symDiffWord js a)

@[simp]
public theorem symDiffWord_nil {n : ℕ} (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) :
    symDiffWord [] a = a := by rfl

@[simp]
public theorem symDiffWord_cons {n : ℕ} (j : Fin n) (js : List (Fin n))
    (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) :
    symDiffWord (j :: js) a = symDiffStep j (symDiffWord js a) := by rfl

/-- The frequency-coordinate symbol `(y, ξ) ↦ (i ξ_j) • id` of order `1`. -/
private def freqCoordSym {n : ℕ} (j : Fin n) : Symbol n W W 1 :=
  let L : CoordinateSpace n →L[ℝ] (W →L[ℂ] W) :=
    ContinuousLinearMap.smulRight
      ((Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) j))
      (ContinuousLinearMap.id ℂ W)
  have hL_eq : (fun ξ : CoordinateSpace n ↦
      (Complex.I * (ξ j : ℂ)) • ContinuousLinearMap.id ℂ W) = fun ξ ↦ L ξ := by
    funext ξ; ext w; simp [L, mul_smul]
  Symbol.ofFrequency (fun ξ : CoordinateSpace n ↦ (Complex.I * (ξ j : ℂ)) •
    ContinuousLinearMap.id ℂ W)
    (by rw [hL_eq]; exact L.contDiff)
    (fun k ↦ by
      rw [hL_eq]
      match k with
      | 0 =>
        refine ⟨1, fun ξ ↦ ?_⟩
        rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, one_mul]
        have hLξ : ‖L ξ‖ ≤ ‖ξ‖ := by
          rw [← congrFun hL_eq ξ]
          simp only [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
          exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
            (PiLp.norm_apply_le ξ j)
        have hsq : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_sq (norm_nonneg ξ)).symm.le.trans
            (Real.sqrt_le_sqrt (by linarith))
        exact hLξ.trans hsq
      | 1 =>
        refine ⟨‖L‖, fun ξ ↦ ?_⟩
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
        simp
      | k + 2 =>
        refine ⟨0, fun ξ ↦ ?_⟩
        have hzero : iteratedFDeriv ℝ (k + 2) (fun η ↦ L η) ξ = 0 := by
          have hfd : fderiv ℝ (fun η ↦ L η) = fun _ ↦ L := funext fun _ ↦ L.fderiv
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, map_zero]
        rw [hzero, norm_zero, zero_mul])

/-- `symDiffStep` lifted to `TauCeti.Symbol` (increasing order by `1`). -/
private def symDiffStepSym {n : ℕ} {m : ℝ} (j : Fin n) (a : Symbol n V W m) :
    Symbol n V W (m + 1) :=
  Symbol.inclusion (by linarith) ((freqCoordSym j).comp a) +
    Symbol.inclusion (by linarith) (Symbol.spatialDeriv j a)

private theorem coefficient_symDiffStepSym {n : ℕ} {m : ℝ} (j : Fin n) (a : Symbol n V W m) :
    (symDiffStepSym j a).coefficient = symDiffStep j a.coefficient := by
  funext ⟨x, ξ⟩
  simp only [symDiffStepSym, Symbol.coefficient_add, Pi.add_apply, Symbol.coefficient_inclusion,
    Symbol.coefficient_comp, Symbol.coefficient_spatialDeriv, freqCoordSym,
    Symbol.coefficient_ofFrequency, symDiffStep, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp]

/-- `symDiffWord` lifted to `TauCeti.Symbol` (increasing order by `w.length`). -/
public def symDiffWordSym {n : ℕ} {m : ℝ} :
    (w : List (Fin n)) → Symbol n V W m → Symbol n V W (m + w.length)
  | [], a => Symbol.inclusion (by simp) a
  | j :: js, a => Symbol.inclusion (by simp [add_assoc]) (symDiffStepSym j (symDiffWordSym js a))

@[simp]
public theorem symDiffWordSym_nil {n : ℕ} {m : ℝ} (a : Symbol n V W m) :
    symDiffWordSym ([] : List (Fin n)) a = Symbol.inclusion (by simp) a := by rfl

@[simp]
public theorem coefficient_symDiffWordSym {n : ℕ} {m : ℝ} (w : List (Fin n))
    (a : Symbol n V W m) :
    (symDiffWordSym w a).coefficient = symDiffWord w a.coefficient := by
  induction w with
  | nil => simp [symDiffWordSym]
  | cons j js ih =>
    simp [symDiffWordSym, coefficient_symDiffStepSym, ih]

/-- Applying `coordinateDeriv w` to `quantizeSchwartzValue a.coefficient u` replaces `a` by
`symDiffWord w a.coefficient`. -/
public theorem coordinateDeriv_quantizeSchwartzValue_word {n : ℕ} {m : ℝ} (a : Symbol n V W m)
    (w : List (Fin n)) (u : 𝓢(CoordinateSpace n, V)) :
    coordinateDeriv w (quantizeSchwartzValue a.coefficient u) =
      quantizeSchwartzValue (symDiffWord w a.coefficient) u := by
  have hstep : ∀ {m' : ℝ} (b : Symbol n V W m') (j : Fin n),
      coordinateDeriv [j] (quantizeSchwartzValue b.coefficient u) =
        quantizeSchwartzValue (symDiffStep j b.coefficient) u := fun {m'} b j ↦ by
    funext x
    rw [b.coordinateDeriv_quantizeSchwartzValue j u, Pi.add_apply]
    have h1 : quantizeSchwartzValue b.coefficient (∂_{EuclideanSpace.single j (1 : ℝ)} u) x =
        quantizeSchwartzValue (fun (p : CoordinateSpace n × CoordinateSpace n) ↦
          (Complex.I * (p.2 j : ℂ)) • b.coefficient p) u x := by
      simp only [quantizeSchwartzValue_def]
      congr 1 with ζ
      rw [SchwartzMap.fourier_lineDerivOp_apply, EuclideanSpace.inner_single_right, one_mul,
        map_smul, smul_apply]
      congr 2
      simp only [starRingEnd_apply, star_trivial, PiLp.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [h1]
    let f2 : Fin 2 → Symbol n V W (m' + 1) := fun k ↦
      if k = 0 then Symbol.inclusion (by linarith : (1 : ℝ) + m' ≤ m' + 1) ((freqCoordSym j).comp b)
      else Symbol.inclusion (by linarith : m' ≤ m' + 1) (Symbol.spatialDeriv j b)
    have h2 := Symbol.quantizeSchwartzValue_sum_left ({0, 1} : Finset (Fin 2)) f2 u x
    have hcoeff : (∑ k ∈ ({0, 1} : Finset (Fin 2)), f2 k).coefficient =
        symDiffStep j b.coefficient := by
      funext ⟨y, ξ⟩
      rw [Symbol.coefficient_sum, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      simp only [f2, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Pi.add_apply,
        Symbol.coefficient_inclusion, Symbol.coefficient_comp, Symbol.coefficient_spatialDeriv,
        freqCoordSym, Symbol.coefficient_ofFrequency, symDiffStep,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
    have hf0 : (f2 0).coefficient =
        fun (p : CoordinateSpace n × CoordinateSpace n) ↦
          (Complex.I * (p.2 j : ℂ)) • b.coefficient p := by
      funext ⟨y, ξ⟩
      simp [f2, freqCoordSym, ContinuousLinearMap.smul_comp]
    have hf1 : (f2 1).coefficient = (Symbol.spatialDeriv j b).coefficient := by
      funext ⟨y, ξ⟩; simp [f2]
    rw [hcoeff, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hf0, hf1] at h2
    exact h2.symm
  induction w with
  | nil => simp
  | cons j js ih =>
    rw [← List.singleton_append, coordinateDeriv_append, ih,
      ← coefficient_symDiffWordSym js a, hstep (symDiffWordSym js a) j,
      coefficient_symDiffWordSym js a, List.singleton_append, symDiffWord_cons]

private theorem contDiffAt_coordinateDeriv {n : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {g : CoordinateSpace n → A} {z : CoordinateSpace n}
    (l : List (Fin n)) (k : ℕ) (hg : ContDiffAt ℝ ((k + l.length : ℕ) : WithTop ℕ∞) g z) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (coordinateDeriv l g) z := by
  induction l generalizing k with
  | nil => simpa [coordinateDeriv_nil] using hg
  | cons a as ih =>
    have heq : coordinateDeriv (a :: as) g =
        fun u ↦ fderiv ℝ (coordinateDeriv as g) u (EuclideanSpace.single a (1 : ℝ)) := by
      funext u
      rw [← List.singleton_append, coordinateDeriv_append, coordinateDeriv_cons,
        coordinateDeriv_nil]
    rw [heq]
    have hprev : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (coordinateDeriv as g) z :=
      ih (k + 1) (by
        have hlen : (k + 1) + as.length = k + (a :: as).length := by simp; omega
        rwa [hlen])
    have hfd : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ (coordinateDeriv as g)) z :=
      hprev.fderiv_right (by push_cast; exact le_rfl)
    exact hfd.clm_apply contDiffAt_const

private theorem length_snd_le_of_mem_revzip_sublists' {α : Type*} (w : List α)
    {p : List α × List α} (hp : p ∈ w.sublists'.revzip) : p.2.length ≤ w.length := by
  induction w generalizing p with
  | nil =>
    simp only [List.sublists'_nil, List.revzip, List.reverse_singleton, List.zip_cons_cons,
      List.zip_nil_right, List.mem_singleton] at hp
    rw [hp]
  | cons a as ih =>
    rw [List.revzip_sublists'_cons, List.mem_append, List.mem_map, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih hq)
    · simp only [List.length_cons]
      exact (ih hq).trans (Nat.le_succ _)

/-- Explicit `revzip` Leibniz expansion of `symDiffWord w a (y, ξ)` for a function `a` smooth in
position near `y`. -/
public theorem symDiffWord_eq_revzip_sum {n : ℕ}
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    {y ξ : CoordinateSpace n}
    (ha : ContDiffAt ℝ ∞ (fun z ↦ a (z, ξ)) y) (w : List (Fin n)) :
    symDiffWord w a (y, ξ) =
      (w.sublists'.revzip.map fun p ↦
        (p.1.map fun j ↦ Complex.I * (ξ j : ℂ)).prod •
          coordinateDeriv p.2 (fun z ↦ a (z, ξ)) y).sum := by
  have hgerm : ∀ w' : List (Fin n),
      (fun z ↦ symDiffWord w' a (z, ξ)) =ᶠ[𝓝 y]
        fun z ↦ (w'.sublists'.revzip.map fun p ↦
          (p.1.map fun j ↦ Complex.I * (ξ j : ℂ)).prod •
            coordinateDeriv p.2 (fun u ↦ a (u, ξ)) z).sum := by
    intro w'
    induction w' with
    | nil =>
      exact Eventually.of_forall fun z ↦ by simp [List.revzip]
    | cons j js ih =>
      have hcd_ev : ∀ᶠ z in 𝓝 y,
          ContDiffAt ℝ ((1 + js.length : ℕ) : WithTop ℕ∞) (fun u ↦ a (u, ξ)) z :=
        (ha.of_le (by exact_mod_cast le_top)).eventually (by exact_mod_cast ENat.natCast_ne_top _)
      filter_upwards [ih, ih.eventuallyEq_nhds, hcd_ev] with z hz hz_nhds hcd_z
      have hdiff_p : ∀ p ∈ js.sublists'.revzip,
          DifferentiableAt ℝ (coordinateDeriv p.2 (fun v ↦ a (v, ξ))) z := fun p hp ↦ by
        have hle : ((1 + p.2.length : ℕ) : WithTop ℕ∞) ≤ ((1 + js.length : ℕ) : WithTop ℕ∞) := by
          exact_mod_cast Nat.add_le_add_left (length_snd_le_of_mem_revzip_sublists' js hp) 1
        exact (contDiffAt_coordinateDeriv p.2 1 (hcd_z.of_le hle)).differentiableAt (by simp)
      have hterm_diff : ∀ p ∈ js.sublists'.revzip,
          DifferentiableAt ℝ (fun u ↦ (p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod •
            coordinateDeriv p.2 (fun v ↦ a (v, ξ)) u) z := fun p hp ↦
        (hdiff_p p hp).const_smul ((p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod)
      rw [symDiffWord_cons, symDiffStep]
      dsimp only
      rw [hz, coordinateDeriv_cons, coordinateDeriv_nil, hz_nhds.fderiv_eq]
      have hlist_diff : ∀ (L : List (CoordinateSpace n → V →L[ℂ] W)),
          (∀ f ∈ L, DifferentiableAt ℝ f z) →
          DifferentiableAt ℝ (fun u ↦ (L.map (fun f ↦ f u)).sum) z := by
        intro L
        induction L with
        | nil => intro _; exact differentiableAt_const 0
        | cons g gs ihg =>
          intro hL'
          have h2 : (fun u ↦ ((g :: gs).map (fun h ↦ h u)).sum) =
              fun u ↦ g u + (gs.map (fun h ↦ h u)).sum := by funext u; simp
          rw [h2]
          exact (hL' g (List.mem_cons_self ..)).add
            (ihg fun h hh ↦ hL' h (List.mem_cons_of_mem g hh))
      have hsum_deriv : ∀ (L : List (CoordinateSpace n → V →L[ℂ] W)),
          (∀ f ∈ L, DifferentiableAt ℝ f z) →
          fderiv ℝ (fun u ↦ (L.map (fun f ↦ f u)).sum) z (EuclideanSpace.single j (1 : ℝ)) =
            (L.map fun f ↦ fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ))).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons f fs ihL =>
          have h1 : (fun u ↦ ((f :: fs).map (fun g ↦ g u)).sum) =
              fun u ↦ f u + (fs.map (fun g ↦ g u)).sum := by funext u; simp
          have hfs_diff : DifferentiableAt ℝ (fun u ↦ (fs.map (fun g ↦ g u)).sum) z :=
            hlist_diff fs fun g hg ↦ hL g (List.mem_cons_of_mem f hg)
          rw [h1, fderiv_fun_add (hL f (List.mem_cons_self ..)) hfs_diff,
            add_apply, ihL (fun g hg ↦ hL g (List.mem_cons_of_mem f hg))]
          simp
      have hfd_list := hsum_deriv
        (js.sublists'.revzip.map fun p ↦ fun u ↦ (p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod •
          coordinateDeriv p.2 (fun v ↦ a (v, ξ)) u)
        (fun f hf ↦ by
          rcases List.mem_map.1 hf with ⟨p, hp, rfl⟩
          exact hterm_diff p hp)
      simp only [List.map_map, Function.comp_def] at hfd_list
      rw [hfd_list]
      have hterm_eq : ∀ p ∈ js.sublists'.revzip,
          fderiv ℝ (fun u ↦ (p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod •
            coordinateDeriv p.2 (fun v ↦ a (v, ξ)) u) z (EuclideanSpace.single j (1 : ℝ)) =
          (p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod •
            coordinateDeriv (j :: p.2) (fun v ↦ a (v, ξ)) z := fun p hp ↦ by
        have hcsmul : fderiv ℝ ((p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod •
            coordinateDeriv p.2 (fun v ↦ a (v, ξ))) z =
            (p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod •
              fderiv ℝ (coordinateDeriv p.2 (fun v ↦ a (v, ξ))) z :=
          fderiv_const_smul (hdiff_p p hp) _
        change fderiv ℝ ((p.1.map fun r ↦ Complex.I * (ξ r : ℂ)).prod •
            coordinateDeriv p.2 (fun v ↦ a (v, ξ))) z (EuclideanSpace.single j (1 : ℝ)) = _
        rw [hcsmul, smul_apply, ← List.singleton_append, coordinateDeriv_append,
          coordinateDeriv_cons, coordinateDeriv_nil]
      rw [List.map_congr_left hterm_eq, List.smul_sum, List.map_map, List.revzip_sublists'_cons,
        List.map_append, List.map_map, List.map_map, List.sum_append, add_comm]
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
        simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, List.map_cons,
          List.prod_cons, smul_smul]
  exact (hgerm w).eq_of_nhds

end ParametrixRecursion

end PaperLib.Geometry.IndexTheory
