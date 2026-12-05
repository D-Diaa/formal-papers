/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.DirichletBucklingPerturbation

import TauCeti.MeasureTheory.Function.L2Space

/-!
# Higher-Order Poly-Laplacian Energy Forms, Sobolev Spaces, and Variational Eigenvalues

Variational theory under standard Lean axioms for Dirichlet eigenvalues of the poly-Laplacian
`(-Δ)^p` on an open subset `Ω : TopologicalSpace.Opens M` of a smooth boundaryless Riemannian
manifold `(M, g)`:

1. **Iterated Laplace–Beltrami operators and order-`r` energy forms** (`iteratedLaplaceBeltrami`,
   `iteratedNegLaplaceBeltrami`, `orderEnergyBilinForm`), Green identities, and Chen–Qian
   interpolation `E_r(u, u)^p ≤ E_0(u, u)^{p - r} E_p(u, u)^r`.
2. **Canonical higher-order Sobolev spaces** `SobolevHp0 I Ω p` (`H^p_0(Ω)`), continuous forms
   `orderEnergyForm`, `massForm`, `polyDirichletForm`, `dirichletForm`, forgetful map `toH10`,
   injective `L²` embedding `toLp`, and `(p + 1)⁻¹`-coercivity of `polyDirichletForm + massForm`.
3. **Variational Dirichlet poly-Laplacian eigenvalues** (`polyDirichletEigenvalue`, 0-indexed),
   smooth density reduction, domain monotonicity, and Riemannian isometry invariance.

## Main declarations

* `Manifold.iteratedLaplaceBeltrami`, `Manifold.iteratedNegLaplaceBeltrami`,
  `Manifold.orderEnergyBilinForm`, `Manifold.orderEnergyBilinForm_pow_le`.
* `Manifold.PreSobolevHp0`, `Manifold.SobolevHp0`, `Manifold.SobolevHp0.ofSmoothCompact`,
  `Manifold.SobolevHp0.toLp`, `Manifold.SobolevHp0.toH10`, `Manifold.SobolevHp0.orderEnergyForm`,
  `Manifold.SobolevHp0.massForm`, `Manifold.SobolevHp0.polyDirichletForm`,
  `Manifold.SobolevHp0.toLp_injective`, `Manifold.SobolevHp0.isPosDefOn_massForm`,
  `Manifold.SobolevHp0.isCoercive_polyDirichletForm_add_massForm`.
* `Manifold.polyDirichletEigenvalue`, `Manifold.polyDirichletEigenvalue_eq_smooth`,
  `Manifold.polyDirichletEigenvalue_le_of_le`, `Manifold.polyDirichletEigenvalue_eq_of_isometry`.
-/

public section

open Bundle CovariantDerivative MeasureTheory Set TauCeti TauCeti.Manifold TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Manifold

/-! ### Section 1: Iterated Laplace–Beltrami Operators -/

section IteratedLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Iterated Laplace–Beltrami operator `Δ^k f` on a smooth Riemannian manifold. -/
def iteratedLaplaceBeltrami : ℕ → (M → ℝ) → (M → ℝ)
  | 0, f => f
  | k + 1, f =>
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    laplaceBeltrami I (iteratedLaplaceBeltrami k f)

/-- Iterated sign-flipped Laplace–Beltrami operator `(-Δ)^k f` on a smooth Riemannian manifold. -/
def iteratedNegLaplaceBeltrami : ℕ → (M → ℝ) → (M → ℝ)
  | 0, f => f
  | k + 1, f =>
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    fun x ↦ -laplaceBeltrami I (iteratedNegLaplaceBeltrami k f) x

@[simp, grind =]
lemma iteratedLaplaceBeltrami_zero_order (f : M → ℝ) :
    iteratedLaplaceBeltrami I 0 f = f := (rfl)

@[simp, grind =]
lemma iteratedLaplaceBeltrami_succ (k : ℕ) (f : M → ℝ) :
    iteratedLaplaceBeltrami I (k + 1) f =
      (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      laplaceBeltrami I (iteratedLaplaceBeltrami I k f)) := (rfl)

@[simp, grind =]
lemma iteratedNegLaplaceBeltrami_zero_order (f : M → ℝ) :
    iteratedNegLaplaceBeltrami I 0 f = f := (rfl)

@[simp, grind =]
lemma iteratedNegLaplaceBeltrami_succ (k : ℕ) (f : M → ℝ) (x : M) :
    iteratedNegLaplaceBeltrami I (k + 1) f x =
      (let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      -laplaceBeltrami I (iteratedNegLaplaceBeltrami I k f) x) := (rfl)

lemma iteratedLaplaceBeltrami_add_order (a b : ℕ) (f : M → ℝ) :
    iteratedLaplaceBeltrami I (a + b) f =
      iteratedLaplaceBeltrami I a (iteratedLaplaceBeltrami I b f) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, iteratedLaplaceBeltrami_succ, ih]; rfl

lemma iteratedNegLaplaceBeltrami_add_order (a b : ℕ) (f : M → ℝ) :
    iteratedNegLaplaceBeltrami I (a + b) f =
      iteratedNegLaplaceBeltrami I a (iteratedNegLaplaceBeltrami I b f) := by
  induction a with
  | zero => simp
  | succ a ih =>
    ext x
    rw [Nat.succ_add, iteratedNegLaplaceBeltrami_succ, ih]; rfl

variable {I}

lemma contMDiff_iteratedLaplaceBeltrami {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (k : ℕ) :
    ContMDiff I 𝓘(ℝ) ∞ (iteratedLaplaceBeltrami I k f) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    simpa only [iteratedLaplaceBeltrami_succ] using
      contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) le_rfl ih

lemma contMDiff_iteratedNegLaplaceBeltrami {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (k : ℕ) :
    ContMDiff I 𝓘(ℝ) ∞ (iteratedNegLaplaceBeltrami I k f) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    exact (contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) le_rfl ih).neg

lemma hasCompactSupport_iteratedLaplaceBeltrami {f : M → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedLaplaceBeltrami I k f) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.laplaceBeltrami I

lemma hasCompactSupport_iteratedNegLaplaceBeltrami {f : M → ℝ} (hf : HasCompactSupport f)
    (k : ℕ) : HasCompactSupport (iteratedNegLaplaceBeltrami I k f) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k with
  | zero => exact hf
  | succ k ih => exact (ih.laplaceBeltrami I).neg

lemma iteratedLaplaceBeltrami_zero (k : ℕ) (x : M) :
    iteratedLaplaceBeltrami I k (0 : M → ℝ) x = 0 := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedLaplaceBeltrami_succ,
      show iteratedLaplaceBeltrami I k (0 : M → ℝ) = 0 from funext ih]
    exact laplaceBeltrami_zero I x

lemma iteratedLaplaceBeltrami_add {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (k : ℕ) (x : M) :
    iteratedLaplaceBeltrami I k (f + g) x =
      iteratedLaplaceBeltrami I k f x + iteratedLaplaceBeltrami I k g x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedLaplaceBeltrami_succ,
      show iteratedLaplaceBeltrami I k (f + g) =
          iteratedLaplaceBeltrami I k f + iteratedLaplaceBeltrami I k g from funext ih]
    exact laplaceBeltrami_add I ((contMDiff_iteratedLaplaceBeltrami hf k).of_le (by simp))
      ((contMDiff_iteratedLaplaceBeltrami hg k).of_le (by simp)) x

lemma iteratedLaplaceBeltrami_smul (c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (k : ℕ)
    (x : M) :
    iteratedLaplaceBeltrami I k (c • f) x = c * iteratedLaplaceBeltrami I k f x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedLaplaceBeltrami_succ,
      show iteratedLaplaceBeltrami I k (c • f) = c • iteratedLaplaceBeltrami I k f from funext ih]
    exact laplaceBeltrami_smul I c ((contMDiff_iteratedLaplaceBeltrami hf k).of_le (by simp)) x

lemma iteratedLaplaceBeltrami_neg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (k : ℕ) (x : M) :
    iteratedLaplaceBeltrami I k (-f) x = -iteratedLaplaceBeltrami I k f x := by
  rw [← neg_one_smul ℝ f, iteratedLaplaceBeltrami_smul (-1) hf, neg_one_mul]

lemma iteratedLaplaceBeltrami_sub {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (k : ℕ) (x : M) :
    iteratedLaplaceBeltrami I k (f - g) x =
      iteratedLaplaceBeltrami I k f x - iteratedLaplaceBeltrami I k g x := by
  have hneg : ContMDiff I 𝓘(ℝ) ∞ (-g) := hg.neg
  rw [sub_eq_add_neg, iteratedLaplaceBeltrami_add hf hneg, iteratedLaplaceBeltrami_neg hg,
    sub_eq_add_neg]

lemma iteratedNegLaplaceBeltrami_eq_neg_one_pow_mul {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (k : ℕ) (x : M) :
    iteratedNegLaplaceBeltrami I k f x = (-1 : ℝ) ^ k * iteratedLaplaceBeltrami I k f x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedNegLaplaceBeltrami_succ,
      show iteratedNegLaplaceBeltrami I k f = (-1 : ℝ) ^ k • iteratedLaplaceBeltrami I k f from
        funext ih]
    dsimp only
    rw [laplaceBeltrami_smul I _ ((contMDiff_iteratedLaplaceBeltrami hf k).of_le (by simp)),
      iteratedLaplaceBeltrami_succ, pow_succ]
    ring

lemma iteratedNegLaplaceBeltrami_zero (k : ℕ) (x : M) :
    iteratedNegLaplaceBeltrami I k (0 : M → ℝ) x = 0 := by
  have hz : ContMDiff I 𝓘(ℝ) ∞ (0 : M → ℝ) := contMDiff_const
  rw [iteratedNegLaplaceBeltrami_eq_neg_one_pow_mul hz, iteratedLaplaceBeltrami_zero, mul_zero]

lemma iteratedNegLaplaceBeltrami_add {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (k : ℕ) (x : M) :
    iteratedNegLaplaceBeltrami I k (f + g) x =
      iteratedNegLaplaceBeltrami I k f x + iteratedNegLaplaceBeltrami I k g x := by
  simp only [iteratedNegLaplaceBeltrami_eq_neg_one_pow_mul (hf.add hg),
    iteratedNegLaplaceBeltrami_eq_neg_one_pow_mul hf,
    iteratedNegLaplaceBeltrami_eq_neg_one_pow_mul hg, iteratedLaplaceBeltrami_add hf hg, mul_add]

lemma iteratedNegLaplaceBeltrami_smul (c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (k : ℕ)
    (x : M) :
    iteratedNegLaplaceBeltrami I k (c • f) x = c * iteratedNegLaplaceBeltrami I k f x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedNegLaplaceBeltrami_succ,
      show iteratedNegLaplaceBeltrami I k (c • f) = c • iteratedNegLaplaceBeltrami I k f from
        funext ih]
    dsimp only
    rw [laplaceBeltrami_smul I c ((contMDiff_iteratedNegLaplaceBeltrami hf k).of_le (by simp)),
      iteratedNegLaplaceBeltrami_succ]
    ring

lemma iteratedLaplaceBeltrami_eq_zero_of_notMem_tsupport {f : M → ℝ} {x : M}
    (hx : x ∉ tsupport f) (k : ℕ) : iteratedLaplaceBeltrami I k f x = 0 := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k generalizing x with
  | zero => exact image_eq_zero_of_notMem_tsupport hx
  | succ k ih =>
    refine laplaceBeltrami_eq_zero_of_notMem_tsupport I fun hmem ↦ hx ?_
    exact closure_minimal (fun y (hy : y ∈ Function.support (iteratedLaplaceBeltrami I k f)) ↦
      by_contra fun hnot ↦ hy (ih hnot)) (isClosed_tsupport f) hmem

lemma iteratedLaplaceBeltrami_comp_isometry
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ E (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) {u : N → ℝ} (hu : ContMDiff J 𝓘(ℝ) ∞ u) (k : ℕ) (x : M) :
    iteratedLaplaceBeltrami I k (u ∘ Φ) x = iteratedLaplaceBeltrami J k u (Φ x) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 E (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iteratedLaplaceBeltrami_succ, iteratedLaplaceBeltrami_succ,
      show iteratedLaplaceBeltrami I k (u ∘ Φ) = iteratedLaplaceBeltrami J k u ∘ Φ from
        funext ih]
    exact Φ.laplaceBeltrami_comp ((contMDiff_iteratedLaplaceBeltrami hu k).of_le (by simp) (Φ x))

end IteratedLaplacian

/-! ### Section 2: Order-`r` Energy Forms and Chen–Qian Interpolation -/

section OrderEnergyForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma integrable_iteratedLaplaceBeltrami_mul {Ω : Opens M} (k : ℕ)
    (u v : SmoothCompactSupport I Ω) :
    Integrable (fun x ↦ iteratedLaplaceBeltrami I k (u : M → ℝ) x *
        iteratedLaplaceBeltrami I k (v : M → ℝ) x) (riemannianVolume I M) :=
  ((contMDiff_iteratedLaplaceBeltrami u.contMDiff k).continuous.mul
    (contMDiff_iteratedLaplaceBeltrami v.contMDiff k).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedLaplaceBeltrami u.hasCompactSupport k).mul_right

private lemma integrable_inner_mgradient_iteratedLaplaceBeltrami {Ω : Opens M} (k : ℕ)
    (u v : SmoothCompactSupport I Ω) :
    Integrable (fun x ↦ ⟪mgradient I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x,
        mgradient I (iteratedLaplaceBeltrami I k (v : M → ℝ)) x⟫_ℝ) (riemannianVolume I M) :=
  (continuous_inner_mgradient
    ((contMDiff_iteratedLaplaceBeltrami u.contMDiff k).of_le (by simp))
    ((contMDiff_iteratedLaplaceBeltrami v.contMDiff k).of_le (by simp))
    ).integrable_of_hasCompactSupport
    ((hasCompactSupport_iteratedLaplaceBeltrami u.hasCompactSupport k).inner_mgradient
      (I := I) _)

/-- The order-`r` energy bilinear form on `SmoothCompactSupport I Ω`:
`∫ (Δ^{r/2} u)(Δ^{r/2} v) dV` for even `r`, and `∫ ⟪∇(Δ^{(r-1)/2} u), ∇(Δ^{(r-1)/2} v)⟫ dV`
for odd `r`. -/
def orderEnergyBilinForm (Ω : Opens M) (r : ℕ) : BilinForm ℝ (SmoothCompactSupport I Ω) :=
  let k := r / 2
  if r % 2 = 0 then
    LinearMap.mk₂ ℝ
      (fun u v ↦ ∫ x, iteratedLaplaceBeltrami I k (u : M → ℝ) x *
          iteratedLaplaceBeltrami I k (v : M → ℝ) x ∂riemannianVolume I M)
      (fun u v w ↦ by
        simp only [SmoothCompactSupport.coe_add, iteratedLaplaceBeltrami_add u.contMDiff
          v.contMDiff k, add_mul]
        exact integral_add (integrable_iteratedLaplaceBeltrami_mul I k u w)
          (integrable_iteratedLaplaceBeltrami_mul I k v w))
      (fun c u v ↦ by
        simp only [SmoothCompactSupport.coe_smul, iteratedLaplaceBeltrami_smul c u.contMDiff k,
          mul_assoc, integral_const_mul, smul_eq_mul])
      (fun u v w ↦ by
        simp only [SmoothCompactSupport.coe_add, iteratedLaplaceBeltrami_add v.contMDiff
          w.contMDiff k, mul_add]
        exact integral_add (integrable_iteratedLaplaceBeltrami_mul I k u v)
          (integrable_iteratedLaplaceBeltrami_mul I k u w))
      (fun c u v ↦ by
        simp only [SmoothCompactSupport.coe_smul, iteratedLaplaceBeltrami_smul c v.contMDiff k,
          mul_left_comm, integral_const_mul, smul_eq_mul])
  else
    LinearMap.mk₂ ℝ
      (fun u v ↦ ∫ x, ⟪mgradient I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x,
          mgradient I (iteratedLaplaceBeltrami I k (v : M → ℝ)) x⟫_ℝ ∂riemannianVolume I M)
      (fun u v w ↦ by
        rw [show iteratedLaplaceBeltrami I k ((u + v : SmoothCompactSupport I Ω) : M → ℝ) =
            iteratedLaplaceBeltrami I k u + iteratedLaplaceBeltrami I k v from
            funext fun x ↦ iteratedLaplaceBeltrami_add u.contMDiff v.contMDiff k x,
          mgradient_add ((contMDiff_iteratedLaplaceBeltrami u.contMDiff k).of_le
            (by simp) |>.mdifferentiable one_ne_zero)
            ((contMDiff_iteratedLaplaceBeltrami v.contMDiff k).of_le
            (by simp) |>.mdifferentiable one_ne_zero)]
        simp only [Pi.add_apply, inner_add_left]
        exact integral_add (integrable_inner_mgradient_iteratedLaplaceBeltrami I k u w)
          (integrable_inner_mgradient_iteratedLaplaceBeltrami I k v w))
      (fun c u v ↦ by
        rw [show iteratedLaplaceBeltrami I k ((c • u : SmoothCompactSupport I Ω) : M → ℝ) =
            c • iteratedLaplaceBeltrami I k u from
            funext fun x ↦ iteratedLaplaceBeltrami_smul c u.contMDiff k x]
        simp only [mgradient_smul, Pi.smul_apply, inner_smul_left, conj_trivial,
          integral_const_mul, smul_eq_mul])
      (fun u v w ↦ by
        rw [show iteratedLaplaceBeltrami I k ((v + w : SmoothCompactSupport I Ω) : M → ℝ) =
            iteratedLaplaceBeltrami I k v + iteratedLaplaceBeltrami I k w from
            funext fun x ↦ iteratedLaplaceBeltrami_add v.contMDiff w.contMDiff k x,
          mgradient_add ((contMDiff_iteratedLaplaceBeltrami v.contMDiff k).of_le
            (by simp) |>.mdifferentiable one_ne_zero)
            ((contMDiff_iteratedLaplaceBeltrami w.contMDiff k).of_le
            (by simp) |>.mdifferentiable one_ne_zero)]
        simp only [Pi.add_apply, inner_add_right]
        exact integral_add (integrable_inner_mgradient_iteratedLaplaceBeltrami I k u v)
          (integrable_inner_mgradient_iteratedLaplaceBeltrami I k u w))
      (fun c u v ↦ by
        rw [show iteratedLaplaceBeltrami I k ((c • v : SmoothCompactSupport I Ω) : M → ℝ) =
            c • iteratedLaplaceBeltrami I k v from
            funext fun x ↦ iteratedLaplaceBeltrami_smul c v.contMDiff k x]
        simp only [mgradient_smul, Pi.smul_apply, inner_smul_right, integral_const_mul,
          smul_eq_mul])

variable {I}

@[simp]
lemma orderEnergyBilinForm_even (Ω : Opens M) (k : ℕ) (u v : SmoothCompactSupport I Ω) :
    orderEnergyBilinForm I Ω (2 * k) u v =
      ∫ x, iteratedLaplaceBeltrami I k (u : M → ℝ) x *
        iteratedLaplaceBeltrami I k (v : M → ℝ) x ∂riemannianVolume I M := by
  simp [orderEnergyBilinForm]

@[simp]
lemma orderEnergyBilinForm_odd (Ω : Opens M) (k : ℕ) (u v : SmoothCompactSupport I Ω) :
    orderEnergyBilinForm I Ω (2 * k + 1) u v =
      ∫ x, ⟪mgradient I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x,
        mgradient I (iteratedLaplaceBeltrami I k (v : M → ℝ)) x⟫_ℝ ∂riemannianVolume I M := by
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [orderEnergyBilinForm, hd]

@[simp]
lemma orderEnergyBilinForm_zero_eq_mass (Ω : Opens M) :
    orderEnergyBilinForm I Ω 0 = massBilinForm I Ω := by
  ext u v; simpa using orderEnergyBilinForm_even Ω 0 u v

@[simp]
lemma orderEnergyBilinForm_one_eq_dirichlet (Ω : Opens M) :
    orderEnergyBilinForm I Ω 1 = dirichletBilinForm I Ω := by
  ext u v; simpa using orderEnergyBilinForm_odd Ω 0 u v

@[simp]
lemma orderEnergyBilinForm_two_eq_buckling (Ω : Opens M) :
    orderEnergyBilinForm I Ω 2 = bucklingBilinForm I Ω := by
  ext u v
  have h := orderEnergyBilinForm_even Ω 1 u v
  simp only [mul_one, iteratedLaplaceBeltrami_succ, iteratedLaplaceBeltrami_zero_order] at h
  rw [h, bucklingBilinForm_apply]

lemma orderEnergyBilinForm_comm (Ω : Opens M) (r : ℕ) (u v : SmoothCompactSupport I Ω) :
    orderEnergyBilinForm I Ω r u v = orderEnergyBilinForm I Ω r v u := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [orderEnergyBilinForm_even, orderEnergyBilinForm_even]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  · rw [orderEnergyBilinForm_odd, orderEnergyBilinForm_odd]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)

lemma orderEnergyBilinForm_self_nonneg (Ω : Opens M) (r : ℕ) (u : SmoothCompactSupport I Ω) :
    0 ≤ orderEnergyBilinForm I Ω r u u := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [orderEnergyBilinForm_even]; exact integral_nonneg fun _ ↦ mul_self_nonneg _
  · rw [orderEnergyBilinForm_odd]; exact integral_nonneg fun _ ↦ real_inner_self_nonneg

lemma orderEnergyBilinForm_isNonnegOn (Ω : Opens M) (r : ℕ) :
    (orderEnergyBilinForm I Ω r).IsNonnegOn ⊤ := fun u _ ↦ orderEnergyBilinForm_self_nonneg Ω r u

end OrderEnergyForms

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma integral_iteratedLaplaceBeltrami_mul_eq (k m : ℕ)
    {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (huc : HasCompactSupport u)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
    ∫ x, iteratedLaplaceBeltrami I k u x * iteratedLaplaceBeltrami I m v x
        ∂riemannianVolume I M =
      ∫ x, u x * iteratedLaplaceBeltrami I (k + m) v x ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [iteratedLaplaceBeltrami_succ]
    have hgreen := integral_mul_laplaceBeltrami_right_eq_left
      ((contMDiff_iteratedLaplaceBeltrami hu k).of_le (by simp))
      (hasCompactSupport_iteratedLaplaceBeltrami huc k)
      ((contMDiff_iteratedLaplaceBeltrami hv m).of_le (by simp))
    rw [← hgreen,
      show laplaceBeltrami I (iteratedLaplaceBeltrami I m v) =
        iteratedLaplaceBeltrami I (m + 1) v from rfl,
      ih (m + 1), show k + (m + 1) = k + 1 + m by omega]

/-- Higher-order Green identity on `SmoothCompactSupport I Ω`:
`orderEnergyBilinForm I Ω r u v = ∫ u · (-Δ)^r v dV`. -/
theorem orderEnergyBilinForm_eq_integral_mul_iteratedNegLaplace {Ω : Opens M} (r : ℕ)
    (u v : SmoothCompactSupport I Ω) :
    orderEnergyBilinForm I Ω r u v =
      ∫ x, u x * iteratedNegLaplaceBeltrami I r (v : M → ℝ) x ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [orderEnergyBilinForm_even,
      integral_iteratedLaplaceBeltrami_mul_eq k k u.contMDiff u.hasCompactSupport v.contMDiff]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [iteratedNegLaplaceBeltrami_eq_neg_one_pow_mul v.contMDiff, show k + k = 2 * k by omega,
      pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [orderEnergyBilinForm_odd]
    have h1 := integral_mul_laplaceBeltrami
      ((contMDiff_iteratedLaplaceBeltrami u.contMDiff k).of_le (by simp))
      (hasCompactSupport_iteratedLaplaceBeltrami u.hasCompactSupport k)
      ((contMDiff_iteratedLaplaceBeltrami v.contMDiff k).of_le (by simp))
    have h2 : ∫ x, ⟪mgradient I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x,
          mgradient I (iteratedLaplaceBeltrami I k (v : M → ℝ)) x⟫_ℝ ∂riemannianVolume I M =
        -∫ x, iteratedLaplaceBeltrami I k (u : M → ℝ) x *
          iteratedLaplaceBeltrami I (k + 1) (v : M → ℝ) x ∂riemannianVolume I M := by
      change _ = -∫ x, iteratedLaplaceBeltrami I k (u : M → ℝ) x *
        laplaceBeltrami I (iteratedLaplaceBeltrami I k (v : M → ℝ)) x ∂riemannianVolume I M
      rw [h1, neg_neg]
    rw [h2, integral_iteratedLaplaceBeltrami_mul_eq k (k + 1) u.contMDiff u.hasCompactSupport
      v.contMDiff, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [iteratedNegLaplaceBeltrami_eq_neg_one_pow_mul v.contMDiff,
      show k + (k + 1) = 2 * k + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M] in
private lemma integral_inner_sq_le_of_contMDiff {F G : (x : M) → TangentSpace I x}
    (hF_cont : Continuous (fun x ↦ ⟪F x, G x⟫_ℝ)) (hF_norm : Continuous (fun x ↦ ‖F x‖))
    (hG_norm : Continuous (fun x ↦ ‖G x‖))
    (hF_supp : HasCompactSupport (fun x ↦ ‖F x‖))
    (hG_supp : HasCompactSupport (fun x ↦ ‖G x‖))
    (hFG_supp : HasCompactSupport (fun x ↦ ⟪F x, G x⟫_ℝ)) :
    (∫ x, ⟪F x, G x⟫_ℝ ∂riemannianVolume I M) ^ 2 ≤
      (∫ x, ‖F x‖ ^ 2 ∂riemannianVolume I M) * ∫ x, ‖G x‖ ^ 2 ∂riemannianVolume I M := by
  have hint_fg : Integrable (fun x ↦ ⟪F x, G x⟫_ℝ) (riemannianVolume I M) :=
    hF_cont.integrable_of_hasCompactSupport hFG_supp
  have hint_nm : Integrable (fun x ↦ ‖F x‖ * ‖G x‖) (riemannianVolume I M) :=
    (hF_norm.mul hG_norm).integrable_of_hasCompactSupport hF_supp.mul_right
  have habs : |∫ x, ⟪F x, G x⟫_ℝ ∂riemannianVolume I M| ≤
      ∫ x, ‖F x‖ * ‖G x‖ ∂riemannianVolume I M :=
    abs_integral_le_integral_abs.trans
      (integral_mono hint_fg.abs hint_nm fun x ↦ abs_real_inner_le_norm (F x) (G x))
  have hsq : (∫ x, ⟪F x, G x⟫_ℝ ∂riemannianVolume I M) ^ 2 ≤
      (∫ x, ‖F x‖ * ‖G x‖ ∂riemannianVolume I M) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcs := integral_sq_le_of_memLp (μ := riemannianVolume I M)
    (hF_norm.memLp_of_hasCompactSupport hF_supp) (hG_norm.memLp_of_hasCompactSupport hG_supp)
  simp only [← sq] at hcs
  exact hsq.trans hcs

/-- **Higher-order energy Cauchy–Schwarz inequality**: for `1 ≤ r`,
`E_r(u, u)² ≤ E_{r-1}(u, u) E_{r+1}(u, u)`. -/
theorem orderEnergyBilinForm_sq_le {Ω : Opens M} {r : ℕ} (hr : 1 ≤ r)
    (u : SmoothCompactSupport I Ω) :
    orderEnergyBilinForm I Ω r u u ^ 2 ≤
      orderEnergyBilinForm I Ω (r - 1) u u * orderEnergyBilinForm I Ω (r + 1) u u := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hm1, orderEnergyBilinForm_even, orderEnergyBilinForm_odd, orderEnergyBilinForm_odd]
    have hk_smooth := contMDiff_iteratedLaplaceBeltrami u.contMDiff k
    have hk1_smooth := contMDiff_iteratedLaplaceBeltrami u.contMDiff (k + 1)
    have hk_supp := hasCompactSupport_iteratedLaplaceBeltrami (I := I) u.hasCompactSupport k
    have hk1_supp :=
      hasCompactSupport_iteratedLaplaceBeltrami (I := I) u.hasCompactSupport (k + 1)
    have hgreen : ∫ x, iteratedLaplaceBeltrami I (k + 1) (u : M → ℝ) x *
          iteratedLaplaceBeltrami I (k + 1) (u : M → ℝ) x ∂riemannianVolume I M =
        -∫ x, ⟪mgradient I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x,
          mgradient I (iteratedLaplaceBeltrami I (k + 1) (u : M → ℝ)) x⟫_ℝ
          ∂riemannianVolume I M := by
      have h := integral_mul_laplaceBeltrami (hk1_smooth.of_le (by simp)) hk1_supp
        (hk_smooth.of_le (by simp))
      have h' : ∫ x, iteratedLaplaceBeltrami I (k + 1) (u : M → ℝ) x *
            laplaceBeltrami I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x ∂riemannianVolume I M =
          -∫ x, ⟪mgradient I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x,
            mgradient I (iteratedLaplaceBeltrami I (k + 1) (u : M → ℝ)) x⟫_ℝ
            ∂riemannianVolume I M := by
        rw [h]; congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
      simpa only [← iteratedLaplaceBeltrami_succ] using h'
    rw [hgreen, neg_sq]
    have hF_supp : HasCompactSupport (fun x ↦
        ‖mgradient I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x‖) :=
      HasCompactSupport.of_support_subset_isCompact hk_supp.isCompact fun x hx ↦ by
        by_contra hnot
        exact hx (by dsimp only; rw [mgradient_eq_zero_of_notMem_tsupport I hnot, norm_zero])
    have hG_supp : HasCompactSupport (fun x ↦
        ‖mgradient I (iteratedLaplaceBeltrami I (k + 1) (u : M → ℝ)) x‖) :=
      HasCompactSupport.of_support_subset_isCompact hk1_supp.isCompact fun x hx ↦ by
        by_contra hnot
        exact hx (by dsimp only; rw [mgradient_eq_zero_of_notMem_tsupport I hnot, norm_zero])
    have hcs := integral_inner_sq_le_of_contMDiff
      (continuous_inner_mgradient (hk_smooth.of_le (by simp)) (hk1_smooth.of_le (by simp)))
      (continuous_norm_mgradient (hk_smooth.of_le (by simp)))
      (continuous_norm_mgradient (hk1_smooth.of_le (by simp)))
      hF_supp hG_supp (hk_supp.inner_mgradient (I := I) _)
    simpa only [real_inner_self_eq_norm_sq] using hcs
  · have hm1 : 2 * k + 1 - 1 = 2 * k := by omega
    have hp1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hm1, hp1, orderEnergyBilinForm_odd, orderEnergyBilinForm_even, orderEnergyBilinForm_even]
    have hgreen : ∫ x, ⟪mgradient I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x,
          mgradient I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x⟫_ℝ ∂riemannianVolume I M =
        -∫ x, iteratedLaplaceBeltrami I k (u : M → ℝ) x *
          iteratedLaplaceBeltrami I (k + 1) (u : M → ℝ) x ∂riemannianVolume I M := by
      have h := integral_mul_laplaceBeltrami
        ((contMDiff_iteratedLaplaceBeltrami u.contMDiff k).of_le (by simp))
        (hasCompactSupport_iteratedLaplaceBeltrami u.hasCompactSupport k)
        ((contMDiff_iteratedLaplaceBeltrami u.contMDiff k).of_le (by simp))
      change _ = -∫ x, iteratedLaplaceBeltrami I k (u : M → ℝ) x *
        laplaceBeltrami I (iteratedLaplaceBeltrami I k (u : M → ℝ)) x ∂riemannianVolume I M
      rw [h, neg_neg]
    rw [hgreen, neg_sq]
    exact integral_sq_le_of_memLp
      ((contMDiff_iteratedLaplaceBeltrami u.contMDiff k).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_iteratedLaplaceBeltrami u.hasCompactSupport k))
      ((contMDiff_iteratedLaplaceBeltrami u.contMDiff (k + 1)
        ).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_iteratedLaplaceBeltrami u.hasCompactSupport (k + 1)))

private lemma sq_le_mul_succ_endpoint {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsq : ∀ i, 1 ≤ i → a i ^ 2 ≤ a (i - 1) * a (i + 1)) (d : ℕ) (hd : 1 ≤ d) (i : ℕ) :
    a (i + 1) ^ d ≤ a i ^ (d - 1) * a (i + d) := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp
    · have ih_next := ih hdpos (i + 1)
      have h1 := hsq (i + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      have hpow : (a (i + 1) ^ 2) ^ d ≤ (a i * a (i + 2)) ^ d :=
        pow_le_pow_left₀ (sq_nonneg _) h1 d
      rw [← pow_mul, mul_pow] at hpow
      have hcomb : a (i + 1) ^ (2 * d) ≤ a i ^ d * (a (i + 1) ^ (d - 1) * a (i + d + 1)) := by
        refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (ha i) d))
        simpa only [show i + 1 + d = i + d + 1 by omega] using ih_next
      rcases eq_or_lt_of_le (ha (i + 1)) with hzero | hpos
      · rw [← hzero, zero_pow (by omega)]
        exact mul_nonneg (pow_nonneg (ha i) _) (ha _)
      · have hcancel : a (i + 1) ^ (d - 1) * a (i + 1) ^ (d + 1) ≤
            a (i + 1) ^ (d - 1) * (a i ^ d * a (i + d + 1)) := by
          calc a (i + 1) ^ (d - 1) * a (i + 1) ^ (d + 1)
              = a (i + 1) ^ (2 * d) := by rw [← pow_add]; congr 1; omega
            _ ≤ a i ^ d * (a (i + 1) ^ (d - 1) * a (i + d + 1)) := hcomb
            _ = a (i + 1) ^ (d - 1) * (a i ^ d * a (i + d + 1)) := by ring
        have hres := le_of_mul_le_mul_left hcancel (pow_pos hpos (d - 1))
        simpa only [Nat.add_sub_cancel, add_assoc] using hres

private lemma sq_le_mul_succ_pow_le {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsq : ∀ i, 1 ≤ i → a i ^ 2 ≤ a (i - 1) * a (i + 1)) {r p : ℕ} (hrp : r ≤ p) :
    a r ^ p ≤ a 0 ^ (p - r) * a p ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpr : 1 ≤ p - r := by omega
    have hstep := sq_le_mul_succ_endpoint ha hsq (p - r) hpr r
    rw [show r + (p - r) = p by omega] at hstep
    have hrp' : r ≤ p := by omega
    have ih' := ih hrp'
    have hp1 : (a (r + 1) ^ (p - r)) ^ p ≤ (a r ^ (p - r - 1) * a p) ^ p :=
      pow_le_pow_left₀ (pow_nonneg (ha (r + 1)) _) hstep p
    have hp2 : (a r ^ (p - r - 1) * a p) ^ p ≤
        (a 0 ^ (p - r) * a p ^ r) ^ (p - r - 1) * a p ^ p := by
      rw [mul_pow, ← pow_mul, mul_comm (p - r - 1) p, pow_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (pow_nonneg (ha r) p) ih' (p - r - 1)) (pow_nonneg (ha p) p)
    have hp3 : a (r + 1) ^ (p * (p - r)) ≤
        (a 0 ^ (p - (r + 1)) * a p ^ (r + 1)) ^ (p - r) := by
      have he2 : (p - r) * (p - r - 1) = (p - (r + 1)) * (p - r) := by rw [mul_comm, Nat.sub_sub]
      have he3 : r * (p - r - 1) + p = (r + 1) * (p - r) := by zify [hrp', hpr]; ring
      calc a (r + 1) ^ (p * (p - r))
          = (a (r + 1) ^ (p - r)) ^ p := by rw [← pow_mul, mul_comm p (p - r)]
        _ ≤ (a r ^ (p - r - 1) * a p) ^ p := hp1
        _ ≤ (a 0 ^ (p - r) * a p ^ r) ^ (p - r - 1) * a p ^ p := hp2
        _ = a 0 ^ ((p - r) * (p - r - 1)) * a p ^ (r * (p - r - 1) + p) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
        _ = a 0 ^ ((p - (r + 1)) * (p - r)) * a p ^ ((r + 1) * (p - r)) := by rw [he2, he3]
        _ = (a 0 ^ (p - (r + 1)) * a p ^ (r + 1)) ^ (p - r) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [pow_mul] at hp3
    exact (pow_le_pow_iff_left₀ (pow_nonneg (ha (r + 1)) p)
      (mul_nonneg (pow_nonneg (ha 0) (p - (r + 1))) (pow_nonneg (ha p) (r + 1)))
      (by omega : p - r ≠ 0)).mp hp3

/-- **Chen–Qian interpolation inequality** on `SmoothCompactSupport I Ω`:
for `r ≤ p`, `E_r(u, u)^p ≤ E_0(u, u)^{p - r} E_p(u, u)^r`. -/
theorem orderEnergyBilinForm_pow_le {Ω : Opens M} {r p : ℕ} (hrp : r ≤ p)
    (u : SmoothCompactSupport I Ω) :
    orderEnergyBilinForm I Ω r u u ^ p ≤
      orderEnergyBilinForm I Ω 0 u u ^ (p - r) * orderEnergyBilinForm I Ω p u u ^ r :=
  sq_le_mul_succ_pow_le (fun k ↦ orderEnergyBilinForm_self_nonneg Ω k u)
    (fun _ hk ↦ orderEnergyBilinForm_sq_le hk u) hrp

/-- Additive intermediate-order energy bound on `SmoothCompactSupport I Ω`:
for `r ≤ p`, `E_r(u, u) ≤ E_0(u, u) + E_p(u, u)`. -/
theorem orderEnergyBilinForm_le_zero_add {Ω : Opens M} {r p : ℕ} (hrp : r ≤ p)
    (u : SmoothCompactSupport I Ω) :
    orderEnergyBilinForm I Ω r u u ≤
      orderEnergyBilinForm I Ω 0 u u + orderEnergyBilinForm I Ω p u u := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hr0 : r = 0 := Nat.le_zero.mp hrp
    subst hr0; linarith [orderEnergyBilinForm_self_nonneg Ω 0 u]
  · set E0 := orderEnergyBilinForm I Ω 0 u u
    set Ep := orderEnergyBilinForm I Ω p u u
    set Er := orderEnergyBilinForm I Ω r u u
    have hE0 : 0 ≤ E0 := orderEnergyBilinForm_self_nonneg Ω 0 u
    have hEp : 0 ≤ Ep := orderEnergyBilinForm_self_nonneg Ω p u
    have hEr : 0 ≤ Er := orderEnergyBilinForm_self_nonneg Ω r u
    have hpow : Er ^ p ≤ (E0 + Ep) ^ p := by
      calc Er ^ p ≤ E0 ^ (p - r) * Ep ^ r := orderEnergyBilinForm_pow_le hrp u
        _ ≤ (E0 + Ep) ^ (p - r) * (E0 + Ep) ^ r :=
            mul_le_mul (pow_le_pow_left₀ hE0 (by linarith) _)
              (pow_le_pow_left₀ hEp (by linarith) _) (pow_nonneg hEp _) (by positivity)
        _ = (E0 + Ep) ^ p := by rw [← pow_add, Nat.sub_add_cancel hrp]
    exact (pow_le_pow_iff_left₀ hEr (add_nonneg hE0 hEp) hp.ne').mp hpow

end Interpolation

/-! ### Section 3: Canonical Higher-Order Sobolev Spaces `SobolevHp0 I Ω p` -/

section SobolevHp0Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Pre-completion inner product space for `H^p_0(Ω)`. -/
def PreSobolevHp0 (Ω : Opens M) (_p : ℕ) : Type _ := SmoothCompactSupport I Ω

instance (Ω : Opens M) (p : ℕ) : AddCommGroup (PreSobolevHp0 I Ω p) :=
  inferInstanceAs (AddCommGroup (SmoothCompactSupport I Ω))

instance (Ω : Opens M) (p : ℕ) : Module ℝ (PreSobolevHp0 I Ω p) :=
  inferInstanceAs (Module ℝ (SmoothCompactSupport I Ω))

namespace PreSobolevHp0

variable {I} {Ω : Opens M} {p : ℕ}

/-- Identification of `SmoothCompactSupport I Ω` with `PreSobolevHp0 I Ω p`. -/
def toPre : SmoothCompactSupport I Ω ≃ₗ[ℝ] PreSobolevHp0 I Ω p := LinearEquiv.refl ℝ _

/-- Identification of `PreSobolevHp0 I Ω p` with `SmoothCompactSupport I Ω`. -/
def ofPre : PreSobolevHp0 I Ω p ≃ₗ[ℝ] SmoothCompactSupport I Ω := toPre.symm

@[simp] lemma toPre_ofPre (u : PreSobolevHp0 I Ω p) : toPre (ofPre u) = u := (rfl)

@[simp] lemma ofPre_toPre (u : SmoothCompactSupport I Ω) : ofPre (toPre (p := p) u) = u := (rfl)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `H^p` pre-inner product `∑_{r=0}^p E_r(u, v)` on `PreSobolevHp0 I Ω p`. -/
abbrev preInner : PreInnerProductSpace.Core ℝ (PreSobolevHp0 I Ω p) where
  inner u v := ∑ r ∈ Finset.range (p + 1), orderEnergyBilinForm I Ω r (ofPre u) (ofPre v)
  conj_inner_symm u v := by
    simp only [conj_trivial]
    exact Finset.sum_congr rfl fun r _ ↦ orderEnergyBilinForm_comm Ω r _ _
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun r _ ↦ orderEnergyBilinForm_self_nonneg Ω r _
  add_left u v w := by
    simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  smul_left u v c := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial, ← Finset.mul_sum]

instance : SeminormedAddCommGroup (PreSobolevHp0 I Ω p) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner)

instance : InnerProductSpace ℝ (PreSobolevHp0 I Ω p) := InnerProductSpace.ofCore preInner

lemma inner_toPre (u v : SmoothCompactSupport I Ω) :
    ⟪(toPre u : PreSobolevHp0 I Ω p), toPre v⟫_ℝ =
      ∑ r ∈ Finset.range (p + 1), orderEnergyBilinForm I Ω r u v := (rfl)

end PreSobolevHp0

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The canonical higher-order Sobolev space `H^p_0(Ω)` as the Hilbert completion of
`PreSobolevHp0 I Ω p`. -/
abbrev SobolevHp0 (Ω : Opens M) (p : ℕ) := UniformSpace.Completion (PreSobolevHp0 I Ω p)

namespace SobolevHp0

variable {I} {Ω : Opens M} {p : ℕ}

/-- Canonical linear inclusion `SmoothCompactSupport I Ω →ₗ[ℝ] SobolevHp0 I Ω p`. -/
def ofSmoothCompact : SmoothCompactSupport I Ω →ₗ[ℝ] SobolevHp0 I Ω p :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ PreSobolevHp0.toPre.toLinearMap

lemma ofSmoothCompact_apply (u : SmoothCompactSupport I Ω) :
    ofSmoothCompact (p := p) u =
      ((PreSobolevHp0.toPre u : PreSobolevHp0 I Ω p) : SobolevHp0 I Ω p) :=
  (rfl)

@[simp]
theorem inner_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    ⟪ofSmoothCompact (p := p) u, ofSmoothCompact (p := p) v⟫_ℝ =
      ∑ r ∈ Finset.range (p + 1), orderEnergyBilinForm I Ω r u v := by
  rw [ofSmoothCompact_apply, ofSmoothCompact_apply, UniformSpace.Completion.inner_coe,
    PreSobolevHp0.inner_toPre]

theorem norm_ofSmoothCompact_sq (u : SmoothCompactSupport I Ω) :
    ‖ofSmoothCompact (p := p) u‖ ^ 2 =
      ∑ r ∈ Finset.range (p + 1), orderEnergyBilinForm I Ω r u u := by
  rw [← real_inner_self_eq_norm_sq, inner_ofSmoothCompact]

theorem denseRange_ofSmoothCompact :
    DenseRange (ofSmoothCompact (I := I) (Ω := Ω) (p := p)) :=
  UniformSpace.Completion.denseRange_coe.comp PreSobolevHp0.toPre.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

theorem induction_on {P : SobolevHp0 I Ω p → Prop} (w : SobolevHp0 I Ω p)
    (hp : IsClosed {w | P w}) (h : ∀ u : SmoothCompactSupport I Ω, P (ofSmoothCompact u)) :
    P w :=
  denseRange_ofSmoothCompact.induction_on w hp h

private lemma abs_orderEnergyBilinForm_le_norm (r : ℕ) (hr : r ≤ p)
    (u v : SmoothCompactSupport I Ω) :
    |orderEnergyBilinForm I Ω r u v| ≤
      ‖(PreSobolevHp0.toPre u : PreSobolevHp0 I Ω p)‖ *
        ‖(PreSobolevHp0.toPre v : PreSobolevHp0 I Ω p)‖ := by
  set a := orderEnergyBilinForm I Ω r u u
  set b := orderEnergyBilinForm I Ω r u v
  set c := orderEnergyBilinForm I Ω r v v
  have hsq : b ^ 2 ≤ a * c := by
    have hnonneg : ∀ t : ℝ, 0 ≤ orderEnergyBilinForm I Ω r (t • u + v) (t • u + v) := fun t ↦
      orderEnergyBilinForm_self_nonneg Ω r _
    have hexp : ∀ t : ℝ, orderEnergyBilinForm I Ω r (t • u + v) (t • u + v) =
        a * t ^ 2 + 2 * b * t + c := fun t ↦ by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        orderEnergyBilinForm_comm Ω r v u, a, b, c]
      ring
    by_cases ha : a = 0
    · by_contra hgt; push Not at hgt
      have hne0 : b ≠ 0 := fun hz ↦ by
        nlinarith [orderEnergyBilinForm_self_nonneg Ω r v, hz, ha]
      have hbad := hnonneg (-(c + 1) / (2 * b))
      rw [hexp, ha, zero_mul, zero_add, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne0)] at hbad
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne (orderEnergyBilinForm_self_nonneg Ω r u) (Ne.symm ha)
      have hbad := hnonneg (-b / a)
      rw [hexp] at hbad
      have hmul : a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) = a * c - b ^ 2 := by
        field_simp [ha_pos.ne']; ring
      nlinarith [mul_nonneg ha_pos.le hbad]
  have hle_u : a ≤ ‖(PreSobolevHp0.toPre u : PreSobolevHp0 I Ω p)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PreSobolevHp0.inner_toPre]
    exact Finset.single_le_sum (fun k _ ↦ orderEnergyBilinForm_self_nonneg Ω k u)
      (Finset.mem_range.mpr (by omega))
  have hle_v : c ≤ ‖(PreSobolevHp0.toPre v : PreSobolevHp0 I Ω p)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PreSobolevHp0.inner_toPre]
    exact Finset.single_le_sum (fun k _ ↦ orderEnergyBilinForm_self_nonneg Ω k v)
      (Finset.mem_range.mpr (by omega))
  have hprod : b ^ 2 ≤ (‖(PreSobolevHp0.toPre u : PreSobolevHp0 I Ω p)‖ *
      ‖(PreSobolevHp0.toPre v : PreSobolevHp0 I Ω p)‖) ^ 2 := by
    rw [mul_pow]
    exact hsq.trans (mul_le_mul hle_u hle_v (orderEnergyBilinForm_self_nonneg Ω r v) (sq_nonneg _))
  exact abs_le.mpr (abs_le_of_sq_le_sq' hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Continuous order-`r` energy bilinear form on `SobolevHp0 I Ω p` for `r ≤ p`. -/
def orderEnergyForm (r : ℕ) (hr : r ≤ p) : SobolevHp0 I Ω p →L[ℝ] SobolevHp0 I Ω p →L[ℝ] ℝ :=
  let preBilin : PreSobolevHp0 I Ω p →L[ℝ] PreSobolevHp0 I Ω p →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      ((orderEnergyBilinForm I Ω r).comp PreSobolevHp0.ofPre.toLinearMap
        PreSobolevHp0.ofPre.toLinearMap) 1 fun u v ↦ by
      rw [Real.norm_eq_abs, one_mul]
      exact abs_orderEnergyBilinForm_le_norm r hr (PreSobolevHp0.ofPre u) (PreSobolevHp0.ofPre v)
  let extLin : PreSobolevHp0 I Ω p →ₗ[ℝ] (SobolevHp0 I Ω p →L[ℝ] ℝ) :=
    { toFun u := (preBilin u).fromCompletion
      map_add' u v := by
        ext w; refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
        simp only [_root_.add_apply, ofSmoothCompact_apply,
          ContinuousLinearMap.fromCompletion_apply_coe, map_add]
      map_smul' c u := by
        ext w; refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
        simp only [RingHom.id_apply, _root_.smul_apply, ofSmoothCompact_apply,
          ContinuousLinearMap.fromCompletion_apply_coe, map_smul] }
  let extCont : PreSobolevHp0 I Ω p →L[ℝ] (SobolevHp0 I Ω p →L[ℝ] ℝ) :=
    LinearMap.mkContinuous extLin 1 fun u ↦
      ContinuousLinearMap.opNorm_le_bound (extLin u) (by rw [one_mul]; exact norm_nonneg u)
        fun w ↦ by
          induction w using induction_on with
          | hp => exact isClosed_le (by fun_prop) (by fun_prop)
          | h z =>
            change ‖(preBilin u).fromCompletion (ofSmoothCompact z)‖ ≤ _
            rw [ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe,
              UniformSpace.Completion.norm_coe]
            have hnorm_pre : ‖preBilin‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
            have hle := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm_pre (norm_nonneg u))
              (norm_nonneg (PreSobolevHp0.toPre (p := p) z))
            exact (preBilin.le_opNorm₂ u (PreSobolevHp0.toPre z)).trans hle
  extCont.fromCompletion

@[simp]
theorem orderEnergyForm_ofSmoothCompact (r : ℕ) (hr : r ≤ p) (u v : SmoothCompactSupport I Ω) :
    orderEnergyForm (p := p) r hr (ofSmoothCompact u) (ofSmoothCompact v) =
      orderEnergyBilinForm I Ω r u v := by
  dsimp only [orderEnergyForm]
  rw [ofSmoothCompact_apply, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  change ((LinearMap.mkContinuous₂ _ _ _ (PreSobolevHp0.toPre u)).fromCompletion)
    (PreSobolevHp0.toPre (p := p) v : SobolevHp0 I Ω p) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl

theorem orderEnergyForm_comm (r : ℕ) (hr : r ≤ p) (w v : SobolevHp0 I Ω p) :
    orderEnergyForm r hr w v = orderEnergyForm r hr v w := by
  induction w using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    induction v using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h z => simp only [orderEnergyForm_ofSmoothCompact, orderEnergyBilinForm_comm]

theorem orderEnergyForm_self_nonneg (r : ℕ) (hr : r ≤ p) (w : SobolevHp0 I Ω p) :
    0 ≤ orderEnergyForm r hr w w := by
  induction w using induction_on with
  | hp => exact isClosed_le continuous_const (by fun_prop)
  | h u => rw [orderEnergyForm_ofSmoothCompact]; exact orderEnergyBilinForm_self_nonneg Ω r u

lemma orderEnergyForm_isNonnegOn (r : ℕ) (hr : r ≤ p) :
    (orderEnergyForm (I := I) (Ω := Ω) (p := p) r hr).toBilinForm.IsNonnegOn ⊤ :=
  fun w _ ↦ orderEnergyForm_self_nonneg r hr w

/-- Continuous `L²` mass bilinear form on `SobolevHp0 I Ω p`. -/
def massForm : SobolevHp0 I Ω p →L[ℝ] SobolevHp0 I Ω p →L[ℝ] ℝ :=
  orderEnergyForm 0 (Nat.zero_le p)

/-- Continuous poly-Laplacian Dirichlet bilinear form `E_p` on `SobolevHp0 I Ω p`. -/
def polyDirichletForm : SobolevHp0 I Ω p →L[ℝ] SobolevHp0 I Ω p →L[ℝ] ℝ :=
  orderEnergyForm p le_rfl

/-- Continuous first-order Dirichlet bilinear form `E_1` on `SobolevHp0 I Ω p` (`1 ≤ p`). -/
def dirichletForm (hp : 1 ≤ p) : SobolevHp0 I Ω p →L[ℝ] SobolevHp0 I Ω p →L[ℝ] ℝ :=
  orderEnergyForm 1 hp

@[simp]
theorem massForm_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    massForm (p := p) (ofSmoothCompact u) (ofSmoothCompact v) = massBilinForm I Ω u v := by
  rw [massForm, orderEnergyForm_ofSmoothCompact, orderEnergyBilinForm_zero_eq_mass]

@[simp]
theorem polyDirichletForm_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    polyDirichletForm (p := p) (ofSmoothCompact u) (ofSmoothCompact v) =
      orderEnergyBilinForm I Ω p u v :=
  orderEnergyForm_ofSmoothCompact p le_rfl u v

@[simp]
theorem dirichletForm_ofSmoothCompact (hp : 1 ≤ p) (u v : SmoothCompactSupport I Ω) :
    dirichletForm hp (ofSmoothCompact u) (ofSmoothCompact v) = dirichletBilinForm I Ω u v := by
  rw [dirichletForm, orderEnergyForm_ofSmoothCompact, orderEnergyBilinForm_one_eq_dirichlet]

lemma massForm_comm (w v : SobolevHp0 I Ω p) : massForm w v = massForm v w :=
  orderEnergyForm_comm 0 (Nat.zero_le p) w v

lemma polyDirichletForm_comm (w v : SobolevHp0 I Ω p) :
    polyDirichletForm w v = polyDirichletForm v w :=
  orderEnergyForm_comm p le_rfl w v

lemma massForm_self_nonneg (w : SobolevHp0 I Ω p) : 0 ≤ massForm w w :=
  orderEnergyForm_self_nonneg 0 (Nat.zero_le p) w

lemma polyDirichletForm_self_nonneg (w : SobolevHp0 I Ω p) : 0 ≤ polyDirichletForm w w :=
  orderEnergyForm_self_nonneg p le_rfl w

lemma massForm_isNonnegOn :
    (massForm (I := I) (Ω := Ω) (p := p)).toBilinForm.IsNonnegOn ⊤ :=
  orderEnergyForm_isNonnegOn 0 (Nat.zero_le p)

lemma polyDirichletForm_isNonnegOn :
    (polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm.IsNonnegOn ⊤ :=
  orderEnergyForm_isNonnegOn p le_rfl

lemma inner_eq_sum_orderEnergyForm (w v : SobolevHp0 I Ω p) :
    ⟪w, v⟫_ℝ = ∑ r : Fin (p + 1), orderEnergyForm r (Nat.le_of_lt_succ r.2) w v := by
  induction w using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    induction v using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h z =>
      rw [inner_ofSmoothCompact]
      simp only [orderEnergyForm_ofSmoothCompact]
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ orderEnergyBilinForm I Ω r u z)]

lemma norm_sq_eq_sum_orderEnergyForm (w : SobolevHp0 I Ω p) :
    ‖w‖ ^ 2 = ∑ r : Fin (p + 1), orderEnergyForm r (Nat.le_of_lt_succ r.2) w w := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_orderEnergyForm]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma memLp_smoothCompact (u : SmoothCompactSupport I Ω) :
    MemLp (u : M → ℝ) 2 (riemannianVolume I M) :=
  u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport

private def preToLpLinear : PreSobolevHp0 I Ω p →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M) where
  toFun u := (memLp_smoothCompact (PreSobolevHp0.ofPre u)).toLp (PreSobolevHp0.ofPre u : M → ℝ)
  map_add' u v := by
    have hu := memLp_smoothCompact (PreSobolevHp0.ofPre u)
    have hv := memLp_smoothCompact (PreSobolevHp0.ofPre v)
    have huv := memLp_smoothCompact (PreSobolevHp0.ofPre (u + v))
    apply Lp.ext
    filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _),
      hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, map_add, SmoothCompactSupport.coe_add, Pi.add_apply]
  map_smul' c u := by
    have hu := memLp_smoothCompact (PreSobolevHp0.ofPre u)
    have hcu := memLp_smoothCompact (PreSobolevHp0.ofPre (c • u))
    apply Lp.ext
    filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, map_smul, SmoothCompactSupport.coe_smul,
      Pi.smul_apply]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma inner_preToLp (u v : SmoothCompactSupport I Ω) :
    ⟪(preToLpLinear (p := p) (PreSobolevHp0.toPre u)),
        preToLpLinear (p := p) (PreSobolevHp0.toPre v)⟫_ℝ = massBilinForm I Ω u v := by
  have hu := memLp_smoothCompact u; have hv := memLp_smoothCompact v
  change ⟪hu.toLp _, hv.toLp _⟫_ℝ = _
  rw [L2.inner_toLp, massBilinForm_apply]; refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hux; simp [hux, mul_comm]

private def preToLp : PreSobolevHp0 I Ω p →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  LinearMap.mkContinuous preToLpLinear 1 fun u ↦ by
    obtain ⟨u, rfl⟩ := PreSobolevHp0.toPre.surjective u
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_preToLp, PreSobolevHp0.inner_toPre,
      ← orderEnergyBilinForm_zero_eq_mass]
    exact Finset.single_le_sum (fun r _ ↦ orderEnergyBilinForm_self_nonneg Ω r u)
      (Finset.mem_range.mpr (Nat.zero_lt_succ p))

/-- Continuous value map `SobolevHp0 I Ω p →L[ℝ] L²(M, dV)`. -/
def toLp : SobolevHp0 I Ω p →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  (preToLp (I := I) (Ω := Ω) (p := p)).fromCompletion

lemma toLp_ofSmoothCompact_ae_eq (u : SmoothCompactSupport I Ω) :
    toLp (p := p) (ofSmoothCompact u) =ᵐ[riemannianVolume I M] (u : M → ℝ) := by
  rw [toLp, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  exact (memLp_smoothCompact u).coeFn_toLp

@[simp]
theorem inner_toLp_ofSmoothCompact (u v : SmoothCompactSupport I Ω) :
    ⟪toLp (p := p) (ofSmoothCompact u), toLp (p := p) (ofSmoothCompact v)⟫_ℝ =
      massBilinForm I Ω u v := by
  rw [toLp, ofSmoothCompact_apply, ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.fromCompletion_apply_coe]
  exact inner_preToLp u v

theorem massForm_eq_inner_toLp (w v : SobolevHp0 I Ω p) :
    massForm w v = ⟪toLp w, toLp v⟫_ℝ := by
  induction w using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    induction v using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h z => rw [massForm_ofSmoothCompact, inner_toLp_ofSmoothCompact]

private def preToH10 (hp : 1 ≤ p) : PreSobolevHp0 I Ω p →L[ℝ] SobolevH10 I Ω :=
  LinearMap.mkContinuous (SobolevH10.ofSmoothCompact ∘ₗ PreSobolevHp0.ofPre.toLinearMap) 1
    fun u ↦ by
      obtain ⟨u, rfl⟩ := PreSobolevHp0.toPre.surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        PreSobolevHp0.ofPre_toPre, SobolevH10.inner_ofSmoothCompact, PreSobolevHp0.inner_toPre]
      rw [← orderEnergyBilinForm_zero_eq_mass, ← orderEnergyBilinForm_one_eq_dirichlet]
      have hsub : Finset.range 2 ⊆ Finset.range (p + 1) :=
        Finset.range_mono (by omega : 2 ≤ p + 1)
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦
        orderEnergyBilinForm_self_nonneg Ω r u
      simpa [Finset.sum_range_succ] using hsum

/-- Continuous canonical map `SobolevHp0 I Ω p →L[ℝ] SobolevH10 I Ω` (`1 ≤ p`). -/
def toH10 (hp : 1 ≤ p) : SobolevHp0 I Ω p →L[ℝ] SobolevH10 I Ω :=
  (preToH10 (I := I) (Ω := Ω) hp).fromCompletion

@[simp]
theorem toH10_ofSmoothCompact (hp : 1 ≤ p) (u : SmoothCompactSupport I Ω) :
    toH10 hp (ofSmoothCompact u) = SobolevH10.ofSmoothCompact u := by
  rw [toH10, ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]; rfl

theorem toLp_eq_H10_toLp (hp : 1 ≤ p) (w : SobolevHp0 I Ω p) :
    toLp w = SobolevH10.toLp (toH10 hp w) := by
  induction w using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    rw [toH10_ofSmoothCompact]
    apply Lp.ext
    exact (toLp_ofSmoothCompact_ae_eq u).trans (SobolevH10.toLp_ofSmoothCompact_ae_eq u).symm

theorem dirichletForm_eq_H10 (hp : 1 ≤ p) (w v : SobolevHp0 I Ω p) :
    dirichletForm hp w v = SobolevH10.dirichletForm (toH10 hp w) (toH10 hp v) := by
  induction w using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    induction v using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h z =>
      rw [dirichletForm_ofSmoothCompact, toH10_ofSmoothCompact, toH10_ofSmoothCompact,
        SobolevH10.dirichletForm_ofSmoothCompact]

lemma ofSmoothCompact_injective :
    Function.Injective (ofSmoothCompact (I := I) (Ω := Ω) (p := p)) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have h0 : massBilinForm I Ω u u = 0 := by rw [← massForm_ofSmoothCompact (p := p), hu]; simp
  by_contra hune; exact (massBilinForm_isPosDefOn Ω u trivial hune).ne' h0

/-- Every element of `SobolevHp0 I Ω p` vanishes almost everywhere outside `Ω`. -/
theorem toLp_ae_eq_zero_compl (w : SobolevHp0 I Ω p) :
    toLp w =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)ᶜ] 0 := by
  have hle_m :
      (riemannianVolume I M).restrict (Ω : Set M)ᶜ ≤ (1 : ENNReal) • riemannianVolume I M := by
    simpa only [one_smul] using Measure.restrict_le_self
  let R : Lp ℝ 2 (riemannianVolume I M) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)ᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_m
  have hR : ∀ f, R f =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)ᶜ] f := fun f ↦
    Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_m f
  have h0 : R (toLp w) = 0 := by
    induction w using induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_const
    | h u =>
      apply Lp.ext
      filter_upwards [hR _,
        (toLp_ofSmoothCompact_ae_eq (p := p) u).filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem Ω.isOpen.measurableSet.compl,
        Lp.coeFn_zero ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)ᶜ)] with x h1 h2 hx h3
      rw [h1, h2, u.eq_zero_of_notMem hx, h3]; rfl
  filter_upwards [hR (toLp w), Lp.ext_iff.mp h0,
    Lp.coeFn_zero ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)ᶜ)] with x h1 h2 h3
  rw [← h1, h2, h3]

end SobolevHp0

end SobolevHp0Section

section SobolevHp0Green

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {Ω : Opens M} {p : ℕ}

namespace SobolevHp0

private lemma exists_inner_ofSmoothCompact_right (φ : SmoothCompactSupport I Ω) :
    ∃ ψLp : Lp ℝ 2 (riemannianVolume I M), ∀ w : SobolevHp0 I Ω p,
      ⟪w, ofSmoothCompact φ⟫_ℝ = ⟪toLp w, ψLp⟫_ℝ := by
  let ψ : M → ℝ := fun x ↦
    ∑ r ∈ Finset.range (p + 1), iteratedNegLaplaceBeltrami I r (φ : M → ℝ) x
  have hψ_cont : Continuous ψ :=
    continuous_finsetSum _ fun r _ ↦
      (contMDiff_iteratedNegLaplaceBeltrami φ.contMDiff r).continuous
  have hψ_supp : HasCompactSupport ψ := by
    have h := HasCompactSupport.finset_sum (s := Finset.range (p + 1)) fun r _ ↦
      hasCompactSupport_iteratedNegLaplaceBeltrami (I := I) φ.hasCompactSupport r
    convert h using 1; ext x; dsimp only [ψ]; simp only [Finset.sum_apply]
  have hψ_lp : MemLp ψ 2 (riemannianVolume I M) := hψ_cont.memLp_of_hasCompactSupport hψ_supp
  refine ⟨hψ_lp.toLp ψ, fun w ↦ ?_⟩
  induction w using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    rw [inner_ofSmoothCompact, L2.inner_toLp]
    have hint : ∀ r ∈ Finset.range (p + 1),
        Integrable (fun x ↦ u x * iteratedNegLaplaceBeltrami I r (φ : M → ℝ) x)
          (riemannianVolume I M) := fun r _ ↦
      (u.continuous.mul (contMDiff_iteratedNegLaplaceBeltrami φ.contMDiff r).continuous
        ).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
    have hsum_eq : ∑ r ∈ Finset.range (p + 1), orderEnergyBilinForm I Ω r u φ =
        ∑ r ∈ Finset.range (p + 1),
          ∫ x, u x * iteratedNegLaplaceBeltrami I r (φ : M → ℝ) x ∂riemannianVolume I M :=
      Finset.sum_congr rfl fun r _ ↦
        orderEnergyBilinForm_eq_integral_mul_iteratedNegLaplace r u φ
    rw [hsum_eq, ← integral_finsetSum _ hint]
    refine integral_congr_ae ?_
    filter_upwards [toLp_ofSmoothCompact_ae_eq (p := p) u] with x hu
    simp only [RCLike.inner_apply, conj_trivial, hu, ψ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Injectivity of `SobolevHp0.toLp`**. -/
theorem toLp_injective : Function.Injective (toLp (I := I) (Ω := Ω) (p := p)) := by
  refine (injective_iff_map_eq_zero toLp).2 fun w hw ↦ ?_
  refine denseRange_ofSmoothCompact.eq_zero_of_inner_left ℝ fun φ ↦ ?_
  obtain ⟨ψLp, hψ⟩ := exists_inner_ofSmoothCompact_right φ
  rw [hψ w, hw, inner_zero_left]

/-- **Injectivity of `SobolevHp0.toH10`** (`1 ≤ p`). -/
theorem toH10_injective (hp : 1 ≤ p) :
    Function.Injective (toH10 (I := I) (Ω := Ω) hp) := fun _ _ h ↦
  toLp_injective (by rw [toLp_eq_H10_toLp hp, toLp_eq_H10_toLp hp, h])

/-- `SobolevHp0.massForm` is strictly positive definite on `H^p_0(Ω)`. -/
theorem isPosDefOn_massForm :
    (massForm (I := I) (Ω := Ω) (p := p)).toBilinForm.IsPosDefOn ⊤ := fun w _ hwne ↦ by
  change 0 < massForm w w
  rw [massForm_eq_inner_toLp]
  exact real_inner_self_pos.mpr fun h0 ↦ hwne (toLp_injective (by simpa using h0))

/-- **Unconditional coercivity of `polyDirichletForm + massForm`** on `SobolevHp0 I Ω p`,
with coercivity constant `((p : ℝ) + 1)⁻¹`. -/
theorem isCoercive_polyDirichletForm_add_massForm :
    IsCoercive
      (polyDirichletForm (I := I) (Ω := Ω) (p := p) + massForm (I := I) (Ω := Ω) (p := p)) := by
  refine ⟨((p : ℝ) + 1)⁻¹, by positivity, fun w ↦ ?_⟩
  have hbound : ‖w‖ ^ 2 ≤ ((p : ℝ) + 1) * (polyDirichletForm w w + massForm w w) := by
    induction w using induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | h u =>
      rw [norm_ofSmoothCompact_sq, polyDirichletForm_ofSmoothCompact, massForm_ofSmoothCompact,
        ← orderEnergyBilinForm_zero_eq_mass]
      calc ∑ r ∈ Finset.range (p + 1), orderEnergyBilinForm I Ω r u u
          ≤ ∑ _r ∈ Finset.range (p + 1),
              (orderEnergyBilinForm I Ω p u u + orderEnergyBilinForm I Ω 0 u u) :=
            Finset.sum_le_sum fun r hr ↦ by
              rw [add_comm]
              exact orderEnergyBilinForm_le_zero_add (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) u
        _ = ((p : ℝ) + 1) * (orderEnergyBilinForm I Ω p u u + orderEnergyBilinForm I Ω 0 u u) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hinv := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ ((p : ℝ) + 1)⁻¹)
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hinv
  simpa only [sq, add_apply, mul_assoc] using hinv

/-- **Chen–Qian interpolation inequality** on `SobolevHp0 I Ω p`:
`E_r(w, w)^p ≤ M(w, w)^{p - r} E_p(w, w)^r` for `r ≤ p`. -/
theorem orderEnergyForm_pow_le {r : ℕ} (hr : r ≤ p) (w : SobolevHp0 I Ω p) :
    orderEnergyForm r hr w w ^ p ≤ massForm w w ^ (p - r) * polyDirichletForm w w ^ r := by
  induction w using induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | h u =>
    simpa only [orderEnergyForm_ofSmoothCompact, massForm_ofSmoothCompact,
      polyDirichletForm_ofSmoothCompact, ← orderEnergyBilinForm_zero_eq_mass] using
      orderEnergyBilinForm_pow_le hr u

/-- Real-exponent Chen–Qian energy bound on `SobolevHp0 I Ω p`: for `1 ≤ p` and `r ≤ p`,
`E_r(w, w) ≤ M(w, w)^{((p - r : ℕ) : ℝ) / p} E_p(w, w)^{r / p}`. -/
theorem orderEnergyForm_le_rpow (hp : 1 ≤ p) {r : ℕ} (hr : r ≤ p) (w : SobolevHp0 I Ω p) :
    orderEnergyForm r hr w w ≤
      massForm w w ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) *
        polyDirichletForm w w ^ ((r : ℝ) / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hM : 0 ≤ massForm w w := massForm_self_nonneg w
  have hEp : 0 ≤ polyDirichletForm w w := polyDirichletForm_self_nonneg w
  have hEr : 0 ≤ orderEnergyForm r hr w w := orderEnergyForm_self_nonneg r hr w
  have hrhs_eq :
      (massForm w w ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) *
          polyDirichletForm w w ^ ((r : ℝ) / (p : ℝ))) ^ p =
        massForm w w ^ (p - r) * polyDirichletForm w w ^ r := by
    rw [mul_pow, ← Real.rpow_natCast (massForm w w ^ _),
      ← Real.rpow_natCast (polyDirichletForm w w ^ _), ← Real.rpow_mul hM, ← Real.rpow_mul hEp]
    have h1 : (((p - r : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) = ((p - r : ℕ) : ℝ) := by
      field_simp [hp0.ne']
    have h2 : ((r : ℝ) / (p : ℝ)) * (p : ℝ) = (r : ℝ) := by field_simp [hp0.ne']
    rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  have hpow : orderEnergyForm r hr w w ^ p ≤
      (massForm w w ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) *
        polyDirichletForm w w ^ ((r : ℝ) / (p : ℝ))) ^ p :=
    (orderEnergyForm_pow_le hr w).trans_eq hrhs_eq.symm
  exact (pow_le_pow_iff_left₀ hEr (by positivity) (by omega : p ≠ 0)).mp hpow

/-- Normalized gradient energy bound on `SobolevHp0 I Ω p` (`1 ≤ p`): if `M(w, w) = 1`, then
`D(w, w) ≤ E_p(w, w)^{1 / p}`. -/
theorem dirichletForm_le_rpow_of_massForm_eq_one (hp : 1 ≤ p) {w : SobolevHp0 I Ω p}
    (hm : massForm w w = 1) :
    dirichletForm hp w w ≤ polyDirichletForm w w ^ (1 / (p : ℝ)) := by
  have h := orderEnergyForm_le_rpow hp hp w
  rw [hm, Real.one_rpow, one_mul, Nat.cast_one] at h
  exact h

end SobolevHp0

end SobolevHp0Green

/-! ### Section 4: Variational Poly-Laplacian Eigenvalues, Smooth Density, and Invariance -/

section PolyDirichletEigenvalues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `k`-th (0-indexed) variational Dirichlet eigenvalue of the poly-Laplacian `(-Δ)^p` on
`Ω ⊆ M` in `H^p_0(Ω)`. -/
def polyDirichletEigenvalue (Ω : Opens M) (p k : ℕ) : ℝ :=
  (SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm.courantFischer
    (SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)).toBilinForm ⊤ k

lemma polyDirichletEigenvalue_def (Ω : Opens M) (p k : ℕ) :
    polyDirichletEigenvalue I Ω p k =
      (SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm.courantFischer
        (SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)).toBilinForm ⊤ k := (rfl)

end PolyDirichletEigenvalues

section PolyDirichletEigenvalueProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

lemma polyDirichletEigenvalue_nonneg (Ω : Opens M) (p k : ℕ) :
    0 ≤ polyDirichletEigenvalue I Ω p k := by
  rw [polyDirichletEigenvalue_def]
  exact LinearMap.BilinForm.courantFischer_nonneg SobolevHp0.polyDirichletForm_isNonnegOn
    SobolevHp0.isPosDefOn_massForm k

lemma polyDirichletEigenvalue_le_succ {Ω : Opens M} {p k : ℕ}
    (hne : ((SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm.courantFischerSet
      (SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)).toBilinForm ⊤ (k + 1)).Nonempty) :
    polyDirichletEigenvalue I Ω p k ≤ polyDirichletEigenvalue I Ω p (k + 1) := by
  rw [polyDirichletEigenvalue_def, polyDirichletEigenvalue_def]
  exact LinearMap.BilinForm.courantFischer_le_succ hne
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      SobolevHp0.polyDirichletForm_isNonnegOn SobolevHp0.isPosDefOn_massForm k)
    fun W' _ _ _ ↦ LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite
      (SobolevHp0.isPosDefOn_massForm.mono le_top)

omit [I.Boundaryless] [T2Space M] in
private lemma courantFischerSet_hp0_nonempty_of_le {Ω : Opens M} {p j k : ℕ} (hjk : j ≤ k)
    (hne : ((SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm.courantFischerSet
      (SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)).toBilinForm ⊤ k).Nonempty) :
    ((SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm.courantFischerSet
      (SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)).toBilinForm ⊤ j).Nonempty := by
  obtain ⟨_, W', ⟨hW'V, hFin', hDim'⟩, rfl⟩ := hne
  obtain ⟨W, hWW', hFin, hDim⟩ :=
    @LinearMap.BilinForm.exists_submodule_le_finrank_eq _ _ _ W' hFin' (j + 1) (by omega)
  exact ⟨_, W, ⟨hWW'.trans hW'V, hFin, hDim⟩, rfl⟩

theorem polyDirichletEigenvalue_mono {Ω : Opens M} {p j k : ℕ} (hjk : j ≤ k)
    (hne : ((SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm.courantFischerSet
      (SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)).toBilinForm ⊤ k).Nonempty) :
    polyDirichletEigenvalue I Ω p j ≤ polyDirichletEigenvalue I Ω p k := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · have hne_k := courantFischerSet_hp0_nonempty_of_le (by omega : k ≤ k + 1) hne
      exact (ih (by omega) hne_k).trans (polyDirichletEigenvalue_le_succ hne)

private lemma dense_range_submodule_hp0 {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup X] [Module ℝ X] {f : X →ₗ[ℝ] Y} (hdense : DenseRange f) :
    ∀ x ∈ (⊤ : Submodule ℝ Y), ∀ ε > 0, ∃ y ∈ LinearMap.range f, ‖x - y‖ < ε := fun x _ ε hε ↦ by
  obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hdense x ε hε
  rw [dist_eq_norm] at hz; exact ⟨f z, ⟨z, rfl⟩, hz⟩

/-- **Smooth density reduction** for poly-Laplacian Dirichlet eigenvalues on `H^p_0(Ω)`. -/
theorem polyDirichletEigenvalue_eq_smooth {Ω : Opens M} {p k : ℕ}
    (hne : ((orderEnergyBilinForm I Ω p).courantFischerSet (massBilinForm I Ω) ⊤ k).Nonempty) :
    polyDirichletEigenvalue I Ω p k =
      (orderEnergyBilinForm I Ω p).courantFischer (massBilinForm I Ω) ⊤ k := by
  have hcomp_p : (SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm.comp
      SobolevHp0.ofSmoothCompact SobolevHp0.ofSmoothCompact = orderEnergyBilinForm I Ω p := by
    ext u v; exact SobolevHp0.polyDirichletForm_ofSmoothCompact u v
  have hcomp_m : (SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)).toBilinForm.comp
      SobolevHp0.ofSmoothCompact SobolevHp0.ofSmoothCompact = massBilinForm I Ω := by
    ext u v; exact SobolevHp0.massForm_ofSmoothCompact u v
  have hne_Hp0 := courantFischerSet_nonempty_of_smooth SobolevHp0.ofSmoothCompact_injective
    (a := (SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm)
    (b := (SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)).toBilinForm) (by rwa [hcomp_p, hcomp_m])
  rw [polyDirichletEigenvalue_def,
    LinearMap.BilinForm.courantFischer_eq_of_dense_submodule
      SobolevHp0.polyDirichletForm SobolevHp0.massForm le_top
      (dense_range_submodule_hp0 SobolevHp0.denseRange_ofSmoothCompact)
      SobolevHp0.isPosDefOn_massForm SobolevHp0.polyDirichletForm_isNonnegOn hne_Hp0,
    ← Submodule.map_top, ← LinearMap.BilinForm.courantFischer_comp_of_injective _ _
      SobolevHp0.ofSmoothCompact_injective ⊤ k, hcomp_p, hcomp_m]

/-- **Domain monotonicity** for poly-Laplacian Dirichlet eigenvalues:
`Ω₁ ≤ Ω₂ → λ_k(Ω₂) ≤ λ_k(Ω₁)`. -/
theorem polyDirichletEigenvalue_le_of_le {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) {p k : ℕ}
    (hne₁ : ((orderEnergyBilinForm I Ω₁ p).courantFischerSet (massBilinForm I Ω₁) ⊤ k).Nonempty) :
    polyDirichletEigenvalue I Ω₂ p k ≤ polyDirichletEigenvalue I Ω₁ p k := by
  let ι := SmoothCompactSupport.inclusion (I := I) h
  have hcomp_p : (orderEnergyBilinForm I Ω₂ p).comp ι ι = orderEnergyBilinForm I Ω₁ p := by
    rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
    · ext u v
      simp only [LinearMap.BilinForm.comp_apply, orderEnergyBilinForm_even, ι,
        SmoothCompactSupport.inclusion_coe]
    · ext u v
      simp only [LinearMap.BilinForm.comp_apply, orderEnergyBilinForm_odd, ι,
        SmoothCompactSupport.inclusion_coe]
  have hcomp_m : (massBilinForm I Ω₂).comp ι ι = massBilinForm I Ω₁ := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, massBilinForm_apply, ι,
      SmoothCompactSupport.inclusion_apply]
  have hne₂ := courantFischerSet_nonempty_of_smooth
    (a := orderEnergyBilinForm I Ω₂ p) (b := massBilinForm I Ω₂)
    (SmoothCompactSupport.inclusion_injective (I := I) h) (by rwa [hcomp_p, hcomp_m])
  rw [polyDirichletEigenvalue_eq_smooth hne₁, polyDirichletEigenvalue_eq_smooth hne₂,
    ← hcomp_p, ← hcomp_m,
    LinearMap.BilinForm.courantFischer_comp_of_injective _ _
      (SmoothCompactSupport.inclusion_injective (I := I) h) ⊤ k]
  obtain ⟨_, W, ⟨_, hFin, hDim⟩, rfl⟩ := hne₁
  let eW : W ≃ₗ[ℝ] W.map ι :=
    Submodule.equivMapOfInjective ι (SmoothCompactSupport.inclusion_injective (I := I) h) W
  exact LinearMap.BilinForm.courantFischer_le_of_le le_top
    ⟨_, W.map ι, ⟨Submodule.map_mono le_top, Module.Finite.equiv eW,
      by rw [← eW.finrank_eq, hDim]⟩, rfl⟩
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      (orderEnergyBilinForm_isNonnegOn Ω₂ p) (massBilinForm_isPosDefOn Ω₂) k)

/-- **Riemannian isometry invariance** of poly-Laplacian Dirichlet eigenvalues. -/
theorem polyDirichletEigenvalue_eq_of_isometry
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
    [IsManifold J ∞ N] [J.Boundaryless] [SigmaCompactSpace N]
    [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ E (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) {Ω₁ : Opens M} {Ω₂ : Opens N}
    (hΩ : Φ '' (Ω₁ : Set M) = (Ω₂ : Set N)) {p k : ℕ}
    (hne₂ : ((orderEnergyBilinForm J Ω₂ p).courantFischerSet (massBilinForm J Ω₂) ⊤ k).Nonempty) :
    polyDirichletEigenvalue I Ω₁ p k = polyDirichletEigenvalue J Ω₂ p k := by
  let e := smoothCompactSupportIsometryEquiv Φ hΩ
  have hmp := Φ.measurePreserving_riemannianVolume
  have hemb := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
  have hmass : (massBilinForm I Ω₁).comp e.toLinearMap e.toLinearMap = massBilinForm J Ω₂ := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, massBilinForm_apply]
    have hpt : ∀ x : M, e u x * e v x = u (Φ x) * v (Φ x) := fun x ↦ by
      have hu : e u x = u (Φ x) := congrFun (smoothCompactSupportIsometryEquiv_coe Φ hΩ u) x
      have hv : e v x = v (Φ x) := congrFun (smoothCompactSupportIsometryEquiv_coe Φ hΩ v) x
      rw [hu, hv]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    exact hmp.integral_comp hemb (fun y ↦ u y * v y)
  have hpoly : (orderEnergyBilinForm I Ω₁ p).comp e.toLinearMap e.toLinearMap =
      orderEnergyBilinForm J Ω₂ p := by
    rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
    · ext u v
      simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
        orderEnergyBilinForm_even]
      have hpt : ∀ x : M,
          iteratedLaplaceBeltrami I m (e u : M → ℝ) x *
              iteratedLaplaceBeltrami I m (e v : M → ℝ) x =
            iteratedLaplaceBeltrami J m (u : N → ℝ) (Φ x) *
              iteratedLaplaceBeltrami J m (v : N → ℝ) (Φ x) := fun x ↦ by
        have heu : (e u : M → ℝ) = (u : N → ℝ) ∘ Φ :=
          smoothCompactSupportIsometryEquiv_coe Φ hΩ u
        have hev : (e v : M → ℝ) = (v : N → ℝ) ∘ Φ :=
          smoothCompactSupportIsometryEquiv_coe Φ hΩ v
        rw [heu, hev, iteratedLaplaceBeltrami_comp_isometry Φ u.contMDiff m x,
          iteratedLaplaceBeltrami_comp_isometry Φ v.contMDiff m x]
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
      exact hmp.integral_comp hemb (fun y ↦
        iteratedLaplaceBeltrami J m (u : N → ℝ) y * iteratedLaplaceBeltrami J m (v : N → ℝ) y)
    · ext u v
      simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
        orderEnergyBilinForm_odd]
      have hpt : ∀ x : M,
          ⟪mgradient I (iteratedLaplaceBeltrami I m (e u : M → ℝ)) x,
              mgradient I (iteratedLaplaceBeltrami I m (e v : M → ℝ)) x⟫_ℝ =
            ⟪mgradient J (iteratedLaplaceBeltrami J m (u : N → ℝ)) (Φ x),
              mgradient J (iteratedLaplaceBeltrami J m (v : N → ℝ)) (Φ x)⟫_ℝ := fun x ↦ by
        have heu : (e u : M → ℝ) = (u : N → ℝ) ∘ Φ :=
          smoothCompactSupportIsometryEquiv_coe Φ hΩ u
        have hev : (e v : M → ℝ) = (v : N → ℝ) ∘ Φ :=
          smoothCompactSupportIsometryEquiv_coe Φ hΩ v
        have hcomp_u : iteratedLaplaceBeltrami I m (e u : M → ℝ) =
            iteratedLaplaceBeltrami J m (u : N → ℝ) ∘ Φ :=
          funext fun z ↦ heu ▸ iteratedLaplaceBeltrami_comp_isometry Φ u.contMDiff m z
        have hcomp_v : iteratedLaplaceBeltrami I m (e v : M → ℝ) =
            iteratedLaplaceBeltrami J m (v : N → ℝ) ∘ Φ :=
          funext fun z ↦ hev ▸ iteratedLaplaceBeltrami_comp_isometry Φ v.contMDiff m z
        rw [hcomp_u, hcomp_v, ← Φ.inner_mfderiv x,
          Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp
            (((contMDiff_iteratedLaplaceBeltrami u.contMDiff m).of_le (by simp) |>.mdifferentiable
              one_ne_zero) (Φ x)),
          Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp
            (((contMDiff_iteratedLaplaceBeltrami v.contMDiff m).of_le (by simp) |>.mdifferentiable
              one_ne_zero) (Φ x))]
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
      exact hmp.integral_comp hemb (fun y ↦
        ⟪mgradient J (iteratedLaplaceBeltrami J m (u : N → ℝ)) y,
          mgradient J (iteratedLaplaceBeltrami J m (v : N → ℝ)) y⟫_ℝ)
  have hne₁ := courantFischerSet_nonempty_of_smooth
    (a := orderEnergyBilinForm I Ω₁ p) (b := massBilinForm I Ω₁) e.injective
    (by rwa [hpoly, hmass])
  have htop : (⊤ : Submodule ℝ (SmoothCompactSupport J Ω₂)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]; exact e.surjective
  rw [polyDirichletEigenvalue_eq_smooth hne₁, polyDirichletEigenvalue_eq_smooth hne₂,
    ← htop, ← LinearMap.BilinForm.courantFischer_comp_linearEquiv _ _ e, hpoly, hmass]

end PolyDirichletEigenvalueProperties

end Manifold

end
