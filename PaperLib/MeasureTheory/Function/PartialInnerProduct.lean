/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Partial Inner Products on Product $L^2$ Spaces

Defines the rank-one tensor embedding `tensorProdLp` and the canonical partial inner product
operators `partialInnerLeft` and `partialInnerRight` on the product Hilbert space
$L^2(\mu_1 \otimes \mu_2)$, together with their continuous bilinear forms, adjoint Fubini
identities, action on rank-one tensors, and uniqueness characterizations.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `MeasureTheory.L2.tensorProdLp`: rank-one tensor product
  $f \otimes g \in L^2(\mu_1 \otimes \mu_2)$ for $f \in L^2(\mu_1)$ and $g \in L^2(\mu_2)$.
* `MeasureTheory.L2.partialInnerLeft`: left partial inner product
  $K_1(h, f)(y) = \int f(x)\,h(x, y)\,d\mu_1(x)$ in $L^2(\mu_2)$.
* `MeasureTheory.L2.partialInnerRight`: right partial inner product
  $K_2(h, u)(x) = \int u(y)\,h(x, y)\,d\mu_2(y)$ in $L^2(\mu_1)$.
* `MeasureTheory.L2.partialInnerLeftBilin`, `MeasureTheory.L2.partialInnerRightBilin`:
  continuous bilinear operators realizing $K_1$ and $K_2$.

## Main results

* `MeasureTheory.L2.inner_tensorProdLp`: factorization of inner products of rank-one tensors.
* `MeasureTheory.L2.norm_partialInnerLeft_le`, `MeasureTheory.L2.norm_partialInnerRight_le`:
  pointwise norm bounds $\|K_1(h, f)\| \le \|h\|\,\|f\|$ and $\|K_2(h, u)\| \le \|h\|\,\|u\|$.
* `MeasureTheory.L2.norm_partialInnerLeftBilin_le`,
  `MeasureTheory.L2.norm_partialInnerRightBilin_le`:
  operator-norm bounds $\|K_1\| \le 1$ and $\|K_2\| \le 1$.
* `MeasureTheory.L2.inner_partialInnerLeft_eq_inner_tensorProdLp`,
  `MeasureTheory.L2.inner_partialInnerRight_eq_inner_tensorProdLp`,
  `MeasureTheory.L2.inner_partialInnerLeft_eq_inner_partialInnerRight`:
  adjoint Fubini identities relating $K_1$, $K_2$, and rank-one tensors.
* `MeasureTheory.L2.partialInnerLeft_tensorProdLp`,
  `MeasureTheory.L2.partialInnerRight_tensorProdLp`: evaluation of $K_1$ and $K_2$ on rank-one
  tensors.
* `MeasureTheory.L2.partialInnerLeft_unique`, `MeasureTheory.L2.partialInnerRight_unique`:
  uniqueness characterizations of $K_1$ and $K_2$ via their adjoint identities.

## References

* T. Masak, S. Sarkar, and V. M. Panaretos, *Separable expansions for covariance estimation via
  the partial inner product*, Biometrika **110** (2022), no. 1, 225–247,
  doi:10.1093/biomet/asac035.
* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer-Verlag, New York, 1990,
  ISBN 0-387-97245-5.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987,
  ISBN 0-07-100276-6.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

L2 space, product measure, tensor product, partial inner product, Fubini
-/

public section

namespace MeasureTheory.L2

open MeasureTheory

section RankOneTensor

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}

private lemma memLp_prod_mul (f : Ω₁ →₂[μ₁] ℝ) (g : Ω₂ →₂[μ₂] ℝ) :
    MemLp (fun z : Ω₁ × Ω₂ ↦ f z.1 * g z.2) 2 (μ₁.prod μ₂) := by
  have hmeas : AEStronglyMeasurable (fun z : Ω₁ × Ω₂ ↦ f z.1 * g z.2) (μ₁.prod μ₂) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable g).comp_snd
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun z : Ω₁ × Ω₂ ↦ (f z.1 * g z.2) ^ 2) = fun z ↦ f z.1 ^ 2 * g z.2 ^ 2 := by
    ext z; ring
  rw [hsq]
  exact (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq

/-- Rank-one tensor product $f \otimes g \in L^2(\mu_1 \otimes \mu_2)$ given almost everywhere by
$(x, y) \mapsto f(x)\,g(y)$. -/
noncomputable def tensorProdLp (f : Ω₁ →₂[μ₁] ℝ) (g : Ω₂ →₂[μ₂] ℝ) :
    (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ :=
  (memLp_prod_mul f g).toLp (fun z : Ω₁ × Ω₂ ↦ f z.1 * g z.2)

/-- Almost-everywhere pointwise representation of `tensorProdLp`. -/
lemma tensorProdLp_ae_eq (f : Ω₁ →₂[μ₁] ℝ) (g : Ω₂ →₂[μ₂] ℝ) :
    (tensorProdLp f g : (Ω₁ × Ω₂) → ℝ) =ᵐ[μ₁.prod μ₂] fun z ↦ f z.1 * g z.2 :=
  MemLp.coeFn_toLp (memLp_prod_mul f g)

/-- Inner product of two rank-one tensors in $L^2(\mu_1 \otimes \mu_2)$ factors as the product of
marginal $L^2$ inner products. -/
theorem inner_tensorProdLp [SFinite μ₁] [SFinite μ₂] (f₁ f₂ : Ω₁ →₂[μ₁] ℝ) (g₁ g₂ : Ω₂ →₂[μ₂] ℝ) :
    inner ℝ (tensorProdLp f₁ g₁) (tensorProdLp f₂ g₂) =
      inner ℝ f₁ f₂ * inner ℝ g₁ g₂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have hae : (fun z : Ω₁ × Ω₂ ↦ inner ℝ ((tensorProdLp f₁ g₁) z) ((tensorProdLp f₂ g₂) z)) =ᵐ[
      μ₁.prod μ₂] fun z ↦ (f₁ z.1 * f₂ z.1) * (g₁ z.2 * g₂ z.2) := by
    filter_upwards [tensorProdLp_ae_eq f₁ g₁, tensorProdLp_ae_eq f₂ g₂] with z hz₁ hz₂
    simp only [RCLike.inner_apply, conj_trivial, hz₁, hz₂]
    ring
  rw [integral_congr_ae hae,
    integral_prod_mul (fun x ↦ f₁ x * f₂ x) (fun y ↦ g₁ y * g₂ y)]
  simp [RCLike.inner_apply, mul_comm]

/-- Left additivity of `tensorProdLp`. -/
theorem tensorProdLp_add_left (f₁ f₂ : Ω₁ →₂[μ₁] ℝ) (g : Ω₂ →₂[μ₂] ℝ) :
    tensorProdLp (f₁ + f₂) g = tensorProdLp f₁ g + tensorProdLp f₂ g := by
  refine Lp.ext ?_
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae (Lp.coeFn_add f₁ f₂)
  filter_upwards [tensorProdLp_ae_eq (f₁ + f₂) g, tensorProdLp_ae_eq f₁ g,
    tensorProdLp_ae_eq f₂ g, Lp.coeFn_add (tensorProdLp f₁ g) (tensorProdLp f₂ g),
    hfst] with z hz h₁ h₂ hsum hfsum
  simp only [Pi.add_apply] at hsum hfsum
  rw [hz, hsum, h₁, h₂, hfsum, add_mul]

/-- Right additivity of `tensorProdLp`. -/
theorem tensorProdLp_add_right (f : Ω₁ →₂[μ₁] ℝ) (g₁ g₂ : Ω₂ →₂[μ₂] ℝ) :
    tensorProdLp f (g₁ + g₂) = tensorProdLp f g₁ + tensorProdLp f g₂ := by
  refine Lp.ext ?_
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae (Lp.coeFn_add g₁ g₂)
  filter_upwards [tensorProdLp_ae_eq f (g₁ + g₂), tensorProdLp_ae_eq f g₁,
    tensorProdLp_ae_eq f g₂, Lp.coeFn_add (tensorProdLp f g₁) (tensorProdLp f g₂),
    hsnd] with z hz h₁ h₂ hsum hgsum
  simp only [Pi.add_apply] at hsum hgsum
  rw [hz, hsum, h₁, h₂, hgsum, mul_add]

/-- Left scalar multiplication of `tensorProdLp`. -/
theorem tensorProdLp_smul_left (c : ℝ) (f : Ω₁ →₂[μ₁] ℝ) (g : Ω₂ →₂[μ₂] ℝ) :
    tensorProdLp (c • f) g = c • tensorProdLp f g := by
  refine Lp.ext ?_
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae (Lp.coeFn_smul c f)
  filter_upwards [tensorProdLp_ae_eq (c • f) g, tensorProdLp_ae_eq f g,
    Lp.coeFn_smul c (tensorProdLp f g), hfst] with z hz h₁ hsmul hfsmul
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul hfsmul
  rw [hz, hsmul, h₁, hfsmul, mul_assoc]

/-- Right scalar multiplication of `tensorProdLp`. -/
theorem tensorProdLp_smul_right (c : ℝ) (f : Ω₁ →₂[μ₁] ℝ) (g : Ω₂ →₂[μ₂] ℝ) :
    tensorProdLp f (c • g) = c • tensorProdLp f g := by
  refine Lp.ext ?_
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae (Lp.coeFn_smul c g)
  filter_upwards [tensorProdLp_ae_eq f (c • g), tensorProdLp_ae_eq f g,
    Lp.coeFn_smul c (tensorProdLp f g), hsnd] with z hz h₁ hsmul hgsmul
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul hgsmul
  rw [hz, hsmul, h₁, hgsmul, mul_left_comm]

private lemma integrable_mul_tensorProd (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) (u : Ω₂ →₂[μ₂] ℝ) :
    Integrable (fun z : Ω₁ × Ω₂ ↦ h z * (f z.1 * u z.2)) (μ₁.prod μ₂) := by
  refine (L2.integrable_inner h (tensorProdLp f u)).congr ?_
  filter_upwards [tensorProdLp_ae_eq f u] with z hz
  simp [RCLike.inner_apply, hz, mul_comm]

private lemma inner_tensorProdLp_eq_integral (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) (u : Ω₂ →₂[μ₂] ℝ) :
    inner ℝ h (tensorProdLp f u) = ∫ z : Ω₁ × Ω₂, h z * (f z.1 * u z.2) ∂(μ₁.prod μ₂) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [tensorProdLp_ae_eq f u] with z hz
  simp [RCLike.inner_apply, hz, mul_comm]

end RankOneTensor

section PartialInnerOperators

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SigmaFinite μ₁] [SigmaFinite μ₂]

private lemma l2_norm_sq_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω →₂[μ] ℝ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

private lemma sq_integral_section_le (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) :
    ∀ᵐ y ∂μ₂, (∫ x, f x * h (x, y) ∂μ₁) ^ 2 ≤ ‖f‖ ^ 2 * ∫ x, h (x, y) ^ 2 ∂μ₁ := by
  have hae_meas := (Lp.aestronglyMeasurable h).prodMk_right (μ := μ₁) (ν := μ₂)
  have hae_sq := (Lp.memLp h).integrable_sq.prod_left_ae
  filter_upwards [hae_meas, hae_sq] with y hy_meas hy_sq
  have hy_mem : MemLp (fun x ↦ h (x, y)) 2 μ₁ :=
    (memLp_two_iff_integrable_sq hy_meas).mpr hy_sq
  let hyLp : Ω₁ →₂[μ₁] ℝ := hy_mem.toLp (fun x ↦ h (x, y))
  have hcoe_hy : (hyLp : Ω₁ → ℝ) =ᵐ[μ₁] fun x ↦ h (x, y) := MemLp.coeFn_toLp hy_mem
  have hint_eq : ∫ x, f x * h (x, y) ∂μ₁ = inner ℝ hyLp f := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hcoe_hy] with x hx
    simp [RCLike.inner_apply, hx]
  have hsq_le : (∫ x, f x * h (x, y) ∂μ₁) ^ 2 ≤ ‖f‖ ^ 2 * ‖hyLp‖ ^ 2 := by
    rw [hint_eq, ← sq_abs]
    calc |inner ℝ hyLp f| ^ 2 ≤ (‖hyLp‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm hyLp f) 2
      _ = ‖f‖ ^ 2 * ‖hyLp‖ ^ 2 := by ring
  have hnorm_hy : ‖hyLp‖ ^ 2 = ∫ x, h (x, y) ^ 2 ∂μ₁ := by
    rw [l2_norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [hcoe_hy] with x hx
    rw [hx]
  rwa [hnorm_hy] at hsq_le

private lemma memLp_partialInnerLeft_fun (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) :
    MemLp (fun y ↦ ∫ x, f x * h (x, y) ∂μ₁) 2 μ₂ := by
  have hprod_meas : AEStronglyMeasurable (fun z : Ω₁ × Ω₂ ↦ f z.1 * h z) (μ₁.prod μ₂) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable h)
  have hae_meas : AEStronglyMeasurable (fun y ↦ ∫ x, f x * h (x, y) ∂μ₁) μ₂ :=
    hprod_meas.prod_swap.integral_prod_right'
  rw [memLp_two_iff_integrable_sq hae_meas]
  have hdom : Integrable (fun y ↦ ‖f‖ ^ 2 * ∫ x, h (x, y) ^ 2 ∂μ₁) μ₂ :=
    ((Lp.memLp h).integrable_sq.integral_prod_right).const_mul (‖f‖ ^ 2)
  refine hdom.mono' (hae_meas.pow 2) ?_
  filter_upwards [sq_integral_section_le h f] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hy

/-- Left partial inner product $K_1(h, f) \in L^2(\mu_2)$ defined almost everywhere by
$y \mapsto \int_{\Omega_1} f(x)\,h(x, y)\,d\mu_1(x)$. -/
noncomputable def partialInnerLeft (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) : Ω₂ →₂[μ₂] ℝ :=
  (memLp_partialInnerLeft_fun h f).toLp (fun y ↦ ∫ x, f x * h (x, y) ∂μ₁)

/-- Almost-everywhere pointwise representation of `partialInnerLeft`. -/
lemma partialInnerLeft_ae_eq (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (f : Ω₁ →₂[μ₁] ℝ) :
    (partialInnerLeft h f : Ω₂ → ℝ) =ᵐ[μ₂] fun y ↦ ∫ x, f x * h (x, y) ∂μ₁ :=
  MemLp.coeFn_toLp (memLp_partialInnerLeft_fun h f)

/-- Right partial inner product $K_2(h, u) \in L^2(\mu_1)$ defined almost everywhere by
$x \mapsto \int_{\Omega_2} u(y)\,h(x, y)\,d\mu_2(y)$. -/
noncomputable def partialInnerRight (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (u : Ω₂ →₂[μ₂] ℝ) : Ω₁ →₂[μ₁] ℝ :=
  partialInnerLeft (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap h) u

/-- Almost-everywhere pointwise representation of `partialInnerRight`. -/
lemma partialInnerRight_ae_eq (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (u : Ω₂ →₂[μ₂] ℝ) :
    (partialInnerRight h u : Ω₁ → ℝ) =ᵐ[μ₁] fun x ↦ ∫ y, u y * h (x, y) ∂μ₂ := by
  have hswap := partialInnerLeft_ae_eq
    (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap h) u
  have hcoe := Lp.coeFn_compMeasurePreserving h Measure.measurePreserving_swap
  have hae_sec :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hcoe)
  filter_upwards [hswap, hae_sec] with x hx hx_sec
  unfold partialInnerRight
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [hx_sec] with y hy
  simp only [Function.comp_apply, Prod.swap_prod_mk] at hy
  rw [hy]

/-- Norm bound
$\|K_1(h, f)\|_{L^2(\mu_2)} \le \|h\|_{L^2(\mu_1 \otimes \mu_2)} \|f\|_{L^2(\mu_1)}$. -/
theorem norm_partialInnerLeft_le (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (f : Ω₁ →₂[μ₁] ℝ) :
    ‖partialInnerLeft h f‖ ≤ ‖h‖ * ‖f‖ := by
  have hsq_norm : ‖partialInnerLeft h f‖ ^ 2 ≤ (‖h‖ * ‖f‖) ^ 2 := by
    rw [l2_norm_sq_eq_integral_sq]
    have hint_lhs : Integrable (fun y ↦ (partialInnerLeft h f y) ^ 2) μ₂ :=
      (Lp.memLp (partialInnerLeft h f)).integrable_sq
    have hint_rhs : Integrable (fun y ↦ ‖f‖ ^ 2 * ∫ x, h (x, y) ^ 2 ∂μ₁) μ₂ :=
      ((Lp.memLp h).integrable_sq.integral_prod_right).const_mul (‖f‖ ^ 2)
    have hle : ∫ y, (partialInnerLeft h f y) ^ 2 ∂μ₂ ≤
        ∫ y, ‖f‖ ^ 2 * ∫ x, h (x, y) ^ 2 ∂μ₁ ∂μ₂ := by
      refine integral_mono_ae hint_lhs hint_rhs ?_
      filter_upwards [partialInnerLeft_ae_eq h f, sq_integral_section_le h f] with y hy₁ hy₂
      rw [hy₁]
      exact hy₂
    calc ∫ y, (partialInnerLeft h f y) ^ 2 ∂μ₂
        ≤ ∫ y, ‖f‖ ^ 2 * ∫ x, h (x, y) ^ 2 ∂μ₁ ∂μ₂ := hle
      _ = ‖f‖ ^ 2 * ∫ y, ∫ x, h (x, y) ^ 2 ∂μ₁ ∂μ₂ := integral_const_mul _ _
      _ = ‖f‖ ^ 2 * ∫ z, h z ^ 2 ∂(μ₁.prod μ₂) := by
          rw [integral_prod_symm _ (Lp.memLp h).integrable_sq]
      _ = (‖h‖ * ‖f‖) ^ 2 := by rw [← l2_norm_sq_eq_integral_sq]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq_norm

/-- Norm bound
$\|K_2(h, u)\|_{L^2(\mu_1)} \le \|h\|_{L^2(\mu_1 \otimes \mu_2)} \|u\|_{L^2(\mu_2)}$. -/
theorem norm_partialInnerRight_le (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (u : Ω₂ →₂[μ₂] ℝ) :
    ‖partialInnerRight h u‖ ≤ ‖h‖ * ‖u‖ := by
  unfold partialInnerRight
  have hcomp := Lp.norm_compMeasurePreserving h Measure.measurePreserving_swap
  calc ‖partialInnerLeft
          (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap h) u‖
      ≤ ‖Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap h‖ * ‖u‖ :=
        norm_partialInnerLeft_le _ u
    _ = ‖h‖ * ‖u‖ := by rw [hcomp]

/-- Adjoint Fubini characterization of `partialInnerLeft`:
$\langle K_1(h, f), u \rangle_{L^2(\mu_2)} =
\langle h, f \otimes u \rangle_{L^2(\mu_1 \otimes \mu_2)}$. -/
theorem inner_partialInnerLeft_eq_inner_tensorProdLp (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) (u : Ω₂ →₂[μ₂] ℝ) :
    inner ℝ (partialInnerLeft h f) u = inner ℝ h (tensorProdLp f u) := by
  rw [L2.inner_def, inner_tensorProdLp_eq_integral,
    integral_prod_symm _ (integrable_mul_tensorProd h f u)]
  refine integral_congr_ae ?_
  filter_upwards [partialInnerLeft_ae_eq h f] with y hy
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hy, mul_comm (u y), ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards with x
  ring

/-- Adjoint Fubini characterization of `partialInnerRight`:
$\langle K_2(h, u), f \rangle_{L^2(\mu_1)} =
\langle h, f \otimes u \rangle_{L^2(\mu_1 \otimes \mu_2)}$. -/
theorem inner_partialInnerRight_eq_inner_tensorProdLp (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) (u : Ω₂ →₂[μ₂] ℝ) :
    inner ℝ (partialInnerRight h u) f = inner ℝ h (tensorProdLp f u) := by
  rw [L2.inner_def, inner_tensorProdLp_eq_integral,
    integral_prod _ (integrable_mul_tensorProd h f u)]
  refine integral_congr_ae ?_
  filter_upwards [partialInnerRight_ae_eq h u] with x hx
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hx, mul_comm (f x), ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards with y
  ring

/-- Left additivity of `partialInnerLeft`. -/
theorem partialInnerLeft_add_left (h₁ h₂ : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (f : Ω₁ →₂[μ₁] ℝ) :
    partialInnerLeft (h₁ + h₂) f = partialInnerLeft h₁ f + partialInnerLeft h₂ f := by
  refine ext_inner_right ℝ fun u ↦ ?_
  simp only [inner_add_left, inner_partialInnerLeft_eq_inner_tensorProdLp]

/-- Right additivity of `partialInnerLeft`. -/
theorem partialInnerLeft_add_right (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (f₁ f₂ : Ω₁ →₂[μ₁] ℝ) :
    partialInnerLeft h (f₁ + f₂) = partialInnerLeft h f₁ + partialInnerLeft h f₂ := by
  refine ext_inner_right ℝ fun u ↦ ?_
  simp only [inner_add_left, inner_partialInnerLeft_eq_inner_tensorProdLp,
    tensorProdLp_add_left, inner_add_right]

/-- Left scalar multiplication of `partialInnerLeft`. -/
theorem partialInnerLeft_smul_left (c : ℝ) (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) :
    partialInnerLeft (c • h) f = c • partialInnerLeft h f := by
  refine ext_inner_right ℝ fun u ↦ ?_
  simp only [inner_smul_left, RCLike.conj_to_real, inner_partialInnerLeft_eq_inner_tensorProdLp]

/-- Right scalar multiplication of `partialInnerLeft`. -/
theorem partialInnerLeft_smul_right (c : ℝ) (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) :
    partialInnerLeft h (c • f) = c • partialInnerLeft h f := by
  refine ext_inner_right ℝ fun u ↦ ?_
  simp only [inner_smul_left, RCLike.conj_to_real,
    inner_partialInnerLeft_eq_inner_tensorProdLp, tensorProdLp_smul_left, inner_smul_right]

/-- Left additivity of `partialInnerRight`. -/
theorem partialInnerRight_add_left (h₁ h₂ : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (u : Ω₂ →₂[μ₂] ℝ) :
    partialInnerRight (h₁ + h₂) u = partialInnerRight h₁ u + partialInnerRight h₂ u := by
  refine ext_inner_right ℝ fun f ↦ ?_
  simp only [inner_add_left, inner_partialInnerRight_eq_inner_tensorProdLp]

/-- Right additivity of `partialInnerRight`. -/
theorem partialInnerRight_add_right (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (u₁ u₂ : Ω₂ →₂[μ₂] ℝ) :
    partialInnerRight h (u₁ + u₂) = partialInnerRight h u₁ + partialInnerRight h u₂ :=
  partialInnerLeft_add_right _ u₁ u₂

/-- Left scalar multiplication of `partialInnerRight`. -/
theorem partialInnerRight_smul_left (c : ℝ) (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (u : Ω₂ →₂[μ₂] ℝ) :
    partialInnerRight (c • h) u = c • partialInnerRight h u := by
  refine ext_inner_right ℝ fun f ↦ ?_
  simp only [inner_smul_left, RCLike.conj_to_real, inner_partialInnerRight_eq_inner_tensorProdLp]

/-- Right scalar multiplication of `partialInnerRight`. -/
theorem partialInnerRight_smul_right (c : ℝ) (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (u : Ω₂ →₂[μ₂] ℝ) :
    partialInnerRight h (c • u) = c • partialInnerRight h u :=
  partialInnerLeft_smul_right c _ u

private noncomputable def partialInnerLeftLinearMap :
    ((Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) →ₗ[ℝ] (Ω₁ →₂[μ₁] ℝ) →ₗ[ℝ] (Ω₂ →₂[μ₂] ℝ) where
  toFun h :=
    { toFun := fun f ↦ partialInnerLeft h f
      map_add' := partialInnerLeft_add_right h
      map_smul' := fun c f ↦ partialInnerLeft_smul_right c h f }
  map_add' h₁ h₂ := LinearMap.ext fun f ↦ partialInnerLeft_add_left h₁ h₂ f
  map_smul' c h := LinearMap.ext fun f ↦ partialInnerLeft_smul_left c h f

private noncomputable def partialInnerRightLinearMap :
    ((Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) →ₗ[ℝ] (Ω₂ →₂[μ₂] ℝ) →ₗ[ℝ] (Ω₁ →₂[μ₁] ℝ) where
  toFun h :=
    { toFun := fun u ↦ partialInnerRight h u
      map_add' := partialInnerRight_add_right h
      map_smul' := fun c u ↦ partialInnerRight_smul_right c h u }
  map_add' h₁ h₂ := LinearMap.ext fun u ↦ partialInnerRight_add_left h₁ h₂ u
  map_smul' c h := LinearMap.ext fun u ↦ partialInnerRight_smul_left c h u

/-- Continuous bilinear operator realizing $K_1 : L^2(\mu_1 \otimes \mu_2) \times L^2(\mu_1) \to
L^2(\mu_2)$. -/
noncomputable def partialInnerLeftBilin :
    ((Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) →L[ℝ] (Ω₁ →₂[μ₁] ℝ) →L[ℝ] (Ω₂ →₂[μ₂] ℝ) :=
  partialInnerLeftLinearMap.mkContinuous₂ 1
    (by simp only [one_mul]; exact norm_partialInnerLeft_le)

/-- Continuous bilinear operator realizing $K_2 : L^2(\mu_1 \otimes \mu_2) \times L^2(\mu_2) \to
L^2(\mu_1)$. -/
noncomputable def partialInnerRightBilin :
    ((Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) →L[ℝ] (Ω₂ →₂[μ₂] ℝ) →L[ℝ] (Ω₁ →₂[μ₁] ℝ) :=
  partialInnerRightLinearMap.mkContinuous₂ 1
    (by simp only [one_mul]; exact norm_partialInnerRight_le)

/-- Evaluation of `partialInnerLeftBilin` agrees with `partialInnerLeft`. -/
@[simp]
lemma partialInnerLeftBilin_apply (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (f : Ω₁ →₂[μ₁] ℝ) :
    partialInnerLeftBilin h f = partialInnerLeft h f :=
  LinearMap.mkContinuous₂_apply _ _ h f

/-- Evaluation of `partialInnerRightBilin` agrees with `partialInnerRight`. -/
@[simp]
lemma partialInnerRightBilin_apply (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) (u : Ω₂ →₂[μ₂] ℝ) :
    partialInnerRightBilin h u = partialInnerRight h u :=
  LinearMap.mkContinuous₂_apply _ _ h u

/-- Operator norm bound $\|K_1\| \le 1$ for `partialInnerLeftBilin`. -/
theorem norm_partialInnerLeftBilin_le :
    ‖partialInnerLeftBilin (μ₁ := μ₁) (μ₂ := μ₂)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun f ↦ ?_
  rw [partialInnerLeftBilin_apply]
  exact norm_partialInnerLeft_le h f

/-- Operator norm bound $\|K_2\| \le 1$ for `partialInnerRightBilin`. -/
theorem norm_partialInnerRightBilin_le :
    ‖partialInnerRightBilin (μ₁ := μ₁) (μ₂ := μ₂)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun u ↦ ?_
  rw [partialInnerRightBilin_apply]
  exact norm_partialInnerRight_le h u

/-- Symmetry between the left and right partial inner product operators:
$\langle K_1(h, f), u \rangle_{L^2(\mu_2)} = \langle K_2(h, u), f \rangle_{L^2(\mu_1)}$. -/
theorem inner_partialInnerLeft_eq_inner_partialInnerRight (h : (Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) (u : Ω₂ →₂[μ₂] ℝ) :
    inner ℝ (partialInnerLeft h f) u = inner ℝ (partialInnerRight h u) f := by
  rw [inner_partialInnerLeft_eq_inner_tensorProdLp, inner_partialInnerRight_eq_inner_tensorProdLp]

/-- Action of `partialInnerLeft` on a rank-one tensor $g \otimes v$:
$K_1(g \otimes v, f) = \langle f, g \rangle_{L^2(\mu_1)}\,v$. -/
theorem partialInnerLeft_tensorProdLp (g : Ω₁ →₂[μ₁] ℝ) (v : Ω₂ →₂[μ₂] ℝ)
    (f : Ω₁ →₂[μ₁] ℝ) :
    partialInnerLeft (tensorProdLp g v) f = inner ℝ f g • v := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_partialInnerLeft_eq_inner_tensorProdLp, inner_tensorProdLp,
    inner_smul_left, RCLike.conj_to_real, real_inner_comm f g]

/-- Action of `partialInnerRight` on a rank-one tensor $g \otimes v$:
$K_2(g \otimes v, u) = \langle u, v \rangle_{L^2(\mu_2)}\,g$. -/
theorem partialInnerRight_tensorProdLp (g : Ω₁ →₂[μ₁] ℝ) (v : Ω₂ →₂[μ₂] ℝ)
    (u : Ω₂ →₂[μ₂] ℝ) :
    partialInnerRight (tensorProdLp g v) u = inner ℝ u v • g := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [inner_partialInnerRight_eq_inner_tensorProdLp, inner_tensorProdLp,
    inner_smul_left, RCLike.conj_to_real, real_inner_comm u v, mul_comm]

/-- Uniqueness of `partialInnerLeft`: any map $K_1$ satisfying the adjoint inner-product
identity $\langle K_1(h, f), u \rangle_{L^2(\mu_2)} = \langle h, f \otimes u \rangle$ for all
$h, f, u$ agrees identically with `partialInnerLeft`. -/
theorem partialInnerLeft_unique
    (K₁ : ((Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) → (Ω₁ →₂[μ₁] ℝ) → (Ω₂ →₂[μ₂] ℝ))
    (hK₁ : ∀ h f u, inner ℝ (K₁ h f) u = inner ℝ h (tensorProdLp f u)) :
    K₁ = partialInnerLeft := by
  ext h f : 2
  exact ext_inner_right ℝ fun u ↦
    (hK₁ h f u).trans (inner_partialInnerLeft_eq_inner_tensorProdLp h f u).symm

/-- Uniqueness of `partialInnerRight`: any map $K_2$ satisfying the adjoint inner-product
identity $\langle K_2(h, u), f \rangle_{L^2(\mu_1)} = \langle h, f \otimes u \rangle$ for all
$h, f, u$ agrees identically with `partialInnerRight`. -/
theorem partialInnerRight_unique
    (K₂ : ((Ω₁ × Ω₂) →₂[μ₁.prod μ₂] ℝ) → (Ω₂ →₂[μ₂] ℝ) → (Ω₁ →₂[μ₁] ℝ))
    (hK₂ : ∀ h f u, inner ℝ (K₂ h u) f = inner ℝ h (tensorProdLp f u)) :
    K₂ = partialInnerRight := by
  ext h u : 2
  exact ext_inner_right ℝ fun f ↦
    (hK₂ h f u).trans (inner_partialInnerRight_eq_inner_tensorProdLp h f u).symm

end PartialInnerOperators

end MeasureTheory.L2
