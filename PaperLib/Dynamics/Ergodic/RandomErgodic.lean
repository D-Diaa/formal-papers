/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Amenable.MarkovOperator
public import Mathlib.Dynamics.Ergodic.Action.Basic

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Data.ZMod.Basic
import TauCeti.MeasureTheory.Group.ErgodicExtreme

/-!
# Kakutani's Random Ergodic Theorem for Group Actions

For a group $G$ acting by measure-preserving transformations on a measure space $(X, \nu)$, this
module develops, under standard Lean axioms, the Koopman Markov averaging operator
$M_\mu : L^2(X, \nu) \to L^2(X, \nu)$ associated to a finitely supported element
$\mu \in \mathbb{R}[G]$, its Cesàro random ergodic averages, Kakutani's $L^2$ random ergodic
theorem for finitely supported symmetric generating random walks, and a general countable-group
finite-support ergodic approximation theorem requiring no finite generation of $G$.

## Main definitions

- `PaperLib.MeasureTheory.markovAvgOp`: Koopman Markov averaging operator on $L^2(X, \nu)$
  associated to $\mu \in \mathbb{R}[G]$ and a $G$-invariant measure $\nu$.
- `PaperLib.MeasureTheory.cesaroRandomAvg`: $m$-step Cesàro random ergodic average of an
  observable $f : X \to \mathbb{R}$ along convolution powers of $\mu$.

## Main results

- `PaperLib.MeasureTheory.markovAvgOp_zero`, `PaperLib.MeasureTheory.markovAvgOp_one`,
  `PaperLib.MeasureTheory.markovAvgOp_single`, `PaperLib.MeasureTheory.markovAvgOp_add`,
  `PaperLib.MeasureTheory.markovAvgOp_smul`, `PaperLib.MeasureTheory.markovAvgOp_finset_sum`,
  `PaperLib.MeasureTheory.markovAvgOp_mul`, `PaperLib.MeasureTheory.markovAvgOp_pow`,
  `PaperLib.MeasureTheory.markovAvgOp_apply`, `PaperLib.MeasureTheory.coeFn_markovAvgOp_apply`:
  algebra homomorphism and pointwise almost-everywhere evaluation API.
- `PaperLib.MeasureTheory.norm_markovAvgOp_apply_le`,
  `PaperLib.MeasureTheory.norm_markovAvgOp_le_one`,
  `PaperLib.MeasureTheory.inner_markovAvgOp_left`,
  `PaperLib.MeasureTheory.isSelfAdjoint_markovAvgOp`,
  `PaperLib.MeasureTheory.inner_sub_markovAvgOp_self`,
  `PaperLib.MeasureTheory.markovAvgOp_eq_self_iff`, `PaperLib.MeasureTheory.markovAvgOp_const`:
  contraction, self-adjointness, discrete Dirichlet form identity, fixed-point subgroup
  characterization, and constant invariance for symmetric probability distributions.
- `PaperLib.MeasureTheory.cesaroRandomAvg_zero`, `PaperLib.MeasureTheory.cesaroRandomAvg_one`,
  `PaperLib.MeasureTheory.measurable_cesaroRandomAvg`,
  `PaperLib.MeasureTheory.coeFn_cesaro_markovAvgOp`,
  `PaperLib.MeasureTheory.coeFn_cesaro_markovAvgOp_toLp`:
  boundary evaluations, measurability, and $L^2$ Cesàro bridge.
- `PaperLib.MeasureTheory.tendsto_cesaro_markovAvgOp_L2`,
  `PaperLib.MeasureTheory.exists_cesaroRandomAvg_close_of_ergodic`:
  Kakutani's $L^2$ random ergodic theorem and high-probability pointwise Cesàro approximation for
  ergodic probability-measure-preserving actions with generating symmetric support.
- `PaperLib.MeasureTheory.exists_finset_prob_avg_close_of_ergodic`:
  finite-support symmetric probability ergodic approximation for arbitrary countable groups
  (without assuming finite generation), obtained by full-support infinite-sum random-walk mean
  ergodicity followed by finite symmetric truncation.
- `PaperLib.MeasureTheory.exists_nontrivial_ergodic_markovAvgOp`,
  `PaperLib.MeasureTheory.exists_nontrivial_not_ergodic_markovAvgOp`,
  `PaperLib.MeasureTheory.exists_nontrivial_ergodic_markovAvgOp_not_generating`:
  `[Nontrivial]` positive and hypothesis-sharpness witnesses using `Multiplicative (ZMod 2)`
  acting on `Bool` with uniform probability measure.

## References

- S. Kakutani, *Random ergodic theorems and Markoff processes with a stable distribution*,
  Proc. Second Berkeley Symposium on Mathematical Statistics and Probability, 1951, 247–261,
  `doi:10.1525/9780520411586-019`.
- U. Krengel, *Ergodic Theorems*, De Gruyter, Berlin, 1985, `doi:10.1515/9783110844641`.
- L. Arnold, *Random Dynamical Systems*, Springer-Verlag, Berlin, 1998,
  `doi:10.1007/978-3-662-12878-7`.
-/

public section

open Filter Finset Function MeasureTheory
open scoped ENNReal InnerProductSpace MonoidAlgebra Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Koopman Markov averaging operator -/

section KoopmanMarkovOperator

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

private noncomputable def koopmanMonoidHom (ν : Measure X) [SMulInvariantMeasure G X ν] :
    G →* (Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) where
  toFun g :=
    (Lp.compMeasurePreservingₗᵢ ℝ (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν)).toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun f ↦ by
    have hfun : (fun x : X ↦ (1 : G)⁻¹ • x) = id := funext fun x ↦ by simp
    simp only [one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap,
      Lp.compMeasurePreservingₗᵢ_apply, hfun]
    exact Lp.compMeasurePreserving_id_apply f
  map_mul' g h := ContinuousLinearMap.ext fun f ↦ by
    have hfun : (fun x : X ↦ (g * h)⁻¹ • x) = (fun x : X ↦ h⁻¹ • x) ∘ (fun x : X ↦ g⁻¹ • x) :=
      funext fun x ↦ by simp [mul_inv_rev, mul_smul]
    simp only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap,
      Lp.compMeasurePreservingₗᵢ_apply, hfun]
    exact Lp.compMeasurePreserving_comp_apply f
      (measurePreserving_smul h⁻¹ ν) (measurePreserving_smul g⁻¹ ν)

private lemma koopmanMonoidHom_apply (ν : Measure X) [SMulInvariantMeasure G X ν] (g : G)
    (f : Lp ℝ 2 ν) :
    koopmanMonoidHom ν g f =
      Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f :=
  rfl

private lemma norm_koopmanMonoidHom_le (ν : Measure X) [SMulInvariantMeasure G X ν] (g : G) :
    ‖koopmanMonoidHom ν g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, koopmanMonoidHom_apply, Lp.norm_compMeasurePreserving]

private noncomputable def markovAvgAlgHom (ν : Measure X) [SMulInvariantMeasure G X ν] :
    ℝ[G] →ₐ[ℝ] (Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) :=
  MonoidAlgebra.lift ℝ (Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) G (koopmanMonoidHom ν)

/-- The **Koopman Markov averaging operator** on $L^2(X, \nu)$ associated to a finitely supported
element $\mu \in \mathbb{R}[G]$ and a $G$-invariant measure $\nu$, defined by
$(M_\mu f)(x) = \sum_{g \in \mathrm{supp}(\mu)} \mu(g)\, f(g^{-1} \cdot x)$. -/
noncomputable def markovAvgOp (μ : ℝ[G]) (ν : Measure X) [SMulInvariantMeasure G X ν] :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  ∑ g ∈ μ.coeff.support, μ.coeff g •
    (Lp.compMeasurePreservingₗᵢ ℝ (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν)).toContinuousLinearMap

/-- Definitional expansion of `PaperLib.MeasureTheory.markovAvgOp`. -/
theorem markovAvgOp_def (μ : ℝ[G]) (ν : Measure X) [SMulInvariantMeasure G X ν] :
    markovAvgOp μ ν =
      ∑ g ∈ μ.coeff.support, μ.coeff g •
        (Lp.compMeasurePreservingₗᵢ ℝ (g⁻¹ • ·)
          (measurePreserving_smul g⁻¹ ν)).toContinuousLinearMap :=
  (rfl)

private lemma markovAvgOp_eq_algHom (μ : ℝ[G]) (ν : Measure X) [SMulInvariantMeasure G X ν] :
    markovAvgOp μ ν = markovAvgAlgHom ν μ := by
  rw [markovAvgOp_def, markovAvgAlgHom, MonoidAlgebra.lift_apply, Finsupp.sum]; rfl

/-- The Koopman Markov operator of $0 \in \mathbb{R}[G]$ is the zero operator. -/
@[simp, grind =]
theorem markovAvgOp_zero (ν : Measure X) [SMulInvariantMeasure G X ν] :
    markovAvgOp (0 : ℝ[G]) ν = 0 := by
  rw [markovAvgOp_eq_algHom, map_zero]

/-- The Koopman Markov operator of $1 = \delta_1 \in \mathbb{R}[G]$ is the identity operator. -/
@[simp, grind =]
theorem markovAvgOp_one (ν : Measure X) [SMulInvariantMeasure G X ν] :
    markovAvgOp (1 : ℝ[G]) ν = 1 := by
  rw [markovAvgOp_eq_algHom, map_one]

/-- Value of `PaperLib.MeasureTheory.markovAvgOp` on a scaled point mass
`MonoidAlgebra.single g r`. -/
@[simp, grind =]
theorem markovAvgOp_single (g : G) (r : ℝ) (ν : Measure X) [SMulInvariantMeasure G X ν] :
    markovAvgOp (MonoidAlgebra.single g r) ν =
      r • (Lp.compMeasurePreservingₗᵢ ℝ (g⁻¹ • ·)
        (measurePreserving_smul g⁻¹ ν)).toContinuousLinearMap := by
  rw [markovAvgOp_eq_algHom, markovAvgAlgHom, MonoidAlgebra.lift_single]; rfl

/-- Additivity of `PaperLib.MeasureTheory.markovAvgOp` in the group-algebra element. -/
theorem markovAvgOp_add (μ₁ μ₂ : ℝ[G]) (ν : Measure X) [SMulInvariantMeasure G X ν] :
    markovAvgOp (μ₁ + μ₂) ν = markovAvgOp μ₁ ν + markovAvgOp μ₂ ν := by
  rw [markovAvgOp_eq_algHom, markovAvgOp_eq_algHom, markovAvgOp_eq_algHom, map_add]

/-- Scalar homogeneity of `PaperLib.MeasureTheory.markovAvgOp` in the group-algebra element. -/
theorem markovAvgOp_smul (c : ℝ) (μ : ℝ[G]) (ν : Measure X) [SMulInvariantMeasure G X ν] :
    markovAvgOp (c • μ) ν = c • markovAvgOp μ ν := by
  rw [markovAvgOp_eq_algHom, markovAvgOp_eq_algHom, map_smul]

/-- Finite additivity of `PaperLib.MeasureTheory.markovAvgOp` over finset sums in
$\mathbb{R}[G]$. -/
theorem markovAvgOp_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → ℝ[G]) (ν : Measure X)
    [SMulInvariantMeasure G X ν] :
    markovAvgOp (∑ i ∈ s, μ i) ν = ∑ i ∈ s, markovAvgOp (μ i) ν := by
  simp_rw [markovAvgOp_eq_algHom, map_sum]

/-- Convolution in $\mathbb{R}[G]$ corresponds to operator composition under
`PaperLib.MeasureTheory.markovAvgOp`. -/
theorem markovAvgOp_mul (μ₁ μ₂ : ℝ[G]) (ν : Measure X) [SMulInvariantMeasure G X ν] :
    markovAvgOp (μ₁ * μ₂) ν = markovAvgOp μ₁ ν * markovAvgOp μ₂ ν := by
  rw [markovAvgOp_eq_algHom, markovAvgOp_eq_algHom, markovAvgOp_eq_algHom, map_mul]

/-- Operator powers of `PaperLib.MeasureTheory.markovAvgOp` equal the operator of the corresponding
convolution power in $\mathbb{R}[G]$. -/
theorem markovAvgOp_pow (μ : ℝ[G]) (ν : Measure X) [SMulInvariantMeasure G X ν] (n : ℕ) :
    markovAvgOp μ ν ^ n = markovAvgOp (μ ^ n) ν := by
  rw [markovAvgOp_eq_algHom, markovAvgOp_eq_algHom, map_pow]

/-- Vector-applied expansion of `PaperLib.MeasureTheory.markovAvgOp` over $\mathrm{supp}(\mu)$. -/
theorem markovAvgOp_apply (μ : ℝ[G]) {ν : Measure X} [SMulInvariantMeasure G X ν]
    (f : Lp ℝ 2 ν) :
    markovAvgOp μ ν f =
      ∑ g ∈ μ.coeff.support,
        μ.coeff g • Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f := by
  rw [markovAvgOp_def, sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Pointwise almost-everywhere evaluation of the Koopman Markov averaging operator on
$L^2(X, \nu)$. -/
theorem coeFn_markovAvgOp_apply (μ : ℝ[G]) {ν : Measure X} [SMulInvariantMeasure G X ν]
    (f : Lp ℝ 2 ν) :
    ⇑(markovAvgOp μ ν f) =ᵐ[ν]
      fun x ↦ ∑ g ∈ μ.coeff.support, μ.coeff g * (f : X → ℝ) (g⁻¹ • x) := by
  rw [markovAvgOp_apply]
  have hterm :
      ∀ g ∈ μ.coeff.support,
        ⇑(μ.coeff g • Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f) =ᵐ[ν]
          fun x ↦ μ.coeff g * (f : X → ℝ) (g⁻¹ • x) := fun g _ ↦ by
    filter_upwards [Lp.coeFn_smul (μ.coeff g)
        (Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f),
      Lp.coeFn_compMeasurePreserving f (measurePreserving_smul g⁻¹ ν)] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, Function.comp_apply]
  have hall := (ae_ball_iff μ.coeff.support.countable_toSet).mpr hterm
  filter_upwards [Lp.coeFn_finsetSum μ.coeff.support fun g ↦
      μ.coeff g • Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f,
    hall] with x hxsum hxall
  rw [hxsum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun g hg ↦ hxall g hg

private lemma inner_compMeasurePreserving_left {ν : Measure X} [SMulInvariantMeasure G X ν]
    (g : G) (f₁ f₂ : Lp ℝ 2 ν) :
    ⟪Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f₁, f₂⟫_ℝ =
      ⟪f₁, Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g ν) f₂⟫_ℝ := by
  have hiso :=
    (Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g ν)).inner_map_map
      (Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f₁) f₂
  have hcomp :
      Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g ν)
        (Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f₁) = f₁ := by
    have hcancel : koopmanMonoidHom ν g⁻¹ (koopmanMonoidHom ν g f₁) = f₁ := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    simpa only [koopmanMonoidHom_apply, inv_inv, Lp.compMeasurePreservingₗᵢ_apply] using hcancel
  rw [← hiso, hcomp, Lp.compMeasurePreservingₗᵢ_apply]

/-- For a symmetric probability distribution $\mu \in \mathbb{R}[G]$, `markovAvgOp μ ν` is a
norm contraction on $L^2(X, \nu)$. -/
theorem norm_markovAvgOp_apply_le {μ : ℝ[G]} {ν : Measure X} [SMulInvariantMeasure G X ν]
    (hμ : μ.IsSymmetricProb) (f : Lp ℝ 2 ν) :
    ‖markovAvgOp μ ν f‖ ≤ ‖f‖ := by
  calc ‖markovAvgOp μ ν f‖
      ≤ ∑ g ∈ μ.coeff.support,
          ‖μ.coeff g • Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f‖ := by
        rw [markovAvgOp_apply]; exact norm_sum_le _ _
    _ = (∑ g ∈ μ.coeff.support, μ.coeff g) * ‖f‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hμ.coeff_nonneg g), Lp.norm_compMeasurePreserving]
    _ = ‖f‖ := by rw [hμ.sum_support_coeff, one_mul]

/-- The Koopman Markov operator of a symmetric probability distribution has operator norm at most
$1$. -/
theorem norm_markovAvgOp_le_one {μ : ℝ[G]} (ν : Measure X) [SMulInvariantMeasure G X ν]
    (hμ : μ.IsSymmetricProb) :
    ‖markovAvgOp μ ν‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_markovAvgOp_apply_le hμ f

/-- Symmetry of the Koopman Markov operator of a symmetric probability distribution with respect to
the $L^2(X, \nu)$ inner product. -/
theorem inner_markovAvgOp_left {μ : ℝ[G]} {ν : Measure X} [SMulInvariantMeasure G X ν]
    (hμ : μ.IsSymmetricProb) (f₁ f₂ : Lp ℝ 2 ν) :
    ⟪markovAvgOp μ ν f₁, f₂⟫_ℝ = ⟪f₁, markovAvgOp μ ν f₂⟫_ℝ := by
  rw [markovAvgOp_apply, markovAvgOp_apply, sum_inner, inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right]
  calc ∑ g ∈ μ.coeff.support,
        μ.coeff g * ⟪Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f₁, f₂⟫_ℝ
      = ∑ g ∈ μ.coeff.support,
          μ.coeff g⁻¹ *
            ⟪f₁, Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g ν) f₂⟫_ℝ :=
        Finset.sum_congr rfl fun g _ ↦ by rw [inner_compMeasurePreserving_left, hμ.coeff_inv]
    _ = ∑ h ∈ μ.coeff.support,
          μ.coeff h *
            ⟪f₁, Lp.compMeasurePreserving (h⁻¹ • ·) (measurePreserving_smul h⁻¹ ν) f₂⟫_ℝ :=
        Finset.sum_bij (fun g _ ↦ g⁻¹) (fun _ hg ↦ hμ.inv_mem_support_iff.mpr hg)
          (fun _ _ _ _ h ↦ inv_injective h)
          (fun h hh ↦ ⟨h⁻¹, hμ.inv_mem_support_iff.mpr hh, inv_inv h⟩) fun _ _ ↦ by simp

/-- The Koopman Markov operator of a symmetric probability distribution is self-adjoint on
$L^2(X, \nu)$. -/
theorem isSelfAdjoint_markovAvgOp {μ : ℝ[G]} (ν : Measure X) [SMulInvariantMeasure G X ν]
    (hμ : μ.IsSymmetricProb) :
    IsSelfAdjoint (markovAvgOp μ ν) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  exact inner_markovAvgOp_left hμ

/-- **Discrete Dirichlet Form Identity** for the Koopman Markov operator on $L^2(X, \nu)$:
$\langle f - M_\mu f, f \rangle = \frac{1}{2} \sum_{g \in \mathrm{supp}(\mu)} \mu(g)
\lVert U_{g^{-1}} f - f \rVert_2^2$. -/
theorem inner_sub_markovAvgOp_self {μ : ℝ[G]} {ν : Measure X} [SMulInvariantMeasure G X ν]
    (hμ : μ.IsSymmetricProb) (f : Lp ℝ 2 ν) :
    ⟪f - markovAvgOp μ ν f, f⟫_ℝ =
      (1 / 2 : ℝ) * ∑ g ∈ μ.coeff.support,
        μ.coeff g *
          ‖Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f - f‖ ^ 2 := by
  have hdisp (g : G) :
      ‖Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f - f‖ ^ 2 =
        2 * ‖f‖ ^ 2 -
          2 * ⟪Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f, f⟫_ℝ := by
    rw [norm_sub_sq_real, Lp.norm_compMeasurePreserving]; ring
  simp_rw [hdisp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.sum_support_coeff, one_mul]
  have h2 :
      ∑ g ∈ μ.coeff.support,
        μ.coeff g *
          (2 * ⟪Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f, f⟫_ℝ) =
        2 * ⟪markovAvgOp μ ν f, f⟫_ℝ := by
    rw [markovAvgOp_apply, sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [real_inner_smul_left]; ring
  rw [h2, inner_sub_left, real_inner_self_eq_norm_sq]; ring

/-- A function $f \in L^2(X, \nu)$ is fixed by `markovAvgOp μ ν` for a symmetric probability
distribution $\mu$ if and only if it is invariant under the subgroup generated by
$\mathrm{supp}(\mu)$. -/
theorem markovAvgOp_eq_self_iff {μ : ℝ[G]} {ν : Measure X} [SMulInvariantMeasure G X ν]
    (hμ : μ.IsSymmetricProb) (f : Lp ℝ 2 ν) :
    markovAvgOp μ ν f = f ↔
      ∀ g ∈ Subgroup.closure (μ.coeff.support : Set G),
        Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f = f := by
  constructor
  · intro hf
    have hdir := inner_sub_markovAvgOp_self hμ f
    rw [hf, sub_self, inner_zero_left] at hdir
    have hsum :
        ∑ g ∈ μ.coeff.support,
          μ.coeff g *
            ‖Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f - f‖ ^ 2 = 0 := by
      linarith
    have hsupp : ∀ g ∈ μ.coeff.support, koopmanMonoidHom ν g f = f := fun g hg ↦ by
      have hterm :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          mul_nonneg (hμ.coeff_nonneg x) (sq_nonneg _)).mp hsum g hg
      rcases mul_eq_zero.mp hterm with hzero | hnorm
      · exact absurd hzero (hμ.coeff_pos_of_mem_support hg).ne'
      · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    intro g hg
    change koopmanMonoidHom ν g f = f
    refine Subgroup.closure_induction (p := fun x _ ↦ koopmanMonoidHom ν x f = f)
      (fun x hx ↦ hsupp x hx) ?_ ?_ ?_ hg
    · rw [map_one, one_apply_eq_self]
    · intro x y _ _ hx hy
      rw [map_mul, mul_apply_eq_comp, hy, hx]
    · intro x _ hx
      calc koopmanMonoidHom ν x⁻¹ f
          = koopmanMonoidHom ν x⁻¹ (koopmanMonoidHom ν x f) := by rw [hx]
        _ = koopmanMonoidHom ν (x⁻¹ * x) f := by rw [map_mul, mul_apply_eq_comp]
        _ = f := by rw [inv_mul_cancel, map_one, one_apply_eq_self]
  · intro hinv
    rw [markovAvgOp_apply]
    calc ∑ g ∈ μ.coeff.support,
          μ.coeff g • Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) f
        = ∑ g ∈ μ.coeff.support, μ.coeff g • f :=
          Finset.sum_congr rfl fun g hg ↦ by rw [hinv g (Subgroup.subset_closure hg)]
      _ = (∑ g ∈ μ.coeff.support, μ.coeff g) • f := Finset.sum_smul.symm
      _ = f := by rw [hμ.sum_support_coeff, one_smul]

private lemma compMeasurePreserving_smul_const {ν : Measure X} [IsFiniteMeasure ν]
    [SMulInvariantMeasure G X ν] (g : G) (c : ℝ) :
    Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g ν) (Lp.const 2 ν c) =
      Lp.const 2 ν c :=
  Lp.ext <|
    ((Lp.coeFn_compMeasurePreserving (Lp.const 2 ν c) (measurePreserving_smul g ν)).trans
      ((measurePreserving_smul g ν).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_const (p := 2) (μ := ν) (c := c)))).trans
      (Lp.coeFn_const (p := 2) (μ := ν) (c := c)).symm

/-- Constant functions in $L^2(X, \nu)$ are fixed by `markovAvgOp μ ν` for any symmetric
probability distribution $\mu$. -/
theorem markovAvgOp_const {μ : ℝ[G]} {ν : Measure X} [IsFiniteMeasure ν]
    [SMulInvariantMeasure G X ν] (hμ : μ.IsSymmetricProb) (c : ℝ) :
    markovAvgOp μ ν (Lp.const 2 ν c) = Lp.const 2 ν c :=
  (markovAvgOp_eq_self_iff hμ _).mpr fun g _ ↦ compMeasurePreserving_smul_const g⁻¹ c

end KoopmanMarkovOperator

/-! ### 2. Cesàro random ergodic averages -/

section CesaroRandomAverage

variable {G X : Type*} [Group G] [MulAction G X]

/-- The **$m$-step Cesàro random ergodic average** of an observable $f : X \to \mathbb{R}$ along
the convolution powers of $\mu \in \mathbb{R}[G]$:
$$\frac{1}{m} \sum_{i = 0}^{m - 1} \sum_{g \in \mathrm{supp}(\mu^{* i})}
  \mu^{* i}(g)\, f(g^{-1} \cdot x).$$ -/
noncomputable def cesaroRandomAvg (μ : ℝ[G]) (m : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
    ∑ g ∈ (μ ^ i).coeff.support, (μ ^ i).coeff g * f (g⁻¹ • x)

/-- Definitional expansion of `PaperLib.MeasureTheory.cesaroRandomAvg`. -/
theorem cesaroRandomAvg_def (μ : ℝ[G]) (m : ℕ) (f : X → ℝ) (x : X) :
    cesaroRandomAvg μ m f x =
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        ∑ g ∈ (μ ^ i).coeff.support, (μ ^ i).coeff g * f (g⁻¹ • x) :=
  (rfl)

/-- The $0$-step Cesàro random ergodic average vanishes identically. -/
@[simp, grind =]
theorem cesaroRandomAvg_zero (μ : ℝ[G]) (f : X → ℝ) (x : X) :
    cesaroRandomAvg μ 0 f x = 0 := by
  simp [cesaroRandomAvg_def]

/-- The $1$-step Cesàro random ergodic average evaluates $f$ at $x$. -/
@[simp, grind =]
theorem cesaroRandomAvg_one (μ : ℝ[G]) (f : X → ℝ) (x : X) :
    cesaroRandomAvg μ 1 f x = f x := by
  simp [cesaroRandomAvg_def, MonoidAlgebra.one_def]

variable [MeasurableSpace X] [MeasurableConstSMul G X]

/-- Measurability of the $m$-step Cesàro random ergodic average of a measurable observable. -/
@[fun_prop]
theorem measurable_cesaroRandomAvg (μ : ℝ[G]) (m : ℕ) {f : X → ℝ} (hf : Measurable f) :
    Measurable (cesaroRandomAvg μ m f) := by
  rw [show cesaroRandomAvg μ m f = fun x ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
      ∑ g ∈ (μ ^ i).coeff.support, (μ ^ i).coeff g * f (g⁻¹ • x) from
    funext (cesaroRandomAvg_def μ m f)]
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
  exact Finset.measurable_sum _ fun g _ ↦ (hf.comp (measurable_const_smul g⁻¹)).const_mul _

/-- Pointwise almost-everywhere bridge between the $L^2$ Cesàro average of iterates of
`markovAvgOp μ ν` and `cesaroRandomAvg`. -/
theorem coeFn_cesaro_markovAvgOp (μ : ℝ[G]) (m : ℕ) {ν : Measure X} [SMulInvariantMeasure G X ν]
    (f : Lp ℝ 2 ν) :
    ⇑((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (markovAvgOp μ ν ^ i) f) =ᵐ[ν]
      cesaroRandomAvg μ m (f : X → ℝ) := by
  have hterm :
      ∀ i ∈ Finset.range m,
        ⇑((markovAvgOp μ ν ^ i) f) =ᵐ[ν]
          fun x ↦ ∑ g ∈ (μ ^ i).coeff.support, (μ ^ i).coeff g * (f : X → ℝ) (g⁻¹ • x) :=
    fun i _ ↦ by rw [markovAvgOp_pow]; exact coeFn_markovAvgOp_apply (μ ^ i) f
  have hall := (ae_ball_iff (Finset.range m).countable_toSet).mpr hterm
  filter_upwards [Lp.coeFn_smul (m : ℝ)⁻¹ (∑ i ∈ Finset.range m, (markovAvgOp μ ν ^ i) f),
    Lp.coeFn_finsetSum (Finset.range m) fun i ↦ (markovAvgOp μ ν ^ i) f, hall] with x h1 h2 h3
  rw [cesaroRandomAvg_def, h1, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ h3 i hi

/-- Pointwise almost-everywhere bridge for `hf.toLp f` between the $L^2$ Cesàro average of
iterates of `markovAvgOp μ ν` and `cesaroRandomAvg μ m f`. -/
theorem coeFn_cesaro_markovAvgOp_toLp (μ : ℝ[G]) (m : ℕ) {ν : Measure X}
    [SMulInvariantMeasure G X ν] {f : X → ℝ} (hf : MemLp f 2 ν) :
    ⇑((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (markovAvgOp μ ν ^ i) (hf.toLp f)) =ᵐ[ν]
      cesaroRandomAvg μ m f := by
  have hall :
      ∀ᵐ x ∂ν, ∀ i ∈ Finset.range m, ∀ g ∈ (μ ^ i).coeff.support,
        (hf.toLp f : X → ℝ) (g⁻¹ • x) = f (g⁻¹ • x) :=
    (ae_ball_iff (Finset.range m).countable_toSet).mpr fun i _ ↦
      (ae_ball_iff (μ ^ i).coeff.support.countable_toSet).mpr fun g _ ↦
        (measurePreserving_smul g⁻¹ ν).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
  filter_upwards [coeFn_cesaro_markovAvgOp μ m (hf.toLp f), hall] with x hx hfg
  rw [hx, cesaroRandomAvg_def, cesaroRandomAvg_def]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun g hg ↦ by rw [hfg i hi g hg]

end CesaroRandomAverage

/-! ### 3. Kakutani $L^2$ random ergodic theorem -/

section KakutaniL2Ergodic

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

private lemma inner_const_right {ν : Measure X} [IsFiniteMeasure ν] (f : Lp ℝ 2 ν) (c : ℝ) :
    ⟪f, Lp.const 2 ν c⟫_ℝ = c * ∫ x, (f : X → ℝ) x ∂ν := by
  rw [L2.inner_def]
  have hcongr :
      (fun x ↦ ⟪(f : X → ℝ) x, (Lp.const 2 ν c : X → ℝ) x⟫_ℝ) =ᵐ[ν]
        fun x ↦ c * (f : X → ℝ) x := by
    filter_upwards [Lp.coeFn_const (p := 2) (μ := ν) (c := c)] with x hx
    rw [hx, Function.const_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hcongr, integral_const_mul]

/-- Mean ergodic convergence to the space average for any contraction $P$ on $L^2(X, \nu)$ fixing
constants whose fixed points are $G$-invariant under an ergodic probability-measure-preserving
action. -/
private lemma tendsto_cesaro_of_ergodic_contraction {ν : Measure X} [IsProbabilityMeasure ν]
    [ErgodicSMul G X ν] (P : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) (hP_norm : ‖P‖ ≤ 1)
    (hP_const : ∀ c : ℝ, P (Lp.const 2 ν c) = Lp.const 2 ν c)
    (hP_fix : ∀ u : Lp ℝ 2 ν, P u = u →
      ∀ g : G, Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) u = u)
    (f : Lp ℝ 2 ν) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (P ^ i) f) atTop
      (𝓝 (Lp.const 2 ν (∫ x, f x ∂ν))) := by
  let K : Submodule ℝ (Lp ℝ 2 ν) := P.eqLocus (1 : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν)
  have hK_iff : ∀ u : Lp ℝ 2 ν, u ∈ K ↔ ∃ c : ℝ, u = Lp.const 2 ν c := fun u ↦ by
    constructor
    · intro hu
      have hPu : P u = u := by
        simpa only [K, LinearMap.mem_eqLocus, ContinuousLinearMap.coe_coe, one_apply_eq_self]
          using hu
      have hinv : ∀ g : G, (u : X → ℝ) ∘ (g • ·) =ᵐ[ν] (u : X → ℝ) := fun g ↦ by
        have hcomp := hP_fix u hPu g⁻¹
        rw [inv_inv] at hcomp
        exact (Lp.coeFn_compMeasurePreserving u (measurePreserving_smul g ν)).symm.trans
          (by rw [hcomp])
      obtain ⟨c, hc⟩ :=
        ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ G
          (Lp.aestronglyMeasurable u).aemeasurable.nullMeasurable hinv
      exact ⟨c, Lp.ext (hc.trans (Lp.coeFn_const (p := 2) (μ := ν) (c := c)).symm)⟩
    · rintro ⟨c, rfl⟩
      simpa only [K, LinearMap.mem_eqLocus, ContinuousLinearMap.coe_coe, one_apply_eq_self]
        using hP_const c
  have hproj : (K.orthogonalProjectionOnto f : Lp ℝ 2 ν) = Lp.const 2 ν (∫ x, f x ∂ν) := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hK_iff _).mpr ⟨_, rfl⟩) ?_
    intro w hw
    obtain ⟨c, rfl⟩ := (hK_iff w).mp hw
    rw [inner_sub_left, inner_const_right, inner_const_right]
    have hconst_int : ∫ x, (Lp.const 2 ν (∫ y, (f : X → ℝ) y ∂ν) : X → ℝ) x ∂ν =
        ∫ y, (f : X → ℝ) y ∂ν := by
      rw [integral_congr_ae (Lp.coeFn_const (p := 2) (μ := ν) (c := ∫ y, (f : X → ℝ) y ∂ν))]
      simp only [Function.const_apply, integral_const, probReal_univ, one_smul]
    rw [hconst_int, sub_self]
  have hiter : ∀ i : ℕ, (P : Lp ℝ 2 ν → Lp ℝ 2 ν)^[i] f = (P ^ i) f := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp]
  have hmean := P.tendsto_birkhoffAverage_orthogonalProjection hP_norm f
  rw [hproj] at hmean
  refine hmean.congr fun m ↦ ?_
  simp only [birkhoffAverage, birkhoffSum, id_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hiter i

/-- Chebyshev transfer from an $L^2$ approximation bound `‖hLp - Lp.const 2 ν c‖ ≤ ε * √ε` to a
measurable set of probability at least `1 - ENNReal.ofReal ε` on which `|h x - c| ≤ ε`. -/
private lemma exists_measurableSet_abs_sub_le_of_norm_sub_le {ν : Measure X}
    [IsProbabilityMeasure ν] {h : X → ℝ} (hh : Measurable h) {hLp : Lp ℝ 2 ν}
    (hhLp : ⇑hLp =ᵐ[ν] h) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hnorm : ‖hLp - Lp.const 2 ν c‖ ≤ ε * Real.sqrt ε) :
    ∃ X' : Set X, MeasurableSet X' ∧ 1 - ENNReal.ofReal ε ≤ ν X' ∧
      ∀ x ∈ X', |h x - c| ≤ ε := by
  let X' : Set X := {x : X | |h x - c| ≤ ε}
  have hX'm : MeasurableSet X' :=
    measurableSet_le (continuous_abs.measurable.comp (hh.sub measurable_const)) measurable_const
  refine ⟨X', hX'm, ?_, fun _ hx ↦ hx⟩
  have hsub : X'ᶜ ⊆ {x : X | ENNReal.ofReal ε ≤ ‖h x - c‖ₑ} := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, X'] at hx
    simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx.le
  have hcheb :=
    mul_meas_ge_le_pow_eLpNorm' ν (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      (f := fun x ↦ h x - c) (ENNReal.ofReal ε)
  have hae : (fun x ↦ h x - c) =ᵐ[ν] ⇑(hLp - Lp.const 2 ν c) := by
    filter_upwards [hhLp, Lp.coeFn_sub hLp (Lp.const 2 ν c),
      Lp.coeFn_const (p := 2) (μ := ν) (c := c)] with x h1 h2 h3
    rw [h2, Pi.sub_apply, h1, h3, Function.const_apply]
  have heLp : eLpNorm (fun x ↦ h x - c) 2 ν = ENNReal.ofReal ‖hLp - Lp.const 2 ν c‖ := by
    rw [eLpNorm_congr_ae hae, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [heLp, htwo, ENNReal.rpow_two, ENNReal.rpow_two] at hcheb
  have hcompl : ν X'ᶜ ≤ ENNReal.ofReal ε := by
    have hmul :
        ENNReal.ofReal ε ^ 2 * ν X'ᶜ ≤ ENNReal.ofReal ε ^ 2 * ENNReal.ofReal ε := by
      calc ENNReal.ofReal ε ^ 2 * ν X'ᶜ
          ≤ ENNReal.ofReal ε ^ 2 * ν {x : X | ENNReal.ofReal ε ≤ ‖h x - c‖ₑ} := by gcongr
        _ ≤ ENNReal.ofReal ‖hLp - Lp.const 2 ν c‖ ^ 2 := hcheb
        _ ≤ ENNReal.ofReal (ε * Real.sqrt ε) ^ 2 := by gcongr
        _ = ENNReal.ofReal ((ε * Real.sqrt ε) ^ 2) := by
            rw [sq, sq, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (ε ^ 2 * ε) := by rw [mul_pow, Real.sq_sqrt hε.le]
        _ = ENNReal.ofReal ε ^ 2 * ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_mul (sq_nonneg ε), sq, ENNReal.ofReal_mul hε.le, ← sq]
    exact (ENNReal.mul_le_mul_iff_right
      (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hε).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp hmul
  refine tsub_le_iff_right.mpr ?_
  calc (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
    _ = ν X' + ν X'ᶜ := (measure_add_measure_compl hX'm).symm
    _ ≤ ν X' + ENNReal.ofReal ε := add_le_add_right hcompl _

/-- **Kakutani's $L^2$ Random Ergodic Theorem**: for an ergodic probability-measure-preserving
group action $G \curvearrowright (X, \nu)$ and a finitely supported symmetric probability
distribution $\mu \in \mathbb{R}[G]$ whose support generates $G$, the $L^2$ Cesàro averages of
iterates of `markovAvgOp μ ν` converge to the constant function $\int f \, d\nu$. -/
theorem tendsto_cesaro_markovAvgOp_L2 {ν : Measure X} [IsProbabilityMeasure ν]
    [ErgodicSMul G X ν] {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) (f : Lp ℝ 2 ν) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (markovAvgOp μ ν ^ i) f) atTop
      (𝓝 (Lp.const 2 ν (∫ x, f x ∂ν))) :=
  tendsto_cesaro_of_ergodic_contraction (markovAvgOp μ ν)
    (norm_markovAvgOp_le_one ν hμ)
    (markovAvgOp_const hμ)
    (fun u hu g ↦ (markovAvgOp_eq_self_iff hμ u).mp hu g (hgen.symm ▸ Subgroup.mem_top g))
    f

/-- **Kakutani's Random Ergodic Approximation** for finitely supported symmetric generating random
walks: for any measurable $f \in L^2(X, \nu)$ and $\varepsilon > 0$, there exist $m \ge 1$ and a
measurable set $X' \subseteq X$ with $\nu(X') \ge 1 - \varepsilon$ on which the $m$-step Cesàro
random ergodic average of $f$ is within $\varepsilon$ of $\int_X f \, d\nu$. -/
theorem exists_cesaroRandomAvg_close_of_ergodic {ν : Measure X} [IsProbabilityMeasure ν]
    [ErgodicSMul G X ν] {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_Lp : MemLp f 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, 1 ≤ m ∧ ∃ X' : Set X, MeasurableSet X' ∧ 1 - ENNReal.ofReal ε ≤ ν X' ∧
      ∀ x ∈ X', |cesaroRandomAvg μ m f x - ∫ y, f y ∂ν| ≤ ε := by
  have hδ : 0 < ε * Real.sqrt ε := mul_pos hε (Real.sqrt_pos.mpr hε)
  have htend := tendsto_cesaro_markovAvgOp_L2 hμ hgen (hf_Lp.toLp f)
  rw [integral_congr_ae hf_Lp.coeFn_toLp] at htend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε * Real.sqrt ε) hδ
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hdist := hN (max N 1) (le_max_left N 1)
  rw [dist_eq_norm] at hdist
  exact exists_measurableSet_abs_sub_le_of_norm_sub_le
    (measurable_cesaroRandomAvg μ (max N 1) hf_meas)
    (coeFn_cesaro_markovAvgOp_toLp μ (max N 1) hf_Lp)
    (∫ y, f y ∂ν) hε hdist.le

end KakutaniL2Ergodic

/-! ### 4. Countable-group finite-support ergodic approximation -/

section CountableGroupHelpers

private lemma exists_fullSupport_symmetric_prob {G : Type*} [Group G] [Countable G] :
    ∃ p : G → ℝ, (∀ g : G, 0 < p g) ∧ (∀ g : G, p g⁻¹ = p g) ∧
      Summable p ∧ ∑' g : G, p g = 1 := by
  obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat G
  let w0 : G → ℝ := fun g ↦ (1 / 2 : ℝ) ^ (φ g + 1)
  have hw0_pos : ∀ g : G, 0 < w0 g := fun g ↦ by positivity
  have hw0_sum : Summable w0 :=
    (summable_geometric_two.comp_injective fun _ _ h ↦ Nat.succ.inj h).comp_injective hφ
  let w : G → ℝ := fun g ↦ w0 g + w0 g⁻¹
  have hw_pos : ∀ g : G, 0 < w g := fun g ↦ add_pos (hw0_pos g) (hw0_pos g⁻¹)
  have hw_symm : ∀ g : G, w g⁻¹ = w g := fun g ↦ by simp only [w, inv_inv, add_comm]
  have hw_sum : Summable w := hw0_sum.add (hw0_sum.comp_injective inv_injective)
  let Z : ℝ := ∑' g : G, w g
  have hZ_pos : 0 < Z :=
    lt_of_lt_of_le (hw_pos 1) (hw_sum.le_tsum (1 : G) fun g _ ↦ (hw_pos g).le)
  refine ⟨fun g ↦ Z⁻¹ * w g, fun g ↦ mul_pos (inv_pos.mpr hZ_pos) (hw_pos g),
    fun g ↦ by dsimp only; rw [hw_symm], hw_sum.mul_left Z⁻¹, ?_⟩
  rw [tsum_mul_left, inv_mul_cancel₀ hZ_pos.ne']

private lemma isSymmetricProb_cesaro {G : Type*} [Group G] {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, μ ^ i).IsSymmetricProb := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have hcoeff (g : G) :
      ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, μ ^ i).coeff g =
        (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (μ ^ i).coeff g := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum]
    simpa only [Finsupp.applyAddHom_apply] using
      congrArg ((m : ℝ)⁻¹ * ·) (map_sum (Finsupp.applyAddHom g : (G →₀ ℝ) →+ ℝ)
        (fun i ↦ (μ ^ i).coeff) (Finset.range m))
  refine MonoidAlgebra.isSymmetricProb_iff.mpr ⟨fun g ↦ ?_, ?_, fun g ↦ ?_⟩
  · rw [hcoeff]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun i _ ↦ (hμ.pow i).coeff_nonneg g)
  · change ∑ g ∈ ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, μ ^ i).coeff.support,
      ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, μ ^ i).coeff g = 1
    let S : Finset G := (Finset.range m).biUnion fun i ↦ (μ ^ i).coeff.support
    have hsub : ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, μ ^ i).coeff.support ⊆ S := by
      intro g hg
      rw [Finsupp.mem_support_iff, hcoeff] at hg
      have hne : ∑ i ∈ Finset.range m, (μ ^ i).coeff g ≠ 0 := right_ne_zero_of_mul hg
      obtain ⟨i, hi, hgi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr hgi⟩
    rw [Finset.sum_subset hsub fun g _ hg ↦ Finsupp.notMem_support_iff.mp hg]
    simp_rw [hcoeff]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.range m, ∑ g ∈ S, (μ ^ i).coeff g = 1 := fun i hi ↦ by
      rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ hi) fun g _ hg ↦
        Finsupp.notMem_support_iff.mp hg]
      exact (hμ.pow i).sum_support_coeff
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hm0]
  · rw [hcoeff, hcoeff]
    exact congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ (hμ.pow i).coeff_inv g)

private lemma opNorm_pow_sub_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (i : ℕ) :
    ‖A ^ i - B ^ i‖ ≤ (i : ℝ) * ‖A - B‖ := by
  have hBpow : ∀ k : ℕ, ‖B ^ k‖ ≤ 1 := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le B (B ^ k)).trans
        ((mul_le_mul hB ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  induction i with
  | zero => simp
  | succ i ih =>
    have hsplit : A ^ (i + 1) - B ^ (i + 1) = A * (A ^ i - B ^ i) + (A - B) * B ^ i := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul, sub_add_sub_cancel]
    rw [hsplit]
    calc ‖A * (A ^ i - B ^ i) + (A - B) * B ^ i‖
        ≤ ‖A * (A ^ i - B ^ i)‖ + ‖(A - B) * B ^ i‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖A ^ i - B ^ i‖ + ‖A - B‖ * ‖B ^ i‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 * ((i : ℝ) * ‖A - B‖) + ‖A - B‖ * 1 :=
          add_le_add (mul_le_mul hA ih (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (hBpow i) (norm_nonneg _))
      _ = ((i + 1 : ℕ) : ℝ) * ‖A - B‖ := by push_cast; ring

private lemma norm_cesaro_sub_cesaro_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {m : ℕ} (hm : 1 ≤ m) (v : E) :
    ‖(m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (A ^ i) v -
        (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (B ^ i) v‖ ≤ (m : ℝ) * ‖A - B‖ * ‖v‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm))
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  calc (m : ℝ)⁻¹ * ‖∑ i ∈ Finset.range m, ((A ^ i) v - (B ^ i) v)‖
      ≤ (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, ‖(A ^ i - B ^ i) v‖ := by
        gcongr
        simpa only [sub_apply] using norm_sum_le (Finset.range m) fun i ↦ (A ^ i - B ^ i) v
    _ ≤ (m : ℝ)⁻¹ * ∑ _ ∈ Finset.range m, (m : ℝ) * ‖A - B‖ * ‖v‖ := by
        gcongr with i hi
        have him : (i : ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
        calc ‖(A ^ i - B ^ i) v‖ ≤ ‖A ^ i - B ^ i‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
          _ ≤ ((i : ℝ) * ‖A - B‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (opNorm_pow_sub_pow_le hA hB i) (norm_nonneg v)
          _ ≤ (m : ℝ) * ‖A - B‖ * ‖v‖ := by gcongr
    _ = (m : ℝ) * ‖A - B‖ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hm_pos.ne', one_mul]

private lemma summable_smul_koopman {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] {ν : Measure X} [SMulInvariantMeasure G X ν]
    {p : G → ℝ} (hp_nonneg : ∀ g, 0 ≤ p g) (hp_sum : Summable p) :
    Summable (fun g : G ↦ p g • koopmanMonoidHom ν g) :=
  Summable.of_norm_bounded hp_sum fun g ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hp_nonneg g)]
    exact mul_le_of_le_one_right (hp_nonneg g) (norm_koopmanMonoidHom_le ν g)

private noncomputable def infMarkovOp {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (ν : Measure X) [SMulInvariantMeasure G X ν] (p : G → ℝ) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  ∑' g : G, p g • koopmanMonoidHom ν g

private lemma infMarkovOp_apply {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] {ν : Measure X} [SMulInvariantMeasure G X ν]
    {p : G → ℝ} (hp_nonneg : ∀ g, 0 ≤ p g) (hp_sum : Summable p) (u : Lp ℝ 2 ν) :
    infMarkovOp ν p u = ∑' g : G, p g • koopmanMonoidHom ν g u := by
  simpa only [infMarkovOp, ContinuousLinearMap.apply_apply, smul_apply] using
    (ContinuousLinearMap.apply ℝ (Lp ℝ 2 ν) u).map_tsum (summable_smul_koopman hp_nonneg hp_sum)

private lemma norm_infMarkovOp_le_one {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] {ν : Measure X} [SMulInvariantMeasure G X ν]
    {p : G → ℝ} (hp_nonneg : ∀ g, 0 ≤ p g) (hp_sum : Summable p) (hp_tsum : ∑' g, p g = 1) :
    ‖infMarkovOp ν p‖ ≤ 1 := by
  have hle (g : G) : ‖p g • koopmanMonoidHom ν g‖ ≤ p g := by
    rw [norm_smul, Real.norm_of_nonneg (hp_nonneg g)]
    exact mul_le_of_le_one_right (hp_nonneg g) (norm_koopmanMonoidHom_le ν g)
  have hnorm_sum := hp_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hle hp_sum).trans_eq hp_tsum)

private lemma infMarkovOp_const {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] {ν : Measure X} [IsFiniteMeasure ν] [SMulInvariantMeasure G X ν]
    {p : G → ℝ} (hp_nonneg : ∀ g, 0 ≤ p g) (hp_sum : Summable p) (hp_tsum : ∑' g, p g = 1)
    (c : ℝ) :
    infMarkovOp ν p (Lp.const 2 ν c) = Lp.const 2 ν c := by
  rw [infMarkovOp_apply hp_nonneg hp_sum]
  simp_rw [koopmanMonoidHom_apply, compMeasurePreserving_smul_const]
  have hhas := (hp_tsum ▸ hp_sum.hasSum).smul_const (Lp.const 2 ν c)
  rw [one_smul] at hhas
  exact hhas.tsum_eq

private lemma eq_of_infMarkovOp_eq_self {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {ν : Measure X} [SMulInvariantMeasure G X ν]
    {p : G → ℝ} (hp_pos : ∀ g, 0 < p g) (hp_sum : Summable p) (hp_tsum : ∑' g, p g = 1)
    {u : Lp ℝ 2 ν} (hu : infMarkovOp ν p u = u) (g : G) :
    Lp.compMeasurePreserving (g⁻¹ • ·) (measurePreserving_smul g⁻¹ ν) u = u := by
  have hp_nonneg : ∀ x, 0 ≤ p x := fun x ↦ (hp_pos x).le
  have hUnorm (x : G) : ‖koopmanMonoidHom ν x u‖ = ‖u‖ := Lp.norm_compMeasurePreserving u _
  have hsum_u : Summable (fun x : G ↦ p x • koopmanMonoidHom ν x u) :=
    Summable.of_norm_bounded (hp_sum.mul_right ‖u‖) fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hp_nonneg x), hUnorm]
  have hinner : ⟪u, infMarkovOp ν p u⟫_ℝ = ∑' x : G, p x * ⟪u, koopmanMonoidHom ν x u⟫_ℝ := by
    rw [infMarkovOp_apply hp_nonneg hp_sum]
    simpa only [innerSL_apply_apply, real_inner_smul_right] using (innerSL ℝ u).map_tsum hsum_u
  have hdisp (x : G) : p x * ‖koopmanMonoidHom ν x u - u‖ ^ 2 =
      p x * (2 * ‖u‖ ^ 2) - 2 * (p x * ⟪u, koopmanMonoidHom ν x u⟫_ℝ) := by
    rw [norm_sub_sq_real, hUnorm, real_inner_comm]; ring
  have hs_const : Summable (fun x : G ↦ p x * (2 * ‖u‖ ^ 2)) := hp_sum.mul_right _
  have hs_inn : Summable (fun x : G ↦ p x * ⟪u, koopmanMonoidHom ν x u⟫_ℝ) :=
    Summable.of_norm_bounded (hp_sum.mul_right (‖u‖ * ‖u‖)) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp_pos x)]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm u (koopmanMonoidHom ν x u)).trans_eq (by rw [hUnorm]))
        (hp_nonneg x)
  have hs_dir : Summable (fun x : G ↦ p x * ‖koopmanMonoidHom ν x u - u‖ ^ 2) := by
    simpa only [hdisp] using hs_const.sub (hs_inn.mul_left 2)
  have hdir_zero : ∑' x : G, p x * ‖koopmanMonoidHom ν x u - u‖ ^ 2 = 0 := by
    calc ∑' x : G, p x * ‖koopmanMonoidHom ν x u - u‖ ^ 2
        = (∑' x : G, p x * (2 * ‖u‖ ^ 2)) -
            (∑' x : G, 2 * (p x * ⟪u, koopmanMonoidHom ν x u⟫_ℝ)) := by
          rw [← hs_const.tsum_sub (hs_inn.mul_left 2)]; exact tsum_congr hdisp
      _ = (∑' x : G, p x) * (2 * ‖u‖ ^ 2) - 2 * ∑' x : G, p x * ⟪u, koopmanMonoidHom ν x u⟫_ℝ := by
          rw [tsum_mul_right, tsum_mul_left]
      _ = 2 * ‖u‖ ^ 2 - 2 * ⟪u, infMarkovOp ν p u⟫_ℝ := by rw [hp_tsum, one_mul, ← hinner]
      _ = 0 := by rw [hu, real_inner_self_eq_norm_sq, sub_self]
  have hterm : p g * ‖koopmanMonoidHom ν g u - u‖ ^ 2 = 0 :=
    le_antisymm (hdir_zero ▸ hs_dir.le_tsum g fun x _ ↦ mul_nonneg (hp_nonneg x) (sq_nonneg _))
      (mul_nonneg (hp_nonneg g) (sq_nonneg _))
  rcases mul_eq_zero.mp hterm with hp0 | hnorm0
  · exact absurd hp0 (hp_pos g).ne'
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

private lemma exists_truncation_markovAvgOp_close {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {ν : Measure X} [SMulInvariantMeasure G X ν]
    {p : G → ℝ} (hp_pos : ∀ g, 0 < p g) (hp_symm : ∀ g, p g⁻¹ = p g) (hp_sum : Summable p)
    (hp_tsum : ∑' g, p g = 1) {η : ℝ} (hη : 0 < η) :
    ∃ μ : ℝ[G], μ.IsSymmetricProb ∧ ‖markovAvgOp μ ν - infMarkovOp ν p‖ < η := by
  classical
  have hP_sum := summable_smul_koopman (ν := ν) (fun g ↦ (hp_pos g).le) hp_sum
  -- Step 1: Build a finite symmetric support `F` capturing at least `1 - η / 2` of `p`.
  have hhas : Tendsto (fun s : Finset G ↦ ∑ g ∈ s, p g) atTop (𝓝 1) := hp_tsum ▸ hp_sum.hasSum
  obtain ⟨F₀, hF₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hhas).1 (1 - η / 2) (by linarith))
  let F : Finset G := insert (1 : G) (F₀ ∪ F₀.image Inv.inv)
  have hF₀_sub : F₀ ⊆ F := fun g hg ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  have h1F : (1 : G) ∈ F := Finset.mem_insert_self 1 _
  have hF_symm : ∀ g : G, g⁻¹ ∈ F ↔ g ∈ F := by
    have hdir : ∀ g ∈ F, g⁻¹ ∈ F := fun g hg ↦ by
      rcases Finset.mem_insert.mp hg with rfl | hmem
      · simpa using h1F
      · rcases Finset.mem_union.mp hmem with h0 | himg
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h0))
        · rcases Finset.mem_image.mp himg with ⟨h, hh0, rfl⟩
          rw [inv_inv]; exact hF₀_sub hh0
    exact fun g ↦ ⟨fun h ↦ inv_inv g ▸ hdir g⁻¹ h, hdir g⟩
  let c : ℝ := ∑ g ∈ F, p g
  have hc_pos : 0 < c :=
    lt_of_lt_of_le (hp_pos 1) (Finset.single_le_sum (fun g _ ↦ (hp_pos g).le) h1F)
  have hc_le_one : c ≤ 1 := hp_tsum ▸ hp_sum.sum_le_tsum F fun g _ ↦ (hp_pos g).le
  have h1mc : 1 - c < η / 2 := by
    have hle : ∑ g ∈ F₀, p g ≤ c :=
      Finset.sum_le_sum_of_subset_of_nonneg hF₀_sub fun g _ _ ↦ (hp_pos g).le
    linarith [hF₀ F₀ le_rfl]
  -- Step 2: Define the normalized truncation `μ` on `F` and check `IsSymmetricProb`.
  let μ : ℝ[G] := c⁻¹ • ∑ g ∈ F, MonoidAlgebra.single g (p g)
  have hμ_coeff (g : G) : μ.coeff g = if g ∈ F then c⁻¹ * p g else 0 := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum]
    have hsum := map_sum (Finsupp.applyAddHom g : (G →₀ ℝ) →+ ℝ)
      (fun x ↦ (MonoidAlgebra.single x (p x)).coeff) F
    simp only [Finsupp.applyAddHom_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finset.sum_ite_eq'] at hsum ⊢
    rw [hsum, mul_ite, mul_zero]
  have hμ_supp : μ.coeff.support = F := by
    ext g; by_cases hg : g ∈ F <;>
      simp [Finsupp.mem_support_iff, hμ_coeff, hg, (mul_pos (inv_pos.mpr hc_pos) (hp_pos g)).ne']
  have hμ_prob : μ.IsSymmetricProb := by
    refine MonoidAlgebra.isSymmetricProb_iff.mpr ⟨fun g ↦ ?_, ?_, fun g ↦ ?_⟩
    · rw [hμ_coeff]; split_ifs
      · exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (hp_pos g).le
      · exact le_rfl
    · change ∑ g ∈ μ.coeff.support, μ.coeff g = 1
      calc ∑ g ∈ μ.coeff.support, μ.coeff g = ∑ g ∈ F, c⁻¹ * p g := by
            rw [hμ_supp]; exact Finset.sum_congr rfl fun g hg ↦ by simp [hμ_coeff, hg]
        _ = c⁻¹ * c := (Finset.mul_sum _ _ _).symm
        _ = 1 := inv_mul_cancel₀ hc_pos.ne'
    · simp only [hμ_coeff, hF_symm, hp_symm]
  refine ⟨μ, hμ_prob, ?_⟩
  -- Step 3: Bound `‖markovAvgOp μ ν - infMarkovOp ν p‖` by the `ℓ¹` mass `2 * (1 - c) < η`.
  let qF : G → ℝ := fun g ↦ if g ∈ F then c⁻¹ * p g else 0
  have hM_eq : markovAvgOp μ ν = ∑' g : G, qF g • koopmanMonoidHom ν g := by
    rw [tsum_eq_sum (s := F) fun g hg ↦ by
        dsimp only [qF]; rw [ite_eq_right hg]; exact zero_smul ℝ (koopmanMonoidHom ν g),
      markovAvgOp_def, hμ_supp]
    exact Finset.sum_congr rfl fun g hg ↦ by simp [hμ_coeff, qF, hg, koopmanMonoidHom]
  have hqF_sum : Summable (fun g : G ↦ qF g • koopmanMonoidHom ν g) :=
    summable_of_ne_finset_zero (s := F) fun g hg ↦ by
      dsimp only [qF]; rw [ite_eq_right hg]; exact zero_smul ℝ (koopmanMonoidHom ν g)
  have habs_eq (g : G) :
      |qF g - p g| = (if g ∈ F then (c⁻¹ - 1) * p g else 0) + (if g ∉ F then p g else 0) := by
    by_cases hg : g ∈ F
    · have hnn : 0 ≤ (c⁻¹ - 1) * p g :=
        mul_nonneg (sub_nonneg.mpr ((one_le_inv₀ hc_pos).mpr hc_le_one)) (hp_pos g).le
      have hsub : qF g - p g = (c⁻¹ - 1) * p g := by simp only [qF, hg, ↓reduceIte]; ring
      rw [hsub, abs_of_nonneg hnn]; simp [hg]
    · simp [qF, hg, abs_of_pos (hp_pos g)]
  have hs1 : Summable (fun g : G ↦ if g ∈ F then (c⁻¹ - 1) * p g else 0) :=
    summable_of_ne_finset_zero (s := F) fun g hg ↦ by simp [hg]
  have hs2 : Summable (fun g : G ↦ if g ∉ F then p g else 0) :=
    hp_sum.of_nonneg_of_le (fun g ↦ by split_ifs <;> [exact le_rfl; exact (hp_pos g).le])
      fun g ↦ by split_ifs <;> [exact (hp_pos g).le; exact le_rfl]
  have habs_sum : Summable (fun g : G ↦ |qF g - p g|) := by simpa only [habs_eq] using hs1.add hs2
  have hnorm_le (g : G) : ‖(qF g - p g) • koopmanMonoidHom ν g‖ ≤ |qF g - p g| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_koopmanMonoidHom_le ν g)
  have hnorm_sum := habs_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
  have ht1 : (∑' g : G, if g ∈ F then (c⁻¹ - 1) * p g else 0) = 1 - c := by
    calc (∑' g : G, if g ∈ F then (c⁻¹ - 1) * p g else 0)
        = ∑ g ∈ F, (if g ∈ F then (c⁻¹ - 1) * p g else 0) := tsum_eq_sum fun g hg ↦ by simp [hg]
      _ = ∑ g ∈ F, (c⁻¹ - 1) * p g := Finset.sum_congr rfl fun g hg ↦ by simp [hg]
      _ = (c⁻¹ - 1) * c := (Finset.mul_sum _ _ _).symm
      _ = 1 - c := by rw [sub_mul, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have ht2 : (∑' g : G, if g ∉ F then p g else 0) = 1 - c := by
    have hfin : Summable (fun g : G ↦ if g ∈ F then p g else 0) :=
      summable_of_ne_finset_zero (s := F) fun g hg ↦ by simp [hg]
    have htot : (∑' g : G, p g) =
        (∑' g : G, if g ∈ F then p g else 0) + (∑' g : G, if g ∉ F then p g else 0) := by
      rw [← hfin.tsum_add hs2]; exact tsum_congr fun g ↦ by by_cases hg : g ∈ F <;> simp [hg]
    have hpart : (∑' g : G, if g ∈ F then p g else 0) = c := by
      rw [tsum_eq_sum (s := F) fun g hg ↦ by simp [hg]]
      exact Finset.sum_congr rfl fun g hg ↦ by simp [hg]
    linarith [hp_tsum]
  calc ‖markovAvgOp μ ν - infMarkovOp ν p‖
      = ‖∑' g : G, (qF g - p g) • koopmanMonoidHom ν g‖ := by
        rw [hM_eq, infMarkovOp, ← hqF_sum.tsum_sub hP_sum]
        exact congrArg norm (tsum_congr fun g ↦ (sub_smul _ _ _).symm)
    _ ≤ ∑' g : G, ‖(qF g - p g) • koopmanMonoidHom ν g‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' g : G, |qF g - p g| := hnorm_sum.tsum_le_tsum hnorm_le habs_sum
    _ = (∑' g : G, if g ∈ F then (c⁻¹ - 1) * p g else 0) +
          (∑' g : G, if g ∉ F then p g else 0) := by
        rw [← hs1.tsum_add hs2]; exact tsum_congr habs_eq
    _ = 2 * (1 - c) := by rw [ht1, ht2]; ring
    _ < η := by linarith

end CountableGroupHelpers

section CountableGroupApproximation

/-- **General Countable-Group Finite-Support Random Ergodic Approximation**: for any countable
group $G$ acting ergodically by probability-measure-preserving transformations on $(X, \nu)$, any
measurable $f \in L^2(X, \nu)$, and any $\varepsilon > 0$, there exist a finitely supported
symmetric probability distribution $q \in \mathbb{R}[G]$ and a measurable set $X' \subseteq X$
with $\nu(X') \ge 1 - \varepsilon$ such that
$\bigl\lvert \sum_{g \in \mathrm{supp}(q)} q(g)\, f(g^{-1} \cdot x) - \int_X f \, d\nu \bigr\rvert
\le \varepsilon$ for all $x \in X'$. -/
theorem exists_finset_prob_avg_close_of_ergodic (G : Type*) {X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    {ν : Measure X} [IsProbabilityMeasure ν] [ErgodicSMul G X ν]
    {f : X → ℝ} (hf_meas : Measurable f) (hf_Lp : MemLp f 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ[G], q.IsSymmetricProb ∧
      ∃ X' : Set X, MeasurableSet X' ∧ 1 - ENNReal.ofReal ε ≤ ν X' ∧
        ∀ x ∈ X', |(∑ g ∈ q.coeff.support, q.coeff g * f (g⁻¹ • x)) - ∫ y, f y ∂ν| ≤ ε := by
  -- Step 1: Apply mean ergodic convergence to a full-support infinite-sum Markov operator `P`.
  obtain ⟨p, hp_pos, hp_symm, hp_sum, hp_tsum⟩ := exists_fullSupport_symmetric_prob (G := G)
  have hp_nonneg : ∀ g, 0 ≤ p g := fun g ↦ (hp_pos g).le
  let P : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := infMarkovOp ν p
  have hP_norm : ‖P‖ ≤ 1 := norm_infMarkovOp_le_one hp_nonneg hp_sum hp_tsum
  let fLp : Lp ℝ 2 ν := hf_Lp.toLp f
  have htend := tendsto_cesaro_of_ergodic_contraction P hP_norm
    (infMarkovOp_const hp_nonneg hp_sum hp_tsum)
    (fun u hu ↦ eq_of_infMarkovOp_eq_self hp_pos hp_sum hp_tsum hu) fLp
  rw [integral_congr_ae hf_Lp.coeFn_toLp] at htend
  let δ : ℝ := ε * Real.sqrt ε
  have hδ : 0 < δ := mul_pos hε (Real.sqrt_pos.mpr hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ)
  let m : ℕ := max N 1
  have hm : 1 ≤ m := le_max_right N 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm))
  have hP_close :
      ‖(m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (P ^ i) fLp - Lp.const 2 ν (∫ y, f y ∂ν)‖ < δ / 2 := by
    have h := hN m (le_max_left N 1); rwa [dist_eq_norm] at h
  -- Step 2: Truncate `p` to a finitely supported symmetric probability `μF` close in operator norm.
  have hdenom_pos : 0 < (m : ℝ) * (‖fLp‖ + 1) := mul_pos hm_pos (by linarith [norm_nonneg fLp])
  obtain ⟨μF, hμF_prob, hμF_close⟩ :=
    exists_truncation_markovAvgOp_close (ν := ν) hp_pos hp_symm hp_sum hp_tsum
      (div_pos (half_pos hδ) hdenom_pos)
  have hces_close :
      ‖(m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (markovAvgOp μF ν ^ i) fLp -
          (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (P ^ i) fLp‖ < δ / 2 := by
    calc ‖(m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (markovAvgOp μF ν ^ i) fLp -
            (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (P ^ i) fLp‖
        ≤ (m : ℝ) * ‖markovAvgOp μF ν - P‖ * ‖fLp‖ :=
          norm_cesaro_sub_cesaro_le (norm_markovAvgOp_le_one ν hμF_prob) hP_norm hm fLp
      _ ≤ ‖markovAvgOp μF ν - P‖ * ((m : ℝ) * (‖fLp‖ + 1)) := by
          have : ‖fLp‖ ≤ ‖fLp‖ + 1 := by linarith
          calc (m : ℝ) * ‖markovAvgOp μF ν - P‖ * ‖fLp‖
              ≤ (m : ℝ) * ‖markovAvgOp μF ν - P‖ * (‖fLp‖ + 1) := by gcongr
            _ = ‖markovAvgOp μF ν - P‖ * ((m : ℝ) * (‖fLp‖ + 1)) := by ring
      _ < (δ / 2 / ((m : ℝ) * (‖fLp‖ + 1))) * ((m : ℝ) * (‖fLp‖ + 1)) :=
          mul_lt_mul_of_pos_right hμF_close hdenom_pos
      _ = δ / 2 := div_mul_cancel₀ _ hdenom_pos.ne'
  -- Step 3: Form the Cesàro distribution `q` and transfer the `L²` bound via Chebyshev's lemma.
  let q : ℝ[G] := (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, μF ^ i
  have hq_op :
      markovAvgOp q ν fLp = (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (markovAvgOp μF ν ^ i) fLp := by
    simp only [q, markovAvgOp_smul, markovAvgOp_finset_sum, smul_apply, sum_apply, markovAvgOp_pow]
  have hq_norm : ‖markovAvgOp q ν fLp - Lp.const 2 ν (∫ y, f y ∂ν)‖ ≤ δ := by
    rw [hq_op, ← sub_add_sub_cancel _ ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (P ^ i) fLp)]
    exact (norm_add_le _ _).trans ((add_le_add hces_close.le hP_close.le).trans_eq (add_halves δ))
  have hq_meas : Measurable (fun x ↦ ∑ g ∈ q.coeff.support, q.coeff g * f (g⁻¹ • x)) :=
    Finset.measurable_sum _ fun g _ ↦ (hf_meas.comp (measurable_const_smul g⁻¹)).const_mul _
  have hq_ae :
      ⇑(markovAvgOp q ν fLp) =ᵐ[ν] fun x ↦ ∑ g ∈ q.coeff.support, q.coeff g * f (g⁻¹ • x) := by
    have hall := (ae_ball_iff q.coeff.support.countable_toSet).mpr fun g _ ↦
      (measurePreserving_smul g⁻¹ ν).quasiMeasurePreserving.ae_eq_comp hf_Lp.coeFn_toLp
    filter_upwards [coeFn_markovAvgOp_apply q fLp, hall] with x hx hfg
    rw [hx]; exact Finset.sum_congr rfl fun g hg ↦ congrArg (q.coeff g * ·) (hfg g hg)
  exact ⟨q, isSymmetricProb_cesaro hμF_prob hm,
    exists_measurableSet_abs_sub_le_of_norm_sub_le hq_meas hq_ae (∫ y, f y ∂ν) hε hq_norm⟩

end CountableGroupApproximation

/-! ### 5. `[Nontrivial]` witnesses and hypothesis sharpness -/

section NontrivialWitnesses

private noncomputable def uniformBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_uniformBool : IsProbabilityMeasure uniformBool := by
  refine ⟨?_⟩
  rw [uniformBool, _root_.smul_apply, _root_.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma uniformBool_singleton (b : Bool) : uniformBool {b} = (2⁻¹ : ℝ≥0∞) := by
  cases b <;> simp [uniformBool]

private lemma ae_eq_iff_eq_uniformBool {α : Type*} {f g : Bool → α} :
    f =ᵐ[uniformBool] g ↔ f = g := by
  constructor
  · intro h
    funext b
    by_contra hne
    have hle : uniformBool {b} ≤ uniformBool {x : Bool | f x ≠ g x} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [uniformBool_singleton, ae_iff.mp h] at hle
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top (le_antisymm hle zero_le)
  · rintro rfl; exact EventuallyEq.rfl

@[instance_reducible]
private def boolSwapAction : MulAction (Multiplicative (ZMod 2)) Bool where
  smul g b := if Multiplicative.toAdd g = 0 then b else !b
  one_smul b := by
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then b else !b) = b
    simp
  mul_smul g h b := by
    change (if Multiplicative.toAdd g + Multiplicative.toAdd h = 0 then b else !b) =
      if Multiplicative.toAdd g = 0 then
        (if Multiplicative.toAdd h = 0 then b else !b)
      else !(if Multiplicative.toAdd h = 0 then b else !b)
    generalize Multiplicative.toAdd g = x
    generalize Multiplicative.toAdd h = y
    fin_cases x <;> fin_cases y <;> cases b <;> decide

private lemma zmod2_toAdd_eq_zero_or_one (g : Multiplicative (ZMod 2)) :
    Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
  generalize Multiplicative.toAdd g = x
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma smulInvariantMeasure_boolSwapAction :
    @SMulInvariantMeasure (Multiplicative (ZMod 2)) Bool boolSwapAction.toSMul _ uniformBool := by
  let _ : MulAction (Multiplicative (ZMod 2)) Bool := boolSwapAction
  refine ⟨fun g s _ ↦ ?_⟩
  rcases zmod2_toAdd_eq_zero_or_one g with h0 | h1
  · have hpre : (g • ·) ⁻¹' s = s := by
      ext b; change (if Multiplicative.toAdd g = 0 then b else !b) ∈ s ↔ b ∈ s; simp [h0]
    rw [hpre]
  · have hpre : (g • ·) ⁻¹' s = Bool.not ⁻¹' s := by
      ext b; change (if Multiplicative.toAdd g = 0 then b else !b) ∈ s ↔ (!b) ∈ s; simp [h1]
    rw [hpre]
    simp only [uniformBool, _root_.smul_apply, _root_.add_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    congr 1
    rw [add_comm]
    congr 1

private lemma ergodicSMul_boolSwapAction :
    @ErgodicSMul (Multiplicative (ZMod 2)) Bool boolSwapAction.toSMul _ uniformBool := by
  let _ : MulAction (Multiplicative (ZMod 2)) Bool := boolSwapAction
  have _ : SMulInvariantMeasure (Multiplicative (ZMod 2)) Bool uniformBool :=
    smulInvariantMeasure_boolSwapAction
  refine ⟨fun {s} _ hs ↦ ?_⟩
  have hpt : ∀ b : Bool, ((!b) ∈ s) = (b ∈ s) := by
    have hset : (fun b : Bool ↦ ((Multiplicative.ofAdd (1 : ZMod 2) • b) ∈ s)) =ᵐ[uniformBool]
        (fun b : Bool ↦ b ∈ s) :=
      Filter.Eventually.mono (hs (Multiplicative.ofAdd (1 : ZMod 2))) fun _ ↦ propext
    intro b
    have hact : Multiplicative.ofAdd (1 : ZMod 2) • b = !b := by
      cases b <;> decide
    rw [← hact]
    exact congrFun (ae_eq_iff_eq_uniformBool.mp hset) b
  have htf : (false ∈ s) = (true ∈ s) := hpt true
  by_cases ht : true ∈ s
  · have huniv : s = Set.univ := by ext b; cases b <;> simp [htf, ht]
    rw [eventuallyEmptyOrUniv_iff, huniv]; exact Or.inl (Eventually.of_forall fun _ ↦ trivial)
  · have hempty : s = ∅ := by ext b; cases b <;> simp [htf, ht]
    rw [eventuallyEmptyOrUniv_iff, hempty]; exact Or.inr (Eventually.of_forall fun _ ↦ id)

@[instance_reducible]
private def boolTrivAction : MulAction (Multiplicative (ZMod 2)) Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma isSymmetricProb_swapGen :
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℝ)).IsSymmetricProb := by
  classical
  set g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1_inv : g1⁻¹ = g1 := by decide
  refine MonoidAlgebra.isSymmetricProb_iff.mpr ⟨fun g ↦ ?_, by simp, fun g ↦ ?_⟩
  · rw [MonoidAlgebra.coeff_single]; by_cases h : g1 = g <;> simp [h]
  · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : g1 = g⁻¹ ↔ g1 = g := ⟨fun h ↦ by rw [← inv_inv g, ← h, hg1_inv],
      fun h ↦ by rw [← h, hg1_inv]⟩
    simp [hiff]

private lemma closure_support_swapGen :
    Subgroup.closure
      ((MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℝ)).coeff.support :
        Set (Multiplicative (ZMod 2))) = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true]
  rcases zmod2_toAdd_eq_zero_or_one g with h0 | h1'
  · have hg : g = 1 := by rw [← ofAdd_toAdd g, h0]; rfl
    rw [hg]; exact Subgroup.one_mem _
  · have hg : g = Multiplicative.ofAdd (1 : ZMod 2) := by rw [← ofAdd_toAdd g, h1']
    rw [hg]; exact Subgroup.subset_closure (by simp)

private def boolIndicatorTrue : Bool → ℝ := fun b ↦ if b then 1 else 0

private lemma memLp_boolIndicatorTrue : MemLp boolIndicatorTrue 2 uniformBool := by
  have _ : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformBool
  exact MemLp.of_bound (measurable_of_countable boolIndicatorTrue).aestronglyMeasurable 1
    (Eventually.of_forall fun b ↦ by cases b <;> norm_num [boolIndicatorTrue])

/-- Shared obstruction: if `T` fixes the indicator `1_{true}` on `(Bool, uniformBool)`, its Cesàro
averages cannot converge to the constant integral. -/
private lemma not_tendsto_cesaro_bool_indicator {T : Lp ℝ 2 uniformBool →L[ℝ] Lp ℝ 2 uniformBool}
    (hfix : ∀ f : Lp ℝ 2 uniformBool, T f = f) :
    have _ : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformBool
    ∃ f : Lp ℝ 2 uniformBool,
      ¬ Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (T ^ i) f) atTop
          (𝓝 (Lp.const 2 uniformBool (∫ x, f x ∂uniformBool))) := by
  have _ : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformBool
  let fLp : Lp ℝ 2 uniformBool := memLp_boolIndicatorTrue.toLp boolIndicatorTrue
  refine ⟨fLp, fun htend ↦ ?_⟩
  have hpow : ∀ i : ℕ, (T ^ i) fLp = fLp := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
  have hev : (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (T ^ i) fLp) =ᶠ[atTop]
      fun _ ↦ fLp := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
    simp_rw [hpow]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hm0, one_smul]
  have heq := tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds
  let c : ℝ := ∫ x, (fLp : Bool → ℝ) x ∂uniformBool
  have hconst_eq : ⇑fLp =ᵐ[uniformBool] Function.const Bool c :=
    heq ▸ Lp.coeFn_const (p := 2) (μ := uniformBool) (c := c)
  have hpt : boolIndicatorTrue = Function.const Bool c :=
    ae_eq_iff_eq_uniformBool.mp (memLp_boolIndicatorTrue.coeFn_toLp.symm.trans hconst_eq)
  have ht := congrFun hpt true
  have hf' := congrFun hpt false
  simp only [boolIndicatorTrue, Function.const_apply, ↓reduceIte, Bool.false_eq_true] at ht hf'
  linarith

/-- Non-vacuity witness on `[Nontrivial]` carriers: `Multiplicative (ZMod 2)` acting on `Bool`
by swap with the uniform probability measure gives an ergodic action and a generating symmetric
probability distribution whose Koopman Markov operator is nontrivial (not the identity). -/
theorem exists_nontrivial_ergodic_markovAvgOp :
    ∃ (G X : Type) (_ : Group G) (_ : Countable G) (_ : Nontrivial G)
      (_ : MeasurableSpace X) (_ : Nontrivial X)
      (_ : MulAction G X) (_ : MeasurableConstSMul G X)
      (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ErgodicSMul G X ν)
      (μ : ℝ[G]), μ.IsSymmetricProb ∧ Subgroup.closure (μ.coeff.support : Set G) = ⊤ ∧
        markovAvgOp μ ν ≠ 1 := by
  let _ : MulAction (Multiplicative (ZMod 2)) Bool := boolSwapAction
  have _ : MeasurableConstSMul (Multiplicative (ZMod 2)) Bool :=
    ⟨fun _ ↦ measurable_of_countable _⟩
  have _ : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformBool
  have _ : ErgodicSMul (Multiplicative (ZMod 2)) Bool uniformBool := ergodicSMul_boolSwapAction
  let μ : ℝ[Multiplicative (ZMod 2)] :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℝ)
  refine ⟨Multiplicative (ZMod 2), Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, boolSwapAction, inferInstance, uniformBool, inferInstance,
    inferInstance, μ, isSymmetricProb_swapGen, closure_support_swapGen, fun h1 ↦ ?_⟩
  let fLp : Lp ℝ 2 uniformBool := memLp_boolIndicatorTrue.toLp boolIndicatorTrue
  have happly := congrArg (fun T : Lp ℝ 2 uniformBool →L[ℝ] Lp ℝ 2 uniformBool ↦ T fLp) h1
  rw [one_apply_eq_self] at happly
  have hcoe := coeFn_markovAvgOp_apply μ fLp
  rw [happly] at hcoe
  have hpt : ∀ b : Bool, (fLp : Bool → ℝ) b = boolIndicatorTrue b :=
    congrFun (ae_eq_iff_eq_uniformBool.mp memLp_boolIndicatorTrue.coeFn_toLp)
  have hval := congrFun (ae_eq_iff_eq_uniformBool.mp hcoe) true
  have hsupp : μ.coeff.support = {Multiplicative.ofAdd (1 : ZMod 2)} := by
    ext g; simp [μ, MonoidAlgebra.coeff_single]
  have hg1_inv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
    decide
  rw [hsupp, Finset.sum_singleton, MonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_mul,
    hg1_inv, hpt, hpt] at hval
  have hact : Multiplicative.ofAdd (1 : ZMod 2) • true = false := by decide
  rw [hact] at hval
  norm_num [boolIndicatorTrue] at hval

/-- Sharpness witness for ergodicity: on `Multiplicative (ZMod 2)` acting trivially on `Bool`
with the uniform probability measure, ergodicity fails and the Cesàro random averages of a
non-constant observable do not converge in $L^2$ to its constant integral. -/
theorem exists_nontrivial_not_ergodic_markovAvgOp :
    ∃ (G X : Type) (_ : Group G) (_ : Countable G) (_ : Nontrivial G)
      (_ : MeasurableSpace X) (_ : Nontrivial X)
      (_ : MulAction G X) (_ : MeasurableConstSMul G X)
      (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : SMulInvariantMeasure G X ν)
      (μ : ℝ[G]), ¬ ErgodicSMul G X ν ∧ μ.IsSymmetricProb ∧
        Subgroup.closure (μ.coeff.support : Set G) = ⊤ ∧
        ∃ f : Lp ℝ 2 ν,
          ¬ Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (markovAvgOp μ ν ^ i) f) atTop
              (𝓝 (Lp.const 2 ν (∫ x, f x ∂ν))) := by
  let _ : MulAction (Multiplicative (ZMod 2)) Bool := boolTrivAction
  have _ : MeasurableConstSMul (Multiplicative (ZMod 2)) Bool :=
    ⟨fun _ ↦ measurable_of_countable _⟩
  have _ : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformBool
  have _ : SMulInvariantMeasure (Multiplicative (ZMod 2)) Bool uniformBool := ⟨fun _ _ _ ↦ rfl⟩
  let μ : ℝ[Multiplicative (ZMod 2)] :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℝ)
  refine ⟨Multiplicative (ZMod 2), Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, boolTrivAction, inferInstance, uniformBool, inferInstance,
    inferInstance, μ, ?_, isSymmetricProb_swapGen, closure_support_swapGen, ?_⟩
  · intro herg
    have hconst := @ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq
      (Multiplicative (ZMod 2)) Bool boolTrivAction.toSMul _ uniformBool herg
      ({true} : Set Bool) MeasurableSet.of_discrete fun _ ↦ EventuallyEqSet.rfl
    rcases eventuallyEmptyOrUniv_iff.mp hconst with h0 | h1
    · have hz : uniformBool {false} = 0 := by
        simpa [show ({x : Bool | x ∉ ({true} : Set Bool)} : Set Bool) = {false} by
          ext b; cases b <;> simp] using ae_iff.mp h0
      rw [uniformBool_singleton] at hz
      exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top hz
    · have hz : uniformBool {true} = 0 := by
        simpa [show ({x : Bool | ¬ x ∉ ({true} : Set Bool)} : Set Bool) = {true} by
          ext b; cases b <;> simp] using ae_iff.mp h1
      rw [uniformBool_singleton] at hz
      exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top hz
  · exact not_tendsto_cesaro_bool_indicator fun f ↦
      (markovAvgOp_eq_self_iff isSymmetricProb_swapGen f).mpr fun _ _ ↦
        Lp.compMeasurePreserving_id_apply f

/-- Sharpness witness for generating support: on the ergodic swap action of
`Multiplicative (ZMod 2)` on `Bool`, the symmetric probability distribution $\mu = \delta_1$ fails
to generate the group, and its Cesàro random averages fail to converge to the space average. -/
theorem exists_nontrivial_ergodic_markovAvgOp_not_generating :
    ∃ (G X : Type) (_ : Group G) (_ : Countable G) (_ : Nontrivial G)
      (_ : MeasurableSpace X) (_ : Nontrivial X)
      (_ : MulAction G X) (_ : MeasurableConstSMul G X)
      (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ErgodicSMul G X ν)
      (μ : ℝ[G]), μ.IsSymmetricProb ∧ Subgroup.closure (μ.coeff.support : Set G) ≠ ⊤ ∧
        ∃ f : Lp ℝ 2 ν,
          ¬ Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (markovAvgOp μ ν ^ i) f) atTop
              (𝓝 (Lp.const 2 ν (∫ x, f x ∂ν))) := by
  let _ : MulAction (Multiplicative (ZMod 2)) Bool := boolSwapAction
  have _ : MeasurableConstSMul (Multiplicative (ZMod 2)) Bool :=
    ⟨fun _ ↦ measurable_of_countable _⟩
  have _ : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformBool
  have _ : ErgodicSMul (Multiplicative (ZMod 2)) Bool uniformBool := ergodicSMul_boolSwapAction
  refine ⟨Multiplicative (ZMod 2), Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, boolSwapAction, inferInstance, uniformBool, inferInstance,
    inferInstance, (1 : ℝ[Multiplicative (ZMod 2)]), MonoidAlgebra.isSymmetricProb_one, ?_, ?_⟩
  · intro htop
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈
        Subgroup.closure (((1 : ℝ[Multiplicative (ZMod 2)]).coeff.support :
          Set (Multiplicative (ZMod 2)))) := htop.symm ▸ Subgroup.mem_top _
    have hsupp : (((1 : ℝ[Multiplicative (ZMod 2)]).coeff.support :
        Set (Multiplicative (ZMod 2)))) = {1} := by simp [MonoidAlgebra.one_def]
    rw [hsupp, Subgroup.closure_singleton_one, Subgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  · exact not_tendsto_cesaro_bool_indicator fun f ↦ by
      rw [markovAvgOp_one, one_apply_eq_self]

end NontrivialWitnesses

end PaperLib.MeasureTheory
