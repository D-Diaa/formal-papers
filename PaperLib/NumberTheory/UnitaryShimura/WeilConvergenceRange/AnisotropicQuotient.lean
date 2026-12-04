module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Anisotropic Hermitian Spaces, Compact Unitary Quotients, and All-Degree Theta Convergence

Algebraic characterization of anisotropic $(K, \sigma)$-Hermitian spaces (Witt index $r = 0$),
positive-definite archimedean norm coercivity and compactness of the unitary group $U(m)$, rapid
all-degree convergence of shifted Jacobi--Hermitian lattice theta series, Bochner integrability and
Fubini--Tonelli lattice-integral interchange over finite-measure unitary quotients, concrete
definite theta-lift witnesses strictly beyond Weil's split range ($m = 1, n = 3$ and $m = 2,
n = 4$), and the split hyperbolic sharpness counterexample ($r = 1$).

## Main declarations

* `IsAnisotropicHermitian`, `isAnisotropicHermitian_iff_quadForm_anisotropic`,
  `isAnisotropicHermitian_scale_iff`, `IsAnisotropicHermitian.restrict`,
  `IsAnisotropicHermitian.homHermitianSpace`: anisotropic Hermitian spaces and invariance laws.
* `rankOneHermitianSpace`, `orthoSumHermitianSpace`, `isAnisotropicHermitian_rankOne`,
  `not_isSquare_neg_nat_rat`, `diagImagQuadHermitianSpace`, `isAnisotropicHermitian_diagImagQuad`:
  rank-one twisted norm spaces, orthogonal sums, and definite imaginary quadratic models.
* `unitaryMatrixSet`, `isCompact_unitaryMatrixSet`, `compactSpace_unitaryGroup`,
  `weightedGaussianSchwartz`, `gaussianHermitianSchwartz`, `jacobiHermitianTheta`,
  `summable_jacobiHermitianTheta`, `continuousOn_jacobiHermitianTheta`: compactness of $U(m)$,
  unitary invariance of the Gaussian Schwartz function, and all-degree lattice theta convergence.
* `anisotropicThetaLift`, `integrable_theta_of_uniform_bound`, `integrable_lattice_mode_of_bound`,
  `anisotropicThetaLift_tsum_eq`, `unitaryHaarProb`, `isProbabilityMeasure_unitaryHaarProb`,
  `compactUnitaryThetaLift`, `compactUnitaryThetaLift_tsum_eq`, `u1_deg3_thetaLift_converges`,
  `u2_deg4_thetaLift_converges`: finite-measure Bochner theta lift, Fubini--Tonelli interchange,
  and $(1, 3), (2, 4)$ witnesses.
* `definiteComplexHermitian`, `splitHyperbolicHermitian`, `offDiagHyperbolicHermitian`,
  `isCompact_definiteComplexLevelSet`, `not_isAnisotropicHermitian_splitHyperbolic`,
  `not_isCompact_splitHyperbolicNullCone`, `not_summable_splitHyperbolicGaussian`: compactness of
  definite level sets versus the split hyperbolic counterexample.
-/

@[expose] public section
noncomputable section

open Complex Filter Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace UnitaryShimura.AnisotropicQuotient

/-! ### 1. Anisotropic Hermitian Spaces and Definite Quadratic-Field Models -/

section AnisotropicBasic
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A $(K, \sigma)$-Hermitian space $H$ is **anisotropic** (Witt index $r = 0$) if every vector
with $h(v, v) = 0$ vanishes (\label{def:us-aq-anisotropic}). -/
def IsAnisotropicHermitian (H : UnitaryShimura.HermitianSpace K σ V) : Prop :=
  ∀ v : V, H.form v v = 0 → v = 0

/-- Unfolding equivalence for `IsAnisotropicHermitian` (\label{def:us-aq-anisotropic}). -/
@[simp] theorem isAnisotropicHermitian_iff (H : UnitaryShimura.HermitianSpace K σ V) :
    IsAnisotropicHermitian H ↔ ∀ v : V, H.form v v = 0 → v = 0 := Iff.rfl

/-- Every nonzero vector in an anisotropic Hermitian space has nonzero diagonal Hermitian value
(\label{lem:us-aq-anisotropic-equiv}). -/
theorem IsAnisotropicHermitian.form_self_ne_zero {H : UnitaryShimura.HermitianSpace K σ V}
    (hH : IsAnisotropicHermitian H) {v : V} (hv : v ≠ 0) : H.form v v ≠ 0 :=
  fun h0 ↦ hv (hH v h0)

/-- Nonzero-vector characterization of `IsAnisotropicHermitian`
(\label{lem:us-aq-anisotropic-equiv}). -/
theorem isAnisotropicHermitian_iff_forall_ne_zero (H : UnitaryShimura.HermitianSpace K σ V) :
    IsAnisotropicHermitian H ↔ ∀ v : V, v ≠ 0 → H.form v v ≠ 0 :=
  ⟨fun hH _ hv ↦ hH.form_self_ne_zero hv,
   fun h v hv0 ↦ by_contra fun hv ↦ h v hv hv0⟩

/-- Over a quadratic extension $K/\mathbb{Q}$ with $\sigma \neq 1$, anisotropy of $H$ is equivalent
to anisotropy of the induced rational quadratic form $Q(x) = \frac{1}{2}\mathrm{Tr}(h(x, x))$
(\label{lem:us-aq-anisotropic-equiv}). -/
theorem isAnisotropicHermitian_iff_quadForm_anisotropic [Algebra.IsQuadraticExtension ℚ K]
    [Module ℚ V] [IsScalarTower ℚ K V] (H : UnitaryShimura.HermitianSpace K σ V) (hσ : σ ≠ 1) :
    IsAnisotropicHermitian H ↔ H.quadForm.Anisotropic := by
  refine ⟨fun hH v hv ↦ hH v ?_, fun hQ v hv ↦ hQ v ?_⟩
  · rw [← H.algebraMap_quadForm hσ v, hv, map_zero]
  · apply (algebraMap ℚ K).injective
    rw [H.algebraMap_quadForm hσ v, hv, map_zero]

/-- Rational scaling $c \cdot H$ ($c \in \mathbb{Q}^\times$) preserves anisotropy
(\label{prop:us-aq-structural-invariance}). -/
theorem isAnisotropicHermitian_scale_iff (H : UnitaryShimura.HermitianSpace K σ V)
    {c : ℚ} (hc : c ≠ 0) : IsAnisotropicHermitian (H.scale c hc) ↔ IsAnisotropicHermitian H := by
  have hcK : algebraMap ℚ K c ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr hc
  refine ⟨fun h v hv ↦ h v ?_, fun h v hv ↦ h v ?_⟩
  · rw [H.scale_form hc, hv, mul_zero]
  · rw [H.scale_form hc] at hv
    exact (mul_eq_zero.mp hv).resolve_left hcK

/-- Anisotropy pulls back along any injective $K$-linear isometric embedding
(\label{prop:us-aq-structural-invariance}). -/
theorem IsAnisotropicHermitian.of_injective_map {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    {H₁ : UnitaryShimura.HermitianSpace K σ V} {H₂ : UnitaryShimura.HermitianSpace K σ V₂}
    (hH₂ : IsAnisotropicHermitian H₂) (f : V →ₗ[K] V₂) (hfinj : Function.Injective f)
    (hf : ∀ x y : V, H₂.form (f x) (f y) = H₁.form x y) :
    IsAnisotropicHermitian H₁ := fun v hv ↦ by
  apply hfinj
  rw [map_zero]
  exact hH₂ (f v) (by rw [hf v v, hv])

/-- $(K, \sigma)$-isometry preserves `IsAnisotropicHermitian`
(\label{prop:us-aq-structural-invariance}). -/
theorem IsAnisotropicHermitian.of_areIsometric {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    {H₁ : UnitaryShimura.HermitianSpace K σ V} {H₂ : UnitaryShimura.HermitianSpace K σ V₂}
    (hH₁ : IsAnisotropicHermitian H₁) (hiso : UnitaryShimura.AreIsometric H₁ H₂) :
    IsAnisotropicHermitian H₂ := by
  rw [UnitaryShimura.areIsometric_def] at hiso
  obtain ⟨f, hf⟩ := hiso
  refine hH₁.of_injective_map f.symm.toLinearMap f.symm.injective fun x y ↦ ?_
  have hxy := hf (f.symm x) (f.symm y)
  simp only [LinearEquiv.apply_symm_apply] at hxy
  exact hxy.symm

/-- Positive rational strict similarity preserves `IsAnisotropicHermitian`
(\label{prop:us-aq-structural-invariance}). -/
theorem IsAnisotropicHermitian.of_areStrictlySimilar {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    {H₁ : UnitaryShimura.HermitianSpace K σ V} {H₂ : UnitaryShimura.HermitianSpace K σ V₂}
    (hH₁ : IsAnisotropicHermitian H₁) (hsim : UnitaryShimura.AreStrictlySimilar H₁ H₂) :
    IsAnisotropicHermitian H₂ := by
  rw [UnitaryShimura.areStrictlySimilar_def] at hsim
  obtain ⟨c, hc, f, hf⟩ := hsim
  have hscale : IsAnisotropicHermitian (H₁.scale c hc.ne') :=
    (isAnisotropicHermitian_scale_iff H₁ hc.ne').mpr hH₁
  refine hscale.of_areIsometric ?_
  rw [UnitaryShimura.areIsometric_def]
  exact ⟨f, fun x y ↦ by rw [hf, H₁.scale_form]⟩

/-- Every $K$-submodule of an anisotropic Hermitian space is automatically nondegenerate
(\label{prop:us-aq-structural-invariance}). -/
theorem nondegenerate_submodule_of_anisotropic {H : UnitaryShimura.HermitianSpace K σ V}
    (hH : IsAnisotropicHermitian H) (W : Submodule K V) :
    ∀ x : W, (∀ y : W, H.form x y = 0) → x = 0 := fun x hx ↦
  Subtype.ext (hH x.1 (hx x))

/-- Restriction of an anisotropic Hermitian space to any $K$-submodule remains anisotropic
(\label{prop:us-aq-structural-invariance}). -/
theorem IsAnisotropicHermitian.restrict {H : UnitaryShimura.HermitianSpace K σ V}
    (hH : IsAnisotropicHermitian H) (W : Submodule K V)
    (hW : ∀ x : W, (∀ y : W, H.form x y = 0) → x = 0 :=
      nondegenerate_submodule_of_anisotropic hH W) :
    IsAnisotropicHermitian (H.restrict W hW) := fun x hx ↦ by
  rw [H.restrict_form] at hx
  exact Subtype.ext (hH x.1 hx)

/-- The rank-one $\mathrm{Hom}_K(V_0, V)$ Hermitian space into an anisotropic target $H$ is
anisotropic (\label{prop:us-aq-structural-invariance}). -/
theorem IsAnisotropicHermitian.homHermitianSpace {V₀ : Type*} [AddCommGroup V₀] [Module K V₀]
    (H₀ : UnitaryShimura.HermitianSpace K σ V₀) {H : UnitaryShimura.HermitianSpace K σ V}
    (hH : IsAnisotropicHermitian H) {w₀ : V₀} (hw₀ : H₀.form w₀ w₀ ≠ 0)
    (hspan : Submodule.span K {w₀} = ⊤) :
    IsAnisotropicHermitian (H₀.homHermitianSpace H hw₀ hspan) := fun T hT ↦ by
  have hmul := UnitaryShimura.HermitianSpace.homHermitianSpace_form_mul H₀ H hw₀ hspan T T w₀ w₀
  rw [hT, zero_mul] at hmul
  have hTw₀ : T w₀ = 0 := hH (T w₀) hmul.symm
  ext u
  have hu : u ∈ Submodule.span K {w₀} := hspan.symm ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [map_smul, hTw₀, smul_zero, LinearMap.zero_apply]

end AnisotropicBasic

section RankOneAndImagQuadModels

/-- Rank-one $(K, \sigma)$-Hermitian space on $K$ with form $h_a(x, y) = a \cdot (x \cdot \sigma y)$
for an involutive $\sigma$ and nonzero $\sigma$-fixed scalar $a \in K^\times$
(\label{def:us-aq-rank-one-ortho}). -/
def rankOneHermitianSpace {K : Type*} [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K)
    (hinv : Function.Involutive σ) (a : K) (ha0 : a ≠ 0) (haσ : σ a = a) :
    UnitaryShimura.HermitianSpace K σ K where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ a * (x * σ y)
          map_add' := fun y₁ y₂ ↦ by
            rw [map_add]
            ring
          map_smul' := fun c y ↦ by
            change a * (x * σ (c * y)) = σ c * (a * (x * σ y))
            rw [map_mul]
            ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change a * ((x₁ + x₂) * σ y) = a * (x₁ * σ y) + a * (x₂ * σ y)
        ring
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change a * ((c * x) * σ y) = c * (a * (x * σ y))
        ring }
  symm := fun x y ↦ by
    change a * (y * σ x) = σ (a * (x * σ y))
    rw [map_mul, map_mul, haσ, hinv y]
    ring
  nondegenerate := fun x hx ↦ by
    have h1 : a * (x * σ 1) = 0 := hx 1
    rw [map_one, mul_one] at h1
    exact (mul_eq_zero.mp h1).resolve_left ha0

/-- Evaluation of `rankOneHermitianSpace` (\label{def:us-aq-rank-one-ortho}). -/
@[simp] theorem rankOneHermitianSpace_form {K : Type*} [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K)
    (hinv : Function.Involutive σ) (a : K) (ha0 : a ≠ 0) (haσ : σ a = a) (x y : K) :
    (rankOneHermitianSpace σ hinv a ha0 haσ).form x y = a * (x * σ y) := rfl

/-- Orthogonal direct sum $H_1 \oplus H_2$ on $V_1 \times V_2$ of two $(K, \sigma)$-Hermitian
spaces (\label{def:us-aq-rank-one-ortho}). -/
def orthoSumHermitianSpace {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (H₁ : UnitaryShimura.HermitianSpace K σ V₁)
    (H₂ : UnitaryShimura.HermitianSpace K σ V₂) :
    UnitaryShimura.HermitianSpace K σ (V₁ × V₂) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ H₁.form x.1 y.1 + H₂.form x.2 y.2
          map_add' := fun y₁ y₂ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, map_add]
            abel
          map_smul' := fun c y ↦ by
            change H₁.form x.1 (c • y.1) + H₂.form x.2 (c • y.2) =
              σ c * (H₁.form x.1 y.1 + H₂.form x.2 y.2)
            rw [H₁.form_smul_right, H₂.form_smul_right, mul_add] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change H₁.form (x₁.1 + x₂.1) y.1 + H₂.form (x₁.2 + x₂.2) y.2 =
          (H₁.form x₁.1 y.1 + H₂.form x₁.2 y.2) + (H₁.form x₂.1 y.1 + H₂.form x₂.2 y.2)
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change H₁.form (c • x.1) y.1 + H₂.form (c • x.2) y.2 =
          c * (H₁.form x.1 y.1 + H₂.form x.2 y.2)
        rw [H₁.form_smul_left, H₂.form_smul_left, mul_add] }
  symm := fun x y ↦ by
    change H₁.form y.1 x.1 + H₂.form y.2 x.2 = σ (H₁.form x.1 y.1 + H₂.form x.2 y.2)
    rw [map_add, H₁.symm, H₂.symm]
  nondegenerate := fun x hx ↦ by
    have hx1 : x.1 = 0 := H₁.nondegenerate x.1 fun y₁ ↦ by simpa using hx (y₁, 0)
    have hx2 : x.2 = 0 := H₂.nondegenerate x.2 fun y₂ ↦ by simpa using hx (0, y₂)
    exact Prod.ext hx1 hx2

/-- Evaluation of `orthoSumHermitianSpace` (\label{def:us-aq-rank-one-ortho}). -/
@[simp] theorem orthoSumHermitianSpace_form {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (H₁ : UnitaryShimura.HermitianSpace K σ V₁)
    (H₂ : UnitaryShimura.HermitianSpace K σ V₂) (x y : V₁ × V₂) :
    (orthoSumHermitianSpace H₁ H₂).form x y = H₁.form x.1 y.1 + H₂.form x.2 y.2 := rfl

/-- Over any quadratic field extension $K/\mathbb{Q}$ with nontrivial automorphism $\sigma \neq 1$,
every rank-one twisted norm Hermitian space on $K$ is anisotropic
(\label{thm:us-aq-rank-one-definite}). -/
theorem isAnisotropicHermitian_rankOne {K : Type*} [Field K] [Algebra ℚ K]
    [Algebra.IsQuadraticExtension ℚ K] {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1)
    (a : K) (ha0 : a ≠ 0) (haσ : σ a = a) :
    IsAnisotropicHermitian
      (rankOneHermitianSpace σ (UnitaryShimura.involutive_of_ne_one hσ) a ha0 haσ) := by
  intro x hx
  rw [rankOneHermitianSpace_form, ← UnitaryShimura.algebraMap_norm_eq_mul_conj hσ x] at hx
  have hnorm0 : algebraMap ℚ K (Algebra.norm ℚ x) = 0 := (mul_eq_zero.mp hx).resolve_left ha0
  have hq0 : Algebra.norm ℚ x = 0 :=
    (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp hnorm0
  by_contra hx0
  exact UnitaryShimura.norm_ne_zero_of_ne_zero hσ hx0 hq0

/-- For any nonzero $D \in \mathbb{N}$, $-(D : \mathbb{Q})$ is not a square in $\mathbb{Q}$
(\label{thm:us-aq-rank-one-definite}). -/
theorem not_isSquare_neg_nat_rat (D : ℕ) [NeZero D] :
    ¬ IsSquare (-(D : ℚ)) := fun ⟨r, hr⟩ ↦ by
  have hpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (NeZero.pos D)
  nlinarith [sq_nonneg r]

local instance instFactNotIsSquareNegNatRat (D : ℕ) [NeZero D] : Fact (¬ IsSquare (-(D : ℚ))) :=
  ⟨not_isSquare_neg_nat_rat D⟩

private lemma imagQuad_mul_star_re (D : ℕ) (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) :
    (z * QuadraticAlgebra.starAlgEquiv z).re = z.re ^ 2 + (D : ℚ) * z.im ^ 2 := by
  change (z * star z).re = z.re ^ 2 + (D : ℚ) * z.im ^ 2
  rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

private lemma imagQuad_eq_zero_of_mul_star_re_eq_zero (D : ℕ) [NeZero D]
    {z : QuadraticAlgebra ℚ (-(D : ℚ)) 0}
    (hz : z.re ^ 2 + (D : ℚ) * z.im ^ 2 = 0) : z = 0 := by
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (NeZero.pos D)
  have him_nn : 0 ≤ (D : ℚ) * z.im ^ 2 := mul_nonneg hDpos.le (sq_nonneg z.im)
  have hre_sq : z.re ^ 2 = 0 := by linarith [sq_nonneg z.re]
  have him_prod : (D : ℚ) * z.im ^ 2 = 0 := by linarith
  have him_sq : z.im ^ 2 = 0 := (mul_eq_zero.mp him_prod).resolve_left hDpos.ne'
  ext
  · exact sq_eq_zero_iff.mp hre_sq
  · exact sq_eq_zero_iff.mp him_sq

private lemma imagQuad_sum_weighted_re (D : ℕ) (m : ℕ) (w : Fin m → ℚ)
    (x : Fin m → QuadraticAlgebra ℚ (-(D : ℚ)) 0) :
    (∑ i : Fin m,
        algebraMap ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) (w i) *
          (x i * QuadraticAlgebra.starAlgEquiv (x i))).re =
      ∑ i : Fin m, w i * ((x i).re ^ 2 + (D : ℚ) * (x i).im ^ 2) := by
  have hlin : ∀ s : Finset (Fin m),
      (∑ i ∈ s, algebraMap ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) (w i) *
        (x i * QuadraticAlgebra.starAlgEquiv (x i))).re =
      ∑ i ∈ s, w i * ((x i).re ^ 2 + (D : ℚ) * (x i).im ^ 2) := by
    intro s
    refine Finset.induction_on s (by simp) fun j s hjs ih ↦ ?_
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, QuadraticAlgebra.re_add, ih,
      ← Algebra.smul_def, QuadraticAlgebra.re_smul, smul_eq_mul, imagQuad_mul_star_re]
  exact hlin Finset.univ

/-- Diagonal positive-definite Hermitian space $\sum_{i = 1}^m w_i x_i \overline{y_i}$ over the
imaginary quadratic field $\mathbb{Q}(\sqrt{-D})$ (`QuadraticAlgebra ℚ (-D) 0`) with positive
rational weights $w_i > 0$ (\label{thm:us-aq-rank-one-definite}). -/
def diagImagQuadHermitianSpace (D : ℕ) [NeZero D] (m : ℕ) (w : Fin m → ℚ)
    (hw : ∀ i : Fin m, 0 < w i) :
    UnitaryShimura.HermitianSpace (QuadraticAlgebra ℚ (-(D : ℚ)) 0)
      QuadraticAlgebra.starAlgEquiv
      (Fin m → QuadraticAlgebra ℚ (-(D : ℚ)) 0) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            ∑ i : Fin m,
              algebraMap ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) (w i) *
                (x i * QuadraticAlgebra.starAlgEquiv (y i))
          map_add' := fun y₁ y₂ ↦ by
            simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y ↦ by
            change (∑ i : Fin m,
                algebraMap ℚ _ (w i) * (x i * QuadraticAlgebra.starAlgEquiv (c * y i))) =
              QuadraticAlgebra.starAlgEquiv c *
                ∑ i : Fin m, algebraMap ℚ _ (w i) * (x i * QuadraticAlgebra.starAlgEquiv (y i))
            simp only [map_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change (∑ i : Fin m,
            algebraMap ℚ _ (w i) * ((x₁ i + x₂ i) * QuadraticAlgebra.starAlgEquiv (y i))) =
          (∑ i : Fin m, algebraMap ℚ _ (w i) * (x₁ i * QuadraticAlgebra.starAlgEquiv (y i))) +
          (∑ i : Fin m, algebraMap ℚ _ (w i) * (x₂ i * QuadraticAlgebra.starAlgEquiv (y i)))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change (∑ i : Fin m,
            algebraMap ℚ _ (w i) * ((c * x i) * QuadraticAlgebra.starAlgEquiv (y i))) =
          c * ∑ i : Fin m, algebraMap ℚ _ (w i) * (x i * QuadraticAlgebra.starAlgEquiv (y i))
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  symm := fun x y ↦ by
    change (∑ i : Fin m, algebraMap ℚ _ (w i) * (y i * QuadraticAlgebra.starAlgEquiv (x i))) =
      QuadraticAlgebra.starAlgEquiv
        (∑ i : Fin m, algebraMap ℚ _ (w i) * (x i * QuadraticAlgebra.starAlgEquiv (y i)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, AlgEquiv.commutes, map_mul]
    have hinv : QuadraticAlgebra.starAlgEquiv (QuadraticAlgebra.starAlgEquiv (y i)) = y i :=
      star_star (y i)
    rw [hinv]
    ring
  nondegenerate := fun x hx ↦ by
    have h0 : (∑ i : Fin m,
        algebraMap ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) (w i) *
          (x i * QuadraticAlgebra.starAlgEquiv (x i))) = 0 := hx x
    have hself := congrArg QuadraticAlgebra.re h0
    rw [QuadraticAlgebra.re_zero, imagQuad_sum_weighted_re] at hself
    have hDnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    have hall0 : ∀ i ∈ Finset.univ,
        w i * ((x i).re ^ 2 + (D : ℚ) * (x i).im ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hw i).le (add_nonneg (sq_nonneg _) (mul_nonneg hDnn (sq_nonneg _)))).mp hself
    funext i
    have hi0 := (mul_eq_zero.mp (hall0 i (Finset.mem_univ i))).resolve_left (hw i).ne'
    exact imagQuad_eq_zero_of_mul_star_re_eq_zero D hi0

/-- Evaluation of `diagImagQuadHermitianSpace` (\label{thm:us-aq-rank-one-definite}). -/
@[simp] theorem diagImagQuadHermitianSpace_form (D : ℕ) [NeZero D] (m : ℕ) (w : Fin m → ℚ)
    (hw : ∀ i : Fin m, 0 < w i) (x y : Fin m → QuadraticAlgebra ℚ (-(D : ℚ)) 0) :
    (diagImagQuadHermitianSpace D m w hw).form x y =
      ∑ i : Fin m,
        algebraMap ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) (w i) *
          (x i * QuadraticAlgebra.starAlgEquiv (y i)) := rfl

/-- For any positive integer $D \ge 1$ and positive rational weights $w_i > 0$, the rank-$m$
diagonal Hermitian space over $\mathbb{Q}(\sqrt{-D})$ is anisotropic
(\label{thm:us-aq-rank-one-definite}). -/
theorem isAnisotropicHermitian_diagImagQuad (D : ℕ) [NeZero D] (m : ℕ) (w : Fin m → ℚ)
    (hw : ∀ i : Fin m, 0 < w i) :
    IsAnisotropicHermitian (diagImagQuadHermitianSpace D m w hw) := fun x hx ↦ by
  have hself := congrArg QuadraticAlgebra.re hx
  rw [diagImagQuadHermitianSpace_form, QuadraticAlgebra.re_zero, imagQuad_sum_weighted_re] at hself
  have hDnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
  have hall0 : ∀ i ∈ Finset.univ,
      w i * ((x i).re ^ 2 + (D : ℚ) * (x i).im ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw i).le (add_nonneg (sq_nonneg _) (mul_nonneg hDnn (sq_nonneg _)))).mp hself
  funext i
  have hi0 := (mul_eq_zero.mp (hall0 i (Finset.mem_univ i))).resolve_left (hw i).ne'
  exact imagQuad_eq_zero_of_mul_star_re_eq_zero D hi0

/-- Concrete witness: the rank-one Gaussian Hermitian space over $\mathbb{Q}(i)$ ($D = 1$) is
anisotropic (\label{thm:us-aq-rank-one-definite}). -/
theorem isAnisotropicHermitian_gaussianRankOne :
    IsAnisotropicHermitian
      (diagImagQuadHermitianSpace 1 1 (fun _ ↦ 1) (fun _ ↦ one_pos)) :=
  isAnisotropicHermitian_diagImagQuad 1 1 (fun _ ↦ 1) (fun _ ↦ one_pos)

/-- Concrete witness: the weighted rank-two Eisenstein Hermitian space over $\mathbb{Q}(\sqrt{-3})$
($D = 3$) with weights $(1, 2)$ is anisotropic (\label{thm:us-aq-rank-one-definite}). -/
theorem isAnisotropicHermitian_eisensteinRankTwo :
    IsAnisotropicHermitian
      (diagImagQuadHermitianSpace 3 2 ![1, 2]
        (fun i ↦ Fin.cases (by norm_num)
          (fun j ↦ Fin.cases (by norm_num) (fun k : Fin 0 ↦ k.elim0) j) i)) :=
  isAnisotropicHermitian_diagImagQuad 3 2 ![1, 2] _

/-- The orthogonal direct sum of two positive-weight rank-one twisted norm spaces over
$\mathbb{Q}(\sqrt{-D})$ is anisotropic (\label{thm:us-aq-rank-one-definite}). -/
theorem isAnisotropicHermitian_orthoSum_imagQuad (D : ℕ) [NeZero D] {c₁ c₂ : ℚ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsAnisotropicHermitian
      (orthoSumHermitianSpace
        (rankOneHermitianSpace
          (K := QuadraticAlgebra ℚ (-(D : ℚ)) 0)
          QuadraticAlgebra.starAlgEquiv
          (fun z ↦ by simp)
          (algebraMap ℚ _ c₁)
          ((map_ne_zero_iff _ (algebraMap ℚ _).injective).mpr hc₁.ne')
          (AlgEquiv.commutes _ c₁))
        (rankOneHermitianSpace
          (K := QuadraticAlgebra ℚ (-(D : ℚ)) 0)
          QuadraticAlgebra.starAlgEquiv
          (fun z ↦ by simp)
          (algebraMap ℚ _ c₂)
          ((map_ne_zero_iff _ (algebraMap ℚ _).injective).mpr hc₂.ne')
          (AlgEquiv.commutes _ c₂))) := by
  intro x hx
  change algebraMap ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) c₁ *
      (x.1 * QuadraticAlgebra.starAlgEquiv x.1) +
    algebraMap ℚ (QuadraticAlgebra ℚ (-(D : ℚ)) 0) c₂ *
      (x.2 * QuadraticAlgebra.starAlgEquiv x.2) = 0 at hx
  have hre := congrArg QuadraticAlgebra.re hx
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_zero, ← Algebra.smul_def, ← Algebra.smul_def,
    QuadraticAlgebra.re_smul, QuadraticAlgebra.re_smul, smul_eq_mul, smul_eq_mul,
    imagQuad_mul_star_re, imagQuad_mul_star_re] at hre
  have hDnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
  have h1nn : 0 ≤ c₁ * (x.1.re ^ 2 + (D : ℚ) * x.1.im ^ 2) :=
    mul_nonneg hc₁.le (add_nonneg (sq_nonneg _) (mul_nonneg hDnn (sq_nonneg _)))
  have h2nn : 0 ≤ c₂ * (x.2.re ^ 2 + (D : ℚ) * x.2.im ^ 2) :=
    mul_nonneg hc₂.le (add_nonneg (sq_nonneg _) (mul_nonneg hDnn (sq_nonneg _)))
  have h10 : x.1.re ^ 2 + (D : ℚ) * x.1.im ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : c₁ * (x.1.re ^ 2 + (D : ℚ) * x.1.im ^ 2) = 0)).resolve_left
      hc₁.ne'
  have h20 : x.2.re ^ 2 + (D : ℚ) * x.2.im ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : c₂ * (x.2.re ^ 2 + (D : ℚ) * x.2.im ^ 2) = 0)).resolve_left
      hc₂.ne'
  exact Prod.ext (imagQuad_eq_zero_of_mul_star_re_eq_zero D h10)
    (imagQuad_eq_zero_of_mul_star_re_eq_zero D h20)

end RankOneAndImagQuadModels

/-! ### 2. Compactness of the Unitary Group and All-Degree Rapid Lattice Theta Convergence -/

section UnitaryCompactnessAndGaussian

/-- The unitary matrix locus $\mathcal{U}_m = \{U \in \mathrm{Mat}_{m \times m}(\mathbb{C}) \mid
U^{\mathrm{H}} U = I_m\}$ (\label{def:us-aq-unitary-set}). -/
def unitaryMatrixSet (m : ℕ) : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {U : Matrix (Fin m) (Fin m) ℂ | Uᴴ * U = 1}

/-- Membership characterization for `unitaryMatrixSet` (\label{def:us-aq-unitary-set}). -/
@[simp] theorem mem_unitaryMatrixSet_iff {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} :
    U ∈ unitaryMatrixSet m ↔ Uᴴ * U = 1 := Iff.rfl

/-- Hermitian Frobenius-trace quadratic form $\mathcal{Q}_{m, n}(X) = \sum_{i, j} |X_{i j}|^2$
on $\mathrm{Mat}_{m \times n}(\mathbb{C})$ (\label{def:us-aq-unitary-set}). -/
def hermitianTraceNormSq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (X i j)

/-- Unfolding formula for `hermitianTraceNormSq` (\label{def:us-aq-unitary-set}). -/
@[simp] theorem hermitianTraceNormSq_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    hermitianTraceNormSq X = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (X i j) := rfl

/-- In finite dimension, the left-unitary locus $\{U \mid U^{\mathrm{H}} U = 1\}$ coincides with
the two-sided unitary subgroup `Matrix.unitaryGroup (Fin m) ℂ` (\label{thm:us-aq-unitary-compact}).
-/
theorem unitaryMatrixSet_eq_unitaryGroup (m : ℕ) :
    unitaryMatrixSet m = (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) := by
  ext U
  exact (Matrix.mem_unitaryGroup_iff' (A := U)).symm

/-- Every column of $U \in \mathcal{U}_m$ has unit Euclidean norm squared
$\sum_{k = 1}^m |U_{k j}|^2 = 1$ (\label{thm:us-aq-unitary-compact}). -/
theorem sum_normSq_col_of_mem_unitaryMatrixSet {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryMatrixSet m) (j : Fin m) :
    ∑ k : Fin m, Complex.normSq (U k j) = 1 := by
  have hjj := congrArg Complex.re (congrFun (congrFun hU j) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum] at hjj
  rw [← hjj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm, show star (U k j) = (starRingEnd ℂ) (U k j) from rfl, Complex.mul_conj,
    Complex.ofReal_re]

/-- Every entry of $U \in \mathcal{U}_m$ satisfies $\|U_{i j}\| \le 1$
(\label{thm:us-aq-unitary-compact}). -/
theorem norm_entry_le_one_of_mem_unitaryMatrixSet {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryMatrixSet m) (i j : Fin m) : ‖U i j‖ ≤ 1 := by
  have hle : Complex.normSq (U i j) ≤ ∑ k : Fin m, Complex.normSq (U k j) :=
    Finset.single_le_sum (fun k _ ↦ Complex.normSq_nonneg (U k j)) (Finset.mem_univ i)
  rw [sum_normSq_col_of_mem_unitaryMatrixSet hU j, Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg (U i j)]

/-- Elementwise sup-norm bound $\|U\| \le 1$ for $U \in \mathcal{U}_m$
(\label{thm:us-aq-unitary-compact}). -/
theorem norm_le_one_of_mem_unitaryMatrixSet {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryMatrixSet m) : ‖U‖ ≤ 1 := by
  rw [Matrix.norm_def]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦
    norm_entry_le_one_of_mem_unitaryMatrixSet hU i j

/-- The unitary locus $\mathcal{U}_m$ is closed in $\mathrm{Mat}_{m \times m}(\mathbb{C})$
(\label{thm:us-aq-unitary-compact}). -/
theorem isClosed_unitaryMatrixSet (m : ℕ) : IsClosed (unitaryMatrixSet m) := by
  rw [unitaryMatrixSet_eq_unitaryGroup]
  exact isClosed_unitary

/-- The unitary locus $\mathcal{U}_m$ is compact in $\mathrm{Mat}_{m \times m}(\mathbb{C})$
(\label{thm:us-aq-unitary-compact}). -/
theorem isCompact_unitaryMatrixSet (m : ℕ) : IsCompact (unitaryMatrixSet m) := by
  let B : Set (Matrix (Fin m) (Fin m) ℂ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) 1
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  refine hB.of_isClosed_subset (isClosed_unitaryMatrixSet m) fun U hU i _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_entry_le_one_of_mem_unitaryMatrixSet hU i j

/-- Compactness of the topological group `Matrix.unitaryGroup (Fin m) ℂ`
(\label{thm:us-aq-unitary-compact}). -/
theorem compactSpace_unitaryGroup (m : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin m) ℂ) :=
  isCompact_iff_compactSpace.mp
    (unitaryMatrixSet_eq_unitaryGroup m ▸ isCompact_unitaryMatrixSet m)

/-- The $t$-weighted Gaussian--Hermitian Schwartz function
$\varphi_{m, n, t}(X) = \exp(-\pi t\,\mathrm{tr}(X^{\mathrm{H}} X))$ on
$\mathrm{Mat}_{m \times n}(\mathbb{C})$ (\label{def:us-aq-gaussian-schwartz}). -/
def weightedGaussianSchwartz (m n : ℕ) (t : ℝ) (X : Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Matrix.trace (Xᴴ * X))

/-- The standard ($t = 1$) Gaussian--Hermitian Schwartz function
$\varphi_{m, n}(X) = \exp(-\pi\,\mathrm{tr}(X^{\mathrm{H}} X))$
(\label{def:us-aq-gaussian-schwartz}). -/
def gaussianHermitianSchwartz (m n : ℕ) (X : Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  weightedGaussianSchwartz m n 1 X

/-- Embedding $\iota_\omega(a, b) = a + b\omega$ of $\mathbb{Z} \times \mathbb{Z}$ into $\mathbb{C}$
(\label{def:us-aq-gaussian-schwartz}). -/
def quadLatticeEmbed (ω : ℂ) (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * ω

/-- Entrywise quadratic lattice matrix embedding
$\iota_\omega^{m, n} : \mathrm{Mat}_{m \times n}(\mathbb{Z} \times \mathbb{Z}) \to
\mathrm{Mat}_{m \times n}(\mathbb{C})$ (\label{def:us-aq-gaussian-schwartz}). -/
def quadLatticeMatrix {m n : ℕ} (ω : ℂ) (Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ)) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ quadLatticeEmbed ω (Λ i j)

/-- Explicit positive coercivity constant
$c_\omega = (\mathrm{Im}\,\omega)^2 / (2(1 + (\mathrm{Re}\,\omega)^2 + (\mathrm{Im}\,\omega)^2))$
for the rank-$2$ lattice $\mathbb{Z} + \mathbb{Z}\omega \subset \mathbb{C}$
(\label{def:us-aq-gaussian-schwartz}). -/
def quadLatticeCoercivityConst (ω : ℂ) : ℝ :=
  ω.im ^ 2 / (2 * (1 + ω.re ^ 2 + ω.im ^ 2))

/-- Matrix trace identity $\mathrm{tr}(X^{\mathrm{H}} X) = \sum_{i, j} |X_{i j}|^2$
(\label{prop:us-aq-gaussian-invariance}). -/
theorem trace_conjTranspose_mul_self {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.trace (Xᴴ * X) = (hermitianTraceNormSq X : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hermitianTraceNormSq, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, show star (X i j) = (starRingEnd ℂ) (X i j) from rfl, Complex.mul_conj]

/-- Left multiplication by $U \in \mathcal{U}_m$ preserves $X^{\mathrm{H}} X$
(\label{prop:us-aq-gaussian-invariance}). -/
theorem conjTranspose_mul_self_of_mem_unitaryMatrixSet {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryMatrixSet m) (X : Matrix (Fin m) (Fin n) ℂ) :
    (U * X)ᴴ * (U * X) = Xᴴ * X := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U X, hU, Matrix.one_mul]

/-- Left $U(m)$-invariance of `weightedGaussianSchwartz` (\label{prop:us-aq-gaussian-invariance}).
-/
@[simp] theorem weightedGaussianSchwartz_unitary_mul {m n : ℕ} (t : ℝ)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ unitaryMatrixSet m)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    weightedGaussianSchwartz m n t (U * X) = weightedGaussianSchwartz m n t X := by
  simp only [weightedGaussianSchwartz, conjTranspose_mul_self_of_mem_unitaryMatrixSet hU]

/-- Left $U(m)$-invariance of `gaussianHermitianSchwartz` (\label{prop:us-aq-gaussian-invariance}).
-/
@[simp] theorem gaussianHermitianSchwartz_unitary_mul {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ unitaryMatrixSet m)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    gaussianHermitianSchwartz m n (U * X) = gaussianHermitianSchwartz m n X :=
  weightedGaussianSchwartz_unitary_mul 1 hU X

private lemma weightedGaussianSchwartz_eq_ofReal_exp (m n : ℕ) (t : ℝ)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    weightedGaussianSchwartz m n t X =
      ((Real.exp (-(Real.pi * t) * hermitianTraceNormSq X) : ℝ) : ℂ) := by
  rw [weightedGaussianSchwartz, trace_conjTranspose_mul_self, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Exact norm evaluation $\|\varphi_{m, n, t}(X)\| = \exp(-\pi t\,\mathcal{Q}_{m, n}(X))$
(\label{prop:us-aq-gaussian-invariance}). -/
@[simp] theorem norm_weightedGaussianSchwartz (m n : ℕ) (t : ℝ) (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖weightedGaussianSchwartz m n t X‖ = Real.exp (-(Real.pi * t) * hermitianTraceNormSq X) := by
  rw [weightedGaussianSchwartz_eq_ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Positivity of $c_\omega$ whenever $\mathrm{Im}\,\omega \neq 0$
(\label{prop:us-aq-gaussian-invariance}). -/
theorem quadLatticeCoercivityConst_pos {ω : ℂ} (hω : ω.im ≠ 0) :
    0 < quadLatticeCoercivityConst ω := by
  rw [quadLatticeCoercivityConst]
  have hnum : 0 < ω.im ^ 2 := sq_pos_of_ne_zero hω
  have hden : 0 < 2 * (1 + ω.re ^ 2 + ω.im ^ 2) := by
    nlinarith [sq_nonneg ω.re, sq_nonneg ω.im]
  exact div_pos hnum hden

/-- Universal quadratic-lattice norm coercivity $|\iota_\omega(a, b)|^2 \ge c_\omega (a^2 + b^2)$
(\label{prop:us-aq-gaussian-invariance}). -/
theorem coercive_normSq_quadLatticeEmbed (ω : ℂ) (p : ℤ × ℤ) :
    quadLatticeCoercivityConst ω * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤
      Complex.normSq (quadLatticeEmbed ω p) := by
  let u : ℝ := p.1
  let v : ℝ := p.2
  let r : ℝ := ω.re
  let s : ℝ := ω.im
  let K : ℝ := 1 + r ^ 2 + s ^ 2
  have hnorm : Complex.normSq (quadLatticeEmbed ω p) = (u + r * v) ^ 2 + s ^ 2 * v ^ 2 := by
    simp only [quadLatticeEmbed, Complex.normSq_apply, Complex.add_re, Complex.intCast_re,
      Complex.mul_re, Complex.intCast_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
      zero_add, u, v, r, s]
    ring
  rw [hnorm, quadLatticeCoercivityConst]
  change s ^ 2 / (2 * K) * (u ^ 2 + v ^ 2) ≤ (u + r * v) ^ 2 + s ^ 2 * v ^ 2
  have hKpos : 0 < 2 * K := by
    dsimp only [K]
    nlinarith [sq_nonneg r, sq_nonneg s]
  rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
  have h2Ks : 0 < 2 + 2 * r ^ 2 + s ^ 2 := by positivity
  have hident :
      (((u + r * v) ^ 2 + s ^ 2 * v ^ 2) * (2 * K) - s ^ 2 * (u ^ 2 + v ^ 2)) *
        (2 + 2 * r ^ 2 + s ^ 2) =
      ((2 + 2 * r ^ 2 + s ^ 2) * u + 2 * r * K * v) ^ 2 +
        s ^ 2 * (2 * K ^ 2 + s ^ 2) * v ^ 2 := by
    dsimp only [K]
    ring
  have hrhs_nn : 0 ≤ ((2 + 2 * r ^ 2 + s ^ 2) * u + 2 * r * K * v) ^ 2 +
      s ^ 2 * (2 * K ^ 2 + s ^ 2) * v ^ 2 := by positivity
  have hprod_nn : 0 ≤ (((u + r * v) ^ 2 + s ^ 2 * v ^ 2) * (2 * K) - s ^ 2 * (u ^ 2 + v ^ 2)) *
      (2 + 2 * r ^ 2 + s ^ 2) := hident.symm ▸ hrhs_nn
  have hdiff_nn : 0 ≤ ((u + r * v) ^ 2 + s ^ 2 * v ^ 2) * (2 * K) - s ^ 2 * (u ^ 2 + v ^ 2) :=
    nonneg_of_mul_nonneg_left hprod_nn h2Ks
  linarith

/-- Rank-$(m, n)$ Jacobi--Hermitian lattice theta kernel on $\mathrm{Mat}_{m \times m}(\mathbb{C})$
(\label{def:us-aq-jacobi-theta}). -/
def jacobiHermitianTheta (m n : ℕ) (ω : ℂ) (t : ℝ) (Z : Matrix (Fin m) (Fin n) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∑' Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ),
    weightedGaussianSchwartz m n t (U * quadLatticeMatrix ω Λ + Z)

/-- Unfolding formula for `jacobiHermitianTheta` (\label{def:us-aq-jacobi-theta}). -/
@[simp] theorem jacobiHermitianTheta_apply (m n : ℕ) (ω : ℂ) (t : ℝ)
    (Z : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ) :
    jacobiHermitianTheta m n ω t Z U =
      ∑' Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ),
        weightedGaussianSchwartz m n t (U * quadLatticeMatrix ω Λ + Z) := rfl

/-- Explicit product-geometric majorant $\mathcal{M}_{m, n, \omega, t, Z}(\Lambda)$ for the shifted
Jacobi--Hermitian theta series across all $U \in \mathcal{U}_m$
(\label{thm:us-aq-theta-summable-all-deg}). -/
def jacobiThetaMajorant (m n : ℕ) (ω : ℂ) (t : ℝ) (Z : Matrix (Fin m) (Fin n) ℂ)
    (Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ)) : ℝ :=
  Real.exp ((Real.pi * t) * hermitianTraceNormSq Z) *
    ∏ i : Fin m, ∏ j : Fin n,
      Real.exp (-(Real.pi * t * quadLatticeCoercivityConst ω / 2) *
        (|((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)|))

private lemma summable_exp_neg_mul_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-c * |(k : ℝ)|)) := by
  have hr0 : 0 ≤ Real.exp (-c) := Real.exp_nonneg (-c)
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-c)) ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * |((n : ℤ) : ℝ)|)) := by
    refine hgeom.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    congr 1
    ring
  have hneg : Summable (fun n : ℕ ↦ Real.exp (-c * |((-(n : ℤ) : ℤ) : ℝ)|)) := by
    refine hnat.congr fun n ↦ ?_
    rw [Int.cast_neg, abs_neg]
  exact Summable.of_nat_of_neg hnat hneg

private lemma summable_prod_fin {α : Type*} {g : α → ℝ} (hg_nn : ∀ a, 0 ≤ g a)
    (hg : Summable g) : ∀ d : ℕ, Summable (fun v : Fin d → α ↦ ∏ i : Fin d, g (v i))
  | 0 => hasSum_fintype _ |>.summable
  | d + 1 => by
    have ih := summable_prod_fin hg_nn hg d
    have hprod : Summable (fun p : α × (Fin d → α) ↦ g p.1 * ∏ i : Fin d, g (p.2 i)) :=
      Summable.mul_of_nonneg hg ih hg_nn (fun v ↦ Finset.prod_nonneg fun i _ ↦ hg_nn (v i))
    let e : α × (Fin d → α) ≃ (Fin (d + 1) → α) := Fin.consEquiv (fun _ ↦ α)
    rw [← e.summable_iff]
    refine hprod.congr fun p ↦ ?_
    dsimp only [Function.comp_def, e]
    rw [Fin.prod_univ_succ]
    rfl

/-- For every $(m, n) \in \mathbb{N}^2$, $\mathrm{Im}\,\omega \neq 0$, and $t > 0$, the lattice
majorant `jacobiThetaMajorant` is summable over
$\mathrm{Mat}_{m \times n}(\mathbb{Z} \times \mathbb{Z})$
(\label{thm:us-aq-theta-summable-all-deg}). -/
theorem summable_jacobiThetaMajorant (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0) {t : ℝ} (ht : 0 < t)
    (Z : Matrix (Fin m) (Fin n) ℂ) :
    Summable (jacobiThetaMajorant m n ω t Z) := by
  let κ : ℝ := Real.pi * t * quadLatticeCoercivityConst ω / 2
  have hκ : 0 < κ := by
    dsimp only [κ]
    exact half_pos (mul_pos (mul_pos Real.pi_pos ht) (quadLatticeCoercivityConst_pos hω))
  have h1 : Summable (fun k : ℤ ↦ Real.exp (-κ * |(k : ℝ)|)) := summable_exp_neg_mul_abs_int hκ
  have hpair : Summable (fun p : ℤ × ℤ ↦ Real.exp (-κ * (|(p.1 : ℝ)| + |(p.2 : ℝ)|))) := by
    have hm : Summable (fun p : ℤ × ℤ ↦ Real.exp (-κ * |(p.1 : ℝ)|) *
        Real.exp (-κ * |(p.2 : ℝ)|)) :=
      Summable.mul_of_nonneg h1 h1 (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
    refine hm.congr fun p ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hrow : Summable (fun r : Fin n → ℤ × ℤ ↦
      ∏ j : Fin n, Real.exp (-κ * (|((r j).1 : ℝ)| + |((r j).2 : ℝ)|))) :=
    summable_prod_fin (fun _ ↦ Real.exp_nonneg _) hpair n
  have hmat : Summable (fun Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ) ↦
      ∏ i : Fin m, ∏ j : Fin n, Real.exp (-κ * (|((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)|))) :=
    summable_prod_fin (fun r ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _) hrow m
  exact hmat.mul_left (Real.exp ((Real.pi * t) * hermitianTraceNormSq Z))

private lemma abs_int_le_sq_real (k : ℤ) : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast hk1
    have hsq : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs (k : ℝ)
    nlinarith

private lemma normSq_add_ge_half_sub (z w : ℂ) :
    (1 / 2 : ℝ) * Complex.normSq z - Complex.normSq w ≤ Complex.normSq (z + w) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (z.re + 2 * w.re), sq_nonneg (z.im + 2 * w.im)]

private lemma hermitianTraceNormSq_unitary_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryMatrixSet m) (X : Matrix (Fin m) (Fin n) ℂ) :
    hermitianTraceNormSq (U * X) = hermitianTraceNormSq X := by
  have htr := congrArg Complex.re (trace_conjTranspose_mul_self (U * X))
  rw [conjTranspose_mul_self_of_mem_unitaryMatrixSet hU X, trace_conjTranspose_mul_self,
    Complex.ofReal_re, Complex.ofReal_re] at htr
  exact htr.symm

/-- Uniform Gaussian mode majorization across $U \in \mathcal{U}_m$
(\label{thm:us-aq-theta-summable-all-deg}). -/
theorem norm_weightedGaussianSchwartz_le_majorant (m n : ℕ) (ω : ℂ) {t : ℝ} (ht : 0 ≤ t)
    (Z : Matrix (Fin m) (Fin n) ℂ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryMatrixSet m) (Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ)) :
    ‖weightedGaussianSchwartz m n t (U * quadLatticeMatrix ω Λ + Z)‖ ≤
      jacobiThetaMajorant m n ω t Z Λ := by
  rw [norm_weightedGaussianSchwartz, jacobiThetaMajorant]
  have hexp_prod : Real.exp ((Real.pi * t) * hermitianTraceNormSq Z) *
      (∏ i : Fin m, ∏ j : Fin n,
        Real.exp (-(Real.pi * t * quadLatticeCoercivityConst ω / 2) *
          (|((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)|))) =
      Real.exp ((Real.pi * t) * hermitianTraceNormSq Z +
        ∑ i : Fin m, ∑ j : Fin n,
          (-(Real.pi * t * quadLatticeCoercivityConst ω / 2) *
            (|((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)|))) := by
    have hinner : ∀ i : Fin m,
        (∏ j : Fin n, Real.exp (-(Real.pi * t * quadLatticeCoercivityConst ω / 2) *
          (|((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)|))) =
        Real.exp (∑ j : Fin n, -(Real.pi * t * quadLatticeCoercivityConst ω / 2) *
          (|((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)|)) := fun i ↦ (Real.exp_sum _ _).symm
    simp_rw [hinner, ← Real.exp_sum, ← Real.exp_add]
  rw [hexp_prod]
  apply Real.exp_le_exp.mpr
  have hshift : (1 / 2 : ℝ) * hermitianTraceNormSq (U * quadLatticeMatrix ω Λ) -
      hermitianTraceNormSq Z ≤ hermitianTraceNormSq (U * quadLatticeMatrix ω Λ + Z) := by
    simp only [hermitianTraceNormSq, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.add_apply]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact normSq_add_ge_half_sub _ _
  rw [hermitianTraceNormSq_unitary_mul hU] at hshift
  have hcoerc : quadLatticeCoercivityConst ω *
      (∑ i : Fin m, ∑ j : Fin n, (|((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)|)) ≤
      hermitianTraceNormSq (quadLatticeMatrix ω Λ) := by
    simp only [hermitianTraceNormSq, quadLatticeMatrix, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hc_nn : 0 ≤ quadLatticeCoercivityConst ω := by
      rw [quadLatticeCoercivityConst]
      exact div_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg ω.re, sq_nonneg ω.im])
    have habs : |((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)| ≤
        ((Λ i j).1 : ℝ) ^ 2 + ((Λ i j).2 : ℝ) ^ 2 :=
      add_le_add (abs_int_le_sq_real (Λ i j).1) (abs_int_le_sq_real (Λ i j).2)
    exact (mul_le_mul_of_nonneg_left habs hc_nn).trans (coercive_normSq_quadLatticeEmbed ω (Λ i j))
  have hsum_pull : (∑ i : Fin m, ∑ j : Fin n,
      -(Real.pi * t * quadLatticeCoercivityConst ω / 2) *
        (|((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)|)) =
      -(Real.pi * t * quadLatticeCoercivityConst ω / 2) *
        ∑ i : Fin m, ∑ j : Fin n, (|((Λ i j).1 : ℝ)| + |((Λ i j).2 : ℝ)|) := by
    simp_rw [← Finset.mul_sum]
  rw [hsum_pull]
  have hpit_nn : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht
  nlinarith

/-- Absolute summability of the rank-$(m, n)$ Jacobi--Hermitian theta series for **every**
$(m, n) \in \mathbb{N}^2$ whenever $\mathrm{Im}\,\omega \neq 0$, $t > 0$, and $U \in \mathcal{U}_m$
(\label{thm:us-aq-theta-summable-all-deg}). -/
theorem summable_jacobiHermitianTheta (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0) {t : ℝ} (ht : 0 < t)
    (Z : Matrix (Fin m) (Fin n) ℂ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryMatrixSet m) :
    Summable (fun Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ) ↦
      weightedGaussianSchwartz m n t (U * quadLatticeMatrix ω Λ + Z)) :=
  (summable_jacobiThetaMajorant m n hω ht Z).of_norm_bounded fun Λ ↦
    norm_weightedGaussianSchwartz_le_majorant m n ω ht.le Z hU Λ

/-- Continuity of `jacobiHermitianTheta` on the compact unitary locus $\mathcal{U}_m$ for all
$(m, n) \in \mathbb{N}^2$ (\label{thm:us-aq-theta-summable-all-deg}). -/
theorem continuousOn_jacobiHermitianTheta (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0) {t : ℝ} (ht : 0 < t)
    (Z : Matrix (Fin m) (Fin n) ℂ) :
    ContinuousOn (jacobiHermitianTheta m n ω t Z) (unitaryMatrixSet m) := by
  refine continuousOn_tsum (fun Λ ↦ ?_) (summable_jacobiThetaMajorant m n hω ht Z)
    fun Λ U hU ↦ norm_weightedGaussianSchwartz_le_majorant m n ω ht.le Z hU Λ
  refine Continuous.continuousOn ?_
  unfold weightedGaussianSchwartz
  fun_prop

/-- Continuity of the restricted Jacobi--Hermitian theta kernel on `Matrix.unitaryGroup (Fin m) ℂ`
(\label{thm:us-aq-theta-summable-all-deg}). -/
theorem continuous_jacobiHermitianTheta_unitaryGroup (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0)
    {t : ℝ} (ht : 0 < t) (Z : Matrix (Fin m) (Fin n) ℂ) :
    Continuous (fun u : Matrix.unitaryGroup (Fin m) ℂ ↦ jacobiHermitianTheta m n ω t Z u.1) := by
  refine (continuousOn_jacobiHermitianTheta m n hω ht Z).comp_continuous continuous_subtype_val
    fun u ↦ ?_
  rw [unitaryMatrixSet_eq_unitaryGroup]
  exact u.2

/-- Uniform norm bound on `jacobiHermitianTheta` across all $U \in \mathcal{U}_m$
(\label{thm:us-aq-theta-summable-all-deg}). -/
theorem norm_jacobiHermitianTheta_le (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0) {t : ℝ} (ht : 0 < t)
    (Z : Matrix (Fin m) (Fin n) ℂ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryMatrixSet m) :
    ‖jacobiHermitianTheta m n ω t Z U‖ ≤
      ∑' Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ), jacobiThetaMajorant m n ω t Z Λ := by
  rw [jacobiHermitianTheta_apply]
  have hsum_norm : Summable (fun Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ) ↦
      ‖weightedGaussianSchwartz m n t (U * quadLatticeMatrix ω Λ + Z)‖) :=
    (summable_jacobiHermitianTheta m n hω ht Z hU).norm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans <|
    hsum_norm.tsum_le_tsum (fun Λ ↦ norm_weightedGaussianSchwartz_le_majorant m n ω ht.le Z hU Λ)
      (summable_jacobiThetaMajorant m n hω ht Z)

/-- Unshifted ($Z = 0$) $U(m)$-invariance of `jacobiHermitianTheta`
(\label{thm:us-aq-theta-summable-all-deg}). -/
theorem jacobiHermitianTheta_zero_shift_unitary (m n : ℕ) (ω : ℂ) (t : ℝ)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ unitaryMatrixSet m) :
    jacobiHermitianTheta m n ω t 0 U = jacobiHermitianTheta m n ω t 0 1 := by
  simp only [jacobiHermitianTheta_apply, add_zero, Matrix.one_mul,
    weightedGaussianSchwartz_unitary_mul t hU]

end UnitaryCompactnessAndGaussian

/-! ### 3. Bochner Integrability Over Finite-Measure Quotients and Compact Unitary Instantiation -/

section FiniteMeasureThetaLift

/-- Bochner theta lift $I_\mu(\Theta)(g) = \int_Q \Theta(g, q)\,d\mu(q)$ over a measurable
quotient $(Q, \mu)$ (\label{def:us-aq-theta-lift}). -/
def anisotropicThetaLift {G Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    (Θ : G → Q → ℂ) (g : G) : ℂ :=
  ∫ q, Θ g q ∂μ

/-- Unfolding formula for `anisotropicThetaLift` (\label{def:us-aq-theta-lift}). -/
@[simp] theorem anisotropicThetaLift_apply {G Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    (Θ : G → Q → ℂ) (g : G) :
    anisotropicThetaLift μ Θ g = ∫ q, Θ g q ∂μ := rfl

/-- Normalized left-Haar probability measure on the compact unitary group
`Matrix.unitaryGroup (Fin m) ℂ` (\label{def:us-aq-theta-lift}). -/
def unitaryHaarProb (m : ℕ) : Measure (Matrix.unitaryGroup (Fin m) ℂ) :=
  let _ : CompactSpace (Matrix.unitaryGroup (Fin m) ℂ) := compactSpace_unitaryGroup m
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by
    rw [interior_univ]
    exact ⟨1, trivial⟩⟩

/-- Total mass normalization $\mu_{U(m)}(U(m)) = 1$ (\label{def:us-aq-theta-lift}). -/
theorem unitaryHaarProb_univ (m : ℕ) :
    unitaryHaarProb m Set.univ = 1 := by
  let _ : CompactSpace (Matrix.unitaryGroup (Fin m) ℂ) := compactSpace_unitaryGroup m
  simpa [unitaryHaarProb] using
    (Measure.haarMeasure_self (K₀ := (⟨⟨Set.univ, isCompact_univ⟩, by
      rw [interior_univ]
      exact ⟨1, trivial⟩⟩ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin m) ℂ))))

/-- Probability-measure theorem on `unitaryHaarProb m` (\label{def:us-aq-theta-lift}). -/
theorem isProbabilityMeasure_unitaryHaarProb (m : ℕ) :
    IsProbabilityMeasure (unitaryHaarProb m) :=
  ⟨unitaryHaarProb_univ m⟩

local instance instIsProbabilityMeasureUnitaryHaarProb (m : ℕ) :
    IsProbabilityMeasure (unitaryHaarProb m) :=
  isProbabilityMeasure_unitaryHaarProb m

/-- Compact unitary theta lift $I_{m, n}^{\mathrm{cpt}}(\omega, Z; t)$ over $U(m)$ against
`unitaryHaarProb m` (\label{def:us-aq-theta-lift}). -/
def compactUnitaryThetaLift (m n : ℕ) (ω : ℂ) (Z : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) : ℂ :=
  anisotropicThetaLift (unitaryHaarProb m)
    (fun s (u : Matrix.unitaryGroup (Fin m) ℂ) ↦ jacobiHermitianTheta m n ω s Z u.1) t

/-- Unfolding formula for `compactUnitaryThetaLift` (\label{def:us-aq-theta-lift}). -/
@[simp] theorem compactUnitaryThetaLift_apply (m n : ℕ) (ω : ℂ)
    (Z : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    compactUnitaryThetaLift m n ω Z t =
      ∫ u : Matrix.unitaryGroup (Fin m) ℂ,
        jacobiHermitianTheta m n ω t Z u.1 ∂(unitaryHaarProb m) := rfl

/-- Over any finite measure space $(Q, \mu)$, an almost-everywhere strongly measurable theta kernel
uniformly bounded by $M(g)$ is Bochner integrable (\label{thm:us-aq-bochner-fubini}). -/
theorem integrable_theta_of_uniform_bound {G Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    [IsFiniteMeasure μ] {Θ : G → Q → ℂ} {M : G → ℝ} (g : G)
    (hmeas : AEStronglyMeasurable (Θ g) μ) (hbound : ∀ q : Q, ‖Θ g q‖ ≤ M g) :
    Integrable (Θ g) μ :=
  Integrable.of_bound hmeas (M g) (Eventually.of_forall hbound)

/-- Volume-majorant norm bound $\|I_\mu(\Theta)(g)\| \le \mu(Q)_{\mathbb{R}} \cdot M(g)$
(\label{thm:us-aq-bochner-fubini}). -/
theorem norm_anisotropicThetaLift_le {G Q : Type*} [MeasurableSpace Q] (μ : Measure Q)
    [IsFiniteMeasure μ] {Θ : G → Q → ℂ} {M : G → ℝ} (g : G)
    (hbound : ∀ q : Q, ‖Θ g q‖ ≤ M g) :
    ‖anisotropicThetaLift μ Θ g‖ ≤ (μ Set.univ).toReal * M g := by
  rw [anisotropicThetaLift_apply, mul_comm]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hbound)).trans_eq
    (by rw [Measure.real])

/-- Modewise Bochner integrability for a uniformly majorized lattice expansion over a finite
measure space (\label{thm:us-aq-bochner-fubini}). -/
theorem integrable_lattice_mode_of_bound {G Q ι : Type*} [MeasurableSpace Q] (μ : Measure Q)
    [IsFiniteMeasure μ] {F : G → Q → ι → ℂ} {B : G → ι → ℝ} (g : G)
    (hmeas : ∀ x : ι, AEStronglyMeasurable (fun q ↦ F g q x) μ)
    (hbound : ∀ x : ι, ∀ q : Q, ‖F g q x‖ ≤ B g x) (x : ι) :
    Integrable (fun q ↦ F g q x) μ :=
  Integrable.of_bound (hmeas x) (B g x) (Eventually.of_forall (hbound x))

private lemma summable_integral_norm_of_bound {G Q ι : Type*} [MeasurableSpace Q] (μ : Measure Q)
    [IsFiniteMeasure μ] {F : G → Q → ι → ℂ} {B : G → ι → ℝ} (g : G)
    (hmeas : ∀ x : ι, AEStronglyMeasurable (fun q ↦ F g q x) μ)
    (hbound : ∀ x : ι, ∀ q : Q, ‖F g q x‖ ≤ B g x) (hsum : Summable (B g)) :
    Summable (fun x : ι ↦ ∫ q, ‖F g q x‖ ∂μ) := by
  refine (hsum.mul_right (μ.real Set.univ)).of_nonneg_of_le
    (fun x ↦ integral_nonneg fun q ↦ norm_nonneg (F g q x)) fun x ↦ ?_
  have hint := (integrable_lattice_mode_of_bound μ g hmeas hbound x).norm
  have hle := integral_mono hint (integrable_const (B g x)) (hbound x)
  rwa [integral_const, smul_eq_mul, mul_comm] at hle

/-- Absolute summability of modewise orbital integrals over a finite measure space
(\label{thm:us-aq-bochner-fubini}). -/
theorem summable_norm_integral_lattice_mode {G Q ι : Type*} [MeasurableSpace Q] (μ : Measure Q)
    [IsFiniteMeasure μ] {F : G → Q → ι → ℂ} {B : G → ι → ℝ} (g : G)
    (hmeas : ∀ x : ι, AEStronglyMeasurable (fun q ↦ F g q x) μ)
    (hbound : ∀ x : ι, ∀ q : Q, ‖F g q x‖ ≤ B g x) (hsum : Summable (B g)) :
    Summable (fun x : ι ↦ ‖∫ q, F g q x ∂μ‖) :=
  (summable_integral_norm_of_bound μ g hmeas hbound hsum).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun x ↦ norm_integral_le_integral_norm (fun q ↦ F g q x)

/-- Dominated Fubini--Tonelli interchange between finite-measure Bochner integration and infinite
lattice summation (\label{thm:us-aq-bochner-fubini}). -/
theorem anisotropicThetaLift_tsum_eq {G Q ι : Type*} [Countable ι] [MeasurableSpace Q]
    (μ : Measure Q) [IsFiniteMeasure μ] {F : G → Q → ι → ℂ} {B : G → ι → ℝ} (g : G)
    (hmeas : ∀ x : ι, AEStronglyMeasurable (fun q ↦ F g q x) μ)
    (hbound : ∀ x : ι, ∀ q : Q, ‖F g q x‖ ≤ B g x) (hsum : Summable (B g)) :
    anisotropicThetaLift μ (fun g' q ↦ ∑' x : ι, F g' q x) g =
      ∑' x : ι, ∫ q, F g q x ∂μ := by
  rw [anisotropicThetaLift_apply]
  exact (integral_tsum_of_summable_integral_norm
    (integrable_lattice_mode_of_bound μ g hmeas hbound)
    (summable_integral_norm_of_bound μ g hmeas hbound hsum)).symm

/-- Unconditional Bochner integrability of the Jacobi--Hermitian theta kernel against
`unitaryHaarProb m` for **every** $(m, n) \in \mathbb{N}^2$
(\label{thm:us-aq-compact-unitary-lift}). -/
theorem integrable_jacobiHermitianTheta_unitaryHaarProb (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0)
    {t : ℝ} (ht : 0 < t) (Z : Matrix (Fin m) (Fin n) ℂ) :
    Integrable (fun u : Matrix.unitaryGroup (Fin m) ℂ ↦ jacobiHermitianTheta m n ω t Z u.1)
      (unitaryHaarProb m) := by
  refine integrable_theta_of_uniform_bound (unitaryHaarProb m)
    (Θ := fun s (u : Matrix.unitaryGroup (Fin m) ℂ) ↦ jacobiHermitianTheta m n ω s Z u.1)
    (M := fun s ↦ ∑' Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ), jacobiThetaMajorant m n ω s Z Λ) t
    (continuous_jacobiHermitianTheta_unitaryGroup m n hω ht Z).aestronglyMeasurable fun u ↦ ?_
  have hu : u.1 ∈ unitaryMatrixSet m := by
    rw [unitaryMatrixSet_eq_unitaryGroup]
    exact u.2
  exact norm_jacobiHermitianTheta_le m n hω ht Z hu

/-- Uniform majorant bound on `compactUnitaryThetaLift` for all $(m, n) \in \mathbb{N}^2$
(\label{thm:us-aq-compact-unitary-lift}). -/
theorem norm_compactUnitaryThetaLift_le (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0)
    {t : ℝ} (ht : 0 < t) (Z : Matrix (Fin m) (Fin n) ℂ) :
    ‖compactUnitaryThetaLift m n ω Z t‖ ≤
      ∑' Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ), jacobiThetaMajorant m n ω t Z Λ := by
  have hle := norm_anisotropicThetaLift_le (unitaryHaarProb m)
    (Θ := fun s (u : Matrix.unitaryGroup (Fin m) ℂ) ↦ jacobiHermitianTheta m n ω s Z u.1)
    (M := fun s ↦ ∑' Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ), jacobiThetaMajorant m n ω s Z Λ) t
    fun u ↦ norm_jacobiHermitianTheta_le m n hω ht Z
      (by rw [unitaryMatrixSet_eq_unitaryGroup]
          exact u.2)
  simpa [compactUnitaryThetaLift, unitaryHaarProb_univ] using hle

/-- Term-by-term orbital integral expansion of `compactUnitaryThetaLift` for all
$(m, n) \in \mathbb{N}^2$ (\label{thm:us-aq-compact-unitary-lift}). -/
theorem compactUnitaryThetaLift_tsum_eq (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0)
    {t : ℝ} (ht : 0 < t) (Z : Matrix (Fin m) (Fin n) ℂ) :
    compactUnitaryThetaLift m n ω Z t =
      ∑' Λ : Matrix (Fin m) (Fin n) (ℤ × ℤ),
        ∫ u : Matrix.unitaryGroup (Fin m) ℂ,
          weightedGaussianSchwartz m n t (u.1 * quadLatticeMatrix ω Λ + Z)
            ∂(unitaryHaarProb m) := by
  have hcnt : Countable (Matrix (Fin m) (Fin n) (ℤ × ℤ)) :=
    inferInstanceAs (Countable (Fin m → Fin n → ℤ × ℤ))
  refine @anisotropicThetaLift_tsum_eq _ _ _ hcnt _ (unitaryHaarProb m) _
    (fun s (u : Matrix.unitaryGroup (Fin m) ℂ) Λ ↦
      weightedGaussianSchwartz m n s (u.1 * quadLatticeMatrix ω Λ + Z))
    (fun s Λ ↦ jacobiThetaMajorant m n ω s Z Λ) t
    (fun Λ ↦ ?_) (fun Λ u ↦ ?_) (summable_jacobiThetaMajorant m n hω ht Z)
  · refine Continuous.aestronglyMeasurable ?_
    unfold weightedGaussianSchwartz
    fun_prop
  · have hu : u.1 ∈ unitaryMatrixSet m := by
      rw [unitaryMatrixSet_eq_unitaryGroup]
      exact u.2
    exact norm_weightedGaussianSchwartz_le_majorant m n ω ht.le Z hu Λ

/-- At zero shift $Z = 0$, the Haar probability theta lift over $U(m)$ equals the identity-matrix
theta value $\Theta_{m, n}(I_m; \omega, t, 0)$ (\label{thm:us-aq-compact-unitary-lift}). -/
theorem compactUnitaryThetaLift_zero_shift (m n : ℕ) (ω : ℂ) (t : ℝ) :
    compactUnitaryThetaLift m n ω 0 t = jacobiHermitianTheta m n ω t 0 1 := by
  rw [compactUnitaryThetaLift_apply]
  refine integral_eq_const (Eventually.of_forall fun u ↦ ?_)
  have hu : u.1 ∈ unitaryMatrixSet m := by
    rw [unitaryMatrixSet_eq_unitaryGroup]
    exact u.2
  exact jacobiHermitianTheta_zero_shift_unitary m n ω t hu

/-- Strict lower bound $\mathrm{Re}\,I_{m, n}^{\mathrm{cpt}}(\omega, 0; t) \ge 1$ for every
$(m, n) \in \mathbb{N}^2$, $\mathrm{Im}\,\omega \neq 0$, and $t > 0$
(\label{thm:us-aq-compact-unitary-lift}). -/
theorem one_le_re_compactUnitaryThetaLift_zero_shift (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    1 ≤ (compactUnitaryThetaLift m n ω 0 t).re := by
  rw [compactUnitaryThetaLift_zero_shift]
  let g : Matrix (Fin m) (Fin n) (ℤ × ℤ) → ℝ := fun Λ ↦
    Real.exp (-(Real.pi * t) * hermitianTraceNormSq (quadLatticeMatrix ω Λ))
  have hg_sum : Summable g := by
    refine (summable_jacobiThetaMajorant m n hω ht 0).of_nonneg_of_le
      (fun _ ↦ Real.exp_nonneg _) fun Λ ↦ ?_
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ∈ unitaryMatrixSet m := by simp
    have hle := norm_weightedGaussianSchwartz_le_majorant m n ω ht.le 0 h1 Λ
    simpa [g, norm_weightedGaussianSchwartz] using hle
  have htheta_eq : jacobiHermitianTheta m n ω t 0 1 = ((∑' Λ, g Λ : ℝ) : ℂ) := by
    rw [jacobiHermitianTheta_apply, Complex.ofReal_tsum]
    refine tsum_congr fun Λ ↦ ?_
    rw [Matrix.one_mul, add_zero, weightedGaussianSchwartz_eq_ofReal_exp]
  rw [htheta_eq, Complex.ofReal_re]
  have hg0 : g 0 = 1 := by
    simp [g, quadLatticeMatrix, quadLatticeEmbed, hermitianTraceNormSq]
  rw [← hg0]
  exact hg_sum.le_tsum 0 fun Λ _ ↦ Real.exp_nonneg _

/-- Nonvanishing of the unshifted compact unitary theta lift $I_{m, n}^{\mathrm{cpt}}(\omega, 0; t)$
for all $(m, n) \in \mathbb{N}^2$ (\label{thm:us-aq-compact-unitary-lift}). -/
theorem compactUnitaryThetaLift_zero_shift_ne_zero (m n : ℕ) {ω : ℂ} (hω : ω.im ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    compactUnitaryThetaLift m n ω 0 t ≠ 0 := by
  intro h0
  have h1 := one_le_re_compactUnitaryThetaLift_zero_shift m n hω ht
  rw [h0, Complex.zero_re] at h1
  linarith

end FiniteMeasureThetaLift

/-! ### 4. Beyond-Split-Range Definite Witnesses and the Split Hyperbolic Counterexample -/

section WitnessesAndHyperbolicCounterexample

/-- Concrete beyond-split-range witness ($m = 1, n = 3$, so $m = 1 < 2n = 6$): the definite $U(1)$
Gaussian theta lift in Siegel degree $3$ is summable, Bochner integrable, commutes with lattice
summation, and satisfies $\mathrm{Re}\,I_{1, 3}^{\mathrm{cpt}}(i, 0; 1) \ge 1$
(\label{cor:us-aq-beyond-split-witnesses}). -/
theorem u1_deg3_thetaLift_converges :
    1 < 2 * 3 ∧
      Summable (fun Λ : Matrix (Fin 1) (Fin 3) (ℤ × ℤ) ↦
        weightedGaussianSchwartz 1 3 1 (quadLatticeMatrix Complex.I Λ)) ∧
      Integrable
        (fun u : Matrix.unitaryGroup (Fin 1) ℂ ↦ jacobiHermitianTheta 1 3 Complex.I 1 0 u.1)
        (unitaryHaarProb 1) ∧
      compactUnitaryThetaLift 1 3 Complex.I 0 1 =
        (∑' Λ : Matrix (Fin 1) (Fin 3) (ℤ × ℤ),
          ∫ u : Matrix.unitaryGroup (Fin 1) ℂ,
            weightedGaussianSchwartz 1 3 1 (u.1 * quadLatticeMatrix Complex.I Λ + 0)
              ∂(unitaryHaarProb 1)) ∧
      1 ≤ (compactUnitaryThetaLift 1 3 Complex.I 0 1).re := by
  have hI : Complex.I.im ≠ 0 := by simp
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ unitaryMatrixSet 1 := by simp
  refine ⟨by norm_num, ?_, integrable_jacobiHermitianTheta_unitaryHaarProb 1 3 hI one_pos 0,
    compactUnitaryThetaLift_tsum_eq 1 3 hI one_pos 0,
    one_le_re_compactUnitaryThetaLift_zero_shift 1 3 hI one_pos⟩
  simpa using summable_jacobiHermitianTheta 1 3 hI one_pos 0 h1

/-- Concrete beyond-split-range witness ($m = 2, n = 4$, so $m = 2 < 2n = 8$): the definite $U(2)$
Eisenstein theta lift in Siegel degree $4$ ($\omega = (1 + i\sqrt{3})/2$) is summable, Bochner
integrable, commutes with lattice summation, and satisfies
$\mathrm{Re}\,I_{2, 4}^{\mathrm{cpt}}(\omega, 0; 1) \ge 1$
(\label{cor:us-aq-beyond-split-witnesses}). -/
theorem u2_deg4_thetaLift_converges :
    let ω : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
    2 < 2 * 4 ∧
      Summable (fun Λ : Matrix (Fin 2) (Fin 4) (ℤ × ℤ) ↦
        weightedGaussianSchwartz 2 4 1 (quadLatticeMatrix ω Λ)) ∧
      Integrable
        (fun u : Matrix.unitaryGroup (Fin 2) ℂ ↦ jacobiHermitianTheta 2 4 ω 1 0 u.1)
        (unitaryHaarProb 2) ∧
      compactUnitaryThetaLift 2 4 ω 0 1 =
        (∑' Λ : Matrix (Fin 2) (Fin 4) (ℤ × ℤ),
          ∫ u : Matrix.unitaryGroup (Fin 2) ℂ,
            weightedGaussianSchwartz 2 4 1 (u.1 * quadLatticeMatrix ω Λ + 0)
              ∂(unitaryHaarProb 2)) ∧
      1 ≤ (compactUnitaryThetaLift 2 4 ω 0 1).re := by
  let ω : ℂ := (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
  have hω : ω.im ≠ 0 := by
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have him : ω.im = Real.sqrt 3 / 2 := by
      simp [ω]
    linarith
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryMatrixSet 2 := by simp
  refine ⟨by norm_num, ?_, integrable_jacobiHermitianTheta_unitaryHaarProb 2 4 hω one_pos 0,
    compactUnitaryThetaLift_tsum_eq 2 4 hω one_pos 0,
    one_le_re_compactUnitaryThetaLift_zero_shift 2 4 hω one_pos⟩
  simpa using summable_jacobiHermitianTheta 2 4 hω one_pos 0 h1

/-- Complex conjugation $\tau(z) = \overline{z}$ as a $\mathbb{Q}$-algebra equivalence of
$\mathbb{C}$ (\label{def:us-aq-hyperbolic-vs-definite}). -/
def complexConjEquiv : ℂ ≃ₐ[ℚ] ℂ :=
  Complex.conjAe.restrictScalars ℚ

/-- Positive-definite Euclidean Hermitian space $H_m^+$ on $\mathbb{C}^m$ with form
$h_m^+(z, w) = \sum_{i = 1}^m z_i \overline{w_i}$ (\label{def:us-aq-hyperbolic-vs-definite}). -/
def definiteComplexHermitian (m : ℕ) :
    UnitaryShimura.HermitianSpace ℂ complexConjEquiv (Fin m → ℂ) where
  form :=
    { toFun := fun z ↦
        { toFun := fun w ↦ ∑ i : Fin m, z i * starRingEnd ℂ (w i)
          map_add' := fun w₁ w₂ ↦ by
            simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w ↦ by
            change (∑ i : Fin m, z i * starRingEnd ℂ (c * w i)) =
              starRingEnd ℂ c * ∑ i : Fin m, z i * starRingEnd ℂ (w i)
            simp only [map_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun w ↦ by
        change (∑ i : Fin m, (z₁ i + z₂ i) * starRingEnd ℂ (w i)) =
          (∑ i : Fin m, z₁ i * starRingEnd ℂ (w i)) + ∑ i : Fin m, z₂ i * starRingEnd ℂ (w i)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := fun c z ↦ LinearMap.ext fun w ↦ by
        change (∑ i : Fin m, (c * z i) * starRingEnd ℂ (w i)) =
          c * ∑ i : Fin m, z i * starRingEnd ℂ (w i)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  symm := fun z w ↦ by
    change (∑ i : Fin m, w i * starRingEnd ℂ (z i)) =
      starRingEnd ℂ (∑ i : Fin m, z i * starRingEnd ℂ (w i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  nondegenerate := fun z hz ↦ by
    funext i
    have hi := hz (Pi.single i (1 : ℂ))
    have hsum :
        (∑ k : Fin m, z k * starRingEnd ℂ ((Pi.single i (1 : ℂ) : Fin m → ℂ) k)) = z i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro hi_abs
        exact absurd (Finset.mem_univ i) hi_abs
    rwa [← hsum]

/-- Evaluation of `definiteComplexHermitian` (\label{def:us-aq-hyperbolic-vs-definite}). -/
@[simp] theorem definiteComplexHermitian_form (m : ℕ) (z w : Fin m → ℂ) :
    (definiteComplexHermitian m).form z w = ∑ i : Fin m, z i * starRingEnd ℂ (w i) := rfl

/-- Diagonal split hyperbolic Hermitian plane $H_{\mathrm{hyp}}$ on $\mathbb{C}^2$ with form
$h_{\mathrm{hyp}}(z, w) = z_0 \overline{w_0} - z_1 \overline{w_1}$
(\label{def:us-aq-hyperbolic-vs-definite}). -/
def splitHyperbolicHermitian :
    UnitaryShimura.HermitianSpace ℂ complexConjEquiv (Fin 2 → ℂ) where
  form :=
    { toFun := fun z ↦
        { toFun := fun w ↦ z 0 * starRingEnd ℂ (w 0) - z 1 * starRingEnd ℂ (w 1)
          map_add' := fun w₁ w₂ ↦ by simp only [Pi.add_apply, map_add, mul_add, sub_add_sub_comm]
          map_smul' := fun c w ↦ by
            change z 0 * starRingEnd ℂ (c * w 0) - z 1 * starRingEnd ℂ (c * w 1) =
              starRingEnd ℂ c * (z 0 * starRingEnd ℂ (w 0) - z 1 * starRingEnd ℂ (w 1))
            rw [map_mul, map_mul]
            ring }
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun w ↦ by
        change (z₁ 0 + z₂ 0) * _ - (z₁ 1 + z₂ 1) * _ = (z₁ 0 * _ - z₁ 1 * _) + (z₂ 0 * _ - z₂ 1 * _)
        ring
      map_smul' := fun c z ↦ LinearMap.ext fun w ↦ by
        change (c * z 0) * _ - (c * z 1) * _ = c * (z 0 * _ - z 1 * _)
        ring }
  symm := fun z w ↦ by
    change w 0 * starRingEnd ℂ (z 0) - w 1 * starRingEnd ℂ (z 1) =
      starRingEnd ℂ (z 0 * starRingEnd ℂ (w 0) - z 1 * starRingEnd ℂ (w 1))
    rw [map_sub, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]
    ring
  nondegenerate := fun z hz ↦ by
    have h0 : z 0 = 0 := by
      have hm : z 0 * starRingEnd ℂ ((![1, 0] : Fin 2 → ℂ) 0) -
          z 1 * starRingEnd ℂ ((![1, 0] : Fin 2 → ℂ) 1) = 0 := hz ![1, 0]
      simpa using hm
    have h1 : z 1 = 0 := by
      have hm : z 0 * starRingEnd ℂ ((![0, 1] : Fin 2 → ℂ) 0) -
          z 1 * starRingEnd ℂ ((![0, 1] : Fin 2 → ℂ) 1) = 0 := hz ![0, 1]
      simpa using hm
    funext i
    exact Fin.cases h0 (fun j ↦ Fin.cases h1 (fun k : Fin 0 ↦ k.elim0) j) i

/-- Evaluation of `splitHyperbolicHermitian` (\label{def:us-aq-hyperbolic-vs-definite}). -/
@[simp] theorem splitHyperbolicHermitian_form (z w : Fin 2 → ℂ) :
    splitHyperbolicHermitian.form z w =
      z 0 * starRingEnd ℂ (w 0) - z 1 * starRingEnd ℂ (w 1) := rfl

/-- Off-diagonal hyperbolic Hermitian plane $H_{\mathrm{off}}$ on $\mathbb{C}^2$ with form
$h_{\mathrm{off}}(z, w) = z_0 \overline{w_1} + z_1 \overline{w_0}$
(\label{def:us-aq-hyperbolic-vs-definite}). -/
def offDiagHyperbolicHermitian :
    UnitaryShimura.HermitianSpace ℂ complexConjEquiv (Fin 2 → ℂ) where
  form :=
    { toFun := fun z ↦
        { toFun := fun w ↦ z 0 * starRingEnd ℂ (w 1) + z 1 * starRingEnd ℂ (w 0)
          map_add' := fun w₁ w₂ ↦ by simp only [Pi.add_apply, map_add, mul_add, add_add_add_comm]
          map_smul' := fun c w ↦ by
            change z 0 * starRingEnd ℂ (c * w 1) + z 1 * starRingEnd ℂ (c * w 0) =
              starRingEnd ℂ c * (z 0 * starRingEnd ℂ (w 1) + z 1 * starRingEnd ℂ (w 0))
            rw [map_mul, map_mul]
            ring }
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun w ↦ by
        change (z₁ 0 + z₂ 0) * _ + (z₁ 1 + z₂ 1) * _ = (z₁ 0 * _ + z₁ 1 * _) + (z₂ 0 * _ + z₂ 1 * _)
        ring
      map_smul' := fun c z ↦ LinearMap.ext fun w ↦ by
        change (c * z 0) * _ + (c * z 1) * _ = c * (z 0 * _ + z 1 * _)
        ring }
  symm := fun z w ↦ by
    change w 0 * starRingEnd ℂ (z 1) + w 1 * starRingEnd ℂ (z 0) =
      starRingEnd ℂ (z 0 * starRingEnd ℂ (w 1) + z 1 * starRingEnd ℂ (w 0))
    rw [map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]
    ring
  nondegenerate := fun z hz ↦ by
    have h0 : z 0 = 0 := by
      have hm : z 0 * starRingEnd ℂ ((![0, 1] : Fin 2 → ℂ) 1) +
          z 1 * starRingEnd ℂ ((![0, 1] : Fin 2 → ℂ) 0) = 0 := hz ![0, 1]
      simpa using hm
    have h1 : z 1 = 0 := by
      have hm : z 0 * starRingEnd ℂ ((![1, 0] : Fin 2 → ℂ) 1) +
          z 1 * starRingEnd ℂ ((![1, 0] : Fin 2 → ℂ) 0) = 0 := hz ![1, 0]
      simpa using hm
    funext i
    exact Fin.cases h0 (fun j ↦ Fin.cases h1 (fun k : Fin 0 ↦ k.elim0) j) i

/-- Evaluation of `offDiagHyperbolicHermitian` (\label{def:us-aq-hyperbolic-vs-definite}). -/
@[simp] theorem offDiagHyperbolicHermitian_form (z w : Fin 2 → ℂ) :
    offDiagHyperbolicHermitian.form z w =
      z 0 * starRingEnd ℂ (w 1) + z 1 * starRingEnd ℂ (w 0) := rfl

private lemma definiteComplexHermitian_self_re (m : ℕ) (z : Fin m → ℂ) :
    ((definiteComplexHermitian m).form z z).re = ∑ i : Fin m, Complex.normSq (z i) := by
  simp only [definiteComplexHermitian_form, Complex.mul_conj, ← Complex.ofReal_sum,
    Complex.ofReal_re]

/-- Positive-definite Euclidean Hermitian space $H_m^+$ is anisotropic for all $m \in \mathbb{N}$
(\label{thm:us-aq-hyperbolic-sharpness}). -/
theorem isAnisotropicHermitian_definiteComplex (m : ℕ) :
    IsAnisotropicHermitian (definiteComplexHermitian m) := fun z hz ↦ by
  have hre := congrArg Complex.re hz
  rw [definiteComplexHermitian_self_re, Complex.zero_re] at hre
  have hall0 : ∀ i ∈ Finset.univ, Complex.normSq (z i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (z i)).mp hre
  funext i
  exact Complex.normSq_eq_zero.mp (hall0 i (Finset.mem_univ i))

/-- Every real Hermitian level set $\{z \in \mathbb{C}^m \mid h_m^+(z, z) = r\}$ of the
positive-definite Euclidean Hermitian space is compact (\label{thm:us-aq-hyperbolic-sharpness}). -/
theorem isCompact_definiteComplexLevelSet (m : ℕ) (r : ℝ) :
    IsCompact {z : Fin m → ℂ | (definiteComplexHermitian m).form z z = (r : ℂ)} := by
  have hclosed : IsClosed {z : Fin m → ℂ | (definiteComplexHermitian m).form z z = (r : ℂ)} := by
    have hcont : Continuous (fun z : Fin m → ℂ ↦ (definiteComplexHermitian m).form z z) := by
      simp_rw [definiteComplexHermitian_form]
      fun_prop
    exact isClosed_eq hcont continuous_const
  by_cases hr : 0 ≤ r
  · let B : Set (Fin m → ℂ) := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) (Real.sqrt r)
    have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) (Real.sqrt r)
    refine hB.of_isClosed_subset hclosed fun z hz i _ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre := congrArg Complex.re hz
    rw [definiteComplexHermitian_self_re, Complex.ofReal_re] at hre
    have hle : Complex.normSq (z i) ≤ r := by
      rw [← hre]
      exact Finset.single_le_sum (fun k _ ↦ Complex.normSq_nonneg (z k)) (Finset.mem_univ i)
    rw [Complex.normSq_eq_norm_sq] at hle
    exact Real.le_sqrt_of_sq_le hle
  · have hemp : {z : Fin m → ℂ | (definiteComplexHermitian m).form z z = (r : ℂ)} = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have hre := congrArg Complex.re hz
      rw [definiteComplexHermitian_self_re, Complex.ofReal_re] at hre
      have hnn : 0 ≤ ∑ i : Fin m, Complex.normSq (z i) :=
        Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (z i)
      linarith
    rw [hemp]
    exact isCompact_empty

/-- Sharpness counterexample ($r = 1$): the diagonal split hyperbolic plane $H_{\mathrm{hyp}}$ is
not anisotropic, witnessed by the isotropic vector $(1, 1) \neq 0$
(\label{thm:us-aq-hyperbolic-sharpness}). -/
theorem not_isAnisotropicHermitian_splitHyperbolic :
    ¬ IsAnisotropicHermitian splitHyperbolicHermitian := by
  intro haniso
  have hiso : splitHyperbolicHermitian.form ![1, 1] ![1, 1] = 0 := by simp
  have hzero := haniso ![1, 1] hiso
  have h0 := congrFun hzero 0
  simp at h0

/-- Sharpness counterexample ($r = 1$): the off-diagonal hyperbolic plane $H_{\mathrm{off}}$ is
not anisotropic, witnessed by the isotropic vector $(1, 0) \neq 0$
(\label{thm:us-aq-hyperbolic-sharpness}). -/
theorem not_isAnisotropicHermitian_offDiagHyperbolic :
    ¬ IsAnisotropicHermitian offDiagHyperbolicHermitian := by
  intro haniso
  have hiso : offDiagHyperbolicHermitian.form ![1, 0] ![1, 0] = 0 := by simp
  have hzero := haniso ![1, 0] hiso
  have h0 := congrFun hzero 0
  simp at h0

/-- The isotropic null cone $\{z \in \mathbb{C}^2 \mid h_{\mathrm{hyp}}(z, z) = 0\}$ of the split
hyperbolic plane is unbounded, hence **not** compact (\label{thm:us-aq-hyperbolic-sharpness}). -/
theorem not_isCompact_splitHyperbolicNullCone :
    ¬ IsCompact {z : Fin 2 → ℂ | splitHyperbolicHermitian.form z z = 0} := by
  intro hcpt
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall (0 : Fin 2 → ℂ)
  let c : ℝ := max R 0 + 1
  have hc_pos : 0 < c := by positivity
  let v : Fin 2 → ℂ := ![(c : ℂ), (c : ℂ)]
  have hv_mem : v ∈ {z : Fin 2 → ℂ | splitHyperbolicHermitian.form z z = 0} := by
    simp [v]
  have hv_ball : v ∈ Metric.closedBall (0 : Fin 2 → ℂ) R := hR hv_mem
  rw [Metric.mem_closedBall, dist_zero_right] at hv_ball
  have hv0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
  have hnorm_c : ‖v 0‖ = c := by
    simp only [v, Matrix.cons_val_zero, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  have hle_max : R ≤ max R 0 := le_max_left R 0
  linarith

/-- The naive unmajorized hyperbolic lattice sum
$\sum_{(a, b) \in \mathbb{Z}^2} \exp(-\pi(a^2 - b^2))$ diverges because the diagonal isotropic ray
$(k, k)$ contributes $1$ infinitely often (\label{thm:us-aq-hyperbolic-sharpness}). -/
theorem not_summable_splitHyperbolicGaussian :
    ¬ Summable (fun p : ℤ × ℤ ↦ Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2))) := by
  intro hsum
  let diag : ℕ → ℤ × ℤ := fun k ↦ ((k : ℤ), (k : ℤ))
  have hdiag_inj : Function.Injective diag :=
    fun _ _ h ↦ Int.ofNat_inj.mp (Prod.mk.inj h).1
  have hdiag : Summable ((fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2))) ∘ diag) :=
    hsum.comp_injective hdiag_inj
  have hconst : ((fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2))) ∘ diag) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    funext k
    simp [diag]
  rw [hconst] at hdiag
  exact one_ne_zero (tendsto_const_nhds_iff.mp hdiag.tendsto_atTop_zero)

end WitnessesAndHyperbolicCounterexample

end UnitaryShimura.AnisotropicQuotient
