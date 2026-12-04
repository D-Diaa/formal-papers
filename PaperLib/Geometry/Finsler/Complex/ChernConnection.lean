module

public import PaperLib.Geometry.Finsler.Complex.Metric
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Chern–Finsler Connection, Euler Identities, Geodesic Spray, and Holomorphic Curvature

Foundational coordinate theory of the Chern–Finsler nonlinear and linear connections, the Cartan
torsion tensor, Euler homogeneity identities for `G = F^2`, the complex geodesic spray,
Chern–Finsler curvature and holomorphic sectional curvature, and the hierarchy of special complex
Finsler metrics (complex Berwald, strongly Kähler, Kähler, and weakly Kähler, including automatic
strong Kählerianity in complex dimension `1`). All results are proved under standard Lean axioms.

## Main declarations

- **Chern–Finsler connection & Cartan torsion**: `ComplexFinsler.nonlinearConn`,
  `ComplexFinsler.contDiffAt_nonlinearConn_entry`, `ComplexFinsler.chernConnCoeff`,
  `ComplexFinsler.cartanCoeff`.
- **Euler homogeneity identities**: `ComplexFinsler.sum_repr_mul_partialW_coordSqNorm`,
  `ComplexFinsler.sum_conj_repr_mul_partialWBar_coordSqNorm`,
  `ComplexFinsler.sum_repr_mul_metricTensor`,
  `ComplexFinsler.sum_conj_repr_mul_metricTensor`,
  `ComplexFinsler.sum_repr_mul_partialW_partialW_coordSqNorm`,
  `ComplexFinsler.sum_repr_mul_partialW_metricTensor`,
  `ComplexFinsler.sum_conj_repr_mul_partialWBar_metricTensor`.
- **Complex geodesic spray & curvature**: `ComplexFinsler.sprayCoord`,
  `ComplexFinsler.complexSprayInChart`, `ComplexFinsler.complexSpray`,
  `ComplexFinsler.curvatureCoeff`, `ComplexFinsler.holomorphicSectionalCurvatureCoord`,
  `ComplexFinsler.holomorphicSectionalCurvature`.
- **Special classes of complex Finsler metrics**: `ComplexFinsler.IsComplexBerwald`,
  `ComplexFinsler.IsStronglyKahler`, `ComplexFinsler.IsKahler`, `ComplexFinsler.IsWeaklyKahler`,
  `ComplexFinsler.IsStronglyKahler.isKahler`, `ComplexFinsler.IsKahler.isWeaklyKahler`,
  `ComplexFinsler.isStronglyKahler_of_finrank_eq_one`.

## Source correspondence

- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Math. 1591,
  Springer, 1994, Chapter 2 (Sections 2.3–2.5).
-/

@[expose] public section

open Bundle Complex ComplexConjugate Filter Function Manifold Matrix Module Set Topology
open scoped ComplexOrder ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexFinsler

/-! ### 1. Chern–Finsler Nonlinear and Linear Connections and Cartan Torsion -/

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Chern–Finsler nonlinear connection coefficients
`N^i_k = ∑ j, G^{\overline{j}i} ∂²G / ∂\bar w^j ∂z^k`. -/
noncomputable def nonlinearConn (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k ↦
    ∑ j : Fin n, invMetricTensor F e he b z w j i *
      partialWBar b j (partialZ b k (coordSqNorm F e he)) z w

theorem nonlinearConn_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) :
    nonlinearConn F e he b z w = Matrix.of fun i k ↦
      ∑ j : Fin n, invMetricTensor F e he b z w j i *
        partialWBar b j (partialZ b k (coordSqNorm F e he)) z w := rfl

@[simp] theorem nonlinearConn_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i k : Fin n) :
    nonlinearConn F e he b z w i k =
      ∑ j : Fin n, invMetricTensor F e he b z w j i *
        partialWBar b j (partialZ b k (coordSqNorm F e he)) z w := rfl

/-- Smoothness of each entry of `nonlinearConn` away from the zero section. -/
theorem contDiffAt_nonlinearConn_entry {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i k : Fin n) :
    ContDiffAt ℝ ∞ (fun q : E × E ↦ nonlinearConn F e he b q.1 q.2 i k) (z, w) := by
  refine contDiffAt_sum (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_
  exact (contDiffAt_invMetricTensor_entry hF e he b hz hw j i).mul
    ((contDiffAt_partialWBar b j (m := ∞)
      (contDiffAt_partialZ b k (m := ∞) (contDiffAt_coordSqNorm hF e he hz hw) (by simp))
      (by simp)) : ContDiffAt ℝ ∞
        (fun q : E × E ↦ partialWBar b j (partialZ b k (coordSqNorm F e he)) q.1 q.2) (z, w))

/-- Chern–Finsler linear connection coefficients `Γ^i_{j;k} = ∂N^i_k / ∂w^j`. -/
noncomputable def chernConnCoeff (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) : ℂ :=
  partialW b j (fun z' w' ↦ nonlinearConn F e he b z' w' i k) z w

theorem chernConnCoeff_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) :
    chernConnCoeff F e he b z w i j k =
      partialW b j (fun z' w' ↦ nonlinearConn F e he b z' w' i k) z w := rfl

@[simp] theorem chernConnCoeff_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) :
    chernConnCoeff F e he b z w i j k =
      partialW b j (fun z' w' ↦ nonlinearConn F e he b z' w' i k) z w := rfl

/-- Cartan torsion tensor coefficients
`C^i_{jk} = ∑ l, G^{\overline{l}i} ∂G_{j\overline{l}} / ∂w^k`. -/
noncomputable def cartanCoeff (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) : ℂ :=
  ∑ l : Fin n, invMetricTensor F e he b z w l i *
    partialW b k (fun z' w' ↦ metricTensor F e he b z' w' j l) z w

theorem cartanCoeff_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) :
    cartanCoeff F e he b z w i j k =
      ∑ l : Fin n, invMetricTensor F e he b z w l i *
        partialW b k (fun z' w' ↦ metricTensor F e he b z' w' j l) z w := rfl

@[simp] theorem cartanCoeff_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) :
    cartanCoeff F e he b z w i j k =
      ∑ l : Fin n, invMetricTensor F e he b z w l i *
        partialW b k (fun z' w' ↦ metricTensor F e he b z' w' j l) z w := rfl

end Connection

/-! ### 2. Euler Homogeneity Identities for `G = F^2` -/

section EulerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem wirtingerDeriv_const_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) (x v : V) : TauCeti.wirtingerDeriv (fun _ : V ↦ c) x v = 0 := by
  simp only [TauCeti.wirtingerDeriv_apply, fderiv_const_apply, zero_apply, smul_zero, sub_zero]

private theorem euler_wirtinger_homog {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {g : E → ℂ} {w : E} (p q : ℕ) (hg : DifferentiableAt ℝ g w)
    (hscale : ∀ᶠ t : ℂ in 𝓝 1, g (t • w) = t ^ p * conj t ^ q * g w) :
    (∑ i : Fin n, b.repr w i * TauCeti.wirtingerDeriv g w (b i) = (p : ℂ) * g w) ∧
    (∑ i : Fin n, conj (b.repr w i) * TauCeti.conjWirtingerDeriv g w (b i) = (q : ℂ) * g w) := by
  have hofR : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have h1 : fderiv ℝ g w w = ((p : ℂ) + (q : ℂ)) * g w := by
    let γ₁ : ℝ → E := fun s ↦ (1 + (s : ℂ)) • w
    have hγ₁ : HasDerivAt γ₁ w 0 := by simpa using (hofR.const_add (1 : ℂ)).smul_const w
    have hgw0 : HasFDerivAt g (fderiv ℝ g w) (γ₁ 0) := by simpa [γ₁] using hg.hasFDerivAt
    have hd₁ : HasDerivAt (g ∘ γ₁) (fderiv ℝ g w w) 0 := hgw0.comp_hasDerivAt 0 hγ₁
    have ht₁ : Tendsto (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ)) (𝓝 0) (𝓝 1) :=
      Continuous.tendsto (by continuity) 0 |>.mono_right (by simp)
    have hev₁ : (fun s : ℝ ↦ (1 + (s : ℂ)) ^ (p + q) * g w) =ᶠ[𝓝 0] (g ∘ γ₁) := by
      filter_upwards [ht₁.eventually hscale] with s hs
      have hconj : conj ((1 : ℂ) + (s : ℂ)) = (1 : ℂ) + (s : ℂ) := by simp
      simp only [Function.comp_apply, γ₁, hs, hconj, pow_add]
    have hd₁' : HasDerivAt (fun s : ℝ ↦ (1 + (s : ℂ)) ^ (p + q) * g w)
        (((p : ℂ) + (q : ℂ)) * g w) 0 := by
      simpa [Nat.cast_add] using (HasDerivAt.pow (hofR.const_add (1 : ℂ)) (p + q)).mul_const (g w)
    exact (hd₁.congr_of_eventuallyEq hev₁).unique hd₁'
  have hI : fderiv ℝ g w (I • w) = (I * ((p : ℂ) - (q : ℂ))) * g w := by
    let γ₂ : ℝ → E := fun s ↦ (1 + (s : ℂ) * I) • w
    have hγ₂ : HasDerivAt γ₂ (I • w) 0 := by
      simpa using ((hofR.mul_const I).const_add (1 : ℂ)).smul_const w
    have hgw0 : HasFDerivAt g (fderiv ℝ g w) (γ₂ 0) := by simpa [γ₂] using hg.hasFDerivAt
    have hd₂ : HasDerivAt (g ∘ γ₂) (fderiv ℝ g w (I • w)) 0 := hgw0.comp_hasDerivAt 0 hγ₂
    have ht₂ : Tendsto (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ) * I) (𝓝 0) (𝓝 1) :=
      Continuous.tendsto (by continuity) 0 |>.mono_right (by simp)
    have hev₂ : (fun s : ℝ ↦ ((1 + (s : ℂ) * I) ^ p * (1 - (s : ℂ) * I) ^ q) * g w) =ᶠ[𝓝 0]
        (g ∘ γ₂) := by
      filter_upwards [ht₂.eventually hscale] with s hs
      have hconj : conj ((1 : ℂ) + (s : ℂ) * I) = (1 : ℂ) - (s : ℂ) * I := by
        simp [sub_eq_add_neg]
      simp only [Function.comp_apply, γ₂, hs, hconj]
    have hd₂' : HasDerivAt (fun s : ℝ ↦ ((1 + (s : ℂ) * I) ^ p * (1 - (s : ℂ) * I) ^ q) * g w)
        ((I * ((p : ℂ) - (q : ℂ))) * g w) 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ) * I) I 0 := by
        simpa using (hofR.mul_const I).const_add (1 : ℂ)
      have hb : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ) * I) (-I) 0 := by
        simpa using (hofR.mul_const I).const_sub (1 : ℂ)
      have hp1 : HasDerivAt (fun s : ℝ ↦ ((1 : ℂ) + (s : ℂ) * I) ^ p)
          ((p : ℂ) * (1 + ((0 : ℝ) : ℂ) * I) ^ (p - 1) * I) 0 := HasDerivAt.pow ha p
      have hq1 : HasDerivAt (fun s : ℝ ↦ ((1 : ℂ) - (s : ℂ) * I) ^ q)
          ((q : ℂ) * (1 - ((0 : ℝ) : ℂ) * I) ^ (q - 1) * (-I)) 0 := HasDerivAt.pow hb q
      have hmul := (hp1.mul hq1).mul_const (g w)
      have halg : (((p : ℂ) * (1 + ((0 : ℝ) : ℂ) * I) ^ (p - 1) * I) *
            (1 - ((0 : ℝ) : ℂ) * I) ^ q + (1 + ((0 : ℝ) : ℂ) * I) ^ p *
            ((q : ℂ) * (1 - ((0 : ℝ) : ℂ) * I) ^ (q - 1) * (-I))) * g w =
          (I * ((p : ℂ) - (q : ℂ))) * g w := by
        simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero, one_pow, mul_one]; ring
      rwa [halg] at hmul
    exact (hd₂.congr_of_eventuallyEq hev₂).unique hd₂'
  have hgw_w : TauCeti.wirtingerDeriv g w w = (p : ℂ) * g w := by
    rw [TauCeti.wirtingerDeriv_apply, h1, hI, smul_eq_mul, smul_eq_mul]
    calc (2 : ℂ)⁻¹ * (((p : ℂ) + (q : ℂ)) * g w - I * (I * ((p : ℂ) - (q : ℂ)) * g w))
      _ = (2 : ℂ)⁻¹ * (((p : ℂ) + (q : ℂ)) * g w - (I * I) * ((p : ℂ) - (q : ℂ)) * g w) := by ring
      _ = (p : ℂ) * g w := by rw [I_mul_I]; ring
  have hgw_cw : TauCeti.conjWirtingerDeriv g w w = (q : ℂ) * g w := by
    rw [TauCeti.conjWirtingerDeriv_apply, h1, hI, smul_eq_mul, smul_eq_mul]
    calc (2 : ℂ)⁻¹ * (((p : ℂ) + (q : ℂ)) * g w + I * (I * ((p : ℂ) - (q : ℂ)) * g w))
      _ = (2 : ℂ)⁻¹ * (((p : ℂ) + (q : ℂ)) * g w + (I * I) * ((p : ℂ) - (q : ℂ)) * g w) := by ring
      _ = (q : ℂ) * g w := by rw [I_mul_I]; ring
  refine ⟨?_, ?_⟩
  · rw [← hgw_w]; nth_rw 4 [← b.sum_repr w]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  · rw [← hgw_cw]; nth_rw 4 [← b.sum_repr w]; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smulₛₗ, smul_eq_mul]

/-- **First holomorphic Euler homogeneity identity**: `∑ i, w^i * ∂G / ∂w^i = G`. -/
theorem sum_repr_mul_partialW_coordSqNorm {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    ∑ i : Fin n, b.repr w i * partialW b i (coordSqNorm F e he) z w = coordSqNorm F e he z w := by
  have hg : DifferentiableAt ℝ (coordSqNorm F e he z) w :=
    (contDiffAt_coordSqNorm hF e he hz hw).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      coordSqNorm F e he z (t • w) = t ^ 1 * conj t ^ 1 * coordSqNorm F e he z w :=
    Filter.Eventually.of_forall fun t ↦ by simpa using coordSqNorm_smul hF e he z t w
  have heul := (euler_wirtinger_homog b 1 1 hg hscale).1
  simpa [partialW_apply] using heul

/-- **First antiholomorphic Euler homogeneity identity**:
`∑ i, \overline{w}^i * ∂G / ∂\bar w^i = G`. -/
theorem sum_conj_repr_mul_partialWBar_coordSqNorm {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    ∑ i : Fin n, conj (b.repr w i) * partialWBar b i (coordSqNorm F e he) z w =
      coordSqNorm F e he z w := by
  have hg : DifferentiableAt ℝ (coordSqNorm F e he z) w :=
    (contDiffAt_coordSqNorm hF e he hz hw).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      coordSqNorm F e he z (t • w) = t ^ 1 * conj t ^ 1 * coordSqNorm F e he z w :=
    Filter.Eventually.of_forall fun t ↦ by simpa using coordSqNorm_smul hF e he z t w
  have heul := (euler_wirtinger_homog b 1 1 hg hscale).2
  simpa [partialWBar_apply] using heul

private theorem partialW_smul_of_homog {g : E → ℂ} {u : E} {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {t c : ℂ} (ht : t ≠ 0)
    (hdtu : DifferentiableAt ℝ g (t • u)) (hdu : DifferentiableAt ℝ g u)
    (hscale : (fun u' ↦ g (t • u')) =ᶠ[𝓝 u] fun u' ↦ (t * c) * g u') :
    TauCeti.wirtingerDeriv g (t • u) (b i) = c * TauCeti.wirtingerDeriv g u (b i) := by
  have hφ : HasFDerivAt (fun u' : E ↦ t • u') (t • ContinuousLinearMap.id ℂ E) u :=
    (hasFDerivAt_id u).const_smul t
  have hw1 : TauCeti.wirtingerDeriv (g ∘ fun u' : E ↦ t • u') u (b i) =
      t * TauCeti.wirtingerDeriv g (t • u) (b i) := by
    rw [wirtingerDeriv_comp_holomorphic hdtu hφ.differentiableAt (b i), hφ.fderiv]
    simp [smul_eq_mul]
  have hw2 : TauCeti.wirtingerDeriv (g ∘ fun u' : E ↦ t • u') u (b i) =
      t * c * TauCeti.wirtingerDeriv g u (b i) := by
    have hcomp : (g ∘ fun u' : E ↦ t • u') =ᶠ[𝓝 u] fun u' ↦ (t * c) * g u' := hscale
    rw [hcomp.wirtingerDeriv_eq]
    have hsm := TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const (t * c)) hdu (b i)
    simp only [smul_eq_mul, wirtingerDeriv_const_apply, zero_mul, add_zero] at hsm
    simpa [mul_assoc] using hsm
  exact mul_left_cancel₀ ht (hw1.symm.trans hw2 |>.trans (by ring))

private theorem partialW_coordSqNorm_smul {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (j : Fin n)
    {z u : E} (hz : z ∈ e.target) (hu : u ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    partialW b j (coordSqNorm F e he) z (t • u) =
      conj t * partialW b j (coordSqNorm F e he) z u := by
  have hdtu : DifferentiableAt ℝ (coordSqNorm F e he z) (t • u) :=
    (contDiffAt_coordSqNorm hF e he hz (smul_ne_zero ht hu)).differentiableAt (by simp) |>.comp
      (t • u) (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hdu : DifferentiableAt ℝ (coordSqNorm F e he z) u :=
    (contDiffAt_coordSqNorm hF e he hz hu).differentiableAt (by simp) |>.comp u
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  exact partialW_smul_of_homog b j ht hdtu hdu
    (Filter.Eventually.of_forall fun u' ↦ coordSqNorm_smul hF e he z t u')

private theorem partialWBar_coordSqNorm_smul {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (j : Fin n)
    {z u : E} (hz : z ∈ e.target) (hu : u ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    partialWBar b j (coordSqNorm F e he) z (t • u) =
      t * partialWBar b j (coordSqNorm F e he) z u := by
  have hconj := congrArg conj (partialW_coordSqNorm_smul hF e he b j hz hu ht)
  have hc1 := conj_partialW_ofReal b j
    (fun z' w' ↦ (F ((tangentHolomorphicChart e he).symm (z', w'))) ^ 2) z (t • u)
  have hc2 := conj_partialW_ofReal b j
    (fun z' w' ↦ (F ((tangentHolomorphicChart e he).symm (z', w'))) ^ 2) z u
  have hG_eq : coordSqNorm F e he =
      fun z' w' ↦ (((F ((tangentHolomorphicChart e he).symm (z', w'))) ^ 2 : ℝ) : ℂ) := by
    ext z' w'; simp [coordSqNorm_apply]
  rw [← hG_eq] at hc1 hc2; rw [hc1, map_mul, conj_conj, hc2] at hconj; exact hconj

/-- **Metric-tensor contraction with fiber coordinates**:
`∑ i, w^i * G_{i\overline{j}} = ∂G / ∂\bar w^j`. -/
theorem sum_repr_mul_metricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (j : Fin n) :
    ∑ i : Fin n, b.repr w i * metricTensor F e he b z w i j =
      partialWBar b j (coordSqNorm F e he) z w := by
  have hg : DifferentiableAt ℝ (partialWBar b j (coordSqNorm F e he) z) w :=
    (contDiffAt_partialWBar b j (m := ∞) (contDiffAt_coordSqNorm hF e he hz hw)
      (by simp)).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      partialWBar b j (coordSqNorm F e he) z (t • w) =
        t ^ 1 * conj t ^ 0 * partialWBar b j (coordSqNorm F e he) z w := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using partialWBar_coordSqNorm_smul hF e he b j hz hw ht
  have heul := (euler_wirtinger_homog b 1 0 hg hscale).1
  simpa [metricTensor_apply, partialW_apply] using heul

/-- **Metric-tensor contraction with conjugate fiber coordinates**:
`∑ j, \overline{w}^j * G_{i\overline{j}} = ∂G / ∂w^i`. -/
theorem sum_conj_repr_mul_metricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i : Fin n) :
    ∑ j : Fin n, conj (b.repr w j) * metricTensor F e he b z w i j =
      partialW b i (coordSqNorm F e he) z w := by
  have hcomm (j : Fin n) :
      metricTensor F e he b z w i j = partialWBar b j (partialW b i (coordSqNorm F e he)) z w :=
    partialW_partialWBar_comm b i j
      ((contDiffAt_coordSqNorm hF e he hz hw).of_le (m := 2) (by simp))
  simp_rw [hcomm]
  have hg : DifferentiableAt ℝ (partialW b i (coordSqNorm F e he) z) w :=
    (contDiffAt_partialW b i (m := ∞) (contDiffAt_coordSqNorm hF e he hz hw)
      (by simp)).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      partialW b i (coordSqNorm F e he) z (t • w) =
        t ^ 0 * conj t ^ 1 * partialW b i (coordSqNorm F e he) z w := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using partialW_coordSqNorm_smul hF e he b i hz hw ht
  have heul := (euler_wirtinger_homog b 0 1 hg hscale).2
  simpa [partialWBar_apply] using heul

private theorem metricTensor_smul {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {z u : E} (hz : z ∈ e.target) (hu : u ≠ 0) {t : ℂ} (ht : t ≠ 0) (i j : Fin n) :
    metricTensor F e he b z (t • u) i j = metricTensor F e he b z u i j := by
  let f := partialWBar b j (coordSqNorm F e he)
  have hdtu : DifferentiableAt ℝ (f z) (t • u) :=
    (contDiffAt_partialWBar b j (m := ∞) (contDiffAt_coordSqNorm hF e he hz (smul_ne_zero ht hu))
      (by simp)).differentiableAt (by simp) |>.comp (t • u)
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hdu : DifferentiableAt ℝ (f z) u :=
    (contDiffAt_partialWBar b j (m := ∞) (contDiffAt_coordSqNorm hF e he hz hu)
      (by simp)).differentiableAt (by simp) |>.comp u
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hcomp : (fun u' ↦ f z (t • u')) =ᶠ[𝓝 u] fun u' ↦ (t * 1) * f z u' := by
    filter_upwards [isOpen_ne.mem_nhds hu] with u' hu'
    simpa using partialWBar_coordSqNorm_smul hF e he b j hz hu' ht
  have h := partialW_smul_of_homog b i ht hdtu hdu hcomp
  simp only [one_mul] at h; exact h

/-- **Second Euler homogeneity identity**: `∑ i, w^i * G_{ij} = 0`. -/
theorem sum_repr_mul_partialW_partialW_coordSqNorm {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (j : Fin n) :
    ∑ i : Fin n, b.repr w i * partialW b i (partialW b j (coordSqNorm F e he)) z w = 0 := by
  have hg : DifferentiableAt ℝ (partialW b j (coordSqNorm F e he) z) w :=
    (contDiffAt_partialW b j (m := ∞) (contDiffAt_coordSqNorm hF e he hz hw)
      (by simp)).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      partialW b j (coordSqNorm F e he) z (t • w) =
        t ^ 0 * conj t ^ 1 * partialW b j (coordSqNorm F e he) z w := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using partialW_coordSqNorm_smul hF e he b j hz hw ht
  have heul := (euler_wirtinger_homog b 0 1 hg hscale).1
  simp only [CharP.cast_eq_zero, zero_mul] at heul; exact heul

/-- **Holomorphic Cartan homogeneity identity**: `∑ i, w^i * G_{i\overline{j}k} = 0`. -/
theorem sum_repr_mul_partialW_metricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (j k : Fin n) :
    ∑ i : Fin n, b.repr w i *
      partialW b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w = 0 := by
  have hcomm (i : Fin n) :
      partialW b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w =
        partialW b i (fun z' w' ↦ metricTensor F e he b z' w' k j) z w :=
    partialW_comm b k i
      (contDiffAt_partialWBar b j (m := 2) (contDiffAt_coordSqNorm hF e he hz hw) (by simp))
  simp_rw [hcomm]
  have hg : DifferentiableAt ℝ (fun w' ↦ metricTensor F e he b z w' k j) w :=
    (contDiffAt_metricTensor_entry hF e he b hz hw k j).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      metricTensor F e he b z (t • w) k j =
        t ^ 0 * conj t ^ 0 * metricTensor F e he b z w k j := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using metricTensor_smul hF e he b hz hw ht k j
  have heul := (euler_wirtinger_homog b 0 0 hg hscale).1
  simp only [CharP.cast_eq_zero, zero_mul] at heul; exact heul

private theorem partialWBar_partialW_partialWBar_comm {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (i j k : Fin n) {f : E → E → ℂ} {z w : E}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (z, w)) :
    partialWBar b k (partialW b i (partialWBar b j f)) z w =
      partialWBar b j (partialW b i (partialWBar b k f)) z w := by
  have hev (a : Fin n) : (fun w' ↦ partialW b i (partialWBar b a f) z w') =ᶠ[𝓝 w]
      (fun w' ↦ partialWBar b a (partialW b i f) z w') := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      ((hf.of_le (m := 2) (by norm_num)).eventually (by norm_num))] with w' hw'
    exact partialW_partialWBar_comm b i a hw'
  rw [partialWBar_apply, (hev j).conjWirtingerDeriv_eq, ← partialWBar_apply,
    partialWBar_comm b k j (contDiffAt_partialW b i (m := 2) hf (by norm_num)),
    partialWBar_apply, ← (hev k).conjWirtingerDeriv_eq, ← partialWBar_apply]

/-- **Antiholomorphic Cartan homogeneity identity**:
`∑ j, \overline{w}^j * G_{i\overline{j}\overline{k}} = 0`. -/
theorem sum_conj_repr_mul_partialWBar_metricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i k : Fin n) :
    ∑ j : Fin n, conj (b.repr w j) *
      partialWBar b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w = 0 := by
  have hcomm (j : Fin n) :
      partialWBar b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w =
        partialWBar b j (fun z' w' ↦ metricTensor F e he b z' w' i k) z w :=
    partialWBar_partialW_partialWBar_comm b i j k
      ((contDiffAt_coordSqNorm hF e he hz hw).of_le (m := 3) (by simp))
  simp_rw [hcomm]
  have hg : DifferentiableAt ℝ (fun w' ↦ metricTensor F e he b z w' i k) w :=
    (contDiffAt_metricTensor_entry hF e he b hz hw i k).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      metricTensor F e he b z (t • w) i k =
        t ^ 0 * conj t ^ 0 * metricTensor F e he b z w i k := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using metricTensor_smul hF e he b hz hw ht i k
  have heul := (euler_wirtinger_homog b 0 0 hg hscale).2
  simp only [CharP.cast_eq_zero, zero_mul] at heul; exact heul

end EulerIdentities

/-! ### 3. Complex Geodesic Spray, Curvature Tensor, and Holomorphic Sectional Curvature -/

section SprayAndCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Coordinate complex geodesic spray `(w, - ∑ i, (∑ k, N^i_k w^k) b_i)` on `E × E`. -/
noncomputable def sprayCoord (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (z w : E) : E × E :=
  (w, - ∑ i : Fin n, (∑ k : Fin n, nonlinearConn F e he b z w i k * b.repr w k) • b i)

theorem sprayCoord_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (z w : E) :
    sprayCoord F e he b z w =
      (w, - ∑ i : Fin n, (∑ k : Fin n, nonlinearConn F e he b z w i k * b.repr w k) • b i) :=
  rfl

@[simp] theorem sprayCoord_fst (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (z w : E) : (sprayCoord F e he b z w).1 = w := rfl

@[simp] theorem sprayCoord_snd (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (z w : E) :
    (sprayCoord F e he b z w).2 =
      - ∑ i : Fin n, (∑ k : Fin n, nonlinearConn F e he b z w i k * b.repr w k) • b i := rfl

/-- Coordinate representative of the complex geodesic spray in chart `(e, he)` and basis `b`. -/
noncomputable def complexSprayInChart (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : SlitTangentBundle E M) :
    TangentSpace 𝓘(ℂ, E).tangent p :=
  let q := tangentHolomorphicChart e he p.1
  let dΦinv := (mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent
    (tangentHolomorphicChart e he).symm q).comp
    (tangentSpaceCastModel 𝓘(ℂ, E).tangent q).symm.toContinuousLinearMap
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E).tangent) p).symm
    (tangentSpaceCast 𝓘(ℂ, E).tangent ((tangentHolomorphicChart e he).symm q) p.1
      (dΦinv (sprayCoord F e he b q.1 q.2)))

theorem complexSprayInChart_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : SlitTangentBundle E M) :
    complexSprayInChart F e he b p =
      let q := tangentHolomorphicChart e he p.1
      let dΦinv := (mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent
        (tangentHolomorphicChart e he).symm q).comp
        (tangentSpaceCastModel 𝓘(ℂ, E).tangent q).symm.toContinuousLinearMap
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E).tangent) p).symm
        (tangentSpaceCast 𝓘(ℂ, E).tangent ((tangentHolomorphicChart e he).symm q) p.1
          (dΦinv (sprayCoord F e he b q.1 q.2))) := rfl

/-- The **complex geodesic spray** of a complex Finsler metric `F` on `SlitTangentBundle E M`. -/
noncomputable def complexSpray [FiniteDimensional ℂ E]
    (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (p : SlitTangentBundle E M) :
    TangentSpace 𝓘(ℂ, E).tangent p :=
  complexSprayInChart F (chartAt E p.1.1) (IsManifold.chart_mem_maximalAtlas p.1.1)
    (Module.finBasis ℂ E) p

theorem complexSpray_def [FiniteDimensional ℂ E]
    (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (p : SlitTangentBundle E M) :
    complexSpray F p =
      complexSprayInChart F (chartAt E p.1.1) (IsManifold.chart_mem_maximalAtlas p.1.1)
        (Module.finBasis ℂ E) p := rfl

/-- Chern–Finsler curvature tensor coefficients
`R_{i\overline{j}k\overline{l}} = - ∂²G_{i\overline{j}} / ∂z^k ∂\bar z^l +
  ∑ q p, G^{\overline{q}p} (∂G_{i\overline{q}} / ∂z^k) (∂G_{p\overline{j}} / ∂\bar z^l)`. -/
noncomputable def curvatureCoeff (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k l : Fin n) : ℂ :=
  - partialZ b k (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w +
    ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
      partialZ b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w *
      partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w

theorem curvatureCoeff_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k l : Fin n) :
    curvatureCoeff F e he b z w i j k l =
      - partialZ b k (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w +
        ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
          partialZ b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w *
          partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w := rfl

/-- Coordinate holomorphic sectional curvature
`K(z, w) = Re((2 / G(z, w)²) ∑ i j k l, w^i \overline{w}^j w^k \overline{w}^l
  R_{i\overline{j}k\overline{l}})`. -/
noncomputable def holomorphicSectionalCurvatureCoord (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) : ℝ :=
  ((2 / (coordSqNorm F e he z w) ^ 2) *
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      b.repr w i * conj (b.repr w j) * b.repr w k * conj (b.repr w l) *
        curvatureCoeff F e he b z w i j k l).re

theorem holomorphicSectionalCurvatureCoord_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) :
    holomorphicSectionalCurvatureCoord F e he b z w =
      ((2 / (coordSqNorm F e he z w) ^ 2) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          b.repr w i * conj (b.repr w j) * b.repr w k * conj (b.repr w l) *
            curvatureCoeff F e he b z w i j k l).re := rfl

/-- **Holomorphic sectional curvature** `K_F(p)` of a complex Finsler metric `F` at a slit tangent
vector `p : SlitTangentBundle E M`. -/
noncomputable def holomorphicSectionalCurvature [FiniteDimensional ℂ E]
    (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (p : SlitTangentBundle E M) : ℝ :=
  let e := chartAt E p.1.1
  let he := IsManifold.chart_mem_maximalAtlas p.1.1
  let q := tangentHolomorphicChart e he p.1
  holomorphicSectionalCurvatureCoord F e he (Module.finBasis ℂ E) q.1 q.2

theorem holomorphicSectionalCurvature_def [FiniteDimensional ℂ E]
    (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (p : SlitTangentBundle E M) :
    holomorphicSectionalCurvature F p =
      let e := chartAt E p.1.1
      let he := IsManifold.chart_mem_maximalAtlas p.1.1
      let q := tangentHolomorphicChart e he p.1
      holomorphicSectionalCurvatureCoord F e he (Module.finBasis ℂ E) q.1 q.2 := rfl

end SprayAndCurvature

/-! ### 4. Special Classes of Complex Finsler Metrics -/

section SpecialClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A complex Finsler metric is **complex Berwald** if its Chern–Finsler linear connection
coefficients `Γ^i_{j;k}(z, w)` are independent of the nonzero fiber direction `w`. -/
def IsComplexBerwald (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w₁ w₂ : E},
    z ∈ e.target → w₁ ≠ 0 → w₂ ≠ 0 → ∀ i j k : Fin n,
    chernConnCoeff F e he b z w₁ i j k = chernConnCoeff F e he b z w₂ i j k

theorem isComplexBerwald_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsComplexBerwald F =
      (∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w₁ w₂ : E},
        z ∈ e.target → w₁ ≠ 0 → w₂ ≠ 0 → ∀ i j k : Fin n,
        chernConnCoeff F e he b z w₁ i j k = chernConnCoeff F e he b z w₂ i j k) := rfl

@[simp, grind =] theorem isComplexBerwald_iff (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsComplexBerwald F ↔
      ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w₁ w₂ : E},
        z ∈ e.target → w₁ ≠ 0 → w₂ ≠ 0 → ∀ i j k : Fin n,
        chernConnCoeff F e he b z w₁ i j k = chernConnCoeff F e he b z w₂ i j k := Iff.rfl

/-- A complex Finsler metric is **strongly Kähler** if its Chern–Finsler linear connection
coefficients are symmetric in the lower indices: `Γ^i_{j;k} - Γ^i_{k;j} = 0`. -/
def IsStronglyKahler (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
    z ∈ e.target → w ≠ 0 → ∀ i j k : Fin n,
    chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j = 0

theorem isStronglyKahler_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsStronglyKahler F =
      (∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ i j k : Fin n,
        chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j = 0) := rfl

@[simp, grind =] theorem isStronglyKahler_iff (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsStronglyKahler F ↔
      ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ i j k : Fin n,
        chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j = 0 := Iff.rfl

/-- A complex Finsler metric is **Kähler** if `∑ k, w^k (Γ^i_{j;k} - Γ^i_{k;j}) = 0`. -/
def IsKahler (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
    z ∈ e.target → w ≠ 0 → ∀ i j : Fin n,
    ∑ k : Fin n, b.repr w k *
      (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) = 0

theorem isKahler_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsKahler F =
      (∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ i j : Fin n,
        ∑ k : Fin n, b.repr w k *
          (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) = 0) := rfl

@[simp, grind =] theorem isKahler_iff (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsKahler F ↔
      ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ i j : Fin n,
        ∑ k : Fin n, b.repr w k *
          (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) = 0 := Iff.rfl

/-- A complex Finsler metric is **weakly Kähler** if
`∑ i k, w^k (Γ^i_{j;k} - Γ^i_{k;j}) ∂G / ∂w^i = 0`. -/
def IsWeaklyKahler (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
    z ∈ e.target → w ≠ 0 → ∀ j : Fin n,
    ∑ i : Fin n, ∑ k : Fin n, b.repr w k *
      (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
      partialW b i (coordSqNorm F e he) z w = 0

theorem isWeaklyKahler_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsWeaklyKahler F =
      (∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ j : Fin n,
        ∑ i : Fin n, ∑ k : Fin n, b.repr w k *
          (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
          partialW b i (coordSqNorm F e he) z w = 0) := rfl

@[simp, grind =] theorem isWeaklyKahler_iff (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsWeaklyKahler F ↔
      ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ j : Fin n,
        ∑ i : Fin n, ∑ k : Fin n, b.repr w k *
          (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
          partialW b i (coordSqNorm F e he) z w = 0 := Iff.rfl

/-- Every strongly Kähler complex Finsler metric is Kähler. -/
theorem IsStronglyKahler.isKahler {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hSK : IsStronglyKahler F) : IsKahler F := by
  intro e he n b z w hz hw i j
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hSK e he b hz hw i j k, mul_zero]

/-- Every Kähler complex Finsler metric is weakly Kähler. -/
theorem IsKahler.isWeaklyKahler {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hK : IsKahler F) : IsWeaklyKahler F := by
  intro e he n b z w hz hw j
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsum : (∑ k : Fin n, b.repr w k *
      (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
      partialW b i (coordSqNorm F e he) z w) =
    (∑ k : Fin n, b.repr w k *
      (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j)) *
      partialW b i (coordSqNorm F e he) z w :=
    (Finset.sum_mul ..).symm
  rw [hsum, hK e he b hz hw i j, zero_mul]

/-- Every complex Finsler metric on a `1`-dimensional complex manifold is strongly Kähler. -/
theorem isStronglyKahler_of_finrank_eq_one
    (hdim : Module.finrank ℂ E = 1) (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsStronglyKahler F := by
  intro e he n b z w _ _ i j k
  have hn : n = 1 := by
    have hcard := Module.finrank_eq_card_basis b
    simp [Fintype.card_fin] at hcard
    omega
  have hsub : Subsingleton (Fin n) := by subst hn; infer_instance
  rw [hsub.elim j k, sub_self]

end SpecialClasses

end ComplexFinsler
