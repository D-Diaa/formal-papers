module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical `t`-Designs, Zonal Legendre Moments, and Monomial Quadrature on `S²`

Defines spherical `t`-designs `InnerProductGeometry.IsSphericalDesign` on unit spheres
`Metric.sphere (0 : E) 1` in finite-dimensional real inner product spaces against
`TauCeti.Probability.uniformSphereMeasure E`, bridges them to `Quadrature.IsSphericalDesign` on
`Quadrature.UnitSphere d`, establishes invariance under change of orthonormal basis and reduction
to univariate inner-product polynomials, computes exact zonal Legendre moments and second-moment /
absolute-moment contraction bounds on `S² ⊆ EuclideanSpace ℝ (Fin 3)`, and proves a monomial
quadrature criterion up to degree `5` against the universal double-factorial spherical moment
formula `InnerProductGeometry.sphereFin3MonomialIntegral`.

## Main declarations

* **Canonical definition, `Quadrature` bridge & basic API**:
  `InnerProductGeometry.IsSphericalDesign`, `InnerProductGeometry.isSphericalDesign_def`,
  `InnerProductGeometry.isSphericalDesign_zero`, `InnerProductGeometry.IsSphericalDesign.mono`,
  `InnerProductGeometry.IsSphericalDesign.card_pos`,
  `InnerProductGeometry.IsSphericalDesign.nonempty`,
  `InnerProductGeometry.isSphericalDesign_of_orthonormalBasis`,
  `InnerProductGeometry.isSphericalDesign_iff_quadrature`,
  `InnerProductGeometry.exists_injective_isSphericalDesign_one`,
  `InnerProductGeometry.IsSphericalDesign.eval_univPoly_inner_eq`.
* **Zonal Legendre moments & second-moment bounds on `S²`**:
  `InnerProductGeometry.integral_aeval_legendre_inner_uniformSphereMeasure`,
  `InnerProductGeometry.IsSphericalDesign.sum_aeval_legendre_eq`,
  `InnerProductGeometry.IsSphericalDesign.sum_aeval_legendre_eq'`,
  `InnerProductGeometry.IsSphericalDesign.sum_eq_zero`,
  `InnerProductGeometry.IsSphericalDesign.sum_inner_sq_eq`,
  `InnerProductGeometry.IsSphericalDesign.two_div_three_le_sum_abs_inner`,
  `InnerProductGeometry.IsSphericalDesign.sum_abs_inner_le_two_div_sqrt_three`,
  `InnerProductGeometry.IsSphericalDesign.abs_two_div_card_mul_sum_abs_sub_one_le`,
  `InnerProductGeometry.IsSphericalDesign.abs_two_div_card_mul_sum_abs_sub_one_lt`.
* **Monomial quadrature on `S²` (`t ≤ 5`) & witnesses**:
  `InnerProductGeometry.sphereFin3MonomialIntegral`,
  `InnerProductGeometry.sphereFin3MonomialIntegral_def`,
  `InnerProductGeometry.sphereFin3MonomialIntegral_of_even`,
  `InnerProductGeometry.sphereFin3MonomialIntegral_of_even_le_five`,
  `InnerProductGeometry.integral_sphere_fin3_monomial`,
  `InnerProductGeometry.isSphericalDesign_of_monomial_fin3`,
  `InnerProductGeometry.isSphericalDesign_of_even_monomial_fin3`,
  `InnerProductGeometry.not_isSphericalDesign_const_fin3`.

## Formalization notes

None.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory Polynomial
open scoped BigOperators InnerProductSpace

namespace InnerProductGeometry

/-! ### 1. Canonical Spherical `t`-Design Definition and Basic API -/

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]

/-- A finite family `y : ι → Metric.sphere (0 : E) 1` of unit vectors is a **spherical `t`-design**
if for every orthonormal basis `b` of `E`, the uniform sample average over `y` integrates every
multivariate coordinate polynomial of total degree at most `t` identically to
`TauCeti.Probability.uniformSphereMeasure E`. -/
@[expose]
def IsSphericalDesign (y : ι → Metric.sphere (0 : E) 1) (t : ℕ) : Prop :=
  ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (P : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ),
    P.totalDegree ≤ t →
    ((Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, MvPolynomial.eval (fun a ↦ (b.repr (y i : E)) a) P) =
    ∫ x : Metric.sphere (0 : E) 1,
      MvPolynomial.eval (fun a ↦ (b.repr (x : E)) a) P
      ∂TauCeti.Probability.uniformSphereMeasure E

/-- Definitional characterization of `InnerProductGeometry.IsSphericalDesign`. -/
theorem isSphericalDesign_def (y : ι → Metric.sphere (0 : E) 1) (t : ℕ) :
    IsSphericalDesign y t ↔
      ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
        (P : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ),
        P.totalDegree ≤ t →
        ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, MvPolynomial.eval (fun a ↦ (b.repr (y i : E)) a) P) =
        ∫ x : Metric.sphere (0 : E) 1,
          MvPolynomial.eval (fun a ↦ (b.repr (x : E)) a) P
          ∂TauCeti.Probability.uniformSphereMeasure E :=
  Iff.rfl

/-- Every spherical `t`-design is also a spherical `s`-design for any `s ≤ t`. -/
theorem IsSphericalDesign.mono {y : ι → Metric.sphere (0 : E) 1} {s t : ℕ}
    (hy : IsSphericalDesign y t) (hst : s ≤ t) :
    IsSphericalDesign y s :=
  fun b P hP ↦ hy b P (hP.trans hst)

/-- In a nontrivial space `E`, every spherical `t`-design has strictly positive cardinality. -/
theorem IsSphericalDesign.card_pos [Nontrivial E]
    {y : ι → Metric.sphere (0 : E) 1} {t : ℕ} (hy : IsSphericalDesign y t) :
    0 < Fintype.card ι := by
  have h := hy (stdOrthonormalBasis ℝ E) 1 (by simp)
  simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    integral_const, MeasureTheory.probReal_univ, smul_eq_mul] at h
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0] at h
  · exact hpos

/-- In a nontrivial space `E`, the index type of every spherical `t`-design is nonempty. -/
theorem IsSphericalDesign.nonempty [Nontrivial E]
    {y : ι → Metric.sphere (0 : E) 1} {t : ℕ} (hy : IsSphericalDesign y t) :
    Nonempty ι :=
  Fintype.card_pos_iff.mp hy.card_pos

/-- Any nonempty finite family of unit vectors in a nontrivial space is a spherical `0`-design. -/
@[simp]
theorem isSphericalDesign_zero [Nontrivial E] [Nonempty ι]
    (y : ι → Metric.sphere (0 : E) 1) :
    IsSphericalDesign y 0 := by
  intro b P hP
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, P = MvPolynomial.C c :=
    ⟨P.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [MvPolynomial.eval_C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
  field_simp [hcard]

private lemma totalDegree_aeval_le_of_le_one {σ τ : Type*}
    (f : σ → MvPolynomial τ ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_
  simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hs

/-- **Orthonormal-basis invariance**: to verify `IsSphericalDesign y t`, it suffices to check
the polynomial quadrature identity in a single orthonormal basis `b₀`. -/
theorem isSphericalDesign_of_orthonormalBasis {y : ι → Metric.sphere (0 : E) 1} {t : ℕ}
    (b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (hb₀ : ∀ P : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ, P.totalDegree ≤ t →
      ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, MvPolynomial.eval (fun a ↦ (b₀.repr (y i : E)) a) P) =
      ∫ x : Metric.sphere (0 : E) 1,
        MvPolynomial.eval (fun a ↦ (b₀.repr (x : E)) a) P
        ∂TauCeti.Probability.uniformSphereMeasure E) :
    IsSphericalDesign y t := by
  intro b P hP
  let d := Module.finrank ℝ E
  let f : Fin d → MvPolynomial (Fin d) ℝ :=
    fun a ↦ ∑ j : Fin d, MvPolynomial.C ((b.repr (b₀ j)) a) * MvPolynomial.X j
  have hf_deg : ∀ a, (f a).totalDegree ≤ 1 := fun a ↦
    MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  let Q : MvPolynomial (Fin d) ℝ := MvPolynomial.aeval f P
  have hQ_deg : Q.totalDegree ≤ t :=
    (totalDegree_aeval_le_of_le_one f hf_deg P).trans hP
  have hQ_eval : ∀ v : E,
      MvPolynomial.eval (fun j ↦ (b₀.repr v) j) Q =
        MvPolynomial.eval (fun a ↦ (b.repr v) a) P := by
    intro v
    have hval : (fun a ↦ MvPolynomial.eval (fun j ↦ (b₀.repr v) j) (f a)) =
        fun a ↦ (b.repr v) a := by
      ext a
      simp only [f, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hv : v = ∑ j : Fin d, (b₀.repr v) j • b₀ j := (b₀.sum_repr v).symm
      conv_rhs => rw [b.repr_apply_apply v a, hv, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, ← b.repr_apply_apply, mul_comm]
    change MvPolynomial.eval (fun j ↦ (b₀.repr v) j)
      (MvPolynomial.eval₂ MvPolynomial.C f P) = _
    rw [← MvPolynomial.eval_assoc]
    exact congrArg (fun g ↦ MvPolynomial.eval g P) hval
  simpa only [hQ_eval] using hb₀ Q hQ_deg

/-- **Equivalence with `Quadrature.IsSphericalDesign`**: on `Quadrature.UnitSphere d =
Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`, the coordinate-free inner-product
definition `InnerProductGeometry.IsSphericalDesign x t` coincides with
`Quadrature.IsSphericalDesign d t x`. -/
theorem isSphericalDesign_iff_quadrature (d t : ℕ) {N : ℕ}
    (x : Fin N → Quadrature.UnitSphere d) :
    IsSphericalDesign x t ↔ Quadrature.IsSphericalDesign d t x := by
  let Ed := EuclideanSpace ℝ (Fin (d + 1))
  let eFin : Fin (d + 1) ≃ Fin (Module.finrank ℝ Ed) :=
    finCongr finrank_euclideanSpace_fin.symm
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ Ed)) ℝ Ed :=
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).reindex eFin
  have hb₀_repr : ∀ (v : Ed) (k : Fin (d + 1)), (b₀.repr v) (eFin k) = v k := fun v k ↦ by
    rw [OrthonormalBasis.repr_reindex, Equiv.symm_apply_apply, EuclideanSpace.basisFun_repr]
  constructor
  · intro hx
    rw [Quadrature.isSphericalDesign_iff]
    have hpos : 0 < N := by simpa using hx.card_pos
    refine ⟨hpos, fun P hP ↦ ?_⟩
    let Q : MvPolynomial (Fin (Module.finrank ℝ Ed)) ℝ := MvPolynomial.rename eFin P
    have hQ_deg : Q.totalDegree ≤ t :=
      (MvPolynomial.totalDegree_rename_le eFin P).trans hP
    have heval : ∀ u : Metric.sphere (0 : Ed) 1,
        MvPolynomial.eval (fun a ↦ (b₀.repr (u : Ed)) a) Q = MvPolynomial.sphereEval P u :=
      fun u ↦ by
        dsimp only [Q]
        rw [MvPolynomial.eval_rename, Function.comp_def]
        simp_rw [hb₀_repr, ← MvPolynomial.sphereEval_apply]
    have hq := (hx b₀ Q hQ_deg).symm
    have hint_eq :
        (∫ u : Metric.sphere (0 : Ed) 1,
            MvPolynomial.eval (fun a ↦ (b₀.repr (u : Ed)) a) Q
            ∂TauCeti.Probability.uniformSphereMeasure Ed) =
          ∫ y : Quadrature.UnitSphere d, MvPolynomial.sphereEval P y
            ∂Quadrature.sphereProbMeasure d := by
      rw [Quadrature.sphereProbMeasure_def]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall heval)
    have hsum_eq :
        (∑ i : Fin N, MvPolynomial.eval (fun a ↦ (b₀.repr (x i : Ed)) a) Q) =
          ∑ i : Fin N, MvPolynomial.sphereEval P (x i) :=
      Finset.sum_congr rfl fun i _ ↦ heval (x i)
    rw [Fintype.card_fin, hint_eq, hsum_eq] at hq
    exact hq
  · intro hx
    rw [Quadrature.isSphericalDesign_iff] at hx
    refine isSphericalDesign_of_orthonormalBasis b₀ fun P hP ↦ ?_
    let Q : MvPolynomial (Fin (d + 1)) ℝ := MvPolynomial.rename eFin.symm P
    have hQ_deg : Q.totalDegree ≤ t :=
      (MvPolynomial.totalDegree_rename_le eFin.symm P).trans hP
    have hPQ : P = MvPolynomial.rename eFin Q := by simp [Q]
    have heval : ∀ u : Metric.sphere (0 : Ed) 1,
        MvPolynomial.eval (fun a ↦ (b₀.repr (u : Ed)) a) P = MvPolynomial.sphereEval Q u :=
      fun u ↦ by
        conv_lhs => rw [hPQ, MvPolynomial.eval_rename, Function.comp_def]
        simp_rw [hb₀_repr, ← MvPolynomial.sphereEval_apply]
    have hq := (hx.2 Q hQ_deg).symm
    have hint_eq :
        (∫ u : Metric.sphere (0 : Ed) 1,
            MvPolynomial.eval (fun a ↦ (b₀.repr (u : Ed)) a) P
            ∂TauCeti.Probability.uniformSphereMeasure Ed) =
          ∫ y : Quadrature.UnitSphere d, MvPolynomial.sphereEval Q y
            ∂Quadrature.sphereProbMeasure d := by
      rw [Quadrature.sphereProbMeasure_def]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall heval)
    have hsum_eq :
        (∑ i : Fin N, MvPolynomial.eval (fun a ↦ (b₀.repr (x i : Ed)) a) P) =
          ∑ i : Fin N, MvPolynomial.sphereEval Q (x i) :=
      Finset.sum_congr rfl fun i _ ↦ heval (x i)
    rw [Fintype.card_fin, hint_eq, hsum_eq]
    exact hq

/-- Every sphere `Quadrature.UnitSphere d` admits an injective `2`-point spherical `1`-design. -/
theorem exists_injective_isSphericalDesign_one (d : ℕ) :
    ∃ x : Fin 2 → Quadrature.UnitSphere d,
      Function.Injective x ∧ IsSphericalDesign x 1 := by
  obtain ⟨x, hinj, hx⟩ := Quadrature.exists_nontrivial_isSphericalDesign d
  exact ⟨x, hinj, (isSphericalDesign_iff_quadrature d 1 x).mpr hx⟩

/-- **Univariate zonal polynomial quadrature**: every spherical `t`-design integrates univariate
polynomials `p(⟪x, ξ⟫_ℝ)` of degree at most `t` identically to the uniform sphere measure for any
unit direction `ξ`. -/
theorem IsSphericalDesign.eval_univPoly_inner_eq {y : ι → Metric.sphere (0 : E) 1} {t : ℕ}
    (hy : IsSphericalDesign y t) (ξ : Metric.sphere (0 : E) 1)
    (p : ℝ[X]) (hp : p.natDegree ≤ t) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p.eval ⟪(y i : E), (ξ : E)⟫_ℝ) =
      ∫ x : Metric.sphere (0 : E) 1, p.eval ⟪(x : E), (ξ : E)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  let b := stdOrthonormalBasis ℝ E
  let d := Module.finrank ℝ E
  let L : MvPolynomial (Fin d) ℝ :=
    ∑ a : Fin d, MvPolynomial.C ((b.repr (ξ : E)) a) * MvPolynomial.X a
  have hL_deg : L.totalDegree ≤ 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun a _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ k ∈ Finset.range (p.natDegree + 1), MvPolynomial.C (p.coeff k) * L ^ k
  have hP_deg : P.totalDegree ≤ t := by
    refine (MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_).trans hp
    have hk' : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow L k).trans <|
      (Nat.mul_le_mul_left k hL_deg).trans (by simpa using hk')
  have hP_eval : ∀ v : E,
      MvPolynomial.eval (fun a ↦ (b.repr v) a) P = p.eval ⟪v, (ξ : E)⟫_ℝ := by
    intro v
    have hinner : MvPolynomial.eval (fun a ↦ (b.repr v) a) L = ⟪v, (ξ : E)⟫_ℝ := by
      simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [← b.repr.inner_map_map v (ξ : E), PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [mul_comm]
    simp only [P, map_sum, map_mul, map_pow, MvPolynomial.eval_C, hinner]
    exact (Polynomial.eval_eq_sum_range (p := p) ⟪v, (ξ : E)⟫_ℝ).symm
  simpa only [hP_eval] using hy b P hP_deg

end BasicAPI

/-! ### 2. Exact Zonal Legendre Moments and Second-Moment Bounds on `S²` -/

section ZonalLegendreS2

private lemma integral_zonal_fin3_eq_integral_Icc
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g ⟪(x : EuclideanSpace ℝ (Fin 3)), (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, g u := by
  have hcomm : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      g ⟪(x : EuclideanSpace ℝ (Fin 3)), (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ) =
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        g ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    ext x; rw [real_inner_comm]
  rw [hcomm, MeasureTheory.integral_zonal_uniformSphereMeasure (by omega : 2 ≤ 3) ξ
    hg.aestronglyMeasurable, MeasureTheory.sphereZonalNormConst_three]
  simp only [Nat.reduceSub, pow_one]
  congr 1
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := 0) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := g)
    Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ)
    (fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  simp only [Real.cos_zero, Real.cos_pi, smul_eq_mul, neg_mul,
    intervalIntegral.integral_neg] at hsub
  rw [intervalIntegral.integral_symm (-1) 1] at hsub
  have hmul : (fun θ ↦ g (Real.cos θ) * Real.sin θ) =
      fun θ ↦ Real.sin θ * g (Real.cos θ) := funext fun θ ↦ mul_comm _ _
  rw [hmul]
  exact neg_inj.mp hsub

/-- **Exact zonal Legendre expectation on `S²`**: for every `ξ ∈ S²` and `n : ℕ`,
`∫_{S²} Pₙ(⟪x, ξ⟫_ℝ) dσ(x)` equals `1` if `n = 0` and `0` otherwise. -/
theorem integral_aeval_legendre_inner_uniformSphereMeasure (n : ℕ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Polynomial.aeval ⟪(x : EuclideanSpace ℝ (Fin 3)),
          (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ (PaperLib.Polynomial.legendre n)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      if n = 0 then 1 else 0 := by
  have hcont : Continuous (fun u : ℝ ↦ Polynomial.aeval u (PaperLib.Polynomial.legendre n)) := by
    simp_rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact Polynomial.continuous _
  rw [integral_zonal_fin3_eq_integral_Icc ξ hcont]
  have hmul : (fun u : ℝ ↦ Polynomial.aeval u (PaperLib.Polynomial.legendre n)) =
      fun u ↦ Polynomial.aeval u (PaperLib.Polynomial.legendre n) *
        Polynomial.aeval u (PaperLib.Polynomial.legendre 0) := by
    ext u; simp [PaperLib.Polynomial.legendre_zero]
  rw [hmul, Polynomial.integral_aeval_legendre_mul n 0]
  split_ifs <;> norm_num

variable {ι : Type*} [Fintype ι]

/-- **Normalized Legendre quadrature on `S²`**: for a spherical `t`-design `y` on `S²` and
`n ≤ t`, the average of `Pₙ(⟪yᵢ, ξ⟫_ℝ)` equals `1` if `n = 0` and `0` otherwise. -/
theorem IsSphericalDesign.sum_aeval_legendre_eq
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℕ}
    (hy : IsSphericalDesign y t) {n : ℕ} (hn : n ≤ t)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        Polynomial.aeval ⟪(y i : EuclideanSpace ℝ (Fin 3)),
          (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ (PaperLib.Polynomial.legendre n)) =
      if n = 0 then 1 else 0 := by
  let p : ℝ[X] := (PaperLib.Polynomial.legendre n).map (algebraMap ℚ ℝ)
  have hp_deg : p.natDegree ≤ t :=
    (PaperLib.Polynomial.natDegree_map_legendre (R := ℝ) n).le.trans hn
  have hp_eval : ∀ u : ℝ, p.eval u = Polynomial.aeval u (PaperLib.Polynomial.legendre n) :=
    fun u ↦ by rw [Polynomial.eval_map, Polynomial.aeval_def]
  simpa only [hp_eval, integral_aeval_legendre_inner_uniformSphereMeasure] using
    hy.eval_univPoly_inner_eq ξ p hp_deg

/-- **Unnormalized Legendre sum on `S²`**: for a spherical `t`-design `y` on `S²` and `n ≤ t`,
`∑ i, Pₙ(⟪yᵢ, ξ⟫_ℝ)` equals `|ι|` if `n = 0` and `0` otherwise. -/
theorem IsSphericalDesign.sum_aeval_legendre_eq'
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℕ}
    (hy : IsSphericalDesign y t) {n : ℕ} (hn : n ≤ t)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∑ i : ι, Polynomial.aeval ⟪(y i : EuclideanSpace ℝ (Fin 3)),
        (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ (PaperLib.Polynomial.legendre n)) =
      if n = 0 then (Fintype.card ι : ℝ) else 0 := by
  have h := hy.sum_aeval_legendre_eq hn ξ
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.card_pos.ne'
  rw [inv_mul_eq_iff_eq_mul₀ hcard] at h
  rw [h]
  split_ifs <;> ring

/-- **Zero-centroid property**: every spherical `t`-design on `S²` with `1 ≤ t` has centroid `0`. -/
theorem IsSphericalDesign.sum_eq_zero
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℕ}
    (hy : IsSphericalDesign y t) (ht : 1 ≤ t) :
    ∑ i : ι, (y i : EuclideanSpace ℝ (Fin 3)) = 0 := by
  refine PiLp.ext fun a ↦ ?_
  let ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single a 1, by simp⟩
  have h := hy.sum_aeval_legendre_eq' ht ξ
  simp only [one_ne_zero, ↓reduceIte, PaperLib.Polynomial.legendre_one] at h
  have hinner : ⟪∑ i : ι, (y i : EuclideanSpace ℝ (Fin 3)),
      EuclideanSpace.single a (1 : ℝ)⟫_ℝ =
      (∑ i : ι, (y i : EuclideanSpace ℝ (Fin 3))) a := by
    simp [EuclideanSpace.inner_single_right]
  rw [PiLp.zero_apply, ← hinner, sum_inner]
  simpa [ξ] using h

/-- **Tight frame / second-moment identity on `S²`**: for every spherical `t`-design `y` on `S²`
with `2 ≤ t` and every unit direction `ξ ∈ S²`, `∑ i, ⟪yᵢ, ξ⟫_ℝ ^ 2 = |ι| / 3`. -/
theorem IsSphericalDesign.sum_inner_sq_eq
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℕ}
    (hy : IsSphericalDesign y t) (ht : 2 ≤ t)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∑ i : ι, ⟪(y i : EuclideanSpace ℝ (Fin 3)),
        (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2 =
      (Fintype.card ι : ℝ) / 3 := by
  have h := hy.sum_aeval_legendre_eq' ht ξ
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, PaperLib.Polynomial.legendre_two, map_sub, map_mul,
    map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_div₀, map_ofNat, map_one,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  linarith

/-- **First-moment lower bound on `S²`**: for every spherical `t`-design `y` on `S²` with `2 ≤ t`
and every `ξ ∈ S²`, `2 / 3 ≤ (2 / |ι|) * ∑ i, |⟪yᵢ, ξ⟫_ℝ|`. -/
theorem IsSphericalDesign.two_div_three_le_sum_abs_inner
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℕ}
    (hy : IsSphericalDesign y t) (ht : 2 ≤ t)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (2 : ℝ) / 3 ≤ (2 / (Fintype.card ι : ℝ)) *
      ∑ i : ι, |⟪(y i : EuclideanSpace ℝ (Fin 3)),
        (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ| := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hy.card_pos
  have hle : (Fintype.card ι : ℝ) / 3 ≤
      ∑ i : ι, |⟪(y i : EuclideanSpace ℝ (Fin 3)),
        (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ| := by
    rw [← hy.sum_inner_sq_eq ht ξ]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |⟪(y i : EuclideanSpace ℝ (Fin 3)),
        (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ| ≤ 1 := by
      simpa [norm_eq_of_mem_sphere] using
        abs_real_inner_le_norm (y i : EuclideanSpace ℝ (Fin 3))
          (ξ : EuclideanSpace ℝ (Fin 3))
    nlinarith [sq_abs ⟪(y i : EuclideanSpace ℝ (Fin 3)),
      (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ,
      abs_nonneg ⟪(y i : EuclideanSpace ℝ (Fin 3)),
        (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ]
  calc (2 : ℝ) / 3
      = (2 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) / 3) := by
        field_simp [hcard.ne']
    _ ≤ (2 / (Fintype.card ι : ℝ)) *
          ∑ i : ι, |⟪(y i : EuclideanSpace ℝ (Fin 3)),
            (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ| :=
        mul_le_mul_of_nonneg_left hle (by positivity)

/-- **First-moment upper bound on `S²`**: for every spherical `t`-design `y` on `S²` with `2 ≤ t`
and every `ξ ∈ S²`, `(2 / |ι|) * ∑ i, |⟪yᵢ, ξ⟫_ℝ| ≤ 2 / √3`. -/
theorem IsSphericalDesign.sum_abs_inner_le_two_div_sqrt_three
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℕ}
    (hy : IsSphericalDesign y t) (ht : 2 ≤ t)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (2 / (Fintype.card ι : ℝ)) *
      ∑ i : ι, |⟪(y i : EuclideanSpace ℝ (Fin 3)),
        (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ| ≤
      2 / Real.sqrt 3 := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hy.card_pos
  let f : ι → ℝ := fun i ↦
    |⟪(y i : EuclideanSpace ℝ (Fin 3)), (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ|
  have hcs : (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 := by
    have h0 : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hid : ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
        2 * ((Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 - (∑ i : ι, f i) ^ 2) := by
      have hsub : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - 2 * (f i * f j) :=
        fun i j ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hsq_sum : ∑ i : ι, f i ^ 2 = (Fintype.card ι : ℝ) / 3 := by
    simpa [f, sq_abs] using hy.sum_inner_sq_eq ht ξ
  rw [hsq_sum] at hcs
  have hsqrt : ∑ i : ι, f i ≤ (Fintype.card ι : ℝ) / Real.sqrt 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  calc (2 / (Fintype.card ι : ℝ)) * ∑ i : ι, f i
      ≤ (2 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) / Real.sqrt 3) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = 2 / Real.sqrt 3 := by field_simp [hcard.ne']

/-- **Zonotope / spherical Radon contraction bound on `S²`**: for every spherical `t`-design `y` on
`S²` with `2 ≤ t` and every `ξ ∈ S²`, `|(2 / |ι|) * ∑ i, |⟪yᵢ, ξ⟫_ℝ| - 1| ≤ 1 / 3`. -/
theorem IsSphericalDesign.abs_two_div_card_mul_sum_abs_sub_one_le
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℕ}
    (hy : IsSphericalDesign y t) (ht : 2 ≤ t)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    |(2 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, |⟪(y i : EuclideanSpace ℝ (Fin 3)),
          (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ| - 1| ≤
      1 / 3 := by
  have hlo := hy.two_div_three_le_sum_abs_inner ht ξ
  have hhi := hy.sum_abs_inner_le_two_div_sqrt_three ht ξ
  have hsqrt : 2 / Real.sqrt 3 ≤ 4 / 3 := by
    have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
    rw [div_le_div_iff₀ hs (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Strict contraction `|(2 / |ι|) * ∑ i, |⟪yᵢ, ξ⟫_ℝ| - 1| < 1` for every spherical `t`-design on
`S²` with `2 ≤ t`. -/
theorem IsSphericalDesign.abs_two_div_card_mul_sum_abs_sub_one_lt
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℕ}
    (hy : IsSphericalDesign y t) (ht : 2 ≤ t)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    |(2 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, |⟪(y i : EuclideanSpace ℝ (Fin 3)),
          (ξ : EuclideanSpace ℝ (Fin 3))⟫_ℝ| - 1| < 1 :=
  (hy.abs_two_div_card_mul_sum_abs_sub_one_le ht ξ).trans_lt (by norm_num)

end ZonalLegendreS2

/-! ### 3. Monomial Quadrature Criterion on `S²` (`t ≤ 5`) and Constant-Family Sharpness -/

section MonomialQuadratureS2

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := Metric.sphere (0 : E3) 1

private noncomputable def fin3EquivFinrank : Fin 3 ≃ Fin (Module.finrank ℝ E3) :=
  finCongr finrank_euclideanSpace_fin.symm

private noncomputable def stdBasisFin3 :
    OrthonormalBasis (Fin (Module.finrank ℝ E3)) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).reindex fin3EquivFinrank

private lemma stdBasisFin3_repr_apply (v : E3) (k : Fin 3) :
    (stdBasisFin3.repr v) (fin3EquivFinrank k) = v k := by
  rw [stdBasisFin3, OrthonormalBasis.repr_reindex, Equiv.symm_apply_apply,
    EuclideanSpace.basisFun_repr]

/-- Universal spherical monomial moment formula on `S²`: `0` when any of `a, b, c` is odd, and
`((a - 1)!! * (b - 1)!! * (c - 1)!!) / (a + b + c + 1)!!` when `a, b, c` are all even. -/
def sphereFin3MonomialIntegral (a b c : ℕ) : ℝ :=
  if Odd a ∨ Odd b ∨ Odd c then 0
  else
    (((a - 1).doubleFactorial * (b - 1).doubleFactorial *
      (c - 1).doubleFactorial : ℕ) : ℝ) /
      ((a + b + c + 1).doubleFactorial : ℝ)

/-- Definitional formula for `InnerProductGeometry.sphereFin3MonomialIntegral`. -/
theorem sphereFin3MonomialIntegral_def (a b c : ℕ) :
    sphereFin3MonomialIntegral a b c =
      if Odd a ∨ Odd b ∨ Odd c then 0
      else
        (((a - 1).doubleFactorial * (b - 1).doubleFactorial *
          (c - 1).doubleFactorial : ℕ) : ℝ) /
          ((a + b + c + 1).doubleFactorial : ℝ) := by
  rfl

/-- Constant monomial `(0, 0, 0)` has integral `1` on `S²`. -/
@[simp]
theorem sphereFin3MonomialIntegral_zero : sphereFin3MonomialIntegral 0 0 0 = 1 := by
  simp [sphereFin3MonomialIntegral_def]

/-- Even-exponent double-factorial formula for `sphereFin3MonomialIntegral`. -/
theorem sphereFin3MonomialIntegral_of_even {a b c : ℕ}
    (ha : ¬ Odd a) (hb : ¬ Odd b) (hc : ¬ Odd c) :
    sphereFin3MonomialIntegral a b c =
      (((a - 1).doubleFactorial * (b - 1).doubleFactorial *
        (c - 1).doubleFactorial : ℕ) : ℝ) /
        ((a + b + c + 1).doubleFactorial : ℝ) := by
  rw [sphereFin3MonomialIntegral_def, ite_eq_right_iff.mpr (by tauto)]

/-- Rational values of `sphereFin3MonomialIntegral a b c` for even `a, b, c` with total degree
`a + b + c ≤ 5`. -/
theorem sphereFin3MonomialIntegral_of_even_le_five {a b c : ℕ} (habc : a + b + c ≤ 5)
    (ha : ¬ Odd a) (hb : ¬ Odd b) (hc : ¬ Odd c) :
    sphereFin3MonomialIntegral a b c =
      if a + b + c = 0 then 1
      else if a + b + c = 2 then 1 / 3
      else if a = 4 ∨ b = 4 ∨ c = 4 then 1 / 5
      else 1 / 15 := by
  rw [sphereFin3MonomialIntegral_of_even ha hb hc]
  obtain ⟨p, rfl⟩ := Nat.not_odd_iff_even.mp ha
  obtain ⟨q, rfl⟩ := Nat.not_odd_iff_even.mp hb
  obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hc
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  have hr : r ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> interval_cases r <;> first
    | omega
    | norm_num [Nat.doubleFactorial]

private def coordRefl0 : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 ![-x 0, x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![-x 0, x 1, x 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 ![-x 0, x 1, x 2]‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq]

private def coordCycle : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 ![x 1, x 2, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![x 2, x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 ![x 1, x 2, x 0]‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma integrable_sphere_fin3_monomial (a b c : ℕ) :
    Integrable (fun x : S2 ↦ (x : E3) 0 ^ a * (x : E3) 1 ^ b * (x : E3) 2 ^ c)
      (TauCeti.Probability.uniformSphereMeasure E3) := by
  have hcont : Continuous (fun x : S2 ↦ (x : E3) 0 ^ a * (x : E3) 1 ^ b * (x : E3) 2 ^ c) := by
    fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  have hcoord : ∀ k : Fin 3, |(x : E3) k| ≤ 1 := fun k ↦ by
    have h1 : |(x : E3) k| ≤ ‖(x : E3)‖ := by
      simpa using PiLp.norm_apply_le (x : E3) k
    simpa [norm_eq_of_mem_sphere x] using h1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have ha : |(x : E3) 0| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg _) (hcoord 0)
  have hb : |(x : E3) 1| ^ b ≤ 1 := pow_le_one₀ (abs_nonneg _) (hcoord 1)
  have hc : |(x : E3) 2| ^ c ≤ 1 := pow_le_one₀ (abs_nonneg _) (hcoord 2)
  calc |(x : E3) 0| ^ a * |(x : E3) 1| ^ b * |(x : E3) 2| ^ c
      ≤ 1 * 1 * 1 :=
        mul_le_mul (mul_le_mul ha hb (by positivity) zero_le_one) hc (by positivity)
          (by positivity)
    _ = 1 := by ring

private lemma integral_sphere_fin3_monomial_cycle (a b c : ℕ) :
    (∫ x : S2, (x : E3) 0 ^ a * (x : E3) 1 ^ b * (x : E3) 2 ^ c
      ∂TauCeti.Probability.uniformSphereMeasure E3) =
    ∫ x : S2, (x : E3) 0 ^ c * (x : E3) 1 ^ a * (x : E3) 2 ^ b
      ∂TauCeti.Probability.uniformSphereMeasure E3 := by
  let g : S2 → S2 := Subtype.map coordCycle fun x hx ↦ by simpa using hx
  have hg : Measurable g := coordCycle.continuous.measurable.subtype_map _
  have hcont : Continuous
      (fun x : S2 ↦ (x : E3) 0 ^ a * (x : E3) 1 ^ b * (x : E3) 2 ^ c) := by fun_prop
  have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E3)
    hg.aemeasurable hcont.aestronglyMeasurable
  rw [coordCycle.map_uniformSphereMeasure] at hmap
  rw [hmap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsub : (g x : E3) 0 = (x : E3) 1 ∧ (g x : E3) 1 = (x : E3) 2 ∧
      (g x : E3) 2 = (x : E3) 0 := ⟨rfl, rfl, rfl⟩
  rw [hsub.1, hsub.2.1, hsub.2.2]
  ring

private lemma integral_sphere_fin3_monomial_of_odd_left {a : ℕ} (ha : Odd a) (b c : ℕ) :
    (∫ x : S2, (x : E3) 0 ^ a * (x : E3) 1 ^ b * (x : E3) 2 ^ c
      ∂TauCeti.Probability.uniformSphereMeasure E3) = 0 := by
  let g : S2 → S2 := Subtype.map coordRefl0 fun x hx ↦ by simpa using hx
  have hg : Measurable g := coordRefl0.continuous.measurable.subtype_map _
  have hcont : Continuous
      (fun x : S2 ↦ (x : E3) 0 ^ a * (x : E3) 1 ^ b * (x : E3) 2 ^ c) := by fun_prop
  have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E3)
    hg.aemeasurable hcont.aestronglyMeasurable
  rw [coordRefl0.map_uniformSphereMeasure] at hmap
  have hneg : (fun x : S2 ↦ (g x : E3) 0 ^ a * (g x : E3) 1 ^ b * (g x : E3) 2 ^ c) =
      fun x : S2 ↦ -((x : E3) 0 ^ a * (x : E3) 1 ^ b * (x : E3) 2 ^ c) := by
    ext x
    have hsub : (g x : E3) 0 = -(x : E3) 0 ∧ (g x : E3) 1 = (x : E3) 1 ∧
        (g x : E3) 2 = (x : E3) 2 := ⟨rfl, rfl, rfl⟩
    rw [hsub.1, hsub.2.1, hsub.2.2, ha.neg_pow]
    ring
  rw [hneg, integral_neg] at hmap
  linarith

private lemma sphere_fin3_norm_sq_eq (x : S2) :
    (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere x)
  rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma integral_sphere_fin3_sq_zero :
    (∫ x : S2, (x : E3) 0 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 3 := by
  have h01 : (∫ x : S2, (x : E3) 1 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) =
      ∫ x : S2, (x : E3) 0 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3 := by
    simpa using (integral_sphere_fin3_monomial_cycle 2 0 0).symm
  have h02 : (∫ x : S2, (x : E3) 2 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) =
      ∫ x : S2, (x : E3) 0 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3 := by
    simpa using integral_sphere_fin3_monomial_cycle 0 0 2
  have hint0 : Integrable (fun x : S2 ↦ (x : E3) 0 ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E3) := by
    simpa using integrable_sphere_fin3_monomial 2 0 0
  have hint1 : Integrable (fun x : S2 ↦ (x : E3) 1 ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E3) := by
    simpa using integrable_sphere_fin3_monomial 0 2 0
  have hint2 : Integrable (fun x : S2 ↦ (x : E3) 2 ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E3) := by
    simpa using integrable_sphere_fin3_monomial 0 0 2
  have hint01 : Integrable (fun x : S2 ↦ (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E3) := hint0.add hint1
  have hsum : (∫ x : S2, (x : E3) 0 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) +
      (∫ x : S2, (x : E3) 1 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) +
      (∫ x : S2, (x : E3) 2 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 := by
    rw [← integral_add hint0 hint1, ← integral_add hint01 hint2]
    have hfun : (fun x : S2 ↦ (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2) =
        fun _ : S2 ↦ (1 : ℝ) := funext sphere_fin3_norm_sq_eq
    rw [hfun]
    simp
  linarith

private lemma integral_sphere_fin3_pow_four_zero :
    (∫ x : S2, (x : E3) 0 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 5 := by
  let ξ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hinner : ∀ x : S2, ⟪(x : E3), (ξ : E3)⟫_ℝ = (x : E3) 0 := fun x ↦ by
    simp [ξ, EuclideanSpace.inner_single_right]
  have hz := integral_zonal_fin3_eq_integral_Icc ξ
    (by fun_prop : Continuous fun u : ℝ ↦ u ^ 4)
  simp_rw [hinner] at hz
  rw [hz, integral_pow]
  norm_num

private lemma integral_sphere_fin3_sq_mul_sq :
    (∫ x : S2, (x : E3) 0 ^ 2 * (x : E3) 1 ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 15 := by
  have h400 : (∫ x : S2, (x : E3) 0 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 5 :=
    integral_sphere_fin3_pow_four_zero
  have h040 : (∫ x : S2, (x : E3) 1 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 5 := by
    have h : (∫ x : S2, (x : E3) 1 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) =
        ∫ x : S2, (x : E3) 0 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3 := by
      simpa using (integral_sphere_fin3_monomial_cycle 4 0 0).symm
    exact h.trans h400
  have h004 : (∫ x : S2, (x : E3) 2 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 5 := by
    have h : (∫ x : S2, (x : E3) 2 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) =
        ∫ x : S2, (x : E3) 0 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3 := by
      simpa using integral_sphere_fin3_monomial_cycle 0 0 4
    exact h.trans h400
  have h202 : (∫ x : S2, (x : E3) 0 ^ 2 * (x : E3) 2 ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E3) =
      ∫ x : S2, (x : E3) 0 ^ 2 * (x : E3) 1 ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E3 := by
    simpa using integral_sphere_fin3_monomial_cycle 2 0 2
  have h022 : (∫ x : S2, (x : E3) 1 ^ 2 * (x : E3) 2 ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E3) =
      ∫ x : S2, (x : E3) 0 ^ 2 * (x : E3) 1 ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E3 := by
    have h : (∫ x : S2, (x : E3) 1 ^ 2 * (x : E3) 2 ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E3) =
        ∫ x : S2, (x : E3) 0 ^ 2 * (x : E3) 2 ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure E3 := by
      simpa using integral_sphere_fin3_monomial_cycle 0 2 2
    exact h.trans h202
  have hint400 : Integrable (fun x : S2 ↦ (x : E3) 0 ^ 4)
      (TauCeti.Probability.uniformSphereMeasure E3) := by
    simpa using integrable_sphere_fin3_monomial 4 0 0
  have hint040 : Integrable (fun x : S2 ↦ (x : E3) 1 ^ 4)
      (TauCeti.Probability.uniformSphereMeasure E3) := by
    simpa using integrable_sphere_fin3_monomial 0 4 0
  have hint004 : Integrable (fun x : S2 ↦ (x : E3) 2 ^ 4)
      (TauCeti.Probability.uniformSphereMeasure E3) := by
    simpa using integrable_sphere_fin3_monomial 0 0 4
  have hint220 : Integrable (fun x : S2 ↦ 2 * ((x : E3) 0 ^ 2 * (x : E3) 1 ^ 2))
      (TauCeti.Probability.uniformSphereMeasure E3) := by
    simpa using (integrable_sphere_fin3_monomial 2 2 0).const_mul 2
  have hint202 : Integrable (fun x : S2 ↦ 2 * ((x : E3) 0 ^ 2 * (x : E3) 2 ^ 2))
      (TauCeti.Probability.uniformSphereMeasure E3) := by
    simpa using (integrable_sphere_fin3_monomial 2 0 2).const_mul 2
  have hint022 : Integrable (fun x : S2 ↦ 2 * ((x : E3) 1 ^ 2 * (x : E3) 2 ^ 2))
      (TauCeti.Probability.uniformSphereMeasure E3) := by
    simpa using (integrable_sphere_fin3_monomial 0 2 2).const_mul 2
  have hint40 : Integrable (fun x : S2 ↦ (x : E3) 0 ^ 4 + (x : E3) 1 ^ 4)
      (TauCeti.Probability.uniformSphereMeasure E3) := hint400.add hint040
  have hint4 : Integrable (fun x : S2 ↦ (x : E3) 0 ^ 4 + (x : E3) 1 ^ 4 + (x : E3) 2 ^ 4)
      (TauCeti.Probability.uniformSphereMeasure E3) := hint40.add hint004
  have hint20 : Integrable
      (fun x : S2 ↦ 2 * ((x : E3) 0 ^ 2 * (x : E3) 1 ^ 2) +
        2 * ((x : E3) 0 ^ 2 * (x : E3) 2 ^ 2))
      (TauCeti.Probability.uniformSphereMeasure E3) := hint220.add hint202
  have hint2 : Integrable
      (fun x : S2 ↦ 2 * ((x : E3) 0 ^ 2 * (x : E3) 1 ^ 2) +
        2 * ((x : E3) 0 ^ 2 * (x : E3) 2 ^ 2) +
        2 * ((x : E3) 1 ^ 2 * (x : E3) 2 ^ 2))
      (TauCeti.Probability.uniformSphereMeasure E3) := hint20.add hint022
  have hcmul : ∀ (c : ℝ) (f : S2 → ℝ),
      (∫ x : S2, c * f x ∂TauCeti.Probability.uniformSphereMeasure E3) =
        c * ∫ x : S2, f x ∂TauCeti.Probability.uniformSphereMeasure E3 :=
    fun c f ↦ integral_const_mul c f
  have htot :
      ((∫ x : S2, (x : E3) 0 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) +
       (∫ x : S2, (x : E3) 1 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) +
       (∫ x : S2, (x : E3) 2 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3)) +
      (2 * (∫ x : S2, (x : E3) 0 ^ 2 * (x : E3) 1 ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E3) +
       2 * (∫ x : S2, (x : E3) 0 ^ 2 * (x : E3) 2 ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E3) +
       2 * (∫ x : S2, (x : E3) 1 ^ 2 * (x : E3) 2 ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E3)) = 1 := by
    rw [← hcmul 2 (fun x : S2 ↦ (x : E3) 0 ^ 2 * (x : E3) 1 ^ 2),
      ← hcmul 2 (fun x : S2 ↦ (x : E3) 0 ^ 2 * (x : E3) 2 ^ 2),
      ← hcmul 2 (fun x : S2 ↦ (x : E3) 1 ^ 2 * (x : E3) 2 ^ 2),
      ← integral_add hint400 hint040, ← integral_add hint40 hint004,
      ← integral_add hint220 hint202, ← integral_add hint20 hint022,
      ← integral_add hint4 hint2]
    have hfun : (fun x : S2 ↦
        ((x : E3) 0 ^ 4 + (x : E3) 1 ^ 4 + (x : E3) 2 ^ 4) +
        (2 * ((x : E3) 0 ^ 2 * (x : E3) 1 ^ 2) +
         2 * ((x : E3) 0 ^ 2 * (x : E3) 2 ^ 2) +
         2 * ((x : E3) 1 ^ 2 * (x : E3) 2 ^ 2))) = fun _ : S2 ↦ (1 : ℝ) := by
      ext x
      linear_combination congrArg (· ^ 2) (sphere_fin3_norm_sq_eq x)
    rw [hfun]
    simp
  linarith

/-- **Exact monomial quadrature moments on `S²` up to total degree `5`**: computes
`∫_{S²} x₀^a x₁^b x₂^c dσ(x)` for every `a + b + c ≤ 5`. -/
theorem integral_sphere_fin3_monomial {a b c : ℕ} (habc : a + b + c ≤ 5) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (x : EuclideanSpace ℝ (Fin 3)) 0 ^ a *
          (x : EuclideanSpace ℝ (Fin 3)) 1 ^ b *
          (x : EuclideanSpace ℝ (Fin 3)) 2 ^ c
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      sphereFin3MonomialIntegral a b c := by
  by_cases ha : Odd a
  · rw [integral_sphere_fin3_monomial_of_odd_left ha b c, sphereFin3MonomialIntegral_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ha) h]
  by_cases hb : Odd b
  · rw [integral_sphere_fin3_monomial_cycle, integral_sphere_fin3_monomial_cycle,
      integral_sphere_fin3_monomial_of_odd_left hb c a,
      sphereFin3MonomialIntegral_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inl hb)) h]
  by_cases hc : Odd c
  · rw [integral_sphere_fin3_monomial_cycle,
      integral_sphere_fin3_monomial_of_odd_left hc a b,
      sphereFin3MonomialIntegral_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr hc)) h]
  obtain ⟨p, rfl⟩ := Nat.not_odd_iff_even.mp ha
  obtain ⟨q, rfl⟩ := Nat.not_odd_iff_even.mp hb
  obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hc
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  have hr : r ≤ 2 := by omega
  have hsq0 : (∫ x : S2, (x : E3) 0 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 3 :=
    integral_sphere_fin3_sq_zero
  have hsq1 : (∫ x : S2, (x : E3) 1 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 3 := by
    simpa using (integral_sphere_fin3_monomial_cycle 2 0 0).symm.trans (by simpa using hsq0)
  have hsq2 : (∫ x : S2, (x : E3) 2 ^ 2 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 3 := by
    simpa using (integral_sphere_fin3_monomial_cycle 0 0 2).trans (by simpa using hsq0)
  have h40 : (∫ x : S2, (x : E3) 0 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 5 :=
    integral_sphere_fin3_pow_four_zero
  have h41 : (∫ x : S2, (x : E3) 1 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 5 := by
    simpa using (integral_sphere_fin3_monomial_cycle 4 0 0).symm.trans (by simpa using h40)
  have h42 : (∫ x : S2, (x : E3) 2 ^ 4 ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 5 := by
    simpa using (integral_sphere_fin3_monomial_cycle 0 0 4).trans (by simpa using h40)
  have h220 : (∫ x : S2, (x : E3) 0 ^ 2 * (x : E3) 1 ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 15 :=
    integral_sphere_fin3_sq_mul_sq
  have h202 : (∫ x : S2, (x : E3) 0 ^ 2 * (x : E3) 2 ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 15 := by
    simpa using (integral_sphere_fin3_monomial_cycle 2 0 2).trans (by simpa using h220)
  have h022 : (∫ x : S2, (x : E3) 1 ^ 2 * (x : E3) 2 ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E3) = 1 / 15 := by
    simpa using (integral_sphere_fin3_monomial_cycle 0 2 2).trans (by simpa using h202)
  interval_cases p <;> interval_cases q <;> interval_cases r <;> first
    | omega
    | (rw [sphereFin3MonomialIntegral_of_even_le_five habc (by decide) (by decide) (by decide)];
        simp [hsq0, hsq1, hsq2, h40, h41, h42, h220, h202, h022])

/-- **Monomial quadrature criterion on `S²` (`t ≤ 5`)**: a finite unit-vector family
`y : ι → S²` is a spherical `t`-design whenever its sample average agrees with
`sphereFin3MonomialIntegral a b c` for every triple `(a, b, c)` with `a + b + c ≤ t`. -/
theorem isSphericalDesign_of_monomial_fin3 {ι : Type*} [Fintype ι]
    {y : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℕ} (ht : t ≤ 5)
    (hy : ∀ a b c : ℕ, a + b + c ≤ t →
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        (y i : EuclideanSpace ℝ (Fin 3)) 0 ^ a *
          (y i : EuclideanSpace ℝ (Fin 3)) 1 ^ b *
          (y i : EuclideanSpace ℝ (Fin 3)) 2 ^ c) =
        sphereFin3MonomialIntegral a b c) :
    IsSphericalDesign y t := by
  refine isSphericalDesign_of_orthonormalBasis stdBasisFin3 fun P hP ↦ ?_
  let Q : MvPolynomial (Fin 3) ℝ := MvPolynomial.rename fin3EquivFinrank.symm P
  have hQ_deg : Q.totalDegree ≤ t :=
    (MvPolynomial.totalDegree_rename_le fin3EquivFinrank.symm P).trans hP
  have hPQ : P = MvPolynomial.rename fin3EquivFinrank Q := by simp [Q]
  have heval : ∀ v : E3,
      MvPolynomial.eval (fun a ↦ (stdBasisFin3.repr v) a) P =
        ∑ s ∈ Q.support, Q.coeff s * (v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ s 2) := fun v ↦ by
    conv_lhs => rw [hPQ, MvPolynomial.eval_rename]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    simp [Fin.prod_univ_three, Function.comp_apply, stdBasisFin3_repr_apply]
  simp_rw [heval]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hint : ∀ s ∈ Q.support, Integrable
      (fun x : S2 ↦ Q.coeff s * ((x : E3) 0 ^ s 0 * (x : E3) 1 ^ s 1 * (x : E3) 2 ^ s 2))
      (TauCeti.Probability.uniformSphereMeasure E3) := fun s _ ↦
    (integrable_sphere_fin3_monomial (s 0) (s 1) (s 2)).const_mul (Q.coeff s)
  rw [MeasureTheory.integral_finsetSum Q.support hint]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_deg : s 0 + s 1 + s 2 ≤ t := by
    have hle := (MvPolynomial.le_totalDegree hs).trans hQ_deg
    simpa [Finsupp.sum_fintype, Fin.sum_univ_three] using hle
  rw [← Finset.mul_sum, mul_left_comm, MeasureTheory.integral_const_mul,
    hy (s 0) (s 1) (s 2) hs_deg, integral_sphere_fin3_monomial (hs_deg.trans ht)]

private lemma sum_fin_two_mul {k : ℕ} (f : Fin (2 * k) → ℝ) :
    ∑ i : Fin (2 * k), f i =
      ∑ j : Fin k, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun p ↦ by ext <;> simp <;> omega
      right_inv := fun i ↦ by ext; simp; omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Fin.sum_univ_two, e]

/-- **Antipodally paired monomial quadrature criterion on `S²` (`t ≤ 5`)**: when
`y : Fin (2 * k) → S²` consists of `k` antipodal pairs `y ⟨2 * j + 1, _⟩ = -y ⟨2 * j, _⟩`,
all odd total-degree monomials cancel identically and only even total-degree monomials
(`Even (a + b + c)`, `a + b + c ≤ t`) need to be checked on the `k` representatives. -/
theorem isSphericalDesign_of_even_monomial_fin3 {k : ℕ}
    {y : Fin (2 * k) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℕ} (ht : t ≤ 5)
    (hy_pair : ∀ j : Fin k,
      y ⟨2 * j.1 + 1, by omega⟩ = -y ⟨2 * j.1, by omega⟩)
    (hy_even : ∀ a b c : ℕ, a + b + c ≤ t → Even (a + b + c) →
      ((k : ℝ)⁻¹ * ∑ j : Fin k,
        (y ⟨2 * j.1, by omega⟩ : EuclideanSpace ℝ (Fin 3)) 0 ^ a *
          (y ⟨2 * j.1, by omega⟩ : EuclideanSpace ℝ (Fin 3)) 1 ^ b *
          (y ⟨2 * j.1, by omega⟩ : EuclideanSpace ℝ (Fin 3)) 2 ^ c) =
        sphereFin3MonomialIntegral a b c) :
    IsSphericalDesign y t := by
  refine isSphericalDesign_of_monomial_fin3 ht fun a b c habc ↦ ?_
  let f : Fin (2 * k) → ℝ := fun i ↦
    (y i : E3) 0 ^ a * (y i : E3) 1 ^ b * (y i : E3) 2 ^ c
  have hpair_f : ∀ j : Fin k,
      f ⟨2 * j.1 + 1, by omega⟩ = (-1 : ℝ) ^ (a + b + c) * f ⟨2 * j.1, by omega⟩ := fun j ↦ by
    have h0 : (y ⟨2 * j.1 + 1, by omega⟩ : E3) 0 = -(y ⟨2 * j.1, by omega⟩ : E3) 0 :=
      congrArg (fun p : S2 ↦ (p : E3) 0) (hy_pair j)
    have h1 : (y ⟨2 * j.1 + 1, by omega⟩ : E3) 1 = -(y ⟨2 * j.1, by omega⟩ : E3) 1 :=
      congrArg (fun p : S2 ↦ (p : E3) 1) (hy_pair j)
    have h2 : (y ⟨2 * j.1 + 1, by omega⟩ : E3) 2 = -(y ⟨2 * j.1, by omega⟩ : E3) 2 :=
      congrArg (fun p : S2 ↦ (p : E3) 2) (hy_pair j)
    dsimp only [f]
    rw [h0, h1, h2,
      neg_eq_neg_one_mul ((y ⟨2 * j.1, by omega⟩ : E3) 0),
      neg_eq_neg_one_mul ((y ⟨2 * j.1, by omega⟩ : E3) 1),
      neg_eq_neg_one_mul ((y ⟨2 * j.1, by omega⟩ : E3) 2)]
    ring
  rw [Fintype.card_fin, sum_fin_two_mul]
  by_cases hodd : Odd (a + b + c)
  · have hsum0 : ∑ j : Fin k, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hpair_f j, hodd.neg_one_pow]; ring
    have hodd_coord : Odd a ∨ Odd b ∨ Odd c := by
      by_contra hnot
      push Not at hnot
      have hev : Even (a + b + c) := (hnot.1.add hnot.2.1).add hnot.2.2
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    rw [hsum0, mul_zero, sphereFin3MonomialIntegral_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hodd_coord h]
  · have hev : Even (a + b + c) := Nat.not_odd_iff_even.mp hodd
    have hsum : ∑ j : Fin k, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) =
        2 * ∑ j : Fin k, f ⟨2 * j.1, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpair_f j, hev.neg_one_pow]
      ring
    rw [hsum, Nat.cast_mul, Nat.cast_ofNat, mul_inv, mul_comm (2 : ℝ)⁻¹ (k : ℝ)⁻¹,
      ← mul_assoc, mul_assoc (k : ℝ)⁻¹, inv_mul_cancel₀ two_ne_zero, mul_one]
    exact hy_even a b c habc hev

/-- Negative benchmark witness on `S²`: a nonempty constant configuration `fun _ ↦ ξ` is never a
spherical `t`-design for any `1 ≤ t`. -/
theorem not_isSphericalDesign_const_fin3 {ι : Type*} [Fintype ι] [Nonempty ι]
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℕ} (ht : 1 ≤ t) :
    ¬ IsSphericalDesign (fun _ : ι ↦ ξ) t := by
  intro h
  have hsum := h.sum_eq_zero ht
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ] at hsum
  have hnorm := congrArg norm hsum
  rw [norm_smul, norm_zero, Real.norm_natCast, norm_eq_of_mem_sphere ξ, mul_one] at hnorm
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hnorm

end MonomialQuadratureS2

end InnerProductGeometry
