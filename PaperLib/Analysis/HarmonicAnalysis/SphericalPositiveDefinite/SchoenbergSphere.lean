module

public import PaperLib.Analysis.HarmonicAnalysis.SphericalPositiveDefinite.RenormGegenbauer

import PaperLib.Analysis.MvPolynomial.CircleZonal
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Schoenberg Characterization of Positive-Definite Functions on $\mathbb{S}^d$

Develops **Schoenberg's theorem (1942)** for continuous geodesically isotropic positive-definite
functions on unit spheres $\mathbb{S}^d \subset \mathbb{R}^{d+1}$ ($d \ge 1$), together with the
Gegenbauer Fourier-projection operators and Poisson approximate identity reconstruction, proved
under standard Lean axioms:

1. **Spherical positive definiteness** `PaperLib.InnerProductSpace.IsSpherePositiveDefinite d ψ`:
   continuity of `ψ` on $[-1, 1]$ together with real positive semidefiniteness of the zonal
   kernel `(x, y) ↦ ψ ⟪x, y⟫` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`.
2. **Gegenbauer Fourier coefficients** `PaperLib.InnerProductSpace.sphereGegenbauerCoeff` and
   `PaperLib.InnerProductSpace.sphereRenormGegenbauerCoeff`: proved nonnegative for
   `IsSpherePositiveDefinite d ψ` via the Kolmogorov feature embedding
   (`Matrix.PosSemidef.kolmogorovFeature`) and Funk–Hecke formulas on $\mathbb{S}^1$ (`CircleZonal`)
   and $\mathbb{S}^d$ ($d \ge 2$, `SphericalZonal`).
3. **Schoenberg's theorem (1942)**
   `PaperLib.InnerProductSpace.isSpherePositiveDefinite_iff_existsUnique_tsum` and
   `PaperLib.InnerProductSpace.isSpherePositiveDefinite_iff_existsUnique_tsum_renormGegenbauer`:
   proved via the spherical Poisson kernel approximate identity
   (`PaperLib.Polynomial.hasSum_poissonKernel_sphere`,
   `PaperLib.Polynomial.integral_poissonKernel_sphere`) without external Tauberian machinery.

## Main declarations

* `PaperLib.InnerProductSpace.IsSpherePositiveDefinite`,
  `PaperLib.InnerProductSpace.isSpherePositiveDefinite_def`,
  `PaperLib.InnerProductSpace.isSpherePositiveDefinite_iff_forall`,
  `PaperLib.InnerProductSpace.IsSpherePositiveDefinite.nonneg_eval_one`,
  `PaperLib.InnerProductSpace.IsSpherePositiveDefinite.abs_le_eval_one`,
  `PaperLib.InnerProductSpace.IsSpherePositiveDefinite.of_le`,
  `PaperLib.InnerProductSpace.IsSpherePositiveDefinite.const_mul`,
  `PaperLib.InnerProductSpace.IsSpherePositiveDefinite.add`,
  `PaperLib.InnerProductSpace.IsSpherePositiveDefinite.tsum`,
  `PaperLib.InnerProductSpace.isSpherePositiveDefinite_sphericalGegenbauerPoly`,
  `PaperLib.InnerProductSpace.isSpherePositiveDefinite_renormGegenbauerPoly`,
  `PaperLib.InnerProductSpace.isSpherePositiveDefinite_tsum_sphericalGegenbauerPoly`,
  `PaperLib.InnerProductSpace.isSpherePositiveDefinite_tsum_renormGegenbauerPoly`.
* `PaperLib.InnerProductSpace.sphereGegenbauerCoeff`,
  `PaperLib.InnerProductSpace.sphereRenormGegenbauerCoeff`,
  `PaperLib.InnerProductSpace.sphereGegenbauerCoeff_nonneg`,
  `PaperLib.InnerProductSpace.sphereRenormGegenbauerCoeff_nonneg`,
  `PaperLib.InnerProductSpace.tendsto_integral_poissonKernel_sphere`,
  `PaperLib.InnerProductSpace.hasSum_sphereGegenbauerCoeff_of_nonneg`,
  `PaperLib.InnerProductSpace.isSpherePositiveDefinite_of_continuousOn_of_coeff_nonneg`,
  `PaperLib.InnerProductSpace.summable_sphereGegenbauerCoeff`,
  `PaperLib.InnerProductSpace.hasSum_sphereGegenbauerCoeff`,
  `PaperLib.InnerProductSpace.tsum_sphereGegenbauerCoeff_eq`,
  `PaperLib.InnerProductSpace.summable_sphereRenormGegenbauerCoeff`,
  `PaperLib.InnerProductSpace.hasSum_sphereRenormGegenbauerCoeff`,
  `PaperLib.InnerProductSpace.tsum_sphereRenormGegenbauerCoeff_eq`,
  `PaperLib.InnerProductSpace.isSpherePositiveDefinite_iff_existsUnique_tsum`,
  `PaperLib.InnerProductSpace.isSpherePositiveDefinite_iff_existsUnique_tsum_renormGegenbauer`.

## References

* I. J. Schoenberg, *Positive definite functions on spheres*, Duke Mathematical Journal (1942),
  `doi:10.1215/s0012-7094-42-00908-6`.
* Helmut Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge
  University Press, 1996, `doi:10.1017/cbo9780511530005`.
* Gábor Szegő, *Orthogonal Polynomials*, Colloquium Publications, vol. 23, American Mathematical
  Society, 1939, `doi:10.1090/coll/023`.
* D. Daley and E. Porcu, *Dimension walks and Schoenberg spectral measures*, Proceedings of the
  American Mathematical Society (2014), `doi:10.1090/s0002-9939-2014-11894-6`.
* Christian Berg and Emilio Porcu, *From Schoenberg Coefficients to Schoenberg Functions*,
  Constructive Approximation (2016), `doi:10.1007/s00365-016-9323-9`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Polynomial Polynomial Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix Nat Real RealInnerProductSpace Topology

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

/-! ### Definition and elementary closure properties of `IsSpherePositiveDefinite` -/

/-- The class $\mathcal{P}(\mathbb{S}^d)$ of continuous geodesically isotropic positive-definite
functions: `ψ : ℝ → ℝ` is continuous on `[-1, 1]` and `(x, y) ↦ ψ ⟪x, y⟫` is real positive
semidefinite on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`. -/
@[expose] def IsSpherePositiveDefinite (d : ℕ) (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Icc (-1 : ℝ) 1) ∧
    Matrix.PosSemidef fun x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ ψ ⟪x.1, y.1⟫

/-- Unfolding formula for `PaperLib.InnerProductSpace.IsSpherePositiveDefinite`. -/
theorem isSpherePositiveDefinite_def (d : ℕ) (ψ : ℝ → ℝ) :
    IsSpherePositiveDefinite d ψ ↔
      ContinuousOn ψ (Icc (-1 : ℝ) 1) ∧
        Matrix.PosSemidef fun x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ ψ ⟪x.1, y.1⟫ :=
  Iff.rfl

/-- Finite-quadratic-form characterization of
`PaperLib.InnerProductSpace.IsSpherePositiveDefinite`. -/
theorem isSpherePositiveDefinite_iff_forall (d : ℕ) (ψ : ℝ → ℝ) :
    IsSpherePositiveDefinite d ψ ↔
      ContinuousOn ψ (Icc (-1 : ℝ) 1) ∧
        ∀ {ι : Type*} [Fintype ι] (c : ι → ℝ)
            (x : ι → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
          0 ≤ ∑ i, ∑ j, c i * c j * ψ ⟪(x i).1, (x j).1⟫ := by
  rw [isSpherePositiveDefinite_def, TauCeti.posSemidef_iff_finite_sum]
  constructor
  · rintro ⟨hc, -, hpos⟩
    refine ⟨hc, fun c x ↦ (hpos x c).trans_eq ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_trivial]; ring
  · rintro ⟨hc, hpos⟩
    refine ⟨hc, fun a b ↦ by simp [real_inner_comm], fun v c ↦ (hpos c v).trans_eq ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_trivial]; ring

private lemma inner_sphere_mem_Icc {d : ℕ}
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ⟪x.1, y.1⟫ ∈ Icc (-1 : ℝ) 1 := by
  have hcs := abs_real_inner_le_norm x.1 y.1
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at hcs
  exact abs_le.mp hcs

private lemma exists_sphere_inner_eq {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ = x := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let e₀ : E := EuclideanSpace.single 0 1
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  let e₁ : E := EuclideanSpace.single i₁ 1
  have hne : (0 : Fin (d + 1)) ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₁] at this
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, E]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁, E]
  have horth : ⟪e₀, e₁⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁, hne]
  let u₀ : E := x • e₀ + Real.sqrt (1 - x ^ 2) • e₁
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hnorm_sq : ‖u₀‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      horth, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, he0_norm, he1_norm, mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt h1x]
    ring
  have hnorm : ‖u₀‖ = 1 := by nlinarith [norm_nonneg u₀]
  refine ⟨⟨u₀, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one,
    real_inner_comm, horth, mul_zero, add_zero]

/-- Nonnegativity at `x = 1`: `0 ≤ ψ 1` for every `IsSpherePositiveDefinite d ψ`. -/
theorem IsSpherePositiveDefinite.nonneg_eval_one {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) : 0 ≤ ψ 1 := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have h := Matrix.PosSemidef.diag_nonneg hψ.2 (i := e₀)
  have hself : ⟪e₀.1, e₀.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]
  simpa only [hself] using h

/-- Uniform bound `|ψ x| ≤ ψ 1` on `[-1, 1]` when `1 ≤ d`. -/
theorem IsSpherePositiveDefinite.abs_le_eval_one {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |ψ x| ≤ ψ 1 := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨u, hu⟩ := exists_sphere_inner_eq hd hx
  have h1 : ⟪u.1, u.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
  have h2 : ⟪e₀.1, e₀.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]
  have hu0 : ⟪u.1, e₀.1⟫ = x := hu
  have h0u : ⟪e₀.1, u.1⟫ = x := by rw [real_inner_comm]; exact hu
  have hquad (s : ℝ) : 0 ≤ (1 + s ^ 2) * ψ 1 + 2 * s * ψ x := by
    have hpos := ((isSpherePositiveDefinite_iff_forall.{0} d ψ).mp hψ).2
      (fun b : Bool ↦ if b then 1 else s) (fun b : Bool ↦ if b then u else e₀)
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hu0, h0u, h1, h2] at hpos
    linarith
  have hm := hquad (-1)
  have hp := hquad 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Dimension monotonicity `P(S^{d₂}) ⊆ P(S^{d₁})` for `d₁ ≤ d₂`. -/
theorem IsSpherePositiveDefinite.of_le {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d₂ ψ) : IsSpherePositiveDefinite d₁ ψ := by
  let ι₀ : EuclideanSpace ℝ (Fin (d₁ + 1)) → EuclideanSpace ℝ (Fin (d₂ + 1)) := fun x ↦
    (WithLp.equiv 2 (Fin (d₂ + 1) → ℝ)).symm fun j ↦
      if h : (j : ℕ) < d₁ + 1 then x ⟨j, h⟩ else 0
  have hinner (x y : EuclideanSpace ℝ (Fin (d₁ + 1))) : ⟪ι₀ x, ι₀ y⟫ = ⟪x, y⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    have hL : (∑ j : Fin (d₂ + 1), (ι₀ y) j * (ι₀ x) j) =
        ∑ n ∈ Finset.range (d₂ + 1),
          if h : n < d₁ + 1 then y ⟨n, h⟩ * x ⟨n, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [ι₀]
      split_ifs <;> simp
    have hR : (∑ i : Fin (d₁ + 1), y i * x i) =
        ∑ n ∈ Finset.range (d₁ + 1),
          if h : n < d₁ + 1 then y ⟨n, h⟩ * x ⟨n, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    rw [hL, hR, show d₂ + 1 = (d₁ + 1) + (d₂ - d₁) by omega, Finset.sum_range_add]
    have hzero : ∑ n ∈ Finset.range (d₂ - d₁),
        (if h : (d₁ + 1) + n < d₁ + 1 then y ⟨(d₁ + 1) + n, h⟩ * x ⟨(d₁ + 1) + n, h⟩ else 0) =
          0 :=
      Finset.sum_eq_zero fun n _ ↦ dite_eq_right (by omega)
    rw [hzero, add_zero]
  let ι : sphere (0 : EuclideanSpace ℝ (Fin (d₁ + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 := fun u ↦
    ⟨ι₀ u.1, mem_sphere_zero_iff_norm.mpr <| by
      have hsq : ‖ι₀ u.1‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere u, one_pow]
      nlinarith [norm_nonneg (ι₀ u.1)]⟩
  refine ⟨hψ.1, ?_⟩
  have heq : (fun x y : sphere (0 : EuclideanSpace ℝ (Fin (d₁ + 1))) 1 ↦ ψ ⟪x.1, y.1⟫) =
      Matrix.submatrix (fun x y : sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦ ψ ⟪x.1, y.1⟫)
        ι ι := by
    ext x y
    dsimp [Matrix.submatrix, ι]
    rw [hinner]
  rw [heq]
  exact hψ.2.submatrix ι

/-- Nonnegative scalar multiplication preserves `IsSpherePositiveDefinite`. -/
theorem IsSpherePositiveDefinite.const_mul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) : IsSpherePositiveDefinite d fun x ↦ c * ψ x := by
  refine (isSpherePositiveDefinite_iff_forall.{0} d _).mpr ⟨continuousOn_const.mul hψ.1, ?_⟩
  intro ι _ a x
  have hpos := ((isSpherePositiveDefinite_iff_forall.{0} d ψ).mp hψ).2 a x
  have h := mul_nonneg hc hpos
  simp only [Finset.mul_sum] at h
  exact h.trans_eq <| Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Addition preserves `IsSpherePositiveDefinite`. -/
theorem IsSpherePositiveDefinite.add {d : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsSpherePositiveDefinite d ψ₁) (hψ₂ : IsSpherePositiveDefinite d ψ₂) :
    IsSpherePositiveDefinite d fun x ↦ ψ₁ x + ψ₂ x := by
  refine ⟨hψ₁.1.add hψ₂.1, ?_⟩
  have heq : (fun x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ ψ₁ ⟪x.1, y.1⟫ +
      ψ₂ ⟪x.1, y.1⟫) =
      (fun x y ↦ ψ₁ ⟪x.1, y.1⟫) + (fun x y ↦ ψ₂ ⟪x.1, y.1⟫) := rfl
  rw [heq]
  exact hψ₁.2.add hψ₂.2

/-- Uniformly convergent series of `IsSpherePositiveDefinite` functions stays in
`IsSpherePositiveDefinite d`. -/
theorem IsSpherePositiveDefinite.tsum {d : ℕ} {ψ : ℕ → ℝ → ℝ}
    (hψ : ∀ n, IsSpherePositiveDefinite d (ψ n))
    (hsum : Summable fun n : ℕ ↦ ψ n 1) (hd : 1 ≤ d) :
    IsSpherePositiveDefinite d fun x ↦ ∑' n : ℕ, ψ n x := by
  have hunif : TendstoUniformlyOn (fun N x ↦ ∑ n ∈ Finset.range N, ψ n x)
      (fun x ↦ ∑' n : ℕ, ψ n x) atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum_nat hsum fun n x hx ↦ by
      rw [Real.norm_eq_abs]
      exact (hψ n).abs_le_eval_one hd hx
  have hcont : ContinuousOn (fun x ↦ ∑' n : ℕ, ψ n x) (Icc (-1 : ℝ) 1) :=
    hunif.continuousOn (Frequently.of_forall fun N ↦
      continuousOn_finsetSum (Finset.range N) fun n _ ↦ (hψ n).1)
  refine (isSpherePositiveDefinite_iff_forall.{0} d _).mpr ⟨hcont, fun c x ↦ ?_⟩
  have hfin (N : ℕ) :
      0 ≤ ∑ i, ∑ j, c i * c j * ∑ n ∈ Finset.range N, ψ n ⟪(x i).1, (x j).1⟫ := by
    have hsum_n : ∑ n ∈ Finset.range N, (∑ i, ∑ j, c i * c j * ψ n ⟪(x i).1, (x j).1⟫) ≥ 0 :=
      Finset.sum_nonneg fun n _ ↦ ((isSpherePositiveDefinite_iff_forall.{0} d _).mp (hψ n)).2 c x
    refine hsum_n.trans_eq ?_
    simp_rw [Finset.mul_sum, Finset.sum_comm (s := Finset.range N)]
  have hterm (i j : _) : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ψ n ⟪(x i).1, (x j).1⟫)
      atTop (𝓝 (∑' n : ℕ, ψ n ⟪(x i).1, (x j).1⟫)) := by
    have hs : Summable fun n : ℕ ↦ ψ n ⟪(x i).1, (x j).1⟫ :=
      Summable.of_norm_bounded hsum fun n ↦ by
        rw [Real.norm_eq_abs]
        exact (hψ n).abs_le_eval_one hd (inner_sphere_mem_Icc (x i) (x j))
    exact hs.hasSum.tendsto_sum_nat
  exact ge_of_tendsto (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
    tendsto_const_nhds.mul (hterm i j)) (Eventually.of_forall hfin)

/-- Every normalized spherical Gegenbauer polynomial `P_n^{(d + 1)}` belongs to
`IsSpherePositiveDefinite d` for `1 ≤ d`. -/
theorem isSpherePositiveDefinite_sphericalGegenbauerPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsSpherePositiveDefinite d fun x ↦ (sphericalGegenbauerPoly ℝ (d + 1) n).eval x := by
  refine (isSpherePositiveDefinite_iff_forall.{0} d _).mpr
    ⟨(sphericalGegenbauerPoly ℝ (d + 1) n).continuous.continuousOn, fun c x ↦ ?_⟩
  have hD : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hpos := sum_sphericalGegenbauerPoly_nonneg (E := EuclideanSpace ℝ (Fin (d + 1))) hD n
    Finset.univ c (fun i ↦ (x i).1) (fun i _ ↦ norm_eq_of_mem_sphere (x i))
  simpa only [finrank_euclideanSpace_fin] using hpos

/-- Every Szegő renormalized Gegenbauer polynomial `C_n^{(d - 1) / 2}` belongs to
`IsSpherePositiveDefinite d` for `1 ≤ d`. -/
theorem isSpherePositiveDefinite_renormGegenbauerPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsSpherePositiveDefinite d fun x ↦ (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x := by
  have hc : 0 ≤ (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1 :=
    (eval_one_renormGegenbauerPoly_pos (by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith) n).le
  have heq : (fun x : ℝ ↦ (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x) =
      fun x ↦ (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1 *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval x := by
    ext x
    have hr := congrArg (eval x) (renormGegenbauerPoly_eq_C_mul_sphericalGegenbauerPoly hd n)
    simp only [eval_mul, eval_C] at hr
    exact hr
  rw [heq]
  exact (isSpherePositiveDefinite_sphericalGegenbauerPoly hd n).const_mul hc

/-- Summable nonnegative linear combinations of `P_n^{(d + 1)}` belong to
`IsSpherePositiveDefinite d` for `1 ≤ d`. -/
theorem isSpherePositiveDefinite_tsum_sphericalGegenbauerPoly {d : ℕ} (hd : 1 ≤ d)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hsum : Summable a) :
    IsSpherePositiveDefinite d fun x ↦
      ∑' n : ℕ, a n * (sphericalGegenbauerPoly ℝ (d + 1) n).eval x := by
  have hterm : ∀ n : ℕ, IsSpherePositiveDefinite d fun x ↦
      a n * (sphericalGegenbauerPoly ℝ (d + 1) n).eval x := fun n ↦
    (isSpherePositiveDefinite_sphericalGegenbauerPoly hd n).const_mul (ha n)
  have hsum1 : Summable fun n : ℕ ↦ a n * (sphericalGegenbauerPoly ℝ (d + 1) n).eval 1 := by
    simpa only [eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1), mul_one] using hsum
  exact IsSpherePositiveDefinite.tsum hterm hsum1 hd

/-- Summable nonnegative linear combinations of `renormGegenbauerPoly ((d - 1) / 2) n` belong to
`IsSpherePositiveDefinite d` for `1 ≤ d`. -/
theorem isSpherePositiveDefinite_tsum_renormGegenbauerPoly {d : ℕ} (hd : 1 ≤ d)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hsum : Summable fun n : ℕ ↦ b n * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1) :
    IsSpherePositiveDefinite d fun x ↦
      ∑' n : ℕ, b n * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x :=
  IsSpherePositiveDefinite.tsum
    (fun n ↦ (isSpherePositiveDefinite_renormGegenbauerPoly hd n).const_mul (hb n)) hsum hd

/-! ### Gegenbauer Fourier coefficients and nonnegativity -/

/-- The degree-`n` normalized Gegenbauer Fourier-projection coefficient of `ψ` on `S^d`:
`a_n(ψ) = dim H_n(ℝ^{d+1}) * ∫ u ∈ S^d, ψ(⟪u, e₀⟫) * P_n^{(d+1)}(⟪u, e₀⟫) dσ(u)`. -/
@[expose] def sphereGegenbauerCoeff (d : ℕ) (ψ : ℝ → ℝ) (n : ℕ) : ℝ :=
  (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ψ ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval
          ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

/-- The degree-`n` Szegő renormalized Gegenbauer coefficient of `ψ` on `S^d`:
`b_n(ψ) = (C_n^{(d-1)/2}(1))⁻¹ * sphereGegenbauerCoeff d ψ n`. -/
@[expose] def sphereRenormGegenbauerCoeff (d : ℕ) (ψ : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1)⁻¹ * sphereGegenbauerCoeff d ψ n

/-- Unfolding formula for `PaperLib.InnerProductSpace.sphereGegenbauerCoeff`. -/
theorem sphereGegenbauerCoeff_def (d : ℕ) (ψ : ℝ → ℝ) (n : ℕ) :
    sphereGegenbauerCoeff d ψ n =
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ψ ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
            (sphericalGegenbauerPoly ℝ (d + 1) n).eval
              ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) :=
  rfl

/-- Unfolding formula for `PaperLib.InnerProductSpace.sphereRenormGegenbauerCoeff`. -/
theorem sphereRenormGegenbauerCoeff_def (d : ℕ) (ψ : ℝ → ℝ) (n : ℕ) :
    sphereRenormGegenbauerCoeff d ψ n =
      ((renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1)⁻¹ * sphereGegenbauerCoeff d ψ n :=
  rfl

@[simp]
theorem sphereGegenbauerCoeff_zero_right (d n : ℕ) :
    sphereGegenbauerCoeff d (fun _ ↦ 0) n = 0 := by
  simp [sphereGegenbauerCoeff_def]

@[simp]
theorem sphereRenormGegenbauerCoeff_zero_right (d n : ℕ) :
    sphereRenormGegenbauerCoeff d (fun _ ↦ 0) n = 0 := by
  simp [sphereRenormGegenbauerCoeff_def]

/-- Scalar-multiplication linearity of `sphereGegenbauerCoeff`. -/
theorem sphereGegenbauerCoeff_const_mul (d : ℕ) (c : ℝ) (ψ : ℝ → ℝ) (n : ℕ) :
    sphereGegenbauerCoeff d (fun x ↦ c * ψ x) n = c * sphereGegenbauerCoeff d ψ n := by
  rw [sphereGegenbauerCoeff_def, sphereGegenbauerCoeff_def]
  have h : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      c * ψ ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval
          ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) =
      fun u ↦ c * (ψ ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval
          ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) := by
    ext u; ring
  rw [h, integral_const_mul]
  ring

/-- Scalar-multiplication linearity of `sphereRenormGegenbauerCoeff`. -/
theorem sphereRenormGegenbauerCoeff_const_mul (d : ℕ) (c : ℝ) (ψ : ℝ → ℝ) (n : ℕ) :
    sphereRenormGegenbauerCoeff d (fun x ↦ c * ψ x) n = c * sphereRenormGegenbauerCoeff d ψ n := by
  rw [sphereRenormGegenbauerCoeff_def, sphereGegenbauerCoeff_const_mul,
    sphereRenormGegenbauerCoeff_def]
  ring

private lemma integrable_mul_sphericalGegenbauerPoly {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc (-1 : ℝ) 1)) (n : ℕ) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      ψ ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval
          ⟪u.1, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ ψ ⟪u.1, e₀.1⟫ :=
    hψ.comp_continuous (by fun_prop) fun u ↦ inner_sphere_mem_Icc u e₀
  have h2 : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫ := by fun_prop
  exact (h1.mul h2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Additivity of `sphereGegenbauerCoeff` on functions continuous on `[-1, 1]`. -/
theorem sphereGegenbauerCoeff_add {d : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : ContinuousOn ψ₁ (Icc (-1 : ℝ) 1)) (h₂ : ContinuousOn ψ₂ (Icc (-1 : ℝ) 1)) (n : ℕ) :
    sphereGegenbauerCoeff d (fun x ↦ ψ₁ x + ψ₂ x) n =
      sphereGegenbauerCoeff d ψ₁ n + sphereGegenbauerCoeff d ψ₂ n := by
  rw [sphereGegenbauerCoeff_def, sphereGegenbauerCoeff_def, sphereGegenbauerCoeff_def]
  simp_rw [add_mul]
  rw [integral_add (integrable_mul_sphericalGegenbauerPoly h₁ n)
    (integrable_mul_sphericalGegenbauerPoly h₂ n), mul_add]

/-- Additivity of `sphereRenormGegenbauerCoeff` on functions continuous on `[-1, 1]`. -/
theorem sphereRenormGegenbauerCoeff_add {d : ℕ} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : ContinuousOn ψ₁ (Icc (-1 : ℝ) 1)) (h₂ : ContinuousOn ψ₂ (Icc (-1 : ℝ) 1)) (n : ℕ) :
    sphereRenormGegenbauerCoeff d (fun x ↦ ψ₁ x + ψ₂ x) n =
      sphereRenormGegenbauerCoeff d ψ₁ n + sphereRenormGegenbauerCoeff d ψ₂ n := by
  rw [sphereRenormGegenbauerCoeff_def, sphereGegenbauerCoeff_add h₁ h₂ n,
    sphereRenormGegenbauerCoeff_def, sphereRenormGegenbauerCoeff_def]
  ring

/-- Kronecker delta property of `sphereGegenbauerCoeff` on `P_m^{(d+1)}`. -/
theorem sphereGegenbauerCoeff_sphericalGegenbauerPoly {d : ℕ} (hd : 1 ≤ d) (m n : ℕ) :
    sphereGegenbauerCoeff d (fun x ↦ (sphericalGegenbauerPoly ℝ (d + 1) m).eval x) n =
      if m = n then 1 else 0 := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  rw [sphereGegenbauerCoeff_def]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hdim : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_pos hd m).ne'
    have hsq := integral_sphericalGegenbauerPoly_inner_sq hd m e₀
    dsimp only [e₀] at hsq
    simp_rw [sq] at hsq
    rw [hsq, mul_inv_cancel₀ hdim]
  · simp only [hmn, ↓reduceIte]
    have horth := integral_sphericalGegenbauerPoly_inner_mul_eq_zero hd hmn e₀
    dsimp only [e₀] at horth
    rw [horth, mul_zero]

/-- Kronecker delta property of `sphereRenormGegenbauerCoeff` on `renormGegenbauerPoly`. -/
theorem sphereRenormGegenbauerCoeff_renormGegenbauerPoly {d : ℕ} (hd : 1 ≤ d) (m n : ℕ) :
    sphereRenormGegenbauerCoeff d
        (fun x ↦ (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval x) n =
      if m = n then 1 else 0 := by
  have heq : (fun x : ℝ ↦ (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval x) =
      fun x ↦ (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval 1 *
        (sphericalGegenbauerPoly ℝ (d + 1) m).eval x := by
    ext x
    have hr := congrArg (eval x) (renormGegenbauerPoly_eq_C_mul_sphericalGegenbauerPoly hd m)
    simp only [eval_mul, eval_C] at hr
    exact hr
  rw [sphereRenormGegenbauerCoeff_def, heq, sphereGegenbauerCoeff_const_mul,
    sphereGegenbauerCoeff_sphericalGegenbauerPoly hd m n]
  by_cases hmn : m = n
  · subst hmn
    have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    simp only [↓reduceIte, mul_one]
    exact inv_mul_cancel₀ (eval_one_renormGegenbauerPoly_pos hlam m).ne'
  · simp [hmn]

/-- Termwise evaluation of `sphereGegenbauerCoeff` on convergent `P_m^{(d+1)}` expansions. -/
theorem sphereGegenbauerCoeff_tsum {d : ℕ} (hd : 1 ≤ d) {a : ℕ → ℝ} {g : ℝ → ℝ}
    (hsum : Summable fun m : ℕ ↦ |a m|)
    (hg : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasSum (fun m : ℕ ↦ a m * (sphericalGegenbauerPoly ℝ (d + 1) m).eval x) (g x))
    (n : ℕ) :
    sphereGegenbauerCoeff d g n = a n := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let σ := uniformSphereMeasure E
  let e₀ : S := ⟨EuclideanSpace.single 0 1, by dsimp [S, E]; simp⟩
  let F : ℕ → S → ℝ := fun m u ↦
    a m * (sphericalGegenbauerPoly ℝ (d + 1) m).eval ⟪u.1, e₀.1⟫ *
      (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫
  have hF_int (m : ℕ) : Integrable (F m) σ := by
    have hcont : Continuous (F m) := by fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_norm : Summable fun m : ℕ ↦ ∫ u : S, ‖F m u‖ ∂σ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hsum
    have hpt (u : S) : ‖F m u‖ ≤ |a m| := by
      have hmem := inner_sphere_mem_Icc u e₀
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |a m| * |(sphericalGegenbauerPoly ℝ (d + 1) m).eval ⟪u.1, e₀.1⟫| *
            |(sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫|
          ≤ |a m| * 1 * 1 := by
            gcongr
            · exact abs_sphericalGegenbauerPoly_eval_le hd m hmem
            · exact abs_sphericalGegenbauerPoly_eval_le hd n hmem
        _ = |a m| := by ring
    calc ∫ u : S, ‖F m u‖ ∂σ
        ≤ ∫ _ : S, |a m| ∂σ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ hpt)
      _ = |a m| := by rw [integral_const, probReal_univ, one_smul]
  have heq : (fun u : S ↦ g ⟪u.1, e₀.1⟫ *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫) =
      fun u : S ↦ ∑' m : ℕ, F m u := by
    ext u
    have hu := (hg ⟪u.1, e₀.1⟫ (inner_sphere_mem_Icc u e₀)).mul_right
      ((sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫)
    exact hu.tsum_eq.symm
  have hsum_int : Summable fun m : ℕ ↦ ∫ u : S, F m u ∂σ :=
    Summable.of_norm_bounded hsum_norm fun m ↦ norm_integral_le_integral_norm (F m)
  rw [sphereGegenbauerCoeff_def]
  change (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
      ∫ u : S, g ⟪u.1, e₀.1⟫ * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫ ∂σ = a n
  rw [heq, ← integral_tsum_of_summable_integral_norm hF_int hsum_norm, ← hsum_int.tsum_mul_left]
  have hterm (m : ℕ) :
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
        ∫ u : S, F m u ∂σ = if m = n then a n else 0 := by
    have hmul : (fun u : S ↦ F m u) = fun u : S ↦ a m *
        ((sphericalGegenbauerPoly ℝ (d + 1) m).eval ⟪u.1, e₀.1⟫ *
          (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, e₀.1⟫) := by
      ext u; dsimp [F]; ring
    rw [hmul, integral_const_mul]
    have hsc := sphereGegenbauerCoeff_sphericalGegenbauerPoly hd m n
    rw [sphereGegenbauerCoeff_def] at hsc
    dsimp only [S, σ, e₀]
    rw [mul_left_comm, hsc]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm]
  exact tsum_ite_eq n (fun _ ↦ a n)

/-- Termwise evaluation of `sphereRenormGegenbauerCoeff` on convergent `C_m^{(d-1)/2}` expansions.
-/
theorem sphereRenormGegenbauerCoeff_tsum {d : ℕ} (hd : 1 ≤ d) {b : ℕ → ℝ} {g : ℝ → ℝ}
    (hsum : Summable fun m : ℕ ↦ |b m| * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval 1)
    (hg : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasSum (fun m : ℕ ↦ b m * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval x) (g x))
    (n : ℕ) :
    sphereRenormGegenbauerCoeff d g n = b n := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by linarith
  let c : ℕ → ℝ := fun m ↦ b m * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval 1
  have hsum_c : Summable fun m : ℕ ↦ |c m| := by
    refine hsum.congr fun m ↦ ?_
    rw [abs_mul, abs_of_pos (eval_one_renormGegenbauerPoly_pos hlam m)]
  have hg_c : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasSum (fun m : ℕ ↦ c m * (sphericalGegenbauerPoly ℝ (d + 1) m).eval x) (g x) := by
    intro x hx
    refine (hg x hx).congr_fun fun m ↦ ?_
    dsimp [c]
    have hr := congrArg (eval x) (renormGegenbauerPoly_eq_C_mul_sphericalGegenbauerPoly hd m)
    simp only [eval_mul, eval_C] at hr
    rw [hr]
    ring
  rw [sphereRenormGegenbauerCoeff_def, sphereGegenbauerCoeff_tsum hd hsum_c hg_c n]
  dsimp [c]
  have hpos := (eval_one_renormGegenbauerPoly_pos hlam n).ne'
  field_simp [hpos]

private lemma exists_funkHecke_eigenvalue {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    ∃ lam : ℝ, ∀ (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
        (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) n),
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g ⟪ξ.1, η.1⟫ * Y.1 η
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
        lam * Y.1 ξ := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨(Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        g (Real.cos θ) * (Chebyshev.T ℝ n).eval (Real.cos θ), fun ξ Y ↦ ?_⟩
    exact MvPolynomial.integral_uniformSphereMeasure_funkHecke_fin_two ξ hg Y
  · let ev : ℝ := MvPolynomial.sphereSurfaceArea d * ∫ θ in (0 : ℝ)..Real.pi,
        g (Real.cos θ) * (MvPolynomial.sphericalLegendrePoly (d + 1) n).eval (Real.cos θ) *
          (Real.sin θ) ^ (d + 1 - 2)
    refine ⟨(MvPolynomial.sphereSurfaceArea (d + 1))⁻¹ * ev, fun ξ Y ↦ ?_⟩
    have hfh := MvPolynomial.integral_toSphere_funkHecke (by omega : 3 ≤ d + 1) ξ hg Y
    rw [MvPolynomial.toSphere_eq_smul_uniformSphereMeasure (by omega : 1 ≤ d + 1),
      integral_smul_measure,
      ENNReal.toReal_ofReal (MvPolynomial.sphereSurfaceArea_pos (by omega : 1 ≤ d + 1)).le,
      smul_eq_mul] at hfh
    have hvol := (MvPolynomial.sphereSurfaceArea_pos (by omega : 1 ≤ d + 1)).ne'
    have hsub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
    rw [hsub] at hfh
    change _ = ((MvPolynomial.sphereSurfaceArea (d + 1))⁻¹ * ev) * Y.1 ξ
    calc ∫ η, g ⟪ξ.1, η.1⟫ * Y.1 η ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
        = (MvPolynomial.sphereSurfaceArea (d + 1))⁻¹ *
            (MvPolynomial.sphereSurfaceArea (d + 1) *
              ∫ η, g ⟪ξ.1, η.1⟫ * Y.1 η
                ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
            field_simp [hvol]
      _ = (MvPolynomial.sphereSurfaceArea (d + 1))⁻¹ * (ev * Y.1 ξ) :=
            congrArg ((MvPolynomial.sphereSurfaceArea (d + 1))⁻¹ * ·) hfh
      _ = (MvPolynomial.sphereSurfaceArea (d + 1))⁻¹ * ev * Y.1 ξ := by ring

private lemma integral_sphericalGegenbauerPoly_mul_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          g ⟪e₀.1, u.1⟫ * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, x₀.1⟫
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      sphereGegenbauerCoeff d g n *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪e₀.1, x₀.1⟫ := by
  intro e₀
  obtain ⟨lam, hlam⟩ := exists_funkHecke_eigenvalue hd n hg
  have hd2 : 2 ≤ d + 1 := by omega
  let m : ℝ := (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)
  have hY (z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
      m * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪z.1, x₀.1⟫ =
        (MvPolynomial.zonalHarmonic n x₀ : C(_, ℝ)) z :=
    (zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hd2 n x₀ z).symm
  have hL := hlam e₀ (MvPolynomial.zonalHarmonic n x₀)
  simp_rw [← hY] at hL
  have h_ex : (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      g ⟪e₀.1, η.1⟫ * (m * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪η.1, x₀.1⟫)) =
      fun η ↦ m * (g ⟪e₀.1, η.1⟫ * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪η.1, x₀.1⟫) := by
    ext η; ring
  rw [h_ex, integral_const_mul] at hL
  have hlam_m : lam * m = sphereGegenbauerCoeff d g n := by
    have he := hlam e₀ (MvPolynomial.zonalHarmonic n e₀)
    have he_val (η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
        (MvPolynomial.zonalHarmonic n e₀ : C(_, ℝ)) η =
          m * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪η.1, e₀.1⟫ :=
      zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hd2 n e₀ η
    simp_rw [he_val] at he
    have he₀ : ⟪e₀.1, e₀.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]
    rw [he₀, eval_one_sphericalGegenbauerPoly ℝ hd2 n, mul_one] at he
    have hex : (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        g ⟪e₀.1, η.1⟫ * (m * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪η.1, e₀.1⟫)) =
        fun η ↦ m * (g ⟪η.1, e₀.1⟫ * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪η.1, e₀.1⟫) := by
      ext η; rw [real_inner_comm e₀.1 η.1]; ring
    rw [hex, integral_const_mul] at he
    exact (eq_comm.mp he).trans (by rfl)
  rw [hL, ← hlam_m]
  ring

/-- Nonnegativity of `sphereGegenbauerCoeff d ψ n` for every `IsSpherePositiveDefinite d ψ`
(`1 ≤ d`). -/
theorem sphereGegenbauerCoeff_nonneg {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) (n : ℕ) :
    0 ≤ sphereGegenbauerCoeff d ψ n := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let σ := uniformSphereMeasure E
  let e₀ : S := ⟨EuclideanSpace.single 0 1, by dsimp [S, E]; simp⟩
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) n :=
    MvPolynomial.zonalHarmonic n e₀
  have hKc : Continuous (Function.uncurry fun x y : S ↦ ψ ⟪x.1, y.1⟫) :=
    hψ.1.comp_continuous (by fun_prop) fun p ↦ inner_sphere_mem_Icc p.1 p.2
  let Φ := hψ.2.kolmogorovFeature
  have hΦ : Continuous Φ := hψ.2.continuous_kolmogorovFeature hKc
  have hf_int : Integrable (fun u : S ↦ (Y : C(S, ℝ)) u • Φ u) σ :=
    (Y.1.continuous.smul hΦ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let v := ∫ u : S, (Y : C(S, ℝ)) u • Φ u ∂σ
  have hv_nn : 0 ≤ ⟪v, v⟫ := real_inner_self_nonneg
  have hL : ⟪v, v⟫ = ∫ x : S, ⟪(Y : C(S, ℝ)) x • Φ x, v⟫ ∂σ := by
    dsimp only [v]
    rw [real_inner_comm]
    have hc := (innerSL ℝ (∫ u : S, (Y : C(S, ℝ)) u • Φ u ∂σ)).integral_comp_comm hf_int
    simp only [innerSL_apply_apply] at hc
    rw [← hc]
    exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
  have hR (x : S) : ⟪(Y : C(S, ℝ)) x • Φ x, v⟫ =
      (Y : C(S, ℝ)) x * ∫ y : S, ψ ⟪x.1, y.1⟫ * (Y : C(S, ℝ)) y ∂σ := by
    dsimp only [v]
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    congr 1
    have hc := (innerSL ℝ (Φ x)).integral_comp_comm hf_int
    simp only [innerSL_apply_apply] at hc
    rw [← hc]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [inner_smul_right, hψ.2.inner_kolmogorovFeature, mul_comm]
  simp_rw [hR] at hL
  obtain ⟨lam, hlam⟩ := exists_funkHecke_eigenvalue hd n hψ.1
  have hquad :
      0 ≤ lam * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) := by
    have hfn : (fun x : S ↦ (Y : C(S, ℝ)) x *
        ∫ y : S, ψ ⟪x.1, y.1⟫ * (Y : C(S, ℝ)) y ∂σ) =
        fun x : S ↦ lam * ((Y : C(S, ℝ)) x * (Y : C(S, ℝ)) x) := by
      ext x
      rw [hlam x Y]
      ring
    rw [hL, hfn, integral_const_mul, MvPolynomial.integral_zonalHarmonic_mul n e₀ Y,
      show (Y : C(S, ℝ)) e₀ =
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) by
        dsimp [Y]; rw [MvPolynomial.zonalHarmonic_apply_self]] at hv_nn
    exact hv_nn
  have hmatch :
      lam * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) =
        sphereGegenbauerCoeff d ψ n := by
    have hd2 : 2 ≤ d + 1 := by omega
    have he := hlam e₀ Y
    have hY_val (η : S) : (Y : C(S, ℝ)) η =
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
          (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪η.1, e₀.1⟫ :=
      zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hd2 n e₀ η
    simp_rw [hY_val] at he
    have he₀ : ⟪e₀.1, e₀.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]
    rw [he₀, eval_one_sphericalGegenbauerPoly ℝ hd2 n, mul_one] at he
    have hex : (fun η : S ↦ ψ ⟪e₀.1, η.1⟫ *
        ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
          (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪η.1, e₀.1⟫)) =
        fun η : S ↦ (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
          (ψ ⟪η.1, e₀.1⟫ * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪η.1, e₀.1⟫) := by
      ext η; rw [real_inner_comm e₀.1 η.1]; ring
    rw [hex, integral_const_mul] at he
    exact he.symm
  rwa [← hmatch]

/-- Nonnegativity of `sphereRenormGegenbauerCoeff d ψ n` for `IsSpherePositiveDefinite d ψ`
(`1 ≤ d`). -/
theorem sphereRenormGegenbauerCoeff_nonneg {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) (n : ℕ) :
    0 ≤ sphereRenormGegenbauerCoeff d ψ n := by
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact mul_nonneg (inv_nonneg.mpr (eval_one_renormGegenbauerPoly_pos hlam n).le)
    (sphereGegenbauerCoeff_nonneg hd hψ n)

/-! ### Spherical Poisson kernel approximate identity and Schoenberg's theorem (1942) -/

/-- **Spherical Poisson kernel approximate identity** on `S^d` (`1 ≤ d`): for any `g` continuous
on `[-1, 1]` and `x₀ ∈ S^d`,
`∫ u ∈ S^d, g ⟪e₀, u⟫ * P_r(⟪u, x₀⟫) dσ(u) → g ⟪e₀, x₀⟫` as `r → 1⁻`. -/
theorem tendsto_integral_poissonKernel_sphere {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    Tendsto (fun r : ℝ ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        g ⟪e₀.1, u.1⟫ *
          ((1 - r ^ 2) / (1 - 2 * ⟪u.1, x₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      (𝓝[<] 1) (𝓝 (g ⟪e₀.1, x₀.1⟫)) := by
  intro e₀
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let σ := uniformSphereMeasure E
  let P_ker : ℝ → S → ℝ := fun r u ↦
    (1 - r ^ 2) / (1 - 2 * ⟪u.1, x₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2)
  let f : S → ℝ := fun u ↦ g ⟪e₀.1, u.1⟫
  have hf_cont : Continuous f :=
    hg.comp_continuous (by fun_prop) fun u ↦ inner_sphere_mem_Icc e₀ u
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hf_bd (u : S) : |f u| ≤ M := by
    simpa only [Real.norm_eq_abs] using (hM₀ u (mem_univ u)).trans (le_max_left _ _)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη_cont⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x₀))
    (ε / 2) (half_pos hε)
  set δ : ℝ := η ^ 2 / 2
  have hδ_pos : 0 < δ := by positivity
  let C_den : ℝ := δ ^ (((d : ℝ) + 1) / 2)
  have hC_pos : 0 < C_den := Real.rpow_pos_of_pos hδ_pos _
  let gap : ℝ := min (1 / 2) ((ε / 2) * C_den / (4 * M + 2))
  have hgap_pos : 0 < gap := lt_min (by norm_num) (by positivity)
  refine ⟨gap, hgap_pos, fun r hr1 hr_dist ↦ ?_⟩
  have hr_lt1 : r < 1 := mem_Iio.mp hr1
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt1), neg_sub] at hr_dist
  have hr_ge_half : 1 / 2 ≤ r := by
    have : gap ≤ 1 / 2 := min_le_left _ _
    linarith
  have hr0 : 0 ≤ r := by linarith
  have hP_pos (u : S) : 0 < P_ker r u :=
    poissonKernel_sphere_pos d (inner_sphere_mem_Icc u x₀) hr0 hr_lt1
  have hP_int : ∫ u : S, P_ker r u ∂σ = 1 :=
    integral_poissonKernel_sphere hd hr0 hr_lt1 x₀
  have hP_cont : Continuous (P_ker r) := by
    refine Continuous.div continuous_const (Continuous.rpow_const (by fun_prop) fun u ↦ ?_)
      fun u ↦ ?_
    · refine Or.inl (ne_of_gt ?_)
      have hxu := (inner_sphere_mem_Icc u x₀).2
      nlinarith [sq_nonneg (1 - r)]
    · have hxu := (inner_sphere_mem_Icc u x₀).2
      have hq : 0 < 1 - 2 * ⟪u.1, x₀.1⟫ * r + r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
      exact (Real.rpow_pos_of_pos hq _).ne'
  have h_diff_eq : (∫ u : S, f u * P_ker r u ∂σ) - f x₀ =
      ∫ u : S, (f u - f x₀) * P_ker r u ∂σ := by
    have hi1 : Integrable (fun u : S ↦ f u * P_ker r u) σ :=
      (hf_cont.mul hP_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u : S ↦ f x₀ * P_ker r u) σ :=
      (continuous_const.mul hP_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hconst : f x₀ = ∫ u : S, f x₀ * P_ker r u ∂σ := by
      rw [integral_const_mul, hP_int, mul_one]
    conv_lhs => rhs; rw [hconst]
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    ring
  let A : Set S := {u : S | 1 - δ < ⟪u.1, x₀.1⟫}
  have hA_near (u : S) (hu : u ∈ A) : |f u - f x₀| ≤ ε / 2 := by
    have hdist_sq : dist u x₀ ^ 2 < η ^ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere u,
        norm_eq_of_mem_sphere x₀]
      have hu' : 1 - η ^ 2 / 2 < ⟪u.1, x₀.1⟫ := hu
      linarith
    have hdist : dist u x₀ < η := by
      have : dist u x₀ ^ 2 < η ^ 2 := hdist_sq
      exact lt_of_pow_lt_pow_left₀ 2 hη_pos.le this
    rw [← Real.dist_eq]
    exact (hη_cont hdist).le
  have hA_far (u : S) (hu : u ∉ A) : P_ker r u ≤ (1 - r ^ 2) / C_den := by
    have hle : ⟪u.1, x₀.1⟫ ≤ 1 - δ := by
      change ¬ (1 - δ < ⟪u.1, x₀.1⟫) at hu
      linarith
    have hden_ge : δ ≤ 1 - 2 * ⟪u.1, x₀.1⟫ * r + r ^ 2 := by
      nlinarith [sq_nonneg (1 - r)]
    have hrpow : C_den ≤ (1 - 2 * ⟪u.1, x₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow hδ_pos.le hden_ge (by positivity)
    exact div_le_div_of_nonneg_left (by nlinarith) hC_pos hrpow
  let bound : S → ℝ := fun u ↦
    (ε / 2) * P_ker r u + (2 * M + 1) * ((1 - r ^ 2) / C_den)
  have hpt (u : S) : |(f u - f x₀) * P_ker r u| ≤ bound u := by
    rw [abs_mul, abs_of_pos (hP_pos u)]
    by_cases hu : u ∈ A
    · have h1 := mul_le_mul_of_nonneg_right (hA_near u hu) (hP_pos u).le
      have h2 : 0 ≤ (2 * M + 1) * ((1 - r ^ 2) / C_den) :=
        mul_nonneg (by positivity) (div_nonneg (by nlinarith) hC_pos.le)
      dsimp [bound]
      linarith
    · have hdiff_le : |f u - f x₀| ≤ 2 * M + 1 := by
        calc |f u - f x₀| ≤ |f u| + |f x₀| := abs_sub _ _
          _ ≤ M + M := add_le_add (hf_bd u) (hf_bd x₀)
          _ ≤ 2 * M + 1 := by linarith
      have h1 : |f u - f x₀| * P_ker r u ≤ (2 * M + 1) * ((1 - r ^ 2) / C_den) :=
        mul_le_mul hdiff_le (hA_far u hu) (hP_pos u).le (by positivity)
      have h2 : 0 ≤ (ε / 2) * P_ker r u := mul_nonneg (by positivity) (hP_pos u).le
      dsimp [bound]
      linarith
  have hi_bound : Integrable bound σ :=
    ((continuous_const.mul hP_cont).add continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_bound : ∫ u : S, bound u ∂σ =
      (ε / 2) + (2 * M + 1) * ((1 - r ^ 2) / C_den) := by
    have hi_P : Integrable (fun u : S ↦ (ε / 2) * P_ker r u) σ :=
      (continuous_const.mul hP_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp [bound]
    rw [integral_add hi_P (integrable_const _), integral_const_mul, hP_int, mul_one,
      integral_const, probReal_univ, one_smul]
  have h1r2 : (2 * M + 1) * ((1 - r ^ 2) / C_den) < ε / 2 := by
    have hle_gap : 1 - r < (ε / 2) * C_den / (4 * M + 2) :=
      hr_dist.trans_le (min_le_right _ _)
    have h1r2_bd : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
    calc (2 * M + 1) * ((1 - r ^ 2) / C_den)
        ≤ (2 * M + 1) * ((2 * (1 - r)) / C_den) := by gcongr
      _ = ((4 * M + 2) / C_den) * (1 - r) := by ring
      _ < ((4 * M + 2) / C_den) * ((ε / 2) * C_den / (4 * M + 2)) :=
          mul_lt_mul_of_pos_left hle_gap (by positivity)
      _ = ε / 2 := by field_simp [hC_pos.ne', (by positivity : (4 * M + 2 : ℝ) ≠ 0)]
  rw [Real.dist_eq, h_diff_eq]
  calc |∫ u : S, (f u - f x₀) * P_ker r u ∂σ|
      ≤ ∫ u : S, |(f u - f x₀) * P_ker r u| ∂σ := by
          simpa only [← Real.norm_eq_abs] using norm_integral_le_integral_norm _
    _ ≤ ∫ u : S, bound u ∂σ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hi_bound (ae_of_all _ hpt)
    _ < ε := by linarith

private lemma hasSum_integral_poissonKernel_sphere {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    HasSum (fun n : ℕ ↦ r ^ n * sphereGegenbauerCoeff d g n *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪e₀.1, x₀.1⟫)
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        g ⟪e₀.1, u.1⟫ *
          ((1 - r ^ 2) / (1 - 2 * ⟪u.1, x₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  intro e₀
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let σ := uniformSphereMeasure E
  let F : ℕ → S → ℝ := fun n u ↦
    g ⟪e₀.1, u.1⟫ *
      (r ^ n * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, x₀.1⟫)
  have hf_cont : Continuous fun u : S ↦ g ⟪e₀.1, u.1⟫ :=
    hg.comp_continuous (by fun_prop) fun u ↦ inner_sphere_mem_Icc e₀ u
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hf_bd (u : S) : |g ⟪e₀.1, u.1⟫| ≤ M := by
    simpa only [Real.norm_eq_abs] using (hM₀ u (mem_univ u)).trans (le_max_left _ _)
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hsum1 : Summable fun n : ℕ ↦
      r ^ n * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) := by
    simpa only [eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1), mul_one] using
      (hasSum_poissonKernel_sphere hd h1 hr0 hr1).summable
  have hF_int (n : ℕ) : Integrable (F n) σ :=
    (hf_cont.mul (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_norm : Summable fun n : ℕ ↦ ∫ u : S, ‖F n u‖ ∂σ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hsum1.mul_left M)
    have hpt (u : S) : ‖F n u‖ ≤
        M *
          (r ^ n * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)) := by
      have hdim_nn :
          (0 : ℝ) ≤ (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) :=
        Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 _),
        abs_of_nonneg hdim_nn]
      refine mul_le_mul (hf_bd u) ?_ (by positivity) hM_nn
      exact mul_le_of_le_one_right (by positivity)
        (abs_sphericalGegenbauerPoly_eval_le hd n (inner_sphere_mem_Icc u x₀))
    calc ∫ u : S, ‖F n u‖ ∂σ
        ≤ ∫ _ : S, M *
            (r ^ n *
              (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)) ∂σ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ hpt)
      _ = M *
            (r ^ n *
              (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)) := by
          rw [integral_const, probReal_univ, one_smul]
  have htsum_eq : (fun u : S ↦ g ⟪e₀.1, u.1⟫ *
        ((1 - r ^ 2) / (1 - 2 * ⟪u.1, x₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2))) =
      fun u : S ↦ ∑' n : ℕ, F n u := by
    ext u
    exact ((hasSum_poissonKernel_sphere hd (inner_sphere_mem_Icc u x₀) hr0 hr1).mul_left
      (g ⟪e₀.1, u.1⟫)).tsum_eq.symm
  have hhas := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  rw [← htsum_eq] at hhas
  refine hhas.congr_fun fun n ↦ ?_
  have hmul : (fun u : S ↦ F n u) = fun u : S ↦ r ^ n *
      ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
        (g ⟪e₀.1, u.1⟫ * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪u.1, x₀.1⟫)) := by
    ext u; dsimp [F]; ring
  rw [hmul, integral_const_mul, integral_const_mul, integral_sphericalGegenbauerPoly_mul_eq hd n hg]
  ring

/-- **Gegenbauer expansion from nonnegative coefficients**: if `g` is continuous on `[-1, 1]` and
all its Gegenbauer Fourier-projection coefficients `sphereGegenbauerCoeff d g n` are nonnegative,
then the series `∑' n, sphereGegenbauerCoeff d g n * P_n^{(d+1)}(x)` converges unconditionally
(summably at `x = 1`) to `g x` for every `x ∈ [-1, 1]`. -/
theorem hasSum_sphereGegenbauerCoeff_of_nonneg {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (hnn : ∀ n, 0 ≤ sphereGegenbauerCoeff d g n) :
    Summable (sphereGegenbauerCoeff d g) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1,
        HasSum (fun n : ℕ ↦ sphereGegenbauerCoeff d g n *
          (sphericalGegenbauerPoly ℝ (d + 1) n).eval x) (g x) := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hsum : Summable (sphereGegenbauerCoeff d g) := by
    refine summable_of_sum_range_le (c := g 1) hnn fun N ↦ ?_
    have hfin_lim : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N,
        r ^ n * sphereGegenbauerCoeff d g n) (𝓝[<] 1)
        (𝓝 (∑ n ∈ Finset.range N, sphereGegenbauerCoeff d g n)) := by
      have hc : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N,
          r ^ n * sphereGegenbauerCoeff d g n := by fun_prop
      simpa only [one_pow, one_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hI_lim := tendsto_integral_poissonKernel_sphere hd hg e₀
    dsimp only at hI_lim
    have he₀ : ⟪e₀.1, e₀.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]
    dsimp only [e₀] at he₀
    rw [he₀] at hI_lim
    have hle : (fun r : ℝ ↦ ∑ n ∈ Finset.range N, r ^ n * sphereGegenbauerCoeff d g n) ≤ᶠ[𝓝[<] 1]
        fun r : ℝ ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          g ⟪e₀.1, u.1⟫ *
            ((1 - r ^ 2) / (1 - 2 * ⟪u.1, e₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one)] with r hr
      have hr0 : 0 ≤ r := hr.1
      have hr1 : r < 1 := hr.2
      have hhas : HasSum (fun n : ℕ ↦ r ^ n * sphereGegenbauerCoeff d g n)
          (∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            g ⟪e₀.1, u.1⟫ *
              ((1 - r ^ 2) / (1 - 2 * ⟪u.1, e₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2))
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
        refine (hasSum_integral_poissonKernel_sphere hd hg hr0 hr1 e₀).congr_fun fun n ↦ ?_
        dsimp only
        have hself : ⟪(⟨EuclideanSpace.single 0 1, by simp⟩ :
            sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).1, e₀.1⟫ = 1 := he₀
        rw [hself, eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1), mul_one]
      exact hhas.summable.sum_le_tsum (Finset.range N)
        (fun n _ ↦ mul_nonneg (pow_nonneg hr0 n) (hnn n)) |>.trans_eq hhas.tsum_eq
    exact le_of_tendsto_of_tendsto hfin_lim hI_lim hle
  refine ⟨hsum, fun x hx ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := exists_sphere_inner_eq hd hx
  have hx₀' : ⟪e₀.1, x₀.1⟫ = x := by rw [real_inner_comm]; exact hx₀
  dsimp only [e₀] at hx₀'
  have hI_lim := tendsto_integral_poissonKernel_sphere hd hg x₀
  dsimp only at hI_lim
  rw [hx₀'] at hI_lim
  have hev_I : (fun r : ℝ ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        g ⟪e₀.1, u.1⟫ *
          ((1 - r ^ 2) / (1 - 2 * ⟪u.1, x₀.1⟫ * r + r ^ 2) ^ (((d : ℝ) + 1) / 2))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ ∑' n : ℕ, r ^ n * sphereGegenbauerCoeff d g n *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval x := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hhas := hasSum_integral_poissonKernel_sphere hd hg hr.1 hr.2 x₀
    dsimp only at hhas
    rw [hx₀'] at hhas
    exact hhas.tsum_eq.symm
  have htsum_lim : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, r ^ n * sphereGegenbauerCoeff d g n *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval x) (𝓝[<] 1) (𝓝 (g x)) :=
    hI_lim.congr' hev_I
  have hdom_lim : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, r ^ n * sphereGegenbauerCoeff d g n *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval x) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, sphereGegenbauerCoeff d g n *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval x)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun n ↦ ?_) ?_
    · have hc : Continuous fun r : ℝ ↦ r ^ n * sphereGegenbauerCoeff d g n *
          (sphericalGegenbauerPoly ℝ (d + 1) n).eval x := by fun_prop
      simpa only [one_pow, one_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.1 n),
        abs_of_nonneg (hnn n)]
      calc r ^ n * sphereGegenbauerCoeff d g n *
            |(sphericalGegenbauerPoly ℝ (d + 1) n).eval x|
          ≤ 1 * sphereGegenbauerCoeff d g n * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ hr.1 hr.2.le) (hnn n))
              (abs_sphericalGegenbauerPoly_eval_le hd n hx) (abs_nonneg _)
              (mul_nonneg zero_le_one (hnn n))
        _ = sphereGegenbauerCoeff d g n := by ring
  have heq_val : g x = ∑' n : ℕ, sphereGegenbauerCoeff d g n *
      (sphericalGegenbauerPoly ℝ (d + 1) n).eval x :=
    tendsto_nhds_unique htsum_lim hdom_lim
  have hsum_x : Summable fun n : ℕ ↦ sphereGegenbauerCoeff d g n *
      (sphericalGegenbauerPoly ℝ (d + 1) n).eval x :=
    Summable.of_norm_bounded hsum fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn n)]
      exact mul_le_of_le_one_right (hnn n) (abs_sphericalGegenbauerPoly_eval_le hd n hx)
  exact heq_val ▸ hsum_x.hasSum

/-- Any continuous function on `[-1, 1]` whose Gegenbauer Fourier-projection coefficients are all
nonnegative belongs to `IsSpherePositiveDefinite d` (`1 ≤ d`). -/
theorem isSpherePositiveDefinite_of_continuousOn_of_coeff_nonneg {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hnn : ∀ n, 0 ≤ sphereGegenbauerCoeff d g n) :
    IsSpherePositiveDefinite d g := by
  obtain ⟨hsum, hrep⟩ := hasSum_sphereGegenbauerCoeff_of_nonneg hd hg hnn
  have hpd := isSpherePositiveDefinite_tsum_sphericalGegenbauerPoly hd hnn hsum
  refine ⟨hg, ?_⟩
  have heq : (fun x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ g ⟪x.1, y.1⟫) =
      fun x y ↦ ∑' n : ℕ, sphereGegenbauerCoeff d g n *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪x.1, y.1⟫ := by
    ext x y
    exact (hrep ⟪x.1, y.1⟫ (inner_sphere_mem_Icc x y)).tsum_eq.symm
  rw [heq]
  exact hpd.2

/-- **Schoenberg's theorem (1942) on `S^d`** (normalized `P_n^{(d+1)}` form): for `1 ≤ d`,
`IsSpherePositiveDefinite d ψ` holds if and only if there exists a unique nonnegative summable
sequence `a : ℕ → ℝ` representing `ψ x = ∑' n, a n * P_n^{(d+1)}(x)` on `[-1, 1]`. -/
theorem isSpherePositiveDefinite_iff_existsUnique_tsum {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ → ℝ) :
    IsSpherePositiveDefinite d ψ ↔
      ∃! a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Summable a ∧
        ∀ x ∈ Icc (-1 : ℝ) 1,
          ψ x = ∑' n : ℕ, a n * (sphericalGegenbauerPoly ℝ (d + 1) n).eval x := by
  constructor
  · intro hψ
    have hnn := sphereGegenbauerCoeff_nonneg hd hψ
    obtain ⟨hsum, hrep⟩ := hasSum_sphereGegenbauerCoeff_of_nonneg hd hψ.1 hnn
    refine ⟨sphereGegenbauerCoeff d ψ, ⟨hnn, hsum, fun x hx ↦ (hrep x hx).tsum_eq.symm⟩, ?_⟩
    rintro a' ⟨ha'0, ha'sum, ha'rep⟩
    ext n
    have hsum_abs : Summable fun m : ℕ ↦ |a' m| := by
      simpa only [abs_of_nonneg (ha'0 _)] using ha'sum
    have hhas : ∀ x ∈ Icc (-1 : ℝ) 1,
        HasSum (fun m : ℕ ↦ a' m * (sphericalGegenbauerPoly ℝ (d + 1) m).eval x) (ψ x) := by
      intro x hx
      have hs : Summable fun m : ℕ ↦ a' m * (sphericalGegenbauerPoly ℝ (d + 1) m).eval x :=
        Summable.of_norm_bounded ha'sum fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha'0 m)]
          exact mul_le_of_le_one_right (ha'0 m) (abs_sphericalGegenbauerPoly_eval_le hd m hx)
      exact (ha'rep x hx).symm ▸ hs.hasSum
    exact (sphereGegenbauerCoeff_tsum hd hsum_abs hhas n).symm
  · rintro ⟨a, ⟨ha0, hsum, hrep⟩, -⟩
    have hpd := isSpherePositiveDefinite_tsum_sphericalGegenbauerPoly hd ha0 hsum
    refine ⟨hpd.1.congr hrep, ?_⟩
    have heq : (fun x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ ψ ⟪x.1, y.1⟫) =
        fun x y ↦ ∑' n : ℕ, a n * (sphericalGegenbauerPoly ℝ (d + 1) n).eval ⟪x.1, y.1⟫ := by
      ext x y
      exact hrep ⟪x.1, y.1⟫ (inner_sphere_mem_Icc x y)
    rw [heq]
    exact hpd.2

/-- Summability of `sphereGegenbauerCoeff d ψ` when `IsSpherePositiveDefinite d ψ` and `1 ≤ d`. -/
theorem summable_sphereGegenbauerCoeff {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) : Summable (sphereGegenbauerCoeff d ψ) :=
  (hasSum_sphereGegenbauerCoeff_of_nonneg hd hψ.1 (sphereGegenbauerCoeff_nonneg hd hψ)).1

/-- Pointwise `HasSum` expansion via `sphereGegenbauerCoeff` on `[-1, 1]`. -/
theorem hasSum_sphereGegenbauerCoeff {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ sphereGegenbauerCoeff d ψ n *
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval x) (ψ x) :=
  (hasSum_sphereGegenbauerCoeff_of_nonneg hd hψ.1 (sphereGegenbauerCoeff_nonneg hd hψ)).2 x hx

/-- Pointwise `tsum` expansion via `sphereGegenbauerCoeff` on `[-1, 1]`. -/
theorem tsum_sphereGegenbauerCoeff_eq {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∑' n : ℕ, sphereGegenbauerCoeff d ψ n * (sphericalGegenbauerPoly ℝ (d + 1) n).eval x = ψ x :=
  (hasSum_sphereGegenbauerCoeff hd hψ hx).tsum_eq

/-- Summability of `b_n * C_n^{(d-1)/2}(1)` for `b_n = sphereRenormGegenbauerCoeff d ψ n`. -/
theorem summable_sphereRenormGegenbauerCoeff {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) :
    Summable fun n : ℕ ↦
      sphereRenormGegenbauerCoeff d ψ n * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1 := by
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine (summable_sphereGegenbauerCoeff hd hψ).congr fun n ↦ ?_
  rw [sphereRenormGegenbauerCoeff_def, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ (eval_one_renormGegenbauerPoly_pos hlam n).ne', one_mul]

/-- Pointwise `HasSum` expansion via `sphereRenormGegenbauerCoeff` on `[-1, 1]`. -/
theorem hasSum_sphereRenormGegenbauerCoeff {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ sphereRenormGegenbauerCoeff d ψ n *
        (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x) (ψ x) := by
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine (hasSum_sphereGegenbauerCoeff hd hψ hx).congr_fun fun n ↦ ?_
  have hr := congrArg (eval x) (renormGegenbauerPoly_eq_C_mul_sphericalGegenbauerPoly hd n)
  simp only [eval_mul, eval_C] at hr
  rw [sphereRenormGegenbauerCoeff_def, hr]
  have hpos := (eval_one_renormGegenbauerPoly_pos hlam n).ne'
  field_simp [hpos]

/-- Pointwise `tsum` expansion via `sphereRenormGegenbauerCoeff` on `[-1, 1]`. -/
theorem tsum_sphereRenormGegenbauerCoeff_eq {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∑' n : ℕ, sphereRenormGegenbauerCoeff d ψ n *
        (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x = ψ x :=
  (hasSum_sphereRenormGegenbauerCoeff hd hψ hx).tsum_eq

/-- **Schoenberg's theorem (1942) on `S^d`** (Szegő renormalized `C_n^{(d-1)/2}` form): for
`1 ≤ d`, `IsSpherePositiveDefinite d ψ` holds if and only if there exists a unique nonnegative
sequence `b : ℕ → ℝ` with `∑' n, b n * C_n^{(d-1)/2}(1) < ∞` such that
`ψ x = ∑' n, b n * C_n^{(d-1)/2}(x)` on `[-1, 1]`. -/
theorem isSpherePositiveDefinite_iff_existsUnique_tsum_renormGegenbauer {d : ℕ} (hd : 1 ≤ d)
    (ψ : ℝ → ℝ) :
    IsSpherePositiveDefinite d ψ ↔
      ∃! b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧
        Summable (fun n : ℕ ↦ b n * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval 1) ∧
        ∀ x ∈ Icc (-1 : ℝ) 1,
          ψ x = ∑' n : ℕ, b n * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval x := by
  constructor
  · intro hψ
    refine ⟨sphereRenormGegenbauerCoeff d ψ,
      ⟨sphereRenormGegenbauerCoeff_nonneg hd hψ, summable_sphereRenormGegenbauerCoeff hd hψ,
        fun x hx ↦ (tsum_sphereRenormGegenbauerCoeff_eq hd hψ hx).symm⟩, ?_⟩
    rintro b' ⟨hb'0, hb'sum, hb'rep⟩
    ext n
    have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hsum_abs : Summable fun m : ℕ ↦
        |b' m| * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval 1 := by
      simpa only [abs_of_nonneg (hb'0 _)] using hb'sum
    have hhas : ∀ x ∈ Icc (-1 : ℝ) 1,
        HasSum (fun m : ℕ ↦ b' m * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval x) (ψ x) := by
      intro x hx
      have hs : Summable fun m : ℕ ↦
          b' m * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval x :=
        Summable.of_norm_bounded hb'sum fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb'0 m)]
          exact mul_le_mul_of_nonneg_left (abs_renormGegenbauerPoly_eval_le hlam m hx) (hb'0 m)
      exact (hb'rep x hx).symm ▸ hs.hasSum
    exact (sphereRenormGegenbauerCoeff_tsum hd hsum_abs hhas n).symm
  · rintro ⟨b, ⟨hb0, hsum, hrep⟩, -⟩
    have hpd := isSpherePositiveDefinite_tsum_renormGegenbauerPoly hd hb0 hsum
    refine ⟨hpd.1.congr hrep, ?_⟩
    have heq : (fun x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ ψ ⟪x.1, y.1⟫) =
        fun x y ↦ ∑' n : ℕ, b n * (renormGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval ⟪x.1, y.1⟫ := by
      ext x y
      exact hrep ⟪x.1, y.1⟫ (inner_sphere_mem_Icc x y)
    rw [heq]
    exact hpd.2

end PaperLib.InnerProductSpace

end
