module

public import Mathlib.Analysis.Complex.Exponential
public import PaperLib.Geometry.IsotropicConvex.MeanNorm

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multidimensional Gaussian Poisson Summation and Symmetric Shift Bounds

This module develops the Gaussian harmonic-analysis foundations for the unconditional proof of the
Banaszczyk–Litvak–Pajor–Szarek (BLPS) lattice-width bound under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Multidimensional Gaussian Poisson summation** on $\mathbb{R}^n$ for any invertible linear map
   $T \colon \mathbb{R}^n \xrightarrow{\sim} \mathbb{R}^n$ and shifts $c, d \in \mathbb{R}^n$,
   proved by induction on $n$ via orthogonal Householder reduction to block upper-triangular form
   and one-dimensional Jacobi theta transformation (`Complex.tsum_exp_neg_quadratic`).
2. **Real upper and lower Poisson bounds** for lattice sums of the Gaussian densities $\gamma_1$
   and $\gamma_{\sqrt{2}}$, together with absolute summability of shifted lattice Gaussian series.
3. **Gaussian shift inequality for symmetric sets**: for every measurable origin-symmetric set
   $V \subseteq \mathbb{R}^n$ and every $u \in \mathbb{R}^n$,
   $\gamma_n(u + V) \ge \mathrm{e}^{-\|u\|^2/2}\,\gamma_n(V)$.

## Main declarations

- `PaperLib.ConvexBody.summable_exp_neg_mul_linearEquiv_sq`: summability of shifted lattice
  Gaussian sums $\sum_{z \in \mathbb{Z}^n} \mathrm{e}^{-a\|T z + c\|^2}$ for $a > 0$.
- `PaperLib.ConvexBody.tsum_exp_neg_pi_norm_sq_linearEquiv`: multidimensional Gaussian Poisson
  summation identity.
- `PaperLib.ConvexBody.tsum_gaussian_le_dual`: upper bound on $\sum_{z \in \mathbb{Z}^n}
  \gamma_1(T z + c)$ by $|\det T|^{-1} \sum_{m \in \mathbb{Z}^n}
  \mathrm{e}^{-2\pi^2 \|(T^{-1})^* m\|^2}$.
- `PaperLib.ConvexBody.tsum_gaussian_sqrt_two_ge_dual`: lower bound on $\sum_{z \in \mathbb{Z}^n}
  \gamma_{\sqrt{2}}(T z + b)$ by $|\det T|^{-1} (1 - \sum_{m \neq 0}
  \mathrm{e}^{-2\pi^2 \|(T^{-1})^* m\|^2})$.
- `PaperLib.ConvexBody.stdGaussian_add_symm_ge`: Gaussian shift lower bound
  $\gamma_n(u + V) \ge \mathrm{e}^{-\|u\|^2/2} \gamma_n(V)$ for origin-symmetric measurable sets.

## References

- W. Banaszczyk (1993), "New bounds in some transference theorems in the geometry of numbers",
  *Math. Ann.* **296**, no. 1, 625–635 (DOI: `10.1007/BF01445125`).
- W. Banaszczyk, A. E. Litvak, A. Pajor, and S. J. Szarek (1999), "The flatness theorem for
  nonsymmetric convex bodies via the local theory of Banach spaces", *Math. Oper. Res.* **24**,
  no. 3, 728–750 (DOI: `10.1287/moor.24.3.728`).
-/

public section

noncomputable section

open ConvexBody Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib.ConvexBody

/-! ### 1. Orthogonal Reduction and Lattice-Sum Summability -/

private abbrev intVec {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (z i : ℝ)

private lemma intVec_zero (n : ℕ) : intVec (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

private def finConsEquiv (n : ℕ) : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  left_inv p := by ext <;> simp [Fin.tail]
  right_inv z := by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]

private lemma abs_det_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) :
    |LinearMap.det U.toLinearEquiv.toLinearMap| = 1 := by
  have hcomp : (adjointLinearEquiv U.toLinearEquiv).toLinearMap.comp U.toLinearEquiv.toLinearMap =
      LinearMap.id := by
    ext x
    apply ext_inner_left ℝ
    intro y
    change ⟪y, LinearMap.adjoint U.toLinearEquiv.toLinearMap (U x)⟫ = ⟪y, x⟫
    rw [LinearMap.adjoint_inner_right]
    exact U.inner_map_map y x
  have hdet : LinearMap.det U.toLinearEquiv.toLinearMap ^ 2 = 1 := by
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, det_adjointLinearEquiv, LinearMap.det_id] at h1
    nlinarith
  have habs : |LinearMap.det U.toLinearEquiv.toLinearMap| ^ 2 = 1 := by
    rw [sq_abs, hdet]
  nlinarith [abs_nonneg (LinearMap.det U.toLinearEquiv.toLinearMap)]

private lemma exists_linearIsometryEquiv_map_eq_smul_single {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    ∃ U : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      U v = ‖v‖ • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin (n + 1)) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  by_cases hue : u = e₀
  · refine ⟨LinearIsometryEquiv.refl ℝ _, ?_⟩
    calc v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      _ = ‖v‖ • e₀ := by rw [hue]
  · let w : EuclideanSpace ℝ (Fin (n + 1)) := u - e₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hue
    have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let Rlin : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      { toFun := fun x ↦ x - ((2 * ⟪x, w⟫) / ‖w‖ ^ 2) • w
        map_add' := fun x y ↦ by
          rw [inner_add_left]
          have h : (2 * (⟪x, w⟫ + ⟪y, w⟫)) / ‖w‖ ^ 2 =
              (2 * ⟪x, w⟫) / ‖w‖ ^ 2 + (2 * ⟪y, w⟫) / ‖w‖ ^ 2 := by ring
          rw [h, add_smul]
          abel
        map_smul' := fun c x ↦ by
          rw [inner_smul_left, RingHom.id_apply, RCLike.conj_to_real]
          have h : (2 * (c * ⟪x, w⟫)) / ‖w‖ ^ 2 = c * ((2 * ⟪x, w⟫) / ‖w‖ ^ 2) := by ring
          rw [h, mul_smul, ← smul_sub] }
    have hR_inv : Function.Involutive Rlin := fun x ↦ by
      set t : ℝ := (2 * ⟪x, w⟫) / ‖w‖ ^ 2
      have ht : t * ‖w‖ ^ 2 = 2 * ⟪x, w⟫ := div_mul_cancel₀ _ hw_sq.ne'
      have hinner : ⟪x - t • w, w⟫ = -⟪x, w⟫ := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        linarith
      change (x - t • w) - ((2 * ⟪x - t • w, w⟫) / ‖w‖ ^ 2) • w = x
      rw [hinner]
      have hcoef : (2 * -⟪x, w⟫) / ‖w‖ ^ 2 = -t := by dsimp only [t]; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hR_norm : ∀ x, ‖Rlin x‖ = ‖x‖ := fun x ↦ by
      set t : ℝ := (2 * ⟪x, w⟫) / ‖w‖ ^ 2
      have ht : t * ‖w‖ ^ 2 = 2 * ⟪x, w⟫ := div_mul_cancel₀ _ hw_sq.ne'
      have hsq : ‖Rlin x‖ ^ 2 = ‖x‖ ^ 2 := by
        change ‖x - t • w‖ ^ 2 = ‖x‖ ^ 2
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        linear_combination t * ht
      nlinarith [norm_nonneg (Rlin x), norm_nonneg x]
    let U : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      { toLinearEquiv := LinearEquiv.ofInvolutive Rlin hR_inv
        norm_map' := hR_norm }
    refine ⟨U, ?_⟩
    have hRu : Rlin u = e₀ := by
      change u - ((2 * ⟪u, w⟫) / ‖w‖ ^ 2) • w = e₀
      have hww : ‖w‖ ^ 2 = 2 * ⟪u, w⟫ := by
        change ‖u - e₀‖ ^ 2 = 2 * ⟪u, u - e₀⟫
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hu_norm, he₀_norm]
        ring
      rw [← hww, div_self hw_sq.ne', one_smul]
      simp [w]
    calc U v = U (‖v‖ • u) := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      _ = ‖v‖ • Rlin u := by rw [map_smul]; rfl
      _ = ‖v‖ • e₀ := by rw [hRu]

private lemma summable_real_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ ↦ Real.exp (-a * (k : ℝ) ^ 2)) := by
  have hgeom : Summable (fun m : ℕ ↦ (Real.exp (-a)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  have hnat : Summable (fun m : ℕ ↦ Real.exp (-a * (m : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun m ↦ ?_) hgeom
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      rcases m with _ | m
      · norm_num
      · have h1 : (1 : ℝ) ≤ (m.succ : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

private lemma summable_real_exp_neg_mul_int_add_sq {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-a * ((k : ℝ) + s) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_)
    ((summable_real_exp_neg_mul_int_sq (half_pos ha)).mul_left (Real.exp (a * s ^ 2)))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg ((k : ℝ) + 2 * s)]

private lemma summable_real_exp_neg_mul_intVec_sq :
    ∀ {n : ℕ} {a : ℝ}, 0 < a →
      Summable (fun z : Fin n → ℤ ↦ Real.exp (-a * ‖intVec z‖ ^ 2))
  | 0, _, _ => Summable.of_finite
  | n + 1, a, ha => by
    let e := finConsEquiv n
    rw [← e.summable_iff]
    have hprod : Summable (fun p : ℤ × (Fin n → ℤ) ↦
        Real.exp (-a * (p.1 : ℝ) ^ 2) * Real.exp (-a * ‖intVec p.2‖ ^ 2)) :=
      (summable_real_exp_neg_mul_int_sq ha).mul_of_nonneg
        (summable_real_exp_neg_mul_intVec_sq ha)
        (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
    refine hprod.congr fun p ↦ ?_
    rw [← Real.exp_add]
    congr 1
    have hsq : ‖intVec (e p)‖ ^ 2 = (p.1 : ℝ) ^ 2 + ‖intVec p.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [e, finConsEquiv, Real.norm_eq_abs, sq_abs]
    rw [hsq]
    ring

/-- **Summability of shifted lattice Gaussian sums**: for any invertible linear map
$T \colon \mathbb{R}^n \xrightarrow{\sim} \mathbb{R}^n$, shift $c \in \mathbb{R}^n$, and
parameter $a > 0$, the lattice Gaussian series
$\sum_{z \in \mathbb{Z}^n} \mathrm{e}^{-a \|T z + c\|^2}$ is summable. -/
theorem summable_exp_neg_mul_linearEquiv_sq {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Fin n → ℤ ↦
      Real.exp (-a * ‖T (WithLp.toLp 2 fun i ↦ (z i : ℝ)) + c‖ ^ 2)) := by
  set M : ℝ := ‖T.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ + 1
  have hM : 0 < M := by positivity
  have hα : 0 < a / (2 * M ^ 2) := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun z ↦ ?_)
    ((summable_real_exp_neg_mul_intVec_sq hα).mul_left (Real.exp (a * ‖c‖ ^ 2)))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : ‖T (intVec z)‖ ≤ ‖T (intVec z) + c‖ + ‖c‖ := by
    simpa [add_sub_cancel_right] using norm_sub_le (T (intVec z) + c) c
  have h2 : ‖T (intVec z)‖ ^ 2 ≤ 2 * ‖T (intVec z) + c‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖T (intVec z) + c‖ - ‖c‖), norm_nonneg (T (intVec z))]
  have h3 : ‖intVec z‖ ≤ M * ‖T (intVec z)‖ := by
    calc ‖intVec z‖ = ‖T.symm.toContinuousLinearEquiv.toContinuousLinearMap (T (intVec z))‖ := by
          simp
      _ ≤ ‖T.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖T (intVec z)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖T (intVec z)‖ := by gcongr; linarith
  have h4 : ‖intVec z‖ ^ 2 ≤ M ^ 2 * ‖T (intVec z)‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) h3
    nlinarith
  have h5 : ‖intVec z‖ ^ 2 / (2 * M ^ 2) ≤ ‖T (intVec z) + c‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M ^ 2)]
    nlinarith
  have h6 : a / (2 * M ^ 2) * ‖intVec z‖ ^ 2 = a * (‖intVec z‖ ^ 2 / (2 * M ^ 2)) := by ring
  nlinarith

/-! ### 2. Multidimensional Gaussian Poisson Summation -/

private def embedTail (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun := fun y ↦ WithLp.toLp 2 (Fin.cons 0 y)
  map_add' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp

private def projTail (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := fun x ↦ WithLp.toLp 2 (Fin.tail x)
  map_add' := fun _ _ ↦ by ext i; simp [Fin.tail]
  map_smul' := fun _ _ ↦ by ext i; simp [Fin.tail]

private lemma inner_split_tail {n : ℕ} (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪u, v⟫ = u 0 * v 0 + ⟪projTail n u, projTail n v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_succ, dotProduct]
  simp [projTail, Fin.tail, mul_comm]

private lemma norm_sq_split_tail {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + ‖projTail n u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [projTail, Fin.tail, Real.norm_eq_abs, sq_abs]

private lemma block_det_eq {n : ℕ}
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (T' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {r : ℝ}
    (hTe₀ : T (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      r • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    (hT'_eq : ∀ y : EuclideanSpace ℝ (Fin n), T' y = projTail n (T (embedTail n y))) :
    LinearMap.det T.toLinearMap = r * LinearMap.det T'.toLinearMap := by
  let b1 := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let b0 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b1, ← LinearMap.det_toMatrix b0]
  let M := LinearMap.toMatrix b1 b1 T.toLinearMap
  change M.det = r * (LinearMap.toMatrix b0 b0 T'.toLinearMap).det
  rw [Matrix.det_succ_column_zero M, Fin.sum_univ_succ]
  have hb1_0 : b1 0 = EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
    ext k; simp [b1, EuclideanSpace.basisFun_apply]
  have hM_apply (i j : Fin (n + 1)) : M i j = (T (b1 j)) i := by
    dsimp only [M]; rw [LinearMap.toMatrix_apply]; simp [b1]
  have hM0_apply (i j : Fin n) :
      LinearMap.toMatrix b0 b0 T'.toLinearMap i j = (T' (b0 j)) i := by
    rw [LinearMap.toMatrix_apply]; simp [b0]
  have hcol0 : ∀ j : Fin n, M j.succ 0 = 0 := fun j ↦ by
    rw [hM_apply, hb1_0, hTe₀]; simp
  have hsum0 : ∑ j : Fin n, (-1 : ℝ) ^ (j.succ : ℕ) * M j.succ 0 *
      (M.submatrix j.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hcol0 j]
  have hM00 : M 0 0 = r := by
    rw [hM_apply, hb1_0, hTe₀]; simp
  have hsub : M.submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
      LinearMap.toMatrix b0 b0 T'.toLinearMap := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_zero, hM_apply, hM0_apply, hT'_eq]
    have hbj : b1 j.succ = embedTail n (b0 j) := by
      ext k; refine Fin.cases ?_ ?_ k
      · simp [b1, embedTail, EuclideanSpace.basisFun_apply]
      · intro l; simp [b1, b0, embedTail, EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]
    rw [hbj]; rfl
  rw [hsum0, add_zero, hM00, hsub]
  simp

private lemma block_adjoint_eq {n : ℕ}
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (T' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : r ≠ 0) (a : EuclideanSpace ℝ (Fin n))
    (hT_coord0 : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), (T x) 0 = r * x 0 + ⟪a, projTail n x⟫)
    (hT_tail : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), projTail n (T x) = T' (projTail n x))
    (m₀ : ℤ) (m' : Fin n → ℤ) :
    adjointLinearEquiv T.symm (WithLp.toLp 2 (Fin.cons (m₀ : ℝ) (intVec m'))) =
      WithLp.toLp 2 (Fin.cons (r⁻¹ * (m₀ : ℝ))
        (adjointLinearEquiv T'.symm (intVec m') -
          (r⁻¹ * (m₀ : ℝ)) • adjointLinearEquiv T'.symm a)) := by
  let w : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.cons (r⁻¹ * (m₀ : ℝ))
      (adjointLinearEquiv T'.symm (intVec m') -
        (r⁻¹ * (m₀ : ℝ)) • adjointLinearEquiv T'.symm a))
  let mvec : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.cons (m₀ : ℝ) (intVec m'))
  change adjointLinearEquiv T.symm mvec = w
  apply (adjointLinearEquiv T).injective
  rw [← adjointLinearEquiv_symm, (adjointLinearEquiv T).apply_symm_apply]
  apply ext_inner_left ℝ
  intro x
  rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap]
  rw [inner_split_tail (T x) w, inner_split_tail x mvec, hT_coord0 x, hT_tail x]
  have hw0 : w 0 = r⁻¹ * (m₀ : ℝ) := rfl
  have hwt : projTail n w = adjointLinearEquiv T'.symm (intVec m') -
      (r⁻¹ * (m₀ : ℝ)) • adjointLinearEquiv T'.symm a := by ext i; rfl
  have hm0 : mvec 0 = (m₀ : ℝ) := rfl
  have hmt : projTail n mvec = intVec m' := by ext i; rfl
  rw [hw0, hwt, hm0, hmt, inner_sub_right, inner_smul_right]
  have h1 : ⟪T' (projTail n x), adjointLinearEquiv T'.symm (intVec m')⟫ =
      ⟪projTail n x, intVec m'⟫ := by
    rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap,
      T'.symm_apply_apply]
  have h2 : ⟪T' (projTail n x), adjointLinearEquiv T'.symm a⟫ = ⟪projTail n x, a⟫ := by
    rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap,
      T'.symm_apply_apply]
  rw [h1, h2, real_inner_comm a (projTail n x)]
  field_simp [hr]
  ring

private lemma tsum_exp_neg_pi_norm_sq_block {n : ℕ}
    (ih : ∀ (T' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (c' d' : EuclideanSpace ℝ (Fin n)),
      (∑' z : Fin n → ℤ,
        Complex.exp (↑(-Real.pi * ‖T' (intVec z) + c'‖ ^ 2) +
          2 * ↑Real.pi * Complex.I * ↑⟪T' (intVec z) + c', d'⟫)) =
      ((|LinearMap.det T'.toLinearMap| : ℝ)⁻¹ : ℂ) *
        ∑' m : Fin n → ℤ,
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪c', adjointLinearEquiv T'.symm (intVec m)⟫ -
            ↑(Real.pi * ‖adjointLinearEquiv T'.symm (intVec m) - d'‖ ^ 2)))
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {r : ℝ} (hr : 0 < r)
    (hTe₀ : T (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      r • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    (c d : EuclideanSpace ℝ (Fin (n + 1))) :
    (∑' z : Fin (n + 1) → ℤ,
      Complex.exp (↑(-Real.pi * ‖T (intVec z) + c‖ ^ 2) +
        2 * ↑Real.pi * Complex.I * ↑⟪T (intVec z) + c, d⟫)) =
    ((|LinearMap.det T.toLinearMap| : ℝ)⁻¹ : ℂ) *
      ∑' m : Fin (n + 1) → ℤ,
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪c, adjointLinearEquiv T.symm (intVec m)⟫ -
          ↑(Real.pi * ‖adjointLinearEquiv T.symm (intVec m) - d‖ ^ 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  let T'lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (projTail n).comp (T.toLinearMap.comp (embedTail n))
  have hT'_inj : Function.Injective T'lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have htail : ∀ i : Fin n, (T (embedTail n y)) i.succ = 0 := fun i ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hy
      simpa [T'lin, projTail, Fin.tail] using hi
    set s : ℝ := (T (embedTail n y)) 0
    have hT_eq : T (embedTail n y) = s • e₀ := by
      ext i; refine Fin.cases ?_ ?_ i
      · simp [e₀, s]
      · intro j; simp [e₀, htail j]
    have hker : embedTail n y = (s / r) • e₀ := by
      apply T.injective
      rw [map_smul, hTe₀, smul_smul, div_mul_cancel₀ s hr.ne', hT_eq]
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v i.succ) hker
    simpa [embedTail, e₀] using hi
  let T' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofInjectiveEndo T'lin hT'_inj
  let a : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ (T (embedTail n (EuclideanSpace.single i (1 : ℝ)))) 0
  have ha_inner (y : EuclideanSpace ℝ (Fin n)) : (T (embedTail n y)) 0 = ⟪a, y⟫ := by
    have hy : y = ∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum, map_sum]
    simp_rw [map_smul]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, a, Finset.sum_apply]
  have hsplit_vec (x : EuclideanSpace ℝ (Fin (n + 1))) :
      x = x 0 • e₀ + embedTail n (projTail n x) := by
    ext i; refine Fin.cases ?_ ?_ i
    · simp [e₀, embedTail]
    · intro j; simp [e₀, embedTail, projTail, Fin.tail]
  have hT_coord0 (x : EuclideanSpace ℝ (Fin (n + 1))) :
      (T x) 0 = r * x 0 + ⟪a, projTail n x⟫ := by
    conv_lhs => rw [hsplit_vec x]
    rw [map_add, map_smul, hTe₀]
    simp [ha_inner, mul_comm]
  have hT_tail (x : EuclideanSpace ℝ (Fin (n + 1))) :
      projTail n (T x) = T' (projTail n x) := by
    conv_lhs => rw [hsplit_vec x]
    rw [map_add, map_smul, hTe₀, map_add, map_smul]
    have hpe₀ : projTail n e₀ = 0 := by ext i; simp [projTail, e₀, Fin.tail]
    rw [map_smul, hpe₀, smul_zero, smul_zero, zero_add]
    rfl
  have hdet_eq : LinearMap.det T.toLinearMap = r * LinearMap.det T'.toLinearMap :=
    block_det_eq T T' hTe₀ (fun _ ↦ rfl)
  have hadj_eq := block_adjoint_eq T T' hr.ne' a hT_coord0 hT_tail
  let e := finConsEquiv n
  have he_intVec (p : ℤ × (Fin n → ℤ)) :
      intVec (e p) = WithLp.toLp 2 (Fin.cons (p.1 : ℝ) (intVec p.2)) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [e, finConsEquiv]
  set c' : EuclideanSpace ℝ (Fin n) := projTail n c
  set d' : EuclideanSpace ℝ (Fin n) := projTail n d
  have hsum_lhs : Summable (fun z : Fin (n + 1) → ℤ ↦
      Complex.exp (↑(-Real.pi * ‖T (intVec z) + c‖ ^ 2) +
        2 * ↑Real.pi * Complex.I * ↑⟪T (intVec z) + c, d⟫)) := by
    refine Summable.of_norm ?_
    have hnorm : (fun z : Fin (n + 1) → ℤ ↦
        ‖Complex.exp (↑(-Real.pi * ‖T (intVec z) + c‖ ^ 2) +
          2 * ↑Real.pi * Complex.I * ↑⟪T (intVec z) + c, d⟫)‖) =
        fun z ↦ Real.exp (-Real.pi * ‖T (intVec z) + c‖ ^ 2) := by
      ext z; rw [Complex.norm_exp]; simp [-Complex.ofReal_pow]
    rw [hnorm]
    exact summable_exp_neg_mul_linearEquiv_sq T c Real.pi_pos
  have hsum_rhs : Summable (fun m : Fin (n + 1) → ℤ ↦
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪c, adjointLinearEquiv T.symm (intVec m)⟫ -
        ↑(Real.pi * ‖adjointLinearEquiv T.symm (intVec m) - d‖ ^ 2))) := by
    refine Summable.of_norm ?_
    have hnorm : (fun m : Fin (n + 1) → ℤ ↦
        ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪c, adjointLinearEquiv T.symm (intVec m)⟫ -
          ↑(Real.pi * ‖adjointLinearEquiv T.symm (intVec m) - d‖ ^ 2))‖) =
        fun m ↦ Real.exp (-Real.pi * ‖adjointLinearEquiv T.symm (intVec m) + (-d)‖ ^ 2) := by
      ext m; rw [Complex.norm_exp]; simp [sub_eq_add_neg, -Complex.ofReal_pow]
    rw [hnorm]
    exact summable_exp_neg_mul_linearEquiv_sq (adjointLinearEquiv T.symm) (-d) Real.pi_pos
  have hsum_lhs_e : Summable (fun p : ℤ × (Fin n → ℤ) ↦
      Complex.exp (↑(-Real.pi * ‖T (intVec (e p)) + c‖ ^ 2) +
        2 * ↑Real.pi * Complex.I * ↑⟪T (intVec (e p)) + c, d⟫)) :=
    e.summable_iff.mpr hsum_lhs
  have hsum_rhs_e : Summable (fun p : ℤ × (Fin n → ℤ) ↦
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪c, adjointLinearEquiv T.symm (intVec (e p))⟫ -
        ↑(Real.pi * ‖adjointLinearEquiv T.symm (intVec (e p)) - d‖ ^ 2))) :=
    e.summable_iff.mpr hsum_rhs
  have hsum_lhs_swap : Summable (fun p : (Fin n → ℤ) × ℤ ↦
      Complex.exp (↑(-Real.pi * ‖T (intVec (e ((Equiv.prodComm (Fin n → ℤ) ℤ) p))) + c‖ ^ 2) +
        2 * ↑Real.pi * Complex.I *
          ↑⟪T (intVec (e ((Equiv.prodComm (Fin n → ℤ) ℤ) p))) + c, d⟫)) :=
    (Equiv.prodComm (Fin n → ℤ) ℤ).summable_iff.mpr hsum_lhs_e
  rw [← e.tsum_eq, ← (Equiv.prodComm (Fin n → ℤ) ℤ).tsum_eq,
    hsum_lhs_swap.tsum_prod' (fun b ↦ hsum_lhs_swap.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
  change (∑' z' : Fin n → ℤ, ∑' z₀ : ℤ,
      Complex.exp (↑(-Real.pi * ‖T (intVec (e (z₀, z'))) + c‖ ^ 2) +
        2 * ↑Real.pi * Complex.I * ↑⟪T (intVec (e (z₀, z'))) + c, d⟫)) = _
  have h1d (z' : Fin n → ℤ) :
      (∑' z₀ : ℤ,
        Complex.exp (↑(-Real.pi * ‖T (intVec (e (z₀, z'))) + c‖ ^ 2) +
          2 * ↑Real.pi * Complex.I * ↑⟪T (intVec (e (z₀, z'))) + c, d⟫)) =
      (r : ℂ)⁻¹ *
        ∑' m₀ : ℤ,
          Complex.exp (↑(-Real.pi * (r⁻¹ * (m₀ : ℝ) - d 0) ^ 2) +
            2 * ↑Real.pi * Complex.I * ↑(r⁻¹ * (⟪a, intVec z'⟫ + c 0) * (m₀ : ℝ)) +
            ↑(-Real.pi * ‖T' (intVec z') + c'‖ ^ 2) +
            2 * ↑Real.pi * Complex.I * ↑⟪T' (intVec z') + c', d'⟫) := by
    set α : ℝ := r⁻¹ * (⟪a, intVec z'⟫ + c 0)
    set rest : ℂ := ↑(-Real.pi * ‖T' (intVec z') + c'‖ ^ 2) +
      2 * ↑Real.pi * Complex.I * ↑⟪T' (intVec z') + c', d'⟫
    have hterm (z₀ : ℤ) :
        Complex.exp (↑(-Real.pi * ‖T (intVec (e (z₀, z'))) + c‖ ^ 2) +
          2 * ↑Real.pi * Complex.I * ↑⟪T (intVec (e (z₀, z'))) + c, d⟫) =
        Complex.exp (rest + ↑(-Real.pi * r ^ 2 * α ^ 2) +
          2 * ↑Real.pi * Complex.I * ↑(r * α * d 0)) *
        Complex.exp (-↑Real.pi * ((r ^ 2 : ℝ) : ℂ) * (z₀ : ℂ) ^ 2 +
          2 * ↑Real.pi * ((-(r ^ 2 * α : ℝ) : ℂ) + Complex.I * ↑(r * d 0)) * (z₀ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      have h0 : (T (intVec (e (z₀, z'))) + c) 0 = r * ((z₀ : ℝ) + α) := by
        rw [PiLp.add_apply, hT_coord0, he_intVec]
        have htail : projTail n (WithLp.toLp 2 (Fin.cons (z₀ : ℝ) (intVec z'))) = intVec z' := by
          ext i; rfl
        rw [htail]
        change r * (z₀ : ℝ) + ⟪a, intVec z'⟫ + c 0 = r * ((z₀ : ℝ) + α)
        dsimp only [α]; field_simp [hr.ne']; ring
      have htl : projTail n (T (intVec (e (z₀, z'))) + c) = T' (intVec z') + c' := by
        rw [map_add, hT_tail, he_intVec]
        have htail : projTail n (WithLp.toLp 2 (Fin.cons (z₀ : ℝ) (intVec z'))) = intVec z' := by
          ext i; rfl
        rw [htail]
      rw [norm_sq_split_tail, inner_split_tail, h0, htl]
      dsimp only [rest, d']; push_cast; ring
    simp_rw [hterm, tsum_mul_left]
    have ha_re : 0 < (((r ^ 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
    have hpois := Complex.tsum_exp_neg_quadratic ha_re
      ((-(r ^ 2 * α : ℝ) : ℂ) + Complex.I * ↑(r * d 0))
    have hcpow : (1 : ℂ) / (((r ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (r : ℂ)⁻¹ := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (sq_nonneg r)]
      have hr2 : (r ^ 2) ^ (1 / 2 : ℝ) = r := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
      rw [hr2, one_div]
    rw [hpois, hcpow, ← mul_assoc, mul_comm _ (r : ℂ)⁻¹, mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m₀ ↦ ?_
    rw [← Complex.exp_add]; congr 1
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; ring_nf; rw [hI2]; norm_num
    dsimp only [rest]; push_cast; field_simp [hr_ne]; ring_nf; rw [hI2, hI3, hI4]; ring
  simp_rw [h1d, tsum_mul_left]
  let G : (Fin n → ℤ) × ℤ → ℂ := fun p ↦
    Complex.exp (↑(-Real.pi * (r⁻¹ * (p.2 : ℝ) - d 0) ^ 2) +
      2 * ↑Real.pi * Complex.I * ↑(r⁻¹ * (⟪a, intVec p.1⟫ + c 0) * (p.2 : ℝ)) +
      ↑(-Real.pi * ‖T' (intVec p.1) + c'‖ ^ 2) +
      2 * ↑Real.pi * Complex.I * ↑⟪T' (intVec p.1) + c', d'⟫)
  have hG_sum : Summable G := by
    refine Summable.of_norm ?_
    have hnorm : (fun p : (Fin n → ℤ) × ℤ ↦ ‖G p‖) =
        fun p ↦ Real.exp (-Real.pi * ‖T' (intVec p.1) + c'‖ ^ 2) *
          Real.exp (-Real.pi * (r⁻¹ * (p.2 : ℝ) - d 0) ^ 2) := by
      ext p; dsimp only [G]; rw [Complex.norm_exp, ← Real.exp_add]
      congr 1; simp [-Complex.ofReal_pow]; ring
    rw [hnorm]
    have h1 : Summable (fun z' : Fin n → ℤ ↦ Real.exp (-Real.pi * ‖T' (intVec z') + c'‖ ^ 2)) :=
      summable_exp_neg_mul_linearEquiv_sq T' c' Real.pi_pos
    have h2 : Summable (fun m₀ : ℤ ↦ Real.exp (-Real.pi * (r⁻¹ * (m₀ : ℝ) - d 0) ^ 2)) := by
      have ha2 : 0 < Real.pi * r⁻¹ ^ 2 := by positivity
      refine (summable_real_exp_neg_mul_int_add_sq ha2 (-(r * d 0))).congr fun m₀ ↦ ?_
      congr 1; field_simp [hr.ne']; ring
    exact h1.mul_of_nonneg h2 (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
  have hG_swap : (∑' z' : Fin n → ℤ, ∑' m₀ : ℤ, G (z', m₀)) =
      ∑' m₀ : ℤ, ∑' z' : Fin n → ℤ, G (z', m₀) := by
    have hG_sum_swap : Summable (fun p : ℤ × (Fin n → ℤ) ↦
        G ((Equiv.prodComm ℤ (Fin n → ℤ)) p)) :=
      (Equiv.prodComm ℤ (Fin n → ℤ)).summable_iff.mpr hG_sum
    rw [← hG_sum.tsum_prod' (fun b ↦ hG_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)),
      ← (Equiv.prodComm ℤ (Fin n → ℤ)).tsum_eq,
      hG_sum_swap.tsum_prod' (fun b ↦ hG_sum_swap.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
    rfl
  change (r : ℂ)⁻¹ * ∑' z' : Fin n → ℤ, ∑' m₀ : ℤ, G (z', m₀) = _
  rw [hG_swap]
  have hinner_ih (m₀ : ℤ) :
      (∑' z' : Fin n → ℤ, G (z', m₀)) =
      ((|LinearMap.det T'.toLinearMap| : ℝ)⁻¹ : ℂ) *
        ∑' m' : Fin n → ℤ,
          Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑⟪c, adjointLinearEquiv T.symm (intVec (e (m₀, m')))⟫ -
            ↑(Real.pi * ‖adjointLinearEquiv T.symm (intVec (e (m₀, m'))) - d‖ ^ 2)) := by
    set w₀ : EuclideanSpace ℝ (Fin n) := (r⁻¹ * (m₀ : ℝ)) • adjointLinearEquiv T'.symm a
    set d_new : EuclideanSpace ℝ (Fin n) := d' + w₀
    set pref : ℂ :=
      Complex.exp (↑(-Real.pi * (r⁻¹ * (m₀ : ℝ) - d 0) ^ 2) +
        2 * ↑Real.pi * Complex.I * ↑(c 0 * (r⁻¹ * (m₀ : ℝ)) - ⟪c', w₀⟫))
    have hrewrite (z' : Fin n → ℤ) :
        G (z', m₀) = pref *
          Complex.exp (↑(-Real.pi * ‖T' (intVec z') + c'‖ ^ 2) +
            2 * ↑Real.pi * Complex.I * ↑⟪T' (intVec z') + c', d_new⟫) := by
      dsimp only [G, pref]; rw [← Complex.exp_add]; congr 1
      have ha_eq : r⁻¹ * ⟪a, intVec z'⟫ * (m₀ : ℝ) = ⟪T' (intVec z'), w₀⟫ := by
        dsimp only [w₀]
        rw [inner_smul_right, adjointLinearEquiv_apply, LinearMap.adjoint_inner_right,
          LinearEquiv.coe_toLinearMap, T'.symm_apply_apply, real_inner_comm a (intVec z')]
        ring
      have hinner_new : ⟪T' (intVec z') + c', d_new⟫ =
          ⟪T' (intVec z') + c', d'⟫ + ⟪T' (intVec z'), w₀⟫ + ⟪c', w₀⟫ := by
        dsimp only [d_new]; rw [inner_add_right, inner_add_left, inner_add_left]; ring
      rw [hinner_new, ← ha_eq]; push_cast; ring
    simp_rw [hrewrite, tsum_mul_left, ih T' c' d_new]
    rw [← mul_assoc, mul_comm pref _, mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m' ↦ ?_
    dsimp only [pref]; rw [← Complex.exp_add]; congr 1
    rw [he_intVec, hadj_eq]
    set u : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (Fin.cons (r⁻¹ * (m₀ : ℝ))
        (adjointLinearEquiv T'.symm (intVec m') - w₀))
    change ↑(-Real.pi * (r⁻¹ * (m₀ : ℝ) - d 0) ^ 2) +
        2 * ↑Real.pi * Complex.I * ↑(c 0 * (r⁻¹ * (m₀ : ℝ)) - ⟪c', w₀⟫) +
        (2 * ↑Real.pi * Complex.I * ↑⟪c', adjointLinearEquiv T'.symm (intVec m')⟫ -
          ↑(Real.pi * ‖adjointLinearEquiv T'.symm (intVec m') - d_new‖ ^ 2)) =
      2 * ↑Real.pi * Complex.I * ↑⟪c, u⟫ - ↑(Real.pi * ‖u - d‖ ^ 2)
    have hcu : ⟪c, u⟫ = c 0 * (r⁻¹ * (m₀ : ℝ)) +
        ⟪c', adjointLinearEquiv T'.symm (intVec m') - w₀⟫ := by rw [inner_split_tail]; rfl
    have hud : ‖u - d‖ ^ 2 = (r⁻¹ * (m₀ : ℝ) - d 0) ^ 2 +
        ‖adjointLinearEquiv T'.symm (intVec m') - d_new‖ ^ 2 := by
      rw [norm_sq_split_tail]
      have h0 : (u - d) 0 = r⁻¹ * (m₀ : ℝ) - d 0 := rfl
      have htl : projTail n (u - d) = adjointLinearEquiv T'.symm (intVec m') - d_new := by
        ext i; simp [u, d_new, d', projTail, Fin.tail]; ring
      rw [h0, htl]
    rw [hcu, inner_sub_right, hud]; push_cast; ring
  simp_rw [hinner_ih, tsum_mul_left]
  rw [← mul_assoc]
  have hdet_inv : (r : ℂ)⁻¹ * ((|LinearMap.det T'.toLinearMap| : ℝ)⁻¹ : ℂ) =
      ((|LinearMap.det T.toLinearMap| : ℝ)⁻¹ : ℂ) := by
    rw [hdet_eq, abs_mul, abs_of_pos hr]; push_cast; rw [mul_inv]
  rw [hdet_inv]
  congr 1
  rw [← e.tsum_eq,
    hsum_rhs_e.tsum_prod' (fun b ↦ hsum_rhs_e.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]

/-- **Multidimensional Gaussian Poisson summation** on $\mathbb{R}^n$:
for every $n \in \mathbb{N}$, invertible linear map
$T \colon \mathbb{R}^n \xrightarrow{\sim} \mathbb{R}^n$, and shifts $c, d \in \mathbb{R}^n$,
$$\sum_{z \in \mathbb{Z}^n}
    \exp\!\bigl(-\pi \|T z + c\|^2 + 2\pi \mathrm{i}\langle T z + c, d\rangle\bigr)
  = \frac{1}{|\det T|} \sum_{m \in \mathbb{Z}^n}
    \exp\!\bigl(2\pi \mathrm{i}\langle c, (T^{-1})^* m\rangle
      - \pi \|(T^{-1})^* m - d\|^2\bigr).$$ -/
theorem tsum_exp_neg_pi_norm_sq_linearEquiv :
    ∀ {n : ℕ} (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (c d : EuclideanSpace ℝ (Fin n)),
      (∑' z : Fin n → ℤ,
        Complex.exp (↑(-Real.pi * ‖T (WithLp.toLp 2 fun i ↦ (z i : ℝ)) + c‖ ^ 2) +
          2 * ↑Real.pi * Complex.I * ↑⟪T (WithLp.toLp 2 fun i ↦ (z i : ℝ)) + c, d⟫)) =
      ((|LinearMap.det T.toLinearMap| : ℝ)⁻¹ : ℂ) *
        ∑' m : Fin n → ℤ,
          Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑⟪c, adjointLinearEquiv T.symm (WithLp.toLp 2 fun i ↦ (m i : ℝ))⟫ -
            ↑(Real.pi *
              ‖adjointLinearEquiv T.symm (WithLp.toLp 2 fun i ↦ (m i : ℝ)) - d‖ ^ 2))
  | 0, T, c, d => by
    have hdet : LinearMap.det T.toLinearMap = 1 := by
      let b := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b, Matrix.det_isEmpty]
    rw [tsum_fintype, tsum_fintype, Fintype.sum_unique, Fintype.sum_unique, hdet]
    have hsub (x : EuclideanSpace ℝ (Fin 0)) : x = 0 := Subsingleton.elim x 0
    rw [hsub (T _ + c), hsub c, hsub (adjointLinearEquiv T.symm _ - d)]
    simp
  | n + 1, T, c, d => by
    let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) h0
      simp [e₀] at h1
    have hv_ne : T e₀ ≠ 0 := (map_ne_zero_iff T T.injective).mpr he₀_ne
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_eq_smul_single hv_ne
    let T₁ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      T.trans U.toLinearEquiv
    have hblock := tsum_exp_neg_pi_norm_sq_block
      (fun T' c' d' ↦ tsum_exp_neg_pi_norm_sq_linearEquiv T' c' d')
      T₁ (norm_pos_iff.mpr hv_ne) hU (U c) (U d)
    have hdet_T₁ : |LinearMap.det T₁.toLinearMap| = |LinearMap.det T.toLinearMap| := by
      have hcomp : T₁.toLinearMap = U.toLinearEquiv.toLinearMap.comp T.toLinearMap := rfl
      rw [hcomp, LinearMap.det_comp, abs_mul, abs_det_linearIsometryEquiv U, one_mul]
    have hadj_T₁ (m : EuclideanSpace ℝ (Fin (n + 1))) :
        adjointLinearEquiv T₁.symm m = U (adjointLinearEquiv T.symm m) := by
      apply ext_inner_left ℝ
      intro y
      rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap]
      change ⟪T.symm (U.symm y), m⟫ = ⟪y, U (adjointLinearEquiv T.symm m)⟫
      have h2 : ⟪y, U (adjointLinearEquiv T.symm m)⟫ =
          ⟪U.symm y, adjointLinearEquiv T.symm m⟫ := by
        simpa [U.apply_symm_apply] using
          U.inner_map_map (U.symm y) (adjointLinearEquiv T.symm m)
      rw [h2, adjointLinearEquiv_apply, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap]
    convert hblock using 1
    · refine tsum_congr fun z ↦ ?_
      have h1 : ‖T₁ (intVec z) + U c‖ = ‖T (intVec z) + c‖ := by
        change ‖U (T (intVec z)) + U c‖ = _; rw [← map_add, U.norm_map]
      have h2 : ⟪T₁ (intVec z) + U c, U d⟫ = ⟪T (intVec z) + c, d⟫ := by
        change ⟪U (T (intVec z)) + U c, U d⟫ = _; rw [← map_add, U.inner_map_map]
      rw [h1, h2]
    · rw [hdet_T₁]
      congr 1
      refine tsum_congr fun m ↦ ?_
      rw [hadj_T₁, U.inner_map_map, ← map_sub, U.norm_map]

/-! ### 3. Real Gaussian Poisson Bounds and Symmetric Shift Inequality -/

private lemma tsum_gaussDens_eq_re {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    (∑' z : Fin n → ℤ,
      (2 * Real.pi * s ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖T (intVec z) + c‖ ^ 2 / (2 * s ^ 2))) =
    |LinearMap.det T.toLinearMap|⁻¹ *
      ∑' m : Fin n → ℤ,
        Real.cos (2 * Real.pi * ⟪c, adjointLinearEquiv T.symm (intVec m)⟫) *
          Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2) := by
  set α : ℝ := (Real.sqrt (2 * Real.pi) * s)⁻¹
  have hα : 0 < α := by positivity
  let S : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    T.trans (LinearEquiv.smulOfNeZero ℝ _ α hα.ne')
  have hdet_S : |LinearMap.det S.toLinearMap| = α ^ n * |LinearMap.det T.toLinearMap| := by
    have hcomp : S.toLinearMap =
        (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) α hα.ne').toLinearMap.comp
          T.toLinearMap := rfl
    rw [hcomp, LinearMap.det_comp, abs_mul]
    have hsmul_det : LinearMap.det
        (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) α hα.ne').toLinearMap = α ^ n := by
      change LinearMap.det (α • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) = α ^ n
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rw [hsmul_det, abs_of_pos (pow_pos hα n)]
  have hα_pow : α ^ n = (2 * Real.pi * s ^ 2) ^ (-(n : ℝ) / 2) := by
    have hα_sq : α ^ 2 = (2 * Real.pi * s ^ 2)⁻¹ := by
      dsimp only [α]; rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    have h1 : (2 * Real.pi * s ^ 2) ^ (-(n : ℝ) / 2) =
        ((2 * Real.pi * s ^ 2)⁻¹) ^ ((n : ℝ) / 2) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; congr 1; ring
    rw [h1, ← hα_sq, ← Real.rpow_natCast α 2, ← Real.rpow_mul hα.le, Nat.cast_ofNat]
    have h2 : (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by ring
    rw [h2, Real.rpow_natCast]
  have hadj_S (m : EuclideanSpace ℝ (Fin n)) :
      adjointLinearEquiv S.symm m = α⁻¹ • adjointLinearEquiv T.symm m := by
    apply ext_inner_left ℝ
    intro y
    rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap,
      inner_smul_right, adjointLinearEquiv_apply, LinearMap.adjoint_inner_right,
      LinearEquiv.coe_toLinearMap]
    change ⟪T.symm (α⁻¹ • y), m⟫ = α⁻¹ * ⟪T.symm y, m⟫
    rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  have hpois_re := congrArg Complex.re (tsum_exp_neg_pi_norm_sq_linearEquiv S (α • c) 0)
  have hsum_L : Summable (fun z : Fin n → ℤ ↦
      Complex.exp (↑(-Real.pi * ‖S (intVec z) + α • c‖ ^ 2) +
        2 * ↑Real.pi * Complex.I * ↑⟪S (intVec z) + α • c, (0 : EuclideanSpace ℝ (Fin n))⟫)) := by
    refine Summable.of_norm ?_
    have hnorm : (fun z : Fin n → ℤ ↦
        ‖Complex.exp (↑(-Real.pi * ‖S (intVec z) + α • c‖ ^ 2) +
          2 * ↑Real.pi * Complex.I * ↑⟪S (intVec z) + α • c, (0 : EuclideanSpace ℝ (Fin n))⟫)‖) =
        fun z ↦ Real.exp (-Real.pi * ‖S (intVec z) + α • c‖ ^ 2) := by
      ext z; rw [Complex.norm_exp]; simp [-Complex.ofReal_pow]
    rw [hnorm]
    exact summable_exp_neg_mul_linearEquiv_sq S (α • c) Real.pi_pos
  have hsum_R : Summable (fun m : Fin n → ℤ ↦
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪α • c, adjointLinearEquiv S.symm (intVec m)⟫ -
        ↑(Real.pi * ‖adjointLinearEquiv S.symm (intVec m) - 0‖ ^ 2))) := by
    refine Summable.of_norm ?_
    have hnorm : (fun m : Fin n → ℤ ↦
        ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪α • c, adjointLinearEquiv S.symm (intVec m)⟫ -
          ↑(Real.pi * ‖adjointLinearEquiv S.symm (intVec m) - 0‖ ^ 2))‖) =
        fun m ↦ Real.exp (-Real.pi * ‖adjointLinearEquiv S.symm (intVec m) + 0‖ ^ 2) := by
      ext m; rw [Complex.norm_exp]; simp [-Complex.ofReal_pow]
    rw [hnorm]
    exact summable_exp_neg_mul_linearEquiv_sq (adjointLinearEquiv S.symm) 0 Real.pi_pos
  rw [Complex.re_tsum hsum_L, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_tsum hsum_R] at hpois_re
  have hL_term (z : Fin n → ℤ) :
      (Complex.exp (↑(-Real.pi * ‖S (intVec z) + α • c‖ ^ 2) +
        2 * ↑Real.pi * Complex.I * ↑⟪S (intVec z) + α • c, (0 : EuclideanSpace ℝ (Fin n))⟫)).re =
      Real.exp (-‖T (intVec z) + c‖ ^ 2 / (2 * s ^ 2)) := by
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_exp,
      Complex.ofReal_re]
    congr 1
    change -Real.pi * ‖α • T (intVec z) + α • c‖ ^ 2 = _
    rw [← smul_add, norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
    have hα_sq : α ^ 2 = (2 * Real.pi * s ^ 2)⁻¹ := by
      dsimp only [α]; rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    rw [hα_sq]; field_simp [Real.pi_ne_zero, hs.ne']
  have hR_term (m : Fin n → ℤ) :
      (Complex.exp (2 * ↑Real.pi * Complex.I * ↑⟪α • c, adjointLinearEquiv S.symm (intVec m)⟫ -
        ↑(Real.pi * ‖adjointLinearEquiv S.symm (intVec m) - 0‖ ^ 2))).re =
      Real.cos (2 * Real.pi * ⟪c, adjointLinearEquiv T.symm (intVec m)⟫) *
        Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.mul_re]
    have hphase : ⟪α • c, adjointLinearEquiv S.symm (intVec m)⟫ =
        ⟪c, adjointLinearEquiv T.symm (intVec m)⟫ := by
      rw [hadj_S, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; field_simp [hα.ne']
    have hnorm : Real.pi * ‖adjointLinearEquiv S.symm (intVec m) - 0‖ ^ 2 =
        2 * Real.pi ^ 2 * s ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2 := by
      rw [sub_zero, hadj_S, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), mul_pow]
      have hα_inv_sq : (α⁻¹) ^ 2 = 2 * Real.pi * s ^ 2 := by
        dsimp only [α]; rw [inv_inv, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
      rw [hα_inv_sq]; ring
    rw [hphase, hnorm, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have hexpI : Complex.exp (2 * ↑Real.pi * Complex.I *
        ↑⟪c, adjointLinearEquiv T.symm (intVec m)⟫) =
        Complex.exp (↑(2 * Real.pi * ⟪c, adjointLinearEquiv T.symm (intVec m)⟫) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexpI, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    congr 2
    ring
  simp_rw [hL_term, hR_term] at hpois_re
  rw [tsum_mul_left, hpois_re, hdet_S, mul_inv, ← hα_pow]
  have hαn_ne : α ^ n ≠ 0 := (pow_pos hα n).ne'
  field_simp [hαn_ne]

/-- **Upper Poisson bound for unit-variance Gaussian lattice sums**: for every invertible linear
map $T \colon \mathbb{R}^n \xrightarrow{\sim} \mathbb{R}^n$ and shift $c \in \mathbb{R}^n$,
$$\sum_{z \in \mathbb{Z}^n} (2\pi)^{-n/2} \mathrm{e}^{-\|T z + c\|^2 / 2}
  \le \frac{1}{|\det T|} \sum_{m \in \mathbb{Z}^n} \mathrm{e}^{-2\pi^2 \|(T^{-1})^* m\|^2}.$$ -/
theorem tsum_gaussian_le_dual {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) :
    (∑' z : Fin n → ℤ,
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖T (WithLp.toLp 2 fun i ↦ (z i : ℝ)) + c‖ ^ 2 / 2)) ≤
    |LinearMap.det T.toLinearMap|⁻¹ *
      ∑' m : Fin n → ℤ,
        Real.exp (-2 * Real.pi ^ 2 *
          ‖adjointLinearEquiv T.symm (WithLp.toLp 2 fun i ↦ (m i : ℝ))‖ ^ 2) := by
  have hre := tsum_gaussDens_eq_re T c one_pos
  simp only [one_pow, mul_one] at hre
  rw [hre]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
  have hsum_rhs : Summable (fun m : Fin n → ℤ ↦
      Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)) := by
    simpa [neg_mul] using
      summable_exp_neg_mul_linearEquiv_sq (adjointLinearEquiv T.symm) 0
        (by positivity : 0 < 2 * Real.pi ^ 2)
  have hsum_lhs : Summable (fun m : Fin n → ℤ ↦
      Real.cos (2 * Real.pi * ⟪c, adjointLinearEquiv T.symm (intVec m)⟫) *
        Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)) := by
    refine Summable.of_norm_bounded hsum_rhs fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |Real.cos (2 * Real.pi * ⟪c, adjointLinearEquiv T.symm (intVec m)⟫)| ≤ 1 :=
      Real.abs_cos_le_one _
    simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  refine hsum_lhs.tsum_le_tsum (fun m ↦ ?_) hsum_rhs
  have h1 : Real.cos (2 * Real.pi * ⟪c, adjointLinearEquiv T.symm (intVec m)⟫) ≤ 1 :=
    Real.cos_le_one _
  simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)

/-- **Lower Poisson bound for variance-$2$ Gaussian lattice sums**: for every invertible linear
map $T \colon \mathbb{R}^n \xrightarrow{\sim} \mathbb{R}^n$ and shift $b \in \mathbb{R}^n$,
$$\frac{1}{|\det T|} \left(1 - \sum_{m \in \mathbb{Z}^n \setminus \{0\}}
    \mathrm{e}^{-2\pi^2 \|(T^{-1})^* m\|^2}\right)
  \le \sum_{z \in \mathbb{Z}^n} (4\pi)^{-n/2} \mathrm{e}^{-\|T z + b\|^2 / 4}.$$ -/
theorem tsum_gaussian_sqrt_two_ge_dual {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) :
    |LinearMap.det T.toLinearMap|⁻¹ *
        (1 - ∑' m : {m : Fin n → ℤ // m ≠ 0},
          Real.exp (-2 * Real.pi ^ 2 *
            ‖adjointLinearEquiv T.symm (WithLp.toLp 2 fun i ↦ (m.1 i : ℝ))‖ ^ 2)) ≤
    ∑' z : Fin n → ℤ,
      (4 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖T (WithLp.toLp 2 fun i ↦ (z i : ℝ)) + b‖ ^ 2 / 4) := by
  have hre := tsum_gaussDens_eq_re T b (Real.sqrt_pos.mpr two_pos)
  rw [Real.sq_sqrt two_pos.le] at hre
  have h4 : (2 * Real.pi * 2) = 4 * Real.pi := by ring
  have h4' : (2 * (2 : ℝ)) = 4 := by norm_num
  rw [h4, h4'] at hre
  rw [hre]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
  set f : (Fin n → ℤ) → ℝ := fun m ↦
    Real.cos (2 * Real.pi * ⟪b, adjointLinearEquiv T.symm (intVec m)⟫) *
      Real.exp (-2 * Real.pi ^ 2 * 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)
  set g : (Fin n → ℤ) → ℝ := fun m ↦
    Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2)
  have hsum_g : Summable g := by
    simpa [g, neg_mul] using
      summable_exp_neg_mul_linearEquiv_sq (adjointLinearEquiv T.symm) 0
        (by positivity : 0 < 2 * Real.pi ^ 2)
  have hsum_f : Summable f := by
    refine Summable.of_norm_bounded hsum_g fun m ↦ ?_
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos : |Real.cos (2 * Real.pi * ⟪b, adjointLinearEquiv T.symm (intVec m)⟫)| ≤ 1 :=
      Real.abs_cos_le_one _
    have hexp : Real.exp (-2 * Real.pi ^ 2 * 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2) ≤
        Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m)‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg Real.pi, sq_nonneg ‖adjointLinearEquiv T.symm (intVec m)‖]
    calc |Real.cos _| * Real.exp _ ≤ 1 * Real.exp _ :=
          mul_le_mul_of_nonneg_right hcos (Real.exp_nonneg _)
      _ = Real.exp _ := one_mul _
      _ ≤ Real.exp _ := hexp
  rw [hsum_f.tsum_eq_add_tsum_ite (0 : Fin n → ℤ)]
  have hf0 : f 0 = 1 := by simp [f, intVec_zero]
  rw [hf0]
  have hsub : (∑' m : {m : Fin n → ℤ // m ≠ 0}, -g m.1) ≤
      ∑' m : Fin n → ℤ, if m = 0 then 0 else f m := by
    have hrw : (∑' m : Fin n → ℤ, if m = 0 then 0 else f m) =
        ∑' m : {m : Fin n → ℤ // m ≠ 0}, f m.1 := by
      rw [← tsum_subtype_eq_of_support_subset (s := {m : Fin n → ℤ | m ≠ 0})
        (fun m hm ↦ by intro h0; simp [h0] at hm)]
      exact tsum_congr fun m ↦ by have h : m.1 ≠ 0 := m.2; simp [h]
    rw [hrw]
    refine (hsum_g.subtype _).neg.tsum_le_tsum (fun m ↦ ?_) (hsum_f.subtype _)
    dsimp only [f, g]
    have hcos : -1 ≤ Real.cos (2 * Real.pi * ⟪b, adjointLinearEquiv T.symm (intVec m.1)⟫) :=
      Real.neg_one_le_cos _
    have hexp : Real.exp (-2 * Real.pi ^ 2 * 2 * ‖adjointLinearEquiv T.symm (intVec m.1)‖ ^ 2) ≤
        Real.exp (-2 * Real.pi ^ 2 * ‖adjointLinearEquiv T.symm (intVec m.1)‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg Real.pi, sq_nonneg ‖adjointLinearEquiv T.symm (intVec m.1)‖]
    nlinarith [Real.exp_pos (-2 * Real.pi ^ 2 * 2 * ‖adjointLinearEquiv T.symm (intVec m.1)‖ ^ 2)]
  rw [tsum_neg] at hsub
  linarith

/-- **Gaussian shift lower bound for origin-symmetric measurable sets**: for every measurable set
$V \subseteq \mathbb{R}^n$ with $-V = V$ and every $u \in \mathbb{R}^n$,
$$\gamma_n(u + V) \ge \mathrm{e}^{-\|u\|^2 / 2}\,\gamma_n(V).$$ -/
theorem stdGaussian_add_symm_ge {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV_meas : MeasurableSet V) (hV_sym : ∀ y ∈ V, -y ∈ V)
    (u : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / 2)) * stdGaussian (EuclideanSpace ℝ (Fin n)) V ≤
      stdGaussian (EuclideanSpace ℝ (Fin n)) ((fun y ↦ u + y) '' V) := by
  have hshift_meas : MeasurableSet ((fun y ↦ u + y) '' V) :=
    (Homeomorph.addLeft u).measurableEmbedding.measurableSet_image.mpr hV_meas
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm, withDensity_apply _ hshift_meas,
    withDensity_apply _ hV_meas, finrank_euclideanSpace_fin]
  have h1 : ∫⁻ x in (fun y ↦ u + y) '' V,
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) ∂volume =
      ∫⁻ y in V, ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖u + y‖ ^ 2 / 2)) ∂volume := by
    rw [← lintegral_indicator hshift_meas, ← lintegral_indicator hV_meas]
    have hch := lintegral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun x ↦ ((fun y ↦ u + y) '' V).indicator
        (fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) x) u
    rw [← hch]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ V
    · simp [hy]
    · simp [hy]
  rw [h1]
  have hneg : ∫⁻ y in V, ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖u + y‖ ^ 2 / 2)) ∂volume =
      ∫⁻ y in V, ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖u - y‖ ^ 2 / 2)) ∂volume := by
    rw [← lintegral_indicator hV_meas, ← lintegral_indicator hV_meas]
    have hch := lintegral_neg_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun y ↦ V.indicator (fun y ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖u + y‖ ^ 2 / 2))) y)
    rw [← hch]
    refine lintegral_congr fun y ↦ ?_
    have hmem : -y ∈ V ↔ y ∈ V := ⟨fun h ↦ by simpa using hV_sym (-y) h, hV_sym y⟩
    by_cases hy : y ∈ V
    · simp [hy, hmem.mpr hy, sub_eq_add_neg]
    · simp [hy, mt hmem.mp hy]
  set lhs : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖u‖ ^ 2 / 2)) *
    ∫⁻ y in V, ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖y‖ ^ 2 / 2)) ∂volume
  set rhs : ℝ≥0∞ := ∫⁻ y in V, ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
    Real.exp (-‖u + y‖ ^ 2 / 2)) ∂volume
  have htwo : (2 : ℝ≥0∞) * lhs ≤ (2 : ℝ≥0∞) * rhs := by
    rw [two_mul lhs, two_mul rhs]
    conv_rhs => enter [2]; rw [hneg]
    dsimp only [lhs, rhs]
    rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
    refine setLIntegral_mono' hV_meas fun y _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcosh : 2 ≤ Real.exp (-⟪u, y⟫) + Real.exp ⟪u, y⟫ := by
      have hpos : 0 < Real.exp ⟪u, y⟫ := Real.exp_pos _
      rw [Real.exp_neg]
      have hdiv := div_nonneg (sq_nonneg (Real.exp ⟪u, y⟫ - 1)) hpos.le
      have halg : (Real.exp ⟪u, y⟫ - 1) ^ 2 / Real.exp ⟪u, y⟫ =
          (Real.exp ⟪u, y⟫)⁻¹ + Real.exp ⟪u, y⟫ - 2 := by
        field_simp [hpos.ne']; ring
      linarith
    have hplus : Real.exp (-‖u + y‖ ^ 2 / 2) =
        Real.exp (-‖u‖ ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / 2) * Real.exp (-⟪u, y⟫) := by
      rw [← Real.exp_add, ← Real.exp_add, norm_add_sq_real]; congr 1; ring
    have hminus : Real.exp (-‖u - y‖ ^ 2 / 2) =
        Real.exp (-‖u‖ ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / 2) * Real.exp ⟪u, y⟫ := by
      rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]; congr 1; ring
    rw [hplus, hminus]
    have hfac : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (Real.exp (-‖u‖ ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / 2)) := by positivity
    nlinarith
  calc lhs = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * lhs) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * rhs) := by gcongr
    _ = rhs := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end PaperLib.ConvexBody
