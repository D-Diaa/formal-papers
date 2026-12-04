/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Positive Rank-One Cone Representation of Elliptic Matrices

This module proves Gilbarg–Trudinger Lemma 17.13 and elementary ellipticity bounds for symmetric
matrices satisfying $\lambda \|\xi\|^2 \le \xi^\top A \xi \le \Lambda \|\xi\|^2$:

* Every symmetric matrix field with uniform quadratic bounds $\lambda I \preceq A(x) \preceq
  \Lambda I$ satisfies `UniformlyEllipticOn`.
* There exists a fixed finite family of unit directions $\{\gamma_1, \dots, \gamma_M\} \subset
  \mathbb{R}^N$ (containing the coordinate directions and pairwise diagonals) and constants
  $0 < \beta_* \le \beta^*$ depending only on $(N, \lambda, \Lambda)$ such that every symmetric
  matrix $\lambda I \preceq A \preceq \Lambda I$ decomposes as
  $A = \sum_{\ell=1}^M \beta_\ell \gamma_\ell \gamma_\ell^\top$ with $\beta_\ell \in
  [\beta_*, \beta^*]$.

## Main declarations

* `TauCeti.PDE.abs_dotProduct_mulVec_le_of_isHermitian`: symmetric Cauchy–Schwarz bound.
* `TauCeti.PDE.uniformlyEllipticOn_of_isHermitian_bounds`: symmetric quadratic bounds imply
  `UniformlyEllipticOn`.
* `TauCeti.PDE.exists_unitVec_rankOne_rep`: Gilbarg–Trudinger Lemma 17.13.

## Source correspondence

* D. Gilbarg & N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 17.13.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

namespace TauCeti.PDE

section MatrixRep

variable {N : ℕ}

/-- Cauchy–Schwarz for symmetric positive-semidefinite quadratic forms: if `A` is symmetric and
`0 ≤ ξᵀ A ξ ≤ Lam ‖ξ‖²` for all `ξ`, then `|ηᵀ A ξ| ≤ Lam ‖η‖ ‖ξ‖`. -/
theorem abs_dotProduct_mulVec_le_of_isHermitian {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hpsd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (A *ᵥ ξ))
    (hup : ∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ))
    (η ξ : EuclideanSpace ℝ (Fin N)) :
    |η.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  have hsymm : ∀ u v : Fin N → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun u v ↦ by
    have hAt : Aᵀ = A := by
      ext i j
      have := congrFun (congrFun hA i) j
      simpa [Matrix.conjTranspose_apply] using this
    calc u ⬝ᵥ (A *ᵥ v) = (u ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec u A v
      _ = (Aᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (A *ᵥ u) ⬝ᵥ v := by rw [hAt]
      _ = v ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _
  set a : ℝ := η.ofLp ⬝ᵥ (A *ᵥ η.ofLp)
  set b : ℝ := η.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)
  set c : ℝ := ξ.ofLp ⬝ᵥ (A *ᵥ ξ.ofLp)
  have ha : 0 ≤ a := hpsd η.ofLp
  have hc : 0 ≤ c := hpsd ξ.ofLp
  have hdisc : b ^ 2 ≤ a * c := by
    by_cases hc0 : c = 0
    · have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b := fun t ↦ by
        have h := hpsd (η.ofLp + t • ξ.ofLp)
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
          hsymm ξ.ofLp η.ofLp] at h
        simp only [smul_eq_mul] at h
        change 0 ≤ a + t * b + (t * b + t * (t * c)) at h
        rw [hc0] at h
        linarith
      have hb0 : b = 0 := by
        by_contra hne
        have h := hquad (-(a + 1) / (2 * b))
        have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp [hne]; ring
        linarith
      rw [hb0, hc0]; norm_num
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have h := hpsd (η.ofLp + (-b / c) • ξ.ofLp)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        hsymm ξ.ofLp η.ofLp] at h
      simp only [smul_eq_mul] at h
      change 0 ≤ a + (-b / c) * b + ((-b / c) * b + (-b / c) * ((-b / c) * c)) at h
      have hmul := mul_nonneg h hcpos.le
      have hcalc : (a + (-b / c) * b + ((-b / c) * b + (-b / c) * ((-b / c) * c))) * c =
          a * c - b ^ 2 := by field_simp [hcpos.ne']; ring
      linarith
  have hη_sq : η.ofLp ⬝ᵥ η.ofLp = ‖η‖ ^ 2 := by
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq η).symm
  have hξ_sq : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq ξ).symm
  have ha_le : a ≤ Lam * ‖η‖ ^ 2 := by rw [← hη_sq]; exact hup η.ofLp
  have hc_le : c ≤ Lam * ‖ξ‖ ^ 2 := by rw [← hξ_sq]; exact hup ξ.ofLp
  have hsq : |b| ^ 2 ≤ (Lam * ‖η‖ * ‖ξ‖) ^ 2 := by
    rw [sq_abs]
    calc b ^ 2 ≤ a * c := hdisc
      _ ≤ (Lam * ‖η‖ ^ 2) * (Lam * ‖ξ‖ ^ 2) :=
          mul_le_mul ha_le hc_le hc (mul_nonneg hLam (sq_nonneg _))
      _ = (Lam * ‖η‖ * ‖ξ‖) ^ 2 := by ring
  nlinarith [abs_nonneg b, mul_nonneg (mul_nonneg hLam (norm_nonneg η)) (norm_nonneg ξ)]

/-- Symmetric matrices satisfying `lam (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ) ≤ Lam (ξ ⬝ᵥ ξ)` on `Ω` satisfy
`UniformlyEllipticOn Ω a lam Lam`. -/
theorem uniformlyEllipticOn_of_isHermitian_bounds {X : Type*} {Ω : Set X}
    {a : X → Matrix (Fin N) (Fin N) ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hsymm : ∀ x ∈ Ω, (a x).IsHermitian)
    (hlo : ∀ x ∈ Ω, ∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hhi : ∀ x ∈ Ω, ∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (a x *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)) :
    UniformlyEllipticOn Ω a lam Lam := by
  rw [uniformlyEllipticOn_iff]
  refine ⟨hlam, hle, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [Matrix.toQuadraticForm'_apply]
    have hξ_sq : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
      simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq ξ).symm
    rw [← hξ_sq]
    exact hlo x hx ξ.ofLp
  · exact abs_dotProduct_mulVec_le_of_isHermitian (hsymm x hx) (hlam.le.trans hle)
      (fun v ↦ (mul_nonneg hlam.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))).trans
        (hlo x hx v))
      (hhi x hx) η ξ

/-- The rank-one matrix `v vᵀ` has trace pairing `tr((v vᵀ) H) = vᵀ H v`. -/
private lemma trace_vecMulVec_mul (v : Fin N → ℝ) (H : Matrix (Fin N) (Fin N) ℝ) :
    (Matrix.vecMulVec v v * H).trace = v ⬝ᵥ (H *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bilinear expansion directions for an orthonormal basis `q`: the basis vectors `q_i` and the
rotated diagonals `(q_i ± q_j)/√2` (`i < j`). -/
private def basisDirList (q : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) :
    List (EuclideanSpace ℝ (Fin N)) :=
  (List.finRange N).map (fun i ↦ q i) ++
  ((List.finRange N).flatMap fun i ↦
    ((List.finRange N).filter fun j ↦ i < j).flatMap fun j ↦
      [((Real.sqrt 2)⁻¹ : ℝ) • (q i + q j), ((Real.sqrt 2)⁻¹ : ℝ) • (q i - q j)])

private lemma norm_mem_basisDirList
    (q : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ basisDirList q) : ‖v‖ = 1 := by
  simp only [basisDirList, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  rcases hv with ⟨i, rfl⟩ | ⟨i, j, hij, rfl | rfl⟩
  · exact q.orthonormal.1 i
  · have hne : i ≠ j := ne_of_lt hij
    have hsq : ‖((Real.sqrt 2)⁻¹ : ℝ) • (q i + q j)‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt (by norm_num), norm_add_sq_real, q.orthonormal.1 i, q.orthonormal.1 j,
        q.orthonormal.2 hne]
      norm_num
    nlinarith [norm_nonneg (((Real.sqrt 2)⁻¹ : ℝ) • (q i + q j))]
  · have hne : i ≠ j := ne_of_lt hij
    have hsq : ‖((Real.sqrt 2)⁻¹ : ℝ) • (q i - q j)‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt (by norm_num), norm_sub_sq_real, q.orthonormal.1 i, q.orthonormal.1 j,
        q.orthonormal.2 hne]
      norm_num
    nlinarith [norm_nonneg (((Real.sqrt 2)⁻¹ : ℝ) • (q i - q j))]

/-- Exact nonnegative rank-one expansion of any symmetric matrix `A'` sufficiently close to a
symmetric positive-definite matrix `A₀` using `basisDirList`. -/
private lemma exists_nonneg_rep_near {A₀ : Matrix (Fin N) (Fin N) ℝ} (hA₀ : A₀.IsHermitian)
    {lam₀ Lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hN : 0 < N)
    (hlo : ∀ ξ : Fin N → ℝ, lam₀ * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A₀ *ᵥ ξ))
    (hhi : ∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (A₀ *ᵥ ξ) ≤ Lam₀ * (ξ ⬝ᵥ ξ)) :
    ∀ A' : Matrix (Fin N) (Fin N) ℝ, A'.IsHermitian →
      (∀ i j, |(hA₀.eigenvectorBasis i).ofLp ⬝ᵥ ((A' - A₀) *ᵥ (hA₀.eigenvectorBasis j).ofLp)| <
        lam₀ / (4 * (N : ℝ))) →
      ∃ c : Fin (basisDirList hA₀.eigenvectorBasis).length → ℝ,
        (∀ l, 0 ≤ c l ∧ c l ≤ Lam₀ + lam₀) ∧
        A' = ∑ l : Fin (basisDirList hA₀.eigenvectorBasis).length,
          c l • Matrix.vecMulVec ((basisDirList hA₀.eigenvectorBasis)[l]).ofLp
            ((basisDirList hA₀.eigenvectorBasis)[l]).ofLp := by
  classical
  let q := hA₀.eigenvectorBasis
  let μ : Fin N → ℝ := hA₀.eigenvalues
  have hμ_bounds : ∀ i : Fin N, lam₀ ≤ μ i ∧ μ i ≤ Lam₀ := fun i ↦ by
    have heig : μ i = (q i).ofLp ⬝ᵥ (A₀ *ᵥ (q i).ofLp) := by
      simpa [μ, q, RCLike.re_to_real, star_trivial] using hA₀.eigenvalues_eq i
    have hnorm : (q i).ofLp ⬝ᵥ (q i).ofLp = 1 := by
      have h1 := EuclideanSpace.real_norm_sq_eq (q i)
      rw [q.orthonormal.1 i, one_pow] at h1
      simpa [dotProduct, sq] using h1.symm
    rw [heig]
    exact ⟨by simpa [hnorm] using hlo (q i).ofLp, by simpa [hnorm] using hhi (q i).ofLp⟩
  intro A' hA' hnear
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (q i).ofLp ⬝ᵥ ((A' - A₀) *ᵥ (q j).ofLp)
  have hB_symm : ∀ i j, B i j = B j i := fun i j ↦ by
    simp only [B, Matrix.of_apply]
    have hsub : (A' - A₀).IsHermitian := hA'.sub hA₀
    have hAt : (A' - A₀)ᵀ = A' - A₀ := by
      ext a b
      have := congrFun (congrFun hsub a) b
      simpa [Matrix.conjTranspose_apply] using this
    calc (q i).ofLp ⬝ᵥ ((A' - A₀) *ᵥ (q j).ofLp)
        = ((q i).ofLp ᵥ* (A' - A₀)) ⬝ᵥ (q j).ofLp := Matrix.dotProduct_mulVec ..
      _ = ((A' - A₀)ᵀ *ᵥ (q i).ofLp) ⬝ᵥ (q j).ofLp := by rw [Matrix.mulVec_transpose]
      _ = ((A' - A₀) *ᵥ (q i).ofLp) ⬝ᵥ (q j).ofLp := by rw [hAt]
      _ = (q j).ofLp ⬝ᵥ ((A' - A₀) *ᵥ (q i).ofLp) := dotProduct_comm _ _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set α : ℝ := lam₀ / (2 * (N : ℝ))
  have hα_pos : 0 < α := by positivity
  let Mdiag : Matrix (Fin N) (Fin N) ℝ :=
    ∑ i : Fin N, (μ i - ((N : ℝ) - 1) * α + B i i) •
      Matrix.vecMulVec (q i).ofLp (q i).ofLp
  let qPlus (i j : Fin N) : EuclideanSpace ℝ (Fin N) := ((Real.sqrt 2)⁻¹ : ℝ) • (q i + q j)
  let qMinus (i j : Fin N) : EuclideanSpace ℝ (Fin N) := ((Real.sqrt 2)⁻¹ : ℝ) • (q i - q j)
  let Mpair : Matrix (Fin N) (Fin N) ℝ :=
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
      ((α + B i j) • Matrix.vecMulVec (qPlus i j).ofLp (qPlus i j).ofLp +
       (α - B i j) • Matrix.vecMulVec (qMinus i j).ofLp (qMinus i j).ofLp)
  have hA'_eq : A' = Mdiag + Mpair := by
    have hinner_eq : ∀ p r : Fin N,
        (q p).ofLp ⬝ᵥ (A' *ᵥ (q r).ofLp) = (q p).ofLp ⬝ᵥ ((Mdiag + Mpair) *ᵥ (q r).ofLp) := by
      intro p r
      have hq_dot : ∀ a b : Fin N, (q a).ofLp ⬝ᵥ (q b).ofLp = if a = b then 1 else 0 := fun a b ↦ by
        have hin : (q a).ofLp ⬝ᵥ (q b).ofLp = inner ℝ (q b) (q a) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          exact Finset.sum_congr rfl fun k _ ↦ by simp
        rw [hin]
        split_ifs with h
        · subst h; rw [real_inner_self_eq_norm_sq, q.orthonormal.1 a]; norm_num
        · exact q.orthonormal.2 (Ne.symm h)
      have hvec_pair : ∀ (v : EuclideanSpace ℝ (Fin N)),
          (q p).ofLp ⬝ᵥ (Matrix.vecMulVec v.ofLp v.ofLp *ᵥ (q r).ofLp) =
            ((q p).ofLp ⬝ᵥ v.ofLp) * (v.ofLp ⬝ᵥ (q r).ofLp) := fun v ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      have hdiag_val : (q p).ofLp ⬝ᵥ (Mdiag *ᵥ (q r).ofLp) =
          if p = r then μ p - ((N : ℝ) - 1) * α + B p p else 0 := by
        simp only [Mdiag, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul, hvec_pair, hq_dot]
        by_cases hpr : p = r
        · subst hpr
          rw [Finset.sum_eq_single p]
          · simp
          · intro i _ hip; simp [Ne.symm hip]
          · intro hp; exact absurd (Finset.mem_univ p) hp
        · simp only [hpr, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hpi : p = i
          · subst hpi; simp [hpr]
          · simp [hpi]
      have hpair_term : ∀ i j : Fin N, i < j →
          (q p).ofLp ⬝ᵥ (((α + B i j) • Matrix.vecMulVec (qPlus i j).ofLp (qPlus i j).ofLp +
            (α - B i j) • Matrix.vecMulVec (qMinus i j).ofLp (qMinus i j).ofLp) *ᵥ (q r).ofLp) =
          α * ((if p = i then 1 else 0) * (if i = r then 1 else 0) +
               (if p = j then 1 else 0) * (if j = r then 1 else 0)) +
          B i j * ((if p = i then 1 else 0) * (if j = r then 1 else 0) +
                   (if p = j then 1 else 0) * (if i = r then 1 else 0)) := by
        intro i j _
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvec_pair, hvec_pair]
        have hqp : (q p).ofLp ⬝ᵥ (qPlus i j).ofLp =
            (Real.sqrt 2)⁻¹ * ((if p = i then 1 else 0) + (if p = j then 1 else 0)) := by
          simp only [qPlus, WithLp.ofLp_smul, WithLp.ofLp_add, dotProduct_smul, dotProduct_add,
            smul_eq_mul, hq_dot]
        have hprp : (qPlus i j).ofLp ⬝ᵥ (q r).ofLp =
            (Real.sqrt 2)⁻¹ * ((if i = r then 1 else 0) + (if j = r then 1 else 0)) := by
          simp only [qPlus, WithLp.ofLp_smul, WithLp.ofLp_add, smul_dotProduct, add_dotProduct,
            smul_eq_mul, hq_dot]
        have hqm : (q p).ofLp ⬝ᵥ (qMinus i j).ofLp =
            (Real.sqrt 2)⁻¹ * ((if p = i then 1 else 0) - (if p = j then 1 else 0)) := by
          simp only [qMinus, WithLp.ofLp_smul, WithLp.ofLp_sub, dotProduct_smul, dotProduct_sub,
            smul_eq_mul, hq_dot]
        have hprm : (qMinus i j).ofLp ⬝ᵥ (q r).ofLp =
            (Real.sqrt 2)⁻¹ * ((if i = r then 1 else 0) - (if j = r then 1 else 0)) := by
          simp only [qMinus, WithLp.ofLp_smul, WithLp.ofLp_sub, smul_dotProduct, sub_dotProduct,
            smul_eq_mul, hq_dot]
        rw [hqp, hprp, hqm, hprm]
        have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        linear_combination
          (α * ((if p = i then 1 else 0) * (if i = r then 1 else 0) +
                (if p = j then 1 else 0) * (if j = r then 1 else 0)) +
           B i j * ((if p = i then 1 else 0) * (if j = r then 1 else 0) +
                    (if p = j then 1 else 0) * (if i = r then 1 else 0))) * (2 * hsq2)
      have hpair_val : (q p).ofLp ⬝ᵥ (Mpair *ᵥ (q r).ofLp) =
          if p = r then ((N : ℝ) - 1) * α else B p r := by
        simp only [Mpair, Matrix.sum_mulVec, dotProduct_sum]
        have hcongr :
            ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
              (q p).ofLp ⬝ᵥ (((α + B i j) • Matrix.vecMulVec (qPlus i j).ofLp (qPlus i j).ofLp +
                (α - B i j) • Matrix.vecMulVec (qMinus i j).ofLp (qMinus i j).ofLp) *ᵥ
                (q r).ofLp) =
            ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
              (α * ((if p = i then 1 else 0) * (if i = r then 1 else 0) +
                    (if p = j then 1 else 0) * (if j = r then 1 else 0)) +
               B i j * ((if p = i then 1 else 0) * (if j = r then 1 else 0) +
                        (if p = j then 1 else 0) * (if i = r then 1 else 0))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
            hpair_term i j (Finset.mem_filter.mp hj).2
        rw [hcongr]
        by_cases hpr : p = r
        · subst hpr
          simp only [↓reduceIte]
          have hterm : ∀ i : Fin N, ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
              α * ((if p = i then 1 else 0) * (if i = p then 1 else 0) +
                   (if p = j then 1 else 0) * (if j = p then 1 else 0)) +
              B i j * ((if p = i then 1 else 0) * (if j = p then 1 else 0) +
                       (if p = j then 1 else 0) * (if i = p then 1 else 0)) =
              (if i = p then α else 0) + (if j = p then α else 0) := fun i j hj ↦ by
            have hij : i < j := (Finset.mem_filter.mp hj).2
            by_cases hip : i = p
            · subst hip
              have hjp : j ≠ i := ne_of_gt hij
              simp [hjp, Ne.symm hjp]
            · by_cases hjp : j = p
              · subst hjp; simp [hip, Ne.symm hip]
              · simp [hip, Ne.symm hip, hjp, Ne.symm hjp]
          rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hterm i)]
          simp_rw [Finset.sum_add_distrib]
          have h1 : (∑ i : Fin N, ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
              if i = p then α else 0) =
              ((Finset.univ.filter (fun j : Fin N ↦ p < j)).card : ℝ) * α := by
            rw [Finset.sum_eq_single p]
            · simp
            · intro i _ hip; simp [hip]
            · intro hp; exact absurd (Finset.mem_univ p) hp
          have h2 : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
              if j = p then α else 0) =
              ((Finset.univ.filter (fun i : Fin N ↦ i < p)).card : ℝ) * α := by
            have heq : ∀ i : Fin N, (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
                if j = p then α else 0) = if i < p then α else 0 := fun i ↦ by
              by_cases hip : i < p
              · rw [Finset.sum_eq_single p]
                · simp [hip]
                · intro j _ hjp; simp [hjp]
                · intro hp; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hip⟩) hp
              · simp only [hip, ↓reduceIte]
                refine Finset.sum_eq_zero fun j hj ↦ ?_
                have hjp : j ≠ p := fun h ↦ hip (h ▸ (Finset.mem_filter.mp hj).2)
                simp [hjp]
            simp_rw [heq]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [h1, h2, ← add_mul]
          congr 1
          have hcard : (Finset.univ.filter (fun j : Fin N ↦ p < j)).card +
              (Finset.univ.filter (fun i : Fin N ↦ i < p)).card + 1 = N := by
            have hdisj1 : Disjoint (Finset.univ.filter (fun j : Fin N ↦ p < j))
                (Finset.univ.filter (fun i : Fin N ↦ i < p)) :=
              Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ lt_asymm h1 h2
            have hunion : (Finset.univ.filter (fun j : Fin N ↦ p < j)) ∪
                (Finset.univ.filter (fun i : Fin N ↦ i < p)) = Finset.univ.erase p := by
              ext x
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase, and_true]
              exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
            have htot := Finset.card_union_of_disjoint hdisj1
            rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
              Fintype.card_fin] at htot
            omega
          have hcard_r : ((Finset.univ.filter (fun j : Fin N ↦ p < j)).card : ℝ) +
              ((Finset.univ.filter (fun i : Fin N ↦ i < p)).card : ℝ) + 1 = (N : ℝ) := by
            exact_mod_cast hcard
          linarith
        · simp only [hpr, ↓reduceIte]
          rcases lt_or_gt_of_ne hpr with hlt | hgt
          · rw [Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single r]
              · simp [hpr]
              · intro j _ hjr; simp [hpr, hjr]
              · intro hr; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩) hr
            · intro i _ hip
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hij : i < j := (Finset.mem_filter.mp hj).2
              by_cases hjp : j = p
              · subst hjp
                have hir : i ≠ r := ne_of_lt (lt_trans hij hlt)
                simp [Ne.symm hip, hir, hpr]
              · simp [Ne.symm hip, Ne.symm hjp]
            · intro hp; exact absurd (Finset.mem_univ p) hp
          · rw [Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single p]
              · simp [hpr, hB_symm r p]
              · intro j _ hjp; simp [hpr, Ne.symm hjp]
              · intro hp; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hgt⟩) hp
            · intro i _ hir
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hij : i < j := (Finset.mem_filter.mp hj).2
              by_cases hip : i = p
              · subst hip
                have hjr : j ≠ r := ne_of_gt (lt_trans hgt hij)
                simp [hpr, hjr]
              · by_cases hjp : j = p
                · subst hjp; simp [Ne.symm hip, hir, hpr]
                · simp [Ne.symm hip, Ne.symm hjp]
            · intro hr; exact absurd (Finset.mem_univ r) hr
      have hA₀_pr : (q p).ofLp ⬝ᵥ (A₀ *ᵥ (q r).ofLp) = if p = r then μ p else 0 := by
        have hmul : A₀ *ᵥ (q r).ofLp = μ r • (q r).ofLp := by
          simpa [μ, q] using hA₀.mulVec_eigenvectorBasis r
        rw [hmul, dotProduct_smul, smul_eq_mul, hq_dot]
        split_ifs with h
        · subst h; ring
        · ring
      have hA'_pr : (q p).ofLp ⬝ᵥ (A' *ᵥ (q r).ofLp) =
          (if p = r then μ p else 0) + B p r := by
        have hsplit : A' = A₀ + (A' - A₀) := by abel
        conv_lhs => rw [hsplit]
        rw [Matrix.add_mulVec, dotProduct_add, hA₀_pr]
        rfl
      rw [Matrix.add_mulVec, dotProduct_add, hdiag_val, hpair_val, hA'_pr]
      split_ifs with h
      · subst h; ring
      · ring
    let U : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (q j).ofLp i
    have hU_orth : Uᵀ * U = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
      have hin : ∑ k : Fin N, (q i).ofLp k * (q j).ofLp k = inner ℝ (q j) (q i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hin]
      by_cases hij : i = j
      · subst hij; simp [q.orthonormal.1 i]
      · simp [hij, q.orthonormal.2 (Ne.symm hij)]
    have hU_orth' : U * Uᵀ = 1 := by
      have hdet : IsUnit U.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
        have h1 : Uᵀ.det * U.det = 1 := by rw [← Matrix.det_mul, hU_orth, Matrix.det_one]
        rw [h0, mul_zero] at h1; exact zero_ne_one h1
      rw [← Matrix.inv_eq_left_inv hU_orth]
      exact Matrix.mul_nonsing_inv U hdet
    have hconj : Uᵀ * A' * U = Uᵀ * (Mdiag + Mpair) * U := by
      refine Matrix.ext fun p r ↦ ?_
      have hcalc : ∀ X : Matrix (Fin N) (Fin N) ℝ,
          (Uᵀ * X * U) p r = (q p).ofLp ⬝ᵥ (X *ᵥ (q r).ofLp) := fun X ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, dotProduct,
          Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hcalc, hcalc]
      exact hinner_eq p r
    calc A' = (U * Uᵀ) * A' * (U * Uᵀ) := by rw [hU_orth', Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * A' * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Uᵀ * (Mdiag + Mpair) * U) * Uᵀ := by rw [hconj]
      _ = (U * Uᵀ) * (Mdiag + Mpair) * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = Mdiag + Mpair := by rw [hU_orth', Matrix.one_mul, Matrix.mul_one]
  let cDiag : List ℝ := (List.finRange N).map fun i ↦ μ i - ((N : ℝ) - 1) * α + B i i
  let cPair : List ℝ := (List.finRange N).flatMap fun i ↦
    ((List.finRange N).filter fun j ↦ i < j).flatMap fun j ↦ [α + B i j, α - B i j]
  let cList : List ℝ := cDiag ++ cPair
  have hlen_diag : cDiag.length = ((List.finRange N).map fun i ↦ q i).length := by
    simp [cDiag]
  have hlen_pair : cPair.length =
      (((List.finRange N).flatMap fun i ↦
        ((List.finRange N).filter fun j ↦ i < j).flatMap fun j ↦
          [qPlus i j, qMinus i j])).length := by
    simp [cPair, List.length_flatMap]
  have hlen : cList.length = (basisDirList q).length := by
    change (cDiag ++ cPair).length = _
    rw [List.length_append, basisDirList, List.length_append, hlen_diag, hlen_pair]
  have hsum_zip : ∀ (cs : List ℝ) (vs : List (EuclideanSpace ℝ (Fin N)))
      (hl : cs.length = vs.length),
      (∑ l : Fin vs.length, cs[l.1]'(by omega) • Matrix.vecMulVec (vs[l]).ofLp (vs[l]).ofLp) =
      (List.zipWith (fun c v ↦ c • Matrix.vecMulVec v.ofLp v.ofLp) cs vs).sum := by
    intro cs vs hl
    induction cs generalizing vs with
    | nil =>
      cases vs with
      | nil => simp
      | cons _ _ => simp at hl
    | cons a cs ih =>
      cases vs with
      | nil => simp at hl
      | cons v vs =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        rw [List.zipWith_cons_cons, List.sum_cons]
        have hstep : (∑ l : Fin (v :: vs).length,
            (a :: cs)[l.1]'(by simp only [List.length_cons]; omega) •
              Matrix.vecMulVec ((v :: vs)[l]).ofLp ((v :: vs)[l]).ofLp) =
            a • Matrix.vecMulVec v.ofLp v.ofLp +
            ∑ l : Fin vs.length, cs[l.1]'(by omega) •
              Matrix.vecMulVec (vs[l]).ofLp (vs[l]).ofLp := by
          exact Fin.sum_univ_succ (f := fun l : Fin (vs.length + 1) ↦
            (a :: cs)[l.1]'(by simp only [List.length_cons]; omega) •
              Matrix.vecMulVec ((v :: vs)[l]).ofLp ((v :: vs)[l]).ofLp)
        rw [hstep, ih vs hl]
  have hzip_diag : (List.zipWith (fun c v ↦ c • Matrix.vecMulVec v.ofLp v.ofLp)
      cDiag ((List.finRange N).map fun i ↦ q i)).sum = Mdiag := by
    have hmap : ∀ L : List (Fin N),
        List.zipWith (fun c v ↦ c • Matrix.vecMulVec v.ofLp v.ofLp)
          (L.map fun i ↦ μ i - ((N : ℝ) - 1) * α + B i i) (L.map fun i ↦ q i) =
        L.map fun i ↦
          (μ i - ((N : ℝ) - 1) * α + B i i) • Matrix.vecMulVec (q i).ofLp (q i).ofLp := by
      intro L
      induction L with
      | nil => simp
      | cons i L ih => simp [ih]
    rw [hmap (List.finRange N), ← Fin.sum_univ_def]
  have hzip_pair : (List.zipWith (fun c v ↦ c • Matrix.vecMulVec v.ofLp v.ofLp)
      cPair ((List.finRange N).flatMap fun i ↦
        ((List.finRange N).filter fun j ↦ i < j).flatMap fun j ↦
          [qPlus i j, qMinus i j])).sum = Mpair := by
    have haux_j : ∀ (i : Fin N) (L : List (Fin N)),
        (List.zipWith (fun c v ↦ c • Matrix.vecMulVec v.ofLp v.ofLp)
          (L.flatMap fun j ↦ [α + B i j, α - B i j])
          (L.flatMap fun j ↦ [qPlus i j, qMinus i j])).sum =
        (L.map fun j ↦
          (α + B i j) • Matrix.vecMulVec (qPlus i j).ofLp (qPlus i j).ofLp +
          (α - B i j) • Matrix.vecMulVec (qMinus i j).ofLp (qMinus i j).ofLp).sum := by
      intro i L
      induction L with
      | nil => simp
      | cons j L ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.zipWith_cons_cons,
          List.sum_cons, List.map_cons, ih, add_assoc]
    have haux_i : ∀ (L : List (Fin N)),
        (List.zipWith (fun c v ↦ c • Matrix.vecMulVec v.ofLp v.ofLp)
          (L.flatMap fun i ↦ ((List.finRange N).filter fun j ↦ i < j).flatMap fun j ↦
            [α + B i j, α - B i j])
          (L.flatMap fun i ↦ ((List.finRange N).filter fun j ↦ i < j).flatMap fun j ↦
            [qPlus i j, qMinus i j])).sum =
        (L.map fun i ↦
          (((List.finRange N).filter fun j ↦ i < j).map fun j ↦
            (α + B i j) • Matrix.vecMulVec (qPlus i j).ofLp (qPlus i j).ofLp +
            (α - B i j) • Matrix.vecMulVec (qMinus i j).ofLp (qMinus i j).ofLp).sum).sum := by
      intro L
      induction L with
      | nil => simp
      | cons i L ih =>
        have hl1 : (((List.finRange N).filter fun j ↦ i < j).flatMap fun j ↦
            [α + B i j, α - B i j]).length =
            (((List.finRange N).filter fun j ↦ i < j).flatMap fun j ↦
              [qPlus i j, qMinus i j]).length := by
          simp [List.length_flatMap]
        rw [List.flatMap_cons, List.flatMap_cons, List.zipWith_append hl1, List.sum_append,
          haux_j, ih, List.map_cons, List.sum_cons]
    have hlist_filter_sum : ∀ (p : Fin N → Bool) (f : Fin N → Matrix (Fin N) (Fin N) ℝ)
        (L : List (Fin N)),
        ((L.filter p).map f).sum = (L.map fun x ↦ if p x then f x else 0).sum := by
      intro p f L
      induction L with
      | nil => simp
      | cons x L ih =>
        cases hpx : p x <;> simp [hpx, ih]
    rw [haux_i (List.finRange N), ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlist_filter_sum (fun j ↦ decide (i < j)), ← Fin.sum_univ_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  refine ⟨fun l ↦ cList[l.1]'(by rw [hlen]; exact l.2), fun l ↦ ?_, ?_⟩
  · dsimp only
    set val : ℝ := cList[l.1]'(by rw [hlen]; exact l.2)
    have hmem : val ∈ cList := List.getElem_mem _
    simp only [cList, cDiag, cPair, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with ⟨i, hi⟩ | ⟨i, j, _, hj | hj⟩
    · rw [← hi]
      have hBii_abs := abs_lt.mp (hnear i i)
      have h1 : ((N : ℝ) - 1) * α ≤ lam₀ / 2 := by
        dsimp only [α]
        have hle1 : (N : ℝ) - 1 ≤ N := by linarith
        have := mul_le_mul_of_nonneg_right hle1 hα_pos.le
        have hcalc : (N : ℝ) * (lam₀ / (2 * (N : ℝ))) = lam₀ / 2 := by field_simp [hN_pos.ne']
        linarith
      have h2 : lam₀ / (4 * (N : ℝ)) ≤ lam₀ / 4 := by
        have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        exact div_le_div_of_nonneg_left hlam₀.le (by positivity) (by linarith)
      have h3 : 0 ≤ ((N : ℝ) - 1) * α :=
        mul_nonneg (by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith) hα_pos.le
      simp only [B, q, Matrix.of_apply] at *
      exact ⟨by linarith [(hμ_bounds i).1], by linarith [(hμ_bounds i).2]⟩
    · rw [hj]
      have hBij := abs_lt.mp (hnear i j)
      have hα_le : α ≤ lam₀ / 2 := by
        have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        exact div_le_div_of_nonneg_left hlam₀.le (by positivity) (by linarith)
      have hLam_nn : 0 ≤ Lam₀ := by have h0 := hμ_bounds ⟨0, hN⟩; linarith
      have hhalf : lam₀ / (4 * (N : ℝ)) = (lam₀ / (2 * (N : ℝ))) / 2 := by ring
      simp only [α, B, q, Matrix.of_apply] at *
      exact ⟨by linarith, by linarith⟩
    · rw [hj]
      have hBij := abs_lt.mp (hnear i j)
      have hα_le : α ≤ lam₀ / 2 := by
        have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        exact div_le_div_of_nonneg_left hlam₀.le (by positivity) (by linarith)
      have hLam_nn : 0 ≤ Lam₀ := by have h0 := hμ_bounds ⟨0, hN⟩; linarith
      have hhalf : lam₀ / (4 * (N : ℝ)) = (lam₀ / (2 * (N : ℝ))) / 2 := by ring
      simp only [α, B, q, Matrix.of_apply] at *
      exact ⟨by linarith, by linarith⟩
  · rw [hsum_zip cList (basisDirList q) hlen]
    change A' = (List.zipWith
      (fun (c : ℝ) (v : EuclideanSpace ℝ (Fin N)) ↦ c • Matrix.vecMulVec v.ofLp v.ofLp)
      (cDiag ++ cPair) _).sum
    rw [basisDirList, List.zipWith_append hlen_diag, List.sum_append, hzip_diag, hzip_pair]
    exact hA'_eq

/-- **Gilbarg–Trudinger Lemma 17.13**: given $N \ge 1$ and $0 < \lambda \le \Lambda$, there exists
a finite family of unit vectors $\gamma_1, \dots, \gamma_M \in \mathbb{R}^N$ ($M \ge 1$) and
constants $0 < \beta_* \le \beta^*$ such that:
1. Every symmetric matrix $H$ satisfying $|\gamma_\ell^\top H \gamma_\ell| \le B$ for all $\ell$
   has all entries $|H_{ij}| \le B$;
2. Every symmetric matrix $A$ satisfying $\lambda \|\xi\|^2 \le \xi^\top A \xi \le \Lambda
   \|\xi\|^2$ admits coefficients $\beta_\ell \in [\beta_*, \beta^*]$ with
   $\mathrm{tr}(A H) = \sum_{\ell=1}^M \beta_\ell \gamma_\ell^\top H \gamma_\ell$ for all
   matrices $H$. -/
theorem exists_unitVec_rankOne_rep (N : ℕ) (hN : 0 < N) {lam Lam : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ Lam) :
    ∃ (M : ℕ) (γ : Fin M → EuclideanSpace ℝ (Fin N)) (β₀ β₁ : ℝ),
      0 < M ∧ 0 < β₀ ∧ β₀ ≤ β₁ ∧
      (∀ l, ‖γ l‖ = 1) ∧
      (∀ (H : Matrix (Fin N) (Fin N) ℝ) (B : ℝ), H.IsHermitian →
        (∀ l, |(γ l).ofLp ⬝ᵥ (H *ᵥ (γ l).ofLp)| ≤ B) → ∀ i j, |H i j| ≤ B) ∧
      (∀ A : Matrix (Fin N) (Fin N) ℝ, A.IsHermitian →
        (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) →
        (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)) →
        ∃ β : Fin M → ℝ, (∀ l, β₀ ≤ β l ∧ β l ≤ β₁) ∧
          ∀ H : Matrix (Fin N) (Fin N) ℝ,
            (A * H).trace = ∑ l, β l * ((γ l).ofLp ⬝ᵥ (H *ᵥ (γ l).ofLp))) := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set lam' : ℝ := lam / 2
  have hlam' : 0 < lam' := by positivity
  let S' : Set (Matrix (Fin N) (Fin N) ℝ) :=
    {A | A.IsHermitian ∧ (∀ ξ : Fin N → ℝ, lam' * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) ∧
      (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ))}
  have hS'_closed : IsClosed S' := by
    have h1 : IsClosed {A : Matrix (Fin N) (Fin N) ℝ | A.IsHermitian} := by
      have : {A : Matrix (Fin N) (Fin N) ℝ | A.IsHermitian} =
          ⋂ i : Fin N, ⋂ j : Fin N, {A | A j i = A i j} := by
        ext A
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h i j
          have := congrFun (congrFun h i) j
          simpa [Matrix.conjTranspose_apply] using this
        · intro h
          ext i j
          simpa [Matrix.conjTranspose_apply] using h i j
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq ((continuous_apply i).comp (continuous_apply j))
          ((continuous_apply j).comp (continuous_apply i))
    have hq_cont : ∀ ξ : Fin N → ℝ,
        Continuous (fun A : Matrix (Fin N) (Fin N) ℝ ↦ ξ ⬝ᵥ (A *ᵥ ξ)) := fun ξ ↦ by
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
      refine continuous_finsetSum _ fun j _ ↦ ?_
      have hent : Continuous fun A : Matrix (Fin N) (Fin N) ℝ ↦ A i j :=
        (continuous_apply j).comp (continuous_apply i)
      exact hent.mul continuous_const
    have h2 : IsClosed {A : Matrix (Fin N) (Fin N) ℝ |
        ∀ ξ : Fin N → ℝ, lam' * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)} := by
      have : {A : Matrix (Fin N) (Fin N) ℝ |
          ∀ ξ : Fin N → ℝ, lam' * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)} =
          ⋂ ξ : Fin N → ℝ, {A | lam' * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)} := by ext A; simp
      rw [this]
      exact isClosed_iInter fun ξ ↦ isClosed_le continuous_const (hq_cont ξ)
    have h3 : IsClosed {A : Matrix (Fin N) (Fin N) ℝ |
        ∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)} := by
      have : {A : Matrix (Fin N) (Fin N) ℝ |
          ∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)} =
          ⋂ ξ : Fin N → ℝ, {A | ξ ⬝ᵥ (A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)} := by ext A; simp
      rw [this]
      exact isClosed_iInter fun ξ ↦ isClosed_le (hq_cont ξ) continuous_const
    exact h1.inter (h2.inter h3)
  have hS'_sub : S' ⊆ Set.pi Set.univ fun _ : Fin N ↦ Set.pi Set.univ fun _ : Fin N ↦
      Set.Icc (-Lam) Lam := by
    intro A hA i _ j _
    have habs := abs_dotProduct_mulVec_le_of_isHermitian hA.1 (hlam.le.trans hle)
      (fun ξ ↦ (mul_nonneg hlam'.le (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (ξ k))).trans
        (hA.2.1 ξ))
      hA.2.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hentry : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
        (A *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) = A i j := by
      simp [dotProduct, Matrix.mulVec]
    have hni : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    have hnj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    rw [hentry, hni, hnj, mul_one, mul_one] at habs
    exact abs_le.mp habs
  have hS'_comp : IsCompact S' :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hS'_closed hS'_sub
  set r₀ : ℝ := lam' / (4 * (N : ℝ) * (N : ℝ) ^ 2)
  have hr₀ : 0 < r₀ := by positivity
  let U : Matrix (Fin N) (Fin N) ℝ → Set (Matrix (Fin N) (Fin N) ℝ) :=
    fun A₀ ↦ {A' | ∀ i j, |A' i j - A₀ i j| < r₀}
  have hUo : ∀ A₀ ∈ S', IsOpen (U A₀) := fun A₀ _ ↦ by
    have : U A₀ = ⋂ i : Fin N, ⋂ j : Fin N, {A' | |A' i j - A₀ i j| < r₀} := by ext A'; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    have hent : Continuous fun A' : Matrix (Fin N) (Fin N) ℝ ↦ A' i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact isOpen_lt ((hent.sub continuous_const).abs) continuous_const
  have hUcov : S' ⊆ ⋃ A₀ ∈ S', U A₀ := fun A₀ hA₀ ↦
    Set.mem_biUnion hA₀ fun i j ↦ by simpa using hr₀
  obtain ⟨Fset, hFsub, hFfin, hFcov⟩ := hS'_comp.elim_finite_subcover_image hUo hUcov
  let flist : List (Matrix (Fin N) (Fin N) ℝ) := hFfin.toFinset.toList
  let stdDirs : List (EuclideanSpace ℝ (Fin N)) :=
    basisDirList (EuclideanSpace.basisFun (Fin N) ℝ)
  let coverDirs : List (EuclideanSpace ℝ (Fin N)) :=
    flist.flatMap fun A₀ ↦
      if h : A₀ ∈ S' then basisDirList h.1.eigenvectorBasis else []
  let allDirs : List (EuclideanSpace ℝ (Fin N)) := stdDirs ++ coverDirs
  have hM_pos : 0 < allDirs.length := by
    have hstd_pos : 0 < stdDirs.length := by
      simp only [stdDirs, basisDirList, List.length_append, List.length_map, List.length_finRange]
      omega
    simp only [allDirs, List.length_append]
    omega
  set M : ℕ := allDirs.length
  let γ : Fin M → EuclideanSpace ℝ (Fin N) := fun l ↦ allDirs[l]
  have hγ_norm : ∀ l : Fin M, ‖γ l‖ = 1 := fun l ↦ by
    have hmem : γ l ∈ allDirs := List.getElem_mem _
    simp only [allDirs, coverDirs, List.mem_append, List.mem_flatMap] at hmem
    rcases hmem with hstd | ⟨A₀, _, hA⟩
    · exact norm_mem_basisDirList (EuclideanSpace.basisFun (Fin N) ℝ) hstd
    · split_ifs at hA with hS
      · exact norm_mem_basisDirList hS.1.eigenvectorBasis hA
      · simp at hA
  set δ : ℝ := lam / (2 * (M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨M, γ, δ, Lam + lam' + δ, hM_pos, hδ_pos, by linarith, hγ_norm, ?_, ?_⟩
  · intro H B hH hB i j
    have hstd_bound : ∀ v ∈ stdDirs, |v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)| ≤ B := fun v hv ↦ by
      have hall : v ∈ allDirs := List.mem_append_left coverDirs hv
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hall
      exact hB ⟨idx, hidx⟩
    have hei : EuclideanSpace.single i (1 : ℝ) ∈ stdDirs := by
      simp only [stdDirs, basisDirList, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      left; exact ⟨i, by ext k; simp [EuclideanSpace.basisFun_apply]⟩
    by_cases hij : i = j
    · subst hij
      have hval := hstd_bound _ hei
      have hentry : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
          (H *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) = H i i := by
        simp [dotProduct, Matrix.mulVec]
      rwa [hentry] at hval
    · have hpair_bound : ∀ p r : Fin N, p < r → |H p r| ≤ B := fun p r hpr ↦ by
        let vp : EuclideanSpace ℝ (Fin N) :=
          ((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single p 1 + EuclideanSpace.single r 1)
        let vm : EuclideanSpace ℝ (Fin N) :=
          ((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single p 1 - EuclideanSpace.single r 1)
        have hvp_mem : vp ∈ stdDirs := by
          simp only [stdDirs, basisDirList, List.mem_append, List.mem_flatMap, List.mem_finRange,
            true_and, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
            or_false]
          right; refine ⟨p, r, hpr, Or.inl ?_⟩
          ext k; simp [vp, EuclideanSpace.basisFun_apply]
        have hvm_mem : vm ∈ stdDirs := by
          simp only [stdDirs, basisDirList, List.mem_append, List.mem_flatMap, List.mem_finRange,
            true_and, List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
            or_false]
          right; refine ⟨p, r, hpr, Or.inr ?_⟩
          ext k; simp [vm, EuclideanSpace.basisFun_apply]
        have hH_symm : H r p = H p r := by
          have := congrFun (congrFun hH p) r
          simpa [Matrix.conjTranspose_apply] using this
        have hdiff : (vp.ofLp ⬝ᵥ (H *ᵥ vp.ofLp) - vm.ofLp ⬝ᵥ (H *ᵥ vm.ofLp)) / 2 = H p r := by
          have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
          have hv_quad : ∀ s : ℝ,
              (((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single p (1 : ℝ) +
                s • EuclideanSpace.single r 1)).ofLp ⬝ᵥ
              (H *ᵥ (((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single p (1 : ℝ) +
                s • EuclideanSpace.single r 1)).ofLp) =
              (2 : ℝ)⁻¹ * (H p p + s * H p r + s * H r p + s * s * H r r) := fun s ↦ by
            simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul, Matrix.mulVec_add,
              dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct, smul_eq_mul]
            have hed : ∀ a b : Fin N,
                (EuclideanSpace.single a (1 : ℝ)).ofLp ⬝ᵥ
                  (H *ᵥ (EuclideanSpace.single b (1 : ℝ)).ofLp) = H a b := fun a b ↦ by
              simp [dotProduct, Matrix.mulVec]
            rw [hed, hed, hed, hed]
            linear_combination (H p p + s * H p r + s * H r p + s * s * H r r) * hsq2
          have hp1 := hv_quad 1
          have hm1 := hv_quad (-1)
          have hvp_eq : vp = ((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single p (1 : ℝ) +
              (1 : ℝ) • EuclideanSpace.single r 1) := by simp [vp]
          have hvm_eq : vm = ((Real.sqrt 2)⁻¹ : ℝ) • (EuclideanSpace.single p (1 : ℝ) +
              (-1 : ℝ) • EuclideanSpace.single r 1) := by
            simp [vm, sub_eq_add_neg]
          rw [hvp_eq, hvm_eq, hp1, hm1, hH_symm]
          ring
        rw [← hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri := abs_sub (vp.ofLp ⬝ᵥ (H *ᵥ vp.ofLp)) (vm.ofLp ⬝ᵥ (H *ᵥ vm.ofLp))
        linarith [hstd_bound vp hvp_mem, hstd_bound vm hvm_mem]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair_bound i j hlt
      · have hH_symm : H i j = H j i := by
          have := congrFun (congrFun hH j) i
          simpa [Matrix.conjTranspose_apply] using this
        rw [hH_symm]
        exact hpair_bound j i hgt
  · intro A hA hAlo hAhi
    let P : Matrix (Fin N) (Fin N) ℝ :=
      δ • ∑ l : Fin M, Matrix.vecMulVec (γ l).ofLp (γ l).ofLp
    have hP_symm : P.IsHermitian := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [P, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have hP_quad : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (P *ᵥ ξ) ∧ ξ ⬝ᵥ (P *ᵥ ξ) ≤ (lam / 2) * (ξ ⬝ᵥ ξ) := by
      intro ξ
      have hexp : ξ ⬝ᵥ (P *ᵥ ξ) = δ * ∑ l : Fin M, ((γ l).ofLp ⬝ᵥ ξ) ^ 2 := by
        simp only [P, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum,
          smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sq]
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      refine ⟨mul_nonneg hδ_pos.le (Finset.sum_nonneg fun l _ ↦ sq_nonneg _), ?_⟩
      have hterm : ∀ l : Fin M, ((γ l).ofLp ⬝ᵥ ξ) ^ 2 ≤ ξ ⬝ᵥ ξ := fun l ↦ by
        let ξE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ξ
        have hin : (γ l).ofLp ⬝ᵥ ξ = inner ℝ ξE (γ l) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [ξE]
        have hcs : |inner ℝ ξE (γ l)| ≤ ‖ξE‖ * ‖γ l‖ := abs_real_inner_le_norm ξE (γ l)
        rw [hγ_norm l, mul_one] at hcs
        have hsq : ((γ l).ofLp ⬝ᵥ ξ) ^ 2 ≤ ‖ξE‖ ^ 2 := by
          rw [hin, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        have hξ_sq : ‖ξE‖ ^ 2 = ξ ⬝ᵥ ξ := by
          simpa [ξE, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq ξE
        rwa [← hξ_sq]
      calc δ * ∑ l : Fin M, ((γ l).ofLp ⬝ᵥ ξ) ^ 2
          ≤ δ * ∑ _l : Fin M, (ξ ⬝ᵥ ξ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hterm l) hδ_pos.le
        _ = δ * ((M : ℝ) * (ξ ⬝ᵥ ξ)) := by simp
        _ = (lam / 2) * (ξ ⬝ᵥ ξ) := by
            have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
            dsimp only [δ]; field_simp [hMne]
    let Ash : Matrix (Fin N) (Fin N) ℝ := A - P
    have hAsh_mem : Ash ∈ S' := by
      refine ⟨hA.sub hP_symm, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
      · rw [Matrix.sub_mulVec, dotProduct_sub]
        dsimp only [lam']
        linarith [hAlo ξ, (hP_quad ξ).2]
      · rw [Matrix.sub_mulVec, dotProduct_sub]
        linarith [hAhi ξ, (hP_quad ξ).1]
    have hcov := hFcov hAsh_mem
    rw [Set.mem_iUnion₂] at hcov
    rcases hcov with ⟨A₀, hA₀F, hAshU⟩
    have hA₀S' : A₀ ∈ S' := hFsub hA₀F
    have hA₀_flist : A₀ ∈ flist := Finset.mem_toList.mpr (hFfin.mem_toFinset.mpr hA₀F)
    have hnear : ∀ i j : Fin N,
        |(hA₀S'.1.eigenvectorBasis i).ofLp ⬝ᵥ
          ((Ash - A₀) *ᵥ (hA₀S'.1.eigenvectorBasis j).ofLp)| < lam' / (4 * (N : ℝ)) := by
      intro i j
      set qi := hA₀S'.1.eigenvectorBasis i
      set qj := hA₀S'.1.eigenvectorBasis j
      have hcoord : ∀ (v : EuclideanSpace ℝ (Fin N)) (k : Fin N), ‖v‖ = 1 → |v.ofLp k| ≤ 1 := by
        intro v k hv
        have := PiLp.norm_apply_le v k
        rwa [Real.norm_eq_abs, hv] at this
      have hqi := fun k ↦ hcoord qi k (hA₀S'.1.eigenvectorBasis.orthonormal.1 i)
      have hqj := fun k ↦ hcoord qj k (hA₀S'.1.eigenvectorBasis.orthonormal.1 j)
      have hsum_le : |qi.ofLp ⬝ᵥ ((Ash - A₀) *ᵥ qj.ofLp)| ≤
          ∑ a : Fin N, ∑ b : Fin N, |Ash a b - A₀ a b| := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.sub_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
        rw [abs_mul, abs_mul]
        calc |qi.ofLp a| * (|Ash a b - A₀ a b| * |qj.ofLp b|)
            ≤ 1 * (|Ash a b - A₀ a b| * 1) := by
              gcongr
              · exact hqi a
              · exact hqj b
          _ = |Ash a b - A₀ a b| := by ring
      have hlt : ∑ a : Fin N, ∑ b : Fin N, |Ash a b - A₀ a b| <
          ∑ _a : Fin N, ∑ _b : Fin N, r₀ := by
        have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        refine Finset.sum_lt_sum_of_nonempty hne fun a _ ↦
          Finset.sum_lt_sum_of_nonempty hne fun b _ ↦ hAshU a b
      have hconst : ∑ _a : Fin N, ∑ _b : Fin N, r₀ = lam' / (4 * (N : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r₀]
        field_simp [hN_pos.ne']
      linarith
    obtain ⟨c, hc_bounds, hAsh_rep⟩ := exists_nonneg_rep_near hA₀S'.1 hlam' hN hA₀S'.2.1 hA₀S'.2.2
      Ash hAsh_mem.1 hnear
    obtain ⟨L₁, L₂, hflist_split⟩ := List.append_of_mem hA₀_flist
    let block := basisDirList hA₀S'.1.eigenvectorBasis
    let pref : List (EuclideanSpace ℝ (Fin N)) := stdDirs ++
      L₁.flatMap (fun X ↦ if h : X ∈ S' then basisDirList h.1.eigenvectorBasis else [])
    let suff : List (EuclideanSpace ℝ (Fin N)) :=
      L₂.flatMap (fun X ↦ if h : X ∈ S' then basisDirList h.1.eigenvectorBasis else [])
    have hall_split : allDirs = pref ++ block ++ suff := by
      simp only [allDirs, coverDirs, hflist_split, List.flatMap_append, List.flatMap_cons,
        hA₀S', dite_true, pref, block, suff, List.append_assoc]
    have hM_eq : M = pref.length + block.length + suff.length := by
      simp only [M, hall_split, List.length_append]
    have hblen : block.length = (basisDirList hA₀S'.1.eigenvectorBasis).length := rfl
    let β : Fin M → ℝ := fun l ↦
      δ + if h : pref.length ≤ l.1 ∧ l.1 < pref.length + block.length then
        c ⟨l.1 - pref.length, by omega⟩
      else 0
    refine ⟨β, fun l ↦ ?_, fun H ↦ ?_⟩
    · dsimp only [β]
      split_ifs with h
      · have hcb := hc_bounds ⟨l.1 - pref.length, by omega⟩
        exact ⟨by linarith, by linarith⟩
      · have hLam_nn : 0 ≤ Lam := hlam.le.trans hle
        exact ⟨by linarith, by linarith⟩
    · have hA_decomp : A = ∑ l : Fin M, β l • Matrix.vecMulVec (γ l).ofLp (γ l).ofLp := by
        have hsum_add : ∑ l : Fin M, β l • Matrix.vecMulVec (γ l).ofLp (γ l).ofLp =
            P + ∑ l : Fin M,
              (if h : pref.length ≤ l.1 ∧ l.1 < pref.length + block.length then
                c ⟨l.1 - pref.length, by omega⟩ else 0) •
              Matrix.vecMulVec (γ l).ofLp (γ l).ofLp := by
          simp only [β, add_smul, Finset.sum_add_distrib, P, Finset.smul_sum]
        rw [hsum_add]
        have hblock_sum : ∑ l : Fin M,
            (if h : pref.length ≤ l.1 ∧ l.1 < pref.length + block.length then
              c ⟨l.1 - pref.length, by omega⟩ else 0) •
            Matrix.vecMulVec (γ l).ofLp (γ l).ofLp = Ash := by
          rw [hAsh_rep]
          have hfilt_eq : ∑ l : Fin M,
              (if h : pref.length ≤ l.1 ∧ l.1 < pref.length + block.length then
                c ⟨l.1 - pref.length, by omega⟩ else 0) •
              Matrix.vecMulVec (γ l).ofLp (γ l).ofLp =
              ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦
                  pref.length ≤ l.1 ∧ l.1 < pref.length + block.length),
                (if h : pref.length ≤ l.1 ∧ l.1 < pref.length + block.length then
                  c ⟨l.1 - pref.length, by omega⟩ else 0) •
                Matrix.vecMulVec (γ l).ofLp (γ l).ofLp := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            split_ifs <;> simp
          rw [hfilt_eq]
          symm
          refine Finset.sum_bij
            (fun (k : Fin block.length) _ ↦ (⟨pref.length + k.1, by have := k.2; omega⟩ : Fin M))
            (fun k _ ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; have := k.2; omega⟩)
            (fun k₁ _ k₂ _ heq ↦ by ext; have := congrArg Fin.val heq; dsimp only at this; omega)
            (fun l hl ↦ by
              have hlt := (Finset.mem_filter.mp hl).2
              exact ⟨⟨l.1 - pref.length, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
            (fun k _ ↦ ?_)
          have hk := k.2
          have hcond : pref.length ≤ pref.length + k.1 ∧
              pref.length + k.1 < pref.length + block.length := ⟨by omega, by omega⟩
          simp only [hcond, and_self, ↓reduceDIte]
          have hsub : (⟨pref.length + k.1 - pref.length, by omega⟩ : Fin block.length) = k := by
            ext; simp
          rw [hsub]
          have hget : γ ⟨pref.length + k.1, by omega⟩ = block[k] := by
            change allDirs[pref.length + k.1]'(by omega) = block[k.1]'k.2
            have h1 : allDirs[pref.length + k.1]'(by omega) =
                (pref ++ block ++ suff)[pref.length + k.1]'(by rw [← hall_split]; omega) := by
              congr 1
            rw [h1, List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_right (by omega)]
            simp
          rw [hget]
        rw [hblock_sum]
        simp [Ash]
      rw [hA_decomp, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_vecMulVec_mul]

end MatrixRep

end TauCeti.PDE
