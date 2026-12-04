module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.Roots

/-!
# Homogeneous Veronese Maps, Quadrics, and Linear Pullbacks

Defines the degree-`r` homogeneous and affine Veronese maps, homogeneous quadratic forms
`Quadric k r := Sym2 (Fin (r + 1)) → k`, evaluation on vectors, the `2 * r + 1` sampling
criterion for quadrics vanishing along a rational normal curve, the kernel subspace
`curveQuadricKer`, and the contravariant linear pullback action `pullbackQuadric` /
`pullbackQuadricEquiv`.

## Main declarations

* `AlgebraicGeometry.veroneseHom`, `AlgebraicGeometry.veroneseVec`: degree-`r` homogeneous and
  affine Veronese vectors.
* `AlgebraicGeometry.Quadric`, `AlgebraicGeometry.quadricEvalVec`,
  `AlgebraicGeometry.evalQuadric`: homogeneous quadrics and their evaluation.
* `AlgebraicGeometry.evalQuadric_curve_eq_zero_of_samples`,
  `AlgebraicGeometry.evalQuadric_curve_eq_zero_of_samples_snd`: vanishing of a quadric along
  a degree-`r` Veronese curve from `2 * r + 1` distinct affine sample points.
* `AlgebraicGeometry.curveQuadricKer`: subspace of quadrics vanishing on a Veronese curve.
* `AlgebraicGeometry.pullbackQuadricCoeff`, `AlgebraicGeometry.pullbackQuadric`,
  `AlgebraicGeometry.pullbackQuadricEquiv`: linear pullback of quadrics along coordinate
  transformations.
* `AlgebraicGeometry.exists_ne_zero_mem_curveQuadricKer_two`,
  `AlgebraicGeometry.exists_notMem_curveQuadricKer_two`: positive and negative witnesses for
  `curveQuadricKer` on `ℚ` at `r = 2`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section VeroneseQuadric

/-- The homogeneous degree-`r` Veronese vector `(u^r, u^(r-1) v, ..., v^r)`. -/
def veroneseHom {R : Type*} [CommSemiring R] (r : ℕ) (u v : R) : Fin (r + 1) → R :=
  fun m ↦ u ^ (r - m.val) * v ^ m.val

/-- Coordinate formula for the degree-`r` homogeneous Veronese vector `veroneseHom`. -/
theorem veroneseHom_apply {R : Type*} [CommSemiring R] (r : ℕ) (u v : R) (m : Fin (r + 1)) :
    veroneseHom r u v m = u ^ (r - m.val) * v ^ m.val :=
  rfl

/-- The affine Veronese vector `(1, t, t^2, ..., t^r)`. -/
def veroneseVec {R : Type*} [CommSemiring R] (r : ℕ) (t : R) : Fin (r + 1) → R :=
  veroneseHom r 1 t

/-- Coordinate formula for the degree-`r` affine Veronese vector `veroneseVec`. -/
@[simp]
theorem veroneseVec_apply {R : Type*} [CommSemiring R] (r : ℕ) (t : R) (m : Fin (r + 1)) :
    veroneseVec r t m = t ^ m.val := by
  simp [veroneseVec, veroneseHom]

/-- Scaling homogeneity of the degree-`r` Veronese vector. -/
theorem veroneseHom_smul {R : Type*} [CommSemiring R] (r : ℕ) (c u v : R) :
    veroneseHom r (c * u) (c * v) = c ^ r • veroneseHom r u v := by
  ext m
  simp only [veroneseHom, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hm : r - m.val + m.val = r := Nat.sub_add_cancel (Nat.le_of_lt_succ m.isLt)
  calc
    c ^ (r - m.val) * u ^ (r - m.val) * (c ^ m.val * v ^ m.val)
        = (c ^ (r - m.val) * c ^ m.val) * (u ^ (r - m.val) * v ^ m.val) := by ring
    _ = c ^ r * (u ^ (r - m.val) * v ^ m.val) := by rw [← pow_add, hm]

/-- Ring-homomorphism compatibility of the homogeneous Veronese vector. -/
theorem veroneseHom_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (r : ℕ) (u v : R) (m : Fin (r + 1)) :
    f (veroneseHom r u v m) = veroneseHom r (f u) (f v) m := by
  simp [veroneseHom, map_mul, map_pow]

/-- Homogeneous quadratic forms on `k^(r + 1)`, indexed by `Sym2 (Fin (r + 1))`. -/
abbrev Quadric (k : Type*) (r : ℕ) := Sym2 (Fin (r + 1)) → k

/-- The degree-2 Veronese vector `s(i, j) ↦ v i * v j` of a vector `v : Fin (r + 1) → R`. -/
def quadricEvalVec {R : Type*} [CommSemiring R] {r : ℕ} (v : Fin (r + 1) → R) :
    Sym2 (Fin (r + 1)) → R :=
  Sym2.lift ⟨fun i j ↦ v i * v j, fun i j ↦ mul_comm (v i) (v j)⟩

/-- Evaluation of `quadricEvalVec v` on an unordered pair `s(i, j)`. -/
@[simp]
theorem quadricEvalVec_mk {R : Type*} [CommSemiring R] {r : ℕ} (v : Fin (r + 1) → R)
    (i j : Fin (r + 1)) :
    quadricEvalVec v s(i, j) = v i * v j :=
  rfl

/-- Quadratic homogeneity of `quadricEvalVec`. -/
theorem quadricEvalVec_smul {R : Type*} [CommSemiring R] {r : ℕ} (c : R) (v : Fin (r + 1) → R) :
    quadricEvalVec (c • v) = c ^ 2 • quadricEvalVec v := by
  ext p
  induction p using Sym2.ind with
  | _ i j =>
    simp only [quadricEvalVec_mk, Pi.smul_apply, smul_eq_mul]
    ring

/-- Ring-homomorphism compatibility of `quadricEvalVec`. -/
theorem quadricEvalVec_map {R S : Type*} [CommSemiring R] [CommSemiring S] {r : ℕ}
    (f : R →+* S) (v : Fin (r + 1) → R) (p : Sym2 (Fin (r + 1))) :
    f (quadricEvalVec v p) = quadricEvalVec (fun i ↦ f (v i)) p := by
  induction p using Sym2.ind with
  | _ i j => simp [quadricEvalVec_mk, map_mul]

/-- Evaluate a quadric `Q : Quadric R r` on a vector `v : Fin (r + 1) → R`. -/
def evalQuadric {R : Type*} [CommSemiring R] {r : ℕ} (Q : Quadric R r)
    (v : Fin (r + 1) → R) : R :=
  ∑ p : Sym2 (Fin (r + 1)), Q p * quadricEvalVec v p

/-- Definitional expansion of `evalQuadric` as a sum over `Sym2 (Fin (r + 1))`. -/
theorem evalQuadric_def {R : Type*} [CommSemiring R] {r : ℕ} (Q : Quadric R r)
    (v : Fin (r + 1) → R) :
    evalQuadric Q v = ∑ p : Sym2 (Fin (r + 1)), Q p * quadricEvalVec v p :=
  rfl

/-- Quadratic homogeneity of `evalQuadric` in the vector argument. -/
theorem evalQuadric_smul {R : Type*} [CommSemiring R] {r : ℕ} (Q : Quadric R r)
    (c : R) (v : Fin (r + 1) → R) :
    evalQuadric Q (c • v) = c ^ 2 * evalQuadric Q v := by
  simp only [evalQuadric, quadricEvalVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Additivity of `evalQuadric` in the quadric argument. -/
theorem evalQuadric_add_Q {R : Type*} [CommSemiring R] {r : ℕ} (Q₁ Q₂ : Quadric R r)
    (v : Fin (r + 1) → R) :
    evalQuadric (Q₁ + Q₂) v = evalQuadric Q₁ v + evalQuadric Q₂ v := by
  simp [evalQuadric, add_mul, Finset.sum_add_distrib]

/-- Scalar linearity of `evalQuadric` in the quadric argument. -/
theorem evalQuadric_smul_Q {R : Type*} [CommSemiring R] {r : ℕ} (c : R) (Q : Quadric R r)
    (v : Fin (r + 1) → R) :
    evalQuadric (c • Q) v = c * evalQuadric Q v := by
  simp [evalQuadric, mul_assoc, Finset.mul_sum]

/-- Express `evalQuadric` as the dot product `quadricEvalVec v ⬝ᵥ Q`. -/
theorem evalQuadric_eq_dotProduct {R : Type*} [CommSemiring R] {r : ℕ}
    (Q : Quadric R r) (v : Fin (r + 1) → R) :
    evalQuadric Q v = quadricEvalVec v ⬝ᵥ Q := by
  simp [evalQuadric, dotProduct, mul_comm]

/-- If a quadric `Q` vanishes at `2 * r + 1` distinct affine sample points `(pts n, 1)`, then it
vanishes on `g *ᵥ veroneseHom r u v` for all `(u, v)` (see `mem_curveQuadricKer_iff_samples` for
the bidirectional characterization). -/
theorem evalQuadric_curve_eq_zero_of_samples {k : Type*} [Field k] {r : ℕ}
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (Q : Quadric k r)
    (pts : Fin (2 * r + 1) → k) (hpts : Function.Injective pts)
    (hvan : ∀ n : Fin (2 * r + 1), evalQuadric Q (g.mulVec (veroneseHom r (pts n) 1)) = 0) :
    ∀ u v : k, evalQuadric Q (g.mulVec (veroneseHom r u v)) = 0 := by
  classical
  let vX : Fin (r + 1) → k[X] :=
    (g.map (Polynomial.C : k →+* k[X])).mulVec (veroneseHom r Polynomial.X 1)
  let P : k[X] := ∑ p : Sym2 (Fin (r + 1)), Polynomial.C (Q p) * quadricEvalVec vX p
  have hdeg_vX : ∀ i : Fin (r + 1), (vX i).natDegree ≤ r := by
    intro i
    simp only [vX, Matrix.mulVec, dotProduct]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [Matrix.map_apply, Polynomial.natDegree_C, zero_add, veroneseHom, one_pow, mul_one,
      Polynomial.natDegree_X_pow]
    exact Nat.sub_le r j.val
  have hdeg_P : P.natDegree ≤ 2 * r := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    induction p using Sym2.ind with
    | _ i j =>
      simp only [quadricEvalVec_mk]
      exact (Polynomial.natDegree_mul_le).trans (by have := hdeg_vX i; have := hdeg_vX j; omega)
  have heval_P : ∀ t : k, P.eval t = evalQuadric Q (g.mulVec (veroneseHom r t 1)) := by
    intro t
    have hcoord : ∀ a : Fin (r + 1), (vX a).eval t = (g.mulVec (veroneseHom r t 1)) a := by
      intro a
      change Polynomial.evalRingHom t (∑ j : Fin (r + 1),
        Polynomial.C (g a j) * (Polynomial.X ^ (r - j.val) * (1 : k[X]) ^ j.val)) = _
      rw [map_sum]
      simp [Matrix.mulVec, dotProduct, veroneseHom]
    change Polynomial.evalRingHom t P = _
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    congr 1
    induction p using Sym2.ind with
    | _ i j =>
      simp only [quadricEvalVec_mk, Polynomial.eval_mul, hcoord i, hcoord j]
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : (Finset.univ.image pts).val ⊆ P.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨n, _, rfl⟩ := hx
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, heval_P]
      exact hvan n
    have hcard : (Finset.univ.image pts).card ≤ P.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image pts).nodup).mpr hsub)
    rw [Finset.card_image_of_injective _ hpts, Finset.card_fin] at hcard
    have hroots := Polynomial.card_roots' P
    omega
  intro u v
  by_cases hv : v = 0
  · subst hv
    have hhom : evalQuadric Q (g.mulVec (veroneseHom r 1 0)) = 0 := by
      have hcoeff_vX : ∀ i : Fin (r + 1),
          (vX i).coeff r = (g.mulVec (veroneseHom r 1 0)) i := by
        intro i
        change (Polynomial.lcoeff k r) (∑ j : Fin (r + 1),
          Polynomial.C (g i j) * (Polynomial.X ^ (r - j.val) * (1 : k[X]) ^ j.val)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Polynomial.lcoeff_apply, one_pow, mul_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, veroneseHom]
        by_cases hj : j.val = 0
        · simp [hj]
        · have hne : r ≠ r - j.val := by omega
          simp [hne, zero_pow hj]
      have hcoeff_P : P.coeff (2 * r) = evalQuadric Q (g.mulVec (veroneseHom r 1 0)) := by
        change (Polynomial.lcoeff k (2 * r)) P = _
        dsimp only [P]
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        congr 1
        induction p using Sym2.ind with
        | _ i j =>
          simp only [quadricEvalVec_mk, ← hcoeff_vX i, ← hcoeff_vX j]
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, r)]
          · intro ⟨a, b⟩ hab hne
            have ha_le : a + b = 2 * r := Finset.mem_antidiagonal.mp hab
            by_cases ha : r < a
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_vX i) ha),
                zero_mul]
            · have hb : r < b := by
                by_contra hnb
                apply hne
                ext <;> dsimp <;> omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_vX j) hb),
                mul_zero]
          · intro hnot
            exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      rw [← hcoeff_P, hP0, Polynomial.coeff_zero]
    have hscale : veroneseHom r u 0 = u ^ r • veroneseHom r 1 0 := by
      simpa using veroneseHom_smul r u 1 0
    rw [hscale, Matrix.mulVec_smul, evalQuadric_smul, hhom, mul_zero]
  · have hscale : veroneseHom r u v = v ^ r • veroneseHom r (u / v) 1 := by
      have := veroneseHom_smul r v (u / v) 1
      rwa [mul_div_cancel₀ u hv, mul_one] at this
    rw [hscale, Matrix.mulVec_smul, evalQuadric_smul, ← heval_P (u / v), hP0,
      Polynomial.eval_zero, mul_zero]

/-- Same sampling criterion on affine points `(1, pts n)`. -/
theorem evalQuadric_curve_eq_zero_of_samples_snd {k : Type*} [Field k] {r : ℕ}
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (Q : Quadric k r)
    (pts : Fin (2 * r + 1) → k) (hpts : Function.Injective pts)
    (hvan : ∀ n : Fin (2 * r + 1), evalQuadric Q (g.mulVec (veroneseHom r 1 (pts n))) = 0) :
    ∀ u v : k, evalQuadric Q (g.mulVec (veroneseHom r u v)) = 0 := by
  let rev : Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Matrix.of fun i j ↦ if i.val + j.val = r then 1 else 0
  have hrev : ∀ u v : k, rev.mulVec (veroneseHom r u v) = veroneseHom r v u := by
    intro u v
    ext i
    simp only [rev, Matrix.mulVec, dotProduct, Matrix.of_apply, veroneseHom]
    let j0 : Fin (r + 1) := ⟨r - i.val, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have h1 : i.val + j0.val = r := by dsimp [j0]; omega
      have h2 : r - j0.val = i.val := by dsimp [j0]; omega
      simp [h1, h2, j0, mul_comm]
    · intro j _ hne
      have hnot : i.val + j.val ≠ r := by
        intro heq; apply hne; ext; dsimp [j0]; omega
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have h := evalQuadric_curve_eq_zero_of_samples (g * rev) Q pts hpts (fun n ↦ by
    rw [← Matrix.mulVec_mulVec, hrev]
    exact hvan n)
  intro u v
  have := h v u
  rwa [← Matrix.mulVec_mulVec, hrev] at this

/-- The subspace of quadrics vanishing on a curve `g *ᵥ veroneseHom r`. -/
def curveQuadricKer {k : Type*} [Field k] {r : ℕ}
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) k) : Submodule k (Quadric k r) where
  carrier := {Q | ∀ u v : k, evalQuadric Q (g.mulVec (veroneseHom r u v)) = 0}
  add_mem' h1 h2 u v := by rw [evalQuadric_add_Q, h1 u v, h2 u v, add_zero]
  zero_mem' u v := by simp [evalQuadric]
  smul_mem' c Q hQ u v := by rw [evalQuadric_smul_Q, hQ u v, mul_zero]

/-- Membership criterion for the subspace `curveQuadricKer g` of quadrics vanishing on a curve. -/
@[simp]
theorem mem_curveQuadricKer {k : Type*} [Field k] {r : ℕ}
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (Q : Quadric k r) :
    Q ∈ curveQuadricKer g ↔ ∀ u v : k, evalQuadric Q (g.mulVec (veroneseHom r u v)) = 0 :=
  Iff.rfl

/-- Bidirectional `(2 * r + 1)`-sample characterization of `curveQuadricKer g` on affine points
`(pts n, 1)`. -/
theorem mem_curveQuadricKer_iff_samples {k : Type*} [Field k] {r : ℕ}
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (Q : Quadric k r)
    (pts : Fin (2 * r + 1) → k) (hpts : Function.Injective pts) :
    Q ∈ curveQuadricKer g ↔
      ∀ n : Fin (2 * r + 1), evalQuadric Q (g.mulVec (veroneseHom r (pts n) 1)) = 0 :=
  ⟨fun h n ↦ h (pts n) 1, evalQuadric_curve_eq_zero_of_samples g Q pts hpts⟩

/-- Bidirectional `(2 * r + 1)`-sample characterization of `curveQuadricKer g` on affine points
`(1, pts n)`. -/
theorem mem_curveQuadricKer_iff_samples_snd {k : Type*} [Field k] {r : ℕ}
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (Q : Quadric k r)
    (pts : Fin (2 * r + 1) → k) (hpts : Function.Injective pts) :
    Q ∈ curveQuadricKer g ↔
      ∀ n : Fin (2 * r + 1), evalQuadric Q (g.mulVec (veroneseHom r 1 (pts n))) = 0 :=
  ⟨fun h n ↦ h 1 (pts n), evalQuadric_curve_eq_zero_of_samples_snd g Q pts hpts⟩

/-- Coefficient matrix of the pullback of quadrics along `M`. -/
def pullbackQuadricCoeff {R : Type*} [CommSemiring R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (p q : Sym2 (Fin (r + 1))) : R :=
  Sym2.lift ⟨fun a b ↦
    if a = b then
      Sym2.lift ⟨fun i j ↦ M i a * M j a, fun i j ↦ mul_comm _ _⟩ q
    else
      Sym2.lift ⟨fun i j ↦ M i a * M j b + M i b * M j a, fun i j ↦ by ring⟩ q,
    fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte]
        induction q using Sym2.ind with
        | _ i j => simp only [Sym2.lift_mk]; ring⟩ p

/-- Pullback of a quadric along a linear map `M` on `k^(r + 1)`. -/
def pullbackQuadric {k : Type*} [Field k] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k) : Quadric k r →ₗ[k] Quadric k r where
  toFun Q p := ∑ q : Sym2 (Fin (r + 1)), Q q * pullbackQuadricCoeff M p q
  map_add' Q₁ Q₂ := by
    ext p; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    ext p; simp [mul_assoc, Finset.mul_sum]

/-- Evaluating the pullback `pullbackQuadric M Q` at `v` equals evaluating `Q` at `M *ᵥ v`. -/
theorem evalQuadric_pullbackQuadric {k : Type*} [Field k] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (Q : Quadric k r) (v : Fin (r + 1) → k) :
    evalQuadric (pullbackQuadric M Q) v = evalQuadric Q (M.mulVec v) := by
  classical
  simp only [evalQuadric, pullbackQuadric, LinearMap.coe_mk, AddHom.coe_mk]
  trans ∑ q : Sym2 (Fin (r + 1)), Q q *
      ∑ p : Sym2 (Fin (r + 1)), pullbackQuadricCoeff M p q * quadricEvalVec v p
  · calc
      ∑ p, (∑ q, Q q * pullbackQuadricCoeff M p q) * quadricEvalVec v p
          = ∑ p, ∑ q, Q q * (pullbackQuadricCoeff M p q * quadricEvalVec v p) :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ q, ∑ p, Q q * (pullbackQuadricCoeff M p q * quadricEvalVec v p) := Finset.sum_comm
      _ = ∑ q, Q q * ∑ p, pullbackQuadricCoeff M p q * quadricEvalVec v p :=
        Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    induction q using Sym2.ind with
    | _ i j =>
      simp only [quadricEvalVec_mk, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul_sum]
      have hpart : ∀ (f : Fin (r + 1) → Fin (r + 1) → k),
          ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), f a b =
          ∑ p : Sym2 (Fin (r + 1)),
            Sym2.lift ⟨fun a b ↦ if a = b then f a a else f a b + f b a,
              fun a b ↦ by
                by_cases hab : a = b
                · subst hab; simp
                · simp [hab, Ne.symm hab, add_comm]⟩ p := by
        intro f
        rw [← Finset.sum_product']
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ ×ˢ Finset.univ)
          (t := (Finset.univ : Finset (Sym2 (Fin (r + 1)))))
          (g := fun ab : Fin (r + 1) × Fin (r + 1) ↦ s(ab.1, ab.2))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun ab ↦ f ab.1 ab.2)
        rw [← hfib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        induction p using Sym2.ind with
        | _ a b =>
          simp only [Sym2.lift_mk]
          by_cases hab : a = b
          · subst hab
            rw [Finset.sum_eq_single (a, a)]
            · simp
            · intro ⟨x, y⟩ hxy hne
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
                true_and, Sym2.eq_iff] at hxy
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hne
            · intro h; simp at h
          · rw [Finset.sum_eq_add (a, b) (b, a)]
            · simp [hab]
            · intro h; exact hab (Prod.mk.inj h).1
            · intro ⟨x, y⟩ hxy ⟨h1, h2⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
                true_and, Sym2.eq_iff] at hxy
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd rfl h1
              · exact absurd rfl h2
            · intro h; simp at h
            · intro h; simp at h
      rw [hpart (fun a b ↦ M i a * v a * (M j b * v b))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      induction p using Sym2.ind with
      | _ a b =>
        simp only [pullbackQuadricCoeff, Sym2.lift_mk, quadricEvalVec_mk]
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab]; ring

/-- Contravariant functoriality of `pullbackQuadric` under matrix multiplication. -/
theorem pullbackQuadric_comp {k : Type*} [Field k] {r : ℕ}
    (M N : Matrix (Fin (r + 1)) (Fin (r + 1)) k) :
    (pullbackQuadric N).comp (pullbackQuadric M) = pullbackQuadric (M * N) := by
  have hsingle : ∀ (R : Quadric k r) (c : Fin (r + 1)),
      evalQuadric R (Pi.single c 1) = R s(c, c) := by
    intro R c
    simp only [evalQuadric]
    rw [Finset.sum_eq_single s(c, c)]
    · simp [quadricEvalVec_mk, Pi.single_eq_same]
    · intro q _ hq
      induction q using Sym2.ind with
      | _ x y =>
        simp only [quadricEvalVec_mk]
        by_cases hx : x = c
        · subst x
          have hy : y ≠ c := fun h ↦ hq (by rw [h])
          simp [Pi.single_eq_of_ne hy]
        · simp [Pi.single_eq_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply LinearMap.ext
  intro Q
  ext p
  induction p using Sym2.ind with
  | _ a b =>
    have hdiag : ∀ c : Fin (r + 1),
        pullbackQuadric N (pullbackQuadric M Q) s(c, c) = pullbackQuadric (M * N) Q s(c, c) := by
      intro c
      have ha := evalQuadric_pullbackQuadric N (pullbackQuadric M Q) (Pi.single c 1)
      have hb := evalQuadric_pullbackQuadric (M * N) Q (Pi.single c 1)
      conv_rhs at ha => rw [evalQuadric_pullbackQuadric, Matrix.mulVec_mulVec]
      simpa [hsingle] using ha.trans hb.symm
    by_cases hab : a = b
    · subst hab; exact hdiag a
    · have h1 := evalQuadric_pullbackQuadric N (pullbackQuadric M Q) (Pi.single a 1 + Pi.single b 1)
      have h2 := evalQuadric_pullbackQuadric (M * N) Q (Pi.single a 1 + Pi.single b 1)
      conv_rhs at h1 => rw [evalQuadric_pullbackQuadric, Matrix.mulVec_mulVec]
      have hL : ∀ R : Quadric k r,
          evalQuadric R (Pi.single a 1 + Pi.single b 1) =
            R s(a, a) + R s(b, b) + R s(a, b) := by
        intro R
        simp only [evalQuadric]
        have hsupp : ∀ q : Sym2 (Fin (r + 1)),
            q ∉ ({s(a, a), s(b, b), s(a, b)} : Finset (Sym2 (Fin (r + 1)))) →
            R q * quadricEvalVec (Pi.single a 1 + Pi.single b 1) q = 0 := by
          intro q hq
          induction q using Sym2.ind with
          | _ x y =>
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            simp only [quadricEvalVec_mk, Pi.add_apply]
            by_cases hx : x = a ∨ x = b
            · rcases hx with hxa | hxb
              · have hy1 : y ≠ a := fun h ↦ hq.1 (by rw [hxa, h])
                have hy2 : y ≠ b := fun h ↦ hq.2.2 (by rw [hxa, h])
                simp [Pi.single_eq_of_ne hy1, Pi.single_eq_of_ne hy2]
              · have hy1 : y ≠ a := fun h ↦ hq.2.2 (by rw [hxb, h, Sym2.eq_swap])
                have hy2 : y ≠ b := fun h ↦ hq.2.1 (by rw [hxb, h])
                simp [Pi.single_eq_of_ne hy1, Pi.single_eq_of_ne hy2]
            · push Not at hx
              simp [Pi.single_eq_of_ne hx.1, Pi.single_eq_of_ne hx.2]
        rw [← Finset.sum_subset (Finset.subset_univ {s(a, a), s(b, b), s(a, b)})
          (fun q _ hq ↦ hsupp q hq)]
        have hne1 : s(a, a) ≠ s(b, b) := by simp [hab]
        have hne2 : s(a, a) ≠ s(a, b) := by simp [hab]
        have hne3 : s(b, b) ≠ s(a, b) := by simp [Ne.symm hab]
        rw [Finset.sum_insert (by simp [hne1, hne2]),
          Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
        simp [quadricEvalVec_mk, Pi.single_eq_same, Pi.single_eq_of_ne hab,
          Pi.single_eq_of_ne (Ne.symm hab)]
        ring
      have heq := h1.trans h2.symm
      rw [hL, hL, hdiag a, hdiag b] at heq
      simpa [LinearMap.comp_apply] using add_left_cancel heq

/-- Pullback along the identity matrix is the identity linear map on `Quadric k r`. -/
theorem pullbackQuadric_one {k : Type*} [Field k] {r : ℕ} :
    pullbackQuadric (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) = LinearMap.id := by
  apply LinearMap.ext
  intro Q
  ext p
  induction p using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · subst hab
      simp only [pullbackQuadric, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [Finset.sum_eq_single s(a, a)]
      · simp [pullbackQuadricCoeff, Matrix.one_apply]
      · intro q _ hq
        induction q using Sym2.ind with
        | _ i j =>
          simp only [pullbackQuadricCoeff, Sym2.lift_mk, ↓reduceIte, Matrix.one_apply]
          by_cases hi : i = a
          · subst i
            have hj : j ≠ a := fun h ↦ hq (by rw [h])
            simp [hj]
          · simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [pullbackQuadric, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [Finset.sum_eq_single s(a, b)]
      · simp [pullbackQuadricCoeff, Matrix.one_apply, hab, Ne.symm hab]
      · intro q _ hq
        induction q using Sym2.ind with
        | _ i j =>
          simp only [pullbackQuadricCoeff, Sym2.lift_mk, hab, ↓reduceIte, Matrix.one_apply]
          have h1 : ¬ (i = a ∧ j = b) := fun ⟨hi, hj⟩ ↦ hq (by rw [hi, hj])
          have h2 : ¬ (i = b ∧ j = a) := fun ⟨hi, hj⟩ ↦ hq (by rw [hi, hj, Sym2.eq_swap])
          by_cases hia : i = a <;> by_cases hjb : j = b <;>
            by_cases hib : i = b <;> by_cases hja : j = a <;> simp_all
      · intro h; exact absurd (Finset.mem_univ _) h

/-- An invertible linear change of coordinates induces a linear equivalence on `Quadric k r`. -/
noncomputable def pullbackQuadricEquiv {k : Type*} [Field k] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hM : M.det ≠ 0) :
    Quadric k r ≃ₗ[k] Quadric k r :=
  LinearEquiv.ofLinearMap (pullbackQuadric M) (pullbackQuadric M⁻¹)
    (by rw [pullbackQuadric_comp, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),
      pullbackQuadric_one])
    (by rw [pullbackQuadric_comp, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
      pullbackQuadric_one])

/-- Forward application formula for `pullbackQuadricEquiv`. -/
@[simp]
theorem pullbackQuadricEquiv_apply {k : Type*} [Field k] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hM : M.det ≠ 0) (Q : Quadric k r) :
    pullbackQuadricEquiv M hM Q = pullbackQuadric M Q :=
  rfl

/-- Inverse application formula for `pullbackQuadricEquiv`. -/
@[simp]
theorem pullbackQuadricEquiv_symm_apply {k : Type*} [Field k] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hM : M.det ≠ 0) (Q : Quadric k r) :
    (pullbackQuadricEquiv M hM).symm Q = pullbackQuadric M⁻¹ Q :=
  rfl

/-- Non-vacuity witness: the Veronese conic `X₀ X₂ - X₁²` is a nonzero quadric vanishing on the
standard degree-`2` Veronese curve over `ℚ`. -/
theorem exists_ne_zero_mem_curveQuadricKer_two :
    ∃ Q : Quadric ℚ 2, Q ≠ 0 ∧
      Q ∈ curveQuadricKer (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  let p₀₂ : Sym2 (Fin 3) := s((0 : Fin 3), (2 : Fin 3))
  let p₁₁ : Sym2 (Fin 3) := s((1 : Fin 3), (1 : Fin 3))
  have hne : p₀₂ ≠ p₁₁ := by decide
  let Q : Quadric ℚ 2 := fun p ↦ if p = p₀₂ then 1 else if p = p₁₁ then -1 else 0
  refine ⟨Q, ?_, ?_⟩
  · intro hQ
    have h0 := congrFun hQ p₀₂
    simp [Q] at h0
  · rw [mem_curveQuadricKer]
    intro u v
    rw [Matrix.one_mulVec, evalQuadric_def]
    rw [Finset.sum_eq_add p₀₂ p₁₁ hne]
    · simp only [Q, p₀₂, p₁₁, ↓reduceIte, hne.symm, quadricEvalVec_mk, veroneseHom_apply]
      norm_num
      ring
    · intro p _ ⟨h1, h2⟩
      simp [Q, h1, h2]
    · intro h; exact absurd (Finset.mem_univ p₀₂) h
    · intro h; exact absurd (Finset.mem_univ p₁₁) h

/-- Negative witness: the quadric `X₀²` does not vanish on the standard degree-`2` Veronese curve
over `ℚ`. -/
theorem exists_notMem_curveQuadricKer_two :
    ∃ Q : Quadric ℚ 2,
      Q ∉ curveQuadricKer (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  let p₀₀ : Sym2 (Fin 3) := s((0 : Fin 3), (0 : Fin 3))
  let Q : Quadric ℚ 2 := fun p ↦ if p = p₀₀ then 1 else 0
  refine ⟨Q, ?_⟩
  rw [mem_curveQuadricKer]
  intro hvan
  have h := hvan 1 0
  rw [Matrix.one_mulVec, evalQuadric_def] at h
  rw [Finset.sum_eq_single p₀₀] at h
  · simp [Q, p₀₀, quadricEvalVec_mk, veroneseHom_apply] at h
  · intro p _ hp
    simp [Q, hp]
  · intro hm; exact absurd (Finset.mem_univ p₀₀) hm

end VeroneseQuadric

end AlgebraicGeometry
