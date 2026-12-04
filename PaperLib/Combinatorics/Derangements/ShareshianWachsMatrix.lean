module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Regular.SMul
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The Shareshian--Wachs Transfer Matrix and Logarithmic-Derivative Identities

This module develops the purely algebraic transfer-matrix determinant identity, elementary Jacobi
trace power-series formula over an arbitrary commutative ring, and logarithmic-derivative /
Euler-factor equations associated with the Shareshian--Wachs transfer matrix, proved entirely under
standard Lean axioms.

## Main declarations

* `Matrix.swTransferMatrix`: the weighted transfer matrix
  $T_{a, b} = x_a \cdot (\text{if } a < b \text{ then } t \text{ else if } a = b
  \text{ then } 1 + t \text{ else } 1)$ over a linearly ordered index type $\alpha$ and a
  commutative ring $R$, with `Matrix.swTransferMatrix_def`, `Matrix.swTransferMatrix_apply`,
  and `Matrix.map_swTransferMatrix`.
* `Matrix.swElemPoly`, `Matrix.swHomogSeries`: the elementary factor
  $E(z) = \prod_a (1 - x_a z)$ and complete homogeneous series
  $H(z) = \prod_a (1 - x_a z)^{-1}$, together with `Matrix.swHomogSeries_mul_swElemPoly` and
  the composition coefficient formula `Matrix.coeff_swHomogSeries`.
* `Matrix.det_add_smul_vecMulVec_const_affine`: affine linearity of
  $\det(M + \lambda u \mathbf{1}^T)$ in $\lambda$ over an arbitrary commutative ring.
* `Matrix.one_sub_t_mul_det_one_sub_smul_swTransferMatrix`: the rank-one determinant identity
  $(1 - t) \det(I - z T) = E(z) - t E(tz)$.
* `Matrix.derivative_det_powerSeries`, `Matrix.X_mul_derivative_det_one_sub_smul`,
  `Matrix.X_mul_derivative_swElemPoly`: elementary Jacobi trace and logarithmic-derivative
  power-series identities valid over any commutative ring.
* `Matrix.det_one_sub_smul_swTransferMatrix_mul_eq_swElemPoly`: for an additively torsion-free
  commutative ring $R$, any formal power series $F$ with constant coefficient $1$ satisfying
  $z F' = F \sum_{k \ge 1} (\mathrm{tr}(T^k) - t^k \sum_a x_a^k) z^k$ satisfies
  $\det(I - z T) F(z) = E(tz)$.
* `Matrix.one_sub_sum_Icc_mul_eq_swHomogSeries`: when $1 - t$ is a non-zero-divisor in $R$,
  $(1 - \sum_{m \ge 2} (\sum_{r=1}^{m-1} t^r) h_m(x) z^m) F(z) = H(z)$.
-/

public section

namespace Matrix

open PowerSeries

/-! ### 1. Transfer Matrix, Elementary Product, and Complete Homogeneous Series -/

/-- The Shareshian--Wachs transfer matrix on a linearly ordered index type `α` over a commutative
ring `R`: entry `(a, b)` equals `x a * t` if `a < b`, `x a * (1 + t)` if `a = b`, and `x a`
if `b < a`. -/
def swTransferMatrix {α R : Type*} [CommRing R] [LinearOrder α] (x : α → R) (t : R) :
    Matrix α α R :=
  Matrix.of fun a b ↦ x a * (if a < b then t else if a = b then 1 + t else 1)

/-- Defining formula for `Matrix.swTransferMatrix`. -/
theorem swTransferMatrix_def {α R : Type*} [CommRing R] [LinearOrder α] (x : α → R) (t : R) :
    swTransferMatrix x t =
      Matrix.of fun a b ↦ x a * (if a < b then t else if a = b then 1 + t else 1) := by
  unfold swTransferMatrix; rfl

/-- Entrywise formula for `Matrix.swTransferMatrix`. -/
@[simp]
theorem swTransferMatrix_apply {α R : Type*} [CommRing R] [LinearOrder α]
    (x : α → R) (t : R) (a b : α) :
    swTransferMatrix x t a b = x a * (if a < b then t else if a = b then 1 + t else 1) := by
  rw [swTransferMatrix_def, Matrix.of_apply]

/-- Ring homomorphisms preserve `Matrix.swTransferMatrix`. -/
theorem map_swTransferMatrix {α R S : Type*} [CommRing R] [CommRing S] [LinearOrder α]
    (f : R →+* S) (x : α → R) (t : R) :
    (swTransferMatrix x t).map f = swTransferMatrix (f ∘ x) (f t) := by
  ext a b
  simp only [Matrix.map_apply, swTransferMatrix_apply, Function.comp_apply, map_mul]
  split_ifs <;> simp [map_add, map_one]

/-- The elementary formal power series $\prod_{a \in \alpha} (1 - x_a X)$. -/
noncomputable def swElemPoly {α R : Type*} [CommRing R] [Fintype α] (x : α → R) :
    PowerSeries R :=
  ∏ a : α, (1 - PowerSeries.C (x a) * PowerSeries.X)

/-- Defining product formula for `Matrix.swElemPoly`. -/
theorem swElemPoly_def {α R : Type*} [CommRing R] [Fintype α] (x : α → R) :
    swElemPoly x = ∏ a : α, (1 - PowerSeries.C (x a) * PowerSeries.X) := by
  unfold swElemPoly; rfl

/-- The constant coefficient of `Matrix.swElemPoly x` is `1`. -/
@[simp]
theorem constantCoeff_swElemPoly {α R : Type*} [CommRing R] [Fintype α] (x : α → R) :
    PowerSeries.constantCoeff (swElemPoly x) = 1 := by
  rw [swElemPoly_def, map_prod]
  exact Finset.prod_eq_one fun a _ ↦ by simp

/-- Rescaling `PowerSeries.X` by `t` in `swElemPoly x` scales each weight `x a` by `t`. -/
theorem rescale_swElemPoly {α R : Type*} [CommRing R] [Fintype α] (x : α → R) (t : R) :
    PowerSeries.rescale t (swElemPoly x) = swElemPoly (fun a ↦ t * x a) := by
  rw [swElemPoly_def, swElemPoly_def, map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  ext n
  rw [PowerSeries.coeff_rescale, map_sub, map_sub, coeff_one, coeff_C_mul, coeff_C_mul,
    coeff_X]
  cases n with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ m => simp

/-- Explicit geometric-series expansion of `(1 - C r * X)⁻¹`. -/
theorem invOfUnit_one_sub_C_mul_X_eq_mk {R : Type*} [CommRing R] (r : R) :
    PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X) 1 =
      PowerSeries.mk fun k ↦ r ^ k := by
  set p : PowerSeries R := 1 - PowerSeries.C r * PowerSeries.X
  set q : PowerSeries R := PowerSeries.mk fun k ↦ r ^ k
  have hp1 : PowerSeries.constantCoeff p = ((1 : Rˣ) : R) := by simp [p]
  have hpq : p * q = 1 := by
    ext n
    cases n with
    | zero => simp [p, q]
    | succ k =>
      have hsub : p * q = q - PowerSeries.C r * (PowerSeries.X * q) := by
        simp only [p]
        ring
      rw [hsub]
      simp [q, coeff_C_mul, coeff_succ_X_mul, pow_succ']
  rw [← mul_one (PowerSeries.invOfUnit p 1), ← hpq, ← mul_assoc,
    PowerSeries.invOfUnit_mul p 1 hp1, one_mul]

/-- The complete homogeneous generating series $\prod_{a \in \alpha} (1 - x_a X)^{-1}$. -/
noncomputable def swHomogSeries {α R : Type*} [CommRing R] [Fintype α] (x : α → R) :
    PowerSeries R :=
  ∏ a : α, PowerSeries.invOfUnit (1 - PowerSeries.C (x a) * PowerSeries.X) 1

/-- Defining product formula for `Matrix.swHomogSeries`. -/
theorem swHomogSeries_def {α R : Type*} [CommRing R] [Fintype α] (x : α → R) :
    swHomogSeries x =
      ∏ a : α, PowerSeries.invOfUnit (1 - PowerSeries.C (x a) * PowerSeries.X) 1 := by
  unfold swHomogSeries; rfl

/-- The constant coefficient of `Matrix.swHomogSeries x` is `1`. -/
@[simp]
theorem constantCoeff_swHomogSeries {α R : Type*} [CommRing R] [Fintype α] (x : α → R) :
    PowerSeries.constantCoeff (swHomogSeries x) = 1 := by
  rw [swHomogSeries_def, map_prod]
  exact Finset.prod_eq_one fun a _ ↦ by simp

/-- `swHomogSeries x` is the multiplicative inverse of `swElemPoly x`. -/
theorem swHomogSeries_mul_swElemPoly {α R : Type*} [CommRing R] [Fintype α] (x : α → R) :
    swHomogSeries x * swElemPoly x = 1 := by
  rw [swHomogSeries_def, swElemPoly_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  exact PowerSeries.invOfUnit_mul _ 1 (by simp)

/-- `swElemPoly x * swHomogSeries x = 1`. -/
theorem swElemPoly_mul_swHomogSeries {α R : Type*} [CommRing R] [Fintype α] (x : α → R) :
    swElemPoly x * swHomogSeries x = 1 := by
  rw [mul_comm, swHomogSeries_mul_swElemPoly]

/-- Rescaling `PowerSeries.X` by `t` in `swHomogSeries x` scales each weight `x a` by `t`. -/
theorem rescale_swHomogSeries {α R : Type*} [CommRing R] [Fintype α] (x : α → R) (t : R) :
    PowerSeries.rescale t (swHomogSeries x) = swHomogSeries (fun a ↦ t * x a) := by
  rw [swHomogSeries_def, swHomogSeries_def, map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [invOfUnit_one_sub_C_mul_X_eq_mk, invOfUnit_one_sub_C_mul_X_eq_mk, PowerSeries.rescale_mk]
  refine congrArg PowerSeries.mk (funext fun k ↦ ?_)
  rw [mul_pow]

/-- Complete homogeneous symmetric polynomial expansion for the coefficients of `swHomogSeries`. -/
theorem coeff_swHomogSeries {α R : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    (x : α → R) (m : ℕ) :
    PowerSeries.coeff m (swHomogSeries x) =
      ∑ l ∈ Finset.finsuppAntidiag Finset.univ m, ∏ a : α, x a ^ l a := by
  rw [swHomogSeries_def, PowerSeries.coeff_prod]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
  rw [invOfUnit_one_sub_C_mul_X_eq_mk, PowerSeries.coeff_mk]

/-! ### 2. Rank-One Determinant Identity -/

/-- Subtracting one column from every other column shows that `det (M + lam • (u ⬝ 1ᵀ))` is affine
linear in `lam` with constant term `det M`. -/
theorem det_add_smul_vecMulVec_const_affine {α S : Type*} [CommRing S] [Fintype α]
    [DecidableEq α] (M : Matrix α α S) (u : α → S) :
    ∃ B : S, ∀ lam : S,
      (M + lam • Matrix.vecMulVec u (fun _ ↦ 1)).det = M.det + lam * B := by
  cases isEmpty_or_nonempty α with
  | inl hempty =>
    refine ⟨0, fun lam ↦ ?_⟩
    simp [Matrix.det_isEmpty]
  | inr hne =>
    let a₀ : α := Classical.arbitrary α
    let E : Matrix α α S := 1 - Matrix.of fun i j ↦ if i = a₀ ∧ j ≠ a₀ then 1 else 0
    have hE_det : E.det = 1 := by
      rw [Matrix.det_apply']
      have hterm : ∀ σ : Equiv.Perm α,
          (Equiv.Perm.sign σ : S) * ∏ i : α, E (σ i) i = if σ = 1 then 1 else 0 := by
        intro σ
        split_ifs with hσ
        · subst hσ
          simp [E]
        · have hprod0 : ∏ i : α, E (σ i) i = 0 := by
            by_cases ha0 : σ a₀ = a₀
            · have hex : ∃ j : α, σ j ≠ j := by
                by_contra hall
                push Not at hall
                exact hσ (Equiv.ext hall)
              obtain ⟨j, hj⟩ := hex
              have hja0 : j ≠ a₀ := fun h ↦ hj (h ▸ ha0)
              have hsja0 : σ j ≠ a₀ := fun h ↦ hja0 (σ.injective (h.trans ha0.symm))
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              simp [E, hj, hja0, hsja0]
            · refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
              simp [E, ha0]
          rw [hprod0, mul_zero]
      simp_rw [hterm]
      simp
    let N : Matrix α α S := Matrix.of fun i j ↦ if j = a₀ then M i a₀ else M i j - M i a₀
    have hmul : ∀ lam : S,
        (M + lam • Matrix.vecMulVec u (fun _ ↦ 1)) * E =
          N.updateCol a₀ (fun i ↦ N i a₀ + lam * u i) := by
      intro lam
      ext i j
      rw [Matrix.mul_apply, Matrix.updateCol_apply]
      have hE_col : ∀ k : α,
          E k j = (if k = j then (1 : S) else 0) - (if k = a₀ ∧ j ≠ a₀ then 1 else 0) := by
        intro k
        simp [E, Matrix.one_apply]
      simp_rw [hE_col, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.add_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_one]
      by_cases hj : j = a₀
      · subst hj
        simp [N]
      · simp [N, hj]
    have hlin : ∀ lam : S,
        (M + lam • Matrix.vecMulVec u (fun _ ↦ 1)).det =
          N.det + lam * (N.updateCol a₀ u).det := by
      intro lam
      have hdet : (M + lam • Matrix.vecMulVec u (fun _ ↦ 1)).det =
          (N.updateCol a₀ (fun i ↦ N i a₀ + lam * u i)).det := by
        calc
          (M + lam • Matrix.vecMulVec u (fun _ ↦ 1)).det
            = ((M + lam • Matrix.vecMulVec u (fun _ ↦ 1)) * E).det := by
                rw [Matrix.det_mul, hE_det, mul_one]
          _ = (N.updateCol a₀ (fun i ↦ N i a₀ + lam * u i)).det := by rw [hmul lam]
      rw [hdet]
      have hadd : (fun i ↦ N i a₀ + lam * u i) = (fun i ↦ N i a₀) + lam • u := rfl
      rw [hadd, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
      have hNself : N.updateCol a₀ (fun i ↦ N i a₀) = N := by
        ext i j
        by_cases hj : j = a₀ <;> simp [hj]
      rw [hNself]
    have hN0 : N.det = M.det := by
      simpa using (hlin 0).symm
    refine ⟨(N.updateCol a₀ u).det, fun lam ↦ ?_⟩
    rw [← hN0]
    exact hlin lam

/-- **Rank-one determinant identity for the Shareshian--Wachs transfer matrix**:
$(1 - t) \det(I - X \cdot T) = E(x; X) - t E(t x; X)$. -/
theorem one_sub_t_mul_det_one_sub_smul_swTransferMatrix {α R : Type*} [CommRing R]
    [Fintype α] [LinearOrder α] [DecidableEq α] (x : α → R) (t : R) :
    (1 - PowerSeries.C t) *
        Matrix.det ((1 : Matrix α α (PowerSeries R)) -
          (PowerSeries.X : PowerSeries R) • Matrix.map (swTransferMatrix x t) PowerSeries.C) =
      swElemPoly x - PowerSeries.C t * swElemPoly (fun a ↦ t * x a) := by
  let T := swTransferMatrix x t
  let M : Matrix α α (PowerSeries R) :=
    (1 : Matrix α α (PowerSeries R)) - (PowerSeries.X : PowerSeries R) • Matrix.map T PowerSeries.C
  let u : α → PowerSeries R := fun a ↦ PowerSeries.C (x a) * PowerSeries.X
  let Mlam : PowerSeries R → Matrix α α (PowerSeries R) :=
    fun lam ↦ M + lam • Matrix.vecMulVec u (fun _ ↦ 1)
  have hentry : ∀ (lam : PowerSeries R) (a b : α),
      Mlam lam a b =
        (if a = b then 1 else 0) +
          (lam - PowerSeries.C (if a < b then t else if a = b then 1 + t else 1)) *
            (PowerSeries.C (x a) * PowerSeries.X) := by
    intro lam a b
    simp only [Mlam, M, T, u, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.map_apply, swTransferMatrix_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, mul_one, map_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, lt_irrefl]
      ring
    · by_cases hlt : a < b <;> simp only [hab, hlt, ↓reduceIte] <;> ring
  have hupper : (Mlam 1).IsUpperTriangular := by
    intro a b hba
    rw [hentry]
    have hnotlt : ¬ a < b := not_lt.mpr (le_of_lt hba)
    have hne : a ≠ b := ne_of_gt hba
    simp [hnotlt, hne]
  have hdet_one : (Mlam 1).det = swElemPoly (fun a ↦ t * x a) := by
    rw [Matrix.det_of_isUpperTriangular hupper, swElemPoly_def]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hentry]
    have hnotlt : ¬ a < a := lt_irrefl a
    simp only [↓reduceIte, hnotlt, map_add, map_one, map_mul]
    ring
  have hlower : (Mlam (PowerSeries.C t)).IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := hab
    have hne : a ≠ b := ne_of_lt hab'
    rw [hentry]
    simp [hab', hne]
  have hdet_t : (Mlam (PowerSeries.C t)).det = swElemPoly x := by
    rw [Matrix.det_of_isLowerTriangular (Mlam (PowerSeries.C t)) hlower, swElemPoly_def]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hentry]
    have hnotlt : ¬ a < a := lt_irrefl a
    simp only [↓reduceIte, hnotlt, map_add, map_one]
    ring
  obtain ⟨B, hB⟩ := det_add_smul_vecMulVec_const_affine M u
  have hB1 : swElemPoly (fun a ↦ t * x a) = M.det + B := by
    have h := hB 1
    rw [one_smul] at h
    rw [← hdet_one]
    simpa [Mlam] using h
  have hBt : swElemPoly x = M.det + PowerSeries.C t * B := by
    rw [← hdet_t]
    exact hB (PowerSeries.C t)
  rw [hB1, hBt]
  change (1 - PowerSeries.C t) * M.det = M.det + PowerSeries.C t * B - PowerSeries.C t * (M.det + B)
  ring

/-! ### 3. Jacobi Trace Power-Series Identity -/

private lemma derivative_prod_perm {α R : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    (M : Matrix α α (PowerSeries R)) (σ : Equiv.Perm α) :
    PowerSeries.derivative (∏ i : α, M (σ i) i) =
      ∑ k : α,
        ∏ j : α, (M.updateRow k fun c ↦ PowerSeries.derivative (M k c)) (σ j) j := by
  have hprod : ∀ (s : Finset α) (f : α → PowerSeries R),
      PowerSeries.derivative (∏ i ∈ s, f i) =
        ∑ i ∈ s, PowerSeries.derivative (f i) * ∏ j ∈ s.erase i, f j := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        ih]
      have hsum :
          f a * ∑ i ∈ s, PowerSeries.derivative (f i) * ∏ j ∈ s.erase i, f j =
            ∑ i ∈ s, PowerSeries.derivative (f i) * ∏ j ∈ (insert a s).erase i, f j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hai, Finset.prod_insert (by simp [ha]), mul_left_comm]
      rw [hsum, Finset.erase_insert ha]
      ring
  rw [hprod Finset.univ (fun i ↦ M (σ i) i)]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  have hcol :
      (∏ j : α, (M.updateRow (σ i) fun c ↦ PowerSeries.derivative (M (σ i) c)) (σ j) j) =
        PowerSeries.derivative (M (σ i) i) * ∏ j ∈ Finset.univ.erase i, M (σ j) j := by
    have hrew :
        (fun j : α ↦ (M.updateRow (σ i) fun c ↦ PowerSeries.derivative (M (σ i) c)) (σ j) j) =
          fun j : α ↦ if j = i then PowerSeries.derivative (M (σ i) i) else M (σ j) j := by
      funext j
      rw [Matrix.updateRow_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hsj : σ j ≠ σ i := fun h ↦ hji (σ.injective h)
        simp [hsj, hji]
    rw [hrew,
      ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ if j = i then PowerSeries.derivative (M (σ i) i) else M (σ j) j)
          (Finset.mem_univ i)]
    refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun j hj ↦ ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji]
  exact hcol.symm

/-- Jacobi's formula for the derivative of the determinant of a matrix of formal power series:
$\frac{d}{dX} \det M = \mathrm{tr}(\mathrm{adj}(M) M')$. -/
theorem derivative_det_powerSeries {α R : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    (M : Matrix α α (PowerSeries R)) :
    PowerSeries.derivative M.det =
      (M.adjugate * M.map (fun f ↦ PowerSeries.derivative f)).trace := by
  rw [Matrix.det_apply', map_sum]
  have hterm : ∀ σ : Equiv.Perm α,
      PowerSeries.derivative ((Equiv.Perm.sign σ : PowerSeries R) * ∏ i : α, M (σ i) i) =
        (Equiv.Perm.sign σ : PowerSeries R) *
          ∑ k : α,
            ∏ j : α, (M.updateRow k fun c ↦ PowerSeries.derivative (M k c)) (σ j) j := by
    intro σ
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show (Equiv.Perm.sign σ : PowerSeries R) =
          ((Equiv.Perm.sign σ : ℤ) : PowerSeries R) from rfl,
      Derivation.map_intCast, mul_zero, add_zero, derivative_prod_perm]
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow : ∀ k : α,
      (∑ σ : Equiv.Perm α,
        (Equiv.Perm.sign σ : PowerSeries R) *
          ∏ j : α, (M.updateRow k fun c ↦ PowerSeries.derivative (M k c)) (σ j) j) =
        (M.updateRow k fun c ↦ PowerSeries.derivative (M k c)).det := by
    intro k
    exact (Matrix.det_apply' _).symm
  simp_rw [hrow]
  exact Matrix.sum_det_updateRow_eq_trace_adjugate_mul M (M.map fun f ↦ PowerSeries.derivative f)

/-- **Jacobi trace identity for $\det(I - X A)$**: over any commutative ring $R$ (without any
characteristic-zero hypothesis),
$$X \frac{d}{dX} \det(I - X A) = -\det(I - X A) \sum_{k \ge 1} \mathrm{tr}(A^k) X^k.$$ -/
theorem X_mul_derivative_det_one_sub_smul {α R : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    (A : Matrix α α R) :
    PowerSeries.X *
        PowerSeries.derivative
          (Matrix.det ((1 : Matrix α α (PowerSeries R)) -
            (PowerSeries.X : PowerSeries R) • Matrix.map A PowerSeries.C)) =
      - Matrix.det ((1 : Matrix α α (PowerSeries R)) -
          (PowerSeries.X : PowerSeries R) • Matrix.map A PowerSeries.C) *
          PowerSeries.mk fun k ↦ if k = 0 then 0 else Matrix.trace (A ^ k) := by
  let M : Matrix α α (PowerSeries R) :=
    (1 : Matrix α α (PowerSeries R)) -
      (PowerSeries.X : PowerSeries R) • Matrix.map A PowerSeries.C
  let S : Matrix α α (PowerSeries R) := Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ (A ^ k) i j
  have hMS : M * S = 1 := by
    have hmul : M * S = S - (PowerSeries.X : PowerSeries R) • (Matrix.map A PowerSeries.C * S) := by
      simp only [M, sub_mul, one_mul, Matrix.smul_mul]
    rw [hmul]
    ext i j n
    cases n with
    | zero =>
      simp [S, Matrix.one_apply, pow_zero]
    | succ k =>
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, coeff_succ_X_mul,
        Matrix.one_apply]
      have hAS : coeff k ((Matrix.map A PowerSeries.C * S) i j) = (A ^ (k + 1)) i j := by
        simp only [Matrix.mul_apply, map_sum, coeff_C_mul, S, Matrix.map_apply, Matrix.of_apply,
          coeff_mk]
        rw [pow_succ']
        rfl
      rw [hAS]
      by_cases hij : i = j <;> simp [S, hij]
  have hadj : M.adjugate = M.det • S := Matrix.adjugate_eq_det_smul_of_mul_eq_one hMS
  have hMderiv : M.map (fun f ↦ PowerSeries.derivative f) = - Matrix.map A PowerSeries.C := by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.neg_apply]
    have hconst : PowerSeries.derivative (if i = j then (1 : PowerSeries R) else 0) = 0 := by
      split_ifs <;> simp
    rw [Derivation.map_sub, hconst, zero_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_X, PowerSeries.derivative_C]
    simp only [mul_zero, zero_add, mul_one]
  have hderiv :
      PowerSeries.derivative M.det = - M.det * (S * Matrix.map A PowerSeries.C).trace := by
    rw [derivative_det_powerSeries M, hadj, hMderiv, Matrix.smul_mul, Matrix.mul_neg, smul_neg,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, neg_mul]
  have htrace :
      PowerSeries.X * (S * Matrix.map A PowerSeries.C).trace =
        PowerSeries.mk fun k ↦ if k = 0 then 0 else Matrix.trace (A ^ k) := by
    ext k
    cases k with
    | zero => simp
    | succ m =>
      simp only [coeff_succ_X_mul, Matrix.trace, Matrix.diag_apply, map_sum, coeff_mk,
        Nat.succ_ne_zero, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mul_apply, map_sum, S, Matrix.of_apply, Matrix.map_apply, coeff_mul_C,
        coeff_mk]
      rw [pow_succ]
      rfl
  calc
    PowerSeries.X * PowerSeries.derivative M.det
      = PowerSeries.X * (- M.det * (S * Matrix.map A PowerSeries.C).trace) := by rw [hderiv]
    _ = - M.det * (PowerSeries.X * (S * Matrix.map A PowerSeries.C).trace) := by ring
    _ = - M.det * PowerSeries.mk fun k ↦ if k = 0 then 0 else Matrix.trace (A ^ k) := by
        rw [htrace]

/-- Logarithmic-derivative formula for `Matrix.swElemPoly x` over any commutative ring `R`. -/
theorem X_mul_derivative_swElemPoly {α R : Type*} [CommRing R] [Fintype α] (x : α → R) :
    PowerSeries.X * PowerSeries.derivative (swElemPoly x) =
      - swElemPoly x * PowerSeries.mk fun k ↦ if k = 0 then 0 else ∑ a : α, x a ^ k := by
  classical
  have hdiag :
      (1 : Matrix α α (PowerSeries R)) -
          (PowerSeries.X : PowerSeries R) • Matrix.map (Matrix.diagonal x) PowerSeries.C =
        Matrix.diagonal fun a ↦ 1 - PowerSeries.C (x a) * PowerSeries.X := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [mul_comm]
    · simp [hab]
  have hdet :
      Matrix.det ((1 : Matrix α α (PowerSeries R)) -
          (PowerSeries.X : PowerSeries R) • Matrix.map (Matrix.diagonal x) PowerSeries.C) =
        swElemPoly x := by
    rw [hdiag, Matrix.det_diagonal, swElemPoly_def]
  have htrace : ∀ k : ℕ, Matrix.trace ((Matrix.diagonal x) ^ k) = ∑ a : α, x a ^ k := by
    intro k
    rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp [Pi.pow_apply]
  have hjac := X_mul_derivative_det_one_sub_smul (Matrix.diagonal x)
  rw [hdet] at hjac
  simpa [htrace] using hjac

/-! ### 4. Transfer-Matrix Logarithmic-Derivative and Euler-Factor Identities -/

/-- Coefficient-induction uniqueness for solutions of $X f' = f g$ over an additively torsion-free
commutative ring `R`. -/
theorem eq_of_X_mul_derivative_eq_mul {R : Type*} [CommRing R] [IsAddTorsionFree R]
    {f₁ f₂ g : PowerSeries R} (h0 : PowerSeries.constantCoeff f₁ = PowerSeries.constantCoeff f₂)
    (hderiv₁ : PowerSeries.X * PowerSeries.derivative f₁ = f₁ * g)
    (hderiv₂ : PowerSeries.X * PowerSeries.derivative f₂ = f₂ * g)
    (hg0 : PowerSeries.constantCoeff g = 0) : f₁ = f₂ := by
  have : HasUniqueDiv R := IsAddTorsionFree.hasUniqueDiv
  set e : PowerSeries R := f₁ - f₂
  have he0 : PowerSeries.coeff 0 e = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
  have hederiv : PowerSeries.X * PowerSeries.derivative e = e * g := by
    simp only [e, map_sub, mul_sub, sub_mul, hderiv₁, hderiv₂]
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n e = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact he0
      | succ m =>
        have hstep :
            PowerSeries.coeff (m + 1) e * ((m + 1 : ℕ) : R) =
              PowerSeries.coeff (m + 1) (e * g) := by
          rw [Nat.cast_succ, ← PowerSeries.coeff_derivative, ← PowerSeries.coeff_succ_X_mul,
            hederiv]
        have hsum : PowerSeries.coeff (m + 1) (e * g) = 0 := by
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpadd : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp
          by_cases hp2 : p.2 = 0
          · have hg0' : PowerSeries.coeff 0 g = 0 := by
              rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hg0
            rw [hp2, hg0', mul_zero]
          · have hp1 : p.1 < m + 1 := by omega
            rw [ih p.1 hp1, zero_mul]
        rw [hsum] at hstep
        have hnsmul : (m + 1) • PowerSeries.coeff (m + 1) e = 0 := by
          simpa [nsmul_eq_mul, mul_comm] using hstep
        exact IsSMulRegular.nat_of_hasUniqueDiv (Nat.succ_ne_zero m)
          (hnsmul.trans (smul_zero _).symm)
  exact sub_eq_zero.mp (PowerSeries.ext fun n ↦ by rw [hcoeff n, map_zero])

/-- **Transfer-matrix Euler-factor equation**: over any additively torsion-free commutative ring
`R`, if `F` has constant coefficient `1` and satisfies the logarithmic-derivative equation
$X F' = F \sum_{k \ge 1} (\mathrm{tr}(T^k) - t^k \sum_a x_a^k) X^k$, then
$\det(I - X T) F = E(t x; X)$. -/
theorem det_one_sub_smul_swTransferMatrix_mul_eq_swElemPoly {α R : Type*} [CommRing R]
    [IsAddTorsionFree R] [Fintype α] [LinearOrder α] [DecidableEq α] (x : α → R) (t : R)
    {F : PowerSeries R} (hF0 : PowerSeries.constantCoeff F = 1)
    (hFderiv : PowerSeries.X * PowerSeries.derivative F =
      F * PowerSeries.mk fun k ↦
        if k = 0 then 0 else Matrix.trace (swTransferMatrix x t ^ k) - t ^ k * ∑ a : α, x a ^ k) :
    Matrix.det ((1 : Matrix α α (PowerSeries R)) -
        (PowerSeries.X : PowerSeries R) • Matrix.map (swTransferMatrix x t) PowerSeries.C) * F =
      swElemPoly (fun a ↦ t * x a) := by
  let D : PowerSeries R :=
    Matrix.det ((1 : Matrix α α (PowerSeries R)) -
      (PowerSeries.X : PowerSeries R) • Matrix.map (swTransferMatrix x t) PowerSeries.C)
  let L : PowerSeries R := - PowerSeries.mk fun k ↦ if k = 0 then 0 else ∑ a : α, (t * x a) ^ k
  have hD0 : PowerSeries.constantCoeff D = 1 := by
    have hmap :
        ((1 : Matrix α α (PowerSeries R)) -
            (PowerSeries.X : PowerSeries R) • Matrix.map (swTransferMatrix x t) PowerSeries.C).map
          PowerSeries.constantCoeff = 1 := by
      ext a b
      simp [Matrix.one_apply]
    change PowerSeries.constantCoeff
      (Matrix.det ((1 : Matrix α α (PowerSeries R)) -
        (PowerSeries.X : PowerSeries R) • Matrix.map (swTransferMatrix x t) PowerSeries.C)) = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one]
  have hDF0 : PowerSeries.constantCoeff (D * F) =
    PowerSeries.constantCoeff (swElemPoly (fun a ↦ t * x a)) := by
    rw [map_mul, hD0, hF0, mul_one, constantCoeff_swElemPoly]
  have hDderiv := X_mul_derivative_det_one_sub_smul (swTransferMatrix x t)
  have hdiff :
      (PowerSeries.mk fun k ↦
          if k = 0 then 0
          else Matrix.trace (swTransferMatrix x t ^ k) - t ^ k * ∑ a : α, x a ^ k) -
        (PowerSeries.mk fun k ↦ if k = 0 then 0 else Matrix.trace (swTransferMatrix x t ^ k)) =
      L := by
    ext k
    cases k with
    | zero => simp [L]
    | succ m =>
      simp only [L, map_sub, map_neg, coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Finset.mul_sum,
        mul_pow]
      ring
  have hDFderiv : PowerSeries.X * PowerSeries.derivative (D * F) = (D * F) * L := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    calc
      PowerSeries.X * (D * PowerSeries.derivative F) +
          PowerSeries.X * (F * PowerSeries.derivative D)
        = D * (PowerSeries.X * PowerSeries.derivative F) +
            F * (PowerSeries.X * PowerSeries.derivative D) := by ring
      _ = (D * F) *
            ((PowerSeries.mk fun k ↦
                if k = 0 then 0
                else Matrix.trace (swTransferMatrix x t ^ k) - t ^ k * ∑ a : α, x a ^ k) -
              PowerSeries.mk fun k ↦
                if k = 0 then 0 else Matrix.trace (swTransferMatrix x t ^ k)) := by
            rw [hFderiv, hDderiv]; ring
      _ = (D * F) * L := by rw [hdiff]
  have hPderiv :
      PowerSeries.X * PowerSeries.derivative (swElemPoly (fun a ↦ t * x a)) =
        swElemPoly (fun a ↦ t * x a) * L := by
    rw [X_mul_derivative_swElemPoly]
    simp only [L]
    ring
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    simp [L]
  exact eq_of_X_mul_derivative_eq_mul hDF0 hDFderiv hPderiv hL0

/-- **Shareshian--Wachs homogeneous-series identity**: under the hypotheses of
`Matrix.det_one_sub_smul_swTransferMatrix_mul_eq_swElemPoly` and regularity of `1 - t`,
$(1 - \sum_{m \ge 2} (\sum_{r = 1}^{m - 1} t^r) h_m(x) X^m) F = H(x; X)$. -/
theorem one_sub_sum_Icc_mul_eq_swHomogSeries {α R : Type*} [CommRing R] [IsAddTorsionFree R]
    [Fintype α] [LinearOrder α] [DecidableEq α] (x : α → R) (t : R)
    (ht : ∀ u : R, (1 - t) * u = 0 → u = 0) {F : PowerSeries R}
    (hF0 : PowerSeries.constantCoeff F = 1)
    (hFderiv : PowerSeries.X * PowerSeries.derivative F =
      F * PowerSeries.mk fun k ↦
        if k = 0 then 0 else Matrix.trace (swTransferMatrix x t ^ k) - t ^ k * ∑ a : α, x a ^ k) :
    (1 - PowerSeries.mk fun m ↦
        if m < 2 then 0
        else (∑ r ∈ Finset.Icc 1 (m - 1), t ^ r) * PowerSeries.coeff m (swHomogSeries x)) * F =
      swHomogSeries x := by
  let H := swHomogSeries x
  let Ht := PowerSeries.rescale t H
  let E := swElemPoly x
  let Et := swElemPoly (fun a ↦ t * x a)
  let K : PowerSeries R :=
    1 - PowerSeries.mk fun m ↦
      if m < 2 then 0 else (∑ r ∈ Finset.Icc 1 (m - 1), t ^ r) * PowerSeries.coeff m H
  have hH_E : H * E = 1 := swHomogSeries_mul_swElemPoly x
  have hHt_Et : Ht * Et = 1 := by
    have hHt_eq : Ht = swHomogSeries (fun a ↦ t * x a) := rescale_swHomogSeries x t
    rw [hHt_eq]
    exact swHomogSeries_mul_swElemPoly (fun a ↦ t * x a)
  have hDF : Matrix.det ((1 : Matrix α α (PowerSeries R)) -
      (PowerSeries.X : PowerSeries R) • Matrix.map (swTransferMatrix x t) PowerSeries.C) * F = Et :=
    det_one_sub_smul_swTransferMatrix_mul_eq_swElemPoly x t hF0 hFderiv
  have hdet := one_sub_t_mul_det_one_sub_smul_swTransferMatrix x t
  have hEF : (E - PowerSeries.C t * Et) * F = (1 - PowerSeries.C t) * Et := by
    calc
      (E - PowerSeries.C t * Et) * F
        = ((1 - PowerSeries.C t) *
            Matrix.det ((1 : Matrix α α (PowerSeries R)) -
              (PowerSeries.X : PowerSeries R) •
                Matrix.map (swTransferMatrix x t) PowerSeries.C)) * F := by rw [hdet]
      _ = (1 - PowerSeries.C t) * Et := by rw [mul_assoc, hDF]
  have hKF_unreg : (Ht - PowerSeries.C t * H) * F = (1 - PowerSeries.C t) * H := by
    have hmul := congrArg ((H * Ht) * ·) hEF
    have hLHS : (H * Ht) * ((E - PowerSeries.C t * Et) * F) = (Ht - PowerSeries.C t * H) * F := by
      calc
        (H * Ht) * ((E - PowerSeries.C t * Et) * F)
          = ((H * E) * Ht - PowerSeries.C t * H * (Ht * Et)) * F := by ring
        _ = (Ht - PowerSeries.C t * H) * F := by rw [hH_E, hHt_Et, one_mul, mul_one]
    have hRHS : (H * Ht) * ((1 - PowerSeries.C t) * Et) = (1 - PowerSeries.C t) * H := by
      calc
        (H * Ht) * ((1 - PowerSeries.C t) * Et)
          = (1 - PowerSeries.C t) * H * (Ht * Et) := by ring
        _ = (1 - PowerSeries.C t) * H := by rw [hHt_Et, mul_one]
    rw [hLHS, hRHS] at hmul
    exact hmul
  have hC1 : (1 - PowerSeries.C t : PowerSeries R) = PowerSeries.C (1 - t) := by
    rw [map_sub, map_one]
  have hK_eq : (1 - PowerSeries.C t) * K = Ht - PowerSeries.C t * H := by
    rw [hC1]
    ext m
    rw [PowerSeries.coeff_C_mul]
    conv_rhs => rw [map_sub, PowerSeries.coeff_C_mul]
    rcases m with _ | _ | k
    · have h0 : PowerSeries.coeff 0 H = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_swHomogSeries]
      simp [K, Ht, h0]
    · simp [K, Ht]
    · have hgeom : (1 - t) * ∑ r ∈ Finset.Icc 1 (k + 1), t ^ r = t - t ^ (k + 2) := by
        induction k with
        | zero => simp; ring
        | succ n ih =>
          have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
            ext a; simp; omega
          rw [hIcc, Finset.sum_insert (by simp), mul_add, ih, pow_succ]
          ring
      have hK_coeff :
          PowerSeries.coeff (k + 2) K =
            - ((∑ r ∈ Finset.Icc 1 (k + 1), t ^ r) * PowerSeries.coeff (k + 2) H) := by
        simp [K]
      have hHt_coeff :
          PowerSeries.coeff (k + 2) Ht = t ^ (k + 2) * PowerSeries.coeff (k + 2) H := by
        simp [Ht, coeff_rescale]
      rw [hK_coeff, hHt_coeff, mul_neg, ← mul_assoc, hgeom]
      ring
  have h1t : (1 - PowerSeries.C t) * (K * F) = (1 - PowerSeries.C t) * H := by
    rw [← mul_assoc, hK_eq]
    exact hKF_unreg
  ext m
  have hm := congrArg (PowerSeries.coeff m) h1t
  rw [hC1, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hm
  have hdiff0 : (1 - t) * (PowerSeries.coeff m (K * F) - PowerSeries.coeff m H) = 0 := by
    rw [mul_sub, hm, sub_self]
  exact sub_eq_zero.mp (ht _ hdiff0)

private lemma X_mul_derivative_invOfUnit_one_sub {R : Type*} [CommRing R] (r : R) :
    PowerSeries.X *
        PowerSeries.derivative (PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X) 1) =
      PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X) 1 *
        PowerSeries.mk fun k ↦ if k = 0 then 0 else r ^ k := by
  let p : PowerSeries R := 1 - PowerSeries.C r * PowerSeries.X
  let q : PowerSeries R := PowerSeries.invOfUnit p 1
  have hpq : p * q = 1 := PowerSeries.mul_invOfUnit p 1 (by simp [p])
  have hp_d : PowerSeries.X * PowerSeries.derivative p =
      - p * PowerSeries.mk fun k ↦ if k = 0 then 0 else r ^ k := by
    simpa [swElemPoly_def, p] using X_mul_derivative_swElemPoly (fun _ : Fin 1 ↦ r)
  have h0 : p * PowerSeries.derivative q + q * PowerSeries.derivative p = 0 := by
    have hd := congrArg PowerSeries.derivative hpq
    simpa [Derivation.leibniz, smul_eq_mul] using hd
  calc
    PowerSeries.X * PowerSeries.derivative q
      = (q * p) * (PowerSeries.X * PowerSeries.derivative q) := by
          rw [mul_comm q p, hpq, one_mul]
    _ = q * (PowerSeries.X * (p * PowerSeries.derivative q)) := by ring
    _ = q * (PowerSeries.X * (- (q * PowerSeries.derivative p))) := by
          rw [eq_neg_of_add_eq_zero_left h0]
    _ = - q * (q * (PowerSeries.X * PowerSeries.derivative p)) := by ring
    _ = - q * (q * (- p * PowerSeries.mk fun k ↦ if k = 0 then 0 else r ^ k)) := by rw [hp_d]
    _ = (q * p) * (q * PowerSeries.mk fun k ↦ if k = 0 then 0 else r ^ k) := by ring
    _ = q * PowerSeries.mk fun k ↦ if k = 0 then 0 else r ^ k := by
          rw [mul_comm q p, hpq, one_mul]

/-- Non-vacuity witness over `ℤ` for `Fin 1` at `x = ![1]` and `t = 2`, witnessing every
hypothesis and conclusion of `Matrix.one_sub_sum_Icc_mul_eq_swHomogSeries`. -/
theorem swTransferMatrix_fin_one_witness :
    ∃ (F : PowerSeries ℤ),
      PowerSeries.constantCoeff F = 1 ∧
      PowerSeries.X * PowerSeries.derivative F =
        F * PowerSeries.mk (fun k ↦
          if k = 0 then 0
          else Matrix.trace (swTransferMatrix ![1] (2 : ℤ) ^ k) -
            (2 : ℤ) ^ k * ∑ a : Fin 1, (![1] a : ℤ) ^ k) ∧
      Matrix.det ((1 : Matrix (Fin 1) (Fin 1) (PowerSeries ℤ)) -
          (PowerSeries.X : PowerSeries ℤ) •
            Matrix.map (swTransferMatrix ![1] (2 : ℤ)) PowerSeries.C) * F =
        swElemPoly (fun a ↦ (2 : ℤ) * ![1] a) ∧
      (1 - PowerSeries.mk fun m ↦
          if m < 2 then 0
          else (∑ r ∈ Finset.Icc 1 (m - 1), (2 : ℤ) ^ r) *
            PowerSeries.coeff m (swHomogSeries ![1])) * F =
        swHomogSeries ![1] := by
  let x : Fin 1 → ℤ := ![1]
  let t : ℤ := 2
  let p2 : PowerSeries ℤ := 1 - PowerSeries.C (2 : ℤ) * PowerSeries.X
  let q3 : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X) 1
  have hF0 : PowerSeries.constantCoeff (p2 * q3) = 1 := by simp [p2, q3]
  have hT_eq : swTransferMatrix x t = Matrix.diagonal (fun _ ↦ (3 : ℤ)) := by
    ext a b; fin_cases a; fin_cases b; simp [swTransferMatrix_apply, x, t]
  have hFderiv : PowerSeries.X * PowerSeries.derivative (p2 * q3) =
      (p2 * q3) * PowerSeries.mk fun k ↦
        if k = 0 then 0 else Matrix.trace (swTransferMatrix x t ^ k) -
          t ^ k * ∑ a : Fin 1, x a ^ k := by
    have hp2_d : PowerSeries.X * PowerSeries.derivative p2 =
        - p2 * PowerSeries.mk fun k ↦ if k = 0 then 0 else (2 : ℤ) ^ k := by
      simpa [swElemPoly_def, p2] using X_mul_derivative_swElemPoly (fun _ : Fin 1 ↦ (2 : ℤ))
    have hq3_d : PowerSeries.X * PowerSeries.derivative q3 =
        q3 * PowerSeries.mk fun k ↦ if k = 0 then 0 else (3 : ℤ) ^ k :=
      X_mul_derivative_invOfUnit_one_sub (3 : ℤ)
    have hdiff :
        (PowerSeries.mk fun k ↦ if k = 0 then 0 else (3 : ℤ) ^ k) -
          (PowerSeries.mk fun k ↦ if k = 0 then 0 else (2 : ℤ) ^ k) =
        PowerSeries.mk fun k ↦
          if k = 0 then 0
          else Matrix.trace (swTransferMatrix x t ^ k) - t ^ k * ∑ a : Fin 1, x a ^ k := by
      ext k
      cases k with
      | zero => simp
      | succ m => simp [hT_eq, Matrix.diagonal_pow, Matrix.trace_diagonal, x, t]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    calc
      PowerSeries.X * (p2 * PowerSeries.derivative q3) +
          PowerSeries.X * (q3 * PowerSeries.derivative p2)
        = p2 * (PowerSeries.X * PowerSeries.derivative q3) +
            q3 * (PowerSeries.X * PowerSeries.derivative p2) := by ring
      _ = (p2 * q3) * ((PowerSeries.mk fun k ↦ if k = 0 then 0 else (3 : ℤ) ^ k) -
            (PowerSeries.mk fun k ↦ if k = 0 then 0 else (2 : ℤ) ^ k)) := by
            rw [hq3_d, hp2_d]; ring
      _ = (p2 * q3) * PowerSeries.mk fun k ↦
            if k = 0 then 0
            else Matrix.trace (swTransferMatrix x t ^ k) - t ^ k * ∑ a : Fin 1, x a ^ k := by
            rw [hdiff]
  refine ⟨p2 * q3, hF0, hFderiv,
    det_one_sub_smul_swTransferMatrix_mul_eq_swElemPoly x t hF0 hFderiv,
    one_sub_sum_Icc_mul_eq_swHomogSeries x t (fun u hu ↦ by omega) hF0 hFderiv⟩

end Matrix
