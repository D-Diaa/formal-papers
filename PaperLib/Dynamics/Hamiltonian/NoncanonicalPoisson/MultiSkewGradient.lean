module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Alternating.Curry
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Multi-Skew-Gradient Vector Fields, Nambu Brackets, and Pullback Extensions

standard Lean axioms algebraic and analytic theory of multi-skew-gradient contractions and vector
fields
defined by alternating `(m + 1)`-forms, including conservation of all `m` invariants along
integral curves, specializations to `m = 1` skew-symmetric matrix operators and `m = 2, n = 3`
Nambu mechanics via `Matrix.detRowAlternating`, the McLachlan–Quispel–Robidoux representation
existence theorem via biorthogonal functionals, linear pullback / block-matrix phase-space
extensions, and concrete non-vacuity and sharpness witnesses.

## Main declarations

- **Multi-skew contractions**: `PaperLib.Dynamics.multiSkewVec`,
  `PaperLib.Dynamics.multiSkewVec_def`,
  `PaperLib.Dynamics.multiSkewVec_apply`, `PaperLib.Dynamics.dotProduct_multiSkewVec`,
  `PaperLib.Dynamics.multiSkewVec_coord`, `PaperLib.Dynamics.dotProduct_multiSkewVec_self`,
  `PaperLib.Dynamics.multiSkewVec_eq_zero_of_eq`, `PaperLib.Dynamics.multiSkewVec_swap`,
  `PaperLib.Dynamics.multiSkewVec_zero`, `PaperLib.Dynamics.multiSkewVec_add`,
  `PaperLib.Dynamics.multiSkewVec_neg`, `PaperLib.Dynamics.multiSkewVec_smul`.
- **Multi-skew-gradient vector fields**: `PaperLib.Dynamics.multiSkewHamiltonianVec`,
  `PaperLib.Dynamics.multiSkewHamiltonianVec_def`,
  `PaperLib.Dynamics.multiSkewHamiltonianVec_apply`,
  `PaperLib.Dynamics.dotProduct_grad_multiSkewHamiltonianVec`,
  `PaperLib.Dynamics.hasDerivAt_comp_multiSkewHamiltonianVec`,
  `PaperLib.Dynamics.apply_eq_of_hasDerivAt_multiSkewHamiltonianVec`.
- **Specializations (`m = 1` & `m = 2, n = 3`)**: `PaperLib.Dynamics.alternatingOfSkewMatrix`,
  `PaperLib.Dynamics.alternatingOfSkewMatrix_def`,
  `PaperLib.Dynamics.alternatingOfSkewMatrix_apply`,
  `PaperLib.Dynamics.alternatingOfSkewMatrixReal`,
  `PaperLib.Dynamics.alternatingOfSkewMatrixReal_def`,
  `PaperLib.Dynamics.alternatingOfSkewMatrixReal_apply`,
  `PaperLib.Dynamics.multiSkewVec_alternatingOfSkewMatrix`,
  `PaperLib.Dynamics.multiSkewVec_alternatingOfSkewMatrix_singleton`,
  `PaperLib.Dynamics.multiSkewVec_alternatingOfSkewMatrixReal`,
  `PaperLib.Dynamics.multiSkewHamiltonianVec_alternatingOfSkewMatrixReal`,
  `PaperLib.Dynamics.detAlternating3`, `PaperLib.Dynamics.detAlternating3_def`,
  `PaperLib.Dynamics.detAlternating3_apply`,
  `PaperLib.Dynamics.multiSkewVec_detAlternating3`,
  `PaperLib.Dynamics.multiSkewHamiltonianVec_detAlternating3`,
  `PaperLib.Dynamics.multiSkewHamiltonianVec_detAlternating3_pair`.
- **McLachlan–Quispel–Robidoux representation existence**:
  `PaperLib.Dynamics.exists_alternatingMap_multiSkewVec_eq`,
  `PaperLib.Dynamics.exists_multiSkewHamiltonianVec_eq_at`,
  `PaperLib.Dynamics.exists_multiSkewHamiltonianVec_eq`.
- **Pullback / phase-space extension**: `PaperLib.Dynamics.dotProduct_multiSkewVec_compLinearMap`,
  `PaperLib.Dynamics.extTransposeL`, `PaperLib.Dynamics.extTransposeL_def`,
  `PaperLib.Dynamics.extTransposeL_apply`,
  `PaperLib.Dynamics.extTransposeL_sum_elim`,
  `PaperLib.Dynamics.multiSkewVec_compLinearMap_extTransposeL`,
  `PaperLib.Dynamics.dotProduct_multiSkewVec_compLinearMap_extTransposeL_self`,
  `PaperLib.Dynamics.alternatingOfSkewMatrix_compLinearMap_extTransposeL`,
  `PaperLib.Dynamics.transpose_fromBlocks_extTransposeL`.
- **Witnesses**: `PaperLib.Dynamics.nambuTopEnergy`, `PaperLib.Dynamics.nambuTopEnergy_def`,
  `PaperLib.Dynamics.nambuTopEnergy_apply`, `PaperLib.Dynamics.contDiff_nambuTopEnergy`,
  `PaperLib.Dynamics.grad_nambuTopEnergy`, `PaperLib.Dynamics.multiSkewHamiltonianVec_nambuTop`,
  `PaperLib.Dynamics.multiSkewHamiltonianVec_nambuTop_ne_zero`,
  `PaperLib.Dynamics.nambuTop_conserved_of_hasDerivAt`,
  `PaperLib.Dynamics.divergence_nambuTop_eq_zero`,
  `PaperLib.Dynamics.exists_multiSkewVec_ne_zero`,
  `PaperLib.Dynamics.not_exists_multiSkewHamiltonianVec_sq_coord`,
  `PaperLib.Dynamics.not_exists_alternatingMap_multiSkewVec_eq_of_dotProduct_ne_zero`,
  `PaperLib.Dynamics.exists_linearIndependent_not_exists_alternatingMap_multiSkewVec_eq`.
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix

/-! ### Multi-skew contractions -/

section MultiSkewVec

section Semiring

variable {R ι : Type*} [CommSemiring R] [DecidableEq ι] {m : ℕ}

/-- Vector contraction of an alternating `(m + 1)`-form `S` on `ι → R` against an `m`-tuple of
vectors `vs : Fin m → ι → R`, whose `i`-th coordinate is `S (Fin.cons (Pi.single i 1) vs)`. -/
@[expose]
def multiSkewVec (S : AlternatingMap R (ι → R) R (Fin (m + 1))) (vs : Fin m → ι → R) : ι → R :=
  fun i ↦ S (Fin.cons (Pi.single i 1) vs)

/-- Definitional unfolding of `PaperLib.Dynamics.multiSkewVec`. -/
theorem multiSkewVec_def (S : AlternatingMap R (ι → R) R (Fin (m + 1))) (vs : Fin m → ι → R) :
    multiSkewVec S vs = fun i ↦ S (Fin.cons (Pi.single i 1) vs) := by rfl

/-- Coordinate evaluation of `PaperLib.Dynamics.multiSkewVec`. -/
@[simp, grind =]
theorem multiSkewVec_apply (S : AlternatingMap R (ι → R) R (Fin (m + 1))) (vs : Fin m → ι → R)
    (i : ι) : multiSkewVec S vs i = S (Fin.cons (Pi.single i 1) vs) := by rfl

/-- Pairing `u` against `multiSkewVec S vs` evaluates `S (Fin.cons u vs)`. -/
theorem dotProduct_multiSkewVec [Fintype ι] (S : AlternatingMap R (ι → R) R (Fin (m + 1)))
    (u : ι → R) (vs : Fin m → ι → R) :
    dotProduct u (multiSkewVec S vs) = S (Fin.cons u vs) := by
  have hu : u = ∑ i : ι, u i • Pi.single i (1 : R) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  let ev : (ι → R) →ₗ[R] R :=
    { toFun := fun x ↦ S (Fin.cons x vs)
      map_add' := fun x y ↦ S.map_vecCons_add vs x y
      map_smul' := fun c x ↦ S.map_vecCons_smul vs c x }
  change dotProduct u (multiSkewVec S vs) = ev u
  conv_rhs => rw [hu, map_sum]
  simp only [map_smul, smul_eq_mul, ev]
  rfl

/-- Coordinate tensor expansion of `multiSkewVec S vs i` over multi-indices `j : Fin m → ι`. -/
theorem multiSkewVec_coord [Fintype ι] (S : AlternatingMap R (ι → R) R (Fin (m + 1)))
    (vs : Fin m → ι → R) (i : ι) :
    multiSkewVec S vs i =
      ∑ j : Fin m → ι,
        S (Fin.cons (Pi.single i 1) (fun r ↦ Pi.single (j r) 1)) * ∏ r : Fin m, vs r (j r) := by
  have hvs : vs = fun r ↦ ∑ k : ι, vs r k • Pi.single k (1 : R) := by
    funext r
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  change (S.curryLeft (Pi.single i 1)).toMultilinearMap vs = _
  conv_lhs => rw [hvs, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  rfl

/-- Orthogonality of `multiSkewVec S vs` to every input vector `vs r`. -/
theorem dotProduct_multiSkewVec_self [Fintype ι]
    (S : AlternatingMap R (ι → R) R (Fin (m + 1))) (vs : Fin m → ι → R) (r : Fin m) :
    dotProduct (vs r) (multiSkewVec S vs) = 0 := by
  rw [dotProduct_multiSkewVec]
  exact S.map_eq_zero_of_eq (Fin.cons (vs r) vs) (i := 0) (j := r.succ) rfl
    (Fin.succ_ne_zero r).symm

/-- Contraction against a tuple with two equal vectors vanishes. -/
theorem multiSkewVec_eq_zero_of_eq (S : AlternatingMap R (ι → R) R (Fin (m + 1)))
    {vs : Fin m → ι → R} {r s : Fin m} (hvs : vs r = vs s) (hrs : r ≠ s) :
    multiSkewVec S vs = 0 := by
  ext i
  rw [multiSkewVec_apply, Pi.zero_apply]
  exact S.map_eq_zero_of_eq (Fin.cons (Pi.single i 1) vs) (i := r.succ) (j := s.succ)
    (by simp [hvs]) (Fin.succ_inj.ne.mpr hrs)

/-- Contraction of the zero alternating form vanishes. -/
@[simp]
theorem multiSkewVec_zero (vs : Fin m → ι → R) :
    multiSkewVec (0 : AlternatingMap R (ι → R) R (Fin (m + 1))) vs = 0 := by rfl

/-- Additivity of `multiSkewVec` in the alternating form `S`. -/
@[simp]
theorem multiSkewVec_add (S₁ S₂ : AlternatingMap R (ι → R) R (Fin (m + 1)))
    (vs : Fin m → ι → R) :
    multiSkewVec (S₁ + S₂) vs = multiSkewVec S₁ vs + multiSkewVec S₂ vs := by rfl

/-- Scalar homogeneity of `multiSkewVec` in the alternating form `S`. -/
@[simp]
theorem multiSkewVec_smul (c : R) (S : AlternatingMap R (ι → R) R (Fin (m + 1)))
    (vs : Fin m → ι → R) :
    multiSkewVec (c • S) vs = c • multiSkewVec S vs := by rfl

end Semiring

section Ring

variable {R ι : Type*} [CommRing R] [DecidableEq ι] {m : ℕ}

/-- Negation of `multiSkewVec` in the alternating form `S`. -/
@[simp]
theorem multiSkewVec_neg (S : AlternatingMap R (ι → R) R (Fin (m + 1))) (vs : Fin m → ι → R) :
    multiSkewVec (-S) vs = -multiSkewVec S vs := by rfl

/-- Antisymmetry of `multiSkewVec S vs` under swapping two arguments `r ≠ s` of `vs`. -/
theorem multiSkewVec_swap (S : AlternatingMap R (ι → R) R (Fin (m + 1))) (vs : Fin m → ι → R)
    {r s : Fin m} (hrs : r ≠ s) :
    multiSkewVec S (vs ∘ Equiv.swap r s) = -multiSkewVec S vs := by
  ext i
  rw [multiSkewVec_apply, Pi.neg_apply, multiSkewVec_apply]
  have hcomp : Fin.cons (Pi.single i (1 : R)) (vs ∘ Equiv.swap r s) =
      Fin.cons (Pi.single i 1) vs ∘ Equiv.swap r.succ s.succ := by
    ext k
    cases k using Fin.cases with
    | zero =>
      simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r).symm (Fin.succ_ne_zero s).symm]
    | succ j =>
      rcases eq_or_ne j r with rfl | hjr <;> rcases eq_or_ne j s with rfl | hjs
      · exact absurd rfl hrs
      · simp [Equiv.swap_apply_left]
      · simp [Equiv.swap_apply_right]
      · simp [Equiv.swap_apply_of_ne_of_ne hjr hjs,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.ne.mpr hjr) (Fin.succ_inj.ne.mpr hjs)]
  rw [hcomp]
  exact S.map_swap _ (Fin.succ_inj.ne.mpr hrs)

end Ring

end MultiSkewVec

/-! ### Multi-skew-gradient vector fields and conservation along integral curves -/

section MultiSkewHamiltonian

variable {n m : ℕ}

/-- Multi-skew-gradient vector field generated by a state-dependent alternating `(m + 1)`-form `S`
and `m` scalar invariants `H : Fin m → (Fin n → ℝ) → ℝ`, given by
$X_{S, H}(x) = S(x)(\cdot, \nabla H_0(x), \dots, \nabla H_{m-1}(x))$. -/
@[expose]
noncomputable def multiSkewHamiltonianVec
    (S : (Fin n → ℝ) → AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin (m + 1)))
    (H : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  multiSkewVec (S x) (fun r ↦ grad (H r) x)

/-- Definitional unfolding of `PaperLib.Dynamics.multiSkewHamiltonianVec`. -/
theorem multiSkewHamiltonianVec_def
    (S : (Fin n → ℝ) → AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin (m + 1)))
    (H : Fin m → (Fin n → ℝ) → ℝ) :
    multiSkewHamiltonianVec S H = fun x ↦ multiSkewVec (S x) (fun r ↦ grad (H r) x) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.multiSkewHamiltonianVec`. -/
@[simp, grind =]
theorem multiSkewHamiltonianVec_apply
    (S : (Fin n → ℝ) → AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin (m + 1)))
    (H : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    multiSkewHamiltonianVec S H x = multiSkewVec (S x) (fun r ↦ grad (H r) x) := by rfl

/-- Pointwise orthogonality of every gradient `grad (H r) x` to `multiSkewHamiltonianVec S H x`. -/
theorem dotProduct_grad_multiSkewHamiltonianVec
    (S : (Fin n → ℝ) → AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin (m + 1)))
    (H : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (r : Fin m) :
    dotProduct (grad (H r) x) (multiSkewHamiltonianVec S H x) = 0 :=
  dotProduct_multiSkewVec_self (S x) (fun k ↦ grad (H k) x) r

/-- Instantaneous conservation: along any curve `γ` tangent to `multiSkewHamiltonianVec S H` at
`t`, any invariant `H r` differentiable at `γ t` has zero time derivative at `t`. -/
theorem hasDerivAt_comp_multiSkewHamiltonianVec
    {S : (Fin n → ℝ) → AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin (m + 1))}
    {H : Fin m → (Fin n → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (multiSkewHamiltonianVec S H (γ t)) t)
    {r : Fin m} (hHr : DifferentiableAt ℝ (H r) (γ t)) :
    HasDerivAt (fun s ↦ H r (γ s)) 0 t := by
  have hcomp := hHr.hasFDerivAt.comp_hasDerivAt t hγ
  rwa [fderiv_apply_eq_dotProduct_grad, dotProduct_grad_multiSkewHamiltonianVec] at hcomp

/-- Global conservation of first integrals: along any integral curve `γ` of
`multiSkewHamiltonianVec S H`, every differentiable invariant `H r` is constant along `γ`. -/
theorem apply_eq_of_hasDerivAt_multiSkewHamiltonianVec
    {S : (Fin n → ℝ) → AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin (m + 1))}
    {H : Fin m → (Fin n → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ}
    (hγ : ∀ t, HasDerivAt γ (multiSkewHamiltonianVec S H (γ t)) t)
    (r : Fin m) (hHr : Differentiable ℝ (H r)) (t₁ t₀ : ℝ) :
    H r (γ t₁) = H r (γ t₀) := by
  have hd : ∀ t, HasDerivAt (fun s ↦ H r (γ s)) 0 t :=
    fun t ↦ hasDerivAt_comp_multiSkewHamiltonianVec (hγ t) (hHr (γ t))
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t₁ t₀

end MultiSkewHamiltonian

/-! ### Specializations: `m = 1` skew-matrix operators and `m = 2, n = 3` Nambu mechanics -/

section Specializations

private lemma dotProduct_mulVec_self_of_skew {R ι : Type*} [Fintype ι] [CommRing R]
    {A : Matrix ι ι R} (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) (u : ι → R) :
    dotProduct u (A *ᵥ u) = 0 := by
  have hanti : ∀ i j : ι, A j i = -A i j := fun i j ↦ by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
  have hsum : dotProduct u (A *ᵥ u) = ∑ p : ι × ι, u p.1 * A p.1 p.2 * u p.2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]
  refine Finset.sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p hp hswap ↦ ?_) (by simp)
    Prod.swap_swap
  · simp only [Prod.fst_swap, Prod.snd_swap, hanti p.1 p.2]; ring
  · obtain ⟨i, j⟩ := p
    obtain rfl : i = j := congrArg Prod.fst hswap.symm
    simp [hdiag] at hp

/-- Alternating `2`-form on `Fin n → R` associated to an alternating matrix `A` (`Aᵀ = -A` and
`∀ i, A i i = 0`) over any commutative ring `R`, sending `v` to `v 0 ⬝ᵥ A *ᵥ v 1`. -/
@[expose]
def alternatingOfSkewMatrix {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) : AlternatingMap R (Fin n → R) R (Fin 2) where
  toFun v := dotProduct (v 0) (A *ᵥ v 1)
  map_update_add' v i x y := by
    fin_cases i
    · simp [Function.update, add_dotProduct]
    · simp [Function.update, Matrix.mulVec_add, dotProduct_add]
  map_update_smul' v i c x := by
    fin_cases i
    · simp [Function.update, smul_dotProduct]
    · simp [Function.update, Matrix.mulVec_smul, dotProduct_smul]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change v 0 = v 1 at hv
      rw [hv]
      exact dotProduct_mulVec_self_of_skew hA hdiag (v 1)
    · change v 1 = v 0 at hv
      rw [← hv]
      exact dotProduct_mulVec_self_of_skew hA hdiag (v 1)
    · exact absurd rfl hij

/-- Definitional evaluation of `PaperLib.Dynamics.alternatingOfSkewMatrix`. -/
theorem alternatingOfSkewMatrix_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) :
    ⇑(alternatingOfSkewMatrix A hA hdiag) = fun v ↦ dotProduct (v 0) (A *ᵥ v 1) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.alternatingOfSkewMatrix`. -/
@[simp, grind =]
theorem alternatingOfSkewMatrix_apply {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0)
    (v : Fin 2 → Fin n → R) :
    alternatingOfSkewMatrix A hA hdiag v = dotProduct (v 0) (A *ᵥ v 1) := by rfl

/-- Real alternating `2`-form associated to a skew-symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ`
(`Aᵀ = -A`); diagonal vanishing follows automatically since `2 ≠ 0` in `ℝ`. -/
@[expose]
def alternatingOfSkewMatrixReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin 2) :=
  alternatingOfSkewMatrix A hA fun i ↦ by
    have h := congrFun (congrFun hA i) i
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith

/-- Definitional evaluation of `PaperLib.Dynamics.alternatingOfSkewMatrixReal`. -/
theorem alternatingOfSkewMatrixReal_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    ⇑(alternatingOfSkewMatrixReal A hA) = fun v ↦ dotProduct (v 0) (A *ᵥ v 1) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.alternatingOfSkewMatrixReal`. -/
@[simp, grind =]
theorem alternatingOfSkewMatrixReal_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A)
    (v : Fin 2 → Fin n → ℝ) :
    alternatingOfSkewMatrixReal A hA v = dotProduct (v 0) (A *ᵥ v 1) := by rfl

/-- Contracting `alternatingOfSkewMatrix A hA hdiag` against a `1`-tuple `vs` recovers the
matrix-vector product `A *ᵥ vs 0`. -/
theorem multiSkewVec_alternatingOfSkewMatrix {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0)
    (vs : Fin 1 → Fin n → R) :
    multiSkewVec (alternatingOfSkewMatrix A hA hdiag) vs = A *ᵥ vs 0 := by
  ext i
  rw [multiSkewVec_apply, alternatingOfSkewMatrix_apply]
  change dotProduct (Pi.single i (1 : R)) (A *ᵥ vs 0) = (A *ᵥ vs 0) i
  rw [single_dotProduct, one_mul]

/-- Contracting `alternatingOfSkewMatrix A hA hdiag` against `![v]` recovers `A *ᵥ v`. -/
theorem multiSkewVec_alternatingOfSkewMatrix_singleton {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) (v : Fin n → R) :
    multiSkewVec (alternatingOfSkewMatrix A hA hdiag) ![v] = A *ᵥ v :=
  multiSkewVec_alternatingOfSkewMatrix A hA hdiag ![v]

/-- Real specialization: `multiSkewVec (alternatingOfSkewMatrixReal A hA) vs = A *ᵥ vs 0`. -/
theorem multiSkewVec_alternatingOfSkewMatrixReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = -A) (vs : Fin 1 → Fin n → ℝ) :
    multiSkewVec (alternatingOfSkewMatrixReal A hA) vs = A *ᵥ vs 0 :=
  multiSkewVec_alternatingOfSkewMatrix A hA _ vs

/-- Every skew-symmetric non-canonical Hamiltonian vector field `noncanonicalHamiltonianVec J H` is
a `m = 1` multi-skew-gradient vector field via `alternatingOfSkewMatrixReal`. -/
theorem multiSkewHamiltonianVec_alternatingOfSkewMatrixReal {n : ℕ}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hJ : IsSkewSymmetricOperatorField J)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    multiSkewHamiltonianVec (fun y ↦ alternatingOfSkewMatrixReal (J y) (hJ y)) (fun _ ↦ H) x =
      noncanonicalHamiltonianVec J H x := by
  rw [multiSkewHamiltonianVec_apply, multiSkewVec_alternatingOfSkewMatrixReal,
    noncanonicalHamiltonianVec_def]

/-- The `3 × 3` determinant as an alternating `3`-form on `Fin 3 → R` over any commutative ring
`R`, defined via `Matrix.detRowAlternating`. -/
@[expose]
def detAlternating3 {R : Type*} [CommRing R] : AlternatingMap R (Fin 3 → R) R (Fin 3) :=
  Matrix.detRowAlternating

/-- Definitional unfolding of `PaperLib.Dynamics.detAlternating3` via `Matrix.detRowAlternating`. -/
theorem detAlternating3_def {R : Type*} [CommRing R] :
    (detAlternating3 : AlternatingMap R (Fin 3 → R) R (Fin 3)) = Matrix.detRowAlternating := by rfl

/-- Evaluation of `PaperLib.Dynamics.detAlternating3` on three row vectors equals `Matrix.det`. -/
@[simp, grind =]
theorem detAlternating3_apply {R : Type*} [CommRing R] (M : Fin 3 → Fin 3 → R) :
    detAlternating3 M = Matrix.det M := by rfl

/-- Contracting `detAlternating3` against `vs : Fin 2 → Fin 3 → R` recovers the 3D cross product
`vs 0 ⨯₃ vs 1` over any commutative ring `R`. -/
theorem multiSkewVec_detAlternating3 {R : Type*} [CommRing R] (vs : Fin 2 → Fin 3 → R) :
    multiSkewVec (detAlternating3 : AlternatingMap R (Fin 3 → R) R (Fin 3)) vs = vs 0 ⨯₃ vs 1 := by
  ext i
  have hcons : Fin.cons (Pi.single i (1 : R)) vs = ![Pi.single i 1, vs 0, vs 1] := by
    ext k
    fin_cases k <;> rfl
  rw [multiSkewVec_apply, detAlternating3_apply, hcons, ← triple_product_eq_det,
    single_dotProduct, one_mul]

/-- The `m = 2, n = 3` multi-skew-gradient vector field generated by `detAlternating3` and two
observables `H 0`, `H 1` is the Nambu flow `grad (H 0) x ⨯₃ grad (H 1) x`. -/
theorem multiSkewHamiltonianVec_detAlternating3 (H : Fin 2 → (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    multiSkewHamiltonianVec (fun _ ↦ detAlternating3) H x = grad (H 0) x ⨯₃ grad (H 1) x := by
  rw [multiSkewHamiltonianVec_apply, multiSkewVec_detAlternating3]

/-- Pair specialization of `multiSkewHamiltonianVec_detAlternating3` for two observables
`H₀, H₁`. -/
theorem multiSkewHamiltonianVec_detAlternating3_pair (H₀ H₁ : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) :
    multiSkewHamiltonianVec (fun _ ↦ detAlternating3) ![H₀, H₁] x = grad H₀ x ⨯₃ grad H₁ x :=
  multiSkewHamiltonianVec_detAlternating3 ![H₀, H₁] x

end Specializations

/-! ### McLachlan–Quispel–Robidoux representation existence -/

section RepresentationExistence

/-- **McLachlan–Quispel–Robidoux representation existence**: over any field `K` and finite index set
`ι`, every vector `f : ι → K` orthogonal to a linearly independent family `v : Fin m → ι → K` admits
an alternating `(m + 1)`-form `S` such that `multiSkewVec S v = f`. -/
theorem exists_alternatingMap_multiSkewVec_eq {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {m : ℕ} {v : Fin m → ι → K} (hv : LinearIndependent K v) {f : ι → K}
    (hf : ∀ r : Fin m, dotProduct f (v r) = 0) :
    ∃ S : AlternatingMap K (ι → K) K (Fin (m + 1)), multiSkewVec S v = f := by
  obtain ⟨φ, hφ⟩ := hv.exists_dual_forall_apply_eq_ite
  let L : (ι → K) →ₗ[K] (Fin (m + 1) → K) :=
    { toFun := fun u ↦ Fin.cons (dotProduct f u) (fun i ↦ φ i u)
      map_add' := fun u₁ u₂ ↦ by
        ext k
        cases k using Fin.cases with
        | zero => simp [dotProduct_add]
        | succ i => simp
      map_smul' := fun c u ↦ by
        ext k
        cases k using Fin.cases with
        | zero => simp [dotProduct_smul]
        | succ i => simp }
  let S : AlternatingMap K (ι → K) K (Fin (m + 1)) := Matrix.detRowAlternating.compLinearMap L
  refine ⟨S, ?_⟩
  have hS_eval (u : ι → K) : S (Fin.cons u v) = dotProduct f u := by
    let w : Fin (m + 1) → ι → K := Fin.cons u v
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun k ↦ L (w k)
    change M.det = dotProduct f u
    rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hsub : Mᵀ.submatrix Fin.succ (0 : Fin (m + 1)).succAbove = 1 := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.zero_succAbove, Matrix.one_apply]
      exact hφ i j
    have hrest : ∑ j : Fin m, (-1 : K) ^ (j.succ : ℕ) * Mᵀ 0 j.succ *
        (Mᵀ.submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : Mᵀ 0 j.succ = 0 := hf j
      rw [h0, mul_zero, zero_mul]
    have h00 : Mᵀ 0 0 = dotProduct f u := by rfl
    rw [hsub, Matrix.det_one, mul_one, h00, hrest, add_zero, Fin.val_zero, pow_zero, one_mul]
  ext i
  rw [multiSkewVec_apply, hS_eval, dotProduct_single, mul_one]

/-- Pointwise ODE representation: at any `x` where `(grad (H ·) x)` is linearly independent and
orthogonal to `f x`, there exists an alternating `(m + 1)`-form `S₀` with
`multiSkewVec S₀ (fun r ↦ grad (H r) x) = f x`. -/
theorem exists_multiSkewHamiltonianVec_eq_at {n m : ℕ}
    {H : Fin m → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hli : LinearIndependent ℝ (fun r ↦ grad (H r) x))
    (horth : ∀ r : Fin m, dotProduct (f x) (grad (H r) x) = 0) :
    ∃ S : (Fin n → ℝ) → AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin (m + 1)),
      multiSkewHamiltonianVec S H x = f x := by
  obtain ⟨S₀, hS₀⟩ := exists_alternatingMap_multiSkewVec_eq hli horth
  exact ⟨fun _ ↦ S₀, by rw [multiSkewHamiltonianVec_apply]; exact hS₀⟩

/-- Global ODE representation: if `(grad (H ·) x)` is linearly independent and orthogonal to `f x`
at every `x : Fin n → ℝ`, then `f = multiSkewHamiltonianVec S H` for some state-dependent
alternating `(m + 1)`-form field `S`. -/
theorem exists_multiSkewHamiltonianVec_eq {n m : ℕ}
    {H : Fin m → (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → Fin n → ℝ}
    (hli : ∀ x, LinearIndependent ℝ (fun r ↦ grad (H r) x))
    (horth : ∀ (x : Fin n → ℝ) (r : Fin m), dotProduct (f x) (grad (H r) x) = 0) :
    ∃ S : (Fin n → ℝ) → AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin (m + 1)),
      multiSkewHamiltonianVec S H = f := by
  choose S hS using fun x ↦ exists_alternatingMap_multiSkewVec_eq (hli x) (horth x)
  exact ⟨S, funext fun x ↦ by rw [multiSkewHamiltonianVec_apply]; exact hS x⟩

end RepresentationExistence

/-! ### Pullback and phase-space extension of multi-skew-gradient forms -/

section PullbackExtension

/-- Adjoint identity for pulling back a multi-skew contraction along a linear map `L`:
`u ⬝ᵥ multiSkewVec (S.compLinearMap L) gs = L u ⬝ᵥ multiSkewVec S (fun r ↦ L (gs r))`. -/
theorem dotProduct_multiSkewVec_compLinearMap {R ι ι' : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (L : (ι' → R) →ₗ[R] (ι → R)) (S : AlternatingMap R (ι → R) R (Fin (m + 1)))
    (u : ι' → R) (gs : Fin m → ι' → R) :
    dotProduct u (multiSkewVec (S.compLinearMap L) gs) =
      dotProduct (L u) (multiSkewVec S (fun r ↦ L (gs r))) := by
  rw [dotProduct_multiSkewVec, dotProduct_multiSkewVec, AlternatingMap.compLinearMap_apply]
  refine congrArg S (funext fun k ↦ ?_)
  cases k using Fin.cases <;> rfl

/-- The block linear pullback map `(ι ⊕ κ → R) →ₗ[R] (ι → R)` sending `(gx, gy)` to
`gx + Dᵀ *ᵥ gy`, representing total derivatives along an auxiliary coordinate relation `y = φ(x)`
with Jacobian matrix `D`. -/
@[expose]
def extTransposeL {R ι κ : Type*} [CommSemiring R] [Fintype κ] (D : Matrix κ ι R) :
    (ι ⊕ κ → R) →ₗ[R] (ι → R) where
  toFun g := (fun i ↦ g (Sum.inl i)) + Dᵀ *ᵥ (fun j ↦ g (Sum.inr j))
  map_add' g₁ g₂ := by
    ext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c g := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
      RingHom.id_apply, mul_left_comm, ← Finset.mul_sum]
    ring

/-- Definitional unfolding of `PaperLib.Dynamics.extTransposeL`. -/
theorem extTransposeL_def {R ι κ : Type*} [CommSemiring R] [Fintype κ] (D : Matrix κ ι R) :
    (extTransposeL D : (ι ⊕ κ → R) → (ι → R)) =
      fun g ↦ (fun i ↦ g (Sum.inl i)) + Dᵀ *ᵥ (fun j ↦ g (Sum.inr j)) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.extTransposeL`. -/
@[simp, grind =]
theorem extTransposeL_apply {R ι κ : Type*} [CommSemiring R] [Fintype κ] (D : Matrix κ ι R)
    (g : ι ⊕ κ → R) :
    extTransposeL D g = (fun i ↦ g (Sum.inl i)) + Dᵀ *ᵥ (fun j ↦ g (Sum.inr j)) := by rfl

/-- Block evaluation of `PaperLib.Dynamics.extTransposeL` on `Sum.elim gx gy`. -/
theorem extTransposeL_sum_elim {R ι κ : Type*} [CommSemiring R] [Fintype κ] (D : Matrix κ ι R)
    (gx : ι → R) (gy : κ → R) :
    extTransposeL D (Sum.elim gx gy) = gx + Dᵀ *ᵥ gy := by rfl

/-- **Phase-space extension theorem**: pulling back an alternating `(m + 1)`-form `S` along
`extTransposeL D` lifts `f := multiSkewVec S (fun r ↦ extTransposeL D (gs r))` to the block
extended vector field `Sum.elim f (D *ᵥ f)` on `ι ⊕ κ → R`. -/
theorem multiSkewVec_compLinearMap_extTransposeL {R ι κ : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m : ℕ}
    (D : Matrix κ ι R) (S : AlternatingMap R (ι → R) R (Fin (m + 1))) (gs : Fin m → ι ⊕ κ → R) :
    multiSkewVec (S.compLinearMap (extTransposeL D)) gs =
      Sum.elim (multiSkewVec S (fun r ↦ extTransposeL D (gs r)))
        (D *ᵥ multiSkewVec S (fun r ↦ extTransposeL D (gs r))) := by
  let f : ι → R := multiSkewVec S (fun r ↦ extTransposeL D (gs r))
  have hdot (u : ι ⊕ κ → R) :
      dotProduct u (multiSkewVec (S.compLinearMap (extTransposeL D)) gs) =
        dotProduct u (Sum.elim f (D *ᵥ f)) := by
    rw [dotProduct_multiSkewVec_compLinearMap, extTransposeL_apply, add_dotProduct,
      dotProduct_comm (Dᵀ *ᵥ fun j ↦ u (Sum.inr j)) f, Matrix.dotProduct_transpose_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, f]
  ext z
  have hz := hdot (Pi.single z 1)
  simpa only [single_dotProduct, one_mul] using hz

/-- Every extended invariant vector `gs r` on `ι ⊕ κ → R` is orthogonal to the pulled-back vector
field `Sum.elim f (D *ᵥ f)`. -/
theorem dotProduct_multiSkewVec_compLinearMap_extTransposeL_self {R ι κ : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {m : ℕ}
    (D : Matrix κ ι R) (S : AlternatingMap R (ι → R) R (Fin (m + 1)))
    (gs : Fin m → ι ⊕ κ → R) (r : Fin m) :
    dotProduct (gs r)
        (Sum.elim (multiSkewVec S (fun k ↦ extTransposeL D (gs k)))
          (D *ᵥ multiSkewVec S (fun k ↦ extTransposeL D (gs k)))) = 0 := by
  classical
  rw [← multiSkewVec_compLinearMap_extTransposeL]
  exact dotProduct_multiSkewVec_self (S.compLinearMap (extTransposeL D)) gs r

/-- In the `m = 1` matrix case, pulling back `alternatingOfSkewMatrix J hJ hdiag` along
`extTransposeL D` corresponds to the skew-symmetric block matrix
`Matrix.fromBlocks J (J * Dᵀ) (D * J) (D * J * Dᵀ)`. -/
theorem alternatingOfSkewMatrix_compLinearMap_extTransposeL {R : Type*} [CommRing R] {n k : ℕ}
    (D : Matrix (Fin k) (Fin n) R) (J : Matrix (Fin n) (Fin n) R)
    (hJ : Jᵀ = -J) (hdiag : ∀ i, J i i = 0) (v : Fin 2 → Fin n ⊕ Fin k → R) :
    (alternatingOfSkewMatrix J hJ hdiag).compLinearMap (extTransposeL D) v =
      dotProduct (v 0) (Matrix.fromBlocks J (J * Dᵀ) (D * J) (D * J * Dᵀ) *ᵥ v 1) := by
  rw [AlternatingMap.compLinearMap_apply, alternatingOfSkewMatrix_apply, extTransposeL_apply,
    extTransposeL_apply, add_dotProduct]
  have h1 : dotProduct (fun i ↦ v 0 (Sum.inl i)) (J *ᵥ ((fun i ↦ v 1 (Sum.inl i)) +
      Dᵀ *ᵥ (fun j ↦ v 1 (Sum.inr j)))) =
      dotProduct (fun i ↦ v 0 (Sum.inl i))
        (J *ᵥ (fun i ↦ v 1 (Sum.inl i)) + (J * Dᵀ) *ᵥ (fun j ↦ v 1 (Sum.inr j))) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have h2 : dotProduct (Dᵀ *ᵥ (fun j ↦ v 0 (Sum.inr j))) (J *ᵥ ((fun i ↦ v 1 (Sum.inl i)) +
      Dᵀ *ᵥ (fun j ↦ v 1 (Sum.inr j)))) =
      dotProduct (fun j ↦ v 0 (Sum.inr j))
        ((D * J) *ᵥ (fun i ↦ v 1 (Sum.inl i)) + (D * J * Dᵀ) *ᵥ (fun j ↦ v 1 (Sum.inr j))) := by
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [h1, h2]
  have hv1 : v 1 = Sum.elim (fun i ↦ v 1 (Sum.inl i)) (fun j ↦ v 1 (Sum.inr j)) := by
    ext (i | j) <;> rfl
  conv_rhs => rw [hv1, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply]

/-- Skew-symmetry of the extended block matrix `Matrix.fromBlocks J (J * Dᵀ) (D * J) (D * J * Dᵀ)`
whenever `Jᵀ = -J`. -/
theorem transpose_fromBlocks_extTransposeL {R : Type*} [CommRing R] {n k : ℕ}
    (D : Matrix (Fin k) (Fin n) R) {J : Matrix (Fin n) (Fin n) R} (hJ : Jᵀ = -J) :
    (Matrix.fromBlocks J (J * Dᵀ) (D * J) (D * J * Dᵀ))ᵀ =
      -Matrix.fromBlocks J (J * Dᵀ) (D * J) (D * J * Dᵀ) := by
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.transpose_mul, hJ,
    Matrix.mul_assoc]

end PullbackExtension

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Second quadratic invariant $H_1(x) = \frac{1}{2}(x_0^2 + 2 x_1^2 + 3 x_2^2)$ for the 3D
Nambu symmetric top, paired with `PaperLib.Dynamics.rigidBodyCasimir`. -/
@[expose]
noncomputable def nambuTopEnergy (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2)

/-- Definitional unfolding of `PaperLib.Dynamics.nambuTopEnergy`. -/
theorem nambuTopEnergy_def :
    nambuTopEnergy = fun x : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.nambuTopEnergy`. -/
@[simp, grind =]
theorem nambuTopEnergy_apply (x : Fin 3 → ℝ) :
    nambuTopEnergy x = (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2) := by rfl

/-- `PaperLib.Dynamics.nambuTopEnergy` is of class `C^2` (hence differentiable) on $\mathbb{R}^3$.
-/
theorem contDiff_nambuTopEnergy : ContDiff ℝ 2 nambuTopEnergy := by
  have hc : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : Fin 3 → ℝ ↦ x i ^ 2) :=
    fun i ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).pow 2
  exact contDiff_const.mul
    (((hc 0).add (contDiff_const.mul (hc 1))).add (contDiff_const.mul (hc 2)))

/-- Explicit gradient of `PaperLib.Dynamics.nambuTopEnergy`: $\nabla H_1(x) = (x_0, 2x_1, 3x_2)$. -/
theorem grad_nambuTopEnergy (x : Fin 3 → ℝ) :
    grad nambuTopEnergy x = ![x 0, 2 * x 1, 3 * x 2] := by
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y i) x :=
    fun i ↦ differentiableAt_apply i x
  have hpow : ∀ i : Fin 3, (fun y : Fin 3 → ℝ ↦ y i ^ 2) = fun y ↦ y i * y i :=
    fun i ↦ funext fun y ↦ sq (y i)
  have hd2 : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y i ^ 2) x :=
    fun i ↦ hpow i ▸ (hd i).fun_mul (hd i)
  have hsq : ∀ (k i : Fin 3),
      partialDeriv k (fun y : Fin 3 → ℝ ↦ y i ^ 2) x = if k = i then 2 * x i else 0 := by
    intro k i
    rw [hpow i, partialDeriv_mul k (hd i) (hd i)]
    by_cases hki : k = i
    · subst hki; rw [partialDeriv_coord_self]; simp; ring
    · rw [partialDeriv_coord_of_ne hki]; simp [hki]
  ext k
  rw [grad_apply]
  change partialDeriv k (fun y : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + 2 * y 1 ^ 2 + 3 * y 2 ^ 2))
    x = ![x 0, 2 * x 1, 3 * x 2] k
  rw [partialDeriv_const_mul,
    partialDeriv_add k ((hd2 0).fun_add ((hd2 1).const_mul 2)) ((hd2 2).const_mul 3),
    partialDeriv_add k (hd2 0) ((hd2 1).const_mul 2),
    partialDeriv_const_mul, partialDeriv_const_mul, hsq k 0, hsq k 1, hsq k 2]
  fin_cases k <;> simp
  ring

/-- Coordinate formula for the 3D Nambu symmetric-top flow generated by `detAlternating3`,
`rigidBodyCasimir`, and `nambuTopEnergy`: $(x_1 x_2, -2 x_0 x_2, x_0 x_1)$. -/
theorem multiSkewHamiltonianVec_nambuTop (x : Fin 3 → ℝ) :
    multiSkewHamiltonianVec (fun _ ↦ detAlternating3) ![rigidBodyCasimir, nambuTopEnergy] x =
      ![x 1 * x 2, -2 * x 0 * x 2, x 0 * x 1] := by
  rw [multiSkewHamiltonianVec_detAlternating3_pair, grad_rigidBodyCasimir, grad_nambuTopEnergy,
    rigidBodyKernelField_def]
  ext i
  fin_cases i <;> simp <;> ring

/-- Non-vanishing witness for the 3D Nambu symmetric-top vector field at `(1, 1, 1)`. -/
theorem multiSkewHamiltonianVec_nambuTop_ne_zero :
    multiSkewHamiltonianVec (fun _ ↦ detAlternating3) ![rigidBodyCasimir, nambuTopEnergy]
      ![1, 1, 1] ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  rw [multiSkewHamiltonianVec_nambuTop] at h1
  norm_num at h1

/-- Positive Nambu witness: along any integral curve `γ` of the symmetric-top Nambu flow, both
`rigidBodyCasimir` and `nambuTopEnergy` are conserved for all `t₁, t₀ : ℝ`. -/
theorem nambuTop_conserved_of_hasDerivAt {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t, HasDerivAt γ (multiSkewHamiltonianVec (fun _ ↦ detAlternating3)
      ![rigidBodyCasimir, nambuTopEnergy] (γ t)) t) (t₁ t₀ : ℝ) :
    rigidBodyCasimir (γ t₁) = rigidBodyCasimir (γ t₀) ∧
      nambuTopEnergy (γ t₁) = nambuTopEnergy (γ t₀) :=
  ⟨apply_eq_of_hasDerivAt_multiSkewHamiltonianVec hγ 0
      (contDiff_rigidBodyCasimir.differentiable (by norm_num)) t₁ t₀,
    apply_eq_of_hasDerivAt_multiSkewHamiltonianVec hγ 1
      (contDiff_nambuTopEnergy.differentiable (by norm_num)) t₁ t₀⟩

/-- The 3D Nambu symmetric-top vector field is divergence-free everywhere on $\mathbb{R}^3$. -/
theorem divergence_nambuTop_eq_zero (x : Fin 3 → ℝ) :
    divergence (multiSkewHamiltonianVec (fun _ ↦ detAlternating3)
      ![rigidBodyCasimir, nambuTopEnergy]) x = 0 := by
  have heq : multiSkewHamiltonianVec (fun _ ↦ detAlternating3) ![rigidBodyCasimir, nambuTopEnergy] =
      fun y ↦ grad rigidBodyCasimir y ⨯₃ grad nambuTopEnergy y :=
    funext fun y ↦ multiSkewHamiltonianVec_detAlternating3_pair _ _ y
  rw [heq]
  exact divergence_crossProduct_grad_eq_zero (contDiff_rigidBodyCasimir.contDiffAt (x := x))
    (contDiff_nambuTopEnergy.contDiffAt (x := x))

/-- Universal `[Nontrivial]` non-vacuity witness: over any nontrivial commutative ring `R`,
`multiSkewVec detAlternating3 ![Pi.single 0 1, Pi.single 1 1]` is nonzero. -/
theorem exists_multiSkewVec_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (S : AlternatingMap R (Fin 3 → R) R (Fin 3)) (vs : Fin 2 → Fin 3 → R),
      multiSkewVec S vs ≠ 0 := by
  refine ⟨detAlternating3, ![Pi.single 0 1, Pi.single 1 1], fun h ↦ ?_⟩
  have h2 := congrFun h 2
  rw [multiSkewVec_detAlternating3] at h2
  simp at h2

/-- Sharpness witness (linear-dependence obstruction): on `Fin 2 → ℝ`, `f(x) = ![1, 0]` and
`H₀(x) = x 1 ^ 2` satisfy `dotProduct (grad H₀ x) (f x) = 0` everywhere, yet `grad H₀ 0 = 0`, so
`f` cannot be represented as `multiSkewHamiltonianVec S (fun _ ↦ H₀)` at `x = 0`. -/
theorem not_exists_multiSkewHamiltonianVec_sq_coord :
    (∀ x : Fin 2 → ℝ, dotProduct (grad (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) x) ![1, 0] = 0) ∧
      grad (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) 0 = 0 ∧
      ¬ ∃ S : (Fin 2 → ℝ) → AlternatingMap ℝ (Fin 2 → ℝ) ℝ (Fin 2),
        multiSkewHamiltonianVec S (fun _ ↦ fun y : Fin 2 → ℝ ↦ y 1 ^ 2) 0 = ![1, 0] := by
  have hgrad : ∀ x : Fin 2 → ℝ, grad (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) x = ![0, 2 * x 1] := by
    intro x
    have hd : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x := differentiableAt_apply 1 x
    have hpow : (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) = fun y ↦ y 1 * y 1 := funext fun y ↦ sq (y 1)
    ext k
    rw [grad_apply, hpow, partialDeriv_mul k hd hd]
    match k with
    | 0 =>
      rw [partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      simp
    | 1 =>
      rw [partialDeriv_coord_self]
      simp
      ring
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [hgrad x, dotProduct, Fin.sum_univ_two]
    simp
  · rw [hgrad 0]
    ext k
    match k with
    | 0 => simp
    | 1 => simp
  · rintro ⟨S, hS⟩
    have h0 := congrFun hS 0
    rw [multiSkewHamiltonianVec_apply, multiSkewVec_apply] at h0
    have hzero : (fun _ : Fin 1 ↦ grad (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) 0) = fun _ ↦ 0 := by
      ext _ k
      rw [hgrad 0]
      match k with
      | 0 => simp
      | 1 => simp
    rw [hzero, (S 0).map_coord_zero (i := (1 : Fin 2)) rfl] at h0
    norm_num at h0

/-- Sharpness (orthogonality necessity): if `dotProduct (v r) f ≠ 0` for some `r : Fin m`, then no
alternating `(m + 1)`-form `S` can represent `f` as `multiSkewVec S v`. -/
theorem not_exists_alternatingMap_multiSkewVec_eq_of_dotProduct_ne_zero
    {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] {m : ℕ}
    {v : Fin m → ι → R} {f : ι → R} {r : Fin m} (h : dotProduct (v r) f ≠ 0) :
    ¬ ∃ S : AlternatingMap R (ι → R) R (Fin (m + 1)), multiSkewVec S v = f := by
  rintro ⟨S, rfl⟩
  exact h (dotProduct_multiSkewVec_self S v r)

/-- Concrete `[Nontrivial]` orthogonality-necessity witness: even when `v = ![Pi.single 0 1]` is
linearly independent on `Fin 2 → R`, taking `f = Pi.single 0 1` violates orthogonality and admits
no multi-skew representation. -/
theorem exists_linearIndependent_not_exists_alternatingMap_multiSkewVec_eq
    {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (v : Fin 1 → Fin 2 → R) (f : Fin 2 → R),
      LinearIndependent R v ∧
        ¬ ∃ S : AlternatingMap R (Fin 2 → R) R (Fin 2), multiSkewVec S v = f := by
  refine ⟨![Pi.single 0 1], Pi.single 0 1, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h0 := congrFun hc 0
    simpa using h0
  · refine not_exists_alternatingMap_multiSkewVec_eq_of_dotProduct_ne_zero (r := 0) ?_
    simp [dotProduct, Fin.sum_univ_two]

end Witnesses

end PaperLib.Dynamics
