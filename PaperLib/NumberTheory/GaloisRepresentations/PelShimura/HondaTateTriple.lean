module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Honda–Tate–Kottwitz Parameter Triples and the Cohomological Obstruction Filter

This module develops the algebraic foundation for Kottwitz triples $(\gamma_0, \gamma, \delta)$
and the finite cohomological obstruction character filter underlying the point-counting and trace
stabilization formulas on Shimura varieties of PEL type over finite fields (R. E. Kottwitz, 1992,
*J. Amer. Math. Soc.* 5, 373–444, and S. W. Shin, 2011, *Ann. of Math.* (2) 173, 1645–1741):

1. **Twisted norms and $\sigma$-conjugacy on monoids, groups, and matrix rings**:
   the recursive $\sigma$-twisted norm `sigmaNorm`, its $1$-cocycle addition identity
   `sigmaNorm_add`, the $\sigma$-conjugacy relation `IsSigmaConjugate` and its equivalence proof,
   descent of $\sigma$-conjugacy under $r$-fold twisted norm (`sigmaNorm_eq_of_twisted_conj` and
   `isConj_sigmaNorm_of_isSigmaConjugate`), and the matrix lift `matrixSigmaNorm` preserving
   trace, determinant, and characteristic polynomial under $\sigma$-conjugation when
   $\sigma^r = \mathrm{id}$.
2. **Honda–Tate–Kottwitz parameter triples (`HondaTateTriple`)**:
   parameter triples `(γ₀, γ, δ)` of rank `n` over `(R, L)` with characteristic-polynomial
   matching, genuine derived trace and determinant matching laws (`trace_gamma_eq`,
   `det_gamma_eq`, `trace_sigmaNorm_delta_eq`, `det_sigmaNorm_delta_eq`), and the
   adelic-crystalline gauge action `HondaTateTriple.conjBy`.
3. **Kottwitz cohomological obstruction character filter**:
   `kottwitzCharSum`, `kottwitzObstructionWeight`, primitive-root orthogonality
   `kottwitzCharSum_eq_ite` and `kottwitzObstructionWeight_eq_ite`, and the filtered orbital sum
   identities `obstructionFilteredSum_eq_sum_filter` and
   `obstructionFilteredSum_add_obstructed_eq_sum`.
4. **Concrete rank-two producers and sharpness counterexamples**:
   the degree-$1$ split Weil triple `diagonalSplitTriple`, the degree-$2$ non-scalar
   coordinate-swap triple `swappedInvolutionTriple`, failure of twisted-norm trace invariance
   without periodicity `exists_sigmaConj_trace_ne_without_periodicity`, and strict inequality
   between unfiltered and Kottwitz-filtered sums `exists_obstructed_family_unfiltered_ne_filtered`.

## Main declarations

* `NumberTheory.KottwitzShinTrace.sigmaNorm`, `NumberTheory.KottwitzShinTrace.sigmaNorm_add`
* `NumberTheory.KottwitzShinTrace.IsSigmaConjugate`,
  `NumberTheory.KottwitzShinTrace.sigmaNorm_eq_of_twisted_conj`,
  `NumberTheory.KottwitzShinTrace.isConj_sigmaNorm_of_isSigmaConjugate`
* `NumberTheory.KottwitzShinTrace.matrixSigmaNorm`,
  `NumberTheory.KottwitzShinTrace.matrixSigmaNorm_mul_conj`,
  `NumberTheory.KottwitzShinTrace.trace_matrixSigmaNorm_eq_of_twisted_conj`,
  `NumberTheory.KottwitzShinTrace.charpoly_matrixSigmaNorm_eq_of_twisted_conj`,
  `NumberTheory.KottwitzShinTrace.det_matrixSigmaNorm_eq_of_twisted_conj`
* `NumberTheory.KottwitzShinTrace.HondaTateTriple`,
  `NumberTheory.KottwitzShinTrace.HondaTateTriple.trace_gamma_eq`,
  `NumberTheory.KottwitzShinTrace.HondaTateTriple.det_gamma_eq`,
  `NumberTheory.KottwitzShinTrace.HondaTateTriple.trace_sigmaNorm_delta_eq`,
  `NumberTheory.KottwitzShinTrace.HondaTateTriple.det_sigmaNorm_delta_eq`,
  `NumberTheory.KottwitzShinTrace.HondaTateTriple.conjBy`
* `NumberTheory.KottwitzShinTrace.kottwitzCharSum`,
  `NumberTheory.KottwitzShinTrace.kottwitzObstructionWeight`,
  `NumberTheory.KottwitzShinTrace.kottwitzCharSum_eq_ite`,
  `NumberTheory.KottwitzShinTrace.kottwitzObstructionWeight_eq_ite`,
  `NumberTheory.KottwitzShinTrace.obstructionFilteredSum`,
  `NumberTheory.KottwitzShinTrace.obstructionFilteredSum_eq_sum_filter`
* `NumberTheory.KottwitzShinTrace.diagonalSplitTriple`,
  `NumberTheory.KottwitzShinTrace.swappedInvolutionTriple`,
  `NumberTheory.KottwitzShinTrace.exists_sigmaConj_trace_ne_without_periodicity`,
  `NumberTheory.KottwitzShinTrace.exists_obstructed_family_unfiltered_ne_filtered`
-/

@[expose] public section

namespace NumberTheory.KottwitzShinTrace

/-! ### 1. Twisted Norms and `σ`-Conjugacy on Monoids, Groups, and Matrix Rings -/

/-- Recursive `σ`-twisted norm `δ * σ(δ) * ⋯ * σ^[r-1](δ)` on a multiplicative monoid `G`
equipped with a monoid endomorphism `σ : G →* G`. -/
def sigmaNorm {G : Type*} [Monoid G] (σ : G →* G) : ℕ → G → G
  | 0, _ => 1
  | r + 1, δ => δ * σ (sigmaNorm σ r δ)

/-- The `0`-fold `σ`-twisted norm is `1`. -/
@[scoped simp]
theorem sigmaNorm_zero {G : Type*} [Monoid G] (σ : G →* G) (δ : G) :
    sigmaNorm σ 0 δ = 1 :=
  rfl

/-- Recursive step for the `(r + 1)`-fold `σ`-twisted norm. -/
@[scoped simp]
theorem sigmaNorm_succ {G : Type*} [Monoid G] (σ : G →* G) (r : ℕ) (δ : G) :
    sigmaNorm σ (r + 1) δ = δ * σ (sigmaNorm σ r δ) :=
  rfl

/-- The `1`-fold `σ`-twisted norm of `δ` equals `δ`. -/
@[scoped simp]
theorem sigmaNorm_one {G : Type*} [Monoid G] (σ : G →* G) (δ : G) :
    sigmaNorm σ 1 δ = δ := by
  rw [sigmaNorm_succ, sigmaNorm_zero, map_one, mul_one]

/-- The `σ`-twisted norm of the identity element `1` is `1` in every degree `r`. -/
@[scoped simp]
theorem sigmaNorm_one_right {G : Type*} [Monoid G] (σ : G →* G) (r : ℕ) :
    sigmaNorm σ r 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sigmaNorm_succ, ih, map_one, mul_one]

/-- When `σ` is the identity endomorphism, `sigmaNorm` coincides with ordinary exponentiation. -/
@[scoped simp]
theorem sigmaNorm_id {G : Type*} [Monoid G] (r : ℕ) (δ : G) :
    sigmaNorm (MonoidHom.id G) r δ = δ ^ r := by
  induction r with
  | zero => simp [sigmaNorm_zero]
  | succ r ih =>
    rw [sigmaNorm_succ, MonoidHom.id_apply, ih, pow_succ']

/-- Cocycle addition identity for the `σ`-twisted norm:
`N_{σ, r + s}(δ) = N_{σ, r}(δ) * σ^[r](N_{σ, s}(δ))`. -/
theorem sigmaNorm_add {G : Type*} [Monoid G] (σ : G →* G) (r s : ℕ) (δ : G) :
    sigmaNorm σ (r + s) δ = sigmaNorm σ r δ * (σ^[r]) (sigmaNorm σ s δ) := by
  induction r with
  | zero =>
    rw [Nat.zero_add, sigmaNorm_zero, Function.iterate_zero_apply, one_mul]
  | succ r ih =>
    rw [Nat.succ_add, sigmaNorm_succ, ih, map_mul, ← mul_assoc, ← sigmaNorm_succ,
      ← Function.iterate_succ_apply' σ r]

/-- Two elements `δ, δ'` of a group `G` are `σ`-conjugate if `δ' = g⁻¹ * δ * σ(g)` for some `g`. -/
def IsSigmaConjugate {G : Type*} [Group G] (σ : G →* G) (δ δ' : G) : Prop :=
  ∃ g : G, δ' = g⁻¹ * δ * σ g

/-- Reflexivity of `σ`-conjugacy via `g = 1`. -/
theorem IsSigmaConjugate.refl {G : Type*} [Group G] {σ : G →* G} (δ : G) :
    IsSigmaConjugate σ δ δ :=
  ⟨1, by rw [inv_one, one_mul, map_one, mul_one]⟩

/-- Symmetry of `σ`-conjugacy: if `δ' = g⁻¹ * δ * σ g`, then `δ = (g⁻¹)⁻¹ * δ' * σ (g⁻¹)`. -/
theorem IsSigmaConjugate.symm {G : Type*} [Group G] {σ : G →* G} {δ δ' : G}
    (h : IsSigmaConjugate σ δ δ') : IsSigmaConjugate σ δ' δ := by
  rcases h with ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv, map_inv]
  calc
    δ = (g * g⁻¹) * δ * (σ g * (σ g)⁻¹) := by
      rw [mul_inv_cancel, mul_inv_cancel, one_mul, mul_one]
    _ = g * (g⁻¹ * δ * σ g) * (σ g)⁻¹ := by
      simp only [mul_assoc]

/-- Transitivity of `σ`-conjugacy via multiplication of conjugators `g₁ * g₂`. -/
theorem IsSigmaConjugate.trans {G : Type*} [Group G] {σ : G →* G} {δ₁ δ₂ δ₃ : G}
    (h₁₂ : IsSigmaConjugate σ δ₁ δ₂) (h₂₃ : IsSigmaConjugate σ δ₂ δ₃) :
    IsSigmaConjugate σ δ₁ δ₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩
  rcases h₂₃ with ⟨g₂, rfl⟩
  refine ⟨g₁ * g₂, ?_⟩
  rw [mul_inv_rev, map_mul]
  simp only [mul_assoc]

/-- `IsSigmaConjugate σ` forms an equivalence relation on any group `G`. -/
theorem isSigmaConjugateEquivalence {G : Type*} [Group G] (σ : G →* G) :
    Equivalence (IsSigmaConjugate σ) :=
  ⟨IsSigmaConjugate.refl, IsSigmaConjugate.symm, IsSigmaConjugate.trans⟩

/-- Twisted conjugation formula for `sigmaNorm`: if `δ' = g⁻¹ * δ * σ g`, then
`sigmaNorm σ r δ' = g⁻¹ * sigmaNorm σ r δ * (σ^[r]) g`. -/
theorem sigmaNorm_eq_of_twisted_conj {G : Type*} [Group G] (σ : G →* G) (r : ℕ)
    {δ δ' g : G} (h : δ' = g⁻¹ * δ * σ g) :
    sigmaNorm σ r δ' = g⁻¹ * sigmaNorm σ r δ * (σ^[r]) g := by
  induction r with
  | zero =>
    rw [sigmaNorm_zero, sigmaNorm_zero, Function.iterate_zero_apply, mul_one, inv_mul_cancel]
  | succ r ih =>
    rw [sigmaNorm_succ, ih, h, map_mul, map_mul, map_inv, ← Function.iterate_succ_apply' σ r]
    calc
      g⁻¹ * δ * σ g * ((σ g)⁻¹ * σ (sigmaNorm σ r δ) * (σ^[r + 1]) g)
        = g⁻¹ * δ * (σ g * (σ g)⁻¹) * σ (sigmaNorm σ r δ) * (σ^[r + 1]) g := by
            simp only [mul_assoc]
      _ = g⁻¹ * sigmaNorm σ (r + 1) δ * (σ^[r + 1]) g := by
            rw [mul_inv_cancel, mul_one, sigmaNorm_succ]
            simp only [mul_assoc]

/-- When `σ^[r]` acts as the identity on `G`, `σ`-conjugate elements have ordinarily conjugate
`r`-fold `σ`-twisted norms. -/
theorem isConj_sigmaNorm_of_isSigmaConjugate {G : Type*} [Group G] {σ : G →* G} {r : ℕ}
    (hσ : ∀ x : G, (σ^[r]) x = x) {δ δ' : G} (h : IsSigmaConjugate σ δ δ') :
    IsConj (sigmaNorm σ r δ) (sigmaNorm σ r δ') := by
  rcases h with ⟨g, hg⟩
  rw [isConj_iff]
  refine ⟨g⁻¹, ?_⟩
  rw [sigmaNorm_eq_of_twisted_conj σ r hg, hσ g, inv_inv]

/-- Matrix lift of the `σ`-twisted norm on `Matrix n n L` induced by entrywise application
of a ring endomorphism `σ : L →+* L`. -/
def matrixSigmaNorm {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : L →+* L) (r : ℕ) (δ : Matrix n n L) : Matrix n n L :=
  sigmaNorm (RingHom.mapMatrix σ).toMonoidHom r δ

/-- The `0`-fold matrix `σ`-twisted norm is the identity matrix `1`. -/
@[scoped simp]
theorem matrixSigmaNorm_zero {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : L →+* L) (δ : Matrix n n L) :
    matrixSigmaNorm σ 0 δ = 1 :=
  rfl

/-- The `1`-fold matrix `σ`-twisted norm equals `δ`. -/
@[scoped simp]
theorem matrixSigmaNorm_one {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : L →+* L) (δ : Matrix n n L) :
    matrixSigmaNorm σ 1 δ = δ := by
  rw [matrixSigmaNorm, sigmaNorm_one]

/-- Recursive step for `matrixSigmaNorm` at `r + 1`. -/
@[scoped simp]
theorem matrixSigmaNorm_succ {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : L →+* L) (r : ℕ) (δ : Matrix n n L) :
    matrixSigmaNorm σ (r + 1) δ = δ * σ.mapMatrix (matrixSigmaNorm σ r δ) :=
  rfl

/-- Cocycle addition formula for `matrixSigmaNorm`. -/
theorem matrixSigmaNorm_add {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : L →+* L) (r s : ℕ) (δ : Matrix n n L) :
    matrixSigmaNorm σ (r + s) δ =
      matrixSigmaNorm σ r δ * ((σ.mapMatrix : Matrix n n L →+* Matrix n n L)^[r])
        (matrixSigmaNorm σ s δ) := by
  simpa [matrixSigmaNorm] using sigmaNorm_add (RingHom.mapMatrix σ).toMonoidHom r s δ

/-- Iterating `σ.mapMatrix` `r` times acts entrywise by `σ^[r]`. -/
theorem mapMatrix_iterate {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : L →+* L) (r : ℕ) (M : Matrix n n L) :
    ((σ.mapMatrix : Matrix n n L →+* Matrix n n L)^[r]) M = M.map (σ^[r]) := by
  induction r with
  | zero =>
    exact Matrix.ext fun _ _ => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Function.iterate_succ_apply']

/-- If `σ^[r]` fixes every element of `L`, then `(σ.mapMatrix)^[r]` fixes every `n × n` matrix. -/
theorem mapMatrix_iterate_eq_self {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    {σ : L →+* L} {r : ℕ} (hσ : ∀ x : L, (σ^[r]) x = x) (M : Matrix n n L) :
    ((σ.mapMatrix : Matrix n n L →+* Matrix n n L)^[r]) M = M := by
  rw [mapMatrix_iterate]
  exact Matrix.ext fun i j => hσ (M i j)

/-- Matrix `σ`-conjugation descent for `matrixSigmaNorm` under a matrix unit `g : (Matrix n n L)ˣ`:
if `δ' = g.inv * δ * σ.mapMatrix g.val`, then
`matrixSigmaNorm σ r δ' = g.inv * matrixSigmaNorm σ r δ * ((σ.mapMatrix)^[r]) g.val`. -/
theorem matrixSigmaNorm_mul_conj {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : L →+* L) (r : ℕ) {δ δ' : Matrix n n L} (g : (Matrix n n L)ˣ)
    (h : δ' = g.inv * δ * σ.mapMatrix g.val) :
    matrixSigmaNorm σ r δ' =
      g.inv * matrixSigmaNorm σ r δ *
        ((σ.mapMatrix : Matrix n n L →+* Matrix n n L)^[r]) g.val := by
  induction r with
  | zero =>
    rw [matrixSigmaNorm_zero, matrixSigmaNorm_zero, Function.iterate_zero_apply, mul_one,
      g.inv_val]
  | succ r ih =>
    rw [matrixSigmaNorm_succ, ih, h, map_mul, map_mul,
      ← Function.iterate_succ_apply' (σ.mapMatrix : Matrix n n L →+* Matrix n n L) r]
    have hunit : σ.mapMatrix g.val * σ.mapMatrix g.inv = (1 : Matrix n n L) := by
      rw [← map_mul, g.val_inv, map_one]
    calc
      g.inv * δ * σ.mapMatrix g.val *
          (σ.mapMatrix g.inv * σ.mapMatrix (matrixSigmaNorm σ r δ) *
            ((σ.mapMatrix : Matrix n n L →+* Matrix n n L)^[r + 1]) g.val)
        = g.inv * δ * (σ.mapMatrix g.val * σ.mapMatrix g.inv) *
            σ.mapMatrix (matrixSigmaNorm σ r δ) *
            ((σ.mapMatrix : Matrix n n L →+* Matrix n n L)^[r + 1]) g.val := by
            simp only [mul_assoc]
      _ = g.inv * matrixSigmaNorm σ (r + 1) δ *
            ((σ.mapMatrix : Matrix n n L →+* Matrix n n L)^[r + 1]) g.val := by
            rw [hunit, mul_one, matrixSigmaNorm_succ]
            simp only [mul_assoc]

/-- Under the periodicity law `∀ x : L, (σ^[r]) x = x`, `σ`-conjugation by a matrix unit `g`
conjugates `matrixSigmaNorm σ r δ` by `g` in the ordinary sense. -/
theorem matrixSigmaNorm_eq_conj_of_iter_id {L : Type*} [CommRing L]
    {n : Type*} [Fintype n] [DecidableEq n] {σ : L →+* L} {r : ℕ}
    (hσ : ∀ x : L, (σ^[r]) x = x) {δ δ' : Matrix n n L} (g : (Matrix n n L)ˣ)
    (h : δ' = g.inv * δ * σ.mapMatrix g.val) :
    matrixSigmaNorm σ r δ' = g.inv * matrixSigmaNorm σ r δ * g.val := by
  rw [matrixSigmaNorm_mul_conj σ r g h, mapMatrix_iterate_eq_self hσ g.val]

/-- When `∀ x : L, (σ^[r]) x = x`, `σ`-conjugation by a matrix unit preserves the trace of
`matrixSigmaNorm σ r`. -/
theorem trace_matrixSigmaNorm_eq_of_twisted_conj {L : Type*} [CommRing L]
    {n : Type*} [Fintype n] [DecidableEq n] {σ : L →+* L} {r : ℕ}
    (hσ : ∀ x : L, (σ^[r]) x = x) {δ δ' : Matrix n n L} (g : (Matrix n n L)ˣ)
    (h : δ' = g.inv * δ * σ.mapMatrix g.val) :
    (matrixSigmaNorm σ r δ').trace = (matrixSigmaNorm σ r δ).trace := by
  rw [matrixSigmaNorm_eq_conj_of_iter_id hσ g h, Matrix.trace_mul_comm, ← mul_assoc,
    g.val_inv, one_mul]

/-- When `∀ x : L, (σ^[r]) x = x`, `σ`-conjugation by a matrix unit preserves the characteristic
polynomial of `matrixSigmaNorm σ r`. -/
theorem charpoly_matrixSigmaNorm_eq_of_twisted_conj {L : Type*} [CommRing L]
    {n : Type*} [Fintype n] [DecidableEq n] {σ : L →+* L} {r : ℕ}
    (hσ : ∀ x : L, (σ^[r]) x = x) {δ δ' : Matrix n n L} (g : (Matrix n n L)ˣ)
    (h : δ' = g.inv * δ * σ.mapMatrix g.val) :
    (matrixSigmaNorm σ r δ').charpoly = (matrixSigmaNorm σ r δ).charpoly := by
  rw [matrixSigmaNorm_eq_conj_of_iter_id hσ g h, Matrix.charpoly_mul_comm, ← mul_assoc,
    g.val_inv, one_mul]

/-- When `∀ x : L, (σ^[r]) x = x`, `σ`-conjugation by a matrix unit preserves the determinant of
`matrixSigmaNorm σ r`. -/
theorem det_matrixSigmaNorm_eq_of_twisted_conj {L : Type*} [CommRing L]
    {n : Type*} [Fintype n] [DecidableEq n] {σ : L →+* L} {r : ℕ}
    (hσ : ∀ x : L, (σ^[r]) x = x) {δ δ' : Matrix n n L} (g : (Matrix n n L)ˣ)
    (h : δ' = g.inv * δ * σ.mapMatrix g.val) :
    (matrixSigmaNorm σ r δ').det = (matrixSigmaNorm σ r δ).det := by
  rw [matrixSigmaNorm_eq_conj_of_iter_id hσ g h, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul, g.inv_val, Matrix.det_one, one_mul]

/-! ### 2. Honda–Tate–Kottwitz Parameter Triples (`HondaTateTriple`) -/

/-- A **Honda–Tate–Kottwitz parameter triple** `(γ₀, γ, δ)` of rank `n` over `(R, L)` packages
a rational Frobenius conjugacy representative `gamma0`, a prime-to-`p` adelic Frobenius matrix
`gamma`, and a `frobEnd`-semilinear crystalline Frobenius matrix `delta` linked via characteristic
polynomial matching of `gamma` and `matrixSigmaNorm frobEnd degree delta` against `gamma0`. -/
structure HondaTateTriple (R L : Type*) [CommRing R] [CommRing L] (n : ℕ) where
  /-- Unramified Frobenius degree `r` of the finite base field extension. -/
  degree : ℕ
  /-- Positivity of the Frobenius degree `0 < degree`. -/
  degree_pos : 0 < degree
  /-- Crystalline Frobenius ring endomorphism `σ : L →+* L`. -/
  frobEnd : L →+* L
  /-- Exact periodicity of `frobEnd` at `degree`: `(σ^[r]) x = x` for all `x : L`. -/
  frobEnd_iter_id : ∀ x : L, (frobEnd^[degree]) x = x
  /-- Base ring homomorphism embedding rational invariants of `R` into `L`. -/
  baseEmbed : R →+* L
  /-- Rational Frobenius conjugacy representative `γ₀ ∈ M_n(R)`. -/
  gamma0 : Matrix (Fin n) (Fin n) R
  /-- Prime-to-`p` adelic Frobenius matrix component `γ ∈ M_n(R)`. -/
  gamma : Matrix (Fin n) (Fin n) R
  /-- Crystalline Frobenius matrix component `δ ∈ M_n(L)`. -/
  delta : Matrix (Fin n) (Fin n) L
  /-- Adelic-rational characteristic polynomial matching `χ_γ = χ_{γ₀}`. -/
  charpoly_gamma : gamma.charpoly = gamma0.charpoly
  /-- Crystalline-rational characteristic polynomial matching `χ_{N_{σ, r}(δ)} = ι_*(χ_{γ₀})`. -/
  charpoly_sigmaNorm_delta :
    (matrixSigmaNorm frobEnd degree delta).charpoly = gamma0.charpoly.map baseEmbed

namespace HondaTateTriple

variable {R L : Type*} [CommRing R] [CommRing L] {n : ℕ}

/-- Derived trace matching between the adelic component `gamma` and rational `gamma0`, proved
from the `(n - 1)`-st coefficient of `charpoly_gamma`. -/
theorem trace_gamma_eq (T : HondaTateTriple R L n) :
    T.gamma.trace = T.gamma0.trace := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, T.charpoly_gamma]

/-- Derived determinant matching between the adelic component `gamma` and rational `gamma0`,
proved from the constant coefficient of `charpoly_gamma`. -/
theorem det_gamma_eq (T : HondaTateTriple R L n) :
    T.gamma.det = T.gamma0.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, T.charpoly_gamma]

/-- Derived trace matching between the `σ`-twisted norm of `delta` and the embedded trace of
`gamma0`, proved from `charpoly_sigmaNorm_delta` and `Matrix.trace_eq_neg_charpoly_coeff`. -/
theorem trace_sigmaNorm_delta_eq (T : HondaTateTriple R L n) :
    (matrixSigmaNorm T.frobEnd T.degree T.delta).trace = T.baseEmbed T.gamma0.trace := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
      T.charpoly_sigmaNorm_delta, Polynomial.coeff_map, map_neg]

/-- Derived determinant matching between the `σ`-twisted norm of `delta` and the embedded
determinant of `gamma0`, proved from `charpoly_sigmaNorm_delta` and
`Matrix.det_eq_sign_charpoly_coeff`. -/
theorem det_sigmaNorm_delta_eq (T : HondaTateTriple R L n) :
    (matrixSigmaNorm T.frobEnd T.degree T.delta).det = T.baseEmbed T.gamma0.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff,
    T.charpoly_sigmaNorm_delta, Polynomial.coeff_map, map_mul, map_pow, map_neg, map_one]

/-- Direct characteristic-polynomial compatibility between the crystalline twisted norm and the
adelic component `gamma`. -/
theorem charpoly_sigmaNorm_delta_eq_map_gamma (T : HondaTateTriple R L n) :
    (matrixSigmaNorm T.frobEnd T.degree T.delta).charpoly =
      T.gamma.charpoly.map T.baseEmbed := by
  rw [T.charpoly_sigmaNorm_delta, T.charpoly_gamma]

/-- Direct trace compatibility between the crystalline twisted norm and the adelic component
`gamma`. -/
theorem trace_sigmaNorm_delta_eq_gamma (T : HondaTateTriple R L n) :
    (matrixSigmaNorm T.frobEnd T.degree T.delta).trace = T.baseEmbed T.gamma.trace := by
  rw [T.trace_sigmaNorm_delta_eq, T.trace_gamma_eq]

/-- Direct determinant compatibility between the crystalline twisted norm and the adelic
component `gamma`. -/
theorem det_sigmaNorm_delta_eq_gamma (T : HondaTateTriple R L n) :
    (matrixSigmaNorm T.frobEnd T.degree T.delta).det = T.baseEmbed T.gamma.det := by
  rw [T.det_sigmaNorm_delta_eq, T.det_gamma_eq]

/-- Adelic-crystalline gauge action on `HondaTateTriple`: conjugates `gamma` by `h ∈ GL_n(R)` and
`σ`-conjugates `delta` by `g ∈ GL_n(L)` while preserving `gamma0`. -/
def conjBy (T : HondaTateTriple R L n) (h : (Matrix (Fin n) (Fin n) R)ˣ)
    (g : (Matrix (Fin n) (Fin n) L)ˣ) : HondaTateTriple R L n where
  degree := T.degree
  degree_pos := T.degree_pos
  frobEnd := T.frobEnd
  frobEnd_iter_id := T.frobEnd_iter_id
  baseEmbed := T.baseEmbed
  gamma0 := T.gamma0
  gamma := h.inv * T.gamma * h.val
  delta := g.inv * T.delta * T.frobEnd.mapMatrix g.val
  charpoly_gamma := by
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, h.val_inv, one_mul, T.charpoly_gamma]
  charpoly_sigmaNorm_delta := by
    rw [charpoly_matrixSigmaNorm_eq_of_twisted_conj T.frobEnd_iter_id g rfl,
      T.charpoly_sigmaNorm_delta]

/-- Gauge transformation `conjBy` leaves the rational representative `gamma0` unchanged. -/
@[scoped simp]
theorem conjBy_gamma0 (T : HondaTateTriple R L n) (h : (Matrix (Fin n) (Fin n) R)ˣ)
    (g : (Matrix (Fin n) (Fin n) L)ˣ) :
    (T.conjBy h g).gamma0 = T.gamma0 :=
  rfl

/-- Gauge transformation `conjBy` conjugates `gamma` by `h`. -/
@[scoped simp]
theorem conjBy_gamma (T : HondaTateTriple R L n) (h : (Matrix (Fin n) (Fin n) R)ˣ)
    (g : (Matrix (Fin n) (Fin n) L)ˣ) :
    (T.conjBy h g).gamma = h.inv * T.gamma * h.val :=
  rfl

/-- Gauge transformation `conjBy` `σ`-conjugates `delta` by `g`. -/
@[scoped simp]
theorem conjBy_delta (T : HondaTateTriple R L n) (h : (Matrix (Fin n) (Fin n) R)ˣ)
    (g : (Matrix (Fin n) (Fin n) L)ˣ) :
    (T.conjBy h g).delta = g.inv * T.delta * T.frobEnd.mapMatrix g.val :=
  rfl

/-- Identity law for the gauge action `conjBy 1 1 = id`. -/
@[scoped simp]
theorem conjBy_one (T : HondaTateTriple R L n) :
    T.conjBy 1 1 = T := by
  cases T
  simp [conjBy]

/-- Multiplicative right-action law for `conjBy`:
`(T.conjBy h₁ g₁).conjBy h₂ g₂ = T.conjBy (h₁ * h₂) (g₁ * g₂)`. -/
theorem conjBy_mul (T : HondaTateTriple R L n)
    (h₁ h₂ : (Matrix (Fin n) (Fin n) R)ˣ) (g₁ g₂ : (Matrix (Fin n) (Fin n) L)ˣ) :
    (T.conjBy h₁ g₁).conjBy h₂ g₂ = T.conjBy (h₁ * h₂) (g₁ * g₂) := by
  cases T
  simp only [conjBy, Units.val_mul, Units.inv_eq_val_inv, mul_inv_rev, map_mul, mul_assoc]

end HondaTateTriple

/-! ### 3. Kottwitz Cohomological Obstruction Character Filter -/

/-- Unnormalized Kottwitz character sum `∑_{k ∈ ZMod m} ζ^(k.val * α.val)` detecting vanishing of
the finite cohomological obstruction class `α ∈ ZMod m`. -/
noncomputable def kottwitzCharSum (m : ℕ) [NeZero m] (ζ : ℂ) (α : ZMod m) : ℂ :=
  ∑ k : ZMod m, ζ ^ (k.val * α.val)

/-- Normalized Kottwitz cohomological obstruction weight
`m⁻¹ * ∑_{k ∈ ZMod m} ζ^(k.val * α.val)`. -/
noncomputable def kottwitzObstructionWeight (m : ℕ) [NeZero m] (ζ : ℂ) (α : ZMod m) : ℂ :=
  (m : ℂ)⁻¹ * kottwitzCharSum m ζ α

/-- At the trivial obstruction `α = 0`, `kottwitzCharSum` evaluates to `m`. -/
@[scoped simp]
theorem kottwitzCharSum_zero (m : ℕ) [NeZero m] (ζ : ℂ) :
    kottwitzCharSum m ζ 0 = (m : ℂ) := by
  simp [kottwitzCharSum, ZMod.card]

/-- At the trivial obstruction `α = 0`, `kottwitzObstructionWeight` evaluates to `1`. -/
@[scoped simp]
theorem kottwitzObstructionWeight_zero (m : ℕ) [NeZero m] (ζ : ℂ) :
    kottwitzObstructionWeight m ζ 0 = 1 := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [kottwitzObstructionWeight, kottwitzCharSum_zero, inv_mul_cancel₀ hm]

/-- Reindexing `ZMod m` by canonical representatives identifies `kottwitzCharSum` with the
geometric series `∑_{j < m} (ζ ^ α.val) ^ j`. -/
theorem kottwitzCharSum_eq_geom_sum (m : ℕ) [NeZero m] (ζ : ℂ) (α : ZMod m) :
    kottwitzCharSum m ζ α = ∑ j ∈ Finset.range m, (ζ ^ α.val) ^ j := by
  unfold kottwitzCharSum
  refine Finset.sum_bij (fun (k : ZMod m) _ => k.val) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_range.mpr (ZMod.val_lt k)
  · intro k₁ _ k₂ _ hk
    exact ZMod.val_injective m hk
  · intro j hj
    refine ⟨(j : ZMod m), Finset.mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
  · intro k _
    rw [← pow_mul, mul_comm]

/-- Kottwitz character orthogonality for a primitive `m`-th root of unity `ζ`:
`kottwitzCharSum m ζ α = m` if `α = 0`, and `0` otherwise. -/
theorem kottwitzCharSum_eq_ite (m : ℕ) [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (α : ZMod m) :
    kottwitzCharSum m ζ α = if α = 0 then (m : ℂ) else 0 := by
  split_ifs with hα
  · subst hα
    exact kottwitzCharSum_zero m ζ
  · rw [kottwitzCharSum_eq_geom_sum]
    have hval_pos : 0 < α.val := Nat.pos_of_ne_zero (fun hv => hα ((ZMod.val_eq_zero α).mp hv))
    have hval_lt : α.val < m := ZMod.val_lt α
    have hiff := (IsPrimitiveRoot.iff (NeZero.pos m)).mp hζ
    have hξ_ne : ζ ^ α.val ≠ 1 := hiff.2 α.val hval_pos hval_lt
    have hξ_pow : (ζ ^ α.val) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hiff.1, one_pow]
    have hmul : (∑ j ∈ Finset.range m, (ζ ^ α.val) ^ j) * (ζ ^ α.val - 1) = 0 := by
      rw [geom_sum_mul, hξ_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hξ_ne)

/-- Normalized Kottwitz obstruction indicator identity: for a primitive `m`-th root of unity `ζ`,
`kottwitzObstructionWeight m ζ α` equals `1` when `α = 0` and `0` when `α ≠ 0`. -/
theorem kottwitzObstructionWeight_eq_ite (m : ℕ) [NeZero m] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (α : ZMod m) :
    kottwitzObstructionWeight m ζ α = if α = 0 then 1 else 0 := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [kottwitzObstructionWeight, kottwitzCharSum_eq_ite m hζ α]
  split_ifs
  · exact inv_mul_cancel₀ hm
  · exact mul_zero _

/-- Weighted orbital/point sum over a finite parameter family `s` filtered by the Kottwitz
cohomological obstruction character weight `kottwitzObstructionWeight m ζ (α i)`. -/
noncomputable def obstructionFilteredSum {ι : Type*} (s : Finset ι)
    (m : ℕ) [NeZero m] (ζ : ℂ) (α : ι → ZMod m) (w : ι → ℂ) : ℂ :=
  ∑ i ∈ s, kottwitzObstructionWeight m ζ (α i) * w i

/-- Exact Kottwitz point-sum filtering theorem: weighting a finite family by
`kottwitzObstructionWeight` retains precisely the unobstructed (`α i = 0`) contributions. -/
theorem obstructionFilteredSum_eq_sum_filter {ι : Type*} (s : Finset ι)
    (m : ℕ) [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (α : ι → ZMod m) (w : ι → ℂ) :
    obstructionFilteredSum s m ζ α w = ∑ i ∈ s with α i = 0, w i := by
  unfold obstructionFilteredSum
  calc
    ∑ i ∈ s, kottwitzObstructionWeight m ζ (α i) * w i
      = ∑ i ∈ s, (if α i = 0 then w i else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [kottwitzObstructionWeight_eq_ite m hζ (α i)]
          split_ifs
          · exact one_mul (w i)
          · exact zero_mul (w i)
    _ = ∑ i ∈ s with α i = 0, w i := by
          rw [Finset.sum_filter]

/-- Decomposition of the unfiltered Hasse-principle sum into the Kottwitz-filtered unobstructed
sum plus the cohomologically obstructed (`α i ≠ 0`) defect sum. -/
theorem obstructionFilteredSum_add_obstructed_eq_sum {ι : Type*} (s : Finset ι)
    (m : ℕ) [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (α : ι → ZMod m) (w : ι → ℂ) :
    obstructionFilteredSum s m ζ α w + (∑ i ∈ s with α i ≠ 0, w i) = ∑ i ∈ s, w i := by
  rw [obstructionFilteredSum_eq_sum_filter s m hζ α w]
  exact Finset.sum_filter_add_sum_filter_not s (fun i => α i = 0) w

/-! ### 4. Concrete `0`-Axiom Rank-Two Producers and Sharpness Counterexamples -/

/-- **Concrete Producer 1 (`diagonalSplitTriple`)**: explicit `2 × 2` split Weil-style
`HondaTateTriple ℤ ℤ 2` at `degree = 1` with `frobEnd = RingHom.id ℤ`, distinct diagonal entries
`2` and `3` in `gamma0` and `delta`, and upper-triangular non-diagonal `gamma`. -/
def diagonalSplitTriple : HondaTateTriple ℤ ℤ 2 where
  degree := 1
  degree_pos := Nat.zero_lt_one
  frobEnd := RingHom.id ℤ
  frobEnd_iter_id _ := rfl
  baseEmbed := RingHom.id ℤ
  gamma0 := Matrix.diagonal ![2, 3]
  gamma := Matrix.of ![![2, 1], ![0, 3]]
  delta := Matrix.diagonal ![2, 3]
  charpoly_gamma := by
    have htri : (Matrix.of ![![(2 : ℤ), 1], ![0, 3]]).IsUpperTriangular := by
      intro i j hij
      fin_cases i
      · exact absurd hij (Nat.not_lt_zero _)
      · fin_cases j
        · rfl
        · exact absurd hij (lt_irrefl _)
    rw [Matrix.charpoly_of_isUpperTriangular _ htri, Matrix.charpoly_diagonal]
    refine Finset.prod_congr rfl fun i _ => ?_
    fin_cases i
    · rfl
    · rfl
  charpoly_sigmaNorm_delta := by
    rw [matrixSigmaNorm_one, Polynomial.map_id]

/-- `diagonalSplitTriple` has distinct rational Weil diagonal entries `2 ≠ 3`. -/
theorem diagonalSplitTriple_eigenvalues_ne :
    diagonalSplitTriple.gamma0 0 0 ≠ diagonalSplitTriple.gamma0 1 1 := by
  decide

/-- In `diagonalSplitTriple`, the adelic matrix `gamma` is genuinely non-diagonal
(`gamma ≠ gamma0`) while sharing the same characteristic polynomial. -/
theorem diagonalSplitTriple_gamma_ne_gamma0 :
    diagonalSplitTriple.gamma ≠ diagonalSplitTriple.gamma0 := by
  intro h
  have h01 : diagonalSplitTriple.gamma 0 1 = diagonalSplitTriple.gamma0 0 1 := by rw [h]
  revert h01
  decide

/-- Explicit adelic trace of `diagonalSplitTriple` (`2 + 3 = 5`). -/
theorem diagonalSplitTriple_trace :
    diagonalSplitTriple.gamma.trace = 5 := by
  rw [diagonalSplitTriple.trace_gamma_eq]
  simp [diagonalSplitTriple, Matrix.trace, Fin.sum_univ_two]

/-- Explicit adelic determinant of `diagonalSplitTriple` (`2 * 3 = 6`). -/
theorem diagonalSplitTriple_det :
    diagonalSplitTriple.gamma.det = 6 := by
  rw [diagonalSplitTriple.det_gamma_eq]
  simp [diagonalSplitTriple, Fin.prod_univ_two]

/-- Coordinate-swap ring involution `swapEnd (a, b) = (b, a)` on the split quadratic algebra
`ℤ × ℤ`, modeling Frobenius on an unramified degree-`2` product ring. -/
def swapEnd : ℤ × ℤ →+* ℤ × ℤ where
  toFun p := (p.2, p.1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl rfl
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl rfl

/-- Evaluation rule `swapEnd p = (p.2, p.1)`. -/
@[scoped simp]
theorem swapEnd_apply (p : ℤ × ℤ) : swapEnd p = (p.2, p.1) :=
  rfl

/-- `swapEnd` is an involution (`swapEnd (swapEnd p) = p`). -/
@[scoped simp]
theorem swapEnd_swapEnd (p : ℤ × ℤ) : swapEnd (swapEnd p) = p :=
  Prod.ext rfl rfl

/-- Exact period-`2` identity `(swapEnd^[2]) p = p`. -/
theorem swapEnd_iter_two (p : ℤ × ℤ) : (swapEnd^[2]) p = p :=
  swapEnd_swapEnd p

/-- `swapEnd` is nontrivial (`swapEnd ≠ RingHom.id (ℤ × ℤ)`). -/
theorem swapEnd_ne_id : swapEnd ≠ RingHom.id (ℤ × ℤ) := by
  intro h
  have h10 : swapEnd (1, 0) = RingHom.id (ℤ × ℤ) (1, 0) := by rw [h]
  have hfst : (swapEnd (1, 0)).1 = (1 : ℤ) := congrArg Prod.fst h10
  norm_num [swapEnd_apply] at hfst

/-- **Concrete Producer 2 (`swappedInvolutionTriple`)**: explicit `2 × 2`
`HondaTateTriple ℤ (ℤ × ℤ) 2` at `degree = 2` with `frobEnd = swapEnd`, where `delta` has
non-scalar `(ℤ × ℤ)` entries `(1, 2)` and `(3, 5)` while `matrixSigmaNorm swapEnd 2 delta` has
characteristic polynomial matching `gamma0.charpoly.map baseEmbed`. -/
def swappedInvolutionTriple : HondaTateTriple ℤ (ℤ × ℤ) 2 where
  degree := 2
  degree_pos := Nat.zero_lt_two
  frobEnd := swapEnd
  frobEnd_iter_id := swapEnd_iter_two
  baseEmbed := Int.castRingHom (ℤ × ℤ)
  gamma0 := Matrix.diagonal ![2, 15]
  gamma := Matrix.diagonal ![2, 15]
  delta := Matrix.diagonal ![(1, 2), (3, 5)]
  charpoly_gamma := rfl
  charpoly_sigmaNorm_delta := by
    have hnorm :
        matrixSigmaNorm swapEnd 2 (Matrix.diagonal ![(1, 2), (3, 5)]) =
          (Matrix.diagonal ![(2 : ℤ), 15]).map (Int.castRingHom (ℤ × ℤ)) := by
      rw [matrixSigmaNorm_succ, matrixSigmaNorm_one]
      refine Matrix.ext fun i j => ?_
      fin_cases i
      · fin_cases j
        · decide
        · decide
      · fin_cases j
        · decide
        · decide
    rw [hnorm, Matrix.charpoly_map]

/-- Both diagonal entries of `swappedInvolutionTriple.delta` are genuinely non-scalar in `ℤ × ℤ`
(they do not lie in the image of `baseEmbed : ℤ →+* ℤ × ℤ`), and `delta.trace` is non-scalar. -/
theorem swappedInvolutionTriple_delta_nonscalar :
    swappedInvolutionTriple.delta 0 0 ∉ Set.range swappedInvolutionTriple.baseEmbed ∧
      swappedInvolutionTriple.delta 1 1 ∉ Set.range swappedInvolutionTriple.baseEmbed ∧
      swappedInvolutionTriple.delta.trace ∉ Set.range swappedInvolutionTriple.baseEmbed := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have h1 : (z : ℤ) = 1 := congrArg Prod.fst hz
    have h2 : (z : ℤ) = 2 := congrArg Prod.snd hz
    omega
  · rintro ⟨z, hz⟩
    have h1 : (z : ℤ) = 3 := congrArg Prod.fst hz
    have h2 : (z : ℤ) = 5 := congrArg Prod.snd hz
    omega
  · rintro ⟨z, hz⟩
    have htr : swappedInvolutionTriple.delta.trace = (4, 7) := by
      simp [swappedInvolutionTriple, Matrix.trace, Fin.sum_univ_two]
    rw [htr] at hz
    have h1 : (z : ℤ) = 4 := congrArg Prod.fst hz
    have h2 : (z : ℤ) = 7 := congrArg Prod.snd hz
    omega

/-- Although `swappedInvolutionTriple.delta` has non-scalar trace `(4, 7)`, its degree-`2`
`swapEnd`-twisted norm has rational scalar trace `(17, 17) = baseEmbed 17`. -/
theorem swappedInvolutionTriple_trace_sigmaNorm :
    (matrixSigmaNorm swappedInvolutionTriple.frobEnd swappedInvolutionTriple.degree
        swappedInvolutionTriple.delta).trace = (17, 17) := by
  rw [swappedInvolutionTriple.trace_sigmaNorm_delta_eq]
  decide

/-- **Sharpness Counterexample 1**: without the periodicity hypothesis `(σ^[r]) = id`, two
explicitly `σ`-conjugate `2 × 2` matrices at `r = 1` with `σ = swapEnd ≠ id` have distinct
`matrixSigmaNorm σ 1` traces (`(0, 0) ≠ (2, 2)`). -/
theorem exists_sigmaConj_trace_ne_without_periodicity :
    ∃ (σ : (ℤ × ℤ) →+* (ℤ × ℤ)) (δ δ' : Matrix (Fin 2) (Fin 2) (ℤ × ℤ))
      (g : (Matrix (Fin 2) (Fin 2) (ℤ × ℤ))ˣ),
      σ ≠ RingHom.id (ℤ × ℤ) ∧
        δ' = g.inv * δ * σ.mapMatrix g.val ∧
        (matrixSigmaNorm σ 1 δ').trace ≠ (matrixSigmaNorm σ 1 δ).trace := by
  let gMat : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := Matrix.diagonal ![(1, -1), (1, 1)]
  have hg_sq : gMat * gMat = 1 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · decide
      · decide
  let g : (Matrix (Fin 2) (Fin 2) (ℤ × ℤ))ˣ := ⟨gMat, gMat, hg_sq, hg_sq⟩
  let δ : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := 1
  let δ' : Matrix (Fin 2) (Fin 2) (ℤ × ℤ) := g.inv * δ * swapEnd.mapMatrix g.val
  refine ⟨swapEnd, δ, δ', g, swapEnd_ne_id, rfl, ?_⟩
  rw [matrixSigmaNorm_one, matrixSigmaNorm_one]
  intro htr
  have htr_left : (δ'.trace).1 = 0 := by
    simp [δ', δ, g, gMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have htr_right : (δ.trace).1 = 2 := by
    simp [δ, Matrix.trace]
  have heq : (δ'.trace).1 = (δ.trace).1 := congrArg Prod.fst htr
  omega

/-- `-1 : ℂ` is a primitive `2`-nd root of unity. -/
theorem isPrimitiveRoot_neg_one_complex : IsPrimitiveRoot (-1 : ℂ) 2 :=
  IsPrimitiveRoot.neg_one 0 (by decide)

/-- **Sharpness Counterexample 2**: explicit `2`-element parameter family with a nontrivial
`ZMod 2` Kottwitz cohomological obstruction (`α = ![0, 1]` at `ζ = -1`) where the naive unfiltered
sum (`2`) strictly exceeds the Kottwitz character-filtered unobstructed sum (`1`). -/
theorem exists_obstructed_family_unfiltered_ne_filtered :
    ∃ (α : Fin 2 → ZMod 2) (w : Fin 2 → ℂ),
      IsPrimitiveRoot (-1 : ℂ) 2 ∧
        obstructionFilteredSum Finset.univ 2 (-1 : ℂ) α w = 1 ∧
        (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i) = 2 ∧
        (obstructionFilteredSum Finset.univ 2 (-1 : ℂ) α w).re <
          (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i).re ∧
        obstructionFilteredSum Finset.univ 2 (-1 : ℂ) α w ≠
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i := by
  let α : Fin 2 → ZMod 2 := ![0, 1]
  let w : Fin 2 → ℂ := ![1, 1]
  have hfilt : obstructionFilteredSum Finset.univ 2 (-1 : ℂ) α w = 1 := by
    rw [obstructionFilteredSum_eq_sum_filter Finset.univ 2 isPrimitiveRoot_neg_one_complex α w,
      Finset.sum_filter, Fin.sum_univ_two]
    have h0 : α 0 = 0 := rfl
    have h1 : α 1 ≠ 0 := by decide
    simp [h0, h1, w]
  have hunfilt : (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i) = 2 := by
    rw [Fin.sum_univ_two]
    norm_num [w]
  refine ⟨α, w, isPrimitiveRoot_neg_one_complex, hfilt, hunfilt, ?_, ?_⟩
  · rw [hfilt, hunfilt]
    norm_num
  · rw [hfilt, hunfilt]
    norm_num

end NumberTheory.KottwitzShinTrace
