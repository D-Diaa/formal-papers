module

public import PaperLib.RingTheory.WeylAlgebra.DuhamelSymmetrization
public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW

import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Explicit Polynomial Differential Operator Realization of Lie Algebras

Given a Lie algebra `L` over a commutative `ℚ`-algebra `k` with finite basis
`b : Module.Basis σ k L`, we construct the explicit formal differential operator realization
`LieAlgebra.weylRealizationOp b : σ → Module.End k (MvPolynomial σ k)` acting on the polynomial
ring `MvPolynomial σ k` via the Duhamel–Bernoulli series
\[
  \rho(b_a)
  = \sum_{m=0}^{\infty} \frac{B'_m}{m!} \sum_{s \in \sigma}
      X_s \bigl((\mathrm{ad}\, \partial)^m\bigr)_{a s},
\]
where `B'_m = (-1)^m B_m` are the positive Bernoulli numbers (`bernoulli' m`, with `B'_1 = 1/2`),
`(\mathrm{ad}\, \partial)_{r s} = \sum_i c_{r i}^s \partial_i` (`LieAlgebra.weylAdMat b`), and the
series truncates at `m ≤ q.totalDegree` on every polynomial `q : MvPolynomial σ k`.

Under the PBW symmetrization isomorphism
`UniversalEnvelopingAlgebra.symmetrizationEquiv b : MvPolynomial σ k ≃ₗ[k] U(L)`,
`LieAlgebra.weylRealizationOp b a` intertwines left multiplication by
`UniversalEnvelopingAlgebra.ι k (b a)` for every `q : MvPolynomial σ k`, making
`b.constr k (weylRealizationOp b)` a Lie algebra homomorphism into
`Module.End k (MvPolynomial σ k)`. We also establish finite-order truncations in
`MvPolynomial.weylAlgebra k σ` and in `WeylAlgebra k σ` together with explicit order-0, order-1,
and order-2 expansions and a non-abelian witness on `so(3)` over `ℚ`.

## Main declarations

- `LieAlgebra.structConst`, `LieAlgebra.bracket_basis_eq_sum`,
  `LieAlgebra.ι_bracket_basis_eq_sum`: structure constants of `L` with respect to `b`.
- `LieAlgebra.weylAdMat`, `LieAlgebra.totalDegree_weylAdMat_pow_apply_le`,
  `LieAlgebra.weylAdMat_pow_eq_zero_of_totalDegree_lt`, `LieAlgebra.weylAdMat_pow_mem_weylAlgebra`:
  matrix of first-order adjoint differential operators and its total-degree drop.
- `LieAlgebra.adCoeffMat`, `LieAlgebra.weylAdMat_pow_smul_linear_pow`,
  `LieAlgebra.rightMinusLeftMul_pow_ι_basis`: scalar adjoint matrix on linear powers and in `U(L)`.
- `LieAlgebra.weylRealizationTrunc`, `LieAlgebra.weylRealizationTrunc_mem_weylAlgebra`,
  `LieAlgebra.weylRealizationTrunc_zero`, `LieAlgebra.weylRealizationTrunc_one`,
  `LieAlgebra.weylRealizationTrunc_two`, `LieAlgebra.weylRealizationTrunc_two_expanded`:
  finite-order polynomial differential operator truncations and low-order expansions.
- `LieAlgebra.weylRealizationOp`, `LieAlgebra.weylRealizationTrunc_apply_of_totalDegree_le`:
  locally finite formal differential operator realization on `MvPolynomial σ k`.
- `MvPolynomial.span_sum_smul_X_pow_eq_top`: linear powers `(∑ tᵢ Xᵢ)^N` span `MvPolynomial σ ℚ`.
- `LieAlgebra.symmetrizationEquiv_weylRealizationOp`, `LieAlgebra.weylRealizationOp_lie`,
  `LieAlgebra.weylRealizationMap`, `LieAlgebra.weylRealizationMap_lie`,
  `LieAlgebra.weylRealizationOp_one`, `LieAlgebra.linear_pow_weylRealizationOp_one`,
  `LieAlgebra.weylRealizationOp_X`, `LieAlgebra.lie_weylRealizationTrunc_one_weylMulX`:
  PBW intertwiner theorem, Lie bracket homomorphism, and explicit polynomial actions.
- `LieAlgebra.weylAlgebraAdMat`, `LieAlgebra.weylAlgebraRealizationTrunc`,
  `LieAlgebra.toPolynomialEndAlgHom_weylAlgebraRealizationTrunc`,
  `LieAlgebra.totalDegree_weylAlgebraRealizationTrunc_le`: universal `WeylAlgebra k σ` lifts.
- `LieAlgebra.exists_nonabelian_weylRealization`: concrete non-abelian witness over `ℚ`.
-/

public section

universe u v w

/-! ### Structure constants and adjoint differential operator matrices -/

namespace LieAlgebra

section StructureConstants

variable {k : Type u} {σ : Type v} {L : Type w}
  [CommRing k] [LieRing L] [LieAlgebra k L]

/-- Structure constants `c_{r i}^s` of a Lie algebra `L` with respect to a `k`-basis `b`,
defined by `⁅b r, b i⁆ = ∑ s, structConst b r i s • b s`. -/
noncomputable def structConst (b : Module.Basis σ k L) (r i s : σ) : k :=
  b.repr ⁅b r, b i⁆ s

/-- Definitional equality for `LieAlgebra.structConst`. -/
theorem structConst_def (b : Module.Basis σ k L) (r i s : σ) :
    structConst b r i s = b.repr ⁅b r, b i⁆ s := by
  rw [structConst]

/-- Skew-symmetry of structure constants: `structConst b r i s = -structConst b i r s`. -/
theorem structConst_skew (b : Module.Basis σ k L) (r i s : σ) :
    structConst b r i s = -structConst b i r s := by
  rw [structConst_def, structConst_def, ← lie_skew (b r) (b i), map_neg, Finsupp.coe_neg,
    Pi.neg_apply]

/-- Diagonal vanishing of structure constants: `structConst b r r s = 0`. -/
@[simp, grind =]
theorem structConst_self (b : Module.Basis σ k L) (r s : σ) :
    structConst b r r s = 0 := by
  simp [structConst_def]

/-- Expansion of the Lie bracket of two basis elements in terms of `structConst`. -/
theorem bracket_basis_eq_sum [Fintype σ] (b : Module.Basis σ k L) (r i : σ) :
    ⁅b r, b i⁆ = ∑ s : σ, structConst b r i s • b s := by
  simp only [structConst_def]
  exact (b.sum_repr ⁅b r, b i⁆).symm

/-- Expansion of the commutator `⁅ι k (b r), ι k (b i)⁆` in `UniversalEnvelopingAlgebra k L`
in terms of `structConst`. -/
theorem ι_bracket_basis_eq_sum [Fintype σ] (b : Module.Basis σ k L) (r i : σ) :
    ⁅UniversalEnvelopingAlgebra.ι k (b r), UniversalEnvelopingAlgebra.ι k (b i)⁆ =
      ∑ s : σ, structConst b r i s • UniversalEnvelopingAlgebra.ι k (b s) := by
  have hlie :
      ⁅UniversalEnvelopingAlgebra.ι k (b r), UniversalEnvelopingAlgebra.ι k (b i)⁆ =
        UniversalEnvelopingAlgebra.ι k ⁅b r, b i⁆ := by
    let _ : LieRing (UniversalEnvelopingAlgebra k L) := LieRing.ofAssociativeRing
    let _ : LieAlgebra k (UniversalEnvelopingAlgebra k L) := LieAlgebra.ofAssociativeAlgebra
    exact (LieHom.map_lie (UniversalEnvelopingAlgebra.ι k) (b r) (b i)).symm
  rw [hlie, bracket_basis_eq_sum b r i, map_sum]
  simp_rw [map_smul]

end StructureConstants

section WeylAdMat

variable {k : Type u} {σ : Type v} {L : Type w}
  [CommRing k] [Fintype σ] [LieRing L] [LieAlgebra k L]

/-- The matrix of first-order adjoint differential operators
`(weylAdMat b) r s = ∑ i, c_{r i}^s ∂_i` acting on `MvPolynomial σ k`. -/
noncomputable def weylAdMat (b : Module.Basis σ k L) :
    Matrix σ σ (Module.End k (MvPolynomial σ k)) :=
  Matrix.of fun r s ↦ ∑ i : σ, structConst b r i s • MvPolynomial.weylPderiv k i

/-- Definitional equality for `LieAlgebra.weylAdMat`. -/
theorem weylAdMat_def (b : Module.Basis σ k L) :
    weylAdMat b =
      Matrix.of fun r s ↦ ∑ i : σ, structConst b r i s • MvPolynomial.weylPderiv k i := by
  rw [weylAdMat]

/-- Matrix-entry evaluation for `LieAlgebra.weylAdMat`. -/
@[simp, grind =]
theorem weylAdMat_apply (b : Module.Basis σ k L) (r s : σ) :
    weylAdMat b r s = ∑ i : σ, structConst b r i s • MvPolynomial.weylPderiv k i := by
  rw [weylAdMat]
  rfl

private theorem weylAdMat_apply_eq_zero_of_totalDegree_eq_zero (b : Module.Basis σ k L)
    (r s : σ) {q : MvPolynomial σ k} (hq : q.totalDegree = 0) :
    weylAdMat b r s q = 0 := by
  have hC : q = MvPolynomial.C (q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq
  rw [hC, weylAdMat_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp

private theorem totalDegree_weylAdMat_apply_le (b : Module.Basis σ k L)
    (r s : σ) (q : MvPolynomial σ k) :
    (weylAdMat b r s q).totalDegree ≤ q.totalDegree - 1 := by
  rw [weylAdMat_apply, LinearMap.sum_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  rw [LinearMap.smul_apply]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_pderiv_le i q)

variable [DecidableEq σ]

/-- Every entry of the `m`-th power `(weylAdMat b ^ m)` lowers total polynomial degree by at
least `m`. -/
theorem totalDegree_weylAdMat_pow_apply_le (b : Module.Basis σ k L) :
    ∀ (m : ℕ) (a s : σ) (q : MvPolynomial σ k),
      ((weylAdMat b ^ m) a s q).totalDegree ≤ q.totalDegree - m
  | 0, a, s, q => by
    rw [pow_zero]
    by_cases has : a = s
    · subst has; simp
    · simp [Matrix.one_apply_ne has]
  | m + 1, a, s, q => by
    rw [pow_succ, Matrix.mul_apply, LinearMap.sum_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
    rw [mul_apply_eq_comp]
    have h1 := totalDegree_weylAdMat_pow_apply_le b m a r (weylAdMat b r s q)
    have h2 := totalDegree_weylAdMat_apply_le b r s q
    omega

/-- Every entry of `(weylAdMat b ^ m)` annihilates every polynomial of total degree strictly less
than `m`. -/
theorem weylAdMat_pow_eq_zero_of_totalDegree_lt (b : Module.Basis σ k L) :
    ∀ {m : ℕ} (a s : σ) {q : MvPolynomial σ k},
      q.totalDegree < m → (weylAdMat b ^ m) a s q = 0
  | 0, _, _, _, hq => (Nat.not_lt_zero _ hq).elim
  | m + 1, a, s, q, hq => by
    rw [pow_succ, Matrix.mul_apply, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [mul_apply_eq_comp]
    rcases eq_or_ne q.totalDegree 0 with hq0 | hq0
    · rw [weylAdMat_apply_eq_zero_of_totalDegree_eq_zero b r s hq0, map_zero]
    · have hlt : (weylAdMat b r s q).totalDegree < m := by
        have hle := totalDegree_weylAdMat_apply_le b r s q
        omega
      exact weylAdMat_pow_eq_zero_of_totalDegree_lt b a r hlt

/-- Every entry of `(weylAdMat b ^ m)` lies in the polynomial Weyl algebra
`MvPolynomial.weylAlgebra k σ`. -/
theorem weylAdMat_pow_mem_weylAlgebra (b : Module.Basis σ k L) :
    ∀ (m : ℕ) (r s : σ), (weylAdMat b ^ m) r s ∈ MvPolynomial.weylAlgebra k σ
  | 0, r, s => by
    rw [pow_zero]
    by_cases hrs : r = s
    · subst hrs; simp [(MvPolynomial.weylAlgebra k σ).one_mem]
    · simp [Matrix.one_apply_ne hrs, (MvPolynomial.weylAlgebra k σ).zero_mem]
  | m + 1, r, s => by
    rw [pow_succ, Matrix.mul_apply]
    refine (MvPolynomial.weylAlgebra k σ).sum_mem fun u _ ↦ ?_
    refine (MvPolynomial.weylAlgebra k σ).mul_mem (weylAdMat_pow_mem_weylAlgebra b m r u) ?_
    rw [weylAdMat_apply]
    exact (MvPolynomial.weylAlgebra k σ).sum_mem fun i _ ↦
      (MvPolynomial.weylAlgebra k σ).smul_mem
        (MvPolynomial.weylPderiv_mem_weylAlgebra k i) _

end WeylAdMat

section AdCoeffMat

variable {k : Type u} {σ : Type v} {L : Type w}
  [CommRing k] [Fintype σ] [LieRing L] [LieAlgebra k L]

/-- Scalar adjoint matrix `(adCoeffMat b t) r s = ∑ i, t i * structConst b r i s` associated
to a linear combination `∑ i, t i • b i`. -/
noncomputable def adCoeffMat (b : Module.Basis σ k L) (t : σ → k) : Matrix σ σ k :=
  Matrix.of fun r s ↦ ∑ i : σ, t i * structConst b r i s

/-- Definitional equality for `LieAlgebra.adCoeffMat`. -/
theorem adCoeffMat_def (b : Module.Basis σ k L) (t : σ → k) :
    adCoeffMat b t = Matrix.of fun r s ↦ ∑ i : σ, t i * structConst b r i s := by
  rw [adCoeffMat]

/-- Matrix-entry evaluation for `LieAlgebra.adCoeffMat`. -/
@[simp, grind =]
theorem adCoeffMat_apply (b : Module.Basis σ k L) (t : σ → k) (r s : σ) :
    adCoeffMat b t r s = ∑ i : σ, t i * structConst b r i s := by
  rw [adCoeffMat]
  rfl

private lemma pderiv_sum_smul_X (t : σ → k) (i : σ) :
    MvPolynomial.pderiv i (∑ j : σ, t j • MvPolynomial.X j) = MvPolynomial.C (t i) := by
  classical
  simp [map_sum, MvPolynomial.pderiv_X, Pi.single_apply, ← MvPolynomial.C_eq_smul_one]

variable [Algebra ℚ k]

private lemma algebraMap_inv_factorial_mul_succ (n : ℕ) :
    algebraMap ℚ k ((n + 1).factorial : ℚ)⁻¹ * (((n + 1 : ℕ) : k)) =
      algebraMap ℚ k (n.factorial : ℚ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ k), ← map_mul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [h1]

private lemma weylPderiv_smul_linear_pow (t : σ → k) (i : σ) (n : ℕ) :
    MvPolynomial.weylPderiv k i
        (algebraMap ℚ k ((n + 1).factorial : ℚ)⁻¹ •
          (∑ j : σ, t j • MvPolynomial.X j) ^ (n + 1)) =
      t i • (algebraMap ℚ k (n.factorial : ℚ)⁻¹ • (∑ j : σ, t j • MvPolynomial.X j) ^ n) := by
  rw [LinearMap.map_smul, MvPolynomial.weylPderiv_apply, Derivation.leibniz_pow,
    pderiv_sum_smul_X, Nat.add_sub_cancel, smul_eq_mul, mul_comm _ (MvPolynomial.C (t i)),
    ← MvPolynomial.smul_eq_C_mul, ← Nat.cast_smul_eq_nsmul k,
    smul_comm ((n + 1 : ℕ) : k) (t i), smul_smul, smul_smul,
    mul_right_comm _ (t i), algebraMap_inv_factorial_mul_succ, ← smul_smul, smul_comm]

private lemma weylAdMat_smul_linear_pow (b : Module.Basis σ k L) (t : σ → k)
    (r s : σ) (n : ℕ) :
    weylAdMat b r s
        (algebraMap ℚ k ((n + 1).factorial : ℚ)⁻¹ •
          (∑ j : σ, t j • MvPolynomial.X j) ^ (n + 1)) =
      adCoeffMat b t r s •
        (algebraMap ℚ k (n.factorial : ℚ)⁻¹ • (∑ j : σ, t j • MvPolynomial.X j) ^ n) := by
  rw [weylAdMat_apply, LinearMap.sum_apply, adCoeffMat_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, weylPderiv_smul_linear_pow, smul_smul, mul_comm (t i)]

variable [DecidableEq σ]

/-- Action of `(weylAdMat b ^ m) a s` on a normalized linear power
`(N!)⁻¹ • (∑ i, tᵢ Xᵢ)^N`. -/
theorem weylAdMat_pow_smul_linear_pow (b : Module.Basis σ k L) (t : σ → k) :
    ∀ (m N : ℕ) (a s : σ),
      (weylAdMat b ^ m) a s
          (algebraMap ℚ k (N.factorial : ℚ)⁻¹ • (∑ i : σ, t i • MvPolynomial.X i) ^ N) =
        if m ≤ N then
          ((adCoeffMat b t ^ m) a s) •
            (algebraMap ℚ k ((N - m).factorial : ℚ)⁻¹ •
              (∑ i : σ, t i • MvPolynomial.X i) ^ (N - m))
        else 0
  | 0, N, a, s => by
    simp only [Nat.zero_le, ↓reduceIte, pow_zero, Nat.sub_zero]
    by_cases has : a = s
    · subst has; simp
    · simp [Matrix.one_apply_ne has]
  | m + 1, 0, a, s => by
    simp only [Nat.not_add_one_le_zero, ↓reduceIte]
    refine weylAdMat_pow_eq_zero_of_totalDegree_lt b a s ?_
    simp
  | m + 1, n + 1, a, s => by
    rw [pow_succ, Matrix.mul_apply, LinearMap.sum_apply]
    have hterm : ∀ r : σ,
        ((weylAdMat b ^ m) a r * weylAdMat b r s)
            (algebraMap ℚ k ((n + 1).factorial : ℚ)⁻¹ •
              (∑ i : σ, t i • MvPolynomial.X i) ^ (n + 1)) =
          if m ≤ n then
            ((adCoeffMat b t ^ m) a r * adCoeffMat b t r s) •
              (algebraMap ℚ k ((n - m).factorial : ℚ)⁻¹ •
                (∑ i : σ, t i • MvPolynomial.X i) ^ (n - m))
          else 0 := by
      intro r
      rw [mul_apply_eq_comp, weylAdMat_smul_linear_pow, LinearMap.map_smul,
        weylAdMat_pow_smul_linear_pow b t m n a r]
      split_ifs with hmn
      · rw [smul_smul, mul_comm (adCoeffMat b t r s)]
      · rw [smul_zero]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
    by_cases hmn : m ≤ n
    · have hmn1 : m + 1 ≤ n + 1 := Nat.succ_le_succ hmn
      simp only [hmn, ↓reduceIte, hmn1, Nat.succ_sub_succ, ← Finset.sum_smul]
      congr 1
    · have hmn1 : ¬ (m + 1 ≤ n + 1) := fun h ↦ hmn (Nat.le_of_succ_le_succ h)
      simp [hmn, hmn1]

omit [Algebra ℚ k] in
/-- Iterated opposite-adjoint action `(mulRight k u - mulLeft k u) ^ m` on a basis generator
`UniversalEnvelopingAlgebra.ι k (b a)` for `u = ∑ i, tᵢ ι(bᵢ)`. -/
theorem rightMinusLeftMul_pow_ι_basis (b : Module.Basis σ k L) (t : σ → k) :
    ∀ (m : ℕ) (a : σ),
      let u := ∑ i : σ, t i • UniversalEnvelopingAlgebra.ι k (b i)
      ((LinearMap.mulRight k u - LinearMap.mulLeft k u) ^ m)
          (UniversalEnvelopingAlgebra.ι k (b a)) =
        ∑ s : σ, ((adCoeffMat b t ^ m) a s) • UniversalEnvelopingAlgebra.ι k (b s)
  | 0, a => by
    simp [Matrix.one_apply]
  | m + 1, a => by
    intro u
    rw [pow_succ', mul_apply_eq_comp, rightMinusLeftMul_pow_ι_basis b t m a, map_sum]
    simp_rw [LinearMap.map_smul, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply]
    have hstep : ∀ r : σ,
        UniversalEnvelopingAlgebra.ι k (b r) * u -
          u * UniversalEnvelopingAlgebra.ι k (b r) =
          ∑ s : σ, adCoeffMat b t r s • UniversalEnvelopingAlgebra.ι k (b s) := by
      intro r
      simp only [u, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub]
      have hbr : ∀ i : σ,
          UniversalEnvelopingAlgebra.ι k (b r) * UniversalEnvelopingAlgebra.ι k (b i) -
            UniversalEnvelopingAlgebra.ι k (b i) * UniversalEnvelopingAlgebra.ι k (b r) =
            ∑ s : σ, structConst b r i s • UniversalEnvelopingAlgebra.ι k (b s) := by
        intro i
        simpa [Ring.lie_def] using ι_bracket_basis_eq_sum b r i
      simp_rw [hbr, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [adCoeffMat_apply, Finset.sum_smul]
    simp_rw [hstep, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_smul, pow_succ, Matrix.mul_apply]

end AdCoeffMat

/-! ### Finite-order truncations and formal differential operator realization -/

section RealizationDef

variable {k : Type u} {σ : Type v} {L : Type w}
  [CommRing k] [Algebra ℚ k] [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra k L]

/-- Order-`N` truncation of the differential operator realization of `b a` in
`Module.End k (MvPolynomial σ k)`. -/
noncomputable def weylRealizationTrunc (b : Module.Basis σ k L) (N : ℕ) (a : σ) :
    Module.End k (MvPolynomial σ k) :=
  ∑ m ∈ Finset.range (N + 1),
    algebraMap ℚ k (bernoulli' m / (m.factorial : ℚ)) •
      ∑ s : σ, MvPolynomial.weylMulX k s * (weylAdMat b ^ m) a s

/-- Definitional equality for `LieAlgebra.weylRealizationTrunc`. -/
theorem weylRealizationTrunc_def (b : Module.Basis σ k L) (N : ℕ) (a : σ) :
    weylRealizationTrunc b N a =
      ∑ m ∈ Finset.range (N + 1),
        algebraMap ℚ k (bernoulli' m / (m.factorial : ℚ)) •
          ∑ s : σ, MvPolynomial.weylMulX k s * (weylAdMat b ^ m) a s := by
  rw [weylRealizationTrunc]

/-- Evaluation of `weylRealizationTrunc b N a` on a polynomial `q : MvPolynomial σ k`. -/
@[simp, grind =]
theorem weylRealizationTrunc_apply (b : Module.Basis σ k L) (N : ℕ) (a : σ)
    (q : MvPolynomial σ k) :
    weylRealizationTrunc b N a q =
      ∑ m ∈ Finset.range (N + 1),
        algebraMap ℚ k (bernoulli' m / (m.factorial : ℚ)) •
          ∑ s : σ, MvPolynomial.X s * ((weylAdMat b ^ m) a s q) := by
  simp [weylRealizationTrunc]

/-- Every finite-order truncation `weylRealizationTrunc b N a` belongs to the polynomial Weyl
algebra `MvPolynomial.weylAlgebra k σ`. -/
theorem weylRealizationTrunc_mem_weylAlgebra (b : Module.Basis σ k L) (N : ℕ) (a : σ) :
    weylRealizationTrunc b N a ∈ MvPolynomial.weylAlgebra k σ := by
  rw [weylRealizationTrunc_def]
  refine (MvPolynomial.weylAlgebra k σ).sum_mem fun m _ ↦ ?_
  refine (MvPolynomial.weylAlgebra k σ).smul_mem ?_ _
  exact (MvPolynomial.weylAlgebra k σ).sum_mem fun s _ ↦
    (MvPolynomial.weylAlgebra k σ).mul_mem (MvPolynomial.weylMulX_mem_weylAlgebra k s)
      (weylAdMat_pow_mem_weylAlgebra b m a s)

/-- Truncations at orders `N₁` and `N₂` above `q.totalDegree` produce the same value on `q`. -/
theorem weylRealizationTrunc_apply_eq_of_le (b : Module.Basis σ k L)
    {q : MvPolynomial σ k} {N₁ N₂ : ℕ} (h₁ : q.totalDegree ≤ N₁) (h₂ : q.totalDegree ≤ N₂)
    (a : σ) :
    weylRealizationTrunc b N₁ a q = weylRealizationTrunc b N₂ a q := by
  have hcut : ∀ N : ℕ, q.totalDegree ≤ N →
      weylRealizationTrunc b N a q = weylRealizationTrunc b q.totalDegree a q := by
    intro N hN
    simp only [weylRealizationTrunc_apply]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_).symm
    intro m _ hm
    rw [Finset.mem_range, not_lt] at hm
    have hzero : ∑ s : σ, MvPolynomial.X s * ((weylAdMat b ^ m) a s q) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rw [weylAdMat_pow_eq_zero_of_totalDegree_lt b a s hm, mul_zero]
    rw [hzero, smul_zero]
  exact (hcut N₁ h₁).trans (hcut N₂ h₂).symm

/-- Explicit differential operator realization of the basis element `b a` acting on
`MvPolynomial σ k` via the locally finite Duhamel–Bernoulli series. -/
noncomputable def weylRealizationOp (b : Module.Basis σ k L) (a : σ) :
    Module.End k (MvPolynomial σ k) where
  toFun q := weylRealizationTrunc b q.totalDegree a q
  map_add' p q := by
    let N := max p.totalDegree q.totalDegree
    have hpq : (p + q).totalDegree ≤ N := MvPolynomial.totalDegree_add p q
    have h1 := weylRealizationTrunc_apply_eq_of_le b (le_rfl (a := (p + q).totalDegree)) hpq a
    have h2 := weylRealizationTrunc_apply_eq_of_le b (le_rfl (a := p.totalDegree))
      (le_max_left p.totalDegree q.totalDegree) a
    have h3 := weylRealizationTrunc_apply_eq_of_le b (le_rfl (a := q.totalDegree))
      (le_max_right p.totalDegree q.totalDegree) a
    rw [h1, h2, h3, map_add]
  map_smul' c q := by
    have h1 := weylRealizationTrunc_apply_eq_of_le b (le_rfl (a := (c • q).totalDegree))
      (MvPolynomial.totalDegree_smul_le c q) a
    rw [h1, LinearMap.map_smul, RingHom.id_apply]

/-- Definitional equality for `LieAlgebra.weylRealizationOp` in terms of
`weylRealizationTrunc`. -/
theorem weylRealizationOp_def (b : Module.Basis σ k L) (a : σ) (q : MvPolynomial σ k) :
    weylRealizationOp b a q = weylRealizationTrunc b q.totalDegree a q := by
  rw [weylRealizationOp]
  rfl

/-- Explicit finite-sum evaluation of `weylRealizationOp b a q`. -/
theorem weylRealizationOp_apply (b : Module.Basis σ k L) (a : σ) (q : MvPolynomial σ k) :
    weylRealizationOp b a q =
      ∑ m ∈ Finset.range (q.totalDegree + 1),
        algebraMap ℚ k (bernoulli' m / (m.factorial : ℚ)) •
          ∑ s : σ, (MvPolynomial.weylMulX k s * (weylAdMat b ^ m) a s) q := by
  simp [weylRealizationOp_def]

/-- For every polynomial `q` of total degree at most `N`, the truncation
`weylRealizationTrunc b N a` agrees with `weylRealizationOp b a` on `q`. -/
theorem weylRealizationTrunc_apply_of_totalDegree_le (b : Module.Basis σ k L) {N : ℕ} (a : σ)
    {q : MvPolynomial σ k} (hq : q.totalDegree ≤ N) :
    weylRealizationTrunc b N a q = weylRealizationOp b a q :=
  weylRealizationTrunc_apply_eq_of_le b hq le_rfl a

/-- Order-0 truncation equals coordinate multiplication `MvPolynomial.weylMulX k a`. -/
@[simp, grind =]
theorem weylRealizationTrunc_zero (b : Module.Basis σ k L) (a : σ) :
    weylRealizationTrunc b 0 a = MvPolynomial.weylMulX k a := by
  rw [weylRealizationTrunc_def, Finset.range_one, Finset.sum_singleton]
  simp only [bernoulli'_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_smul,
    pow_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro s _ hsa
    simp [hsa.symm]
  · intro h
    exact (h (Finset.mem_univ a)).elim

/-- Order-1 truncation formula:
`weylMulX k a + (1 / 2) • ∑ s i, structConst b a i s • (weylMulX k s * weylPderiv k i)`. -/
theorem weylRealizationTrunc_one (b : Module.Basis σ k L) (a : σ) :
    weylRealizationTrunc b 1 a =
      MvPolynomial.weylMulX k a +
        algebraMap ℚ k (1 / 2 : ℚ) •
          ∑ s : σ, ∑ i : σ,
            structConst b a i s • (MvPolynomial.weylMulX k s * MvPolynomial.weylPderiv k i) := by
  rw [weylRealizationTrunc_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have h0 :
      algebraMap ℚ k (bernoulli' 0 / ((0 : ℕ).factorial : ℚ)) •
          ∑ s : σ, MvPolynomial.weylMulX k s * (weylAdMat b ^ 0) a s =
        MvPolynomial.weylMulX k a := by
    simpa [weylRealizationTrunc_def] using weylRealizationTrunc_zero b a
  rw [h0]
  congr 1
  simp only [bernoulli'_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [weylAdMat_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_smul_comm _ _ _

/-- Order-2 truncation recursion adding `(1 / 12) • ∑ s, weylMulX k s * (weylAdMat b ^ 2) a s`. -/
theorem weylRealizationTrunc_two (b : Module.Basis σ k L) (a : σ) :
    weylRealizationTrunc b 2 a =
      weylRealizationTrunc b 1 a +
        algebraMap ℚ k (1 / 12 : ℚ) •
          ∑ s : σ, MvPolynomial.weylMulX k s * (weylAdMat b ^ 2) a s := by
  rw [weylRealizationTrunc_def, Finset.sum_range_succ, ← weylRealizationTrunc_def]
  have hcoeff : bernoulli' 2 / ((2 : ℕ).factorial : ℚ) = (1 / 12 : ℚ) := by
    rw [bernoulli'_two]
    norm_num
  rw [hcoeff]

/-- Fully expanded order-2 truncation formula in terms of structure constants and
`weylMulX k s * weylPderiv k i * weylPderiv k j`. -/
theorem weylRealizationTrunc_two_expanded (b : Module.Basis σ k L) (a : σ) :
    weylRealizationTrunc b 2 a =
      MvPolynomial.weylMulX k a +
        algebraMap ℚ k (1 / 2 : ℚ) •
          ∑ s : σ, ∑ i : σ,
            structConst b a i s • (MvPolynomial.weylMulX k s * MvPolynomial.weylPderiv k i) +
        algebraMap ℚ k (1 / 12 : ℚ) •
          ∑ s : σ, ∑ r : σ, ∑ i : σ, ∑ j : σ,
            (structConst b a i r * structConst b r j s) •
              (MvPolynomial.weylMulX k s * MvPolynomial.weylPderiv k i *
                MvPolynomial.weylPderiv k j) := by
  rw [weylRealizationTrunc_two, weylRealizationTrunc_one]
  congr 2
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sq, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [weylAdMat_apply, weylAdMat_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm (structConst b r j s)]

end RealizationDef

end LieAlgebra

/-! ### Density of linear powers over the rationals -/

namespace MvPolynomial

open Finset

/-- Over `ℚ`, the linear powers `(∑ i, tᵢ Xᵢ)^N` span the entire polynomial ring
`MvPolynomial σ ℚ` for every finite index type `σ`. -/
theorem span_sum_smul_X_pow_eq_top (σ : Type v) [Fintype σ] :
    Submodule.span ℚ
        {p : MvPolynomial σ ℚ | ∃ (N : ℕ) (t : σ → ℚ), p = (∑ i : σ, t i • X i) ^ N} =
      ⊤ := by
  classical
  let W : Submodule ℚ (MvPolynomial σ ℚ) :=
    Submodule.span ℚ
      {p : MvPolynomial σ ℚ | ∃ (N : ℕ) (t : σ → ℚ), p = (∑ i : σ, t i • X i) ^ N}
  change W = ⊤
  rw [Submodule.eq_top_iff']
  intro q
  have hq : q = ∑ α ∈ q.support, q.coeff α • monomial α (1 : ℚ) := by
    conv_lhs => rw [← q.support_sum_monomial_coeff]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hq]
  refine Submodule.sum_mem W fun α _ ↦ Submodule.smul_mem W _ ?_
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W]
  intro φ hφ
  let N : ℕ := ∑ i : σ, α i
  let toFinsupp : (σ → ℕ) → (σ →₀ ℕ) := fun k ↦ Finsupp.equivFunOnFinite.symm k
  let P : MvPolynomial σ ℚ :=
    ∑ k ∈ Finset.piAntidiag Finset.univ N,
      C ((Nat.multinomial Finset.univ k : ℚ) * φ (monomial (toFinsupp k) 1)) *
        ∏ i : σ, X i ^ k i
  have hprod_mon : ∀ k : σ → ℕ, (∏ i : σ, (X i : MvPolynomial σ ℚ) ^ k i) =
      monomial (toFinsupp k) 1 := by
    intro k
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  have heval : ∀ t : σ → ℚ, eval t P = 0 := by
    intro t
    have hpow : (∑ i : σ, t i • (X i : MvPolynomial σ ℚ)) ^ N =
        ∑ k ∈ Finset.piAntidiag Finset.univ N,
          ((Nat.multinomial Finset.univ k : ℚ) * ∏ i : σ, t i ^ k i) •
            monomial (toFinsupp k) 1 := by
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : (∏ i : σ, (t i • (X i : MvPolynomial σ ℚ)) ^ k i) =
          (∏ i : σ, t i ^ k i) • monomial (toFinsupp k) 1 := by
        simp_rw [smul_pow, Algebra.smul_def, Finset.prod_mul_distrib, hprod_mon k]
        congr 1
        simp [map_prod, map_pow]
      rw [hterm, Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]
    have hmem : (∑ i : σ, t i • (X i : MvPolynomial σ ℚ)) ^ N ∈ W :=
      Submodule.subset_span ⟨N, t, rfl⟩
    have hzero : φ ((∑ i : σ, t i • (X i : MvPolynomial σ ℚ)) ^ N) = 0 :=
      (Submodule.mem_dualAnnihilator φ).mp hφ _ hmem
    rw [hpow, map_sum] at hzero
    simp only [map_smul, smul_eq_mul] at hzero
    rw [← hzero]
    simp only [P, map_sum, map_mul, eval_C, map_prod, map_pow, eval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hP0 : P = 0 := MvPolynomial.funext heval
  have hcoeff : P.coeff α = (Nat.multinomial Finset.univ (⇑α) : ℚ) * φ (monomial α 1) := by
    simp only [P, hprod_mon, coeff_sum, coeff_C_mul, coeff_monomial]
    have hα_mem : (⇑α : σ → ℕ) ∈ Finset.piAntidiag Finset.univ N := by
      simp [Finset.mem_piAntidiag, N]
    rw [Finset.sum_eq_single (⇑α)]
    · have hto : toFinsupp (⇑α) = α := Finsupp.equivFunOnFinite.symm_apply_apply α
      simp [hto]
    · intro k _ hk
      have hne : toFinsupp k ≠ α := by
        intro h
        apply hk
        have hfun := congrArg (fun f : σ →₀ ℕ ↦ (f : σ → ℕ)) h
        simpa [toFinsupp] using hfun
      simp [hne]
    · intro hnot
      exact absurd hα_mem hnot
  rw [hP0] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hpos : (Nat.multinomial Finset.univ (⇑α) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos _ _))
  exact (mul_eq_zero.mp hcoeff.symm).resolve_left hpos

end MvPolynomial

/-! ### PBW intertwiner theorem and Lie homomorphism consequences -/

namespace LieAlgebra

section Intertwiner

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma neg_ad_pow_eq_rightMinusLeftMul_pow {k : Type u} {A : Type*}
    [CommRing k] [Ring A] [Algebra k A] [Algebra ℚ A] (u v : A) (m : ℕ) :
    ((-LieAlgebra.ad ℚ A u) ^ m) v =
      ((LinearMap.mulRight k u - LinearMap.mulLeft k u) ^ m) v := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    simp [LieRing.of_associative_ring_bracket]

variable {k : Type u} {σ : Type v} {L : Type w}
  [CommRing k] [Algebra ℚ k] [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra k L]
  (b : Module.Basis σ k L)

private lemma symmetrizationEquiv_weylRealizationOp_norm_linear_pow
    (a : σ) (t : σ → k) (N : ℕ) :
    UniversalEnvelopingAlgebra.symmetrizationEquiv b
        (weylRealizationOp b a
          (algebraMap ℚ k (N.factorial : ℚ)⁻¹ •
            (∑ i : σ, t i • MvPolynomial.X i) ^ N)) =
      UniversalEnvelopingAlgebra.ι k (b a) *
        UniversalEnvelopingAlgebra.symmetrizationEquiv b
          (algebraMap ℚ k (N.factorial : ℚ)⁻¹ • (∑ i : σ, t i • MvPolynomial.X i) ^ N) := by
  let A := UniversalEnvelopingAlgebra k L
  let u : A := ∑ i : σ, t i • UniversalEnvelopingAlgebra.ι k (b i)
  let _ : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra' fun r w ↦ by
    simp [Algebra.commutes]
  let _ : IsScalarTower ℚ k A := IsScalarTower.of_algebraMap_eq' rfl
  have hdeg :
      (algebraMap ℚ k (N.factorial : ℚ)⁻¹ •
        (∑ i : σ, t i • (MvPolynomial.X i : MvPolynomial σ k)) ^ N).totalDegree ≤ N := by
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_pow _ N).trans ?_
    have hlin : (∑ i : σ, t i • (MvPolynomial.X i : MvPolynomial σ k)).totalDegree ≤ 1 := by
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      rw [MvPolynomial.X]
      simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : k)
    exact (Nat.mul_le_mul_left N hlin).trans (by simp)
  rw [← weylRealizationTrunc_apply_of_totalDegree_le b a hdeg, weylRealizationTrunc_def,
    LinearMap.sum_apply, UniversalEnvelopingAlgebra.symmetrizationEquiv_apply, map_sum]
  have hterm : ∀ m ∈ Finset.range (N + 1),
      UniversalEnvelopingAlgebra.symmetrizationLinearMap b
          ((algebraMap ℚ k (bernoulli' m / (m.factorial : ℚ)) •
            ∑ s : σ, MvPolynomial.weylMulX k s * (weylAdMat b ^ m) a s)
            (algebraMap ℚ k (N.factorial : ℚ)⁻¹ •
              (∑ i : σ, t i • MvPolynomial.X i) ^ N)) =
        (bernoulli' m / (m.factorial : ℚ) * ((N - m + 1).factorial : ℚ)⁻¹) •
          ∑ j ∈ Finset.antidiagonal (N - m),
            u ^ j.1 * ((-LieAlgebra.ad ℚ A u) ^ m) (UniversalEnvelopingAlgebra.ι k (b a)) *
              u ^ j.2 := by
    intro m hm
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    have hterm_s : ∀ s : σ,
        UniversalEnvelopingAlgebra.symmetrizationLinearMap b
            ((MvPolynomial.weylMulX k s * (weylAdMat b ^ m) a s)
              (algebraMap ℚ k (N.factorial : ℚ)⁻¹ • (∑ i : σ, t i • MvPolynomial.X i) ^ N)) =
          ((adCoeffMat b t ^ m) a s) • (algebraMap ℚ k ((N - m).factorial : ℚ)⁻¹ •
            (algebraMap ℚ k ((↑(N - m) + 1 : ℚ)⁻¹) • ∑ j ∈ Finset.antidiagonal (N - m),
              u ^ j.1 * UniversalEnvelopingAlgebra.ι k (b s) * u ^ j.2)) := fun s ↦ by
      rw [mul_apply_eq_comp, MvPolynomial.weylMulX_apply,
        weylAdMat_pow_smul_linear_pow b t m N a s]
      split_ifs
      rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, map_smul, map_smul,
        UniversalEnvelopingAlgebra.symmetrizationLinearMap_X_mul_pow_linear]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm_s s]
    have hinner :
        (∑ s : σ, ((adCoeffMat b t ^ m) a s) •
            (algebraMap ℚ k ((N - m).factorial : ℚ)⁻¹ •
              (algebraMap ℚ k ((↑(N - m) + 1 : ℚ)⁻¹) •
                ∑ j ∈ Finset.antidiagonal (N - m),
                  u ^ j.1 * UniversalEnvelopingAlgebra.ι k (b s) * u ^ j.2))) =
          algebraMap ℚ k ((N - m + 1).factorial : ℚ)⁻¹ •
            ∑ j ∈ Finset.antidiagonal (N - m),
              u ^ j.1 *
                ((-LieAlgebra.ad ℚ A u) ^ m) (UniversalEnvelopingAlgebra.ι k (b a)) * u ^ j.2 := by
      have hfac :
          algebraMap ℚ k ((N - m).factorial : ℚ)⁻¹ *
              algebraMap ℚ k ((↑(N - m) + 1 : ℚ)⁻¹) =
            algebraMap ℚ k ((N - m + 1).factorial : ℚ)⁻¹ := by
        rw [← map_mul]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm, Nat.cast_add, Nat.cast_one]
      have hswap : ∀ s : σ,
          ((adCoeffMat b t ^ m) a s) •
              (algebraMap ℚ k ((N - m).factorial : ℚ)⁻¹ •
                (algebraMap ℚ k ((↑(N - m) + 1 : ℚ)⁻¹) •
                  ∑ j ∈ Finset.antidiagonal (N - m),
                    u ^ j.1 * UniversalEnvelopingAlgebra.ι k (b s) * u ^ j.2)) =
            algebraMap ℚ k ((N - m + 1).factorial : ℚ)⁻¹ •
              (((adCoeffMat b t ^ m) a s) •
                ∑ j ∈ Finset.antidiagonal (N - m),
                  u ^ j.1 * UniversalEnvelopingAlgebra.ι k (b s) * u ^ j.2) := by
        intro s
        rw [smul_smul, smul_smul, smul_smul, mul_assoc ((adCoeffMat b t ^ m) a s), hfac, mul_comm]
      simp_rw [hswap, ← Finset.smul_sum]
      congr 1
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : ∀ s : σ, ((adCoeffMat b t ^ m) a s) •
          (u ^ j.1 * UniversalEnvelopingAlgebra.ι k (b s) * u ^ j.2) =
          u ^ j.1 * (((adCoeffMat b t ^ m) a s) • UniversalEnvelopingAlgebra.ι k (b s)) *
            u ^ j.2 := fun s ↦ by
        rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
      rw [Finset.sum_congr rfl fun s _ ↦ h1 s, ← Finset.sum_mul, ← Finset.mul_sum,
        neg_ad_pow_eq_rightMinusLeftMul_pow (k := k) u (UniversalEnvelopingAlgebra.ι k (b a)) m,
        rightMinusLeftMul_pow_ι_basis b t m a]
    rw [hinner, smul_smul, ← map_mul, IsScalarTower.algebraMap_smul k]
  rw [Finset.sum_congr rfl hterm]
  have hanti :
      (∑ m ∈ Finset.range (N + 1),
          (bernoulli' m / (m.factorial : ℚ) * ((N - m + 1).factorial : ℚ)⁻¹) •
            ∑ j ∈ Finset.antidiagonal (N - m),
              u ^ j.1 * ((-LieAlgebra.ad ℚ A u) ^ m) (UniversalEnvelopingAlgebra.ι k (b a)) *
                u ^ j.2) =
        ∑ p ∈ Finset.antidiagonal N,
          (bernoulli' p.1 / (p.1.factorial : ℚ) * ((p.2 + 1).factorial : ℚ)⁻¹) •
            ∑ j ∈ Finset.antidiagonal p.2,
              u ^ j.1 * ((-LieAlgebra.ad ℚ A u) ^ p.1) (UniversalEnvelopingAlgebra.ι k (b a)) *
                u ^ j.2 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m n ↦ (bernoulli' m / (m.factorial : ℚ) * ((n + 1).factorial : ℚ)⁻¹) •
        ∑ j ∈ Finset.antidiagonal n,
          u ^ j.1 * ((-LieAlgebra.ad ℚ A u) ^ m) (UniversalEnvelopingAlgebra.ι k (b a)) *
            u ^ j.2)]
  rw [hanti, LieAlgebra.duhamel_bernoulli' N u (UniversalEnvelopingAlgebra.ι k (b a)),
    UniversalEnvelopingAlgebra.symmetrizationEquiv_apply, map_smul,
    UniversalEnvelopingAlgebra.symmetrizationLinearMap_pow_linear, ← Algebra.mul_smul_comm,
    IsScalarTower.algebraMap_smul k]

/-- The PBW intertwiner identity on every linear power `(∑ i, tᵢ Xᵢ)^N`. -/
theorem symmetrizationEquiv_weylRealizationOp_linear_pow
    (a : σ) (t : σ → k) (N : ℕ) :
    UniversalEnvelopingAlgebra.symmetrizationEquiv b
        (weylRealizationOp b a ((∑ i : σ, t i • MvPolynomial.X i) ^ N)) =
      UniversalEnvelopingAlgebra.ι k (b a) *
        UniversalEnvelopingAlgebra.symmetrizationEquiv b
          ((∑ i : σ, t i • MvPolynomial.X i) ^ N) := by
  have h := congrArg (fun x ↦ algebraMap ℚ k (N.factorial : ℚ) • x)
    (symmetrizationEquiv_weylRealizationOp_norm_linear_pow b a t N)
  have hcancel :
      algebraMap ℚ k (N.factorial : ℚ) •
          (algebraMap ℚ k (N.factorial : ℚ)⁻¹ •
            (∑ i : σ, t i • (MvPolynomial.X i : MvPolynomial σ k)) ^ N) =
        (∑ i : σ, t i • MvPolynomial.X i) ^ N := by
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)),
      map_one, one_smul]
  simpa only [← map_smul, ← Algebra.mul_smul_comm, hcancel] using h

end Intertwiner

section MainTheorems

variable {k : Type u} {σ : Type v} {L : Type w}
  [CommRing k] [Algebra ℚ k] [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra k L]
  (b : Module.Basis σ k L)

/-- **PBW Intertwiner Theorem**: under the symmetrization equivalence
`UniversalEnvelopingAlgebra.symmetrizationEquiv b : MvPolynomial σ k ≃ₗ[k] U(L)`,
`weylRealizationOp b a` intertwines left multiplication by `UniversalEnvelopingAlgebra.ι k (b a)`
for every polynomial `q : MvPolynomial σ k`. -/
theorem symmetrizationEquiv_weylRealizationOp (a : σ) (q : MvPolynomial σ k) :
    UniversalEnvelopingAlgebra.symmetrizationEquiv b (weylRealizationOp b a q) =
      UniversalEnvelopingAlgebra.ι k (b a) *
        UniversalEnvelopingAlgebra.symmetrizationEquiv b q := by
  let D : MvPolynomial σ k →ₗ[k] UniversalEnvelopingAlgebra k L :=
    (UniversalEnvelopingAlgebra.symmetrizationEquiv b).toLinearMap.comp (weylRealizationOp b a) -
      (LinearMap.mulLeft k (UniversalEnvelopingAlgebra.ι k (b a))).comp
        (UniversalEnvelopingAlgebra.symmetrizationEquiv b).toLinearMap
  have hD_lin : ∀ (N : ℕ) (t : σ → k), D ((∑ i : σ, t i • MvPolynomial.X i) ^ N) = 0 := by
    intro N t
    dsimp only [D]
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.mulLeft_apply,
      symmetrizationEquiv_weylRealizationOp_linear_pow, sub_self]
  let S : Submodule ℚ (MvPolynomial σ ℚ) :=
    { carrier := {p | D (MvPolynomial.map (algebraMap ℚ k) p) = 0}
      zero_mem' := by simp
      add_mem' := fun {p₁ p₂} hp₁ hp₂ ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at hp₁ hp₂ ⊢
        rw [hp₁, hp₂, add_zero]
      smul_mem' := fun r {p} hp ↦ by
        simp only [Set.mem_ofPred_eq] at hp ⊢
        have hmap : MvPolynomial.map (algebraMap ℚ k) (r • p) =
            algebraMap ℚ k r • MvPolynomial.map (algebraMap ℚ k) p := by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
        rw [hmap, LinearMap.map_smul, hp, smul_zero] }
  have hW : Submodule.span ℚ
      {p : MvPolynomial σ ℚ |
        ∃ (N : ℕ) (t : σ → ℚ), p = (∑ i : σ, t i • MvPolynomial.X i) ^ N} ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨N, t, rfl⟩
    change D (MvPolynomial.map (algebraMap ℚ k) ((∑ i : σ, t i • MvPolynomial.X i) ^ N)) = 0
    have hmap : MvPolynomial.map (algebraMap ℚ k) ((∑ i : σ, t i • MvPolynomial.X i) ^ N) =
        (∑ i : σ, algebraMap ℚ k (t i) • MvPolynomial.X i) ^ N := by
      rw [map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
        ← MvPolynomial.smul_eq_C_mul]
    rw [hmap]
    exact hD_lin N (fun i ↦ algebraMap ℚ k (t i))
  have hS : S = ⊤ := eq_top_iff.mpr ((MvPolynomial.span_sum_smul_X_pow_eq_top σ).symm.le.trans hW)
  have hmon : ∀ α : σ →₀ ℕ, D (MvPolynomial.monomial α (1 : k)) = 0 := by
    intro α
    have hmem : MvPolynomial.monomial α (1 : ℚ) ∈ S := hS ▸ Submodule.mem_top
    change D (MvPolynomial.map (algebraMap ℚ k) (MvPolynomial.monomial α (1 : ℚ))) = 0 at hmem
    simpa [MvPolynomial.map_monomial] using hmem
  have hDq : D q = 0 := by
    have hq : q = ∑ α ∈ q.support, q.coeff α • MvPolynomial.monomial α (1 : k) := by
      conv_lhs => rw [← q.support_sum_monomial_coeff]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hq, map_sum]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [LinearMap.map_smul, hmon α, smul_zero]
  exact sub_eq_zero.mp hDq

/-- `symmetrizationLinearMap` form of the PBW intertwiner theorem. -/
theorem symmetrizationLinearMap_weylRealizationOp (a : σ) (q : MvPolynomial σ k) :
    UniversalEnvelopingAlgebra.symmetrizationLinearMap b (weylRealizationOp b a q) =
      UniversalEnvelopingAlgebra.ι k (b a) *
        UniversalEnvelopingAlgebra.symmetrizationLinearMap b q := by
  rw [← UniversalEnvelopingAlgebra.symmetrizationEquiv_apply,
    ← UniversalEnvelopingAlgebra.symmetrizationEquiv_apply, symmetrizationEquiv_weylRealizationOp]

/-- Inverse PBW form: `(symmetrizationEquiv b).symm` conjugates left multiplication by
`UniversalEnvelopingAlgebra.ι k (b a)` to `weylRealizationOp b a`. -/
theorem symmetrizationEquiv_symm_ι_mul (a : σ) (x : UniversalEnvelopingAlgebra k L) :
    (UniversalEnvelopingAlgebra.symmetrizationEquiv b).symm
        (UniversalEnvelopingAlgebra.ι k (b a) * x) =
      weylRealizationOp b a ((UniversalEnvelopingAlgebra.symmetrizationEquiv b).symm x) := by
  apply (UniversalEnvelopingAlgebra.symmetrizationEquiv b).injective
  rw [LinearEquiv.apply_symm_apply, symmetrizationEquiv_weylRealizationOp,
    LinearEquiv.apply_symm_apply]

/-- **Lie bracket homomorphism**: the differential operators `weylRealizationOp b a` satisfy the
Lie bracket relations `⁅weylRealizationOp b a, weylRealizationOp b c⁆ = ∑ r, c_{a c}^r ρ(b r)`. -/
theorem weylRealizationOp_lie (a c : σ) :
    ⁅weylRealizationOp b a, weylRealizationOp b c⁆ =
      ∑ r : σ, structConst b a c r • weylRealizationOp b r := by
  apply LinearMap.ext
  intro q
  apply (UniversalEnvelopingAlgebra.symmetrizationEquiv b).injective
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
    symmetrizationEquiv_weylRealizationOp, symmetrizationEquiv_weylRealizationOp,
    symmetrizationEquiv_weylRealizationOp, symmetrizationEquiv_weylRealizationOp,
    ← mul_assoc, ← mul_assoc, ← sub_mul, ← Ring.lie_def, ι_bracket_basis_eq_sum b a c]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    symmetrizationEquiv_weylRealizationOp, Finset.sum_mul, Algebra.smul_mul_assoc]

/-- Extended $k$-linear map `L →ₗ[k] Module.End k (MvPolynomial σ k)` induced by
`weylRealizationOp b` on the basis `b`. -/
noncomputable def weylRealizationMap : L →ₗ[k] Module.End k (MvPolynomial σ k) :=
  b.constr k (weylRealizationOp b)

/-- Definitional equality for `LieAlgebra.weylRealizationMap`. -/
theorem weylRealizationMap_def :
    weylRealizationMap b = b.constr k (weylRealizationOp b) := by
  rw [weylRealizationMap]

/-- Evaluation of `weylRealizationMap b` on a basis vector `b a`. -/
@[simp, grind =]
theorem weylRealizationMap_basis (a : σ) :
    weylRealizationMap b (b a) = weylRealizationOp b a :=
  b.constr_basis k (weylRealizationOp b) a

/-- PBW intertwiner identity for `weylRealizationMap b x` and arbitrary `x : L`. -/
theorem symmetrizationEquiv_weylRealizationMap (x : L) (q : MvPolynomial σ k) :
    UniversalEnvelopingAlgebra.symmetrizationEquiv b (weylRealizationMap b x q) =
      UniversalEnvelopingAlgebra.ι k x *
        UniversalEnvelopingAlgebra.symmetrizationEquiv b q := by
  have hx : x = ∑ a : σ, b.repr x a • b a := (b.sum_repr x).symm
  conv_lhs => rw [hx, map_sum]
  conv_rhs => rw [hx, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, weylRealizationMap_basis, map_sum,
    map_smul, symmetrizationEquiv_weylRealizationOp, Finset.sum_mul, Algebra.smul_mul_assoc]

/-- `weylRealizationMap b` preserves Lie brackets for all `x, y : L`. -/
theorem weylRealizationMap_lie (x y : L) :
    ⁅weylRealizationMap b x, weylRealizationMap b y⁆ = weylRealizationMap b ⁅x, y⁆ := by
  apply LinearMap.ext
  intro q
  apply (UniversalEnvelopingAlgebra.symmetrizationEquiv b).injective
  have hlie :
      ⁅UniversalEnvelopingAlgebra.ι k x, UniversalEnvelopingAlgebra.ι k y⁆ =
        UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ := by
    let _ : LieRing (UniversalEnvelopingAlgebra k L) := LieRing.ofAssociativeRing
    let _ : LieAlgebra k (UniversalEnvelopingAlgebra k L) := LieAlgebra.ofAssociativeAlgebra
    exact (LieHom.map_lie (UniversalEnvelopingAlgebra.ι k) x y).symm
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
    symmetrizationEquiv_weylRealizationMap, symmetrizationEquiv_weylRealizationMap,
    symmetrizationEquiv_weylRealizationMap, symmetrizationEquiv_weylRealizationMap,
    symmetrizationEquiv_weylRealizationMap, ← mul_assoc, ← mul_assoc, ← sub_mul, ← Ring.lie_def,
    hlie]

/-- Evaluating `weylRealizationOp b a` on the constant polynomial `1` returns `MvPolynomial.X a`. -/
@[simp, grind =]
theorem weylRealizationOp_one (a : σ) :
    weylRealizationOp b a 1 = MvPolynomial.X a := by
  have h0 : (1 : MvPolynomial σ k).totalDegree ≤ 0 := by simp
  rw [← weylRealizationTrunc_apply_of_totalDegree_le b a h0, weylRealizationTrunc_zero,
    MvPolynomial.weylMulX_apply, mul_one]

/-- Iterated linear-combination action of `weylRealizationOp` under `symmetrizationEquiv b`. -/
theorem symmetrizationEquiv_linear_pow_weylRealizationOp (t : σ → k) :
    ∀ (N : ℕ) (q : MvPolynomial σ k),
      UniversalEnvelopingAlgebra.symmetrizationEquiv b
          (((∑ i : σ, t i • weylRealizationOp b i) ^ N) q) =
        (∑ i : σ, t i • UniversalEnvelopingAlgebra.ι k (b i)) ^ N *
          UniversalEnvelopingAlgebra.symmetrizationEquiv b q
  | 0, q => by simp
  | N + 1, q => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, LinearMap.sum_apply, map_sum]
    simp_rw [LinearMap.smul_apply, map_smul, symmetrizationEquiv_weylRealizationOp,
      symmetrizationEquiv_linear_pow_weylRealizationOp t N q]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Algebra.smul_mul_assoc, mul_assoc]

/-- Evaluating `(∑ i, tᵢ weylRealizationOp b i) ^ N` on `1` equals the polynomial linear power
`(∑ i, tᵢ Xᵢ) ^ N`. -/
theorem linear_pow_weylRealizationOp_one (t : σ → k) (N : ℕ) :
    ((∑ i : σ, t i • weylRealizationOp b i) ^ N) 1 =
      (∑ i : σ, t i • MvPolynomial.X i) ^ N := by
  apply (UniversalEnvelopingAlgebra.symmetrizationEquiv b).injective
  rw [symmetrizationEquiv_linear_pow_weylRealizationOp,
    UniversalEnvelopingAlgebra.symmetrizationEquiv_apply,
    UniversalEnvelopingAlgebra.symmetrizationLinearMap_one, mul_one,
    UniversalEnvelopingAlgebra.symmetrizationEquiv_apply,
    UniversalEnvelopingAlgebra.symmetrizationLinearMap_pow_linear]

/-- Exact action of `weylRealizationOp b a` on a coordinate indeterminate `MvPolynomial.X c`. -/
theorem weylRealizationOp_X (a c : σ) :
    weylRealizationOp b a (MvPolynomial.X c) =
      MvPolynomial.X a * MvPolynomial.X c +
        algebraMap ℚ k (1 / 2 : ℚ) • ∑ s : σ, structConst b a c s • MvPolynomial.X s := by
  have hdeg : (MvPolynomial.X c : MvPolynomial σ k).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]
    simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single c 1) (1 : k)
  rw [← weylRealizationTrunc_apply_of_totalDegree_le b a hdeg, weylRealizationTrunc_one]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    mul_apply_eq_comp, MvPolynomial.weylMulX_apply, MvPolynomial.weylPderiv_apply,
    MvPolynomial.pderiv_X, Pi.single_apply]
  congr 2
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single c]
  · simp [Algebra.smul_def]
  · intro i _ hic
    simp [hic.symm]
  · intro hnot
    exact absurd (Finset.mem_univ c) hnot

/-- Exact commutator of the order-1 truncation `weylRealizationTrunc b 1 a` with coordinate
multiplication `MvPolynomial.weylMulX k c`. -/
theorem lie_weylRealizationTrunc_one_weylMulX (a c : σ) :
    ⁅weylRealizationTrunc b 1 a, MvPolynomial.weylMulX k c⁆ =
      algebraMap ℚ k (1 / 2 : ℚ) •
        ∑ s : σ, structConst b a c s • MvPolynomial.weylMulX k s := by
  rw [Ring.lie_def, weylRealizationTrunc_one]
  have hcommX :
      MvPolynomial.weylMulX k a * MvPolynomial.weylMulX k c =
        MvPolynomial.weylMulX k c * MvPolynomial.weylMulX k a :=
    MvPolynomial.weylMulX_comm k a c
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  rw [hcommX, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · rw [mul_assoc (MvPolynomial.weylMulX k s), ← mul_assoc (MvPolynomial.weylMulX k c),
      MvPolynomial.weylMulX_comm k c s, mul_assoc (MvPolynomial.weylMulX k s),
      ← smul_sub, ← mul_sub, MvPolynomial.weylPderiv_mul_weylMulX_self, add_sub_cancel_left,
      mul_one]
  · intro i _ hic
    rw [mul_assoc (MvPolynomial.weylMulX k s), ← mul_assoc (MvPolynomial.weylMulX k c),
      MvPolynomial.weylMulX_comm k c s, mul_assoc (MvPolynomial.weylMulX k s),
      ← smul_sub, ← mul_sub, MvPolynomial.weylPderiv_mul_weylMulX_of_ne k hic, sub_self, mul_zero,
      smul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ c) hnot

/-- Evaluating `⁅weylRealizationOp b a, MvPolynomial.weylMulX k c⁆` on `1` yields
`(1 / 2) • ∑ s, structConst b a c s • X s`. -/
theorem lie_weylRealizationOp_weylMulX_one (a c : σ) :
    ⁅weylRealizationOp b a, MvPolynomial.weylMulX k c⁆ 1 =
      algebraMap ℚ k (1 / 2 : ℚ) • ∑ s : σ, structConst b a c s • MvPolynomial.X s := by
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    MvPolynomial.weylMulX_apply, mul_one, MvPolynomial.weylMulX_apply,
    weylRealizationOp_one, weylRealizationOp_X, mul_comm (MvPolynomial.X c), add_sub_cancel_left]

end MainTheorems

/-! ### Universal Weyl algebra lifts of finite-order truncations -/

section UniversalWeylLift

variable {k : Type u} {σ : Type v} {L : Type w}
  [CommRing k] [Fintype σ] [LieRing L] [LieAlgebra k L]

/-- Matrix of first-order adjoint differential generators in `WeylAlgebra k σ`:
`(weylAlgebraAdMat b) r s = ∑ i, structConst b r i s • WeylAlgebra.D k i`. -/
noncomputable def weylAlgebraAdMat (b : Module.Basis σ k L) :
    Matrix σ σ (WeylAlgebra k σ) :=
  Matrix.of fun r s ↦ ∑ i : σ, structConst b r i s • WeylAlgebra.D k i

/-- Definitional equality for `LieAlgebra.weylAlgebraAdMat`. -/
theorem weylAlgebraAdMat_def (b : Module.Basis σ k L) :
    weylAlgebraAdMat b = Matrix.of fun r s ↦ ∑ i : σ, structConst b r i s • WeylAlgebra.D k i := by
  rw [weylAlgebraAdMat]

/-- Matrix-entry evaluation for `LieAlgebra.weylAlgebraAdMat`. -/
@[simp, grind =]
theorem weylAlgebraAdMat_apply (b : Module.Basis σ k L) (r s : σ) :
    weylAlgebraAdMat b r s = ∑ i : σ, structConst b r i s • WeylAlgebra.D k i := by
  rw [weylAlgebraAdMat]
  rfl

/-- Applying `WeylAlgebra.toPolynomialEndAlgHom k σ` entrywise to `weylAlgebraAdMat b` yields
`weylAdMat b`. -/
@[simp, grind =]
theorem toPolynomialEndAlgHom_weylAlgebraAdMat (b : Module.Basis σ k L) :
    (weylAlgebraAdMat b).map (WeylAlgebra.toPolynomialEndAlgHom k σ) = weylAdMat b := by
  ext r s
  simp [weylAlgebraAdMat, weylAdMat]

variable [DecidableEq σ]

/-- Applying `WeylAlgebra.toPolynomialEndAlgHom k σ` to `(weylAlgebraAdMat b ^ m) r s` yields
`(weylAdMat b ^ m) r s`. -/
@[simp, grind =]
theorem toPolynomialEndAlgHom_weylAlgebraAdMat_pow (b : Module.Basis σ k L) :
    ∀ (m : ℕ) (r s : σ),
      WeylAlgebra.toPolynomialEndAlgHom k σ ((weylAlgebraAdMat b ^ m) r s) =
        (weylAdMat b ^ m) r s
  | 0, r, s => by
    rw [pow_zero, pow_zero]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [Matrix.one_apply_ne hrs]
  | m + 1, r, s => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_mul, toPolynomialEndAlgHom_weylAlgebraAdMat_pow b m r u]
    simp [weylAlgebraAdMat, weylAdMat]

variable [Algebra ℚ k]

/-- Order-`N` truncation of the Weyl realization lifted directly to the universal Weyl algebra
`WeylAlgebra k σ`. -/
noncomputable def weylAlgebraRealizationTrunc (b : Module.Basis σ k L) (N : ℕ) (a : σ) :
    WeylAlgebra k σ :=
  ∑ m ∈ Finset.range (N + 1),
    algebraMap ℚ k (bernoulli' m / (m.factorial : ℚ)) •
      ∑ s : σ, WeylAlgebra.X k s * (weylAlgebraAdMat b ^ m) a s

/-- Definitional equality for `LieAlgebra.weylAlgebraRealizationTrunc`. -/
theorem weylAlgebraRealizationTrunc_def (b : Module.Basis σ k L) (N : ℕ) (a : σ) :
    weylAlgebraRealizationTrunc b N a =
      ∑ m ∈ Finset.range (N + 1),
        algebraMap ℚ k (bernoulli' m / (m.factorial : ℚ)) •
          ∑ s : σ, WeylAlgebra.X k s * (weylAlgebraAdMat b ^ m) a s := by
  rw [weylAlgebraRealizationTrunc]

/-- The polynomial representation `WeylAlgebra.toPolynomialEndAlgHom k σ` sends
`weylAlgebraRealizationTrunc b N a` to `weylRealizationTrunc b N a`. -/
@[simp, grind =]
theorem toPolynomialEndAlgHom_weylAlgebraRealizationTrunc (b : Module.Basis σ k L)
    (N : ℕ) (a : σ) :
    WeylAlgebra.toPolynomialEndAlgHom k σ (weylAlgebraRealizationTrunc b N a) =
      weylRealizationTrunc b N a := by
  rw [weylAlgebraRealizationTrunc_def, weylRealizationTrunc_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, WeylAlgebra.toPolynomialEndAlgHom_X, toPolynomialEndAlgHom_weylAlgebraAdMat_pow]

/-- Explicit `WeylAlgebra.lift` form of `toPolynomialEndAlgHom_weylAlgebraRealizationTrunc`. -/
theorem lift_weylAlgebraRealizationTrunc (b : Module.Basis σ k L) (N : ℕ) (a : σ) :
    WeylAlgebra.lift k
        ⟨(MvPolynomial.weylMulX k, MvPolynomial.weylPderiv k),
          MvPolynomial.isWeylPair_weylMulX_weylPderiv k σ⟩
        (weylAlgebraRealizationTrunc b N a) =
      weylRealizationTrunc b N a := by
  rw [← WeylAlgebra.toPolynomialEndAlgHom_def]
  exact toPolynomialEndAlgHom_weylAlgebraRealizationTrunc b N a

/-- Order-0 universal Weyl truncation equals `WeylAlgebra.X k a`. -/
@[simp, grind =]
theorem weylAlgebraRealizationTrunc_zero (b : Module.Basis σ k L) (a : σ) :
    weylAlgebraRealizationTrunc b 0 a = WeylAlgebra.X k a := by
  rw [weylAlgebraRealizationTrunc_def, Finset.range_one, Finset.sum_singleton]
  simp only [bernoulli'_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_smul,
    pow_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro s _ hsa
    simp [hsa.symm]
  · intro h
    exact (h (Finset.mem_univ a)).elim

/-- Order-1 universal Weyl truncation formula in `WeylAlgebra k σ`. -/
theorem weylAlgebraRealizationTrunc_one (b : Module.Basis σ k L) (a : σ) :
    weylAlgebraRealizationTrunc b 1 a =
      WeylAlgebra.X k a +
        algebraMap ℚ k (1 / 2 : ℚ) •
          ∑ s : σ, ∑ i : σ, structConst b a i s • (WeylAlgebra.X k s * WeylAlgebra.D k i) := by
  rw [weylAlgebraRealizationTrunc_def, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  have h0 :
      algebraMap ℚ k (bernoulli' 0 / ((0 : ℕ).factorial : ℚ)) •
          ∑ s : σ, WeylAlgebra.X k s * (weylAlgebraAdMat b ^ 0) a s =
        WeylAlgebra.X k a := by
    simpa [weylAlgebraRealizationTrunc_def] using weylAlgebraRealizationTrunc_zero b a
  rw [h0]
  congr 1
  simp only [bernoulli'_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [weylAlgebraAdMat_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_smul_comm _ _ _

/-- Order-2 universal Weyl truncation recursion in `WeylAlgebra k σ`. -/
theorem weylAlgebraRealizationTrunc_two (b : Module.Basis σ k L) (a : σ) :
    weylAlgebraRealizationTrunc b 2 a =
      weylAlgebraRealizationTrunc b 1 a +
        algebraMap ℚ k (1 / 12 : ℚ) •
          ∑ s : σ, WeylAlgebra.X k s * (weylAlgebraAdMat b ^ 2) a s := by
  rw [weylAlgebraRealizationTrunc_def, Finset.sum_range_succ, ← weylAlgebraRealizationTrunc_def]
  have hcoeff : bernoulli' 2 / ((2 : ℕ).factorial : ℚ) = (1 / 12 : ℚ) := by
    rw [bernoulli'_two]
    norm_num
  rw [hcoeff]

/-- PBW total degree bound: `weylAlgebraRealizationTrunc b N a` lies in PBW degree at most
`N + 1`. -/
theorem totalDegree_weylAlgebraRealizationTrunc_le (b : Module.Basis σ k L)
    (N : ℕ) (a : σ) :
    (weylAlgebraRealizationTrunc b N a).totalDegree ≤ N + 1 := by
  have had_mem : ∀ (m : ℕ) (r s : σ),
      (weylAlgebraAdMat b ^ m) r s ∈ WeylAlgebra.pbwDegreeLE k σ m := by
    intro m
    induction m with
    | zero =>
      intro r s
      rw [pow_zero]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [Matrix.one_apply_ne hrs]
    | succ m ih =>
      intro r s
      rw [pow_succ, Matrix.mul_apply]
      refine Submodule.sum_mem _ fun u _ ↦ ?_
      have h1 : (weylAlgebraAdMat b) u s ∈ WeylAlgebra.pbwDegreeLE k σ 1 := by
        rw [weylAlgebraAdMat_apply]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (WeylAlgebra.D_mem_pbwDegreeLE_one k i)
      exact WeylAlgebra.mul_mem_pbwDegreeLE (ih r u) h1
  change weylAlgebraRealizationTrunc b N a ∈ WeylAlgebra.pbwDegreeLE k σ (N + 1)
  rw [weylAlgebraRealizationTrunc_def]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ ↦ ?_)
  have hmul :
      WeylAlgebra.X k s * (weylAlgebraAdMat b ^ m) a s ∈ WeylAlgebra.pbwDegreeLE k σ (1 + m) :=
    WeylAlgebra.mul_mem_pbwDegreeLE (WeylAlgebra.X_mem_pbwDegreeLE_one k s) (had_mem m a s)
  exact WeylAlgebra.pbwDegreeLE_mono (by omega) hmul

end UniversalWeylLift

/-! ### Non-vacuity witness on a non-abelian Lie algebra -/

section NonVacuity

private def so3Mat (c : Fin 3 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 2 => -(c 0)
    | 2, 1 => c 0
    | 2, 0 => -(c 1)
    | 0, 2 => c 1
    | 0, 1 => -(c 2)
    | 1, 0 => c 2
    | _, _ => 0

private lemma so3Mat_mem (c : Fin 3 → ℚ) :
    so3Mat c ∈ LieAlgebra.Orthogonal.so (Fin 3) ℚ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3Mat]

private noncomputable def so3Equiv :
    (Fin 3 → ℚ) ≃ₗ[ℚ] LieAlgebra.Orthogonal.so (Fin 3) ℚ where
  toFun c := ⟨so3Mat c, so3Mat_mem c⟩
  map_add' c₁ c₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3Mat] <;> ring
  map_smul' r c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3Mat]
  invFun A k :=
    match k with
    | 0 => A.1 2 1
    | 1 => A.1 0 2
    | 2 => A.1 1 0
  left_inv c := by
    ext k
    fin_cases k <;> rfl
  right_inv A := by
    have hA : A.1.transpose = -A.1 := by
      have h := A.2
      rw [LieAlgebra.Orthogonal.mem_so] at h
      exact h
    have hdiag : ∀ i : Fin 3, A.1 i i = 0 := fun i ↦ by
      have hi : A.1 i i = -A.1 i i := congrFun (congrFun hA i) i
      linarith
    have h01 : A.1 0 1 = -A.1 1 0 := congrFun (congrFun hA 1) 0
    have h20 : A.1 2 0 = -A.1 0 2 := congrFun (congrFun hA 0) 2
    have h12 : A.1 1 2 = -A.1 2 1 := congrFun (congrFun hA 2) 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3Mat, hdiag, h01, h20, h12]

private noncomputable def so3Basis :
    Module.Basis (Fin 3) ℚ (LieAlgebra.Orthogonal.so (Fin 3) ℚ) :=
  Module.Basis.ofEquivFun so3Equiv.symm

private lemma so3Basis_coe (k : Fin 3) :
    (so3Basis k : Matrix (Fin 3) (Fin 3) ℚ) = so3Mat (Pi.single k 1) := by
  have h := congrArg (fun f ↦ (f k : Matrix (Fin 3) (Fin 3) ℚ))
    (Module.Basis.coe_ofEquivFun so3Equiv.symm)
  simp only [LinearEquiv.symm_symm] at h
  exact h

private lemma so3Basis_bracket_eq {a b c : Fin 3}
    (h : so3Mat (Pi.single a 1) * so3Mat (Pi.single b 1) -
        so3Mat (Pi.single b 1) * so3Mat (Pi.single a 1) = so3Mat (Pi.single c 1)) :
    ⁅so3Basis a, so3Basis b⁆ = so3Basis c := by
  apply Subtype.ext
  let _ : LieRing (Matrix (Fin 3) (Fin 3) ℚ) := LieRing.ofAssociativeRing
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, so3Basis_coe a, so3Basis_coe b, so3Basis_coe c, h]

private lemma so3Basis_bracket_01 : ⁅so3Basis 0, so3Basis 1⁆ = so3Basis 2 := by
  refine so3Basis_bracket_eq ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma so3Basis_bracket_12 : ⁅so3Basis 1, so3Basis 2⁆ = so3Basis 0 := by
  refine so3Basis_bracket_eq ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma so3Basis_bracket_20 : ⁅so3Basis 2, so3Basis 0⁆ = so3Basis 1 := by
  refine so3Basis_bracket_eq ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3Mat, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Non-vacuity witness**: the rational Lie algebra `so(3)` admits a finite basis with
nonzero structure constant `structConst b 0 1 2 = 1`, explicit angular-momentum first-order
truncation, nontrivial quadratic Bernoulli correction at order `2`, and faithful Lie bracket
relation `⁅weylRealizationOp b 0, weylRealizationOp b 1⁆ = weylRealizationOp b 2`. -/
theorem exists_nonabelian_weylRealization :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L) (b : Module.Basis (Fin 3) ℚ L),
      structConst b 0 1 2 = 1 ∧ structConst b 0 1 2 ≠ 0 ∧
        ⁅weylRealizationOp b 0, weylRealizationOp b 1⁆ = weylRealizationOp b 2 ∧
        weylRealizationTrunc b 1 0 = MvPolynomial.weylMulX ℚ 0 + (1 / 2 : ℚ) •
          (MvPolynomial.weylMulX ℚ 2 * MvPolynomial.weylPderiv ℚ 1 -
            MvPolynomial.weylMulX ℚ 1 * MvPolynomial.weylPderiv ℚ 2) ∧
        weylRealizationOp b 0 (MvPolynomial.X 1 ^ 2) ≠
          weylRealizationTrunc b 1 0 (MvPolynomial.X 1 ^ 2) := by
  refine ⟨LieAlgebra.Orthogonal.so (Fin 3) ℚ, inferInstance, inferInstance, so3Basis, ?_⟩
  have hsc01 : ∀ r : Fin 3, structConst so3Basis 0 1 r = if r = 2 then 1 else 0 := fun r ↦ by
    rw [structConst_def, so3Basis_bracket_01, Module.Basis.repr_self]; fin_cases r <;> simp
  have hsc02 : ∀ r : Fin 3, structConst so3Basis 0 2 r = if r = 1 then -1 else 0 := fun r ↦ by
    rw [structConst_skew, structConst_def, so3Basis_bracket_20, Module.Basis.repr_self]
    fin_cases r <;> simp
  have hsc12 : ∀ r : Fin 3, structConst so3Basis 1 2 r = if r = 0 then 1 else 0 := fun r ↦ by
    rw [structConst_def, so3Basis_bracket_12, Module.Basis.repr_self]; fin_cases r <;> simp
  have hsc21 : ∀ r : Fin 3, structConst so3Basis 2 1 r = if r = 0 then -1 else 0 := fun r ↦ by
    rw [structConst_skew, hsc12]; fin_cases r <;> simp
  have hsc012 : structConst so3Basis 0 1 2 = 1 := by simp [hsc01]
  have hlie :
      ⁅weylRealizationOp so3Basis 0, weylRealizationOp so3Basis 1⁆ =
        weylRealizationOp so3Basis 2 := by
    rw [weylRealizationOp_lie]; simp [hsc01]
  have htrunc1 :
      weylRealizationTrunc so3Basis 1 0 = MvPolynomial.weylMulX ℚ 0 + (1 / 2 : ℚ) •
        (MvPolynomial.weylMulX ℚ 2 * MvPolynomial.weylPderiv ℚ 1 -
          MvPolynomial.weylMulX ℚ 1 * MvPolynomial.weylPderiv ℚ 2) := by
    rw [weylRealizationTrunc_one]
    simp only [Fin.sum_univ_three, Fin.isValue, structConst_self, zero_smul, zero_add, hsc01,
      hsc02, map_div₀, map_one, map_ofNat]
    simp [sub_eq_add_neg]; abel
  have hdeg2 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 := by simp
  have hop_ne :
      weylRealizationOp so3Basis 0 (MvPolynomial.X 1 ^ 2) ≠
        weylRealizationTrunc so3Basis 1 0 (MvPolynomial.X 1 ^ 2) := by
    rw [← weylRealizationTrunc_apply_of_totalDegree_le so3Basis 0 hdeg2,
      weylRealizationTrunc_two_expanded]
    intro heq
    have hdiff :
        (algebraMap ℚ ℚ (1 / 12 : ℚ) •
            ∑ s : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
              (structConst so3Basis 0 i r * structConst so3Basis r j s) •
                (MvPolynomial.weylMulX ℚ s * MvPolynomial.weylPderiv ℚ i *
                  MvPolynomial.weylPderiv ℚ j)) (MvPolynomial.X 1 ^ 2) =
          (-1 / 6 : ℚ) • MvPolynomial.X 0 := by
      have h11s : ∀ s : Fin 3, (MvPolynomial.weylPderiv ℚ s) (MvPolynomial.X 1 ^ 2) =
          if s = 1 then (2 : ℚ) • MvPolynomial.X 1 else 0 := fun s ↦ by
        fin_cases s <;> simp [MvPolynomial.pderiv_X, pow_two, Derivation.leibniz, two_smul]
      have h11p : ∀ i j : Fin 3,
          (MvPolynomial.weylPderiv ℚ i) ((MvPolynomial.weylPderiv ℚ j) (MvPolynomial.X 1 ^ 2)) =
            if i = 1 ∧ j = 1 then (2 : MvPolynomial (Fin 3) ℚ) else 0 := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [h11s, MvPolynomial.pderiv_X, two_smul]
        norm_num
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, mul_apply_eq_comp,
        MvPolynomial.weylMulX_apply, h11p]
      have hsum_j : ∀ s r i : Fin 3,
          (∑ j : Fin 3, (structConst so3Basis 0 i r * structConst so3Basis r j s) •
            (MvPolynomial.X s * if i = 1 ∧ j = 1 then (2 : MvPolynomial (Fin 3) ℚ) else 0)) =
          if i = 1 then
            (structConst so3Basis 0 1 r * structConst so3Basis r 1 s) • (MvPolynomial.X s * 2)
          else 0 := fun s r i ↦ by fin_cases i <;> simp
      simp only [hsum_j, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_r : ∀ s : Fin 3,
          (∑ r : Fin 3, (structConst so3Basis 0 1 r * structConst so3Basis r 1 s) •
            (MvPolynomial.X s * (2 : MvPolynomial (Fin 3) ℚ))) =
          structConst so3Basis 2 1 s • (MvPolynomial.X s * 2) := fun s ↦ by simp [hsc01]
      simp only [hsum_r, Fin.sum_univ_three, Fin.isValue, hsc21, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        zero_smul, add_zero, neg_smul, one_smul]
      rw [show (algebraMap ℚ ℚ) (1 / 12 : ℚ) = (1 / 12 : ℚ) from rfl,
        mul_comm (MvPolynomial.X 0) 2, ← smul_eq_mul,
        show (2 : MvPolynomial (Fin 3) ℚ) = (2 : ℚ) • 1 from by rw [two_smul]; norm_num,
        smul_assoc, one_smul, smul_neg, smul_smul]
      norm_num
    rw [← weylRealizationTrunc_one] at heq
    have hzero :
        ((algebraMap ℚ ℚ (1 / 12 : ℚ) •
            ∑ s : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
              (structConst so3Basis 0 i r * structConst so3Basis r j s) •
                (MvPolynomial.weylMulX ℚ s * MvPolynomial.weylPderiv ℚ i *
                  MvPolynomial.weylPderiv ℚ j)) (MvPolynomial.X 1 ^ 2)) = 0 := by
      rw [LinearMap.add_apply] at heq; exact add_eq_left.mp heq
    rw [hdiff] at hzero
    have hcoeff' := congrArg (fun p : MvPolynomial (Fin 3) ℚ ↦ p.coeff (Finsupp.single 0 1)) hzero
    simp at hcoeff'
  exact ⟨hsc012, by norm_num [hsc012], hlie, htrunc1, hop_ne⟩

end NonVacuity

end LieAlgebra

end
