module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Vieta

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unramified Spherical Hecke Algebras, Satake Eigencharacters, and Gaussian $q$-Binomial Degrees

This module formalizes the algebraic core of the unramified Satake isomorphism and spherical Hecke
eigenvalue theory for $\mathrm{GL}_n$ over a non-archimedean local field $F_v$ with ring of
integers $\mathcal{O}_v$ and residue cardinality $q_v$, following M. Harris and R. Taylor (2001),
*The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals of Mathematics Studies 151,
Ch. I §I.3 and Ch. III §III.2, and I. Satake (1963), *Theory of spherical functions on reductive
algebraic groups over $\mathfrak{p}$-adic fields*, Publ. Math. IHÉS 18.

Under the Satake isomorphism
$$\mathcal{S} : \mathcal{H}(\mathrm{GL}_n(F_v), \mathrm{GL}_n(\mathcal{O}_v)) \xrightarrow{\sim}
  R[X_1^{\pm 1}, \dots, X_n^{\pm 1}]^{\mathfrak{S}_n},$$
the integral spherical polynomial subalgebra is modeled concretely by Mathlib's symmetric
polynomial subalgebra `MvPolynomial.symmetricSubalgebra (Fin n) R`. For a half-modulus parameter
`qHalf : R` representing $q_v^{1/2}$, the $k$-th normalized elementary spherical Hecke operator
$T_{v,k}$ associated with the minuscule coweight $\mu_k = (1^k, 0^{n-k})$ maps to
`heckeElemPoly n qHalf k = C (qHalf ^ (k * (n - k))) * MvPolynomial.esymm (Fin n) R k`.

## Main declarations

- Shift exponents: `satakeShiftExp`, `satakeShiftExp_sub_self`,
  `satakeShiftExp_add_two_mul_choose_two`.
- Spherical Hecke polynomials and Satake subalgebra elements: `heckeElemPoly`,
  `isSymmetric_heckeElemPoly`, `sphericalHeckeElem`, `heckeElemPoly_mul_comm`,
  `heckeElemPoly_self`, `heckeScaleAlgEquiv`, `heckeGenAlgEquiv`.
- Satake eigencharacters, Weyl invariance, contragredient duality, and orbit bijection:
  `satakeEvalHom`, `heckeEigenval`, `heckeEigenval_comp_perm`, `heckeEigenval_inv_mul_prod`,
  `WeylEquivalent`, `SameSphericalEigenvalues`, `satakeCharPoly`,
  `sameSphericalEigenvalues_iff_satakeEvalHom_eq`, `sameSphericalEigenvalues_iff_weylEquivalent`.
- Gaussian $q$-binomial degrees and trivial Satake specialization: `qBinom`, `qBinom_one_left`,
  `mul_qBinom_one_right`, `qBinom_succ_succ_dual`, `qBinom_symm`, `qBinom_one_mul_eq`,
  `geomSatakeTuple`, `trivialSatakeParams`, `heckeEigenval_trivialSatakeParams`.
- Concrete $\mathrm{GL}_2$, $\mathrm{GL}_3$ witnesses and Iwahori--Borel sharpness:
  `qBinom_gl2_one`, `heckeEigenval_gl2_one`, `gl2_frobCharPoly_eq_eichlerShimura`,
  `qBinom_gl3_one`, `qBinom_gl3_two`, `not_isSymmetric_X_zero_fin2`, `satakeEvalHom_X_zero_swap_ne`.

## Source correspondence

- Companion TeX `.../SatakeFrobeniusEigenvalues/UnramifiedHeckeAlgebra.tex`,
  `\label{def:sv-uha-hecke-poly}`, `\label{thm:sv-uha-hecke-symm}`,
  `\label{thm:sv-uha-poly-satake}`: Harris & Taylor (2001) Ch. III §III.2; Satake (1963) §3.
- Companion TeX `.../SatakeFrobeniusEigenvalues/UnramifiedHeckeAlgebra.tex`,
  `\label{def:sv-uha-satake-eval}`, `\label{thm:sv-uha-eigenval-props}`,
  `\label{def:sv-uha-weyl-equiv}`, `\label{thm:sv-uha-orbit-bijection}`: Harris & Taylor (2001)
  Ch. I §I.3 & Ch. III §III.2.
- Companion TeX `.../SatakeFrobeniusEigenvalues/UnramifiedHeckeAlgebra.tex`,
  `\label{def:sv-uha-qbinom}`, `\label{thm:sv-uha-qbinom-props}`,
  `\label{thm:sv-uha-qbinom-symm}`, `\label{thm:sv-uha-trivial-degree}`: Grassmannian double-coset
  degrees $\deg(T_{v,k}) = \binom{n}{k}_{q_v}$ and trivial-representation Satake specialization.
- Companion TeX `.../SatakeFrobeniusEigenvalues/UnramifiedHeckeAlgebra.tex`,
  `\label{prop:sv-uha-gl2-gl3}`, `\label{thm:sv-uha-sharpness}`: Concrete $\mathrm{GL}_2$ and
  $\mathrm{GL}_3$ formulas and Iwahori--Borel Weyl-invariance sharpness.
-/

@[expose] public section

namespace ShimuraVarieties.UnramifiedHecke

/-! ### 1. Satake Half-Modulus Shift Exponents and Normalized Spherical Hecke Polynomials -/

section ShiftExponent

/-- Half-modulus exponent `k * (n - k)` of the minuscule coweight `μ_k = (1^k, 0^{n-k})`. -/
def satakeShiftExp (n k : ℕ) : ℕ := k * (n - k)

/-- Definitional formula for `satakeShiftExp`. -/
theorem satakeShiftExp_def (n k : ℕ) : satakeShiftExp n k = k * (n - k) := rfl

/-- At coweight index `k = 0`, the Satake half-modulus shift exponent vanishes. -/
@[simp] theorem satakeShiftExp_zero (n : ℕ) : satakeShiftExp n 0 = 0 := by simp [satakeShiftExp]

/-- At the central determinant coweight `k = n`, the Satake half-modulus shift exponent vanishes. -/
@[simp] theorem satakeShiftExp_self (n : ℕ) : satakeShiftExp n n = 0 := by simp [satakeShiftExp]

/-- At the first minuscule coweight `k = 1`, the Satake half-modulus shift exponent is `n - 1`. -/
@[simp] theorem satakeShiftExp_one (n : ℕ) : satakeShiftExp n 1 = n - 1 := by simp [satakeShiftExp]

/-- For `k > n`, truncated subtraction forces `satakeShiftExp n k = 0`. -/
theorem satakeShiftExp_of_gt {n k : ℕ} (hk : n < k) : satakeShiftExp n k = 0 := by
  rw [satakeShiftExp, Nat.sub_eq_zero_of_le hk.le, mul_zero]

/-- Poincaré symmetry of the Grassmannian dimension `k * (n - k)` under `k ↦ n - k`. -/
theorem satakeShiftExp_sub_self {n k : ℕ} (hk : k ≤ n) :
    satakeShiftExp n (n - k) = satakeShiftExp n k := by
  rw [satakeShiftExp, satakeShiftExp, Nat.sub_sub_self hk, mul_comm]

/-- Concrete `GL_2` half-modulus exponent `satakeShiftExp 2 1 = 1` (requiring `q_v^{1/2}`). -/
@[simp] theorem satakeShiftExp_two_one : satakeShiftExp 2 1 = 1 := rfl

/-- Combinatorial identity `k * (n - k) + 2 * k.choose 2 = k * (n - 1)` for `1 ≤ k ≤ n`. -/
theorem satakeShiftExp_add_two_mul_choose_two {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    satakeShiftExp n k + 2 * Nat.choose k 2 = k * (n - 1) := by
  rw [satakeShiftExp, Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  zify [hk1, hkn, hk1.trans hkn]
  ring

end ShiftExponent

section SphericalPolynomials

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- For `k > n`, the `k`-th elementary symmetric polynomial in `n` variables vanishes. -/
theorem esymm_fin_of_gt {n k : ℕ} (hk : n < k) : MvPolynomial.esymm (Fin n) R k = 0 := by
  rw [MvPolynomial.esymm]
  have hempty : Finset.powersetCard k (Finset.univ : Finset (Fin n)) = ∅ := by
    rw [Finset.powersetCard_eq_empty, Finset.card_univ, Fintype.card_fin]
    exact hk
  rw [hempty, Finset.sum_empty]

/-- At `k = n`, the `n`-th elementary symmetric polynomial in `n` variables is `∏ i, X i`. -/
theorem esymm_fin_self (n : ℕ) :
    MvPolynomial.esymm (Fin n) R n = ∏ i : Fin n, MvPolynomial.X i := by
  rw [MvPolynomial.esymm]
  have hps : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hps, Finset.sum_singleton]

/-- Normalized `k`-th elementary spherical Hecke polynomial in `MvPolynomial (Fin n) R`, twisted
by the Satake half-modulus factor `qHalf ^ (k * (n - k))` of Harris--Taylor §III.2. -/
noncomputable def heckeElemPoly (n : ℕ) (qHalf : R) (k : ℕ) : MvPolynomial (Fin n) R :=
  MvPolynomial.C (qHalf ^ (k * (n - k))) * MvPolynomial.esymm (Fin n) R k

/-- Definitional formula for `heckeElemPoly`. -/
theorem heckeElemPoly_def (n : ℕ) (qHalf : R) (k : ℕ) :
    heckeElemPoly n qHalf k =
      MvPolynomial.C (qHalf ^ (k * (n - k))) * MvPolynomial.esymm (Fin n) R k := rfl

/-- Expression of `heckeElemPoly` using `satakeShiftExp`. -/
theorem heckeElemPoly_eq_satakeShiftExp (n : ℕ) (qHalf : R) (k : ℕ) :
    heckeElemPoly n qHalf k =
      MvPolynomial.C (qHalf ^ satakeShiftExp n k) * MvPolynomial.esymm (Fin n) R k := rfl

/-- Every permutation `σ : Equiv.Perm (Fin n)` fixes `heckeElemPoly n qHalf k`. -/
@[simp] theorem rename_heckeElemPoly (n : ℕ) (qHalf : R) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (heckeElemPoly n qHalf k) = heckeElemPoly n qHalf k := by
  rw [heckeElemPoly_def, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_esymm]

/-- Normalized spherical Hecke polynomials are symmetric in the Satake parameters. -/
@[simp] theorem isSymmetric_heckeElemPoly (n : ℕ) (qHalf : R) (k : ℕ) :
    MvPolynomial.IsSymmetric (heckeElemPoly n qHalf k) :=
  rename_heckeElemPoly n qHalf k

/-- Normalized spherical Hecke polynomials lie in `MvPolynomial.symmetricSubalgebra (Fin n) R`. -/
theorem heckeElemPoly_mem_symmetricSubalgebra (n : ℕ) (qHalf : R) (k : ℕ) :
    heckeElemPoly n qHalf k ∈ MvPolynomial.symmetricSubalgebra (Fin n) R :=
  isSymmetric_heckeElemPoly n qHalf k

/-- Bundled `k`-th normalized spherical Hecke operator in `symmetricSubalgebra (Fin n) R`. -/
noncomputable def sphericalHeckeElem (n : ℕ) (qHalf : R) (k : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin n) R :=
  ⟨heckeElemPoly n qHalf k, isSymmetric_heckeElemPoly n qHalf k⟩

/-- Definitional formula for `sphericalHeckeElem`. -/
theorem sphericalHeckeElem_def (n : ℕ) (qHalf : R) (k : ℕ) :
    sphericalHeckeElem n qHalf k =
      ⟨heckeElemPoly n qHalf k, isSymmetric_heckeElemPoly n qHalf k⟩ := rfl

/-- Coercion of `sphericalHeckeElem` back to `MvPolynomial (Fin n) R`. -/
@[simp] theorem coe_sphericalHeckeElem (n : ℕ) (qHalf : R) (k : ℕ) :
    (sphericalHeckeElem n qHalf k : MvPolynomial (Fin n) R) = heckeElemPoly n qHalf k := rfl

/-- All normalized spherical Hecke polynomials commute with one another. -/
theorem heckeElemPoly_mul_comm (n : ℕ) (qHalf : R) (j k : ℕ) :
    heckeElemPoly n qHalf j * heckeElemPoly n qHalf k =
      heckeElemPoly n qHalf k * heckeElemPoly n qHalf j := mul_comm _ _

/-- All bundled spherical Hecke operators commute inside `symmetricSubalgebra (Fin n) R`. -/
theorem sphericalHeckeElem_mul_comm (n : ℕ) (qHalf : R) (j k : ℕ) :
    sphericalHeckeElem n qHalf j * sphericalHeckeElem n qHalf k =
      sphericalHeckeElem n qHalf k * sphericalHeckeElem n qHalf j := mul_comm _ _

/-- General commutativity of the integral spherical Satake subalgebra. -/
theorem symmetricSubalgebra_mul_comm (n : ℕ) (x y : MvPolynomial.symmetricSubalgebra (Fin n) R) :
    x * y = y * x := mul_comm x y

/-- The `0`-th normalized spherical Hecke polynomial is the identity operator `1`. -/
@[simp] theorem heckeElemPoly_zero (n : ℕ) (qHalf : R) :
    heckeElemPoly n qHalf 0 = (1 : MvPolynomial (Fin n) R) := by simp [heckeElemPoly_def]

/-- The `0`-th bundled spherical Hecke operator is `1`. -/
@[simp] theorem sphericalHeckeElem_zero (n : ℕ) (qHalf : R) :
    sphericalHeckeElem n qHalf 0 = 1 := Subtype.ext (heckeElemPoly_zero n qHalf)

/-- Explicit formula for the first spherical Hecke polynomial `T_{v,1}`. -/
theorem heckeElemPoly_one (n : ℕ) (qHalf : R) :
    heckeElemPoly n qHalf 1 =
      MvPolynomial.C (qHalf ^ (n - 1)) * ∑ i : Fin n, MvPolynomial.X i := by
  rw [heckeElemPoly_def, one_mul, MvPolynomial.esymm_one]

/-- Vanishing of `heckeElemPoly n qHalf k` outside the coweight range `k > n`. -/
theorem heckeElemPoly_of_gt {n k : ℕ} (qHalf : R) (hk : n < k) : heckeElemPoly n qHalf k = 0 := by
  rw [heckeElemPoly_def, esymm_fin_of_gt hk, mul_zero]

/-- Vanishing of `sphericalHeckeElem n qHalf k` for `k > n`. -/
theorem sphericalHeckeElem_of_gt {n k : ℕ} (qHalf : R) (hk : n < k) :
    sphericalHeckeElem n qHalf k = 0 := Subtype.ext (heckeElemPoly_of_gt qHalf hk)

/-- Central Satake Hecke operator `T_{v,n} = S_v`: zero modulus shift `n * (n - n) = 0`. -/
@[simp] theorem heckeElemPoly_self (n : ℕ) (qHalf : R) :
    heckeElemPoly n qHalf n = ∏ i : Fin n, MvPolynomial.X i := by
  rw [heckeElemPoly_def, Nat.sub_self, mul_zero, pow_zero, map_one, one_mul, esymm_fin_self]

/-- At unit specialization `qHalf = 1`, `heckeElemPoly` reduces to `MvPolynomial.esymm`. -/
@[simp] theorem heckeElemPoly_one_qHalf (n k : ℕ) :
    heckeElemPoly n (1 : R) k = MvPolynomial.esymm (Fin n) R k := by simp [heckeElemPoly_def]

/-- Compatibility of `heckeElemPoly` with ring homomorphisms on coefficients. -/
theorem map_heckeElemPoly (f : R →+* S) (n : ℕ) (qHalf : R) (k : ℕ) :
    MvPolynomial.map f (heckeElemPoly n qHalf k) = heckeElemPoly n (f qHalf) k := by
  rw [heckeElemPoly_def, heckeElemPoly_def, map_mul, MvPolynomial.map_C,
    map_pow, MvPolynomial.map_esymm]

end SphericalPolynomials

/-! ### 2. Polynomial Satake Generation Isomorphism for Invertible Half-Modulus -/

section PolynomialSatake

variable {R : Type*} [CommRing R]

/-- Diagonal `R`-algebra automorphism scaling `X i` by `u ^ satakeShiftExp n (i + 1)`. -/
noncomputable def heckeScaleAlgEquiv (n : ℕ) (u : Rˣ) :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin n ↦
      MvPolynomial.C ((u : R) ^ satakeShiftExp n (i.1 + 1)) * MvPolynomial.X i)
    (MvPolynomial.aeval fun i : Fin n ↦
      MvPolynomial.C (((u⁻¹ : Rˣ) : R) ^ satakeShiftExp n (i.1 + 1)) * MvPolynomial.X i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, ← mul_assoc, ← MvPolynomial.C_mul,
        ← mul_pow, Units.inv_mul, one_pow, map_one, one_mul])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, ← mul_assoc, ← MvPolynomial.C_mul,
        ← mul_pow, Units.mul_inv, one_pow, map_one, one_mul])

/-- Definitional action of `heckeScaleAlgEquiv` on polynomial generators `X i`. -/
@[simp] theorem heckeScaleAlgEquiv_X (n : ℕ) (u : Rˣ) (i : Fin n) :
    heckeScaleAlgEquiv n u (MvPolynomial.X i) =
      MvPolynomial.C ((u : R) ^ satakeShiftExp n (i.1 + 1)) * MvPolynomial.X i := by
  simp [heckeScaleAlgEquiv]

/-- Action of `(heckeScaleAlgEquiv n u).symm` on polynomial generators `X i`. -/
@[simp] theorem heckeScaleAlgEquiv_symm_X (n : ℕ) (u : Rˣ) (i : Fin n) :
    (heckeScaleAlgEquiv n u).symm (MvPolynomial.X i) =
      MvPolynomial.C (((u⁻¹ : Rˣ) : R) ^ satakeShiftExp n (i.1 + 1)) * MvPolynomial.X i := by
  simp [heckeScaleAlgEquiv]

/-- Polynomial Satake isomorphism: for invertible half-modulus `u : Rˣ`, `symmetricSubalgebra` is
freely generated by `sphericalHeckeElem n u 1, ..., sphericalHeckeElem n u n`. -/
noncomputable def heckeGenAlgEquiv (n : ℕ) (u : Rˣ) :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial.symmetricSubalgebra (Fin n) R :=
  (heckeScaleAlgEquiv n u).trans (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n))

/-- Definitional formula for `heckeGenAlgEquiv`. -/
theorem heckeGenAlgEquiv_def (n : ℕ) (u : Rˣ) :
    heckeGenAlgEquiv n u =
      (heckeScaleAlgEquiv n u).trans
        (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)) := rfl

/-- `heckeGenAlgEquiv` sends `X i` to `sphericalHeckeElem n u (i + 1)`. -/
@[simp] theorem heckeGenAlgEquiv_X (n : ℕ) (u : Rˣ) (i : Fin n) :
    heckeGenAlgEquiv n u (MvPolynomial.X i) = sphericalHeckeElem n (u : R) (i.1 + 1) := by
  apply Subtype.ext
  rw [heckeGenAlgEquiv_def, AlgEquiv.trans_apply, heckeScaleAlgEquiv_X,
    MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
    coe_sphericalHeckeElem, heckeElemPoly_eq_satakeShiftExp]

/-- Inverse of `heckeGenAlgEquiv` sends `sphericalHeckeElem n u (i + 1)` back to `X i`. -/
@[simp] theorem heckeGenAlgEquiv_symm_sphericalHeckeElem (n : ℕ) (u : Rˣ) (i : Fin n) :
    (heckeGenAlgEquiv n u).symm (sphericalHeckeElem n (u : R) (i.1 + 1)) = MvPolynomial.X i := by
  apply (heckeGenAlgEquiv n u).injective
  rw [AlgEquiv.apply_symm_apply, heckeGenAlgEquiv_X]

/-- Every symmetric polynomial in `n` variables is an `R`-polynomial in the normalized spherical
Hecke operators `heckeElemPoly n u 1, ..., heckeElemPoly n u n`. -/
theorem exists_mvPolynomial_heckeElemPoly_eq (n : ℕ) (u : Rˣ)
    {P : MvPolynomial (Fin n) R} (hP : MvPolynomial.IsSymmetric P) :
    ∃ Q : MvPolynomial (Fin n) R,
      MvPolynomial.aeval (fun i : Fin n ↦ heckeElemPoly n (u : R) (i.1 + 1)) Q = P := by
  let Q : MvPolynomial (Fin n) R := (heckeGenAlgEquiv n u).symm ⟨P, hP⟩
  refine ⟨Q, ?_⟩
  have hhom :
      MvPolynomial.aeval (fun i : Fin n ↦ heckeElemPoly n (u : R) (i.1 + 1)) =
        (Subalgebra.val (MvPolynomial.symmetricSubalgebra (Fin n) R)).comp
          (heckeGenAlgEquiv n u).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom,
      heckeGenAlgEquiv_X, coe_sphericalHeckeElem]
  rw [AlgHom.congr_fun hhom Q]
  exact congr_arg Subtype.val ((heckeGenAlgEquiv n u).apply_symm_apply ⟨P, hP⟩)

end PolynomialSatake

/-! ### 3. Satake Eigencharacters, Normalized Hecke Eigenvalues, and Contragredient Duality -/

section SatakeCharacter

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- Satake eigencharacter evaluation homomorphism `χ_α : R[X_1, ..., X_n] →ₐ[R] R`. -/
noncomputable def satakeEvalHom (α : Fin n → R) : MvPolynomial (Fin n) R →ₐ[R] R :=
  MvPolynomial.aeval α

/-- Definitional formula for `satakeEvalHom`. -/
theorem satakeEvalHom_def (α : Fin n → R) : satakeEvalHom α = MvPolynomial.aeval α := rfl

/-- Evaluating `satakeEvalHom α` at `X i` returns `α i`. -/
@[simp] theorem satakeEvalHom_X (α : Fin n → R) (i : Fin n) :
    satakeEvalHom α (MvPolynomial.X i) = α i := MvPolynomial.aeval_X α i

/-- Evaluating `satakeEvalHom α` at a scalar constant `C r` returns `r`. -/
theorem satakeEvalHom_C (α : Fin n → R) (r : R) :
    satakeEvalHom α (MvPolynomial.C r) = r := MvPolynomial.aeval_C α r

/-- Weyl-equivariance of `satakeEvalHom` under `MvPolynomial.rename`. -/
theorem satakeEvalHom_rename (α : Fin n → R) (σ : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin n) R) :
    satakeEvalHom α (MvPolynomial.rename σ P) = satakeEvalHom (α ∘ σ) P := by
  rw [satakeEvalHom_def, satakeEvalHom_def, MvPolynomial.aeval_rename]

/-- Any symmetric polynomial evaluates identically along every Weyl-group permutation `α ∘ σ`. -/
theorem satakeEvalHom_comp_perm_of_isSymmetric {P : MvPolynomial (Fin n) R}
    (hP : MvPolynomial.IsSymmetric P) (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    satakeEvalHom (α ∘ σ) P = satakeEvalHom α P := by
  rw [← satakeEvalHom_rename, hP σ]

/-- Normalized `k`-th unramified spherical Hecke eigenvalue `λ_k(α)`. -/
noncomputable def heckeEigenval (qHalf : R) (α : Fin n → R) (k : ℕ) : R :=
  satakeEvalHom α (heckeElemPoly n qHalf k)

/-- Definitional formula for `heckeEigenval`. -/
theorem heckeEigenval_def (qHalf : R) (α : Fin n → R) (k : ℕ) :
    heckeEigenval qHalf α k = satakeEvalHom α (heckeElemPoly n qHalf k) := rfl

/-- Factorization of `heckeEigenval` into half-modulus power and elementary symmetric evaluation. -/
theorem heckeEigenval_eq_mul_esymmEval (qHalf : R) (α : Fin n → R) (k : ℕ) :
    heckeEigenval qHalf α k =
      qHalf ^ (k * (n - k)) * satakeEvalHom α (MvPolynomial.esymm (Fin n) R k) := by
  rw [heckeEigenval_def, heckeElemPoly_def, map_mul, satakeEvalHom_C]

/-- Explicit subset-product expansion of `heckeEigenval` over `k`-element subsets of `Fin n`. -/
theorem heckeEigenval_eq_sum_powersetCard (qHalf : R) (α : Fin n → R) (k : ℕ) :
    heckeEigenval qHalf α k =
      qHalf ^ (k * (n - k)) *
        ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ s, α i := by
  rw [heckeEigenval_eq_mul_esymmEval, satakeEvalHom_def,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]

/-- Weyl `S_n`-invariance of normalized spherical Hecke eigenvalues. -/
@[simp] theorem heckeEigenval_comp_perm (qHalf : R) (α : Fin n → R)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    heckeEigenval qHalf (α ∘ σ) k = heckeEigenval qHalf α k :=
  satakeEvalHom_comp_perm_of_isSymmetric (isSymmetric_heckeElemPoly n qHalf k) α σ

/-- At `k = 0`, the normalized spherical Hecke eigenvalue is `1`. -/
@[simp] theorem heckeEigenval_zero (qHalf : R) (α : Fin n → R) : heckeEigenval qHalf α 0 = 1 := by
  rw [heckeEigenval_def, heckeElemPoly_zero, map_one]

/-- At `k = 1`, `heckeEigenval qHalf α 1 = qHalf ^ (n - 1) * ∑ i, α i`. -/
theorem heckeEigenval_one (qHalf : R) (α : Fin n → R) :
    heckeEigenval qHalf α 1 = qHalf ^ (n - 1) * ∑ i : Fin n, α i := by
  rw [heckeEigenval_def, heckeElemPoly_one, map_mul, satakeEvalHom_C, map_sum]
  simp only [satakeEvalHom_X]

/-- At `k = n`, the central Hecke operator `S_v = T_{v,n}` has eigenvalue `∏ i, α i`. -/
theorem heckeEigenval_self (qHalf : R) (α : Fin n → R) :
    heckeEigenval qHalf α n = ∏ i : Fin n, α i := by
  rw [heckeEigenval_def, heckeElemPoly_self, map_prod]
  simp only [satakeEvalHom_X]

/-- For `k > n`, the `k`-th normalized spherical Hecke eigenvalue vanishes. -/
theorem heckeEigenval_of_gt {k : ℕ} (qHalf : R) (α : Fin n → R) (hk : n < k) :
    heckeEigenval qHalf α k = 0 := by
  rw [heckeEigenval_def, heckeElemPoly_of_gt qHalf hk, map_zero]

/-- At `qHalf = 1`, `heckeEigenval` coincides with elementary symmetric evaluation on `α`. -/
@[simp] theorem heckeEigenval_one_qHalf (α : Fin n → R) (k : ℕ) :
    heckeEigenval (1 : R) α k = satakeEvalHom α (MvPolynomial.esymm (Fin n) R k) := by
  rw [heckeEigenval_def, heckeElemPoly_one_qHalf]

/-- Unramified character-twist homogeneity: scaling `α` by `c` scales `heckeEigenval` by `c ^ k`. -/
theorem heckeEigenval_mul_const (qHalf c : R) (α : Fin n → R) (k : ℕ) :
    heckeEigenval qHalf (fun i ↦ c * α i) k = c ^ k * heckeEigenval qHalf α k := by
  simp only [heckeEigenval_eq_mul_esymmEval, satakeEvalHom_def,
    MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hmap :
      Finset.univ.val.map (fun i : Fin n ↦ c * α i) =
        (Finset.univ.val.map α).map (c • ·) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, ← Multiset.pow_smul_esymm, smul_eq_mul]
  ring

/-- Contragredient Satake duality (`T_{v,k}(π_v^∨) * S_v(π_v) = T_{v,n-k}(π_v)`) for `k ≤ n`. -/
theorem heckeEigenval_inv_mul_prod (qHalf : R) (α : Fin n → Rˣ) {k : ℕ} (hk : k ≤ n) :
    heckeEigenval qHalf (fun i : Fin n ↦ (((α i)⁻¹ : Rˣ) : R)) k *
        ∏ i : Fin n, (α i : R) =
      heckeEigenval qHalf (fun i : Fin n ↦ (α i : R)) (n - k) := by
  rw [heckeEigenval_eq_sum_powersetCard, heckeEigenval_eq_sum_powersetCard]
  have hexp : k * (n - k) = (n - k) * (n - (n - k)) := (satakeShiftExp_sub_self hk).symm
  rw [hexp, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_bij (fun s _ ↦ Finset.univ \ s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset hs.1, Finset.card_univ, Fintype.card_fin, hs.2]
  · intro s₁ _ s₂ _ hEq
    have hc₁ : Finset.univ \ (Finset.univ \ s₁) = s₁ := by
      ext x
      simp
    have hc₂ : Finset.univ \ (Finset.univ \ s₂) = s₂ := by
      ext x
      simp
    rw [← hc₁, hEq, hc₂]
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨Finset.univ \ t, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff_of_subset ht.1, Finset.card_univ, Fintype.card_fin, ht.2,
        Nat.sub_sub_self hk]
    · ext x
      simp
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    rw [← Finset.prod_sdiff hs.1]
    have hcomm :
        (∏ i ∈ s, (((α i)⁻¹ : Rˣ) : R)) *
            ((∏ x ∈ Finset.univ \ s, (α x : R)) * ∏ x ∈ s, (α x : R)) =
          ((∏ x ∈ s, (((α x)⁻¹ : Rˣ) : R)) * ∏ x ∈ s, (α x : R)) *
            ∏ x ∈ Finset.univ \ s, (α x : R) := by ring
    rw [hcomm, ← Finset.prod_mul_distrib]
    have hunit : (∏ x ∈ s, (((α x)⁻¹ : Rˣ) : R) * (α x : R)) = 1 :=
      Finset.prod_eq_one fun x _ ↦ Units.inv_mul (α x)
    rw [hunit, one_mul]

end SatakeCharacter

/-! ### 4. Weyl Orbit Equivalence and Complete Satake Eigencharacter Determination -/

section WeylOrbitAndCharPoly

/-- Two Satake parameter tuples `α, β : Fin n → R` lie in the same Weyl `S_n`-orbit. -/
def WeylEquivalent {n : ℕ} {R : Type*} (α β : Fin n → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ

/-- Definitional formula for `WeylEquivalent`. -/
theorem weylEquivalent_def {n : ℕ} {R : Type*} (α β : Fin n → R) :
    WeylEquivalent α β = (∃ σ : Equiv.Perm (Fin n), β = α ∘ σ) := rfl

/-- Logical characterization of `WeylEquivalent`. -/
@[simp] theorem weylEquivalent_iff {n : ℕ} {R : Type*} (α β : Fin n → R) :
    WeylEquivalent α β ↔ ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ := Iff.rfl

/-- Reflexivity producer for `WeylEquivalent`. -/
theorem weylEquivalent_refl {n : ℕ} {R : Type*} (α : Fin n → R) :
    WeylEquivalent α α := ⟨Equiv.refl (Fin n), rfl⟩

/-- Permutation-orbit producer for `WeylEquivalent`. -/
theorem weylEquivalent_comp_perm {n : ℕ} {R : Type*} (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    WeylEquivalent α (α ∘ σ) := ⟨σ, rfl⟩

/-- Symmetry of `WeylEquivalent`. -/
theorem WeylEquivalent.symm {n : ℕ} {R : Type*} {α β : Fin n → R} (h : WeylEquivalent α β) :
    WeylEquivalent β α := by
  rcases h with ⟨σ, rfl⟩
  refine ⟨σ.symm, ?_⟩
  ext i
  simp

/-- Transitivity of `WeylEquivalent`. -/
theorem WeylEquivalent.trans {n : ℕ} {R : Type*} {α β γ : Fin n → R}
    (h₁ : WeylEquivalent α β) (h₂ : WeylEquivalent β γ) : WeylEquivalent α γ := by
  rcases h₁ with ⟨σ₁, rfl⟩
  rcases h₂ with ⟨σ₂, rfl⟩
  exact ⟨σ₂.trans σ₁, rfl⟩

/-- Canonical `Setoid` of Weyl `S_n`-equivalence on Satake parameter tuples `Fin n → R`. -/
def weylOrbitSetoid (n : ℕ) (R : Type*) : Setoid (Fin n → R) where
  r := WeylEquivalent
  iseqv := ⟨weylEquivalent_refl, WeylEquivalent.symm, WeylEquivalent.trans⟩

/-- Definitional relation of `weylOrbitSetoid`. -/
@[simp] theorem weylOrbitSetoid_rel {n : ℕ} {R : Type*} (α β : Fin n → R) :
    (weylOrbitSetoid n R).r α β ↔ WeylEquivalent α β := Iff.rfl

/-- Weyl-equivalent Satake tuples induce identical evaluations on all symmetric polynomials. -/
theorem WeylEquivalent.satakeEvalHom_eq {n : ℕ} {R : Type*} [CommSemiring R]
    {α β : Fin n → R} (h : WeylEquivalent α β)
    {P : MvPolynomial (Fin n) R} (hP : MvPolynomial.IsSymmetric P) :
    satakeEvalHom α P = satakeEvalHom β P := by
  rcases h with ⟨σ, rfl⟩
  exact (satakeEvalHom_comp_perm_of_isSymmetric hP α σ).symm

/-- Weyl-equivalent Satake tuples have identical normalized Hecke eigenvalues in every degree. -/
theorem WeylEquivalent.heckeEigenval_eq {n : ℕ} {R : Type*} [CommSemiring R]
    {α β : Fin n → R} (h : WeylEquivalent α β) (qHalf : R) (k : ℕ) :
    heckeEigenval qHalf α k = heckeEigenval qHalf β k := by
  rcases h with ⟨σ, rfl⟩
  exact (heckeEigenval_comp_perm qHalf α σ k).symm

/-- Agreement of two Satake tuples on fundamental spherical Hecke eigenvalues `λ_1, ..., λ_n`. -/
def SameSphericalEigenvalues {n : ℕ} {R : Type*} [CommSemiring R]
    (qHalf : R) (α β : Fin n → R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → heckeEigenval qHalf α k = heckeEigenval qHalf β k

/-- Definitional formula for `SameSphericalEigenvalues`. -/
theorem sameSphericalEigenvalues_def {n : ℕ} {R : Type*} [CommSemiring R]
    (qHalf : R) (α β : Fin n → R) :
    SameSphericalEigenvalues qHalf α β =
      (∀ k : ℕ, 1 ≤ k → k ≤ n → heckeEigenval qHalf α k = heckeEigenval qHalf β k) := rfl

/-- Logical characterization of `SameSphericalEigenvalues`. -/
@[simp] theorem sameSphericalEigenvalues_iff {n : ℕ} {R : Type*} [CommSemiring R]
    (qHalf : R) (α β : Fin n → R) :
    SameSphericalEigenvalues qHalf α β ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → heckeEigenval qHalf α k = heckeEigenval qHalf β k := Iff.rfl

/-- Reflexivity producer for `SameSphericalEigenvalues`. -/
theorem sameSphericalEigenvalues_refl {n : ℕ} {R : Type*} [CommSemiring R]
    (qHalf : R) (α : Fin n → R) : SameSphericalEigenvalues qHalf α α := fun _ _ _ ↦ rfl

/-- Permutation-orbit producer for `SameSphericalEigenvalues`. -/
theorem sameSphericalEigenvalues_comp_perm {n : ℕ} {R : Type*} [CommSemiring R]
    (qHalf : R) (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    SameSphericalEigenvalues qHalf α (α ∘ σ) :=
  fun k _ _ ↦ (heckeEigenval_comp_perm qHalf α σ k).symm

/-- Every `WeylEquivalent` pair satisfies `SameSphericalEigenvalues`. -/
theorem WeylEquivalent.sameSphericalEigenvalues {n : ℕ} {R : Type*} [CommSemiring R]
    {α β : Fin n → R} (h : WeylEquivalent α β) (qHalf : R) :
    SameSphericalEigenvalues qHalf α β := fun k _ _ ↦ h.heckeEigenval_eq qHalf k

/-- Over a commutative ring with invertible half-modulus `u : Rˣ`, two Satake tuples have the same
`n` fundamental normalized Hecke eigenvalues iff their Satake characters agree on all symmetric
polynomials. -/
theorem sameSphericalEigenvalues_iff_satakeEvalHom_eq {n : ℕ} {R : Type*} [CommRing R]
    (u : Rˣ) (α β : Fin n → R) :
    SameSphericalEigenvalues (u : R) α β ↔
      ∀ P : MvPolynomial (Fin n) R,
        MvPolynomial.IsSymmetric P → satakeEvalHom α P = satakeEvalHom β P := by
  constructor
  · intro hEig P hP
    have hcomp :
        ∀ (γ : Fin n → R) (Q : MvPolynomial (Fin n) R),
          satakeEvalHom γ
              (MvPolynomial.aeval (fun i : Fin n ↦ heckeElemPoly n (u : R) (i.1 + 1)) Q) =
            MvPolynomial.aeval (fun i : Fin n ↦ heckeEigenval (u : R) γ (i.1 + 1)) Q := by
      intro γ Q
      have hhom :
          (satakeEvalHom γ).comp
              (MvPolynomial.aeval (fun i : Fin n ↦ heckeElemPoly n (u : R) (i.1 + 1))) =
            MvPolynomial.aeval (fun i : Fin n ↦ heckeEigenval (u : R) γ (i.1 + 1)) := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, heckeEigenval_def]
      exact AlgHom.congr_fun hhom Q
    obtain ⟨Q, rfl⟩ := exists_mvPolynomial_heckeElemPoly_eq n u hP
    have hfun :
        (fun i : Fin n ↦ heckeEigenval (u : R) α (i.1 + 1)) =
          (fun i : Fin n ↦ heckeEigenval (u : R) β (i.1 + 1)) := by
      ext i
      exact hEig (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le i.1)) i.2
    rw [hcomp α Q, hcomp β Q, hfun]
  · intro hAll k _ _
    exact hAll (heckeElemPoly n (u : R) k) (isSymmetric_heckeElemPoly n (u : R) k)

/-- Monic Satake characteristic polynomial `∏ i : Fin n, (X - C (α i))`. -/
noncomputable def satakeCharPoly {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) : Polynomial R :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))

/-- Definitional formula for `satakeCharPoly`. -/
theorem satakeCharPoly_def {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    satakeCharPoly α = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) := rfl

/-- Every Satake parameter `α i` is a root of `satakeCharPoly α`. -/
@[simp] theorem aeval_satakeCharPoly_self {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → R) (i : Fin n) : Polynomial.aeval (α i) (satakeCharPoly α) = 0 := by
  rw [satakeCharPoly_def, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- Permuting Satake parameters leaves `satakeCharPoly` invariant. -/
@[simp] theorem satakeCharPoly_comp_perm {n : ℕ} {R : Type*} [CommRing R]
    (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    satakeCharPoly (α ∘ σ) = satakeCharPoly α :=
  Equiv.prod_comp σ (fun i ↦ Polynomial.X - Polynomial.C (α i))

/-- Vieta expansion of `satakeCharPoly α` via the elementary symmetric evaluations of `α`. -/
theorem satakeCharPoly_eq_sum_esymm {n : ℕ} {R : Type*} [CommRing R] (α : Fin n → R) :
    satakeCharPoly α =
      ∑ j ∈ Finset.range (n + 1),
        (-1) ^ j *
          (Polynomial.C (satakeEvalHom α (MvPolynomial.esymm (Fin n) R j)) *
            Polynomial.X ^ (n - j)) := by
  let s : Multiset R := (Finset.univ : Finset (Fin n)).val.map α
  have hcard : s.card = n := by simp [s]
  have hprod : satakeCharPoly α = (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [satakeCharPoly_def, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm, hcard]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [satakeEvalHom_def, MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- Equality of normalized spherical Hecke eigenvalues implies equality of `satakeCharPoly`. -/
theorem SameSphericalEigenvalues.satakeCharPoly_eq {n : ℕ} {R : Type*} [CommRing R]
    {u : Rˣ} {α β : Fin n → R} (h : SameSphericalEigenvalues (u : R) α β) :
    satakeCharPoly α = satakeCharPoly β := by
  have hSym := (sameSphericalEigenvalues_iff_satakeEvalHom_eq u α β).mp h
  rw [satakeCharPoly_eq_sum_esymm, satakeCharPoly_eq_sum_esymm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hSym (MvPolynomial.esymm (Fin n) R j) (MvPolynomial.esymm_isSymmetric (Fin n) R j)]

/-- Lifting a permutation of `Fin n` to a permutation of `Fin (n + 1)` fixing `0`. -/
private def permLiftSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv x := by
    refine Fin.cases rfl (fun i ↦ ?_) x
    simp
  right_inv x := by
    refine Fin.cases rfl (fun i ↦ ?_) x
    simp

/-- Two tuples `α, β : Fin n → R` induce the same multiset on `Finset.univ` iff `WeylEquivalent`. -/
theorem multiset_map_univ_eq_iff_weylEquivalent {n : ℕ} {R : Type*} (α β : Fin n → R) :
    (Finset.univ : Finset (Fin n)).val.map α = (Finset.univ : Finset (Fin n)).val.map β ↔
      WeylEquivalent α β := by
  constructor
  · induction n with
    | zero =>
      intro _
      exact ⟨Equiv.refl (Fin 0), funext fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      intro hmap
      have h0mem : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))).val :=
        Finset.mem_def.mp (Finset.mem_univ (0 : Fin (n + 1)))
      have hmem : β 0 ∈ (Finset.univ : Finset (Fin (n + 1))).val.map α := by
        rw [hmap]
        exact Multiset.mem_map_of_mem β h0mem
      rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
      let α' : Fin (n + 1) → R := α ∘ τ
      have hα'0 : α' 0 = β 0 := by simp [α', τ, hj]
      have hmap' :
          (Finset.univ : Finset (Fin (n + 1))).val.map α' =
            (Finset.univ : Finset (Fin (n + 1))).val.map β := by
        rw [← hmap]
        dsimp only [α']
        rw [← Multiset.map_map α τ, Multiset.map_univ_val_equiv]
      have hcons :
          ∀ f : Fin (n + 1) → R,
            (Finset.univ : Finset (Fin (n + 1))).val.map f =
              f 0 ::ₘ (Finset.univ : Finset (Fin n)).val.map (f ∘ Fin.succ) := by
        intro f
        rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
        rfl
      rw [hcons α', hcons β, hα'0, Multiset.cons_inj_right] at hmap'
      rcases ih (α' ∘ Fin.succ) (β ∘ Fin.succ) hmap' with ⟨σ₀, hσ₀⟩
      refine ⟨(permLiftSucc σ₀).trans τ, ?_⟩
      ext x
      refine Fin.cases (by simp [permLiftSucc, τ, hj]) (fun i ↦ ?_) x
      simpa [permLiftSucc, α'] using congr_fun hσ₀ i
  · rintro ⟨σ, rfl⟩
    rw [← Multiset.map_map α σ, Multiset.map_univ_val_equiv]

/-- Over an integral domain `R` with invertible half-modulus `u : Rˣ`, `SameSphericalEigenvalues`
holds if and only if `α` and `β` are `WeylEquivalent`. -/
theorem sameSphericalEigenvalues_iff_weylEquivalent {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] (u : Rˣ) (α β : Fin n → R) :
    SameSphericalEigenvalues (u : R) α β ↔ WeylEquivalent α β := by
  constructor
  · intro hEig
    have hroots :
        ∀ γ : Fin n → R,
          (satakeCharPoly γ).roots = (Finset.univ : Finset (Fin n)).val.map γ := by
      intro γ
      have hprod :
          satakeCharPoly γ =
            (((Finset.univ : Finset (Fin n)).val.map γ).map
              fun a ↦ Polynomial.X - Polynomial.C a).prod := by
        rw [satakeCharPoly_def, Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
    refine (multiset_map_univ_eq_iff_weylEquivalent α β).mp ?_
    rw [← hroots α, ← hroots β, hEig.satakeCharPoly_eq]
  · exact fun hWeyl ↦ hWeyl.sameSphericalEigenvalues (u : R)

end WeylOrbitAndCharPoly

/-! ### 5. Gaussian $q$-Binomial Double-Coset Degrees and Trivial Satake Specialization -/

section GaussianQBinom

/-- Concrete Gaussian `q`-binomial coefficient `binom(n, k)_q`, giving the cardinality of
`Gr(k, n)(𝔽_q)` and the single-coset degree of `T_{v,k}`. -/
def qBinom (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qBinom q n k + q ^ (k + 1) * qBinom q n (k + 1)

/-- Definitional base value `qBinom q 0 0 = 1`. -/
theorem qBinom_zero_zero (q : ℕ) : qBinom q 0 0 = 1 := rfl

/-- Definitional vanishing `qBinom q 0 (k + 1) = 0`. -/
@[simp] theorem qBinom_zero_succ (q k : ℕ) : qBinom q 0 (k + 1) = 0 := rfl

/-- Definitional base value `qBinom q (n + 1) 0 = 1`. -/
theorem qBinom_succ_zero (q n : ℕ) : qBinom q (n + 1) 0 = 1 := rfl

/-- For every `q` and `n`, the `0`-th Gaussian `q`-binomial coefficient is `1`. -/
@[simp] theorem qBinom_zero_right (q n : ℕ) : qBinom q n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ _ => rfl

/-- Primary Pascal recurrence for `qBinom`. -/
@[simp] theorem qBinom_succ_succ (q n k : ℕ) :
    qBinom q (n + 1) (k + 1) = qBinom q n k + q ^ (k + 1) * qBinom q n (k + 1) := rfl

/-- Specialization at `q = 1`: `qBinom 1 n k = Nat.choose n k`. -/
@[simp] theorem qBinom_one_left (n k : ℕ) : qBinom 1 n k = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ _ => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [qBinom_succ_succ, one_pow, one_mul, ih k, ih (k + 1), Nat.choose_succ_succ]

/-- Vanishing of `qBinom q n k` for `n < k`. -/
theorem qBinom_eq_zero_of_lt {q n k : ℕ} (h : n < k) : qBinom q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero 0)
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero (n + 1))
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [qBinom_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, add_zero]

/-- Diagonal normalization `qBinom q n n = 1`. -/
@[simp] theorem qBinom_self (q n : ℕ) : qBinom q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qBinom_succ_succ, ih, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]

/-- Open Schubert big-cell lower bound `q ^ (k * (n - k)) ≤ qBinom q n k` for `k ≤ n`. -/
theorem pow_satakeShiftExp_le_qBinom (q : ℕ) {n k : ℕ} (hk : k ≤ n) :
    q ^ (k * (n - k)) ≤ qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hlt
      · simp
      · have hrec : q ^ (k + 1) * qBinom q n (k + 1) ≤ qBinom q (n + 1) (k + 1) :=
          Nat.le_add_left _ _
        have hmul :
            q ^ (k + 1) * q ^ ((k + 1) * (n - (k + 1))) ≤
              q ^ (k + 1) * qBinom q n (k + 1) :=
          Nat.mul_le_mul_left (q ^ (k + 1)) (ih hlt)
        have hexp : (k + 1) + (k + 1) * (n - (k + 1)) = (k + 1) * (n + 1 - (k + 1)) := by
          have hsub : 1 + (n - (k + 1)) = n - k := by omega
          rw [Nat.succ_sub_succ_eq_sub, ← hsub, mul_add, mul_one]
        rw [← hexp, pow_add]
        exact le_trans hmul hrec

/-- Strict positivity `0 < qBinom q n k` for `0 < q` and `k ≤ n`. -/
theorem qBinom_pos {q n k : ℕ} (hq : 0 < q) (hk : k ≤ n) : 0 < qBinom q n k :=
  lt_of_lt_of_le (Nat.pow_pos hq) (pow_satakeShiftExp_le_qBinom q hk)

/-- Geometric series formula `qBinom q n 1 = 1 + q + ... + q^(n-1)` (`#ℙ^{n-1}(𝔽_q)`). -/
theorem qBinom_one_right (q n : ℕ) : qBinom q n 1 = ∑ i ∈ Finset.range n, q ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qBinom_succ_succ, qBinom_zero_right, pow_one, ih, Finset.sum_range_succ', pow_zero,
      Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' q i).symm

/-- Projective-space degree formula `(q - 1) * qBinom q n 1 = q ^ n - 1` for `q ≥ 1`. -/
theorem mul_qBinom_one_right {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (q - 1) * qBinom q n 1 = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qBinom_succ_succ, qBinom_zero_right, pow_one, mul_add, mul_one, ← mul_assoc,
      mul_comm (q - 1) q, mul_assoc, ih, Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
    have hqpow : q ≤ q ^ (n + 1) := by
      rw [pow_succ']
      exact le_mul_of_one_le_right (Nat.zero_le q) (Nat.one_le_pow n q hq)
    omega

/-- Dual Pascal recurrence `qBinom q (n + 1) (k + 1) = q ^ (n - k) * qBinom q n k +
qBinom q n (k + 1)` for `k ≤ n`. -/
theorem qBinom_succ_succ_dual (q : ℕ) {n k : ℕ} (hk : k ≤ n) :
    qBinom q (n + 1) (k + 1) = q ^ (n - k) * qBinom q n k + qBinom q n (k + 1) := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Nat.sub_self, pow_zero, one_mul, qBinom_self, qBinom_self,
        qBinom_eq_zero_of_lt (Nat.lt_succ_self (n + 1)), add_zero]
    · cases k with
      | zero =>
        rw [Nat.sub_zero, qBinom_zero_right, mul_one, qBinom_succ_succ, qBinom_zero_right,
          pow_one, qBinom_one_right, Finset.mul_sum]
        have hsum :
            1 + ∑ i ∈ Finset.range (n + 1), q * q ^ i =
              ∑ i ∈ Finset.range (n + 2), q ^ i := by
          rw [Finset.sum_range_succ' (fun i ↦ q ^ i) (n + 1), pow_zero, add_comm]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' q i).symm
        rw [hsum, Finset.sum_range_succ, add_comm]
      | succ m =>
        have hm1 : m + 1 ≤ n := Nat.lt_succ_iff.mp hlt
        have hm : m ≤ n := Nat.le_of_succ_le hm1
        rw [qBinom_succ_succ q (n + 1) (m + 1), ih hm1]
        have hexp1 :
            q ^ (m + 2) * (q ^ (n - (m + 1)) * qBinom q n (m + 1)) =
              q ^ (n + 1) * qBinom q n (m + 1) := by
          rw [← mul_assoc, ← pow_add]
          have hsum1 : m + 2 + (n - (m + 1)) = n + 1 := by omega
          rw [hsum1]
        rw [mul_add, hexp1, Nat.succ_sub_succ_eq_sub, qBinom_succ_succ q n m, mul_add]
        have hexp2 :
            q ^ (n - m) * (q ^ (m + 1) * qBinom q n (m + 1)) =
              q ^ (n + 1) * qBinom q n (m + 1) := by
          rw [← mul_assoc, ← pow_add]
          have hsum2 : n - m + (m + 1) = n + 1 := by omega
          rw [hsum2]
        rw [hexp2]
        have hihm := ih hm
        rw [qBinom_succ_succ q n m] at hihm
        have hihm1 := ih hm1
        rw [qBinom_succ_succ q n (m + 1)] at hihm1
        linarith

/-- Grassmannian duality `qBinom q n k = qBinom q n (n - k)` for `k ≤ n`. -/
theorem qBinom_symm (q : ℕ) {n k : ℕ} (hk : k ≤ n) :
    qBinom q n k = qBinom q n (n - k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    rfl
  | succ n ih =>
    cases k with
    | zero => rw [Nat.sub_zero, qBinom_zero_right, qBinom_self]
    | succ m =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hlt
      · rw [Nat.sub_self, qBinom_self, qBinom_zero_right]
      · rw [qBinom_succ_succ, ih (Nat.le_of_succ_le hlt), ih hlt]
        have hsub : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
        have hsub2 : n - m = (n - (m + 1)) + 1 := by omega
        have hsub3 : n - (n - (m + 1)) = m + 1 := by omega
        rw [hsub, hsub2, qBinom_succ_succ_dual q (Nat.sub_le n (m + 1)), hsub3, add_comm]

/-- Flag incidence / `q`-absorption identity
`[n + 1]_q * binom(n, k)_q = [k + 1]_q * binom(n + 1, k + 1)_q`. -/
theorem qBinom_one_mul_eq (q n k : ℕ) :
    qBinom q (n + 1) 1 * qBinom q n k =
      qBinom q (k + 1) 1 * qBinom q (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ _ => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk_step : qBinom q (k + 2) 1 = 1 + q * qBinom q (k + 1) 1 := by
        rw [qBinom_succ_succ, qBinom_zero_right, pow_one]
      have hn_step : qBinom q (n + 2) 1 = 1 + q * qBinom q (n + 1) 1 := by
        rw [qBinom_succ_succ, qBinom_zero_right, pow_one]
      rw [qBinom_succ_succ q (n + 1) (k + 1), mul_add, hk_step, add_mul, one_mul]
      have h1 :
          q * qBinom q (k + 1) 1 * qBinom q (n + 1) (k + 1) =
            q * (qBinom q (n + 1) 1 * qBinom q n k) := by rw [mul_assoc, ih k]
      have h2 :
          (1 + q * qBinom q (k + 1) 1) * (q ^ (k + 2) * qBinom q (n + 1) (k + 2)) =
            q ^ (k + 2) * (qBinom q (n + 1) 1 * qBinom q n (k + 1)) := by
        rw [← hk_step, ← mul_assoc, mul_comm (qBinom q (k + 2) 1) (q ^ (k + 2)),
          mul_assoc, ih (k + 1)]
      rw [h1, h2, hn_step, qBinom_succ_succ q n k]
      ring

end GaussianQBinom

section TrivialRepresentationDegree

/-- Recurrence for `Multiset.esymm` upon prepending an element `a ::ₘ s`. -/
private theorem multiset_esymm_cons {R : Type*} [CommSemiring R]
    (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_apply, Multiset.prod_cons, Multiset.sum_map_mul_left]

/-- Geometric Satake tuple `(1, q, q^2, ..., q^(n-1))` in `Fin n → R`. -/
def geomSatakeTuple {R : Type*} [CommSemiring R] (n : ℕ) (q : R) : Fin n → R :=
  fun i ↦ q ^ (i : ℕ)

/-- Definitional evaluation of `geomSatakeTuple`. -/
@[simp] theorem geomSatakeTuple_apply {R : Type*} [CommSemiring R]
    (n : ℕ) (q : R) (i : Fin n) : geomSatakeTuple n q i = q ^ (i : ℕ) := rfl

/-- Cauchy's `q`-binomial elementary symmetric identity on `(1, q, ..., q^(n-1))`. -/
theorem satakeEvalHom_esymm_geomSatakeTuple {R : Type*} [CommSemiring R] (n q k : ℕ) :
    satakeEvalHom (geomSatakeTuple n (q : R)) (MvPolynomial.esymm (Fin n) R k) =
      (q : R) ^ Nat.choose k 2 * (qBinom q n k : R) := by
  rw [satakeEvalHom_def, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, qBinom_zero_succ,
        Nat.cast_zero, mul_zero]
      exact Multiset.esymm_of_card_lt (by simp)
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hcons :
          (Finset.univ : Finset (Fin (n + 1))).val.map (geomSatakeTuple (n + 1) (q : R)) =
            (1 : R) ::ₘ
              ((Finset.univ : Finset (Fin n)).val.map (geomSatakeTuple n (q : R))).map
                ((q : R) • ·) := by
        rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val,
          Multiset.map_map, Multiset.map_map]
        congr 1
        · simp [geomSatakeTuple]
        · refine Multiset.map_congr rfl fun i _ ↦ ?_
          simp [geomSatakeTuple, pow_succ', smul_eq_mul]
      rw [hcons, multiset_esymm_cons, one_mul, ← Multiset.pow_smul_esymm,
        ← Multiset.pow_smul_esymm, smul_eq_mul, smul_eq_mul, ih (k + 1), ih k,
        qBinom_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.choose_succ_succ' k 1,
        Nat.choose_one_right, pow_add]
      ring

/-- Unramified Satake parameter tuple `α_triv(u)_i = u^{-(n-1)} * u^{2i}` of `1_{GL_n(F_v)}`. -/
def trivialSatakeParams {R : Type*} [CommSemiring R] (n : ℕ) (u : Rˣ) : Fin n → R :=
  fun i ↦ (((u⁻¹ : Rˣ) : R) ^ (n - 1)) * ((u : R) ^ 2) ^ (i : ℕ)

/-- Definitional evaluation of `trivialSatakeParams`. -/
@[simp] theorem trivialSatakeParams_apply {R : Type*} [CommSemiring R]
    (n : ℕ) (u : Rˣ) (i : Fin n) :
    trivialSatakeParams n u i = (((u⁻¹ : Rˣ) : R) ^ (n - 1)) * ((u : R) ^ 2) ^ (i : ℕ) := rfl

/-- Unramified Satake--Hecke Degree Theorem: evaluating `heckeElemPoly n u k` at
`trivialSatakeParams n u` with `u ^ 2 = q` recovers `qBinom q n k`. -/
theorem heckeEigenval_trivialSatakeParams {R : Type*} [CommSemiring R]
    (n : ℕ) (u : Rˣ) (q : ℕ) (hq : (u : R) ^ 2 = (q : R)) (k : ℕ) :
    heckeEigenval (u : R) (trivialSatakeParams n u) k = (qBinom q n k : R) := by
  have hfun :
      trivialSatakeParams n u =
        fun i : Fin n ↦ (((u⁻¹ : Rˣ) : R) ^ (n - 1)) * geomSatakeTuple n (q : R) i := by
    ext i
    rw [trivialSatakeParams_apply, geomSatakeTuple_apply, hq]
  rw [hfun, heckeEigenval_mul_const]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases lt_or_ge n k with hgt | hle
    · rw [heckeEigenval_of_gt (u : R) _ hgt, qBinom_eq_zero_of_lt hgt, mul_zero, Nat.cast_zero]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [heckeEigenval_eq_mul_esymmEval, satakeEvalHom_esymm_geomSatakeTuple, ← hq,
        ← pow_mul (u : R) 2 (Nat.choose k 2), ← pow_mul (((u⁻¹ : Rˣ) : R)) (n - 1) k]
      have hmul :
          (((u⁻¹ : Rˣ) : R) ^ ((n - 1) * k)) *
              ((u : R) ^ (k * (n - k)) * ((u : R) ^ (2 * Nat.choose k 2) * (qBinom q n k : R))) =
            (((u⁻¹ : Rˣ) : R) ^ (k * (n - 1)) *
              (u : R) ^ (satakeShiftExp n k + 2 * Nat.choose k 2)) * (qBinom q n k : R) := by
        rw [mul_comm (n - 1) k, pow_add, satakeShiftExp_def]
        ring
      rw [hmul, satakeShiftExp_add_two_mul_choose_two hk1 hle, ← mul_pow, Units.inv_mul,
        one_pow, one_mul]

end TrivialRepresentationDegree

/-! ### 6. Concrete $\mathrm{GL}_2$ and $\mathrm{GL}_3$ Witnesses and Iwahori--Borel Sharpness -/

section ConcreteWitnessesAndSharpness

/-- Concrete `GL_2` degree-`0` double-coset degree `qBinom p 2 0 = 1`. -/
theorem qBinom_gl2_zero (p : ℕ) : qBinom p 2 0 = 1 := rfl

/-- Concrete `GL_2` Hecke operator `T_p = T_{p,1}` double-coset degree `qBinom p 2 1 = p + 1`. -/
theorem qBinom_gl2_one (p : ℕ) : qBinom p 2 1 = p + 1 := by simp [qBinom, add_comm]

/-- Concrete `GL_2` diamond operator `S_p = T_{p,2}` double-coset degree `qBinom p 2 2 = 1`. -/
theorem qBinom_gl2_two (p : ℕ) : qBinom p 2 2 = 1 := qBinom_self p 2

/-- Concrete `GL_2` first normalized Hecke eigenvalue `λ_1 = qHalf * (α₁ + α₂)`. -/
theorem heckeEigenval_gl2_one {R : Type*} [CommSemiring R] (qHalf α₁ α₂ : R) :
    heckeEigenval qHalf ![α₁, α₂] 1 = qHalf * (α₁ + α₂) := by
  rw [heckeEigenval_one, Fin.sum_univ_two]
  simp

/-- Concrete `GL_2` central Hecke eigenvalue `λ_2 = α₁ * α₂`. -/
theorem heckeEigenval_gl2_two {R : Type*} [CommSemiring R] (qHalf α₁ α₂ : R) :
    heckeEigenval qHalf ![α₁, α₂] 2 = α₁ * α₂ := by
  rw [heckeEigenval_self, Fin.prod_univ_two]
  simp

/-- Eichler--Shimura `GL_2` Frobenius polynomial identity `X^2 - λ_1 X + qHalf^2 λ_2`. -/
theorem gl2_frobCharPoly_eq_eichlerShimura {R : Type*} [CommRing R] (qHalf α₁ α₂ : R) :
    (Polynomial.X - Polynomial.C (qHalf * α₁)) * (Polynomial.X - Polynomial.C (qHalf * α₂)) =
      Polynomial.X ^ 2 - Polynomial.C (heckeEigenval qHalf ![α₁, α₂] 1) * Polynomial.X +
        Polynomial.C (qHalf ^ 2 * heckeEigenval qHalf ![α₁, α₂] 2) := by
  rw [heckeEigenval_gl2_one, heckeEigenval_gl2_two]
  simp only [map_mul, map_add, map_pow]
  ring

/-- Concrete `Fin 2` swap producer for `WeylEquivalent`. -/
theorem weylEquivalent_swap_fin2 {R : Type*} (a b : R) : WeylEquivalent ![a, b] ![b, a] := by
  refine ⟨Equiv.swap 0 1, ?_⟩
  ext i
  fin_cases i
  · rfl
  · rfl

/-- Concrete `Fin 2` swap producer for `SameSphericalEigenvalues`. -/
theorem sameSphericalEigenvalues_fin2_swap {R : Type*} [CommSemiring R] (qHalf a b : R) :
    SameSphericalEigenvalues qHalf ![a, b] ![b, a] :=
  (weylEquivalent_swap_fin2 a b).sameSphericalEigenvalues qHalf

/-- Closed integer ground producer 1 for `WeylEquivalent`: `![1, 2]` and `![2, 1]` over `ℤ`. -/
theorem weylEquivalent_int_one_two : WeylEquivalent (![1, 2] : Fin 2 → ℤ) ![2, 1] :=
  weylEquivalent_swap_fin2 1 2

/-- Closed rational ground producer 2 for `WeylEquivalent`: cyclic `3`-tuple shift over `ℚ`. -/
theorem weylEquivalent_rat_cycle_three :
    WeylEquivalent (![1, 2, 3] : Fin 3 → ℚ) ![2, 3, 1] := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_⟩
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl

/-- Closed integer ground producer 1 for `SameSphericalEigenvalues` at `qHalf = 2`. -/
theorem sameSphericalEigenvalues_int_one_two :
    SameSphericalEigenvalues (2 : ℤ) ![1, 2] ![2, 1] :=
  weylEquivalent_int_one_two.sameSphericalEigenvalues 2

/-- Closed rational ground producer 2 for `SameSphericalEigenvalues` at `qHalf = 3`. -/
theorem sameSphericalEigenvalues_rat_cycle_three :
    SameSphericalEigenvalues (3 : ℚ) ![1, 2, 3] ![2, 3, 1] :=
  weylEquivalent_rat_cycle_three.sameSphericalEigenvalues 3

/-- Concrete `GL_3` degree of `T_{v,1}`: `#ℙ^2(𝔽_q) = 1 + q + q^2`. -/
theorem qBinom_gl3_one (q : ℕ) : qBinom q 3 1 = 1 + q + q ^ 2 := by
  simp [qBinom]
  ring

/-- Concrete `GL_3` degree of `T_{v,2}`: `#Gr(2, 3)(𝔽_q) = 1 + q + q^2`. -/
theorem qBinom_gl3_two (q : ℕ) : qBinom q 3 2 = 1 + q + q ^ 2 := by
  rw [qBinom_symm q (by decide : 2 ≤ 3)]
  exact qBinom_gl3_one q

/-- Explicit `GL_3` Grassmannian duality witness `deg(T_{v,1}) = deg(T_{v,2})`. -/
theorem qBinom_gl3_one_eq_two (q : ℕ) : qBinom q 3 1 = qBinom q 3 2 := by
  rw [qBinom_gl3_one, qBinom_gl3_two]

/-- Concrete `GL_3` first normalized Hecke eigenvalue `λ_1 = qHalf^2 * (α₁ + α₂ + α₃)`. -/
theorem heckeEigenval_gl3_one {R : Type*} [CommSemiring R] (qHalf α₁ α₂ α₃ : R) :
    heckeEigenval qHalf ![α₁, α₂, α₃] 1 = qHalf ^ 2 * (α₁ + α₂ + α₃) := by
  rw [heckeEigenval_one, Fin.sum_univ_three]
  simp

/-- Concrete `GL_3` second normalized Hecke eigenvalue
`λ_2 = qHalf^2 * (α₁ * α₂ + α₁ * α₃ + α₂ * α₃)`. -/
theorem heckeEigenval_gl3_two {R : Type*} [CommSemiring R] (qHalf α₁ α₂ α₃ : R) :
    heckeEigenval qHalf ![α₁, α₂, α₃] 2 =
      qHalf ^ 2 * (α₁ * α₂ + α₁ * α₃ + α₂ * α₃) := by
  rw [heckeEigenval_eq_sum_powersetCard]
  have hps :
      Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  rw [hps, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Concrete `GL_3` central Hecke eigenvalue `λ_3 = α₁ * α₂ * α₃`. -/
theorem heckeEigenval_gl3_three {R : Type*} [CommSemiring R] (qHalf α₁ α₂ α₃ : R) :
    heckeEigenval qHalf ![α₁, α₂, α₃] 3 = α₁ * α₂ * α₃ := by
  rw [heckeEigenval_self, Fin.prod_univ_three]
  simp

/-- Sharpness of Weyl `S_n`-invariance: `X 0 : MvPolynomial (Fin 2) ℤ` is not symmetric. -/
theorem not_isSymmetric_X_zero_fin2 :
    ¬ MvPolynomial.IsSymmetric (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) := by
  intro hsymm
  have hswap := hsymm (Equiv.swap 0 1)
  rw [MvPolynomial.rename_X, Equiv.swap_apply_left] at hswap
  have heval := congr_arg (satakeEvalHom (![1, 2] : Fin 2 → ℤ)) hswap
  simp only [satakeEvalHom_X, Matrix.cons_val_zero, Matrix.cons_val_one] at heval
  omega

/-- Equivalently, `X 0 : MvPolynomial (Fin 2) ℤ` is outside `symmetricSubalgebra (Fin 2) ℤ`. -/
theorem not_mem_symmetricSubalgebra_X_zero_fin2 :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∉
      MvPolynomial.symmetricSubalgebra (Fin 2) ℤ := not_isSymmetric_X_zero_fin2

/-- Evaluation of the Iwahori--Borel monomial `X 0` at `![1, 2]` equals `1`. -/
theorem satakeEvalHom_X_zero_fin2_one_two :
    satakeEvalHom (![1, 2] : Fin 2 → ℤ) (MvPolynomial.X 0) = 1 := by simp

/-- Evaluation of the Iwahori--Borel monomial `X 0` after swapping `![1, 2]` equals `2`. -/
theorem satakeEvalHom_X_zero_fin2_two_one :
    satakeEvalHom ((![1, 2] : Fin 2 → ℤ) ∘ Equiv.swap 0 1) (MvPolynomial.X 0) = 2 := by simp

/-- Swapping `(1, 2) ↦ (2, 1)` changes the eigenvalue of `X 0` (`1 ≠ 2`). -/
theorem satakeEvalHom_X_zero_swap_ne :
    satakeEvalHom (![1, 2] : Fin 2 → ℤ) (MvPolynomial.X 0) ≠
      satakeEvalHom ((![1, 2] : Fin 2 → ℤ) ∘ Equiv.swap 0 1) (MvPolynomial.X 0) := by
  rw [satakeEvalHom_X_zero_fin2_one_two, satakeEvalHom_X_zero_fin2_two_one]
  decide

/-- Non-symmetric polynomials fail to descend to `WeylEquivalent` Satake orbits. -/
theorem exists_weylEquivalent_satakeEvalHom_ne :
    ∃ (P : MvPolynomial (Fin 2) ℤ) (α β : Fin 2 → ℤ),
      WeylEquivalent α β ∧ satakeEvalHom α P ≠ satakeEvalHom β P :=
  ⟨MvPolynomial.X 0, ![1, 2], (![1, 2] : Fin 2 → ℤ) ∘ Equiv.swap 0 1,
    weylEquivalent_comp_perm (![1, 2] : Fin 2 → ℤ) (Equiv.swap 0 1),
    satakeEvalHom_X_zero_swap_ne⟩

end ConcreteWitnessesAndSharpness

end ShimuraVarieties.UnramifiedHecke
