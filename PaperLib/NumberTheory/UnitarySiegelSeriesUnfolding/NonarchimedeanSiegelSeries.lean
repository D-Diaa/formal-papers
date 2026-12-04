module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.BinarySiegelPoly
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.BruhatFourierUnfold
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.PadicUnramifiedInstances
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.ShimuraAnalyticFactor
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.SplitBinarySiegel
public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.UnimodularBlockReduction

import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Non-Archimedean Unitary Siegel Series: Unified Entry Module and $p$-Adic Witnesses

This is the primary entry module for the non-archimedean Fourier theory of Siegel Eisenstein series
on $\mathrm{U}(n, n)$ / $\mathrm{GU}(n, n)$ over an unramified quadratic étale algebra $E/F$ (both
split and inert places, all residue characteristics). It unifies:

1. **Bruhat-cell Fourier unfolding** (`BruhatFourierUnfold`): open cell $P_S w_n N_S$
   factorization, boundary-cell stabilizer vanishing for $\det \beta \neq 0$, and adelic Euler
   factorization $E_\beta(g, s, f) = |d_F|^{-n^2/2} \prod_v W_{\beta, v}(g_v, s, f_v)$.
2. **Local Hermitian Siegel series and exact dual-lattice support** (`HermitianLocalAlgebra`,
   `LocalSiegelSeries`, `HermitianSiegelSeries`): $b_v(\beta, s) = 0$ unless
   $\beta \in \mathrm{Herm}_n^*(\mathcal{O}_{E_v}) = \mathrm{Herm}_n(\mathcal{O}_{E_v})$, and
   $\mathrm{GL}_n(\mathcal{O}_{E_v})$-invariance.
3. **Shimura's factorization theorem** (`SiegelPolyCombinatorics`, `SiegelFactorization`,
   `ShimuraAnalyticFactor`): $b_v(\beta; s, \chi) = b_{n,v}(s, \chi)^{-1} F_\beta(\chi q_v^{-2s})$
   with $F_\beta \in \mathbb{Z}[X]$, $F_\beta(0) = 1$, $F_\beta = 1$ for unimodular $\beta$,
   $\deg F_\beta \le \mathrm{val}_F(\det \beta)$, and unimodular dimension reduction
   $F_{1 \oplus B}(X) = F_B(\varepsilon q_v X)$ (`UnimodularBlockReduction`).
4. **Unified closed forms, exact degree, and unconditional Ikeda functional equations** (this
   module, combining `BinarySiegelPoly`, `SplitBinarySiegel`, and `UnimodularBlockReduction`):
   exact closed forms, exact degree $\deg F_\beta = \mathrm{val}_F(\det \beta)$, leading
   coefficient, and unconditional Ikeda functional equation, integrality, and reciprocity for:
   - all nondegenerate $1 \times 1$ integral Hermitian matrices (split and inert),
   - all nondegenerate $2 \times 2$ integral Hermitian matrices (split and inert),
   - all unimodular matrices of arbitrary rank $n \ge 1$,
   - all rank-$1$ and rank-$2$ defect matrices $I_k \oplus B$ of arbitrary rank $n = k + r$.
5. **Concrete $p$-adic unramified additive characters and mandatory non-vacuity witnesses** (this
   module, building on `PadicUnramifiedInstances`): explicit split
   $(\mathbb{Q}_p \times \mathbb{Q}_p)/\mathbb{Q}_p$ and inert
   $\mathbb{Q}_3(\sqrt{-1})/\mathbb{Q}_3$ instantiations checking $n = 1$ alternating geometric
   sums and norm-sign vanishing, $n = 2$ inert/split diagonal functional equations, arbitrary-$n$
   unimodular Euler factors, $n = 3$ defect functional equations, and $p$-adic Bruhat unfolding.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

/-! ### Section 1: Unified Rank-1 and Rank-2 Exact Closed Forms, Degree, and Functional Equation -/

section UnifiedRankOneTwo

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-- **General rank-1 closed form**: for every nondegenerate $1 \times 1$ integral Hermitian matrix
`B` (split or inert), `siegelPoly U B = siegelPolyOne U.resCard (hermDetVal U B)`. -/
theorem siegelPoly_one_eq_siegelPolyOne (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 1) (Fin 1) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    siegelPoly U B = siegelPolyOne U.resCard (hermDetVal U B) := by
  have hdetE : B.det ≠ 0 := (hermDetInt_eq_zero_iff U hB).not.mp hdet
  obtain ⟨g, a, -, hdiag⟩ := jacobowitz_diag_varpi_pow U hB hdetE
  have hmat : Matrix.diagonal (fun i : Fin 1 ↦ algebraMap O O_E (U.ϖ ^ a i)) =
      Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a 0)] := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hmat] at hdiag
  have hval : hermDetVal U B = a 0 := by
    rw [← hermDetVal_conj_gl U g hB, hdiag,
      show Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a 0)] =
        Matrix.diagonal (fun i : Fin 1 ↦ algebraMap O O_E (U.ϖ ^ a i)) from hmat.symm,
      hermDetVal_diagonal_pow U a]
    simp
  rw [← siegelPoly_conj_gl U g hB hdet, hdiag, siegelPoly_one_diag_pow, hval]

/-- Exact degree of `siegelPoly U B` for every nondegenerate $1 \times 1$ integral Hermitian matrix
`B`: `(siegelPoly U B).natDegree = hermDetVal U B`. -/
theorem siegelPoly_one_natDegree (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 1) (Fin 1) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    (siegelPoly U B).natDegree = hermDetVal U B := by
  rw [siegelPoly_one_eq_siegelPolyOne U hB hdet, siegelPolyOne_natDegree U.resCard_pos.ne']

/-- Exact leading coefficient of `siegelPoly U B` for every nondegenerate $1 \times 1$ integral
Hermitian matrix `B`. -/
theorem siegelPoly_one_leadingCoeff (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 1) (Fin 1) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    (siegelPoly U B).leadingCoeff = (U.resCard : ℤ) ^ (hermDetVal U B) := by
  rw [siegelPoly_one_eq_siegelPolyOne U hB hdet, siegelPolyOne_leadingCoeff U.resCard_pos.ne']

/-- **Unconditional Ikeda functional equation for rank $n = 1$**: for every nondegenerate
$1 \times 1$ integral Hermitian matrix `B` and every `z ≠ 0`,
`F_B(q^{-2} z^{-1}) = (q z)^{-val_F(det B)} F_B(z)`. -/
theorem siegelPoly_one_funcEq (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 1) (Fin 1) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-2 : ℤ) * z⁻¹) =
      ((U.resCard : ℂ) * z) ^ (-(hermDetVal U B : ℤ)) *
        ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z := by
  rw [siegelPoly_one_eq_siegelPolyOne U hB hdet]
  exact siegelPolyOne_funcEq U.resCard_pos.ne' (hermDetVal U B) hz

/-- **Rank-1 shifted alternating sum and norm-sign vanishing**: for every nondegenerate $1 \times 1$
integral Hermitian matrix `B`, evaluating `F_B` at `ε q^{-1} Y` gives
`∑_{j=0}^{val_F(det B)} (ε Y)^j`, and at `-q^{-1}` it vanishes iff `Odd (hermDetVal U B)`. -/
theorem siegelPoly_one_eval_shifted_and_vanishing (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 1) (Fin 1) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    (∀ Y : ℂ, ((siegelPoly U B).map (Int.castRingHom ℂ)).eval
        ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹ * Y) =
      ∑ j ∈ Finset.range (hermDetVal U B + 1), ((U.quadSign : ℂ) * Y) ^ j) ∧
    (((siegelPoly U B).map (Int.castRingHom ℂ)).eval (-(U.resCard : ℂ)⁻¹) = 0 ↔
      Odd (hermDetVal U B)) := by
  rw [siegelPoly_one_eq_siegelPolyOne U hB hdet]
  exact ⟨fun Y ↦ siegelPolyOne_eval_shifted U.resCard_pos.ne' (hermDetVal U B) U.quadSign Y,
    siegelPolyOne_eval_neg_inv_eq_zero_iff U.resCard_pos.ne' (hermDetVal U B)⟩

/-- **Unified rank-2 diagonal closed form** (both split and inert cases, all residue
characteristics): for `a ≤ b`,
`siegelPoly U (diag(ϖ^a, ϖ^b)) = siegelPolyTwo U.quadSign U.resCard a b`. -/
theorem siegelPoly_two_diag_pow (U : UnramifiedQuadEtale O F O_E E) {a b : ℕ} (hab : a ≤ b) :
    siegelPoly U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)]) =
      siegelPolyTwo U.quadSign U.resCard a b := by
  rcases U.quadSign_eq with hsplit | hinert
  · rw [hsplit]; exact siegelPoly_two_diag_pow_split U hsplit hab
  · rw [hinert]; exact siegelPoly_two_diag_pow_inert U hinert hab

/-- **General rank-2 closed form**: for every nondegenerate $2 \times 2$ integral Hermitian matrix
`B` (split or inert), there exist elementary valuation exponents `a ≤ b` with
`a + b = hermDetVal U B` such that `siegelPoly U B = siegelPolyTwo U.quadSign U.resCard a b`. -/
theorem siegelPoly_two_eq_siegelPolyTwo (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 2) (Fin 2) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    ∃ a b : ℕ, a ≤ b ∧ a + b = hermDetVal U B ∧
      siegelPoly U B = siegelPolyTwo U.quadSign U.resCard a b := by
  have hdetE : B.det ≠ 0 := (hermDetInt_eq_zero_iff U hB).not.mp hdet
  obtain ⟨g, e, hmono, hdiag⟩ := jacobowitz_diag_varpi_pow U hB hdetE
  have hmat : Matrix.diagonal (fun i : Fin 2 ↦ algebraMap O O_E (U.ϖ ^ e i)) =
      Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ e 0), algebraMap O O_E (U.ϖ ^ e 1)] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hle : e 0 ≤ e 1 := hmono (by decide : (0 : Fin 2) ≤ 1)
  have hsum : e 0 + e 1 = hermDetVal U B := by
    rw [← hermDetVal_conj_gl U g hB, hdiag, hermDetVal_diagonal_pow U e, Fin.sum_univ_two]
  refine ⟨e 0, e 1, hle, hsum, ?_⟩
  rw [← siegelPoly_conj_gl U g hB hdet, hdiag, hmat, siegelPoly_two_diag_pow U hle]

/-- Exact degree of `siegelPoly U B` for every nondegenerate $2 \times 2$ integral Hermitian matrix
`B` (split or inert): `(siegelPoly U B).natDegree = hermDetVal U B`. -/
theorem siegelPoly_two_natDegree (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 2) (Fin 2) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    (siegelPoly U B).natDegree = hermDetVal U B := by
  obtain ⟨a, b, hab, hsum, hpoly⟩ := siegelPoly_two_eq_siegelPolyTwo U hB hdet
  rw [hpoly, siegelPolyTwo_natDegree U.quadSign_ne_zero U.resCard_pos.ne' hab, hsum]

/-- Exact leading coefficient of `siegelPoly U B` for every nondegenerate $2 \times 2$ integral
Hermitian matrix `B` (split or inert). -/
theorem siegelPoly_two_leadingCoeff (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 2) (Fin 2) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    (siegelPoly U B).leadingCoeff =
      U.quadSign ^ (hermDetVal U B) * (U.resCard : ℤ) ^ (2 * hermDetVal U B) := by
  obtain ⟨a, b, hab, hsum, hpoly⟩ := siegelPoly_two_eq_siegelPolyTwo U hB hdet
  rw [hpoly, siegelPolyTwo_leadingCoeff U.quadSign_ne_zero U.resCard_pos.ne' hab, hsum]

/-- **Unconditional Ikeda functional equation for rank $n = 2$** (split and inert): for every
nondegenerate $2 \times 2$ integral Hermitian matrix `B` and every `z ≠ 0`,
`F_B(q^{-4} z^{-1}) = ε^{val_F(det B)} (q^2 z)^{-val_F(det B)} F_B(z)`. -/
theorem siegelPoly_two_funcEq (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 2) (Fin 2) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-4 : ℤ) * z⁻¹) =
      (U.quadSign : ℂ) ^ (hermDetVal U B) *
        ((U.resCard : ℂ) ^ 2 * z) ^ (-(hermDetVal U B : ℤ)) *
        ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z := by
  obtain ⟨a, b, hab, hsum, hpoly⟩ := siegelPoly_two_eq_siegelPolyTwo U hB hdet
  rw [hpoly, ← hsum]
  exact siegelPolyTwo_funcEq U.quadSign_eq U.resCard_pos.ne' hab hz

/-- **Unconditional integer-weight integrality and reciprocity for rank $n = 2$** (split and
inert). -/
theorem siegelPoly_two_integer_weight_reciprocity (U : UnramifiedQuadEtale O F O_E E)
    {B : Matrix (Fin 2) (Fin 2) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (k χ : ℤ) (hχ : χ = 1 ∨ χ = -1) :
    ((siegelPoly U B).map (Int.castRingHom ℂ)).eval
        ((χ : ℂ) * (U.resCard : ℂ) ^ (k - 4)) =
      (U.quadSign : ℂ) ^ (hermDetVal U B) * (χ : ℂ) ^ (hermDetVal U B) *
        (U.resCard : ℂ) ^ ((k - 2) * (hermDetVal U B : ℤ)) *
        ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((χ : ℂ) * (U.resCard : ℂ) ^ (-k)) := by
  simpa using ikeda_integer_weight_reciprocity (n := 2) (d := hermDetVal U B) U.resCard_pos.ne'
    (fun _ hz ↦ siegelPoly_two_funcEq U hB hdet hz) k hχ

/-! ### Section 2: Iterated Unimodular Block Direct Sum and General-Rank Families -/

/-- Iterated unimodular block direct sum `1_k ⊕ B` of size `(n + k) × (n + k)`. -/
@[expose] def blockOneHermIter {R : Type*} [Zero R] [One R] {n : ℕ} :
    (k : ℕ) → Matrix (Fin n) (Fin n) R → Matrix (Fin (n + k)) (Fin (n + k)) R
  | 0, B => B
  | k + 1, B => blockOneHerm (blockOneHermIter k B)

@[simp] theorem blockOneHermIter_zero {R : Type*} [Zero R] [One R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : blockOneHermIter 0 B = B := rfl

@[simp] theorem blockOneHermIter_succ {R : Type*} [Zero R] [One R] {n : ℕ} (k : ℕ)
    (B : Matrix (Fin n) (Fin n) R) :
    blockOneHermIter (k + 1) B = blockOneHerm (blockOneHermIter k B) := rfl

@[simp] theorem blockOneHermIter_isHermitian {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (k : ℕ) {B : Matrix (Fin n) (Fin n) R} (hB : B.IsHermitian) :
    (blockOneHermIter k B).IsHermitian := by
  induction k with
  | zero => exact hB
  | succ k ih => exact blockOneHerm_isHermitian ih

@[simp] theorem hermDetInt_blockOneHermIter (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (k : ℕ) {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    hermDetInt U (blockOneHermIter k B) = hermDetInt U B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blockOneHermIter_succ, hermDetInt_blockOneHerm U (blockOneHermIter_isHermitian k hB), ih]

@[simp] theorem hermDetVal_blockOneHermIter (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (k : ℕ) {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    hermDetVal U (blockOneHermIter k B) = hermDetVal U B := by
  rw [hermDetVal_def, hermDetVal_def, hermDetInt_blockOneHermIter U k hB]

/-- **Iterated unimodular dimension reduction**:
`F_{1_k ⊕ B}(X) = F_B((ε q)^k X)` for every `k : ℕ` and nondegenerate Hermitian `B`. -/
theorem siegelPoly_blockOneHermIter (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (k : ℕ) {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    siegelPoly U (blockOneHermIter k B) =
      (siegelPoly U B).comp
        (Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ k) * Polynomial.X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [blockOneHermIter_succ,
      siegelPoly_blockOneHerm U (blockOneHermIter_isHermitian k hB)
        (by simpa [hermDetInt_blockOneHermIter U k hB] using hdet),
      ih, Polynomial.comp_assoc]
    congr 1
    simp [Polynomial.mul_comp, Polynomial.X_comp, pow_succ, mul_assoc]

/-- Iterated unimodular block direct sum preserves the exact degree of `siegelPoly`. -/
theorem siegelPoly_blockOneHermIter_natDegree (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (k : ℕ) {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    (siegelPoly U (blockOneHermIter k B)).natDegree = (siegelPoly U B).natDegree := by
  rw [siegelPoly_blockOneHermIter U k hB hdet, Polynomial.natDegree_comp]
  have hc : ((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ k ≠ 0 :=
    pow_ne_zero k (mul_ne_zero U.quadSign_ne_zero (Int.natCast_ne_zero.mpr U.resCard_pos.ne'))
  rw [Polynomial.natDegree_C_mul_X _ hc, mul_one]

/-- Iterated unimodular block direct sum preserves Ikeda's functional equation of degree `d`,
multiplying the sign by `ε^{k d}`. -/
theorem siegelPoly_blockOneHermIter_funcEq (U : UnramifiedQuadEtale O F O_E E) {n d : ℕ} {γ : ℂ}
    (k : ℕ) {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (hfe : ∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) =
        γ * ((U.resCard : ℂ) ^ n * z) ^ (-(d : ℤ)) *
          ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z) :
    ∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U (blockOneHermIter k B)).map (Int.castRingHom ℂ)).eval
          ((U.resCard : ℂ) ^ (-(2 * (n + k : ℕ) : ℤ)) * z⁻¹) =
        (γ * (U.quadSign : ℂ) ^ (k * d)) * ((U.resCard : ℂ) ^ (n + k) * z) ^ (-(d : ℤ)) *
          ((siegelPoly U (blockOneHermIter k B)).map (Int.castRingHom ℂ)).eval z := by
  induction k with
  | zero => simpa using hfe
  | succ k ih =>
    intro z hz
    have hstep := siegelPoly_blockOneHerm_funcEq U (blockOneHermIter_isHermitian k hB)
      (by simpa [hermDetInt_blockOneHermIter U k hB] using hdet) ih z hz
    rw [blockOneHermIter_succ]
    convert hstep using 2
    rw [show n + (k + 1) = n + k + 1 by omega, show (k + 1) * d = k * d + d by ring, pow_add]
    ring

/-- **Unconditional Ikeda functional equation and exact degree for unimodular Hermitian matrices
of arbitrary rank `n`**: `F_B = 1`, `deg F_B = 0 = hermDetVal U B`, and
`F_B(q^{-2n} z^{-1}) = (q^n z)^0 F_B(z)`. -/
theorem siegelPoly_unimodular_summary (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hunit : IsUnit B.det) :
    siegelPoly U B = 1 ∧
    hermDetVal U B = 0 ∧
    (siegelPoly U B).natDegree = hermDetVal U B ∧
    (∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) =
        1 * ((U.resCard : ℂ) ^ n * z) ^ (-(0 : ℤ)) *
          ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z) := by
  have h10 : (1 : O_E) ≠ 0 := fun h ↦
    one_ne_zero (U.algebraMap_O_OE_inj (by rw [map_one, map_zero, h]))
  have hdet0 : B.det ≠ 0 := fun h ↦ by
    rcases hunit with ⟨u, hu⟩; have := u.mul_inv; rw [hu, h, zero_mul] at this; exact h10 this.symm
  have hval : hermDetVal U B = 0 := (hermDetVal_eq_zero_iff_isUnit U hB hdet0).mpr hunit
  have hpoly : siegelPoly U B = 1 := siegelPoly_unimodular U hB hunit
  refine ⟨hpoly, hval, by simp [hpoly, hval], fun z _ ↦ by simp [hpoly]⟩

end UnifiedRankOneTwo

/-! ### Section 3: Concrete $p$-Adic Unramified Additive Characters -/

section PadicAddChars

/-- Concrete unramified additive character of `ℚ_[p]` packaged for the split datum
`padicSplitUnramified p` for every prime `p`. -/
noncomputable def padicSplitAddChar (p : ℕ) [Fact p.Prime] :
    let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
    have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    UnramifiedAddChar (padicSplitUnramified p) :=
  let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
  have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
  { toAddChar := padicAddChar p
    trivial_on_O := padicAddChar_of_padicInt p
    nontrivial_on_inv_varpi := ⟨1, by
      rw [padicSplitUnramified_varpi, map_one, map_natCast, one_div]
      exact padicAddChar_inv_p_ne_one p⟩ }

/-- Concrete unramified additive character of `ℚ_[3]` packaged for the inert datum
`padicInertThreeUnramified`. -/
noncomputable def padicInertThreeAddChar :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    UnramifiedAddChar padicInertThreeUnramified :=
  let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
  have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  { toAddChar := padicAddChar 3
    trivial_on_O := padicAddChar_of_padicInt 3
    nontrivial_on_inv_varpi := ⟨1, by
      rw [padicInertThreeUnramified_varpi, map_one, map_ofNat, one_div]
      exact padicAddChar_inv_p_ne_one 3⟩ }

end PadicAddChars

/-! ### Section 4: Mandatory Non-Vacuity and Instantiated $p$-Adic Sanity Witnesses -/

section SanityWitnesses

/-- **Witness 1 (Inert $n = 1$ over $\mathbb{Q}_3(\sqrt{-1})/\mathbb{Q}_3$)**: for every
$a \in \mathbb{N}$ and $B = \mathrm{diag}(3^a)$, the local Hermitian Siegel polynomial is
$F_B(X) = \sum_{j=0}^a (3 X)^j$, its shifted evaluation $F_B(-3^{-1} Y) = \sum_{j=0}^a (-Y)^j$
is the alternating geometric sum of length $a + 1$, it vanishes at $Y = 1$ ($X = -3^{-1}$) iff
$a$ is odd (matching the quadratic norm sign!), and the local Siegel series satisfies Shimura's
factorization `b_v(B; s, χ) = b_{1,v}(s, χ)⁻¹ * F_B(χ · 3^{-2s})`. -/
theorem witness_padicInertThree_rankOne (a : ℕ) :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    let U := padicInertThreeUnramified
    let B : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra ℤ_[3] (-1) 0) :=
      Matrix.diagonal ![algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ a)]
    siegelPoly U B = siegelPolyOne 3 a ∧
    (siegelPoly U B).natDegree = a ∧
    (∀ Y : ℂ, ((siegelPoly U B).map (Int.castRingHom ℂ)).eval (-(3 : ℂ)⁻¹ * Y) =
      ∑ j ∈ Finset.range (a + 1), (-Y) ^ j) ∧
    (((siegelPoly U B).map (Int.castRingHom ℂ)).eval (-(3 : ℂ)⁻¹) = 0 ↔ Odd a) ∧
    (∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((3 : ℂ) ^ (-2 : ℤ) * z⁻¹) =
        ((3 : ℂ) * z) ^ (-(a : ℤ)) * ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z) ∧
    (∀ s χ : ℂ,
      localSiegelSeriesS padicInertThreeAddChar
          (B.map (algebraMap (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0)))
          s χ =
        (siegelNormFactorS U 1 s χ)⁻¹ *
          ((siegelPolyOne 3 a).map (Int.castRingHom ℂ)).eval (χ * (3 : ℂ) ^ (-2 * s))) := by
  let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
  have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  dsimp only
  set U := padicInertThreeUnramified
  set B : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra ℤ_[3] (-1) 0) :=
    Matrix.diagonal ![algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ a)]
  have hB : B.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i; fin_cases j
    change star (algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ a)) = _
    exact U.star_algebraMap_O_OE _
  have hdet : hermDetInt U B ≠ 0 := by
    have hmat : B = Matrix.diagonal (fun _ : Fin 1 ↦
        algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ a)) :=
      Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
    have h1 := hermDetInt_diagonal U (fun _ : Fin 1 ↦ (3 : ℤ_[3]) ^ a)
    rw [hmat, h1]
    simp
  have hpoly : siegelPoly U B = siegelPolyOne 3 a := by
    simpa [B, U, padicInertThreeUnramified_varpi, padicInertThreeUnramified_resCard] using
      siegelPoly_one_diag_pow U a
  refine ⟨hpoly, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpoly]; exact siegelPolyOne_natDegree (by norm_num) a
  · intro Y; rw [hpoly]
    simpa using siegelPolyOne_eval_shifted (q := 3) (by norm_num) a (-1) Y
  · rw [hpoly]; exact siegelPolyOne_eval_neg_inv_eq_zero_iff (by norm_num) a
  · intro z hz; rw [hpoly]; exact siegelPolyOne_funcEq (by norm_num) a hz
  · intro s χ
    have hfac := localSiegelSeriesS_eq_inv_normFactor_mul_siegelPoly padicInertThreeAddChar
      hB hdet s χ
    rw [hpoly] at hfac
    simpa [U, padicInertThreeUnramified_resCard] using hfac

/-- **Witness 2 (Split $n = 1$ over $(\mathbb{Q}_p \times \mathbb{Q}_p)/\mathbb{Q}_p$)**:
for every prime $p$ and $a \in \mathbb{N}$, $B = \mathrm{diag}(p^a)$ gives
$F_B(X) = \sum_{j=0}^a (p X)^j$, exact degree $a$, functional equation
$F_B(p^{-2} z^{-1}) = (p z)^{-a} F_B(z)$, and Shimura factorization. -/
theorem witness_padicSplit_rankOne (p : ℕ) [Fact p.Prime] (a : ℕ) :
    let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
    have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    let U := padicSplitUnramified p
    let B : Matrix (Fin 1) (Fin 1) (SwapProd ℤ_[p]) :=
      Matrix.diagonal ![algebraMap ℤ_[p] (SwapProd ℤ_[p]) ((p : ℤ_[p]) ^ a)]
    siegelPoly U B = siegelPolyOne p a ∧
    (siegelPoly U B).natDegree = a ∧
    (∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-2 : ℤ) * z⁻¹) =
        ((p : ℂ) * z) ^ (-(a : ℤ)) * ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z) ∧
    (∀ s χ : ℂ,
      localSiegelSeriesS (padicSplitAddChar p)
          (B.map (algebraMap (SwapProd ℤ_[p]) (SwapProd ℚ_[p]))) s χ =
        (siegelNormFactorS U 1 s χ)⁻¹ *
          ((siegelPolyOne p a).map (Int.castRingHom ℂ)).eval (χ * (p : ℂ) ^ (-2 * s))) := by
  let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
  have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
  dsimp only
  set U := padicSplitUnramified p
  set B : Matrix (Fin 1) (Fin 1) (SwapProd ℤ_[p]) :=
    Matrix.diagonal ![algebraMap ℤ_[p] (SwapProd ℤ_[p]) ((p : ℤ_[p]) ^ a)]
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hB : B.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i; fin_cases j
    change star (algebraMap ℤ_[p] (SwapProd ℤ_[p]) ((p : ℤ_[p]) ^ a)) = _
    exact U.star_algebraMap_O_OE _
  have hdet : hermDetInt U B ≠ 0 := by
    have hmat : B = Matrix.diagonal (fun _ : Fin 1 ↦
        algebraMap ℤ_[p] (SwapProd ℤ_[p]) ((p : ℤ_[p]) ^ a)) :=
      Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
    rw [hmat, hermDetInt_diagonal]
    simpa using pow_ne_zero a (PadicInt.irreducible_p (p := p)).ne_zero
  have hpoly : siegelPoly U B = siegelPolyOne p a := by
    simpa [B, U, padicSplitUnramified_varpi, padicSplitUnramified_resCard] using
      siegelPoly_one_diag_pow U a
  refine ⟨hpoly, ?_, ?_, ?_⟩
  · rw [hpoly]; exact siegelPolyOne_natDegree hp a
  · intro z hz; rw [hpoly]; exact siegelPolyOne_funcEq hp a hz
  · intro s χ
    have hfac := localSiegelSeriesS_eq_inv_normFactor_mul_siegelPoly (padicSplitAddChar p)
      hB hdet s χ
    rw [hpoly] at hfac
    simpa [U, padicSplitUnramified_resCard] using hfac

/-- **Witness 3 (Inert $n = 2$ diagonal matrix $\mathrm{diag}(3^a, 3^b)$ over
$\mathbb{Q}_3(\sqrt{-1})/\mathbb{Q}_3$)**: exact polynomial `siegelPolyTwo (-1) 3 a b`, exact
degree `a + b`, direct Ikeda symmetry $F(3^{-4} z^{-1}) = (-1)^{a+b} (3^2 z)^{-(a+b)} F(z)$, and
explicit central vanishing $F_{\mathrm{diag}(3, 3^2)}(3^{-2}) = 0$. -/
theorem witness_padicInertThree_rankTwo {a b : ℕ} (hab : a ≤ b) :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    let B : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ_[3] (-1) 0) :=
      Matrix.diagonal ![algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ a),
        algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ b)]
    siegelPoly padicInertThreeUnramified B = siegelPolyTwo (-1) 3 a b ∧
    (siegelPoly padicInertThreeUnramified B).natDegree = a + b ∧
    (∀ z : ℂ, z ≠ 0 →
      ((siegelPoly padicInertThreeUnramified B).map (Int.castRingHom ℂ)).eval
          ((3 : ℂ) ^ (-4 : ℤ) * z⁻¹) =
        (-1 : ℂ) ^ (a + b) * ((3 : ℂ) ^ 2 * z) ^ (-((a + b : ℕ) : ℤ)) *
          ((siegelPoly padicInertThreeUnramified B).map (Int.castRingHom ℂ)).eval z) ∧
    (Odd (a + b) →
      ((siegelPoly padicInertThreeUnramified B).map (Int.castRingHom ℂ)).eval
          ((3 : ℂ) ^ (-2 : ℤ)) = 0) := by
  let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
  have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  dsimp only; set U := padicInertThreeUnramified
  set B : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ_[3] (-1) 0) :=
    Matrix.diagonal ![algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ a),
      algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ b)]
  have hpoly : siegelPoly U B = siegelPolyTwo (-1) 3 a b := by
    simpa [B, U, padicInertThreeUnramified_varpi, padicInertThreeUnramified_quadSign,
      padicInertThreeUnramified_resCard] using siegelPoly_two_diag_pow U hab
  have hfe : ∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((3 : ℂ) ^ (-4 : ℤ) * z⁻¹) =
        (-1 : ℂ) ^ (a + b) * ((3 : ℂ) ^ 2 * z) ^ (-((a + b : ℕ) : ℤ)) *
          ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z := by
    intro z hz; rw [hpoly]
    simpa using siegelPolyTwo_funcEq (ε := -1) (Or.inr rfl) (q := 3) (by norm_num) hab hz
  refine ⟨hpoly, ?_, hfe, ?_⟩
  · rw [hpoly]; exact siegelPolyTwo_natDegree (by norm_num) (by norm_num) hab
  · intro hodd
    have hvan := ikeda_central_vanishing (F := siegelPoly U B) (n := 2) (d := a + b) (q := 3)
      (γ := (-1 : ℂ) ^ (a + b)) (by norm_num) (by simpa using hfe) (χ := 1) (Or.inl rfl)
      (by simp [hodd.neg_one_pow])
    simpa using hvan

/-- **Witness 4 (Split $n = 2$ diagonal matrix $\mathrm{diag}(p^a, p^b)$ over
$(\mathbb{Q}_p \times \mathbb{Q}_p)/\mathbb{Q}_p$)**: exact polynomial `siegelPolyTwo 1 p a b`,
exact degree `a + b`, and direct Ikeda symmetry
$F(p^{-4} z^{-1}) = (p^2 z)^{-(a+b)} F(z)$. -/
theorem witness_padicSplit_rankTwo (p : ℕ) [Fact p.Prime] {a b : ℕ} (hab : a ≤ b) :
    let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
    have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    let B : Matrix (Fin 2) (Fin 2) (SwapProd ℤ_[p]) :=
      Matrix.diagonal ![algebraMap ℤ_[p] (SwapProd ℤ_[p]) ((p : ℤ_[p]) ^ a),
        algebraMap ℤ_[p] (SwapProd ℤ_[p]) ((p : ℤ_[p]) ^ b)]
    siegelPoly (padicSplitUnramified p) B = siegelPolyTwo 1 p a b ∧
    (siegelPoly (padicSplitUnramified p) B).natDegree = a + b ∧
    (∀ z : ℂ, z ≠ 0 →
      ((siegelPoly (padicSplitUnramified p) B).map (Int.castRingHom ℂ)).eval
          ((p : ℂ) ^ (-4 : ℤ) * z⁻¹) =
        ((p : ℂ) ^ 2 * z) ^ (-((a + b : ℕ) : ℤ)) *
          ((siegelPoly (padicSplitUnramified p) B).map (Int.castRingHom ℂ)).eval z) := by
  let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
  have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
  dsimp only; set U := padicSplitUnramified p
  set B : Matrix (Fin 2) (Fin 2) (SwapProd ℤ_[p]) :=
    Matrix.diagonal ![algebraMap ℤ_[p] (SwapProd ℤ_[p]) ((p : ℤ_[p]) ^ a),
      algebraMap ℤ_[p] (SwapProd ℤ_[p]) ((p : ℤ_[p]) ^ b)]
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpoly : siegelPoly U B = siegelPolyTwo 1 p a b := by
    simpa [B, U, padicSplitUnramified_varpi, padicSplitUnramified_quadSign,
      padicSplitUnramified_resCard] using siegelPoly_two_diag_pow U hab
  refine ⟨hpoly, ?_, ?_⟩
  · rw [hpoly]; exact siegelPolyTwo_natDegree (by norm_num) hp hab
  · intro z hz; rw [hpoly]
    simpa using siegelPolyTwo_funcEq (ε := 1) (Or.inl rfl) hp hab hz

/-- **Witness 5 (Arbitrary rank $n \ge 1$ unimodular case over split
$(\mathbb{Q}_p \times \mathbb{Q}_p)/\mathbb{Q}_p$)**: for every prime $p$ and every $n \ge 1$,
the identity matrix $I_n$ satisfies $\mathrm{val}_p(\det I_n) = 0$, $F_{I_n}(X) = 1$, and
$b_p(I_n; s, \chi) = \prod_{j=0}^{n-1} (1 - \chi p^{j - 2s})$. -/
theorem witness_padicSplit_unimodular (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
    have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    let I : Matrix (Fin n) (Fin n) (SwapProd ℤ_[p]) := 1
    hermDetVal (padicSplitUnramified p) I = 0 ∧
    siegelPoly (padicSplitUnramified p) I = 1 ∧
    (∀ s χ : ℂ,
      localSiegelSeriesS (padicSplitAddChar p)
          (I.map (algebraMap (SwapProd ℤ_[p]) (SwapProd ℚ_[p]))) s χ =
        ∏ j ∈ Finset.range n, (1 - χ * (p : ℂ) ^ ((j : ℂ) - 2 * s))) := by
  let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
  have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
  dsimp only
  have hsum := siegelPoly_unimodular_summary (padicSplitUnramified p)
    (B := (1 : Matrix (Fin n) (Fin n) (SwapProd ℤ_[p]))) Matrix.isHermitian_one (by simp)
  refine ⟨hsum.2.1, hsum.1, fun s χ ↦ ?_⟩
  rw [localSiegelSeriesS_unimodular (padicSplitAddChar p) Matrix.isHermitian_one (by simp),
    siegelEulerFactorS_eq_prod_cpow]
  simp [padicSplitUnramified_quadSign, padicSplitUnramified_resCard]

/-- **Witness 6 (Arbitrary rank $n \ge 1$ unimodular case over inert
$\mathbb{Q}_3(\sqrt{-1})/\mathbb{Q}_3$)**: for every $n \ge 1$, the identity matrix $I_n$
satisfies $\mathrm{val}_3(\det I_n) = 0$, $F_{I_n}(X) = 1$, and
$b_3(I_n; s, \chi) = \prod_{j=0}^{n-1} (1 - (-1)^j \chi 3^{j - 2s})$. -/
theorem witness_padicInertThree_unimodular (n : ℕ) :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    let I : Matrix (Fin n) (Fin n) (QuadraticAlgebra ℤ_[3] (-1) 0) := 1
    hermDetVal padicInertThreeUnramified I = 0 ∧
    siegelPoly padicInertThreeUnramified I = 1 ∧
    (∀ s χ : ℂ,
      localSiegelSeriesS padicInertThreeAddChar
          (I.map (algebraMap (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0)))
          s χ =
        ∏ j ∈ Finset.range n, (1 - (-1 : ℂ) ^ j * χ * (3 : ℂ) ^ ((j : ℂ) - 2 * s))) := by
  let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
  have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  dsimp only
  have hsum := siegelPoly_unimodular_summary padicInertThreeUnramified
    (B := (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra ℤ_[3] (-1) 0)))
    Matrix.isHermitian_one (by simp)
  refine ⟨hsum.2.1, hsum.1, fun s χ ↦ ?_⟩
  rw [localSiegelSeriesS_unimodular padicInertThreeAddChar Matrix.isHermitian_one (by simp)]
  exact (siegelEulerFactorS_eq_prod_cpow padicInertThreeUnramified n s χ).trans
    (by simp [padicInertThreeUnramified_quadSign, padicInertThreeUnramified_resCard])

/-- **Witness 7 (Rank-$3$ inert defect matrix $1 \oplus \mathrm{diag}(3, 3^2)$ over
$\mathbb{Q}_3(\sqrt{-1})/\mathbb{Q}_3$)**: exact degree $3$ and unconditional rank-$3$ Ikeda
functional equation $F_B(3^{-6} z^{-1}) = (3^3 z)^{-3} F_B(z)$ (sign $(-1)^3 \cdot (-1)^3 = 1$). -/
theorem witness_padicInertThree_rankThree_defect :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    let B₂ : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ_[3] (-1) 0) :=
      Matrix.diagonal ![algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ 1),
        algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ 2)]
    let B₃ : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra ℤ_[3] (-1) 0) := blockOneHerm B₂
    (siegelPoly padicInertThreeUnramified B₃).natDegree = 3 ∧
    (∀ z : ℂ, z ≠ 0 →
      ((siegelPoly padicInertThreeUnramified B₃).map (Int.castRingHom ℂ)).eval
          ((3 : ℂ) ^ (-6 : ℤ) * z⁻¹) =
        ((3 : ℂ) ^ 3 * z) ^ (-3 : ℤ) *
          ((siegelPoly padicInertThreeUnramified B₃).map (Int.castRingHom ℂ)).eval z) := by
  let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
  have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  dsimp only; set U := padicInertThreeUnramified
  set B₂ : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ_[3] (-1) 0) :=
    Matrix.diagonal ![algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ 1),
      algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ 2)]
  have hB₂ : B₂.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j
    · change star (algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ 1)) = _
      exact U.star_algebraMap_O_OE _
    · simp [B₂]
    · simp [B₂]
    · change star (algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) ((3 : ℤ_[3]) ^ 2)) = _
      exact U.star_algebraMap_O_OE _
  have hdet₂ : hermDetInt U B₂ ≠ 0 := by
    have hmat : B₂ = Matrix.diagonal (fun i : Fin 2 ↦
        algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (![(3 : ℤ_[3]) ^ 1, (3 : ℤ_[3]) ^ 2] i)) :=
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
    have h1 := hermDetInt_diagonal U ![(3 : ℤ_[3]) ^ 1, (3 : ℤ_[3]) ^ 2]
    rw [hmat, h1, Fin.prod_univ_two]
    exact mul_ne_zero (pow_ne_zero 1 (PadicInt.irreducible_p (p := 3)).ne_zero)
      (pow_ne_zero 2 (PadicInt.irreducible_p (p := 3)).ne_zero)
  have hw2 := witness_padicInertThree_rankTwo (a := 1) (b := 2) (by omega)
  dsimp only at hw2
  refine ⟨?_, ?_⟩
  · have hdeg := siegelPoly_blockOneHermIter_natDegree U 1 hB₂ hdet₂
    rw [blockOneHermIter_succ, blockOneHermIter_zero] at hdeg
    exact hdeg.trans hw2.2.1
  · intro z hz
    have hfe₂ : ∀ w : ℂ, w ≠ 0 →
        ((siegelPoly U B₂).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-(2 * 2 : ℤ)) * w⁻¹) =
          (-1 : ℂ) ^ (1 + 2) * ((U.resCard : ℂ) ^ 2 * w) ^ (-(3 : ℤ)) *
            ((siegelPoly U B₂).map (Int.castRingHom ℂ)).eval w := by
      intro w hw
      have h := hw2.2.2.1 w hw
      rw [show U.resCard = 3 from padicInertThreeUnramified_resCard]
      simpa [U, B₂] using h
    have hstep := siegelPoly_blockOneHerm_funcEq U hB₂ hdet₂ hfe₂ z hz
    rw [show U.resCard = 3 from padicInertThreeUnramified_resCard,
      show U.quadSign = -1 from padicInertThreeUnramified_quadSign] at hstep
    have hsign : (-1 : ℂ) ^ (1 + 2) * ((-1 : ℤ) : ℂ) ^ 3 = 1 := by norm_num
    rw [hsign, one_mul] at hstep
    simpa [U, B₂] using hstep

/-- **Witness 8 ($p$-adic open Bruhat cell and boundary stabilizer over
$\mathbb{Q}_3(\sqrt{-1})$)**: concrete non-vacuity connecting `BruhatFourierUnfold` with the
concrete inert $3$-adic quadratic field. -/
theorem witness_padicInertThree_bruhat :
    let E₃ := QuadraticAlgebra ℚ_[3] (-1) 0
    (siegelWeyl E₃ 2 ∈ OpenBruhatCell E₃ 2) ∧
    ((1 : SimilitudeUnitaryGroup E₃ 2) ∉ OpenBruhatCell E₃ 2) ∧
    (∃ X : unipotentStabilizer (1 : SimilitudeUnitaryGroup E₃ 2),
      X.1 ≠ 0 ∧ (HermitianMatrix.tracePairing ⟨1, Matrix.isHermitian_one⟩ X.1 : E₃) = 2) := by
  dsimp only
  set E₃ := QuadraticAlgebra ℚ_[3] (-1) 0
  have h1 : siegelWeyl E₃ 2 ∈ OpenBruhatCell E₃ 2 := by
    rw [mem_openBruhatCell_iff]
    change IsUnit (siegelWeyl E₃ 2).toMatrix.toBlocks₂₁.det
    rw [siegelWeyl_toMatrix, siegelJ_toBlocks₂₁]
    simp
  have h21 : (1 : SimilitudeUnitaryGroup E₃ 2).toMatrix.toBlocks₂₁ = 0 := by
    rw [SimilitudeUnitaryGroup.one_toMatrix]
    exact Matrix.ext fun i j ↦ by simp [Matrix.toBlocks₂₁]
  have h2 : (1 : SimilitudeUnitaryGroup E₃ 2) ∉ OpenBruhatCell E₃ 2 := by
    rw [mem_openBruhatCell_iff, h21, Matrix.det_zero]
    exact not_isUnit_zero
  let X1 : HermitianMatrix E₃ 2 := ⟨1, Matrix.isHermitian_one⟩
  have hXmem : X1 ∈ unipotentStabilizer (1 : SimilitudeUnitaryGroup E₃ 2) := by
    rw [mem_unipotentStabilizer_iff, h21]; simp
  refine ⟨h1, h2, ⟨X1, hXmem⟩, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrFun (congrArg HermitianMatrix.val h) 0) 0
    simp [X1] at h0
  · simp [X1, Matrix.trace]

end SanityWitnesses

end UnitarySiegel
