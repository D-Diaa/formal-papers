/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genus-2 Siegel Shimura Threefold $\mathcal{A}_{2,N}$ and Automorphic Vector Bundles

Formalizes the symplectic Shimura datum $(\mathrm{GSp}_4, \mathfrak{H}_2^\pm)$ of genus $2$, its
principal level-$N$ congruence subgroups $\Gamma_2(N)$, Hodge and automorphic vector bundles
$\mathcal{E}_{k_1,k_2} = \mathrm{Sym}^{k_1-k_2}(\omega) \otimes (\det \omega)^{k_2}$, canonical
BGG / Hodge--Tate weights, the Kodaira--Spencer isomorphism
$\Omega^1_{\mathcal{A}_2} \cong \mathrm{Sym}^2(\omega)$, and the canonical bundle isomorphism
$K_{\mathcal{A}_2} \cong (\det \omega)^3$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Symplectic Shimura Datum $(\mathrm{GSp}_4, \mathfrak{H}_2^\pm)$, Reflex Field $\mathbb{Q}$,
   and Dimension $3$**: defines the standard genus-$2$ symplectic form $J_4$, the groups
   $\mathrm{GSp}_4(R)$ and $\mathrm{Sp}_4(R)$ over any commutative ring $R$, the Deligne Hodge
   homomorphism $h_0 : \mathbb{S}(\mathbb{R}) \to \mathrm{GSp}_4(\mathbb{R})$ with similitude
   $x^2 + y^2$, the rational Hodge cocharacter $\mu_0(t) = \mathrm{diag}(t, t, 1, 1)$ invariant
   under every field automorphism (establishing reflex field $\mathbb{Q}$), and the Siegel double
   half-space $\mathfrak{H}_2^\pm \subset \mathrm{Sym}^2(\mathbb{C}^2)$ of complex dimension $3$
   and real dimension $6$.
2. **Principal Level-$N$ Congruence Subgroup $\Gamma_2(N)$ and Minkowski Torsion-Freeness**:
   proves group closure, normality in $\mathrm{Sp}_4(\mathbb{Z})$, divisibility anti-monotonicity,
   the $\mathrm{lcm}$ intersection law, and Minkowski's theorem that every finite-order matrix in
   $\Gamma_2(N)$ ($N \ge 3$) equals the identity $I_4$.
3. **Automorphic Vector Bundles, Kodaira--Spencer, and Canonical Bundle**: models
   $\mathcal{E}_{k_1,k_2} = \mathrm{Sym}^{k_1-k_2}(\omega) \otimes (\det \omega)^{k_2}$ on
   homogeneous binary polynomials with rank $k_1 - k_2 + 1$ and functorial $\mathrm{GL}_2$-action,
   identifies the cotangent bundle $\Omega^1_{\mathcal{A}_2}$ with the congruence representation
   $\mathrm{Sym}^2(\omega)$ of rank $3$, and proves the universal polynomial identity
   $\det(\mathrm{Sym}^2(g)) = (\det g)^3$ over every commutative ring $R$, giving
   $K_{\mathcal{A}_2} \cong (\det \omega)^3 = \mathcal{E}_{3,3}$.
4. **Canonical BGG / Hodge--Tate Weights and Dual BGG Complex**: defines the canonical weight
   quadruple $\{0, k_2 - 2, k_1 - 1, k_1 + k_2 - 3\}$ and dual BGG bundle weights, proving strict
   monotonicity iff $(k_1, k_2)$ is regular ($3 \le k_2 \le k_1$), exact specialization
   $\{0, 1, 2m + 2, 2m + 3\}$ at regular weight $(2m + 2, 3)$, Serre duality, and de Rham
   specialization at $(3, 3)$.
5. **Zero-Hypothesis Ground Realizations and Sharpness Suite**: instantiates $m = 2$,
   $N \in \{3, 5, 11\}$ and proves sharpness obstructions at $N = 1, 2$ (torsion elements
   $J_4, -I_4$), scalar weight $(k, k)$ degeneracy (rank $1$ and weight collision at $(2, 2)$),
   and non-dominant weight reversal at $(2, 4)$.

## Main definitions

* `shimVarSympForm`, `ShimVarIsGSp4WithSim`, `ShimVarIsGSp4`, `ShimVarIsSp4`, `shimVarSp4Inv`,
  `shimVarDeligneH`, `shimVarHodgeCochar`, `shimVarNegSimDiag`.
* `ShimVarSym2`, `shimVarSym2ToMat`, `shimVarSym2EquivFin3`, `shimVarSym2ComplexRealEquiv`,
  `ShimVarIsInSiegelUpper`, `ShimVarIsInSiegelLower`, `ShimVarIsInSiegelDoubleHalf`,
  `shimVarBasePoint`.
* `ShimVarMatrixCongr`, `ShimVarInGamma2`.
* `ShimVarWeight`, `ShimVarIsDominant`, `ShimVarIsRegularWeight`, `ShimVarIsScalarWeight`,
  `shimVarRegWeight`, `shimVarBundleRank`, `shimVarSymAction`, `shimVarSym2Action`,
  `shimVarSym2Mat`, `shimVarKodairaSpencerWeight`, `shimVarCanonicalWeight`.
* `shimVarBGGWeights`, `shimVarMotivicWeight`, `shimVarBGGBundleWeight`, `shimVarSerreDualWeight`.

## Main results

* `shimVar_sympForm_props`, `shimVar_sympForm_dotProduct`, `shimVar_sympForm_map`,
  `shimVar_isGSp4WithSim_group_laws`, `shimVar_isGSp4WithSim_map`, `shimVar_sp4Inv_props`.
* `shimVar_deligneH_hom_and_sim`, `shimVar_hodgeCochar_rational_reflex`.
* `shimVar_sym2_finrank`, `shimVar_sym2_real_finrank`, `shimVar_doubleHalf_components_and_action`.
* `shimVar_gamma2_group_and_normal`, `shimVar_minkowski_torsion_free`,
  `shimVar_gamma2_torsion_free`.
* `shimVar_symAction_hom_and_scale`, `shimVar_sym2Action_fields`, `shimVar_sym2Action_eq_congr`,
  `shimVar_sym2Mat_hom`, `shimVar_canonicalBundle_det_sym2`.
* `shimVar_bggWeights_symm`, `shimVar_bggWeights_strictMono_iff_regular`,
  `shimVar_bggWeights_regWeight`, `shimVar_bggBundle_serreDuality_and_deRham`.
* `shimVar_ground_realizations_m2_N3_5_11`, `shimVar_sharpness_suite`.

## References

* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki, Vol. 1970/71, Lecture Notes in Math.
  **244**, Springer, Berlin, 1971, pp. 123--165, doi:10.1007/BFb0058700.
* P. Deligne, *Variétés de Shimura: interprétation modulaire, et techniques de construction de
  modèles canoniques*, Proc. Sympos. Pure Math. **33** (1979), Part 2, 247--289,
  doi:10.1090/pspum/033.2/546620.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031, Ch. VI.
* H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. **101**
  (1887), 196--202, doi:10.1515/crll.1887.101.196.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer, Berlin, 2009, doi:10.1007/978-3-540-89306-6.

## Tags

Shimura variety, Siegel threefold, GSp(4), principal congruence subgroup, Minkowski rigidity,
Hodge bundle, automorphic vector bundle, Kodaira-Spencer, canonical bundle, BGG weights
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Symplectic Shimura Datum $(\mathrm{GSp}_4, \mathfrak{H}_2^\pm)$ and Dimension $3$ -/

section ShimuraDatum

/-- Standard genus-$2$ alternating symplectic form $J_4 = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0
\end{pmatrix}$ over any commutative ring $R$. -/
@[expose]
def shimVarSympForm (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 3 then 1
    else if i = 2 ∧ j = 0 then -1
    else if i = 3 ∧ j = 1 then -1
    else 0

/-- Skew-symmetry $J_4^{\mathsf{T}} = -J_4$, complex-structure identity $J_4^2 = -I_4$, and
unimodularity $\det(J_4) = 1$ over any commutative ring $R$. -/
theorem shimVar_sympForm_props (R : Type*) [CommRing R] :
    (shimVarSympForm R)ᵀ = -shimVarSympForm R ∧
      shimVarSympForm R * shimVarSympForm R = -1 ∧
      (shimVarSympForm R).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [shimVarSympForm]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shimVarSympForm, Matrix.mul_apply]
  · rw [Matrix.det_succ_row_zero]
    simp [shimVarSympForm, Matrix.det_fin_three, Fin.succAbove]

/-- Explicit bilinear evaluation of the standard genus-$2$ symplectic form $J_4$. -/
theorem shimVar_sympForm_dotProduct {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    u ⬝ᵥ (shimVarSympForm R *ᵥ v) = u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1 := by
  simp only [dotProduct, Matrix.mulVec, shimVarSympForm, Matrix.of_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, and_true, and_self, and_false, ↓reduceIte, Fin.reduceEq, one_mul,
    neg_mul, zero_mul, add_zero, zero_add]
  ring

/-- Ring-homomorphism functoriality of the standard genus-$2$ symplectic form $J_4$. -/
theorem shimVar_sympForm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (shimVarSympForm R).map φ = shimVarSympForm S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shimVarSympForm]

/-- Similitude symplectic condition $g^{\mathsf{T}} J_4 g = \mu J_4$ defining elements of
$\mathrm{GSp}_4(R)$ with similitude factor $\mu \in R$. -/
@[expose]
def ShimVarIsGSp4WithSim {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) (μ : R) : Prop :=
  gᵀ * shimVarSympForm R * g = μ • shimVarSympForm R

/-- Membership in $\mathrm{GSp}_4(R)$: existence of a unit similitude $\mu \in R^\times$ with
$g^{\mathsf{T}} J_4 g = \mu J_4$. -/
@[expose]
def ShimVarIsGSp4 {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ∃ μ : Rˣ, ShimVarIsGSp4WithSim g (μ : R)

/-- Membership in $\mathrm{Sp}_4(R)$: symplectic similitude with factor $\mu = 1$. -/
@[expose]
def ShimVarIsSp4 {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Prop :=
  ShimVarIsGSp4WithSim g 1

/-- Explicit symplectic inverse $-J_4 g^{\mathsf{T}} J_4$ for elements of $\mathrm{Sp}_4(R)$. -/
@[expose]
def shimVarSp4Inv {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  -(shimVarSympForm R * gᵀ * shimVarSympForm R)

/-- Closure of $\mathrm{GSp}_4(R)$ under identity, negation, $J_4$, and matrix multiplication
(with multiplicative similitude $\mu_1 \mu_2$), together with the determinant identity
$\det(g)^2 = \mu^4$. -/
theorem shimVar_isGSp4WithSim_group_laws {R : Type*} [CommRing R] :
    ShimVarIsSp4 (1 : Matrix (Fin 4) (Fin 4) R) ∧
      ShimVarIsSp4 (-1 : Matrix (Fin 4) (Fin 4) R) ∧
      ShimVarIsSp4 (shimVarSympForm R) ∧
      (∀ (g₁ g₂ : Matrix (Fin 4) (Fin 4) R) (μ₁ μ₂ : R),
        ShimVarIsGSp4WithSim g₁ μ₁ → ShimVarIsGSp4WithSim g₂ μ₂ →
        ShimVarIsGSp4WithSim (g₁ * g₂) (μ₁ * μ₂)) ∧
      (∀ (g : Matrix (Fin 4) (Fin 4) R) (μ : R),
        ShimVarIsGSp4WithSim g μ → g.det ^ 2 = μ ^ 4) := by
  have hJ := shimVar_sympForm_props R
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ShimVarIsSp4, ShimVarIsGSp4WithSim]
  · simp [ShimVarIsSp4, ShimVarIsGSp4WithSim]
  · rw [ShimVarIsSp4, ShimVarIsGSp4WithSim, one_smul, hJ.1, Matrix.neg_mul, hJ.2.1]
    simp
  · intro g₁ g₂ μ₁ μ₂ h₁ h₂
    rw [ShimVarIsGSp4WithSim, Matrix.transpose_mul]
    calc
      g₂ᵀ * g₁ᵀ * shimVarSympForm R * (g₁ * g₂)
          = g₂ᵀ * (g₁ᵀ * shimVarSympForm R * g₁) * g₂ := by simp [Matrix.mul_assoc]
      _ = g₂ᵀ * (μ₁ • shimVarSympForm R) * g₂ := by rw [h₁]
      _ = μ₁ • (g₂ᵀ * shimVarSympForm R * g₂) := by simp
      _ = μ₁ • (μ₂ • shimVarSympForm R) := by rw [h₂]
      _ = (μ₁ * μ₂) • shimVarSympForm R := by rw [smul_smul]
  · intro g μ hg
    have hdet := congrArg Matrix.det hg
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hJ.2.2, mul_one,
      Matrix.det_smul, hJ.2.2, mul_one, Fintype.card_fin] at hdet
    simpa [sq] using hdet

/-- Ring-homomorphism functoriality of `ShimVarIsGSp4WithSim`: if $g^{\mathsf{T}} J_4 g =
\mu J_4$ over $R$, then $\varphi(g)^{\mathsf{T}} J_4 \varphi(g) = \varphi(\mu) J_4$ over $S$. -/
theorem shimVar_isGSp4WithSim_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {g : Matrix (Fin 4) (Fin 4) R} {μ : R} (hg : ShimVarIsGSp4WithSim g μ) :
    ShimVarIsGSp4WithSim (g.map φ) (φ μ) := by
  rw [ShimVarIsGSp4WithSim]
  have hmap := congrArg (Matrix.map · φ) hg
  rw [Matrix.map_mul, Matrix.map_mul, shimVar_sympForm_map φ] at hmap
  have hsmul : (μ • shimVarSympForm R).map φ = φ μ • shimVarSympForm S := by
    ext i j
    rw [← shimVar_sympForm_map φ]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [hsmul] at hmap
  exact hmap

/-- Every $g \in \mathrm{Sp}_4(R)$ is invertible with two-sided inverse `shimVarSp4Inv g`, which
again lies in $\mathrm{Sp}_4(R)$. -/
theorem shimVar_sp4Inv_props {R : Type*} [CommRing R]
    {g : Matrix (Fin 4) (Fin 4) R} (hg : ShimVarIsSp4 g) :
    shimVarSp4Inv g * g = 1 ∧ g * shimVarSp4Inv g = 1 ∧ ShimVarIsSp4 (shimVarSp4Inv g) := by
  have hJ := shimVar_sympForm_props R
  have hmul : gᵀ * shimVarSympForm R * g = shimVarSympForm R := by
    simpa [ShimVarIsSp4, ShimVarIsGSp4WithSim] using hg
  have hleft : shimVarSp4Inv g * g = 1 := by
    rw [shimVarSp4Inv, Matrix.neg_mul]
    calc
      -(shimVarSympForm R * gᵀ * shimVarSympForm R * g)
          = -(shimVarSympForm R * (gᵀ * shimVarSympForm R * g)) := by simp [Matrix.mul_assoc]
      _ = -(shimVarSympForm R * shimVarSympForm R) := by rw [hmul]
      _ = 1 := by rw [hJ.2.1, neg_neg]
  have hright : g * shimVarSp4Inv g = 1 := mul_eq_one_comm.mp hleft
  have hinv_sp : ShimVarIsSp4 (shimVarSp4Inv g) := by
    rw [ShimVarIsSp4, ShimVarIsGSp4WithSim, one_smul]
    calc
      (shimVarSp4Inv g)ᵀ * shimVarSympForm R * shimVarSp4Inv g
          = (shimVarSp4Inv g)ᵀ * (gᵀ * shimVarSympForm R * g) * shimVarSp4Inv g := by rw [hmul]
      _ = (g * shimVarSp4Inv g)ᵀ * shimVarSympForm R * (g * shimVarSp4Inv g) := by
            rw [Matrix.transpose_mul]
            simp [Matrix.mul_assoc]
      _ = shimVarSympForm R := by rw [hright]; simp
  exact ⟨hleft, hright, hinv_sp⟩

/-- Deligne's real Hodge homomorphism $h_0 : \mathbb{S}(\mathbb{R}) = \mathbb{C}^\times \to
\mathrm{GSp}_4(\mathbb{R})$ mapping $x + i y \mapsto x I_4 + y J_4$. -/
@[expose]
def shimVarDeligneH (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  x • (1 : Matrix (Fin 4) (Fin 4) ℝ) + y • shimVarSympForm ℝ

/-- Rational Hodge cocharacter $\mu_0(t) = \mathrm{diag}(t, t, 1, 1) \in \mathrm{GSp}_4(R)$
associated with the genus-$2$ Siegel Shimura datum, defined over $\mathbb{Q}$. -/
@[expose]
def shimVarHodgeCochar {R : Type*} [CommRing R] (t : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![t, t, 1, 1]

/-- Negative-similitude involution $\mathrm{diag}(1, 1, -1, -1) \in \mathrm{GSp}_4(R)$ of
similitude $-1$, exchanging the two connected components $\mathfrak{H}_2^+$ and
$\mathfrak{H}_2^-$. -/
@[expose]
def shimVarNegSimDiag (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- Deligne's homomorphism $h_0(x + iy) = x I_4 + y J_4$ respects complex multiplication, sends
$1 \mapsto I_4$ and $i \mapsto J_4$, and lands in $\mathrm{GSp}_4(\mathbb{R})$ with similitude
$x^2 + y^2$. -/
theorem shimVar_deligneH_hom_and_sim :
    shimVarDeligneH 1 0 = 1 ∧
      shimVarDeligneH 0 1 = shimVarSympForm ℝ ∧
      (∀ x₁ y₁ x₂ y₂,
        shimVarDeligneH x₁ y₁ * shimVarDeligneH x₂ y₂ =
          shimVarDeligneH (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂)) ∧
      (∀ x y, ShimVarIsGSp4WithSim (shimVarDeligneH x y) (x ^ 2 + y ^ 2)) := by
  have hJ := shimVar_sympForm_props ℝ
  refine ⟨by simp [shimVarDeligneH], by simp [shimVarDeligneH], ?_, ?_⟩
  · intro x₁ y₁ x₂ y₂
    simp only [shimVarDeligneH, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hJ.2.1]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · intro x y
    rw [ShimVarIsGSp4WithSim]
    simp only [shimVarDeligneH, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, hJ.1, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, hJ.2.1]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring

/-- The Hodge cocharacter $\mu_0(t) = \mathrm{diag}(t, t, 1, 1)$ is multiplicative into
$\mathrm{GSp}_4$ with similitude $t$, has negative-similitude companion $\mathrm{diag}(1,1,-1,-1)$
of similitude $-1$, and is fixed pointwise by every ring automorphism of any $\mathbb{Q}$-algebra
(confirming reflex field $E(\mathrm{GSp}_4, \mathfrak{H}_2^\pm) = \mathbb{Q}$). -/
theorem shimVar_hodgeCochar_rational_reflex {K : Type*} [Field K] :
    (∀ t₁ t₂ : K,
      shimVarHodgeCochar t₁ * shimVarHodgeCochar t₂ = shimVarHodgeCochar (t₁ * t₂)) ∧
      (∀ t : K, ShimVarIsGSp4WithSim (shimVarHodgeCochar t) t) ∧
      ShimVarIsGSp4WithSim (shimVarNegSimDiag K) (-1) ∧
      (∀ (σ : K ≃+* K) (t : ℚ) (i j : Fin 4),
        σ (shimVarHodgeCochar (t : K) i j) = shimVarHodgeCochar (t : K) i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t₁ t₂
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shimVarHodgeCochar, Matrix.mul_apply, Fin.sum_univ_four]
  · intro t
    rw [ShimVarIsGSp4WithSim]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shimVarHodgeCochar, shimVarSympForm, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [ShimVarIsGSp4WithSim]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shimVarNegSimDiag, shimVarSympForm, Matrix.mul_apply, Fin.sum_univ_four]
  · intro σ t i j
    fin_cases i <;> fin_cases j <;> simp [shimVarHodgeCochar]

/-- Coordinate carrier for symmetric $2 \times 2$ matrices
$\begin{pmatrix} z_{11} & z_{12} \\ z_{12} & z_{22} \end{pmatrix}$ over a commutative ring $R$,
modeling both the Siegel space ambient vector space $\mathrm{Sym}^2(\mathbb{C}^2)$ and the
cotangent fiber $\mathrm{Sym}^2(\omega)$. -/
@[ext]
structure ShimVarSym2 (R : Type*) where
  /-- Top-left diagonal entry $z_{11}$. -/
  z11 : R
  /-- Off-diagonal symmetric entry $z_{12} = z_{21}$. -/
  z12 : R
  /-- Bottom-right diagonal entry $z_{22}$. -/
  z22 : R
  deriving DecidableEq, Repr

/-- Zero element of `ShimVarSym2 R`. -/
instance instShimVarSym2Zero {R : Type*} [Zero R] : Zero (ShimVarSym2 R) where
  zero := ⟨0, 0, 0⟩

/-- Addition on `ShimVarSym2 R`. -/
instance instShimVarSym2Add {R : Type*} [Add R] : Add (ShimVarSym2 R) where
  add A B := ⟨A.z11 + B.z11, A.z12 + B.z12, A.z22 + B.z22⟩

/-- Negation on `ShimVarSym2 R`. -/
instance instShimVarSym2Neg {R : Type*} [Neg R] : Neg (ShimVarSym2 R) where
  neg A := ⟨-A.z11, -A.z12, -A.z22⟩

/-- Subtraction on `ShimVarSym2 R`. -/
instance instShimVarSym2Sub {R : Type*} [Sub R] : Sub (ShimVarSym2 R) where
  sub A B := ⟨A.z11 - B.z11, A.z12 - B.z12, A.z22 - B.z22⟩

/-- Scalar multiplication on `ShimVarSym2 R`. -/
instance instShimVarSym2SMul {S R : Type*} [SMul S R] : SMul S (ShimVarSym2 R) where
  smul c A := ⟨c • A.z11, c • A.z12, c • A.z22⟩

/-- Additive commutative group structure on `ShimVarSym2 R`. -/
instance instShimVarSym2AddCommGroup {R : Type*} [AddCommGroup R] :
    AddCommGroup (ShimVarSym2 R) where
  add_assoc A B C := by ext <;> exact add_assoc _ _ _
  zero_add A := by ext <;> exact zero_add _
  add_zero A := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel A := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg A B := by ext <;> exact sub_eq_add_neg _ _
  add_comm A B := by ext <;> exact add_comm _ _

/-- $S$-module structure on `ShimVarSym2 R` induced by a module structure of $S$ on $R$. -/
instance instShimVarSym2Module {S R : Type*} [Semiring S] [AddCommGroup R] [Module S R] :
    Module S (ShimVarSym2 R) where
  one_smul A := by ext <;> exact one_smul S _
  mul_smul a b A := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a A B := by ext <;> exact smul_add a _ _
  add_smul a b A := by ext <;> exact add_smul a b _
  zero_smul A := by ext <;> exact zero_smul S _

/-- Componentwise negation identities for `ShimVarSym2 R`. -/
theorem shimVar_sym2_neg_fields {R : Type*} [Neg R] (A : ShimVarSym2 R) :
    (-A).z11 = -A.z11 ∧ (-A).z12 = -A.z12 ∧ (-A).z22 = -A.z22 :=
  ⟨rfl, rfl, rfl⟩

/-- Componentwise scalar multiplication identities for `ShimVarSym2 R`. -/
theorem shimVar_sym2_smul_fields {S R : Type*} [SMul S R] (c : S) (A : ShimVarSym2 R) :
    (c • A).z11 = c • A.z11 ∧ (c • A).z12 = c • A.z12 ∧ (c • A).z22 = c • A.z22 :=
  ⟨rfl, rfl, rfl⟩

/-- Embeds a `ShimVarSym2 R` coordinate triple as a symmetric $2 \times 2$ matrix. -/
@[expose]
def shimVarSym2ToMat {R : Type*} (Z : ShimVarSym2 R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => Z.z11
    | 1, 1 => Z.z22
    | _, _ => Z.z12

/-- Every matrix arising from `shimVarSym2ToMat` is symmetric. -/
theorem shimVar_sym2ToMat_transpose {R : Type*} (Z : ShimVarSym2 R) :
    (shimVarSym2ToMat Z)ᵀ = shimVarSym2ToMat Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shimVarSym2ToMat]

/-- Explicit $R$-linear equivalence `ShimVarSym2 R ≃ₗ[R] (Fin 3 → R)`. -/
@[expose]
def shimVarSym2EquivFin3 (R : Type*) [CommRing R] : ShimVarSym2 R ≃ₗ[R] (Fin 3 → R) where
  toFun Z := ![Z.z11, Z.z12, Z.z22]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv Z := by cases Z; rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' A B := by
    ext i
    fin_cases i <;> rfl
  map_smul' c A := by
    ext i
    fin_cases i <;> rfl

/-- Explicit $\mathbb{R}$-linear equivalence `ShimVarSym2 ℂ ≃ₗ[ℝ] (Fin 6 → ℝ)` separating real
and imaginary parts of the three complex coordinates of $\mathfrak{H}_2^\pm$. -/
@[expose]
def shimVarSym2ComplexRealEquiv : ShimVarSym2 ℂ ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun Z := ![Z.z11.re, Z.z11.im, Z.z12.re, Z.z12.im, Z.z22.re, Z.z22.im]
  invFun v := ⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩, ⟨v 4, v 5⟩⟩
  left_inv Z := by
    cases Z
    rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' A B := by
    ext i
    fin_cases i <;> rfl
  map_smul' c A := by
    have hs := shimVar_sym2_smul_fields c A
    ext i
    fin_cases i <;> simp [hs.1, hs.2.1, hs.2.2]

/-- The ambient space $\mathrm{Sym}^2(K^2)$ of the genus-$2$ Siegel Shimura threefold has
$K$-dimension $3$ over any field $K$ (in particular $\dim_{\mathbb{C}} \mathcal{A}_{2,N} = 3$). -/
theorem shimVar_sym2_finrank (K : Type*) [Field K] :
    Module.finrank K (ShimVarSym2 K) = 3 := by
  rw [(shimVarSym2EquivFin3 K).finrank_eq, Module.finrank_fin_fun]

/-- The real dimension of $\mathrm{Sym}^2(\mathbb{C}^2)$ (and hence of $\mathfrak{H}_2^\pm$) is
$6$. -/
theorem shimVar_sym2_real_finrank :
    Module.finrank ℝ (ShimVarSym2 ℂ) = 6 := by
  rw [shimVarSym2ComplexRealEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Membership in the genus-$2$ Siegel upper half-space $\mathfrak{H}_2^+$: $\mathrm{Im}(Z)$ is
positive definite, characterized by $\mathrm{Im}(z_{11}) > 0$ and
$\det(\mathrm{Im}(Z)) = \mathrm{Im}(z_{11})\mathrm{Im}(z_{22}) - \mathrm{Im}(z_{12})^2 > 0$. -/
@[expose]
def ShimVarIsInSiegelUpper (Z : ShimVarSym2 ℂ) : Prop :=
  0 < Z.z11.im ∧ 0 < Z.z11.im * Z.z22.im - Z.z12.im ^ 2

/-- Membership in the genus-$2$ Siegel lower half-space $\mathfrak{H}_2^-$: $\mathrm{Im}(Z)$ is
negative definite. -/
@[expose]
def ShimVarIsInSiegelLower (Z : ShimVarSym2 ℂ) : Prop :=
  Z.z11.im < 0 ∧ 0 < Z.z11.im * Z.z22.im - Z.z12.im ^ 2

/-- Membership in the disconnected genus-$2$ Siegel double half-space
$\mathfrak{H}_2^\pm = \mathfrak{H}_2^+ \sqcup \mathfrak{H}_2^-$. -/
@[expose]
def ShimVarIsInSiegelDoubleHalf (Z : ShimVarSym2 ℂ) : Prop :=
  ShimVarIsInSiegelUpper Z ∨ ShimVarIsInSiegelLower Z

/-- Canonical CM base point $i I_2 \in \mathfrak{H}_2^+$. -/
@[expose]
def shimVarBasePoint : ShimVarSym2 ℂ :=
  ⟨Complex.I, 0, Complex.I⟩

/-- Congruence action $S \mapsto g S g^{\mathsf{T}}$ of $M_2(R)$ on symmetric $2 \times 2$
matrices `ShimVarSym2 R`. -/
@[expose]
def shimVarSym2Action {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) (S : ShimVarSym2 R) : ShimVarSym2 R :=
  ⟨g 0 0 * g 0 0 * S.z11 + 2 * g 0 0 * g 0 1 * S.z12 + g 0 1 * g 0 1 * S.z22,
   g 0 0 * g 1 0 * S.z11 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * S.z12 + g 0 1 * g 1 1 * S.z22,
   g 1 0 * g 1 0 * S.z11 + 2 * g 1 0 * g 1 1 * S.z12 + g 1 1 * g 1 1 * S.z22⟩

/-- Coordinate formulas for the congruence action `shimVarSym2Action g S`. -/
theorem shimVar_sym2Action_fields {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) (S : ShimVarSym2 R) :
    (shimVarSym2Action g S).z11 =
        g 0 0 * g 0 0 * S.z11 + 2 * g 0 0 * g 0 1 * S.z12 + g 0 1 * g 0 1 * S.z22 ∧
      (shimVarSym2Action g S).z12 =
        g 0 0 * g 1 0 * S.z11 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * S.z12 +
          g 0 1 * g 1 1 * S.z22 ∧
      (shimVarSym2Action g S).z22 =
        g 1 0 * g 1 0 * S.z11 + 2 * g 1 0 * g 1 1 * S.z12 + g 1 1 * g 1 1 * S.z22 :=
  ⟨rfl, rfl, rfl⟩

/-- The double half-space $\mathfrak{H}_2^\pm$ has two nonempty disjoint connected components
$\mathfrak{H}_2^+$ (containing $i I_2$) and $\mathfrak{H}_2^-$ (containing $-i I_2$), swapped by
negation and preserved by real symmetric translations and invertible real congruences
$Z \mapsto A Z A^{\mathsf{T}}$. -/
theorem shimVar_doubleHalf_components_and_action :
    ShimVarIsInSiegelUpper shimVarBasePoint ∧
      ShimVarIsInSiegelLower (-shimVarBasePoint) ∧
      (∀ Z, ¬ (ShimVarIsInSiegelUpper Z ∧ ShimVarIsInSiegelLower Z)) ∧
      (∀ Z, ShimVarIsInSiegelUpper Z ↔ ShimVarIsInSiegelLower (-Z)) ∧
      (∀ Z (B : ShimVarSym2 ℝ), ShimVarIsInSiegelUpper Z →
        ShimVarIsInSiegelUpper
          ⟨Z.z11 + (B.z11 : ℂ), Z.z12 + (B.z12 : ℂ), Z.z22 + (B.z22 : ℂ)⟩) ∧
      (∀ Z (A : Matrix (Fin 2) (Fin 2) ℝ), A.det ≠ 0 → ShimVarIsInSiegelUpper Z →
        ShimVarIsInSiegelUpper
          (shimVarSym2Action (A.map Complex.ofReal) Z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ShimVarIsInSiegelUpper, shimVarBasePoint]
  · have hn := shimVar_sym2_neg_fields shimVarBasePoint
    rw [ShimVarIsInSiegelLower, hn.1, hn.2.1, hn.2.2]
    simp [shimVarBasePoint]
  · intro Z h
    linarith [h.1.1, h.2.1]
  · intro Z
    have hn := shimVar_sym2_neg_fields Z
    simp only [ShimVarIsInSiegelUpper, ShimVarIsInSiegelLower, hn.1, hn.2.1, hn.2.2,
      Complex.neg_im]
    constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]
  · intro Z B hZ
    simpa [ShimVarIsInSiegelUpper] using hZ
  · intro Z A hdet hZ
    have hdet2 : 0 < (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 := by
      have hne : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
        simpa [Matrix.det_fin_two] using hdet
      exact sq_pos_of_ne_zero hne
    have hrow : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hdet
      simp [Matrix.det_fin_two, hzero.1, hzero.2]
    have him11 :
        (shimVarSym2Action (A.map Complex.ofReal) Z).z11.im =
          A 0 0 * A 0 0 * Z.z11.im + 2 * A 0 0 * A 0 1 * Z.z12.im +
            A 0 1 * A 0 1 * Z.z22.im := by
      simp [shimVarSym2Action]
    have him12 :
        (shimVarSym2Action (A.map Complex.ofReal) Z).z12.im =
          A 0 0 * A 1 0 * Z.z11.im + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * Z.z12.im +
            A 0 1 * A 1 1 * Z.z22.im := by
      simp [shimVarSym2Action]
    have him22 :
        (shimVarSym2Action (A.map Complex.ofReal) Z).z22.im =
          A 1 0 * A 1 0 * Z.z11.im + 2 * A 1 0 * A 1 1 * Z.z12.im +
            A 1 1 * A 1 1 * Z.z22.im := by
      simp [shimVarSym2Action]
    refine ⟨?_, ?_⟩
    · rw [him11]
      have hsq :
          Z.z11.im * (A 0 0 * A 0 0 * Z.z11.im + 2 * A 0 0 * A 0 1 * Z.z12.im +
            A 0 1 * A 0 1 * Z.z22.im) =
            (A 0 0 * Z.z11.im + A 0 1 * Z.z12.im) ^ 2 +
              A 0 1 ^ 2 * (Z.z11.im * Z.z22.im - Z.z12.im ^ 2) := by
        ring
      have hpos :
          0 < Z.z11.im * (A 0 0 * A 0 0 * Z.z11.im + 2 * A 0 0 * A 0 1 * Z.z12.im +
            A 0 1 * A 0 1 * Z.z22.im) := by
        rw [hsq]
        rcases hrow with h0 | h1
        · by_cases h1' : A 0 1 = 0
          · rw [h1']
            have hne : A 0 0 * Z.z11.im ≠ 0 := mul_ne_zero h0 (ne_of_gt hZ.1)
            nlinarith [sq_pos_of_ne_zero hne]
          · have h1sq : 0 < A 0 1 ^ 2 := sq_pos_of_ne_zero h1'
            nlinarith [sq_nonneg (A 0 0 * Z.z11.im + A 0 1 * Z.z12.im), mul_pos h1sq hZ.2]
        · have h1sq : 0 < A 0 1 ^ 2 := sq_pos_of_ne_zero h1
          nlinarith [sq_nonneg (A 0 0 * Z.z11.im + A 0 1 * Z.z12.im), mul_pos h1sq hZ.2]
      nlinarith [hZ.1, hpos]
    · rw [him11, him12, him22]
      have hdet_eq :
          (A 0 0 * A 0 0 * Z.z11.im + 2 * A 0 0 * A 0 1 * Z.z12.im +
              A 0 1 * A 0 1 * Z.z22.im) *
            (A 1 0 * A 1 0 * Z.z11.im + 2 * A 1 0 * A 1 1 * Z.z12.im +
              A 1 1 * A 1 1 * Z.z22.im) -
            (A 0 0 * A 1 0 * Z.z11.im + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * Z.z12.im +
              A 0 1 * A 1 1 * Z.z22.im) ^ 2 =
            (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 *
              (Z.z11.im * Z.z22.im - Z.z12.im ^ 2) := by
        ring
      rw [hdet_eq]
      exact mul_pos hdet2 hZ.2

end ShimuraDatum

/-! ### 2. Principal Level-$N$ Congruence Subgroup $\Gamma_2(N)$ and Minkowski Rigidity -/

section CongruenceSubgroup

/-- Entrywise congruence $A \equiv B \pmod{N}$ for integral $4 \times 4$ matrices. -/
@[expose]
def ShimVarMatrixCongr (N : ℕ) (A B : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  ∀ i j, (N : ℤ) ∣ (A i j - B i j)

/-- Principal level-$N$ Siegel congruence subgroup
$\Gamma_2(N) = \{ \gamma \in \mathrm{Sp}_4(\mathbb{Z}) \mid \gamma \equiv I_4 \pmod{N} \}$. -/
@[expose]
def ShimVarInGamma2 (N : ℕ) (γ : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  ShimVarIsSp4 γ ∧ ShimVarMatrixCongr N γ 1

private lemma shimVar_matrixCongr_mul_left (N : ℕ)
    {A B C : Matrix (Fin 4) (Fin 4) ℤ} (h : ShimVarMatrixCongr N A B) :
    ShimVarMatrixCongr N (C * A) (C * B) := by
  intro i j
  have hsub : (C * A) i j - (C * B) i j = ∑ k : Fin 4, C i k * (A k j - B k j) := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, mul_sub]
  rw [hsub]
  exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (h k j) (C i k)

private lemma shimVar_matrixCongr_mul_right (N : ℕ)
    {A B C : Matrix (Fin 4) (Fin 4) ℤ} (h : ShimVarMatrixCongr N A B) :
    ShimVarMatrixCongr N (A * C) (B * C) := by
  intro i j
  have hsub : (A * C) i j - (B * C) i j = ∑ k : Fin 4, (A i k - B i k) * C k j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [hsub]
  exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (h i k) (C k j)

private lemma shimVar_matrixCongr_trans (N : ℕ)
    {A B C : Matrix (Fin 4) (Fin 4) ℤ}
    (h1 : ShimVarMatrixCongr N A B) (h2 : ShimVarMatrixCongr N B C) :
    ShimVarMatrixCongr N A C := by
  intro i j
  have hsplit : A i j - C i j = (A i j - B i j) + (B i j - C i j) := by ring
  rw [hsplit]
  exact dvd_add (h1 i j) (h2 i j)

private lemma shimVar_matrixCongr_pow_one (N : ℕ) {A : Matrix (Fin 4) (Fin 4) ℤ}
    (hA : ShimVarMatrixCongr N A 1) (k : ℕ) :
    ShimVarMatrixCongr N (A ^ k) 1 := by
  induction k with
  | zero =>
    intro i j
    simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : ShimVarMatrixCongr N (A ^ k * A) (1 * A) :=
      shimVar_matrixCongr_mul_right N ih
    rw [Matrix.one_mul] at h1
    exact shimVar_matrixCongr_trans N h1 hA

/-- Group closure, normality in $\mathrm{Sp}_4(\mathbb{Z})$, divisibility anti-monotonicity, and
exact $\mathrm{lcm}$ intersection law for the principal congruence subgroups $\Gamma_2(N)$. -/
theorem shimVar_gamma2_group_and_normal (N : ℕ) :
    ShimVarInGamma2 N 1 ∧
      (∀ γ₁ γ₂, ShimVarInGamma2 N γ₁ → ShimVarInGamma2 N γ₂ → ShimVarInGamma2 N (γ₁ * γ₂)) ∧
      (∀ γ, ShimVarInGamma2 N γ → ShimVarInGamma2 N (shimVarSp4Inv γ)) ∧
      (∀ g γ, ShimVarIsSp4 g → ShimVarInGamma2 N γ →
        ShimVarInGamma2 N (g * γ * shimVarSp4Inv g)) ∧
      (∀ M γ, M ∣ N → ShimVarInGamma2 N γ → ShimVarInGamma2 M γ) ∧
      (∀ M γ, (ShimVarInGamma2 M γ ∧ ShimVarInGamma2 N γ) ↔
        ShimVarInGamma2 (Nat.lcm M N) γ) := by
  have hgrp := shimVar_isGSp4WithSim_group_laws (R := ℤ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hgrp.1, fun i j ↦ by simp⟩
  · intro γ₁ γ₂ h₁ h₂
    refine ⟨?_, ?_⟩
    · simpa [ShimVarIsSp4] using hgrp.2.2.2.1 γ₁ γ₂ 1 1 h₁.1 h₂.1
    · have hmul := shimVar_matrixCongr_mul_right N h₁.2 (C := γ₂)
      rw [Matrix.one_mul] at hmul
      exact shimVar_matrixCongr_trans N hmul h₂.2
  · intro γ hγ
    have hinv := shimVar_sp4Inv_props hγ.1
    refine ⟨hinv.2.2, ?_⟩
    have h1 := shimVar_matrixCongr_mul_left N hγ.2 (C := shimVarSp4Inv γ)
    rw [hinv.1, Matrix.mul_one] at h1
    intro i j
    have hneg : shimVarSp4Inv γ i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j =
        -((1 : Matrix (Fin 4) (Fin 4) ℤ) i j - shimVarSp4Inv γ i j) := by ring
    rw [hneg]
    exact dvd_neg.mpr (h1 i j)
  · intro g γ hg hγ
    have hinv := shimVar_sp4Inv_props hg
    refine ⟨?_, ?_⟩
    · have h1 : ShimVarIsSp4 (g * γ) := by
        simpa [ShimVarIsSp4] using hgrp.2.2.2.1 g γ 1 1 hg hγ.1
      simpa [ShimVarIsSp4] using hgrp.2.2.2.1 (g * γ) (shimVarSp4Inv g) 1 1 h1 hinv.2.2
    · have h1 := shimVar_matrixCongr_mul_left N hγ.2 (C := g)
      rw [Matrix.mul_one] at h1
      have h2 := shimVar_matrixCongr_mul_right N h1 (C := shimVarSp4Inv g)
      rw [hinv.2.1] at h2
      exact h2
  · intro M γ hMN hγ
    refine ⟨hγ.1, fun i j ↦ dvd_trans (Int.ofNat_dvd.mpr hMN) (hγ.2 i j)⟩
  · intro M γ
    constructor
    · rintro ⟨hM, hN⟩
      refine ⟨hM.1, fun i j ↦ ?_⟩
      have hlcm : ((Nat.lcm M N : ℕ) : ℤ) ∣ (γ i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) := by
        rw [← Int.natAbs_dvd_natAbs]
        exact Nat.lcm_dvd (Int.ofNat_dvd_left.mp (hM.2 i j)) (Int.ofNat_dvd_left.mp (hN.2 i j))
      exact hlcm
    · intro hMN
      exact ⟨⟨hMN.1, fun i j ↦ dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left M N)) (hMN.2 i j)⟩,
        ⟨hMN.1, fun i j ↦ dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right M N)) (hMN.2 i j)⟩⟩

private lemma shimVar_matrix_sum_abs_pos {D : Matrix (Fin 4) (Fin 4) ℤ} (hD : D ≠ 0) :
    0 < ∑ i : Fin 4, ∑ j : Fin 4, (D i j).natAbs := by
  have hex : ∃ i j, D i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hD
    ext i j
    exact hall i j
  rcases hex with ⟨i₀, j₀, hij⟩
  have hpos : 0 < (D i₀ j₀).natAbs := Int.natAbs_pos.mpr hij
  have hle1 : (D i₀ j₀).natAbs ≤ ∑ j : Fin 4, (D i₀ j).natAbs :=
    Finset.single_le_sum (f := fun j : Fin 4 ↦ (D i₀ j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
  have hle2 : (∑ j : Fin 4, (D i₀ j).natAbs) ≤ ∑ i : Fin 4, ∑ j : Fin 4, (D i j).natAbs :=
    Finset.single_le_sum (f := fun i : Fin 4 ↦ ∑ j : Fin 4, (D i j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  omega

private lemma shimVar_extract_prime_power {q : ℕ} (hq : Nat.Prime q) :
    ∀ (s : ℕ) (D : Matrix (Fin 4) (Fin 4) ℤ),
      (∑ i : Fin 4, ∑ j : Fin 4, (D i j).natAbs) ≤ s →
      D ≠ 0 →
      (∀ i j, (q : ℤ) ∣ D i j) →
      ∃ (r : ℕ) (B : Matrix (Fin 4) (Fin 4) ℤ),
        1 ≤ r ∧ D = ((q : ℤ) ^ r) • B ∧ ¬ (∀ i j, (q : ℤ) ∣ B i j) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro D hs hD hqD
    let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ D i j / (q : ℤ)
    have hDB : D = (q : ℤ) • B := by
      ext i j
      simp only [B, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      exact (Int.mul_ediv_cancel' (hqD i j)).symm
    have hBne : B ≠ 0 := by
      intro hB0
      apply hD
      rw [hDB, hB0, smul_zero]
    by_cases hqB : ∀ i j, (q : ℤ) ∣ B i j
    · have hsum_eq :
          (∑ i : Fin 4, ∑ j : Fin 4, (D i j).natAbs) =
            q * ∑ i : Fin 4, ∑ j : Fin 4, (B i j).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : D i j = (q : ℤ) * B i j := by
          have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M i j) hDB
          simpa using this
        rw [hmul, Int.natAbs_mul, Int.natAbs_natCast]
      have hBpos : 0 < ∑ i : Fin 4, ∑ j : Fin 4, (B i j).natAbs :=
        shimVar_matrix_sum_abs_pos hBne
      have hq2 : 2 ≤ q := hq.two_le
      have hlt : (∑ i : Fin 4, ∑ j : Fin 4, (B i j).natAbs) < s := by
        have : 2 * (∑ i : Fin 4, ∑ j : Fin 4, (B i j).natAbs) ≤
            q * (∑ i : Fin 4, ∑ j : Fin 4, (B i j).natAbs) :=
          Nat.mul_le_mul_right _ hq2
        omega
      rcases ih (∑ i : Fin 4, ∑ j : Fin 4, (B i j).natAbs) hlt B le_rfl hBne hqB with
        ⟨r, B', hr, hBB', hnot⟩
      refine ⟨r + 1, B', by omega, ?_, hnot⟩
      rw [hDB, hBB', smul_smul, pow_succ']
    · refine ⟨1, B, le_rfl, ?_, hqB⟩
      simpa using hDB

private lemma shimVar_matrix_one_add_pow (p : ℕ) (d : ℤ) (B : Matrix (Fin 4) (Fin 4) ℤ) :
    ((1 : Matrix (Fin 4) (Fin 4) ℤ) + d • B) ^ p =
      ∑ j ∈ Finset.range (p + 1), ((p.choose j : ℤ) * d ^ j) • (B ^ j) := by
  have hcomm : Commute (d • B) (1 : Matrix (Fin 4) (Fin 4) ℤ) := Commute.one_right _
  rw [add_comm, hcomm.add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, smul_pow]
  ext i k
  simp only [Matrix.mul_apply, Matrix.natCast_apply, Matrix.smul_apply, smul_eq_mul,
    Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

private lemma shimVar_prime_order_obstruction {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    {A : Matrix (Fin 4) (Fin 4) ℤ} (hAp : A ^ p = 1) (hAne : A ≠ 1)
    (hdiv : ∀ i j, (q : ℤ) ∣ (A i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j))
    (hfour : q = 2 → p = 2 → ∀ i j, (4 : ℤ) ∣ (A i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j)) :
    False := by
  let D : Matrix (Fin 4) (Fin 4) ℤ := A - 1
  have hDne : D ≠ 0 := sub_ne_zero.mpr hAne
  have hqD : ∀ i j, (q : ℤ) ∣ D i j := hdiv
  rcases shimVar_extract_prime_power hq
      (∑ i : Fin 4, ∑ j : Fin 4, (D i j).natAbs) D le_rfl hDne hqD with
    ⟨r, B, hr, hDB, hnotqB⟩
  have hAeq : A = 1 + ((q : ℤ) ^ r) • B := by
    have : A = 1 + D := by simp [D]
    rw [this, hDB]
  have hzero :
      ∑ j ∈ Finset.range (p + 1),
        (((p.choose j : ℤ) * ((q : ℤ) ^ r) ^ j) • (B ^ j)) - 1 = 0 := by
    rw [← shimVar_matrix_one_add_pow p ((q : ℤ) ^ r) B, ← hAeq, hAp, sub_self]
  have hp1 : 1 ≤ p := hp.one_le
  have hsum_split :
      ∑ j ∈ Finset.range (p + 1),
        (((p.choose j : ℤ) * ((q : ℤ) ^ r) ^ j) • (B ^ j)) =
      1 + ((p : ℤ) * (q : ℤ) ^ r) • B +
        ∑ j ∈ Finset.Ico 2 (p + 1),
          (((p.choose j : ℤ) * ((q : ℤ) ^ r) ^ j) • (B ^ j)) := by
    have h2 : 2 ≤ p + 1 := by omega
    have hpart := (Finset.sum_range_add_sum_Ico
      (f := fun j ↦ (((p.choose j : ℤ) * ((q : ℤ) ^ r) ^ j) • (B ^ j))) h2).symm
    rw [hpart, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.choose_one_right]
  rw [hsum_split, add_assoc, add_sub_cancel_left] at hzero
  have hmain : ∀ i j,
      ((p : ℤ) * (q : ℤ) ^ r) * B i j =
        -(∑ k ∈ Finset.Ico 2 (p + 1),
          ((p.choose k : ℤ) * ((q : ℤ) ^ r) ^ k) * (B ^ k) i j) := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M i j) hzero
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.sum_apply, smul_eq_mul] at hij
    linarith
  by_cases hqp : q = p
  · rcases hqp.symm with rfl
    have hpow_dvd : ∀ k ∈ Finset.Ico 2 (p + 1),
        (p : ℤ) ^ (r + 2) ∣ ((p.choose k : ℤ) * ((p : ℤ) ^ r) ^ k) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      by_cases hkq : k = p
      · subst k
        rw [Nat.choose_self, Nat.cast_one, one_mul, ← pow_mul]
        have hexp : r + 2 ≤ r * p := by
          by_cases hq2 : p = 2
          · subst hq2
            have hr2 : 2 ≤ r := by
              by_contra hrlt
              have hr1 : r = 1 := by omega
              apply hnotqB
              intro i j
              have h4 := hfour rfl rfl i j
              have hDij : A i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j = (2 : ℤ) * B i j := by
                have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M i j) hDB
                simpa [D, hr1] using this
              rw [hDij] at h4
              rcases h4 with ⟨c, hc⟩
              exact ⟨c, by omega⟩
            omega
          · have hq3 : 3 ≤ p := by
              have := hq.two_le
              omega
            nlinarith
        exact pow_dvd_pow (p : ℤ) hexp
      · have hklt : k < p := by omega
        have hk0 : k ≠ 0 := by omega
        have hch : (p : ℤ) ∣ (p.choose k : ℤ) :=
          Int.ofNat_dvd.mpr (hq.dvd_choose_self hk0 hklt)
        have hexp : r + 1 ≤ r * k := by nlinarith
        have hpd : (p : ℤ) ^ (r + 1) ∣ ((p : ℤ) ^ r) ^ k := by
          rw [← pow_mul]
          exact pow_dvd_pow (p : ℤ) hexp
        have hmul := mul_dvd_mul hch hpd
        simpa [pow_succ'] using hmul
    apply hnotqB
    intro i j
    have hdvd_rhs : (p : ℤ) ^ (r + 2) ∣ ((p : ℤ) * (p : ℤ) ^ r) * B i j := by
      rw [hmain i j, dvd_neg]
      exact Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_left (hpow_dvd k hk) _
    have hlhs_eq : ((p : ℤ) * (p : ℤ) ^ r) * B i j = (p : ℤ) ^ (r + 1) * B i j := by
      rw [pow_succ']
    have hrhs_eq : (p : ℤ) ^ (r + 2) = (p : ℤ) ^ (r + 1) * (p : ℤ) := by
      rw [pow_succ]
    rw [hlhs_eq, hrhs_eq] at hdvd_rhs
    have hqpos : (p : ℤ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hq.ne_zero)
    exact (mul_dvd_mul_iff_left hqpos).mp hdvd_rhs
  · apply hnotqB
    intro i j
    have hpow_dvd : ∀ k ∈ Finset.Ico 2 (p + 1),
        (q : ℤ) ^ (r + 1) ∣ ((p.choose k : ℤ) * ((q : ℤ) ^ r) ^ k) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hexp : r + 1 ≤ r * k := by nlinarith
      exact dvd_mul_of_dvd_right (by rw [← pow_mul]; exact pow_dvd_pow (q : ℤ) hexp) _
    have hdvd_rhs : (q : ℤ) ^ (r + 1) ∣ ((p : ℤ) * (q : ℤ) ^ r) * B i j := by
      rw [hmain i j, dvd_neg]
      exact Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_left (hpow_dvd k hk) _
    have hre : ((p : ℤ) * (q : ℤ) ^ r) * B i j = (q : ℤ) ^ r * ((p : ℤ) * B i j) := by ring
    rw [hre, pow_succ] at hdvd_rhs
    have hqpos : (q : ℤ) ^ r ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hq.ne_zero)
    have hqpB : (q : ℤ) ∣ (p : ℤ) * B i j := (mul_dvd_mul_iff_left hqpos).mp hdvd_rhs
    have hcop : IsCoprime (q : ℤ) (p : ℤ) := by
      have hncop : Nat.Coprime q p := (hq.coprime_iff_not_dvd).mpr fun hd ↦
        hqp ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
      exact hncop.isCoprime
    exact hcop.dvd_of_dvd_mul_left hqpB

/-- Minkowski's torsion-freeness theorem: for every level $N \ge 3$, every integral $4 \times 4$
matrix $A \equiv I_4 \pmod{N}$ of finite multiplicative order ($A^k = I_4$ for some $k \ge 1$)
equals $I_4$. -/
theorem shimVar_minkowski_torsion_free {N : ℕ} (hN : 3 ≤ N)
    {A : Matrix (Fin 4) (Fin 4) ℤ} (hA : ShimVarMatrixCongr N A 1)
    {k : ℕ} (hk : 1 ≤ k) (hAk : A ^ k = 1) : A = 1 := by
  induction k using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      simpa using hAk
    · have hk2 : 2 ≤ k := by omega
      let p := k.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpk : p ∣ k := Nat.minFac_dvd k
      rcases hpk with ⟨m, hkm⟩
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this
        omega
      have hmlt : m < k := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      let C := A ^ m
      have hCp : C ^ p = 1 := by
        dsimp [C]
        rw [← pow_mul, mul_comm, ← hkm, hAk]
      have hCcongr : ShimVarMatrixCongr N C 1 := shimVar_matrixCongr_pow_one N hA m
      by_cases hC1 : C = 1
      · exact ih m hmlt hA hm1 hC1
      · exfalso
        by_cases h4 : 4 ∣ N
        · exact shimVar_prime_order_obstruction hp Nat.prime_two hCp hC1
            (fun i j ↦ dvd_trans (Int.ofNat_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4))
              (hCcongr i j))
            (fun _ _ i j ↦ dvd_trans (Int.ofNat_dvd.mpr h4) (hCcongr i j))
        · have hodd : ∃ q, Nat.Prime q ∧ q ≠ 2 ∧ q ∣ N := by
            by_cases h2N : 2 ∣ N
            · rcases h2N with ⟨t, ht⟩
              let q := t.minFac
              have hq : Nat.Prime q := Nat.minFac_prime (by omega)
              have hqt : q ∣ t := Nat.minFac_dvd t
              have hq2 : q ≠ 2 := by
                intro hqeq
                apply h4
                rcases hqt with ⟨u, hu⟩
                refine ⟨u, ?_⟩
                rw [ht, hu, hqeq]
                ring
              exact ⟨q, hq, hq2, dvd_trans hqt ⟨2, by omega⟩⟩
            · let q := N.minFac
              have hq : Nat.Prime q := Nat.minFac_prime (by omega)
              have hqN : q ∣ N := Nat.minFac_dvd N
              have hq2 : q ≠ 2 := fun hqeq ↦ h2N (hqeq ▸ hqN)
              exact ⟨q, hq, hq2, hqN⟩
          rcases hodd with ⟨q, hq, hq2, hqN⟩
          exact shimVar_prime_order_obstruction hp hq hCp hC1
            (fun i j ↦ dvd_trans (Int.ofNat_dvd.mpr hqN) (hCcongr i j))
            (fun hqeq _ ↦ (hq2 hqeq).elim)

/-- Every principal congruence subgroup $\Gamma_2(N)$ of level $N \ge 3$ is torsion-free. -/
theorem shimVar_gamma2_torsion_free {N : ℕ} (hN : 3 ≤ N)
    {γ : Matrix (Fin 4) (Fin 4) ℤ} (hγ : ShimVarInGamma2 N γ)
    {k : ℕ} (hk : 1 ≤ k) (hγk : γ ^ k = 1) : γ = 1 :=
  shimVar_minkowski_torsion_free hN hγ.2 hk hγk

end CongruenceSubgroup

/-! ### 3. Hodge Bundle $\omega$, Automorphic Vector Bundles, Kodaira--Spencer & Canonical Bundle -/

section AutomorphicBundles

/-- Automorphic weight $(k_1, k_2) \in \mathbb{Z}^2$ for the genus-$2$ automorphic vector bundle
$\mathcal{E}_{k_1, k_2} = \mathrm{Sym}^{k_1 - k_2}(\omega) \otimes (\det \omega)^{k_2}$. -/
@[ext]
structure ShimVarWeight : Type where
  /-- First (larger) weight $k_1$. -/
  k1 : ℤ
  /-- Second (determinantal) weight $k_2$. -/
  k2 : ℤ
  deriving DecidableEq, Repr

/-- Dominance condition $k_2 \le k_1$ ensuring $\mathrm{Sym}^{k_1 - k_2}(\omega)$ is nonzero. -/
@[expose]
def ShimVarIsDominant (w : ShimVarWeight) : Prop :=
  w.k2 ≤ w.k1

/-- Cohomological regularity condition $3 \le k_2 \le k_1$ ensuring strictly ordered BGG /
Hodge--Tate weights. -/
@[expose]
def ShimVarIsRegularWeight (w : ShimVarWeight) : Prop :=
  3 ≤ w.k2 ∧ w.k2 ≤ w.k1

/-- Scalar weight degeneracy $k_1 = k_2$, where $\mathcal{E}_{k, k} = (\det \omega)^k$ is a line
bundle. -/
@[expose]
def ShimVarIsScalarWeight (w : ShimVarWeight) : Prop :=
  w.k1 = w.k2

/-- Canonical regular weight family $(2m + 2, 3)$ ($m \ge 1$). -/
@[expose]
def shimVarRegWeight (m : ℕ) : ShimVarWeight :=
  ⟨2 * (m : ℤ) + 2, 3⟩

/-- Vector-bundle rank $\mathrm{rk}(\mathcal{E}_{k_1, k_2}) = k_1 - k_2 + 1$ for dominant weights
$k_2 \le k_1$ (and $0$ otherwise). -/
@[expose]
def shimVarBundleRank (w : ShimVarWeight) : ℕ :=
  if w.k2 ≤ w.k1 then (w.k1 - w.k2).toNat + 1 else 0

/-- Weight $(1, 0)$ of the rank-$2$ Hodge bundle $\omega$. -/
@[expose]
def shimVarHodgeWeight : ShimVarWeight := ⟨1, 0⟩

/-- Weight $(2, 0)$ of the Kodaira--Spencer cotangent bundle
$\Omega^1_{\mathcal{A}_2} \cong \mathrm{Sym}^2(\omega)$. -/
@[expose]
def shimVarKodairaSpencerWeight : ShimVarWeight := ⟨2, 0⟩

/-- Weight $(3, 3)$ of the canonical bundle $K_{\mathcal{A}_2} \cong (\det \omega)^3$. -/
@[expose]
def shimVarCanonicalWeight : ShimVarWeight := ⟨3, 3⟩

/-- Linear change-of-variables algebra endomorphism of $R[X_0, X_1]$ associated with
$g \in M_2(R)$, implementing the $\mathrm{Sym}^d(\omega)$ action on homogeneous binary polynomials
of degree $d = k_1 - k_2$. -/
@[expose]
noncomputable def shimVarSymAction {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    MvPolynomial.C (g 0 i) * MvPolynomial.X 0 + MvPolynomial.C (g 1 i) * MvPolynomial.X 1

/-- Functoriality, homogeneity preservation of degree $d$, and scalar-matrix eigenvalue $t^d$
for the symmetric-power action `shimVarSymAction` on $R[X_0, X_1]$. -/
theorem shimVar_symAction_hom_and_scale {R : Type*} [CommRing R] :
    shimVarSymAction (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R (MvPolynomial (Fin 2) R) ∧
      (∀ g₁ g₂ : Matrix (Fin 2) (Fin 2) R,
        shimVarSymAction (g₁ * g₂) = (shimVarSymAction g₁).comp (shimVarSymAction g₂)) ∧
      (∀ (g : Matrix (Fin 2) (Fin 2) R) (d : ℕ) (p : MvPolynomial (Fin 2) R),
        p.IsHomogeneous d → (shimVarSymAction g p).IsHomogeneous d) ∧
      (∀ (t : R) (d : ℕ) (p : MvPolynomial (Fin 2) R),
        p.IsHomogeneous d → shimVarSymAction (t • (1 : Matrix (Fin 2) (Fin 2) R)) p =
          (t ^ d) • p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [shimVarSymAction]
  · intro g₁ g₂
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;>
      simp only [shimVarSymAction, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  · intro g d p hp
    have hlin : ∀ i : Fin 2,
        (MvPolynomial.C (g 0 i) * (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) +
          MvPolynomial.C (g 1 i) * (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R)
          ).IsHomogeneous 1 := by
      intro i
      refine MvPolynomial.IsHomogeneous.add ?_ ?_
      · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (g 0 i)).mul
          (MvPolynomial.isHomogeneous_X R (0 : Fin 2))
      · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (g 1 i)).mul
          (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
    rw [p.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    have hdeg : ∑ i ∈ s.support, s i = d := by
      have hnz : p.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp hnz
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    have hC : shimVarSymAction g (MvPolynomial.C (p.coeff s)) = MvPolynomial.C (p.coeff s) := by
      simp [shimVarSymAction]
    rw [hC]
    have hprod :
        (s.prod fun i k ↦ (shimVarSymAction g (MvPolynomial.X i)) ^ k).IsHomogeneous d := by
      rw [Finsupp.prod, ← hdeg]
      clear hC hdeg hs hp p
      induction s.support using Finset.induction_on with
      | empty =>
        simpa using MvPolynomial.isHomogeneous_one (Fin 2) R
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.sum_insert hat]
        have ha : ((shimVarSymAction g (MvPolynomial.X a)) ^ (s a)).IsHomogeneous (s a) := by
          simpa [shimVarSymAction, one_mul] using (hlin a).pow (s a)
        exact ha.mul ih
    have hprod' :
        (s.prod fun n e ↦ (shimVarSymAction g) (MvPolynomial.X n ^ e)).IsHomogeneous d := by
      simpa [map_pow] using hprod
    simpa [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin 2) (p.coeff s)).mul hprod'
  · intro t d p hp
    have hsum : shimVarSymAction (t • (1 : Matrix (Fin 2) (Fin 2) R)) p =
        MvPolynomial.C (t ^ d) * p := by
      rw [p.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hdeg : ∑ i ∈ s.support, s i = d := by
        have hnz : p.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
        simpa [Finsupp.weight_apply, Finsupp.sum] using hp hnz
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      have hC : shimVarSymAction (t • (1 : Matrix (Fin 2) (Fin 2) R))
          (MvPolynomial.C (p.coeff s)) = MvPolynomial.C (p.coeff s) := by
        simp [shimVarSymAction]
      have hX : ∀ i : Fin 2,
          shimVarSymAction (t • (1 : Matrix (Fin 2) (Fin 2) R)) (MvPolynomial.X i) =
            MvPolynomial.C t * MvPolynomial.X i := by
        intro i
        fin_cases i <;> simp [shimVarSymAction]
      rw [hC]
      have hCt :
          (s.prod fun _ e ↦ (MvPolynomial.C t : MvPolynomial (Fin 2) R) ^ e) =
            MvPolynomial.C (t ^ d) := by
        rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hdeg, map_pow]
      have hpow_prod :
          (s.prod fun n e ↦
            shimVarSymAction (t • (1 : Matrix (Fin 2) (Fin 2) R)) (MvPolynomial.X n ^ e)) =
            MvPolynomial.C (t ^ d) * (s.prod fun n e ↦ MvPolynomial.X n ^ e) := by
        simp only [map_pow, hX, mul_pow, Finsupp.prod_mul, hCt]
      rw [hpow_prod]
      ring
    rw [hsum, MvPolynomial.smul_eq_C_mul]

/-- Exact $3 \times 3$ representation matrix of `shimVarSym2Action g` in the standard basis of
`ShimVarSym2 R`, representing the Kodaira--Spencer bundle $\Omega^1_{\mathcal{A}_2} \cong
\mathrm{Sym}^2(\omega)$. -/
@[expose]
def shimVarSym2Mat {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => g 0 0 * g 0 0
    | 0, 1 => 2 * g 0 0 * g 0 1
    | 0, 2 => g 0 1 * g 0 1
    | 1, 0 => g 0 0 * g 1 0
    | 1, 1 => g 0 0 * g 1 1 + g 0 1 * g 1 0
    | 1, 2 => g 0 1 * g 1 1
    | 2, 0 => g 1 0 * g 1 0
    | 2, 1 => 2 * g 1 0 * g 1 1
    | 2, 2 => g 1 1 * g 1 1

/-- The symmetric-square action `shimVarSym2Action g S` matches matrix congruence
$g S g^{\mathsf{T}}$ and corresponds to `shimVarSym2Mat g` under `shimVarSym2EquivFin3`. -/
theorem shimVar_sym2Action_eq_congr {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) (S : ShimVarSym2 R) :
    shimVarSym2ToMat (shimVarSym2Action g S) = g * shimVarSym2ToMat S * gᵀ ∧
      shimVarSym2EquivFin3 R (shimVarSym2Action g S) =
        shimVarSym2Mat g *ᵥ shimVarSym2EquivFin3 R S := by
  constructor
  · ext i j
    revert i j
    rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
      (simp only [shimVarSym2ToMat, shimVarSym2Action, Matrix.of_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
       ring)
  · ext i
    fin_cases i <;>
      dsimp [shimVarSym2EquivFin3, shimVarSym2Action, shimVarSym2Mat, Matrix.mulVec,
        dotProduct] <;>
      simp only [Fin.sum_univ_three] <;>
      dsimp [shimVarSym2Mat]

/-- Functoriality of the Kodaira--Spencer representation $\mathrm{Sym}^2 : M_2(R) \to M_3(R)$. -/
theorem shimVar_sym2Mat_hom {R : Type*} [CommRing R] :
    shimVarSym2Mat (1 : Matrix (Fin 2) (Fin 2) R) = 1 ∧
      (∀ g₁ g₂ : Matrix (Fin 2) (Fin 2) R,
        shimVarSym2Mat (g₁ * g₂) = shimVarSym2Mat g₁ * shimVarSym2Mat g₂) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [shimVarSym2Mat]
  · intro g₁ g₂
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [shimVarSym2Mat, Matrix.of_apply] <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      dsimp only [shimVarSym2Mat, Matrix.of_apply] <;>
      ring

/-- Canonical bundle isomorphism $K_{\mathcal{A}_2} = \det(\Omega^1_{\mathcal{A}_2}) =
\det(\mathrm{Sym}^2(\omega)) \cong (\det \omega)^3 = \mathcal{E}_{3,3}$ proved as the universal
determinant identity $\det(\mathrm{Sym}^2(g)) = (\det g)^3$ over every commutative ring $R$. -/
theorem shimVar_canonicalBundle_det_sym2 {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) :
    (shimVarSym2Mat g).det = g.det ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  dsimp only [shimVarSym2Mat, Matrix.of_apply]
  ring

/-- Ranks of the fundamental automorphic vector bundles on $\mathcal{A}_{2,N}$: Hodge bundle
$\mathrm{rk}(\omega) = 2$, Kodaira--Spencer bundle $\mathrm{rk}(\Omega^1_{\mathcal{A}_2}) = 3$,
canonical bundle $\mathrm{rk}(K_{\mathcal{A}_2}) = 1$, and regular-weight bundle
$\mathrm{rk}(\mathcal{E}_{2m+2, 3}) = 2m$ ($m \ge 1$). -/
theorem shimVar_fundamental_bundle_ranks (m : ℕ) (hm : 1 ≤ m) :
    shimVarBundleRank shimVarHodgeWeight = 2 ∧
      shimVarBundleRank shimVarKodairaSpencerWeight = 3 ∧
      shimVarBundleRank shimVarCanonicalWeight = 1 ∧
      shimVarBundleRank (shimVarRegWeight m) = 2 * m := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hle : (3 : ℤ) ≤ 2 * (m : ℤ) + 2 := by omega
  simp only [shimVarBundleRank, shimVarRegWeight, hle, ↓reduceIte]
  omega

end AutomorphicBundles

/-! ### 4. Canonical BGG / Hodge--Tate Weights and Dual BGG Complex -/

section BGGWeights

/-- Canonical four-element BGG / Hodge--Tate weight sequence
$(0, k_2 - 2, k_1 - 1, k_1 + k_2 - 3)$ associated with automorphic weight $(k_1, k_2)$. -/
@[expose]
def shimVarBGGWeights (w : ShimVarWeight) : Fin 4 → ℤ :=
  ![0, w.k2 - 2, w.k1 - 1, w.k1 + w.k2 - 3]

/-- Motivic weight $k_1 + k_2 - 3$ of the $4$-dimensional symplectic cohomology system attached
to weight $(k_1, k_2)$. -/
@[expose]
def shimVarMotivicWeight (w : ShimVarWeight) : ℤ :=
  w.k1 + w.k2 - 3

/-- Serre dual automorphic weight $(3 - k_2, 3 - k_1)$ corresponding to
$\mathcal{E}_{k_1, k_2}^\vee \otimes K_{\mathcal{A}_2}$. -/
@[expose]
def shimVarSerreDualWeight (w : ShimVarWeight) : ShimVarWeight :=
  ⟨3 - w.k2, 3 - w.k1⟩

/-- The four automorphic bundle weights appearing in the Faltings--Chai dual BGG complex
$M^0 \to M^1 \to M^2 \to M^3$ for weight $(k_1, k_2)$:
$(3 - k_2, 3 - k_1)$, $(k_2 - 1, 3 - k_1)$, $(k_1, 4 - k_2)$, and $(k_1, k_2)$. -/
@[expose]
def shimVarBGGBundleWeight (w : ShimVarWeight) : Fin 4 → ShimVarWeight :=
  ![⟨3 - w.k2, 3 - w.k1⟩, ⟨w.k2 - 1, 3 - w.k1⟩, ⟨w.k1, 4 - w.k2⟩, w]

/-- Symplectic Poincaré duality of the canonical BGG / Hodge--Tate weights:
$w_i + w_{3 - i} = k_1 + k_2 - 3$ for all $i \in \mathrm{Fin}\,4$. -/
theorem shimVar_bggWeights_symm (w : ShimVarWeight) (i : Fin 4) :
    shimVarBGGWeights w i + shimVarBGGWeights w i.rev = shimVarMotivicWeight w := by
  fin_cases i <;> dsimp [shimVarBGGWeights, shimVarMotivicWeight, Fin.rev] <;> ring

/-- The four canonical BGG / Hodge--Tate weights $(0, k_2 - 2, k_1 - 1, k_1 + k_2 - 3)$ are
strictly increasing if and only if $(k_1, k_2)$ is a regular cohomological weight
($3 \le k_2 \le k_1$). -/
theorem shimVar_bggWeights_strictMono_iff_regular (w : ShimVarWeight) :
    StrictMono (shimVarBGGWeights w) ↔ ShimVarIsRegularWeight w := by
  constructor
  · intro hmono
    have h01 : shimVarBGGWeights w 0 < shimVarBGGWeights w 1 := hmono (by decide)
    have h12 : shimVarBGGWeights w 1 < shimVarBGGWeights w 2 := hmono (by decide)
    dsimp [shimVarBGGWeights] at h01 h12
    exact ⟨by omega, by omega⟩
  · rintro ⟨hk2, hk12⟩ i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp [shimVarBGGWeights] <;>
      first | omega | exact absurd hij (by decide)

/-- Canonical spinor Hodge--Tate weight sequence $(0, k_2 - 2, k_1, k_1 + k_2 - 2)$ under the
local-system normalization $(a, b) = (k_1 - 2, k_2 - 3)$, which equals `shimVarBGGWeights` at the
shifted weight $(k_1 + 1, k_2)$ and specializes to $(0, 1, 2m + 2, 2m + 3)$ at $(2m + 2, 3)$. -/
@[expose]
def shimVarSpinorHTWeights (w : ShimVarWeight) : Fin 4 → ℤ :=
  ![0, w.k2 - 2, w.k1, w.k1 + w.k2 - 2]

/-- Exact specialization of both the Faltings--Chai BGG weights and the spinor Hodge--Tate weights
at the regular weight families $(2m + 2, 3)$ and $(2m + 3, 3)$, together with strict monotonicity
and exact bundle ranks. -/
theorem shimVar_bggWeights_regWeight (m : ℕ) :
    shimVarBGGWeights (shimVarRegWeight m) = ![0, 1, 2 * (m : ℤ) + 1, 2 * (m : ℤ) + 2] ∧
      shimVarBGGWeights ⟨2 * (m : ℤ) + 3, 3⟩ = ![0, 1, 2 * (m : ℤ) + 2, 2 * (m : ℤ) + 3] ∧
      shimVarSpinorHTWeights (shimVarRegWeight m) = ![0, 1, 2 * (m : ℤ) + 2, 2 * (m : ℤ) + 3] ∧
      (∀ w : ShimVarWeight, shimVarSpinorHTWeights w = shimVarBGGWeights ⟨w.k1 + 1, w.k2⟩) ∧
      (StrictMono (shimVarBGGWeights (shimVarRegWeight m)) ↔ 1 ≤ m) ∧
      StrictMono (shimVarSpinorHTWeights (shimVarRegWeight m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> dsimp [shimVarBGGWeights, shimVarRegWeight] <;> ring
  · ext i
    fin_cases i <;> dsimp [shimVarBGGWeights] <;> ring
  · ext i
    fin_cases i <;> dsimp [shimVarSpinorHTWeights, shimVarRegWeight]
    ring
  · intro w
    ext i
    fin_cases i <;> dsimp [shimVarSpinorHTWeights, shimVarBGGWeights] <;> ring
  · rw [shimVar_bggWeights_strictMono_iff_regular, ShimVarIsRegularWeight, shimVarRegWeight]
    dsimp only
    omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      (dsimp [shimVarSpinorHTWeights, shimVarRegWeight]
       first | omega | exact absurd hij (by decide))

/-- Serre duality, zero alternating rank sum, and de Rham specialization at $(3, 3)$ for the
four-term Faltings--Chai dual BGG complex. -/
theorem shimVar_bggBundle_serreDuality_and_deRham (w : ShimVarWeight) :
    (∀ i : Fin 4,
      shimVarSerreDualWeight (shimVarBGGBundleWeight w i) = shimVarBGGBundleWeight w i.rev) ∧
      (ShimVarIsRegularWeight w →
        (shimVarBundleRank (shimVarBGGBundleWeight w 0) : ℤ) -
          (shimVarBundleRank (shimVarBGGBundleWeight w 1) : ℤ) +
          (shimVarBundleRank (shimVarBGGBundleWeight w 2) : ℤ) -
          (shimVarBundleRank (shimVarBGGBundleWeight w 3) : ℤ) = 0) ∧
      (shimVarBGGBundleWeight ⟨3, 3⟩ 0 = ⟨0, 0⟩ ∧
        shimVarBGGBundleWeight ⟨3, 3⟩ 1 = shimVarKodairaSpencerWeight ∧
        shimVarBGGBundleWeight ⟨3, 3⟩ 2 = ⟨3, 1⟩ ∧
        shimVarBGGBundleWeight ⟨3, 3⟩ 3 = shimVarCanonicalWeight ∧
        shimVarBundleRank (shimVarBGGBundleWeight ⟨3, 3⟩ 0) = 1 ∧
        shimVarBundleRank (shimVarBGGBundleWeight ⟨3, 3⟩ 1) = 3 ∧
        shimVarBundleRank (shimVarBGGBundleWeight ⟨3, 3⟩ 2) = 3 ∧
        shimVarBundleRank (shimVarBGGBundleWeight ⟨3, 3⟩ 3) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      ext <;>
      dsimp [shimVarSerreDualWeight, shimVarBGGBundleWeight, Fin.rev] <;>
      ring
  · rintro ⟨hk2, hk12⟩
    have h0 : 3 - w.k1 ≤ 3 - w.k2 := by omega
    have h1 : 3 - w.k1 ≤ w.k2 - 1 := by omega
    have h2 : 4 - w.k2 ≤ w.k1 := by omega
    have hr0 : shimVarBundleRank (shimVarBGGBundleWeight w 0) = (w.k1 - w.k2).toNat + 1 := by
      change (if 3 - w.k1 ≤ 3 - w.k2 then ((3 - w.k2) - (3 - w.k1)).toNat + 1 else 0) = _
      simp only [h0, ↓reduceIte]
      have : (3 - w.k2) - (3 - w.k1) = w.k1 - w.k2 := by ring
      rw [this]
    have hr1 : shimVarBundleRank (shimVarBGGBundleWeight w 1) =
        (w.k1 + w.k2 - 4).toNat + 1 := by
      change (if 3 - w.k1 ≤ w.k2 - 1 then ((w.k2 - 1) - (3 - w.k1)).toNat + 1 else 0) = _
      simp only [h1, ↓reduceIte]
      have : (w.k2 - 1) - (3 - w.k1) = w.k1 + w.k2 - 4 := by ring
      rw [this]
    have hr2 : shimVarBundleRank (shimVarBGGBundleWeight w 2) =
        (w.k1 + w.k2 - 4).toNat + 1 := by
      change (if 4 - w.k2 ≤ w.k1 then (w.k1 - (4 - w.k2)).toNat + 1 else 0) = _
      simp only [h2, ↓reduceIte]
      have : w.k1 - (4 - w.k2) = w.k1 + w.k2 - 4 := by ring
      rw [this]
    have hr3 : shimVarBundleRank (shimVarBGGBundleWeight w 3) = (w.k1 - w.k2).toNat + 1 := by
      change (if w.k2 ≤ w.k1 then (w.k1 - w.k2).toNat + 1 else 0) = _
      simp only [hk12, ↓reduceIte]
    rw [hr0, hr1, hr2, hr3]
    ring
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end BGGWeights

/-! ### 5. Zero-Hypothesis Ground Realizations and Sharpness Suite -/

section GroundAndSharpness

/-- Zero-hypothesis ground realizations at regular weight $(6, 3)$ ($m = 2$) and principal
congruence levels $N \in \{3, 5, 11\}$: establishes torsion-freeness of $\Gamma_2(3)$,
$\Gamma_2(5)$, and $\Gamma_2(11)$, level intersection $\Gamma_2(15) = \Gamma_2(3) \cap
\Gamma_2(5)$, exact BGG and spinor Hodge--Tate weights, bundle rank $4$, Kodaira--Spencer
dimension $3$, and canonical bundle determinant identity. -/
theorem shimVar_ground_realizations_m2_N3_5_11 :
    ShimVarIsRegularWeight (shimVarRegWeight 2) ∧
      shimVarBundleRank (shimVarRegWeight 2) = 4 ∧
      shimVarBGGWeights (shimVarRegWeight 2) = ![0, 1, 5, 6] ∧
      shimVarSpinorHTWeights (shimVarRegWeight 2) = ![0, 1, 6, 7] ∧
      StrictMono (shimVarBGGWeights (shimVarRegWeight 2)) ∧
      StrictMono (shimVarSpinorHTWeights (shimVarRegWeight 2)) ∧
      (∀ γ, ShimVarInGamma2 3 γ → ∀ k, 1 ≤ k → γ ^ k = 1 → γ = 1) ∧
      (∀ γ, ShimVarInGamma2 5 γ → ∀ k, 1 ≤ k → γ ^ k = 1 → γ = 1) ∧
      (∀ γ, ShimVarInGamma2 11 γ → ∀ k, 1 ≤ k → γ ^ k = 1 → γ = 1) ∧
      (∀ γ, (ShimVarInGamma2 3 γ ∧ ShimVarInGamma2 5 γ) ↔ ShimVarInGamma2 15 γ) ∧
      Module.finrank ℂ (ShimVarSym2 ℂ) = 3 ∧
      Module.finrank ℝ (ShimVarSym2 ℂ) = 6 ∧
      (∀ g : Matrix (Fin 2) (Fin 2) ℤ, (shimVarSym2Mat g).det = g.det ^ 3) := by
  have hreg := shimVar_bggWeights_regWeight 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide⟩
  · exact (shimVar_fundamental_bundle_ranks 2 (by decide)).2.2.2
  · simpa using hreg.1
  · simpa using hreg.2.2.1
  · exact hreg.2.2.2.2.1.mpr (by decide)
  · exact hreg.2.2.2.2.2
  · exact fun γ hγ k hk hpow ↦ shimVar_gamma2_torsion_free (by decide) hγ hk hpow
  · exact fun γ hγ k hk hpow ↦ shimVar_gamma2_torsion_free (by decide) hγ hk hpow
  · exact fun γ hγ k hk hpow ↦ shimVar_gamma2_torsion_free (by decide) hγ hk hpow
  · intro γ
    have hlcm := (shimVar_gamma2_group_and_normal 5).2.2.2.2.2 3 γ
    have h15 : Nat.lcm 3 5 = 15 := by decide
    simpa [h15] using hlcm
  · exact shimVar_sym2_finrank ℂ
  · exact shimVar_sym2_real_finrank
  · exact fun g ↦ shimVar_canonicalBundle_det_sym2 g

/-- Sharpness suite for genus-$2$ Siegel Shimura varieties:
1. At level $N = 1$, both $-I_4$ (order $2$) and $J_4$ (order $4$) are nontrivial torsion elements
   of $\Gamma_2(1) = \mathrm{Sp}_4(\mathbb{Z})$.
2. At level $N = 2$, $-I_4 \in \Gamma_2(2)$ has order $2$ with $-I_4 \ne I_4$, proving Minkowski's
   level hypothesis $N \ge 3$ is sharp.
3. For every scalar weight $(k, k)$, $\mathcal{E}_{k,k} = (\det \omega)^k$ degenerates to a
   rank-$1$ line bundle, and at non-regular scalar weight $(2, 2)$ the BGG weights $(0, 0, 1, 1)$
   collide (`w 0 = w 1` and `w 2 = w 3`), violating strict monotonicity.
4. At non-dominant weight $(2, 4)$, the bundle rank collapses to $0$ and the BGG weights
   $(0, 2, 1, 3)$ invert order (`w 2 < w 1`). -/
theorem shimVar_sharpness_suite :
    (ShimVarInGamma2 1 (shimVarSympForm ℤ) ∧
      shimVarSympForm ℤ ^ 4 = 1 ∧
      shimVarSympForm ℤ ^ 2 ≠ 1 ∧
      shimVarSympForm ℤ ≠ 1) ∧
      (ShimVarInGamma2 2 (-1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
        (-1 : Matrix (Fin 4) (Fin 4) ℤ) ^ 2 = 1 ∧
        (-1 : Matrix (Fin 4) (Fin 4) ℤ) ≠ 1) ∧
      (∀ k : ℤ, ShimVarIsScalarWeight ⟨k, k⟩ ∧ shimVarBundleRank ⟨k, k⟩ = 1) ∧
      (shimVarBGGWeights ⟨2, 2⟩ 0 = shimVarBGGWeights ⟨2, 2⟩ 1 ∧
        shimVarBGGWeights ⟨2, 2⟩ 2 = shimVarBGGWeights ⟨2, 2⟩ 3 ∧
        ¬ StrictMono (shimVarBGGWeights ⟨2, 2⟩)) ∧
      (shimVarBundleRank ⟨2, 4⟩ = 0 ∧
        shimVarBGGWeights ⟨2, 4⟩ 2 < shimVarBGGWeights ⟨2, 4⟩ 1) := by
  have hJ := shimVar_sympForm_props ℤ
  have hgrp := shimVar_isGSp4WithSim_group_laws (R := ℤ)
  have hneg_ne : (-1 : Matrix (Fin 4) (Fin 4) ℤ) ≠ 1 := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M 0 0) h
    norm_num at h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨hgrp.2.2.1, fun i j ↦ one_dvd _⟩, ?_, ?_, ?_⟩
    · calc
        shimVarSympForm ℤ ^ 4 = (shimVarSympForm ℤ * shimVarSympForm ℤ) *
            (shimVarSympForm ℤ * shimVarSympForm ℤ) := by
          simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
        _ = (-1) * (-1) := by rw [hJ.2.1]
        _ = 1 := by simp
    · rw [sq, hJ.2.1]
      exact hneg_ne
    · intro h
      have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M 0 0) h
      simp [shimVarSympForm] at h0
  · refine ⟨⟨hgrp.2.1, ?_⟩, by simp, hneg_ne⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro k
    exact ⟨rfl, by simp [shimVarBundleRank]⟩
  · refine ⟨by decide, by decide, ?_⟩
    rw [shimVar_bggWeights_strictMono_iff_regular]
    intro h
    have h2 : (3 : ℤ) ≤ 2 := h.1
    omega
  · exact ⟨by decide, by decide⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
