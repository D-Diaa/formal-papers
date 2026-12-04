module

public import PaperLib.FieldTheory.FunctionField.Cartier
public import PaperLib.NumberTheory.ArithmeticGeometry.CartierManin
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Basic
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Model
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RegularDifferential

/-!
# Cartier–Manin Matrices and Hasse–Witt Ordinarity of Hyperelliptic Curves

Let $k$ be a field of odd prime characteristic $p$ and let $F / k$ be a hyperelliptic function
field of genus $g$ given by an odd-degree Weierstrass model $y^2 = f(x)$, where $f \in k[X]$ is
squarefree of degree $2g + 1$. This module develops the explicit Cartier–Manin / Hasse–Witt matrix
of $F / k$ in the canonical basis of regular differentials and derives the determinant criterion
for ordinarity after base change to an algebraic closure:

1. **General Cartier–Manin matrix**: `PaperLib.Polynomial.generalCartierManinMatrix p m g f`
   defines the $g \times g$ matrix $((f^m)_{(i+1)p - (j+1)})_{0 \le i, j < g}$ over any commutative
   semiring $R$, agreeing with `Polynomial.cartierManinMatrix` when $R = \mathbb{Z}/p\mathbb{Z}$
   and commuting with coefficient-wise ring homomorphisms
   (`PaperLib.Polynomial.generalCartierManinMatrix_map`).
2. **Canonical basis of regular differentials**: for $y^2 = f(x)$ with $\deg f = 2g + 1$ over a
   field $k$ with $2 \ne 0$,
   `PaperLib.AlgebraicGeometry.HyperellipticCurve.hyperellipticRegularDifferentialBasis` constructs
   the $k$-basis $(x^i \, dx / y)_{0 \le i < g}$ of the regular Weil differentials
   $\Omega_F(0) = H^0(C, \Omega^1)$ from `TauCeti.weilDifferentialFiltration_zero_eq_span_of_sq_eq`
   and `TauCeti.linearIndependent_repartitionDualMul_pow`.
3. **Cartier–Manin matrix and Cartier rank criterion**: over a perfect field $k$ of odd prime
   characteristic $p$ with $g \le p$, writing $x^j / y = y^{-p} x^j f(x)^{(p-1)/2}$ and applying
   `PaperLib.FunctionField.weilCartier_weilDifferentialSpaceMul_pow` together with
   `PaperLib.FunctionField.weilCartier_pow_nat_weilDifferentialOfSeparating` shows that the matrix
   of the regular Cartier operator in `hyperellipticRegularDifferentialBasis` equals
   `(PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f).map` composed with
   `(frobeniusEquiv k p).symm`, so $\mathrm{rk}(C) = g$ if and only if
   $\det(\mathrm{generalCartierManinMatrix}(p, (p - 1)/2, g, f)) \ne 0$.
4. **Geometric ordinarity**: constructing the function field
   `HyperellipticFunctionField f = AdjoinRoot (HyperellipticModelPoly f)` over any field $K$ of
   odd prime characteristic $p$ with $g \le p$, base change to
   $\overline{K} = \mathrm{AlgebraicClosure}(K)$ characterizes
   `PaperLib.AlgebraicGeometry.HyperellipticCurve.IsOrdinaryHyperellipticModel p g f` by the
   nonvanishing of the Cartier–Manin determinant over $K$.

## Main definitions

* `PaperLib.Polynomial.generalCartierManinMatrix`: general $g \times g$ Cartier–Manin matrix over
  a commutative semiring $R$.
* `PaperLib.AlgebraicGeometry.HyperellipticCurve.hyperellipticRegularDifferentialBasis`: canonical
  $k$-basis $(x^i \, dx / y)_{0 \le i < g}$ of $\Omega_F(0)$.
* `PaperLib.AlgebraicGeometry.HyperellipticCurve.HyperellipticModelPoly`,
  `PaperLib.AlgebraicGeometry.HyperellipticCurve.HyperellipticFunctionField`,
  `PaperLib.AlgebraicGeometry.HyperellipticCurve.hyperellipticGenY`,
  `PaperLib.AlgebraicGeometry.HyperellipticCurve.IsOrdinaryHyperellipticModel`: canonical
  root-field construction and geometric ordinarity predicate.

## Main results

* `PaperLib.Polynomial.generalCartierManinMatrix_zmod_eq`,
  `PaperLib.Polynomial.generalCartierManinMatrix_map`: comparison over `ZMod p` and functoriality
  under ring homomorphisms.
* Inside `PaperLib.AlgebraicGeometry.HyperellipticCurve`:
  `cartierMatrix_hyperellipticRegularDifferentialBasis` and
  `cartierRank_eq_genus_iff_det_generalCartierManinMatrix_ne_zero` establish the Cartier–Manin
  matrix formula and rank-$g$ determinant equivalence.
* `PaperLib.AlgebraicGeometry.HyperellipticCurve.irreducible_hyperellipticModelPoly_of_odd`,
  `PaperLib.AlgebraicGeometry.HyperellipticCurve.irreducible_hyperellipticModelPoly`:
  irreducibility of odd-degree hyperelliptic model polynomials over `RatFunc K`.
* Inside `PaperLib.AlgebraicGeometry.HyperellipticCurve`:
  `isOrdinaryHyperellipticModel_iff`, `isOrdinaryHyperellipticModel_iff_det_ne_zero`, and
  `isOrdinaryHyperellipticModel_iff_det_ne_zero_of_squarefree` establish the determinant criteria
  for geometric ordinarity.

## References

* N. Yui, *On the Jacobian varieties of hyperelliptic curves over fields of characteristic $p > 2$*,
  J. Algebra **52** (1978), 378–410, DOI `10.1016/0021-8693(78)90247-8`.
* Yu. I. Manin, *The theory of commutative formal groups over fields of finite characteristic*,
  Russian Math. Surveys **18** (1963), no. 6, 1–83, DOI `10.1070/rm1963v018n06abeh001142`.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002,
  DOI `10.1093/oso/9780198502845.001.0001`.
* D. Mumford, *Tata Lectures on Theta II*, Birkhäuser, Boston, 2007,
  DOI `10.1007/978-0-8176-4578-6`.
-/

public section

noncomputable section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The `g × g` general Cartier–Manin matrix of `f : R[X]` with exponent `m` and prime parameter
`p`, whose `(i, j)` entry is the coefficient of `X ^ ((i + 1) * p - (j + 1))` in `f ^ m`. -/
@[expose] def generalCartierManinMatrix {R : Type*} [CommSemiring R] (p m g : ℕ) (f : R[X]) :
    Matrix (Fin g) (Fin g) R :=
  Matrix.of fun i j ↦ (f ^ m).coeff ((i.1 + 1) * p - (j.1 + 1))

/-- Definitional expansion of `PaperLib.Polynomial.generalCartierManinMatrix`. -/
theorem generalCartierManinMatrix_def {R : Type*} [CommSemiring R] (p m g : ℕ) (f : R[X]) :
    generalCartierManinMatrix p m g f =
      Matrix.of fun i j ↦ (f ^ m).coeff ((i.1 + 1) * p - (j.1 + 1)) :=
  rfl

@[simp, grind =]
theorem generalCartierManinMatrix_apply {R : Type*} [CommSemiring R] (p m g : ℕ) (f : R[X])
    (i j : Fin g) :
    generalCartierManinMatrix p m g f i j = (f ^ m).coeff ((i.1 + 1) * p - (j.1 + 1)) :=
  rfl

/-- Over `ZMod p`, `PaperLib.Polynomial.generalCartierManinMatrix` agrees with
`Polynomial.cartierManinMatrix`. -/
theorem generalCartierManinMatrix_zmod_eq (p m g : ℕ) (f : (ZMod p)[X]) :
    generalCartierManinMatrix p m g f = cartierManinMatrix p m g f := by
  ext i j
  rw [generalCartierManinMatrix_apply, cartierManinMatrix_apply]

/-- Coefficient-wise ring homomorphisms commute with
`PaperLib.Polynomial.generalCartierManinMatrix`. -/
@[simp, grind =]
theorem generalCartierManinMatrix_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p m g : ℕ) (f : R[X]) :
    generalCartierManinMatrix p m g (f.map φ) = (generalCartierManinMatrix p m g f).map φ := by
  ext i j
  simp [generalCartierManinMatrix_apply, ← _root_.Polynomial.map_pow, _root_.Polynomial.coeff_map]

end PaperLib.Polynomial

namespace PaperLib.AlgebraicGeometry.HyperellipticCurve

open _root_.Polynomial TauCeti PaperLib.FunctionField
open scoped IntermediateField

private lemma odd_natDegree_of_eq_two_mul_add_one {R : Type*} [Semiring R] {g : ℕ} {f : R[X]}
    (hfdeg : f.natDegree = 2 * g + 1) : Odd f.natDegree :=
  ⟨g, hfdeg⟩

lemma two_ne_zero_of_charP (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp2 : p ≠ 2) : (2 : k) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp h0
  rcases (Nat.prime_two.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hdvd with rfl
  exact hp2 rfl

section RegularBasis

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F]

private lemma transcendental_algebraMap_X :
    Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
  (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X

private lemma ratFuncAlgebraOfTranscendental_eq_given :
    ratFuncAlgebraOfTranscendental (transcendental_algebraMap_X (k := k) (F := F)) =
      ‹Algebra (RatFunc k) F› := by
  refine Algebra.algebra_ext _ _ fun r ↦ ?_
  rw [algebraMap_ratFuncAlgebraOfTranscendental_apply,
    coe_algEquivOfTranscendental_algebraMap_X_apply]

private lemma weilDifferentialOfSeparating_algebraMap_X_eq
    (hF : IsFunctionField k F) [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] :
    let _ : Algebra.IsSeparable k⟮algebraMap (RatFunc k) F RatFunc.X⟯ F :=
      isSeparable_adjoin_algebraMap_X_iff.mpr inferInstance
    weilDifferentialOfSeparating hF (transcendental_algebraMap_X (k := k) (F := F)) =
      weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
        ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩ := by
  intro _
  have hdef := weilDifferentialOfSeparating_def hF (transcendental_algebraMap_X (k := k) (F := F))
  rw [hdef]
  congr 1
  congr 1
  · exact ratFuncAlgebraOfTranscendental_eq_given
  all_goals exact proof_irrel_heq _ _

private lemma hyperelliptic_basisVec_mem_filtration
    (h2 : (2 : k) ≠ 0) {g : ℕ} {f : k[X]} (hf : Squarefree f)
    (hfdeg : f.natDegree = 2 * g + 1) {y : Fˣ} (hgen : (RatFunc k)⟮(y : F)⟯ = ⊤)
    (hy : (y : F) ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (i : Fin g) :
    let _ :=
      (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).1
    let _ :=
      (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).2
    let hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
    repartitionDualMul hF (algebraMap (RatFunc k) F RatFunc.X ^ (i : ℕ) / (y : F))
        (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
          ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩).1 ∈
      weilDifferentialFiltration (0 : Divisor k F) := by
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).1
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).2
  have hgenus : genus k F = g := by
    rw [genus_eq_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy, hfdeg]
    omega
  have hspan := weilDifferentialFiltration_zero_eq_span_of_sq_eq h2 hf
    (by omega : 0 < f.natDegree) hgen hy
  rw [hspan]
  exact Submodule.subset_span ⟨⟨i.1, hgenus ▸ i.2⟩, rfl⟩

private lemma hyperelliptic_basisVec_linearIndependent
    (h2 : (2 : k) ≠ 0) {g : ℕ} {f : k[X]} (hf : Squarefree f)
    (hfdeg : f.natDegree = 2 * g + 1) {y : Fˣ} (hgen : (RatFunc k)⟮(y : F)⟯ = ⊤)
    (hy : (y : F) ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    LinearIndependent k (fun i : Fin g ↦
      (⟨_, hyperelliptic_basisVec_mem_filtration h2 hf hfdeg hgen hy i⟩ :
        ↥(weilDifferentialFiltration (0 : Divisor k F)))) := by
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).1
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).2
  let hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  let dx := (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩).1
  have hdx_ne : dx ≠ 0 := weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF
  have hω₀_ne : repartitionDualMul hF ((y : F)⁻¹) dx ≠ 0 :=
    repartitionDualMul_ne_zero hF (inv_ne_zero y.ne_zero) hdx_ne
  have hli_nat := linearIndependent_repartitionDualMul_pow hF
    (transcendental_algebraMap_X (k := k) (F := F)) hω₀_ne
  have hli_fin : LinearIndependent k (fun i : Fin g ↦
      repartitionDualMul hF (algebraMap (RatFunc k) F RatFunc.X ^ (i : ℕ) / (y : F)) dx) := by
    have hcomp : (fun i : Fin g ↦
        repartitionDualMul hF (algebraMap (RatFunc k) F RatFunc.X ^ (i : ℕ) / (y : F)) dx) =
        (fun n : ℕ ↦ repartitionDualMul hF (algebraMap (RatFunc k) F RatFunc.X ^ n)
          (repartitionDualMul hF ((y : F)⁻¹) dx)) ∘ Fin.val := by
      ext i
      simp only [Function.comp_apply, div_eq_mul_inv, repartitionDualMul_repartitionDualMul]
    rw [hcomp]
    exact hli_nat.comp Fin.val Fin.val_injective
  exact LinearIndependent.of_comp (weilDifferentialFiltration (0 : Divisor k F)).subtype hli_fin

private lemma hyperelliptic_card_eq_finrank_filtration_zero
    (h2 : (2 : k) ≠ 0) {g : ℕ} {f : k[X]} (hf : Squarefree f)
    (hfdeg : f.natDegree = 2 * g + 1) {y : Fˣ} (hgen : (RatFunc k)⟮(y : F)⟯ = ⊤)
    (hy : (y : F) ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    Fintype.card (Fin g) =
      Module.finrank k ↥(weilDifferentialFiltration (0 : Divisor k F)) := by
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).1
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).2
  let hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  rw [Fintype.card_fin,
    finrank_weilDifferentialFiltration_zero hF
      (isIntegrallyClosedIn_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy),
    genus_eq_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy, hfdeg]
  omega

/-- The canonical `k`-basis `(x^i dx / y)_{0 ≤ i < g}` of global regular Weil differentials
`Ω_F(0)` for a hyperelliptic function field `F / k` given by `y^2 = f(x)` with `f` squarefree of
degree `2 * g + 1` in characteristic other than `2`. -/
def hyperellipticRegularDifferentialBasis
    (h2 : (2 : k) ≠ 0) {g : ℕ} {f : k[X]} (hf : Squarefree f)
    (hfdeg : f.natDegree = 2 * g + 1) {y : Fˣ} (hgen : (RatFunc k)⟮(y : F)⟯ = ⊤)
    (hy : (y : F) ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    Module.Basis (Fin g) k ↥(weilDifferentialFiltration (0 : Divisor k F)) :=
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).1
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).2
  let hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  let _ := finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)
  basisOfLinearIndependentOfCardEqFinrank'
    (fun i : Fin g ↦
      (⟨_, hyperelliptic_basisVec_mem_filtration h2 hf hfdeg hgen hy i⟩ :
        ↥(weilDifferentialFiltration (0 : Divisor k F))))
    (hyperelliptic_basisVec_linearIndependent h2 hf hfdeg hgen hy)
    (hyperelliptic_card_eq_finrank_filtration_zero h2 hf hfdeg hgen hy)

@[simp]
theorem hyperellipticRegularDifferentialBasis_apply
    (h2 : (2 : k) ≠ 0) {g : ℕ} {f : k[X]} (hf : Squarefree f)
    (hfdeg : f.natDegree = 2 * g + 1) {y : Fˣ} (hgen : (RatFunc k)⟮(y : F)⟯ = ⊤)
    (hy : (y : F) ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (i : Fin g) :
    let _ :=
      (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).1
    let _ :=
      (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).2
    let hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
    (hyperellipticRegularDifferentialBasis h2 hf hfdeg hgen hy i :
        Module.Dual k ↥(repartitionSpace k F)) =
      repartitionDualMul hF (algebraMap (RatFunc k) F RatFunc.X ^ (i : ℕ) / (y : F))
        (weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
          ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩).1 := by
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).1
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).2
  let hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  let _ := finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)
  dsimp only [hyperellipticRegularDifferentialBasis]
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

end RegularBasis

section CartierMatrixFormula

variable {k F : Type*} [Field k] [PerfectField k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

omit [PerfectField k] in
private lemma aeval_algebraMap_X_eq (P : k[X]) :
    Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) P =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) P) := by
  rw [Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]

omit [PerfectField k] in
private lemma pow_j_div_y_eq_inv_pow_mul_aeval {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {f : k[X]} {y : Fˣ}
    (hy : (y : F) ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (j : ℕ) :
    algebraMap (RatFunc k) F RatFunc.X ^ j / (y : F) =
      ((y : F)⁻¹) ^ p *
        (algebraMap (RatFunc k) F RatFunc.X ^ j *
          Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) (f ^ ((p - 1) / 2))) := by
  rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨m₀, hm₀⟩
  have hp_sub : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hy_pow : (y : F) ^ (p - 1) =
      Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) (f ^ ((p - 1) / 2)) := by
    conv_lhs => rw [hp_sub]
    rw [pow_mul, hy, map_pow, aeval_algebraMap_X_eq]
  have hy_inv : ((y : F)⁻¹) ^ p * (y : F) ^ (p - 1) = (y : F)⁻¹ := by
    calc
      ((y : F)⁻¹) ^ p * (y : F) ^ (p - 1)
        = (y : F)⁻¹ * (((y : F)⁻¹) ^ (p - 1) * (y : F) ^ (p - 1)) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp_pos]
      _ = (y : F)⁻¹ * ((y : F)⁻¹ * (y : F)) ^ (p - 1) := by rw [← mul_pow]
      _ = (y : F)⁻¹ := by rw [inv_mul_cancel₀ y.ne_zero, one_pow, mul_one]
  calc
    algebraMap (RatFunc k) F RatFunc.X ^ j / (y : F)
      = algebraMap (RatFunc k) F RatFunc.X ^ j * (((y : F)⁻¹) ^ p * (y : F) ^ (p - 1)) := by
        rw [div_eq_mul_inv, hy_inv]
    _ = ((y : F)⁻¹) ^ p * (algebraMap (RatFunc k) F RatFunc.X ^ j * (y : F) ^ (p - 1)) := by
        ring
    _ = ((y : F)⁻¹) ^ p *
          (algebraMap (RatFunc k) F RatFunc.X ^ j *
            Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) (f ^ ((p - 1) / 2))) := by
        rw [hy_pow]

omit [PerfectField k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] in
private lemma repartitionDualMul_algebraMap_eq_smul (hF : IsFunctionField k F) (c : k)
    (ω : Module.Dual k ↥(repartitionSpace k F)) :
    repartitionDualMul hF (algebraMap k F c) ω = c • ω := by
  have h1 : repartitionDualMul hF (1 : F) ω = ω := by
    ext a
    simp
  calc
    repartitionDualMul hF (algebraMap k F c) ω
      = repartitionDualMulRight hF ω (c • (1 : F)) := by
        rw [repartitionDualMulRight_apply, Algebra.smul_def, mul_one]
    _ = c • repartitionDualMulRight hF ω 1 := map_smul _ c (1 : F)
    _ = c • ω := by rw [repartitionDualMulRight_apply, h1]

omit [PerfectField k] in
private lemma hyperelliptic_cartier_index_of_mod {p g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {f : k[X]} (hfdeg : f.natDegree = 2 * g + 1) (j : Fin g) {l : ℕ}
    (hl : l ≤ (f ^ ((p - 1) / 2)).natDegree) (hmod : (l + j.1) % p = p - 1) :
    ∃ i : Fin g, (i.1 + 1) * p - (j.1 + 1) = l := by
  have hp_ge3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hj_lt : j.1 < g := j.2
  have hmod_zero : (l + j.1 + 1) % p = 0 := by
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.sub_add_cancel (by omega),
      Nat.mod_self]
  have hdvd : p ∣ l + j.1 + 1 := Nat.dvd_of_mod_eq_zero hmod_zero
  rcases hdvd with ⟨s, hs⟩
  rw [mul_comm p s] at hs
  have hs_pos : 1 ≤ s := by
    rcases eq_or_ne s 0 with rfl | hs0
    · simp at hs
    · exact Nat.one_le_iff_ne_zero.mpr hs0
  rcases (Fact.out : p.Prime).odd_of_ne_two hp2 with ⟨k0, hk0⟩
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  set m := (p - 1) / 2
  have hdeg_fm : (f ^ m).natDegree ≤ m * (2 * g + 1) :=
    Polynomial.natDegree_pow_le.trans_eq (by rw [hfdeg])
  have h1 : s * p ≤ m * (2 * g + 1) + g := by linarith
  have h2 : m * (2 * g + 1) + g < (g + 1) * p := by
    have hm_eq : m = k0 := by
      dsimp only [m]
      omega
    rw [hm_eq, hk0]
    nlinarith
  have hs_lt : s < g + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  refine ⟨⟨s - 1, by omega⟩, ?_⟩
  have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs_pos
  rw [hs1]
  omega

private lemma hyperelliptic_cartier_mod_of_eq {p g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hgp : g ≤ p) (i j : Fin g) :
    ((i.1 + 1) * p - (j.1 + 1) + j.1) % p = p - 1 ∧
      ((i.1 + 1) * p - (j.1 + 1) + j.1 + 1) / p - 1 = i.1 := by
  have hp_ge3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hj_lt : j.1 < g := j.2
  have hj_le : j.1 + 1 ≤ (i.1 + 1) * p := by
    have : 1 * p ≤ (i.1 + 1) * p := Nat.mul_le_mul_right p (Nat.succ_pos i.1)
    omega
  have hsum : (i.1 + 1) * p - (j.1 + 1) + j.1 = (p - 1) + i.1 * p := by
    have : (i.1 + 1) * p = i.1 * p + p := Nat.succ_mul i.1 p
    omega
  have hnum : (i.1 + 1) * p - (j.1 + 1) + j.1 + 1 = (i.1 + 1) * p := by omega
  refine ⟨?_, ?_⟩
  · rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [hnum, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos, Nat.add_sub_cancel]

/-- **Explicit Cartier–Manin matrix of a hyperelliptic curve**: over a perfect field `k` of odd
prime characteristic `p` with `g ≤ p`, the matrix of the regular Cartier operator `C` on
`Ω_F(0)` in the canonical basis `(x^i dx / y)_{0 ≤ i < g}` equals
`(PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f).map (frobeniusEquiv k p).symm`.
-/
theorem cartierMatrix_hyperellipticRegularDifferentialBasis
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) {g : ℕ} (hgp : g ≤ p)
    {f : k[X]} (hf : Squarefree f) (hfdeg : f.natDegree = 2 * g + 1)
    {y : Fˣ} (hgen : (RatFunc k)⟮(y : F)⟯ = ⊤)
    (hy : (y : F) ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    PaperLib.FunctionField.cartierMatrix
        (hyperellipticRegularDifferentialBasis
          (two_ne_zero_of_charP k p hp2) hf hfdeg hgen hy) p 1 =
      (PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f).map
        (frobeniusEquiv k p).symm := by
  have h2 := two_ne_zero_of_charP k p hp2
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).1
  let _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy).2
  let hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  let _ : Algebra.IsSeparable k⟮algebraMap (RatFunc k) F RatFunc.X⟯ F :=
    isSeparable_adjoin_algebraMap_X_iff.mpr inferInstance
  let hx := transcendental_algebraMap_X (k := k) (F := F)
  let dx := weilDifferentialOfSeparating hF hx
  let b := hyperellipticRegularDifferentialBasis h2 hf hfdeg hgen hy
  let m := (p - 1) / 2
  have hb_coe (i : Fin g) :
      (b i : Module.Dual k ↥(repartitionSpace k F)) =
        repartitionDualMul hF (algebraMap (RatFunc k) F RatFunc.X ^ (i : ℕ) / (y : F)) dx.1 := by
    have h := hyperellipticRegularDifferentialBasis_apply h2 hf hfdeg hgen hy i
    exact h.trans (congrArg
      (repartitionDualMul hF (algebraMap (RatFunc k) F RatFunc.X ^ (i : ℕ) / (y : F)))
      (congrArg Subtype.val (weilDifferentialOfSeparating_algebraMap_X_eq hF).symm))
  have hCb (j : Fin g) :
      regularCartier p (b j) =
        ∑ i : Fin g,
          (frobeniusEquiv k p).symm
            (PaperLib.Polynomial.generalCartierManinMatrix p m g f i j) • b i := by
    refine Subtype.ext ?_
    rw [← coe_weilCartier_of_mem_zero]
    have hbj_sp :
        (⟨(b j : Module.Dual k ↥(repartitionSpace k F)),
            weilDifferentialFiltration_le_weilDifferentialSpace 0 (b j).2⟩ :
          ↥(weilDifferentialSpace k F)) =
          weilDifferentialSpaceMul hF (((y : F)⁻¹) ^ p)
            (weilDifferentialSpaceMul hF
              (algebraMap (RatFunc k) F RatFunc.X ^ (j : ℕ) *
                Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) (f ^ m)) dx) := by
      refine Subtype.ext ?_
      rw [hb_coe, pow_j_div_y_eq_inv_pow_mul_aeval hp2 hy j.1,
        coe_weilDifferentialSpaceMul_apply, coe_weilDifferentialSpaceMul_apply,
        repartitionDualMul_repartitionDualMul]
    rw [hbj_sp, weilCartier_weilDifferentialSpaceMul_pow]
    have hexp :
        weilDifferentialSpaceMul hF
          (algebraMap (RatFunc k) F RatFunc.X ^ (j : ℕ) *
            Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) (f ^ m)) dx =
        ∑ l ∈ Finset.range ((f ^ m).natDegree + 1),
          (f ^ m).coeff l •
            weilDifferentialSpaceMul hF
              (algebraMap (RatFunc k) F RatFunc.X ^ (l + (j : ℕ))) dx := by
      refine Subtype.ext ?_
      have hmul :
          algebraMap (RatFunc k) F RatFunc.X ^ (j : ℕ) *
            Polynomial.aeval (algebraMap (RatFunc k) F RatFunc.X) (f ^ m) =
          ∑ l ∈ Finset.range ((f ^ m).natDegree + 1),
            algebraMap k F ((f ^ m).coeff l) *
              algebraMap (RatFunc k) F RatFunc.X ^ (l + (j : ℕ)) := by
        rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, pow_add]
        ring
      rw [coe_weilDifferentialSpaceMul_apply, hmul, map_sum]
      have hcoe := Submodule.coe_sum (weilDifferentialSpace k F)
        (fun l ↦ (f ^ m).coeff l •
          weilDifferentialSpaceMul hF
            (algebraMap (RatFunc k) F RatFunc.X ^ (l + (j : ℕ))) dx)
        (s := Finset.range ((f ^ m).natDegree + 1))
      rw [hcoe, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [SetLike.val_smul, coe_weilDifferentialSpaceMul_apply,
        ← repartitionDualMul_algebraMap_eq_smul hF, repartitionDualMul_repartitionDualMul]
    rw [hexp, map_sum, map_sum, Submodule.coe_sum, Submodule.coe_sum]
    have hterm (l : ℕ) :
        (weilDifferentialSpaceMul hF ((y : F)⁻¹)
          (weilCartier p ((f ^ m).coeff l •
            weilDifferentialSpaceMul hF
              (algebraMap (RatFunc k) F RatFunc.X ^ (l + (j : ℕ))) dx)) :
          Module.Dual k ↥(repartitionSpace k F)) =
        if (l + j.1) % p = p - 1 then
          ((frobeniusEquiv k p).symm ((f ^ m).coeff l) •
            repartitionDualMul hF
              (algebraMap (RatFunc k) F RatFunc.X ^ ((l + j.1 + 1) / p - 1) / (y : F)) dx.1)
        else 0 := by
      rw [map_smulₛₗ, map_smul, SetLike.val_smul, coe_weilDifferentialSpaceMul_apply,
        weilCartier_pow_nat_weilDifferentialOfSeparating hF p hx (l + (j : ℕ))]
      split_ifs with hmod
      · rw [coe_weilDifferentialSpaceMul_apply, ← repartitionDualMul_algebraMap_eq_smul hF,
          ← repartitionDualMul_algebraMap_eq_smul hF, repartitionDualMul_repartitionDualMul,
          repartitionDualMul_repartitionDualMul, repartitionDualMul_repartitionDualMul]
        congr 1
        simp only [RingEquiv.coe_toRingHom]
        rw [div_eq_mul_inv, mul_right_comm, mul_assoc]
      · rw [ZeroMemClass.coe_zero, map_zero, smul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hflt_r :
        (∑ i : Fin g,
          ((frobeniusEquiv k p).symm
              (PaperLib.Polynomial.generalCartierManinMatrix p m g f i j) •
            b i : Module.Dual k ↥(repartitionSpace k F))) =
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin g ↦ (i.1 + 1) * p - (j.1 + 1) ≤ (f ^ m).natDegree),
          ((frobeniusEquiv k p).symm
              (PaperLib.Polynomial.generalCartierManinMatrix p m g f i j) •
            b i : Module.Dual k ↥(repartitionSpace k F)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      rw [Finset.mem_filter, not_and, not_le] at hi
      have hcoeff0 : PaperLib.Polynomial.generalCartierManinMatrix p m g f i j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hi (Finset.mem_univ i))
      rw [hcoeff0, map_zero, zero_smul]
    simp_rw [SetLike.val_smul] at hflt_r ⊢
    rw [hflt_r]
    let toIdx (l : ℕ) : Fin g :=
      if h : l ≤ (f ^ m).natDegree ∧ (l + j.1) % p = p - 1 then
        ⟨(l + j.1 + 1) / p - 1, by
          obtain ⟨i, hi⟩ := hyperelliptic_cartier_index_of_mod hp2 hfdeg j h.1 h.2
          rw [← hi, (hyperelliptic_cartier_mod_of_eq hp2 hgp i j).2]
          exact i.2⟩
      else j
    have htoIdx_eq {l : ℕ} (hl1 : l ≤ (f ^ m).natDegree) (hl2 : (l + j.1) % p = p - 1) :
        (toIdx l).1 = (l + j.1 + 1) / p - 1 := by
      dsimp only [toIdx]
      split_ifs with hcond
      · rfl
      · exact (hcond ⟨hl1, hl2⟩).elim
    refine Finset.sum_nbij' toIdx (fun i ↦ (i.1 + 1) * p - (j.1 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hl
      obtain ⟨i, hi⟩ := hyperelliptic_cartier_index_of_mod hp2 hfdeg j hl.1 hl.2
      have hdiv : (toIdx l).1 = i.1 := by
        rw [htoIdx_eq hl.1 hl.2, ← hi]
        exact (hyperelliptic_cartier_mod_of_eq hp2 hgp i j).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [hdiv, hi] using hl.1⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨hi.2, (hyperelliptic_cartier_mod_of_eq hp2 hgp i j).1⟩
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hl
      obtain ⟨i, hi⟩ := hyperelliptic_cartier_index_of_mod hp2 hfdeg j hl.1 hl.2
      have hdiv : (toIdx l).1 = i.1 := by
        rw [htoIdx_eq hl.1 hl.2, ← hi]
        exact (hyperelliptic_cartier_mod_of_eq hp2 hgp i j).2
      simp only [hdiv, hi]
    · intro i hi
      rw [Finset.mem_filter] at hi
      ext
      rw [htoIdx_eq hi.2 (hyperelliptic_cartier_mod_of_eq hp2 hgp i j).1]
      exact (hyperelliptic_cartier_mod_of_eq hp2 hgp i j).2
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hl
      obtain ⟨i, hi⟩ := hyperelliptic_cartier_index_of_mod hp2 hfdeg j hl.1 hl.2
      have hdiv : (toIdx l).1 = i.1 := by
        rw [htoIdx_eq hl.1 hl.2, ← hi]
        exact (hyperelliptic_cartier_mod_of_eq hp2 hgp i j).2
      rw [hb_coe, PaperLib.Polynomial.generalCartierManinMatrix_apply, ← htoIdx_eq hl.1 hl.2,
        hdiv, hi]
  ext i j
  rw [PaperLib.FunctionField.cartierMatrix_def, regularCartierIterate_one_apply, hCb j, map_sum,
    Finset.sum_apply', Finset.sum_eq_single i]
  · rw [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, Matrix.map_apply]
  · intro l _ hli
    rw [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hli.symm, smul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma matrix_rank_eq_card_iff_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] (M : Matrix n n K) :
    M.rank = Fintype.card n ↔ M.det ≠ 0 := by
  classical
  have hfin : Module.finrank K (LinearMap.range M.mulVecLin) +
      Module.finrank K (LinearMap.ker M.mulVecLin) = Fintype.card n := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]
  constructor
  · intro hr
    rw [Matrix.rank] at hr
    have hker : LinearMap.ker M.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp hker
    have hbij : Function.Bijective M.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective M.mulVecLin hbij
    let N : Matrix n n K := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : M * N = 1 := Matrix.toLin'.injective <| by
      ext v i
      change (M * N).mulVec (Pi.single v 1) i = (1 : Matrix n n K).mulVec (Pi.single v 1) i
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      have hN : N.mulVec (Pi.single v 1) = e.symm (Pi.single v 1) := by
        rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
        rfl
      rw [hN]
      exact congrFun (e.apply_symm_apply (Pi.single v 1)) i
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  · intro hdet
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    rcases hunit with ⟨u, rfl⟩
    have hinj : Function.Injective (u : Matrix n n K).mulVecLin := by
      intro x y hxy
      have h1 := congrArg (fun v ↦ (u⁻¹ : Matrix n n K).mulVec v) hxy
      simpa [Matrix.mulVec_mulVec] using h1
    have hker : Module.finrank K (LinearMap.ker (u : Matrix n n K).mulVecLin) = 0 :=
      Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj)
    rw [Matrix.rank]
    omega

/-- **Cartier rank criterion for odd-degree hyperelliptic curves**: over a perfect field `k` of
odd prime characteristic `p` with `g ≤ p`, the Cartier rank `rk(C)` of `y^2 = f(x)` equals its
genus `g` if and only if the general Cartier–Manin matrix
`PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f` has nonzero determinant. -/
theorem cartierRank_eq_genus_iff_det_generalCartierManinMatrix_ne_zero
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) {g : ℕ} (hgp : g ≤ p)
    {f : k[X]} (hf : Squarefree f) (hfdeg : f.natDegree = 2 * g + 1)
    {y : Fˣ} (hgen : (RatFunc k)⟮(y : F)⟯ = ⊤)
    (hy : (y : F) ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    PaperLib.FunctionField.cartierRank k F p 1 = TauCeti.genus k F ↔
      (PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f).det ≠ 0 := by
  have h2 := two_ne_zero_of_charP k p hp2
  let b := hyperellipticRegularDifferentialBasis h2 hf hfdeg hgen hy
  have hgenus : TauCeti.genus k F = g := by
    rw [genus_eq_of_sq_eq h2 hf (by omega : 0 < f.natDegree) hgen hy, hfdeg]
    omega
  rw [← PaperLib.FunctionField.rank_cartierMatrix b p 1, hgenus]
  have hrk := matrix_rank_eq_card_iff_det_ne_zero (PaperLib.FunctionField.cartierMatrix b p 1)
  rw [Fintype.card_fin] at hrk
  refine hrk.trans ?_
  rw [cartierMatrix_hyperellipticRegularDifferentialBasis p hp2 hgp hf hfdeg hgen hy]
  change ((RingHom.mapMatrix (frobeniusEquiv k p).symm.toRingHom)
    (PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f)).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  exact map_ne_zero_iff (frobeniusEquiv k p).symm.toRingHom (frobeniusEquiv k p).symm.injective

end CartierMatrixFormula

section GeometricOrdinarity

/-- The defining quadratic polynomial `X^2 - C (algebraMap K[X] (RatFunc K) f)` over `RatFunc K`
for a hyperelliptic curve `y^2 = f(x)`. -/
@[expose] def HyperellipticModelPoly {K : Type*} [Field K] (f : K[X]) : (RatFunc K)[X] :=
  Polynomial.X ^ 2 - Polynomial.C (algebraMap K[X] (RatFunc K) f)

/-- Definitional unfolding of `HyperellipticModelPoly`. -/
theorem HyperellipticModelPoly_def {K : Type*} [Field K] (f : K[X]) :
    HyperellipticModelPoly f =
      Polynomial.X ^ 2 - Polynomial.C (algebraMap K[X] (RatFunc K) f) :=
  rfl

/-- `HyperellipticModelPoly f` is irreducible over `RatFunc K` whenever `f` has odd degree. -/
theorem irreducible_hyperellipticModelPoly_of_odd {K : Type*} [Field K] {f : K[X]}
    (hodd : Odd f.natDegree) : Irreducible (HyperellipticModelPoly f) := by
  rw [HyperellipticModelPoly_def]
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  have hord := congrArg (Place.infty K).ord hb
  simp only [Place.ord_pow, Place.ord_infty, RatFunc.intDegree_polynomial] at hord
  rcases hodd with ⟨g, hg⟩
  rw [hg] at hord
  push_cast at hord
  omega

/-- `HyperellipticModelPoly f` is irreducible over `RatFunc K` whenever `f` has degree `2 * g + 1`.
-/
theorem irreducible_hyperellipticModelPoly {K : Type*} [Field K] {g : ℕ} {f : K[X]}
    (hfdeg : f.natDegree = 2 * g + 1) : Irreducible (HyperellipticModelPoly f) :=
  irreducible_hyperellipticModelPoly_of_odd (odd_natDegree_of_eq_two_mul_add_one hfdeg)

/-- The function field of the hyperelliptic model `y^2 = f(x)` over `K`, constructed as
`AdjoinRoot (HyperellipticModelPoly f)` over `RatFunc K`. -/
abbrev HyperellipticFunctionField {K : Type*} [Field K] (f : K[X]) :=
  AdjoinRoot (HyperellipticModelPoly f)

/-- The canonical `y`-coordinate `AdjoinRoot.root (HyperellipticModelPoly f)` in
`HyperellipticFunctionField f`. -/
@[expose] def hyperellipticGenY {K : Type*} [Field K] (f : K[X]) : HyperellipticFunctionField f :=
  AdjoinRoot.root (HyperellipticModelPoly f)

/-- Definitional unfolding of `hyperellipticGenY`. -/
theorem hyperellipticGenY_def {K : Type*} [Field K] (f : K[X]) :
    hyperellipticGenY f = AdjoinRoot.root (HyperellipticModelPoly f) :=
  rfl

@[simp, grind =]
theorem hyperellipticGenY_sq {K : Type*} [Field K] (f : K[X]) :
    hyperellipticGenY f ^ 2 =
      algebraMap (RatFunc K) (HyperellipticFunctionField f)
        (algebraMap K[X] (RatFunc K) f) := by
  have hroot := root_X_pow_sub_C_pow 2 (algebraMap K[X] (RatFunc K) f)
  rw [← HyperellipticModelPoly_def] at hroot
  simpa only [hyperellipticGenY_def, AdjoinRoot.algebraMap_eq] using hroot

@[simp]
theorem hyperellipticGenY_ne_zero {K : Type*} [Field K] (f : K[X]) :
    hyperellipticGenY f ≠ 0 := by
  have hroot := _root_.root_X_pow_sub_C_ne_zero (by decide : 1 < (2 : ℕ))
    (algebraMap K[X] (RatFunc K) f)
  rw [← HyperellipticModelPoly_def] at hroot
  simpa only [hyperellipticGenY_def] using hroot

@[simp, grind =]
theorem adjoin_hyperellipticGenY_eq_top {K : Type*} [Field K] (f : K[X])
    [Fact (Irreducible (HyperellipticModelPoly f))] :
    (RatFunc K)⟮hyperellipticGenY f⟯ = ⊤ := by
  rw [hyperellipticGenY_def]
  exact IntermediateField.adjoin_root_eq_top (HyperellipticModelPoly f)

private theorem cartierRank_hyperellipticFunctionField_eq_iff
    {p g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hgp : g ≤ p)
    {K : Type*} [Field K] [PerfectField K] [CharP K p]
    {f : K[X]} (hf : Squarefree f) (hfdeg : f.natDegree = 2 * g + 1) :
    let _ : Fact (Irreducible (HyperellipticModelPoly f)) :=
      ⟨irreducible_hyperellipticModelPoly hfdeg⟩
    PaperLib.FunctionField.cartierRank K (HyperellipticFunctionField f) p 1 = g ↔
      (PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f).det ≠ 0 := by
  intro _
  set F := HyperellipticFunctionField f
  let y : Fˣ := Units.mk0 (hyperellipticGenY f) (hyperellipticGenY_ne_zero f)
  have h2 := two_ne_zero_of_charP K p hp2
  have hgenus : TauCeti.genus K F = g := by
    rw [genus_eq_of_sq_eq h2 hf (by omega : 0 < f.natDegree)
      (adjoin_hyperellipticGenY_eq_top f) (hyperellipticGenY_sq f), hfdeg]
    omega
  conv_lhs => rw [← hgenus]
  exact @cartierRank_eq_genus_iff_det_generalCartierManinMatrix_ne_zero K F
    _ _ _ _ _ _ p _ _ hp2 g hgp f hf hfdeg y
    (adjoin_hyperellipticGenY_eq_top f) (hyperellipticGenY_sq f)

/-- **Geometric ordinarity of a hyperelliptic model**: over a field `K` of prime characteristic `p`,
a polynomial `f : K[X]` defines an ordinary hyperelliptic model of genus `g` if after base change
to `Kbar = AlgebraicClosure K`, the Cartier rank `rk(C)` of `HyperellipticFunctionField fbar`
equals `g`. -/
def IsOrdinaryHyperellipticModel (p g : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (f : K[X]) : Prop :=
  let Kbar := AlgebraicClosure K
  let _ : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  ∃ h : Irreducible (HyperellipticModelPoly (f.map (algebraMap K Kbar))),
    let _ : Fact (Irreducible (HyperellipticModelPoly (f.map (algebraMap K Kbar)))) := ⟨h⟩
    PaperLib.FunctionField.cartierRank Kbar
      (HyperellipticFunctionField (f.map (algebraMap K Kbar))) p 1 = g

/-- Characterization of `IsOrdinaryHyperellipticModel` given irreducibility over
`AlgebraicClosure K`. -/
theorem isOrdinaryHyperellipticModel_iff {p g : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [CharP K p] {f : K[X]}
    (hirr : Irreducible
      (HyperellipticModelPoly (f.map (algebraMap K (AlgebraicClosure K))))) :
    IsOrdinaryHyperellipticModel p g f ↔
      let _ : CharP (AlgebraicClosure K) p :=
        charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
      let _ : Fact (Irreducible
        (HyperellipticModelPoly (f.map (algebraMap K (AlgebraicClosure K))))) := ⟨hirr⟩
      PaperLib.FunctionField.cartierRank (AlgebraicClosure K)
        (HyperellipticFunctionField (f.map (algebraMap K (AlgebraicClosure K)))) p 1 = g :=
  ⟨fun ⟨_, hrank⟩ ↦ hrank, fun hrank ↦ ⟨hirr, hrank⟩⟩

/-- **Determinant criterion for geometric ordinarity**: over an arbitrary field `K` of odd prime
characteristic `p` with `g ≤ p`, a separable polynomial `f : K[X]` of degree `2 * g + 1` defines an
ordinary hyperelliptic model of genus `g` if and only if
`PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f` has nonzero determinant. -/
theorem isOrdinaryHyperellipticModel_iff_det_ne_zero {p g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hgp : g ≤ p) {K : Type*} [Field K] [CharP K p] {f : K[X]}
    (hf : f.Separable) (hfdeg : f.natDegree = 2 * g + 1) :
    IsOrdinaryHyperellipticModel p g f ↔
      (PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f).det ≠ 0 := by
  let ι := algebraMap K (AlgebraicClosure K)
  let _ : CharP (AlgebraicClosure K) p := charP_of_injective_algebraMap ι.injective p
  have hfbar_deg : (f.map ι).natDegree = 2 * g + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hfdeg]
  have hfbar_sq : Squarefree (f.map ι) := hf.map.squarefree
  rw [isOrdinaryHyperellipticModel_iff (irreducible_hyperellipticModelPoly hfbar_deg)]
  exact (cartierRank_hyperellipticFunctionField_eq_iff hp2 hgp hfbar_sq hfbar_deg).trans (by
    rw [PaperLib.Polynomial.generalCartierManinMatrix_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det ι
        (PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f),
      map_ne_zero_iff _ ι.injective])

/-- **Determinant criterion for geometric ordinarity over a perfect field**: over a perfect field
`K` of odd prime characteristic `p` with `g ≤ p`, a squarefree polynomial `f : K[X]` of degree
`2 * g + 1` defines an ordinary hyperelliptic model of genus `g` if and only if
`PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f` has nonzero determinant. -/
theorem isOrdinaryHyperellipticModel_iff_det_ne_zero_of_squarefree {p g : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hgp : g ≤ p) {K : Type*} [Field K] [PerfectField K] [CharP K p]
    {f : K[X]} (hf : Squarefree f) (hfdeg : f.natDegree = 2 * g + 1) :
    IsOrdinaryHyperellipticModel p g f ↔
      (PaperLib.Polynomial.generalCartierManinMatrix p ((p - 1) / 2) g f).det ≠ 0 :=
  isOrdinaryHyperellipticModel_iff_det_ne_zero hp2 hgp
    (PerfectField.separable_iff_squarefree.mpr hf) hfdeg

end GeometricOrdinarity

section ZMod5Witnesses

private lemma zmod5_ordinary_poly_separable :
    (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 5)[X]).Separable := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [Polynomial.separable_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one,
    Nat.cast_ofNat, Nat.reduceSub, h5, map_zero, zero_mul, zero_add, add_zero, pow_one,
    Polynomial.C_ofNat]
  refine ⟨(3 * Polynomial.X + 1 : (ZMod 5)[X]),
    2 * (1 + (2 * Polynomial.X + 4) *
      (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 3)), ?_⟩
  have hid :
      ((3 * Polynomial.X + 1) * (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) +
        2 * (1 + (2 * Polynomial.X + 4) *
          (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 3)) *
          (3 * Polynomial.X ^ 2 + 2 * Polynomial.X) : ℤ[X]).map (Int.castRingHom (ZMod 5)) =
      (1 : ℤ[X]).map (Int.castRingHom (ZMod 5)) := by
    have hpoly :
        ((3 * Polynomial.X + 1) * (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) +
          2 * (1 + (2 * Polynomial.X + 4) *
            (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 3)) *
            (3 * Polynomial.X ^ 2 + 2 * Polynomial.X) : ℤ[X]) =
        1 + 5 * (11 * Polynomial.X + 27 * Polynomial.X ^ 2 + 24 * Polynomial.X ^ 3 +
          15 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6) := by ring
    have h5P : (5 : (ZMod 5)[X]) = 0 := by
      rw [← Polynomial.C_ofNat, h5, map_zero]
    rw [hpoly]
    simp [h5P]
  simpa using hid

private lemma zmod5_superspecial_poly_separable :
    (Polynomial.X ^ 5 + Polynomial.X + 1 : (ZMod 5)[X]).Separable := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [Polynomial.separable_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_X,
    Polynomial.derivative_one, Nat.cast_ofNat, Nat.reduceSub, h5, map_zero, zero_mul, zero_add,
    add_zero]
  exact ⟨0, 1, by ring⟩

/-- **Ordinary genus-`2` hyperelliptic witness over `ZMod 5`**: the curve
`y^2 = x^5 + x^3 + x^2 + 1` over `ZMod 5` has Cartier–Manin matrix
`[[1, 2], [0, 2]]` of determinant `2 ≠ 0` and is geometrically ordinary. -/
private theorem isOrdinaryHyperellipticModel_zmod5_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    IsOrdinaryHyperellipticModel 5 2
      (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 5)[X]) := by
  intro _
  set f : (ZMod 5)[X] := Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
  have hfdeg : f.natDegree = 2 * 2 + 1 := by
    dsimp only [f]
    compute_degree!
  rw [isOrdinaryHyperellipticModel_iff_det_ne_zero (by decide) (by decide)
    zmod5_ordinary_poly_separable hfdeg]
  have hsq : f ^ ((5 - 1) / 2) =
      (Polynomial.X ^ 10 + 2 * Polynomial.X ^ 8 + 2 * Polynomial.X ^ 7 + Polynomial.X ^ 6 +
        4 * Polynomial.X ^ 5 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 5)) := by
    have hfZ : f = (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : ℤ[X]).map
        (Int.castRingHom (ZMod 5)) := by simp [f]
    rw [hfZ, ← Polynomial.map_pow]
    congr 1
    ring
  set M := PaperLib.Polynomial.generalCartierManinMatrix 5 ((5 - 1) / 2) 2 f
  have h00 : M 0 0 = 1 := by
    simp only [M, PaperLib.Polynomial.generalCartierManinMatrix_apply, hsq, Polynomial.coeff_map]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
  have h01 : M 0 1 = 2 := by
    simp only [M, PaperLib.Polynomial.generalCartierManinMatrix_apply, hsq, Polynomial.coeff_map]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
  have h10 : M 1 0 = 0 := by
    simp only [M, PaperLib.Polynomial.generalCartierManinMatrix_apply, hsq, Polynomial.coeff_map]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
  have h11 : M 1 1 = 2 := by
    simp only [M, PaperLib.Polynomial.generalCartierManinMatrix_apply, hsq, Polynomial.coeff_map]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  decide

/-- **Non-ordinary genus-`2` hyperelliptic witness over `ZMod 5`**: the curve
`y^2 = x^5 + x + 1` over `ZMod 5` has vanishing Cartier–Manin matrix and is not ordinary. -/
private theorem not_isOrdinaryHyperellipticModel_zmod5_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ IsOrdinaryHyperellipticModel 5 2
      (Polynomial.X ^ 5 + Polynomial.X + 1 : (ZMod 5)[X]) := by
  intro _
  set f : (ZMod 5)[X] := Polynomial.X ^ 5 + Polynomial.X + 1
  have hfdeg : f.natDegree = 2 * 2 + 1 := by
    dsimp only [f]
    compute_degree!
  rw [isOrdinaryHyperellipticModel_iff_det_ne_zero (by decide) (by decide)
    zmod5_superspecial_poly_separable hfdeg, not_not]
  have hsq : f ^ ((5 - 1) / 2) =
      (Polynomial.X ^ 10 + 2 * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 5 +
        Polynomial.X ^ 2 + 2 * Polynomial.X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 5)) := by
    have hfZ : f = (Polynomial.X ^ 5 + Polynomial.X + 1 : ℤ[X]).map
        (Int.castRingHom (ZMod 5)) := by simp [f]
    rw [hfZ, ← Polynomial.map_pow]
    congr 1
    ring
  set M := PaperLib.Polynomial.generalCartierManinMatrix 5 ((5 - 1) / 2) 2 f
  have h00 : M 0 0 = 0 := by
    simp only [M, PaperLib.Polynomial.generalCartierManinMatrix_apply, hsq, Polynomial.coeff_map]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
  have h01 : M 0 1 = 0 := by
    simp only [M, PaperLib.Polynomial.generalCartierManinMatrix_apply, hsq, Polynomial.coeff_map]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
  have h10 : M 1 0 = 0 := by
    simp only [M, PaperLib.Polynomial.generalCartierManinMatrix_apply, hsq, Polynomial.coeff_map]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
  have h11 : M 1 1 = 0 := by
    simp only [M, PaperLib.Polynomial.generalCartierManinMatrix_apply, hsq, Polynomial.coeff_map]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  decide

end ZMod5Witnesses

end PaperLib.AlgebraicGeometry.HyperellipticCurve
