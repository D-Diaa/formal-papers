module

public import PaperLib.RingTheory.Derivation.HochschildCohomology
public import PaperLib.RingTheory.WeylAlgebra.GeneralizedWeylAlgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Quantum Generalized Weyl Algebras and Kitchin's Derivation Theorem

Specialization of degree-one generalized Weyl algebras $D(\sigma, a)$ to the Laurent polynomial
ring $K[t^{\pm 1}]$ with multiplicative scaling $\sigma_\gamma(t) = \gamma t$
($\gamma \in K^\times$):

1. **Scaling automorphism, quantum GWAs, and scalar derivations**:
   `PaperLib.LaurentPolynomial.rescaleAlgEquiv`, `PaperLib.RingTheory.QuantumGWA K γ a`, canonical
   generators (`t`, `tInv`, `tUnit`, `x`, `y`), generation by $\{t, t^{-1}, x, y\}$
   (`adjoin_t_tInv_x_y_eq_top`), derivation extensionality (`ext_derivation`), and
   $\mathbb{Z}$-grading scalar derivations `scalarDerivation` ($\delta_\lambda$).
2. **Center**: over an integral domain $K$ with $\gamma \in K^\times$ of infinite order,
   $Z(K[t^{\pm 1}](\sigma_\gamma, a)) = K \cdot 1$ (`center_eq_bot`, `center_eq_bot_of_ne_zero`).
3. **Laurent derivations**: $D(t) = \mu t$ implies $D(t^m) = m \mu\, t^m$ (`derivation_ι_T`) and
   $D(p(t)) = \mu t p'(t)$ (`derivation_ι_eq_derivative`).
4. **Kitchin's derivation theorem**: over `[Field K] [CharZero K]` with $\gamma \in K^\times$ of
   infinite order and $|\mathrm{supp}(a)| \ge 2$, every $K$-derivation decomposes uniquely modulo
   inner derivations as $\mathrm{ad}_u + \delta_\lambda$ (`exists_inner_add_scalarDerivation`,
   `scalarDerivation_eq_innerDerivation_iff`), giving $K \simeq_K \mathrm{HH}^1(A)$
   (`firstHochschildCohomologyLinearEquiv`) and $\dim_K \mathrm{HH}^1(A) = 1$
   (`finrank_firstHochschildCohomology`), plus a rational benchmark at $\gamma = 2, a = 1 + t$.
5. **Quantum torus sharpness at $a = 1$**: over `[CommRing K] [Nontrivial K]`, the derivation
   `torusLogTDerivation` ($t \mapsto t$, $x, y \mapsto 0$) lies outside
   $\mathrm{InnDer}_K + K \delta_1$
   (`not_exists_inner_add_scalarDerivation_torusLogTDerivation`).

## Main declarations

- `PaperLib.LaurentPolynomial.rescaleAlgEquiv`,
  `PaperLib.LaurentPolynomial.rescaleAlgEquiv_zpow_T`,
  `PaperLib.LaurentPolynomial.coeff_rescaleAlgEquiv`
- `PaperLib.RingTheory.QuantumGWA`, `PaperLib.RingTheory.QuantumGWA.ι`,
  `PaperLib.RingTheory.QuantumGWA.x`, `PaperLib.RingTheory.QuantumGWA.y`,
  `PaperLib.RingTheory.QuantumGWA.t`, `PaperLib.RingTheory.QuantumGWA.tInv`,
  `PaperLib.RingTheory.QuantumGWA.tUnit`, `PaperLib.RingTheory.QuantumGWA.genPow`,
  `PaperLib.RingTheory.QuantumGWA.leftBasis`, `PaperLib.RingTheory.QuantumGWA.lift`,
  `PaperLib.RingTheory.QuantumGWA.adjoin_t_tInv_x_y_eq_top`,
  `PaperLib.RingTheory.QuantumGWA.ext_derivation`
- `PaperLib.RingTheory.QuantumGWA.scalarDerivation`,
  `PaperLib.RingTheory.QuantumGWA.eq_scalarDerivation_iff`
- `PaperLib.RingTheory.QuantumGWA.isDomain`, `PaperLib.RingTheory.QuantumGWA.center_eq_bot`,
  `PaperLib.RingTheory.QuantumGWA.center_eq_bot_of_ne_zero`
- `PaperLib.RingTheory.QuantumGWA.derivation_ι_T`,
  `PaperLib.RingTheory.QuantumGWA.derivation_ι_eq_derivative`
- `PaperLib.RingTheory.QuantumGWA.scalarDerivation_eq_innerDerivation_iff`,
  `PaperLib.RingTheory.QuantumGWA.exists_inner_add_scalarDerivation`,
  `PaperLib.RingTheory.QuantumGWA.isCompl_innerDerivationIdeal_range_scalarDerivation`,
  `PaperLib.RingTheory.QuantumGWA.firstHochschildCohomologyLinearEquiv`,
  `PaperLib.RingTheory.QuantumGWA.finite_firstHochschildCohomology`,
  `PaperLib.RingTheory.QuantumGWA.finrank_firstHochschildCohomology`
- `PaperLib.RingTheory.QuantumGWA.torusLogTDerivation`,
  `PaperLib.RingTheory.QuantumGWA.eq_torusLogTDerivation_iff`,
  `PaperLib.RingTheory.QuantumGWA.not_exists_inner_add_scalarDerivation_torusLogTDerivation`

## References

- A. P. Kitchin, *Derivations of quantum and involution generalized Weyl algebras*,
  Journal of Algebra and Its Applications 23 (2024), no. 4 (online 2022),
  doi:10.1142/S0219498824500762, arXiv:2107.14189.
- L. Richard and A. Solotar, *Isomorphisms between quantum generalized Weyl algebras*,
  Journal of Algebra and Its Applications (2006), doi:10.1142/S0219498806001685,
  arXiv:math/0402413.
- A. Solotar, M. Suárez-Alvarez, and Q. Vivas, *Hochschild homology and cohomology of Generalized
  Weyl algebras: the quantum case*, Annales de l'Institut Fourier (2013),
  doi:10.5802/aif.2780, arXiv:1106.5289.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*,
  American Mathematical Society, Providence, RI, 2001, doi:10.1090/gsm/030.
- C. Kassel, *Quantum groups*, Springer-Verlag, New York, 1995,
  doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR 1321145.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PaperLib

/-! ### 1. Scaling Automorphism on Laurent Polynomials -/

namespace LaurentPolynomial
section RescaleAlgEquiv
open _root_.LaurentPolynomial
variable (K : Type*) [CommRing K]

/-- Multiplicative scaling $K$-algebra automorphism $\sigma_\gamma : K[T^{\pm 1}] \simeq_K
K[T^{\pm 1}]$ sending $T^m \mapsto \gamma^m T^m$ with inverse $\sigma_{\gamma^{-1}}$. -/
noncomputable def rescaleAlgEquiv (γ : Kˣ) : LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K :=
  AlgEquiv.ofAlgHom (rescale K γ) (rescale K γ⁻¹)
    (AlgHom.ext fun p ↦ by simp) (AlgHom.ext fun p ↦ by simp)

/-- Definitional construction of `PaperLib.LaurentPolynomial.rescaleAlgEquiv` from
`LaurentPolynomial.rescale` at `γ` and `γ⁻¹`. -/
theorem rescaleAlgEquiv_def (γ : Kˣ) :
    rescaleAlgEquiv K γ = AlgEquiv.ofAlgHom (rescale K γ) (rescale K γ⁻¹)
      (AlgHom.ext fun p ↦ by simp) (AlgHom.ext fun p ↦ by simp) := by rfl

variable {K}

@[simp, grind =] theorem rescaleAlgEquiv_apply (γ : Kˣ) (p : LaurentPolynomial K) :
    rescaleAlgEquiv K γ p = rescale K γ p := by rfl

/-- The inverse of $\sigma_\gamma$ is $\sigma_{\gamma^{-1}}$. -/
@[simp, grind =] theorem rescaleAlgEquiv_symm (γ : Kˣ) :
    (rescaleAlgEquiv K γ).symm = rescaleAlgEquiv K γ⁻¹ := AlgEquiv.ext fun _ ↦ rfl

@[simp, grind =] theorem rescaleAlgEquiv_one :
    rescaleAlgEquiv K (1 : Kˣ) = AlgEquiv.refl :=
  AlgEquiv.ext fun p ↦ by change rescale K 1 p = p; rw [rescale_one, AlgHom.id_apply]

/-- Composition of scaling automorphisms corresponds to multiplication of scaling units. -/
theorem rescaleAlgEquiv_mul (γ δ : Kˣ) :
    rescaleAlgEquiv K (γ * δ) = rescaleAlgEquiv K γ * rescaleAlgEquiv K δ :=
  AlgEquiv.ext fun p ↦ (rescale_rescale γ δ p).symm

/-- Iterating `rescaleAlgEquiv K γ` an integer number of times rescales by `γ ^ n`. -/
theorem rescaleAlgEquiv_zpow (γ : Kˣ) (n : ℤ) :
    rescaleAlgEquiv K γ ^ n = rescaleAlgEquiv K (γ ^ n) := by
  let φ : Kˣ →* (LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K) :=
    { toFun := rescaleAlgEquiv K, map_one' := rescaleAlgEquiv_one, map_mul' := rescaleAlgEquiv_mul }
  exact (φ.map_zpow γ n).symm

/-- Action of `rescaleAlgEquiv K γ` on a Laurent monomial $T^m$. -/
theorem rescaleAlgEquiv_T (γ : Kˣ) (m : ℤ) :
    rescaleAlgEquiv K γ (T m) = C ((γ ^ m : Kˣ) : K) * T m := rescale_T γ m

/-- `rescaleAlgEquiv K γ` fixes constant Laurent polynomials. -/
theorem rescaleAlgEquiv_C (γ : Kˣ) (r : K) : rescaleAlgEquiv K γ (C r) = C r := rescale_C γ r

@[simp, grind =] theorem rescaleAlgEquiv_zpow_T (γ : Kˣ) (n m : ℤ) :
    (rescaleAlgEquiv K γ ^ n) (T m) = C ((γ ^ (n * m) : Kˣ) : K) * T m := by
  rw [rescaleAlgEquiv_zpow, rescaleAlgEquiv_T, zpow_mul]

/-- Coefficient formula for `PaperLib.LaurentPolynomial.rescaleAlgEquiv`. -/
theorem coeff_rescaleAlgEquiv (γ : Kˣ) (p : LaurentPolynomial K) (m : ℤ) :
    (rescaleAlgEquiv K γ p).coeff m = ((γ ^ m : Kˣ) : K) * p.coeff m := by
  rw [rescaleAlgEquiv_apply]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq, mul_add]
  | C_mul_T k r =>
    rw [map_mul, rescale_C, rescale_T, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_C_mul, T_apply]
    split_ifs with h
    · subst h; ring
    · simp

end RescaleAlgEquiv
end LaurentPolynomial

/-! ### 2. Quantum Generalized Weyl Algebras and Scalar Derivations -/

namespace RingTheory

/-- The quantum generalized Weyl algebra $K[t^{\pm 1}](\sigma_\gamma, a)$ over `[CommRing K]`
associated to $\gamma \in K^\times$ and $a \in K[t^{\pm 1}]$. -/
abbrev QuantumGWA (K : Type*) [CommRing K] (γ : Kˣ) (a : LaurentPolynomial K) : Type _ :=
  GeneralizedWeylAlgebra K (LaurentPolynomial.rescaleAlgEquiv K γ) a

namespace QuantumGWA

section GeneratorsAndScalarDerivation
variable {K : Type*} [CommRing K]

/-- Canonical $K$-algebra embedding $\iota : K[t^{\pm 1}] \to K[t^{\pm 1}](\sigma_\gamma, a)$. -/
noncomputable abbrev ι (γ : Kˣ) (a : LaurentPolynomial K) :
    LaurentPolynomial K →ₐ[K] QuantumGWA K γ a :=
  GeneralizedWeylAlgebra.ι (LaurentPolynomial.rescaleAlgEquiv K γ) a

/-- Positive degree-$1$ generator $x \in K[t^{\pm 1}](\sigma_\gamma, a)$. -/
noncomputable abbrev x (γ : Kˣ) (a : LaurentPolynomial K) : QuantumGWA K γ a :=
  GeneralizedWeylAlgebra.x (LaurentPolynomial.rescaleAlgEquiv K γ) a

/-- Negative degree-$(-1)$ generator $y \in K[t^{\pm 1}](\sigma_\gamma, a)$. -/
noncomputable abbrev y (γ : Kˣ) (a : LaurentPolynomial K) : QuantumGWA K γ a :=
  GeneralizedWeylAlgebra.y (LaurentPolynomial.rescaleAlgEquiv K γ) a

/-- Signed generator powers $v_n \in K[t^{\pm 1}](\sigma_\gamma, a)$ ($x^n$ for $n \ge 0$,
$y^{-n}$ for $n < 0$). -/
noncomputable abbrev genPow (γ : Kˣ) (a : LaurentPolynomial K) (n : ℤ) : QuantumGWA K γ a :=
  GeneralizedWeylAlgebra.genPow (LaurentPolynomial.rescaleAlgEquiv K γ) a n

/-- Left $K[t^{\pm 1}]$-module normal-form basis $\{v_n \mid n \in \mathbb{Z}\}$ of
`QuantumGWA K γ a`. -/
noncomputable abbrev leftBasis (γ : Kˣ) (a : LaurentPolynomial K) :
    Module.Basis ℤ (LaurentPolynomial K) (QuantumGWA K γ a) :=
  GeneralizedWeylAlgebra.leftBasis (LaurentPolynomial.rescaleAlgEquiv K γ) a

/-- Universal $K$-algebra homomorphism out of `QuantumGWA K γ a` associated to a GWA triple. -/
noncomputable abbrev lift {γ : Kˣ} {a : LaurentPolynomial K} {A : Type*} [Ring A] [Algebra K A]
    {f : LaurentPolynomial K →ₐ[K] A} {u v : A}
    (h : IsGWATriple (LaurentPolynomial.rescaleAlgEquiv K γ) a f u v) :
    QuantumGWA K γ a →ₐ[K] A :=
  GeneralizedWeylAlgebra.lift h

/-- Distinguished Laurent variable $t := \iota(T) \in K[t^{\pm 1}](\sigma_\gamma, a)$. -/
noncomputable def t (γ : Kˣ) (a : LaurentPolynomial K) : QuantumGWA K γ a :=
  ι γ a (LaurentPolynomial.T 1)

/-- Definitional unfolding of `QuantumGWA.t`. -/
theorem t_def (γ : Kˣ) (a : LaurentPolynomial K) : t γ a = ι γ a (LaurentPolynomial.T 1) := by rfl

/-- Inverse Laurent variable $t^{-1} := \iota(T^{-1}) \in K[t^{\pm 1}](\sigma_\gamma, a)$. -/
noncomputable def tInv (γ : Kˣ) (a : LaurentPolynomial K) : QuantumGWA K γ a :=
  ι γ a (LaurentPolynomial.T (-1))

/-- Definitional unfolding of `QuantumGWA.tInv`. -/
theorem tInv_def (γ : Kˣ) (a : LaurentPolynomial K) :
    tInv γ a = ι γ a (LaurentPolynomial.T (-1)) := by rfl

section BasicIdentities
variable {γ : Kˣ} {a : LaurentPolynomial K}

@[simp, grind =] theorem t_mul_tInv : t γ a * tInv γ a = 1 := by
  rw [t_def, tInv_def, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, map_one]

@[simp, grind =] theorem tInv_mul_t : tInv γ a * t γ a = 1 := by
  rw [t_def, tInv_def, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, map_one]

variable (γ a) in
/-- The Laurent generator $t$ bundled as a unit in $(K[t^{\pm 1}](\sigma_\gamma, a))^\times$ with
inverse $t^{-1}$. -/
noncomputable def tUnit : (QuantumGWA K γ a)ˣ :=
  ⟨t γ a, tInv γ a, t_mul_tInv, tInv_mul_t⟩

/-- Underlying value of `QuantumGWA.tUnit`. -/
theorem tUnit_def : (tUnit γ a : QuantumGWA K γ a) = t γ a := by rfl

@[simp, grind =] theorem val_tUnit : (tUnit γ a : QuantumGWA K γ a) = t γ a := by rfl

@[simp, grind =] theorem val_inv_tUnit : (↑(tUnit γ a)⁻¹ : QuantumGWA K γ a) = tInv γ a := by rfl

/-- Integer powers of `QuantumGWA.tUnit` embed the Laurent monomials $T^m$. -/
theorem val_zpow_tUnit (m : ℤ) :
    ((tUnit γ a ^ m : (QuantumGWA K γ a)ˣ) : QuantumGWA K γ a) = ι γ a (LaurentPolynomial.T m) := by
  have heq : tUnit γ a = Units.map (ι γ a).toMonoidHom (LaurentPolynomial.genericUnit K) :=
    Units.ext (by simp [t_def])
  rw [heq, ← map_zpow, Units.coe_map, LaurentPolynomial.genericUnit_zpow_val]; rfl

/-- Positive generator commutation $x t = \gamma t x$ in `QuantumGWA K γ a`. -/
theorem x_mul_t : x γ a * t γ a = (γ : K) • (t γ a * x γ a) := by
  rw [t_def, GeneralizedWeylAlgebra.x_mul_ι, LaurentPolynomial.rescaleAlgEquiv_T, zpow_one,
    ← LaurentPolynomial.smul_eq_C_mul, AlgHom.map_smul_of_tower, smul_mul_assoc]

/-- Negative generator commutation $y t = \gamma^{-1} t y$ in `QuantumGWA K γ a`. -/
theorem y_mul_t : y γ a * t γ a = ((γ⁻¹ : Kˣ) : K) • (t γ a * y γ a) := by
  rw [t_def, GeneralizedWeylAlgebra.y_mul_ι, LaurentPolynomial.rescaleAlgEquiv_symm,
    LaurentPolynomial.rescaleAlgEquiv_T, zpow_one, ← LaurentPolynomial.smul_eq_C_mul,
    AlgHom.map_smul_of_tower, smul_mul_assoc]

/-- Signed power commutation $v_n t = \gamma^n t v_n$ ($n \in \mathbb{Z}$) in `QuantumGWA K γ a`. -/
theorem genPow_mul_t (n : ℤ) :
    genPow γ a n * t γ a = ((γ ^ n : Kˣ) : K) • (t γ a * genPow γ a n) := by
  rw [t_def, GeneralizedWeylAlgebra.genPow_mul_ι, LaurentPolynomial.rescaleAlgEquiv_zpow_T,
    mul_one, ← LaurentPolynomial.smul_eq_C_mul, AlgHom.map_smul_of_tower, smul_mul_assoc]

private lemma ι_mul_genPow_mul_t (p : LaurentPolynomial K) (n : ℤ) :
    (ι γ a p * genPow γ a n) * t γ a =
      ι γ a (((γ ^ n : Kˣ) : K) • (LaurentPolynomial.T 1 * p)) * genPow γ a n := by
  rw [mul_assoc, genPow_mul_t, mul_smul_comm, ← mul_assoc, t_def, ← map_mul, ← smul_mul_assoc,
    ← AlgHom.map_smul_of_tower, mul_comm p]

private lemma leftBasis_repr_mul_t (z : QuantumGWA K γ a) (n : ℤ) :
    (leftBasis γ a).repr (z * t γ a) n =
      ((γ ^ n : Kˣ) : K) • (LaurentPolynomial.T 1 * (leftBasis γ a).repr z n) := by
  let proj : QuantumGWA K γ a →ₗ[K] LaurentPolynomial K :=
    ((Finsupp.lapply n).comp (leftBasis γ a).repr.toLinearMap).restrictScalars K
  change proj (z * t γ a) = _
  conv_lhs => rw [← GeneralizedWeylAlgebra.sum_leftBasis_repr z]
  rw [Finset.sum_mul, map_sum]
  simp_rw [ι_mul_genPow_mul_t, proj, LinearMap.restrictScalars_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
    GeneralizedWeylAlgebra.leftBasis_repr_ι_mul_genPow]
  by_cases hn : n ∈ ((leftBasis γ a).repr z).support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hm; exact Finsupp.single_eq_of_ne hm.symm
    · intro habs; exact absurd hn habs
  · rw [Finsupp.notMem_support_iff.mp hn, mul_zero, smul_zero]
    exact Finset.sum_eq_zero fun m hm ↦
      Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hm hn).symm

private lemma leftBasis_repr_t_mul (z : QuantumGWA K γ a) (n : ℤ) :
    (leftBasis γ a).repr (t γ a * z) n = LaurentPolynomial.T 1 * (leftBasis γ a).repr z n := by
  rw [t_def, ← GeneralizedWeylAlgebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

private lemma leftBasis_repr_innerDerivation_t (z : QuantumGWA K γ a) (n : ℤ) :
    (leftBasis γ a).repr
        ((TauCeti.innerDerivation K z : Module.End K (QuantumGWA K γ a)) (t γ a)) n =
      (((γ ^ n : Kˣ) : K) - 1) • (LaurentPolynomial.T 1 * (leftBasis γ a).repr z n) := by
  rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, map_sub, Finsupp.sub_apply,
    leftBasis_repr_mul_t, leftBasis_repr_t_mul, sub_smul, one_smul]

private lemma leftBasis_repr_smul_of_tower (r : K) (z : QuantumGWA K γ a) (n : ℤ) :
    (leftBasis γ a).repr (r • z) n = r • (leftBasis γ a).repr z n :=
  DFunLike.congr_fun (((leftBasis γ a).repr.restrictScalars K).map_smul r z) n

private lemma leftBasis_repr_ι_mul_x (p : LaurentPolynomial K) :
    (leftBasis γ a).repr (ι γ a p * x γ a) = Finsupp.single 1 p := by
  simpa only [GeneralizedWeylAlgebra.genPow_one] using
    GeneralizedWeylAlgebra.leftBasis_repr_ι_mul_genPow
      (σ := LaurentPolynomial.rescaleAlgEquiv K γ) (a := a) p 1

private lemma eq_ι_mul_genPow_of_repr_eq_zero {z : QuantumGWA K γ a} {k : ℤ}
    (h : ∀ n : ℤ, n ≠ k → (leftBasis γ a).repr z n = 0) :
    z = ι γ a ((leftBasis γ a).repr z k) * genPow γ a k := by
  apply (leftBasis γ a).repr.injective; refine Finsupp.ext fun n ↦ ?_
  rw [GeneralizedWeylAlgebra.leftBasis_repr_ι_mul_genPow]
  by_cases hnk : n = k
  · subst hnk; simp
  · rw [h n hnk, Finsupp.single_eq_of_ne hnk]

private lemma mem_derivationLieAlgebra_of_ι_mul_genPow {L : Module.End K (QuantumGWA K γ a)}
    (hhom : ∀ (p q : LaurentPolynomial K) (m n : ℤ),
      L ((ι γ a p * genPow γ a m) * (ι γ a q * genPow γ a n)) =
        L (ι γ a p * genPow γ a m) * (ι γ a q * genPow γ a n) +
          (ι γ a p * genPow γ a m) * L (ι γ a q * genPow γ a n)) :
    L ∈ TauCeti.derivationLieAlgebra K (QuantumGWA K γ a) := by
  rw [TauCeti.mem_derivationLieAlgebra]; intro z w
  conv_lhs =>
    rw [← GeneralizedWeylAlgebra.sum_leftBasis_repr z,
      ← GeneralizedWeylAlgebra.sum_leftBasis_repr w]
  conv_rhs =>
    rw [← GeneralizedWeylAlgebra.sum_leftBasis_repr z,
      ← GeneralizedWeylAlgebra.sum_leftBasis_repr w]
  simp only [Finset.sum_mul_sum, map_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ ↦ hhom _ _ m n

variable (γ a) in
/-- `QuantumGWA K γ a` is generated as a $K$-algebra by $\{t, t^{-1}, x, y\}$. -/
theorem adjoin_t_tInv_x_y_eq_top :
    Algebra.adjoin K {t γ a, tInv γ a, x γ a, y γ a} = ⊤ := by
  let S : Subalgebra K (QuantumGWA K γ a) := Algebra.adjoin K {t γ a, tInv γ a, x γ a, y γ a}
  have ht : t γ a ∈ S := Algebra.subset_adjoin (by simp)
  have htInv : tInv γ a ∈ S := Algebra.subset_adjoin (by simp)
  have hx : x γ a ∈ S := Algebra.subset_adjoin (by simp)
  have hy : y γ a ∈ S := Algebra.subset_adjoin (by simp)
  have hι : ∀ p : LaurentPolynomial K, ι γ a p ∈ S := fun p ↦ by
    induction p using LaurentPolynomial.induction_on with
    | h_C r => rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]; exact S.algebraMap_mem r
    | h_add h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
    | h_C_mul_T m r ih =>
      rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul, ← t_def]; exact S.mul_mem ih ht
    | h_C_mul_T_Z m r ih =>
      rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, map_mul, ← tInv_def]
      exact S.mul_mem ih htInv
  refine top_unique ?_
  rw [← GeneralizedWeylAlgebra.adjoin_ι_x_y_eq_top, Algebra.adjoin_le_iff]
  rintro z (⟨p, rfl⟩ | rfl | rfl)
  · exact hι p
  · exact hx
  · exact hy

/-- Two $K$-derivations of `QuantumGWA K γ a` agreeing on $t$, $x$, and $y$ are equal. -/
theorem ext_derivation {D₁ D₂ : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a)}
    (ht : (D₁ : Module.End K (QuantumGWA K γ a)) (t γ a) =
      (D₂ : Module.End K (QuantumGWA K γ a)) (t γ a))
    (hx : (D₁ : Module.End K (QuantumGWA K γ a)) (x γ a) =
      (D₂ : Module.End K (QuantumGWA K γ a)) (x γ a))
    (hy : (D₁ : Module.End K (QuantumGWA K γ a)) (y γ a) =
      (D₂ : Module.End K (QuantumGWA K γ a)) (y γ a)) : D₁ = D₂ := by
  refine TauCeti.derivationLieAlgebra.ext_of_adjoin_eq_top (adjoin_t_tInv_x_y_eq_top γ a) ?_
  rintro s (rfl | rfl | rfl | rfl)
  · exact ht
  · have h₁ := TauCeti.derivationLieAlgebra.apply_units_inv D₁ (tUnit γ a)
    have h₂ := TauCeti.derivationLieAlgebra.apply_units_inv D₂ (tUnit γ a)
    simp only [val_inv_tUnit, val_tUnit] at h₁ h₂; rw [h₁, h₂, ht]
  · exact hx
  · exact hy

end BasicIdentities

private noncomputable def scalarDerivationEnd (γ : Kˣ) (a : LaurentPolynomial K) (c : K) :
    Module.End K (QuantumGWA K γ a) :=
  ((leftBasis γ a).constr K (fun n : ℤ ↦ (n • c) • genPow γ a n)).restrictScalars K

private lemma scalarDerivationEnd_ι_mul_genPow (γ : Kˣ) (a : LaurentPolynomial K) (c : K)
    (p : LaurentPolynomial K) (n : ℤ) :
    scalarDerivationEnd γ a c (ι γ a p * genPow γ a n) =
      (n • c) • (ι γ a p * genPow γ a n) := by
  have hb : leftBasis γ a n = genPow γ a n := GeneralizedWeylAlgebra.leftBasis_apply n
  unfold scalarDerivationEnd
  rw [LinearMap.restrictScalars_apply, ← GeneralizedWeylAlgebra.smul_def, ← hb, map_smul,
    Module.Basis.constr_basis, hb, smul_comm, GeneralizedWeylAlgebra.smul_def]

private lemma scalarDerivationEnd_mem_derivationLieAlgebra (γ : Kˣ) (a : LaurentPolynomial K)
    (c : K) : scalarDerivationEnd γ a c ∈ TauCeti.derivationLieAlgebra K (QuantumGWA K γ a) :=
  mem_derivationLieAlgebra_of_ι_mul_genPow fun p q m n ↦ by
    rw [GeneralizedWeylAlgebra.ι_mul_genPow_mul_ι_mul_genPow, scalarDerivationEnd_ι_mul_genPow,
      scalarDerivationEnd_ι_mul_genPow, scalarDerivationEnd_ι_mul_genPow,
      ← GeneralizedWeylAlgebra.ι_mul_genPow_mul_ι_mul_genPow, add_zsmul, add_smul,
      smul_mul_assoc, mul_smul_comm]

/-- The $K$-linear family of $\mathbb{Z}$-grading scalar derivations
$\delta : K \to \mathrm{Der}_K(K[t^{\pm 1}](\sigma_\gamma, a))$, $\lambda \mapsto \delta_\lambda$,
acting on homogeneous degree-$n$ elements by $\delta_\lambda(\iota(p) v_n) = (n \lambda)
\iota(p) v_n$. -/
noncomputable def scalarDerivation (γ : Kˣ) (a : LaurentPolynomial K) :
    K →ₗ[K] TauCeti.derivationLieAlgebra K (QuantumGWA K γ a) where
  toFun c := ⟨scalarDerivationEnd γ a c, scalarDerivationEnd_mem_derivationLieAlgebra γ a c⟩
  map_add' c₁ c₂ := by
    ext z
    conv_lhs => rw [← GeneralizedWeylAlgebra.sum_leftBasis_repr z]
    conv_rhs => rw [← GeneralizedWeylAlgebra.sum_leftBasis_repr z]
    simp only [AddMemClass.coe_add, LinearMap.add_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change scalarDerivationEnd γ a (c₁ + c₂) _ =
      scalarDerivationEnd γ a c₁ _ + scalarDerivationEnd γ a c₂ _
    rw [scalarDerivationEnd_ι_mul_genPow, scalarDerivationEnd_ι_mul_genPow,
      scalarDerivationEnd_ι_mul_genPow, zsmul_add, add_smul]
  map_smul' r c := by
    ext z
    conv_lhs => rw [← GeneralizedWeylAlgebra.sum_leftBasis_repr z]
    conv_rhs => rw [← GeneralizedWeylAlgebra.sum_leftBasis_repr z]
    simp only [RingHom.id_apply, SetLike.val_smul, LinearMap.smul_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change scalarDerivationEnd γ a (r • c) _ = r • scalarDerivationEnd γ a c _
    rw [scalarDerivationEnd_ι_mul_genPow, scalarDerivationEnd_ι_mul_genPow, smul_comm n r c,
      smul_assoc]

/-- Underlying endomorphism formula for `QuantumGWA.scalarDerivation` on homogeneous elements. -/
theorem scalarDerivation_def (γ : Kˣ) (a : LaurentPolynomial K) (c : K)
    (p : LaurentPolynomial K) (n : ℤ) :
    (scalarDerivation γ a c : Module.End K (QuantumGWA K γ a)) (ι γ a p * genPow γ a n) =
      (n • c) • (ι γ a p * genPow γ a n) := scalarDerivationEnd_ι_mul_genPow γ a c p n

section ScalarDerivationLemmas
variable {γ : Kˣ} {a : LaurentPolynomial K}

@[grind =] theorem scalarDerivation_ι_mul_genPow (c : K) (p : LaurentPolynomial K) (n : ℤ) :
    (scalarDerivation γ a c : Module.End K (QuantumGWA K γ a)) (ι γ a p * genPow γ a n) =
      (n • c) • (ι γ a p * genPow γ a n) := scalarDerivationEnd_ι_mul_genPow γ a c p n

@[simp, grind =] theorem scalarDerivation_genPow (c : K) (n : ℤ) :
    (scalarDerivation γ a c : Module.End K (QuantumGWA K γ a)) (genPow γ a n) =
      (n • c) • genPow γ a n := by simpa using scalarDerivation_ι_mul_genPow (γ := γ) (a := a) c 1 n

@[simp, grind =] theorem scalarDerivation_ι (c : K) (p : LaurentPolynomial K) :
    (scalarDerivation γ a c : Module.End K (QuantumGWA K γ a)) (ι γ a p) = 0 := by
  simpa using scalarDerivation_ι_mul_genPow (γ := γ) (a := a) c p 0

@[simp, grind =] theorem scalarDerivation_t (c : K) :
    (scalarDerivation γ a c : Module.End K (QuantumGWA K γ a)) (t γ a) = 0 :=
  scalarDerivation_ι c (LaurentPolynomial.T 1)

@[simp, grind =] theorem scalarDerivation_tInv (c : K) :
    (scalarDerivation γ a c : Module.End K (QuantumGWA K γ a)) (tInv γ a) = 0 :=
  scalarDerivation_ι c (LaurentPolynomial.T (-1))

@[simp, grind =] theorem scalarDerivation_x (c : K) :
    (scalarDerivation γ a c : Module.End K (QuantumGWA K γ a)) (x γ a) = c • x γ a := by
  simpa using scalarDerivation_genPow (γ := γ) (a := a) c 1

@[simp, grind =] theorem scalarDerivation_y (c : K) :
    (scalarDerivation γ a c : Module.End K (QuantumGWA K γ a)) (y γ a) = -(c • y γ a) := by
  simpa using scalarDerivation_genPow (γ := γ) (a := a) c (-1)

/-- Uniqueness characterization of $\delta_\lambda$: a $K$-derivation $D$ equals
`scalarDerivation γ a c` if and only if $D(t) = 0$, $D(x) = c x$, and $D(y) = -c y$. -/
theorem eq_scalarDerivation_iff {D : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a)} {c : K} :
    D = scalarDerivation γ a c ↔
      (D : Module.End K (QuantumGWA K γ a)) (t γ a) = 0 ∧
        (D : Module.End K (QuantumGWA K γ a)) (x γ a) = c • x γ a ∧
        (D : Module.End K (QuantumGWA K γ a)) (y γ a) = -(c • y γ a) := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨ht, hx, hy⟩ ↦ ext_derivation ?_ ?_ ?_⟩
  · simp [ht]
  · simp [hx]
  · simp [hy]

end ScalarDerivationLemmas
end GeneratorsAndScalarDerivation

/-! ### 3. Center and Domain Property of a Quantum GWA -/

section Center

private lemma zpow_ne_one_of_not_isOfFinOrder {G : Type*} [Group G] {γ : G}
    (hγ : ¬ IsOfFinOrder γ) {n : ℤ} (hn : n ≠ 0) : γ ^ n ≠ 1 :=
  fun h ↦ hγ (isOfFinOrder_iff_zpow_eq_one.mpr ⟨n, hn, h⟩)

private lemma val_zpow_sub_one_ne_zero {K : Type*} [CommRing K] {γ : Kˣ}
    (hγ : ¬ IsOfFinOrder γ) {n : ℤ} (hn : n ≠ 0) : ((γ ^ n : Kˣ) : K) - 1 ≠ 0 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact (zpow_ne_one_of_not_isOfFinOrder hγ one_ne_zero (Subsingleton.elim _ _)).elim
  · exact fun hsub ↦ zpow_ne_one_of_not_isOfFinOrder hγ hn (Units.ext (sub_eq_zero.mp hsub))

private lemma eq_zero_of_smul_T_one_mul_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    {c : K} (hc : c ≠ 0) {p : LaurentPolynomial K}
    (hp : c • (LaurentPolynomial.T 1 * p) = 0) : p = 0 := by
  ext m
  have hm := congrArg (fun q : LaurentPolynomial K ↦ q.coeff (m + 1)) hp
  rw [LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.coeff_C_mul,
    LaurentPolynomial.coeff_T_mul, add_sub_cancel_right, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hm
  exact (mul_eq_zero.mp hm).resolve_left hc

/-- Over an integral domain $K$, `QuantumGWA K γ a` is a domain whenever $a \neq 0$. -/
theorem isDomain {K : Type*} [CommRing K] [IsDomain K] {γ : Kˣ} {a : LaurentPolynomial K}
    (ha : a ≠ 0) : IsDomain (QuantumGWA K γ a) := GeneralizedWeylAlgebra.isDomain ha

/-- When $K$ is an integral domain (in particular a field) and $\gamma \in K^\times$ is not a root
of unity, the center of $K[t^{\pm 1}](\sigma_\gamma, a)$ is $K \cdot 1$ (`⊥`) for every
$a \in K[t^{\pm 1}]$. -/
theorem center_eq_bot {K : Type*} [CommRing K] [IsDomain K] {γ : Kˣ}
    (hγ : ¬ IsOfFinOrder γ) (a : LaurentPolynomial K) :
    Subalgebra.center K (QuantumGWA K γ a) = ⊥ := by
  refine le_antisymm (fun z hz ↦ ?_) bot_le
  have had : TauCeti.innerDerivation K z = 0 := TauCeti.innerDerivation_eq_zero_of_mem_center K hz
  have hrepr_zero : ∀ n : ℤ, n ≠ 0 → (leftBasis γ a).repr z n = 0 := fun n hn ↦ by
    have h0 := leftBasis_repr_innerDerivation_t (γ := γ) (a := a) z n
    rw [had, ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at h0
    exact eq_zero_of_smul_T_one_mul_eq_zero (val_zpow_sub_one_ne_zero hγ hn) h0.symm
  let f₀ : LaurentPolynomial K := (leftBasis γ a).repr z 0
  have hz_eq : z = ι γ a f₀ := by simpa [f₀] using eq_ι_mul_genPow_of_repr_eq_zero hrepr_zero
  have hcomm_x : x γ a * ι γ a f₀ = ι γ a f₀ * x γ a := by
    rw [← hz_eq]; exact Subalgebra.mem_center_iff.mp hz (x γ a)
  rw [GeneralizedWeylAlgebra.x_mul_ι] at hcomm_x
  have hsub : ι γ a (LaurentPolynomial.rescaleAlgEquiv K γ f₀ - f₀) * x γ a = 0 := by
    rw [map_sub, sub_mul, hcomm_x, sub_self]
  have hf₀_fix : LaurentPolynomial.rescaleAlgEquiv K γ f₀ - f₀ = 0 := by
    have hr := congrArg (fun w ↦ (leftBasis γ a).repr w 1) hsub
    rwa [leftBasis_repr_ι_mul_x, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at hr
  have hf₀_C : f₀ = LaurentPolynomial.C (f₀.coeff 0) := by
    ext m; rw [LaurentPolynomial.C_apply]
    split_ifs with hm
    · subst hm; rfl
    · have hc := congrArg (fun q : LaurentPolynomial K ↦ q.coeff m) hf₀_fix
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, LaurentPolynomial.coeff_rescaleAlgEquiv,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← sub_one_mul] at hc
      exact (mul_eq_zero.mp hc).resolve_left (val_zpow_sub_one_ne_zero hγ hm)
  rw [hz_eq, hf₀_C, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
  exact Subalgebra.algebraMap_mem ⊥ (f₀.coeff 0)

/-- Over a field $K$ with $\gamma \in K^\times$ not a root of unity and $a \neq 0$,
`QuantumGWA K γ a` is a domain whose center is $K \cdot 1$. -/
theorem center_eq_bot_of_ne_zero {K : Type*} [Field K] {γ : Kˣ}
    (hγ : ¬ IsOfFinOrder γ) {a : LaurentPolynomial K} (ha : a ≠ 0) :
    IsDomain (QuantumGWA K γ a) ∧ Subalgebra.center K (QuantumGWA K γ a) = ⊥ :=
  ⟨isDomain ha, center_eq_bot hγ a⟩

end Center

/-! ### 4. Action of Derivations on Laurent Polynomials -/

section LaurentDerivation
variable {K : Type*} [CommRing K] {γ : Kˣ} {a : LaurentPolynomial K}

/-- If $D \in \mathrm{Der}_K(K[t^{\pm 1}](\sigma_\gamma, a))$ satisfies $D(t) = \mu t$, then
$D(\iota(T^m)) = (m \mu) \iota(T^m)$ for every $m \in \mathbb{Z}$. -/
theorem derivation_ι_T (D : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a)) {μ : K}
    (hDt : (D : Module.End K (QuantumGWA K γ a)) (t γ a) = μ • t γ a) (m : ℤ) :
    (D : Module.End K (QuantumGWA K γ a)) (ι γ a (LaurentPolynomial.T m)) =
      (m • μ) • ι γ a (LaurentPolynomial.T m) := by
  have hDtInv : (D : Module.End K (QuantumGWA K γ a)) (tInv γ a) = -(μ • tInv γ a) := by
    have hinv := TauCeti.derivationLieAlgebra.apply_units_inv D (tUnit γ a)
    simp only [val_inv_tUnit, val_tUnit] at hinv
    rw [hinv, hDt, neg_mul, mul_smul_comm, tInv_mul_t, neg_mul, smul_mul_assoc, one_mul]
  induction m using Int.induction_on with
  | zero =>
    rw [LaurentPolynomial.T_zero, map_one, TauCeti.derivationLieAlgebra.apply_one_eq_zero,
      zero_zsmul, zero_smul]
  | succ k ih =>
    rw [LaurentPolynomial.T_add, map_mul, ← t_def, TauCeti.derivationLieAlgebra.leibniz, ih, hDt,
      smul_mul_assoc, mul_smul_comm, ← add_smul, add_zsmul, one_zsmul]
  | pred k ih =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, ← tInv_def,
      TauCeti.derivationLieAlgebra.leibniz, ih, hDtInv, ← neg_smul, smul_mul_assoc,
      mul_smul_comm, ← add_smul, add_zsmul, neg_one_zsmul, ← sub_eq_add_neg]

/-- If $D \in \mathrm{Der}_K(K[t^{\pm 1}](\sigma_\gamma, a))$ satisfies $D(t) = \mu t$, then
$D(\iota(p)) = \iota(\mu T p')$ for every Laurent polynomial $p \in K[t^{\pm 1}]$. -/
theorem derivation_ι_eq_derivative (D : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a)) {μ : K}
    (hDt : (D : Module.End K (QuantumGWA K γ a)) (t γ a) = μ • t γ a)
    (p : LaurentPolynomial K) :
    (D : Module.End K (QuantumGWA K γ a)) (ι γ a p) =
      ι γ a (LaurentPolynomial.C μ * LaurentPolynomial.T 1 * LaurentPolynomial.derivative p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, mul_add, map_add]
  | C_mul_T m r =>
    rw [← LaurentPolynomial.smul_eq_C_mul, AlgHom.map_smul_of_tower, map_smul,
      derivation_ι_T D hDt m, smul_smul, ← AlgHom.map_smul_of_tower,
      LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.smul_eq_C_mul,
      LaurentPolynomial.derivative_C_mul_T, mul_assoc (LaurentPolynomial.C μ),
      LaurentPolynomial.T_mul 1, mul_assoc (LaurentPolynomial.C (r * ↑m)),
      ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul, zsmul_eq_mul]
    have hexp : (m : ℤ) - 1 + 1 = m := by omega
    have hcoeff : r * (↑m * μ) = μ * (r * ↑m) := by ring
    rw [hexp, hcoeff]

end LaurentDerivation

/-! ### 5. Kitchin's Derivation Theorem and First Hochschild Cohomology -/

section Uniqueness

/-- Over an integral domain $K$ with $\gamma \in K^\times$ of infinite order, a scalar derivation
$\delta_c$ is inner if and only if $c = 0$. -/
theorem scalarDerivation_eq_innerDerivation_iff {K : Type*} [CommRing K] [IsDomain K] {γ : Kˣ}
    (hγ : ¬ IsOfFinOrder γ) {a : LaurentPolynomial K} {c : K} :
    (∃ u : QuantumGWA K γ a, scalarDerivation γ a c = TauCeti.innerDerivation K u) ↔ c = 0 := by
  refine ⟨?_, fun hc ↦ ⟨0, by rw [hc, map_zero, map_zero]⟩⟩
  rintro ⟨w, hw⟩
  have hwt : (TauCeti.innerDerivation K w : Module.End K (QuantumGWA K γ a)) (t γ a) = 0 := by
    rw [← hw, scalarDerivation_t]
  have hw_repr : ∀ n : ℤ, n ≠ 0 → (leftBasis γ a).repr w n = 0 := fun n hn ↦ by
    have h0 := leftBasis_repr_innerDerivation_t (γ := γ) (a := a) w n
    rw [hwt, map_zero, Finsupp.zero_apply] at h0
    exact eq_zero_of_smul_T_one_mul_eq_zero (val_zpow_sub_one_ne_zero hγ hn) h0.symm
  let w₀ : LaurentPolynomial K := (leftBasis γ a).repr w 0
  have hw_eq : w = ι γ a w₀ := by simpa [w₀] using eq_ι_mul_genPow_of_repr_eq_zero hw_repr
  have hwx := congrArg (fun D : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a) ↦
    (D : Module.End K (QuantumGWA K γ a)) (x γ a)) hw
  rw [scalarDerivation_x, hw_eq, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
    GeneralizedWeylAlgebra.x_mul_ι, ← sub_mul, ← map_sub] at hwx
  have hcx : c • x γ a = ι γ a (LaurentPolynomial.C c) * x γ a := by
    rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, ← Algebra.smul_def]
  rw [hcx] at hwx
  have hpol : LaurentPolynomial.C c = w₀ - LaurentPolynomial.rescaleAlgEquiv K γ w₀ := by
    have hr := congrArg (fun z ↦ (leftBasis γ a).repr z 1) hwx
    rwa [leftBasis_repr_ι_mul_x, leftBasis_repr_ι_mul_x, Finsupp.single_eq_same,
      Finsupp.single_eq_same] at hr
  simpa [-LaurentPolynomial.rescaleAlgEquiv_apply, LaurentPolynomial.coeff_rescaleAlgEquiv] using
    congrArg (fun p : LaurentPolynomial K ↦ p.coeff 0) hpol

end Uniqueness

section KitchinTheorem

section SupportExtrema
section CommRingSupport
variable {K : Type*} [CommRing K]

private lemma coeff_extremum_add {p q : LaurentPolynomial K} {ip iq : ℤ}
    (hip : ip ∈ p.coeff.support) (hiq : iq ∈ q.coeff.support)
    (huniq : ∀ i ∈ p.coeff.support, ∀ j ∈ q.coeff.support, i + j = ip + iq → i = ip ∧ j = iq) :
    (p * q).coeff (ip + iq) = p.coeff ip * q.coeff iq := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single ip]
  · rw [Finsupp.sum, Finset.sum_eq_single iq]
    · split_ifs with h
      · rfl
      · exact absurd rfl h
    · intro j hj hne; split_ifs with h
      · exact absurd (huniq ip hip j hj h).2 hne
      · rfl
    · intro habs; exact absurd hiq habs
  · intro i hi hne; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    split_ifs with h
    · exact absurd (huniq i hi j hj h).1 hne
    · rfl
  · intro habs; exact absurd hip habs

private lemma coeff_max'_add_max' {p q : LaurentPolynomial K}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff (p.coeff.support.max' hp + q.coeff.support.max' hq) =
      p.coeff (p.coeff.support.max' hp) * q.coeff (q.coeff.support.max' hq) :=
  coeff_extremum_add (Finset.max'_mem _ hp) (Finset.max'_mem _ hq) fun i hi j hj h ↦ by
    have := Finset.le_max' p.coeff.support i hi
    have := Finset.le_max' q.coeff.support j hj; omega

private lemma coeff_min'_add_min' {p q : LaurentPolynomial K}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff (p.coeff.support.min' hp + q.coeff.support.min' hq) =
      p.coeff (p.coeff.support.min' hp) * q.coeff (q.coeff.support.min' hq) :=
  coeff_extremum_add (Finset.min'_mem _ hp) (Finset.min'_mem _ hq) fun i hi j hj h ↦ by
    have := Finset.min'_le p.coeff.support i hi
    have := Finset.min'_le q.coeff.support j hj; omega

end CommRingSupport

section NoZeroDivisorsSupport
variable {K : Type*} [CommRing K] [NoZeroDivisors K]

private lemma support_mul_nonempty {p q : LaurentPolynomial K}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff.support.Nonempty := by
  refine ⟨p.coeff.support.max' hp + q.coeff.support.max' hq, Finsupp.mem_support_iff.mpr ?_⟩
  rw [coeff_max'_add_max' hp hq]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem p.coeff.support hp))
    (Finsupp.mem_support_iff.mp (Finset.max'_mem q.coeff.support hq))

private lemma max'_support_mul {p q : LaurentPolynomial K}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff.support.max' (support_mul_nonempty hp hq) =
      p.coeff.support.max' hp + q.coeff.support.max' hq := by
  refine le_antisymm (Finset.max'_le _ _ _ fun k hk ↦ ?_) (Finset.le_max' _ _ ?_)
  · obtain ⟨i, hi, j, hj, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hk)
    exact add_le_add (Finset.le_max' _ i hi) (Finset.le_max' _ j hj)
  · rw [Finsupp.mem_support_iff, coeff_max'_add_max' hp hq]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem p.coeff.support hp))
      (Finsupp.mem_support_iff.mp (Finset.max'_mem q.coeff.support hq))

private lemma min'_support_mul {p q : LaurentPolynomial K}
    (hp : p.coeff.support.Nonempty) (hq : q.coeff.support.Nonempty) :
    (p * q).coeff.support.min' (support_mul_nonempty hp hq) =
      p.coeff.support.min' hp + q.coeff.support.min' hq := by
  refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun k hk ↦ ?_)
  · rw [Finsupp.mem_support_iff, coeff_min'_add_min' hp hq]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem p.coeff.support hp))
      (Finsupp.mem_support_iff.mp (Finset.min'_mem q.coeff.support hq))
  · obtain ⟨i, hi, j, hj, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hk)
    exact add_le_add (Finset.min'_le _ i hi) (Finset.min'_le _ j hj)

end NoZeroDivisorsSupport
end SupportExtrema

section FieldReduction
variable {K : Type*} [Field K] {γ : Kˣ} {a : LaurentPolynomial K}

private lemma coeff_C_mul_T_one_mul_derivative (μ : K) (p : LaurentPolynomial K) (m : ℤ) :
    (LaurentPolynomial.C μ * LaurentPolynomial.T 1 * LaurentPolynomial.derivative p).coeff m =
      μ * p.coeff m * (m : K) := by
  rw [mul_assoc, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_T_mul,
    LaurentPolynomial.coeff_derivative_sub_one, mul_assoc]

private lemma exists_inner_apply_t_eq_ι (hγ : ¬ IsOfFinOrder γ)
    (D : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a)) :
    ∃ (u₁ : QuantumGWA K γ a) (d₀ : LaurentPolynomial K),
      ((D - TauCeti.innerDerivation K u₁ :
          TauCeti.derivationLieAlgebra K (QuantumGWA K γ a)) :
          Module.End K (QuantumGWA K γ a)) (t γ a) = ι γ a d₀ := by
  let dt : ℤ →₀ LaurentPolynomial K := (leftBasis γ a).repr ((D : Module.End K _) (t γ a))
  let term : ℤ → LaurentPolynomial K := fun n ↦
    (((γ ^ n : Kˣ) : K) - 1)⁻¹ • (LaurentPolynomial.T (-1) * dt n)
  let u₁ : QuantumGWA K γ a := ∑ n ∈ dt.support.erase 0, ι γ a (term n) * genPow γ a n
  have hu₁_repr (m : ℤ) :
      (leftBasis γ a).repr u₁ m = if m ∈ dt.support.erase 0 then term m else 0 := by
    simp only [u₁, map_sum, GeneralizedWeylAlgebra.leftBasis_repr_ι_mul_genPow, Finset.sum_apply']
    split_ifs with hm
    · rw [Finset.sum_eq_single m]
      · exact Finsupp.single_eq_same
      · intro n _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
      · intro habs; exact absurd hm habs
    · exact Finset.sum_eq_zero fun n hn ↦ Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hn hm).symm
  refine ⟨u₁, dt 0, (leftBasis γ a).repr.injective (Finsupp.ext fun m ↦ ?_)⟩
  rw [GeneralizedWeylAlgebra.leftBasis_repr_ι, AddSubgroupClass.coe_sub, LinearMap.sub_apply,
    map_sub, Finsupp.sub_apply, leftBasis_repr_innerDerivation_t, hu₁_repr m]
  change dt m - _ = _
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [Finsupp.single_eq_of_ne hm0]; split_ifs with hme
    · have hne : ((γ ^ m : Kˣ) : K) - 1 ≠ 0 := val_zpow_sub_one_ne_zero hγ hm0
      simp only [term]
      rw [Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hne, one_smul, ← mul_assoc,
        ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul, sub_self]
    · have hms : m ∉ dt.support := fun h ↦ hme (Finset.mem_erase.mpr ⟨hm0, h⟩)
      rw [Finsupp.notMem_support_iff.mp hms, mul_zero, smul_zero, sub_zero]

private lemma exists_inner_reduction (hγ : ¬ IsOfFinOrder γ)
    (D : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a)) :
    ∃ (u : QuantumGWA K γ a) (μ c : K) (g : LaurentPolynomial K),
      ((D - TauCeti.innerDerivation K u : TauCeti.derivationLieAlgebra K _) :
          Module.End K (QuantumGWA K γ a)) (t γ a) = μ • t γ a ∧
        ((D - TauCeti.innerDerivation K u : TauCeti.derivationLieAlgebra K _) :
            Module.End K (QuantumGWA K γ a)) (x γ a) = c • x γ a ∧
        ((D - TauCeti.innerDerivation K u : TauCeti.derivationLieAlgebra K _) :
            Module.End K (QuantumGWA K γ a)) (y γ a) = ι γ a g * y γ a := by
  obtain ⟨u₁, d₀, hD₁_t_ι⟩ := exists_inner_apply_t_eq_ι hγ D
  let D₁ : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a) := D - TauCeti.innerDerivation K u₁
  change (D₁ : Module.End K (QuantumGWA K γ a)) (t γ a) = ι γ a d₀ at hD₁_t_ι
  let fx : ℤ →₀ LaurentPolynomial K := (leftBasis γ a).repr ((D₁ : Module.End K _) (x γ a))
  have hxt_rel := congrArg (D₁ : Module.End K _) (x_mul_t (γ := γ) (a := a))
  rw [TauCeti.derivationLieAlgebra.leibniz, map_smul, TauCeti.derivationLieAlgebra.leibniz,
    hD₁_t_ι, GeneralizedWeylAlgebra.x_mul_ι, smul_add] at hxt_rel
  have hxt_coord (n : ℤ) : ((γ ^ n : Kˣ) : K) • (LaurentPolynomial.T 1 * fx n) +
      Finsupp.single 1 (LaurentPolynomial.rescaleAlgEquiv K γ d₀) n =
        (γ : K) • Finsupp.single 1 d₀ n + (γ : K) • (LaurentPolynomial.T 1 * fx n) := by
    have hc := congrArg (fun z ↦ (leftBasis γ a).repr z n) hxt_rel
    rwa [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, leftBasis_repr_mul_t,
      leftBasis_repr_smul_of_tower, leftBasis_repr_smul_of_tower, leftBasis_repr_t_mul,
      leftBasis_repr_ι_mul_x, leftBasis_repr_ι_mul_x] at hc
  have hγ_diff_ne (k : ℤ) (hk : k ≠ 1) : ((γ ^ k : Kˣ) : K) - (γ : K) ≠ 0 := by
    have hk_eq : γ ^ k = γ * γ ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, zpow_add, zpow_one]
    rw [hk_eq, Units.val_mul, ← mul_sub_one]
    exact mul_ne_zero γ.ne_zero (val_zpow_sub_one_ne_zero hγ (sub_ne_zero.mpr hk))
  have hfx_zero (n : ℤ) (hn : n ≠ 1) : fx n = 0 := by
    have hc := hxt_coord n
    rw [Finsupp.single_eq_of_ne hn, Finsupp.single_eq_of_ne hn, add_zero, smul_zero, zero_add,
      ← sub_eq_zero, ← sub_smul] at hc
    exact eq_zero_of_smul_T_one_mul_eq_zero (hγ_diff_ne n hn) hc
  let f : LaurentPolynomial K := fx 1
  have hD₁_x : (D₁ : Module.End K _) (x γ a) = ι γ a f * x γ a := by
    simpa [f] using eq_ι_mul_genPow_of_repr_eq_zero hfx_zero
  have hd₀_scale : LaurentPolynomial.rescaleAlgEquiv K γ d₀ = (γ : K) • d₀ := by
    have hc := hxt_coord 1
    rw [zpow_one, Finsupp.single_eq_same, Finsupp.single_eq_same, add_comm] at hc
    exact add_right_cancel hc
  let μ : K := d₀.coeff 1
  have hd₀_eq : d₀ = μ • LaurentPolynomial.T 1 := by
    ext m; rw [LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.T_apply]
    split_ifs with hm
    · subst hm; simp [μ]
    · rw [mul_zero]
      have hc := congrArg (fun p : LaurentPolynomial K ↦ p.coeff m) hd₀_scale
      rw [LaurentPolynomial.coeff_rescaleAlgEquiv, LaurentPolynomial.smul_eq_C_mul,
        LaurentPolynomial.coeff_C_mul, ← sub_eq_zero, ← sub_mul] at hc
      exact (mul_eq_zero.mp hc).resolve_left (hγ_diff_ne m (Ne.symm hm))
  have hD₁_t : (D₁ : Module.End K _) (t γ a) = μ • t γ a := by
    rw [hD₁_t_ι, hd₀_eq, AlgHom.map_smul_of_tower, t_def]
  let gy : ℤ →₀ LaurentPolynomial K := (leftBasis γ a).repr ((D₁ : Module.End K _) (y γ a))
  have hyt_rel := congrArg (D₁ : Module.End K _) (y_mul_t (γ := γ) (a := a))
  rw [TauCeti.derivationLieAlgebra.leibniz, map_smul, TauCeti.derivationLieAlgebra.leibniz,
    hD₁_t, mul_smul_comm, smul_mul_assoc, y_mul_t, smul_smul, smul_add, smul_smul,
    mul_comm ((γ⁻¹ : Kˣ) : K) μ] at hyt_rel
  have hyt_cancel : (D₁ : Module.End K _) (y γ a) * t γ a =
      ((γ⁻¹ : Kˣ) : K) • (t γ a * (D₁ : Module.End K _) (y γ a)) := by
    rw [add_comm ((μ * ((γ⁻¹ : Kˣ) : K)) • (t γ a * y γ a))] at hyt_rel
    exact add_right_cancel hyt_rel
  have hgy_zero (n : ℤ) (hn : n ≠ -1) : gy n = 0 := by
    have hc := congrArg (fun z ↦ (leftBasis γ a).repr z n) hyt_cancel
    rw [leftBasis_repr_mul_t, leftBasis_repr_smul_of_tower, leftBasis_repr_t_mul, ← sub_eq_zero,
      ← sub_smul] at hc
    have hdiff_ne : ((γ ^ n : Kˣ) : K) - ((γ⁻¹ : Kˣ) : K) ≠ 0 := by
      have hn_eq : γ ^ n = γ⁻¹ * γ ^ (n + 1) := by
        conv_lhs => rw [show n = -1 + (n + 1) by omega, zpow_add, zpow_neg_one]
      rw [hn_eq, Units.val_mul, ← mul_sub_one]
      exact mul_ne_zero (γ⁻¹).ne_zero (val_zpow_sub_one_ne_zero hγ (by omega : n + 1 ≠ 0))
    exact eq_zero_of_smul_T_one_mul_eq_zero hdiff_ne hc
  let gHat : LaurentPolynomial K := gy (-1)
  have hD₁_y : (D₁ : Module.End K _) (y γ a) = ι γ a gHat * y γ a := by
    simpa [gHat] using eq_ι_mul_genPow_of_repr_eq_zero hgy_zero
  let c : K := f.coeff 0
  let h : LaurentPolynomial K := ∑ m ∈ f.coeff.support.erase 0,
    LaurentPolynomial.C (f.coeff m * (1 - ((γ ^ m : Kˣ) : K))⁻¹) * LaurentPolynomial.T m
  have hh_coeff (k : ℤ) :
      h.coeff k = if k = 0 then 0 else f.coeff k * (1 - ((γ ^ k : Kˣ) : K))⁻¹ := by
    simp only [h, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    split_ifs with hk0
    · subst hk0
      exact Finset.sum_eq_zero fun m hm ↦
        Finsupp.single_eq_of_ne (Ne.symm (Finset.ne_of_mem_erase hm))
    · by_cases hks : k ∈ f.coeff.support
      · rw [Finset.sum_eq_single k]
        · exact Finsupp.single_eq_same
        · intro m _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
        · intro habs; exact absurd (Finset.mem_erase.mpr ⟨hk0, hks⟩) habs
      · rw [Finsupp.notMem_support_iff.mp hks, zero_mul]
        exact Finset.sum_eq_zero fun m hm ↦
          Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem (Finset.mem_of_mem_erase hm) hks).symm
  have hh_diff : h - LaurentPolynomial.rescaleAlgEquiv K γ h = f - LaurentPolynomial.C c := by
    ext k; rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      Finsupp.sub_apply, LaurentPolynomial.coeff_rescaleAlgEquiv, LaurentPolynomial.C_apply,
      hh_coeff k]
    split_ifs with hk0
    · subst hk0; simp [c]
    · rw [sub_zero]
      have hne : 1 - ((γ ^ k : Kˣ) : K) ≠ 0 := fun h0 ↦
        val_zpow_sub_one_ne_zero hγ hk0 (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)
      calc f.coeff k * (1 - ↑(γ ^ k))⁻¹ - ↑(γ ^ k) * (f.coeff k * (1 - ↑(γ ^ k))⁻¹)
          = f.coeff k * ((1 - ↑(γ ^ k)) * (1 - ↑(γ ^ k))⁻¹) := by ring
        _ = f.coeff k := by rw [mul_inv_cancel₀ hne, mul_one]
  let u₂ : QuantumGWA K γ a := ι γ a h
  have hsub : D - TauCeti.innerDerivation K (u₁ + u₂) = D₁ - TauCeti.innerDerivation K u₂ := by
    rw [map_add, sub_sub]
  refine ⟨u₁ + u₂, μ, c, gHat - (h - LaurentPolynomial.rescaleAlgEquiv K γ⁻¹ h), ?_, ?_, ?_⟩
  · rw [hsub, AddSubgroupClass.coe_sub, LinearMap.sub_apply, hD₁_t, TauCeti.coe_innerDerivation,
      LieAlgebra.ad_apply, Ring.lie_def, t_def, ← map_mul, ← map_mul, mul_comm h, sub_self,
      sub_zero, ← t_def]
  · rw [hsub, AddSubgroupClass.coe_sub, LinearMap.sub_apply, hD₁_x, TauCeti.coe_innerDerivation,
      LieAlgebra.ad_apply, Ring.lie_def, GeneralizedWeylAlgebra.x_mul_ι, ← sub_mul, ← map_sub,
      hh_diff, ← sub_mul, ← map_sub, sub_sub_cancel, LaurentPolynomial.C_eq_algebraMap,
      AlgHom.commutes, ← Algebra.smul_def]
  · rw [hsub, AddSubgroupClass.coe_sub, LinearMap.sub_apply, hD₁_y, TauCeti.coe_innerDerivation,
      LieAlgebra.ad_apply, Ring.lie_def, GeneralizedWeylAlgebra.y_mul_ι,
      LaurentPolynomial.rescaleAlgEquiv_symm, ← sub_mul, ← map_sub, ← sub_mul, ← map_sub]

end FieldReduction

section CharZeroKitchin
open _root_.RingTheory
variable {K : Type*} [Field K] [CharZero K] {γ : Kˣ} {a : LaurentPolynomial K}

/-- Kitchin's derivation theorem: over a field $K$ of characteristic $0$ with $\gamma \in K^\times$
not a root of unity and $|\mathrm{supp}(a)| \ge 2$, every $K$-derivation of
$K[t^{\pm 1}](\sigma_\gamma, a)$ decomposes as $\mathrm{ad}_u + \delta_c$ for some $u$ and $c$. -/
theorem exists_inner_add_scalarDerivation (hγ : ¬ IsOfFinOrder γ)
    (ha : 2 ≤ a.coeff.support.card)
    (D : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a)) :
    ∃ u : QuantumGWA K γ a, ∃ c : K,
      D = TauCeti.innerDerivation K u + scalarDerivation γ a c := by
  obtain ⟨u, μ, c, g, hDt, hDx, hDy⟩ := exists_inner_reduction hγ D
  let D₂ : TauCeti.derivationLieAlgebra K (QuantumGWA K γ a) := D - TauCeti.innerDerivation K u
  change (D₂ : Module.End K _) (t γ a) = μ • t γ a at hDt
  change (D₂ : Module.End K _) (x γ a) = c • x γ a at hDx
  change (D₂ : Module.End K _) (y γ a) = ι γ a g * y γ a at hDy
  have hyx := congrArg (D₂ : Module.End K (QuantumGWA K γ a))
    (GeneralizedWeylAlgebra.y_mul_x (σ := LaurentPolynomial.rescaleAlgEquiv K γ) (a := a))
  rw [TauCeti.derivationLieAlgebra.leibniz, hDy, hDx, mul_assoc, mul_smul_comm,
    GeneralizedWeylAlgebra.y_mul_x, ← AlgHom.map_smul_of_tower, LaurentPolynomial.smul_eq_C_mul,
    ← map_mul, ← map_add, ← add_mul, derivation_ι_eq_derivative D₂ hDt a] at hyx
  have hpol : (g + LaurentPolynomial.C c) * a =
      LaurentPolynomial.C μ * LaurentPolynomial.T 1 * LaurentPolynomial.derivative a :=
    GeneralizedWeylAlgebra.ι_injective hyx
  let h₀ : LaurentPolynomial K := g + LaurentPolynomial.C c
  let rhs : LaurentPolynomial K :=
    LaurentPolynomial.C μ * LaurentPolynomial.T 1 * LaurentPolynomial.derivative a
  change h₀ * a = rhs at hpol
  have ha_ne : a.coeff.support.Nonempty := Finset.card_pos.mp (by omega)
  have hrhs_sub : rhs.coeff.support ⊆ a.coeff.support := fun m hm ↦ by
    rw [Finsupp.mem_support_iff] at hm ⊢; rw [coeff_C_mul_T_one_mul_derivative] at hm
    intro ha0; rw [ha0, mul_zero, zero_mul] at hm; exact hm rfl
  have hh₀_zero : h₀ = 0 := by
    by_contra hh₀_ne
    have hh₀_supp : h₀.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hh₀_ne)
    have hprod_supp : (h₀ * a).coeff.support.Nonempty := support_mul_nonempty hh₀_supp ha_ne
    have hrhs_supp : rhs.coeff.support.Nonempty := hpol ▸ hprod_supp
    have hmax_le : (h₀ * a).coeff.support.max' hprod_supp ≤ a.coeff.support.max' ha_ne := by
      have heq : (h₀ * a).coeff.support.max' hprod_supp = rhs.coeff.support.max' hrhs_supp := by
        congr!
      rw [heq]; exact Finset.le_max' _ _ (hrhs_sub (Finset.max'_mem _ hrhs_supp))
    have hmin_ge : a.coeff.support.min' ha_ne ≤ (h₀ * a).coeff.support.min' hprod_supp := by
      have heq : (h₀ * a).coeff.support.min' hprod_supp = rhs.coeff.support.min' hrhs_supp := by
        congr!
      rw [heq]; exact Finset.min'_le _ _ (hrhs_sub (Finset.min'_mem _ hrhs_supp))
    rw [max'_support_mul hh₀_supp ha_ne] at hmax_le
    rw [min'_support_mul hh₀_supp ha_ne] at hmin_ge
    let r₀ : K := h₀.coeff 0
    have hh₀_const : h₀ = LaurentPolynomial.C r₀ := by
      ext m; rw [LaurentPolynomial.C_apply]
      split_ifs with hm
      · subst hm; rfl
      · by_contra hm_ne
        have hmem : m ∈ h₀.coeff.support := Finsupp.mem_support_iff.mpr hm_ne
        have := Finset.le_max' h₀.coeff.support m hmem
        have := Finset.min'_le h₀.coeff.support m hmem; omega
    have hr₀_ne : r₀ ≠ 0 := fun hr₀ ↦ hh₀_ne (by rw [hh₀_const, hr₀, map_zero])
    obtain ⟨m₁, m₂, hm₁, hm₂, hm₁₂⟩ :=
      Finset.one_lt_card_iff.mp (by omega : 1 < a.coeff.support.card)
    have hcm (m : ℤ) (hm : m ∈ a.coeff.support) : r₀ = μ * (m : K) := by
      have hc := congrArg (fun p : LaurentPolynomial K ↦ p.coeff m) hpol
      rw [hh₀_const, LaurentPolynomial.coeff_C_mul, coeff_C_mul_T_one_mul_derivative,
        mul_right_comm μ (a.coeff m) (m : K)] at hc
      exact mul_right_cancel₀ (Finsupp.mem_support_iff.mp hm) hc
    have heq_m : μ * ((m₁ : K) - (m₂ : K)) = 0 := by
      rw [mul_sub, ← hcm m₁ hm₁, ← hcm m₂ hm₂, sub_self]
    have hμ0 : μ = 0 :=
      (mul_eq_zero.mp heq_m).resolve_right (sub_ne_zero.mpr (Int.cast_injective.ne hm₁₂))
    exact hr₀_ne (by rw [hcm m₁ hm₁, hμ0, zero_mul])
  have hg_eq : g = -LaurentPolynomial.C c := eq_neg_of_add_eq_zero_left hh₀_zero
  have hrhs_zero : rhs = 0 := by rw [← hpol, hh₀_zero, zero_mul]
  have hex_nz : ∃ m ∈ a.coeff.support, m ≠ 0 := by
    by_contra! hsub0
    have hle1 : a.coeff.support.card ≤ ({0} : Finset ℤ).card :=
      Finset.card_le_card fun m hm ↦ Finset.mem_singleton.mpr (hsub0 m hm)
    rw [Finset.card_singleton] at hle1; omega
  obtain ⟨m, hm_mem, hm_ne⟩ := hex_nz
  have hμ_zero : μ = 0 := by
    have hc := congrArg (fun p : LaurentPolynomial K ↦ p.coeff m) hrhs_zero
    rw [coeff_C_mul_T_one_mul_derivative, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      mul_assoc] at hc
    exact (mul_eq_zero.mp hc).resolve_right
      (mul_ne_zero (Finsupp.mem_support_iff.mp hm_mem) (Int.cast_ne_zero.mpr hm_ne))
  have hD₂_eq : D₂ = scalarDerivation γ a c := by
    refine eq_scalarDerivation_iff.mpr ⟨by rw [hDt, hμ_zero, zero_smul], hDx, ?_⟩
    rw [hDy, hg_eq, map_neg, neg_mul, LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes,
      ← Algebra.smul_def]
  exact ⟨u, c, eq_add_of_sub_eq' (hD₂_eq.symm ▸ rfl)⟩

/-- Direct-sum decomposition $\mathrm{Der}_K(A) = \mathrm{InnDer}_K(A) \oplus K \delta_1$ on a
quantum GWA under Kitchin's hypotheses. -/
theorem isCompl_innerDerivationIdeal_range_scalarDerivation (hγ : ¬ IsOfFinOrder γ)
    (ha : 2 ≤ a.coeff.support.card) :
    IsCompl (innerDerivationIdeal K (QuantumGWA K γ a)).toSubmodule
      (LinearMap.range (scalarDerivation γ a)) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun D hD ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun D _ ↦ ?_)⟩
  · rcases Submodule.mem_inf.mp hD with ⟨hD1, ⟨c, hc⟩⟩
    obtain ⟨u, rfl⟩ := mem_innerDerivationIdeal_iff.mp hD1
    have hc0 : c = 0 := (scalarDerivation_eq_innerDerivation_iff hγ).mp ⟨u, hc⟩
    rw [← hc, hc0, map_zero]; exact Submodule.zero_mem ⊥
  · obtain ⟨u, c, rfl⟩ := exists_inner_add_scalarDerivation hγ ha D
    exact Submodule.add_mem_sup (innerDerivation_mem_innerDerivationIdeal u) ⟨c, rfl⟩

/-- Canonical $K$-linear isomorphism $K \simeq_K \mathrm{HH}^1(K[t^{\pm 1}](\sigma_\gamma, a))$
sending $\lambda \mapsto [\delta_\lambda]$ under Kitchin's hypotheses. -/
noncomputable def firstHochschildCohomologyLinearEquiv (hγ : ¬ IsOfFinOrder γ)
    (ha : 2 ≤ a.coeff.support.card) :
    K ≃ₗ[K] FirstHochschildCohomology K (QuantumGWA K γ a) :=
  LinearEquiv.ofBijective
    ((FirstHochschildCohomology.mk K (QuantumGWA K γ a)).toLinearMap.comp
      (scalarDerivation γ a))
    ⟨fun c₁ c₂ h ↦ by
      have hsub : FirstHochschildCohomology.mk K (QuantumGWA K γ a)
          (scalarDerivation γ a (c₁ - c₂)) = 0 := by
        rw [map_sub, map_sub, sub_eq_zero]; exact h
      obtain ⟨u, hu⟩ := FirstHochschildCohomology.mk_eq_zero_iff.mp hsub
      exact sub_eq_zero.mp ((scalarDerivation_eq_innerDerivation_iff hγ).mp ⟨u, hu.symm⟩),
     fun z ↦ by
      obtain ⟨D, rfl⟩ := FirstHochschildCohomology.mk_surjective z
      obtain ⟨u, c, rfl⟩ := exists_inner_add_scalarDerivation hγ ha D
      exact ⟨c, by simp⟩⟩

/-- Underlying linear map characterization of
`PaperLib.RingTheory.QuantumGWA.firstHochschildCohomologyLinearEquiv`. -/
theorem firstHochschildCohomologyLinearEquiv_def (hγ : ¬ IsOfFinOrder γ)
    (ha : 2 ≤ a.coeff.support.card) :
    (firstHochschildCohomologyLinearEquiv hγ ha).toLinearMap =
      (FirstHochschildCohomology.mk K (QuantumGWA K γ a)).toLinearMap.comp
        (scalarDerivation γ a) := by rfl

@[simp, grind =] theorem firstHochschildCohomologyLinearEquiv_apply (hγ : ¬ IsOfFinOrder γ)
    (ha : 2 ≤ a.coeff.support.card) (c : K) :
    firstHochschildCohomologyLinearEquiv hγ ha c =
      FirstHochschildCohomology.mk K (QuantumGWA K γ a) (scalarDerivation γ a c) := by rfl

@[simp, grind =] theorem firstHochschildCohomologyLinearEquiv_symm_mk_scalarDerivation
    (hγ : ¬ IsOfFinOrder γ) (ha : 2 ≤ a.coeff.support.card) (c : K) :
    (firstHochschildCohomologyLinearEquiv hγ ha).symm
        (FirstHochschildCohomology.mk K (QuantumGWA K γ a) (scalarDerivation γ a c)) =
      c := (firstHochschildCohomologyLinearEquiv hγ ha).symm_apply_apply c

/-- Under Kitchin's hypotheses, $\mathrm{HH}^1(K[t^{\pm 1}](\sigma_\gamma, a))$ is a finitely
generated $K$-vector space. -/
theorem finite_firstHochschildCohomology (hγ : ¬ IsOfFinOrder γ)
    (ha : 2 ≤ a.coeff.support.card) :
    Module.Finite K (FirstHochschildCohomology K (QuantumGWA K γ a)) :=
  Module.Finite.equiv (firstHochschildCohomologyLinearEquiv hγ ha)

/-- Under Kitchin's hypotheses, $\dim_K \mathrm{HH}^1(K[t^{\pm 1}](\sigma_\gamma, a)) = 1$. -/
theorem finrank_firstHochschildCohomology (hγ : ¬ IsOfFinOrder γ)
    (ha : 2 ≤ a.coeff.support.card) :
    Module.finrank K (FirstHochschildCohomology K (QuantumGWA K γ a)) = 1 := by
  rw [← (firstHochschildCohomologyLinearEquiv hγ ha).finrank_eq, Module.finrank_self]

end CharZeroKitchin

section RationalBenchmark
open _root_.RingTheory

/-- Non-vacuous intended-domain witness: over $\mathbb{Q}$ with $\gamma = 2 \in \mathbb{Q}^\times$
and $a(t) = 1 + t$, $\mathrm{HH}^1(\mathbb{Q}[t^{\pm 1}](\sigma_2, 1 + t))$ has dimension $1$. -/
theorem finrank_firstHochschildCohomology_rat_two_one_add_T :
    Module.finrank ℚ
      (FirstHochschildCohomology ℚ
        (QuantumGWA ℚ (Units.mk0 (2 : ℚ) (by norm_num)) (1 + LaurentPolynomial.T 1))) = 1 := by
  refine finrank_firstHochschildCohomology ?_ ?_
  · rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, hpow⟩
    have hval : ((2 : ℚ) ^ n : ℚ) = 1 := congrArg Units.val hpow
    have hgt : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    linarith
  · have h0 : (0 : ℤ) ∈ (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℚ).coeff.support := by
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; norm_num
    have h1 : (1 : ℤ) ∈ (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℚ).coeff.support := by
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; norm_num
    refine le_trans (by decide : 2 ≤ ({0, 1} : Finset ℤ).card) (Finset.card_le_card fun m hm ↦ ?_)
    rcases Finset.mem_insert.mp hm with rfl | hm1
    · exact h0
    · rw [Finset.mem_singleton.mp hm1]; exact h1

end RationalBenchmark
end KitchinTheorem

/-! ### 6. Sharpness at $a = 1$: Outer Derivation of the Quantum Torus -/

section QuantumTorusSharpness
variable {K : Type*} [CommRing K]

private noncomputable def laurentEulerOp : LaurentPolynomial K →ₗ[K] LaurentPolynomial K :=
  (LinearMap.mulLeft K (LaurentPolynomial.T 1)).comp LaurentPolynomial.derivative

private lemma laurentEulerOp_apply (p : LaurentPolynomial K) :
    laurentEulerOp p = LaurentPolynomial.T 1 * LaurentPolynomial.derivative p := rfl

private lemma laurentEulerOp_mul (p q : LaurentPolynomial K) :
    laurentEulerOp (p * q) = laurentEulerOp p * q + p * laurentEulerOp q := by
  rw [laurentEulerOp_apply, laurentEulerOp_apply, laurentEulerOp_apply,
    LaurentPolynomial.derivative_mul, mul_add, mul_assoc,
    ← mul_assoc (LaurentPolynomial.T 1) p, LaurentPolynomial.T_mul 1 p, mul_assoc]

private lemma laurentEulerOp_rescaleAlgEquiv (δ : Kˣ) (p : LaurentPolynomial K) :
    laurentEulerOp (LaurentPolynomial.rescaleAlgEquiv K δ p) =
      LaurentPolynomial.rescaleAlgEquiv K δ (laurentEulerOp p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T m r =>
    have hT (c : K) :
        LaurentPolynomial.T 1 * (LaurentPolynomial.C c * LaurentPolynomial.T (m - 1)) =
          LaurentPolynomial.C c * LaurentPolynomial.T m := by
      rw [LaurentPolynomial.T_mul 1, LaurentPolynomial.mul_T_assoc, sub_add_cancel]
    rw [map_mul, LaurentPolynomial.rescaleAlgEquiv_C, LaurentPolynomial.rescaleAlgEquiv_T,
      ← mul_assoc, ← map_mul, laurentEulerOp_apply, laurentEulerOp_apply,
      LaurentPolynomial.derivative_C_mul_T, LaurentPolynomial.derivative_C_mul_T, hT, hT,
      map_mul (LaurentPolynomial.rescaleAlgEquiv K δ), LaurentPolynomial.rescaleAlgEquiv_C,
      LaurentPolynomial.rescaleAlgEquiv_T, ← mul_assoc, ← map_mul]
    congr 2; ring

private noncomputable def torusLogTDerivationEnd (γ : Kˣ) : Module.End K (QuantumGWA K γ 1) :=
  (Finsupp.lsum K fun n : ℤ ↦
    (GeneralizedWeylAlgebra.gradedPieceMap (LaurentPolynomial.rescaleAlgEquiv K γ) 1 n).comp
      laurentEulerOp).comp
    ((leftBasis γ 1).repr.restrictScalars K).toLinearMap

private lemma torusLogTDerivationEnd_ι_mul_genPow (γ : Kˣ) (p : LaurentPolynomial K) (n : ℤ) :
    torusLogTDerivationEnd γ (ι γ 1 p * genPow γ 1 n) =
      ι γ 1 (LaurentPolynomial.T 1 * LaurentPolynomial.derivative p) * genPow γ 1 n := by
  simp [torusLogTDerivationEnd, laurentEulerOp_apply]

private lemma torusLogTDerivationEnd_mem_derivationLieAlgebra (γ : Kˣ) :
    torusLogTDerivationEnd γ ∈ TauCeti.derivationLieAlgebra K (QuantumGWA K γ 1) :=
  mem_derivationLieAlgebra_of_ι_mul_genPow fun p q m n ↦ by
    rw [GeneralizedWeylAlgebra.ι_mul_genPow_mul_ι_mul_genPow,
      GeneralizedWeylAlgebra.mulFactor_one_a, mul_one, torusLogTDerivationEnd_ι_mul_genPow,
      torusLogTDerivationEnd_ι_mul_genPow, torusLogTDerivationEnd_ι_mul_genPow,
      GeneralizedWeylAlgebra.ι_mul_genPow_mul_ι_mul_genPow,
      GeneralizedWeylAlgebra.ι_mul_genPow_mul_ι_mul_genPow,
      GeneralizedWeylAlgebra.mulFactor_one_a, mul_one, mul_one, ← add_mul, ← map_add,
      ← laurentEulerOp_apply, ← laurentEulerOp_apply, ← laurentEulerOp_apply,
      LaurentPolynomial.rescaleAlgEquiv_zpow, laurentEulerOp_mul, laurentEulerOp_rescaleAlgEquiv]

/-- Canonical outer derivation $D \in \mathrm{Der}_K(K[t^{\pm 1}](\sigma_\gamma, 1))$ on the
quantum torus ($a = 1$), sending $\iota(p) v_n \mapsto \iota(T p') v_n$ (so $t \mapsto t$,
$x \mapsto 0$, and $y \mapsto 0$). -/
noncomputable def torusLogTDerivation (γ : Kˣ) :
    TauCeti.derivationLieAlgebra K (QuantumGWA K γ 1) :=
  ⟨torusLogTDerivationEnd γ, torusLogTDerivationEnd_mem_derivationLieAlgebra γ⟩

/-- Evaluation formula for `QuantumGWA.torusLogTDerivation` on homogeneous elements. -/
theorem torusLogTDerivation_def (γ : Kˣ) (p : LaurentPolynomial K) (n : ℤ) :
    (torusLogTDerivation γ : Module.End K (QuantumGWA K γ 1)) (ι γ 1 p * genPow γ 1 n) =
      ι γ 1 (LaurentPolynomial.T 1 * LaurentPolynomial.derivative p) * genPow γ 1 n :=
  torusLogTDerivationEnd_ι_mul_genPow γ p n

section TorusLemmas
variable {γ : Kˣ}

@[grind =] theorem torusLogTDerivation_ι_mul_genPow (p : LaurentPolynomial K) (n : ℤ) :
    (torusLogTDerivation γ : Module.End K (QuantumGWA K γ 1)) (ι γ 1 p * genPow γ 1 n) =
      ι γ 1 (LaurentPolynomial.T 1 * LaurentPolynomial.derivative p) * genPow γ 1 n :=
  torusLogTDerivationEnd_ι_mul_genPow γ p n

@[simp, grind =] theorem torusLogTDerivation_ι (p : LaurentPolynomial K) :
    (torusLogTDerivation γ : Module.End K (QuantumGWA K γ 1)) (ι γ 1 p) =
      ι γ 1 (LaurentPolynomial.T 1 * LaurentPolynomial.derivative p) := by
  simpa using torusLogTDerivation_ι_mul_genPow (γ := γ) p 0

/-- On the $K$-basis $\{t^m v_n \mid m, n \in \mathbb{Z}\}$ of the quantum torus,
`torusLogTDerivation γ` acts by $D(t^m v_n) = m\, t^m v_n$. -/
theorem torusLogTDerivation_T_mul_genPow (m n : ℤ) :
    (torusLogTDerivation γ : Module.End K (QuantumGWA K γ 1))
        (ι γ 1 (LaurentPolynomial.T m) * genPow γ 1 n) =
      m • (ι γ 1 (LaurentPolynomial.T m) * genPow γ 1 n) := by
  rw [torusLogTDerivation_ι_mul_genPow, LaurentPolynomial.derivative_T,
    LaurentPolynomial.T_mul 1, mul_assoc, ← LaurentPolynomial.T_add, sub_add_cancel,
    ← zsmul_one (m : ℤ), smul_mul_assoc, map_zsmul (ι γ 1), one_mul, smul_mul_assoc]

@[simp, grind =] theorem torusLogTDerivation_t :
    (torusLogTDerivation γ : Module.End K (QuantumGWA K γ 1)) (t γ 1) = t γ 1 := by
  rw [t_def, torusLogTDerivation_ι, LaurentPolynomial.derivative_T]; simp

@[simp, grind =] theorem torusLogTDerivation_tInv :
    (torusLogTDerivation γ : Module.End K (QuantumGWA K γ 1)) (tInv γ 1) = -tInv γ 1 := by
  rw [tInv_def, torusLogTDerivation_ι, LaurentPolynomial.derivative_T, Int.cast_neg, Int.cast_one,
    neg_one_mul, LaurentPolynomial.T_mul, neg_mul, ← LaurentPolynomial.T_add, sub_add_cancel,
    map_neg]

@[simp, grind =] theorem torusLogTDerivation_genPow (n : ℤ) :
    (torusLogTDerivation γ : Module.End K (QuantumGWA K γ 1)) (genPow γ 1 n) = 0 := by
  simpa using torusLogTDerivation_ι_mul_genPow (γ := γ) 1 n

@[simp, grind =] theorem torusLogTDerivation_x :
    (torusLogTDerivation γ : Module.End K (QuantumGWA K γ 1)) (x γ 1) = 0 := by
  simpa using torusLogTDerivation_genPow (γ := γ) 1

@[simp, grind =] theorem torusLogTDerivation_y :
    (torusLogTDerivation γ : Module.End K (QuantumGWA K γ 1)) (y γ 1) = 0 := by
  simpa using torusLogTDerivation_genPow (γ := γ) (-1)

/-- Uniqueness characterization of `QuantumGWA.torusLogTDerivation`: a $K$-derivation $D$ of
`QuantumGWA K γ 1` equals `torusLogTDerivation γ` iff $D(t) = t$, $D(x) = 0$, and $D(y) = 0$. -/
theorem eq_torusLogTDerivation_iff {D : TauCeti.derivationLieAlgebra K (QuantumGWA K γ 1)} :
    D = torusLogTDerivation γ ↔
      (D : Module.End K (QuantumGWA K γ 1)) (t γ 1) = t γ 1 ∧
        (D : Module.End K (QuantumGWA K γ 1)) (x γ 1) = 0 ∧
        (D : Module.End K (QuantumGWA K γ 1)) (y γ 1) = 0 := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨ht, hx, hy⟩ ↦ ext_derivation ?_ ?_ ?_⟩
  · simp [ht]
  · simp [hx]
  · simp [hy]

/-- Sharpness at $a = 1$: over any nontrivial commutative ring $K$, `torusLogTDerivation γ` is not
of the form $\mathrm{ad}_u + \delta_c$ for any $u \in K[t^{\pm 1}](\sigma_\gamma, 1)$ and
$c \in K$. -/
theorem not_exists_inner_add_scalarDerivation_torusLogTDerivation [Nontrivial K] (γ : Kˣ) :
    ¬ ∃ (u : QuantumGWA K γ 1) (c : K),
      torusLogTDerivation γ = TauCeti.innerDerivation K u + scalarDerivation γ 1 c := by
  rintro ⟨u, c, h⟩
  have ht := congrArg (fun D : TauCeti.derivationLieAlgebra K (QuantumGWA K γ 1) ↦
    (D : Module.End K (QuantumGWA K γ 1)) (t γ 1)) h
  rw [torusLogTDerivation_t, AddMemClass.coe_add, LinearMap.add_apply, scalarDerivation_t,
    add_zero] at ht
  have hrepr0 := congrArg (fun z ↦ (leftBasis γ 1).repr z 0) ht
  rw [leftBasis_repr_innerDerivation_t, zpow_zero, Units.val_one, sub_self, zero_smul,
    t_def, GeneralizedWeylAlgebra.leftBasis_repr_ι, Finsupp.single_eq_same] at hrepr0
  have hc1 := congrArg (fun p : LaurentPolynomial K ↦ p.coeff 1) hrepr0
  simp at hc1

end TorusLemmas
end QuantumTorusSharpness

end QuantumGWA

end RingTheory

end PaperLib
