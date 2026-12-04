/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# The Koszul–de Rham Bicomplex, Characteristic-Free Homotopy, and BGG Duality

For a finite basis `b : Module.Basis κ R M` over a commutative ring `R`, this module develops the
Koszul–de Rham bicomplex on `MvPolynomial κ R ⊗[R] ExteriorAlgebra R M`, the Cartan–Euler homotopy
identity, a characteristic-free telescoping contracting homotopy for positive-degree Koszul
acyclicity, and Bernstein–Gelfand–Gelfand (BGG) duality on `SymmetricAlgebra R V`. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MvPolynomial.eulerOperator`, `PaperLib.MvPolynomial.killVar`,
  `PaperLib.MvPolynomial.divVar`: polynomial Euler operator, coordinate killing endomorphism, and
  coordinate monomial division.
* `PaperLib.Module.Basis.koszulBoundary`, `PaperLib.Module.Basis.deRhamDifferential`,
  `PaperLib.Module.Basis.koszulTotalEuler`, `PaperLib.Module.Basis.koszulBidegreeSubmodule`,
  `PaperLib.Module.Basis.koszulTotalDegreeSubmodule`: differentials, total Euler operator, and
  bihomogeneous/total-degree submodules of the Koszul–de Rham bicomplex.
* `PaperLib.Module.Basis.exteriorCoordProj`, `PaperLib.Module.Basis.koszulCoordProj`,
  `PaperLib.Module.Basis.koszulStepHomotopy`, `PaperLib.Module.Basis.koszulListProj`,
  `PaperLib.Module.Basis.koszulListHomotopy`, `PaperLib.ExteriorAlgebra.koszulAugProj`,
  `PaperLib.Module.Basis.koszulHomotopy`: telescoping deformation retraction onto the augmentation
  component.
* `PaperLib.ExteriorAlgebra.koszulFinTwoCycle`: explicit nonzero degree-`2` Koszul cycle on
  `Fin 2 → R`.
* `PaperLib.Module.Basis.bggLeftDifferential`, `PaperLib.Module.Basis.bggRightDifferential`,
  `PaperLib.SymmetricAlgebra.tensorHomEquiv`, `PaperLib.Module.Basis.bggKoszulEquiv`: BGG
  differentials, tensor-Hom adjunction, and Koszul comparison isomorphism.

## Main results

* `PaperLib.MvPolynomial.eulerOperator_of_mem_homogeneousSubmodule`: Euler's homogeneous
  polynomial identity.
* `PaperLib.Module.Basis.koszulBoundary_comp_koszulBoundary`,
  `PaperLib.Module.Basis.deRhamDifferential_comp_deRhamDifferential`,
  `PaperLib.Module.Basis.koszulBoundary_comp_deRhamDifferential_add`: square-zero laws and the
  Cartan–Euler homotopy identity.
* `PaperLib.Module.Basis.koszulBoundary_comp_koszulHomotopy_add`,
  `PaperLib.Module.Basis.koszulBoundary_koszulHomotopy_of_cycle`: characteristic-free contracting
  homotopy and positive-degree Koszul acyclicity.
* `PaperLib.Module.Basis.bggLeftDifferential_comp_self`,
  `PaperLib.Module.Basis.bggRightDifferential_comp_self`,
  `PaperLib.Module.Basis.tensorHomEquiv_comp_bggLeftDifferential`,
  `PaperLib.Module.Basis.bggKoszulEquiv_comp_bggLeftDifferential`: square-zero BGG differentials,
  adjunction intertwining, and Koszul comparison.

## References

* [D. Eisenbud, *Commutative Algebra: with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Graduate Texts in Mathematics 150, Springer-Verlag, New York, doi:10.1007/978-1-4612-5350-1,
  ISBN 978-0-387-94268-1.
* [I. N. Bernstein, I. M. Gelfand, and S. I. Gelfand, *Algebraic bundles over Pn and problems of
  linear algebra*][bgg_1978] (1978), Functional Analysis and Its Applications 12, 212–214,
  doi:10.1007/bf01681435.
* [D. Eisenbud, G. Fløystad, and F.-O. Schreyer, *Sheaf cohomology and free resolutions over
  exterior algebras*][eisenbud_floystad_schreyer_2003] (2003), Transactions of the American
  Mathematical Society 355(11), 4397–4426, doi:10.1090/s0002-9947-03-03291-4.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.

## Tags

Koszul complex, de Rham complex, Cartan-Euler identity, contracting homotopy, BGG duality
-/

public section

open scoped TensorProduct
open CliffordAlgebra

namespace PaperLib

/-! ### 1. Multivariate Polynomial Operators -/

namespace MvPolynomial

section PolyEuler

open _root_.MvPolynomial

variable {R κ : Type*} [CommRing R]

/-- **Polynomial Euler degree operator** `∑ i : κ, μ(X i) ∘ ∂/∂(X i)` on `MvPolynomial κ R`. -/
@[expose]
noncomputable def eulerOperator [Fintype κ] : _root_.Module.End R (_root_.MvPolynomial κ R) :=
  ∑ i : κ, Algebra.lmul R (_root_.MvPolynomial κ R) (X i) ∘ₗ (pderiv i).toLinearMap

/-- Definitional unfolding of `PaperLib.MvPolynomial.eulerOperator`. -/
theorem eulerOperator_def [Fintype κ] : eulerOperator (R := R) (κ := κ) =
    ∑ i : κ, Algebra.lmul R (_root_.MvPolynomial κ R) (X i) ∘ₗ (pderiv i).toLinearMap := rfl

/-- Pointwise evaluation `eulerOperator f = ∑ i, X i * pderiv i f`. -/
@[grind =]
theorem eulerOperator_apply [Fintype κ] (f : _root_.MvPolynomial κ R) :
    eulerOperator f = ∑ i : κ, X i * pderiv i f := by simp [eulerOperator_def]

/-- `PaperLib.MvPolynomial.eulerOperator` vanishes on constant polynomials `C r`. -/
@[simp, grind =]
theorem eulerOperator_C [Fintype κ] (r : R) :
    eulerOperator (C r : _root_.MvPolynomial κ R) = 0 := by simp [eulerOperator_apply]

/-- `PaperLib.MvPolynomial.eulerOperator` fixes each indeterminate `X j`. -/
@[simp, grind =]
theorem eulerOperator_X [Fintype κ] (j : κ) :
    eulerOperator (X j : _root_.MvPolynomial κ R) = X j := by
  classical
  rw [eulerOperator_apply]
  refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)).trans (by rw [pderiv_X_self, mul_one])
  rw [pderiv_X_of_ne hij.symm, mul_zero]

/-- `PaperLib.MvPolynomial.eulerOperator` scales each monomial `monomial s c` by its degree
`s.degree`. -/
@[simp, grind =]
theorem eulerOperator_monomial [Fintype κ] (s : κ →₀ ℕ) (c : R) :
    eulerOperator (monomial s c) = s.degree • monomial s c := by
  rw [eulerOperator_apply]; exact (isHomogeneous_monomial c rfl).sum_X_mul_pderiv

/-- **Euler's homogeneous polynomial identity**: `eulerOperator` acts as `p • f` on degree `p`. -/
theorem eulerOperator_of_mem_homogeneousSubmodule [Fintype κ] {p : ℕ}
    {f : _root_.MvPolynomial κ R} (hf : f ∈ homogeneousSubmodule κ R p) :
    eulerOperator f = p • f := by
  rw [eulerOperator_apply]; exact ((mem_homogeneousSubmodule p f).mp hf).sum_X_mul_pderiv

/-- Single-coordinate variable-killing endomorphism `Q_k : MvPolynomial κ R →ₐ[R] MvPolynomial κ R`
sending `X k ↦ 0` and fixing `X j` for `j ≠ k`. -/
noncomputable def killVar (k : κ) : _root_.MvPolynomial κ R →ₐ[R] _root_.MvPolynomial κ R := by
  classical exact aeval (Function.update X k 0)

/-- Definitional unfolding of `PaperLib.MvPolynomial.killVar` given `[DecidableEq κ]`. -/
theorem killVar_def [DecidableEq κ] (k : κ) :
    killVar (R := R) k = aeval (Function.update X k 0) := by
  dsimp only [killVar]
  congr!

/-- `PaperLib.MvPolynomial.killVar k` fixes every constant polynomial `C r`. -/
@[grind =]
theorem killVar_C (k : κ) (r : R) : killVar k (C r : _root_.MvPolynomial κ R) = C r :=
  AlgHom.commutes (killVar k) r

/-- `PaperLib.MvPolynomial.killVar k` sends the indeterminate `X k` to `0`. -/
@[simp, grind =]
theorem killVar_X_self (k : κ) : killVar (R := R) k (X k) = 0 := by
  classical simp [killVar_def]

/-- `PaperLib.MvPolynomial.killVar k` fixes every indeterminate `X j` with `j ≠ k`. -/
@[simp, grind =]
theorem killVar_X_of_ne {k j : κ} (hjk : j ≠ k) :
    killVar (R := R) k (X j) = X j := by classical simp [killVar_def, hjk]

/-- `PaperLib.MvPolynomial.killVar k` keeps `monomial s c` if `s k = 0` and kills it otherwise. -/
@[simp, grind =]
theorem killVar_monomial (k : κ) (s : κ →₀ ℕ) (c : R) :
    killVar k (monomial s c) = if s k = 0 then monomial s c else 0 := by
  classical
  rw [killVar_def, aeval_monomial, algebraMap_eq]; split_ifs with hsk
  · rw [monomial_eq]; congr 1; refine Finsupp.prod_congr fun i hi ↦ ?_
    simp [Function.update_of_ne (fun h : i = k ↦ Finsupp.mem_support_iff.mp hi (h ▸ hsk))]
  · rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsk)
      (by simp [zero_pow hsk]), mul_zero]

private theorem killVar_mem_homogeneousSubmodule (k : κ) {p : ℕ} {f : _root_.MvPolynomial κ R}
    (hf : f ∈ homogeneousSubmodule κ R p) : killVar k f ∈ homogeneousSubmodule κ R p := by
  classical
  rw [killVar_def, mem_homogeneousSubmodule]
  have h := ((mem_homogeneousSubmodule p f).mp hf).aeval (Function.update X k 0) (n := 1) fun i ↦ by
    rcases eq_or_ne i k with rfl | hik
    · simpa using isHomogeneous_zero κ R 1
    · simpa [Function.update_of_ne hik] using isHomogeneous_X R i
  rwa [one_mul] at h

/-- Single-coordinate monomial division operator `D_k : Module.End R (MvPolynomial κ R)` sending
`c X^s` to `c X^{s - e_k}` when `s k > 0` and to `0` when `s k = 0`. -/
@[expose]
noncomputable def divVar (k : κ) : _root_.Module.End R (_root_.MvPolynomial κ R) where
  toFun f := f.divMonomial (Finsupp.single k 1)
  map_add' f g := add_divMonomial f g (Finsupp.single k 1)
  map_smul' _ _ := by ext d; simp

/-- Pointwise evaluation `divVar k f = f.divMonomial (Finsupp.single k 1)`. -/
@[grind =]
theorem divVar_apply (k : κ) (f : _root_.MvPolynomial κ R) :
    divVar k f = f.divMonomial (Finsupp.single k 1) := rfl

/-- Coefficient formula `(divVar k f).coeff d = f.coeff (Finsupp.single k 1 + d)`. -/
@[simp, grind =]
theorem coeff_divVar (k : κ) (f : _root_.MvPolynomial κ R) (d : κ →₀ ℕ) :
    (divVar k f).coeff d = f.coeff (Finsupp.single k 1 + d) := rfl

/-- Action of `PaperLib.MvPolynomial.divVar k` on a monomial `monomial s c`. -/
@[simp, grind =]
theorem divVar_monomial (k : κ) (s : κ →₀ ℕ) (c : R) :
    divVar k (monomial s c) = if s k = 0 then 0 else monomial (s - Finsupp.single k 1) c := by
  classical
  by_cases hsk : s k = 0
  · rw [ite_eq_left hsk]; ext d
    rw [coeff_divVar, coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine ite_eq_right_iff.mpr fun hs ↦ ?_
    have hk := congrArg (fun u : κ →₀ ℕ ↦ u k) hs
    rw [hsk, Finsupp.add_apply, Finsupp.single_eq_same] at hk; omega
  · rw [ite_eq_right hsk, show monomial s c = X k * monomial (s - Finsupp.single k 1) c by
      rw [X, monomial_mul_monomial, one_mul, add_comm, Finsupp.sub_add_single_one_cancel hsk],
      divVar_apply, X_mul_divMonomial]

/-- `PaperLib.MvPolynomial.divVar k` annihilates constant polynomials `C r`. -/
@[simp, grind =]
theorem divVar_C (k : κ) (r : R) : divVar k (C r : _root_.MvPolynomial κ R) = 0 := by
  rw [← monomial_zero', divVar_monomial]; simp

/-- `PaperLib.MvPolynomial.divVar k` sends `X k` to `1`. -/
@[simp, grind =]
theorem divVar_X_self (k : κ) : divVar k (X k : _root_.MvPolynomial κ R) = 1 :=
  X_divMonomial k

/-- `PaperLib.MvPolynomial.divVar k` vanishes on every indeterminate `X j` with `j ≠ k`. -/
@[simp, grind =]
theorem divVar_X_of_ne {k j : κ} (hjk : j ≠ k) :
    divVar k (X j : _root_.MvPolynomial κ R) = 0 := by
  rw [X, divVar_monomial, ite_eq_left (Finsupp.single_eq_of_ne hjk.symm)]

/-- `PaperLib.MvPolynomial.divVar k` is a left inverse to multiplication by `X k`. -/
@[simp, grind =]
theorem divVar_X_mul (k : κ) (f : _root_.MvPolynomial κ R) : divVar k (X k * f) = f :=
  X_mul_divMonomial k f

private theorem divVar_X_mul_of_ne {k j : κ} (hjk : j ≠ k) (f : _root_.MvPolynomial κ R) :
    divVar k (X j * f) = X j * divVar k f := by
  induction f using _root_.MvPolynomial.induction_on' with
  | add p q ihp ihq => rw [mul_add, map_add, map_add, mul_add, ihp, ihq]
  | monomial s c =>
    rw [X, monomial_mul_monomial, one_mul, divVar_monomial, divVar_monomial,
      Finsupp.add_apply, Finsupp.single_eq_of_ne hjk.symm, zero_add]
    split_ifs with hsk
    · rw [mul_zero]
    · rw [monomial_mul_monomial, one_mul]
      refine congrArg (fun u ↦ monomial u c) (Finsupp.ext fun i ↦ ?_)
      rcases eq_or_ne i k with rfl | hik
      · simp [Finsupp.single_eq_of_ne hjk.symm]
      · simp [Finsupp.single_eq_of_ne hik]

private theorem X_mul_divVar_add_killVar (k : κ) (f : _root_.MvPolynomial κ R) :
    X k * divVar k f + killVar k f = f := by
  induction f using _root_.MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, mul_add]
    calc
      X k * divVar k p + X k * divVar k q + (killVar k p + killVar k q)
        = (X k * divVar k p + killVar k p) + (X k * divVar k q + killVar k q) := by abel
      _ = p + q := by rw [ihp, ihq]
  | monomial s c =>
    rw [divVar_monomial, killVar_monomial]; split_ifs with hsk
    · simp
    · rw [add_zero, X, monomial_mul_monomial, one_mul, add_comm,
        Finsupp.sub_add_single_one_cancel hsk]

private theorem divVar_eq_zero_of_mem_homogeneousSubmodule_zero (k : κ)
    {f : _root_.MvPolynomial κ R} (hf : f ∈ homogeneousSubmodule κ R 0) : divVar k f = 0 := by
  rw [homogeneousSubmodule_zero, Submodule.mem_one] at hf
  obtain ⟨r, rfl⟩ := hf; rw [algebraMap_eq, divVar_C]

private theorem divVar_mem_homogeneousSubmodule (k : κ) {p : ℕ} {f : _root_.MvPolynomial κ R}
    (hf : f ∈ homogeneousSubmodule κ R (p + 1)) : divVar k f ∈ homogeneousSubmodule κ R p := by
  rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single] at hf
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨s, hs, rfl⟩ := hx; change divVar k (monomial s 1) ∈ homogeneousSubmodule κ R p
    rw [divVar_monomial]; split_ifs with hsk
    · exact zero_mem _
    · refine isHomogeneous_monomial 1 ?_
      have hdeg : (s - Finsupp.single k 1 + Finsupp.single k 1).degree = p + 1 := by
        rw [Finsupp.sub_add_single_one_cancel hsk]; exact hs
      rw [map_add, Finsupp.degree_single] at hdeg; omega
  | zero => simp
  | add _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

end PolyEuler
end MvPolynomial

/-! ### 2. The Koszul–de Rham Bicomplex and the Cartan–Euler Homotopy Identity -/

namespace Module.Basis

section KoszulDeRham

variable {R κ M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Koszul boundary differential** `∂_b = ∑ i : κ, μ(X i) ⊗ ι(b.coord i)`. -/
@[expose]
noncomputable def koszulBoundary [Fintype κ] (b : _root_.Module.Basis κ R M) :
    _root_.Module.End R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :=
  ∑ i : κ, TensorProduct.map (Algebra.lmul R (_root_.MvPolynomial κ R) (_root_.MvPolynomial.X i))
    (contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i))

/-- Definitional unfolding of `PaperLib.Module.Basis.koszulBoundary`. -/
theorem koszulBoundary_def [Fintype κ] (b : _root_.Module.Basis κ R M) :
    koszulBoundary b = ∑ i : κ,
      TensorProduct.map (Algebra.lmul R (_root_.MvPolynomial κ R) (_root_.MvPolynomial.X i))
        (contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i)) := rfl

/-- Action of `koszulBoundary b` on a pure tensor `f ⊗ₜ[R] ω`. -/
@[simp, grind =]
theorem koszulBoundary_tmul [Fintype κ] (b : _root_.Module.Basis κ R M)
    (f : _root_.MvPolynomial κ R) (ω : _root_.ExteriorAlgebra R M) :
    koszulBoundary b (f ⊗ₜ[R] ω) = ∑ i : κ, (_root_.MvPolynomial.X i * f) ⊗ₜ[R]
      contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) ω := by
  simp [koszulBoundary_def]

/-- **Algebraic de Rham coboundary differential** `d_b = ∑ i : κ, (∂/∂X_i) ⊗ ε(b i)`. -/
@[expose]
noncomputable def deRhamDifferential [Fintype κ] (b : _root_.Module.Basis κ R M) :
    _root_.Module.End R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :=
  ∑ i : κ, TensorProduct.map (_root_.MvPolynomial.pderiv i).toLinearMap
    (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R (b i)))

/-- Definitional unfolding of `PaperLib.Module.Basis.deRhamDifferential`. -/
theorem deRhamDifferential_def [Fintype κ] (b : _root_.Module.Basis κ R M) :
    deRhamDifferential b = ∑ i : κ,
      TensorProduct.map (_root_.MvPolynomial.pderiv i).toLinearMap
        (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R (b i))) := rfl

/-- Action of `deRhamDifferential b` on a pure tensor `f ⊗ₜ[R] ω`. -/
@[simp, grind =]
theorem deRhamDifferential_tmul [Fintype κ] (b : _root_.Module.Basis κ R M)
    (f : _root_.MvPolynomial κ R) (ω : _root_.ExteriorAlgebra R M) :
    deRhamDifferential b (f ⊗ₜ[R] ω) =
      ∑ i : κ, _root_.MvPolynomial.pderiv i f ⊗ₜ[R] (_root_.ExteriorAlgebra.ι R (b i) * ω) := by
  simp [deRhamDifferential_def]

/-- **Total Euler bidegree operator** `E_poly ⊗ id + id ⊗ E_M`. -/
@[expose]
noncomputable def koszulTotalEuler [Fintype κ] (b : _root_.Module.Basis κ R M) :
    _root_.Module.End R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :=
  let _ := b; TensorProduct.map MvPolynomial.eulerOperator LinearMap.id +
    TensorProduct.map LinearMap.id _root_.ExteriorAlgebra.eulerOperator

/-- Definitional unfolding of `PaperLib.Module.Basis.koszulTotalEuler`. -/
theorem koszulTotalEuler_def [Fintype κ] (b : _root_.Module.Basis κ R M) :
    koszulTotalEuler b = TensorProduct.map MvPolynomial.eulerOperator LinearMap.id +
      TensorProduct.map LinearMap.id _root_.ExteriorAlgebra.eulerOperator := rfl

/-- Action of `koszulTotalEuler b` on a pure tensor `f ⊗ₜ[R] ω`. -/
@[simp, grind =]
theorem koszulTotalEuler_tmul [Fintype κ] (b : _root_.Module.Basis κ R M)
    (f : _root_.MvPolynomial κ R) (ω : _root_.ExteriorAlgebra R M) :
    koszulTotalEuler b (f ⊗ₜ[R] ω) = MvPolynomial.eulerOperator f ⊗ₜ[R] ω +
      f ⊗ₜ[R] _root_.ExteriorAlgebra.eulerOperator ω := by
  simp [koszulTotalEuler_def]

/-- The `(p, q)`-bihomogeneous `R`-submodule of `MvPolynomial κ R ⊗[R] ExteriorAlgebra R M`. -/
@[expose]
noncomputable def koszulBidegreeSubmodule (b : _root_.Module.Basis κ R M) (p q : ℕ) :
    Submodule R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :=
  let _ := b
  Submodule.map₂ (TensorProduct.mk R (_root_.MvPolynomial κ R) (_root_.ExteriorAlgebra R M))
    (_root_.MvPolynomial.homogeneousSubmodule κ R p) (⋀[R]^q M)

/-- Definitional unfolding of `PaperLib.Module.Basis.koszulBidegreeSubmodule`. -/
theorem koszulBidegreeSubmodule_def (b : _root_.Module.Basis κ R M) (p q : ℕ) :
    koszulBidegreeSubmodule b p q =
      Submodule.map₂ (TensorProduct.mk R (_root_.MvPolynomial κ R) (_root_.ExteriorAlgebra R M))
        (_root_.MvPolynomial.homogeneousSubmodule κ R p) (⋀[R]^q M) := rfl

/-- A pure tensor `f ⊗ₜ[R] ω` of polynomial degree `p` and exterior degree `q` lies in
`koszulBidegreeSubmodule b p q`. -/
theorem tmul_mem_koszulBidegreeSubmodule (b : _root_.Module.Basis κ R M) {p q : ℕ}
    {f : _root_.MvPolynomial κ R} (hf : f ∈ _root_.MvPolynomial.homogeneousSubmodule κ R p)
    {ω : _root_.ExteriorAlgebra R M} (hω : ω ∈ ⋀[R]^q M) :
    f ⊗ₜ[R] ω ∈ koszulBidegreeSubmodule b p q :=
  Submodule.apply_mem_map₂ _ hf hω

/-- The total-degree-`n` `R`-submodule `∑_{p + q = n} K(b)_{p, q}`. -/
@[expose]
noncomputable def koszulTotalDegreeSubmodule (b : _root_.Module.Basis κ R M) (n : ℕ) :
    Submodule R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :=
  ⨆ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, koszulBidegreeSubmodule b pq.1.1 pq.1.2

/-- Definitional unfolding of `PaperLib.Module.Basis.koszulTotalDegreeSubmodule`. -/
theorem koszulTotalDegreeSubmodule_def (b : _root_.Module.Basis κ R M) (n : ℕ) :
    koszulTotalDegreeSubmodule b n =
      ⨆ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, koszulBidegreeSubmodule b pq.1.1 pq.1.2 := rfl

/-- Inclusion of the `(p, q)`-bidegree submodule into `koszulTotalDegreeSubmodule b n` whenever
`p + q = n`. -/
theorem koszulBidegreeSubmodule_le_totalDegree (b : _root_.Module.Basis κ R M) {p q n : ℕ}
    (h : p + q = n) : koszulBidegreeSubmodule b p q ≤ koszulTotalDegreeSubmodule b n :=
  le_iSup (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} ↦
    koszulBidegreeSubmodule b pq.1.1 pq.1.2) ⟨(p, q), h⟩

/-- Equivalence between the antidiagonal `p + q = n` supremum and the `Fin (n + 1)` supremum. -/
theorem koszulTotalDegreeSubmodule_eq_iSup_fin (b : _root_.Module.Basis κ R M) (n : ℕ) :
    koszulTotalDegreeSubmodule b n =
      ⨆ p : Fin (n + 1), koszulBidegreeSubmodule b p (n - p) := by
  refine le_antisymm (iSup_le fun pq ↦ ?_) (iSup_le fun p ↦ ?_)
  · rw [show pq.1.2 = n - pq.1.1 by omega]
    exact le_iSup (fun i : Fin (n + 1) ↦ koszulBidegreeSubmodule b i (n - i)) ⟨pq.1.1, by omega⟩
  · exact koszulBidegreeSubmodule_le_totalDegree b (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))

/-- **Square-zero law for the Koszul boundary**: `∂_b ∘ ∂_b = 0`. -/
@[simp, grind =]
theorem koszulBoundary_comp_koszulBoundary [Fintype κ] (b : _root_.Module.Basis κ R M) :
    koszulBoundary b ∘ₗ koszulBoundary b = 0 := by
  refine TensorProduct.ext' fun f ω ↦ ?_
  simp only [LinearMap.comp_apply, koszulBoundary_tmul, map_sum, LinearMap.zero_apply]
  refine Finset.sum_sum_eq_zero_of_diag Finset.univ (fun i _ ↦ ?_) (fun i _ j _ _ ↦ ?_)
  · rw [contractLeft_contractLeft, TensorProduct.tmul_zero]
  · rw [show _root_.MvPolynomial.X j * (_root_.MvPolynomial.X i * f) =
        _root_.MvPolynomial.X i * (_root_.MvPolynomial.X j * f) by ring,
      ← TensorProduct.tmul_add, contractLeft_comm (b.coord j) (b.coord i) ω, neg_add_cancel,
      TensorProduct.tmul_zero]

/-- Pointwise square-zero law `∂_b (∂_b z) = 0` for the Koszul boundary. -/
@[grind =]
theorem koszulBoundary_koszulBoundary [Fintype κ] (b : _root_.Module.Basis κ R M)
    (z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :
    koszulBoundary b (koszulBoundary b z) = 0 :=
  DFunLike.congr_fun (koszulBoundary_comp_koszulBoundary b) z

/-- **Square-zero law for the algebraic de Rham differential**: `d_b ∘ d_b = 0`. -/
@[simp, grind =]
theorem deRhamDifferential_comp_deRhamDifferential [Fintype κ] (b : _root_.Module.Basis κ R M) :
    deRhamDifferential b ∘ₗ deRhamDifferential b = 0 := by
  refine TensorProduct.ext' fun f ω ↦ ?_
  simp only [LinearMap.comp_apply, deRhamDifferential_tmul, map_sum, LinearMap.zero_apply]
  refine Finset.sum_sum_eq_zero_of_diag Finset.univ (fun i _ ↦ ?_) (fun i _ j _ _ ↦ ?_)
  · rw [← mul_assoc, _root_.ExteriorAlgebra.ι_sq_zero, zero_mul, TensorProduct.tmul_zero]
  · rw [_root_.MvPolynomial.pderiv_comm j i f, ← TensorProduct.tmul_add, ← mul_assoc, ← mul_assoc,
      ← add_mul, _root_.ExteriorAlgebra.ι_add_mul_swap, zero_mul, TensorProduct.tmul_zero]

/-- Pointwise square-zero law `d_b (d_b z) = 0` for the algebraic de Rham differential. -/
@[grind =]
theorem deRhamDifferential_deRhamDifferential [Fintype κ] (b : _root_.Module.Basis κ R M)
    (z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :
    deRhamDifferential b (deRhamDifferential b z) = 0 :=
  DFunLike.congr_fun (deRhamDifferential_comp_deRhamDifferential b) z

/-- **Cartan–Euler homotopy identity**: `∂_b ∘ d_b + d_b ∘ ∂_b = koszulTotalEuler`. -/
theorem koszulBoundary_comp_deRhamDifferential_add [Fintype κ] (b : _root_.Module.Basis κ R M) :
    koszulBoundary b ∘ₗ deRhamDifferential b + deRhamDifferential b ∘ₗ koszulBoundary b =
      koszulTotalEuler b := by
  classical
  refine TensorProduct.ext' fun f ω ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, deRhamDifferential_tmul,
    koszulBoundary_tmul, map_sum]
  rw [Finset.sum_comm (s := Finset.univ)]; simp_rw [← Finset.sum_add_distrib]
  have hterm : ∀ i j : κ,
      (_root_.MvPolynomial.X j * _root_.MvPolynomial.pderiv i f) ⊗ₜ[R]
          contractLeft (b.coord j) (_root_.ExteriorAlgebra.ι R (b i) * ω) +
        _root_.MvPolynomial.pderiv i (_root_.MvPolynomial.X j * f) ⊗ₜ[R]
          (_root_.ExteriorAlgebra.ι R (b i) * contractLeft (b.coord j) ω) =
        (if i = j then (_root_.MvPolynomial.X i * _root_.MvPolynomial.pderiv i f) ⊗ₜ[R] ω
          else 0) +
        (if i = j then f ⊗ₜ[R] (_root_.ExteriorAlgebra.ι R (b i) *
            contractLeft (b.coord i) ω) else 0) := fun i j ↦ by
    rw [_root_.MvPolynomial.pderiv_mul, contractLeft_ι_mul, TensorProduct.tmul_sub,
      TensorProduct.add_tmul]
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte, _root_.MvPolynomial.pderiv_X_self, one_mul, b.coord_apply,
        b.repr_self, Finsupp.single_eq_same, one_smul]; abel
    · simp only [hij, ↓reduceIte, _root_.MvPolynomial.pderiv_X_of_ne (Ne.symm hij), zero_mul,
        zero_add, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij), zero_smul,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_sub]; abel
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← TensorProduct.sum_tmul,
    ← TensorProduct.tmul_sum, ← MvPolynomial.eulerOperator_apply,
    b.sum_ι_mul_contractLeft_coord, koszulTotalEuler_tmul]

/-- Pointwise Cartan–Euler homotopy identity `∂_b (d_b z) + d_b (∂_b z) = koszulTotalEuler z`. -/
theorem koszulBoundary_deRhamDifferential_add [Fintype κ] (b : _root_.Module.Basis κ R M)
    (z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :
    koszulBoundary b (deRhamDifferential b z) + deRhamDifferential b (koszulBoundary b z) =
      koszulTotalEuler b z :=
  DFunLike.congr_fun (koszulBoundary_comp_deRhamDifferential_add b) z

/-- `koszulBoundary` shifts bidegree `(p, q + 1)` into `(p + 1, q)`. -/
theorem koszulBoundary_mem_koszulBidegreeSubmodule [Fintype κ] (b : _root_.Module.Basis κ R M)
    {p q : ℕ} {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulBidegreeSubmodule b p (q + 1)) :
    koszulBoundary b z ∈ koszulBidegreeSubmodule b (p + 1) q := by
  refine (Submodule.map₂_le.mpr fun f hf ω hω ↦ ?_ :
    koszulBidegreeSubmodule b p (q + 1) ≤ (koszulBidegreeSubmodule b (p + 1) q).comap _) hz
  rw [Submodule.mem_comap, TensorProduct.mk_apply, koszulBoundary_tmul]
  refine Submodule.sum_mem _ fun i _ ↦ tmul_mem_koszulBidegreeSubmodule b ?_
    (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower (b.coord i) hω)
  rw [_root_.MvPolynomial.mem_homogeneousSubmodule, add_comm p 1]
  exact (_root_.MvPolynomial.isHomogeneous_X R i).mul
    ((_root_.MvPolynomial.mem_homogeneousSubmodule p f).mp hf)

/-- `koszulBoundary` vanishes on bidegree `(p, 0)`. -/
theorem koszulBoundary_eq_zero_of_mem_koszulBidegreeSubmodule_zero [Fintype κ]
    (b : _root_.Module.Basis κ R M) {p : ℕ}
    {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulBidegreeSubmodule b p 0) : koszulBoundary b z = 0 := by
  refine (Submodule.map₂_le.mpr fun _ _ ω hω ↦ ?_ :
    koszulBidegreeSubmodule b p 0 ≤ LinearMap.ker (koszulBoundary b)) hz
  rw [LinearMap.mem_ker, TensorProduct.mk_apply, koszulBoundary_tmul]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero (b.coord i) hω,
      TensorProduct.tmul_zero]

/-- `koszulBoundary` preserves `koszulTotalDegreeSubmodule b n` for every `n : ℕ`. -/
theorem koszulBoundary_mem_koszulTotalDegreeSubmodule [Fintype κ] (b : _root_.Module.Basis κ R M)
    {n : ℕ} {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulTotalDegreeSubmodule b n) :
    koszulBoundary b z ∈ koszulTotalDegreeSubmodule b n := by
  refine (iSup_le fun ⟨⟨p, q⟩, hpq⟩ _ hx ↦ ?_ :
    koszulTotalDegreeSubmodule b n ≤ (koszulTotalDegreeSubmodule b n).comap (koszulBoundary b)) hz
  dsimp only at hpq hx; rcases q with _ | q
  · rw [Submodule.mem_comap, koszulBoundary_eq_zero_of_mem_koszulBidegreeSubmodule_zero b hx]
    exact zero_mem _
  · exact koszulBidegreeSubmodule_le_totalDegree b (by omega)
      (koszulBoundary_mem_koszulBidegreeSubmodule b hx)

/-- `deRhamDifferential` shifts bidegree `(p + 1, q)` into `(p, q + 1)`. -/
theorem deRhamDifferential_mem_koszulBidegreeSubmodule [Fintype κ] (b : _root_.Module.Basis κ R M)
    {p q : ℕ} {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulBidegreeSubmodule b (p + 1) q) :
    deRhamDifferential b z ∈ koszulBidegreeSubmodule b p (q + 1) := by
  refine (Submodule.map₂_le.mpr fun f hf ω hω ↦ ?_ :
    koszulBidegreeSubmodule b (p + 1) q ≤ (koszulBidegreeSubmodule b p (q + 1)).comap _) hz
  rw [Submodule.mem_comap, TensorProduct.mk_apply, deRhamDifferential_tmul]
  refine Submodule.sum_mem _ fun i _ ↦ tmul_mem_koszulBidegreeSubmodule b ?_
    (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower (b i) hω)
  simpa using ((_root_.MvPolynomial.mem_homogeneousSubmodule (p + 1) f).mp hf).pderiv (i := i)

/-- `deRhamDifferential` vanishes on bidegree `(0, q)`. -/
theorem deRhamDifferential_eq_zero_of_mem_koszulBidegreeSubmodule_zero [Fintype κ]
    (b : _root_.Module.Basis κ R M) {q : ℕ}
    {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulBidegreeSubmodule b 0 q) : deRhamDifferential b z = 0 := by
  refine (Submodule.map₂_le.mpr fun f hf _ _ ↦ ?_ :
    koszulBidegreeSubmodule b 0 q ≤ LinearMap.ker (deRhamDifferential b)) hz
  rw [_root_.MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hf
  obtain ⟨r, rfl⟩ := hf
  rw [LinearMap.mem_ker, TensorProduct.mk_apply, _root_.MvPolynomial.algebraMap_eq,
    deRhamDifferential_tmul]; simp

/-- `deRhamDifferential` preserves `koszulTotalDegreeSubmodule b n` for every `n : ℕ`. -/
theorem deRhamDifferential_mem_koszulTotalDegreeSubmodule [Fintype κ]
    (b : _root_.Module.Basis κ R M) {n : ℕ}
    {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulTotalDegreeSubmodule b n) :
    deRhamDifferential b z ∈ koszulTotalDegreeSubmodule b n := by
  refine (iSup_le fun ⟨⟨p, q⟩, hpq⟩ _ hx ↦ ?_ :
    koszulTotalDegreeSubmodule b n ≤
      (koszulTotalDegreeSubmodule b n).comap (deRhamDifferential b)) hz
  dsimp only at hpq hx; rcases p with _ | p
  · rw [Submodule.mem_comap, deRhamDifferential_eq_zero_of_mem_koszulBidegreeSubmodule_zero b hx]
    exact zero_mem _
  · exact koszulBidegreeSubmodule_le_totalDegree b (by omega)
      (deRhamDifferential_mem_koszulBidegreeSubmodule b hx)

/-- `koszulTotalEuler` acts on `koszulBidegreeSubmodule b p q` with eigenvalue `p + q`. -/
theorem koszulTotalEuler_of_mem_koszulBidegreeSubmodule [Fintype κ] (b : _root_.Module.Basis κ R M)
    {p q : ℕ} {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulBidegreeSubmodule b p q) : koszulTotalEuler b z = (p + q) • z := by
  refine sub_eq_zero.mp <| (Submodule.map₂_le.mpr fun f hf ω hω ↦ ?_ :
    koszulBidegreeSubmodule b p q ≤
      LinearMap.ker (koszulTotalEuler b - (p + q) • LinearMap.id)) hz
  rw [LinearMap.mem_ker, TensorProduct.mk_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, koszulTotalEuler_tmul,
    MvPolynomial.eulerOperator_of_mem_homogeneousSubmodule hf,
    _root_.ExteriorAlgebra.eulerOperator_of_mem_exteriorPower hω,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, sub_self]

/-- **Total-degree Cartan–Euler identity**: `∂_b (d_b z) + d_b (∂_b z) = n • z` on degree `n`. -/
theorem koszulBoundary_deRhamDifferential_add_of_mem_totalDegree [Fintype κ]
    (b : _root_.Module.Basis κ R M) {n : ℕ}
    {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulTotalDegreeSubmodule b n) :
    koszulBoundary b (deRhamDifferential b z) + deRhamDifferential b (koszulBoundary b z) =
      n • z := by
  rw [koszulBoundary_deRhamDifferential_add]
  refine sub_eq_zero.mp <| (iSup_le fun pq _ hx ↦ ?_ :
    koszulTotalDegreeSubmodule b n ≤
      LinearMap.ker (koszulTotalEuler b - n • LinearMap.id)) hz
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    koszulTotalEuler_of_mem_koszulBidegreeSubmodule b hx, pq.2, sub_self]

end KoszulDeRham
end Module.Basis

/-! ### 3. Telescoping Deformation Retraction and Characteristic-Free Koszul Acyclicity -/

namespace ExteriorAlgebra

section KoszulAugProj

variable {R κ M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Koszul augmentation projection** `Π_aug = ev_0 ⊗ ⋀(0)`. -/
@[expose]
noncomputable def koszulAugProj :
    _root_.Module.End R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :=
  TensorProduct.map (_root_.MvPolynomial.aeval (0 : κ → _root_.MvPolynomial κ R)).toLinearMap
    (_root_.ExteriorAlgebra.map (0 : M →ₗ[R] M)).toLinearMap

/-- Definitional unfolding of `PaperLib.ExteriorAlgebra.koszulAugProj`. -/
theorem koszulAugProj_def : koszulAugProj (R := R) (κ := κ) (M := M) =
    TensorProduct.map (_root_.MvPolynomial.aeval (0 : κ → _root_.MvPolynomial κ R)).toLinearMap
      (_root_.ExteriorAlgebra.map (0 : M →ₗ[R] M)).toLinearMap := rfl

/-- Action of `koszulAugProj` on a pure tensor `f ⊗ₜ[R] ω`. -/
@[simp, grind =]
theorem koszulAugProj_tmul
    (f : _root_.MvPolynomial κ R) (ω : _root_.ExteriorAlgebra R M) :
    koszulAugProj (f ⊗ₜ[R] ω) = _root_.MvPolynomial.aeval (0 : κ → _root_.MvPolynomial κ R) f ⊗ₜ[R]
      _root_.ExteriorAlgebra.map (0 : M →ₗ[R] M) ω := rfl

/-- `koszulAugProj` vanishes on `Module.Basis.koszulTotalDegreeSubmodule b n` whenever `0 < n`. -/
theorem koszulAugProj_eq_zero_of_mem_koszulTotalDegreeSubmodule_pos
    (b : _root_.Module.Basis κ R M) {n : ℕ} (hn : 0 < n)
    {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ Module.Basis.koszulTotalDegreeSubmodule b n) : koszulAugProj z = 0 := by
  refine (iSup_le fun ⟨⟨p, q⟩, hpq⟩ ↦ Submodule.map₂_le.mpr fun f hf ω hω ↦ ?_ :
    Module.Basis.koszulTotalDegreeSubmodule b n ≤ LinearMap.ker koszulAugProj) hz
  dsimp only at hpq hf hω; rw [LinearMap.mem_ker, TensorProduct.mk_apply, koszulAugProj_tmul]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [← _root_.ExteriorAlgebra.ιMulti_span_fixedDegree] at hω
    have hω0 : _root_.ExteriorAlgebra.map (0 : M →ₗ[R] M) ω = 0 := by
      induction hω using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨v, rfl⟩ := hu; rw [_root_.ExteriorAlgebra.ιMulti_succ_apply, map_mul,
          _root_.ExteriorAlgebra.map_apply_ι, LinearMap.zero_apply, map_zero, zero_mul]
      | zero => simp
      | add _ _ _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
      | smul r _ _ ih => rw [map_smul, ih, smul_zero]
    rw [hω0, TensorProduct.tmul_zero]
  · have haeval : ∀ g : _root_.MvPolynomial κ R,
        _root_.MvPolynomial.aeval (0 : κ → _root_.MvPolynomial κ R) g =
          _root_.MvPolynomial.C (_root_.MvPolynomial.constantCoeff g) := fun g ↦ by
      induction g using _root_.MvPolynomial.induction_on with
      | C _ => simp
      | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | mul_X _ _ _ => simp
    rw [haeval f,
      ((_root_.MvPolynomial.mem_homogeneousSubmodule p f).mp hf).constantCoeff_eq_zero hp.ne',
      map_zero, TensorProduct.zero_tmul]

end KoszulAugProj
end ExteriorAlgebra

namespace Module.Basis

section KoszulHomotopy

variable {R κ M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Single-coordinate exterior projection `P_k = ⋀(id - b_k^*(·) b_k)` on `ExteriorAlgebra R M`. -/
@[expose]
noncomputable def exteriorCoordProj (b : _root_.Module.Basis κ R M) (k : κ) :
    _root_.ExteriorAlgebra R M →ₐ[R] _root_.ExteriorAlgebra R M :=
  _root_.ExteriorAlgebra.map (LinearMap.id - LinearMap.smulRight (b.coord k) (b k))

/-- Definitional unfolding of `PaperLib.Module.Basis.exteriorCoordProj`. -/
theorem exteriorCoordProj_def (b : _root_.Module.Basis κ R M) (k : κ) :
    exteriorCoordProj b k =
      _root_.ExteriorAlgebra.map (LinearMap.id - LinearMap.smulRight (b.coord k) (b k)) := rfl

/-- `exteriorCoordProj b k` annihilates the generator `ι R (b k)`. -/
@[simp, grind =]
theorem exteriorCoordProj_iota_self (b : _root_.Module.Basis κ R M) (k : κ) :
    exteriorCoordProj b k (_root_.ExteriorAlgebra.ι R (b k)) = 0 := by simp [exteriorCoordProj_def]

/-- `exteriorCoordProj b k` fixes every generator `ι R (b j)` with `j ≠ k`. -/
@[simp, grind =]
theorem exteriorCoordProj_iota_of_ne (b : _root_.Module.Basis κ R M) {k j : κ}
    (hjk : j ≠ k) : exteriorCoordProj b k (_root_.ExteriorAlgebra.ι R (b j)) =
      _root_.ExteriorAlgebra.ι R (b j) := by
  simp [exteriorCoordProj_def, b.coord_apply, Finsupp.single_eq_of_ne hjk.symm]

/-- **Creation-contraction decomposition**: `P_k = id - ε(b k) ∘ ι(b.coord k)`. -/
theorem exteriorCoordProj_toLinearMap (b : _root_.Module.Basis κ R M) (k : κ) :
    (exteriorCoordProj b k).toLinearMap =
      LinearMap.id - LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R (b k)) ∘ₗ
        contractLeft (Q := (0 : QuadraticForm R M)) (b.coord k) := by
  refine LinearMap.ext fun ω ↦ ?_
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap _ => simp [exteriorCoordProj_def, contractLeft_algebraMap]
  | add _ _ ihx ihy => rw [map_add, ihx, ihy, map_add]
  | ι_mul x v ih =>
    change exteriorCoordProj b k (_root_.ExteriorAlgebra.ι R v * x) =
      _root_.ExteriorAlgebra.ι R v * x - _root_.ExteriorAlgebra.ι R (b k) *
        contractLeft (Q := (0 : QuadraticForm R M)) (b.coord k) (_root_.ExteriorAlgebra.ι R v * x)
    have ih' : exteriorCoordProj b k x = x - _root_.ExteriorAlgebra.ι R (b k) *
        contractLeft (Q := (0 : QuadraticForm R M)) (b.coord k) x := ih
    rw [map_mul, show exteriorCoordProj b k (_root_.ExteriorAlgebra.ι R v) =
        _root_.ExteriorAlgebra.ι R v - b.coord k v • _root_.ExteriorAlgebra.ι R (b k) by
      simp [exteriorCoordProj_def], ih', contractLeft_ι_mul]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    rw [_root_.ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero, sub_zero,
      eq_neg_of_add_eq_zero_left (_root_.ExteriorAlgebra.ι_add_mul_swap (b k) v), neg_mul,
      sub_neg_eq_add]; abel

private theorem contractLeft_exteriorCoordProj_self (b : _root_.Module.Basis κ R M) (k : κ)
    (ω : _root_.ExteriorAlgebra R M) :
    contractLeft (Q := (0 : QuadraticForm R M)) (b.coord k) (exteriorCoordProj b k ω) = 0 := by
  rw [exteriorCoordProj_def, _root_.ExteriorAlgebra.contractLeft_map,
    show b.coord k ∘ₗ (LinearMap.id - LinearMap.smulRight (b.coord k) (b k)) = 0 by ext; simp,
    map_zero, LinearMap.zero_apply, map_zero]

private theorem contractLeft_exteriorCoordProj_of_ne (b : _root_.Module.Basis κ R M) {k j : κ}
    (hjk : j ≠ k) (ω : _root_.ExteriorAlgebra R M) :
    contractLeft (Q := (0 : QuadraticForm R M)) (b.coord j) (exteriorCoordProj b k ω) =
      exteriorCoordProj b k (contractLeft (Q := (0 : QuadraticForm R M)) (b.coord j) ω) := by
  rw [exteriorCoordProj_def, _root_.ExteriorAlgebra.contractLeft_map,
    show b.coord j ∘ₗ (LinearMap.id - LinearMap.smulRight (b.coord k) (b k)) = b.coord j by
      ext; simp [b.coord_apply, Finsupp.single_eq_of_ne hjk]]

private theorem exteriorCoordProj_mem_exteriorPower (b : _root_.Module.Basis κ R M) (k : κ)
    {q : ℕ} {ω : _root_.ExteriorAlgebra R M} (hω : ω ∈ ⋀[R]^q M) :
    exteriorCoordProj b k ω ∈ ⋀[R]^q M := by
  rw [exteriorCoordProj_def, ← exteriorPower.coe_map _ ⟨ω, hω⟩]
  exact Submodule.coe_mem _

/-- Single-coordinate tensor projection `Π_k = Q_k ⊗ P_k`. -/
@[expose]
noncomputable def koszulCoordProj (b : _root_.Module.Basis κ R M) (k : κ) :
    _root_.Module.End R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :=
  TensorProduct.map (MvPolynomial.killVar k).toLinearMap (exteriorCoordProj b k).toLinearMap

/-- Definitional unfolding of `PaperLib.Module.Basis.koszulCoordProj`. -/
theorem koszulCoordProj_def (b : _root_.Module.Basis κ R M) (k : κ) :
    koszulCoordProj b k = TensorProduct.map (MvPolynomial.killVar k).toLinearMap
      (exteriorCoordProj b k).toLinearMap := rfl

/-- Action of `koszulCoordProj b k` on a pure tensor `f ⊗ₜ[R] ω`. -/
@[simp, grind =]
theorem koszulCoordProj_tmul (b : _root_.Module.Basis κ R M) (k : κ)
    (f : _root_.MvPolynomial κ R) (ω : _root_.ExteriorAlgebra R M) :
    koszulCoordProj b k (f ⊗ₜ[R] ω) = MvPolynomial.killVar k f ⊗ₜ[R] exteriorCoordProj b k ω :=
  rfl

/-- Single-coordinate Koszul step homotopy `H_k = D_k ⊗ (ε_k ∘ P_k)`. -/
@[expose]
noncomputable def koszulStepHomotopy (b : _root_.Module.Basis κ R M) (k : κ) :
    _root_.Module.End R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :=
  TensorProduct.map (MvPolynomial.divVar k)
    (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R (b k)) ∘ₗ (exteriorCoordProj b k).toLinearMap)

/-- Definitional unfolding of `PaperLib.Module.Basis.koszulStepHomotopy`. -/
theorem koszulStepHomotopy_def (b : _root_.Module.Basis κ R M) (k : κ) :
    koszulStepHomotopy b k = TensorProduct.map (MvPolynomial.divVar k)
      (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R (b k)) ∘ₗ
        (exteriorCoordProj b k).toLinearMap) := rfl

/-- Action of `koszulStepHomotopy b k` on a pure tensor `f ⊗ₜ[R] ω`. -/
@[simp, grind =]
theorem koszulStepHomotopy_tmul (b : _root_.Module.Basis κ R M) (k : κ)
    (f : _root_.MvPolynomial κ R) (ω : _root_.ExteriorAlgebra R M) :
    koszulStepHomotopy b k (f ⊗ₜ[R] ω) =
      MvPolynomial.divVar k f ⊗ₜ[R] (_root_.ExteriorAlgebra.ι R (b k) * exteriorCoordProj b k ω) :=
  rfl

/-- List-iterated coordinate projection `Π_L` on `MvPolynomial κ R ⊗[R] ExteriorAlgebra R M`. -/
@[expose]
noncomputable def koszulListProj (b : _root_.Module.Basis κ R M) :
    List κ → _root_.Module.End R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M)
  | [] => LinearMap.id
  | k :: L => koszulListProj b L ∘ₗ koszulCoordProj b k

/-- On the empty list, `koszulListProj b []` is the identity map. -/
@[simp, grind =]
theorem koszulListProj_nil (b : _root_.Module.Basis κ R M) :
    koszulListProj b [] = LinearMap.id := rfl

/-- Cons-step recursion `koszulListProj b (k :: L) = koszulListProj b L ∘ₗ koszulCoordProj b k`. -/
@[simp, grind =]
theorem koszulListProj_cons (b : _root_.Module.Basis κ R M) (k : κ) (L : List κ) :
    koszulListProj b (k :: L) = koszulListProj b L ∘ₗ koszulCoordProj b k := rfl

/-- List-iterated telescoping Koszul homotopy `H_L`. -/
@[expose]
noncomputable def koszulListHomotopy (b : _root_.Module.Basis κ R M) :
    List κ → _root_.Module.End R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M)
  | [] => 0
  | k :: L => koszulStepHomotopy b k + koszulListHomotopy b L ∘ₗ koszulCoordProj b k

/-- On the empty list, `koszulListHomotopy b []` is the zero map. -/
@[simp, grind =]
theorem koszulListHomotopy_nil (b : _root_.Module.Basis κ R M) :
    koszulListHomotopy b [] = 0 := rfl

/-- Cons-step recursion for `koszulListHomotopy b (k :: L)`. -/
@[simp, grind =]
theorem koszulListHomotopy_cons (b : _root_.Module.Basis κ R M) (k : κ) (L : List κ) :
    koszulListHomotopy b (k :: L) =
      koszulStepHomotopy b k + koszulListHomotopy b L ∘ₗ koszulCoordProj b k := rfl

/-- **Characteristic-free Koszul contracting homotopy** `h_b = H_{Finset.univ.toList}`. -/
@[expose]
noncomputable def koszulHomotopy [Fintype κ] (b : _root_.Module.Basis κ R M) :
    _root_.Module.End R (_root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M) :=
  koszulListHomotopy b Finset.univ.toList

/-- Definitional unfolding of `PaperLib.Module.Basis.koszulHomotopy`. -/
theorem koszulHomotopy_def [Fintype κ] (b : _root_.Module.Basis κ R M) :
    koszulHomotopy b = koszulListHomotopy b Finset.univ.toList := rfl

/-- `koszulCoordProj b k` commutes with `koszulBoundary b`. -/
theorem koszulCoordProj_comp_koszulBoundary [Fintype κ] (b : _root_.Module.Basis κ R M) (k : κ) :
    koszulCoordProj b k ∘ₗ koszulBoundary b = koszulBoundary b ∘ₗ koszulCoordProj b k := by
  classical
  refine TensorProduct.ext' fun f ω ↦ ?_
  simp only [LinearMap.comp_apply, koszulBoundary_tmul, koszulCoordProj_tmul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne j k with rfl | hjk
  · rw [map_mul, MvPolynomial.killVar_X_self, zero_mul, TensorProduct.zero_tmul,
      contractLeft_exteriorCoordProj_self, TensorProduct.tmul_zero]
  · rw [map_mul, MvPolynomial.killVar_X_of_ne hjk, contractLeft_exteriorCoordProj_of_ne b hjk]

/-- **Single-coordinate homotopy identity**: `∂_b ∘ H_k + H_k ∘ ∂_b = id - Π_k`. -/
theorem koszulBoundary_comp_koszulStepHomotopy_add [Fintype κ] (b : _root_.Module.Basis κ R M)
    (k : κ) :
    koszulBoundary b ∘ₗ koszulStepHomotopy b k + koszulStepHomotopy b k ∘ₗ koszulBoundary b =
      LinearMap.id - koszulCoordProj b k := by
  classical
  refine TensorProduct.ext' fun f ω ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, koszulStepHomotopy_tmul,
    koszulBoundary_tmul, map_sum, LinearMap.sub_apply, LinearMap.id_apply, koszulCoordProj_tmul]
  rw [← Finset.sum_add_distrib]
  have hL : ∀ i u, exteriorCoordProj b i u = u - _root_.ExteriorAlgebra.ι R (b i) *
      contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) u :=
    fun i u ↦ DFunLike.congr_fun (exteriorCoordProj_toLinearMap b i) u
  have hterm : ∀ j : κ,
      (_root_.MvPolynomial.X j * MvPolynomial.divVar k f) ⊗ₜ[R] contractLeft (b.coord j)
          (_root_.ExteriorAlgebra.ι R (b k) * exteriorCoordProj b k ω) +
        MvPolynomial.divVar k (_root_.MvPolynomial.X j * f) ⊗ₜ[R]
          (_root_.ExteriorAlgebra.ι R (b k) *
            exteriorCoordProj b k (contractLeft (b.coord j) ω)) =
        if j = k then f ⊗ₜ[R] ω - MvPolynomial.killVar k f ⊗ₜ[R] exteriorCoordProj b k ω
        else 0 := fun j ↦ by
    rcases eq_or_ne j k with rfl | hjk
    · simp only [↓reduceIte, contractLeft_ι_mul, b.coord_apply, b.repr_self, Finsupp.single_eq_same,
        one_smul, contractLeft_exteriorCoordProj_self, mul_zero, sub_zero,
        MvPolynomial.divVar_X_mul, show exteriorCoordProj b j (contractLeft (b.coord j) ω) =
          contractLeft (b.coord j) ω by rw [hL, contractLeft_contractLeft, mul_zero, sub_zero]]
      rw [eq_sub_of_add_eq (MvPolynomial.X_mul_divVar_add_killVar j f),
        show _root_.ExteriorAlgebra.ι R (b j) * contractLeft (b.coord j) ω =
          ω - exteriorCoordProj b j ω by rw [hL]; abel,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
    · simp only [hjk, ↓reduceIte, contractLeft_ι_mul, b.coord_apply, b.repr_self,
        Finsupp.single_eq_of_ne hjk, zero_smul, zero_sub, TensorProduct.tmul_neg,
        MvPolynomial.divVar_X_mul_of_ne hjk, contractLeft_exteriorCoordProj_of_ne b hjk]
      exact neg_add_cancel _
  simp_rw [hterm]; simp

/-- **List telescoping homotopy identity**: `∂_b ∘ H_L + H_L ∘ ∂_b = id - Π_L`. -/
theorem koszulBoundary_comp_koszulListHomotopy_add [Fintype κ] (b : _root_.Module.Basis κ R M)
    (L : List κ) :
    koszulBoundary b ∘ₗ koszulListHomotopy b L + koszulListHomotopy b L ∘ₗ koszulBoundary b =
      LinearMap.id - koszulListProj b L := by
  induction L with
  | nil => exact LinearMap.ext fun _ ↦ by simp
  | cons k L ih =>
    refine LinearMap.ext fun z ↦ ?_
    have hc := DFunLike.congr_fun (koszulCoordProj_comp_koszulBoundary b k) z
    have h1 := DFunLike.congr_fun (koszulBoundary_comp_koszulStepHomotopy_add b k) z
    have h2 := DFunLike.congr_fun ih (koszulCoordProj b k z)
    simp only [koszulListHomotopy_cons, koszulListProj_cons, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at hc h1 h2 ⊢
    rw [← hc] at h2
    calc
      koszulBoundary b (koszulStepHomotopy b k z +
            koszulListHomotopy b L (koszulCoordProj b k z)) +
          (koszulStepHomotopy b k (koszulBoundary b z) +
            koszulListHomotopy b L (koszulCoordProj b k (koszulBoundary b z)))
        = (koszulBoundary b (koszulStepHomotopy b k z) +
            koszulStepHomotopy b k (koszulBoundary b z)) +
          (koszulBoundary b (koszulListHomotopy b L (koszulCoordProj b k z)) +
            koszulListHomotopy b L (koszulCoordProj b k (koszulBoundary b z))) := by
          rw [map_add]; abel
      _ = z - koszulListProj b L (koszulCoordProj b k z) := by rw [h1, h2]; abel

private noncomputable def polyListKill :
    List κ → (_root_.MvPolynomial κ R →ₐ[R] _root_.MvPolynomial κ R)
  | [] => AlgHom.id R (_root_.MvPolynomial κ R)
  | k :: L => (polyListKill L).comp (MvPolynomial.killVar k)

private noncomputable def extListProj (b : _root_.Module.Basis κ R M) :
    List κ → (_root_.ExteriorAlgebra R M →ₐ[R] _root_.ExteriorAlgebra R M)
  | [] => AlgHom.id R (_root_.ExteriorAlgebra R M)
  | k :: L => (extListProj b L).comp (exteriorCoordProj b k)

/-- Over `Finset.univ.toList`, `koszulListProj` collapses to `ExteriorAlgebra.koszulAugProj`. -/
theorem koszulListProj_univ_eq_koszulAugProj [Fintype κ] (b : _root_.Module.Basis κ R M) :
    koszulListProj b Finset.univ.toList = ExteriorAlgebra.koszulAugProj := by
  have hmap : ∀ L : List κ, koszulListProj b L =
      TensorProduct.map (polyListKill (R := R) L).toLinearMap (extListProj b L).toLinearMap := by
    intro L; induction L with
    | nil => ext; rfl
    | cons k L ih =>
      rw [koszulListProj_cons, ih, koszulCoordProj_def, ← TensorProduct.map_comp]; rfl
  have hp : ∀ {L : List κ} {j : κ}, j ∈ L →
      polyListKill (R := R) L (_root_.MvPolynomial.X j) = 0 := by
    intro L; induction L with
    | nil => intro _ h; cases h
    | cons k L ih =>
      intro j hj; simp only [polyListKill, AlgHom.comp_apply]; rcases eq_or_ne j k with rfl | hjk
      · rw [MvPolynomial.killVar_X_self, map_zero]
      · rw [MvPolynomial.killVar_X_of_ne hjk]; exact ih (List.mem_of_ne_of_mem hjk hj)
  have he : ∀ {L : List κ} {j : κ}, j ∈ L →
      extListProj b L (_root_.ExteriorAlgebra.ι R (b j)) = 0 := by
    intro L; induction L with
    | nil => intro _ h; cases h
    | cons k L ih =>
      intro j hj; simp only [extListProj, AlgHom.comp_apply]; rcases eq_or_ne j k with rfl | hjk
      · rw [exteriorCoordProj_iota_self, map_zero]
      · rw [exteriorCoordProj_iota_of_ne b hjk]; exact ih (List.mem_of_ne_of_mem hjk hj)
  rw [hmap, ExteriorAlgebra.koszulAugProj_def,
    show polyListKill (R := R) Finset.univ.toList =
        _root_.MvPolynomial.aeval (0 : κ → _root_.MvPolynomial κ R)
      from _root_.MvPolynomial.algHom_ext fun j ↦ by
        rw [hp (Finset.mem_toList.mpr (Finset.mem_univ j))]; simp,
    show extListProj b Finset.univ.toList = _root_.ExteriorAlgebra.map (0 : M →ₗ[R] M)
      from _root_.ExteriorAlgebra.hom_ext <| b.ext fun j ↦ by
        simp [he (Finset.mem_toList.mpr (Finset.mem_univ j))]]

/-- **Global strong deformation retraction**: `∂_b ∘ h_b + h_b ∘ ∂_b = id - koszulAugProj`. -/
theorem koszulBoundary_comp_koszulHomotopy_add [Fintype κ] (b : _root_.Module.Basis κ R M) :
    koszulBoundary b ∘ₗ koszulHomotopy b + koszulHomotopy b ∘ₗ koszulBoundary b =
      LinearMap.id - ExteriorAlgebra.koszulAugProj := by
  rw [koszulHomotopy_def, koszulBoundary_comp_koszulListHomotopy_add,
    koszulListProj_univ_eq_koszulAugProj]

/-- `koszulHomotopy` preserves `koszulTotalDegreeSubmodule b n` for every `n : ℕ`. -/
theorem koszulHomotopy_mem_koszulTotalDegreeSubmodule [Fintype κ] (b : _root_.Module.Basis κ R M)
    {n : ℕ} {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulTotalDegreeSubmodule b n) :
    koszulHomotopy b z ∈ koszulTotalDegreeSubmodule b n := by
  have hproj : ∀ (k : κ) {w}, w ∈ koszulTotalDegreeSubmodule b n →
      koszulCoordProj b k w ∈ koszulTotalDegreeSubmodule b n :=
    fun k _ hw ↦ (iSup_le fun ⟨⟨p, q⟩, hpq⟩ ↦ Submodule.map₂_le.mpr fun _ hf _ hω ↦
      koszulBidegreeSubmodule_le_totalDegree b hpq (tmul_mem_koszulBidegreeSubmodule b
        (MvPolynomial.killVar_mem_homogeneousSubmodule k hf)
        (exteriorCoordProj_mem_exteriorPower b k hω)) :
      koszulTotalDegreeSubmodule b n ≤ (koszulTotalDegreeSubmodule b n).comap _) hw
  have hstep : ∀ (k : κ) {w}, w ∈ koszulTotalDegreeSubmodule b n →
      koszulStepHomotopy b k w ∈ koszulTotalDegreeSubmodule b n := fun k _ hw ↦ by
    refine (iSup_le fun ⟨⟨p, q⟩, hpq⟩ ↦ Submodule.map₂_le.mpr fun _ hf _ hω ↦ ?_ :
      koszulTotalDegreeSubmodule b n ≤ (koszulTotalDegreeSubmodule b n).comap _) hw
    dsimp only at hpq hf hω
    rw [Submodule.mem_comap, TensorProduct.mk_apply, koszulStepHomotopy_tmul]
    rcases p with _ | p
    · rw [MvPolynomial.divVar_eq_zero_of_mem_homogeneousSubmodule_zero k hf,
        TensorProduct.zero_tmul]; exact zero_mem _
    · exact koszulBidegreeSubmodule_le_totalDegree b (p := p) (q := q + 1) (by omega)
        (tmul_mem_koszulBidegreeSubmodule b (MvPolynomial.divVar_mem_homogeneousSubmodule k hf)
          (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower (b k)
            (exteriorCoordProj_mem_exteriorPower b k hω)))
  rw [koszulHomotopy_def]
  suffices ∀ (L : List κ) {w}, w ∈ koszulTotalDegreeSubmodule b n →
      koszulListHomotopy b L w ∈ koszulTotalDegreeSubmodule b n from this _ hz
  intro L; induction L with
  | nil => simp
  | cons k L ih => intro _ hw; exact add_mem (hstep k hw) (ih (hproj k hw))

/-- **Positive-degree contracting homotopy identity**: `∂_b (h_b z) + h_b (∂_b z) = z` for `0 < n`.
-/
theorem koszulBoundary_koszulHomotopy_add_of_mem_totalDegree_pos [Fintype κ]
    (b : _root_.Module.Basis κ R M) {n : ℕ} (hn : 0 < n)
    {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulTotalDegreeSubmodule b n) :
    koszulBoundary b (koszulHomotopy b z) + koszulHomotopy b (koszulBoundary b z) = z := by
  have h := DFunLike.congr_fun (koszulBoundary_comp_koszulHomotopy_add b) z
  simpa [ExteriorAlgebra.koszulAugProj_eq_zero_of_mem_koszulTotalDegreeSubmodule_pos b hn hz]
    using h

/-- **Characteristic-free positive-degree Koszul acyclicity**: every positive-degree cycle is the
boundary of `koszulHomotopy b z ∈ koszulTotalDegreeSubmodule b n`. -/
theorem koszulBoundary_koszulHomotopy_of_cycle [Fintype κ] (b : _root_.Module.Basis κ R M)
    {n : ℕ} (hn : 0 < n) {z : _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R M}
    (hz : z ∈ koszulTotalDegreeSubmodule b n) (hcyc : koszulBoundary b z = 0) :
    koszulHomotopy b z ∈ koszulTotalDegreeSubmodule b n ∧
      koszulBoundary b (koszulHomotopy b z) = z := by
  refine ⟨koszulHomotopy_mem_koszulTotalDegreeSubmodule b hz, ?_⟩
  have h := koszulBoundary_koszulHomotopy_add_of_mem_totalDegree_pos b hn hz
  rwa [hcyc, map_zero, add_zero] at h

end KoszulHomotopy
end Module.Basis

namespace ExteriorAlgebra

section KoszulWitnesses

variable {R : Type*} [CommRing R]

/-- Explicit degree-`2` Koszul cycle `X_0 ⊗ ι(e_1) - X_1 ⊗ ι(e_0)` on `Fin 2 → R`. -/
@[expose]
noncomputable def koszulFinTwoCycle :
    _root_.MvPolynomial (Fin 2) R ⊗[R] _root_.ExteriorAlgebra R (Fin 2 → R) :=
  _root_.MvPolynomial.X 0 ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.single 1 1) -
    _root_.MvPolynomial.X 1 ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.single 0 1)

/-- Definitional unfolding of `PaperLib.ExteriorAlgebra.koszulFinTwoCycle`. -/
theorem koszulFinTwoCycle_def :
    koszulFinTwoCycle (R := R) =
      _root_.MvPolynomial.X 0 ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.single 1 1) -
        _root_.MvPolynomial.X 1 ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.single 0 1) := rfl

/-- Over any nontrivial commutative ring `R`, `koszulFinTwoCycle` is nonzero. -/
theorem koszulFinTwoCycle_ne_zero [Nontrivial R] : koszulFinTwoCycle (R := R) ≠ 0 := by
  intro h
  let φ : _root_.MvPolynomial (Fin 2) R ⊗[R] _root_.ExteriorAlgebra R (Fin 2 → R) →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map
      (_root_.MvPolynomial.lcoeff R (Finsupp.single (0 : Fin 2) 1))
      (_root_.ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
        contractLeft (Q := (0 : QuadraticForm R (Fin 2 → R))) (LinearMap.proj (1 : Fin 2)))
  have hφ := congrArg φ h
  rw [show φ (koszulFinTwoCycle (R := R)) = 1 by simp [φ, koszulFinTwoCycle_def,
    _root_.MvPolynomial.coeff_X], map_zero] at hφ
  exact one_ne_zero hφ

/-- `koszulFinTwoCycle` has total degree `2` (lying in bidegree `(1, 1)`). -/
theorem koszulFinTwoCycle_mem_totalDegree :
    koszulFinTwoCycle (R := R) ∈
      Module.Basis.koszulTotalDegreeSubmodule (Pi.basisFun R (Fin 2)) 2 :=
  Module.Basis.koszulBidegreeSubmodule_le_totalDegree (Pi.basisFun R (Fin 2))
      (p := 1) (q := 1) rfl <|
    sub_mem (Module.Basis.tmul_mem_koszulBidegreeSubmodule (Pi.basisFun R (Fin 2))
        (_root_.MvPolynomial.isHomogeneous_X R 0)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
      (Module.Basis.tmul_mem_koszulBidegreeSubmodule (Pi.basisFun R (Fin 2))
        (_root_.MvPolynomial.isHomogeneous_X R 1)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))

/-- `koszulFinTwoCycle` is annihilated by `Module.Basis.koszulBoundary (Pi.basisFun R (Fin 2))`. -/
@[simp, grind =]
theorem koszulBoundary_koszulFinTwoCycle :
    Module.Basis.koszulBoundary (Pi.basisFun R (Fin 2)) (koszulFinTwoCycle (R := R)) = 0 := by
  rw [koszulFinTwoCycle_def, map_sub, Module.Basis.koszulBoundary_tmul,
    Module.Basis.koszulBoundary_tmul, Fin.sum_univ_two, Fin.sum_univ_two]
  have hc : ∀ i j : Fin 2, (Pi.basisFun R (Fin 2)).coord i
      (Pi.single (M := fun _ : Fin 2 ↦ R) j 1) = Pi.single (M := fun _ : Fin 2 ↦ R) j 1 i :=
    fun i j ↦ by simp [_root_.Module.Basis.coord_apply]
  simp only [contractLeft_ι, hc, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.single_eq_same, map_zero, map_one,
    TensorProduct.tmul_zero, zero_add, add_zero]
  rw [mul_comm (_root_.MvPolynomial.X (1 : Fin 2)) (_root_.MvPolynomial.X 0), sub_self]

/-- Explicit boundary reconstruction of `koszulFinTwoCycle` via `koszulHomotopy`. -/
@[simp, grind =]
theorem koszulBoundary_koszulHomotopy_koszulFinTwoCycle :
    Module.Basis.koszulBoundary (Pi.basisFun R (Fin 2))
        (Module.Basis.koszulHomotopy (Pi.basisFun R (Fin 2)) (koszulFinTwoCycle (R := R))) =
      koszulFinTwoCycle (R := R) :=
  (Module.Basis.koszulBoundary_koszulHomotopy_of_cycle (Pi.basisFun R (Fin 2)) (by omega)
    koszulFinTwoCycle_mem_totalDegree koszulBoundary_koszulFinTwoCycle).2

/-- Concrete instantiation over `ℤ`: `koszulFinTwoCycle` is a nonzero total-degree-`2` Koszul cycle
reconstructed by `koszulHomotopy`. -/
theorem koszulFinTwoCycle_int_spec :
    koszulFinTwoCycle (R := ℤ) ≠ 0 ∧
      koszulFinTwoCycle (R := ℤ) ∈
        Module.Basis.koszulTotalDegreeSubmodule (Pi.basisFun ℤ (Fin 2)) 2 ∧
      Module.Basis.koszulBoundary (Pi.basisFun ℤ (Fin 2)) (koszulFinTwoCycle (R := ℤ)) = 0 ∧
      Module.Basis.koszulBoundary (Pi.basisFun ℤ (Fin 2))
        (Module.Basis.koszulHomotopy (Pi.basisFun ℤ (Fin 2)) (koszulFinTwoCycle (R := ℤ))) =
          koszulFinTwoCycle (R := ℤ) :=
  ⟨koszulFinTwoCycle_ne_zero, koszulFinTwoCycle_mem_totalDegree,
    koszulBoundary_koszulFinTwoCycle, koszulBoundary_koszulHomotopy_koszulFinTwoCycle⟩

/-- Concrete instantiation over `ZMod 2`: `koszulFinTwoCycle` is a nonzero total-degree-`2` Koszul
cycle reconstructed by `koszulHomotopy` in characteristic `2`. -/
theorem koszulFinTwoCycle_zmodTwo_spec :
    koszulFinTwoCycle (R := ZMod 2) ≠ 0 ∧
      koszulFinTwoCycle (R := ZMod 2) ∈
        Module.Basis.koszulTotalDegreeSubmodule (Pi.basisFun (ZMod 2) (Fin 2)) 2 ∧
      Module.Basis.koszulBoundary (Pi.basisFun (ZMod 2) (Fin 2))
        (koszulFinTwoCycle (R := ZMod 2)) = 0 ∧
      Module.Basis.koszulBoundary (Pi.basisFun (ZMod 2) (Fin 2))
        (Module.Basis.koszulHomotopy (Pi.basisFun (ZMod 2) (Fin 2))
          (koszulFinTwoCycle (R := ZMod 2))) =
          koszulFinTwoCycle (R := ZMod 2) :=
  ⟨koszulFinTwoCycle_ne_zero, koszulFinTwoCycle_mem_totalDegree,
    koszulBoundary_koszulFinTwoCycle, koszulBoundary_koszulHomotopy_koszulFinTwoCycle⟩

end KoszulWitnesses
end ExteriorAlgebra

/-! ### 4. BGG Differentials, Tensor-Hom Adjunction, and Koszul Comparison -/

namespace SymmetricAlgebra

section Adjunction

variable {R V P N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
  [Module (_root_.SymmetricAlgebra R V) N] [IsScalarTower R (_root_.SymmetricAlgebra R V) N]

/-- **BGG tensor-Hom adjunction** `(SymmetricAlgebra R V ⊗[R] P →ₗ[SymmetricAlgebra R V] N) ≃ₗ[R]
(P →ₗ[R] N)` evaluating an `S_R(V)`-linear map `Ψ` at `1 ⊗ₜ p`. -/
@[expose]
def tensorHomEquiv :
    (_root_.SymmetricAlgebra R V ⊗[R] P →ₗ[_root_.SymmetricAlgebra R V] N) ≃ₗ[R] (P →ₗ[R] N) :=
  (LinearMap.liftBaseChangeEquiv (_root_.SymmetricAlgebra R V)).symm.restrictScalars R

/-- Forward evaluation `tensorHomEquiv Ψ p = Ψ (1 ⊗ₜ[R] p)`. -/
@[simp, grind =]
theorem tensorHomEquiv_apply
    (Ψ : _root_.SymmetricAlgebra R V ⊗[R] P →ₗ[_root_.SymmetricAlgebra R V] N) (p : P) :
    tensorHomEquiv Ψ p = Ψ (1 ⊗ₜ[R] p) := rfl

/-- Inverse evaluation `tensorHomEquiv.symm Φ (s ⊗ₜ[R] p) = s • Φ p`. -/
@[simp, grind =]
theorem tensorHomEquiv_symm_tmul
    (Φ : P →ₗ[R] N) (s : _root_.SymmetricAlgebra R V) (p : P) :
    (tensorHomEquiv (V := V)).symm Φ (s ⊗ₜ[R] p) = s • Φ p := rfl

end Adjunction
end SymmetricAlgebra

namespace Module.Basis

section BGG

variable {R κ V P N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]

/-- **Left BGG differential** `d^BGG_L(b, ρ)` on `SymmetricAlgebra R V ⊗[R] P`. -/
@[expose]
noncomputable def bggLeftDifferential [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P) :
    _root_.Module.End (_root_.SymmetricAlgebra R V) (_root_.SymmetricAlgebra R V ⊗[R] P) :=
  ∑ i : κ, TensorProduct.AlgebraTensorModule.map
    (LinearMap.mulLeft (_root_.SymmetricAlgebra R V) (_root_.SymmetricAlgebra.ι R V (b i)))
    (ρ (_root_.ExteriorAlgebra.ι R (b.coord i)))

/-- Definitional unfolding of `PaperLib.Module.Basis.bggLeftDifferential`. -/
theorem bggLeftDifferential_def [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P) :
    bggLeftDifferential b ρ = ∑ i : κ, TensorProduct.AlgebraTensorModule.map
      (LinearMap.mulLeft (_root_.SymmetricAlgebra R V) (_root_.SymmetricAlgebra.ι R V (b i)))
      (ρ (_root_.ExteriorAlgebra.ι R (b.coord i))) := rfl

/-- Action of `bggLeftDifferential b ρ` on a pure tensor `s ⊗ₜ[R] p`. -/
@[simp, grind =]
theorem bggLeftDifferential_tmul [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (s : _root_.SymmetricAlgebra R V) (p : P) :
    bggLeftDifferential b ρ (s ⊗ₜ[R] p) =
      ∑ i : κ, (_root_.SymmetricAlgebra.ι R V (b i) * s) ⊗ₜ[R]
        ρ (_root_.ExteriorAlgebra.ι R (b.coord i)) p := by
  simp [bggLeftDifferential_def]

/-- **Right Hom-space BGG differential** `d^BGG_R(b, ρ, σ)` in `Module.End R (P →ₗ[R] N)`. -/
@[expose]
noncomputable def bggRightDifferential [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (σ : _root_.SymmetricAlgebra R V →ₐ[R] _root_.Module.End R N) :
    _root_.Module.End R (P →ₗ[R] N) :=
  ∑ i : κ, LinearMap.llcomp R P N N (σ (_root_.SymmetricAlgebra.ι R V (b i))) ∘ₗ
    (LinearMap.llcomp R P P N).flip (ρ (_root_.ExteriorAlgebra.ι R (b.coord i)))

/-- Definitional unfolding of `PaperLib.Module.Basis.bggRightDifferential`. -/
theorem bggRightDifferential_def [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (σ : _root_.SymmetricAlgebra R V →ₐ[R] _root_.Module.End R N) :
    bggRightDifferential b ρ σ =
      ∑ i : κ, LinearMap.llcomp R P N N (σ (_root_.SymmetricAlgebra.ι R V (b i))) ∘ₗ
        (LinearMap.llcomp R P P N).flip (ρ (_root_.ExteriorAlgebra.ι R (b.coord i))) := rfl

/-- Pointwise action of `bggRightDifferential b ρ σ` on a linear map `Φ : P →ₗ[R] N`. -/
@[simp, grind =]
theorem bggRightDifferential_apply [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (σ : _root_.SymmetricAlgebra R V →ₐ[R] _root_.Module.End R N) (Φ : P →ₗ[R] N) (p : P) :
    bggRightDifferential b ρ σ Φ p =
      ∑ i : κ, σ (_root_.SymmetricAlgebra.ι R V (b i))
        (Φ (ρ (_root_.ExteriorAlgebra.ι R (b.coord i)) p)) := by
  simp [bggRightDifferential_def]

/-- Canonical `R`-linear isomorphism `SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V ≃ₗ[R]
MvPolynomial κ R ⊗[R] ExteriorAlgebra R V` induced by `SymmetricAlgebra.equivMvPolynomial b`. -/
@[expose]
noncomputable def bggKoszulEquiv (b : _root_.Module.Basis κ R V) :
    _root_.SymmetricAlgebra R V ⊗[R] _root_.ExteriorAlgebra R V ≃ₗ[R]
      _root_.MvPolynomial κ R ⊗[R] _root_.ExteriorAlgebra R V :=
  TensorProduct.congr (_root_.SymmetricAlgebra.equivMvPolynomial b).toLinearEquiv
    (LinearEquiv.refl R (_root_.ExteriorAlgebra R V))

/-- Definitional unfolding of `PaperLib.Module.Basis.bggKoszulEquiv`. -/
theorem bggKoszulEquiv_def (b : _root_.Module.Basis κ R V) :
    bggKoszulEquiv b =
      TensorProduct.congr (_root_.SymmetricAlgebra.equivMvPolynomial b).toLinearEquiv
        (LinearEquiv.refl R (_root_.ExteriorAlgebra R V)) := rfl

/-- Forward action of `bggKoszulEquiv b` on a pure tensor `s ⊗ₜ[R] ω`. -/
@[simp, grind =]
theorem bggKoszulEquiv_tmul (b : _root_.Module.Basis κ R V)
    (s : _root_.SymmetricAlgebra R V) (ω : _root_.ExteriorAlgebra R V) :
    bggKoszulEquiv b (s ⊗ₜ[R] ω) =
      _root_.SymmetricAlgebra.equivMvPolynomial b s ⊗ₜ[R] ω := rfl

/-- Inverse action of `(bggKoszulEquiv b).symm` on a pure tensor `f ⊗ₜ[R] ω`. -/
@[simp, grind =]
theorem bggKoszulEquiv_symm_tmul (b : _root_.Module.Basis κ R V)
    (f : _root_.MvPolynomial κ R) (ω : _root_.ExteriorAlgebra R V) :
    (bggKoszulEquiv b).symm (f ⊗ₜ[R] ω) =
      (_root_.SymmetricAlgebra.equivMvPolynomial b).symm f ⊗ₜ[R] ω := rfl

private theorem ext_rep_sq_zero
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (φ : _root_.Module.Dual R V) (p : P) :
    ρ (_root_.ExteriorAlgebra.ι R φ) (ρ (_root_.ExteriorAlgebra.ι R φ) p) = 0 := by
  change (ρ (_root_.ExteriorAlgebra.ι R φ) * ρ (_root_.ExteriorAlgebra.ι R φ)) p = 0
  rw [← map_mul ρ, _root_.ExteriorAlgebra.ι_sq_zero, map_zero, LinearMap.zero_apply]

private theorem ext_rep_add_swap
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (φ ψ : _root_.Module.Dual R V) (p : P) :
    ρ (_root_.ExteriorAlgebra.ι R φ) (ρ (_root_.ExteriorAlgebra.ι R ψ) p) +
      ρ (_root_.ExteriorAlgebra.ι R ψ) (ρ (_root_.ExteriorAlgebra.ι R φ) p) = 0 := by
  change (ρ (_root_.ExteriorAlgebra.ι R φ) * ρ (_root_.ExteriorAlgebra.ι R ψ) +
    ρ (_root_.ExteriorAlgebra.ι R ψ) * ρ (_root_.ExteriorAlgebra.ι R φ)) p = 0
  rw [← map_mul ρ, ← map_mul ρ, ← map_add ρ, _root_.ExteriorAlgebra.ι_add_mul_swap, map_zero,
    LinearMap.zero_apply]

/-- **Square-zero law for the left BGG differential**: `d^BGG_L(b, ρ) ∘ d^BGG_L(b, ρ) = 0`. -/
@[simp, grind =]
theorem bggLeftDifferential_comp_self [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P) :
    bggLeftDifferential b ρ ∘ₗ bggLeftDifferential b ρ = 0 := by
  refine TensorProduct.AlgebraTensorModule.ext fun s p ↦ ?_
  simp only [LinearMap.comp_apply, bggLeftDifferential_tmul, map_sum, LinearMap.zero_apply]
  refine Finset.sum_sum_eq_zero_of_diag Finset.univ (fun i _ ↦ ?_) (fun i _ j _ _ ↦ ?_)
  · rw [ext_rep_sq_zero, TensorProduct.tmul_zero]
  · rw [show _root_.SymmetricAlgebra.ι R V (b j) * (_root_.SymmetricAlgebra.ι R V (b i) * s) =
        _root_.SymmetricAlgebra.ι R V (b i) * (_root_.SymmetricAlgebra.ι R V (b j) * s) by ring,
      ← TensorProduct.tmul_add, ext_rep_add_swap, TensorProduct.tmul_zero]

/-- Pointwise square-zero law for `bggLeftDifferential`. -/
@[grind =]
theorem bggLeftDifferential_apply_self [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (z : _root_.SymmetricAlgebra R V ⊗[R] P) :
    bggLeftDifferential b ρ (bggLeftDifferential b ρ z) = 0 :=
  DFunLike.congr_fun (bggLeftDifferential_comp_self b ρ) z

/-- **Square-zero law for the right Hom-space BGG differential**:
`d^BGG_R(b, ρ, σ) ∘ d^BGG_R(b, ρ, σ) = 0`. -/
@[simp, grind =]
theorem bggRightDifferential_comp_self [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (σ : _root_.SymmetricAlgebra R V →ₐ[R] _root_.Module.End R N) :
    bggRightDifferential b ρ σ ∘ₗ bggRightDifferential b ρ σ = 0 := by
  ext Φ p
  simp only [LinearMap.comp_apply, bggRightDifferential_apply, map_sum, LinearMap.zero_apply]
  refine Finset.sum_sum_eq_zero_of_diag Finset.univ (fun i _ ↦ ?_) (fun i _ j _ _ ↦ ?_)
  · rw [ext_rep_sq_zero, map_zero, map_zero, map_zero]
  · have hcomm : ∀ q,
        σ (_root_.SymmetricAlgebra.ι R V (b i)) (σ (_root_.SymmetricAlgebra.ι R V (b j)) q) =
        σ (_root_.SymmetricAlgebra.ι R V (b j)) (σ (_root_.SymmetricAlgebra.ι R V (b i)) q) :=
      fun q ↦ by
        change (σ (_root_.SymmetricAlgebra.ι R V (b i)) *
            σ (_root_.SymmetricAlgebra.ι R V (b j))) q =
          (σ (_root_.SymmetricAlgebra.ι R V (b j)) *
            σ (_root_.SymmetricAlgebra.ι R V (b i))) q
        rw [← map_mul σ, ← map_mul σ, mul_comm]
    rw [hcomm, ← map_add, ← map_add, ← map_add Φ, ext_rep_add_swap, map_zero, map_zero, map_zero]

/-- Pointwise square-zero law for `bggRightDifferential`. -/
@[grind =]
theorem bggRightDifferential_apply_self [Fintype κ] (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (σ : _root_.SymmetricAlgebra R V →ₐ[R] _root_.Module.End R N) (Φ : P →ₗ[R] N) :
    bggRightDifferential b ρ σ (bggRightDifferential b ρ σ Φ) = 0 :=
  DFunLike.congr_fun (bggRightDifferential_comp_self b ρ σ) Φ

/-- **BGG adjunction intertwining**: under `SymmetricAlgebra.tensorHomEquiv`, precomposing an
`S_R(V)`-linear map `Ψ` with `bggLeftDifferential b ρ` corresponds to applying
`bggRightDifferential b ρ (Algebra.lsmul R R N)`. -/
theorem tensorHomEquiv_comp_bggLeftDifferential [Fintype κ]
    [Module (_root_.SymmetricAlgebra R V) N] [IsScalarTower R (_root_.SymmetricAlgebra R V) N]
    (b : _root_.Module.Basis κ R V)
    (ρ : _root_.ExteriorAlgebra R (_root_.Module.Dual R V) →ₐ[R] _root_.Module.End R P)
    (Ψ : _root_.SymmetricAlgebra R V ⊗[R] P →ₗ[_root_.SymmetricAlgebra R V] N) :
    SymmetricAlgebra.tensorHomEquiv (Ψ ∘ₗ bggLeftDifferential b ρ) =
      bggRightDifferential b ρ (Algebra.lsmul R R N) (SymmetricAlgebra.tensorHomEquiv Ψ) := by
  ext p
  simp only [SymmetricAlgebra.tensorHomEquiv_apply, LinearMap.comp_apply,
    bggLeftDifferential_tmul, map_sum, mul_one, bggRightDifferential_apply, Algebra.lsmul_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show _root_.SymmetricAlgebra.ι R V (b i) ⊗ₜ[R]
        ρ (_root_.ExteriorAlgebra.ι R (b.coord i)) p =
      _root_.SymmetricAlgebra.ι R V (b i) • ((1 : _root_.SymmetricAlgebra R V) ⊗ₜ[R]
        ρ (_root_.ExteriorAlgebra.ι R (b.coord i)) p) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], Ψ.map_smul]

/-- **BGG–Koszul comparison**: `bggKoszulEquiv b` intertwines
`bggLeftDifferential b ExteriorAlgebra.contractLeftAlgHom` with `koszulBoundary b`. -/
theorem bggKoszulEquiv_comp_bggLeftDifferential [Fintype κ] (b : _root_.Module.Basis κ R V) :
    (bggKoszulEquiv b).toLinearMap ∘ₗ
        (bggLeftDifferential b _root_.ExteriorAlgebra.contractLeftAlgHom).restrictScalars R =
      koszulBoundary b ∘ₗ (bggKoszulEquiv b).toLinearMap := by
  refine TensorProduct.ext' fun s ω ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
    bggLeftDifferential_tmul, map_sum, bggKoszulEquiv_tmul, map_mul,
    _root_.SymmetricAlgebra.equivMvPolynomial_ι_apply,
    _root_.ExteriorAlgebra.contractLeftAlgHom_ι_apply, koszulBoundary_tmul]

end BGG
end Module.Basis

end PaperLib
