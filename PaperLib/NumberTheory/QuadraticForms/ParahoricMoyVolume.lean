module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bruhat–Tits Parahoric Subgroups, Smooth Group Schemes, and Moy–Prasad Filtrations

This module develops the algebraic and local-arithmetic theory of Bruhat–Tits parahoric
lattice stabilizers, Gan–Yu smooth integral group-scheme special fibers, and descending
Moy–Prasad congruence filtrations for local Hermitian lattices across inert, tamely ramified
odd, and wildly ramified dyadic ($p = 2$) quadratic extensions, following G. Prasad (1989,
*Publ. Math. Inst. Hautes Études Sci.* 69, 91–114) and W. T. Gan and J.-K. Yu (2000,
*Duke Math. J.* 105, 497–524):

1. **Hermitian Gram matrices, unitary stabilizer subgroups, and Moy–Prasad congruence towers**:
   standard diagonal (`identityGram`), split hyperbolic (`hyperbolicPlaneGram`), and
   $\omega$-modular sublattice (`modularSkewGram`) Hermitian Gram matrices over
   `QuadraticAlgebra R a b`, the genuine matrix unitary subgroup `quadUnitarySubgroup`, and
   functorial congruence reduction homomorphisms `mapQuadUnitaryHom` with normal Moy–Prasad
   congruence kernels `moyPrasadCongruenceKer`.
2. **Infinitesimal Hermitian Jacobian and square-zero Moy–Prasad linearization**:
   the $R$-linear differential `hermitianJacobian` ($\mathcal{J}_S(X) = X^{\mathrm{H}} S + S X$),
   Lie commutator closure of `skewHermitianSubmodule` without any invertibility hypothesis on $S$,
   and the exact first-order linearization $(I + \varepsilon X)^{\mathrm{H}} S (I + \varepsilon X)
   = S \iff \varepsilon \mathcal{J}_S(X) = 0$ for $\varepsilon^2 = 0$.
3. **Non-archimedean quadratic extension rings and distinct-parity Eisenstein differents**:
   `LocalQuadRing` with five canonical ground rings (inert odd, inert dyadic Artin–Schreier,
   tamely ramified odd, Type-II dyadic $\mathbb{Z}_2[i]$, and Type-I dyadic
   $\mathbb{Z}_2[\sqrt{2}]$), proving that $t = \min(2 v_\beta, 2 e_0 + 1)$ satisfies
   $\lfloor t / 2 \rfloor = \min(v_\beta, e_0)$ universally by distinct valuation parity.
4. **Special-fiber reductive quotients and Bruhat–Tits parahoric index ratios**:
   `ReductiveSpecialFiber`, classical orders `finiteUnitaryCard`, `finiteSymplecticCard`,
   `finiteOddOrthogonalCard`, `finiteEvenOrthogonalPlusCard`, `finiteEvenOrthogonalMinusCard`,
   unipotent radical cancellation in `ParahoricLattice`, and the exact parahoric volume ratio
   $(q^m + 1) / 2$ between $\mathfrak{P}_E$-modular symplectic and split self-dual orthogonal
   facets in rank $2m$.
5. **Explicit finite-ring matrix unitary groups and dyadic non-smoothness counterexamples**:
   exact cardinalities of `quadUnitarySubgroup` over $\mathbb{Z}/2^k\mathbb{Z}$ and
   $\mathbb{Z}/3^k\mathbb{Z}$, demonstrating level-$1$ stabilization in inert and odd-ramified
   regimes alongside failure of naive mod-$2$ and mod-$4$ schematic reduction at $p = 2$.

## Main declarations

- `HermitianLattice.identityGram`, `HermitianLattice.hyperbolicPlaneGram`,
  `HermitianLattice.modularSkewGram`, `HermitianLattice.sublatticeTransitionMatrix`,
  `HermitianLattice.quadUnitarySubgroup`, `HermitianLattice.mapQuadUnitaryHom`,
  `HermitianLattice.moyPrasadCongruenceKer`
- `HermitianLattice.hermitianJacobian`, `HermitianLattice.skewHermitianSubmodule`,
  `HermitianLattice.commutator_mem_skewHermitianSubmodule`,
  `HermitianLattice.firstOrderUnitary_iff_jacobian_smul_eq_zero`
- `HermitianLattice.LocalQuadRing`, `HermitianLattice.inertTernaryQuadRing`,
  `HermitianLattice.inertDyadicQuadRing`, `HermitianLattice.tameTernaryQuadRing`,
  `HermitianLattice.dyadicGaussianQuadRing`, `HermitianLattice.dyadicRootTwoQuadRing`,
  `HermitianLattice.eisensteinDifferentExp`, `HermitianLattice.eisensteinDifferentExp_div_two`
- `HermitianLattice.ReductiveSpecialFiber`, `HermitianLattice.ParahoricLattice`,
  `HermitianLattice.finiteUnitaryCard`, `HermitianLattice.finiteSymplecticCard`,
  `HermitianLattice.parahoricModularToSelfDualRatio_eq`
- `HermitianLattice.dyadicGaussian_naive_modTwo_counterexample`,
  `HermitianLattice.dyadicRootTwo_delayed_stabilization_counterexample`
-/

@[expose] public section

namespace HermitianLattice

open scoped Matrix QuadraticAlgebra

/-! ### 1. Hermitian Gram Matrices, Unitary Stabilizers, and Congruence Filtrations -/

section UnitaryAndCongruence

/-- The standard diagonal unimodular Gram matrix $I_\iota = 1$ over `QuadraticAlgebra R a b`. -/
def identityGram (ι : Type*) [DecidableEq ι]
    (R : Type*) [CommRing R] (a b : R) :
    Matrix ι ι (QuadraticAlgebra R a b) :=
  1

/-- Definitional unfolding of `identityGram`. -/
theorem identityGram_def (ι : Type*) [DecidableEq ι]
    (R : Type*) [CommRing R] (a b : R) :
    identityGram ι R a b = 1 :=
  rfl

/-- The diagonal Gram matrix `identityGram` is Hermitian. -/
theorem isHermitian_identityGram (ι : Type*) [DecidableEq ι]
    (R : Type*) [CommRing R] (a b : R) :
    (identityGram ι R a b).IsHermitian :=
  Matrix.isHermitian_one

/-- The split rank-$2$ hyperbolic plane Gram matrix $H_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0
\end{pmatrix}$ over `QuadraticAlgebra R a b`. -/
def hyperbolicPlaneGram (R : Type*) [CommRing R] (a b : R) :
    Matrix (Fin 2) (Fin 2) (QuadraticAlgebra R a b) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional unfolding of `hyperbolicPlaneGram`. -/
theorem hyperbolicPlaneGram_def (R : Type*) [CommRing R] (a b : R) :
    hyperbolicPlaneGram R a b =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => 0 :=
  rfl

/-- The hyperbolic plane Gram matrix $H_2$ is Hermitian. -/
theorem isHermitian_hyperbolicPlaneGram (R : Type*) [CommRing R] (a b : R) :
    (hyperbolicPlaneGram R a b).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i
  · fin_cases j
    · simp [hyperbolicPlaneGram]
    · simp [hyperbolicPlaneGram]
  · fin_cases j
    · simp [hyperbolicPlaneGram]
    · simp [hyperbolicPlaneGram]

/-- The hyperbolic plane Gram matrix $H_2$ has determinant $-1$. -/
@[scoped simp]
theorem det_hyperbolicPlaneGram (R : Type*) [CommRing R] (a b : R) :
    (hyperbolicPlaneGram R a b).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [hyperbolicPlaneGram]

/-- The $\omega$-modular sublattice Gram matrix $J_{2,\omega} =
\begin{pmatrix} 0 & \omega \\ \overline{\omega} & 0 \end{pmatrix}$ over
`QuadraticAlgebra R a b`. -/
def modularSkewGram (R : Type*) [CommRing R] (a b : R) :
    Matrix (Fin 2) (Fin 2) (QuadraticAlgebra R a b) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => QuadraticAlgebra.omega
    | 1, 0 => star QuadraticAlgebra.omega
    | 1, 1 => 0

/-- Definitional unfolding of `modularSkewGram`. -/
theorem modularSkewGram_def (R : Type*) [CommRing R] (a b : R) :
    modularSkewGram R a b =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => QuadraticAlgebra.omega
        | 1, 0 => star QuadraticAlgebra.omega
        | 1, 1 => 0 :=
  rfl

/-- The $\omega$-modular Gram matrix $J_{2,\omega}$ is Hermitian. -/
theorem isHermitian_modularSkewGram (R : Type*) [CommRing R] (a b : R) :
    (modularSkewGram R a b).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  fin_cases i
  · fin_cases j
    · simp [modularSkewGram]
    · simp [modularSkewGram]
  · fin_cases j
    · simp [modularSkewGram]
    · simp [modularSkewGram]

/-- The $\omega$-modular Gram matrix $J_{2,\omega}$ has determinant $a = -\omega\overline{\omega}$
in `QuadraticAlgebra R a b`. -/
@[scoped simp]
theorem det_modularSkewGram (R : Type*) [CommRing R] (a b : R) :
    (modularSkewGram R a b).det = algebraMap R (QuadraticAlgebra R a b) a := by
  rw [Matrix.det_fin_two]
  simp only [modularSkewGram, Matrix.of_apply, zero_mul, zero_sub]
  ext
  · simp
  · simp

/-- The diagonal basis-transition matrix $B_\omega = \mathrm{diag}(1, \omega)$ embedding the
$\omega$-modular sublattice $A e_1 \oplus \omega A e_2$ into $A^2$. -/
def sublatticeTransitionMatrix (R : Type*) [CommRing R] (a b : R) :
    Matrix (Fin 2) (Fin 2) (QuadraticAlgebra R a b) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => QuadraticAlgebra.omega

/-- Definitional unfolding of `sublatticeTransitionMatrix`. -/
theorem sublatticeTransitionMatrix_def (R : Type*) [CommRing R] (a b : R) :
    sublatticeTransitionMatrix R a b =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => QuadraticAlgebra.omega :=
  rfl

/-- Base-changing the hyperbolic plane Gram matrix $H_2$ by $B_\omega = \mathrm{diag}(1, \omega)$
produces the $\omega$-modular Gram matrix $J_{2,\omega}$. -/
theorem conjTranspose_mul_hyperbolicPlaneGram_mul (R : Type*) [CommRing R] (a b : R) :
    (sublatticeTransitionMatrix R a b)ᴴ * hyperbolicPlaneGram R a b *
      sublatticeTransitionMatrix R a b = modularSkewGram R a b := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, sublatticeTransitionMatrix,
        hyperbolicPlaneGram, modularSkewGram]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, sublatticeTransitionMatrix,
        hyperbolicPlaneGram, modularSkewGram]
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, sublatticeTransitionMatrix,
        hyperbolicPlaneGram, modularSkewGram]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, sublatticeTransitionMatrix,
        hyperbolicPlaneGram, modularSkewGram]

/-- The unitary stabilizer subgroup $\mathrm{U}(S, A_{R,a,b}) \le \mathrm{GL}_\iota(A_{R,a,b})$
consisting of invertible matrices $g$ satisfying $g^{\mathrm{H}} S g = S$. -/
def quadUnitarySubgroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (a b : R)
    (S : Matrix ι ι (QuadraticAlgebra R a b)) :
    Subgroup (Matrix.GeneralLinearGroup ι (QuadraticAlgebra R a b)) where
  carrier := { g | (g : Matrix ι ι (QuadraticAlgebra R a b))ᴴ * S *
    (g : Matrix ι ι (QuadraticAlgebra R a b)) = S }
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.conjTranspose_mul] at hg hh ⊢
    calc
      (h : Matrix ι ι _)ᴴ * (g : Matrix ι ι _)ᴴ * S *
          ((g : Matrix ι ι _) * (h : Matrix ι ι _))
        = (h : Matrix ι ι _)ᴴ * ((g : Matrix ι ι _)ᴴ * S * (g : Matrix ι ι _)) *
            (h : Matrix ι ι _) := by
          simp only [Matrix.mul_assoc]
      _ = (h : Matrix ι ι _)ᴴ * S * (h : Matrix ι ι _) := by rw [hg]
      _ = S := hh
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have hval2 : g.val * (g⁻¹).val = 1 := g.val_inv
    have hconj2 : (g⁻¹).valᴴ * g.valᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hval2, Matrix.conjTranspose_one]
    calc
      (g⁻¹).valᴴ * S * (g⁻¹).val
        = (g⁻¹).valᴴ * (g.valᴴ * S * g.val) * (g⁻¹).val := by
          conv_lhs => rw [← hg]
      _ = ((g⁻¹).valᴴ * g.valᴴ) * S * (g.val * (g⁻¹).val) := by
          simp only [Matrix.mul_assoc]
      _ = S := by
          rw [hconj2, hval2, one_mul, mul_one]

/-- Membership criterion for `quadUnitarySubgroup`. -/
@[scoped simp]
theorem mem_quadUnitarySubgroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {a b : R}
    {S : Matrix ι ι (QuadraticAlgebra R a b)}
    {g : Matrix.GeneralLinearGroup ι (QuadraticAlgebra R a b)} :
    g ∈ quadUnitarySubgroup a b S ↔
      (g : Matrix ι ι (QuadraticAlgebra R a b))ᴴ * S *
        (g : Matrix ι ι (QuadraticAlgebra R a b)) = S :=
  Iff.rfl

/-- The identity matrix lies in `quadUnitarySubgroup`. -/
theorem one_mem_quadUnitarySubgroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (a b : R)
    (S : Matrix ι ι (QuadraticAlgebra R a b)) :
    (1 : Matrix.GeneralLinearGroup ι (QuadraticAlgebra R a b)) ∈ quadUnitarySubgroup a b S :=
  (quadUnitarySubgroup a b S).one_mem

private lemma map_conjTranspose_quadAlg {ι : Type*}
    {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (a b : R)
    (M : Matrix ι ι (QuadraticAlgebra R a b)) :
    (M.map (QuadraticAlgebra.mapRingHom f a b))ᴴ =
      (Mᴴ).map (QuadraticAlgebra.mapRingHom f a b) := by
  apply Matrix.ext
  intro i j
  simp [Matrix.conjTranspose_apply]

/-- Functorial congruence reduction group homomorphism on `quadUnitarySubgroup` induced by a
commutative ring homomorphism `f : R →+* R'`. -/
def mapQuadUnitaryHom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {a b : R}
    (S : Matrix ι ι (QuadraticAlgebra R a b)) :
    quadUnitarySubgroup a b S →*
      quadUnitarySubgroup (f a) (f b) (S.map (QuadraticAlgebra.mapRingHom f a b)) where
  toFun u :=
    ⟨Matrix.GeneralLinearGroup.map (QuadraticAlgebra.mapRingHom f a b) u.1, by
      rw [mem_quadUnitarySubgroup_iff]
      have hu : (u.1 : Matrix ι ι _)ᴴ * S * (u.1 : Matrix ι ι _) = S := u.2
      have hcoe : ((Matrix.GeneralLinearGroup.map (QuadraticAlgebra.mapRingHom f a b) u.1 :
          Matrix.GeneralLinearGroup ι _) : Matrix ι ι _) =
          (u.1 : Matrix ι ι _).map (QuadraticAlgebra.mapRingHom f a b) := rfl
      rw [hcoe, map_conjTranspose_quadAlg]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hu]⟩
  map_one' := by
    ext1
    exact map_one (Matrix.GeneralLinearGroup.map (QuadraticAlgebra.mapRingHom f a b))
  map_mul' x y := by
    ext1
    exact map_mul (Matrix.GeneralLinearGroup.map (QuadraticAlgebra.mapRingHom f a b)) x.1 y.1

/-- Underlying `GeneralLinearGroup` value of `mapQuadUnitaryHom`. -/
@[scoped simp]
theorem coe_mapQuadUnitaryHom_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {a b : R}
    (S : Matrix ι ι (QuadraticAlgebra R a b))
    (u : quadUnitarySubgroup a b S) :
    ((mapQuadUnitaryHom f S u : quadUnitarySubgroup (f a) (f b) _) :
      Matrix.GeneralLinearGroup ι (QuadraticAlgebra R' (f a) (f b))) =
      Matrix.GeneralLinearGroup.map (QuadraticAlgebra.mapRingHom f a b) u.1 :=
  rfl

/-- The Moy–Prasad / principal congruence subgroup $\ker(\mathrm{red}_f)$ inside
`quadUnitarySubgroup a b S`. -/
def moyPrasadCongruenceKer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {a b : R}
    (S : Matrix ι ι (QuadraticAlgebra R a b)) :
    Subgroup (quadUnitarySubgroup a b S) :=
  (mapQuadUnitaryHom f S).ker

/-- Membership in `moyPrasadCongruenceKer` is triviality of the congruence reduction in `GL`. -/
@[scoped simp]
theorem mem_moyPrasadCongruenceKer_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {a b : R}
    {S : Matrix ι ι (QuadraticAlgebra R a b)}
    {u : quadUnitarySubgroup a b S} :
    u ∈ moyPrasadCongruenceKer f S ↔
      Matrix.GeneralLinearGroup.map (QuadraticAlgebra.mapRingHom f a b) u.1 = 1 := by
  rw [moyPrasadCongruenceKer, MonoidHom.mem_ker, Subtype.ext_iff]
  rfl

/-- Every Moy–Prasad congruence kernel `moyPrasadCongruenceKer f S` is a normal subgroup. -/
theorem normal_moyPrasadCongruenceKer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {a b : R}
    (S : Matrix ι ι (QuadraticAlgebra R a b)) :
    (moyPrasadCongruenceKer f S).Normal :=
  (mapQuadUnitaryHom f S).normal_ker

/-- Tower monotonicity of Moy–Prasad congruence kernels along composable ring homomorphisms
$R \xrightarrow{f} R' \xrightarrow{g} R''$. -/
theorem moyPrasadCongruenceKer_le_of_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']
    (f : R →+* R') (g : R' →+* R'') {a b : R}
    (S : Matrix ι ι (QuadraticAlgebra R a b)) :
    moyPrasadCongruenceKer f S ≤ moyPrasadCongruenceKer (g.comp f) S := by
  intro u hu
  rw [mem_moyPrasadCongruenceKer_iff] at hu ⊢
  rw [← QuadraticAlgebra.mapRingHom_comp f a b g]
  have hcomp :
      Matrix.GeneralLinearGroup.map
        ((QuadraticAlgebra.mapRingHom g (f a) (f b)).comp
          (QuadraticAlgebra.mapRingHom f a b)) u.1 =
      Matrix.GeneralLinearGroup.map (QuadraticAlgebra.mapRingHom g (f a) (f b))
        (Matrix.GeneralLinearGroup.map (QuadraticAlgebra.mapRingHom f a b) u.1) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rw [hcomp, hu, map_one]

/-- Finite-level Lagrange index identity factoring $|\mathrm{U}(S, A_R)|$ into the cardinality
of the congruence reduction image times the cardinality of the Moy–Prasad kernel. -/
theorem card_quadUnitarySubgroup_eq_range_mul_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {a b : R}
    (S : Matrix ι ι (QuadraticAlgebra R a b)) :
    Nat.card (quadUnitarySubgroup a b S) =
      Nat.card (mapQuadUnitaryHom f S).range * Nat.card (moyPrasadCongruenceKer f S) := by
  have hidx : (moyPrasadCongruenceKer f S).index = Nat.card (mapQuadUnitaryHom f S).range := by
    rw [moyPrasadCongruenceKer, Subgroup.index_ker]
  rw [← hidx, mul_comm]
  exact (Subgroup.card_mul_index (moyPrasadCongruenceKer f S)).symm

end UnitaryAndCongruence

/-! ### 2. Infinitesimal Hermitian Jacobian and Square-Zero Moy–Prasad Linearization -/

section InfinitesimalJacobian

/-- The infinitesimal Hermitian differential $\mathcal{J}_S(X) = X^{\mathrm{H}} S + S X$ of the
orbit map $g \mapsto g^{\mathrm{H}} S g$ at the identity. -/
def hermitianJacobian {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    (S X : Matrix ι ι (QuadraticAlgebra R a b)) :
    Matrix ι ι (QuadraticAlgebra R a b) :=
  Xᴴ * S + S * X

/-- Definitional unfolding of `hermitianJacobian`. -/
theorem hermitianJacobian_def {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    (S X : Matrix ι ι (QuadraticAlgebra R a b)) :
    hermitianJacobian S X = Xᴴ * S + S * X :=
  rfl

/-- `hermitianJacobian` maps zero to zero. -/
@[scoped simp]
theorem hermitianJacobian_zero {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    (S : Matrix ι ι (QuadraticAlgebra R a b)) :
    hermitianJacobian S 0 = 0 := by
  simp [hermitianJacobian]

/-- Additivity of `hermitianJacobian`. -/
theorem hermitianJacobian_add {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    (S X Y : Matrix ι ι (QuadraticAlgebra R a b)) :
    hermitianJacobian S (X + Y) = hermitianJacobian S X + hermitianJacobian S Y := by
  simp only [hermitianJacobian, Matrix.conjTranspose_add, add_mul, mul_add]
  abel

/-- Negation equivariance of `hermitianJacobian`. -/
theorem hermitianJacobian_neg {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    (S X : Matrix ι ι (QuadraticAlgebra R a b)) :
    hermitianJacobian S (-X) = -hermitianJacobian S X := by
  simp only [hermitianJacobian, Matrix.conjTranspose_neg, neg_mul, mul_neg]
  abel

private lemma star_smul_quadAlg {R : Type*} [CommRing R] {a b : R}
    (r : R) (z : QuadraticAlgebra R a b) :
    star (r • z) = r • star z := by
  ext
  · simp [mul_left_comm, mul_add]
  · simp

private lemma conjTranspose_smul_base {ι : Type*}
    {R : Type*} [CommRing R] {a b : R}
    (r : R) (X : Matrix ι ι (QuadraticAlgebra R a b)) :
    (r • X)ᴴ = r • Xᴴ := by
  apply Matrix.ext
  intro i j
  simp [Matrix.conjTranspose_apply, star_smul_quadAlg]

/-- Base-ring $R$-linearity of `hermitianJacobian` (because $R$ is fixed pointwise by `star`). -/
theorem hermitianJacobian_smul {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    (S : Matrix ι ι (QuadraticAlgebra R a b)) (r : R)
    (X : Matrix ι ι (QuadraticAlgebra R a b)) :
    hermitianJacobian S (r • X) = r • hermitianJacobian S X := by
  simp only [hermitianJacobian, conjTranspose_smul_base, smul_mul_assoc, mul_smul_comm, smul_add]

/-- Whenever $S$ is Hermitian, every Jacobian image $\mathcal{J}_S(X)$ is Hermitian. -/
theorem isHermitian_hermitianJacobian {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    {S : Matrix ι ι (QuadraticAlgebra R a b)} (hS : S.IsHermitian)
    (X : Matrix ι ι (QuadraticAlgebra R a b)) :
    (hermitianJacobian S X).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianJacobian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hS.eq, add_comm]

/-- The skew-Hermitian tangent $R$-submodule $\mathfrak{u}(S, A) = \ker(\mathcal{J}_S)$. -/
def skewHermitianSubmodule {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    (S : Matrix ι ι (QuadraticAlgebra R a b)) :
    Submodule R (Matrix ι ι (QuadraticAlgebra R a b)) where
  carrier := { X | hermitianJacobian S X = 0 }
  zero_mem' := hermitianJacobian_zero S
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [hermitianJacobian_add, hX, hY, add_zero]
  smul_mem' r {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [hermitianJacobian_smul, hX, smul_zero]

/-- Membership criterion for `skewHermitianSubmodule`. -/
@[scoped simp]
theorem mem_skewHermitianSubmodule_iff {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    {S X : Matrix ι ι (QuadraticAlgebra R a b)} :
    X ∈ skewHermitianSubmodule S ↔ Xᴴ * S + S * X = 0 :=
  Iff.rfl

/-- The skew-Hermitian tangent $R$-submodule $\mathfrak{u}(S, A)$ is closed under the matrix
Lie commutator $[X, Y] = X Y - Y X$ for every matrix $S$ (requiring no invertibility on $S$). -/
theorem commutator_mem_skewHermitianSubmodule {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] {a b : R}
    {S X Y : Matrix ι ι (QuadraticAlgebra R a b)}
    (hX : X ∈ skewHermitianSubmodule S) (hY : Y ∈ skewHermitianSubmodule S) :
    X * Y - Y * X ∈ skewHermitianSubmodule S := by
  rw [mem_skewHermitianSubmodule_iff] at hX hY ⊢
  have hXS : Xᴴ * S = -(S * X) := eq_neg_of_add_eq_zero_left hX
  have hYS : Yᴴ * S = -(S * Y) := eq_neg_of_add_eq_zero_left hY
  have hXY : (X * Y)ᴴ * S = S * Y * X := by
    calc
      (X * Y)ᴴ * S = Yᴴ * (Xᴴ * S) := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Yᴴ * -(S * X) := by rw [hXS]
      _ = -((Yᴴ * S) * X) := by rw [mul_neg, Matrix.mul_assoc]
      _ = -(-(S * Y) * X) := by rw [hYS]
      _ = S * Y * X := by rw [neg_mul, neg_neg]
  have hYX : (Y * X)ᴴ * S = S * X * Y := by
    calc
      (Y * X)ᴴ * S = Xᴴ * (Yᴴ * S) := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Xᴴ * -(S * Y) := by rw [hYS]
      _ = -((Xᴴ * S) * Y) := by rw [mul_neg, Matrix.mul_assoc]
      _ = -(-(S * X) * Y) := by rw [hXS]
      _ = S * X * Y := by rw [neg_mul, neg_neg]
  rw [Matrix.conjTranspose_sub, sub_mul, hXY, hYX, mul_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- First-order Moy–Prasad congruence step linearization: for any square-zero scalar
$\varepsilon \in R$ ($\varepsilon^2 = 0$), the perturbation $I + \varepsilon X$ preserves $S$
if and only if $\varepsilon \mathcal{J}_S(X) = 0$. -/
theorem firstOrderUnitary_iff_jacobian_smul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {a b : R}
    (S X : Matrix ι ι (QuadraticAlgebra R a b))
    {ε : R} (hε : ε * ε = 0) :
    (1 + ε • X)ᴴ * S * (1 + ε • X) = S ↔ ε • hermitianJacobian S X = 0 := by
  have hquad : (ε • Xᴴ) * S * (ε • X) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hε, zero_smul]
  have hexp :
      (1 + ε • X)ᴴ * S * (1 + ε • X) = S + ε • hermitianJacobian S X := by
    calc
      (1 + ε • X)ᴴ * S * (1 + ε • X)
        = (S + (ε • Xᴴ) * S) * (1 + ε • X) := by
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, conjTranspose_smul_base,
            add_mul, one_mul]
      _ = (S + (ε • Xᴴ) * S) + (S * (ε • X) + (ε • Xᴴ) * S * (ε • X)) := by
          rw [mul_add, mul_one, add_mul]
      _ = S + (ε • (Xᴴ * S) + ε • (S * X)) := by
          rw [hquad, add_zero, smul_mul_assoc, mul_smul_comm, add_assoc]
      _ = S + ε • hermitianJacobian S X := by
          rw [← smul_add, hermitianJacobian]
  rw [hexp]
  constructor
  · intro h
    have hsub := congrArg (fun M ↦ M - S) h
    simpa [add_sub_cancel_left] using hsub
  · intro h
    rw [h, add_zero]

end InfinitesimalJacobian

/-! ### 3. Non-Archimedean Quadratic Extension Rings and Distinct-Parity Dyadic Differents -/

section LocalQuadRings

/-- Invariants $(q, e, t)$ of a quadratic extension $\mathfrak{o}_E / \mathfrak{o}_F$ over a
non-archimedean local ring with finite residue field of cardinality $q \ge 2$, ramification
index $e \in \{1, 2\}$, and relative different/discriminant valuation exponent $t \ge 0$. -/
structure LocalQuadRing where
  /-- Cardinality $q \ge 2$ of the base residue field $\mathfrak{o}_F / \mathfrak{p}_F$. -/
  resCard : ℕ
  /-- Ramification index $e(E/F) \in \{1, 2\}$. -/
  ramIdx : ℕ
  /-- Valuation exponent $t = v_E(\mathfrak{d}_{E/F}) = v_F(\mathfrak{D}_{E/F})$. -/
  diffExp : ℕ
  /-- Every finite residue field has cardinality at least $2$. -/
  two_le_resCard : 2 ≤ resCard
  /-- Quadratic extensions are either unramified ($e = 1$) or ramified ($e = 2$). -/
  ramIdx_dichotomy : ramIdx = 1 ∨ ramIdx = 2
  /-- Unramified extensions have trivial relative different ($t = 0$). -/
  diffExp_of_inert : ramIdx = 1 → diffExp = 0
  /-- Ramified extensions have nontrivial relative different ($t \ge 1$). -/
  one_le_diffExp_of_ramified : ramIdx = 2 → 1 ≤ diffExp

/-- Canonical odd-prime inert quadratic extension ring ($\mathbb{Z}_3[i] / \mathbb{Z}_3$,
$q = 3, e = 1, t = 0$). -/
def inertTernaryQuadRing : LocalQuadRing where
  resCard := 3
  ramIdx := 1
  diffExp := 0
  two_le_resCard := by decide
  ramIdx_dichotomy := Or.inl rfl
  diffExp_of_inert := fun _ ↦ rfl
  one_le_diffExp_of_ramified := by decide

/-- Canonical dyadic Artin–Schreier inert quadratic extension ring ($\mathbb{Z}_2[\omega] /
\mathbb{Z}_2$ with residue extension $\mathbb{F}_4 / \mathbb{F}_2$, $q = 2, e = 1, t = 0$). -/
def inertDyadicQuadRing : LocalQuadRing where
  resCard := 2
  ramIdx := 1
  diffExp := 0
  two_le_resCard := by decide
  ramIdx_dichotomy := Or.inl rfl
  diffExp_of_inert := fun _ ↦ rfl
  one_le_diffExp_of_ramified := by decide

/-- Canonical odd-prime tamely ramified quadratic extension ring
($\mathbb{Z}_3[\sqrt{3}] / \mathbb{Z}_3$, $q = 3, e = 2, t = 1$). -/
def tameTernaryQuadRing : LocalQuadRing where
  resCard := 3
  ramIdx := 2
  diffExp := 1
  two_le_resCard := by decide
  ramIdx_dichotomy := Or.inr rfl
  diffExp_of_inert := by decide
  one_le_diffExp_of_ramified := fun _ ↦ le_rfl

/-- Canonical Type-II wildly ramified dyadic quadratic extension ring
($\mathbb{Z}_2[i] / \mathbb{Z}_2$ with uniformizer $1 + i$, $q = 2, e = 2, t = 2$). -/
def dyadicGaussianQuadRing : LocalQuadRing where
  resCard := 2
  ramIdx := 2
  diffExp := 2
  two_le_resCard := by decide
  ramIdx_dichotomy := Or.inr rfl
  diffExp_of_inert := by decide
  one_le_diffExp_of_ramified := fun _ ↦ by decide

/-- Canonical Type-I wildly ramified dyadic quadratic extension ring
($\mathbb{Z}_2[\sqrt{2}] / \mathbb{Z}_2$, $q = 2, e = 2, t = 3$). -/
def dyadicRootTwoQuadRing : LocalQuadRing where
  resCard := 2
  ramIdx := 2
  diffExp := 3
  two_le_resCard := by decide
  ramIdx_dichotomy := Or.inr rfl
  diffExp_of_inert := by decide
  one_le_diffExp_of_ramified := fun _ ↦ by decide

/-- Default `Inhabited` instance on the chapter-local carrier `LocalQuadRing`. -/
instance instInhabitedLocalQuadRing : Inhabited LocalQuadRing :=
  ⟨inertDyadicQuadRing⟩

namespace LocalQuadRing

/-- Valuation exponent $m_{\mathrm{tr}} = \lfloor t / 2 \rfloor$ of the trace ideal
$\mathrm{Tr}_{E/F}(\mathfrak{o}_E) = \mathfrak{p}_F^{m_{\mathrm{tr}}}$. -/
def traceValExp (L : LocalQuadRing) : ℕ :=
  L.diffExp / 2

/-- Definitional unfolding of `LocalQuadRing.traceValExp`. -/
@[scoped simp]
theorem traceValExp_def (L : LocalQuadRing) :
    L.traceValExp = L.diffExp / 2 :=
  rfl

/-- Valuation $\nu_0 = t \bmod 2 \in \{0, 1\}$ in $E$ of a generator of the trace-zero
$\mathfrak{o}_F$-module $\mathfrak{o}_E^{\mathrm{Tr}=0}$. -/
def traceZeroGenVal (L : LocalQuadRing) : ℕ :=
  L.diffExp % 2

/-- Definitional unfolding of `LocalQuadRing.traceZeroGenVal`. -/
@[scoped simp]
theorem traceZeroGenVal_def (L : LocalQuadRing) :
    L.traceZeroGenVal = L.diffExp % 2 :=
  rfl

/-- Exact Euclidean decomposition $t = 2 m_{\mathrm{tr}} + \nu_0$ of the relative different
valuation exponent. -/
theorem diffExp_eq_two_mul_traceValExp_add (L : LocalQuadRing) :
    L.diffExp = 2 * L.traceValExp + L.traceZeroGenVal :=
  (Nat.div_add_mod L.diffExp 2).symm

end LocalQuadRing

/-- Relative different valuation $t = \min(2 v_\beta, 2 e_0 + 1)$ of a ramified quadratic
Eisenstein extension $X^2 - \beta X + \alpha = 0$ with $v_F(\beta) = v_\beta$ and
$v_F(2) = e_0$. -/
def eisensteinDifferentExp (vBeta eTwo : ℕ) : ℕ :=
  min (2 * vBeta) (2 * eTwo + 1)

/-- Definitional unfolding of `eisensteinDifferentExp`. -/
theorem eisensteinDifferentExp_def (vBeta eTwo : ℕ) :
    eisensteinDifferentExp vBeta eTwo = min (2 * vBeta) (2 * eTwo + 1) :=
  rfl

/-- Distinct-parity non-archimedean valuation inequality $2 v_\beta \ne 2 e_0 + 1$ ensuring
equality in the ultrametric triangle law for $\beta - 2 \varpi_E$. -/
theorem two_mul_ne_two_mul_add_one (vBeta eTwo : ℕ) :
    2 * vBeta ≠ 2 * eTwo + 1 := by
  omega

/-- Universal trace-ideal valuation identity: for every Eisenstein quadratic extension,
$\lfloor t / 2 \rfloor = \min(v_\beta, e_0)$. -/
@[scoped simp]
theorem eisensteinDifferentExp_div_two (vBeta eTwo : ℕ) :
    eisensteinDifferentExp vBeta eTwo / 2 = min vBeta eTwo := by
  rw [eisensteinDifferentExp]
  omega

/-- Parity dichotomy for ramified Eisenstein quadratic extensions: the different exponent $t$
is even (Type-II ramification) if and only if $v_\beta \le e_0$. -/
theorem eisensteinDifferentExp_even_iff (vBeta eTwo : ℕ) :
    Even (eisensteinDifferentExp vBeta eTwo) ↔ vBeta ≤ eTwo := by
  rw [eisensteinDifferentExp, Nat.even_iff]
  omega

end LocalQuadRings

/-! ### 4. Special-Fiber Reductive Quotients and Bruhat–Tits Parahoric Index Ratios -/

section ParahoricSpecialFibers

/-- Classical finite reductive (plus étale component) group types appearing as maximal reductive
quotients of Gan–Yu and Bruhat–Tits smooth integral unitary group schemes over $\mathbb{F}_q$. -/
inductive ReductiveSpecialFiber where
  /-- Finite unitary group $\mathrm{U}_n / \mathbb{F}_q$ on inert hyperspecial fibers. -/
  | unitary (n : ℕ)
  /-- Finite symplectic group $\mathrm{Sp}_{2m} / \mathbb{F}_q$ on modular or Type-II fibers. -/
  | symplectic (m : ℕ)
  /-- Finite odd orthogonal group $\mathrm{O}_{2m+1} / \mathbb{F}_q$ on odd-rank tame fibers. -/
  | oddOrthogonal (m : ℕ)
  /-- Finite split even orthogonal group $\mathrm{O}_{2m}^+ / \mathbb{F}_q$. -/
  | evenOrthogonalPlus (m : ℕ)
  /-- Finite nonsplit even orthogonal group $\mathrm{O}_{2m}^- / \mathbb{F}_q$. -/
  | evenOrthogonalMinus (m : ℕ)
  /-- Disconnected dyadic smooth fiber $\mathbb{Z}/2\mathbb{Z} \times \mathrm{Sp}_{2m}$. -/
  | etaleSymplecticProduct (m : ℕ)
  deriving DecidableEq, Repr

namespace ReductiveSpecialFiber

/-- Algebraic dimension over $\mathbb{F}_q$ of `ReductiveSpecialFiber`. -/
def dim : ReductiveSpecialFiber → ℕ
  | .unitary n => n ^ 2
  | .symplectic m => m * (2 * m + 1)
  | .oddOrthogonal m => m * (2 * m + 1)
  | .evenOrthogonalPlus m => m * (2 * m - 1)
  | .evenOrthogonalMinus m => m * (2 * m - 1)
  | .etaleSymplecticProduct m => m * (2 * m + 1)

end ReductiveSpecialFiber

/-- Cardinality $|\mathrm{U}_n(\mathbb{F}_q)| = q^{n(n-1)/2} \prod_{i=1}^n (q^i - (-1)^i)$. -/
def finiteUnitaryCard (q n : ℕ) : ℕ :=
  q ^ (n * (n - 1) / 2) *
    ∏ i ∈ Finset.Icc 1 n, (if Odd i then q ^ i + 1 else q ^ i - 1)

/-- Definitional unfolding of `finiteUnitaryCard`. -/
theorem finiteUnitaryCard_def (q n : ℕ) :
    finiteUnitaryCard q n =
      q ^ (n * (n - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 n, (if Odd i then q ^ i + 1 else q ^ i - 1) :=
  rfl

/-- At rank $0$, `finiteUnitaryCard q 0 = 1`. -/
@[scoped simp]
theorem finiteUnitaryCard_zero (q : ℕ) :
    finiteUnitaryCard q 0 = 1 := by
  simp [finiteUnitaryCard]

/-- Cardinality $|\mathrm{Sp}_{2m}(\mathbb{F}_q)| = q^{m^2} \prod_{i=1}^m (q^{2i} - 1)$. -/
def finiteSymplecticCard (q m : ℕ) : ℕ :=
  q ^ (m ^ 2) * ∏ i ∈ Finset.Icc 1 m, (q ^ (2 * i) - 1)

/-- Definitional unfolding of `finiteSymplecticCard`. -/
theorem finiteSymplecticCard_def (q m : ℕ) :
    finiteSymplecticCard q m =
      q ^ (m ^ 2) * ∏ i ∈ Finset.Icc 1 m, (q ^ (2 * i) - 1) :=
  rfl

/-- At rank $0$, `finiteSymplecticCard q 0 = 1`. -/
@[scoped simp]
theorem finiteSymplecticCard_zero (q : ℕ) :
    finiteSymplecticCard q 0 = 1 := by
  simp [finiteSymplecticCard]

/-- Cardinality $|\mathrm{O}_{2m+1}(\mathbb{F}_q)| = 2 q^{m^2} \prod_{i=1}^m (q^{2i} - 1)$. -/
def finiteOddOrthogonalCard (q m : ℕ) : ℕ :=
  2 * finiteSymplecticCard q m

/-- Definitional unfolding of `finiteOddOrthogonalCard`. -/
theorem finiteOddOrthogonalCard_def (q m : ℕ) :
    finiteOddOrthogonalCard q m = 2 * finiteSymplecticCard q m :=
  rfl

/-- Cardinality $|\mathrm{O}_{2m}^+(\mathbb{F}_q)| = 2 q^{m(m-1)} (q^m - 1)
\prod_{i=1}^{m-1} (q^{2i} - 1)$ for $m \ge 1$ (and $1$ at $m = 0$). -/
def finiteEvenOrthogonalPlusCard (q m : ℕ) : ℕ :=
  if m = 0 then 1
  else 2 * q ^ (m * (m - 1)) * (q ^ m - 1) * ∏ i ∈ Finset.Icc 1 (m - 1), (q ^ (2 * i) - 1)

/-- Definitional unfolding of `finiteEvenOrthogonalPlusCard`. -/
theorem finiteEvenOrthogonalPlusCard_def (q m : ℕ) :
    finiteEvenOrthogonalPlusCard q m =
      if m = 0 then 1
      else 2 * q ^ (m * (m - 1)) * (q ^ m - 1) *
        ∏ i ∈ Finset.Icc 1 (m - 1), (q ^ (2 * i) - 1) :=
  rfl

/-- Cardinality $|\mathrm{O}_{2m}^-(\mathbb{F}_q)| = 2 q^{m(m-1)} (q^m + 1)
\prod_{i=1}^{m-1} (q^{2i} - 1)$ for $m \ge 1$ (and $2$ at $m = 0$). -/
def finiteEvenOrthogonalMinusCard (q m : ℕ) : ℕ :=
  if m = 0 then 2
  else 2 * q ^ (m * (m - 1)) * (q ^ m + 1) * ∏ i ∈ Finset.Icc 1 (m - 1), (q ^ (2 * i) - 1)

/-- Definitional unfolding of `finiteEvenOrthogonalMinusCard`. -/
theorem finiteEvenOrthogonalMinusCard_def (q m : ℕ) :
    finiteEvenOrthogonalMinusCard q m =
      if m = 0 then 2
      else 2 * q ^ (m * (m - 1)) * (q ^ m + 1) *
        ∏ i ∈ Finset.Icc 1 (m - 1), (q ^ (2 * i) - 1) :=
  rfl

namespace ReductiveSpecialFiber

/-- Point count $|\mathcal{R}(\mathbb{F}_q)|$ of `ReductiveSpecialFiber` over $\mathbb{F}_q$. -/
def card (q : ℕ) : ReductiveSpecialFiber → ℕ
  | .unitary n => finiteUnitaryCard q n
  | .symplectic m => finiteSymplecticCard q m
  | .oddOrthogonal m => finiteOddOrthogonalCard q m
  | .evenOrthogonalPlus m => finiteEvenOrthogonalPlusCard q m
  | .evenOrthogonalMinus m => finiteEvenOrthogonalMinusCard q m
  | .etaleSymplecticProduct m => 2 * finiteSymplecticCard q m

end ReductiveSpecialFiber

private lemma tri_add_eq (n : ℕ) :
    n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2 := by
      have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
    exact hk

/-- Inductive recurrence $|\mathrm{U}_{n+1}(\mathbb{F}_q)| =
q^n (q^{n+1} - (-1)^{n+1}) |\mathrm{U}_n(\mathbb{F}_q)|$. -/
theorem finiteUnitaryCard_succ (q n : ℕ) :
    finiteUnitaryCard q (n + 1) =
      q ^ n * (if Odd (n + 1) then q ^ (n + 1) + 1 else q ^ (n + 1) - 1) *
        finiteUnitaryCard q n := by
  rw [finiteUnitaryCard, finiteUnitaryCard]
  have hicc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
    simp
  rw [hicc, Finset.prod_insert hnotmem]
  have hexp : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
    simpa using (tri_add_eq n).symm
  rw [hexp, pow_add]
  ring

/-- Closed form $|\mathrm{U}_1(\mathbb{F}_q)| = q + 1$. -/
theorem finiteUnitaryCard_one (q : ℕ) :
    finiteUnitaryCard q 1 = q + 1 := by
  rw [finiteUnitaryCard_succ, finiteUnitaryCard_zero]
  have hodd : Odd 1 := ⟨0, rfl⟩
  simp [hodd]

/-- Closed form $|\mathrm{U}_2(\mathbb{F}_q)| = q (q + 1) (q^2 - 1)$. -/
theorem finiteUnitaryCard_two (q : ℕ) :
    finiteUnitaryCard q 2 = q * (q + 1) * (q ^ 2 - 1) := by
  rw [finiteUnitaryCard_succ, finiteUnitaryCard_one]
  have hno : ¬ Odd 2 := by decide
  simp only [hno, ↓reduceIte, pow_one]
  ring

/-- Closed form $|\mathrm{U}_3(\mathbb{F}_q)| = q^3 (q + 1) (q^2 - 1) (q^3 + 1)$. -/
theorem finiteUnitaryCard_three (q : ℕ) :
    finiteUnitaryCard q 3 = q ^ 3 * (q + 1) * (q ^ 2 - 1) * (q ^ 3 + 1) := by
  rw [finiteUnitaryCard_succ, finiteUnitaryCard_two]
  have hodd : Odd 3 := ⟨1, by ring⟩
  simp only [hodd, ↓reduceIte]
  ring

/-- Strict positivity $|\mathrm{U}_n(\mathbb{F}_q)| > 0$ for all $q \ge 2$ and
$n \in \mathbb{N}$. -/
theorem finiteUnitaryCard_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    0 < finiteUnitaryCard q n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [finiteUnitaryCard_succ]
    have hqpos : 0 < q ^ k := pow_pos (by omega) k
    have hfac : 0 < (if Odd (k + 1) then q ^ (k + 1) + 1 else q ^ (k + 1) - 1) := by
      have h2 : 2 ≤ q ^ (k + 1) := by
        calc
          2 ≤ q ^ 1 := by simpa using hq
          _ ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      split_ifs
      · omega
      · omega
    exact Nat.mul_pos (Nat.mul_pos hqpos hfac) ih

/-- Inductive recurrence $|\mathrm{Sp}_{2(m+1)}(\mathbb{F}_q)| =
q^{2m+1} (q^{2m+2} - 1) |\mathrm{Sp}_{2m}(\mathbb{F}_q)|$. -/
theorem finiteSymplecticCard_succ (q m : ℕ) :
    finiteSymplecticCard q (m + 1) =
      q ^ (2 * m + 1) * (q ^ (2 * (m + 1)) - 1) * finiteSymplecticCard q m := by
  rw [finiteSymplecticCard, finiteSymplecticCard]
  have hicc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
    simp
  rw [hicc, Finset.prod_insert hnotmem]
  have hexp : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
  rw [hexp, pow_add]
  ring

/-- Closed form $|\mathrm{Sp}_2(\mathbb{F}_q)| = q (q^2 - 1)$. -/
theorem finiteSymplecticCard_one (q : ℕ) :
    finiteSymplecticCard q 1 = q * (q ^ 2 - 1) := by
  rw [finiteSymplecticCard_succ, finiteSymplecticCard_zero]
  ring

/-- Strict positivity $|\mathrm{Sp}_{2m}(\mathbb{F}_q)| > 0$ for all $q \ge 2$. -/
theorem finiteSymplecticCard_pos {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    0 < finiteSymplecticCard q m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [finiteSymplecticCard_succ]
    have hqpos : 0 < q ^ (2 * k + 1) := pow_pos (by omega) (2 * k + 1)
    have h2 : 2 ≤ q ^ (2 * (k + 1)) := by
      calc
        2 ≤ q ^ 1 := by simpa using hq
        _ ≤ q ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_pos (Nat.mul_pos hqpos (by omega)) ih

/-- Langlands-dual order relation $|\mathrm{O}_{2m+1}(\mathbb{F}_q)| =
2 |\mathrm{Sp}_{2m}(\mathbb{F}_q)|$. -/
theorem finiteOddOrthogonalCard_eq_two_mul_symplectic (q m : ℕ) :
    finiteOddOrthogonalCard q m = 2 * finiteSymplecticCard q m :=
  rfl

/-- A Bruhat–Tits / Gan–Yu smooth parahoric Hermitian lattice over a local quadratic extension
`baseRing` of rank `rank`, carrying its special-fiber reductive quotient `specialFiber` of
dimension at most `rank ^ 2`. -/
structure ParahoricLattice where
  /-- Underlying local quadratic extension ring invariants $(q, e, t)$. -/
  baseRing : LocalQuadRing
  /-- Hermitian lattice rank $n$ over $\mathfrak{o}_E$. -/
  rank : ℕ
  /-- Maximal reductive (plus étale component) quotient $\overline{\mathcal{G}}^{\mathrm{red}}$. -/
  specialFiber : ReductiveSpecialFiber
  /-- Smooth special fiber $\overline{\mathcal{G}}$ has $\dim \overline{\mathcal{G}}^{\mathrm{red}}
  \le \dim \mathrm{U}(n) = n^2$. -/
  reductiveDim_le_ambientDim : specialFiber.dim ≤ rank ^ 2

/-- Inert hyperspecial parahoric lattice of rank $n$, with reductive fiber $\mathrm{U}_n$. -/
def inertHyperspecialLattice (L : LocalQuadRing) (n : ℕ) : ParahoricLattice where
  baseRing := L
  rank := n
  specialFiber := .unitary n
  reductiveDim_le_ambientDim := le_rfl

/-- Odd-rank ramified self-dual parahoric lattice of rank $2m + 1$, with special-fiber reductive
quotient $\mathrm{O}_{2m+1}$. -/
def ramifiedOddSelfDualLattice (L : LocalQuadRing) (m : ℕ) : ParahoricLattice where
  baseRing := L
  rank := 2 * m + 1
  specialFiber := .oddOrthogonal m
  reductiveDim_le_ambientDim := by
    simp only [ReductiveSpecialFiber.dim]
    nlinarith

/-- Split even-rank ramified self-dual parahoric lattice of rank $2m$, with special-fiber
reductive quotient $\mathrm{O}_{2m}^+$. -/
def ramifiedSplitSelfDualLattice (L : LocalQuadRing) (m : ℕ) : ParahoricLattice where
  baseRing := L
  rank := 2 * m
  specialFiber := .evenOrthogonalPlus m
  reductiveDim_le_ambientDim := by
    simp only [ReductiveSpecialFiber.dim]
    cases m with
    | zero => simp
    | succ k =>
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub]
      nlinarith

/-- Even-rank $\mathfrak{P}_E$-modular parahoric lattice of rank $2m$, with special-fiber
reductive quotient $\mathrm{Sp}_{2m}$. -/
def ramifiedModularSymplecticLattice (L : LocalQuadRing) (m : ℕ) : ParahoricLattice where
  baseRing := L
  rank := 2 * m
  specialFiber := .symplectic m
  reductiveDim_le_ambientDim := by
    simp only [ReductiveSpecialFiber.dim]
    cases m with
    | zero => simp
    | succ k => nlinarith

/-- Dyadic wildly ramified odd-rank smooth Gan–Yu lattice of rank $2m + 1$, with special-fiber
quotient $\mathbb{Z}/2\mathbb{Z} \times \mathrm{Sp}_{2m}$. -/
def dyadicOddRankSmoothLattice (L : LocalQuadRing) (m : ℕ) : ParahoricLattice where
  baseRing := L
  rank := 2 * m + 1
  specialFiber := .etaleSymplecticProduct m
  reductiveDim_le_ambientDim := by
    simp only [ReductiveSpecialFiber.dim]
    nlinarith

namespace ParahoricLattice

/-- Dimension $r = \dim \overline{\mathcal{G}}^{\mathrm{red}}$ of the reductive quotient. -/
def reductiveDim (P : ParahoricLattice) : ℕ :=
  P.specialFiber.dim

/-- Dimension $u = n^2 - r$ of the split unipotent radical $R_u(\overline{\mathcal{G}})$. -/
def unipotentDim (P : ParahoricLattice) : ℕ :=
  P.rank ^ 2 - P.specialFiber.dim

/-- Cardinality $|\overline{\mathcal{G}}^{\mathrm{red}}(\mathbb{F}_q)|$ of the reductive
quotient. -/
def reductiveCard (P : ParahoricLattice) : ℕ :=
  P.specialFiber.card P.baseRing.resCard

/-- Total $\mathbb{F}_q$-point count $|\overline{\mathcal{G}}(\mathbb{F}_q)| =
|\overline{\mathcal{G}}^{\mathrm{red}}(\mathbb{F}_q)| \cdot q^{n^2 - r}$ of the smooth parahoric
special fiber. -/
def specialFiberCard (P : ParahoricLattice) : ℕ :=
  P.reductiveCard * P.baseRing.resCard ^ P.unipotentDim

/-- Exact cancellation of the split unipotent radical $R_u(\overline{\mathcal{G}})$ in the
normalized special-fiber point density $|\overline{\mathcal{G}}(\mathbb{F}_q)| / q^{n^2} =
|\overline{\mathcal{G}}^{\mathrm{red}}(\mathbb{F}_q)| / q^r$. -/
theorem specialFiberCard_div_pow_eq (P : ParahoricLattice) :
    (P.specialFiberCard : ℚ) / (P.baseRing.resCard : ℚ) ^ (P.rank ^ 2) =
      (P.reductiveCard : ℚ) / (P.baseRing.resCard : ℚ) ^ P.reductiveDim := by
  have h2 : 2 ≤ P.baseRing.resCard := P.baseRing.two_le_resCard
  have hq0 : (P.baseRing.resCard : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : P.baseRing.resCard ≠ 0)
  have hle : P.specialFiber.dim ≤ P.rank ^ 2 := P.reductiveDim_le_ambientDim
  have hexp : P.rank ^ 2 = P.reductiveDim + P.unipotentDim := by
    rw [reductiveDim, unipotentDim]
    omega
  rw [specialFiberCard, Nat.cast_mul, Nat.cast_pow, hexp, pow_add]
  exact mul_div_mul_right (P.reductiveCard : ℚ) ((P.baseRing.resCard : ℚ) ^ P.reductiveDim)
    (pow_ne_zero P.unipotentDim hq0)

end ParahoricLattice

/-- Exact Bruhat–Tits parahoric volume ratio $(q^m + 1) / 2$ comparing the $\mathfrak{P}_E$-modular
symplectic lattice $L_1$ ($[L_0 : L_1] = q^m$) against the split self-dual orthogonal lattice
$L_0$ in even rank $2m$ ($m \ge 1$). -/
theorem parahoricModularToSelfDualRatio_eq {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ((q : ℚ) ^ m *
        ((finiteSymplecticCard q m : ℚ) / (q : ℚ) ^ (m * (2 * m + 1)))) /
      ((finiteEvenOrthogonalPlusCard q m : ℚ) / (q : ℚ) ^ (m * (2 * m - 1))) =
      ((q : ℚ) ^ m + 1) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
  have hqm1_nat : 1 ≤ q ^ (k + 1) := by
    calc
      1 ≤ q ^ 1 := by simpa using (by omega : 1 ≤ q)
      _ ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hq2m1_nat : 1 ≤ q ^ (2 * (k + 1)) := by
    calc
      1 ≤ q ^ (k + 1) := hqm1_nat
      _ ≤ q ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1) := by
    apply Finset.prod_pos
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hqi : 2 ≤ q ^ (2 * i) := by
      calc
        2 ≤ q ^ 1 := by simpa using hq
        _ ≤ q ^ (2 * i) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hprod_ne : ((∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hprod_pos.ne'
  have hqm_ne : (q : ℚ) ^ (k + 1) - 1 ≠ 0 := by
    have hgt : (1 : ℚ) < (q : ℚ) ^ (k + 1) := by
      have h2 : 2 ≤ q ^ (k + 1) := by
        calc
          2 ≤ q ^ 1 := by simpa using hq
          _ ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast (by omega : 1 < q ^ (k + 1))
    linarith
  have hsp : (finiteSymplecticCard q (k + 1) : ℚ) =
      (q : ℚ) ^ ((k + 1) ^ 2) * (((q : ℚ) ^ (k + 1) - 1) * ((q : ℚ) ^ (k + 1) + 1)) *
        ((∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1) : ℕ) : ℚ) := by
    rw [finiteSymplecticCard_succ, finiteSymplecticCard]
    push_cast [hq2m1_nat]
    have hpow2 : (q : ℚ) ^ (2 * (k + 1)) = ((q : ℚ) ^ (k + 1)) ^ 2 := by ring
    rw [hpow2]
    have hexp : k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 := by ring
    rw [← hexp, pow_add]
    ring
  have horth : (finiteEvenOrthogonalPlusCard q (k + 1) : ℚ) =
      2 * (q : ℚ) ^ ((k + 1) * k) * ((q : ℚ) ^ (k + 1) - 1) *
        ((∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1) : ℕ) : ℚ) := by
    rw [finiteEvenOrthogonalPlusCard]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast [hqm1_nat]
    ring
  rw [hsp, horth]
  have hd1 : (k + 1) * (2 * (k + 1) - 1) = 2 * k ^ 2 + 3 * k + 1 := by
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub]
    ring
  have hd2 : (k + 1) * (2 * (k + 1) + 1) = 2 * k ^ 2 + 5 * k + 3 := by ring
  have hd3 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  have hd4 : (k + 1) * k = k ^ 2 + k := by ring
  rw [hd1, hd2, hd3, hd4]
  field_simp [hq_ne, hprod_ne, hqm_ne]
  ring

end ParahoricSpecialFibers

/-! ### 5. Explicit Finite-Ring Matrix Unitary Groups and Dyadic Sharpness Counterexamples -/

section FiniteMatrixCounterexamples

private def quadNormOneFinset (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (a b : R) : Finset (R × R) :=
  Finset.univ.filter fun p ↦ p.1 * p.1 + b * p.1 * p.2 - a * p.2 * p.2 = 1

private lemma star_mul_self_eq_one_iff {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {a b : R} (z : QuadraticAlgebra R a b) :
    star z * z = 1 ↔ (z.re, z.im) ∈ quadNormOneFinset R a b := by
  rw [QuadraticAlgebra.ext_iff, quadNormOneFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one]
  constructor
  · intro h
    have h1 := h.1
    linear_combination h1
  · intro h
    refine ⟨?_, ?_⟩
    · linear_combination h
    · ring

private def unitMatrixFinOne {R : Type*} [CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b) (hz : star z * z = 1) :
    Matrix.GeneralLinearGroup (Fin 1) (QuadraticAlgebra R a b) where
  val := Matrix.of fun _ _ ↦ z
  inv := Matrix.of fun _ _ ↦ star z
  val_inv := by
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm z (star z), hz]
  inv_val := by
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, hz]

private def quadUnitaryFinOneEquiv {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (a b : R) :
    quadUnitarySubgroup a b (identityGram (Fin 1) R a b) ≃ ↥(quadNormOneFinset R a b) where
  toFun u :=
    let m : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra R a b) := u.1
    ⟨((m 0 0).re, (m 0 0).im), by
      have hu : mᴴ * identityGram (Fin 1) R a b * m = identityGram (Fin 1) R a b := u.2
      rw [identityGram_def, mul_one] at hu
      have h00 := congrFun (congrFun hu 0) 0
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
      exact (star_mul_self_eq_one_iff (m 0 0)).mp h00⟩
  invFun p :=
    let z : QuadraticAlgebra R a b := ⟨p.1.1, p.1.2⟩
    have hz : star z * z = 1 := (star_mul_self_eq_one_iff z).mpr p.2
    ⟨unitMatrixFinOne z hz, by
      rw [mem_quadUnitarySubgroup_iff, identityGram_def, mul_one]
      apply Matrix.ext
      intro i j
      fin_cases i
      fin_cases j
      simp only [unitMatrixFinOne, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq]
      exact hz⟩
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    simp [unitMatrixFinOne]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · rfl

private lemma card_quadUnitary_fin_one_eq_filter {R : Type*} [CommRing R] [Fintype R]
    [DecidableEq R] (a b : R) :
    Nat.card (quadUnitarySubgroup a b (identityGram (Fin 1) R a b)) =
      (Finset.univ.filter fun p : R × R ↦
        p.1 * p.1 + b * p.1 * p.2 - a * p.2 * p.2 = 1).card := by
  rw [Nat.card_congr (quadUnitaryFinOneEquiv a b)]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- Over the characteristic-$2$ Artin–Schreier inert extension $A_{\mathbb{Z}/2\mathbb{Z}, 1, 1}
\simeq \mathbb{F}_4$, the genuine matrix unitary group has cardinality $3 = |\mathrm{U}_1(
\mathbb{F}_2)|$. -/
theorem card_quadUnitary_inert_zmodTwo :
    Nat.card (quadUnitarySubgroup (1 : ZMod 2) 1 (identityGram (Fin 1) (ZMod 2) 1 1)) = 3 ∧
      finiteUnitaryCard 2 1 = 3 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  refine ⟨by decide, ?_⟩
  rw [finiteUnitaryCard_one]

/-- Over the odd inert extension $A_{\mathbb{Z}/3\mathbb{Z}, -1, 0} \simeq \mathbb{F}_9$, the
genuine matrix unitary group has cardinality $4 = |\mathrm{U}_1(\mathbb{F}_3)|$. -/
theorem card_quadUnitary_inert_zmodThree :
    Nat.card (quadUnitarySubgroup (-1 : ZMod 3) 0 (identityGram (Fin 1) (ZMod 3) (-1) 0)) = 4 ∧
      finiteUnitaryCard 3 1 = 4 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  refine ⟨by decide, ?_⟩
  rw [finiteUnitaryCard_one]

/-- Over the tamely ramified odd ring $A_{\mathbb{Z}/3\mathbb{Z}, 3, 0}$ ($\mathbb{Z}_3[\sqrt{3}]
\bmod 3$), $|\mathrm{U}_1| = 6$. -/
theorem card_quadUnitary_oddRam_zmodThree :
    Nat.card (quadUnitarySubgroup (3 : ZMod 3) 0 (identityGram (Fin 1) (ZMod 3) 3 0)) = 6 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  decide

/-- Over the tamely ramified odd level-$2$ ring $A_{\mathbb{Z}/9\mathbb{Z}, 3, 0}$
($\mathbb{Z}_3[\sqrt{3}] \bmod 9$), $|\mathrm{U}_1| = 18$. -/
theorem card_quadUnitary_oddRam_zmodNine :
    Nat.card (quadUnitarySubgroup (3 : ZMod 9) 0 (identityGram (Fin 1) (ZMod 9) 3 0)) = 18 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  decide

/-- In odd tame ramification ($\mathbb{Z}_3[\sqrt{3}]$), the normalized congruence density
$|\mathrm{U}_1(\bmod 3^k)| / 3^k = 2$ stabilizes immediately at level $k = 1$. -/
theorem oddRam_zmod_normalized_stabilizes :
    (Nat.card (quadUnitarySubgroup (3 : ZMod 3) 0
        (identityGram (Fin 1) (ZMod 3) 3 0)) : ℚ) / 3 = 2 ∧
      (Nat.card (quadUnitarySubgroup (3 : ZMod 9) 0
        (identityGram (Fin 1) (ZMod 9) 3 0)) : ℚ) / 9 = 2 := by
  rw [card_quadUnitary_oddRam_zmodThree, card_quadUnitary_oddRam_zmodNine]
  norm_num

/-- Level-$1$ naive reduction mod $2$ for Type-II dyadic $\mathbb{Z}_2[1 + i]$ ($a = -2, b = 2$,
$t = 2$) gives $|\mathrm{U}_1(\bmod 2)| = 2$. -/
theorem card_quadUnitary_dyadicGaussian_modTwo :
    Nat.card (quadUnitarySubgroup (-2 : ZMod 2) 2
      (identityGram (Fin 1) (ZMod 2) (-2) 2)) = 2 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  decide

/-- Level-$2$ congruence reduction mod $4$ for Type-II dyadic $\mathbb{Z}_2[1 + i]$ gives
$|\mathrm{U}_1(\bmod 4)| = 8$. -/
theorem card_quadUnitary_dyadicGaussian_modFour :
    Nat.card (quadUnitarySubgroup (-2 : ZMod 4) 2
      (identityGram (Fin 1) (ZMod 4) (-2) 2)) = 8 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  decide

/-- Level-$3$ congruence reduction mod $8$ for Type-II dyadic $\mathbb{Z}_2[1 + i]$ gives
$|\mathrm{U}_1(\bmod 8)| = 16$. -/
theorem card_quadUnitary_dyadicGaussian_modEight :
    Nat.card (quadUnitarySubgroup (-2 : ZMod 8) 2
      (identityGram (Fin 1) (ZMod 8) (-2) 2)) = 16 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  decide

/-- Dyadic non-smoothness counterexample for $\mathbb{Z}_2[1 + i]$ ($t = 2$): naive schematic
reduction modulo $2$ yields density $2 / 2 = 1$, strictly failing to match the Hensel-stabilized
smooth Gan–Yu density $8 / 4 = 16 / 8 = 2$. -/
theorem dyadicGaussian_naive_modTwo_counterexample :
    (Nat.card (quadUnitarySubgroup (-2 : ZMod 2) 2
        (identityGram (Fin 1) (ZMod 2) (-2) 2)) : ℚ) / 2 = 1 ∧
      (Nat.card (quadUnitarySubgroup (-2 : ZMod 4) 2
        (identityGram (Fin 1) (ZMod 4) (-2) 2)) : ℚ) / 4 = 2 ∧
      (Nat.card (quadUnitarySubgroup (-2 : ZMod 8) 2
        (identityGram (Fin 1) (ZMod 8) (-2) 2)) : ℚ) / 8 = 2 ∧
      (Nat.card (quadUnitarySubgroup (-2 : ZMod 2) 2
          (identityGram (Fin 1) (ZMod 2) (-2) 2)) : ℚ) / 2 ≠
        (Nat.card (quadUnitarySubgroup (-2 : ZMod 4) 2
          (identityGram (Fin 1) (ZMod 4) (-2) 2)) : ℚ) / 4 := by
  rw [card_quadUnitary_dyadicGaussian_modTwo, card_quadUnitary_dyadicGaussian_modFour,
    card_quadUnitary_dyadicGaussian_modEight]
  norm_num

/-- Level-$1$ naive reduction mod $2$ for Type-I wild dyadic $\mathbb{Z}_2[\sqrt{2}]$
($a = 2, b = 0$, $t = 3$) gives $|\mathrm{U}_1(\bmod 2)| = 2$. -/
theorem card_quadUnitary_dyadicRootTwo_modTwo :
    Nat.card (quadUnitarySubgroup (2 : ZMod 2) 0
      (identityGram (Fin 1) (ZMod 2) 2 0)) = 2 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  decide

/-- Level-$2$ congruence reduction mod $4$ for Type-I wild dyadic $\mathbb{Z}_2[\sqrt{2}]$
($t = 3$) still gives only $|\mathrm{U}_1(\bmod 4)| = 4$. -/
theorem card_quadUnitary_dyadicRootTwo_modFour :
    Nat.card (quadUnitarySubgroup (2 : ZMod 4) 0
      (identityGram (Fin 1) (ZMod 4) 2 0)) = 4 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  decide

/-- Level-$3$ congruence reduction mod $8$ ($k = t = 3$) for Type-I wild dyadic
$\mathbb{Z}_2[\sqrt{2}]$ jumps to $|\mathrm{U}_1(\bmod 8)| = 16$. -/
theorem card_quadUnitary_dyadicRootTwo_modEight :
    Nat.card (quadUnitarySubgroup (2 : ZMod 8) 0
      (identityGram (Fin 1) (ZMod 8) 2 0)) = 16 := by
  rw [card_quadUnitary_fin_one_eq_filter]
  decide

/-- Delayed dyadic stabilization counterexample for $\mathbb{Z}_2[\sqrt{2}]$ ($t = 3$): BOTH
level $k = 1$ ($2 / 2 = 1$) and level $k = 2$ ($4 / 4 = 1$) strictly disagree with the true
smooth Gan–Yu density $16 / 8 = 2$ reached at congruence depth $k = t = 3$. -/
theorem dyadicRootTwo_delayed_stabilization_counterexample :
    (Nat.card (quadUnitarySubgroup (2 : ZMod 2) 0
        (identityGram (Fin 1) (ZMod 2) 2 0)) : ℚ) / 2 = 1 ∧
      (Nat.card (quadUnitarySubgroup (2 : ZMod 4) 0
        (identityGram (Fin 1) (ZMod 4) 2 0)) : ℚ) / 4 = 1 ∧
      (Nat.card (quadUnitarySubgroup (2 : ZMod 8) 0
        (identityGram (Fin 1) (ZMod 8) 2 0)) : ℚ) / 8 = 2 ∧
      (Nat.card (quadUnitarySubgroup (2 : ZMod 4) 0
          (identityGram (Fin 1) (ZMod 4) 2 0)) : ℚ) / 4 ≠
        (Nat.card (quadUnitarySubgroup (2 : ZMod 8) 0
          (identityGram (Fin 1) (ZMod 8) 2 0)) : ℚ) / 8 := by
  rw [card_quadUnitary_dyadicRootTwo_modTwo, card_quadUnitary_dyadicRootTwo_modFour,
    card_quadUnitary_dyadicRootTwo_modEight]
  norm_num

end FiniteMatrixCounterexamples

end HermitianLattice
