/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito.OrdinaryHidaComparison
public import PaperLib.NumberTheory.FontaineTheory.KisinFiniteHeight
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiModule
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneFactor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Ordinary Crystalline Filtered $\varphi$-Modules, Breuil–Kisin Models, and Saito Compatibility

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
the non-ordinary / finite-slope crystalline ($p \nmid N$, $k \ge 2$, $v_p(a_p(f)) > 0$) local
$p$-adic Hodge and Weil–Deligne representation structure of a cuspidal newform
$f \in S_k^{\mathrm{new}}(\Gamma_1(N))$:

1. **Strongly divisible lattice & Fontaine–Laffaille range**: explicit rank-$2$ strongly divisible
   lattice `crystallineStronglyDivisibleLattice` (`StronglyDivisibleLattice p 2`) with companion
   Frobenius $\varphi_f = \begin{pmatrix} a_p & -\chi_p p^{k-1} \\ 1 & 0 \end{pmatrix}$,
   characteristic polynomial $X^2 - a_p X + \chi_p p^{k-1}$, Mazur endpoint equality
   $t_N(L) = k - 1 = t_H(L)$, and `InFontaineLaffailleRange p` whenever $2 \le k \le p - 1$.
2. **Strict positive-slope bounds, Hodge–Frobenius transversality, weak admissibility, and local
   irreducibility**: over any valued field $(K, v)$ with $v(p) = e > 0$, $v(\chi_p) = 0$, and
   $v(a_p) > 0$ (covering both finite positive slope $0 < v(a_p) < \infty$ and supersingular
   $a_p = 0$), every root $\alpha \in K$ of $X^2 - a_p X + \chi_p p^{k-1}$ satisfies
   $0 < v(\alpha) < e(k - 1)$. Consequently:
   - for any weakly admissible filtered $\varphi$-module with these invariants,
     $\mathrm{Fil}^{k-1} \cap D_{\mathrm{cris}}^{\varphi = \alpha} = 0$;
   - the canonical filtered $\varphi$-module $D_{\mathrm{cris}}(f)$ is weakly admissible and
     strictly irreducible in $\mathbf{MF}^{\varphi, \mathrm{wa}}$ (every proper nonzero
     $\varphi$-stable line satisfies $e \cdot t_H(W) = 0 < v(\alpha) = t_N(W)$ strictly);
   - when $a_p = 0$, $e = 1$, and $k$ is even, $\varphi_f$ has no eigenvalues in $K$ at all.
3. **Breuil–Kisin finite-height realization**: explicit height-$(k - 1)$ rank-$2$ Breuil–Kisin
   module `crystallineKisinModule` (`FontaineTheory.KisinFiniteHeight.KisinModule`) over any
   commutative ring $S$ with Frobenius $\varphi_S$ and Eisenstein element $E \in S$, whose
   reduction $E \mapsto p$ recovers the crystalline Frobenius $\varphi_f$.
4. **Saito local–global compatibility**: unramified zero-monodromy Weil–Deligne representation
   `crystallineWDRep` (`WDRep`) attached to $D_{\mathrm{cris}}(f)$, proving zero Artin conductor
   (`wdArtinConductor = 0`), full inertia-monodromy invariance, matching with
   `HeckeFrobCharpol.IsSaitoCompatible`, and non-exceptional Bloch–Kato $H^1_f$ duality across
   critical twists.

## Main definitions

* `crystallineUnitMatrix`, `crystallineStronglyDivisibleLattice`, `crystallineFrobMat`
* `crystallineKisinModule`
* `crystallineWDRep`, `crystallineSaitoFrobOperator`

## Main results

* `crystallineStronglyDivisibleLattice_invariants`: trace, determinant, characteristic polynomial,
  and Mazur endpoint equality $t_N = k - 1 = t_H$.
* `nonOrdinary_eigenvalue_strict_slope_bounds`: strict slope bounds $0 < v(\alpha) < e(k - 1)$
  for every Frobenius root when $v(a_p) > 0$.
* `nonOrdinary_hodge_eigenspace_disjoint_of_weaklyAdmissible`: basis-independent proof that
  $\mathrm{Fil}^{k-1} \cap D_{\mathrm{cris}}^{\varphi = \alpha} = 0$ for every weakly admissible
  non-ordinary filtered $\varphi$-module.
* `nonOrdinary_weaklyAdmissible_and_irreducible`: weak admissibility, transversality, and absence
  of weakly admissible rank-$1$ subobjects for $D_{\mathrm{cris}}(f)$.
* `crystallineKisinModule_specialization_and_injective`: Breuil–Kisin finite-height admissibility
  and $E \mapsto p$ specialization.
* `saito_local_global_compatibility_good`: Saito local–global compatibility with `WDRep`, zero
  Artin conductor, and reverse Hecke Euler polynomial.

## References

* J.-M. Fontaine and G. Laffaille, *Construction de représentations $p$-adiques*, Ann. Sci. ÉNS
  **15** (1982), 547–608.
* P. Colmez and J.-M. Fontaine, *Construction des représentations $p$-adiques semi-stables*,
  Invent. Math. **140** (2000), 1–43.
* M. Kisin, *Crystalline representations and $F$-crystals*, Algebraic Geometry and Number Theory,
  Progr. Math. **253**, Birkhäuser (2006), 459–496.
* T. Saito, *Modular forms and $p$-adic Hodge theory*, Invent. Math. **129** (1997), 607–620,
  Theorem 1.
* A. J. Scholl, *Motives for modular forms*, Invent. Math. **100** (1990), 419–430, Theorem 1.2.4.
-/

public section

noncomputable section

namespace NumberTheory.EulerSystems.HeckeFrobCharpol

/-- Pure algebraic data for a rank-two crystalline Frobenius operator attached to a cuspidal
modular eigenform of conductor $N$ and Hodge shift $w = k - 1$ at a good prime $p$. -/
structure SaitoFrobOperator (K : Type*) where
  /-- Good unramified rational prime $p \nmid N$. -/
  goodPrime : ℕ
  /-- Tame modular conductor level $N \ge 1$. -/
  conductorMod : ℕ
  /-- Positive Hodge-Tate filtration shift $w = k - 1$. -/
  hodgeShift : ℕ
  /-- Good-prime Hecke eigenvalue $a_p(f) \in K$. -/
  heckeEigenval : K
  /-- Good-prime Nebentypus character value $\varepsilon_f(p) \in K$. -/
  nebentypusVal : K
  /-- Explicit $2 \times 2$ crystalline Frobenius matrix $\varphi$ on $D_{\mathrm{cris}}(V_f^*)$. -/
  frobEndo : Matrix (Fin 2) (Fin 2) K

/-- The reverse characteristic polynomial $\det(I_2 - X \varphi)$ of a $2 \times 2$ matrix over a
commutative ring. -/
@[expose] noncomputable def reverseCharPoly {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) : Polynomial R :=
  Matrix.det ((1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) -
    (Polynomial.X : Polynomial R) • A.map Polynomial.C)

/-- The local Hecke Euler polynomial $1 - a_p X + \varepsilon_p p^w X^2$ attached to a Saito
Frobenius operator. -/
@[expose] noncomputable def heckeEulerPoly {R : Type*} [CommRing R]
    (F : SaitoFrobOperator R) : Polynomial R :=
  1 - Polynomial.C F.heckeEigenval * Polynomial.X +
    Polynomial.C (F.nebentypusVal * (F.goodPrime : R) ^ F.hodgeShift) * Polynomial.X ^ 2

/-- Saito's trace and determinant compatibility between a rank-two crystalline Frobenius matrix
and the local Hecke data $(a_p, \varepsilon_p, p^w)$ at positive Hodge shift $w \ge 1$. -/
@[expose] def IsSaitoCompatible {R : Type*} [CommRing R] (F : SaitoFrobOperator R) : Prop :=
  1 ≤ F.hodgeShift ∧
    Matrix.trace F.frobEndo = F.heckeEigenval ∧
    Matrix.det F.frobEndo = F.nebentypusVal * (F.goodPrime : R) ^ F.hodgeShift

/-- Unconditional $2 \times 2$ determinant expansion of `reverseCharPoly` in terms of matrix
trace and determinant over any commutative ring. -/
theorem reverseCharPoly_eq_trace_det {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    reverseCharPoly A = 1 - Polynomial.C (Matrix.trace A) * Polynomial.X +
      Polynomial.C (Matrix.det A) * Polynomial.X ^ 2 := by
  rw [reverseCharPoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [map_add, map_sub, map_mul]
  ring

end NumberTheory.EulerSystems.HeckeFrobCharpol

open Matrix Polynomial
open PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open FontaineTheory.KisinFiniteHeight
open NumberTheory.EulerSystems.HeckeFrobCharpol
open PadicHodge.FontaineDualExponential

namespace PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito

/-! ### 1. Companion Crystalline Frobenius, Strongly Divisible Lattice, and FL Range -/

section CompanionCrystal

/-- Companion unit divided-Frobenius matrix
$U_{\mathrm{cris}} = \begin{pmatrix} a_p & -\chi_p \\ 1 & 0 \end{pmatrix}$ over any commutative
ring $R$. -/
@[expose] def crystallineUnitMatrix {R : Type*} [CommRing R] (a_p χ_p : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a_p, -χ_p], ![1, 0]]

/-- Companion crystalline Frobenius matrix
$\varphi_{\mathrm{cris}} = \begin{pmatrix} a_p & -\chi_p p^{k-1} \\ 1 & 0 \end{pmatrix}$
over any commutative ring $R$. -/
@[expose] def crystallineFrobMat {R : Type*} [CommRing R] (k : ℕ) (p_val a_p χ_p : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a_p, -χ_p * p_val ^ (k - 1)], ![1, 0]]

/-- Determinant of `crystallineUnitMatrix a_p χ_p` equals $\chi_p$. -/
@[simp] theorem det_crystallineUnitMatrix {R : Type*} [CommRing R] (a_p χ_p : R) :
    (crystallineUnitMatrix a_p χ_p).det = χ_p := by
  simp [crystallineUnitMatrix, Matrix.det_fin_two]

/-- Trace, determinant, and characteristic polynomial of `crystallineFrobMat`. -/
theorem crystallineFrobMat_invariants {R : Type*} [CommRing R] (k : ℕ) (p_val a_p χ_p : R) :
    let φ := crystallineFrobMat k p_val a_p χ_p
    φ.trace = a_p ∧
      φ.det = χ_p * p_val ^ (k - 1) ∧
      φ.charpoly = X ^ 2 - C a_p * X + C (χ_p * p_val ^ (k - 1)) := by
  intro φ
  have htr : φ.trace = a_p := by simp [φ, crystallineFrobMat, Matrix.trace_fin_two]
  have hdet : φ.det = χ_p * p_val ^ (k - 1) := by
    simp [φ, crystallineFrobMat, Matrix.det_fin_two]
  have hcp : φ.charpoly = X ^ 2 - C a_p * X + C (χ_p * p_val ^ (k - 1)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, φ, crystallineFrobMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, map_zero,
      map_one, map_neg, map_mul, map_pow, sub_zero, zero_sub]
    ring
  exact ⟨htr, hdet, hcp⟩

/-- Rank-$2$ strongly divisible filtered $\varphi$-lattice (`StronglyDivisibleLattice p 2`) for
any good-prime newform ($p \nmid N$, $k \ge 2$, $a_p \in \mathbb{Z}_p$,
$\chi_p \in \mathbb{Z}_p^\times$), valid for ALL slopes $v_p(a_p) \ge 0$ (both ordinary and
non-ordinary / supersingular). -/
@[expose] def crystallineStronglyDivisibleLattice {p : ℕ} [Fact p.Prime] (k : ℕ)
    (a_p χ_p : ℤ_[p]) (hχ : IsUnit χ_p) : StronglyDivisibleLattice p 2 where
  weights := ![0, k - 1]
  weights_mono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  unitMatrix := crystallineUnitMatrix a_p χ_p
  isUnit_det := by rw [det_crystallineUnitMatrix]; exact hχ

/-- The Frobenius matrix of `crystallineStronglyDivisibleLattice` coincides with
`crystallineFrobMat k (p : ℤ_[p]) a_p χ_p`. -/
@[simp] theorem crystallineStronglyDivisibleLattice_frobMatrix {p : ℕ} [Fact p.Prime] (k : ℕ)
    (a_p χ_p : ℤ_[p]) (hχ : IsUnit χ_p) :
    (crystallineStronglyDivisibleLattice k a_p χ_p hχ).frobMatrix =
      crystallineFrobMat k (p : ℤ_[p]) a_p χ_p := by
  apply Matrix.ext; intro i j
  change (crystallineUnitMatrix a_p χ_p *
    Matrix.diagonal (fun m : Fin 2 ↦ (p : ℤ_[p]) ^ ((![0, k - 1] : Fin 2 → ℕ) m))) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [crystallineUnitMatrix, crystallineFrobMat, Matrix.mul_diagonal]

/-- Characteristic polynomial and exact Mazur Hodge–Newton endpoint equality
$t_N(L) = v_p(\det \varphi) = k - 1 = t_H(L)$ for `crystallineStronglyDivisibleLattice`. -/
theorem crystallineStronglyDivisibleLattice_invariants {p : ℕ} [Fact p.Prime] (k : ℕ)
    (a_p χ_p : ℤ_[p]) (hχ : IsUnit χ_p) :
    let L := crystallineStronglyDivisibleLattice k a_p χ_p hχ
    L.frobMatrix.trace = a_p ∧
      L.frobMatrix.det = χ_p * (p : ℤ_[p]) ^ (k - 1) ∧
      L.frobMatrix.charpoly = goodOrdinaryHeckePoly k a_p χ_p ∧
      L.frobMatrix.det.valuation = k - 1 := by
  intro L
  have hmat := crystallineStronglyDivisibleLattice_frobMatrix k a_p χ_p hχ
  have hinv := crystallineFrobMat_invariants k (p : ℤ_[p]) a_p χ_p
  have hmazur : L.frobMatrix.det.valuation = k - 1 := by
    rw [L.valuation_det_eq_hodgeNumber, hodgePolygon_self]
    simp [L, crystallineStronglyDivisibleLattice, Fin.sum_univ_two]
  rw [← hmat] at hinv
  exact ⟨hinv.1, hinv.2.1, hinv.2.2, hmazur⟩

/-- In the classical Fontaine–Laffaille weight range $2 \le k \le p - 1$ (so $k - 1 \le p - 2$),
the Hodge filtration `ordinaryHodgeFiltration K k` satisfies `InFontaineLaffailleRange p`. -/
theorem crystalline_inFontaineLaffailleRange (K : Type*) [Field K] {p k : ℕ}
    (hk : 2 ≤ k) (hkp : k ≤ p - 1) :
    (ordinaryHodgeFiltration K k).InFontaineLaffailleRange p := by
  have hp2 : 2 ≤ p := by omega
  rw [DecreasingFiltration.inFontaineLaffailleRange_iff_hasWeightBounds _ hp2]
  exact coordWeightFiltration_hasWeightBounds K _ (by omega) fun j ↦ by
    fin_cases j <;> simp <;> omega

end CompanionCrystal

/-! ### 2. Non-Ordinary Strict Slope Bounds, Transversality, Weak Admissibility & Irreducibility -/

section NonOrdinaryWeakAdmissibility

variable {K : Type*} [Field K]

private theorem addVal_pow_nat (v : AddValuation K (WithTop ℤ)) {e : ℕ} (n : ℕ) {p_val : K}
    (hvp : v p_val = ((e : ℤ) : WithTop ℤ)) :
    v (p_val ^ n) = (((e * n : ℕ) : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp [v.map_one]
  | succ m ih =>
    rw [pow_succ, v.map_mul, ih, hvp, ← WithTop.coe_add]
    exact congrArg WithTop.some (by push_cast; ring)

/-- **Strict Non-Ordinary Slope Bounds**: over any field $K$ with additive valuation
$v : K \to \mathbb{Z} \cup \{\infty\}$, positive ramification normalization $v(p) = e > 0$,
unit Nebentypus $v(\chi_p) = 0$, weight $k \ge 2$, and positive Hecke slope $v(a_p) > 0$
(including supersingular $a_p = 0$), every root $\alpha \in K$ of
$X^2 - a_p X + \chi_p p^{k-1} = 0$ satisfies $\alpha \neq 0$, $\beta := a_p - \alpha \neq 0$,
$0 < v(\alpha) < e(k - 1)$, $0 < v(\beta) < e(k - 1)$, and $v(\alpha) + v(\beta) = e(k - 1)$. -/
theorem nonOrdinary_eigenvalue_strict_slope_bounds
    (v : AddValuation K (WithTop ℤ)) {e k : ℕ} (he : 0 < e) (hk : 2 ≤ k)
    {p_val χ_p a_p α : K}
    (hvp : v p_val = ((e : ℤ) : WithTop ℤ))
    (hvχ : v χ_p = ((0 : ℤ) : WithTop ℤ))
    (hva : ((0 : ℤ) : WithTop ℤ) < v a_p)
    (hroot : α ^ 2 - a_p * α + χ_p * p_val ^ (k - 1) = 0) :
    let β := a_p - α
    α ≠ 0 ∧ β ≠ 0 ∧
      ((0 : ℤ) : WithTop ℤ) < v α ∧
      v α < (((e * (k - 1) : ℕ) : ℤ) : WithTop ℤ) ∧
      ((0 : ℤ) : WithTop ℤ) < v β ∧
      v β < (((e * (k - 1) : ℕ) : ℤ) : WithTop ℤ) ∧
      v α + v β = (((e * (k - 1) : ℕ) : ℤ) : WithTop ℤ) := by
  intro β
  have hprod : α * β = χ_p * p_val ^ (k - 1) := by
    dsimp only [β]; linear_combination -hroot
  have hvp_pow : v (p_val ^ (k - 1)) = (((e * (k - 1) : ℕ) : ℤ) : WithTop ℤ) :=
    addVal_pow_nat v (k - 1) hvp
  have hv_prod : v α + v β = (((e * (k - 1) : ℕ) : ℤ) : WithTop ℤ) := by
    rw [← v.map_mul, hprod, v.map_mul, hvχ, hvp_pow, ← WithTop.coe_add, zero_add]
  have hα_ne_top : v α ≠ ⊤ := fun htop ↦ by
    rw [htop, WithTop.top_add] at hv_prod
    exact WithTop.top_ne_coe hv_prod
  have hβ_ne_top : v β ≠ ⊤ := fun htop ↦ by
    rw [htop, WithTop.add_top] at hv_prod
    exact WithTop.top_ne_coe hv_prod
  have hα_ne : α ≠ 0 := fun h0 ↦ hα_ne_top (by rw [h0, v.map_zero])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hβ_ne_top (by rw [h0, v.map_zero])
  obtain ⟨nα, hnα⟩ := WithTop.ne_top_iff_exists.mp hα_ne_top
  obtain ⟨nβ, hnβ⟩ := WithTop.ne_top_iff_exists.mp hβ_ne_top
  have hsum_int : nα + nβ = ((e * (k - 1) : ℕ) : ℤ) := by
    rw [← hnα, ← hnβ, ← WithTop.coe_add] at hv_prod
    exact WithTop.coe_injective hv_prod
  have hek_pos : (0 : ℤ) < ((e * (k - 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_pos he (by omega : 0 < k - 1)
  have hnα_pos : 0 < nα := by
    by_contra hle
    push Not at hle
    have hnβ_pos : ((0 : ℤ) : WithTop ℤ) < v β := by
      rw [← hnβ]; exact WithTop.coe_lt_coe.mpr (by omega)
    have hα_eq : α = a_p + (-β) := by dsimp only [β]; ring
    have hmin : min (v a_p) (v β) ≤ v α := by
      rw [hα_eq, ← v.map_neg β]; exact v.map_add a_p (-β)
    have hpos : ((0 : ℤ) : WithTop ℤ) < v α := lt_of_lt_of_le (lt_min hva hnβ_pos) hmin
    rw [← hnα] at hpos
    exact absurd (WithTop.coe_lt_coe.mp hpos) (by omega)
  have hnβ_pos : 0 < nβ := by
    by_contra hle
    push Not at hle
    have hnα_pos' : ((0 : ℤ) : WithTop ℤ) < v α := by
      rw [← hnα]; exact WithTop.coe_lt_coe.mpr hnα_pos
    have hmin : min (v a_p) (v α) ≤ v β := by
      change min (v a_p) (v α) ≤ v (a_p - α)
      rw [sub_eq_add_neg, ← v.map_neg α]; exact v.map_add a_p (-α)
    have hpos : ((0 : ℤ) : WithTop ℤ) < v β := lt_of_lt_of_le (lt_min hva hnα_pos') hmin
    rw [← hnβ] at hpos
    exact absurd (WithTop.coe_lt_coe.mp hpos) (by omega)
  refine ⟨hα_ne, hβ_ne, ?_, ?_, ?_, ?_, hv_prod⟩
  · rw [← hnα]; exact WithTop.coe_lt_coe.mpr hnα_pos
  · rw [← hnα]; exact WithTop.coe_lt_coe.mpr (by omega)
  · rw [← hnβ]; exact WithTop.coe_lt_coe.mpr hnβ_pos
  · rw [← hnβ]; exact WithTop.coe_lt_coe.mpr (by omega)

/-- **Basis-Independent Hodge–Frobenius Transversality (`Fil^{k-1} ∩ D_cris^{φ=α} = 0`)**:
for ANY $2$-dimensional Frobenius operator $\varphi \in M_2(K)$ with $\mathrm{tr}(\varphi) = a_p$,
$\det(\varphi) = \chi_p p^{k-1}$, and $v(a_p) > 0$, and ANY $1$-dimensional Hodge line $H \le K^2$:
if $D$ is weakly admissible (meaning $e \cdot t_H(W) \le v(\mu)$ on every $1$-dimensional
$\varphi$-stable line $W$ with eigenvalue $\mu$), then $H \cap \ker(\varphi - \alpha I_2) = \bot$
for every $\alpha \in K$. -/
theorem nonOrdinary_hodge_eigenspace_disjoint_of_weaklyAdmissible
    (v : AddValuation K (WithTop ℤ)) {e k : ℕ} (he : 0 < e) (hk : 2 ≤ k)
    {p_val χ_p a_p : K}
    (hvp : v p_val = ((e : ℤ) : WithTop ℤ))
    (hvχ : v χ_p = ((0 : ℤ) : WithTop ℤ))
    (hva : ((0 : ℤ) : WithTop ℤ) < v a_p)
    (φ : Matrix (Fin 2) (Fin 2) K)
    (htr : φ.trace = a_p) (hdet : φ.det = χ_p * p_val ^ (k - 1))
    {H : Submodule K (Fin 2 → K)} (hH : Module.finrank K H = 1)
    (hwa : ∀ (W : Submodule K (Fin 2 → K)) (μ : K),
      Module.finrank K W = 1 →
      (∀ x ∈ W, φ.mulVec x = μ • x) →
      (((e : ℤ) * twoStepSubspaceHodge k H W : ℤ) : WithTop ℤ) ≤ v μ)
    (α : K) :
    H ⊓ LinearMap.ker (Matrix.toLin' φ - α • LinearMap.id) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  have hxH : x ∈ H := hx.1
  have hxeig : φ.mulVec x = α • x := by
    have hker : (Matrix.toLin' φ - α • (LinearMap.id : (Fin 2 → K) →ₗ[K] (Fin 2 → K))) x = 0 :=
      LinearMap.mem_ker.mp hx.2
    exact sub_eq_zero.mp hker
  have hroot : α ^ 2 - a_p * α + χ_p * p_val ^ (k - 1) = 0 := by
    have hch : φ ^ 2 - a_p • φ + (χ_p * p_val ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
      rw [← htr, ← hdet]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
        ring
    have hact : (φ ^ 2 - a_p • φ +
        (χ_p * p_val ^ (k - 1)) • (1 : Matrix (Fin 2) (Fin 2) K)).mulVec x = 0 := by
      rw [hch, Matrix.zero_mulVec]
    have hφ2 : (φ ^ 2).mulVec x = (α ^ 2) • x := by
      rw [sq, ← Matrix.mulVec_mulVec, hxeig, Matrix.mulVec_smul, hxeig, smul_smul, sq]
    have hcomb : (α ^ 2 - a_p * α + χ_p * p_val ^ (k - 1)) • x = 0 := by
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hφ2, hxeig, smul_smul] at hact
      simpa [sub_smul, add_smul] using hact
    exact (smul_eq_zero.mp hcomb).resolve_right hx0
  have hH_eig : ∀ y ∈ H, φ.mulVec y = α • y := fun y hy ↦ by
    have hsp : Submodule.span K {x} = H :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxH))
        ((finrank_span_singleton hx0).trans hH.symm)
    rw [← hsp, Submodule.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, hxeig, smul_comm]
  have hle := hwa H α hH hH_eig
  rw [twoStepSubspaceHodge_of_finrank_one hH hH, ite_eq_left rfl] at hle
  have hlt := (nonOrdinary_eigenvalue_strict_slope_bounds v he hk hvp hvχ hva hroot).2.2.2.1
  have hcast : ((e : ℤ) * ((k : ℤ) - 1)) = ((e * (k - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hcast] at hle
  exact not_lt_of_ge hle hlt

/-- **Direct Explicit Transversality on `crystallineFrobMat`**: over ANY field $K$ with
$\chi_p \neq 0$ and $p_{\mathrm{val}} \neq 0$, `standardHodgeLine K` meets every eigenspace
$\ker(\varphi_{\mathrm{cris}} - \alpha I_2)$ trivially ($\mathrm{Fil}^{k-1} \cap
D_{\mathrm{cris}}^{\varphi = \alpha} = 0$). -/
theorem crystallineFrobMat_hodge_eigenspace_disjoint {k : ℕ} {p_val a_p χ_p : K}
    (hp : p_val ≠ 0) (hχ : χ_p ≠ 0) (α : K) :
    standardHodgeLine K ⊓
      LinearMap.ker (Matrix.toLin' (crystallineFrobMat k p_val a_p χ_p) -
        α • LinearMap.id) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hx0 : x 0 = 0 := mem_standardHodgeLine_iff.mp hx.1
  have hxeig : (crystallineFrobMat k p_val a_p χ_p).mulVec x = α • x :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  have h0 : a_p * x 0 + (-χ_p * p_val ^ (k - 1)) * x 1 = α * x 0 := by
    simpa [crystallineFrobMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxeig 0
  rw [hx0, mul_zero, zero_add, mul_zero] at h0
  have hcoeff_ne : -χ_p * p_val ^ (k - 1) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hχ) (pow_ne_zero _ hp)
  have hx1 : x 1 = 0 := (mul_eq_zero.mp h0).resolve_left hcoeff_ne
  funext i; fin_cases i
  · exact hx0
  · exact hx1

/-- **Non-Ordinary Weak Admissibility & Local Irreducibility Theorem**: for any valued field
$(K, v)$ with $v(p) = e > 0$, $v(\chi_p) = 0$, weight $k \ge 2$, and positive Hecke slope
$v(a_p) > 0$:
1. Endpoint equality: $t_N(K^2) = v(\det \varphi_{\mathrm{cris}}) = e(k - 1) = e \cdot t_H(K^2)$;
2. Strict Newton–Hodge inequality on every rank-$1$ $\varphi_{\mathrm{cris}}$-stable subspace:
   for EVERY $1$-dimensional $\varphi_{\mathrm{cris}}$-stable line $W \le K^2$ with eigenvalue
   $\alpha \in K$, $W \neq \mathrm{standardHodgeLine}\,K$, $t_H(W) = 0$, and
   $$e \cdot t_H(W) = 0 < v(\alpha) = t_N(W)$$
   **strictly**! Hence $D_{\mathrm{cris}}(f)$ is weakly admissible and locally **irreducible**
   in the category $\mathbf{MF}_K^{\varphi, \mathrm{wa}}$ (admitting no weakly admissible rank-$1$
   subobject). -/
theorem nonOrdinary_weaklyAdmissible_and_irreducible
    (v : AddValuation K (WithTop ℤ)) {e k : ℕ} (he : 0 < e) (hk : 2 ≤ k)
    {p_val χ_p a_p : K}
    (hvp : v p_val = ((e : ℤ) : WithTop ℤ))
    (hvχ : v χ_p = ((0 : ℤ) : WithTop ℤ))
    (hva : ((0 : ℤ) : WithTop ℤ) < v a_p) :
    let φ := crystallineFrobMat k p_val a_p χ_p
    let H := standardHodgeLine K
    v φ.det = (((e * (k - 1) : ℕ) : ℤ) : WithTop ℤ) ∧
      (e : ℤ) * twoStepSubspaceHodge k H ⊤ = ((e * (k - 1) : ℕ) : ℤ) ∧
      (∀ α : K, H ⊓ LinearMap.ker (Matrix.toLin' φ - α • LinearMap.id) = ⊥) ∧
      (∀ (W : Submodule K (Fin 2 → K)) (α : K),
        Module.finrank K W = 1 →
        (∀ x ∈ W, φ.mulVec x = α • x) →
        W ≠ H ∧
          twoStepSubspaceHodge k H W = 0 ∧
          (((e : ℤ) * twoStepSubspaceHodge k H W : ℤ) : WithTop ℤ) < v α) := by
  intro φ H
  have hp_ne : p_val ≠ 0 := fun h0 ↦ WithTop.top_ne_coe (by rw [← hvp, h0, v.map_zero])
  have hχ_ne : χ_p ≠ 0 := fun h0 ↦ WithTop.top_ne_coe (by rw [← hvχ, h0, v.map_zero])
  have hvp_pow : v (p_val ^ (k - 1)) = (((e * (k - 1) : ℕ) : ℤ) : WithTop ℤ) :=
    addVal_pow_nat v (k - 1) hvp
  have hdet : v φ.det = (((e * (k - 1) : ℕ) : ℤ) : WithTop ℤ) := by
    rw [(crystallineFrobMat_invariants k p_val a_p χ_p).2.1, v.map_mul, hvχ, hvp_pow,
      ← WithTop.coe_add, zero_add]
  have htop : (e : ℤ) * twoStepSubspaceHodge k H ⊤ = ((e * (k - 1) : ℕ) : ℤ) := by
    rw [twoStepSubspaceHodge_top (finrank_standardHodgeLine K), Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hdisj : ∀ α : K, H ⊓ LinearMap.ker (Matrix.toLin' φ - α • LinearMap.id) = ⊥ :=
    crystallineFrobMat_hodge_eigenspace_disjoint hp_ne hχ_ne
  refine ⟨hdet, htop, hdisj, fun W α hW heig ↦ ?_⟩
  have hWne : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hW; omega
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hxeig : φ.mulVec x = α • x := heig x hxW
  have hW_ne_H : W ≠ H := fun hEq ↦ by
    have hxmem : x ∈ H ⊓ LinearMap.ker (Matrix.toLin' φ - α • LinearMap.id) :=
      ⟨hEq ▸ hxW, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hxeig)⟩
    rw [hdisj α, Submodule.mem_bot] at hxmem
    exact hx0 hxmem
  have hH_W : twoStepSubspaceHodge k H W = 0 := by
    rw [twoStepSubspaceHodge_of_finrank_one (finrank_standardHodgeLine K) hW, ite_eq_right hW_ne_H]
  have hroot : α ^ 2 - a_p * α + χ_p * p_val ^ (k - 1) = 0 := by
    have h0 : a_p * x 0 + (-χ_p * p_val ^ (k - 1)) * x 1 = α * x 0 := by
      simpa [φ, crystallineFrobMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hxeig 0
    have h1 : x 0 = α * x 1 := by
      simpa [φ, crystallineFrobMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hxeig 1
    have hx1_ne : x 1 ≠ 0 := fun hz ↦ by
      rw [hz, mul_zero] at h1
      refine hx0 (funext fun i ↦ ?_)
      fin_cases i
      · exact h1
      · exact hz
    have hmul : (α ^ 2 - a_p * α + χ_p * p_val ^ (k - 1)) * x 1 = 0 := by
      rw [h1] at h0; linear_combination -h0
    exact (mul_eq_zero.mp hmul).resolve_right hx1_ne
  have hpos := (nonOrdinary_eigenvalue_strict_slope_bounds v he hk hvp hvχ hva hroot).2.2.1
  refine ⟨hW_ne_H, hH_W, ?_⟩
  rw [hH_W, mul_zero]
  exact hpos

/-- **Absolute Unramified Irreducibility at Even Weight ($a_p = 0$)**: when $a_p = 0$, $v(p) = 1$,
$v(\chi_p) = 0$, and $k$ is even (so $k - 1$ is odd), `crystallineFrobMat` has **no** eigenvalues
in $K$ at all, hence $D_{\mathrm{cris}}(f)$ has no proper nonzero $\varphi$-stable subspaces
over $K$. -/
theorem supersingular_evenWeight_no_eigenvalue
    (v : AddValuation K (WithTop ℤ)) {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {p_val χ_p : K}
    (hvp : v p_val = ((1 : ℤ) : WithTop ℤ))
    (hvχ : v χ_p = ((0 : ℤ) : WithTop ℤ)) (α : K) :
    α ^ 2 + χ_p * p_val ^ (k - 1) ≠ 0 := by
  intro hroot
  have hva : ((0 : ℤ) : WithTop ℤ) < v (0 : K) := by rw [v.map_zero]; exact WithTop.coe_lt_top 0
  have hroot' : α ^ 2 - (0 : K) * α + χ_p * p_val ^ (k - 1) = 0 := by simpa using hroot
  have hbd := nonOrdinary_eigenvalue_strict_slope_bounds v Nat.one_pos hk hvp hvχ hva hroot'
  have hβ_eq : (0 : K) - α = -α := zero_sub α
  have hv_sum : v α + v α = (((k - 1 : ℕ) : ℤ) : WithTop ℤ) := by
    have h := hbd.2.2.2.2.2.2
    rw [hβ_eq, v.map_neg, one_mul] at h
    exact h
  have hα_ne_top : v α ≠ ⊤ := fun htop ↦ by
    rw [htop, WithTop.top_add] at hv_sum; exact WithTop.top_ne_coe hv_sum
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hα_ne_top
  rw [← hn, ← WithTop.coe_add] at hv_sum
  have h2n : n + n = ((k - 1 : ℕ) : ℤ) := WithTop.coe_injective hv_sum
  rcases heven with ⟨m, rfl⟩
  omega

end NonOrdinaryWeakAdmissibility

/-! ### 3. Breuil–Kisin Finite-Height Module Realization -/

section BreuilKisinRealization

/-- Explicit rank-$2$, height-$(k - 1)$ Breuil–Kisin module
(`FontaineTheory.KisinFiniteHeight.KisinModule`) attached to $(a_p, \chi_p)$ over any commutative
ring $S$ with Frobenius endomorphism $\varphi_S$ and Eisenstein element $E \in S$:
$$A = \begin{pmatrix} a_p & -\chi_p E^{k-1} \\ 1 & 0 \end{pmatrix}, \qquad
  B = \begin{pmatrix} 0 & E^{k-1} \\ -\chi_p^{-1} & \chi_p^{-1} a_p \end{pmatrix}, \qquad
  AB = BA = E^{k-1} I_2.$$ -/
@[expose] def crystallineKisinModule {S : Type*} [CommRing S] (φS : S →+* S) (E : S)
    (k : ℕ) (a_p : S) (χ_p : Sˣ) : KisinModule S φS E 2 (k - 1) where
  frobMatrix := Matrix.of ![![a_p, -(χ_p : S) * E ^ (k - 1)], ![1, 0]]
  verschiebungMatrix := Matrix.of ![![0, E ^ (k - 1)], ![-(χ_p⁻¹ : Sˣ), (χ_p⁻¹ : Sˣ) * a_p]]
  frob_mul_verschiebung := by
    have hχ : (χ_p : S) * (χ_p⁻¹ : Sˣ) = 1 := Units.mul_inv χ_p
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    · linear_combination E ^ (k - 1) * hχ
    · linear_combination -(a_p * E ^ (k - 1)) * hχ
    · ring
    · ring
  verschiebung_mul_frob := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Breuil–Kisin Finite-Height Admissibility & Specialization Theorem**: for any commutative
ring $S$, Frobenius $\varphi_S$, regular Eisenstein element $E \in S$, weight $k$, $a_p \in S$,
and unit $\chi_p \in S^\times$:
1. $\mathrm{tr}(A) = a_p$ and $\det(A) = \chi_p E^{k-1}$;
2. the linearized Frobenius $1 \otimes \varphi_M$ is injective (`KisinModule.linFrob_injective`);
3. under any ring homomorphism $\mathrm{ev}_0 : S \to+* R$ sending $E \mapsto p_R$, $A$
   specializes identically to `crystallineFrobMat k p_R (ev_0 a_p) (ev_0 χ_p)`. -/
theorem crystallineKisinModule_specialization_and_injective {S R : Type*} [CommRing S] [CommRing R]
    (φS : S →+* S) {E : S} (hE : IsRegular E) (k : ℕ) (a_p : S) (χ_p : Sˣ)
    (ev₀ : S →+* R) {p_R : R} (hevE : ev₀ E = p_R) :
    let M := crystallineKisinModule φS E k a_p χ_p
    M.frobMatrix.trace = a_p ∧
      M.frobMatrix.det = (χ_p : S) * E ^ (k - 1) ∧
      Function.Injective M.linFrob ∧
      M.frobMatrix.map ev₀ = crystallineFrobMat k p_R (ev₀ a_p) (ev₀ χ_p) := by
  intro M
  have htr : M.frobMatrix.trace = a_p := by
    simp [M, crystallineKisinModule, Matrix.trace_fin_two]
  have hdet : M.frobMatrix.det = (χ_p : S) * E ^ (k - 1) := by
    simp [M, crystallineKisinModule, Matrix.det_fin_two]
  have hspec : M.frobMatrix.map ev₀ = crystallineFrobMat k p_R (ev₀ a_p) (ev₀ χ_p) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, crystallineKisinModule, crystallineFrobMat, hevE]
  exact ⟨htr, hdet, M.linFrob_injective hE, hspec⟩

end BreuilKisinRealization

/-! ### 4. Saito Local–Global Compatibility (`WeilDeligneRep` & `HeckeFrobCharpol`) -/

section SaitoLocalGlobal

variable {K W : Type*} [Field K] [Group W]

/-- Invertible linear automorphism of $K^2$ given by `crystallineFrobMat k p_val a_p χ_p`
whenever $p_{\mathrm{val}} \neq 0$ and $\chi_p \neq 0$. -/
@[expose] def crystallineFrobEquiv (k : ℕ) {p_val a_p χ_p : K}
    (hp : p_val ≠ 0) (hχ : χ_p ≠ 0) : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
  let φ := crystallineFrobMat k p_val a_p χ_p
  have hunit : IsUnit φ.det := by
    rw [(crystallineFrobMat_invariants k p_val a_p χ_p).2.1]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hχ (pow_ne_zero _ hp))
  { toLinearMap := Matrix.toLin' φ
    invFun := Matrix.toLin' φ⁻¹
    left_inv := fun v ↦ by
      change (φ⁻¹).mulVec (φ.mulVec v) = v
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul φ hunit, Matrix.one_mulVec]
    right_inv := fun v ↦ by
      change φ.mulVec ((φ⁻¹).mulVec v) = v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv φ hunit, Matrix.one_mulVec] }

/-- The unramified zero-monodromy Weil–Deligne representation (`WDRep K ν (Fin 2 → K)`) attached
to the crystalline Frobenius $\varphi_{\mathrm{cris}}$ via the Frobenius degree character
$\deg : W \to^* \mathrm{Multiplicative}\,\mathbb{Z}$. -/
@[expose] def crystallineWDRep (ν : W →* Kˣ) (deg : W →* Multiplicative ℤ)
    (k : ℕ) {p_val a_p χ_p : K} (hp : p_val ≠ 0) (hχ : χ_p ≠ 0) :
    WDRep K ν (Fin 2 → K) where
  rho :=
    let e := crystallineFrobEquiv k (a_p := a_p) hp hχ
    let zpowHom : Multiplicative ℤ →* ((Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) :=
      { toFun := fun n ↦ e ^ (Multiplicative.toAdd n)
        map_one' := by simp
        map_mul' := fun m n ↦ by simp [zpow_add] }
    zpowHom.comp deg
  monodromy := 0
  comm_monodromy := fun _ ↦ by simp
  nilpotent_monodromy := IsNilpotent.zero

/-- `SaitoFrobOperator K` attached to `crystallineFrobMat` at good prime $p \nmid N$ and weight
$k \ge 2$. -/
@[expose] def crystallineSaitoFrobOperator (p N k : ℕ) (a_p χ_p : K) : SaitoFrobOperator K where
  goodPrime := p
  conductorMod := N
  hodgeShift := k - 1
  heckeEigenval := a_p
  nebentypusVal := χ_p
  frobEndo := crystallineFrobMat k (p : K) a_p χ_p

/-- **Saito Local–Global Compatibility Theorem (Good Reduction, All Slopes $v_p(a_p) \ge 0$)**:
for any good prime $p$ (`(p : K) ≠ 0`), level $N$, weight $k \ge 2$, Hecke eigenvalue $a_p \in K$,
nonzero Nebentypus $\chi_p \in K^\times$, Weil group $W$ with normal inertia subgroup
$I \trianglelefteq W$, Frobenius degree homomorphism
$\deg : W \to^* \mathrm{Multiplicative}\,\mathbb{Z}$ vanishing on $I$, and Frobenius lift
$\mathrm{frob} \in W$ with $\deg(\mathrm{frob}) = 1$:
1. `crystallineWDRep` is unramified on $I$ with $N = 0$, $V^{I, N = 0} = \top$, and zero
   Weil–Deligne Artin conductor `R.wdArtinConductor F = 0` for every ramification filtration $F$;
2. `R.rho frob` acts on $K^2$ by `crystallineFrobMat k (p : K) a_p χ_p`;
3. `crystallineSaitoFrobOperator p N k a_p χ_p` satisfies `IsSaitoCompatible` with reverse
   characteristic polynomial
   $\det(I_2 - X \varphi_{\mathrm{cris}}) = 1 - a_p X + \chi_p p^{k-1} X^2$. -/
theorem saito_local_global_compatibility_good (ν : W →* Kˣ) (I : Subgroup W)
    (F : RamificationFiltration I) (deg : W →* Multiplicative ℤ) (hI : ∀ σ ∈ I, deg σ = 1)
    {frob : W} (hfrob : deg frob = Multiplicative.ofAdd (1 : ℤ))
    {p N k : ℕ} (hk : 2 ≤ k) (hp : (p : K) ≠ 0) {a_p χ_p : K} (hχ : χ_p ≠ 0) :
    let R := crystallineWDRep ν deg k (a_p := a_p) hp hχ
    let S := crystallineSaitoFrobOperator p N k a_p χ_p
    (∀ σ ∈ I, R.rho σ = 1) ∧
      R.monodromy = 0 ∧
      R.inertiaMonodromyFixed I = ⊤ ∧
      R.wdArtinConductor F = 0 ∧
      (∀ v : Fin 2 → K, R.rho frob v = (crystallineFrobMat k (p : K) a_p χ_p).mulVec v) ∧
      IsSaitoCompatible S ∧
      reverseCharPoly S.frobEndo = heckeEulerPoly S := by
  intro R S
  have hunr : ∀ σ ∈ I, R.rho σ = 1 := fun σ hσ ↦ by
    change (crystallineFrobEquiv k (a_p := a_p) hp hχ) ^ (Multiplicative.toAdd (deg σ)) = 1
    rw [hI σ hσ, toAdd_one, zpow_zero]
  have hN0 : R.monodromy = 0 := rfl
  have hinv_top : R.inertiaMonodromyFixed I = ⊤ := by
    ext v
    simp only [WDRep.mem_inertiaMonodromyFixed, Submodule.mem_top, iff_true]
    exact ⟨fun σ hσ ↦ by rw [hunr σ hσ]; rfl, by simp [hN0]⟩
  have hcond : R.wdArtinConductor F = 0 :=
    (R.wdArtinConductor_eq_zero_iff F).mpr ⟨hunr, hN0⟩
  have hfrob_act : ∀ v : Fin 2 → K,
      R.rho frob v = (crystallineFrobMat k (p : K) a_p χ_p).mulVec v := fun v ↦ by
    change ((crystallineFrobEquiv k (a_p := a_p) hp hχ) ^ (Multiplicative.toAdd (deg frob))) v = _
    rw [hfrob, toAdd_ofAdd, zpow_one]; rfl
  have hfinv := crystallineFrobMat_invariants k (p : K) a_p χ_p
  have hsaito : IsSaitoCompatible S := ⟨by dsimp [S, crystallineSaitoFrobOperator]; omega,
    hfinv.1, hfinv.2.1⟩
  have hrev : reverseCharPoly S.frobEndo = heckeEulerPoly S := by
    rw [reverseCharPoly_eq_trace_det, hsaito.2.1, hsaito.2.2]; rfl
  exact ⟨hunr, hN0, hinv_top, hcond, hfrob_act, hsaito, hrev⟩

/-- Determinant identity for the twisted crystalline Euler operator
$I_2 - s \cdot \varphi_{\mathrm{cris}}$:
$\det(I_2 - s \varphi_{\mathrm{cris}}) = 1 - a_p s + \chi_p p^{k-1} s^2$. -/
@[simp] theorem det_one_sub_smul_crystallineFrobMat (k : ℕ) (p_val a_p χ_p s : K) :
    (1 - s • crystallineFrobMat k p_val a_p χ_p).det =
      1 - a_p * s + χ_p * p_val ^ (k - 1) * s ^ 2 := by
  simp only [crystallineFrobMat, Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, ↓reduceIte, Fin.isValue]
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [h01, h10, ↓reduceIte]
  ring

/-- **Non-Ordinary Bloch–Kato Duality & Dual Exponential Isomorphism**: for any twist pair
$(s, s^*)$ with $1 - a_p s + \chi_p p^{k-1} s^2 \neq 0$ and
$1 - a_p^* s^* + \chi_p^* p^{k-1} (s^*)^2 \neq 0$, the twisted crystalline Frobenius matrices
satisfy full Bloch–Kato $H^1_f$ duality with $H^1_e = H^1_f = H^1_g$ (dimension $1$), exact
Tate orthogonality $H^1_f(V)^\perp = H^1_f(V^*(1))$, and bijective dual exponential. -/
theorem nonOrdinary_blochKato_duality_of_euler_ne_zero {k : ℕ}
    (p_val a_p χ_p s a_pDual χ_pDual sDual : K)
    (heul : 1 - a_p * s + χ_p * p_val ^ (k - 1) * s ^ 2 ≠ 0)
    (heulDual : 1 - a_pDual * sDual + χ_pDual * p_val ^ (k - 1) * sDual ^ 2 ≠ 0) :
    let φ := s • crystallineFrobMat k p_val a_p χ_p
    let φDual := sDual • crystallineFrobMat k p_val a_pDual χ_pDual
    have hdet : (1 - φ).det ≠ 0 := by
      rw [det_one_sub_smul_crystallineFrobMat]; exact heul
    have hdetDual : (1 - φDual).det ≠ 0 := by
      rw [det_one_sub_smul_crystallineFrobMat]; exact heulDual
    let D := nonExceptionalBlochKatoDuality φ φDual hdet hdetDual
    D.prim.blochKatoE = D.prim.blochKatoF ∧
      D.prim.blochKatoF = D.prim.blochKatoG ∧
      Module.finrank K D.prim.blochKatoF = 1 ∧
      PadicHodge.pairingOrthRight D.tatePairing D.prim.blochKatoF = D.dual.blochKatoF ∧
      PadicHodge.pairingOrthLeft D.tatePairing D.dual.blochKatoF = D.prim.blochKatoF ∧
      Function.Bijective D.dualExp := by
  intro φ φDual hdet hdetDual D
  have hsub := nonExceptionalBlochKatoComplex_subspaces φ hdet
  have hsubD := nonExceptionalBlochKatoComplex_subspaces φDual hdetDual
  exact ⟨hsub.1.trans hsub.2.1.symm, hsub.2.1.trans hsub.2.2.1.symm, hsub.2.2.2.2,
    D.orth_blochKatoF, D.orthLeft_dual_blochKatoF,
    D.bijective_dualExp_of_dual_phiFixed_eq_bot hsubD.2.2.2.1⟩

end SaitoLocalGlobal

end PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
