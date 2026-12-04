/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelShimuraVar

import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Integral Moduli of Principally Polarized Abelian Surfaces and Good Reduction

Formalizes the integral symplectic lattice $(\mathbb{Z}^4, J_4)$, level-$N$ symplectic similitude
structures over $\mathbb{Z}[1/N]$, the Serre--Tate / Grothendieck--Messing first-order deformation
tangent space $\mathrm{Sym}^2(\mathrm{Lie}\,A^\vee)$ of dimension $3$, good reduction modulo
primes $\ell \nmid 2N$, Newton versus Hodge polygon classification (ordinary, $p$-rank $1$,
supersingular), and the Ekedahl--Oort stratification of $\mathcal{A}_{2,N} \otimes \mathbb{F}_\ell$
with exact stratum dimensions $(3, 2, 1, 0)$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Integral Symplectic Lattice $(\mathbb{Z}^4, J_4)$ and Level-$N$ Similitude Structures over
   $\mathbb{Z}[1/N]$**: defines the canonical alternating pairing $\langle u, v \rangle =
   u^{\mathsf{T}} J_4 v$, proves alternatingness, skew-symmetry, Darboux basis orthogonality, and
   unimodularity over any commutative ring $R$, proves exact equivalence between
   $\mathrm{GSp}_4(R)$ and pairing-similitude preservation, constructs the integral base ring
   $\mathbb{Z}[1/N] = \mathrm{Localization.Away}\,(N : \mathbb{Z})$, and proves that a base-change
   homomorphism $\mathbb{Z}[1/N] \to \mathbb{F}_\ell$ exists iff $\ell \nmid N$.
2. **Grothendieck--Messing / Serre--Tate Deformation Tangent Space**: models first-order lifts of
   the Lagrangian Hodge filtration over `DualNumber R`, proves that a lift parametrized by
   $B \in M_2(R)$ remains isotropic for $J_4$ iff $B^{\mathsf{T}} = B$, identifies the symmetric
   tangent space $\mathrm{Sym}^2(\mathrm{Lie}\,A^\vee)$ with `ShimVarSym2` of dimension $3$,
   identifies the polarization obstruction space $\Lambda^2(\mathrm{Lie}\,A^\vee)$ of dimension
   $1$, and proves the direct-sum decomposition $M_2(K) = \mathrm{Sym}^2 \oplus \Lambda^2$
   whenever $2 \in K^\times$.
3. **Good Reduction Mod $\ell \nmid 2N$, Newton vs Hodge Polygons, and Ekedahl--Oort
   Stratification**: characterizes good-reduction primes $\ell \nmid 2N$, classifies all valid
   symmetric Manin--Dieudonné Newton polygons of genus-$2$ abelian surfaces into exactly three
   types (`ordinary`, `pRankOne`, `supersingular`), proves Mazur's inequality (Newton $\ge$ Hodge),
   and classifies all four genus-$2$ Ekedahl--Oort elementary sequences (`ordinary`, `pRankOne`,
   `supersingularNonSpecial`, `superspecial`) with exact dimensions $(3, 2, 1, 0)$, codimensions
   $(0, 1, 2, 3)$, $p$-ranks $(2, 1, 0, 0)$, and $a$-numbers $(0, 1, 1, 2)$.
4. **Zero-Hypothesis Ground Realizations ($\ell = 11$, $m = 2$) and 4-Way Sharpness Suite**:
   realizes good reduction of $\mathcal{A}_{2,3}$ and $\mathcal{A}_{2,5}$ modulo $\ell = 11$ with
   Fontaine--Laffaille width $7 < 11$ at regular weight $(6, 3)$, alongside sharpness obstructions
   at $\ell = 2$ (breakdown of symmetric/alternating splitting), $\ell \mid N$ (non-existence of
   reduction $\mathbb{Z}[1/N] \to \mathbb{F}_\ell$), non-integral slope tuple
   $(1/3, 1/3, 2/3, 2/3)$, and the supersingular non-special vs superspecial split.

## Main definitions

* `modStackSympPairing`, `modStackRedMat`, `modStackBaseRing`, `modStackRedModPrime`.
* `modStackFirstOrderLift`, `modStackSymSubmodule`, `modStackAltSubmodule`,
  `modStackSymEquivShimVarSym2`, `modStackMat2EquivFin4`, `modStackAltEquivFin1`.
* `ModStackGoodRedPrime`, `ModStackIsValidNewtonSlopes`, `ModStackNewtonType`,
  `modStackNewtonSlopes`, `modStackHodgeSlopes`, `modStackPolyHeight`, `modStackNewtonSlopeZero`.
* `ModStackIsElemSeq`, `ModStackEOStratum`, `modStackEOEquivFin4`, `modStackEOElemSeq`,
  `modStackEODim`, `modStackEOCodim`, `modStackEOPRank`, `modStackEOANumber`, `modStackEONewton`.

## Main results

* `modStack_sympPairing_self`, `modStack_sympPairing_alternating_and_darboux`,
  `modStack_isGSp4WithSim_iff_pairing`, `modStack_redMat_one`, `modStack_redMat_gamma2_iff`,
  `modStack_baseRing_redModPrime_iff`.
* `modStack_grothendieckMessing_isotropic_iff_sym`, `modStack_deformationTangent_finrank_and_split`.
* `modStack_goodRedPrime_iff`, `modStack_polyHeight_zero`,
  `modStack_newton_classification_and_mazur`, `modStack_eo_classification_and_dims`.
* `modStack_ground_realizations_ell11_m2`, `modStack_sharpness_suite`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031, Ch. I.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
  **5** (1992), no. 2, 373--444, doi:10.1090/S0894-0347-1992-1124982-1.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, London Math. Soc.
  Monogr. Ser. **36**, Princeton Univ. Press, 2013, doi:10.23943/princeton/9780691156545.001.0001.
* J. H. Bruinier, G. van der Geer, G. Harder, and D. Zagier, *The 1-2-3 of Modular Forms*,
  Springer, Berlin, 2008, doi:10.1007/978-3-540-74119-0.
* P. Deligne, J. S. Milne, A. Ogus, and K.-y. Shih, *Hodge Cycles, Motives, and Shimura
  Varieties*, Lecture Notes in Math. **900**, Springer, Berlin, 1982,
  doi:10.1007/978-3-540-38955-2.

## Tags

abelian surface, moduli stack, symplectic lattice, Grothendieck-Messing, Serre-Tate,
good reduction, Newton polygon, Hodge polygon, Mazur inequality, Ekedahl-Oort stratification
-/

public section

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Integral Symplectic Lattice $(\mathbb{Z}^4, J_4)$ and Level-$N$ Structures -/

section SymplecticLatticeAndLevel

/-- Standard alternating symplectic bilinear pairing $\langle u, v \rangle = u^{\mathsf{T}} J_4 v$
on $R^4$ over any commutative ring $R$. -/
@[expose]
def modStackSympPairing (R : Type*) [CommRing R] (u v : Fin 4 → R) : R :=
  u ⬝ᵥ (shimVarSympForm R *ᵥ v)

/-- Alternating self-pairing identity $\langle u, u \rangle = 0$ over any commutative ring $R$. -/
@[simp]
theorem modStack_sympPairing_self (R : Type*) [CommRing R] (u : Fin 4 → R) :
    modStackSympPairing R u u = 0 := by
  rw [modStackSympPairing, shimVar_sympForm_dotProduct]
  ring

/-- Alternatingness $\langle u, u \rangle = 0$ (valid even in characteristic $2$), skew-symmetry
$\langle u, v \rangle = -\langle v, u \rangle$, Darboux symplectic basis relations, and
perfectness (unimodular duality) of `modStackSympPairing` over any commutative ring $R$. -/
theorem modStack_sympPairing_alternating_and_darboux (R : Type*) [CommRing R] :
    (∀ u : Fin 4 → R, modStackSympPairing R u u = 0) ∧
      (∀ u v : Fin 4 → R, modStackSympPairing R u v = -modStackSympPairing R v u) ∧
      (modStackSympPairing R (Pi.single 0 1) (Pi.single 2 1) = 1 ∧
        modStackSympPairing R (Pi.single 1 1) (Pi.single 3 1) = 1 ∧
        modStackSympPairing R (Pi.single 0 1) (Pi.single 1 1) = 0 ∧
        modStackSympPairing R (Pi.single 2 1) (Pi.single 3 1) = 0 ∧
        modStackSympPairing R (Pi.single 0 1) (Pi.single 3 1) = 0 ∧
        modStackSympPairing R (Pi.single 1 1) (Pi.single 2 1) = 0) ∧
      (∀ u : Fin 4 → R, (∀ v : Fin 4 → R, modStackSympPairing R u v = 0) → u = 0) := by
  have hformula : ∀ u v : Fin 4 → R,
      modStackSympPairing R u v = u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1 :=
    fun u v ↦ shimVar_sympForm_dotProduct u v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    rw [hformula]
    ring
  · intro u v
    rw [hformula, hformula]
    ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hformula] <;>
      simp
  · intro u hu
    have h0 := hu (Pi.single 2 1)
    have h1 := hu (Pi.single 3 1)
    have h2 := hu (Pi.single 0 1)
    have h3 := hu (Pi.single 1 1)
    rw [hformula] at h0 h1 h2 h3
    simp only [Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
      add_zero, zero_add, sub_zero, zero_sub] at h0 h1 h2 h3
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact neg_eq_zero.mp h2
    · exact neg_eq_zero.mp h3

/-- A $4 \times 4$ matrix $g$ satisfies the $\mathrm{GSp}_4$ similitude identity
$g^{\mathsf{T}} J_4 g = \mu J_4$ if and only if $g$ scales `modStackSympPairing R` by $\mu$ on
every pair of vectors in $R^4$. -/
theorem modStack_isGSp4WithSim_iff_pairing {R : Type*} [CommRing R]
    (g : Matrix (Fin 4) (Fin 4) R) (μ : R) :
    ShimVarIsGSp4WithSim g μ ↔
      ∀ u v : Fin 4 → R,
        modStackSympPairing R (g *ᵥ u) (g *ᵥ v) = μ * modStackSympPairing R u v := by
  have hvec : ∀ (M : Matrix (Fin 4) (Fin 4) R) (u v : Fin 4 → R),
      u ⬝ᵥ (M *ᵥ v) = ∑ i : Fin 4, ∑ j : Fin 4, u i * M i j * v j := by
    intro M u v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hpair : ∀ u v : Fin 4 → R,
      modStackSympPairing R (g *ᵥ u) (g *ᵥ v) = u ⬝ᵥ ((gᵀ * shimVarSympForm R * g) *ᵥ v) := by
    intro u v
    simp only [modStackSympPairing]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
    simp [Matrix.mul_assoc]
  constructor
  · intro hg u v
    rw [hpair, hg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rfl
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    rw [hpair] at hij
    have hL : (Pi.single i (1 : R)) ⬝ᵥ ((gᵀ * shimVarSympForm R * g) *ᵥ Pi.single j 1) =
        (gᵀ * shimVarSympForm R * g) i j := by
      rw [hvec]
      simp [Pi.single_apply]
    have hR : modStackSympPairing R (Pi.single i 1) (Pi.single j 1) =
        shimVarSympForm R i j := by
      rw [modStackSympPairing, hvec]
      simp [Pi.single_apply]
    rw [hL, hR] at hij
    simpa [Matrix.smul_apply, smul_eq_mul] using hij

/-- Entrywise reduction modulo $N$ of an integral $4 \times 4$ matrix. -/
@[expose]
def modStackRedMat (N : ℕ) (g : Matrix (Fin 4) (Fin 4) ℤ) :
    Matrix (Fin 4) (Fin 4) (ZMod N) :=
  g.map (Int.castRingHom (ZMod N))

/-- Reduction modulo $N$ maps the identity matrix $I_4$ to $I_4$. -/
@[simp]
theorem modStack_redMat_one (N : ℕ) :
    modStackRedMat N 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [modStackRedMat]

/-- Reduction modulo $N$ preserves $\mathrm{GSp}_4$-similitude matrices and identifies
$\Gamma_2(N)$ with the exact kernel of reduction $\mathrm{Sp}_4(\mathbb{Z}) \to
\mathrm{Sp}_4(\mathbb{Z}/N\mathbb{Z})$. -/
theorem modStack_redMat_gamma2_iff (N : ℕ) :
    (∀ g μ, ShimVarIsGSp4WithSim g μ →
      ShimVarIsGSp4WithSim (modStackRedMat N g) (μ : ZMod N)) ∧
      (∀ γ : Matrix (Fin 4) (Fin 4) ℤ,
        ShimVarInGamma2 N γ ↔ (ShimVarIsSp4 γ ∧ modStackRedMat N γ = 1)) := by
  refine ⟨?_, ?_⟩
  · intro g μ hg
    exact shimVar_isGSp4WithSim_map (Int.castRingHom (ZMod N)) hg
  · intro γ
    constructor
    · rintro ⟨hsp, hcongr⟩
      refine ⟨hsp, ?_⟩
      ext i j
      have hdvd : (N : ℤ) ∣ (γ i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) := hcongr i j
      have hzero : ((γ i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) : ZMod N) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hdvd
      have h1 : (1 : Matrix (Fin 4) (Fin 4) (ZMod N)) i j =
          (((1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) : ZMod N) := by
        fin_cases i <;> fin_cases j <;> simp
      rw [modStackRedMat, Matrix.map_apply, Int.coe_castRingHom, h1]
      exact sub_eq_zero.mp (by simpa using hzero)
    · rintro ⟨hsp, hred⟩
      refine ⟨hsp, fun i j ↦ ?_⟩
      have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod N) ↦ M i j) hred
      have h1 : (1 : Matrix (Fin 4) (Fin 4) (ZMod N)) i j =
          (((1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) : ZMod N) := by
        fin_cases i <;> fin_cases j <;> simp
      rw [modStackRedMat, Matrix.map_apply, Int.coe_castRingHom, h1] at hij
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by simpa using sub_eq_zero.mpr hij)

/-- The integral base ring $\mathbb{Z}[1/N] = \mathrm{Localization.Away}\,(N : \mathbb{Z})$ over
which the moduli problem $\mathcal{A}_{2,N}$ with principal level-$N$ symplectic structure is
defined. -/
abbrev modStackBaseRing (N : ℕ) : Type :=
  Localization.Away (N : ℤ)

/-- Canonical reduction ring homomorphism $\mathbb{Z}[1/N] \to \mathbb{F}_\ell$ for any prime
$\ell \nmid N$, constructed via the universal property of localization away from $N$. -/
@[expose]
noncomputable def modStackRedModPrime (N ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hndvd : ¬ ℓ ∣ N) :
    modStackBaseRing N →+* ZMod ℓ :=
  IsLocalization.Away.lift (x := (N : ℤ)) (g := Int.castRingHom (ZMod ℓ)) <| by
    have hcop : Nat.Coprime N ℓ := (hℓ.coprime_iff_not_dvd.mpr hndvd).symm
    have hunit : IsUnit ((N : ℕ) : ZMod ℓ) := (ZMod.isUnit_iff_coprime N ℓ).mpr hcop
    simpa using hunit

/-- Exact arithmetic criterion for base change from $\mathbb{Z}[1/N]$ to $\mathbb{F}_\ell$:
for any prime $\ell$, a ring homomorphism $\mathbb{Z}[1/N] \to \mathbb{F}_\ell$ exists if and
only if $\ell \nmid N$. -/
theorem modStack_baseRing_redModPrime_iff (N ℓ : ℕ) (hℓ : Nat.Prime ℓ) :
    Nonempty (modStackBaseRing N →+* ZMod ℓ) ↔ ¬ ℓ ∣ N := by
  constructor
  · rintro ⟨φ⟩ hdvd
    have hunit : IsUnit (algebraMap ℤ (modStackBaseRing N) (N : ℤ)) :=
      IsLocalization.Away.algebraMap_isUnit (N : ℤ)
    have hunitZ : IsUnit (φ (algebraMap ℤ (modStackBaseRing N) (N : ℤ))) := hunit.map φ
    have hcast : φ (algebraMap ℤ (modStackBaseRing N) (N : ℤ)) = ((N : ℕ) : ZMod ℓ) := by
      have h1 : algebraMap ℤ (modStackBaseRing N) (N : ℤ) = ((N : ℕ) : modStackBaseRing N) := by
        simp
      rw [h1, map_natCast]
    rw [hcast] at hunitZ
    have hzero : ((N : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff N ℓ).mpr hdvd
    rw [hzero] at hunitZ
    have hne : (1 : ZMod ℓ) ≠ 0 := by
      have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      have : Nontrivial (ZMod ℓ) := ZMod.nontrivial_iff.mpr hℓ.ne_one
      exact one_ne_zero
    exact hne (isUnit_zero_iff.mp hunitZ).symm
  · intro hndvd
    exact ⟨modStackRedModPrime N ℓ hℓ hndvd⟩

end SymplecticLatticeAndLevel

/-! ### 2. Grothendieck--Messing / Serre--Tate Deformation Tangent Space $\mathrm{Sym}^2$ -/

section DeformationTangentSpace

/-- First-order infinitesimal lift of the standard Lagrangian Hodge subspace
$L_0 = \mathrm{span}(e_0, e_1) \subset R^4$ over $R[\varepsilon]/(\varepsilon^2)$ parametrized
by a $2 \times 2$ matrix $B \in M_2(R)$, mapping $v \mapsto (v, \varepsilon B v)$. -/
@[expose]
def modStackFirstOrderLift {R : Type*} [CommRing R]
    (B : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) : Fin 4 → DualNumber R :=
  fun i ↦
    match i.val with
    | 0 => TrivSqZeroExt.inl (v 0)
    | 1 => TrivSqZeroExt.inl (v 1)
    | 2 => DualNumber.eps * TrivSqZeroExt.inl ((B *ᵥ v) 0)
    | _ => DualNumber.eps * TrivSqZeroExt.inl ((B *ᵥ v) 1)

/-- Grothendieck--Messing / Serre--Tate isotropy theorem: over any commutative ring $R$, the
first-order lift `modStackFirstOrderLift B` of the Hodge filtration in $(R[\varepsilon]^4, J_4)$
remains Lagrangian (isotropic for $J_4$) if and only if $B^{\mathsf{T}} = B$. -/
theorem modStack_grothendieckMessing_isotropic_iff_sym {R : Type*} [CommRing R]
    (B : Matrix (Fin 2) (Fin 2) R) :
    (∀ u v : Fin 2 → R,
      modStackSympPairing (DualNumber R)
        (modStackFirstOrderLift B u) (modStackFirstOrderLift B v) = 0) ↔
      Bᵀ = B := by
  have hpair : ∀ u v : Fin 2 → R,
      modStackSympPairing (DualNumber R)
        (modStackFirstOrderLift B u) (modStackFirstOrderLift B v) =
        DualNumber.eps * TrivSqZeroExt.inl
          (u 0 * (B *ᵥ v) 0 + u 1 * (B *ᵥ v) 1 - (B *ᵥ u) 0 * v 0 - (B *ᵥ u) 1 * v 1) := by
    intro u v
    rw [modStackSympPairing, shimVar_sympForm_dotProduct]
    simp only [modStackFirstOrderLift, Fin.val_zero, Fin.val_one, Fin.val_two,
      TrivSqZeroExt.inl_sub, TrivSqZeroExt.inl_add, TrivSqZeroExt.inl_mul]
    ring
  have heps_eq : ∀ x : R, DualNumber.eps * TrivSqZeroExt.inl x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      have hsnd := congrArg TrivSqZeroExt.snd h
      rw [DualNumber.eps, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_zero] at hsnd
      simpa using hsnd
    · intro hx
      rw [hx, TrivSqZeroExt.inl_zero, mul_zero]
  constructor
  · intro hiso
    have h01 := hiso ![1, 0] ![0, 1]
    rw [hpair, heps_eq] at h01
    have hB : B 0 1 - B 1 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h01
    have heq : B 0 1 = B 1 0 := sub_eq_zero.mp hB
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact heq.symm
    · exact heq
    · rfl
  · intro hsym u v
    rw [hpair, heps_eq]
    have hB : B 1 0 = B 0 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) hsym
      simpa using this
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB]
    ring

/-- The $R$-submodule of symmetric $2 \times 2$ matrices $\{ B \in M_2(R) \mid B^{\mathsf{T}} = B
\}$, representing the Serre--Tate / Grothendieck--Messing tangent space
$\mathrm{Sym}^2(\mathrm{Lie}\,A^\vee)$ of $\mathcal{A}_{2,N}$. -/
@[expose]
def modStackSymSubmodule (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin 2) (Fin 2) R) where
  carrier := {B | Bᵀ = B}
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = A + B
    rw [Matrix.transpose_add, hA, hB]
  zero_mem' := by
    change (0 : Matrix (Fin 2) (Fin 2) R)ᵀ = 0
    exact Matrix.transpose_zero
  smul_mem' c {B} hB := by
    change (c • B)ᵀ = c • B
    rw [Matrix.transpose_smul, hB]

/-- The $R$-submodule of alternating $2 \times 2$ matrices
$\{ B \in M_2(R) \mid B_{00} = 0,\; B_{11} = 0,\; B_{01} + B_{10} = 0 \}$, representing the
polarization obstruction space $\Lambda^2(\mathrm{Lie}\,A^\vee)$ of rank $1$. -/
@[expose]
def modStackAltSubmodule (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin 2) (Fin 2) R) where
  carrier := {B | B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 0 1 + B 1 0 = 0}
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_, ?_⟩
    · simp [hA.1, hB.1]
    · simp [hA.2.1, hB.2.1]
    · simp only [Matrix.add_apply]
      linear_combination hA.2.2 + hB.2.2
  zero_mem' := ⟨rfl, rfl, zero_add 0⟩
  smul_mem' c {B} hB := by
    refine ⟨?_, ?_, ?_⟩
    · simp [hB.1]
    · simp [hB.2.1]
    · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_add, hB.2.2, mul_zero]

/-- Explicit $R$-linear equivalence identifying the deformation tangent space
`modStackSymSubmodule R` with `ShimVarSym2 R`. -/
@[expose]
def modStackSymEquivShimVarSym2 (R : Type*) [CommRing R] :
    modStackSymSubmodule R ≃ₗ[R] ShimVarSym2 R where
  toFun B := ⟨B.1 0 0, B.1 0 1, B.1 1 1⟩
  invFun S := ⟨shimVarSym2ToMat S, shimVar_sym2ToMat_transpose S⟩
  left_inv B := by
    apply Subtype.ext
    have hsym : B.1 1 0 = B.1 0 1 := by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) B.2
      simpa using this
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact hsym.symm
    · rfl
  right_inv S := by
    cases S
    rfl
  map_add' A B := rfl
  map_smul' c A := rfl

/-- Explicit $R$-linear equivalence identifying $M_2(R)$ with `Fin 4 → R`. -/
@[expose]
def modStackMat2EquivFin4 (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R ≃ₗ[R] (Fin 4 → R) where
  toFun B := ![B 0 0, B 0 1, B 1 0, B 1 1]
  invFun v := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => v 0
    | 0, 1 => v 1
    | 1, 0 => v 2
    | _, _ => v 3
  left_inv B := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' A B := by
    ext i
    fin_cases i <;> rfl
  map_smul' c A := by
    ext i
    fin_cases i <;> rfl

/-- Explicit $R$-linear equivalence identifying `modStackAltSubmodule R` with `Fin 1 → R`. -/
@[expose]
def modStackAltEquivFin1 (R : Type*) [CommRing R] :
    modStackAltSubmodule R ≃ₗ[R] (Fin 1 → R) where
  toFun B _ := B.1 0 1
  invFun v :=
    ⟨Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 1 => v 0
        | 1, 0 => -v 0
        | _, _ => 0,
      ⟨rfl, rfl, add_neg_cancel (v 0)⟩⟩
  left_inv B := by
    apply Subtype.ext
    have h10 : B.1 1 0 = -B.1 0 1 := eq_neg_of_add_eq_zero_right B.2.2.2
    ext i j
    fin_cases i <;> fin_cases j
    · exact B.2.1.symm
    · rfl
    · exact h10.symm
    · exact B.2.2.1.symm
  right_inv v := by
    ext i
    fin_cases i
    rfl
  map_add' A B := rfl
  map_smul' c A := rfl

/-- Dimension and splitting theorem for the Serre--Tate / Grothendieck--Messing deformation spaces
over any nontrivial commutative ring $R$: unrestricted abelian surface deformations $M_2(R)$ have
rank $4$, principally polarized deformations $\mathrm{Sym}^2(\mathrm{Lie}\,A^\vee)$ have rank $3$,
polarization obstructions $\Lambda^2(\mathrm{Lie}\,A^\vee)$ have rank $1$, and whenever
$2 \in R^\times$ they form a complementary direct-sum decomposition
$M_2(R) = \mathrm{Sym}^2 \oplus \Lambda^2$. -/
theorem modStack_deformationTangent_finrank_and_split (R : Type*) [CommRing R] [Nontrivial R] :
    Module.finrank R (Matrix (Fin 2) (Fin 2) R) = 4 ∧
      Module.finrank R (modStackSymSubmodule R) = 3 ∧
      Module.finrank R (modStackAltSubmodule R) = 1 ∧
      (IsUnit (2 : R) → IsCompl (modStackSymSubmodule R) (modStackAltSubmodule R)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(modStackMat2EquivFin4 R).finrank_eq, Module.finrank_fin_fun]
  · rw [((modStackSymEquivShimVarSym2 R).trans (shimVarSym2EquivFin3 R)).finrank_eq,
      Module.finrank_fin_fun]
  · rw [(modStackAltEquivFin1 R).finrank_eq, Module.finrank_fin_fun]
  · rintro ⟨u, hu⟩
    have hu_eq : (u : R) = 2 := hu
    have hinv : (u⁻¹ : Rˣ).val * (2 : R) = 1 := by
      rw [← hu_eq]
      exact Units.inv_mul u
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro B ⟨hBsym, hBalt⟩
      have hsym10 : B 1 0 = B 0 1 := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) hBsym
        simpa using this
      have h2b : (2 : R) * B 0 1 = 0 := by
        have hsum : B 0 1 + B 1 0 = 0 := hBalt.2.2
        rw [hsym10] at hsum
        linear_combination hsum
      have hb0 : B 0 1 = 0 := by
        calc
          B 0 1 = ((u⁻¹ : Rˣ).val * 2) * B 0 1 := by rw [hinv, one_mul]
          _ = (u⁻¹ : Rˣ).val * (2 * B 0 1) := by ring
          _ = 0 := by rw [h2b, mul_zero]
      have hb10 : B 1 0 = 0 := by rw [hsym10, hb0]
      change B = 0
      ext i j
      fin_cases i <;> fin_cases j
      · exact hBalt.1
      · exact hb0
      · exact hb10
      · exact hBalt.2.1
    · rw [codisjoint_iff, eq_top_iff]
      intro B _
      let half : R := (u⁻¹ : Rˣ).val
      let S : Matrix (Fin 2) (Fin 2) R := half • (B + Bᵀ)
      let A : Matrix (Fin 2) (Fin 2) R := half • (B - Bᵀ)
      have hS : S ∈ modStackSymSubmodule R := by
        change (half • (B + Bᵀ))ᵀ = half • (B + Bᵀ)
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      have hA : A ∈ modStackAltSubmodule R := by
        refine ⟨?_, ?_, ?_⟩
        · simp [A]
        · simp [A]
        · simp only [A, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
          ring
      have hsum : S + A = B := by
        ext i j
        simp only [S, A, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.transpose_apply, smul_eq_mul]
        calc
          half * (B i j + B j i) + half * (B i j - B j i)
              = (half * 2) * B i j := by ring
          _ = B i j := by rw [hinv, one_mul]
      rw [← hsum]
      exact Submodule.add_mem_sup hS hA

end DeformationTangentSpace

/-! ### 3. Good Reduction Mod $\ell \nmid 2N$, Newton vs Hodge Polygons, and Ekedahl--Oort Strata -/

section GoodReductionAndStratification

/-- Good-reduction hypothesis for a prime $\ell$ relative to principal congruence level $N$:
$\ell$ is prime and $\ell \nmid 2N$. -/
@[expose]
def ModStackGoodRedPrime (N ℓ : ℕ) : Prop :=
  Nat.Prime ℓ ∧ ¬ ℓ ∣ (2 * N)

/-- Equivalence between `ModStackGoodRedPrime N ℓ` and `(Nat.Prime ℓ ∧ ℓ ≠ 2 ∧ ¬ ℓ ∣ N)`,
guaranteeing both invertibility of $2$ in $\mathbb{F}_\ell$ and the existence of a base-change
homomorphism $\mathbb{Z}[1/N] \to \mathbb{F}_\ell$. -/
theorem modStack_goodRedPrime_iff (N ℓ : ℕ) :
    (ModStackGoodRedPrime N ℓ ↔ (Nat.Prime ℓ ∧ ℓ ≠ 2 ∧ ¬ ℓ ∣ N)) ∧
      (ModStackGoodRedPrime N ℓ →
        IsUnit (2 : ZMod ℓ) ∧ Nonempty (modStackBaseRing N →+* ZMod ℓ)) := by
  have hiff : ModStackGoodRedPrime N ℓ ↔ (Nat.Prime ℓ ∧ ℓ ≠ 2 ∧ ¬ ℓ ∣ N) := by
    constructor
    · rintro ⟨hℓ, hndvd⟩
      refine ⟨hℓ, ?_, fun hN ↦ hndvd (dvd_mul_of_dvd_right hN 2)⟩
      intro h2
      subst h2
      exact hndvd (dvd_mul_right 2 N)
    · rintro ⟨hℓ, hne2, hndvd⟩
      refine ⟨hℓ, fun h2N ↦ ?_⟩
      rcases hℓ.dvd_mul.mp h2N with h2 | hN
      · exact hne2 ((Nat.prime_two.eq_one_or_self_of_dvd ℓ h2).resolve_left hℓ.ne_one)
      · exact hndvd hN
  refine ⟨hiff, fun hgood ↦ ?_⟩
  rcases hiff.mp hgood with ⟨hℓ, hne2, hndvd⟩
  refine ⟨?_, (modStack_baseRing_redModPrime_iff N ℓ hℓ).mpr hndvd⟩
  have hcop2 : Nat.Coprime 2 ℓ := by
    refine (hℓ.coprime_iff_not_dvd.mpr ?_).symm
    intro h2
    exact hne2 ((Nat.prime_two.eq_one_or_self_of_dvd ℓ h2).resolve_left hℓ.ne_one)
  have hu := (ZMod.isUnit_iff_coprime 2 ℓ).mpr hcop2
  simpa using hu

/-- Admissibility predicate for a $4$-slope symmetric rational Newton polygon of a genus-$2$
principally polarized abelian surface: non-decreasing slopes in $[0, 1]$, symplectic duality
$s_i + s_{3-i} = 1$, and Manin--Dieudonné integrality of height at every breakpoint. -/
@[expose]
def ModStackIsValidNewtonSlopes (s : Fin 4 → ℚ) : Prop :=
  Monotone s ∧
    (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧
    (∀ i, s i + s i.rev = 1) ∧
    (s 0 < s 1 → ∃ n : ℤ, s 0 = n) ∧
    (s 1 < s 2 → ∃ n : ℤ, s 0 + s 1 = n)

/-- The three Newton polygon strata of principally polarized abelian surfaces over
$\mathbb{F}_\ell$: ordinary $(0, 0, 1, 1)$, $p$-rank $1$ $(0, 1/2, 1/2, 1)$, and supersingular
$(1/2, 1/2, 1/2, 1/2)$. -/
inductive ModStackNewtonType : Type
  /-- Ordinary locus: slopes $(0, 0, 1, 1)$, $p$-rank $2$, dimension $3$. -/
  | ordinary
  /-- $p$-rank-$1$ locus: slopes $(0, 1/2, 1/2, 1)$, $p$-rank $1$, dimension $2$. -/
  | pRankOne
  /-- Supersingular locus: slopes $(1/2, 1/2, 1/2, 1/2)$, $p$-rank $0$, dimension $1$. -/
  | supersingular
  deriving DecidableEq, Repr

/-- Explicit $4$-tuple of Newton slopes in $\mathbb{Q}$ for each genus-$2$ Newton type. -/
@[expose]
def modStackNewtonSlopes : ModStackNewtonType → (Fin 4 → ℚ)
  | .ordinary => ![0, 0, 1, 1]
  | .pRankOne => ![0, 1 / 2, 1 / 2, 1]
  | .supersingular => ![1 / 2, 1 / 2, 1 / 2, 1 / 2]

/-- Canonical Hodge polygon slopes $(0, 0, 1, 1)$ for every abelian surface. -/
@[expose]
def modStackHodgeSlopes : Fin 4 → ℚ :=
  ![0, 0, 1, 1]

/-- Cumulative polygon height $H_s(k) = \sum_{i < k} s_i$ at horizontal coordinate
$k \in \{0, 1, 2, 3, 4\}$. -/
@[expose]
def modStackPolyHeight (s : Fin 4 → ℚ) (k : Fin 5) : ℚ :=
  ∑ i : Fin 4, if i.val < k.val then s i else 0

/-- Every cumulative polygon height vanishes at horizontal coordinate $0$. -/
@[simp]
theorem modStack_polyHeight_zero (s : Fin 4 → ℚ) :
    modStackPolyHeight s 0 = 0 := by
  simp [modStackPolyHeight]

/-- Multiplicity of slope $0$ ($p$-rank) for a genus-$2$ Newton type. -/
@[expose]
def modStackNewtonSlopeZero : ModStackNewtonType → ℕ
  | .ordinary => 2
  | .pRankOne => 1
  | .supersingular => 0

/-- Dimension of each Newton stratum in $\mathcal{A}_{2,N} \otimes \mathbb{F}_\ell$. -/
@[expose]
def modStackNewtonDim : ModStackNewtonType → ℕ
  | .ordinary => 3
  | .pRankOne => 2
  | .supersingular => 1

/-- Complete classification of genus-$2$ Newton polygons and Mazur's inequality:
1. A rational $4$-tuple satisfies `ModStackIsValidNewtonSlopes` if and only if it equals one of
   the three canonical Newton types (`ordinary`, `pRankOne`, `supersingular`).
2. Every valid Newton polygon lies on or above the Hodge polygon at all $k \in \{0, \dots, 4\}$,
   shares endpoints $H(0) = 0$ and $H(4) = 2$, and obeys the strict chain
   `ordinary ≤ pRankOne ≤ supersingular` separated at $k = 2$ with heights $(0, 1/2, 1)$. -/
theorem modStack_newton_classification_and_mazur :
    (∀ s : Fin 4 → ℚ,
      ModStackIsValidNewtonSlopes s ↔ ∃ t : ModStackNewtonType, s = modStackNewtonSlopes t) ∧
      (∀ s : Fin 4 → ℚ, ModStackIsValidNewtonSlopes s →
        modStackPolyHeight s 0 = 0 ∧
          modStackPolyHeight s 4 = 2 ∧
          ∀ k : Fin 5, modStackPolyHeight modStackHodgeSlopes k ≤ modStackPolyHeight s k) ∧
      (∀ k : Fin 5,
        modStackPolyHeight (modStackNewtonSlopes .ordinary) k ≤
          modStackPolyHeight (modStackNewtonSlopes .pRankOne) k ∧
        modStackPolyHeight (modStackNewtonSlopes .pRankOne) k ≤
          modStackPolyHeight (modStackNewtonSlopes .supersingular) k) ∧
      (modStackPolyHeight (modStackNewtonSlopes .ordinary) 2 = 0 ∧
        modStackPolyHeight (modStackNewtonSlopes .pRankOne) 2 = 1 / 2 ∧
        modStackPolyHeight (modStackNewtonSlopes .supersingular) 2 = 1) := by
  have hvalid : ∀ t : ModStackNewtonType, ModStackIsValidNewtonSlopes (modStackNewtonSlopes t) := by
    intro t
    cases t with
    | ordinary =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          (dsimp only [modStackNewtonSlopes] at *
           first | (norm_num; done) | exact absurd hij (by decide))
      · intro i; fin_cases i <;> norm_num [modStackNewtonSlopes]
      · intro i; fin_cases i <;> norm_num [modStackNewtonSlopes, Fin.rev]
      · intro h; norm_num [modStackNewtonSlopes] at h
      · intro _; exact ⟨0, by norm_num [modStackNewtonSlopes]⟩
    | pRankOne =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          (dsimp only [modStackNewtonSlopes] at *
           first | (norm_num; done) | exact absurd hij (by decide))
      · intro i; fin_cases i <;> norm_num [modStackNewtonSlopes]
      · intro i; fin_cases i <;> norm_num [modStackNewtonSlopes, Fin.rev]
      · intro _; exact ⟨0, by norm_num [modStackNewtonSlopes]⟩
      · intro h; norm_num [modStackNewtonSlopes] at h
    | supersingular =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j _
        fin_cases i <;> fin_cases j <;> norm_num [modStackNewtonSlopes]
      · intro i; fin_cases i <;> norm_num [modStackNewtonSlopes]
      · intro i; fin_cases i <;> norm_num [modStackNewtonSlopes, Fin.rev]
      · intro h; norm_num [modStackNewtonSlopes] at h
      · intro h; norm_num [modStackNewtonSlopes] at h
  have hclass : ∀ s : Fin 4 → ℚ,
      ModStackIsValidNewtonSlopes s ↔ ∃ t : ModStackNewtonType, s = modStackNewtonSlopes t := by
    intro s
    constructor
    · rintro ⟨hmono, hbnd, hsym, hbrk1, hbrk2⟩
      have h01 : s 0 ≤ s 1 := hmono (by decide)
      have h12 : s 1 ≤ s 2 := hmono (by decide)
      have hs03 : s 0 + s 3 = 1 := by simpa [Fin.rev] using hsym 0
      have hs12 : s 1 + s 2 = 1 := by simpa [Fin.rev] using hsym 1
      have hs0_nonneg : 0 ≤ s 0 := (hbnd 0).1
      have hs1_le_half : s 1 ≤ 1 / 2 := by linarith
      by_cases h1eq : s 1 = 1 / 2
      · have hs2 : s 2 = 1 / 2 := by linarith
        by_cases h0eq : s 0 = 1 / 2
        · have hs3 : s 3 = 1 / 2 := by linarith
          refine ⟨.supersingular, ?_⟩
          ext i
          fin_cases i <;> simp [modStackNewtonSlopes, h0eq, h1eq, hs2, hs3]
        · have h0lt1 : s 0 < s 1 := lt_of_le_of_ne h01 (fun h ↦ h0eq (h.trans h1eq))
          rcases hbrk1 h0lt1 with ⟨n, hn⟩
          have hn0 : n = 0 := by
            have hlowI : (0 : ℤ) ≤ n := by
              have : ((0 : ℤ) : ℚ) ≤ (n : ℚ) := by rw [Int.cast_zero, ← hn]; exact hs0_nonneg
              exact_mod_cast this
            have hhighI : n < 1 := by
              have : (n : ℚ) < ((1 : ℤ) : ℚ) := by rw [Int.cast_one, ← hn]; linarith
              exact_mod_cast this
            omega
          have hs0 : s 0 = 0 := by rw [hn, hn0]; norm_num
          have hs3 : s 3 = 1 := by linarith
          refine ⟨.pRankOne, ?_⟩
          ext i
          fin_cases i <;> simp [modStackNewtonSlopes, hs0, h1eq, hs2, hs3]
      · have h1lt_half : s 1 < 1 / 2 := lt_of_le_of_ne hs1_le_half h1eq
        have h1lt2 : s 1 < s 2 := by linarith
        rcases hbrk2 h1lt2 with ⟨m, hm⟩
        have hm0 : m = 0 := by
          have hlow : (0 : ℚ) ≤ (m : ℚ) := by linarith
          have hhigh : (m : ℚ) < 1 := by linarith
          have hlowI : (0 : ℤ) ≤ m := by exact_mod_cast hlow
          have hhighI : m < 1 := by exact_mod_cast hhigh
          omega
        have hs01 : s 0 + s 1 = 0 := by rw [hm, hm0]; norm_num
        have hs0 : s 0 = 0 := by linarith
        have hs1 : s 1 = 0 := by linarith
        have hs2 : s 2 = 1 := by linarith
        have hs3 : s 3 = 1 := by linarith
        refine ⟨.ordinary, ?_⟩
        ext i
        fin_cases i <;> simp [modStackNewtonSlopes, hs0, hs1, hs2, hs3]
    · rintro ⟨t, rfl⟩
      exact hvalid t
  have hchain : ∀ k : Fin 5,
      modStackPolyHeight (modStackNewtonSlopes .ordinary) k ≤
        modStackPolyHeight (modStackNewtonSlopes .pRankOne) k ∧
      modStackPolyHeight (modStackNewtonSlopes .pRankOne) k ≤
        modStackPolyHeight (modStackNewtonSlopes .supersingular) k := by
    intro k
    fin_cases k <;>
      simp [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four] <;>
      norm_num
  refine ⟨hclass, ?_, hchain, ?_⟩
  · intro s hs
    rcases (hclass s).mp hs with ⟨t, rfl⟩
    cases t with
    | ordinary =>
      refine ⟨by norm_num [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four],
        by norm_num [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four], ?_⟩
      intro k
      fin_cases k <;> norm_num [modStackPolyHeight, modStackHodgeSlopes, modStackNewtonSlopes,
        Fin.sum_univ_four]
    | pRankOne =>
      refine ⟨by norm_num [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four],
        by norm_num [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four], ?_⟩
      intro k
      fin_cases k <;> norm_num [modStackPolyHeight, modStackHodgeSlopes, modStackNewtonSlopes,
        Fin.sum_univ_four]
    | supersingular =>
      refine ⟨by norm_num [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four],
        by norm_num [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four], ?_⟩
      intro k
      fin_cases k <;> norm_num [modStackPolyHeight, modStackHodgeSlopes, modStackNewtonSlopes,
        Fin.sum_univ_four]
  · refine ⟨by norm_num [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four],
      by norm_num [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four],
      by norm_num [modStackPolyHeight, modStackNewtonSlopes, Fin.sum_univ_four]⟩

/-- Oort's elementary sequence condition for a genus-$2$ $BT_1$ group scheme:
$\varphi(0) = 0$ and $\varphi(i) \le \varphi(i + 1) \le \varphi(i) + 1$ for $i \in \{0, 1\}$. -/
@[expose]
def ModStackIsElemSeq (φ : Fin 3 → ℕ) : Prop :=
  φ 0 = 0 ∧ (φ 1 = φ 0 ∨ φ 1 = φ 0 + 1) ∧ (φ 2 = φ 1 ∨ φ 2 = φ 1 + 1)

/-- The four Ekedahl--Oort strata of $\mathcal{A}_{2,N} \otimes \mathbb{F}_\ell$. -/
inductive ModStackEOStratum : Type
  /-- Ordinary stratum: $\varphi = (0, 1, 2)$, dimension $3$, $p$-rank $2$, $a$-number $0$. -/
  | ordinary
  /-- $p$-rank-$1$ stratum: $\varphi = (0, 1, 1)$, dimension $2$, $p$-rank $1$, $a$-number $1$. -/
  | pRankOne
  /-- Generic supersingular stratum ($a = 1$): $\varphi = (0, 0, 1)$, dimension $1$. -/
  | supersingularNonSpecial
  /-- Superspecial locus ($a = 2$): $\varphi = (0, 0, 0)$, dimension $0$. -/
  | superspecial
  deriving DecidableEq, Repr

/-- Explicit equivalence between `ModStackEOStratum` and `Fin 4`. -/
@[expose]
def modStackEOEquivFin4 : ModStackEOStratum ≃ Fin 4 where
  toFun
    | .ordinary => 0
    | .pRankOne => 1
    | .supersingularNonSpecial => 2
    | .superspecial => 3
  invFun
    | ⟨0, _⟩ => .ordinary
    | ⟨1, _⟩ => .pRankOne
    | ⟨2, _⟩ => .supersingularNonSpecial
    | ⟨3, _⟩ => .superspecial
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `ModStackEOStratum` induced by `modStackEOEquivFin4`. -/
instance instModStackEOStratumFintype : Fintype ModStackEOStratum :=
  Fintype.ofEquiv (Fin 4) modStackEOEquivFin4.symm

/-- Canonical elementary sequence $\varphi : \mathrm{Fin}\,3 \to \mathbb{N}$ of each genus-$2$
Ekedahl--Oort stratum. -/
@[expose]
def modStackEOElemSeq : ModStackEOStratum → (Fin 3 → ℕ)
  | .ordinary => ![0, 1, 2]
  | .pRankOne => ![0, 1, 1]
  | .supersingularNonSpecial => ![0, 0, 1]
  | .superspecial => ![0, 0, 0]

/-- Exact stratum dimension $\dim(\mathcal{S}_\varphi) = \varphi(1) + \varphi(2) \in
\{3, 2, 1, 0\}$. -/
@[expose]
def modStackEODim (s : ModStackEOStratum) : ℕ :=
  modStackEOElemSeq s 1 + modStackEOElemSeq s 2

/-- Exact stratum codimension $3 - \dim(\mathcal{S}_\varphi) \in \{0, 1, 2, 3\}$ inside the
threefold $\mathcal{A}_{2,N} \otimes \mathbb{F}_\ell$. -/
@[expose]
def modStackEOCodim (s : ModStackEOStratum) : ℕ :=
  3 - modStackEODim s

/-- Exact $p$-rank $f(\mathcal{S}_\varphi) = |\{i \in \{1, 2\} \mid \varphi(i) = i\}| \in
\{2, 1, 0, 0\}$. -/
@[expose]
def modStackEOPRank (s : ModStackEOStratum) : ℕ :=
  (if modStackEOElemSeq s 1 = 1 then 1 else 0) + (if modStackEOElemSeq s 2 = 2 then 1 else 0)

/-- Exact $a$-number $a(\mathcal{S}_\varphi) = 2 - \varphi(2) \in \{0, 1, 1, 2\}$. -/
@[expose]
def modStackEOANumber (s : ModStackEOStratum) : ℕ :=
  2 - modStackEOElemSeq s 2

/-- Underlying Newton polygon stratum of each Ekedahl--Oort stratum. -/
@[expose]
def modStackEONewton : ModStackEOStratum → ModStackNewtonType
  | .ordinary => .ordinary
  | .pRankOne => .pRankOne
  | .supersingularNonSpecial => .supersingular
  | .superspecial => .supersingular

/-- Complete classification of genus-$2$ Ekedahl--Oort strata, exact dimensions $(3, 2, 1, 0)$,
codimensions $(0, 1, 2, 3)$, $p$-ranks, $a$-numbers, Newton compatibility, and closure chain. -/
theorem modStack_eo_classification_and_dims :
    Fintype.card ModStackEOStratum = 4 ∧
      (∀ φ : Fin 3 → ℕ, ModStackIsElemSeq φ ↔ ∃ s : ModStackEOStratum, φ = modStackEOElemSeq s) ∧
      (modStackEODim .ordinary = 3 ∧
        modStackEODim .pRankOne = 2 ∧
        modStackEODim .supersingularNonSpecial = 1 ∧
        modStackEODim .superspecial = 0) ∧
      (∀ s : ModStackEOStratum,
        modStackEODim s + modStackEOCodim s = 3 ∧
          modStackEOPRank s = modStackNewtonSlopeZero (modStackEONewton s) ∧
          modStackEOPRank s + modStackEOANumber s ≤ 2) ∧
      (∀ i : Fin 3,
        modStackEOElemSeq .superspecial i ≤ modStackEOElemSeq .supersingularNonSpecial i ∧
          modStackEOElemSeq .supersingularNonSpecial i ≤ modStackEOElemSeq .pRankOne i ∧
          modStackEOElemSeq .pRankOne i ≤ modStackEOElemSeq .ordinary i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_congr modStackEOEquivFin4, Fintype.card_fin]
  · intro φ
    constructor
    · rintro ⟨h0, h1, h2⟩
      rcases h1 with h10 | h11
      · rcases h2 with h20 | h21
        · refine ⟨.superspecial, ?_⟩
          ext i
          fin_cases i <;> simp [modStackEOElemSeq, h0, h10, h20]
        · refine ⟨.supersingularNonSpecial, ?_⟩
          ext i
          fin_cases i <;> simp [modStackEOElemSeq, h0, h10, h21]
      · rcases h2 with h20 | h21
        · refine ⟨.pRankOne, ?_⟩
          ext i
          fin_cases i <;> simp [modStackEOElemSeq, h0, h11, h20]
        · refine ⟨.ordinary, ?_⟩
          ext i
          fin_cases i <;> simp [modStackEOElemSeq, h0, h11, h21]
    · rintro ⟨s, rfl⟩
      cases s <;> (dsimp [ModStackIsElemSeq, modStackEOElemSeq]; decide)
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro s
    cases s <;> decide
  · intro i
    fin_cases i <;> decide

end GoodReductionAndStratification

/-! ### 4. Zero-Hypothesis Ground Realizations ($\ell = 11$, $m = 2$) and Sharpness Suite -/

section GroundAndSharpness

/-- Zero-hypothesis ground realizations at good-reduction prime $\ell = 11$, levels
$N \in \{3, 5\}$, and regular weight $(6, 3)$ ($m = 2$): confirms $\ell \nmid 2N$, constructs
canonical base-change homomorphisms $\mathbb{Z}[1/3] \to \mathbb{F}_{11}$ and
$\mathbb{Z}[1/5] \to \mathbb{F}_{11}$, verifies tangent-space dimension $3$ and direct-sum
splitting $4 = 3 + 1$ over $\mathbb{F}_{11}$, checks Fontaine--Laffaille width $7 < 11$, and
records all four Ekedahl--Oort stratum dimensions $(3, 2, 1, 0)$. -/
theorem modStack_ground_realizations_ell11_m2 :
    ModStackGoodRedPrime 3 11 ∧
      ModStackGoodRedPrime 5 11 ∧
      Nonempty (modStackBaseRing 3 →+* ZMod 11) ∧
      Nonempty (modStackBaseRing 5 →+* ZMod 11) ∧
      IsUnit (2 : ZMod 11) ∧
      Module.finrank (ZMod 11) (modStackSymSubmodule (ZMod 11)) = 3 ∧
      IsCompl (modStackSymSubmodule (ZMod 11)) (modStackAltSubmodule (ZMod 11)) ∧
      shimVarSpinorHTWeights (shimVarRegWeight 2) 3 < 11 ∧
      (modStackEODim .ordinary = 3 ∧
        modStackEODim .pRankOne = 2 ∧
        modStackEODim .supersingularNonSpecial = 1 ∧
        modStackEODim .superspecial = 0) := by
  have h11 : Nat.Prime 11 := by norm_num
  have hg3 : ModStackGoodRedPrime 3 11 := ⟨h11, by decide⟩
  have hg5 : ModStackGoodRedPrime 5 11 := ⟨h11, by decide⟩
  have h3 := (modStack_goodRedPrime_iff 3 11).2 hg3
  have h5 := (modStack_goodRedPrime_iff 5 11).2 hg5
  have : Nontrivial (ZMod 11) := ZMod.nontrivial_iff.mpr (by decide)
  have htan := modStack_deformationTangent_finrank_and_split (ZMod 11)
  refine ⟨hg3, hg5, h3.2, h5.2, h3.1, htan.2.1, htan.2.2.2 h3.1, ?_,
    (modStack_eo_classification_and_dims).2.2.1⟩
  have hreg := (shimVar_bggWeights_regWeight 2).2.2.1
  rw [hreg]
  decide

/-- Four-way sharpness suite for integral Siegel moduli and good reduction:
1. At the bad prime $\ell = 2$, `ModStackGoodRedPrime N 2` fails for every $N$, and over
   $\mathbb{F}_2$ every alternating $2 \times 2$ matrix is already symmetric, destroying the
   complementary splitting $M_2 = \mathrm{Sym}^2 \oplus \Lambda^2$.
2. At bad level primes $\ell = 3 \mid 3$ and $\ell = 5 \mid 5$, no base-change ring homomorphism
   $\mathbb{Z}[1/N] \to \mathbb{F}_\ell$ exists.
3. The monotone symmetric slope tuple $(1/3, 1/3, 2/3, 2/3)$ violates Manin--Dieudonné breakpoint
   integrality at $k = 2$ and is excluded from `ModStackIsValidNewtonSlopes`.
4. The two supersingular Ekedahl--Oort strata share the Newton polygon $(1/2, 1/2, 1/2, 1/2)$ and
   $p$-rank $0$, yet have distinct $a$-numbers ($1$ vs $2$) and dimensions ($1$ vs $0$). -/
theorem modStack_sharpness_suite :
    (∀ N : ℕ, ¬ ModStackGoodRedPrime N 2) ∧
      (¬ IsCompl (modStackSymSubmodule (ZMod 2)) (modStackAltSubmodule (ZMod 2))) ∧
      (IsEmpty (modStackBaseRing 3 →+* ZMod 3) ∧ IsEmpty (modStackBaseRing 5 →+* ZMod 5)) ∧
      (¬ ModStackIsValidNewtonSlopes ![1 / 3, 1 / 3, 2 / 3, 2 / 3]) ∧
      (modStackEONewton .supersingularNonSpecial = modStackEONewton .superspecial ∧
        modStackEOPRank .supersingularNonSpecial = modStackEOPRank .superspecial ∧
        modStackEOANumber .supersingularNonSpecial = 1 ∧
        modStackEOANumber .superspecial = 2 ∧
        modStackEODim .supersingularNonSpecial = 1 ∧
        modStackEODim .superspecial = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N h
    exact ((modStack_goodRedPrime_iff N 2).1.mp h).2.1 rfl
  · intro hcompl
    let J2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 1 => 1
        | 1, 0 => 1
        | _, _ => 0
    have hJ2_sym : J2 ∈ modStackSymSubmodule (ZMod 2) := by
      change J2ᵀ = J2
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    have hJ2_alt : J2 ∈ modStackAltSubmodule (ZMod 2) := by
      refine ⟨by decide, by decide, by decide⟩
    have hJ2_zero : J2 = 0 := by
      have hdisj : modStackSymSubmodule (ZMod 2) ⊓ modStackAltSubmodule (ZMod 2) = ⊥ :=
        disjoint_iff.mp hcompl.disjoint
      have hmem : J2 ∈ (⊥ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
        rw [← hdisj]
        exact ⟨hJ2_sym, hJ2_alt⟩
      simpa using hmem
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 1) hJ2_zero
    exact absurd h01 (by decide)
  · refine ⟨⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
    · exact ((modStack_baseRing_redModPrime_iff 3 3 (by norm_num)).mp ⟨φ⟩) (dvd_refl 3)
    · exact ((modStack_baseRing_redModPrime_iff 5 5 (by norm_num)).mp ⟨φ⟩) (dvd_refl 5)
  · intro hvalid
    rcases hvalid.2.2.2.2 (by norm_num) with ⟨n, hn⟩
    have h23 : (2 : ℚ) / 3 = (n : ℚ) := by
      have : (![(1 : ℚ) / 3, 1 / 3, 2 / 3, 2 / 3] 0 + ![(1 : ℚ) / 3, 1 / 3, 2 / 3, 2 / 3] 1) =
          (2 : ℚ) / 3 := by norm_num
      linarith
    have hlow : (0 : ℤ) < n := by
      have : ((0 : ℤ) : ℚ) < (n : ℚ) := by rw [Int.cast_zero, ← h23]; norm_num
      exact_mod_cast this
    have hhigh : n < 1 := by
      have : (n : ℚ) < ((1 : ℤ) : ℚ) := by rw [Int.cast_one, ← h23]; norm_num
      exact_mod_cast this
    omega
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
