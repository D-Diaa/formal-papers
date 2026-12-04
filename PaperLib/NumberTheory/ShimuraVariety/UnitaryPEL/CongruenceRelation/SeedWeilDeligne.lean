/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedEulerFactors
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedCompatibleSystem

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Local Weil–Deligne Representations, Local $L$-Factors & Purity for Unitary PEL Seeds

Canonical textbook local Weil–Deligne representation algebra, equivalences, functorial operations,
inertial-monodromy invariants `V^I ∩ ker N`, canonical basis-free local $L$-factor polynomials,
and Deligne–Caraiani weight-monodromy purity vanishing (`N = 0` under purity) for cohomological
Galois representations arising from unitary PEL Shimura varieties, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SeedWeilDeligne.inertiaKernel`: the kernel `deg.ker` of a degree character
  `deg : G →* Multiplicative ℤ`.
* `PaperLib.SeedWeilDeligne.SeedWDRep`: a rank-`N` Weil–Deligne representation `(rep, monodromy)`
  over a field `K` at residue cardinality `q` satisfying nilpotency `monodromy ^ card N = 0` and
  the Deligne–Tate intertwining law `rep g * N * (rep g)⁻¹ = q ^ (deg g) • N`.
* `PaperLib.SeedWeilDeligne.SeedWDEquiv`: `GL N K`-conjugacy equivalence intertwining both `rep`
  and `monodromy`, with `refl`, `symm`, `trans`, and base-change `map`.
* `PaperLib.SeedWeilDeligne.SeedWDRep.ofUnramifiedFrob`, `ofDiagSatake`, `map`, `tateTwist`,
  `dual`, `directSum`, `baseChange`: canonical functorial constructors on `SeedWDRep`.
* `PaperLib.SeedWeilDeligne.SeedWDRep.IsUnramified`, `monodromyInertiaInv`, `frobOnInv`,
  `localEulerPoly`, `IsPureAt`: unramifiedness, monodromy-inertia invariants `V^I ∩ ker N`,
  basis-free local $L$-factor polynomial, and Weil purity at a Frobenius lift.

## Main results

* **Section 1 (Weil–Deligne algebra & equivalences)**:
  `SeedWDRep.mul_monodromy`, `SeedWDRep.isNilpotent_monodromy`, `SeedWDEquiv.charpoly_eq`,
  `SeedWDEquiv.eulerPoly_eq`, `SeedWDEquiv.trace_and_det_eq`, `SeedWDEquiv.monodromy_eq_zero_iff`,
  `SeedWDRep.tateTwist_tateTwist`, `SeedWDRep.eulerPoly_tateTwist`, `SeedWDRep.eulerPoly_dual`,
  `SeedWDRep.eulerPoly_directSum`.
* **Section 2 (Inertial-monodromy invariants, local Euler factors & purity vanishing)**:
  `SeedWDRep.isUnramified_ofUnramifiedFrob`, `SeedWDRep.isUnramified_ofDiagSatake`,
  `SeedWDEquiv.isUnramified_iff`, `SeedWDRep.monodromyInertiaInv_invariant`,
  `SeedWDRep.monodromyInertiaInv_eq_top_of_isUnramified`,
  `SeedWDRep.localEulerPoly_eq_eulerPoly_of_isUnramified`, `SeedWDRep.localEulerPoly_eq_of_deg_eq`,
  `SeedWDRep.localEulerPoly_congr`, `SeedWDRep.monodromy_mapsTo_maxGenEigenspace`,
  `SeedWDRep.exists_eigenvalue_shift_of_monodromy_ne_zero`,
  `SeedWDRep.monodromy_eq_zero_of_isPureAt`, `SeedWDRep.isPureAt_congr`,
  `SeedWDRep.isPureAt_tateTwist`, `SeedWDRep.isPureAt_dual`, `SeedWDRep.isPureAt_directSum`,
  `SeedWDRep.isPureAt_baseChange`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions $L$*, Modular Functions of
  One Variable II, Lecture Notes in Math. **349**, Springer (1973), 501--597.
* J. Tate, *Number theoretic background*, Automorphic Forms, Representations and $L$-Functions,
  Proc. Sympos. Pure Math. **33** (1979), Part 2, 3--26.
* P. Deligne, *La conjecture de Weil II*, Publ. Math. Inst. Hautes Études Sci. **52** (1980),
  137--252, doi:10.1007/BF02684780.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), 1645--1741, doi:10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*, Duke
  Math. J. **161** (2012), 2311--2413, doi:10.1215/00127094-1723706.
-/

open scoped Matrix Polynomial BigOperators

public section

noncomputable section

namespace PaperLib.SeedWeilDeligne

open Submodule
open scoped Matrix _root_.Polynomial
open PaperLib.GaloisLatticeReduction
open PaperLib.SeedEulerFactors PaperLib.SeedCompatibleSystem

/-! ### Section 1: Weil–Deligne Representations, Equivalences & Functorial Algebra -/

section WeilDeligneAlgebra

/-- Inertia subgroup `ker(deg)` attached to a Weil-group degree character
`deg : G →* Multiplicative ℤ`. -/
def inertiaKernel {G : Type*} [Group G] (deg : G →* Multiplicative ℤ) : Subgroup G :=
  deg.ker

/-- Membership in `inertiaKernel deg`. -/
@[simp]
lemma mem_inertiaKernel_iff {G : Type*} [Group G] (deg : G →* Multiplicative ℤ) (g : G) :
    g ∈ inertiaKernel deg ↔ Multiplicative.toAdd (deg g) = 0 := by
  change deg g = 1 ↔ _
  exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Multiplicative.toAdd.injective (by simpa using h)⟩

/-- **Local Weil–Deligne Representation**: a finite-dimensional linear representation
`rep : G →* GL N K` equipped with a nilpotent monodromy operator `monodromy : Matrix N N K`
satisfying `rep g * monodromy * (rep g)⁻¹ = q ^ (deg g) • monodromy` for all `g : G`. -/
@[ext]
structure SeedWDRep {G : Type*} [Group G] (deg : G →* Multiplicative ℤ) (q : ℕ)
    (K : Type*) [Field K] (N : Type*) [Fintype N] [DecidableEq N] where
  /-- Underlying Weil-group linear representation. -/
  rep : G →* GL N K
  /-- Nilpotent monodromy endomorphism `N`. -/
  monodromy : Matrix N N K
  /-- Nilpotency bound `N ^ (card N) = 0`. -/
  monodromy_pow_zero : monodromy ^ Fintype.card N = 0
  /-- Deligne–Tate Weil–Deligne intertwining relation. -/
  intertwine : ∀ g : G,
    (rep g : Matrix N N K) * monodromy * ((rep g)⁻¹ : GL N K).val =
      ((q : K) ^ Multiplicative.toAdd (deg g)) • monodromy

variable {G K L N N₁ N₂ : Type*} [Group G] [Field K] [Field L]
  [Fintype N] [DecidableEq N] [Fintype N₁] [DecidableEq N₁] [Fintype N₂] [DecidableEq N₂]
  {deg : G →* Multiplicative ℤ} {q : ℕ}

/-- Multiplication form of the Weil–Deligne intertwining relation:
`rep g * N = q ^ (deg g) • (N * rep g)`. -/
theorem SeedWDRep.mul_monodromy (WD : SeedWDRep deg q K N) (g : G) :
    (WD.rep g : Matrix N N K) * WD.monodromy =
      ((q : K) ^ Multiplicative.toAdd (deg g)) • (WD.monodromy * (WD.rep g : Matrix N N K)) := by
  have h := congrArg (· * (WD.rep g : Matrix N N K)) (WD.intertwine g)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.mul_one, Matrix.smul_mul] at h
  exact h

/-- The monodromy operator of any `SeedWDRep` is nilpotent. -/
theorem SeedWDRep.isNilpotent_monodromy (WD : SeedWDRep deg q K N) :
    IsNilpotent WD.monodromy :=
  ⟨Fintype.card N, WD.monodromy_pow_zero⟩

/-- **Weil–Deligne Equivalence**: a change of basis `matrix : GL N K` intertwining both `rep` and
`monodromy`. -/
@[ext]
structure SeedWDEquiv (WD₁ WD₂ : SeedWDRep deg q K N) where
  /-- Intertwining change-of-basis matrix. -/
  matrix : GL N K
  /-- Intertwining of the Weil-group representations. -/
  conj_rep : ∀ g : G, matrix * WD₁.rep g * matrix⁻¹ = WD₂.rep g
  /-- Intertwining of the monodromy operators. -/
  conj_monodromy :
    (matrix : Matrix N N K) * WD₁.monodromy * ((matrix⁻¹ : GL N K) : Matrix N N K) =
      WD₂.monodromy

/-- Reflexivity of `SeedWDEquiv`. -/
@[expose]
def SeedWDEquiv.refl (WD : SeedWDRep deg q K N) : SeedWDEquiv WD WD where
  matrix := 1
  conj_rep g := by simp
  conj_monodromy := by simp

@[simp]
lemma SeedWDEquiv.refl_matrix (WD : SeedWDRep deg q K N) :
    (SeedWDEquiv.refl WD).matrix = 1 := rfl

/-- Symmetry of `SeedWDEquiv`. -/
@[expose]
def SeedWDEquiv.symm {WD₁ WD₂ : SeedWDRep deg q K N} (e : SeedWDEquiv WD₁ WD₂) :
    SeedWDEquiv WD₂ WD₁ where
  matrix := e.matrix⁻¹
  conj_rep g := by
    rw [← e.conj_rep g, inv_inv]
    group
  conj_monodromy := by
    rw [← e.conj_monodromy, inv_inv, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]

@[simp]
lemma SeedWDEquiv.symm_matrix {WD₁ WD₂ : SeedWDRep deg q K N} (e : SeedWDEquiv WD₁ WD₂) :
    e.symm.matrix = e.matrix⁻¹ := rfl

/-- Transitivity of `SeedWDEquiv`. -/
@[expose]
def SeedWDEquiv.trans {WD₁ WD₂ WD₃ : SeedWDRep deg q K N}
    (e₁ : SeedWDEquiv WD₁ WD₂) (e₂ : SeedWDEquiv WD₂ WD₃) :
    SeedWDEquiv WD₁ WD₃ where
  matrix := e₂.matrix * e₁.matrix
  conj_rep g := by
    rw [mul_inv_rev, ← e₂.conj_rep g, ← e₁.conj_rep g]
    group
  conj_monodromy := by
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, ← e₂.conj_monodromy, ← e₁.conj_monodromy]
    simp only [Matrix.mul_assoc]

@[simp]
lemma SeedWDEquiv.trans_matrix {WD₁ WD₂ WD₃ : SeedWDRep deg q K N}
    (e₁ : SeedWDEquiv WD₁ WD₂) (e₂ : SeedWDEquiv WD₂ WD₃) :
    (e₁.trans e₂).matrix = e₂.matrix * e₁.matrix := rfl

/-- Equivalent Weil–Deligne representations have identical characteristic polynomials. -/
theorem SeedWDEquiv.charpoly_eq {WD₁ WD₂ : SeedWDRep deg q K N}
    (e : SeedWDEquiv WD₁ WD₂) (g : G) :
    (WD₁.rep g : Matrix N N K).charpoly = (WD₂.rep g : Matrix N N K).charpoly := by
  have h := congrArg Units.val (e.conj_rep g)
  rw [Units.val_mul, Units.val_mul] at h
  rw [← h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

/-- Equivalent Weil–Deligne representations have identical Frobenius Euler polynomials. -/
theorem SeedWDEquiv.eulerPoly_eq {WD₁ WD₂ : SeedWDRep deg q K N}
    (e : SeedWDEquiv WD₁ WD₂) (g : G) :
    eulerPoly (WD₁.rep g : Matrix N N K) = eulerPoly (WD₂.rep g : Matrix N N K) := by
  rw [eulerPoly_eq_reflect_charpoly, eulerPoly_eq_reflect_charpoly, e.charpoly_eq g]

/-- Equivalent Weil–Deligne representations have identical traces and determinants. -/
theorem SeedWDEquiv.trace_and_det_eq {WD₁ WD₂ : SeedWDRep deg q K N}
    (e : SeedWDEquiv WD₁ WD₂) (g : G) :
    (WD₁.rep g : Matrix N N K).trace = (WD₂.rep g : Matrix N N K).trace ∧
      (WD₁.rep g : Matrix N N K).det = (WD₂.rep g : Matrix N N K).det := by
  have hcp := e.charpoly_eq g
  have h1 := congrArg (fun P ↦ P.coeff 1) (e.eulerPoly_eq g)
  rw [coeff_eulerPoly_one, coeff_eulerPoly_one] at h1
  exact ⟨neg_inj.mp h1, by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hcp]⟩

/-- Monodromy vanishing is invariant under `SeedWDEquiv`. -/
theorem SeedWDEquiv.monodromy_eq_zero_iff {WD₁ WD₂ : SeedWDRep deg q K N}
    (e : SeedWDEquiv WD₁ WD₂) :
    WD₁.monodromy = 0 ↔ WD₂.monodromy = 0 :=
  ⟨fun h ↦ by rw [← e.conj_monodromy, h, Matrix.mul_zero, Matrix.zero_mul],
   fun h ↦ by rw [← e.symm.conj_monodromy, h, Matrix.mul_zero, Matrix.zero_mul]⟩

/-- Construct an unramified `SeedWDRep` (`N = 0`) sending `g ↦ Φ ^ (-deg g)`, so that any
geometric Frobenius (`deg s = -1`) acts by `Φ`. -/
@[expose]
def SeedWDRep.ofUnramifiedFrob (deg : G →* Multiplicative ℤ) (q : ℕ) (Φ : GL N K) :
    SeedWDRep deg q K N where
  rep :=
    { toFun := fun g ↦ Φ ^ (-Multiplicative.toAdd (deg g))
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        simp only [map_mul, toAdd_mul, neg_add, zpow_add] }
  monodromy := 0
  monodromy_pow_zero := by
    by_cases h0 : Fintype.card N = 0
    · have : IsEmpty N := Fintype.card_eq_zero_iff.mp h0
      exact Subsingleton.elim _ _
    · exact zero_pow h0
  intertwine _ := by simp

@[simp]
lemma SeedWDRep.ofUnramifiedFrob_rep (deg : G →* Multiplicative ℤ) (q : ℕ) (Φ : GL N K) (g : G) :
    (SeedWDRep.ofUnramifiedFrob deg q Φ).rep g = Φ ^ (-Multiplicative.toAdd (deg g)) := rfl

@[simp]
lemma SeedWDRep.ofUnramifiedFrob_monodromy (deg : G →* Multiplicative ℤ) (q : ℕ) (Φ : GL N K) :
    (SeedWDRep.ofUnramifiedFrob deg q Φ).monodromy = 0 := rfl

/-- Construct the diagonal unramified Satake `SeedWDRep` from a tuple of nonzero eigenvalues
`α : N → Kˣ`, with geometric Frobenius (`deg s = -1`) acting by `Matrix.diagonal (fun i ↦ α i)`. -/
@[expose]
def SeedWDRep.ofDiagSatake (deg : G →* Multiplicative ℤ) (q : ℕ) (α : N → Kˣ) :
    SeedWDRep deg q K N :=
  SeedWDRep.ofUnramifiedFrob deg q
    ⟨Matrix.diagonal (fun i ↦ (α i : K)), Matrix.diagonal (fun i ↦ ((α i)⁻¹ : K)),
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; simp,
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i; simp⟩

@[simp]
lemma SeedWDRep.ofDiagSatake_monodromy (deg : G →* Multiplicative ℤ) (q : ℕ) (α : N → Kˣ) :
    (SeedWDRep.ofDiagSatake deg q α).monodromy = 0 := rfl

/-- On any geometric Frobenius (`deg s = -1`), `ofDiagSatake` acts by `Matrix.diagonal α`. -/
lemma SeedWDRep.ofDiagSatake_rep_val_of_geom (deg : G →* Multiplicative ℤ) (q : ℕ) (α : N → Kˣ)
    {s : G} (hs : Multiplicative.toAdd (deg s) = -1) :
    ((SeedWDRep.ofDiagSatake deg q α).rep s : Matrix N N K) =
      Matrix.diagonal (fun i ↦ (α i : K)) := by
  simp [SeedWDRep.ofDiagSatake, hs]

/-- Field extension / ring-homomorphism base change of a `SeedWDRep`. -/
@[expose]
def SeedWDRep.map (φ : K →+* L) (WD : SeedWDRep deg q K N) : SeedWDRep deg q L N where
  rep := mapGLRep φ WD.rep
  monodromy := WD.monodromy.map φ
  monodromy_pow_zero := by
    rw [← Matrix.map_pow, WD.monodromy_pow_zero, Matrix.map_zero φ (map_zero φ)]
  intertwine g := by
    have h := congrArg (Matrix.map · φ) (WD.intertwine g)
    rw [Matrix.map_mul, Matrix.map_mul] at h
    have hsmul : (((q : K) ^ Multiplicative.toAdd (deg g)) • WD.monodromy).map φ =
        ((q : L) ^ Multiplicative.toAdd (deg g)) • WD.monodromy.map φ := by
      ext i j
      simp [Matrix.map_apply, map_zpow₀, map_natCast]
    have hinv : ((mapGLRep φ WD.rep g)⁻¹ : GL N L).val = ((WD.rep g)⁻¹ : GL N K).val.map φ := by
      rw [← map_inv, mapGLRep_val, map_inv]
    rw [mapGLRep_val, hinv, h, hsmul]

@[simp]
lemma SeedWDRep.map_rep (φ : K →+* L) (WD : SeedWDRep deg q K N) :
    (WD.map φ).rep = mapGLRep φ WD.rep := rfl

@[simp]
lemma SeedWDRep.map_monodromy (φ : K →+* L) (WD : SeedWDRep deg q K N) :
    (WD.map φ).monodromy = WD.monodromy.map φ := rfl

/-- Functorial transport of `SeedWDEquiv` along a field homomorphism `φ : K →+* L`. -/
def SeedWDEquiv.map (φ : K →+* L) {WD₁ WD₂ : SeedWDRep deg q K N} (e : SeedWDEquiv WD₁ WD₂) :
    SeedWDEquiv (WD₁.map φ) (WD₂.map φ) where
  matrix := Matrix.GeneralLinearGroup.map φ e.matrix
  conj_rep g := Units.ext <| by
    have h := congrArg (fun u : GL N K ↦ (u : Matrix N N K).map φ) (e.conj_rep g)
    rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul] at h
    have hmi : ((Matrix.GeneralLinearGroup.map φ e.matrix)⁻¹ : GL N L).val =
        ((e.matrix⁻¹ : GL N K) : Matrix N N K).map φ := by
      rw [← map_inv]; rfl
    rw [Units.val_mul, Units.val_mul, hmi]
    simpa [SeedWDRep.map_rep, mapGLRep_val] using h
  conj_monodromy := by
    have h := congrArg (Matrix.map · φ) e.conj_monodromy
    rw [Matrix.map_mul, Matrix.map_mul] at h
    have hmi : ((Matrix.GeneralLinearGroup.map φ e.matrix)⁻¹ : GL N L).val =
        ((e.matrix⁻¹ : GL N K) : Matrix N N K).map φ := by
      rw [← map_inv]; rfl
    rw [hmi]
    simpa [SeedWDRep.map_monodromy] using h

/-- Integer Tate twist `WD(m)` multiplying `rep g` by `q ^ (m * deg g)` and leaving `monodromy`
unchanged. -/
@[expose]
def SeedWDRep.tateTwist (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0) (m : ℤ) :
    SeedWDRep deg q K N :=
  let χ : G →* Kˣ :=
    { toFun := fun g ↦ Units.mk0 ((q : K) ^ (m * Multiplicative.toAdd (deg g)))
        (zpow_ne_zero _ hqK)
      map_one' := Units.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Units.ext <| by
        simp only [Units.val_mk0, Units.val_mul, map_mul, toAdd_mul, mul_add, zpow_add₀ hqK] }
  { rep := GaloisLatticeReduction.twistRep χ WD.rep
    monodromy := WD.monodromy
    monodromy_pow_zero := WD.monodromy_pow_zero
    intertwine := fun g ↦ by
      have hinv : ((GaloisLatticeReduction.twistRep χ WD.rep g)⁻¹ : GL N K).val =
          ((q : K) ^ (-(m * Multiplicative.toAdd (deg g)))) • ((WD.rep g)⁻¹ : GL N K).val := by
        rw [← map_inv, GaloisLatticeReduction.twistRep_val]
        simp [χ, map_inv]
      have hval : (GaloisLatticeReduction.twistRep χ WD.rep g : Matrix N N K) =
          ((q : K) ^ (m * Multiplicative.toAdd (deg g))) • (WD.rep g : Matrix N N K) := by
        rw [GaloisLatticeReduction.twistRep_val]; rfl
      rw [hval, hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← zpow_add₀ hqK, neg_add_cancel, zpow_zero, one_smul]
      exact WD.intertwine g }

@[simp]
lemma SeedWDRep.tateTwist_monodromy (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0) (m : ℤ) :
    (WD.tateTwist hqK m).monodromy = WD.monodromy := rfl

/-- Explicit matrix value of `(WD.tateTwist hqK m).rep g`. -/
lemma SeedWDRep.tateTwist_rep_val (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0) (m : ℤ) (g : G) :
    ((WD.tateTwist hqK m).rep g : Matrix N N K) =
      ((q : K) ^ (m * Multiplicative.toAdd (deg g))) • (WD.rep g : Matrix N N K) := by
  change (GaloisLatticeReduction.twistRep _ WD.rep g : Matrix N N K) = _
  rw [GaloisLatticeReduction.twistRep_val]; rfl

@[simp]
lemma SeedWDRep.tateTwist_zero (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0) :
    WD.tateTwist hqK 0 = WD := by
  ext g i j
  · simp [SeedWDRep.tateTwist_rep_val]
  · rfl

/-- Composition law for integer Tate twists on `SeedWDRep`. -/
theorem SeedWDRep.tateTwist_tateTwist (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0) (m₁ m₂ : ℤ) :
    (WD.tateTwist hqK m₁).tateTwist hqK m₂ = WD.tateTwist hqK (m₁ + m₂) := by
  ext g i j
  · simp only [SeedWDRep.tateTwist_rep_val, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      ← zpow_add₀ hqK]
    congr 2; ring
  · rfl

/-- Local Euler polynomial transformation under Tate twist `WD(m)`. -/
theorem SeedWDRep.eulerPoly_tateTwist (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0) (m : ℤ)
    (g : G) :
    eulerPoly ((WD.tateTwist hqK m).rep g : Matrix N N K) =
      (eulerPoly (WD.rep g : Matrix N N K)).comp
        (Polynomial.C ((q : K) ^ (m * Multiplicative.toAdd (deg g))) * Polynomial.X) := by
  rw [SeedWDRep.tateTwist_rep_val, eulerPoly_smul]

/-- Contragredient dual Weil–Deligne representation `(dualRep WD.rep, -WD.monodromyᵀ)`. -/
@[expose]
def SeedWDRep.dual (WD : SeedWDRep deg q K N) : SeedWDRep deg q K N where
  rep := dualRep WD.rep
  monodromy := -WD.monodromyᵀ
  monodromy_pow_zero := by
    rw [neg_pow, ← Matrix.transpose_pow, WD.monodromy_pow_zero, Matrix.transpose_zero, mul_zero]
  intertwine g := by
    have hl : ((WD.rep g)⁻¹ : GL N K).valᵀ * (WD.rep g : Matrix N N K)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
    have hinv_rep : ((WD.rep g⁻¹ : GL N K) : Matrix N N K) = ((WD.rep g)⁻¹ : GL N K).val := by
      rw [map_inv]
    rw [dualRep_val, ← map_inv, dualRep_val, inv_inv, hinv_rep, Matrix.mul_neg, Matrix.neg_mul,
      smul_neg]
    by_cases hcq : ((q : K) ^ Multiplicative.toAdd (deg g)) = 0
    · have h0 := WD.intertwine g
      rw [hcq, zero_smul] at h0
      have hN0 : WD.monodromy = 0 := by
        have h1 := congrArg (fun M ↦ ((WD.rep g)⁻¹ : GL N K).val * M * (WD.rep g : Matrix N N K))
          h0
        simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
        have hl' : ((WD.rep g)⁻¹ : GL N K).val * (WD.rep g : Matrix N N K) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc WD.monodromy
            = (((WD.rep g)⁻¹ : GL N K).val * (WD.rep g : Matrix N N K)) * WD.monodromy *
                (((WD.rep g)⁻¹ : GL N K).val * (WD.rep g : Matrix N N K)) := by
                rw [hl', Matrix.one_mul, Matrix.mul_one]
          _ = ((WD.rep g)⁻¹ : GL N K).val *
                ((WD.rep g : Matrix N N K) * WD.monodromy * ((WD.rep g)⁻¹ : GL N K).val) *
                (WD.rep g : Matrix N N K) := by simp only [Matrix.mul_assoc]
          _ = 0 := h1
      simp [hN0]
    · have h := congrArg Matrix.transpose (WD.intertwine g⁻¹)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul, map_inv WD.rep,
        inv_inv, map_inv deg, toAdd_inv, zpow_neg] at h
      have hmul := congrArg (fun M ↦ ((q : K) ^ Multiplicative.toAdd (deg g)) • M) h
      rw [smul_smul, mul_inv_cancel₀ hcq, one_smul] at hmul
      have h' := congrArg (fun M ↦ ((WD.rep g)⁻¹ : GL N K).valᵀ * M * (WD.rep g : Matrix N N K)ᵀ)
        hmul.symm
      simp only [Matrix.mul_smul, Matrix.smul_mul] at h'
      have hsimp : ((WD.rep g)⁻¹ : GL N K).valᵀ *
          ((WD.rep g : Matrix N N K)ᵀ * (WD.monodromyᵀ * ((WD.rep g)⁻¹ : GL N K).valᵀ)) *
          (WD.rep g : Matrix N N K)ᵀ = WD.monodromyᵀ := by
        calc _ = (((WD.rep g)⁻¹ : GL N K).valᵀ * (WD.rep g : Matrix N N K)ᵀ) * WD.monodromyᵀ *
              (((WD.rep g)⁻¹ : GL N K).valᵀ * (WD.rep g : Matrix N N K)ᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = WD.monodromyᵀ := by rw [hl, Matrix.one_mul, Matrix.mul_one]
      rw [hsimp] at h'
      exact congrArg Neg.neg h'

@[simp]
lemma SeedWDRep.dual_rep (WD : SeedWDRep deg q K N) : WD.dual.rep = dualRep WD.rep := rfl

@[simp]
lemma SeedWDRep.dual_monodromy (WD : SeedWDRep deg q K N) : WD.dual.monodromy = -WD.monodromyᵀ :=
  rfl

@[simp]
lemma SeedWDRep.dual_dual (WD : SeedWDRep deg q K N) : WD.dual.dual = WD := by
  ext g i j
  · simp [dualRep_dualRep]
  · simp

/-- Euler polynomial of the contragredient dual `WD.dual`. -/
theorem SeedWDRep.eulerPoly_dual (WD : SeedWDRep deg q K N) (g : G) :
    eulerPoly (WD.dual.rep g : Matrix N N K) =
      Polynomial.C ((-1 : K) ^ Fintype.card N * Ring.inverse (WD.rep g : Matrix N N K).det) *
        (WD.rep g : Matrix N N K).charpoly :=
  eulerPoly_dualRep WD.rep g

/-- Block-diagonal direct sum of two Weil–Deligne representations. -/
@[expose]
def SeedWDRep.directSum (WD₁ : SeedWDRep deg q K N₁) (WD₂ : SeedWDRep deg q K N₂) :
    SeedWDRep deg q K (N₁ ⊕ N₂) where
  rep := directSumRep WD₁.rep WD₂.rep
  monodromy := Matrix.fromBlocks WD₁.monodromy 0 0 WD₂.monodromy
  monodromy_pow_zero := by
    have hpow : ∀ m : ℕ, (Matrix.fromBlocks WD₁.monodromy 0 0 WD₂.monodromy) ^ m =
        Matrix.fromBlocks (WD₁.monodromy ^ m) 0 0 (WD₂.monodromy ^ m) := fun m ↦ by
      induction m with
      | zero => exact Matrix.fromBlocks_one.symm
      | succ m ih =>
        rw [pow_succ, ih, Matrix.fromBlocks_multiply]
        simp [pow_succ]
    rw [hpow, Fintype.card_sum]
    have h1 : WD₁.monodromy ^ (Fintype.card N₁ + Fintype.card N₂) = 0 := by
      rw [pow_add, WD₁.monodromy_pow_zero, zero_mul]
    have h2 : WD₂.monodromy ^ (Fintype.card N₁ + Fintype.card N₂) = 0 := by
      rw [pow_add, WD₂.monodromy_pow_zero, mul_zero]
    rw [h1, h2, Matrix.fromBlocks_zero]
  intertwine g := by
    have hinv : ((directSumRep WD₁.rep WD₂.rep g)⁻¹ : GL (N₁ ⊕ N₂) K).val =
        Matrix.fromBlocks ((WD₁.rep g)⁻¹ : GL N₁ K).val 0 0 ((WD₂.rep g)⁻¹ : GL N₂ K).val := by
      rw [← map_inv, directSumRep_val, map_inv, map_inv]
    rw [directSumRep_val, hinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, WD₁.intertwine g,
      WD₂.intertwine g, Matrix.fromBlocks_smul, smul_zero]

@[simp]
lemma SeedWDRep.directSum_rep (WD₁ : SeedWDRep deg q K N₁) (WD₂ : SeedWDRep deg q K N₂) :
    (WD₁.directSum WD₂).rep = directSumRep WD₁.rep WD₂.rep := rfl

@[simp]
lemma SeedWDRep.directSum_monodromy (WD₁ : SeedWDRep deg q K N₁) (WD₂ : SeedWDRep deg q K N₂) :
    (WD₁.directSum WD₂).monodromy = Matrix.fromBlocks WD₁.monodromy 0 0 WD₂.monodromy := rfl

/-- Multiplicativity of Frobenius Euler polynomials on `SeedWDRep.directSum`. -/
theorem SeedWDRep.eulerPoly_directSum (WD₁ : SeedWDRep deg q K N₁) (WD₂ : SeedWDRep deg q K N₂)
    (g : G) :
    eulerPoly ((WD₁.directSum WD₂).rep g : Matrix (N₁ ⊕ N₂) (N₁ ⊕ N₂) K) =
      eulerPoly (WD₁.rep g : Matrix N₁ N₁ K) * eulerPoly (WD₂.rep g : Matrix N₂ N₂ K) :=
  eulerPoly_directSumRep WD₁.rep WD₂.rep g

/-- Finite base-change restriction of a `SeedWDRep` to a subgroup `H ≤ G` of residue inertia degree
`f`, upgrading `q ↦ q ^ f` when `deg h = f * deg' h`. -/
@[expose]
def SeedWDRep.baseChange (WD : SeedWDRep deg q K N) (f : ℕ) (H : Subgroup G)
    (deg' : H →* Multiplicative ℤ)
    (hdeg : ∀ h : H, Multiplicative.toAdd (deg h.1) = (f : ℤ) * Multiplicative.toAdd (deg' h)) :
    SeedWDRep deg' (q ^ f) K N where
  rep := WD.rep.comp H.subtype
  monodromy := WD.monodromy
  monodromy_pow_zero := WD.monodromy_pow_zero
  intertwine h := by
    have hi := WD.intertwine h.1
    rw [hdeg h, zpow_mul, zpow_natCast, ← Nat.cast_pow] at hi
    exact hi

@[simp]
lemma SeedWDRep.baseChange_rep (WD : SeedWDRep deg q K N) (f : ℕ) (H : Subgroup G)
    (deg' : H →* Multiplicative ℤ)
    (hdeg : ∀ h : H, Multiplicative.toAdd (deg h.1) = (f : ℤ) * Multiplicative.toAdd (deg' h)) :
    (WD.baseChange f H deg' hdeg).rep = WD.rep.comp H.subtype := rfl

@[simp]
lemma SeedWDRep.baseChange_monodromy (WD : SeedWDRep deg q K N) (f : ℕ) (H : Subgroup G)
    (deg' : H →* Multiplicative ℤ)
    (hdeg : ∀ h : H, Multiplicative.toAdd (deg h.1) = (f : ℤ) * Multiplicative.toAdd (deg' h)) :
    (WD.baseChange f H deg' hdeg).monodromy = WD.monodromy := rfl

end WeilDeligneAlgebra

/-! ### Section 2: Unramifiedness, Local $L$-Factors & Deligne–Caraiani Purity Vanishing -/

section LocalEulerAndPurity

variable {G K N N₁ N₂ : Type*} [Group G] [Field K]
  [Fintype N] [DecidableEq N] [Fintype N₁] [DecidableEq N₁] [Fintype N₂] [DecidableEq N₂]
  {deg : G →* Multiplicative ℤ} {q : ℕ}

/-- A `SeedWDRep` is unramified if `rep` is trivial on `inertiaKernel deg` and `monodromy = 0`. -/
@[expose]
def SeedWDRep.IsUnramified (WD : SeedWDRep deg q K N) : Prop :=
  (∀ g ∈ inertiaKernel deg, WD.rep g = 1) ∧ WD.monodromy = 0

/-- `ofUnramifiedFrob` is always unramified. -/
theorem SeedWDRep.isUnramified_ofUnramifiedFrob (deg : G →* Multiplicative ℤ) (q : ℕ)
    (Φ : GL N K) : (SeedWDRep.ofUnramifiedFrob deg q Φ).IsUnramified :=
  ⟨fun g hg ↦ by simp [(mem_inertiaKernel_iff deg g).mp hg], rfl⟩

/-- `ofDiagSatake` is always unramified. -/
theorem SeedWDRep.isUnramified_ofDiagSatake (deg : G →* Multiplicative ℤ) (q : ℕ) (α : N → Kˣ) :
    (SeedWDRep.ofDiagSatake deg q α).IsUnramified :=
  SeedWDRep.isUnramified_ofUnramifiedFrob deg q _

/-- Unramifiedness is invariant under `SeedWDEquiv`. -/
theorem SeedWDEquiv.isUnramified_iff {WD₁ WD₂ : SeedWDRep deg q K N} (e : SeedWDEquiv WD₁ WD₂) :
    WD₁.IsUnramified ↔ WD₂.IsUnramified := by
  refine ⟨fun ⟨hu, hN⟩ ↦ ⟨fun g hg ↦ ?_, e.monodromy_eq_zero_iff.mp hN⟩,
    fun ⟨hu, hN⟩ ↦ ⟨fun g hg ↦ ?_, e.monodromy_eq_zero_iff.mpr hN⟩⟩
  · rw [← e.conj_rep g, hu g hg, mul_one, mul_inv_cancel]
  · rw [← e.symm.conj_rep g, hu g hg, mul_one, mul_inv_cancel]

/-- The monodromy-inertia invariant subspace `V^I ∩ ker(N)` of a `SeedWDRep`. -/
def SeedWDRep.monodromyInertiaInv (WD : SeedWDRep deg q K N) : Submodule K (N → K) :=
  fixedSubmodule WD.rep (inertiaKernel deg) ⊓ LinearMap.ker (Matrix.toLin' WD.monodromy)

/-- Membership characterization for `WD.monodromyInertiaInv`. -/
lemma SeedWDRep.mem_monodromyInertiaInv_iff (WD : SeedWDRep deg q K N) (v : N → K) :
    v ∈ WD.monodromyInertiaInv ↔
      (∀ s ∈ inertiaKernel deg, (WD.rep s : Matrix N N K) *ᵥ v = v) ∧ WD.monodromy *ᵥ v = 0 := by
  change v ∈ fixedSubmodule WD.rep (inertiaKernel deg) ∧ Matrix.toLin' WD.monodromy v = 0 ↔ _
  rw [mem_fixedSubmodule_iff, Matrix.toLin'_apply]

/-- For `(q : K) ≠ 0`, `WD.monodromyInertiaInv` is stable under `WD.rep g` for every `g : G`. -/
theorem SeedWDRep.monodromyInertiaInv_invariant (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0)
    (g : G) {v : N → K} (hv : v ∈ WD.monodromyInertiaInv) :
    (WD.rep g : Matrix N N K) *ᵥ v ∈ WD.monodromyInertiaInv := by
  rw [WD.mem_monodromyInertiaInv_iff] at hv ⊢
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hconj : g⁻¹ * s * g ∈ inertiaKernel deg := by
      rw [mem_inertiaKernel_iff] at hs ⊢
      simp [map_mul, map_inv, hs]
    have h1 := hv.1 (g⁻¹ * s * g) hconj
    have h2 := congrArg ((WD.rep g : Matrix N N K) *ᵥ ·) h1
    simp only [map_mul, map_inv, Units.val_mul, Matrix.mulVec_mulVec] at h2
    have hcancel : (WD.rep g : Matrix N N K) *
        (((WD.rep g)⁻¹ : GL N K).val * (WD.rep s : Matrix N N K) * (WD.rep g : Matrix N N K)) =
        (WD.rep s : Matrix N N K) * (WD.rep g : Matrix N N K) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mul]
    rw [hcancel] at h2
    simpa [Matrix.mulVec_mulVec] using h2
  · have hm := congrArg (· *ᵥ v) (WD.mul_monodromy g)
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv.2,
      Matrix.mulVec_zero] at hm
    have hne : ((q : K) ^ Multiplicative.toAdd (deg g)) ≠ 0 := zpow_ne_zero _ hqK
    exact smul_eq_zero.mp hm.symm |>.resolve_left hne

/-- If `WD` is unramified, `WD.monodromyInertiaInv = ⊤`. -/
theorem SeedWDRep.monodromyInertiaInv_eq_top_of_isUnramified {WD : SeedWDRep deg q K N}
    (hu : WD.IsUnramified) : WD.monodromyInertiaInv = ⊤ :=
  eq_top_iff'.mpr fun v ↦ (WD.mem_monodromyInertiaInv_iff v).mpr
    ⟨fun s hs ↦ by rw [hu.1 s hs, Units.val_one, Matrix.one_mulVec],
     by rw [hu.2, Matrix.zero_mulVec]⟩

/-- The induced endomorphism of `WD.rep frob` restricted to `WD.monodromyInertiaInv`. -/
def SeedWDRep.frobOnInv (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0) (frob : G) :
    Module.End K WD.monodromyInertiaInv :=
  (Matrix.toLin' (WD.rep frob : Matrix N N K)).restrict fun _ hv ↦
    WD.monodromyInertiaInv_invariant hqK frob hv

/-- **Canonical Basis-Free Local $L$-Factor Polynomial**:
`det(1 - X · WD.rep frob | V^I ∩ ker N)`, defined as the reflection of the characteristic
polynomial of `WD.frobOnInv hqK frob`. -/
def SeedWDRep.localEulerPoly (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0) (frob : G) : K[X] :=
  Polynomial.reflect (Module.finrank K WD.monodromyInertiaInv) (WD.frobOnInv hqK frob).charpoly

/-- For an unramified `SeedWDRep`, `WD.localEulerPoly hqK frob` equals `eulerPoly (WD.rep frob)`. -/
theorem SeedWDRep.localEulerPoly_eq_eulerPoly_of_isUnramified {WD : SeedWDRep deg q K N}
    (hqK : (q : K) ≠ 0) (hu : WD.IsUnramified) (frob : G) :
    WD.localEulerPoly hqK frob = eulerPoly (WD.rep frob : Matrix N N K) := by
  have htop : WD.monodromyInertiaInv = ⊤ := WD.monodromyInertiaInv_eq_top_of_isUnramified hu
  let e : WD.monodromyInertiaInv ≃ₗ[K] (N → K) :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  have hconj : e.conj (WD.frobOnInv hqK frob) = Matrix.toLin' (WD.rep frob : Matrix N N K) :=
    LinearMap.ext fun _ ↦ rfl
  have hcp : (WD.frobOnInv hqK frob).charpoly = (WD.rep frob : Matrix N N K).charpoly := by
    rw [← Matrix.charpoly_toLin', ← hconj, LinearEquiv.charpoly_conj]
  have hdim : Module.finrank K WD.monodromyInertiaInv = Fintype.card N := by
    rw [e.finrank_eq, Module.finrank_pi]
  rw [SeedWDRep.localEulerPoly, hdim, hcp, eulerPoly_eq_reflect_charpoly]

/-- `WD.localEulerPoly` depends only on `deg frob` (independent of the choice of Frobenius lift). -/
theorem SeedWDRep.localEulerPoly_eq_of_deg_eq (WD : SeedWDRep deg q K N) (hqK : (q : K) ≠ 0)
    {frob₁ frob₂ : G} (hdeg : deg frob₁ = deg frob₂) :
    WD.localEulerPoly hqK frob₁ = WD.localEulerPoly hqK frob₂ := by
  have hEnd : WD.frobOnInv hqK frob₁ = WD.frobOnInv hqK frob₂ :=
    LinearMap.ext fun ⟨v, hv⟩ ↦ Subtype.ext <| by
      change ((WD.rep frob₁ : Matrix N N K) *ᵥ v) = ((WD.rep frob₂ : Matrix N N K) *ᵥ v)
      have hmem : frob₂⁻¹ * frob₁ ∈ inertiaKernel deg := by
        rw [mem_inertiaKernel_iff, map_mul, map_inv, hdeg, inv_mul_cancel]; rfl
      have hfix := ((WD.mem_monodromyInertiaInv_iff v).mp hv).1 _ hmem
      have h2 := congrArg ((WD.rep frob₂ : Matrix N N K) *ᵥ ·) hfix
      simp only [map_mul, map_inv, Units.val_mul, Matrix.mulVec_mulVec] at h2
      have hcancel : (WD.rep frob₂ : Matrix N N K) *
          (((WD.rep frob₂)⁻¹ : GL N K).val * (WD.rep frob₁ : Matrix N N K)) =
          (WD.rep frob₁ : Matrix N N K) := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      rw [hcancel] at h2; exact h2
  rw [SeedWDRep.localEulerPoly, SeedWDRep.localEulerPoly, hEnd]

/-- `WD.localEulerPoly` is invariant under `SeedWDEquiv`. -/
theorem SeedWDRep.localEulerPoly_congr {WD₁ WD₂ : SeedWDRep deg q K N}
    (e : SeedWDEquiv WD₁ WD₂) (hqK : (q : K) ≠ 0) (frob : G) :
    WD₁.localEulerPoly hqK frob = WD₂.localEulerPoly hqK frob := by
  have hmaps : ∀ v ∈ WD₁.monodromyInertiaInv,
      (e.matrix : Matrix N N K) *ᵥ v ∈ WD₂.monodromyInertiaInv := fun v hv ↦ by
    rw [WD₁.mem_monodromyInertiaInv_iff] at hv
    rw [WD₂.mem_monodromyInertiaInv_iff]
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [← e.conj_rep s, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, Units.val_mul,
        ← Matrix.mulVec_mulVec, hv.1 s hs]
    · rw [← e.conj_monodromy, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv.2,
        Matrix.mulVec_zero]
  have hmaps_inv : ∀ v ∈ WD₂.monodromyInertiaInv,
      ((e.matrix⁻¹ : GL N K) : Matrix N N K) *ᵥ v ∈ WD₁.monodromyInertiaInv := fun v hv ↦ by
    rw [WD₂.mem_monodromyInertiaInv_iff] at hv
    rw [WD₁.mem_monodromyInertiaInv_iff]
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [← e.symm.conj_rep s, SeedWDEquiv.symm_matrix, Units.val_mul, inv_inv,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.mul_one, Units.val_mul,
        ← Matrix.mulVec_mulVec, hv.1 s hs]
    · rw [← e.symm.conj_monodromy, SeedWDEquiv.symm_matrix, inv_inv, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hv.2, Matrix.mulVec_zero]
  let φ : WD₁.monodromyInertiaInv ≃ₗ[K] WD₂.monodromyInertiaInv :=
    LinearEquiv.ofLinearMap
      (((Matrix.toLin' (e.matrix : Matrix N N K)).comp WD₁.monodromyInertiaInv.subtype).codRestrict
        WD₂.monodromyInertiaInv (fun x ↦ hmaps x.1 x.2))
      (((Matrix.toLin' ((e.matrix⁻¹ : GL N K) : Matrix N N K)).comp
        WD₂.monodromyInertiaInv.subtype).codRestrict
        WD₁.monodromyInertiaInv (fun x ↦ hmaps_inv x.1 x.2))
      (LinearMap.ext fun x ↦ Subtype.ext <| by
        change (e.matrix : Matrix N N K) *ᵥ (((e.matrix⁻¹ : GL N K) : Matrix N N K) *ᵥ x.1) = x.1
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec])
      (LinearMap.ext fun x ↦ Subtype.ext <| by
        change ((e.matrix⁻¹ : GL N K) : Matrix N N K) *ᵥ ((e.matrix : Matrix N N K) *ᵥ x.1) = x.1
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec])
  have hconj : φ.conj (WD₁.frobOnInv hqK frob) = WD₂.frobOnInv hqK frob :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      change (e.matrix : Matrix N N K) *ᵥ
          ((WD₁.rep frob : Matrix N N K) *ᵥ (((e.matrix⁻¹ : GL N K) : Matrix N N K) *ᵥ x.1)) =
        (WD₂.rep frob : Matrix N N K) *ᵥ x.1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
        e.conj_rep frob]
  rw [SeedWDRep.localEulerPoly, SeedWDRep.localEulerPoly, φ.finrank_eq, ← hconj,
    LinearEquiv.charpoly_conj]

/-- **Weil Purity Predicate for `SeedWDRep`**: `WD` is pure of weight `w_wt : ℝ` at `frob` along
`ι : K →+* ℂ` if every complex root of `(WD.rep frob).charpoly.map ι` has modulus
`q ^ (w_wt / 2)`. -/
@[expose]
def SeedWDRep.IsPureAt (WD : SeedWDRep deg q K N) (w_wt : ℝ) (ι : K →+* ℂ) (frob : G) : Prop :=
  IsPureOfWeight q w_wt ((WD.rep frob : Matrix N N K).charpoly.map ι)

/-- **Monodromy Shift on Generalized Eigenspaces**: if `v` lies in the `μ`-generalized eigenspace
of `WD.rep g`, then `WD.monodromy *ᵥ v` lies in the `(q ^ deg g * μ)`-generalized eigenspace. -/
theorem SeedWDRep.monodromy_mapsTo_maxGenEigenspace (WD : SeedWDRep deg q K N) (g : G) (μ : K)
    {v : N → K}
    (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' (WD.rep g : Matrix N N K)) μ) :
    WD.monodromy *ᵥ v ∈ Module.End.maxGenEigenspace (Matrix.toLin' (WD.rep g : Matrix N N K))
      (((q : K) ^ Multiplicative.toAdd (deg g)) * μ) := by
  let f : Module.End K (N → K) := Matrix.toLin' (WD.rep g : Matrix N N K)
  let Nop : Module.End K (N → K) := Matrix.toLin' WD.monodromy
  let c : K := (q : K) ^ Multiplicative.toAdd (deg g)
  have hcomm : f ∘ₗ Nop = c • (Nop ∘ₗ f) := LinearMap.ext fun x ↦ by
    change (WD.rep g : Matrix N N K) *ᵥ (WD.monodromy *ᵥ x) =
      c • (WD.monodromy *ᵥ ((WD.rep g : Matrix N N K) *ᵥ x))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, WD.mul_monodromy g, Matrix.smul_mulVec]
  have hshift : ∀ k : ℕ,
      ((f - algebraMap K (Module.End K (N → K)) (c * μ)) ^ k) ∘ₗ Nop =
        (c ^ k) • (Nop ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ) ^ k) := fun k ↦ by
    induction k with
    | zero => exact LinearMap.ext fun x ↦ by simp
    | succ k ih =>
      have h1 : (f - algebraMap K (Module.End K (N → K)) (c * μ)) ∘ₗ Nop =
          c • (Nop ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ)) := LinearMap.ext fun x ↦ by
        have hfx := LinearMap.congr_fun hcomm x
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.algebraMap_end_apply, map_sub, map_smul] at hfx ⊢
        rw [hfx, smul_sub, smul_smul]
      calc ((f - algebraMap K (Module.End K (N → K)) (c * μ)) ^ (k + 1)) ∘ₗ Nop
          = (f - algebraMap K (Module.End K (N → K)) (c * μ)) ∘ₗ
              (((f - algebraMap K (Module.End K (N → K)) (c * μ)) ^ k) ∘ₗ Nop) := by
              rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
        _ = (f - algebraMap K (Module.End K (N → K)) (c * μ)) ∘ₗ
              ((c ^ k) • (Nop ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ) ^ k)) := by rw [ih]
        _ = (c ^ k) • (((f - algebraMap K (Module.End K (N → K)) (c * μ)) ∘ₗ Nop) ∘ₗ
              (f - algebraMap K (Module.End K (N → K)) μ) ^ k) := by
              rw [LinearMap.comp_smul, LinearMap.comp_assoc]
        _ = (c ^ k) • ((c • (Nop ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ))) ∘ₗ
              (f - algebraMap K (Module.End K (N → K)) μ) ^ k) := by rw [h1]
        _ = (c ^ (k + 1)) • (Nop ∘ₗ (f - algebraMap K (Module.End K (N → K)) μ) ^ (k + 1)) := by
              rw [LinearMap.smul_comp, smul_smul, pow_succ, pow_succ', Module.End.mul_eq_comp,
                LinearMap.comp_assoc]
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have hkx := LinearMap.congr_fun (hshift k) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one] at hkx
  change ((f - (c * μ) • 1) ^ k) (Nop v) = 0
  rw [hkx, hk, map_zero, smul_zero]

/-- **Eigenvalue Ratio Witness from Nonzero Monodromy**: over an algebraically closed field `K`,
if `WD.monodromy ≠ 0`, then for every `g : G` there exists `μ : K` such that both `μ` and
`(q ^ deg g) * μ` are roots of `(WD.rep g).charpoly`. -/
theorem SeedWDRep.exists_eigenvalue_shift_of_monodromy_ne_zero [IsAlgClosed K]
    (WD : SeedWDRep deg q K N) (hN : WD.monodromy ≠ 0) (g : G) :
    ∃ μ : K, (WD.rep g : Matrix N N K).charpoly.IsRoot μ ∧
      (WD.rep g : Matrix N N K).charpoly.IsRoot (((q : K) ^ Multiplicative.toAdd (deg g)) * μ) := by
  let f : Module.End K (N → K) := Matrix.toLin' (WD.rep g : Matrix N N K)
  have hN_lin : ∃ v : N → K, WD.monodromy *ᵥ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hN (Matrix.ext_iff_mulVec.mpr fun v ↦ by rw [h v, Matrix.zero_mulVec])
  obtain ⟨v₀, hv₀⟩ := hN_lin
  have hmem_sup : v₀ ∈ ⨆ μ : K, f.maxGenEigenspace μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top f]; trivial
  have hex : ∃ μ : K, ∃ v ∈ f.maxGenEigenspace μ, WD.monodromy *ᵥ v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle : (⨆ μ : K, f.maxGenEigenspace μ) ≤ LinearMap.ker (Matrix.toLin' WD.monodromy) :=
      iSup_le fun μ v hv ↦ hall μ v hv
    exact hv₀ (hle hmem_sup)
  obtain ⟨μ, v, hv_mem, hNv_ne⟩ := hex
  have hv_ne : v ≠ 0 := fun h0 ↦ hNv_ne (by rw [h0, Matrix.mulVec_zero])
  have hNv_mem := WD.monodromy_mapsTo_maxGenEigenspace g μ hv_mem
  have hroot : ∀ ν : K, (∃ w ∈ f.maxGenEigenspace ν, w ≠ 0) →
      (WD.rep g : Matrix N N K).charpoly.IsRoot ν := fun ν ⟨w, hw, hw0⟩ ↦ by
    have hne_bot : f.maxGenEigenspace ν ≠ ⊥ := fun hbot ↦ hw0 ((Submodule.mem_bot K).mp (hbot ▸ hw))
    have hpos : 0 < Module.finrank K (f.maxGenEigenspace ν) :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne_bot)
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin'] at hpos
    exact (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).mp hpos
  exact ⟨μ, hroot μ ⟨v, hv_mem, hv_ne⟩, hroot _ ⟨WD.monodromy *ᵥ v, hNv_mem, hNv_ne⟩⟩

/-- **Deligne–Caraiani Weight-Monodromy Purity Vanishing**: over an algebraically closed field `K`,
if `q ≥ 2`, `deg frob ≠ 0`, and `WD` is pure of any single weight `w_wt : ℝ` at `frob` along
`ι : K →+* ℂ`, then the monodromy operator necessarily vanishes (`WD.monodromy = 0`). -/
theorem SeedWDRep.monodromy_eq_zero_of_isPureAt [IsAlgClosed K] (WD : SeedWDRep deg q K N)
    (hq : 2 ≤ q) {w_wt : ℝ} (ι : K →+* ℂ) (frob : G)
    (hdeg : Multiplicative.toAdd (deg frob) ≠ 0) (hpure : WD.IsPureAt w_wt ι frob) :
    WD.monodromy = 0 := by
  by_contra hN
  obtain ⟨μ, hμ, hcμ⟩ := WD.exists_eigenvalue_shift_of_monodromy_ne_zero hN frob
  have hmap_root : ∀ x : K, (WD.rep frob : Matrix N N K).charpoly.IsRoot x →
      ((WD.rep frob : Matrix N N K).charpoly.map ι).IsRoot (ι x) := fun x hx ↦ by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_apply, hx, map_zero]
  have hn1 : ‖ι μ‖ = (q : ℝ) ^ (w_wt / 2) := hpure (ι μ) (hmap_root μ hμ)
  have hn2 : ‖ι (((q : K) ^ Multiplicative.toAdd (deg frob)) * μ)‖ = (q : ℝ) ^ (w_wt / 2) :=
    hpure _ (hmap_root _ hcμ)
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqgt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq_norm : ‖ι ((q : K) ^ Multiplicative.toAdd (deg frob))‖ =
      (q : ℝ) ^ (Multiplicative.toAdd (deg frob) : ℤ) := by
    rw [map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast]
  rw [map_mul, norm_mul, hq_norm, hn1] at hn2
  have hpow_eq : (q : ℝ) ^ (Multiplicative.toAdd (deg frob) : ℤ) = 1 :=
    mul_right_cancel₀ (Real.rpow_pos_of_pos hqpos (w_wt / 2)).ne' (by simpa using hn2)
  have hzero : (Multiplicative.toAdd (deg frob) : ℤ) = 0 := by
    have hr : (q : ℝ) ^ ((Multiplicative.toAdd (deg frob) : ℤ) : ℝ) = (q : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_intCast, Real.rpow_zero]; exact hpow_eq
    exact_mod_cast Real.rpow_right_inj hqpos hqgt1.ne' |>.mp hr
  exact hdeg hzero

/-- Weil purity is invariant under `SeedWDEquiv`. -/
theorem SeedWDRep.isPureAt_congr {WD₁ WD₂ : SeedWDRep deg q K N} (e : SeedWDEquiv WD₁ WD₂)
    (w_wt : ℝ) (ι : K →+* ℂ) (frob : G) :
    WD₁.IsPureAt w_wt ι frob ↔ WD₂.IsPureAt w_wt ι frob := by
  change IsPureOfWeight q w_wt ((WD₁.rep frob : Matrix N N K).charpoly.map ι) ↔
    IsPureOfWeight q w_wt ((WD₂.rep frob : Matrix N N K).charpoly.map ι)
  rw [e.charpoly_eq frob]

/-- Tate twist `WD(m)` shifts Weil purity weight by `2 * m * deg frob`. -/
theorem SeedWDRep.isPureAt_tateTwist (WD : SeedWDRep deg q K N) (hq : 0 < q) (hqK : (q : K) ≠ 0)
    (m : ℤ) {w_wt : ℝ} (ι : K →+* ℂ) (frob : G) (hpure : WD.IsPureAt w_wt ι frob) :
    (WD.tateTwist hqK m).IsPureAt
      (w_wt + 2 * (m : ℝ) * ((Multiplicative.toAdd (deg frob) : ℤ) : ℝ)) ι frob := by
  let c : K := (q : K) ^ (m * Multiplicative.toAdd (deg frob))
  have hcp_tw : ((WD.tateTwist hqK m).rep frob : Matrix N N K).charpoly =
      (WD.rep frob : Matrix N N K).charpoly.scaleRoots c := by
    rw [SeedWDRep.tateTwist_rep_val, ← reflect_eulerPoly, eulerPoly_smul,
      eulerPoly_eq_reflect_charpoly]
    have hdeg_le : (WD.rep frob : Matrix N N K).charpoly.natDegree = Fintype.card N :=
      Matrix.charpoly_natDegree_eq_dim _
    ext k
    rw [Polynomial.coeff_reflect, Polynomial.coeff_scaleRoots, hdeg_le]
    by_cases hk : k ≤ Fintype.card N
    · rw [Polynomial.revAt_le hk]
      have hcomp : ((Polynomial.reflect (Fintype.card N)
          (WD.rep frob : Matrix N N K).charpoly).comp (Polynomial.C c * Polynomial.X)).coeff
          (Fintype.card N - k) =
          c ^ (Fintype.card N - k) *
            (Polynomial.reflect (Fintype.card N) (WD.rep frob : Matrix N N K).charpoly).coeff
              (Fintype.card N - k) := by
        rw [Polynomial.comp_C_mul_X_coeff, mul_comm]
      rw [hcomp, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le _ _),
        Nat.sub_sub_self hk, mul_comm]
    · have hgt : Fintype.card N < k := Nat.lt_of_not_ge hk
      rw [Polynomial.revAt_eq_self_of_lt hgt]
      have hdeg_comp : ((Polynomial.reflect (Fintype.card N)
          (WD.rep frob : Matrix N N K).charpoly).comp (Polynomial.C c * Polynomial.X)).natDegree ≤
          Fintype.card N := by
        refine (Polynomial.natDegree_comp_le).trans ?_
        have h1 : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
          grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_C, Polynomial.natDegree_X]
        calc _ ≤ (Polynomial.reflect (Fintype.card N)
              (WD.rep frob : Matrix N N K).charpoly).natDegree * 1 :=
              Nat.mul_le_mul_left _ h1
          _ ≤ Fintype.card N := by
              rw [mul_one]
              exact Polynomial.natDegree_reflect_le.trans (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_comp hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hmap_sc : (((WD.rep frob : Matrix N N K).charpoly.scaleRoots c).map ι) =
      ((WD.rep frob : Matrix N N K).charpoly.map ι).scaleRoots (ι c) := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, Polynomial.coeff_scaleRoots,
      Polynomial.coeff_map, (Matrix.charpoly_monic _).natDegree_map ι, map_mul, map_pow]
  have hc_norm : ‖ι c‖ =
      (q : ℝ) ^ ((2 * (m : ℝ) * ((Multiplicative.toAdd (deg frob) : ℤ) : ℝ)) / 2) := by
    have hd : (2 * (m : ℝ) * ((Multiplicative.toAdd (deg frob) : ℤ) : ℝ)) / 2 =
        ((m * Multiplicative.toAdd (deg frob) : ℤ) : ℝ) := by push_cast; ring
    rw [hd, Real.rpow_intCast]
    simp only [c, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast]
  change IsPureOfWeight q _ (((WD.tateTwist hqK m).rep frob : Matrix N N K).charpoly.map ι)
  rw [hcp_tw, hmap_sc]
  exact isPureOfWeight_scaleRoots hq ((Matrix.charpoly_monic _).map ι) hpure hc_norm

/-- Contragredient dual `WD.dual` negates Weil purity weight `w_wt ↦ -w_wt`. -/
theorem SeedWDRep.isPureAt_dual (WD : SeedWDRep deg q K N) (hq : 0 < q) {w_wt : ℝ}
    (ι : K →+* ℂ) (frob : G) (hpure : WD.IsPureAt w_wt ι frob) :
    WD.dual.IsPureAt (-w_wt) ι frob := by
  have hcp := charpoly_dualRep WD.rep frob
  have hdet_ne : (WD.rep frob : Matrix N N K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (WD.rep frob).isUnit).ne_zero
  have hc_ne : ι ((-1 : K) ^ Fintype.card N * Ring.inverse (WD.rep frob : Matrix N N K).det) ≠ 0 :=
    (map_ne_zero_iff ι (RingHom.injective ι)).mpr <|
      mul_ne_zero (pow_ne_zero _ (by norm_num))
        (by rw [Ring.inverse_eq_inv']; exact inv_ne_zero hdet_ne)
  have hmap_rev : ((WD.rep frob : Matrix N N K).charpoly.reverse).map ι =
      ((WD.rep frob : Matrix N N K).charpoly.map ι).reverse := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
      Polynomial.coeff_map, (Matrix.charpoly_monic _).natDegree_map ι]
  have hrev := isPureOfWeight_reverse hq ((Matrix.charpoly_monic _).map ι) hpure
  intro α hα
  apply hrev α
  change ((WD.dual.rep frob : Matrix N N K).charpoly.map ι).IsRoot α at hα
  have hC : ((-1 : K[X]) ^ Fintype.card N *
      Polynomial.C (Ring.inverse (WD.rep frob : Matrix N N K).det)) =
      Polynomial.C ((-1 : K) ^ Fintype.card N * Ring.inverse (WD.rep frob : Matrix N N K).det) := by
    simp [map_mul, map_pow]
  rw [SeedWDRep.dual_rep, hcp, hC, Polynomial.map_mul, Polynomial.map_C, hmap_rev,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C] at hα
  exact (mul_eq_zero.mp hα).resolve_left hc_ne

/-- Direct sum preserves Weil purity of a common weight `w_wt`. -/
theorem SeedWDRep.isPureAt_directSum (WD₁ : SeedWDRep deg q K N₁) (WD₂ : SeedWDRep deg q K N₂)
    {w_wt : ℝ} (ι : K →+* ℂ) (frob : G)
    (h₁ : WD₁.IsPureAt w_wt ι frob) (h₂ : WD₂.IsPureAt w_wt ι frob) :
    (WD₁.directSum WD₂).IsPureAt w_wt ι frob := by
  intro α hα
  change (((WD₁.directSum WD₂).rep frob : Matrix (N₁ ⊕ N₂) (N₁ ⊕ N₂) K).charpoly.map ι).IsRoot α
    at hα
  rw [SeedWDRep.directSum_rep, charpoly_directSumRep, Polynomial.map_mul, Polynomial.IsRoot.def,
    Polynomial.eval_mul] at hα
  rcases mul_eq_zero.mp hα with h | h
  · exact h₁ α h
  · exact h₂ α h

private lemma exists_root_pow_eq_of_isRoot_charpoly_pow [IsAlgClosed K]
    (M : Matrix N N K) {f : ℕ} (hf : 1 ≤ f) {β : K} (hβ : (M ^ f).charpoly.IsRoot β) :
    ∃ γ : K, M.charpoly.IsRoot γ ∧ γ ^ f = β := by
  have hne_bot : Module.End.eigenspace (Matrix.toLin' (M ^ f)) β ≠ ⊥ := by
    have h1 := Module.End.hasEigenvalue_iff_isRoot_charpoly (f := Matrix.toLin' (M ^ f)) (μ := β)
    rw [Matrix.charpoly_toLin'] at h1
    exact h1.mpr hβ
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
  have hv_eig : (M ^ f) *ᵥ v = β • v := (Module.End.mem_eigenspace_iff.mp hv_mem)
  let P : K[X] := Polynomial.X ^ f - Polynomial.C β
  have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C β (by omega)
  have hP_fac : P = (P.roots.map fun γ : K ↦ Polynomial.X - Polynomial.C γ).prod := by
    have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
    rwa [hP_mon.leadingCoeff, map_one, one_mul] at h
  have hkill : (Polynomial.aeval M P) *ᵥ v = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hv_eig, sub_self]
  have hstep : ∀ (s : Multiset K) (w : N → K), w ≠ 0 →
      (Polynomial.aeval M (s.map fun γ : K ↦ Polynomial.X - Polynomial.C γ).prod) *ᵥ w = 0 →
      ∃ γ ∈ s, ∃ u : N → K, u ≠ 0 ∧ (M - γ • 1) *ᵥ u = 0 := by
    intro s
    induction s using Multiset.induction with
    | empty =>
      intro w hw0 h0
      simp only [Multiset.map_zero, Multiset.prod_zero, map_one, Matrix.one_mulVec] at h0
      exact absurd h0 hw0
    | cons γ s ih =>
      intro w hw0 h0
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ← Matrix.mulVec_mulVec] at h0
      let u : N → K := (Polynomial.aeval M
        (s.map fun δ : K ↦ Polynomial.X - Polynomial.C δ).prod) *ᵥ w
      by_cases hu : u = 0
      · obtain ⟨δ, hδs, u', hu'0, hu'⟩ := ih w hw0 hu
        exact ⟨δ, Multiset.mem_cons_of_mem hδs, u', hu'0, hu'⟩
      · refine ⟨γ, Multiset.mem_cons_self γ s, u, hu, ?_⟩
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at h0
        exact h0
  rw [hP_fac] at hkill
  obtain ⟨γ, hγ_mem, u, hu0, hu_eig⟩ := hstep P.roots v hv_ne hkill
  have hγ_pow : γ ^ f = β := by
    have hr : P.IsRoot γ := Polynomial.isRoot_of_mem_roots hγ_mem
    simpa [P, Polynomial.IsRoot.def, sub_eq_zero] using hr
  have hγ_root : M.charpoly.IsRoot γ := by
    have hmem_eig : u ∈ Module.End.eigenspace (Matrix.toLin' M) γ := by
      rw [Module.End.mem_eigenspace_iff]
      have h1 : M *ᵥ u - γ • u = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hu_eig
      exact sub_eq_zero.mp h1
    have hne : Module.End.eigenspace (Matrix.toLin' M) γ ≠ ⊥ := fun hbot ↦
      hu0 ((Submodule.mem_bot K).mp (hbot ▸ hmem_eig))
    have h1 := Module.End.hasEigenvalue_iff_isRoot_charpoly (f := Matrix.toLin' M) (μ := γ)
    rw [Matrix.charpoly_toLin'] at h1
    exact h1.mp hne
  exact ⟨γ, hγ_root, hγ_pow⟩

/-- Finite base change of residue inertia degree `f ≥ 1` preserves Weil purity of the same weight
`w_wt` relative to `q ^ f` (where `frob' ∈ H` satisfies `frob'.1 = frob ^ f`). -/
theorem SeedWDRep.isPureAt_baseChange [IsAlgClosed K] (WD : SeedWDRep deg q K N) (hq : 0 < q)
    {f : ℕ} (hf : 1 ≤ f) (H : Subgroup G) (deg' : H →* Multiplicative ℤ)
    (hdeg : ∀ h : H, Multiplicative.toAdd (deg h.1) = (f : ℤ) * Multiplicative.toAdd (deg' h))
    {w_wt : ℝ} (ι : K →+* ℂ) {frob : G} {frob' : H} (hfrob : frob'.1 = frob ^ f)
    (hpure : WD.IsPureAt w_wt ι frob) :
    (WD.baseChange f H deg' hdeg).IsPureAt w_wt ι frob' := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow : ((WD.baseChange f H deg' hdeg).rep frob' : Matrix N N K) =
      (WD.rep frob : Matrix N N K) ^ f := by
    change (WD.rep frob'.1 : Matrix N N K) = _
    rw [hfrob, map_pow, Units.val_pow_eq_pow_val]
  intro α hα
  change (((WD.baseChange f H deg' hdeg).rep frob' : Matrix N N K).charpoly.map ι).IsRoot α at hα
  rw [hpow] at hα
  have hfac : ((WD.rep frob : Matrix N N K) ^ f).charpoly =
      (((WD.rep frob : Matrix N N K) ^ f).charpoly.roots.map
        fun β : K ↦ Polynomial.X - Polynomial.C β).prod := by
    have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree
        (p := ((WD.rep frob : Matrix N N K) ^ f).charpoly))).symm
    rwa [(Matrix.charpoly_monic _).leadingCoeff, map_one, one_mul] at h
  have hmap : (((WD.rep frob : Matrix N N K) ^ f).charpoly).map ι =
      ((((WD.rep frob : Matrix N N K) ^ f).charpoly.roots.map ι).map
        fun β : ℂ ↦ Polynomial.X - Polynomial.C β).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1; refine Multiset.map_congr rfl fun β _ ↦ by simp [Function.comp_apply]
  rw [hmap, Polynomial.IsRoot.def, Polynomial.eval_multiset_prod,
    Multiset.prod_eq_zero_iff] at hα
  rcases Multiset.mem_map.mp hα with ⟨_, hmem, hev0⟩
  rcases Multiset.mem_map.mp hmem with ⟨β', hβ'_mem, rfl⟩
  rcases Multiset.mem_map.mp hβ'_mem with ⟨β, hβ_mem, rfl⟩
  have hαβ : α = ι β := sub_eq_zero.mp (by simpa using hev0)
  subst hαβ
  obtain ⟨γ, hγ_root, hγ_pow⟩ :=
    exists_root_pow_eq_of_isRoot_charpoly_pow (WD.rep frob : Matrix N N K) hf
      (Polynomial.isRoot_of_mem_roots hβ_mem)
  have hγ_norm : ‖ι γ‖ = (q : ℝ) ^ (w_wt / 2) := hpure (ι γ) <| by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_apply, hγ_root, map_zero]
  rw [← hγ_pow, map_pow, norm_pow, hγ_norm, Nat.cast_pow,
    ← Real.rpow_natCast (q : ℝ) f, ← Real.rpow_mul hqpos.le, ← Real.rpow_natCast _ f,
    ← Real.rpow_mul hqpos.le]
  congr 1; ring

end LocalEulerAndPurity

/-! ### Section 4: Non-Degenerate & Sharpness Witnesses -/

section ConcreteWitnesses

/-- Sharpness witness 1: rank-`2` Steinberg Weil–Deligne representation over `ℂ` at `q = 5`
(`frob = diag(1, 5)`, `N = !![0, 1; 0, 0]`): satisfies `N ≠ 0`, strictly dropped local Euler
factor `localEulerPoly = 1 - X` (degree `1 < 2`), and is NOT pure of any single weight `w_wt : ℝ`.
-/
private example :
    let deg : Multiplicative ℤ →* Multiplicative ℤ := MonoidHom.id _
    let frob : Multiplicative ℤ := Multiplicative.ofAdd (-1)
    ∃ WD : SeedWDRep deg 5 ℂ (Fin 2),
      WD.monodromy ≠ 0 ∧
      WD.localEulerPoly (by norm_num) frob = 1 - Polynomial.X ∧
      ¬ ∃ w_wt : ℝ, WD.IsPureAt w_wt (RingHom.id ℂ) frob := by
  intro deg frob
  let Φ : GL (Fin 2) ℂ :=
    ⟨Matrix.diagonal ![1, (5 : ℂ)], Matrix.diagonal ![1, (5 : ℂ)⁻¹],
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
         fin_cases i <;> norm_num,
      by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
         fin_cases i <;> norm_num⟩
  let Nmat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have hN2 : Nmat ^ 2 = 0 := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [Nmat, Matrix.mul_apply]
  have hPhi_pow : ∀ k : ℤ, ((Φ ^ k : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![1, (5 : ℂ) ^ k] := fun k ↦ by
    have hnat : ∀ n : ℕ, ((Φ ^ n : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![1, (5 : ℂ) ^ n] := fun n ↦ by
      induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        rw [pow_succ, Units.val_mul, ih]
        change Matrix.diagonal ![1, (5 : ℂ) ^ n] * Matrix.diagonal ![1, 5] = _
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp [pow_succ]
    have hneg : ∀ n : ℕ, (((Φ⁻¹) ^ n : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![1, ((5 : ℂ)⁻¹) ^ n] := fun n ↦ by
      induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        rw [pow_succ, Units.val_mul, ih]
        change Matrix.diagonal ![1, ((5 : ℂ)⁻¹) ^ n] * Matrix.diagonal ![1, (5 : ℂ)⁻¹] = _
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp [pow_succ]
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, hnat n, zpow_natCast]
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, hneg (n + 1), zpow_negSucc, inv_pow]
  let WD : SeedWDRep deg 5 ℂ (Fin 2) :=
    { rep :=
        { toFun := fun g ↦ Φ ^ (-Multiplicative.toAdd g)
          map_one' := by simp
          map_mul' := fun a b ↦ by
            simp only [toAdd_mul, neg_add, zpow_add] }
      monodromy := Nmat
      monodromy_pow_zero := by simpa using hN2
      intertwine := fun g ↦ by
        have hinv : ((Φ ^ (-Multiplicative.toAdd g))⁻¹ : GL (Fin 2) ℂ) =
            Φ ^ (Multiplicative.toAdd g) := by rw [← zpow_neg, neg_neg]
        change ((Φ ^ (-Multiplicative.toAdd g) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
            Nmat * (((Φ ^ (-Multiplicative.toAdd g))⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          ((5 : ℂ) ^ Multiplicative.toAdd g) • Nmat
        rw [hinv, hPhi_pow, hPhi_pow]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Nmat, Matrix.mul_apply, Matrix.diagonal_apply] }
  have hN_ne : WD.monodromy ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [WD, Nmat] at h01
  have hnot_pure : ¬ ∃ w_wt : ℝ, WD.IsPureAt w_wt (RingHom.id ℂ) frob := by
    rintro ⟨w_wt, hpure⟩
    exact hN_ne (WD.monodromy_eq_zero_of_isPureAt (by norm_num) (RingHom.id ℂ) frob
      (by decide) hpure)
  have heul : WD.localEulerPoly (by norm_num) frob = 1 - Polynomial.X := by
    have hinv_eq : WD.monodromyInertiaInv =
        Submodule.span ℂ {(Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)} := by
      ext v
      rw [WD.mem_monodromyInertiaInv_iff, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨_, hNv⟩
        have hv1 : v 1 = 0 := by
          have h0 := congrFun hNv 0
          simpa [WD, Nmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
        refine ⟨v 0, funext fun i ↦ ?_⟩
        fin_cases i <;> simp [hv1]
      · rintro ⟨c, rfl⟩
        refine ⟨fun s hs ↦ ?_, ?_⟩
        · have hs0 : Multiplicative.toAdd s = 0 := (mem_inertiaKernel_iff deg s).mp hs
          change ((Φ ^ (-Multiplicative.toAdd s) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            (c • (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)) =
            c • (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)
          rw [hs0, neg_zero, zpow_zero, Units.val_one, Matrix.one_mulVec]
        · ext i; fin_cases i <;>
            simp [WD, Nmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hdim : Module.finrank ℂ WD.monodromyInertiaInv = 1 := by
      rw [hinv_eq, finrank_span_singleton (by intro h; have := congrFun h 0; simp at this)]
    have hact : WD.frobOnInv (by norm_num) frob = 1 :=
      LinearMap.ext fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        have hv_span : v ∈ Submodule.span ℂ {(Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)} := by
          rwa [← hinv_eq]
        rcases Submodule.mem_span_singleton.mp hv_span with ⟨c, rfl⟩
        change ((Φ ^ (-Multiplicative.toAdd frob) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          (c • (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)) =
          c • (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)
        rw [show -Multiplicative.toAdd frob = 1 from by decide, zpow_one]
        ext i; fin_cases i <;> simp [Φ, Matrix.mulVec_diagonal]
    rw [SeedWDRep.localEulerPoly, hdim, hact, LinearMap.charpoly_one, hdim, pow_one]
    ext k
    rw [Polynomial.coeff_reflect]
    rcases k with _ | _ | k
    · rw [Polynomial.revAt_le (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · rw [Polynomial.revAt_le (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]
  exact ⟨WD, hN_ne, heul, hnot_pure⟩

end ConcreteWitnesses

end PaperLib.SeedWeilDeligne
